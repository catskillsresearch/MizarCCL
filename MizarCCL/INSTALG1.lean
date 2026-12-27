module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.XTUPLE_0
public import MizarCCL.MCART_1
public import MizarCCL.CARD_3
public import MizarCCL.TREES_3
public import MizarCCL.TREES_4
public import MizarCCL.DTCONSTR
public import MizarCCL.STRUCT_0
public import MizarCCL.PBOOLE
public import MizarCCL.PZFMISC1
public import MizarCCL.FUNCOP_1
public import MizarCCL.REWRITE1
public import MizarCCL.MSUALG_1
public import MizarCCL.MSUALG_2
public import MizarCCL.MSUALG_3
public import MizarCCL.MSAFREE
public import MizarCCL.MSATERM
public import MizarCCL.MSUALG_6
public import MizarCCL.PRALG_2
public import MizarCCL.PUA2MSS1
public import MizarCCL.MSALIMIT
public import MizarCCL.EXTENS_1

/-!
# MizarCCL.INSTALG1

Faithful Lean 4 translation of Mizar article `INSTALG1`
(*Institutions. Part I: Reducts of Many Sorted Algebras*, Grzegorz Bancerek, 1996).

Covers:
- Preliminaries (`Th1`–`Th6`, `Reg1`): `Args(o, FreeMSA V)` vs `ArgumentSeq`, `Den(o, FreeMSA V).x`,
  transformable algebras and homomorphisms
- Feasible signatures and subsignatures (`Def1`–`Def2`, `Reg2`–`Reg6`, `Th7`–`Th19`)
- Signature reducts `A|(S1, f, g)` and `A|S1` (`Def3`–`Def4`, `Reg7`, `Th20`–`Th38`, `Lm1`):
  operations, arguments, functoriality, homomorphisms, and translations under reducts
- Translating homomorphisms `hom(f, g, X, S1, S2)` (`sch_GenFuncEx`, `Th39`, `Def5`, `Th40`–`Th44`):
  existence, uniqueness, action on terms, compound terms, monomorphism for injective `g`,
  identity, and composition functoriality.
-/

@[expose] public section

namespace INSTALG1

universe u
open Classical

/-! ## Section 1: Preliminaries (Th1–Th6, Reg1) -/

/-- `INSTALG1:1` (`Th1`) — `x` is an `ArgumentSeq of Sym(o, V)` iff `x ∈ Args(o, FreeMSA V)`. -/
theorem th1 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V o x : TarskiSet.{u}}
    (hVms : PBOOLE.isManySortedSet S.carrier V) (hVne : MSAFREE.isNonEmptyMS V)
    (ho : o ∈ S.carrier') :
    MSATERM.isArgumentSeq S V (MSAFREE.Sym S o) x ↔
      x ∈ MSUALG_1.Args o (MSAFREE.FreeMSA hSne hvoid hVms hVne) := by
  constructor
  · intro harg
    exact (MSAFREE.th10 hVms hVne ho harg.1).mp harg.2
  · intro hx
    have h3 := PRALG_2.th3 (U0 := MSAFREE.FreeMSA hSne hvoid hVms hVne) hSne ho
    have hxp : x ∈ CARD_3.product (RELAT_1.comp (MSUALG_1.theArityOf S o) (MSAFREE.FreeSort S V)) := h3.1 ▸ hx
    have ha_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
      (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
    have hFS_ms := MSAFREE.FreeSort_isManySortedSet S V
    have hcfun := FUNCT_1.comp_isFunction ha_fs.1.1 hFS_ms.1
    rcases (CARD_3.def5 hcfun x).mp hxp with ⟨_, hxfun, rfl, hxdom, hxval⟩
    have hdom_ar : RELAT_1.dom x = RELAT_1.dom (MSUALG_1.theArityOf S o) := by
      rw [hxdom]
      refine TARSKI.extensionality fun k => ⟨fun hk => ((FUNCT_1.th11 ha_fs.1.1.2).mp hk).1, fun hk => ?_⟩
      exact (FUNCT_1.th11 ha_fs.1.1.2).mpr ⟨hk, hFS_ms.2.symm ▸ ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨k, hk, rfl⟩)⟩
    have hx_fs : FINSEQ_1.isFinSequenceOf (DTCONSTR.TS (MSAFREE.DTConMSA S V)) x := by
      refine (FINSEQ_1.def11 _ _).mp ?_
      refine (FINSEQ_1.def11 _ _).mpr ⟨⟨hxfun, by rcases ha_fs.1.2 with ⟨n, hn, hdn⟩; exact ⟨n, hn, hdom_ar.trans hdn⟩⟩, fun y hy => ?_⟩
      rcases (FUNCT_1.def3 hxfun.2).mp hy with ⟨z, hz, rfl⟩
      have hzc : z ∈ RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) (MSAFREE.FreeSort S V)) := hxdom ▸ hz
      have hzar : z ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hdom_ar ▸ hz
      have hsz : FUNCT_1.apply (MSUALG_1.theArityOf S o) z ∈ S.carrier :=
        ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨z, hzar, rfl⟩)
      have hv := hxval z hzc
      rw [FUNCT_1.th12 ha_fs.1.1.2 hFS_ms.1.2 hzc, MSAFREE.FreeSort_apply hsz] at hv
      exact (MSAFREE.FreeSortAt_mem.mp hv).1
    have hprod := (MSAFREE.th10 hVms hVne ho hx_fs).mpr hx
    exact ⟨hx_fs, hprod⟩

/-- Cluster registration 1: every element of `Args(o, FreeMSA V)` is `DTree-yielding`. -/
theorem Args_FreeMSA_isDTreeYielding {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V o x : TarskiSet.{u}}
    (hVms : PBOOLE.isManySortedSet S.carrier V) (hVne : MSAFREE.isNonEmptyMS V)
    (ho : o ∈ S.carrier') (hx : x ∈ MSUALG_1.Args o (MSAFREE.FreeMSA hSne hvoid hVms hVne)) :
    TREES_3.isDTreeYielding x := by
  have harg := (th1 hSne hvoid hVms hVne ho).mpr hx
  intro t ht
  exact (TREES_3.def8_iff.mp (DTCONSTR.TS_subset (MSAFREE.DTConMSA S V) t (harg.1.2 t ht))).1.1

/-- `INSTALG1:2` (`Th2`) — if `A1.Sorts is_transformable_to A2.Sorts` and `Args(o, A1) ≠ ∅`,
then `Args(o, A2) ≠ ∅`. -/
theorem th2 {S : MSUALG_1.ManySortedSign.{u}} {A1 A2 : MSUALG_1.MSAlgebra S} {o : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (htr : PZFMISC1.is_transformable_to S.carrier A1.Sorts A2.Sorts)
    (ho : o ∈ S.carrier') (hA1 : MSUALG_1.Args o A1 ≠ (∅ : TarskiSet.{u})) :
    MSUALG_1.Args o A2 ≠ (∅ : TarskiSet.{u}) := by
  have h3_1 := PRALG_2.th3 (U0 := A1) hSne ho
  have h3_2 := PRALG_2.th3 (U0 := A2) hSne ho
  rw [h3_1.1] at hA1; rw [h3_2.1]
  have ha_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
  have hc1 := FUNCT_1.comp_isFunction ha_fs.1.1 A1.sorts_ms.1
  have hc2 := FUNCT_1.comp_isFunction ha_fs.1.1 A2.sorts_ms.1
  obtain ⟨f, hf⟩ := XBOOLE_0.th7 hA1
  rcases (CARD_3.def5 hc1 f).mp hf with ⟨_, _, rfl, _, hfval⟩
  have hne : RELAT_1.isEmptyYielding (RELAT_1.comp (MSUALG_1.theArityOf S o) A2.Sorts) := by
    intro h0
    rcases (FUNCT_1.def3 hc2.2).mp h0 with ⟨n, hn, hval0⟩
    have hnar : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := ((FUNCT_1.th11 ha_fs.1.1.2).mp hn).1
    have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
      ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨n, hnar, rfl⟩)
    rw [FUNCT_1.th12 ha_fs.1.1.2 A2.sorts_ms.1.2 hn] at hval0
    have hA1s0 : FUNCT_1.apply A1.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) = ∅ :=
      htr _ hsn hval0.symm
    have hn1 : n ∈ RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) A1.Sorts) :=
      (FUNCT_1.th11 ha_fs.1.1.2).mpr ⟨hnar, A1.sorts_ms.2.symm ▸ hsn⟩
    have hfn := hfval n hn1
    rw [FUNCT_1.th12 ha_fs.1.1.2 A1.sorts_ms.1.2 hn1, hA1s0] at hfn
    exact (XBOOLE_0.empty_iff _).mp hfn
  exact fun h0 => hne ((CARD_3.th26 hc2).mp h0)

/-- `INSTALG1:3` (`Th3`) — `Den(o, FreeMSA V).x = [o, S.carrier]-tree x`. -/
theorem th3 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {V o x : TarskiSet.{u}}
    (hVms : PBOOLE.isManySortedSet S.carrier V) (hVne : MSAFREE.isNonEmptyMS V)
    (ho : o ∈ S.carrier') (hx : x ∈ MSUALG_1.Args o (MSAFREE.FreeMSA hSne hvoid hVms hVne)) :
    FUNCT_1.apply (MSUALG_1.Den o (MSAFREE.FreeMSA hSne hvoid hVms hVne)) x =
      TREES_4.joinDTree (TARSKI.pair o S.carrier) x := by
  change FUNCT_1.apply (FUNCT_1.apply (MSAFREE.FreeOper S V) o) x = _
  rw [MSAFREE.FreeOper_apply ho]
  exact MSAFREE.DenOp_apply hx

/-- `INSTALG1:4` (`Th4`) — if `A = B` as `MSAlgebra S`, then `Den(o, A) = Den(o, B)`. -/
theorem th4 {S : MSUALG_1.ManySortedSign.{u}} {A B : MSUALG_1.MSAlgebra S} {o : TarskiSet.{u}}
    (h : A = B) : MSUALG_1.Den o A = MSUALG_1.Den o B := by
  subst h; rfl

/-- `INSTALG1:5` (`Th5`) — if `A1 = B1`, `A2 = B2`, `f = g`, `x = y`, then `f # x = g # y`. -/
theorem th5 {S : MSUALG_1.ManySortedSign.{u}} {A1 A2 B1 B2 : MSUALG_1.MSAlgebra S}
    {f g o x y : TarskiSet.{u}}
    (_h1 : A1 = B1) (_h2 : A2 = B2) (hfg : f = g) (hxy : x = y) :
    MSUALG_3.hashApp (S := S) o f x = MSUALG_3.hashApp (S := S) o g y := by
  subst hfg; subst hxy; rfl

/-- `INSTALG1:6` (`Th6`) — if `A1 = B1`, `A2 = B2`, and `h : A1 → A2` is a homomorphism,
then `h` is a homomorphism `B1 → B2`. -/
theorem th6 {S : MSUALG_1.ManySortedSign.{u}} {A1 A2 B1 B2 : MSUALG_1.MSAlgebra S}
    {h : TarskiSet.{u}} (h1 : A1 = B1) (h2 : A2 = B2)
    (hh_msf : PBOOLE.isManySortedFunctionOf S.carrier A1.Sorts A2.Sorts h)
    (hh_hom : MSUALG_3.isHomomorphism A1 A2 h) :
    ∃ h' : TarskiSet.{u},
      PBOOLE.isManySortedFunctionOf S.carrier B1.Sorts B2.Sorts h' ∧
      h' = h ∧ MSUALG_3.isHomomorphism B1 B2 h' := by
  subst h1; subst h2
  exact ⟨h, hh_msf, rfl, hh_hom⟩

/-! ## Section 2: Feasible Signatures and Subsignatures (Def1–Def2, Reg2–Reg6, Th7–Th19) -/

/-- `INSTALG1:def 1` (`Def1`) — `S is feasible`: if `S` is empty, then `S` is void. -/
def isFeasible (S : MSUALG_1.ManySortedSign.{u}) : Prop :=
  S.carrier = (∅ : TarskiSet.{u}) → STRUCT_0.isVoid S.toTwoSorted

/-- `INSTALG1:7` (`Th7`) — `S is feasible ↔ dom S.ResultSort = S.carrier'`. -/
theorem th7 (S : MSUALG_1.ManySortedSign.{u}) :
    isFeasible S ↔ RELAT_1.dom S.ResultSort = S.carrier' := by
  constructor
  · intro hfeas
    by_cases hE : S.carrier = (∅ : TarskiSet.{u})
    · have hV : S.carrier' = (∅ : TarskiSet.{u}) := hfeas hE
      rw [hV]
      exact TARSKI.extensionality fun x =>
        ⟨fun hx => hV ▸ FUNCT_2.functionOf_dom_sub S.resultSort_fn x hx,
         fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩
    · exact FUNCT_2.functionOf_dom_eq S.resultSort_fn hE
  · intro hdom hE
    exact Classical.byContradiction fun hnv => by
      obtain ⟨o, ho⟩ := XBOOLE_0.th7 hnv
      have hfun := FUNCT_2.functionOf_isFunction S.resultSort_fn
      have hmem : FUNCT_1.apply S.ResultSort o ∈ S.carrier :=
        FUNCT_2.functionOf_rng_sub S.resultSort_fn _ ((FUNCT_1.def3 hfun.2).mpr ⟨o, hdom.symm ▸ ho, rfl⟩)
      exact (XBOOLE_0.empty_iff _).mp (hE ▸ hmem)

/-- Cluster registration 2a: every non-empty `ManySortedSign` is feasible. -/
theorem nonEmpty_isFeasible {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) :
    isFeasible S := fun hE => absurd hE hSne

/-- Cluster registration 2b: every void `ManySortedSign` is feasible. -/
theorem void_isFeasible {S : MSUALG_1.ManySortedSign.{u}} (hV : STRUCT_0.isVoid S.toTwoSorted) :
    isFeasible S := fun _ => hV

/-- Cluster registration 2c: every empty feasible `ManySortedSign` is void. -/
theorem empty_feasible_isVoid {S : MSUALG_1.ManySortedSign.{u}}
    (hE : S.carrier = (∅ : TarskiSet.{u})) (hF : isFeasible S) :
    STRUCT_0.isVoid S.toTwoSorted := hF hE

/-- Cluster registration 2d: every non-void feasible `ManySortedSign` is non-empty. -/
theorem nonVoid_feasible_isNonEmpty {S : MSUALG_1.ManySortedSign.{u}}
    (hNV : STRUCT_0.isNonVoid S.toTwoSorted) (hF : isFeasible S) :
    S.carrier ≠ (∅ : TarskiSet.{u}) := fun hE => hNV (hF hE)

/-- Cluster registration 3: there exists a non-void non-empty `ManySortedSign`. -/
theorem exists_nonVoid_nonEmpty_ManySortedSign :
    ∃ S : MSUALG_1.ManySortedSign.{u},
      S.carrier ≠ (∅ : TarskiSet.{u}) ∧ STRUCT_0.isNonVoid S.toTwoSorted := by
  obtain ⟨X, hXne, hXmss⟩ := MSALIMIT.exists_nonEmpty_MSSMembered
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hXne
  obtain ⟨S, hSne, hSnv, _⟩ := hXmss x hx
  exact ⟨S, hSne, hSnv⟩

/-- `INSTALG1:8` (`Th8`) — for any feasible `S`, `id S.carrier, id S.carrier'` form a morphism `S → S`. -/
theorem th8 {S : MSUALG_1.ManySortedSign.{u}} (hF : isFeasible S) :
    PUA2MSS1.formMorphismBetween (RELAT_1.id S.carrier) (RELAT_1.id S.carrier') S S := by
  by_cases hE : S.carrier = (∅ : TarskiSet.{u})
  · exact MSALIMIT.th6 (hF hE)
  · exact PUA2MSS1.th28 hE

/-- `INSTALG1:9` (`Th9`) — if `f, g form_morphism_between S1, S2`, then `f : S1.carrier → S2.carrier`
and `g : S1.carrier' → S2.carrier'`. -/
theorem th9 {S1 S2 : MSUALG_1.ManySortedSign.{u}} {f g : TarskiSet.{u}}
    (hfg : PUA2MSS1.formMorphismBetween f g S1 S2) :
    FUNCT_2.isFunctionOf f S1.carrier S2.carrier ∧
      FUNCT_2.isFunctionOf g S1.carrier' S2.carrier' :=
  ⟨FUNCT_2.functionOf_of hfg.1 hfg.2.2.1 hfg.2.2.2.2.1,
   FUNCT_2.functionOf_of hfg.2.1 hfg.2.2.2.1 hfg.2.2.2.2.2.1⟩

/-- `INSTALG1:def 2` (`Def2`) — `T is Subsignature of S`: `id T.carrier, id T.carrier'` form a morphism
between `T` and `S`. -/
def isSubsignatureOf (T S : MSUALG_1.ManySortedSign.{u}) : Prop :=
  PUA2MSS1.formMorphismBetween (RELAT_1.id T.carrier) (RELAT_1.id T.carrier') T S

/-- `INSTALG1:10` (`Th10`) — if `T is Subsignature of S`, then `T.carrier ⊆ S.carrier` and
`T.carrier' ⊆ S.carrier'`. -/
theorem th10 {S T : MSUALG_1.ManySortedSign.{u}} (hSub : isSubsignatureOf T S) :
    T.carrier ⊆ S.carrier ∧ T.carrier' ⊆ S.carrier' := by
  have h1 := hSub.2.2.2.2.1
  have h2 := hSub.2.2.2.2.2.1
  rw [(@RELAT_1.th45 _).2] at h1 h2
  exact ⟨h1, h2⟩

/-- Cluster registration 4: every `Subsignature` of a feasible `ManySortedSign` is feasible. -/
theorem subsignature_isFeasible {S T : MSUALG_1.ManySortedSign.{u}}
    (hS : isFeasible S) (hSub : isSubsignatureOf T S) : isFeasible T := by
  intro hTE
  exact Classical.byContradiction fun hTnv => by
    obtain ⟨o, ho⟩ := XBOOLE_0.th7 hTnv
    have hoS : o ∈ S.carrier' := (th10 hSub).2 o ho
    have hRS_eq := hSub.2.2.2.2.2.2.1
    have ho_rhs : o ∈ RELAT_1.dom (RELAT_1.comp (RELAT_1.id T.carrier') S.ResultSort) := by
      refine (FUNCT_1.th11 (FUNCT_1.id_isFunction _).2).mpr ⟨(@RELAT_1.th45 _).1.symm ▸ ho, ?_⟩
      rw [FUNCT_1.th18 ho, (th7 S).mp hS]; exact hoS
    have ho_lhs : o ∈ RELAT_1.dom (RELAT_1.comp T.ResultSort (RELAT_1.id T.carrier)) :=
      hRS_eq ▸ ho_rhs
    have hval := ((FUNCT_1.th11 (FUNCT_2.functionOf_isFunction T.resultSort_fn).2).mp ho_lhs).2
    rw [(@RELAT_1.th45 _).1, hTE] at hval
    exact (XBOOLE_0.empty_iff _).mp hval

/-- `INSTALG1:11` (`Th11`) — if `T is Subsignature of S`, then `T.ResultSort ⊆ S.ResultSort`
and `T.Arity ⊆ S.Arity`. -/
theorem th11 {S T : MSUALG_1.ManySortedSign.{u}}
    (hS : isFeasible S) (hSub : isSubsignatureOf T S) :
    T.ResultSort ⊆ S.ResultSort ∧ T.Arity ⊆ S.Arity := by
  have hT := subsignature_isFeasible hS hSub
  have hSub_c := th10 hSub
  have hTRS_fun := FUNCT_2.functionOf_isFunction T.resultSort_fn
  have hSRS_fun := FUNCT_2.functionOf_isFunction S.resultSort_fn
  have hTA_fun := FUNCT_2.functionOf_isFunction T.arity_fn
  have hSA_fun := FUNCT_2.functionOf_isFunction S.arity_fn
  have hTRS_dom := (th7 T).mp hT
  have hSRS_dom := (th7 S).mp hS
  have hTA_dom : RELAT_1.dom T.Arity = T.carrier' :=
    FUNCT_2.functionOf_dom_eq T.arity_fn (FINSEQ_1.finSeqs_nonempty T.carrier)
  have hSA_dom : RELAT_1.dom S.Arity = S.carrier' :=
    FUNCT_2.functionOf_dom_eq S.arity_fn (FINSEQ_1.finSeqs_nonempty S.carrier)
  constructor
  · intro p hp
    obtain ⟨o, s, rfl⟩ := hTRS_fun.1 p hp
    have ho : o ∈ T.carrier' := hTRS_dom ▸ (RELAT_1.pair_mem_dom hp)
    have hs_eq : s = FUNCT_1.apply T.ResultSort o := (FUNCT_1.def2 (f := T.ResultSort) (x := o)).1 (hTRS_dom.symm ▸ ho) |> fun h' => hTRS_fun.2 o s _ hp h'
    have hs_mem : FUNCT_1.apply T.ResultSort o ∈ T.carrier :=
      FUNCT_2.functionOf_rng_sub T.resultSort_fn _ ((FUNCT_1.def3 hTRS_fun.2).mpr ⟨o, hTRS_dom.symm ▸ ho, rfl⟩)
    have hcomp_eq := congrArg (fun r => FUNCT_1.apply r o) hSub.2.2.2.2.2.2.1
    rw [FUNCT_1.th13 hTRS_fun.2 (FUNCT_1.id_isFunction _).2 (hTRS_dom.symm ▸ ho),
        FUNCT_1.th13 (FUNCT_1.id_isFunction _).2 hSRS_fun.2 ((@RELAT_1.th45 _).1.symm ▸ ho),
        FUNCT_1.th18 hs_mem, FUNCT_1.th18 ho] at hcomp_eq
    rw [hs_eq, hcomp_eq]
    exact (FUNCT_1.def2 (f := S.ResultSort) (x := o)).1 (hSRS_dom.symm ▸ hSub_c.2 o ho)
  · intro p hp
    obtain ⟨o, a, rfl⟩ := hTA_fun.1 p hp
    have ho : o ∈ T.carrier' := hTA_dom ▸ (RELAT_1.pair_mem_dom hp)
    have ha_eq : a = FUNCT_1.apply T.Arity o := hTA_fun.2 o a _ hp ((FUNCT_1.def2 (f := T.Arity) (x := o)).1 (hTA_dom.symm ▸ ho))
    have ha_fs : FINSEQ_1.isFinSequenceOf T.carrier (FUNCT_1.apply T.Arity o) :=
      (FINSEQ_1.def11 T.carrier _).mp (MSUALG_1.theArityOf_mem ho)
    have har := hSub.2.2.2.2.2.2.2 o (FUNCT_1.apply T.Arity o) ho ha_fs.1.1 rfl
    rw [FUNCT_1.th18 ho] at har
    have hid_eq : RELAT_1.comp (FUNCT_1.apply T.Arity o) (RELAT_1.id T.carrier) = FUNCT_1.apply T.Arity o :=
      RELAT_1.th53 ha_fs.1.1.1 ha_fs.2
    rw [ha_eq, ← hid_eq, har]
    exact (FUNCT_1.def2 (f := S.Arity) (x := o)).1 (hSA_dom.symm ▸ hSub_c.2 o ho)

/-- `INSTALG1:12` (`Th12`) — if `T is Subsignature of S`, then `T.Arity = S.Arity | T.carrier'`
and `T.ResultSort = S.ResultSort | T.carrier'`. -/
theorem th12 {S T : MSUALG_1.ManySortedSign.{u}}
    (hS : isFeasible S) (hSub : isSubsignatureOf T S) :
    T.Arity = RELAT_1.restrict S.Arity T.carrier' ∧
      T.ResultSort = RELAT_1.restrict S.ResultSort T.carrier' := by
  have hT := subsignature_isFeasible hS hSub
  have ⟨hRS, hA⟩ := th11 hS hSub
  have hTA_fun := FUNCT_2.functionOf_isFunction T.arity_fn
  have hSA_fun := FUNCT_2.functionOf_isFunction S.arity_fn
  have hTRS_fun := FUNCT_2.functionOf_isFunction T.resultSort_fn
  have hSRS_fun := FUNCT_2.functionOf_isFunction S.resultSort_fn
  have hTA_dom : RELAT_1.dom T.Arity = T.carrier' :=
    FUNCT_2.functionOf_dom_eq T.arity_fn (FINSEQ_1.finSeqs_nonempty T.carrier)
  have hSA_dom : RELAT_1.dom S.Arity = S.carrier' :=
    FUNCT_2.functionOf_dom_eq S.arity_fn (FINSEQ_1.finSeqs_nonempty S.carrier)
  have hTRS_dom := (th7 T).mp hT
  have hSRS_dom := (th7 S).mp hS
  have hSub_c := (th10 hSub).2
  constructor
  · have hrfun := FUNCT_1.restrict_isFunction (X := T.carrier') hSA_fun
    have hrdom : RELAT_1.dom (RELAT_1.restrict S.Arity T.carrier') = T.carrier' := by
      rw [RELAT_1.th61, hSA_dom]; rw [XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hSub_c
    refine FUNCT_1.th2 hTA_fun hrfun (hTA_dom.trans hrdom.symm) fun o ho => ?_
    have hoT : o ∈ T.carrier' := hTA_dom ▸ ho
    rw [FUNCT_1.th49 hSA_fun.2 hoT]
    have hp := hA _ ((FUNCT_1.def2 (f := T.Arity) (x := o)).1 ho)
    exact hSA_fun.2 o _ _ hp ((FUNCT_1.def2 (f := S.Arity) (x := o)).1 (hSA_dom.symm ▸ hSub_c o hoT))
  · have hrfun := FUNCT_1.restrict_isFunction (X := T.carrier') hSRS_fun
    have hrdom : RELAT_1.dom (RELAT_1.restrict S.ResultSort T.carrier') = T.carrier' := by
      rw [RELAT_1.th61, hSRS_dom]; rw [XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hSub_c
    refine FUNCT_1.th2 hTRS_fun hrfun (hTRS_dom.trans hrdom.symm) fun o ho => ?_
    have hoT : o ∈ T.carrier' := hTRS_dom ▸ ho
    rw [FUNCT_1.th49 hSRS_fun.2 hoT]
    have hp := hRS _ ((FUNCT_1.def2 (f := T.ResultSort) (x := o)).1 ho)
    exact hSRS_fun.2 o _ _ hp ((FUNCT_1.def2 (f := S.ResultSort) (x := o)).1 (hSRS_dom.symm ▸ hSub_c o hoT))

/-- `INSTALG1:13` (`Th13`) — if `S, T` are feasible with `T.carrier ⊆ S.carrier`,
`T.Arity ⊆ S.Arity`, and `T.ResultSort ⊆ S.ResultSort`, then `T is Subsignature of S`. -/
theorem th13 {S T : MSUALG_1.ManySortedSign.{u}}
    (hS : isFeasible S) (hT : isFeasible T)
    (hc : T.carrier ⊆ S.carrier) (hA : T.Arity ⊆ S.Arity) (hRS : T.ResultSort ⊆ S.ResultSort) :
    isSubsignatureOf T S := by
  have hTA_dom : RELAT_1.dom T.Arity = T.carrier' :=
    FUNCT_2.functionOf_dom_eq T.arity_fn (FINSEQ_1.finSeqs_nonempty T.carrier)
  have hSA_dom : RELAT_1.dom S.Arity = S.carrier' :=
    FUNCT_2.functionOf_dom_eq S.arity_fn (FINSEQ_1.finSeqs_nonempty S.carrier)
  have hc' : T.carrier' ⊆ S.carrier' := by
    rw [← hTA_dom, ← hSA_dom]; exact (RELAT_1.th11 hA).1
  have hTRS_fun := FUNCT_2.functionOf_isFunction T.resultSort_fn
  have hSRS_fun := FUNCT_2.functionOf_isFunction S.resultSort_fn
  have hTA_fun := FUNCT_2.functionOf_isFunction T.arity_fn
  have hSA_fun := FUNCT_2.functionOf_isFunction S.arity_fn
  have hTRS_dom := (th7 T).mp hT
  have hSRS_dom := (th7 S).mp hS
  refine ⟨FUNCT_1.id_isFunction _, FUNCT_1.id_isFunction _,
    (@RELAT_1.th45 _).1, (@RELAT_1.th45 _).1,
    fun x hx => by rw [(@RELAT_1.th45 _).2] at hx; exact hc x hx,
    fun x hx => by rw [(@RELAT_1.th45 _).2] at hx; exact hc' x hx, ?_, ?_⟩
  · have h1 := FUNCT_1.comp_isFunction hTRS_fun (FUNCT_1.id_isFunction T.carrier)
    have h2 := FUNCT_1.comp_isFunction (FUNCT_1.id_isFunction T.carrier') hSRS_fun
    have hd1 : RELAT_1.dom (RELAT_1.comp T.ResultSort (RELAT_1.id T.carrier)) = T.carrier' := by
      refine TARSKI.extensionality fun o => ⟨fun ho => hTRS_dom ▸ ((FUNCT_1.th11 hTRS_fun.2).mp ho).1, fun ho => ?_⟩
      refine (FUNCT_1.th11 hTRS_fun.2).mpr ⟨hTRS_dom.symm ▸ ho, (@RELAT_1.th45 _).1.symm ▸ ?_⟩
      exact FUNCT_2.functionOf_rng_sub T.resultSort_fn _ ((FUNCT_1.def3 hTRS_fun.2).mpr ⟨o, hTRS_dom.symm ▸ ho, rfl⟩)
    have hd2 : RELAT_1.dom (RELAT_1.comp (RELAT_1.id T.carrier') S.ResultSort) = T.carrier' := by
      refine TARSKI.extensionality fun o => ⟨fun ho => by have h := ((FUNCT_1.th11 (FUNCT_1.id_isFunction _).2).mp ho).1; rwa [(@RELAT_1.th45 _).1] at h, fun ho => ?_⟩
      refine (FUNCT_1.th11 (FUNCT_1.id_isFunction _).2).mpr ⟨(@RELAT_1.th45 _).1.symm ▸ ho, ?_⟩
      rw [FUNCT_1.th18 ho, hSRS_dom]; exact hc' o ho
    refine FUNCT_1.th2 h1 h2 (hd1.trans hd2.symm) fun o ho => ?_
    have hoT : o ∈ T.carrier' := hd1 ▸ ho
    have hso : FUNCT_1.apply T.ResultSort o ∈ T.carrier :=
      FUNCT_2.functionOf_rng_sub T.resultSort_fn _ ((FUNCT_1.def3 hTRS_fun.2).mpr ⟨o, hTRS_dom.symm ▸ hoT, rfl⟩)
    rw [FUNCT_1.th13 hTRS_fun.2 (FUNCT_1.id_isFunction _).2 (hTRS_dom.symm ▸ hoT),
        FUNCT_1.th13 (FUNCT_1.id_isFunction _).2 hSRS_fun.2 ((@RELAT_1.th45 _).1.symm ▸ hoT),
        FUNCT_1.th18 hso, FUNCT_1.th18 hoT]
    have hp := hRS _ ((FUNCT_1.def2 (f := T.ResultSort) (x := o)).1 (hTRS_dom.symm ▸ hoT))
    exact hSRS_fun.2 o _ _ hp ((FUNCT_1.def2 (f := S.ResultSort) (x := o)).1 (hSRS_dom.symm ▸ hc' o hoT))
  · intro o p ho _ hp
    subst hp
    rw [FUNCT_1.th18 ho]
    have ha_fs : FINSEQ_1.isFinSequenceOf T.carrier (FUNCT_1.apply T.Arity o) :=
      (FINSEQ_1.def11 T.carrier _).mp (MSUALG_1.theArityOf_mem ho)
    have hid_eq : RELAT_1.comp (FUNCT_1.apply T.Arity o) (RELAT_1.id T.carrier) = FUNCT_1.apply T.Arity o :=
      RELAT_1.th53 ha_fs.1.1.1 ha_fs.2
    rw [hid_eq]
    have hp := hA _ ((FUNCT_1.def2 (f := T.Arity) (x := o)).1 (hTA_dom.symm ▸ ho))
    exact hSA_fun.2 o _ _ hp ((FUNCT_1.def2 (f := S.Arity) (x := o)).1 (hSA_dom.symm ▸ hc' o ho))

/-- `INSTALG1:14` (`Th14`) — if `S, T` are feasible with `T.carrier ⊆ S.carrier`,
`T.Arity = S.Arity | T.carrier'`, and `T.ResultSort = S.ResultSort | T.carrier'`, then `T is Subsignature of S`. -/
theorem th14 {S T : MSUALG_1.ManySortedSign.{u}}
    (hS : isFeasible S) (hT : isFeasible T)
    (hc : T.carrier ⊆ S.carrier)
    (hA : T.Arity = RELAT_1.restrict S.Arity T.carrier')
    (hRS : T.ResultSort = RELAT_1.restrict S.ResultSort T.carrier') :
    isSubsignatureOf T S :=
  th13 hS hT hc (hA ▸ RELAT_1.th59) (hRS ▸ RELAT_1.th59)

/-- `INSTALG1:15` (`Th15`) — reflexivity: every feasible `S` is a `Subsignature` of itself. -/
theorem th15 {S : MSUALG_1.ManySortedSign.{u}} (hS : isFeasible S) : isSubsignatureOf S S := th8 hS

/-- `INSTALG1:16` (`Th16`) — transitivity of `Subsignature`. -/
theorem th16 {S1 S2 S3 : MSUALG_1.ManySortedSign.{u}}
    (hS1 : isFeasible S1) (h21 : isSubsignatureOf S2 S1) (h32 : isSubsignatureOf S3 S2) :
    isSubsignatureOf S3 S1 := by
  have hS2 := subsignature_isFeasible hS1 h21
  have hS3 := subsignature_isFeasible hS2 h32
  exact th13 hS1 hS3 (XBOOLE_1.th1 (th10 h32).1 (th10 h21).1)
    (XBOOLE_1.th1 (th11 hS2 h32).2 (th11 hS1 h21).2)
    (XBOOLE_1.th1 (th11 hS2 h32).1 (th11 hS1 h21).1)

/-- `INSTALG1:17` (`Th17`) — antisymmetry of `Subsignature`. -/
theorem th17 {S1 S2 : MSUALG_1.ManySortedSign.{u}}
    (hS1 : isFeasible S1) (h21 : isSubsignatureOf S2 S1) (h12 : isSubsignatureOf S1 S2) :
    S1 = S2 := by
  have hS2 := subsignature_isFeasible hS1 h21
  have hc : S1.carrier = S2.carrier := TARSKI.extensionality fun x => ⟨fun h => (th10 h12).1 x h, fun h => (th10 h21).1 x h⟩
  have hc' : S1.carrier' = S2.carrier' := TARSKI.extensionality fun x => ⟨fun h => (th10 h12).2 x h, fun h => (th10 h21).2 x h⟩
  have hA : S1.Arity = S2.Arity := TARSKI.extensionality fun x => ⟨fun h => (th11 hS2 h12).2 x h, fun h => (th11 hS1 h21).2 x h⟩
  have hRS : S1.ResultSort = S2.ResultSort := TARSKI.extensionality fun x => ⟨fun h => (th11 hS2 h12).1 x h, fun h => (th11 hS1 h21).1 x h⟩
  cases S1 with | mk ts1 a1 rs1 ha1 hrs1 =>
  cases S2 with | mk ts2 a2 rs2 ha2 hrs2 =>
  cases ts1 with | mk os1 c1' =>
  cases ts2 with | mk os2 c2' =>
  cases os1; cases os2
  dsimp only at hc hc' hA hRS; subst hc; subst hc'; subst hA; subst hRS; rfl

/-- Cluster registration 5: every non-empty `ManySortedSign` has a non-empty `Subsignature`. -/
theorem exists_nonEmpty_subsignature {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ T : MSUALG_1.ManySortedSign.{u}, isSubsignatureOf T S ∧ T.carrier ≠ (∅ : TarskiSet.{u}) :=
  ⟨S, th15 (nonEmpty_isFeasible hSne), hSne⟩

/-- Cluster registration 6: every non-void feasible `ManySortedSign` has a non-void `Subsignature`. -/
theorem exists_nonVoid_subsignature {S : MSUALG_1.ManySortedSign.{u}}
    (hS : isFeasible S) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted) :
    ∃ T : MSUALG_1.ManySortedSign.{u}, isSubsignatureOf T S ∧ STRUCT_0.isNonVoid T.toTwoSorted :=
  ⟨S, th15 hS, hSnv⟩

/-- `INSTALG1:18` (`Th18`) — restricting a morphism `f, g : S → T` to a subsignature `S'` of `S`. -/
theorem th18 {S S' T : MSUALG_1.ManySortedSign.{u}} {f g : TarskiSet.{u}}
    (hSub : isSubsignatureOf S' S) (hfg : PUA2MSS1.formMorphismBetween f g S T) :
    PUA2MSS1.formMorphismBetween (RELAT_1.restrict f S'.carrier) (RELAT_1.restrict g S'.carrier') S' T := by
  have hcomp := PUA2MSS1.th29 hSub hfg
  have hf_eq : RELAT_1.comp (RELAT_1.id S'.carrier) f = RELAT_1.restrict f S'.carrier := RELAT_1.th65.symm
  have hg_eq : RELAT_1.comp (RELAT_1.id S'.carrier') g = RELAT_1.restrict g S'.carrier' := RELAT_1.th65.symm
  rwa [hf_eq, hg_eq] at hcomp

/-- `INSTALG1:19` (`Th19`) — composing a morphism `f, g : S → T'` with `T' is Subsignature of T`. -/
theorem th19 {S T T' : MSUALG_1.ManySortedSign.{u}} {f g : TarskiSet.{u}}
    (hSub : isSubsignatureOf T' T) (hfg : PUA2MSS1.formMorphismBetween f g S T') :
    PUA2MSS1.formMorphismBetween f g S T := by
  have hcomp := PUA2MSS1.th29 hfg hSub
  have hf_eq : RELAT_1.comp f (RELAT_1.id T'.carrier) = f := RELAT_1.th53 hfg.1.1 hfg.2.2.2.2.1
  have hg_eq : RELAT_1.comp g (RELAT_1.id T'.carrier') = g := RELAT_1.th53 hfg.2.1.1 hfg.2.2.2.2.2.1
  rwa [hf_eq, hg_eq] at hcomp

/-- `INSTALG1:20` (`Th20`) — co-restricting a morphism `f, g : S → T` to a subsignature `T'` of `T`
when `rng f ⊆ T'.carrier` and `rng g ⊆ T'.carrier'`. -/
theorem th20 {S T T' : MSUALG_1.ManySortedSign.{u}} {f g : TarskiSet.{u}}
    (hT : isFeasible T) (hSub : isSubsignatureOf T' T)
    (hfg : PUA2MSS1.formMorphismBetween f g S T)
    (hrf : RELAT_1.rng f ⊆ T'.carrier) (hrg : RELAT_1.rng g ⊆ T'.carrier') :
    PUA2MSS1.formMorphismBetween f g S T' := by
  have hT' := subsignature_isFeasible hT hSub
  have ⟨hTA_eq, hTRS_eq⟩ := th12 hT hSub
  refine ⟨hfg.1, hfg.2.1, hfg.2.2.1, hfg.2.2.2.1, hrf, hrg, ?_, ?_⟩
  · rw [hTRS_eq, RELAT_1.th65, ← RELAT_1.th36, RELAT_1.th53 hfg.2.1.1 hrg]
    exact hfg.2.2.2.2.2.2.1
  · intro o p ho hpf hp
    have har := hfg.2.2.2.2.2.2.2 o p ho hpf hp
    have hgo : FUNCT_1.apply g o ∈ T'.carrier' :=
      hrg _ ((FUNCT_1.def3 hfg.2.1.2).mpr ⟨o, hfg.2.2.2.1.symm ▸ ho, rfl⟩)
    rw [hTA_eq, FUNCT_1.th49 (FUNCT_2.functionOf_isFunction T.arity_fn).2 hgo]
    exact har

/-! ## Section 3: Signature Reducts `A|(S1, f, g)` and `A|S1` (Def3–Def4, Reg7, Th21–Th28) -/

/-- `INSTALG1:def 3` (`Def3`) — `A|(S1, f, g)`, the signature reduct of `A : MSAlgebra S2`
along a signature morphism `f, g : S1 → S2`. -/
noncomputable def reduct {S1 S2 : MSUALG_1.ManySortedSign.{u}}
    (A : MSUALG_1.MSAlgebra S2) {f g : TarskiSet.{u}}
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u})) (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u}))
    (hfg : PUA2MSS1.formMorphismBetween f g S1 S2) : MSUALG_1.MSAlgebra S1 where
  Sorts := RELAT_1.comp f A.Sorts
  sorts_ms := by
    have hfun := FUNCT_1.comp_isFunction hfg.1 A.sorts_ms.1
    refine ⟨hfun, TARSKI.extensionality fun s => ⟨fun hs => hfg.2.2.1 ▸ ((FUNCT_1.th11 hfg.1.2).mp hs).1, fun hs => ?_⟩⟩
    exact (FUNCT_1.th11 hfg.1.2).mpr ⟨hfg.2.2.1.symm ▸ hs,
      A.sorts_ms.2.symm ▸ hfg.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.1.2).mpr ⟨s, hfg.2.2.1.symm ▸ hs, rfl⟩)⟩
  Charact := RELAT_1.comp g A.Charact
  charact_msf := by
    have hSorts_ms : PBOOLE.isManySortedSet S1.carrier (RELAT_1.comp f A.Sorts) := by
      have hfun := FUNCT_1.comp_isFunction hfg.1 A.sorts_ms.1
      refine ⟨hfun, TARSKI.extensionality fun s => ⟨fun hs => hfg.2.2.1 ▸ ((FUNCT_1.th11 hfg.1.2).mp hs).1, fun hs => ?_⟩⟩
      exact (FUNCT_1.th11 hfg.1.2).mpr ⟨hfg.2.2.1.symm ▸ hs,
        A.sorts_ms.2.symm ▸ hfg.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.1.2).mpr ⟨s, hfg.2.2.1.symm ▸ hs, rfl⟩)⟩
    have hCfun := FUNCT_1.comp_isFunction hfg.2.1 A.charact_msf.1.1
    have hCdom : RELAT_1.dom (RELAT_1.comp g A.Charact) = S1.carrier' := by
      refine TARSKI.extensionality fun o => ⟨fun ho => hfg.2.2.2.1 ▸ ((FUNCT_1.th11 hfg.2.1.2).mp ho).1, fun ho => ?_⟩
      exact (FUNCT_1.th11 hfg.2.1.2).mpr ⟨hfg.2.2.2.1.symm ▸ ho,
        A.charact_msf.1.2.symm ▸ hfg.2.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.2.1.2).mpr ⟨o, hfg.2.2.2.1.symm ▸ ho, rfl⟩)⟩
    refine ⟨⟨hCfun, hCdom⟩, fun o ho => ?_⟩
    have hgo : FUNCT_1.apply g o ∈ S2.carrier' :=
      hfg.2.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.2.1.2).mpr ⟨o, hfg.2.2.2.1.symm ▸ ho, rfl⟩)
    rw [FUNCT_1.th13 hfg.2.1.2 A.charact_msf.1.1.2 (hfg.2.2.2.1.symm ▸ ho)]
    -- Args match: ((A.Sorts * f)# * S1.Arity).o = (A.Sorts# * S2.Arity).(g.o)
    have hArgs_eq : FUNCT_1.apply (RELAT_1.comp S1.Arity (FINSEQ_2.manySortedProd S1.carrier (RELAT_1.comp f A.Sorts))) o =
        FUNCT_1.apply (RELAT_1.comp S2.Arity (FINSEQ_2.manySortedProd S2.carrier A.Sorts)) (FUNCT_1.apply g o) := by
      have ho1 : o ∈ RELAT_1.dom (RELAT_1.comp S1.Arity (FINSEQ_2.manySortedProd S1.carrier (RELAT_1.comp f A.Sorts))) :=
        (FUNCT_1.th11 (FUNCT_2.functionOf_isFunction S1.arity_fn).2).mpr
          ⟨FUNCT_2.functionOf_dom_eq S1.arity_fn (FINSEQ_1.finSeqs_nonempty S1.carrier) ▸ ho,
           (FINSEQ_2.manySortedProd_isManySortedSet S1.carrier _).2.symm ▸ MSUALG_1.theArityOf_mem ho⟩
      have ho2 : FUNCT_1.apply g o ∈ RELAT_1.dom (RELAT_1.comp S2.Arity (FINSEQ_2.manySortedProd S2.carrier A.Sorts)) :=
        (FUNCT_1.th11 (FUNCT_2.functionOf_isFunction S2.arity_fn).2).mpr
          ⟨FUNCT_2.functionOf_dom_eq S2.arity_fn (FINSEQ_1.finSeqs_nonempty S2.carrier) ▸ hgo,
           (FINSEQ_2.manySortedProd_isManySortedSet S2.carrier _).2.symm ▸ MSUALG_1.theArityOf_mem hgo⟩
      rw [FUNCT_1.th12 (FUNCT_2.functionOf_isFunction S1.arity_fn).2 (FINSEQ_2.manySortedProd_isManySortedSet S1.carrier _).1.2 ho1,
          FUNCT_1.th12 (FUNCT_2.functionOf_isFunction S2.arity_fn).2 (FINSEQ_2.manySortedProd_isManySortedSet S2.carrier _).1.2 ho2]
      change FUNCT_1.apply (FINSEQ_2.manySortedProd S1.carrier (RELAT_1.comp f A.Sorts)) (MSUALG_1.theArityOf S1 o) =
        FUNCT_1.apply (FINSEQ_2.manySortedProd S2.carrier A.Sorts) (MSUALG_1.theArityOf S2 (FUNCT_1.apply g o))
      rw [FINSEQ_2.def5 (MSUALG_1.theArityOf_mem ho), FINSEQ_2.def5 (MSUALG_1.theArityOf_mem hgo)]
      congr 1; unfold MSUALG_1.theArityOf
      rw [← RELAT_1.th36, hfg.2.2.2.2.2.2.2 o (FUNCT_1.apply S1.Arity o) ho ((FINSEQ_1.def11 S1.carrier _).mp (MSUALG_1.theArityOf_mem ho)).1.1 rfl]
    -- Result match: (S1.ResultSort * (f * A.Sorts)).o = (S2.ResultSort * A.Sorts).(g.o)
    have hRes_eq : FUNCT_1.apply (RELAT_1.comp S1.ResultSort (RELAT_1.comp f A.Sorts)) o =
        FUNCT_1.apply (RELAT_1.comp S2.ResultSort A.Sorts) (FUNCT_1.apply g o) := by
      have ho1 : o ∈ RELAT_1.dom S1.ResultSort := FUNCT_2.functionOf_dom_eq S1.resultSort_fn hS1ne ▸ ho
      have ho2 : FUNCT_1.apply g o ∈ RELAT_1.dom S2.ResultSort := FUNCT_2.functionOf_dom_eq S2.resultSort_fn hS2ne ▸ hgo
      rw [← RELAT_1.th36, hfg.2.2.2.2.2.2.1, RELAT_1.th36]
      exact FUNCT_1.th13 hfg.2.1.2 (FUNCT_1.comp_isFunction (FUNCT_2.functionOf_isFunction S2.resultSort_fn) A.sorts_ms.1).2
        (hfg.2.2.2.1.symm ▸ ho)
    rw [hArgs_eq, hRes_eq]
    exact A.charact_msf.2 (FUNCT_1.apply g o) hgo

theorem def3 {S1 S2 : MSUALG_1.ManySortedSign.{u}}
    (A : MSUALG_1.MSAlgebra S2) {f g : TarskiSet.{u}}
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u})) (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u}))
    (hfg : PUA2MSS1.formMorphismBetween f g S1 S2) :
    (reduct A hS1ne hS2ne hfg).Sorts = RELAT_1.comp f A.Sorts ∧
      (reduct A hS1ne hS2ne hfg).Charact = RELAT_1.comp g A.Charact :=
  ⟨rfl, rfl⟩

/-- `INSTALG1:def 4` (`Def4`) — `A|S1`, the subsignature reduct `A|(S1, id S1.carrier, id S1.carrier')`. -/
noncomputable def subReduct {S1 S2 : MSUALG_1.ManySortedSign.{u}}
    (A : MSUALG_1.MSAlgebra S2)
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u})) (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u}))
    (hSub : isSubsignatureOf S1 S2) : MSUALG_1.MSAlgebra S1 :=
  reduct A hS1ne hS2ne hSub

/-- `INSTALG1:21` (`Th21`) — if `A = B`, then `A|(S1, f, g) = B|(S1, f, g)`. -/
theorem th21 {S1 S2 : MSUALG_1.ManySortedSign.{u}} {A B : MSUALG_1.MSAlgebra S2} {f g : TarskiSet.{u}}
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u})) (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u}))
    (hfg : PUA2MSS1.formMorphismBetween f g S1 S2) (hAB : A = B) :
    reduct A hS1ne hS2ne hfg = reduct B hS1ne hS2ne hfg := by
  subst hAB; rfl

/-- `INSTALG1:22` (`Th22`) — if `A` is non-empty, then `A|(S1, f, g)` is non-empty. -/
theorem th22 {S1 S2 : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S2} {f g : TarskiSet.{u}}
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u})) (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u}))
    (hfg : PUA2MSS1.formMorphismBetween f g S1 S2) (hAne : MSUALG_1.isNonEmpty A.toManySorted) :
    MSUALG_1.isNonEmpty (reduct A hS1ne hS2ne hfg).toManySorted := by
  refine (PBOOLE.def13_redef (reduct A hS1ne hS2ne hfg).sorts_ms).mpr fun s hs => ?_
  change FUNCT_1.apply (RELAT_1.comp f A.Sorts) s ≠ ∅
  rw [FUNCT_1.th13 hfg.1.2 A.sorts_ms.1.2 (hfg.2.2.1.symm ▸ hs)]
  have hfs : FUNCT_1.apply f s ∈ S2.carrier :=
    hfg.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.1.2).mpr ⟨s, hfg.2.2.1.symm ▸ hs, rfl⟩)
  exact (PBOOLE.def13_redef A.sorts_ms).mp hAne _ hfs

/-- Cluster registration 7: `A|S1` is non-empty when `A` is non-empty. -/
theorem subReduct_isNonEmpty {S1 S2 : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S2}
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u})) (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u}))
    (hSub : isSubsignatureOf S1 S2) (hAne : MSUALG_1.isNonEmpty A.toManySorted) :
    MSUALG_1.isNonEmpty (subReduct A hS1ne hS2ne hSub).toManySorted :=
  th22 hS1ne hS2ne hSub hAne

/-- `INSTALG1:23` (`Th23`) — if `o2 = g.o1`, then `Den(o1, A|(S1, f, g)) = Den(o2, A)`. -/
theorem th23 {S1 S2 : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S2} {f g o1 o2 : TarskiSet.{u}}
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u})) (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u}))
    (hfg : PUA2MSS1.formMorphismBetween f g S1 S2)
    (ho1 : o1 ∈ S1.carrier') (ho2 : o2 = FUNCT_1.apply g o1) :
    MSUALG_1.Den o1 (reduct A hS1ne hS2ne hfg) = MSUALG_1.Den o2 A := by
  subst ho2
  unfold MSUALG_1.Den
  change FUNCT_1.apply (RELAT_1.comp g A.Charact) o1 = FUNCT_1.apply A.Charact (FUNCT_1.apply g o1)
  exact FUNCT_1.th13 hfg.2.1.2 A.charact_msf.1.1.2 (hfg.2.2.2.1.symm ▸ ho1)

/-- `INSTALG1:24` (`Th24`) — if `o2 = g.o1`, then `Args(o2, A) = Args(o1, A|(S1, f, g))`
and `Result(o1, A|(S1, f, g)) = Result(o2, A)`. -/
theorem th24 {S1 S2 : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S2} {f g o1 o2 : TarskiSet.{u}}
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u})) (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u}))
    (hfg : PUA2MSS1.formMorphismBetween f g S1 S2)
    (ho1 : o1 ∈ S1.carrier') (ho2 : o2 = FUNCT_1.apply g o1) :
    MSUALG_1.Args o2 A = MSUALG_1.Args o1 (reduct A hS1ne hS2ne hfg) ∧
      MSUALG_1.Result o1 (reduct A hS1ne hS2ne hfg) = MSUALG_1.Result o2 A := by
  subst ho2
  have hgo : FUNCT_1.apply g o1 ∈ S2.carrier' :=
    hfg.2.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.2.1.2).mpr ⟨o1, hfg.2.2.2.1.symm ▸ ho1, rfl⟩)
  have h3_1 := PRALG_2.th3 (U0 := reduct A hS1ne hS2ne hfg) hS1ne ho1
  have h3_2 := PRALG_2.th3 (U0 := A) hS2ne hgo
  constructor
  · rw [h3_1.1, h3_2.1]
    change CARD_3.product (RELAT_1.comp (MSUALG_1.theArityOf S2 (FUNCT_1.apply g o1)) A.Sorts) =
      CARD_3.product (RELAT_1.comp (MSUALG_1.theArityOf S1 o1) (RELAT_1.comp f A.Sorts))
    congr 1; unfold MSUALG_1.theArityOf
    rw [← RELAT_1.th36, hfg.2.2.2.2.2.2.2 o1 (FUNCT_1.apply S1.Arity o1) ho1 ((FINSEQ_1.def11 S1.carrier _).mp (MSUALG_1.theArityOf_mem ho1)).1.1 rfl]
  · rw [h3_1.2.2, h3_2.2.2]
    change FUNCT_1.apply (RELAT_1.comp f A.Sorts) (MSUALG_1.theResultSortOf S1 o1) =
      FUNCT_1.apply A.Sorts (MSUALG_1.theResultSortOf S2 (FUNCT_1.apply g o1))
    rw [FUNCT_1.th13 hfg.1.2 A.sorts_ms.1.2 (hfg.2.2.1.symm ▸ MSUALG_1.theResultSortOf_mem hS1ne ho1)]
    congr 1
    have hcomp := congrArg (fun r => FUNCT_1.apply r o1) hfg.2.2.2.2.2.2.1
    rw [FUNCT_1.th13 (FUNCT_2.functionOf_isFunction S1.resultSort_fn).2 hfg.1.2
          (FUNCT_2.functionOf_dom_eq S1.resultSort_fn hS1ne ▸ ho1),
        FUNCT_1.th13 hfg.2.1.2 (FUNCT_2.functionOf_isFunction S2.resultSort_fn).2
          (hfg.2.2.2.1.symm ▸ ho1)] at hcomp
    exact hcomp

/-- `INSTALG1:25` (`Th25`) — `A|(S, id S.carrier, id S.carrier') = A`. -/
theorem th25 {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) :
    reduct A hSne hSne (PUA2MSS1.th28 hSne) = A := by
  have hS : (reduct A hSne hSne (PUA2MSS1.th28 hSne)).Sorts = A.Sorts := by
    change RELAT_1.comp (RELAT_1.id S.carrier) A.Sorts = A.Sorts
    exact RELAT_1.th51 A.sorts_ms.1.1 (A.sorts_ms.2 ▸ fun _ hx => hx)
  have hC : (reduct A hSne hSne (PUA2MSS1.th28 hSne)).Charact = A.Charact := by
    change RELAT_1.comp (RELAT_1.id S.carrier') A.Charact = A.Charact
    exact RELAT_1.th51 A.charact_msf.1.1.1 (A.charact_msf.1.2 ▸ fun _ hx => hx)
  cases A with | mk ms ch hch =>
  cases ms with | mk s hs =>
  dsimp only [reduct] at hS hC ⊢
  congr 1; congr 1

/-- `INSTALG1:26` (`Th26`) — `A|S = A`. -/
theorem th26 {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) :
    subReduct A hSne hSne (th15 (nonEmpty_isFeasible hSne)) = A :=
  th25 A hSne

/-- `INSTALG1:27` (`Th27`) — functoriality of reduct:
`A|(S1, f2 * f1, g2 * g1) = (A|(S2, f2, g2))|(S1, f1, g1)`. -/
theorem th27 {S1 S2 S3 : MSUALG_1.ManySortedSign.{u}}
    (A : MSUALG_1.MSAlgebra S3) {f1 g1 f2 g2 : TarskiSet.{u}}
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u}))
    (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u}))
    (hS3ne : S3.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : PUA2MSS1.formMorphismBetween f1 g1 S1 S2)
    (h2 : PUA2MSS1.formMorphismBetween f2 g2 S2 S3) :
    reduct A hS1ne hS3ne (PUA2MSS1.th29 h1 h2) =
      reduct (reduct A hS2ne hS3ne h2) hS1ne hS2ne h1 := by
  have hS : (reduct A hS1ne hS3ne (PUA2MSS1.th29 h1 h2)).Sorts =
      (reduct (reduct A hS2ne hS3ne h2) hS1ne hS2ne h1).Sorts := RELAT_1.th36
  have hC : (reduct A hS1ne hS3ne (PUA2MSS1.th29 h1 h2)).Charact =
      (reduct (reduct A hS2ne hS3ne h2) hS1ne hS2ne h1).Charact := RELAT_1.th36
  cases hL : reduct A hS1ne hS3ne (PUA2MSS1.th29 h1 h2) with | mk ms1 ch1 hch1 =>
  cases hR : reduct (reduct A hS2ne hS3ne h2) hS1ne hS2ne h1 with | mk ms2 ch2 hch2 =>
  cases ms1; cases ms2
  rw [hL, hR] at hS hC; dsimp only at hS hC
  subst hS; subst hC; rfl

/-- `INSTALG1:28` (`Th28`) — `A|S3 = (A|S2)|S3` for `S3 ⊆ S2 ⊆ S1`. -/
theorem th28 {S1 S2 S3 : MSUALG_1.ManySortedSign.{u}}
    (A : MSUALG_1.MSAlgebra S1)
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u}))
    (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u}))
    (hS3ne : S3.carrier ≠ (∅ : TarskiSet.{u}))
    (h21 : isSubsignatureOf S2 S1) (h32 : isSubsignatureOf S3 S2) :
    subReduct A hS3ne hS1ne (th16 (nonEmpty_isFeasible hS1ne) h21 h32) =
      subReduct (subReduct A hS2ne hS1ne h21) hS3ne hS2ne h32 := by
  have hS : (subReduct A hS3ne hS1ne (th16 (nonEmpty_isFeasible hS1ne) h21 h32)).Sorts =
      (subReduct (subReduct A hS2ne hS1ne h21) hS3ne hS2ne h32).Sorts := by
    change RELAT_1.comp (RELAT_1.id S3.carrier) A.Sorts =
      RELAT_1.comp (RELAT_1.id S3.carrier) (RELAT_1.comp (RELAT_1.id S2.carrier) A.Sorts)
    rw [← RELAT_1.th36, RELAT_1.th53 (FUNCT_1.id_isFunction _).1 ((@RELAT_1.th45 _).2.symm ▸ (th10 h32).1)]
  have hC : (subReduct A hS3ne hS1ne (th16 (nonEmpty_isFeasible hS1ne) h21 h32)).Charact =
      (subReduct (subReduct A hS2ne hS1ne h21) hS3ne hS2ne h32).Charact := by
    change RELAT_1.comp (RELAT_1.id S3.carrier') A.Charact =
      RELAT_1.comp (RELAT_1.id S3.carrier') (RELAT_1.comp (RELAT_1.id S2.carrier') A.Charact)
    rw [← RELAT_1.th36, RELAT_1.th53 (FUNCT_1.id_isFunction _).1 ((@RELAT_1.th45 _).2.symm ▸ (th10 h32).2)]
  have h_ext : ∀ (X Y : MSUALG_1.MSAlgebra S3), X.Sorts = Y.Sorts → X.Charact = Y.Charact → X = Y := by
    intro X Y h1 h2
    cases X with | mk ms1 c1 hc1 =>
    cases Y with | mk ms2 c2 hc2 =>
    cases ms1; cases ms2; dsimp only at h1 h2; subst h1; subst h2; rfl
  exact h_ext _ _ hS hC

/-! ## Section 4: Homomorphisms and Translations under Reducts (Th29–Th38, Lm1) -/

/-- `INSTALG1:29` (`Th29`) — `h * f` is a `ManySortedFunction` between `A1|(S1, f, g)` and `A2|(S1, f, g)`. -/
theorem th29 {S1 S2 : MSUALG_1.ManySortedSign.{u}} {A1 A2 : MSUALG_1.MSAlgebra S2}
    {f g h : TarskiSet.{u}}
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u})) (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u}))
    (hfg : PUA2MSS1.formMorphismBetween f g S1 S2)
    (hh : PBOOLE.isManySortedFunctionOf S2.carrier A1.Sorts A2.Sorts h) :
    PBOOLE.isManySortedFunctionOf S1.carrier
      (reduct A1 hS1ne hS2ne hfg).Sorts (reduct A2 hS1ne hS2ne hfg).Sorts
      (RELAT_1.comp f h) := by
  have hfun := FUNCT_1.comp_isFunction hfg.1 hh.1.1
  have hdom : RELAT_1.dom (RELAT_1.comp f h) = S1.carrier := by
    refine TARSKI.extensionality fun s => ⟨fun hs => hfg.2.2.1 ▸ ((FUNCT_1.th11 hfg.1.2).mp hs).1, fun hs => ?_⟩
    exact (FUNCT_1.th11 hfg.1.2).mpr ⟨hfg.2.2.1.symm ▸ hs,
      hh.1.2.symm ▸ hfg.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.1.2).mpr ⟨s, hfg.2.2.1.symm ▸ hs, rfl⟩)⟩
  refine ⟨⟨hfun, hdom⟩, fun s hs => ?_⟩
  change FUNCT_2.isFunctionOf (FUNCT_1.apply (RELAT_1.comp f h) s)
    (FUNCT_1.apply (RELAT_1.comp f A1.Sorts) s) (FUNCT_1.apply (RELAT_1.comp f A2.Sorts) s)
  rw [FUNCT_1.th13 hfg.1.2 hh.1.1.2 (hfg.2.2.1.symm ▸ hs),
      FUNCT_1.th13 hfg.1.2 A1.sorts_ms.1.2 (hfg.2.2.1.symm ▸ hs),
      FUNCT_1.th13 hfg.1.2 A2.sorts_ms.1.2 (hfg.2.2.1.symm ▸ hs)]
  exact hh.2 (FUNCT_1.apply f s) (hfg.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.1.2).mpr ⟨s, hfg.2.2.1.symm ▸ hs, rfl⟩))

/-- `INSTALG1:30` (`Th30`) — `h | S2.carrier` is a `ManySortedFunction` between `A1|S2` and `A2|S2`. -/
theorem th30 {S1 S2 : MSUALG_1.ManySortedSign.{u}} {A1 A2 : MSUALG_1.MSAlgebra S1} {h : TarskiSet.{u}}
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u})) (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u}))
    (hSub : isSubsignatureOf S2 S1)
    (hh : PBOOLE.isManySortedFunctionOf S1.carrier A1.Sorts A2.Sorts h) :
    PBOOLE.isManySortedFunctionOf S2.carrier
      (subReduct A1 hS2ne hS1ne hSub).Sorts (subReduct A2 hS2ne hS1ne hSub).Sorts
      (RELAT_1.restrict h S2.carrier) := by
  have h1 := th29 hS2ne hS1ne hSub hh
  rwa [← RELAT_1.th65] at h1

/-- `INSTALG1:31` (`Th31`) — `(id A.Sorts) * f = id (A|(S1, f, g)).Sorts`. -/
theorem th31 {S1 S2 : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S2} {f g : TarskiSet.{u}}
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u})) (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u}))
    (hfg : PUA2MSS1.formMorphismBetween f g S1 S2) :
    RELAT_1.comp f (MSUALG_3.msId S2.carrier A.Sorts) =
      MSUALG_3.msId S1.carrier (reduct A hS1ne hS2ne hfg).Sorts := by
  have hId2 : PBOOLE.isManySortedFunctionOf S2.carrier A.Sorts A.Sorts (MSUALG_3.msId S2.carrier A.Sorts) :=
    MSUALG_3.msId_isMSFunOf S2.carrier A.sorts_ms
  have hId1 : PBOOLE.isManySortedFunctionOf S1.carrier (reduct A hS1ne hS2ne hfg).Sorts (reduct A hS1ne hS2ne hfg).Sorts
      (MSUALG_3.msId S1.carrier (reduct A hS1ne hS2ne hfg).Sorts) :=
    MSUALG_3.msId_isMSFunOf S1.carrier (reduct A hS1ne hS2ne hfg).sorts_ms
  have hL := th29 hS1ne hS2ne hfg hId2
  refine FUNCT_1.th2 hL.1.1 hId1.1.1 (hL.1.2.trans hId1.1.2.symm) fun s hs => ?_
  have hs1 : s ∈ S1.carrier := hL.1.2 ▸ hs
  have hfs : FUNCT_1.apply f s ∈ S2.carrier :=
    hfg.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.1.2).mpr ⟨s, hfg.2.2.1.symm ▸ hs1, rfl⟩)
  rw [FUNCT_1.th13 hfg.1.2 hId2.1.1.2 (hfg.2.2.1.symm ▸ hs1)]
  unfold MSUALG_3.msId
  rw [PBOOLE.msLambda_apply _ hfs, PBOOLE.msLambda_apply _ hs1]
  change RELAT_1.id (FUNCT_1.apply A.Sorts (FUNCT_1.apply f s)) =
    RELAT_1.id (FUNCT_1.apply (RELAT_1.comp f A.Sorts) s)
  rw [FUNCT_1.th13 hfg.1.2 A.sorts_ms.1.2 (hfg.2.2.1.symm ▸ hs1)]

/-- `INSTALG1:32` (`Th32`) — `(id A.Sorts) | S2.carrier = id (A|S2).Sorts`. -/
theorem th32 {S1 S2 : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S1}
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u})) (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u}))
    (hSub : isSubsignatureOf S2 S1) :
    RELAT_1.restrict (MSUALG_3.msId S1.carrier A.Sorts) S2.carrier =
      MSUALG_3.msId S2.carrier (subReduct A hS2ne hS1ne hSub).Sorts := by
  rw [RELAT_1.th65]
  exact th31 hS2ne hS1ne hSub

/-- `INSTALG1:33` (`Th33`) — if `h1 = h2 * f`, `o2 = g.o1`, `x2 = x1`, then `h1 # x1 = h2 # x2`. -/
theorem th33 {S1 S2 : MSUALG_1.ManySortedSign.{u}} {A B : MSUALG_1.MSAlgebra S2}
    {f g h1 h2 o1 o2 x1 x2 : TarskiSet.{u}}
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u})) (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u}))
    (hfg : PUA2MSS1.formMorphismBetween f g S1 S2)
    (hh2 : PBOOLE.isManySortedFunctionOf S2.carrier A.Sorts B.Sorts h2)
    (hh1 : PBOOLE.isManySortedFunctionOf S1.carrier
      (reduct A hS1ne hS2ne hfg).Sorts (reduct B hS1ne hS2ne hfg).Sorts h1)
    (heq : h1 = RELAT_1.comp f h2)
    (ho1 : o1 ∈ S1.carrier') (ho2 : o2 = FUNCT_1.apply g o1)
    (hA2 : MSUALG_1.Args o2 A ≠ (∅ : TarskiSet.{u}))
    (hB2 : MSUALG_1.Args o2 B ≠ (∅ : TarskiSet.{u}))
    (hx2 : x2 ∈ MSUALG_1.Args o2 A) (hx1 : x1 ∈ MSUALG_1.Args o1 (reduct A hS1ne hS2ne hfg))
    (hxeq : x2 = x1) :
    MSUALG_3.hashApp (S := S1) o1 h1 x1 = MSUALG_3.hashApp (S := S2) o2 h2 x2 := by
  subst heq; subst ho2; subst hxeq
  have hgo : FUNCT_1.apply g o1 ∈ S2.carrier' :=
    hfg.2.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.2.1.2).mpr ⟨o1, hfg.2.2.2.1.symm ▸ ho1, rfl⟩)
  have hArgsA_eq := (th24 (A := A) hS1ne hS2ne hfg ho1 rfl).1
  have hArgsB_eq := (th24 (A := B) hS1ne hS2ne hfg ho1 rfl).1
  rw [MSUALG_3.hashApp_eq_msApp hS1ne ho1 hh1 hx1 (hArgsA_eq ▸ hA2) (hArgsB_eq ▸ hB2),
      MSUALG_3.hashApp_eq_msApp hS2ne hgo hh2 hx2 hA2 hB2]
  have ha1 : FINSEQ_1.isFinSequenceOf S1.carrier (MSUALG_1.theArityOf S1 o1) :=
    (FINSEQ_1.def11 S1.carrier _).mp (MSUALG_1.theArityOf_mem ho1)
  have har_eq : RELAT_1.comp (MSUALG_1.theArityOf S1 o1) f = MSUALG_1.theArityOf S2 (FUNCT_1.apply g o1) :=
    hfg.2.2.2.2.2.2.2 o1 (FUNCT_1.apply S1.Arity o1) ho1 ha1.1.1 rfl
  have hdom_ar : RELAT_1.dom (MSUALG_1.theArityOf S1 o1) = RELAT_1.dom (MSUALG_1.theArityOf S2 (FUNCT_1.apply g o1)) := by
    rw [← har_eq]
    refine TARSKI.extensionality fun n => ⟨fun hn => ?_, fun hn => ((FUNCT_1.th11 ha1.1.1.2).mp hn).1⟩
    exact (FUNCT_1.th11 ha1.1.1.2).mpr ⟨hn, hfg.2.2.1.symm ▸ ha1.2 _ ((FUNCT_1.def3 ha1.1.1.2).mpr ⟨n, hn, rfl⟩)⟩
  have hf1 := MSUALG_3.msApp_isFunction (S := S1) o1 (RELAT_1.comp f h2) x2
  have hf2 := MSUALG_3.msApp_isFunction (S := S2) (FUNCT_1.apply g o1) h2 x2
  have hd1 := MSUALG_3.msApp_dom (S := S1) o1 (RELAT_1.comp f h2) x2
  have hd2 := MSUALG_3.msApp_dom (S := S2) (FUNCT_1.apply g o1) h2 x2
  refine FUNCT_1.th2 hf1 hf2 (hd1.trans (hdom_ar.trans hd2.symm)) fun n hn => ?_
  have hn1 : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S1 o1) := hd1 ▸ hn
  have hn2 : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S2 (FUNCT_1.apply g o1)) := hdom_ar ▸ hn1
  unfold MSUALG_3.msApp
  rw [PBOOLE.msLambda_apply _ hn1, PBOOLE.msLambda_apply _ hn2]
  have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S1 o1) n ∈ S1.carrier :=
    ha1.2 _ ((FUNCT_1.def3 ha1.1.1.2).mpr ⟨n, hn1, rfl⟩)
  rw [FUNCT_1.th13 hfg.1.2 hh2.1.1.2 (hfg.2.2.1.symm ▸ hsn)]
  rw [← har_eq, FUNCT_1.th13 ha1.1.1.2 hfg.1.2 hn1]

/-- `INSTALG1:34` (`Th34`) — if `h : A1 → A2` is a homomorphism and `A1.Sorts is_transformable_to A2.Sorts`,
then `h * f` is a homomorphism `A1|(S', f, g) → A2|(S', f, g)`. -/
theorem th34 {S S' : MSUALG_1.ManySortedSign.{u}} {A1 A2 : MSUALG_1.MSAlgebra S}
    {f g h : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hS'ne : S'.carrier ≠ (∅ : TarskiSet.{u}))
    (htr : PZFMISC1.is_transformable_to S.carrier A1.Sorts A2.Sorts)
    (hh : PBOOLE.isManySortedFunctionOf S.carrier A1.Sorts A2.Sorts h)
    (hhom : MSUALG_3.isHomomorphism A1 A2 h)
    (hfg : PUA2MSS1.formMorphismBetween f g S' S) :
    ∃ h' : TarskiSet.{u},
      PBOOLE.isManySortedFunctionOf S'.carrier
        (reduct A1 hS'ne hSne hfg).Sorts (reduct A2 hS'ne hSne hfg).Sorts h' ∧
      h' = RELAT_1.comp f h ∧
      MSUALG_3.isHomomorphism (reduct A1 hS'ne hSne hfg) (reduct A2 hS'ne hSne hfg) h' := by
  have hh' := th29 hS'ne hSne hfg hh
  refine ⟨RELAT_1.comp f h, hh', rfl, fun o1 ho1 hA1 x hx => ?_⟩
  have hgo : FUNCT_1.apply g o1 ∈ S.carrier' :=
    hfg.2.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.2.1.2).mpr ⟨o1, hfg.2.2.2.1.symm ▸ ho1, rfl⟩)
  have hArgs1_eq := (th24 (A := A1) hS'ne hSne hfg ho1 rfl).1
  have hx2 : x ∈ MSUALG_1.Args (FUNCT_1.apply g o1) A1 := hArgs1_eq.symm ▸ hx
  have hA1_2 : MSUALG_1.Args (FUNCT_1.apply g o1) A1 ≠ (∅ : TarskiSet.{u}) := hArgs1_eq.symm ▸ hA1
  have hA2_2 : MSUALG_1.Args (FUNCT_1.apply g o1) A2 ≠ (∅ : TarskiSet.{u}) := th2 hSne htr hgo hA1_2
  have hhom_2 := hhom (FUNCT_1.apply g o1) hgo hA1_2 x hx2
  rw [th23 hS'ne hSne hfg ho1 rfl, th23 hS'ne hSne hfg ho1 rfl,
      th33 hS'ne hSne hfg hh hh' rfl ho1 rfl hA1_2 hA2_2 hx2 hx rfl]
  have hres1 : MSUALG_1.theResultSortOf S' o1 ∈ S'.carrier := MSUALG_1.theResultSortOf_mem hS'ne ho1
  rw [FUNCT_1.th13 hfg.1.2 hh.1.1.2 (hfg.2.2.1.symm ▸ hres1)]
  have hres_eq : FUNCT_1.apply f (MSUALG_1.theResultSortOf S' o1) =
      MSUALG_1.theResultSortOf S (FUNCT_1.apply g o1) := by
    have hc := congrArg (fun r => FUNCT_1.apply r o1) hfg.2.2.2.2.2.2.1
    rw [FUNCT_1.th13 (FUNCT_2.functionOf_isFunction S'.resultSort_fn).2 hfg.1.2
          (FUNCT_2.functionOf_dom_eq S'.resultSort_fn hS'ne ▸ ho1),
        FUNCT_1.th13 hfg.2.1.2 (FUNCT_2.functionOf_isFunction S.resultSort_fn).2
          (hfg.2.2.2.1.symm ▸ ho1)] at hc
    exact hc
  rw [hres_eq]
  exact hhom_2

/-- `INSTALG1:35` (`Th35`) — if `h : A1 → A2` is a homomorphism, then `h | S'.carrier` is a
homomorphism `A1|S' → A2|S'`. -/
theorem th35 {S S' : MSUALG_1.ManySortedSign.{u}} {A1 A2 : MSUALG_1.MSAlgebra S} {h : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hS'ne : S'.carrier ≠ (∅ : TarskiSet.{u}))
    (hSub : isSubsignatureOf S' S)
    (htr : PZFMISC1.is_transformable_to S.carrier A1.Sorts A2.Sorts)
    (hh : PBOOLE.isManySortedFunctionOf S.carrier A1.Sorts A2.Sorts h)
    (hhom : MSUALG_3.isHomomorphism A1 A2 h) :
    ∃ h' : TarskiSet.{u},
      PBOOLE.isManySortedFunctionOf S'.carrier
        (subReduct A1 hS'ne hSne hSub).Sorts (subReduct A2 hS'ne hSne hSub).Sorts h' ∧
      h' = RELAT_1.restrict h S'.carrier ∧
      MSUALG_3.isHomomorphism (subReduct A1 hS'ne hSne hSub) (subReduct A2 hS'ne hSne hSub) h' := by
  obtain ⟨h', hh', heq, hhom'⟩ := th34 hSne hS'ne htr hh hhom hSub
  exact ⟨h', hh', heq.trans RELAT_1.th65.symm, hhom'⟩

/-- `INSTALG1:36` (`Th36`) — every elementary translation of `B = A|(S', f, g)` from `s1` to `s2`
is an elementary translation of `A` from `f.s1` to `f.s2`. -/
theorem th36 {S S' : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {B : MSUALG_1.MSAlgebra S'} {f g s1 s2 t : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hS'ne : S'.carrier ≠ (∅ : TarskiSet.{u}))
    (hfg : PUA2MSS1.formMorphismBetween f g S' S)
    (hB : B = reduct A hS'ne hSne hfg)
    (ht : MSUALG_6.isETranslation B s1 s2 t) :
    MSUALG_6.isETranslation A (FUNCT_1.apply f s1) (FUNCT_1.apply f s2) t := by
  subst hB
  rcases ht with ⟨o, ho, hres, i, hi, har, a, hafun, ha, rfl⟩
  have hgo : FUNCT_1.apply g o ∈ S.carrier' :=
    hfg.2.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.2.1.2).mpr ⟨o, hfg.2.2.2.1.symm ▸ ho, rfl⟩)
  have ha_fs : FINSEQ_1.isFinSequenceOf S'.carrier (MSUALG_1.theArityOf S' o) :=
    (FINSEQ_1.def11 S'.carrier _).mp (MSUALG_1.theArityOf_mem ho)
  have har_eq : RELAT_1.comp (MSUALG_1.theArityOf S' o) f = MSUALG_1.theArityOf S (FUNCT_1.apply g o) :=
    hfg.2.2.2.2.2.2.2 o (FUNCT_1.apply S'.Arity o) ho ha_fs.1.1 rfl
  have hres_eq : MSUALG_1.theResultSortOf S (FUNCT_1.apply g o) = FUNCT_1.apply f s2 := by
    rw [← hres]
    have hc := congrArg (fun r => FUNCT_1.apply r o) hfg.2.2.2.2.2.2.1
    rw [FUNCT_1.th13 (FUNCT_2.functionOf_isFunction S'.resultSort_fn).2 hfg.1.2
          (FUNCT_2.functionOf_dom_eq S'.resultSort_fn hS'ne ▸ ho),
        FUNCT_1.th13 hfg.2.1.2 (FUNCT_2.functionOf_isFunction S.resultSort_fn).2
          (hfg.2.2.2.1.symm ▸ ho)] at hc
    exact hc.symm
  have hi2 : i ∈ RELAT_1.dom (MSUALG_1.theArityOf S (FUNCT_1.apply g o)) := by
    rw [← har_eq]
    exact (FUNCT_1.th11 ha_fs.1.1.2).mpr ⟨hi, hfg.2.2.1.symm ▸ ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨i, hi, rfl⟩)⟩
  have har2 : FUNCT_1.apply (MSUALG_1.theArityOf S (FUNCT_1.apply g o)) i = FUNCT_1.apply f s1 := by
    rw [← har_eq, FUNCT_1.th13 ha_fs.1.1.2 hfg.1.2 hi, har]
  have ha2 : a ∈ MSUALG_1.Args (FUNCT_1.apply g o) A :=
    (th24 (A := A) hS'ne hSne hfg ho rfl).1.symm ▸ ha
  refine ⟨FUNCT_1.apply g o, hgo, hres_eq, i, hi2, har2, a, hafun, ha2, ?_⟩
  have h1 := MSUALG_6.def4 o i a (reduct A hS'ne hSne hfg)
  have h2 := MSUALG_6.def4 (FUNCT_1.apply g o) i a A
  have hS1_eq : FUNCT_1.apply (reduct A hS'ne hSne hfg).Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S' o) i) =
      FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S (FUNCT_1.apply g o)) i) := by
    rw [har, har2]
    change FUNCT_1.apply (RELAT_1.comp f A.Sorts) s1 = FUNCT_1.apply A.Sorts (FUNCT_1.apply f s1)
    have hs1 : s1 ∈ S'.carrier := har ▸ ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨i, hi, rfl⟩)
    exact FUNCT_1.th13 hfg.1.2 A.sorts_ms.1.2 (hfg.2.2.1.symm ▸ hs1)
  refine FUNCT_1.th2 h1.1 h2.1 (h1.2.1.trans (hS1_eq.trans h2.2.1.symm)) fun x hx => ?_
  have hx1 : x ∈ FUNCT_1.apply (reduct A hS'ne hSne hfg).Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S' o) i) :=
    h1.2.1 ▸ hx
  have hx2 : x ∈ FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S (FUNCT_1.apply g o)) i) :=
    hS1_eq ▸ hx1
  rw [h1.2.2 x hx1, h2.2.2 x hx2, th23 hS'ne hSne hfg ho rfl]

/-- `INSTALG1:Lm1` — if `TranslationRel S' reduces s1, s2`, then `TranslationRel S reduces f.s1, f.s2`
and every `Translation of B, s1, s2` (with `B = A|(S', f, g)`) is a `Translation of A, f.s1, f.s2`. -/
theorem lm1 {S S' : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {B : MSUALG_1.MSAlgebra S'} {f g s1 s2 : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hS'ne : S'.carrier ≠ (∅ : TarskiSet.{u}))
    (hfg : PUA2MSS1.formMorphismBetween f g S' S)
    (hB : B = reduct A hS'ne hSne hfg)
    (hred : REWRITE1.reduces (MSUALG_6.TranslationRel S') s1 s2) :
    REWRITE1.reduces (MSUALG_6.TranslationRel S) (FUNCT_1.apply f s1) (FUNCT_1.apply f s2) ∧
      ∀ t, MSUALG_6.isTranslation B s1 s2 t →
        MSUALG_6.isTranslation A (FUNCT_1.apply f s1) (FUNCT_1.apply f s2) t := by
  have hstep : ∀ u v, TARSKI.pair u v ∈ MSUALG_6.TranslationRel S' →
      TARSKI.pair (FUNCT_1.apply f u) (FUNCT_1.apply f v) ∈ MSUALG_6.TranslationRel S := by
    intro u v huv
    have hu : u ∈ S'.carrier := (ZFMISC_1.th87.mp (MSUALG_6.TranslationRel_isRelationOf S' _ huv)).1
    have hv : v ∈ S'.carrier := (ZFMISC_1.th87.mp (MSUALG_6.TranslationRel_isRelationOf S' _ huv)).2
    rcases (MSUALG_6.def3 hu hv).mp huv with ⟨o, ho, hres, i, hi, har⟩
    have hfu : FUNCT_1.apply f u ∈ S.carrier := hfg.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.1.2).mpr ⟨u, hfg.2.2.1.symm ▸ hu, rfl⟩)
    have hfv : FUNCT_1.apply f v ∈ S.carrier := hfg.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.1.2).mpr ⟨v, hfg.2.2.1.symm ▸ hv, rfl⟩)
    have hgo : FUNCT_1.apply g o ∈ S.carrier' := hfg.2.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.2.1.2).mpr ⟨o, hfg.2.2.2.1.symm ▸ ho, rfl⟩)
    have ha_fs : FINSEQ_1.isFinSequenceOf S'.carrier (MSUALG_1.theArityOf S' o) :=
      (FINSEQ_1.def11 S'.carrier _).mp (MSUALG_1.theArityOf_mem ho)
    have har_eq : RELAT_1.comp (MSUALG_1.theArityOf S' o) f = MSUALG_1.theArityOf S (FUNCT_1.apply g o) :=
      hfg.2.2.2.2.2.2.2 o (FUNCT_1.apply S'.Arity o) ho ha_fs.1.1 rfl
    have hres_eq : MSUALG_1.theResultSortOf S (FUNCT_1.apply g o) = FUNCT_1.apply f v := by
      rw [← hres]
      have hc := congrArg (fun r => FUNCT_1.apply r o) hfg.2.2.2.2.2.2.1
      rw [FUNCT_1.th13 (FUNCT_2.functionOf_isFunction S'.resultSort_fn).2 hfg.1.2
            (FUNCT_2.functionOf_dom_eq S'.resultSort_fn hS'ne ▸ ho),
          FUNCT_1.th13 hfg.2.1.2 (FUNCT_2.functionOf_isFunction S.resultSort_fn).2
            (hfg.2.2.2.1.symm ▸ ho)] at hc
      exact hc.symm
    have hi2 : i ∈ RELAT_1.dom (MSUALG_1.theArityOf S (FUNCT_1.apply g o)) := by
      rw [← har_eq]
      exact (FUNCT_1.th11 ha_fs.1.1.2).mpr ⟨hi, hfg.2.2.1.symm ▸ (har ▸ hu)⟩
    have har2 : FUNCT_1.apply (MSUALG_1.theArityOf S (FUNCT_1.apply g o)) i = FUNCT_1.apply f u := by
      rw [← har_eq, FUNCT_1.th13 ha_fs.1.1.2 hfg.1.2 hi, har]
    exact (MSUALG_6.def3 hfu hfv).mpr ⟨FUNCT_1.apply g o, hgo, hres_eq, i, hi2, har2⟩
  constructor
  · rcases (REWRITE1.th11 _ _ _).mp hred with ⟨p, hp_fs, hp_pos, hp1, hpl, hsteps⟩
    let q := PBOOLE.msLambda (RELAT_1.dom p) (fun k => FUNCT_1.apply f (FUNCT_1.apply p k))
    have hq_ms := PBOOLE.msLambda_isManySortedSet (RELAT_1.dom p) (fun k => FUNCT_1.apply f (FUNCT_1.apply p k))
    have hq_fs : FINSEQ_1.isFinSequence q := by
      refine ⟨hq_ms.1, ?_⟩
      rcases hp_fs.2 with ⟨n, hn, hdom⟩
      exact ⟨n, hn, hq_ms.2.trans hdom⟩
    have hq_len : FINSEQ_1.len q = FINSEQ_1.len p :=
      FINSEQ_1.len_eq_of_dom hq_fs (FINSEQ_1.len_isNatural hp_fs) (hq_ms.2.trans (FINSEQ_1.def3 hp_fs).symm)
    have hlen_ne0 : FINSEQ_1.len p ≠ (∅ : TarskiSet.{u}) := fun h0 => by
      rw [h0] at hp_pos; exact hp_pos.2 rfl
    have hl_dom : FINSEQ_1.len p ∈ RELAT_1.dom p := by
      rw [← FINSEQ_1.def3 hp_fs]
      exact (FINSEQ_1.th3 (FINSEQ_1.len_isNatural hp_fs)).resolve_left hlen_ne0
    have h1_dom : FUNCT_3.one ∈ RELAT_1.dom p := by
      rw [← FINSEQ_1.def3 hp_fs]
      have hl_mem := (FINSEQ_1.th1 (FINSEQ_1.len_isNatural hp_fs)).mp (FINSEQ_1.def3 hp_fs ▸ hl_dom)
      have h1N : ORDINAL1.isNatural FUNCT_3.one := by
        have h1eq : FUNCT_3.one = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
          unfold FUNCT_3.one ORDINAL1.succ
          exact TARSKI.th1 fun z => by
            rw [XBOOLE_0.def3]; exact ⟨fun hz => Or.inr hz, fun h => h.elim (fun h0 => False.elim ((XBOOLE_0.empty_iff z).mp h0)) id⟩
        rw [h1eq]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural
      exact (FINSEQ_1.th1 h1N).mpr ⟨XXREAL_0.le_refl (XXREAL_0.natural_isExtReal h1N), hl_mem.1⟩
    refine (REWRITE1.th11 _ _ _).mpr ⟨q, hq_fs, hq_len.symm ▸ hp_pos, ?_, ?_, ?_⟩
    · rw [PBOOLE.msLambda_apply _ h1_dom, hp1]
    · rw [hq_len, PBOOLE.msLambda_apply _ hl_dom, hpl]
    · intro i hiN hi hi1
      have hi_p : i ∈ RELAT_1.dom p := hq_ms.2 ▸ hi
      have hi1_p : XCMPLX_0.add i FUNCT_3.one ∈ RELAT_1.dom p := hq_ms.2 ▸ hi1
      rw [PBOOLE.msLambda_apply _ hi_p, PBOOLE.msLambda_apply _ hi1_p]
      exact hstep _ _ (hsteps i hiN hi_p hi1_p)
  · intro t ⟨hfn, hchain⟩
    have hchainA : ∀ u v w, MSUALG_6.isTranslationChain B u v w →
        MSUALG_6.isTranslationChain A (FUNCT_1.apply f u) (FUNCT_1.apply f v) w := by
      intro u v w hc
      induction hc with
      | refl hs =>
        have hfs : FUNCT_1.apply f u ∈ S.carrier :=
          hfg.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.1.2).mpr ⟨u, hfg.2.2.1.symm ▸ hs, rfl⟩)
        have hBs : FUNCT_1.apply B.Sorts u = FUNCT_1.apply A.Sorts (FUNCT_1.apply f u) := by
          rw [hB]; exact FUNCT_1.th13 hfg.1.2 A.sorts_ms.1.2 (hfg.2.2.1.symm ▸ hs)
        rw [hBs]
        exact MSUALG_6.isTranslationChain.refl _ hfs
      | step hu hv hw _ het ih =>
        have hfu : FUNCT_1.apply f _ ∈ S.carrier := hfg.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.1.2).mpr ⟨_, hfg.2.2.1.symm ▸ hu, rfl⟩)
        have hfv : FUNCT_1.apply f _ ∈ S.carrier := hfg.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.1.2).mpr ⟨_, hfg.2.2.1.symm ▸ hv, rfl⟩)
        have hfw : FUNCT_1.apply f _ ∈ S.carrier := hfg.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.1.2).mpr ⟨_, hfg.2.2.1.symm ▸ hw, rfl⟩)
        exact MSUALG_6.isTranslationChain.step hfu hfv hfw ih (th36 hSne hS'ne hfg hB het)
    have hBs1 : FUNCT_1.apply B.Sorts s1 = FUNCT_1.apply A.Sorts (FUNCT_1.apply f s1) := by
      have hs1 : s1 ∈ S'.carrier := by
        cases hchain with
        | refl hs => exact hs
        | step hs _ _ _ _ => exact hs
      rw [hB]; exact FUNCT_1.th13 hfg.1.2 A.sorts_ms.1.2 (hfg.2.2.1.symm ▸ hs1)
    have hBs2 : FUNCT_1.apply B.Sorts s2 = FUNCT_1.apply A.Sorts (FUNCT_1.apply f s2) := by
      have hs2 : s2 ∈ S'.carrier := by
        cases hchain with
        | refl hs => exact hs
        | step _ _ hs _ _ => exact hs
      rw [hB]; exact FUNCT_1.th13 hfg.1.2 A.sorts_ms.1.2 (hfg.2.2.1.symm ▸ hs2)
    rw [hBs1, hBs2] at hfn
    exact ⟨hfn, hchainA s1 s2 t hchain⟩

/-- `INSTALG1:37` (`Th37`) — if `TranslationRel S' reduces s1, s2`, then `TranslationRel S reduces f.s1, f.s2`. -/
theorem th37 {S S' : MSUALG_1.ManySortedSign.{u}} {f g s1 s2 : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hS'ne : S'.carrier ≠ (∅ : TarskiSet.{u}))
    (hfg : PUA2MSS1.formMorphismBetween f g S' S)
    (hred : REWRITE1.reduces (MSUALG_6.TranslationRel S') s1 s2) :
    REWRITE1.reduces (MSUALG_6.TranslationRel S) (FUNCT_1.apply f s1) (FUNCT_1.apply f s2) := by
  let A : MSUALG_1.MSAlgebra S := {
    Sorts := FUNCOP_1.mapsTo S.carrier (TARSKI.singleton (∅ : TarskiSet.{u}))
    sorts_ms := ⟨FUNCOP_1.mapsTo_isFunction S.carrier _, (FUNCOP_1.th13 S.carrier _).1⟩
    Charact := PBOOLE.msLambda S.carrier' (fun o =>
      FUNCOP_1.mapsTo (FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier
        (FUNCOP_1.mapsTo S.carrier (TARSKI.singleton (∅ : TarskiSet.{u}))))) o) (∅ : TarskiSet.{u}))
    charact_msf := by
      let Sorts := FUNCOP_1.mapsTo S.carrier (TARSKI.singleton (∅ : TarskiSet.{u}))
      have hSorts_ms : PBOOLE.isManySortedSet S.carrier Sorts :=
        ⟨FUNCOP_1.mapsTo_isFunction S.carrier _, (FUNCOP_1.th13 S.carrier _).1⟩
      refine ⟨PBOOLE.msLambda_isManySortedSet S.carrier' _, fun o ho => ?_⟩
      rw [PBOOLE.msLambda_apply _ ho]
      have hRo : FUNCT_1.apply (RELAT_1.comp S.ResultSort Sorts) o = TARSKI.singleton (∅ : TarskiSet.{u}) := by
        have hdomR := (MSUALG_1.comp_isManySortedSet hSne S.resultSort_fn hSorts_ms).2
        rw [FUNCT_1.th12 (FUNCT_2.functionOf_isFunction S.resultSort_fn).2 hSorts_ms.1.2 (hdomR.symm ▸ ho)]
        exact FUNCOP_1.th7 (MSUALG_1.theResultSortOf_mem hSne ho)
      rw [hRo]
      refine FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction _ ∅) (FUNCOP_1.th13 _ ∅).1 fun y hy => ?_
      rcases (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction _ ∅).2).mp hy with ⟨x, hx, rfl⟩
      rw [(FUNCOP_1.th13 _ ∅).1] at hx; rw [FUNCOP_1.th7 hx]; exact (TARSKI.singleton_iff _ _).mpr rfl
  }
  exact (lm1 hSne hS'ne hfg (A := A) (B := reduct A hS'ne hSne hfg) rfl hred).1

/-- `INSTALG1:38` (`Th38`) — every `Translation` of `B = A|(S', f, g)` from `s1` to `s2` is a
`Translation` of `A` from `f.s1` to `f.s2`. -/
theorem th38 {S S' : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {B : MSUALG_1.MSAlgebra S'} {f g s1 s2 t : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hS'ne : S'.carrier ≠ (∅ : TarskiSet.{u}))
    (hfg : PUA2MSS1.formMorphismBetween f g S' S)
    (hB : B = reduct A hS'ne hSne hfg)
    (hred : REWRITE1.reduces (MSUALG_6.TranslationRel S') s1 s2)
    (ht : MSUALG_6.isTranslation B s1 s2 t) :
    MSUALG_6.isTranslation A (FUNCT_1.apply f s1) (FUNCT_1.apply f s2) t :=
  (lm1 hSne hS'ne hfg hB hred).2 t ht

/-! ## Section 5: Translating Homomorphisms `hom(f, g, X, S1, S2)` (sch_GenFuncEx, Th39, Def5, Th40–Th44) -/

/-- `INSTALG1:sch 1` (`GenFuncEx`) — extending a function `F(x, s) ∈ A.Sorts.s` on variables to a
homomorphism `FreeMSA X → A`. -/
theorem sch_GenFuncEx {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {X : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : MSAFREE.isNonEmptyMS X)
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ s, s ∈ S.carrier → ∀ x, x ∈ FUNCT_1.apply X s → F x s ∈ FUNCT_1.apply A.Sorts s) :
    ∃ h : TarskiSet.{u},
      PBOOLE.isManySortedFunctionOf S.carrier (MSAFREE.FreeMSA hSne hvoid hXms hXne).Sorts A.Sorts h ∧
      MSUALG_3.isHomomorphism (MSAFREE.FreeMSA hSne hvoid hXms hXne) A h ∧
      ∀ s, s ∈ S.carrier → ∀ x, x ∈ FUNCT_1.apply X s →
        FUNCT_1.apply (FUNCT_1.apply h s) (TREES_4.rootTree (TARSKI.pair x s)) = F x s := by
  let gAt : TarskiSet.{u} → TarskiSet.{u} := fun s =>
    PBOOLE.msLambda (MSAFREE.FreeGenAt S X s) (fun t => F (XTUPLE_0.fst (FUNCT_1.apply t (∅ : TarskiSet.{u}))) s)
  let G := PBOOLE.msLambda S.carrier gAt
  have hG_msf : PBOOLE.isManySortedFunctionOf S.carrier (MSAFREE.FreeGen S X) A.Sorts G := by
    refine ⟨PBOOLE.msLambda_isManySortedSet S.carrier gAt, fun s hs => ?_⟩
    rw [PBOOLE.msLambda_apply gAt hs, MSAFREE.FreeGen_apply hs]
    have hms_s := PBOOLE.msLambda_isManySortedSet (MSAFREE.FreeGenAt S X s)
      (fun t => F (XTUPLE_0.fst (FUNCT_1.apply t (∅ : TarskiSet.{u}))) s)
    refine FUNCT_2.functionOf_of hms_s.1 hms_s.2 fun y hy => ?_
    rcases (FUNCT_1.def3 hms_s.1.2).mp hy with ⟨t, ht, rfl⟩
    rw [hms_s.2] at ht
    rw [PBOOLE.msLambda_apply _ ht]
    obtain ⟨x, hx, rfl⟩ := (MSAFREE.FreeGenAt_mem hvoid hXms hs).mp ht
    rw [(TREES_4.th3 _).2, (MCART_1.th7 x s).1]
    exact hF s hs x hx
  obtain ⟨h, hh_msf, hh_hom, hh_ext⟩ := MSAFREE.th16 hSne hvoid hXms hXne A hAne G hG_msf
  refine ⟨h, hh_msf, hh_hom, fun s hs x hx => ?_⟩
  have ht : TREES_4.rootTree (TARSKI.pair x s) ∈ MSAFREE.FreeGenAt S X s :=
    (MSAFREE.FreeGenAt_mem hvoid hXms hs).mpr ⟨x, hx, rfl⟩
  have heq_s := congrArg (fun r => FUNCT_1.apply r s) hh_ext
  rw [MSAFREE.msRestrict_apply hs, PBOOLE.msLambda_apply gAt hs, MSAFREE.FreeGen_apply hs] at heq_s
  have hv := congrArg (fun r => FUNCT_1.apply r (TREES_4.rootTree (TARSKI.pair x s))) heq_s
  rw [FUNCT_1.th49 (FUNCT_2.functionOf_isFunction (hh_msf.2 s hs)).2 ht,
      PBOOLE.msLambda_apply _ ht, (TREES_4.th3 _).2, (MCART_1.th7 x s).1] at hv
  exact hv

/-- `INSTALG1:39` (`Th39`) — for `C ⊆ A`, `i ∈ I`, and `x ∈ C.i`, `(F||C).i.x = F.i.x`. -/
theorem th39 {I A B C F i x : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunctionOf I A B F)
    (hi : i ∈ I) (hx : x ∈ FUNCT_1.apply C i) :
    FUNCT_1.apply (FUNCT_1.apply (MSAFREE.msRestrict I F C) i) x =
      FUNCT_1.apply (FUNCT_1.apply F i) x := by
  rw [MSAFREE.msRestrict_apply hi]
  exact FUNCT_1.th49 (FUNCT_2.functionOf_isFunction (hF.2 i hi)).2 hx

/-- Helper: `X * f` is a non-empty `ManySortedSet` of `S1.carrier`. -/
theorem comp_isManySortedSet_nonEmpty {S1 S2 : MSUALG_1.ManySortedSign.{u}}
    {X f g : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet S2.carrier X) (hXne : MSAFREE.isNonEmptyMS X)
    (hfg : PUA2MSS1.formMorphismBetween f g S1 S2) :
    PBOOLE.isManySortedSet S1.carrier (RELAT_1.comp f X) ∧
      MSAFREE.isNonEmptyMS (RELAT_1.comp f X) := by
  have hfun := FUNCT_1.comp_isFunction hfg.1 hXms.1
  have hdom : RELAT_1.dom (RELAT_1.comp f X) = S1.carrier := by
    refine TARSKI.extensionality fun s => ⟨fun hs => hfg.2.2.1 ▸ ((FUNCT_1.th11 hfg.1.2).mp hs).1, fun hs => ?_⟩
    exact (FUNCT_1.th11 hfg.1.2).mpr ⟨hfg.2.2.1.symm ▸ hs,
      hXms.2.symm ▸ hfg.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.1.2).mpr ⟨s, hfg.2.2.1.symm ▸ hs, rfl⟩)⟩
  refine ⟨⟨hfun, hdom⟩, (PBOOLE.def13_redef ⟨hfun, hdom⟩).mpr fun s hs => ?_⟩
  rw [FUNCT_1.th13 hfg.1.2 hXms.1.2 (hfg.2.2.1.symm ▸ hs)]
  have hfs : FUNCT_1.apply f s ∈ S2.carrier :=
    hfg.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.1.2).mpr ⟨s, hfg.2.2.1.symm ▸ hs, rfl⟩)
  exact (PBOOLE.def13_redef hXms).mp hXne _ hfs

/-- Existence for `INSTALG1:def 5` (`hom(f, g, X, S1, S2)`). -/
theorem hom_exists {S1 S2 : MSUALG_1.ManySortedSign.{u}}
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u})) (hS1v : S1.carrier' ≠ (∅ : TarskiSet.{u}))
    (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u})) (hS2v : S2.carrier' ≠ (∅ : TarskiSet.{u}))
    {X f g : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet S2.carrier X) (hXne : MSAFREE.isNonEmptyMS X)
    (hfg : PUA2MSS1.formMorphismBetween f g S1 S2) :
    ∃ H : TarskiSet.{u},
      PBOOLE.isManySortedFunctionOf S1.carrier
        (MSAFREE.FreeMSA hS1ne hS1v (comp_isManySortedSet_nonEmpty hXms hXne hfg).1
          (comp_isManySortedSet_nonEmpty hXms hXne hfg).2).Sorts
        (reduct (MSAFREE.FreeMSA hS2ne hS2v hXms hXne) hS1ne hS2ne hfg).Sorts H ∧
      MSUALG_3.isHomomorphism
        (MSAFREE.FreeMSA hS1ne hS1v (comp_isManySortedSet_nonEmpty hXms hXne hfg).1
          (comp_isManySortedSet_nonEmpty hXms hXne hfg).2)
        (reduct (MSAFREE.FreeMSA hS2ne hS2v hXms hXne) hS1ne hS2ne hfg) H ∧
      ∀ s, s ∈ S1.carrier → ∀ x, x ∈ FUNCT_1.apply (RELAT_1.comp f X) s →
        FUNCT_1.apply (FUNCT_1.apply H s) (TREES_4.rootTree (TARSKI.pair x s)) =
          TREES_4.rootTree (TARSKI.pair x (FUNCT_1.apply f s)) := by
  have hRed_ne : MSUALG_1.isNonEmpty (reduct (MSAFREE.FreeMSA hS2ne hS2v hXms hXne) hS1ne hS2ne hfg).toManySorted :=
    th22 hS1ne hS2ne hfg (MSAFREE.FreeMSA_isNonEmpty hS2ne hS2v hXms hXne)
  refine sch_GenFuncEx hS1ne hS1v hRed_ne
    (comp_isManySortedSet_nonEmpty hXms hXne hfg).1 (comp_isManySortedSet_nonEmpty hXms hXne hfg).2
    (fun x s => TREES_4.rootTree (TARSKI.pair x (FUNCT_1.apply f s))) fun s hs x hx => ?_
  have hfs : FUNCT_1.apply f s ∈ S2.carrier :=
    hfg.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.1.2).mpr ⟨s, hfg.2.2.1.symm ▸ hs, rfl⟩)
  rw [FUNCT_1.th13 hfg.1.2 hXms.1.2 (hfg.2.2.1.symm ▸ hs)] at hx
  change TREES_4.rootTree (TARSKI.pair x (FUNCT_1.apply f s)) ∈
    FUNCT_1.apply (RELAT_1.comp f (MSAFREE.FreeSort S2 X)) s
  rw [FUNCT_1.th13 hfg.1.2 (MSAFREE.FreeSort_isManySortedSet S2 X).1.2 (hfg.2.2.1.symm ▸ hs),
      MSAFREE.FreeSort_apply hfs]
  exact MSAFREE.FreeGenAt_subset S2 X (FUNCT_1.apply f s) _
    ((MSAFREE.FreeGenAt_mem hS2v hXms hfs).mpr ⟨x, hx, rfl⟩)

/-- `INSTALG1:def 5` (`Def5`) — `hom(f, g, X, S1, S2)`, the unique translating homomorphism
`FreeMSA(X * f) → (FreeMSA X)|(S1, f, g)` sending `root-tree [x, s] ↦ root-tree [x, f.s]`. -/
noncomputable def hom {S1 S2 : MSUALG_1.ManySortedSign.{u}}
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u})) (hS1v : S1.carrier' ≠ (∅ : TarskiSet.{u}))
    (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u})) (hS2v : S2.carrier' ≠ (∅ : TarskiSet.{u}))
    {X f g : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet S2.carrier X) (hXne : MSAFREE.isNonEmptyMS X)
    (hfg : PUA2MSS1.formMorphismBetween f g S1 S2) : TarskiSet.{u} :=
  Classical.choose (hom_exists hS1ne hS1v hS2ne hS2v hXms hXne hfg)

theorem def5 {S1 S2 : MSUALG_1.ManySortedSign.{u}}
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u})) (hS1v : S1.carrier' ≠ (∅ : TarskiSet.{u}))
    (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u})) (hS2v : S2.carrier' ≠ (∅ : TarskiSet.{u}))
    {X f g : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet S2.carrier X) (hXne : MSAFREE.isNonEmptyMS X)
    (hfg : PUA2MSS1.formMorphismBetween f g S1 S2) :
    PBOOLE.isManySortedFunctionOf S1.carrier
      (MSAFREE.FreeMSA hS1ne hS1v (comp_isManySortedSet_nonEmpty hXms hXne hfg).1
        (comp_isManySortedSet_nonEmpty hXms hXne hfg).2).Sorts
      (reduct (MSAFREE.FreeMSA hS2ne hS2v hXms hXne) hS1ne hS2ne hfg).Sorts
      (hom hS1ne hS1v hS2ne hS2v hXms hXne hfg) ∧
    MSUALG_3.isHomomorphism
      (MSAFREE.FreeMSA hS1ne hS1v (comp_isManySortedSet_nonEmpty hXms hXne hfg).1
        (comp_isManySortedSet_nonEmpty hXms hXne hfg).2)
      (reduct (MSAFREE.FreeMSA hS2ne hS2v hXms hXne) hS1ne hS2ne hfg)
      (hom hS1ne hS1v hS2ne hS2v hXms hXne hfg) ∧
    ∀ s, s ∈ S1.carrier → ∀ x, x ∈ FUNCT_1.apply (RELAT_1.comp f X) s →
      FUNCT_1.apply (FUNCT_1.apply (hom hS1ne hS1v hS2ne hS2v hXms hXne hfg) s)
        (TREES_4.rootTree (TARSKI.pair x s)) =
        TREES_4.rootTree (TARSKI.pair x (FUNCT_1.apply f s)) :=
  Classical.choose_spec (hom_exists hS1ne hS1v hS2ne hS2v hXms hXne hfg)

/-- Uniqueness for `INSTALG1:def 5`: any homomorphism `G : FreeMSA(X * f) → (FreeMSA X)|(S1, f, g)`
sending `root-tree [x, s] ↦ root-tree [x, f.s]` equals `hom(f, g, X, S1, S2)`. -/
theorem hom_unique {S1 S2 : MSUALG_1.ManySortedSign.{u}}
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u})) (hS1v : S1.carrier' ≠ (∅ : TarskiSet.{u}))
    (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u})) (hS2v : S2.carrier' ≠ (∅ : TarskiSet.{u}))
    {X f g G : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet S2.carrier X) (hXne : MSAFREE.isNonEmptyMS X)
    (hfg : PUA2MSS1.formMorphismBetween f g S1 S2)
    (hG_msf : PBOOLE.isManySortedFunctionOf S1.carrier
      (MSAFREE.FreeMSA hS1ne hS1v (comp_isManySortedSet_nonEmpty hXms hXne hfg).1
        (comp_isManySortedSet_nonEmpty hXms hXne hfg).2).Sorts
      (reduct (MSAFREE.FreeMSA hS2ne hS2v hXms hXne) hS1ne hS2ne hfg).Sorts G)
    (hG_hom : MSUALG_3.isHomomorphism
      (MSAFREE.FreeMSA hS1ne hS1v (comp_isManySortedSet_nonEmpty hXms hXne hfg).1
        (comp_isManySortedSet_nonEmpty hXms hXne hfg).2)
      (reduct (MSAFREE.FreeMSA hS2ne hS2v hXms hXne) hS1ne hS2ne hfg) G)
    (hG_val : ∀ s, s ∈ S1.carrier → ∀ x, x ∈ FUNCT_1.apply (RELAT_1.comp f X) s →
      FUNCT_1.apply (FUNCT_1.apply G s) (TREES_4.rootTree (TARSKI.pair x s)) =
        TREES_4.rootTree (TARSKI.pair x (FUNCT_1.apply f s))) :
    G = hom hS1ne hS1v hS2ne hS2v hXms hXne hfg := by
  have hD := def5 hS1ne hS1v hS2ne hS2v hXms hXne hfg
  have hRed_ne := th22 hS1ne hS2ne hfg (MSAFREE.FreeMSA_isNonEmpty hS2ne hS2v hXms hXne)
  have hXf := comp_isManySortedSet_nonEmpty hXms hXne hfg
  refine EXTENS_1.th14 hS1ne hS1v hXf.1 hXf.2 hRed_ne hG_msf hD.1 hG_hom hD.2.1 ?_
  have h1 := Classical.choose_spec (MSAFREE.mkFunc_exists S1.carrier (fun s => RELAT_1.restrict (FUNCT_1.apply G s) (FUNCT_1.apply (MSAFREE.FreeGen S1 (RELAT_1.comp f X)) s)))
  have h2 := Classical.choose_spec (MSAFREE.mkFunc_exists S1.carrier (fun s => RELAT_1.restrict (FUNCT_1.apply (hom hS1ne hS1v hS2ne hS2v hXms hXne hfg) s) (FUNCT_1.apply (MSAFREE.FreeGen S1 (RELAT_1.comp f X)) s)))
  refine FUNCT_1.th2 h1.1 h2.1 (h1.2.1.trans h2.2.1.symm) fun s hs => ?_
  have hs1 : s ∈ S1.carrier := h1.2.1 ▸ hs
  have hGs_fun := FUNCT_2.functionOf_isFunction (hG_msf.2 s hs1)
  have hHs_fun := FUNCT_2.functionOf_isFunction (hD.1.2 s hs1)
  have hRs_ne := (PBOOLE.def13_redef (reduct (MSAFREE.FreeMSA hS2ne hS2v hXms hXne) hS1ne hS2ne hfg).sorts_ms).mp hRed_ne s hs1
  have hGs_dom := FUNCT_2.functionOf_dom_eq (hG_msf.2 s hs1) hRs_ne
  have hHs_dom := FUNCT_2.functionOf_dom_eq (hD.1.2 s hs1) hRs_ne
  have hFG_sub : FUNCT_1.apply (MSAFREE.FreeGen S1 (RELAT_1.comp f X)) s ⊆
      FUNCT_1.apply (MSAFREE.FreeMSA hS1ne hS1v hXf.1 hXf.2).Sorts s := by
    rw [MSAFREE.FreeGen_apply hs1]
    change MSAFREE.FreeGenAt S1 (RELAT_1.comp f X) s ⊆ FUNCT_1.apply (MSAFREE.FreeSort S1 (RELAT_1.comp f X)) s
    rw [MSAFREE.FreeSort_apply hs1]
    exact MSAFREE.FreeGenAt_subset S1 (RELAT_1.comp f X) s
  rw [MSAFREE.msRestrict_apply hs1, MSAFREE.msRestrict_apply hs1]
  have hr1_dom : RELAT_1.dom (RELAT_1.restrict (FUNCT_1.apply G s) (FUNCT_1.apply (MSAFREE.FreeGen S1 (RELAT_1.comp f X)) s)) =
      FUNCT_1.apply (MSAFREE.FreeGen S1 (RELAT_1.comp f X)) s := by
    rw [RELAT_1.th61, hGs_dom, XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hFG_sub
  have hr2_dom : RELAT_1.dom (RELAT_1.restrict (FUNCT_1.apply (hom hS1ne hS1v hS2ne hS2v hXms hXne hfg) s) (FUNCT_1.apply (MSAFREE.FreeGen S1 (RELAT_1.comp f X)) s)) =
      FUNCT_1.apply (MSAFREE.FreeGen S1 (RELAT_1.comp f X)) s := by
    rw [RELAT_1.th61, hHs_dom, XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hFG_sub
  refine FUNCT_1.th2 (FUNCT_1.restrict_isFunction hGs_fun) (FUNCT_1.restrict_isFunction hHs_fun)
    (hr1_dom.trans hr2_dom.symm) fun z hz => ?_
  have hzFG : z ∈ FUNCT_1.apply (MSAFREE.FreeGen S1 (RELAT_1.comp f X)) s := hr1_dom ▸ hz
  rw [FUNCT_1.th49 hGs_fun.2 hzFG, FUNCT_1.th49 hHs_fun.2 hzFG]
  rw [MSAFREE.FreeGen_apply hs1] at hzFG
  obtain ⟨a, ha, rfl⟩ := (MSAFREE.FreeGenAt_mem hS1v hXf.1 hs1).mp hzFG
  exact (hG_val s hs1 a ha).trans (hD.2.2 s hs1 a ha).symm

/-- `INSTALG1:40` (`Th40`) — `(hom(f, g, X, S1, S2).(the_result_sort_of o)).([o, S1.carrier]-tree p) = [g.o, S2.carrier]-tree (hom # p)`. -/
theorem th40 {S1 S2 : MSUALG_1.ManySortedSign.{u}}
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u})) (hS1v : S1.carrier' ≠ (∅ : TarskiSet.{u}))
    (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u})) (hS2v : S2.carrier' ≠ (∅ : TarskiSet.{u}))
    {X f g o p q : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet S2.carrier X) (hXne : MSAFREE.isNonEmptyMS X)
    (hfg : PUA2MSS1.formMorphismBetween f g S1 S2)
    (ho : o ∈ S1.carrier')
    (hp : p ∈ MSUALG_1.Args o (MSAFREE.FreeMSA hS1ne hS1v
      (comp_isManySortedSet_nonEmpty hXms hXne hfg).1 (comp_isManySortedSet_nonEmpty hXms hXne hfg).2))
    (hq : q = MSUALG_3.hashApp (S := S1) o (hom hS1ne hS1v hS2ne hS2v hXms hXne hfg) p) :
    FUNCT_1.apply (FUNCT_1.apply (hom hS1ne hS1v hS2ne hS2v hXms hXne hfg) (MSUALG_1.theResultSortOf S1 o))
        (TREES_4.joinDTree (TARSKI.pair o S1.carrier) p) =
      TREES_4.joinDTree (TARSKI.pair (FUNCT_1.apply g o) S2.carrier) q := by
  subst hq
  have hXf := comp_isManySortedSet_nonEmpty hXms hXne hfg
  have hD := def5 hS1ne hS1v hS2ne hS2v hXms hXne hfg
  have hF1ne := MSAFREE.FreeMSA_isNonEmpty hS1ne hS1v hXf.1 hXf.2
  have hRed_ne := th22 hS1ne hS2ne hfg (MSAFREE.FreeMSA_isNonEmpty hS2ne hS2v hXms hXne)
  have hArgs1 := MSUALG_1.Args_nonEmpty hF1ne ho
  have hArgsR := MSUALG_1.Args_nonEmpty hRed_ne ho
  have hhom := hD.2.1 o ho hArgs1 p hp
  rw [← th3 hS1ne hS1v hXf.1 hXf.2 ho hp, hhom, th23 hS1ne hS2ne hfg ho rfl]
  have hgo : FUNCT_1.apply g o ∈ S2.carrier' :=
    hfg.2.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.2.1.2).mpr ⟨o, hfg.2.2.2.1.symm ▸ ho, rfl⟩)
  have hqp : MSUALG_3.hashApp (S := S1) o (hom hS1ne hS1v hS2ne hS2v hXms hXne hfg) p ∈
      MSUALG_1.Args (FUNCT_1.apply g o) (MSAFREE.FreeMSA hS2ne hS2v hXms hXne) := by
    rw [(th24 (A := MSAFREE.FreeMSA hS2ne hS2v hXms hXne) hS1ne hS2ne hfg ho rfl).1]
    rw [MSUALG_3.hashApp_eq_msApp hS1ne ho hD.1 hp hArgs1 hArgsR]
    exact MSUALG_3.msApp_mem_Args hS1ne ho hD.1 hp hArgsR
  exact th3 hS2ne hS2v hXms hXne hgo hqp

private theorem not_mem_self {x : TarskiSet.{u}} (h : x ∈ x) : False := by
  obtain ⟨Y, hY, hdisj⟩ := TARSKI.th2 ((TARSKI.singleton_iff x x).mpr rfl)
  rw [(TARSKI.singleton_iff x Y).mp hY] at hdisj
  exact hdisj ⟨x, (TARSKI.singleton_iff x x).mpr rfl, h⟩

/-- `INSTALG1:41` (`Th41`) — `(hom(f, g, X, S1, S2).(the_sort_of t)).t` is a `CompoundTerm of S2, X`
iff `t` is a `CompoundTerm of S1, X * f`. -/
theorem th41 {S1 S2 : MSUALG_1.ManySortedSign.{u}}
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u})) (hS1v : S1.carrier' ≠ (∅ : TarskiSet.{u}))
    (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u})) (hS2v : S2.carrier' ≠ (∅ : TarskiSet.{u}))
    {X f g t : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet S2.carrier X) (hXne : MSAFREE.isNonEmptyMS X)
    (hfg : PUA2MSS1.formMorphismBetween f g S1 S2)
    (ht : MSATERM.isTerm S1 (RELAT_1.comp f X) t) :
    MSATERM.isCompoundTerm S2 X
        (FUNCT_1.apply (FUNCT_1.apply (hom hS1ne hS1v hS2ne hS2v hXms hXne hfg)
          (MSATERM.theSortOf S1 (RELAT_1.comp f X) t)) t) ↔
      MSATERM.isCompoundTerm S1 (RELAT_1.comp f X) t := by
  have hXf := comp_isManySortedSet_nonEmpty hXms hXne hfg
  have hD := def5 hS1ne hS1v hS2ne hS2v hXms hXne hfg
  have ⟨hsort_mem, ht_fs⟩ := MSATERM.def5 hS1ne hS1v hXf.1 hXf.2 ht
  have hG1ne : (MSAFREE.DTConMSA S1 (RELAT_1.comp f X)).carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨o0, ho0⟩ := XBOOLE_0.th7 hS1v
    have hmem : MSAFREE.Sym S1 o0 ∈ (MSAFREE.DTConMSA S1 (RELAT_1.comp f X)).carrier :=
      (XBOOLE_0.def3 _ _ _).mpr (Or.inl (ZFMISC_1.th87.mpr ⟨ho0, (TARSKI.singleton_iff _ _).mpr rfl⟩))
    exact fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hmem)
  rcases (MSAFREE.FreeSortAt_mem.mp ht_fs).2 with ⟨x, hx, hroot⟩ | ⟨o, ho, hroot, hres⟩
  · -- Variable term: t = root-tree [x, s], neither side is a CompoundTerm
    have ht_eq : t = TREES_4.rootTree (TARSKI.pair x (MSATERM.theSortOf S1 (RELAT_1.comp f X) t)) :=
      MSATERM.th5 hS1v hXf.1 ht hsort_mem hx hroot
    have hval := hD.2.2 _ hsort_mem x hx
    rw [← ht_eq] at hval
    rw [hval]
    have hfs : FUNCT_1.apply f (MSATERM.theSortOf S1 (RELAT_1.comp f X) t) ∈ S2.carrier :=
      hfg.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.1.2).mpr ⟨_, hfg.2.2.1.symm ▸ hsort_mem, rfl⟩)
    constructor
    · intro hC
      have hr := hC.2
      rw [(TREES_4.th3 _).2] at hr
      have heq := (TARSKI.singleton_iff _ _).mp (ZFMISC_1.th87.mp hr).2
      exact False.elim (not_mem_self (heq ▸ hfs))
    · intro hC
      have hr := hC.2
      rw [hroot] at hr
      have heq := (TARSKI.singleton_iff _ _).mp (ZFMISC_1.th87.mp hr).2
      exact False.elim (not_mem_self (heq ▸ hsort_mem))
  · -- Operator term: t = [o, S1.carrier]-tree p, both sides are CompoundTerms
    have hnt : MSAFREE.Sym S1 o ∈ LANG1.NonTerminals (MSAFREE.DTConMSA S1 (RELAT_1.comp f X)) :=
      MSATERM.Sym_isNonTerminal hXf.1 hXf.2 ho
    obtain ⟨p, hp_fs, ht_eq, hp_der⟩ := DTCONSTR.th10 hG1ne ht hnt hroot
    have hp_args : p ∈ MSUALG_1.Args o (MSAFREE.FreeMSA hS1ne hS1v hXf.1 hXf.2) :=
      (MSAFREE.th10 hXf.1 hXf.2 ho hp_fs).mp hp_der
    have hgo : FUNCT_1.apply g o ∈ S2.carrier' :=
      hfg.2.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.2.1.2).mpr ⟨o, hfg.2.2.2.1.symm ▸ ho, rfl⟩)
    have hF1ne := MSAFREE.FreeMSA_isNonEmpty hS1ne hS1v hXf.1 hXf.2
    have hRed_ne := th22 hS1ne hS2ne hfg (MSAFREE.FreeMSA_isNonEmpty hS2ne hS2v hXms hXne)
    have hArgs1 := MSUALG_1.Args_nonEmpty hF1ne ho
    have hArgsR := MSUALG_1.Args_nonEmpty hRed_ne ho
    have hq_args : MSUALG_3.hashApp (S := S1) o (hom hS1ne hS1v hS2ne hS2v hXms hXne hfg) p ∈
        MSUALG_1.Args (FUNCT_1.apply g o) (MSAFREE.FreeMSA hS2ne hS2v hXms hXne) := by
      rw [(th24 (A := MSAFREE.FreeMSA hS2ne hS2v hXms hXne) hS1ne hS2ne hfg ho rfl).1]
      rw [MSUALG_3.hashApp_eq_msApp hS1ne ho hD.1 hp_args hArgs1 hArgsR]
      exact MSUALG_3.msApp_mem_Args hS1ne ho hD.1 hp_args hArgsR
    have hq_arg := (th1 hS2ne hS2v hXms hXne hgo).mpr hq_args
    have hq_dt := Args_FreeMSA_isDTreeYielding hS2ne hS2v hXms hXne hgo hq_args
    unfold MSAFREE.Sym at ht_eq
    rw [← hres, ht_eq, th40 hS1ne hS1v hS2ne hS2v hXms hXne hfg ho hp_args rfl]
    constructor
    · intro _
      refine ⟨ht_eq ▸ ht, ?_⟩
      rw [← ht_eq, hroot]
      exact ZFMISC_1.th87.mpr ⟨ho, (TARSKI.singleton_iff _ _).mpr rfl⟩
    · intro _
      have hterm2 : MSATERM.isTerm S2 X (TREES_4.joinDTree (TARSKI.pair (FUNCT_1.apply g o) S2.carrier)
          (MSUALG_3.hashApp (S := S1) o (hom hS1ne hS1v hS2ne hS2v hXms hXne hfg) p)) := by
        have hfs2 : FUNCT_1.apply (MSUALG_1.Den (FUNCT_1.apply g o) (MSAFREE.FreeMSA hS2ne hS2v hXms hXne))
            (MSUALG_3.hashApp (S := S1) o (hom hS1ne hS1v hS2ne hS2v hXms hXne hfg) p) ∈
            FUNCT_1.apply (MSAFREE.FreeMSA hS2ne hS2v hXms hXne).Sorts (MSUALG_1.theResultSortOf S2 (FUNCT_1.apply g o)) := by
          have hfn := (MSAFREE.FreeMSA hS2ne hS2v hXms hXne).charact_msf.2 _ hgo
          have hRes := MSUALG_1.Result_eq (A := MSAFREE.FreeMSA hS2ne hS2v hXms hXne) hS2ne hgo
          have hRes_ne : MSUALG_1.Result (FUNCT_1.apply g o) (MSAFREE.FreeMSA hS2ne hS2v hXms hXne) ≠ ∅ := by
            rw [hRes]
            exact (PBOOLE.def13_redef (MSAFREE.FreeMSA hS2ne hS2v hXms hXne).sorts_ms).mp (MSAFREE.FreeMSA_isNonEmpty hS2ne hS2v hXms hXne) _
              (MSUALG_1.theResultSortOf_mem hS2ne hgo)
          rw [← hRes]
          exact FUNCT_2.functionOf_rng_sub hfn _ ((FUNCT_1.def3 (FUNCT_2.functionOf_isFunction hfn).2).mpr
            ⟨_, (FUNCT_2.functionOf_dom_eq hfn hRes_ne).symm ▸ hq_args, rfl⟩)
        rw [th3 hS2ne hS2v hXms hXne hgo hq_args] at hfs2
        change _ ∈ FUNCT_1.apply (MSAFREE.FreeSort S2 X) _ at hfs2
        rw [MSAFREE.FreeSort_apply (MSUALG_1.theResultSortOf_mem hS2ne hgo)] at hfs2
        exact (MSAFREE.FreeSortAt_mem.mp hfs2).1
      refine ⟨hterm2, ?_⟩
      rw [(TREES_4.def4 hq_arg.1.1 hq_dt).2.2.1]
      exact ZFMISC_1.th87.mpr ⟨hgo, (TARSKI.singleton_iff _ _).mpr rfl⟩

/-- `INSTALG1:42` (`Th42`) — if `g` is one-to-one, then `hom(f, g, X, S1, S2)` is a monomorphism
`FreeMSA(X * f) → (FreeMSA X)|(S1, f, g)`. -/
theorem th42 {S1 S2 : MSUALG_1.ManySortedSign.{u}}
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u})) (hS1v : S1.carrier' ≠ (∅ : TarskiSet.{u}))
    (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u})) (hS2v : S2.carrier' ≠ (∅ : TarskiSet.{u}))
    {X f g : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet S2.carrier X) (hXne : MSAFREE.isNonEmptyMS X)
    (hfg : PUA2MSS1.formMorphismBetween f g S1 S2)
    (hg11 : FUNCT_1.isOneToOne g) :
    MSUALG_3.isMonomorphism
      (MSAFREE.FreeMSA hS1ne hS1v (comp_isManySortedSet_nonEmpty hXms hXne hfg).1
        (comp_isManySortedSet_nonEmpty hXms hXne hfg).2)
      (reduct (MSAFREE.FreeMSA hS2ne hS2v hXms hXne) hS1ne hS2ne hfg)
      (hom hS1ne hS1v hS2ne hS2v hXms hXne hfg) := by
  have hXf := comp_isManySortedSet_nonEmpty hXms hXne hfg
  have hD := def5 hS1ne hS1v hS2ne hS2v hXms hXne hfg
  let H := hom hS1ne hS1v hS2ne hS2v hXms hXne hfg
  have hG1ne : (MSAFREE.DTConMSA S1 (RELAT_1.comp f X)).carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨o0, ho0⟩ := XBOOLE_0.th7 hS1v
    have hmem : MSAFREE.Sym S1 o0 ∈ (MSAFREE.DTConMSA S1 (RELAT_1.comp f X)).carrier :=
      (XBOOLE_0.def3 _ _ _).mpr (Or.inl (ZFMISC_1.th87.mpr ⟨ho0, (TARSKI.singleton_iff _ _).mpr rfl⟩))
    exact fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hmem)
  have hF1ne := MSAFREE.FreeMSA_isNonEmpty hS1ne hS1v hXf.1 hXf.2
  have hRed_ne := th22 hS1ne hS2ne hfg (MSAFREE.FreeMSA_isNonEmpty hS2ne hS2v hXms hXne)
  refine ⟨hD.2.1, (MSUALG_3.th1 hD.1.1).mpr fun s hs => ?_⟩
  have hInj_all : ∀ t1, t1 ∈ DTCONSTR.TS (MSAFREE.DTConMSA S1 (RELAT_1.comp f X)) →
      ∀ s, s ∈ S1.carrier → t1 ∈ MSAFREE.FreeSortAt S1 (RELAT_1.comp f X) s →
      ∀ t2, t2 ∈ MSAFREE.FreeSortAt S1 (RELAT_1.comp f X) s →
        FUNCT_1.apply (FUNCT_1.apply H s) t1 = FUNCT_1.apply (FUNCT_1.apply H s) t2 → t1 = t2 := by
    intro t1 ht1
    refine DTCONSTR.sch_DTConstrInd hG1ne
      (fun t => ∀ s, s ∈ S1.carrier → t ∈ MSAFREE.FreeSortAt S1 (RELAT_1.comp f X) s →
        ∀ t2, t2 ∈ MSAFREE.FreeSortAt S1 (RELAT_1.comp f X) s →
          FUNCT_1.apply (FUNCT_1.apply H s) t = FUNCT_1.apply (FUNCT_1.apply H s) t2 → t = t2)
      ?_ ?_ t1 ht1
    · -- Base case: terminal root-tree sy
      intro sy hsy s hs ht1_fs t2 ht2_fs heq
      have hroot1 : FUNCT_1.apply (TREES_4.rootTree sy) (∅ : TarskiSet.{u}) = sy := (TREES_4.th3 sy).2
      rcases (MSAFREE.FreeSortAt_mem.mp ht1_fs).2 with ⟨x1, hx1, hr1⟩ | ⟨o1, ho1, hr1, _⟩
      · rw [hroot1] at hr1; subst hr1
        rw [hD.2.2 s hs x1 hx1] at heq
        rcases (MSAFREE.FreeSortAt_mem.mp ht2_fs).2 with ⟨x2, hx2, hr2⟩ | ⟨o2, ho2, hr2, hres2⟩
        · have ht2_eq : t2 = TREES_4.rootTree (TARSKI.pair x2 s) :=
            MSATERM.th5 hS1v hXf.1 (MSAFREE.FreeSortAt_mem.mp ht2_fs).1 hs hx2 hr2
          rw [ht2_eq, hD.2.2 s hs x2 hx2] at heq
          have hrt := congrArg (fun u => FUNCT_1.apply u (∅ : TarskiSet.{u})) heq
          rw [(TREES_4.th3 _).2, (TREES_4.th3 _).2] at hrt
          rw [ht2_eq, (TARSKI.pair_inj.mp hrt).1]
        · have hnt2 := MSATERM.Sym_isNonTerminal hXf.1 hXf.2 ho2
          obtain ⟨p2, hp2_fs, ht2_eq, hp2_der⟩ := DTCONSTR.th10 hG1ne (MSAFREE.FreeSortAt_mem.mp ht2_fs).1 hnt2 hr2
          have hp2_args := (MSAFREE.th10 hXf.1 hXf.2 ho2 hp2_fs).mp hp2_der
          have hgo2 : FUNCT_1.apply g o2 ∈ S2.carrier' :=
            hfg.2.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.2.1.2).mpr ⟨o2, hfg.2.2.2.1.symm ▸ ho2, rfl⟩)
          have hq2_args : MSUALG_3.hashApp (S := S1) o2 H p2 ∈
              MSUALG_1.Args (FUNCT_1.apply g o2) (MSAFREE.FreeMSA hS2ne hS2v hXms hXne) := by
            rw [(th24 (A := MSAFREE.FreeMSA hS2ne hS2v hXms hXne) hS1ne hS2ne hfg ho2 rfl).1]
            rw [MSUALG_3.hashApp_eq_msApp hS1ne ho2 hD.1 hp2_args (MSUALG_1.Args_nonEmpty hF1ne ho2) (MSUALG_1.Args_nonEmpty hRed_ne ho2)]
            exact MSUALG_3.msApp_mem_Args hS1ne ho2 hD.1 hp2_args (MSUALG_1.Args_nonEmpty hRed_ne ho2)
          have hq2_arg := (th1 hS2ne hS2v hXms hXne hgo2).mpr hq2_args
          have hq2_dt := Args_FreeMSA_isDTreeYielding hS2ne hS2v hXms hXne hgo2 hq2_args
          dsimp only [H] at heq; unfold MSAFREE.Sym at ht2_eq
          rw [ht2_eq, ← hres2, th40 hS1ne hS1v hS2ne hS2v hXms hXne hfg ho2 hp2_args rfl] at heq
          have hrt := congrArg (fun u => FUNCT_1.apply u (∅ : TarskiSet.{u})) heq
          rw [(TREES_4.th3 _).2, (TREES_4.def4 hq2_arg.1.1 hq2_dt).2.2.1] at hrt
          have hfs : FUNCT_1.apply f s ∈ S2.carrier :=
            hfg.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.1.2).mpr ⟨s, hfg.2.2.1.symm ▸ hs, rfl⟩)
          have hfs_eq : FUNCT_1.apply f s = S2.carrier := by
            have h2 := (TARSKI.pair_inj.mp hrt).2
            rw [hres2] at h2; exact h2
          rw [hfs_eq] at hfs
          exact False.elim (not_mem_self hfs)
      · -- Terminal cannot be a nonterminal Sym S1 o1
        rw [hroot1] at hr1; subst hr1
        have hnt1 := MSATERM.Sym_isNonTerminal hXf.1 hXf.2 ho1
        have hmem_inter : MSAFREE.Sym S1 o1 ∈
            LANG1.Terminals (MSAFREE.DTConMSA S1 (RELAT_1.comp f X)) ∩
              LANG1.NonTerminals (MSAFREE.DTConMSA S1 (RELAT_1.comp f X)) :=
          (XBOOLE_0.def4 _ _ _).mpr ⟨hsy, hnt1⟩
        rw [DTCONSTR.th8] at hmem_inter
        exact False.elim ((XBOOLE_0.empty_iff _).mp hmem_inter)
    · -- Inductive step: nt-tree p
      intro nt p hnt hp_fs hder ih s hs ht1_fs t2 ht2_fs heq
      have hp_dt : TREES_3.isDTreeYielding p := fun u hu =>
        (TREES_3.def8_iff.mp (DTCONSTR.TS_subset (MSAFREE.DTConMSA S1 (RELAT_1.comp f X)) u (hp_fs.2 u hu))).1.1
      have hroot1 : FUNCT_1.apply (TREES_4.joinDTree nt p) (∅ : TarskiSet.{u}) = nt :=
        (TREES_4.def4 hp_fs.1 hp_dt).2.2.1
      rcases (MSAFREE.FreeSortAt_mem.mp ht1_fs).2 with ⟨x1, hx1, hr1⟩ | ⟨o1, ho1, hr1, hres1⟩
      · rw [hroot1] at hr1; subst hr1
        have hterm1 : TARSKI.pair x1 s ∈ LANG1.Terminals (MSAFREE.DTConMSA S1 (RELAT_1.comp f X)) :=
          (MSAFREE.th7 (t := ∅) hXf.1).2 s x1 hs hx1
        have hnt_nt : TARSKI.pair x1 s ∈ LANG1.NonTerminals (MSAFREE.DTConMSA S1 (RELAT_1.comp f X)) :=
          (LANG1.def3 _ _).mpr ⟨hnt, TREES_3.roots p, TREES_3.roots_isFinSequence hp_fs.1, hder⟩
        have hmem_inter : TARSKI.pair x1 s ∈
            LANG1.Terminals (MSAFREE.DTConMSA S1 (RELAT_1.comp f X)) ∩
              LANG1.NonTerminals (MSAFREE.DTConMSA S1 (RELAT_1.comp f X)) :=
          (XBOOLE_0.def4 _ _ _).mpr ⟨hterm1, hnt_nt⟩
        rw [DTCONSTR.th8] at hmem_inter
        exact False.elim ((XBOOLE_0.empty_iff _).mp hmem_inter)
      · rw [hroot1] at hr1; subst hr1
        have hp1_args : p ∈ MSUALG_1.Args o1 (MSAFREE.FreeMSA hS1ne hS1v hXf.1 hXf.2) :=
          (MSAFREE.th10 hXf.1 hXf.2 ho1 hp_fs).mp hder
        have hgo1 : FUNCT_1.apply g o1 ∈ S2.carrier' :=
          hfg.2.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.2.1.2).mpr ⟨o1, hfg.2.2.2.1.symm ▸ ho1, rfl⟩)
        have hArgs1 := MSUALG_1.Args_nonEmpty hF1ne ho1
        have hArgsR := MSUALG_1.Args_nonEmpty hRed_ne ho1
        have hq1_args : MSUALG_3.hashApp (S := S1) o1 H p ∈
            MSUALG_1.Args (FUNCT_1.apply g o1) (MSAFREE.FreeMSA hS2ne hS2v hXms hXne) := by
          rw [(th24 (A := MSAFREE.FreeMSA hS2ne hS2v hXms hXne) hS1ne hS2ne hfg ho1 rfl).1]
          rw [MSUALG_3.hashApp_eq_msApp hS1ne ho1 hD.1 hp1_args hArgs1 hArgsR]
          exact MSUALG_3.msApp_mem_Args hS1ne ho1 hD.1 hp1_args hArgsR
        have hq1_arg := (th1 hS2ne hS2v hXms hXne hgo1).mpr hq1_args
        have hq1_dt := Args_FreeMSA_isDTreeYielding hS2ne hS2v hXms hXne hgo1 hq1_args
        dsimp only [H] at heq; unfold MSAFREE.Sym at heq
        rw [← hres1, th40 hS1ne hS1v hS2ne hS2v hXms hXne hfg ho1 hp1_args rfl] at heq
        rcases (MSAFREE.FreeSortAt_mem.mp ht2_fs).2 with ⟨x2, hx2, hr2⟩ | ⟨o2, ho2, hr2, hres2⟩
        · have ht2_eq : t2 = TREES_4.rootTree (TARSKI.pair x2 s) :=
            MSATERM.th5 hS1v hXf.1 (MSAFREE.FreeSortAt_mem.mp ht2_fs).1 hs hx2 hr2
          rw [ht2_eq, hres1, hD.2.2 s hs x2 hx2] at heq
          have hrt := congrArg (fun u => FUNCT_1.apply u (∅ : TarskiSet.{u})) heq
          rw [(TREES_4.th3 _).2, (TREES_4.def4 hq1_arg.1.1 hq1_dt).2.2.1] at hrt
          have hfs : FUNCT_1.apply f s ∈ S2.carrier :=
            hfg.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.1.2).mpr ⟨s, hfg.2.2.1.symm ▸ hs, rfl⟩)
          exact False.elim (not_mem_self ((TARSKI.pair_inj.mp hrt).2.symm ▸ hfs))
        · have hnt2 := MSATERM.Sym_isNonTerminal hXf.1 hXf.2 ho2
          obtain ⟨p2, hp2_fs, ht2_eq, hp2_der⟩ := DTCONSTR.th10 hG1ne (MSAFREE.FreeSortAt_mem.mp ht2_fs).1 hnt2 hr2
          have hp2_args := (MSAFREE.th10 hXf.1 hXf.2 ho2 hp2_fs).mp hp2_der
          have hgo2 : FUNCT_1.apply g o2 ∈ S2.carrier' :=
            hfg.2.2.2.2.2.1 _ ((FUNCT_1.def3 hfg.2.1.2).mpr ⟨o2, hfg.2.2.2.1.symm ▸ ho2, rfl⟩)
          have hq2_args : MSUALG_3.hashApp (S := S1) o2 H p2 ∈
              MSUALG_1.Args (FUNCT_1.apply g o2) (MSAFREE.FreeMSA hS2ne hS2v hXms hXne) := by
            rw [(th24 (A := MSAFREE.FreeMSA hS2ne hS2v hXms hXne) hS1ne hS2ne hfg ho2 rfl).1]
            rw [MSUALG_3.hashApp_eq_msApp hS1ne ho2 hD.1 hp2_args (MSUALG_1.Args_nonEmpty hF1ne ho2) (MSUALG_1.Args_nonEmpty hRed_ne ho2)]
            exact MSUALG_3.msApp_mem_Args hS1ne ho2 hD.1 hp2_args (MSUALG_1.Args_nonEmpty hRed_ne ho2)
          have hq2_arg := (th1 hS2ne hS2v hXms hXne hgo2).mpr hq2_args
          have hq2_dt := Args_FreeMSA_isDTreeYielding hS2ne hS2v hXms hXne hgo2 hq2_args
          unfold MSAFREE.Sym at ht2_eq
          rw [ht2_eq, hres1, ← hres2, th40 hS1ne hS1v hS2ne hS2v hXms hXne hfg ho2 hp2_args rfl] at heq
          have hrt := congrArg (fun u => FUNCT_1.apply u (∅ : TarskiSet.{u})) heq
          rw [(TREES_4.def4 hq1_arg.1.1 hq1_dt).2.2.1, (TREES_4.def4 hq2_arg.1.1 hq2_dt).2.2.1] at hrt
          have ho_eq : o1 = o2 := hg11 o1 o2 (hfg.2.2.2.1.symm ▸ ho1) (hfg.2.2.2.1.symm ▸ ho2) (TARSKI.pair_inj.mp hrt).1
          subst ho_eq
          have hq_eq : MSUALG_3.hashApp (S := S1) o1 H p = MSUALG_3.hashApp (S := S1) o1 H p2 :=
            (TREES_4.th15 hq1_arg.1.1 hq2_arg.1.1 hq1_dt hq2_dt heq).2
          rw [MSUALG_3.hashApp_eq_msApp hS1ne ho1 hD.1 hp1_args hArgs1 hArgsR,
              MSUALG_3.hashApp_eq_msApp hS1ne ho1 hD.1 hp2_args hArgs1 hArgsR] at hq_eq
          have hp_eq : p = p2 := by
            have hp_arg := (th1 hS1ne hS1v hXf.1 hXf.2 ho1).mpr hp1_args
            have hp2_arg := (th1 hS1ne hS1v hXf.1 hXf.2 ho1).mpr hp2_args
            have h22_1 := MSATERM.th22 hS1ne hS1v hXf.1 ho1 hp_arg
            have h22_2 := MSATERM.th22 hS1ne hS1v hXf.1 ho1 hp2_arg
            have hdom_p : RELAT_1.dom p = RELAT_1.dom (MSUALG_1.theArityOf S1 o1) := h22_1.2.1
            have hdom_p2 : RELAT_1.dom p2 = RELAT_1.dom (MSUALG_1.theArityOf S1 o1) := h22_2.2.1
            refine FUNCT_1.th2 hp_fs.1.1 hp2_fs.1.1 (hdom_p.trans hdom_p2.symm) fun k hk => ?_
            have hka : k ∈ RELAT_1.dom (MSUALG_1.theArityOf S1 o1) := hdom_p ▸ hk
            have hk_p2 : k ∈ RELAT_1.dom p2 := hdom_p2.symm ▸ hka
            have hqk := congrArg (fun u => FUNCT_1.apply u k) hq_eq
            rw [MSUALG_3.def6 hka, MSUALG_3.def6 hka] at hqk
            have hsk : FUNCT_1.apply (MSUALG_1.theArityOf S1 o1) k ∈ S1.carrier := by
              have hfin := MSUALG_1.theArityOf_mem ho1
              have hfin_seq := (FINSEQ_1.def11 _ _).mp hfin
              exact hfin_seq.2 _ ((FUNCT_1.def3 hfin_seq.1.1.2).mpr ⟨k, hka, rfl⟩)
            have hw1_rng : FUNCT_1.apply p k ∈ RELAT_1.rng p :=
              (FUNCT_1.def3 hp_fs.1.1.2).mpr ⟨k, hk, rfl⟩
            have hw1_t : MSATERM.isTerm S1 (RELAT_1.comp f X) (FUNCT_1.apply p k) := h22_1.2.2 k hk
            have hw2_t : MSATERM.isTerm S1 (RELAT_1.comp f X) (FUNCT_1.apply p2 k) := h22_2.2.2 k hk_p2
            have hs1_eq := MSATERM.th23 hS1ne hS1v hXf.1 hXf.2 ho1 hp_arg hk rfl
            have hs2_eq := MSATERM.th23 hS1ne hS1v hXf.1 hXf.2 ho1 hp2_arg hk_p2 rfl
            have hw1_fs : FUNCT_1.apply p k ∈ MSAFREE.FreeSortAt S1 (RELAT_1.comp f X)
                (FUNCT_1.apply (MSUALG_1.theArityOf S1 o1) k) :=
              hs1_eq ▸ (MSATERM.def5 hS1ne hS1v hXf.1 hXf.2 hw1_t).2
            have hw2_fs : FUNCT_1.apply p2 k ∈ MSAFREE.FreeSortAt S1 (RELAT_1.comp f X)
                (FUNCT_1.apply (MSUALG_1.theArityOf S1 o1) k) :=
              hs2_eq ▸ (MSATERM.def5 hS1ne hS1v hXf.1 hXf.2 hw2_t).2
            exact ih (FUNCT_1.apply p k) hw1_rng _ hsk hw1_fs (FUNCT_1.apply p2 k) hw2_fs hqk
          rw [ht2_eq, hp_eq]; rfl
  intro t1 t2 ht1 ht2 heq
  have hHs_fun := hD.1.2 s hs
  have hRs_ne := (PBOOLE.def13_redef (reduct (MSAFREE.FreeMSA hS2ne hS2v hXms hXne) hS1ne hS2ne hfg).sorts_ms).mp hRed_ne s hs
  have hdom : RELAT_1.dom (FUNCT_1.apply H s) =
      FUNCT_1.apply (MSAFREE.FreeMSA hS1ne hS1v hXf.1 hXf.2).Sorts s :=
    FUNCT_2.functionOf_dom_eq hHs_fun hRs_ne
  have ht1_fs : t1 ∈ MSAFREE.FreeSortAt S1 (RELAT_1.comp f X) s := by
    have hsort_eq : FUNCT_1.apply (MSAFREE.FreeMSA hS1ne hS1v hXf.1 hXf.2).Sorts s =
        MSAFREE.FreeSortAt S1 (RELAT_1.comp f X) s := MSAFREE.FreeSort_apply hs
    exact hsort_eq ▸ (hdom ▸ ht1)
  have ht2_fs : t2 ∈ MSAFREE.FreeSortAt S1 (RELAT_1.comp f X) s := by
    have hsort_eq : FUNCT_1.apply (MSAFREE.FreeMSA hS1ne hS1v hXf.1 hXf.2).Sorts s =
        MSAFREE.FreeSortAt S1 (RELAT_1.comp f X) s := MSAFREE.FreeSort_apply hs
    exact hsort_eq ▸ (hdom ▸ ht2)
  exact hInj_all t1 (MSAFREE.FreeSortAt_mem.mp ht1_fs).1 s hs ht1_fs t2 ht2_fs heq

/-- `INSTALG1:43` (`Th43`) — `hom(id S.carrier, id S.carrier', X, S, S) = id (FreeMSA X).Sorts`. -/
theorem th43 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSv : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : MSAFREE.isNonEmptyMS X) :
    hom hSne hSv hSne hSv hXms hXne (PUA2MSS1.th28 hSne) =
      MSUALG_3.msId S.carrier (MSAFREE.FreeMSA hSne hSv hXms hXne).Sorts := by
  have hfg := PUA2MSS1.th28 hSne
  have hXf_eq : RELAT_1.comp (RELAT_1.id S.carrier) X = X :=
    RELAT_1.th51 hXms.1.1 (hXms.2 ▸ fun _ hx => hx)
  have hF_eq : MSAFREE.FreeMSA hSne hSv (comp_isManySortedSet_nonEmpty hXms hXne hfg).1
      (comp_isManySortedSet_nonEmpty hXms hXne hfg).2 =
      MSAFREE.FreeMSA hSne hSv hXms hXne := by
    have hS : (MSAFREE.FreeMSA hSne hSv (comp_isManySortedSet_nonEmpty hXms hXne hfg).1
        (comp_isManySortedSet_nonEmpty hXms hXne hfg).2).Sorts =
        (MSAFREE.FreeMSA hSne hSv hXms hXne).Sorts := by
      change MSAFREE.FreeSort S (RELAT_1.comp (RELAT_1.id S.carrier) X) = MSAFREE.FreeSort S X
      rw [hXf_eq]
    have hC : (MSAFREE.FreeMSA hSne hSv (comp_isManySortedSet_nonEmpty hXms hXne hfg).1
        (comp_isManySortedSet_nonEmpty hXms hXne hfg).2).Charact =
        (MSAFREE.FreeMSA hSne hSv hXms hXne).Charact := by
      change MSAFREE.FreeOper S (RELAT_1.comp (RELAT_1.id S.carrier) X) = MSAFREE.FreeOper S X
      rw [hXf_eq]
    cases h1 : MSAFREE.FreeMSA hSne hSv (comp_isManySortedSet_nonEmpty hXms hXne hfg).1
        (comp_isManySortedSet_nonEmpty hXms hXne hfg).2 with
    | mk ms1 ch1 _ =>
      cases h2 : MSAFREE.FreeMSA hSne hSv hXms hXne with
      | mk ms2 ch2 _ =>
        cases ms1; cases ms2
        rw [h1, h2] at hS hC
        simp only [MSUALG_1.MSAlgebra.mk.injEq, MSUALG_1.ManySorted.mk.injEq]
        exact ⟨hS, hC⟩
  have hRed_eq : reduct (MSAFREE.FreeMSA hSne hSv hXms hXne) hSne hSne hfg =
      MSAFREE.FreeMSA hSne hSv hXms hXne := th25 (MSAFREE.FreeMSA hSne hSv hXms hXne) hSne
  symm
  refine hom_unique hSne hSv hSne hSv hXms hXne hfg ?_ ?_ ?_
  · rw [hF_eq, hRed_eq]
    exact MSUALG_3.msId_isMSFunOf S.carrier (MSAFREE.FreeMSA hSne hSv hXms hXne).sorts_ms
  · rw [hF_eq, hRed_eq]
    exact MSUALG_3.th9 (MSAFREE.FreeMSA hSne hSv hXms hXne) hSne
  · intro s hs x hx
    have hxs : x ∈ FUNCT_1.apply X s := hXf_eq ▸ hx
    have ht_mem : TREES_4.rootTree (TARSKI.pair x s) ∈
        FUNCT_1.apply (MSAFREE.FreeMSA hSne hSv hXms hXne).Sorts s := by
      change TREES_4.rootTree (TARSKI.pair x s) ∈ FUNCT_1.apply (MSAFREE.FreeSort S X) s
      rw [MSAFREE.FreeSort_apply hs]
      exact MSAFREE.FreeGenAt_subset S X s _ ((MSAFREE.FreeGenAt_mem hSv hXms hs).mpr ⟨x, hxs, rfl⟩)
    rw [MSUALG_3.def1 hs, FUNCT_1.th18 ht_mem, FUNCT_1.th18 hs]

/-- `INSTALG1:44` (`Th44`) — functoriality of `hom`:
`hom(f2 * f1, g2 * g1, X, S1, S3) = (hom(f2, g2, X, S2, S3) * f1) ** hom(f1, g1, X * f2, S1, S2)`. -/
theorem th44 {S1 S2 S3 : MSUALG_1.ManySortedSign.{u}}
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u})) (hS1v : S1.carrier' ≠ (∅ : TarskiSet.{u}))
    (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u})) (hS2v : S2.carrier' ≠ (∅ : TarskiSet.{u}))
    (hS3ne : S3.carrier ≠ (∅ : TarskiSet.{u})) (hS3v : S3.carrier' ≠ (∅ : TarskiSet.{u}))
    {X f1 g1 f2 g2 : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet S3.carrier X) (hXne : MSAFREE.isNonEmptyMS X)
    (hfg1 : PUA2MSS1.formMorphismBetween f1 g1 S1 S2)
    (hfg2 : PUA2MSS1.formMorphismBetween f2 g2 S2 S3) :
    hom hS1ne hS1v hS3ne hS3v hXms hXne (PUA2MSS1.th29 hfg1 hfg2) =
      PBOOLE.msComp
        (RELAT_1.comp f1 (hom hS2ne hS2v hS3ne hS3v hXms hXne hfg2))
        (hom hS1ne hS1v hS2ne hS2v
          (comp_isManySortedSet_nonEmpty hXms hXne hfg2).1
          (comp_isManySortedSet_nonEmpty hXms hXne hfg2).2 hfg1) := by
  have hfg := PUA2MSS1.th29 hfg1 hfg2
  have hXf2 := comp_isManySortedSet_nonEmpty hXms hXne hfg2
  have hXf_assoc : RELAT_1.comp (RELAT_1.comp f1 f2) X = RELAT_1.comp f1 (RELAT_1.comp f2 X) :=
    RELAT_1.th36
  have hD1 := def5 hS1ne hS1v hS2ne hS2v hXf2.1 hXf2.2 hfg1
  have hD2 := def5 hS2ne hS2v hS3ne hS3v hXms hXne hfg2
  have hRed2_ne := th22 hS2ne hS3ne hfg2 (MSAFREE.FreeMSA_isNonEmpty hS3ne hS3v hXms hXne)
  have htr : PZFMISC1.is_transformable_to S2.carrier
      (MSAFREE.FreeMSA hS2ne hS2v hXf2.1 hXf2.2).Sorts
      (reduct (MSAFREE.FreeMSA hS3ne hS3v hXms hXne) hS2ne hS3ne hfg2).Sorts := by
    intro s hs h0
    exact False.elim ((PBOOLE.def13_redef (reduct (MSAFREE.FreeMSA hS3ne hS3v hXms hXne) hS2ne hS3ne hfg2).sorts_ms).mp hRed2_ne s hs h0)
  obtain ⟨h34_f, h34_msf, h34_eq, h34_hom⟩ := th34 hS2ne hS1ne htr hD2.1 hD2.2.1 hfg1
  rw [h34_eq] at h34_msf h34_hom
  have hRed_eq : reduct (reduct (MSAFREE.FreeMSA hS3ne hS3v hXms hXne) hS2ne hS3ne hfg2) hS1ne hS2ne hfg1 =
      reduct (MSAFREE.FreeMSA hS3ne hS3v hXms hXne) hS1ne hS3ne hfg :=
    (th27 (MSAFREE.FreeMSA hS3ne hS3v hXms hXne) hS1ne hS2ne hS3ne hfg1 hfg2).symm
  have hF_eq : MSAFREE.FreeMSA hS1ne hS1v
      (comp_isManySortedSet_nonEmpty hXms hXne hfg).1
      (comp_isManySortedSet_nonEmpty hXms hXne hfg).2 =
      MSAFREE.FreeMSA hS1ne hS1v
        (comp_isManySortedSet_nonEmpty hXf2.1 hXf2.2 hfg1).1
        (comp_isManySortedSet_nonEmpty hXf2.1 hXf2.2 hfg1).2 := by
    have hS : (MSAFREE.FreeMSA hS1ne hS1v
        (comp_isManySortedSet_nonEmpty hXms hXne hfg).1
        (comp_isManySortedSet_nonEmpty hXms hXne hfg).2).Sorts =
        (MSAFREE.FreeMSA hS1ne hS1v
          (comp_isManySortedSet_nonEmpty hXf2.1 hXf2.2 hfg1).1
          (comp_isManySortedSet_nonEmpty hXf2.1 hXf2.2 hfg1).2).Sorts := by
      change MSAFREE.FreeSort S1 (RELAT_1.comp (RELAT_1.comp f1 f2) X) =
        MSAFREE.FreeSort S1 (RELAT_1.comp f1 (RELAT_1.comp f2 X))
      rw [hXf_assoc]
    have hC : (MSAFREE.FreeMSA hS1ne hS1v
        (comp_isManySortedSet_nonEmpty hXms hXne hfg).1
        (comp_isManySortedSet_nonEmpty hXms hXne hfg).2).Charact =
        (MSAFREE.FreeMSA hS1ne hS1v
          (comp_isManySortedSet_nonEmpty hXf2.1 hXf2.2 hfg1).1
          (comp_isManySortedSet_nonEmpty hXf2.1 hXf2.2 hfg1).2).Charact := by
      change MSAFREE.FreeOper S1 (RELAT_1.comp (RELAT_1.comp f1 f2) X) =
        MSAFREE.FreeOper S1 (RELAT_1.comp f1 (RELAT_1.comp f2 X))
      rw [hXf_assoc]
    cases h1 : MSAFREE.FreeMSA hS1ne hS1v
        (comp_isManySortedSet_nonEmpty hXms hXne hfg).1
        (comp_isManySortedSet_nonEmpty hXms hXne hfg).2 with
    | mk ms1 ch1 _ =>
      cases h2 : MSAFREE.FreeMSA hS1ne hS1v
          (comp_isManySortedSet_nonEmpty hXf2.1 hXf2.2 hfg1).1
          (comp_isManySortedSet_nonEmpty hXf2.1 hXf2.2 hfg1).2 with
      | mk ms2 ch2 _ =>
        cases ms1; cases ms2
        rw [h1, h2] at hS hC
        simp only [MSUALG_1.MSAlgebra.mk.injEq, MSUALG_1.ManySorted.mk.injEq]
        exact ⟨hS, hC⟩
  have hhf1_msf : PBOOLE.isManySortedFunctionOf S1.carrier
      (reduct (MSAFREE.FreeMSA hS2ne hS2v hXf2.1 hXf2.2) hS1ne hS2ne hfg1).Sorts
      (reduct (MSAFREE.FreeMSA hS3ne hS3v hXms hXne) hS1ne hS3ne hfg).Sorts
      (RELAT_1.comp f1 (hom hS2ne hS2v hS3ne hS3v hXms hXne hfg2)) := by
    rw [← hRed_eq]; exact h34_msf
  have hhf1_hom : MSUALG_3.isHomomorphism
      (reduct (MSAFREE.FreeMSA hS2ne hS2v hXf2.1 hXf2.2) hS1ne hS2ne hfg1)
      (reduct (MSAFREE.FreeMSA hS3ne hS3v hXms hXne) hS1ne hS3ne hfg)
      (RELAT_1.comp f1 (hom hS2ne hS2v hS3ne hS3v hXms hXne hfg2)) := by
    rw [← hRed_eq]; exact h34_hom
  have hF1_ne := MSAFREE.FreeMSA_isNonEmpty hS1ne hS1v
    (comp_isManySortedSet_nonEmpty hXf2.1 hXf2.2 hfg1).1
    (comp_isManySortedSet_nonEmpty hXf2.1 hXf2.2 hfg1).2
  have hRed1_ne := th22 hS1ne hS2ne hfg1 (MSAFREE.FreeMSA_isNonEmpty hS2ne hS2v hXf2.1 hXf2.2)
  have hRed3_ne := th22 hS1ne hS3ne hfg (MSAFREE.FreeMSA_isNonEmpty hS3ne hS3v hXms hXne)
  have hcomp_msf : PBOOLE.isManySortedFunctionOf S1.carrier
      (MSAFREE.FreeMSA hS1ne hS1v
        (comp_isManySortedSet_nonEmpty hXms hXne hfg).1
        (comp_isManySortedSet_nonEmpty hXms hXne hfg).2).Sorts
      (reduct (MSAFREE.FreeMSA hS3ne hS3v hXms hXne) hS1ne hS3ne hfg).Sorts
      (PBOOLE.msComp
        (RELAT_1.comp f1 (hom hS2ne hS2v hS3ne hS3v hXms hXne hfg2))
        (hom hS1ne hS1v hS2ne hS2v hXf2.1 hXf2.2 hfg1)) := by
    rw [hF_eq]
    exact MSUALG_3.msComp_isMSFunOf hD1.1 hhf1_msf
      ((PBOOLE.def13_redef (reduct (MSAFREE.FreeMSA hS2ne hS2v hXf2.1 hXf2.2) hS1ne hS2ne hfg1).sorts_ms).mp hRed1_ne)
      ((PBOOLE.def13_redef (reduct (MSAFREE.FreeMSA hS3ne hS3v hXms hXne) hS1ne hS3ne hfg).sorts_ms).mp hRed3_ne)
  have hcomp_hom : MSUALG_3.isHomomorphism
      (MSAFREE.FreeMSA hS1ne hS1v
        (comp_isManySortedSet_nonEmpty hXms hXne hfg).1
        (comp_isManySortedSet_nonEmpty hXms hXne hfg).2)
      (reduct (MSAFREE.FreeMSA hS3ne hS3v hXms hXne) hS1ne hS3ne hfg)
      (PBOOLE.msComp
        (RELAT_1.comp f1 (hom hS2ne hS2v hS3ne hS3v hXms hXne hfg2))
        (hom hS1ne hS1v hS2ne hS2v hXf2.1 hXf2.2 hfg1)) := by
    rw [hF_eq]
    exact MSUALG_3.th10 hS1ne hD1.1 hhf1_msf hD1.2.1 hhf1_hom hF1_ne hRed1_ne hRed3_ne
  symm
  refine hom_unique hS1ne hS1v hS3ne hS3v hXms hXne hfg hcomp_msf hcomp_hom ?_
  intro s hs x hx
  have hx1 : x ∈ FUNCT_1.apply (RELAT_1.comp f1 (RELAT_1.comp f2 X)) s := hXf_assoc ▸ hx
  have hs1_dom : s ∈ RELAT_1.dom f1 := hfg1.2.2.1.symm ▸ hs
  have hf1s : FUNCT_1.apply f1 s ∈ S2.carrier :=
    hfg1.2.2.2.2.1 _ ((FUNCT_1.def3 hfg1.1.2).mpr ⟨s, hs1_dom, rfl⟩)
  have hx2 : x ∈ FUNCT_1.apply (RELAT_1.comp f2 X) (FUNCT_1.apply f1 s) := by
    rwa [FUNCT_1.th13 hfg1.1.2 hXf2.1.1.2 hs1_dom] at hx1
  have ht_mem : TREES_4.rootTree (TARSKI.pair x s) ∈
      FUNCT_1.apply (MSAFREE.FreeMSA hS1ne hS1v
        (comp_isManySortedSet_nonEmpty hXf2.1 hXf2.2 hfg1).1
        (comp_isManySortedSet_nonEmpty hXf2.1 hXf2.2 hfg1).2).Sorts s := by
    change TREES_4.rootTree (TARSKI.pair x s) ∈
      FUNCT_1.apply (MSAFREE.FreeSort S1 (RELAT_1.comp f1 (RELAT_1.comp f2 X))) s
    rw [MSAFREE.FreeSort_apply hs]
    exact MSAFREE.FreeGenAt_subset S1 _ s _
      ((MSAFREE.FreeGenAt_mem hS1v (comp_isManySortedSet_nonEmpty hXf2.1 hXf2.2 hfg1).1 hs).mpr ⟨x, hx1, rfl⟩)
  have hH1_fun := FUNCT_2.functionOf_isFunction (hD1.1.2 s hs)
  have hH1_dom : RELAT_1.dom (FUNCT_1.apply (hom hS1ne hS1v hS2ne hS2v hXf2.1 hXf2.2 hfg1) s) =
      FUNCT_1.apply (MSAFREE.FreeMSA hS1ne hS1v
        (comp_isManySortedSet_nonEmpty hXf2.1 hXf2.2 hfg1).1
        (comp_isManySortedSet_nonEmpty hXf2.1 hXf2.2 hfg1).2).Sorts s :=
    FUNCT_2.functionOf_dom_eq (hD1.1.2 s hs)
      ((PBOOLE.def13_redef (reduct (MSAFREE.FreeMSA hS2ne hS2v hXf2.1 hXf2.2) hS1ne hS2ne hfg1).sorts_ms).mp hRed1_ne s hs)
  have hH2_fun := FUNCT_2.functionOf_isFunction (hhf1_msf.2 s hs)
  rw [(MSUALG_3.th2 hD1.1.1 hhf1_msf.1).2 s hs,
      FUNCT_1.th13 hH1_fun.2 hH2_fun.2 (hH1_dom.symm ▸ ht_mem),
      hD1.2.2 s hs x hx1,
      FUNCT_1.th13 hfg1.1.2 hD2.1.1.1.2 hs1_dom,
      hD2.2.2 (FUNCT_1.apply f1 s) hf1s x hx2,
      FUNCT_1.th13 hfg1.1.2 hfg2.1.2 hs1_dom]

end INSTALG1
