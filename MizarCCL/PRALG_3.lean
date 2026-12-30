module

public import MizarCCL.PRALG_2
public import MizarCCL.MSUALG_3
public import MizarCCL.MSUALG_2
public import MizarCCL.MSUALG_1
public import MizarCCL.EQREL_1
public import MizarCCL.FUNCT_6
public import MizarCCL.CARD_3
public import MizarCCL.PBOOLE
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_1
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_1
public import MizarCCL.RELAT_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.TARSKI

/-!
# PRALG_3: On the Products of Many Sorted Algebras

Translation of Mizar Mathematical Library article `PRALG_3`
(by Beata Madras, April 27, 1994).

Covers preliminaries on products and equivalence classes (`th1`–`th4`, `lm1`),
constants of many-sorted algebras and product algebras (`const` `Def1`, `th5`–`th11`),
properties of arguments of operations in product algebras (`th12`–`th22`),
projections and the universal property of product algebras (`proj` `Def2`, `th23`–`th29`),
and classes of families of many-sorted algebras with the partition isomorphism theorem
(`isMSAlgebraClass` `Def3`, `quotFamily` `Def4`, `prodClass` `Def5`, `th30`).
-/

@[expose] public section

namespace PRALG_3

universe u

/-! ## Section 1: Preliminaries (Registrations, `Th1`–`Th4`, `Lm1`) -/

/-- Cluster registration: `product AF` is non-empty. -/
theorem product_isNonEmpty {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {AF : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hAF : PRALG_2.isMSAlgebraFamily I S AF) :
    MSUALG_1.isNonEmpty (PRALG_2.product I S AF hSne hSnv hAF).toManySorted :=
  PRALG_2.SORTS_isNonEmpty hAF

/-- Cluster registration: if `X` has non-empty elements, then `id X` is non-empty (has no empty values). -/
theorem id_isNonEmpty {X : TarskiSet.{u}}
    (hX : ∀ y, y ∈ X → y ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.isEmptyYielding (RELAT_1.id X) := by
  have hm : PBOOLE.isManySortedSet X (RELAT_1.id X) :=
    ⟨FUNCT_1.id_isFunction X, (@RELAT_1.th45 X).1⟩
  refine (PBOOLE.def13_redef hm).mpr fun x hx => ?_
  rw [FUNCT_1.th18 hx]
  exact hX x hx

/-- `PRALG_3:1` (`Th1`) — if `f ∈ product F`, then `f | A ∈ product (F | A)`. -/
theorem th1 {f F A : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hF : FUNCT_1.isFunction F)
    (hmem : f ∈ CARD_3.product F) :
    RELAT_1.restrict f A ∈ CARD_3.product (RELAT_1.restrict F A) := by
  rcases (CARD_3.def5 hF f).mp hmem with ⟨_, _, rfl, hdom, hval⟩
  have hFA_fun : FUNCT_1.isFunction (RELAT_1.restrict F A) := FUNCT_1.restrict_isFunction (X := A) hF
  have hfA_fun : FUNCT_1.isFunction (RELAT_1.restrict f A) := FUNCT_1.restrict_isFunction (X := A) hf
  have hdom_eq : RELAT_1.dom (RELAT_1.restrict f A) = RELAT_1.dom (RELAT_1.restrict F A) := by
    rw [RELAT_1.th61, RELAT_1.th61, hdom]
  refine (CARD_3.def5 hFA_fun _).mpr ⟨RELAT_1.restrict f A, hfA_fun, rfl, hdom_eq, fun x hx => ?_⟩
  have hx_inter : x ∈ RELAT_1.dom F ∩ A := RELAT_1.th61 ▸ hx
  have hxF : x ∈ RELAT_1.dom F := ((XBOOLE_0.def4 _ _ _).mp hx_inter).1
  have hxA : x ∈ A := ((XBOOLE_0.def4 _ _ _).mp hx_inter).2
  rw [FUNCT_1.th49 hf.2 hxA, FUNCT_1.th49 hF.2 hxA]
  exact hval x hxF

/-- `PRALG_3:2` (`Th2`) — if `Aa = A | a` for `a ⊆ I`, then `Carrier(Aa, s) = Carrier(A, s) | a`. -/
theorem th2 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A s a Aa : TarskiSet.{u}}
    (hA : PRALG_2.isMSAlgebraFamily I S A)
    (ha : a ⊆ I) (hAa_eq : RELAT_1.restrict A a = Aa) :
    PRALG_2.Carrier a s Aa = RELAT_1.restrict (PRALG_2.Carrier I s A) a := by
  have hL := PRALG_2.Carrier_isManySortedSet a s Aa
  have hC := PRALG_2.Carrier_isManySortedSet I s A
  have hR_fun : FUNCT_1.isFunction (RELAT_1.restrict (PRALG_2.Carrier I s A) a) :=
    FUNCT_1.restrict_isFunction (X := a) hC.1
  have hR_dom : RELAT_1.dom (RELAT_1.restrict (PRALG_2.Carrier I s A) a) = a := by
    rw [RELAT_1.th61, hC.2]
    exact TARSKI.extensionality fun x =>
      ⟨fun hx => ((XBOOLE_0.def4 _ _ _).mp hx).2, fun hx => (XBOOLE_0.def4 _ _ _).mpr ⟨ha x hx, hx⟩⟩
  refine FUNCT_1.th2 hL.1 hR_fun (hL.2.trans hR_dom.symm) fun x hx => ?_
  have hxa : x ∈ a := hL.2 ▸ hx
  have hxI : x ∈ I := ha x hxa
  rw [FUNCT_1.th49 hC.1.2 hxa]
  rcases hA.2 x hxI with ⟨Ux, _, hUx⟩
  have hAa_x : PRALG_2.encodeMSAlgebra Ux = FUNCT_1.apply Aa x := by
    rw [← hAa_eq, FUNCT_1.th49 hA.1.1.2 hxa, hUx]
  rw [PRALG_2.Carrier_apply hxa hAa_x, PRALG_2.Carrier_apply hxI hUx]

/-- `PRALG_3:3` (`Th3`) — two equivalence classes in `Class EqR` sharing an element `i` are equal. -/
theorem th3 {i I EqR c1 c2 : TarskiSet.{u}}
    (hEq : EQREL_1.isEquivalenceRelation I EqR)
    (hc1 : c1 ∈ EQREL_1.Classes I EqR) (hc2 : c2 ∈ EQREL_1.Classes I EqR)
    (hi1 : i ∈ c1) (hi2 : i ∈ c2) : c1 = c2 := by
  rcases (EQREL_1.def3 hEq).mp hc1 with ⟨x1, hx1, rfl⟩
  rcases (EQREL_1.def3 hEq).mp hc2 with ⟨x2, hx2, rfl⟩
  have hrel : RELAT_1.isRelation EqR := fun p hp => by
    rcases (ZFMISC_1.def2 I I p).mp (hEq.1 p hp) with ⟨a, b, _, _, rfl⟩
    exact ⟨a, b, rfl⟩
  have h1 : TARSKI.pair x1 i ∈ EqR := (EQREL_1.th18 hrel x1 i).mp hi1
  have h2 : TARSKI.pair x2 i ∈ EqR := (EQREL_1.th18 hrel x2 i).mp hi2
  have hiF : i ∈ RELAT_1.field EqR := (XBOOLE_0.def3 _ _ _).mpr (Or.inr (RELAT_1.pair_mem_rng h1))
  have hx1F : x1 ∈ RELAT_1.field EqR := (XBOOLE_0.def3 _ _ _).mpr (Or.inl (RELAT_1.pair_mem_dom h1))
  have hx2F : x2 ∈ RELAT_1.field EqR := (XBOOLE_0.def3 _ _ _).mpr (Or.inl (RELAT_1.pair_mem_dom h2))
  have h2' : TARSKI.pair i x2 ∈ EqR := hEq.2.2.1 x2 i hx2F hiF h2
  have h12 : TARSKI.pair x1 x2 ∈ EqR := hEq.2.2.2 x1 i x2 hx1F hiF hx2F h1 h2'
  exact (EQREL_1.th35 hEq hx1).mp h12

/-- `PRALG_3:Lm1` — every element of `product f` is a function. -/
theorem lm1 {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hx : x ∈ CARD_3.product f) :
    FUNCT_1.isFunction x := by
  rcases (CARD_3.def5 hf x).mp hx with ⟨_, hgfun, rfl, _, _⟩
  exact hgfun

/-- `PRALG_3:4` (`Th4`) — for a ManySortedFunction `F` of non-empty `D` whose range `C` is a
with-common-domain functional non-empty set, for `d ∈ D` and `e ∈ DOM C`, `F.d.e = (commute F).e.d`. -/
theorem th4 {D F C d e : TarskiSet.{u}}
    (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hF : PBOOLE.isManySortedSet D F)
    (hFfy : FUNCOP_1.isFunctionYielding F)
    (hCeq : C = RELAT_1.rng F)
    (hCwcd : ∀ f g, f ∈ C → g ∈ C → RELAT_1.dom f = RELAT_1.dom g)
    (hd : d ∈ D)
    (he : e ∈ RELAT_1.dom (FUNCT_1.apply F d)) :
    FUNCT_1.apply (FUNCT_1.apply F d) e = FUNCT_1.apply (FUNCT_1.apply (FUNCT_6.commute F) e) d := by
  let E := RELAT_1.dom (FUNCT_1.apply F d)
  let U := TARSKI.union (RELAT_1.rng (PBOOLE.msLambda D (fun x => RELAT_1.rng (FUNCT_1.apply F x))))
  have hEne : E ≠ (∅ : TarskiSet.{u}) := fun h0 => (XBOOLE_0.empty_iff e).mp (h0 ▸ he)
  have hF_mem : F ∈ FUNCT_2.Funcs D (FUNCT_2.Funcs E U) := by
    refine (FUNCT_2.def2 _ _ _).mpr ⟨F, hF.1, rfl, hF.2, fun y hy => ?_⟩
    rcases (FUNCT_1.def3 hF.1.2).mp hy with ⟨x, hxdom, rfl⟩
    have hxD : x ∈ D := hF.2 ▸ hxdom
    have hfx_fun : FUNCT_1.isFunction (FUNCT_1.apply F x) := hFfy x hxdom
    have hfx_C : FUNCT_1.apply F x ∈ C := hCeq.symm ▸ hy
    have hfd_C : FUNCT_1.apply F d ∈ C := hCeq.symm ▸ FUNCT_1.th3 hF.1.2 (hF.2.symm ▸ hd)
    have hfx_dom : RELAT_1.dom (FUNCT_1.apply F x) = E := hCwcd _ _ hfx_C hfd_C
    refine (FUNCT_2.def2 _ _ _).mpr ⟨FUNCT_1.apply F x, hfx_fun, rfl, hfx_dom, fun z hz => ?_⟩
    have hL := PBOOLE.msLambda_isManySortedSet D (fun x => RELAT_1.rng (FUNCT_1.apply F x))
    exact (TARSKI.def4 _ _).mpr ⟨RELAT_1.rng (FUNCT_1.apply F x), hz,
      (FUNCT_1.def3 hL.1.2).mpr ⟨x, hL.2.symm ▸ hxD, (PBOOLE.msLambda_apply (fun x => RELAT_1.rng (FUNCT_1.apply F x)) hxD).symm⟩⟩
  exact ((FUNCT_6.th56 hDne hEne hF_mem hd he rfl rfl).1).symm

/-! ## Section 2: Constants of Many Sorted Algebras (`Def1`, `Th5`–`Th11`) -/

/-- `PRALG_3:def 1` (`Def1`) — `const(o, U0) = Den(o, U0).{}`. -/
noncomputable def const {S : MSUALG_1.ManySortedSign.{u}}
    (o : TarskiSet.{u}) (U0 : MSUALG_1.MSAlgebra S) : TarskiSet.{u} :=
  FUNCT_1.apply (MSUALG_1.Den o U0) (∅ : TarskiSet.{u})

/-- `PRALG_3:5` (`Th5`) — if `the_arity_of o = {}` and `Result(o, U0) ≠ {}`, then `const(o, U0) ∈ Result(o, U0)`. -/
theorem th5 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {o : TarskiSet.{u}}
    (ho : o ∈ S.carrier')
    (har : MSUALG_1.theArityOf S o = (∅ : TarskiSet.{u}))
    (hres : MSUALG_1.Result o U0 ≠ (∅ : TarskiSet.{u})) :
    const o U0 ∈ MSUALG_1.Result o U0 := by
  have hfn := MSUALG_1.Den_isFunctionOf (A := U0) ho
  have h0args : (∅ : TarskiSet.{u}) ∈ MSUALG_1.Args o U0 :=
    (PRALG_2.th4 ho har).symm ▸ (TARSKI.singleton_iff (∅ : TarskiSet.{u}) ∅).mpr rfl
  exact FUNCT_2.th5 hfn hres h0args

/-- `PRALG_3:6` (`Th6`) — if `(the Sorts of U0).s ≠ {}`, then `Constants(U0, s)` is the set of
`const(o, U0)` over all nullary operation symbols `o` with result sort `s`. -/
theorem th6 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {s x : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hUs : FUNCT_1.apply U0.Sorts s ≠ (∅ : TarskiSet.{u})) :
    x ∈ MSUALG_2.ConstantsAt U0 s ↔
      ∃ o, o ∈ S.carrier' ∧ MSUALG_1.theResultSortOf S o = s ∧
        MSUALG_1.theArityOf S o = (∅ : TarskiSet.{u}) ∧ x = const o U0 := by
  rw [MSUALG_2.def3]
  constructor
  · rintro ⟨_, o, ho, har, hres, hxrng⟩
    have hargs : MSUALG_1.Args o U0 = TARSKI.singleton (∅ : TarskiSet.{u}) := PRALG_2.th4 ho har
    have hfn := MSUALG_1.Den_isFunctionOf (A := U0) ho
    have hfun := FUNCT_2.functionOf_isFunction hfn
    have hres_ne : MSUALG_1.Result o U0 ≠ (∅ : TarskiSet.{u}) := by
      rw [MSUALG_1.Result_eq hSne ho, hres]; exact hUs
    have hdom : RELAT_1.dom (MSUALG_1.Den o U0) = TARSKI.singleton (∅ : TarskiSet.{u}) :=
      (FUNCT_2.functionOf_dom_eq hfn hres_ne).trans hargs
    rcases (FUNCT_1.def3 hfun.2).mp hxrng with ⟨a, ha, rfl⟩
    have ha0 : a = (∅ : TarskiSet.{u}) := (TARSKI.singleton_iff _ _).mp (hdom ▸ ha)
    exact ⟨o, ho, hres, har, by rw [ha0]; rfl⟩
  · rintro ⟨o, ho, hres, har, rfl⟩
    have hres_ne : MSUALG_1.Result o U0 ≠ (∅ : TarskiSet.{u}) := by
      rw [MSUALG_1.Result_eq hSne ho, hres]; exact hUs
    have hx_res : const o U0 ∈ MSUALG_1.Result o U0 := th5 ho har hres_ne
    have hx_s : const o U0 ∈ FUNCT_1.apply U0.Sorts s := by
      rwa [MSUALG_1.Result_eq hSne ho, hres] at hx_res
    have hfn := MSUALG_1.Den_isFunctionOf (A := U0) ho
    have hfun := FUNCT_2.functionOf_isFunction hfn
    have h0dom : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom (MSUALG_1.Den o U0) := by
      rw [FUNCT_2.functionOf_dom_eq hfn hres_ne, PRALG_2.th4 ho har]
      exact (TARSKI.singleton_iff _ _).mpr rfl
    exact ⟨hx_s, o, ho, har, hres, FUNCT_1.th3 hfun.2 h0dom⟩

/-- Helper: union of `Result(o, A.i')` over `i' ∈ I`. -/
noncomputable def unionResults (I : TarskiSet.{u}) (S : MSUALG_1.ManySortedSign.{u})
    (A o : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.union (RELAT_1.rng (PRALG_2.Carrier I (MSUALG_1.theResultSortOf S o) A))

theorem unionResults_iff {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A o x : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hA : PRALG_2.isMSAlgebraFamily I S A) (ho : o ∈ S.carrier') :
    x ∈ unionResults I S A o ↔
      ∃ i, i ∈ I ∧ ∃ Ui : MSUALG_1.MSAlgebra S, PRALG_2.encodeMSAlgebra Ui = FUNCT_1.apply A i ∧
        x ∈ MSUALG_1.Result o Ui := by
  have hC := PRALG_2.Carrier_isManySortedSet I (MSUALG_1.theResultSortOf S o) A
  unfold unionResults
  rw [TARSKI.def4]
  constructor
  · rintro ⟨Y, hxY, hYr⟩
    rcases (FUNCT_1.def3 hC.1.2).mp hYr with ⟨i, hidom, rfl⟩
    have hi : i ∈ I := hC.2 ▸ hidom
    rcases hA.2 i hi with ⟨Ui, _, hUi⟩
    rw [PRALG_2.Carrier_apply hi hUi, ← MSUALG_1.Result_eq hSne ho] at hxY
    exact ⟨i, hi, Ui, hUi, hxY⟩
  · rintro ⟨i, hi, Ui, hUi, hxR⟩
    refine ⟨FUNCT_1.apply (PRALG_2.Carrier I (MSUALG_1.theResultSortOf S o) A) i, ?_,
      (FUNCT_1.def3 hC.1.2).mpr ⟨i, hC.2.symm ▸ hi, rfl⟩⟩
    rw [PRALG_2.Carrier_apply hi hUi, ← MSUALG_1.Result_eq hSne ho]
    exact hxR

/-- `PRALG_3:7` (`Th7`) — if `the_arity_of o = {}`, then `(commute (OPER A)).o` belongs to
`Funcs(I, Funcs({{}}, union { Result(o, A.i') | i' ∈ I }))`. -/
theorem th7 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A o : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : PRALG_2.isMSAlgebraFamily I S A) (ho : o ∈ S.carrier')
    (har : MSUALG_1.theArityOf S o = (∅ : TarskiSet.{u})) :
    PRALG_2.familyOp I A o ∈
      FUNCT_2.Funcs I (FUNCT_2.Funcs (TARSKI.singleton (∅ : TarskiSet.{u})) (unionResults I S A o)) := by
  obtain ⟨i0, hi0⟩ := XBOOLE_0.th7 hIne
  rcases hA.2 i0 hi0 with ⟨U0, _, hU0⟩
  have hfam_mss := (PRALG_2.th7 hIne hSnv hA hi0 ho hU0).2
  refine (FUNCT_2.def2 _ _ _).mpr ⟨PRALG_2.familyOp I A o, hfam_mss.1, rfl, hfam_mss.2, fun y hy => ?_⟩
  rcases (FUNCT_1.def3 hfam_mss.1.2).mp hy with ⟨i, hidom, rfl⟩
  have hiI : i ∈ I := hfam_mss.2 ▸ hidom
  rcases hA.2 i hiI with ⟨Ui, hUine, hUi⟩
  rw [(PRALG_2.th7 hIne hSnv hA hiI ho hUi).1]
  have hfn := MSUALG_1.Den_isFunctionOf (A := Ui) ho
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hres_ne := MSUALG_1.Result_nonEmpty hSne hUine ho
  have hdom : RELAT_1.dom (MSUALG_1.Den o Ui) = TARSKI.singleton (∅ : TarskiSet.{u}) :=
    (FUNCT_2.functionOf_dom_eq hfn hres_ne).trans (PRALG_2.th4 ho har)
  refine (FUNCT_2.def2 _ _ _).mpr ⟨MSUALG_1.Den o Ui, hfun, rfl, hdom, fun z hz => ?_⟩
  have hzR : z ∈ MSUALG_1.Result o Ui := FUNCT_2.functionOf_rng_sub hfn z hz
  exact (unionResults_iff hSne hA ho).mpr ⟨i, hiI, Ui, hUi, hzR⟩

/-- `PRALG_3:8` (`Th8`) — if `the_arity_of o = {}`, then `const(o, product A)` belongs to
`Funcs(I, union { Result(o, A.i') | i' ∈ I })`. -/
theorem th8 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A o : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : PRALG_2.isMSAlgebraFamily I S A) (ho : o ∈ S.carrier')
    (har : MSUALG_1.theArityOf S o = (∅ : TarskiSet.{u})) :
    const o (PRALG_2.product I S A hSne hSnv hA) ∈ FUNCT_2.Funcs I (unionResults I S A o) := by
  have h7 := th7 hSne hIne hSnv hA ho har
  have h55 := FUNCT_6.th55 hIne MSUALG_1.singleton_zero_nonEmpty h7
  have hden : MSUALG_1.Den o (PRALG_2.product I S A hSne hSnv hA) =
      FUNCT_6.commute (PRALG_2.familyOp I A o) := by
    unfold MSUALG_1.Den PRALG_2.product PRALG_2.OPS
    dsimp only
    rw [PBOOLE.msLambda_apply _ ho, ite_eq_right hIne, ite_eq_left har]
  unfold const
  rw [hden]
  rcases (FUNCT_2.def2 _ _ _).mp h55 with ⟨_, hcfun, rfl, hcdom, hcrng⟩
  exact hcrng _ (FUNCT_1.th3 hcfun.2 (hcdom.symm ▸ (TARSKI.singleton_iff (∅ : TarskiSet.{u}) ∅).mpr rfl))

/-- Cluster registration: `const(o, product A)` is a function (when `the_arity_of o = {}` or generally
since for non-nullary `o` it is `apply (Den o (product A)) ∅`, and for nullary `o` it is in `Funcs`). -/
theorem const_product_isFunction {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A o : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : PRALG_2.isMSAlgebraFamily I S A) (ho : o ∈ S.carrier') :
    FUNCT_1.isFunction (const o (PRALG_2.product I S A hSne hSnv hA)) := by
  have := Classical.propDecidable (MSUALG_1.theArityOf S o = (∅ : TarskiSet.{u}))
  by_cases har : MSUALG_1.theArityOf S o = (∅ : TarskiSet.{u})
  · rcases (FUNCT_2.def2 _ _ _).mp (th8 hSne hIne hSnv hA ho har) with ⟨_, hfun, rfl, _, _⟩
    exact hfun
  · have hfn := MSUALG_1.Den_isFunctionOf (A := PRALG_2.product I S A hSne hSnv hA) ho
    have hfun := FUNCT_2.functionOf_isFunction hfn
    have hres_ne := MSUALG_1.Result_nonEmpty hSne (product_isNonEmpty hSne hSnv hA) ho
    have hdom : RELAT_1.dom (MSUALG_1.Den o (PRALG_2.product I S A hSne hSnv hA)) =
        MSUALG_1.Args o (PRALG_2.product I S A hSne hSnv hA) :=
      FUNCT_2.functionOf_dom_eq hfn hres_ne
    have h0not : (∅ : TarskiSet.{u}) ∉ RELAT_1.dom (MSUALG_1.Den o (PRALG_2.product I S A hSne hSnv hA)) := by
      rw [hdom]
      intro h0
      have h3 := PRALG_2.th3 (U0 := PRALG_2.product I S A hSne hSnv hA) hSne ho
      rw [h3.1] at h0
      have ha_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
        (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
      have hcfun := FUNCT_1.comp_isFunction ha_fs.1.1 (PRALG_2.product I S A hSne hSnv hA).sorts_ms.1
      rcases (CARD_3.def5 hcfun (∅ : TarskiSet.{u})).mp h0 with ⟨_, _, h0eq, hd0, _⟩
      have hd_ar : RELAT_1.dom (MSUALG_1.theArityOf S o) = (∅ : TarskiSet.{u}) := by
        rw [← h3.2.1, ← hd0, ← h0eq, RELAT_1.th38.1]
      exact har (RELAT_1.th41 ha_fs.1.1.1 (Or.inl hd_ar))
    unfold const
    rw [FUNCT_1.apply_of_not_mem h0not]
    exact FUNCT_1.empty_isFunction

/-- `PRALG_3:9` (`Th9`) — if `the_arity_of o = {}`, then `(const(o, product A)).i = const(o, A.i)`. -/
theorem th9 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A o i : TarskiSet.{u}}
    {Ui : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : PRALG_2.isMSAlgebraFamily I S A) (ho : o ∈ S.carrier')
    (har : MSUALG_1.theArityOf S o = (∅ : TarskiSet.{u}))
    (hi : i ∈ I) (hUi : PRALG_2.encodeMSAlgebra Ui = FUNCT_1.apply A i) :
    FUNCT_1.apply (const o (PRALG_2.product I S A hSne hSnv hA)) i = const o Ui := by
  have h7 := th7 hSne hIne hSnv hA ho har
  have hden : MSUALG_1.Den o (PRALG_2.product I S A hSne hSnv hA) =
      FUNCT_6.commute (PRALG_2.familyOp I A o) := by
    unfold MSUALG_1.Den PRALG_2.product PRALG_2.OPS
    dsimp only
    rw [PBOOLE.msLambda_apply _ ho, ite_eq_right hIne, ite_eq_left har]
  have h56 := FUNCT_6.th56 hIne MSUALG_1.singleton_zero_nonEmpty h7 hi
    ((TARSKI.singleton_iff (∅ : TarskiSet.{u}) ∅).mpr rfl) rfl rfl
  unfold const
  rw [hden, h56.1, (PRALG_2.th7 hIne hSnv hA hi ho hUi).1]

/-- `PRALG_3:10` (`Th10`) — uniqueness of `const(o, product A)`: if `dom f = I` and
`∀ i ∈ I, f.i = const(o, A.i)`, then `f = const(o, product A)`. -/
theorem th10 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A o f : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : PRALG_2.isMSAlgebraFamily I S A) (ho : o ∈ S.carrier')
    (har : MSUALG_1.theArityOf S o = (∅ : TarskiSet.{u}))
    (hf : FUNCT_1.isFunction f) (hfdom : RELAT_1.dom f = I)
    (hval : ∀ i, i ∈ I → ∀ Ui : MSUALG_1.MSAlgebra S, PRALG_2.encodeMSAlgebra Ui = FUNCT_1.apply A i →
      FUNCT_1.apply f i = const o Ui) :
    f = const o (PRALG_2.product I S A hSne hSnv hA) := by
  rcases (FUNCT_2.def2 _ _ _).mp (th8 hSne hIne hSnv hA ho har) with ⟨_, hcfun, hceq, hcdom, _⟩
  refine FUNCT_1.th2 hf (hceq ▸ hcfun) (hfdom.trans (hceq ▸ hcdom).symm) fun i hi => ?_
  have hiI : i ∈ I := hfdom ▸ hi
  rcases hA.2 i hiI with ⟨Ui, _, hUi⟩
  rw [hval i hiI Ui hUi, th9 hSne hIne hSnv hA ho har hiI hUi]

/-- `PRALG_3:11` (`Th11`) — for nullary `o` and `e = {}`, `F # e = {}`. -/
theorem th11 {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 : MSUALG_1.MSAlgebra S} {o e F : TarskiSet.{u}}
    (ho : o ∈ S.carrier')
    (he : e = (∅ : TarskiSet.{u}))
    (har : MSUALG_1.theArityOf S o = (∅ : TarskiSet.{u}))
    (hF : PBOOLE.isManySortedFunctionOf S.carrier U1.Sorts U2.Sorts F) :
    MSUALG_3.msApp (S := S) o F e = (∅ : TarskiSet.{u}) := by
  have hfun : FUNCT_1.isFunction (MSUALG_3.msApp (S := S) o F e) := by
    unfold MSUALG_3.msApp
    exact (PBOOLE.msLambda_isManySortedSet _ _).1
  have hdom : RELAT_1.dom (MSUALG_3.msApp (S := S) o F e) = (∅ : TarskiSet.{u}) := by
    unfold MSUALG_3.msApp
    rw [(PBOOLE.msLambda_isManySortedSet _ _).2, har, RELAT_1.th38.1]
  have _ := he; have _ := ho; have _ := hF
  exact RELAT_1.th41 hfun.1 (Or.inl hdom)


/-! ## Section 3: Properties of Arguments of Operations in Many Sorted Algebras (`Th12`–`Th22`) -/

/-- `PRALG_3:12` (`Th12`) — for non-empty `U1, U2`, `F : U1 → U2`, and `x ∈ Args(o, U1)`,
`x ∈ product (doms (F * the_arity_of o))`. -/
theorem th12 {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 : MSUALG_1.MSAlgebra S} {o F x : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (ho : o ∈ S.carrier')
    (hU2ne : MSUALG_1.isNonEmpty U2.toManySorted)
    (hF : PBOOLE.isManySortedFunctionOf S.carrier U1.Sorts U2.Sorts F)
    (hx : x ∈ MSUALG_1.Args o U1) :
    x ∈ CARD_3.product (FUNCT_6.doms (RELAT_1.comp (MSUALG_1.theArityOf S o) F)) := by
  have ha_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
  have h3 := PRALG_2.th3 (U0 := U1) hSne ho
  rw [h3.1] at hx
  have hcu_fun := FUNCT_1.comp_isFunction ha_fs.1.1 U1.sorts_ms.1
  have hFa_fun := FUNCT_1.comp_isFunction ha_fs.1.1 hF.1.1
  have hdom_Fa : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) F) = RELAT_1.dom (MSUALG_1.theArityOf S o) := by
    apply TARSKI.extensionality; intro k; rw [FUNCT_1.th11 ha_fs.1.1.2, hF.1.2]
    exact ⟨fun z => z.1, fun hk => ⟨hk, ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
  have hdoms_eq : FUNCT_6.doms (RELAT_1.comp (MSUALG_1.theArityOf S o) F) =
      RELAT_1.comp (MSUALG_1.theArityOf S o) U1.Sorts := by
    have hinv : ∀ k, k ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) →
        k ∈ RELAT_1.invimage (RELAT_1.comp (MSUALG_1.theArityOf S o) F)
          (FUNCT_6.SubFuncs (RELAT_1.rng (RELAT_1.comp (MSUALG_1.theArityOf S o) F))) := fun k hk => by
      have hk_fa : k ∈ RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) F) := hdom_Fa.symm ▸ hk
      have hsk : FUNCT_1.apply (MSUALG_1.theArityOf S o) k ∈ S.carrier :=
        ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨k, hk, rfl⟩)
      have hfk_fun : FUNCT_1.isFunction (FUNCT_1.apply (RELAT_1.comp (MSUALG_1.theArityOf S o) F) k) := by
        rw [FUNCT_1.th12 ha_fs.1.1.2 hF.1.1.2 hk_fa]
        exact FUNCT_2.functionOf_isFunction (hF.2 _ hsk)
      exact (FUNCT_1.def7 hFa_fun.2).mpr
        ⟨hk_fa, (FUNCT_6.def1 _ _).mpr ⟨(FUNCT_1.def3 hFa_fun.2).mpr ⟨k, hk_fa, rfl⟩, hfk_fun⟩⟩
    have hd_dom : RELAT_1.dom (FUNCT_6.doms (RELAT_1.comp (MSUALG_1.theArityOf S o) F)) =
        RELAT_1.dom (MSUALG_1.theArityOf S o) := by
      rw [(FUNCT_6.def2 _).1]
      apply TARSKI.extensionality; intro k
      exact ⟨fun hk => hdom_Fa ▸ ((FUNCT_1.def7 hFa_fun.2).mp hk).1, fun hk => hinv k hk⟩
    refine FUNCT_1.th2 (FUNCT_6.doms_isFunction _) hcu_fun (hd_dom.trans h3.2.1.symm) fun k hk => ?_
    have hkar : k ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hd_dom ▸ hk
    have hsk : FUNCT_1.apply (MSUALG_1.theArityOf S o) k ∈ S.carrier :=
      ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨k, hkar, rfl⟩)
    rw [(FUNCT_6.def2 _).2 k (hinv k hkar),
        FUNCT_1.th12 ha_fs.1.1.2 hF.1.1.2 (hdom_Fa.symm ▸ hkar),
        FUNCT_1.th12 ha_fs.1.1.2 U1.sorts_ms.1.2 (h3.2.1.symm ▸ hkar)]
    have hU2s : FUNCT_1.apply U2.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) k) ≠ (∅ : TarskiSet.{u}) :=
      (PBOOLE.def13_redef U2.sorts_ms).mp hU2ne _ hsk
    exact FUNCT_2.functionOf_dom_eq (hF.2 _ hsk) hU2s
  rwa [hdoms_eq]

/-- `PRALG_3:13` (`Th13`) — for `n ∈ dom (the_arity_of o)`, `(F # x).n = F.((the_arity_of o).n).(x.n)`. -/
theorem th13 {S : MSUALG_1.ManySortedSign.{u}} {o F x n : TarskiSet.{u}}
    (hn : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o)) :
    FUNCT_1.apply (MSUALG_3.msApp (S := S) o F x) n =
      FUNCT_1.apply (FUNCT_1.apply F (FUNCT_1.apply (MSUALG_1.theArityOf S o) n)) (FUNCT_1.apply x n) :=
  MSUALG_3.def6 hn

/-- `PRALG_3:14` (`Th14`) — for `x ∈ Args(o, product A)`,
`x ∈ Funcs(dom (the_arity_of o), Funcs(I, unionFamilySorts I A))`. -/
theorem th14 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A o x : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : PRALG_2.isMSAlgebraFamily I S A) (ho : o ∈ S.carrier')
    (hx : x ∈ MSUALG_1.Args o (PRALG_2.product I S A hSne hSnv hA)) :
    x ∈ FUNCT_2.Funcs (RELAT_1.dom (MSUALG_1.theArityOf S o))
      (FUNCT_2.Funcs I (PRALG_2.unionFamilySorts I A)) := by
  have ha_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
  have hS := PRALG_2.SORTS_isManySortedSet I S A
  have h3 := PRALG_2.th3 (U0 := PRALG_2.product I S A hSne hSnv hA) hSne ho
  rw [h3.1] at hx
  have hca_fun := FUNCT_1.comp_isFunction ha_fs.1.1 hS.1
  rcases (CARD_3.def5 hca_fun x).mp hx with ⟨_, hxfun, rfl, hxdom, hxval⟩
  refine (FUNCT_2.def2 _ _ _).mpr ⟨x, hxfun, rfl, hxdom.trans h3.2.1, fun y hy => ?_⟩
  rcases (FUNCT_1.def3 hxfun.2).mp hy with ⟨k, hkdom, rfl⟩
  have hk : k ∈ RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) (PRALG_2.SORTS I S A)) := hxdom ▸ hkdom
  have hkar : k ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := h3.2.1 ▸ hk
  have hsk : FUNCT_1.apply (MSUALG_1.theArityOf S o) k ∈ S.carrier :=
    ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨k, hkar, rfl⟩)
  have hxk := hxval k hk
  rw [FUNCT_1.th12 ha_fs.1.1.2 hS.1.2 hk, PRALG_2.def10 hsk] at hxk
  have hCk := PRALG_2.Carrier_isManySortedSet I (FUNCT_1.apply (MSUALG_1.theArityOf S o) k) A
  rcases (CARD_3.def5 hCk.1 _).mp hxk with ⟨gk, hgkfun, hgkeq, hgkdom, hgkval⟩
  refine (FUNCT_2.def2 _ _ _).mpr ⟨gk, hgkfun, hgkeq, hgkdom.trans hCk.2, fun z hz => ?_⟩
  rcases (FUNCT_1.def3 hgkfun.2).mp hz with ⟨i, hidom, rfl⟩
  have hiI : i ∈ I := hCk.2 ▸ (hgkdom ▸ hidom)
  rcases hA.2 i hiI with ⟨Ui, _, hUi⟩
  have hval := hgkval i (hCk.2.symm ▸ hiI)
  rw [PRALG_2.Carrier_apply hiI hUi] at hval
  exact (PRALG_2.unionFamilySorts_iff hA).mpr ⟨i, hiI, Ui, hUi,
    (TARSKI.def4 _ _).mpr ⟨_, hval, (FUNCT_1.def3 Ui.sorts_ms.1.2).mpr ⟨_, Ui.sorts_ms.2.symm ▸ hsk, rfl⟩⟩⟩

/-- `PRALG_3:15` (`Th15`) — for `x ∈ Args(o, product A)` and `n ∈ dom (the_arity_of o)`,
`x.n ∈ product Carrier(A, (the_arity_of o).n)`. -/
theorem th15 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A o x n : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : PRALG_2.isMSAlgebraFamily I S A) (ho : o ∈ S.carrier')
    (hx : x ∈ MSUALG_1.Args o (PRALG_2.product I S A hSne hSnv hA))
    (hn : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o)) :
    FUNCT_1.apply x n ∈ CARD_3.product (PRALG_2.Carrier I (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) A) := by
  have ha_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
  have hS := PRALG_2.SORTS_isManySortedSet I S A
  have h3 := PRALG_2.th3 (U0 := PRALG_2.product I S A hSne hSnv hA) hSne ho
  rw [h3.1] at hx
  have hca_fun := FUNCT_1.comp_isFunction ha_fs.1.1 hS.1
  rcases (CARD_3.def5 hca_fun x).mp hx with ⟨_, _, rfl, _, hxval⟩
  have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
    ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨n, hn, rfl⟩)
  have hxn := hxval n (h3.2.1.symm ▸ hn)
  rwa [FUNCT_1.th12 ha_fs.1.1.2 hS.1.2 (h3.2.1.symm ▸ hn), PRALG_2.def10 hsn] at hxn

/-- `PRALG_3:16` (`Th16`) — for `i ∈ I`, `n ∈ dom (the_arity_of o)`, `s = (the_arity_of o).n`,
`y ∈ Args(o, product A)`, and `g = y.n`, we have `g.i ∈ (the Sorts of A.i).s`. -/
theorem th16 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A o i n s y g : TarskiSet.{u}}
    {Ui : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : PRALG_2.isMSAlgebraFamily I S A) (ho : o ∈ S.carrier')
    (hi : i ∈ I) (hUi : PRALG_2.encodeMSAlgebra Ui = FUNCT_1.apply A i)
    (hn : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o))
    (hs : s = FUNCT_1.apply (MSUALG_1.theArityOf S o) n)
    (hy : y ∈ MSUALG_1.Args o (PRALG_2.product I S A hSne hSnv hA))
    (hg : g = FUNCT_1.apply y n) :
    FUNCT_1.apply g i ∈ FUNCT_1.apply Ui.Sorts s := by
  have h15 := th15 hSne hSnv hA ho hy hn
  rw [← hg, ← hs] at h15
  have hC := PRALG_2.Carrier_isManySortedSet I s A
  rcases (CARD_3.def5 hC.1 g).mp h15 with ⟨_, _, rfl, _, hval⟩
  have hv := hval i (hC.2.symm ▸ hi)
  rwa [PRALG_2.Carrier_apply hi hUi] at hv

/-- `PRALG_3:17` (`Th17`) — for `y ∈ Args(o, product A)` with `the_arity_of o ≠ {}`,
`commute y ∈ product (doms (A?.o))`. -/
theorem th17 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A o y : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : PRALG_2.isMSAlgebraFamily I S A) (ho : o ∈ S.carrier')
    (har : MSUALG_1.theArityOf S o ≠ (∅ : TarskiSet.{u}))
    (hy : y ∈ MSUALG_1.Args o (PRALG_2.product I S A hSne hSnv hA)) :
    FUNCT_6.commute y ∈ CARD_3.product (FUNCT_6.doms (PRALG_2.familyOp I A o)) := by
  have ha_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
  have hdom_ar_ne : RELAT_1.dom (MSUALG_1.theArityOf S o) ≠ (∅ : TarskiSet.{u}) :=
    fun hd => har (RELAT_1.th41 ha_fs.1.1.1 (Or.inl hd))
  have hy_mem := th14 hSne hSnv hA ho hy
  have hcy_mem := FUNCT_6.th55 hdom_ar_ne hIne hy_mem
  have h11 := PRALG_2.th11 hSne hIne hSnv hA ho
  rcases (FUNCT_2.def2 _ _ _).mp hcy_mem with ⟨_, hcyfun, rfl, hcydom, hcyrng⟩
  refine (CARD_3.def5 (FUNCT_6.doms_isFunction _) _).mpr
    ⟨FUNCT_6.commute y, hcyfun, rfl, hcydom.trans h11.1.symm, fun i hi => ?_⟩
  have hiI : i ∈ I := h11.1 ▸ hi
  rcases hA.2 i hiI with ⟨Ui, _, hUi⟩
  rw [h11.2 i hiI Ui hUi]
  have h3 := PRALG_2.th3 (U0 := Ui) hSne ho
  rw [h3.1]
  have hcu_fun := FUNCT_1.comp_isFunction ha_fs.1.1 Ui.sorts_ms.1
  have hcyi_mem : FUNCT_1.apply (FUNCT_6.commute y) i ∈
      FUNCT_2.Funcs (RELAT_1.dom (MSUALG_1.theArityOf S o)) (PRALG_2.unionFamilySorts I A) :=
    hcyrng _ (FUNCT_1.th3 hcyfun.2 (hcydom.symm ▸ hiI))
  rcases (FUNCT_2.def2 _ _ _).mp hcyi_mem with ⟨hif, hif_fun, hif_eq, hif_dom, _⟩
  rw [hif_eq]
  refine (CARD_3.def5 hcu_fun hif).mpr ⟨hif, hif_fun, rfl, hif_dom.trans h3.2.1.symm, fun k hk => ?_⟩
  have hkar : k ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := h3.2.1 ▸ hk
  rw [FUNCT_1.th12 ha_fs.1.1.2 Ui.sorts_ms.1.2 hk]
  have h56 := FUNCT_6.th56 hdom_ar_ne hIne hy_mem hkar hiI rfl hif_eq
  rw [h56.1]
  exact th16 hSne hSnv hA ho hiI hUi hkar rfl hy rfl

/-- `PRALG_3:18` (`Th18`) — for `y ∈ Args(o, product A)` with `the_arity_of o ≠ {}`,
`y ∈ dom (Commute (Frege (A?.o)))`. -/
theorem th18 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A o y : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : PRALG_2.isMSAlgebraFamily I S A) (ho : o ∈ S.carrier')
    (har : MSUALG_1.theArityOf S o ≠ (∅ : TarskiSet.{u}))
    (hy : y ∈ MSUALG_1.Args o (PRALG_2.product I S A hSne hSnv hA)) :
    y ∈ RELAT_1.dom (PRALG_2.Commute (FUNCT_6.Frege (PRALG_2.familyOp I A o))) := by
  have ha_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
  have hdom_ar_ne : RELAT_1.dom (MSUALG_1.theArityOf S o) ≠ (∅ : TarskiSet.{u}) :=
    fun hd => har (RELAT_1.th41 ha_fs.1.1.1 (Or.inl hd))
  have hy_mem := th14 hSne hSnv hA ho hy
  have hcy_dom : FUNCT_6.commute y ∈ RELAT_1.dom (FUNCT_6.Frege (PRALG_2.familyOp I A o)) :=
    (FUNCT_6.def7 _).1.symm ▸ th17 hSne hIne hSnv hA ho har hy
  exact ((PRALG_2.def1 _).1 y).mpr
    ⟨FUNCT_6.commute y, FUNCT_6.commute_isFunction y, hcy_dom, (FUNCT_6.th57 hdom_ar_ne hIne hy_mem).symm⟩

/-- `PRALG_3:19` (`Th19`) — for `x ∈ Args(o, product A)`,
`Den(o, product A).x ∈ product Carrier(A, the_result_sort_of o)`. -/
theorem th19 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A o x : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : PRALG_2.isMSAlgebraFamily I S A) (ho : o ∈ S.carrier')
    (hx : x ∈ MSUALG_1.Args o (PRALG_2.product I S A hSne hSnv hA)) :
    FUNCT_1.apply (MSUALG_1.Den o (PRALG_2.product I S A hSne hSnv hA)) x ∈
      CARD_3.product (PRALG_2.Carrier I (MSUALG_1.theResultSortOf S o) A) := by
  have hfn := MSUALG_1.Den_isFunctionOf (A := PRALG_2.product I S A hSne hSnv hA) ho
  have hres_ne := MSUALG_1.Result_nonEmpty hSne (product_isNonEmpty hSne hSnv hA) ho
  have hmem := FUNCT_2.th5 hfn hres_ne hx
  rw [MSUALG_1.Result_eq hSne ho] at hmem
  dsimp only [PRALG_2.product] at hmem
  rwa [PRALG_2.def10 (MSUALG_1.theResultSortOf_mem hSne ho)] at hmem

/-- `PRALG_3:20` (`Th20`) — for `the_arity_of o ≠ {}` and `x ∈ Args(o, product A)`,
`(commute x).i ∈ Args(o, A.i)`. -/
theorem th20 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A o i x : TarskiSet.{u}}
    {Ui : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : PRALG_2.isMSAlgebraFamily I S A) (ho : o ∈ S.carrier')
    (har : MSUALG_1.theArityOf S o ≠ (∅ : TarskiSet.{u}))
    (hi : i ∈ I) (hUi : PRALG_2.encodeMSAlgebra Ui = FUNCT_1.apply A i)
    (hx : x ∈ MSUALG_1.Args o (PRALG_2.product I S A hSne hSnv hA)) :
    FUNCT_1.apply (FUNCT_6.commute x) i ∈ MSUALG_1.Args o Ui := by
  have h17 := th17 hSne hIne hSnv hA ho har hx
  have h11 := PRALG_2.th11 hSne hIne hSnv hA ho
  rcases (CARD_3.def5 (FUNCT_6.doms_isFunction _) _).mp h17 with ⟨_, _, hceq, _, hval⟩
  have hv := hval i (h11.1.symm ▸ hi)
  rwa [← hceq, h11.2 i hi Ui hUi] at hv

/-- `PRALG_3:21` (`Th21`) — for `x ∈ Args(o, product A)`, `n ∈ dom (the_arity_of o)`, and `f = x.n`,
`((commute x).i).n = f.i`. -/
theorem th21 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A o i x n f : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : PRALG_2.isMSAlgebraFamily I S A) (ho : o ∈ S.carrier')
    (hi : i ∈ I) (hx : x ∈ MSUALG_1.Args o (PRALG_2.product I S A hSne hSnv hA))
    (hn : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o))
    (hf : f = FUNCT_1.apply x n) :
    FUNCT_1.apply (FUNCT_1.apply (FUNCT_6.commute x) i) n = FUNCT_1.apply f i := by
  have hdom_ar_ne : RELAT_1.dom (MSUALG_1.theArityOf S o) ≠ (∅ : TarskiSet.{u}) :=
    fun hd => (XBOOLE_0.empty_iff n).mp (hd ▸ hn)
  have hx_mem := th14 hSne hSnv hA ho hx
  have h56 := FUNCT_6.th56 hdom_ar_ne hIne hx_mem hn hi hf.symm rfl
  exact h56.1

/-- `PRALG_3:22` (`Th22`) — for `the_arity_of o ≠ {}`, `y ∈ Args(o, product A)`, `i' ∈ I`, and
`g = Den(o, product A).y`, we have `g.i' = Den(o, A.i').((commute y).i')`. -/
theorem th22 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A o y i' g : TarskiSet.{u}}
    {Ui' : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : PRALG_2.isMSAlgebraFamily I S A) (ho : o ∈ S.carrier')
    (har : MSUALG_1.theArityOf S o ≠ (∅ : TarskiSet.{u}))
    (hy : y ∈ MSUALG_1.Args o (PRALG_2.product I S A hSne hSnv hA))
    (hi' : i' ∈ I) (hUi' : PRALG_2.encodeMSAlgebra Ui' = FUNCT_1.apply A i')
    (hg : g = FUNCT_1.apply (MSUALG_1.Den o (PRALG_2.product I S A hSne hSnv hA)) y) :
    FUNCT_1.apply g i' = FUNCT_1.apply (MSUALG_1.Den o Ui') (FUNCT_1.apply (FUNCT_6.commute y) i') := by
  have hden : MSUALG_1.Den o (PRALG_2.product I S A hSne hSnv hA) =
      PRALG_2.Commute (FUNCT_6.Frege (PRALG_2.familyOp I A o)) := by
    unfold MSUALG_1.Den PRALG_2.product PRALG_2.OPS
    dsimp only
    rw [PBOOLE.msLambda_apply _ ho, ite_eq_right hIne, ite_eq_right har]
  have hy_dom := th18 hSne hIne hSnv hA ho har hy
  rw [hg, hden, (PRALG_2.def1 _).2 y hy_dom]
  have hcy_p := th17 hSne hIne hSnv hA ho har hy
  have hfam := PRALG_2.th7 hIne hSnv hA hi' ho hUi'
  have h37 := FUNCT_6.th37 hfam.2.1 (FUNCT_2.functionOf_isFunction (MSUALG_1.Den_isFunctionOf (A := Ui') ho))
    (hfam.2.2.symm ▸ hi') hfam.1.symm hcy_p rfl
  exact h37.2.1


/-! ## Section 4: The Projection of a Family of Many Sorted Algebras (`Def2`, `Th23`–`Th29`) -/

/-- `PRALG_3:def 2` (`Def2`) — projection `proj(A, i)`: a ManySortedFunction from `product A` to `A.i`
with `proj(A, i).s = CARD_3.proj (Carrier(A, s)) i`. -/
noncomputable def proj (I : TarskiSet.{u}) (S : MSUALG_1.ManySortedSign.{u}) (A i : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda S.carrier (fun s => CARD_3.proj (PRALG_2.Carrier I s A) i)

theorem def2 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A i s : TarskiSet.{u}}
    (hs : s ∈ S.carrier) :
    FUNCT_1.apply (proj I S A i) s = CARD_3.proj (PRALG_2.Carrier I s A) i :=
  PBOOLE.msLambda_apply _ hs

theorem proj_isManySortedFunctionOf {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A i : TarskiSet.{u}}
    {Ui : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : PRALG_2.isMSAlgebraFamily I S A) (hi : i ∈ I)
    (hUi : PRALG_2.encodeMSAlgebra Ui = FUNCT_1.apply A i) :
    PBOOLE.isManySortedFunctionOf S.carrier
      (PRALG_2.product I S A hSne hSnv hA).Sorts Ui.Sorts (proj I S A i) := by
  refine ⟨PBOOLE.msLambda_isManySortedSet S.carrier _, fun s hs => ?_⟩
  rw [def2 hs]
  dsimp only [PRALG_2.product]
  rw [PRALG_2.def10 hs]
  have hC := PRALG_2.Carrier_isManySortedSet I s A
  have h16 := CARD_3.def16 (PRALG_2.Carrier I s A) i
  refine FUNCT_2.functionOf_of (CARD_3.proj_isFunction _ _) h16.1 fun y hy => ?_
  rcases (FUNCT_1.def3 (CARD_3.proj_isFunction _ _).2).mp hy with ⟨f, hfdom, rfl⟩
  rw [h16.2 f hfdom]
  rcases (CARD_3.def5 hC.1 f).mp (h16.1 ▸ hfdom) with ⟨_, _, rfl, _, hval⟩
  have hv := hval i (hC.2.symm ▸ hi)
  rwa [PRALG_2.Carrier_apply hi hUi] at hv

/-- `PRALG_3:23` (`Th23`) — for `x ∈ Args(o, product A)` with `the_arity_of o ≠ {}`,
`proj(A, i) # x = (commute x).i`. -/
theorem th23 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A o i x : TarskiSet.{u}}
    {Ui : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : PRALG_2.isMSAlgebraFamily I S A) (ho : o ∈ S.carrier')
    (har : MSUALG_1.theArityOf S o ≠ (∅ : TarskiSet.{u}))
    (hi : i ∈ I) (hUi : PRALG_2.encodeMSAlgebra Ui = FUNCT_1.apply A i)
    (hx : x ∈ MSUALG_1.Args o (PRALG_2.product I S A hSne hSnv hA)) :
    MSUALG_3.hashApp (S := S) o (proj I S A i) x = FUNCT_1.apply (FUNCT_6.commute x) i := by
  have ha_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
  have hUine : MSUALG_1.isNonEmpty Ui.toManySorted := by
    rcases hA.2 i hi with ⟨Ui', hne', hUi'⟩
    exact PRALG_2.encodeMSAlgebra_inj (hUi.trans hUi'.symm) ▸ hne'
  have hA1 : MSUALG_1.Args o (PRALG_2.product I S A hSne hSnv hA) ≠ (∅ : TarskiSet.{u}) :=
    fun h0 => (XBOOLE_0.empty_iff x).mp (h0 ▸ hx)
  have hcx_mem := th20 hSne hIne hSnv hA ho har hi hUi hx
  have hA2 : MSUALG_1.Args o Ui ≠ (∅ : TarskiSet.{u}) :=
    fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hcx_mem)
  have hproj_msf := proj_isManySortedFunctionOf hSne hSnv hA hi hUi
  rw [MSUALG_3.hashApp_eq_msApp hSne ho hproj_msf hx hA1 hA2]
  have hL_fun := MSUALG_3.msApp_isFunction (S := S) o (proj I S A i) x
  have hL_dom : RELAT_1.dom (MSUALG_3.msApp (S := S) o (proj I S A i) x) =
      RELAT_1.dom (MSUALG_1.theArityOf S o) := (PBOOLE.msLambda_isManySortedSet _ _).2
  have h3 := PRALG_2.th3 (U0 := Ui) hSne ho
  rw [h3.1] at hcx_mem
  have hcu_fun := FUNCT_1.comp_isFunction ha_fs.1.1 Ui.sorts_ms.1
  rcases (CARD_3.def5 hcu_fun _).mp hcx_mem with ⟨g, hgfun, hgeq, hgdom, _⟩
  rw [hgeq]
  refine FUNCT_1.th2 hL_fun hgfun (hL_dom.trans (hgdom.trans h3.2.1).symm) fun n hn => ?_
  have hnar : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hL_dom ▸ hn
  have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
    ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨n, hnar, rfl⟩)
  rw [MSUALG_3.def6 hnar, def2 hsn, ← hgeq, th21 hSne hIne hSnv hA ho hi hx hnar rfl]
  have h15 := th15 hSne hSnv hA ho hx hnar
  have h16 := CARD_3.def16 (PRALG_2.Carrier I (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) A) i
  exact h16.2 _ (h16.1.symm ▸ h15)

/-- `PRALG_3:24` (`Th24`) — `proj(A, i)` is a homomorphism from `product A` to `A.i`. -/
theorem th24 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A i : TarskiSet.{u}}
    {Ui : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : PRALG_2.isMSAlgebraFamily I S A) (hi : i ∈ I)
    (hUi : PRALG_2.encodeMSAlgebra Ui = FUNCT_1.apply A i) :
    MSUALG_3.isHomomorphism (PRALG_2.product I S A hSne hSnv hA) Ui (proj I S A i) := by
  intro o ho hA1 x hx
  have hres_s : MSUALG_1.theResultSortOf S o ∈ S.carrier := MSUALG_1.theResultSortOf_mem hSne ho
  rw [def2 hres_s]
  have h19 := th19 hSne hSnv hA ho hx
  have h16 := CARD_3.def16 (PRALG_2.Carrier I (MSUALG_1.theResultSortOf S o) A) i
  rw [h16.2 _ (h16.1.symm ▸ h19)]
  have := Classical.propDecidable (MSUALG_1.theArityOf S o = (∅ : TarskiSet.{u}))
  by_cases har : MSUALG_1.theArityOf S o = (∅ : TarskiSet.{u})
  · have hx0 : x = (∅ : TarskiSet.{u}) :=
      (TARSKI.singleton_iff (∅ : TarskiSet.{u}) x).mp ((PRALG_2.th4 ho har) ▸ hx)
    have hA2 : MSUALG_1.Args o Ui ≠ (∅ : TarskiSet.{u}) := by
      rw [PRALG_2.th4 ho har]; exact MSUALG_1.singleton_zero_nonEmpty
    have hproj_msf := proj_isManySortedFunctionOf hSne hSnv hA hi hUi
    rw [MSUALG_3.hashApp_eq_msApp hSne ho hproj_msf hx hA1 hA2,
        th11 ho hx0 har hproj_msf, hx0]
    exact th9 hSne hIne hSnv hA ho har hi hUi
  · rw [th23 hSne hIne hSnv hA ho har hi hUi hx]
    exact th22 hSne hIne hSnv hA ho har hx hi hUi rfl

/-- `PRALG_3:25` (`Th25`) — for a family `F` of homomorphisms `U1 → A.i`, `F ∈ Funcs(I, Funcs(S.carrier, ...))`
and `(commute F).s.i = F.i.s`. -/
theorem th25 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A F s i : TarskiSet.{u}}
    {U1 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hA : PRALG_2.isMSAlgebraFamily I S A)
    (hF : PBOOLE.isManySortedSet I F)
    (hFhom : ∀ j, j ∈ I → ∀ Uj : MSUALG_1.MSAlgebra S, PRALG_2.encodeMSAlgebra Uj = FUNCT_1.apply A j →
      PBOOLE.isManySortedFunctionOf S.carrier U1.Sorts Uj.Sorts (FUNCT_1.apply F j) ∧
      MSUALG_3.isHomomorphism U1 Uj (FUNCT_1.apply F j))
    (hs : s ∈ S.carrier) (hi : i ∈ I) :
    let R := TARSKI.union (RELAT_1.rng (PBOOLE.msLambda I (fun j => RELAT_1.rng (FUNCT_1.apply F j))))
    F ∈ FUNCT_2.Funcs I (FUNCT_2.Funcs S.carrier R) ∧
    FUNCT_1.apply (FUNCT_1.apply (FUNCT_6.commute F) s) i = FUNCT_1.apply (FUNCT_1.apply F i) s := by
  intro R
  have hF_mem : F ∈ FUNCT_2.Funcs I (FUNCT_2.Funcs S.carrier R) := by
    refine (FUNCT_2.def2 _ _ _).mpr ⟨F, hF.1, rfl, hF.2, fun y hy => ?_⟩
    rcases (FUNCT_1.def3 hF.1.2).mp hy with ⟨j, hjdom, rfl⟩
    have hjI : j ∈ I := hF.2 ▸ hjdom
    rcases hA.2 j hjI with ⟨Uj, _, hUj⟩
    have hFj := (hFhom j hjI Uj hUj).1
    refine (FUNCT_2.def2 _ _ _).mpr ⟨FUNCT_1.apply F j, hFj.1.1, rfl, hFj.1.2, fun z hz => ?_⟩
    have hL := PBOOLE.msLambda_isManySortedSet I (fun j => RELAT_1.rng (FUNCT_1.apply F j))
    exact (TARSKI.def4 _ _).mpr ⟨RELAT_1.rng (FUNCT_1.apply F j), hz,
      (FUNCT_1.def3 hL.1.2).mpr ⟨j, hL.2.symm ▸ hjI,
        (PBOOLE.msLambda_apply (fun j => RELAT_1.rng (FUNCT_1.apply F j)) hjI).symm⟩⟩
  refine ⟨hF_mem, (FUNCT_6.th56 hIne hSne hF_mem hi hs rfl rfl).1⟩

/-- `PRALG_3:26` (`Th26`) — for a family `F` of homomorphisms `U1 → A.i`,
`(commute F).s ∈ Funcs(I, Funcs(U1.Sorts.s, unionFamilySorts I A))`. -/
theorem th26 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A F s : TarskiSet.{u}}
    {U1 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hA : PRALG_2.isMSAlgebraFamily I S A)
    (hF : PBOOLE.isManySortedSet I F)
    (hFhom : ∀ j, j ∈ I → ∀ Uj : MSUALG_1.MSAlgebra S, PRALG_2.encodeMSAlgebra Uj = FUNCT_1.apply A j →
      PBOOLE.isManySortedFunctionOf S.carrier U1.Sorts Uj.Sorts (FUNCT_1.apply F j) ∧
      MSUALG_3.isHomomorphism U1 Uj (FUNCT_1.apply F j))
    (hs : s ∈ S.carrier) :
    FUNCT_1.apply (FUNCT_6.commute F) s ∈
      FUNCT_2.Funcs I (FUNCT_2.Funcs (FUNCT_1.apply U1.Sorts s) (PRALG_2.unionFamilySorts I A)) := by
  obtain ⟨i0, hi0⟩ := XBOOLE_0.th7 hIne
  have h25 := th25 hSne hIne hA hF hFhom hs hi0
  have h55 := FUNCT_6.th55 hIne hSne h25.1
  rcases (FUNCT_2.def2 _ _ _).mp h55 with ⟨_, hcfun, rfl, hcdom, hcrng⟩
  have hcFs_mem := hcrng _ (FUNCT_1.th3 hcfun.2 (hcdom.symm ▸ hs))
  rcases (FUNCT_2.def2 _ _ _).mp hcFs_mem with ⟨g, hgfun, hgeq, hgdom, _⟩
  refine (FUNCT_2.def2 _ _ _).mpr ⟨g, hgfun, hgeq, hgdom, fun y hy => ?_⟩
  rcases (FUNCT_1.def3 hgfun.2).mp hy with ⟨j, hjdom, rfl⟩
  have hjI : j ∈ I := hgdom ▸ hjdom
  have hgj : FUNCT_1.apply g j = FUNCT_1.apply (FUNCT_1.apply F j) s := by
    rw [← hgeq]
    exact (th25 hSne hIne hA hF hFhom hs hjI).2
  rcases hA.2 j hjI with ⟨Uj, hUjne, hUj⟩
  have hFjs := ((hFhom j hjI Uj hUj).1).2 s hs
  have hUjs_ne : FUNCT_1.apply Uj.Sorts s ≠ (∅ : TarskiSet.{u}) :=
    (PBOOLE.def13_redef Uj.sorts_ms).mp hUjne s hs
  rw [hgj]
  refine (FUNCT_2.def2 _ _ _).mpr
    ⟨FUNCT_1.apply (FUNCT_1.apply F j) s, FUNCT_2.functionOf_isFunction hFjs, rfl,
     FUNCT_2.functionOf_dom_eq hFjs hUjs_ne, fun z hz => ?_⟩
  have hzU : z ∈ FUNCT_1.apply Uj.Sorts s := FUNCT_2.functionOf_rng_sub hFjs z hz
  exact (PRALG_2.unionFamilySorts_iff hA).mpr ⟨j, hjI, Uj, hUj,
    (TARSKI.def4 _ _).mpr ⟨_, hzU, (FUNCT_1.def3 Uj.sorts_ms.1.2).mpr ⟨s, Uj.sorts_ms.2.symm ▸ hs, rfl⟩⟩⟩

/-- `PRALG_3:27` (`Th27`) — for a family `F` of homomorphisms `U1 → A.i`, `x ∈ U1.Sorts.s`,
and `f = (commute ((commute F).s)).x`, we have `f.i = F.i.s.x`. -/
theorem th27 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A F s i x f : TarskiSet.{u}}
    {U1 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hA : PRALG_2.isMSAlgebraFamily I S A)
    (hF : PBOOLE.isManySortedSet I F)
    (hFhom : ∀ j, j ∈ I → ∀ Uj : MSUALG_1.MSAlgebra S, PRALG_2.encodeMSAlgebra Uj = FUNCT_1.apply A j →
      PBOOLE.isManySortedFunctionOf S.carrier U1.Sorts Uj.Sorts (FUNCT_1.apply F j) ∧
      MSUALG_3.isHomomorphism U1 Uj (FUNCT_1.apply F j))
    (hs : s ∈ S.carrier) (hi : i ∈ I) (hx : x ∈ FUNCT_1.apply U1.Sorts s)
    (hf : f = FUNCT_1.apply (FUNCT_6.commute (FUNCT_1.apply (FUNCT_6.commute F) s)) x) :
    FUNCT_1.apply f i = FUNCT_1.apply (FUNCT_1.apply (FUNCT_1.apply F i) s) x := by
  have hUs_ne : FUNCT_1.apply U1.Sorts s ≠ (∅ : TarskiSet.{u}) :=
    fun h0 => (XBOOLE_0.empty_iff x).mp (h0 ▸ hx)
  have h26 := th26 hSne hIne hA hF hFhom hs
  have h56 := FUNCT_6.th56 hIne hUs_ne h26 hi hx rfl hf.symm
  rw [h56.1, (th25 hSne hIne hA hF hFhom hs hi).2]

/-- `PRALG_3:28` (`Th28`) — for a family `F` of homomorphisms `U1 → A.i` and `x ∈ U1.Sorts.s`,
`(commute ((commute F).s)).x ∈ product (Carrier(A, s))`. -/
theorem th28 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A F s x : TarskiSet.{u}}
    {U1 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hA : PRALG_2.isMSAlgebraFamily I S A)
    (hF : PBOOLE.isManySortedSet I F)
    (hFhom : ∀ j, j ∈ I → ∀ Uj : MSUALG_1.MSAlgebra S, PRALG_2.encodeMSAlgebra Uj = FUNCT_1.apply A j →
      PBOOLE.isManySortedFunctionOf S.carrier U1.Sorts Uj.Sorts (FUNCT_1.apply F j) ∧
      MSUALG_3.isHomomorphism U1 Uj (FUNCT_1.apply F j))
    (hs : s ∈ S.carrier) (hx : x ∈ FUNCT_1.apply U1.Sorts s) :
    FUNCT_1.apply (FUNCT_6.commute (FUNCT_1.apply (FUNCT_6.commute F) s)) x ∈
      CARD_3.product (PRALG_2.Carrier I s A) := by
  have hUs_ne : FUNCT_1.apply U1.Sorts s ≠ (∅ : TarskiSet.{u}) :=
    fun h0 => (XBOOLE_0.empty_iff x).mp (h0 ▸ hx)
  have h26 := th26 hSne hIne hA hF hFhom hs
  have h55 := FUNCT_6.th55 hIne hUs_ne h26
  rcases (FUNCT_2.def2 _ _ _).mp h55 with ⟨_, hcfun, rfl, hcdom, hcrng⟩
  have hfx_mem := hcrng _ (FUNCT_1.th3 hcfun.2 (hcdom.symm ▸ hx))
  rcases (FUNCT_2.def2 _ _ _).mp hfx_mem with ⟨f, hffun, hfeq, hfdom, _⟩
  have hC := PRALG_2.Carrier_isManySortedSet I s A
  rw [hfeq]
  refine (CARD_3.def5 hC.1 f).mpr ⟨f, hffun, rfl, hfdom.trans hC.2.symm, fun i hi => ?_⟩
  have hiI : i ∈ I := hC.2 ▸ hi
  rcases hA.2 i hiI with ⟨Ui, hUine, hUi⟩
  rw [PRALG_2.Carrier_apply hiI hUi, th27 hSne hIne hA hF hFhom hs hiI hx hfeq.symm]
  have hFis := ((hFhom i hiI Ui hUi).1).2 s hs
  exact FUNCT_2.th5 hFis ((PBOOLE.def13_redef Ui.sorts_ms).mp hUine s hs) hx

/-- `PRALG_3:29` (`Th29`) — universal property of `product A`: for any non-empty `U1` and family `F`
of homomorphisms `F.i : U1 → A.i`, there exists a homomorphism `H : U1 → product A` such that
`proj(A, i) ** H = F.i` for every `i ∈ I`. -/
theorem th29 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A F : TarskiSet.{u}}
    {U1 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hU1ne : MSUALG_1.isNonEmpty U1.toManySorted)
    (hA : PRALG_2.isMSAlgebraFamily I S A)
    (hF : PBOOLE.isManySortedSet I F)
    (hFhom : ∀ j, j ∈ I → ∀ Uj : MSUALG_1.MSAlgebra S, PRALG_2.encodeMSAlgebra Uj = FUNCT_1.apply A j →
      PBOOLE.isManySortedFunctionOf S.carrier U1.Sorts Uj.Sorts (FUNCT_1.apply F j) ∧
      MSUALG_3.isHomomorphism U1 Uj (FUNCT_1.apply F j)) :
    ∃ H, PBOOLE.isManySortedFunctionOf S.carrier U1.Sorts
        (PRALG_2.product I S A hSne hSnv hA).Sorts H ∧
      MSUALG_3.isHomomorphism U1 (PRALG_2.product I S A hSne hSnv hA) H ∧
      ∀ i, i ∈ I → PBOOLE.msComp (proj I S A i) H = FUNCT_1.apply F i := by
  let H := PBOOLE.msLambda S.carrier (fun s => FUNCT_6.commute (FUNCT_1.apply (FUNCT_6.commute F) s))
  have hH_msf : PBOOLE.isManySortedFunctionOf S.carrier U1.Sorts
      (PRALG_2.product I S A hSne hSnv hA).Sorts H := by
    refine ⟨PBOOLE.msLambda_isManySortedSet S.carrier _, fun s hs => ?_⟩
    rw [PBOOLE.msLambda_apply _ hs]
    dsimp only [PRALG_2.product]
    rw [PRALG_2.def10 hs]
    have hUs_ne : FUNCT_1.apply U1.Sorts s ≠ (∅ : TarskiSet.{u}) :=
      (PBOOLE.def13_redef U1.sorts_ms).mp hU1ne s hs
    have h55 := FUNCT_6.th55 hIne hUs_ne (th26 hSne hIne hA hF hFhom hs)
    rcases (FUNCT_2.def2 _ _ _).mp h55 with ⟨_, hcfun, rfl, hcdom, _⟩
    refine FUNCT_2.functionOf_of hcfun hcdom fun y hy => ?_
    rcases (FUNCT_1.def3 hcfun.2).mp hy with ⟨x, hxdom, rfl⟩
    exact th28 hSne hIne hA hF hFhom hs (hcdom ▸ hxdom)
  have hproj_comp : ∀ i, i ∈ I → PBOOLE.msComp (proj I S A i) H = FUNCT_1.apply F i := by
    intro i hi
    rcases hA.2 i hi with ⟨Ui, hUine, hUi⟩
    have hFi := (hFhom i hi Ui hUi).1
    have h19 := PBOOLE.def19 (proj I S A i) H
    have hdomL : RELAT_1.dom (PBOOLE.msComp (proj I S A i) H) = S.carrier := by
      rw [h19.1, hH_msf.1.2, (proj_isManySortedFunctionOf hSne hSnv hA hi hUi).1.2]
      exact TARSKI.extensionality fun x =>
        ⟨fun hx => ((XBOOLE_0.def4 _ _ _).mp hx).1, fun hx => (XBOOLE_0.def4 _ _ _).mpr ⟨hx, hx⟩⟩
    refine FUNCT_1.th2 (PBOOLE.msComp_isFunction _ _) hFi.1.1 (hdomL.trans hFi.1.2.symm) fun s hs => ?_
    have hsS : s ∈ S.carrier := hdomL ▸ hs
    rw [h19.2 s hs, def2 hsS, PBOOLE.msLambda_apply _ hsS]
    have hHs_fo := hH_msf.2 s hsS
    rw [PBOOLE.msLambda_apply _ hsS] at hHs_fo
    have hHs_fun := FUNCT_2.functionOf_isFunction hHs_fo
    have hP_fun := CARD_3.proj_isFunction (PRALG_2.Carrier I s A) i
    have hcomp_fun := FUNCT_1.comp_isFunction hHs_fun hP_fun
    have hFis_fo := hFi.2 s hsS
    have hFis_fun := FUNCT_2.functionOf_isFunction hFis_fo
    have hUs_ne : FUNCT_1.apply U1.Sorts s ≠ (∅ : TarskiSet.{u}) :=
      (PBOOLE.def13_redef U1.sorts_ms).mp hU1ne s hsS
    have hUis_ne : FUNCT_1.apply Ui.Sorts s ≠ (∅ : TarskiSet.{u}) :=
      (PBOOLE.def13_redef Ui.sorts_ms).mp hUine s hsS
    have hP_dom : RELAT_1.dom (CARD_3.proj (PRALG_2.Carrier I s A) i) =
        CARD_3.product (PRALG_2.Carrier I s A) := (CARD_3.def16 _ _).1
    have hHs_dom : RELAT_1.dom (FUNCT_6.commute (FUNCT_1.apply (FUNCT_6.commute F) s)) =
        FUNCT_1.apply U1.Sorts s := by
      have hprod_ne : FUNCT_1.apply (PRALG_2.product I S A hSne hSnv hA).Sorts s ≠ (∅ : TarskiSet.{u}) :=
        (PBOOLE.def13_redef (PRALG_2.product I S A hSne hSnv hA).sorts_ms).mp
          (product_isNonEmpty hSne hSnv hA) s hsS
      exact FUNCT_2.functionOf_dom_eq hHs_fo hprod_ne
    have hcomp_dom : RELAT_1.dom (RELAT_1.comp (FUNCT_6.commute (FUNCT_1.apply (FUNCT_6.commute F) s))
        (CARD_3.proj (PRALG_2.Carrier I s A) i)) = FUNCT_1.apply U1.Sorts s := by
      have hrng_sub : RELAT_1.rng (FUNCT_6.commute (FUNCT_1.apply (FUNCT_6.commute F) s)) ⊆
          RELAT_1.dom (CARD_3.proj (PRALG_2.Carrier I s A) i) := by
        rw [hP_dom]
        have hsub := FUNCT_2.functionOf_rng_sub hHs_fo
        dsimp only [PRALG_2.product] at hsub
        rwa [PRALG_2.def10 hsS] at hsub
      rw [RELAT_1.th27 hrng_sub, hHs_dom]
    have hFis_dom : RELAT_1.dom (FUNCT_1.apply (FUNCT_1.apply F i) s) = FUNCT_1.apply U1.Sorts s :=
      FUNCT_2.functionOf_dom_eq hFis_fo hUis_ne
    refine FUNCT_1.th2 hcomp_fun hFis_fun (hcomp_dom.trans hFis_dom.symm) fun x hx => ?_
    have hxU : x ∈ FUNCT_1.apply U1.Sorts s := hcomp_dom ▸ hx
    rw [FUNCT_1.th12 hHs_fun.2 hP_fun.2 hx]
    have h28 := th28 hSne hIne hA hF hFhom hsS hxU
    rw [(CARD_3.def16 _ _).2 _ (hP_dom.symm ▸ h28)]
    exact th27 hSne hIne hA hF hFhom hsS hi hxU rfl
  refine ⟨H, hH_msf, ?_, hproj_comp⟩
  -- Show H is_homomorphism U1, product A
  intro o ho hA1 x hx
  have hres_s : MSUALG_1.theResultSortOf S o ∈ S.carrier := MSUALG_1.theResultSortOf_mem hSne ho
  have hC := PRALG_2.Carrier_isManySortedSet I (MSUALG_1.theResultSortOf S o) A
  have hL_mem : FUNCT_1.apply (FUNCT_1.apply H (MSUALG_1.theResultSortOf S o)) (FUNCT_1.apply (MSUALG_1.Den o U1) x) ∈
      CARD_3.product (PRALG_2.Carrier I (MSUALG_1.theResultSortOf S o) A) := by
    have hden_mem : FUNCT_1.apply (MSUALG_1.Den o U1) x ∈ FUNCT_1.apply U1.Sorts (MSUALG_1.theResultSortOf S o) := by
      have hmem := FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf (A := U1) ho)
        (MSUALG_1.Result_nonEmpty hSne hU1ne ho) hx
      rwa [MSUALG_1.Result_eq hSne ho] at hmem
    have hHres := FUNCT_2.th5 (hH_msf.2 _ hres_s)
      ((PBOOLE.def13_redef (PRALG_2.product I S A hSne hSnv hA).sorts_ms).mp
        (product_isNonEmpty hSne hSnv hA) _ hres_s) hden_mem
    dsimp only [PRALG_2.product] at hHres
    rwa [PRALG_2.def10 hres_s] at hHres
  have hA2 : MSUALG_1.Args o (PRALG_2.product I S A hSne hSnv hA) ≠ (∅ : TarskiSet.{u}) :=
    MSUALG_1.Args_nonEmpty (product_isNonEmpty hSne hSnv hA) ho
  have hHx_mem : MSUALG_3.hashApp (S := S) o H x ∈ MSUALG_1.Args o (PRALG_2.product I S A hSne hSnv hA) := by
    rw [MSUALG_3.hashApp_eq_msApp hSne ho hH_msf hx hA1 hA2]
    exact MSUALG_3.msApp_mem_Args hSne ho hH_msf hx hA2
  have hR_mem : FUNCT_1.apply (MSUALG_1.Den o (PRALG_2.product I S A hSne hSnv hA))
      (MSUALG_3.hashApp (S := S) o H x) ∈
      CARD_3.product (PRALG_2.Carrier I (MSUALG_1.theResultSortOf S o) A) :=
    th19 hSne hSnv hA ho hHx_mem
  rcases (CARD_3.def5 hC.1 _).mp hL_mem with ⟨fL, hfL_fun, hfL_eq, hfL_dom, _⟩
  rcases (CARD_3.def5 hC.1 _).mp hR_mem with ⟨fR, hfR_fun, hfR_eq, hfR_dom, _⟩
  rw [hfL_eq, hfR_eq]
  refine FUNCT_1.th2 hfL_fun hfR_fun (hfL_dom.trans hfR_dom.symm) fun i hi => ?_
  have hiI : i ∈ I := hC.2 ▸ (hfL_dom ▸ hi)
  rcases hA.2 i hiI with ⟨Ui, hUine, hUi⟩
  have hproj_msf := proj_isManySortedFunctionOf hSne hSnv hA hiI hUi
  have hproj_hom := th24 hSne hIne hSnv hA hiI hUi
  have hP_dom : RELAT_1.dom (CARD_3.proj (PRALG_2.Carrier I (MSUALG_1.theResultSortOf S o) A) i) =
      CARD_3.product (PRALG_2.Carrier I (MSUALG_1.theResultSortOf S o) A) := (CARD_3.def16 _ _).1
  have hLHS : FUNCT_1.apply fL i =
      FUNCT_1.apply (FUNCT_1.apply (FUNCT_1.apply F i) (MSUALG_1.theResultSortOf S o))
        (FUNCT_1.apply (MSUALG_1.Den o U1) x) := by
    rw [← hfL_eq, PBOOLE.msLambda_apply _ hres_s]
    have hden_mem : FUNCT_1.apply (MSUALG_1.Den o U1) x ∈ FUNCT_1.apply U1.Sorts (MSUALG_1.theResultSortOf S o) := by
      have hmem := FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf (A := U1) ho)
        (MSUALG_1.Result_nonEmpty hSne hU1ne ho) hx
      rwa [MSUALG_1.Result_eq hSne ho] at hmem
    exact th27 hSne hIne hA hF hFhom hres_s hiI hden_mem rfl
  have hRHS : FUNCT_1.apply fR i =
      FUNCT_1.apply (MSUALG_1.Den o Ui) (MSUALG_3.hashApp (S := S) o (FUNCT_1.apply F i) x) := by
    rw [← hfR_eq]
    have hproj_app := hproj_hom o ho hA2 _ hHx_mem
    rw [def2 hres_s, (CARD_3.def16 _ _).2 _ (hP_dom.symm ▸ hR_mem)] at hproj_app
    rw [hproj_app]
    have hA3 : MSUALG_1.Args o Ui ≠ (∅ : TarskiSet.{u}) :=
      MSUALG_1.Args_nonEmpty hUine ho
    rw [← MSUALG_3.th8 hSne ho hH_msf hproj_msf hx hA1 hA2 hA3
          ((PBOOLE.def13_redef (PRALG_2.product I S A hSne hSnv hA).sorts_ms).mp (product_isNonEmpty hSne hSnv hA))
          ((PBOOLE.def13_redef Ui.sorts_ms).mp hUine), hproj_comp i hiI]
  rw [hLHS, hRHS]
  exact (hFhom i hiI Ui hUi).2 o ho hA1 x hx


/-! ## Section 5: The Class of a Family of Many Sorted Algebras (`Def3`–`Def5`, `Th30`) -/

/-- `PRALG_3:def 3` (`Def3`) — `MSAlgebra-Class of S, J`: a ManySortedSet `C` of `I` such that
for every `i ∈ I`, `C.i` is an `MSAlgebra-Family of J.i, S`. -/
def isMSAlgebraClass (I J : TarskiSet.{u}) (S : MSUALG_1.ManySortedSign.{u}) (C : TarskiSet.{u}) : Prop :=
  PBOOLE.isManySortedSet I C ∧
  ∀ i, i ∈ I → PRALG_2.isMSAlgebraFamily (FUNCT_1.apply J i) S (FUNCT_1.apply C i)

/-- Helper: restricting an `MSAlgebra-Family of I, S` to a subset `c ⊆ I` yields an `MSAlgebra-Family of c, S`. -/
theorem restrict_isMSAlgebraFamily {I c : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A : TarskiSet.{u}}
    (hA : PRALG_2.isMSAlgebraFamily I S A) (hc : c ⊆ I) :
    PRALG_2.isMSAlgebraFamily c S (RELAT_1.restrict A c) := by
  have hfun : FUNCT_1.isFunction (RELAT_1.restrict A c) := FUNCT_1.restrict_isFunction (X := c) hA.1.1
  have hdom : RELAT_1.dom (RELAT_1.restrict A c) = c := by
    rw [RELAT_1.th61, hA.1.2]
    exact TARSKI.extensionality fun x =>
      ⟨fun hx => ((XBOOLE_0.def4 _ _ _).mp hx).2, fun hx => (XBOOLE_0.def4 _ _ _).mpr ⟨hc x hx, hx⟩⟩
  refine ⟨⟨hfun, hdom⟩, fun i hi => ?_⟩
  rw [FUNCT_1.th49 hA.1.1.2 hi]
  exact hA.2 i (hc i hi)

/-- `PRALG_3:def 4` (`Def4`) — `A / EqR`: the `MSAlgebra-Class of S, id (Class EqR)`
sending each equivalence class `c ∈ Class EqR` to `A | c`. -/
noncomputable def quotFamily (I EqR A : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (EQREL_1.Classes I EqR) (fun c => RELAT_1.restrict A c)

theorem def4 {I EqR A c : TarskiSet.{u}} (hc : c ∈ EQREL_1.Classes I EqR) :
    FUNCT_1.apply (quotFamily I EqR A) c = RELAT_1.restrict A c :=
  PBOOLE.msLambda_apply _ hc

theorem quotFamily_isMSAlgebraClass {I EqR : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A : TarskiSet.{u}}
    (_hEq : EQREL_1.isEquivalenceRelation I EqR)
    (hA : PRALG_2.isMSAlgebraFamily I S A) :
    isMSAlgebraClass (EQREL_1.Classes I EqR) (RELAT_1.id (EQREL_1.Classes I EqR)) S (quotFamily I EqR A) := by
  refine ⟨PBOOLE.msLambda_isManySortedSet _ _, fun c hc => ?_⟩
  rw [def4 hc, FUNCT_1.th18 hc]
  have hc_sub : c ⊆ I := (ZFMISC_1.def1 I c).mp (EQREL_1.Classes_isSubsetFamily I EqR c hc)
  exact restrict_isMSAlgebraFamily hA hc_sub

open Classical in
/-- `PRALG_3:def 5` (`Def5`) — `product C`: for a non-empty ManySortedSet `J` of `I` and an
`MSAlgebra-Class C of S, J`, the `MSAlgebra-Family of I, S` sending `i ∈ I` to `product (C.i)`. -/
noncomputable def prodClass (I J : TarskiSet.{u}) (S : MSUALG_1.ManySortedSign.{u}) (C : TarskiSet.{u})
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hC : isMSAlgebraClass I J S C) : TarskiSet.{u} :=
  PBOOLE.msLambda I (fun i =>
    if hi : i ∈ I then
      PRALG_2.encodeMSAlgebra (PRALG_2.product (FUNCT_1.apply J i) S (FUNCT_1.apply C i) hSne hSnv (hC.2 i hi))
    else (∅ : TarskiSet.{u}))

theorem def5 {I J : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {C i : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hC : isMSAlgebraClass I J S C) (hi : i ∈ I) :
    FUNCT_1.apply (prodClass I J S C hSne hSnv hC) i =
      PRALG_2.encodeMSAlgebra (PRALG_2.product (FUNCT_1.apply J i) S (FUNCT_1.apply C i) hSne hSnv (hC.2 i hi)) := by
  unfold prodClass
  rw [PBOOLE.msLambda_apply _ hi, dite_eq_left hi]

theorem prodClass_isMSAlgebraFamily {I J : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {C : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hC : isMSAlgebraClass I J S C) :
    PRALG_2.isMSAlgebraFamily I S (prodClass I J S C hSne hSnv hC) := by
  refine ⟨PBOOLE.msLambda_isManySortedSet I _, fun i hi => ?_⟩
  exact ⟨PRALG_2.product (FUNCT_1.apply J i) S (FUNCT_1.apply C i) hSne hSnv (hC.2 i hi),
    product_isNonEmpty hSne hSnv (hC.2 i hi), (def5 hSne hSnv hC hi).symm⟩

open Classical in
/-- `PRALG_3:30` (`Th30`) — partition isomorphism theorem: for any `MSAlgebra-Family A of I, S`
and equivalence relation `EqR` on `I`, `product A` and `product (product (A / EqR))` are isomorphic. -/
theorem th30 {I EqR : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hEq : EQREL_1.isEquivalenceRelation I EqR)
    (hA : PRALG_2.isMSAlgebraFamily I S A) :
    let Q := EQREL_1.Classes I EqR
    let C := quotFamily I EqR A
    let hC := quotFamily_isMSAlgebraClass hEq hA
    let PC := prodClass Q (RELAT_1.id Q) S C hSne hSnv hC
    let hPC := prodClass_isMSAlgebraFamily hSne hSnv hC
    MSUALG_3.areIsomorphic
      (PRALG_2.product I S A hSne hSnv hA)
      (PRALG_2.product Q S PC hSne hSnv hPC) := by
  intro Q C hC PC hPC
  let P := PRALG_2.product I S A hSne hSnv hA
  let PP := PRALG_2.product Q S PC hSne hSnv hPC
  have hPne : MSUALG_1.isNonEmpty P.toManySorted := product_isNonEmpty hSne hSnv hA
  have hQne : Q ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨i0, hi0⟩ := XBOOLE_0.th7 hIne
    intro h0
    have hmem : EQREL_1.Class EqR i0 ∈ Q := (EQREL_1.def3 hEq).mpr ⟨i0, hi0, rfl⟩
    exact (XBOOLE_0.empty_iff _).mp (h0 ▸ hmem)
  -- For each class c ∈ Q, build Hc : P → product (A | c) via th29
  have hClassHom : ∀ c, (hc : c ∈ Q) →
      ∃ Hc, PBOOLE.isManySortedFunctionOf S.carrier P.Sorts
          (PRALG_2.product (FUNCT_1.apply (RELAT_1.id Q) c) S (FUNCT_1.apply C c) hSne hSnv (hC.2 c hc)).Sorts Hc ∧
        MSUALG_3.isHomomorphism P
          (PRALG_2.product (FUNCT_1.apply (RELAT_1.id Q) c) S (FUNCT_1.apply C c) hSne hSnv (hC.2 c hc)) Hc ∧
        ∀ i, i ∈ c → PBOOLE.msComp (proj (FUNCT_1.apply (RELAT_1.id Q) c) S (FUNCT_1.apply C c) i) Hc = proj I S A i := by
    intro c hc
    have hc_sub : c ⊆ I := (ZFMISC_1.def1 I c).mp (EQREL_1.Classes_isSubsetFamily I EqR c hc)
    have hc_ne : FUNCT_1.apply (RELAT_1.id Q) c ≠ (∅ : TarskiSet.{u}) := by
      rw [FUNCT_1.th18 hc]
      rcases (EQREL_1.def3 hEq).mp hc with ⟨x0, hx0, rfl⟩
      intro h0
      exact (XBOOLE_0.empty_iff x0).mp (h0 ▸ EQREL_1.th20 (EQREL_1.isEquivalenceRelation_isTolerance hEq) hx0)
    let Fc := PBOOLE.msLambda (FUNCT_1.apply (RELAT_1.id Q) c) (fun i => proj I S A i)
    have hFc_mss : PBOOLE.isManySortedSet (FUNCT_1.apply (RELAT_1.id Q) c) Fc :=
      PBOOLE.msLambda_isManySortedSet _ _
    have hFc_hom : ∀ j, j ∈ FUNCT_1.apply (RELAT_1.id Q) c →
        ∀ Uj : MSUALG_1.MSAlgebra S, PRALG_2.encodeMSAlgebra Uj = FUNCT_1.apply (FUNCT_1.apply C c) j →
        PBOOLE.isManySortedFunctionOf S.carrier P.Sorts Uj.Sorts (FUNCT_1.apply Fc j) ∧
        MSUALG_3.isHomomorphism P Uj (FUNCT_1.apply Fc j) := by
      intro j hj Uj hUj
      have hjc : j ∈ c := FUNCT_1.th18 hc ▸ hj
      have hjI : j ∈ I := hc_sub j hjc
      have hUj' : PRALG_2.encodeMSAlgebra Uj = FUNCT_1.apply A j := by
        rw [hUj, def4 hc, FUNCT_1.th49 hA.1.1.2 hjc]
      rw [PBOOLE.msLambda_apply _ hj]
      exact ⟨proj_isManySortedFunctionOf hSne hSnv hA hjI hUj', th24 hSne hIne hSnv hA hjI hUj'⟩
    rcases th29 hSne hc_ne hSnv hPne (hC.2 c hc) hFc_mss hFc_hom with ⟨Hc, hHc_msf, hHc_hom, hHc_proj⟩
    refine ⟨Hc, hHc_msf, hHc_hom, fun i hi => ?_⟩
    have hi' : i ∈ FUNCT_1.apply (RELAT_1.id Q) c := (FUNCT_1.th18 hc).symm ▸ hi
    rw [hHc_proj i hi', PBOOLE.msLambda_apply _ hi']
  -- Combine Hc into a family F : Q → Hom(P, PC.c)
  let F := PBOOLE.msLambda Q (fun c =>
    if hc : c ∈ Q then Classical.choose (hClassHom c hc) else (∅ : TarskiSet.{u}))
  have hF_mss : PBOOLE.isManySortedSet Q F := PBOOLE.msLambda_isManySortedSet Q _
  have hF_hom : ∀ c, c ∈ Q → ∀ Uc : MSUALG_1.MSAlgebra S, PRALG_2.encodeMSAlgebra Uc = FUNCT_1.apply PC c →
      PBOOLE.isManySortedFunctionOf S.carrier P.Sorts Uc.Sorts (FUNCT_1.apply F c) ∧
      MSUALG_3.isHomomorphism P Uc (FUNCT_1.apply F c) := by
    intro c hc Uc hUc
    have hEqU : Uc = PRALG_2.product (FUNCT_1.apply (RELAT_1.id Q) c) S (FUNCT_1.apply C c) hSne hSnv (hC.2 c hc) :=
      PRALG_2.encodeMSAlgebra_inj (hUc.trans (def5 hSne hSnv hC hc))
    rw [hEqU, PBOOLE.msLambda_apply _ hc, dite_eq_left hc]
    exact ⟨(Classical.choose_spec (hClassHom c hc)).1, (Classical.choose_spec (hClassHom c hc)).2.1⟩
  rcases th29 hSne hQne hSnv hPne hPC hF_mss hF_hom with ⟨H, hH_msf, hH_hom, hH_proj⟩
  -- Key evaluation identity: for s ∈ S.carrier, x ∈ P.Sorts.s, c ∈ Q, i ∈ c, ((H.s.x).c).i = x.i
  have hH_eval : ∀ s, s ∈ S.carrier → ∀ x, x ∈ FUNCT_1.apply P.Sorts s →
      ∀ c, c ∈ Q → ∀ i, i ∈ c →
        FUNCT_1.apply (FUNCT_1.apply (FUNCT_1.apply (FUNCT_1.apply H s) x) c) i = FUNCT_1.apply x i := by
    intro s hs x hx c hc i hi
    have hc_sub : c ⊆ I := (ZFMISC_1.def1 I c).mp (EQREL_1.Classes_isSubsetFamily I EqR c hc)
    have hiI : i ∈ I := hc_sub i hi
    have hPne_s : FUNCT_1.apply P.Sorts s ≠ (∅ : TarskiSet.{u}) :=
      (PBOOLE.def13_redef P.sorts_ms).mp hPne s hs
    have hPPne_s : FUNCT_1.apply PP.Sorts s ≠ (∅ : TarskiSet.{u}) :=
      (PBOOLE.def13_redef PP.sorts_ms).mp (product_isNonEmpty hSne hSnv hPC) s hs
    have hHx_mem : FUNCT_1.apply (FUNCT_1.apply H s) x ∈ FUNCT_1.apply PP.Sorts s :=
      FUNCT_2.th5 (hH_msf.2 s hs) hPPne_s hx
    have hHx_prod : FUNCT_1.apply (FUNCT_1.apply H s) x ∈ CARD_3.product (PRALG_2.Carrier Q s PC) := by
      dsimp only [PP, PRALG_2.product] at hHx_mem
      rwa [PRALG_2.def10 hs] at hHx_mem
    -- Step 1: (H.s.x).c = (F.c.s).x
    have hStep1 : FUNCT_1.apply (FUNCT_1.apply (FUNCT_1.apply H s) x) c =
        FUNCT_1.apply (FUNCT_1.apply (FUNCT_1.apply F c) s) x := by
      have hpc := hH_proj c hc
      have h19 := PBOOLE.def19 (proj Q S PC c) H
      have hs_dom : s ∈ RELAT_1.dom (PBOOLE.msComp (proj Q S PC c) H) := by
        rw [h19.1, hH_msf.1.2]; unfold proj; rw [(PBOOLE.msLambda_isManySortedSet S.carrier _).2]
        exact (XBOOLE_0.def4 _ _ _).mpr ⟨hs, hs⟩
      have hcomp_eq : RELAT_1.comp (FUNCT_1.apply H s) (CARD_3.proj (PRALG_2.Carrier Q s PC) c) =
          FUNCT_1.apply (FUNCT_1.apply F c) s := by
        have := congrArg (fun f => FUNCT_1.apply f s) hpc
        rwa [h19.2 s hs_dom, def2 hs] at this
      have hHs_fun := FUNCT_2.functionOf_isFunction (hH_msf.2 s hs)
      have hHs_dom : RELAT_1.dom (FUNCT_1.apply H s) = FUNCT_1.apply P.Sorts s :=
        FUNCT_2.functionOf_dom_eq (hH_msf.2 s hs) hPPne_s
      have hPr_dom : RELAT_1.dom (CARD_3.proj (PRALG_2.Carrier Q s PC) c) =
          CARD_3.product (PRALG_2.Carrier Q s PC) := (CARD_3.def16 _ _).1
      have hx_comp : x ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_1.apply H s) (CARD_3.proj (PRALG_2.Carrier Q s PC) c)) :=
        (FUNCT_1.th11 hHs_fun.2).mpr ⟨hHs_dom.symm ▸ hx, hPr_dom.symm ▸ hHx_prod⟩
      rw [← hcomp_eq, FUNCT_1.th12 hHs_fun.2 (CARD_3.proj_isFunction _ _).2 hx_comp,
          (CARD_3.def16 _ _).2 _ (hPr_dom.symm ▸ hHx_prod)]
    -- Step 2: ((F.c.s).x).i = x.i
    rw [hStep1, PBOOLE.msLambda_apply _ hc, dite_eq_left hc]
    let Hc := Classical.choose (hClassHom c hc)
    have hHc_spec := Classical.choose_spec (hClassHom c hc)
    let Uc := PRALG_2.product (FUNCT_1.apply (RELAT_1.id Q) c) S (FUNCT_1.apply C c) hSne hSnv (hC.2 c hc)
    have hUcne_s : FUNCT_1.apply Uc.Sorts s ≠ (∅ : TarskiSet.{u}) :=
      (PBOOLE.def13_redef Uc.sorts_ms).mp (product_isNonEmpty hSne hSnv (hC.2 c hc)) s hs
    have hHcx_mem : FUNCT_1.apply (FUNCT_1.apply Hc s) x ∈ FUNCT_1.apply Uc.Sorts s :=
      FUNCT_2.th5 (hHc_spec.1.2 s hs) hUcne_s hx
    have hHcx_prod : FUNCT_1.apply (FUNCT_1.apply Hc s) x ∈
        CARD_3.product (PRALG_2.Carrier (FUNCT_1.apply (RELAT_1.id Q) c) s (FUNCT_1.apply C c)) := by
      dsimp only [Uc, PRALG_2.product] at hHcx_mem
      rwa [PRALG_2.def10 hs] at hHcx_mem
    have hpi := hHc_spec.2.2 i hi
    have h19 := PBOOLE.def19 (proj (FUNCT_1.apply (RELAT_1.id Q) c) S (FUNCT_1.apply C c) i) Hc
    have hs_dom : s ∈ RELAT_1.dom (PBOOLE.msComp (proj (FUNCT_1.apply (RELAT_1.id Q) c) S (FUNCT_1.apply C c) i) Hc) := by
      rw [h19.1, hHc_spec.1.1.2]; unfold proj; rw [(PBOOLE.msLambda_isManySortedSet S.carrier _).2]
      exact (XBOOLE_0.def4 _ _ _).mpr ⟨hs, hs⟩
    have hcomp_eq : RELAT_1.comp (FUNCT_1.apply Hc s)
        (CARD_3.proj (PRALG_2.Carrier (FUNCT_1.apply (RELAT_1.id Q) c) s (FUNCT_1.apply C c)) i) =
        CARD_3.proj (PRALG_2.Carrier I s A) i := by
      have := congrArg (fun f => FUNCT_1.apply f s) hpi
      rwa [h19.2 s hs_dom, def2 hs, def2 hs] at this
    have hHcs_fun := FUNCT_2.functionOf_isFunction (hHc_spec.1.2 s hs)
    have hHcs_dom : RELAT_1.dom (FUNCT_1.apply Hc s) = FUNCT_1.apply P.Sorts s :=
      FUNCT_2.functionOf_dom_eq (hHc_spec.1.2 s hs) hUcne_s
    have hPrc_dom : RELAT_1.dom (CARD_3.proj (PRALG_2.Carrier (FUNCT_1.apply (RELAT_1.id Q) c) s (FUNCT_1.apply C c)) i) =
        CARD_3.product (PRALG_2.Carrier (FUNCT_1.apply (RELAT_1.id Q) c) s (FUNCT_1.apply C c)) := (CARD_3.def16 _ _).1
    have hx_comp : x ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_1.apply Hc s)
        (CARD_3.proj (PRALG_2.Carrier (FUNCT_1.apply (RELAT_1.id Q) c) s (FUNCT_1.apply C c)) i)) :=
      (FUNCT_1.th11 hHcs_fun.2).mpr ⟨hHcs_dom.symm ▸ hx, hPrc_dom.symm ▸ hHcx_prod⟩
    have hLHS : FUNCT_1.apply (FUNCT_1.apply (FUNCT_1.apply Hc s) x) i =
        FUNCT_1.apply (CARD_3.proj (PRALG_2.Carrier I s A) i) x := by
      rw [← hcomp_eq, FUNCT_1.th12 hHcs_fun.2 (CARD_3.proj_isFunction _ _).2 hx_comp,
          (CARD_3.def16 _ _).2 _ (hPrc_dom.symm ▸ hHcx_prod)]
    rw [hLHS]
    have hx_prod : x ∈ CARD_3.product (PRALG_2.Carrier I s A) := by
      dsimp only [P, PRALG_2.product] at hx
      rwa [PRALG_2.def10 hs] at hx
    exact (CARD_3.def16 _ _).2 x ((CARD_3.def16 _ _).1.symm ▸ hx_prod)
  -- Show H is "1-1"
  have hH_11 : MSUALG_3.isMSOneToOne H := by
    intro s hsdom
    have hs : s ∈ S.carrier := hH_msf.1.2 ▸ hsdom
    have hPPne_s : FUNCT_1.apply PP.Sorts s ≠ (∅ : TarskiSet.{u}) :=
      (PBOOLE.def13_redef PP.sorts_ms).mp (product_isNonEmpty hSne hSnv hPC) s hs
    have hHs_dom : RELAT_1.dom (FUNCT_1.apply H s) = FUNCT_1.apply P.Sorts s :=
      FUNCT_2.functionOf_dom_eq (hH_msf.2 s hs) hPPne_s
    intro x1 x2 hx1 hx2 heq
    have hx1P : x1 ∈ FUNCT_1.apply P.Sorts s := hHs_dom ▸ hx1
    have hx2P : x2 ∈ FUNCT_1.apply P.Sorts s := hHs_dom ▸ hx2
    have hC_A := PRALG_2.Carrier_isManySortedSet I s A
    have hx1_prod : x1 ∈ CARD_3.product (PRALG_2.Carrier I s A) := by
      dsimp only [P, PRALG_2.product] at hx1P; rwa [PRALG_2.def10 hs] at hx1P
    have hx2_prod : x2 ∈ CARD_3.product (PRALG_2.Carrier I s A) := by
      dsimp only [P, PRALG_2.product] at hx2P; rwa [PRALG_2.def10 hs] at hx2P
    rcases (CARD_3.def5 hC_A.1 x1).mp hx1_prod with ⟨_, hx1fun, rfl, hx1dom, _⟩
    rcases (CARD_3.def5 hC_A.1 x2).mp hx2_prod with ⟨_, hx2fun, rfl, hx2dom, _⟩
    refine FUNCT_1.th2 hx1fun hx2fun (hx1dom.trans hx2dom.symm) fun i hi => ?_
    have hiI : i ∈ I := hC_A.2 ▸ (hx1dom ▸ hi)
    let ci := EQREL_1.Class EqR i
    have hciQ : ci ∈ Q := (EQREL_1.def3 hEq).mpr ⟨i, hiI, rfl⟩
    have hici : i ∈ ci := EQREL_1.th20 (EQREL_1.isEquivalenceRelation_isTolerance hEq) hiI
    rw [← hH_eval s hs x1 hx1P ci hciQ i hici, heq, hH_eval s hs x2 hx2P ci hciQ i hici]
  -- Show H is "onto"
  have hH_onto : MSUALG_3.isMSOnto S.carrier PP.Sorts H := by
    intro s hs
    have hPPne_s : FUNCT_1.apply PP.Sorts s ≠ (∅ : TarskiSet.{u}) :=
      (PBOOLE.def13_redef PP.sorts_ms).mp (product_isNonEmpty hSne hSnv hPC) s hs
    have hHs_fo := hH_msf.2 s hs
    have hHs_fun := FUNCT_2.functionOf_isFunction hHs_fo
    have hHs_dom : RELAT_1.dom (FUNCT_1.apply H s) = FUNCT_1.apply P.Sorts s :=
      FUNCT_2.functionOf_dom_eq hHs_fo hPPne_s
    refine TARSKI.extensionality fun y => ⟨fun hy => FUNCT_2.functionOf_rng_sub hHs_fo y hy, fun hy => ?_⟩
    have hy_prod : y ∈ CARD_3.product (PRALG_2.Carrier Q s PC) := by
      dsimp only [PP, PRALG_2.product] at hy; rwa [PRALG_2.def10 hs] at hy
    have hC_PC := PRALG_2.Carrier_isManySortedSet Q s PC
    rcases (CARD_3.def5 hC_PC.1 y).mp hy_prod with ⟨_, hyfun, rfl, hydom, hyval⟩
    -- Build preimage x ∈ P.Sorts.s with x.i = (y.(Class EqR i)).i
    let x := PBOOLE.msLambda I (fun i => FUNCT_1.apply (FUNCT_1.apply y (EQREL_1.Class EqR i)) i)
    have hx_mss := PBOOLE.msLambda_isManySortedSet I (fun i => FUNCT_1.apply (FUNCT_1.apply y (EQREL_1.Class EqR i)) i)
    have hC_A := PRALG_2.Carrier_isManySortedSet I s A
    have hx_prod : x ∈ CARD_3.product (PRALG_2.Carrier I s A) := by
      refine (CARD_3.def5 hC_A.1 x).mpr ⟨x, hx_mss.1, rfl, hx_mss.2.trans hC_A.2.symm, fun i hi => ?_⟩
      have hiI : i ∈ I := hC_A.2 ▸ hi
      rw [PBOOLE.msLambda_apply _ hiI]
      let ci := EQREL_1.Class EqR i
      have hciQ : ci ∈ Q := (EQREL_1.def3 hEq).mpr ⟨i, hiI, rfl⟩
      have hici : i ∈ ci := EQREL_1.th20 (EQREL_1.isEquivalenceRelation_isTolerance hEq) hiI
      have hyci := hyval ci (hC_PC.2.symm ▸ hciQ)
      rw [PRALG_2.Carrier_apply hciQ (def5 hSne hSnv hC hciQ).symm] at hyci
      dsimp only [PRALG_2.product] at hyci
      rw [PRALG_2.def10 hs] at hyci
      have hC_ci := PRALG_2.Carrier_isManySortedSet (FUNCT_1.apply (RELAT_1.id Q) ci) s (FUNCT_1.apply C ci)
      rcases (CARD_3.def5 hC_ci.1 _).mp hyci with ⟨_, _, hyci_eq, _, hyci_val⟩
      have hi_id : i ∈ FUNCT_1.apply (RELAT_1.id Q) ci := (FUNCT_1.th18 hciQ).symm ▸ hici
      have hv := hyci_val i (hC_ci.2.symm ▸ hi_id)
      rw [← hyci_eq] at hv
      rcases hA.2 i hiI with ⟨Ui, _, hUi⟩
      have hUi_ci : PRALG_2.encodeMSAlgebra Ui = FUNCT_1.apply (FUNCT_1.apply C ci) i := by
        rw [def4 hciQ, FUNCT_1.th49 hA.1.1.2 hici, hUi]
      rw [PRALG_2.Carrier_apply hi_id hUi_ci] at hv
      rwa [PRALG_2.Carrier_apply hiI hUi]
    have hxP : x ∈ FUNCT_1.apply P.Sorts s := by
      dsimp only [P, PRALG_2.product]; rw [PRALG_2.def10 hs]; exact hx_prod
    -- Show H.s.x = y
    have hHx_eq : FUNCT_1.apply (FUNCT_1.apply H s) x = y := by
      have hHx_mem : FUNCT_1.apply (FUNCT_1.apply H s) x ∈ CARD_3.product (PRALG_2.Carrier Q s PC) := by
        have h1 := FUNCT_2.th5 hHs_fo hPPne_s hxP
        dsimp only [PP, PRALG_2.product] at h1; rwa [PRALG_2.def10 hs] at h1
      rcases (CARD_3.def5 hC_PC.1 _).mp hHx_mem with ⟨z, hzfun, hzeq, hzdom, hzval⟩
      rw [hzeq]
      refine FUNCT_1.th2 hzfun hyfun (hzdom.trans hydom.symm) fun c hc => ?_
      have hcQ : c ∈ Q := hC_PC.2 ▸ (hzdom ▸ hc)
      have hzc := hzval c (hzdom ▸ hc)
      have hyc := hyval c (hzdom ▸ hc)
      rw [PRALG_2.Carrier_apply hcQ (def5 hSne hSnv hC hcQ).symm] at hzc hyc
      dsimp only [PRALG_2.product] at hzc hyc
      rw [PRALG_2.def10 hs] at hzc hyc
      have hC_c := PRALG_2.Carrier_isManySortedSet (FUNCT_1.apply (RELAT_1.id Q) c) s (FUNCT_1.apply C c)
      rcases (CARD_3.def5 hC_c.1 _).mp hzc with ⟨zc, hzc_fun, hzc_eq, hzc_dom, _⟩
      rcases (CARD_3.def5 hC_c.1 _).mp hyc with ⟨yc, hyc_fun, hyc_eq, hyc_dom, _⟩
      rw [hzc_eq, hyc_eq]
      refine FUNCT_1.th2 hzc_fun hyc_fun (hzc_dom.trans hyc_dom.symm) fun i hi => ?_
      have hi_id : i ∈ FUNCT_1.apply (RELAT_1.id Q) c := hC_c.2 ▸ (hzc_dom ▸ hi)
      have hic : i ∈ c := FUNCT_1.th18 hcQ ▸ hi_id
      have hc_sub : c ⊆ I := (ZFMISC_1.def1 I c).mp (EQREL_1.Classes_isSubsetFamily I EqR c hcQ)
      have hiI : i ∈ I := hc_sub i hic
      rw [← hzc_eq, ← hzeq, hH_eval s hs x hxP c hcQ i hic, PBOOLE.msLambda_apply _ hiI, ← hyc_eq]
      have hci_eq : EQREL_1.Class EqR i = c :=
        th3 hEq ((EQREL_1.def3 hEq).mpr ⟨i, hiI, rfl⟩) hcQ
          (EQREL_1.th20 (EQREL_1.isEquivalenceRelation_isTolerance hEq) hiI) hic
      rw [hci_eq]
    exact (FUNCT_1.def3 hHs_fun.2).mpr ⟨x, hHs_dom.symm ▸ hxP, hHx_eq.symm⟩
  exact ⟨H, hH_msf, MSUALG_3.th13.mpr ⟨hH_hom, hH_onto, hH_11⟩⟩

end PRALG_3
