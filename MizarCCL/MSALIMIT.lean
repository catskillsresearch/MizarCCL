module

public import MizarCCL.PRALG_3
public import MizarCCL.PRALG_2
public import MizarCCL.PUA2MSS1
public import MizarCCL.ORDERS_3
public import MizarCCL.ORDERS_2
public import MizarCCL.MSUALG_3
public import MizarCCL.MSUALG_2
public import MizarCCL.MSUALG_1
public import MizarCCL.CARD_3
public import MizarCCL.PBOOLE
public import MizarCCL.FINSEQ_1
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_6
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_1
public import MizarCCL.RELAT_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.TARSKI
public import MizarCCL.AXIOMS

/-!
# MSALIMIT: Inverse Limits of Many Sorted Algebras

Translation of Mizar Mathematical Library article `MSALIMIT`
(by Jarosław Kotowicz, August 11, 1995).

Covers ordered families of many-sorted algebras and bindings (`isOrderedAlgFam` `Def1`,
`isBinding` `Def2`, `bind` `Def3`, `isNormalized` `Def4`, `Normalized` `Def5`, `th1`–`th4`),
inverse limits as subalgebras of product algebras (`InvLim` `Def6`, `th5`),
and sets and morphisms of many-sorted signatures (`isMSSMembered` `Def7`,
`TrivialMSSign` `Def8`, `lm1`, `lm2`, `th6`, `MSS_set` `Def9`, `MSS_morph` `Def10`).
-/

@[expose] public section

namespace MSALIMIT

universe u

/-! ## Section 1: Preliminaries & Ordered Families of Many Sorted Algebras (`Def1`–`Def5`, `Th1`–`Th4`) -/

/-- Cluster registration: for an `MSAlgebra-Family AF of I, S`, `((OPER AF).i).o` is a function. -/
theorem OPER_apply_isFunction {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {AF i o : TarskiSet.{u}}
    (hAF : PRALG_2.isMSAlgebraFamily I S AF) (hi : i ∈ I) (ho : o ∈ S.carrier') :
    FUNCT_1.isFunction (FUNCT_1.apply (FUNCT_1.apply (PRALG_2.OPER I AF) i) o) := by
  rcases hAF.2 i hi with ⟨Ui, _, hUi⟩
  rw [PRALG_2.OPER_apply hi hUi]
  exact FUNCT_2.functionOf_isFunction (MSUALG_1.Den_isFunctionOf (A := Ui) ho)

/-- Cluster registration: for an `MSAlgebra-Family AF of I, S`, `(SORTS AF).s` is functional
(every element is a function). -/
theorem SORTS_apply_isFunctional {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {AF s x : TarskiSet.{u}}
    (hs : s ∈ S.carrier)
    (hx : x ∈ FUNCT_1.apply (PRALG_2.SORTS I S AF) s) :
    FUNCT_1.isFunction x := by
  rw [PRALG_2.def10 hs] at hx
  exact PRALG_3.lm1 (PRALG_2.Carrier_isManySortedSet I s AF).1 hx

/-- `MSALIMIT:def 1` (`Def1`) — `OrderedAlgFam of P, S`: an `MSAlgebra-Family OAF of P.carrier, S`
admitting a binding `F` indexed by `P.InternalRel`. -/
def isOrderedAlgFam (P : ORDERS_2.RelStr.{u}) (S : MSUALG_1.ManySortedSign.{u}) (OAF : TarskiSet.{u}) : Prop :=
  PRALG_2.isMSAlgebraFamily P.carrier S OAF ∧
  ∃ F, PBOOLE.isManySortedSet P.InternalRel F ∧
    FUNCOP_1.isFunctionYielding F ∧
    ∀ i j k, i ∈ P.carrier → j ∈ P.carrier → k ∈ P.carrier →
      ORDERS_2.le P j i → ORDERS_2.le P k j →
      ∀ Ui Uj Uk : MSUALG_1.MSAlgebra S,
        PRALG_2.encodeMSAlgebra Ui = FUNCT_1.apply OAF i →
        PRALG_2.encodeMSAlgebra Uj = FUNCT_1.apply OAF j →
        PRALG_2.encodeMSAlgebra Uk = FUNCT_1.apply OAF k →
        PBOOLE.isManySortedFunctionOf S.carrier Ui.Sorts Uj.Sorts (FUNCT_1.apply F (TARSKI.pair j i)) ∧
        PBOOLE.isManySortedFunctionOf S.carrier Uj.Sorts Uk.Sorts (FUNCT_1.apply F (TARSKI.pair k j)) ∧
        FUNCT_1.apply F (TARSKI.pair k i) =
          PBOOLE.msComp (FUNCT_1.apply F (TARSKI.pair k j)) (FUNCT_1.apply F (TARSKI.pair j i)) ∧
        MSUALG_3.isHomomorphism Ui Uj (FUNCT_1.apply F (TARSKI.pair j i))

/-- `MSALIMIT:def 2` (`Def2`) — `Binding of OAF`: a ManySortedFunction `B` of `P.InternalRel`
giving compatible homomorphisms `B.(j, i) : OAF.i → OAF.j` for `j ≤ i`. -/
def isBinding (P : ORDERS_2.RelStr.{u}) (S : MSUALG_1.ManySortedSign.{u})
    (OAF B : TarskiSet.{u}) : Prop :=
  PBOOLE.isManySortedSet P.InternalRel B ∧
  FUNCOP_1.isFunctionYielding B ∧
  ∀ i j k, i ∈ P.carrier → j ∈ P.carrier → k ∈ P.carrier →
    ORDERS_2.le P j i → ORDERS_2.le P k j →
    ∀ Ui Uj Uk : MSUALG_1.MSAlgebra S,
      PRALG_2.encodeMSAlgebra Ui = FUNCT_1.apply OAF i →
      PRALG_2.encodeMSAlgebra Uj = FUNCT_1.apply OAF j →
      PRALG_2.encodeMSAlgebra Uk = FUNCT_1.apply OAF k →
      PBOOLE.isManySortedFunctionOf S.carrier Ui.Sorts Uj.Sorts (FUNCT_1.apply B (TARSKI.pair j i)) ∧
      PBOOLE.isManySortedFunctionOf S.carrier Uj.Sorts Uk.Sorts (FUNCT_1.apply B (TARSKI.pair k j)) ∧
      FUNCT_1.apply B (TARSKI.pair k i) =
        PBOOLE.msComp (FUNCT_1.apply B (TARSKI.pair k j)) (FUNCT_1.apply B (TARSKI.pair j i)) ∧
      MSUALG_3.isHomomorphism Ui Uj (FUNCT_1.apply B (TARSKI.pair j i))

theorem exists_Binding {P : ORDERS_2.RelStr.{u}} {S : MSUALG_1.ManySortedSign.{u}} {OAF : TarskiSet.{u}}
    (hOAF : isOrderedAlgFam P S OAF) : ∃ B, isBinding P S OAF B := hOAF.2

/-- `MSALIMIT:def 3` (`Def3`) — `bind(B, i, j) = B.(j, i)`. -/
noncomputable def bind (B i j : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply B (TARSKI.pair j i)

theorem bind_isManySortedFunctionOf {P : ORDERS_2.RelStr.{u}} {S : MSUALG_1.ManySortedSign.{u}}
    {OAF B i j : TarskiSet.{u}} {Ui Uj : MSUALG_1.MSAlgebra S}
    (hPos : ORDERS_2.isPoset P)
    (hB : isBinding P S OAF B)
    (hi : i ∈ P.carrier) (hj : j ∈ P.carrier) (hji : ORDERS_2.le P j i)
    (hUi : PRALG_2.encodeMSAlgebra Ui = FUNCT_1.apply OAF i)
    (hUj : PRALG_2.encodeMSAlgebra Uj = FUNCT_1.apply OAF j) :
    PBOOLE.isManySortedFunctionOf S.carrier Ui.Sorts Uj.Sorts (bind B i j) :=
  (hB.2.2 i j j hi hj hj hji (hPos.1 j hj) Ui Uj Uj hUi hUj hUj).1

/-- `MSALIMIT:1` (`Th1`) — functoriality of `bind`: if `i ≥ j` and `j ≥ k`, then
`bind(B, j, k) ** bind(B, i, j) = bind(B, i, k)`. -/
theorem th1 {P : ORDERS_2.RelStr.{u}} {S : MSUALG_1.ManySortedSign.{u}}
    {OAF B i j k : TarskiSet.{u}}
    (hOAF : isOrderedAlgFam P S OAF) (hB : isBinding P S OAF B)
    (hi : i ∈ P.carrier) (hj : j ∈ P.carrier) (hk : k ∈ P.carrier)
    (hji : ORDERS_2.le P j i) (hkj : ORDERS_2.le P k j) :
    PBOOLE.msComp (bind B j k) (bind B i j) = bind B i k := by
  rcases hOAF.1.2 i hi with ⟨Ui, _, hUi⟩
  rcases hOAF.1.2 j hj with ⟨Uj, _, hUj⟩
  rcases hOAF.1.2 k hk with ⟨Uk, _, hUk⟩
  exact (hB.2.2 i j k hi hj hk hji hkj Ui Uj Uk hUi hUj hUk).2.2.1.symm

/-- `MSALIMIT:def 4` (`Def4`) — a binding `B` is `normalized` if `B.(i, i) = id (OAF.i).Sorts` for all `i`. -/
def isNormalized (P : ORDERS_2.RelStr.{u}) (S : MSUALG_1.ManySortedSign.{u})
    (OAF B : TarskiSet.{u}) : Prop :=
  ∀ i, i ∈ P.carrier → ∀ Ui : MSUALG_1.MSAlgebra S,
    PRALG_2.encodeMSAlgebra Ui = FUNCT_1.apply OAF i →
    FUNCT_1.apply B (TARSKI.pair i i) = MSUALG_3.msId S.carrier Ui.Sorts

/-- `MSALIMIT:2` (`Th2`) — for `i ≥ j`, `bind(B, i, j)` is a homomorphism `OAF.i → OAF.j`. -/
theorem th2 {P : ORDERS_2.RelStr.{u}} {S : MSUALG_1.ManySortedSign.{u}}
    {OAF B i j : TarskiSet.{u}} {Ui Uj : MSUALG_1.MSAlgebra S}
    (hPos : ORDERS_2.isPoset P) (hB : isBinding P S OAF B)
    (hi : i ∈ P.carrier) (hj : j ∈ P.carrier) (hji : ORDERS_2.le P j i)
    (hUi : PRALG_2.encodeMSAlgebra Ui = FUNCT_1.apply OAF i)
    (hUj : PRALG_2.encodeMSAlgebra Uj = FUNCT_1.apply OAF j) :
    MSUALG_3.isHomomorphism Ui Uj (bind B i j) :=
  (hB.2.2 i j j hi hj hj hji (hPos.1 j hj) Ui Uj Uj hUi hUj hUj).2.2.2

open Classical in
/-- `MSALIMIT:def 5` (`Def5`) — `Normalized B`: the normalized binding agreeing with `B` off the diagonal
and equal to `id (OAF.i).Sorts` on the diagonal `(i, i)`. -/
noncomputable def Normalized (P : ORDERS_2.RelStr.{u}) (S : MSUALG_1.ManySortedSign.{u})
    (OAF B : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda P.InternalRel (fun p =>
    if h : ∃ i, i ∈ P.carrier ∧ p = TARSKI.pair i i ∧ ∃ Ui : MSUALG_1.MSAlgebra S, PRALG_2.encodeMSAlgebra Ui = FUNCT_1.apply OAF i then
      let Ui := Classical.choose (Classical.choose_spec h).2.2
      MSUALG_3.msId S.carrier Ui.Sorts
    else
      FUNCT_1.apply B p)

theorem def5_diag {P : ORDERS_2.RelStr.{u}} {S : MSUALG_1.ManySortedSign.{u}}
    {OAF B i : TarskiSet.{u}} {Ui : MSUALG_1.MSAlgebra S}
    (hPos : ORDERS_2.isPoset P) (hi : i ∈ P.carrier)
    (hUi : PRALG_2.encodeMSAlgebra Ui = FUNCT_1.apply OAF i) :
    FUNCT_1.apply (Normalized P S OAF B) (TARSKI.pair i i) = MSUALG_3.msId S.carrier Ui.Sorts := by
  have hpi : TARSKI.pair i i ∈ P.InternalRel := hPos.1 i hi
  have hex : ∃ i', i' ∈ P.carrier ∧ TARSKI.pair i i = TARSKI.pair i' i' ∧
      ∃ U' : MSUALG_1.MSAlgebra S, PRALG_2.encodeMSAlgebra U' = FUNCT_1.apply OAF i' :=
    ⟨i, hi, rfl, Ui, hUi⟩
  unfold Normalized
  rw [PBOOLE.msLambda_apply _ hpi, dite_eq_left hex]
  have hi_eq : i = Classical.choose hex := (TARSKI.pair_inj.mp (Classical.choose_spec hex).2.1).1
  have hU_eq : Classical.choose (Classical.choose_spec hex).2.2 = Ui := by
    have h1 := Classical.choose_spec (Classical.choose_spec hex).2.2
    exact PRALG_2.encodeMSAlgebra_inj ((h1.trans (congrArg (FUNCT_1.apply OAF) hi_eq.symm)).trans hUi.symm)
  rw [hU_eq]

/-- `MSALIMIT:3` (`Th3`) — for `i ≥ j` and `i ≠ j`, `B.(j, i) = (Normalized B).(j, i)`. -/
theorem th3 {P : ORDERS_2.RelStr.{u}} {S : MSUALG_1.ManySortedSign.{u}}
    {OAF B i j : TarskiSet.{u}}
    (hji : ORDERS_2.le P j i) (hne : i ≠ j) :
    FUNCT_1.apply B (TARSKI.pair j i) = FUNCT_1.apply (Normalized P S OAF B) (TARSKI.pair j i) := by
  have hnot : ¬ ∃ i', i' ∈ P.carrier ∧ TARSKI.pair j i = TARSKI.pair i' i' ∧
      ∃ U' : MSUALG_1.MSAlgebra S, PRALG_2.encodeMSAlgebra U' = FUNCT_1.apply OAF i' := by
    rintro ⟨i', _, heq, _⟩
    have ⟨h1, h2⟩ := TARSKI.pair_inj.mp heq
    exact hne (h2.trans h1.symm)
  unfold Normalized
  rw [PBOOLE.msLambda_apply _ hji, dite_eq_right hnot]

/-- Cluster registration: `Normalized B` is a `Binding of OAF` and is `normalized`. -/
theorem Normalized_isBinding_isNormalized {P : ORDERS_2.RelStr.{u}} {S : MSUALG_1.ManySortedSign.{u}}
    {OAF B : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hPos : ORDERS_2.isPoset P)
    (hOAF : isOrderedAlgFam P S OAF) (hB : isBinding P S OAF B) :
    isBinding P S OAF (Normalized P S OAF B) ∧ isNormalized P S OAF (Normalized P S OAF B) := by
  have hnorm : isNormalized P S OAF (Normalized P S OAF B) := fun i hi Ui hUi =>
    def5_diag hPos hi hUi
  have hms : PBOOLE.isManySortedSet P.InternalRel (Normalized P S OAF B) :=
    PBOOLE.msLambda_isManySortedSet P.InternalRel _
  have hfy : FUNCOP_1.isFunctionYielding (Normalized P S OAF B) := by
    intro p hp
    have hpR : p ∈ P.InternalRel := hms.2 ▸ hp
    rcases (ZFMISC_1.def2 P.carrier P.carrier p).mp (P.internalRel_rel p hpR) with ⟨j, i, hj, hi, rfl⟩
    have := Classical.propDecidable (i = j)
    by_cases hij : i = j
    · subst hij
      rcases hOAF.1.2 i hi with ⟨Ui, _, hUi⟩
      rw [def5_diag hPos hi hUi]
      exact (PBOOLE.msLambda_isManySortedSet S.carrier _).1
    · rw [← th3 hpR hij]
      exact hB.2.1 (TARSKI.pair j i) (hB.1.2.symm ▸ hpR)
  refine ⟨⟨hms, hfy, fun i j k hi hj hk hji hkj Ui Uj Uk hUi hUj hUk => ?_⟩, hnorm⟩
  have hki : ORDERS_2.le P k i := hPos.2.1 k j i hk hj hi hkj hji
  have := Classical.propDecidable (i = j)
  have := Classical.propDecidable (j = k)
  by_cases hij : i = j
  · subst hij
    have hEqU : Ui = Uj := PRALG_2.encodeMSAlgebra_inj (hUi.trans hUj.symm)
    subst hEqU
    rw [def5_diag hPos hi hUi]
    by_cases hjk : i = k
    · subst hjk
      have hEqU2 : Ui = Uk := PRALG_2.encodeMSAlgebra_inj (hUi.trans hUk.symm)
      subst hEqU2
      rw [def5_diag hPos hi hUi]
      refine ⟨MSUALG_3.msId_isMSFunOf S.carrier Ui.sorts_ms,
        MSUALG_3.msId_isMSFunOf S.carrier Ui.sorts_ms, ?_, MSUALG_3.th9 Ui hSne⟩
      exact (MSUALG_3.th4 (MSUALG_3.msId_isMSFunOf S.carrier Ui.sorts_ms)).symm
    · rw [← th3 hkj hjk]
      have hBspec := hB.2.2 i i k hi hi hk (hPos.1 i hi) hkj Ui Ui Uk hUi hUi hUk
      refine ⟨MSUALG_3.msId_isMSFunOf S.carrier Ui.sorts_ms, hBspec.2.1, ?_, MSUALG_3.th9 Ui hSne⟩
      exact (MSUALG_3.comp_msId_left hBspec.2.1).symm
  · rw [← th3 hji hij]
    have hBspec := hB.2.2 i j k hi hj hk hji hkj Ui Uj Uk hUi hUj hUk
    by_cases hjk : j = k
    · subst hjk
      have hEqU : Uj = Uk := PRALG_2.encodeMSAlgebra_inj (hUj.trans hUk.symm)
      subst hEqU
      rw [def5_diag hPos hj hUj, ← th3 hji hij]
      refine ⟨hBspec.1, MSUALG_3.msId_isMSFunOf S.carrier Uj.sorts_ms, ?_, hBspec.2.2.2⟩
      exact (MSUALG_3.th4 hBspec.1).symm
    · have hik : i ≠ k := fun heq => by
        subst heq
        exact hij (hPos.2.2 i j hi hj hkj hji)
      rw [← th3 hkj hjk, ← th3 hki hik]
      exact hBspec

/-- Cluster registration: every `OrderedAlgFam` admits a `normalized Binding`. -/
theorem exists_normalized_Binding {P : ORDERS_2.RelStr.{u}} {S : MSUALG_1.ManySortedSign.{u}}
    {OAF : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hPos : ORDERS_2.isPoset P)
    (hOAF : isOrderedAlgFam P S OAF) :
    ∃ B, isBinding P S OAF B ∧ isNormalized P S OAF B := by
  rcases hOAF.2 with ⟨B, hB⟩
  exact ⟨Normalized P S OAF B, Normalized_isBinding_isNormalized hSne hPos hOAF hB⟩

/-- `MSALIMIT:4` (`Th4`) — for a normalized binding `NB` and `i ≥ j`,
`(Normalized NB).(j, i) = NB.(j, i)`. -/
theorem th4 {P : ORDERS_2.RelStr.{u}} {S : MSUALG_1.ManySortedSign.{u}}
    {OAF NB i j : TarskiSet.{u}}
    (hPos : ORDERS_2.isPoset P) (hOAF : isOrderedAlgFam P S OAF)
    (hnorm : isNormalized P S OAF NB)
    (hi : i ∈ P.carrier) (hji : ORDERS_2.le P j i) :
    FUNCT_1.apply (Normalized P S OAF NB) (TARSKI.pair j i) = FUNCT_1.apply NB (TARSKI.pair j i) := by
  have := Classical.propDecidable (i = j)
  by_cases hij : i = j
  · subst hij
    rcases hOAF.1.2 i hi with ⟨Ui, _, hUi⟩
    rw [def5_diag hPos hi hUi, hnorm i hi Ui hUi]
  · exact (th3 hji hij).symm


/-! ## Section 2: Inverse Limits of Many Sorted Algebras (`Def6`, `Th5`) -/

/-- Carrier of the inverse limit `InvLim B` at sort `s`: all `f ∈ (SORTS OAF).s` such that
`(bind(B, i, j).s).(f.i) = f.j` whenever `j ≤ i` in `P`. -/
noncomputable def invLimSortAt (P : ORDERS_2.RelStr.{u}) (S : MSUALG_1.ManySortedSign.{u})
    (OAF B s : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (FUNCT_1.apply (PRALG_2.SORTS P.carrier S OAF) s) (fun f =>
    ∀ i j, i ∈ P.carrier → j ∈ P.carrier → ORDERS_2.le P j i →
      FUNCT_1.apply (FUNCT_1.apply (bind B i j) s) (FUNCT_1.apply f i) = FUNCT_1.apply f j)

/-- Many-sorted carrier `invLimSorts B` of the inverse limit `InvLim B`. -/
noncomputable def invLimSorts (P : ORDERS_2.RelStr.{u}) (S : MSUALG_1.ManySortedSign.{u})
    (OAF B : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda S.carrier (fun s => invLimSortAt P S OAF B s)

theorem invLimSorts_isMSSubset {P : ORDERS_2.RelStr.{u}} {S : MSUALG_1.ManySortedSign.{u}}
    {OAF B : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hOAF : PRALG_2.isMSAlgebraFamily P.carrier S OAF) :
    MSUALG_2.isMSSubset (PRALG_2.product P.carrier S OAF hSne hSnv hOAF) (invLimSorts P S OAF B) := by
  refine ⟨PBOOLE.msLambda_isManySortedSet S.carrier _, fun s hs f hf => ?_⟩
  unfold invLimSorts at hf; rw [PBOOLE.msLambda_apply _ hs] at hf
  exact ((AXIOMS.sep_iff _ _ _).mp hf).1

theorem invLimSorts_isOpersClosed {P : ORDERS_2.RelStr.{u}} {S : MSUALG_1.ManySortedSign.{u}}
    {OAF B : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hPne : P.carrier ≠ (∅ : TarskiSet.{u}))
    (hSnv : STRUCT_0.isNonVoid S.toTwoSorted) (hPos : ORDERS_2.isPoset P)
    (hOAF : isOrderedAlgFam P S OAF) (hB : isBinding P S OAF B) :
    MSUALG_2.isOpersClosed (PRALG_2.product P.carrier S OAF hSne hSnv hOAF.1) (invLimSorts P S OAF B) := by
  let ProdA := PRALG_2.product P.carrier S OAF hSne hSnv hOAF.1
  intro o ho y hy
  have hres_s : MSUALG_1.theResultSortOf S o ∈ S.carrier := MSUALG_1.theResultSortOf_mem hSne ho
  have hsub := invLimSorts_isMSSubset (B := B) hSne hSnv hOAF.1
  have hDen_fun := FUNCT_2.functionOf_isFunction (MSUALG_1.Den_isFunctionOf (A := ProdA) ho)
  have hrest_fun := FUNCT_1.restrict_isFunction
    (X := FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (invLimSorts P S OAF B))) o) hDen_fun
  rcases (FUNCT_1.def3 hrest_fun.2).mp hy with ⟨x, hxdom, rfl⟩
  have hx_inter : x ∈ RELAT_1.dom (MSUALG_1.Den o ProdA) ∩
      FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (invLimSorts P S OAF B))) o :=
    RELAT_1.th61 ▸ hxdom
  have hx_in_sub : x ∈ FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (invLimSorts P S OAF B))) o :=
    ((XBOOLE_0.def4 _ _ _).mp hx_inter).2
  have hx_args : x ∈ MSUALG_1.Args o ProdA :=
    MSUALG_2.th2 hsub.1 ProdA.sorts_ms hsub.2 ho x hx_in_sub
  have ho_rs : o ∈ RELAT_1.dom (RELAT_1.comp S.ResultSort (invLimSorts P S OAF B)) :=
    (FUNCT_1.th11 (FUNCT_2.functionOf_isFunction S.resultSort_fn).2).mpr
      ⟨FUNCT_2.functionOf_dom_eq S.resultSort_fn hSne ▸ ho, hsub.1.2.symm ▸ hres_s⟩
  rw [FUNCT_1.th49 hDen_fun.2 hx_in_sub,
      FUNCT_1.th12 (FUNCT_2.functionOf_isFunction S.resultSort_fn).2 hsub.1.1.2 ho_rs]
  change FUNCT_1.apply (MSUALG_1.Den o ProdA) x ∈ FUNCT_1.apply (invLimSorts P S OAF B) (MSUALG_1.theResultSortOf S o)
  unfold invLimSorts; rw [PBOOLE.msLambda_apply _ hres_s]
  have hval_prod : FUNCT_1.apply (MSUALG_1.Den o ProdA) x ∈ FUNCT_1.apply (PRALG_2.SORTS P.carrier S OAF) (MSUALG_1.theResultSortOf S o) := by
    rw [PRALG_2.def10 hres_s]
    exact PRALG_3.th19 hSne hSnv hOAF.1 ho hx_args
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hval_prod, fun i j hi hj hji => ?_⟩
  rcases hOAF.1.2 i hi with ⟨Ui, hUine, hUi⟩
  rcases hOAF.1.2 j hj with ⟨Uj, hUjne, hUj⟩
  have hBij_msf := bind_isManySortedFunctionOf hPos hB hi hj hji hUi hUj
  have hBij_hom := th2 hPos hB hi hj hji hUi hUj
  have hA_i : MSUALG_1.Args o Ui ≠ (∅ : TarskiSet.{u}) := MSUALG_1.Args_nonEmpty hUine ho
  have hA_j : MSUALG_1.Args o Uj ≠ (∅ : TarskiSet.{u}) := MSUALG_1.Args_nonEmpty hUjne ho
  have := Classical.propDecidable (MSUALG_1.theArityOf S o = (∅ : TarskiSet.{u}))
  by_cases har : MSUALG_1.theArityOf S o = (∅ : TarskiSet.{u})
  · have hx0 : x = (∅ : TarskiSet.{u}) :=
      (TARSKI.singleton_iff (∅ : TarskiSet.{u}) x).mp ((PRALG_2.th4 ho har) ▸ hx_args)
    rw [hx0]
    have h9i := PRALG_3.th9 hSne hPne hSnv hOAF.1 ho har hi hUi
    have h9j := PRALG_3.th9 hSne hPne hSnv hOAF.1 ho har hj hUj
    unfold PRALG_3.const at h9i h9j
    rw [h9i, h9j]
    have h0i : (∅ : TarskiSet.{u}) ∈ MSUALG_1.Args o Ui :=
      (PRALG_2.th4 ho har).symm ▸ (TARSKI.singleton_iff (∅ : TarskiSet.{u}) ∅).mpr rfl
    have hhom := hBij_hom o ho hA_i (∅ : TarskiSet.{u}) h0i
    rw [MSUALG_3.hashApp_eq_msApp hSne ho hBij_msf h0i hA_i hA_j, PRALG_3.th11 ho rfl har hBij_msf] at hhom
    exact hhom
  · rw [PRALG_3.th22 hSne hPne hSnv hOAF.1 ho har hx_args hi hUi rfl,
        PRALG_3.th22 hSne hPne hSnv hOAF.1 ho har hx_args hj hUj rfl]
    have hcx_i : FUNCT_1.apply (FUNCT_6.commute x) i ∈ MSUALG_1.Args o Ui :=
      PRALG_3.th20 hSne hPne hSnv hOAF.1 ho har hi hUi hx_args
    have hcx_j : FUNCT_1.apply (FUNCT_6.commute x) j ∈ MSUALG_1.Args o Uj :=
      PRALG_3.th20 hSne hPne hSnv hOAF.1 ho har hj hUj hx_args
    rw [hBij_hom o ho hA_i _ hcx_i, MSUALG_3.hashApp_eq_msApp hSne ho hBij_msf hcx_i hA_i hA_j]
    congr 1
    -- Show msApp o (bind B i j) ((commute x).i) = (commute x).j
    have ha_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
      (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
    have h3j := PRALG_2.th3 (U0 := Uj) hSne ho
    rw [h3j.1] at hcx_j
    have hcu_j := FUNCT_1.comp_isFunction ha_fs.1.1 Uj.sorts_ms.1
    rcases (CARD_3.def5 hcu_j _).mp hcx_j with ⟨g, hgfun, hgeq, hgdom, _⟩
    have hL_fun := MSUALG_3.msApp_isFunction (S := S) o (bind B i j) (FUNCT_1.apply (FUNCT_6.commute x) i)
    have hL_dom : RELAT_1.dom (MSUALG_3.msApp (S := S) o (bind B i j) (FUNCT_1.apply (FUNCT_6.commute x) i)) =
        RELAT_1.dom (MSUALG_1.theArityOf S o) := (PBOOLE.msLambda_isManySortedSet _ _).2
    rw [hgeq]
    refine FUNCT_1.th2 hL_fun hgfun (hL_dom.trans (hgdom.trans h3j.2.1).symm) fun n hn => ?_
    have hnar : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hL_dom ▸ hn
    have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
      ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨n, hnar, rfl⟩)
    rw [MSUALG_3.def6 hnar, ← hgeq,
        PRALG_3.th21 hSne hPne hSnv hOAF.1 ho hi hx_args hnar rfl,
        PRALG_3.th21 hSne hPne hSnv hOAF.1 ho hj hx_args hnar rfl]
    -- x.n ∈ invLimSortAt ... ((theArityOf S o).n) because x ∈ product (invLimSorts * arity o)
    have hcomp_sub : FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (invLimSorts P S OAF B))) o =
        CARD_3.product (RELAT_1.comp (MSUALG_1.theArityOf S o) (invLimSorts P S OAF B)) := by
      have ho_dom : o ∈ RELAT_1.dom (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (invLimSorts P S OAF B))) := by
        refine (FUNCT_1.th11 (FUNCT_2.functionOf_isFunction S.arity_fn).2).mpr
          ⟨FUNCT_2.functionOf_dom_eq S.arity_fn (fun h => (XBOOLE_0.empty_iff _).mp (h ▸ MSUALG_1.theArityOf_mem ho)) ▸ ho, ?_⟩
        rw [(FINSEQ_2.manySortedProd_isManySortedSet S.carrier (invLimSorts P S OAF B)).2]
        exact MSUALG_1.theArityOf_mem ho
      rw [FUNCT_1.th12 (FUNCT_2.functionOf_isFunction S.arity_fn).2
            (FINSEQ_2.manySortedProd_isManySortedSet S.carrier (invLimSorts P S OAF B)).1.2 ho_dom]
      exact FINSEQ_2.def5 (MSUALG_1.theArityOf_mem ho)
    rw [hcomp_sub] at hx_in_sub
    have hcfun_sub := FUNCT_1.comp_isFunction ha_fs.1.1 hsub.1.1
    rcases (CARD_3.def5 hcfun_sub x).mp hx_in_sub with ⟨_, _, rfl, _, hxval_sub⟩
    have hn_comp : n ∈ RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) (invLimSorts P S OAF B)) :=
      (FUNCT_1.th11 ha_fs.1.1.2).mpr ⟨hnar, hsub.1.2.symm ▸ hsn⟩
    have hxn_mem := hxval_sub n hn_comp
    rw [FUNCT_1.th12 ha_fs.1.1.2 hsub.1.1.2 hn_comp] at hxn_mem
    unfold invLimSorts at hxn_mem; rw [PBOOLE.msLambda_apply _ hsn] at hxn_mem
    exact ((AXIOMS.sep_iff _ _ _).mp hxn_mem).2 i j hi hj hji

/-- `MSALIMIT:def 6` (`Def6`) — `InvLim B`: the inverse limit as a strict `MSSubAlgebra` of `product OAF`. -/
noncomputable def InvLim (P : ORDERS_2.RelStr.{u}) (S : MSUALG_1.ManySortedSign.{u})
    (OAF B : TarskiSet.{u})
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hPne : P.carrier ≠ (∅ : TarskiSet.{u}))
    (hSnv : STRUCT_0.isNonVoid S.toTwoSorted) (hPos : ORDERS_2.isPoset P)
    (hOAF : isOrderedAlgFam P S OAF) (hB : isBinding P S OAF B) : MSUALG_1.MSAlgebra S where
  Sorts := invLimSorts P S OAF B
  sorts_ms := PBOOLE.msLambda_isManySortedSet S.carrier _
  Charact := MSUALG_2.Opers (PRALG_2.product P.carrier S OAF hSne hSnv hOAF.1) (invLimSorts P S OAF B)
  charact_msf := MSUALG_2.Opers_isManySortedFunctionOf
    (invLimSorts_isMSSubset hSne hSnv hOAF.1)
    (invLimSorts_isOpersClosed hSne hPne hSnv hPos hOAF hB)

theorem InvLim_isMSSubAlgebra {P : ORDERS_2.RelStr.{u}} {S : MSUALG_1.ManySortedSign.{u}}
    {OAF B : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hPne : P.carrier ≠ (∅ : TarskiSet.{u}))
    (hSnv : STRUCT_0.isNonVoid S.toTwoSorted) (hPos : ORDERS_2.isPoset P)
    (hOAF : isOrderedAlgFam P S OAF) (hB : isBinding P S OAF B) :
    MSUALG_2.isMSSubAlgebra (PRALG_2.product P.carrier S OAF hSne hSnv hOAF.1)
      (InvLim P S OAF B hSne hPne hSnv hPos hOAF hB) :=
  ⟨invLimSorts_isMSSubset hSne hSnv hOAF.1,
   invLimSorts_isOpersClosed hSne hPne hSnv hPos hOAF hB, rfl⟩

theorem def6 {P : ORDERS_2.RelStr.{u}} {S : MSUALG_1.ManySortedSign.{u}}
    {OAF B s f : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hPne : P.carrier ≠ (∅ : TarskiSet.{u}))
    (hSnv : STRUCT_0.isNonVoid S.toTwoSorted) (hPos : ORDERS_2.isPoset P)
    (hOAF : isOrderedAlgFam P S OAF) (hB : isBinding P S OAF B)
    (hs : s ∈ S.carrier) (hf : f ∈ FUNCT_1.apply (PRALG_2.SORTS P.carrier S OAF) s) :
    f ∈ FUNCT_1.apply (InvLim P S OAF B hSne hPne hSnv hPos hOAF hB).Sorts s ↔
      ∀ i j, i ∈ P.carrier → j ∈ P.carrier → ORDERS_2.le P j i →
        FUNCT_1.apply (FUNCT_1.apply (bind B i j) s) (FUNCT_1.apply f i) = FUNCT_1.apply f j := by
  dsimp only [InvLim, invLimSorts, invLimSortAt]
  rw [PBOOLE.msLambda_apply _ hs, AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun h => ⟨hf, h⟩⟩

/-- `MSALIMIT:5` (`Th5`) — for a discrete non-empty poset `DP` and normalized binding `B`,
`InvLim B = product OAF`. -/
theorem th5 {DP : ORDERS_2.RelStr.{u}} {S : MSUALG_1.ManySortedSign.{u}}
    {OAF B : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hDPne : DP.carrier ≠ (∅ : TarskiSet.{u}))
    (hSnv : STRUCT_0.isNonVoid S.toTwoSorted) (hPos : ORDERS_2.isPoset DP)
    (hDisc : ORDERS_3.isDiscrete DP)
    (hOAF : isOrderedAlgFam DP S OAF) (hB : isBinding DP S OAF B)
    (hnorm : isNormalized DP S OAF B) :
    InvLim DP S OAF B hSne hDPne hSnv hPos hOAF hB =
      PRALG_2.product DP.carrier S OAF hSne hSnv hOAF.1 := by
  let ProdA := PRALG_2.product DP.carrier S OAF hSne hSnv hOAF.1
  let IL := InvLim DP S OAF B hSne hDPne hSnv hPos hOAF hB
  have hsub1 : MSUALG_2.isMSSubAlgebra ProdA IL := InvLim_isMSSubAlgebra hSne hDPne hSnv hPos hOAF hB
  have hSorts_eq : IL.Sorts = ProdA.Sorts := by
    refine FUNCT_1.th2 IL.sorts_ms.1 ProdA.sorts_ms.1 (IL.sorts_ms.2.trans ProdA.sorts_ms.2.symm) fun s hs => ?_
    have hsS : s ∈ S.carrier := IL.sorts_ms.2 ▸ hs
    refine TARSKI.extensionality fun f => ⟨fun hf => hsub1.1.2 s hsS f hf, fun hf => ?_⟩
    refine (def6 hSne hDPne hSnv hPos hOAF hB hsS hf).mpr fun i j hi hj hji => ?_
    have hij : j = i := (ORDERS_3.discrete_le_iff hDisc hj hi).mp hji
    subst hij
    rcases hOAF.1.2 j hj with ⟨Uj, _, hUj⟩
    unfold bind
    rw [hnorm j hj Uj hUj, MSUALG_3.def1 hsS]
    have hf_prod : f ∈ CARD_3.product (PRALG_2.Carrier DP.carrier s OAF) := by
      dsimp only [ProdA, PRALG_2.product] at hf; rwa [PRALG_2.def10 hsS] at hf
    have hC := PRALG_2.Carrier_isManySortedSet DP.carrier s OAF
    rcases (CARD_3.def5 hC.1 f).mp hf_prod with ⟨_, _, rfl, _, hval⟩
    have hv := hval j (hC.2.symm ▸ hj)
    rw [PRALG_2.Carrier_apply hj hUj] at hv
    exact FUNCT_1.th18 hv
  have hChar_eq : IL.Charact = ProdA.Charact := by
    change MSUALG_2.Opers ProdA IL.Sorts = ProdA.Charact
    rw [hSorts_eq, MSUALG_2.th4 ProdA]
  have hsub2 : MSUALG_2.isMSSubAlgebra IL ProdA := by
    refine ⟨⟨ProdA.sorts_ms, fun s hs x hx => hSorts_eq.symm ▸ hx⟩, ?_, ?_⟩
    · intro o ho
      have h1 := (MSUALG_2.th3 ProdA).1 o ho
      unfold MSUALG_2.isClosedOn at h1 ⊢
      have hDen_eq : MSUALG_1.Den o IL = MSUALG_1.Den o ProdA := by
        unfold MSUALG_1.Den; rw [hChar_eq]
      rwa [hDen_eq]
    · unfold MSUALG_2.Opers MSUALG_2.operRestrict
      have hDen_eq : ∀ o, MSUALG_1.Den o IL = MSUALG_1.Den o ProdA := fun o => by
        unfold MSUALG_1.Den; rw [hChar_eq]
      have hms := PBOOLE.msLambda_isManySortedSet S.carrier'
        (fun o => RELAT_1.restrict (MSUALG_1.Den o IL) (FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier ProdA.Sorts)) o))
      have hms2 := PBOOLE.msLambda_isManySortedSet S.carrier'
        (fun o => RELAT_1.restrict (MSUALG_1.Den o ProdA) (FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier ProdA.Sorts)) o))
      have heq : PBOOLE.msLambda S.carrier'
          (fun o => RELAT_1.restrict (MSUALG_1.Den o IL) (FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier ProdA.Sorts)) o)) =
          MSUALG_2.Opers ProdA ProdA.Sorts := by
        refine FUNCT_1.th2 hms.1 hms2.1 (hms.2.trans hms2.2.symm) fun o ho => ?_
        have ho' : o ∈ S.carrier' := hms.2 ▸ ho
        unfold MSUALG_2.Opers MSUALG_2.operRestrict
        rw [PBOOLE.msLambda_apply _ ho', PBOOLE.msLambda_apply _ ho', hDen_eq o]
      rw [heq, MSUALG_2.th4 ProdA]
  exact MSUALG_2.th7 hsub1 hsub2

/-! ## Section 3: Sets and Morphisms of Many Sorted Signatures (`Def7`–`Def10`, `Lm1`, `Lm2`, `Th6`) -/

/-- Injective encoding of a `ManySortedSign` as a `TarskiSet`. -/
def encodeManySortedSign (S : MSUALG_1.ManySortedSign.{u}) : TarskiSet.{u} :=
  TARSKI.pair (TARSKI.pair S.carrier S.carrier') (TARSKI.pair S.Arity S.ResultSort)

theorem encodeManySortedSign_inj {S1 S2 : MSUALG_1.ManySortedSign.{u}}
    (h : encodeManySortedSign S1 = encodeManySortedSign S2) : S1 = S2 := by
  have ⟨h1, h2⟩ := TARSKI.pair_inj.mp h
  have ⟨hc, hc'⟩ := TARSKI.pair_inj.mp h1
  have ⟨ha, hr⟩ := TARSKI.pair_inj.mp h2
  cases S1 with | mk ts1 a1 r1 ha1 hr1 =>
  cases S2 with | mk ts2 a2 r2 ha2 hr2 =>
  cases ts1 with | mk os1 c1' =>
  cases ts2 with | mk os2 c2' =>
  cases os1 with | mk c1 =>
  cases os2 with | mk c2 =>
  dsimp only at hc hc' ha hr
  subst hc; subst hc'; subst ha; subst hr; rfl

/-- `MSALIMIT:def 7` (`Def7`) — `X is MSS-membered`: every `x ∈ X` is (the encoding of)
a non-empty non-void `ManySortedSign`. -/
def isMSSMembered (X : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ X → ∃ S : MSUALG_1.ManySortedSign.{u},
    S.carrier ≠ (∅ : TarskiSet.{u}) ∧ STRUCT_0.isNonVoid S.toTwoSorted ∧ x = encodeManySortedSign S

/-- Helper: a concrete non-empty non-void `ManySortedSign` with carrier `{∅}` and carrier' `{∅}`. -/
noncomputable def unitMSSign : MSUALG_1.ManySortedSign.{u} where
  carrier := TARSKI.singleton (∅ : TarskiSet.{u})
  carrier' := TARSKI.singleton (∅ : TarskiSet.{u})
  Arity := TARSKI.singleton (TARSKI.pair (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}))
  ResultSort := TARSKI.singleton (TARSKI.pair (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}))
  arity_fn := by
    have hfun : FUNCT_1.isFunction (TARSKI.singleton (TARSKI.pair (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}))) := by
      refine ⟨fun p hp => ⟨∅, ∅, (TARSKI.singleton_iff _ _).mp hp⟩, fun x y1 y2 h1 h2 => ?_⟩
      exact (TARSKI.pair_inj.mp ((TARSKI.singleton_iff _ _).mp h1)).2.trans
        (TARSKI.pair_inj.mp ((TARSKI.singleton_iff _ _).mp h2)).2.symm
    have hdom : RELAT_1.dom (TARSKI.singleton (TARSKI.pair (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}))) =
        TARSKI.singleton (∅ : TarskiSet.{u}) := by
      refine TARSKI.extensionality fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · rcases (RELAT_1.dom_iff _ _).mp hx with ⟨y, hy⟩
        exact (TARSKI.singleton_iff _ _).mpr (TARSKI.pair_inj.mp ((TARSKI.singleton_iff _ _).mp hy)).1
      · have hx0 := (TARSKI.singleton_iff _ _).mp hx
        rw [hx0]
        exact (RELAT_1.dom_iff _ _).mpr ⟨∅, (TARSKI.singleton_iff _ _).mpr rfl⟩
    refine FUNCT_2.functionOf_of hfun hdom fun y hy => ?_
    rcases (RELAT_1.rng_iff _ _).mp hy with ⟨x, hxy⟩
    have hy0 : y = (∅ : TarskiSet.{u}) := (TARSKI.pair_inj.mp ((TARSKI.singleton_iff _ _).mp hxy)).2
    rw [hy0]
    exact FINSEQ_1.th49 _
  resultSort_fn := by
    have hfun : FUNCT_1.isFunction (TARSKI.singleton (TARSKI.pair (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}))) := by
      refine ⟨fun p hp => ⟨∅, ∅, (TARSKI.singleton_iff _ _).mp hp⟩, fun x y1 y2 h1 h2 => ?_⟩
      exact (TARSKI.pair_inj.mp ((TARSKI.singleton_iff _ _).mp h1)).2.trans
        (TARSKI.pair_inj.mp ((TARSKI.singleton_iff _ _).mp h2)).2.symm
    have hdom : RELAT_1.dom (TARSKI.singleton (TARSKI.pair (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}))) =
        TARSKI.singleton (∅ : TarskiSet.{u}) := by
      refine TARSKI.extensionality fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · rcases (RELAT_1.dom_iff _ _).mp hx with ⟨y, hy⟩
        exact (TARSKI.singleton_iff _ _).mpr (TARSKI.pair_inj.mp ((TARSKI.singleton_iff _ _).mp hy)).1
      · have hx0 := (TARSKI.singleton_iff _ _).mp hx
        rw [hx0]
        exact (RELAT_1.dom_iff _ _).mpr ⟨∅, (TARSKI.singleton_iff _ _).mpr rfl⟩
    refine FUNCT_2.functionOf_of hfun hdom fun y hy => ?_
    rcases (RELAT_1.rng_iff _ _).mp hy with ⟨x, hxy⟩
    have hy0 : y = (∅ : TarskiSet.{u}) := (TARSKI.pair_inj.mp ((TARSKI.singleton_iff _ _).mp hxy)).2
    exact (TARSKI.singleton_iff _ _).mpr hy0

/-- Cluster registration: there exists a non-empty `MSS-membered` set. -/
theorem exists_nonEmpty_MSSMembered :
    ∃ X : TarskiSet.{u}, X ≠ (∅ : TarskiSet.{u}) ∧ isMSSMembered X := by
  refine ⟨TARSKI.singleton (encodeManySortedSign unitMSSign), (fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ (TARSKI.singleton_iff _ _).mpr rfl)), fun x hx => ?_⟩
  exact ⟨unitMSSign, MSUALG_1.singleton_zero_nonEmpty, MSUALG_1.singleton_zero_nonEmpty, (TARSKI.singleton_iff _ _).mp hx⟩

/-- `MSALIMIT:def 8` (`Def8`) — `TrivialMSSign`: the empty void `ManySortedSign`. -/
noncomputable def TrivialMSSign : MSUALG_1.ManySortedSign.{u} where
  carrier := (∅ : TarskiSet.{u})
  carrier' := (∅ : TarskiSet.{u})
  Arity := (∅ : TarskiSet.{u})
  ResultSort := (∅ : TarskiSet.{u})
  arity_fn := FUNCT_2.functionOf_of FUNCT_1.empty_isFunction RELAT_1.th38.1
    (fun z hz => False.elim ((XBOOLE_0.empty_iff z).mp (RELAT_1.th38.2 ▸ hz)))
  resultSort_fn := FUNCT_2.functionOf_of FUNCT_1.empty_isFunction RELAT_1.th38.1
    (fun z hz => False.elim ((XBOOLE_0.empty_iff z).mp (RELAT_1.th38.2 ▸ hz)))

/-- Cluster registration: `TrivialMSSign` is empty and void. -/
theorem TrivialMSSign_isEmpty_isVoid :
    TrivialMSSign.{u}.carrier = (∅ : TarskiSet.{u}) ∧ STRUCT_0.isVoid TrivialMSSign.{u}.toTwoSorted :=
  ⟨rfl, rfl⟩

/-- Cluster registration: there exists a strict empty void `ManySortedSign`. -/
theorem exists_empty_void_ManySortedSign :
    ∃ S : MSUALG_1.ManySortedSign.{u}, S.carrier = (∅ : TarskiSet.{u}) ∧ STRUCT_0.isVoid S.toTwoSorted :=
  ⟨TrivialMSSign, rfl, rfl⟩

/-- `MSALIMIT:Lm1` — for an empty void `ManySortedSign S`, `id S.carrier, id S.carrier'` form a morphism
between `S` and `S`. -/
theorem lm1 {S : MSUALG_1.ManySortedSign.{u}}
    (hEmpty : S.carrier = (∅ : TarskiSet.{u})) (hVoid : STRUCT_0.isVoid S.toTwoSorted) :
    PUA2MSS1.formMorphismBetween (RELAT_1.id S.carrier) (RELAT_1.id S.carrier') S S := by
  have hRS0 : S.ResultSort = (∅ : TarskiSet.{u}) := by
    have hfun := FUNCT_2.functionOf_isFunction S.resultSort_fn
    have hdom0 : RELAT_1.dom S.ResultSort = (∅ : TarskiSet.{u}) :=
      TARSKI.extensionality fun x =>
        ⟨fun hx => hVoid ▸ FUNCT_2.functionOf_dom_sub S.resultSort_fn x hx,
         fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩
    exact RELAT_1.th41 hfun.1 (Or.inl hdom0)
  have _ := hEmpty
  refine ⟨FUNCT_1.id_isFunction _, FUNCT_1.id_isFunction _,
    (@RELAT_1.th45 _).1, (@RELAT_1.th45 _).1,
    fun _ h => by rw [(@RELAT_1.th45 _).2] at h; exact h,
    fun _ h => by rw [(@RELAT_1.th45 _).2] at h; exact h, ?_, ?_⟩
  · rw [hRS0, RELAT_1.th39.1, RELAT_1.th39.2]
  · intro o _ ho
    exact False.elim ((XBOOLE_0.empty_iff o).mp (hVoid ▸ ho))

/-- `MSALIMIT:Lm2` — for a non-empty void `ManySortedSign S`, `id S.carrier, id S.carrier'` form a morphism
between `S` and `S`. -/
theorem lm2 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (_hVoid : STRUCT_0.isVoid S.toTwoSorted) :
    PUA2MSS1.formMorphismBetween (RELAT_1.id S.carrier) (RELAT_1.id S.carrier') S S :=
  PUA2MSS1.th28 hSne

/-- `MSALIMIT:6` (`Th6`) — for any void `ManySortedSign S`, `id S.carrier, id S.carrier'` form a morphism
between `S` and `S`. -/
theorem th6 {S : MSUALG_1.ManySortedSign.{u}} (hVoid : STRUCT_0.isVoid S.toTwoSorted) :
    PUA2MSS1.formMorphismBetween (RELAT_1.id S.carrier) (RELAT_1.id S.carrier') S S := by
  have := Classical.propDecidable (S.carrier = (∅ : TarskiSet.{u}))
  by_cases hE : S.carrier = (∅ : TarskiSet.{u})
  · exact lm1 hE hVoid
  · exact lm2 hE hVoid

/-- `MSALIMIT:def 9` (`Def9`) — `MSS_set A`: the set of all (encodings of) non-empty non-void
`ManySortedSign`s with `carrier ⊆ A` and `carrier' ⊆ A`. -/
noncomputable def MSS_set (A : TarskiSet.{u}) : TarskiSet.{u} :=
  let U := ZFMISC_1.product
    (ZFMISC_1.product (ZFMISC_1.bool A) (ZFMISC_1.bool A))
    (ZFMISC_1.product (ZFMISC_1.bool (ZFMISC_1.product A (FINSEQ_1.finSeqs A)))
                      (ZFMISC_1.bool (ZFMISC_1.product A A)))
  AXIOMS.sep U (fun x => ∃ S : MSUALG_1.ManySortedSign.{u},
    S.carrier ≠ (∅ : TarskiSet.{u}) ∧ STRUCT_0.isNonVoid S.toTwoSorted ∧
    x = encodeManySortedSign S ∧ S.carrier ⊆ A ∧ S.carrier' ⊆ A)

theorem def9 {A x : TarskiSet.{u}} :
    x ∈ MSS_set A ↔ ∃ S : MSUALG_1.ManySortedSign.{u},
      S.carrier ≠ (∅ : TarskiSet.{u}) ∧ STRUCT_0.isNonVoid S.toTwoSorted ∧
      x = encodeManySortedSign S ∧ S.carrier ⊆ A ∧ S.carrier' ⊆ A := by
  unfold MSS_set
  rw [AXIOMS.sep_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨S, hne, hnv, rfl, hsub1, hsub2⟩
    refine ⟨?_, S, hne, hnv, rfl, hsub1, hsub2⟩
    refine ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨(ZFMISC_1.def1 A _).mpr hsub1, (ZFMISC_1.def1 A _).mpr hsub2⟩,
      ZFMISC_1.th87.mpr ⟨(ZFMISC_1.def1 _ _).mpr fun p hp => ?_, (ZFMISC_1.def1 _ _).mpr fun p hp => ?_⟩⟩
    · rcases (ZFMISC_1.def2 _ _ p).mp (S.arity_fn.1.2 p hp) with ⟨o, ar, ho, har, rfl⟩
      refine ZFMISC_1.th87.mpr ⟨hsub2 o ho, ?_⟩
      rcases (FINSEQ_1.def11 _ _).mp har with ⟨hfs, hrng⟩
      exact (FINSEQ_1.def11 _ _).mpr ⟨hfs, XBOOLE_1.th1 hrng hsub1⟩
    · rcases (ZFMISC_1.def2 _ _ p).mp (S.resultSort_fn.1.2 p hp) with ⟨o, s, ho, hs, rfl⟩
      exact ZFMISC_1.th87.mpr ⟨hsub2 o ho, hsub1 s hs⟩

/-- Cluster registration: for non-empty `A`, `MSS_set A` is non-empty and `MSS-membered`. -/
theorem MSS_set_nonEmpty_MSSMembered {A : TarskiSet.{u}} (hAne : A ≠ (∅ : TarskiSet.{u})) :
    MSS_set A ≠ (∅ : TarskiSet.{u}) ∧ isMSSMembered (MSS_set A) := by
  refine ⟨?_, fun x hx => by rcases def9.mp hx with ⟨S, hne, hnv, rfl, _, _⟩; exact ⟨S, hne, hnv, rfl⟩⟩
  obtain ⟨a, ha⟩ := XBOOLE_0.th7 hAne
  let Sa : MSUALG_1.ManySortedSign.{u} := {
    carrier := TARSKI.singleton a
    carrier' := TARSKI.singleton a
    Arity := TARSKI.singleton (TARSKI.pair a (∅ : TarskiSet.{u}))
    ResultSort := TARSKI.singleton (TARSKI.pair a a)
    arity_fn := by
      have hfun : FUNCT_1.isFunction (TARSKI.singleton (TARSKI.pair a (∅ : TarskiSet.{u}))) := by
        refine ⟨fun p hp => ⟨a, ∅, (TARSKI.singleton_iff _ _).mp hp⟩, fun x y1 y2 h1 h2 => ?_⟩
        exact (TARSKI.pair_inj.mp ((TARSKI.singleton_iff _ _).mp h1)).2.trans
          (TARSKI.pair_inj.mp ((TARSKI.singleton_iff _ _).mp h2)).2.symm
      have hdom : RELAT_1.dom (TARSKI.singleton (TARSKI.pair a (∅ : TarskiSet.{u}))) = TARSKI.singleton a := by
        refine TARSKI.extensionality fun x => ⟨fun hx => ?_, fun hx => ?_⟩
        · rcases (RELAT_1.dom_iff _ _).mp hx with ⟨y, hy⟩
          exact (TARSKI.singleton_iff _ _).mpr (TARSKI.pair_inj.mp ((TARSKI.singleton_iff _ _).mp hy)).1
        · rw [(TARSKI.singleton_iff _ _).mp hx]
          exact (RELAT_1.dom_iff _ _).mpr ⟨∅, (TARSKI.singleton_iff _ _).mpr rfl⟩
      refine FUNCT_2.functionOf_of hfun hdom fun y hy => ?_
      rcases (RELAT_1.rng_iff _ _).mp hy with ⟨x, hxy⟩
      rw [(TARSKI.pair_inj.mp ((TARSKI.singleton_iff _ _).mp hxy)).2]
      exact FINSEQ_1.th49 _
    resultSort_fn := by
      have hfun : FUNCT_1.isFunction (TARSKI.singleton (TARSKI.pair a a)) := by
        refine ⟨fun p hp => ⟨a, a, (TARSKI.singleton_iff _ _).mp hp⟩, fun x y1 y2 h1 h2 => ?_⟩
        exact (TARSKI.pair_inj.mp ((TARSKI.singleton_iff _ _).mp h1)).2.trans
          (TARSKI.pair_inj.mp ((TARSKI.singleton_iff _ _).mp h2)).2.symm
      have hdom : RELAT_1.dom (TARSKI.singleton (TARSKI.pair a a)) = TARSKI.singleton a := by
        refine TARSKI.extensionality fun x => ⟨fun hx => ?_, fun hx => ?_⟩
        · rcases (RELAT_1.dom_iff _ _).mp hx with ⟨y, hy⟩
          exact (TARSKI.singleton_iff _ _).mpr (TARSKI.pair_inj.mp ((TARSKI.singleton_iff _ _).mp hy)).1
        · rw [(TARSKI.singleton_iff _ _).mp hx]
          exact (RELAT_1.dom_iff _ _).mpr ⟨a, (TARSKI.singleton_iff _ _).mpr rfl⟩
      refine FUNCT_2.functionOf_of hfun hdom fun y hy => ?_
      rcases (RELAT_1.rng_iff _ _).mp hy with ⟨x, hxy⟩
      exact (TARSKI.singleton_iff _ _).mpr (TARSKI.pair_inj.mp ((TARSKI.singleton_iff _ _).mp hxy)).2
  }
  have hsa_ne : TARSKI.singleton a ≠ (∅ : TarskiSet.{u}) :=
    fun h0 => (XBOOLE_0.empty_iff a).mp (h0 ▸ (TARSKI.singleton_iff a a).mpr rfl)
  have hsub : TARSKI.singleton a ⊆ A := fun x hx => (TARSKI.singleton_iff a x).mp hx ▸ ha
  have hmem : encodeManySortedSign Sa ∈ MSS_set A :=
    def9.mpr ⟨Sa, hsa_ne, hsa_ne, rfl, hsub, hsub⟩
  exact fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hmem)

/-- `MSALIMIT:def 10` (`Def10`) — `MSS_morph(S1, S2)`: the set of all pairs `[f, g]` such that
`f, g form_morphism_between S1, S2`. -/
noncomputable def MSS_morph (S1 S2 : MSUALG_1.ManySortedSign.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (FUNCT_2.Funcs S1.carrier S2.carrier) (FUNCT_2.Funcs S1.carrier' S2.carrier'))
    (fun x => ∃ f g : TarskiSet.{u}, x = TARSKI.pair f g ∧ PUA2MSS1.formMorphismBetween f g S1 S2)

theorem def10 {S1 S2 : MSUALG_1.ManySortedSign.{u}} {x : TarskiSet.{u}} :
    x ∈ MSS_morph S1 S2 ↔
      ∃ f g : TarskiSet.{u}, x = TARSKI.pair f g ∧ PUA2MSS1.formMorphismBetween f g S1 S2 := by
  unfold MSS_morph
  rw [AXIOMS.sep_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨f, g, rfl, hfg⟩
    refine ⟨ZFMISC_1.th87.mpr ⟨(FUNCT_2.def2 _ _ _).mpr ⟨f, hfg.1, rfl, hfg.2.2.1, hfg.2.2.2.2.1⟩,
      (FUNCT_2.def2 _ _ _).mpr ⟨g, hfg.2.1, rfl, hfg.2.2.2.1, hfg.2.2.2.2.2.1⟩⟩, f, g, rfl, hfg⟩

end MSALIMIT
