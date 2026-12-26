module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.MCART_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.NAT_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELAT_2
public import MizarCCL.RELSET_1
public import MizarCCL.EQREL_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_4
public import MizarCCL.FUNCT_7
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_3
public import MizarCCL.CARD_3
public import MizarCCL.PBOOLE
public import MizarCCL.REWRITE1
public import MizarCCL.STRUCT_0
public import MizarCCL.MSUALG_1
public import MizarCCL.MSUALG_3
public import MizarCCL.MSUALG_4
public import MizarCCL.MSUALG_5

/-!
# MSUALG_6: Translations, Endomorphisms, and Equational Theories of Many Sorted Algebras

Faithful translation of Mizar MML article `MSUALG_6` (`vendor/mml/msualg_6.miz`,
Grzegorz Bancerek, 1996) into standalone Lean 4 `TarskiSet`.
-/

@[expose] public section

namespace MSUALG_6

/-! ## Helpers -/

private theorem not_isEmpty_of_ne {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) :
    ¬ XBOOLE_0.isEmpty X := fun he => h (TARSKI.extensionality fun x =>
      ⟨fun hx => absurd ⟨x, hx⟩ he, fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩)

private theorem sort_nonEmpty {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {s : TarskiSet.{u}} (hne : MSUALG_1.isNonEmpty A.toManySorted) (hs : s ∈ S.carrier) :
    FUNCT_1.apply A.Sorts s ≠ (∅ : TarskiSet.{u}) :=
  fun h0 => hne ((FUNCT_1.def3 A.sorts_ms.1.2).mpr ⟨s, A.sorts_ms.2.symm ▸ hs, h0.symm⟩)

private theorem comp_empty_left (R : TarskiSet.{u}) :
    RELAT_1.comp (∅ : TarskiSet.{u}) R = (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro p
  constructor
  · intro hp
    obtain ⟨x, y, rfl⟩ := (RELAT_1.def1 _).mp (RELAT_1.comp_isRelation (∅ : TarskiSet.{u}) R) p hp
    obtain ⟨z, hxz, _⟩ := (RELAT_1.def8 (∅ : TarskiSet.{u}) R x y).mp hp
    exact False.elim ((XBOOLE_0.empty_iff _).mp hxz)
  · intro hp; exact False.elim ((XBOOLE_0.empty_iff p).mp hp)

/-- Separation subset helper `{ x ∈ X | P x }`. -/
noncomputable def sepSet (X : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation X P)

theorem mem_sepSet (X : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) (a : TarskiSet.{u}) :
    a ∈ sepSet X P ↔ a ∈ X ∧ P a :=
  Classical.choose_spec (XBOOLE_0.sch_separation X P) a

private theorem eqrel_refl {X R x : TarskiSet.{u}}
    (hE : EQREL_1.isEquivalenceRelation X R) (hx : x ∈ X) : TARSKI.pair x x ∈ R :=
  EQREL_1.th5 hE.1 hE.2.1 (EQREL_1.isEquivalenceRelation_isReflexive hE) hx

private theorem eqrel_symm {X R x y : TarskiSet.{u}}
    (hE : EQREL_1.isEquivalenceRelation X R) (h : TARSKI.pair x y ∈ R) : TARSKI.pair y x ∈ R :=
  EQREL_1.th6 hE.1 hE.2.1 hE.2.2.1 h

private theorem eqrel_trans {X R x y z : TarskiSet.{u}}
    (hE : EQREL_1.isEquivalenceRelation X R) (h1 : TARSKI.pair x y ∈ R) (h2 : TARSKI.pair y z ∈ R) :
    TARSKI.pair x z ∈ R :=
  EQREL_1.th7 hE.1 hE.2.1 hE.2.2.2 h1 h2

/-- Induction along a reduction sequence `p` of `R`: if `Q (p.1)` and `Q (p.k) → [p.k, p.(k+1)] ∈ R → Q (p.(k+1))`,
    then `Q (p.(len p))`. -/
private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  NUMBERS.NAT_sub_REAL n ((ORDINAL1.def12 n).mp hn)

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XXREAL_0.isExtReal n :=
  XXREAL_0.natural_isExtReal hn

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  (ORDINAL1.def12 ∅).mpr ORDINAL1.def11.2.1

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) :=
  (ORDINAL1.def12 FUNCT_3.one).mpr (by
    have h1 : FUNCT_3.one = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
      apply TARSKI.th1; intro x
      unfold ORDINAL1.succ FUNCT_3.one
      rw [XBOOLE_0.def3]
      constructor
      · intro hx; exact Or.inr hx
      · rintro (hx | hx)
        · exact False.elim ((XBOOLE_0.empty_iff x).mp hx)
        · exact hx
    rw [h1]
    exact ((ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1) ∅ ORDINAL1.def11.2.1)

private theorem zero_lt_one : XXREAL_0.lt (∅ : TarskiSet.{u}) FUNCT_3.one := by
  have h1 : XXREAL_0.le (∅ : TarskiSet.{u}) FUNCT_3.one := NAT_1.th2 one_isNatural
  have hne : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := fun h => by
    have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 ∅ ∅).mpr rfl
    exact (XBOOLE_0.empty_iff ∅).mp (h ▸ hmem)
  exact ⟨h1, hne⟩

private theorem seg_mem_isNatural {n m : TarskiSet.{u}} (hm : m ∈ FINSEQ_1.Seg n) :
    ORDINAL1.isNatural m :=
  (ORDINAL1.def12 m).mpr ((FINSEQ_1.def1 n m).mp hm).1

private theorem redSeq_ind {R p : TarskiSet.{u}} {Q : TarskiSet.{u} → Prop}
    (hp : REWRITE1.isRedSequence R p)
    (h1 : Q (FUNCT_1.apply p FUNCT_3.one))
    (hstep : ∀ x y, Q x → TARSKI.pair x y ∈ R → Q y) :
    Q (FUNCT_1.apply p (FINSEQ_1.len p)) := by
  have hfs := hp.1
  have hlen_nat := FINSEQ_1.len_isNatural hfs
  have hlen_ne : FINSEQ_1.len p ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    hp.2.1.2 (h0.symm)
  have hlen_in : FINSEQ_1.len p ∈ FINSEQ_1.Seg (FINSEQ_1.len p) :=
    (FINSEQ_1.th3 hlen_nat).resolve_left hlen_ne
  have hlen_ge1 : XXREAL_0.le FUNCT_3.one (FINSEQ_1.len p) :=
    ((FINSEQ_1.th1 hlen_nat).mp hlen_in).1
  have hind : ∀ k, ORDINAL1.isNatural k → XXREAL_0.le FUNCT_3.one k →
      k ∈ RELAT_1.dom p → Q (FUNCT_1.apply p k) := by
    apply NAT_1.sch_Indfrom1 (fun k => k ∈ RELAT_1.dom p → Q (FUNCT_1.apply p k))
    · intro _; exact h1
    · intro k hk h1k ih hk1_dom
      have hk_in : k ∈ RELAT_1.dom p := by
        rw [← FINSEQ_1.def3 hfs] at hk1_dom ⊢
        have hk1_nat : ORDINAL1.isNatural (XCMPLX_0.add k FUNCT_3.one) :=
          NAT_1.add_isNatural hk one_isNatural
        have hk1_le : XXREAL_0.le (XCMPLX_0.add k FUNCT_3.one) (FINSEQ_1.len p) :=
          ((FINSEQ_1.th1 hk1_nat).mp hk1_dom).2
        have hkk1 : XXREAL_0.le k (XCMPLX_0.add k FUNCT_3.one) := NAT_1.th11 hk one_isNatural
        have hkle : XXREAL_0.le k (FINSEQ_1.len p) :=
          XXREAL_0.th2 (nat_isExtReal hk) (nat_isExtReal hk1_nat) (nat_isExtReal hlen_nat) hkk1 hk1_le
        exact (FINSEQ_1.th1 hk).mpr ⟨h1k, hkle⟩
      exact hstep _ _ (ih hk_in) (hp.2.2 k hk hk_in hk1_dom)
  exact hind (FINSEQ_1.len p) hlen_nat hlen_ge1 (FINSEQ_1.def3 hfs ▸ hlen_in)


/-! ## Endomorphisms and translations -/

/-- `MSUALG_6:mode Element of A,s`: `Element of (the Sorts of A).s`. -/
def isElementOfAlg {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S)
    (s x : TarskiSet.{u}) : Prop :=
  SUBSET_1.isElement x (FUNCT_1.apply A.Sorts s)

/-- Redefine `h2 ** h1 -> ManySortedFunction of A, A` (even when some component of `A` is empty). -/
theorem msComp_endo_fun {I A h1 h2 : TarskiSet.{u}}
    (h1f : PBOOLE.isManySortedFunctionOf I A A h1)
    (h2f : PBOOLE.isManySortedFunctionOf I A A h2) :
    PBOOLE.isManySortedFunctionOf I A A (PBOOLE.msComp h2 h1) := by
  have h2th := MSUALG_3.th2 h1f.1 h2f.1
  refine ⟨⟨(PBOOLE.msLambda_isManySortedSet _ _).1, h2th.1⟩, fun i hi => ?_⟩
  rw [h2th.2 i hi]
  have hf1 := h1f.2 i hi
  have hf2 := h2f.2 i hi
  by_cases hAi : FUNCT_1.apply A i = (∅ : TarskiSet.{u})
  · have h1e : FUNCT_1.apply h1 i = (∅ : TarskiSet.{u}) := by
      have hr : RELAT_1.rng (FUNCT_1.apply h1 i) ⊆ (∅ : TarskiSet.{u}) :=
        hAi ▸ FUNCT_2.functionOf_rng_sub hf1
      exact RELAT_1.th41 (FUNCT_2.functionOf_isFunction hf1).1 (Or.inr (XBOOLE_1.th3 hr))
    rw [h1e, comp_empty_left]
    rw [h1e] at hf1
    exact hf1
  · have h1d : RELAT_1.dom (FUNCT_1.apply h1 i) = FUNCT_1.apply A i :=
      FUNCT_2.functionOf_dom_eq' hf1 (fun h => (hAi h).elim)
    have h2d : RELAT_1.dom (FUNCT_1.apply h2 i) = FUNCT_1.apply A i :=
      FUNCT_2.functionOf_dom_eq' hf2 (fun h => (hAi h).elim)
    refine FUNCT_2.functionOf_of
      (FUNCT_1.comp_isFunction (FUNCT_2.functionOf_isFunction hf1) (FUNCT_2.functionOf_isFunction hf2))
      ?_ ?_
    · rw [← h1d]; apply RELAT_1.th27; rw [h2d]; exact FUNCT_2.functionOf_rng_sub hf1
    · intro y hy
      rcases (RELAT_1.rng_iff _ y).mp hy with ⟨x, hxy⟩
      rcases (RELAT_1.def8 _ _ _ _).mp hxy with ⟨z, _, hzy⟩
      exact FUNCT_2.functionOf_rng_sub hf2 y ((RELAT_1.rng_iff _ y).mpr ⟨z, hzy⟩)

/-- `MSUALG_6:1` (`Th1`): every element of `Args(o, A)` is a `Function`. -/
theorem th1 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {o a : TarskiSet.{u}} (ho : o ∈ S.carrier') (ha : a ∈ MSUALG_1.Args o A) :
    FUNCT_1.isFunction a := by
  rw [MSUALG_1.Args_eq ho] at ha
  have hf : FUNCT_1.isFunction (RELAT_1.comp (MSUALG_1.theArityOf S o) A.Sorts) :=
    FUNCT_1.comp_isFunction (MSUALG_3.arity_isFunction ho) A.sorts_ms.1
  obtain ⟨g, hg, rfl, _, _⟩ := (CARD_3.def5 hf a).mp ha
  exact hg

/-- `MSUALG_6:2` (`Th2`): for `a ∈ Args(o, A)`, `dom a = dom the_arity_of o` and
    `∀ i ∈ dom the_arity_of o, a.i ∈ (the Sorts of A).((the_arity_of o)/.i)`. -/
theorem th2 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {o a : TarskiSet.{u}} (ho : o ∈ S.carrier') (ha : a ∈ MSUALG_1.Args o A) :
    RELAT_1.dom a = RELAT_1.dom (MSUALG_1.theArityOf S o) ∧
      ∀ i, i ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) →
        FUNCT_1.apply a i ∈ FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) i) := by
  rw [MSUALG_1.Args_eq ho] at ha
  have hf : FUNCT_1.isFunction (RELAT_1.comp (MSUALG_1.theArityOf S o) A.Sorts) :=
    FUNCT_1.comp_isFunction (MSUALG_3.arity_isFunction ho) A.sorts_ms.1
  obtain ⟨g, _, rfl, hdomg, hmemg⟩ := (CARD_3.def5 hf a).mp ha
  have hdom : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) A.Sorts) =
      RELAT_1.dom (MSUALG_1.theArityOf S o) := MSUALG_3.sorts_comp_arity_dom ho
  refine ⟨hdomg.trans hdom, fun i hi => ?_⟩
  have hmem := hmemg i (hdom.symm ▸ hi)
  rw [MSUALG_3.sorts_comp_arity_apply ho hi] at hmem
  exact hmem

/-- `MSUALG_6:def 1` (`Def1`): `A is feasible` iff `Args(o, A) ≠ ∅ → Result(o, A) ≠ ∅`. -/
def isFeasible {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S) : Prop :=
  ∀ o, o ∈ S.carrier' →
    MSUALG_1.Args o A ≠ (∅ : TarskiSet.{u}) → MSUALG_1.Result o A ≠ (∅ : TarskiSet.{u})

/-- `MSUALG_6:3` (`Th3`): `Args(o, A) ≠ ∅ ↔ ∀ i ∈ dom the_arity_of o, (the Sorts of A).((the_arity_of o)/.i) ≠ ∅`. -/
theorem th3 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {o : TarskiSet.{u}} (ho : o ∈ S.carrier') :
    MSUALG_1.Args o A ≠ (∅ : TarskiSet.{u}) ↔
      ∀ i, i ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) →
        FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) i) ≠ (∅ : TarskiSet.{u}) := by
  rw [MSUALG_1.Args_eq ho]
  have hdom := MSUALG_3.sorts_comp_arity_dom (U := A) ho
  have hf : FUNCT_1.isFunction (RELAT_1.comp (MSUALG_1.theArityOf S o) A.Sorts) :=
    FUNCT_1.comp_isFunction (MSUALG_3.arity_isFunction ho) A.sorts_ms.1
  constructor
  · intro hne i hi h0
    have hmem : (∅ : TarskiSet.{u}) ∈ RELAT_1.rng (RELAT_1.comp (MSUALG_1.theArityOf S o) A.Sorts) := by
      apply (FUNCT_1.def3 hf.2).mpr
      refine ⟨i, hdom.symm ▸ hi, ?_⟩
      rw [MSUALG_3.sorts_comp_arity_apply ho hi, h0]
    exact hne ((CARD_3.th26 hf).mpr hmem)
  · intro hall h0
    have hmem := (CARD_3.th26 hf).mp h0
    obtain ⟨i, hi, heq⟩ := (FUNCT_1.def3 hf.2).mp hmem
    rw [hdom] at hi
    rw [MSUALG_3.sorts_comp_arity_apply ho hi] at heq
    exact hall i hi heq.symm

/-- Registration: `non-empty -> feasible` for `MSAlgebra over S`. -/
theorem nonEmpty_isFeasible {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) {A : MSUALG_1.MSAlgebra S}
    (hne : MSUALG_1.isNonEmpty A.toManySorted) : isFeasible A :=
  fun _o ho _ => MSUALG_1.Result_nonEmpty hSne hne ho

/-- Registration: existence of a `non-empty MSAlgebra over S`. -/
theorem exists_nonEmpty_MSAlgebra {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ A : MSUALG_1.MSAlgebra S, MSUALG_1.isNonEmpty A.toManySorted :=
  MSUALG_1.exists_nonEmpty_MSAlgebra hSne

/-- `MSUALG_6:def 2` (`Def2`): `mode Endomorphism of A`. -/
def isEndomorphism {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S)
    (h : TarskiSet.{u}) : Prop :=
  MSUALG_3.isMSFunOf A A h ∧ MSUALG_3.isHomomorphism A A h

/-- `MSUALG_6:4` (`Th4`): `id (the Sorts of A)` is an `Endomorphism of A`. -/
theorem th4 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (A : MSUALG_1.MSAlgebra S) :
    isEndomorphism A (MSUALG_3.msId S.carrier A.Sorts) :=
  ⟨MSUALG_3.msId_isMSFunOf S.carrier A.sorts_ms, MSUALG_3.th9 A hSne⟩

/-- Helper: `msApp o h x ∈ Args(o, A2)` for `x ∈ Args(o, A1)` and `Args(o, A2) ≠ ∅`. -/
private theorem msApp_mem_Args_of_ne {S : MSUALG_1.ManySortedSign.{u}}
    {A1 A2 : MSUALG_1.MSAlgebra S} {h o x : TarskiSet.{u}}
    (hf : MSUALG_3.isMSFunOf A1 A2 h) (ho : o ∈ S.carrier')
    (hx : x ∈ MSUALG_1.Args o A1) (hne2 : MSUALG_1.Args o A2 ≠ (∅ : TarskiSet.{u})) :
    MSUALG_3.msApp (S := S) o h x ∈ MSUALG_1.Args o A2 := by
  have hne_comp := (th3 (A := A2) ho).mp hne2
  rw [MSUALG_1.Args_eq ho]
  have hfcomp : FUNCT_1.isFunction (RELAT_1.comp (MSUALG_1.theArityOf S o) A2.Sorts) :=
    FUNCT_1.comp_isFunction (MSUALG_3.arity_isFunction ho) A2.sorts_ms.1
  apply (CARD_3.th9 hfcomp (MSUALG_3.msApp_isFunction (S := S) o h x)).mpr
  refine ⟨(MSUALG_3.msApp_dom (S := S) o h x).trans (MSUALG_3.sorts_comp_arity_dom ho).symm, ?_⟩
  intro n hn
  rw [MSUALG_3.sorts_comp_arity_dom ho] at hn
  rw [MSUALG_3.def6 hn, MSUALG_3.sorts_comp_arity_apply ho hn]
  have hs := MSUALG_3.arity_apply_mem ho hn
  exact FUNCT_2.th5 (hf.2 _ hs) (hne_comp n hn) ((th2 ho hx).2 n hn)

/-- `MSUALG_6:5` (`Th5`): for `a ∈ Args(o, A)`, `h2#(h1#a) = (h2**h1)#a`. -/
theorem th5 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {h1 h2 o a : TarskiSet.{u}}
    (h1f : MSUALG_3.isMSFunOf A A h1) (h2f : MSUALG_3.isMSFunOf A A h2)
    (ho : o ∈ S.carrier') (ha : a ∈ MSUALG_1.Args o A) :
    MSUALG_3.msApp (S := S) o h2 (MSUALG_3.msApp (S := S) o h1 a) =
      MSUALG_3.msApp (S := S) o (PBOOLE.msComp h2 h1) a := by
  have hne_comp : ∀ n, n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) →
      FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) ≠ (∅ : TarskiSet.{u}) :=
    (th3 ho).mp (fun h0 => (XBOOLE_0.empty_iff a).mp (h0 ▸ ha))
  apply FUNCT_1.th2 (MSUALG_3.msApp_isFunction (S := S) o h2 _)
    (MSUALG_3.msApp_isFunction (S := S) o (PBOOLE.msComp h2 h1) a)
  · rw [MSUALG_3.msApp_dom, MSUALG_3.msApp_dom]
  · intro n hn
    rw [MSUALG_3.msApp_dom] at hn
    rw [MSUALG_3.def6 hn, MSUALG_3.def6 hn, MSUALG_3.def6 hn]
    have hs : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
      MSUALG_3.arity_apply_mem ho hn
    rw [(MSUALG_3.th2 h1f.1 h2f.1).2 _ hs]
    have hf1 := h1f.2 _ hs
    have hf2 := h2f.2 _ hs
    have h1d : RELAT_1.dom (FUNCT_1.apply h1 (FUNCT_1.apply (MSUALG_1.theArityOf S o) n)) =
        FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) :=
      FUNCT_2.functionOf_dom_eq' hf1 (fun h => (hne_comp n hn h).elim)
    have han : FUNCT_1.apply a n ∈ RELAT_1.dom (FUNCT_1.apply h1 (FUNCT_1.apply (MSUALG_1.theArityOf S o) n)) := by
      rw [h1d]; exact (th2 ho ha).2 n hn
    exact (FUNCT_1.th13 (FUNCT_2.functionOf_isFunction hf1).2
      (FUNCT_2.functionOf_isFunction hf2).2 han).symm

/-- `MSUALG_6:6` (`Th6`): composition of two endomorphisms is an endomorphism. -/
theorem th6 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {h1 h2 : TarskiSet.{u}}
    (he1 : isEndomorphism A h1) (he2 : isEndomorphism A h2) :
    isEndomorphism A (PBOOLE.msComp h2 h1) := by
  have h12 := msComp_endo_fun he1.1 he2.1
  refine ⟨h12, fun o ho hne x hx => ?_⟩
  have hs_res : MSUALG_1.theResultSortOf S o ∈ S.carrier := MSUALG_1.theResultSortOf_mem hSne ho
  have h1x : MSUALG_3.msApp (S := S) o h1 x ∈ MSUALG_1.Args o A :=
    msApp_mem_Args_of_ne he1.1 ho hx hne
  have hhash12 : MSUALG_3.hashApp (S := S) o (PBOOLE.msComp h2 h1) x =
      MSUALG_3.msApp (S := S) o (PBOOLE.msComp h2 h1) x :=
    MSUALG_3.hashApp_eq_msApp hSne ho h12 hx hne hne
  have hhash1 : MSUALG_3.hashApp (S := S) o h1 x = MSUALG_3.msApp (S := S) o h1 x :=
    MSUALG_3.hashApp_eq_msApp hSne ho he1.1 hx hne hne
  have hhash2 : MSUALG_3.hashApp (S := S) o h2 (MSUALG_3.msApp (S := S) o h1 x) =
      MSUALG_3.msApp (S := S) o h2 (MSUALG_3.msApp (S := S) o h1 x) :=
    MSUALG_3.hashApp_eq_msApp hSne ho he2.1 h1x hne hne
  rw [hhash12, ← th5 he1.1 he2.1 ho hx]
  have hden1 := he1.2 o ho hne x hx
  rw [hhash1] at hden1
  have hden2 := he2.2 o ho hne (MSUALG_3.msApp (S := S) o h1 x) h1x
  rw [hhash2] at hden2
  rw [(MSUALG_3.th2 he1.1.1 he2.1.1).2 _ hs_res]
  by_cases hres0 : FUNCT_1.apply A.Sorts (MSUALG_1.theResultSortOf S o) = (∅ : TarskiSet.{u})
  · have hden_e : MSUALG_1.Den o A = (∅ : TarskiSet.{u}) := by
      have hr : RELAT_1.rng (MSUALG_1.Den o A) ⊆ (∅ : TarskiSet.{u}) := by
        rw [← hres0, ← MSUALG_1.Result_eq hSne ho]
        exact FUNCT_2.functionOf_rng_sub (MSUALG_1.Den_isFunctionOf ho)
      exact RELAT_1.th41 (FUNCT_2.functionOf_isFunction (MSUALG_1.Den_isFunctionOf ho)).1 (Or.inr (XBOOLE_1.th3 hr))
    have h1_e : FUNCT_1.apply h1 (MSUALG_1.theResultSortOf S o) = (∅ : TarskiSet.{u}) := by
      have hr : RELAT_1.rng (FUNCT_1.apply h1 (MSUALG_1.theResultSortOf S o)) ⊆ (∅ : TarskiSet.{u}) :=
        hres0 ▸ FUNCT_2.functionOf_rng_sub (he1.1.2 _ hs_res)
      exact RELAT_1.th41 (FUNCT_2.functionOf_isFunction (he1.1.2 _ hs_res)).1 (Or.inr (XBOOLE_1.th3 hr))
    rw [hden_e, h1_e, comp_empty_left, MSUALG_3.apply_empty_fun, MSUALG_3.apply_empty_fun]
  · have hf1 := he1.1.2 _ hs_res
    have hf2 := he2.1.2 _ hs_res
    have h1d : RELAT_1.dom (FUNCT_1.apply h1 (MSUALG_1.theResultSortOf S o)) =
        FUNCT_1.apply A.Sorts (MSUALG_1.theResultSortOf S o) :=
      FUNCT_2.functionOf_dom_eq' hf1 (fun h => (hres0 h).elim)
    have hden_mem : FUNCT_1.apply (MSUALG_1.Den o A) x ∈
        FUNCT_1.apply A.Sorts (MSUALG_1.theResultSortOf S o) := by
      rw [← MSUALG_1.Result_eq hSne ho]
      exact FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf ho) (MSUALG_1.Result_eq hSne ho ▸ hres0) hx
    rw [FUNCT_1.th13 (FUNCT_2.functionOf_isFunction hf1).2 (FUNCT_2.functionOf_isFunction hf2).2 (h1d.symm ▸ hden_mem),
        hden1, hden2]

/-- `MSUALG_6:def 3` (`Def3`): `TranslationRel S`, the relation on `the carrier of S`
    relating `s1` to `s2` whenever some operation symbol `o` has result sort `s2` and
    `s1` occurs in `the_arity_of o`. -/
noncomputable def TranslationRel (S : MSUALG_1.ManySortedSign.{u}) : TarskiSet.{u} :=
  sepSet (ZFMISC_1.product S.carrier S.carrier) (fun p =>
    ∃ o, o ∈ S.carrier' ∧ MSUALG_1.theResultSortOf S o = XTUPLE_0.snd p ∧
      ∃ i, i ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) ∧
        FUNCT_1.apply (MSUALG_1.theArityOf S o) i = XTUPLE_0.fst p)

theorem TranslationRel_isRelationOf (S : MSUALG_1.ManySortedSign.{u}) :
    RELSET_1.isRelationOf (TranslationRel S) S.carrier S.carrier := by
  intro p hp
  exact ((mem_sepSet _ _ p).mp hp).1

theorem def3 {S : MSUALG_1.ManySortedSign.{u}} {s1 s2 : TarskiSet.{u}}
    (hs1 : s1 ∈ S.carrier) (hs2 : s2 ∈ S.carrier) :
    TARSKI.pair s1 s2 ∈ TranslationRel S ↔
      ∃ o, o ∈ S.carrier' ∧ MSUALG_1.theResultSortOf S o = s2 ∧
        ∃ i, i ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) ∧
          FUNCT_1.apply (MSUALG_1.theArityOf S o) i = s1 := by
  unfold TranslationRel
  rw [mem_sepSet, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨fun h => h.2, fun h => ⟨ZFMISC_1.th87.mpr ⟨hs1, hs2⟩, h⟩⟩

/-- `MSUALG_6:7` (`Th7`): for `a ∈ Args(o, A)`, `i ∈ dom the_arity_of o` (or any `i`),
    and `x : Element of A, (the_arity_of o)/.i`, `a +* (i, x) ∈ Args(o, A)`. -/
theorem th7 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {o a i x : TarskiSet.{u}} (ho : o ∈ S.carrier') (ha : a ∈ MSUALG_1.Args o A)
    (hx : isElementOfAlg A (FUNCT_1.apply (MSUALG_1.theArityOf S o) i) x) :
    FUNCT_7.update a i x ∈ MSUALG_1.Args o A := by
  have ha_fun : FUNCT_1.isFunction a := th1 ho ha
  have ha2 := th2 ho ha
  rw [MSUALG_1.Args_eq ho]
  have hfcomp : FUNCT_1.isFunction (RELAT_1.comp (MSUALG_1.theArityOf S o) A.Sorts) :=
    FUNCT_1.comp_isFunction (MSUALG_3.arity_isFunction ho) A.sorts_ms.1
  have hdom_eq : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) A.Sorts) =
      RELAT_1.dom (MSUALG_1.theArityOf S o) := MSUALG_3.sorts_comp_arity_dom ho
  apply (CARD_3.th9 hfcomp (FUNCT_7.update_isFunction ha_fun)).mpr
  refine ⟨(FUNCT_7.th30 ha_fun).trans (ha2.1.trans hdom_eq.symm), ?_⟩
  intro n hn
  rw [hdom_eq] at hn
  rw [MSUALG_3.sorts_comp_arity_apply ho hn]
  by_cases hni : i = n
  · subst hni
    rw [FUNCT_7.th31 ha_fun (ha2.1.symm ▸ hn)]
    have hne : FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) i) ≠ (∅ : TarskiSet.{u}) :=
      fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ ha2.2 i hn)
    exact SUBSET_1.isElement_mem (not_isEmpty_of_ne hne) hx
  · rw [FUNCT_7.th32 ha_fun hni]
    exact ha2.2 n hn

/-- `MSUALG_6:8` (`Th8`): if `Args(o, A1) ≠ ∅` and `Args(o, A2) ≠ ∅`, `i ∈ dom the_arity_of o`,
    and `x : Element of A1, (the_arity_of o)/.i`, then `h.((the_arity_of o)/.i).x ∈ (the Sorts of A2).((the_arity_of o)/.i)`. -/
theorem th8 {S : MSUALG_1.ManySortedSign.{u}} {A1 A2 : MSUALG_1.MSAlgebra S}
    {h o i x : TarskiSet.{u}}
    (hf : MSUALG_3.isMSFunOf A1 A2 h) (ho : o ∈ S.carrier')
    (hne1 : MSUALG_1.Args o A1 ≠ (∅ : TarskiSet.{u}))
    (hne2 : MSUALG_1.Args o A2 ≠ (∅ : TarskiSet.{u}))
    (hi : i ∈ RELAT_1.dom (MSUALG_1.theArityOf S o))
    (hx : isElementOfAlg A1 (FUNCT_1.apply (MSUALG_1.theArityOf S o) i) x) :
    FUNCT_1.apply (FUNCT_1.apply h (FUNCT_1.apply (MSUALG_1.theArityOf S o) i)) x ∈
      FUNCT_1.apply A2.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) i) := by
  have hs := MSUALG_3.arity_apply_mem ho hi
  have hne1i := (th3 (A := A1) ho).mp hne1 i hi
  have hne2i := (th3 (A := A2) ho).mp hne2 i hi
  have hx_mem : x ∈ FUNCT_1.apply A1.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) i) :=
    SUBSET_1.isElement_mem (not_isEmpty_of_ne hne1i) hx
  exact FUNCT_2.th5 (hf.2 _ hs) hne2i hx_mem

/-- `MSUALG_6:9` (`Th9`): updating argument `a` at `i` with `x` commutes with `h#`. -/
theorem th9 {S : MSUALG_1.ManySortedSign.{u}} {A1 A2 : MSUALG_1.MSAlgebra S}
    {h o i a b f g1 g2 x : TarskiSet.{u}}
    (ho : o ∈ S.carrier') (hi : i ∈ RELAT_1.dom (MSUALG_1.theArityOf S o))
    (_hf : MSUALG_3.isMSFunOf A1 A2 h)
    (ha : a ∈ MSUALG_1.Args o A1) (_hha : MSUALG_3.msApp (S := S) o h a ∈ MSUALG_1.Args o A2)
    (hfa : f = a) (hg1 : g1 = MSUALG_3.msApp (S := S) o h a)
    (hg2 : g2 = MSUALG_3.msApp (S := S) o h b)
    (_hx : isElementOfAlg A1 (FUNCT_1.apply (MSUALG_1.theArityOf S o) i) x)
    (hb : b = FUNCT_7.update f i x) :
    FUNCT_1.apply g2 i = FUNCT_1.apply (FUNCT_1.apply h (FUNCT_1.apply (MSUALG_1.theArityOf S o) i)) x ∧
      MSUALG_3.msApp (S := S) o h b = FUNCT_7.update g1 i (FUNCT_1.apply g2 i) := by
  have hffun : FUNCT_1.isFunction f := hfa ▸ th1 ho ha
  have hdomf : RELAT_1.dom f = RELAT_1.dom (MSUALG_1.theArityOf S o) := hfa ▸ (th2 ho ha).1
  have hg1_fun : FUNCT_1.isFunction g1 := hg1 ▸ MSUALG_3.msApp_isFunction (S := S) o h a
  have hg2_fun : FUNCT_1.isFunction g2 := hg2 ▸ MSUALG_3.msApp_isFunction (S := S) o h b
  have hdomg1 : RELAT_1.dom g1 = RELAT_1.dom (MSUALG_1.theArityOf S o) :=
    hg1 ▸ MSUALG_3.msApp_dom (S := S) o h a
  have hdomg2 : RELAT_1.dom g2 = RELAT_1.dom (MSUALG_1.theArityOf S o) :=
    hg2 ▸ MSUALG_3.msApp_dom (S := S) o h b
  have hg2i : FUNCT_1.apply g2 i =
      FUNCT_1.apply (FUNCT_1.apply h (FUNCT_1.apply (MSUALG_1.theArityOf S o) i)) x := by
    rw [hg2, MSUALG_3.def6 hi, hb, FUNCT_7.th31 hffun (hdomf.symm ▸ hi)]
  refine ⟨hg2i, ?_⟩
  rw [← hg2]
  apply FUNCT_1.th2 hg2_fun (FUNCT_7.update_isFunction hg1_fun)
  · rw [FUNCT_7.th30 hg1_fun, hdomg1, hdomg2]
  · intro z hz
    rw [hdomg2] at hz
    by_cases hiz : i = z
    · subst hiz
      rw [FUNCT_7.th31 hg1_fun (hdomg1.symm ▸ hz)]
    · rw [FUNCT_7.th32 hg1_fun hiz, hg2, hg1, MSUALG_3.def6 hz, MSUALG_3.def6 hz,
          hb, FUNCT_7.th32 hffun hiz, hfa]

/-- `MSUALG_6:def 4` (`Def4`): `transl(o, i, a, A)`, the elementary translation obtained by
    fixing all arguments of `Den(o, A)` except position `i`. -/
noncomputable def transl {S : MSUALG_1.ManySortedSign.{u}}
    (o i a : TarskiSet.{u}) (A : MSUALG_1.MSAlgebra S) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda
    (FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) i))
    (fun x => FUNCT_1.apply (MSUALG_1.Den o A) (FUNCT_7.update a i x)))

theorem def4 {S : MSUALG_1.ManySortedSign.{u}} (o i a : TarskiSet.{u}) (A : MSUALG_1.MSAlgebra S) :
    FUNCT_1.isFunction (transl o i a A) ∧
    RELAT_1.dom (transl o i a A) = FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) i) ∧
    ∀ x, x ∈ FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) i) →
      FUNCT_1.apply (transl o i a A) x = FUNCT_1.apply (MSUALG_1.Den o A) (FUNCT_7.update a i x) :=
  Classical.choose_spec (FUNCT_1.sch_Lambda
    (FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) i))
    (fun x => FUNCT_1.apply (MSUALG_1.Den o A) (FUNCT_7.update a i x)))

/-- `MSUALG_6:10` (`Th10`): for a feasible algebra `A` and `a ∈ Args(o, A)`,
    `transl(o, i, a, A)` is a function from `(the Sorts of A).((the_arity_of o)/.i)`
    to `(the Sorts of A).(the_result_sort_of o)`. -/
theorem th10 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {o i a : TarskiSet.{u}} (ho : o ∈ S.carrier') (hfeas : isFeasible A)
    (ha : a ∈ MSUALG_1.Args o A) :
    FUNCT_2.isFunctionOf (transl o i a A)
      (FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) i))
      (FUNCT_1.apply A.Sorts (MSUALG_1.theResultSortOf S o)) := by
  have hspec := def4 o i a A
  have hArgs_ne : MSUALG_1.Args o A ≠ (∅ : TarskiSet.{u}) :=
    fun h0 => (XBOOLE_0.empty_iff a).mp (h0 ▸ ha)
  have hRes_ne : MSUALG_1.Result o A ≠ (∅ : TarskiSet.{u}) := hfeas o ho hArgs_ne
  refine FUNCT_2.functionOf_of hspec.1 hspec.2.1 ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hspec.1.2).mp hy
  rw [hspec.2.1] at hx
  rw [hspec.2.2 x hx, ← MSUALG_1.Result_eq hSne ho]
  exact FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf ho) hRes_ne (th7 ho ha (SUBSET_1.isElement_of hx))

/-- `MSUALG_6:def 5` (`Def5`): `f is_e.translation_of A, s1, s2`. -/
def isETranslation {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S)
    (s1 s2 f : TarskiSet.{u}) : Prop :=
  ∃ o, o ∈ S.carrier' ∧ MSUALG_1.theResultSortOf S o = s2 ∧
    ∃ i, i ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) ∧
      FUNCT_1.apply (MSUALG_1.theArityOf S o) i = s1 ∧
      ∃ a, FUNCT_1.isFunction a ∧ a ∈ MSUALG_1.Args o A ∧ f = transl o i a A

/-- `MSUALG_6:11` (`Th11`): an elementary translation on a feasible algebra is a function
    between non-empty sorts `(the Sorts of A).s1` and `(the Sorts of A).s2`. -/
theorem th11 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {s1 s2 f : TarskiSet.{u}} (hfeas : isFeasible A)
    (het : isETranslation A s1 s2 f) :
    FUNCT_2.isFunctionOf f (FUNCT_1.apply A.Sorts s1) (FUNCT_1.apply A.Sorts s2) ∧
      FUNCT_1.apply A.Sorts s1 ≠ (∅ : TarskiSet.{u}) ∧
      FUNCT_1.apply A.Sorts s2 ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨o, ho, hres, i, hi, har, a, _, ha, rfl⟩ := het
  have hArgs_ne : MSUALG_1.Args o A ≠ (∅ : TarskiSet.{u}) :=
    fun h0 => (XBOOLE_0.empty_iff a).mp (h0 ▸ ha)
  have hRes_ne : MSUALG_1.Result o A ≠ (∅ : TarskiSet.{u}) := hfeas o ho hArgs_ne
  refine ⟨?_, ?_, ?_⟩
  · rw [← har, ← hres]; exact th10 hSne ho hfeas ha
  · rw [← har]; exact (th3 ho).mp hArgs_ne i hi
  · rw [← hres, ← MSUALG_1.Result_eq hSne ho]; exact hRes_ne

/-- `MSUALG_6:12` (`Th12`): if `f is_e.translation_of A, s1, s2`, then `[s1, s2] ∈ TranslationRel S`. -/
theorem th12 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {s1 s2 f : TarskiSet.{u}} (hs1 : s1 ∈ S.carrier) (hs2 : s2 ∈ S.carrier)
    (het : isETranslation A s1 s2 f) :
    TARSKI.pair s1 s2 ∈ TranslationRel S := by
  obtain ⟨o, ho, hres, i, hi, har, _, _, _, _⟩ := het
  exact (def3 hs1 hs2).mpr ⟨o, ho, hres, i, hi, har⟩

/-- `MSUALG_6:13`: on a non-empty algebra, `[s1, s2] ∈ TranslationRel S` yields an elementary translation. -/
theorem th13 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {s1 s2 : TarskiSet.{u}} (hs1 : s1 ∈ S.carrier) (hs2 : s2 ∈ S.carrier)
    (hne : MSUALG_1.isNonEmpty A.toManySorted)
    (hrel : TARSKI.pair s1 s2 ∈ TranslationRel S) :
    ∃ f, FUNCT_1.isFunction f ∧ isETranslation A s1 s2 f := by
  obtain ⟨o, ho, hres, i, hi, har⟩ := (def3 hs1 hs2).mp hrel
  have hArgs_ne : MSUALG_1.Args o A ≠ (∅ : TarskiSet.{u}) := MSUALG_1.Args_nonEmpty hne ho
  obtain ⟨a, ha⟩ : ∃ a, a ∈ MSUALG_1.Args o A :=
    Classical.byContradiction fun h => hArgs_ne (TARSKI.extensionality fun x =>
      ⟨fun hx => absurd ⟨x, hx⟩ h, fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩)
  exact ⟨transl o i a A, (def4 o i a A).1, o, ho, hres, i, hi, har, a, th1 ho ha, ha, rfl⟩


/-- Inductive characterization of `Translation of A, s1, s2` (`MSUALG_6:def 6`, `Th14`–`Th20`, `TranslationInd`):
    a function `t : Function of (the Sorts of A).s1, (the Sorts of A).s2` obtained by composing
    a finite chain of elementary translations along a `RedSequence of TranslationRel S` from `s1` to `s2`. -/
inductive isTranslationChain {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S) :
    TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop where
  | refl (s : TarskiSet.{u}) (hs : s ∈ S.carrier) :
      isTranslationChain A s s (RELAT_1.id (FUNCT_1.apply A.Sorts s))
  | step {s1 s2 s3 t f : TarskiSet.{u}}
      (hs1 : s1 ∈ S.carrier) (hs2 : s2 ∈ S.carrier) (hs3 : s3 ∈ S.carrier)
      (ht : isTranslationChain A s1 s2 t)
      (hf : isETranslation A s2 s3 f) :
      isTranslationChain A s1 s3 (RELAT_1.comp t f)

/-- `MSUALG_6:def 6` (`Def6`): `mode Translation of A, s1, s2`. -/
def isTranslation {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S)
    (s1 s2 t : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf t (FUNCT_1.apply A.Sorts s1) (FUNCT_1.apply A.Sorts s2) ∧
    isTranslationChain A s1 s2 t

/-- Helper: every `isTranslationChain A s1 s2 t` on a feasible algebra is a `Function of A.s1, A.s2`
    and witnesses `TranslationRel S reduces s1, s2`. -/
theorem isTranslationChain_props {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hfeas : isFeasible A)
    {s1 s2 t : TarskiSet.{u}} (h : isTranslationChain A s1 s2 t) :
    FUNCT_2.isFunctionOf t (FUNCT_1.apply A.Sorts s1) (FUNCT_1.apply A.Sorts s2) ∧
      REWRITE1.reduces (TranslationRel S) s1 s2 := by
  induction h with
  | refl _ =>
    exact ⟨MSUALG_3.id_isFunctionOf (FUNCT_1.apply A.Sorts _), REWRITE1.th12 (TranslationRel S) _⟩
  | step hs1 hs2 hs3 _ht hf ih =>
    have hf11 := th11 hSne hfeas hf
    have hred23 : REWRITE1.reduces (TranslationRel S) _ _ :=
      REWRITE1.th15 (th12 hs2 hs3 hf)
    refine ⟨?_, REWRITE1.th16 ih.2 hred23⟩
    have ht_dom : RELAT_1.dom _ = FUNCT_1.apply A.Sorts _ :=
      FUNCT_2.functionOf_dom_eq' ih.1 (fun h0 => (hf11.2.1 h0).elim)
    have hf_dom : RELAT_1.dom _ = FUNCT_1.apply A.Sorts _ :=
      FUNCT_2.functionOf_dom_eq' hf11.1 (fun h0 => (hf11.2.2 h0).elim)
    refine FUNCT_2.functionOf_of
      (FUNCT_1.comp_isFunction (FUNCT_2.functionOf_isFunction ih.1) (FUNCT_2.functionOf_isFunction hf11.1))
      ?_ ?_
    · rw [← ht_dom]; apply RELAT_1.th27; rw [hf_dom]; exact FUNCT_2.functionOf_rng_sub ih.1
    · intro y hy
      rcases (RELAT_1.rng_iff _ y).mp hy with ⟨x, hxy⟩
      rcases (RELAT_1.def8 _ _ _ _).mp hxy with ⟨z, _, hzy⟩
      exact FUNCT_2.functionOf_rng_sub hf11.1 y ((RELAT_1.rng_iff _ y).mpr ⟨z, hzy⟩)

/-- `MSUALG_6:14` (`Th14`): composition along a chain of elementary translations is a function
    from `(the Sorts of A).s1` to `(the Sorts of A).s2` (and if non-empty, both sorts are non-empty). -/
theorem th14 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hfeas : isFeasible A)
    {s1 s2 t : TarskiSet.{u}} (h : isTranslationChain A s1 s2 t) :
    FUNCT_2.isFunctionOf t (FUNCT_1.apply A.Sorts s1) (FUNCT_1.apply A.Sorts s2) :=
  (isTranslationChain_props hSne hfeas h).1

/-- `MSUALG_6:15`: on a non-empty algebra, any chain of elementary translations is a `Translation`. -/
theorem th15 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {s1 s2 t : TarskiSet.{u}} (h : isTranslationChain A s1 s2 t) :
    isTranslation A s1 s2 t :=
  ⟨th14 hSne (nonEmpty_isFeasible hSne hne) h, h⟩

/-- `MSUALG_6:16` (`Th16`): `id ((the Sorts of A).s)` is a `Translation of A, s, s`. -/
theorem th16 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {s : TarskiSet.{u}} (hs : s ∈ S.carrier) :
    isTranslation A s s (RELAT_1.id (FUNCT_1.apply A.Sorts s)) :=
  ⟨MSUALG_3.id_isFunctionOf _, isTranslationChain.refl s hs⟩

/-- `MSUALG_6:17` (`Th17`): every elementary translation `f is_e.translation_of A, s1, s2`
    satisfies `TranslationRel S reduces s1, s2` and is a `Translation of A, s1, s2`. -/
theorem th17 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {s1 s2 f : TarskiSet.{u}} (hs1 : s1 ∈ S.carrier) (hs2 : s2 ∈ S.carrier)
    (hf : isETranslation A s1 s2 f) :
    REWRITE1.reduces (TranslationRel S) s1 s2 ∧ isTranslation A s1 s2 f := by
  have hfeas := nonEmpty_isFeasible hSne hne
  have hf11 := th11 hSne hfeas hf
  have hred : REWRITE1.reduces (TranslationRel S) s1 s2 := REWRITE1.th15 (th12 hs1 hs2 hf)
  have hdom : RELAT_1.dom f = FUNCT_1.apply A.Sorts s1 :=
    FUNCT_2.functionOf_dom_eq' hf11.1 (fun h0 => (hf11.2.2 h0).elim)
  have heq : RELAT_1.comp (RELAT_1.id (FUNCT_1.apply A.Sorts s1)) f = f := by
    rw [← hdom]; exact RELAT_1.th51 (FUNCT_2.functionOf_isFunction hf11.1).1 (TARSKI.subset_refl _)
  refine ⟨hred, hf11.1, heq ▸ isTranslationChain.step hs1 hs1 hs2 (isTranslationChain.refl s1 hs1) hf⟩

/-- Helper: transitivity of `isTranslationChain`. -/
private theorem isTranslationChain_comp {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hfeas : isFeasible A)
    {s1 s2 s3 t1 t2 : TarskiSet.{u}}
    (ht1 : isTranslationChain A s1 s2 t1) (ht2 : isTranslationChain A s2 s3 t2) :
    isTranslationChain A s1 s3 (RELAT_1.comp t1 t2) := by
  induction ht2 with
  | refl _ =>
    have ht1f := (isTranslationChain_props hSne hfeas ht1).1
    have hrng : RELAT_1.rng t1 ⊆ FUNCT_1.apply A.Sorts s2 := FUNCT_2.functionOf_rng_sub ht1f
    have heq : RELAT_1.comp t1 (RELAT_1.id (FUNCT_1.apply A.Sorts s2)) = t1 := by
      apply TARSKI.extensionality; intro p
      constructor
      · intro hp
        obtain ⟨x, y, rfl⟩ := (RELAT_1.def1 _).mp (RELAT_1.comp_isRelation _ _) p hp
        obtain ⟨z, hxz, hzy⟩ := (RELAT_1.def8 _ _ x y).mp hp
        have hze := (RELAT_1.def10 _ z y).mp hzy
        exact hze.2 ▸ hxz
      · intro hp
        obtain ⟨x, y, rfl⟩ := (RELAT_1.def1 _).mp (FUNCT_2.functionOf_isFunction ht1f).1 p hp
        apply (RELAT_1.def8 _ _ x y).mpr
        refine ⟨y, hp, (RELAT_1.def10 _ y y).mpr ⟨hrng y ((RELAT_1.rng_iff _ y).mpr ⟨x, hp⟩), rfl⟩⟩
    rw [heq]; exact ht1
  | step hs2 hs2' hs3' _ht2' hf ih =>
    rw [← RELAT_1.th36]
    have hs1 : s1 ∈ S.carrier := by
      cases ht1 with
      | refl hs => exact hs
      | step hs _ _ _ _ => exact hs
    exact isTranslationChain.step hs1 hs2' hs3' ih hf

/-- `MSUALG_6:18` (`Th18`): composition of translations `t2 * t1` is a `Translation of A, s1, s3`. -/
theorem th18 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {s1 s2 s3 t1 t2 : TarskiSet.{u}}
    (ht1 : isTranslation A s1 s2 t1) (ht2 : isTranslation A s2 s3 t2) :
    isTranslation A s1 s3 (RELAT_1.comp t1 t2) :=
  th15 hSne hne (isTranslationChain_comp hSne (nonEmpty_isFeasible hSne hne) ht1.2 ht2.2)

/-- `MSUALG_6:19` (`Th19`): composing a translation with an elementary translation on the left gives a translation. -/
theorem th19 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {s1 s2 s3 t f : TarskiSet.{u}} (hs2 : s2 ∈ S.carrier) (hs3 : s3 ∈ S.carrier)
    (ht : isTranslation A s1 s2 t) (hf : isETranslation A s2 s3 f) :
    isTranslation A s1 s3 (RELAT_1.comp t f) :=
  th18 hSne hne ht (th17 hSne hne hs2 hs3 hf).2

/-- `MSUALG_6:20`: composing an elementary translation with a translation on the right gives a translation. -/
theorem th20 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {s1 s2 s3 f t : TarskiSet.{u}} (hs1 : s1 ∈ S.carrier) (hs2 : s2 ∈ S.carrier)
    (hf : isETranslation A s1 s2 f) (ht : isTranslation A s2 s3 t) :
    isTranslation A s1 s3 (RELAT_1.comp f t) :=
  th18 hSne hne (th17 hSne hne hs1 hs2 hf).2 ht

/-- Scheme `TranslationInd` (`MSUALG_6:sch 1`): induction on translations. -/
theorem sch_TranslationInd {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop}
    (hbase : ∀ s, s ∈ S.carrier → P (RELAT_1.id (FUNCT_1.apply A.Sorts s)) s s)
    (hstep : ∀ s1 s2 s3, s1 ∈ S.carrier → s2 ∈ S.carrier → s3 ∈ S.carrier →
      REWRITE1.reduces (TranslationRel S) s1 s2 →
      ∀ t, isTranslation A s1 s2 t → P t s1 s2 →
      ∀ f, isETranslation A s2 s3 f → P (RELAT_1.comp t f) s1 s3) :
    ∀ s1 s2 t, isTranslation A s1 s2 t → P t s1 s2 := by
  intro s1 s2 t ht
  have hfeas := nonEmpty_isFeasible hSne hne
  induction ht.2 with
  | refl hs => exact hbase _ hs
  | step hs1 hs2 hs3 htc hf ih =>
    have hprops := isTranslationChain_props hSne hfeas htc
    exact hstep _ _ _ hs1 hs2 hs3 hprops.2 _ ⟨hprops.1, htc⟩ (ih ⟨hprops.1, htc⟩) _ hf

/-- `MSUALG_6:21` (`Th21`): homomorphisms commute with `transl(o, i, a, A1)`. -/
theorem th21 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A1 A2 : MSUALG_1.MSAlgebra S}
    (hne1 : MSUALG_1.isNonEmpty A1.toManySorted) (hne2 : MSUALG_1.isNonEmpty A2.toManySorted)
    {h o i a : TarskiSet.{u}}
    (hf : MSUALG_3.isMSFunOf A1 A2 h) (hhom : MSUALG_3.isHomomorphism A1 A2 h)
    (ho : o ∈ S.carrier') (hi : i ∈ RELAT_1.dom (MSUALG_1.theArityOf S o))
    (ha : a ∈ MSUALG_1.Args o A1) :
    RELAT_1.comp (transl o i a A1) (FUNCT_1.apply h (MSUALG_1.theResultSortOf S o)) =
      RELAT_1.comp (FUNCT_1.apply h (FUNCT_1.apply (MSUALG_1.theArityOf S o) i))
        (transl o i (MSUALG_3.msApp (S := S) o h a) A2) := by
  have hs1 : FUNCT_1.apply (MSUALG_1.theArityOf S o) i ∈ S.carrier := MSUALG_3.arity_apply_mem ho hi
  have hs2 : MSUALG_1.theResultSortOf S o ∈ S.carrier := MSUALG_1.theResultSortOf_mem hSne ho
  have hArgs1_ne : MSUALG_1.Args o A1 ≠ (∅ : TarskiSet.{u}) := MSUALG_1.Args_nonEmpty hne1 ho
  have hArgs2_ne : MSUALG_1.Args o A2 ≠ (∅ : TarskiSet.{u}) := MSUALG_1.Args_nonEmpty hne2 ho
  have hha : MSUALG_3.msApp (S := S) o h a ∈ MSUALG_1.Args o A2 :=
    msApp_mem_Args_of_ne hf ho ha hArgs2_ne
  have ht1 := th10 (i := i) hSne ho (nonEmpty_isFeasible hSne hne1) ha
  have ht2 := th10 (i := i) hSne ho (nonEmpty_isFeasible hSne hne2) hha
  have hh1 := hf.2 _ hs1
  have hh2 := hf.2 _ hs2
  have hs1_ne2 : FUNCT_1.apply A2.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) i) ≠ (∅ : TarskiSet.{u}) :=
    (th3 (A := A2) ho).mp hArgs2_ne i hi
  have hs2_ne1 : FUNCT_1.apply A1.Sorts (MSUALG_1.theResultSortOf S o) ≠ (∅ : TarskiSet.{u}) :=
    MSUALG_1.Result_eq hSne ho ▸ MSUALG_1.Result_nonEmpty hSne hne1 ho
  have hs2_ne2 : FUNCT_1.apply A2.Sorts (MSUALG_1.theResultSortOf S o) ≠ (∅ : TarskiSet.{u}) :=
    MSUALG_1.Result_eq hSne ho ▸ MSUALG_1.Result_nonEmpty hSne hne2 ho
  have hdom_t1 : RELAT_1.dom (transl o i a A1) =
      FUNCT_1.apply A1.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) i) := (def4 o i a A1).2.1
  have hdom_t2 : RELAT_1.dom (transl o i (MSUALG_3.msApp (S := S) o h a) A2) =
      FUNCT_1.apply A2.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) i) := (def4 o i _ A2).2.1
  have hdom_h1 : RELAT_1.dom (FUNCT_1.apply h (FUNCT_1.apply (MSUALG_1.theArityOf S o) i)) =
      FUNCT_1.apply A1.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) i) :=
    FUNCT_2.functionOf_dom_eq' hh1 (fun h0 => (hs1_ne2 h0).elim)
  have hdom_h2 : RELAT_1.dom (FUNCT_1.apply h (MSUALG_1.theResultSortOf S o)) =
      FUNCT_1.apply A1.Sorts (MSUALG_1.theResultSortOf S o) :=
    FUNCT_2.functionOf_dom_eq' hh2 (fun h0 => (hs2_ne2 h0).elim)
  have hdomL : RELAT_1.dom (RELAT_1.comp (transl o i a A1) (FUNCT_1.apply h (MSUALG_1.theResultSortOf S o))) =
      FUNCT_1.apply A1.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) i) := by
    rw [← hdom_t1]; apply RELAT_1.th27; rw [hdom_h2]; exact FUNCT_2.functionOf_rng_sub ht1
  have hdomR : RELAT_1.dom (RELAT_1.comp (FUNCT_1.apply h (FUNCT_1.apply (MSUALG_1.theArityOf S o) i))
      (transl o i (MSUALG_3.msApp (S := S) o h a) A2)) =
      FUNCT_1.apply A1.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) i) := by
    rw [← hdom_h1]; apply RELAT_1.th27; rw [hdom_t2]; exact FUNCT_2.functionOf_rng_sub hh1
  apply FUNCT_1.th2
    (FUNCT_1.comp_isFunction (def4 o i a A1).1 (FUNCT_2.functionOf_isFunction hh2))
    (FUNCT_1.comp_isFunction (FUNCT_2.functionOf_isFunction hh1) (def4 o i _ A2).1)
    (hdomL.trans hdomR.symm)
  intro x hx
  rw [hdomL] at hx
  rw [FUNCT_1.th13 (def4 o i a A1).1.2 (FUNCT_2.functionOf_isFunction hh2).2 (hdom_t1.symm ▸ hx),
      FUNCT_1.th13 (FUNCT_2.functionOf_isFunction hh1).2 (def4 o i _ A2).1.2 (hdom_h1.symm ▸ hx),
      (def4 o i a A1).2.2 x hx]
  have hhx : FUNCT_1.apply (FUNCT_1.apply h (FUNCT_1.apply (MSUALG_1.theArityOf S o) i)) x ∈
      FUNCT_1.apply A2.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) i) :=
    th8 hf ho hArgs1_ne hArgs2_ne hi (SUBSET_1.isElement_of hx)
  rw [(def4 o i _ A2).2.2 _ hhx]
  let b := FUNCT_7.update a i x
  have hb : b ∈ MSUALG_1.Args o A1 := th7 ho ha (SUBSET_1.isElement_of hx)
  have hhom_b := hhom o ho hArgs1_ne b hb
  rw [MSUALG_3.hashApp_eq_msApp hSne ho hf hb hArgs1_ne hArgs2_ne] at hhom_b
  rw [hhom_b]
  have h9 := th9 ho hi hf ha hha rfl rfl rfl (SUBSET_1.isElement_of hx) (rfl : b = FUNCT_7.update a i x)
  rw [h9.2, h9.1]

/-- `MSUALG_6:22`: endomorphisms commute with `transl(o, i, a, A)`. -/
theorem th22 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {h o i a : TarskiSet.{u}} (he : isEndomorphism A h)
    (ho : o ∈ S.carrier') (hi : i ∈ RELAT_1.dom (MSUALG_1.theArityOf S o))
    (ha : a ∈ MSUALG_1.Args o A) :
    RELAT_1.comp (transl o i a A) (FUNCT_1.apply h (MSUALG_1.theResultSortOf S o)) =
      RELAT_1.comp (FUNCT_1.apply h (FUNCT_1.apply (MSUALG_1.theArityOf S o) i))
        (transl o i (MSUALG_3.msApp (S := S) o h a) A) :=
  th21 hSne hne hne he.1 he.2 ho hi ha

/-- `MSUALG_6:23` (`Th23`): homomorphisms push elementary translations forward to elementary translations. -/
theorem th23 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A1 A2 : MSUALG_1.MSAlgebra S}
    (hne1 : MSUALG_1.isNonEmpty A1.toManySorted) (hne2 : MSUALG_1.isNonEmpty A2.toManySorted)
    {h s1 s2 t : TarskiSet.{u}}
    (hf : MSUALG_3.isMSFunOf A1 A2 h) (hhom : MSUALG_3.isHomomorphism A1 A2 h)
    (het : isETranslation A1 s1 s2 t) :
    ∃ T, FUNCT_2.isFunctionOf T (FUNCT_1.apply A2.Sorts s1) (FUNCT_1.apply A2.Sorts s2) ∧
      isETranslation A2 s1 s2 T ∧
      RELAT_1.comp (FUNCT_1.apply h s1) T = RELAT_1.comp t (FUNCT_1.apply h s2) := by
  obtain ⟨o, ho, hres, i, hi, har, a, _, ha, rfl⟩ := het
  have hArgs2_ne : MSUALG_1.Args o A2 ≠ (∅ : TarskiSet.{u}) := MSUALG_1.Args_nonEmpty hne2 ho
  have hha : MSUALG_3.msApp (S := S) o h a ∈ MSUALG_1.Args o A2 :=
    msApp_mem_Args_of_ne hf ho ha hArgs2_ne
  refine ⟨transl o i (MSUALG_3.msApp (S := S) o h a) A2, ?_, ?_, ?_⟩
  · rw [← har, ← hres]; exact th10 hSne ho (nonEmpty_isFeasible hSne hne2) hha
  · exact ⟨o, ho, hres, i, hi, har, MSUALG_3.msApp (S := S) o h a,
      MSUALG_3.msApp_isFunction (S := S) o h a, hha, rfl⟩
  · rw [← har, ← hres]; exact (th21 hSne hne1 hne2 hf hhom ho hi ha).symm

/-- `MSUALG_6:24`: endomorphisms push elementary translations forward to elementary translations. -/
theorem th24 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {h s1 s2 t : TarskiSet.{u}} (he : isEndomorphism A h)
    (het : isETranslation A s1 s2 t) :
    ∃ T, FUNCT_2.isFunctionOf T (FUNCT_1.apply A.Sorts s1) (FUNCT_1.apply A.Sorts s2) ∧
      isETranslation A s1 s2 T ∧
      RELAT_1.comp (FUNCT_1.apply h s1) T = RELAT_1.comp t (FUNCT_1.apply h s2) :=
  th23 hSne hne hne he.1 he.2 het

/-- `MSUALG_6:25` (`Th25`): homomorphisms push translations forward to translations. -/
theorem th25 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A1 A2 : MSUALG_1.MSAlgebra S}
    (hne1 : MSUALG_1.isNonEmpty A1.toManySorted) (hne2 : MSUALG_1.isNonEmpty A2.toManySorted)
    {h s1 s2 t : TarskiSet.{u}}
    (hf : MSUALG_3.isMSFunOf A1 A2 h) (hhom : MSUALG_3.isHomomorphism A1 A2 h)
    (ht : isTranslation A1 s1 s2 t) :
    ∃ T, isTranslation A2 s1 s2 T ∧
      RELAT_1.comp (FUNCT_1.apply h s1) T = RELAT_1.comp t (FUNCT_1.apply h s2) := by
  have hP : ∀ u v g, isTranslation A1 u v g →
      ∃ T, isTranslation A2 u v T ∧
        RELAT_1.comp (FUNCT_1.apply h u) T = RELAT_1.comp g (FUNCT_1.apply h v) := by
    refine sch_TranslationInd hSne hne1
      (P := fun g u v => ∃ T, isTranslation A2 u v T ∧
        RELAT_1.comp (FUNCT_1.apply h u) T = RELAT_1.comp g (FUNCT_1.apply h v)) ?_ ?_
    · intro s hs
      refine ⟨RELAT_1.id (FUNCT_1.apply A2.Sorts s), th16 hs, ?_⟩
      have hhs := hf.2 s hs
      have hne2s : FUNCT_1.apply A2.Sorts s ≠ (∅ : TarskiSet.{u}) :=
        sort_nonEmpty hne2 hs
      have hdom : RELAT_1.dom (FUNCT_1.apply h s) = FUNCT_1.apply A1.Sorts s :=
        FUNCT_2.functionOf_dom_eq' hhs (fun h0 => (hne2s h0).elim)
      have hrng : RELAT_1.rng (FUNCT_1.apply h s) ⊆ FUNCT_1.apply A2.Sorts s :=
        FUNCT_2.functionOf_rng_sub hhs
      have hL : RELAT_1.comp (FUNCT_1.apply h s) (RELAT_1.id (FUNCT_1.apply A2.Sorts s)) =
          FUNCT_1.apply h s := by
        apply TARSKI.extensionality; intro p
        constructor
        · intro hp
          obtain ⟨x, y, rfl⟩ := (RELAT_1.def1 _).mp (RELAT_1.comp_isRelation _ _) p hp
          obtain ⟨z, hxz, hzy⟩ := (RELAT_1.def8 _ _ x y).mp hp
          exact ((RELAT_1.def10 _ z y).mp hzy).2 ▸ hxz
        · intro hp
          obtain ⟨x, y, rfl⟩ := (RELAT_1.def1 _).mp (FUNCT_2.functionOf_isFunction hhs).1 p hp
          exact (RELAT_1.def8 _ _ x y).mpr ⟨y, hp,
            (RELAT_1.def10 _ y y).mpr ⟨hrng y ((RELAT_1.rng_iff _ y).mpr ⟨x, hp⟩), rfl⟩⟩
      have hR : RELAT_1.comp (RELAT_1.id (FUNCT_1.apply A1.Sorts s)) (FUNCT_1.apply h s) =
          FUNCT_1.apply h s := by
        rw [← hdom]; exact RELAT_1.th51 (FUNCT_2.functionOf_isFunction hhs).1 (TARSKI.subset_refl _)
      rw [hL, hR]
    · intro u v w _hu hv hw _hred g _hg ⟨T1, hT1, heq1⟩ f hf_et
      obtain ⟨T2, _, hT2_et, heq2⟩ := th23 hSne hne1 hne2 hf hhom hf_et
      refine ⟨RELAT_1.comp T1 T2, th19 hSne hne2 hv hw hT1 hT2_et, ?_⟩
      rw [← RELAT_1.th36, heq1, RELAT_1.th36, heq2, ← RELAT_1.th36]
  exact hP s1 s2 t ht

/-- `MSUALG_6:26` (`Th26`): endomorphisms push translations forward to translations. -/
theorem th26 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {h s1 s2 t : TarskiSet.{u}} (he : isEndomorphism A h)
    (ht : isTranslation A s1 s2 t) :
    ∃ T, isTranslation A s1 s2 T ∧
      RELAT_1.comp (FUNCT_1.apply h s1) T = RELAT_1.comp t (FUNCT_1.apply h s2) :=
  th25 hSne hne hne he.1 he.2 ht


/-! ## Compatibility, invariantness, and stability -/

/-- `MSUALG_6:def 7` (`Def7`): `R is compatible`. -/
def isCompatible {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S)
    (R : TarskiSet.{u}) : Prop :=
  ∀ o, o ∈ S.carrier' →
    ∀ a b, FUNCT_1.isFunction a → FUNCT_1.isFunction b →
      a ∈ MSUALG_1.Args o A → b ∈ MSUALG_1.Args o A →
      (∀ n, n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) →
        TARSKI.pair (FUNCT_1.apply a n) (FUNCT_1.apply b n) ∈
          FUNCT_1.apply R (FUNCT_1.apply (MSUALG_1.theArityOf S o) n)) →
      TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) a) (FUNCT_1.apply (MSUALG_1.Den o A) b) ∈
        FUNCT_1.apply R (MSUALG_1.theResultSortOf S o)

/-- `MSUALG_6:def 8` (`Def8`): `R is invariant`. -/
def isInvariant {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S)
    (R : TarskiSet.{u}) : Prop :=
  ∀ s1 s2, s1 ∈ S.carrier → s2 ∈ S.carrier →
    ∀ t, FUNCT_1.isFunction t → isETranslation A s1 s2 t →
      ∀ a b, TARSKI.pair a b ∈ FUNCT_1.apply R s1 →
        TARSKI.pair (FUNCT_1.apply t a) (FUNCT_1.apply t b) ∈ FUNCT_1.apply R s2

/-- `MSUALG_6:def 9` (`Def9`): `R is stable`. -/
def isStable {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S)
    (R : TarskiSet.{u}) : Prop :=
  ∀ h, isEndomorphism A h →
    ∀ s, s ∈ S.carrier →
      ∀ a b, TARSKI.pair a b ∈ FUNCT_1.apply R s →
        TARSKI.pair (FUNCT_1.apply (FUNCT_1.apply h s) a) (FUNCT_1.apply (FUNCT_1.apply h s) b) ∈
          FUNCT_1.apply R s

/-- `MSUALG_6:27`: an `MSEquivalence-like ManySortedRelation of A` is compatible iff it is an `MSCongruence of A`. -/
theorem th27 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S} {R : TarskiSet.{u}}
    (heq : MSUALG_4.isMSEquivalenceLike A R) :
    isCompatible A R ↔ MSUALG_4.isMSCongruence A R := by
  constructor
  · intro hcomp
    refine ⟨heq, fun o a b ho ha hb hall => ?_⟩
    exact hcomp o ho a b (th1 ho ha) (th1 ho hb) ha hb hall
  · intro hcong o ho a b _ _ ha hb hall
    exact hcong.2 o a b ho ha hb hall

/-- `MSUALG_6:28` (`Th28`): `R` is invariant iff it is preserved by all translations. -/
theorem th28 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {R : TarskiSet.{u}} (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R) :
    isInvariant A R ↔
      ∀ s1 s2, s1 ∈ S.carrier → s2 ∈ S.carrier →
        ∀ f, isTranslation A s1 s2 f →
          ∀ a b, TARSKI.pair a b ∈ FUNCT_1.apply R s1 →
            TARSKI.pair (FUNCT_1.apply f a) (FUNCT_1.apply f b) ∈ FUNCT_1.apply R s2 := by
  constructor
  · intro hinv s1 s2 hs1 hs2 f hf
    have hP : ∀ u v g, isTranslation A u v g →
        ∀ a b, TARSKI.pair a b ∈ FUNCT_1.apply R u →
          TARSKI.pair (FUNCT_1.apply g a) (FUNCT_1.apply g b) ∈ FUNCT_1.apply R v := by
      refine sch_TranslationInd hSne hne
        (P := fun g u v => ∀ a b, TARSKI.pair a b ∈ FUNCT_1.apply R u →
          TARSKI.pair (FUNCT_1.apply g a) (FUNCT_1.apply g b) ∈ FUNCT_1.apply R v) ?_ ?_
      · intro s hs a b hab
        have hsub := hR.2 s hs
        have hpair := (ZFMISC_1.th87).mp (hsub _ hab)
        rw [FUNCT_1.th18 hpair.1, FUNCT_1.th18 hpair.2]
        exact hab
      · intro u v w hu hv hw _hred g hg ih t ht a b hab
        have hpair := (ZFMISC_1.th87).mp (hR.2 u hu _ hab)
        have hnev : FUNCT_1.apply A.Sorts v ≠ (∅ : TarskiSet.{u}) :=
          sort_nonEmpty hne hv
        have hgdom : RELAT_1.dom g = FUNCT_1.apply A.Sorts u :=
          FUNCT_2.functionOf_dom_eq' hg.1 (fun h0 => (hnev h0).elim)
        have ht11 := th11 hSne (nonEmpty_isFeasible hSne hne) ht
        rw [FUNCT_1.th13 (FUNCT_2.functionOf_isFunction hg.1).2 (FUNCT_2.functionOf_isFunction ht11.1).2 (hgdom.symm ▸ hpair.1),
            FUNCT_1.th13 (FUNCT_2.functionOf_isFunction hg.1).2 (FUNCT_2.functionOf_isFunction ht11.1).2 (hgdom.symm ▸ hpair.2)]
        exact hinv v w hv hw t (FUNCT_2.functionOf_isFunction ht11.1) ht _ _ (ih a b hab)
    exact hP s1 s2 f hf
  · intro hall s1 s2 hs1 hs2 t _ ht a b hab
    exact hall s1 s2 hs1 hs2 t (th17 hSne hne hs1 hs2 ht).2 a b hab

/-- Registration: `invariant → compatible` for `MSEquivalence-like ManySortedRelation of A`. -/
theorem invariant_isCompatible {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {R : TarskiSet.{u}}
    (heq : MSUALG_4.isMSEquivalenceLike A R) (hinv : isInvariant A R) :
    isCompatible A R := by
  intro o ho a b ha_fun hb_fun ha hb hall
  have hAr_fs : FINSEQ_1.isFinSequence (MSUALG_1.theArityOf S o) :=
    ((FINSEQ_1.def11 S.carrier (MSUALG_1.theArityOf S o)).mp (MSUALG_1.theArityOf_mem ho)).1
  have hlen_nat : ORDINAL1.isNatural (FINSEQ_1.len (MSUALG_1.theArityOf S o)) :=
    FINSEQ_1.len_isNatural hAr_fs
  have hs_res : MSUALG_1.theResultSortOf S o ∈ S.carrier := MSUALG_1.theResultSortOf_mem hSne ho
  have heq_res := heq.2 (MSUALG_1.theResultSortOf S o) hs_res
  have hstep : ∀ k, k ∈ ORDINAL1.omega →
      ∃ c, FUNCT_1.isFunction c ∧ c ∈ MSUALG_1.Args o A ∧
        (∀ m, m ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) →
          (XXREAL_0.le m k → FUNCT_1.apply c m = FUNCT_1.apply b m) ∧
          (¬ XXREAL_0.le m k → FUNCT_1.apply c m = FUNCT_1.apply a m)) ∧
        TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) a) (FUNCT_1.apply (MSUALG_1.Den o A) c) ∈
          FUNCT_1.apply R (MSUALG_1.theResultSortOf S o) := by
    apply NAT_1.sch_Ind
    · refine ⟨a, ha_fun, ha, fun m hm => ⟨fun hle => ?_, fun _ => rfl⟩, ?_⟩
      · have hseg : m ∈ FINSEQ_1.Seg (FINSEQ_1.len (MSUALG_1.theArityOf S o)) := (FINSEQ_1.def3 hAr_fs).symm ▸ hm
        have hm_nat : ORDINAL1.isNatural m := seg_mem_isNatural hseg
        have h1m : XXREAL_0.le FUNCT_3.one m := ((FINSEQ_1.th1 hm_nat).mp hseg).1
        have h10 : XXREAL_0.le FUNCT_3.one (∅ : TarskiSet.{u}) :=
          XXREAL_0.th2 (nat_isExtReal one_isNatural) (nat_isExtReal hm_nat)
            (nat_isExtReal zero_isNatural) h1m hle
        exact False.elim (zero_lt_one.2 (XXREAL_0.th1 (nat_isExtReal zero_isNatural)
          (nat_isExtReal one_isNatural) zero_lt_one.1 h10))
      · have hRes_ne : MSUALG_1.Result o A ≠ (∅ : TarskiSet.{u}) := MSUALG_1.Result_nonEmpty hSne hne ho
        have hden_mem : FUNCT_1.apply (MSUALG_1.Den o A) a ∈ FUNCT_1.apply A.Sorts (MSUALG_1.theResultSortOf S o) := by
          rw [← MSUALG_1.Result_eq hSne ho]
          exact FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf ho) hRes_ne ha
        exact eqrel_refl heq_res hden_mem
    · intro k hk ⟨c, hc_fun, hc, hcm, hpair_ac⟩
      let k1 := XCMPLX_0.add k FUNCT_3.one
      have hk1_nat : ORDINAL1.isNatural k1 := NAT_1.add_isNatural hk one_isNatural
      have hlt_k : XXREAL_0.lt k k1 := XREAL_1.th29 (nat_isReal one_isNatural) (nat_isReal hk) zero_lt_one
      have hnot_le_k : ¬ XXREAL_0.le k1 k := fun hle =>
        hlt_k.2 (XXREAL_0.th1 (nat_isExtReal hk) (nat_isExtReal hk1_nat) hlt_k.1 hle)
      by_cases hk1_dom : k1 ∈ RELAT_1.dom (MSUALG_1.theArityOf S o)
      · let c' := FUNCT_7.update c k1 (FUNCT_1.apply b k1)
        have hbk_mem : FUNCT_1.apply b k1 ∈ FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) k1) :=
          (th2 ho hb).2 k1 hk1_dom
        have hc'_mem : c' ∈ MSUALG_1.Args o A := th7 ho hc (SUBSET_1.isElement_of hbk_mem)
        have hc'_fun : FUNCT_1.isFunction c' := FUNCT_7.update_isFunction hc_fun
        have hck_eq : FUNCT_1.apply c k1 = FUNCT_1.apply a k1 := (hcm k1 hk1_dom).2 hnot_le_k
        have hdom_c : RELAT_1.dom c = RELAT_1.dom (MSUALG_1.theArityOf S o) := (th2 ho hc).1
        have hupd_c : FUNCT_7.update c k1 (FUNCT_1.apply a k1) = c := by
          apply FUNCT_1.th2 (FUNCT_7.update_isFunction hc_fun) hc_fun (FUNCT_7.th30 hc_fun)
          intro z hz
          rw [FUNCT_7.th30 hc_fun] at hz
          by_cases hkz : k1 = z
          · subst hkz; rw [FUNCT_7.th31 hc_fun hz, hck_eq]
          · rw [FUNCT_7.th32 hc_fun hkz]
        have hs1 : FUNCT_1.apply (MSUALG_1.theArityOf S o) k1 ∈ S.carrier := MSUALG_3.arity_apply_mem ho hk1_dom
        have ht_et : isETranslation A (FUNCT_1.apply (MSUALG_1.theArityOf S o) k1)
            (MSUALG_1.theResultSortOf S o) (transl o k1 c A) :=
          ⟨o, ho, rfl, k1, hk1_dom, rfl, c, hc_fun, hc, rfl⟩
        have hinv_k := hinv _ _ hs1 hs_res (transl o k1 c A) (def4 o k1 c A).1 ht_et
          (FUNCT_1.apply a k1) (FUNCT_1.apply b k1) (hall k1 hk1_dom)
        rw [(def4 o k1 c A).2.2 _ ((th2 ho ha).2 k1 hk1_dom),
            (def4 o k1 c A).2.2 _ hbk_mem, hupd_c] at hinv_k
        have hpair_ac' : TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) a) (FUNCT_1.apply (MSUALG_1.Den o A) c') ∈
            FUNCT_1.apply R (MSUALG_1.theResultSortOf S o) :=
          eqrel_trans heq_res hpair_ac hinv_k
        refine ⟨c', hc'_fun, hc'_mem, fun m hm => ⟨fun hms => ?_, fun hmns => ?_⟩, hpair_ac'⟩
        · have hm_nat : ORDINAL1.isNatural m := seg_mem_isNatural ((FINSEQ_1.def3 hAr_fs).symm ▸ hm)
          rcases NAT_1.th8 hm_nat hk hms with hmk | rfl
          · have hkm : k1 ≠ m := fun h => hnot_le_k (h ▸ hmk)
            rw [FUNCT_7.th32 hc_fun hkm]; exact (hcm m hm).1 hmk
          · rw [FUNCT_7.th31 hc_fun (hdom_c.symm ▸ hm)]
        · have hkm : k1 ≠ m := fun h => hmns (h ▸ XXREAL_0.le_refl (nat_isExtReal hk1_nat))
          have hmnk : ¬ XXREAL_0.le m k := fun h =>
            hmns (XXREAL_0.th2 (nat_isExtReal (seg_mem_isNatural ((FINSEQ_1.def3 hAr_fs).symm ▸ hm)))
              (nat_isExtReal hk) (nat_isExtReal hk1_nat) h hlt_k.1)
          rw [FUNCT_7.th32 hc_fun hkm]; exact (hcm m hm).2 hmnk
      · refine ⟨c, hc_fun, hc, fun m hm => ⟨fun hms => ?_, fun hmns => ?_⟩, hpair_ac⟩
        · have hm_nat : ORDINAL1.isNatural m := seg_mem_isNatural ((FINSEQ_1.def3 hAr_fs).symm ▸ hm)
          rcases NAT_1.th8 hm_nat hk hms with hmk | rfl
          · exact (hcm m hm).1 hmk
          · exact absurd hm hk1_dom
        · exact (hcm m hm).2 (fun h =>
            hmns (XXREAL_0.th2 (nat_isExtReal (seg_mem_isNatural ((FINSEQ_1.def3 hAr_fs).symm ▸ hm)))
              (nat_isExtReal hk) (nat_isExtReal hk1_nat) h hlt_k.1))
  obtain ⟨c, hc_fun, hc, hcm, hpair_ac⟩ := hstep (FINSEQ_1.len (MSUALG_1.theArityOf S o))
    ((ORDINAL1.def12 _).mp hlen_nat)
  have hcb : c = b := by
    apply FUNCT_1.th2 hc_fun hb_fun ((th2 ho hc).1.trans (th2 ho hb).1.symm)
    intro m hm
    rw [(th2 ho hc).1] at hm
    have hseg : m ∈ FINSEQ_1.Seg (FINSEQ_1.len (MSUALG_1.theArityOf S o)) := (FINSEQ_1.def3 hAr_fs).symm ▸ hm
    have hm_nat : ORDINAL1.isNatural m := seg_mem_isNatural hseg
    exact (hcm m hm).1 ((FINSEQ_1.th1 hm_nat).mp hseg).2
  rwa [hcb] at hpair_ac

/-- Registration: `compatible → invariant` for `MSEquivalence-like ManySortedRelation of A`. -/
theorem compatible_isInvariant {S : MSUALG_1.ManySortedSign.{u}}
    {A : MSUALG_1.MSAlgebra S} {R : TarskiSet.{u}}
    (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R)
    (heq : MSUALG_4.isMSEquivalenceLike A R) (hcomp : isCompatible A R) :
    isInvariant A R := by
  intro s1 s2 hs1 _ t _ ht a b hab
  obtain ⟨o, ho, hres, i, hi, har, c, hc_fun, hc, rfl⟩ := ht
  have hdom_c : RELAT_1.dom c = RELAT_1.dom (MSUALG_1.theArityOf S o) := (th2 ho hc).1
  have hpair := (ZFMISC_1.th87).mp (hR.2 s1 hs1 _ hab)
  have ha_mem : a ∈ FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) i) := har.symm ▸ hpair.1
  have hb_mem : b ∈ FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) i) := har.symm ▸ hpair.2
  rw [(def4 o i c A).2.2 a ha_mem, (def4 o i c A).2.2 b hb_mem, ← hres]
  apply hcomp o ho _ _ (FUNCT_7.update_isFunction hc_fun) (FUNCT_7.update_isFunction hc_fun)
    (th7 ho hc (SUBSET_1.isElement_of ha_mem)) (th7 ho hc (SUBSET_1.isElement_of hb_mem))
  intro n hn
  by_cases hin : i = n
  · subst hin
    rw [FUNCT_7.th31 hc_fun (hdom_c.symm ▸ hn), FUNCT_7.th31 hc_fun (hdom_c.symm ▸ hn), har]
    exact hab
  · rw [FUNCT_7.th32 hc_fun hin, FUNCT_7.th32 hc_fun hin]
    have hsn := MSUALG_3.arity_apply_mem ho hn
    exact eqrel_refl (heq.2 _ hsn) ((th2 ho hc).2 n hn)

/-- Registration: `id X` is non-empty when `X` is non-empty. -/
theorem id_nonempty {X : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.id X ≠ (∅ : TarskiSet.{u}) := by
  intro h0
  obtain ⟨x, hx⟩ : ∃ x, x ∈ X :=
    Classical.byContradiction fun h => hX (TARSKI.extensionality fun y =>
      ⟨fun hy => absurd ⟨y, hy⟩ h, fun hy => False.elim ((XBOOLE_0.empty_iff y).mp hy)⟩)
  exact (XBOOLE_0.empty_iff _).mp (h0 ▸ (RELAT_1.def10 X x x).mpr ⟨hx, rfl⟩)

/-- Scheme `MSRExistence` (`MSUALG_6:sch 2`): existence of a `ManySortedRelation of A` defined by `P i a b`. -/
theorem sch_MSRExistence {I A : TarskiSet.{u}} {P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop} :
    ∃ R, MSUALG_4.isManySortedRelationOf I A A R ∧
      ∀ i, i ∈ I → ∀ a b, a ∈ FUNCT_1.apply A i → b ∈ FUNCT_1.apply A i →
        (TARSKI.pair a b ∈ FUNCT_1.apply R i ↔ P i a b) := by
  let R := PBOOLE.msLambda I (fun i =>
    sepSet (ZFMISC_1.product (FUNCT_1.apply A i) (FUNCT_1.apply A i))
      (fun p => P i (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
  refine ⟨R, ⟨PBOOLE.msLambda_isManySortedSet I _, fun i hi p hp => ?_⟩, fun i hi a b ha hb => ?_⟩
  · rw [PBOOLE.msLambda_apply _ hi, mem_sepSet] at hp
    exact hp.1
  · rw [PBOOLE.msLambda_apply _ hi, mem_sepSet, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.th87).mpr ⟨ha, hb⟩, h⟩⟩

/-- Scheme `MSRLambdaU` (`MSUALG_6:sch 3`): existence and uniqueness of a `ManySortedRelation of A` with `R.i = F i`. -/
theorem sch_MSRLambdaU {I A : TarskiSet.{u}} {F : TarskiSet.{u} → TarskiSet.{u}}
    (hF : ∀ i, i ∈ I → RELSET_1.isRelationOf (F i) (FUNCT_1.apply A i) (FUNCT_1.apply A i)) :
    (∃ R, MSUALG_4.isManySortedRelationOf I A A R ∧ ∀ i, i ∈ I → FUNCT_1.apply R i = F i) ∧
    (∀ R1 R2, MSUALG_4.isManySortedRelationOf I A A R1 → MSUALG_4.isManySortedRelationOf I A A R2 →
      (∀ i, i ∈ I → FUNCT_1.apply R1 i = F i) → (∀ i, i ∈ I → FUNCT_1.apply R2 i = F i) →
      R1 = R2) := by
  refine ⟨⟨PBOOLE.msLambda I F, ⟨PBOOLE.msLambda_isManySortedSet I F, fun i hi => ?_⟩,
    fun i hi => PBOOLE.msLambda_apply F hi⟩, fun R1 R2 hR1 hR2 h1 h2 => ?_⟩
  · rw [PBOOLE.msLambda_apply F hi]; exact hF i hi
  · apply PBOOLE.th3 hR1.1 hR2.1
    intro i hi; rw [h1 i hi, h2 i hi]

/-- `MSUALG_6:def 10` (`Def10`): `id(I, A)`, the identity `ManySortedRelation of A`. -/
noncomputable def msIdRel (I A : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda I (fun i => RELAT_1.id (FUNCT_1.apply A i))

theorem def10 {I A i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (msIdRel I A) i = RELAT_1.id (FUNCT_1.apply A i) :=
  PBOOLE.msLambda_apply _ hi

theorem msIdRel_isManySortedRelationOf (I A : TarskiSet.{u}) :
    MSUALG_4.isManySortedRelationOf I A A (msIdRel I A) := by
  refine ⟨PBOOLE.msLambda_isManySortedSet I _, fun i hi p hp => ?_⟩
  rw [def10 hi] at hp
  obtain ⟨x, y, rfl⟩ := (RELAT_1.def1 _).mp (RELAT_1.id_isRelation _) p hp
  have hxy := (RELAT_1.def10 _ x y).mp hp
  exact (ZFMISC_1.th87).mpr ⟨hxy.1, hxy.2 ▸ hxy.1⟩

/-- Registration: every `MSEquivalence-like ManySortedRelation` of a non-empty algebra is `non-empty`. -/
theorem msEquiv_isNonEmpty {S : MSUALG_1.ManySortedSign.{u}} (_hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {R : TarskiSet.{u}} (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R)
    (heq : MSUALG_4.isMSEquivalenceLike A R) :
    RELAT_1.isEmptyYielding R := by
  intro h0
  obtain ⟨s, hs, hseq⟩ := (FUNCT_1.def3 hR.1.1.2).mp h0
  rw [hR.1.2] at hs
  have hAs_ne : FUNCT_1.apply A.Sorts s ≠ (∅ : TarskiSet.{u}) := sort_nonEmpty hne hs
  obtain ⟨a, ha⟩ : ∃ a, a ∈ FUNCT_1.apply A.Sorts s :=
    Classical.byContradiction fun h => hAs_ne (TARSKI.extensionality fun x =>
      ⟨fun hx => absurd ⟨x, hx⟩ h, fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩)
  have hpair := eqrel_refl (heq.2 s hs) ha
  rw [← hseq] at hpair
  exact (XBOOLE_0.empty_iff _).mp hpair

/-- Registration: `id(S.carrier, A.Sorts)` is an `invariant stable MSEquivalence-like ManySortedRelation of A`. -/
theorem exists_inv_stab_equiv {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted) :
    ∃ R, MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R ∧
      isInvariant A R ∧ isStable A R ∧ MSUALG_4.isMSEquivalenceLike A R := by
  refine ⟨msIdRel S.carrier A.Sorts, msIdRel_isManySortedRelationOf S.carrier A.Sorts, ?_, ?_, ?_⟩
  · intro s1 s2 hs1 hs2 t _ ht a b hab
    rw [def10 hs1] at hab
    have hxy := (RELAT_1.def10 _ a b).mp hab
    have ht11 := th11 hSne (nonEmpty_isFeasible hSne hne) ht
    rw [hxy.2, def10 hs2]
    exact (RELAT_1.def10 _ _ _).mpr ⟨FUNCT_2.th5 ht11.1 ht11.2.2 (hxy.2 ▸ hxy.1), rfl⟩
  · intro h he s hs a b hab
    rw [def10 hs] at hab ⊢
    have hxy := (RELAT_1.def10 _ a b).mp hab
    have hAs_ne : FUNCT_1.apply A.Sorts s ≠ (∅ : TarskiSet.{u}) := sort_nonEmpty hne hs
    rw [hxy.2]
    exact (RELAT_1.def10 _ _ _).mpr ⟨FUNCT_2.th5 (he.1.2 s hs) hAs_ne (hxy.2 ▸ hxy.1), rfl⟩
  · refine ⟨msIdRel_isManySortedRelationOf S.carrier A.Sorts, fun s hs => ?_⟩
    rw [def10 hs]
    have h := (MSUALG_5.msId_isMSEquivalenceRelation (I := S.carrier) (M := A.Sorts)).2 s hs
    rwa [MSUALG_3.def1 hs] at h


/-! ## Invariant, stable, and invariant stable closure -/

/-- Scheme `MSRelCl` (`MSUALG_6:sch 4`): abstract closure of a many-sorted relation under a monoid
    of sort-to-sort functions `P[f, s1, s2]`. -/
theorem sch_MSRelCl {S : MSUALG_1.ManySortedSign.{u}}
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop}
    {RProp : TarskiSet.{u} → Prop}
    {R Q : TarskiSet.{u}}
    (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R)
    (hQ : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts Q)
    (hChar : ∀ X, MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts X →
      (RProp X ↔ ∀ s1 s2, s1 ∈ S.carrier → s2 ∈ S.carrier →
        ∀ f, FUNCT_2.isFunctionOf f (FUNCT_1.apply A.Sorts s1) (FUNCT_1.apply A.Sorts s2) →
          P f s1 s2 → ∀ a b, TARSKI.pair a b ∈ FUNCT_1.apply X s1 →
            TARSKI.pair (FUNCT_1.apply f a) (FUNCT_1.apply f b) ∈ FUNCT_1.apply X s2))
    (hComp : ∀ s1 s2 s3, s1 ∈ S.carrier → s2 ∈ S.carrier → s3 ∈ S.carrier →
      ∀ f1 f2,
        FUNCT_2.isFunctionOf f1 (FUNCT_1.apply A.Sorts s1) (FUNCT_1.apply A.Sorts s2) →
        FUNCT_2.isFunctionOf f2 (FUNCT_1.apply A.Sorts s2) (FUNCT_1.apply A.Sorts s3) →
        P f1 s1 s2 → P f2 s2 s3 → P (RELAT_1.comp f1 f2) s1 s3)
    (hId : ∀ s, s ∈ S.carrier → P (RELAT_1.id (FUNCT_1.apply A.Sorts s)) s s)
    (hQ_spec : ∀ s, s ∈ S.carrier → ∀ a b, a ∈ FUNCT_1.apply A.Sorts s → b ∈ FUNCT_1.apply A.Sorts s →
      (TARSKI.pair a b ∈ FUNCT_1.apply Q s ↔
        ∃ s', s' ∈ S.carrier ∧ ∃ f,
          FUNCT_2.isFunctionOf f (FUNCT_1.apply A.Sorts s') (FUNCT_1.apply A.Sorts s) ∧
          ∃ x y, x ∈ FUNCT_1.apply A.Sorts s' ∧ y ∈ FUNCT_1.apply A.Sorts s' ∧
            P f s' s ∧ TARSKI.pair x y ∈ FUNCT_1.apply R s' ∧
            a = FUNCT_1.apply f x ∧ b = FUNCT_1.apply f y)) :
    RProp Q ∧ PBOOLE.msSub S.carrier R Q ∧
      ∀ X, MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts X →
        RProp X → PBOOLE.msSub S.carrier R X → PBOOLE.msSub S.carrier Q X := by
  refine ⟨?_, ?_, ?_⟩
  · apply (hChar Q hQ).mpr
    intro s1 s2 hs1 hs2 f hf hPf a b hab
    have hpair := (ZFMISC_1.th87).mp (hQ.2 s1 hs1 _ hab)
    obtain ⟨s', hs', g, hg, x, y, hx, hy, hPg, hxy, rfl, rfl⟩ := (hQ_spec s1 hs1 a b hpair.1 hpair.2).mp hab
    have hne1 : FUNCT_1.apply A.Sorts s1 ≠ (∅ : TarskiSet.{u}) := sort_nonEmpty hne hs1
    have hne2 : FUNCT_1.apply A.Sorts s2 ≠ (∅ : TarskiSet.{u}) := sort_nonEmpty hne hs2
    have hdomg : RELAT_1.dom g = FUNCT_1.apply A.Sorts s' :=
      FUNCT_2.functionOf_dom_eq' hg (fun h0 => (hne1 h0).elim)
    have hdomf : RELAT_1.dom f = FUNCT_1.apply A.Sorts s1 :=
      FUNCT_2.functionOf_dom_eq' hf (fun h0 => (hne2 h0).elim)
    have hfg : FUNCT_2.isFunctionOf (RELAT_1.comp g f) (FUNCT_1.apply A.Sorts s') (FUNCT_1.apply A.Sorts s2) := by
      refine FUNCT_2.functionOf_of
        (FUNCT_1.comp_isFunction (FUNCT_2.functionOf_isFunction hg) (FUNCT_2.functionOf_isFunction hf)) ?_ ?_
      · rw [← hdomg]; apply RELAT_1.th27; rw [hdomf]; exact FUNCT_2.functionOf_rng_sub hg
      · intro z hz
        rcases (RELAT_1.rng_iff _ z).mp hz with ⟨u, huz⟩
        rcases (RELAT_1.def8 _ _ _ _).mp huz with ⟨v, _, hvz⟩
        exact FUNCT_2.functionOf_rng_sub hf z ((RELAT_1.rng_iff _ z).mpr ⟨v, hvz⟩)
    apply (hQ_spec s2 hs2 _ _ (FUNCT_2.th5 hf hne2 hpair.1) (FUNCT_2.th5 hf hne2 hpair.2)).mpr
    refine ⟨s', hs', RELAT_1.comp g f, hfg, x, y, hx, hy, hComp s' s1 s2 hs' hs1 hs2 g f hg hf hPg hPf, hxy, ?_, ?_⟩
    · exact (FUNCT_1.th13 (FUNCT_2.functionOf_isFunction hg).2 (FUNCT_2.functionOf_isFunction hf).2 (hdomg.symm ▸ hx)).symm
    · exact (FUNCT_1.th13 (FUNCT_2.functionOf_isFunction hg).2 (FUNCT_2.functionOf_isFunction hf).2 (hdomg.symm ▸ hy)).symm
  · intro s hs p hp
    obtain ⟨a, b, rfl⟩ := (RELAT_1.def1 _).mp (RELSET_1.relationOf_isRelation (hR.2 s hs)) p hp
    have hpair := (ZFMISC_1.th87).mp (hR.2 s hs _ hp)
    apply (hQ_spec s hs a b hpair.1 hpair.2).mpr
    exact ⟨s, hs, RELAT_1.id (FUNCT_1.apply A.Sorts s), MSUALG_3.id_isFunctionOf _,
      a, b, hpair.1, hpair.2, hId s hs, hp, (FUNCT_1.th18 hpair.1).symm, (FUNCT_1.th18 hpair.2).symm⟩
  · intro X hX hRX hsub s hs p hp
    obtain ⟨a, b, rfl⟩ := (RELAT_1.def1 _).mp (RELSET_1.relationOf_isRelation (hQ.2 s hs)) p hp
    have hpair := (ZFMISC_1.th87).mp (hQ.2 s hs _ hp)
    obtain ⟨s', hs', f, hf, x, y, _, _, hPf, hxy, rfl, rfl⟩ := (hQ_spec s hs a b hpair.1 hpair.2).mp hp
    exact (hChar X hX).mp hRX s' s hs' hs f hf hPf x y (hsub s' hs' _ hxy)

/-- `Lm1`: invariance closure characterization via translations. -/
theorem lm1 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {R Q : TarskiSet.{u}}
    (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R)
    (hQ : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts Q)
    (hQ_spec : ∀ s, s ∈ S.carrier → ∀ a b, a ∈ FUNCT_1.apply A.Sorts s → b ∈ FUNCT_1.apply A.Sorts s →
      (TARSKI.pair a b ∈ FUNCT_1.apply Q s ↔
        ∃ s', s' ∈ S.carrier ∧ ∃ t, isTranslation A s' s t ∧
          ∃ x y, x ∈ FUNCT_1.apply A.Sorts s' ∧ y ∈ FUNCT_1.apply A.Sorts s' ∧
            TARSKI.pair x y ∈ FUNCT_1.apply R s' ∧ a = FUNCT_1.apply t x ∧ b = FUNCT_1.apply t y)) :
    isInvariant A Q ∧ PBOOLE.msSub S.carrier R Q ∧
      ∀ X, MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts X →
        isInvariant A X → PBOOLE.msSub S.carrier R X → PBOOLE.msSub S.carrier Q X := by
  refine sch_MSRelCl hne (P := fun f s1 s2 => isTranslation A s1 s2 f)
    (RProp := fun X => isInvariant A X) hR hQ ?_ ?_ ?_ ?_
  · intro X hX
    rw [th28 hSne hne hX]
    exact ⟨fun h s1 s2 hs1 hs2 f _ hf a b hab => h s1 s2 hs1 hs2 f hf a b hab,
      fun h s1 s2 hs1 hs2 f hf a b hab => h s1 s2 hs1 hs2 f hf.1 hf a b hab⟩
  · intro s1 s2 s3 _ _ _ f1 f2 _ _ hf1 hf2
    exact th18 hSne hne hf1 hf2
  · intro s hs; exact th16 hs
  · intro s hs a b ha hb
    rw [hQ_spec s hs a b ha hb]
    constructor
    · rintro ⟨s', hs', t, ht, x, y, hx, hy, hxy, haeq, hbeq⟩
      exact ⟨s', hs', t, ht.1, x, y, hx, hy, ht, hxy, haeq, hbeq⟩
    · rintro ⟨s', hs', f, _, x, y, hx, hy, hf, hxy, haeq, hbeq⟩
      exact ⟨s', hs', f, hf, x, y, hx, hy, hxy, haeq, hbeq⟩

/-- `MSUALG_6:def 11` (`Def11`): `InvCl R`, the invariant closure of `R`. -/
noncomputable def InvCl {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S)
    (R : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda S.carrier (fun s =>
    sepSet (ZFMISC_1.product (FUNCT_1.apply A.Sorts s) (FUNCT_1.apply A.Sorts s)) (fun p =>
      ∃ s', s' ∈ S.carrier ∧ ∃ t, isTranslation A s' s t ∧
        ∃ x y, x ∈ FUNCT_1.apply A.Sorts s' ∧ y ∈ FUNCT_1.apply A.Sorts s' ∧
          TARSKI.pair x y ∈ FUNCT_1.apply R s' ∧
          XTUPLE_0.fst p = FUNCT_1.apply t x ∧ XTUPLE_0.snd p = FUNCT_1.apply t y))

theorem InvCl_isManySortedRelationOf {S : MSUALG_1.ManySortedSign.{u}}
    (A : MSUALG_1.MSAlgebra S) (R : TarskiSet.{u}) :
    MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts (InvCl A R) := by
  refine ⟨PBOOLE.msLambda_isManySortedSet S.carrier _, fun s hs p hp => ?_⟩
  unfold InvCl at hp
  rw [PBOOLE.msLambda_apply _ hs, mem_sepSet] at hp
  exact hp.1

/-- `MSUALG_6:29` (`Th29`): membership characterization of `InvCl R`. -/
theorem th29 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S} {R s a b : TarskiSet.{u}}
    (hs : s ∈ S.carrier) (ha : a ∈ FUNCT_1.apply A.Sorts s) (hb : b ∈ FUNCT_1.apply A.Sorts s) :
    TARSKI.pair a b ∈ FUNCT_1.apply (InvCl A R) s ↔
      ∃ s', s' ∈ S.carrier ∧ ∃ t, isTranslation A s' s t ∧
        ∃ x y, x ∈ FUNCT_1.apply A.Sorts s' ∧ y ∈ FUNCT_1.apply A.Sorts s' ∧
          TARSKI.pair x y ∈ FUNCT_1.apply R s' ∧ a = FUNCT_1.apply t x ∧ b = FUNCT_1.apply t y := by
  unfold InvCl
  rw [PBOOLE.msLambda_apply _ hs, mem_sepSet, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.th87).mpr ⟨ha, hb⟩, h⟩⟩

theorem def11 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {R : TarskiSet.{u}} (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R) :
    isInvariant A (InvCl A R) ∧ PBOOLE.msSub S.carrier R (InvCl A R) ∧
      ∀ Q, MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts Q →
        isInvariant A Q → PBOOLE.msSub S.carrier R Q → PBOOLE.msSub S.carrier (InvCl A R) Q :=
  lm1 hSne hne hR (InvCl_isManySortedRelationOf A R) (fun _s hs _a _b ha hb => th29 hs ha hb)

/-- `MSUALG_6:30` (`Th30`): if `R` is stable, then `InvCl R` is stable. -/
theorem th30 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {R : TarskiSet.{u}} (hstab : isStable A R) :
    isStable A (InvCl A R) := by
  intro h he s hs a b hab
  have hpair := (ZFMISC_1.th87).mp ((InvCl_isManySortedRelationOf A R).2 s hs _ hab)
  obtain ⟨s', hs', t, ht, x, y, hx, hy, hxy, rfl, rfl⟩ := (th29 hs hpair.1 hpair.2).mp hab
  obtain ⟨T, hT, heq⟩ := th26 hSne hne he ht
  have hnes : FUNCT_1.apply A.Sorts s ≠ (∅ : TarskiSet.{u}) := sort_nonEmpty hne hs
  have hnes' : FUNCT_1.apply A.Sorts s' ≠ (∅ : TarskiSet.{u}) := sort_nonEmpty hne hs'
  have hdomt : RELAT_1.dom t = FUNCT_1.apply A.Sorts s' :=
    FUNCT_2.functionOf_dom_eq' ht.1 (fun h0 => (hnes h0).elim)
  have hdomhs' : RELAT_1.dom (FUNCT_1.apply h s') = FUNCT_1.apply A.Sorts s' :=
    FUNCT_2.functionOf_dom_eq' (he.1.2 s' hs') (fun h0 => (hnes' h0).elim)
  have h1 : FUNCT_1.apply (FUNCT_1.apply h s) (FUNCT_1.apply t x) =
      FUNCT_1.apply T (FUNCT_1.apply (FUNCT_1.apply h s') x) := by
    rw [← FUNCT_1.th13 (FUNCT_2.functionOf_isFunction ht.1).2 (FUNCT_2.functionOf_isFunction (he.1.2 s hs)).2 (hdomt.symm ▸ hx),
        ← heq,
        FUNCT_1.th13 (FUNCT_2.functionOf_isFunction (he.1.2 s' hs')).2 (FUNCT_2.functionOf_isFunction hT.1).2 (hdomhs'.symm ▸ hx)]
  have h2 : FUNCT_1.apply (FUNCT_1.apply h s) (FUNCT_1.apply t y) =
      FUNCT_1.apply T (FUNCT_1.apply (FUNCT_1.apply h s') y) := by
    rw [← FUNCT_1.th13 (FUNCT_2.functionOf_isFunction ht.1).2 (FUNCT_2.functionOf_isFunction (he.1.2 s hs)).2 (hdomt.symm ▸ hy),
        ← heq,
        FUNCT_1.th13 (FUNCT_2.functionOf_isFunction (he.1.2 s' hs')).2 (FUNCT_2.functionOf_isFunction hT.1).2 (hdomhs'.symm ▸ hy)]
  apply (th29 hs (FUNCT_2.th5 (he.1.2 s hs) hnes hpair.1) (FUNCT_2.th5 (he.1.2 s hs) hnes hpair.2)).mpr
  exact ⟨s', hs', T, hT, FUNCT_1.apply (FUNCT_1.apply h s') x, FUNCT_1.apply (FUNCT_1.apply h s') y,
    FUNCT_2.th5 (he.1.2 s' hs') hnes' hx, FUNCT_2.th5 (he.1.2 s' hs') hnes' hy,
    hstab h he s' hs' x y hxy, h1, h2⟩

/-- `Lm2`: stability closure characterization via endomorphisms. -/
theorem lm2 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {R Q : TarskiSet.{u}}
    (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R)
    (hQ : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts Q)
    (hQ_spec : ∀ s, s ∈ S.carrier → ∀ a b, a ∈ FUNCT_1.apply A.Sorts s → b ∈ FUNCT_1.apply A.Sorts s →
      (TARSKI.pair a b ∈ FUNCT_1.apply Q s ↔
        ∃ x y, x ∈ FUNCT_1.apply A.Sorts s ∧ y ∈ FUNCT_1.apply A.Sorts s ∧
          ∃ h, isEndomorphism A h ∧ TARSKI.pair x y ∈ FUNCT_1.apply R s ∧
            a = FUNCT_1.apply (FUNCT_1.apply h s) x ∧ b = FUNCT_1.apply (FUNCT_1.apply h s) y)) :
    isStable A Q ∧ PBOOLE.msSub S.carrier R Q ∧
      ∀ X, MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts X →
        isStable A X → PBOOLE.msSub S.carrier R X → PBOOLE.msSub S.carrier Q X := by
  refine sch_MSRelCl hne (P := fun f s1 s2 => s1 = s2 ∧ ∃ h, isEndomorphism A h ∧ f = FUNCT_1.apply h s1)
    (RProp := fun X => isStable A X) hR hQ ?_ ?_ ?_ ?_
  · intro X _hX
    constructor
    · intro hst s1 s2 hs1 _ f _ ⟨hseq, h, he, hfeq⟩ a b hab
      subst hseq; subst hfeq
      exact hst h he s1 hs1 a b hab
    · intro hall h he s hs a b hab
      exact hall s s hs hs (FUNCT_1.apply h s) (he.1.2 s hs) ⟨rfl, h, he, rfl⟩ a b hab
  · intro s1 s2 s3 hs1 _ _ f1 f2 _ _ ⟨h12, h1, he1, hf1⟩ ⟨h23, h2, he2, hf2⟩
    subst h12; subst h23; subst hf1; subst hf2
    refine ⟨rfl, PBOOLE.msComp h2 h1, th6 hSne he1 he2, ?_⟩
    rw [(MSUALG_3.th2 he1.1.1 he2.1.1).2 s1 hs1]
  · intro s hs
    exact ⟨rfl, MSUALG_3.msId S.carrier A.Sorts, th4 hSne A, (MSUALG_3.def1 hs).symm⟩
  · intro s hs a b ha hb
    rw [hQ_spec s hs a b ha hb]
    constructor
    · rintro ⟨x, y, hx, hy, h, he, hxy, haeq, hbeq⟩
      exact ⟨s, hs, FUNCT_1.apply h s, he.1.2 s hs, x, y, hx, hy, ⟨rfl, h, he, rfl⟩, hxy, haeq, hbeq⟩
    · rintro ⟨s', _, f, _, x, y, hx, hy, ⟨rfl, h, he, rfl⟩, hxy, haeq, hbeq⟩
      exact ⟨x, y, hx, hy, h, he, hxy, haeq, hbeq⟩

/-- `MSUALG_6:def 12` (`Def12`): `StabCl R`, the stable closure of `R`. -/
noncomputable def StabCl {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S)
    (R : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda S.carrier (fun s =>
    sepSet (ZFMISC_1.product (FUNCT_1.apply A.Sorts s) (FUNCT_1.apply A.Sorts s)) (fun p =>
      ∃ x y, x ∈ FUNCT_1.apply A.Sorts s ∧ y ∈ FUNCT_1.apply A.Sorts s ∧
        ∃ h, isEndomorphism A h ∧ TARSKI.pair x y ∈ FUNCT_1.apply R s ∧
          XTUPLE_0.fst p = FUNCT_1.apply (FUNCT_1.apply h s) x ∧
          XTUPLE_0.snd p = FUNCT_1.apply (FUNCT_1.apply h s) y))

theorem StabCl_isManySortedRelationOf {S : MSUALG_1.ManySortedSign.{u}}
    (A : MSUALG_1.MSAlgebra S) (R : TarskiSet.{u}) :
    MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts (StabCl A R) := by
  refine ⟨PBOOLE.msLambda_isManySortedSet S.carrier _, fun s hs p hp => ?_⟩
  unfold StabCl at hp
  rw [PBOOLE.msLambda_apply _ hs, mem_sepSet] at hp
  exact hp.1

/-- `MSUALG_6:31` (`Th31`): membership characterization of `StabCl R`. -/
theorem th31 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S} {R s a b : TarskiSet.{u}}
    (hs : s ∈ S.carrier) (ha : a ∈ FUNCT_1.apply A.Sorts s) (hb : b ∈ FUNCT_1.apply A.Sorts s) :
    TARSKI.pair a b ∈ FUNCT_1.apply (StabCl A R) s ↔
      ∃ x y, x ∈ FUNCT_1.apply A.Sorts s ∧ y ∈ FUNCT_1.apply A.Sorts s ∧
        ∃ h, isEndomorphism A h ∧ TARSKI.pair x y ∈ FUNCT_1.apply R s ∧
          a = FUNCT_1.apply (FUNCT_1.apply h s) x ∧ b = FUNCT_1.apply (FUNCT_1.apply h s) y := by
  unfold StabCl
  rw [PBOOLE.msLambda_apply _ hs, mem_sepSet, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.th87).mpr ⟨ha, hb⟩, h⟩⟩

theorem def12 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {R : TarskiSet.{u}} (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R) :
    isStable A (StabCl A R) ∧ PBOOLE.msSub S.carrier R (StabCl A R) ∧
      ∀ Q, MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts Q →
        isStable A Q → PBOOLE.msSub S.carrier R Q → PBOOLE.msSub S.carrier (StabCl A R) Q :=
  lm2 hSne hne hR (StabCl_isManySortedRelationOf A R) (fun _s hs _a _b ha hb => th31 hs ha hb)

/-- `MSUALG_6:32`: `InvCl (StabCl R)` is stable. -/
theorem th32 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {R : TarskiSet.{u}} (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R) :
    isStable A (InvCl A (StabCl A R)) :=
  th30 hSne hne (def12 hSne hne hR).1

/-- `MSUALG_6:def 13` (`Def13`): `TRS R = InvCl (StabCl R)`, the least invariant stable relation containing `R`. -/
noncomputable def TRS {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S)
    (R : TarskiSet.{u}) : TarskiSet.{u} :=
  InvCl A (StabCl A R)

theorem TRS_isManySortedRelationOf {S : MSUALG_1.ManySortedSign.{u}}
    (A : MSUALG_1.MSAlgebra S) (R : TarskiSet.{u}) :
    MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts (TRS A R) :=
  InvCl_isManySortedRelationOf A (StabCl A R)

theorem def13 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {R : TarskiSet.{u}} (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R) :
    isInvariant A (TRS A R) ∧ isStable A (TRS A R) ∧ PBOOLE.msSub S.carrier R (TRS A R) ∧
      ∀ Q, MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts Q →
        isInvariant A Q → isStable A Q → PBOOLE.msSub S.carrier R Q → PBOOLE.msSub S.carrier (TRS A R) Q := by
  have hS := def12 hSne hne hR
  have hI := def11 hSne hne (StabCl_isManySortedRelationOf A R)
  refine ⟨hI.1, th32 hSne hne hR, PBOOLE.th13 hS.2.1 hI.2.1, fun Q hQ hQi hQs hRQ => ?_⟩
  exact hI.2.2 Q hQ hQi (hS.2.2 Q hQ hQs hRQ)

/-- Registrations: `InvCl R`, `StabCl R`, `TRS R` are `non-empty` when `R` is `non-empty`. -/
private theorem msSub_nonEmpty {I R Q : TarskiSet.{u}}
    (hR : PBOOLE.isManySortedSet I R) (hQ : PBOOLE.isManySortedSet I Q)
    (hne : RELAT_1.isEmptyYielding R) (hsub : PBOOLE.msSub I R Q) :
    RELAT_1.isEmptyYielding Q := by
  intro h0
  obtain ⟨i, hi, heq⟩ := (FUNCT_1.def3 hQ.1.2).mp h0
  rw [hQ.2] at hi
  have hRi0 : FUNCT_1.apply R i = (∅ : TarskiSet.{u}) := XBOOLE_1.th3 (heq ▸ hsub i hi)
  exact hne ((FUNCT_1.def3 hR.1.2).mpr ⟨i, hR.2.symm ▸ hi, hRi0.symm⟩)

theorem InvCl_isNonEmpty {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {R : TarskiSet.{u}} (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R)
    (hRne : RELAT_1.isEmptyYielding R) :
    RELAT_1.isEmptyYielding (InvCl A R) :=
  msSub_nonEmpty hR.1 (InvCl_isManySortedRelationOf A R).1 hRne (def11 hSne hne hR).2.1

theorem StabCl_isNonEmpty {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {R : TarskiSet.{u}} (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R)
    (hRne : RELAT_1.isEmptyYielding R) :
    RELAT_1.isEmptyYielding (StabCl A R) :=
  msSub_nonEmpty hR.1 (StabCl_isManySortedRelationOf A R).1 hRne (def12 hSne hne hR).2.1

theorem TRS_isNonEmpty {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {R : TarskiSet.{u}} (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R)
    (hRne : RELAT_1.isEmptyYielding R) :
    RELAT_1.isEmptyYielding (TRS A R) :=
  msSub_nonEmpty hR.1 (TRS_isManySortedRelationOf A R).1 hRne (def13 hSne hne hR).2.2.1

/-- `MSUALG_6:33`: for invariant `R`, `InvCl R = R`. -/
theorem th33 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {R : TarskiSet.{u}} (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R)
    (hinv : isInvariant A R) :
    InvCl A R = R := by
  have h := def11 hSne hne hR
  exact PBOOLE.th146 (InvCl_isManySortedRelationOf A R).1 hR.1
    (h.2.2 R hR hinv (PBOOLE.msSub_refl _ _)) h.2.1

/-- `MSUALG_6:34`: for stable `R`, `StabCl R = R`. -/
theorem th34 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {R : TarskiSet.{u}} (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R)
    (hstab : isStable A R) :
    StabCl A R = R := by
  have h := def12 hSne hne hR
  exact PBOOLE.th146 (StabCl_isManySortedRelationOf A R).1 hR.1
    (h.2.2 R hR hstab (PBOOLE.msSub_refl _ _)) h.2.1

/-- `MSUALG_6:35`: for invariant stable `R`, `TRS R = R`. -/
theorem th35 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {R : TarskiSet.{u}} (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R)
    (hinv : isInvariant A R) (hstab : isStable A R) :
    TRS A R = R := by
  have h := def13 hSne hne hR
  exact PBOOLE.th146 (TRS_isManySortedRelationOf A R).1 hR.1
    (h.2.2.2 R hR hinv hstab (PBOOLE.msSub_refl _ _)) h.2.2.1

/-- `MSUALG_6:36`: `StabCl R ⊆ TRS R ∧ InvCl R ⊆ TRS R ∧ StabCl (InvCl R) ⊆ TRS R`. -/
theorem th36 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {R : TarskiSet.{u}} (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R) :
    PBOOLE.msSub S.carrier (StabCl A R) (TRS A R) ∧
    PBOOLE.msSub S.carrier (InvCl A R) (TRS A R) ∧
    PBOOLE.msSub S.carrier (StabCl A (InvCl A R)) (TRS A R) := by
  have hT := def13 hSne hne hR
  have hTr := TRS_isManySortedRelationOf A R
  have h1 := (def12 hSne hne hR).2.2 (TRS A R) hTr hT.2.1 hT.2.2.1
  have h2 := (def11 hSne hne hR).2.2 (TRS A R) hTr hT.1 hT.2.2.1
  have h3 := (def12 hSne hne (InvCl_isManySortedRelationOf A R)).2.2 (TRS A R) hTr hT.2.1 h2
  exact ⟨h1, h2, h3⟩

/-- `MSUALG_6:37` (`Th37`): `InvCl (StabCl R) = TRS R`. -/
theorem th37 {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S) (R : TarskiSet.{u}) :
    InvCl A (StabCl A R) = TRS A R := rfl

/-- `MSUALG_6:38`: membership characterization of `TRS R`. -/
theorem th38 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S} {R s a b : TarskiSet.{u}}
    (hs : s ∈ S.carrier) (ha : a ∈ FUNCT_1.apply A.Sorts s) (hb : b ∈ FUNCT_1.apply A.Sorts s) :
    TARSKI.pair a b ∈ FUNCT_1.apply (TRS A R) s ↔
      ∃ s', s' ∈ S.carrier ∧ ∃ l r, l ∈ FUNCT_1.apply A.Sorts s' ∧ r ∈ FUNCT_1.apply A.Sorts s' ∧
        ∃ h, isEndomorphism A h ∧ ∃ t, isTranslation A s' s t ∧
          TARSKI.pair l r ∈ FUNCT_1.apply R s' ∧
          a = FUNCT_1.apply t (FUNCT_1.apply (FUNCT_1.apply h s') l) ∧
          b = FUNCT_1.apply t (FUNCT_1.apply (FUNCT_1.apply h s') r) := by
  unfold TRS
  rw [th29 hs ha hb]
  constructor
  · rintro ⟨s', hs', t, ht, x, y, hx, hy, hxy, rfl, rfl⟩
    obtain ⟨l, r, hl, hr, h, he, hlr, rfl, rfl⟩ := (th31 hs' hx hy).mp hxy
    exact ⟨s', hs', l, r, hl, hr, h, he, t, ht, hlr, rfl, rfl⟩
  · rintro ⟨s', hs', l, r, hl, hr, h, he, t, ht, hlr, rfl, rfl⟩
    have hnes' : FUNCT_1.apply A.Sorts s' ≠ (∅ : TarskiSet.{u}) :=
      fun h0 => (XBOOLE_0.empty_iff l).mp (h0 ▸ hl)
    have hhl := FUNCT_2.th5 (he.1.2 s' hs') hnes' hl
    have hhr := FUNCT_2.th5 (he.1.2 s' hs') hnes' hr
    exact ⟨s', hs', t, ht, FUNCT_1.apply (FUNCT_1.apply h s') l, FUNCT_1.apply (FUNCT_1.apply h s') r,
      hhl, hhr, (th31 hs' hhl hhr).mpr ⟨l, r, hl, hr, h, he, hlr, rfl, rfl⟩, rfl, rfl⟩

/-! ## Equational theory -/

/-- `MSUALG_6:39` (`Th39`): the convertibility relation of `R` on `A` is an `Equivalence_Relation of A`. -/
theorem th39 {A R E : TarskiSet.{u}}
    (hR : RELSET_1.isRelationOf R A A) (hE : RELSET_1.isRelationOf E A A)
    (hspec : ∀ a b, a ∈ A → b ∈ A → (TARSKI.pair a b ∈ E ↔ REWRITE1.areConvertible R a b)) :
    EQREL_1.isEquivalenceRelation A E := by
  have hR_rel : RELAT_1.isRelation R := RELSET_1.relationOf_isRelation hR
  refine ⟨hE, ?_, ?_, ?_⟩
  · apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      obtain ⟨y, hxy⟩ := (RELAT_1.dom_iff E x).mp hx
      exact (ZFMISC_1.th87.mp (hE _ hxy)).1
    · intro hx
      apply (RELAT_1.dom_iff E x).mpr
      exact ⟨x, (hspec x x hx hx).mpr (REWRITE1.th12 _ x)⟩
  · intro x y hx hy hxy
    have hp := ZFMISC_1.th87.mp (hE _ hxy)
    exact (hspec y x hp.2 hp.1).mpr (REWRITE1.th31 hR_rel ((hspec x y hp.1 hp.2).mp hxy))
  · intro x y z _ _ _ hxy hyz
    have hp1 := ZFMISC_1.th87.mp (hE _ hxy)
    have hp2 := ZFMISC_1.th87.mp (hE _ hyz)
    exact (hspec x z hp1.1 hp2.2).mpr
      (REWRITE1.th30 ((hspec x y hp1.1 hp1.2).mp hxy) ((hspec y z hp2.1 hp2.2).mp hyz))

/-- `MSUALG_6:40` (`Th40`): if `E` is an `Equivalence_Relation of A` containing `R`,
    then `a, b are_convertible_wrt R → [a, b] ∈ E`. -/
theorem th40 {A R E a b : TarskiSet.{u}}
    (_hR : RELSET_1.isRelationOf R A A) (hE : EQREL_1.isEquivalenceRelation A E)
    (hRE : R ⊆ E) (ha : a ∈ A) (hconv : REWRITE1.areConvertible R a b) :
    TARSKI.pair a b ∈ E := by
  -- R ∪ R~ ⊆ E since E is symmetric and R ⊆ E
  have hsym_sub : XBOOLE_0.unionSet R (RELAT_1.converse R) ⊆ E := by
    intro p hp
    rcases (XBOOLE_0.def3 R (RELAT_1.converse R) p).mp hp with h1 | h2
    · exact hRE p h1
    · obtain ⟨x, y, rfl⟩ := (RELAT_1.def1 _).mp (RELAT_1.converse_isRelation R) p h2
      exact eqrel_symm hE (hRE _ ((RELAT_1.def7 R x y).mp h2))
  have hred : REWRITE1.reduces E a b := REWRITE1.th22 hsym_sub hconv
  obtain ⟨p, hp, hp1, hplen⟩ := hred
  rw [← hplen]
  exact redSeq_ind (Q := fun y => TARSKI.pair a y ∈ E) hp
    (hp1.symm ▸ eqrel_refl hE ha) (fun _ _ hxy hyz => eqrel_trans hE hxy hyz)

/-- `MSUALG_6:41` (`Th41`): `[a, b] ∈ EqCl R ↔ a, b are_convertible_wrt R`. -/
theorem th41 {A R a b : TarskiSet.{u}} (hR : RELSET_1.isRelationOf R A A)
    (ha : a ∈ A) (hb : b ∈ A) :
    TARSKI.pair a b ∈ MSUALG_5.EqCl A R ↔ REWRITE1.areConvertible R a b := by
  have hspec := MSUALG_5.EqCl_spec hR
  constructor
  · intro hab
    let Q := sepSet (ZFMISC_1.product A A) (fun p =>
      REWRITE1.areConvertible R (XTUPLE_0.fst p) (XTUPLE_0.snd p))
    have hQ_rel : RELSET_1.isRelationOf Q A A := fun p hp => ((mem_sepSet _ _ p).mp hp).1
    have hQ_spec : ∀ x y, x ∈ A → y ∈ A → (TARSKI.pair x y ∈ Q ↔ REWRITE1.areConvertible R x y) := by
      intro x y hx hy
      dsimp only [Q]; rw [mem_sepSet, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact ⟨fun h => h.2, fun h => ⟨ZFMISC_1.th87.mpr ⟨hx, hy⟩, h⟩⟩
    have hQ_eq : EQREL_1.isEquivalenceRelation A Q := th39 hR hQ_rel hQ_spec
    have hRQ : R ⊆ Q := fun p hp => by
      obtain ⟨x, y, rfl⟩ := (RELAT_1.def1 _).mp (RELSET_1.relationOf_isRelation hR) p hp
      have hxy := ZFMISC_1.th87.mp (hR _ hp)
      exact (hQ_spec x y hxy.1 hxy.2).mpr (REWRITE1.th29 (RELSET_1.relationOf_isRelation hR) hp)
    exact (hQ_spec a b ha hb).mp (hspec.2.2 Q hQ_eq hRQ _ hab)
  · intro hconv
    exact th40 hR hspec.1 hspec.2.1 ha hconv

/-- `MSUALG_6:42` (`Th42`): componentwise convertibility characterization of `EqClMS`. -/
theorem th42 {I A R s a b : TarskiSet.{u}}
    (hR : MSUALG_4.isManySortedRelationOf I A A R)
    (hs : s ∈ I) (ha : a ∈ FUNCT_1.apply A s) (hb : b ∈ FUNCT_1.apply A s) :
    TARSKI.pair a b ∈ FUNCT_1.apply (MSUALG_5.EqClMS I A R) s ↔
      REWRITE1.areConvertible (FUNCT_1.apply R s) a b := by
  rw [MSUALG_5.EqClMS_apply hs]
  exact th41 (hR.2 s hs) ha hb

/-- `MSUALG_6:mode EquationalTheory of A`: `stable invariant MSEquivalence-like ManySortedRelation of A`. -/
def isEquationalTheory {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S)
    (R : TarskiSet.{u}) : Prop :=
  isStable A R ∧ isInvariant A R ∧ MSUALG_4.isMSEquivalenceLike A R

/-- `MSUALG_6:def 14` (`EqCl(R, A)`): `EqClMS S.carrier A.Sorts R`. -/
noncomputable def EqClAlg {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S)
    (R : TarskiSet.{u}) : TarskiSet.{u} :=
  MSUALG_5.EqClMS S.carrier A.Sorts R

theorem EqClAlg_isMSEquivalenceLike {S : MSUALG_1.ManySortedSign.{u}}
    {A : MSUALG_1.MSAlgebra S} {R : TarskiSet.{u}}
    (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R) :
    MSUALG_4.isMSEquivalenceLike A (EqClAlg A R) :=
  MSUALG_5.EqClMS_isMSEquivalenceRelation hR

/-- `MSUALG_6:43` (`Th43`): `R ⊆ EqCl(R, A)`. -/
theorem th43 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S} {R : TarskiSet.{u}}
    (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R) :
    PBOOLE.msSub S.carrier R (EqClAlg A R) := by
  intro s hs
  rw [EqClAlg, MSUALG_5.EqClMS_apply hs]
  exact (MSUALG_5.EqCl_spec (hR.2 s hs)).2.1

/-- `MSUALG_6:44` (`Th44`): if `E` is `MSEquivalence-like` and `R ⊆ E`, then `EqCl(R, A) ⊆ E`. -/
theorem th44 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S} {R E : TarskiSet.{u}}
    (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R)
    (hE : MSUALG_4.isMSEquivalenceLike A E) (hRE : PBOOLE.msSub S.carrier R E) :
    PBOOLE.msSub S.carrier (EqClAlg A R) E := by
  intro s hs
  rw [EqClAlg, MSUALG_5.EqClMS_apply hs]
  exact (MSUALG_5.EqCl_spec (hR.2 s hs)).2.2 (FUNCT_1.apply E s) (hE.2 s hs) (hRE s hs)

/-- Helper: pushing convertibility through a function `f` that preserves `R1` into `R2`. -/
private theorem areConvertible_map {R1 R2 f a b : TarskiSet.{u}}
    (_hR1 : RELAT_1.isRelation R1) (hR2 : RELAT_1.isRelation R2)
    (hpres : ∀ x y, TARSKI.pair x y ∈ R1 → TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply f y) ∈ R2)
    (hconv : REWRITE1.areConvertible R1 a b) :
    REWRITE1.areConvertible R2 (FUNCT_1.apply f a) (FUNCT_1.apply f b) := by
  obtain ⟨p, hp, hp1, hplen⟩ := hconv
  rw [← hplen]
  exact redSeq_ind (Q := fun y => REWRITE1.areConvertible R2 (FUNCT_1.apply f a) (FUNCT_1.apply f y)) hp
    (hp1.symm ▸ REWRITE1.th12 _ _) (fun x y hax hstep => by
      have hconv_step : REWRITE1.areConvertible R2 (FUNCT_1.apply f x) (FUNCT_1.apply f y) := by
        rcases (XBOOLE_0.def3 R1 (RELAT_1.converse R1) _).mp hstep with h1 | h2
        · exact REWRITE1.th29 hR2 (hpres x y h1)
        · exact REWRITE1.th31 hR2 (REWRITE1.th29 hR2 (hpres y x ((RELAT_1.def7 R1 x y).mp h2)))
      exact REWRITE1.th30 hax hconv_step)

/-- `MSUALG_6:45` (`Th45`): endomorphisms preserve convertibility under a stable relation `R`. -/
theorem th45 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S} {R s a b h : TarskiSet.{u}}
    (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R)
    (hstab : isStable A R) (hs : s ∈ S.carrier) (he : isEndomorphism A h)
    (hconv : REWRITE1.areConvertible (FUNCT_1.apply R s) a b) :
    REWRITE1.areConvertible (FUNCT_1.apply R s)
      (FUNCT_1.apply (FUNCT_1.apply h s) a) (FUNCT_1.apply (FUNCT_1.apply h s) b) :=
  areConvertible_map (RELSET_1.relationOf_isRelation (hR.2 s hs))
    (RELSET_1.relationOf_isRelation (hR.2 s hs)) (hstab h he s hs) hconv

/-- `MSUALG_6:46` (`Th46`) and Registration: `EqCl(R, A)` is stable when `R` is stable. -/
theorem th46 {S : MSUALG_1.ManySortedSign.{u}} (_hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {R : TarskiSet.{u}} (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R)
    (hstab : isStable A R) :
    isStable A (EqClAlg A R) := by
  intro h he s hs a b hab
  have hEq := EqClAlg_isMSEquivalenceLike hR
  have hp := ZFMISC_1.th87.mp (hEq.1.2 s hs _ hab)
  have hAs_ne : FUNCT_1.apply A.Sorts s ≠ (∅ : TarskiSet.{u}) := sort_nonEmpty hne hs
  exact (th42 hR hs (FUNCT_2.th5 (he.1.2 s hs) hAs_ne hp.1) (FUNCT_2.th5 (he.1.2 s hs) hAs_ne hp.2)).mpr
    (th45 hR hstab hs he ((th42 hR hs hp.1 hp.2).mp hab))

/-- `MSUALG_6:47` (`Th47`): elementary translations preserve convertibility under an invariant relation `R`. -/
theorem th47 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S} {R s1 s2 a b t : TarskiSet.{u}}
    (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R)
    (hinv : isInvariant A R) (hs1 : s1 ∈ S.carrier) (hs2 : s2 ∈ S.carrier)
    (htf : FUNCT_1.isFunction t) (ht : isETranslation A s1 s2 t)
    (hconv : REWRITE1.areConvertible (FUNCT_1.apply R s1) a b) :
    REWRITE1.areConvertible (FUNCT_1.apply R s2) (FUNCT_1.apply t a) (FUNCT_1.apply t b) :=
  areConvertible_map (RELSET_1.relationOf_isRelation (hR.2 s1 hs1))
    (RELSET_1.relationOf_isRelation (hR.2 s2 hs2)) (hinv s1 s2 hs1 hs2 t htf ht) hconv

/-- `MSUALG_6:48` (`Th48`) and Registration: `EqCl(R, A)` is invariant when `R` is invariant. -/
theorem th48 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {R : TarskiSet.{u}} (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R)
    (hinv : isInvariant A R) :
    isInvariant A (EqClAlg A R) := by
  intro s1 s2 hs1 hs2 t htf ht a b hab
  have hEq := EqClAlg_isMSEquivalenceLike hR
  have hp := ZFMISC_1.th87.mp (hEq.1.2 s1 hs1 _ hab)
  have ht11 := th11 hSne (nonEmpty_isFeasible hSne hne) ht
  exact (th42 hR hs2 (FUNCT_2.th5 ht11.1 ht11.2.2 hp.1) (FUNCT_2.th5 ht11.1 ht11.2.2 hp.2)).mpr
    (th47 hR hinv hs1 hs2 htf ht ((th42 hR hs1 hp.1 hp.2).mp hab))

/-- `MSUALG_6:49` (`Th49`): a many-sorted relation characterized by convertibility wrt `R` is `MSEquivalence_Relation-like`. -/
theorem th49 {I A R E : TarskiSet.{u}}
    (hR : MSUALG_4.isManySortedRelationOf I A A R)
    (hE : MSUALG_4.isManySortedRelationOf I A A E)
    (hspec : ∀ s, s ∈ I → ∀ a b, a ∈ FUNCT_1.apply A s → b ∈ FUNCT_1.apply A s →
      (TARSKI.pair a b ∈ FUNCT_1.apply E s ↔ REWRITE1.areConvertible (FUNCT_1.apply R s) a b)) :
    MSUALG_4.isMSEquivalenceRelationLike I A E :=
  fun s hs => th39 (hR.2 s hs) (hE.2 s hs) (hspec s hs)

/-- `MSUALG_6:50` (`Th50`): a many-sorted relation characterized by convertibility wrt `TRS R` is an `EquationalTheory of A`. -/
theorem th50 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {R E : TarskiSet.{u}}
    (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R)
    (hE : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts E)
    (hspec : ∀ s, s ∈ S.carrier → ∀ a b, a ∈ FUNCT_1.apply A.Sorts s → b ∈ FUNCT_1.apply A.Sorts s →
      (TARSKI.pair a b ∈ FUNCT_1.apply E s ↔ REWRITE1.areConvertible (FUNCT_1.apply (TRS A R) s) a b)) :
    isEquationalTheory A E := by
  have hT := def13 hSne hne hR
  have hTr := TRS_isManySortedRelationOf A R
  refine ⟨?_, ?_, hE, th49 hTr hE hspec⟩
  · intro h he s hs a b hab
    have hp := ZFMISC_1.th87.mp (hE.2 s hs _ hab)
    have hAs_ne := sort_nonEmpty hne hs
    exact (hspec s hs _ _ (FUNCT_2.th5 (he.1.2 s hs) hAs_ne hp.1) (FUNCT_2.th5 (he.1.2 s hs) hAs_ne hp.2)).mpr
      (th45 hTr hT.2.1 hs he ((hspec s hs a b hp.1 hp.2).mp hab))
  · intro s1 s2 hs1 hs2 t htf ht a b hab
    have hp := ZFMISC_1.th87.mp (hE.2 s1 hs1 _ hab)
    have ht11 := th11 hSne (nonEmpty_isFeasible hSne hne) ht
    exact (hspec s2 hs2 _ _ (FUNCT_2.th5 ht11.1 ht11.2.2 hp.1) (FUNCT_2.th5 ht11.1 ht11.2.2 hp.2)).mpr
      (th47 hTr hT.1 hs1 hs2 htf ht ((hspec s1 hs1 a b hp.1 hp.2).mp hab))

/-- `MSUALG_6:51` (`Th51`): if `E` is `MSEquivalence_Relation-like` and `R ⊆ E`, then
    `a, b are_convertible_wrt R.s → [a, b] ∈ E.s`. -/
theorem th51 {I A R E s a b : TarskiSet.{u}}
    (hR : MSUALG_4.isManySortedRelationOf I A A R)
    (hE : MSUALG_4.isMSEquivalenceRelationLike I A E)
    (hRE : PBOOLE.msSub I R E) (hs : s ∈ I)
    (ha : a ∈ FUNCT_1.apply A s) (hconv : REWRITE1.areConvertible (FUNCT_1.apply R s) a b) :
    TARSKI.pair a b ∈ FUNCT_1.apply E s :=
  th40 (hR.2 s hs) (hE s hs) (hRE s hs) ha hconv

/-- `MSUALG_6:def 15` (`Def15`): `EqTh R = EqCl(TRS R, A)`, the least `EquationalTheory of A` containing `R`. -/
noncomputable def EqTh {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S)
    (R : TarskiSet.{u}) : TarskiSet.{u} :=
  EqClAlg A (TRS A R)

theorem def15 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {R : TarskiSet.{u}} (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R) :
    isEquationalTheory A (EqTh A R) ∧ PBOOLE.msSub S.carrier R (EqTh A R) ∧
      ∀ Q, isEquationalTheory A Q → PBOOLE.msSub S.carrier R Q → PBOOLE.msSub S.carrier (EqTh A R) Q := by
  have hT := def13 hSne hne hR
  have hTr := TRS_isManySortedRelationOf A R
  refine ⟨⟨th46 hSne hne hTr hT.2.1, th48 hSne hne hTr hT.1, EqClAlg_isMSEquivalenceLike hTr⟩,
    PBOOLE.th13 hT.2.2.1 (th43 hTr), fun Q hQ hRQ => ?_⟩
  exact th44 hTr hQ.2.2 (hT.2.2.2 Q hQ.2.2.1 hQ.2.1 hQ.1 hRQ)

/-- `MSUALG_6:52`: `EqCl(R, A) ⊆ EqTh R ∧ InvCl R ⊆ EqTh R ∧ StabCl R ⊆ EqTh R ∧ TRS R ⊆ EqTh R`. -/
theorem th52 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hne : MSUALG_1.isNonEmpty A.toManySorted)
    {R : TarskiSet.{u}} (hR : MSUALG_4.isManySortedRelationOf S.carrier A.Sorts A.Sorts R) :
    PBOOLE.msSub S.carrier (EqClAlg A R) (EqTh A R) ∧
    PBOOLE.msSub S.carrier (InvCl A R) (EqTh A R) ∧
    PBOOLE.msSub S.carrier (StabCl A R) (EqTh A R) ∧
    PBOOLE.msSub S.carrier (TRS A R) (EqTh A R) := by
  have hE := def15 hSne hne hR
  exact ⟨th44 hR hE.1.2.2 hE.2.1,
    (def11 hSne hne hR).2.2 (EqTh A R) hE.1.2.2.1 hE.1.2.1 hE.2.1,
    (def12 hSne hne hR).2.2 (EqTh A R) hE.1.2.2.1 hE.1.1 hE.2.1,
    th43 (TRS_isManySortedRelationOf A R)⟩

/-- `MSUALG_6:53`: `[a, b] ∈ (EqTh R).s ↔ a, b are_convertible_wrt (TRS R).s`. -/
theorem th53 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S} {R s a b : TarskiSet.{u}}
    (hs : s ∈ S.carrier) (ha : a ∈ FUNCT_1.apply A.Sorts s) (hb : b ∈ FUNCT_1.apply A.Sorts s) :
    TARSKI.pair a b ∈ FUNCT_1.apply (EqTh A R) s ↔
      REWRITE1.areConvertible (FUNCT_1.apply (TRS A R) s) a b :=
  th42 (TRS_isManySortedRelationOf A R) hs ha hb

/-- `MSUALG_6:54`: `EqTh R = EqCl(TRS R, A)`. -/
theorem th54 {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S) (R : TarskiSet.{u}) :
    EqTh A R = EqClAlg A (TRS A R) := rfl

end MSUALG_6
