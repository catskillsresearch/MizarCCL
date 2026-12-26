module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.NUMBERS
public import MizarCCL.ORDINAL1
public import MizarCCL.XXREAL_0
public import MizarCCL.NAT_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.CARD_3
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.PBOOLE
public import MizarCCL.STRUCT_0
public import MizarCCL.UNIALG_1
public import MizarCCL.UNIALG_2
public import MizarCCL.ALG_1
public import MizarCCL.MSUALG_1
public import MizarCCL.MSUALG_3

@[expose] public section

/-!
# MSUHOM_1 — The Correspondence Between Homomorphisms of Universal Algebra & Many Sorted Algebra

Translation of `vendor/mml/msuhom_1.miz` (Adam Grabowski, 1994).

- Preliminaries on restrictions and `ManySortedSet` products (`th1`–`th4`).
- Sub-signature order `S <= S'` (`sigLe` `Def1`, reflexivity, transitivity `th5`, antisymmetry `th6`),
  `th7`–`th8`, algebra restriction `A Over S` (`algOver` `Def2`, `th9`).
- Correspondence between universal algebra and many-sorted algebra homomorphisms
  (`th10`, `MSAlgHom` `Def3`, `th11`–`th26`).
-/

namespace MSUHOM_1

universe u

private theorem eq_of_mem {X Y : TarskiSet.{u}} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  TARSKI.th1 h

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem zero_mem_singleton : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) :=
  (TARSKI.def1 _ _).mpr rfl



/-! ## Preliminaries (`Th1`–`Th4`) -/

/-- `MSUHOM_1:1` (`Th1`) — if `rng f ⊆ C`, then `(g | C) * f = g * f`. -/
theorem th1 {f g C : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hrng : RELAT_1.rng f ⊆ C) :
    RELAT_1.comp f (RELAT_1.restrict g C) = RELAT_1.comp f g := by
  have hgr : FUNCT_1.isFunction (RELAT_1.restrict g C) := FUNCT_1.restrict_isFunction hg
  have h1 : FUNCT_1.isFunction (RELAT_1.comp f (RELAT_1.restrict g C)) := FUNCT_1.comp_isFunction hf hgr
  have h2 : FUNCT_1.isFunction (RELAT_1.comp f g) := FUNCT_1.comp_isFunction hf hg
  have hdom : RELAT_1.dom (RELAT_1.comp f (RELAT_1.restrict g C)) = RELAT_1.dom (RELAT_1.comp f g) := by
    apply eq_of_mem; intro x
    rw [FUNCT_1.th11 hf.2, FUNCT_1.th11 hf.2, RELAT_1.th61, XBOOLE_0.def4]
    constructor
    · rintro ⟨hx, hgd, _⟩; exact ⟨hx, hgd⟩
    · rintro ⟨hx, hgd⟩
      exact ⟨hx, hgd, hrng _ ((FUNCT_1.def3 hf.2).mpr ⟨x, hx, rfl⟩)⟩
  refine FUNCT_1.th2 h1 h2 hdom fun x hx => ?_
  have hx2 : x ∈ RELAT_1.dom (RELAT_1.comp f g) := hdom ▸ hx
  have hxf : x ∈ RELAT_1.dom f := ((FUNCT_1.th11 hf.2).mp hx2).1
  rw [FUNCT_1.th12 hf.2 hgr.2 hx, FUNCT_1.th12 hf.2 hg.2 hx2,
      FUNCT_1.th49 hg.2 (hrng _ ((FUNCT_1.def3 hf.2).mpr ⟨x, hxf, rfl⟩))]

/-- `MSUHOM_1:2` (`Th2`) — if `C ⊆ I`, then `C* ⊆ I*`. -/
theorem th2 {I C : TarskiSet.{u}} (hCI : C ⊆ I) :
    FINSEQ_1.finSeqs C ⊆ FINSEQ_1.finSeqs I := fun p hp => by
  have hfs := (FINSEQ_1.def11 C p).mp hp
  exact (FINSEQ_1.def11 I p).mpr ⟨hfs.1, XBOOLE_1.th1 hfs.2 hCI⟩

/-- `MSUHOM_1:3` (`Th3`) — restriction of a `Function-yielding` function is `Function-yielding`. -/
theorem th3 {f C : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hfy : FUNCOP_1.isFunctionYielding f) :
    FUNCOP_1.isFunctionYielding (RELAT_1.restrict f C) := fun x hx => by
  rw [RELAT_1.th61, XBOOLE_0.def4] at hx
  rw [FUNCT_1.th49 hf.2 hx.2]
  exact hfy x hx.1

/-- `MSUHOM_1:4` (`Th4`) — for `C ⊆ I` and `M : ManySortedSet of I`, `(M | C)# = M# | C*`. -/
theorem th4 {I C M : TarskiSet.{u}} (hCI : C ⊆ I)
    (hM : PBOOLE.isManySortedSet I M) :
    FINSEQ_2.manySortedProd C (RELAT_1.restrict M C) =
      RELAT_1.restrict (FINSEQ_2.manySortedProd I M) (FINSEQ_1.finSeqs C) := by
  have hL := FINSEQ_2.manySortedProd_isManySortedSet C (RELAT_1.restrict M C)
  have hR_ms := FINSEQ_2.manySortedProd_isManySortedSet I M
  have hR_fun := FUNCT_1.restrict_isFunction (X := FINSEQ_1.finSeqs C) hR_ms.1
  have hdom_R : RELAT_1.dom (RELAT_1.restrict (FINSEQ_2.manySortedProd I M) (FINSEQ_1.finSeqs C)) =
      FINSEQ_1.finSeqs C := by
    rw [RELAT_1.th61, hR_ms.2, XBOOLE_0.inter_comm]
    exact XBOOLE_1.th28 (th2 hCI)
  refine FUNCT_1.th2 hL.1 hR_fun (hL.2.trans hdom_R.symm) fun x hx => ?_
  rw [hL.2] at hx
  have hxI : x ∈ FINSEQ_1.finSeqs I := th2 hCI x hx
  have hx_fs := (FINSEQ_1.def11 C x).mp hx
  rw [FINSEQ_2.def5 hx, FUNCT_1.th49 hR_ms.1.2 hx, FINSEQ_2.def5 hxI]
  rw [th1 hx_fs.1.1 hM.1 hx_fs.2]

/-! ## Sub-Signature Order and Algebra Restriction (`Def1`–`Def2`, `Th5`–`Th9`) -/

/-- `MSUHOM_1:def 1` — `S <= S'`: `S` is a sub-signature of `S'`. -/
def sigLe (S S' : MSUALG_1.ManySortedSign.{u}) : Prop :=
  S.carrier ⊆ S'.carrier ∧
  S.carrier' ⊆ S'.carrier' ∧
  RELAT_1.restrict S'.Arity S.carrier' = S.Arity ∧
  RELAT_1.restrict S'.ResultSort S.carrier' = S.ResultSort

/-- Reflexivity of `sigLe` (`MSUHOM_1:def 1`). -/
theorem sigLe_refl (S : MSUALG_1.ManySortedSign.{u}) (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) :
    sigLe S S := by
  have hA := S.arity_fn
  have hR := S.resultSort_fn
  have hFSne : FINSEQ_1.finSeqs S.carrier ≠ (∅ : TarskiSet.{u}) :=
    fun h => not_mem_empty ∅ (h ▸ (FINSEQ_1.def11 S.carrier ∅).mpr
      ⟨FINSEQ_1.empty_isFinSequence, fun _ hx => (not_mem_empty _ (RELAT_1.th38.2 ▸ hx)).elim⟩)
  refine ⟨fun _ h => h, fun _ h => h, ?_, ?_⟩
  · rw [← hA.2.1 hFSne]; exact RELAT_1.th68 hA.1.1.1 (fun _ h => h)
  · rw [← hR.2.1 hSne]; exact RELAT_1.th68 hR.1.1.1 (fun _ h => h)

/-- `MSUHOM_1:5` (`Th5`) — transitivity of `sigLe`. -/
theorem th5 {S S' S'' : MSUALG_1.ManySortedSign.{u}}
    (h1 : sigLe S S') (h2 : sigLe S' S'') :
    sigLe S S'' := by
  refine ⟨XBOOLE_1.th1 h1.1 h2.1, XBOOLE_1.th1 h1.2.1 h2.2.1, ?_, ?_⟩
  · rw [← h1.2.2.1, ← h2.2.2.1, RELAT_1.th74 h1.2.1]
  · rw [← h1.2.2.2, ← h2.2.2.2, RELAT_1.th74 h1.2.1]

/-- `MSUHOM_1:6` (`Th6`) — antisymmetry of `sigLe`: `S <= S' ∧ S' <= S → S = S'`. -/
theorem th6 {S S' : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : sigLe S S') (h2 : sigLe S' S) :
    S = S' := by
  have hc : S.carrier = S'.carrier := XBOOLE_0.def10.mpr ⟨h1.1, h2.1⟩
  have hc' : S.carrier' = S'.carrier' := XBOOLE_0.def10.mpr ⟨h1.2.1, h2.2.1⟩
  have hS'ne : S'.carrier ≠ (∅ : TarskiSet.{u}) := hc ▸ hSne
  have hA : S.Arity = S'.Arity := by
    rw [← h1.2.2.1, hc', (sigLe_refl S' hS'ne).2.2.1]
  have hR : S.ResultSort = S'.ResultSort := by
    rw [← h1.2.2.2, hc', (sigLe_refl S' hS'ne).2.2.2]
  cases S with | mk ts a r af rf =>
  cases S' with | mk ts' a' r' af' rf' =>
  cases ts with | mk os c' =>
  cases ts' with | mk os' c'' =>
  cases os with | mk c =>
  cases os' with | mk c2 =>
  simp only at hc hc' hA hR
  subst hc; subst hc'; subst hA; subst hR
  rfl

/-- `MSUHOM_1:7` (`Th7`) — for `1 ≤ k ≤ n`, `(a .--> g).((n |-> a).k) = g`. -/
theorem th7 {g a n k : TarskiSet.{u}}
    (_hn : ORDINAL1.isNatural n) (hk : ORDINAL1.isNatural k)
    (h1k : XXREAL_0.le FUNCT_3.one k) (hkn : XXREAL_0.le k n) :
    FUNCT_1.apply (FUNCOP_1.dotArrow a g) (FUNCT_1.apply (FINSEQ_2.constSeq n a) k) = g := by
  have hk_seg : k ∈ FINSEQ_1.Seg n := (FINSEQ_1.th1 hk).mpr ⟨h1k, hkn⟩
  rw [FINSEQ_2.th57 hk_seg, FUNCOP_1.th72]

/-- `MSUHOM_1:8` (`Th8`) — if `F : ManySortedFunction of A, B` on `I` and `I0 ⊆ I`,
    then `F | I0 : ManySortedFunction of A | I0, B | I0`. -/
theorem th8 {I I0 A B F : TarskiSet.{u}} (hI0 : I0 ⊆ I)
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet I B)
    (hF : PBOOLE.isManySortedFunctionOf I A B F) :
    PBOOLE.isManySortedFunctionOf I0 (RELAT_1.restrict A I0) (RELAT_1.restrict B I0)
      (RELAT_1.restrict F I0) := by
  have hF0_fun := FUNCT_1.restrict_isFunction (X := I0) hF.1.1
  have hF0_dom : RELAT_1.dom (RELAT_1.restrict F I0) = I0 := by
    rw [RELAT_1.th61, hF.1.2, XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hI0
  refine ⟨⟨hF0_fun, hF0_dom⟩, fun i hi => ?_⟩
  rw [FUNCT_1.th49 hF.1.1.2 hi, FUNCT_1.th49 hA.1.2 hi, FUNCT_1.th49 hB.1.2 hi]
  exact hF.2 i (hI0 i hi)

/-- `MSUHOM_1:def 2` — `A Over S`: restriction of an `MSAlgebra` over `S'` to a sub-signature `S <= S'`. -/
noncomputable def algOver {S S' : MSUALG_1.ManySortedSign.{u}}
    (hS'ne : S'.carrier ≠ (∅ : TarskiSet.{u}))
    (A : MSUALG_1.MSAlgebra S') (hSS' : sigLe S S') : MSUALG_1.MSAlgebra S where
  Sorts := RELAT_1.restrict A.Sorts S.carrier
  sorts_ms := ⟨FUNCT_1.restrict_isFunction A.sorts_ms.1,
    by rw [RELAT_1.th61, A.sorts_ms.2, XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hSS'.1⟩
  Charact := RELAT_1.restrict A.Charact S.carrier'
  charact_msf := by
    have hM' := FINSEQ_2.manySortedProd_isManySortedSet S'.carrier A.Sorts
    have hA_dom : RELAT_1.dom (RELAT_1.comp S'.Arity (FINSEQ_2.manySortedProd S'.carrier A.Sorts)) = S'.carrier' := by
      have hFSne : FINSEQ_1.finSeqs S'.carrier ≠ (∅ : TarskiSet.{u}) :=
        fun h => not_mem_empty ∅ (h ▸ (FINSEQ_1.def11 S'.carrier ∅).mpr
          ⟨FINSEQ_1.empty_isFinSequence, fun _ hx => (not_mem_empty _ (RELAT_1.th38.2 ▸ hx)).elim⟩)
      exact (PBOOLE.comp_isManySortedSet hFSne S'.arity_fn hM').2
    have hA_ms : PBOOLE.isManySortedSet S'.carrier'
        (RELAT_1.comp S'.Arity (FINSEQ_2.manySortedProd S'.carrier A.Sorts)) :=
      ⟨FUNCT_1.comp_isFunction S'.arity_fn.1.1 hM'.1, hA_dom⟩
    have hR_ms : PBOOLE.isManySortedSet S'.carrier' (RELAT_1.comp S'.ResultSort A.Sorts) :=
      PBOOLE.comp_isManySortedSet hS'ne S'.resultSort_fn A.sorts_ms
    have h8 := th8 hSS'.2.1 hA_ms hR_ms A.charact_msf
    have hArgs_eq : RELAT_1.restrict (RELAT_1.comp S'.Arity (FINSEQ_2.manySortedProd S'.carrier A.Sorts)) S.carrier' =
        RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (RELAT_1.restrict A.Sorts S.carrier)) := by
      rw [th4 hSS'.1 A.sorts_ms, ← hSS'.2.2.1]
      rw [RELAT_1.th83]
      have hrng_sub : RELAT_1.rng (RELAT_1.restrict S'.Arity S.carrier') ⊆ FINSEQ_1.finSeqs S.carrier := by
        rw [hSS'.2.2.1]; exact FUNCT_2.functionOf_rng_sub S.arity_fn
      exact (th1 (FUNCT_1.restrict_isFunction S'.arity_fn.1.1) hM'.1 hrng_sub).symm
    have hRes_eq : RELAT_1.restrict (RELAT_1.comp S'.ResultSort A.Sorts) S.carrier' =
        RELAT_1.comp S.ResultSort (RELAT_1.restrict A.Sorts S.carrier) := by
      rw [← hSS'.2.2.2, RELAT_1.th83]
      have hrng_sub : RELAT_1.rng (RELAT_1.restrict S'.ResultSort S.carrier') ⊆ S.carrier := by
        rw [hSS'.2.2.2]; exact FUNCT_2.functionOf_rng_sub S.resultSort_fn
      exact (th1 (FUNCT_1.restrict_isFunction S'.resultSort_fn.1.1) A.sorts_ms.1 hrng_sub).symm
    rw [hArgs_eq, hRes_eq] at h8
    exact h8

/-- `algOver` preserves non-emptiness (`MSUHOM_1:def 2` coherence). -/
theorem algOver_isNonEmpty {S S' : MSUALG_1.ManySortedSign.{u}}
    (hS'ne : S'.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S'} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hSS' : sigLe S S') :
    MSUALG_1.isNonEmpty (algOver hS'ne A hSS').toManySorted := by
  intro hmem
  have hfun := FUNCT_1.restrict_isFunction (X := S.carrier) A.sorts_ms.1
  rcases (FUNCT_1.def3 hfun.2).mp hmem with ⟨s, hs, h0⟩
  rw [RELAT_1.th61, XBOOLE_0.def4] at hs
  rw [FUNCT_1.th49 A.sorts_ms.1.2 hs.2] at h0
  exact hAne ((FUNCT_1.def3 A.sorts_ms.1.2).mpr ⟨s, hs.1, h0⟩)

/-- `MSUHOM_1:9` (`Th9`) — `A = A Over S`. -/
theorem th9 {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) :
    A = algOver hSne A (sigLe_refl S hSne) := by
  cases A with | mk ms ch chm =>
  cases ms with | mk sorts sms =>
  have hs : RELAT_1.restrict sorts S.carrier = sorts := by
    rw [← sms.2]; exact RELAT_1.th68 sms.1.1 (fun _ h => h)
  have hc : RELAT_1.restrict ch S.carrier' = ch := by
    rw [← chm.1.2]; exact RELAT_1.th68 chm.1.1.1 (fun _ h => h)
  unfold algOver
  dsimp only
  congr 1
  · congr 1; exact hs.symm
  · exact hc.symm

private theorem dom_sig_eq_dom_charact (U1 : UNIALG_1.UAStr.{u}) :
    RELAT_1.dom (UNIALG_1.signature U1) = RELAT_1.dom U1.charact := by
  rw [← FINSEQ_1.def3 (UNIALG_1.signature_isFinSequenceOf_NAT U1).1,
      ← FINSEQ_1.def3 U1.charact_isPFuncFinSequence.1, (UNIALG_1.def4 U1).1]

/-! ## Universal Algebra vs Many-Sorted Algebra Homomorphisms (`Def3`, `Th10`–`Th26`) -/

/-- `MSUHOM_1:10` (`Th10`) — if `U1, U2 are_similar`, then `MSSign U1 = MSSign U2`. -/
theorem th10 {U1 U2 : UNIALG_1.UAStr.{u}} (hsim : UNIALG_2.areSimilar U1 U2) :
    MSUALG_1.MSSign U1 = MSUALG_1.MSSign U2 := by
  have hsig : UNIALG_1.signature U1 = UNIALG_1.signature U2 := hsim
  unfold MSUALG_1.MSSign
  simp only [hsig]

/-- `MSUHOM_1:def 3` — `MSAlg h = 0 .--> h`. -/
noncomputable def MSAlgHom (h : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCOP_1.dotArrow (∅ : TarskiSet.{u}) h

/-- Coherence for `MSUHOM_1:def 3`: `MSAlg h` is a `ManySortedFunction` from `MSAlg U1` to
    `(MSAlg U2) Over (MSSign U1)`. -/
theorem MSAlgHom_isMSFunOf {U1 U2 : UNIALG_1.UAStr.{u}}
    (hU1 : UNIALG_1.isUniversalAlgebra U1) (hU2 : UNIALG_1.isUniversalAlgebra U2)
    (hsim : UNIALG_2.areSimilar U1 U2)
    {h : TarskiSet.{u}} (hh : FUNCT_2.isFunctionOf h U1.carrier U2.carrier) :
    MSUALG_3.isMSFunOf (MSUALG_1.MSAlg U1 hU1)
      (algOver MSUALG_1.singleton_zero_nonEmpty (MSUALG_1.MSAlg U2 hU2) (th10 hsim ▸ sigLe_refl (MSUALG_1.MSSign U1) MSUALG_1.singleton_zero_nonEmpty))
      (MSAlgHom h) := by
  refine ⟨⟨FUNCOP_1.dotArrow_isFunction ∅ h, (FUNCOP_1.th13 (TARSKI.singleton ∅) h).1⟩, fun i hi => ?_⟩
  have hi0 : i = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mp hi
  subst hi0
  unfold MSAlgHom algOver MSUALG_1.MSAlg MSUALG_1.MSSorts
  simp only
  rw [FUNCOP_1.th72, FUNCOP_1.th72,
      FUNCT_1.th49 (FUNCOP_1.dotArrow_isFunction ∅ U2.carrier).2 hi,
      FUNCOP_1.th72]
  exact hh

/-- `MSUHOM_1:11` (`Th11`) — for `o : OperSymbol of MSSign U1`, `(MSAlg h).(the_result_sort_of o) = h`. -/
theorem th11 {U1 : UNIALG_1.UAStr.{u}} {h o : TarskiSet.{u}}
    (ho : o ∈ (MSUALG_1.MSSign U1).carrier') :
    FUNCT_1.apply (MSAlgHom h) (MSUALG_1.theResultSortOf (MSUALG_1.MSSign U1) o) = h := by
  have hr : MSUALG_1.theResultSortOf (MSUALG_1.MSSign U1) o = (∅ : TarskiSet.{u}) :=
    (TARSKI.def1 _ _).mp (MSUALG_1.theResultSortOf_mem MSUALG_1.singleton_zero_nonEmpty ho)
  rw [hr]; unfold MSAlgHom; exact FUNCOP_1.th72 ∅ h

/-- `MSUHOM_1:12` (`Th12`) — `Den(o, MSAlg U1) = U1.charact.o`. -/
theorem th12 {U1 : UNIALG_1.UAStr.{u}} (hU1 : UNIALG_1.isUniversalAlgebra U1)
    (o : TarskiSet.{u}) :
    MSUALG_1.Den o (MSUALG_1.MSAlg U1 hU1) = FUNCT_1.apply U1.charact o := rfl

/-- `MSUHOM_1:13` (`Th13`) — `Den(o, MSAlg U1)` is an `operation of U1`. -/
theorem th13 {U1 : UNIALG_1.UAStr.{u}} (hU1 : UNIALG_1.isUniversalAlgebra U1)
    {o : TarskiSet.{u}} (ho : o ∈ (MSUALG_1.MSSign U1).carrier') :
    UNIALG_2.isOperation U1 (MSUALG_1.Den o (MSUALG_1.MSAlg U1 hU1)) := by
  have hdom_sig : RELAT_1.dom (UNIALG_1.signature U1) = RELAT_1.dom U1.charact :=
    dom_sig_eq_dom_charact U1
  have ho_ch : o ∈ RELAT_1.dom U1.charact := hdom_sig ▸ ho
  exact (FUNCT_1.def3 U1.charact_isPFuncFinSequence.1.1.2).mpr ⟨o, ho_ch, rfl⟩

/-- `MSUHOM_1:14` (`Th14`) — every `y ∈ Args(o, MSAlg U1)` is a `FinSequence of U1.carrier`. -/
theorem th14 {U1 : UNIALG_1.UAStr.{u}} (hU1 : UNIALG_1.isUniversalAlgebra U1)
    {o y : TarskiSet.{u}} (ho : o ∈ (MSUALG_1.MSSign U1).carrier')
    (hy : y ∈ MSUALG_1.Args o (MSUALG_1.MSAlg U1 hU1)) :
    FINSEQ_1.isFinSequenceOf U1.carrier y := by
  have h6 := MSUALG_3.th6 MSUALG_1.singleton_zero_nonEmpty ho hy
  have har_fs : FINSEQ_1.isFinSequenceOf (MSUALG_1.MSSign U1).carrier
      (MSUALG_1.theArityOf (MSUALG_1.MSSign U1) o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hy_fs : FINSEQ_1.isFinSequence y :=
    ⟨h6.1, FINSEQ_1.len (MSUALG_1.theArityOf (MSUALG_1.MSSign U1) o),
      FINSEQ_1.len_isNatural har_fs.1, h6.2.1.trans (FINSEQ_1.def3 har_fs.1).symm⟩
  refine ⟨hy_fs, fun z hz => ?_⟩
  rcases (FUNCT_1.def3 h6.1.2).mp hz with ⟨k, hk, rfl⟩
  have hkar : k ∈ RELAT_1.dom (MSUALG_1.theArityOf (MSUALG_1.MSSign U1) o) := h6.2.1 ▸ hk
  have hdom_comp : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf (MSUALG_1.MSSign U1) o)
      (MSUALG_1.MSAlg U1 hU1).Sorts) = RELAT_1.dom (MSUALG_1.theArityOf (MSUALG_1.MSSign U1) o) :=
    RELAT_1.th27 ((MSUALG_1.MSAlg U1 hU1).sorts_ms.2.symm ▸ har_fs.2)
  have hmem := h6.2.2 k (hdom_comp.symm ▸ hkar)
  rw [FUNCT_1.th12 har_fs.1.1.2 (MSUALG_1.MSAlg U1 hU1).sorts_ms.1.2 (hdom_comp.symm ▸ hkar)] at hmem
  have hs0 : FUNCT_1.apply (MSUALG_1.theArityOf (MSUALG_1.MSSign U1) o) k = (∅ : TarskiSet.{u}) :=
    (TARSKI.def1 _ _).mp (har_fs.2 _ ((FUNCT_1.def3 har_fs.1.1.2).mpr ⟨k, hkar, rfl⟩))
  rw [hs0] at hmem
  unfold MSUALG_1.MSAlg MSUALG_1.MSSorts at hmem
  simp only at hmem
  rw [FUNCOP_1.th72] at hmem
  exact hmem

/-- Helper: `Args(o, MSAlg U1) = dom (U1.charact.o)` for `o ∈ (MSSign U1).carrier'`. -/
private theorem args_eq_dom_charact {U1 : UNIALG_1.UAStr.{u}}
    (hU1 : UNIALG_1.isUniversalAlgebra U1) {o : TarskiSet.{u}}
    (ho : o ∈ (MSUALG_1.MSSign U1).carrier') :
    MSUALG_1.Args o (MSUALG_1.MSAlg U1 hU1) = RELAT_1.dom (FUNCT_1.apply U1.charact o) := by
  have hden := MSUALG_1.Den_isFunctionOf (A := MSUALG_1.MSAlg U1 hU1) ho
  have hres_ne : MSUALG_1.Result o (MSUALG_1.MSAlg U1 hU1) ≠ (∅ : TarskiSet.{u}) := by
    rw [MSUALG_1.Result_eq MSUALG_1.singleton_zero_nonEmpty ho]
    have hr0 : MSUALG_1.theResultSortOf (MSUALG_1.MSSign U1) o = (∅ : TarskiSet.{u}) :=
      (TARSKI.def1 _ _).mp (MSUALG_1.theResultSortOf_mem MSUALG_1.singleton_zero_nonEmpty ho)
    rw [hr0]; unfold MSUALG_1.MSAlg MSUALG_1.MSSorts; simp only [FUNCOP_1.th72]
    exact hU1.1
  exact (hden.2.1 hres_ne).symm

/-- `MSUHOM_1:15` (`Th15`) — for `U1, U2 are_similar`, `o : OperSymbol of MSSign U1`,
    `y ∈ Args(o, MSAlg U1)`, `(MSAlg h)#y = h * y`. -/
theorem th15 {U1 U2 : UNIALG_1.UAStr.{u}}
    (hU1 : UNIALG_1.isUniversalAlgebra U1) (hU2 : UNIALG_1.isUniversalAlgebra U2)
    (hsim : UNIALG_2.areSimilar U1 U2)
    {h o y : TarskiSet.{u}} (hh : FUNCT_2.isFunctionOf h U1.carrier U2.carrier)
    (ho : o ∈ (MSUALG_1.MSSign U1).carrier')
    (hy : y ∈ MSUALG_1.Args o (MSUALG_1.MSAlg U1 hU1)) :
    MSUALG_3.hashApp (S := MSUALG_1.MSSign U1) o (MSAlgHom h) y = RELAT_1.comp y h := by
  let S := MSUALG_1.MSSign U1
  let hSS : sigLe S (MSUALG_1.MSSign U2) := th10 hsim ▸ sigLe_refl S MSUALG_1.singleton_zero_nonEmpty
  let A2 := algOver MSUALG_1.singleton_zero_nonEmpty (MSUALG_1.MSAlg U2 hU2) hSS
  have hF := MSAlgHom_isMSFunOf hU1 hU2 hsim hh
  have hy_fs := th14 hU1 ho hy
  have h6y := MSUALG_3.th6 MSUALG_1.singleton_zero_nonEmpty ho hy
  have hcomp_mem : RELAT_1.comp y h ∈ MSUALG_1.Args o A2 := by
    rw [MSUALG_1.Args_eq ho]
    have har_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
      (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
    have hcomp_fun : FUNCT_1.isFunction (RELAT_1.comp (MSUALG_1.theArityOf S o) A2.Sorts) :=
      FUNCT_1.comp_isFunction har_fs.1.1 A2.sorts_ms.1
    have hdom_comp : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) A2.Sorts) =
        RELAT_1.dom (MSUALG_1.theArityOf S o) :=
      RELAT_1.th27 (A2.sorts_ms.2.symm ▸ har_fs.2)
    have hdom_yh : RELAT_1.dom (RELAT_1.comp y h) = RELAT_1.dom y :=
      RELAT_1.th27 ((hh.2.1 hU2.1).symm ▸ hy_fs.2)
    refine (CARD_3.def5 hcomp_fun (RELAT_1.comp y h)).mpr
      ⟨RELAT_1.comp y h, FUNCT_1.comp_isFunction hy_fs.1.1 hh.1.1, rfl,
        hdom_yh.trans (h6y.2.1.trans hdom_comp.symm), fun k hk => ?_⟩
    rw [hdom_comp] at hk
    have hky : k ∈ RELAT_1.dom y := h6y.2.1.symm ▸ hk
    rw [FUNCT_1.th12 hy_fs.1.1.2 hh.1.1.2 (hdom_yh.symm ▸ hky),
        FUNCT_1.th12 har_fs.1.1.2 A2.sorts_ms.1.2 (hdom_comp.symm ▸ hk)]
    have hs0 : FUNCT_1.apply (MSUALG_1.theArityOf S o) k = (∅ : TarskiSet.{u}) :=
      (TARSKI.def1 _ _).mp (har_fs.2 _ ((FUNCT_1.def3 har_fs.1.1.2).mpr ⟨k, hk, rfl⟩))
    rw [hs0]
    have hA2_0 : FUNCT_1.apply A2.Sorts ∅ = U2.carrier := by
      unfold A2 algOver MSUALG_1.MSAlg MSUALG_1.MSSorts; simp only
      have h0S : (∅ : TarskiSet.{u}) ∈ S.carrier := zero_mem_singleton
      rw [FUNCT_1.th49 (FUNCOP_1.dotArrow_isFunction ∅ U2.carrier).2 h0S, FUNCOP_1.th72]
    rw [hA2_0]
    exact FUNCT_2.th5 hh hU2.1 (hy_fs.2 _ ((FUNCT_1.def3 hy_fs.1.1.2).mpr ⟨k, hky, rfl⟩))
  symm
  refine (MSUALG_3.lm1 (U1 := MSUALG_1.MSAlg U1 hU1) (U2 := A2) MSUALG_1.singleton_zero_nonEmpty ho hF hy hcomp_mem).mpr
    fun k hk => ?_
  have hdom_yh : RELAT_1.dom (RELAT_1.comp y h) = RELAT_1.dom y :=
    RELAT_1.th27 ((hh.2.1 hU2.1).symm ▸ hy_fs.2)
  have har_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hs0 : FUNCT_1.apply (MSUALG_1.theArityOf S o) k = (∅ : TarskiSet.{u}) :=
    (TARSKI.def1 _ _).mp (har_fs.2 _ ((FUNCT_1.def3 har_fs.1.1.2).mpr ⟨k, h6y.2.1 ▸ hk, rfl⟩))
  rw [FUNCT_1.th12 hy_fs.1.1.2 hh.1.1.2 (hdom_yh.symm ▸ hk), hs0]
  unfold MSAlgHom; rw [FUNCOP_1.th72]

/-- Helper: `Den(o, (MSAlg U2) Over (MSSign U1)) = U2.charact.o`. -/
private theorem den_algOver_eq {U1 U2 : UNIALG_1.UAStr.{u}}
    (hU2 : UNIALG_1.isUniversalAlgebra U2)
    (hSS : sigLe (MSUALG_1.MSSign U1) (MSUALG_1.MSSign U2))
    {o : TarskiSet.{u}} (ho : o ∈ (MSUALG_1.MSSign U1).carrier') :
    MSUALG_1.Den o (algOver MSUALG_1.singleton_zero_nonEmpty (MSUALG_1.MSAlg U2 hU2) hSS) =
      FUNCT_1.apply U2.charact o := by
  unfold MSUALG_1.Den algOver MSUALG_1.MSAlg MSUALG_1.MSCharact
  simp only
  exact FUNCT_1.th49 U2.charact_isPFuncFinSequence.1.1.2 ho

/-- `MSUHOM_1:16` (`Th16`) — `h is_homomorphism U1, U2 → MSAlg h is_homomorphism MSAlg U1, (MSAlg U2 Over MSSign U1)`. -/
theorem th16 {U1 U2 : UNIALG_1.UAStr.{u}}
    (hU1 : UNIALG_1.isUniversalAlgebra U1) (hU2 : UNIALG_1.isUniversalAlgebra U2)
    {h : TarskiSet.{u}} (hh : FUNCT_2.isFunctionOf h U1.carrier U2.carrier)
    (hhom : ALG_1.isHomomorphism U1 U2 h) :
    MSUALG_3.isHomomorphism (MSUALG_1.MSAlg U1 hU1)
      (algOver MSUALG_1.singleton_zero_nonEmpty (MSUALG_1.MSAlg U2 hU2) (th10 hhom.1 ▸ sigLe_refl (MSUALG_1.MSSign U1) MSUALG_1.singleton_zero_nonEmpty))
      (MSAlgHom h) := by
  intro o ho _ x hx
  rw [th11 ho, th12 hU1 o, den_algOver_eq hU2 _ ho, th15 hU1 hU2 hhom.1 hh ho hx]
  have ho_ch : o ∈ RELAT_1.dom U1.charact := (dom_sig_eq_dom_charact U1) ▸ ho
  have hx_dom : x ∈ RELAT_1.dom (FUNCT_1.apply U1.charact o) := (args_eq_dom_charact hU1 ho) ▸ hx
  exact hhom.2 o ho_ch x (th14 hU1 ho hx) hx_dom

/-- `MSUHOM_1:17` (`Th17`) — `MSAlg h` is a `ManySortedSet of {0}`. -/
theorem th17 (h : TarskiSet.{u}) :
    PBOOLE.isManySortedSet (TARSKI.singleton (∅ : TarskiSet.{u})) (MSAlgHom h) :=
  ⟨FUNCOP_1.dotArrow_isFunction ∅ h, (FUNCOP_1.th13 (TARSKI.singleton ∅) h).1⟩

/-- `MSUHOM_1:18` (`Th18`) — `h is_epimorphism U1, U2 → MSAlg h is_epimorphism MSAlg U1, (MSAlg U2 Over MSSign U1)`. -/
theorem th18 {U1 U2 : UNIALG_1.UAStr.{u}}
    (hU1 : UNIALG_1.isUniversalAlgebra U1) (hU2 : UNIALG_1.isUniversalAlgebra U2)
    {h : TarskiSet.{u}} (hh : FUNCT_2.isFunctionOf h U1.carrier U2.carrier)
    (hepi : ALG_1.isEpimorphism U1 U2 h) :
    MSUALG_3.isEpimorphism (MSUALG_1.MSAlg U1 hU1)
      (algOver MSUALG_1.singleton_zero_nonEmpty (MSUALG_1.MSAlg U2 hU2) (th10 hepi.1.1 ▸ sigLe_refl (MSUALG_1.MSSign U1) MSUALG_1.singleton_zero_nonEmpty))
      (MSAlgHom h) := by
  refine ⟨th16 hU1 hU2 hh hepi.1, fun i hi => ?_⟩
  have hi0 : i = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mp hi
  subst hi0
  unfold MSAlgHom algOver MSUALG_1.MSAlg MSUALG_1.MSSorts; simp only
  rw [FUNCOP_1.th72,
      FUNCT_1.th49 (FUNCOP_1.dotArrow_isFunction ∅ U2.carrier).2 hi,
      FUNCOP_1.th72]
  exact hepi.2

/-- `MSUHOM_1:19` (`Th19`) — `h is_monomorphism U1, U2 → MSAlg h is_monomorphism MSAlg U1, (MSAlg U2 Over MSSign U1)`. -/
theorem th19 {U1 U2 : UNIALG_1.UAStr.{u}}
    (hU1 : UNIALG_1.isUniversalAlgebra U1) (hU2 : UNIALG_1.isUniversalAlgebra U2)
    {h : TarskiSet.{u}} (hh : FUNCT_2.isFunctionOf h U1.carrier U2.carrier)
    (hmono : ALG_1.isMonomorphism U1 U2 h) :
    MSUALG_3.isMonomorphism (MSUALG_1.MSAlg U1 hU1)
      (algOver MSUALG_1.singleton_zero_nonEmpty (MSUALG_1.MSAlg U2 hU2) (th10 hmono.1.1 ▸ sigLe_refl (MSUALG_1.MSSign U1) MSUALG_1.singleton_zero_nonEmpty))
      (MSAlgHom h) := by
  refine ⟨th16 hU1 hU2 hh hmono.1, fun i hi => ?_⟩
  unfold MSAlgHom at hi ⊢
  rw [FUNCOP_1.dotArrow, (FUNCOP_1.th13 (TARSKI.singleton ∅) h).1] at hi
  have hi0 : i = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mp hi
  subst hi0
  rw [FUNCOP_1.th72]
  exact hmono.2

/-- `MSUHOM_1:20` (`Th20`) — `h is_isomorphism U1, U2 → MSAlg h is_isomorphism MSAlg U1, (MSAlg U2 Over MSSign U1)`. -/
theorem th20 {U1 U2 : UNIALG_1.UAStr.{u}}
    (hU1 : UNIALG_1.isUniversalAlgebra U1) (hU2 : UNIALG_1.isUniversalAlgebra U2)
    {h : TarskiSet.{u}} (hh : FUNCT_2.isFunctionOf h U1.carrier U2.carrier)
    (hiso : ALG_1.isIsomorphism U1 U2 h) :
    MSUALG_3.isIsomorphism (MSUALG_1.MSAlg U1 hU1)
      (algOver MSUALG_1.singleton_zero_nonEmpty (MSUALG_1.MSAlg U2 hU2) (th10 hiso.1.1.1 ▸ sigLe_refl (MSUALG_1.MSSign U1) MSUALG_1.singleton_zero_nonEmpty))
      (MSAlgHom h) :=
  ⟨th18 hU1 hU2 hh hiso.2, th19 hU1 hU2 hh hiso.1⟩

/-- `MSUHOM_1:21` (`Th21`) — converse of `Th16`: for `U1, U2 are_similar`,
    `MSAlg h is_homomorphism → h is_homomorphism U1, U2`. -/
theorem th21 {U1 U2 : UNIALG_1.UAStr.{u}}
    (hU1 : UNIALG_1.isUniversalAlgebra U1) (hU2 : UNIALG_1.isUniversalAlgebra U2)
    (hsim : UNIALG_2.areSimilar U1 U2)
    {h : TarskiSet.{u}} (hh : FUNCT_2.isFunctionOf h U1.carrier U2.carrier)
    (hhom : MSUALG_3.isHomomorphism (MSUALG_1.MSAlg U1 hU1)
      (algOver MSUALG_1.singleton_zero_nonEmpty (MSUALG_1.MSAlg U2 hU2) (th10 hsim ▸ sigLe_refl (MSUALG_1.MSSign U1) MSUALG_1.singleton_zero_nonEmpty))
      (MSAlgHom h)) :
    ALG_1.isHomomorphism U1 U2 h := by
  refine ⟨hsim, fun n hn x _ hxd => ?_⟩
  have ho : n ∈ (MSUALG_1.MSSign U1).carrier' := by
    change n ∈ RELAT_1.dom (UNIALG_1.signature U1)
    rw [dom_sig_eq_dom_charact U1]; exact hn
  have hx : x ∈ MSUALG_1.Args n (MSUALG_1.MSAlg U1 hU1) := (args_eq_dom_charact hU1 ho).symm ▸ hxd
  have hAne : MSUALG_1.Args n (MSUALG_1.MSAlg U1 hU1) ≠ (∅ : TarskiSet.{u}) :=
    fun he => not_mem_empty x (he ▸ hx)
  have heq := hhom n ho hAne x hx
  rw [th11 ho, th12 hU1 n, den_algOver_eq hU2 _ ho, th15 hU1 hU2 hsim hh ho hx] at heq
  exact heq

/-- `MSUHOM_1:22` (`Th22`) — converse of `Th18`. -/
theorem th22 {U1 U2 : UNIALG_1.UAStr.{u}}
    (hU1 : UNIALG_1.isUniversalAlgebra U1) (hU2 : UNIALG_1.isUniversalAlgebra U2)
    (hsim : UNIALG_2.areSimilar U1 U2)
    {h : TarskiSet.{u}} (hh : FUNCT_2.isFunctionOf h U1.carrier U2.carrier)
    (hepi : MSUALG_3.isEpimorphism (MSUALG_1.MSAlg U1 hU1)
      (algOver MSUALG_1.singleton_zero_nonEmpty (MSUALG_1.MSAlg U2 hU2) (th10 hsim ▸ sigLe_refl (MSUALG_1.MSSign U1) MSUALG_1.singleton_zero_nonEmpty))
      (MSAlgHom h)) :
    ALG_1.isEpimorphism U1 U2 h := by
  refine ⟨th21 hU1 hU2 hsim hh hepi.1, ?_⟩
  have h0S : (∅ : TarskiSet.{u}) ∈ (MSUALG_1.MSSign U1).carrier := zero_mem_singleton
  have h0 := hepi.2 ∅ h0S
  unfold MSAlgHom algOver MSUALG_1.MSAlg MSUALG_1.MSSorts at h0; simp only at h0
  rw [FUNCOP_1.th72,
      FUNCT_1.th49 (FUNCOP_1.dotArrow_isFunction ∅ U2.carrier).2 h0S,
      FUNCOP_1.th72] at h0
  exact h0

/-- `MSUHOM_1:23` (`Th23`) — converse of `Th19`. -/
theorem th23 {U1 U2 : UNIALG_1.UAStr.{u}}
    (hU1 : UNIALG_1.isUniversalAlgebra U1) (hU2 : UNIALG_1.isUniversalAlgebra U2)
    (hsim : UNIALG_2.areSimilar U1 U2)
    {h : TarskiSet.{u}} (hh : FUNCT_2.isFunctionOf h U1.carrier U2.carrier)
    (hmono : MSUALG_3.isMonomorphism (MSUALG_1.MSAlg U1 hU1)
      (algOver MSUALG_1.singleton_zero_nonEmpty (MSUALG_1.MSAlg U2 hU2) (th10 hsim ▸ sigLe_refl (MSUALG_1.MSSign U1) MSUALG_1.singleton_zero_nonEmpty))
      (MSAlgHom h)) :
    ALG_1.isMonomorphism U1 U2 h := by
  refine ⟨th21 hU1 hU2 hsim hh hmono.1, ?_⟩
  have h0 := hmono.2 ∅ (by unfold MSAlgHom FUNCOP_1.dotArrow; rw [(FUNCOP_1.th13 (TARSKI.singleton ∅) h).1]; exact zero_mem_singleton)
  unfold MSAlgHom at h0; rw [FUNCOP_1.th72] at h0
  exact h0

/-- `MSUHOM_1:24` (`Th24`) — converse of `Th20`. -/
theorem th24 {U1 U2 : UNIALG_1.UAStr.{u}}
    (hU1 : UNIALG_1.isUniversalAlgebra U1) (hU2 : UNIALG_1.isUniversalAlgebra U2)
    (hsim : UNIALG_2.areSimilar U1 U2)
    {h : TarskiSet.{u}} (hh : FUNCT_2.isFunctionOf h U1.carrier U2.carrier)
    (hiso : MSUALG_3.isIsomorphism (MSUALG_1.MSAlg U1 hU1)
      (algOver MSUALG_1.singleton_zero_nonEmpty (MSUALG_1.MSAlg U2 hU2) (th10 hsim ▸ sigLe_refl (MSUALG_1.MSSign U1) MSUALG_1.singleton_zero_nonEmpty))
      (MSAlgHom h)) :
    ALG_1.isIsomorphism U1 U2 h :=
  ⟨th23 hU1 hU2 hsim hh hiso.2, th22 hU1 hU2 hsim hh hiso.1⟩

/-- `MSUHOM_1:25` (`Th25`) — `MSAlg (id U1.carrier) = id (Sorts of MSAlg U1)`. -/
theorem th25 {U1 : UNIALG_1.UAStr.{u}} (hU1 : UNIALG_1.isUniversalAlgebra U1) :
    MSAlgHom (RELAT_1.id U1.carrier) =
      MSUALG_3.msId (MSUALG_1.MSSign U1).carrier (MSUALG_1.MSAlg U1 hU1).Sorts := by
  have hL : PBOOLE.isManySortedSet (TARSKI.singleton ∅) (MSAlgHom (RELAT_1.id U1.carrier)) :=
    th17 _
  have hR := MSUALG_3.msId_isMSFunOf (MSUALG_1.MSSign U1).carrier (MSUALG_1.MSAlg U1 hU1).sorts_ms
  refine FUNCT_1.th2 hL.1 hR.1.1 (hL.2.trans hR.1.2.symm) fun i hi => ?_
  rw [hL.2] at hi
  have hi0 : i = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mp hi
  subst hi0
  have h0S : (∅ : TarskiSet.{u}) ∈ (MSUALG_1.MSSign U1).carrier := zero_mem_singleton
  unfold MSAlgHom; rw [FUNCOP_1.th72, MSUALG_3.def1 h0S]
  unfold MSUALG_1.MSAlg MSUALG_1.MSSorts; simp only [FUNCOP_1.th72]

/-- `MSUHOM_1:26` (`Th26`) — `(MSAlg h2) ** (MSAlg h1) = MSAlg (h2 * h1)`. -/
theorem th26 (h1 h2 : TarskiSet.{u}) :
    PBOOLE.msComp (MSAlgHom h2) (MSAlgHom h1) = MSAlgHom (RELAT_1.comp h1 h2) := by
  have h1m := th17 h1
  have h2m := th17 h2
  have hR := th17 (RELAT_1.comp h1 h2)
  have hL_fun := PBOOLE.msComp_isFunction (MSAlgHom h2) (MSAlgHom h1)
  have hd19 := PBOOLE.def19 (MSAlgHom h2) (MSAlgHom h1)
  have hL_dom : RELAT_1.dom (PBOOLE.msComp (MSAlgHom h2) (MSAlgHom h1)) =
      TARSKI.singleton (∅ : TarskiSet.{u}) := by
    rw [hd19.1, h2m.2, h1m.2]
    exact XBOOLE_1.th28 (fun _ h => h)
  refine FUNCT_1.th2 hL_fun hR.1 (hL_dom.trans hR.2.symm) fun i hi => ?_
  rw [hL_dom] at hi
  have hi0 : i = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mp hi
  subst hi0
  rw [hd19.2 ∅ (hL_dom.symm ▸ zero_mem_singleton)]
  unfold MSAlgHom; rw [FUNCOP_1.th72, FUNCOP_1.th72, FUNCOP_1.th72]

end MSUHOM_1
