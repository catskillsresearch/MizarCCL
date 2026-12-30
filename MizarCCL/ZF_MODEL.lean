module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.ENUMSET1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.ORDINAL1
public import MizarCCL.ZF_LANG

@[expose] public section

/-!
# ZF_MODEL: Models and Satisfiability. Defining by Structural Induction and Free Variables in ZF-formulae

Translation of Mizar MML article `ZF_MODEL` (by Grzegorz Bancerek, 1989)
(`vendor/mml/zf_model.miz`).

Covers:
- 4 structural recursion schemes on ZF-formulae: `sch_ZFschex`, `sch_ZFschuniq`,
  `sch_ZFschresult`, `sch_ZFschproperty`.
- 12 definitions: `Free` (`Def1`), `VAL` (`Def2`), `St` (`Def3`),
  `satisfies` (`D, f |= H`, `Def4`), `models` (`E |= H`, `Def5`),
  `theAxiomOfExtensionality` (`Def6`), `theAxiomOfPairs` (`Def7`),
  `theAxiomOfUnions` (`Def8`), `theAxiomOfInfinity` (`Def9`),
  `theAxiomOfPowerSets` (`Def10`), `theAxiomOfSubstitutionFor` (`Def11`),
  `isBeingAModelOfZF` (`Def12`).
- 2 redefinitions (`Free_subset_VAR`, `St_subset_VAL`) and 1 registration (`VAL_nonempty`).
- All 23 theorems (`th1`–`th23`).
-/

namespace ZF_MODEL

open TARSKI Classical

-- ============================================================================
-- Internal helpers
-- ============================================================================

private theorem pair_eq_iff {a b c d : TarskiSet.{u}} :
    TARSKI.pair a b = TARSKI.pair c d ↔ a = c ∧ b = d :=
  ⟨XTUPLE_0.th1, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

private theorem union_singleton (a : TarskiSet.{u}) :
    TARSKI.union (TARSKI.singleton a) = a := by
  apply TARSKI.th1; intro z
  constructor
  · intro hz
    obtain ⟨Y, hY1, hY2⟩ := (TARSKI.def4 _ _).mp hz
    rw [(TARSKI.def1 _ _).mp hY2] at hY1; exact hY1
  · intro hz
    exact (TARSKI.def4 _ _).mpr ⟨a, hz, (TARSKI.def1 _ _).mpr rfl⟩

private theorem union_upair (a b : TarskiSet.{u}) :
    TARSKI.union (TARSKI.upair a b) = XBOOLE_0.unionSet a b := by
  apply TARSKI.th1; intro z
  constructor
  · intro hz
    obtain ⟨Y, hY1, hY2⟩ := (TARSKI.def4 _ _).mp hz
    rcases (TARSKI.def2 _ _ _).mp hY2 with rfl | rfl
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hY1)
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hY1)
  · intro hz
    rcases (XBOOLE_0.def3 _ _ _).mp hz with h | h
    · exact (TARSKI.def4 _ _).mpr ⟨a, h, (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩
    · exact (TARSKI.def4 _ _).mpr ⟨b, h, (TARSKI.def2 _ _ _).mpr (Or.inr rfl)⟩

/-- Helper: valuation equivalence between `FUNCT_2.isFunctionOf f VAR D` and `f ∈ VAL D` when `D ≠ ∅`. -/
private theorem isFunctionOf_iff_mem_Funcs {D f : TarskiSet.{u}} (hD : D ≠ ∅) :
    FUNCT_2.isFunctionOf f ZF_LANG.VAR D ↔ f ∈ FUNCT_2.Funcs ZF_LANG.VAR D := by
  constructor
  · intro hf
    exact FUNCT_2.th8 hf (fun h0 => False.elim (hD h0))
  · exact FUNCT_2.th66

/-- Helper: update a valuation `f : VAR → E` at a single variable `x` to value `a ∈ E`. -/
private theorem update_val_exists {E f x a : TarskiSet.{u}} (hE : E ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) (ha : a ∈ E) :
    ∃ g : TarskiSet.{u}, FUNCT_2.isFunctionOf g ZF_LANG.VAR E ∧
      ∀ y, ZF_LANG.isVariable y →
        FUNCT_1.apply g y = (if y = x then a else FUNCT_1.apply f y) := by
  have hf_mem := (isFunctionOf_iff_mem_Funcs hE).mp hf
  obtain ⟨_, hffun, rfl, hfdom, hfrng⟩ := (FUNCT_2.def2 ZF_LANG.VAR E f).mp hf_mem
  let val : TarskiSet.{u} → TarskiSet.{u} := fun y => if y = x then a else FUNCT_1.apply f y
  obtain ⟨g, hgfun, hgdom, hgapp⟩ := FUNCT_1.sch_Lambda ZF_LANG.VAR val
  have hgrng : RELAT_1.rng g ⊆ E := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 hgfun.2).mp hz
    rw [hgapp y (hgdom ▸ hy)]; simp only [val]
    by_cases hyx : y = x
    · simp only [hyx, ↓reduceIte]; exact ha
    · simp only [hyx, ↓reduceIte]
      have hyf : y ∈ RELAT_1.dom f := hfdom.symm ▸ (hgdom ▸ hy)
      exact hfrng _ ((FUNCT_1.def3 hffun.2).mpr ⟨y, hyf, rfl⟩)
  have hg_of : FUNCT_2.isFunctionOf g ZF_LANG.VAR E :=
    (isFunctionOf_iff_mem_Funcs hE).mpr ((FUNCT_2.def2 ZF_LANG.VAR E g).mpr ⟨g, hgfun, rfl, hgdom, hgrng⟩)
  exact ⟨g, hg_of, fun y hy => by rw [hgapp y hy]⟩

-- Disjointness helpers for ZF formula kinds (from ZF_LANG.th18-th22)
private theorem num0_ne_1 : (ZF_LANG.num0 : TarskiSet.{u}) ≠ ZF_LANG.num1 := by
  intro h
  have h1 : (ZF_LANG.num1 : TarskiSet.{u}) = ORDINAL1.succ ZF_LANG.num0 := by
    apply TARSKI.th1; intro x
    simp only [ZF_LANG.num1, ZF_LANG.num0, FUNCT_3.one, ORDINAL1.th8, XBOOLE_0.empty_iff, false_or, TARSKI.def1]
  have h0in1 : (ZF_LANG.num0 : TarskiSet.{u}) ∈ ZF_LANG.num1 := h1 ▸ ORDINAL1.th6 ZF_LANG.num0
  rw [← h] at h0in1
  exact (XBOOLE_0.empty_iff ZF_LANG.num0).mp h0in1

private theorem ord_lt_ne {a b : TarskiSet.{u}} (h : a ∈ b) : a ≠ b :=
  fun heq => ORDINAL1.th5 (heq ▸ h) (fun _ hx => hx)

private theorem head_disjoint_0_1 {H : TarskiSet.{u}} (h1 : ZF_LANG.isBeingEquality H) (h2 : ZF_LANG.isBeingMembership H) : False :=
  num0_ne_1 ((ZF_LANG.th18 h1).symm.trans (ZF_LANG.th19 h2))

private theorem head_disjoint_0_2 {H : TarskiSet.{u}} (h1 : ZF_LANG.isBeingEquality H) (h2 : ZF_LANG.isNegative H) : False := by
  have heq := (ZF_LANG.th18 h1).symm.trans (ZF_LANG.th20 h2)
  have hm : (ZF_LANG.num1 : TarskiSet.{u}) ∈ ZF_LANG.num2 := ORDINAL1.th6 ZF_LANG.num1
  rw [← heq] at hm; exact (XBOOLE_0.empty_iff _).mp hm

private theorem head_disjoint_0_3 {H : TarskiSet.{u}} (h1 : ZF_LANG.isBeingEquality H) (h2 : ZF_LANG.isConjunctive H) : False := by
  have heq := (ZF_LANG.th18 h1).symm.trans (ZF_LANG.th21 h2)
  have hm : (ZF_LANG.num2 : TarskiSet.{u}) ∈ ZF_LANG.num3 := ORDINAL1.th6 ZF_LANG.num2
  rw [← heq] at hm; exact (XBOOLE_0.empty_iff _).mp hm

private theorem head_disjoint_0_4 {H : TarskiSet.{u}} (h1 : ZF_LANG.isBeingEquality H) (h2 : ZF_LANG.isUniversal H) : False := by
  have heq := (ZF_LANG.th18 h1).symm.trans (ZF_LANG.th22 h2)
  have hm : (ZF_LANG.num3 : TarskiSet.{u}) ∈ ZF_LANG.num4 := ORDINAL1.th6 ZF_LANG.num3
  rw [← heq] at hm; exact (XBOOLE_0.empty_iff _).mp hm

private theorem head_disjoint_1_2 {H : TarskiSet.{u}} (h1 : ZF_LANG.isBeingMembership H) (h2 : ZF_LANG.isNegative H) : False :=
  ord_lt_ne (ORDINAL1.th6 ZF_LANG.num1) ((ZF_LANG.th19 h1).symm.trans (ZF_LANG.th20 h2))

private theorem head_disjoint_1_3 {H : TarskiSet.{u}} (h1 : ZF_LANG.isBeingMembership H) (h2 : ZF_LANG.isConjunctive H) : False :=
  ord_lt_ne ((ORDINAL1.natural_isOrdinal ZF_LANG.num3_isNat).1 ZF_LANG.num2 (ORDINAL1.th6 ZF_LANG.num2) ZF_LANG.num1 (ORDINAL1.th6 ZF_LANG.num1))
    ((ZF_LANG.th19 h1).symm.trans (ZF_LANG.th21 h2))

private theorem head_disjoint_1_4 {H : TarskiSet.{u}} (h1 : ZF_LANG.isBeingMembership H) (h2 : ZF_LANG.isUniversal H) : False := by
  have h13 : (ZF_LANG.num1 : TarskiSet.{u}) ∈ ZF_LANG.num3 :=
    (ORDINAL1.natural_isOrdinal ZF_LANG.num3_isNat).1 ZF_LANG.num2 (ORDINAL1.th6 ZF_LANG.num2) ZF_LANG.num1 (ORDINAL1.th6 ZF_LANG.num1)
  have h14 : (ZF_LANG.num1 : TarskiSet.{u}) ∈ ZF_LANG.num4 :=
    (ORDINAL1.natural_isOrdinal ZF_LANG.num4_isNat).1 ZF_LANG.num3 (ORDINAL1.th6 ZF_LANG.num3) ZF_LANG.num1 h13
  exact ord_lt_ne h14 ((ZF_LANG.th19 h1).symm.trans (ZF_LANG.th22 h2))

private theorem head_disjoint_2_3 {H : TarskiSet.{u}} (h1 : ZF_LANG.isNegative H) (h2 : ZF_LANG.isConjunctive H) : False :=
  ord_lt_ne (ORDINAL1.th6 ZF_LANG.num2) ((ZF_LANG.th20 h1).symm.trans (ZF_LANG.th21 h2))

private theorem head_disjoint_2_4 {H : TarskiSet.{u}} (h1 : ZF_LANG.isNegative H) (h2 : ZF_LANG.isUniversal H) : False :=
  ord_lt_ne ((ORDINAL1.natural_isOrdinal ZF_LANG.num4_isNat).1 ZF_LANG.num3 (ORDINAL1.th6 ZF_LANG.num3) ZF_LANG.num2 (ORDINAL1.th6 ZF_LANG.num2))
    ((ZF_LANG.th20 h1).symm.trans (ZF_LANG.th22 h2))

private theorem head_disjoint_3_4 {H : TarskiSet.{u}} (h1 : ZF_LANG.isConjunctive H) (h2 : ZF_LANG.isUniversal H) : False :=
  ord_lt_ne (ORDINAL1.th6 ZF_LANG.num3) ((ZF_LANG.th21 h1).symm.trans (ZF_LANG.th22 h2))

-- Destructor well-typedness and inversion helpers
private theorem theArgumentOf_isZF {H : TarskiSet.{u}} (h : ZF_LANG.isNegative H) :
    ZF_LANG.isZFFormula (ZF_LANG.theArgumentOf H) := by
  have hspec := Classical.choose_spec h
  simpa only [ZF_LANG.theArgumentOf, h, ↓reduceDIte] using hspec.1

private theorem theArgumentOf_neg {H : TarskiSet.{u}} (h : ZF_LANG.isZFFormula H) :
    ZF_LANG.theArgumentOf (ZF_LANG.negForm H) = H :=
  ZF_LANG.theArgumentOf_eq h rfl

private theorem theLeftRight_conj_eq {F G : TarskiSet.{u}}
    (hF : ZF_LANG.isZFFormula F) (hG : ZF_LANG.isZFFormula G) :
    ZF_LANG.theLeftArgumentOf (ZF_LANG.conjForm F G) = F ∧
    ZF_LANG.theRightArgumentOf (ZF_LANG.conjForm F G) = G := by
  have hC : ZF_LANG.isConjunctive (ZF_LANG.conjForm F G) := ⟨F, G, hF, hG, rfl⟩
  have ⟨hL, hR, heq⟩ := ZF_LANG.theLeftRight_conj hC
  exact ZF_LANG.th30 hL hR hF hG heq

private theorem boundScope_univ_eq {x H : TarskiSet.{u}}
    (hx : ZF_LANG.isVariable x) (hH : ZF_LANG.isZFFormula H) :
    ZF_LANG.boundIn (ZF_LANG.allForm x H) = x ∧
    ZF_LANG.theScopeOf (ZF_LANG.allForm x H) = H := by
  have hU : ZF_LANG.isUniversal (ZF_LANG.allForm x H) := ⟨x, H, hx, hH, rfl⟩
  have ⟨hB, hS, heq⟩ := ZF_LANG.boundScope_univ hU
  exact ZF_LANG.th3 hS.1.1 hH.1.1 heq

private theorem allForm2_zf {x y H : TarskiSet.{u}}
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) (hH : ZF_LANG.isZFFormula H) :
    ZF_LANG.isZFFormula (ZF_LANG.allForm2 x y H) :=
  ZF_LANG.reg_allForm_zf hx (ZF_LANG.reg_allForm_zf hy hH)

private theorem exForm2_zf {x y H : TarskiSet.{u}}
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) (hH : ZF_LANG.isZFFormula H) :
    ZF_LANG.isZFFormula (ZF_LANG.exForm2 x y H) :=
  ZF_LANG.exForm_zf hx (ZF_LANG.exForm_zf hy hH)

-- ============================================================================
-- Structural Recursion Schemes on ZF-formulae (4 schemes)
-- ============================================================================

/-- Graph predicate used across the four structural recursion schemes in `ZF_MODEL`. -/
def isZFRecGraph
    (F1 F2 : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (F3 : TarskiSet.{u} → TarskiSet.{u})
    (F4 : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (F5 : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (A : TarskiSet.{u}) : Prop :=
  (∀ x y, ZF_LANG.isVariable x → ZF_LANG.isVariable y →
    TARSKI.pair (ZF_LANG.eqForm x y) (F1 x y) ∈ A ∧
    TARSKI.pair (ZF_LANG.inForm x y) (F2 x y) ∈ A) ∧
  ∀ H a, ZF_LANG.isZFFormula H → TARSKI.pair H a ∈ A →
    (ZF_LANG.isBeingEquality H → a = F1 (ZF_LANG.Var1 H) (ZF_LANG.Var2 H)) ∧
    (ZF_LANG.isBeingMembership H → a = F2 (ZF_LANG.Var1 H) (ZF_LANG.Var2 H)) ∧
    (ZF_LANG.isNegative H → ∃ b, a = F3 b ∧ TARSKI.pair (ZF_LANG.theArgumentOf H) b ∈ A) ∧
    (ZF_LANG.isConjunctive H → ∃ b c, a = F4 b c ∧
      TARSKI.pair (ZF_LANG.theLeftArgumentOf H) b ∈ A ∧
      TARSKI.pair (ZF_LANG.theRightArgumentOf H) c ∈ A) ∧
    (ZF_LANG.isUniversal H → ∃ b, a = F5 (ZF_LANG.boundIn H) b ∧
      TARSKI.pair (ZF_LANG.theScopeOf H) b ∈ A)

private theorem isZFRecGraph_union
    {F1 F2 : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {F3 : TarskiSet.{u} → TarskiSet.{u}}
    {F4 : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {F5 : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {A1 A2 : TarskiSet.{u}}
    (h1 : isZFRecGraph F1 F2 F3 F4 F5 A1) (h2 : isZFRecGraph F1 F2 F3 F4 F5 A2) :
    isZFRecGraph F1 F2 F3 F4 F5 (XBOOLE_0.unionSet A1 A2) := by
  refine ⟨fun x y hx hy => ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inl (h1.1 x y hx hy).1),
                           (XBOOLE_0.def3 _ _ _).mpr (Or.inl (h1.1 x y hx hy).2)⟩, ?_⟩
  intro H a hH ha
  rcases (XBOOLE_0.def3 _ _ _).mp ha with ha1 | ha2
  · have h := h1.2 H a hH ha1
    refine ⟨h.1, h.2.1,
      fun hn => let ⟨b, hb1, hb2⟩ := h.2.2.1 hn; ⟨b, hb1, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hb2)⟩,
      fun hc => let ⟨b, c, hbc, hb, hc'⟩ := h.2.2.2.1 hc; ⟨b, c, hbc, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hb), (XBOOLE_0.def3 _ _ _).mpr (Or.inl hc')⟩,
      fun hu => let ⟨b, hb1, hb2⟩ := h.2.2.2.2 hu; ⟨b, hb1, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hb2)⟩⟩
  · have h := h2.2 H a hH ha2
    refine ⟨h.1, h.2.1,
      fun hn => let ⟨b, hb1, hb2⟩ := h.2.2.1 hn; ⟨b, hb1, (XBOOLE_0.def3 _ _ _).mpr (Or.inr hb2)⟩,
      fun hc => let ⟨b, c, hbc, hb, hc'⟩ := h.2.2.2.1 hc; ⟨b, c, hbc, (XBOOLE_0.def3 _ _ _).mpr (Or.inr hb), (XBOOLE_0.def3 _ _ _).mpr (Or.inr hc')⟩,
      fun hu => let ⟨b, hb1, hb2⟩ := h.2.2.2.2 hu; ⟨b, hb1, (XBOOLE_0.def3 _ _ _).mpr (Or.inr hb2)⟩⟩

/-- Helper: construct the base graph containing all atomic formulas. -/
private theorem atomic_graph_exists
    (F1 F2 : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (F3 : TarskiSet.{u} → TarskiSet.{u})
    (F4 : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (F5 : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}) :
    ∃ A0 : TarskiSet.{u}, isZFRecGraph F1 F2 F3 F4 F5 A0 := by
  have hEq : ∃ X : TarskiSet.{u}, ∀ z, z ∈ X ↔ ∃ p, p ∈ ZFMISC_1.product ZF_LANG.VAR ZF_LANG.VAR ∧
      z = TARSKI.pair (ZF_LANG.eqForm (XTUPLE_0.fst p) (XTUPLE_0.snd p))
                      (F1 (XTUPLE_0.fst p) (XTUPLE_0.snd p)) := by
    refine TARSKI.sch1 (ZFMISC_1.product ZF_LANG.VAR ZF_LANG.VAR)
      (fun p z => z = TARSKI.pair (ZF_LANG.eqForm (XTUPLE_0.fst p) (XTUPLE_0.snd p))
                                  (F1 (XTUPLE_0.fst p) (XTUPLE_0.snd p))) ?_
    intro _ _ _ h1 h2; exact h1.trans h2.symm
  have hIn : ∃ X : TarskiSet.{u}, ∀ z, z ∈ X ↔ ∃ p, p ∈ ZFMISC_1.product ZF_LANG.VAR ZF_LANG.VAR ∧
      z = TARSKI.pair (ZF_LANG.inForm (XTUPLE_0.fst p) (XTUPLE_0.snd p))
                      (F2 (XTUPLE_0.fst p) (XTUPLE_0.snd p)) := by
    refine TARSKI.sch1 (ZFMISC_1.product ZF_LANG.VAR ZF_LANG.VAR)
      (fun p z => z = TARSKI.pair (ZF_LANG.inForm (XTUPLE_0.fst p) (XTUPLE_0.snd p))
                                  (F2 (XTUPLE_0.fst p) (XTUPLE_0.snd p))) ?_
    intro _ _ _ h1 h2; exact h1.trans h2.symm
  obtain ⟨Aeq, hAeq⟩ := hEq
  obtain ⟨Ain, hAin⟩ := hIn
  refine ⟨XBOOLE_0.unionSet Aeq Ain, ?_, ?_⟩
  · intro x y hx hy
    have hp : TARSKI.pair x y ∈ ZFMISC_1.product ZF_LANG.VAR ZF_LANG.VAR :=
      (ZFMISC_1.def2 _ _ _).mpr ⟨x, y, hx, hy, rfl⟩
    refine ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inl ((hAeq _).mpr ⟨TARSKI.pair x y, hp, by
              rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]⟩)),
            (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((hAin _).mpr ⟨TARSKI.pair x y, hp, by
              rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]⟩))⟩
  · intro H a _ ha
    rcases (XBOOLE_0.def3 _ _ _).mp ha with h1 | h2
    · obtain ⟨p, hp, hpeq⟩ := (hAeq _).mp h1
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hpeq
      obtain ⟨hHeq, haeq⟩ := pair_eq_iff.mp hpeq
      subst hHeq; subst haeq
      have hBE : ZF_LANG.isBeingEquality (ZF_LANG.eqForm x y) := ⟨x, y, hx, hy, rfl⟩
      refine ⟨fun _ => ?_, fun hM => False.elim (head_disjoint_0_1 hBE hM),
              fun hN => False.elim (head_disjoint_0_2 hBE hN),
              fun hC => False.elim (head_disjoint_0_3 hBE hC),
              fun hU => False.elim (head_disjoint_0_4 hBE hU)⟩
      obtain ⟨hx', hy'⟩ := ZF_LANG.th1 (ZF_LANG.th36 hBE).symm
      rw [hx', hy']
    · obtain ⟨p, hp, hpeq⟩ := (hAin _).mp h2
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hpeq
      obtain ⟨hHeq, haeq⟩ := pair_eq_iff.mp hpeq
      subst hHeq; subst haeq
      have hBM : ZF_LANG.isBeingMembership (ZF_LANG.inForm x y) := ⟨x, y, hx, hy, rfl⟩
      refine ⟨fun hE => False.elim (head_disjoint_0_1 hE hBM), fun _ => ?_,
              fun hN => False.elim (head_disjoint_1_2 hBM hN),
              fun hC => False.elim (head_disjoint_1_3 hBM hC),
              fun hU => False.elim (head_disjoint_1_4 hBM hU)⟩
      obtain ⟨hx', hy'⟩ := ZF_LANG.th2 (ZF_LANG.th37 hBM).symm
      rw [hx', hy']

/-- `ZF_MODEL:sch ZFschex` — existence of a recursion graph for any ZF-formula `H`. -/
theorem sch_ZFschex
    (F1 F2 : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (F3 : TarskiSet.{u} → TarskiSet.{u})
    (F4 : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (F5 : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    {H0 : TarskiSet.{u}} (hH0 : ZF_LANG.isZFFormula H0) :
    ∃ a A : TarskiSet.{u}, isZFRecGraph F1 F2 F3 F4 F5 A ∧ TARSKI.pair H0 a ∈ A := by
  refine ZF_LANG.WFF_ind (fun F => ∃ a A, isZFRecGraph F1 F2 F3 F4 F5 A ∧ TARSKI.pair F a ∈ A)
    ?_ ?_ ?_ ?_ ?_ H0 hH0.2
  · intro x y hx hy
    obtain ⟨A0, hA0⟩ := atomic_graph_exists F1 F2 F3 F4 F5
    exact ⟨F1 x y, A0, hA0, (hA0.1 x y hx hy).1⟩
  · intro x y hx hy
    obtain ⟨A0, hA0⟩ := atomic_graph_exists F1 F2 F3 F4 F5
    exact ⟨F2 x y, A0, hA0, (hA0.1 x y hx hy).2⟩
  · intro H hHwff ⟨a, A, hA, hHa⟩
    have hH := ZF_LANG.th4.mpr hHwff
    refine ⟨F3 a, XBOOLE_0.unionSet A (TARSKI.singleton (TARSKI.pair (ZF_LANG.negForm H) (F3 a))), ?_,
            (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))⟩
    refine ⟨fun x y hx hy => ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inl (hA.1 x y hx hy).1),
                             (XBOOLE_0.def3 _ _ _).mpr (Or.inl (hA.1 x y hx hy).2)⟩, ?_⟩
    intro F b hF hFb
    rcases (XBOOLE_0.def3 _ _ _).mp hFb with h1 | h2
    · have h := hA.2 F b hF h1
      refine ⟨h.1, h.2.1,
        fun hn => let ⟨c, hc1, hc2⟩ := h.2.2.1 hn; ⟨c, hc1, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hc2)⟩,
        fun hc => let ⟨c, d, hcd, hc', hd'⟩ := h.2.2.2.1 hc; ⟨c, d, hcd, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hc'), (XBOOLE_0.def3 _ _ _).mpr (Or.inl hd')⟩,
        fun hu => let ⟨c, hc1, hc2⟩ := h.2.2.2.2 hu; ⟨c, hc1, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hc2)⟩⟩
    · obtain ⟨hFeq, hbeq⟩ := pair_eq_iff.mp ((TARSKI.def1 _ _).mp h2)
      subst hFeq; subst hbeq
      have hNeg : ZF_LANG.isNegative (ZF_LANG.negForm H) := ⟨H, hH, rfl⟩
      refine ⟨fun hE => False.elim (head_disjoint_0_2 hE hNeg),
              fun hM => False.elim (head_disjoint_1_2 hM hNeg),
              fun _ => ⟨a, rfl, ?_⟩,
              fun hC => False.elim (head_disjoint_2_3 hNeg hC),
              fun hU => False.elim (head_disjoint_2_4 hNeg hU)⟩
      rw [theArgumentOf_neg hH]
      exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hHa)
  · intro H1 H2 hH1w hH2w ⟨a1, A1, hA1, hH1a⟩ ⟨a2, A2, hA2, hH2a⟩
    have hH1 := ZF_LANG.th4.mpr hH1w; have hH2 := ZF_LANG.th4.mpr hH2w
    let A := XBOOLE_0.unionSet A1 A2
    have hA := isZFRecGraph_union hA1 hA2
    have h1in : TARSKI.pair H1 a1 ∈ A := (XBOOLE_0.def3 _ _ _).mpr (Or.inl hH1a)
    have h2in : TARSKI.pair H2 a2 ∈ A := (XBOOLE_0.def3 _ _ _).mpr (Or.inr hH2a)
    refine ⟨F4 a1 a2, XBOOLE_0.unionSet A (TARSKI.singleton (TARSKI.pair (ZF_LANG.conjForm H1 H2) (F4 a1 a2))), ?_,
            (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))⟩
    refine ⟨fun x y hx hy => ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inl (hA.1 x y hx hy).1),
                             (XBOOLE_0.def3 _ _ _).mpr (Or.inl (hA.1 x y hx hy).2)⟩, ?_⟩
    intro F b hF hFb
    rcases (XBOOLE_0.def3 _ _ _).mp hFb with h1 | h2
    · have h := hA.2 F b hF h1
      refine ⟨h.1, h.2.1,
        fun hn => let ⟨c, hc1, hc2⟩ := h.2.2.1 hn; ⟨c, hc1, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hc2)⟩,
        fun hc => let ⟨c, d, hcd, hc', hd'⟩ := h.2.2.2.1 hc; ⟨c, d, hcd, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hc'), (XBOOLE_0.def3 _ _ _).mpr (Or.inl hd')⟩,
        fun hu => let ⟨c, hc1, hc2⟩ := h.2.2.2.2 hu; ⟨c, hc1, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hc2)⟩⟩
    · obtain ⟨hFeq, hbeq⟩ := pair_eq_iff.mp ((TARSKI.def1 _ _).mp h2)
      subst hFeq; subst hbeq
      have hConj : ZF_LANG.isConjunctive (ZF_LANG.conjForm H1 H2) := ⟨H1, H2, hH1, hH2, rfl⟩
      have ⟨hL, hR⟩ := theLeftRight_conj_eq hH1 hH2
      refine ⟨fun hE => False.elim (head_disjoint_0_3 hE hConj),
              fun hM => False.elim (head_disjoint_1_3 hM hConj),
              fun hN => False.elim (head_disjoint_2_3 hN hConj),
              fun _ => ⟨a1, a2, rfl, hL.symm ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inl h1in),
                                     hR.symm ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inl h2in)⟩,
              fun hU => False.elim (head_disjoint_3_4 hConj hU)⟩
  · intro x H hx hHw ⟨a, A, hA, hHa⟩
    have hH := ZF_LANG.th4.mpr hHw
    refine ⟨F5 x a, XBOOLE_0.unionSet A (TARSKI.singleton (TARSKI.pair (ZF_LANG.allForm x H) (F5 x a))), ?_,
            (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))⟩
    refine ⟨fun u v hu hv => ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inl (hA.1 u v hu hv).1),
                             (XBOOLE_0.def3 _ _ _).mpr (Or.inl (hA.1 u v hu hv).2)⟩, ?_⟩
    intro F b hF hFb
    rcases (XBOOLE_0.def3 _ _ _).mp hFb with h1 | h2
    · have h := hA.2 F b hF h1
      refine ⟨h.1, h.2.1,
        fun hn => let ⟨c, hc1, hc2⟩ := h.2.2.1 hn; ⟨c, hc1, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hc2)⟩,
        fun hc => let ⟨c, d, hcd, hc', hd'⟩ := h.2.2.2.1 hc; ⟨c, d, hcd, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hc'), (XBOOLE_0.def3 _ _ _).mpr (Or.inl hd')⟩,
        fun hu => let ⟨c, hc1, hc2⟩ := h.2.2.2.2 hu; ⟨c, hc1, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hc2)⟩⟩
    · obtain ⟨hFeq, hbeq⟩ := pair_eq_iff.mp ((TARSKI.def1 _ _).mp h2)
      subst hFeq; subst hbeq
      have hUni : ZF_LANG.isUniversal (ZF_LANG.allForm x H) := ⟨x, H, hx, hH, rfl⟩
      have ⟨hB, hS⟩ := boundScope_univ_eq hx hH
      refine ⟨fun hE => False.elim (head_disjoint_0_4 hE hUni),
              fun hM => False.elim (head_disjoint_1_4 hM hUni),
              fun hN => False.elim (head_disjoint_2_4 hN hUni),
              fun hC => False.elim (head_disjoint_3_4 hC hUni),
              fun _ => ⟨a, by rw [hB], by rw [hS]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hHa)⟩⟩

/-- `ZF_MODEL:sch ZFschuniq` — uniqueness of the value determined by a recursion graph. -/
theorem sch_ZFschuniq
    (F1 F2 : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (F3 : TarskiSet.{u} → TarskiSet.{u})
    (F4 : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (F5 : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    {H0 a0 b0 : TarskiSet.{u}} (hH0 : ZF_LANG.isZFFormula H0)
    (h1 : ∃ A, isZFRecGraph F1 F2 F3 F4 F5 A ∧ TARSKI.pair H0 a0 ∈ A)
    (h2 : ∃ A, isZFRecGraph F1 F2 F3 F4 F5 A ∧ TARSKI.pair H0 b0 ∈ A) :
    a0 = b0 := by
  obtain ⟨A1, hA1, ha1⟩ := h1
  obtain ⟨A2, hA2, hb2⟩ := h2
  have hmain : ∀ H, H ∈ ZF_LANG.WFF →
      ∀ a b, TARSKI.pair H a ∈ A1 → TARSKI.pair H b ∈ A2 → a = b := by
    refine ZF_LANG.WFF_ind (fun F => ∀ a b, TARSKI.pair F a ∈ A1 → TARSKI.pair F b ∈ A2 → a = b)
      ?_ ?_ ?_ ?_ ?_
    · intro x y hx hy a b ha hb
      have hBE : ZF_LANG.isBeingEquality (ZF_LANG.eqForm x y) := ⟨x, y, hx, hy, rfl⟩
      have hF := ZF_LANG.reg_eqForm_zf hx hy
      rw [(hA1.2 _ a hF ha).1 hBE, (hA2.2 _ b hF hb).1 hBE]
    · intro x y hx hy a b ha hb
      have hBM : ZF_LANG.isBeingMembership (ZF_LANG.inForm x y) := ⟨x, y, hx, hy, rfl⟩
      have hF := ZF_LANG.reg_inForm_zf hx hy
      rw [(hA1.2 _ a hF ha).2.1 hBM, (hA2.2 _ b hF hb).2.1 hBM]
    · intro F hFw hIH a b ha hb
      have hF := ZF_LANG.th4.mpr hFw
      have hNeg : ZF_LANG.isNegative (ZF_LANG.negForm F) := ⟨F, hF, rfl⟩
      have hF' := ZF_LANG.reg_negForm_zf hF
      obtain ⟨c1, rfl, hc1⟩ := (hA1.2 _ a hF' ha).2.2.1 hNeg
      obtain ⟨c2, rfl, hc2⟩ := (hA2.2 _ b hF' hb).2.2.1 hNeg
      rw [theArgumentOf_neg hF] at hc1 hc2
      rw [hIH c1 c2 hc1 hc2]
    · intro F1' F2' hF1w hF2w hIH1 hIH2 a b ha hb
      have hF1 := ZF_LANG.th4.mpr hF1w; have hF2 := ZF_LANG.th4.mpr hF2w
      have hConj : ZF_LANG.isConjunctive (ZF_LANG.conjForm F1' F2') := ⟨F1', F2', hF1, hF2, rfl⟩
      have hF' := ZF_LANG.reg_conjForm_zf hF1 hF2
      obtain ⟨c1, d1, rfl, hc1, hd1⟩ := (hA1.2 _ a hF' ha).2.2.2.1 hConj
      obtain ⟨c2, d2, rfl, hc2, hd2⟩ := (hA2.2 _ b hF' hb).2.2.2.1 hConj
      obtain ⟨hL, hR⟩ := theLeftRight_conj_eq hF1 hF2
      rw [hL] at hc1 hc2; rw [hR] at hd1 hd2
      rw [hIH1 c1 c2 hc1 hc2, hIH2 d1 d2 hd1 hd2]
    · intro x F hx hFw hIH a b ha hb
      have hF := ZF_LANG.th4.mpr hFw
      have hUni : ZF_LANG.isUniversal (ZF_LANG.allForm x F) := ⟨x, F, hx, hF, rfl⟩
      have hF' := ZF_LANG.reg_allForm_zf hx hF
      obtain ⟨c1, rfl, hc1⟩ := (hA1.2 _ a hF' ha).2.2.2.2 hUni
      obtain ⟨c2, rfl, hc2⟩ := (hA2.2 _ b hF' hb).2.2.2.2 hUni
      obtain ⟨_, hS⟩ := boundScope_univ_eq hx hF
      rw [hS] at hc1 hc2
      rw [hIH c1 c2 hc1 hc2]
  exact hmain H0 hH0.2 a0 b0 ha1 hb2

/-- `ZF_MODEL:sch ZFschresult` — recursive equations satisfied by a function defined via `isZFRecGraph`. -/
theorem sch_ZFschresult
    (F1 F2 : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (F3 : TarskiSet.{u} → TarskiSet.{u})
    (F4 : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (F5 : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (f : TarskiSet.{u} → TarskiSet.{u})
    (hf : ∀ H a, ZF_LANG.isZFFormula H →
      (a = f H ↔ ∃ A, isZFRecGraph F1 F2 F3 F4 F5 A ∧ TARSKI.pair H a ∈ A))
    {H0 : TarskiSet.{u}} (hH0 : ZF_LANG.isZFFormula H0) :
    (ZF_LANG.isBeingEquality H0 → f H0 = F1 (ZF_LANG.Var1 H0) (ZF_LANG.Var2 H0)) ∧
    (ZF_LANG.isBeingMembership H0 → f H0 = F2 (ZF_LANG.Var1 H0) (ZF_LANG.Var2 H0)) ∧
    (ZF_LANG.isNegative H0 → f H0 = F3 (f (ZF_LANG.theArgumentOf H0))) ∧
    (ZF_LANG.isConjunctive H0 → ∀ a b,
      a = f (ZF_LANG.theLeftArgumentOf H0) → b = f (ZF_LANG.theRightArgumentOf H0) →
      f H0 = F4 a b) ∧
    (ZF_LANG.isUniversal H0 → f H0 = F5 (ZF_LANG.boundIn H0) (f (ZF_LANG.theScopeOf H0))) := by
  obtain ⟨A, hA, hHA⟩ := (hf H0 (f H0) hH0).mp rfl
  have h := hA.2 H0 (f H0) hH0 hHA
  refine ⟨h.1, h.2.1, ?_, ?_, ?_⟩
  · intro hN
    obtain ⟨b, hb1, hb2⟩ := h.2.2.1 hN
    have hbf : b = f (ZF_LANG.theArgumentOf H0) :=
      (hf _ b (theArgumentOf_isZF hN)).mpr ⟨A, hA, hb2⟩
    rw [hb1, hbf]
  · intro hC a b ha hb
    obtain ⟨c, d, hcd, hc, hd⟩ := h.2.2.2.1 hC
    have ⟨hL, hR, _⟩ := ZF_LANG.theLeftRight_conj hC
    have hcf : c = f (ZF_LANG.theLeftArgumentOf H0) := (hf _ c hL).mpr ⟨A, hA, hc⟩
    have hdf : d = f (ZF_LANG.theRightArgumentOf H0) := (hf _ d hR).mpr ⟨A, hA, hd⟩
    rw [hcd, hcf, hdf, ← ha, ← hb]
  · intro hU
    obtain ⟨b, hb1, hb2⟩ := h.2.2.2.2 hU
    have ⟨_, hS, _⟩ := ZF_LANG.boundScope_univ hU
    have hbf : b = f (ZF_LANG.theScopeOf H0) := (hf _ b hS).mpr ⟨A, hA, hb2⟩
    rw [hb1, hbf]

/-- `ZF_MODEL:sch ZFschproperty` — inductive property of a recursively defined function on `WFF`. -/
theorem sch_ZFschproperty
    (F1 F2 : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (F3 : TarskiSet.{u} → TarskiSet.{u})
    (F4 : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (F5 : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (f : TarskiSet.{u} → TarskiSet.{u})
    (P : TarskiSet.{u} → Prop)
    (hf : ∀ H a, ZF_LANG.isZFFormula H →
      (a = f H ↔ ∃ A, isZFRecGraph F1 F2 F3 F4 F5 A ∧ TARSKI.pair H a ∈ A))
    (h12 : ∀ x y, ZF_LANG.isVariable x → ZF_LANG.isVariable y → P (F1 x y) ∧ P (F2 x y))
    (h3 : ∀ a, P a → P (F3 a))
    (h4 : ∀ a b, P a → P b → P (F4 a b))
    (h5 : ∀ a x, ZF_LANG.isVariable x → P a → P (F5 x a))
    {H0 : TarskiSet.{u}} (hH0 : ZF_LANG.isZFFormula H0) :
    P (f H0) := by
  refine ZF_LANG.WFF_ind (fun F => P (f F)) ?_ ?_ ?_ ?_ ?_ H0 hH0.2
  · intro x y hx hy
    have hBE : ZF_LANG.isBeingEquality (ZF_LANG.eqForm x y) := ⟨x, y, hx, hy, rfl⟩
    have hr := sch_ZFschresult F1 F2 F3 F4 F5 f hf (ZF_LANG.reg_eqForm_zf hx hy)
    rw [hr.1 hBE]
    exact (h12 _ _ (ZF_LANG.Var1_isVariable (Or.inl hBE)) (ZF_LANG.Var2_isVariable (Or.inl hBE))).1
  · intro x y hx hy
    have hBM : ZF_LANG.isBeingMembership (ZF_LANG.inForm x y) := ⟨x, y, hx, hy, rfl⟩
    have hr := sch_ZFschresult F1 F2 F3 F4 F5 f hf (ZF_LANG.reg_inForm_zf hx hy)
    rw [hr.2.1 hBM]
    exact (h12 _ _ (ZF_LANG.Var1_isVariable (Or.inr hBM)) (ZF_LANG.Var2_isVariable (Or.inr hBM))).2
  · intro H hHw hIH
    have hH := ZF_LANG.th4.mpr hHw
    have hNeg : ZF_LANG.isNegative (ZF_LANG.negForm H) := ⟨H, hH, rfl⟩
    have hr := sch_ZFschresult F1 F2 F3 F4 F5 f hf (ZF_LANG.reg_negForm_zf hH)
    rw [hr.2.2.1 hNeg, theArgumentOf_neg hH]
    exact h3 _ hIH
  · intro H1 H2 hH1w hH2w hIH1 hIH2
    have hH1 := ZF_LANG.th4.mpr hH1w; have hH2 := ZF_LANG.th4.mpr hH2w
    have hConj : ZF_LANG.isConjunctive (ZF_LANG.conjForm H1 H2) := ⟨H1, H2, hH1, hH2, rfl⟩
    have hr := sch_ZFschresult F1 F2 F3 F4 F5 f hf (ZF_LANG.reg_conjForm_zf hH1 hH2)
    obtain ⟨hL, hR⟩ := theLeftRight_conj_eq hH1 hH2
    rw [hr.2.2.2.1 hConj (f H1) (f H2) (by rw [hL]) (by rw [hR])]
    exact h4 _ _ hIH1 hIH2
  · intro x H hx hHw hIH
    have hH := ZF_LANG.th4.mpr hHw
    have hUni : ZF_LANG.isUniversal (ZF_LANG.allForm x H) := ⟨x, H, hx, hH, rfl⟩
    have hr := sch_ZFschresult F1 F2 F3 F4 F5 f hf (ZF_LANG.reg_allForm_zf hx hH)
    obtain ⟨hB, hS⟩ := boundScope_univ_eq hx hH
    rw [hr.2.2.2.2 hUni, hB, hS]
    exact h5 _ _ hx hIH

-- ============================================================================
-- Free Variables: Free H (Def1, redef, Th1)
-- ============================================================================

noncomputable def freeF1 (x y : TarskiSet.{u}) : TarskiSet.{u} := TARSKI.upair x y
noncomputable def freeF2 (x y : TarskiSet.{u}) : TarskiSet.{u} := TARSKI.upair x y
noncomputable def freeF3 (b : TarskiSet.{u}) : TarskiSet.{u} := b
noncomputable def freeF4 (b c : TarskiSet.{u}) : TarskiSet.{u} := TARSKI.union (TARSKI.upair b c)
noncomputable def freeF5 (x b : TarskiSet.{u}) : TarskiSet.{u} :=
  XBOOLE_0.sdiffSet (TARSKI.union (TARSKI.singleton b)) (TARSKI.singleton x)

/-- `ZF_MODEL:def 1` (`Def1`): set of free variables `Free H`. -/
noncomputable def Free (H : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ZF_LANG.isZFFormula H then
    Classical.choose (sch_ZFschex freeF1 freeF2 freeF3 freeF4 freeF5 h)
  else ∅

theorem def1 {H a : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H) :
    a = Free H ↔ ∃ A, isZFRecGraph freeF1 freeF2 freeF3 freeF4 freeF5 A ∧ TARSKI.pair H a ∈ A := by
  have hspec := Classical.choose_spec (sch_ZFschex freeF1 freeF2 freeF3 freeF4 freeF5 hH)
  have hFree : Free H = Classical.choose (sch_ZFschex freeF1 freeF2 freeF3 freeF4 freeF5 hH) := by
    simp only [Free, hH, ↓reduceDIte]
  rw [hFree]
  constructor
  · rintro rfl; exact hspec
  · intro ha
    exact sch_ZFschuniq freeF1 freeF2 freeF3 freeF4 freeF5 hH ha hspec

/-- `ZF_MODEL` redefinition: `Free H` is a `Subset of VAR`. -/
theorem Free_subset_VAR {H : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H) :
    Free H ⊆ ZF_LANG.VAR := by
  refine sch_ZFschproperty freeF1 freeF2 freeF3 freeF4 freeF5 Free (fun X => X ⊆ ZF_LANG.VAR)
    (fun F a hF => def1 hF) ?_ ?_ ?_ ?_ hH
  · intro x y hx hy
    have hsub : TARSKI.upair x y ⊆ ZF_LANG.VAR := fun z hz => by
      rcases (TARSKI.def2 _ _ _).mp hz with rfl | rfl <;> assumption
    exact ⟨hsub, hsub⟩
  · intro a ha; exact ha
  · intro a b ha hb z hz
    rw [freeF4, union_upair] at hz
    rcases (XBOOLE_0.def3 _ _ _).mp hz with h | h
    · exact ha z h
    · exact hb z h
  · intro a x _ ha z hz
    rw [freeF5, union_singleton] at hz
    exact ha z ((XBOOLE_0.def5 _ _ _).mp hz).1

/-- `ZF_MODEL:1` (unlabeled): structural equations for `Free H`. -/
theorem th1 {H : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H) :
    (ZF_LANG.isBeingEquality H → Free H = TARSKI.upair (ZF_LANG.Var1 H) (ZF_LANG.Var2 H)) ∧
    (ZF_LANG.isBeingMembership H → Free H = TARSKI.upair (ZF_LANG.Var1 H) (ZF_LANG.Var2 H)) ∧
    (ZF_LANG.isNegative H → Free H = Free (ZF_LANG.theArgumentOf H)) ∧
    (ZF_LANG.isConjunctive H →
      Free H = XBOOLE_0.unionSet (Free (ZF_LANG.theLeftArgumentOf H)) (Free (ZF_LANG.theRightArgumentOf H))) ∧
    (ZF_LANG.isUniversal H →
      Free H = XBOOLE_0.sdiffSet (Free (ZF_LANG.theScopeOf H)) (TARSKI.singleton (ZF_LANG.boundIn H))) := by
  have hr := sch_ZFschresult freeF1 freeF2 freeF3 freeF4 freeF5 Free (fun F a hF => def1 hF) hH
  refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_, ?_⟩
  · intro hC
    rw [hr.2.2.2.1 hC _ _ rfl rfl, freeF4, union_upair]
  · intro hU
    rw [hr.2.2.2.2 hU, freeF5, union_singleton]

-- ============================================================================
-- Valuations VAL D (Def2, registration) and Satisfaction Set St(H, E) (Def3, redef, Th2-Th11)
-- ============================================================================

/-- `ZF_MODEL:def 2` (`Def2`): `VAL D = Funcs(VAR, D)`. -/
noncomputable def VAL (D : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_2.Funcs ZF_LANG.VAR D

/-- `ZF_MODEL` registration: `VAL D` is non empty for non empty `D`. -/
theorem VAL_nonempty {D : TarskiSet.{u}} (hD : D ≠ ∅) : VAL D ≠ ∅ := by
  obtain ⟨d, hd⟩ := XBOOLE_0.th7 hD
  obtain ⟨f, hffun, hfdom, hfapp⟩ := FUNCT_1.sch_Lambda ZF_LANG.VAR (fun _ => d)
  have hfrng : RELAT_1.rng f ⊆ D := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hffun.2).mp hy
    rw [hfapp x (hfdom ▸ hx)]; exact hd
  have hfmem : f ∈ VAL D := (FUNCT_2.def2 ZF_LANG.VAR D f).mpr ⟨f, hffun, rfl, hfdom, hfrng⟩
  intro h0; exact (XBOOLE_0.empty_iff f).mp (h0 ▸ hfmem)

noncomputable def stF1 (E x y : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (VAL E)
    (fun v => ∀ f, FUNCT_2.isFunctionOf f ZF_LANG.VAR E → f = v → FUNCT_1.apply f x = FUNCT_1.apply f y))

noncomputable def stF2 (E x y : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (VAL E)
    (fun v => ∀ f, FUNCT_2.isFunctionOf f ZF_LANG.VAR E → f = v → FUNCT_1.apply f x ∈ FUNCT_1.apply f y))

noncomputable def stF3 (E b : TarskiSet.{u}) : TarskiSet.{u} :=
  XBOOLE_0.sdiffSet (VAL E) (TARSKI.union (TARSKI.singleton b))

noncomputable def stF4 (b c : TarskiSet.{u}) : TarskiSet.{u} :=
  XBOOLE_0.interSet (TARSKI.union (TARSKI.singleton b)) (TARSKI.union (TARSKI.singleton c))

noncomputable def stF5 (E x b : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (VAL E)
    (fun v => ∀ X f, X = b → FUNCT_2.isFunctionOf f ZF_LANG.VAR E → f = v →
      f ∈ X ∧ ∀ g, FUNCT_2.isFunctionOf g ZF_LANG.VAR E →
        (∀ y, ZF_LANG.isVariable y → FUNCT_1.apply g y ≠ FUNCT_1.apply f y → x = y) → g ∈ X))

private theorem mem_stF1 {E x y v : TarskiSet.{u}} :
    v ∈ stF1 E x y ↔ v ∈ VAL E ∧
      ∀ f, FUNCT_2.isFunctionOf f ZF_LANG.VAR E → f = v → FUNCT_1.apply f x = FUNCT_1.apply f y :=
  Classical.choose_spec (XBOOLE_0.sch_separation (VAL E)
    (fun v => ∀ f, FUNCT_2.isFunctionOf f ZF_LANG.VAR E → f = v → FUNCT_1.apply f x = FUNCT_1.apply f y)) v

private theorem mem_stF2 {E x y v : TarskiSet.{u}} :
    v ∈ stF2 E x y ↔ v ∈ VAL E ∧
      ∀ f, FUNCT_2.isFunctionOf f ZF_LANG.VAR E → f = v → FUNCT_1.apply f x ∈ FUNCT_1.apply f y :=
  Classical.choose_spec (XBOOLE_0.sch_separation (VAL E)
    (fun v => ∀ f, FUNCT_2.isFunctionOf f ZF_LANG.VAR E → f = v → FUNCT_1.apply f x ∈ FUNCT_1.apply f y)) v

private theorem mem_stF5 {E x b v : TarskiSet.{u}} :
    v ∈ stF5 E x b ↔ v ∈ VAL E ∧
      ∀ X f, X = b → FUNCT_2.isFunctionOf f ZF_LANG.VAR E → f = v →
        f ∈ X ∧ ∀ g, FUNCT_2.isFunctionOf g ZF_LANG.VAR E →
          (∀ y, ZF_LANG.isVariable y → FUNCT_1.apply g y ≠ FUNCT_1.apply f y → x = y) → g ∈ X :=
  Classical.choose_spec (XBOOLE_0.sch_separation (VAL E)
    (fun v => ∀ X f, X = b → FUNCT_2.isFunctionOf f ZF_LANG.VAR E → f = v →
      f ∈ X ∧ ∀ g, FUNCT_2.isFunctionOf g ZF_LANG.VAR E →
        (∀ y, ZF_LANG.isVariable y → FUNCT_1.apply g y ≠ FUNCT_1.apply f y → x = y) → g ∈ X)) v

/-- `ZF_MODEL:def 3` (`Def3`): `St(H, E)`, the set of valuations satisfying `H` in `E`. -/
noncomputable def St (H E : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ZF_LANG.isZFFormula H then
    Classical.choose (sch_ZFschex (stF1 E) (stF2 E) (stF3 E) stF4 (stF5 E) h)
  else ∅

theorem def3 {H E a : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H) :
    a = St H E ↔ ∃ A, isZFRecGraph (stF1 E) (stF2 E) (stF3 E) stF4 (stF5 E) A ∧ TARSKI.pair H a ∈ A := by
  have hspec := Classical.choose_spec (sch_ZFschex (stF1 E) (stF2 E) (stF3 E) stF4 (stF5 E) hH)
  have hSt : St H E = Classical.choose (sch_ZFschex (stF1 E) (stF2 E) (stF3 E) stF4 (stF5 E) hH) := by
    simp only [St, hH, ↓reduceDIte]
  rw [hSt]
  constructor
  · rintro rfl; exact hspec
  · intro ha
    exact sch_ZFschuniq (stF1 E) (stF2 E) (stF3 E) stF4 (stF5 E) hH ha hspec

/-- `ZF_MODEL` redefinition: `St(H, E)` is a `Subset of VAL E`. -/
theorem St_subset_VAL {H E : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H) :
    St H E ⊆ VAL E := by
  refine sch_ZFschproperty (stF1 E) (stF2 E) (stF3 E) stF4 (stF5 E) (fun F => St F E)
    (fun X => X ⊆ VAL E) (fun F a hF => def3 hF) ?_ ?_ ?_ ?_ hH
  · intro x y _ _
    exact ⟨fun z hz => (mem_stF1.mp hz).1, fun z hz => (mem_stF2.mp hz).1⟩
  · intro a _ z hz
    exact ((XBOOLE_0.def5 _ _ _).mp hz).1
  · intro a b ha _ z hz
    rw [stF4, union_singleton, union_singleton] at hz
    exact ha z ((XBOOLE_0.def4 _ _ _).mp hz).1
  · intro a x _ _ z hz
    exact (mem_stF5.mp hz).1

/-- `ZF_MODEL:2` (`Th2`): `f.x = f.y ↔ f ∈ St(x '=' y, E)`. -/
theorem th2 {E x y f : TarskiSet.{u}} (hE : E ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y)
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) :
    FUNCT_1.apply f x = FUNCT_1.apply f y ↔ f ∈ St (ZF_LANG.eqForm x y) E := by
  have hBE : ZF_LANG.isBeingEquality (ZF_LANG.eqForm x y) := ⟨x, y, hx, hy, rfl⟩
  have hF := ZF_LANG.reg_eqForm_zf hx hy
  have hr := sch_ZFschresult (stF1 E) (stF2 E) (stF3 E) stF4 (stF5 E) (fun F => St F E)
    (fun F a hF => def3 hF) hF
  obtain ⟨hV1, hV2⟩ := ZF_LANG.th1 (ZF_LANG.th36 hBE).symm
  rw [hr.1 hBE, hV1, hV2, mem_stF1]
  constructor
  · intro heq
    refine ⟨(isFunctionOf_iff_mem_Funcs hE).mp hf, fun g _ hgf => hgf.symm ▸ heq⟩
  · intro ⟨_, h⟩
    exact h f hf rfl

/-- `ZF_MODEL:3` (`Th3`): `f.x ∈ f.y ↔ f ∈ St(x 'in' y, E)`. -/
theorem th3 {E x y f : TarskiSet.{u}} (hE : E ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y)
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) :
    FUNCT_1.apply f x ∈ FUNCT_1.apply f y ↔ f ∈ St (ZF_LANG.inForm x y) E := by
  have hBM : ZF_LANG.isBeingMembership (ZF_LANG.inForm x y) := ⟨x, y, hx, hy, rfl⟩
  have hF := ZF_LANG.reg_inForm_zf hx hy
  have hr := sch_ZFschresult (stF1 E) (stF2 E) (stF3 E) stF4 (stF5 E) (fun F => St F E)
    (fun F a hF => def3 hF) hF
  obtain ⟨hV1, hV2⟩ := ZF_LANG.th2 (ZF_LANG.th37 hBM).symm
  rw [hr.2.1 hBM, hV1, hV2, mem_stF2]
  constructor
  · intro hmem
    refine ⟨(isFunctionOf_iff_mem_Funcs hE).mp hf, fun g _ hgf => hgf.symm ▸ hmem⟩
  · intro ⟨_, h⟩
    exact h f hf rfl

/-- `ZF_MODEL:4` (`Th4`): `f ∉ St(H, E) ↔ f ∈ St('not' H, E)`. -/
theorem th4 {E H f : TarskiSet.{u}} (hE : E ≠ ∅)
    (hH : ZF_LANG.isZFFormula H) (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) :
    f ∉ St H E ↔ f ∈ St (ZF_LANG.negForm H) E := by
  have hNeg : ZF_LANG.isNegative (ZF_LANG.negForm H) := ⟨H, hH, rfl⟩
  have hF := ZF_LANG.reg_negForm_zf hH
  have hr := sch_ZFschresult (stF1 E) (stF2 E) (stF3 E) stF4 (stF5 E) (fun F => St F E)
    (fun F a hF => def3 hF) hF
  rw [hr.2.2.1 hNeg, theArgumentOf_neg hH, stF3, union_singleton, XBOOLE_0.sdiffSet_iff]
  exact ⟨fun hn => ⟨(isFunctionOf_iff_mem_Funcs hE).mp hf, hn⟩, fun h => h.2⟩

/-- `ZF_MODEL:5` (`Th5`): `f ∈ St(H, E) ∧ f ∈ St(H', E) ↔ f ∈ St(H '&' H', E)`. -/
theorem th5 {E H H' f : TarskiSet.{u}}
    (hH : ZF_LANG.isZFFormula H) (hH' : ZF_LANG.isZFFormula H') :
    (f ∈ St H E ∧ f ∈ St H' E) ↔ f ∈ St (ZF_LANG.conjForm H H') E := by
  have hConj : ZF_LANG.isConjunctive (ZF_LANG.conjForm H H') := ⟨H, H', hH, hH', rfl⟩
  have hF := ZF_LANG.reg_conjForm_zf hH hH'
  have hr := sch_ZFschresult (stF1 E) (stF2 E) (stF3 E) stF4 (stF5 E) (fun F => St F E)
    (fun F a hF => def3 hF) hF
  obtain ⟨hL, hR⟩ := theLeftRight_conj_eq hH hH'
  rw [hr.2.2.2.1 hConj _ _ (by rw [hL]) (by rw [hR]), stF4, union_singleton, union_singleton, XBOOLE_0.interSet_iff]

/-- `ZF_MODEL:6` (`Th6`): satisfaction set characterization of `All(x, H)`. -/
theorem th6 {E x H f : TarskiSet.{u}} (hE : E ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hH : ZF_LANG.isZFFormula H)
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) :
    (f ∈ St H E ∧ ∀ g, FUNCT_2.isFunctionOf g ZF_LANG.VAR E →
      (∀ y, ZF_LANG.isVariable y → FUNCT_1.apply g y ≠ FUNCT_1.apply f y → x = y) → g ∈ St H E) ↔
    f ∈ St (ZF_LANG.allForm x H) E := by
  have hUni : ZF_LANG.isUniversal (ZF_LANG.allForm x H) := ⟨x, H, hx, hH, rfl⟩
  have hF := ZF_LANG.reg_allForm_zf hx hH
  have hr := sch_ZFschresult (stF1 E) (stF2 E) (stF3 E) stF4 (stF5 E) (fun F => St F E)
    (fun F a hF => def3 hF) hF
  obtain ⟨hB, hS⟩ := boundScope_univ_eq hx hH
  rw [hr.2.2.2.2 hUni, hB, hS, mem_stF5]
  constructor
  · intro h
    refine ⟨(isFunctionOf_iff_mem_Funcs hE).mp hf, fun X g hX _ hgf => ?_⟩
    subst hX; subst hgf; exact h
  · intro ⟨_, h⟩
    exact h (St H E) f rfl hf rfl

/-- `ZF_MODEL:7` (unlabeled): `H is being_equality → (f.(Var1 H) = f.(Var2 H) ↔ f ∈ St(H, E))`. -/
theorem th7 {E H f : TarskiSet.{u}} (hE : E ≠ ∅)
    (hH : ZF_LANG.isBeingEquality H) (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) :
    FUNCT_1.apply f (ZF_LANG.Var1 H) = FUNCT_1.apply f (ZF_LANG.Var2 H) ↔ f ∈ St H E := by
  have h := th2 hE (ZF_LANG.Var1_isVariable (Or.inl hH)) (ZF_LANG.Var2_isVariable (Or.inl hH)) hf
  rwa [← ZF_LANG.th36 hH] at h

/-- `ZF_MODEL:8` (unlabeled): `H is being_membership → (f.(Var1 H) ∈ f.(Var2 H) ↔ f ∈ St(H, E))`. -/
theorem th8 {E H f : TarskiSet.{u}} (hE : E ≠ ∅)
    (hH : ZF_LANG.isBeingMembership H) (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) :
    FUNCT_1.apply f (ZF_LANG.Var1 H) ∈ FUNCT_1.apply f (ZF_LANG.Var2 H) ↔ f ∈ St H E := by
  have h := th3 hE (ZF_LANG.Var1_isVariable (Or.inr hH)) (ZF_LANG.Var2_isVariable (Or.inr hH)) hf
  rwa [← ZF_LANG.th37 hH] at h

/-- `ZF_MODEL:9` (unlabeled): `H is negative → (f ∉ St(the_argument_of H, E) ↔ f ∈ St(H, E))`. -/
theorem th9 {E H f : TarskiSet.{u}} (hE : E ≠ ∅)
    (hH : ZF_LANG.isNegative H) (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) :
    f ∉ St (ZF_LANG.theArgumentOf H) E ↔ f ∈ St H E := by
  have h := th4 hE (theArgumentOf_isZF hH) hf
  have heq : ZF_LANG.negForm (ZF_LANG.theArgumentOf H) = H := by
    obtain ⟨F, hF, rfl⟩ := hH
    rw [theArgumentOf_neg hF]
  rwa [heq] at h

/-- `ZF_MODEL:10` (unlabeled): `H is conjunctive → (f ∈ St(left, E) ∧ f ∈ St(right, E) ↔ f ∈ St(H, E))`. -/
theorem th10 {E H f : TarskiSet.{u}} (hH : ZF_LANG.isConjunctive H) :
    (f ∈ St (ZF_LANG.theLeftArgumentOf H) E ∧ f ∈ St (ZF_LANG.theRightArgumentOf H) E) ↔ f ∈ St H E := by
  have ⟨hL, hR, heq⟩ := ZF_LANG.theLeftRight_conj hH
  have h := @th5 E (ZF_LANG.theLeftArgumentOf H) (ZF_LANG.theRightArgumentOf H) f hL hR
  rwa [heq] at h

/-- `ZF_MODEL:11` (unlabeled): `H is universal → ((f ∈ St(scope, E) ∧ ...) ↔ f ∈ St(H, E))`. -/
theorem th11 {E H f : TarskiSet.{u}} (hE : E ≠ ∅)
    (hH : ZF_LANG.isUniversal H) (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) :
    (f ∈ St (ZF_LANG.theScopeOf H) E ∧ ∀ g, FUNCT_2.isFunctionOf g ZF_LANG.VAR E →
      (∀ y, ZF_LANG.isVariable y → FUNCT_1.apply g y ≠ FUNCT_1.apply f y → ZF_LANG.boundIn H = y) →
      g ∈ St (ZF_LANG.theScopeOf H) E) ↔
    f ∈ St H E := by
  have ⟨hB, hS, heq⟩ := ZF_LANG.boundScope_univ hH
  have h := th6 hE hB hS hf
  rwa [heq] at h

-- ============================================================================
-- Satisfaction Relation D, f |= H (Def4, Th12-Th22)
-- ============================================================================

/-- `ZF_MODEL:def 4` (`Def4`): `D, f |= H` iff `f ∈ St(H, D)`. -/
def satisfies (D f H : TarskiSet.{u}) : Prop :=
  f ∈ St H D

/-- `ZF_MODEL:12` (unlabeled): `E, f |= x '=' y ↔ f.x = f.y`. -/
theorem th12 {E f x y : TarskiSet.{u}} (hE : E ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y)
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) :
    satisfies E f (ZF_LANG.eqForm x y) ↔ FUNCT_1.apply f x = FUNCT_1.apply f y :=
  (th2 hE hx hy hf).symm

/-- `ZF_MODEL:13` (unlabeled): `E, f |= x 'in' y ↔ f.x ∈ f.y`. -/
theorem th13 {E f x y : TarskiSet.{u}} (hE : E ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y)
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) :
    satisfies E f (ZF_LANG.inForm x y) ↔ FUNCT_1.apply f x ∈ FUNCT_1.apply f y :=
  (th3 hE hx hy hf).symm

/-- `ZF_MODEL:14` (`Th14`): `E, f |= H ↔ ¬ E, f |= 'not' H`. -/
theorem th14 {E f H : TarskiSet.{u}} (hE : E ≠ ∅)
    (hH : ZF_LANG.isZFFormula H) (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) :
    satisfies E f H ↔ ¬ satisfies E f (ZF_LANG.negForm H) := by
  rw [satisfies, satisfies, ← th4 hE hH hf, not_not]

/-- `ZF_MODEL:15` (`Th15`): `E, f |= H '&' H' ↔ E, f |= H ∧ E, f |= H'`. -/
theorem th15 {E f H H' : TarskiSet.{u}}
    (hH : ZF_LANG.isZFFormula H) (hH' : ZF_LANG.isZFFormula H') :
    satisfies E f (ZF_LANG.conjForm H H') ↔ satisfies E f H ∧ satisfies E f H' :=
  (th5 hH hH').symm

/-- `ZF_MODEL:16` (`Th16`): `E, f |= All(x, H) ↔ ∀ g, (∀ y, g.y ≠ f.y → x = y) → E, g |= H`. -/
theorem th16 {E f H x : TarskiSet.{u}} (hE : E ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hH : ZF_LANG.isZFFormula H)
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) :
    satisfies E f (ZF_LANG.allForm x H) ↔
      ∀ g, FUNCT_2.isFunctionOf g ZF_LANG.VAR E →
        (∀ y, ZF_LANG.isVariable y → FUNCT_1.apply g y ≠ FUNCT_1.apply f y → x = y) →
        satisfies E g H := by
  rw [satisfies, ← th6 hE hx hH hf]
  constructor
  · intro ⟨_, h⟩; exact h
  · intro h
    refine ⟨h f hf (fun _ _ hne => False.elim (hne rfl)), h⟩

/-- `ZF_MODEL:17` (unlabeled): `E, f |= H 'or' H' ↔ E, f |= H ∨ E, f |= H'`. -/
theorem th17 {E f H H' : TarskiSet.{u}} (hE : E ≠ ∅)
    (hH : ZF_LANG.isZFFormula H) (hH' : ZF_LANG.isZFFormula H')
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) :
    satisfies E f (ZF_LANG.orForm H H') ↔ satisfies E f H ∨ satisfies E f H' := by
  unfold ZF_LANG.orForm
  have h1 := th14 hE (ZF_LANG.reg_conjForm_zf (ZF_LANG.reg_negForm_zf hH) (ZF_LANG.reg_negForm_zf hH')) hf
  have h2 := th15 (E := E) (f := f) (ZF_LANG.reg_negForm_zf hH) (ZF_LANG.reg_negForm_zf hH')
  have h3 := th14 hE hH hf
  have h4 := th14 hE hH' hf
  constructor
  · intro hor
    by_cases hp : satisfies E f H
    · exact Or.inl hp
    · right
      refine Classical.byContradiction fun hq => ?_
      exact (h1.mp (h2.mpr ⟨Classical.byContradiction (fun h => hp (h3.mpr h)), Classical.byContradiction (fun h => hq (h4.mpr h))⟩)) hor
  · rintro (hp | hq)
    · refine Classical.byContradiction fun hn => ?_
      exact (h3.mp hp) (h2.mp (h1.mpr hn)).1
    · refine Classical.byContradiction fun hn => ?_
      exact (h4.mp hq) (h2.mp (h1.mpr hn)).2

/-- `ZF_MODEL:18` (`Th18`): `E, f |= H => H' ↔ (E, f |= H → E, f |= H')`. -/
theorem th18 {E f H H' : TarskiSet.{u}} (hE : E ≠ ∅)
    (hH : ZF_LANG.isZFFormula H) (hH' : ZF_LANG.isZFFormula H')
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) :
    satisfies E f (ZF_LANG.impForm H H') ↔ (satisfies E f H → satisfies E f H') := by
  unfold ZF_LANG.impForm
  have h1 := th14 hE (ZF_LANG.reg_conjForm_zf hH (ZF_LANG.reg_negForm_zf hH')) hf
  have h2 := th15 (E := E) (f := f) hH (ZF_LANG.reg_negForm_zf hH')
  have h3 := th14 hE hH' hf
  constructor
  · intro himp hp
    refine Classical.byContradiction fun hq => ?_
    exact (h1.mp (h2.mpr ⟨hp, Classical.byContradiction (fun h => hq (h3.mpr h))⟩)) himp
  · intro himp
    refine Classical.byContradiction fun hn => ?_
    have ⟨hp, hnq⟩ := h2.mp (h1.mpr hn)
    exact (h3.mp (himp hp)) hnq

/-- `ZF_MODEL:19` (unlabeled): `E, f |= H <=> H' ↔ (E, f |= H ↔ E, f |= H')`. -/
theorem th19 {E f H H' : TarskiSet.{u}} (hE : E ≠ ∅)
    (hH : ZF_LANG.isZFFormula H) (hH' : ZF_LANG.isZFFormula H')
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) :
    satisfies E f (ZF_LANG.iffForm H H') ↔ (satisfies E f H ↔ satisfies E f H') := by
  unfold ZF_LANG.iffForm
  rw [th15 (ZF_LANG.impForm_zf hH hH') (ZF_LANG.impForm_zf hH' hH),
      th18 hE hH hH' hf, th18 hE hH' hH hf]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

/-- `ZF_MODEL:20` (`Th20`): `E, f |= Ex(x, H) ↔ ∃ g, (∀ y, g.y ≠ f.y → x = y) ∧ E, g |= H`. -/
theorem th20 {E f H x : TarskiSet.{u}} (hE : E ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hH : ZF_LANG.isZFFormula H)
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) :
    satisfies E f (ZF_LANG.exForm x H) ↔
      ∃ g, FUNCT_2.isFunctionOf g ZF_LANG.VAR E ∧
        (∀ y, ZF_LANG.isVariable y → FUNCT_1.apply g y ≠ FUNCT_1.apply f y → x = y) ∧
        satisfies E g H := by
  unfold ZF_LANG.exForm
  have hNegAll := th14 hE (ZF_LANG.reg_allForm_zf hx (ZF_LANG.reg_negForm_zf hH)) hf
  have hAll := th16 hE hx (ZF_LANG.reg_negForm_zf hH) hf
  constructor
  · intro h
    refine Classical.byContradiction fun hne => ?_
    have hall : satisfies E f (ZF_LANG.allForm x (ZF_LANG.negForm H)) := by
      refine hAll.mpr fun g hg hdiff => ?_
      exact Classical.byContradiction fun h => hne ⟨g, hg, hdiff, (th14 hE hH hg).mpr h⟩
    exact (hNegAll.mp hall) h
  · rintro ⟨g, hg, hdiff, hsat⟩
    refine Classical.byContradiction fun hnot => ?_
    have hall : satisfies E f (ZF_LANG.allForm x (ZF_LANG.negForm H)) := hNegAll.mpr hnot
    exact ((th14 hE hH hg).mp hsat) (hAll.mp hall g hg hdiff)

/-- `ZF_MODEL:21` (unlabeled): `E, f |= All(x, y, H) ↔ ∀ g, (∀ z, g.z ≠ f.z → x = z ∨ y = z) → E, g |= H`. -/
theorem th21 {E f H x y : TarskiSet.{u}} (hE : E ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y)
    (hH : ZF_LANG.isZFFormula H) (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) :
    satisfies E f (ZF_LANG.allForm2 x y H) ↔
      ∀ g, FUNCT_2.isFunctionOf g ZF_LANG.VAR E →
        (∀ z, ZF_LANG.isVariable z → FUNCT_1.apply g z ≠ FUNCT_1.apply f z → x = z ∨ y = z) →
        satisfies E g H := by
  unfold ZF_LANG.allForm2
  constructor
  · intro hall g hg hdiff
    have hg_mem := (isFunctionOf_iff_mem_Funcs hE).mp hg
    obtain ⟨_, hgfun, rfl, hgdom, hgrng⟩ := (FUNCT_2.def2 ZF_LANG.VAR E g).mp hg_mem
    have hgx_mem : FUNCT_1.apply g x ∈ E :=
      hgrng _ ((FUNCT_1.def3 hgfun.2).mpr ⟨x, hgdom.symm ▸ hx, rfl⟩)
    obtain ⟨h, hh, hhapp⟩ := update_val_exists hE hf hgx_mem
    have hhf : ∀ z, ZF_LANG.isVariable z → FUNCT_1.apply h z ≠ FUNCT_1.apply f z → x = z := by
      intro z hz hne
      rw [hhapp z hz] at hne
      by_cases hzx : z = x
      · exact hzx.symm
      · rw [ite_eq_right hzx] at hne; exact False.elim (hne rfl)
    have hAllY := (th16 hE hx (ZF_LANG.reg_allForm_zf hy hH) hf).mp hall h hh hhf
    have hgh : ∀ z, ZF_LANG.isVariable z → FUNCT_1.apply g z ≠ FUNCT_1.apply h z → y = z := by
      intro z hz hne
      rw [hhapp z hz] at hne
      by_cases hzx : z = x
      · subst hzx; rw [ite_eq_left rfl] at hne; exact False.elim (hne rfl)
      · rw [ite_eq_right hzx] at hne
        rcases hdiff z hz hne with h1 | h2
        · exact False.elim (hzx h1.symm)
        · exact h2
    exact (th16 hE hy hH hh).mp hAllY g hg hgh
  · intro h
    refine (th16 hE hx (ZF_LANG.reg_allForm_zf hy hH) hf).mpr fun g1 hg1 h1 => ?_
    refine (th16 hE hy hH hg1).mpr fun g2 hg2 h2 => ?_
    refine h g2 hg2 fun z hz hne => ?_
    by_cases heq : FUNCT_1.apply g2 z = FUNCT_1.apply g1 z
    · exact Or.inl (h1 z hz (heq ▸ hne))
    · exact Or.inr (h2 z hz heq)

/-- `ZF_MODEL:22` (unlabeled): `E, f |= Ex(x, y, H) ↔ ∃ g, (∀ z, g.z ≠ f.z → x = z ∨ y = z) ∧ E, g |= H`. -/
theorem th22 {E f H x y : TarskiSet.{u}} (hE : E ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y)
    (hH : ZF_LANG.isZFFormula H) (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) :
    satisfies E f (ZF_LANG.exForm2 x y H) ↔
      ∃ g, FUNCT_2.isFunctionOf g ZF_LANG.VAR E ∧
        (∀ z, ZF_LANG.isVariable z → FUNCT_1.apply g z ≠ FUNCT_1.apply f z → x = z ∨ y = z) ∧
        satisfies E g H := by
  unfold ZF_LANG.exForm2
  constructor
  · intro hex
    obtain ⟨g1, hg1, h1, hex2⟩ := (th20 hE hx (ZF_LANG.exForm_zf hy hH) hf).mp hex
    obtain ⟨g2, hg2, h2, hsat⟩ := (th20 hE hy hH hg1).mp hex2
    refine ⟨g2, hg2, fun z hz hne => ?_, hsat⟩
    by_cases heq : FUNCT_1.apply g2 z = FUNCT_1.apply g1 z
    · exact Or.inl (h1 z hz (heq ▸ hne))
    · exact Or.inr (h2 z hz heq)
  · rintro ⟨g, hg, hdiff, hsat⟩
    have hg_mem := (isFunctionOf_iff_mem_Funcs hE).mp hg
    obtain ⟨_, hgfun, rfl, hgdom, hgrng⟩ := (FUNCT_2.def2 ZF_LANG.VAR E g).mp hg_mem
    have hgx_mem : FUNCT_1.apply g x ∈ E :=
      hgrng _ ((FUNCT_1.def3 hgfun.2).mpr ⟨x, hgdom.symm ▸ hx, rfl⟩)
    obtain ⟨h, hh, hhapp⟩ := update_val_exists hE hf hgx_mem
    have hhf : ∀ z, ZF_LANG.isVariable z → FUNCT_1.apply h z ≠ FUNCT_1.apply f z → x = z := by
      intro z hz hne
      rw [hhapp z hz] at hne
      by_cases hzx : z = x
      · exact hzx.symm
      · rw [ite_eq_right hzx] at hne; exact False.elim (hne rfl)
    have hgh : ∀ z, ZF_LANG.isVariable z → FUNCT_1.apply g z ≠ FUNCT_1.apply h z → y = z := by
      intro z hz hne
      rw [hhapp z hz] at hne
      by_cases hzx : z = x
      · subst hzx; rw [ite_eq_left rfl] at hne; exact False.elim (hne rfl)
      · rw [ite_eq_right hzx] at hne
        rcases hdiff z hz hne with h1 | h2
        · exact False.elim (hzx h1.symm)
        · exact h2
    refine (th20 hE hx (ZF_LANG.exForm_zf hy hH) hf).mpr ⟨h, hh, hhf, ?_⟩
    exact (th20 hE hy hH hh).mpr ⟨g, hg, hgh, hsat⟩

-- ============================================================================
-- Validity E |= H (Def5, Th23) and ZF Axioms / Model of ZF (Def6-Def12)
-- ============================================================================

/-- `ZF_MODEL:def 5` (`Def5`): `E |= H` iff `∀ f : VAR → E, E, f |= H`. -/
def models (E H : TarskiSet.{u}) : Prop :=
  ∀ f, FUNCT_2.isFunctionOf f ZF_LANG.VAR E → satisfies E f H

/-- `ZF_MODEL:23` (unlabeled): `E |= All(x, H) ↔ E |= H`. -/
theorem th23 {E x H : TarskiSet.{u}} (hE : E ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hH : ZF_LANG.isZFFormula H) :
    models E (ZF_LANG.allForm x H) ↔ models E H := by
  constructor
  · intro hall f hf
    exact (th16 hE hx hH hf).mp (hall f hf) f hf (fun _ _ hne => False.elim (hne rfl))
  · intro h f hf
    exact (th16 hE hx hH hf).mpr fun g hg _ => h g hg

/-- `ZF_MODEL:def 6` (`Def6`): `the_axiom_of_extensionality`. -/
noncomputable def theAxiomOfExtensionality : TarskiSet.{u} :=
  ZF_LANG.allForm2 (ZF_LANG.varX ZF_LANG.num0) (ZF_LANG.varX ZF_LANG.num1)
    (ZF_LANG.impForm
      (ZF_LANG.allForm (ZF_LANG.varX ZF_LANG.num2)
        (ZF_LANG.iffForm
          (ZF_LANG.inForm (ZF_LANG.varX ZF_LANG.num2) (ZF_LANG.varX ZF_LANG.num0))
          (ZF_LANG.inForm (ZF_LANG.varX ZF_LANG.num2) (ZF_LANG.varX ZF_LANG.num1))))
      (ZF_LANG.eqForm (ZF_LANG.varX ZF_LANG.num0) (ZF_LANG.varX ZF_LANG.num1)))

/-- `ZF_MODEL:def 7` (`Def7`): `the_axiom_of_pairs`. -/
noncomputable def theAxiomOfPairs : TarskiSet.{u} :=
  ZF_LANG.allForm2 (ZF_LANG.varX ZF_LANG.num0) (ZF_LANG.varX ZF_LANG.num1)
    (ZF_LANG.exForm (ZF_LANG.varX ZF_LANG.num2)
      (ZF_LANG.allForm (ZF_LANG.varX ZF_LANG.num3)
        (ZF_LANG.iffForm
          (ZF_LANG.inForm (ZF_LANG.varX ZF_LANG.num3) (ZF_LANG.varX ZF_LANG.num2))
          (ZF_LANG.orForm
            (ZF_LANG.eqForm (ZF_LANG.varX ZF_LANG.num3) (ZF_LANG.varX ZF_LANG.num0))
            (ZF_LANG.eqForm (ZF_LANG.varX ZF_LANG.num3) (ZF_LANG.varX ZF_LANG.num1))))))

/-- `ZF_MODEL:def 8` (`Def8`): `the_axiom_of_unions`. -/
noncomputable def theAxiomOfUnions : TarskiSet.{u} :=
  ZF_LANG.allForm (ZF_LANG.varX ZF_LANG.num0)
    (ZF_LANG.exForm (ZF_LANG.varX ZF_LANG.num1)
      (ZF_LANG.allForm (ZF_LANG.varX ZF_LANG.num2)
        (ZF_LANG.iffForm
          (ZF_LANG.inForm (ZF_LANG.varX ZF_LANG.num2) (ZF_LANG.varX ZF_LANG.num1))
          (ZF_LANG.exForm (ZF_LANG.varX ZF_LANG.num3)
            (ZF_LANG.conjForm
              (ZF_LANG.inForm (ZF_LANG.varX ZF_LANG.num2) (ZF_LANG.varX ZF_LANG.num3))
              (ZF_LANG.inForm (ZF_LANG.varX ZF_LANG.num3) (ZF_LANG.varX ZF_LANG.num0)))))))

/-- `ZF_MODEL:def 9` (`Def9`): `the_axiom_of_infinity`. -/
noncomputable def theAxiomOfInfinity : TarskiSet.{u} :=
  ZF_LANG.exForm2 (ZF_LANG.varX ZF_LANG.num0) (ZF_LANG.varX ZF_LANG.num1)
    (ZF_LANG.conjForm
      (ZF_LANG.inForm (ZF_LANG.varX ZF_LANG.num1) (ZF_LANG.varX ZF_LANG.num0))
      (ZF_LANG.allForm (ZF_LANG.varX ZF_LANG.num2)
        (ZF_LANG.impForm
          (ZF_LANG.inForm (ZF_LANG.varX ZF_LANG.num2) (ZF_LANG.varX ZF_LANG.num0))
          (ZF_LANG.exForm (ZF_LANG.varX ZF_LANG.num3)
            (ZF_LANG.conjForm
              (ZF_LANG.conjForm
                (ZF_LANG.inForm (ZF_LANG.varX ZF_LANG.num3) (ZF_LANG.varX ZF_LANG.num0))
                (ZF_LANG.negForm (ZF_LANG.eqForm (ZF_LANG.varX ZF_LANG.num3) (ZF_LANG.varX ZF_LANG.num2))))
              (ZF_LANG.allForm (ZF_LANG.varX ZF_LANG.num4)
                (ZF_LANG.impForm
                  (ZF_LANG.inForm (ZF_LANG.varX ZF_LANG.num4) (ZF_LANG.varX ZF_LANG.num2))
                  (ZF_LANG.inForm (ZF_LANG.varX ZF_LANG.num4) (ZF_LANG.varX ZF_LANG.num3)))))))))

/-- `ZF_MODEL:def 10` (`Def10`): `the_axiom_of_power_sets`. -/
noncomputable def theAxiomOfPowerSets : TarskiSet.{u} :=
  ZF_LANG.allForm (ZF_LANG.varX ZF_LANG.num0)
    (ZF_LANG.exForm (ZF_LANG.varX ZF_LANG.num1)
      (ZF_LANG.allForm (ZF_LANG.varX ZF_LANG.num2)
        (ZF_LANG.iffForm
          (ZF_LANG.inForm (ZF_LANG.varX ZF_LANG.num2) (ZF_LANG.varX ZF_LANG.num1))
          (ZF_LANG.allForm (ZF_LANG.varX ZF_LANG.num3)
            (ZF_LANG.impForm
              (ZF_LANG.inForm (ZF_LANG.varX ZF_LANG.num3) (ZF_LANG.varX ZF_LANG.num2))
              (ZF_LANG.inForm (ZF_LANG.varX ZF_LANG.num3) (ZF_LANG.varX ZF_LANG.num0)))))))

/-- `ZF_MODEL:def 11` (`Def11`): `the_axiom_of_substitution_for H`. -/
noncomputable def theAxiomOfSubstitutionFor (H : TarskiSet.{u}) : TarskiSet.{u} :=
  ZF_LANG.impForm
    (ZF_LANG.allForm (ZF_LANG.varX ZF_LANG.num3)
      (ZF_LANG.exForm (ZF_LANG.varX ZF_LANG.num0)
        (ZF_LANG.allForm (ZF_LANG.varX ZF_LANG.num4)
          (ZF_LANG.iffForm H (ZF_LANG.eqForm (ZF_LANG.varX ZF_LANG.num4) (ZF_LANG.varX ZF_LANG.num0))))))
    (ZF_LANG.allForm (ZF_LANG.varX ZF_LANG.num1)
      (ZF_LANG.exForm (ZF_LANG.varX ZF_LANG.num2)
        (ZF_LANG.allForm (ZF_LANG.varX ZF_LANG.num4)
          (ZF_LANG.iffForm
            (ZF_LANG.inForm (ZF_LANG.varX ZF_LANG.num4) (ZF_LANG.varX ZF_LANG.num2))
            (ZF_LANG.exForm (ZF_LANG.varX ZF_LANG.num3)
              (ZF_LANG.conjForm
                (ZF_LANG.inForm (ZF_LANG.varX ZF_LANG.num3) (ZF_LANG.varX ZF_LANG.num1))
                H))))))

theorem theAxiomOfExtensionality_isZFFormula : ZF_LANG.isZFFormula (theAxiomOfExtensionality : TarskiSet.{u}) :=
  allForm2_zf (ZF_LANG.varX_isVariable ZF_LANG.num0_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num1_isNat)
    (ZF_LANG.impForm_zf
      (ZF_LANG.reg_allForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num2_isNat)
        (ZF_LANG.iffForm_zf
          (ZF_LANG.reg_inForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num2_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num0_isNat))
          (ZF_LANG.reg_inForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num2_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num1_isNat))))
      (ZF_LANG.reg_eqForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num0_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num1_isNat)))

theorem theAxiomOfPairs_isZFFormula : ZF_LANG.isZFFormula (theAxiomOfPairs : TarskiSet.{u}) :=
  allForm2_zf (ZF_LANG.varX_isVariable ZF_LANG.num0_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num1_isNat)
    (ZF_LANG.exForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num2_isNat)
      (ZF_LANG.reg_allForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num3_isNat)
        (ZF_LANG.iffForm_zf
          (ZF_LANG.reg_inForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num3_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num2_isNat))
          (ZF_LANG.orForm_zf
            (ZF_LANG.reg_eqForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num3_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num0_isNat))
            (ZF_LANG.reg_eqForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num3_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num1_isNat))))))

theorem theAxiomOfUnions_isZFFormula : ZF_LANG.isZFFormula (theAxiomOfUnions : TarskiSet.{u}) :=
  ZF_LANG.reg_allForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num0_isNat)
    (ZF_LANG.exForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num1_isNat)
      (ZF_LANG.reg_allForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num2_isNat)
        (ZF_LANG.iffForm_zf
          (ZF_LANG.reg_inForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num2_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num1_isNat))
          (ZF_LANG.exForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num3_isNat)
            (ZF_LANG.reg_conjForm_zf
              (ZF_LANG.reg_inForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num2_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num3_isNat))
              (ZF_LANG.reg_inForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num3_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num0_isNat)))))))

theorem theAxiomOfInfinity_isZFFormula : ZF_LANG.isZFFormula (theAxiomOfInfinity : TarskiSet.{u}) :=
  exForm2_zf (ZF_LANG.varX_isVariable ZF_LANG.num0_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num1_isNat)
    (ZF_LANG.reg_conjForm_zf
      (ZF_LANG.reg_inForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num1_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num0_isNat))
      (ZF_LANG.reg_allForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num2_isNat)
        (ZF_LANG.impForm_zf
          (ZF_LANG.reg_inForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num2_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num0_isNat))
          (ZF_LANG.exForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num3_isNat)
            (ZF_LANG.reg_conjForm_zf
              (ZF_LANG.reg_conjForm_zf
                (ZF_LANG.reg_inForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num3_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num0_isNat))
                (ZF_LANG.reg_negForm_zf (ZF_LANG.reg_eqForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num3_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num2_isNat))))
              (ZF_LANG.reg_allForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num4_isNat)
                (ZF_LANG.impForm_zf
                  (ZF_LANG.reg_inForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num4_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num2_isNat))
                  (ZF_LANG.reg_inForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num4_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num3_isNat)))))))))

theorem theAxiomOfPowerSets_isZFFormula : ZF_LANG.isZFFormula (theAxiomOfPowerSets : TarskiSet.{u}) :=
  ZF_LANG.reg_allForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num0_isNat)
    (ZF_LANG.exForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num1_isNat)
      (ZF_LANG.reg_allForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num2_isNat)
        (ZF_LANG.iffForm_zf
          (ZF_LANG.reg_inForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num2_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num1_isNat))
          (ZF_LANG.reg_allForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num3_isNat)
            (ZF_LANG.impForm_zf
              (ZF_LANG.reg_inForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num3_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num2_isNat))
              (ZF_LANG.reg_inForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num3_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num0_isNat)))))))

theorem theAxiomOfSubstitutionFor_isZFFormula {H : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H) :
    ZF_LANG.isZFFormula (theAxiomOfSubstitutionFor H) :=
  ZF_LANG.impForm_zf
    (ZF_LANG.reg_allForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num3_isNat)
      (ZF_LANG.exForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num0_isNat)
        (ZF_LANG.reg_allForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num4_isNat)
          (ZF_LANG.iffForm_zf hH
            (ZF_LANG.reg_eqForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num4_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num0_isNat))))))
    (ZF_LANG.reg_allForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num1_isNat)
      (ZF_LANG.exForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num2_isNat)
        (ZF_LANG.reg_allForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num4_isNat)
          (ZF_LANG.iffForm_zf
            (ZF_LANG.reg_inForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num4_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num2_isNat))
            (ZF_LANG.exForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num3_isNat)
              (ZF_LANG.reg_conjForm_zf
                (ZF_LANG.reg_inForm_zf (ZF_LANG.varX_isVariable ZF_LANG.num3_isNat) (ZF_LANG.varX_isVariable ZF_LANG.num1_isNat))
                hH))))))

/-- `ZF_MODEL:def 12` (`Def12`): `E is being_a_model_of_ZF`. -/
def isBeingAModelOfZF (E : TarskiSet.{u}) : Prop :=
  ORDINAL1.isEpsilonTransitive E ∧
  models E theAxiomOfPairs ∧
  models E theAxiomOfUnions ∧
  models E theAxiomOfInfinity ∧
  models E theAxiomOfPowerSets ∧
  ∀ H, ZF_LANG.isZFFormula H →
    XBOOLE_0.misses (ENUMSET1.enumset3 (ZF_LANG.varX ZF_LANG.num0) (ZF_LANG.varX ZF_LANG.num1) (ZF_LANG.varX ZF_LANG.num2)) (Free H) →
    models E (theAxiomOfSubstitutionFor H)

end ZF_MODEL
