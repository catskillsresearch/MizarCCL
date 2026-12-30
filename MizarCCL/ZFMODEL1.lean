module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.ENUMSET1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.ORDINAL1
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.ZF_LANG
public import MizarCCL.ZF_MODEL

@[expose] public section

/-!
# ZFMODEL1: Properties of ZF Models

Translation of Mizar MML article `ZFMODEL1` (by Grzegorz Bancerek, 1989)
(`vendor/mml/zfmodel1.miz`).

Covers:
- All 18 theorems (`th1`–`th18`), characterizing when an `epsilon-transitive`
  nonempty set `E` models Extensionality (`th1`), Pairs (`th2`–`th3`),
  Unions (`th4`–`th5`), Infinity (`th6`–`th7`), Power Sets (`th8`–`th9`),
  quantifier introduction & coincidence (`th10`–`th13`), definability (`th14`),
  Substitution/Replacement (`th15`–`th16`), and full `being_a_model_of_ZF`
  characterization (`th17`–`th18`).
- All 4 definitions: `defFunc'` (`Def1`), `defFunc` (`Def2`),
  `isDefinableIn` (`Def3`), `isParametricallyDefinableIn` (`Def4`).
-/

namespace ZFMODEL1

open TARSKI Classical

-- ============================================================================
-- Shorthands and internal helpers
-- ============================================================================

noncomputable abbrev x0 : TarskiSet.{u} := ZF_LANG.varX ZF_LANG.num0
noncomputable abbrev x1 : TarskiSet.{u} := ZF_LANG.varX ZF_LANG.num1
noncomputable abbrev x2 : TarskiSet.{u} := ZF_LANG.varX ZF_LANG.num2
noncomputable abbrev x3 : TarskiSet.{u} := ZF_LANG.varX ZF_LANG.num3
noncomputable abbrev x4 : TarskiSet.{u} := ZF_LANG.varX ZF_LANG.num4

private theorem hx0 : ZF_LANG.isVariable (x0 : TarskiSet.{u}) := ZF_LANG.varX_isVariable ZF_LANG.num0_isNat
private theorem hx1 : ZF_LANG.isVariable (x1 : TarskiSet.{u}) := ZF_LANG.varX_isVariable ZF_LANG.num1_isNat
private theorem hx2 : ZF_LANG.isVariable (x2 : TarskiSet.{u}) := ZF_LANG.varX_isVariable ZF_LANG.num2_isNat
private theorem hx3 : ZF_LANG.isVariable (x3 : TarskiSet.{u}) := ZF_LANG.varX_isVariable ZF_LANG.num3_isNat
private theorem hx4 : ZF_LANG.isVariable (x4 : TarskiSet.{u}) := ZF_LANG.varX_isVariable ZF_LANG.num4_isNat

private theorem misses_iff (X Y : TarskiSet.{u}) :
    XBOOLE_0.misses X Y ↔ ¬ ∃ x, x ∈ X ∧ x ∈ Y := by
  constructor
  · intro hm ⟨x, hx1, hx2⟩
    exact (XBOOLE_0.empty_iff x).mp (hm ▸ (XBOOLE_0.def4 X Y x).mpr ⟨hx1, hx2⟩)
  · intro hne
    apply TARSKI.th1; intro x
    rw [XBOOLE_0.def4, XBOOLE_0.empty_iff]
    exact ⟨fun ⟨h1, h2⟩ => hne ⟨x, h1, h2⟩, False.elim⟩

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XCMPLX_0.isComplex n :=
  XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL n ((ORDINAL1.def12 n).mp hn))

private theorem varX_inj {m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (heq : ZF_LANG.varX m = ZF_LANG.varX n) : m = n := by
  unfold ZF_LANG.varX at heq
  have h5 := nat_isComplex ZF_LANG.num5_isNat
  have hmc := nat_isComplex hm; have hnc := nat_isComplex hn
  rw [XCMPLX_0.add_comm h5 hmc, XCMPLX_0.add_comm h5 hnc] at heq
  exact XCMPLX_1.th2 hmc hnc h5 heq

private theorem ord_lt_ne {a b : TarskiSet.{u}} (h : a ∈ b) : a ≠ b :=
  fun heq => ORDINAL1.th5 (heq ▸ h) (fun _ hx => hx)

private theorem num0_in_1 : (ZF_LANG.num0 : TarskiSet.{u}) ∈ ZF_LANG.num1 := by
  have h1 : (ZF_LANG.num1 : TarskiSet.{u}) = ORDINAL1.succ ZF_LANG.num0 := by
    apply TARSKI.th1; intro x
    simp only [ZF_LANG.num1, ZF_LANG.num0, FUNCT_3.one, ORDINAL1.th8, XBOOLE_0.empty_iff, false_or, TARSKI.def1]
  rw [h1]; exact ORDINAL1.th6 ZF_LANG.num0

private theorem ord_trans_mem {a b c : TarskiSet.{u}} (hc : ORDINAL1.isOrdinal c)
    (hab : a ∈ b) (hbc : b ∈ c) : a ∈ c := hc.1 b hbc a hab

private theorem x0_ne_x1 : (x0 : TarskiSet.{u}) ≠ x1 := fun h =>
  ord_lt_ne num0_in_1 (varX_inj ZF_LANG.num0_isNat ZF_LANG.num1_isNat h)
private theorem x0_ne_x2 : (x0 : TarskiSet.{u}) ≠ x2 := fun h =>
  ord_lt_ne (ord_trans_mem (ORDINAL1.natural_isOrdinal ZF_LANG.num2_isNat) num0_in_1 (ORDINAL1.th6 ZF_LANG.num1))
    (varX_inj ZF_LANG.num0_isNat ZF_LANG.num2_isNat h)
private theorem x0_ne_x3 : (x0 : TarskiSet.{u}) ≠ x3 := fun h =>
  ord_lt_ne (ord_trans_mem (ORDINAL1.natural_isOrdinal ZF_LANG.num3_isNat)
    (ord_trans_mem (ORDINAL1.natural_isOrdinal ZF_LANG.num2_isNat) num0_in_1 (ORDINAL1.th6 ZF_LANG.num1))
    (ORDINAL1.th6 ZF_LANG.num2))
    (varX_inj ZF_LANG.num0_isNat ZF_LANG.num3_isNat h)
private theorem x0_ne_x4 : (x0 : TarskiSet.{u}) ≠ x4 := fun h =>
  ord_lt_ne (ord_trans_mem (ORDINAL1.natural_isOrdinal ZF_LANG.num4_isNat)
    (ord_trans_mem (ORDINAL1.natural_isOrdinal ZF_LANG.num3_isNat)
      (ord_trans_mem (ORDINAL1.natural_isOrdinal ZF_LANG.num2_isNat) num0_in_1 (ORDINAL1.th6 ZF_LANG.num1))
      (ORDINAL1.th6 ZF_LANG.num2))
    (ORDINAL1.th6 ZF_LANG.num3))
    (varX_inj ZF_LANG.num0_isNat ZF_LANG.num4_isNat h)
private theorem x1_ne_x2 : (x1 : TarskiSet.{u}) ≠ x2 := fun h =>
  ord_lt_ne (ORDINAL1.th6 ZF_LANG.num1) (varX_inj ZF_LANG.num1_isNat ZF_LANG.num2_isNat h)
private theorem x1_ne_x3 : (x1 : TarskiSet.{u}) ≠ x3 := fun h =>
  ord_lt_ne (ord_trans_mem (ORDINAL1.natural_isOrdinal ZF_LANG.num3_isNat) (ORDINAL1.th6 ZF_LANG.num1) (ORDINAL1.th6 ZF_LANG.num2))
    (varX_inj ZF_LANG.num1_isNat ZF_LANG.num3_isNat h)
private theorem x1_ne_x4 : (x1 : TarskiSet.{u}) ≠ x4 := fun h =>
  ord_lt_ne (ord_trans_mem (ORDINAL1.natural_isOrdinal ZF_LANG.num4_isNat)
    (ord_trans_mem (ORDINAL1.natural_isOrdinal ZF_LANG.num3_isNat) (ORDINAL1.th6 ZF_LANG.num1) (ORDINAL1.th6 ZF_LANG.num2))
    (ORDINAL1.th6 ZF_LANG.num3))
    (varX_inj ZF_LANG.num1_isNat ZF_LANG.num4_isNat h)
private theorem x2_ne_x3 : (x2 : TarskiSet.{u}) ≠ x3 := fun h =>
  ord_lt_ne (ORDINAL1.th6 ZF_LANG.num2) (varX_inj ZF_LANG.num2_isNat ZF_LANG.num3_isNat h)
private theorem x2_ne_x4 : (x2 : TarskiSet.{u}) ≠ x4 := fun h =>
  ord_lt_ne (ord_trans_mem (ORDINAL1.natural_isOrdinal ZF_LANG.num4_isNat) (ORDINAL1.th6 ZF_LANG.num2) (ORDINAL1.th6 ZF_LANG.num3))
    (varX_inj ZF_LANG.num2_isNat ZF_LANG.num4_isNat h)
private theorem x3_ne_x4 : (x3 : TarskiSet.{u}) ≠ x4 := fun h =>
  ord_lt_ne (ORDINAL1.th6 ZF_LANG.num3) (varX_inj ZF_LANG.num3_isNat ZF_LANG.num4_isNat h)

/-- Helper: `f.x ∈ E` for `f : Function of VAR, E` and `x : Variable`. -/
private theorem val_apply_mem {E f x : TarskiSet.{u}} (hE : E ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) (hx : ZF_LANG.isVariable x) :
    FUNCT_1.apply f x ∈ E := by
  have hmem := FUNCT_2.th8 hf (fun h0 => False.elim (hE h0))
  obtain ⟨_, hffun, rfl, hfdom, hfrng⟩ := (FUNCT_2.def2 ZF_LANG.VAR E f).mp hmem
  exact hfrng _ ((FUNCT_1.def3 hffun.2).mpr ⟨x, hfdom.symm ▸ hx, rfl⟩)

/-- Helper: there exists at least one valuation `f : VAR → E` when `E ≠ ∅`. -/
theorem exists_val {E : TarskiSet.{u}} (hE : E ≠ ∅) :
    ∃ f : TarskiSet.{u}, FUNCT_2.isFunctionOf f ZF_LANG.VAR E := by
  obtain ⟨f, hf⟩ := XBOOLE_0.th7 (ZF_MODEL.VAL_nonempty hE)
  exact ⟨f, FUNCT_2.th66 hf⟩

/-- Helper: update a valuation `f : VAR → E` at one variable `x` to `a ∈ E`. -/
private theorem update1 {E f x a : TarskiSet.{u}} (hE : E ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) (ha : a ∈ E) :
    ∃ g : TarskiSet.{u}, FUNCT_2.isFunctionOf g ZF_LANG.VAR E ∧
      (∀ y, ZF_LANG.isVariable y → FUNCT_1.apply g y = (if y = x then a else FUNCT_1.apply f y)) ∧
      (∀ y, ZF_LANG.isVariable y → FUNCT_1.apply g y ≠ FUNCT_1.apply f y → x = y) := by
  have hf_mem := FUNCT_2.th8 hf (fun h0 => False.elim (hE h0))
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
      exact hfrng _ ((FUNCT_1.def3 hffun.2).mpr ⟨y, hfdom.symm ▸ (hgdom ▸ hy), rfl⟩)
  have hg : FUNCT_2.isFunctionOf g ZF_LANG.VAR E :=
    FUNCT_2.th66 ((FUNCT_2.def2 ZF_LANG.VAR E g).mpr ⟨g, hgfun, rfl, hgdom, hgrng⟩)
  refine ⟨g, hg, fun y hy => by rw [hgapp y hy], fun y hy hne => ?_⟩
  rw [hgapp y hy] at hne; simp only [val] at hne
  by_cases hyx : y = x
  · exact hyx.symm
  · simp only [hyx, ↓reduceIte] at hne; exact False.elim (hne rfl)

/-- Helper: update a valuation `f : VAR → E` at two variables `x ↦ a, y ↦ b` (with `x ≠ y`). -/
private theorem update2 {E f x y a b : TarskiSet.{u}} (hE : E ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) (ha : a ∈ E) (hb : b ∈ E) (hxy : x ≠ y) :
    ∃ g : TarskiSet.{u}, FUNCT_2.isFunctionOf g ZF_LANG.VAR E ∧
      (ZF_LANG.isVariable x → FUNCT_1.apply g x = a) ∧
      (ZF_LANG.isVariable y → FUNCT_1.apply g y = b) ∧
      (∀ z, ZF_LANG.isVariable z → FUNCT_1.apply g z ≠ FUNCT_1.apply f z → x = z ∨ y = z) := by
  obtain ⟨g1, hg1, hg1app, hg1diff⟩ := update1 hE hf ha (x := x)
  obtain ⟨g2, hg2, hg2app, hg2diff⟩ := update1 hE hg1 hb (x := y)
  refine ⟨g2, hg2, ?_, ?_, ?_⟩
  · intro hx; rw [hg2app x hx, ite_eq_right hxy, hg1app x hx, ite_eq_left rfl]
  · intro hy; rw [hg2app y hy, ite_eq_left rfl]
  · intro z hz hne
    by_cases h21 : FUNCT_1.apply g2 z = FUNCT_1.apply g1 z
    · exact Or.inl (hg1diff z hz (h21 ▸ hne))
    · exact Or.inr (hg2diff z hz h21)

-- ============================================================================
-- Coincidence Lemma (Th13) and Quantifier Introduction (Th10-Th12)
-- ============================================================================

/-- `ZFMODEL1:13` (`Th13`): Coincidence lemma — satisfaction depends only on `Free H`. -/
theorem th13 {E H f g : TarskiSet.{u}} (hE : E ≠ ∅) (hH : ZF_LANG.isZFFormula H)
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) (hg : FUNCT_2.isFunctionOf g ZF_LANG.VAR E)
    (hagree : ∀ x, ZF_LANG.isVariable x → FUNCT_1.apply f x ≠ FUNCT_1.apply g x → x ∉ ZF_MODEL.Free H)
    (hsat : ZF_MODEL.satisfies E f H) :
    ZF_MODEL.satisfies E g H := by
  have hmain : ∀ F, F ∈ ZF_LANG.WFF →
      ∀ f1 g1, FUNCT_2.isFunctionOf f1 ZF_LANG.VAR E → FUNCT_2.isFunctionOf g1 ZF_LANG.VAR E →
        (∀ x, ZF_LANG.isVariable x → FUNCT_1.apply f1 x ≠ FUNCT_1.apply g1 x → x ∉ ZF_MODEL.Free F) →
        (ZF_MODEL.satisfies E f1 F ↔ ZF_MODEL.satisfies E g1 F) := by
    refine ZF_LANG.WFF_ind (fun F =>
      ∀ f1 g1, FUNCT_2.isFunctionOf f1 ZF_LANG.VAR E → FUNCT_2.isFunctionOf g1 ZF_LANG.VAR E →
        (∀ x, ZF_LANG.isVariable x → FUNCT_1.apply f1 x ≠ FUNCT_1.apply g1 x → x ∉ ZF_MODEL.Free F) →
        (ZF_MODEL.satisfies E f1 F ↔ ZF_MODEL.satisfies E g1 F)) ?_ ?_ ?_ ?_ ?_
    · intro x y hx hy f1 g1 hf1 hg1 hfg
      have hBE : ZF_LANG.isBeingEquality (ZF_LANG.eqForm x y) := ⟨x, y, hx, hy, rfl⟩
      have hfree := (ZF_MODEL.th1 (ZF_LANG.reg_eqForm_zf hx hy)).1 hBE
      obtain ⟨hV1, hV2⟩ := ZF_LANG.th1 (ZF_LANG.th36 hBE).symm
      rw [hV1, hV2] at hfree
      have hfx : FUNCT_1.apply f1 x = FUNCT_1.apply g1 x := Classical.byContradiction fun hne =>
        hfg x hx hne (hfree ▸ (TARSKI.def2 x y x).mpr (Or.inl rfl))
      have hfy : FUNCT_1.apply f1 y = FUNCT_1.apply g1 y := Classical.byContradiction fun hne =>
        hfg y hy hne (hfree ▸ (TARSKI.def2 x y y).mpr (Or.inr rfl))
      rw [ZF_MODEL.th12 hE hx hy hf1, ZF_MODEL.th12 hE hx hy hg1, hfx, hfy]
    · intro x y hx hy f1 g1 hf1 hg1 hfg
      have hBM : ZF_LANG.isBeingMembership (ZF_LANG.inForm x y) := ⟨x, y, hx, hy, rfl⟩
      have hfree := (ZF_MODEL.th1 (ZF_LANG.reg_inForm_zf hx hy)).2.1 hBM
      obtain ⟨hV1, hV2⟩ := ZF_LANG.th2 (ZF_LANG.th37 hBM).symm
      rw [hV1, hV2] at hfree
      have hfx : FUNCT_1.apply f1 x = FUNCT_1.apply g1 x := Classical.byContradiction fun hne =>
        hfg x hx hne (hfree ▸ (TARSKI.def2 x y x).mpr (Or.inl rfl))
      have hfy : FUNCT_1.apply f1 y = FUNCT_1.apply g1 y := Classical.byContradiction fun hne =>
        hfg y hy hne (hfree ▸ (TARSKI.def2 x y y).mpr (Or.inr rfl))
      rw [ZF_MODEL.th13 hE hx hy hf1, ZF_MODEL.th13 hE hx hy hg1, hfx, hfy]
    · intro F hFw hIH f1 g1 hf1 hg1 hfg
      have hF := ZF_LANG.th4.mpr hFw
      have hNeg : ZF_LANG.isNegative (ZF_LANG.negForm F) := ⟨F, hF, rfl⟩
      have hfree := (ZF_MODEL.th1 (ZF_LANG.reg_negForm_zf hF)).2.2.1 hNeg
      rw [ZF_LANG.theArgumentOf_eq hF rfl] at hfree
      have hfg' : ∀ x, ZF_LANG.isVariable x → FUNCT_1.apply f1 x ≠ FUNCT_1.apply g1 x → x ∉ ZF_MODEL.Free F :=
        fun x hx hne => hfree ▸ hfg x hx hne
      have hiff := hIH f1 g1 hf1 hg1 hfg'
      have h1 := ZF_MODEL.th14 hE hF hf1
      have h2 := ZF_MODEL.th14 hE hF hg1
      constructor
      · intro hnf; exact Classical.byContradiction fun hng => (h1.mp (hiff.mpr (h2.mpr hng))) hnf
      · intro hng; exact Classical.byContradiction fun hnf => (h2.mp (hiff.mp (h1.mpr hnf))) hng
    · intro F1 F2 hF1w hF2w hIH1 hIH2 f1 g1 hf1 hg1 hfg
      have hF1 := ZF_LANG.th4.mpr hF1w; have hF2 := ZF_LANG.th4.mpr hF2w
      have hConj : ZF_LANG.isConjunctive (ZF_LANG.conjForm F1 F2) := ⟨F1, F2, hF1, hF2, rfl⟩
      have hfree := (ZF_MODEL.th1 (ZF_LANG.reg_conjForm_zf hF1 hF2)).2.2.2.1 hConj
      have ⟨hL, hR, heq⟩ := ZF_LANG.theLeftRight_conj hConj
      obtain ⟨hLeq, hReq⟩ := ZF_LANG.th30 hL hR hF1 hF2 heq
      rw [hLeq, hReq] at hfree
      have hfg1 : ∀ x, ZF_LANG.isVariable x → FUNCT_1.apply f1 x ≠ FUNCT_1.apply g1 x → x ∉ ZF_MODEL.Free F1 :=
        fun x hx hne hm => hfg x hx hne (hfree ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inl hm))
      have hfg2 : ∀ x, ZF_LANG.isVariable x → FUNCT_1.apply f1 x ≠ FUNCT_1.apply g1 x → x ∉ ZF_MODEL.Free F2 :=
        fun x hx hne hm => hfg x hx hne (hfree ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inr hm))
      rw [ZF_MODEL.th15 hF1 hF2, ZF_MODEL.th15 hF1 hF2, hIH1 f1 g1 hf1 hg1 hfg1, hIH2 f1 g1 hf1 hg1 hfg2]
    · intro x F hx hFw hIH f1 g1 hf1 hg1 hfg
      have hF := ZF_LANG.th4.mpr hFw
      have hUni : ZF_LANG.isUniversal (ZF_LANG.allForm x F) := ⟨x, F, hx, hF, rfl⟩
      have hfree := (ZF_MODEL.th1 (ZF_LANG.reg_allForm_zf hx hF)).2.2.2.2 hUni
      have ⟨_, hS, heq⟩ := ZF_LANG.boundScope_univ hUni
      obtain ⟨hBeq, hSeq⟩ := ZF_LANG.th3 hS.1.1 hF.1.1 heq
      rw [hBeq, hSeq] at hfree
      rw [ZF_MODEL.th16 hE hx hF hf1, ZF_MODEL.th16 hE hx hF hg1]
      constructor
      · intro hall g2 hg2 hg2diff
        obtain ⟨f2, hf2, hf2app, hf2diff⟩ := update1 hE hf1 (val_apply_mem hE hg2 hx) (x := x)
        have hfg2 : ∀ y, ZF_LANG.isVariable y → FUNCT_1.apply f2 y ≠ FUNCT_1.apply g2 y → y ∉ ZF_MODEL.Free F := by
          intro y hy hne hm
          rw [hf2app y hy] at hne
          by_cases hyx : y = x
          · subst hyx; rw [ite_eq_left rfl] at hne; exact hne rfl
          · rw [ite_eq_right hyx] at hne
            have hg2y : FUNCT_1.apply g2 y = FUNCT_1.apply g1 y := Classical.byContradiction fun h =>
              hyx (hg2diff y hy h).symm
            rw [hg2y] at hne
            exact hfg y hy hne (hfree ▸ (XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨hm, fun hs => hyx ((TARSKI.def1 _ _).mp hs)⟩)
        exact (hIH f2 g2 hf2 hg2 hfg2).mp (hall f2 hf2 hf2diff)
      · intro hall f2 hf2 hf2diff
        obtain ⟨g2, hg2, hg2app, hg2diff⟩ := update1 hE hg1 (val_apply_mem hE hf2 hx) (x := x)
        have hfg2 : ∀ y, ZF_LANG.isVariable y → FUNCT_1.apply f2 y ≠ FUNCT_1.apply g2 y → y ∉ ZF_MODEL.Free F := by
          intro y hy hne hm
          rw [hg2app y hy] at hne
          by_cases hyx : y = x
          · subst hyx; rw [ite_eq_left rfl] at hne; exact hne rfl
          · rw [ite_eq_right hyx] at hne
            have hf2y : FUNCT_1.apply f2 y = FUNCT_1.apply f1 y := Classical.byContradiction fun h =>
              hyx (hf2diff y hy h).symm
            rw [hf2y] at hne
            exact hfg y hy hne (hfree ▸ (XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨hm, fun hs => hyx ((TARSKI.def1 _ _).mp hs)⟩)
        exact (hIH f2 g2 hf2 hg2 hfg2).mpr (hall g2 hg2 hg2diff)
  exact (hmain H hH.2 f g hf hg hagree).mp hsat

/-- `ZFMODEL1:10` (`Th10`): `x ∉ Free H ∧ E, f |= H → E, f |= All(x, H)`. -/
theorem th10 {E H f x : TarskiSet.{u}} (hE : E ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hH : ZF_LANG.isZFFormula H)
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E)
    (hnfree : x ∉ ZF_MODEL.Free H) (hsat : ZF_MODEL.satisfies E f H) :
    ZF_MODEL.satisfies E f (ZF_LANG.allForm x H) := by
  refine (ZF_MODEL.th16 hE hx hH hf).mpr fun g hg hdiff => ?_
  refine th13 hE hH hf hg (fun y hy hne => ?_) hsat
  have hxy := hdiff y hy (fun h => hne h.symm)
  exact hxy ▸ hnfree

/-- `ZFMODEL1:11` (`Th11`): `{x, y} misses Free H ∧ E, f |= H → E, f |= All(x, y, H)`. -/
theorem th11 {E H f x y : TarskiSet.{u}} (hE : E ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) (hH : ZF_LANG.isZFFormula H)
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E)
    (hmiss : XBOOLE_0.misses (TARSKI.upair x y) (ZF_MODEL.Free H))
    (hsat : ZF_MODEL.satisfies E f H) :
    ZF_MODEL.satisfies E f (ZF_LANG.allForm2 x y H) := by
  refine (ZF_MODEL.th21 hE hx hy hH hf).mpr fun g hg hdiff => ?_
  refine th13 hE hH hf hg (fun z hz hne hm => ?_) hsat
  have hdisj := (misses_iff _ _).mp hmiss
  rcases hdiff z hz (fun h => hne h.symm) with rfl | rfl
  · exact hdisj ⟨x, (TARSKI.def2 _ _ _).mpr (Or.inl rfl), hm⟩
  · exact hdisj ⟨y, (TARSKI.def2 _ _ _).mpr (Or.inr rfl), hm⟩

/-- `ZFMODEL1:12` (unlabeled): `{x, y, z} misses Free H ∧ E, f |= H → E, f |= All(x, y, z, H)`. -/
theorem th12 {E H f x y z : TarskiSet.{u}} (hE : E ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) (hz : ZF_LANG.isVariable z)
    (hH : ZF_LANG.isZFFormula H) (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E)
    (hmiss : XBOOLE_0.misses (ENUMSET1.enumset3 x y z) (ZF_MODEL.Free H))
    (hsat : ZF_MODEL.satisfies E f H) :
    ZF_MODEL.satisfies E f (ZF_LANG.allForm3 x y z H) := by
  unfold ZF_LANG.allForm3
  have hdisj := (misses_iff _ _).mp hmiss
  have hxy : XBOOLE_0.misses (TARSKI.upair y z) (ZF_MODEL.Free H) := by
    refine (misses_iff _ _).mpr fun ⟨w, hw1, hw2⟩ => ?_
    rcases (TARSKI.def2 _ _ _).mp hw1 with rfl | rfl
    · exact hdisj ⟨w, (ENUMSET1.def1 _ _ _ _).mpr (Or.inr (Or.inl rfl)), hw2⟩
    · exact hdisj ⟨w, (ENUMSET1.def1 _ _ _ _).mpr (Or.inr (Or.inr rfl)), hw2⟩
  have hfree_yz : x ∉ ZF_MODEL.Free (ZF_LANG.allForm2 y z H) := by
    unfold ZF_LANG.allForm2
    have hU1 : ZF_LANG.isUniversal (ZF_LANG.allForm y (ZF_LANG.allForm z H)) :=
      ⟨y, ZF_LANG.allForm z H, hy, ZF_LANG.reg_allForm_zf hz hH, rfl⟩
    have hU2 : ZF_LANG.isUniversal (ZF_LANG.allForm z H) := ⟨z, H, hz, hH, rfl⟩
    have hf1 := (ZF_MODEL.th1 (ZF_LANG.reg_allForm_zf hy (ZF_LANG.reg_allForm_zf hz hH))).2.2.2.2 hU1
    have hf2 := (ZF_MODEL.th1 (ZF_LANG.reg_allForm_zf hz hH)).2.2.2.2 hU2
    have ⟨_, hS1, heq1⟩ := ZF_LANG.boundScope_univ hU1
    obtain ⟨hB1, hSeq1⟩ := ZF_LANG.th3 hS1.1.1 (ZF_LANG.reg_allForm_zf hz hH).1.1 heq1
    have ⟨_, hS2, heq2⟩ := ZF_LANG.boundScope_univ hU2
    obtain ⟨hB2, hSeq2⟩ := ZF_LANG.th3 hS2.1.1 hH.1.1 heq2
    rw [hB1, hSeq1, hf2, hB2, hSeq2] at hf1
    intro hxm
    rw [hf1] at hxm
    have hxm' := ((XBOOLE_0.sdiffSet_iff _ _ _).mp ((XBOOLE_0.sdiffSet_iff _ _ _).mp hxm).1).1
    exact hdisj ⟨x, (ENUMSET1.def1 _ _ _ _).mpr (Or.inl rfl), hxm'⟩
  exact th10 hE hx (ZF_LANG.reg_allForm_zf hy (ZF_LANG.reg_allForm_zf hz hH)) hf hfree_yz
    (th11 hE hy hz hH hf hxy hsat)

-- ============================================================================
-- Characterization of ZF Axioms in Epsilon-Transitive Models (Th1-Th9)
-- ============================================================================

/-- `ZFMODEL1:1` (unlabeled): `E is epsilon-transitive → E |= the_axiom_of_extensionality`. -/
theorem th1 {E : TarskiSet.{u}} (hE : E ≠ ∅) (htr : ORDINAL1.isEpsilonTransitive E) :
    ZF_MODEL.models E ZF_MODEL.theAxiomOfExtensionality := by
  have hInner : ZF_LANG.isZFFormula
      (ZF_LANG.impForm
        (ZF_LANG.allForm x2 (ZF_LANG.iffForm (ZF_LANG.inForm x2 x0) (ZF_LANG.inForm x2 x1)))
        (ZF_LANG.eqForm x0 x1)) :=
    ZF_LANG.impForm_zf
      (ZF_LANG.reg_allForm_zf hx2 (ZF_LANG.iffForm_zf (ZF_LANG.reg_inForm_zf hx2 hx0) (ZF_LANG.reg_inForm_zf hx2 hx1)))
      (ZF_LANG.reg_eqForm_zf hx0 hx1)
  intro f hf
  unfold ZF_MODEL.theAxiomOfExtensionality
  refine (ZF_MODEL.th21 hE hx0 hx1 hInner hf).mpr fun g hg _ => ?_
  refine (ZF_MODEL.th18 hE
    (ZF_LANG.reg_allForm_zf hx2 (ZF_LANG.iffForm_zf (ZF_LANG.reg_inForm_zf hx2 hx0) (ZF_LANG.reg_inForm_zf hx2 hx1)))
    (ZF_LANG.reg_eqForm_zf hx0 hx1) hg).mpr fun hall => ?_
  refine (ZF_MODEL.th12 hE hx0 hx1 hg).mpr ?_
  apply TARSKI.th1; intro z
  have hgx0 : FUNCT_1.apply g x0 ∈ E := val_apply_mem hE hg hx0
  have hgx1 : FUNCT_1.apply g x1 ∈ E := val_apply_mem hE hg hx1
  have hmem_iff : ∀ w, w ∈ E → (w ∈ FUNCT_1.apply g x0 ↔ w ∈ FUNCT_1.apply g x1) := by
    intro w hw
    obtain ⟨h, hh, hhapp, hhdiff⟩ := update1 hE hg hw (x := x2)
    have hiff := (ZF_MODEL.th16 hE hx2 (ZF_LANG.iffForm_zf (ZF_LANG.reg_inForm_zf hx2 hx0) (ZF_LANG.reg_inForm_zf hx2 hx1)) hg).mp hall h hh hhdiff
    have hiff' := (ZF_MODEL.th19 hE (ZF_LANG.reg_inForm_zf hx2 hx0) (ZF_LANG.reg_inForm_zf hx2 hx1) hh).mp hiff
    rw [ZF_MODEL.th13 hE hx2 hx0 hh, ZF_MODEL.th13 hE hx2 hx1 hh] at hiff'
    rw [hhapp x2 hx2, ite_eq_left rfl, hhapp x0 hx0, ite_eq_right x0_ne_x2, hhapp x1 hx1, ite_eq_right x1_ne_x2] at hiff'
    exact hiff'
  exact ⟨fun hz => (hmem_iff z (htr _ hgx0 z hz)).mp hz, fun hz => (hmem_iff z (htr _ hgx1 z hz)).mpr hz⟩

/-- `ZFMODEL1:2` (`Th2`): `E is epsilon-transitive → (E |= the_axiom_of_pairs ↔ ∀ u v ∈ E, {u, v} ∈ E)`. -/
theorem th2 {E : TarskiSet.{u}} (hE : E ≠ ∅) (htr : ORDINAL1.isEpsilonTransitive E) :
    ZF_MODEL.models E ZF_MODEL.theAxiomOfPairs ↔ ∀ u v, u ∈ E → v ∈ E → TARSKI.upair u v ∈ E := by
  have hF3 : ZF_LANG.isZFFormula
      (ZF_LANG.iffForm (ZF_LANG.inForm x3 x2) (ZF_LANG.orForm (ZF_LANG.eqForm x3 x0) (ZF_LANG.eqForm x3 x1))) :=
    ZF_LANG.iffForm_zf (ZF_LANG.reg_inForm_zf hx3 hx2) (ZF_LANG.orForm_zf (ZF_LANG.reg_eqForm_zf hx3 hx0) (ZF_LANG.reg_eqForm_zf hx3 hx1))
  have hF2 := ZF_LANG.reg_allForm_zf hx3 hF3
  have hF1 := ZF_LANG.exForm_zf hx2 hF2
  constructor
  · intro hmod u v hu hv
    obtain ⟨f, hf⟩ := exists_val hE
    obtain ⟨g, hg, hgx0, hgx1, hgdiff⟩ := update2 hE hf hu hv x0_ne_x1
    have hsat := (ZF_MODEL.th21 hE hx0 hx1 hF1 hf).mp (hmod f hf) g hg hgdiff
    obtain ⟨h, hh, hhdiff, hall⟩ := (ZF_MODEL.th20 hE hx2 hF2 hg).mp hsat
    have hhx0 : FUNCT_1.apply h x0 = u := by
      have : FUNCT_1.apply h x0 = FUNCT_1.apply g x0 := Classical.byContradiction fun hne => x0_ne_x2 (hhdiff x0 hx0 hne).symm
      rw [this, hgx0 hx0]
    have hhx1 : FUNCT_1.apply h x1 = v := by
      have : FUNCT_1.apply h x1 = FUNCT_1.apply g x1 := Classical.byContradiction fun hne => x1_ne_x2 (hhdiff x1 hx1 hne).symm
      rw [this, hgx1 hx1]
    have hhx2 : FUNCT_1.apply h x2 ∈ E := val_apply_mem hE hh hx2
    have heq : FUNCT_1.apply h x2 = TARSKI.upair u v := by
      apply TARSKI.th1; intro z
      rw [TARSKI.def2]
      constructor
      · intro hz
        obtain ⟨k, hk, hkapp, hkdiff⟩ := update1 hE hh (htr _ hhx2 z hz) (x := x3)
        have h3 := (ZF_MODEL.th16 hE hx3 hF3 hh).mp hall k hk hkdiff
        have h3' := (ZF_MODEL.th19 hE (ZF_LANG.reg_inForm_zf hx3 hx2)
          (ZF_LANG.orForm_zf (ZF_LANG.reg_eqForm_zf hx3 hx0) (ZF_LANG.reg_eqForm_zf hx3 hx1)) hk).mp h3
        rw [ZF_MODEL.th13 hE hx3 hx2 hk, ZF_MODEL.th17 hE (ZF_LANG.reg_eqForm_zf hx3 hx0) (ZF_LANG.reg_eqForm_zf hx3 hx1) hk,
            ZF_MODEL.th12 hE hx3 hx0 hk, ZF_MODEL.th12 hE hx3 hx1 hk] at h3'
        rw [hkapp x3 hx3, ite_eq_left rfl, hkapp x2 hx2, ite_eq_right x2_ne_x3,
            hkapp x0 hx0, ite_eq_right x0_ne_x3, hkapp x1 hx1, ite_eq_right x1_ne_x3, hhx0, hhx1] at h3'
        exact h3'.mp hz
      · rintro (rfl | rfl)
        · obtain ⟨k, hk, hkapp, hkdiff⟩ := update1 hE hh hu (x := x3)
          have h3 := (ZF_MODEL.th16 hE hx3 hF3 hh).mp hall k hk hkdiff
          have h3' := (ZF_MODEL.th19 hE (ZF_LANG.reg_inForm_zf hx3 hx2)
            (ZF_LANG.orForm_zf (ZF_LANG.reg_eqForm_zf hx3 hx0) (ZF_LANG.reg_eqForm_zf hx3 hx1)) hk).mp h3
          rw [ZF_MODEL.th13 hE hx3 hx2 hk, ZF_MODEL.th17 hE (ZF_LANG.reg_eqForm_zf hx3 hx0) (ZF_LANG.reg_eqForm_zf hx3 hx1) hk,
              ZF_MODEL.th12 hE hx3 hx0 hk, ZF_MODEL.th12 hE hx3 hx1 hk] at h3'
          rw [hkapp x3 hx3, ite_eq_left rfl, hkapp x2 hx2, ite_eq_right x2_ne_x3,
              hkapp x0 hx0, ite_eq_right x0_ne_x3, hkapp x1 hx1, ite_eq_right x1_ne_x3, hhx0, hhx1] at h3'
          exact h3'.mpr (Or.inl rfl)
        · obtain ⟨k, hk, hkapp, hkdiff⟩ := update1 hE hh hv (x := x3)
          have h3 := (ZF_MODEL.th16 hE hx3 hF3 hh).mp hall k hk hkdiff
          have h3' := (ZF_MODEL.th19 hE (ZF_LANG.reg_inForm_zf hx3 hx2)
            (ZF_LANG.orForm_zf (ZF_LANG.reg_eqForm_zf hx3 hx0) (ZF_LANG.reg_eqForm_zf hx3 hx1)) hk).mp h3
          rw [ZF_MODEL.th13 hE hx3 hx2 hk, ZF_MODEL.th17 hE (ZF_LANG.reg_eqForm_zf hx3 hx0) (ZF_LANG.reg_eqForm_zf hx3 hx1) hk,
              ZF_MODEL.th12 hE hx3 hx0 hk, ZF_MODEL.th12 hE hx3 hx1 hk] at h3'
          rw [hkapp x3 hx3, ite_eq_left rfl, hkapp x2 hx2, ite_eq_right x2_ne_x3,
              hkapp x0 hx0, ite_eq_right x0_ne_x3, hkapp x1 hx1, ite_eq_right x1_ne_x3, hhx0, hhx1] at h3'
          exact h3'.mpr (Or.inr rfl)
    exact heq ▸ hhx2
  · intro hpairs f hf
    unfold ZF_MODEL.theAxiomOfPairs
    refine (ZF_MODEL.th21 hE hx0 hx1 hF1 hf).mpr fun g hg _ => ?_
    have hpair_mem : TARSKI.upair (FUNCT_1.apply g x0) (FUNCT_1.apply g x1) ∈ E :=
      hpairs _ _ (val_apply_mem hE hg hx0) (val_apply_mem hE hg hx1)
    obtain ⟨h, hh, hhapp, hhdiff⟩ := update1 hE hg hpair_mem (x := x2)
    refine (ZF_MODEL.th20 hE hx2 hF2 hg).mpr ⟨h, hh, hhdiff, ?_⟩
    refine (ZF_MODEL.th16 hE hx3 hF3 hh).mpr fun k hk hkdiff => ?_
    refine (ZF_MODEL.th19 hE (ZF_LANG.reg_inForm_zf hx3 hx2)
      (ZF_LANG.orForm_zf (ZF_LANG.reg_eqForm_zf hx3 hx0) (ZF_LANG.reg_eqForm_zf hx3 hx1)) hk).mpr ?_
    rw [ZF_MODEL.th13 hE hx3 hx2 hk, ZF_MODEL.th17 hE (ZF_LANG.reg_eqForm_zf hx3 hx0) (ZF_LANG.reg_eqForm_zf hx3 hx1) hk,
        ZF_MODEL.th12 hE hx3 hx0 hk, ZF_MODEL.th12 hE hx3 hx1 hk]
    have hkx2 : FUNCT_1.apply k x2 = TARSKI.upair (FUNCT_1.apply g x0) (FUNCT_1.apply g x1) := by
      have : FUNCT_1.apply k x2 = FUNCT_1.apply h x2 := Classical.byContradiction fun hne => x2_ne_x3 (hkdiff x2 hx2 hne).symm
      rw [this, hhapp x2 hx2, ite_eq_left rfl]
    have hkx0 : FUNCT_1.apply k x0 = FUNCT_1.apply g x0 := by
      have : FUNCT_1.apply k x0 = FUNCT_1.apply h x0 := Classical.byContradiction fun hne => x0_ne_x3 (hkdiff x0 hx0 hne).symm
      rw [this, hhapp x0 hx0, ite_eq_right x0_ne_x2]
    have hkx1 : FUNCT_1.apply k x1 = FUNCT_1.apply g x1 := by
      have : FUNCT_1.apply k x1 = FUNCT_1.apply h x1 := Classical.byContradiction fun hne => x1_ne_x3 (hkdiff x1 hx1 hne).symm
      rw [this, hhapp x1 hx1, ite_eq_right x1_ne_x2]
    rw [hkx2, hkx0, hkx1, TARSKI.def2]

/-- `ZFMODEL1:3` (unlabeled): same as `th2` for arbitrary sets `X, Y ∈ E`. -/
theorem th3 {E : TarskiSet.{u}} (hE : E ≠ ∅) (htr : ORDINAL1.isEpsilonTransitive E) :
    ZF_MODEL.models E ZF_MODEL.theAxiomOfPairs ↔ ∀ X Y, X ∈ E → Y ∈ E → TARSKI.upair X Y ∈ E :=
  th2 hE htr

/-- `ZFMODEL1:4` (`Th4`): `E is epsilon-transitive → (E |= the_axiom_of_unions ↔ ∀ u ∈ E, union u ∈ E)`. -/
theorem th4 {E : TarskiSet.{u}} (hE : E ≠ ∅) (htr : ORDINAL1.isEpsilonTransitive E) :
    ZF_MODEL.models E ZF_MODEL.theAxiomOfUnions ↔ ∀ u, u ∈ E → TARSKI.union u ∈ E := by
  have hF4 := ZF_LANG.reg_conjForm_zf (ZF_LANG.reg_inForm_zf hx2 hx3) (ZF_LANG.reg_inForm_zf hx3 hx0)
  have hF3 := ZF_LANG.iffForm_zf (ZF_LANG.reg_inForm_zf hx2 hx1) (ZF_LANG.exForm_zf hx3 hF4)
  have hF2 := ZF_LANG.reg_allForm_zf hx2 hF3
  have hF1 := ZF_LANG.exForm_zf hx1 hF2
  constructor
  · intro hmod u hu
    obtain ⟨f, hf⟩ := exists_val hE
    obtain ⟨g, hg, hgapp, hgdiff⟩ := update1 hE hf hu (x := x0)
    have hsat := (ZF_MODEL.th16 hE hx0 hF1 hf).mp (hmod f hf) g hg hgdiff
    obtain ⟨h, hh, hhdiff, hall⟩ := (ZF_MODEL.th20 hE hx1 hF2 hg).mp hsat
    have hhx0 : FUNCT_1.apply h x0 = u := by
      have : FUNCT_1.apply h x0 = FUNCT_1.apply g x0 := Classical.byContradiction fun hne => x0_ne_x1 (hhdiff x0 hx0 hne).symm
      rw [this, hgapp x0 hx0, ite_eq_left rfl]
    have hhx1 : FUNCT_1.apply h x1 ∈ E := val_apply_mem hE hh hx1
    have heq : FUNCT_1.apply h x1 = TARSKI.union u := by
      apply TARSKI.th1; intro z
      rw [TARSKI.def4]
      constructor
      · intro hz
        obtain ⟨k, hk, hkapp, hkdiff⟩ := update1 hE hh (htr _ hhx1 z hz) (x := x2)
        have h3 := (ZF_MODEL.th16 hE hx2 hF3 hh).mp hall k hk hkdiff
        have h3' := (ZF_MODEL.th19 hE (ZF_LANG.reg_inForm_zf hx2 hx1) (ZF_LANG.exForm_zf hx3 hF4) hk).mp h3
        rw [ZF_MODEL.th13 hE hx2 hx1 hk, hkapp x2 hx2, ite_eq_left rfl, hkapp x1 hx1, ite_eq_right x1_ne_x2] at h3'
        obtain ⟨m, hm, hmdiff, hconj⟩ := (ZF_MODEL.th20 hE hx3 hF4 hk).mp (h3'.mp hz)
        obtain ⟨hm1, hm2⟩ := (ZF_MODEL.th15 (ZF_LANG.reg_inForm_zf hx2 hx3) (ZF_LANG.reg_inForm_zf hx3 hx0)).mp hconj
        rw [ZF_MODEL.th13 hE hx2 hx3 hm] at hm1
        rw [ZF_MODEL.th13 hE hx3 hx0 hm] at hm2
        have hmx2 : FUNCT_1.apply m x2 = z := by
          have : FUNCT_1.apply m x2 = FUNCT_1.apply k x2 := Classical.byContradiction fun hne => x2_ne_x3 (hmdiff x2 hx2 hne).symm
          rw [this, hkapp x2 hx2, ite_eq_left rfl]
        have hmx0 : FUNCT_1.apply m x0 = u := by
          have : FUNCT_1.apply m x0 = FUNCT_1.apply k x0 := Classical.byContradiction fun hne => x0_ne_x3 (hmdiff x0 hx0 hne).symm
          rw [this, hkapp x0 hx0, ite_eq_right x0_ne_x2, hhx0]
        exact ⟨FUNCT_1.apply m x3, hmx2 ▸ hm1, hmx0 ▸ hm2⟩
      · rintro ⟨Y, hzY, hYu⟩
        have hYE : Y ∈ E := htr u hu Y hYu
        have hzE : z ∈ E := htr Y hYE z hzY
        obtain ⟨k, hk, hkapp, hkdiff⟩ := update1 hE hh hzE (x := x2)
        have h3 := (ZF_MODEL.th16 hE hx2 hF3 hh).mp hall k hk hkdiff
        have h3' := (ZF_MODEL.th19 hE (ZF_LANG.reg_inForm_zf hx2 hx1) (ZF_LANG.exForm_zf hx3 hF4) hk).mp h3
        rw [ZF_MODEL.th13 hE hx2 hx1 hk, hkapp x2 hx2, ite_eq_left rfl, hkapp x1 hx1, ite_eq_right x1_ne_x2] at h3'
        refine h3'.mpr ((ZF_MODEL.th20 hE hx3 hF4 hk).mpr ?_)
        obtain ⟨m, hm, hmapp, hmdiff⟩ := update1 hE hk hYE (x := x3)
        refine ⟨m, hm, hmdiff, (ZF_MODEL.th15 (ZF_LANG.reg_inForm_zf hx2 hx3) (ZF_LANG.reg_inForm_zf hx3 hx0)).mpr ⟨?_, ?_⟩⟩
        · rw [ZF_MODEL.th13 hE hx2 hx3 hm, hmapp x2 hx2, ite_eq_right x2_ne_x3, hkapp x2 hx2, ite_eq_left rfl, hmapp x3 hx3, ite_eq_left rfl]
          exact hzY
        · rw [ZF_MODEL.th13 hE hx3 hx0 hm, hmapp x3 hx3, ite_eq_left rfl, hmapp x0 hx0, ite_eq_right x0_ne_x3, hkapp x0 hx0, ite_eq_right x0_ne_x2, hhx0]
          exact hYu
    exact heq ▸ hhx1
  · intro hunions f hf
    unfold ZF_MODEL.theAxiomOfUnions
    refine (ZF_MODEL.th16 hE hx0 hF1 hf).mpr fun g hg _ => ?_
    have huE : TARSKI.union (FUNCT_1.apply g x0) ∈ E := hunions _ (val_apply_mem hE hg hx0)
    obtain ⟨h, hh, hhapp, hhdiff⟩ := update1 hE hg huE (x := x1)
    refine (ZF_MODEL.th20 hE hx1 hF2 hg).mpr ⟨h, hh, hhdiff, ?_⟩
    refine (ZF_MODEL.th16 hE hx2 hF3 hh).mpr fun k hk hkdiff => ?_
    refine (ZF_MODEL.th19 hE (ZF_LANG.reg_inForm_zf hx2 hx1) (ZF_LANG.exForm_zf hx3 hF4) hk).mpr ?_
    rw [ZF_MODEL.th13 hE hx2 hx1 hk, ZF_MODEL.th20 hE hx3 hF4 hk]
    have hkx1 : FUNCT_1.apply k x1 = TARSKI.union (FUNCT_1.apply g x0) := by
      have : FUNCT_1.apply k x1 = FUNCT_1.apply h x1 := Classical.byContradiction fun hne => x1_ne_x2 (hkdiff x1 hx1 hne).symm
      rw [this, hhapp x1 hx1, ite_eq_left rfl]
    have hkx0 : FUNCT_1.apply k x0 = FUNCT_1.apply g x0 := by
      have : FUNCT_1.apply k x0 = FUNCT_1.apply h x0 := Classical.byContradiction fun hne => x0_ne_x2 (hkdiff x0 hx0 hne).symm
      rw [this, hhapp x0 hx0, ite_eq_right x0_ne_x1]
    rw [hkx1, TARSKI.def4]
    constructor
    · rintro ⟨Y, hzY, hYg⟩
      obtain ⟨m, hm, hmapp, hmdiff⟩ := update1 hE hk (htr _ (val_apply_mem hE hg hx0) Y hYg) (x := x3)
      refine ⟨m, hm, hmdiff, (ZF_MODEL.th15 (ZF_LANG.reg_inForm_zf hx2 hx3) (ZF_LANG.reg_inForm_zf hx3 hx0)).mpr ⟨?_, ?_⟩⟩
      · rw [ZF_MODEL.th13 hE hx2 hx3 hm, hmapp x2 hx2, ite_eq_right x2_ne_x3, hmapp x3 hx3, ite_eq_left rfl]; exact hzY
      · rw [ZF_MODEL.th13 hE hx3 hx0 hm, hmapp x3 hx3, ite_eq_left rfl, hmapp x0 hx0, ite_eq_right x0_ne_x3, hkx0]; exact hYg
    · rintro ⟨m, hm, hmdiff, hconj⟩
      obtain ⟨hm1, hm2⟩ := (ZF_MODEL.th15 (ZF_LANG.reg_inForm_zf hx2 hx3) (ZF_LANG.reg_inForm_zf hx3 hx0)).mp hconj
      rw [ZF_MODEL.th13 hE hx2 hx3 hm] at hm1
      rw [ZF_MODEL.th13 hE hx3 hx0 hm] at hm2
      have hmx2 : FUNCT_1.apply m x2 = FUNCT_1.apply k x2 := Classical.byContradiction fun hne => x2_ne_x3 (hmdiff x2 hx2 hne).symm
      have hmx0 : FUNCT_1.apply m x0 = FUNCT_1.apply g x0 := by
        have : FUNCT_1.apply m x0 = FUNCT_1.apply k x0 := Classical.byContradiction fun hne => x0_ne_x3 (hmdiff x0 hx0 hne).symm
        rw [this, hkx0]
      exact ⟨FUNCT_1.apply m x3, hmx2 ▸ hm1, hmx0 ▸ hm2⟩

/-- `ZFMODEL1:5` (unlabeled): same as `th4` for arbitrary set `X ∈ E`. -/
theorem th5 {E : TarskiSet.{u}} (hE : E ≠ ∅) (htr : ORDINAL1.isEpsilonTransitive E) :
    ZF_MODEL.models E ZF_MODEL.theAxiomOfUnions ↔ ∀ X, X ∈ E → TARSKI.union X ∈ E :=
  th4 hE htr

/-- `ZFMODEL1:6` (`Th6`): `E is epsilon-transitive → (E |= the_axiom_of_infinity ↔ ∃ u ∈ E, u ≠ ∅ ∧ ∀ v ∈ u, ∃ w ∈ E, v ⊂ w ∧ w ∈ u)`. -/
theorem th6 {E : TarskiSet.{u}} (hE : E ≠ ∅) (htr : ORDINAL1.isEpsilonTransitive E) :
    ZF_MODEL.models E ZF_MODEL.theAxiomOfInfinity ↔
      ∃ u, u ∈ E ∧ u ≠ ∅ ∧ ∀ v, v ∈ u → ∃ w, w ∈ E ∧ (v ⊆ w ∧ v ≠ w) ∧ w ∈ u := by
  have hSub := ZF_LANG.reg_allForm_zf hx4 (ZF_LANG.impForm_zf (ZF_LANG.reg_inForm_zf hx4 hx2) (ZF_LANG.reg_inForm_zf hx4 hx3))
  have hStep := ZF_LANG.reg_conjForm_zf
    (ZF_LANG.reg_conjForm_zf (ZF_LANG.reg_inForm_zf hx3 hx0) (ZF_LANG.reg_negForm_zf (ZF_LANG.reg_eqForm_zf hx3 hx2)))
    hSub
  have hImp := ZF_LANG.impForm_zf (ZF_LANG.reg_inForm_zf hx2 hx0) (ZF_LANG.exForm_zf hx3 hStep)
  have hAll2 := ZF_LANG.reg_allForm_zf hx2 hImp
  have hBody := ZF_LANG.reg_conjForm_zf (ZF_LANG.reg_inForm_zf hx1 hx0) hAll2
  constructor
  · intro hmod
    obtain ⟨f, hf⟩ := exists_val hE
    obtain ⟨g, hg, _, hconj⟩ := (ZF_MODEL.th22 hE hx0 hx1 hBody hf).mp (hmod f hf)
    obtain ⟨h10, hall⟩ := (ZF_MODEL.th15 (ZF_LANG.reg_inForm_zf hx1 hx0) hAll2).mp hconj
    rw [ZF_MODEL.th13 hE hx1 hx0 hg] at h10
    have hgx0 : FUNCT_1.apply g x0 ∈ E := val_apply_mem hE hg hx0
    refine ⟨FUNCT_1.apply g x0, hgx0, fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ h10), ?_⟩
    intro v hvu
    have hvE : v ∈ E := htr _ hgx0 v hvu
    obtain ⟨h, hh, hhapp, hhdiff⟩ := update1 hE hg hvE (x := x2)
    have himp := (ZF_MODEL.th16 hE hx2 hImp hg).mp hall h hh hhdiff
    have hhx0 : FUNCT_1.apply h x0 = FUNCT_1.apply g x0 := by rw [hhapp x0 hx0, ite_eq_right x0_ne_x2]
    have hhx2 : FUNCT_1.apply h x2 = v := by rw [hhapp x2 hx2, ite_eq_left rfl]
    have hex := (ZF_MODEL.th18 hE (ZF_LANG.reg_inForm_zf hx2 hx0) (ZF_LANG.exForm_zf hx3 hStep) hh).mp himp
      ((ZF_MODEL.th13 hE hx2 hx0 hh).mpr (by rw [hhx2, hhx0]; exact hvu))
    obtain ⟨k, hk, hkdiff, hkstep⟩ := (ZF_MODEL.th20 hE hx3 hStep hh).mp hex
    obtain ⟨hk12, hksub⟩ := (ZF_MODEL.th15
      (ZF_LANG.reg_conjForm_zf (ZF_LANG.reg_inForm_zf hx3 hx0) (ZF_LANG.reg_negForm_zf (ZF_LANG.reg_eqForm_zf hx3 hx2))) hSub).mp hkstep
    obtain ⟨hk30, hk32⟩ := (ZF_MODEL.th15 (ZF_LANG.reg_inForm_zf hx3 hx0) (ZF_LANG.reg_negForm_zf (ZF_LANG.reg_eqForm_zf hx3 hx2))).mp hk12
    rw [ZF_MODEL.th13 hE hx3 hx0 hk] at hk30
    have hkx0 : FUNCT_1.apply k x0 = FUNCT_1.apply g x0 := by
      have : FUNCT_1.apply k x0 = FUNCT_1.apply h x0 := Classical.byContradiction fun hne => x0_ne_x3 (hkdiff x0 hx0 hne).symm
      rw [this, hhx0]
    have hkx2 : FUNCT_1.apply k x2 = v := by
      have : FUNCT_1.apply k x2 = FUNCT_1.apply h x2 := Classical.byContradiction fun hne => x2_ne_x3 (hkdiff x2 hx2 hne).symm
      rw [this, hhx2]
    have hne : v ≠ FUNCT_1.apply k x3 := fun heq =>
      ((ZF_MODEL.th14 hE (ZF_LANG.reg_eqForm_zf hx3 hx2) hk).mp ((ZF_MODEL.th12 hE hx3 hx2 hk).mpr (by rw [hkx2, heq]))) hk32
    have hsub : v ⊆ FUNCT_1.apply k x3 := by
      intro z hzv
      obtain ⟨m, hm, hmapp, hmdiff⟩ := update1 hE hk (htr v hvE z hzv) (x := x4)
      have hmimp := (ZF_MODEL.th16 hE hx4 (ZF_LANG.impForm_zf (ZF_LANG.reg_inForm_zf hx4 hx2) (ZF_LANG.reg_inForm_zf hx4 hx3)) hk).mp hksub m hm hmdiff
      have hm' := (ZF_MODEL.th18 hE (ZF_LANG.reg_inForm_zf hx4 hx2) (ZF_LANG.reg_inForm_zf hx4 hx3) hm).mp hmimp
      rw [ZF_MODEL.th13 hE hx4 hx2 hm, ZF_MODEL.th13 hE hx4 hx3 hm,
          hmapp x4 hx4, ite_eq_left rfl, hmapp x2 hx2, ite_eq_right x2_ne_x4, hmapp x3 hx3, ite_eq_right x3_ne_x4, hkx2] at hm'
      exact hm' hzv
    exact ⟨FUNCT_1.apply k x3, val_apply_mem hE hk hx3, ⟨hsub, hne⟩, hkx0 ▸ hk30⟩
  · rintro ⟨u, huE, hune, hstep⟩ f hf
    obtain ⟨a, hau⟩ := XBOOLE_0.th7 hune
    have haE : a ∈ E := htr u huE a hau
    obtain ⟨g, hg, hgx0, hgx1, hgdiff⟩ := update2 hE hf huE haE x0_ne_x1
    unfold ZF_MODEL.theAxiomOfInfinity
    refine (ZF_MODEL.th22 hE hx0 hx1 hBody hf).mpr ⟨g, hg, hgdiff, ?_⟩
    refine (ZF_MODEL.th15 (ZF_LANG.reg_inForm_zf hx1 hx0) hAll2).mpr ⟨?_, ?_⟩
    · rw [ZF_MODEL.th13 hE hx1 hx0 hg, hgx0 hx0, hgx1 hx1]; exact hau
    · refine (ZF_MODEL.th16 hE hx2 hImp hg).mpr fun h hh hhdiff => ?_
      refine (ZF_MODEL.th18 hE (ZF_LANG.reg_inForm_zf hx2 hx0) (ZF_LANG.exForm_zf hx3 hStep) hh).mpr fun h20 => ?_
      rw [ZF_MODEL.th13 hE hx2 hx0 hh] at h20
      have hhx0 : FUNCT_1.apply h x0 = u := by
        have : FUNCT_1.apply h x0 = FUNCT_1.apply g x0 := Classical.byContradiction fun hne => x0_ne_x2 (hhdiff x0 hx0 hne).symm
        rw [this, hgx0 hx0]
      obtain ⟨w, hwE, ⟨hvw, hvne⟩, hwu⟩ := hstep (FUNCT_1.apply h x2) (hhx0 ▸ h20)
      obtain ⟨k, hk, hkapp, hkdiff⟩ := update1 hE hh hwE (x := x3)
      refine (ZF_MODEL.th20 hE hx3 hStep hh).mpr ⟨k, hk, hkdiff, ?_⟩
      refine (ZF_MODEL.th15
        (ZF_LANG.reg_conjForm_zf (ZF_LANG.reg_inForm_zf hx3 hx0) (ZF_LANG.reg_negForm_zf (ZF_LANG.reg_eqForm_zf hx3 hx2))) hSub).mpr ⟨?_, ?_⟩
      · refine (ZF_MODEL.th15 (ZF_LANG.reg_inForm_zf hx3 hx0) (ZF_LANG.reg_negForm_zf (ZF_LANG.reg_eqForm_zf hx3 hx2))).mpr ⟨?_, ?_⟩
        · rw [ZF_MODEL.th13 hE hx3 hx0 hk, hkapp x3 hx3, ite_eq_left rfl, hkapp x0 hx0, ite_eq_right x0_ne_x3, hhx0]; exact hwu
        · refine Classical.byContradiction fun hnn => hvne ?_
          have heq := (ZF_MODEL.th12 hE hx3 hx2 hk).mp ((ZF_MODEL.th14 hE (ZF_LANG.reg_eqForm_zf hx3 hx2) hk).mpr hnn)
          rw [hkapp x3 hx3, ite_eq_left rfl, hkapp x2 hx2, ite_eq_right x2_ne_x3] at heq
          exact heq.symm
      · refine (ZF_MODEL.th16 hE hx4 (ZF_LANG.impForm_zf (ZF_LANG.reg_inForm_zf hx4 hx2) (ZF_LANG.reg_inForm_zf hx4 hx3)) hk).mpr fun m hm hmdiff => ?_
        refine (ZF_MODEL.th18 hE (ZF_LANG.reg_inForm_zf hx4 hx2) (ZF_LANG.reg_inForm_zf hx4 hx3) hm).mpr fun h42 => ?_
        rw [ZF_MODEL.th13 hE hx4 hx2 hm] at h42
        rw [ZF_MODEL.th13 hE hx4 hx3 hm]
        have hmx2 : FUNCT_1.apply m x2 = FUNCT_1.apply h x2 := by
          have : FUNCT_1.apply m x2 = FUNCT_1.apply k x2 := Classical.byContradiction fun hne => x2_ne_x4 (hmdiff x2 hx2 hne).symm
          rw [this, hkapp x2 hx2, ite_eq_right x2_ne_x3]
        have hmx3 : FUNCT_1.apply m x3 = w := by
          have : FUNCT_1.apply m x3 = FUNCT_1.apply k x3 := Classical.byContradiction fun hne => x3_ne_x4 (hmdiff x3 hx3 hne).symm
          rw [this, hkapp x3 hx3, ite_eq_left rfl]
        rw [hmx3]; exact hvw _ (hmx2 ▸ h42)

/-- `ZFMODEL1:7` (unlabeled): same as `th6` for arbitrary sets `X, Y, Z`. -/
theorem th7 {E : TarskiSet.{u}} (hE : E ≠ ∅) (htr : ORDINAL1.isEpsilonTransitive E) :
    ZF_MODEL.models E ZF_MODEL.theAxiomOfInfinity ↔
      ∃ X, X ∈ E ∧ X ≠ ∅ ∧ ∀ Y, Y ∈ X → ∃ Z, (Y ⊆ Z ∧ Y ≠ Z) ∧ Z ∈ X := by
  rw [th6 hE htr]
  exact ⟨fun ⟨u, hu, hne, h⟩ => ⟨u, hu, hne, fun Y hY => let ⟨w, _, h1, h2⟩ := h Y hY; ⟨w, h1, h2⟩⟩,
         fun ⟨X, hX, hne, h⟩ => ⟨X, hX, hne, fun v hv => let ⟨Z, h1, h2⟩ := h v hv; ⟨Z, htr X hX Z h2, h1, h2⟩⟩⟩

/-- `ZFMODEL1:8` (`Th8`): `E is epsilon-transitive → (E |= the_axiom_of_power_sets ↔ ∀ u ∈ E, E ∩ bool u ∈ E)`. -/
theorem th8 {E : TarskiSet.{u}} (hE : E ≠ ∅) (htr : ORDINAL1.isEpsilonTransitive E) :
    ZF_MODEL.models E ZF_MODEL.theAxiomOfPowerSets ↔ ∀ u, u ∈ E → XBOOLE_0.interSet E (ZFMISC_1.bool u) ∈ E := by
  have hSub := ZF_LANG.reg_allForm_zf hx3 (ZF_LANG.impForm_zf (ZF_LANG.reg_inForm_zf hx3 hx2) (ZF_LANG.reg_inForm_zf hx3 hx0))
  have hF3 := ZF_LANG.iffForm_zf (ZF_LANG.reg_inForm_zf hx2 hx1) hSub
  have hF2 := ZF_LANG.reg_allForm_zf hx2 hF3
  have hF1 := ZF_LANG.exForm_zf hx1 hF2
  constructor
  · intro hmod u hu
    obtain ⟨f, hf⟩ := exists_val hE
    obtain ⟨g, hg, hgapp, hgdiff⟩ := update1 hE hf hu (x := x0)
    have hsat := (ZF_MODEL.th16 hE hx0 hF1 hf).mp (hmod f hf) g hg hgdiff
    obtain ⟨h, hh, hhdiff, hall⟩ := (ZF_MODEL.th20 hE hx1 hF2 hg).mp hsat
    have hhx0 : FUNCT_1.apply h x0 = u := by
      have : FUNCT_1.apply h x0 = FUNCT_1.apply g x0 := Classical.byContradiction fun hne => x0_ne_x1 (hhdiff x0 hx0 hne).symm
      rw [this, hgapp x0 hx0, ite_eq_left rfl]
    have hhx1 : FUNCT_1.apply h x1 ∈ E := val_apply_mem hE hh hx1
    have heq : FUNCT_1.apply h x1 = XBOOLE_0.interSet E (ZFMISC_1.bool u) := by
      apply TARSKI.th1; intro z
      rw [XBOOLE_0.interSet_iff, ZFMISC_1.def1]
      constructor
      · intro hz
        have hzE : z ∈ E := htr _ hhx1 z hz
        refine ⟨hzE, fun w hwz => ?_⟩
        obtain ⟨k, hk, hkapp, hkdiff⟩ := update1 hE hh hzE (x := x2)
        have h3 := (ZF_MODEL.th16 hE hx2 hF3 hh).mp hall k hk hkdiff
        have h3' := (ZF_MODEL.th19 hE (ZF_LANG.reg_inForm_zf hx2 hx1) hSub hk).mp h3
        rw [ZF_MODEL.th13 hE hx2 hx1 hk, hkapp x2 hx2, ite_eq_left rfl, hkapp x1 hx1, ite_eq_right x1_ne_x2] at h3'
        have hsubk := h3'.mp hz
        obtain ⟨m, hm, hmapp, hmdiff⟩ := update1 hE hk (htr z hzE w hwz) (x := x3)
        have hmimp := (ZF_MODEL.th16 hE hx3 (ZF_LANG.impForm_zf (ZF_LANG.reg_inForm_zf hx3 hx2) (ZF_LANG.reg_inForm_zf hx3 hx0)) hk).mp hsubk m hm hmdiff
        have hm' := (ZF_MODEL.th18 hE (ZF_LANG.reg_inForm_zf hx3 hx2) (ZF_LANG.reg_inForm_zf hx3 hx0) hm).mp hmimp
        rw [ZF_MODEL.th13 hE hx3 hx2 hm, ZF_MODEL.th13 hE hx3 hx0 hm,
            hmapp x3 hx3, ite_eq_left rfl, hmapp x2 hx2, ite_eq_right x2_ne_x3, hkapp x2 hx2, ite_eq_left rfl,
            hmapp x0 hx0, ite_eq_right x0_ne_x3, hkapp x0 hx0, ite_eq_right x0_ne_x2, hhx0] at hm'
        exact hm' hwz
      · rintro ⟨hzE, hzu⟩
        obtain ⟨k, hk, hkapp, hkdiff⟩ := update1 hE hh hzE (x := x2)
        have h3 := (ZF_MODEL.th16 hE hx2 hF3 hh).mp hall k hk hkdiff
        have h3' := (ZF_MODEL.th19 hE (ZF_LANG.reg_inForm_zf hx2 hx1) hSub hk).mp h3
        rw [ZF_MODEL.th13 hE hx2 hx1 hk, hkapp x2 hx2, ite_eq_left rfl, hkapp x1 hx1, ite_eq_right x1_ne_x2] at h3'
        refine h3'.mpr ((ZF_MODEL.th16 hE hx3 (ZF_LANG.impForm_zf (ZF_LANG.reg_inForm_zf hx3 hx2) (ZF_LANG.reg_inForm_zf hx3 hx0)) hk).mpr ?_)
        intro m hm hmdiff
        refine (ZF_MODEL.th18 hE (ZF_LANG.reg_inForm_zf hx3 hx2) (ZF_LANG.reg_inForm_zf hx3 hx0) hm).mpr fun h32 => ?_
        rw [ZF_MODEL.th13 hE hx3 hx2 hm] at h32
        rw [ZF_MODEL.th13 hE hx3 hx0 hm]
        have hmx2 : FUNCT_1.apply m x2 = z := by
          have : FUNCT_1.apply m x2 = FUNCT_1.apply k x2 := Classical.byContradiction fun hne => x2_ne_x3 (hmdiff x2 hx2 hne).symm
          rw [this, hkapp x2 hx2, ite_eq_left rfl]
        have hmx0 : FUNCT_1.apply m x0 = u := by
          have : FUNCT_1.apply m x0 = FUNCT_1.apply k x0 := Classical.byContradiction fun hne => x0_ne_x3 (hmdiff x0 hx0 hne).symm
          rw [this, hkapp x0 hx0, ite_eq_right x0_ne_x2, hhx0]
        rw [hmx0]; exact hzu _ (hmx2 ▸ h32)
    exact heq ▸ hhx1
  · intro hpow f hf
    unfold ZF_MODEL.theAxiomOfPowerSets
    refine (ZF_MODEL.th16 hE hx0 hF1 hf).mpr fun g hg _ => ?_
    have hpE : XBOOLE_0.interSet E (ZFMISC_1.bool (FUNCT_1.apply g x0)) ∈ E := hpow _ (val_apply_mem hE hg hx0)
    obtain ⟨h, hh, hhapp, hhdiff⟩ := update1 hE hg hpE (x := x1)
    refine (ZF_MODEL.th20 hE hx1 hF2 hg).mpr ⟨h, hh, hhdiff, ?_⟩
    refine (ZF_MODEL.th16 hE hx2 hF3 hh).mpr fun k hk hkdiff => ?_
    refine (ZF_MODEL.th19 hE (ZF_LANG.reg_inForm_zf hx2 hx1) hSub hk).mpr ?_
    rw [ZF_MODEL.th13 hE hx2 hx1 hk, ZF_MODEL.th16 hE hx3 (ZF_LANG.impForm_zf (ZF_LANG.reg_inForm_zf hx3 hx2) (ZF_LANG.reg_inForm_zf hx3 hx0)) hk]
    have hkx1 : FUNCT_1.apply k x1 = XBOOLE_0.interSet E (ZFMISC_1.bool (FUNCT_1.apply g x0)) := by
      have : FUNCT_1.apply k x1 = FUNCT_1.apply h x1 := Classical.byContradiction fun hne => x1_ne_x2 (hkdiff x1 hx1 hne).symm
      rw [this, hhapp x1 hx1, ite_eq_left rfl]
    have hkx0 : FUNCT_1.apply k x0 = FUNCT_1.apply g x0 := by
      have : FUNCT_1.apply k x0 = FUNCT_1.apply h x0 := Classical.byContradiction fun hne => x0_ne_x2 (hkdiff x0 hx0 hne).symm
      rw [this, hhapp x0 hx0, ite_eq_right x0_ne_x1]
    rw [hkx1, XBOOLE_0.interSet_iff, ZFMISC_1.def1]
    constructor
    · rintro ⟨_, hsub⟩ m hm hmdiff
      refine (ZF_MODEL.th18 hE (ZF_LANG.reg_inForm_zf hx3 hx2) (ZF_LANG.reg_inForm_zf hx3 hx0) hm).mpr fun h32 => ?_
      rw [ZF_MODEL.th13 hE hx3 hx2 hm] at h32
      rw [ZF_MODEL.th13 hE hx3 hx0 hm]
      have hmx2 : FUNCT_1.apply m x2 = FUNCT_1.apply k x2 := Classical.byContradiction fun hne => x2_ne_x3 (hmdiff x2 hx2 hne).symm
      have hmx0 : FUNCT_1.apply m x0 = FUNCT_1.apply g x0 := by
        have : FUNCT_1.apply m x0 = FUNCT_1.apply k x0 := Classical.byContradiction fun hne => x0_ne_x3 (hmdiff x0 hx0 hne).symm
        rw [this, hkx0]
      rw [hmx0]; exact hsub _ (hmx2 ▸ h32)
    · intro hall
      refine ⟨val_apply_mem hE hk hx2, fun w hw => ?_⟩
      obtain ⟨m, hm, hmapp, hmdiff⟩ := update1 hE hk (htr _ (val_apply_mem hE hk hx2) w hw) (x := x3)
      have hm' := (ZF_MODEL.th18 hE (ZF_LANG.reg_inForm_zf hx3 hx2) (ZF_LANG.reg_inForm_zf hx3 hx0) hm).mp (hall m hm hmdiff)
      rw [ZF_MODEL.th13 hE hx3 hx2 hm, ZF_MODEL.th13 hE hx3 hx0 hm,
          hmapp x3 hx3, ite_eq_left rfl, hmapp x2 hx2, ite_eq_right x2_ne_x3, hmapp x0 hx0, ite_eq_right x0_ne_x3, hkx0] at hm'
      exact hm' hw

/-- `ZFMODEL1:9` (unlabeled): same as `th8` for arbitrary set `X ∈ E`. -/
theorem th9 {E : TarskiSet.{u}} (hE : E ≠ ∅) (htr : ORDINAL1.isEpsilonTransitive E) :
    ZF_MODEL.models E ZF_MODEL.theAxiomOfPowerSets ↔ ∀ X, X ∈ E → XBOOLE_0.interSet E (ZFMISC_1.bool X) ∈ E :=
  th8 hE htr

-- ============================================================================
-- Definable Functions: def_func' (Def1), def_func (Def2), Def3, Def4, Th14
-- ============================================================================

/-- Functional formula premise `All(x.3, Ex(x.0, All(x.4, H <=> x.4 '=' x.0)))`. -/
noncomputable def funcPremise (H : TarskiSet.{u}) : TarskiSet.{u} :=
  ZF_LANG.allForm x3 (ZF_LANG.exForm x0 (ZF_LANG.allForm x4 (ZF_LANG.iffForm H (ZF_LANG.eqForm x4 x0))))

private theorem funcPremise_zf {H : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H) :
    ZF_LANG.isZFFormula (funcPremise H) :=
  ZF_LANG.reg_allForm_zf hx3 (ZF_LANG.exForm_zf hx0 (ZF_LANG.reg_allForm_zf hx4 (ZF_LANG.iffForm_zf hH (ZF_LANG.reg_eqForm_zf hx4 hx0))))

theorem defFunc'_exists {E H val : TarskiSet.{u}} (hE : E ≠ ∅)
    (hH : ZF_LANG.isZFFormula H) (hval : FUNCT_2.isFunctionOf val ZF_LANG.VAR E)
    (hx0nf : x0 ∉ ZF_MODEL.Free H) (hprem : ZF_MODEL.satisfies E val (funcPremise H)) :
    ∃ F : TarskiSet.{u}, FUNCT_2.isFunctionOf F E E ∧
      ∀ g, FUNCT_2.isFunctionOf g ZF_LANG.VAR E →
        (∀ y, ZF_LANG.isVariable y → FUNCT_1.apply g y ≠ FUNCT_1.apply val y → x0 = y ∨ x3 = y ∨ x4 = y) →
        (ZF_MODEL.satisfies E g H ↔ FUNCT_1.apply F (FUNCT_1.apply g x3) = FUNCT_1.apply g x4) := by
  have hF4 := ZF_LANG.iffForm_zf hH (ZF_LANG.reg_eqForm_zf hx4 hx0)
  have hF0 := ZF_LANG.reg_allForm_zf hx4 hF4
  have hF3 := ZF_LANG.exForm_zf hx0 hF0
  -- For each a ∈ E, there is a unique b ∈ E matching the witness for x3 ↦ a
  have huniq : ∀ a, a ∈ E → ∃ b, b ∈ E ∧
      ∀ g, FUNCT_2.isFunctionOf g ZF_LANG.VAR E →
        (∀ y, ZF_LANG.isVariable y → FUNCT_1.apply g y ≠ FUNCT_1.apply val y → x0 = y ∨ x3 = y ∨ x4 = y) →
        FUNCT_1.apply g x3 = a →
        (ZF_MODEL.satisfies E g H ↔ FUNCT_1.apply g x4 = b) := by
    intro a ha
    obtain ⟨g1, hg1, hg1app, hg1diff⟩ := update1 hE hval ha (x := x3)
    have hex := (ZF_MODEL.th16 hE hx3 hF3 hval).mp hprem g1 hg1 hg1diff
    obtain ⟨g2, hg2, hg2diff, hall4⟩ := (ZF_MODEL.th20 hE hx0 hF0 hg1).mp hex
    refine ⟨FUNCT_1.apply g2 x0, val_apply_mem hE hg2 hx0, fun g hg hgdiff hgx3 => ?_⟩
    obtain ⟨g3, hg3, hg3app, hg3diff⟩ := update1 hE hg2 (val_apply_mem hE hg hx4) (x := x4)
    have h4 := (ZF_MODEL.th16 hE hx4 hF4 hg2).mp hall4 g3 hg3 hg3diff
    have h4' := (ZF_MODEL.th19 hE hH (ZF_LANG.reg_eqForm_zf hx4 hx0) hg3).mp h4
    rw [ZF_MODEL.th12 hE hx4 hx0 hg3, hg3app x4 hx4, ite_eq_left rfl, hg3app x0 hx0, ite_eq_right x0_ne_x4] at h4'
    -- Show g and g3 agree on all variables in Free H
    have hgg3 : ∀ y, ZF_LANG.isVariable y → FUNCT_1.apply g y ≠ FUNCT_1.apply g3 y → y ∉ ZF_MODEL.Free H := by
      intro y hy hne
      by_cases hy0 : y = x0
      · exact hy0 ▸ hx0nf
      · by_cases hy4 : y = x4
        · subst hy4; rw [hg3app x4 hx4, ite_eq_left rfl] at hne; exact False.elim (hne rfl)
        · rw [hg3app y hy, ite_eq_right hy4] at hne
          have hg21 : FUNCT_1.apply g2 y = FUNCT_1.apply g1 y := Classical.byContradiction fun h => hy0 (hg2diff y hy h).symm
          rw [hg21, hg1app y hy] at hne
          by_cases hy3 : y = x3
          · subst hy3; rw [ite_eq_left rfl] at hne; exact False.elim (hne hgx3)
          · rw [ite_eq_right hy3] at hne
            rcases hgdiff y hy hne with h | h | h
            · exact False.elim (hy0 h.symm)
            · exact False.elim (hy3 h.symm)
            · exact False.elim (hy4 h.symm)
    have hcoinc : ZF_MODEL.satisfies E g H ↔ ZF_MODEL.satisfies E g3 H :=
      ⟨th13 hE hH hg hg3 hgg3, th13 hE hH hg3 hg (fun y hy hne => hgg3 y hy (fun h => hne h.symm))⟩
    exact hcoinc.trans h4'
  let fn : TarskiSet.{u} → TarskiSet.{u} := fun a =>
    if h : a ∈ E then Classical.choose (huniq a h) else ∅
  obtain ⟨F, hFfun, hFdom, hFapp⟩ := FUNCT_1.sch_Lambda E fn
  have hFrng : RELAT_1.rng F ⊆ E := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := (FUNCT_1.def3 hFfun.2).mp hy
    have haE : a ∈ E := hFdom ▸ ha
    rw [hFapp a haE]; simp only [fn, haE, ↓reduceDIte]
    exact (Classical.choose_spec (huniq a haE)).1
  have hFof : FUNCT_2.isFunctionOf F E E :=
    FUNCT_2.th66 ((FUNCT_2.def2 E E F).mpr ⟨F, hFfun, rfl, hFdom, hFrng⟩)
  refine ⟨F, hFof, fun g hg hgdiff => ?_⟩
  have haE : FUNCT_1.apply g x3 ∈ E := val_apply_mem hE hg hx3
  rw [hFapp _ haE]; simp only [fn, haE, ↓reduceDIte]
  have hspec := (Classical.choose_spec (huniq (FUNCT_1.apply g x3) haE)).2 g hg hgdiff rfl
  exact hspec.trans ⟨fun h => h.symm, fun h => h.symm⟩

/-- `ZFMODEL1:def 1` (`Def1`): parametrically defined function `def_func'(H, val) : E → E`. -/
noncomputable def defFunc' (E H val : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : E ≠ ∅ ∧ ZF_LANG.isZFFormula H ∧ FUNCT_2.isFunctionOf val ZF_LANG.VAR E ∧
         x0 ∉ ZF_MODEL.Free H ∧ ZF_MODEL.satisfies E val (funcPremise H) then
    Classical.choose (defFunc'_exists h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  else ∅

theorem def1 {E H val : TarskiSet.{u}} (hE : E ≠ ∅)
    (hH : ZF_LANG.isZFFormula H) (hval : FUNCT_2.isFunctionOf val ZF_LANG.VAR E)
    (hx0nf : x0 ∉ ZF_MODEL.Free H) (hprem : ZF_MODEL.satisfies E val (funcPremise H)) :
    FUNCT_2.isFunctionOf (defFunc' E H val) E E ∧
    ∀ g, FUNCT_2.isFunctionOf g ZF_LANG.VAR E →
      (∀ y, ZF_LANG.isVariable y → FUNCT_1.apply g y ≠ FUNCT_1.apply val y → x0 = y ∨ x3 = y ∨ x4 = y) →
      (ZF_MODEL.satisfies E g H ↔ FUNCT_1.apply (defFunc' E H val) (FUNCT_1.apply g x3) = FUNCT_1.apply g x4) := by
  have hall : E ≠ ∅ ∧ ZF_LANG.isZFFormula H ∧ FUNCT_2.isFunctionOf val ZF_LANG.VAR E ∧
      x0 ∉ ZF_MODEL.Free H ∧ ZF_MODEL.satisfies E val (funcPremise H) :=
    ⟨hE, hH, hval, hx0nf, hprem⟩
  have hdef : defFunc' E H val = Classical.choose (defFunc'_exists hE hH hval hx0nf hprem) := by
    unfold defFunc'; exact dite_eq_left hall
  rw [hdef]
  exact Classical.choose_spec (defFunc'_exists hE hH hval hx0nf hprem)

theorem def1_uniq {E H val F : TarskiSet.{u}} (hE : E ≠ ∅)
    (hH : ZF_LANG.isZFFormula H) (hval : FUNCT_2.isFunctionOf val ZF_LANG.VAR E)
    (hx0nf : x0 ∉ ZF_MODEL.Free H) (hprem : ZF_MODEL.satisfies E val (funcPremise H))
    (hFof : FUNCT_2.isFunctionOf F E E)
    (hFspec : ∀ g, FUNCT_2.isFunctionOf g ZF_LANG.VAR E →
      (∀ y, ZF_LANG.isVariable y → FUNCT_1.apply g y ≠ FUNCT_1.apply val y → x0 = y ∨ x3 = y ∨ x4 = y) →
      (ZF_MODEL.satisfies E g H ↔ FUNCT_1.apply F (FUNCT_1.apply g x3) = FUNCT_1.apply g x4)) :
    F = defFunc' E H val := by
  have ⟨hDof, hDspec⟩ := def1 hE hH hval hx0nf hprem
  have hFmem := FUNCT_2.th8 hFof (fun h0 => False.elim (hE h0))
  have hDmem := FUNCT_2.th8 hDof (fun h0 => False.elim (hE h0))
  obtain ⟨_, hFfun, rfl, hFdom, hFrng⟩ := (FUNCT_2.def2 E E F).mp hFmem
  obtain ⟨_, hDfun, hDeq, hDdom, _⟩ := (FUNCT_2.def2 E E (defFunc' E H val)).mp hDmem
  rw [← hDeq] at hDfun hDdom
  refine FUNCT_1.th2 hFfun hDfun (hFdom.trans hDdom.symm) fun a ha => ?_
  have haE : a ∈ E := hFdom ▸ ha
  have hFaE : FUNCT_1.apply F a ∈ E := hFrng _ ((FUNCT_1.def3 hFfun.2).mpr ⟨a, ha, rfl⟩)
  obtain ⟨g, hg, hgx3, hgx4, hgdiff⟩ := update2 hE hval haE hFaE x3_ne_x4
  have hgdiff' : ∀ y, ZF_LANG.isVariable y → FUNCT_1.apply g y ≠ FUNCT_1.apply val y → x0 = y ∨ x3 = y ∨ x4 = y :=
    fun y hy hne => Or.inr (hgdiff y hy hne)
  have hsat : ZF_MODEL.satisfies E g H := (hFspec g hg hgdiff').mpr (by rw [hgx3 hx3, hgx4 hx4])
  have hdeq := (hDspec g hg hgdiff').mp hsat
  rw [hgx3 hx3, hgx4 hx4] at hdeq
  exact hdeq.symm

/-- `ZFMODEL1:def 2` (`Def2`): parameter-free definable function `def_func(H, E) : E → E`. -/
noncomputable def defFunc (H E : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : E ≠ ∅ then
    defFunc' E H (Classical.choose (exists_val h))
  else ∅

theorem def2 {E H : TarskiSet.{u}} (hE : E ≠ ∅) (hH : ZF_LANG.isZFFormula H)
    (hfree : ZF_MODEL.Free H ⊆ TARSKI.upair x3 x4)
    (hmod : ZF_MODEL.models E (funcPremise H)) :
    FUNCT_2.isFunctionOf (defFunc H E) E E ∧
    ∀ g, FUNCT_2.isFunctionOf g ZF_LANG.VAR E →
      (ZF_MODEL.satisfies E g H ↔ FUNCT_1.apply (defFunc H E) (FUNCT_1.apply g x3) = FUNCT_1.apply g x4) := by
  have hx0nf : x0 ∉ ZF_MODEL.Free H := fun hm => by
    rcases (TARSKI.def2 _ _ _).mp (hfree x0 hm) with h | h
    · exact x0_ne_x3 h
    · exact x0_ne_x4 h
  let val := Classical.choose (exists_val hE)
  have hval : FUNCT_2.isFunctionOf val ZF_LANG.VAR E := Classical.choose_spec (exists_val hE)
  have hdef : defFunc H E = defFunc' E H val := by unfold defFunc; exact dite_eq_left hE
  rw [hdef]
  have ⟨hFof, hFspec⟩ := def1 hE hH hval hx0nf (hmod val hval)
  refine ⟨hFof, fun g hg => ?_⟩
  obtain ⟨g', hg', hg'x3, hg'x4, hg'diff⟩ :=
    update2 hE hval (val_apply_mem hE hg hx3) (val_apply_mem hE hg hx4) x3_ne_x4
  have hg'diff' : ∀ y, ZF_LANG.isVariable y → FUNCT_1.apply g' y ≠ FUNCT_1.apply val y → x0 = y ∨ x3 = y ∨ x4 = y :=
    fun y hy hne => Or.inr (hg'diff y hy hne)
  have hagree : ∀ y, ZF_LANG.isVariable y → FUNCT_1.apply g y ≠ FUNCT_1.apply g' y → y ∉ ZF_MODEL.Free H := by
    intro y hy hne hm
    rcases (TARSKI.def2 _ _ _).mp (hfree y hm) with rfl | rfl
    · exact hne (hg'x3 hx3).symm
    · exact hne (hg'x4 hx4).symm
  have hcoinc : ZF_MODEL.satisfies E g H ↔ ZF_MODEL.satisfies E g' H :=
    ⟨th13 hE hH hg hg' hagree, th13 hE hH hg' hg (fun y hy hne => hagree y hy (fun h => hne h.symm))⟩
  rw [hcoinc, hFspec g' hg' hg'diff', hg'x3 hx3, hg'x4 hx4]

/-- `ZFMODEL1:def 3` (`Def3`): `F is_definable_in E`. -/
def isDefinableIn (F E : TarskiSet.{u}) : Prop :=
  ∃ H, ZF_LANG.isZFFormula H ∧
    ZF_MODEL.Free H ⊆ TARSKI.upair x3 x4 ∧
    ZF_MODEL.models E (funcPremise H) ∧
    F = defFunc H E

/-- `ZFMODEL1:def 4` (`Def4`): `F is_parametrically_definable_in E`. -/
def isParametricallyDefinableIn (F E : TarskiSet.{u}) : Prop :=
  ∃ H f, ZF_LANG.isZFFormula H ∧ FUNCT_2.isFunctionOf f ZF_LANG.VAR E ∧
    XBOOLE_0.misses (ENUMSET1.enumset3 x0 x1 x2) (ZF_MODEL.Free H) ∧
    ZF_MODEL.satisfies E f (funcPremise H) ∧
    F = defFunc' E H f

/-- `ZFMODEL1:14` (unlabeled): every definable function is parametrically definable. -/
theorem th14 {F E : TarskiSet.{u}} (hE : E ≠ ∅) (hdef : isDefinableIn F E) :
    isParametricallyDefinableIn F E := by
  obtain ⟨H, hH, hfree, hmod, rfl⟩ := hdef
  let val := Classical.choose (exists_val hE)
  have hval : FUNCT_2.isFunctionOf val ZF_LANG.VAR E := Classical.choose_spec (exists_val hE)
  have hmiss : XBOOLE_0.misses (ENUMSET1.enumset3 x0 x1 x2) (ZF_MODEL.Free H) := by
    refine (misses_iff _ _).mpr fun ⟨w, hw1, hw2⟩ => ?_
    rcases (TARSKI.def2 _ _ _).mp (hfree w hw2) with rfl | rfl
    · rcases (ENUMSET1.def1 _ _ _ _).mp hw1 with h | h | h
      · exact x0_ne_x3 h.symm
      · exact x1_ne_x3 h.symm
      · exact x2_ne_x3 h.symm
    · rcases (ENUMSET1.def1 _ _ _ _).mp hw1 with h | h | h
      · exact x0_ne_x4 h.symm
      · exact x1_ne_x4 h.symm
      · exact x2_ne_x4 h.symm
  refine ⟨H, val, hH, hval, hmiss, hmod val hval, ?_⟩
  unfold defFunc; exact dite_eq_left hE

-- ============================================================================
-- Replacement/Substitution Characterization (Th15-Th16) and Model of ZF (Th17-Th18)
-- ============================================================================

/-- `ZFMODEL1:15` (`Th15`): characterization of the Replacement axiom schema in epsilon-transitive `E`. -/
theorem th15 {E : TarskiSet.{u}} (hE : E ≠ ∅) (htr : ORDINAL1.isEpsilonTransitive E) :
    (∀ H, ZF_LANG.isZFFormula H →
      XBOOLE_0.misses (ENUMSET1.enumset3 x0 x1 x2) (ZF_MODEL.Free H) →
      ZF_MODEL.models E (ZF_MODEL.theAxiomOfSubstitutionFor H)) ↔
    (∀ H f, ZF_LANG.isZFFormula H → FUNCT_2.isFunctionOf f ZF_LANG.VAR E →
      XBOOLE_0.misses (ENUMSET1.enumset3 x0 x1 x2) (ZF_MODEL.Free H) →
      ZF_MODEL.satisfies E f (funcPremise H) →
      ∀ u, u ∈ E → RELAT_1.image (defFunc' E H f) u ∈ E) := by
  constructor
  · intro hsub H f hH hf hmiss hprem u hu
    have hdisj := (misses_iff _ _).mp hmiss
    have hx0nf : x0 ∉ ZF_MODEL.Free H := fun hm => hdisj ⟨x0, (ENUMSET1.def1 _ _ _ _).mpr (Or.inl rfl), hm⟩
    have hx1nf : x1 ∉ ZF_MODEL.Free H := fun hm => hdisj ⟨x1, (ENUMSET1.def1 _ _ _ _).mpr (Or.inr (Or.inl rfl)), hm⟩
    have hx2nf : x2 ∉ ZF_MODEL.Free H := fun hm => hdisj ⟨x2, (ENUMSET1.def1 _ _ _ _).mpr (Or.inr (Or.inr rfl)), hm⟩
    have hEx3 := ZF_LANG.exForm_zf hx3 (ZF_LANG.reg_conjForm_zf (ZF_LANG.reg_inForm_zf hx3 hx1) hH)
    have hF4 := ZF_LANG.iffForm_zf (ZF_LANG.reg_inForm_zf hx4 hx2) hEx3
    have hF2 := ZF_LANG.reg_allForm_zf hx4 hF4
    have hF1 := ZF_LANG.exForm_zf hx2 hF2
    have hConcl := ZF_LANG.reg_allForm_zf hx1 hF1
    have hmod := hsub H hH hmiss f hf
    unfold ZF_MODEL.theAxiomOfSubstitutionFor at hmod
    have hall1 := (ZF_MODEL.th18 hE (funcPremise_zf hH) hConcl hf).mp hmod hprem
    obtain ⟨g, hg, hgapp, hgdiff⟩ := update1 hE hf hu (x := x1)
    have hex2 := (ZF_MODEL.th16 hE hx1 hF1 hf).mp hall1 g hg hgdiff
    obtain ⟨h, hh, hhdiff, hall4⟩ := (ZF_MODEL.th20 hE hx2 hF2 hg).mp hex2
    have hhx1 : FUNCT_1.apply h x1 = u := by
      have : FUNCT_1.apply h x1 = FUNCT_1.apply g x1 := Classical.byContradiction fun hne => x1_ne_x2 (hhdiff x1 hx1 hne).symm
      rw [this, hgapp x1 hx1, ite_eq_left rfl]
    have hhx2 : FUNCT_1.apply h x2 ∈ E := val_apply_mem hE hh hx2
    have ⟨hDof, hDspec⟩ := def1 hE hH hf hx0nf hprem
    have hDmem := FUNCT_2.th8 hDof (fun h0 => False.elim (hE h0))
    obtain ⟨_, hDfun, hDeq, hDdom, _⟩ := (FUNCT_2.def2 E E (defFunc' E H f)).mp hDmem
    rw [← hDeq] at hDfun hDdom
    have heq : FUNCT_1.apply h x2 = RELAT_1.image (defFunc' E H f) u := by
      apply TARSKI.th1; intro z
      rw [FUNCT_1.def6 hDfun.2]
      constructor
      · intro hz
        obtain ⟨k, hk, hkapp, hkdiff⟩ := update1 hE hh (htr _ hhx2 z hz) (x := x4)
        have h4 := (ZF_MODEL.th16 hE hx4 hF4 hh).mp hall4 k hk hkdiff
        have h4' := (ZF_MODEL.th19 hE (ZF_LANG.reg_inForm_zf hx4 hx2) hEx3 hk).mp h4
        rw [ZF_MODEL.th13 hE hx4 hx2 hk, hkapp x4 hx4, ite_eq_left rfl, hkapp x2 hx2, ite_eq_right x2_ne_x4] at h4'
        obtain ⟨m, hm, hmdiff, hmconj⟩ := (ZF_MODEL.th20 hE hx3 (ZF_LANG.reg_conjForm_zf (ZF_LANG.reg_inForm_zf hx3 hx1) hH) hk).mp (h4'.mp hz)
        obtain ⟨hm31, hmH⟩ := (ZF_MODEL.th15 (ZF_LANG.reg_inForm_zf hx3 hx1) hH).mp hmconj
        rw [ZF_MODEL.th13 hE hx3 hx1 hm] at hm31
        have hmx1 : FUNCT_1.apply m x1 = u := by
          have : FUNCT_1.apply m x1 = FUNCT_1.apply k x1 := Classical.byContradiction fun hne => x1_ne_x3 (hmdiff x1 hx1 hne).symm
          rw [this, hkapp x1 hx1, ite_eq_right x1_ne_x4, hhx1]
        have hmx4 : FUNCT_1.apply m x4 = z := by
          have : FUNCT_1.apply m x4 = FUNCT_1.apply k x4 := Classical.byContradiction fun hne => x3_ne_x4 (hmdiff x4 hx4 hne)
          rw [this, hkapp x4 hx4, ite_eq_left rfl]
        -- Build m' from f updating x3 ↦ m.x3, x4 ↦ z
        have hmx3E : FUNCT_1.apply m x3 ∈ E := val_apply_mem hE hm hx3
        have hzE : z ∈ E := htr _ hhx2 z hz
        obtain ⟨m', hm', hm'x3, hm'x4, hm'diff⟩ := update2 hE hf hmx3E hzE x3_ne_x4
        have hm_m' : ∀ y, ZF_LANG.isVariable y → FUNCT_1.apply m y ≠ FUNCT_1.apply m' y → y ∉ ZF_MODEL.Free H := by
          intro y hy hne
          by_cases hy3 : y = x3
          · subst hy3; exact False.elim (hne (hm'x3 hx3).symm)
          · by_cases hy4 : y = x4
            · subst hy4; rw [hm'x4 hx4, hmx4] at hne; exact False.elim (hne rfl)
            · have hm'y : FUNCT_1.apply m' y = FUNCT_1.apply f y := Classical.byContradiction fun h => by
                rcases hm'diff y hy h with h1 | h2
                · exact hy3 h1.symm
                · exact hy4 h2.symm
              have hmyk : FUNCT_1.apply m y = FUNCT_1.apply k y := Classical.byContradiction fun h => hy3 (hmdiff y hy h).symm
              have hkyh : FUNCT_1.apply k y = FUNCT_1.apply h y := by rw [hkapp y hy, ite_eq_right hy4]
              rw [hmyk, hkyh, hm'y] at hne
              by_cases hy2 : y = x2
              · exact hy2 ▸ hx2nf
              · have hhyg : FUNCT_1.apply h y = FUNCT_1.apply g y := Classical.byContradiction fun h => hy2 (hhdiff y hy h).symm
                rw [hhyg, hgapp y hy] at hne
                by_cases hy1 : y = x1
                · exact hy1 ▸ hx1nf
                · rw [ite_eq_right hy1] at hne; exact False.elim (hne rfl)
        have hm'H := th13 hE hH hm hm' hm_m' hmH
        have hfeq := (hDspec m' hm' (fun y hy hne => Or.inr (hm'diff y hy hne))).mp hm'H
        rw [hm'x3 hx3, hm'x4 hx4] at hfeq
        exact ⟨FUNCT_1.apply m x3, hDdom.symm ▸ hmx3E, hmx1 ▸ hm31, hfeq.symm⟩
      · rintro ⟨a, _, hau, rfl⟩
        have haE : a ∈ E := htr u hu a hau
        have hDaE : FUNCT_1.apply (defFunc' E H f) a ∈ E := val_apply_mem_E hE hDof haE
        obtain ⟨k, hk, hkapp, hkdiff⟩ := update1 hE hh hDaE (x := x4)
        have h4 := (ZF_MODEL.th16 hE hx4 hF4 hh).mp hall4 k hk hkdiff
        have h4' := (ZF_MODEL.th19 hE (ZF_LANG.reg_inForm_zf hx4 hx2) hEx3 hk).mp h4
        rw [ZF_MODEL.th13 hE hx4 hx2 hk, hkapp x4 hx4, ite_eq_left rfl, hkapp x2 hx2, ite_eq_right x2_ne_x4] at h4'
        refine h4'.mpr ((ZF_MODEL.th20 hE hx3 (ZF_LANG.reg_conjForm_zf (ZF_LANG.reg_inForm_zf hx3 hx1) hH) hk).mpr ?_)
        obtain ⟨m, hm, hmapp, hmdiff⟩ := update1 hE hk haE (x := x3)
        refine ⟨m, hm, hmdiff, (ZF_MODEL.th15 (ZF_LANG.reg_inForm_zf hx3 hx1) hH).mpr ⟨?_, ?_⟩⟩
        · rw [ZF_MODEL.th13 hE hx3 hx1 hm, hmapp x3 hx3, ite_eq_left rfl, hmapp x1 hx1, ite_eq_right x1_ne_x3,
              hkapp x1 hx1, ite_eq_right x1_ne_x4, hhx1]; exact hau
        · obtain ⟨m', hm', hm'x3, hm'x4, hm'diff⟩ := update2 hE hf haE hDaE x3_ne_x4
          have hm'H : ZF_MODEL.satisfies E m' H :=
            (hDspec m' hm' (fun y hy hne => Or.inr (hm'diff y hy hne))).mpr (by rw [hm'x3 hx3, hm'x4 hx4])
          refine th13 hE hH hm' hm (fun y hy hne => ?_) hm'H
          by_cases hy3 : y = x3
          · subst hy3; rw [hm'x3 hx3, hmapp x3 hx3, ite_eq_left rfl] at hne; exact False.elim (hne rfl)
          · by_cases hy4 : y = x4
            · subst hy4; rw [hm'x4 hx4, hmapp x4 hx4, ite_eq_right x3_ne_x4.symm, hkapp x4 hx4, ite_eq_left rfl] at hne; exact False.elim (hne rfl)
            · have hm'y : FUNCT_1.apply m' y = FUNCT_1.apply f y := Classical.byContradiction fun h => by
                rcases hm'diff y hy h with h1 | h2
                · exact hy3 h1.symm
                · exact hy4 h2.symm
              rw [hm'y, hmapp y hy, ite_eq_right hy3, hkapp y hy, ite_eq_right hy4] at hne
              by_cases hy2 : y = x2
              · exact hy2 ▸ hx2nf
              · have hhyg : FUNCT_1.apply h y = FUNCT_1.apply g y := Classical.byContradiction fun h => hy2 (hhdiff y hy h).symm
                rw [hhyg, hgapp y hy] at hne
                by_cases hy1 : y = x1
                · exact hy1 ▸ hx1nf
                · rw [ite_eq_right hy1] at hne; exact False.elim (hne rfl)
    exact heq ▸ hhx2
  · intro himg H hH hmiss f hf
    have hdisj := (misses_iff _ _).mp hmiss
    have hx0nf : x0 ∉ ZF_MODEL.Free H := fun hm => hdisj ⟨x0, (ENUMSET1.def1 _ _ _ _).mpr (Or.inl rfl), hm⟩
    have hx1nf : x1 ∉ ZF_MODEL.Free H := fun hm => hdisj ⟨x1, (ENUMSET1.def1 _ _ _ _).mpr (Or.inr (Or.inl rfl)), hm⟩
    have hx2nf : x2 ∉ ZF_MODEL.Free H := fun hm => hdisj ⟨x2, (ENUMSET1.def1 _ _ _ _).mpr (Or.inr (Or.inr rfl)), hm⟩
    have hEx3 := ZF_LANG.exForm_zf hx3 (ZF_LANG.reg_conjForm_zf (ZF_LANG.reg_inForm_zf hx3 hx1) hH)
    have hF4 := ZF_LANG.iffForm_zf (ZF_LANG.reg_inForm_zf hx4 hx2) hEx3
    have hF2 := ZF_LANG.reg_allForm_zf hx4 hF4
    have hF1 := ZF_LANG.exForm_zf hx2 hF2
    have hConcl := ZF_LANG.reg_allForm_zf hx1 hF1
    unfold ZF_MODEL.theAxiomOfSubstitutionFor
    refine (ZF_MODEL.th18 hE (funcPremise_zf hH) hConcl hf).mpr fun hprem => ?_
    have ⟨hDof, hDspec⟩ := def1 hE hH hf hx0nf hprem
    have hDmem := FUNCT_2.th8 hDof (fun h0 => False.elim (hE h0))
    obtain ⟨_, hDfun, hDeq, hDdom, _⟩ := (FUNCT_2.def2 E E (defFunc' E H f)).mp hDmem
    rw [← hDeq] at hDfun hDdom
    refine (ZF_MODEL.th16 hE hx1 hF1 hf).mpr fun g hg hgdiff => ?_
    have hgx1E : FUNCT_1.apply g x1 ∈ E := val_apply_mem hE hg hx1
    have himgE : RELAT_1.image (defFunc' E H f) (FUNCT_1.apply g x1) ∈ E :=
      himg H f hH hf hmiss hprem (FUNCT_1.apply g x1) hgx1E
    obtain ⟨h, hh, hhapp, hhdiff⟩ := update1 hE hg himgE (x := x2)
    refine (ZF_MODEL.th20 hE hx2 hF2 hg).mpr ⟨h, hh, hhdiff, ?_⟩
    refine (ZF_MODEL.th16 hE hx4 hF4 hh).mpr fun k hk hkdiff => ?_
    refine (ZF_MODEL.th19 hE (ZF_LANG.reg_inForm_zf hx4 hx2) hEx3 hk).mpr ?_
    rw [ZF_MODEL.th13 hE hx4 hx2 hk, ZF_MODEL.th20 hE hx3 (ZF_LANG.reg_conjForm_zf (ZF_LANG.reg_inForm_zf hx3 hx1) hH) hk]
    have hkx2 : FUNCT_1.apply k x2 = RELAT_1.image (defFunc' E H f) (FUNCT_1.apply g x1) := by
      have : FUNCT_1.apply k x2 = FUNCT_1.apply h x2 := Classical.byContradiction fun hne => x2_ne_x4 (hkdiff x2 hx2 hne).symm
      rw [this, hhapp x2 hx2, ite_eq_left rfl]
    have hkx1 : FUNCT_1.apply k x1 = FUNCT_1.apply g x1 := by
      have : FUNCT_1.apply k x1 = FUNCT_1.apply h x1 := Classical.byContradiction fun hne => x1_ne_x4 (hkdiff x1 hx1 hne).symm
      rw [this, hhapp x1 hx1, ite_eq_right x1_ne_x2]
    rw [hkx2, FUNCT_1.def6 hDfun.2]
    constructor
    · rintro ⟨a, haD, hag, hkeq⟩
      have haE : a ∈ E := hDdom ▸ haD
      obtain ⟨m, hm, hmapp, hmdiff⟩ := update1 hE hk haE (x := x3)
      refine ⟨m, hm, hmdiff, (ZF_MODEL.th15 (ZF_LANG.reg_inForm_zf hx3 hx1) hH).mpr ⟨?_, ?_⟩⟩
      · rw [ZF_MODEL.th13 hE hx3 hx1 hm, hmapp x3 hx3, ite_eq_left rfl, hmapp x1 hx1, ite_eq_right x1_ne_x3, hkx1]; exact hag
      · obtain ⟨m', hm', hm'x3, hm'x4, hm'diff⟩ := update2 hE hf haE (val_apply_mem hE hk hx4) x3_ne_x4
        have hm'H : ZF_MODEL.satisfies E m' H :=
          (hDspec m' hm' (fun y hy hne => Or.inr (hm'diff y hy hne))).mpr (by rw [hm'x3 hx3, hm'x4 hx4, hkeq])
        refine th13 hE hH hm' hm (fun y hy hne => ?_) hm'H
        by_cases hy3 : y = x3
        · subst hy3; rw [hm'x3 hx3, hmapp x3 hx3, ite_eq_left rfl] at hne; exact False.elim (hne rfl)
        · by_cases hy4 : y = x4
          · subst hy4; rw [hm'x4 hx4, hmapp x4 hx4, ite_eq_right x3_ne_x4.symm] at hne; exact False.elim (hne rfl)
          · have hm'y : FUNCT_1.apply m' y = FUNCT_1.apply f y := Classical.byContradiction fun h => by
              rcases hm'diff y hy h with h1 | h2
              · exact hy3 h1.symm
              · exact hy4 h2.symm
            rw [hm'y, hmapp y hy, ite_eq_right hy3] at hne
            have hkyh : FUNCT_1.apply k y = FUNCT_1.apply h y := Classical.byContradiction fun h => hy4 (hkdiff y hy h).symm
            rw [hkyh, hhapp y hy] at hne
            by_cases hy2 : y = x2
            · exact hy2 ▸ hx2nf
            · rw [ite_eq_right hy2] at hne
              by_cases hy1 : y = x1
              · exact hy1 ▸ hx1nf
              · have hgyf : FUNCT_1.apply g y = FUNCT_1.apply f y := Classical.byContradiction fun h => hy1 (hgdiff y hy h).symm
                rw [hgyf] at hne; exact False.elim (hne rfl)
    · rintro ⟨m, hm, hmdiff, hmconj⟩
      obtain ⟨hm31, hmH⟩ := (ZF_MODEL.th15 (ZF_LANG.reg_inForm_zf hx3 hx1) hH).mp hmconj
      rw [ZF_MODEL.th13 hE hx3 hx1 hm] at hm31
      have hmx1 : FUNCT_1.apply m x1 = FUNCT_1.apply g x1 := by
        have : FUNCT_1.apply m x1 = FUNCT_1.apply k x1 := Classical.byContradiction fun hne => x1_ne_x3 (hmdiff x1 hx1 hne).symm
        rw [this, hkx1]
      have hmx4 : FUNCT_1.apply m x4 = FUNCT_1.apply k x4 := Classical.byContradiction fun hne => x3_ne_x4 (hmdiff x4 hx4 hne)
      have hmx3E : FUNCT_1.apply m x3 ∈ E := val_apply_mem hE hm hx3
      obtain ⟨m', hm', hm'x3, hm'x4, hm'diff⟩ := update2 hE hf hmx3E (val_apply_mem hE hk hx4) x3_ne_x4
      have hm_m' : ∀ y, ZF_LANG.isVariable y → FUNCT_1.apply m y ≠ FUNCT_1.apply m' y → y ∉ ZF_MODEL.Free H := by
        intro y hy hne
        by_cases hy3 : y = x3
        · subst hy3; exact False.elim (hne (hm'x3 hx3).symm)
        · by_cases hy4 : y = x4
          · subst hy4; rw [hm'x4 hx4, hmx4] at hne; exact False.elim (hne rfl)
          · have hm'y : FUNCT_1.apply m' y = FUNCT_1.apply f y := Classical.byContradiction fun h => by
              rcases hm'diff y hy h with h1 | h2
              · exact hy3 h1.symm
              · exact hy4 h2.symm
            have hmyk : FUNCT_1.apply m y = FUNCT_1.apply k y := Classical.byContradiction fun h => hy3 (hmdiff y hy h).symm
            have hkyh : FUNCT_1.apply k y = FUNCT_1.apply h y := Classical.byContradiction fun h => hy4 (hkdiff y hy h).symm
            rw [hmyk, hkyh, hhapp y hy, hm'y] at hne
            by_cases hy2 : y = x2
            · exact hy2 ▸ hx2nf
            · rw [ite_eq_right hy2] at hne
              by_cases hy1 : y = x1
              · exact hy1 ▸ hx1nf
              · have hgyf : FUNCT_1.apply g y = FUNCT_1.apply f y := Classical.byContradiction fun h => hy1 (hgdiff y hy h).symm
                rw [hgyf] at hne; exact False.elim (hne rfl)
      have hm'H := th13 hE hH hm hm' hm_m' hmH
      have hfeq := (hDspec m' hm' (fun y hy hne => Or.inr (hm'diff y hy hne))).mp hm'H
      rw [hm'x3 hx3, hm'x4 hx4] at hfeq
      exact ⟨FUNCT_1.apply m x3, hDdom.symm ▸ hmx3E, hmx1 ▸ hm31, hfeq.symm⟩
where
  val_apply_mem_E {E F a : TarskiSet.{u}} (hE : E ≠ ∅)
      (hF : FUNCT_2.isFunctionOf F E E) (ha : a ∈ E) : FUNCT_1.apply F a ∈ E := by
    have hmem := FUNCT_2.th8 hF (fun h0 => False.elim (hE h0))
    obtain ⟨_, hffun, rfl, hfdom, hfrng⟩ := (FUNCT_2.def2 E E F).mp hmem
    exact hfrng _ ((FUNCT_1.def3 hffun.2).mpr ⟨a, hfdom.symm ▸ ha, rfl⟩)

/-- `ZFMODEL1:16` (unlabeled): Replacement schema ↔ images of parametrically definable functions stay in `E`. -/
theorem th16 {E : TarskiSet.{u}} (hE : E ≠ ∅) (htr : ORDINAL1.isEpsilonTransitive E) :
    (∀ H, ZF_LANG.isZFFormula H →
      XBOOLE_0.misses (ENUMSET1.enumset3 x0 x1 x2) (ZF_MODEL.Free H) →
      ZF_MODEL.models E (ZF_MODEL.theAxiomOfSubstitutionFor H)) ↔
    (∀ F, FUNCT_1.isFunction F → isParametricallyDefinableIn F E →
      ∀ X, X ∈ E → RELAT_1.image F X ∈ E) := by
  rw [th15 hE htr]
  constructor
  · intro h F _ hparam X hX
    obtain ⟨H, f, hH, hf, hmiss, hprem, rfl⟩ := hparam
    exact h H f hH hf hmiss hprem X hX
  · intro h H f hH hf hmiss hprem u hu
    have hx0nf : x0 ∉ ZF_MODEL.Free H := fun hm =>
      ((misses_iff _ _).mp hmiss) ⟨x0, (ENUMSET1.def1 _ _ _ _).mpr (Or.inl rfl), hm⟩
    have ⟨hDof, _⟩ := def1 hE hH hf hx0nf hprem
    exact h (defFunc' E H f) hDof.1.1 ⟨H, f, hH, hf, hmiss, hprem, rfl⟩ u hu

/-- `ZFMODEL1:17` (unlabeled): necessary conditions for `E is being_a_model_of_ZF`. -/
theorem th17 {E : TarskiSet.{u}} (hE : E ≠ ∅) (hM : ZF_MODEL.isBeingAModelOfZF E) :
    ORDINAL1.isEpsilonTransitive E ∧
    (∀ u v, u ∈ E → v ∈ E → (∀ w, w ∈ E → (w ∈ u ↔ w ∈ v)) → u = v) ∧
    (∀ u v, u ∈ E → v ∈ E → TARSKI.upair u v ∈ E) ∧
    (∀ u, u ∈ E → TARSKI.union u ∈ E) ∧
    (∃ u, u ∈ E ∧ u ≠ ∅ ∧ ∀ v, v ∈ u → ∃ w, w ∈ E ∧ (v ⊆ w ∧ v ≠ w) ∧ w ∈ u) ∧
    (∀ u, u ∈ E → XBOOLE_0.interSet E (ZFMISC_1.bool u) ∈ E) ∧
    (∀ H f, ZF_LANG.isZFFormula H → FUNCT_2.isFunctionOf f ZF_LANG.VAR E →
      XBOOLE_0.misses (ENUMSET1.enumset3 x0 x1 x2) (ZF_MODEL.Free H) →
      ZF_MODEL.satisfies E f (funcPremise H) →
      ∀ u, u ∈ E → RELAT_1.image (defFunc' E H f) u ∈ E) := by
  obtain ⟨htr, hpairs, hunions, hinf, hpow, hsub⟩ := hM
  refine ⟨htr, ?_, (th2 hE htr).mp hpairs, (th4 hE htr).mp hunions,
          (th6 hE htr).mp hinf, (th8 hE htr).mp hpow, (th15 hE htr).mp hsub⟩
  intro u v hu hv hiff
  apply TARSKI.th1; intro w
  exact ⟨fun hw => (hiff w (htr u hu w hw)).mp hw, fun hw => (hiff w (htr v hv w hw)).mpr hw⟩

/-- `ZFMODEL1:18` (unlabeled): sufficient conditions for `E is being_a_model_of_ZF`. -/
theorem th18 {E : TarskiSet.{u}} (hE : E ≠ ∅)
    (htr : ORDINAL1.isEpsilonTransitive E)
    (hpairs : ∀ u v, u ∈ E → v ∈ E → TARSKI.upair u v ∈ E)
    (hunions : ∀ u, u ∈ E → TARSKI.union u ∈ E)
    (hinf : ∃ u, u ∈ E ∧ u ≠ ∅ ∧ ∀ v, v ∈ u → ∃ w, w ∈ E ∧ (v ⊆ w ∧ v ≠ w) ∧ w ∈ u)
    (hpow : ∀ u, u ∈ E → XBOOLE_0.interSet E (ZFMISC_1.bool u) ∈ E)
    (hsub : ∀ H f, ZF_LANG.isZFFormula H → FUNCT_2.isFunctionOf f ZF_LANG.VAR E →
      XBOOLE_0.misses (ENUMSET1.enumset3 x0 x1 x2) (ZF_MODEL.Free H) →
      ZF_MODEL.satisfies E f (funcPremise H) →
      ∀ u, u ∈ E → RELAT_1.image (defFunc' E H f) u ∈ E) :
    ZF_MODEL.isBeingAModelOfZF E :=
  ⟨htr, (th2 hE htr).mpr hpairs, (th4 hE htr).mpr hunions,
   (th6 hE htr).mpr hinf, (th8 hE htr).mpr hpow, (th15 hE htr).mpr hsub⟩

end ZFMODEL1
