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
public import MizarCCL.NAT_1
public import MizarCCL.FINSET_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FUNCT_7
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.ZF_LANG
public import MizarCCL.ZF_MODEL
public import MizarCCL.ZFMODEL1

@[expose] public section

/-!
# ZF_LANG1: Replacing of Variables in Formulas of ZF Theory

Translation of Mizar MML article `ZF_LANG1` (by Grzegorz Bancerek, 1990)
(`vendor/mml/zf_lang1.miz`).

Covers:
- All 187 theorems (`th1`–`th187`).
- All 3 definitions (`castCodomain` `D2!f`, `variablesIn` `variables_in H`,
  `substVar` `H/(x, y)`), 3 redefinitions (`redef_update`,
  `redef_variablesIn`, `redef_substVar`), 1 registration (`Free_isFinite`),
  and 1 scheme (`sch_ZFInduction`).
-/

namespace ZF_LANG1

open TARSKI Classical

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " ^ᶠ " => FINSEQ_1.concat

-- ============================================================================
-- Internal helpers
-- ============================================================================

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  NUMBERS.NAT_sub_REAL n ((ORDINAL1.def12 n).mp hn)

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XCMPLX_0.isComplex n :=
  XREAL_0.real_isComplex (nat_isReal hn)

private theorem ord_lt_ne {a b : TarskiSet.{u}} (h : a ∈ b) : a ≠ b :=
  fun heq => ORDINAL1.th5 (heq ▸ h) (fun _ hx => hx)

private theorem num0_in_1 : (ZF_LANG.num0 : TarskiSet.{u}) ∈ ZF_LANG.num1 := by
  have h1 : (ZF_LANG.num1 : TarskiSet.{u}) = ORDINAL1.succ ZF_LANG.num0 := by
    apply TARSKI.th1; intro x
    simp only [ZF_LANG.num1, ZF_LANG.num0, FUNCT_3.one, ORDINAL1.th8, XBOOLE_0.empty_iff, false_or, TARSKI.def1]
  rw [h1]; exact ORDINAL1.th6 ZF_LANG.num0

private theorem ord_trans {a b c : TarskiSet.{u}} (hc : ORDINAL1.isOrdinal c)
    (hab : a ∈ b) (hbc : b ∈ c) : a ∈ c := hc.1 b hbc a hab

private theorem isFunctionOf_parts {E f : TarskiSet.{u}} (hE : E ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) :
    FUNCT_1.isFunction f ∧ RELAT_1.dom f = ZF_LANG.VAR ∧ RELAT_1.rng f ⊆ E := by
  have hm := FUNCT_2.th8 hf (fun h0 => False.elim (hE h0))
  obtain ⟨_, hfun, rfl, hdom, hrng⟩ := (FUNCT_2.def2 ZF_LANG.VAR E f).mp hm
  exact ⟨hfun, hdom, hrng⟩

private theorem val_apply_mem {E f x : TarskiSet.{u}} (hE : E ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) (hx : ZF_LANG.isVariable x) :
    FUNCT_1.apply f x ∈ E := by
  have ⟨hfun, hdom, hrng⟩ := isFunctionOf_parts hE hf
  exact hrng _ ((FUNCT_1.def3 hfun.2).mpr ⟨x, hdom.symm ▸ hx, rfl⟩)

private theorem allForm2_zf {x y H : TarskiSet.{u}}
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) (hH : ZF_LANG.isZFFormula H) :
    ZF_LANG.isZFFormula (ZF_LANG.allForm2 x y H) :=
  ZF_LANG.reg_allForm_zf hx (ZF_LANG.reg_allForm_zf hy hH)

private theorem exForm2_zf {x y H : TarskiSet.{u}}
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) (hH : ZF_LANG.isZFFormula H) :
    ZF_LANG.isZFFormula (ZF_LANG.exForm2 x y H) :=
  ZF_LANG.exForm_zf hx (ZF_LANG.exForm_zf hy hH)

private theorem allForm3_zf {x y z H : TarskiSet.{u}}
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) (hz : ZF_LANG.isVariable z)
    (hH : ZF_LANG.isZFFormula H) : ZF_LANG.isZFFormula (ZF_LANG.allForm3 x y z H) :=
  ZF_LANG.reg_allForm_zf hx (allForm2_zf hy hz hH)

private theorem exForm3_zf {x y z H : TarskiSet.{u}}
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) (hz : ZF_LANG.isVariable z)
    (hH : ZF_LANG.isZFFormula H) : ZF_LANG.isZFFormula (ZF_LANG.exForm3 x y z H) :=
  ZF_LANG.exForm_zf hx (exForm2_zf hy hz hH)

-- ============================================================================
-- Destructor Evaluation and Multi-Quantifier Uniqueness (Th1-Th38)
-- ============================================================================

/-- `ZF_LANG1:1` (`Th1`): `Var1 (x '=' y) = x ∧ Var2 (x '=' y) = y`. -/
theorem th1 {x y : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.Var1 (ZF_LANG.eqForm x y) = x ∧ ZF_LANG.Var2 (ZF_LANG.eqForm x y) = y :=
  ZF_LANG.th1 (ZF_LANG.th36 ⟨x, y, hx, hy, rfl⟩).symm

/-- `ZF_LANG1:2` (`Th2`): `Var1 (x 'in' y) = x ∧ Var2 (x 'in' y) = y`. -/
theorem th2 {x y : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.Var1 (ZF_LANG.inForm x y) = x ∧ ZF_LANG.Var2 (ZF_LANG.inForm x y) = y :=
  ZF_LANG.th2 (ZF_LANG.th37 ⟨x, y, hx, hy, rfl⟩).symm

/-- `ZF_LANG1:3` (`Th3`): `the_argument_of ('not' p) = p`. -/
theorem th3 {p : TarskiSet.{u}} (hp : ZF_LANG.isZFFormula p) :
    ZF_LANG.theArgumentOf (ZF_LANG.negForm p) = p :=
  ZF_LANG.theArgumentOf_eq hp rfl

/-- `ZF_LANG1:4` (`Th4`): `the_left_argument_of (p '&' q) = p ∧ the_right_argument_of (p '&' q) = q`. -/
theorem th4 {p q : TarskiSet.{u}} (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q) :
    ZF_LANG.theLeftArgumentOf (ZF_LANG.conjForm p q) = p ∧
    ZF_LANG.theRightArgumentOf (ZF_LANG.conjForm p q) = q := by
  have ⟨hL, hR, heq⟩ := ZF_LANG.theLeftRight_conj ⟨p, q, hp, hq, rfl⟩
  exact ZF_LANG.th30 hL hR hp hq heq

/-- `ZF_LANG1:5` (unlabeled): `the_left_argument_of (p 'or' q) = p ∧ the_right_argument_of (p 'or' q) = q`. -/
theorem th5 {p q : TarskiSet.{u}} (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q) :
    ZF_LANG.theLeftArgumentOf (ZF_LANG.orForm p q) = p ∧
    ZF_LANG.theRightArgumentOf (ZF_LANG.orForm p q) = q := by
  have ⟨hL, hR, heq⟩ := ZF_LANG.theLeftRight_disj ⟨p, q, hp, hq, rfl⟩
  exact ZF_LANG.th31 hL hR hp hq heq

/-- `ZF_LANG1:6` (`Th6`): `the_antecedent_of (p => q) = p ∧ the_consequent_of (p => q) = q`. -/
theorem th6 {p q : TarskiSet.{u}} (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q) :
    ZF_LANG.theAntecedentOf (ZF_LANG.impForm p q) = p ∧
    ZF_LANG.theConsequentOf (ZF_LANG.impForm p q) = q := by
  have hC : ZF_LANG.isConditional (ZF_LANG.impForm p q) := ⟨p, q, hp, hq, rfl⟩
  exact ⟨((ZF_LANG.th46 hC hp).1.mpr ⟨q, hq, rfl⟩).symm, ((ZF_LANG.th46 hC hq).2.mpr ⟨p, hp, rfl⟩).symm⟩

/-- `ZF_LANG1:7` (unlabeled): `the_left_side_of (p <=> q) = p ∧ the_right_side_of (p <=> q) = q`. -/
theorem th7 {p q : TarskiSet.{u}} (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q) :
    ZF_LANG.theLeftSideOf (ZF_LANG.iffForm p q) = p ∧
    ZF_LANG.theRightSideOf (ZF_LANG.iffForm p q) = q := by
  have hB : ZF_LANG.isBiconditional (ZF_LANG.iffForm p q) := ⟨p, q, hp, hq, rfl⟩
  exact ⟨((ZF_LANG.th48 hB hp).1.mpr ⟨q, hq, rfl⟩).symm, ((ZF_LANG.th48 hB hq).2.mpr ⟨p, hp, rfl⟩).symm⟩

/-- `ZF_LANG1:8` (`Th8`): `bound_in All(x, p) = x ∧ the_scope_of All(x, p) = p`. -/
theorem th8 {x p : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hp : ZF_LANG.isZFFormula p) :
    ZF_LANG.boundIn (ZF_LANG.allForm x p) = x ∧ ZF_LANG.theScopeOf (ZF_LANG.allForm x p) = p := by
  have ⟨_, hS, heq⟩ := ZF_LANG.boundScope_univ ⟨x, p, hx, hp, rfl⟩
  exact ZF_LANG.th3 hS.1.1 hp.1.1 heq

/-- `ZF_LANG1:9` (`Th9`): `bound_in Ex(x, p) = x ∧ the_scope_of Ex(x, p) = p`. -/
theorem th9 {x p : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hp : ZF_LANG.isZFFormula p) :
    ZF_LANG.boundIn (ZF_LANG.exForm x p) = x ∧ ZF_LANG.theScopeOf (ZF_LANG.exForm x p) = p := by
  have ⟨hB, hS, heq⟩ := ZF_LANG.boundScope_ex ⟨x, p, hx, hp, rfl⟩
  exact ZF_LANG.th34 hB hx hS hp heq

/-- `ZF_LANG1:10` (unlabeled): `p 'or' q = ('not' p) => q`. -/
theorem th10 (p q : TarskiSet.{u}) : ZF_LANG.orForm p q = ZF_LANG.impForm (ZF_LANG.negForm p) q := rfl

/-- `ZF_LANG1:11` (unlabeled): `All(x, y, p)` is universal with bound `x` and scope `All(y, p)`. -/
theorem th11 {x y p : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y)
    (hp : ZF_LANG.isZFFormula p) :
    ZF_LANG.isUniversal (ZF_LANG.allForm2 x y p) ∧
    ZF_LANG.boundIn (ZF_LANG.allForm2 x y p) = x ∧
    ZF_LANG.theScopeOf (ZF_LANG.allForm2 x y p) = ZF_LANG.allForm y p :=
  ⟨⟨x, ZF_LANG.allForm y p, hx, ZF_LANG.reg_allForm_zf hy hp, rfl⟩, th8 hx (ZF_LANG.reg_allForm_zf hy hp)⟩

/-- `ZF_LANG1:12` (unlabeled): `Ex(x, y, p)` is existential with bound `x` and scope `Ex(y, p)`. -/
theorem th12 {x y p : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y)
    (hp : ZF_LANG.isZFFormula p) :
    ZF_LANG.isExistential (ZF_LANG.exForm2 x y p) ∧
    ZF_LANG.boundIn (ZF_LANG.exForm2 x y p) = x ∧
    ZF_LANG.theScopeOf (ZF_LANG.exForm2 x y p) = ZF_LANG.exForm y p :=
  ⟨⟨x, ZF_LANG.exForm y p, hx, ZF_LANG.exForm_zf hy hp, rfl⟩, th9 hx (ZF_LANG.exForm_zf hy hp)⟩

/-- `ZF_LANG1:13` (unlabeled): unfolding identities for `All(x, y, z, p)`. -/
theorem th13 (x y z p : TarskiSet.{u}) :
    ZF_LANG.allForm3 x y z p = ZF_LANG.allForm x (ZF_LANG.allForm y (ZF_LANG.allForm z p)) ∧
    ZF_LANG.allForm3 x y z p = ZF_LANG.allForm2 x y (ZF_LANG.allForm z p) := ⟨rfl, rfl⟩

/-- `ZF_LANG1:14` (`Th14`): injectivity of `All(x, y, p)`. -/
theorem th14 {x1 y1 p1 x2 y2 p2 : TarskiSet.{u}}
    (hy1 : ZF_LANG.isVariable y1) (hy2 : ZF_LANG.isVariable y2)
    (hp1 : ZF_LANG.isZFFormula p1) (hp2 : ZF_LANG.isZFFormula p2)
    (heq : ZF_LANG.allForm2 x1 y1 p1 = ZF_LANG.allForm2 x2 y2 p2) :
    x1 = x2 ∧ y1 = y2 ∧ p1 = p2 := by
  obtain ⟨hx, hrest⟩ := ZF_LANG.th3 (ZF_LANG.reg_allForm_zf hy1 hp1).1.1 (ZF_LANG.reg_allForm_zf hy2 hp2).1.1 heq
  exact ⟨hx, ZF_LANG.th3 hp1.1.1 hp2.1.1 hrest⟩

/-- `ZF_LANG1:15` (unlabeled): injectivity of `All(x, y, z, p)`. -/
theorem th15 {x1 y1 z1 p1 x2 y2 z2 p2 : TarskiSet.{u}}
    (hy1 : ZF_LANG.isVariable y1) (hy2 : ZF_LANG.isVariable y2)
    (hz1 : ZF_LANG.isVariable z1) (hz2 : ZF_LANG.isVariable z2)
    (hp1 : ZF_LANG.isZFFormula p1) (hp2 : ZF_LANG.isZFFormula p2)
    (heq : ZF_LANG.allForm3 x1 y1 z1 p1 = ZF_LANG.allForm3 x2 y2 z2 p2) :
    x1 = x2 ∧ y1 = y2 ∧ z1 = z2 ∧ p1 = p2 := by
  obtain ⟨hx, hrest⟩ := ZF_LANG.th3 (allForm2_zf hy1 hz1 hp1).1.1 (allForm2_zf hy2 hz2 hp2).1.1 heq
  exact ⟨hx, th14 hz1 hz2 hp1 hp2 hrest⟩

/-- `ZF_LANG1:16` (unlabeled): `All(x, y, z, p) = All(t, s, q) → x = t ∧ y = s ∧ All(z, p) = q`. -/
theorem th16 {x y z p t s q : TarskiSet.{u}}
    (hy : ZF_LANG.isVariable y) (hs : ZF_LANG.isVariable s) (hz : ZF_LANG.isVariable z)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q)
    (heq : ZF_LANG.allForm3 x y z p = ZF_LANG.allForm2 t s q) :
    x = t ∧ y = s ∧ ZF_LANG.allForm z p = q :=
  th14 hy hs (ZF_LANG.reg_allForm_zf hz hp) hq heq

/-- `ZF_LANG1:17` (`Th17`): injectivity of `Ex(x, y, p)`. -/
theorem th17 {x1 y1 p1 x2 y2 p2 : TarskiSet.{u}}
    (hx1 : ZF_LANG.isVariable x1) (hx2 : ZF_LANG.isVariable x2)
    (hy1 : ZF_LANG.isVariable y1) (hy2 : ZF_LANG.isVariable y2)
    (hp1 : ZF_LANG.isZFFormula p1) (hp2 : ZF_LANG.isZFFormula p2)
    (heq : ZF_LANG.exForm2 x1 y1 p1 = ZF_LANG.exForm2 x2 y2 p2) :
    x1 = x2 ∧ y1 = y2 ∧ p1 = p2 := by
  obtain ⟨hx, hrest⟩ := ZF_LANG.th34 hx1 hx2 (ZF_LANG.exForm_zf hy1 hp1) (ZF_LANG.exForm_zf hy2 hp2) heq
  exact ⟨hx, ZF_LANG.th34 hy1 hy2 hp1 hp2 hrest⟩

/-- `ZF_LANG1:18` (unlabeled): unfolding identities for `Ex(x, y, z, p)`. -/
theorem th18 (x y z p : TarskiSet.{u}) :
    ZF_LANG.exForm3 x y z p = ZF_LANG.exForm x (ZF_LANG.exForm y (ZF_LANG.exForm z p)) ∧
    ZF_LANG.exForm3 x y z p = ZF_LANG.exForm2 x y (ZF_LANG.exForm z p) := ⟨rfl, rfl⟩

/-- `ZF_LANG1:19` (unlabeled): injectivity of `Ex(x, y, z, p)`. -/
theorem th19 {x1 y1 z1 p1 x2 y2 z2 p2 : TarskiSet.{u}}
    (hx1 : ZF_LANG.isVariable x1) (hx2 : ZF_LANG.isVariable x2)
    (hy1 : ZF_LANG.isVariable y1) (hy2 : ZF_LANG.isVariable y2)
    (hz1 : ZF_LANG.isVariable z1) (hz2 : ZF_LANG.isVariable z2)
    (hp1 : ZF_LANG.isZFFormula p1) (hp2 : ZF_LANG.isZFFormula p2)
    (heq : ZF_LANG.exForm3 x1 y1 z1 p1 = ZF_LANG.exForm3 x2 y2 z2 p2) :
    x1 = x2 ∧ y1 = y2 ∧ z1 = z2 ∧ p1 = p2 := by
  obtain ⟨hx, hrest⟩ := ZF_LANG.th34 hx1 hx2 (exForm2_zf hy1 hz1 hp1) (exForm2_zf hy2 hz2 hp2) heq
  exact ⟨hx, th17 hy1 hy2 hz1 hz2 hp1 hp2 hrest⟩

/-- `ZF_LANG1:20` (unlabeled): `Ex(x, y, z, p) = Ex(t, s, q) → x = t ∧ y = s ∧ Ex(z, p) = q`. -/
theorem th20 {x y z p t s q : TarskiSet.{u}}
    (hx : ZF_LANG.isVariable x) (ht : ZF_LANG.isVariable t)
    (hy : ZF_LANG.isVariable y) (hs : ZF_LANG.isVariable s) (hz : ZF_LANG.isVariable z)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q)
    (heq : ZF_LANG.exForm3 x y z p = ZF_LANG.exForm2 t s q) :
    x = t ∧ y = s ∧ ZF_LANG.exForm z p = q :=
  th17 hx ht hy hs (ZF_LANG.exForm_zf hz hp) hq heq

/-- `ZF_LANG1:21` (unlabeled): `All(x, y, z, p)` is universal with bound `x` and scope `All(y, z, p)`. -/
theorem th21 {x y z p : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y)
    (hz : ZF_LANG.isVariable z) (hp : ZF_LANG.isZFFormula p) :
    ZF_LANG.isUniversal (ZF_LANG.allForm3 x y z p) ∧
    ZF_LANG.boundIn (ZF_LANG.allForm3 x y z p) = x ∧
    ZF_LANG.theScopeOf (ZF_LANG.allForm3 x y z p) = ZF_LANG.allForm2 y z p :=
  ⟨⟨x, ZF_LANG.allForm2 y z p, hx, allForm2_zf hy hz hp, rfl⟩, th8 hx (allForm2_zf hy hz hp)⟩

/-- `ZF_LANG1:22` (unlabeled): `Ex(x, y, z, p)` is existential with bound `x` and scope `Ex(y, z, p)`. -/
theorem th22 {x y z p : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y)
    (hz : ZF_LANG.isVariable z) (hp : ZF_LANG.isZFFormula p) :
    ZF_LANG.isExistential (ZF_LANG.exForm3 x y z p) ∧
    ZF_LANG.boundIn (ZF_LANG.exForm3 x y z p) = x ∧
    ZF_LANG.theScopeOf (ZF_LANG.exForm3 x y z p) = ZF_LANG.exForm2 y z p :=
  ⟨⟨x, ZF_LANG.exForm2 y z p, hx, exForm2_zf hy hz hp, rfl⟩, th9 hx (exForm2_zf hy hz hp)⟩

/-- `ZF_LANG1:23` (unlabeled): `H is disjunctive → left(H) = arg(left(arg(H)))`. -/
theorem th23 {H : TarskiSet.{u}} (h : ZF_LANG.isDisjunctive H) :
    ZF_LANG.theLeftArgumentOf H =
    ZF_LANG.theArgumentOf (ZF_LANG.theLeftArgumentOf (ZF_LANG.theArgumentOf H)) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := h
  rw [(th5 hF hG).1, ZF_LANG.orForm, th3 (ZF_LANG.reg_conjForm_zf (ZF_LANG.reg_negForm_zf hF) (ZF_LANG.reg_negForm_zf hG)),
      (th4 (ZF_LANG.reg_negForm_zf hF) (ZF_LANG.reg_negForm_zf hG)).1, th3 hF]

/-- `ZF_LANG1:24` (unlabeled): `H is disjunctive → right(H) = arg(right(arg(H)))`. -/
theorem th24 {H : TarskiSet.{u}} (h : ZF_LANG.isDisjunctive H) :
    ZF_LANG.theRightArgumentOf H =
    ZF_LANG.theArgumentOf (ZF_LANG.theRightArgumentOf (ZF_LANG.theArgumentOf H)) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := h
  rw [(th5 hF hG).2, ZF_LANG.orForm, th3 (ZF_LANG.reg_conjForm_zf (ZF_LANG.reg_negForm_zf hF) (ZF_LANG.reg_negForm_zf hG)),
      (th4 (ZF_LANG.reg_negForm_zf hF) (ZF_LANG.reg_negForm_zf hG)).2, th3 hG]

/-- `ZF_LANG1:25` (unlabeled): `H is conditional → antecedent(H) = left(arg(H))`. -/
theorem th25 {H : TarskiSet.{u}} (h : ZF_LANG.isConditional H) :
    ZF_LANG.theAntecedentOf H = ZF_LANG.theLeftArgumentOf (ZF_LANG.theArgumentOf H) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := h
  rw [(th6 hF hG).1, ZF_LANG.impForm, th3 (ZF_LANG.reg_conjForm_zf hF (ZF_LANG.reg_negForm_zf hG)),
      (th4 hF (ZF_LANG.reg_negForm_zf hG)).1]

/-- `ZF_LANG1:26` (unlabeled): `H is conditional → consequent(H) = arg(right(arg(H)))`. -/
theorem th26 {H : TarskiSet.{u}} (h : ZF_LANG.isConditional H) :
    ZF_LANG.theConsequentOf H =
    ZF_LANG.theArgumentOf (ZF_LANG.theRightArgumentOf (ZF_LANG.theArgumentOf H)) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := h
  rw [(th6 hF hG).2, ZF_LANG.impForm, th3 (ZF_LANG.reg_conjForm_zf hF (ZF_LANG.reg_negForm_zf hG)),
      (th4 hF (ZF_LANG.reg_negForm_zf hG)).2, th3 hG]

/-- `ZF_LANG1:27` (unlabeled): `H is biconditional → left_side(H) = ant(left(H)) = cons(right(H))`. -/
theorem th27 {H : TarskiSet.{u}} (h : ZF_LANG.isBiconditional H) :
    ZF_LANG.theLeftSideOf H = ZF_LANG.theAntecedentOf (ZF_LANG.theLeftArgumentOf H) ∧
    ZF_LANG.theLeftSideOf H = ZF_LANG.theConsequentOf (ZF_LANG.theRightArgumentOf H) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := h
  rw [(th7 hF hG).1, ZF_LANG.iffForm, (th4 (ZF_LANG.impForm_zf hF hG) (ZF_LANG.impForm_zf hG hF)).1,
      (th4 (ZF_LANG.impForm_zf hF hG) (ZF_LANG.impForm_zf hG hF)).2, (th6 hF hG).1, (th6 hG hF).2]
  exact ⟨rfl, rfl⟩

/-- `ZF_LANG1:28` (unlabeled): `H is biconditional → right_side(H) = cons(left(H)) = ant(right(H))`. -/
theorem th28 {H : TarskiSet.{u}} (h : ZF_LANG.isBiconditional H) :
    ZF_LANG.theRightSideOf H = ZF_LANG.theConsequentOf (ZF_LANG.theLeftArgumentOf H) ∧
    ZF_LANG.theRightSideOf H = ZF_LANG.theAntecedentOf (ZF_LANG.theRightArgumentOf H) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := h
  rw [(th7 hF hG).2, ZF_LANG.iffForm, (th4 (ZF_LANG.impForm_zf hF hG) (ZF_LANG.impForm_zf hG hF)).1,
      (th4 (ZF_LANG.impForm_zf hF hG) (ZF_LANG.impForm_zf hG hF)).2, (th6 hF hG).2, (th6 hG hF).1]
  exact ⟨rfl, rfl⟩

/-- `ZF_LANG1:29` (unlabeled): `H is existential → bound(H) = bound(arg(H)) ∧ scope(H) = arg(scope(arg(H)))`. -/
theorem th29 {H : TarskiSet.{u}} (h : ZF_LANG.isExistential H) :
    ZF_LANG.boundIn H = ZF_LANG.boundIn (ZF_LANG.theArgumentOf H) ∧
    ZF_LANG.theScopeOf H = ZF_LANG.theArgumentOf (ZF_LANG.theScopeOf (ZF_LANG.theArgumentOf H)) := by
  obtain ⟨x, F, hx, hF, rfl⟩ := h
  rw [(th9 hx hF).1, (th9 hx hF).2, ZF_LANG.exForm,
      th3 (ZF_LANG.reg_allForm_zf hx (ZF_LANG.reg_negForm_zf hF)),
      (th8 hx (ZF_LANG.reg_negForm_zf hF)).1, (th8 hx (ZF_LANG.reg_negForm_zf hF)).2, th3 hF]
  exact ⟨rfl, rfl⟩

/-- `ZF_LANG1:30` (unlabeled): destructors of `F 'or' G`. -/
theorem th30 {F G : TarskiSet.{u}} (hF : ZF_LANG.isZFFormula F) (hG : ZF_LANG.isZFFormula G) :
    ZF_LANG.theArgumentOf (ZF_LANG.orForm F G) = ZF_LANG.conjForm (ZF_LANG.negForm F) (ZF_LANG.negForm G) ∧
    ZF_LANG.theAntecedentOf (ZF_LANG.orForm F G) = ZF_LANG.negForm F ∧
    ZF_LANG.theConsequentOf (ZF_LANG.orForm F G) = G := by
  refine ⟨th3 (ZF_LANG.reg_conjForm_zf (ZF_LANG.reg_negForm_zf hF) (ZF_LANG.reg_negForm_zf hG)),
          (th6 (ZF_LANG.reg_negForm_zf hF) hG).1, (th6 (ZF_LANG.reg_negForm_zf hF) hG).2⟩

/-- `ZF_LANG1:31` (unlabeled): `the_argument_of (F => G) = F '&' 'not' G`. -/
theorem th31 {F G : TarskiSet.{u}} (hF : ZF_LANG.isZFFormula F) (hG : ZF_LANG.isZFFormula G) :
    ZF_LANG.theArgumentOf (ZF_LANG.impForm F G) = ZF_LANG.conjForm F (ZF_LANG.negForm G) :=
  th3 (ZF_LANG.reg_conjForm_zf hF (ZF_LANG.reg_negForm_zf hG))

/-- `ZF_LANG1:32` (unlabeled): `left(F <=> G) = F => G ∧ right(F <=> G) = G => F`. -/
theorem th32 {F G : TarskiSet.{u}} (hF : ZF_LANG.isZFFormula F) (hG : ZF_LANG.isZFFormula G) :
    ZF_LANG.theLeftArgumentOf (ZF_LANG.iffForm F G) = ZF_LANG.impForm F G ∧
    ZF_LANG.theRightArgumentOf (ZF_LANG.iffForm F G) = ZF_LANG.impForm G F :=
  th4 (ZF_LANG.impForm_zf hF hG) (ZF_LANG.impForm_zf hG hF)

/-- `ZF_LANG1:33` (unlabeled): `the_argument_of Ex(x, H) = All(x, 'not' H)`. -/
theorem th33 {x H : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hH : ZF_LANG.isZFFormula H) :
    ZF_LANG.theArgumentOf (ZF_LANG.exForm x H) = ZF_LANG.allForm x (ZF_LANG.negForm H) :=
  th3 (ZF_LANG.reg_allForm_zf hx (ZF_LANG.reg_negForm_zf hH))

/-- `ZF_LANG1:34` (unlabeled): structural predicates implied by `isDisjunctive`. -/
theorem th34 {H : TarskiSet.{u}} (h : ZF_LANG.isDisjunctive H) :
    ZF_LANG.isConditional H ∧ ZF_LANG.isNegative H ∧
    ZF_LANG.isConjunctive (ZF_LANG.theArgumentOf H) ∧
    ZF_LANG.isNegative (ZF_LANG.theLeftArgumentOf (ZF_LANG.theArgumentOf H)) ∧
    ZF_LANG.isNegative (ZF_LANG.theRightArgumentOf (ZF_LANG.theArgumentOf H)) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := h
  have harg := (th30 hF hG).1
  refine ⟨⟨ZF_LANG.negForm F, G, ZF_LANG.reg_negForm_zf hF, hG, rfl⟩,
          ⟨ZF_LANG.conjForm (ZF_LANG.negForm F) (ZF_LANG.negForm G),
           ZF_LANG.reg_conjForm_zf (ZF_LANG.reg_negForm_zf hF) (ZF_LANG.reg_negForm_zf hG), rfl⟩,
          harg ▸ ⟨ZF_LANG.negForm F, ZF_LANG.negForm G, ZF_LANG.reg_negForm_zf hF, ZF_LANG.reg_negForm_zf hG, rfl⟩, ?_, ?_⟩
  · rw [harg, (th4 (ZF_LANG.reg_negForm_zf hF) (ZF_LANG.reg_negForm_zf hG)).1]; exact ⟨F, hF, rfl⟩
  · rw [harg, (th4 (ZF_LANG.reg_negForm_zf hF) (ZF_LANG.reg_negForm_zf hG)).2]; exact ⟨G, hG, rfl⟩

/-- `ZF_LANG1:35` (unlabeled): structural predicates implied by `isConditional`. -/
theorem th35 {H : TarskiSet.{u}} (h : ZF_LANG.isConditional H) :
    ZF_LANG.isNegative H ∧ ZF_LANG.isConjunctive (ZF_LANG.theArgumentOf H) ∧
    ZF_LANG.isNegative (ZF_LANG.theRightArgumentOf (ZF_LANG.theArgumentOf H)) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := h
  have harg := th31 hF hG
  refine ⟨⟨ZF_LANG.conjForm F (ZF_LANG.negForm G), ZF_LANG.reg_conjForm_zf hF (ZF_LANG.reg_negForm_zf hG), rfl⟩,
          harg ▸ ⟨F, ZF_LANG.negForm G, hF, ZF_LANG.reg_negForm_zf hG, rfl⟩, ?_⟩
  rw [harg, (th4 hF (ZF_LANG.reg_negForm_zf hG)).2]; exact ⟨G, hG, rfl⟩

/-- `ZF_LANG1:36` (unlabeled): structural predicates implied by `isBiconditional`. -/
theorem th36 {H : TarskiSet.{u}} (h : ZF_LANG.isBiconditional H) :
    ZF_LANG.isConjunctive H ∧ ZF_LANG.isConditional (ZF_LANG.theLeftArgumentOf H) ∧
    ZF_LANG.isConditional (ZF_LANG.theRightArgumentOf H) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := h
  have ⟨hL, hR⟩ := th32 hF hG
  exact ⟨⟨ZF_LANG.impForm F G, ZF_LANG.impForm G F, ZF_LANG.impForm_zf hF hG, ZF_LANG.impForm_zf hG hF, rfl⟩,
         hL ▸ ⟨F, G, hF, hG, rfl⟩, hR ▸ ⟨G, F, hG, hF, rfl⟩⟩

/-- `ZF_LANG1:37` (unlabeled): structural predicates implied by `isExistential`. -/
theorem th37 {H : TarskiSet.{u}} (h : ZF_LANG.isExistential H) :
    ZF_LANG.isNegative H ∧ ZF_LANG.isUniversal (ZF_LANG.theArgumentOf H) ∧
    ZF_LANG.isNegative (ZF_LANG.theScopeOf (ZF_LANG.theArgumentOf H)) := by
  obtain ⟨x, F, hx, hF, rfl⟩ := h
  have harg := th33 hx hF
  refine ⟨⟨ZF_LANG.allForm x (ZF_LANG.negForm F), ZF_LANG.reg_allForm_zf hx (ZF_LANG.reg_negForm_zf hF), rfl⟩,
          harg ▸ ⟨x, ZF_LANG.negForm F, hx, ZF_LANG.reg_negForm_zf hF, rfl⟩, ?_⟩
  rw [harg, (th8 hx (ZF_LANG.reg_negForm_zf hF)).2]; exact ⟨F, hF, rfl⟩

/-- `ZF_LANG1:38` (unlabeled): mutual disjointness of the five primitive formula kinds. -/
theorem th38 {H : TarskiSet.{u}} :
    ¬ (ZF_LANG.isBeingEquality H ∧ (ZF_LANG.isBeingMembership H ∨ ZF_LANG.isNegative H ∨ ZF_LANG.isConjunctive H ∨ ZF_LANG.isUniversal H)) ∧
    ¬ (ZF_LANG.isBeingMembership H ∧ (ZF_LANG.isNegative H ∨ ZF_LANG.isConjunctive H ∨ ZF_LANG.isUniversal H)) ∧
    ¬ (ZF_LANG.isNegative H ∧ (ZF_LANG.isConjunctive H ∨ ZF_LANG.isUniversal H)) ∧
    ¬ (ZF_LANG.isConjunctive H ∧ ZF_LANG.isUniversal H) := by
  have h01 : (ZF_LANG.num0 : TarskiSet.{u}) ≠ ZF_LANG.num1 := ord_lt_ne num0_in_1
  have h02 : (ZF_LANG.num0 : TarskiSet.{u}) ≠ ZF_LANG.num2 :=
    ord_lt_ne (ord_trans (ORDINAL1.natural_isOrdinal ZF_LANG.num2_isNat) num0_in_1 (ORDINAL1.th6 ZF_LANG.num1))
  have h03 : (ZF_LANG.num0 : TarskiSet.{u}) ≠ ZF_LANG.num3 :=
    ord_lt_ne (ord_trans (ORDINAL1.natural_isOrdinal ZF_LANG.num3_isNat)
      (ord_trans (ORDINAL1.natural_isOrdinal ZF_LANG.num2_isNat) num0_in_1 (ORDINAL1.th6 ZF_LANG.num1))
      (ORDINAL1.th6 ZF_LANG.num2))
  have h04 : (ZF_LANG.num0 : TarskiSet.{u}) ≠ ZF_LANG.num4 :=
    ord_lt_ne (ord_trans (ORDINAL1.natural_isOrdinal ZF_LANG.num4_isNat)
      (ord_trans (ORDINAL1.natural_isOrdinal ZF_LANG.num3_isNat)
        (ord_trans (ORDINAL1.natural_isOrdinal ZF_LANG.num2_isNat) num0_in_1 (ORDINAL1.th6 ZF_LANG.num1))
        (ORDINAL1.th6 ZF_LANG.num2))
      (ORDINAL1.th6 ZF_LANG.num3))
  have h12 : (ZF_LANG.num1 : TarskiSet.{u}) ≠ ZF_LANG.num2 := ord_lt_ne (ORDINAL1.th6 ZF_LANG.num1)
  have h13 : (ZF_LANG.num1 : TarskiSet.{u}) ≠ ZF_LANG.num3 :=
    ord_lt_ne (ord_trans (ORDINAL1.natural_isOrdinal ZF_LANG.num3_isNat) (ORDINAL1.th6 ZF_LANG.num1) (ORDINAL1.th6 ZF_LANG.num2))
  have h14 : (ZF_LANG.num1 : TarskiSet.{u}) ≠ ZF_LANG.num4 :=
    ord_lt_ne (ord_trans (ORDINAL1.natural_isOrdinal ZF_LANG.num4_isNat)
      (ord_trans (ORDINAL1.natural_isOrdinal ZF_LANG.num3_isNat) (ORDINAL1.th6 ZF_LANG.num1) (ORDINAL1.th6 ZF_LANG.num2))
      (ORDINAL1.th6 ZF_LANG.num3))
  have h23 : (ZF_LANG.num2 : TarskiSet.{u}) ≠ ZF_LANG.num3 := ord_lt_ne (ORDINAL1.th6 ZF_LANG.num2)
  have h24 : (ZF_LANG.num2 : TarskiSet.{u}) ≠ ZF_LANG.num4 :=
    ord_lt_ne (ord_trans (ORDINAL1.natural_isOrdinal ZF_LANG.num4_isNat) (ORDINAL1.th6 ZF_LANG.num2) (ORDINAL1.th6 ZF_LANG.num3))
  have h34 : (ZF_LANG.num3 : TarskiSet.{u}) ≠ ZF_LANG.num4 := ord_lt_ne (ORDINAL1.th6 ZF_LANG.num3)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hE, hM | hN | hC | hU⟩
    · exact h01 ((ZF_LANG.th18 hE).symm.trans (ZF_LANG.th19 hM))
    · exact h02 ((ZF_LANG.th18 hE).symm.trans (ZF_LANG.th20 hN))
    · exact h03 ((ZF_LANG.th18 hE).symm.trans (ZF_LANG.th21 hC))
    · exact h04 ((ZF_LANG.th18 hE).symm.trans (ZF_LANG.th22 hU))
  · rintro ⟨hM, hN | hC | hU⟩
    · exact h12 ((ZF_LANG.th19 hM).symm.trans (ZF_LANG.th20 hN))
    · exact h13 ((ZF_LANG.th19 hM).symm.trans (ZF_LANG.th21 hC))
    · exact h14 ((ZF_LANG.th19 hM).symm.trans (ZF_LANG.th22 hU))
  · rintro ⟨hN, hC | hU⟩
    · exact h23 ((ZF_LANG.th20 hN).symm.trans (ZF_LANG.th21 hC))
    · exact h24 ((ZF_LANG.th20 hN).symm.trans (ZF_LANG.th22 hU))
  · rintro ⟨hC, hU⟩
    exact h34 ((ZF_LANG.th21 hC).symm.trans (ZF_LANG.th22 hU))

-- ============================================================================
-- Subformulae Properties (Th39-Th57)
-- ============================================================================

/-- `ZF_LANG1:39` (`Th39`): `F is_subformula_of G → len F ≤ len G`. -/
theorem th39 {F G : TarskiSet.{u}} (hF : ZF_LANG.isZFFormula F) (hFG : ZF_LANG.isSubformulaOf F G) :
    FINSEQ_1.len F ≤ᵉ FINSEQ_1.len G := by
  by_cases heq : F = G
  · subst heq; exact XXREAL_0.le_refl (XXREAL_0.real_isExtReal (nat_isReal (FINSEQ_1.len_isNatural hF.1.1)))
  · exact (ZF_LANG.th62 ⟨hFG, heq⟩).1

/-- `ZF_LANG1:40` (`Th40`): mixed transitivity yielding `isProperSubformulaOf`. -/
theorem th40 {F G H : TarskiSet.{u}}
    (hF : ZF_LANG.isZFFormula F) (hG : ZF_LANG.isZFFormula G) (hH : ZF_LANG.isZFFormula H)
    (h : (ZF_LANG.isProperSubformulaOf F G ∧ ZF_LANG.isSubformulaOf G H) ∨
         (ZF_LANG.isSubformulaOf F G ∧ ZF_LANG.isProperSubformulaOf G H) ∨
         (ZF_LANG.isSubformulaOf F G ∧ ZF_LANG.isImmediateConstituentOf G H) ∨
         (ZF_LANG.isImmediateConstituentOf F G ∧ ZF_LANG.isSubformulaOf G H) ∨
         (ZF_LANG.isProperSubformulaOf F G ∧ ZF_LANG.isImmediateConstituentOf G H) ∨
         (ZF_LANG.isImmediateConstituentOf F G ∧ ZF_LANG.isProperSubformulaOf G H)) :
    ZF_LANG.isProperSubformulaOf F H := by
  have step1 : ZF_LANG.isProperSubformulaOf F G → ZF_LANG.isSubformulaOf G H → ZF_LANG.isProperSubformulaOf F H := by
    intro h1 h2; by_cases heq : G = H
    · exact heq ▸ h1
    · exact ZF_LANG.th64 h1 ⟨h2, heq⟩
  have step2 : ZF_LANG.isSubformulaOf F G → ZF_LANG.isProperSubformulaOf G H → ZF_LANG.isProperSubformulaOf F H := by
    intro h1 h2; by_cases heq : F = G
    · exact heq ▸ h2
    · exact ZF_LANG.th64 ⟨h1, heq⟩ h2
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact step1 h1 h2
  · exact step2 h1 h2
  · exact step2 h1 (ZF_LANG.th61 hG hH h2)
  · exact step1 (ZF_LANG.th61 hF hG h1) h2
  · exact ZF_LANG.th64 h1 (ZF_LANG.th61 hG hH h2)
  · exact ZF_LANG.th64 (ZF_LANG.th61 hF hG h1) h2

/-- `ZF_LANG1:41` (unlabeled): `¬ H is_immediate_constituent_of H`. -/
theorem th41 {H : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H) : ¬ ZF_LANG.isImmediateConstituentOf H H :=
  fun h => (ZF_LANG.th61 hH hH h).2 rfl

/-- `ZF_LANG1:42` (unlabeled): `¬ (G is_proper_subformula_of H ∧ H is_subformula_of G)`. -/
theorem th42 {G H : TarskiSet.{u}} : ¬ (ZF_LANG.isProperSubformulaOf G H ∧ ZF_LANG.isSubformulaOf H G) :=
  fun ⟨h1, h2⟩ => h1.2 (ZF_LANG.th66 h1.1 h2)

/-- `ZF_LANG1:43` (unlabeled): `¬ (G is_proper_subformula_of H ∧ H is_proper_subformula_of G)`. -/
theorem th43 {G H : TarskiSet.{u}} : ¬ (ZF_LANG.isProperSubformulaOf G H ∧ ZF_LANG.isProperSubformulaOf H G) :=
  fun ⟨h1, h2⟩ => th42 ⟨h1, h2.1⟩

/-- `ZF_LANG1:44` (unlabeled): `¬ (G is_subformula_of H ∧ H is_immediate_constituent_of G)`. -/
theorem th44 {G H : TarskiSet.{u}} (hG : ZF_LANG.isZFFormula G) (hH : ZF_LANG.isZFFormula H) :
    ¬ (ZF_LANG.isSubformulaOf G H ∧ ZF_LANG.isImmediateConstituentOf H G) :=
  fun ⟨h1, h2⟩ => th42 ⟨ZF_LANG.th61 hH hG h2, h1⟩

/-- `ZF_LANG1:45` (unlabeled): `¬ (G is_proper_subformula_of H ∧ H is_immediate_constituent_of G)`. -/
theorem th45 {G H : TarskiSet.{u}} (hG : ZF_LANG.isZFFormula G) (hH : ZF_LANG.isZFFormula H) :
    ¬ (ZF_LANG.isProperSubformulaOf G H ∧ ZF_LANG.isImmediateConstituentOf H G) :=
  fun ⟨h1, h2⟩ => th44 hG hH ⟨h1.1, h2⟩

/-- `ZF_LANG1:46` (unlabeled): `'not' F is_subformula_of H → F is_proper_subformula_of H`. -/
theorem th46 {F H : TarskiSet.{u}} (hF : ZF_LANG.isZFFormula F) (hH : ZF_LANG.isZFFormula H)
    (h : ZF_LANG.isSubformulaOf (ZF_LANG.negForm F) H) : ZF_LANG.isProperSubformulaOf F H :=
  th40 hF (ZF_LANG.reg_negForm_zf hF) hH (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, h⟩))))

/-- `ZF_LANG1:47` (unlabeled): `F '&' G is_subformula_of H → F, G are proper subformulae of H`. -/
theorem th47 {F G H : TarskiSet.{u}} (hF : ZF_LANG.isZFFormula F) (hG : ZF_LANG.isZFFormula G)
    (hH : ZF_LANG.isZFFormula H) (h : ZF_LANG.isSubformulaOf (ZF_LANG.conjForm F G) H) :
    ZF_LANG.isProperSubformulaOf F H ∧ ZF_LANG.isProperSubformulaOf G H :=
  ⟨th40 hF (ZF_LANG.reg_conjForm_zf hF hG) hH (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl ⟨G, hG, Or.inl rfl⟩), h⟩)))),
   th40 hG (ZF_LANG.reg_conjForm_zf hF hG) hH (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl ⟨F, hF, Or.inr rfl⟩), h⟩))))⟩

/-- `ZF_LANG1:48` (unlabeled): `All(x, H) is_subformula_of F → H is_proper_subformula_of F`. -/
theorem th48 {x H F : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hH : ZF_LANG.isZFFormula H)
    (hF : ZF_LANG.isZFFormula F) (h : ZF_LANG.isSubformulaOf (ZF_LANG.allForm x H) F) :
    ZF_LANG.isProperSubformulaOf H F :=
  th40 hH (ZF_LANG.reg_allForm_zf hx hH) hF (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr ⟨x, hx, rfl⟩), h⟩))))

/-- `ZF_LANG1:49` (unlabeled): proper subformulae of `F => G`. -/
theorem th49 {F G : TarskiSet.{u}} (hF : ZF_LANG.isZFFormula F) (hG : ZF_LANG.isZFFormula G) :
    ZF_LANG.isProperSubformulaOf (ZF_LANG.conjForm F (ZF_LANG.negForm G)) (ZF_LANG.impForm F G) ∧
    ZF_LANG.isProperSubformulaOf F (ZF_LANG.impForm F G) ∧
    ZF_LANG.isProperSubformulaOf (ZF_LANG.negForm G) (ZF_LANG.impForm F G) ∧
    ZF_LANG.isProperSubformulaOf G (ZF_LANG.impForm F G) := by
  have h1 : ZF_LANG.isProperSubformulaOf (ZF_LANG.conjForm F (ZF_LANG.negForm G)) (ZF_LANG.impForm F G) :=
    ZF_LANG.th61 (ZF_LANG.reg_conjForm_zf hF (ZF_LANG.reg_negForm_zf hG)) (ZF_LANG.impForm_zf hF hG) (Or.inl rfl)
  have ⟨h2, h3⟩ := th47 hF (ZF_LANG.reg_negForm_zf hG) (ZF_LANG.impForm_zf hF hG) h1.1
  exact ⟨h1, h2, h3, th46 hG (ZF_LANG.impForm_zf hF hG) h3.1⟩

/-- `ZF_LANG1:50` (unlabeled): proper subformulae of `F 'or' G`. -/
theorem th50 {F G : TarskiSet.{u}} (hF : ZF_LANG.isZFFormula F) (hG : ZF_LANG.isZFFormula G) :
    ZF_LANG.isProperSubformulaOf (ZF_LANG.conjForm (ZF_LANG.negForm F) (ZF_LANG.negForm G)) (ZF_LANG.orForm F G) ∧
    ZF_LANG.isProperSubformulaOf (ZF_LANG.negForm F) (ZF_LANG.orForm F G) ∧
    ZF_LANG.isProperSubformulaOf (ZF_LANG.negForm G) (ZF_LANG.orForm F G) ∧
    ZF_LANG.isProperSubformulaOf F (ZF_LANG.orForm F G) ∧
    ZF_LANG.isProperSubformulaOf G (ZF_LANG.orForm F G) := by
  have ⟨h1, h2, h3, h4⟩ := th49 (ZF_LANG.reg_negForm_zf hF) hG
  exact ⟨h1, h2, h3, th46 hF (ZF_LANG.orForm_zf hF hG) h2.1, h4⟩

/-- `ZF_LANG1:51` (unlabeled): proper subformulae of `Ex(x, H)`. -/
theorem th51 {x H : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hH : ZF_LANG.isZFFormula H) :
    ZF_LANG.isProperSubformulaOf (ZF_LANG.allForm x (ZF_LANG.negForm H)) (ZF_LANG.exForm x H) ∧
    ZF_LANG.isProperSubformulaOf (ZF_LANG.negForm H) (ZF_LANG.exForm x H) := by
  have h1 : ZF_LANG.isProperSubformulaOf (ZF_LANG.allForm x (ZF_LANG.negForm H)) (ZF_LANG.exForm x H) :=
    ZF_LANG.th61 (ZF_LANG.reg_allForm_zf hx (ZF_LANG.reg_negForm_zf hH)) (ZF_LANG.exForm_zf hx hH) (Or.inl rfl)
  exact ⟨h1, th48 hx (ZF_LANG.reg_negForm_zf hH) (ZF_LANG.exForm_zf hx hH) h1.1⟩

/-- `ZF_LANG1:52` (unlabeled): `G is_subformula_of H ↔ G ∈ Subformulae H`. -/
theorem th52 {G H : TarskiSet.{u}} (hG : ZF_LANG.isZFFormula G) :
    ZF_LANG.isSubformulaOf G H ↔ G ∈ ZF_LANG.Subformulae H :=
  ⟨fun h => ZF_LANG.mem_Subformulae.mpr ⟨hG, h⟩, fun h => (ZF_LANG.mem_Subformulae.mp h).2⟩

/-- `ZF_LANG1:53` (unlabeled): `G ∈ Subformulae H → Subformulae G ⊆ Subformulae H`. -/
theorem th53 {G H : TarskiSet.{u}}
    (h : G ∈ ZF_LANG.Subformulae H) : ZF_LANG.Subformulae G ⊆ ZF_LANG.Subformulae H :=
  ZF_LANG.th79 (ZF_LANG.th78 h)

/-- `ZF_LANG1:54` (unlabeled): `H ∈ Subformulae H`. -/
theorem th54 {H : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H) : H ∈ ZF_LANG.Subformulae H :=
  ZF_LANG.mem_Subformulae.mpr ⟨hH, ZF_LANG.th59 H⟩

/-- `ZF_LANG1:55` (`Th55`): `Subformulae (F => G)`. -/
theorem th55 {F G : TarskiSet.{u}} (hF : ZF_LANG.isZFFormula F) (hG : ZF_LANG.isZFFormula G) :
    ZF_LANG.Subformulae (ZF_LANG.impForm F G) =
    XBOOLE_0.unionSet (XBOOLE_0.unionSet (ZF_LANG.Subformulae F) (ZF_LANG.Subformulae G))
      (ENUMSET1.enumset3 (ZF_LANG.negForm G) (ZF_LANG.conjForm F (ZF_LANG.negForm G)) (ZF_LANG.impForm F G)) := by
  unfold ZF_LANG.impForm
  rw [ZF_LANG.th82 (ZF_LANG.reg_conjForm_zf hF (ZF_LANG.reg_negForm_zf hG)),
      ZF_LANG.th83 hF (ZF_LANG.reg_negForm_zf hG), ZF_LANG.th82 hG]
  apply TARSKI.th1; intro z
  simp only [XBOOLE_0.unionSet_iff, XBOOLE_0.def3, TARSKI.def1, ENUMSET1.def1]
  constructor
  · rintro ((((h | (h | rfl)) | rfl) | rfl))
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro ((h | h) | (rfl | rfl | rfl))
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl

/-- `ZF_LANG1:56` (unlabeled): `Subformulae (F 'or' G)`. -/
theorem th56 {F G : TarskiSet.{u}} (hF : ZF_LANG.isZFFormula F) (hG : ZF_LANG.isZFFormula G) :
    ZF_LANG.Subformulae (ZF_LANG.orForm F G) =
    XBOOLE_0.unionSet (XBOOLE_0.unionSet (ZF_LANG.Subformulae F) (ZF_LANG.Subformulae G))
      (ENUMSET1.enumset4 (ZF_LANG.negForm G) (ZF_LANG.negForm F)
        (ZF_LANG.conjForm (ZF_LANG.negForm F) (ZF_LANG.negForm G)) (ZF_LANG.orForm F G)) := by
  change ZF_LANG.Subformulae (ZF_LANG.impForm (ZF_LANG.negForm F) G) = _
  rw [th55 (ZF_LANG.reg_negForm_zf hF) hG, ZF_LANG.th82 hF]
  apply TARSKI.th1; intro z
  simp only [XBOOLE_0.unionSet_iff, XBOOLE_0.def3, TARSKI.def1, ENUMSET1.def1, ENUMSET1.def2]
  constructor
  · rintro (((h | rfl) | h) | (rfl | rfl | rfl))
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rintro ((h | h) | (rfl | rfl | rfl | rfl))
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

/-- `ZF_LANG1:57` (unlabeled): `Subformulae (F <=> G)`. -/
theorem th57 {F G : TarskiSet.{u}} (hF : ZF_LANG.isZFFormula F) (hG : ZF_LANG.isZFFormula G) :
    ZF_LANG.Subformulae (ZF_LANG.iffForm F G) =
    XBOOLE_0.unionSet (XBOOLE_0.unionSet (ZF_LANG.Subformulae F) (ZF_LANG.Subformulae G))
      (ENUMSET1.enumset7 (ZF_LANG.negForm G) (ZF_LANG.conjForm F (ZF_LANG.negForm G)) (ZF_LANG.impForm F G)
        (ZF_LANG.negForm F) (ZF_LANG.conjForm G (ZF_LANG.negForm F)) (ZF_LANG.impForm G F) (ZF_LANG.iffForm F G)) := by
  unfold ZF_LANG.iffForm
  rw [ZF_LANG.th83 (ZF_LANG.impForm_zf hF hG) (ZF_LANG.impForm_zf hG hF), th55 hF hG, th55 hG hF]
  apply TARSKI.th1; intro z
  simp only [XBOOLE_0.unionSet_iff, XBOOLE_0.def3, TARSKI.def1, ENUMSET1.def1, ENUMSET1.def5]
  constructor
  · rintro (((((h | h) | (rfl | rfl | rfl)) | ((h | h) | (rfl | rfl | rfl))) | rfl))
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  · rintro ((h | h) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl))
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
    · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact Or.inr rfl

-- ============================================================================
-- Free Variables Equations (Th58-Th70), Scheme ZFInduction, Finite Registration
-- ============================================================================

/-- `ZF_LANG1:58` (`Th58`): `Free (x '=' y) = {x, y}`. -/
theorem th58 {x y : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_MODEL.Free (ZF_LANG.eqForm x y) = TARSKI.upair x y := by
  have h := (ZF_MODEL.th1 (ZF_LANG.reg_eqForm_zf hx hy)).1 ⟨x, y, hx, hy, rfl⟩
  rw [(th1 hx hy).1, (th1 hx hy).2] at h; exact h

/-- `ZF_LANG1:59` (`Th59`): `Free (x 'in' y) = {x, y}`. -/
theorem th59 {x y : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_MODEL.Free (ZF_LANG.inForm x y) = TARSKI.upair x y := by
  have h := (ZF_MODEL.th1 (ZF_LANG.reg_inForm_zf hx hy)).2.1 ⟨x, y, hx, hy, rfl⟩
  rw [(th2 hx hy).1, (th2 hx hy).2] at h; exact h

/-- `ZF_LANG1:60` (`Th60`): `Free ('not' p) = Free p`. -/
theorem th60 {p : TarskiSet.{u}} (hp : ZF_LANG.isZFFormula p) :
    ZF_MODEL.Free (ZF_LANG.negForm p) = ZF_MODEL.Free p := by
  have h := (ZF_MODEL.th1 (ZF_LANG.reg_negForm_zf hp)).2.2.1 ⟨p, hp, rfl⟩
  rw [th3 hp] at h; exact h

/-- `ZF_LANG1:61` (`Th61`): `Free (p '&' q) = Free p ∪ Free q`. -/
theorem th61 {p q : TarskiSet.{u}} (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q) :
    ZF_MODEL.Free (ZF_LANG.conjForm p q) = XBOOLE_0.unionSet (ZF_MODEL.Free p) (ZF_MODEL.Free q) := by
  have h := (ZF_MODEL.th1 (ZF_LANG.reg_conjForm_zf hp hq)).2.2.2.1 ⟨p, q, hp, hq, rfl⟩
  rw [(th4 hp hq).1, (th4 hp hq).2] at h; exact h

/-- `ZF_LANG1:62` (`Th62`): `Free All(x, p) = Free p \ {x}`. -/
theorem th62 {x p : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hp : ZF_LANG.isZFFormula p) :
    ZF_MODEL.Free (ZF_LANG.allForm x p) = XBOOLE_0.sdiffSet (ZF_MODEL.Free p) (TARSKI.singleton x) := by
  have h := (ZF_MODEL.th1 (ZF_LANG.reg_allForm_zf hx hp)).2.2.2.2 ⟨x, p, hx, hp, rfl⟩
  rw [(th8 hx hp).1, (th8 hx hp).2] at h; exact h

/-- `ZF_LANG1:63` (unlabeled): `Free (p 'or' q) = Free p ∪ Free q`. -/
theorem th63 {p q : TarskiSet.{u}} (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q) :
    ZF_MODEL.Free (ZF_LANG.orForm p q) = XBOOLE_0.unionSet (ZF_MODEL.Free p) (ZF_MODEL.Free q) := by
  unfold ZF_LANG.orForm
  rw [th60 (ZF_LANG.reg_conjForm_zf (ZF_LANG.reg_negForm_zf hp) (ZF_LANG.reg_negForm_zf hq)),
      th61 (ZF_LANG.reg_negForm_zf hp) (ZF_LANG.reg_negForm_zf hq), th60 hp, th60 hq]

/-- `ZF_LANG1:64` (`Th64`): `Free (p => q) = Free p ∪ Free q`. -/
theorem th64 {p q : TarskiSet.{u}} (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q) :
    ZF_MODEL.Free (ZF_LANG.impForm p q) = XBOOLE_0.unionSet (ZF_MODEL.Free p) (ZF_MODEL.Free q) := by
  unfold ZF_LANG.impForm
  rw [th60 (ZF_LANG.reg_conjForm_zf hp (ZF_LANG.reg_negForm_zf hq)),
      th61 hp (ZF_LANG.reg_negForm_zf hq), th60 hq]

/-- `ZF_LANG1:65` (unlabeled): `Free (p <=> q) = Free p ∪ Free q`. -/
theorem th65 {p q : TarskiSet.{u}} (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q) :
    ZF_MODEL.Free (ZF_LANG.iffForm p q) = XBOOLE_0.unionSet (ZF_MODEL.Free p) (ZF_MODEL.Free q) := by
  unfold ZF_LANG.iffForm
  rw [th61 (ZF_LANG.impForm_zf hp hq) (ZF_LANG.impForm_zf hq hp), th64 hp hq, th64 hq hp]
  apply TARSKI.th1; intro z
  simp only [XBOOLE_0.unionSet_iff]
  exact ⟨fun h => by rcases h with (h | h) | (h | h); exact Or.inl h; exact Or.inr h; exact Or.inr h; exact Or.inl h,
         fun h => Or.inl h⟩

/-- `ZF_LANG1:66` (`Th66`): `Free Ex(x, p) = Free p \ {x}`. -/
theorem th66 {x p : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hp : ZF_LANG.isZFFormula p) :
    ZF_MODEL.Free (ZF_LANG.exForm x p) = XBOOLE_0.sdiffSet (ZF_MODEL.Free p) (TARSKI.singleton x) := by
  unfold ZF_LANG.exForm
  rw [th60 (ZF_LANG.reg_allForm_zf hx (ZF_LANG.reg_negForm_zf hp)), th62 hx (ZF_LANG.reg_negForm_zf hp), th60 hp]

/-- `ZF_LANG1:67` (`Th67`): `Free All(x, y, p) = Free p \ {x, y}`. -/
theorem th67 {x y p : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y)
    (hp : ZF_LANG.isZFFormula p) :
    ZF_MODEL.Free (ZF_LANG.allForm2 x y p) = XBOOLE_0.sdiffSet (ZF_MODEL.Free p) (TARSKI.upair x y) := by
  unfold ZF_LANG.allForm2
  rw [th62 hx (ZF_LANG.reg_allForm_zf hy hp), th62 hy hp]
  apply TARSKI.th1; intro z
  simp only [XBOOLE_0.sdiffSet_iff, TARSKI.def1, TARSKI.def2]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h.elim h3 h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inr h)⟩, fun h => h2 (Or.inl h)⟩⟩

/-- `ZF_LANG1:68` (unlabeled): `Free All(x, y, z, p) = Free p \ {x, y, z}`. -/
theorem th68 {x y z p : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y)
    (hz : ZF_LANG.isVariable z) (hp : ZF_LANG.isZFFormula p) :
    ZF_MODEL.Free (ZF_LANG.allForm3 x y z p) = XBOOLE_0.sdiffSet (ZF_MODEL.Free p) (ENUMSET1.enumset3 x y z) := by
  unfold ZF_LANG.allForm3
  rw [th62 hx (allForm2_zf hy hz hp), th67 hy hz hp]
  apply TARSKI.th1; intro w
  simp only [XBOOLE_0.sdiffSet_iff, TARSKI.def1, TARSKI.def2, ENUMSET1.def1]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h.elim h3 h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inr h)⟩, fun h => h2 (Or.inl h)⟩⟩

/-- `ZF_LANG1:69` (`Th69`): `Free Ex(x, y, p) = Free p \ {x, y}`. -/
theorem th69 {x y p : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y)
    (hp : ZF_LANG.isZFFormula p) :
    ZF_MODEL.Free (ZF_LANG.exForm2 x y p) = XBOOLE_0.sdiffSet (ZF_MODEL.Free p) (TARSKI.upair x y) := by
  unfold ZF_LANG.exForm2
  rw [th66 hx (ZF_LANG.exForm_zf hy hp), th66 hy hp]
  apply TARSKI.th1; intro z
  simp only [XBOOLE_0.sdiffSet_iff, TARSKI.def1, TARSKI.def2]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h.elim h3 h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inr h)⟩, fun h => h2 (Or.inl h)⟩⟩

/-- `ZF_LANG1:70` (unlabeled): `Free Ex(x, y, z, p) = Free p \ {x, y, z}`. -/
theorem th70 {x y z p : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y)
    (hz : ZF_LANG.isVariable z) (hp : ZF_LANG.isZFFormula p) :
    ZF_MODEL.Free (ZF_LANG.exForm3 x y z p) = XBOOLE_0.sdiffSet (ZF_MODEL.Free p) (ENUMSET1.enumset3 x y z) := by
  unfold ZF_LANG.exForm3
  rw [th66 hx (exForm2_zf hy hz hp), th69 hy hz hp]
  apply TARSKI.th1; intro w
  simp only [XBOOLE_0.sdiffSet_iff, TARSKI.def1, TARSKI.def2, ENUMSET1.def1]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h.elim h3 h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inr h)⟩, fun h => h2 (Or.inl h)⟩⟩

/-- `ZF_LANG1:sch ZFInduction` — structural induction on ZF-formulae. -/
theorem sch_ZFInduction (P : TarskiSet.{u} → Prop)
    (hAtom : ∀ x1 x2, ZF_LANG.isVariable x1 → ZF_LANG.isVariable x2 →
      P (ZF_LANG.eqForm x1 x2) ∧ P (ZF_LANG.inForm x1 x2))
    (hNeg : ∀ H, ZF_LANG.isZFFormula H → P H → P (ZF_LANG.negForm H))
    (hConj : ∀ H1 H2, ZF_LANG.isZFFormula H1 → ZF_LANG.isZFFormula H2 →
      P H1 → P H2 → P (ZF_LANG.conjForm H1 H2))
    (hUniv : ∀ H x, ZF_LANG.isZFFormula H → ZF_LANG.isVariable x →
      P H → P (ZF_LANG.allForm x H)) :
    ∀ H, ZF_LANG.isZFFormula H → P H := by
  intro H hH
  refine ZF_LANG.WFF_ind P (fun x1 x2 hx1 hx2 => (hAtom x1 x2 hx1 hx2).1)
    (fun x1 x2 hx1 hx2 => (hAtom x1 x2 hx1 hx2).2)
    (fun F hF hPF => hNeg F (ZF_LANG.th4.mpr hF) hPF)
    (fun F1 F2 hF1 hF2 hP1 hP2 => hConj F1 F2 (ZF_LANG.th4.mpr hF1) (ZF_LANG.th4.mpr hF2) hP1 hP2)
    (fun x F hx hF hPF => hUniv F x (ZF_LANG.th4.mpr hF) hx hPF) H hH.2

-- ============================================================================
-- Def1 (D2!f), Redef (f/(x,e)), Satisfaction & Validity (Th71-Th100), Reg (Free finite)
-- ============================================================================

/-- `ZF_LANG1:def 1` (`Def1`): codomain widening `D2!f = f`. -/
def castCodomain (_D2 f : TarskiSet.{u}) : TarskiSet.{u} := f

theorem def1 {D D1 D2 f : TarskiSet.{u}} (_hD : D ≠ ∅) (hD1 : D1 ≠ ∅) (_hD2 : D2 ≠ ∅)
    (hsub : D1 ⊆ D2) (hf : FUNCT_2.isFunctionOf f D D1) :
    FUNCT_2.isFunctionOf (castCodomain D2 f) D D2 := by
  have hm := FUNCT_2.th8 hf (fun h0 => False.elim (hD1 h0))
  obtain ⟨_, hfun, rfl, hdom, hrng⟩ := (FUNCT_2.def2 D D1 f).mp hm
  exact FUNCT_2.th66 ((FUNCT_2.def2 D D2 f).mpr ⟨f, hfun, rfl, hdom, fun z hz => hsub z (hrng z hz)⟩)

/-- `ZF_LANG1` redefinition: `f/(x, e) = FUNCT_7.update f x e` is a `Function of VAR, E`. -/
theorem redef_update {E f x e : TarskiSet.{u}} (hE : E ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) (hx : ZF_LANG.isVariable x) (he : e ∈ E) :
    FUNCT_2.isFunctionOf (FUNCT_7.update f x e) ZF_LANG.VAR E := by
  have ⟨hfun, hdom, hrng⟩ := isFunctionOf_parts hE hf
  have hufun := FUNCT_7.update_isFunction (i := x) (x := e) hfun
  have hudom : RELAT_1.dom (FUNCT_7.update f x e) = ZF_LANG.VAR :=
    (FUNCT_7.th30 hfun).trans hdom
  have hurng : RELAT_1.rng (FUNCT_7.update f x e) ⊆ E := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := (FUNCT_1.def3 hufun.2).mp hy
    by_cases hvx : v = x
    · subst hvx; rw [FUNCT_7.th31 hfun (hdom.symm ▸ hx)]; exact he
    · rw [FUNCT_7.th32 hfun (fun h => hvx h.symm)]
      exact hrng _ ((FUNCT_1.def3 hfun.2).mpr ⟨v, hdom.symm ▸ (hudom ▸ hv), rfl⟩)
  exact FUNCT_2.th66 ((FUNCT_2.def2 ZF_LANG.VAR E _).mpr ⟨_, hufun, rfl, hudom, hurng⟩)

/-- `ZF_LANG1:71` (`Th71`): `M, v |= All(x, H) ↔ ∀ m ∈ M, M, v/(x, m) |= H`. -/
theorem th71 {M v x H : TarskiSet.{u}} (hM : M ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hH : ZF_LANG.isZFFormula H)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.allForm x H) ↔
    ∀ m, m ∈ M → ZF_MODEL.satisfies M (FUNCT_7.update v x m) H := by
  have ⟨hvfun, hvdom, _⟩ := isFunctionOf_parts hM hv
  rw [ZF_MODEL.th16 hM hx hH hv]
  constructor
  · intro hall m hm
    refine hall (FUNCT_7.update v x m) (redef_update hM hv hx hm) fun y _ hne => ?_
    refine Classical.byContradiction fun hxy => hne (FUNCT_7.th32 hvfun hxy)
  · intro hall g hg hdiff
    have hgxM : FUNCT_1.apply g x ∈ M := val_apply_mem hM hg hx
    have hge : g = FUNCT_7.update v x (FUNCT_1.apply g x) := by
      have ⟨hgfun, hgdom, _⟩ := isFunctionOf_parts hM hg
      have hufun := FUNCT_7.update_isFunction (i := x) (x := FUNCT_1.apply g x) hvfun
      have hudom : RELAT_1.dom (FUNCT_7.update v x (FUNCT_1.apply g x)) = ZF_LANG.VAR :=
        (FUNCT_7.th30 hvfun).trans hvdom
      refine FUNCT_1.th2 hgfun hufun (hgdom.trans hudom.symm) fun y hy => ?_
      have hyV : ZF_LANG.isVariable y := by unfold ZF_LANG.isVariable; rw [← hgdom]; exact hy
      by_cases hyx : y = x
      · subst hyx; rw [FUNCT_7.th31 hvfun (hvdom.symm ▸ hx)]
      · rw [FUNCT_7.th32 hvfun (fun h => hyx h.symm)]
        exact Classical.byContradiction fun hne => hyx (hdiff y hyV hne).symm
    rw [hge]
    exact hall (FUNCT_1.apply g x) hgxM

/-- `ZF_LANG1:72` (`Th72`): `M, v |= All(x, H) ↔ M, v/(x, m) |= All(x, H)`. -/
theorem th72 {M v x H m : TarskiSet.{u}} (hM : M ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hH : ZF_LANG.isZFFormula H)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) (hm : m ∈ M) :
    ZF_MODEL.satisfies M v (ZF_LANG.allForm x H) ↔
    ZF_MODEL.satisfies M (FUNCT_7.update v x m) (ZF_LANG.allForm x H) := by
  have ⟨hvfun, _, _⟩ := isFunctionOf_parts hM hv
  rw [th71 hM hx hH hv, th71 hM hx hH (redef_update hM hv hx hm)]
  constructor <;> intro h m' hm'
  · rw [FUNCT_7.th34 hvfun]; exact h m' hm'
  · have := h m' hm'; rwa [FUNCT_7.th34 hvfun] at this

/-- `ZF_LANG1:73` (`Th73`): `M, v |= Ex(x, H) ↔ ∃ m ∈ M, M, v/(x, m) |= H`. -/
theorem th73 {M v x H : TarskiSet.{u}} (hM : M ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hH : ZF_LANG.isZFFormula H)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.exForm x H) ↔
    ∃ m, m ∈ M ∧ ZF_MODEL.satisfies M (FUNCT_7.update v x m) H := by
  unfold ZF_LANG.exForm
  have h1 := ZF_MODEL.th14 hM (ZF_LANG.reg_allForm_zf hx (ZF_LANG.reg_negForm_zf hH)) hv
  have h2 := th71 hM hx (ZF_LANG.reg_negForm_zf hH) hv
  constructor
  · intro hex
    refine Classical.byContradiction fun hne => ?_
    have hall : ZF_MODEL.satisfies M v (ZF_LANG.allForm x (ZF_LANG.negForm H)) :=
      h2.mpr fun m hm => Classical.byContradiction fun hn =>
        hne ⟨m, hm, (ZF_MODEL.th14 hM hH (redef_update hM hv hx hm)).mpr hn⟩
    exact (h1.mp hall) hex
  · rintro ⟨m, hm, hsat⟩
    refine Classical.byContradiction fun hn => ?_
    have hall := h1.mpr hn
    exact ((ZF_MODEL.th14 hM hH (redef_update hM hv hx hm)).mp hsat) (h2.mp hall m hm)

/-- `ZF_LANG1:74` (unlabeled): `M, v |= Ex(x, H) ↔ M, v/(x, m) |= Ex(x, H)`. -/
theorem th74 {M v x H m : TarskiSet.{u}} (hM : M ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hH : ZF_LANG.isZFFormula H)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) (hm : m ∈ M) :
    ZF_MODEL.satisfies M v (ZF_LANG.exForm x H) ↔
    ZF_MODEL.satisfies M (FUNCT_7.update v x m) (ZF_LANG.exForm x H) := by
  have ⟨hvfun, _, _⟩ := isFunctionOf_parts hM hv
  rw [th73 hM hx hH hv, th73 hM hx hH (redef_update hM hv hx hm)]
  constructor <;> rintro ⟨m', hm', h⟩
  · exact ⟨m', hm', by rw [FUNCT_7.th34 hvfun]; exact h⟩
  · rw [FUNCT_7.th34 hvfun] at h; exact ⟨m', hm', h⟩

/-- `ZF_LANG1:75` (unlabeled): `(∀ x ∈ Free H, v'.x = v.x) → M, v |= H → M, v' |= H`. -/
theorem th75 {M v v' H : TarskiSet.{u}} (hM : M ≠ ∅) (hH : ZF_LANG.isZFFormula H)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) (hv' : FUNCT_2.isFunctionOf v' ZF_LANG.VAR M)
    (hagree : ∀ x, ZF_LANG.isVariable x → x ∈ ZF_MODEL.Free H → FUNCT_1.apply v' x = FUNCT_1.apply v x)
    (hsat : ZF_MODEL.satisfies M v H) : ZF_MODEL.satisfies M v' H :=
  ZFMODEL1.th13 hM hH hv hv' (fun x hx hne hm => hne (hagree x hx hm).symm) hsat

/-- `ZF_LANG1` registration: `Free H` is finite. -/
theorem Free_isFinite {H : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H) :
    FINSET_1.isFinite (ZF_MODEL.Free H) := by
  refine sch_ZFInduction (fun F => FINSET_1.isFinite (ZF_MODEL.Free F)) ?_ ?_ ?_ ?_ H hH
  · intro x1 x2 hx1 hx2
    rw [th58 hx1 hx2, th59 hx1 hx2]
    exact ⟨FINSET_1.upair_isFinite x1 x2, FINSET_1.upair_isFinite x1 x2⟩
  · intro F hF hIH; rw [th60 hF]; exact hIH
  · intro F1 F2 hF1 hF2 hIH1 hIH2; rw [th61 hF1 hF2]; exact FINSET_1.union_isFinite hIH1 hIH2
  · intro F x hF hx hIH; rw [th62 hx hF]
    exact FINSET_1.th1 (fun z hz => ((XBOOLE_0.sdiffSet_iff _ _ _).mp hz).1) hIH

/-- `ZF_LANG1:76` (unlabeled): `x.i = x.j → i = j`. -/
theorem th76 {i j : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (heq : ZF_LANG.varX i = ZF_LANG.varX j) : i = j := by
  unfold ZF_LANG.varX at heq
  have h5 := nat_isComplex ZF_LANG.num5_isNat
  rw [XCMPLX_0.add_comm h5 (nat_isComplex hi), XCMPLX_0.add_comm h5 (nat_isComplex hj)] at heq
  exact XCMPLX_1.th2 (nat_isComplex hi) (nat_isComplex hj) h5 heq

/-- `ZF_LANG1:77` (unlabeled): `∃ i : Nat, x = x.i`. -/
theorem th77 {x : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) :
    ∃ i, ORDINAL1.isNatural i ∧ x = ZF_LANG.varX i := by
  have ⟨hxN, h5x⟩ := ZF_LANG.mem_VAR.mp hx
  obtain ⟨i, hiN, hxeq⟩ := NAT_1.th10 ZF_LANG.num5_isNat hxN h5x
  exact ⟨i, hiN, hxeq⟩

/-- `ZF_LANG1:78` (`Th78`): `M, v |= x '=' x`. -/
theorem th78 {M v x : TarskiSet.{u}} (hM : M ≠ ∅) (hx : ZF_LANG.isVariable x)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.eqForm x x) :=
  (ZF_MODEL.th12 hM hx hx hv).mpr rfl

/-- `ZF_LANG1:79` (`Th79`): `M |= x '=' x`. -/
theorem th79 {M x : TarskiSet.{u}} (hM : M ≠ ∅) (hx : ZF_LANG.isVariable x) :
    ZF_MODEL.models M (ZF_LANG.eqForm x x) :=
  fun _v hv => th78 hM hx hv

/-- `ZF_LANG1:80` (`Th80`): `¬ M, v |= x 'in' x`. -/
theorem th80 {M v x : TarskiSet.{u}} (hM : M ≠ ∅) (hx : ZF_LANG.isVariable x)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ¬ ZF_MODEL.satisfies M v (ZF_LANG.inForm x x) := by
  rw [ZF_MODEL.th13 hM hx hx hv]
  intro h
  obtain ⟨y, hy, hdisj⟩ := TARSKI.regularity ((TARSKI.def1 (FUNCT_1.apply v x) (FUNCT_1.apply v x)).mpr rfl)
  rw [(TARSKI.def1 _ _).mp hy] at hdisj
  exact hdisj ⟨FUNCT_1.apply v x, (TARSKI.def1 _ _).mpr rfl, h⟩

/-- `ZF_LANG1:81` (`Th81`): `¬ M |= x 'in' x ∧ M |= 'not' (x 'in' x)`. -/
theorem th81 {M x : TarskiSet.{u}} (hM : M ≠ ∅) (hx : ZF_LANG.isVariable x) :
    ¬ ZF_MODEL.models M (ZF_LANG.inForm x x) ∧
    ZF_MODEL.models M (ZF_LANG.negForm (ZF_LANG.inForm x x)) := by
  refine ⟨fun hmod => ?_, fun v hv => ?_⟩
  · obtain ⟨v, hv⟩ := ZFMODEL1.exists_val hM
    exact th80 hM hx hv (hmod v hv)
  · exact Classical.byContradiction fun hn =>
      th80 hM hx hv ((ZF_MODEL.th14 hM (ZF_LANG.reg_inForm_zf hx hx) hv).mpr hn)

/-- `ZF_LANG1:82` (unlabeled): `M |= x '=' y ↔ x = y ∨ ∃ a, {a} = M`. -/
theorem th82 {M x y : TarskiSet.{u}} (hM : M ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_MODEL.models M (ZF_LANG.eqForm x y) ↔ x = y ∨ ∃ a, TARSKI.singleton a = M := by
  constructor
  · intro hmod
    by_cases hxy : x = y
    · exact Or.inl hxy
    · right
      obtain ⟨a, ha⟩ := XBOOLE_0.th7 hM
      refine ⟨a, ?_⟩
      apply TARSKI.th1; intro b
      rw [TARSKI.def1]
      constructor
      · rintro rfl; exact ha
      · intro hb
        obtain ⟨v0, hv0⟩ := ZFMODEL1.exists_val hM
        have ⟨hv0fun, hv0dom, _⟩ := isFunctionOf_parts hM hv0
        let v1 := FUNCT_7.update v0 x a
        have hv1 := redef_update hM hv0 hx ha
        have ⟨hv1fun, hv1dom, _⟩ := isFunctionOf_parts hM hv1
        let v2 := FUNCT_7.update v1 y b
        have hv2 := redef_update hM hv1 hy hb
        have heq := (ZF_MODEL.th12 hM hx hy hv2).mp (hmod v2 hv2)
        have hv2x : FUNCT_1.apply v2 x = a := by
          rw [FUNCT_7.th32 hv1fun (fun h => hxy h.symm), FUNCT_7.th31 hv0fun (hv0dom.symm ▸ hx)]
        have hv2y : FUNCT_1.apply v2 y = b := FUNCT_7.th31 hv1fun (hv1dom.symm ▸ hy)
        rw [hv2x, hv2y] at heq; exact heq.symm
  · rintro (rfl | ⟨a, rfl⟩)
    · exact th79 hM hx
    · intro v hv
      refine (ZF_MODEL.th12 hM hx hy hv).mpr ?_
      rw [(TARSKI.def1 _ _).mp (val_apply_mem hM hv hx), (TARSKI.def1 _ _).mp (val_apply_mem hM hv hy)]

/-- `ZF_LANG1:83` (unlabeled): `M |= 'not' (x 'in' y) ↔ x = y ∨ ∀ X ∈ M, X misses M`. -/
theorem th83 {M x y : TarskiSet.{u}} (hM : M ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_MODEL.models M (ZF_LANG.negForm (ZF_LANG.inForm x y)) ↔
    x = y ∨ ∀ X, X ∈ M → XBOOLE_0.misses X M := by
  constructor
  · intro hmod
    by_cases hxy : x = y
    · exact Or.inl hxy
    · right
      intro X hXM
      apply TARSKI.th1; intro z
      rw [XBOOLE_0.def4, XBOOLE_0.empty_iff]
      refine ⟨fun ⟨hzX, hzM⟩ => ?_, False.elim⟩
      obtain ⟨v0, hv0⟩ := ZFMODEL1.exists_val hM
      have ⟨hv0fun, hv0dom, _⟩ := isFunctionOf_parts hM hv0
      let v1 := FUNCT_7.update v0 x z
      have hv1 := redef_update hM hv0 hx hzM
      have ⟨hv1fun, hv1dom, _⟩ := isFunctionOf_parts hM hv1
      let v2 := FUNCT_7.update v1 y X
      have hv2 := redef_update hM hv1 hy hXM
      have hnsat := hmod v2 hv2
      have hsat : ZF_MODEL.satisfies M v2 (ZF_LANG.inForm x y) := by
        refine (ZF_MODEL.th13 hM hx hy hv2).mpr ?_
        rw [FUNCT_7.th32 hv1fun (fun h => hxy h.symm), FUNCT_7.th31 hv0fun (hv0dom.symm ▸ hx),
            FUNCT_7.th31 hv1fun (hv1dom.symm ▸ hy)]
        exact hzX
      exact ((ZF_MODEL.th14 hM (ZF_LANG.reg_inForm_zf hx hy) hv2).mp hsat) hnsat
  · rintro (rfl | hmiss)
    · exact (th81 hM hx).2
    · intro v hv
      refine Classical.byContradiction fun hn => ?_
      have hin := (ZF_MODEL.th13 hM hx hy hv).mp ((ZF_MODEL.th14 hM (ZF_LANG.reg_inForm_zf hx hy) hv).mpr hn)
      have hm := hmiss (FUNCT_1.apply v y) (val_apply_mem hM hv hy)
      exact (XBOOLE_0.empty_iff (FUNCT_1.apply v x)).mp
        (hm ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hin, val_apply_mem hM hv hx⟩)

/-- `ZF_LANG1:84` (unlabeled): `H is being_equality → (M, v |= H ↔ v.(Var1 H) = v.(Var2 H))`. -/
theorem th84 {M v H : TarskiSet.{u}} (hM : M ≠ ∅) (hH : ZF_LANG.isBeingEquality H)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v H ↔ FUNCT_1.apply v (ZF_LANG.Var1 H) = FUNCT_1.apply v (ZF_LANG.Var2 H) :=
  (ZF_MODEL.th7 hM hH hv).symm

/-- `ZF_LANG1:85` (unlabeled): `H is being_membership → (M, v |= H ↔ v.(Var1 H) ∈ v.(Var2 H))`. -/
theorem th85 {M v H : TarskiSet.{u}} (hM : M ≠ ∅) (hH : ZF_LANG.isBeingMembership H)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v H ↔ FUNCT_1.apply v (ZF_LANG.Var1 H) ∈ FUNCT_1.apply v (ZF_LANG.Var2 H) :=
  (ZF_MODEL.th8 hM hH hv).symm

/-- `ZF_LANG1:86` (unlabeled): `H is negative → (M, v |= H ↔ ¬ M, v |= the_argument_of H)`. -/
theorem th86 {M v H : TarskiSet.{u}} (hM : M ≠ ∅) (hH : ZF_LANG.isNegative H)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v H ↔ ¬ ZF_MODEL.satisfies M v (ZF_LANG.theArgumentOf H) :=
  (ZF_MODEL.th9 hM hH hv).symm

/-- `ZF_LANG1:87` (unlabeled): `H is conjunctive → (M, v |= H ↔ M, v |= left H ∧ M, v |= right H)`. -/
theorem th87 {M v H : TarskiSet.{u}} (hH : ZF_LANG.isConjunctive H) :
    ZF_MODEL.satisfies M v H ↔
    ZF_MODEL.satisfies M v (ZF_LANG.theLeftArgumentOf H) ∧ ZF_MODEL.satisfies M v (ZF_LANG.theRightArgumentOf H) :=
  (ZF_MODEL.th10 hH).symm

/-- `ZF_LANG1:88` (unlabeled): `H is universal → (M, v |= H ↔ ∀ m ∈ M, M, v/(bound H, m) |= scope H)`. -/
theorem th88 {M v H : TarskiSet.{u}} (hM : M ≠ ∅) (hH : ZF_LANG.isUniversal H)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v H ↔
    ∀ m, m ∈ M → ZF_MODEL.satisfies M (FUNCT_7.update v (ZF_LANG.boundIn H) m) (ZF_LANG.theScopeOf H) := by
  have ⟨hB, hS, heq⟩ := ZF_LANG.boundScope_univ hH
  have h := th71 hM hB hS hv
  rwa [heq] at h

/-- `ZF_LANG1:89` (unlabeled): `H is disjunctive → (M, v |= H ↔ M, v |= left H ∨ M, v |= right H)`. -/
theorem th89 {M v H : TarskiSet.{u}} (hM : M ≠ ∅) (hH : ZF_LANG.isDisjunctive H)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v H ↔
    ZF_MODEL.satisfies M v (ZF_LANG.theLeftArgumentOf H) ∨ ZF_MODEL.satisfies M v (ZF_LANG.theRightArgumentOf H) := by
  have ⟨hL, hR, heq⟩ := ZF_LANG.theLeftRight_disj hH
  have h := ZF_MODEL.th17 hM hL hR hv
  rwa [heq] at h

/-- `ZF_LANG1:90` (unlabeled): `H is conditional → (M, v |= H ↔ (M, v |= ant H → M, v |= cons H))`. -/
theorem th90 {M v H : TarskiSet.{u}} (hM : M ≠ ∅) (hH : ZF_LANG.isConditional H)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v H ↔
    (ZF_MODEL.satisfies M v (ZF_LANG.theAntecedentOf H) → ZF_MODEL.satisfies M v (ZF_LANG.theConsequentOf H)) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := hH
  rw [(th6 hF hG).1, (th6 hF hG).2]
  exact ZF_MODEL.th18 hM hF hG hv

/-- `ZF_LANG1:91` (unlabeled): `H is biconditional → (M, v |= H ↔ (M, v |= lside H ↔ M, v |= rside H))`. -/
theorem th91 {M v H : TarskiSet.{u}} (hM : M ≠ ∅) (hH : ZF_LANG.isBiconditional H)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v H ↔
    (ZF_MODEL.satisfies M v (ZF_LANG.theLeftSideOf H) ↔ ZF_MODEL.satisfies M v (ZF_LANG.theRightSideOf H)) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := hH
  rw [(th7 hF hG).1, (th7 hF hG).2]
  exact ZF_MODEL.th19 hM hF hG hv

/-- `ZF_LANG1:92` (unlabeled): `H is existential → (M, v |= H ↔ ∃ m ∈ M, M, v/(bound H, m) |= scope H)`. -/
theorem th92 {M v H : TarskiSet.{u}} (hM : M ≠ ∅) (hH : ZF_LANG.isExistential H)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v H ↔
    ∃ m, m ∈ M ∧ ZF_MODEL.satisfies M (FUNCT_7.update v (ZF_LANG.boundIn H) m) (ZF_LANG.theScopeOf H) := by
  have ⟨hB, hS, heq⟩ := ZF_LANG.boundScope_ex hH
  have h := th73 hM hB hS hv
  rwa [heq] at h

/-- `ZF_LANG1:93` (unlabeled): `M |= Ex(x, H) ↔ ∀ v, ∃ m ∈ M, M, v/(x, m) |= H`. -/
theorem th93 {M x H : TarskiSet.{u}} (hM : M ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hH : ZF_LANG.isZFFormula H) :
    ZF_MODEL.models M (ZF_LANG.exForm x H) ↔
    ∀ v, FUNCT_2.isFunctionOf v ZF_LANG.VAR M → ∃ m, m ∈ M ∧ ZF_MODEL.satisfies M (FUNCT_7.update v x m) H :=
  ⟨fun h v hv => (th73 hM hx hH hv).mp (h v hv), fun h v hv => (th73 hM hx hH hv).mpr (h v hv)⟩

/-- `ZF_LANG1:94` (`Th94`): `M |= H → M |= Ex(x, H)`. -/
theorem th94 {M x H : TarskiSet.{u}} (hM : M ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hH : ZF_LANG.isZFFormula H) (h : ZF_MODEL.models M H) :
    ZF_MODEL.models M (ZF_LANG.exForm x H) := by
  refine (th93 hM hx hH).mpr fun v hv => ?_
  obtain ⟨m, hm⟩ := XBOOLE_0.th7 hM
  exact ⟨m, hm, h _ (redef_update hM hv hx hm)⟩

/-- `ZF_LANG1:95` (`Th95`): `M |= H ↔ M |= All(x, y, H)`. -/
theorem th95 {M x y H : TarskiSet.{u}} (hM : M ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) (hH : ZF_LANG.isZFFormula H) :
    ZF_MODEL.models M H ↔ ZF_MODEL.models M (ZF_LANG.allForm2 x y H) :=
  (ZF_MODEL.th23 hM hy hH).symm.trans (ZF_MODEL.th23 hM hx (ZF_LANG.reg_allForm_zf hy hH)).symm

/-- `ZF_LANG1:96` (`Th96`): `M |= H → M |= Ex(x, y, H)`. -/
theorem th96 {M x y H : TarskiSet.{u}} (hM : M ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) (hH : ZF_LANG.isZFFormula H)
    (h : ZF_MODEL.models M H) : ZF_MODEL.models M (ZF_LANG.exForm2 x y H) :=
  th94 hM hx (ZF_LANG.exForm_zf hy hH) (th94 hM hy hH h)

/-- `ZF_LANG1:97` (unlabeled): `M |= H ↔ M |= All(x, y, z, H)`. -/
theorem th97 {M x y z H : TarskiSet.{u}} (hM : M ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) (hz : ZF_LANG.isVariable z)
    (hH : ZF_LANG.isZFFormula H) :
    ZF_MODEL.models M H ↔ ZF_MODEL.models M (ZF_LANG.allForm3 x y z H) :=
  (th95 hM hy hz hH).trans (ZF_MODEL.th23 hM hx (allForm2_zf hy hz hH)).symm

/-- `ZF_LANG1:98` (unlabeled): `M |= H → M |= Ex(x, y, z, H)`. -/
theorem th98 {M x y z H : TarskiSet.{u}} (hM : M ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) (hz : ZF_LANG.isVariable z)
    (hH : ZF_LANG.isZFFormula H) (h : ZF_MODEL.models M H) :
    ZF_MODEL.models M (ZF_LANG.exForm3 x y z H) :=
  th94 hM hx (exForm2_zf hy hz hH) (th96 hM hy hz hH h)

/-- `ZF_LANG1:99` (unlabeled): `(p <=> q) => (p => q)` is satisfied and valid. -/
theorem th99 {M v p q : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm (ZF_LANG.iffForm p q) (ZF_LANG.impForm p q)) ∧
    ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.iffForm p q) (ZF_LANG.impForm p q)) := by
  have h : ∀ u, FUNCT_2.isFunctionOf u ZF_LANG.VAR M →
      ZF_MODEL.satisfies M u (ZF_LANG.impForm (ZF_LANG.iffForm p q) (ZF_LANG.impForm p q)) := fun u hu => by
    rw [ZF_MODEL.th18 hM (ZF_LANG.iffForm_zf hp hq) (ZF_LANG.impForm_zf hp hq) hu,
        ZF_MODEL.th19 hM hp hq hu, ZF_MODEL.th18 hM hp hq hu]
    exact fun hiff => hiff.mp
  exact ⟨h v hv, h⟩

/-- `ZF_LANG1:100` (unlabeled): `(p <=> q) => (q => p)` is satisfied and valid. -/
theorem th100 {M v p q : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm (ZF_LANG.iffForm p q) (ZF_LANG.impForm q p)) ∧
    ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.iffForm p q) (ZF_LANG.impForm q p)) := by
  have h : ∀ u, FUNCT_2.isFunctionOf u ZF_LANG.VAR M →
      ZF_MODEL.satisfies M u (ZF_LANG.impForm (ZF_LANG.iffForm p q) (ZF_LANG.impForm q p)) := fun u hu => by
    rw [ZF_MODEL.th18 hM (ZF_LANG.iffForm_zf hp hq) (ZF_LANG.impForm_zf hq hp) hu,
        ZF_MODEL.th19 hM hp hq hu, ZF_MODEL.th18 hM hq hp hu]
    exact fun hiff => hiff.mpr
  exact ⟨h v hv, h⟩

-- ============================================================================
-- Propositional and First-Order Tautologies (Th101-Th134)
-- ============================================================================

/-- `ZF_LANG1:101` (`Th101`): `M |= (p => q) => ((q => r) => (p => r))`. -/
theorem th101 {M p q r : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q) (hr : ZF_LANG.isZFFormula r) :
    ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.impForm p q)
      (ZF_LANG.impForm (ZF_LANG.impForm q r) (ZF_LANG.impForm p r))) := by
  intro v hv
  rw [ZF_MODEL.th18 hM (ZF_LANG.impForm_zf hp hq) (ZF_LANG.impForm_zf (ZF_LANG.impForm_zf hq hr) (ZF_LANG.impForm_zf hp hr)) hv,
      ZF_MODEL.th18 hM (ZF_LANG.impForm_zf hq hr) (ZF_LANG.impForm_zf hp hr) hv,
      ZF_MODEL.th18 hM hp hq hv, ZF_MODEL.th18 hM hq hr hv, ZF_MODEL.th18 hM hp hr hv]
  exact fun h1 h2 hp' => h2 (h1 hp')

/-- `ZF_LANG1:102` (`Th102`): `M, v |= p => q ∧ M, v |= q => r → M, v |= p => r`. -/
theorem th102 {M v p q r : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q) (hr : ZF_LANG.isZFFormula r)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M)
    (h1 : ZF_MODEL.satisfies M v (ZF_LANG.impForm p q))
    (h2 : ZF_MODEL.satisfies M v (ZF_LANG.impForm q r)) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm p r) := by
  rw [ZF_MODEL.th18 hM hp hq hv] at h1
  rw [ZF_MODEL.th18 hM hq hr hv] at h2
  exact (ZF_MODEL.th18 hM hp hr hv).mpr fun hp' => h2 (h1 hp')

/-- `ZF_LANG1:103` (unlabeled): `M |= p => q ∧ M |= q => r → M |= p => r`. -/
theorem th103 {M p q r : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q) (hr : ZF_LANG.isZFFormula r)
    (h1 : ZF_MODEL.models M (ZF_LANG.impForm p q)) (h2 : ZF_MODEL.models M (ZF_LANG.impForm q r)) :
    ZF_MODEL.models M (ZF_LANG.impForm p r) :=
  fun v hv => th102 hM hp hq hr hv (h1 v hv) (h2 v hv)

/-- `ZF_LANG1:104` (unlabeled): `((p => q) '&' (q => r)) => (p => r)`. -/
theorem th104 {M v p q r : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q) (hr : ZF_LANG.isZFFormula r)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm (ZF_LANG.conjForm (ZF_LANG.impForm p q) (ZF_LANG.impForm q r)) (ZF_LANG.impForm p r)) ∧
    ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.conjForm (ZF_LANG.impForm p q) (ZF_LANG.impForm q r)) (ZF_LANG.impForm p r)) := by
  have h : ∀ u, FUNCT_2.isFunctionOf u ZF_LANG.VAR M →
      ZF_MODEL.satisfies M u (ZF_LANG.impForm (ZF_LANG.conjForm (ZF_LANG.impForm p q) (ZF_LANG.impForm q r)) (ZF_LANG.impForm p r)) := fun u hu => by
    rw [ZF_MODEL.th18 hM (ZF_LANG.reg_conjForm_zf (ZF_LANG.impForm_zf hp hq) (ZF_LANG.impForm_zf hq hr)) (ZF_LANG.impForm_zf hp hr) hu,
        ZF_MODEL.th15 (ZF_LANG.impForm_zf hp hq) (ZF_LANG.impForm_zf hq hr)]
    exact fun ⟨h1, h2⟩ => th102 hM hp hq hr hu h1 h2
  exact ⟨h v hv, h⟩

/-- `ZF_LANG1:105` (unlabeled): `p => (q => p)`. -/
theorem th105 {M v p q : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm p (ZF_LANG.impForm q p)) ∧
    ZF_MODEL.models M (ZF_LANG.impForm p (ZF_LANG.impForm q p)) := by
  have h : ∀ u, FUNCT_2.isFunctionOf u ZF_LANG.VAR M →
      ZF_MODEL.satisfies M u (ZF_LANG.impForm p (ZF_LANG.impForm q p)) := fun u hu => by
    rw [ZF_MODEL.th18 hM hp (ZF_LANG.impForm_zf hq hp) hu, ZF_MODEL.th18 hM hq hp hu]
    exact fun hp' _ => hp'
  exact ⟨h v hv, h⟩

/-- `ZF_LANG1:106` (unlabeled): `(p => (q => r)) => ((p => q) => (p => r))`. -/
theorem th106 {M v p q r : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q) (hr : ZF_LANG.isZFFormula r)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm (ZF_LANG.impForm p (ZF_LANG.impForm q r))
      (ZF_LANG.impForm (ZF_LANG.impForm p q) (ZF_LANG.impForm p r))) ∧
    ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.impForm p (ZF_LANG.impForm q r))
      (ZF_LANG.impForm (ZF_LANG.impForm p q) (ZF_LANG.impForm p r))) := by
  have h : ∀ u, FUNCT_2.isFunctionOf u ZF_LANG.VAR M →
      ZF_MODEL.satisfies M u (ZF_LANG.impForm (ZF_LANG.impForm p (ZF_LANG.impForm q r))
        (ZF_LANG.impForm (ZF_LANG.impForm p q) (ZF_LANG.impForm p r))) := fun u hu => by
    rw [ZF_MODEL.th18 hM (ZF_LANG.impForm_zf hp (ZF_LANG.impForm_zf hq hr))
          (ZF_LANG.impForm_zf (ZF_LANG.impForm_zf hp hq) (ZF_LANG.impForm_zf hp hr)) hu,
        ZF_MODEL.th18 hM hp (ZF_LANG.impForm_zf hq hr) hu,
        ZF_MODEL.th18 hM (ZF_LANG.impForm_zf hp hq) (ZF_LANG.impForm_zf hp hr) hu,
        ZF_MODEL.th18 hM hq hr hu, ZF_MODEL.th18 hM hp hq hu, ZF_MODEL.th18 hM hp hr hu]
    exact fun h1 h2 hp' => h1 hp' (h2 hp')
  exact ⟨h v hv, h⟩

/-- `ZF_LANG1:107` (unlabeled): `(p '&' q) => p`. -/
theorem th107 {M v p q : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm (ZF_LANG.conjForm p q) p) ∧
    ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.conjForm p q) p) := by
  have h : ∀ u, FUNCT_2.isFunctionOf u ZF_LANG.VAR M →
      ZF_MODEL.satisfies M u (ZF_LANG.impForm (ZF_LANG.conjForm p q) p) := fun u hu => by
    rw [ZF_MODEL.th18 hM (ZF_LANG.reg_conjForm_zf hp hq) hp hu, ZF_MODEL.th15 hp hq]
    exact And.left
  exact ⟨h v hv, h⟩

/-- `ZF_LANG1:108` (unlabeled): `(p '&' q) => q`. -/
theorem th108 {M v p q : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm (ZF_LANG.conjForm p q) q) ∧
    ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.conjForm p q) q) := by
  have h : ∀ u, FUNCT_2.isFunctionOf u ZF_LANG.VAR M →
      ZF_MODEL.satisfies M u (ZF_LANG.impForm (ZF_LANG.conjForm p q) q) := fun u hu => by
    rw [ZF_MODEL.th18 hM (ZF_LANG.reg_conjForm_zf hp hq) hq hu, ZF_MODEL.th15 hp hq]
    exact And.right
  exact ⟨h v hv, h⟩

/-- `ZF_LANG1:109` (unlabeled): `(p '&' q) => (q '&' p)`. -/
theorem th109 {M v p q : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm (ZF_LANG.conjForm p q) (ZF_LANG.conjForm q p)) ∧
    ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.conjForm p q) (ZF_LANG.conjForm q p)) := by
  have h : ∀ u, FUNCT_2.isFunctionOf u ZF_LANG.VAR M →
      ZF_MODEL.satisfies M u (ZF_LANG.impForm (ZF_LANG.conjForm p q) (ZF_LANG.conjForm q p)) := fun u hu => by
    rw [ZF_MODEL.th18 hM (ZF_LANG.reg_conjForm_zf hp hq) (ZF_LANG.reg_conjForm_zf hq hp) hu,
        ZF_MODEL.th15 hp hq, ZF_MODEL.th15 hq hp]
    exact fun ⟨h1, h2⟩ => ⟨h2, h1⟩
  exact ⟨h v hv, h⟩

/-- `ZF_LANG1:110` (unlabeled): `p => (p '&' p)`. -/
theorem th110 {M v p : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm p (ZF_LANG.conjForm p p)) ∧
    ZF_MODEL.models M (ZF_LANG.impForm p (ZF_LANG.conjForm p p)) := by
  have h : ∀ u, FUNCT_2.isFunctionOf u ZF_LANG.VAR M →
      ZF_MODEL.satisfies M u (ZF_LANG.impForm p (ZF_LANG.conjForm p p)) := fun u hu => by
    rw [ZF_MODEL.th18 hM hp (ZF_LANG.reg_conjForm_zf hp hp) hu, ZF_MODEL.th15 hp hp]
    exact fun h1 => ⟨h1, h1⟩
  exact ⟨h v hv, h⟩

/-- `ZF_LANG1:111` (unlabeled): `(p => q) => ((p => r) => (p => (q '&' r)))`. -/
theorem th111 {M v p q r : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q) (hr : ZF_LANG.isZFFormula r)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm (ZF_LANG.impForm p q)
      (ZF_LANG.impForm (ZF_LANG.impForm p r) (ZF_LANG.impForm p (ZF_LANG.conjForm q r)))) ∧
    ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.impForm p q)
      (ZF_LANG.impForm (ZF_LANG.impForm p r) (ZF_LANG.impForm p (ZF_LANG.conjForm q r)))) := by
  have h : ∀ u, FUNCT_2.isFunctionOf u ZF_LANG.VAR M →
      ZF_MODEL.satisfies M u (ZF_LANG.impForm (ZF_LANG.impForm p q)
        (ZF_LANG.impForm (ZF_LANG.impForm p r) (ZF_LANG.impForm p (ZF_LANG.conjForm q r)))) := fun u hu => by
    rw [ZF_MODEL.th18 hM (ZF_LANG.impForm_zf hp hq)
          (ZF_LANG.impForm_zf (ZF_LANG.impForm_zf hp hr) (ZF_LANG.impForm_zf hp (ZF_LANG.reg_conjForm_zf hq hr))) hu,
        ZF_MODEL.th18 hM (ZF_LANG.impForm_zf hp hr) (ZF_LANG.impForm_zf hp (ZF_LANG.reg_conjForm_zf hq hr)) hu,
        ZF_MODEL.th18 hM hp hq hu, ZF_MODEL.th18 hM hp hr hu,
        ZF_MODEL.th18 hM hp (ZF_LANG.reg_conjForm_zf hq hr) hu, ZF_MODEL.th15 hq hr]
    exact fun h1 h2 hp' => ⟨h1 hp', h2 hp'⟩
  exact ⟨h v hv, h⟩

/-- `ZF_LANG1:112` (`Th112`): `p => (p 'or' q)`. -/
theorem th112 {M v p q : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm p (ZF_LANG.orForm p q)) ∧
    ZF_MODEL.models M (ZF_LANG.impForm p (ZF_LANG.orForm p q)) := by
  have h : ∀ u, FUNCT_2.isFunctionOf u ZF_LANG.VAR M →
      ZF_MODEL.satisfies M u (ZF_LANG.impForm p (ZF_LANG.orForm p q)) := fun u hu => by
    rw [ZF_MODEL.th18 hM hp (ZF_LANG.orForm_zf hp hq) hu, ZF_MODEL.th17 hM hp hq hu]
    exact Or.inl
  exact ⟨h v hv, h⟩

/-- `ZF_LANG1:113` (unlabeled): `q => (p 'or' q)`. -/
theorem th113 {M v p q : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm q (ZF_LANG.orForm p q)) ∧
    ZF_MODEL.models M (ZF_LANG.impForm q (ZF_LANG.orForm p q)) := by
  have h : ∀ u, FUNCT_2.isFunctionOf u ZF_LANG.VAR M →
      ZF_MODEL.satisfies M u (ZF_LANG.impForm q (ZF_LANG.orForm p q)) := fun u hu => by
    rw [ZF_MODEL.th18 hM hq (ZF_LANG.orForm_zf hp hq) hu, ZF_MODEL.th17 hM hp hq hu]
    exact Or.inr
  exact ⟨h v hv, h⟩

/-- `ZF_LANG1:114` (unlabeled): `(p 'or' q) => (q 'or' p)`. -/
theorem th114 {M v p q : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm (ZF_LANG.orForm p q) (ZF_LANG.orForm q p)) ∧
    ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.orForm p q) (ZF_LANG.orForm q p)) := by
  have h : ∀ u, FUNCT_2.isFunctionOf u ZF_LANG.VAR M →
      ZF_MODEL.satisfies M u (ZF_LANG.impForm (ZF_LANG.orForm p q) (ZF_LANG.orForm q p)) := fun u hu => by
    rw [ZF_MODEL.th18 hM (ZF_LANG.orForm_zf hp hq) (ZF_LANG.orForm_zf hq hp) hu,
        ZF_MODEL.th17 hM hp hq hu, ZF_MODEL.th17 hM hq hp hu]
    exact fun h1 => h1.elim Or.inr Or.inl
  exact ⟨h v hv, h⟩

/-- `ZF_LANG1:115` (unlabeled): `p => (p 'or' p)`. -/
theorem th115 {M v p : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm p (ZF_LANG.orForm p p)) ∧
    ZF_MODEL.models M (ZF_LANG.impForm p (ZF_LANG.orForm p p)) :=
  th112 hM hp hp hv

/-- `ZF_LANG1:116` (unlabeled): `(p => r) => ((q => r) => ((p 'or' q) => r))`. -/
theorem th116 {M v p q r : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q) (hr : ZF_LANG.isZFFormula r)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm (ZF_LANG.impForm p r)
      (ZF_LANG.impForm (ZF_LANG.impForm q r) (ZF_LANG.impForm (ZF_LANG.orForm p q) r))) ∧
    ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.impForm p r)
      (ZF_LANG.impForm (ZF_LANG.impForm q r) (ZF_LANG.impForm (ZF_LANG.orForm p q) r))) := by
  have h : ∀ u, FUNCT_2.isFunctionOf u ZF_LANG.VAR M →
      ZF_MODEL.satisfies M u (ZF_LANG.impForm (ZF_LANG.impForm p r)
        (ZF_LANG.impForm (ZF_LANG.impForm q r) (ZF_LANG.impForm (ZF_LANG.orForm p q) r))) := fun u hu => by
    rw [ZF_MODEL.th18 hM (ZF_LANG.impForm_zf hp hr)
          (ZF_LANG.impForm_zf (ZF_LANG.impForm_zf hq hr) (ZF_LANG.impForm_zf (ZF_LANG.orForm_zf hp hq) hr)) hu,
        ZF_MODEL.th18 hM (ZF_LANG.impForm_zf hq hr) (ZF_LANG.impForm_zf (ZF_LANG.orForm_zf hp hq) hr) hu,
        ZF_MODEL.th18 hM hp hr hu, ZF_MODEL.th18 hM hq hr hu,
        ZF_MODEL.th18 hM (ZF_LANG.orForm_zf hp hq) hr hu, ZF_MODEL.th17 hM hp hq hu]
    exact fun h1 h2 hor => hor.elim h1 h2
  exact ⟨h v hv, h⟩

/-- `ZF_LANG1:117` (unlabeled): `((p => r) '&' (q => r)) => ((p 'or' q) => r)`. -/
theorem th117 {M v p q r : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q) (hr : ZF_LANG.isZFFormula r)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm (ZF_LANG.conjForm (ZF_LANG.impForm p r) (ZF_LANG.impForm q r))
      (ZF_LANG.impForm (ZF_LANG.orForm p q) r)) ∧
    ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.conjForm (ZF_LANG.impForm p r) (ZF_LANG.impForm q r))
      (ZF_LANG.impForm (ZF_LANG.orForm p q) r)) := by
  have h : ∀ u, FUNCT_2.isFunctionOf u ZF_LANG.VAR M →
      ZF_MODEL.satisfies M u (ZF_LANG.impForm (ZF_LANG.conjForm (ZF_LANG.impForm p r) (ZF_LANG.impForm q r))
        (ZF_LANG.impForm (ZF_LANG.orForm p q) r)) := fun u hu => by
    rw [ZF_MODEL.th18 hM (ZF_LANG.reg_conjForm_zf (ZF_LANG.impForm_zf hp hr) (ZF_LANG.impForm_zf hq hr))
          (ZF_LANG.impForm_zf (ZF_LANG.orForm_zf hp hq) hr) hu,
        ZF_MODEL.th15 (ZF_LANG.impForm_zf hp hr) (ZF_LANG.impForm_zf hq hr),
        ZF_MODEL.th18 hM hp hr hu, ZF_MODEL.th18 hM hq hr hu,
        ZF_MODEL.th18 hM (ZF_LANG.orForm_zf hp hq) hr hu, ZF_MODEL.th17 hM hp hq hu]
    exact fun ⟨h1, h2⟩ hor => hor.elim h1 h2
  exact ⟨h v hv, h⟩

/-- `ZF_LANG1:118` (unlabeled): `(p => 'not' q) => (q => 'not' p)`. -/
theorem th118 {M v p q : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm (ZF_LANG.impForm p (ZF_LANG.negForm q))
      (ZF_LANG.impForm q (ZF_LANG.negForm p))) ∧
    ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.impForm p (ZF_LANG.negForm q))
      (ZF_LANG.impForm q (ZF_LANG.negForm p))) := by
  have h : ∀ u, FUNCT_2.isFunctionOf u ZF_LANG.VAR M →
      ZF_MODEL.satisfies M u (ZF_LANG.impForm (ZF_LANG.impForm p (ZF_LANG.negForm q))
        (ZF_LANG.impForm q (ZF_LANG.negForm p))) := fun u hu => by
    rw [ZF_MODEL.th18 hM (ZF_LANG.impForm_zf hp (ZF_LANG.reg_negForm_zf hq))
          (ZF_LANG.impForm_zf hq (ZF_LANG.reg_negForm_zf hp)) hu,
        ZF_MODEL.th18 hM hp (ZF_LANG.reg_negForm_zf hq) hu,
        ZF_MODEL.th18 hM hq (ZF_LANG.reg_negForm_zf hp) hu]
    intro h1 hq'
    exact Classical.byContradiction fun hnp =>
      ((ZF_MODEL.th14 hM hq hu).mp hq') (h1 ((ZF_MODEL.th14 hM hp hu).mpr hnp))
  exact ⟨h v hv, h⟩

/-- `ZF_LANG1:119` (unlabeled): `'not' p => (p => q)`. -/
theorem th119 {M v p q : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm (ZF_LANG.negForm p) (ZF_LANG.impForm p q)) ∧
    ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.negForm p) (ZF_LANG.impForm p q)) := by
  have h : ∀ u, FUNCT_2.isFunctionOf u ZF_LANG.VAR M →
      ZF_MODEL.satisfies M u (ZF_LANG.impForm (ZF_LANG.negForm p) (ZF_LANG.impForm p q)) := fun u hu => by
    rw [ZF_MODEL.th18 hM (ZF_LANG.reg_negForm_zf hp) (ZF_LANG.impForm_zf hp hq) hu,
        ZF_MODEL.th18 hM hp hq hu]
    intro hnp hp'
    exact False.elim (((ZF_MODEL.th14 hM hp hu).mp hp') hnp)
  exact ⟨h v hv, h⟩

/-- `ZF_LANG1:120` (unlabeled): `((p => q) '&' (p => 'not' q)) => 'not' p`. -/
theorem th120 {M v p q : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm (ZF_LANG.conjForm (ZF_LANG.impForm p q) (ZF_LANG.impForm p (ZF_LANG.negForm q)))
      (ZF_LANG.negForm p)) ∧
    ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.conjForm (ZF_LANG.impForm p q) (ZF_LANG.impForm p (ZF_LANG.negForm q)))
      (ZF_LANG.negForm p)) := by
  have h : ∀ u, FUNCT_2.isFunctionOf u ZF_LANG.VAR M →
      ZF_MODEL.satisfies M u (ZF_LANG.impForm (ZF_LANG.conjForm (ZF_LANG.impForm p q) (ZF_LANG.impForm p (ZF_LANG.negForm q)))
        (ZF_LANG.negForm p)) := fun u hu => by
    rw [ZF_MODEL.th18 hM (ZF_LANG.reg_conjForm_zf (ZF_LANG.impForm_zf hp hq) (ZF_LANG.impForm_zf hp (ZF_LANG.reg_negForm_zf hq)))
          (ZF_LANG.reg_negForm_zf hp) hu,
        ZF_MODEL.th15 (ZF_LANG.impForm_zf hp hq) (ZF_LANG.impForm_zf hp (ZF_LANG.reg_negForm_zf hq)),
        ZF_MODEL.th18 hM hp hq hu, ZF_MODEL.th18 hM hp (ZF_LANG.reg_negForm_zf hq) hu]
    intro ⟨h1, h2⟩
    exact Classical.byContradiction fun hnp =>
      have hp' := (ZF_MODEL.th14 hM hp hu).mpr hnp
      ((ZF_MODEL.th14 hM hq hu).mp (h1 hp')) (h2 hp')
  exact ⟨h v hv, h⟩

/-- `ZF_LANG1:121` (unlabeled): modus ponens for validity: `M |= p => q ∧ M |= p → M |= q`. -/
theorem th121 {M p q : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q)
    (h1 : ZF_MODEL.models M (ZF_LANG.impForm p q)) (h2 : ZF_MODEL.models M p) :
    ZF_MODEL.models M q :=
  fun v hv => (ZF_MODEL.th18 hM hp hq hv).mp (h1 v hv) (h2 v hv)

/-- `ZF_LANG1:122` (unlabeled): De Morgan 1: `'not' (p '&' q) => ('not' p 'or' 'not' q)`. -/
theorem th122 {M v p q : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm (ZF_LANG.negForm (ZF_LANG.conjForm p q))
      (ZF_LANG.orForm (ZF_LANG.negForm p) (ZF_LANG.negForm q))) ∧
    ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.negForm (ZF_LANG.conjForm p q))
      (ZF_LANG.orForm (ZF_LANG.negForm p) (ZF_LANG.negForm q))) := by
  have h : ∀ u, FUNCT_2.isFunctionOf u ZF_LANG.VAR M →
      ZF_MODEL.satisfies M u (ZF_LANG.impForm (ZF_LANG.negForm (ZF_LANG.conjForm p q))
        (ZF_LANG.orForm (ZF_LANG.negForm p) (ZF_LANG.negForm q))) := fun u hu => by
    rw [ZF_MODEL.th18 hM (ZF_LANG.reg_negForm_zf (ZF_LANG.reg_conjForm_zf hp hq))
          (ZF_LANG.orForm_zf (ZF_LANG.reg_negForm_zf hp) (ZF_LANG.reg_negForm_zf hq)) hu,
        ZF_MODEL.th17 hM (ZF_LANG.reg_negForm_zf hp) (ZF_LANG.reg_negForm_zf hq) hu]
    intro hnc
    by_cases hnp : ZF_MODEL.satisfies M u (ZF_LANG.negForm p)
    · exact Or.inl hnp
    · right
      refine Classical.byContradiction fun hnq => ?_
      have hc : ZF_MODEL.satisfies M u (ZF_LANG.conjForm p q) :=
        (ZF_MODEL.th15 hp hq).mpr ⟨(ZF_MODEL.th14 hM hp hu).mpr hnp, (ZF_MODEL.th14 hM hq hu).mpr hnq⟩
      exact ((ZF_MODEL.th14 hM (ZF_LANG.reg_conjForm_zf hp hq) hu).mp hc) hnc
  exact ⟨h v hv, h⟩

/-- `ZF_LANG1:123` (unlabeled): De Morgan 2: `('not' p 'or' 'not' q) => 'not' (p '&' q)`. -/
theorem th123 {M v p q : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm (ZF_LANG.orForm (ZF_LANG.negForm p) (ZF_LANG.negForm q))
      (ZF_LANG.negForm (ZF_LANG.conjForm p q))) ∧
    ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.orForm (ZF_LANG.negForm p) (ZF_LANG.negForm q))
      (ZF_LANG.negForm (ZF_LANG.conjForm p q))) := by
  have h : ∀ u, FUNCT_2.isFunctionOf u ZF_LANG.VAR M →
      ZF_MODEL.satisfies M u (ZF_LANG.impForm (ZF_LANG.orForm (ZF_LANG.negForm p) (ZF_LANG.negForm q))
        (ZF_LANG.negForm (ZF_LANG.conjForm p q))) := fun u hu => by
    rw [ZF_MODEL.th18 hM (ZF_LANG.orForm_zf (ZF_LANG.reg_negForm_zf hp) (ZF_LANG.reg_negForm_zf hq))
          (ZF_LANG.reg_negForm_zf (ZF_LANG.reg_conjForm_zf hp hq)) hu,
        ZF_MODEL.th17 hM (ZF_LANG.reg_negForm_zf hp) (ZF_LANG.reg_negForm_zf hq) hu]
    intro hor
    refine Classical.byContradiction fun hn => ?_
    have ⟨hp', hq'⟩ := (ZF_MODEL.th15 hp hq).mp ((ZF_MODEL.th14 hM (ZF_LANG.reg_conjForm_zf hp hq) hu).mpr hn)
    rcases hor with hnp | hnq
    · exact ((ZF_MODEL.th14 hM hp hu).mp hp') hnp
    · exact ((ZF_MODEL.th14 hM hq hu).mp hq') hnq
  exact ⟨h v hv, h⟩

/-- `ZF_LANG1:124` (unlabeled): De Morgan 3: `'not' (p 'or' q) => ('not' p '&' 'not' q)`. -/
theorem th124 {M v p q : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm (ZF_LANG.negForm (ZF_LANG.orForm p q))
      (ZF_LANG.conjForm (ZF_LANG.negForm p) (ZF_LANG.negForm q))) ∧
    ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.negForm (ZF_LANG.orForm p q))
      (ZF_LANG.conjForm (ZF_LANG.negForm p) (ZF_LANG.negForm q))) := by
  have h : ∀ u, FUNCT_2.isFunctionOf u ZF_LANG.VAR M →
      ZF_MODEL.satisfies M u (ZF_LANG.impForm (ZF_LANG.negForm (ZF_LANG.orForm p q))
        (ZF_LANG.conjForm (ZF_LANG.negForm p) (ZF_LANG.negForm q))) := fun u hu => by
    rw [ZF_MODEL.th18 hM (ZF_LANG.reg_negForm_zf (ZF_LANG.orForm_zf hp hq))
          (ZF_LANG.reg_conjForm_zf (ZF_LANG.reg_negForm_zf hp) (ZF_LANG.reg_negForm_zf hq)) hu,
        ZF_MODEL.th15 (ZF_LANG.reg_negForm_zf hp) (ZF_LANG.reg_negForm_zf hq)]
    intro hno
    refine ⟨Classical.byContradiction fun hnp => ?_, Classical.byContradiction fun hnq => ?_⟩
    · exact ((ZF_MODEL.th14 hM (ZF_LANG.orForm_zf hp hq) hu).mp
        ((ZF_MODEL.th17 hM hp hq hu).mpr (Or.inl ((ZF_MODEL.th14 hM hp hu).mpr hnp)))) hno
    · exact ((ZF_MODEL.th14 hM (ZF_LANG.orForm_zf hp hq) hu).mp
        ((ZF_MODEL.th17 hM hp hq hu).mpr (Or.inr ((ZF_MODEL.th14 hM hq hu).mpr hnq)))) hno
  exact ⟨h v hv, h⟩

/-- `ZF_LANG1:125` (unlabeled): De Morgan 4: `('not' p '&' 'not' q) => 'not' (p 'or' q)`. -/
theorem th125 {M v p q : TarskiSet.{u}} (hM : M ≠ ∅)
    (hp : ZF_LANG.isZFFormula p) (hq : ZF_LANG.isZFFormula q)
    (hv : FUNCT_2.isFunctionOf v ZF_LANG.VAR M) :
    ZF_MODEL.satisfies M v (ZF_LANG.impForm (ZF_LANG.conjForm (ZF_LANG.negForm p) (ZF_LANG.negForm q))
      (ZF_LANG.negForm (ZF_LANG.orForm p q))) ∧
    ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.conjForm (ZF_LANG.negForm p) (ZF_LANG.negForm q))
      (ZF_LANG.negForm (ZF_LANG.orForm p q))) := by
  have h : ∀ u, FUNCT_2.isFunctionOf u ZF_LANG.VAR M →
      ZF_MODEL.satisfies M u (ZF_LANG.impForm (ZF_LANG.conjForm (ZF_LANG.negForm p) (ZF_LANG.negForm q))
        (ZF_LANG.negForm (ZF_LANG.orForm p q))) := fun u hu => by
    rw [ZF_MODEL.th18 hM (ZF_LANG.reg_conjForm_zf (ZF_LANG.reg_negForm_zf hp) (ZF_LANG.reg_negForm_zf hq))
          (ZF_LANG.reg_negForm_zf (ZF_LANG.orForm_zf hp hq)) hu,
        ZF_MODEL.th15 (ZF_LANG.reg_negForm_zf hp) (ZF_LANG.reg_negForm_zf hq)]
    intro ⟨hnp, hnq⟩
    refine Classical.byContradiction fun hno => ?_
    rcases (ZF_MODEL.th17 hM hp hq hu).mp ((ZF_MODEL.th14 hM (ZF_LANG.orForm_zf hp hq) hu).mpr hno) with hp' | hq'
    · exact ((ZF_MODEL.th14 hM hp hu).mp hp') hnp
    · exact ((ZF_MODEL.th14 hM hq hu).mp hq') hnq
  exact ⟨h v hv, h⟩

/-- `ZF_LANG1:126` (unlabeled): `M |= All(x, H) => H`. -/
theorem th126 {M x H : TarskiSet.{u}} (hM : M ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hH : ZF_LANG.isZFFormula H) :
    ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.allForm x H) H) := fun v hv => by
  rw [ZF_MODEL.th18 hM (ZF_LANG.reg_allForm_zf hx hH) hH hv, ZF_MODEL.th16 hM hx hH hv]
  exact fun hall => hall v hv (fun _ _ hne => False.elim (hne rfl))

/-- `ZF_LANG1:127` (unlabeled): `M |= H => Ex(x, H)`. -/
theorem th127 {M x H : TarskiSet.{u}} (hM : M ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hH : ZF_LANG.isZFFormula H) :
    ZF_MODEL.models M (ZF_LANG.impForm H (ZF_LANG.exForm x H)) := fun v hv => by
  rw [ZF_MODEL.th18 hM hH (ZF_LANG.exForm_zf hx hH) hv, ZF_MODEL.th20 hM hx hH hv]
  exact fun h => ⟨v, hv, fun _ _ hne => False.elim (hne rfl), h⟩

/-- `ZF_LANG1:128` (`Th128`): `x ∉ Free H1 → M |= All(x, H1 => H2) => (H1 => All(x, H2))`. -/
theorem th128 {M x H1 H2 : TarskiSet.{u}} (hM : M ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hH1 : ZF_LANG.isZFFormula H1) (hH2 : ZF_LANG.isZFFormula H2)
    (hxf : x ∉ ZF_MODEL.Free H1) :
    ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.allForm x (ZF_LANG.impForm H1 H2))
      (ZF_LANG.impForm H1 (ZF_LANG.allForm x H2))) := fun v hv => by
  rw [ZF_MODEL.th18 hM (ZF_LANG.reg_allForm_zf hx (ZF_LANG.impForm_zf hH1 hH2))
        (ZF_LANG.impForm_zf hH1 (ZF_LANG.reg_allForm_zf hx hH2)) hv,
      ZF_MODEL.th18 hM hH1 (ZF_LANG.reg_allForm_zf hx hH2) hv,
      th71 hM hx (ZF_LANG.impForm_zf hH1 hH2) hv, th71 hM hx hH2 hv]
  intro hall h1 m hm
  have h1' : ZF_MODEL.satisfies M (FUNCT_7.update v x m) H1 :=
    (th71 hM hx hH1 hv).mp (ZFMODEL1.th10 hM hx hH1 hv hxf h1) m hm
  exact (ZF_MODEL.th18 hM hH1 hH2 (redef_update hM hv hx hm)).mp (hall m hm) h1'

/-- `ZF_LANG1:129` (unlabeled): `x ∉ Free H1 ∧ M |= H1 => H2 → M |= H1 => All(x, H2)`. -/
theorem th129 {M x H1 H2 : TarskiSet.{u}} (hM : M ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hH1 : ZF_LANG.isZFFormula H1) (hH2 : ZF_LANG.isZFFormula H2)
    (hxf : x ∉ ZF_MODEL.Free H1) (hmod : ZF_MODEL.models M (ZF_LANG.impForm H1 H2)) :
    ZF_MODEL.models M (ZF_LANG.impForm H1 (ZF_LANG.allForm x H2)) :=
  th121 hM (ZF_LANG.reg_allForm_zf hx (ZF_LANG.impForm_zf hH1 hH2))
    (ZF_LANG.impForm_zf hH1 (ZF_LANG.reg_allForm_zf hx hH2))
    (th128 hM hx hH1 hH2 hxf) ((ZF_MODEL.th23 hM hx (ZF_LANG.impForm_zf hH1 hH2)).mpr hmod)

/-- `ZF_LANG1:130` (`Th130`): `x ∉ Free H2 → M |= All(x, H1 => H2) => (Ex(x, H1) => H2)`. -/
theorem th130 {M x H1 H2 : TarskiSet.{u}} (hM : M ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hH1 : ZF_LANG.isZFFormula H1) (hH2 : ZF_LANG.isZFFormula H2)
    (hxf : x ∉ ZF_MODEL.Free H2) :
    ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.allForm x (ZF_LANG.impForm H1 H2))
      (ZF_LANG.impForm (ZF_LANG.exForm x H1) H2)) := fun v hv => by
  rw [ZF_MODEL.th18 hM (ZF_LANG.reg_allForm_zf hx (ZF_LANG.impForm_zf hH1 hH2))
        (ZF_LANG.impForm_zf (ZF_LANG.exForm_zf hx hH1) hH2) hv,
      ZF_MODEL.th18 hM (ZF_LANG.exForm_zf hx hH1) hH2 hv,
      th71 hM hx (ZF_LANG.impForm_zf hH1 hH2) hv, th73 hM hx hH1 hv]
  rintro hall ⟨m, hm, h1⟩
  have h2m := (ZF_MODEL.th18 hM hH1 hH2 (redef_update hM hv hx hm)).mp (hall m hm) h1
  have ⟨hvfun, _, _⟩ := isFunctionOf_parts hM hv
  exact ZFMODEL1.th13 hM hH2 (redef_update hM hv hx hm) hv
    (fun y _ hne => by
      have hyx : y = x := Classical.byContradiction fun h => hne (FUNCT_7.th32 hvfun (fun h' => h h'.symm))
      exact hyx ▸ hxf) h2m

/-- `ZF_LANG1:131` (unlabeled): `x ∉ Free H2 ∧ M |= H1 => H2 → M |= Ex(x, H1) => H2`. -/
theorem th131 {M x H1 H2 : TarskiSet.{u}} (hM : M ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hH1 : ZF_LANG.isZFFormula H1) (hH2 : ZF_LANG.isZFFormula H2)
    (hxf : x ∉ ZF_MODEL.Free H2) (hmod : ZF_MODEL.models M (ZF_LANG.impForm H1 H2)) :
    ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.exForm x H1) H2) :=
  th121 hM (ZF_LANG.reg_allForm_zf hx (ZF_LANG.impForm_zf hH1 hH2))
    (ZF_LANG.impForm_zf (ZF_LANG.exForm_zf hx hH1) hH2)
    (th130 hM hx hH1 hH2 hxf) ((ZF_MODEL.th23 hM hx (ZF_LANG.impForm_zf hH1 hH2)).mpr hmod)

/-- `ZF_LANG1:132` (unlabeled): `M |= H1 => All(x, H2) → M |= H1 => H2`. -/
theorem th132 {M x H1 H2 : TarskiSet.{u}} (hM : M ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hH1 : ZF_LANG.isZFFormula H1) (hH2 : ZF_LANG.isZFFormula H2)
    (hmod : ZF_MODEL.models M (ZF_LANG.impForm H1 (ZF_LANG.allForm x H2))) :
    ZF_MODEL.models M (ZF_LANG.impForm H1 H2) :=
  th103 hM hH1 (ZF_LANG.reg_allForm_zf hx hH2) hH2 hmod (th126 hM hx hH2)

/-- `ZF_LANG1:133` (unlabeled): `M |= Ex(x, H1) => H2 → M |= H1 => H2`. -/
theorem th133 {M x H1 H2 : TarskiSet.{u}} (hM : M ≠ ∅)
    (hx : ZF_LANG.isVariable x) (hH1 : ZF_LANG.isZFFormula H1) (hH2 : ZF_LANG.isZFFormula H2)
    (hmod : ZF_MODEL.models M (ZF_LANG.impForm (ZF_LANG.exForm x H1) H2)) :
    ZF_MODEL.models M (ZF_LANG.impForm H1 H2) :=
  th103 hM hH1 (ZF_LANG.exForm_zf hx hH1) hH2 (th127 hM hx hH1) hmod

/-- `ZF_LANG1:134` (unlabeled): `WFF ⊆ bool [:NAT, NAT:]`. -/
theorem th134 : (ZF_LANG.WFF : TarskiSet.{u}) ⊆ ZFMISC_1.bool (ZFMISC_1.product ORDINAL1.omega ORDINAL1.omega) := by
  intro F hFw
  have hF := ZF_LANG.th4.mpr hFw
  refine (ZFMISC_1.def1 _ _).mpr fun p hp => ?_
  obtain ⟨a, b, rfl⟩ := hF.1.1.1.1 p hp
  have ha : a ∈ ORDINAL1.omega := FINSEQ_1.dom_subset_NAT hF.1.1 a ((RELAT_1.dom_iff F a).mpr ⟨b, hp⟩)
  have hb : b ∈ ORDINAL1.omega := hF.1.2 b ((RELAT_1.rng_iff F b).mpr ⟨a, hp⟩)
  exact (ZFMISC_1.def2 _ _ _).mpr ⟨a, b, ha, hb, rfl⟩

-- ============================================================================
-- variables_in H (Def2, Th135-Th151, Redef)
-- ============================================================================

noncomputable abbrev symbols04 : TarskiSet.{u} :=
  ENUMSET1.enumset5 ZF_LANG.num0 ZF_LANG.num1 ZF_LANG.num2 ZF_LANG.num3 ZF_LANG.num4

/-- `ZF_LANG1:def 2` (`Def2`): `variables_in H = rng H \ {0, 1, 2, 3, 4}`. -/
noncomputable def variablesIn (H : TarskiSet.{u}) : TarskiSet.{u} :=
  XBOOLE_0.sdiffSet (RELAT_1.rng H) symbols04

/-- `ZF_LANG1:135` (`Th135`): `x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 3 ∧ x ≠ 4`. -/
theorem th135 {x : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) :
    x ≠ ZF_LANG.num0 ∧ x ≠ ZF_LANG.num1 ∧ x ≠ ZF_LANG.num2 ∧ x ≠ ZF_LANG.num3 ∧ x ≠ ZF_LANG.num4 := by
  have ⟨hxN, h5x⟩ := ZF_LANG.mem_VAR.mp hx
  have hsub : (ZF_LANG.num5 : TarskiSet.{u}) ⊆ x := (NAT_1.th39 ZF_LANG.num5_isNat hxN).mp h5x
  have h45 : (ZF_LANG.num4 : TarskiSet.{u}) ∈ ZF_LANG.num5 := ORDINAL1.th6 ZF_LANG.num4
  have h35 : (ZF_LANG.num3 : TarskiSet.{u}) ∈ ZF_LANG.num5 :=
    ord_trans (ORDINAL1.natural_isOrdinal ZF_LANG.num5_isNat) (ORDINAL1.th6 ZF_LANG.num3) h45
  have h25 : (ZF_LANG.num2 : TarskiSet.{u}) ∈ ZF_LANG.num5 :=
    ord_trans (ORDINAL1.natural_isOrdinal ZF_LANG.num5_isNat) (ORDINAL1.th6 ZF_LANG.num2) h35
  have h15 : (ZF_LANG.num1 : TarskiSet.{u}) ∈ ZF_LANG.num5 :=
    ord_trans (ORDINAL1.natural_isOrdinal ZF_LANG.num5_isNat) (ORDINAL1.th6 ZF_LANG.num1) h25
  have h05 : (ZF_LANG.num0 : TarskiSet.{u}) ∈ ZF_LANG.num5 :=
    ord_trans (ORDINAL1.natural_isOrdinal ZF_LANG.num5_isNat) num0_in_1 h15
  exact ⟨(ord_lt_ne (hsub _ h05)).symm, (ord_lt_ne (hsub _ h15)).symm, (ord_lt_ne (hsub _ h25)).symm,
         (ord_lt_ne (hsub _ h35)).symm, (ord_lt_ne (hsub _ h45)).symm⟩

/-- `ZF_LANG1:136` (`Th136`): `x ∉ {0, 1, 2, 3, 4}`. -/
theorem th136 {x : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) : x ∉ symbols04 := by
  rw [symbols04, ENUMSET1.def3]
  have ⟨h0, h1, h2, h3, h4⟩ := th135 hx
  rintro (rfl | rfl | rfl | rfl | rfl) <;> first | exact h0 rfl | exact h1 rfl | exact h2 rfl | exact h3 rfl | exact h4 rfl

/-- `ZF_LANG1:137` (`Th137`): `a ∈ variables_in H → a ∉ {0, 1, 2, 3, 4}`. -/
theorem th137 {a H : TarskiSet.{u}} (ha : a ∈ variablesIn H) :
    a ≠ ZF_LANG.num0 ∧ a ≠ ZF_LANG.num1 ∧ a ≠ ZF_LANG.num2 ∧ a ≠ ZF_LANG.num3 ∧ a ≠ ZF_LANG.num4 := by
  have hnot := ((XBOOLE_0.sdiffSet_iff _ _ _).mp ha).2
  rw [symbols04, ENUMSET1.def3] at hnot
  exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr (Or.inl h)),
         fun h => hnot (Or.inr (Or.inr (Or.inl h))),
         fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h)))),
         fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩

private theorem rng_singleton (a : TarskiSet.{u}) :
    RELAT_1.rng (FINSEQ_1.singletonSeq a) = TARSKI.singleton a := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence a
  apply TARSKI.th1; intro z
  rw [FUNCT_1.def3 hs.1.2, TARSKI.def1]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hkN : ORDINAL1.isNatural k := (ORDINAL1.def12 k).mpr (FINSEQ_1.dom_subset_NAT hs k hk)
    rw [(FINSEQ_1.def8 a).1] at hk
    have ⟨h1, h2⟩ := (FINSEQ_1.th1 hkN).mp hk
    have hk1 : k = FUNCT_3.one := XXREAL_0.th1 (XXREAL_0.real_isExtReal (nat_isReal hkN))
      (XXREAL_0.real_isExtReal (nat_isReal ZF_LANG.num1_isNat)) h2 h1
    subst hk1; exact (FINSEQ_1.def8 a).2
  · intro hz; rw [hz]
    refine ⟨FUNCT_3.one, ?_, (FINSEQ_1.def8 a).2.symm⟩
    rw [(FINSEQ_1.def8 a).1]
    exact (FINSEQ_1.th1 ZF_LANG.num1_isNat).mpr ⟨XXREAL_0.le_refl (XXREAL_0.real_isExtReal (nat_isReal ZF_LANG.num1_isNat)),
      XXREAL_0.le_refl (XXREAL_0.real_isExtReal (nat_isReal ZF_LANG.num1_isNat))⟩

private theorem variablesIn_concat {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) :
    variablesIn (p ^ᶠ q) = XBOOLE_0.unionSet (variablesIn p) (variablesIn q) := by
  unfold variablesIn
  rw [FINSEQ_1.th31 hp hq]
  apply TARSKI.th1; intro z
  simp only [XBOOLE_0.sdiffSet_iff, XBOOLE_0.unionSet_iff, XBOOLE_0.def3]
  exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h => Or.inl ⟨h, h2⟩) (fun h => Or.inr ⟨h, h2⟩),
         fun h => h.elim (fun ⟨h1, h2⟩ => ⟨Or.inl h1, h2⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩

private theorem variablesIn_singleton_sym {c : TarskiSet.{u}} (hc : c ∈ symbols04) :
    variablesIn (FINSEQ_1.singletonSeq c) = ∅ := by
  unfold variablesIn; rw [rng_singleton]
  apply TARSKI.th1; intro z
  rw [XBOOLE_0.sdiffSet_iff, TARSKI.def1, XBOOLE_0.empty_iff]
  exact ⟨fun ⟨rfl, hn⟩ => hn hc, False.elim⟩

private theorem variablesIn_singleton_var {x : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) :
    variablesIn (FINSEQ_1.singletonSeq x) = TARSKI.singleton x := by
  unfold variablesIn; rw [rng_singleton]
  apply TARSKI.th1; intro z
  rw [XBOOLE_0.sdiffSet_iff, TARSKI.def1]
  exact ⟨And.left, fun h => by subst h; exact ⟨rfl, th136 hx⟩⟩

/-- `ZF_LANG1:138` (`Th138`): `variables_in (x '=' y) = {x, y}`. -/
theorem th138 {x y : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    variablesIn (ZF_LANG.eqForm x y) = TARSKI.upair x y := by
  unfold ZF_LANG.eqForm
  rw [variablesIn_concat (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _)) (FINSEQ_1.singletonSeq_isFinSequence _),
      variablesIn_concat (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _),
      variablesIn_singleton_sym ((ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inl rfl)),
      variablesIn_singleton_var hx, variablesIn_singleton_var hy]
  apply TARSKI.th1; intro z
  simp only [XBOOLE_0.unionSet_iff, XBOOLE_0.empty_iff, false_or, TARSKI.def1, TARSKI.def2]

/-- `ZF_LANG1:139` (`Th139`): `variables_in (x 'in' y) = {x, y}`. -/
theorem th139 {x y : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    variablesIn (ZF_LANG.inForm x y) = TARSKI.upair x y := by
  unfold ZF_LANG.inForm
  rw [variablesIn_concat (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _)) (FINSEQ_1.singletonSeq_isFinSequence _),
      variablesIn_concat (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _),
      variablesIn_singleton_sym ((ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inl rfl))),
      variablesIn_singleton_var hx, variablesIn_singleton_var hy]
  apply TARSKI.th1; intro z
  simp only [XBOOLE_0.unionSet_iff, XBOOLE_0.empty_iff, false_or, TARSKI.def1, TARSKI.def2]

/-- `ZF_LANG1:140` (`Th140`): `variables_in ('not' H) = variables_in H`. -/
theorem th140 {H : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H) :
    variablesIn (ZF_LANG.negForm H) = variablesIn H := by
  unfold ZF_LANG.negForm
  rw [variablesIn_concat (FINSEQ_1.singletonSeq_isFinSequence _) hH.1.1,
      variablesIn_singleton_sym ((ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inl rfl))))]
  apply TARSKI.th1; intro z
  simp only [XBOOLE_0.unionSet_iff, XBOOLE_0.empty_iff, false_or]

/-- `ZF_LANG1:141` (`Th141`): `variables_in (H1 '&' H2) = variables_in H1 ∪ variables_in H2`. -/
theorem th141 {H1 H2 : TarskiSet.{u}} (hH1 : ZF_LANG.isZFFormula H1) (hH2 : ZF_LANG.isZFFormula H2) :
    variablesIn (ZF_LANG.conjForm H1 H2) = XBOOLE_0.unionSet (variablesIn H1) (variablesIn H2) := by
  unfold ZF_LANG.conjForm
  rw [variablesIn_concat (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _) hH1.1.1) hH2.1.1,
      variablesIn_concat (FINSEQ_1.singletonSeq_isFinSequence _) hH1.1.1,
      variablesIn_singleton_sym ((ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]
  apply TARSKI.th1; intro z
  simp only [XBOOLE_0.unionSet_iff, XBOOLE_0.empty_iff, false_or]

/-- `ZF_LANG1:142` (`Th142`): `variables_in All(x, H) = variables_in H ∪ {x}`. -/
theorem th142 {x H : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hH : ZF_LANG.isZFFormula H) :
    variablesIn (ZF_LANG.allForm x H) = XBOOLE_0.unionSet (variablesIn H) (TARSKI.singleton x) := by
  unfold ZF_LANG.allForm
  rw [variablesIn_concat (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _)) hH.1.1,
      variablesIn_concat (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _),
      variablesIn_singleton_sym ((ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
      variablesIn_singleton_var hx]
  apply TARSKI.th1; intro z
  simp only [XBOOLE_0.unionSet_iff, XBOOLE_0.empty_iff, false_or]
  exact ⟨Or.symm, Or.symm⟩

/-- `ZF_LANG1:143` (unlabeled): `variables_in (H1 'or' H2) = variables_in H1 ∪ variables_in H2`. -/
theorem th143 {H1 H2 : TarskiSet.{u}} (hH1 : ZF_LANG.isZFFormula H1) (hH2 : ZF_LANG.isZFFormula H2) :
    variablesIn (ZF_LANG.orForm H1 H2) = XBOOLE_0.unionSet (variablesIn H1) (variablesIn H2) := by
  unfold ZF_LANG.orForm
  rw [th140 (ZF_LANG.reg_conjForm_zf (ZF_LANG.reg_negForm_zf hH1) (ZF_LANG.reg_negForm_zf hH2)),
      th141 (ZF_LANG.reg_negForm_zf hH1) (ZF_LANG.reg_negForm_zf hH2), th140 hH1, th140 hH2]

/-- `ZF_LANG1:144` (`Th144`): `variables_in (H1 => H2) = variables_in H1 ∪ variables_in H2`. -/
theorem th144 {H1 H2 : TarskiSet.{u}} (hH1 : ZF_LANG.isZFFormula H1) (hH2 : ZF_LANG.isZFFormula H2) :
    variablesIn (ZF_LANG.impForm H1 H2) = XBOOLE_0.unionSet (variablesIn H1) (variablesIn H2) := by
  unfold ZF_LANG.impForm
  rw [th140 (ZF_LANG.reg_conjForm_zf hH1 (ZF_LANG.reg_negForm_zf hH2)),
      th141 hH1 (ZF_LANG.reg_negForm_zf hH2), th140 hH2]

/-- `ZF_LANG1:145` (unlabeled): `variables_in (H1 <=> H2) = variables_in H1 ∪ variables_in H2`. -/
theorem th145 {H1 H2 : TarskiSet.{u}} (hH1 : ZF_LANG.isZFFormula H1) (hH2 : ZF_LANG.isZFFormula H2) :
    variablesIn (ZF_LANG.iffForm H1 H2) = XBOOLE_0.unionSet (variablesIn H1) (variablesIn H2) := by
  unfold ZF_LANG.iffForm
  rw [th141 (ZF_LANG.impForm_zf hH1 hH2) (ZF_LANG.impForm_zf hH2 hH1), th144 hH1 hH2, th144 hH2 hH1]
  apply TARSKI.th1; intro z
  simp only [XBOOLE_0.unionSet_iff]
  exact ⟨fun h => by rcases h with (h | h) | (h | h); exact Or.inl h; exact Or.inr h; exact Or.inr h; exact Or.inl h,
         fun h => Or.inl h⟩

/-- `ZF_LANG1:146` (`Th146`): `variables_in Ex(x, H) = variables_in H ∪ {x}`. -/
theorem th146 {x H : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hH : ZF_LANG.isZFFormula H) :
    variablesIn (ZF_LANG.exForm x H) = XBOOLE_0.unionSet (variablesIn H) (TARSKI.singleton x) := by
  unfold ZF_LANG.exForm
  rw [th140 (ZF_LANG.reg_allForm_zf hx (ZF_LANG.reg_negForm_zf hH)), th142 hx (ZF_LANG.reg_negForm_zf hH), th140 hH]

/-- `ZF_LANG1:147` (`Th147`): `variables_in All(x, y, H) = variables_in H ∪ {x, y}`. -/
theorem th147 {x y H : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y)
    (hH : ZF_LANG.isZFFormula H) :
    variablesIn (ZF_LANG.allForm2 x y H) = XBOOLE_0.unionSet (variablesIn H) (TARSKI.upair x y) := by
  unfold ZF_LANG.allForm2
  rw [th142 hx (ZF_LANG.reg_allForm_zf hy hH), th142 hy hH]
  apply TARSKI.th1; intro z
  simp only [XBOOLE_0.unionSet_iff, TARSKI.def1, TARSKI.def2]
  exact ⟨fun h => by rcases h with (h | rfl) | rfl; exact Or.inl h; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl),
         fun h => by rcases h with h | (rfl | rfl); exact Or.inl (Or.inl h); exact Or.inr rfl; exact Or.inl (Or.inr rfl)⟩

/-- `ZF_LANG1:148` (`Th148`): `variables_in Ex(x, y, H) = variables_in H ∪ {x, y}`. -/
theorem th148 {x y H : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y)
    (hH : ZF_LANG.isZFFormula H) :
    variablesIn (ZF_LANG.exForm2 x y H) = XBOOLE_0.unionSet (variablesIn H) (TARSKI.upair x y) := by
  unfold ZF_LANG.exForm2
  rw [th146 hx (ZF_LANG.exForm_zf hy hH), th146 hy hH]
  apply TARSKI.th1; intro z
  simp only [XBOOLE_0.unionSet_iff, TARSKI.def1, TARSKI.def2]
  exact ⟨fun h => by rcases h with (h | rfl) | rfl; exact Or.inl h; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl),
         fun h => by rcases h with h | (rfl | rfl); exact Or.inl (Or.inl h); exact Or.inr rfl; exact Or.inl (Or.inr rfl)⟩

/-- `ZF_LANG1:149` (unlabeled): `variables_in All(x, y, z, H) = variables_in H ∪ {x, y, z}`. -/
theorem th149 {x y z H : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y)
    (hz : ZF_LANG.isVariable z) (hH : ZF_LANG.isZFFormula H) :
    variablesIn (ZF_LANG.allForm3 x y z H) = XBOOLE_0.unionSet (variablesIn H) (ENUMSET1.enumset3 x y z) := by
  unfold ZF_LANG.allForm3
  rw [th142 hx (allForm2_zf hy hz hH), th147 hy hz hH]
  apply TARSKI.th1; intro w
  simp only [XBOOLE_0.unionSet_iff, TARSKI.def1, TARSKI.def2, ENUMSET1.def1]
  exact ⟨fun h => by rcases h with (h | (rfl | rfl)) | rfl; exact Or.inl h; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl)); exact Or.inr (Or.inl rfl),
         fun h => by rcases h with h | (rfl | rfl | rfl); exact Or.inl (Or.inl h); exact Or.inr rfl; exact Or.inl (Or.inr (Or.inl rfl)); exact Or.inl (Or.inr (Or.inr rfl))⟩

/-- `ZF_LANG1:150` (unlabeled): `variables_in Ex(x, y, z, H) = variables_in H ∪ {x, y, z}`. -/
theorem th150 {x y z H : TarskiSet.{u}} (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y)
    (hz : ZF_LANG.isVariable z) (hH : ZF_LANG.isZFFormula H) :
    variablesIn (ZF_LANG.exForm3 x y z H) = XBOOLE_0.unionSet (variablesIn H) (ENUMSET1.enumset3 x y z) := by
  unfold ZF_LANG.exForm3
  rw [th146 hx (exForm2_zf hy hz hH), th148 hy hz hH]
  apply TARSKI.th1; intro w
  simp only [XBOOLE_0.unionSet_iff, TARSKI.def1, TARSKI.def2, ENUMSET1.def1]
  exact ⟨fun h => by rcases h with (h | (rfl | rfl)) | rfl; exact Or.inl h; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl)); exact Or.inr (Or.inl rfl),
         fun h => by rcases h with h | (rfl | rfl | rfl); exact Or.inl (Or.inl h); exact Or.inr rfl; exact Or.inl (Or.inr (Or.inl rfl)); exact Or.inl (Or.inr (Or.inr rfl))⟩

/-- `ZF_LANG1:151` (unlabeled): `Free H ⊆ variables_in H`. -/
theorem th151 {H : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H) :
    ZF_MODEL.Free H ⊆ variablesIn H := by
  refine sch_ZFInduction (fun F => ZF_MODEL.Free F ⊆ variablesIn F) ?_ ?_ ?_ ?_ H hH
  · intro x1 x2 hx1 hx2
    rw [th58 hx1 hx2, th138 hx1 hx2, th59 hx1 hx2, th139 hx1 hx2]
    exact ⟨fun _ h => h, fun _ h => h⟩
  · intro F hF hIH; rw [th60 hF, th140 hF]; exact hIH
  · intro F1 F2 hF1 hF2 hIH1 hIH2 z hz
    rw [th61 hF1 hF2] at hz; rw [th141 hF1 hF2]
    rcases (XBOOLE_0.unionSet_iff _ _ _).mp hz with h | h
    · exact (XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inl (hIH1 z h))
    · exact (XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inr (hIH2 z h))
  · intro F x hF hx hIH z hz
    rw [th62 hx hF] at hz; rw [th142 hx hF]
    exact (XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inl (hIH z ((XBOOLE_0.sdiffSet_iff _ _ _).mp hz).1))

/-- `ZF_LANG1` redefinition: `variables_in H` is a non-empty `Subset of VAR`. -/
theorem redef_variablesIn {H : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H) :
    variablesIn H ≠ ∅ ∧ variablesIn H ⊆ ZF_LANG.VAR := by
  refine sch_ZFInduction (fun F => variablesIn F ≠ ∅ ∧ variablesIn F ⊆ ZF_LANG.VAR) ?_ ?_ ?_ ?_ H hH
  · intro x1 x2 hx1 hx2
    have hne : TARSKI.upair x1 x2 ≠ ∅ := fun h0 =>
      (XBOOLE_0.empty_iff x1).mp (h0 ▸ (TARSKI.def2 x1 x2 x1).mpr (Or.inl rfl))
    have hsub : TARSKI.upair x1 x2 ⊆ ZF_LANG.VAR := fun z hz => by
      rcases (TARSKI.def2 _ _ _).mp hz with rfl | rfl <;> assumption
    rw [th138 hx1 hx2, th139 hx1 hx2]; exact ⟨⟨hne, hsub⟩, ⟨hne, hsub⟩⟩
  · intro F hF hIH; rw [th140 hF]; exact hIH
  · intro F1 F2 hF1 hF2 hIH1 hIH2
    rw [th141 hF1 hF2]
    refine ⟨fun h0 => hIH1.1 (TARSKI.th1 fun z => ⟨fun hz => False.elim ((XBOOLE_0.empty_iff z).mp (h0 ▸ (XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inl hz))), fun hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩),
            fun z hz => by rcases (XBOOLE_0.unionSet_iff _ _ _).mp hz with h | h; exact hIH1.2 z h; exact hIH2.2 z h⟩
  · intro F x hF hx hIH
    rw [th142 hx hF]
    refine ⟨fun h0 => (XBOOLE_0.empty_iff x).mp (h0 ▸ (XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))),
            fun z hz => by rcases (XBOOLE_0.unionSet_iff _ _ _).mp hz with h | h; exact hIH.2 z h; rw [(TARSKI.def1 _ _).mp h]; exact hx⟩

-- ============================================================================
-- Variable Replacement H/(x, y) (Def3, Th152-Th187, Redef)
-- ============================================================================

theorem substVar_exists (H x y : TarskiSet.{u}) :
    ∃ f : TarskiSet.{u}, FUNCT_1.isFunction f ∧ RELAT_1.dom f = RELAT_1.dom H ∧
      ∀ a, a ∈ RELAT_1.dom H →
        (FUNCT_1.apply H a = x → FUNCT_1.apply f a = y) ∧
        (FUNCT_1.apply H a ≠ x → FUNCT_1.apply f a = FUNCT_1.apply H a) := by
  let val : TarskiSet.{u} → TarskiSet.{u} := fun a => if FUNCT_1.apply H a = x then y else FUNCT_1.apply H a
  obtain ⟨f, hfun, hdom, happ⟩ := FUNCT_1.sch_Lambda (RELAT_1.dom H) val
  refine ⟨f, hfun, hdom, fun a ha => ?_⟩
  rw [happ a ha]; simp only [val]
  exact ⟨fun h => by rw [ite_eq_left h], fun h => by rw [ite_eq_right h]⟩

/-- `ZF_LANG1:def 3` (`Def3`): variable replacement `H/(x, y)`. -/
noncomputable def substVar (H x y : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (substVar_exists H x y)

theorem def3 (H x y : TarskiSet.{u}) :
    FUNCT_1.isFunction (substVar H x y) ∧ RELAT_1.dom (substVar H x y) = RELAT_1.dom H ∧
    ∀ a, a ∈ RELAT_1.dom H →
      (FUNCT_1.apply H a = x → FUNCT_1.apply (substVar H x y) a = y) ∧
      (FUNCT_1.apply H a ≠ x → FUNCT_1.apply (substVar H x y) a = FUNCT_1.apply H a) :=
  Classical.choose_spec (substVar_exists H x y)

theorem def3_uniq {H x y f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hdom : RELAT_1.dom f = RELAT_1.dom H)
    (hspec : ∀ a, a ∈ RELAT_1.dom H →
      (FUNCT_1.apply H a = x → FUNCT_1.apply f a = y) ∧
      (FUNCT_1.apply H a ≠ x → FUNCT_1.apply f a = FUNCT_1.apply H a)) :
    f = substVar H x y := by
  have ⟨hsfun, hsdom, hsspec⟩ := def3 H x y
  refine FUNCT_1.th2 hf hsfun (hdom.trans hsdom.symm) fun a ha => ?_
  have haH : a ∈ RELAT_1.dom H := hdom ▸ ha
  by_cases hax : FUNCT_1.apply H a = x
  · rw [(hspec a haH).1 hax, (hsspec a haH).1 hax]
  · rw [(hspec a haH).2 hax, (hsspec a haH).2 hax]

/-- Helper: `substVar (singletonSeq c) x y = singletonSeq (if c = x then y else c)`. -/
private theorem substVar_singleton (c x y : TarskiSet.{u}) :
    substVar (FINSEQ_1.singletonSeq c) x y = FINSEQ_1.singletonSeq (if c = x then y else c) := by
  symm
  have hs1 := FINSEQ_1.singletonSeq_isFinSequence c
  have hs2 := FINSEQ_1.singletonSeq_isFinSequence (if c = x then y else c)
  have hdom : RELAT_1.dom (FINSEQ_1.singletonSeq (if c = x then y else c)) = RELAT_1.dom (FINSEQ_1.singletonSeq c) := by
    rw [(FINSEQ_1.def8 _).1, (FINSEQ_1.def8 _).1]
  refine def3_uniq hs2.1 hdom fun a ha => ?_
  have haN : ORDINAL1.isNatural a := (ORDINAL1.def12 a).mpr (FINSEQ_1.dom_subset_NAT hs1 a ha)
  rw [(FINSEQ_1.def8 c).1] at ha
  have ⟨h1, h2⟩ := (FINSEQ_1.th1 haN).mp ha
  have ha1 : a = FUNCT_3.one := XXREAL_0.th1 (XXREAL_0.real_isExtReal (nat_isReal haN))
    (XXREAL_0.real_isExtReal (nat_isReal ZF_LANG.num1_isNat)) h2 h1
  subst ha1
  rw [(FINSEQ_1.def8 c).2, (FINSEQ_1.def8 _).2]
  exact ⟨fun h => by rw [ite_eq_left h], fun h => by rw [ite_eq_right h]⟩

/-- Helper: `substVar (p ^ q) x y = substVar p x y ^ substVar q x y`. -/
private theorem substVar_concat {p q : TarskiSet.{u}} (x y : TarskiSet.{u})
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) :
    substVar (p ^ᶠ q) x y = substVar p x y ^ᶠ substVar q x y := by
  have ⟨hpfun, hpdom, hpspec⟩ := def3 p x y
  have ⟨hqfun, hqdom, hqspec⟩ := def3 q x y
  have hpfs : FINSEQ_1.isFinSequence (substVar p x y) :=
    ⟨hpfun, FINSEQ_1.len p, FINSEQ_1.len_isNatural hp, hpdom.trans (FINSEQ_1.def3 hp).symm⟩
  have hqfs : FINSEQ_1.isFinSequence (substVar q x y) :=
    ⟨hqfun, FINSEQ_1.len q, FINSEQ_1.len_isNatural hq, hqdom.trans (FINSEQ_1.def3 hq).symm⟩
  have hplen : FINSEQ_1.len (substVar p x y) = FINSEQ_1.len p :=
    FINSEQ_1.len_eq_of_dom hpfs (FINSEQ_1.len_isNatural hp) (hpdom.trans (FINSEQ_1.def3 hp).symm)
  have hqlen : FINSEQ_1.len (substVar q x y) = FINSEQ_1.len q :=
    FINSEQ_1.len_eq_of_dom hqfs (FINSEQ_1.len_isNatural hq) (hqdom.trans (FINSEQ_1.def3 hq).symm)
  have hpq := FINSEQ_1.concat_isFinSequence hp hq
  have hspq := FINSEQ_1.concat_isFinSequence hpfs hqfs
  have hdom : RELAT_1.dom (substVar p x y ^ᶠ substVar q x y) = RELAT_1.dom (p ^ᶠ q) := by
    rw [← FINSEQ_1.def3 hspq, ← FINSEQ_1.def3 hpq, FINSEQ_1.th22 hpfs hqfs, FINSEQ_1.th22 hp hq, hplen, hqlen]
  symm
  refine def3_uniq hspq.1 hdom fun a ha => ?_
  have haN : ORDINAL1.isNatural a := (ORDINAL1.def12 a).mpr (FINSEQ_1.dom_subset_NAT hpq a ha)
  by_cases hap : a ∈ RELAT_1.dom p
  · have hap' : a ∈ RELAT_1.dom (substVar p x y) := hpdom.symm ▸ hap
    have h1 := FUNCT_1.th49 hpq.1.2 hap
    rw [← FINSEQ_1.th21 hp hq] at h1
    have h2 := FUNCT_1.th49 hspq.1.2 hap'
    rw [← FINSEQ_1.th21 hpfs hqfs] at h2
    rw [← h1, ← h2]
    exact hpspec a hap
  · rw [← FINSEQ_1.def3 hpq, FINSEQ_1.th22 hp hq] at ha
    have ⟨h1a, ha_le⟩ := (FINSEQ_1.th1 haN).mp ha
    have hpN := FINSEQ_1.len_isNatural hp
    have hqN := FINSEQ_1.len_isNatural hq
    have hp_lt_a : FINSEQ_1.len p <ᵉ a := by
      refine Classical.byContradiction fun hn => hap ?_
      rw [← FINSEQ_1.def3 hp]
      have ha_le_p : a ≤ᵉ FINSEQ_1.len p := by
        rcases XXREAL_0.le_connected (XXREAL_0.real_isExtReal (nat_isReal haN)) (XXREAL_0.real_isExtReal (nat_isReal hpN)) with h | h
        · exact h
        · by_cases heq : FINSEQ_1.len p = a
          · exact heq ▸ XXREAL_0.le_refl (XXREAL_0.real_isExtReal (nat_isReal hpN))
          · exact False.elim (hn ⟨h, heq⟩)
      exact (FINSEQ_1.th1 haN).mpr ⟨h1a, ha_le_p⟩
    have hp1_le_a : (FINSEQ_1.len p +ᶜ ZF_LANG.num1) ≤ᵉ a := by
      rw [← NAT_1.th38 hpN]
      exact (NAT_1.th39 (ORDINAL1.def12 _ |>.mpr ((ORDINAL1.th28 (CARD_1.cardinal_isOrdinal CARD_1.omega_isCardinal)).mp ORDINAL1.def11.2.2.1 _ ((ORDINAL1.def12 _).mp hpN))) haN).mpr
        ((ORDINAL1.th21 (ORDINAL1.natural_isOrdinal hpN) (ORDINAL1.natural_isOrdinal haN)).mp ((NAT_1.th44 hpN haN).mpr hp_lt_a))
    have h1 := FINSEQ_1.th23 hp hq haN hp1_le_a ha_le
    have h2 := FINSEQ_1.th23 hpfs hqfs haN (hplen.symm ▸ hp1_le_a) (hplen.symm ▸ hqlen.symm ▸ ha_le)
    rw [hplen] at h2
    rw [h1, h2]
    have hsubN : ORDINAL1.isNatural (a -ᶜ FINSEQ_1.len p) :=
      (ORDINAL1.def12 _).mpr (NAT_1.th21 hpN haN hp_lt_a.1)
    have hsub_in : (a -ᶜ FINSEQ_1.len p) ∈ RELAT_1.dom q := by
      rw [← FINSEQ_1.def3 hq]
      obtain ⟨k, hkN, hkeq⟩ := NAT_1.th10 hpN haN hp_lt_a.1
      have hsub_eq : a -ᶜ FINSEQ_1.len p = k := by
        rw [hkeq, XCMPLX_0.add_comm (nat_isComplex hpN) (nat_isComplex hkN)]
        exact (XCMPLX_1.th26 (nat_isComplex hkN) (nat_isComplex hpN)).symm
      rw [hsub_eq]
      have hk1 : ZF_LANG.num1 ≤ᵉ k := by
        have hk0 : k ≠ ∅ := fun h0 => by
          rw [h0, XCMPLX_0.add_real (nat_isReal hpN) (nat_isReal ZF_LANG.num0_isNat),
              ARYTM_0.th11 (nat_isReal hpN) (nat_isReal ZF_LANG.num0_isNat) rfl] at hkeq
          exact hp_lt_a.2 hkeq.symm
        rcases NAT_1.th6 hkN with rfl | ⟨k', hk'N, rfl⟩
        · exact False.elim (hk0 rfl)
        · rw [XCMPLX_0.add_comm (nat_isComplex hk'N) (nat_isComplex ZF_LANG.num1_isNat)]
          exact NAT_1.th11 ZF_LANG.num1_isNat hk'N
      have hkq : k ≤ᵉ FINSEQ_1.len q := by
        rw [hkeq, XCMPLX_0.add_comm (nat_isComplex hpN) (nat_isComplex hkN),
            XCMPLX_0.add_comm (nat_isComplex hpN) (nat_isComplex hqN)] at ha_le
        exact (XREAL_1.th6 (nat_isReal hkN) (nat_isReal hqN) (nat_isReal hpN)).mpr ha_le
      exact (FINSEQ_1.th1 hkN).mpr ⟨hk1, hkq⟩
    exact hqspec (a -ᶜ FINSEQ_1.len p) hsub_in

/-- Helper: `substVar (x1 '=' x2) y1 y2 = (if x1 = y1 then y2 else x1) '=' (if x2 = y1 then y2 else x2)`. -/
private theorem substVar_eqForm {y1 : TarskiSet.{u}} (x1 x2 y2 : TarskiSet.{u}) (hy1 : ZF_LANG.isVariable y1) :
    substVar (ZF_LANG.eqForm x1 x2) y1 y2 =
    ZF_LANG.eqForm (if x1 = y1 then y2 else x1) (if x2 = y1 then y2 else x2) := by
  unfold ZF_LANG.eqForm
  rw [substVar_concat _ _ (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _)) (FINSEQ_1.singletonSeq_isFinSequence _),
      substVar_concat _ _ (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _),
      substVar_singleton, substVar_singleton, substVar_singleton, ite_eq_right (th135 hy1).1.symm]

private theorem substVar_inForm {y1 : TarskiSet.{u}} (x1 x2 y2 : TarskiSet.{u}) (hy1 : ZF_LANG.isVariable y1) :
    substVar (ZF_LANG.inForm x1 x2) y1 y2 =
    ZF_LANG.inForm (if x1 = y1 then y2 else x1) (if x2 = y1 then y2 else x2) := by
  unfold ZF_LANG.inForm
  rw [substVar_concat _ _ (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _)) (FINSEQ_1.singletonSeq_isFinSequence _),
      substVar_concat _ _ (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _),
      substVar_singleton, substVar_singleton, substVar_singleton, ite_eq_right (th135 hy1).2.1.symm]

private theorem substVar_negForm {H x : TarskiSet.{u}} (y : TarskiSet.{u})
    (hH : ZF_LANG.isZFFormula H) (hx : ZF_LANG.isVariable x) :
    substVar (ZF_LANG.negForm H) x y = ZF_LANG.negForm (substVar H x y) := by
  unfold ZF_LANG.negForm
  rw [substVar_concat _ _ (FINSEQ_1.singletonSeq_isFinSequence _) hH.1.1,
      substVar_singleton, ite_eq_right (th135 hx).2.2.1.symm]

private theorem substVar_conjForm {H1 H2 x : TarskiSet.{u}} (y : TarskiSet.{u})
    (hH1 : ZF_LANG.isZFFormula H1) (hH2 : ZF_LANG.isZFFormula H2) (hx : ZF_LANG.isVariable x) :
    substVar (ZF_LANG.conjForm H1 H2) x y = ZF_LANG.conjForm (substVar H1 x y) (substVar H2 x y) := by
  unfold ZF_LANG.conjForm
  rw [substVar_concat _ _ (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _) hH1.1.1) hH2.1.1,
      substVar_concat _ _ (FINSEQ_1.singletonSeq_isFinSequence _) hH1.1.1,
      substVar_singleton, ite_eq_right (th135 hx).2.2.2.1.symm]

private theorem substVar_allForm {z H x : TarskiSet.{u}} (y : TarskiSet.{u})
    (hH : ZF_LANG.isZFFormula H) (hx : ZF_LANG.isVariable x) :
    substVar (ZF_LANG.allForm z H) x y = ZF_LANG.allForm (if z = x then y else z) (substVar H x y) := by
  unfold ZF_LANG.allForm
  rw [substVar_concat _ _ (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _)) hH.1.1,
      substVar_concat _ _ (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _),
      substVar_singleton, substVar_singleton, ite_eq_right (th135 hx).2.2.2.2.symm]

/-- `ZF_LANG1:152` (`Th152`): characterization of `(x1 '=' x2)/(y1, y2) = z1 '=' z2`. -/
theorem th152 {x1 x2 y1 y2 z1 z2 : TarskiSet.{u}} (hy1 : ZF_LANG.isVariable y1) :
    substVar (ZF_LANG.eqForm x1 x2) y1 y2 = ZF_LANG.eqForm z1 z2 ↔
    (x1 ≠ y1 ∧ x2 ≠ y1 ∧ z1 = x1 ∧ z2 = x2) ∨
    (x1 = y1 ∧ x2 ≠ y1 ∧ z1 = y2 ∧ z2 = x2) ∨
    (x1 ≠ y1 ∧ x2 = y1 ∧ z1 = x1 ∧ z2 = y2) ∨
    (x1 = y1 ∧ x2 = y1 ∧ z1 = y2 ∧ z2 = y2) := by
  rw [substVar_eqForm x1 x2 y2 hy1]
  constructor
  · intro heq
    obtain ⟨h1, h2⟩ := ZF_LANG.th1 heq
    by_cases hx1 : x1 = y1 <;> by_cases hx2 : x2 = y1
    · rw [ite_eq_left hx1] at h1; rw [ite_eq_left hx2] at h2
      exact Or.inr (Or.inr (Or.inr ⟨hx1, hx2, h1.symm, h2.symm⟩))
    · rw [ite_eq_left hx1] at h1; rw [ite_eq_right hx2] at h2
      exact Or.inr (Or.inl ⟨hx1, hx2, h1.symm, h2.symm⟩)
    · rw [ite_eq_right hx1] at h1; rw [ite_eq_left hx2] at h2
      exact Or.inr (Or.inr (Or.inl ⟨hx1, hx2, h1.symm, h2.symm⟩))
    · rw [ite_eq_right hx1] at h1; rw [ite_eq_right hx2] at h2
      exact Or.inl ⟨hx1, hx2, h1.symm, h2.symm⟩
  · rintro (⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩)
    · rw [ite_eq_right h1, ite_eq_right h2]
    · rw [ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right h1, ite_eq_left h2]
    · rw [ite_eq_left h1, ite_eq_left h2]

/-- `ZF_LANG1:153` (`Th153`): `∃ z1 z2, (x1 '=' x2)/(y1, y2) = z1 '=' z2`. -/
theorem th153 {x1 x2 y1 y2 : TarskiSet.{u}}
    (hx1 : ZF_LANG.isVariable x1) (hx2 : ZF_LANG.isVariable x2)
    (hy1 : ZF_LANG.isVariable y1) (hy2 : ZF_LANG.isVariable y2) :
    ∃ z1 z2, ZF_LANG.isVariable z1 ∧ ZF_LANG.isVariable z2 ∧
      substVar (ZF_LANG.eqForm x1 x2) y1 y2 = ZF_LANG.eqForm z1 z2 := by
  refine ⟨if x1 = y1 then y2 else x1, if x2 = y1 then y2 else x2,
    by by_cases h : x1 = y1; rw [ite_eq_left h]; exact hy2; rw [ite_eq_right h]; exact hx1,
    by by_cases h : x2 = y1; rw [ite_eq_left h]; exact hy2; rw [ite_eq_right h]; exact hx2,
    substVar_eqForm x1 x2 y2 hy1⟩

/-- `ZF_LANG1:154` (`Th154`): characterization of `(x1 'in' x2)/(y1, y2) = z1 'in' z2`. -/
theorem th154 {x1 x2 y1 y2 z1 z2 : TarskiSet.{u}} (hy1 : ZF_LANG.isVariable y1) :
    substVar (ZF_LANG.inForm x1 x2) y1 y2 = ZF_LANG.inForm z1 z2 ↔
    (x1 ≠ y1 ∧ x2 ≠ y1 ∧ z1 = x1 ∧ z2 = x2) ∨
    (x1 = y1 ∧ x2 ≠ y1 ∧ z1 = y2 ∧ z2 = x2) ∨
    (x1 ≠ y1 ∧ x2 = y1 ∧ z1 = x1 ∧ z2 = y2) ∨
    (x1 = y1 ∧ x2 = y1 ∧ z1 = y2 ∧ z2 = y2) := by
  rw [substVar_inForm x1 x2 y2 hy1]
  constructor
  · intro heq
    obtain ⟨h1, h2⟩ := ZF_LANG.th2 heq
    by_cases hx1 : x1 = y1 <;> by_cases hx2 : x2 = y1
    · rw [ite_eq_left hx1] at h1; rw [ite_eq_left hx2] at h2
      exact Or.inr (Or.inr (Or.inr ⟨hx1, hx2, h1.symm, h2.symm⟩))
    · rw [ite_eq_left hx1] at h1; rw [ite_eq_right hx2] at h2
      exact Or.inr (Or.inl ⟨hx1, hx2, h1.symm, h2.symm⟩)
    · rw [ite_eq_right hx1] at h1; rw [ite_eq_left hx2] at h2
      exact Or.inr (Or.inr (Or.inl ⟨hx1, hx2, h1.symm, h2.symm⟩))
    · rw [ite_eq_right hx1] at h1; rw [ite_eq_right hx2] at h2
      exact Or.inl ⟨hx1, hx2, h1.symm, h2.symm⟩
  · rintro (⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩)
    · rw [ite_eq_right h1, ite_eq_right h2]
    · rw [ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right h1, ite_eq_left h2]
    · rw [ite_eq_left h1, ite_eq_left h2]

/-- `ZF_LANG1:155` (`Th155`): `∃ z1 z2, (x1 'in' x2)/(y1, y2) = z1 'in' z2`. -/
theorem th155 {x1 x2 y1 y2 : TarskiSet.{u}}
    (hx1 : ZF_LANG.isVariable x1) (hx2 : ZF_LANG.isVariable x2)
    (hy1 : ZF_LANG.isVariable y1) (hy2 : ZF_LANG.isVariable y2) :
    ∃ z1 z2, ZF_LANG.isVariable z1 ∧ ZF_LANG.isVariable z2 ∧
      substVar (ZF_LANG.inForm x1 x2) y1 y2 = ZF_LANG.inForm z1 z2 := by
  refine ⟨if x1 = y1 then y2 else x1, if x2 = y1 then y2 else x2,
    by by_cases h : x1 = y1; rw [ite_eq_left h]; exact hy2; rw [ite_eq_right h]; exact hx1,
    by by_cases h : x2 = y1; rw [ite_eq_left h]; exact hy2; rw [ite_eq_right h]; exact hx2,
    substVar_inForm x1 x2 y2 hy1⟩

/-- `ZF_LANG1:156` (`Th156`): `'not' F = ('not' H)/(x, y) ↔ F = H/(x, y)`. -/
theorem th156 {F H x y : TarskiSet.{u}} (hF : ZF_LANG.isZFFormula F)
    (hH : ZF_LANG.isZFFormula H) (hx : ZF_LANG.isVariable x) :
    ZF_LANG.negForm F = substVar (ZF_LANG.negForm H) x y ↔ F = substVar H x y := by
  rw [substVar_negForm y hH hx]
  have ⟨hsfun, hsdom, _⟩ := def3 H x y
  have hsfs : FINSEQ_1.isFinSequence (substVar H x y) :=
    ⟨hsfun, FINSEQ_1.len H, FINSEQ_1.len_isNatural hH.1.1, hsdom.trans (FINSEQ_1.def3 hH.1.1).symm⟩
  exact ⟨fun h => FINSEQ_1.th33 hF.1.1 hsfs (FINSEQ_1.singletonSeq_isFinSequence ZF_LANG.num2) (Or.inr h),
         fun h => h ▸ rfl⟩

/-- `ZF_LANG1:157` (`Th157`): `H/(x, y) ∈ WFF`. -/
theorem th157 {H x y : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    substVar H x y ∈ ZF_LANG.WFF := by
  refine sch_ZFInduction (fun F => substVar F x y ∈ ZF_LANG.WFF) ?_ ?_ ?_ ?_ H hH
  · intro x1 x2 hx1 hx2
    obtain ⟨z1, z2, hz1, hz2, heq1⟩ := th153 hx1 hx2 hx hy
    obtain ⟨w1, w2, hw1, hw2, heq2⟩ := th155 hx1 hx2 hx hy
    exact ⟨heq1 ▸ (ZF_LANG.reg_eqForm_zf hz1 hz2).2, heq2 ▸ (ZF_LANG.reg_inForm_zf hw1 hw2).2⟩
  · intro F hF hIH
    rw [substVar_negForm y hF hx]
    exact (ZF_LANG.reg_negForm_zf (ZF_LANG.th4.mpr hIH)).2
  · intro F1 F2 hF1 hF2 hIH1 hIH2
    rw [substVar_conjForm y hF1 hF2 hx]
    exact (ZF_LANG.reg_conjForm_zf (ZF_LANG.th4.mpr hIH1) (ZF_LANG.th4.mpr hIH2)).2
  · intro F z hF hz hIH
    rw [substVar_allForm y hF hx]
    have hz' : ZF_LANG.isVariable (if z = x then y else z) := by
      by_cases h : z = x; rw [ite_eq_left h]; exact hy; rw [ite_eq_right h]; exact hz
    exact (ZF_LANG.reg_allForm_zf hz' (ZF_LANG.th4.mpr hIH)).2

/-- `ZF_LANG1` redefinition: `H/(x, y)` is a `ZF-formula`. -/
theorem redef_substVar {H x y : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.isZFFormula (substVar H x y) :=
  ZF_LANG.th4.mpr (th157 hH hx hy)

/-- `ZF_LANG1:158` (`Th158`): `G1 '&' G2 = (H1 '&' H2)/(x, y) ↔ G1 = H1/(x, y) ∧ G2 = H2/(x, y)`. -/
theorem th158 {G1 G2 H1 H2 x y : TarskiSet.{u}}
    (hG1 : ZF_LANG.isZFFormula G1) (hG2 : ZF_LANG.isZFFormula G2)
    (hH1 : ZF_LANG.isZFFormula H1) (hH2 : ZF_LANG.isZFFormula H2)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.conjForm G1 G2 = substVar (ZF_LANG.conjForm H1 H2) x y ↔
    G1 = substVar H1 x y ∧ G2 = substVar H2 x y := by
  rw [substVar_conjForm y hH1 hH2 hx]
  exact ⟨ZF_LANG.th30 hG1 hG2 (redef_substVar hH1 hx hy) (redef_substVar hH2 hx hy),
         fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

/-- `ZF_LANG1:159` (`Th159`): `z ≠ x → (All(z, G) = All(z, H)/(x, y) ↔ G = H/(x, y))`. -/
theorem th159 {z G H x y : TarskiSet.{u}}
    (hG : ZF_LANG.isZFFormula G) (hH : ZF_LANG.isZFFormula H)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) (hzx : z ≠ x) :
    ZF_LANG.allForm z G = substVar (ZF_LANG.allForm z H) x y ↔ G = substVar H x y := by
  rw [substVar_allForm y hH hx, ite_eq_right hzx]
  exact ⟨fun h => (ZF_LANG.th3 hG.1.1 (redef_substVar hH hx hy).1.1 h).2, fun h => h ▸ rfl⟩

/-- `ZF_LANG1:160` (`Th160`): `All(y, G) = All(x, H)/(x, y) ↔ G = H/(x, y)`. -/
theorem th160 {G H x y : TarskiSet.{u}}
    (hG : ZF_LANG.isZFFormula G) (hH : ZF_LANG.isZFFormula H)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.allForm y G = substVar (ZF_LANG.allForm x H) x y ↔ G = substVar H x y := by
  rw [substVar_allForm y hH hx, ite_eq_left rfl]
  exact ⟨fun h => (ZF_LANG.th3 hG.1.1 (redef_substVar hH hx hy).1.1 h).2, fun h => h ▸ rfl⟩

/-- `ZF_LANG1:161` (`Th161`): `G1 'or' G2 = (H1 'or' H2)/(x, y) ↔ G1 = H1/(x, y) ∧ G2 = H2/(x, y)`. -/
theorem th161 {G1 G2 H1 H2 x y : TarskiSet.{u}}
    (hG1 : ZF_LANG.isZFFormula G1) (hG2 : ZF_LANG.isZFFormula G2)
    (hH1 : ZF_LANG.isZFFormula H1) (hH2 : ZF_LANG.isZFFormula H2)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.orForm G1 G2 = substVar (ZF_LANG.orForm H1 H2) x y ↔
    G1 = substVar H1 x y ∧ G2 = substVar H2 x y := by
  unfold ZF_LANG.orForm
  rw [substVar_negForm y (ZF_LANG.reg_conjForm_zf (ZF_LANG.reg_negForm_zf hH1) (ZF_LANG.reg_negForm_zf hH2)) hx,
      substVar_conjForm y (ZF_LANG.reg_negForm_zf hH1) (ZF_LANG.reg_negForm_zf hH2) hx,
      substVar_negForm y hH1 hx, substVar_negForm y hH2 hx]
  exact ⟨ZF_LANG.th31 hG1 hG2 (redef_substVar hH1 hx hy) (redef_substVar hH2 hx hy),
         fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

/-- `ZF_LANG1:162` (`Th162`): `G1 => G2 = (H1 => H2)/(x, y) ↔ G1 = H1/(x, y) ∧ G2 = H2/(x, y)`. -/
theorem th162 {G1 G2 H1 H2 x y : TarskiSet.{u}}
    (hG1 : ZF_LANG.isZFFormula G1) (hG2 : ZF_LANG.isZFFormula G2)
    (hH1 : ZF_LANG.isZFFormula H1) (hH2 : ZF_LANG.isZFFormula H2)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.impForm G1 G2 = substVar (ZF_LANG.impForm H1 H2) x y ↔
    G1 = substVar H1 x y ∧ G2 = substVar H2 x y := by
  unfold ZF_LANG.impForm
  rw [substVar_negForm y (ZF_LANG.reg_conjForm_zf hH1 (ZF_LANG.reg_negForm_zf hH2)) hx,
      substVar_conjForm y hH1 (ZF_LANG.reg_negForm_zf hH2) hx, substVar_negForm y hH2 hx]
  exact ⟨ZF_LANG.th32 hG1 hG2 (redef_substVar hH1 hx hy) (redef_substVar hH2 hx hy),
         fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

/-- `ZF_LANG1:163` (`Th163`): `G1 <=> G2 = (H1 <=> H2)/(x, y) ↔ G1 = H1/(x, y) ∧ G2 = H2/(x, y)`. -/
theorem th163 {G1 G2 H1 H2 x y : TarskiSet.{u}}
    (hG1 : ZF_LANG.isZFFormula G1) (hG2 : ZF_LANG.isZFFormula G2)
    (hH1 : ZF_LANG.isZFFormula H1) (hH2 : ZF_LANG.isZFFormula H2)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.iffForm G1 G2 = substVar (ZF_LANG.iffForm H1 H2) x y ↔
    G1 = substVar H1 x y ∧ G2 = substVar H2 x y := by
  unfold ZF_LANG.iffForm
  rw [substVar_conjForm y (ZF_LANG.impForm_zf hH1 hH2) (ZF_LANG.impForm_zf hH2 hH1) hx,
      (th162 (redef_substVar hH1 hx hy) (redef_substVar hH2 hx hy) hH1 hH2 hx hy).mpr ⟨rfl, rfl⟩ |>.symm,
      (th162 (redef_substVar hH2 hx hy) (redef_substVar hH1 hx hy) hH2 hH1 hx hy).mpr ⟨rfl, rfl⟩ |>.symm]
  exact ⟨ZF_LANG.th33 hG1 hG2 (redef_substVar hH1 hx hy) (redef_substVar hH2 hx hy),
         fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

/-- `ZF_LANG1:164` (`Th164`): `z ≠ x → (Ex(z, G) = Ex(z, H)/(x, y) ↔ G = H/(x, y))`. -/
theorem th164 {z G H x y : TarskiSet.{u}} (hz : ZF_LANG.isVariable z)
    (hG : ZF_LANG.isZFFormula G) (hH : ZF_LANG.isZFFormula H)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) (hzx : z ≠ x) :
    ZF_LANG.exForm z G = substVar (ZF_LANG.exForm z H) x y ↔ G = substVar H x y := by
  unfold ZF_LANG.exForm
  rw [substVar_negForm y (ZF_LANG.reg_allForm_zf hz (ZF_LANG.reg_negForm_zf hH)) hx,
      substVar_allForm y (ZF_LANG.reg_negForm_zf hH) hx, ite_eq_right hzx, substVar_negForm y hH hx]
  exact ⟨fun h => (ZF_LANG.th34 hz hz hG (redef_substVar hH hx hy) h).2, fun h => h ▸ rfl⟩

/-- `ZF_LANG1:165` (`Th165`): `Ex(y, G) = Ex(x, H)/(x, y) ↔ G = H/(x, y)`. -/
theorem th165 {G H x y : TarskiSet.{u}}
    (hG : ZF_LANG.isZFFormula G) (hH : ZF_LANG.isZFFormula H)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.exForm y G = substVar (ZF_LANG.exForm x H) x y ↔ G = substVar H x y := by
  unfold ZF_LANG.exForm
  rw [substVar_negForm y (ZF_LANG.reg_allForm_zf hx (ZF_LANG.reg_negForm_zf hH)) hx,
      substVar_allForm y (ZF_LANG.reg_negForm_zf hH) hx, ite_eq_left rfl, substVar_negForm y hH hx]
  exact ⟨fun h => (ZF_LANG.th34 hy hy hG (redef_substVar hH hx hy) h).2, fun h => h ▸ rfl⟩

private theorem substVar_head {H x y : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H) (hx : ZF_LANG.isVariable x) :
    FUNCT_1.apply (substVar H x y) ZF_LANG.num1 = FUNCT_1.apply H ZF_LANG.num1 := by
  have ⟨_, _, hspec⟩ := def3 H x y
  have h1in : ZF_LANG.num1 ∈ RELAT_1.dom H := by
    rw [← FINSEQ_1.def3 hH.1.1]
    exact (FINSEQ_1.th1 ZF_LANG.num1_isNat).mpr ⟨XXREAL_0.le_refl (XXREAL_0.real_isExtReal (nat_isReal ZF_LANG.num1_isNat)),
      (FINSEQ_1.th20 hH.1.1).mp (by
        have h3 := ZF_LANG.th13 hH
        intro h0
        have hlen0 : FINSEQ_1.len H = ∅ := by rw [h0]; exact FINSEQ_1.len_empty
        rw [hlen0] at h3
        exact (XBOOLE_0.empty_iff ZF_LANG.num2).mp ((NAT_1.th39 ZF_LANG.num3_isNat ZF_LANG.num0_isNat).mp h3 ZF_LANG.num2 (ORDINAL1.th6 ZF_LANG.num2)))⟩
  have hne : FUNCT_1.apply H ZF_LANG.num1 ≠ x := by
    rcases ZF_LANG.th23 hH with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩
    · rw [he]; exact (th135 hx).1.symm
    · rw [he]; exact (th135 hx).2.1.symm
    · rw [he]; exact (th135 hx).2.2.1.symm
    · rw [he]; exact (th135 hx).2.2.2.1.symm
    · rw [he]; exact (th135 hx).2.2.2.2.symm
  exact (hspec ZF_LANG.num1 h1in).2 hne

/-- `ZF_LANG1:166` (unlabeled): `H is being_equality ↔ H/(x, y) is being_equality`. -/
theorem th166 {H x y : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.isBeingEquality H ↔ ZF_LANG.isBeingEquality (substVar H x y) :=
  ⟨fun h => ZF_LANG.th24 (redef_substVar hH hx hy) ((substVar_head hH hx).trans (ZF_LANG.th18 h)),
   fun h => ZF_LANG.th24 hH ((substVar_head hH hx).symm.trans (ZF_LANG.th18 h))⟩

/-- `ZF_LANG1:167` (unlabeled): `H is being_membership ↔ H/(x, y) is being_membership`. -/
theorem th167 {H x y : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.isBeingMembership H ↔ ZF_LANG.isBeingMembership (substVar H x y) :=
  ⟨fun h => ZF_LANG.th25 (redef_substVar hH hx hy) ((substVar_head hH hx).trans (ZF_LANG.th19 h)),
   fun h => ZF_LANG.th25 hH ((substVar_head hH hx).symm.trans (ZF_LANG.th19 h))⟩

/-- `ZF_LANG1:168` (`Th168`): `H is negative ↔ H/(x, y) is negative`. -/
theorem th168 {H x y : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.isNegative H ↔ ZF_LANG.isNegative (substVar H x y) :=
  ⟨fun h => ZF_LANG.th26 (redef_substVar hH hx hy) ((substVar_head hH hx).trans (ZF_LANG.th20 h)),
   fun h => ZF_LANG.th26 hH ((substVar_head hH hx).symm.trans (ZF_LANG.th20 h))⟩

/-- `ZF_LANG1:169` (`Th169`): `H is conjunctive ↔ H/(x, y) is conjunctive`. -/
theorem th169 {H x y : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.isConjunctive H ↔ ZF_LANG.isConjunctive (substVar H x y) :=
  ⟨fun h => ZF_LANG.th27 (redef_substVar hH hx hy) ((substVar_head hH hx).trans (ZF_LANG.th21 h)),
   fun h => ZF_LANG.th27 hH ((substVar_head hH hx).symm.trans (ZF_LANG.th21 h))⟩

/-- `ZF_LANG1:170` (`Th170`): `H is universal ↔ H/(x, y) is universal`. -/
theorem th170 {H x y : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.isUniversal H ↔ ZF_LANG.isUniversal (substVar H x y) :=
  ⟨fun h => ZF_LANG.th28 (redef_substVar hH hx hy) ((substVar_head hH hx).trans (ZF_LANG.th22 h)),
   fun h => ZF_LANG.th28 hH ((substVar_head hH hx).symm.trans (ZF_LANG.th22 h))⟩

/-- `ZF_LANG1:171` (unlabeled): `H is negative → arg(H/(x, y)) = (arg H)/(x, y)`. -/
theorem th171 {H x y : TarskiSet.{u}} (hH : ZF_LANG.isNegative H)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.theArgumentOf (substVar H x y) = substVar (ZF_LANG.theArgumentOf H) x y := by
  obtain ⟨F, hF, rfl⟩ := hH
  rw [th3 hF, substVar_negForm y hF hx, th3 (redef_substVar hF hx hy)]

/-- `ZF_LANG1:172` (unlabeled): `H is conjunctive → left/right(H/(x, y)) = (left/right H)/(x, y)`. -/
theorem th172 {H x y : TarskiSet.{u}} (hH : ZF_LANG.isConjunctive H)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.theLeftArgumentOf (substVar H x y) = substVar (ZF_LANG.theLeftArgumentOf H) x y ∧
    ZF_LANG.theRightArgumentOf (substVar H x y) = substVar (ZF_LANG.theRightArgumentOf H) x y := by
  obtain ⟨F, G, hF, hG, rfl⟩ := hH
  rw [(th4 hF hG).1, (th4 hF hG).2, substVar_conjForm y hF hG hx]
  exact th4 (redef_substVar hF hx hy) (redef_substVar hG hx hy)

/-- `ZF_LANG1:173` (unlabeled): `H is universal → scope and bound_in of H/(x, y)`. -/
theorem th173 {H x y : TarskiSet.{u}} (hH : ZF_LANG.isUniversal H)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.theScopeOf (substVar H x y) = substVar (ZF_LANG.theScopeOf H) x y ∧
    (ZF_LANG.boundIn H = x → ZF_LANG.boundIn (substVar H x y) = y) ∧
    (ZF_LANG.boundIn H ≠ x → ZF_LANG.boundIn (substVar H x y) = ZF_LANG.boundIn H) := by
  obtain ⟨z, F, hz, hF, rfl⟩ := hH
  rw [(th8 hz hF).1, (th8 hz hF).2, substVar_allForm y hF hx]
  have hz' : ZF_LANG.isVariable (if z = x then y else z) := by
    by_cases h : z = x; rw [ite_eq_left h]; exact hy; rw [ite_eq_right h]; exact hz
  rw [(th8 hz' (redef_substVar hF hx hy)).1, (th8 hz' (redef_substVar hF hx hy)).2]
  exact ⟨rfl, fun h => by rw [ite_eq_left h], fun h => by rw [ite_eq_right h]⟩

/-- `ZF_LANG1:174` (`Th174`): `H is disjunctive ↔ H/(x, y) is disjunctive`. -/
theorem th174 {H x y : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.isDisjunctive H ↔ ZF_LANG.isDisjunctive (substVar H x y) := by
  constructor
  · rintro ⟨F, G, hF, hG, rfl⟩
    refine ⟨substVar F x y, substVar G x y, redef_substVar hF hx hy, redef_substVar hG hx hy, ?_⟩
    exact ((th161 (redef_substVar hF hx hy) (redef_substVar hG hx hy) hF hG hx hy).mpr ⟨rfl, rfl⟩).symm
  · intro hD
    have ⟨_, hN', hC', hL', hR'⟩ := th34 hD
    have hN : ZF_LANG.isNegative H := (th168 hH hx hy).mpr hN'
    obtain ⟨A, hA, rfl⟩ := hN
    rw [substVar_negForm y hA hx, th3 (redef_substVar hA hx hy)] at hC' hL' hR'
    have hC : ZF_LANG.isConjunctive A := (th169 hA hx hy).mpr hC'
    obtain ⟨B, C, hB, hC2, rfl⟩ := hC
    rw [substVar_conjForm y hB hC2 hx, (th4 (redef_substVar hB hx hy) (redef_substVar hC2 hx hy)).1] at hL'
    rw [substVar_conjForm y hB hC2 hx, (th4 (redef_substVar hB hx hy) (redef_substVar hC2 hx hy)).2] at hR'
    obtain ⟨F, hF, rfl⟩ := (th168 hB hx hy).mpr hL'
    obtain ⟨G, hG, rfl⟩ := (th168 hC2 hx hy).mpr hR'
    exact ⟨F, G, hF, hG, rfl⟩

/-- `ZF_LANG1:175` (`Th175`): `H is conditional ↔ H/(x, y) is conditional`. -/
theorem th175 {H x y : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.isConditional H ↔ ZF_LANG.isConditional (substVar H x y) := by
  constructor
  · rintro ⟨F, G, hF, hG, rfl⟩
    refine ⟨substVar F x y, substVar G x y, redef_substVar hF hx hy, redef_substVar hG hx hy, ?_⟩
    exact ((th162 (redef_substVar hF hx hy) (redef_substVar hG hx hy) hF hG hx hy).mpr ⟨rfl, rfl⟩).symm
  · intro hCond
    have ⟨hN', hC', hR'⟩ := th35 hCond
    obtain ⟨A, hA, rfl⟩ := (th168 hH hx hy).mpr hN'
    rw [substVar_negForm y hA hx, th3 (redef_substVar hA hx hy)] at hC' hR'
    obtain ⟨F, C, hF, hC2, rfl⟩ := (th169 hA hx hy).mpr hC'
    rw [substVar_conjForm y hF hC2 hx, (th4 (redef_substVar hF hx hy) (redef_substVar hC2 hx hy)).2] at hR'
    obtain ⟨G, hG, rfl⟩ := (th168 hC2 hx hy).mpr hR'
    exact ⟨F, G, hF, hG, rfl⟩

/-- `ZF_LANG1:176` (`Th176`): `H is biconditional → H/(x, y) is biconditional`. -/
theorem th176 {H x y : TarskiSet.{u}} (hH : ZF_LANG.isBiconditional H)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.isBiconditional (substVar H x y) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := hH
  refine ⟨substVar F x y, substVar G x y, redef_substVar hF hx hy, redef_substVar hG hx hy, ?_⟩
  exact ((th163 (redef_substVar hF hx hy) (redef_substVar hG hx hy) hF hG hx hy).mpr ⟨rfl, rfl⟩).symm

/-- `ZF_LANG1:177` (`Th177`): `H is existential ↔ H/(x, y) is existential`. -/
theorem th177 {H x y : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.isExistential H ↔ ZF_LANG.isExistential (substVar H x y) := by
  constructor
  · rintro ⟨z, F, hz, hF, rfl⟩
    by_cases hzx : z = x
    · rw [hzx]
      refine ⟨y, substVar F x y, hy, redef_substVar hF hx hy, ?_⟩
      exact ((th165 (redef_substVar hF hx hy) hF hx hy).mpr rfl).symm
    · refine ⟨z, substVar F x y, hz, redef_substVar hF hx hy, ?_⟩
      exact ((th164 hz (redef_substVar hF hx hy) hF hx hy hzx).mpr rfl).symm
  · intro hEx
    have ⟨hN', hU', hS'⟩ := th37 hEx
    obtain ⟨A, hA, rfl⟩ := (th168 hH hx hy).mpr hN'
    rw [substVar_negForm y hA hx, th3 (redef_substVar hA hx hy)] at hU' hS'
    obtain ⟨z, B, hz, hB, rfl⟩ := (th170 hA hx hy).mpr hU'
    have hz' : ZF_LANG.isVariable (if z = x then y else z) := by
      by_cases h : z = x; rw [ite_eq_left h]; exact hy; rw [ite_eq_right h]; exact hz
    rw [substVar_allForm y hB hx, (th8 hz' (redef_substVar hB hx hy)).2] at hS'
    obtain ⟨F, hF, rfl⟩ := (th168 hB hx hy).mpr hS'
    exact ⟨z, F, hz, hF, rfl⟩

/-- `ZF_LANG1:178` (unlabeled): `H is disjunctive → left/right(H/(x, y)) = (left/right H)/(x, y)`. -/
theorem th178 {H x y : TarskiSet.{u}} (hH : ZF_LANG.isDisjunctive H)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.theLeftArgumentOf (substVar H x y) = substVar (ZF_LANG.theLeftArgumentOf H) x y ∧
    ZF_LANG.theRightArgumentOf (substVar H x y) = substVar (ZF_LANG.theRightArgumentOf H) x y := by
  obtain ⟨F, G, hF, hG, rfl⟩ := hH
  rw [(th5 hF hG).1, (th5 hF hG).2,
      ((th161 (redef_substVar hF hx hy) (redef_substVar hG hx hy) hF hG hx hy).mpr ⟨rfl, rfl⟩).symm]
  exact th5 (redef_substVar hF hx hy) (redef_substVar hG hx hy)

/-- `ZF_LANG1:179` (unlabeled): `H is conditional → ant/cons(H/(x, y)) = (ant/cons H)/(x, y)`. -/
theorem th179 {H x y : TarskiSet.{u}} (hH : ZF_LANG.isConditional H)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.theAntecedentOf (substVar H x y) = substVar (ZF_LANG.theAntecedentOf H) x y ∧
    ZF_LANG.theConsequentOf (substVar H x y) = substVar (ZF_LANG.theConsequentOf H) x y := by
  obtain ⟨F, G, hF, hG, rfl⟩ := hH
  rw [(th6 hF hG).1, (th6 hF hG).2,
      ((th162 (redef_substVar hF hx hy) (redef_substVar hG hx hy) hF hG hx hy).mpr ⟨rfl, rfl⟩).symm]
  exact th6 (redef_substVar hF hx hy) (redef_substVar hG hx hy)

/-- `ZF_LANG1:180` (unlabeled): `H is biconditional → lside/rside(H/(x, y)) = (lside/rside H)/(x, y)`. -/
theorem th180 {H x y : TarskiSet.{u}} (hH : ZF_LANG.isBiconditional H)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.theLeftSideOf (substVar H x y) = substVar (ZF_LANG.theLeftSideOf H) x y ∧
    ZF_LANG.theRightSideOf (substVar H x y) = substVar (ZF_LANG.theRightSideOf H) x y := by
  obtain ⟨F, G, hF, hG, rfl⟩ := hH
  rw [(th7 hF hG).1, (th7 hF hG).2,
      ((th163 (redef_substVar hF hx hy) (redef_substVar hG hx hy) hF hG hx hy).mpr ⟨rfl, rfl⟩).symm]
  exact th7 (redef_substVar hF hx hy) (redef_substVar hG hx hy)

/-- `ZF_LANG1:181` (unlabeled): `H is existential → scope and bound_in of H/(x, y)`. -/
theorem th181 {H x y : TarskiSet.{u}} (hH : ZF_LANG.isExistential H)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) :
    ZF_LANG.theScopeOf (substVar H x y) = substVar (ZF_LANG.theScopeOf H) x y ∧
    (ZF_LANG.boundIn H = x → ZF_LANG.boundIn (substVar H x y) = y) ∧
    (ZF_LANG.boundIn H ≠ x → ZF_LANG.boundIn (substVar H x y) = ZF_LANG.boundIn H) := by
  obtain ⟨z, F, hz, hF, rfl⟩ := hH
  rw [(th9 hz hF).1, (th9 hz hF).2]
  by_cases hzx : z = x
  · subst hzx
    rw [((th165 (redef_substVar hF hx hy) hF hx hy).mpr rfl).symm,
        (th9 hy (redef_substVar hF hx hy)).1, (th9 hy (redef_substVar hF hx hy)).2]
    exact ⟨rfl, fun _ => rfl, fun h => False.elim (h rfl)⟩
  · rw [((th164 hz (redef_substVar hF hx hy) hF hx hy hzx).mpr rfl).symm,
        (th9 hz (redef_substVar hF hx hy)).1, (th9 hz (redef_substVar hF hx hy)).2]
    exact ⟨rfl, fun h => False.elim (hzx h), fun _ => rfl⟩

/-- `ZF_LANG1:182` (`Th182`): `x ∉ variables_in H → H/(x, y) = H`. -/
theorem th182 {H x y : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H) (hx : ZF_LANG.isVariable x)
    (hn : x ∉ variablesIn H) : substVar H x y = H := by
  symm
  refine def3_uniq hH.1.1.1 rfl fun a ha => ?_
  have hne : FUNCT_1.apply H a ≠ x := fun heq => by
    apply hn
    refine (XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨?_, th136 hx⟩
    exact (FUNCT_1.def3 hH.1.1.1.2).mpr ⟨a, ha, heq.symm⟩
  exact ⟨fun h => False.elim (hne h), fun _ => rfl⟩

/-- `ZF_LANG1:183` (unlabeled): `H/(x, x) = H`. -/
theorem th183 {H x : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H) : substVar H x x = H := by
  symm
  exact def3_uniq hH.1.1.1 rfl fun _ _ => ⟨fun h => h, fun _ => rfl⟩

/-- `ZF_LANG1:184` (`Th184`): `x ≠ y → x ∉ variables_in (H/(x, y))`. -/
theorem th184 {H x y : TarskiSet.{u}} (hxy : x ≠ y) : x ∉ variablesIn (substVar H x y) := by
  intro hx
  have ⟨hsfun, hsdom, hsspec⟩ := def3 H x y
  obtain ⟨a, ha, haeq⟩ := (FUNCT_1.def3 hsfun.2).mp ((XBOOLE_0.sdiffSet_iff _ _ _).mp hx).1
  have haH : a ∈ RELAT_1.dom H := hsdom ▸ ha
  by_cases hax : FUNCT_1.apply H a = x
  · rw [(hsspec a haH).1 hax] at haeq; exact hxy haeq
  · rw [(hsspec a haH).2 hax] at haeq; exact hax haeq.symm

/-- `ZF_LANG1:185` (unlabeled): `x ∈ variables_in H → y ∈ variables_in (H/(x, y))`. -/
theorem th185 {H x y : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H) (hy : ZF_LANG.isVariable y)
    (hx : x ∈ variablesIn H) : y ∈ variablesIn (substVar H x y) := by
  have ⟨hsfun, hsdom, hsspec⟩ := def3 H x y
  obtain ⟨a, ha, haeq⟩ := (FUNCT_1.def3 hH.1.1.1.2).mp ((XBOOLE_0.sdiffSet_iff _ _ _).mp hx).1
  refine (XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨?_, th136 hy⟩
  exact (FUNCT_1.def3 hsfun.2).mpr ⟨a, hsdom.symm ▸ ha, ((hsspec a ha).1 haeq.symm).symm⟩

/-- `ZF_LANG1:186` (unlabeled): `x ≠ y → (H/(x, y))/(x, z) = H/(x, y)`. -/
theorem th186 {H x y z : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H)
    (hx : ZF_LANG.isVariable x) (hy : ZF_LANG.isVariable y) (hxy : x ≠ y) :
    substVar (substVar H x y) x z = substVar H x y :=
  th182 (redef_substVar hH hx hy) hx (th184 hxy)

/-- `ZF_LANG1:187` (unlabeled): `variables_in (H/(x, y)) ⊆ (variables_in H \ {x}) ∪ {y}`. -/
theorem th187 {H x y : TarskiSet.{u}} (hH : ZF_LANG.isZFFormula H) :
    variablesIn (substVar H x y) ⊆ XBOOLE_0.unionSet (XBOOLE_0.sdiffSet (variablesIn H) (TARSKI.singleton x)) (TARSKI.singleton y) := by
  intro z hz
  have ⟨hsfun, hsdom, hsspec⟩ := def3 H x y
  have ⟨hzrng, hznot04⟩ := (XBOOLE_0.sdiffSet_iff _ _ _).mp hz
  obtain ⟨a, ha, haeq⟩ := (FUNCT_1.def3 hsfun.2).mp hzrng
  have haH : a ∈ RELAT_1.dom H := hsdom ▸ ha
  rw [XBOOLE_0.unionSet_iff, XBOOLE_0.sdiffSet_iff, TARSKI.def1, TARSKI.def1]
  by_cases hax : FUNCT_1.apply H a = x
  · rw [(hsspec a haH).1 hax] at haeq; exact Or.inr haeq
  · rw [(hsspec a haH).2 hax] at haeq
    refine Or.inl ⟨(XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨(FUNCT_1.def3 hH.1.1.1.2).mpr ⟨a, haH, haeq⟩, hznot04⟩,
                   fun hzx => hax (haeq.symm.trans hzx)⟩

end ZF_LANG1
