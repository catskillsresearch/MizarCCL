module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ENUMSET1
public import MizarCCL.ORDINAL1
public import MizarCCL.NAT_1
public import MizarCCL.NUMBERS
public import MizarCCL.XREAL_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.FINSEQ_1
public import MizarCCL.QC_LANG1

@[expose] public section

namespace QC_LANG2

open TARSKI Classical

universe u

local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " +ᶜ " => XCMPLX_0.add

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  NUMBERS.th15 _ (NUMBERS.th17 _ ((ORDINAL1.def12 _).mp hn))

private theorem lt_trans_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (hab : a <ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 (XXREAL_0.real_isExtReal (nat_isReal ha)) (XXREAL_0.real_isExtReal (nat_isReal hb))
    (XXREAL_0.real_isExtReal (nat_isReal hc)) hab.1 hbc.1,
   fun hac => hab.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal (nat_isReal ha))
    (XXREAL_0.real_isExtReal (nat_isReal hb)) hab.1 (hac ▸ hbc.1))⟩

private theorem lt_irrefl_nat {a : TarskiSet.{u}} (h : a <ᵉ a) : False := h.2 rfl

-- ============================================================================
-- Section 1: Unique readability & destructor identities (Th1-Th7)
-- ============================================================================

/-- `QC_LANG2:1` (`Th1`): `the_argument_of 'not' p = p`. -/
theorem th1 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ QC_LANG1.QCWFF A) :
    QC_LANG1.theArgumentOf A (QC_LANG1.negForm p) = p :=
  QC_LANG1.def24_uniq hA hp

private theorem negForm_inj {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A)
    (heq : QC_LANG1.negForm p = QC_LANG1.negForm q) : p = q := by
  rw [← th1 hA hp, heq, th1 hA hq]

/-- `QC_LANG2:2` (`Th2`): `p '&' q = p1 '&' q1 → p = p1 ∧ q = q1`. -/
theorem th2 {A p q p1 q1 : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A)
    (hp1 : p1 ∈ QC_LANG1.QCWFF A) (hq1 : q1 ∈ QC_LANG1.QCWFF A)
    (heq : QC_LANG1.conjForm p q = QC_LANG1.conjForm p1 q1) : p = p1 ∧ q = q1 :=
  QC_LANG1.conjForm_inj hA hp hq hp1 hq1 heq

/-- `QC_LANG2:3` (`Th3`): `p is conjunctive → p = left(p) '&' right(p)`. -/
theorem th3 {A p : TarskiSet.{u}} (hConj : QC_LANG1.isConjunctive A p) :
    p = QC_LANG1.conjForm (QC_LANG1.theLeftArgumentOf A p) (QC_LANG1.theRightArgumentOf A p) :=
  (QC_LANG1.def25_26 hConj).2.2

/-- `QC_LANG2:4` (`Th4`): `left(p '&' q) = p ∧ right(p '&' q) = q`. -/
theorem th4 {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    QC_LANG1.theLeftArgumentOf A (QC_LANG1.conjForm p q) = p ∧
    QC_LANG1.theRightArgumentOf A (QC_LANG1.conjForm p q) = q :=
  QC_LANG1.def25_26_uniq hA hp hq

/-- `QC_LANG2:5` (`Th5`): `All(x, p) = All(y, q) → x = y ∧ p = q`. -/
theorem th5 {A x y p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A)
    (heq : QC_LANG1.allForm x p = QC_LANG1.allForm y q) : x = y ∧ p = q :=
  QC_LANG1.allForm_inj hA hp hq heq

/-- `QC_LANG2:6` (`Th6`): `p is universal → p = All(bound_in p, the_scope_of p)`. -/
theorem th6 {A p : TarskiSet.{u}} (hUniv : QC_LANG1.isUniversal A p) :
    p = QC_LANG1.allForm (QC_LANG1.boundIn A p) (QC_LANG1.theScopeOf A p) :=
  (QC_LANG1.def27_28 hUniv).2.2

/-- `QC_LANG2:7` (`Th7`): `bound_in All(x, p) = x ∧ the_scope_of All(x, p) = p`. -/
theorem th7 {A x p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) :
    QC_LANG1.boundIn A (QC_LANG1.allForm x p) = x ∧
    QC_LANG1.theScopeOf A (QC_LANG1.allForm x p) = p :=
  QC_LANG1.def27_28_uniq hA hx hp

-- ============================================================================
-- Section 2: Derived connectives & quantifiers (Def1-Def9, Th8-Th27)
-- ============================================================================

/-- `QC_LANG2:def 1` (`Def1`): `FALSUM(A) = 'not' VERUM(A)`. -/
noncomputable def FALSUM (A : TarskiSet.{u}) : TarskiSet.{u} :=
  QC_LANG1.negForm (QC_LANG1.VERUM A)

theorem FALSUM_mem {A : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    FALSUM A ∈ QC_LANG1.QCWFF A :=
  QC_LANG1.negForm_mem hA (QC_LANG1.VERUM_mem hA)

/-- `QC_LANG2:def 2` (`Def2`): `p => q = 'not' (p '&' 'not' q)`. -/
noncomputable def impForm (p q : TarskiSet.{u}) : TarskiSet.{u} :=
  QC_LANG1.negForm (QC_LANG1.conjForm p (QC_LANG1.negForm q))

theorem impForm_mem {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    impForm p q ∈ QC_LANG1.QCWFF A :=
  QC_LANG1.negForm_mem hA (QC_LANG1.conjForm_mem hA hp (QC_LANG1.negForm_mem hA hq))

/-- `QC_LANG2:def 3` (`Def3`): `p 'or' q = 'not' ('not' p '&' 'not' q)`. -/
noncomputable def orForm (p q : TarskiSet.{u}) : TarskiSet.{u} :=
  QC_LANG1.negForm (QC_LANG1.conjForm (QC_LANG1.negForm p) (QC_LANG1.negForm q))

theorem orForm_mem {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    orForm p q ∈ QC_LANG1.QCWFF A :=
  QC_LANG1.negForm_mem hA (QC_LANG1.conjForm_mem hA (QC_LANG1.negForm_mem hA hp) (QC_LANG1.negForm_mem hA hq))

/-- `QC_LANG2:def 4` (`Def4`): `p <=> q = (p => q) '&' (q => p)`. -/
noncomputable def iffForm (p q : TarskiSet.{u}) : TarskiSet.{u} :=
  QC_LANG1.conjForm (impForm p q) (impForm q p)

theorem iffForm_mem {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    iffForm p q ∈ QC_LANG1.QCWFF A :=
  QC_LANG1.conjForm_mem hA (impForm_mem hA hp hq) (impForm_mem hA hq hp)

/-- `QC_LANG2:def 5` (`Def5`): `Ex(x, p) = 'not' All(x, 'not' p)`. -/
noncomputable def exForm (x p : TarskiSet.{u}) : TarskiSet.{u} :=
  QC_LANG1.negForm (QC_LANG1.allForm x (QC_LANG1.negForm p))

theorem exForm_mem {A x p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) :
    exForm x p ∈ QC_LANG1.QCWFF A :=
  QC_LANG1.negForm_mem hA (QC_LANG1.allForm_mem hA hx (QC_LANG1.negForm_mem hA hp))

/-- `QC_LANG2:8` (unlabeled): `FALSUM(A) is negative ∧ the_argument_of FALSUM(A) = VERUM(A)`. -/
theorem th8 {A : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    QC_LANG1.isNegative A (FALSUM A) ∧ QC_LANG1.theArgumentOf A (FALSUM A) = QC_LANG1.VERUM A :=
  ⟨⟨QC_LANG1.VERUM A, QC_LANG1.VERUM_mem hA, rfl⟩, th1 hA (QC_LANG1.VERUM_mem hA)⟩

/-- `QC_LANG2:9` (unlabeled): `p 'or' q = ('not' p) => q`. -/
theorem th9 (p q : TarskiSet.{u}) : orForm p q = impForm (QC_LANG1.negForm p) q := rfl

/-- `QC_LANG2:10` (unlabeled): `p 'or' q = p1 'or' q1 → p = p1 ∧ q = q1`. -/
theorem th10 {A p q p1 q1 : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A)
    (hp1 : p1 ∈ QC_LANG1.QCWFF A) (hq1 : q1 ∈ QC_LANG1.QCWFF A)
    (heq : orForm p q = orForm p1 q1) : p = p1 ∧ q = q1 := by
  have h1 := negForm_inj hA
    (QC_LANG1.conjForm_mem hA (QC_LANG1.negForm_mem hA hp) (QC_LANG1.negForm_mem hA hq))
    (QC_LANG1.conjForm_mem hA (QC_LANG1.negForm_mem hA hp1) (QC_LANG1.negForm_mem hA hq1)) heq
  have ⟨hl, hr⟩ := th2 hA (QC_LANG1.negForm_mem hA hp) (QC_LANG1.negForm_mem hA hq)
    (QC_LANG1.negForm_mem hA hp1) (QC_LANG1.negForm_mem hA hq1) h1
  exact ⟨negForm_inj hA hp hp1 hl, negForm_inj hA hq hq1 hr⟩

/-- `QC_LANG2:11` (`Th11`): `p => q = p1 => q1 → p = p1 ∧ q = q1`. -/
theorem th11 {A p q p1 q1 : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A)
    (hp1 : p1 ∈ QC_LANG1.QCWFF A) (hq1 : q1 ∈ QC_LANG1.QCWFF A)
    (heq : impForm p q = impForm p1 q1) : p = p1 ∧ q = q1 := by
  have h1 := negForm_inj hA
    (QC_LANG1.conjForm_mem hA hp (QC_LANG1.negForm_mem hA hq))
    (QC_LANG1.conjForm_mem hA hp1 (QC_LANG1.negForm_mem hA hq1)) heq
  have ⟨hl, hr⟩ := th2 hA hp (QC_LANG1.negForm_mem hA hq) hp1 (QC_LANG1.negForm_mem hA hq1) h1
  exact ⟨hl, negForm_inj hA hq hq1 hr⟩

/-- `QC_LANG2:12` (unlabeled): `p <=> q = p1 <=> q1 → p = p1 ∧ q = q1`. -/
theorem th12 {A p q p1 q1 : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A)
    (hp1 : p1 ∈ QC_LANG1.QCWFF A) (hq1 : q1 ∈ QC_LANG1.QCWFF A)
    (heq : iffForm p q = iffForm p1 q1) : p = p1 ∧ q = q1 := by
  have ⟨hl, _⟩ := th2 hA (impForm_mem hA hp hq) (impForm_mem hA hq hp)
    (impForm_mem hA hp1 hq1) (impForm_mem hA hq1 hp1) heq
  exact th11 hA hp hq hp1 hq1 hl

/-- `QC_LANG2:13` (`Th13`): `Ex(x, p) = Ex(y, q) → x = y ∧ p = q`. -/
theorem th13 {A x y p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hy : y ∈ QC_LANG1.boundQCVariables A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A)
    (heq : exForm x p = exForm y q) : x = y ∧ p = q := by
  have h1 := negForm_inj hA
    (QC_LANG1.allForm_mem hA hx (QC_LANG1.negForm_mem hA hp))
    (QC_LANG1.allForm_mem hA hy (QC_LANG1.negForm_mem hA hq)) heq
  have ⟨hxy, hnp⟩ := th5 hA (QC_LANG1.negForm_mem hA hp) (QC_LANG1.negForm_mem hA hq) h1
  exact ⟨hxy, negForm_inj hA hp hq hnp⟩

/-- `QC_LANG2:def 6` (`Def6`): `All(x, y, p) = All(x, All(y, p))`. -/
noncomputable def allForm2 (x y p : TarskiSet.{u}) : TarskiSet.{u} :=
  QC_LANG1.allForm x (QC_LANG1.allForm y p)

theorem allForm2_mem {A x y p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hy : y ∈ QC_LANG1.boundQCVariables A)
    (hp : p ∈ QC_LANG1.QCWFF A) : allForm2 x y p ∈ QC_LANG1.QCWFF A :=
  QC_LANG1.allForm_mem hA hx (QC_LANG1.allForm_mem hA hy hp)

/-- `QC_LANG2:def 7` (`Def7`): `Ex(x, y, p) = Ex(x, Ex(y, p))`. -/
noncomputable def exForm2 (x y p : TarskiSet.{u}) : TarskiSet.{u} :=
  exForm x (exForm y p)

theorem exForm2_mem {A x y p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hy : y ∈ QC_LANG1.boundQCVariables A)
    (hp : p ∈ QC_LANG1.QCWFF A) : exForm2 x y p ∈ QC_LANG1.QCWFF A :=
  exForm_mem hA hx (exForm_mem hA hy hp)

/-- `QC_LANG2:14` (unlabeled): `All(x, y, p) = All(x, All(y, p)) ∧ Ex(x, y, p) = Ex(x, Ex(y, p))`. -/
theorem th14 (x y p : TarskiSet.{u}) :
    allForm2 x y p = QC_LANG1.allForm x (QC_LANG1.allForm y p) ∧
    exForm2 x y p = exForm x (exForm y p) := ⟨rfl, rfl⟩

/-- `QC_LANG2:15` (`Th15`): `All(x1, y1, p1) = All(x2, y2, p2) → x1 = x2 ∧ y1 = y2 ∧ p1 = p2`. -/
theorem th15 {A x1 x2 y1 y2 p1 p2 : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hy1 : y1 ∈ QC_LANG1.boundQCVariables A) (hy2 : y2 ∈ QC_LANG1.boundQCVariables A)
    (hp1 : p1 ∈ QC_LANG1.QCWFF A) (hp2 : p2 ∈ QC_LANG1.QCWFF A)
    (heq : allForm2 x1 y1 p1 = allForm2 x2 y2 p2) : x1 = x2 ∧ y1 = y2 ∧ p1 = p2 := by
  have ⟨hx, ha⟩ := th5 hA (QC_LANG1.allForm_mem hA hy1 hp1) (QC_LANG1.allForm_mem hA hy2 hp2) heq
  have ⟨hy, hp⟩ := th5 hA hp1 hp2 ha
  exact ⟨hx, hy, hp⟩

/-- `QC_LANG2:16` (unlabeled): `All(x, y, p) = All(z, q) → x = z ∧ All(y, p) = q`. -/
theorem th16 {A x y z p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hy : y ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A)
    (heq : allForm2 x y p = QC_LANG1.allForm z q) : x = z ∧ QC_LANG1.allForm y p = q :=
  th5 hA (QC_LANG1.allForm_mem hA hy hp) hq heq

/-- `QC_LANG2:17` (`Th17`): `Ex(x1, y1, p1) = Ex(x2, y2, p2) → x1 = x2 ∧ y1 = y2 ∧ p1 = p2`. -/
theorem th17 {A x1 x2 y1 y2 p1 p2 : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx1 : x1 ∈ QC_LANG1.boundQCVariables A) (hx2 : x2 ∈ QC_LANG1.boundQCVariables A)
    (hy1 : y1 ∈ QC_LANG1.boundQCVariables A) (hy2 : y2 ∈ QC_LANG1.boundQCVariables A)
    (hp1 : p1 ∈ QC_LANG1.QCWFF A) (hp2 : p2 ∈ QC_LANG1.QCWFF A)
    (heq : exForm2 x1 y1 p1 = exForm2 x2 y2 p2) : x1 = x2 ∧ y1 = y2 ∧ p1 = p2 := by
  have ⟨hx, ha⟩ := th13 hA hx1 hx2 (exForm_mem hA hy1 hp1) (exForm_mem hA hy2 hp2) heq
  have ⟨hy, hp⟩ := th13 hA hy1 hy2 hp1 hp2 ha
  exact ⟨hx, hy, hp⟩

/-- `QC_LANG2:18` (unlabeled): `Ex(x, y, p) = Ex(z, q) → x = z ∧ Ex(y, p) = q`. -/
theorem th18 {A x y z p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hy : y ∈ QC_LANG1.boundQCVariables A)
    (hz : z ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A)
    (heq : exForm2 x y p = exForm z q) : x = z ∧ exForm y p = q :=
  th13 hA hx hz (exForm_mem hA hy hp) hq heq

/-- `QC_LANG2:19` (unlabeled): `All(x, y, p)` is universal with `bound_in = x` and `scope = All(y, p)`. -/
theorem th19 {A x y p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hy : y ∈ QC_LANG1.boundQCVariables A)
    (hp : p ∈ QC_LANG1.QCWFF A) :
    QC_LANG1.isUniversal A (allForm2 x y p) ∧
    QC_LANG1.boundIn A (allForm2 x y p) = x ∧
    QC_LANG1.theScopeOf A (allForm2 x y p) = QC_LANG1.allForm y p :=
  ⟨⟨x, QC_LANG1.allForm y p, hx, QC_LANG1.allForm_mem hA hy hp, rfl⟩,
   th7 hA hx (QC_LANG1.allForm_mem hA hy hp)⟩

/-- `QC_LANG2:def 8` (`Def8`): `All(x, y, z, p) = All(x, All(y, z, p))`. -/
noncomputable def allForm3 (x y z p : TarskiSet.{u}) : TarskiSet.{u} :=
  QC_LANG1.allForm x (allForm2 y z p)

theorem allForm3_mem {A x y z p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hy : y ∈ QC_LANG1.boundQCVariables A)
    (hz : z ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) :
    allForm3 x y z p ∈ QC_LANG1.QCWFF A :=
  QC_LANG1.allForm_mem hA hx (allForm2_mem hA hy hz hp)

/-- `QC_LANG2:def 9` (`Def9`): `Ex(x, y, z, p) = Ex(x, Ex(y, z, p))`. -/
noncomputable def exForm3 (x y z p : TarskiSet.{u}) : TarskiSet.{u} :=
  exForm x (exForm2 y z p)

theorem exForm3_mem {A x y z p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hy : y ∈ QC_LANG1.boundQCVariables A)
    (hz : z ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) :
    exForm3 x y z p ∈ QC_LANG1.QCWFF A :=
  exForm_mem hA hx (exForm2_mem hA hy hz hp)

/-- `QC_LANG2:20` (unlabeled): `All(x, y, z, p) = All(x, All(y, z, p)) ∧ Ex(x, y, z, p) = Ex(x, Ex(y, z, p))`. -/
theorem th20 (x y z p : TarskiSet.{u}) :
    allForm3 x y z p = QC_LANG1.allForm x (allForm2 y z p) ∧
    exForm3 x y z p = exForm x (exForm2 y z p) := ⟨rfl, rfl⟩

/-- `QC_LANG2:21` (unlabeled): `All(x1, y1, z1, p1) = All(x2, y2, z2, p2) → x1 = x2 ∧ y1 = y2 ∧ z1 = z2 ∧ p1 = p2`. -/
theorem th21 {A x1 x2 y1 y2 z1 z2 p1 p2 : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hy1 : y1 ∈ QC_LANG1.boundQCVariables A) (hy2 : y2 ∈ QC_LANG1.boundQCVariables A)
    (hz1 : z1 ∈ QC_LANG1.boundQCVariables A) (hz2 : z2 ∈ QC_LANG1.boundQCVariables A)
    (hp1 : p1 ∈ QC_LANG1.QCWFF A) (hp2 : p2 ∈ QC_LANG1.QCWFF A)
    (heq : allForm3 x1 y1 z1 p1 = allForm3 x2 y2 z2 p2) :
    x1 = x2 ∧ y1 = y2 ∧ z1 = z2 ∧ p1 = p2 := by
  have ⟨hx, ha⟩ := th5 hA (allForm2_mem hA hy1 hz1 hp1) (allForm2_mem hA hy2 hz2 hp2) heq
  have ⟨hy, hz, hp⟩ := th15 hA hz1 hz2 hp1 hp2 ha
  exact ⟨hx, hy, hz, hp⟩

/-- `QC_LANG2:22` (unlabeled): `All(x, y, z, p) = All(t, q) → x = t ∧ All(y, z, p) = q`. -/
theorem th22 {A x y z t p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hy : y ∈ QC_LANG1.boundQCVariables A) (hz : z ∈ QC_LANG1.boundQCVariables A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A)
    (heq : allForm3 x y z p = QC_LANG1.allForm t q) : x = t ∧ allForm2 y z p = q :=
  th5 hA (allForm2_mem hA hy hz hp) hq heq

/-- `QC_LANG2:23` (unlabeled): `All(x, y, z, p) = All(t, s, q) → x = t ∧ y = s ∧ All(z, p) = q`. -/
theorem th23 {A x y z t s p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hy : y ∈ QC_LANG1.boundQCVariables A) (hz : z ∈ QC_LANG1.boundQCVariables A)
    (hs : s ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A)
    (heq : allForm3 x y z p = allForm2 t s q) : x = t ∧ y = s ∧ QC_LANG1.allForm z p = q := by
  have ⟨hx, ha⟩ := th5 hA (allForm2_mem hA hy hz hp) (QC_LANG1.allForm_mem hA hs hq) heq
  have ⟨hys, hzq⟩ := th5 hA (QC_LANG1.allForm_mem hA hz hp) hq ha
  exact ⟨hx, hys, hzq⟩

/-- `QC_LANG2:24` (unlabeled): `Ex(x1, y1, z1, p1) = Ex(x2, y2, z2, p2) → x1 = x2 ∧ y1 = y2 ∧ z1 = z2 ∧ p1 = p2`. -/
theorem th24 {A x1 x2 y1 y2 z1 z2 p1 p2 : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx1 : x1 ∈ QC_LANG1.boundQCVariables A) (hx2 : x2 ∈ QC_LANG1.boundQCVariables A)
    (hy1 : y1 ∈ QC_LANG1.boundQCVariables A) (hy2 : y2 ∈ QC_LANG1.boundQCVariables A)
    (hz1 : z1 ∈ QC_LANG1.boundQCVariables A) (hz2 : z2 ∈ QC_LANG1.boundQCVariables A)
    (hp1 : p1 ∈ QC_LANG1.QCWFF A) (hp2 : p2 ∈ QC_LANG1.QCWFF A)
    (heq : exForm3 x1 y1 z1 p1 = exForm3 x2 y2 z2 p2) :
    x1 = x2 ∧ y1 = y2 ∧ z1 = z2 ∧ p1 = p2 := by
  have ⟨hx, ha⟩ := th13 hA hx1 hx2 (exForm2_mem hA hy1 hz1 hp1) (exForm2_mem hA hy2 hz2 hp2) heq
  have ⟨hy, hz, hp⟩ := th17 hA hy1 hy2 hz1 hz2 hp1 hp2 ha
  exact ⟨hx, hy, hz, hp⟩

/-- `QC_LANG2:25` (unlabeled): `Ex(x, y, z, p) = Ex(t, q) → x = t ∧ Ex(y, z, p) = q`. -/
theorem th25 {A x y z t p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hy : y ∈ QC_LANG1.boundQCVariables A)
    (hz : z ∈ QC_LANG1.boundQCVariables A) (ht : t ∈ QC_LANG1.boundQCVariables A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A)
    (heq : exForm3 x y z p = exForm t q) : x = t ∧ exForm2 y z p = q :=
  th13 hA hx ht (exForm2_mem hA hy hz hp) hq heq

/-- `QC_LANG2:26` (unlabeled): `Ex(x, y, z, p) = Ex(t, s, q) → x = t ∧ y = s ∧ Ex(z, p) = q`. -/
theorem th26 {A x y z t s p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hy : y ∈ QC_LANG1.boundQCVariables A)
    (hz : z ∈ QC_LANG1.boundQCVariables A) (ht : t ∈ QC_LANG1.boundQCVariables A)
    (hs : s ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A)
    (heq : exForm3 x y z p = exForm2 t s q) : x = t ∧ y = s ∧ exForm z p = q := by
  have ⟨hxt, ha⟩ := th13 hA hx ht (exForm2_mem hA hy hz hp) (exForm_mem hA hs hq) heq
  have ⟨hys, hzq⟩ := th13 hA hy hs (exForm_mem hA hz hp) hq ha
  exact ⟨hxt, hys, hzq⟩

/-- `QC_LANG2:27` (unlabeled): `All(x, y, z, p)` is universal with `bound_in = x` and `scope = All(y, z, p)`. -/
theorem th27 {A x y z p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hy : y ∈ QC_LANG1.boundQCVariables A)
    (hz : z ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) :
    QC_LANG1.isUniversal A (allForm3 x y z p) ∧
    QC_LANG1.boundIn A (allForm3 x y z p) = x ∧
    QC_LANG1.theScopeOf A (allForm3 x y z p) = allForm2 y z p :=
  ⟨⟨x, allForm2 y z p, hx, allForm2_mem hA hy hz hp, rfl⟩,
   th7 hA hx (allForm2_mem hA hy hz hp)⟩

-- ============================================================================
-- Section 3: Derived-connective attributes & destructors (Def10-Def18, Th28-Th40)
-- ============================================================================

/-- `QC_LANG2:def 10` (`Def10`): `H is disjunctive`. -/
def isDisjunctive (A H : TarskiSet.{u}) : Prop :=
  ∃ p q, p ∈ QC_LANG1.QCWFF A ∧ q ∈ QC_LANG1.QCWFF A ∧ H = orForm p q

/-- `QC_LANG2:def 11` (`Def11`): `H is conditional`. -/
def isConditional (A H : TarskiSet.{u}) : Prop :=
  ∃ p q, p ∈ QC_LANG1.QCWFF A ∧ q ∈ QC_LANG1.QCWFF A ∧ H = impForm p q

/-- `QC_LANG2:def 12` (`Def12`): `H is biconditional`. -/
def isBiconditional (A H : TarskiSet.{u}) : Prop :=
  ∃ p q, p ∈ QC_LANG1.QCWFF A ∧ q ∈ QC_LANG1.QCWFF A ∧ H = iffForm p q

/-- `QC_LANG2:def 13` (`Def13`): `H is existential`. -/
def isExistential (A H : TarskiSet.{u}) : Prop :=
  ∃ x p, x ∈ QC_LANG1.boundQCVariables A ∧ p ∈ QC_LANG1.QCWFF A ∧ H = exForm x p

/-- `QC_LANG2:28` (unlabeled): `Ex(x, y, p)` and `Ex(x, y, z, p)` are existential. -/
theorem th28 {A x y z p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hy : y ∈ QC_LANG1.boundQCVariables A)
    (hz : z ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) :
    isExistential A (exForm2 x y p) ∧ isExistential A (exForm3 x y z p) :=
  ⟨⟨x, exForm y p, hx, exForm_mem hA hy hp, rfl⟩,
   ⟨x, exForm2 y z p, hx, exForm2_mem hA hy hz hp, rfl⟩⟩

/-- `QC_LANG2:def 14` (`Def14`): `the_left_disjunct_of H`. -/
noncomputable def theLeftDisjunctOf (A H : TarskiSet.{u}) : TarskiSet.{u} :=
  QC_LANG1.theArgumentOf A (QC_LANG1.theLeftArgumentOf A (QC_LANG1.theArgumentOf A H))

/-- `QC_LANG2:def 15` (`Def15`): `the_right_disjunct_of H`. -/
noncomputable def theRightDisjunctOf (A H : TarskiSet.{u}) : TarskiSet.{u} :=
  QC_LANG1.theArgumentOf A (QC_LANG1.theRightArgumentOf A (QC_LANG1.theArgumentOf A H))

/-- `QC_LANG2:def 16` (`Def16`): `the_antecedent_of H`. -/
noncomputable def theAntecedentOf (A H : TarskiSet.{u}) : TarskiSet.{u} :=
  QC_LANG1.theLeftArgumentOf A (QC_LANG1.theArgumentOf A H)

/-- Synonym for `the_right_disjunct_of H`: `the_consequent_of H`. -/
noncomputable abbrev theConsequentOf (A H : TarskiSet.{u}) : TarskiSet.{u} :=
  theRightDisjunctOf A H

/-- `QC_LANG2:def 17` (`Def17`): `the_left_side_of H`. -/
noncomputable def theLeftSideOf (A H : TarskiSet.{u}) : TarskiSet.{u} :=
  theAntecedentOf A (QC_LANG1.theLeftArgumentOf A H)

/-- `QC_LANG2:def 18` (`Def18`): `the_right_side_of H`. -/
noncomputable def theRightSideOf (A H : TarskiSet.{u}) : TarskiSet.{u} :=
  theConsequentOf A (QC_LANG1.theLeftArgumentOf A H)

/-- `QC_LANG2:29` (`Th29`): destructors of `F 'or' G`. -/
theorem th29 {A F G : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hF : F ∈ QC_LANG1.QCWFF A) (hG : G ∈ QC_LANG1.QCWFF A) :
    theLeftDisjunctOf A (orForm F G) = F ∧
    theRightDisjunctOf A (orForm F G) = G ∧
    QC_LANG1.theArgumentOf A (orForm F G) = QC_LANG1.conjForm (QC_LANG1.negForm F) (QC_LANG1.negForm G) := by
  have harg := th1 hA (QC_LANG1.conjForm_mem hA (QC_LANG1.negForm_mem hA hF) (QC_LANG1.negForm_mem hA hG))
  have ⟨hl, hr⟩ := th4 hA (QC_LANG1.negForm_mem hA hF) (QC_LANG1.negForm_mem hA hG)
  exact ⟨by unfold theLeftDisjunctOf; rw [orForm, harg, hl, th1 hA hF],
         by unfold theRightDisjunctOf; rw [orForm, harg, hr, th1 hA hG], harg⟩

/-- `QC_LANG2:30` (`Th30`): destructors of `F => G`. -/
theorem th30 {A F G : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hF : F ∈ QC_LANG1.QCWFF A) (hG : G ∈ QC_LANG1.QCWFF A) :
    theAntecedentOf A (impForm F G) = F ∧
    theConsequentOf A (impForm F G) = G ∧
    QC_LANG1.theArgumentOf A (impForm F G) = QC_LANG1.conjForm F (QC_LANG1.negForm G) := by
  have harg := th1 hA (QC_LANG1.conjForm_mem hA hF (QC_LANG1.negForm_mem hA hG))
  have ⟨hl, hr⟩ := th4 hA hF (QC_LANG1.negForm_mem hA hG)
  exact ⟨by unfold theAntecedentOf; rw [impForm, harg, hl],
         by unfold theConsequentOf theRightDisjunctOf; rw [impForm, harg, hr, th1 hA hG], harg⟩

/-- `QC_LANG2:31` (`Th31`): destructors of `F <=> G`. -/
theorem th31 {A F G : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hF : F ∈ QC_LANG1.QCWFF A) (hG : G ∈ QC_LANG1.QCWFF A) :
    theLeftSideOf A (iffForm F G) = F ∧
    theRightSideOf A (iffForm F G) = G ∧
    QC_LANG1.theLeftArgumentOf A (iffForm F G) = impForm F G ∧
    QC_LANG1.theRightArgumentOf A (iffForm F G) = impForm G F := by
  have ⟨hl, hr⟩ := th4 hA (impForm_mem hA hF hG) (impForm_mem hA hG hF)
  have ⟨ha, hc, _⟩ := th30 hA hF hG
  exact ⟨by unfold theLeftSideOf; rw [iffForm, hl, ha],
         by unfold theRightSideOf; rw [iffForm, hl, hc], hl, hr⟩

/-- `QC_LANG2:32` (unlabeled): `the_argument_of Ex(x, H) = All(x, 'not' H)`. -/
theorem th32 {A x H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hH : H ∈ QC_LANG1.QCWFF A) :
    QC_LANG1.theArgumentOf A (exForm x H) = QC_LANG1.allForm x (QC_LANG1.negForm H) :=
  th1 hA (QC_LANG1.allForm_mem hA hx (QC_LANG1.negForm_mem hA hH))

/-- `QC_LANG2:33` (unlabeled): structure of disjunctive formulas. -/
theorem th33 {A H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hd : isDisjunctive A H) :
    isConditional A H ∧ QC_LANG1.isNegative A H ∧
    QC_LANG1.isConjunctive A (QC_LANG1.theArgumentOf A H) ∧
    QC_LANG1.isNegative A (QC_LANG1.theLeftArgumentOf A (QC_LANG1.theArgumentOf A H)) ∧
    QC_LANG1.isNegative A (QC_LANG1.theRightArgumentOf A (QC_LANG1.theArgumentOf A H)) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := hd
  have harg := (th29 hA hF hG).2.2
  have ⟨hl, hr⟩ := th4 hA (QC_LANG1.negForm_mem hA hF) (QC_LANG1.negForm_mem hA hG)
  exact ⟨⟨QC_LANG1.negForm F, G, QC_LANG1.negForm_mem hA hF, hG, rfl⟩,
         ⟨_, QC_LANG1.conjForm_mem hA (QC_LANG1.negForm_mem hA hF) (QC_LANG1.negForm_mem hA hG), rfl⟩,
         ⟨_, _, QC_LANG1.negForm_mem hA hF, QC_LANG1.negForm_mem hA hG, harg⟩,
         ⟨F, hF, by rw [harg, hl]⟩,
         ⟨G, hG, by rw [harg, hr]⟩⟩

/-- `QC_LANG2:34` (unlabeled): structure of conditional formulas. -/
theorem th34 {A H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hc : isConditional A H) :
    QC_LANG1.isNegative A H ∧
    QC_LANG1.isConjunctive A (QC_LANG1.theArgumentOf A H) ∧
    QC_LANG1.isNegative A (QC_LANG1.theRightArgumentOf A (QC_LANG1.theArgumentOf A H)) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := hc
  have harg := (th30 hA hF hG).2.2
  have ⟨_, hr⟩ := th4 hA hF (QC_LANG1.negForm_mem hA hG)
  exact ⟨⟨_, QC_LANG1.conjForm_mem hA hF (QC_LANG1.negForm_mem hA hG), rfl⟩,
         ⟨F, QC_LANG1.negForm G, hF, QC_LANG1.negForm_mem hA hG, harg⟩,
         ⟨G, hG, by rw [harg, hr]⟩⟩

/-- `QC_LANG2:35` (unlabeled): structure of biconditional formulas. -/
theorem th35 {A H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hb : isBiconditional A H) :
    QC_LANG1.isConjunctive A H ∧
    isConditional A (QC_LANG1.theLeftArgumentOf A H) ∧
    isConditional A (QC_LANG1.theRightArgumentOf A H) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := hb
  have ⟨_, _, hl, hr⟩ := th31 hA hF hG
  exact ⟨⟨impForm F G, impForm G F, impForm_mem hA hF hG, impForm_mem hA hG hF, rfl⟩,
         ⟨F, G, hF, hG, hl⟩, ⟨G, F, hG, hF, hr⟩⟩

/-- `QC_LANG2:36` (unlabeled): structure of existential formulas. -/
theorem th36 {A H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (he : isExistential A H) :
    QC_LANG1.isNegative A H ∧
    QC_LANG1.isUniversal A (QC_LANG1.theArgumentOf A H) ∧
    QC_LANG1.isNegative A (QC_LANG1.theScopeOf A (QC_LANG1.theArgumentOf A H)) := by
  obtain ⟨x, F, hx, hF, rfl⟩ := he
  have harg := th32 hA hx hF
  have ⟨_, hsc⟩ := th7 hA hx (QC_LANG1.negForm_mem hA hF)
  exact ⟨⟨_, QC_LANG1.allForm_mem hA hx (QC_LANG1.negForm_mem hA hF), rfl⟩,
         ⟨x, QC_LANG1.negForm F, hx, QC_LANG1.negForm_mem hA hF, harg⟩,
         ⟨F, hF, by rw [harg, hsc]⟩⟩

/-- `QC_LANG2:37` (unlabeled): `H is disjunctive → H = left_disjunct(H) 'or' right_disjunct(H)`. -/
theorem th37 {A H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hd : isDisjunctive A H) :
    H = orForm (theLeftDisjunctOf A H) (theRightDisjunctOf A H) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := hd
  have ⟨hl, hr, _⟩ := th29 hA hF hG; rw [hl, hr]

/-- `QC_LANG2:38` (unlabeled): `H is conditional → H = antecedent(H) => consequent(H)`. -/
theorem th38 {A H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hc : isConditional A H) :
    H = impForm (theAntecedentOf A H) (theConsequentOf A H) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := hc
  have ⟨ha, hco, _⟩ := th30 hA hF hG; rw [ha, hco]

/-- `QC_LANG2:39` (unlabeled): `H is biconditional → H = left_side(H) <=> right_side(H)`. -/
theorem th39 {A H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hb : isBiconditional A H) :
    H = iffForm (theLeftSideOf A H) (theRightSideOf A H) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := hb
  have ⟨hl, hr, _, _⟩ := th31 hA hF hG; rw [hl, hr]

/-- `QC_LANG2:40` (unlabeled): `H is existential → H = Ex(bound_in arg(H), arg(scope(arg(H))))`. -/
theorem th40 {A H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (he : isExistential A H) :
    H = exForm (QC_LANG1.boundIn A (QC_LANG1.theArgumentOf A H))
               (QC_LANG1.theArgumentOf A (QC_LANG1.theScopeOf A (QC_LANG1.theArgumentOf A H))) := by
  obtain ⟨x, F, hx, hF, rfl⟩ := he
  have harg := th32 hA hx hF
  have ⟨hb, hsc⟩ := th7 hA hx (QC_LANG1.negForm_mem hA hF)
  rw [harg, hb, hsc, th1 hA hF]

-- ============================================================================
-- Section 4: Immediate constituents (Def19, Th41-Th50)
-- ============================================================================

/-- `QC_LANG2:def 19` (`Def19`): `G is_immediate_constituent_of H`. -/
def isImmediateConstituentOf (A G H : TarskiSet.{u}) : Prop :=
  G ∈ QC_LANG1.QCWFF A ∧
  (H = QC_LANG1.negForm G ∨
   (∃ F, F ∈ QC_LANG1.QCWFF A ∧ (H = QC_LANG1.conjForm G F ∨ H = QC_LANG1.conjForm F G)) ∨
   (∃ x, x ∈ QC_LANG1.boundQCVariables A ∧ H = QC_LANG1.allForm x G))

/-- `QC_LANG2:41` (`Th41`): `¬ H is_immediate_constituent_of VERUM(A)`. -/
theorem th41 {A H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    ¬ isImmediateConstituentOf A H (QC_LANG1.VERUM A) := by
  have hd := (QC_LANG1.th20 hA).1
  rintro ⟨hH, h | ⟨F, hF, h | h⟩ | ⟨x, hx, h⟩⟩
  · exact hd (Or.inr (Or.inl ⟨H, hH, h⟩))
  · exact hd (Or.inr (Or.inr (Or.inl ⟨H, F, hH, hF, h⟩)))
  · exact hd (Or.inr (Or.inr (Or.inl ⟨F, H, hF, hH, h⟩)))
  · exact hd (Or.inr (Or.inr (Or.inr ⟨x, H, hx, hH, h⟩)))

/-- `QC_LANG2:42` (`Th42`): `¬ H is_immediate_constituent_of P!V`. -/
theorem th42 {A k P V H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hk : ORDINAL1.isNatural k) (hP : P ∈ QC_LANG1.karyQCPredSymbols k A)
    (hV : QC_LANG1.isQCVariableList k A V) :
    ¬ isImmediateConstituentOf A H (QC_LANG1.predApp P V) := by
  have hd := (QC_LANG1.th20 hA).2
  have hPV : QC_LANG1.predApp P V ∈ QC_LANG1.QCWFF A := (QC_LANG1.th7 hA).2.1 k P V hk hP hV
  have hAt : QC_LANG1.isAtomic A (QC_LANG1.predApp P V) := ⟨k, P, V, hk, hP, hV, rfl⟩
  rintro ⟨hH, h | ⟨F, hF, h | h⟩ | ⟨x, hx, h⟩⟩
  · exact hd ⟨_, hPV, Or.inl ⟨hAt, ⟨H, hH, h⟩⟩⟩
  · exact hd ⟨_, hPV, Or.inr (Or.inl ⟨hAt, ⟨H, F, hH, hF, h⟩⟩)⟩
  · exact hd ⟨_, hPV, Or.inr (Or.inl ⟨hAt, ⟨F, H, hF, hH, h⟩⟩)⟩
  · exact hd ⟨_, hPV, Or.inr (Or.inr (Or.inl ⟨hAt, ⟨x, H, hx, hH, h⟩⟩))⟩

/-- `QC_LANG2:43` (`Th43`): `F is_immediate_constituent_of 'not' H ↔ F = H`. -/
theorem th43 {A F H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hH : H ∈ QC_LANG1.QCWFF A) :
    isImmediateConstituentOf A F (QC_LANG1.negForm H) ↔ F = H := by
  have hd := (QC_LANG1.th20 hA).2
  have hN : QC_LANG1.isNegative A (QC_LANG1.negForm H) := ⟨H, hH, rfl⟩
  have hNW := QC_LANG1.negForm_mem hA hH
  constructor
  · rintro ⟨hF, h | ⟨G, hG, h | h⟩ | ⟨x, hx, h⟩⟩
    · exact (negForm_inj hA hH hF h).symm
    · exact False.elim (hd ⟨_, hNW, Or.inr (Or.inr (Or.inr (Or.inl ⟨hN, ⟨F, G, hF, hG, h⟩⟩)))⟩)
    · exact False.elim (hd ⟨_, hNW, Or.inr (Or.inr (Or.inr (Or.inl ⟨hN, ⟨G, F, hG, hF, h⟩⟩)))⟩)
    · exact False.elim (hd ⟨_, hNW, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hN, ⟨x, F, hx, hF, h⟩⟩))))⟩)
  · rintro rfl; exact ⟨hH, Or.inl rfl⟩

/-- `QC_LANG2:44` (unlabeled): `H is_immediate_constituent_of FALSUM(A) ↔ H = VERUM(A)`. -/
theorem th44 {A H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    isImmediateConstituentOf A H (FALSUM A) ↔ H = QC_LANG1.VERUM A :=
  th43 hA (QC_LANG1.VERUM_mem hA)

/-- `QC_LANG2:45` (`Th45`): `F is_immediate_constituent_of G '&' H ↔ F = G ∨ F = H`. -/
theorem th45 {A F G H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hG : G ∈ QC_LANG1.QCWFF A) (hH : H ∈ QC_LANG1.QCWFF A) :
    isImmediateConstituentOf A F (QC_LANG1.conjForm G H) ↔ F = G ∨ F = H := by
  have hd := (QC_LANG1.th20 hA).2
  have hC : QC_LANG1.isConjunctive A (QC_LANG1.conjForm G H) := ⟨G, H, hG, hH, rfl⟩
  have hCW := QC_LANG1.conjForm_mem hA hG hH
  constructor
  · rintro ⟨hF, h | ⟨K, hK, h | h⟩ | ⟨x, hx, h⟩⟩
    · exact False.elim (hd ⟨_, hCW, Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨F, hF, h⟩, hC⟩)))⟩)
    · exact Or.inl (th2 hA hG hH hF hK h).1.symm
    · exact Or.inr (th2 hA hG hH hK hF h).2.symm
    · exact False.elim (hd ⟨_, hCW, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hC, ⟨x, F, hx, hF, h⟩⟩))))⟩)
  · rintro (rfl | rfl)
    · exact ⟨hG, Or.inr (Or.inl ⟨H, hH, Or.inl rfl⟩)⟩
    · exact ⟨hH, Or.inr (Or.inl ⟨G, hG, Or.inr rfl⟩)⟩

/-- `QC_LANG2:46` (`Th46`): `F is_immediate_constituent_of All(x, H) ↔ F = H`. -/
theorem th46 {A x F H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hH : H ∈ QC_LANG1.QCWFF A) :
    isImmediateConstituentOf A F (QC_LANG1.allForm x H) ↔ F = H := by
  have hd := (QC_LANG1.th20 hA).2
  have hU : QC_LANG1.isUniversal A (QC_LANG1.allForm x H) := ⟨x, H, hx, hH, rfl⟩
  have hUW := QC_LANG1.allForm_mem hA hx hH
  constructor
  · rintro ⟨hF, h | ⟨K, hK, h | h⟩ | ⟨y, _, h⟩⟩
    · exact False.elim (hd ⟨_, hUW, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨F, hF, h⟩, hU⟩))))⟩)
    · exact False.elim (hd ⟨_, hUW, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨F, K, hF, hK, h⟩, hU⟩))))⟩)
    · exact False.elim (hd ⟨_, hUW, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨K, F, hK, hF, h⟩, hU⟩))))⟩)
    · exact (th5 hA hH hF h).2.symm
  · rintro rfl; exact ⟨hH, Or.inr (Or.inr ⟨x, hx, rfl⟩)⟩

/-- `QC_LANG2:47` (`Th47`): `H is atomic → ¬ F is_immediate_constituent_of H`. -/
theorem th47 {A F H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hAt : QC_LANG1.isAtomic A H) :
    ¬ isImmediateConstituentOf A F H := by
  obtain ⟨k, P, V, hk, hP, hV, rfl⟩ := hAt; exact th42 hA hk hP hV

/-- `QC_LANG2:48` (`Th48`): `H is negative → (F is_immediate_constituent_of H ↔ F = the_argument_of H)`. -/
theorem th48 {A F H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hNeg : QC_LANG1.isNegative A H) :
    isImmediateConstituentOf A F H ↔ F = QC_LANG1.theArgumentOf A H := by
  have ⟨hW, hEq⟩ := QC_LANG1.def24 hNeg; have := th43 hA (F := F) hW; rwa [← hEq] at this

/-- `QC_LANG2:49` (`Th49`): `H is conjunctive → (F is_immediate_constituent_of H ↔ F = left(H) ∨ F = right(H))`. -/
theorem th49 {A F H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hConj : QC_LANG1.isConjunctive A H) :
    isImmediateConstituentOf A F H ↔
    F = QC_LANG1.theLeftArgumentOf A H ∨ F = QC_LANG1.theRightArgumentOf A H := by
  have ⟨hlW, hrW, hEq⟩ := QC_LANG1.def25_26 hConj
  have := th45 hA (F := F) hlW hrW; rwa [← hEq] at this

/-- `QC_LANG2:50` (`Th50`): `H is universal → (F is_immediate_constituent_of H ↔ F = the_scope_of H)`. -/
theorem th50 {A F H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hUniv : QC_LANG1.isUniversal A H) :
    isImmediateConstituentOf A F H ↔ F = QC_LANG1.theScopeOf A H := by
  have ⟨hb, hsW, hEq⟩ := QC_LANG1.def27_28 hUniv
  have := th46 hA (F := F) hb hsW; rwa [← hEq] at this

-- ============================================================================
-- Section 5: Subformulas & proper subformulas (Def20-Def21, Th51-Th81)
-- ============================================================================

/-- `QC_LANG2:def 20` (`Def20`): `G is_subformula_of H` (reflexive-transitive closure of immediate constituent). -/
inductive isSubformulaOf (A : TarskiSet.{u}) : TarskiSet.{u} → TarskiSet.{u} → Prop where
  | refl (H : TarskiSet.{u}) : isSubformulaOf A H H
  | step {G M H : TarskiSet.{u}} :
      isSubformulaOf A G M → isImmediateConstituentOf A M H → isSubformulaOf A G H

/-- `QC_LANG2:def 21` (`Def21`): `H is_proper_subformula_of F`. -/
def isProperSubformulaOf (A H F : TarskiSet.{u}) : Prop :=
  isSubformulaOf A H F ∧ H ≠ F

theorem isSubformulaOf_mem {A G H : TarskiSet.{u}} (hH : H ∈ QC_LANG1.QCWFF A)
    (hsub : isSubformulaOf A G H) : G ∈ QC_LANG1.QCWFF A := by
  induction hsub with
  | refl => exact hH
  | step _ hic ih => exact ih hic.1

/-- `QC_LANG2:51` (`Th51`): `H is_immediate_constituent_of F → len @H < len @F`. -/
theorem th51 {A H F : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hF : F ∈ QC_LANG1.QCWFF A) (hic : isImmediateConstituentOf A H F) :
    FINSEQ_1.len H <ᵉ FINSEQ_1.len F := by
  rcases QC_LANG1.th9 hA hF with rfl | ⟨k, P, V, hk, hP, hV, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, q, hp, hq, rfl⟩ | ⟨x, p, hx, hp, rfl⟩
  · exact False.elim (th41 hA hic)
  · exact False.elim (th42 hA hk hP hV hic)
  · have hHp := (th43 hA hp).mp hic; subst hHp
    have h1 := QC_LANG1.th14 hA ⟨H, hp, rfl⟩
    rwa [th1 hA hp] at h1
  · rcases (th45 hA hp hq).mp hic with rfl | rfl
    · have h1 := (QC_LANG1.th15 hA ⟨H, q, hp, hq, rfl⟩).1
      rwa [(th4 hA hp hq).1] at h1
    · have h1 := (QC_LANG1.th15 hA ⟨p, H, hp, hq, rfl⟩).2
      rwa [(th4 hA hp hq).2] at h1
  · have hHp := (th46 hA hx hp).mp hic; subst hHp
    have h1 := QC_LANG1.th16 hA ⟨x, H, hx, hp, rfl⟩
    rwa [(th7 hA hx hp).2] at h1

/-- `QC_LANG2:52` (`Th52`): `H is_immediate_constituent_of F → H is_subformula_of F`. -/
theorem th52 {A H F : TarskiSet.{u}} (hic : isImmediateConstituentOf A H F) :
    isSubformulaOf A H F :=
  isSubformulaOf.step (isSubformulaOf.refl H) hic

/-- `QC_LANG2:53` (`Th53`): `H is_immediate_constituent_of F → H is_proper_subformula_of F`. -/
theorem th53 {A H F : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hF : F ∈ QC_LANG1.QCWFF A) (hic : isImmediateConstituentOf A H F) :
    isProperSubformulaOf A H F :=
  ⟨th52 hic, fun heq => lt_irrefl_nat (heq ▸ th51 hA hF hic)⟩

/-- `QC_LANG2:54` (`Th54`): `H is_proper_subformula_of F → len @H < len @F`. -/
theorem th54 {A H F : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hF : F ∈ QC_LANG1.QCWFF A) (hp : isProperSubformulaOf A H F) :
    FINSEQ_1.len H <ᵉ FINSEQ_1.len F := by
  obtain ⟨hsub, hne⟩ := hp
  revert hF hne
  induction hsub with
  | refl => intro _ hne; exact False.elim (hne rfl)
  | @step M K hGM hMK ih =>
    intro hK _
    have hMK_lt := th51 hA hK hMK
    by_cases hEq : H = M
    · rwa [hEq]
    · have hGM_lt := ih hMK.1 hEq
      exact lt_trans_nat
        (FINSEQ_1.len_isNatural (QC_LANG1.QCWFF_isFinSeq hA (isSubformulaOf_mem hMK.1 hGM)).1)
        (FINSEQ_1.len_isNatural (QC_LANG1.QCWFF_isFinSeq hA hMK.1).1)
        (FINSEQ_1.len_isNatural (QC_LANG1.QCWFF_isFinSeq hA hK).1)
        hGM_lt hMK_lt

/-- `QC_LANG2:55` (`Th55`): `H is_proper_subformula_of F → ∃ G, G is_immediate_constituent_of F`. -/
theorem th55 {A H F : TarskiSet.{u}} (hp : isProperSubformulaOf A H F) :
    ∃ G, isImmediateConstituentOf A G F := by
  obtain ⟨hsub, hne⟩ := hp
  cases hsub with
  | refl => exact False.elim (hne rfl)
  | step _ hMF => exact ⟨_, hMF⟩

/-- `QC_LANG2:57` (`Th57`): transitivity of `is_subformula_of`. -/
theorem th57 {A F G H : TarskiSet.{u}}
    (hFG : isSubformulaOf A F G) (hGH : isSubformulaOf A G H) :
    isSubformulaOf A F H := by
  induction hGH with
  | refl => exact hFG
  | step _ hMK ih => exact isSubformulaOf.step ih hMK

/-- `QC_LANG2:56` (`Th56`): transitivity of `is_proper_subformula_of`. -/
theorem th56 {A F G H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hH : H ∈ QC_LANG1.QCWFF A)
    (hFG : isProperSubformulaOf A F G) (hGH : isProperSubformulaOf A G H) :
    isProperSubformulaOf A F H :=
  ⟨th57 hFG.1 hGH.1, fun heq => by
    have hG := isSubformulaOf_mem hH hGH.1
    have h1 := th54 hA hG hFG
    have h2 := th54 hA hH hGH
    have h3 := lt_trans_nat
      (FINSEQ_1.len_isNatural (QC_LANG1.QCWFF_isFinSeq hA (isSubformulaOf_mem hG hFG.1)).1)
      (FINSEQ_1.len_isNatural (QC_LANG1.QCWFF_isFinSeq hA hG).1)
      (FINSEQ_1.len_isNatural (QC_LANG1.QCWFF_isFinSeq hA hH).1) h1 h2
    exact lt_irrefl_nat (heq ▸ h3)⟩

/-- `QC_LANG2:58` (`Th58`): antisymmetry of `is_subformula_of`. -/
theorem th58 {A G H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hG : G ∈ QC_LANG1.QCWFF A) (hH : H ∈ QC_LANG1.QCWFF A)
    (hGH : isSubformulaOf A G H) (hHG : isSubformulaOf A H G) : G = H :=
  Classical.byContradiction fun hne => by
    have h1 := th54 hA hH ⟨hGH, hne⟩
    have h2 := th54 hA hG ⟨hHG, fun h => hne h.symm⟩
    exact lt_irrefl_nat (lt_trans_nat
      (FINSEQ_1.len_isNatural (QC_LANG1.QCWFF_isFinSeq hA hG).1)
      (FINSEQ_1.len_isNatural (QC_LANG1.QCWFF_isFinSeq hA hH).1)
      (FINSEQ_1.len_isNatural (QC_LANG1.QCWFF_isFinSeq hA hG).1) h1 h2)

/-- `QC_LANG2:59` (`Th59`): `¬ (G is_proper_subformula_of H ∧ H is_subformula_of G)`. -/
theorem th59 {A G H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hG : G ∈ QC_LANG1.QCWFF A) (hH : H ∈ QC_LANG1.QCWFF A) :
    ¬ (isProperSubformulaOf A G H ∧ isSubformulaOf A H G) :=
  fun ⟨hp, hHG⟩ => hp.2 (th58 hA hG hH hp.1 hHG)

/-- `QC_LANG2:60` (unlabeled): `¬ (G is_proper_subformula_of H ∧ H is_proper_subformula_of G)`. -/
theorem th60 {A G H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hG : G ∈ QC_LANG1.QCWFF A) (hH : H ∈ QC_LANG1.QCWFF A) :
    ¬ (isProperSubformulaOf A G H ∧ isProperSubformulaOf A H G) :=
  fun ⟨h1, h2⟩ => th59 hA hG hH ⟨h1, h2.1⟩

/-- `QC_LANG2:61` (`Th61`): `¬ (G is_subformula_of H ∧ H is_immediate_constituent_of G)`. -/
theorem th61 {A G H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hG : G ∈ QC_LANG1.QCWFF A) (hH : H ∈ QC_LANG1.QCWFF A) :
    ¬ (isSubformulaOf A G H ∧ isImmediateConstituentOf A H G) :=
  fun ⟨hGH, hic⟩ => th59 hA hH hG ⟨th53 hA hG hic, hGH⟩

/-- `QC_LANG2:62` (`Th62`): `¬ (G is_proper_subformula_of H ∧ H is_immediate_constituent_of G)`. -/
theorem th62 {A G H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hG : G ∈ QC_LANG1.QCWFF A) (hH : H ∈ QC_LANG1.QCWFF A) :
    ¬ (isProperSubformulaOf A G H ∧ isImmediateConstituentOf A H G) :=
  fun ⟨hp, hic⟩ => th61 hA hG hH ⟨hp.1, hic⟩

/-- `QC_LANG2:63` (`Th63`): mixed transitivity yielding `F is_proper_subformula_of H`. -/
theorem th63 {A F G H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hH : H ∈ QC_LANG1.QCWFF A)
    (h : (isProperSubformulaOf A F G ∧ isSubformulaOf A G H) ∨
         (isSubformulaOf A F G ∧ isProperSubformulaOf A G H) ∨
         (isSubformulaOf A F G ∧ isImmediateConstituentOf A G H) ∨
         (isImmediateConstituentOf A F G ∧ isSubformulaOf A G H) ∨
         (isProperSubformulaOf A F G ∧ isImmediateConstituentOf A G H) ∨
         (isImmediateConstituentOf A F G ∧ isProperSubformulaOf A G H)) :
    isProperSubformulaOf A F H := by
  have hsub : isSubformulaOf A F H := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact th57 h1.1 h2
    · exact th57 h1 h2.1
    · exact th57 h1 (th52 h2)
    · exact th57 (th52 h1) h2
    · exact th57 h1.1 (th52 h2)
    · exact th57 (th52 h1) h2.1
  refine ⟨hsub, fun heq => ?_⟩
  subst heq
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact th59 hA hH (isSubformulaOf_mem hH h2) ⟨h1, h2⟩
  · exact th59 hA (isSubformulaOf_mem hH h2.1) hH ⟨h2, h1⟩
  · exact th61 hA hH h2.1 ⟨h1, h2⟩
  · exact th61 hA (isSubformulaOf_mem hH h2) hH ⟨h2, h1⟩
  · exact th62 hA hH h2.1 ⟨h1, h2⟩
  · exact th62 hA (isSubformulaOf_mem hH h2.1) hH ⟨h2, h1⟩

/-- `QC_LANG2:64` (`Th64`): `¬ F is_proper_subformula_of VERUM(A)`. -/
theorem th64 {A F : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    ¬ isProperSubformulaOf A F (QC_LANG1.VERUM A) :=
  fun hp => by obtain ⟨G, hG⟩ := th55 hp; exact th41 hA hG

/-- `QC_LANG2:65` (`Th65`): `¬ F is_proper_subformula_of P!V`. -/
theorem th65 {A k P V F : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hk : ORDINAL1.isNatural k) (hP : P ∈ QC_LANG1.karyQCPredSymbols k A)
    (hV : QC_LANG1.isQCVariableList k A V) :
    ¬ isProperSubformulaOf A F (QC_LANG1.predApp P V) :=
  fun hp => by obtain ⟨G, hG⟩ := th55 hp; exact th42 hA hk hP hV hG

/-- `QC_LANG2:66` (`Th66`): `F is_subformula_of H ↔ F is_proper_subformula_of 'not' H`. -/
theorem th66 {A F H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hH : H ∈ QC_LANG1.QCWFF A) :
    isSubformulaOf A F H ↔ isProperSubformulaOf A F (QC_LANG1.negForm H) := by
  constructor
  · intro hFH
    exact th63 hA (QC_LANG1.negForm_mem hA hH) (Or.inr (Or.inr (Or.inl ⟨hFH, (th43 hA hH).mpr rfl⟩)))
  · rintro ⟨hsub, hne⟩
    cases hsub with
    | refl => exact False.elim (hne rfl)
    | step hFM hM =>
      have hMH := (th43 hA hH).mp hM; rwa [← hMH]

/-- `QC_LANG2:67` (unlabeled): `'not' F is_subformula_of H → F is_proper_subformula_of H`. -/
theorem th67 {A F H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hF : F ∈ QC_LANG1.QCWFF A) (hH : H ∈ QC_LANG1.QCWFF A)
    (h : isSubformulaOf A (QC_LANG1.negForm F) H) : isProperSubformulaOf A F H :=
  th63 hA hH (Or.inl ⟨(th66 hA hF).mp (isSubformulaOf.refl F), h⟩)

/-- `QC_LANG2:68` (unlabeled): `F is_proper_subformula_of FALSUM(A) ↔ F is_subformula_of VERUM(A)`. -/
theorem th68 {A F : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    isProperSubformulaOf A F (FALSUM A) ↔ isSubformulaOf A F (QC_LANG1.VERUM A) :=
  (th66 hA (QC_LANG1.VERUM_mem hA)).symm

/-- `QC_LANG2:69` (`Th69`): `F is_subformula_of G ∨ F is_subformula_of H ↔ F is_proper_subformula_of G '&' H`. -/
theorem th69 {A F G H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hG : G ∈ QC_LANG1.QCWFF A) (hH : H ∈ QC_LANG1.QCWFF A) :
    (isSubformulaOf A F G ∨ isSubformulaOf A F H) ↔
    isProperSubformulaOf A F (QC_LANG1.conjForm G H) := by
  constructor
  · rintro (hFG | hFH)
    · exact th63 hA (QC_LANG1.conjForm_mem hA hG hH)
        (Or.inr (Or.inr (Or.inl ⟨hFG, (th45 hA hG hH).mpr (Or.inl rfl)⟩)))
    · exact th63 hA (QC_LANG1.conjForm_mem hA hG hH)
        (Or.inr (Or.inr (Or.inl ⟨hFH, (th45 hA hG hH).mpr (Or.inr rfl)⟩)))
  · rintro ⟨hsub, hne⟩
    cases hsub with
    | refl => exact False.elim (hne rfl)
    | step hFM hM =>
      rcases (th45 hA hG hH).mp hM with rfl | rfl
      · exact Or.inl hFM
      · exact Or.inr hFM

/-- `QC_LANG2:70` (unlabeled): `F '&' G is_subformula_of H → F is_proper_subformula_of H ∧ G is_proper_subformula_of H`. -/
theorem th70 {A F G H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hF : F ∈ QC_LANG1.QCWFF A) (hG : G ∈ QC_LANG1.QCWFF A) (hH : H ∈ QC_LANG1.QCWFF A)
    (h : isSubformulaOf A (QC_LANG1.conjForm F G) H) :
    isProperSubformulaOf A F H ∧ isProperSubformulaOf A G H :=
  ⟨th63 hA hH (Or.inl ⟨(th69 hA hF hG).mp (Or.inl (isSubformulaOf.refl F)), h⟩),
   th63 hA hH (Or.inl ⟨(th69 hA hF hG).mp (Or.inr (isSubformulaOf.refl G)), h⟩)⟩

/-- `QC_LANG2:71` (`Th71`): `F is_subformula_of H ↔ F is_proper_subformula_of All(x, H)`. -/
theorem th71 {A x F H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hH : H ∈ QC_LANG1.QCWFF A) :
    isSubformulaOf A F H ↔ isProperSubformulaOf A F (QC_LANG1.allForm x H) := by
  constructor
  · intro hFH
    exact th63 hA (QC_LANG1.allForm_mem hA hx hH)
      (Or.inr (Or.inr (Or.inl ⟨hFH, (th46 hA hx hH).mpr rfl⟩)))
  · rintro ⟨hsub, hne⟩
    cases hsub with
    | refl => exact False.elim (hne rfl)
    | step hFM hM =>
      have hMH := (th46 hA hx hH).mp hM; rwa [← hMH]

/-- `QC_LANG2:72` (unlabeled): `All(x, H) is_subformula_of F → H is_proper_subformula_of F`. -/
theorem th72 {A x H F : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hH : H ∈ QC_LANG1.QCWFF A) (hF : F ∈ QC_LANG1.QCWFF A)
    (h : isSubformulaOf A (QC_LANG1.allForm x H) F) : isProperSubformulaOf A H F :=
  th63 hA hF (Or.inl ⟨(th71 hA hx hH).mp (isSubformulaOf.refl H), h⟩)

/-- `QC_LANG2:73` (unlabeled): proper subformulas of `F => G`. -/
theorem th73 {A F G : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hF : F ∈ QC_LANG1.QCWFF A) (hG : G ∈ QC_LANG1.QCWFF A) :
    isProperSubformulaOf A (QC_LANG1.conjForm F (QC_LANG1.negForm G)) (impForm F G) ∧
    isProperSubformulaOf A F (impForm F G) ∧
    isProperSubformulaOf A (QC_LANG1.negForm G) (impForm F G) ∧
    isProperSubformulaOf A G (impForm F G) := by
  have h1 : isProperSubformulaOf A (QC_LANG1.conjForm F (QC_LANG1.negForm G)) (impForm F G) :=
    (th66 hA (QC_LANG1.conjForm_mem hA hF (QC_LANG1.negForm_mem hA hG))).mp (isSubformulaOf.refl _)
  have h2 : isProperSubformulaOf A F (impForm F G) :=
    th56 hA (impForm_mem hA hF hG) ((th69 hA hF (QC_LANG1.negForm_mem hA hG)).mp (Or.inl (isSubformulaOf.refl _))) h1
  have h3 : isProperSubformulaOf A (QC_LANG1.negForm G) (impForm F G) :=
    th56 hA (impForm_mem hA hF hG) ((th69 hA hF (QC_LANG1.negForm_mem hA hG)).mp (Or.inr (isSubformulaOf.refl _))) h1
  have h4 : isProperSubformulaOf A G (impForm F G) :=
    th56 hA (impForm_mem hA hF hG) ((th66 hA hG).mp (isSubformulaOf.refl _)) h3
  exact ⟨h1, h2, h3, h4⟩

/-- `QC_LANG2:74` (unlabeled): proper subformulas of `F 'or' G`. -/
theorem th74 {A F G : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hF : F ∈ QC_LANG1.QCWFF A) (hG : G ∈ QC_LANG1.QCWFF A) :
    isProperSubformulaOf A (QC_LANG1.conjForm (QC_LANG1.negForm F) (QC_LANG1.negForm G)) (orForm F G) ∧
    isProperSubformulaOf A (QC_LANG1.negForm F) (orForm F G) ∧
    isProperSubformulaOf A (QC_LANG1.negForm G) (orForm F G) ∧
    isProperSubformulaOf A F (orForm F G) ∧
    isProperSubformulaOf A G (orForm F G) := by
  have h1 := (th73 hA (QC_LANG1.negForm_mem hA hF) hG)
  exact ⟨h1.1, h1.2.1, h1.2.2.1,
         th56 hA (orForm_mem hA hF hG) ((th66 hA hF).mp (isSubformulaOf.refl _)) h1.2.1,
         h1.2.2.2⟩

/-- `QC_LANG2:75` (unlabeled): `H is atomic → ¬ F is_proper_subformula_of H`. -/
theorem th75 {A F H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hAt : QC_LANG1.isAtomic A H) : ¬ isProperSubformulaOf A F H := by
  obtain ⟨k, P, V, hk, hP, hV, rfl⟩ := hAt; exact th65 hA hk hP hV

/-- `QC_LANG2:76` (unlabeled): `H is negative → the_argument_of H is_proper_subformula_of H`. -/
theorem th76 {A H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hNeg : QC_LANG1.isNegative A H) :
    isProperSubformulaOf A (QC_LANG1.theArgumentOf A H) H := by
  have ⟨hW, hEq⟩ := QC_LANG1.def24 hNeg
  exact th53 hA (hEq ▸ QC_LANG1.negForm_mem hA hW) ((th48 hA hNeg).mpr rfl)

/-- `QC_LANG2:77` (unlabeled): `H is conjunctive → left(H), right(H) are proper subformulas of H`. -/
theorem th77 {A H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hConj : QC_LANG1.isConjunctive A H) :
    isProperSubformulaOf A (QC_LANG1.theLeftArgumentOf A H) H ∧
    isProperSubformulaOf A (QC_LANG1.theRightArgumentOf A H) H := by
  have ⟨hlW, hrW, hEq⟩ := QC_LANG1.def25_26 hConj
  have hHW : H ∈ QC_LANG1.QCWFF A := hEq ▸ QC_LANG1.conjForm_mem hA hlW hrW
  exact ⟨th53 hA hHW ((th49 hA hConj).mpr (Or.inl rfl)),
         th53 hA hHW ((th49 hA hConj).mpr (Or.inr rfl))⟩

/-- `QC_LANG2:78` (unlabeled): `H is universal → the_scope_of H is_proper_subformula_of H`. -/
theorem th78 {A H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hUniv : QC_LANG1.isUniversal A H) :
    isProperSubformulaOf A (QC_LANG1.theScopeOf A H) H := by
  have ⟨hb, hsW, hEq⟩ := QC_LANG1.def27_28 hUniv
  exact th53 hA (hEq ▸ QC_LANG1.allForm_mem hA hb hsW) ((th50 hA hUniv).mpr rfl)

/-- `QC_LANG2:79` (`Th79`): `H is_subformula_of VERUM(A) ↔ H = VERUM(A)`. -/
theorem th79 {A H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    isSubformulaOf A H (QC_LANG1.VERUM A) ↔ H = QC_LANG1.VERUM A :=
  ⟨fun h => Classical.byContradiction fun hne => th64 hA ⟨h, hne⟩, fun h => h ▸ isSubformulaOf.refl _⟩

/-- `QC_LANG2:80` (`Th80`): `H is_subformula_of P!V ↔ H = P!V`. -/
theorem th80 {A k P V H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hk : ORDINAL1.isNatural k) (hP : P ∈ QC_LANG1.karyQCPredSymbols k A)
    (hV : QC_LANG1.isQCVariableList k A V) :
    isSubformulaOf A H (QC_LANG1.predApp P V) ↔ H = QC_LANG1.predApp P V :=
  ⟨fun h => Classical.byContradiction fun hne => th65 hA hk hP hV ⟨h, hne⟩, fun h => h ▸ isSubformulaOf.refl _⟩

/-- `QC_LANG2:81` (`Th81`): `H is_subformula_of FALSUM(A) ↔ H = FALSUM(A) ∨ H = VERUM(A)`. -/
theorem th81 {A H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    isSubformulaOf A H (FALSUM A) ↔ H = FALSUM A ∨ H = QC_LANG1.VERUM A := by
  constructor
  · intro h
    by_cases heq : H = FALSUM A
    · exact Or.inl heq
    · exact Or.inr ((th79 hA).mp ((th68 hA).mp ⟨h, heq⟩))
  · rintro (rfl | rfl)
    · exact isSubformulaOf.refl _
    · exact th52 ((th44 hA).mpr rfl)

-- ============================================================================
-- Section 6: Subformulae H (Def22, Th82-Th98)
-- ============================================================================

/-- `QC_LANG2:def 22` (`Def22`): `Subformulae H = { F ∈ QC-WFF(A) | F is_subformula_of H }`. -/
noncomputable def Subformulae (A H : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (QC_LANG1.QCWFF A) (fun F => isSubformulaOf A F H))

theorem def22 {A H a : TarskiSet.{u}} (hH : H ∈ QC_LANG1.QCWFF A) :
    a ∈ Subformulae A H ↔ isSubformulaOf A a H := by
  unfold Subformulae
  rw [Classical.choose_spec (XBOOLE_0.sch_separation (QC_LANG1.QCWFF A) (fun F => isSubformulaOf A F H))]
  exact ⟨And.right, fun h => ⟨isSubformulaOf_mem hH h, h⟩⟩

/-- `QC_LANG2:82` (`Th82`): `G ∈ Subformulae H → G is_subformula_of H`. -/
theorem th82 {A G H : TarskiSet.{u}} (hH : H ∈ QC_LANG1.QCWFF A) (hG : G ∈ Subformulae A H) :
    isSubformulaOf A G H := (def22 hH).mp hG

/-- `QC_LANG2:83` (`Th83`): `F is_subformula_of H → Subformulae F ⊆ Subformulae H`. -/
theorem th83 {A F H : TarskiSet.{u}} (hH : H ∈ QC_LANG1.QCWFF A) (hFH : isSubformulaOf A F H) :
    Subformulae A F ⊆ Subformulae A H := fun _ hx =>
  (def22 hH).mpr (th57 ((def22 (isSubformulaOf_mem hH hFH)).mp hx) hFH)

/-- `QC_LANG2:84` (unlabeled): `G ∈ Subformulae H → Subformulae G ⊆ Subformulae H`. -/
theorem th84 {A G H : TarskiSet.{u}} (hH : H ∈ QC_LANG1.QCWFF A) (hG : G ∈ Subformulae A H) :
    Subformulae A G ⊆ Subformulae A H := th83 hH (th82 hH hG)

/-- `QC_LANG2:85` (`Th85`): `Subformulae VERUM(A) = { VERUM(A) }`. -/
theorem th85 {A : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    Subformulae A (QC_LANG1.VERUM A) = TARSKI.singleton (QC_LANG1.VERUM A) :=
  TARSKI.th1 fun x => by rw [def22 (QC_LANG1.VERUM_mem hA), TARSKI.def1, th79 hA]

/-- `QC_LANG2:86` (`Th86`): `Subformulae (P!V) = { P!V }`. -/
theorem th86 {A k P V : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hk : ORDINAL1.isNatural k) (hP : P ∈ QC_LANG1.karyQCPredSymbols k A)
    (hV : QC_LANG1.isQCVariableList k A V) :
    Subformulae A (QC_LANG1.predApp P V) = TARSKI.singleton (QC_LANG1.predApp P V) :=
  TARSKI.th1 fun x => by
    have hPV : QC_LANG1.predApp P V ∈ QC_LANG1.QCWFF A := (QC_LANG1.th7 hA).2.1 k P V hk hP hV
    rw [def22 hPV, TARSKI.def1, th80 hA hk hP hV]

/-- `QC_LANG2:87` (unlabeled): `Subformulae FALSUM(A) = { VERUM(A), FALSUM(A) }`. -/
theorem th87 {A : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    Subformulae A (FALSUM A) = TARSKI.upair (QC_LANG1.VERUM A) (FALSUM A) :=
  TARSKI.th1 fun x => by
    rw [def22 (FALSUM_mem hA), TARSKI.def2, th81 hA]; exact ⟨Or.symm, Or.symm⟩

/-- `QC_LANG2:88` (`Th88`): `Subformulae ('not' H) = Subformulae H ∪ { 'not' H }`. -/
theorem th88 {A H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hH : H ∈ QC_LANG1.QCWFF A) :
    Subformulae A (QC_LANG1.negForm H) =
      XBOOLE_0.unionSet (Subformulae A H) (TARSKI.singleton (QC_LANG1.negForm H)) :=
  TARSKI.th1 fun x => by
    rw [def22 (QC_LANG1.negForm_mem hA hH), XBOOLE_0.unionSet_iff, def22 hH, TARSKI.def1]
    constructor
    · intro hx
      by_cases heq : x = QC_LANG1.negForm H
      · exact Or.inr heq
      · exact Or.inl ((th66 hA hH).mpr ⟨hx, heq⟩)
    · rintro (hx | rfl)
      · exact ((th66 hA hH).mp hx).1
      · exact isSubformulaOf.refl _

/-- `QC_LANG2:89` (`Th89`): `Subformulae (H '&' F) = Subformulae H ∪ Subformulae F ∪ { H '&' F }`. -/
theorem th89 {A H F : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hH : H ∈ QC_LANG1.QCWFF A) (hF : F ∈ QC_LANG1.QCWFF A) :
    Subformulae A (QC_LANG1.conjForm H F) =
      XBOOLE_0.unionSet (XBOOLE_0.unionSet (Subformulae A H) (Subformulae A F))
        (TARSKI.singleton (QC_LANG1.conjForm H F)) :=
  TARSKI.th1 fun x => by
    rw [def22 (QC_LANG1.conjForm_mem hA hH hF), XBOOLE_0.unionSet_iff, XBOOLE_0.unionSet_iff,
        def22 hH, def22 hF, TARSKI.def1]
    constructor
    · intro hx
      by_cases heq : x = QC_LANG1.conjForm H F
      · exact Or.inr heq
      · exact Or.inl ((th69 hA hH hF).mpr ⟨hx, heq⟩)
    · rintro ((hx | hx) | rfl)
      · exact ((th69 hA hH hF).mp (Or.inl hx)).1
      · exact ((th69 hA hH hF).mp (Or.inr hx)).1
      · exact isSubformulaOf.refl _

/-- `QC_LANG2:90` (`Th90`): `Subformulae All(x, H) = Subformulae H ∪ { All(x, H) }`. -/
theorem th90 {A x H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hH : H ∈ QC_LANG1.QCWFF A) :
    Subformulae A (QC_LANG1.allForm x H) =
      XBOOLE_0.unionSet (Subformulae A H) (TARSKI.singleton (QC_LANG1.allForm x H)) :=
  TARSKI.th1 fun y => by
    rw [def22 (QC_LANG1.allForm_mem hA hx hH), XBOOLE_0.unionSet_iff, def22 hH, TARSKI.def1]
    constructor
    · intro hy
      by_cases heq : y = QC_LANG1.allForm x H
      · exact Or.inr heq
      · exact Or.inl ((th71 hA hx hH).mpr ⟨hy, heq⟩)
    · rintro (hy | rfl)
      · exact ((th71 hA hx hH).mp hy).1
      · exact isSubformulaOf.refl _

/-- `QC_LANG2:91` (`Th91`): `Subformulae (F => G) = Subformulae F ∪ Subformulae G ∪ { 'not' G, F '&' 'not' G, F => G }`. -/
theorem th91 {A F G : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hF : F ∈ QC_LANG1.QCWFF A) (hG : G ∈ QC_LANG1.QCWFF A) :
    Subformulae A (impForm F G) =
      XBOOLE_0.unionSet (XBOOLE_0.unionSet (Subformulae A F) (Subformulae A G))
        (ENUMSET1.enumset3 (QC_LANG1.negForm G) (QC_LANG1.conjForm F (QC_LANG1.negForm G)) (impForm F G)) := by
  have h1 := th88 hA (QC_LANG1.conjForm_mem hA hF (QC_LANG1.negForm_mem hA hG))
  have h2 := th89 hA hF (QC_LANG1.negForm_mem hA hG)
  have h3 := th88 hA hG
  apply TARSKI.th1; intro x
  rw [impForm, h1, h2, h3]
  simp only [XBOOLE_0.unionSet_iff, TARSKI.def1, ENUMSET1.def1]
  constructor
  · rintro ((((hx | (hx | rfl)) | rfl) | rfl))
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro ((hx | hx) | (rfl | rfl | rfl))
    · exact Or.inl (Or.inl (Or.inl hx))
    · exact Or.inl (Or.inl (Or.inr (Or.inl hx)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl

/-- `QC_LANG2:92` (unlabeled): `Subformulae (F 'or' G) = Subformulae F ∪ Subformulae G ∪ { 'not' G, 'not' F, 'not' F '&' 'not' G, F 'or' G }`. -/
theorem th92 {A F G : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hF : F ∈ QC_LANG1.QCWFF A) (hG : G ∈ QC_LANG1.QCWFF A) :
    Subformulae A (orForm F G) =
      XBOOLE_0.unionSet (XBOOLE_0.unionSet (Subformulae A F) (Subformulae A G))
        (ENUMSET1.enumset4 (QC_LANG1.negForm G) (QC_LANG1.negForm F)
          (QC_LANG1.conjForm (QC_LANG1.negForm F) (QC_LANG1.negForm G)) (orForm F G)) := by
  have h1 := th88 hA (QC_LANG1.conjForm_mem hA (QC_LANG1.negForm_mem hA hF) (QC_LANG1.negForm_mem hA hG))
  have h2 := th89 hA (QC_LANG1.negForm_mem hA hF) (QC_LANG1.negForm_mem hA hG)
  have h3 := th88 hA hF; have h4 := th88 hA hG
  apply TARSKI.th1; intro x
  rw [orForm, h1, h2, h3, h4]
  simp only [XBOOLE_0.unionSet_iff, TARSKI.def1, ENUMSET1.def2]
  constructor
  · rintro ((((hx | rfl) | (hx | rfl)) | rfl) | rfl)
    · exact Or.inl (Or.inl hx)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rintro ((hx | hx) | (rfl | rfl | rfl | rfl))
    · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
    · exact Or.inl (Or.inl (Or.inr (Or.inl hx)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl

/-- `QC_LANG2:93` (unlabeled): `Subformulae (F <=> G)`. -/
theorem th93 {A F G : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hF : F ∈ QC_LANG1.QCWFF A) (hG : G ∈ QC_LANG1.QCWFF A) :
    Subformulae A (iffForm F G) =
      XBOOLE_0.unionSet (XBOOLE_0.unionSet (Subformulae A F) (Subformulae A G))
        (ENUMSET1.enumset7 (QC_LANG1.negForm G) (QC_LANG1.conjForm F (QC_LANG1.negForm G)) (impForm F G)
          (QC_LANG1.negForm F) (QC_LANG1.conjForm G (QC_LANG1.negForm F)) (impForm G F) (iffForm F G)) := by
  have h1 := th89 hA (impForm_mem hA hF hG) (impForm_mem hA hG hF)
  have h2 := th91 hA hF hG; have h3 := th91 hA hG hF
  apply TARSKI.th1; intro x
  rw [iffForm, h1, h2, h3]
  simp only [XBOOLE_0.unionSet_iff, TARSKI.def1, ENUMSET1.def1, ENUMSET1.def5]
  constructor
  · rintro ((((hx | hx) | (rfl | rfl | rfl)) | ((hx | hx) | (rfl | rfl | rfl))) | rfl)
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inr hx)
    · exact Or.inl (Or.inl hx)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  · rintro ((hx | hx) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl))
    · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
    · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
    · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact Or.inr rfl

/-- `QC_LANG2:94` (unlabeled): `H = VERUM(A) ∨ H is atomic ↔ Subformulae H = { H }`. -/
theorem th94 {A H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hH : H ∈ QC_LANG1.QCWFF A) :
    (H = QC_LANG1.VERUM A ∨ QC_LANG1.isAtomic A H) ↔ Subformulae A H = TARSKI.singleton H := by
  constructor
  · rintro (rfl | ⟨k, P, V, hk, hP, hV, rfl⟩)
    · exact th85 hA
    · exact th86 hA hk hP hV
  · intro heq
    rcases QC_LANG1.th9 hA hH with rfl | ⟨k, P, V, hk, hP, hV, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, q, hp, hq, rfl⟩ | ⟨x, p, hx, hp, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨k, P, V, hk, hP, hV, rfl⟩
    · have hmem : p ∈ Subformulae A (QC_LANG1.negForm p) := (def22 (QC_LANG1.negForm_mem hA hp)).mpr ((th66 hA hp).mp (isSubformulaOf.refl p)).1
      rw [heq, TARSKI.def1] at hmem
      exact False.elim (((th66 hA hp).mp (isSubformulaOf.refl p)).2 hmem)
    · have hmem : p ∈ Subformulae A (QC_LANG1.conjForm p q) := (def22 (QC_LANG1.conjForm_mem hA hp hq)).mpr ((th69 hA hp hq).mp (Or.inl (isSubformulaOf.refl p))).1
      rw [heq, TARSKI.def1] at hmem
      exact False.elim (((th69 hA hp hq).mp (Or.inl (isSubformulaOf.refl p))).2 hmem)
    · have hmem : p ∈ Subformulae A (QC_LANG1.allForm x p) := (def22 (QC_LANG1.allForm_mem hA hx hp)).mpr ((th71 hA hx hp).mp (isSubformulaOf.refl p)).1
      rw [heq, TARSKI.def1] at hmem
      exact False.elim (((th71 hA hx hp).mp (isSubformulaOf.refl p)).2 hmem)

/-- `QC_LANG2:95` (unlabeled): `H is negative → Subformulae H = Subformulae (the_argument_of H) ∪ { H }`. -/
theorem th95 {A H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hNeg : QC_LANG1.isNegative A H) :
    Subformulae A H = XBOOLE_0.unionSet (Subformulae A (QC_LANG1.theArgumentOf A H)) (TARSKI.singleton H) := by
  have ⟨hW, hEq⟩ := QC_LANG1.def24 hNeg; have h := th88 hA hW; rwa [← hEq] at h

/-- `QC_LANG2:96` (unlabeled): `H is conjunctive → Subformulae H = Subformulae left(H) ∪ Subformulae right(H) ∪ { H }`. -/
theorem th96 {A H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hConj : QC_LANG1.isConjunctive A H) :
    Subformulae A H =
      XBOOLE_0.unionSet (XBOOLE_0.unionSet (Subformulae A (QC_LANG1.theLeftArgumentOf A H))
        (Subformulae A (QC_LANG1.theRightArgumentOf A H))) (TARSKI.singleton H) := by
  have ⟨hlW, hrW, hEq⟩ := QC_LANG1.def25_26 hConj; have h := th89 hA hlW hrW; rwa [← hEq] at h

/-- `QC_LANG2:97` (unlabeled): `H is universal → Subformulae H = Subformulae (the_scope_of H) ∪ { H }`. -/
theorem th97 {A H : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hUniv : QC_LANG1.isUniversal A H) :
    Subformulae A H = XBOOLE_0.unionSet (Subformulae A (QC_LANG1.theScopeOf A H)) (TARSKI.singleton H) := by
  have ⟨hb, hsW, hEq⟩ := QC_LANG1.def27_28 hUniv; have h := th90 hA hb hsW; rwa [← hEq] at h

/-- `QC_LANG2:98` (unlabeled): downward closure of `Subformulae F`. -/
theorem th98 {A H G F : TarskiSet.{u}} (hF : F ∈ QC_LANG1.QCWFF A)
    (h : isImmediateConstituentOf A H G ∨ isProperSubformulaOf A H G ∨ isSubformulaOf A H G)
    (hG : G ∈ Subformulae A F) : H ∈ Subformulae A F := by
  have hHG : isSubformulaOf A H G := by
    rcases h with hic | hp | hs
    · exact th52 hic
    · exact hp.1
    · exact hs
  exact (def22 hF).mpr (th57 hHG (th82 hF hG))

end QC_LANG2
