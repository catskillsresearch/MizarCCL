module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.NAT_1

@[expose] public section

/-!
# XBOOLEAN: On the Arithmetic of Boolean Values

Translation of Mizar MML article `XBOOLEAN` (Library Committee, 2006; index 82 in
`mizarccl_translation_order.yaml`) into pure `TarskiSet` Lean 4.

## Coverage
- All 12 definitions: `FALSE` (`def1`), `TRUE` (`def2`), `isBoolean` (`def3`),
  `bnot` (`def4`), `band` (`def5`), `bor` (`def6`), `bimp` (`def7`), `biff` (`def8`),
  `bnand` (`def9`), `bnor` (`def10`), `bxor` (`def11`), `bdiff` (`def12`).
- All cluster registrations (`FALSE`/`TRUE` boolean, boolean -> natural, closure of all 9 connectives).
- All 147 theorems (`th1`–`th147`, 0 canceled).
-/

namespace XBOOLEAN

open TarskiSet TARSKI

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local prefix:75 "-ᶜ" => XCMPLX_0.neg

/-! ## Definitions (`Def1`–`Def12`) -/

/-- `XBOOLEAN:def 1` — `FALSE = 0`. -/
noncomputable def FALSE : TarskiSet.{u} := (∅ : TarskiSet.{u})

/-- `XBOOLEAN:def 2` — `TRUE = 1`. -/
noncomputable def TRUE : TarskiSet.{u} := FUNCT_3.one

/-- `XBOOLEAN:def 3` — `p is boolean ↔ p = FALSE ∨ p = TRUE`. -/
def isBoolean (p : TarskiSet.{u}) : Prop := p = FALSE ∨ p = TRUE

/-- `XBOOLEAN:def 4` — `'not' p = 1 - p`. -/
noncomputable def bnot (p : TarskiSet.{u}) : TarskiSet.{u} := FUNCT_3.one -ᶜ p

/-- `XBOOLEAN:def 5` — `p '&' q = p * q`. -/
noncomputable def band (p q : TarskiSet.{u}) : TarskiSet.{u} := p *ᶜ q

/-- `XBOOLEAN:def 6` — `p 'or' q = 'not' ('not' p '&' 'not' q)`. -/
noncomputable def bor (p q : TarskiSet.{u}) : TarskiSet.{u} := bnot (band (bnot p) (bnot q))

/-- `XBOOLEAN:def 7` — `p => q = 'not' p 'or' q`. -/
noncomputable def bimp (p q : TarskiSet.{u}) : TarskiSet.{u} := bor (bnot p) q

/-- `XBOOLEAN:def 8` — `p <=> q = (p => q) '&' (q => p)`. -/
noncomputable def biff (p q : TarskiSet.{u}) : TarskiSet.{u} := band (bimp p q) (bimp q p)

/-- `XBOOLEAN:def 9` — `p 'nand' q = 'not' (p '&' q)`. -/
noncomputable def bnand (p q : TarskiSet.{u}) : TarskiSet.{u} := bnot (band p q)

/-- `XBOOLEAN:def 10` — `p 'nor' q = 'not' (p 'or' q)`. -/
noncomputable def bnor (p q : TarskiSet.{u}) : TarskiSet.{u} := bnot (bor p q)

/-- `XBOOLEAN:def 11` — `p 'xor' q = 'not' (p <=> q)`. -/
noncomputable def bxor (p q : TarskiSet.{u}) : TarskiSet.{u} := bnot (biff p q)

/-- `XBOOLEAN:def 12` — `p '\' q = p '&' 'not' q`. -/
noncomputable def bdiff (p q : TarskiSet.{u}) : TarskiSet.{u} := band p (bnot q)

local prefix:80 "~ᵇ " => bnot
local infixl:70 " &ᵇ " => band
local infixl:65 " |ᵇ " => bor
local infixl:65 " ⊼ᵇ " => bnand
local infixl:65 " ⊽ᵇ " => bnor
local infixl:65 " ⊕ᵇ " => bxor
local infixl:65 " ∖ᵇ " => bdiff
local infixl:60 " →ᵇ " => bimp
local infixl:55 " ↔ᵇ " => biff

/-! ## Basic arithmetic evaluation on `FALSE` and `TRUE` -/

private theorem eq_of_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ :=
  eq_of_sub
    (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx))
    (fun x hx => by
      rcases (XBOOLE_0.def3 _ _ x).mp hx with h0 | h1
      · exact ((XBOOLE_0.empty_iff x).mp h0).elim
      · exact h1)

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  (ORDINAL1.def12 _).mpr ORDINAL1.def11.2.1

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_succ_zero]
  exact (ORDINAL1.def12 _).mpr ((ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1)

private theorem zero_isComplex : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) :=
  XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL ∅ NUMBERS.zero_mem_NAT)

private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL FUNCT_3.one ((ORDINAL1.def12 _).mp one_isNatural))

private theorem neg_one_isComplex : XCMPLX_0.isComplex (-ᶜ (FUNCT_3.one : TarskiSet.{u})) :=
  XCMPLX_0.neg_isComplex one_isComplex

theorem TRUE_ne_FALSE : (TRUE : TarskiSet.{u}) ≠ FALSE := fun h0 => by
  unfold TRUE FALSE at h0
  have hmem : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := by rw [one_eq_succ_zero]; exact ORDINAL1.th6 ∅
  rw [h0] at hmem
  exact (XBOOLE_0.empty_iff ∅).mp hmem

theorem FALSE_ne_TRUE : (FALSE : TarskiSet.{u}) ≠ TRUE := fun h => TRUE_ne_FALSE h.symm

private theorem mul_one_right {c : TarskiSet.{u}} (hc : XCMPLX_0.isComplex c) :
    c *ᶜ FUNCT_3.one = c := by
  rw [XCMPLX_0.mul_comm hc one_isComplex, ← XCMPLX_0.neg_involutive one_isComplex,
      ← XCMPLX_1.th179 neg_one_isComplex, ← XCMPLX_1.th4 neg_one_isComplex neg_one_isComplex hc,
      XCMPLX_1.th179 hc, XCMPLX_1.th179 (XCMPLX_0.neg_isComplex hc), XCMPLX_0.neg_involutive hc]

private theorem mul_zero_right {c : TarskiSet.{u}} (hc : XCMPLX_0.isComplex c) :
    c *ᶜ (∅ : TarskiSet.{u}) = ∅ := by
  rw [← XCMPLX_0.def6 one_isComplex, XCMPLX_1.th8 hc one_isComplex neg_one_isComplex,
      mul_one_right hc, XCMPLX_0.mul_comm hc neg_one_isComplex, XCMPLX_1.th179 hc]
  exact (XCMPLX_0.def6 hc).trans (XCMPLX_0.def6 one_isComplex).symm

theorem bnot_FALSE : bnot (FALSE : TarskiSet.{u}) = TRUE := by
  unfold bnot FALSE TRUE
  have h := XCMPLX_1.th17 one_isComplex one_isComplex
  have h0 : (FUNCT_3.one : TarskiSet.{u}) -ᶜ FUNCT_3.one = ∅ := XCMPLX_0.def6 one_isComplex
  rw [h0] at h
  exact h.symm

theorem bnot_TRUE : bnot (TRUE : TarskiSet.{u}) = FALSE := by
  unfold bnot FALSE TRUE
  exact XCMPLX_0.def6 one_isComplex

theorem band_FALSE_FALSE : band (FALSE : TarskiSet.{u}) FALSE = FALSE :=
  mul_zero_right zero_isComplex

theorem band_FALSE_TRUE : band (FALSE : TarskiSet.{u}) TRUE = FALSE :=
  mul_one_right zero_isComplex

theorem band_TRUE_FALSE : band (TRUE : TarskiSet.{u}) FALSE = FALSE :=
  mul_zero_right one_isComplex

theorem band_TRUE_TRUE : band (TRUE : TarskiSet.{u}) TRUE = TRUE :=
  mul_one_right one_isComplex

theorem bor_FALSE_FALSE : bor (FALSE : TarskiSet.{u}) FALSE = FALSE := by
  unfold bor; rw [bnot_FALSE, band_TRUE_TRUE, bnot_TRUE]
theorem bor_FALSE_TRUE : bor (FALSE : TarskiSet.{u}) TRUE = TRUE := by
  unfold bor; rw [bnot_FALSE, bnot_TRUE, band_TRUE_FALSE, bnot_FALSE]
theorem bor_TRUE_FALSE : bor (TRUE : TarskiSet.{u}) FALSE = TRUE := by
  unfold bor; rw [bnot_TRUE, bnot_FALSE, band_FALSE_TRUE, bnot_FALSE]
theorem bor_TRUE_TRUE : bor (TRUE : TarskiSet.{u}) TRUE = TRUE := by
  unfold bor; rw [bnot_TRUE, band_FALSE_FALSE, bnot_FALSE]

theorem bimp_FALSE_FALSE : bimp (FALSE : TarskiSet.{u}) FALSE = TRUE := by
  unfold bimp; rw [bnot_FALSE, bor_TRUE_FALSE]
theorem bimp_FALSE_TRUE : bimp (FALSE : TarskiSet.{u}) TRUE = TRUE := by
  unfold bimp; rw [bnot_FALSE, bor_TRUE_TRUE]
theorem bimp_TRUE_FALSE : bimp (TRUE : TarskiSet.{u}) FALSE = FALSE := by
  unfold bimp; rw [bnot_TRUE, bor_FALSE_FALSE]
theorem bimp_TRUE_TRUE : bimp (TRUE : TarskiSet.{u}) TRUE = TRUE := by
  unfold bimp; rw [bnot_TRUE, bor_FALSE_TRUE]

theorem biff_FALSE_FALSE : biff (FALSE : TarskiSet.{u}) FALSE = TRUE := by
  unfold biff; rw [bimp_FALSE_FALSE, band_TRUE_TRUE]
theorem biff_FALSE_TRUE : biff (FALSE : TarskiSet.{u}) TRUE = FALSE := by
  unfold biff; rw [bimp_FALSE_TRUE, bimp_TRUE_FALSE, band_TRUE_FALSE]
theorem biff_TRUE_FALSE : biff (TRUE : TarskiSet.{u}) FALSE = FALSE := by
  unfold biff; rw [bimp_TRUE_FALSE, bimp_FALSE_TRUE, band_FALSE_TRUE]
theorem biff_TRUE_TRUE : biff (TRUE : TarskiSet.{u}) TRUE = TRUE := by
  unfold biff; rw [bimp_TRUE_TRUE, band_TRUE_TRUE]

theorem bnand_FALSE_FALSE : bnand (FALSE : TarskiSet.{u}) FALSE = TRUE := by
  unfold bnand; rw [band_FALSE_FALSE, bnot_FALSE]
theorem bnand_FALSE_TRUE : bnand (FALSE : TarskiSet.{u}) TRUE = TRUE := by
  unfold bnand; rw [band_FALSE_TRUE, bnot_FALSE]
theorem bnand_TRUE_FALSE : bnand (TRUE : TarskiSet.{u}) FALSE = TRUE := by
  unfold bnand; rw [band_TRUE_FALSE, bnot_FALSE]
theorem bnand_TRUE_TRUE : bnand (TRUE : TarskiSet.{u}) TRUE = FALSE := by
  unfold bnand; rw [band_TRUE_TRUE, bnot_TRUE]

theorem bnor_FALSE_FALSE : bnor (FALSE : TarskiSet.{u}) FALSE = TRUE := by
  unfold bnor; rw [bor_FALSE_FALSE, bnot_FALSE]
theorem bnor_FALSE_TRUE : bnor (FALSE : TarskiSet.{u}) TRUE = FALSE := by
  unfold bnor; rw [bor_FALSE_TRUE, bnot_TRUE]
theorem bnor_TRUE_FALSE : bnor (TRUE : TarskiSet.{u}) FALSE = FALSE := by
  unfold bnor; rw [bor_TRUE_FALSE, bnot_TRUE]
theorem bnor_TRUE_TRUE : bnor (TRUE : TarskiSet.{u}) TRUE = FALSE := by
  unfold bnor; rw [bor_TRUE_TRUE, bnot_TRUE]

theorem bxor_FALSE_FALSE : bxor (FALSE : TarskiSet.{u}) FALSE = FALSE := by
  unfold bxor; rw [biff_FALSE_FALSE, bnot_TRUE]
theorem bxor_FALSE_TRUE : bxor (FALSE : TarskiSet.{u}) TRUE = TRUE := by
  unfold bxor; rw [biff_FALSE_TRUE, bnot_FALSE]
theorem bxor_TRUE_FALSE : bxor (TRUE : TarskiSet.{u}) FALSE = TRUE := by
  unfold bxor; rw [biff_TRUE_FALSE, bnot_FALSE]
theorem bxor_TRUE_TRUE : bxor (TRUE : TarskiSet.{u}) TRUE = FALSE := by
  unfold bxor; rw [biff_TRUE_TRUE, bnot_TRUE]

theorem bdiff_FALSE_FALSE : bdiff (FALSE : TarskiSet.{u}) FALSE = FALSE := by
  unfold bdiff; rw [bnot_FALSE, band_FALSE_TRUE]
theorem bdiff_FALSE_TRUE : bdiff (FALSE : TarskiSet.{u}) TRUE = FALSE := by
  unfold bdiff; rw [bnot_TRUE, band_FALSE_FALSE]
theorem bdiff_TRUE_FALSE : bdiff (TRUE : TarskiSet.{u}) FALSE = TRUE := by
  unfold bdiff; rw [bnot_FALSE, band_TRUE_TRUE]
theorem bdiff_TRUE_TRUE : bdiff (TRUE : TarskiSet.{u}) TRUE = FALSE := by
  unfold bdiff; rw [bnot_TRUE, band_TRUE_FALSE]

macro "bool_eval" : tactic =>
  `(tactic| simp only [bnot_FALSE, bnot_TRUE,
    band_FALSE_FALSE, band_FALSE_TRUE, band_TRUE_FALSE, band_TRUE_TRUE,
    bor_FALSE_FALSE, bor_FALSE_TRUE, bor_TRUE_FALSE, bor_TRUE_TRUE,
    bimp_FALSE_FALSE, bimp_FALSE_TRUE, bimp_TRUE_FALSE, bimp_TRUE_TRUE,
    biff_FALSE_FALSE, biff_FALSE_TRUE, biff_TRUE_FALSE, biff_TRUE_TRUE,
    bnand_FALSE_FALSE, bnand_FALSE_TRUE, bnand_TRUE_FALSE, bnand_TRUE_TRUE,
    bnor_FALSE_FALSE, bnor_FALSE_TRUE, bnor_TRUE_FALSE, bnor_TRUE_TRUE,
    bxor_FALSE_FALSE, bxor_FALSE_TRUE, bxor_TRUE_FALSE, bxor_TRUE_TRUE,
    bdiff_FALSE_FALSE, bdiff_FALSE_TRUE, bdiff_TRUE_FALSE, bdiff_TRUE_TRUE,
    TRUE_ne_FALSE, FALSE_ne_TRUE, and_self, or_self, true_and, and_true,
    false_and, and_false, true_or, or_true, false_or, or_false,
    imp_self, true_imp_iff, false_imp_iff, iff_self, not_false_eq_true, not_true_eq_false])

/-! ## Cluster Registrations & Algebraic Properties of Definitions -/

theorem FALSE_isBoolean : isBoolean (FALSE : TarskiSet.{u}) := Or.inl rfl
theorem TRUE_isBoolean : isBoolean (TRUE : TarskiSet.{u}) := Or.inr rfl
theorem exists_boolean : ∃ p : TarskiSet.{u}, isBoolean p := ⟨FALSE, FALSE_isBoolean⟩

theorem boolean_isNatural {p : TarskiSet.{u}} (hp : isBoolean p) : ORDINAL1.isNatural p := by
  rcases hp with rfl | rfl
  · exact zero_isNatural
  · exact one_isNatural

theorem bnot_isBoolean {p : TarskiSet.{u}} (hp : isBoolean p) : isBoolean (bnot p) := by
  rcases hp with rfl | rfl
  · exact Or.inr bnot_FALSE
  · exact Or.inl bnot_TRUE

theorem bnot_involutive {p : TarskiSet.{u}} (hp : isBoolean p) : bnot (bnot p) = p := by
  rcases hp with rfl | rfl <;> bool_eval

theorem band_isBoolean {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) : isBoolean (band p q) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    first | (left; bool_eval; done) | (right; bool_eval; done)

theorem band_comm {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) : band p q = band q p := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

theorem bor_isBoolean {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) : isBoolean (bor p q) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    first | (left; bool_eval; done) | (right; bool_eval; done)

theorem bor_comm {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) : bor p q = bor q p := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

theorem bimp_isBoolean {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) : isBoolean (bimp p q) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    first | (left; bool_eval; done) | (right; bool_eval; done)

theorem biff_isBoolean {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) : isBoolean (biff p q) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    first | (left; bool_eval; done) | (right; bool_eval; done)

theorem biff_comm {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) : biff p q = biff q p := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

theorem bnand_isBoolean {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) : isBoolean (bnand p q) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    first | (left; bool_eval; done) | (right; bool_eval; done)

theorem bnand_comm {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) : bnand p q = bnand q p := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

theorem bnor_isBoolean {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) : isBoolean (bnor p q) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    first | (left; bool_eval; done) | (right; bool_eval; done)

theorem bnor_comm {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) : bnor p q = bnor q p := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

theorem bxor_isBoolean {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) : isBoolean (bxor p q) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    first | (left; bool_eval; done) | (right; bool_eval; done)

theorem bxor_comm {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) : bxor p q = bxor q p := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

theorem bdiff_isBoolean {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) : isBoolean (bdiff p q) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    first | (left; bool_eval; done) | (right; bool_eval; done)

/-! ## Theorems `Th1`–`Th147` -/

/-- `XBOOLEAN:1` — `p '&' p = p`. -/
theorem th1 {p : TarskiSet.{u}} (hp : isBoolean p) :
    p &ᵇ p = p := by
  rcases hp with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:2` — `p '&' (p '&' q) = p '&' q`. -/
theorem th2 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p &ᵇ (p &ᵇ q) = p &ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:3` — `p 'or' p = p`. -/
theorem th3 {p : TarskiSet.{u}} (hp : isBoolean p) :
    p |ᵇ p = p := by
  rcases hp with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:4` — `p 'or' (p 'or' q) = p 'or' q`. -/
theorem th4 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p |ᵇ (p |ᵇ q) = p |ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:5` — `p 'or' p '&' q = p`. -/
theorem th5 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p |ᵇ p &ᵇ q = p := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:6` — `p '&' (p 'or' q) = p`. -/
theorem th6 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p &ᵇ (p |ᵇ q) = p := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:7` — `p '&' (p 'or' q) = p 'or' (p '&' q)`. -/
theorem th7 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p &ᵇ (p |ᵇ q) = p |ᵇ (p &ᵇ q) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:8` — `p '&' (q 'or' r) = p '&' q 'or' p '&' r`. -/
theorem th8 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p &ᵇ (q |ᵇ r) = p &ᵇ q |ᵇ p &ᵇ r := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:9` — `p 'or' q '&' r = (p 'or' q) '&' (p 'or' r)`. -/
theorem th9 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p |ᵇ q &ᵇ r = (p |ᵇ q) &ᵇ (p |ᵇ r) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:10` — `p '&' q 'or' q '&' r 'or' r '&' p = (p 'or' q) '&' (q 'or' r) '&' (r 'or' p)`. -/
theorem th10 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p &ᵇ q |ᵇ q &ᵇ r |ᵇ r &ᵇ p = (p |ᵇ q) &ᵇ (q |ᵇ r) &ᵇ (r |ᵇ p) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:11` — `p '&' ('not' p 'or' q) = p '&' q`. -/
theorem th11 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p &ᵇ ( ~ᵇ p |ᵇ q) = p &ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:12` — `p 'or' 'not' p '&' q = p 'or' q`. -/
theorem th12 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p |ᵇ ~ᵇ p &ᵇ q = p |ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:13` — `p => (p => q) = p => q`. -/
theorem th13 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p →ᵇ (p →ᵇ q) = p →ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:14` — `p '&' (p => q) = p '&' q`. -/
theorem th14 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p &ᵇ (p →ᵇ q) = p &ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:15` — `p => (p '&' q) = p => q`. -/
theorem th15 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p →ᵇ (p &ᵇ q) = p →ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:16` — `p '&' 'not' (p => q) = p '&' 'not' q`. -/
theorem th16 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p &ᵇ ~ᵇ (p →ᵇ q) = p &ᵇ ~ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:17` — `'not' p 'or' (p => q) = p => q`. -/
theorem th17 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    ~ᵇ p |ᵇ (p →ᵇ q) = p →ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:18` — `'not' p '&' (p => q) = 'not' p 'or' 'not' p '&' q`. -/
theorem th18 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    ~ᵇ p &ᵇ (p →ᵇ q) = ~ᵇ p |ᵇ ~ᵇ p &ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:19` — `p <=> q <=> r = p <=> (q <=> r)`. -/
theorem th19 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p ↔ᵇ q ↔ᵇ r = p ↔ᵇ (q ↔ᵇ r) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:20` — `p '&' (p <=> q) = p '&' q`. -/
theorem th20 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p &ᵇ (p ↔ᵇ q) = p &ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:21` — `'not' p '&' (p <=> q) ='not' p '&' 'not' q`. -/
theorem th21 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    ~ᵇ p &ᵇ (p ↔ᵇ q) = ~ᵇ p &ᵇ ~ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:22` — `p '&' (q <=> r) = p '&' ('not' q 'or' r) '&' ('not' r 'or' q)`. -/
theorem th22 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p &ᵇ (q ↔ᵇ r) = p &ᵇ ( ~ᵇ q |ᵇ r) &ᵇ ( ~ᵇ r |ᵇ q) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:23` — `p 'or' (q <=> r) = (p 'or' 'not' q 'or' r) '&' (p 'or' 'not' r 'or' q)`. -/
theorem th23 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p |ᵇ (q ↔ᵇ r) = (p |ᵇ ~ᵇ q |ᵇ r) &ᵇ (p |ᵇ ~ᵇ r |ᵇ q) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:24` — `'not' p '&' (p <=> q) =('not' p '&' 'not' q) '&' ('not' p 'or' q)`. -/
theorem th24 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    ~ᵇ p &ᵇ (p ↔ᵇ q) = ( ~ᵇ p &ᵇ ~ᵇ q) &ᵇ ( ~ᵇ p |ᵇ q) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:25` — `'not' p '&' (q <=> r) = 'not' p '&' ('not' q 'or' r) '&' ('not' r 'or' q)`. -/
theorem th25 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    ~ᵇ p &ᵇ (q ↔ᵇ r) = ~ᵇ p &ᵇ ( ~ᵇ q |ᵇ r) &ᵇ ( ~ᵇ r |ᵇ q) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:26` — `p => (p <=> q) = p => q`. -/
theorem th26 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p →ᵇ (p ↔ᵇ q) = p →ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:27` — `p => (p <=> q) = p => (p => q)`. -/
theorem th27 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p →ᵇ (p ↔ᵇ q) = p →ᵇ (p →ᵇ q) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:28` — `p 'or' (p <=> q) = q => p`. -/
theorem th28 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p |ᵇ (p ↔ᵇ q) = q →ᵇ p := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:29` — `'not' p 'or' (p <=> q) = p => q`. -/
theorem th29 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    ~ᵇ p |ᵇ (p ↔ᵇ q) = p →ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:30` — `p => (q <=> r) = ('not' p 'or' 'not' q 'or' r) '&' ('not' p 'or' q 'or' 'not' r)`. -/
theorem th30 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p →ᵇ (q ↔ᵇ r) = ( ~ᵇ p |ᵇ ~ᵇ q |ᵇ r) &ᵇ ( ~ᵇ p |ᵇ q |ᵇ ~ᵇ r) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:31` — `p 'nor' p = 'not' p`. -/
theorem th31 {p : TarskiSet.{u}} (hp : isBoolean p) :
    p ⊽ᵇ p = ~ᵇ p := by
  rcases hp with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:32` — `p 'nor' (p '&' q) = 'not' p`. -/
theorem th32 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊽ᵇ (p &ᵇ q) = ~ᵇ p := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:33` — `p 'nor' (p 'or' q) = 'not' p '&' 'not' q`. -/
theorem th33 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊽ᵇ (p |ᵇ q) = ~ᵇ p &ᵇ ~ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:34` — `p 'nor' (p 'nor' q) = 'not' p '&' q`. -/
theorem th34 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊽ᵇ (p ⊽ᵇ q) = ~ᵇ p &ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:35` — `p 'nor' (p '&' q) = 'not' p`. -/
theorem th35 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊽ᵇ (p &ᵇ q) = ~ᵇ p := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:36` — `p 'nor' (p 'or' q) = p 'nor' q`. -/
theorem th36 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊽ᵇ (p |ᵇ q) = p ⊽ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:37` — `'not' p '&' (p 'nor' q) = p 'nor' q`. -/
theorem th37 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    ~ᵇ p &ᵇ (p ⊽ᵇ q) = p ⊽ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:38` — `p 'or' (q 'nor' r) = (p 'or' 'not' q) '&' (p 'or' 'not' r)`. -/
theorem th38 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p |ᵇ (q ⊽ᵇ r) = (p |ᵇ ~ᵇ q) &ᵇ (p |ᵇ ~ᵇ r) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:39` — `p 'nor' (q 'nor' r) = 'not' p '&' q 'or' 'not' p '&' r`. -/
theorem th39 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p ⊽ᵇ (q ⊽ᵇ r) = ~ᵇ p &ᵇ q |ᵇ ~ᵇ p &ᵇ r := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:40` — `p 'nor' (q '&' r) = 'not' (p 'or' q) 'or' 'not' (p 'or' r)`. -/
theorem th40 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p ⊽ᵇ (q &ᵇ r) = ~ᵇ (p |ᵇ q) |ᵇ ~ᵇ (p |ᵇ r) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:41` — `p '&' (q 'nor' r) = p '&' 'not' q '&' 'not' r`. -/
theorem th41 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p &ᵇ (q ⊽ᵇ r) = p &ᵇ ~ᵇ q &ᵇ ~ᵇ r := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:42` — `p => (p 'nor' q) = 'not' p`. -/
theorem th42 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p →ᵇ (p ⊽ᵇ q) = ~ᵇ p := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:43` — `p => (q 'nor' r) = (p => 'not' q) '&' (p => 'not' r)`. -/
theorem th43 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p →ᵇ (q ⊽ᵇ r) = (p →ᵇ ~ᵇ q) &ᵇ (p →ᵇ ~ᵇ r) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:44` — `p 'or' (p 'nor' q) = q => p`. -/
theorem th44 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p |ᵇ (p ⊽ᵇ q) = q →ᵇ p := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:45` — `p 'or' (q 'nor' r) = (q => p) '&' (r => p)`. -/
theorem th45 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p |ᵇ (q ⊽ᵇ r) = (q →ᵇ p) &ᵇ (r →ᵇ p) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:46` — `p => (q 'nor' r) = ('not' p 'or' 'not' q) '&' ('not' p 'or' 'not' r)`. -/
theorem th46 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p →ᵇ (q ⊽ᵇ r) = ( ~ᵇ p |ᵇ ~ᵇ q) &ᵇ ( ~ᵇ p |ᵇ ~ᵇ r) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:47` — `p 'nor' (p <=> q) = 'not' p '&' q`. -/
theorem th47 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊽ᵇ (p ↔ᵇ q) = ~ᵇ p &ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:48` — `'not' p '&' (p <=> q) = p 'nor' q`. -/
theorem th48 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    ~ᵇ p &ᵇ (p ↔ᵇ q) = p ⊽ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:49` — `p 'nor' (q <=> r) = 'not' ((p 'or' 'not' q 'or' r) '&' (p 'or' 'not' r 'or' q))`. -/
theorem th49 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p ⊽ᵇ (q ↔ᵇ r) = ~ᵇ ((p |ᵇ ~ᵇ q |ᵇ r) &ᵇ (p |ᵇ ~ᵇ r |ᵇ q)) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:50` — `p <=> q = p '&' q 'or' (p 'nor' q)`. -/
theorem th50 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ↔ᵇ q = p &ᵇ q |ᵇ (p ⊽ᵇ q) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:51` — `p 'nand' p = 'not' p`. -/
theorem th51 {p : TarskiSet.{u}} (hp : isBoolean p) :
    p ⊼ᵇ p = ~ᵇ p := by
  rcases hp with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:52` — `p '&' (p 'nand' q) = p '&' 'not' q`. -/
theorem th52 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p &ᵇ (p ⊼ᵇ q) = p &ᵇ ~ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:53` — `p 'nand' (p '&' q) = 'not' (p '&' q)`. -/
theorem th53 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊼ᵇ (p &ᵇ q) = ~ᵇ (p &ᵇ q) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:54` — `p 'nand' (q 'nand' r) = ('not' p 'or' q) '&' ('not' p 'or' r)`. -/
theorem th54 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p ⊼ᵇ (q ⊼ᵇ r) = ( ~ᵇ p |ᵇ q) &ᵇ ( ~ᵇ p |ᵇ r) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:55` — `p 'nand' (q 'or' r) = 'not' (p '&' q) '&' 'not' (p '&' r)`. -/
theorem th55 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p ⊼ᵇ (q |ᵇ r) = ~ᵇ (p &ᵇ q) &ᵇ ~ᵇ (p &ᵇ r) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:56` — `p => (p 'nand' q) = p 'nand' q`. -/
theorem th56 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p →ᵇ (p ⊼ᵇ q) = p ⊼ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:57` — `p 'nand' (p 'nand' q) = p => q`. -/
theorem th57 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊼ᵇ (p ⊼ᵇ q) = p →ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:58` — `p 'nand' (q 'nand' r) = (p => q) '&' (p => r)`. -/
theorem th58 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p ⊼ᵇ (q ⊼ᵇ r) = (p →ᵇ q) &ᵇ (p →ᵇ r) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:59` — `p 'nand' (p => q) = 'not' (p '&' q)`. -/
theorem th59 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊼ᵇ (p →ᵇ q) = ~ᵇ (p &ᵇ q) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:60` — `p 'nand' (q => r) = (p => q) '&' (p => 'not' r)`. -/
theorem th60 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p ⊼ᵇ (q →ᵇ r) = (p →ᵇ q) &ᵇ (p →ᵇ ~ᵇ r) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:61` — `'not' p 'or' (p 'nand' q) = p 'nand' q`. -/
theorem th61 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    ~ᵇ p |ᵇ (p ⊼ᵇ q) = p ⊼ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:62` — `p 'nand' (q => r) = ('not' p 'or' q) '&' ('not' p 'or' 'not' r)`. -/
theorem th62 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p ⊼ᵇ (q →ᵇ r) = ( ~ᵇ p |ᵇ q) &ᵇ ( ~ᵇ p |ᵇ ~ᵇ r) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:63` — `'not' p '&' (p 'nand' q) = 'not' p 'or' 'not' p '&' 'not' q`. -/
theorem th63 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    ~ᵇ p &ᵇ (p ⊼ᵇ q) = ~ᵇ p |ᵇ ~ᵇ p &ᵇ ~ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:64` — `p '&' (q 'nand' r) = p '&' 'not' q 'or' p '&' 'not' r`. -/
theorem th64 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p &ᵇ (q ⊼ᵇ r) = p &ᵇ ~ᵇ q |ᵇ p &ᵇ ~ᵇ r := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:65` — `p 'nand' (p <=> q) = 'not' (p '&' q)`. -/
theorem th65 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊼ᵇ (p ↔ᵇ q) = ~ᵇ (p &ᵇ q) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:66` — `p 'nand' (q <=> r) = 'not' (p '&' ('not' q 'or' r) '&' ('not' r 'or' q ))`. -/
theorem th66 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p ⊼ᵇ (q ↔ᵇ r) = ~ᵇ (p &ᵇ ( ~ᵇ q |ᵇ r) &ᵇ ( ~ᵇ r |ᵇ q )) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:67` — `p 'nand' (q 'nor' r) = 'not' p 'or' q 'or' r`. -/
theorem th67 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p ⊼ᵇ (q ⊽ᵇ r) = ~ᵇ p |ᵇ q |ᵇ r := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:68` — `p '\' q '\' q = p '\' q`. -/
theorem th68 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ∖ᵇ q ∖ᵇ q = p ∖ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:69` — `p '&' (p '\' q) = p '\' q`. -/
theorem th69 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p &ᵇ (p ∖ᵇ q) = p ∖ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:70` — `p 'nor' (p <=> q) = q '\' p`. -/
theorem th70 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊽ᵇ (p ↔ᵇ q) = q ∖ᵇ p := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:71` — `p 'nor' (p 'nor' q) = q '\' p`. -/
theorem th71 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊽ᵇ (p ⊽ᵇ q) = q ∖ᵇ p := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:72` — `p 'xor' (p 'xor' q) = q`. -/
theorem th72 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊕ᵇ (p ⊕ᵇ q) = q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:73` — `(p 'xor' q) 'xor' r = p 'xor' (q 'xor' r)`. -/
theorem th73 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    (p ⊕ᵇ q) ⊕ᵇ r = p ⊕ᵇ (q ⊕ᵇ r) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:74` — `'not' (p 'xor' q) = 'not' p 'xor' q`. -/
theorem th74 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    ~ᵇ (p ⊕ᵇ q) = ~ᵇ p ⊕ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:75` — `p '&' (q 'xor' r) = (p '&' q) 'xor' (p '&' r)`. -/
theorem th75 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p &ᵇ (q ⊕ᵇ r) = (p &ᵇ q) ⊕ᵇ (p &ᵇ r) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:76` — `p '&' (p 'xor' q) = p '&' 'not' q`. -/
theorem th76 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p &ᵇ (p ⊕ᵇ q) = p &ᵇ ~ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:77` — `p 'xor' (p '&' q) = p '&' 'not' q`. -/
theorem th77 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊕ᵇ (p &ᵇ q) = p &ᵇ ~ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:78` — `'not' p '&' (p 'xor' q) ='not' p '&' q`. -/
theorem th78 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    ~ᵇ p &ᵇ (p ⊕ᵇ q) = ~ᵇ p &ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:79` — `p 'or' (p 'xor' q) = p 'or' q`. -/
theorem th79 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p |ᵇ (p ⊕ᵇ q) = p |ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:80` — `p 'or' ('not' p 'xor' q) =p 'or' 'not' q`. -/
theorem th80 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p |ᵇ ( ~ᵇ p ⊕ᵇ q) = p |ᵇ ~ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:81` — `p 'xor' ('not' p '&' q) = p 'or' q`. -/
theorem th81 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊕ᵇ ( ~ᵇ p &ᵇ q) = p |ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:82` — `p 'xor' (p 'or' q) = 'not' p '&' q`. -/
theorem th82 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊕ᵇ (p |ᵇ q) = ~ᵇ p &ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:83` — `p 'xor' (q '&' r) = (p 'or' (q '&' r)) '&' ('not' p 'or' 'not' (q '&' r))`. -/
theorem th83 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p ⊕ᵇ (q &ᵇ r) = (p |ᵇ (q &ᵇ r)) &ᵇ ( ~ᵇ p |ᵇ ~ᵇ (q &ᵇ r)) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:84` — `'not' p 'xor' (p => q) = p '&' q`. -/
theorem th84 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    ~ᵇ p ⊕ᵇ (p →ᵇ q) = p &ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:85` — `p => (p 'xor' q) = 'not' p 'or' 'not' q`. -/
theorem th85 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p →ᵇ (p ⊕ᵇ q) = ~ᵇ p |ᵇ ~ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:86` — `p 'xor' (p => q) = 'not' p 'or' 'not' q`. -/
theorem th86 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊕ᵇ (p →ᵇ q) = ~ᵇ p |ᵇ ~ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:87` — `'not' p 'xor' (q => p) = (p '&' (p 'or' 'not' q)) 'or' ('not' p '&' q)`. -/
theorem th87 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    ~ᵇ p ⊕ᵇ (q →ᵇ p) = (p &ᵇ (p |ᵇ ~ᵇ q)) |ᵇ ( ~ᵇ p &ᵇ q) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:88` — `p 'xor' (p <=> q) = 'not' q`. -/
theorem th88 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊕ᵇ (p ↔ᵇ q) = ~ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:89` — `'not' p 'xor' (p <=> q) = q`. -/
theorem th89 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    ~ᵇ p ⊕ᵇ (p ↔ᵇ q) = q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:90` — `p 'nor' (p 'xor' q) = 'not' p '&' 'not' q`. -/
theorem th90 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊽ᵇ (p ⊕ᵇ q) = ~ᵇ p &ᵇ ~ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:91` — `p 'nor' (p 'xor' q) = p 'nor' q`. -/
theorem th91 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊽ᵇ (p ⊕ᵇ q) = p ⊽ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:92` — `p 'xor' (p 'nor' q) = q => p`. -/
theorem th92 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊕ᵇ (p ⊽ᵇ q) = q →ᵇ p := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:93` — `p 'nand' (p 'xor' q) = p => q`. -/
theorem th93 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊼ᵇ (p ⊕ᵇ q) = p →ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:94` — `p 'xor' (p 'nand' q) = p => q`. -/
theorem th94 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊕ᵇ (p ⊼ᵇ q) = p →ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:95` — `p 'xor' (p => q) = p 'nand' q`. -/
theorem th95 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊕ᵇ (p →ᵇ q) = p ⊼ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:96` — `p 'nand' (q 'xor' r) = (p '&' q) <=> (p '&' r)`. -/
theorem th96 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p ⊼ᵇ (q ⊕ᵇ r) = (p &ᵇ q) ↔ᵇ (p &ᵇ r) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:97` — `p 'xor' (p '&' q) = p '\' q`. -/
theorem th97 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊕ᵇ (p &ᵇ q) = p ∖ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:98` — `p '&' (p 'xor' q) = p '\' q`. -/
theorem th98 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p &ᵇ (p ⊕ᵇ q) = p ∖ᵇ q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:99` — `'not' p '&' (p 'xor' q) = q '\' p`. -/
theorem th99 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    ~ᵇ p &ᵇ (p ⊕ᵇ q) = q ∖ᵇ p := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:100` — `p 'xor' (p 'or' q) = q '\' p`. -/
theorem th100 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊕ᵇ (p |ᵇ q) = q ∖ᵇ p := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:101` — `p '&' q = TRUE implies p = TRUE & q = TRUE`. -/
theorem th101 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p &ᵇ q = TRUE → p = TRUE ∧ q = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:102` — `'not'(p '&' 'not' p) = TRUE`. -/
theorem th102 {p : TarskiSet.{u}} (hp : isBoolean p) :
    ~ᵇ (p &ᵇ ~ᵇ p) = TRUE := by
  rcases hp with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:103` — `p => p = TRUE`. -/
theorem th103 {p : TarskiSet.{u}} (hp : isBoolean p) :
    p →ᵇ p = TRUE := by
  rcases hp with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:104` — `p => (q => p) = TRUE`. -/
theorem th104 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p →ᵇ (q →ᵇ p) = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:105` — `p => ((p => q) => q) = TRUE`. -/
theorem th105 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p →ᵇ ((p →ᵇ q) →ᵇ q) = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:106` — `(p => q) => ((q => r) => (p => r)) = TRUE`. -/
theorem th106 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    (p →ᵇ q) →ᵇ ((q →ᵇ r) →ᵇ (p →ᵇ r)) = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:107` — `(p => q) => ((r => p) => (r => q)) = TRUE`. -/
theorem th107 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    (p →ᵇ q) →ᵇ ((r →ᵇ p) →ᵇ (r →ᵇ q)) = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:108` — `(p => (p => q)) => (p => q) = TRUE`. -/
theorem th108 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    (p →ᵇ (p →ᵇ q)) →ᵇ (p →ᵇ q) = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:109` — `(p => (q => r)) => ((p => q) => (p => r)) = TRUE`. -/
theorem th109 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    (p →ᵇ (q →ᵇ r)) →ᵇ ((p →ᵇ q) →ᵇ (p →ᵇ r)) = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:110` — `(p => (q => r)) => (q => (p => r)) = TRUE`. -/
theorem th110 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    (p →ᵇ (q →ᵇ r)) →ᵇ (q →ᵇ (p →ᵇ r)) = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:111` — `((p => q) => r) => (q => r) = TRUE`. -/
theorem th111 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    ((p →ᵇ q) →ᵇ r) →ᵇ (q →ᵇ r) = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:112` — `(TRUE => p) => p = TRUE`. -/
theorem th112 {p : TarskiSet.{u}} (hp : isBoolean p) :
    (TRUE →ᵇ p) →ᵇ p = TRUE := by
  rcases hp with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:113` — `p => q = TRUE implies (q => r) => (p => r) = TRUE`. -/
theorem th113 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p →ᵇ q = TRUE → (q →ᵇ r) →ᵇ (p →ᵇ r) = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:114` — `p => (p => q) = TRUE implies p => q = TRUE`. -/
theorem th114 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p →ᵇ (p →ᵇ q) = TRUE → p →ᵇ q = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:115` — `p => (q => r) = TRUE implies (p => q) => (p =>r) = TRUE`. -/
theorem th115 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p →ᵇ (q →ᵇ r) = TRUE → (p →ᵇ q) →ᵇ (p →ᵇ r) = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:116` — `p => q = TRUE & q => p = TRUE implies p = q`. -/
theorem th116 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p →ᵇ q = TRUE ∧ q →ᵇ p = TRUE → p = q := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:117` — `p => q = TRUE & q => r = TRUE implies p => r = TRUE`. -/
theorem th117 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p →ᵇ q = TRUE ∧ q →ᵇ r = TRUE → p →ᵇ r = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:118` — `('not' p => p) => p = TRUE`. -/
theorem th118 {p : TarskiSet.{u}} (hp : isBoolean p) :
    ( ~ᵇ p →ᵇ p) →ᵇ p = TRUE := by
  rcases hp with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:119` — `'not' p = TRUE implies p => q = TRUE`. -/
theorem th119 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    ~ᵇ p = TRUE → p →ᵇ q = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:120` — `p => q = TRUE & p => 'not' q = TRUE implies 'not' p = TRUE`. -/
theorem th120 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p →ᵇ q = TRUE ∧ p →ᵇ ~ᵇ q = TRUE → ~ᵇ p = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:121` — `(p => q) => ('not' (q '&' r) => 'not' (p '&' r)) = TRUE`. -/
theorem th121 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    (p →ᵇ q) →ᵇ ( ~ᵇ (q &ᵇ r) →ᵇ ~ᵇ (p &ᵇ r)) = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:122` — `p 'or' (p => q) = TRUE`. -/
theorem th122 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p |ᵇ (p →ᵇ q) = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:123` — `p => (p 'or' q) = TRUE`. -/
theorem th123 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p →ᵇ (p |ᵇ q) = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:124` — `'not' q 'or' (q => p => p) = TRUE`. -/
theorem th124 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    ~ᵇ q |ᵇ (q →ᵇ p →ᵇ p) = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:125` — `p <=> p = TRUE`. -/
theorem th125 {p : TarskiSet.{u}} (hp : isBoolean p) :
    p ↔ᵇ p = TRUE := by
  rcases hp with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:126` — `p <=> q <=> r <=> p <=> (q <=> r) = TRUE`. -/
theorem th126 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p ↔ᵇ q ↔ᵇ r ↔ᵇ p ↔ᵇ (q ↔ᵇ r) = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:127` — `p <=> q = TRUE & q <=> r = TRUE implies p <=> r = TRUE`. -/
theorem th127 {p q r : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) :
    p ↔ᵇ q = TRUE ∧ q ↔ᵇ r = TRUE → p ↔ᵇ r = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:128` — `p <=> q = TRUE & r <=> s = TRUE implies (p <=> r) <=> (q <=> s) = TRUE`. -/
theorem th128 {p q r s : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) (hs : isBoolean s) :
    p ↔ᵇ q = TRUE ∧ r ↔ᵇ s = TRUE → (p ↔ᵇ r) ↔ᵇ (q ↔ᵇ s) = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:129` — `'not' (p <=> 'not' p) = TRUE`. -/
theorem th129 {p : TarskiSet.{u}} (hp : isBoolean p) :
    ~ᵇ (p ↔ᵇ ~ᵇ p) = TRUE := by
  rcases hp with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:130` — `p <=> q = TRUE & r <=> s = TRUE implies (p '&' r) <=> (q '&' s) = TRUE`. -/
theorem th130 {p q r s : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) (hs : isBoolean s) :
    p ↔ᵇ q = TRUE ∧ r ↔ᵇ s = TRUE → (p &ᵇ r) ↔ᵇ (q &ᵇ s) = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:131` — `p <=> q = TRUE & r <=> s = TRUE implies (p 'or' r) <=> (q 'or' s) = TRUE`. -/
theorem th131 {p q r s : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) (hs : isBoolean s) :
    p ↔ᵇ q = TRUE ∧ r ↔ᵇ s = TRUE → (p |ᵇ r) ↔ᵇ (q |ᵇ s) = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:132` — `p <=> q = TRUE iff p => q = TRUE & q => p = TRUE`. -/
theorem th132 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    (p ↔ᵇ q = TRUE) ↔ (p →ᵇ q = TRUE ∧ q →ᵇ p = TRUE) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:133` — `p <=> q = TRUE & r <=> s = TRUE implies (p => r) <=> (q => s) = TRUE`. -/
theorem th133 {p q r s : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) (hr : isBoolean r) (hs : isBoolean s) :
    p ↔ᵇ q = TRUE ∧ r ↔ᵇ s = TRUE → (p →ᵇ r) ↔ᵇ (q →ᵇ s) = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:134` — `'not' (p 'nor' 'not' p) = TRUE`. -/
theorem th134 {p : TarskiSet.{u}} (hp : isBoolean p) :
    ~ᵇ (p ⊽ᵇ ~ᵇ p) = TRUE := by
  rcases hp with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:135` — `p 'nand' 'not' p = TRUE`. -/
theorem th135 {p : TarskiSet.{u}} (hp : isBoolean p) :
    p ⊼ᵇ ~ᵇ p = TRUE := by
  rcases hp with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:136` — `p 'or' (p 'nand' q) = TRUE`. -/
theorem th136 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p |ᵇ (p ⊼ᵇ q) = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:137` — `p 'nand' (p 'nor' q) = TRUE`. -/
theorem th137 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊼ᵇ (p ⊽ᵇ q) = TRUE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:138` — `p '&' 'not' p = FALSE`. -/
theorem th138 {p : TarskiSet.{u}} (hp : isBoolean p) :
    p &ᵇ ~ᵇ p = FALSE := by
  rcases hp with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:139` — `p '&' p = FALSE implies p = FALSE`. -/
theorem th139 {p : TarskiSet.{u}} (hp : isBoolean p) :
    p &ᵇ p = FALSE → p = FALSE := by
  rcases hp with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:140` — `p '&' q = FALSE implies p = FALSE or q = FALSE`. -/
theorem th140 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p &ᵇ q = FALSE → p = FALSE ∨ q = FALSE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:141` — `'not' (p => p) = FALSE`. -/
theorem th141 {p : TarskiSet.{u}} (hp : isBoolean p) :
    ~ᵇ (p →ᵇ p) = FALSE := by
  rcases hp with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:142` — `p <=> 'not' p = FALSE`. -/
theorem th142 {p : TarskiSet.{u}} (hp : isBoolean p) :
    p ↔ᵇ ~ᵇ p = FALSE := by
  rcases hp with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:143` — `'not'(p <=> p) = FALSE`. -/
theorem th143 {p : TarskiSet.{u}} (hp : isBoolean p) :
    ~ᵇ (p ↔ᵇ p) = FALSE := by
  rcases hp with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:144` — `p '&' (p 'nor' q) = FALSE`. -/
theorem th144 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p &ᵇ (p ⊽ᵇ q) = FALSE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:145` — `p 'nor' (p => q) = FALSE`. -/
theorem th145 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊽ᵇ (p →ᵇ q) = FALSE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:146` — `p 'nor' (p 'nand' q) = FALSE`. -/
theorem th146 {p q : TarskiSet.{u}} (hp : isBoolean p) (hq : isBoolean q) :
    p ⊽ᵇ (p ⊼ᵇ q) = FALSE := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> bool_eval

/-- `XBOOLEAN:147` — `p 'xor' p = FALSE`. -/
theorem th147 {p : TarskiSet.{u}} (hp : isBoolean p) :
    p ⊕ᵇ p = FALSE := by
  rcases hp with rfl | rfl <;> bool_eval

end XBOOLEAN
