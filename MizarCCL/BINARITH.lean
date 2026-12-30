module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.NUMBERS
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.XXREAL_0
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.NAT_D
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_3
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_4
public import MizarCCL.BINOP_1
public import MizarCCL.BINOP_2
public import MizarCCL.FINSOP_1
public import MizarCCL.XBOOLEAN
public import MizarCCL.MARGREL1
public import MizarCCL.POWER

/-!
# MML Article `BINARITH` (index 121)

Translation of MML article `BINARITH` ("Binary Arithmetics", by Takaya Nishiyama and Yasuho Mizuhara).

Contents:
- Theorems `th1`–`th22` (0 canceled):
  - `th1`–`th2`: indexing `z ^ <*d*>`;
  - `th3`–`th13`: Boolean algebra identities for `'not'`, `'&'`, `'or'`, `'xor'`;
  - `th14`–`th16`: 1-bit Boolean tuples and `Absval`;
  - `th17`–`th20`: inductive recurrences for `carry`, `add_ovfl`, `z1 + z2`, and `Absval`;
  - `th21`–`th22`: correctness of binary addition with overflow bit and for summable tuples.
- Definitions `Def1`–`Def7`: `notTuple` (`'not' x`), `carry(x, y)`, `Binary(x)`,
  `Absval(x)`, `addTuple` (`x + y`), `add_ovfl(z1, z2)`, `are_summable`.
- Redefinitions: `bor`/`bxor` on `BOOLEAN`, `z1 ^ z2` as `Tuple of n1+n2, D`,
  `<*d*>` as `Tuple of 1, D`.
-/

@[expose] public section

namespace BINARITH

attribute [local instance] Classical.propDecidable

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

-- ============================================================================
-- Local helpers
-- ============================================================================

noncomputable def two : TarskiSet.{u} := FUNCT_3.one +ᶜ FUNCT_3.one

private theorem mem_BOOLEAN_iff {x : TarskiSet.{u}} :
    x ∈ MARGREL1.BOOLEAN ↔ x = XBOOLEAN.FALSE ∨ x = XBOOLEAN.TRUE :=
  TARSKI.def2 XBOOLEAN.FALSE XBOOLEAN.TRUE x

private theorem FALSE_mem_BOOLEAN : XBOOLEAN.FALSE ∈ (MARGREL1.BOOLEAN : TarskiSet.{u}) :=
  mem_BOOLEAN_iff.mpr (Or.inl rfl)

private theorem TRUE_mem_BOOLEAN : XBOOLEAN.TRUE ∈ (MARGREL1.BOOLEAN : TarskiSet.{u}) :=
  mem_BOOLEAN_iff.mpr (Or.inr rfl)

theorem nat_mem_NAT {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    k ∈ (NUMBERS.NAT : TarskiSet.{u}) := hk

private theorem mem_NAT_isNatural {k : TarskiSet.{u}} (hk : k ∈ (NUMBERS.NAT : TarskiSet.{u})) :
    ORDINAL1.isNatural k := hk

private theorem NAT_ne_empty : (NUMBERS.NAT : TarskiSet.{u}) ≠ ∅ := fun h => by
  have h0 : (∅ : TarskiSet.{u}) ∈ NUMBERS.NAT := nat_mem_NAT ORDINAL1.empty_isNatural
  rw [h] at h0; exact (XBOOLE_0.empty_iff ∅).mp h0

private theorem nat_isReal {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    XREAL_0.isReal k := NUMBERS.NAT_sub_REAL k hk

private theorem nat_isComplex {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    XCMPLX_0.isComplex k := XREAL_0.real_isComplex (nat_isReal hk)

theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have heq : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ := TARSKI.extensionality fun w => by
    change w ∈ TARSKI.singleton ∅ ↔ w ∈ (∅ : TarskiSet.{u}) ∪ TARSKI.singleton ∅
    rw [XBOOLE_0.def3]; exact ⟨Or.inr, fun h => h.elim (fun h0 => ((XBOOLE_0.empty_iff w).mp h0).elim) id⟩
  rw [heq]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem two_isNatural : ORDINAL1.isNatural (two : TarskiSet.{u}) :=
  NAT_1.add_isNatural one_isNatural one_isNatural

private theorem two_isReal : XREAL_0.isReal (two : TarskiSet.{u}) :=
  nat_isReal two_isNatural

private theorem two_isComplex : XCMPLX_0.isComplex (two : TarskiSet.{u}) :=
  nat_isComplex two_isNatural

private theorem real_add_zero {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ ∅ = a := by
  rw [XCMPLX_0.add_real ha (nat_isReal ORDINAL1.empty_isNatural)]; exact ARYTM_0.th11 ha (nat_isReal ORDINAL1.empty_isNatural) rfl

private theorem real_zero_add {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : ∅ +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (nat_isComplex ORDINAL1.empty_isNatural) (XREAL_0.real_isComplex ha)]
  exact real_add_zero ha

private theorem real_mul_one {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ FUNCT_3.one = a := by
  rw [XCMPLX_0.mul_real ha (nat_isReal one_isNatural)]; exact ARYTM_0.th19 ha (nat_isReal one_isNatural) rfl

private theorem le_antisymm_nat {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (XREAL_0.real_isExtReal (nat_isReal ha)) (XREAL_0.real_isExtReal (nat_isReal hb)) h1 h2

private theorem lt_of_not_le_nat {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (h : ¬ b ≤ᵉ a) : a <ᵉ b :=
  ⟨(XXREAL_0.le_connected (XREAL_0.real_isExtReal (nat_isReal ha))
    (XREAL_0.real_isExtReal (nat_isReal hb))).resolve_right h,
   fun heq => h (heq ▸ XXREAL_0.le_refl (XREAL_0.real_isExtReal (nat_isReal ha)))⟩

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨NAT_1.th2 one_isNatural, XBOOLEAN.FALSE_ne_TRUE⟩

private theorem le_refl_nat {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) : k ≤ᵉ k :=
  XXREAL_0.le_refl (XREAL_0.real_isExtReal (nat_isReal hk))

private theorem lt_add_one {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    k <ᵉ (k +ᶜ FUNCT_3.one) :=
  XREAL_1.th29 (nat_isReal one_isNatural) (nat_isReal hk) zero_lt_one

private theorem add_one_ne_zero {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    (k +ᶜ FUNCT_3.one) ≠ ∅ := fun h => by
  have hlt := lt_add_one hk
  rw [h] at hlt
  exact hlt.2 (le_antisymm_nat ORDINAL1.empty_isNatural hk (NAT_1.th2 hk) hlt.1).symm

private theorem one_le_of_ne_zero {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (h0 : k ≠ ∅) :
    FUNCT_3.one ≤ᵉ k :=
  Classical.byContradiction fun h => h0 (NAT_1.th14 hk (lt_of_not_le_nat hk one_isNatural h))

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ two :=
  ⟨XXREAL_0.th2 (XREAL_0.real_isExtReal (nat_isReal ORDINAL1.empty_isNatural))
    (XREAL_0.real_isExtReal (nat_isReal one_isNatural))
    (XREAL_0.real_isExtReal two_isReal) zero_lt_one.1 (lt_add_one one_isNatural).1,
   fun heq => (lt_add_one one_isNatural).2
    (le_antisymm_nat one_isNatural two_isNatural (lt_add_one one_isNatural).1 (by change two ≤ᵉ FUNCT_3.one; rw [← heq]; exact zero_lt_one.1))⟩

theorem two_pow_isNatural {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    ORDINAL1.isNatural (POWER.toPower two k) := by
  refine NAT_1.sch_Ind (P := fun m => ORDINAL1.isNatural (POWER.toPower two m)) ?_ ?_ k hk
  · rw [POWER.th24 two_isReal]; exact one_isNatural
  · intro m hm ih
    rw [POWER.th27 two_isReal (nat_isReal hm) (nat_isReal one_isNatural) zero_lt_two,
        POWER.th25 two_isReal]
    exact NAT_1.mul_isNatural ih two_isNatural

private theorem two_pow_succ {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    POWER.toPower two (k +ᶜ FUNCT_3.one) = POWER.toPower two k +ᶜ POWER.toPower two k := by
  rw [POWER.th27 two_isReal (nat_isReal hk) (nat_isReal one_isNatural) zero_lt_two,
      POWER.th25 two_isReal]
  have hc := nat_isComplex (two_pow_isNatural hk)
  have h1c := nat_isComplex one_isNatural
  change POWER.toPower two k *ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) = POWER.toPower two k +ᶜ POWER.toPower two k
  rw [XCMPLX_1.th8 hc h1c h1c, real_mul_one (nat_isReal (two_pow_isNatural hk))]

theorem seg_isNatural {n i : TarskiSet.{u}} (hi : i ∈ FINSEQ_1.Seg n) :
    ORDINAL1.isNatural i := ((FINSEQ_1.def1 n i).mp hi).1

private theorem tuple_dom {n D z : TarskiSet.{u}} (hz : FINSEQ_2.isTupleOf n D z) :
    RELAT_1.dom z = FINSEQ_1.Seg n := by
  rw [← hz.2]; exact (FINSEQ_1.def3 hz.1.1).symm

theorem tuple_apply_mem {n D z i : TarskiSet.{u}} (hz : FINSEQ_2.isTupleOf n D z)
    (hi : i ∈ FINSEQ_1.Seg n) : FUNCT_1.apply z i ∈ D := by
  have hdom : i ∈ RELAT_1.dom z := (tuple_dom hz).symm ▸ hi
  exact hz.1.2 _ ((FUNCT_1.def3 hz.1.1.1.2).mpr ⟨i, hdom, rfl⟩)

private theorem tuple_ext {n D z1 z2 : TarskiSet.{u}}
    (hz1 : FINSEQ_2.isTupleOf n D z1) (hz2 : FINSEQ_2.isTupleOf n D z2)
    (h : ∀ i, i ∈ FINSEQ_1.Seg n → FUNCT_1.apply z1 i = FUNCT_1.apply z2 i) : z1 = z2 :=
  FUNCT_1.th2 hz1.1.1.1 hz2.1.1.1 ((tuple_dom hz1).trans (tuple_dom hz2).symm)
    fun i hi => h i ((tuple_dom hz1) ▸ hi)

theorem mk_tuple {n D : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (F : TarskiSet.{u} → TarskiSet.{u}) (hF : ∀ i, i ∈ FINSEQ_1.Seg n → F i ∈ D) :
    ∃ z, FINSEQ_2.isTupleOf n D z ∧ ∀ i, i ∈ FINSEQ_1.Seg n → FUNCT_1.apply z i = F i := by
  obtain ⟨z, hzf, hzdom, hzapp⟩ := FUNCT_1.sch_Lambda (FINSEQ_1.Seg n) F
  have hzseq : FINSEQ_1.isFinSequence z := ⟨hzf, n, hn, hzdom⟩
  have hzr : RELAT_1.rng z ⊆ D := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hzf.2).mp hy
    rw [hzdom] at hi; rw [hzapp i hi]; exact hF i hi
  have hlen : FINSEQ_1.len z = n := by
    show CARD_1.card z = n
    rw [CARD_1.th62 hzf, hzdom, FINSEQ_1.th57 hn]
  exact ⟨z, ⟨⟨hzseq, hzr⟩, hlen⟩, hzapp⟩

private theorem singletonSeq_isTupleOf_aux {D d : TarskiSet.{u}} (hd : d ∈ D) :
    FINSEQ_2.isTupleOf FUNCT_3.one D (FINSEQ_1.singletonSeq d) :=
  (FINSEQ_2.mem_tuplesOn_iff FUNCT_3.one D _).mp (FINSEQ_2.th98 hd)

private theorem singletonSeq_apply (d : TarskiSet.{u}) :
    FUNCT_1.apply (FINSEQ_1.singletonSeq d) FUNCT_3.one = d :=
  ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence d)).mp rfl).2

-- ============================================================================
-- Section 1: Indexing z ^ <*d*> and Boolean identities (th1–th13)
-- ============================================================================

/-- `BINARITH:1`: for `i ∈ Seg n`, `(z ^ <*d*>).i = z.i`. -/
theorem th1 {i n D d z : TarskiSet.{u}} (_hi : ORDINAL1.isNatural i) (_hn : ORDINAL1.isNatural n)
    (hz : FINSEQ_2.isTupleOf n D z) (hiSeg : i ∈ FINSEQ_1.Seg n) :
    FUNCT_1.apply (FINSEQ_1.concat z (FINSEQ_1.singletonSeq d)) i = FUNCT_1.apply z i := by
  have hdom : i ∈ RELAT_1.dom z := (tuple_dom hz).symm ▸ hiSeg
  exact (FINSEQ_1.def7 hz.1.1 (FINSEQ_1.singletonSeq_isFinSequence d)).2.1 i hdom

/-- `BINARITH:2`: `(z ^ <*d*>).(n + 1) = d`. -/
theorem th2 {n D d z : TarskiSet.{u}} (_hn : ORDINAL1.isNatural n)
    (hz : FINSEQ_2.isTupleOf n D z) :
    FUNCT_1.apply (FINSEQ_1.concat z (FINSEQ_1.singletonSeq d)) (n +ᶜ FUNCT_3.one) = d := by
  rw [← hz.2]
  exact FINSEQ_1.th42 hz.1.1 d

/-- Redefinition: `bor` on `BOOLEAN` returns an element of `BOOLEAN`. -/
theorem bor_mem_BOOLEAN {x y : TarskiSet.{u}}
    (hx : x ∈ MARGREL1.BOOLEAN) (hy : y ∈ MARGREL1.BOOLEAN) :
    XBOOLEAN.bor x y ∈ MARGREL1.BOOLEAN := by
  rcases mem_BOOLEAN_iff.mp hx with rfl | rfl <;>
  rcases mem_BOOLEAN_iff.mp hy with rfl | rfl
  · rw [XBOOLEAN.bor_FALSE_FALSE]; exact FALSE_mem_BOOLEAN
  · rw [XBOOLEAN.bor_FALSE_TRUE]; exact TRUE_mem_BOOLEAN
  · rw [XBOOLEAN.bor_TRUE_FALSE]; exact TRUE_mem_BOOLEAN
  · rw [XBOOLEAN.bor_TRUE_TRUE]; exact TRUE_mem_BOOLEAN

/-- Redefinition: `bxor` on `BOOLEAN` returns an element of `BOOLEAN`. -/
theorem bxor_mem_BOOLEAN {x y : TarskiSet.{u}}
    (hx : x ∈ MARGREL1.BOOLEAN) (hy : y ∈ MARGREL1.BOOLEAN) :
    XBOOLEAN.bxor x y ∈ MARGREL1.BOOLEAN := by
  rcases mem_BOOLEAN_iff.mp hx with rfl | rfl <;>
  rcases mem_BOOLEAN_iff.mp hy with rfl | rfl
  · rw [XBOOLEAN.bxor_FALSE_FALSE]; exact FALSE_mem_BOOLEAN
  · rw [XBOOLEAN.bxor_FALSE_TRUE]; exact TRUE_mem_BOOLEAN
  · rw [XBOOLEAN.bxor_TRUE_FALSE]; exact TRUE_mem_BOOLEAN
  · rw [XBOOLEAN.bxor_TRUE_TRUE]; exact FALSE_mem_BOOLEAN

private theorem band_mem_BOOLEAN {x y : TarskiSet.{u}}
    (hx : x ∈ MARGREL1.BOOLEAN) (hy : y ∈ MARGREL1.BOOLEAN) :
    XBOOLEAN.band x y ∈ MARGREL1.BOOLEAN := by
  rcases mem_BOOLEAN_iff.mp hx with rfl | rfl <;>
  rcases mem_BOOLEAN_iff.mp hy with rfl | rfl
  · rw [XBOOLEAN.band_FALSE_FALSE]; exact FALSE_mem_BOOLEAN
  · rw [XBOOLEAN.band_FALSE_TRUE]; exact FALSE_mem_BOOLEAN
  · rw [XBOOLEAN.band_TRUE_FALSE]; exact FALSE_mem_BOOLEAN
  · rw [XBOOLEAN.band_TRUE_TRUE]; exact TRUE_mem_BOOLEAN

theorem bnot_mem_BOOLEAN {x : TarskiSet.{u}} (hx : x ∈ MARGREL1.BOOLEAN) :
    XBOOLEAN.bnot x ∈ MARGREL1.BOOLEAN := by
  rcases mem_BOOLEAN_iff.mp hx with rfl | rfl
  · rw [XBOOLEAN.bnot_FALSE]; exact TRUE_mem_BOOLEAN
  · rw [XBOOLEAN.bnot_TRUE]; exact FALSE_mem_BOOLEAN

/-- `BINARITH:3`: `x 'or' FALSE = x`. -/
theorem th3 {x : TarskiSet.{u}} (hx : x ∈ MARGREL1.BOOLEAN) :
    XBOOLEAN.bor x XBOOLEAN.FALSE = x := by
  rcases mem_BOOLEAN_iff.mp hx with rfl | rfl
  · exact XBOOLEAN.bor_FALSE_FALSE
  · exact XBOOLEAN.bor_TRUE_FALSE

/-- `BINARITH:4`: `'not' (x '&' y) = 'not' x 'or' 'not' y`. -/
theorem th4 {x y : TarskiSet.{u}} (hx : x ∈ MARGREL1.BOOLEAN) (hy : y ∈ MARGREL1.BOOLEAN) :
    XBOOLEAN.bnot (XBOOLEAN.band x y) = XBOOLEAN.bor (XBOOLEAN.bnot x) (XBOOLEAN.bnot y) := by
  rcases mem_BOOLEAN_iff.mp hx with rfl | rfl <;>
  rcases mem_BOOLEAN_iff.mp hy with rfl | rfl <;>
  simp [XBOOLEAN.bnot_FALSE, XBOOLEAN.bnot_TRUE, XBOOLEAN.band_FALSE_FALSE, XBOOLEAN.band_FALSE_TRUE,
        XBOOLEAN.band_TRUE_FALSE, XBOOLEAN.band_TRUE_TRUE, XBOOLEAN.bor_FALSE_FALSE,
        XBOOLEAN.bor_FALSE_TRUE, XBOOLEAN.bor_TRUE_FALSE, XBOOLEAN.bor_TRUE_TRUE]

/-- `BINARITH:5`: `'not' (x 'or' y) = 'not' x '&' 'not' y`. -/
theorem th5 {x y : TarskiSet.{u}} (hx : x ∈ MARGREL1.BOOLEAN) (hy : y ∈ MARGREL1.BOOLEAN) :
    XBOOLEAN.bnot (XBOOLEAN.bor x y) = XBOOLEAN.band (XBOOLEAN.bnot x) (XBOOLEAN.bnot y) := by
  rcases mem_BOOLEAN_iff.mp hx with rfl | rfl <;>
  rcases mem_BOOLEAN_iff.mp hy with rfl | rfl <;>
  simp [XBOOLEAN.bnot_FALSE, XBOOLEAN.bnot_TRUE, XBOOLEAN.band_FALSE_FALSE, XBOOLEAN.band_FALSE_TRUE,
        XBOOLEAN.band_TRUE_FALSE, XBOOLEAN.band_TRUE_TRUE, XBOOLEAN.bor_FALSE_FALSE,
        XBOOLEAN.bor_FALSE_TRUE, XBOOLEAN.bor_TRUE_FALSE, XBOOLEAN.bor_TRUE_TRUE]

/-- `BINARITH:6`: `x '&' y = 'not' ('not' x 'or' 'not' y)`. -/
theorem th6 {x y : TarskiSet.{u}} (hx : x ∈ MARGREL1.BOOLEAN) (hy : y ∈ MARGREL1.BOOLEAN) :
    XBOOLEAN.band x y = XBOOLEAN.bnot (XBOOLEAN.bor (XBOOLEAN.bnot x) (XBOOLEAN.bnot y)) := by
  rcases mem_BOOLEAN_iff.mp hx with rfl | rfl <;>
  rcases mem_BOOLEAN_iff.mp hy with rfl | rfl <;>
  simp [XBOOLEAN.bnot_FALSE, XBOOLEAN.bnot_TRUE, XBOOLEAN.band_FALSE_FALSE, XBOOLEAN.band_FALSE_TRUE,
        XBOOLEAN.band_TRUE_FALSE, XBOOLEAN.band_TRUE_TRUE, XBOOLEAN.bor_FALSE_FALSE,
        XBOOLEAN.bor_FALSE_TRUE, XBOOLEAN.bor_TRUE_FALSE, XBOOLEAN.bor_TRUE_TRUE]

/-- `BINARITH:7`: `TRUE 'xor' x = 'not' x`. -/
theorem th7 {x : TarskiSet.{u}} (hx : x ∈ MARGREL1.BOOLEAN) :
    XBOOLEAN.bxor XBOOLEAN.TRUE x = XBOOLEAN.bnot x := by
  rcases mem_BOOLEAN_iff.mp hx with rfl | rfl <;>
  simp [XBOOLEAN.bxor_TRUE_FALSE, XBOOLEAN.bxor_TRUE_TRUE, XBOOLEAN.bnot_FALSE, XBOOLEAN.bnot_TRUE]

/-- `BINARITH:8`: `FALSE 'xor' x = x`. -/
theorem th8 {x : TarskiSet.{u}} (hx : x ∈ MARGREL1.BOOLEAN) :
    XBOOLEAN.bxor XBOOLEAN.FALSE x = x := by
  rcases mem_BOOLEAN_iff.mp hx with rfl | rfl <;>
  simp [XBOOLEAN.bxor_FALSE_FALSE, XBOOLEAN.bxor_FALSE_TRUE]

/-- `BINARITH:9`: `x '&' x = x`. -/
theorem th9 {x : TarskiSet.{u}} (hx : x ∈ MARGREL1.BOOLEAN) :
    XBOOLEAN.band x x = x := by
  rcases mem_BOOLEAN_iff.mp hx with rfl | rfl
  · exact XBOOLEAN.band_FALSE_FALSE
  · exact XBOOLEAN.band_TRUE_TRUE

/-- `BINARITH:10`: `x 'or' TRUE = TRUE`. -/
theorem th10 {x : TarskiSet.{u}} (hx : x ∈ MARGREL1.BOOLEAN) :
    XBOOLEAN.bor x XBOOLEAN.TRUE = XBOOLEAN.TRUE := by
  rcases mem_BOOLEAN_iff.mp hx with rfl | rfl
  · exact XBOOLEAN.bor_FALSE_TRUE
  · exact XBOOLEAN.bor_TRUE_TRUE

/-- `BINARITH:11`: `(x 'or' y) 'or' z = x 'or' (y 'or' z)`. -/
theorem th11 {x y z : TarskiSet.{u}} (hx : x ∈ MARGREL1.BOOLEAN)
    (hy : y ∈ MARGREL1.BOOLEAN) (hz : z ∈ MARGREL1.BOOLEAN) :
    XBOOLEAN.bor (XBOOLEAN.bor x y) z = XBOOLEAN.bor x (XBOOLEAN.bor y z) := by
  rcases mem_BOOLEAN_iff.mp hx with rfl | rfl <;>
  rcases mem_BOOLEAN_iff.mp hy with rfl | rfl <;>
  rcases mem_BOOLEAN_iff.mp hz with rfl | rfl <;>
  simp [XBOOLEAN.bor_FALSE_FALSE, XBOOLEAN.bor_FALSE_TRUE, XBOOLEAN.bor_TRUE_FALSE, XBOOLEAN.bor_TRUE_TRUE]

/-- `BINARITH:12`: `x 'or' x = x`. -/
theorem th12 {x : TarskiSet.{u}} (hx : x ∈ MARGREL1.BOOLEAN) :
    XBOOLEAN.bor x x = x := by
  rcases mem_BOOLEAN_iff.mp hx with rfl | rfl
  · exact XBOOLEAN.bor_FALSE_FALSE
  · exact XBOOLEAN.bor_TRUE_TRUE

/-- `BINARITH:13`: `TRUE 'xor' FALSE = TRUE`. -/
theorem th13 : XBOOLEAN.bxor (XBOOLEAN.TRUE : TarskiSet.{u}) XBOOLEAN.FALSE = XBOOLEAN.TRUE :=
  XBOOLEAN.bxor_TRUE_FALSE

-- ============================================================================
-- Section 2: Definitions Def1–Def7
-- ============================================================================

/-- `BINARITH:def 1`: bitwise negation `'not' x` of an `n`-bit Boolean tuple. -/
noncomputable def notTuple (n x : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ORDINAL1.isNatural n ∧ FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN x then
    Classical.choose (mk_tuple h.1 (fun i => XBOOLEAN.bnot (FUNCT_1.apply x i))
      (fun _i hi => bnot_mem_BOOLEAN (tuple_apply_mem h.2 hi)))
  else ∅

theorem def1 {n x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN x) :
    FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN (notTuple n x) ∧
    ∀ i, i ∈ FINSEQ_1.Seg n → FUNCT_1.apply (notTuple n x) i = XBOOLEAN.bnot (FUNCT_1.apply x i) := by
  have h : ORDINAL1.isNatural n ∧ FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN x := ⟨hn, hx⟩
  simpa [notTuple, dite_eq_left h] using
    Classical.choose_spec (mk_tuple h.1 (fun i => XBOOLEAN.bnot (FUNCT_1.apply x i))
      (fun i hi => bnot_mem_BOOLEAN (tuple_apply_mem h.2 hi)))

/-- Majority (carry-out) bit for 3 Boolean inputs. -/
noncomputable def maj3 (a b c : TarskiSet.{u}) : TarskiSet.{u} :=
  XBOOLEAN.bor (XBOOLEAN.bor (XBOOLEAN.band a b) (XBOOLEAN.band a c)) (XBOOLEAN.band b c)

private theorem maj3_mem_BOOLEAN {a b c : TarskiSet.{u}}
    (ha : a ∈ MARGREL1.BOOLEAN) (hb : b ∈ MARGREL1.BOOLEAN) (hc : c ∈ MARGREL1.BOOLEAN) :
    maj3 a b c ∈ MARGREL1.BOOLEAN :=
  bor_mem_BOOLEAN (bor_mem_BOOLEAN (band_mem_BOOLEAN ha hb) (band_mem_BOOLEAN ha hc)) (band_mem_BOOLEAN hb hc)

theorem carry_exists {n x y : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅)
    (hx : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN x) (hy : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN y) :
    ∃ c, FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN c ∧
      FUNCT_1.apply c FUNCT_3.one = XBOOLEAN.FALSE ∧
      ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i <ᵉ n →
        FUNCT_1.apply c (i +ᶜ FUNCT_3.one) =
          maj3 (FUNCT_1.apply x i) (FUNCT_1.apply y i) (FUNCT_1.apply c i) := by
  have hmain : ∀ k, ORDINAL1.isNatural k → k ≠ ∅ → k ≤ᵉ n →
      ∃ c, FINSEQ_2.isTupleOf k MARGREL1.BOOLEAN c ∧
        FUNCT_1.apply c FUNCT_3.one = XBOOLEAN.FALSE ∧
        ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i <ᵉ k →
          FUNCT_1.apply c (i +ᶜ FUNCT_3.one) =
            maj3 (FUNCT_1.apply x i) (FUNCT_1.apply y i) (FUNCT_1.apply c i) := by
    intro k hk
    refine NAT_1.sch_Ind (P := fun m => m ≠ ∅ → m ≤ᵉ n →
      ∃ c, FINSEQ_2.isTupleOf m MARGREL1.BOOLEAN c ∧
        FUNCT_1.apply c FUNCT_3.one = XBOOLEAN.FALSE ∧
        ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i <ᵉ m →
          FUNCT_1.apply c (i +ᶜ FUNCT_3.one) =
            maj3 (FUNCT_1.apply x i) (FUNCT_1.apply y i) (FUNCT_1.apply c i)) ?_ ?_ k hk
    · intro h0; exact (h0 rfl).elim
    · intro m hm ih _ hm1_le
      by_cases hm0 : m = ∅
      · subst hm0
        have h01 : (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one = FUNCT_3.one :=
          real_zero_add (nat_isReal one_isNatural)
        rw [h01]
        refine ⟨FINSEQ_1.singletonSeq XBOOLEAN.FALSE,
          singletonSeq_isTupleOf_aux FALSE_mem_BOOLEAN,
          singletonSeq_apply XBOOLEAN.FALSE, fun i hi h1i hilt => ?_⟩
        exact (hilt.2 (le_antisymm_nat hi one_isNatural hilt.1 h1i)).elim
      · have hm_lt_m1 : m <ᵉ (m +ᶜ FUNCT_3.one) := lt_add_one hm
        have hm_le_n : m ≤ᵉ n :=
          (XXREAL_0.th2 (XREAL_0.real_isExtReal (nat_isReal hm))
            (XREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural hm one_isNatural)))
            (XREAL_0.real_isExtReal (nat_isReal hn)) hm_lt_m1.1 hm1_le)
        obtain ⟨c, hc_tup, hc1, hcrec⟩ := ih hm0 hm_le_n
        have h1m : FUNCT_3.one ≤ᵉ m := one_le_of_ne_zero hm hm0
        have hm_seg_n : m ∈ FINSEQ_1.Seg n := (FINSEQ_1.th1 hm).mpr ⟨h1m, hm_le_n⟩
        have hm_seg_m : m ∈ FINSEQ_1.Seg m := (FINSEQ_1.th1 hm).mpr ⟨h1m, le_refl_nat hm⟩
        let d := maj3 (FUNCT_1.apply x m) (FUNCT_1.apply y m) (FUNCT_1.apply c m)
        have hd_mem : d ∈ MARGREL1.BOOLEAN :=
          maj3_mem_BOOLEAN (tuple_apply_mem hx hm_seg_n) (tuple_apply_mem hy hm_seg_n) (tuple_apply_mem hc_tup hm_seg_m)
        have hcd_tup : FINSEQ_2.isTupleOf (m +ᶜ FUNCT_3.one) MARGREL1.BOOLEAN
            (FINSEQ_1.concat c (FINSEQ_1.singletonSeq d)) :=
          FINSEQ_2.th107 hc_tup (singletonSeq_isTupleOf_aux hd_mem)
        refine ⟨FINSEQ_1.concat c (FINSEQ_1.singletonSeq d), hcd_tup, ?_, ?_⟩
        · have h1_seg_m : FUNCT_3.one ∈ FINSEQ_1.Seg m := (FINSEQ_1.th1 one_isNatural).mpr ⟨le_refl_nat one_isNatural, h1m⟩
          rw [th1 one_isNatural hm hc_tup h1_seg_m, hc1]
        · intro i hi h1i hi_lt
          have hi_le_m : i ≤ᵉ m := (NAT_1.th13 hi hm).mp hi_lt
          have hi_seg_m : i ∈ FINSEQ_1.Seg m := (FINSEQ_1.th1 hi).mpr ⟨h1i, hi_le_m⟩
          rw [th1 hi hm hc_tup hi_seg_m]
          by_cases him : i = m
          · subst him; exact th2 hm hc_tup
          · have hi_lt_m : i <ᵉ m := ⟨hi_le_m, him⟩
            have hi1_le_m : (i +ᶜ FUNCT_3.one) ≤ᵉ m := by
              -- i < m → i + 1 ≤ m
              exact Classical.byContradiction fun h => by
                have hm_lt_i1 : m <ᵉ (i +ᶜ FUNCT_3.one) :=
                  lt_of_not_le_nat hm (NAT_1.add_isNatural hi one_isNatural) h
                have hm_le_i : m ≤ᵉ i := (NAT_1.th13 hm hi).mp hm_lt_i1
                exact him (le_antisymm_nat hi hm hi_le_m hm_le_i)
            have h1_le_i1 : FUNCT_3.one ≤ᵉ (i +ᶜ FUNCT_3.one) :=
              XXREAL_0.th2 (XREAL_0.real_isExtReal (nat_isReal one_isNatural))
                (XREAL_0.real_isExtReal (nat_isReal hi))
                (XREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural hi one_isNatural)))
                h1i (lt_add_one hi).1
            have hi1_seg_m : (i +ᶜ FUNCT_3.one) ∈ FINSEQ_1.Seg m :=
              (FINSEQ_1.th1 (NAT_1.add_isNatural hi one_isNatural)).mpr ⟨h1_le_i1, hi1_le_m⟩
            rw [th1 (NAT_1.add_isNatural hi one_isNatural) hm hc_tup hi1_seg_m]
            exact hcrec i hi h1i hi_lt_m
  exact hmain n hn hn0 (le_refl_nat hn)

/-- `BINARITH:def 2`: `carry(x, y)` for non-empty `n`-bit Boolean tuples `x, y`. -/
noncomputable def carry (n x y : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ORDINAL1.isNatural n ∧ n ≠ ∅ ∧
      FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN x ∧ FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN y then
    Classical.choose (carry_exists h.1 h.2.1 h.2.2.1 h.2.2.2)
  else ∅

theorem def2 {n x y : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅)
    (hx : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN x) (hy : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN y) :
    FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN (carry n x y) ∧
    FUNCT_1.apply (carry n x y) FUNCT_3.one = XBOOLEAN.FALSE ∧
    ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i <ᵉ n →
      FUNCT_1.apply (carry n x y) (i +ᶜ FUNCT_3.one) =
        maj3 (FUNCT_1.apply x i) (FUNCT_1.apply y i) (FUNCT_1.apply (carry n x y) i) := by
  have h : ORDINAL1.isNatural n ∧ n ≠ ∅ ∧
      FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN x ∧ FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN y :=
    ⟨hn, hn0, hx, hy⟩
  simpa [carry, dite_eq_left h] using Classical.choose_spec (carry_exists h.1 h.2.1 h.2.2.1 h.2.2.2)

/-- Uniqueness of `carry(x, y)`. -/
theorem carry_unique {n x y c : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅)
    (hx : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN x) (hy : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN y)
    (hc : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN c)
    (hc1 : FUNCT_1.apply c FUNCT_3.one = XBOOLEAN.FALSE)
    (hcrec : ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i <ᵉ n →
      FUNCT_1.apply c (i +ᶜ FUNCT_3.one) =
        maj3 (FUNCT_1.apply x i) (FUNCT_1.apply y i) (FUNCT_1.apply c i)) :
    c = carry n x y := by
  obtain ⟨hct, hc1', hcrec'⟩ := def2 hn hn0 hx hy
  refine tuple_ext hc hct fun i hiSeg => ?_
  have hi := seg_isNatural hiSeg
  have ⟨h1i, hin⟩ := (FINSEQ_1.th1 hi).mp hiSeg
  revert h1i hin
  refine NAT_1.sch_Ind (P := fun k => FUNCT_3.one ≤ᵉ k → k ≤ᵉ n →
    FUNCT_1.apply c k = FUNCT_1.apply (carry n x y) k) ?_ ?_ i hi
  · intro h10; exact (zero_lt_one.2 (le_antisymm_nat ORDINAL1.empty_isNatural one_isNatural zero_lt_one.1 h10)).elim
  · intro k hk ih _ hk1_le
    by_cases hk0 : k = ∅
    · subst hk0
      rw [real_zero_add (nat_isReal one_isNatural), hc1, hc1']
    · have h1k : FUNCT_3.one ≤ᵉ k := one_le_of_ne_zero hk hk0
      have hk_lt_n : k <ᵉ n :=
        ⟨XXREAL_0.th2 (XREAL_0.real_isExtReal (nat_isReal hk))
          (XREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural hk one_isNatural)))
          (XREAL_0.real_isExtReal (nat_isReal hn)) (lt_add_one hk).1 hk1_le,
         fun heq => (lt_add_one hk).2 (le_antisymm_nat hk (NAT_1.add_isNatural hk one_isNatural) (lt_add_one hk).1 (heq ▸ hk1_le))⟩
      rw [hcrec k hk h1k hk_lt_n, hcrec' k hk h1k hk_lt_n, ih h1k hk_lt_n.1]

/-- `BINARITH:def 3`: `Binary(x)` — `n`-tuple of weighted bit values `IFEQ(x.i, FALSE, 0, 2^(i-'1))`. -/
noncomputable def Binary (n x : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ORDINAL1.isNatural n ∧ FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN x then
    Classical.choose (mk_tuple (D := NUMBERS.NAT) h.1
      (fun i => if FUNCT_1.apply x i = XBOOLEAN.FALSE then ∅
                else POWER.toPower two (XREAL_0.subPlus i FUNCT_3.one))
      (fun i hi => by
        by_cases h0 : FUNCT_1.apply x i = XBOOLEAN.FALSE
        · rw [ite_eq_left h0]; exact nat_mem_NAT ORDINAL1.empty_isNatural
        · rw [ite_eq_right h0]
          exact nat_mem_NAT (two_pow_isNatural (NAT_D.subPlus_isNatural (seg_isNatural hi) one_isNatural))))
  else ∅

theorem def3 {n x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN x) :
    FINSEQ_2.isTupleOf n NUMBERS.NAT (Binary n x) ∧
    ∀ i, i ∈ FINSEQ_1.Seg n →
      FUNCT_1.apply (Binary n x) i =
        if FUNCT_1.apply x i = XBOOLEAN.FALSE then ∅
        else POWER.toPower two (XREAL_0.subPlus i FUNCT_3.one) := by
  have h : ORDINAL1.isNatural n ∧ FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN x := ⟨hn, hx⟩
  simpa [Binary, dite_eq_left h] using
    Classical.choose_spec (mk_tuple h.1
      (fun i => if FUNCT_1.apply x i = XBOOLEAN.FALSE then ∅
                else POWER.toPower two (XREAL_0.subPlus i FUNCT_3.one))
      (fun i hi => by
        by_cases h0 : FUNCT_1.apply x i = XBOOLEAN.FALSE
        · rw [ite_eq_left h0]; exact nat_mem_NAT ORDINAL1.empty_isNatural
        · rw [ite_eq_right h0]
          exact nat_mem_NAT (two_pow_isNatural (NAT_D.subPlus_isNatural (seg_isNatural hi) one_isNatural))))

/-- `BINARITH:def 4`: `Absval(x) = addnat $$ Binary(x)`. -/
noncomputable def Absval (n x : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSOP_1.foldOp NUMBERS.NAT BINOP_2.addnat (Binary n x)

theorem Absval_isNatural {n x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN x) :
    ORDINAL1.isNatural (Absval n x) :=
  mem_NAT_isNatural (FINSOP_1.foldOp_mem NAT_ne_empty BINOP_2.addnat_isBinOp
    (def3 hn hx).1.1 (Or.inl BINOP_2.addnat_having_a_unity))

/-- `BINARITH:def 5`: binary addition `x + y` of `n`-bit Boolean tuples. -/
noncomputable def addTuple (n x y : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ORDINAL1.isNatural n ∧ n ≠ ∅ ∧
      FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN x ∧ FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN y then
    Classical.choose (mk_tuple h.1
      (fun i => XBOOLEAN.bxor (XBOOLEAN.bxor (FUNCT_1.apply x i) (FUNCT_1.apply y i))
        (FUNCT_1.apply (carry n x y) i))
      (fun _i hi => bxor_mem_BOOLEAN
        (bxor_mem_BOOLEAN (tuple_apply_mem h.2.2.1 hi) (tuple_apply_mem h.2.2.2 hi))
        (tuple_apply_mem (def2 h.1 h.2.1 h.2.2.1 h.2.2.2).1 hi)))
  else ∅

theorem def5 {n x y : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅)
    (hx : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN x) (hy : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN y) :
    FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN (addTuple n x y) ∧
    ∀ i, i ∈ FINSEQ_1.Seg n →
      FUNCT_1.apply (addTuple n x y) i =
        XBOOLEAN.bxor (XBOOLEAN.bxor (FUNCT_1.apply x i) (FUNCT_1.apply y i))
          (FUNCT_1.apply (carry n x y) i) := by
  have h : ORDINAL1.isNatural n ∧ n ≠ ∅ ∧
      FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN x ∧ FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN y :=
    ⟨hn, hn0, hx, hy⟩
  simpa [addTuple, dite_eq_left h] using
    Classical.choose_spec (mk_tuple h.1
      (fun i => XBOOLEAN.bxor (XBOOLEAN.bxor (FUNCT_1.apply x i) (FUNCT_1.apply y i))
        (FUNCT_1.apply (carry n x y) i))
      (fun i hi => bxor_mem_BOOLEAN
        (bxor_mem_BOOLEAN (tuple_apply_mem h.2.2.1 hi) (tuple_apply_mem h.2.2.2 hi))
        (tuple_apply_mem (def2 h.1 h.2.1 h.2.2.1 h.2.2.2).1 hi)))

/-- `BINARITH:def 6`: `add_ovfl(z1, z2)` — overflow bit of `z1 + z2`. -/
noncomputable def addOvfl (n z1 z2 : TarskiSet.{u}) : TarskiSet.{u} :=
  maj3 (FUNCT_1.apply z1 n) (FUNCT_1.apply z2 n) (FUNCT_1.apply (carry n z1 z2) n)

theorem addOvfl_mem_BOOLEAN {n z1 z2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅)
    (hz1 : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN z1) (hz2 : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN z2) :
    addOvfl n z1 z2 ∈ MARGREL1.BOOLEAN := by
  have hn_seg : n ∈ FINSEQ_1.Seg n := (FINSEQ_1.th1 hn).mpr ⟨one_le_of_ne_zero hn hn0, le_refl_nat hn⟩
  exact maj3_mem_BOOLEAN (tuple_apply_mem hz1 hn_seg) (tuple_apply_mem hz2 hn_seg)
    (tuple_apply_mem (def2 hn hn0 hz1 hz2).1 hn_seg)

/-- `BINARITH:def 7`: `z1, z2 are_summable` iff `add_ovfl(z1, z2) = FALSE`. -/
def areSummable (n z1 z2 : TarskiSet.{u}) : Prop :=
  addOvfl n z1 z2 = XBOOLEAN.FALSE

-- ============================================================================
-- Section 3: 1-bit tuples, concat redefinitions, and inductive theorems (th14–th22)
-- ============================================================================

/-- Redefinition: `z1 ^ z2` is a `Tuple of n1 + n2, D`. -/
theorem concat_isTupleOf {n1 n2 D z1 z2 : TarskiSet.{u}}
    (hz1 : FINSEQ_2.isTupleOf n1 D z1) (hz2 : FINSEQ_2.isTupleOf n2 D z2) :
    FINSEQ_2.isTupleOf (n1 +ᶜ n2) D (FINSEQ_1.concat z1 z2) :=
  FINSEQ_2.th107 hz1 hz2

/-- Redefinition: `<*d*>` is a `Tuple of 1, D`. -/
theorem singletonSeq_isTupleOf {D d : TarskiSet.{u}} (hd : d ∈ D) :
    FINSEQ_2.isTupleOf FUNCT_3.one D (FINSEQ_1.singletonSeq d) :=
  singletonSeq_isTupleOf_aux hd

/-- `BINARITH:14`: every 1-bit Boolean tuple is `<*FALSE*>` or `<*TRUE*>`. -/
theorem th14 {z1 : TarskiSet.{u}} (hz1 : FINSEQ_2.isTupleOf FUNCT_3.one MARGREL1.BOOLEAN z1) :
    z1 = FINSEQ_1.singletonSeq XBOOLEAN.FALSE ∨ z1 = FINSEQ_1.singletonSeq XBOOLEAN.TRUE := by
  have h1seg : FUNCT_3.one ∈ FINSEQ_1.Seg FUNCT_3.one :=
    (FINSEQ_1.th1 one_isNatural).mpr ⟨le_refl_nat one_isNatural, le_refl_nat one_isNatural⟩
  have hmem := tuple_apply_mem hz1 h1seg
  have hseg_eq : ∀ i, i ∈ FINSEQ_1.Seg FUNCT_3.one → i = FUNCT_3.one := fun i hi => by
    have ⟨h1, h2⟩ := (FINSEQ_1.th1 (seg_isNatural hi)).mp hi
    exact le_antisymm_nat (seg_isNatural hi) one_isNatural h2 h1
  rcases mem_BOOLEAN_iff.mp hmem with hF | hT
  · left
    refine tuple_ext hz1 (singletonSeq_isTupleOf FALSE_mem_BOOLEAN) fun i hi => ?_
    rw [hseg_eq i hi, hF, singletonSeq_apply XBOOLEAN.FALSE]
  · right
    refine tuple_ext hz1 (singletonSeq_isTupleOf TRUE_mem_BOOLEAN) fun i hi => ?_
    rw [hseg_eq i hi, hT, singletonSeq_apply XBOOLEAN.TRUE]

/-- `BINARITH:15`: `Absval(<*FALSE*>) = 0`. -/
theorem th15 {z1 : TarskiSet.{u}} (hz1 : FINSEQ_2.isTupleOf FUNCT_3.one MARGREL1.BOOLEAN z1)
    (heq : z1 = FINSEQ_1.singletonSeq XBOOLEAN.FALSE) : Absval FUNCT_3.one z1 = ∅ := by
  have hbin : Binary FUNCT_3.one z1 = FINSEQ_1.singletonSeq ∅ := by
    refine tuple_ext (def3 one_isNatural hz1).1
      (singletonSeq_isTupleOf (nat_mem_NAT ORDINAL1.empty_isNatural)) fun i hi => ?_
    have hi1 : i = FUNCT_3.one := by
      have ⟨h1, h2⟩ := (FINSEQ_1.th1 (seg_isNatural hi)).mp hi
      exact le_antisymm_nat (seg_isNatural hi) one_isNatural h2 h1
    rw [hi1, (def3 one_isNatural hz1).2 FUNCT_3.one (hi1 ▸ hi), heq, singletonSeq_apply XBOOLEAN.FALSE,
        ite_eq_left rfl, singletonSeq_apply ∅]
  rw [Absval, hbin]
  exact FINSOP_1.th11 NAT_ne_empty BINOP_2.addnat_isBinOp (nat_mem_NAT ORDINAL1.empty_isNatural)

/-- `BINARITH:16`: `Absval(<*TRUE*>) = 1`. -/
theorem th16 {z1 : TarskiSet.{u}} (hz1 : FINSEQ_2.isTupleOf FUNCT_3.one MARGREL1.BOOLEAN z1)
    (heq : z1 = FINSEQ_1.singletonSeq XBOOLEAN.TRUE) : Absval FUNCT_3.one z1 = FUNCT_3.one := by
  have hbin : Binary FUNCT_3.one z1 = FINSEQ_1.singletonSeq FUNCT_3.one := by
    refine tuple_ext (def3 one_isNatural hz1).1
      (singletonSeq_isTupleOf (nat_mem_NAT one_isNatural)) fun i hi => ?_
    have hi1 : i = FUNCT_3.one := by
      have ⟨h1, h2⟩ := (FINSEQ_1.th1 (seg_isNatural hi)).mp hi
      exact le_antisymm_nat (seg_isNatural hi) one_isNatural h2 h1
    rw [hi1, (def3 one_isNatural hz1).2 FUNCT_3.one (hi1 ▸ hi), heq, singletonSeq_apply XBOOLEAN.TRUE,
        ite_eq_right XBOOLEAN.TRUE_ne_FALSE]
    have hsub0 : XREAL_0.subPlus FUNCT_3.one FUNCT_3.one = ∅ := by
      have h := NAT_D.th34 ORDINAL1.empty_isNatural one_isNatural
      rwa [real_zero_add (nat_isReal one_isNatural)] at h
    rw [hsub0, POWER.th24 two_isReal, singletonSeq_apply FUNCT_3.one]
  rw [Absval, hbin]
  exact FINSOP_1.th11 NAT_ne_empty BINOP_2.addnat_isBinOp (nat_mem_NAT one_isNatural)

/-- `BINARITH:17`: `carry(z1 ^ <*d1*>, z2 ^ <*d2*>).i = carry(z1, z2).i` for `i ∈ Seg n`. -/
theorem th17 {n z1 z2 d1 d2 i : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅)
    (hz1 : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN z1) (hz2 : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN z2)
    (hd1 : d1 ∈ MARGREL1.BOOLEAN) (hd2 : d2 ∈ MARGREL1.BOOLEAN)
    (hi : ORDINAL1.isNatural i) (hiSeg : i ∈ FINSEQ_1.Seg n) :
    FUNCT_1.apply (carry (n +ᶜ FUNCT_3.one) (FINSEQ_1.concat z1 (FINSEQ_1.singletonSeq d1))
      (FINSEQ_1.concat z2 (FINSEQ_1.singletonSeq d2))) i =
    FUNCT_1.apply (carry n z1 z2) i := by
  have hn1 : ORDINAL1.isNatural (n +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hn one_isNatural
  have hn1_0 : (n +ᶜ FUNCT_3.one) ≠ ∅ := add_one_ne_zero hn
  have hzd1 := concat_isTupleOf hz1 (singletonSeq_isTupleOf hd1)
  have hzd2 := concat_isTupleOf hz2 (singletonSeq_isTupleOf hd2)
  obtain ⟨_, hc1, hcrec⟩ := def2 hn hn0 hz1 hz2
  obtain ⟨_, hc1', hcrec'⟩ := def2 hn1 hn1_0 hzd1 hzd2
  have ⟨h1i, hin⟩ := (FINSEQ_1.th1 hi).mp hiSeg
  revert h1i hin
  refine NAT_1.sch_Ind (P := fun k => FUNCT_3.one ≤ᵉ k → k ≤ᵉ n →
    FUNCT_1.apply (carry (n +ᶜ FUNCT_3.one) (FINSEQ_1.concat z1 (FINSEQ_1.singletonSeq d1))
      (FINSEQ_1.concat z2 (FINSEQ_1.singletonSeq d2))) k = FUNCT_1.apply (carry n z1 z2) k) ?_ ?_ i hi
  · intro h10; exact (zero_lt_one.2 (le_antisymm_nat ORDINAL1.empty_isNatural one_isNatural zero_lt_one.1 h10)).elim
  · intro k hk ih _ hk1_le
    by_cases hk0 : k = ∅
    · subst hk0
      rw [real_zero_add (nat_isReal one_isNatural), hc1, hc1']
    · have h1k : FUNCT_3.one ≤ᵉ k := one_le_of_ne_zero hk hk0
      have hk_lt_n : k <ᵉ n :=
        ⟨XXREAL_0.th2 (XREAL_0.real_isExtReal (nat_isReal hk))
          (XREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural hk one_isNatural)))
          (XREAL_0.real_isExtReal (nat_isReal hn)) (lt_add_one hk).1 hk1_le,
         fun heq => (lt_add_one hk).2 (le_antisymm_nat hk (NAT_1.add_isNatural hk one_isNatural) (lt_add_one hk).1 (heq ▸ hk1_le))⟩
      have hk_lt_n1 : k <ᵉ (n +ᶜ FUNCT_3.one) :=
        ⟨XXREAL_0.th2 (XREAL_0.real_isExtReal (nat_isReal hk))
          (XREAL_0.real_isExtReal (nat_isReal hn))
          (XREAL_0.real_isExtReal (nat_isReal hn1)) hk_lt_n.1 (lt_add_one hn).1,
         fun heq => (lt_add_one hn).2 (le_antisymm_nat hn hn1 (lt_add_one hn).1 (heq ▸ hk_lt_n.1))⟩
      have hk_seg : k ∈ FINSEQ_1.Seg n := (FINSEQ_1.th1 hk).mpr ⟨h1k, hk_lt_n.1⟩
      rw [hcrec' k hk h1k hk_lt_n1, hcrec k hk h1k hk_lt_n,
          th1 hk hn hz1 hk_seg, th1 hk hn hz2 hk_seg, ih h1k hk_lt_n.1]

/-- `BINARITH:18`: `add_ovfl(z1, z2) = carry(z1 ^ <*d1*>, z2 ^ <*d2*>).(n + 1)`. -/
theorem th18 {n z1 z2 d1 d2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅)
    (hz1 : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN z1) (hz2 : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN z2)
    (hd1 : d1 ∈ MARGREL1.BOOLEAN) (hd2 : d2 ∈ MARGREL1.BOOLEAN) :
    addOvfl n z1 z2 =
      FUNCT_1.apply (carry (n +ᶜ FUNCT_3.one) (FINSEQ_1.concat z1 (FINSEQ_1.singletonSeq d1))
        (FINSEQ_1.concat z2 (FINSEQ_1.singletonSeq d2))) (n +ᶜ FUNCT_3.one) := by
  have hn1 : ORDINAL1.isNatural (n +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hn one_isNatural
  have hn1_0 : (n +ᶜ FUNCT_3.one) ≠ ∅ := add_one_ne_zero hn
  have hzd1 := concat_isTupleOf hz1 (singletonSeq_isTupleOf hd1)
  have hzd2 := concat_isTupleOf hz2 (singletonSeq_isTupleOf hd2)
  have h1n : FUNCT_3.one ≤ᵉ n := one_le_of_ne_zero hn hn0
  have hn_seg : n ∈ FINSEQ_1.Seg n := (FINSEQ_1.th1 hn).mpr ⟨h1n, le_refl_nat hn⟩
  rw [(def2 hn1 hn1_0 hzd1 hzd2).2.2 n hn h1n (lt_add_one hn),
      th1 hn hn hz1 hn_seg, th1 hn hn hz2 hn_seg,
      th17 hn hn0 hz1 hz2 hd1 hd2 hn hn_seg]
  rfl

/-- `BINARITH:19`: `(z1 ^ <*d1*>) + (z2 ^ <*d2*>) = (z1 + z2) ^ <*d1 'xor' d2 'xor' add_ovfl(z1, z2)*>`. -/
theorem th19 {n z1 z2 d1 d2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅)
    (hz1 : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN z1) (hz2 : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN z2)
    (hd1 : d1 ∈ MARGREL1.BOOLEAN) (hd2 : d2 ∈ MARGREL1.BOOLEAN) :
    addTuple (n +ᶜ FUNCT_3.one) (FINSEQ_1.concat z1 (FINSEQ_1.singletonSeq d1))
      (FINSEQ_1.concat z2 (FINSEQ_1.singletonSeq d2)) =
    FINSEQ_1.concat (addTuple n z1 z2)
      (FINSEQ_1.singletonSeq (XBOOLEAN.bxor (XBOOLEAN.bxor d1 d2) (addOvfl n z1 z2))) := by
  have hn1 : ORDINAL1.isNatural (n +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hn one_isNatural
  have hn1_0 : (n +ᶜ FUNCT_3.one) ≠ ∅ := add_one_ne_zero hn
  have hzd1 := concat_isTupleOf hz1 (singletonSeq_isTupleOf hd1)
  have hzd2 := concat_isTupleOf hz2 (singletonSeq_isTupleOf hd2)
  have hbit_mem : XBOOLEAN.bxor (XBOOLEAN.bxor d1 d2) (addOvfl n z1 z2) ∈ MARGREL1.BOOLEAN :=
    bxor_mem_BOOLEAN (bxor_mem_BOOLEAN hd1 hd2) (addOvfl_mem_BOOLEAN hn hn0 hz1 hz2)
  have hrhs := concat_isTupleOf (def5 hn hn0 hz1 hz2).1 (singletonSeq_isTupleOf hbit_mem)
  refine tuple_ext (def5 hn1 hn1_0 hzd1 hzd2).1 hrhs fun i hiSeg => ?_
  have hi := seg_isNatural hiSeg
  have ⟨h1i, hi_le⟩ := (FINSEQ_1.th1 hi).mp hiSeg
  rw [(def5 hn1 hn1_0 hzd1 hzd2).2 i hiSeg]
  by_cases hieq : i = (n +ᶜ FUNCT_3.one)
  · rw [hieq, th2 hn hz1, th2 hn hz2, ← th18 hn hn0 hz1 hz2 hd1 hd2,
        th2 hn (def5 hn hn0 hz1 hz2).1]
  · have hi_le_n : i ≤ᵉ n := (NAT_1.th13 hi hn).mp ⟨hi_le, hieq⟩
    have hi_seg_n : i ∈ FINSEQ_1.Seg n := (FINSEQ_1.th1 hi).mpr ⟨h1i, hi_le_n⟩
    rw [th1 hi hn hz1 hi_seg_n, th1 hi hn hz2 hi_seg_n,
        th17 hn hn0 hz1 hz2 hd1 hd2 hi hi_seg_n,
        th1 hi hn (def5 hn hn0 hz1 hz2).1 hi_seg_n,
        (def5 hn hn0 hz1 hz2).2 i hi_seg_n]

/-- `BINARITH:20`: `Absval(z ^ <*d*>) = Absval(z) + IFEQ(d, FALSE, 0, 2^n)`. -/
theorem th20 {n z d : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hz : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN z) (hd : d ∈ MARGREL1.BOOLEAN) :
    Absval (n +ᶜ FUNCT_3.one) (FINSEQ_1.concat z (FINSEQ_1.singletonSeq d)) =
      Absval n z +ᶜ (if d = XBOOLEAN.FALSE then ∅ else POWER.toPower two n) := by
  have hn1 : ORDINAL1.isNatural (n +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hn one_isNatural
  have hzd := concat_isTupleOf hz (singletonSeq_isTupleOf hd)
  let tail := if d = XBOOLEAN.FALSE then ∅ else POWER.toPower two n
  have htail_nat : ORDINAL1.isNatural tail := by
    by_cases h0 : d = XBOOLEAN.FALSE
    · simp only [tail, ite_eq_left h0]; exact ORDINAL1.empty_isNatural
    · simp only [tail, ite_eq_right h0]; exact two_pow_isNatural hn
  have hbin_eq : Binary (n +ᶜ FUNCT_3.one) (FINSEQ_1.concat z (FINSEQ_1.singletonSeq d)) =
      FINSEQ_1.concat (Binary n z) (FINSEQ_1.singletonSeq tail) := by
    refine tuple_ext (def3 hn1 hzd).1
      (concat_isTupleOf (def3 hn hz).1 (singletonSeq_isTupleOf (nat_mem_NAT htail_nat))) fun i hiSeg => ?_
    have hi := seg_isNatural hiSeg
    have ⟨h1i, hi_le⟩ := (FINSEQ_1.th1 hi).mp hiSeg
    rw [(def3 hn1 hzd).2 i hiSeg]
    by_cases hieq : i = (n +ᶜ FUNCT_3.one)
    · rw [hieq, th2 hn hz, th2 hn (def3 hn hz).1, NAT_D.th34 hn one_isNatural]
    · have hi_le_n : i ≤ᵉ n := (NAT_1.th13 hi hn).mp ⟨hi_le, hieq⟩
      have hi_seg_n : i ∈ FINSEQ_1.Seg n := (FINSEQ_1.th1 hi).mpr ⟨h1i, hi_le_n⟩
      rw [th1 hi hn hz hi_seg_n, th1 hi hn (def3 hn hz).1 hi_seg_n, (def3 hn hz).2 i hi_seg_n]
  rw [Absval, hbin_eq,
      FINSOP_1.th4 NAT_ne_empty BINOP_2.addnat_isBinOp (def3 hn hz).1.1
        (nat_mem_NAT htail_nat) (Or.inl BINOP_2.addnat_having_a_unity)]
  exact BINOP_2.def23 (Absval_isNatural hn hz) htail_nat

/-- `BINARITH:21`: `Absval(z1 + z2) + IFEQ(add_ovfl(z1, z2), FALSE, 0, 2^n) = Absval(z1) + Absval(z2)`. -/
theorem th21 {n z1 z2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅)
    (hz1 : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN z1) (hz2 : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN z2) :
    Absval n (addTuple n z1 z2) +ᶜ
      (if addOvfl n z1 z2 = XBOOLEAN.FALSE then ∅ else POWER.toPower two n) =
    Absval n z1 +ᶜ Absval n z2 := by
  suffices h : n ≠ ∅ →
    ∀ z1 z2, FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN z1 → FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN z2 →
      Absval n (addTuple n z1 z2) +ᶜ
        (if addOvfl n z1 z2 = XBOOLEAN.FALSE then ∅ else POWER.toPower two n) =
      Absval n z1 +ᶜ Absval n z2 from h hn0 z1 z2 hz1 hz2
  refine NAT_1.sch_Ind (P := fun k => k ≠ ∅ →
    ∀ z1 z2, FINSEQ_2.isTupleOf k MARGREL1.BOOLEAN z1 → FINSEQ_2.isTupleOf k MARGREL1.BOOLEAN z2 →
      Absval k (addTuple k z1 z2) +ᶜ
        (if addOvfl k z1 z2 = XBOOLEAN.FALSE then ∅ else POWER.toPower two k) =
      Absval k z1 +ᶜ Absval k z2) ?_ ?_ n hn
  · intro h0; exact (h0 rfl).elim
  · intro m hm ih _ z1 z2 hz1 hz2
    by_cases hm0 : m = ∅
    · subst hm0
      have h01 : (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one = FUNCT_3.one :=
        real_zero_add (nat_isReal one_isNatural)
      rw [h01] at hz1 hz2 ⊢
      have h1_0 : (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := XBOOLEAN.TRUE_ne_FALSE
      have hc1 := (def2 one_isNatural h1_0 hz1 hz2).2.1
      have h1seg : FUNCT_3.one ∈ FINSEQ_1.Seg FUNCT_3.one :=
        (FINSEQ_1.th1 one_isNatural).mpr ⟨le_refl_nat one_isNatural, le_refl_nat one_isNatural⟩
      have hsum_eq : ∀ b1 b2, b1 ∈ MARGREL1.BOOLEAN → b2 ∈ MARGREL1.BOOLEAN →
          z1 = FINSEQ_1.singletonSeq b1 → z2 = FINSEQ_1.singletonSeq b2 →
          addTuple FUNCT_3.one z1 z2 = FINSEQ_1.singletonSeq (XBOOLEAN.bxor (XBOOLEAN.bxor b1 b2) XBOOLEAN.FALSE) := by
        intro b1 b2 hb1 hb2 e1 e2
        refine tuple_ext (def5 one_isNatural h1_0 hz1 hz2).1
          (singletonSeq_isTupleOf (bxor_mem_BOOLEAN (bxor_mem_BOOLEAN hb1 hb2) FALSE_mem_BOOLEAN)) fun i hi => ?_
        have hi1 : i = FUNCT_3.one := by
          have ⟨h1, h2⟩ := (FINSEQ_1.th1 (seg_isNatural hi)).mp hi
          exact le_antisymm_nat (seg_isNatural hi) one_isNatural h2 h1
        rw [hi1, (def5 one_isNatural h1_0 hz1 hz2).2 FUNCT_3.one h1seg, hc1, e1, e2,
            singletonSeq_apply b1, singletonSeq_apply b2, singletonSeq_apply]
      have h1r := nat_isReal one_isNatural
      rcases th14 hz1 with e1 | e1 <;> rcases th14 hz2 with e2 | e2
      · have hs := hsum_eq _ _ FALSE_mem_BOOLEAN FALSE_mem_BOOLEAN e1 e2
        rw [XBOOLEAN.bxor_FALSE_FALSE, XBOOLEAN.bxor_FALSE_FALSE] at hs
        have ho : addOvfl FUNCT_3.one z1 z2 = XBOOLEAN.FALSE := by
          rw [addOvfl, hc1, e1, e2, singletonSeq_apply, maj3, XBOOLEAN.band_FALSE_FALSE, XBOOLEAN.bor_FALSE_FALSE, XBOOLEAN.bor_FALSE_FALSE]
        rw [ho, ite_eq_left rfl, th15 (def5 one_isNatural h1_0 hz1 hz2).1 hs, th15 hz1 e1, th15 hz2 e2]
      · have hs := hsum_eq _ _ FALSE_mem_BOOLEAN TRUE_mem_BOOLEAN e1 e2
        rw [XBOOLEAN.bxor_FALSE_TRUE, XBOOLEAN.bxor_TRUE_FALSE] at hs
        have ho : addOvfl FUNCT_3.one z1 z2 = XBOOLEAN.FALSE := by
          rw [addOvfl, hc1, e1, e2, singletonSeq_apply, singletonSeq_apply, maj3,
              XBOOLEAN.band_FALSE_TRUE, XBOOLEAN.band_FALSE_FALSE, XBOOLEAN.band_TRUE_FALSE,
              XBOOLEAN.bor_FALSE_FALSE, XBOOLEAN.bor_FALSE_FALSE]
        rw [ho, ite_eq_left rfl, th16 (def5 one_isNatural h1_0 hz1 hz2).1 hs, th15 hz1 e1, th16 hz2 e2,
            real_add_zero h1r, real_zero_add h1r]
      · have hs := hsum_eq _ _ TRUE_mem_BOOLEAN FALSE_mem_BOOLEAN e1 e2
        rw [XBOOLEAN.bxor_TRUE_FALSE, XBOOLEAN.bxor_TRUE_FALSE] at hs
        have ho : addOvfl FUNCT_3.one z1 z2 = XBOOLEAN.FALSE := by
          rw [addOvfl, hc1, e1, e2, singletonSeq_apply, singletonSeq_apply, maj3,
              XBOOLEAN.band_TRUE_FALSE, XBOOLEAN.band_FALSE_FALSE,
              XBOOLEAN.bor_FALSE_FALSE, XBOOLEAN.bor_FALSE_FALSE]
        rw [ho, ite_eq_left rfl, th16 (def5 one_isNatural h1_0 hz1 hz2).1 hs, th16 hz1 e1, th15 hz2 e2]
      · have hs := hsum_eq _ _ TRUE_mem_BOOLEAN TRUE_mem_BOOLEAN e1 e2
        rw [XBOOLEAN.bxor_TRUE_TRUE, XBOOLEAN.bxor_FALSE_FALSE] at hs
        have ho : addOvfl FUNCT_3.one z1 z2 = XBOOLEAN.TRUE := by
          rw [addOvfl, hc1, e1, e2, singletonSeq_apply, maj3,
              XBOOLEAN.band_TRUE_TRUE, XBOOLEAN.band_TRUE_FALSE,
              XBOOLEAN.bor_TRUE_FALSE, XBOOLEAN.bor_TRUE_FALSE]
        rw [ho, ite_eq_right XBOOLEAN.TRUE_ne_FALSE, th15 (def5 one_isNatural h1_0 hz1 hz2).1 hs,
            th16 hz1 e1, th16 hz2 e2, POWER.th25 two_isReal, real_zero_add two_isReal]; rfl
    · obtain ⟨u1, d1, hu1m, hd1, rfl⟩ := FINSEQ_2.th117 hm hz1
      obtain ⟨u2, d2, hu2m, hd2, rfl⟩ := FINSEQ_2.th117 hm hz2
      have hu1 := (FINSEQ_2.mem_tuplesOn_iff m MARGREL1.BOOLEAN u1).mp hu1m
      have hu2 := (FINSEQ_2.mem_tuplesOn_iff m MARGREL1.BOOLEAN u2).mp hu2m
      have hih := ih hm0 u1 u2 hu1 hu2
      rw [th19 hm hm0 hu1 hu2 hd1 hd2,
          th20 hm (def5 hm hm0 hu1 hu2).1
            (bxor_mem_BOOLEAN (bxor_mem_BOOLEAN hd1 hd2) (addOvfl_mem_BOOLEAN hm hm0 hu1 hu2)),
          th20 hm hu1 hd1, th20 hm hu2 hd2]
      have hov_next : addOvfl (m +ᶜ FUNCT_3.one) (FINSEQ_1.concat u1 (FINSEQ_1.singletonSeq d1))
          (FINSEQ_1.concat u2 (FINSEQ_1.singletonSeq d2)) = maj3 d1 d2 (addOvfl m u1 u2) := by
        rw [addOvfl, th2 hm hu1, th2 hm hu2, ← th18 hm hm0 hu1 hu2 hd1 hd2]
      rw [hov_next, two_pow_succ hm]
      let c := addOvfl m u1 u2
      let A := Absval m (addTuple m u1 u2)
      let B1 := Absval m u1
      let B2 := Absval m u2
      let P := POWER.toPower two m
      have hAr : XREAL_0.isReal A := nat_isReal (Absval_isNatural hm (def5 hm hm0 hu1 hu2).1)
      have hB1r : XREAL_0.isReal B1 := nat_isReal (Absval_isNatural hm hu1)
      have hB2r : XREAL_0.isReal B2 := nat_isReal (Absval_isNatural hm hu2)
      have hPr : XREAL_0.isReal P := nat_isReal (two_pow_isNatural hm)
      have hA : XCMPLX_0.isComplex A := XREAL_0.real_isComplex hAr
      have hB1 : XCMPLX_0.isComplex B1 := XREAL_0.real_isComplex hB1r
      have hB2 : XCMPLX_0.isComplex B2 := XREAL_0.real_isComplex hB2r
      have hP : XCMPLX_0.isComplex P := XREAL_0.real_isComplex hPr
      have hAPr : XREAL_0.isReal (A +ᶜ P) := nat_isReal (NAT_1.add_isNatural (Absval_isNatural hm (def5 hm hm0 hu1 hu2).1) (two_pow_isNatural hm))
      have hc_mem : c ∈ MARGREL1.BOOLEAN := addOvfl_mem_BOOLEAN hm hm0 hu1 hu2
      change (A +ᶜ (if XBOOLEAN.bxor (XBOOLEAN.bxor d1 d2) c = XBOOLEAN.FALSE then ∅ else P)) +ᶜ
          (if maj3 d1 d2 c = XBOOLEAN.FALSE then ∅ else P +ᶜ P) =
        (B1 +ᶜ (if d1 = XBOOLEAN.FALSE then ∅ else P)) +ᶜ (B2 +ᶜ (if d2 = XBOOLEAN.FALSE then ∅ else P))
      change A +ᶜ (if c = XBOOLEAN.FALSE then ∅ else P) = B1 +ᶜ B2 at hih
      have hB1PB2 : (B1 +ᶜ P) +ᶜ B2 = (B1 +ᶜ B2) +ᶜ P := by
        rw [← XCMPLX_1.th1 hB1 hP hB2, XCMPLX_0.add_comm hP hB2, XCMPLX_1.th1 hB1 hB2 hP]
      have hB1PB2P : (B1 +ᶜ P) +ᶜ (B2 +ᶜ P) = (B1 +ᶜ B2) +ᶜ (P +ᶜ P) := by
        rw [← XCMPLX_1.th1 hB1 hP (XCMPLX_0.add_isComplex hB2 hP),
            XCMPLX_1.th1 hP hB2 hP, XCMPLX_0.add_comm hP hB2,
            ← XCMPLX_1.th1 hB2 hP hP, XCMPLX_1.th1 hB1 hB2 (XCMPLX_0.add_isComplex hP hP)]
      rcases mem_BOOLEAN_iff.mp hd1 with rfl | rfl <;>
      rcases mem_BOOLEAN_iff.mp hd2 with rfl | rfl <;>
      rcases mem_BOOLEAN_iff.mp hc_mem with hc | hc <;>
      simp only [hc, maj3, XBOOLEAN.bxor_FALSE_FALSE, XBOOLEAN.bxor_FALSE_TRUE, XBOOLEAN.bxor_TRUE_FALSE,
        XBOOLEAN.bxor_TRUE_TRUE, XBOOLEAN.band_FALSE_FALSE, XBOOLEAN.band_FALSE_TRUE,
        XBOOLEAN.band_TRUE_FALSE, XBOOLEAN.band_TRUE_TRUE, XBOOLEAN.bor_FALSE_FALSE,
        XBOOLEAN.bor_FALSE_TRUE, XBOOLEAN.bor_TRUE_FALSE, XBOOLEAN.bor_TRUE_TRUE,
        XBOOLEAN.TRUE_ne_FALSE, ite_true, ite_false] at hih ⊢
      · rw [real_add_zero hAr, real_add_zero hAr, real_add_zero hB1r, real_add_zero hB2r]
        rw [real_add_zero hAr] at hih; exact hih
      · rw [real_add_zero hAPr, real_add_zero hB1r, real_add_zero hB2r]; exact hih
      · rw [real_add_zero hAr] at hih
        rw [real_add_zero hAPr, real_add_zero hB1r, XCMPLX_1.th1 hB1 hB2 hP, hih]
      · rw [real_add_zero hAr, real_add_zero hB1r,
            XCMPLX_1.th1 hA hP hP, hih, XCMPLX_1.th1 hB1 hB2 hP]
      · rw [real_add_zero hAr] at hih
        rw [real_add_zero hAPr, real_add_zero hB2r, hB1PB2, hih]
      · rw [real_add_zero hAr, real_add_zero hB2r, XCMPLX_1.th1 hA hP hP, hih, hB1PB2]
      · rw [real_add_zero hAr] at hih
        rw [real_add_zero hAr, hih, hB1PB2P]
      · rw [hih, hB1PB2P]

/-- `BINARITH:22`: for summable `z1, z2`, `Absval(z1 + z2) = Absval(z1) + Absval(z2)`. -/
theorem th22 {n z1 z2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅)
    (hz1 : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN z1) (hz2 : FINSEQ_2.isTupleOf n MARGREL1.BOOLEAN z2)
    (hsumm : areSummable n z1 z2) :
    Absval n (addTuple n z1 z2) = Absval n z1 +ᶜ Absval n z2 := by
  have h := th21 hn hn0 hz1 hz2
  rw [hsumm, ite_eq_left rfl, real_add_zero
    (nat_isReal (Absval_isNatural hn (def5 hn hn0 hz1 hz2).1))] at h
  exact h

end BINARITH
