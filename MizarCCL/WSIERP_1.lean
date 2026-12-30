module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.RELAT_1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.XXREAL_0
public import MizarCCL.NAT_1
public import MizarCCL.NAT_D
public import MizarCCL.INT_1
public import MizarCCL.INT_2
public import MizarCCL.RAT_1
public import MizarCCL.COMPLEX1
public import MizarCCL.ABSVALUE
public import MizarCCL.FUNCT_3
public import MizarCCL.SQUARE_1
public import MizarCCL.PREPOWER
public import MizarCCL.NEWTON
public import MizarCCL.FUNCT_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3
public import MizarCCL.FINSEQ_4
public import MizarCCL.RVSUM_1

/-!
# WSIERP_1 — The Chinese Remainder Theorem

Lean 4 translation of Mizar MML article `WSIERP_1` (Andrzej Kondracki, 1997),
index 125 in the Compendium of Continuous Lattices translation order.

## Inventory
- **Cluster registrations**: `pow_isInteger`, `Product_int_isInteger`.
- **Redefinitions**: `concat_isFinSequenceOf`, `Sum_nat_isNatural`, `Product_nat_isNatural`,
  `def1` (`Del(fs, a)` characterization), `Del_isFinSequenceOf`, `Del_isFinSequenceOf_sub`.
- **Theorems**: `th1`–`th42` (42/42, 0 canceled), including Bézout's identity (`th27`–`th28`, `th31`),
  linear Diophantine equations (`th33`–`th34`), coprime power decomposition (`th32`, `th35`),
  the Chinese Remainder Theorem (`th37`), Thue's Theorem (`th38`), and integer division negation (`th41`–`th42`).
- **Schemes**: none.
-/

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace WSIERP_1

open TARSKI XBOOLE_0 XCMPLX_0 XXREAL_0

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ " => XCMPLX_0.neg
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

universe u

/-! ## Private arithmetic & sequence helpers -/

private theorem zero_nat : ORDINAL1.isNatural (∅ : TarskiSet.{u}) := ORDINAL1.empty_isNatural
private theorem one_nat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := ARYTM_3.lm2
private theorem two_nat : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural one_nat
private theorem three_nat : ORDINAL1.isNatural (XCMPLX_1.two +ᶜ FUNCT_3.one : TarskiSet.{u}) :=
  NAT_1.add_isNatural two_nat one_nat

private theorem nat_mem_NAT {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n ∈ NUMBERS.NAT := (ORDINAL1.def12 n).mp hn
private theorem mem_NAT_nat {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) :
    ORDINAL1.isNatural n := (ORDINAL1.def12 n).mpr hn
private theorem nat_isInt {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    INT_1.isInteger n := NUMBERS.th17 n (nat_mem_NAT hn)
private theorem int_isRat {k : TarskiSet.{u}} (hk : INT_1.isInteger k) :
    RAT_1.isRational k := NUMBERS.th14 k hk
private theorem rat_isReal {q : TarskiSet.{u}} (hq : RAT_1.isRational q) :
    XREAL_0.isReal q := (XREAL_0.def1 q).mpr (NUMBERS.th12 q hq)
private theorem int_isReal {k : TarskiSet.{u}} (hk : INT_1.isInteger k) :
    XREAL_0.isReal k := rat_isReal (int_isRat hk)
private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XREAL_0.isReal n := int_isReal (nat_isInt hn)
private theorem real_isComplex {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    XCMPLX_0.isComplex x := (XCMPLX_0.def2 x).mpr (NUMBERS.th11 x ((XREAL_0.def1 x).mp hx))
private theorem real_isExtReal {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    XXREAL_0.isExtReal x := NUMBERS.th31 x ((XREAL_0.def1 x).mp hx)
private theorem int_isComplex {k : TarskiSet.{u}} (hk : INT_1.isInteger k) :
    XCMPLX_0.isComplex k := real_isComplex (int_isReal hk)
private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XCMPLX_0.isComplex n := real_isComplex (nat_isReal hn)
private theorem int_isExtReal {k : TarskiSet.{u}} (hk : INT_1.isInteger k) :
    XXREAL_0.isExtReal k := real_isExtReal (int_isReal hk)
private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XXREAL_0.isExtReal n := real_isExtReal (nat_isReal hn)

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := nat_isReal zero_nat
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := nat_isReal one_nat
private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) := nat_isReal two_nat

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨NAT_1.th2 one_nat, fun h => by
    have h0 : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.singleton_iff ∅ ∅).mpr rfl
    rw [← h] at h0; exact (XBOOLE_0.empty_iff ∅).mp h0⟩

private theorem le_antisymm {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (real_isExtReal ha) (real_isExtReal hb) h1 h2

private theorem le_trans {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (real_isExtReal ha) (real_isExtReal hb) (real_isExtReal hc) h1 h2

private theorem lt_of_le_of_lt {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a ≤ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans ha hb hc h1 h2.1, fun heq => h2.2 (le_antisymm hb hc h2.1 (heq ▸ h1))⟩

private theorem add_zero_r {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) : z +ᶜ ∅ = z := by
  have h := XCMPLX_1.th27 hz hz
  rw [XCMPLX_1.th14 hz, XCMPLX_0.add_comm (nat_isComplex zero_nat) hz] at h
  exact h.symm

private theorem two_eq_num2 : (XCMPLX_1.two : TarskiSet.{u}) = CARD_1.num2 := by
  change ORDINAL1.succ FUNCT_3.one = ORDINAL1.succ (ORDINAL1.succ (∅ : TarskiSet.{u}))
  congr 1
  exact TARSKI.extensionality fun z => by
    change z ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ z ∈ (∅ : TarskiSet.{u}) ∪ TARSKI.singleton (∅ : TarskiSet.{u})
    rw [XBOOLE_0.def3, TARSKI.singleton_iff]
    exact ⟨fun hz => Or.inr hz, fun h => by rcases h with h | rfl; exact ((XBOOLE_0.empty_iff z).mp h).elim; rfl⟩

private theorem two_eq_add : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
  have hp := FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence (∅ : TarskiSet.{u})) (FINSEQ_1.singletonSeq_isFinSequence (∅ : TarskiSet.{u}))
  have h1 := ((FINSEQ_1.th44 hp).mp rfl).1
  have hlen : FINSEQ_1.len (FINSEQ_1.pairSeq (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})) = FUNCT_3.one +ᶜ FUNCT_3.one := by
    unfold FINSEQ_1.pairSeq
    rw [FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _),
        FINSEQ_1.len_singletonSeq]
  exact two_eq_num2.trans (h1.symm.trans hlen)

private theorem add_one_le_of_lt {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (h : a <ᵉ b) :
    a +ᶜ FUNCT_3.one ≤ᵉ b := by
  rcases NAT_1.th6 hb with rfl | ⟨k, hk, rfl⟩
  · exact (h.2 (le_antisymm (nat_isReal ha) zero_isReal h.1 (NAT_1.th2 ha))).elim
  · exact (XREAL_1.th6 (nat_isReal ha) (nat_isReal hk) one_isReal).mp ((NAT_1.th13 ha hk).mp h)

private theorem nat_ge_one_of_pos {a : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (h : (∅ : TarskiSet.{u}) <ᵉ a) : FUNCT_3.one ≤ᵉ a := by
  have h1 := add_one_le_of_lt zero_nat ha h
  rw [XCMPLX_0.add_comm (nat_isComplex zero_nat) (nat_isComplex one_nat), add_zero_r (nat_isComplex one_nat)] at h1
  exact h1

private theorem mul_one_r {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a *ᶜ FUNCT_3.one = a := by
  have h := NEWTON.th6 ha zero_nat
  rw [NEWTON.th4, XCMPLX_0.add_comm (nat_isComplex zero_nat) (nat_isComplex one_nat),
      add_zero_r (nat_isComplex one_nat), NEWTON.th5 ha, XCMPLX_0.mul_comm (nat_isComplex one_nat) ha] at h
  exact h.symm

private theorem mul_zero_r {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a *ᶜ ∅ = ∅ := by
  have h := XCMPLX_1.th40 ha ha ha
  rw [XCMPLX_1.th14 ha, XCMPLX_1.th14 (XCMPLX_0.mul_isComplex ha ha)] at h
  exact h

private theorem div_one_r {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a /ᶜ FUNCT_3.one = a := by
  have h := XCMPLX_1.th89 ha (nat_isComplex one_nat) zero_lt_one.2.symm
  rw [mul_one_r ha] at h
  exact h.symm

private theorem neg_neg {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : -ᶜ (-ᶜ a) = a := by
  have h := XCMPLX_1.th177 (nat_isComplex one_nat) ha
  rw [XCMPLX_0.mul_comm (nat_isComplex one_nat) (XCMPLX_0.neg_isComplex ha),
      mul_one_r (XCMPLX_0.neg_isComplex ha), XCMPLX_0.mul_comm (nat_isComplex one_nat) ha, mul_one_r ha] at h
  exact h

private theorem neg_zero_eq : -ᶜ (∅ : TarskiSet.{u}) = ∅ := by
  rw [← XCMPLX_1.th149 (nat_isComplex zero_nat), XCMPLX_1.th14 (nat_isComplex zero_nat)]

private theorem mul_cancel_l {c a b : TarskiSet.{u}}
    (hc : XCMPLX_0.isComplex c) (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc0 : c ≠ ∅) (h : c *ᶜ a = c *ᶜ b) : a = b := by
  rw [XCMPLX_0.mul_comm hc ha, XCMPLX_0.mul_comm hc hb] at h
  exact XCMPLX_1.th5 ha hb hc hc0 h


private theorem neg_isInt {k : TarskiSet.{u}} (hk : INT_1.isInteger k) :
    INT_1.isInteger (-ᶜ k) := INT_1.neg_isInteger hk
private theorem add_isInt {a b : TarskiSet.{u}} (ha : INT_1.isInteger a) (hb : INT_1.isInteger b) :
    INT_1.isInteger (a +ᶜ b) := INT_1.add_isInteger ha hb
private theorem sub_isInt {a b : TarskiSet.{u}} (ha : INT_1.isInteger a) (hb : INT_1.isInteger b) :
    INT_1.isInteger (a -ᶜ b) := INT_1.sub_isInteger ha hb
private theorem mul_isInt {a b : TarskiSet.{u}} (ha : INT_1.isInteger a) (hb : INT_1.isInteger b) :
    INT_1.isInteger (a *ᶜ b) := INT_1.mul_isInteger ha hb

private theorem nat_pow_isNatural {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    ORDINAL1.isNatural (NEWTON.pow a b) := by
  refine NAT_1.sch_Ind (fun n => ORDINAL1.isNatural (NEWTON.pow a n)) ?_ ?_ b (nat_mem_NAT hb)
  · rw [NEWTON.th4]; exact one_nat
  · intro k hk ih
    rw [NEWTON.th6 (nat_isComplex ha) hk]
    exact NAT_1.mul_isNatural ih ha

private theorem real_pow_isReal {x n : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hn : ORDINAL1.isNatural n) :
    XREAL_0.isReal (NEWTON.pow x n) := by
  refine NAT_1.sch_Ind (fun k => XREAL_0.isReal (NEWTON.pow x k)) ?_ ?_ n (nat_mem_NAT hn)
  · rw [NEWTON.th4]; exact one_isReal
  · intro k hk ih
    rw [NEWTON.th6 (real_isComplex hx) hk]
    exact XREAL_0.mul_isReal ih hx

private theorem pow_nonneg {x n : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) (hn : ORDINAL1.isNatural n) :
    (∅ : TarskiSet.{u}) ≤ᵉ NEWTON.pow x n := by
  refine NAT_1.sch_Ind (fun k => (∅ : TarskiSet.{u}) ≤ᵉ NEWTON.pow x k) ?_ ?_ n (nat_mem_NAT hn)
  · rw [NEWTON.th4]; exact zero_lt_one.1
  · intro k hk ih
    rw [NEWTON.th6 (real_isComplex hx) hk]
    exact XREAL_1.th127 (real_pow_isReal hx hk) hx ih hx0

private theorem pow_pos {x n : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hx0 : (∅ : TarskiSet.{u}) <ᵉ x) (hn : ORDINAL1.isNatural n) :
    (∅ : TarskiSet.{u}) <ᵉ NEWTON.pow x n := by
  refine NAT_1.sch_Ind (fun k => (∅ : TarskiSet.{u}) <ᵉ NEWTON.pow x k) ?_ ?_ n (nat_mem_NAT hn)
  · rw [NEWTON.th4]; exact zero_lt_one
  · intro k hk ih
    rw [NEWTON.th6 (real_isComplex hx) hk]
    exact XREAL_1.th129 (real_pow_isReal hx hk) hx ih hx0

private theorem pow_lt_pow {x y n : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) (hn : ORDINAL1.isNatural n)
    (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) (hxy : x <ᵉ y) (hn0 : (∅ : TarskiSet.{u}) <ᵉ n) :
    NEWTON.pow x n <ᵉ NEWTON.pow y n := by
  have hy0 : (∅ : TarskiSet.{u}) <ᵉ y := lt_of_le_of_lt zero_isReal hx hy hx0 hxy
  obtain ⟨k, hk, rfl⟩ : ∃ k, ORDINAL1.isNatural k ∧ n = k +ᶜ FUNCT_3.one :=
    (NAT_1.th6 hn).resolve_left (fun h0 => hn0.2 h0.symm)
  refine NAT_1.sch_Ind (fun m => NEWTON.pow x (m +ᶜ FUNCT_3.one) <ᵉ NEWTON.pow y (m +ᶜ FUNCT_3.one)) ?_ ?_ k (nat_mem_NAT hk)
  · rw [XCMPLX_0.add_comm (real_isComplex zero_isReal) (real_isComplex one_isReal),
        add_zero_r (real_isComplex one_isReal), NEWTON.th5 (real_isComplex hx), NEWTON.th5 (real_isComplex hy)]
    exact hxy
  · intro m hm ih
    have hm1 := NAT_1.add_isNatural hm one_nat
    rw [NEWTON.th6 (real_isComplex hx) hm1, NEWTON.th6 (real_isComplex hy) hm1]
    have hpx := real_pow_isReal hx hm1
    have hpy := real_pow_isReal hy hm1
    have hpy_pos := pow_pos hy hy0 hm1
    have h1 : NEWTON.pow x (m +ᶜ FUNCT_3.one) *ᶜ x ≤ᵉ NEWTON.pow y (m +ᶜ FUNCT_3.one) *ᶜ x :=
      XREAL_1.th64 hpx hpy hx ih.1 hx0
    have h2 : NEWTON.pow y (m +ᶜ FUNCT_3.one) *ᶜ x <ᵉ NEWTON.pow y (m +ᶜ FUNCT_3.one) *ᶜ y :=
      by rw [XCMPLX_0.mul_comm (real_isComplex hpy) (real_isComplex hx), XCMPLX_0.mul_comm (real_isComplex hpy) (real_isComplex hy)]; exact XREAL_1.th68 hx hy hpy hpy_pos hxy
    exact lt_of_le_of_lt (XREAL_0.mul_isReal hpx hx) (XREAL_0.mul_isReal hpy hx) (XREAL_0.mul_isReal hpy hy) h1 h2

/-! ## Section 1: Powers, Divisibility, and GCD (`Th1`–`Th18`) -/

/-- `WSIERP_1:1` (`Th1`): `x|^2 = x * x ∧ (-x)|^2 = x|^2`. -/
theorem th1 {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    NEWTON.pow x XCMPLX_1.two = x *ᶜ x ∧
      NEWTON.pow (-ᶜ x) XCMPLX_1.two = NEWTON.pow x XCMPLX_1.two := by
  have hxC := real_isComplex hx
  have hnxC := XCMPLX_0.neg_isComplex hxC
  have h1 : NEWTON.pow x XCMPLX_1.two = x *ᶜ x := by
    rw [two_eq_add, NEWTON.th6 hxC one_nat, NEWTON.th5 hxC]
  have h2 : NEWTON.pow (-ᶜ x) XCMPLX_1.two = x *ᶜ x := by
    rw [two_eq_add, NEWTON.th6 hnxC one_nat, NEWTON.th5 hnxC, XCMPLX_1.th176 hxC hxC]
  exact ⟨h1, h2.trans h1.symm⟩

/-- `WSIERP_1:2` (`Th2`): `(-x)|^(2*a) = x|^(2*a) ∧ (-x)|^(2*a+1) = -(x|^(2*a+1))`. -/
theorem th2 {x a : TarskiSet.{u}} (hx : XREAL_0.isReal x) (ha : ORDINAL1.isNatural a) :
    NEWTON.pow (-ᶜ x) (XCMPLX_1.two *ᶜ a) = NEWTON.pow x (XCMPLX_1.two *ᶜ a) ∧
      NEWTON.pow (-ᶜ x) (XCMPLX_1.two *ᶜ a +ᶜ FUNCT_3.one) =
        -ᶜ (NEWTON.pow x (XCMPLX_1.two *ᶜ a +ᶜ FUNCT_3.one)) := by
  have hxC := real_isComplex hx
  have hnxC := XCMPLX_0.neg_isComplex hxC
  have h2a := NAT_1.mul_isNatural two_nat ha
  have h1 : NEWTON.pow (-ᶜ x) (XCMPLX_1.two *ᶜ a) = NEWTON.pow x (XCMPLX_1.two *ᶜ a) := by
    rw [← NEWTON.th9 hnxC two_nat ha, (th1 hx).2, NEWTON.th9 hxC two_nat ha]
  refine ⟨h1, ?_⟩
  rw [NEWTON.th6 hnxC h2a, NEWTON.th6 hxC h2a, h1,
      XCMPLX_0.mul_comm (real_isComplex (real_pow_isReal hx h2a)) hnxC,
      XCMPLX_1.th174 hxC (real_isComplex (real_pow_isReal hx h2a)),
      XCMPLX_0.mul_comm hxC (real_isComplex (real_pow_isReal hx h2a))]

/-- `WSIERP_1:3` (`Th3`): `x ≥ 0 ∧ y ≥ 0 ∧ d > 0 ∧ x|^d = y|^d → x = y`. -/
theorem th3 {x y d : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) (hd : ORDINAL1.isNatural d)
    (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) (hy0 : (∅ : TarskiSet.{u}) ≤ᵉ y)
    (hd0 : (∅ : TarskiSet.{u}) <ᵉ d)
    (heq : NEWTON.pow x d = NEWTON.pow y d) : x = y := by
  by_cases heq' : x = y
  · exact heq'
  · rcases XXREAL_0.le_connected (real_isExtReal hx) (real_isExtReal hy) with hle | hge
    · exact ((pow_lt_pow hx hy hd hx0 ⟨hle, heq'⟩ hd0).2 heq).elim
    · exact ((pow_lt_pow hy hx hd hy0 ⟨hge, fun h => heq' h.symm⟩ hd0).2 heq.symm).elim


/-- Registration: `k |^ a` is an integer when `k` is an integer and `a` is a natural number. -/
theorem pow_isInteger {k a : TarskiSet.{u}}
    (hk : INT_1.isInteger k) (ha : ORDINAL1.isNatural a) :
    INT_1.isInteger (NEWTON.pow k a) := by
  refine NAT_1.sch_Ind (fun n => INT_1.isInteger (NEWTON.pow k n)) ?_ ?_ a (nat_mem_NAT ha)
  · rw [NEWTON.th4]; exact nat_isInt one_nat
  · intro n hn ih
    rw [NEWTON.th6 (int_isComplex hk) hn]
    exact mul_isInt ih hk

/-- `WSIERP_1:4` (`Th4`): `k divides m ∧ k divides n → k divides m + n`. -/
theorem th4 {k m n : TarskiSet.{u}}
    (hk : INT_1.isInteger k) (hm : INT_1.isInteger m) (hn : INT_1.isInteger n)
    (h1 : INT_1.divides k m) (h2 : INT_1.divides k n) :
    INT_1.divides k (m +ᶜ n) := by
  obtain ⟨m1, hm1, rfl⟩ := (INT_1.def3 k m).mp h1
  obtain ⟨n1, hn1, rfl⟩ := (INT_1.def3 k n).mp h2
  exact (INT_1.def3 k _).mpr ⟨m1 +ᶜ n1, add_isInt hm1 hn1,
    (XCMPLX_1.th8 (int_isComplex hk) (int_isComplex hm1) (int_isComplex hn1)).symm⟩

/-- `WSIERP_1:5` (`Th5`): `k divides m ∧ k divides n → k divides m*m1 + n*n1`. -/
theorem th5 {k m n m1 n1 : TarskiSet.{u}}
    (hk : INT_1.isInteger k) (hm : INT_1.isInteger m) (hn : INT_1.isInteger n)
    (hm1 : INT_1.isInteger m1) (hn1 : INT_1.isInteger n1)
    (h1 : INT_1.divides k m) (h2 : INT_1.divides k n) :
    INT_1.divides k (m *ᶜ m1 +ᶜ n *ᶜ n1) :=
  th4 hk (mul_isInt hm hm1) (mul_isInt hn hn1)
    (INT_2.th2 hk hm hm1 h1) (INT_2.th2 hk hn hn1 h2)

/-- `WSIERP_1:6` (`Th6`): `m gcd n = 1 ∧ k gcd n = 1 → (m * k) gcd n = 1`. -/
theorem th6 {k m n : TarskiSet.{u}}
    (hk : INT_1.isInteger k) (hm : INT_1.isInteger m) (hn : INT_1.isInteger n)
    (h1 : INT_2.gcd m n = FUNCT_3.one) (h2 : INT_2.gcd k n = FUNCT_3.one) :
    INT_2.gcd (m *ᶜ k) n = FUNCT_3.one :=
  (INT_2.def3 _ _).mp (INT_2.th26 hm hk hn ((INT_2.def3 _ _).mpr h1) ((INT_2.def3 _ _).mpr h2))

/-- `WSIERP_1:7`: `a gcd b = 1 ∧ c gcd b = 1 → (a * c) gcd b = 1` (for naturals). -/
theorem th7 {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h1 : INT_2.gcd a b = FUNCT_3.one) (h2 : INT_2.gcd c b = FUNCT_3.one) :
    INT_2.gcd (a *ᶜ c) b = FUNCT_3.one :=
  th6 (nat_isInt hc) (nat_isInt ha) (nat_isInt hb) h1 h2

/-- `WSIERP_1:8` (`Th8`): `0 gcd m = abs m ∧ 1 gcd m = 1`. -/
theorem th8 {m : TarskiSet.{u}} (hm : INT_1.isInteger m) :
    INT_2.gcd (∅ : TarskiSet.{u}) m = COMPLEX1.cabs m ∧
      INT_2.gcd FUNCT_3.one m = FUNCT_3.one := by
  have habs_nat : ORDINAL1.isNatural (COMPLEX1.cabs m) :=
    mem_NAT_nat (INT_2.abs_mem_NAT hm)
  have habs0 : COMPLEX1.cabs (∅ : TarskiSet.{u}) = ∅ := COMPLEX1.th44
  have habs1 : COMPLEX1.cabs (FUNCT_3.one : TarskiSet.{u}) = FUNCT_3.one :=
    COMPLEX1.th43 one_isReal zero_lt_one.1
  constructor
  · rw [INT_2.gcd_comm (nat_isInt zero_nat) hm, INT_2.th34 hm (nat_isInt zero_nat), habs0]
    exact NEWTON.th52 habs_nat
  · rw [INT_2.gcd_comm (nat_isInt one_nat) hm, INT_2.th34 hm (nat_isInt one_nat), habs1]
    exact NEWTON.th51 habs_nat

/-- `WSIERP_1:9` (`Th9`): `1, k are_relative_prime`. -/
theorem th9 {k : TarskiSet.{u}} (hk : INT_1.isInteger k) :
    INT_2.are_relative_prime FUNCT_3.one k :=
  (INT_2.def3 _ _).mpr (th8 hk).2

/-- `WSIERP_1:10` (`Th10`): `k, l are_relative_prime → k|^a, l are_relative_prime`. -/
theorem th10 {k l a : TarskiSet.{u}}
    (hk : INT_1.isInteger k) (hl : INT_1.isInteger l) (ha : ORDINAL1.isNatural a)
    (h : INT_2.are_relative_prime k l) :
    INT_2.are_relative_prime (NEWTON.pow k a) l := by
  refine NAT_1.sch_Ind (fun n => INT_2.are_relative_prime (NEWTON.pow k n) l) ?_ ?_ a (nat_mem_NAT ha)
  · rw [NEWTON.th4]; exact th9 hl
  · intro n hn ih
    rw [NEWTON.th6 (int_isComplex hk) hn]
    exact INT_2.th26 (pow_isInteger hk hn) hk hl ih h

/-- `WSIERP_1:11` (`Th11`): `k, l are_relative_prime → k|^a, l|^b are_relative_prime`. -/
theorem th11 {k l a b : TarskiSet.{u}}
    (hk : INT_1.isInteger k) (hl : INT_1.isInteger l)
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (h : INT_2.are_relative_prime k l) :
    INT_2.are_relative_prime (NEWTON.pow k a) (NEWTON.pow l b) := by
  have h1 := th10 hk hl ha h
  have h2 : INT_2.are_relative_prime l (NEWTON.pow k a) := by
    rw [INT_2.def3, INT_2.gcd_comm hl (pow_isInteger hk ha), ← INT_2.def3]; exact h1
  have h3 := th10 hl (pow_isInteger hk ha) hb h2
  rw [INT_2.def3, INT_2.gcd_comm (pow_isInteger hk ha) (pow_isInteger hl hb), ← INT_2.def3]
  exact h3

/-- `WSIERP_1:12` (`Th12`): `k gcd l = 1 → k gcd l|^b = 1 ∧ k|^a gcd l|^b = 1`. -/
theorem th12 {k l a b : TarskiSet.{u}}
    (hk : INT_1.isInteger k) (hl : INT_1.isInteger l)
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (h : INT_2.gcd k l = FUNCT_3.one) :
    INT_2.gcd k (NEWTON.pow l b) = FUNCT_3.one ∧
      INT_2.gcd (NEWTON.pow k a) (NEWTON.pow l b) = FUNCT_3.one := by
  have hrp : INT_2.are_relative_prime k l := (INT_2.def3 _ _).mpr h
  have h2 := (INT_2.def3 _ _).mp (th11 hk hl ha hb hrp)
  have h1 : INT_2.gcd k (NEWTON.pow l b) = FUNCT_3.one := by
    have h' := (INT_2.def3 _ _).mp (th11 hk hl one_nat hb hrp)
    rw [NEWTON.th5 (int_isComplex hk)] at h'; exact h'
  exact ⟨h1, h2⟩

/-- `WSIERP_1:13`: `abs m divides k ↔ m divides k`. -/
theorem th13 {m k : TarskiSet.{u}} (hm : INT_1.isInteger m) (_hk : INT_1.isInteger k) :
    INT_1.divides (COMPLEX1.cabs m) k ↔ INT_1.divides m k := by
  rcases ABSVALUE.th1 (int_isReal hm) with h | h
  · rw [h]
  · rw [h]; constructor
    · intro hd
      obtain ⟨l, hl, heq⟩ := (INT_1.def3 _ _).mp hd
      refine (INT_1.def3 _ _).mpr ⟨-ᶜ l, neg_isInt hl, ?_⟩
      rw [XCMPLX_0.mul_comm (int_isComplex hm) (XCMPLX_0.neg_isComplex (int_isComplex hl)),
          XCMPLX_1.th174 (int_isComplex hl) (int_isComplex hm),
          XCMPLX_0.mul_comm (int_isComplex hl) (int_isComplex hm),
          ← XCMPLX_1.th174 (int_isComplex hm) (int_isComplex hl), ← heq]
    · intro hd
      obtain ⟨l, hl, heq⟩ := (INT_1.def3 _ _).mp hd
      refine (INT_1.def3 _ _).mpr ⟨-ᶜ l, neg_isInt hl, ?_⟩
      rw [XCMPLX_1.th176 (int_isComplex hm) (int_isComplex hl), heq]

/-- `WSIERP_1:14` (`Th14`): `a divides b → a|^c divides b|^c`. -/
theorem th14 {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h : INT_1.divides a b) :
    INT_1.divides (NEWTON.pow a c) (NEWTON.pow b c) := by
  obtain ⟨d, hd, heq⟩ := (NAT_D.def3 ha hb).mp h
  refine (NAT_D.def3 (nat_pow_isNatural ha hc) (nat_pow_isNatural hb hc)).mpr
    ⟨NEWTON.pow d c, nat_pow_isNatural hd hc, ?_⟩
  rw [← NEWTON.th7 (nat_isComplex ha) (nat_isComplex hd) hc, heq]

/-- `WSIERP_1:15` (`Th15`): `a divides 1 → a = 1` (for natural `a`). -/
theorem th15 {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a)
    (h : INT_1.divides a FUNCT_3.one) : a = FUNCT_3.one := by
  rcases INT_2.th13 (nat_isInt ha) (Or.inl h) with rfl | hneg
  · rfl
  · have hge := NAT_1.th2 ha
    rw [hneg] at hge
    have hlt : -ᶜ (FUNCT_3.one : TarskiSet.{u}) <ᵉ (∅ : TarskiSet.{u}) := by
      have hneg1_add : (-ᶜ (FUNCT_3.one : TarskiSet.{u})) +ᶜ FUNCT_3.one = ∅ := by
        rw [XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (real_isComplex one_isReal)) (real_isComplex one_isReal),
            ← XCMPLX_0.def8, XCMPLX_1.th14 (real_isComplex one_isReal)]
      have h0_add : (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one = FUNCT_3.one := by
        rw [XCMPLX_0.add_comm (real_isComplex zero_isReal) (real_isComplex one_isReal),
            add_zero_r (real_isComplex one_isReal)]
      have h6 := (XREAL_1.th6 (XREAL_0.neg_isReal one_isReal) zero_isReal one_isReal).mpr
        (by rw [hneg1_add, h0_add]; exact zero_lt_one.1)
      refine ⟨h6, fun heq => zero_lt_one.2 ?_⟩
      have h0 := congrArg (fun z => z +ᶜ FUNCT_3.one) heq
      rw [hneg1_add, h0_add] at h0; exact h0
    exact (hlt.2 (le_antisymm (XREAL_0.neg_isReal one_isReal) zero_isReal hlt.1 hge)).elim

/-- `WSIERP_1:16`: `d divides a ∧ a gcd b = 1 → d gcd b = 1`. -/
theorem th16 {a b d : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hd : ORDINAL1.isNatural d)
    (h1 : INT_1.divides d a) (h2 : INT_2.gcd a b = FUNCT_3.one) :
    INT_2.gcd d b = FUNCT_3.one :=
by
  have hdiv := NEWTON.th57 hd ha hb h1
  rw [INT_2.gcd_comm (nat_isInt hb) (nat_isInt hd), INT_2.gcd_comm (nat_isInt hb) (nat_isInt ha), h2] at hdiv
  exact th15 (mem_NAT_nat (INT_2.th20 d b)) hdiv

/-- `WSIERP_1:17` (`Th17`): `k ≠ 0 → (k divides l ↔ l / k is Integer)`. -/
theorem th17 {k l : TarskiSet.{u}}
    (hk : INT_1.isInteger k) (hl : INT_1.isInteger l) (hk0 : k ≠ ∅) :
    INT_1.divides k l ↔ INT_1.isInteger (l /ᶜ k) := by
  constructor
  · intro h
    obtain ⟨m, hm, heq⟩ := (INT_1.def3 k l).mp h
    rw [heq, XCMPLX_0.mul_comm (int_isComplex hk) (int_isComplex hm),
        ← XCMPLX_1.th89 (int_isComplex hm) (int_isComplex hk) hk0]
    exact hm
  · intro h
    refine (INT_1.def3 k l).mpr ⟨l /ᶜ k, h, ?_⟩
    rw [XCMPLX_0.mul_comm (int_isComplex hk) (int_isComplex h),
        XCMPLX_1.th87 (int_isComplex hl) (int_isComplex hk) hk0]

/-- `WSIERP_1:18`: `a ≤ b - c → a ≤ b ∧ c ≤ b` (for naturals `a, b, c`). -/
theorem th18 {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h : a ≤ᵉ b -ᶜ c) : a ≤ᵉ b ∧ c ≤ᵉ b := by
  have h1 : a +ᶜ c ≤ᵉ b := by
    have h6 := (XREAL_1.th6 (nat_isReal ha) (XREAL_0.sub_isReal (nat_isReal hb) (nat_isReal hc)) (nat_isReal hc)).mp h
    rw [← XCMPLX_1.th27 (nat_isComplex hb) (nat_isComplex hc)] at h6; exact h6
  refine ⟨le_trans (nat_isReal ha) (nat_isReal (NAT_1.add_isNatural ha hc)) (nat_isReal hb) (NAT_1.th11 ha hc) h1,
          le_trans (nat_isReal hc) (nat_isReal (NAT_1.add_isNatural ha hc)) (nat_isReal hb) ?_ h1⟩
  rw [XCMPLX_0.add_comm (nat_isComplex ha) (nat_isComplex hc)]
  exact NAT_1.th11 hc ha

/-! ## Section 2: FinSequences, `Sum`, `Product`, and `Del` (`Def1`, `Th19`–`Th21`, `Th39`–`Th40`) -/

/-- Redefinition: concatenation of `FinSequence of D1` is a `FinSequence of D1`. -/
theorem concat_isFinSequenceOf {D1 f1 f2 : TarskiSet.{u}}
    (h1 : FINSEQ_1.isFinSequenceOf D1 f1) (h2 : FINSEQ_1.isFinSequenceOf D1 f2) :
    FINSEQ_1.isFinSequenceOf D1 (FINSEQ_1.concat f1 f2) :=
  ⟨FINSEQ_1.concat_isFinSequence h1.1 h2.1, fun z hz => by
    rw [FINSEQ_1.th31 h1.1 h2.1, XBOOLE_0.def3] at hz
    rcases hz with hz1 | hz2
    · exact h1.2 z hz1
    · exact h2.2 z hz2⟩

private theorem isFinSeqOf_subset {A B f : TarskiSet.{u}}
    (hAB : A ⊆ B) (hf : FINSEQ_1.isFinSequenceOf A f) :
    FINSEQ_1.isFinSequenceOf B f :=
  ⟨hf.1, fun z hz => hAB z (hf.2 z hz)⟩

/-- Registration: `Product fr` is an integer for any `FinSequence of INT`. -/
theorem Product_int_isInteger {fr : TarskiSet.{u}}
    (hfr : FINSEQ_1.isFinSequenceOf NUMBERS.INT fr) :
    INT_1.isInteger (RVSUM_1.Product fr) := by
  have hSub : NUMBERS.INT ⊆ NUMBERS.COMPLEX := fun z hz =>
    NUMBERS.th11 z (NUMBERS.th12 z (NUMBERS.th14 z hz))
  refine FINSEQ_2.sch_IndSeqD (D := NUMBERS.INT) (fun f => INT_1.isInteger (RVSUM_1.Product f)) ?_ ?_ hfr
  · rw [RVSUM_1.th94]; exact nat_isInt one_nat
  · intro p x hp hx ih
    rw [RVSUM_1.th96 (isFinSeqOf_subset hSub hp) (int_isComplex hx)]
    exact mul_isInt ih hx

/-- Redefinition: `Sum fp` is a natural number (`Element of NAT`) for any `FinSequence of NAT`. -/
theorem Sum_nat_isNatural {fp : TarskiSet.{u}}
    (hfp : FINSEQ_1.isFinSequenceOf NUMBERS.NAT fp) :
    ORDINAL1.isNatural (RVSUM_1.Sum fp) := by
  have hSub : NUMBERS.NAT ⊆ NUMBERS.REAL := fun z hz =>
    NUMBERS.th12 z (NUMBERS.th14 z (NUMBERS.th17 z hz))
  refine FINSEQ_2.sch_IndSeqD (D := NUMBERS.NAT) (fun f => ORDINAL1.isNatural (RVSUM_1.Sum f)) ?_ ?_ hfp
  · rw [RVSUM_1.th72]; exact zero_nat
  · intro p x hp hx ih
    rw [RVSUM_1.th74 (isFinSeqOf_subset hSub hp) (nat_isReal (mem_NAT_nat hx))]
    exact NAT_1.add_isNatural ih (mem_NAT_nat hx)

/-- Redefinition: `Product fp` is a natural number (`Element of NAT`) for any `FinSequence of NAT`. -/
theorem Product_nat_isNatural {fp : TarskiSet.{u}}
    (hfp : FINSEQ_1.isFinSequenceOf NUMBERS.NAT fp) :
    ORDINAL1.isNatural (RVSUM_1.Product fp) := by
  have hSub : NUMBERS.NAT ⊆ NUMBERS.COMPLEX := fun z hz =>
    NUMBERS.th11 z (NUMBERS.th12 z (NUMBERS.th14 z (NUMBERS.th17 z hz)))
  refine FINSEQ_2.sch_IndSeqD (D := NUMBERS.NAT) (fun f => ORDINAL1.isNatural (RVSUM_1.Product f)) ?_ ?_ hfp
  · rw [RVSUM_1.th94]; exact one_nat
  · intro p x hp hx ih
    rw [RVSUM_1.th96 (isFinSeqOf_subset hSub hp) (nat_isComplex (mem_NAT_nat hx))]
    exact NAT_1.mul_isNatural ih (mem_NAT_nat hx)

/-- `WSIERP_1:39`: `dom Del(fs, a) ⊆ dom fs`. -/
theorem th39 {fs a : TarskiSet.{u}}
    (hfs : FINSEQ_1.isFinSequence fs) (_ha : ORDINAL1.isNatural a) :
    RELAT_1.dom (FINSEQ_3.Del fs a) ⊆ RELAT_1.dom fs := by
  by_cases had : a ∈ RELAT_1.dom fs
  · obtain ⟨m, hm, hlen_fs, hlen_del⟩ := (FINSEQ_3.th104 hfs).1 had
    rw [← FINSEQ_1.def3 (FINSEQ_3.del_isFinSequence hfs), ← FINSEQ_1.def3 hfs, hlen_del, hlen_fs]
    exact (FINSEQ_1.th5 hm (NAT_1.add_isNatural hm one_nat)).mp (NAT_1.th11 hm one_nat)
  · rw [(FINSEQ_3.th104 hfs).2 had]

/-- `WSIERP_1:def 1` (`Def1`): redefinition characterization of `Del(fs, a)`. -/
theorem def1 {fs a : TarskiSet.{u}}
    (hfs : FINSEQ_1.isFinSequence fs) (ha : ORDINAL1.isNatural a) :
    (a ∉ RELAT_1.dom fs → FINSEQ_3.Del fs a = fs) ∧
      (a ∈ RELAT_1.dom fs →
        FINSEQ_1.len (FINSEQ_3.Del fs a) +ᶜ FUNCT_3.one = FINSEQ_1.len fs ∧
        ∀ b, ORDINAL1.isNatural b →
          (b <ᵉ a → FUNCT_1.apply (FINSEQ_3.Del fs a) b = FUNCT_1.apply fs b) ∧
          (a ≤ᵉ b → FUNCT_1.apply (FINSEQ_3.Del fs a) b = FUNCT_1.apply fs (b +ᶜ FUNCT_3.one))) := by
  constructor
  · exact (FINSEQ_3.th104 hfs).2
  · intro had
    obtain ⟨m, hm, hlen_fs, hlen_del⟩ := (FINSEQ_3.th104 hfs).1 had
    refine ⟨by rw [hlen_del, hlen_fs], fun b hb => ⟨fun hba => ?_, fun hab => ?_⟩⟩
    · by_cases hb_dom : b ∈ RELAT_1.dom (FINSEQ_3.Del fs a)
      · have h1b : FUNCT_3.one ≤ᵉ b := by
          rw [← FINSEQ_1.def3 (FINSEQ_3.del_isFinSequence hfs)] at hb_dom
          exact ((FINSEQ_1.def1 _ _).mp hb_dom).2.1
        exact FINSEQ_3.th110 hfs hb ha hba
      · have hnot_fs : b ∉ RELAT_1.dom fs := fun hfs_b => by
          rw [← FINSEQ_1.def3 hfs, hlen_fs] at hfs_b
          obtain ⟨_, h1b, hble⟩ := (FINSEQ_1.def1 _ _).mp hfs_b
          have ha_le : a ≤ᵉ m +ᶜ FUNCT_3.one := by
            rw [← FINSEQ_1.def3 hfs, hlen_fs] at had; exact ((FINSEQ_1.def1 _ _).mp had).2.2
          have hb_le_m : b ≤ᵉ m := by
            have h1 := add_one_le_of_lt hb ha hba
            have h2 := XXREAL_0.th2 (nat_isExtReal (NAT_1.add_isNatural hb one_nat)) (nat_isExtReal ha) (nat_isExtReal (NAT_1.add_isNatural hm one_nat)) h1 ha_le
            exact (XREAL_1.th6 (nat_isReal hb) (nat_isReal hm) one_isReal).mpr h2
          exact hb_dom (by rw [← FINSEQ_1.def3 (FINSEQ_3.del_isFinSequence hfs), hlen_del]; exact (FINSEQ_1.def1 _ _).mpr ⟨hb, h1b, hb_le_m⟩)
        rw [FUNCT_1.def2.2 hb_dom, FUNCT_1.def2.2 hnot_fs]
    · by_cases hb_le : b ≤ᵉ m
      · exact FINSEQ_3.th111 hfs hb hm ha hlen_fs had hab hb_le
      · have hgt : m <ᵉ b := ⟨(XXREAL_0.le_connected (nat_isExtReal hm) (nat_isExtReal hb)).resolve_right hb_le, fun h => hb_le (h ▸ XXREAL_0.le_refl (nat_isExtReal hm))⟩
        have hnot_del : b ∉ RELAT_1.dom (FINSEQ_3.Del fs a) := fun h => by
          rw [← FINSEQ_1.def3 (FINSEQ_3.del_isFinSequence hfs), hlen_del] at h
          exact hgt.2 (XXREAL_0.th1 (nat_isExtReal hm) (nat_isExtReal hb) hgt.1 ((FINSEQ_1.def1 _ _).mp h).2.2)
        have hnot_fs : b +ᶜ FUNCT_3.one ∉ RELAT_1.dom fs := fun h => by
          rw [← FINSEQ_1.def3 hfs, hlen_fs] at h
          have hle := ((FINSEQ_1.def1 _ _).mp h).2.2
          have hbm := (XREAL_1.th6 (nat_isReal hb) (nat_isReal hm) one_isReal).mpr hle
          exact hb_le hbm
        rw [FUNCT_1.def2.2 hnot_del, FUNCT_1.def2.2 hnot_fs]

/-- Redefinition: `Del(fs, a)` is a `FinSequence of D` when `fs` is a `FinSequence of D`. -/
theorem Del_isFinSequenceOf {D fs a : TarskiSet.{u}}
    (hfs : FINSEQ_1.isFinSequenceOf D fs) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_3.Del fs a) :=
  FINSEQ_3.th105 hfs

/-- Redefinition: `Del(fs, a)` is a `FinSequence of D1` for `D1 ⊆ D`. -/
theorem Del_isFinSequenceOf_sub {D1 fs a : TarskiSet.{u}}
    (hfs : FINSEQ_1.isFinSequenceOf D1 fs) :
    FINSEQ_1.isFinSequenceOf D1 (FINSEQ_3.Del fs a) :=
  FINSEQ_3.th105 hfs

/-- Helper: `Del(fs ^ <*v*>, len fs + 1) = fs` and `Del(<*v*> ^ fs, 1) = fs` (`WSIERP_1:40`). -/
theorem th40 {fs v : TarskiSet.{u}} (hfs : FINSEQ_1.isFinSequence fs) :
    FINSEQ_3.Del (FINSEQ_1.concat (FINSEQ_1.singletonSeq v) fs) FUNCT_3.one = fs ∧
      FINSEQ_3.Del (FINSEQ_1.concat fs (FINSEQ_1.singletonSeq v)) (FINSEQ_1.len fs +ᶜ FUNCT_3.one) = fs := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence v
  have hslen : FINSEQ_1.len (FINSEQ_1.singletonSeq v) = FUNCT_3.one := FINSEQ_1.len_singletonSeq v
  have h1c := FINSEQ_1.concat_isFinSequence hs hfs
  have h2c := FINSEQ_1.concat_isFinSequence hfs hs
  have hlen1 : FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.singletonSeq v) fs) = FINSEQ_1.len fs +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hs hfs, hslen, XCMPLX_0.add_comm (real_isComplex one_isReal) (nat_isComplex (FINSEQ_1.len_isNatural hfs))]
  have hlen2 : FINSEQ_1.len (FINSEQ_1.concat fs (FINSEQ_1.singletonSeq v)) = FINSEQ_1.len fs +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hfs hs, hslen]
  have h1_mem : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.concat (FINSEQ_1.singletonSeq v) fs) := by
    rw [← FINSEQ_1.def3 h1c, hlen1]
    exact (FINSEQ_1.def1 _ _).mpr ⟨one_nat, XXREAL_0.le_refl (nat_isExtReal one_nat),
      by rw [XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hfs)) (real_isComplex one_isReal)]; exact NAT_1.th11 one_nat (FINSEQ_1.len_isNatural hfs)⟩
  have h2_mem : FINSEQ_1.len fs +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.concat fs (FINSEQ_1.singletonSeq v)) := by
    rw [← FINSEQ_1.def3 h2c, hlen2]
    exact (FINSEQ_1.def1 _ _).mpr ⟨NAT_1.add_isNatural (FINSEQ_1.len_isNatural hfs) one_nat,
      by rw [XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hfs)) (real_isComplex one_isReal)]; exact NAT_1.th11 one_nat (FINSEQ_1.len_isNatural hfs),
      XXREAL_0.le_refl (nat_isExtReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hfs) one_nat))⟩
  constructor
  · have hd := (def1 h1c one_nat).2 h1_mem
    have hld : FINSEQ_1.len (FINSEQ_3.Del (FINSEQ_1.concat (FINSEQ_1.singletonSeq v) fs) FUNCT_3.one) = FINSEQ_1.len fs := by
      have h := hd.1; rw [hlen1] at h
      exact XCMPLX_1.th2 (nat_isComplex (FINSEQ_1.len_isNatural (FINSEQ_3.del_isFinSequence h1c))) (nat_isComplex (FINSEQ_1.len_isNatural hfs)) (real_isComplex one_isReal) h
    refine FINSEQ_1.th14 (FINSEQ_3.del_isFinSequence h1c) hfs hld fun i hiN h1i hile => ?_
    rw [hld] at hile
    rw [(hd.2 i hiN).2 h1i]
    have hi_fs : i ∈ RELAT_1.dom fs := by rw [← FINSEQ_1.def3 hfs]; exact (FINSEQ_1.def1 _ _).mpr ⟨hiN, h1i, hile⟩
    have h := (FINSEQ_1.def7 hs hfs).2.2 i hi_fs
    rw [hslen, XCMPLX_0.add_comm (real_isComplex one_isReal) (nat_isComplex hiN)] at h
    exact h
  · have hd := (def1 h2c (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hfs) one_nat)).2 h2_mem
    have hld : FINSEQ_1.len (FINSEQ_3.Del (FINSEQ_1.concat fs (FINSEQ_1.singletonSeq v)) (FINSEQ_1.len fs +ᶜ FUNCT_3.one)) = FINSEQ_1.len fs := by
      have h := hd.1; rw [hlen2] at h
      exact XCMPLX_1.th2 (nat_isComplex (FINSEQ_1.len_isNatural (FINSEQ_3.del_isFinSequence h2c))) (nat_isComplex (FINSEQ_1.len_isNatural hfs)) (real_isComplex one_isReal) h
    refine FINSEQ_1.th14 (FINSEQ_3.del_isFinSequence h2c) hfs hld fun i hiN h1i hile => ?_
    rw [hld] at hile
    have hilt : i <ᵉ FINSEQ_1.len fs +ᶜ FUNCT_3.one :=
      lt_of_le_of_lt (nat_isReal hiN) (nat_isReal (FINSEQ_1.len_isNatural hfs))
        (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hfs) one_nat)) hile
        (XREAL_1.th29 one_isReal (nat_isReal (FINSEQ_1.len_isNatural hfs)) zero_lt_one)
    rw [(hd.2 i hiN).1 hilt]
    have hi_fs : i ∈ RELAT_1.dom fs := by rw [← FINSEQ_1.def3 hfs]; exact (FINSEQ_1.def1 _ _).mpr ⟨hiN, h1i, hile⟩
    exact (FINSEQ_1.def7 hfs hs).2.1 i hi_fs

/-- `WSIERP_1:19`: `Del` on 1-, 2-, and 3-element sequences. -/
theorem th19 (v1 v2 v3 : TarskiSet.{u}) :
    FINSEQ_3.Del (FINSEQ_1.singletonSeq v1) FUNCT_3.one = ∅ ∧
    FINSEQ_3.Del (FINSEQ_1.pairSeq v1 v2) FUNCT_3.one = FINSEQ_1.singletonSeq v2 ∧
    FINSEQ_3.Del (FINSEQ_1.pairSeq v1 v2) XCMPLX_1.two = FINSEQ_1.singletonSeq v1 ∧
    FINSEQ_3.Del (FINSEQ_1.tripleSeq v1 v2 v3) FUNCT_3.one = FINSEQ_1.pairSeq v2 v3 ∧
    FINSEQ_3.Del (FINSEQ_1.tripleSeq v1 v2 v3) XCMPLX_1.two = FINSEQ_1.pairSeq v1 v3 ∧
    FINSEQ_3.Del (FINSEQ_1.tripleSeq v1 v2 v3) (XCMPLX_1.two +ᶜ FUNCT_3.one) = FINSEQ_1.pairSeq v1 v2 := by
  have hs1 := FINSEQ_1.singletonSeq_isFinSequence v1
  have hs2 := FINSEQ_1.singletonSeq_isFinSequence v2
  have hs3 := FINSEQ_1.singletonSeq_isFinSequence v3
  have hp12 := FINSEQ_1.concat_isFinSequence hs1 hs2
  have h1 : FINSEQ_3.Del (FINSEQ_1.singletonSeq v1) FUNCT_3.one = ∅ := by
    have h := (th40 (v := v1) FINSEQ_1.empty_isFinSequence).1
    rw [(FINSEQ_1.th34 hs1).1] at h; exact h
  have h2 : FINSEQ_3.Del (FINSEQ_1.pairSeq v1 v2) FUNCT_3.one = FINSEQ_1.singletonSeq v2 :=
    (th40 (v := v1) hs2).1
  have h3 : FINSEQ_3.Del (FINSEQ_1.pairSeq v1 v2) XCMPLX_1.two = FINSEQ_1.singletonSeq v1 := by
    have h := (th40 (v := v2) hs1).2
    rw [FINSEQ_1.len_singletonSeq v1, ← two_eq_add] at h; exact h
  have h4 : FINSEQ_3.Del (FINSEQ_1.tripleSeq v1 v2 v3) FUNCT_3.one = FINSEQ_1.pairSeq v2 v3 := by
    have heq : FINSEQ_1.tripleSeq v1 v2 v3 = FINSEQ_1.concat (FINSEQ_1.singletonSeq v1) (FINSEQ_1.pairSeq v2 v3) :=
      FINSEQ_1.th32 hs1 hs2 hs3
    rw [heq]; exact (th40 (v := v1) (FINSEQ_1.concat_isFinSequence hs2 hs3)).1
  have h6 : FINSEQ_3.Del (FINSEQ_1.tripleSeq v1 v2 v3) (XCMPLX_1.two +ᶜ FUNCT_3.one) = FINSEQ_1.pairSeq v1 v2 := by
    have h := (th40 (v := v3) hp12).2
    have hlp : FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.singletonSeq v1) (FINSEQ_1.singletonSeq v2)) = XCMPLX_1.two := by
      rw [FINSEQ_1.th22 hs1 hs2, FINSEQ_1.len_singletonSeq v1, FINSEQ_1.len_singletonSeq v2, two_eq_add]
    rw [hlp] at h; exact h
  have h5 : FINSEQ_3.Del (FINSEQ_1.tripleSeq v1 v2 v3) XCMPLX_1.two = FINSEQ_1.pairSeq v1 v3 := by
    have ht : FINSEQ_1.isFinSequence (FINSEQ_1.tripleSeq v1 v2 v3) := FINSEQ_1.concat_isFinSequence hp12 hs3
    have hlp12 : FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.singletonSeq v1) (FINSEQ_1.singletonSeq v2)) = XCMPLX_1.two := by
      rw [FINSEQ_1.th22 hs1 hs2, FINSEQ_1.len_singletonSeq v1, FINSEQ_1.len_singletonSeq v2, two_eq_add]
    have hlt : FINSEQ_1.len (FINSEQ_1.tripleSeq v1 v2 v3) = XCMPLX_1.two +ᶜ FUNCT_3.one := by
      unfold FINSEQ_1.tripleSeq; rw [FINSEQ_1.th22 hp12 hs3, hlp12, FINSEQ_1.len_singletonSeq]
    have h2mem : XCMPLX_1.two ∈ RELAT_1.dom (FINSEQ_1.tripleSeq v1 v2 v3) := by
      rw [← FINSEQ_1.def3 ht, hlt]
      exact (FINSEQ_1.def1 _ _).mpr ⟨two_nat, two_eq_add.symm ▸ NAT_1.th11 one_nat one_nat, NAT_1.th11 two_nat one_nat⟩
    have hd := (def1 ht two_nat).2 h2mem
    have hld : FINSEQ_1.len (FINSEQ_3.Del (FINSEQ_1.tripleSeq v1 v2 v3) XCMPLX_1.two) = XCMPLX_1.two := by
      have h := hd.1; rw [hlt] at h
      exact XCMPLX_1.th2 (nat_isComplex (FINSEQ_1.len_isNatural (FINSEQ_3.del_isFinSequence ht))) (nat_isComplex two_nat) (real_isComplex one_isReal) h
    have hp13 : FINSEQ_1.isFinSequence (FINSEQ_1.pairSeq v1 v3) := FINSEQ_1.concat_isFinSequence hs1 hs3
    have hlp13 : FINSEQ_1.len (FINSEQ_1.pairSeq v1 v3) = XCMPLX_1.two := by
      unfold FINSEQ_1.pairSeq; rw [FINSEQ_1.th22 hs1 hs3, FINSEQ_1.len_singletonSeq v1, FINSEQ_1.len_singletonSeq v3, two_eq_add]
    refine FINSEQ_1.th14 (FINSEQ_3.del_isFinSequence ht) hp13 (hld.trans hlp13.symm) fun i hiN h1i hile => ?_
    rw [hld, two_eq_num2] at hile
    have hi_seg : i ∈ FINSEQ_1.Seg CARD_1.num2 := (FINSEQ_1.def1 _ _).mpr ⟨hiN, h1i, hile⟩
    rcases (TARSKI.upair_iff FUNCT_3.one CARD_1.num2 i).mp (FINSEQ_1.th2.2 ▸ hi_seg) with rfl | rfl
    · have hlt12 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ XCMPLX_1.two :=
        two_eq_add.symm ▸ XREAL_1.th29 one_isReal one_isReal zero_lt_one
      rw [(hd.2 FUNCT_3.one one_nat).1 hlt12, ((FINSEQ_1.th45 ht).mp rfl).2.1, ((FINSEQ_1.th44 hp13).mp rfl).2.1]
    · rw [← two_eq_num2, (hd.2 XCMPLX_1.two two_nat).2 (XXREAL_0.le_refl (nat_isExtReal two_nat))]
      have h3 : (CARD_1.num3 : TarskiSet.{u}) = XCMPLX_1.two +ᶜ FUNCT_3.one :=
        ((FINSEQ_1.th45 ht).mp rfl).1.symm.trans hlt
      rw [← h3, ((FINSEQ_1.th45 ht).mp rfl).2.2.2, two_eq_num2, ((FINSEQ_1.th44 hp13).mp rfl).2.2]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Helper: splitting a FinSequence at `a ∈ dom f` as `f = f1 ^ <*f.a*> ^ f2` with `Del(f, a) = f1 ^ f2`. -/
private theorem split_at_Del {D f a : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf D f) (ha : ORDINAL1.isNatural a) (had : a ∈ RELAT_1.dom f) :
    ∃ f1 f2 : TarskiSet.{u},
      FINSEQ_1.isFinSequenceOf D f1 ∧ FINSEQ_1.isFinSequenceOf D f2 ∧
      f = FINSEQ_1.concat (FINSEQ_1.concat f1 (FINSEQ_1.singletonSeq (FUNCT_1.apply f a))) f2 ∧
      FINSEQ_3.Del f a = FINSEQ_1.concat f1 f2 := by
  -- Prove by induction on f via FINSEQ_2.sch_IndSeqD!
  have hmain := FINSEQ_2.sch_IndSeqD (D := D)
    (fun g => ∀ a, ORDINAL1.isNatural a → a ∈ RELAT_1.dom g →
      ∃ f1 f2, FINSEQ_1.isFinSequenceOf D f1 ∧ FINSEQ_1.isFinSequenceOf D f2 ∧
        g = FINSEQ_1.concat (FINSEQ_1.concat f1 (FINSEQ_1.singletonSeq (FUNCT_1.apply g a))) f2 ∧
        FINSEQ_3.Del g a = FINSEQ_1.concat f1 f2)
    (fun a _ had => by rw [RELAT_1.th38.1] at had; exact ((XBOOLE_0.empty_iff a).mp had).elim)
    (fun p x hp hx ih a ha had => by

    have hsx : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq x) := FINSEQ_1.th74 hx
    have hpx := concat_isFinSequenceOf hp hsx
    have hlen_px : FINSEQ_1.len (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)) = FINSEQ_1.len p +ᶜ FUNCT_3.one := by
      rw [FINSEQ_1.th22 hp.1 hsx.1, FINSEQ_1.len_singletonSeq x]
    have had' := had
    rw [← FINSEQ_1.def3 hpx.1, hlen_px] at had'
    obtain ⟨_, h1a, hale⟩ := (FINSEQ_1.def1 _ _).mp had'
    by_cases hlast : a = FINSEQ_1.len p +ᶜ FUNCT_3.one
    · subst hlast
      refine ⟨p, ∅, hp, ⟨FINSEQ_1.empty_isFinSequence, fun z hz => by rw [RELAT_1.th38.2] at hz; exact ((XBOOLE_0.empty_iff z).mp hz).elim⟩, ?_, ?_⟩
      · have happ : FUNCT_1.apply (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)) (FINSEQ_1.len p +ᶜ FUNCT_3.one) = x := by
          have h1s : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq x) := by
            rw [← FINSEQ_1.def3 hsx.1, FINSEQ_1.len_singletonSeq x]
            exact (FINSEQ_1.def1 _ _).mpr ⟨one_nat, XXREAL_0.le_refl (nat_isExtReal one_nat), XXREAL_0.le_refl (nat_isExtReal one_nat)⟩
          rw [(FINSEQ_1.def7 hp.1 hsx.1).2.2 FUNCT_3.one h1s, (FINSEQ_1.def8 x).2]
        rw [happ, (FINSEQ_1.th34 hpx.1).1]
      · rw [(th40 hp.1).2, (FINSEQ_1.th34 hp.1).1]
    · have ha_le_p : a ≤ᵉ FINSEQ_1.len p := by
        have hlt : a <ᵉ FINSEQ_1.len p +ᶜ FUNCT_3.one := ⟨hale, hlast⟩
        exact (XREAL_1.th6 (nat_isReal ha) (nat_isReal (FINSEQ_1.len_isNatural hp.1)) one_isReal).mpr
          (add_one_le_of_lt ha (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp.1) one_nat) hlt)
      have ha_p : a ∈ RELAT_1.dom p := by
        rw [← FINSEQ_1.def3 hp.1]; exact (FINSEQ_1.def1 _ _).mpr ⟨ha, h1a, ha_le_p⟩
      obtain ⟨f1, f2, hf1, hf2, hp_eq, hdel_p⟩ := ih a ha ha_p
      have happ_eq : FUNCT_1.apply (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)) a = FUNCT_1.apply p a :=
        (FINSEQ_1.def7 hp.1 hsx.1).2.1 a ha_p
      refine ⟨f1, FINSEQ_1.concat f2 (FINSEQ_1.singletonSeq x), hf1, concat_isFinSequenceOf hf2 hsx, ?_, ?_⟩
      · rw [happ_eq]
        exact (congrArg (fun z => FINSEQ_1.concat z (FINSEQ_1.singletonSeq x)) hp_eq).trans
          (FINSEQ_1.th32 (FINSEQ_1.concat_isFinSequence hf1.1 (FINSEQ_1.singletonSeq_isFinSequence _)) hf2.1 hsx.1)
      · -- Show Del(p ^ <*x*>, a) = Del(p, a) ^ <*x*>
        have hdel_eq : FINSEQ_3.Del (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)) a =
            FINSEQ_1.concat (FINSEQ_3.Del p a) (FINSEQ_1.singletonSeq x) := by
          have hd1 := (def1 hpx.1 ha).2 had
          have hd2 := (def1 hp.1 ha).2 ha_p
          have hld1 : FINSEQ_1.len (FINSEQ_3.Del (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)) a) = FINSEQ_1.len p := by
            have h := hd1.1; rw [hlen_px] at h
            exact XCMPLX_1.th2 (nat_isComplex (FINSEQ_1.len_isNatural (FINSEQ_3.del_isFinSequence hpx.1))) (nat_isComplex (FINSEQ_1.len_isNatural hp.1)) (real_isComplex one_isReal) h
          have hld2 : FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_3.Del p a) (FINSEQ_1.singletonSeq x)) = FINSEQ_1.len p := by
            rw [FINSEQ_1.th22 (FINSEQ_3.del_isFinSequence hp.1) hsx.1, FINSEQ_1.len_singletonSeq x, hd2.1]
          refine FINSEQ_1.th14 (FINSEQ_3.del_isFinSequence hpx.1) (FINSEQ_1.concat_isFinSequence (FINSEQ_3.del_isFinSequence hp.1) hsx.1)
            (hld1.trans hld2.symm) fun i hiN h1i hile => ?_
          rw [hld1] at hile
          have hi : i ∈ FINSEQ_1.Seg (FINSEQ_1.len p) := (FINSEQ_1.def1 _ _).mpr ⟨hiN, h1i, hile⟩
          by_cases hia : i <ᵉ a
          · have hi_del_p : i ∈ RELAT_1.dom (FINSEQ_3.Del p a) := by
              rw [← FINSEQ_1.def3 (FINSEQ_3.del_isFinSequence hp.1)]
              have hlen_dp := hd2.1
              have hi_le_dp : i ≤ᵉ FINSEQ_1.len (FINSEQ_3.Del p a) := by
                have h1 := add_one_le_of_lt hiN ha hia
                have h2 := XXREAL_0.th2 (nat_isExtReal (NAT_1.add_isNatural hiN one_nat)) (nat_isExtReal ha) (nat_isExtReal (FINSEQ_1.len_isNatural hp.1)) h1 ha_le_p
                rw [← hlen_dp] at h2
                exact (XREAL_1.th6 (nat_isReal hiN) (nat_isReal (FINSEQ_1.len_isNatural (FINSEQ_3.del_isFinSequence hp.1))) one_isReal).mpr h2
              exact (FINSEQ_1.def1 _ _).mpr ⟨hiN, h1i, hi_le_dp⟩
            have hi_p : i ∈ RELAT_1.dom p := by rw [← FINSEQ_1.def3 hp.1]; exact hi
            rw [(hd1.2 i hiN).1 hia, (FINSEQ_1.def7 (FINSEQ_3.del_isFinSequence hp.1) hsx.1).2.1 i hi_del_p,
                (hd2.2 i hiN).1 hia, (FINSEQ_1.def7 hp.1 hsx.1).2.1 i hi_p]
          · have hai : a ≤ᵉ i := by
              by_cases heq : i = a
              · rw [heq]; exact XXREAL_0.le_refl (nat_isExtReal ha)
              · exact (XXREAL_0.le_connected (nat_isExtReal hiN) (nat_isExtReal ha)).resolve_left fun h => hia ⟨h, heq⟩
            rw [(hd1.2 i hiN).2 hai]
            by_cases hi_last : i = FINSEQ_1.len p
            · subst hi_last
              have h1s : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq x) := by
                rw [← FINSEQ_1.def3 hsx.1, FINSEQ_1.len_singletonSeq x]
                exact (FINSEQ_1.def1 _ _).mpr ⟨one_nat, XXREAL_0.le_refl (nat_isExtReal one_nat), XXREAL_0.le_refl (nat_isExtReal one_nat)⟩
              rw [(FINSEQ_1.def7 hp.1 hsx.1).2.2 FUNCT_3.one h1s]
              have hr := (FINSEQ_1.def7 (FINSEQ_3.del_isFinSequence (p := p) (i := a) hp.1) hsx.1).2.2 FUNCT_3.one h1s
              rw [hd2.1] at hr; exact hr.symm
            · have hi_lt_p : i <ᵉ FINSEQ_1.len p := ⟨hile, hi_last⟩
              have hi1_le : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len p := add_one_le_of_lt hiN (FINSEQ_1.len_isNatural hp.1) hi_lt_p
              have hi_le_dp : i ≤ᵉ FINSEQ_1.len (FINSEQ_3.Del p a) := by
                have h := hi1_le; rw [← hd2.1] at h
                exact (XREAL_1.th6 (nat_isReal hiN) (nat_isReal (FINSEQ_1.len_isNatural (FINSEQ_3.del_isFinSequence hp.1))) one_isReal).mpr h
              have hi_del_p : i ∈ RELAT_1.dom (FINSEQ_3.Del p a) := by
                rw [← FINSEQ_1.def3 (FINSEQ_3.del_isFinSequence hp.1)]; exact (FINSEQ_1.def1 _ _).mpr ⟨hiN, h1i, hi_le_dp⟩
              have hi1_p : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := by
                rw [← FINSEQ_1.def3 hp.1]
                exact (FINSEQ_1.def1 _ _).mpr ⟨NAT_1.add_isNatural hiN one_nat,
                  XXREAL_0.th2 (nat_isExtReal one_nat) (nat_isExtReal hiN) (nat_isExtReal (NAT_1.add_isNatural hiN one_nat)) h1i (NAT_1.th11 hiN one_nat),
                  hi1_le⟩
              rw [(FINSEQ_1.def7 hp.1 hsx.1).2.1 _ hi1_p,
                  (FINSEQ_1.def7 (FINSEQ_3.del_isFinSequence hp.1) hsx.1).2.1 i hi_del_p,
                  (hd2.2 i hiN).2 hai]
        rw [hdel_eq, hdel_p]
        exact FINSEQ_1.th32 hf1.1 hf2.1 hsx.1) hf
  exact hmain a ha had

/-- `WSIERP_1:20`: `a ∈ dom ft → Sum Del(ft, a) + ft.a = Sum ft` (for `ft : FinSequence of REAL`). -/
theorem th20 {ft a : TarskiSet.{u}}
    (hft : FINSEQ_1.isFinSequenceOf NUMBERS.REAL ft)
    (ha : ORDINAL1.isNatural a) (had : a ∈ RELAT_1.dom ft) :
    RVSUM_1.Sum (FINSEQ_3.Del ft a) +ᶜ FUNCT_1.apply ft a = RVSUM_1.Sum ft := by
  obtain ⟨f1, f2, hf1, hf2, hft_eq, hdel_eq⟩ := split_at_Del hft ha had
  have hra : XREAL_0.isReal (FUNCT_1.apply ft a) :=
    (XREAL_0.def1 _).mpr (hft.2 _ ((FUNCT_1.def3 hft.1.1.2).mpr ⟨a, had, rfl⟩))
  have h1 := RVSUM_1.th75 hf1 hf2
  have h2 : RVSUM_1.Sum ft = (RVSUM_1.Sum f1 +ᶜ FUNCT_1.apply ft a) +ᶜ RVSUM_1.Sum f2 := by
    have h := congrArg RVSUM_1.Sum hft_eq
    rw [RVSUM_1.th75 (concat_isFinSequenceOf hf1 (FINSEQ_1.th74 ((XREAL_0.def1 _).mp hra))) hf2,
        RVSUM_1.th74 hf1 hra] at h
    exact h
  rw [hdel_eq, h1, h2]
  have hs1 := real_isComplex (RVSUM_1.Sum_isReal hf1)
  have hs2 := real_isComplex (RVSUM_1.Sum_isReal hf2)
  have hraC := real_isComplex hra
  rw [← XCMPLX_1.th1 hs1 hs2 hraC, XCMPLX_0.add_comm hs2 hraC, XCMPLX_1.th1 hs1 hraC hs2]

/-- `WSIERP_1:21`: `a ∈ dom fp → Product(fp) / fp.a ∈ NAT` (for `fp : FinSequence of NAT`, `fp.a ≠ 0` or `0 / 0 = 0`). -/
theorem th21 {fp a : TarskiSet.{u}}
    (hfp : FINSEQ_1.isFinSequenceOf NUMBERS.NAT fp)
    (ha : ORDINAL1.isNatural a) (had : a ∈ RELAT_1.dom fp) :
    RVSUM_1.Product fp /ᶜ FUNCT_1.apply fp a ∈ NUMBERS.NAT := by
  have hSub : NUMBERS.NAT ⊆ NUMBERS.COMPLEX := fun z hz =>
    NUMBERS.th11 z (NUMBERS.th12 z (NUMBERS.th14 z (NUMBERS.th17 z hz)))
  by_cases h0 : FUNCT_1.apply fp a = ∅
  · rw [h0, XCMPLX_1.th49 (nat_isComplex (Product_nat_isNatural hfp))]; exact nat_mem_NAT zero_nat
  · obtain ⟨f1, f2, hf1, hf2, hfp_eq, _⟩ := split_at_Del hfp ha had
    have hfa_nat : ORDINAL1.isNatural (FUNCT_1.apply fp a) :=
      mem_NAT_nat (hfp.2 _ ((FUNCT_1.def3 hfp.1.1.2).mpr ⟨a, had, rfl⟩))
    have hprod : RVSUM_1.Product fp = (RVSUM_1.Product f1 *ᶜ RVSUM_1.Product f2) *ᶜ FUNCT_1.apply fp a := by
      have hp1 := nat_isComplex (Product_nat_isNatural hf1)
      have hp2 := nat_isComplex (Product_nat_isNatural hf2)
      have hfaC := nat_isComplex hfa_nat
      have heq : RVSUM_1.Product fp = (RVSUM_1.Product f1 *ᶜ FUNCT_1.apply fp a) *ᶜ RVSUM_1.Product f2 := by
        have h := congrArg RVSUM_1.Product hfp_eq
        rw [RVSUM_1.th97 (isFinSeqOf_subset hSub (concat_isFinSequenceOf hf1 (FINSEQ_1.th74 (nat_mem_NAT hfa_nat))))
              (isFinSeqOf_subset hSub hf2),
            RVSUM_1.th96 (isFinSeqOf_subset hSub hf1) hfaC] at h
        exact h
      rw [heq, ← XCMPLX_1.th4 hp1 hfaC hp2, XCMPLX_0.mul_comm hfaC hp2, XCMPLX_1.th4 hp1 hp2 hfaC]
    rw [hprod, ← XCMPLX_1.th89 (nat_isComplex (NAT_1.mul_isNatural (Product_nat_isNatural hf1) (Product_nat_isNatural hf2)))
          (nat_isComplex hfa_nat) h0]
    exact nat_mem_NAT (NAT_1.mul_isNatural (Product_nat_isNatural hf1) (Product_nat_isNatural hf2))


/-! ## Section 3: Rationals, Powers, and Divisibility (`Th22`–`Th26`) -/

/-- `WSIERP_1:22` (`Th22`): `numerator(q), denominator(q) are_relative_prime`. -/
theorem th22 {q : TarskiSet.{u}} (hq : RAT_1.isRational q) :
    INT_2.are_relative_prime (RAT_1.numerator q) (RAT_1.denominator q) := by
  have hkI : INT_1.isInteger (RAT_1.numerator q) := RAT_1.numerator_isInteger hq
  have hhN : ORDINAL1.isNatural (RAT_1.denominator q) := mem_NAT_nat (RAT_1.denominator_mem_NAT q)
  have hhI : INT_1.isInteger (RAT_1.denominator q) := nat_isInt hhN
  have hh0 : RAT_1.denominator q ≠ ∅ := (RAT_1.th10 hq).2.symm
  have haN : ORDINAL1.isNatural (INT_2.gcd (RAT_1.numerator q) (RAT_1.denominator q)) :=
    mem_NAT_nat (INT_2.th20 _ _)
  have haI : INT_1.isInteger (INT_2.gcd (RAT_1.numerator q) (RAT_1.denominator q)) := nat_isInt haN
  have ha0 : INT_2.gcd (RAT_1.numerator q) (RAT_1.denominator q) ≠ ∅ := fun h0 =>
    hh0 ((INT_2.th5 hkI hhI).mpr h0).2
  have hdiv_k := INT_2.th21 hkI hhI
  have hdiv_h : INT_1.divides (INT_2.gcd (RAT_1.numerator q) (RAT_1.denominator q)) (RAT_1.denominator q) := by
    rw [INT_2.gcd_comm hkI hhI]; exact INT_2.th21 hhI hkI
  obtain ⟨m, hmI, hkm⟩ := (INT_1.def3 _ _).mp hdiv_k
  obtain ⟨b, hbN, hhb⟩ := (NAT_D.def3 haN hhN).mp hdiv_h
  have hb0 : b ≠ ∅ := fun h0 => hh0 (by rw [hhb, h0, mul_zero_r (nat_isComplex haN)])
  have hbq_eq : b *ᶜ q = m := by
    have h1 : INT_2.gcd (RAT_1.numerator q) (RAT_1.denominator q) *ᶜ (b *ᶜ q) =
        INT_2.gcd (RAT_1.numerator q) (RAT_1.denominator q) *ᶜ m :=
      (XCMPLX_1.th4 (nat_isComplex haN) (nat_isComplex hbN) (real_isComplex (rat_isReal hq))).trans
        ((congrArg (fun z => z *ᶜ q) hhb.symm).trans ((RAT_1.def4 q).symm.trans hkm))
    exact mul_cancel_l (nat_isComplex haN) (XCMPLX_0.mul_isComplex (nat_isComplex hbN) (real_isComplex (rat_isReal hq)))
      (int_isComplex hmI) ha0 h1
  have hden_le_b : RAT_1.denominator q ≤ᵉ b := by
    have hq_div : q = m /ᶜ b := by
      rw [← hbq_eq, XCMPLX_0.mul_comm (nat_isComplex hbN) (real_isComplex (rat_isReal hq)),
          ← XCMPLX_1.th89 (real_isComplex (rat_isReal hq)) (nat_isComplex hbN) hb0]
    exact (RAT_1.def3_spec hq).2.2 m b hmI (nat_mem_NAT hbN) hb0 hq_div
  have hb_le_den : b ≤ᵉ RAT_1.denominator q := by
    rw [hhb]
    have ha1 : FUNCT_3.one ≤ᵉ INT_2.gcd (RAT_1.numerator q) (RAT_1.denominator q) :=
      nat_ge_one_of_pos haN ⟨NAT_1.th2 haN, fun h => ha0 h.symm⟩
    have hmul := XREAL_1.th64 one_isReal (nat_isReal haN) (nat_isReal hbN) ha1 (NAT_1.th2 hbN)
    rw [XCMPLX_0.mul_comm (real_isComplex one_isReal) (nat_isComplex hbN),
        mul_one_r (nat_isComplex hbN)] at hmul
    exact hmul
  have hb_eq_den : b = RAT_1.denominator q := le_antisymm (nat_isReal hbN) (nat_isReal hhN) hb_le_den hden_le_b
  have ha1 : INT_2.gcd (RAT_1.numerator q) (RAT_1.denominator q) = FUNCT_3.one := by
    have h := hhb
    rw [hb_eq_den] at h
    have h' : RAT_1.denominator q *ᶜ FUNCT_3.one = RAT_1.denominator q *ᶜ INT_2.gcd (RAT_1.numerator q) (RAT_1.denominator q) := by
      rw [mul_one_r (nat_isComplex hhN), XCMPLX_0.mul_comm (nat_isComplex hhN) (nat_isComplex haN)]; exact h
    exact (mul_cancel_l (nat_isComplex hhN) (real_isComplex one_isReal) (nat_isComplex haN) hh0 h').symm
  exact (INT_2.def3 _ _).mpr ha1

/-- `WSIERP_1:23`: `q = k / a ∧ a ≠ 0 ∧ k, a are_relative_prime → k = numerator(q) ∧ a = denominator(q)`. -/
theorem th23 {q k a : TarskiSet.{u}}
    (hq : RAT_1.isRational q) (hk : INT_1.isInteger k) (ha : ORDINAL1.isNatural a)
    (heq : q = k /ᶜ a) (ha0 : a ≠ ∅) (hrp : INT_2.are_relative_prime k a) :
    k = RAT_1.numerator q ∧ a = RAT_1.denominator q := by
  have hhN : ORDINAL1.isNatural (RAT_1.denominator q) := mem_NAT_nat (RAT_1.denominator_mem_NAT q)
  have hh0 : RAT_1.denominator q ≠ ∅ := (RAT_1.th10 hq).2.symm
  have ha_q : a *ᶜ q = k := by
    rw [heq, XCMPLX_0.mul_comm (nat_isComplex ha) (XCMPLX_0.div_isComplex (int_isComplex hk) (nat_isComplex ha)),
        XCMPLX_1.th87 (int_isComplex hk) (nat_isComplex ha) ha0]
  have hden_le_a : RAT_1.denominator q ≤ᵉ a :=
    (RAT_1.def3_spec hq).2.2 k a hk (nat_mem_NAT ha) ha0 heq
  have hcross : RAT_1.numerator q *ᶜ a = k *ᶜ RAT_1.denominator q := by
    have h1 := RAT_1.def4 q
    have h2 : (RAT_1.denominator q *ᶜ q) *ᶜ a = (a *ᶜ q) *ᶜ RAT_1.denominator q := by
      rw [← XCMPLX_1.th4 (nat_isComplex hhN) (real_isComplex (rat_isReal hq)) (nat_isComplex ha),
          XCMPLX_0.mul_comm (real_isComplex (rat_isReal hq)) (nat_isComplex ha),
          XCMPLX_1.th4 (nat_isComplex hhN) (nat_isComplex ha) (real_isComplex (rat_isReal hq)),
          XCMPLX_0.mul_comm (nat_isComplex hhN) (nat_isComplex ha),
          ← XCMPLX_1.th4 (nat_isComplex ha) (nat_isComplex hhN) (real_isComplex (rat_isReal hq)),
          XCMPLX_0.mul_comm (nat_isComplex hhN) (real_isComplex (rat_isReal hq)),
          XCMPLX_1.th4 (nat_isComplex ha) (real_isComplex (rat_isReal hq)) (nat_isComplex hhN)]
    rw [← h1, ha_q] at h2; exact h2
  -- Show a divides denominator q (using coprimality of k and a)
  have hdiv : INT_1.divides a (RAT_1.denominator q) := by
    have hd1 : INT_1.divides a (k *ᶜ RAT_1.denominator q) :=
      (INT_1.def3 _ _).mpr ⟨RAT_1.numerator q, RAT_1.numerator_isInteger hq,
        hcross.symm.trans (XCMPLX_0.mul_comm (int_isComplex (RAT_1.numerator_isInteger hq)) (nat_isComplex ha))⟩
    exact INT_2.th25 hk (nat_isInt hhN) (nat_isInt ha) hd1 hrp
  have ha_le_den : a ≤ᵉ RAT_1.denominator q := NAT_D.th7 ha hhN (RAT_1.th10 hq) hdiv
  have ha_eq : a = RAT_1.denominator q := le_antisymm (nat_isReal ha) (nat_isReal hhN) ha_le_den hden_le_a
  refine ⟨?_, ha_eq⟩
  rw [← ha_q, ha_eq, RAT_1.def4 q]

/-- `WSIERP_1:24` (`Th24`): `(∃ q : Rational, a = q|^b) → ∃ k : Integer, a = k|^b`. -/
theorem th24 {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (hex : ∃ q, RAT_1.isRational q ∧ a = NEWTON.pow q b) :
    ∃ k, INT_1.isInteger k ∧ a = NEWTON.pow k b := by
  obtain ⟨q, hq, haq⟩ := hex
  by_cases hb0 : b = ∅
  · refine ⟨FUNCT_3.one, nat_isInt one_nat, ?_⟩
    rw [haq, hb0, NEWTON.th4, NEWTON.th4]
  · have hnumI := RAT_1.numerator_isInteger hq
    have hdenN := mem_NAT_nat (RAT_1.denominator_mem_NAT q)
    have hden0 : RAT_1.denominator q ≠ ∅ := (RAT_1.th10 hq).2.symm
    have hpow_den_ne : NEWTON.pow (RAT_1.denominator q) b ≠ ∅ :=
      (pow_pos (nat_isReal hdenN) (RAT_1.th10 hq) hb).2.symm
    have ha_div : a = NEWTON.pow (RAT_1.numerator q) b /ᶜ NEWTON.pow (RAT_1.denominator q) b :=
      haq.trans ((congrArg (fun z => NEWTON.pow z b) (RAT_1.th15 hq).1).trans
        (PREPOWER.th8 (nat_isReal hdenN) (int_isReal hnumI) hb))
    have hdiv : INT_1.divides (NEWTON.pow (RAT_1.denominator q) b) (NEWTON.pow (RAT_1.numerator q) b) :=
      (th17 (nat_isInt (nat_pow_isNatural hdenN hb)) (pow_isInteger hnumI hb) hpow_den_ne).mpr
        (ha_div ▸ nat_isInt ha)
    have hrp : INT_2.are_relative_prime (NEWTON.pow (RAT_1.numerator q) b) (NEWTON.pow (RAT_1.denominator q) b) :=
      th11 hnumI (nat_isInt hdenN) hb hb (th22 hq)
    have hgcd_eq : INT_2.gcd (NEWTON.pow (RAT_1.denominator q) b) (NEWTON.pow (RAT_1.numerator q) b) =
        NEWTON.pow (RAT_1.denominator q) b := by
      have hd := INT_2.def2 (nat_isInt (nat_pow_isNatural hdenN hb)) (pow_isInteger hnumI hb)
      have h1 : INT_1.divides (NEWTON.pow (RAT_1.denominator q) b)
          (INT_2.gcd (NEWTON.pow (RAT_1.denominator q) b) (NEWTON.pow (RAT_1.numerator q) b)) :=
        hd.2.2 _ (nat_isInt (nat_pow_isNatural hdenN hb))
          ((INT_1.def3 _ _).mpr ⟨FUNCT_3.one, nat_isInt one_nat, (mul_one_r (nat_isComplex (nat_pow_isNatural hdenN hb))).symm⟩) hdiv
      have h2 := hd.1
      have hgN := mem_NAT_nat (INT_2.th20 (NEWTON.pow (RAT_1.denominator q) b) (NEWTON.pow (RAT_1.numerator q) b))
      have hg_pos : (∅ : TarskiSet.{u}) <ᵉ INT_2.gcd (NEWTON.pow (RAT_1.denominator q) b) (NEWTON.pow (RAT_1.numerator q) b) :=
        ⟨NAT_1.th2 hgN, fun h0 => hpow_den_ne ((INT_2.th5 (nat_isInt (nat_pow_isNatural hdenN hb)) (pow_isInteger hnumI hb)).mpr h0.symm).1⟩
      exact le_antisymm (nat_isReal hgN) (nat_isReal (nat_pow_isNatural hdenN hb))
        (NAT_D.th7 hgN (nat_pow_isNatural hdenN hb) (pow_pos (nat_isReal hdenN) (RAT_1.th10 hq) hb) h2)
        (NAT_D.th7 (nat_pow_isNatural hdenN hb) hgN hg_pos h1)
    have hpow_den_1 : NEWTON.pow (RAT_1.denominator q) b = FUNCT_3.one := by
      rw [← hgcd_eq, INT_2.gcd_comm (nat_isInt (nat_pow_isNatural hdenN hb)) (pow_isInteger hnumI hb)]
      exact (INT_2.def3 _ _).mp hrp
    have hden_1 : RAT_1.denominator q = FUNCT_3.one :=
      th3 (nat_isReal hdenN) one_isReal hb (NAT_1.th2 hdenN) zero_lt_one.1
        ⟨NAT_1.th2 hb, fun h => hb0 h.symm⟩ (hpow_den_1.trans (NEWTON.th10 hb).symm)
    refine ⟨RAT_1.numerator q, hnumI, ?_⟩
    rw [ha_div, hpow_den_1, div_one_r (int_isComplex (pow_isInteger hnumI hb))]

/-- `WSIERP_1:25` (`Th25`): `(∃ q : Rational, a = q|^d) → ∃ b : Nat, a = b|^d`. -/
theorem th25 {a d : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hd : ORDINAL1.isNatural d)
    (hex : ∃ q, RAT_1.isRational q ∧ a = NEWTON.pow q d) :
    ∃ b, ORDINAL1.isNatural b ∧ a = NEWTON.pow b d := by
  obtain ⟨k, hk, hak⟩ := th24 ha hd hex
  rcases XXREAL_0.le_connected (real_isExtReal zero_isReal) (int_isExtReal hk) with hge | hle
  · exact ⟨k, mem_NAT_nat (INT_1.th3 hk hge), hak⟩
  · have hnk_nat : ORDINAL1.isNatural (-ᶜ k) := by
      have hge' : (∅ : TarskiSet.{u}) ≤ᵉ -ᶜ k := by
        have h6 := (XREAL_1.th6 (int_isReal hk) zero_isReal (XREAL_0.neg_isReal (int_isReal hk))).mp hle
        rw [← XCMPLX_0.def8, XCMPLX_1.th14 (int_isComplex hk),
            XCMPLX_0.add_comm (real_isComplex zero_isReal) (XCMPLX_0.neg_isComplex (int_isComplex hk)),
            add_zero_r (XCMPLX_0.neg_isComplex (int_isComplex hk))] at h6
        exact h6
      exact mem_NAT_nat (INT_1.th3 (neg_isInt hk) hge')
    by_cases hk0 : k = ∅
    · exact ⟨∅, zero_nat, hk0 ▸ hak⟩
    · have hnk_pos : (∅ : TarskiSet.{u}) <ᵉ -ᶜ k := by
        refine ⟨NAT_1.th2 hnk_nat, fun h0 => hk0 ?_⟩
        have h := congrArg XCMPLX_0.neg h0
        rw [neg_neg (int_isComplex hk), neg_zero_eq] at h
        exact h.symm
      -- k < 0, and k|^d = a ≥ 0, so d must be even (or k|^d = (-k)|^d)!
      have hd_div2 : INT_1.intMod d XCMPLX_1.two = ∅ ∨ INT_1.intMod d XCMPLX_1.two = FUNCT_3.one := by
        have hmN : ORDINAL1.isNatural (INT_1.intMod d XCMPLX_1.two) :=
          mem_NAT_nat (INT_1.th3 (INT_1.intMod_isInteger (nat_isInt hd) (nat_isInt two_nat))
            (NEWTON.th64 (nat_isInt hd) (nat_isInt two_nat) (NAT_1.th2 two_nat)))
        have hlt2 : INT_1.intMod d XCMPLX_1.two <ᵉ XCMPLX_1.two :=
          NEWTON.th65 (nat_isInt hd) (nat_isInt two_nat)
            ⟨NAT_1.th2 two_nat, fun h => zero_lt_one.2 (le_antisymm zero_isReal one_isReal zero_lt_one.1 (h ▸ (two_eq_add.symm ▸ NAT_1.th11 one_nat one_nat)))⟩
        have hle1 : INT_1.intMod d XCMPLX_1.two ≤ᵉ FUNCT_3.one :=
          (NAT_1.th13 hmN one_nat).mp (two_eq_add ▸ hlt2)
        rcases NAT_1.th6 hmN with h0 | ⟨r, hr, hr_eq⟩
        · exact Or.inl h0
        · right
          have hr0 : r = ∅ := by
            have h1 : r +ᶜ FUNCT_3.one ≤ᵉ FUNCT_3.one := hr_eq ▸ hle1
            have h2 := (XREAL_1.th6 (nat_isReal hr) zero_isReal one_isReal).mpr (by
              rw [XCMPLX_0.add_comm (real_isComplex zero_isReal) (real_isComplex one_isReal),
                  add_zero_r (real_isComplex one_isReal)]; exact h1)
            exact le_antisymm (nat_isReal hr) zero_isReal h2 (NAT_1.th2 hr)
          rw [hr_eq, hr0, XCMPLX_0.add_comm (real_isComplex zero_isReal) (real_isComplex one_isReal),
              add_zero_r (real_isComplex one_isReal)]
      have h2ne : (XCMPLX_1.two : TarskiSet.{u}) ≠ ∅ := fun h =>
        zero_lt_one.2 (le_antisymm zero_isReal one_isReal zero_lt_one.1 (h ▸ (two_eq_add.symm ▸ NAT_1.th11 one_nat one_nat)))
      have hqN : ORDINAL1.isNatural (INT_1.intDiv d XCMPLX_1.two) := by
        have hge : (∅ : TarskiSet.{u}) ≤ᵉ d /ᶜ XCMPLX_1.two :=
          XREAL_1.th136 (nat_isReal hd) two_isReal (NAT_1.th2 hd) (NAT_1.th2 two_nat)
        have hfl := (INT_1.def6 (XREAL_0.div_isReal (nat_isReal hd) two_isReal)
          (INT_1.intDiv_isInteger d XCMPLX_1.two)).mp rfl
        have hneg1 : -ᶜ (FUNCT_3.one : TarskiSet.{u}) <ᵉ INT_1.intDiv d XCMPLX_1.two := by
          have h1 : (∅ : TarskiSet.{u}) -ᶜ FUNCT_3.one ≤ᵉ (d /ᶜ XCMPLX_1.two) -ᶜ FUNCT_3.one :=
            (XREAL_1.th9 zero_isReal (XREAL_0.div_isReal (nat_isReal hd) two_isReal) one_isReal).mp hge
          rw [XCMPLX_1.th149 (real_isComplex one_isReal)] at h1
          exact lt_of_le_of_lt (XREAL_0.neg_isReal one_isReal)
            (XREAL_0.sub_isReal (XREAL_0.div_isReal (nat_isReal hd) two_isReal) one_isReal)
            (int_isReal (INT_1.intDiv_isInteger d XCMPLX_1.two)) h1 hfl.2
        have hge0 : (∅ : TarskiSet.{u}) ≤ᵉ INT_1.intDiv d XCMPLX_1.two := by
          have h := INT_1.th7 (neg_isInt (nat_isInt one_nat)) (INT_1.intDiv_isInteger d XCMPLX_1.two) hneg1
          rw [XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (real_isComplex one_isReal)) (real_isComplex one_isReal),
              ← XCMPLX_0.def8, XCMPLX_1.th14 (real_isComplex one_isReal)] at h
          exact h
        exact mem_NAT_nat (INT_1.th3 (INT_1.intDiv_isInteger d XCMPLX_1.two) hge0)
      have hdiv_eq := NEWTON.th66 (nat_isInt hd) (nat_isInt two_nat) h2ne
      rcases hd_div2 with hm0 | hm1
      · refine ⟨-ᶜ k, hnk_nat, ?_⟩
        rw [hm0, add_zero_r (nat_isComplex (NAT_1.mul_isNatural hqN two_nat)),
            XCMPLX_0.mul_comm (nat_isComplex hqN) (nat_isComplex two_nat)] at hdiv_eq
        rw [hak, hdiv_eq, (th2 (int_isReal hk) hqN).1]
      · exfalso
        rw [hm1, XCMPLX_0.mul_comm (nat_isComplex hqN) (nat_isComplex two_nat)] at hdiv_eq
        have hneg_pow : NEWTON.pow k d = -ᶜ (NEWTON.pow (-ᶜ k) d) := by
          have h2 := (th2 (int_isReal (neg_isInt hk)) hqN).2
          rw [neg_neg (int_isComplex hk), ← hdiv_eq] at h2
          exact h2
        have hpos : (∅ : TarskiSet.{u}) <ᵉ NEWTON.pow (-ᶜ k) d :=
          pow_pos (nat_isReal hnk_nat) hnk_pos hd
        have hlt0 : NEWTON.pow k d <ᵉ (∅ : TarskiSet.{u}) := by
          rw [hneg_pow]
          have h6 := (XREAL_1.th6 (XREAL_0.neg_isReal (nat_isReal (nat_pow_isNatural hnk_nat hd))) zero_isReal (nat_isReal (nat_pow_isNatural hnk_nat hd))).mpr
            (by rw [XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (nat_isComplex (nat_pow_isNatural hnk_nat hd))) (nat_isComplex (nat_pow_isNatural hnk_nat hd)),
                    ← XCMPLX_0.def8, XCMPLX_1.th14 (nat_isComplex (nat_pow_isNatural hnk_nat hd)),
                    XCMPLX_0.add_comm (real_isComplex zero_isReal) (nat_isComplex (nat_pow_isNatural hnk_nat hd)),
                    add_zero_r (nat_isComplex (nat_pow_isNatural hnk_nat hd))]; exact hpos.1)
          refine ⟨h6, fun heq => hpos.2 ?_⟩
          have h := congrArg XCMPLX_0.neg heq
          rw [neg_neg (nat_isComplex (nat_pow_isNatural hnk_nat hd)), neg_zero_eq] at h
          exact h.symm
        rw [← hak] at hlt0
        exact hlt0.2 (le_antisymm (nat_isReal ha) zero_isReal hlt0.1 (NAT_1.th2 ha))

/-- `WSIERP_1:26`: `e > 0 ∧ a|^e divides b|^e → a divides b`. -/
theorem th26 {a b e : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (he : ORDINAL1.isNatural e)
    (he0 : (∅ : TarskiSet.{u}) <ᵉ e)
    (hdiv : INT_1.divides (NEWTON.pow a e) (NEWTON.pow b e)) :
    INT_1.divides a b := by
  by_cases ha0 : a = ∅
  · subst ha0
    have h0e : NEWTON.pow (∅ : TarskiSet.{u}) e = ∅ := NEWTON.th11 he (nat_ge_one_of_pos he he0)
    rw [h0e] at hdiv
    obtain ⟨m, hm, hbm⟩ := (INT_1.def3 _ _).mp hdiv
    rw [XCMPLX_0.mul_comm (nat_isComplex zero_nat) (int_isComplex hm),
        mul_zero_r (int_isComplex hm)] at hbm
    have hb0 : b = ∅ := Classical.byContradiction fun hbne =>
      (pow_pos (nat_isReal hb) ⟨NAT_1.th2 hb, fun h => hbne h.symm⟩ he).2 hbm.symm
    rw [hb0]; exact (INT_2.th12 (nat_isInt zero_nat)).1
  · obtain ⟨f, hfN, hf_eq⟩ := (NAT_D.def3 (nat_pow_isNatural ha he) (nat_pow_isNatural hb he)).mp hdiv
    have hq_rat : RAT_1.isRational (b /ᶜ a) := RAT_1.th3 (nat_isInt hb) (nat_isInt ha)
    have hf_pow : f = NEWTON.pow (b /ᶜ a) e := by
      rw [PREPOWER.th8 (nat_isReal ha) (nat_isReal hb) he, hf_eq,
          XCMPLX_0.mul_comm (nat_isComplex (nat_pow_isNatural ha he)) (nat_isComplex hfN),
          ← XCMPLX_1.th89 (nat_isComplex hfN) (nat_isComplex (nat_pow_isNatural ha he))
            (pow_pos (nat_isReal ha) ⟨NAT_1.th2 ha, fun h => ha0 h.symm⟩ he).2.symm]
    obtain ⟨g, hgN, hfg⟩ := th25 hfN he ⟨b /ᶜ a, hq_rat, hf_pow⟩
    have hq_eq : b /ᶜ a = g :=
      th3 (rat_isReal hq_rat) (nat_isReal hgN) he
        (XREAL_1.th136 (nat_isReal hb) (nat_isReal ha) (NAT_1.th2 hb) (NAT_1.th2 ha))
        (NAT_1.th2 hgN) he0 (hf_pow.symm.trans hfg)
    exact (th17 (nat_isInt ha) (nat_isInt hb) ha0).mpr (hq_eq.symm ▸ nat_isInt hgN)

/-! ## Section 4: Bézout's Identity and Linear Diophantine Equations (`Th27`–`Th35`) -/

/-- `WSIERP_1:27` (`Th27`): Bézout's identity for naturals: `∃ m n ∈ INT, a gcd b = a*m + b*n`. -/
theorem th27 {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    ∃ m n, INT_1.isInteger m ∧ INT_1.isInteger n ∧
      INT_2.gcd a b = a *ᶜ m +ᶜ b *ᶜ n := by
  -- Strong induction on b via NAT_1.sch_CompInd!
  suffices hmain : ∀ b, ORDINAL1.isNatural b → ∀ a, ORDINAL1.isNatural a →
      ∃ m n, INT_1.isInteger m ∧ INT_1.isInteger n ∧ INT_2.gcd a b = a *ᶜ m +ᶜ b *ᶜ n from
    hmain b hb a ha
  refine NAT_1.sch_CompInd (fun b => ∀ a, ORDINAL1.isNatural a →
      ∃ m n, INT_1.isInteger m ∧ INT_1.isInteger n ∧ INT_2.gcd a b = a *ᶜ m +ᶜ b *ᶜ n) ?_
  intro b hb ih a ha
  by_cases hb0 : b = ∅
  · subst hb0
    refine ⟨FUNCT_3.one, ∅, nat_isInt one_nat, nat_isInt zero_nat, ?_⟩
    rw [NEWTON.th52 ha, mul_one_r (nat_isComplex ha),
        mul_zero_r (nat_isComplex zero_nat), add_zero_r (nat_isComplex ha)]
  · have hb_pos : (∅ : TarskiSet.{u}) <ᵉ b := ⟨NAT_1.th2 hb, fun h => hb0 h.symm⟩
    let r := INT_1.intMod a b
    let q := INT_1.intDiv a b
    have hrN : ORDINAL1.isNatural r :=
      mem_NAT_nat (INT_1.th3 (INT_1.intMod_isInteger (nat_isInt ha) (nat_isInt hb))
        (NEWTON.th64 (nat_isInt ha) (nat_isInt hb) (NAT_1.th2 hb)))
    have hqI : INT_1.isInteger q := INT_1.intDiv_isInteger a b
    have hr_lt : r <ᵉ b := NEWTON.th65 (nat_isInt ha) (nat_isInt hb) hb_pos
    have hdiv_eq : a = q *ᶜ b +ᶜ r := NEWTON.th66 (nat_isInt ha) (nat_isInt hb) hb0
    have hgcd_eq : INT_2.gcd a b = INT_2.gcd b r := by
      have d1 := INT_2.def2 (nat_isInt ha) (nat_isInt hb)
      have d2 := INT_2.def2 (nat_isInt hb) (nat_isInt hrN)
      have hg1N := mem_NAT_nat (INT_2.th20 a b)
      have hg2N := mem_NAT_nat (INT_2.th20 b r)
      have h12 : INT_1.divides (INT_2.gcd a b) (INT_2.gcd b r) := by
        refine d2.2.2 _ (nat_isInt hg1N) d1.2.1 ?_
        have hr_sub : r = a +ᶜ b *ᶜ (-ᶜ q) := by
          have h := congrArg (fun z => z -ᶜ (q *ᶜ b)) hdiv_eq
          rw [XCMPLX_0.add_comm (int_isComplex (mul_isInt hqI (nat_isInt hb))) (nat_isComplex hrN),
              ← XCMPLX_1.th26 (nat_isComplex hrN) (int_isComplex (mul_isInt hqI (nat_isInt hb)))] at h
          have hneg : -ᶜ (q *ᶜ b) = b *ᶜ (-ᶜ q) := by
            rw [XCMPLX_0.mul_comm (nat_isComplex hb) (XCMPLX_0.neg_isComplex (int_isComplex hqI)),
                XCMPLX_1.th174 (int_isComplex hqI) (nat_isComplex hb)]
          rw [← h, XCMPLX_0.def8, hneg]
        rw [hr_sub]
        exact th4 (nat_isInt hg1N) (nat_isInt ha) (mul_isInt (nat_isInt hb) (neg_isInt hqI))
          d1.1 (INT_2.th2 (nat_isInt hg1N) (nat_isInt hb) (neg_isInt hqI) d1.2.1)
      have h21 : INT_1.divides (INT_2.gcd b r) (INT_2.gcd a b) := by
        refine d1.2.2 _ (nat_isInt hg2N) ?_ d2.1
        rw [hdiv_eq, XCMPLX_0.mul_comm (int_isComplex hqI) (nat_isComplex hb)]
        exact th4 (nat_isInt hg2N) (mul_isInt (nat_isInt hb) hqI) (nat_isInt hrN)
          (INT_2.th2 (nat_isInt hg2N) (nat_isInt hb) hqI d2.1) d2.2.1
      have hg1_pos : (∅ : TarskiSet.{u}) <ᵉ INT_2.gcd a b :=
        ⟨NAT_1.th2 hg1N, fun h0 => hb0 ((INT_2.th5 (nat_isInt ha) (nat_isInt hb)).mpr h0.symm).2⟩
      have hg2_pos : (∅ : TarskiSet.{u}) <ᵉ INT_2.gcd b r :=
        ⟨NAT_1.th2 hg2N, fun h0 => hb0 ((INT_2.th5 (nat_isInt hb) (nat_isInt hrN)).mpr h0.symm).1⟩
      exact le_antisymm (nat_isReal hg1N) (nat_isReal hg2N)
        (NAT_D.th7 hg1N hg2N hg2_pos h12) (NAT_D.th7 hg2N hg1N hg1_pos h21)
    obtain ⟨m1, n1, hm1, hn1, heq⟩ := ih r hrN hr_lt b hb
    refine ⟨n1, m1 -ᶜ q *ᶜ n1, hn1, sub_isInt hm1 (mul_isInt hqI hn1), ?_⟩
    rw [hgcd_eq, heq]
    have hr_sub : r = a -ᶜ q *ᶜ b := by
      have h := congrArg (fun z => z -ᶜ (q *ᶜ b)) hdiv_eq
      rw [XCMPLX_0.add_comm (int_isComplex (mul_isInt hqI (nat_isInt hb))) (nat_isComplex hrN),
          ← XCMPLX_1.th26 (nat_isComplex hrN) (int_isComplex (mul_isInt hqI (nat_isInt hb)))] at h
      exact h.symm
    rw [hr_sub]
    have haC := nat_isComplex ha; have hbC := nat_isComplex hb
    have hqC := int_isComplex hqI; have hm1C := int_isComplex hm1; have hn1C := int_isComplex hn1
    -- b * m1 + (a - q * b) * n1 = a * n1 + b * (m1 - q * n1)
    rw [XCMPLX_0.mul_comm (XCMPLX_0.sub_isComplex haC (XCMPLX_0.mul_isComplex hqC hbC)) hn1C,
        XCMPLX_1.th40 hn1C haC (XCMPLX_0.mul_isComplex hqC hbC),
        XCMPLX_1.th40 hbC hm1C (XCMPLX_0.mul_isComplex hqC hn1C),
        XCMPLX_0.mul_comm hn1C haC,
        XCMPLX_0.add_comm (XCMPLX_0.mul_isComplex hbC hm1C) (XCMPLX_0.sub_isComplex (XCMPLX_0.mul_isComplex haC hn1C) (XCMPLX_0.mul_isComplex hn1C (XCMPLX_0.mul_isComplex hqC hbC))),
        ← XCMPLX_1.th29 (XCMPLX_0.mul_isComplex haC hn1C) (XCMPLX_0.mul_isComplex hbC hm1C) (XCMPLX_0.mul_isComplex hn1C (XCMPLX_0.mul_isComplex hqC hbC)),
        XCMPLX_0.add_comm (XCMPLX_0.mul_isComplex haC hn1C) (XCMPLX_0.mul_isComplex hbC hm1C),
        XCMPLX_1.th29 (XCMPLX_0.mul_isComplex hbC hm1C) (XCMPLX_0.mul_isComplex haC hn1C) (XCMPLX_0.mul_isComplex hn1C (XCMPLX_0.mul_isComplex hqC hbC)),
        XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex (XCMPLX_0.mul_isComplex hbC hm1C) (XCMPLX_0.mul_isComplex hn1C (XCMPLX_0.mul_isComplex hqC hbC))) (XCMPLX_0.mul_isComplex haC hn1C)]
    have hmul_eq : n1 *ᶜ (q *ᶜ b) = b *ᶜ (q *ᶜ n1) := by
      rw [XCMPLX_1.th4 hn1C hqC hbC, XCMPLX_0.mul_comm (XCMPLX_0.mul_isComplex hn1C hqC) hbC,
          XCMPLX_0.mul_comm hn1C hqC]
    rw [hmul_eq]

/-- `WSIERP_1:28` (`Th28`): Bézout's identity for integers: `∃ m1 n1 ∈ INT, m gcd n = m*m1 + n*n1`. -/
theorem th28 {m n : TarskiSet.{u}}
    (hm : INT_1.isInteger m) (hn : INT_1.isInteger n) :
    ∃ m1 n1, INT_1.isInteger m1 ∧ INT_1.isInteger n1 ∧
      INT_2.gcd m n = m *ᶜ m1 +ᶜ n *ᶜ n1 := by
  have ham := mem_NAT_nat (INT_2.abs_mem_NAT hm)
  have han := mem_NAT_nat (INT_2.abs_mem_NAT hn)
  obtain ⟨m1, n1, hm1, hn1, heq⟩ := th27 ham han
  rw [← INT_2.th34 hm hn] at heq
  rcases ABSVALUE.th1 (int_isReal hm) with hm_eq | hm_eq <;>
  rcases ABSVALUE.th1 (int_isReal hn) with hn_eq | hn_eq
  · exact ⟨m1, n1, hm1, hn1, by rw [hm_eq, hn_eq] at heq; exact heq⟩
  · refine ⟨m1, -ᶜ n1, hm1, neg_isInt hn1, ?_⟩
    rw [heq, hm_eq, hn_eq,
        XCMPLX_1.th174 (int_isComplex hn) (int_isComplex hn1),
        XCMPLX_0.mul_comm (int_isComplex hn) (XCMPLX_0.neg_isComplex (int_isComplex hn1)),
        XCMPLX_1.th174 (int_isComplex hn1) (int_isComplex hn),
        XCMPLX_0.mul_comm (int_isComplex hn1) (int_isComplex hn)]
  · refine ⟨-ᶜ m1, n1, neg_isInt hm1, hn1, ?_⟩
    rw [heq, hm_eq, hn_eq,
        XCMPLX_1.th174 (int_isComplex hm) (int_isComplex hm1),
        XCMPLX_0.mul_comm (int_isComplex hm) (XCMPLX_0.neg_isComplex (int_isComplex hm1)),
        XCMPLX_1.th174 (int_isComplex hm1) (int_isComplex hm),
        XCMPLX_0.mul_comm (int_isComplex hm1) (int_isComplex hm)]
  · refine ⟨-ᶜ m1, -ᶜ n1, neg_isInt hm1, neg_isInt hn1, ?_⟩
    rw [heq, hm_eq, hn_eq,
        XCMPLX_1.th174 (int_isComplex hm) (int_isComplex hm1),
        XCMPLX_0.mul_comm (int_isComplex hm) (XCMPLX_0.neg_isComplex (int_isComplex hm1)),
        XCMPLX_1.th174 (int_isComplex hm1) (int_isComplex hm),
        XCMPLX_0.mul_comm (int_isComplex hm1) (int_isComplex hm),
        XCMPLX_1.th174 (int_isComplex hn) (int_isComplex hn1),
        XCMPLX_0.mul_comm (int_isComplex hn) (XCMPLX_0.neg_isComplex (int_isComplex hn1)),
        XCMPLX_1.th174 (int_isComplex hn1) (int_isComplex hn),
        XCMPLX_0.mul_comm (int_isComplex hn1) (int_isComplex hn)]

/-- `WSIERP_1:29` (`Th29`): `m divides n * k ∧ m gcd n = 1 → m divides k`. -/
theorem th29 {m n k : TarskiSet.{u}}
    (hm : INT_1.isInteger m) (hn : INT_1.isInteger n) (hk : INT_1.isInteger k)
    (h1 : INT_1.divides m (n *ᶜ k)) (h2 : INT_2.gcd m n = FUNCT_3.one) :
    INT_1.divides m k :=
  INT_2.th25 hn hk hm h1 (by rw [INT_2.def3, INT_2.gcd_comm hn hm]; exact h2)

/-- `WSIERP_1:30`: `a gcd b = 1 ∧ a divides b * c → a divides c` (for naturals). -/
theorem th30 {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h1 : INT_2.gcd a b = FUNCT_3.one) (h2 : INT_1.divides a (b *ᶜ c)) :
    INT_1.divides a c :=
  th29 (nat_isInt ha) (nat_isInt hb) (nat_isInt hc) h2 h1

/-- `WSIERP_1:31` (`Th31`): `a ≠ 0 ∧ b ≠ 0 → ∃ c d : Nat, a gcd b = a * c - b * d`. -/
theorem th31 {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (ha0 : a ≠ ∅) (hb0 : b ≠ ∅) :
    ∃ c d, ORDINAL1.isNatural c ∧ ORDINAL1.isNatural d ∧
      INT_2.gcd a b = a *ᶜ c -ᶜ b *ᶜ d := by
  obtain ⟨m, n, hm, hn, heq⟩ := th27 ha hb
  -- Shift by t = |m| + |n|: c = m + b * t ≥ 0, d = a * t - n ≥ 0, and a*c - b*d = a*m + b*n!
  let t := COMPLEX1.cabs m +ᶜ COMPLEX1.cabs n
  have htN : ORDINAL1.isNatural t :=
    NAT_1.add_isNatural (mem_NAT_nat (INT_2.abs_mem_NAT hm)) (mem_NAT_nat (INT_2.abs_mem_NAT hn))
  have ha1 : FUNCT_3.one ≤ᵉ a := nat_ge_one_of_pos ha ⟨NAT_1.th2 ha, fun h => ha0 h.symm⟩
  have hb1 : FUNCT_3.one ≤ᵉ b := nat_ge_one_of_pos hb ⟨NAT_1.th2 hb, fun h => hb0 h.symm⟩
  have hbt_ge_t : t ≤ᵉ b *ᶜ t := by
    have h := XREAL_1.th64 one_isReal (nat_isReal hb) (nat_isReal htN) hb1 (NAT_1.th2 htN)
    rw [XCMPLX_0.mul_comm (real_isComplex one_isReal) (nat_isComplex htN), mul_one_r (nat_isComplex htN)] at h
    exact h
  have hat_ge_t : t ≤ᵉ a *ᶜ t := by
    have h := XREAL_1.th64 one_isReal (nat_isReal ha) (nat_isReal htN) ha1 (NAT_1.th2 htN)
    rw [XCMPLX_0.mul_comm (real_isComplex one_isReal) (nat_isComplex htN), mul_one_r (nat_isComplex htN)] at h
    exact h
  have hcN : ORDINAL1.isNatural (m +ᶜ b *ᶜ t) := by
    have hm_ge : -ᶜ (COMPLEX1.cabs m) ≤ᵉ m := ((ABSVALUE.th5 (int_isReal hm) (nat_isReal (mem_NAT_nat (INT_2.abs_mem_NAT hm)))).mpr (XXREAL_0.le_refl (nat_isExtReal (mem_NAT_nat (INT_2.abs_mem_NAT hm))))).1
    have habsm_le_bt : COMPLEX1.cabs m ≤ᵉ b *ᶜ t :=
      le_trans (nat_isReal (mem_NAT_nat (INT_2.abs_mem_NAT hm))) (nat_isReal htN) (nat_isReal (NAT_1.mul_isNatural hb htN))
        (NAT_1.th11 (mem_NAT_nat (INT_2.abs_mem_NAT hm)) (mem_NAT_nat (INT_2.abs_mem_NAT hn))) hbt_ge_t
    have hge0 : (∅ : TarskiSet.{u}) ≤ᵉ m +ᶜ b *ᶜ t := by
      have h1 := XREAL_1.th7 (XREAL_0.neg_isReal (nat_isReal (mem_NAT_nat (INT_2.abs_mem_NAT hm)))) (int_isReal hm)
        (nat_isReal (mem_NAT_nat (INT_2.abs_mem_NAT hm))) (nat_isReal (NAT_1.mul_isNatural hb htN)) hm_ge habsm_le_bt
      rw [XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (nat_isComplex (mem_NAT_nat (INT_2.abs_mem_NAT hm)))) (nat_isComplex (mem_NAT_nat (INT_2.abs_mem_NAT hm))),
          ← XCMPLX_0.def8, XCMPLX_1.th14 (nat_isComplex (mem_NAT_nat (INT_2.abs_mem_NAT hm)))] at h1
      exact h1
    exact mem_NAT_nat (INT_1.th3 (add_isInt hm (nat_isInt (NAT_1.mul_isNatural hb htN))) hge0)
  have hdN : ORDINAL1.isNatural (a *ᶜ t -ᶜ n) := by
    have hn_le : n ≤ᵉ COMPLEX1.cabs n := ((ABSVALUE.th5 (int_isReal hn) (nat_isReal (mem_NAT_nat (INT_2.abs_mem_NAT hn)))).mpr (XXREAL_0.le_refl (nat_isExtReal (mem_NAT_nat (INT_2.abs_mem_NAT hn))))).2
    have habsn_le_at : COMPLEX1.cabs n ≤ᵉ a *ᶜ t :=
      le_trans (nat_isReal (mem_NAT_nat (INT_2.abs_mem_NAT hn))) (nat_isReal htN) (nat_isReal (NAT_1.mul_isNatural ha htN))
        (by change COMPLEX1.cabs n ≤ᵉ COMPLEX1.cabs m +ᶜ COMPLEX1.cabs n; rw [XCMPLX_0.add_comm (nat_isComplex (mem_NAT_nat (INT_2.abs_mem_NAT hm))) (nat_isComplex (mem_NAT_nat (INT_2.abs_mem_NAT hn)))]; exact NAT_1.th11 (mem_NAT_nat (INT_2.abs_mem_NAT hn)) (mem_NAT_nat (INT_2.abs_mem_NAT hm))) hat_ge_t
    have hge0 : (∅ : TarskiSet.{u}) ≤ᵉ a *ᶜ t -ᶜ n :=
      XREAL_1.th48 (int_isReal hn) (nat_isReal (NAT_1.mul_isNatural ha htN))
        (le_trans (int_isReal hn) (nat_isReal (mem_NAT_nat (INT_2.abs_mem_NAT hn))) (nat_isReal (NAT_1.mul_isNatural ha htN)) hn_le habsn_le_at)
    exact mem_NAT_nat (INT_1.th3 (sub_isInt (nat_isInt (NAT_1.mul_isNatural ha htN)) hn) hge0)
  refine ⟨m +ᶜ b *ᶜ t, a *ᶜ t -ᶜ n, hcN, hdN, ?_⟩
  rw [heq]
  have haC := nat_isComplex ha; have hbC := nat_isComplex hb; have htC := nat_isComplex htN
  have hmC := int_isComplex hm; have hnC := int_isComplex hn
  rw [XCMPLX_1.th8 haC hmC (XCMPLX_0.mul_isComplex hbC htC),
      XCMPLX_1.th40 hbC (XCMPLX_0.mul_isComplex haC htC) hnC]
  have hcomm : a *ᶜ (b *ᶜ t) = b *ᶜ (a *ᶜ t) := by
    rw [XCMPLX_1.th4 haC hbC htC, XCMPLX_0.mul_comm haC hbC, ← XCMPLX_1.th4 hbC haC htC]
  rw [hcomm, XCMPLX_1.th37 (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex haC hmC) (XCMPLX_0.mul_isComplex hbC (XCMPLX_0.mul_isComplex haC htC)))
      (XCMPLX_0.mul_isComplex hbC (XCMPLX_0.mul_isComplex haC htC)) (XCMPLX_0.mul_isComplex hbC hnC),
      ← XCMPLX_1.th26 (XCMPLX_0.mul_isComplex haC hmC) (XCMPLX_0.mul_isComplex hbC (XCMPLX_0.mul_isComplex haC htC))]

/-- `WSIERP_1:32`: `f > 0 ∧ g > 0 ∧ f gcd g = 1 ∧ a|^f = b|^g → ∃ e : Nat, a = e|^g ∧ b = e|^f`. -/
theorem th32 {a b f g : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (hf : ORDINAL1.isNatural f) (hg : ORDINAL1.isNatural g)
    (hf0 : (∅ : TarskiSet.{u}) <ᵉ f) (hg0 : (∅ : TarskiSet.{u}) <ᵉ g)
    (hrp : INT_2.gcd f g = FUNCT_3.one)
    (heq : NEWTON.pow a f = NEWTON.pow b g) :
    ∃ e, ORDINAL1.isNatural e ∧ a = NEWTON.pow e g ∧ b = NEWTON.pow e f := by
  by_cases ha0 : a = ∅
  · subst ha0
    have h0f : NEWTON.pow (∅ : TarskiSet.{u}) f = ∅ := NEWTON.th11 hf (nat_ge_one_of_pos hf hf0)
    have h0g : NEWTON.pow (∅ : TarskiSet.{u}) g = ∅ := NEWTON.th11 hg (nat_ge_one_of_pos hg hg0)
    have hb0 : b = ∅ := Classical.byContradiction fun hbne =>
      (pow_pos (nat_isReal hb) ⟨NAT_1.th2 hb, fun h => hbne h.symm⟩ hg).2 (heq.symm.trans h0f).symm
    exact ⟨∅, zero_nat, h0g.symm, hb0.trans h0f.symm⟩
  · by_cases hb0 : b = ∅
    · subst hb0
      have h0g : NEWTON.pow (∅ : TarskiSet.{u}) g = ∅ := NEWTON.th11 hg (nat_ge_one_of_pos hg hg0)
      exact ((pow_pos (nat_isReal ha) ⟨NAT_1.th2 ha, fun h => ha0 h.symm⟩ hf).2 (heq.trans h0g).symm).elim
    · obtain ⟨c, d, hc, hd, hbez⟩ := th31 hf hg hf0.2.symm hg0.2.symm
      rw [hrp] at hbez
      have hq_rat : RAT_1.isRational (NEWTON.pow b c /ᶜ NEWTON.pow a d) :=
        RAT_1.th3 (nat_isInt (nat_pow_isNatural hb hc)) (nat_isInt (nat_pow_isNatural ha hd))
      have ha_pow : a = NEWTON.pow (NEWTON.pow b c /ᶜ NEWTON.pow a d) g := by
        have h1 : a = PREPOWER.powZ a FUNCT_3.one := (PREPOWER.th35 (nat_isReal ha)).symm
        rw [hbez, PREPOWER.th43 (nat_isReal ha) (NAT_1.mul_isNatural hf hc) (NAT_1.mul_isNatural hg hd) ha0,
            ← NEWTON.th9 (nat_isComplex ha) hf hc, heq,
            NEWTON.th9 (nat_isComplex hb) hg hc,
            XCMPLX_0.mul_comm (nat_isComplex hg) (nat_isComplex hc),
            ← NEWTON.th9 (nat_isComplex hb) hc hg,
            XCMPLX_0.mul_comm (nat_isComplex hg) (nat_isComplex hd),
            ← NEWTON.th9 (nat_isComplex ha) hd hg,
            ← PREPOWER.th8 (nat_isReal (nat_pow_isNatural ha hd)) (nat_isReal (nat_pow_isNatural hb hc)) hg] at h1
        exact h1
      obtain ⟨e, heN, hae⟩ := th25 ha hg ⟨_, hq_rat, ha_pow⟩
      refine ⟨e, heN, hae, ?_⟩
      have hbg : NEWTON.pow b g = NEWTON.pow (NEWTON.pow e f) g := by
        rw [← heq, hae, NEWTON.th9 (nat_isComplex heN) hg hf,
            XCMPLX_0.mul_comm (nat_isComplex hg) (nat_isComplex hf),
            ← NEWTON.th9 (nat_isComplex heN) hf hg]
      exact th3 (nat_isReal hb) (nat_isReal (nat_pow_isNatural heN hf)) hg
        (NAT_1.th2 hb) (NAT_1.th2 (nat_pow_isNatural heN hf)) hg0 hbg

/-- `WSIERP_1:33` (`Th33`): `(∃ x y ∈ INT, m*x + n*y = k) ↔ (m gcd n) divides k`. -/
theorem th33 {m n k : TarskiSet.{u}}
    (hm : INT_1.isInteger m) (hn : INT_1.isInteger n) (hk : INT_1.isInteger k) :
    (∃ x y, INT_1.isInteger x ∧ INT_1.isInteger y ∧ m *ᶜ x +ᶜ n *ᶜ y = k) ↔
      INT_1.divides (INT_2.gcd m n) k := by
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    have hgI := nat_isInt (mem_NAT_nat (INT_2.th20 m n))
    have hd1 := INT_2.th21 hm hn
    have hd2 : INT_1.divides (INT_2.gcd m n) n := by rw [INT_2.gcd_comm hm hn]; exact INT_2.th21 hn hm
    exact th5 hgI hm hn hx hy hd1 hd2
  · intro hdiv
    obtain ⟨t, ht, hkt⟩ := (INT_1.def3 _ _).mp hdiv
    obtain ⟨m1, n1, hm1, hn1, hbez⟩ := th28 hm hn
    refine ⟨m1 *ᶜ t, n1 *ᶜ t, mul_isInt hm1 ht, mul_isInt hn1 ht, ?_⟩
    rw [hkt, hbez,
        XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex (int_isComplex hm) (int_isComplex hm1)) (XCMPLX_0.mul_isComplex (int_isComplex hn) (int_isComplex hn1))) (int_isComplex ht),
        XCMPLX_1.th8 (int_isComplex ht) (XCMPLX_0.mul_isComplex (int_isComplex hm) (int_isComplex hm1)) (XCMPLX_0.mul_isComplex (int_isComplex hn) (int_isComplex hn1)),
        XCMPLX_0.mul_comm (int_isComplex ht) (XCMPLX_0.mul_isComplex (int_isComplex hm) (int_isComplex hm1)),
        XCMPLX_0.mul_comm (int_isComplex ht) (XCMPLX_0.mul_isComplex (int_isComplex hn) (int_isComplex hn1)),
        ← XCMPLX_1.th4 (int_isComplex hm) (int_isComplex hm1) (int_isComplex ht),
        ← XCMPLX_1.th4 (int_isComplex hn) (int_isComplex hn1) (int_isComplex ht)]

/-- `WSIERP_1:34`: general solution of `m*x + n*y = k` given a particular solution `(m1, n1)`. -/
theorem th34 {m n k m1 n1 x y : TarskiSet.{u}}
    (hm : INT_1.isInteger m) (hn : INT_1.isInteger n) (_hk : INT_1.isInteger k)
    (hm1 : INT_1.isInteger m1) (hn1 : INT_1.isInteger n1)
    (hx : INT_1.isInteger x) (hy : INT_1.isInteger y)
    (hm0 : m ≠ ∅) (hn0 : n ≠ ∅)
    (hsol1 : m *ᶜ m1 +ᶜ n *ᶜ n1 = k) (hsol2 : m *ᶜ x +ᶜ n *ᶜ y = k) :
    ∃ t, INT_1.isInteger t ∧
      x = m1 +ᶜ t *ᶜ (n /ᶜ INT_2.gcd m n) ∧
      y = n1 -ᶜ t *ᶜ (m /ᶜ INT_2.gcd m n) := by
  obtain ⟨a1, b1, ha1, hb1, hm_eq, hn_eq, hrp⟩ := INT_2.th23 hm hn (Or.inl hm0)
  have hgN := mem_NAT_nat (INT_2.th20 m n)
  have hg0 : INT_2.gcd m n ≠ ∅ := fun h0 => hm0 ((INT_2.th5 hm hn).mpr h0).1
  have ha1_eq : m /ᶜ INT_2.gcd m n = a1 := by
    have h := congrArg (fun z => z /ᶜ INT_2.gcd m n) hm_eq
    rw [XCMPLX_0.mul_comm (nat_isComplex hgN) (int_isComplex ha1),
        ← XCMPLX_1.th89 (int_isComplex ha1) (nat_isComplex hgN) hg0] at h
    exact h
  have hb1_eq : n /ᶜ INT_2.gcd m n = b1 := by
    have h := congrArg (fun z => z /ᶜ INT_2.gcd m n) hn_eq
    rw [XCMPLX_0.mul_comm (nat_isComplex hgN) (int_isComplex hb1),
        ← XCMPLX_1.th89 (int_isComplex hb1) (nat_isComplex hgN) hg0] at h
    exact h
  have hb1_ne : b1 ≠ ∅ := fun h0 => hn0 (by rw [hn_eq, h0, mul_zero_r (nat_isComplex hgN)])
  -- From m*(x - m1) = n*(n1 - y), divide by gcd m n to get a1*(x - m1) = b1*(n1 - y)
  have hdiff : m *ᶜ (x -ᶜ m1) = n *ᶜ (n1 -ᶜ y) := by
    have h := congrArg (fun z => z -ᶜ (m *ᶜ m1 +ᶜ n *ᶜ y)) (hsol2.trans hsol1.symm)
    have hmC := int_isComplex hm; have hnC := int_isComplex hn
    have hm1C := int_isComplex hm1; have hn1C := int_isComplex hn1
    have hxC := int_isComplex hx; have hyC := int_isComplex hy
    have hL : (m *ᶜ x +ᶜ n *ᶜ y) -ᶜ (m *ᶜ m1 +ᶜ n *ᶜ y) = m *ᶜ (x -ᶜ m1) := by
      rw [XCMPLX_1.th36 (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex hmC hxC) (XCMPLX_0.mul_isComplex hnC hyC))
            (XCMPLX_0.mul_isComplex hmC hm1C) (XCMPLX_0.mul_isComplex hnC hyC),
          XCMPLX_1.th29 (XCMPLX_0.mul_isComplex hmC hxC) (XCMPLX_0.mul_isComplex hnC hyC) (XCMPLX_0.mul_isComplex hmC hm1C),
          ← XCMPLX_1.th26 (XCMPLX_0.sub_isComplex (XCMPLX_0.mul_isComplex hmC hxC) (XCMPLX_0.mul_isComplex hmC hm1C)) (XCMPLX_0.mul_isComplex hnC hyC),
          ← XCMPLX_1.th40 hmC hxC hm1C]
    have hR : (m *ᶜ m1 +ᶜ n *ᶜ n1) -ᶜ (m *ᶜ m1 +ᶜ n *ᶜ y) = n *ᶜ (n1 -ᶜ y) := by
      rw [XCMPLX_1.th36 (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex hmC hm1C) (XCMPLX_0.mul_isComplex hnC hn1C))
            (XCMPLX_0.mul_isComplex hmC hm1C) (XCMPLX_0.mul_isComplex hnC hyC),
          XCMPLX_0.add_comm (XCMPLX_0.mul_isComplex hmC hm1C) (XCMPLX_0.mul_isComplex hnC hn1C),
          ← XCMPLX_1.th26 (XCMPLX_0.mul_isComplex hnC hn1C) (XCMPLX_0.mul_isComplex hmC hm1C),
          ← XCMPLX_1.th40 hnC hn1C hyC]
    rw [hL, hR] at h; exact h
  have hdiff1 : a1 *ᶜ (x -ᶜ m1) = b1 *ᶜ (n1 -ᶜ y) := by
    have hL : m *ᶜ (x -ᶜ m1) = INT_2.gcd m n *ᶜ (a1 *ᶜ (x -ᶜ m1)) := by
      have h := congrArg (fun z => z *ᶜ (x -ᶜ m1)) hm_eq
      rw [← XCMPLX_1.th4 (nat_isComplex hgN) (int_isComplex ha1) (int_isComplex (sub_isInt hx hm1))] at h; exact h
    have hR : n *ᶜ (n1 -ᶜ y) = INT_2.gcd m n *ᶜ (b1 *ᶜ (n1 -ᶜ y)) := by
      have h := congrArg (fun z => z *ᶜ (n1 -ᶜ y)) hn_eq
      rw [← XCMPLX_1.th4 (nat_isComplex hgN) (int_isComplex hb1) (int_isComplex (sub_isInt hn1 hy))] at h; exact h
    exact mul_cancel_l (nat_isComplex hgN) (int_isComplex (mul_isInt ha1 (sub_isInt hx hm1))) (int_isComplex (mul_isInt hb1 (sub_isInt hn1 hy))) hg0 (hL.symm.trans (hdiff.trans hR))
  have hdiv_b1 : INT_1.divides b1 (x -ᶜ m1) := by
    have hd : INT_1.divides b1 (a1 *ᶜ (x -ᶜ m1)) :=
      (INT_1.def3 _ _).mpr ⟨n1 -ᶜ y, sub_isInt hn1 hy, hdiff1⟩
    exact INT_2.th25 ha1 (sub_isInt hx hm1) hb1 hd hrp
  obtain ⟨t, ht, hxt⟩ := (INT_1.def3 _ _).mp hdiv_b1
  refine ⟨t, ht, ?_, ?_⟩
  · rw [hb1_eq]
    have h := congrArg (fun z => m1 +ᶜ z) hxt
    rw [XCMPLX_0.add_comm (int_isComplex hm1) (int_isComplex (sub_isInt hx hm1)),
        ← XCMPLX_1.th27 (int_isComplex hx) (int_isComplex hm1),
        XCMPLX_0.mul_comm (int_isComplex hb1) (int_isComplex ht)] at h
    exact h
  · rw [ha1_eq]
    have hyt : n1 -ᶜ y = t *ᶜ a1 := by
      have h := hdiff1
      rw [hxt, XCMPLX_1.th4 (int_isComplex ha1) (int_isComplex hb1) (int_isComplex ht),
          XCMPLX_0.mul_comm (int_isComplex ha1) (int_isComplex hb1),
          ← XCMPLX_1.th4 (int_isComplex hb1) (int_isComplex ha1) (int_isComplex ht)] at h
      have h' := mul_cancel_l (int_isComplex hb1) (int_isComplex (mul_isInt ha1 ht)) (int_isComplex (sub_isInt hn1 hy)) hb1_ne h
      rw [XCMPLX_0.mul_comm (int_isComplex ha1) (int_isComplex ht)] at h'
      exact h'.symm
    have h := congrArg (fun z => n1 -ᶜ z) hyt
    rw [XCMPLX_1.th18 (int_isComplex hn1) (int_isComplex hy)] at h
    exact h

/-- `WSIERP_1:35`: `a gcd b = 1 ∧ a * b = c|^d → ∃ e f : Nat, a = e|^d ∧ b = f|^d`. -/
theorem th35 {a b c d : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (hc : ORDINAL1.isNatural c) (hd : ORDINAL1.isNatural d)
    (hrp : INT_2.gcd a b = FUNCT_3.one)
    (heq : a *ᶜ b = NEWTON.pow c d) :
    ∃ e f, ORDINAL1.isNatural e ∧ ORDINAL1.isNatural f ∧
      a = NEWTON.pow e d ∧ b = NEWTON.pow f d := by
  by_cases hd0 : d = ∅
  · subst hd0
    rw [NEWTON.th4] at heq
    have ha1 : a = FUNCT_3.one := th15 ha ((NAT_D.def3 ha one_nat).mpr ⟨b, hb, heq.symm⟩)
    have hb1 : b = FUNCT_3.one := th15 hb ((NAT_D.def3 hb one_nat).mpr ⟨a, ha, heq.symm.trans (XCMPLX_0.mul_comm (nat_isComplex ha) (nat_isComplex hb))⟩)
    exact ⟨FUNCT_3.one, FUNCT_3.one, one_nat, one_nat, ha1.trans (NEWTON.th4 _).symm, hb1.trans (NEWTON.th4 _).symm⟩
  · have hd_pos : (∅ : TarskiSet.{u}) <ᵉ d := ⟨NAT_1.th2 hd, fun h => hd0 h.symm⟩
    have hd1 : FUNCT_3.one ≤ᵉ d := nat_ge_one_of_pos hd hd_pos
    let e := INT_2.gcd a c
    have heN : ORDINAL1.isNatural e := mem_NAT_nat (INT_2.th20 a c)
    have he_div_c : INT_1.divides e c := by show INT_1.divides (INT_2.gcd a c) c; rw [INT_2.gcd_comm (nat_isInt ha) (nat_isInt hc)]; exact INT_2.th21 (nat_isInt hc) (nat_isInt ha)
    have he_div_a : INT_1.divides e a := INT_2.th21 (nat_isInt ha) (nat_isInt hc)
    have hed_div_cd : INT_1.divides (NEWTON.pow e d) (NEWTON.pow c d) := th14 heN hc hd he_div_c
    have he_b_1 : INT_2.gcd e b = FUNCT_3.one := th16 ha hb heN he_div_a hrp
    have hed_b_1 : INT_2.gcd (NEWTON.pow e d) b = FUNCT_3.one := by
      have h := (th12 (nat_isInt hb) (nat_isInt heN) one_nat hd (by rw [INT_2.gcd_comm (nat_isInt hb) (nat_isInt heN)]; exact he_b_1)).1
      rw [INT_2.gcd_comm (nat_isInt hb) (nat_isInt (nat_pow_isNatural heN hd))] at h; exact h
    have hed_div_a : INT_1.divides (NEWTON.pow e d) a := by
      rw [← heq, XCMPLX_0.mul_comm (nat_isComplex ha) (nat_isComplex hb)] at hed_div_cd
      exact th30 (nat_pow_isNatural heN hd) hb ha hed_b_1 hed_div_cd
    obtain ⟨g, hgN, hga⟩ := (NAT_D.def3 (nat_pow_isNatural heN hd) ha).mp hed_div_a
    by_cases he0 : e = ∅
    · have ha0 : a = ∅ := ((INT_2.th5 (nat_isInt ha) (nat_isInt hc)).mpr he0).1
      have hb1 : b = FUNCT_3.one := by
        rw [ha0, INT_2.gcd_comm (nat_isInt zero_nat) (nat_isInt hb), NEWTON.th52 hb] at hrp; exact hrp
      exact ⟨∅, FUNCT_3.one, zero_nat, one_nat, ha0.trans (NEWTON.th11 hd hd1).symm, hb1.trans (NEWTON.th10 hd).symm⟩
    · by_cases hc0 : c = ∅
      · have h0d : NEWTON.pow (∅ : TarskiSet.{u}) d = ∅ := NEWTON.th11 hd hd1
        rw [hc0, h0d] at heq
        have ha_ne : a ≠ ∅ := fun ha0 => he0 ((INT_2.th5 (nat_isInt ha) (nat_isInt hc)).mp ⟨ha0, hc0⟩)
        have hb0 : b = ∅ := (XCMPLX_1.th6 (nat_isComplex ha) (nat_isComplex hb) heq).resolve_left ha_ne
        have ha1 : a = FUNCT_3.one := by rw [hb0, NEWTON.th52 ha] at hrp; exact hrp
        exact ⟨FUNCT_3.one, ∅, one_nat, zero_nat, ha1.trans (NEWTON.th10 hd).symm, hb0.trans (NEWTON.th11 hd hd1).symm⟩
      · obtain ⟨d1, hd1N, rfl⟩ := (NAT_1.th6 hd).resolve_left hd0
        obtain ⟨a1, c1, ha1I, hc1I, ha_e, hc_e, hrp_ac⟩ := INT_2.th23 (nat_isInt ha) (nat_isInt hc) (Or.inr hc0)
        have he_pos : (∅ : TarskiSet.{u}) <ᵉ e := ⟨NAT_1.th2 heN, fun h => he0 h.symm⟩
        have ha1N : ORDINAL1.isNatural a1 := by
          have hge : (∅ : TarskiSet.{u}) ≤ᵉ a1 := by
            have h := XREAL_1.th136 (nat_isReal ha) (nat_isReal heN) (NAT_1.th2 ha) (NAT_1.th2 heN)
            rw [ha_e, XCMPLX_0.mul_comm (nat_isComplex heN) (int_isComplex ha1I),
                ← XCMPLX_1.th89 (int_isComplex ha1I) (nat_isComplex heN) he0] at h
            exact h
          exact mem_NAT_nat (INT_1.th3 ha1I hge)
        have hc1N : ORDINAL1.isNatural c1 := by
          have hge : (∅ : TarskiSet.{u}) ≤ᵉ c1 := by
            have h := XREAL_1.th136 (nat_isReal hc) (nat_isReal heN) (NAT_1.th2 hc) (NAT_1.th2 heN)
            rw [hc_e, XCMPLX_0.mul_comm (nat_isComplex heN) (int_isComplex hc1I),
                ← XCMPLX_1.th89 (int_isComplex hc1I) (nat_isComplex heN) he0] at h
            exact h
          exact mem_NAT_nat (INT_1.th3 hc1I hge)
        have ha1_eq : a1 = NEWTON.pow e d1 *ᶜ g := by
          have h := ha_e.symm.trans hga
          rw [NEWTON.th6 (nat_isComplex heN) hd1N,
              XCMPLX_0.mul_comm (nat_isComplex (nat_pow_isNatural heN hd1N)) (nat_isComplex heN),
              ← XCMPLX_1.th4 (nat_isComplex heN) (nat_isComplex (nat_pow_isNatural heN hd1N)) (nat_isComplex hgN)] at h
          exact mul_cancel_l (nat_isComplex heN) (nat_isComplex ha1N) (nat_isComplex (NAT_1.mul_isNatural (nat_pow_isNatural heN hd1N) hgN)) he0 h
        have hg_div_a1 : INT_1.divides g a1 :=
          (NAT_D.def3 hgN ha1N).mpr ⟨NEWTON.pow e d1, nat_pow_isNatural heN hd1N,
            ha1_eq.trans (XCMPLX_0.mul_comm (nat_isComplex (nat_pow_isNatural heN hd1N)) (nat_isComplex hgN))⟩
        have hg_c1_1 : INT_2.gcd g c1 = FUNCT_3.one :=
          th16 ha1N hc1N hgN hg_div_a1 ((INT_2.def3 _ _).mp hrp_ac)
        have hg_c1d_1 : INT_2.gcd g (NEWTON.pow c1 (d1 +ᶜ FUNCT_3.one)) = FUNCT_3.one :=
          (th12 (nat_isInt hgN) (nat_isInt hc1N) one_nat (NAT_1.add_isNatural hd1N one_nat) hg_c1_1).1
        have hc1d_eq : NEWTON.pow c1 (d1 +ᶜ FUNCT_3.one) = g *ᶜ b := by
          have h := heq
          rw [hc_e, NEWTON.th7 (nat_isComplex heN) (nat_isComplex hc1N) (NAT_1.add_isNatural hd1N one_nat),
              hga, ← XCMPLX_1.th4 (nat_isComplex (nat_pow_isNatural heN (NAT_1.add_isNatural hd1N one_nat))) (nat_isComplex hgN) (nat_isComplex hb)] at h
          exact (mul_cancel_l (nat_isComplex (nat_pow_isNatural heN (NAT_1.add_isNatural hd1N one_nat)))
            (nat_isComplex (NAT_1.mul_isNatural hgN hb))
            (nat_isComplex (nat_pow_isNatural hc1N (NAT_1.add_isNatural hd1N one_nat)))
            (pow_pos (nat_isReal heN) he_pos (NAT_1.add_isNatural hd1N one_nat)).2.symm h).symm
        have hg_div_c1d : INT_1.divides g (NEWTON.pow c1 (d1 +ᶜ FUNCT_3.one)) :=
          (NAT_D.def3 hgN (nat_pow_isNatural hc1N (NAT_1.add_isNatural hd1N one_nat))).mpr ⟨b, hb, hc1d_eq⟩
        have hg1 : g = FUNCT_3.one :=
          (NEWTON.th49 (nat_pow_isNatural hc1N (NAT_1.add_isNatural hd1N one_nat)) hgN hg_div_c1d).symm.trans hg_c1d_1
        refine ⟨e, c1, heN, hc1N, ?_, ?_⟩
        · rw [hga, hg1, mul_one_r (nat_isComplex (nat_pow_isNatural heN (NAT_1.add_isNatural hd1N one_nat)))]
        · rw [hc1d_eq, hg1, XCMPLX_0.mul_comm (real_isComplex one_isReal) (nat_isComplex hb), mul_one_r (nat_isComplex hb)]

/-! ## Section 5: Chinese Remainder Theorem (`Th36`–`Th37`) -/

/-- `WSIERP_1:36` (`Th36`): if every `fp.a` is coprime to `d`, then `Product(fp) gcd d = 1`. -/
theorem th36 {fp d : TarskiSet.{u}}
    (hfp : FINSEQ_1.isFinSequenceOf NUMBERS.NAT fp) (hd : ORDINAL1.isNatural d)
    (h : ∀ a, ORDINAL1.isNatural a → a ∈ RELAT_1.dom fp → INT_2.gcd (FUNCT_1.apply fp a) d = FUNCT_3.one) :
    INT_2.gcd (RVSUM_1.Product fp) d = FUNCT_3.one := by
  have hSub : NUMBERS.NAT ⊆ NUMBERS.COMPLEX := fun z hz =>
    NUMBERS.th11 z (NUMBERS.th12 z (NUMBERS.th14 z (NUMBERS.th17 z hz)))
  have hmain : (∀ a, ORDINAL1.isNatural a → a ∈ RELAT_1.dom fp → INT_2.gcd (FUNCT_1.apply fp a) d = FUNCT_3.one) →
      INT_2.gcd (RVSUM_1.Product fp) d = FUNCT_3.one :=
    FINSEQ_2.sch_IndSeqD (D := NUMBERS.NAT)
      (fun g => (∀ a, ORDINAL1.isNatural a → a ∈ RELAT_1.dom g → INT_2.gcd (FUNCT_1.apply g a) d = FUNCT_3.one) →
        INT_2.gcd (RVSUM_1.Product g) d = FUNCT_3.one)
      (fun _ => by rw [RVSUM_1.th94]; exact (th8 (nat_isInt hd)).2)
      (fun p x hp hx ih hpx => by
        have hsx := FINSEQ_1.th74 hx
        have hpx_fs := concat_isFinSequenceOf hp hsx
        rw [RVSUM_1.th96 (isFinSeqOf_subset hSub hp) (nat_isComplex (mem_NAT_nat hx))]
        have hp_rp : INT_2.gcd (RVSUM_1.Product p) d = FUNCT_3.one := ih fun a ha hap => by
          have hapx : a ∈ RELAT_1.dom (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)) :=
            FINSEQ_1.th26 hp.1 hsx.1 a hap
          have h1 := hpx a ha hapx
          rw [(FINSEQ_1.def7 hp.1 hsx.1).2.1 a hap] at h1; exact h1
        have hx_rp : INT_2.gcd x d = FUNCT_3.one := by
          have h1s : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq x) := by
            rw [← FINSEQ_1.def3 hsx.1, FINSEQ_1.len_singletonSeq]
            exact (FINSEQ_1.def1 _ _).mpr ⟨one_nat, XXREAL_0.le_refl (nat_isExtReal one_nat), XXREAL_0.le_refl (nat_isExtReal one_nat)⟩
          have hlast_dom : FINSEQ_1.len p +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)) := by
            rw [← FINSEQ_1.def3 hpx_fs.1, FINSEQ_1.th22 hp.1 hsx.1, FINSEQ_1.len_singletonSeq]
            exact (FINSEQ_1.def1 _ _).mpr ⟨NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp.1) one_nat,
              by rw [XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hp.1)) (real_isComplex one_isReal)]; exact NAT_1.th11 one_nat (FINSEQ_1.len_isNatural hp.1),
              XXREAL_0.le_refl (nat_isExtReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp.1) one_nat))⟩
          have h1 := hpx _ (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp.1) one_nat) hlast_dom
          rw [(FINSEQ_1.def7 hp.1 hsx.1).2.2 FUNCT_3.one h1s, (FINSEQ_1.def8 x).2] at h1; exact h1
        exact th7 (Product_nat_isNatural hp) hd (mem_NAT_nat hx) hp_rp hx_rp) hfp
  exact hmain h

/-- `WSIERP_1:37`: **Chinese Remainder Theorem** — if `len fp ≥ 2` and the entries of `fp` are
pairwise coprime, then for any `fr : FinSequence of INT` with `len fr = len fp`, there exists
`fr1 : FinSequence of INT` with `len fr1 = len fp` such that for all `b ∈ dom fp`,
`fp.b * fr1.b + fr.b = fp.1 * fr1.1 + fr.1`. -/
theorem th37 {fp fr : TarskiSet.{u}}
    (hfp : FINSEQ_1.isFinSequenceOf NUMBERS.NAT fp)
    (hfr : FINSEQ_1.isFinSequenceOf NUMBERS.INT fr)
    (hlen2 : XCMPLX_1.two ≤ᵉ FINSEQ_1.len fp)
    (hrp : ∀ b c, ORDINAL1.isNatural b → ORDINAL1.isNatural c →
      b ∈ RELAT_1.dom fp → c ∈ RELAT_1.dom fp → b ≠ c →
      INT_2.gcd (FUNCT_1.apply fp b) (FUNCT_1.apply fp c) = FUNCT_3.one)
    (hlen_eq : FINSEQ_1.len fr = FINSEQ_1.len fp) :
    ∃ fr1, FINSEQ_1.isFinSequenceOf NUMBERS.INT fr1 ∧ FINSEQ_1.len fr1 = FINSEQ_1.len fp ∧
      ∀ b, ORDINAL1.isNatural b → b ∈ RELAT_1.dom fp →
        FUNCT_1.apply fp b *ᶜ FUNCT_1.apply fr1 b +ᶜ FUNCT_1.apply fr b =
          FUNCT_1.apply fp FUNCT_3.one *ᶜ FUNCT_1.apply fr1 FUNCT_3.one +ᶜ FUNCT_1.apply fr FUNCT_3.one := by
  -- Constructive CRT via Bézout on Product(Del(fp, i)) and fp.i!
  -- Wait: Mizar's induction on fp is even cleaner (no division by 0 edge cases when fp.i = 0)!
  have hmain : XCMPLX_1.two ≤ᵉ FINSEQ_1.len fp →
      (∀ b c, ORDINAL1.isNatural b → ORDINAL1.isNatural c →
        b ∈ RELAT_1.dom fp → c ∈ RELAT_1.dom fp → b ≠ c →
        INT_2.gcd (FUNCT_1.apply fp b) (FUNCT_1.apply fp c) = FUNCT_3.one) →
      ∀ fr, FINSEQ_1.isFinSequenceOf NUMBERS.INT fr → FINSEQ_1.len fr = FINSEQ_1.len fp →
      ∃ fr1, FINSEQ_1.isFinSequenceOf NUMBERS.INT fr1 ∧ FINSEQ_1.len fr1 = FINSEQ_1.len fp ∧
        ∀ b, ORDINAL1.isNatural b → b ∈ RELAT_1.dom fp →
          FUNCT_1.apply fp b *ᶜ FUNCT_1.apply fr1 b +ᶜ FUNCT_1.apply fr b =
            FUNCT_1.apply fp FUNCT_3.one *ᶜ FUNCT_1.apply fr1 FUNCT_3.one +ᶜ FUNCT_1.apply fr FUNCT_3.one :=
    FINSEQ_2.sch_IndSeqD (D := NUMBERS.NAT)
      (fun g => XCMPLX_1.two ≤ᵉ FINSEQ_1.len g →
        (∀ b c, ORDINAL1.isNatural b → ORDINAL1.isNatural c →
          b ∈ RELAT_1.dom g → c ∈ RELAT_1.dom g → b ≠ c →
          INT_2.gcd (FUNCT_1.apply g b) (FUNCT_1.apply g c) = FUNCT_3.one) →
        ∀ fr, FINSEQ_1.isFinSequenceOf NUMBERS.INT fr → FINSEQ_1.len fr = FINSEQ_1.len g →
        ∃ fr1, FINSEQ_1.isFinSequenceOf NUMBERS.INT fr1 ∧ FINSEQ_1.len fr1 = FINSEQ_1.len g ∧
          ∀ b, ORDINAL1.isNatural b → b ∈ RELAT_1.dom g →
            FUNCT_1.apply g b *ᶜ FUNCT_1.apply fr1 b +ᶜ FUNCT_1.apply fr b =
              FUNCT_1.apply g FUNCT_3.one *ᶜ FUNCT_1.apply fr1 FUNCT_3.one +ᶜ FUNCT_1.apply fr FUNCT_3.one)
      (fun h2 => by
        rw [FINSEQ_1.len_empty] at h2
        exact (zero_lt_one.2 (le_antisymm zero_isReal one_isReal zero_lt_one.1
          (le_trans one_isReal two_isReal zero_isReal (two_eq_add.symm ▸ NAT_1.th11 one_nat one_nat) h2))).elim)
      (fun p d hp hd ih hlen2_pd hrp_pd fr hfr hlen_fr => by
        have hsd := FINSEQ_1.th74 hd
        have hpd := concat_isFinSequenceOf hp hsd
        have hlen_pd : FINSEQ_1.len (FINSEQ_1.concat p (FINSEQ_1.singletonSeq d)) = FINSEQ_1.len p +ᶜ FUNCT_3.one := by
          rw [FINSEQ_1.th22 hp.1 hsd.1, FINSEQ_1.len_singletonSeq]
        have hdN := mem_NAT_nat hd
        have h1_pd : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.concat p (FINSEQ_1.singletonSeq d)) := by
          rw [← FINSEQ_1.def3 hpd.1]
          exact (FINSEQ_1.def1 _ _).mpr ⟨one_nat, XXREAL_0.le_refl (nat_isExtReal one_nat),
            le_trans one_isReal two_isReal (nat_isReal (FINSEQ_1.len_isNatural hpd.1))
              (two_eq_add.symm ▸ NAT_1.th11 one_nat one_nat) hlen2_pd⟩
        have h2_pd : XCMPLX_1.two ∈ RELAT_1.dom (FINSEQ_1.concat p (FINSEQ_1.singletonSeq d)) := by
          rw [← FINSEQ_1.def3 hpd.1]
          exact (FINSEQ_1.def1 _ _).mpr ⟨two_nat, two_eq_add.symm ▸ NAT_1.th11 one_nat one_nat, hlen2_pd⟩
        have hfr_dom : RELAT_1.dom fr = RELAT_1.dom (FINSEQ_1.concat p (FINSEQ_1.singletonSeq d)) := by
          rw [← FINSEQ_1.def3 hfr.1, ← FINSEQ_1.def3 hpd.1, hlen_fr]
        by_cases hlen_is2 : FINSEQ_1.len (FINSEQ_1.concat p (FINSEQ_1.singletonSeq d)) = XCMPLX_1.two
        · -- Base case: len = 2
          have h12_ne : (FUNCT_3.one : TarskiSet.{u}) ≠ XCMPLX_1.two :=
            (two_eq_add.symm ▸ XREAL_1.th29 one_isReal one_isReal zero_lt_one).2
          have hgcd12 := hrp_pd FUNCT_3.one XCMPLX_1.two one_nat two_nat h1_pd h2_pd h12_ne
          have hg1I : INT_1.isInteger (FUNCT_1.apply (FINSEQ_1.concat p (FINSEQ_1.singletonSeq d)) FUNCT_3.one) :=
            nat_isInt (mem_NAT_nat (hpd.2 _ ((FUNCT_1.def3 hpd.1.1.2).mpr ⟨FUNCT_3.one, h1_pd, rfl⟩)))
          have hg2I : INT_1.isInteger (FUNCT_1.apply (FINSEQ_1.concat p (FINSEQ_1.singletonSeq d)) XCMPLX_1.two) :=
            nat_isInt (mem_NAT_nat (hpd.2 _ ((FUNCT_1.def3 hpd.1.1.2).mpr ⟨XCMPLX_1.two, h2_pd, rfl⟩)))
          have hr1I : INT_1.isInteger (FUNCT_1.apply fr FUNCT_3.one) :=
            hfr.2 _ ((FUNCT_1.def3 hfr.1.1.2).mpr ⟨FUNCT_3.one, hfr_dom.symm ▸ h1_pd, rfl⟩)
          have hr2I : INT_1.isInteger (FUNCT_1.apply fr XCMPLX_1.two) :=
            hfr.2 _ ((FUNCT_1.def3 hfr.1.1.2).mpr ⟨XCMPLX_1.two, hfr_dom.symm ▸ h2_pd, rfl⟩)
          have hdiv12 : INT_1.divides (INT_2.gcd (FUNCT_1.apply (FINSEQ_1.concat p (FINSEQ_1.singletonSeq d)) FUNCT_3.one)
              (FUNCT_1.apply (FINSEQ_1.concat p (FINSEQ_1.singletonSeq d)) XCMPLX_1.two))
              (FUNCT_1.apply fr FUNCT_3.one -ᶜ FUNCT_1.apply fr XCMPLX_1.two) := by
            rw [hgcd12]; exact (INT_2.th12 (sub_isInt hr1I hr2I)).2.1
          obtain ⟨m, n, hm, hn, hmn⟩ := (th33 hg1I hg2I (sub_isInt hr1I hr2I)).mpr hdiv12
          let fr1 := FINSEQ_1.pairSeq (-ᶜ m) n
          have hfr1_fs : FINSEQ_1.isFinSequenceOf NUMBERS.INT fr1 :=
            concat_isFinSequenceOf (FINSEQ_1.th74 (neg_isInt hm)) (FINSEQ_1.th74 hn)
          have hfr1_len : FINSEQ_1.len fr1 = XCMPLX_1.two :=
            ((FINSEQ_1.th44 hfr1_fs.1).mp rfl).1.trans two_eq_num2.symm
          refine ⟨fr1, hfr1_fs, hfr1_len.trans hlen_is2.symm, fun b hb hbd => ?_⟩
          rw [← FINSEQ_1.def3 hpd.1, hlen_is2, two_eq_num2] at hbd
          rcases (TARSKI.upair_iff FUNCT_3.one CARD_1.num2 b).mp (FINSEQ_1.th2.2 ▸ hbd) with rfl | rfl
          · rfl
          · rw [← two_eq_num2]
            have hf1 : FUNCT_1.apply fr1 FUNCT_3.one = -ᶜ m := ((FINSEQ_1.th44 hfr1_fs.1).mp rfl).2.1
            have hf2 : FUNCT_1.apply fr1 XCMPLX_1.two = n := by rw [two_eq_num2]; exact ((FINSEQ_1.th44 hfr1_fs.1).mp rfl).2.2
            rw [hf1, hf2]
            -- g2 * n + r2 = g1 * (-m) + r1 follows from g1 * m + g2 * n = r1 - r2
            have h1 := congrArg (fun z => z +ᶜ FUNCT_1.apply fr XCMPLX_1.two -ᶜ (FUNCT_1.apply (FINSEQ_1.concat p (FINSEQ_1.singletonSeq d)) FUNCT_3.one *ᶜ m)) hmn
            have hg1C := int_isComplex hg1I; have hg2C := int_isComplex hg2I
            have hmC := int_isComplex hm; have hnC := int_isComplex hn
            have hr1C := int_isComplex hr1I; have hr2C := int_isComplex hr2I
            rw [← XCMPLX_1.th27 hr1C hr2C,
                XCMPLX_1.th29 (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex hg1C hmC) (XCMPLX_0.mul_isComplex hg2C hnC)) hr2C (XCMPLX_0.mul_isComplex hg1C hmC),
                XCMPLX_0.add_comm (XCMPLX_0.mul_isComplex hg1C hmC) (XCMPLX_0.mul_isComplex hg2C hnC),
                ← XCMPLX_1.th26 (XCMPLX_0.mul_isComplex hg2C hnC) (XCMPLX_0.mul_isComplex hg1C hmC)] at h1
            rw [h1, XCMPLX_0.def8, XCMPLX_0.add_comm hr1C (XCMPLX_0.neg_isComplex (XCMPLX_0.mul_isComplex hg1C hmC)),
                XCMPLX_0.mul_comm hg1C (XCMPLX_0.neg_isComplex hmC),
                XCMPLX_1.th174 hmC hg1C, XCMPLX_0.mul_comm hmC hg1C]
        · -- Inductive step: len(p ^ <*d*>) > 2, so len p ≥ 2!
          have hlen_p2 : XCMPLX_1.two ≤ᵉ FINSEQ_1.len p := by
            have hgt : XCMPLX_1.two <ᵉ FINSEQ_1.len p +ᶜ FUNCT_3.one := ⟨hlen_pd ▸ hlen2_pd, fun h => hlen_is2 (hlen_pd.trans h.symm)⟩
            exact (NAT_1.th13 two_nat (FINSEQ_1.len_isNatural hp.1)).mp hgt
          have hrp_p : ∀ b c, ORDINAL1.isNatural b → ORDINAL1.isNatural c →
              b ∈ RELAT_1.dom p → c ∈ RELAT_1.dom p → b ≠ c →
              INT_2.gcd (FUNCT_1.apply p b) (FUNCT_1.apply p c) = FUNCT_3.one := fun b c hb hc hbp hcp hne => by
            have hbpd := FINSEQ_1.th26 hp.1 hsd.1 b hbp
            have hcpd := FINSEQ_1.th26 hp.1 hsd.1 c hcp
            have h := hrp_pd b c hb hc hbpd hcpd hne
            rw [(FINSEQ_1.def7 hp.1 hsd.1).2.1 b hbp, (FINSEQ_1.def7 hp.1 hsd.1).2.1 c hcp] at h; exact h
          -- Restrict fr to Seg (len p) via Del(fr, len p + 1)
          have hlast_pd : FINSEQ_1.len p +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.concat p (FINSEQ_1.singletonSeq d)) := by
            rw [← FINSEQ_1.def3 hpd.1, hlen_pd]
            exact (FINSEQ_1.def1 _ _).mpr ⟨NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp.1) one_nat,
              by rw [XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hp.1)) (real_isComplex one_isReal)]; exact NAT_1.th11 one_nat (FINSEQ_1.len_isNatural hp.1),
              XXREAL_0.le_refl (nat_isExtReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp.1) one_nat))⟩
          have hlast_fr : FINSEQ_1.len p +ᶜ FUNCT_3.one ∈ RELAT_1.dom fr := hfr_dom.symm ▸ hlast_pd
          let fr_p := FINSEQ_3.Del fr (FINSEQ_1.len p +ᶜ FUNCT_3.one)
          have hfr_p : FINSEQ_1.isFinSequenceOf NUMBERS.INT fr_p := FINSEQ_3.th105 hfr
          have hlen_fr_p : FINSEQ_1.len fr_p = FINSEQ_1.len p := by
            have hd' := ((def1 hfr.1 (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp.1) one_nat)).2 hlast_fr).1
            rw [hlen_fr, hlen_pd] at hd'
            exact XCMPLX_1.th2 (nat_isComplex (FINSEQ_1.len_isNatural hfr_p.1)) (nat_isComplex (FINSEQ_1.len_isNatural hp.1)) (real_isComplex one_isReal) hd'
          obtain ⟨fr1_p, hfr1_p, hlen_fr1_p, hsol_p⟩ := ih hlen_p2 hrp_p fr_p hfr_p hlen_fr_p
          -- Product(p) is coprime to d!
          have hprod_rp : INT_2.gcd (RVSUM_1.Product p) d = FUNCT_3.one := by
            refine th36 hp hdN fun a ha hap => ?_
            have hapd := FINSEQ_1.th26 hp.1 hsd.1 a hap
            have ha_le_p : a ≤ᵉ FINSEQ_1.len p := by rw [← FINSEQ_1.def3 hp.1] at hap; exact ((FINSEQ_1.def1 _ _).mp hap).2.2
            have hane : a ≠ FINSEQ_1.len p +ᶜ FUNCT_3.one :=
              (lt_of_le_of_lt (nat_isReal ha) (nat_isReal (FINSEQ_1.len_isNatural hp.1))
                (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp.1) one_nat)) ha_le_p
                (XREAL_1.th29 one_isReal (nat_isReal (FINSEQ_1.len_isNatural hp.1)) zero_lt_one)).2
            have h := hrp_pd a _ ha (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp.1) one_nat) hapd hlast_pd hane
            have h1s : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq d) := by
              rw [← FINSEQ_1.def3 hsd.1, FINSEQ_1.len_singletonSeq]
              exact (FINSEQ_1.def1 _ _).mpr ⟨one_nat, XXREAL_0.le_refl (nat_isExtReal one_nat), XXREAL_0.le_refl (nat_isExtReal one_nat)⟩
            rw [(FINSEQ_1.def7 hp.1 hsd.1).2.1 a hap, (FINSEQ_1.def7 hp.1 hsd.1).2.2 FUNCT_3.one h1s, (FINSEQ_1.def8 d).2] at h
            exact h
          -- Common value C = p.1 * fr1_p.1 + fr_p.1; solve Product(p) * s + d * t = fr.(len p + 1) - C
          have h1_p : FUNCT_3.one ∈ RELAT_1.dom p := by
            rw [← FINSEQ_1.def3 hp.1]
            exact (FINSEQ_1.def1 _ _).mpr ⟨one_nat, XXREAL_0.le_refl (nat_isExtReal one_nat),
              le_trans one_isReal two_isReal (nat_isReal (FINSEQ_1.len_isNatural hp.1))
                (two_eq_add.symm ▸ NAT_1.th11 one_nat one_nat) hlen_p2⟩
          have h1_fr1p : FUNCT_3.one ∈ RELAT_1.dom fr1_p := by
            rw [← FINSEQ_1.def3 hfr1_p.1, hlen_fr1_p, FINSEQ_1.def3 hp.1]; exact h1_p
          have h1_frp : FUNCT_3.one ∈ RELAT_1.dom fr_p := by
            rw [← FINSEQ_1.def3 hfr_p.1, hlen_fr_p, FINSEQ_1.def3 hp.1]; exact h1_p
          let C := FUNCT_1.apply p FUNCT_3.one *ᶜ FUNCT_1.apply fr1_p FUNCT_3.one +ᶜ FUNCT_1.apply fr_p FUNCT_3.one
          have hCI : INT_1.isInteger C :=
            add_isInt (mul_isInt (nat_isInt (mem_NAT_nat (hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨FUNCT_3.one, h1_p, rfl⟩))))
                (hfr1_p.2 _ ((FUNCT_1.def3 hfr1_p.1.1.2).mpr ⟨FUNCT_3.one, h1_fr1p, rfl⟩)))
              (hfr_p.2 _ ((FUNCT_1.def3 hfr_p.1.1.2).mpr ⟨FUNCT_3.one, h1_frp, rfl⟩))
          have hr_lastI : INT_1.isInteger (FUNCT_1.apply fr (FINSEQ_1.len p +ᶜ FUNCT_3.one)) :=
            hfr.2 _ ((FUNCT_1.def3 hfr.1.1.2).mpr ⟨_, hlast_fr, rfl⟩)
          have hdiv_s : INT_1.divides (INT_2.gcd (RVSUM_1.Product p) d)
              (FUNCT_1.apply fr (FINSEQ_1.len p +ᶜ FUNCT_3.one) -ᶜ C) := by
            rw [hprod_rp]; exact (INT_2.th12 (sub_isInt hr_lastI hCI)).2.1
          obtain ⟨s, t, hsI, htI, hst⟩ :=
            (th33 (nat_isInt (Product_nat_isNatural hp)) (nat_isInt hdN) (sub_isInt hr_lastI hCI)).mpr hdiv_s
          -- Build fr1 of length len p + 1: for b ≤ len p, fr1.b = fr1_p.b + (Product(p) / p.b) * s; for b = len p + 1, fr1.b = -t!
          let F := fun b =>
            if b = FINSEQ_1.len p +ᶜ FUNCT_3.one then -ᶜ t
            else FUNCT_1.apply fr1_p b +ᶜ (RVSUM_1.Product p /ᶜ FUNCT_1.apply p b) *ᶜ s
          obtain ⟨fr1, hfr1_fs, hfr1_len, hfr1_val⟩ :=
            FINSEQ_1.sch_SeqLambda (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp.1) one_nat) F
          have hfr1_dom : RELAT_1.dom fr1 = RELAT_1.dom (FINSEQ_1.concat p (FINSEQ_1.singletonSeq d)) := by
            rw [← FINSEQ_1.def3 hfr1_fs, ← FINSEQ_1.def3 hpd.1, hfr1_len, hlen_pd]
          have hfr1_int : FINSEQ_1.isFinSequenceOf NUMBERS.INT fr1 := ⟨hfr1_fs, fun z hz => by
            obtain ⟨b, hb_dom, rfl⟩ := (FUNCT_1.def3 hfr1_fs.1.2).mp hz
            rw [hfr1_val b hb_dom]; dsimp only [F]
            by_cases hbl : b = FINSEQ_1.len p +ᶜ FUNCT_3.one
            · rw [ite_eq_left hbl]; exact neg_isInt htI
            · rw [ite_eq_right hbl]
              have hb_pd : b ∈ RELAT_1.dom (FINSEQ_1.concat p (FINSEQ_1.singletonSeq d)) := hfr1_dom ▸ hb_dom
              rw [← FINSEQ_1.def3 hpd.1, hlen_pd] at hb_pd
              obtain ⟨hbN, h1b, hble⟩ := (FINSEQ_1.def1 _ _).mp hb_pd
              have hb_le_p : b ≤ᵉ FINSEQ_1.len p := (NAT_1.th13 hbN (FINSEQ_1.len_isNatural hp.1)).mp ⟨hble, hbl⟩
              have hb_p : b ∈ RELAT_1.dom p := by rw [← FINSEQ_1.def3 hp.1]; exact (FINSEQ_1.def1 _ _).mpr ⟨hbN, h1b, hb_le_p⟩
              have hb_fr1p : b ∈ RELAT_1.dom fr1_p := by rw [← FINSEQ_1.def3 hfr1_p.1, hlen_fr1_p, FINSEQ_1.def3 hp.1]; exact hb_p
              exact add_isInt (hfr1_p.2 _ ((FUNCT_1.def3 hfr1_p.1.1.2).mpr ⟨b, hb_fr1p, rfl⟩))
                (mul_isInt (nat_isInt (mem_NAT_nat (th21 hp hbN hb_p))) hsI)⟩
          -- Check that for every b ∈ dom(p ^ <*d*>), (p^<*d*>).b * fr1.b + fr.b = C + Product(p) * s!
          have hval_all : ∀ b, ORDINAL1.isNatural b → b ∈ RELAT_1.dom (FINSEQ_1.concat p (FINSEQ_1.singletonSeq d)) →
              FUNCT_1.apply (FINSEQ_1.concat p (FINSEQ_1.singletonSeq d)) b *ᶜ FUNCT_1.apply fr1 b +ᶜ FUNCT_1.apply fr b =
                C +ᶜ RVSUM_1.Product p *ᶜ s := by
            intro b hbN hb_pd
            have hb_fr1 : b ∈ RELAT_1.dom fr1 := hfr1_dom.symm ▸ hb_pd
            rw [hfr1_val b hb_fr1]; dsimp only [F]
            by_cases hbl : b = FINSEQ_1.len p +ᶜ FUNCT_3.one
            · subst hbl
              rw [ite_eq_left rfl]
              have h1s : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq d) := by
                rw [← FINSEQ_1.def3 hsd.1, FINSEQ_1.len_singletonSeq]
                exact (FINSEQ_1.def1 _ _).mpr ⟨one_nat, XXREAL_0.le_refl (nat_isExtReal one_nat), XXREAL_0.le_refl (nat_isExtReal one_nat)⟩
              rw [(FINSEQ_1.def7 hp.1 hsd.1).2.2 FUNCT_3.one h1s, (FINSEQ_1.def8 d).2]
              have h1 := congrArg (fun z => z +ᶜ C -ᶜ (d *ᶜ t)) hst
              have hP := nat_isComplex (Product_nat_isNatural hp)
              have hsC := int_isComplex hsI; have hdC := nat_isComplex hdN; have htC := int_isComplex htI
              have hrlC := int_isComplex hr_lastI; have hCC := int_isComplex hCI
              rw [← XCMPLX_1.th27 hrlC hCC,
                  XCMPLX_1.th29 (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex hP hsC) (XCMPLX_0.mul_isComplex hdC htC)) hCC (XCMPLX_0.mul_isComplex hdC htC),
                  ← XCMPLX_1.th26 (XCMPLX_0.mul_isComplex hP hsC) (XCMPLX_0.mul_isComplex hdC htC)] at h1
              rw [XCMPLX_0.mul_comm hdC (XCMPLX_0.neg_isComplex htC), XCMPLX_1.th174 htC hdC,
                  XCMPLX_0.mul_comm htC hdC, XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (XCMPLX_0.mul_isComplex hdC htC)) hrlC,
                  ← XCMPLX_0.def8, ← h1, XCMPLX_0.add_comm (XCMPLX_0.mul_isComplex hP hsC) hCC]
            · rw [ite_eq_right hbl]
              have hb_pd' := hb_pd
              rw [← FINSEQ_1.def3 hpd.1, hlen_pd] at hb_pd'
              obtain ⟨_, h1b, hble⟩ := (FINSEQ_1.def1 _ _).mp hb_pd'
              have hb_le_p : b ≤ᵉ FINSEQ_1.len p := (NAT_1.th13 hbN (FINSEQ_1.len_isNatural hp.1)).mp ⟨hble, hbl⟩
              have hb_p : b ∈ RELAT_1.dom p := by rw [← FINSEQ_1.def3 hp.1]; exact (FINSEQ_1.def1 _ _).mpr ⟨hbN, h1b, hb_le_p⟩
              have hb_fr1p : b ∈ RELAT_1.dom fr1_p := by rw [← FINSEQ_1.def3 hfr1_p.1, hlen_fr1_p, FINSEQ_1.def3 hp.1]; exact hb_p
              have hfr_b_eq : FUNCT_1.apply fr_p b = FUNCT_1.apply fr b :=
                (((def1 hfr.1 (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp.1) one_nat)).2 hlast_fr).2 b hbN).1 ⟨hble, hbl⟩
              rw [(FINSEQ_1.def7 hp.1 hsd.1).2.1 b hb_p, ← hfr_b_eq]
              have hpbN := mem_NAT_nat (hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨b, hb_p, rfl⟩))
              have hpbC := nat_isComplex hpbN
              have hfr1pbC := int_isComplex (hfr1_p.2 _ ((FUNCT_1.def3 hfr1_p.1.1.2).mpr ⟨b, hb_fr1p, rfl⟩))
              have hfrpbC := int_isComplex (hfr_p.2 _ ((FUNCT_1.def3 hfr_p.1.1.2).mpr ⟨b, by rw [← FINSEQ_1.def3 hfr_p.1, hlen_fr_p, FINSEQ_1.def3 hp.1]; exact hb_p, rfl⟩))
              have hqC := nat_isComplex (mem_NAT_nat (th21 hp hbN hb_p))
              have hsC := int_isComplex hsI
              rw [XCMPLX_1.th8 hpbC hfr1pbC (XCMPLX_0.mul_isComplex hqC hsC),
                  XCMPLX_0.add_comm (XCMPLX_0.mul_isComplex hpbC hfr1pbC) (XCMPLX_0.mul_isComplex hpbC (XCMPLX_0.mul_isComplex hqC hsC)),
                  ← XCMPLX_1.th1 (XCMPLX_0.mul_isComplex hpbC (XCMPLX_0.mul_isComplex hqC hsC)) (XCMPLX_0.mul_isComplex hpbC hfr1pbC) hfrpbC,
                  hsol_p b hbN hb_p, XCMPLX_0.add_comm (XCMPLX_0.mul_isComplex hpbC (XCMPLX_0.mul_isComplex hqC hsC)) (int_isComplex hCI)]
              -- Show p.b * ((Product p / p.b) * s) = Product p * s (even if p.b = 0, then Product p = 0!)
              have hmul : FUNCT_1.apply p b *ᶜ ((RVSUM_1.Product p /ᶜ FUNCT_1.apply p b) *ᶜ s) = RVSUM_1.Product p *ᶜ s := by
                by_cases hpb0 : FUNCT_1.apply p b = ∅
                · obtain ⟨f1, f2, hf1, hf2, hp_eq, _⟩ := split_at_Del hp hbN hb_p
                  have hSub : NUMBERS.NAT ⊆ NUMBERS.COMPLEX := fun z hz =>
                    NUMBERS.th11 z (NUMBERS.th12 z (NUMBERS.th14 z (NUMBERS.th17 z hz)))
                  have hP0 : RVSUM_1.Product p = ∅ := by
                    have h := congrArg RVSUM_1.Product hp_eq
                    rw [hpb0, RVSUM_1.th97 (isFinSeqOf_subset hSub (concat_isFinSequenceOf hf1 (FINSEQ_1.th74 (nat_mem_NAT zero_nat))))
                          (isFinSeqOf_subset hSub hf2),
                        RVSUM_1.th96 (isFinSeqOf_subset hSub hf1) (nat_isComplex zero_nat),
                        mul_zero_r (nat_isComplex (Product_nat_isNatural hf1)),
                        XCMPLX_0.mul_comm (nat_isComplex zero_nat) (nat_isComplex (Product_nat_isNatural hf2)),
                        mul_zero_r (nat_isComplex (Product_nat_isNatural hf2))] at h
                    exact h
                  have h0s := XCMPLX_0.mul_isComplex (XCMPLX_0.div_isComplex (nat_isComplex zero_nat) (nat_isComplex zero_nat)) hsC
                  rw [hpb0, hP0, XCMPLX_0.mul_comm (nat_isComplex zero_nat) h0s, mul_zero_r h0s,
                      XCMPLX_0.mul_comm (nat_isComplex zero_nat) hsC, mul_zero_r hsC]
                · rw [XCMPLX_1.th4 hpbC hqC hsC,
                      XCMPLX_0.mul_comm hpbC hqC,
                      XCMPLX_1.th87 (nat_isComplex (Product_nat_isNatural hp)) hpbC hpb0]
              rw [hmul]
          refine ⟨fr1, hfr1_int, hfr1_len.trans hlen_pd.symm, fun b hbN hb_pd => ?_⟩
          rw [hval_all b hbN hb_pd, hval_all FUNCT_3.one one_nat h1_pd]
      ) hfp
  exact hmain hlen2 hrp fr hfr hlen_eq

/-! ## Section 6: Thue's Theorem (`Th38`) and Integer Division Negation (`Th41`–`Th42`) -/

/-- `WSIERP_1:38` (**Thue's Theorem**): `a ≠ 0 ∧ a gcd k = 1 → ∃ b e : Nat, 0 < b ≤ sqrt a ∧ 0 < e ≤ sqrt a ∧ (a | k*b + e ∨ a | k*b - e)`. -/
theorem th38 {a k : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hk : INT_1.isInteger k)
    (ha0 : a ≠ ∅) (hrp : INT_2.gcd a k = FUNCT_3.one) :
    ∃ b e, ORDINAL1.isNatural b ∧ ORDINAL1.isNatural e ∧
      b ≠ ∅ ∧ e ≠ ∅ ∧ b ≤ᵉ SQUARE_1.sqrt a ∧ e ≤ᵉ SQUARE_1.sqrt a ∧
      (INT_1.divides a (k *ᶜ b +ᶜ e) ∨ INT_1.divides a (k *ᶜ b -ᶜ e)) := by
  have ha1 : FUNCT_3.one ≤ᵉ a := nat_ge_one_of_pos ha ⟨NAT_1.th2 ha, fun h => ha0 h.symm⟩
  by_cases ha_eq1 : a = FUNCT_3.one
  · subst ha_eq1
    refine ⟨FUNCT_3.one, FUNCT_3.one, one_nat, one_nat, zero_lt_one.2.symm, zero_lt_one.2.symm,
      SQUARE_1.th18.symm ▸ XXREAL_0.le_refl (nat_isExtReal one_nat),
      SQUARE_1.th18.symm ▸ XXREAL_0.le_refl (nat_isExtReal one_nat),
      Or.inl (INT_2.th12 (add_isInt (mul_isInt hk (nat_isInt one_nat)) (nat_isInt one_nat))).2.1⟩
  · have ha_gt1 : FUNCT_3.one <ᵉ a := ⟨ha1, fun h => ha_eq1 h.symm⟩
    have ha_pos : (∅ : TarskiSet.{u}) <ᵉ a := ⟨NAT_1.th2 ha, fun h => ha0 h.symm⟩
    have hsqR : XREAL_0.isReal (SQUARE_1.sqrt a) := SQUARE_1.sqrt_isReal a
    have hsq_pos : (∅ : TarskiSet.{u}) <ᵉ SQUARE_1.sqrt a := SQUARE_1.th25 (nat_isReal ha) ha_pos
    have hsq_gt1 : FUNCT_3.one <ᵉ SQUARE_1.sqrt a := by
      rw [← SQUARE_1.th18]; exact SQUARE_1.th27 one_isReal (nat_isReal ha) zero_lt_one.1 ha_gt1
    have hsq_lt_a : SQUARE_1.sqrt a <ᵉ a := by
      have h1 := XREAL_1.th68 one_isReal (nat_isReal ha) (nat_isReal ha) ha_pos ha_gt1
      rw [XCMPLX_0.mul_comm (real_isComplex one_isReal) (nat_isComplex ha), mul_one_r (nat_isComplex ha)] at h1
      have h2 := SQUARE_1.th27 (nat_isReal ha) (XREAL_0.mul_isReal (nat_isReal ha) (nat_isReal ha)) (NAT_1.th2 ha) h1
      have hsq_aa : SQUARE_1.sqrt (a *ᶜ a) = a :=
        SQUARE_1.def2_uniq (XREAL_0.mul_isReal (nat_isReal ha) (nat_isReal ha)) (nat_isReal ha)
          (XREAL_1.th127 (nat_isReal ha) (nat_isReal ha) (NAT_1.th2 ha) (NAT_1.th2 ha)) (NAT_1.th2 ha) rfl
      rw [hsq_aa] at h2; exact h2
    let d := INT_1.floor (SQUARE_1.sqrt a)
    have hdI : INT_1.isInteger d := INT_1.floor_isInteger (SQUARE_1.sqrt a)
    have hd_spec := (INT_1.def6 hsqR hdI).mp rfl
    have hd_le_sq : d ≤ᵉ SQUARE_1.sqrt a := hd_spec.1
    have hd_lt_a : d <ᵉ a := lt_of_le_of_lt (int_isReal hdI) hsqR (nat_isReal ha) hd_le_sq hsq_lt_a
    have hdN : ORDINAL1.isNatural d := by
      have hpos : (∅ : TarskiSet.{u}) <ᵉ SQUARE_1.sqrt a -ᶜ FUNCT_3.one :=
        XREAL_1.th50 one_isReal hsqR hsq_gt1
      have hd_pos : (∅ : TarskiSet.{u}) <ᵉ d :=
        lt_of_le_of_lt zero_isReal (XREAL_0.sub_isReal hsqR one_isReal) (int_isReal hdI) hpos.1 hd_spec.2
      exact mem_NAT_nat (INT_1.th3 hdI hd_pos.1)
    let d1 := d +ᶜ FUNCT_3.one
    have hd1N : ORDINAL1.isNatural d1 := NAT_1.add_isNatural hdN one_nat
    have hd1_pos : (∅ : TarskiSet.{u}) <ᵉ d1 :=
      lt_of_le_of_lt zero_isReal (nat_isReal hdN) (nat_isReal hd1N) (NAT_1.th2 hdN)
        (XREAL_1.th29 one_isReal (nat_isReal hdN) zero_lt_one)
    have hd1_ne : d1 ≠ ∅ := hd1_pos.2.symm
    let e1 := d1 *ᶜ d1
    have he1N : ORDINAL1.isNatural e1 := NAT_1.mul_isNatural hd1N hd1N
    -- a < e1 because sqrt a < d1
    have ha_lt_e1 : a <ᵉ e1 := by
      have hsq_lt_d1 : SQUARE_1.sqrt a <ᵉ d1 := by
        have h6 := (XREAL_1.th6 (XREAL_0.sub_isReal hsqR one_isReal) (nat_isReal hdN) one_isReal).mp hd_spec.2.1
        rw [← XCMPLX_1.th27 (real_isComplex hsqR) (real_isComplex one_isReal)] at h6
        refine ⟨h6, fun heq => hd_spec.2.2 ?_⟩
        rw [heq, ← XCMPLX_1.th26 (nat_isComplex hdN) (real_isComplex one_isReal)]
      have h := SQUARE_1.th16 hsqR (nat_isReal hd1N) hsq_pos.1 hsq_lt_d1
      rw [(SQUARE_1.def2 (nat_isReal ha) (NAT_1.th2 ha)).2] at h
      exact h
    -- Pigeonhole on F(v) = 1 + ((k * ((v - 1) div d1) + ((v - 1) mod d1)) mod a) for v ∈ Seg e1!
    let F := fun v => FUNCT_3.one +ᶜ INT_1.intMod (k *ᶜ INT_1.intDiv (v -ᶜ FUNCT_3.one) d1 +ᶜ INT_1.intMod (v -ᶜ FUNCT_3.one) d1) a
    obtain ⟨fs, hfs, hfs_len, hfs_val⟩ := FINSEQ_1.sch_SeqLambda he1N F
    have hfs_rng : RELAT_1.rng fs ⊆ FINSEQ_1.Seg a := by
      intro z hz
      obtain ⟨v, hv_dom, rfl⟩ := (FUNCT_1.def3 hfs.1.2).mp hz
      rw [hfs_val v hv_dom]
      have hvN : ORDINAL1.isNatural v := by rw [← FINSEQ_1.def3 hfs] at hv_dom; exact ((FINSEQ_1.def1 _ _).mp hv_dom).1
      let arg := k *ᶜ INT_1.intDiv (v -ᶜ FUNCT_3.one) d1 +ᶜ INT_1.intMod (v -ᶜ FUNCT_3.one) d1
      have hargI : INT_1.isInteger arg :=
        add_isInt (mul_isInt hk (INT_1.intDiv_isInteger (v -ᶜ FUNCT_3.one) d1))
          (INT_1.intMod_isInteger (sub_isInt (nat_isInt hvN) (nat_isInt one_nat)) (nat_isInt hd1N))
      have hmN : ORDINAL1.isNatural (INT_1.intMod arg a) :=
        mem_NAT_nat (INT_1.th3 (INT_1.intMod_isInteger hargI (nat_isInt ha)) (NEWTON.th64 hargI (nat_isInt ha) (NAT_1.th2 ha)))
      have hm_lt : INT_1.intMod arg a <ᵉ a := NEWTON.th65 hargI (nat_isInt ha) ha_pos
      have h1m_le : FUNCT_3.one +ᶜ INT_1.intMod arg a ≤ᵉ a := by
        rw [XCMPLX_0.add_comm (real_isComplex one_isReal) (nat_isComplex hmN)]
        exact add_one_le_of_lt hmN ha hm_lt
      exact (FINSEQ_1.def1 _ _).mpr ⟨NAT_1.add_isNatural one_nat hmN, NAT_1.th11 one_nat hmN, h1m_le⟩
    have hnot11 : ¬ FUNCT_1.isOneToOne fs := fun h11 => by
      have hsub : RELAT_1.rng fs ⊆ RELAT_1.dom fs := fun z hz => by
        rw [← FINSEQ_1.def3 hfs, hfs_len]
        exact (FINSEQ_1.th5 ha he1N).mp ha_lt_e1.1 z (hfs_rng z hz)
      have heq_rd := FINSEQ_4.th59 hfs hsub h11
      have hse_sub : FINSEQ_1.Seg e1 ⊆ FINSEQ_1.Seg a := by
        rw [← hfs_len, FINSEQ_1.def3 hfs, ← heq_rd]; exact hfs_rng
      have he1_le_a := (FINSEQ_1.th5 he1N ha).mpr hse_sub
      exact ha_lt_e1.2 (le_antisymm (nat_isReal ha) (nat_isReal he1N) ha_lt_e1.1 he1_le_a)
    -- Extract distinct v1 ≠ v2 ∈ dom fs with fs.v1 = fs.v2!
    have hex_pair : ∃ v1 v2, v1 ∈ RELAT_1.dom fs ∧ v2 ∈ RELAT_1.dom fs ∧ v1 ≠ v2 ∧ FUNCT_1.apply fs v1 = FUNCT_1.apply fs v2 := by
      exact Classical.byContradiction fun h => hnot11 fun v1 v2 hv1 hv2 heq =>
        Classical.byContradiction fun hne => h ⟨v1, v2, hv1, hv2, hne, heq⟩
    obtain ⟨v1, v2, hv1, hv2, hv_ne, hfv_eq⟩ := hex_pair
    rw [hfs_val v1 hv1, hfs_val v2 hv2] at hfv_eq
    have hv1_seg := hv1; rw [← FINSEQ_1.def3 hfs, hfs_len] at hv1_seg
    have hv2_seg := hv2; rw [← FINSEQ_1.def3 hfs, hfs_len] at hv2_seg
    obtain ⟨hv1N, h1v1, hv1_le⟩ := (FINSEQ_1.def1 _ _).mp hv1_seg
    obtain ⟨hv2N, h1v2, hv2_le⟩ := (FINSEQ_1.def1 _ _).mp hv2_seg
    let x1 := INT_1.intDiv (v1 -ᶜ FUNCT_3.one) d1
    let y1 := INT_1.intMod (v1 -ᶜ FUNCT_3.one) d1
    let x2 := INT_1.intDiv (v2 -ᶜ FUNCT_3.one) d1
    let y2 := INT_1.intMod (v2 -ᶜ FUNCT_3.one) d1
    have hx1I := INT_1.intDiv_isInteger (v1 -ᶜ FUNCT_3.one) d1
    have hy1I := INT_1.intMod_isInteger (sub_isInt (nat_isInt hv1N) (nat_isInt one_nat)) (nat_isInt hd1N)
    have hx2I := INT_1.intDiv_isInteger (v2 -ᶜ FUNCT_3.one) d1
    have hy2I := INT_1.intMod_isInteger (sub_isInt (nat_isInt hv2N) (nat_isInt one_nat)) (nat_isInt hd1N)
    -- Show 0 ≤ x1, x2 ≤ d and 0 ≤ y1, y2 ≤ d
    have hbound : ∀ v, ORDINAL1.isNatural v → FUNCT_3.one ≤ᵉ v → v ≤ᵉ e1 →
        (∅ : TarskiSet.{u}) ≤ᵉ INT_1.intDiv (v -ᶜ FUNCT_3.one) d1 ∧
        INT_1.intDiv (v -ᶜ FUNCT_3.one) d1 ≤ᵉ d ∧
        (∅ : TarskiSet.{u}) ≤ᵉ INT_1.intMod (v -ᶜ FUNCT_3.one) d1 ∧
        INT_1.intMod (v -ᶜ FUNCT_3.one) d1 ≤ᵉ d := by
      intro v hvN h1v hvle
      have hv1_subN : ORDINAL1.isNatural (v -ᶜ FUNCT_3.one) :=
        mem_NAT_nat (INT_1.th3 (sub_isInt (nat_isInt hvN) (nat_isInt one_nat)) (XREAL_1.th48 one_isReal (nat_isReal hvN) h1v))
      have hyN : ORDINAL1.isNatural (INT_1.intMod (v -ᶜ FUNCT_3.one) d1) :=
        mem_NAT_nat (INT_1.th3 (INT_1.intMod_isInteger (nat_isInt hv1_subN) (nat_isInt hd1N)) (NEWTON.th64 (nat_isInt hv1_subN) (nat_isInt hd1N) (NAT_1.th2 hd1N)))
      have hy_lt : INT_1.intMod (v -ᶜ FUNCT_3.one) d1 <ᵉ d1 := NEWTON.th65 (nat_isInt hv1_subN) (nat_isInt hd1N) hd1_pos
      have hy_le : INT_1.intMod (v -ᶜ FUNCT_3.one) d1 ≤ᵉ d := (NAT_1.th13 hyN hdN).mp hy_lt
      have hx_ge0 : (∅ : TarskiSet.{u}) ≤ᵉ INT_1.intDiv (v -ᶜ FUNCT_3.one) d1 := by
        have hfl := (INT_1.def6 (XREAL_0.div_isReal (nat_isReal hv1_subN) (nat_isReal hd1N))
          (INT_1.intDiv_isInteger (v -ᶜ FUNCT_3.one) d1)).mp rfl
        have hge := XREAL_1.th136 (nat_isReal hv1_subN) (nat_isReal hd1N) (NAT_1.th2 hv1_subN) (NAT_1.th2 hd1N)
        have h1 := (XREAL_1.th9 zero_isReal (XREAL_0.div_isReal (nat_isReal hv1_subN) (nat_isReal hd1N)) one_isReal).mp hge
        rw [XCMPLX_1.th149 (real_isComplex one_isReal)] at h1
        have hneg := lt_of_le_of_lt (XREAL_0.neg_isReal one_isReal) (XREAL_0.sub_isReal (XREAL_0.div_isReal (nat_isReal hv1_subN) (nat_isReal hd1N)) one_isReal) (int_isReal (INT_1.intDiv_isInteger (v -ᶜ FUNCT_3.one) d1)) h1 hfl.2
        have h := INT_1.th7 (neg_isInt (nat_isInt one_nat)) (INT_1.intDiv_isInteger (v -ᶜ FUNCT_3.one) d1) hneg
        rw [XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (real_isComplex one_isReal)) (real_isComplex one_isReal),
            ← XCMPLX_0.def8, XCMPLX_1.th14 (real_isComplex one_isReal)] at h
        exact h
      have hxN : ORDINAL1.isNatural (INT_1.intDiv (v -ᶜ FUNCT_3.one) d1) :=
        mem_NAT_nat (INT_1.th3 (INT_1.intDiv_isInteger (v -ᶜ FUNCT_3.one) d1) hx_ge0)
      have hx_lt : INT_1.intDiv (v -ᶜ FUNCT_3.one) d1 <ᵉ d1 := by
        have hfl := ((INT_1.def6 (XREAL_0.div_isReal (nat_isReal hv1_subN) (nat_isReal hd1N)) (nat_isInt hxN)).mp rfl).1
        have hsub_lt : v -ᶜ FUNCT_3.one <ᵉ e1 := by
          have h1 := (XREAL_1.th9 (nat_isReal hvN) (nat_isReal he1N) one_isReal).mp hvle
          have h2 : e1 -ᶜ FUNCT_3.one <ᵉ e1 := by
            have h := XREAL_1.th29 one_isReal (XREAL_0.sub_isReal (nat_isReal he1N) one_isReal) zero_lt_one
            rw [← XCMPLX_1.th27 (nat_isComplex he1N) (real_isComplex one_isReal)] at h; exact h
          exact lt_of_le_of_lt (nat_isReal hv1_subN) (XREAL_0.sub_isReal (nat_isReal he1N) one_isReal) (nat_isReal he1N) h1 h2
        have hdiv_lt : (v -ᶜ FUNCT_3.one) /ᶜ d1 <ᵉ d1 := by
          have h := XREAL_1.th74 (nat_isReal hv1_subN) (nat_isReal he1N) (nat_isReal hd1N) hd1_pos hsub_lt
          rw [← XCMPLX_1.th89 (nat_isComplex hd1N) (nat_isComplex hd1N) hd1_ne] at h; exact h
        exact lt_of_le_of_lt (nat_isReal hxN) (XREAL_0.div_isReal (nat_isReal hv1_subN) (nat_isReal hd1N)) (nat_isReal hd1N) hfl hdiv_lt
      exact ⟨hx_ge0, (NAT_1.th13 hxN hdN).mp hx_lt, NAT_1.th2 hyN, hy_le⟩
    obtain ⟨hx1_0, hx1_d, hy1_0, hy1_d⟩ := hbound v1 hv1N h1v1 hv1_le
    obtain ⟨hx2_0, hx2_d, hy2_0, hy2_d⟩ := hbound v2 hv2N h1v2 hv2_le
    let x := x1 -ᶜ x2
    let y := y1 -ᶜ y2
    have hxI := sub_isInt hx1I hx2I
    have hyI := sub_isInt hy1I hy2I
    have hxy_ne : x ≠ ∅ ∨ y ≠ ∅ := Classical.byContradiction fun h => by
      have hx0 : x1 = x2 := by
        have h0 : x1 -ᶜ x2 = ∅ := Classical.byContradiction fun hne => h (Or.inl hne)
        have h1 := XCMPLX_1.th27 (int_isComplex hx1I) (int_isComplex hx2I)
        rw [h0, XCMPLX_0.add_comm (nat_isComplex zero_nat) (int_isComplex hx2I), add_zero_r (int_isComplex hx2I)] at h1; exact h1
      have hy0 : y1 = y2 := by
        have h0 : y1 -ᶜ y2 = ∅ := Classical.byContradiction fun hne => h (Or.inr hne)
        have h1 := XCMPLX_1.th27 (int_isComplex hy1I) (int_isComplex hy2I)
        rw [h0, XCMPLX_0.add_comm (nat_isComplex zero_nat) (int_isComplex hy2I), add_zero_r (int_isComplex hy2I)] at h1; exact h1
      have hv_eq : v1 -ᶜ FUNCT_3.one = v2 -ᶜ FUNCT_3.one := by
        rw [NEWTON.th66 (sub_isInt (nat_isInt hv1N) (nat_isInt one_nat)) (nat_isInt hd1N) hd1_ne,
            NEWTON.th66 (sub_isInt (nat_isInt hv2N) (nat_isInt one_nat)) (nat_isInt hd1N) hd1_ne]
        change x1 *ᶜ d1 +ᶜ y1 = x2 *ᶜ d1 +ᶜ y2; rw [hx0, hy0]
      have h1 := congrArg (fun z => z +ᶜ FUNCT_3.one) hv_eq
      rw [← XCMPLX_1.th27 (nat_isComplex hv1N) (real_isComplex one_isReal),
          ← XCMPLX_1.th27 (nat_isComplex hv2N) (real_isComplex one_isReal)] at h1
      exact hv_ne h1
    -- a divides k * x + y!
    have hmod_eq : INT_1.intMod (k *ᶜ x1 +ᶜ y1) a = INT_1.intMod (k *ᶜ x2 +ᶜ y2) a := by
      dsimp only [F] at hfv_eq
      change FUNCT_3.one +ᶜ INT_1.intMod (k *ᶜ x1 +ᶜ y1) a = FUNCT_3.one +ᶜ INT_1.intMod (k *ᶜ x2 +ᶜ y2) a at hfv_eq
      have hm1C := int_isComplex (INT_1.intMod_isInteger (add_isInt (mul_isInt hk hx1I) hy1I) (nat_isInt ha))
      have hm2C := int_isComplex (INT_1.intMod_isInteger (add_isInt (mul_isInt hk hx2I) hy2I) (nat_isInt ha))
      rw [XCMPLX_0.add_comm (real_isComplex one_isReal) hm1C, XCMPLX_0.add_comm (real_isComplex one_isReal) hm2C] at hfv_eq
      exact XCMPLX_1.th2 hm1C hm2C (real_isComplex one_isReal) hfv_eq
    have hdiv_xy : INT_1.divides a (k *ᶜ x +ᶜ y) := by
      let u1 := k *ᶜ x1 +ᶜ y1; let u2 := k *ᶜ x2 +ᶜ y2
      have hu1I := add_isInt (mul_isInt hk hx1I) hy1I
      have hu2I := add_isInt (mul_isInt hk hx2I) hy2I
      have h1 := NEWTON.th66 hu1I (nat_isInt ha) ha0
      have h2 := NEWTON.th66 hu2I (nat_isInt ha) ha0
      have hsub_u : u1 -ᶜ u2 = (INT_1.intDiv u1 a -ᶜ INT_1.intDiv u2 a) *ᶜ a := by
        -- direct: (q1*a + r) - (q2*a + r) = (q1 - q2)*a
        have hq1C := int_isComplex (INT_1.intDiv_isInteger u1 a)
        have hq2C := int_isComplex (INT_1.intDiv_isInteger u2 a)
        have hrC := int_isComplex (INT_1.intMod_isInteger hu1I (nat_isInt ha))
        have haC := nat_isComplex ha
        have hdir : (INT_1.intDiv u1 a *ᶜ a +ᶜ INT_1.intMod u1 a) -ᶜ (INT_1.intDiv u2 a *ᶜ a +ᶜ INT_1.intMod u1 a) =
            (INT_1.intDiv u1 a -ᶜ INT_1.intDiv u2 a) *ᶜ a := by
          rw [XCMPLX_1.th36 (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex hq1C haC) hrC) (XCMPLX_0.mul_isComplex hq2C haC) hrC,
              XCMPLX_1.th29 (XCMPLX_0.mul_isComplex hq1C haC) hrC (XCMPLX_0.mul_isComplex hq2C haC),
              ← XCMPLX_1.th26 (XCMPLX_0.sub_isComplex (XCMPLX_0.mul_isComplex hq1C haC) (XCMPLX_0.mul_isComplex hq2C haC)) hrC,
              XCMPLX_0.mul_comm hq1C haC, XCMPLX_0.mul_comm hq2C haC, ← XCMPLX_1.th40 haC hq1C hq2C,
              XCMPLX_0.mul_comm haC (XCMPLX_0.sub_isComplex hq1C hq2C)]
        have hcomb : u1 -ᶜ u2 = (INT_1.intDiv u1 a *ᶜ a +ᶜ INT_1.intMod u1 a) -ᶜ (INT_1.intDiv u2 a *ᶜ a +ᶜ INT_1.intMod u1 a) := by
          rw [← h1, hmod_eq, ← h2]
        exact hcomb.trans hdir
      have hu_eq : u1 -ᶜ u2 = k *ᶜ x +ᶜ y := by
        have hkC := int_isComplex hk; have hx1C := int_isComplex hx1I; have hx2C := int_isComplex hx2I
        have hy1C := int_isComplex hy1I; have hy2C := int_isComplex hy2I
        show (k *ᶜ x1 +ᶜ y1) -ᶜ (k *ᶜ x2 +ᶜ y2) = k *ᶜ (x1 -ᶜ x2) +ᶜ (y1 -ᶜ y2)
        rw [XCMPLX_1.th36 (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex hkC hx1C) hy1C) (XCMPLX_0.mul_isComplex hkC hx2C) hy2C,
            XCMPLX_1.th29 (XCMPLX_0.mul_isComplex hkC hx1C) hy1C (XCMPLX_0.mul_isComplex hkC hx2C),
            XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex (XCMPLX_0.mul_isComplex hkC hx1C) (XCMPLX_0.mul_isComplex hkC hx2C)) hy1C,
            XCMPLX_1.th29 hy1C (XCMPLX_0.sub_isComplex (XCMPLX_0.mul_isComplex hkC hx1C) (XCMPLX_0.mul_isComplex hkC hx2C)) hy2C,
            XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex hy1C hy2C) (XCMPLX_0.sub_isComplex (XCMPLX_0.mul_isComplex hkC hx1C) (XCMPLX_0.mul_isComplex hkC hx2C)),
            ← XCMPLX_1.th40 hkC hx1C hx2C]
      refine (INT_1.def3 _ _).mpr ⟨INT_1.intDiv u1 a -ᶜ INT_1.intDiv u2 a,
        sub_isInt (INT_1.intDiv_isInteger u1 a) (INT_1.intDiv_isInteger u2 a), ?_⟩
      rw [← hu_eq, hsub_u, XCMPLX_0.mul_comm (nat_isComplex ha) (int_isComplex (sub_isInt (INT_1.intDiv_isInteger u1 a) (INT_1.intDiv_isInteger u2 a)))]
    -- Bounds: |x| ≤ d and |y| ≤ d, hence |x| < a and |y| < a, hence x ≠ 0 and y ≠ 0!
    have habs_le : ∀ u v, INT_1.isInteger u → INT_1.isInteger v →
        (∅ : TarskiSet.{u}) ≤ᵉ u → u ≤ᵉ d → (∅ : TarskiSet.{u}) ≤ᵉ v → v ≤ᵉ d →
        COMPLEX1.cabs (u -ᶜ v) ≤ᵉ d := by
      intro u v huI hvI hu0 hud hv0 hvd
      refine (ABSVALUE.th5 (int_isReal (sub_isInt huI hvI)) (nat_isReal hdN)).mp ⟨?_, ?_⟩
      · have h1 := (XREAL_1.th9 zero_isReal (int_isReal huI) (int_isReal hvI)).mp hu0
        rw [XCMPLX_1.th149 (int_isComplex hvI)] at h1
        have h2 := (XREAL_1.th24 (int_isReal hvI) (nat_isReal hdN)).mp hvd
        exact le_trans (XREAL_0.neg_isReal (nat_isReal hdN)) (XREAL_0.neg_isReal (int_isReal hvI)) (int_isReal (sub_isInt huI hvI)) h2 h1
      · have h1 := (XREAL_1.th10 zero_isReal (int_isReal hvI) (int_isReal huI)).mp hv0
        have hu0' : u -ᶜ ∅ = u := by rw [XCMPLX_0.def8, neg_zero_eq, add_zero_r (int_isComplex huI)]
        rw [hu0'] at h1
        exact le_trans (int_isReal (sub_isInt huI hvI)) (int_isReal huI) (nat_isReal hdN) h1 hud
    have hbx_d : COMPLEX1.cabs x ≤ᵉ d := habs_le x1 x2 hx1I hx2I hx1_0 hx1_d hx2_0 hx2_d
    have hby_d : COMPLEX1.cabs y ≤ᵉ d := habs_le y1 y2 hy1I hy2I hy1_0 hy1_d hy2_0 hy2_d
    have hbN := mem_NAT_nat (INT_2.abs_mem_NAT hxI)
    have heN := mem_NAT_nat (INT_2.abs_mem_NAT hyI)
    have hbx_lt_a : COMPLEX1.cabs x <ᵉ a := lt_of_le_of_lt (nat_isReal hbN) (nat_isReal hdN) (nat_isReal ha) hbx_d hd_lt_a
    have hby_lt_a : COMPLEX1.cabs y <ᵉ a := lt_of_le_of_lt (nat_isReal heN) (nat_isReal hdN) (nat_isReal ha) hby_d hd_lt_a
    have hy_ne : y ≠ ∅ := fun hy0 => by
      have hdiv_x : INT_1.divides a x := by
        rw [hy0, add_zero_r (int_isComplex (mul_isInt hk hxI))] at hdiv_xy
        exact th29 (nat_isInt ha) hk hxI hdiv_xy hrp
      have hdiv_bx : INT_1.divides a (COMPLEX1.cabs x) := by
        rcases ABSVALUE.th1 (int_isReal hxI) with h | h
        · rw [h]; exact hdiv_x
        · rw [h]; exact ((INT_2.th10 (nat_isInt ha) hxI).1).mp hdiv_x
      have hbx0 : COMPLEX1.cabs x = ∅ := Classical.byContradiction fun hne =>
        hbx_lt_a.2 (le_antisymm (nat_isReal hbN) (nat_isReal ha) hbx_lt_a.1
          (NAT_D.th7 ha hbN ⟨NAT_1.th2 hbN, fun h => hne h.symm⟩ hdiv_bx))
      exact (hxy_ne.resolve_right (fun h => h hy0)) ((ABSVALUE.th2 (int_isReal hxI)).mpr hbx0)
    have hx_ne : x ≠ ∅ := fun hx0 => by
      have hdiv_y : INT_1.divides a y := by
        rw [hx0, mul_zero_r (int_isComplex hk), XCMPLX_0.add_comm (nat_isComplex zero_nat) (int_isComplex hyI),
            add_zero_r (int_isComplex hyI)] at hdiv_xy
        exact hdiv_xy
      have hdiv_by : INT_1.divides a (COMPLEX1.cabs y) := by
        rcases ABSVALUE.th1 (int_isReal hyI) with h | h
        · rw [h]; exact hdiv_y
        · rw [h]; exact ((INT_2.th10 (nat_isInt ha) hyI).1).mp hdiv_y
      have hby0 : COMPLEX1.cabs y = ∅ := Classical.byContradiction fun hne =>
        hby_lt_a.2 (le_antisymm (nat_isReal heN) (nat_isReal ha) hby_lt_a.1
          (NAT_D.th7 ha heN ⟨NAT_1.th2 heN, fun h => hne h.symm⟩ hdiv_by))
      exact hy_ne ((ABSVALUE.th2 (int_isReal hyI)).mpr hby0)
    refine ⟨COMPLEX1.cabs x, COMPLEX1.cabs y, hbN, heN,
      fun h => hx_ne ((ABSVALUE.th2 (int_isReal hxI)).mpr h),
      fun h => hy_ne ((ABSVALUE.th2 (int_isReal hyI)).mpr h),
      le_trans (nat_isReal hbN) (nat_isReal hdN) hsqR hbx_d hd_le_sq,
      le_trans (nat_isReal heN) (nat_isReal hdN) hsqR hby_d hd_le_sq, ?_⟩
    rcases ABSVALUE.th1 (int_isReal hxI) with hbx | hbx <;>
    rcases ABSVALUE.th1 (int_isReal hyI) with hby | hby
    · rw [hbx, hby]; exact Or.inl hdiv_xy
    · rw [hbx, hby]; right; rw [XCMPLX_0.def8, neg_neg (int_isComplex hyI)]; exact hdiv_xy
    · rw [hbx, hby]; right
      have h := ((INT_2.th10 (nat_isInt ha) (add_isInt (mul_isInt hk hxI) hyI)).1).mp hdiv_xy
      have heq' : -ᶜ (k *ᶜ x +ᶜ y) = k *ᶜ (-ᶜ x) -ᶜ y := by
        rw [XCMPLX_1.th160 (int_isComplex (mul_isInt hk hxI)) (int_isComplex hyI),
            XCMPLX_0.def8, XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (int_isComplex hyI)) (XCMPLX_0.neg_isComplex (int_isComplex (mul_isInt hk hxI))),
            ← XCMPLX_0.def8,
            XCMPLX_0.mul_comm (int_isComplex hk) (XCMPLX_0.neg_isComplex (int_isComplex hxI)),
            XCMPLX_1.th174 (int_isComplex hxI) (int_isComplex hk),
            XCMPLX_0.mul_comm (int_isComplex hxI) (int_isComplex hk)]
      rw [← heq']; exact h
    · rw [hbx, hby]; left
      have h := ((INT_2.th10 (nat_isInt ha) (add_isInt (mul_isInt hk hxI) hyI)).1).mp hdiv_xy
      have heq' : -ᶜ (k *ᶜ x +ᶜ y) = k *ᶜ (-ᶜ x) +ᶜ (-ᶜ y) := by
        rw [XCMPLX_1.th160 (int_isComplex (mul_isInt hk hxI)) (int_isComplex hyI),
            XCMPLX_0.def8, XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (int_isComplex hyI)) (XCMPLX_0.neg_isComplex (int_isComplex (mul_isInt hk hxI))),
            XCMPLX_0.mul_comm (int_isComplex hk) (XCMPLX_0.neg_isComplex (int_isComplex hxI)),
            XCMPLX_1.th174 (int_isComplex hxI) (int_isComplex hk),
            XCMPLX_0.mul_comm (int_isComplex hxI) (int_isComplex hk)]
      rw [← heq']; exact h

/-- `WSIERP_1:41`: `n > 0 ∧ k mod n ≠ 0 → -(k div n) = (-k) div n + 1`. -/
theorem th41 {n k : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hk : INT_1.isInteger k)
    (hn0 : (∅ : TarskiSet.{u}) <ᵉ n) (hmod : INT_1.intMod k n ≠ ∅) :
    -ᶜ (INT_1.intDiv k n) = INT_1.intDiv (-ᶜ k) n +ᶜ FUNCT_3.one := by
  have hndiv : ¬ INT_1.divides n k := fun h => hmod ((INT_1.th62 hn hn0 hk).mpr h)
  have hni : ¬ INT_1.isInteger (k /ᶜ n) := fun h => hndiv ((th17 (nat_isInt hn) hk hn0.2.symm).mpr h)
  rw [INT_1.def9, INT_1.def9]
  exact INT_1.th63 (int_isReal hk) (nat_isReal hn) hni

/-- `WSIERP_1:42`: `n > 0 ∧ k mod n = 0 → -(k div n) = (-k) div n`. -/
theorem th42 {n k : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hk : INT_1.isInteger k)
    (hn0 : (∅ : TarskiSet.{u}) <ᵉ n) (hmod : INT_1.intMod k n = ∅) :
    -ᶜ (INT_1.intDiv k n) = INT_1.intDiv (-ᶜ k) n := by
  have hdiv : INT_1.divides n k := (INT_1.th62 hn hn0 hk).mp hmod
  have hi : INT_1.isInteger (k /ᶜ n) := (th17 (nat_isInt hn) hk hn0.2.symm).mp hdiv
  rw [INT_1.def9, INT_1.def9]
  exact INT_1.th64 (int_isReal hk) (nat_isReal hn) hi

end WSIERP_1
