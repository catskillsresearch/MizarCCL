module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XXREAL_3
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.POWER

/-!
# MML Article `PRE_FF` (index 117)

Translation of MML article `PRE_FF` ("Two Programs for SCM. Part I - Preliminaries",
by Grzegorz Bancerek and Piotr Rudnicki).

Contents:
- Definition `Def1`: Fibonacci sequence `Fib n`;
- Theorem `th1`: Fibonacci recurrence (`Fib 0 = 0`, `Fib 1 = 1`, `Fib (n+2) = Fib n + Fib (n+1)`);
- Theorems `th2`–`th7`: Integer `div` / `mod` properties;
- Theorems `th8`–`th14`: Monotonicity of `toPower`, `floor`, `log`, and `⌊log₂(2n+1)⌋ = ⌊log₂(2n)⌋ = ⌊log₂(n)⌋ + 1`;
- Redefinition: `f.n` is a `FinSequence of NAT` for `f : Function of NAT, NAT*`;
- Definition `Def2`: Dijkstra's `Fusc n` function;
- Theorems `th15`–`th20`: Recurrence and loop-invariant identities for `Fusc`.
-/

@[expose] public section

namespace PRE_FF

open TARSKI (pair upair)

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

-- ============================================================================
-- Local helpers
-- ============================================================================

private theorem rc {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  XCMPLX_0.real_isComplex hx

private theorem re {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  XXREAL_0.real_isExtReal hx

private theorem le_refl_r {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : x ≤ᵉ x :=
  XXREAL_0.le_refl (re hx)

private theorem le_trans_r {x y z : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) (hz : XREAL_0.isReal z)
    (h1 : x ≤ᵉ y) (h2 : y ≤ᵉ z) : x ≤ᵉ z :=
  XXREAL_0.th2 (re hx) (re hy) (re hz) h1 h2

private theorem le_antisymm_r {x y : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y)
    (h1 : x ≤ᵉ y) (h2 : y ≤ᵉ x) : x = y :=
  XXREAL_0.th1 (re hx) (re hy) h1 h2

private theorem lt_of_le_of_lt_r {x y z : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) (hz : XREAL_0.isReal z)
    (h1 : x ≤ᵉ y) (h2 : y <ᵉ z) : x <ᵉ z :=
  ⟨le_trans_r hx hy hz h1 h2.1, fun h => h2.2 (le_antisymm_r hy hz h2.1 (h ▸ h1))⟩

private theorem lt_of_lt_of_le_r {x y z : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) (hz : XREAL_0.isReal z)
    (h1 : x <ᵉ y) (h2 : y ≤ᵉ z) : x <ᵉ z :=
  ⟨le_trans_r hx hy hz h1.1 h2, fun h => h1.2 (le_antisymm_r hx hy h1.1 (h.symm ▸ h2))⟩

private theorem lt_trans_r {x y z : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) (hz : XREAL_0.isReal z)
    (h1 : x <ᵉ y) (h2 : y <ᵉ z) : x <ᵉ z :=
  lt_of_lt_of_le_r hx hy hz h1 h2.1

private theorem le_total_r {x y : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) : x ≤ᵉ y ∨ y ≤ᵉ x :=
  XXREAL_0.le_connected (re hx) (re hy)

private theorem lt_iff_not_le_r {x y : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) : x <ᵉ y ↔ ¬ (y ≤ᵉ x) :=
  ⟨fun h hle => h.2 (le_antisymm_r hx hy h.1 hle),
   fun h => ⟨(le_total_r hx hy).resolve_right h, fun heq => h (heq ▸ le_refl_r hx)⟩⟩

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  (ORDINAL1.def12 _).mpr NUMBERS.zero_mem_NAT

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro x
  change x ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ x ∈ (∅ : TarskiSet.{u}) ∪ TARSKI.singleton ∅
  rw [XBOOLE_0.def3]
  exact ⟨Or.inr, fun h => h.elim (fun h0 => False.elim ((XBOOLE_0.empty_iff x).mp h0)) id⟩

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  show (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.NAT
  rw [one_eq_succ_zero]
  exact (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1

private theorem nat_mem_NAT {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n ∈ NUMBERS.NAT :=
  (ORDINAL1.def12 n).mp hn

private theorem mem_NAT_nat {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : ORDINAL1.isNatural n :=
  (ORDINAL1.def12 n).mpr hn

private theorem nat_isInt {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : INT_1.isInteger n :=
  (INT_1.def2 n).mpr (NUMBERS.th17 n (nat_mem_NAT hn))

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  (XREAL_0.def1 n).mpr (NUMBERS.th19 n (nat_mem_NAT hn))

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := nat_isReal zero_isNatural
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := nat_isReal one_isNatural
private theorem one_isInt : INT_1.isInteger (FUNCT_3.one : TarskiSet.{u}) := nat_isInt one_isNatural
private theorem zero_isInt : INT_1.isInteger (∅ : TarskiSet.{u}) := nat_isInt zero_isNatural

private theorem two_eq_one_add_one : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one :=
  NAT_1.th38 one_isNatural

private theorem two_isNatural : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) := by
  rw [two_eq_one_add_one]; exact NAT_1.add_isNatural one_isNatural one_isNatural

private theorem two_isInt : INT_1.isInteger (XCMPLX_1.two : TarskiSet.{u}) := nat_isInt two_isNatural
private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) := nat_isReal two_isNatural

private theorem one_ne_zero : (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := by
  intro h
  have h0 : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := (TARSKI.def1 ∅ ∅).mpr rfl
  change (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) at h0
  rw [h] at h0; exact (XBOOLE_0.empty_iff ∅).mp h0

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨NAT_1.nat_nonneg one_isNatural, Ne.symm one_ne_zero⟩

private theorem one_lt_two : (FUNCT_3.one : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
  rw [two_eq_one_add_one]; exact XREAL_1.th29 one_isReal one_isReal zero_lt_one

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two :=
  lt_trans_r zero_isReal one_isReal two_isReal zero_lt_one one_lt_two

private theorem add_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ (∅ : TarskiSet.{u}) = a := by
  rw [← XXREAL_3.extAdd_real ha zero_isReal, XXREAL_3.th4 (re ha)]

private theorem zero_add_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (rc zero_isReal) (rc ha), add_zero_r ha]

private theorem mul_one_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ FUNCT_3.one = a := by
  rw [← XXREAL_3.extMul_real ha one_isReal, XXREAL_3.extMul_comm, XXREAL_3.th81 (re ha)]

private theorem lt_add_one {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a <ᵉ a +ᶜ FUNCT_3.one :=
  XREAL_1.th29 one_isReal ha zero_lt_one

private theorem div_one_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a /ᶜ FUNCT_3.one = a := by
  have h := XCMPLX_1.th89 (rc ha) (rc one_isReal) one_ne_zero
  rw [mul_one_r ha] at h; exact h.symm

private theorem one_mul_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_comm (rc one_isReal) (rc ha), mul_one_r ha]

private theorem mul_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ (∅ : TarskiSet.{u}) = ∅ := by
  have h1 : a *ᶜ (∅ : TarskiSet.{u}) +ᶜ a *ᶜ ∅ = ∅ +ᶜ a *ᶜ ∅ := by
    rw [← XCMPLX_1.th8 (rc ha) (rc zero_isReal) (rc zero_isReal),
        add_zero_r zero_isReal, zero_add_r (XREAL_0.mul_isReal ha zero_isReal)]
  exact XCMPLX_1.th2 (rc (XREAL_0.mul_isReal ha zero_isReal)) (rc zero_isReal) (rc (XREAL_0.mul_isReal ha zero_isReal)) h1

private theorem floor_iff {r i : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hi : INT_1.isInteger i) :
    i = INT_1.floor r ↔ i ≤ᵉ r ∧ r <ᵉ i +ᶜ FUNCT_3.one := by
  have hri := INT_1.integer_isReal hi
  rw [INT_1.def6 hr hi]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have h3 := XREAL_1.th8 (XREAL_0.sub_isReal hr one_isReal) hri one_isReal one_isReal h2 (le_refl_r one_isReal)
    rwa [← XCMPLX_1.th27 (rc hr) (rc one_isReal)] at h3
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have h3 := XREAL_1.th8 hr (XREAL_0.add_isReal hri one_isReal) (XREAL_0.neg_isReal one_isReal) (XREAL_0.neg_isReal one_isReal) h2 (le_refl_r (XREAL_0.neg_isReal one_isReal))
    rw [← XCMPLX_0.def8, ← XCMPLX_0.def8, ← XCMPLX_1.th26 (rc hri) (rc one_isReal)] at h3
    exact h3

private theorem zero_mul_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) *ᶜ a = ∅ := by
  rw [XCMPLX_0.mul_comm (rc zero_isReal) (rc ha), mul_zero_r ha]

private theorem two_mul_eq_add {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_1.two *ᶜ a = a +ᶜ a := by
  rw [two_eq_one_add_one, XCMPLX_0.mul_comm (rc (XREAL_0.add_isReal one_isReal one_isReal)) (rc ha),
      XCMPLX_1.th8 (rc ha) (rc one_isReal) (rc one_isReal), mul_one_r ha]

-- ============================================================================
-- Section 1: Fibonacci sequence (Def1, Th1)
-- ============================================================================

theorem natProd_ne_empty : ZFMISC_1.product (NUMBERS.NAT : TarskiSet.{u}) NUMBERS.NAT ≠ ∅ := by
  intro h
  have hmem : pair (∅ : TarskiSet.{u}) FUNCT_3.one ∈ ZFMISC_1.product NUMBERS.NAT NUMBERS.NAT :=
    ZFMISC_1.th87.mpr ⟨NUMBERS.zero_mem_NAT, nat_mem_NAT one_isNatural⟩
  rw [h] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem

theorem fibInit_mem : pair (∅ : TarskiSet.{u}) FUNCT_3.one ∈ ZFMISC_1.product NUMBERS.NAT NUMBERS.NAT :=
  ZFMISC_1.th87.mpr ⟨NUMBERS.zero_mem_NAT, nat_mem_NAT one_isNatural⟩

theorem fibStep_mem (n x : TarskiSet.{u}) (_hn : ORDINAL1.isNatural n)
    (hx : x ∈ ZFMISC_1.product NUMBERS.NAT NUMBERS.NAT) :
    pair (XTUPLE_0.snd x) (XTUPLE_0.fst x +ᶜ XTUPLE_0.snd x) ∈ ZFMISC_1.product NUMBERS.NAT NUMBERS.NAT := by
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 NUMBERS.NAT NUMBERS.NAT x).mp hx
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ZFMISC_1.th87.mpr ⟨hb, nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_nat ha) (mem_NAT_nat hb))⟩

/-- Auxiliary Fibonacci pair sequence `fib : NAT → [:NAT, NAT:]`. -/
noncomputable def fibSeq : TarskiSet.{u} :=
  Classical.choose (NAT_1.sch_LambdaRecExD natProd_ne_empty fibInit_mem
    (fun _ x => pair (XTUPLE_0.snd x) (XTUPLE_0.fst x +ᶜ XTUPLE_0.snd x))
    fibStep_mem)

private theorem fibSeq_spec :
    FUNCT_2.isFunctionOf (fibSeq : TarskiSet.{u}) NUMBERS.NAT (ZFMISC_1.product NUMBERS.NAT NUMBERS.NAT) ∧
    FUNCT_1.apply (fibSeq : TarskiSet.{u}) (∅ : TarskiSet.{u}) = pair ∅ FUNCT_3.one ∧
    ∀ n : TarskiSet.{u}, ORDINAL1.isNatural n →
      FUNCT_1.apply (fibSeq : TarskiSet.{u}) (n +ᶜ FUNCT_3.one) =
        pair (XTUPLE_0.snd (FUNCT_1.apply (fibSeq : TarskiSet.{u}) n))
             (XTUPLE_0.fst (FUNCT_1.apply (fibSeq : TarskiSet.{u}) n) +ᶜ XTUPLE_0.snd (FUNCT_1.apply (fibSeq : TarskiSet.{u}) n)) :=
  Classical.choose_spec (NAT_1.sch_LambdaRecExD (natProd_ne_empty.{u}) (fibInit_mem.{u})
    (fun _ x => pair (XTUPLE_0.snd x) (XTUPLE_0.fst x +ᶜ XTUPLE_0.snd x))
    (fibStep_mem.{u}))

/-- `PRE_FF:def 1` (`Def1`): Fibonacci number `Fib n = (fib.n)`1`. -/
noncomputable def Fib (n : TarskiSet.{u}) : TarskiSet.{u} :=
  XTUPLE_0.fst (FUNCT_1.apply fibSeq n)

theorem Fib_mem_NAT {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : Fib n ∈ NUMBERS.NAT := by
  have hfun := fibSeq_spec.1
  have hdom : RELAT_1.dom (fibSeq : TarskiSet.{u}) = NUMBERS.NAT := hfun.2.1 natProd_ne_empty
  have hmem : FUNCT_1.apply fibSeq n ∈ ZFMISC_1.product NUMBERS.NAT NUMBERS.NAT :=
    (ZFMISC_1.th87.mp (hfun.1.2 _ ((FUNCT_1.th1 hfun.1.1.2).mpr ⟨hdom.symm ▸ nat_mem_NAT hn, rfl⟩))).2
  obtain ⟨a, b, ha, _, heq⟩ := (ZFMISC_1.def2 NUMBERS.NAT NUMBERS.NAT _).mp hmem
  unfold Fib; rw [heq, XTUPLE_0.fst_pair]; exact ha

theorem def1 {n : TarskiSet.{u}} (_hn : ORDINAL1.isNatural n) :
    ∃ fib, FUNCT_2.isFunctionOf fib NUMBERS.NAT (ZFMISC_1.product NUMBERS.NAT NUMBERS.NAT) ∧
      Fib n = XTUPLE_0.fst (FUNCT_1.apply fib n) ∧
      FUNCT_1.apply fib (∅ : TarskiSet.{u}) = pair ∅ FUNCT_3.one ∧
      ∀ k, ORDINAL1.isNatural k →
        FUNCT_1.apply fib (k +ᶜ FUNCT_3.one) =
          pair (XTUPLE_0.snd (FUNCT_1.apply fib k))
               (XTUPLE_0.fst (FUNCT_1.apply fib k) +ᶜ XTUPLE_0.snd (FUNCT_1.apply fib k)) :=
  ⟨fibSeq, fibSeq_spec.1, rfl, fibSeq_spec.2.1, fibSeq_spec.2.2⟩

/-- `PRE_FF:1` (`Th1`): `Fib 0 = 0 ∧ Fib 1 = 1 ∧ ∀ n, Fib ((n+1)+1) = Fib n + Fib (n+1)`. -/
theorem th1 :
    Fib (∅ : TarskiSet.{u}) = ∅ ∧
    Fib (FUNCT_3.one : TarskiSet.{u}) = FUNCT_3.one ∧
    ∀ n : TarskiSet.{u}, ORDINAL1.isNatural n →
      Fib ((n +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) = Fib n +ᶜ Fib (n +ᶜ FUNCT_3.one) := by
  have ⟨_, h0, hstep⟩ := fibSeq_spec
  refine ⟨?_, ?_, ?_⟩
  · unfold Fib; rw [h0, XTUPLE_0.fst_pair]
  · unfold Fib
    have h1 := hstep ∅ zero_isNatural
    rw [zero_add_r one_isReal, h0, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at h1
    rw [h1, XTUPLE_0.fst_pair]
  · intro n hn
    unfold Fib
    have h1 := hstep n hn
    have h2 := hstep (n +ᶜ FUNCT_3.one) (NAT_1.add_isNatural hn one_isNatural)
    rw [h2, XTUPLE_0.fst_pair, h1, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair]

-- ============================================================================
-- Section 2: Integer div and mod (Th2–Th7)
-- ============================================================================

/-- `PRE_FF:2` (`Th2`): For every integer `i`, `i div 1 = i`. -/
theorem th2 {i : TarskiSet.{u}} (hi : INT_1.isInteger i) :
    INT_1.intDiv i FUNCT_3.one = i := by
  unfold INT_1.intDiv
  rw [div_one_r (INT_1.integer_isReal hi), (INT_1.th25 (INT_1.integer_isReal hi)).mpr hi]

/-- `PRE_FF:3` (`Th3`): If `j > 0` and `i div j = 0`, then `i < j`. -/
theorem th3 {i j : TarskiSet.{u}} (hi : INT_1.isInteger i) (hj : INT_1.isInteger j)
    (hj0 : (∅ : TarskiSet.{u}) <ᵉ j) (hdiv : INT_1.intDiv i j = ∅) :
    i <ᵉ j := by
  have hri := INT_1.integer_isReal hi; have hrj := INT_1.integer_isReal hj
  have hfl := ((floor_iff (XREAL_0.div_isReal hri hrj) zero_isInt).mp hdiv.symm).2
  rw [zero_add_r one_isReal] at hfl
  have hmul := XREAL_1.th68 (XREAL_0.div_isReal hri hrj) one_isReal hrj hj0 hfl
  rw [XCMPLX_1.th87 (rc hri) (rc hrj) (Ne.symm hj0.2), one_mul_r hrj] at hmul
  exact hmul

/-- `PRE_FF:4` (`Th4`): If `0 ≤ i < j`, then `i div j = 0`. -/
theorem th4 {i j : TarskiSet.{u}} (hi : INT_1.isInteger i) (hj : INT_1.isInteger j)
    (hi0 : (∅ : TarskiSet.{u}) ≤ᵉ i) (hij : i <ᵉ j) :
    INT_1.intDiv i j = ∅ := by
  have hri := INT_1.integer_isReal hi; have hrj := INT_1.integer_isReal hj
  have hj0 : (∅ : TarskiSet.{u}) <ᵉ j := lt_of_le_of_lt_r zero_isReal hri hrj hi0 hij
  unfold INT_1.intDiv
  refine ((floor_iff (XREAL_0.div_isReal hri hrj) zero_isInt).mpr ⟨?_, ?_⟩).symm
  · exact XREAL_1.th136 hri hrj hi0 hj0.1
  · rw [zero_add_r one_isReal]
    have h1 := XREAL_1.th74 hri hrj hrj hj0 hij
    rwa [XCMPLX_1.th60 (rc hrj) (Ne.symm hj0.2)] at h1

/-- `PRE_FF:5` (`Th5`): For integers `i, j, k` with `k > 0`, `(i div j) div k = i div (j * k)`. -/
theorem th5 {i j k : TarskiSet.{u}} (hi : INT_1.isInteger i) (hj : INT_1.isInteger j)
    (hk : INT_1.isInteger k) (hk0 : (∅ : TarskiSet.{u}) <ᵉ k) :
    INT_1.intDiv (INT_1.intDiv i j) k = INT_1.intDiv i (j *ᶜ k) := by
  have hri := INT_1.integer_isReal hi; have hrj := INT_1.integer_isReal hj; have hrk := INT_1.integer_isReal hk
  by_cases hj0 : j = ∅
  · subst hj0
    rw [INT_1.th48 hi, zero_mul_r hrk, INT_1.th48 hi]
    exact th4 zero_isInt hk (le_refl_r zero_isReal) hk0
  · let q1 := INT_1.intDiv i j
    let q2 := INT_1.intDiv q1 k
    have hq1I : INT_1.isInteger q1 := INT_1.intDiv_isInteger i j
    have hq2I : INT_1.isInteger q2 := INT_1.intDiv_isInteger q1 k
    have hq1R := INT_1.integer_isReal hq1I; have hq2R := INT_1.integer_isReal hq2I
    have ⟨h1_lo, h1_hi⟩ := (floor_iff (XREAL_0.div_isReal hri hrj) hq1I).mp rfl
    have ⟨h2_lo, h2_hi⟩ := (floor_iff (XREAL_0.div_isReal hq1R hrk) hq2I).mp rfl
    have hq1_lt : q1 <ᵉ (q2 +ᶜ FUNCT_3.one) *ᶜ k := by
      have h := XREAL_1.th68 (XREAL_0.div_isReal hq1R hrk) (XREAL_0.add_isReal hq2R one_isReal) hrk hk0 h2_hi
      rwa [XCMPLX_1.th87 (rc hq1R) (rc hrk) (Ne.symm hk0.2)] at h
    have hq1p1_le : q1 +ᶜ FUNCT_3.one ≤ᵉ (q2 +ᶜ FUNCT_3.one) *ᶜ k :=
      INT_1.th7 hq1I (INT_1.mul_isInteger (INT_1.add_isInteger hq2I one_isInt) hk) hq1_lt
    have hdiv_assoc : (i /ᶜ j) /ᶜ k = i /ᶜ (j *ᶜ k) :=
      (XCMPLX_1.th78 (rc hri) (rc hrj) (rc hrk)).symm
    have hlo : q2 ≤ᵉ i /ᶜ (j *ᶜ k) := by
      rw [← hdiv_assoc]
      have h := XREAL_1.th72 (XREAL_0.div_isReal hri hrj) hq1R hrk hk0.1 h1_lo
      exact le_trans_r hq2R (XREAL_0.div_isReal hq1R hrk) (XREAL_0.div_isReal (XREAL_0.div_isReal hri hrj) hrk) h2_lo h
    have hhi : i /ᶜ (j *ᶜ k) <ᵉ q2 +ᶜ FUNCT_3.one := by
      rw [← hdiv_assoc]
      have h1 := XREAL_1.th74 (XREAL_0.div_isReal hri hrj) (XREAL_0.add_isReal hq1R one_isReal) hrk hk0 h1_hi
      have h2 := XREAL_1.th72 (XREAL_0.mul_isReal (XREAL_0.add_isReal hq2R one_isReal) hrk)
        (XREAL_0.add_isReal hq1R one_isReal) hrk hk0.1 hq1p1_le
      rw [← XCMPLX_1.th89 (rc (XREAL_0.add_isReal hq2R one_isReal)) (rc hrk) (Ne.symm hk0.2)] at h2
      exact lt_of_lt_of_le_r (XREAL_0.div_isReal (XREAL_0.div_isReal hri hrj) hrk)
        (XREAL_0.div_isReal (XREAL_0.add_isReal hq1R one_isReal) hrk) (XREAL_0.add_isReal hq2R one_isReal) h1 h2
    exact ((floor_iff (XREAL_0.div_isReal hri (XREAL_0.mul_isReal hrj hrk)) hq2I).mpr ⟨hlo, hhi⟩)

/-- `PRE_FF:6` (`Th6`): For every integer `i`, `i mod 2 = 0 ∨ i mod 2 = 1`. -/
theorem th6 {i : TarskiSet.{u}} (hi : INT_1.isInteger i) :
    INT_1.intMod i XCMPLX_1.two = ∅ ∨ INT_1.intMod i XCMPLX_1.two = FUNCT_3.one := by
  have hge : (∅ : TarskiSet.{u}) ≤ᵉ INT_1.intMod i XCMPLX_1.two := INT_1.th57 hi two_isInt zero_lt_two.1
  have hlt : INT_1.intMod i XCMPLX_1.two <ᵉ XCMPLX_1.two := INT_1.th58 hi two_isInt zero_lt_two
  have hmI : INT_1.isInteger (INT_1.intMod i XCMPLX_1.two) := INT_1.intMod_isInteger hi two_isInt
  have hmR := INT_1.integer_isReal hmI
  by_cases h0 : INT_1.intMod i XCMPLX_1.two = ∅
  · exact Or.inl h0
  · right
    have hgt0 : (∅ : TarskiSet.{u}) <ᵉ INT_1.intMod i XCMPLX_1.two := ⟨hge, Ne.symm h0⟩
    have hge1 : FUNCT_3.one ≤ᵉ INT_1.intMod i XCMPLX_1.two := by
      have h := INT_1.th7 zero_isInt hmI hgt0; rwa [zero_add_r one_isReal] at h
    have hle1 : INT_1.intMod i XCMPLX_1.two ≤ᵉ FUNCT_3.one := by
      have h : INT_1.intMod i XCMPLX_1.two +ᶜ FUNCT_3.one ≤ᵉ FUNCT_3.one +ᶜ FUNCT_3.one := by
        rw [← two_eq_one_add_one]; exact INT_1.th7 hmI two_isInt hlt
      exact (XREAL_1.th6 hmR one_isReal one_isReal).mpr h
    exact le_antisymm_r hmR one_isReal hle1 hge1

/-- `PRE_FF:7` (`Th7`): If `i ∈ NAT`, then `i div 2 ∈ NAT`. -/
theorem th7 {i : TarskiSet.{u}} (hi : i ∈ NUMBERS.NAT) :
    INT_1.intDiv i XCMPLX_1.two ∈ NUMBERS.NAT := by
  have hiN := mem_NAT_nat hi; have hiI := nat_isInt hiN; have hiR := nat_isReal hiN
  have hqI := INT_1.intDiv_isInteger i XCMPLX_1.two
  have hqR := INT_1.integer_isReal hqI
  have hge0 : (∅ : TarskiSet.{u}) ≤ᵉ INT_1.intDiv i XCMPLX_1.two := by
    have hdiv_nn : (∅ : TarskiSet.{u}) ≤ᵉ i /ᶜ XCMPLX_1.two :=
      XREAL_1.th136 hiR two_isReal (NAT_1.nat_nonneg hiN) zero_lt_two.1
    have hlt := ((floor_iff (XREAL_0.div_isReal hiR two_isReal) hqI).mp rfl).2
    have h0lt : (∅ : TarskiSet.{u}) <ᵉ INT_1.intDiv i XCMPLX_1.two +ᶜ FUNCT_3.one :=
      lt_of_le_of_lt_r zero_isReal (XREAL_0.div_isReal hiR two_isReal) (XREAL_0.add_isReal hqR one_isReal) hdiv_nn hlt
    have h1 := INT_1.th7 zero_isInt (INT_1.add_isInteger hqI one_isInt) h0lt
    rw [zero_add_r one_isReal] at h1
    have h2 : (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one ≤ᵉ INT_1.intDiv i XCMPLX_1.two +ᶜ FUNCT_3.one := by
      rwa [zero_add_r one_isReal]
    exact (XREAL_1.th6 zero_isReal hqR one_isReal).mpr h2
  exact INT_1.th3 hqI hge0

-- ============================================================================
-- Section 3: Monotonicity of toPower, floor, log & floor-log₂ theorems (Th8–Th14)
-- ============================================================================

/-- `PRE_FF:8` (`Th8`): If `a ≤ b` and `c > 1`, then `c ^ a ≤ c ^ b`. -/
theorem th8 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hc1 : FUNCT_3.one <ᵉ c) :
    POWER.toPower c a ≤ᵉ POWER.toPower c b := by
  by_cases heq : a = b
  · rw [heq]; exact le_refl_r (POWER.toPower_isReal hc)
  · exact (POWER.th39 ha hb hc ⟨hab, heq⟩ hc1).1

/-- `PRE_FF:9` (`Th9`): If `s ≤ r`, then `⌊s⌋ ≤ ⌊r⌋`. -/
theorem th9 {r s : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hs : XREAL_0.isReal s) (hsr : s ≤ᵉ r) :
    INT_1.floor s ≤ᵉ INT_1.floor r := by
  have hfsI := INT_1.floor_isInteger s; have hfrI := INT_1.floor_isInteger r
  have hfsR := INT_1.integer_isReal hfsI; have hfrR := INT_1.integer_isReal hfrI
  have h1 := ((floor_iff hs hfsI).mp rfl).1
  have h2 := ((floor_iff hr hfrI).mp rfl).2
  have hlt : INT_1.floor s <ᵉ INT_1.floor r +ᶜ FUNCT_3.one :=
    lt_of_le_of_lt_r hfsR hr (XREAL_0.add_isReal hfrR one_isReal) (le_trans_r hfsR hs hr h1 hsr) h2
  have hle := INT_1.th7 hfsI (INT_1.add_isInteger hfrI one_isInt) hlt
  exact (XREAL_1.th6 hfsR hfrR one_isReal).mpr hle

/-- `PRE_FF:10` (`Th10`): If `a > 1, b > 0, c ≥ b`, then `log(a, b) ≤ log(a, c)`. -/
theorem th10 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha1 : FUNCT_3.one <ᵉ a) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (hbc : b ≤ᵉ c) :
    POWER.log a b ≤ᵉ POWER.log a c := by
  by_cases heq : b = c
  · rw [heq]; exact le_refl_r (POWER.log_isReal a c)
  · exact (POWER.th57 ha hb hc ha1 hb0 ⟨hbc, heq⟩).1

private theorem two_toPower_isNatural {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    ORDINAL1.isNatural (POWER.toPower XCMPLX_1.two k) := by
  refine NAT_1.sch_NatInd (fun m => ORDINAL1.isNatural (POWER.toPower XCMPLX_1.two m)) ?_ ?_ k hk
  · rw [POWER.th24 two_isReal]; exact one_isNatural
  · intro m hm ih
    rw [POWER.th27 two_isReal (nat_isReal hm) one_isReal zero_lt_two, POWER.th25 two_isReal]
    exact NAT_1.mul_isNatural ih two_isNatural

/-- `PRE_FF:11` (`Th11`): For `n > 0`, `⌊log₂(2n)⌋ + 1 ≠ ⌊log₂(2n + 1)⌋`. -/
theorem th11 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : (∅ : TarskiSet.{u}) <ᵉ n) :
    INT_1.floor (POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n)) +ᶜ FUNCT_3.one ≠
    INT_1.floor (POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one)) := by
  intro heq
  have hnR := nat_isReal hn
  have h2nN := NAT_1.mul_isNatural two_isNatural hn
  have h2nR := nat_isReal h2nN
  have h2np1N := NAT_1.add_isNatural h2nN one_isNatural
  have h2np1R := nat_isReal h2np1N
  have h2n_pos : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two *ᶜ n := XREAL_1.th129 two_isReal hnR zero_lt_two hn0
  have h2np1_pos : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one :=
    lt_trans_r zero_isReal h2nR h2np1R h2n_pos (lt_add_one h2nR)
  have hlog2nR := POWER.log_isReal XCMPLX_1.two (XCMPLX_1.two *ᶜ n)
  have hlog2np1R := POWER.log_isReal XCMPLX_1.two (XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one)
  let k := INT_1.floor (POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n)) +ᶜ FUNCT_3.one
  have hkI : INT_1.isInteger k := INT_1.add_isInteger (INT_1.floor_isInteger _) one_isInt
  have hkR := INT_1.integer_isReal hkI
  -- 1 ≤ n → 2 ≤ 2n → 1 = log₂(2) ≤ log₂(2n) → 1 ≤ ⌊log₂(2n)⌋ → 1 ≤ k - 1
  have hn1 : FUNCT_3.one ≤ᵉ n := by
    have h := INT_1.th7 zero_isInt (nat_isInt hn) hn0; rwa [zero_add_r one_isReal] at h
  have h2_le_2n : XCMPLX_1.two ≤ᵉ XCMPLX_1.two *ᶜ n := by
    have h := XREAL_1.th64 one_isReal hnR two_isReal hn1 zero_lt_two.1
    rw [one_mul_r two_isReal, XCMPLX_0.mul_comm (rc hnR) (rc two_isReal)] at h; exact h
  have h1_le_log : FUNCT_3.one ≤ᵉ POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n) := by
    rw [← POWER.th52 two_isReal zero_lt_two (Ne.symm one_lt_two.2)]
    exact th10 two_isReal two_isReal h2nR one_lt_two zero_lt_two h2_le_2n
  have h1_le_fl : FUNCT_3.one ≤ᵉ INT_1.floor (POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n)) := by
    have h := th9 hlog2nR one_isReal h1_le_log
    rwa [(INT_1.th25 one_isReal).mpr one_isInt] at h
  have hflN : ORDINAL1.isNatural (INT_1.floor (POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n))) :=
    mem_NAT_nat (INT_1.th3 (INT_1.floor_isInteger _) (le_trans_r zero_isReal one_isReal (INT_1.integer_isReal (INT_1.floor_isInteger _)) zero_lt_one.1 h1_le_fl))
  -- 2n < 2^k ≤ 2n + 1
  have hlt_k : POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n) <ᵉ k :=
    ((floor_iff hlog2nR (INT_1.floor_isInteger _)).mp rfl).2
  have h2n_lt_2k : XCMPLX_1.two *ᶜ n <ᵉ POWER.toPower XCMPLX_1.two k := by
    have h := POWER.th39 hlog2nR hkR two_isReal hlt_k one_lt_two
    rwa [(POWER.def3 two_isReal h2nR hlog2nR zero_lt_two (Ne.symm one_lt_two.2) h2n_pos).mp rfl] at h
  have hk_le_log : k ≤ᵉ POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one) := by
    show INT_1.floor (POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n)) +ᶜ FUNCT_3.one ≤ᵉ _
    rw [heq]; exact ((floor_iff hlog2np1R (INT_1.floor_isInteger _)).mp rfl).1
  have h2k_le_2np1 : POWER.toPower XCMPLX_1.two k ≤ᵉ XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one := by
    have h := th8 hkR hlog2np1R two_isReal hk_le_log one_lt_two
    rwa [(POWER.def3 two_isReal h2np1R hlog2np1R zero_lt_two (Ne.symm one_lt_two.2) h2np1_pos).mp rfl] at h
  -- 2^k = 2 * 2^fl is an integer, and 2n < 2^k ≤ 2n + 1 forces 2^k = 2n + 1!
  have h2kN := two_toPower_isNatural (NAT_1.add_isNatural hflN one_isNatural)
  have h2kR := nat_isReal h2kN
  have h2np1_le_2k : XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one ≤ᵉ POWER.toPower XCMPLX_1.two k :=
    INT_1.th7 (nat_isInt h2nN) (nat_isInt h2kN) h2n_lt_2k
  have h2k_eq : POWER.toPower XCMPLX_1.two k = XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one :=
    le_antisymm_r h2kR h2np1R h2k_le_2np1 h2np1_le_2k
  -- Contradiction: 2^k = 2 * 2^fl is even while 2n + 1 is odd!
  have h2k_even : POWER.toPower XCMPLX_1.two k = XCMPLX_1.two *ᶜ POWER.toPower XCMPLX_1.two (INT_1.floor (POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n))) := by
    change POWER.toPower XCMPLX_1.two (INT_1.floor (POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n)) +ᶜ FUNCT_3.one) = _
    rw [POWER.th27 two_isReal (nat_isReal hflN) one_isReal zero_lt_two, POWER.th25 two_isReal,
        XCMPLX_0.mul_comm (rc (POWER.toPower_isReal two_isReal)) (rc two_isReal)]
  let m := POWER.toPower XCMPLX_1.two (INT_1.floor (POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n)))
  have hmN : ORDINAL1.isNatural m := two_toPower_isNatural hflN
  have hmR := nat_isReal hmN
  -- 2 * m = 2 * n + 1 → 2 * (m - n) = 1 → contradiction since m - n is an integer!
  have hmn : XCMPLX_1.two *ᶜ m = XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one := h2k_even.symm.trans h2k_eq
  have hlt_nm : n <ᵉ m := by
    have h1 : XCMPLX_1.two *ᶜ n <ᵉ XCMPLX_1.two *ᶜ m := by
      rw [hmn]; exact lt_add_one h2nR
    exact (lt_iff_not_le_r hnR hmR).mpr fun hle =>
      h1.2 (le_antisymm_r h2nR (XREAL_0.mul_isReal two_isReal hmR) h1.1
        (by rw [XCMPLX_0.mul_comm (rc two_isReal) (rc hmR), XCMPLX_0.mul_comm (rc two_isReal) (rc hnR)]
            exact XREAL_1.th64 hmR hnR two_isReal hle zero_lt_two.1))
  have hnp1_le_m : n +ᶜ FUNCT_3.one ≤ᵉ m := INT_1.th7 (nat_isInt hn) (nat_isInt hmN) hlt_nm
  have h2np2_le_2m : XCMPLX_1.two *ᶜ (n +ᶜ FUNCT_3.one) ≤ᵉ XCMPLX_1.two *ᶜ m := by
    rw [XCMPLX_0.mul_comm (rc two_isReal) (rc (XREAL_0.add_isReal hnR one_isReal)),
        XCMPLX_0.mul_comm (rc two_isReal) (rc hmR)]
    exact XREAL_1.th64 (XREAL_0.add_isReal hnR one_isReal) hmR two_isReal hnp1_le_m zero_lt_two.1
  rw [XCMPLX_1.th8 (rc two_isReal) (rc hnR) (rc one_isReal), mul_one_r two_isReal, hmn] at h2np2_le_2m
  have h2_le_1 : XCMPLX_1.two ≤ᵉ FUNCT_3.one := by
    rw [XCMPLX_0.add_comm (rc h2nR) (rc two_isReal), XCMPLX_0.add_comm (rc h2nR) (rc one_isReal)] at h2np2_le_2m
    exact (XREAL_1.th6 two_isReal one_isReal h2nR).mpr h2np2_le_2m
  exact one_lt_two.2 (le_antisymm_r one_isReal two_isReal one_lt_two.1 h2_le_1)

/-- `PRE_FF:12` (`Th12`): For `n > 0`, `⌊log₂(2n + 1)⌋ ≤ ⌊log₂(2n)⌋ + 1`. -/
theorem th12 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : (∅ : TarskiSet.{u}) <ᵉ n) :
    INT_1.floor (POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one)) ≤ᵉ
    INT_1.floor (POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n)) +ᶜ FUNCT_3.one := by
  have hnR := nat_isReal hn
  have h2nN := NAT_1.mul_isNatural two_isNatural hn
  have h2nR := nat_isReal h2nN
  have h2np1R := XREAL_0.add_isReal h2nR one_isReal
  have h2n_pos : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two *ᶜ n := XREAL_1.th129 two_isReal hnR zero_lt_two hn0
  have h2np1_pos : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one :=
    lt_trans_r zero_isReal h2nR h2np1R h2n_pos (lt_add_one h2nR)
  -- 2n + 1 ≤ 2 * (2n) = 2n + 2n
  have h1_le_2n : FUNCT_3.one ≤ᵉ XCMPLX_1.two *ᶜ n := by
    have h := INT_1.th7 zero_isInt (nat_isInt h2nN) h2n_pos; rwa [zero_add_r one_isReal] at h
  have hle_4n : XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one ≤ᵉ XCMPLX_1.two *ᶜ (XCMPLX_1.two *ᶜ n) := by
    rw [two_mul_eq_add h2nR]
    exact XREAL_1.th7 h2nR h2nR one_isReal h2nR (le_refl_r h2nR) h1_le_2n
  have hlog_le : POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one) ≤ᵉ
      POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n) +ᶜ FUNCT_3.one := by
    have h1 := th10 two_isReal h2np1R (XREAL_0.mul_isReal two_isReal h2nR) one_lt_two h2np1_pos hle_4n
    have h2 := POWER.th53 two_isReal two_isReal h2nR zero_lt_two (Ne.symm one_lt_two.2) zero_lt_two h2n_pos
    rw [POWER.th52 two_isReal zero_lt_two (Ne.symm one_lt_two.2),
        XCMPLX_0.add_comm (rc one_isReal) (rc (POWER.log_isReal XCMPLX_1.two (XCMPLX_1.two *ᶜ n)))] at h2
    rwa [← h2] at h1
  have hfl := th9 (XREAL_0.add_isReal (POWER.log_isReal XCMPLX_1.two (XCMPLX_1.two *ᶜ n)) one_isReal)
    (POWER.log_isReal XCMPLX_1.two (XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one)) hlog_le
  rwa [← INT_1.th28 (POWER.log_isReal XCMPLX_1.two (XCMPLX_1.two *ᶜ n)) one_isInt] at hfl

/-- `PRE_FF:13` (`Th13`): For `n > 0`, `⌊log₂(2n)⌋ = ⌊log₂(2n + 1)⌋`. -/
theorem th13 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : (∅ : TarskiSet.{u}) <ᵉ n) :
    INT_1.floor (POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n)) =
    INT_1.floor (POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one)) := by
  have hnR := nat_isReal hn
  have h2nR := XREAL_0.mul_isReal two_isReal hnR
  have h2np1R := XREAL_0.add_isReal h2nR one_isReal
  have h2n_pos : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two *ᶜ n := XREAL_1.th129 two_isReal hnR zero_lt_two hn0
  have hle1 : INT_1.floor (POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n)) ≤ᵉ
      INT_1.floor (POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one)) :=
    th9 (POWER.log_isReal XCMPLX_1.two (XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one)) (POWER.log_isReal XCMPLX_1.two (XCMPLX_1.two *ᶜ n))
      (th10 two_isReal h2nR h2np1R one_lt_two h2n_pos (lt_add_one h2nR).1)
  have hlt2 : INT_1.floor (POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one)) <ᵉ
      INT_1.floor (POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n)) +ᶜ FUNCT_3.one :=
    ⟨th12 hn hn0, Ne.symm (th11 hn hn0)⟩
  have hle2 : INT_1.floor (POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one)) ≤ᵉ
      INT_1.floor (POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n)) :=
    (XREAL_1.th6 (INT_1.integer_isReal (INT_1.floor_isInteger _))
      (INT_1.integer_isReal (INT_1.floor_isInteger _)) one_isReal).mpr
      (INT_1.th7 (INT_1.floor_isInteger _) (INT_1.add_isInteger (INT_1.floor_isInteger _) one_isInt) hlt2)
  exact le_antisymm_r (INT_1.integer_isReal (INT_1.floor_isInteger _))
    (INT_1.integer_isReal (INT_1.floor_isInteger _)) hle1 hle2

/-- `PRE_FF:14` (`Th14`): For `n > 0`, `⌊log₂(n)⌋ + 1 = ⌊log₂(2n + 1)⌋`. -/
theorem th14 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : (∅ : TarskiSet.{u}) <ᵉ n) :
    INT_1.floor (POWER.log XCMPLX_1.two n) +ᶜ FUNCT_3.one =
    INT_1.floor (POWER.log XCMPLX_1.two (XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one)) := by
  have hnR := nat_isReal hn
  rw [← th13 hn hn0, INT_1.th28 (POWER.log_isReal XCMPLX_1.two n) one_isInt]
  have h := POWER.th53 two_isReal two_isReal hnR zero_lt_two (Ne.symm one_lt_two.2) zero_lt_two hn0
  rw [POWER.th52 two_isReal zero_lt_two (Ne.symm one_lt_two.2),
      XCMPLX_0.add_comm (rc one_isReal) (rc (POWER.log_isReal XCMPLX_1.two n))] at h
  rw [h]

-- ============================================================================
-- Section 4: Redefinition and Dijkstra's Fusc function (Def2, Th15–Th20)
-- ============================================================================

/-- Redefinition (`PRE_FF`): For `f : Function of NAT, NAT*` and `n ∈ NAT`, `f.n` is a `FinSequence of NAT`. -/
theorem funcNatStar_apply_isFinSeq {f n : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f NUMBERS.NAT (FINSEQ_1.finSeqs NUMBERS.NAT)) (hn : n ∈ NUMBERS.NAT) :
    FINSEQ_1.isFinSequenceOf NUMBERS.NAT (FUNCT_1.apply f n) := by
  have hne : FINSEQ_1.finSeqs (NUMBERS.NAT : TarskiSet.{u}) ≠ ∅ := by
    intro h
    have h0 : (∅ : TarskiSet.{u}) ∈ FINSEQ_1.finSeqs NUMBERS.NAT :=
      (FINSEQ_1.def11 NUMBERS.NAT ∅).mpr ⟨FINSEQ_1.empty_isFinSequence, by rw [RELAT_1.th38.2]; exact XBOOLE_1.th2⟩
    rw [h] at h0; exact (XBOOLE_0.empty_iff _).mp h0
  have hdom : RELAT_1.dom f = NUMBERS.NAT := hf.2.1 hne
  have hmem : FUNCT_1.apply f n ∈ FINSEQ_1.finSeqs NUMBERS.NAT :=
    (ZFMISC_1.th87.mp (hf.1.2 _ ((FUNCT_1.th1 hf.1.1.2).mpr ⟨hdom.symm ▸ hn, rfl⟩))).2
  exact (FINSEQ_1.def11 NUMBERS.NAT _).mp hmem

theorem natStar_ne_empty : FINSEQ_1.finSeqs (NUMBERS.NAT : TarskiSet.{u}) ≠ ∅ := by
  intro h
  have h0 : (∅ : TarskiSet.{u}) ∈ FINSEQ_1.finSeqs NUMBERS.NAT :=
    (FINSEQ_1.def11 NUMBERS.NAT ∅).mpr ⟨FINSEQ_1.empty_isFinSequence, by rw [RELAT_1.th38.2]; exact XBOOLE_1.th2⟩
  rw [h] at h0; exact (XBOOLE_0.empty_iff _).mp h0

theorem fuscInit_mem : FINSEQ_1.singletonSeq (FUNCT_3.one : TarskiSet.{u}) ∈ FINSEQ_1.finSeqs NUMBERS.NAT := by
  refine (FINSEQ_1.def11 NUMBERS.NAT _).mpr ⟨FINSEQ_1.singletonSeq_isFinSequence FUNCT_3.one, ?_⟩
  rw [((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence FUNCT_3.one)).mp rfl).2]
  intro y hy; rw [(TARSKI.def1 _ y).mp hy]; exact nat_mem_NAT one_isNatural

open Classical in
noncomputable def fuscStep (n x : TarskiSet.{u}) : TarskiSet.{u} :=
  let k := INT_1.intDiv (n +ᶜ XCMPLX_1.two) XCMPLX_1.two
  let v := if INT_1.intMod (n +ᶜ XCMPLX_1.two) XCMPLX_1.two = ∅
           then FUNCT_1.apply x k
           else FUNCT_1.apply x k +ᶜ FUNCT_1.apply x (k +ᶜ FUNCT_3.one)
  FINSEQ_1.concat x (FINSEQ_1.singletonSeq (if v ∈ NUMBERS.NAT then v else ∅))

theorem fuscStep_mem (n x : TarskiSet.{u}) (_hn : ORDINAL1.isNatural n)
    (hx : x ∈ FINSEQ_1.finSeqs NUMBERS.NAT) :
    fuscStep n x ∈ FINSEQ_1.finSeqs NUMBERS.NAT := by
  classical
  have hxfs := (FINSEQ_1.def11 NUMBERS.NAT x).mp hx
  unfold fuscStep
  let k := INT_1.intDiv (n +ᶜ XCMPLX_1.two) XCMPLX_1.two
  let v := if INT_1.intMod (n +ᶜ XCMPLX_1.two) XCMPLX_1.two = ∅
           then FUNCT_1.apply x k
           else FUNCT_1.apply x k +ᶜ FUNCT_1.apply x (k +ᶜ FUNCT_3.one)
  let w := if v ∈ NUMBERS.NAT then v else ∅
  have hw : w ∈ NUMBERS.NAT := by
    by_cases h : v ∈ NUMBERS.NAT
    · simp only [w, ite_eq_left h]; exact h
    · simp only [w, ite_eq_right h]; exact NUMBERS.zero_mem_NAT
  refine (FINSEQ_1.def11 NUMBERS.NAT _).mpr ⟨FINSEQ_1.concat_isFinSequence hxfs.1 (FINSEQ_1.singletonSeq_isFinSequence w), ?_⟩
  rw [FINSEQ_1.th31 hxfs.1 (FINSEQ_1.singletonSeq_isFinSequence w),
      ((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence w)).mp rfl).2]
  exact XBOOLE_1.th8 hxfs.2 (fun y hy => (TARSKI.def1 w y).mp hy ▸ hw)

/-- Auxiliary sequence `fuscSeq : NAT → NAT*` for `Def2`. -/
noncomputable def fuscSeq : TarskiSet.{u} :=
  Classical.choose (NAT_1.sch_LambdaRecExD natStar_ne_empty fuscInit_mem fuscStep fuscStep_mem)

private theorem fuscSeq_spec :
    FUNCT_2.isFunctionOf (fuscSeq : TarskiSet.{u}) NUMBERS.NAT (FINSEQ_1.finSeqs NUMBERS.NAT) ∧
    FUNCT_1.apply (fuscSeq : TarskiSet.{u}) (∅ : TarskiSet.{u}) = FINSEQ_1.singletonSeq FUNCT_3.one ∧
    ∀ n : TarskiSet.{u}, ORDINAL1.isNatural n →
      FUNCT_1.apply (fuscSeq : TarskiSet.{u}) (n +ᶜ FUNCT_3.one) = fuscStep n (FUNCT_1.apply (fuscSeq : TarskiSet.{u}) n) :=
  Classical.choose_spec (NAT_1.sch_LambdaRecExD (natStar_ne_empty.{u}) (fuscInit_mem.{u}) (fuscStep.{u}) (fuscStep_mem.{u}))

private theorem fuscSeq_len {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSEQ_1.len (FUNCT_1.apply fuscSeq n) = n +ᶜ FUNCT_3.one := by
  have ⟨hfun, h0, hstep⟩ := fuscSeq_spec
  refine NAT_1.sch_NatInd (fun m => FINSEQ_1.len (FUNCT_1.apply fuscSeq m) = m +ᶜ FUNCT_3.one) ?_ ?_ n hn
  · rw [h0, zero_add_r one_isReal, ((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence FUNCT_3.one)).mp rfl).1]
  · intro m hm ih
    have hmfs := funcNatStar_apply_isFinSeq hfun (nat_mem_NAT hm)
    rw [hstep m hm]; unfold fuscStep
    rw [FINSEQ_1.th22 hmfs.1 (FINSEQ_1.singletonSeq_isFinSequence _),
        ((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence _)).mp rfl).1, ih]

private theorem fuscSeq_apply_mem_NAT {n j : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hj : ORDINAL1.isNatural j) (hj1 : FUNCT_3.one ≤ᵉ j) (hjn : j ≤ᵉ n +ᶜ FUNCT_3.one) :
    FUNCT_1.apply (FUNCT_1.apply fuscSeq n) j ∈ NUMBERS.NAT := by
  have hfs := funcNatStar_apply_isFinSeq fuscSeq_spec.1 (nat_mem_NAT hn)
  have hjdom : j ∈ RELAT_1.dom (FUNCT_1.apply fuscSeq n) := by
    rw [← FINSEQ_1.def3 hfs.1, fuscSeq_len hn]
    exact (FINSEQ_1.th1 hj).mpr ⟨hj1, hjn⟩
  exact hfs.2 _ ((FUNCT_1.def3 hfs.1.1.2).mpr ⟨j, hjdom, rfl⟩)

private theorem fuscSeq_step_clean {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    (∀ k, ORDINAL1.isNatural k → n +ᶜ XCMPLX_1.two = XCMPLX_1.two *ᶜ k →
      FUNCT_1.apply fuscSeq (n +ᶜ FUNCT_3.one) =
        FINSEQ_1.concat (FUNCT_1.apply fuscSeq n)
          (FINSEQ_1.singletonSeq (FUNCT_1.apply (FUNCT_1.apply fuscSeq n) k))) ∧
    (∀ k, ORDINAL1.isNatural k → n +ᶜ XCMPLX_1.two = XCMPLX_1.two *ᶜ k +ᶜ FUNCT_3.one →
      FUNCT_1.apply fuscSeq (n +ᶜ FUNCT_3.one) =
        FINSEQ_1.concat (FUNCT_1.apply fuscSeq n)
          (FINSEQ_1.singletonSeq (FUNCT_1.apply (FUNCT_1.apply fuscSeq n) k +ᶜ
            FUNCT_1.apply (FUNCT_1.apply fuscSeq n) (k +ᶜ FUNCT_3.one)))) := by
  classical
  have ⟨_, _, hstep⟩ := fuscSeq_spec
  have hnR := nat_isReal hn
  have hn2N := NAT_1.add_isNatural hn two_isNatural
  have hn2I := nat_isInt hn2N
  have hn2R := nat_isReal hn2N
  constructor
  · intro k hk heq
    have hkR := nat_isReal hk; have hkI := nat_isInt hk
    have hdiv : INT_1.intDiv (n +ᶜ XCMPLX_1.two) XCMPLX_1.two = k := by
      unfold INT_1.intDiv
      rw [heq, XCMPLX_0.mul_comm (rc two_isReal) (rc hkR),
          ← XCMPLX_1.th89 (rc hkR) (rc two_isReal) (Ne.symm zero_lt_two.2),
          (INT_1.th25 hkR).mpr hkI]
    have hmod : INT_1.intMod (n +ᶜ XCMPLX_1.two) XCMPLX_1.two = ∅ := by
      unfold INT_1.intMod
      rw [ite_eq_left (Ne.symm zero_lt_two.2), hdiv, heq,
          XCMPLX_0.mul_comm (rc hkR) (rc two_isReal), XCMPLX_1.th14 (rc (XREAL_0.mul_isReal two_isReal hkR))]
    have hk1 : FUNCT_3.one ≤ᵉ k := by
      have h2le : XCMPLX_1.two ≤ᵉ XCMPLX_1.two *ᶜ k := by
        rw [← heq]
        have h := XREAL_1.th7 zero_isReal hnR two_isReal two_isReal (NAT_1.nat_nonneg hn) (le_refl_r two_isReal)
        rwa [zero_add_r two_isReal] at h
      have hk0 : k ≠ ∅ := by
        intro h; rw [h, mul_zero_r two_isReal] at h2le
        exact zero_lt_two.2 (le_antisymm_r zero_isReal two_isReal zero_lt_two.1 h2le)
      have h := INT_1.th7 zero_isInt hkI ⟨NAT_1.nat_nonneg hk, Ne.symm hk0⟩
      rwa [zero_add_r one_isReal] at h
    have hkn : k ≤ᵉ n +ᶜ FUNCT_3.one := by
      have h1 : k +ᶜ FUNCT_3.one ≤ᵉ n +ᶜ XCMPLX_1.two := by
        rw [heq, two_mul_eq_add hkR]
        exact XREAL_1.th7 hkR hkR one_isReal hkR (le_refl_r hkR) hk1
      rw [two_eq_one_add_one, XCMPLX_1.th1 (rc hnR) (rc one_isReal) (rc one_isReal)] at h1
      exact (XREAL_1.th6 hkR (XREAL_0.add_isReal hnR one_isReal) one_isReal).mpr h1
    have hval_mem := fuscSeq_apply_mem_NAT hn hk hk1 hkn
    rw [hstep n hn]; unfold fuscStep
    simp only [hdiv, hmod, ↓reduceIte, hval_mem]
  · intro k hk heq
    have hkR := nat_isReal hk; have hkI := nat_isInt hk
    have hdiv : INT_1.intDiv (n +ᶜ XCMPLX_1.two) XCMPLX_1.two = k := by
      unfold INT_1.intDiv
      refine ((floor_iff (XREAL_0.div_isReal hn2R two_isReal) hkI).mpr ⟨?_, ?_⟩).symm
      · rw [heq, ← XCMPLX_1.th62 (rc (XREAL_0.mul_isReal two_isReal hkR)) (rc one_isReal) (rc two_isReal),
            XCMPLX_0.mul_comm (rc two_isReal) (rc hkR),
            ← XCMPLX_1.th89 (rc hkR) (rc two_isReal) (Ne.symm zero_lt_two.2)]
        exact (XREAL_1.th29 (XREAL_0.div_isReal one_isReal two_isReal) hkR
          (XREAL_1.th139 one_isReal two_isReal zero_lt_one zero_lt_two)).1
      · rw [heq, ← XCMPLX_1.th62 (rc (XREAL_0.mul_isReal two_isReal hkR)) (rc one_isReal) (rc two_isReal),
            XCMPLX_0.mul_comm (rc two_isReal) (rc hkR),
            ← XCMPLX_1.th89 (rc hkR) (rc two_isReal) (Ne.symm zero_lt_two.2)]
        have hhalf : FUNCT_3.one /ᶜ XCMPLX_1.two <ᵉ FUNCT_3.one := by
          have h := XREAL_1.th74 one_isReal two_isReal two_isReal zero_lt_two one_lt_two
          rwa [XCMPLX_1.th60 (rc two_isReal) (Ne.symm zero_lt_two.2)] at h
        exact XREAL_1.th8 (XREAL_0.div_isReal one_isReal two_isReal) one_isReal hkR hkR hhalf (le_refl_r hkR) |>
          fun h => by rwa [XCMPLX_0.add_comm (rc (XREAL_0.div_isReal one_isReal two_isReal)) (rc hkR),
                          XCMPLX_0.add_comm (rc one_isReal) (rc hkR)] at h
    have hmod : INT_1.intMod (n +ᶜ XCMPLX_1.two) XCMPLX_1.two = FUNCT_3.one := by
      unfold INT_1.intMod
      rw [ite_eq_left (Ne.symm zero_lt_two.2), hdiv, heq, XCMPLX_0.mul_comm (rc hkR) (rc two_isReal),
          XCMPLX_0.add_comm (rc (XREAL_0.mul_isReal two_isReal hkR)) (rc one_isReal),
          ← XCMPLX_1.th26 (rc one_isReal) (rc (XREAL_0.mul_isReal two_isReal hkR))]
    have hk1 : FUNCT_3.one ≤ᵉ k := by
      have h2le : XCMPLX_1.two ≤ᵉ XCMPLX_1.two *ᶜ k +ᶜ FUNCT_3.one := by
        rw [← heq]
        have h := XREAL_1.th7 zero_isReal hnR two_isReal two_isReal (NAT_1.nat_nonneg hn) (le_refl_r two_isReal)
        rwa [zero_add_r two_isReal] at h
      have h1le : FUNCT_3.one ≤ᵉ XCMPLX_1.two *ᶜ k := by
        have h2le' : FUNCT_3.one +ᶜ FUNCT_3.one ≤ᵉ XCMPLX_1.two *ᶜ k +ᶜ FUNCT_3.one := by
          rwa [← two_eq_one_add_one]
        exact (XREAL_1.th6 one_isReal (XREAL_0.mul_isReal two_isReal hkR) one_isReal).mpr h2le'
      have hk0 : k ≠ ∅ := by
        intro h; rw [h, mul_zero_r two_isReal] at h1le
        exact zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 h1le)
      have h := INT_1.th7 zero_isInt hkI ⟨NAT_1.nat_nonneg hk, Ne.symm hk0⟩
      rwa [zero_add_r one_isReal] at h
    have hkp1_le : k +ᶜ FUNCT_3.one ≤ᵉ n +ᶜ FUNCT_3.one := by
      have h1 : (k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one ≤ᵉ n +ᶜ XCMPLX_1.two := by
        rw [heq, two_mul_eq_add hkR, XCMPLX_0.add_comm (rc (XREAL_0.add_isReal hkR one_isReal)) (rc one_isReal)]
        have h2 : k +ᶜ FUNCT_3.one ≤ᵉ k +ᶜ k :=
          XREAL_1.th7 hkR hkR one_isReal hkR (le_refl_r hkR) hk1
        have h3 := XREAL_1.th7 (XREAL_0.add_isReal hkR one_isReal) (XREAL_0.add_isReal hkR hkR) one_isReal one_isReal h2 (le_refl_r one_isReal)
        rwa [XCMPLX_0.add_comm (rc (XREAL_0.add_isReal hkR one_isReal)) (rc one_isReal)] at h3
      rw [two_eq_one_add_one, XCMPLX_1.th1 (rc hnR) (rc one_isReal) (rc one_isReal)] at h1
      exact (XREAL_1.th6 (XREAL_0.add_isReal hkR one_isReal) (XREAL_0.add_isReal hnR one_isReal) one_isReal).mpr h1
    have hkn : k ≤ᵉ n +ᶜ FUNCT_3.one :=
      le_trans_r hkR (XREAL_0.add_isReal hkR one_isReal) (XREAL_0.add_isReal hnR one_isReal)
        (lt_add_one hkR).1 hkp1_le
    have hval1 := fuscSeq_apply_mem_NAT hn hk hk1 hkn
    have hval2 := fuscSeq_apply_mem_NAT hn (NAT_1.add_isNatural hk one_isNatural)
      (le_trans_r one_isReal hkR (XREAL_0.add_isReal hkR one_isReal) hk1 (lt_add_one hkR).1)
      hkp1_le
    have hsum_mem : FUNCT_1.apply (FUNCT_1.apply fuscSeq n) k +ᶜ
        FUNCT_1.apply (FUNCT_1.apply fuscSeq n) (k +ᶜ FUNCT_3.one) ∈ NUMBERS.NAT :=
      nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_nat hval1) (mem_NAT_nat hval2))
    rw [hstep n hn]; unfold fuscStep
    simp only [hdiv, hmod, one_ne_zero, ↓reduceIte, hsum_mem]

private theorem fuscSeq_stable {m n j : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) (hmn : m ≤ᵉ n)
    (hj : ORDINAL1.isNatural j) (hj1 : FUNCT_3.one ≤ᵉ j) (hjm : j ≤ᵉ m +ᶜ FUNCT_3.one) :
    FUNCT_1.apply (FUNCT_1.apply fuscSeq n) j = FUNCT_1.apply (FUNCT_1.apply fuscSeq m) j := by
  obtain ⟨d, hd, rfl⟩ := NAT_1.th10 hm hn hmn
  refine NAT_1.sch_NatInd (fun k => FUNCT_1.apply (FUNCT_1.apply fuscSeq (m +ᶜ k)) j = FUNCT_1.apply (FUNCT_1.apply fuscSeq m) j) ?_ ?_ d hd
  · rw [add_zero_r (nat_isReal hm)]
  · intro k hk ih
    have hmk := NAT_1.add_isNatural hm hk
    have hmkfs := funcNatStar_apply_isFinSeq fuscSeq_spec.1 (nat_mem_NAT hmk)
    have hjdom : j ∈ RELAT_1.dom (FUNCT_1.apply fuscSeq (m +ᶜ k)) := by
      rw [← FINSEQ_1.def3 hmkfs.1, fuscSeq_len hmk]
      have h1 : m +ᶜ FUNCT_3.one ≤ᵉ (m +ᶜ k) +ᶜ FUNCT_3.one :=
        XREAL_1.th7 (nat_isReal hm) (nat_isReal hmk) one_isReal one_isReal
          (by have h := XREAL_1.th7 (nat_isReal hm) (nat_isReal hm) zero_isReal (nat_isReal hk) (le_refl_r (nat_isReal hm)) (NAT_1.nat_nonneg hk)
              rwa [add_zero_r (nat_isReal hm)] at h)
          (le_refl_r one_isReal)
      exact (FINSEQ_1.th1 hj).mpr
        ⟨hj1, le_trans_r (nat_isReal hj) (XREAL_0.add_isReal (nat_isReal hm) one_isReal)
          (XREAL_0.add_isReal (nat_isReal hmk) one_isReal) hjm h1⟩
    have hassoc : m +ᶜ (k +ᶜ FUNCT_3.one) = (m +ᶜ k) +ᶜ FUNCT_3.one :=
      XCMPLX_1.th1 (rc (nat_isReal hm)) (rc (nat_isReal hk)) (rc one_isReal)
    rw [hassoc, fuscSeq_spec.2.2 _ hmk]; unfold fuscStep
    rw [(FINSEQ_1.def7 hmkfs.1 (FINSEQ_1.singletonSeq_isFinSequence _)).2.1 j hjdom, ih]

open Classical in
/-- `PRE_FF:def 2` (`Def2`): Dijkstra's `Fusc n` function. -/
noncomputable def Fusc (n : TarskiSet.{u}) : TarskiSet.{u} :=
  if n = ∅ then ∅
  else FUNCT_1.apply (FUNCT_1.apply fuscSeq (n -ᶜ FUNCT_3.one)) n

theorem Fusc_mem_NAT {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : Fusc n ∈ NUMBERS.NAT := by
  classical
  unfold Fusc
  by_cases h0 : n = ∅
  · rw [ite_eq_left h0]; exact NUMBERS.zero_mem_NAT
  · rw [ite_eq_right h0]
    rcases NAT_1.th6 hn with rfl | ⟨l, hl, rfl⟩
    · exact (h0 rfl).elim
    · rw [← XCMPLX_1.th26 (rc (nat_isReal hl)) (rc one_isReal)]
      have hl1 : FUNCT_3.one ≤ᵉ l +ᶜ FUNCT_3.one := by
        have h := XREAL_1.th7 zero_isReal (nat_isReal hl) one_isReal one_isReal (NAT_1.nat_nonneg hl) (le_refl_r one_isReal)
        rwa [zero_add_r one_isReal] at h
      exact fuscSeq_apply_mem_NAT hl (NAT_1.add_isNatural hl one_isNatural) hl1
        (le_refl_r (XREAL_0.add_isReal (nat_isReal hl) one_isReal))

theorem def2_zero : Fusc (∅ : TarskiSet.{u}) = ∅ := by
  classical unfold Fusc; rw [ite_eq_left rfl]

theorem def2_pos {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅) :
    ∃ l fusc, l ∈ NUMBERS.NAT ∧
      FUNCT_2.isFunctionOf fusc NUMBERS.NAT (FINSEQ_1.finSeqs NUMBERS.NAT) ∧
      l +ᶜ FUNCT_3.one = n ∧
      Fusc n = FUNCT_1.apply (FUNCT_1.apply fusc l) n ∧
      FUNCT_1.apply fusc (∅ : TarskiSet.{u}) = FINSEQ_1.singletonSeq FUNCT_3.one ∧
      (∀ m, ORDINAL1.isNatural m →
        (∀ k, ORDINAL1.isNatural k → m +ᶜ XCMPLX_1.two = XCMPLX_1.two *ᶜ k →
          FUNCT_1.apply fusc (m +ᶜ FUNCT_3.one) =
            FINSEQ_1.concat (FUNCT_1.apply fusc m) (FINSEQ_1.singletonSeq (FUNCT_1.apply (FUNCT_1.apply fusc m) k))) ∧
        (∀ k, ORDINAL1.isNatural k → m +ᶜ XCMPLX_1.two = XCMPLX_1.two *ᶜ k +ᶜ FUNCT_3.one →
          FUNCT_1.apply fusc (m +ᶜ FUNCT_3.one) =
            FINSEQ_1.concat (FUNCT_1.apply fusc m) (FINSEQ_1.singletonSeq (FUNCT_1.apply (FUNCT_1.apply fusc m) k +ᶜ
              FUNCT_1.apply (FUNCT_1.apply fusc m) (k +ᶜ FUNCT_3.one))))) := by
  classical
  rcases NAT_1.th6 hn with rfl | ⟨l, hl, rfl⟩
  · exact (hn0 rfl).elim
  · refine ⟨l, fuscSeq, nat_mem_NAT hl, fuscSeq_spec.1, rfl, ?_, fuscSeq_spec.2.1, fun m hm => fuscSeq_step_clean hm⟩
    unfold Fusc; rw [ite_eq_right hn0, ← XCMPLX_1.th26 (rc (nat_isReal hl)) (rc one_isReal)]

private theorem Fusc_eq_at {n m : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅) (hm : ORDINAL1.isNatural m) (hnm : n ≤ᵉ m +ᶜ FUNCT_3.one) :
    Fusc n = FUNCT_1.apply (FUNCT_1.apply fuscSeq m) n := by
  classical
  rcases NAT_1.th6 hn with rfl | ⟨l, hl, rfl⟩
  · exact (hn0 rfl).elim
  · unfold Fusc; rw [ite_eq_right hn0, ← XCMPLX_1.th26 (rc (nat_isReal hl)) (rc one_isReal)]
    have hlm : l ≤ᵉ m := (XREAL_1.th6 (nat_isReal hl) (nat_isReal hm) one_isReal).mpr hnm
    have hl1 : FUNCT_3.one ≤ᵉ l +ᶜ FUNCT_3.one := by
      have h := XREAL_1.th7 zero_isReal (nat_isReal hl) one_isReal one_isReal (NAT_1.nat_nonneg hl) (le_refl_r one_isReal)
      rwa [zero_add_r one_isReal] at h
    exact (fuscSeq_stable hl hm hlm (NAT_1.add_isNatural hl one_isNatural) hl1
      (le_refl_r (XREAL_0.add_isReal (nat_isReal hl) one_isReal))).symm

/-- `PRE_FF:15` (`Th15`): `Fusc 0 = 0 ∧ Fusc 1 = 1 ∧ Fusc (2n) = Fusc n ∧ Fusc (2n + 1) = Fusc n + Fusc (n + 1)`. -/
theorem th15 :
    Fusc (∅ : TarskiSet.{u}) = ∅ ∧
    Fusc (FUNCT_3.one : TarskiSet.{u}) = FUNCT_3.one ∧
    (∀ n : TarskiSet.{u}, ORDINAL1.isNatural n → Fusc (XCMPLX_1.two *ᶜ n) = Fusc n) ∧
    (∀ n : TarskiSet.{u}, ORDINAL1.isNatural n → Fusc (XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one) = Fusc n +ᶜ Fusc (n +ᶜ FUNCT_3.one)) := by
  refine ⟨def2_zero, ?_, ?_, ?_⟩
  · rw [Fusc_eq_at one_isNatural one_ne_zero zero_isNatural (by rw [zero_add_r one_isReal]; exact le_refl_r one_isReal),
        fuscSeq_spec.2.1, ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence FUNCT_3.one)).mp rfl).2]
  · intro n hn
    by_cases hn0 : n = ∅
    · rw [hn0, mul_zero_r two_isReal]
    · have hnR := nat_isReal hn
      rcases NAT_1.th6 hn with rfl | ⟨l, hl, rfl⟩
      · exact (hn0 rfl).elim
      · have hlR := nat_isReal hl
        have h2l := NAT_1.mul_isNatural two_isNatural hl
        have h2lR := nat_isReal h2l
        -- 2*(l+1) = (2*l + 1) + 1 = (2*l) + 2
        have hm_eq : XCMPLX_1.two *ᶜ l +ᶜ XCMPLX_1.two = XCMPLX_1.two *ᶜ (l +ᶜ FUNCT_3.one) := by
          rw [XCMPLX_1.th8 (rc two_isReal) (rc hlR) (rc one_isReal), mul_one_r two_isReal]
        have hm1_eq : (XCMPLX_1.two *ᶜ l +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = XCMPLX_1.two *ᶜ (l +ᶜ FUNCT_3.one) := by
          rw [← XCMPLX_1.th1 (rc h2lR) (rc one_isReal) (rc one_isReal), ← two_eq_one_add_one, hm_eq]
        have h2n_ne : XCMPLX_1.two *ᶜ (l +ᶜ FUNCT_3.one) ≠ ∅ := by
          rw [← hm1_eq]; intro h
          have hge : FUNCT_3.one ≤ᵉ (XCMPLX_1.two *ᶜ l +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
            have h1 := XREAL_1.th7 zero_isReal (nat_isReal (NAT_1.add_isNatural h2l one_isNatural)) one_isReal one_isReal
              (NAT_1.nat_nonneg (NAT_1.add_isNatural h2l one_isNatural)) (le_refl_r one_isReal)
            rwa [zero_add_r one_isReal] at h1
          rw [h] at hge; exact zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 hge)
        rw [Fusc_eq_at (NAT_1.mul_isNatural two_isNatural (NAT_1.add_isNatural hl one_isNatural)) h2n_ne
              (NAT_1.add_isNatural h2l one_isNatural) (hm1_eq ▸ le_refl_r (XREAL_0.add_isReal (XREAL_0.add_isReal h2lR one_isReal) one_isReal))]
        rw [(fuscSeq_step_clean h2l).1 (l +ᶜ FUNCT_3.one) (NAT_1.add_isNatural hl one_isNatural) hm_eq]
        have hfs := funcNatStar_apply_isFinSeq fuscSeq_spec.1 (nat_mem_NAT h2l)
        rw [← hm1_eq, ← fuscSeq_len h2l, FINSEQ_1.th42 hfs.1]
        have hle_2l : l +ᶜ FUNCT_3.one ≤ᵉ XCMPLX_1.two *ᶜ l +ᶜ FUNCT_3.one := by
          have h1 : l ≤ᵉ XCMPLX_1.two *ᶜ l := by
            rw [two_mul_eq_add hlR]
            have h := XREAL_1.th7 hlR hlR zero_isReal hlR (le_refl_r hlR) (NAT_1.nat_nonneg hl)
            rwa [add_zero_r hlR] at h
          exact XREAL_1.th7 hlR h2lR one_isReal one_isReal h1 (le_refl_r one_isReal)
        exact (Fusc_eq_at (NAT_1.add_isNatural hl one_isNatural) hn0 h2l hle_2l).symm
  · intro n hn
    by_cases hn0 : n = ∅
    · rw [hn0, mul_zero_r two_isReal, zero_add_r one_isReal, def2_zero,
          zero_add_r (nat_isReal (mem_NAT_nat (Fusc_mem_NAT one_isNatural)))]
    · have hnR := nat_isReal hn
      rcases NAT_1.th6 hn with rfl | ⟨l, hl, rfl⟩
      · exact (hn0 rfl).elim
      · have hlR := nat_isReal hl
        have h2l := NAT_1.mul_isNatural two_isNatural hl
        have h2l1 := NAT_1.add_isNatural h2l one_isNatural
        have h2lR := nat_isReal h2l
        have h2l1R := nat_isReal h2l1
        -- 2*(l+1) + 1 = (2*l + 1) + 2 = (2*l + 2) + 1
        have hm_eq : (XCMPLX_1.two *ᶜ l +ᶜ FUNCT_3.one) +ᶜ XCMPLX_1.two =
            XCMPLX_1.two *ᶜ (l +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
          rw [XCMPLX_1.th8 (rc two_isReal) (rc hlR) (rc one_isReal), mul_one_r two_isReal,
              XCMPLX_0.add_comm (rc h2lR) (rc one_isReal),
              ← XCMPLX_1.th1 (rc one_isReal) (rc h2lR) (rc two_isReal),
              XCMPLX_0.add_comm (rc one_isReal) (rc (XREAL_0.add_isReal h2lR two_isReal))]
        have hm1_eq : ((XCMPLX_1.two *ᶜ l +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one =
            XCMPLX_1.two *ᶜ (l +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
          rw [← XCMPLX_1.th1 (rc h2l1R) (rc one_isReal) (rc one_isReal), ← two_eq_one_add_one, hm_eq]
        have h2np1_ne : XCMPLX_1.two *ᶜ (l +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one ≠ ∅ := by
          intro h
          have hge : FUNCT_3.one ≤ᵉ XCMPLX_1.two *ᶜ (l +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
            have h1 := XREAL_1.th7 zero_isReal (nat_isReal (NAT_1.mul_isNatural two_isNatural (NAT_1.add_isNatural hl one_isNatural)))
              one_isReal one_isReal (NAT_1.nat_nonneg (NAT_1.mul_isNatural two_isNatural (NAT_1.add_isNatural hl one_isNatural))) (le_refl_r one_isReal)
            rwa [zero_add_r one_isReal] at h1
          rw [h] at hge; exact zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 hge)
        rw [Fusc_eq_at (NAT_1.add_isNatural (NAT_1.mul_isNatural two_isNatural (NAT_1.add_isNatural hl one_isNatural)) one_isNatural)
              h2np1_ne (NAT_1.add_isNatural h2l1 one_isNatural)
              (hm1_eq ▸ le_refl_r (XREAL_0.add_isReal (XREAL_0.add_isReal h2l1R one_isReal) one_isReal))]
        rw [(fuscSeq_step_clean h2l1).2 (l +ᶜ FUNCT_3.one) (NAT_1.add_isNatural hl one_isNatural) hm_eq]
        have hfs := funcNatStar_apply_isFinSeq fuscSeq_spec.1 (nat_mem_NAT h2l1)
        rw [← hm1_eq, ← fuscSeq_len h2l1, FINSEQ_1.th42 hfs.1]
        have hnp1_ne : (l +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one ≠ ∅ := by
          intro h
          have hge : FUNCT_3.one ≤ᵉ (l +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
            have h1 := XREAL_1.th7 zero_isReal (nat_isReal (NAT_1.add_isNatural hl one_isNatural)) one_isReal one_isReal
              (NAT_1.nat_nonneg (NAT_1.add_isNatural hl one_isNatural)) (le_refl_r one_isReal)
            rwa [zero_add_r one_isReal] at h1
          rw [h] at hge; exact zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 hge)
        have hle1 : l +ᶜ FUNCT_3.one ≤ᵉ (XCMPLX_1.two *ᶜ l +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
          have h1 : l ≤ᵉ XCMPLX_1.two *ᶜ l +ᶜ FUNCT_3.one := by
            rw [two_mul_eq_add hlR]
            have h := XREAL_1.th7 hlR hlR zero_isReal (XREAL_0.add_isReal hlR one_isReal)
              (le_refl_r hlR) (NAT_1.nat_nonneg (NAT_1.add_isNatural hl one_isNatural))
            rw [add_zero_r hlR, XCMPLX_1.th1 (rc hlR) (rc hlR) (rc one_isReal)] at h; exact h
          exact XREAL_1.th7 hlR h2l1R one_isReal one_isReal h1 (le_refl_r one_isReal)
        have hle2 : (l +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one ≤ᵉ (XCMPLX_1.two *ᶜ l +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
          have h1 : l +ᶜ FUNCT_3.one ≤ᵉ XCMPLX_1.two *ᶜ l +ᶜ FUNCT_3.one := by
            have h : l ≤ᵉ XCMPLX_1.two *ᶜ l := by
              rw [two_mul_eq_add hlR]
              have h' := XREAL_1.th7 hlR hlR zero_isReal hlR (le_refl_r hlR) (NAT_1.nat_nonneg hl)
              rwa [add_zero_r hlR] at h'
            exact XREAL_1.th7 hlR h2lR one_isReal one_isReal h (le_refl_r one_isReal)
          exact XREAL_1.th7 (XREAL_0.add_isReal hlR one_isReal) h2l1R one_isReal one_isReal h1 (le_refl_r one_isReal)
        rw [← Fusc_eq_at (NAT_1.add_isNatural hl one_isNatural) hn0 h2l1 hle1,
            ← Fusc_eq_at (NAT_1.add_isNatural (NAT_1.add_isNatural hl one_isNatural) one_isNatural) hnp1_ne h2l1 hle2]

/-- `PRE_FF:16` (`Th16`): For `n ≠ 0`, `n < 2 * n`. -/
theorem th16 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅) :
    n <ᵉ XCMPLX_1.two *ᶜ n := by
  rw [two_mul_eq_add (nat_isReal hn)]
  exact XREAL_1.th29 (nat_isReal hn) (nat_isReal hn) ⟨NAT_1.nat_nonneg hn, Ne.symm hn0⟩

/-- `PRE_FF:17` (`Th17`): For every `n : Nat`, `n < 2 * n + 1`. -/
theorem th17 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n <ᵉ XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one := by
  have hnR := nat_isReal hn
  have hle : n ≤ᵉ XCMPLX_1.two *ᶜ n := by
    rw [two_mul_eq_add hnR]
    have h := XREAL_1.th7 hnR hnR zero_isReal hnR (le_refl_r hnR) (NAT_1.nat_nonneg hn)
    rwa [add_zero_r hnR] at h
  exact lt_of_le_of_lt_r hnR (XREAL_0.mul_isReal two_isReal hnR)
    (XREAL_0.add_isReal (XREAL_0.mul_isReal two_isReal hnR) one_isReal) hle
    (lt_add_one (XREAL_0.mul_isReal two_isReal hnR))

/-- `PRE_FF:18` (`Th18`): `B = A * Fusc 0 + B * Fusc 1`. -/
theorem th18 {A B : TarskiSet.{u}} (hA : ORDINAL1.isNatural A) (hB : ORDINAL1.isNatural B) :
    B = A *ᶜ Fusc ∅ +ᶜ B *ᶜ Fusc FUNCT_3.one := by
  rw [th15.{u}.1, th15.{u}.2.1, mul_zero_r (nat_isReal hA), mul_one_r (nat_isReal hB), zero_add_r (nat_isReal hB)]

/-- `PRE_FF:19` (`Th19`): Odd-step loop invariant for Dijkstra's `Fusc` algorithm. -/
theorem th19 {n A B N : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hA : ORDINAL1.isNatural A) (hB : ORDINAL1.isNatural B)
    (h : Fusc N = A *ᶜ Fusc (XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one) +ᶜ B *ᶜ Fusc ((XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one)) :
    Fusc N = A *ᶜ Fusc n +ᶜ (B +ᶜ A) *ᶜ Fusc (n +ᶜ FUNCT_3.one) := by
  have hAR := nat_isReal hA; have hBR := nat_isReal hB; have hnR := nat_isReal hn
  have hfnR := nat_isReal (mem_NAT_nat (Fusc_mem_NAT hn))
  have hfn1R := nat_isReal (mem_NAT_nat (Fusc_mem_NAT (NAT_1.add_isNatural hn one_isNatural)))
  have h2np2 : (XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = XCMPLX_1.two *ᶜ (n +ᶜ FUNCT_3.one) := by
    rw [← XCMPLX_1.th1 (rc (XREAL_0.mul_isReal two_isReal hnR)) (rc one_isReal) (rc one_isReal),
        ← two_eq_one_add_one, XCMPLX_1.th8 (rc two_isReal) (rc hnR) (rc one_isReal), mul_one_r two_isReal]
  rw [h, th15.{u}.2.2.2 n hn, h2np2, th15.{u}.2.2.1 (n +ᶜ FUNCT_3.one) (NAT_1.add_isNatural hn one_isNatural),
      XCMPLX_1.th8 (rc hAR) (rc hfnR) (rc hfn1R),
      ← XCMPLX_1.th1 (rc (XREAL_0.mul_isReal hAR hfnR)) (rc (XREAL_0.mul_isReal hAR hfn1R)) (rc (XREAL_0.mul_isReal hBR hfn1R)),
      XCMPLX_0.add_comm (rc (XREAL_0.mul_isReal hAR hfn1R)) (rc (XREAL_0.mul_isReal hBR hfn1R)),
      XCMPLX_0.mul_comm (rc (XREAL_0.add_isReal hBR hAR)) (rc hfn1R),
      XCMPLX_1.th8 (rc hfn1R) (rc hBR) (rc hAR),
      XCMPLX_0.mul_comm (rc hfn1R) (rc hBR), XCMPLX_0.mul_comm (rc hfn1R) (rc hAR)]

/-- `PRE_FF:20` (`Th20`): Even-step loop invariant for Dijkstra's `Fusc` algorithm. -/
theorem th20 {n A B N : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hA : ORDINAL1.isNatural A) (hB : ORDINAL1.isNatural B)
    (h : Fusc N = A *ᶜ Fusc (XCMPLX_1.two *ᶜ n) +ᶜ B *ᶜ Fusc (XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one)) :
    Fusc N = (A +ᶜ B) *ᶜ Fusc n +ᶜ B *ᶜ Fusc (n +ᶜ FUNCT_3.one) := by
  have hAR := nat_isReal hA; have hBR := nat_isReal hB
  have hfnR := nat_isReal (mem_NAT_nat (Fusc_mem_NAT hn))
  have hfn1R := nat_isReal (mem_NAT_nat (Fusc_mem_NAT (NAT_1.add_isNatural hn one_isNatural)))
  rw [h, th15.{u}.2.2.1 n hn, th15.{u}.2.2.2 n hn,
      XCMPLX_1.th8 (rc hBR) (rc hfnR) (rc hfn1R),
      XCMPLX_1.th1 (rc (XREAL_0.mul_isReal hAR hfnR)) (rc (XREAL_0.mul_isReal hBR hfnR)) (rc (XREAL_0.mul_isReal hBR hfn1R)),
      XCMPLX_0.mul_comm (rc (XREAL_0.add_isReal hAR hBR)) (rc hfnR),
      XCMPLX_1.th8 (rc hfnR) (rc hAR) (rc hBR),
      XCMPLX_0.mul_comm (rc hfnR) (rc hAR), XCMPLX_0.mul_comm (rc hfnR) (rc hBR)]

end PRE_FF
end
