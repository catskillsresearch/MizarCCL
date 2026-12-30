module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.INT_1
public import MizarCCL.NAT_1
public import MizarCCL.RAT_1
public import MizarCCL.COMPLEX1
public import MizarCCL.SQUARE_1
public import MizarCCL.NEWTON
public import MizarCCL.VALUED_0
public import MizarCCL.VALUED_1
public import MizarCCL.SEQ_1
public import MizarCCL.SEQ_2
public import MizarCCL.COMSEQ_2
public import MizarCCL.SEQM_3
public import MizarCCL.SEQ_4
public import MizarCCL.PREPOWER
public import MizarCCL.ABIAN
public import MizarCCL.FUNCT_3

/-!
# POWER — Real Exponents and Logarithms

Faithful Lean 4 translation of MML article `POWER` (index 112) by Konrad Raczkowski
and Paweł Sadowski (1990).

- 64 theorems (`th1`–`th64`, 0 canceled)
- 4 definitions (`nRoot` / `n-root a`, `toPower` / `a to_power b`, `log`, `number_e`)
- 4 redefinitions (`Real` coherence for `nRoot`, `toPower`, `log`, `number_e`)
- 1 registration (`identify a to_power n with a |^ n`)
- 0 schemes
-/

@[expose] public section

namespace POWER

open TARSKI XBOOLE_0

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ " => XCMPLX_0.neg
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

universe u

/-! ## Local helpers -/

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  (ORDINAL1.def12 (∅ : TarskiSet.{u})).mpr NUMBERS.zero_mem_NAT

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ := by
  apply TARSKI.th1; intro x; constructor
  · intro hx; exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx)
  · intro hx; rcases (XBOOLE_0.def3 _ _ x).mp hx with h0 | h1
    · exact ((XBOOLE_0.empty_iff x).mp h0).elim
    · exact h1

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  show (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.NAT
  rw [one_eq_succ_zero]
  exact (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1

private theorem two_eq_one_add_one : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one :=
  NAT_1.th38 one_isNatural

private theorem two_isNatural : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) :=
  two_eq_one_add_one ▸ NAT_1.add_isNatural one_isNatural one_isNatural

private theorem nat_isInt {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : INT_1.isInteger n :=
  (INT_1.def2 n).mpr (NUMBERS.lm5 n ((ORDINAL1.def12 n).mp hn))

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  (XREAL_0.def1 n).mpr (NUMBERS.NAT_sub_REAL n ((ORDINAL1.def12 n).mp hn))

private theorem int_isReal {k : TarskiSet.{u}} (hk : INT_1.isInteger k) : XREAL_0.isReal k :=
  INT_1.integer_isReal hk

private theorem int_isRat {k : TarskiSet.{u}} (hk : INT_1.isInteger k) : RAT_1.isRational k :=
  NUMBERS.th14 k hk

private theorem rat_isReal {p : TarskiSet.{u}} (hp : RAT_1.isRational p) : XREAL_0.isReal p :=
  NUMBERS.th12 p hp

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := nat_isReal zero_isNatural
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := nat_isReal one_isNatural
private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) := nat_isReal two_isNatural
private theorem zero_isInt : INT_1.isInteger (∅ : TarskiSet.{u}) := nat_isInt zero_isNatural
private theorem one_isInt : INT_1.isInteger (FUNCT_3.one : TarskiSet.{u}) := nat_isInt one_isNatural
private theorem two_isInt : INT_1.isInteger (XCMPLX_1.two : TarskiSet.{u}) := nat_isInt two_isNatural

private theorem re {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XXREAL_0.isExtReal a :=
  XXREAL_0.real_isExtReal ha

private theorem rc {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XCMPLX_0.isComplex a :=
  XREAL_0.real_isComplex ha

private theorem le_refl_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a ≤ᵉ a :=
  XXREAL_0.le_refl (re ha)

private theorem le_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XREAL_0.lm6 ha hb hc h1 h2

private theorem le_antisymm_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ a) : a = b :=
  XREAL_0.lm4 ha hb h1 h2

private theorem lt_of_le_of_lt_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a ≤ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc h1 h2.1, fun h => h2.2 (le_antisymm_r hb hc h2.1 (h ▸ h1))⟩

private theorem lt_of_lt_of_le_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc h1.1 h2, fun h => h1.2 (le_antisymm_r ha hb h1.1 (h ▸ h2))⟩

private theorem lt_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a <ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  lt_of_le_of_lt_r ha hb hc h1.1 h2

private theorem not_lt_of_le_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hle : a ≤ᵉ b) (hlt : b <ᵉ a) : False :=
  hlt.2 (le_antisymm_r hb ha hlt.1 hle)

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one := by
  refine ⟨NAT_1.th2 one_isNatural, fun h0 => ?_⟩
  have hmem : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
  exact (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h0.symm ▸ hmem)

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ FUNCT_3.one +ᶜ FUNCT_3.one :=
    XREAL_1.th29 one_isReal one_isReal zero_lt_one
  rw [← two_eq_one_add_one] at h1
  exact lt_trans_r zero_isReal one_isReal two_isReal zero_lt_one h1

private theorem add_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ ∅ = a := by
  rw [XCMPLX_0.add_real ha zero_isReal, ARYTM_0.th11 ha zero_isReal rfl]

private theorem zero_add_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (rc zero_isReal) (rc ha), add_zero_r ha]

private theorem mul_one_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ FUNCT_3.one = a := by
  rw [XCMPLX_0.mul_real ha one_isReal, ARYTM_0.th19 ha one_isReal rfl]

private theorem one_mul_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_comm (rc one_isReal) (rc ha), mul_one_r ha]

private theorem mul_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ ∅ = ∅ := by
  rw [XCMPLX_0.mul_real ha zero_isReal, ARYTM_0.th12 ha zero_isReal rfl]

private theorem zero_mul_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) *ᶜ a = ∅ := by
  rw [XCMPLX_0.mul_comm (rc zero_isReal) (rc ha), mul_zero_r ha]

private theorem neg_zero_r : (-ᶜ (∅ : TarskiSet.{u})) = ∅ := by
  have h : (∅ : TarskiSet.{u}) +ᶜ (-ᶜ ∅) = ∅ := XCMPLX_0.def6 (rc zero_isReal)
  rwa [zero_add_r (XREAL_0.neg_isReal zero_isReal)] at h

private theorem neg_neg_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : -ᶜ (-ᶜ a) = a :=
  XCMPLX_0.neg_involutive (rc ha)

private theorem neg_le_neg_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : a ≤ᵉ b) : -ᶜ b ≤ᵉ -ᶜ a :=
  (XREAL_1.th24 ha hb).mp h

private theorem neg_lt_neg_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : a <ᵉ b) : -ᶜ b <ᵉ -ᶜ a :=
  ⟨neg_le_neg_r ha hb h.1, fun he => h.2 (XCMPLX_1.th133 (rc ha) (rc hb) he.symm)⟩

private theorem neg_pos_of_neg {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) (h : a <ᵉ ∅) :
    (∅ : TarskiSet.{u}) <ᵉ -ᶜ a := by
  have := neg_lt_neg_r ha zero_isReal h
  rwa [neg_zero_r] at this

private theorem neg_nonneg_of_nonpos {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) (h : a ≤ᵉ ∅) :
    (∅ : TarskiSet.{u}) ≤ᵉ -ᶜ a := by
  have := neg_le_neg_r ha zero_isReal h
  rwa [neg_zero_r] at this

private theorem pow_isReal {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n) :
    XREAL_0.isReal (NEWTON.pow a n) := by
  refine NAT_1.sch_NatInd (P := fun k => XREAL_0.isReal (NEWTON.pow a k)) ?_ ?_ n hn
  · rw [NEWTON.th4]; exact one_isReal
  · intro k hk ih
    rw [NEWTON.th6 (rc ha) hk]
    exact XREAL_0.mul_isReal ih ha

private theorem neg_mul_left {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (-ᶜ a) *ᶜ b = -ᶜ (a *ᶜ b) :=
  XCMPLX_1.th174 (rc ha) (rc hb)

private theorem neg_mul_right {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    a *ᶜ (-ᶜ b) = -ᶜ (a *ᶜ b) := by
  rw [XCMPLX_0.mul_comm (rc ha) (rc (XREAL_0.neg_isReal hb)), neg_mul_left hb ha,
      XCMPLX_0.mul_comm (rc hb) (rc ha)]

private theorem neg_mul_neg {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (-ᶜ a) *ᶜ (-ᶜ b) = a *ᶜ b := by
  rw [neg_mul_left ha (XREAL_0.neg_isReal hb), neg_mul_right ha hb,
      neg_neg_r (XREAL_0.mul_isReal ha hb)]

private theorem one_div_neg {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    FUNCT_3.one /ᶜ (-ᶜ a) = -ᶜ (FUNCT_3.one /ᶜ a) :=
  XCMPLX_1.th188 (rc one_isReal) (rc ha)

private theorem div_neg_left {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (-ᶜ a) /ᶜ b = -ᶜ (a /ᶜ b) :=
  (XCMPLX_1.th187 (rc ha) (rc hb)).symm

private theorem mul_nonneg_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) :
    (∅ : TarskiSet.{u}) ≤ᵉ a *ᶜ b := by
  have h := XREAL_1.th64 zero_isReal ha hb ha0 hb0
  rwa [zero_mul_r hb] at h

private theorem pow_nonneg {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) : (∅ : TarskiSet.{u}) ≤ᵉ NEWTON.pow a n := by
  by_cases h0 : a = ∅
  · by_cases hn0 : n = ∅
    · rw [hn0, NEWTON.th4]; exact zero_lt_one.1
    · have hn1 : FUNCT_3.one ≤ᵉ n := by
        have h := INT_1.th7 zero_isInt (nat_isInt hn) ⟨NAT_1.th2 hn, fun h => hn0 h.symm⟩
        rwa [zero_add_r one_isReal] at h
      rw [h0, NEWTON.th11 hn hn1]; exact le_refl_r zero_isReal
  · exact (PREPOWER.th6 ha hn ⟨ha0, fun h => h0 h.symm⟩).1

private theorem div_neg_right {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    a /ᶜ (-ᶜ b) = -ᶜ (a /ᶜ b) :=
  XCMPLX_1.th188 (rc ha) (rc hb)

private theorem div_neg_neg {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (-ᶜ a) /ᶜ (-ᶜ b) = a /ᶜ b := by
  rw [div_neg_left ha (XREAL_0.neg_isReal hb), div_neg_right ha hb,
      neg_neg_r (XREAL_0.div_isReal ha hb)]

private theorem one_add_div {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hb0 : b ≠ ∅) :
    FUNCT_3.one +ᶜ a /ᶜ b = (b +ᶜ a) /ᶜ b := by
  rw [← XCMPLX_1.th62 (rc hb) (rc ha) (rc hb), XCMPLX_1.th60 (rc hb) hb0]

private theorem one_sub_div {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hb0 : b ≠ ∅) :
    FUNCT_3.one -ᶜ a /ᶜ b = (b -ᶜ a) /ᶜ b := by
  rw [← XCMPLX_1.th120 (rc hb) (rc ha) (rc hb), XCMPLX_1.th60 (rc hb) hb0]

private theorem lt_or_ge_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    a <ᵉ b ∨ b ≤ᵉ a := by
  rcases XXREAL_0.le_connected (re ha) (re hb) with hab | hba
  · by_cases heq : a = b
    · exact Or.inr (heq ▸ le_refl_r ha)
    · exact Or.inl ⟨hab, heq⟩
  · exact Or.inr hba

/-! ## Parity of powers (`Th1`–`Th3`) -/

/-- `POWER:1` (`Th1`) — `n is even → (-a) |^ n = a |^ n`. -/
theorem th1 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (hev : ABIAN.isEven n) : NEWTON.pow (-ᶜ a) n = NEWTON.pow a n := by
  obtain ⟨m, hm, rfl⟩ := (ABIAN.def2 hn).mp hev
  rw [← NEWTON.th9 (rc (XREAL_0.neg_isReal ha)) two_isNatural hm,
      ← NEWTON.th9 (rc ha) two_isNatural hm,
      two_eq_one_add_one,
      NEWTON.th6 (rc (XREAL_0.neg_isReal ha)) one_isNatural,
      NEWTON.th5 (rc (XREAL_0.neg_isReal ha)),
      NEWTON.th6 (rc ha) one_isNatural,
      NEWTON.th5 (rc ha),
      neg_mul_neg ha ha]

/-- `POWER:2` (`Th2`) — `n is odd → (-a) |^ n = -(a |^ n)`. -/
theorem th2 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (hodd : ABIAN.isOdd n) : NEWTON.pow (-ᶜ a) n = -ᶜ (NEWTON.pow a n) := by
  obtain ⟨m, hm, rfl⟩ := (ABIAN.th9 hn).mp hodd
  have h2m_nat : ORDINAL1.isNatural (XCMPLX_1.two *ᶜ m) := NAT_1.mul_isNatural two_isNatural hm
  have h2m_ev : ABIAN.isEven (XCMPLX_1.two *ᶜ m) := ABIAN.two_mul_isEven (nat_isInt hm)
  rw [NEWTON.th6 (rc (XREAL_0.neg_isReal ha)) h2m_nat,
      NEWTON.th6 (rc ha) h2m_nat,
      th1 ha h2m_nat h2m_ev,
      neg_mul_right (pow_isReal ha h2m_nat) ha]

/-- `POWER:3` (`Th3`) — `a ≥ 0 ∨ n is even → a |^ n ≥ 0`. -/
theorem th3 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (h : (∅ : TarskiSet.{u}) ≤ᵉ a ∨ ABIAN.isEven n) : (∅ : TarskiSet.{u}) ≤ᵉ NEWTON.pow a n := by
  rcases h with ha0 | hev
  · exact pow_nonneg ha hn ha0
  · rcases lt_or_ge_r ha zero_isReal with hlt | hge
    · rw [← th1 ha hn hev]
      exact pow_nonneg (XREAL_0.neg_isReal ha) hn (neg_pos_of_neg ha hlt).1
    · exact pow_nonneg ha hn hge

/-! ## Real `n`-th roots `n-root a` (`Def1`, `Th4`–`Th23`) -/

/-- `POWER:def 1` (`Def1`) — real `n`-th root `n-root a` extending `PREPOWER.nRoot`
to negative `a` when `n` is odd. -/
noncomputable def nRoot (n a : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable ((∅ : TarskiSet.{u}) ≤ᵉ a ∧ FUNCT_3.one ≤ᵉ n)
  letI := Classical.propDecidable (a <ᵉ ∅ ∧ ABIAN.isOdd n)
  if (∅ : TarskiSet.{u}) ≤ᵉ a ∧ FUNCT_3.one ≤ᵉ n then PREPOWER.nRoot n a
  else if a <ᵉ ∅ ∧ ABIAN.isOdd n then -ᶜ (PREPOWER.nRoot n (-ᶜ a))
  else ∅

theorem def1_nonneg {n a : TarskiSet.{u}} (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hn1 : FUNCT_3.one ≤ᵉ n) :
    nRoot n a = PREPOWER.nRoot n a := by
  unfold nRoot; rw [ite_eq_left ⟨ha0, hn1⟩]

theorem def1_neg_odd {n a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (ha0 : a <ᵉ ∅) (hodd : ABIAN.isOdd n) :
    nRoot n a = -ᶜ (PREPOWER.nRoot n (-ᶜ a)) := by
  unfold nRoot
  rw [ite_eq_right (fun h => not_lt_of_le_r zero_isReal ha h.1 ha0), ite_eq_left ⟨ha0, hodd⟩]

/-- Redefinition: `n-root a` is real. -/
theorem nRoot_isReal (n a : TarskiSet.{u}) : XREAL_0.isReal (nRoot n a) := by
  unfold nRoot
  split
  · exact PREPOWER.nRoot_isReal n a
  · split
    · exact XREAL_0.neg_isReal (PREPOWER.nRoot_isReal n (-ᶜ a))
    · exact zero_isReal

private theorem odd_ge_one {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hodd : ABIAN.isOdd n) :
    FUNCT_3.one ≤ᵉ n :=
  ABIAN.th12 hn hodd

/-- `POWER:4` — `(n ≥ 1 ∧ a ≥ 0) ∨ n is odd → (n-root a) |^ n = a ∧ n-root (a |^ n) = a`. -/
theorem th4 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (h : (FUNCT_3.one ≤ᵉ n ∧ (∅ : TarskiSet.{u}) ≤ᵉ a) ∨ ABIAN.isOdd n) :
    NEWTON.pow (nRoot n a) n = a ∧ nRoot n (NEWTON.pow a n) = a := by
  rcases h with ⟨hn1, ha0⟩ | hodd
  · rw [def1_nonneg ha0 hn1, def1_nonneg (pow_nonneg ha hn ha0) hn1]
    exact PREPOWER.th19 ha hn ha0 hn1
  · have hn1 : FUNCT_3.one ≤ᵉ n := odd_ge_one hn hodd
    rcases lt_or_ge_r ha zero_isReal with hlt | hge
    · have hna_pos : (∅ : TarskiSet.{u}) <ᵉ -ᶜ a := neg_pos_of_neg ha hlt
      have h19 := PREPOWER.th19 (XREAL_0.neg_isReal ha) hn hna_pos.1 hn1
      have hpow_neg : NEWTON.pow a n <ᵉ ∅ := by
        have hpos : (∅ : TarskiSet.{u}) <ᵉ NEWTON.pow (-ᶜ a) n := PREPOWER.th6 (XREAL_0.neg_isReal ha) hn hna_pos
        rw [th2 ha hn hodd] at hpos
        have := neg_lt_neg_r zero_isReal (XREAL_0.neg_isReal (pow_isReal ha hn)) hpos
        rwa [neg_zero_r, neg_neg_r (pow_isReal ha hn)] at this
      constructor
      · rw [def1_neg_odd ha hlt hodd, th2 (PREPOWER.nRoot_isReal n (-ᶜ a)) hn hodd, h19.1, neg_neg_r ha]
      · rw [def1_neg_odd (pow_isReal ha hn) hpow_neg hodd, ← th2 ha hn hodd, h19.2, neg_neg_r ha]
    · rw [def1_nonneg hge hn1, def1_nonneg (pow_nonneg ha hn hge) hn1]
      exact PREPOWER.th19 ha hn hge hn1

/-- `POWER:5` (`Th5`) — `n ≥ 1 → n-root 0 = 0`. -/
theorem th5 {n : TarskiSet.{u}} (hn1 : FUNCT_3.one ≤ᵉ n) :
    nRoot n ∅ = ∅ := by
  rw [def1_nonneg (le_refl_r zero_isReal) hn1, PREPOWER.def2_zero]

/-- `POWER:6` — `n ≥ 1 → n-root 1 = 1`. -/
theorem th6 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn1 : FUNCT_3.one ≤ᵉ n) :
    nRoot n FUNCT_3.one = FUNCT_3.one := by
  rw [def1_nonneg zero_lt_one.1 hn1]
  exact PREPOWER.th20 hn hn1

/-- `POWER:7` (`Th7`) — `a ≥ 0 ∧ n ≥ 1 → n-root a ≥ 0`. -/
theorem th7 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hn1 : FUNCT_3.one ≤ᵉ n) :
    (∅ : TarskiSet.{u}) ≤ᵉ nRoot n a := by
  rw [def1_nonneg ha0 hn1]
  by_cases h0 : a = ∅
  · rw [h0, PREPOWER.def2_zero]; exact le_refl_r zero_isReal
  · exact (PREPOWER.def2_pos hn hn1 ha ⟨ha0, fun h => h0 h.symm⟩).2.1.1

/-- `POWER:8` — `n is odd → n-root (-1) = -1`. -/
theorem th8 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hodd : ABIAN.isOdd n) :
    nRoot n (-ᶜ FUNCT_3.one) = -ᶜ FUNCT_3.one := by
  have hm1_neg : -ᶜ (FUNCT_3.one : TarskiSet.{u}) <ᵉ ∅ := by
    have := neg_lt_neg_r zero_isReal one_isReal zero_lt_one; rwa [neg_zero_r] at this
  rw [def1_neg_odd (XREAL_0.neg_isReal one_isReal) hm1_neg hodd, neg_neg_r one_isReal,
      PREPOWER.th20 hn (odd_ge_one hn hodd)]

/-- `POWER:9` — `1-root a = a`. -/
theorem th9 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    nRoot FUNCT_3.one a = a := by
  have h := (th4 ha one_isNatural (Or.inr ABIAN.one_isOdd)).1
  rwa [NEWTON.th5 (rc (nRoot_isReal FUNCT_3.one a))] at h

/-- `POWER:10` (`Th10`) — `n is odd → n-root a = -(n-root (-a))`. -/
theorem th10 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (hodd : ABIAN.isOdd n) : nRoot n a = -ᶜ (nRoot n (-ᶜ a)) := by
  have hn1 := odd_ge_one hn hodd
  rcases lt_or_ge_r ha zero_isReal with hlt | hge
  · rw [def1_neg_odd ha hlt hodd, def1_nonneg (neg_pos_of_neg ha hlt).1 hn1]
  · by_cases h0 : a = ∅
    · rw [h0, neg_zero_r, th5 hn1, neg_zero_r]
    · have hna_neg : -ᶜ a <ᵉ ∅ := by
        have := neg_lt_neg_r zero_isReal ha ⟨hge, fun h => h0 h.symm⟩; rwa [neg_zero_r] at this
      rw [def1_neg_odd (XREAL_0.neg_isReal ha) hna_neg hodd, neg_neg_r ha,
          neg_neg_r (PREPOWER.nRoot_isReal n a), def1_nonneg hge hn1]

/-- `POWER:11` (`Th11`) — `(n ≥ 1 ∧ a ≥ 0 ∧ b ≥ 0) ∨ n is odd → n-root (a * b) = n-root a * n-root b`. -/
theorem th11 {a b n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hn : ORDINAL1.isNatural n)
    (h : (FUNCT_3.one ≤ᵉ n ∧ (∅ : TarskiSet.{u}) ≤ᵉ a ∧ (∅ : TarskiSet.{u}) ≤ᵉ b) ∨ ABIAN.isOdd n) :
    nRoot n (a *ᶜ b) = nRoot n a *ᶜ nRoot n b := by
  rcases h with ⟨hn1, ha0, hb0⟩ | hodd
  · rw [def1_nonneg ha0 hn1, def1_nonneg hb0 hn1,
        def1_nonneg (mul_nonneg_r ha hb ha0 hb0) hn1]
    exact PREPOWER.th22 ha hb hn ha0 hb0 hn1
  · have hn1 := odd_ge_one hn hodd
    have h4 := (th4 (XREAL_0.mul_isReal (nRoot_isReal n a) (nRoot_isReal n b)) hn (Or.inr hodd)).2
    rw [NEWTON.th7 (rc (nRoot_isReal n a)) (rc (nRoot_isReal n b)) hn,
        (th4 ha hn (Or.inr hodd)).1, (th4 hb hn (Or.inr hodd)).1] at h4
    exact h4

/-- `POWER:12` (`Th12`) — `(a > 0 ∧ n ≥ 1) ∨ (a ≠ 0 ∧ n is odd) → n-root (1 / a) = 1 / n-root a`. -/
theorem th12 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (h : ((∅ : TarskiSet.{u}) <ᵉ a ∧ FUNCT_3.one ≤ᵉ n) ∨ (a ≠ ∅ ∧ ABIAN.isOdd n)) :
    nRoot n (FUNCT_3.one /ᶜ a) = FUNCT_3.one /ᶜ nRoot n a := by
  rcases h with ⟨ha0, hn1⟩ | ⟨ha0, hodd⟩
  · have hinv0 : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one /ᶜ a := XREAL_1.th139 one_isReal ha zero_lt_one ha0
    rw [def1_nonneg ha0.1 hn1, def1_nonneg hinv0.1 hn1]
    exact PREPOWER.th23 ha hn ha0 hn1
  · have hn1 := odd_ge_one hn hodd
    rcases lt_or_ge_r ha zero_isReal with hlt | hge
    · have hna_pos : (∅ : TarskiSet.{u}) <ᵉ -ᶜ a := neg_pos_of_neg ha hlt
      rw [th10 (XREAL_0.div_isReal one_isReal ha) hn hodd,
          ← one_div_neg ha, def1_nonneg (XREAL_1.th139 one_isReal (XREAL_0.neg_isReal ha) zero_lt_one hna_pos).1 hn1,
          PREPOWER.th23 (XREAL_0.neg_isReal ha) hn hna_pos hn1,
          def1_neg_odd ha hlt hodd, one_div_neg (PREPOWER.nRoot_isReal n (-ᶜ a))]
    · have hpos : (∅ : TarskiSet.{u}) <ᵉ a := ⟨hge, fun h => ha0 h.symm⟩
      have hinv0 : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one /ᶜ a := XREAL_1.th139 one_isReal ha zero_lt_one hpos
      rw [def1_nonneg hpos.1 hn1, def1_nonneg hinv0.1 hn1]
      exact PREPOWER.th23 ha hn hpos hn1

/-- `POWER:13` — `(a ≥ 0 ∧ b > 0 ∧ n ≥ 1) ∨ (b ≠ 0 ∧ n is odd) → n-root (a / b) = n-root a / n-root b`. -/
theorem th13 {a b n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hn : ORDINAL1.isNatural n)
    (h : ((∅ : TarskiSet.{u}) ≤ᵉ a ∧ (∅ : TarskiSet.{u}) <ᵉ b ∧ FUNCT_3.one ≤ᵉ n) ∨ (b ≠ ∅ ∧ ABIAN.isOdd n)) :
    nRoot n (a /ᶜ b) = nRoot n a /ᶜ nRoot n b := by
  have heq : a /ᶜ b = a *ᶜ (FUNCT_3.one /ᶜ b) := by
    rw [XCMPLX_1.th99 (rc ha) (rc hb)]
  rw [heq]
  rcases h with ⟨ha0, hb0, hn1⟩ | ⟨hb0, hodd⟩
  · have hinv0 := (XREAL_1.th139 one_isReal hb zero_lt_one hb0).1
    rw [th11 ha (XREAL_0.div_isReal one_isReal hb) hn (Or.inl ⟨hn1, ha0, hinv0⟩),
        th12 hb hn (Or.inl ⟨hb0, hn1⟩),
        ← XCMPLX_1.th99 (rc (nRoot_isReal n a)) (rc (nRoot_isReal n b))]
  · rw [th11 ha (XREAL_0.div_isReal one_isReal hb) hn (Or.inr hodd),
        th12 hb hn (Or.inr ⟨hb0, hodd⟩),
        ← XCMPLX_1.th99 (rc (nRoot_isReal n a)) (rc (nRoot_isReal n b))]

/-- `POWER:14` — `(a ≥ 0 ∧ n ≥ 1 ∧ m ≥ 1) ∨ (n is odd ∧ m is odd) → n-root (m-root a) = (n * m)-root a`. -/
theorem th14 {a n m : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (h : ((∅ : TarskiSet.{u}) ≤ᵉ a ∧ FUNCT_3.one ≤ᵉ n ∧ FUNCT_3.one ≤ᵉ m) ∨ (ABIAN.isOdd n ∧ ABIAN.isOdd m)) :
    nRoot n (nRoot m a) = nRoot (n *ᶜ m) a := by
  rcases h with ⟨ha0, hn1, hm1⟩ | ⟨hnodd, hmodd⟩
  · have hnm1 : FUNCT_3.one ≤ᵉ n *ᶜ m := by
      have := XREAL_1.th66 one_isReal (nat_isReal hn) one_isReal (nat_isReal hm)
        zero_lt_one.1 hn1 zero_lt_one.1 hm1
      rwa [mul_one_r one_isReal] at this
    rw [def1_nonneg ha0 hm1, def1_nonneg (th7 ha hm ha0 hm1 |> fun h' => by rwa [def1_nonneg ha0 hm1] at h') hn1,
        def1_nonneg ha0 hnm1]
    exact PREPOWER.th25 ha hn hm ha0 hn1 hm1
  · have hnm_odd : ABIAN.isOdd (n *ᶜ m) := ABIAN.odd_mul_odd_isOdd (nat_isInt hn) (nat_isInt hm) hnodd hmodd
    have h4 := (th4 (nRoot_isReal n (nRoot m a)) (NAT_1.mul_isNatural hn hm) (Or.inr hnm_odd)).2
    rw [← NEWTON.th9 (rc (nRoot_isReal n (nRoot m a))) hn hm,
        (th4 (nRoot_isReal m a) hn (Or.inr hnodd)).1,
        (th4 ha hm (Or.inr hmodd)).1] at h4
    exact h4.symm

/-- `POWER:15` — `(a ≥ 0 ∧ n ≥ 1 ∧ m ≥ 1) ∨ (n is odd ∧ m is odd) → n-root a * m-root a = (n * m)-root (a |^ (n + m))`. -/
theorem th15 {a n m : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (h : ((∅ : TarskiSet.{u}) ≤ᵉ a ∧ FUNCT_3.one ≤ᵉ n ∧ FUNCT_3.one ≤ᵉ m) ∨ (ABIAN.isOdd n ∧ ABIAN.isOdd m)) :
    nRoot n a *ᶜ nRoot m a = nRoot (n *ᶜ m) (NEWTON.pow a (n +ᶜ m)) := by
  rcases h with ⟨ha0, hn1, hm1⟩ | ⟨hnodd, hmodd⟩
  · have hnm1 : FUNCT_3.one ≤ᵉ n *ᶜ m := by
      have := XREAL_1.th66 one_isReal (nat_isReal hn) one_isReal (nat_isReal hm)
        zero_lt_one.1 hn1 zero_lt_one.1 hm1
      rwa [mul_one_r one_isReal] at this
    rw [def1_nonneg ha0 hn1, def1_nonneg ha0 hm1,
        def1_nonneg (pow_nonneg ha (NAT_1.add_isNatural hn hm) ha0) hnm1]
    exact PREPOWER.th26 ha hn hm ha0 hn1 hm1
  · have hnm_odd : ABIAN.isOdd (n *ᶜ m) := ABIAN.odd_mul_odd_isOdd (nat_isInt hn) (nat_isInt hm) hnodd hmodd
    have h4 := (th4 (XREAL_0.mul_isReal (nRoot_isReal n a) (nRoot_isReal m a))
      (NAT_1.mul_isNatural hn hm) (Or.inr hnm_odd)).2
    rw [NEWTON.th7 (rc (nRoot_isReal n a)) (rc (nRoot_isReal m a)) (NAT_1.mul_isNatural hn hm),
        ← NEWTON.th9 (rc (nRoot_isReal n a)) hn hm,
        XCMPLX_0.mul_comm (rc (nat_isReal hn)) (rc (nat_isReal hm)),
        ← NEWTON.th9 (rc (nRoot_isReal m a)) hm hn,
        (th4 ha hn (Or.inr hnodd)).1, (th4 ha hm (Or.inr hmodd)).1,
        ← NEWTON.th8 (rc ha) hm hn,
        XCMPLX_0.add_comm (rc (nat_isReal hm)) (rc (nat_isReal hn))] at h4
    rw [XCMPLX_0.mul_comm (rc (nat_isReal hm)) (rc (nat_isReal hn))] at h4
    exact h4.symm

/-- `POWER:16` — `a ≤ b ∧ ((0 ≤ a ∧ n ≥ 1) ∨ n is odd) → n-root a ≤ n-root b`. -/
theorem th16 {a b n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hn : ORDINAL1.isNatural n) (hab : a ≤ᵉ b)
    (h : ((∅ : TarskiSet.{u}) ≤ᵉ a ∧ FUNCT_3.one ≤ᵉ n) ∨ ABIAN.isOdd n) :
    nRoot n a ≤ᵉ nRoot n b := by
  rcases h with ⟨ha0, hn1⟩ | hodd
  · have hb0 := le_trans_r zero_isReal ha hb ha0 hab
    rw [def1_nonneg ha0 hn1, def1_nonneg hb0 hn1]
    exact PREPOWER.th27 ha hb hn ha0 hab hn1
  · have hn1 := odd_ge_one hn hodd
    rcases lt_or_ge_r ha zero_isReal with ha_neg | ha0
    · rcases lt_or_ge_r hb zero_isReal with hb_neg | hb0
      · rw [def1_neg_odd ha ha_neg hodd, def1_neg_odd hb hb_neg hodd]
        exact neg_le_neg_r (PREPOWER.nRoot_isReal n (-ᶜ b)) (PREPOWER.nRoot_isReal n (-ᶜ a))
          (PREPOWER.th27 (XREAL_0.neg_isReal hb) (XREAL_0.neg_isReal ha) hn
            (neg_pos_of_neg hb hb_neg).1 (neg_le_neg_r ha hb hab) hn1)
      · have hna_pos := (PREPOWER.def2_pos hn hn1 (XREAL_0.neg_isReal ha) (neg_pos_of_neg ha ha_neg)).2.1.1
        have hle0 : nRoot n a ≤ᵉ ∅ := by
          rw [def1_neg_odd ha ha_neg hodd]
          have := neg_le_neg_r zero_isReal (PREPOWER.nRoot_isReal n (-ᶜ a)) hna_pos
          rwa [neg_zero_r] at this
        exact le_trans_r (nRoot_isReal n a) zero_isReal (nRoot_isReal n b) hle0 (th7 hb hn hb0 hn1)
    · have hb0 := le_trans_r zero_isReal ha hb ha0 hab
      rw [def1_nonneg ha0 hn1, def1_nonneg hb0 hn1]
      exact PREPOWER.th27 ha hb hn ha0 hab hn1

/-- `POWER:17` — `a < b ∧ ((0 ≤ a ∧ n ≥ 1) ∨ n is odd) → n-root a < n-root b`. -/
theorem th17 {a b n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hn : ORDINAL1.isNatural n) (hab : a <ᵉ b)
    (h : ((∅ : TarskiSet.{u}) ≤ᵉ a ∧ FUNCT_3.one ≤ᵉ n) ∨ ABIAN.isOdd n) :
    nRoot n a <ᵉ nRoot n b := by
  refine ⟨th16 ha hb hn hab.1 h, fun heq => hab.2 ?_⟩
  have ha' : (FUNCT_3.one ≤ᵉ n ∧ (∅ : TarskiSet.{u}) ≤ᵉ a) ∨ ABIAN.isOdd n :=
    h.imp (fun p => ⟨p.2, p.1⟩) id
  have hb' : (FUNCT_3.one ≤ᵉ n ∧ (∅ : TarskiSet.{u}) ≤ᵉ b) ∨ ABIAN.isOdd n :=
    h.imp (fun p => ⟨p.2, le_trans_r zero_isReal ha hb p.1 hab.1⟩) id
  calc a = NEWTON.pow (nRoot n a) n := (th4 ha hn ha').1.symm
    _ = NEWTON.pow (nRoot n b) n := by rw [heq]
    _ = b := (th4 hb hn hb').1

/-- `POWER:18` (`Th18`) — `a ≥ 1 ∧ n ≥ 1 → n-root a ≥ 1 ∧ a ≥ n-root a`. -/
theorem th18 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha1 : FUNCT_3.one ≤ᵉ a) (hn1 : FUNCT_3.one ≤ᵉ n) :
    FUNCT_3.one ≤ᵉ nRoot n a ∧ nRoot n a ≤ᵉ a := by
  rw [def1_nonneg (le_trans_r zero_isReal one_isReal ha zero_lt_one.1 ha1) hn1]
  exact PREPOWER.th29 ha hn ha1 hn1

/-- `POWER:19` — `a ≤ -1 ∧ n is odd → n-root a ≤ -1 ∧ a ≤ n-root a`. -/
theorem th19 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha1 : a ≤ᵉ -ᶜ FUNCT_3.one) (hodd : ABIAN.isOdd n) :
    nRoot n a ≤ᵉ -ᶜ FUNCT_3.one ∧ a ≤ᵉ nRoot n a := by
  have hna1 : FUNCT_3.one ≤ᵉ -ᶜ a := by
    have := neg_le_neg_r ha (XREAL_0.neg_isReal one_isReal) ha1
    rwa [neg_neg_r one_isReal] at this
  have h18 := th18 (XREAL_0.neg_isReal ha) hn hna1 (odd_ge_one hn hodd)
  rw [th10 ha hn hodd]
  constructor
  · exact neg_le_neg_r one_isReal (nRoot_isReal n (-ᶜ a)) h18.1
  · have := neg_le_neg_r (nRoot_isReal n (-ᶜ a)) (XREAL_0.neg_isReal ha) h18.2
    rwa [neg_neg_r ha] at this

/-- `POWER:20` (`Th20`) — `0 ≤ a ∧ a < 1 ∧ n ≥ 1 → a ≤ n-root a ∧ n-root a < 1`. -/
theorem th20 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (ha1 : a <ᵉ FUNCT_3.one) (hn1 : FUNCT_3.one ≤ᵉ n) :
    a ≤ᵉ nRoot n a ∧ nRoot n a <ᵉ FUNCT_3.one := by
  rw [def1_nonneg ha0 hn1]
  exact PREPOWER.th30 ha hn ha0 ha1 hn1

/-- `POWER:21` — `-1 < a ∧ a ≤ 0 ∧ n is odd → n-root a ≤ a ∧ -1 < n-root a`. -/
theorem th21 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha1 : -ᶜ FUNCT_3.one <ᵉ a) (ha0 : a ≤ᵉ ∅) (hodd : ABIAN.isOdd n) :
    nRoot n a ≤ᵉ a ∧ -ᶜ FUNCT_3.one <ᵉ nRoot n a := by
  have hna0 : (∅ : TarskiSet.{u}) ≤ᵉ -ᶜ a := neg_nonneg_of_nonpos ha ha0
  have hna1 : -ᶜ a <ᵉ FUNCT_3.one := by
    have := neg_lt_neg_r (XREAL_0.neg_isReal one_isReal) ha ha1
    rwa [neg_neg_r one_isReal] at this
  have h20 := th20 (XREAL_0.neg_isReal ha) hn hna0 hna1 (odd_ge_one hn hodd)
  rw [th10 ha hn hodd]
  constructor
  · have := neg_le_neg_r (XREAL_0.neg_isReal ha) (nRoot_isReal n (-ᶜ a)) h20.1
    rwa [neg_neg_r ha] at this
  · exact neg_lt_neg_r (nRoot_isReal n (-ᶜ a)) one_isReal h20.2

/-- `POWER:22` (`Th22`) — `a > 0 ∧ n ≥ 1 → n-root a - 1 ≤ (a - 1) / n`. -/
theorem th22 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hn1 : FUNCT_3.one ≤ᵉ n) :
    nRoot n a -ᶜ FUNCT_3.one ≤ᵉ (a -ᶜ FUNCT_3.one) /ᶜ n := by
  have hrR := nRoot_isReal n a
  have hr_pos : (∅ : TarskiSet.{u}) <ᵉ nRoot n a := by
    rw [def1_nonneg ha0.1 hn1]; exact (PREPOWER.def2_pos hn hn1 ha ha0).2.1
  let x := nRoot n a -ᶜ FUNCT_3.one
  have hxR := XREAL_0.sub_isReal hrR one_isReal
  have hx_gt : -ᶜ FUNCT_3.one <ᵉ x := by
    have h := (XREAL_1.th9 zero_isReal hrR one_isReal).mp hr_pos.1
    refine ⟨?_, fun heq => hr_pos.2 ?_⟩
    · rwa [XCMPLX_0.def8, zero_add_r (XREAL_0.neg_isReal one_isReal)] at h
    · have h1 := congrArg (fun z => z +ᶜ FUNCT_3.one) heq
      dsimp only [x] at h1
      rw [XCMPLX_0.add_comm (rc (XREAL_0.neg_isReal one_isReal)) (rc one_isReal),
          XCMPLX_0.def6 (rc one_isReal), (XCMPLX_1.th27 (rc hrR) (rc one_isReal)).symm] at h1
      exact h1
  have h1x : FUNCT_3.one +ᶜ x = nRoot n a := by
    dsimp only [x]; rw [XCMPLX_0.add_comm (rc one_isReal) (rc hxR)]; exact (XCMPLX_1.th27 (rc hrR) (rc one_isReal)).symm
  have hbern := PREPOWER.th16 hxR hn hx_gt
  rw [h1x, (th4 ha hn (Or.inl ⟨hn1, ha0.1⟩)).1] at hbern
  have hsub : n *ᶜ x ≤ᵉ a -ᶜ FUNCT_3.one := by
    have h := (XREAL_1.th9 (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal (nat_isReal hn) hxR)) ha one_isReal).mp hbern
    rwa [XCMPLX_0.add_comm (rc one_isReal) (rc (XREAL_0.mul_isReal (nat_isReal hn) hxR)),
         (XCMPLX_1.th26 (rc (XREAL_0.mul_isReal (nat_isReal hn) hxR)) (rc one_isReal)).symm] at h
  have hn_pos : (∅ : TarskiSet.{u}) <ᵉ n := lt_of_lt_of_le_r zero_isReal one_isReal (nat_isReal hn) zero_lt_one hn1
  have hdiv := XREAL_1.th72 (XREAL_0.sub_isReal ha one_isReal) (XREAL_0.mul_isReal (nat_isReal hn) hxR) (nat_isReal hn) hn_pos.1 hsub
  rwa [XCMPLX_0.mul_comm (rc (nat_isReal hn)) (rc hxR),
       ← XCMPLX_1.th89 (rc hxR) (rc (nat_isReal hn)) (Ne.symm hn_pos.2)] at hdiv

/-- `POWER:23` (`Th23`) — for `a > 0`, if `s.n = n-root a` for `n ≥ 1`, then `s` converges to `1`. -/
theorem th23 {s a : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) (ha : XREAL_0.isReal a)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a)
    (happ : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → FUNCT_1.apply s n = nRoot n a) :
    COMSEQ_2.isConvergent s ∧ SEQ_2.lim s = FUNCT_3.one := by
  refine PREPOWER.th33 hs ha ha0 fun n hn hn1 => ?_
  rw [happ n hn hn1, def1_nonneg ha0.1 hn1]

/-! ## Real powers `a to_power b` (`Def2`, `Th24`–`Th50`) -/

/-- `POWER:def 2` (`Def2`) — `a to_power b` for arbitrary real `a, b`. -/
noncomputable def toPower (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable ((∅ : TarskiSet.{u}) <ᵉ a)
  letI := Classical.propDecidable (a = ∅ ∧ (∅ : TarskiSet.{u}) <ᵉ b)
  letI := Classical.propDecidable (INT_1.isInteger b)
  if (∅ : TarskiSet.{u}) <ᵉ a then PREPOWER.powR a b
  else if a = ∅ ∧ (∅ : TarskiSet.{u}) <ᵉ b then ∅
  else if INT_1.isInteger b then PREPOWER.powZ a b
  else ∅

theorem def2_pos {a b : TarskiSet.{u}} (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    toPower a b = PREPOWER.powR a b := by
  unfold toPower; rw [ite_eq_left ha0]

theorem def2_zero_pos {b : TarskiSet.{u}} (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) :
    toPower ∅ b = ∅ := by
  unfold toPower
  rw [ite_eq_right (fun h => h.2 rfl), ite_eq_left ⟨rfl, hb0⟩]

theorem def2_int {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : INT_1.isInteger b) :
    toPower a b = PREPOWER.powZ a b := by
  unfold toPower
  by_cases ha0 : (∅ : TarskiSet.{u}) <ᵉ a
  · rw [ite_eq_left ha0, PREPOWER.th74 ha (int_isRat hb) ha0, PREPOWER.th99 ha hb ha0]
  · rw [ite_eq_right ha0]
    by_cases h0p : a = ∅ ∧ (∅ : TarskiSet.{u}) <ᵉ b
    · rw [ite_eq_left h0p, h0p.1]
      have hbnat : ORDINAL1.isNatural b := (ORDINAL1.def12 b).mpr (INT_1.th3 hb h0p.2.1)
      have hb1 : FUNCT_3.one ≤ᵉ b := by
        have h := INT_1.th7 zero_isInt hb h0p.2
        rwa [zero_add_r one_isReal] at h
      rw [PREPOWER.th36 hbnat, NEWTON.th11 hbnat hb1]
    · rw [ite_eq_right h0p, ite_eq_left hb]

/-- Redefinition: `a to_power b` is real for real `a, b`. -/
theorem toPower_isReal {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XREAL_0.isReal (toPower a b) := by
  unfold toPower
  split
  · exact PREPOWER.powR_isReal a b
  · split
    · exact zero_isReal
    · split
      · rename_i hb; exact PREPOWER.powZ_isReal ha hb
      · exact zero_isReal

/-- `POWER:24` (`Th24`) — `a to_power 0 = 1`. -/
theorem th24 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    toPower a ∅ = FUNCT_3.one := by
  rw [def2_int ha zero_isInt, PREPOWER.th34]

/-- `POWER:25` (`Th25`) — `a to_power 1 = a`. -/
theorem th25 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    toPower a FUNCT_3.one = a := by
  rw [def2_int ha one_isInt, PREPOWER.th35 ha]

/-- `POWER:26` (`Th26`) — `1 to_power a = 1`. -/
theorem th26 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    toPower FUNCT_3.one a = FUNCT_3.one := by
  rw [def2_pos zero_lt_one, PREPOWER.th73 ha]

/-- `POWER:27` (`Th27`) — `a > 0 → a to_power (b + c) = a to_power b * a to_power c`. -/
theorem th27 {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    toPower a (b +ᶜ c) = toPower a b *ᶜ toPower a c := by
  rw [def2_pos ha0, def2_pos ha0, def2_pos ha0]
  exact PREPOWER.th75 ha hb hc ha0

/-- `POWER:28` (`Th28`) — `a > 0 → a to_power (-c) = 1 / a to_power c`. -/
theorem th28 {a c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hc : XREAL_0.isReal c)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    toPower a (-ᶜ c) = FUNCT_3.one /ᶜ toPower a c := by
  rw [def2_pos ha0, def2_pos ha0]
  exact PREPOWER.th76 ha hc ha0

/-- `POWER:29` (`Th29`) — `a > 0 → a to_power (b - c) = a to_power b / a to_power c`. -/
theorem th29 {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    toPower a (b -ᶜ c) = toPower a b /ᶜ toPower a c := by
  rw [def2_pos ha0, def2_pos ha0, def2_pos ha0]
  exact PREPOWER.th77 ha hb hc ha0

/-- `POWER:30` — `a > 0 ∧ b > 0 → (a * b) to_power c = a to_power c * b to_power c`. -/
theorem th30 {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) :
    toPower (a *ᶜ b) c = toPower a c *ᶜ toPower b c := by
  rw [def2_pos (XREAL_1.th129 ha hb ha0 hb0), def2_pos ha0, def2_pos hb0]
  exact PREPOWER.th78 ha hb hc ha0 hb0

/-- `POWER:31` (`Th31`) — `a > 0 ∧ b > 0 → (a / b) to_power c = a to_power c / b to_power c`. -/
theorem th31 {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) :
    toPower (a /ᶜ b) c = toPower a c /ᶜ toPower b c := by
  rw [def2_pos (XREAL_1.th139 ha hb ha0 hb0), def2_pos ha0, def2_pos hb0]
  exact PREPOWER.th80 ha hb hc ha0 hb0

/-- `POWER:32` (`Th32`) — `a > 0 → (1 / a) to_power b = a to_power (-b)`. -/
theorem th32 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    toPower (FUNCT_3.one /ᶜ a) b = toPower a (-ᶜ b) := by
  rw [def2_pos (XREAL_1.th139 one_isReal ha zero_lt_one ha0), def2_pos ha0,
      PREPOWER.th79 ha hb ha0, ← PREPOWER.th76 ha hb ha0]

/-- `POWER:33` (`Th33`) — `a > 0 → (a to_power b) to_power c = a to_power (b * c)`. -/
theorem th33 {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    toPower (toPower a b) c = toPower a (b *ᶜ c) := by
  rw [def2_pos ha0, def2_pos (PREPOWER.th81 ha hb ha0), def2_pos ha0]
  exact PREPOWER.th91 ha hb hc ha0

/-- `POWER:34` (`Th34`) — `a > 0 → a to_power b > 0`. -/
theorem th34 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    (∅ : TarskiSet.{u}) <ᵉ toPower a b := by
  rw [def2_pos ha0]; exact PREPOWER.th81 ha hb ha0

/-- `POWER:35` (`Th35`) — `a > 1 ∧ b > 0 → a to_power b > 1`. -/
theorem th35 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha1 : FUNCT_3.one <ᵉ a) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) :
    FUNCT_3.one <ᵉ toPower a b := by
  rw [def2_pos (lt_trans_r zero_isReal one_isReal ha zero_lt_one ha1)]
  exact PREPOWER.th86 ha hb ha1 hb0

/-- `POWER:36` (`Th36`) — `a > 1 ∧ b < 0 → a to_power b < 1`. -/
theorem th36 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha1 : FUNCT_3.one <ᵉ a) (hb0 : b <ᵉ ∅) :
    toPower a b <ᵉ FUNCT_3.one := by
  rw [def2_pos (lt_trans_r zero_isReal one_isReal ha zero_lt_one ha1)]
  exact PREPOWER.th88 ha hb ha1 hb0

/-- `POWER:37` — `0 < a ∧ a < b ∧ c > 0 → a to_power c < b to_power c`. -/
theorem th37 {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hab : a <ᵉ b) (hc0 : (∅ : TarskiSet.{u}) <ᵉ c) :
    toPower a c <ᵉ toPower b c := by
  have hb0 := lt_trans_r zero_isReal ha hb ha0 hab
  have hba_gt1 : FUNCT_3.one <ᵉ b /ᶜ a := by
    have h := XREAL_1.th74 ha hb ha ha0 hab
    rwa [XCMPLX_1.th60 (rc ha) (Ne.symm ha0.2)] at h
  have hgt1 : FUNCT_3.one <ᵉ toPower (b /ᶜ a) c := th35 (XREAL_0.div_isReal hb ha) hc hba_gt1 hc0
  rw [th31 hb ha hc hb0 ha0] at hgt1
  have hpos := th34 ha hc ha0
  have hmul := XREAL_1.th68 one_isReal (XREAL_0.div_isReal (toPower_isReal hb) (toPower_isReal ha))
    (toPower_isReal ha) hpos hgt1
  rwa [one_mul_r (toPower_isReal ha),
       XCMPLX_1.th87 (rc (toPower_isReal hb)) (rc (toPower_isReal ha)) (Ne.symm hpos.2)] at hmul

/-- `POWER:38` — `0 < a ∧ a < b ∧ c < 0 → b to_power c < a to_power c`. -/
theorem th38 {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hab : a <ᵉ b) (hc0 : c <ᵉ ∅) :
    toPower b c <ᵉ toPower a c := by
  have hb0 := lt_trans_r zero_isReal ha hb ha0 hab
  have hba_gt1 : FUNCT_3.one <ᵉ b /ᶜ a := by
    have h := XREAL_1.th74 ha hb ha ha0 hab
    rwa [XCMPLX_1.th60 (rc ha) (Ne.symm ha0.2)] at h
  have hlt1 : toPower (b /ᶜ a) c <ᵉ FUNCT_3.one := th36 (XREAL_0.div_isReal hb ha) hc hba_gt1 hc0
  rw [th31 hb ha hc hb0 ha0] at hlt1
  have hpos := th34 ha hc ha0
  have hmul := XREAL_1.th68 (XREAL_0.div_isReal (toPower_isReal hb) (toPower_isReal ha)) one_isReal
    (toPower_isReal ha) hpos hlt1
  rwa [one_mul_r (toPower_isReal ha),
       XCMPLX_1.th87 (rc (toPower_isReal hb)) (rc (toPower_isReal ha)) (Ne.symm hpos.2)] at hmul

/-- `POWER:39` (`Th39`) — `a < b ∧ c > 1 → c to_power a < c to_power b`. -/
theorem th39 {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hc1 : FUNCT_3.one <ᵉ c) :
    toPower c a <ᵉ toPower c b := by
  rw [def2_pos (lt_trans_r zero_isReal one_isReal hc zero_lt_one hc1),
      def2_pos (lt_trans_r zero_isReal one_isReal hc zero_lt_one hc1)]
  exact PREPOWER.th83 hc ha hb hc1 hab

/-- `POWER:40` (`Th40`) — `a < b ∧ 0 < c ∧ c < 1 → c to_power b < c to_power a`. -/
theorem th40 {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hc0 : (∅ : TarskiSet.{u}) <ᵉ c) (hc1 : c <ᵉ FUNCT_3.one) :
    toPower c b <ᵉ toPower c a := by
  have hinv_gt1 : FUNCT_3.one <ᵉ FUNCT_3.one /ᶜ c := by
    have h := XREAL_1.th74 hc one_isReal hc hc0 hc1
    rwa [XCMPLX_1.th60 (rc hc) (Ne.symm hc0.2)] at h
  have h1 := th39 ha hb (XREAL_0.div_isReal one_isReal hc) hab hinv_gt1
  rw [th32 hc ha hc0, th32 hc hb hc0, th28 hc ha hc0, th28 hc hb hc0] at h1
  have hca := th34 hc ha hc0
  have hcb := th34 hc hb hc0
  have h2 := XREAL_1.th68 (XREAL_0.div_isReal one_isReal (toPower_isReal hc))
    (XREAL_0.div_isReal one_isReal (toPower_isReal hc)) (toPower_isReal hc) hca h1
  rw [XCMPLX_1.th87 (rc one_isReal) (rc (toPower_isReal hc)) (Ne.symm hca.2)] at h2
  have h3 := XREAL_1.th68 one_isReal
    (XREAL_0.mul_isReal (XREAL_0.div_isReal one_isReal (toPower_isReal hc)) (toPower_isReal hc))
    (toPower_isReal hc) hcb h2
  rwa [one_mul_r (toPower_isReal hc),
       XCMPLX_0.mul_comm (rc (XREAL_0.div_isReal one_isReal (toPower_isReal hc))) (rc (toPower_isReal hc)),
       ← XCMPLX_1.th4 (rc (toPower_isReal hc)) (rc (XREAL_0.div_isReal one_isReal (toPower_isReal hc))) (rc (toPower_isReal hc)),
       XCMPLX_1.th87 (rc one_isReal) (rc (toPower_isReal hc)) (Ne.symm hcb.2),
       mul_one_r (toPower_isReal hc)] at h3

/-- Registration & `POWER:41` — for natural `n`, `a to_power n = a |^ n`. -/
theorem th41 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n) :
    toPower a n = NEWTON.pow a n := by
  rw [def2_int ha (nat_isInt hn), PREPOWER.th36 hn]

/-- `POWER:42` (`Th42`) — for integer `k ≠ 0`, `0 to_power k = 0`. -/
theorem th42 {k : TarskiSet.{u}} (hk : INT_1.isInteger k) (hk0 : k ≠ ∅) :
    toPower ∅ k = ∅ := by
  rw [def2_int zero_isReal hk, PREPOWER.th100 hk hk0]

/-- `POWER:43` — for integer `k`, `a to_power k = a #Z k`. -/
theorem th43 {a k : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hk : INT_1.isInteger k) :
    toPower a k = PREPOWER.powZ a k :=
  def2_int ha hk

/-- `POWER:44` (`Th44`) — for `a > 0` and rational `p`, `a to_power p = a #Q p`. -/
theorem th44 {a p : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hp : RAT_1.isRational p)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    toPower a p = PREPOWER.powQ a p := by
  rw [def2_pos ha0, PREPOWER.th74 ha hp ha0]

/-- `POWER:45` (`Th45`) — for `a ≥ 0` and `n ≥ 1`, `a to_power (1 / n) = n-root a`. -/
theorem th45 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hn1 : FUNCT_3.one ≤ᵉ n) :
    toPower a (FUNCT_3.one /ᶜ n) = nRoot n a := by
  have hn_pos : (∅ : TarskiSet.{u}) <ᵉ n := lt_of_lt_of_le_r zero_isReal one_isReal (nat_isReal hn) zero_lt_one hn1
  have hinv_pos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one /ᶜ n := XREAL_1.th139 one_isReal (nat_isReal hn) zero_lt_one hn_pos
  by_cases h0 : a = ∅
  · rw [h0, def2_zero_pos hinv_pos, th5 hn1]
  · have ha_pos : (∅ : TarskiSet.{u}) <ᵉ a := ⟨ha0, fun h => h0 h.symm⟩
    have hpow : NEWTON.pow (toPower a (FUNCT_3.one /ᶜ n)) n = a := by
      rw [← th41 (toPower_isReal ha) hn,
          th33 ha (XREAL_0.div_isReal one_isReal (nat_isReal hn)) (nat_isReal hn) ha_pos,
          XCMPLX_1.th87 (rc one_isReal) (rc (nat_isReal hn)) (Ne.symm hn_pos.2),
          th25 ha]
    rw [def1_nonneg ha0 hn1]
    exact PREPOWER.def2_unique hn hn1 ha (toPower_isReal ha)
      (th34 ha (XREAL_0.div_isReal one_isReal (nat_isReal hn)) ha_pos).1 hpow

/-- `POWER:46` (`Th46`) — `a to_power 2 = a^2`. -/
theorem th46 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    toPower a XCMPLX_1.two = SQUARE_1.sq a := by
  rw [th41 ha two_isNatural, two_eq_one_add_one, NEWTON.th6 (rc ha) one_isNatural,
      NEWTON.th5 (rc ha), SQUARE_1.def1]

/-- `POWER:47` (`Th47`) — for even integer `k`, `(-a) to_power k = a to_power k`. -/
theorem th47 {a k : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hk : INT_1.isInteger k)
    (hev : ABIAN.isEven k) :
    toPower (-ᶜ a) k = toPower a k := by
  rw [def2_int (XREAL_0.neg_isReal ha) hk, def2_int ha hk]
  have habs_ev : ABIAN.isEven (COMPLEX1.cabs k) := by
    obtain ⟨j, hj, rfl⟩ := (ABIAN.th11 hk).mp hev
    rw [COMPLEX1.th65 (rc two_isReal) (rc (int_isReal hj)),
        COMPLEX1.th43 two_isReal zero_lt_two.1]
    exact ABIAN.two_mul_isEven (nat_isInt (PREPOWER.abs_int_isNatural hj))
  unfold PREPOWER.powZ
  by_cases h0 : (∅ : TarskiSet.{u}) ≤ᵉ k
  · rw [ite_eq_left h0, ite_eq_left h0, th1 ha (PREPOWER.abs_int_isNatural hk) habs_ev]
  · rw [ite_eq_right h0, ite_eq_right h0, th1 ha (PREPOWER.abs_int_isNatural hk) habs_ev]

/-- `POWER:48` — for odd integer `k`, `(-a) to_power k = -(a to_power k)`. -/
theorem th48 {a k : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hk : INT_1.isInteger k)
    (hodd : ABIAN.isOdd k) :
    toPower (-ᶜ a) k = -ᶜ (toPower a k) := by
  rw [def2_int (XREAL_0.neg_isReal ha) hk, def2_int ha hk]
  have habs_odd : ABIAN.isOdd (COMPLEX1.cabs k) := by
    intro hev
    have hk_ev : ABIAN.isEven k := by
      rcases lt_or_ge_r (int_isReal hk) zero_isReal with hlt | hge
      · rw [COMPLEX1.th70 (int_isReal hk) hlt.1] at hev
        obtain ⟨j, hj, hkj⟩ := (ABIAN.th11 (INT_1.neg_isInteger hk)).mp hev
        refine (ABIAN.th11 hk).mpr ⟨-ᶜ j, INT_1.neg_isInteger hj, ?_⟩
        rw [neg_mul_right two_isReal (int_isReal hj), ← hkj, neg_neg_r (int_isReal hk)]
      · rwa [COMPLEX1.th43 (int_isReal hk) hge] at hev
    exact hodd hk_ev
  unfold PREPOWER.powZ
  by_cases h0 : (∅ : TarskiSet.{u}) ≤ᵉ k
  · rw [ite_eq_left h0, ite_eq_left h0, th2 ha (PREPOWER.abs_int_isNatural hk) habs_odd]
  · rw [ite_eq_right h0, ite_eq_right h0, th2 ha (PREPOWER.abs_int_isNatural hk) habs_odd,
        ← XCMPLX_1.th215 (rc (XREAL_0.neg_isReal (pow_isReal ha (PREPOWER.abs_int_isNatural hk)))),
        one_div_neg (pow_isReal ha (PREPOWER.abs_int_isNatural hk)),
        XCMPLX_1.th215 (rc (pow_isReal ha (PREPOWER.abs_int_isNatural hk)))]

/-- `POWER:49` — Bernoulli's inequality: `-1 < a → 1 + n * a ≤ (1 + a) to_power n`. -/
theorem th49 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha1 : -ᶜ FUNCT_3.one <ᵉ a) :
    FUNCT_3.one +ᶜ n *ᶜ a ≤ᵉ toPower (FUNCT_3.one +ᶜ a) n := by
  rw [th41 (XREAL_0.add_isReal one_isReal ha) hn]
  exact PREPOWER.th16 ha hn ha1

/-- `POWER:50` (`Th50`) — injectivity of `c ↦ a to_power c` for `a > 0 ∧ a ≠ 1`. -/
theorem th50 {a c d : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (ha1 : a ≠ FUNCT_3.one) (hcd : c ≠ d) :
    toPower a c ≠ toPower a d := by
  rcases lt_or_ge_r ha one_isReal with halt1 | hage1
  · rcases lt_or_ge_r hc hd with hlt | hge
    · exact (th40 hc hd ha hlt ha0 halt1).2.symm
    · exact (th40 hd hc ha ⟨hge, fun h => hcd h.symm⟩ ha0 halt1).2
  · have hagt1 : FUNCT_3.one <ᵉ a := ⟨hage1, fun h => ha1 h.symm⟩
    rcases lt_or_ge_r hc hd with hlt | hge
    · exact (th39 hc hd ha hlt hagt1).2
    · exact (th39 hd hc ha ⟨hge, fun h => hcd h.symm⟩ hagt1).2.symm

/-! ## Logarithms `log(a, b)` (`Def3`, `Th51`–`Th58`) -/

private theorem log_exists_gt1 {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha1 : FUNCT_3.one <ᵉ a) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) :
    ∃ x, XREAL_0.isReal x ∧ toPower a x = b := by
  have ha0 : (∅ : TarskiSet.{u}) <ᵉ a := lt_trans_r zero_isReal one_isReal ha zero_lt_one ha1
  let e := a -ᶜ FUNCT_3.one
  have heR : XREAL_0.isReal e := XREAL_0.sub_isReal ha one_isReal
  have he_pos : (∅ : TarskiSet.{u}) <ᵉ e := XREAL_1.th50 one_isReal ha ha1
  have he_gt_m1 : -ᶜ FUNCT_3.one <ᵉ e :=
    lt_trans_r (XREAL_0.neg_isReal one_isReal) zero_isReal heR
      (by have := neg_lt_neg_r zero_isReal one_isReal zero_lt_one; rwa [neg_zero_r] at this) he_pos
  have h1e : FUNCT_3.one +ᶜ e = a := by
    dsimp only [e]; rw [XCMPLX_0.add_comm (rc one_isReal) (rc heR)]
    exact (XCMPLX_1.th27 (rc ha) (rc one_isReal)).symm
  -- Helper: ∀ M > 0, ∃ n : Nat, M < toPower a n
  have hgrow : ∀ M, XREAL_0.isReal M → (∅ : TarskiSet.{u}) <ᵉ M →
      ∃ n, ORDINAL1.isNatural n ∧ M <ᵉ toPower a n := by
    intro M hMR hM0
    obtain ⟨n, hn, hngt⟩ := SEQ_4.th3 (XREAL_0.div_isReal hMR heR)
    refine ⟨n, hn, ?_⟩
    have hmul := XREAL_1.th68 (XREAL_0.div_isReal hMR heR) (nat_isReal hn) heR he_pos hngt
    rw [XCMPLX_1.th87 (rc hMR) (rc heR) (Ne.symm he_pos.2)] at hmul
    have hbern := th49 heR hn he_gt_m1
    rw [h1e] at hbern
    have h1 : n *ᶜ e ≤ᵉ FUNCT_3.one +ᶜ n *ᶜ e := by
      have h := XREAL_1.th31 one_isReal (XREAL_0.mul_isReal (nat_isReal hn) heR) zero_lt_one.1
      exact h
    exact lt_of_lt_of_le_r hMR (XREAL_0.mul_isReal (nat_isReal hn) heR) (toPower_isReal ha) hmul
      (le_trans_r (XREAL_0.mul_isReal (nat_isReal hn) heR)
        (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal (nat_isReal hn) heR))
        (toPower_isReal ha) h1 hbern)
  -- X = { c ∈ REAL | a to_power c ≤ b }
  let X := Classical.choose (XBOOLE_0.sch_separation NUMBERS.REAL (fun c => toPower a c ≤ᵉ b))
  have hX_mem : ∀ c, c ∈ X ↔ c ∈ NUMBERS.REAL ∧ toPower a c ≤ᵉ b :=
    Classical.choose_spec (XBOOLE_0.sch_separation NUMBERS.REAL (fun c => toPower a c ≤ᵉ b))
  have hX_real : MEMBERED.isRealMembered X := fun c hc => (XREAL_0.def1 c).mpr ((hX_mem c).mp hc).1
  -- X is non-empty: pick n with 1/b < a^n, then a^(-n) = 1/a^n < b
  have hX_ne : X ≠ ∅ := by
    obtain ⟨n, hn, hngt⟩ := hgrow (FUNCT_3.one /ᶜ b) (XREAL_0.div_isReal one_isReal hb)
      (XREAL_1.th139 one_isReal hb zero_lt_one hb0)
    have hne : -ᶜ n ∈ X := by
      refine (hX_mem (-ᶜ n)).mpr ⟨(XREAL_0.def1 _).mp (XREAL_0.neg_isReal (nat_isReal hn)), ?_⟩
      rw [th28 ha (nat_isReal hn) ha0]
      have h1 := XREAL_1.th68 (XREAL_0.div_isReal one_isReal hb) (toPower_isReal ha) hb hb0 hngt
      rw [XCMPLX_1.th87 (rc one_isReal) (rc hb) (Ne.symm hb0.2)] at h1
      have hpos := th34 ha (nat_isReal hn) ha0
      have h2 := XREAL_1.th72 (XREAL_0.mul_isReal (toPower_isReal ha) hb) one_isReal (toPower_isReal ha) hpos.1 h1.1
      rwa [XCMPLX_0.mul_comm (rc (toPower_isReal ha)) (rc hb),
           ← XCMPLX_1.th89 (rc hb) (rc (toPower_isReal ha)) (Ne.symm hpos.2)] at h2
    intro h0; exact (XBOOLE_0.empty_iff (-ᶜ n)).mp (h0 ▸ hne)
  -- X is bounded above: pick N with b < a^N
  have hX_ba : XXREAL_2.isBoundedAbove X := by
    obtain ⟨N, hN, hNgt⟩ := hgrow b hb hb0
    refine ⟨N, nat_isReal hN, re (nat_isReal hN), fun c hc => ?_⟩
    have ⟨hcR, hcle⟩ := (hX_mem c).mp hc
    have hcR' := (XREAL_0.def1 c).mpr hcR
    rcases lt_or_ge_r (nat_isReal hN) hcR' with hlt | hge
    · have hgt := th39 (nat_isReal hN) hcR' ha hlt ha1
      exact (not_lt_of_le_r (toPower_isReal ha) hb hcle (lt_trans_r hb (toPower_isReal ha) (toPower_isReal ha) hNgt hgt)).elim
    · exact hge
  -- Take supremum x of X via SEQ_4.th5
  obtain ⟨x, hxR, hub, happ⟩ := SEQ_4.th5 hX_real hX_ne hX_ba
  -- Helper: ∀ r > 1, ∃ n ≥ 1, a to_power (1 / n) < r (from th22!)
  have hroot_lt : ∀ r, XREAL_0.isReal r → FUNCT_3.one <ᵉ r →
      ∃ n, ORDINAL1.isNatural n ∧ FUNCT_3.one ≤ᵉ n ∧ toPower a (FUNCT_3.one /ᶜ n) <ᵉ r := by
    intro r hrR hr1
    have hr1_pos : (∅ : TarskiSet.{u}) <ᵉ r -ᶜ FUNCT_3.one := XREAL_1.th50 one_isReal hrR hr1
    obtain ⟨n0, hn0, hn0gt⟩ := SEQ_4.th3 (XREAL_0.div_isReal heR (XREAL_0.sub_isReal hrR one_isReal))
    let n := n0 +ᶜ FUNCT_3.one
    have hn : ORDINAL1.isNatural n := NAT_1.add_isNatural hn0 one_isNatural
    have hn1 : FUNCT_3.one ≤ᵉ n := XREAL_1.th31 (nat_isReal hn0) one_isReal (NAT_1.th2 hn0)
    have hn_pos : (∅ : TarskiSet.{u}) <ᵉ n := lt_of_lt_of_le_r zero_isReal one_isReal (nat_isReal hn) zero_lt_one hn1
    have hngt : e /ᶜ (r -ᶜ FUNCT_3.one) <ᵉ n :=
      lt_trans_r (XREAL_0.div_isReal heR (XREAL_0.sub_isReal hrR one_isReal)) (nat_isReal hn0) (nat_isReal hn)
        hn0gt (XREAL_1.th29 one_isReal (nat_isReal hn0) zero_lt_one)
    refine ⟨n, hn, hn1, ?_⟩
    rw [th45 ha hn ha0.1 hn1]
    have h22 := th22 ha hn ha0 hn1
    have hmul := XREAL_1.th68 (XREAL_0.div_isReal heR (XREAL_0.sub_isReal hrR one_isReal)) (nat_isReal hn)
      (XREAL_0.sub_isReal hrR one_isReal) hr1_pos hngt
    rw [XCMPLX_1.th87 (rc heR) (rc (XREAL_0.sub_isReal hrR one_isReal)) (Ne.symm hr1_pos.2)] at hmul
    have hdiv := XREAL_1.th74 heR (XREAL_0.mul_isReal (nat_isReal hn) (XREAL_0.sub_isReal hrR one_isReal))
      (nat_isReal hn) hn_pos hmul
    rw [XCMPLX_0.mul_comm (rc (nat_isReal hn)) (rc (XREAL_0.sub_isReal hrR one_isReal)),
        ← XCMPLX_1.th89 (rc (XREAL_0.sub_isReal hrR one_isReal)) (rc (nat_isReal hn)) (Ne.symm hn_pos.2)] at hdiv
    have hlt := lt_of_le_of_lt_r (XREAL_0.sub_isReal (nRoot_isReal n a) one_isReal)
      (XREAL_0.div_isReal heR (nat_isReal hn)) (XREAL_0.sub_isReal hrR one_isReal) h22 hdiv
    have hadd := XREAL_1.th8 (XREAL_0.sub_isReal (nRoot_isReal n a) one_isReal)
      (XREAL_0.sub_isReal hrR one_isReal) one_isReal one_isReal hlt (le_refl_r one_isReal)
    rwa [(XCMPLX_1.th27 (rc (nRoot_isReal n a)) (rc one_isReal)).symm,
         (XCMPLX_1.th27 (rc hrR) (rc one_isReal)).symm] at hadd
  refine ⟨x, hxR, ?_⟩
  have hax_pos := th34 ha hxR ha0
  rcases lt_or_ge_r (toPower_isReal ha) hb with hlt | hge
  · -- Impossible: a^x < b → pick n with a^(1/n) < b / a^x → x + 1/n ∈ X, contradicting ub!
    have hratio_gt1 : FUNCT_3.one <ᵉ b /ᶜ toPower a x := by
      have h := XREAL_1.th74 (toPower_isReal ha) hb (toPower_isReal ha) hax_pos hlt
      rwa [XCMPLX_1.th60 (rc (toPower_isReal ha)) (Ne.symm hax_pos.2)] at h
    obtain ⟨n, hn, hn1, hnlt⟩ := hroot_lt (b /ᶜ toPower a x) (XREAL_0.div_isReal hb (toPower_isReal ha)) hratio_gt1
    have hn_pos := lt_of_lt_of_le_r zero_isReal one_isReal (nat_isReal hn) zero_lt_one hn1
    have hinv_pos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one /ᶜ n := XREAL_1.th139 one_isReal (nat_isReal hn) zero_lt_one hn_pos
    have hprod_lt : toPower a (x +ᶜ FUNCT_3.one /ᶜ n) <ᵉ b := by
      rw [th27 ha hxR (XREAL_0.div_isReal one_isReal (nat_isReal hn)) ha0]
      have h := XREAL_1.th68 (toPower_isReal ha) (XREAL_0.div_isReal hb (toPower_isReal ha))
        (toPower_isReal ha) hax_pos hnlt
      rwa [XCMPLX_0.mul_comm (rc (toPower_isReal ha)) (rc (toPower_isReal ha)),
           XCMPLX_1.th87 (rc hb) (rc (toPower_isReal ha)) (Ne.symm hax_pos.2)] at h
    have hmem : x +ᶜ FUNCT_3.one /ᶜ n ∈ X :=
      (hX_mem _).mpr ⟨(XREAL_0.def1 _).mp (XREAL_0.add_isReal hxR (XREAL_0.div_isReal one_isReal (nat_isReal hn))), hprod_lt.1⟩
    have hle := hub _ hmem
    have hgt := XREAL_1.th29 (XREAL_0.div_isReal one_isReal (nat_isReal hn)) hxR hinv_pos
    exact (not_lt_of_le_r (XREAL_0.add_isReal hxR (XREAL_0.div_isReal one_isReal (nat_isReal hn))) hxR hle hgt).elim
  · by_cases heq : toPower a x = b
    · exact heq
    · -- Impossible: b < a^x → pick n with a^(1/n) < a^x / b → a^(x - 1/n) > b, contradicting happ!
      have hgt : b <ᵉ toPower a x := ⟨hge, fun h => heq h.symm⟩
      have hratio_gt1 : FUNCT_3.one <ᵉ toPower a x /ᶜ b := by
        have h := XREAL_1.th74 hb (toPower_isReal ha) hb hb0 hgt
        rwa [XCMPLX_1.th60 (rc hb) (Ne.symm hb0.2)] at h
      obtain ⟨n, hn, hn1, hnlt⟩ := hroot_lt (toPower a x /ᶜ b) (XREAL_0.div_isReal (toPower_isReal ha) hb) hratio_gt1
      have hn_pos := lt_of_lt_of_le_r zero_isReal one_isReal (nat_isReal hn) zero_lt_one hn1
      have hinvR := XREAL_0.div_isReal one_isReal (nat_isReal hn)
      have hinv_pos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one /ᶜ n := XREAL_1.th139 one_isReal (nat_isReal hn) zero_lt_one hn_pos
      obtain ⟨c, hcX, hclt⟩ := happ (FUNCT_3.one /ᶜ n) hinvR hinv_pos
      have ⟨hcR, hcle⟩ := (hX_mem c).mp hcX
      have hcR' := (XREAL_0.def1 c).mpr hcR
      have hpow_gt : b <ᵉ toPower a (x -ᶜ FUNCT_3.one /ᶜ n) := by
        rw [th29 ha hxR hinvR ha0]
        have ha1n_pos := th34 ha hinvR ha0
        have h1 := XREAL_1.th68 (toPower_isReal ha) (XREAL_0.div_isReal (toPower_isReal ha) hb) hb hb0 hnlt
        rw [XCMPLX_1.th87 (rc (toPower_isReal ha)) (rc hb) (Ne.symm hb0.2)] at h1
        have h2 := XREAL_1.th74 (XREAL_0.mul_isReal (toPower_isReal ha) hb) (toPower_isReal ha)
          (toPower_isReal ha) ha1n_pos h1
        rwa [XCMPLX_0.mul_comm (rc (toPower_isReal ha)) (rc hb),
             ← XCMPLX_1.th89 (rc hb) (rc (toPower_isReal ha)) (Ne.symm ha1n_pos.2)] at h2
      have hpow_lt := th39 (XREAL_0.sub_isReal hxR hinvR) hcR' ha hclt ha1
      exact (not_lt_of_le_r (toPower_isReal ha) hb hcle
        (lt_trans_r hb (toPower_isReal ha) (toPower_isReal ha) hpow_gt hpow_lt)).elim

theorem log_exists {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (ha1 : a ≠ FUNCT_3.one) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) :
    ∃ x, XREAL_0.isReal x ∧ toPower a x = b := by
  rcases lt_or_ge_r ha one_isReal with halt1 | hage1
  · have hinv_gt1 : FUNCT_3.one <ᵉ FUNCT_3.one /ᶜ a := by
      have h := XREAL_1.th74 ha one_isReal ha ha0 halt1
      rwa [XCMPLX_1.th60 (rc ha) (Ne.symm ha0.2)] at h
    obtain ⟨x, hxR, hxeq⟩ := log_exists_gt1 (XREAL_0.div_isReal one_isReal ha) hb hinv_gt1 hb0
    refine ⟨-ᶜ x, XREAL_0.neg_isReal hxR, ?_⟩
    rw [← th32 ha hxR ha0]
    exact hxeq
  · exact log_exists_gt1 ha hb ⟨hage1, fun h => ha1 h.symm⟩ hb0

/-- `POWER:def 3` (`Def3`) — logarithm `log(a, b)`. -/
noncomputable def log (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable (∃ x, XREAL_0.isReal x ∧ toPower a x = b)
  if h : ∃ x, XREAL_0.isReal x ∧ toPower a x = b then Classical.choose h else ∅

/-- Redefinition: `log(a, b)` is real. -/
theorem log_isReal (a b : TarskiSet.{u}) : XREAL_0.isReal (log a b) := by
  unfold log
  split
  · rename_i h; exact (Classical.choose_spec h).1
  · exact zero_isReal

/-- Specification `POWER:def 3`: for `a > 0, a ≠ 1, b > 0`, `a to_power log(a, b) = b`. -/
theorem def3_spec {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (ha1 : a ≠ FUNCT_3.one) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) :
    toPower a (log a b) = b := by
  unfold log
  rw [dite_eq_left (log_exists ha hb ha0 ha1 hb0)]
  exact (Classical.choose_spec (log_exists ha hb ha0 ha1 hb0)).2

/-- Uniqueness `POWER:def 3`: for `a > 0, a ≠ 1, b > 0` and real `x`, `a to_power x = b → log(a, b) = x`. -/
theorem def3 {a b x : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hx : XREAL_0.isReal x)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (ha1 : a ≠ FUNCT_3.one) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) :
    log a b = x ↔ toPower a x = b := by
  constructor
  · rintro rfl; exact def3_spec ha hb ha0 ha1 hb0
  · intro heq
    exact Classical.byContradiction fun hne =>
      th50 ha (log_isReal a b) hx ha0 ha1 hne ((def3_spec ha hb ha0 ha1 hb0).trans heq.symm)

/-- `POWER:51` — `a > 0 ∧ a ≠ 1 → log(a, 1) = 0`. -/
theorem th51 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (ha1 : a ≠ FUNCT_3.one) :
    log a FUNCT_3.one = ∅ :=
  (def3 ha one_isReal zero_isReal ha0 ha1 zero_lt_one).mpr (th24 ha)

/-- `POWER:52` — `a > 0 ∧ a ≠ 1 → log(a, a) = 1`. -/
theorem th52 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (ha1 : a ≠ FUNCT_3.one) :
    log a a = FUNCT_3.one :=
  (def3 ha ha one_isReal ha0 ha1 ha0).mpr (th25 ha)

/-- `POWER:53` — `a > 0 ∧ a ≠ 1 ∧ b > 0 ∧ c > 0 → log(a, b) + log(a, c) = log(a, b * c)`. -/
theorem th53 {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (ha1 : a ≠ FUNCT_3.one)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (hc0 : (∅ : TarskiSet.{u}) <ᵉ c) :
    log a b +ᶜ log a c = log a (b *ᶜ c) := by
  symm
  refine (def3 ha (XREAL_0.mul_isReal hb hc) (XREAL_0.add_isReal (log_isReal a b) (log_isReal a c))
    ha0 ha1 (XREAL_1.th129 hb hc hb0 hc0)).mpr ?_
  rw [th27 ha (log_isReal a b) (log_isReal a c) ha0,
      def3_spec ha hb ha0 ha1 hb0, def3_spec ha hc ha0 ha1 hc0]

/-- `POWER:54` — `a > 0 ∧ a ≠ 1 ∧ b > 0 ∧ c > 0 → log(a, b) - log(a, c) = log(a, b / c)`. -/
theorem th54 {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (ha1 : a ≠ FUNCT_3.one)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (hc0 : (∅ : TarskiSet.{u}) <ᵉ c) :
    log a b -ᶜ log a c = log a (b /ᶜ c) := by
  symm
  refine (def3 ha (XREAL_0.div_isReal hb hc) (XREAL_0.sub_isReal (log_isReal a b) (log_isReal a c))
    ha0 ha1 (XREAL_1.th139 hb hc hb0 hc0)).mpr ?_
  rw [th29 ha (log_isReal a b) (log_isReal a c) ha0,
      def3_spec ha hb ha0 ha1 hb0, def3_spec ha hc ha0 ha1 hc0]

/-- `POWER:55` — `a > 0 ∧ a ≠ 1 ∧ b > 0 → log(a, b to_power c) = c * log(a, b)`. -/
theorem th55 {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (ha1 : a ≠ FUNCT_3.one) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) :
    log a (toPower b c) = c *ᶜ log a b := by
  refine (def3 ha (toPower_isReal hb) (XREAL_0.mul_isReal hc (log_isReal a b))
    ha0 ha1 (th34 hb hc hb0)).mpr ?_
  rw [XCMPLX_0.mul_comm (rc hc) (rc (log_isReal a b)),
      ← th33 ha (log_isReal a b) hc ha0, def3_spec ha hb ha0 ha1 hb0]

/-- `POWER:56` — change of base: `log(a, c) = log(a, b) * log(b, c)`. -/
theorem th56 {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (ha1 : a ≠ FUNCT_3.one)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (hb1 : b ≠ FUNCT_3.one) (hc0 : (∅ : TarskiSet.{u}) <ᵉ c) :
    log a c = log a b *ᶜ log b c := by
  refine (def3 ha hc (XREAL_0.mul_isReal (log_isReal a b) (log_isReal b c)) ha0 ha1 hc0).mpr ?_
  rw [← th33 ha (log_isReal a b) (log_isReal b c) ha0,
      def3_spec ha hb ha0 ha1 hb0, def3_spec hb hc hb0 hb1 hc0]

/-- `POWER:57` — `a > 1 ∧ 0 < b ∧ b < c → log(a, b) < log(a, c)`. -/
theorem th57 {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha1 : FUNCT_3.one <ᵉ a) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (hbc : b <ᵉ c) :
    log a b <ᵉ log a c := by
  have ha0 := lt_trans_r zero_isReal one_isReal ha zero_lt_one ha1
  have hc0 := lt_trans_r zero_isReal hb hc hb0 hbc
  rcases lt_or_ge_r (log_isReal a b) (log_isReal a c) with hlt | hge
  · exact hlt
  · by_cases heq : log a b = log a c
    · have h1 := def3_spec ha hb ha0 (Ne.symm ha1.2) hb0
      have h2 := def3_spec ha hc ha0 (Ne.symm ha1.2) hc0
      rw [heq, h2] at h1
      exact (hbc.2 h1.symm).elim
    · have hgt := th39 (log_isReal a c) (log_isReal a b) ha ⟨hge, fun h => heq h.symm⟩ ha1
      rw [def3_spec ha hb ha0 (Ne.symm ha1.2) hb0, def3_spec ha hc ha0 (Ne.symm ha1.2) hc0] at hgt
      exact (not_lt_of_le_r hb hc hbc.1 hgt).elim

/-- `POWER:58` — `0 < a ∧ a < 1 ∧ 0 < b ∧ b < c → log(a, c) < log(a, b)`. -/
theorem th58 {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (ha1 : a <ᵉ FUNCT_3.one)
    (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) (hbc : b <ᵉ c) :
    log a c <ᵉ log a b := by
  have hc0 := lt_trans_r zero_isReal hb hc hb0 hbc
  rcases lt_or_ge_r (log_isReal a c) (log_isReal a b) with hlt | hge
  · exact hlt
  · by_cases heq : log a c = log a b
    · have h1 := def3_spec ha hb ha0 ha1.2 hb0
      have h2 := def3_spec ha hc ha0 ha1.2 hc0
      rw [heq, h1] at h2
      exact (hbc.2 h2).elim
    · have hgt := th40 (log_isReal a b) (log_isReal a c) ha ⟨hge, fun h => heq h.symm⟩ ha0 ha1
      rw [def3_spec ha hb ha0 ha1.2 hb0, def3_spec ha hc ha0 ha1.2 hc0] at hgt
      exact (not_lt_of_le_r hb hc hbc.1 hgt).elim

/-! ## Euler's number `number_e` (`Th59`, `Def4`) -/

private theorem mkRealSeq {F : TarskiSet.{u} → TarskiSet.{u}}
    (hF : ∀ n, n ∈ NUMBERS.NAT → XREAL_0.isReal (F n)) :
    ∃ s, SEQ_1.isRealSequence s ∧ ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s n = F n :=
  SEQ_1.sch_ExRealSeq F hF

/-- `POWER:59` — the sequence `s.n = (1 + 1/(n+1)) to_power (n+1)` is convergent. -/
theorem th59 {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s)
    (happ : ∀ n, ORDINAL1.isNatural n →
      FUNCT_1.apply s n = toPower (FUNCT_3.one +ᶜ FUNCT_3.one /ᶜ (n +ᶜ FUNCT_3.one)) (n +ᶜ FUNCT_3.one)) :
    COMSEQ_2.isConvergent s := by
  -- Step 1: s is non-decreasing: s.(n+1) ≥ s.n
  have hnd : VALUED_0.isNonDecreasing s := by
    refine (SEQM_3.def8 hs).mpr fun n hn => ?_
    have hnN : ORDINAL1.isNatural n := (ORDINAL1.def12 n).mpr hn
    have hn1N : ORDINAL1.isNatural (n +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hnN one_isNatural
    have hn2N : ORDINAL1.isNatural ((n +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hn1N one_isNatural
    let m := n +ᶜ FUNCT_3.one
    let m1 := m +ᶜ FUNCT_3.one
    have hmR : XREAL_0.isReal m := nat_isReal hn1N
    have hm1R : XREAL_0.isReal m1 := nat_isReal hn2N
    have hm_ge1 : FUNCT_3.one ≤ᵉ m := XREAL_1.th31 (nat_isReal hnN) one_isReal (NAT_1.th2 hnN)
    have hm_pos : (∅ : TarskiSet.{u}) <ᵉ m := lt_of_lt_of_le_r zero_isReal one_isReal hmR zero_lt_one hm_ge1
    have hm1_gt1 : FUNCT_3.one <ᵉ m1 := lt_of_le_of_lt_r one_isReal hmR hm1R hm_ge1 (XREAL_1.th29 one_isReal hmR zero_lt_one)
    have hm1_pos : (∅ : TarskiSet.{u}) <ᵉ m1 := lt_trans_r zero_isReal one_isReal hm1R zero_lt_one hm1_gt1
    let a := FUNCT_3.one +ᶜ FUNCT_3.one /ᶜ m
    let b := FUNCT_3.one +ᶜ FUNCT_3.one /ᶜ m1
    have haR : XREAL_0.isReal a := XREAL_0.add_isReal one_isReal (XREAL_0.div_isReal one_isReal hmR)
    have hbR : XREAL_0.isReal b := XREAL_0.add_isReal one_isReal (XREAL_0.div_isReal one_isReal hm1R)
    have ha_pos : (∅ : TarskiSet.{u}) <ᵉ a :=
      lt_trans_r zero_isReal one_isReal haR zero_lt_one
        (XREAL_1.th29 (XREAL_0.div_isReal one_isReal hmR) one_isReal (XREAL_1.th139 one_isReal hmR zero_lt_one hm_pos))
    have hb_pos : (∅ : TarskiSet.{u}) <ᵉ b :=
      lt_trans_r zero_isReal one_isReal hbR zero_lt_one
        (XREAL_1.th29 (XREAL_0.div_isReal one_isReal hm1R) one_isReal (XREAL_1.th139 one_isReal hm1R zero_lt_one hm1_pos))
    have hsn : FUNCT_1.apply s n = toPower a m := happ n hnN
    have hsn1 : FUNCT_1.apply s (n +ᶜ FUNCT_3.one) = toPower b m1 := happ m hn1N
    rw [hsn, hsn1]
    -- Show b / a = 1 - 1 / (m1 * m1)
    have ha_eq : a = m1 /ᶜ m := one_add_div one_isReal hmR (Ne.symm hm_pos.2)
    have hb_eq : b = (m1 +ᶜ FUNCT_3.one) /ᶜ m1 := one_add_div one_isReal hm1R (Ne.symm hm1_pos.2)
    have hba : b /ᶜ a = FUNCT_3.one +ᶜ (-ᶜ (FUNCT_3.one /ᶜ (m1 *ᶜ m1))) := by
      rw [ha_eq, hb_eq, XCMPLX_1.th84 (rc (XREAL_0.add_isReal hm1R one_isReal)) (rc hm1R) (rc hm1R) (rc hmR)]
      have hnum : (m1 +ᶜ FUNCT_3.one) *ᶜ m = m1 *ᶜ m1 -ᶜ FUNCT_3.one := by
        have hm_eq : m = m1 -ᶜ FUNCT_3.one := (XCMPLX_1.th26 (rc hmR) (rc one_isReal))
        rw [hm_eq, XCMPLX_1.th40 (rc (XREAL_0.add_isReal hm1R one_isReal)) (rc hm1R) (rc one_isReal),
            mul_one_r (XREAL_0.add_isReal hm1R one_isReal),
            XCMPLX_0.mul_comm (rc (XREAL_0.add_isReal hm1R one_isReal)) (rc hm1R),
            XCMPLX_1.th8 (rc hm1R) (rc hm1R) (rc one_isReal),
            mul_one_r hm1R,
            XCMPLX_1.th36 (rc (XREAL_0.add_isReal (XREAL_0.mul_isReal hm1R hm1R) hm1R)) (rc hm1R) (rc one_isReal),
            (XCMPLX_1.th26 (rc (XREAL_0.mul_isReal hm1R hm1R)) (rc hm1R)).symm]
      rw [hnum, ← XCMPLX_0.def8,
          one_sub_div one_isReal (XREAL_0.mul_isReal hm1R hm1R) (Ne.symm (XREAL_1.th129 hm1R hm1R hm1_pos hm1_pos).2)]
    -- Apply Bernoulli to (b / a)^m1 = (1 + (-1/m1^2))^m1 ≥ 1 - 1/m1 = m/m1 = 1/a
    have hm1sq_gt1 : FUNCT_3.one <ᵉ m1 *ᶜ m1 := by
      have h2 := XREAL_1.th68 one_isReal hm1R hm1R hm1_pos hm1_gt1
      rw [one_mul_r hm1R] at h2
      exact lt_trans_r one_isReal hm1R (XREAL_0.mul_isReal hm1R hm1R) hm1_gt1 h2
    have hinv_lt1 : FUNCT_3.one /ᶜ (m1 *ᶜ m1) <ᵉ FUNCT_3.one := by
      have h := XREAL_1.th74 one_isReal (XREAL_0.mul_isReal hm1R hm1R) (XREAL_0.mul_isReal hm1R hm1R)
        (XREAL_1.th129 hm1R hm1R hm1_pos hm1_pos) hm1sq_gt1
      rwa [XCMPLX_1.th60 (rc (XREAL_0.mul_isReal hm1R hm1R)) (Ne.symm (XREAL_1.th129 hm1R hm1R hm1_pos hm1_pos).2)] at h
    have hx_gt_m1 : -ᶜ FUNCT_3.one <ᵉ -ᶜ (FUNCT_3.one /ᶜ (m1 *ᶜ m1)) :=
      neg_lt_neg_r (XREAL_0.div_isReal one_isReal (XREAL_0.mul_isReal hm1R hm1R)) one_isReal hinv_lt1
    have hbern := th49 (XREAL_0.neg_isReal (XREAL_0.div_isReal one_isReal (XREAL_0.mul_isReal hm1R hm1R))) hn2N hx_gt_m1
    rw [← hba, th31 hbR haR hm1R hb_pos ha_pos] at hbern
    have hsimp : FUNCT_3.one +ᶜ m1 *ᶜ (-ᶜ (FUNCT_3.one /ᶜ (m1 *ᶜ m1))) = FUNCT_3.one /ᶜ a := by
      have hcancel : m1 /ᶜ (m1 *ᶜ m1) = FUNCT_3.one /ᶜ m1 := by
        have h := XCMPLX_1.th91 (rc one_isReal) (rc hm1R) (rc hm1R) (Ne.symm hm1_pos.2)
        rw [one_mul_r hm1R] at h
        exact h.symm
      rw [neg_mul_right hm1R (XREAL_0.div_isReal one_isReal (XREAL_0.mul_isReal hm1R hm1R)),
          ← XCMPLX_0.def8,
          XCMPLX_1.th74 (rc hm1R) (rc one_isReal) (rc (XREAL_0.mul_isReal hm1R hm1R)),
          mul_one_r hm1R, hcancel, one_sub_div one_isReal hm1R (Ne.symm hm1_pos.2),
          ha_eq, XCMPLX_1.th57 (rc hm1R) (rc hmR)]
      congr 1
      exact (XCMPLX_1.th26 (rc hmR) (rc one_isReal)).symm
    rw [hsimp] at hbern
    -- So 1/a ≤ b^m1 / a^m1 = b^m1 / (a^m * a), multiply by a^m * a = a^m1 > 0
    have ham1_pos := th34 haR hm1R ha_pos
    have hmul := XREAL_1.th64 (XREAL_0.div_isReal one_isReal haR)
      (XREAL_0.div_isReal (toPower_isReal hbR) (toPower_isReal haR)) (toPower_isReal haR) hbern ham1_pos.1
    rw [XCMPLX_1.th87 (rc (toPower_isReal hbR)) (rc (toPower_isReal haR)) (Ne.symm ham1_pos.2)] at hmul
    have hlhs : (FUNCT_3.one /ᶜ a) *ᶜ toPower a m1 = toPower a m := by
      dsimp only [m1]
      rw [th27 haR hmR one_isReal ha_pos, th25 haR,
          XCMPLX_0.mul_comm (rc (toPower_isReal haR)) (rc haR),
          XCMPLX_1.th4 (rc (XREAL_0.div_isReal one_isReal haR)) (rc haR) (rc (toPower_isReal haR)),
          XCMPLX_1.th87 (rc one_isReal) (rc haR) (Ne.symm ha_pos.2),
          one_mul_r (toPower_isReal haR)]
    rwa [hlhs] at hmul
  -- Step 2: s is bounded above by 5 (since s.n ≤ s.(2n+1) ≤ 4 < 5)
  have hba : SEQ_2.isBoundedAbove s := by
    let four := XCMPLX_1.two *ᶜ XCMPLX_1.two
    let five := four +ᶜ FUNCT_3.one
    have hfourR : XREAL_0.isReal four := XREAL_0.mul_isReal two_isReal two_isReal
    have hfiveR : XREAL_0.isReal five := XREAL_0.add_isReal hfourR one_isReal
    refine (SEQ_2.def3 hs).mpr ⟨five, hfiveR, fun n hn => ?_⟩
    have hnN : ORDINAL1.isNatural n := (ORDINAL1.def12 n).mpr hn
    let k := n +ᶜ FUNCT_3.one
    have hkN : ORDINAL1.isNatural k := NAT_1.add_isNatural hnN one_isNatural
    have hkR : XREAL_0.isReal k := nat_isReal hkN
    have hk_pos : (∅ : TarskiSet.{u}) <ᵉ k :=
      lt_of_lt_of_le_r zero_isReal one_isReal hkR zero_lt_one (XREAL_1.th31 (nat_isReal hnN) one_isReal (NAT_1.th2 hnN))
    let idx := n +ᶜ k
    have hidxN : ORDINAL1.isNatural idx := NAT_1.add_isNatural hnN hkN
    have hidx_mem : idx ∈ NUMBERS.NAT := (ORDINAL1.def12 idx).mp hidxN
    have hn_le_idx : n ≤ᵉ idx := by
      dsimp only [idx]
      have h := XREAL_1.th31 hkR (nat_isReal hnN) hk_pos.1
      rwa [XCMPLX_0.add_comm (rc hkR) (rc (nat_isReal hnN))] at h
    have hs_le : FUNCT_1.apply s n ≤ᵉ FUNCT_1.apply s idx :=
      (SEQM_3.th6 hs).mp hnd n idx hn hidx_mem hn_le_idx
    -- Show idx + 1 = 2 * k
    have hidx1 : idx +ᶜ FUNCT_3.one = XCMPLX_1.two *ᶜ k := by
      dsimp only [idx, k]
      rw [two_eq_one_add_one, XCMPLX_0.mul_comm (rc (XREAL_0.add_isReal one_isReal one_isReal)) (rc hkR),
          XCMPLX_1.th8 (rc hkR) (rc one_isReal) (rc one_isReal), mul_one_r hkR]
      rw [← XCMPLX_1.th1 (rc (nat_isReal hnN)) (rc hkR) (rc one_isReal),
          XCMPLX_0.add_comm (rc hkR) (rc one_isReal),
          XCMPLX_1.th1 (rc (nat_isReal hnN)) (rc one_isReal) (rc hkR)]
    let u := FUNCT_3.one +ᶜ FUNCT_3.one /ᶜ (XCMPLX_1.two *ᶜ k)
    have h2kR : XREAL_0.isReal (XCMPLX_1.two *ᶜ k) := XREAL_0.mul_isReal two_isReal hkR
    have h2k_pos : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two *ᶜ k := XREAL_1.th129 two_isReal hkR zero_lt_two hk_pos
    have huR : XREAL_0.isReal u := XREAL_0.add_isReal one_isReal (XREAL_0.div_isReal one_isReal h2kR)
    have hu_pos : (∅ : TarskiSet.{u}) <ᵉ u :=
      lt_trans_r zero_isReal one_isReal huR zero_lt_one
        (XREAL_1.th29 (XREAL_0.div_isReal one_isReal h2kR) one_isReal (XREAL_1.th139 one_isReal h2kR zero_lt_one h2k_pos))
    -- s.idx = u^(2k) = (u^k)^2
    have hsidx_eq : FUNCT_1.apply s idx = SQUARE_1.sq (toPower u k) := by
      rw [happ idx hidxN, hidx1]
      show toPower u (XCMPLX_1.two *ᶜ k) = SQUARE_1.sq (toPower u k)
      rw [XCMPLX_0.mul_comm (rc two_isReal) (rc hkR),
          ← th33 huR hkR two_isReal hu_pos, th46 (toPower_isReal huR)]
    -- Show u^k ≤ 2 via (1/u)^k = (1 - 1/(2k+1))^k ≥ 1 - k/(2k+1) > 1/2
    let d := XCMPLX_1.two *ᶜ k +ᶜ FUNCT_3.one
    have hdR : XREAL_0.isReal d := XREAL_0.add_isReal h2kR one_isReal
    have hd_gt1 : FUNCT_3.one <ᵉ d := by
      dsimp only [d]; rw [XCMPLX_0.add_comm (rc h2kR) (rc one_isReal)]
      exact XREAL_1.th29 h2kR one_isReal h2k_pos
    have hd_pos : (∅ : TarskiSet.{u}) <ᵉ d := lt_trans_r zero_isReal one_isReal hdR zero_lt_one hd_gt1
    have hinv_u : FUNCT_3.one /ᶜ u = FUNCT_3.one +ᶜ (-ᶜ (FUNCT_3.one /ᶜ d)) := by
      have hu_eq : u = d /ᶜ (XCMPLX_1.two *ᶜ k) := one_add_div one_isReal h2kR (Ne.symm h2k_pos.2)
      rw [hu_eq, XCMPLX_1.th57 (rc hdR) (rc h2kR), ← XCMPLX_0.def8,
          one_sub_div one_isReal hdR (Ne.symm hd_pos.2)]
      congr 1
      exact (XCMPLX_1.th26 (rc h2kR) (rc one_isReal))
    have h1d_lt1 : FUNCT_3.one /ᶜ d <ᵉ FUNCT_3.one := by
      have h := XREAL_1.th74 one_isReal hdR hdR hd_pos hd_gt1
      rwa [XCMPLX_1.th60 (rc hdR) (Ne.symm hd_pos.2)] at h
    have hx_gt : -ᶜ FUNCT_3.one <ᵉ -ᶜ (FUNCT_3.one /ᶜ d) :=
      neg_lt_neg_r (XREAL_0.div_isReal one_isReal hdR) one_isReal h1d_lt1
    have hbern := th49 (XREAL_0.neg_isReal (XREAL_0.div_isReal one_isReal hdR)) hkN hx_gt
    rw [← hinv_u, th32 huR hkR hu_pos, th28 huR hkR hu_pos] at hbern
    have hge_half : FUNCT_3.one /ᶜ XCMPLX_1.two ≤ᵉ FUNCT_3.one +ᶜ k *ᶜ (-ᶜ (FUNCT_3.one /ᶜ d)) := by
      rw [neg_mul_right hkR (XREAL_0.div_isReal one_isReal hdR), ← XCMPLX_0.def8,
          XCMPLX_1.th74 (rc hkR) (rc one_isReal) (rc hdR), mul_one_r hkR,
          one_sub_div hkR hdR (Ne.symm hd_pos.2)]
      -- Need 1/2 ≤ (d - k) / d = (k + 1) / (2k + 1), i.e., d ≤ 2*(d - k) = 2k + 2
      have hdk : d -ᶜ k = k +ᶜ FUNCT_3.one := by
        dsimp only [d]
        rw [two_eq_one_add_one, XCMPLX_0.mul_comm (rc (XREAL_0.add_isReal one_isReal one_isReal)) (rc hkR),
            XCMPLX_1.th8 (rc hkR) (rc one_isReal) (rc one_isReal), mul_one_r hkR,
            ← XCMPLX_1.th1 (rc hkR) (rc hkR) (rc one_isReal),
            XCMPLX_0.add_comm (rc hkR) (rc (XREAL_0.add_isReal hkR one_isReal)),
            (XCMPLX_1.th26 (rc (XREAL_0.add_isReal hkR one_isReal)) (rc hkR)).symm]
      rw [hdk]
      have hle_num : d ≤ᵉ XCMPLX_1.two *ᶜ (k +ᶜ FUNCT_3.one) := by
        dsimp only [d]
        rw [XCMPLX_1.th8 (rc two_isReal) (rc hkR) (rc one_isReal), mul_one_r two_isReal]
        have h12 : FUNCT_3.one ≤ᵉ XCMPLX_1.two := by
          rw [two_eq_one_add_one]
          exact (XREAL_1.th29 one_isReal one_isReal zero_lt_one).1
        have h := (XREAL_1.th6 one_isReal two_isReal h2kR).mp h12
        rwa [XCMPLX_0.add_comm (rc one_isReal) (rc h2kR),
             XCMPLX_0.add_comm (rc two_isReal) (rc h2kR)] at h
      have hdiv1 := XREAL_1.th72 (XREAL_0.mul_isReal two_isReal (XREAL_0.add_isReal hkR one_isReal)) hdR
        (XREAL_0.mul_isReal two_isReal hdR) (XREAL_1.th129 two_isReal hdR zero_lt_two hd_pos).1 hle_num
      have hl : d /ᶜ (XCMPLX_1.two *ᶜ d) = FUNCT_3.one /ᶜ XCMPLX_1.two := by
        have h := XCMPLX_1.th91 (rc one_isReal) (rc two_isReal) (rc hdR) (Ne.symm hd_pos.2)
        rw [one_mul_r hdR] at h
        exact h.symm
      have hr : (XCMPLX_1.two *ᶜ (k +ᶜ FUNCT_3.one)) /ᶜ (XCMPLX_1.two *ᶜ d) = (k +ᶜ FUNCT_3.one) /ᶜ d := by
        have h := XCMPLX_1.th91 (rc (XREAL_0.add_isReal hkR one_isReal)) (rc hdR) (rc two_isReal) (Ne.symm zero_lt_two.2)
        rw [XCMPLX_0.mul_comm (rc (XREAL_0.add_isReal hkR one_isReal)) (rc two_isReal),
            XCMPLX_0.mul_comm (rc hdR) (rc two_isReal)] at h
        exact h.symm
      rwa [hl, hr] at hdiv1
    have hinv_ge_half : FUNCT_3.one /ᶜ XCMPLX_1.two ≤ᵉ FUNCT_3.one /ᶜ toPower u k :=
      le_trans_r (XREAL_0.div_isReal one_isReal two_isReal)
        (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal hkR (XREAL_0.neg_isReal (XREAL_0.div_isReal one_isReal hdR))))
        (XREAL_0.div_isReal one_isReal (toPower_isReal huR)) hge_half hbern
    have huk_pos := th34 huR hkR hu_pos
    have huk_le2 : toPower u k ≤ᵉ XCMPLX_1.two := by
      have h1 := XREAL_1.th64 (XREAL_0.div_isReal one_isReal two_isReal)
        (XREAL_0.div_isReal one_isReal (toPower_isReal huR)) (toPower_isReal huR) hinv_ge_half huk_pos.1
      rw [XCMPLX_1.th87 (rc one_isReal) (rc (toPower_isReal huR)) (Ne.symm huk_pos.2)] at h1
      have h2 := XREAL_1.th64 (XREAL_0.mul_isReal (XREAL_0.div_isReal one_isReal two_isReal) (toPower_isReal huR))
        one_isReal two_isReal h1 zero_lt_two.1
      rwa [one_mul_r two_isReal,
           XCMPLX_0.mul_comm (rc (XREAL_0.div_isReal one_isReal two_isReal)) (rc (toPower_isReal huR)),
           ← XCMPLX_1.th4 (rc (toPower_isReal huR)) (rc (XREAL_0.div_isReal one_isReal two_isReal)) (rc two_isReal),
           XCMPLX_1.th87 (rc one_isReal) (rc two_isReal) (Ne.symm zero_lt_two.2),
           mul_one_r (toPower_isReal huR)] at h2
    have hsq_le4 : SQUARE_1.sq (toPower u k) ≤ᵉ four := by
      rw [SQUARE_1.def1]
      exact XREAL_1.th66 (toPower_isReal huR) two_isReal (toPower_isReal huR) two_isReal
        huk_pos.1 huk_le2 huk_pos.1 huk_le2
    have hsn_le4 : FUNCT_1.apply s n ≤ᵉ four :=
      le_trans_r (SEQ_1.isRealSequence_apply_isReal hs) (SEQ_1.isRealSequence_apply_isReal hs) hfourR
        hs_le (hsidx_eq ▸ hsq_le4)
    exact lt_of_le_of_lt_r (SEQ_1.isRealSequence_apply_isReal hs) hfourR hfiveR hsn_le4
      (XREAL_1.th29 one_isReal hfourR zero_lt_one)
  exact SEQ_4.nondec_boundedAbove_convergent hs hnd hba

theorem eulerSeq_exists :
    ∃ s, SEQ_1.isRealSequence s ∧ ∀ n, ORDINAL1.isNatural n →
      FUNCT_1.apply s n = toPower (FUNCT_3.one +ᶜ FUNCT_3.one /ᶜ (n +ᶜ FUNCT_3.one)) (n +ᶜ FUNCT_3.one) := by
  obtain ⟨s, hs, happ⟩ := mkRealSeq
    (F := fun n => toPower (FUNCT_3.one +ᶜ FUNCT_3.one /ᶜ (n +ᶜ FUNCT_3.one)) (n +ᶜ FUNCT_3.one))
    (fun n hn => toPower_isReal (XREAL_0.add_isReal one_isReal
      (XREAL_0.div_isReal one_isReal (XREAL_0.add_isReal (nat_isReal ((ORDINAL1.def12 n).mpr hn)) one_isReal))))
  exact ⟨s, hs, fun n hn => happ n ((ORDINAL1.def12 n).mp hn)⟩

/-- `POWER:def 4` (`Def4`) — Euler's number `number_e = lim_{n→∞} (1 + 1/(n+1))^(n+1)`. -/
noncomputable def number_e : TarskiSet.{u} :=
  SEQ_2.lim (Classical.choose eulerSeq_exists)

/-- Redefinition: `number_e` is real. -/
theorem number_e_isReal : XREAL_0.isReal (number_e : TarskiSet.{u}) := by
  unfold number_e
  have hspec := Classical.choose_spec (eulerSeq_exists.{u})
  exact SEQ_2.lim_isReal hspec.1 (th59 hspec.1 hspec.2)

/-- Specification `POWER:def 4`: for every sequence `s.n = (1 + 1/(n+1))^(n+1)`, `number_e = lim s`. -/
theorem def4 {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s)
    (happ : ∀ n, ORDINAL1.isNatural n →
      FUNCT_1.apply s n = toPower (FUNCT_3.one +ᶜ FUNCT_3.one /ᶜ (n +ᶜ FUNCT_3.one)) (n +ᶜ FUNCT_3.one)) :
    number_e = SEQ_2.lim s := by
  unfold number_e
  have hspec := Classical.choose_spec (eulerSeq_exists.{u})
  have hRne : (NUMBERS.REAL : TarskiSet.{u}) ≠ ∅ :=
    fun h => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ (XREAL_0.def1 (∅ : TarskiSet.{u})).mp zero_isReal)
  have hdom1 : RELAT_1.dom (Classical.choose (eulerSeq_exists.{u})) = NUMBERS.NAT := hspec.1.2.1 hRne
  have hdom2 : RELAT_1.dom s = NUMBERS.NAT := hs.2.1 hRne
  have heq : Classical.choose (eulerSeq_exists.{u}) = s := by
    refine FUNCT_1.th2 hspec.1.1.1 hs.1.1 (hdom1.trans hdom2.symm) fun n hn => ?_
    have hn_nat : n ∈ NUMBERS.NAT := hdom1 ▸ hn
    have hnN : ORDINAL1.isNatural n := (ORDINAL1.def12 n).mpr hn_nat
    rw [hspec.2 n hnN, happ n hnN]
  rw [heq]

/-! ## Concrete powers of 2 (`Th60`–`Th64`) -/

/-- `POWER:60` (`Th60`) — `2 to_power 2 = 4`. -/
theorem th60 : toPower (XCMPLX_1.two : TarskiSet.{u}) XCMPLX_1.two = XCMPLX_1.two *ᶜ XCMPLX_1.two := by
  rw [th46 two_isReal, SQUARE_1.def1]

/-- `POWER:61` (`Th61`) — `2 to_power 3 = 8`. -/
theorem th61 :
    toPower (XCMPLX_1.two : TarskiSet.{u}) (XCMPLX_1.two +ᶜ FUNCT_3.one) =
      (XCMPLX_1.two *ᶜ XCMPLX_1.two) *ᶜ XCMPLX_1.two := by
  rw [th27 two_isReal two_isReal one_isReal zero_lt_two, th60, th25 two_isReal]

/-- `POWER:62` — `2 to_power 4 = 16`. -/
theorem th62 :
    toPower (XCMPLX_1.two : TarskiSet.{u}) (XCMPLX_1.two +ᶜ XCMPLX_1.two) =
      (XCMPLX_1.two *ᶜ XCMPLX_1.two) *ᶜ (XCMPLX_1.two *ᶜ XCMPLX_1.two) := by
  rw [th27 two_isReal two_isReal two_isReal zero_lt_two, th60]

/-- `POWER:63` — `2 to_power 5 = 32`. -/
theorem th63 :
    toPower (XCMPLX_1.two : TarskiSet.{u}) ((XCMPLX_1.two +ᶜ FUNCT_3.one) +ᶜ XCMPLX_1.two) =
      ((XCMPLX_1.two *ᶜ XCMPLX_1.two) *ᶜ XCMPLX_1.two) *ᶜ (XCMPLX_1.two *ᶜ XCMPLX_1.two) := by
  rw [th27 two_isReal (XREAL_0.add_isReal two_isReal one_isReal) two_isReal zero_lt_two, th61, th60]

/-- `POWER:64` — `2 to_power 6 = 64`. -/
theorem th64 :
    toPower (XCMPLX_1.two : TarskiSet.{u}) ((XCMPLX_1.two +ᶜ FUNCT_3.one) +ᶜ (XCMPLX_1.two +ᶜ FUNCT_3.one)) =
      ((XCMPLX_1.two *ᶜ XCMPLX_1.two) *ᶜ XCMPLX_1.two) *ᶜ ((XCMPLX_1.two *ᶜ XCMPLX_1.two) *ᶜ XCMPLX_1.two) := by
  rw [th27 two_isReal (XREAL_0.add_isReal two_isReal one_isReal)
        (XREAL_0.add_isReal two_isReal one_isReal) zero_lt_two, th61]

end POWER
