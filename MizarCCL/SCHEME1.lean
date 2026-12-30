module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.NAT_D
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.VALUED_0
public import MizarCCL.SEQ_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.ARYTM_0
public import MizarCCL.FUNCT_3

/-!
# SCHEME1 — Schemes of Existence of some Types of Functions

Faithful translation of `vendor/mml/scheme1.miz` (index 110) by Jarosław Kotowicz.

- 4 theorems (`th1`–`th4`, 0 canceled)
- 0 definitions, 0 redefinitions, 0 registrations
- 22 schemes (`sch1_ExRealSubseq`–`sch22_FuncExCD3`)
-/

@[expose] public section

namespace SCHEME1

open Classical

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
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

private theorem three_isNatural : ORDINAL1.isNatural (XCMPLX_1.two +ᶜ FUNCT_3.one : TarskiSet.{u}) :=
  NAT_1.add_isNatural two_isNatural one_isNatural

private theorem four_isNatural : ORDINAL1.isNatural ((XCMPLX_1.two +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one : TarskiSet.{u}) :=
  NAT_1.add_isNatural three_isNatural one_isNatural

private theorem five_isNatural : ORDINAL1.isNatural (((XCMPLX_1.two +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one : TarskiSet.{u}) :=
  NAT_1.add_isNatural four_isNatural one_isNatural

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  (XREAL_0.def1 n).mpr (NUMBERS.NAT_sub_REAL n ((ORDINAL1.def12 n).mp hn))

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := nat_isReal zero_isNatural
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := nat_isReal one_isNatural
private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) := nat_isReal two_isNatural
private theorem three_isReal : XREAL_0.isReal (XCMPLX_1.two +ᶜ FUNCT_3.one : TarskiSet.{u}) := nat_isReal three_isNatural
private theorem four_isReal : XREAL_0.isReal ((XCMPLX_1.two +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one : TarskiSet.{u}) := nat_isReal four_isNatural
private theorem five_isReal : XREAL_0.isReal (((XCMPLX_1.two +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one : TarskiSet.{u}) := nat_isReal five_isNatural

private theorem re {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XXREAL_0.isExtReal a :=
  XXREAL_0.real_isExtReal ha

private theorem rc {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XCMPLX_0.isComplex a :=
  XREAL_0.real_isComplex ha

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one := by
  refine ⟨NAT_1.th2 one_isNatural, fun h0 => ?_⟩
  have hmem : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
  exact (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h0.symm ▸ hmem)

private theorem le_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (re ha) (re hb) (re hc) h1 h2

private theorem le_antisymm_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (re ha) (re hb) h1 h2

private theorem lt_of_lt_of_le_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc h1.1 h2, fun hac => h1.2 (le_antisymm_r ha hb h1.1 (hac ▸ h2))⟩

private theorem lt_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a <ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  lt_of_lt_of_le_r ha hb hc h1 h2.1

private theorem lt_succ_nat {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    k <ᵉ k +ᶜ FUNCT_3.one :=
  XREAL_1.th29 one_isReal (nat_isReal hk) zero_lt_one

private theorem add_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ ∅ = a := by
  rw [XCMPLX_0.add_real ha zero_isReal]
  exact ARYTM_0.th11 ((XREAL_0.def1 a).mp ha) ((XREAL_0.def1 _).mp zero_isReal) rfl

private theorem one_lt_two : (FUNCT_3.one : TarskiSet.{u}) <ᵉ XCMPLX_1.two :=
  two_eq_one_add_one.symm ▸ lt_succ_nat one_isNatural

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two :=
  lt_trans_r zero_isReal one_isReal two_isReal zero_lt_one one_lt_two

private theorem two_lt_three : (XCMPLX_1.two : TarskiSet.{u}) <ᵉ XCMPLX_1.two +ᶜ FUNCT_3.one :=
  lt_succ_nat two_isNatural

private theorem three_lt_four : (XCMPLX_1.two +ᶜ FUNCT_3.one : TarskiSet.{u}) <ᵉ (XCMPLX_1.two +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one :=
  lt_succ_nat three_isNatural

private theorem four_lt_five : ((XCMPLX_1.two +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one : TarskiSet.{u}) <ᵉ ((XCMPLX_1.two +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one :=
  lt_succ_nat four_isNatural

private theorem zero_lt_three : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two +ᶜ FUNCT_3.one :=
  lt_trans_r zero_isReal two_isReal three_isReal zero_lt_two two_lt_three

private theorem zero_lt_four : (∅ : TarskiSet.{u}) <ᵉ (XCMPLX_1.two +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one :=
  lt_trans_r zero_isReal three_isReal four_isReal zero_lt_three three_lt_four

private theorem zero_lt_five : (∅ : TarskiSet.{u}) <ᵉ ((XCMPLX_1.two +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one :=
  lt_trans_r zero_isReal four_isReal five_isReal zero_lt_four four_lt_five

private theorem mk_isPartFunc {f X Y : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hdom : RELAT_1.dom f ⊆ X) (hrng : RELAT_1.rng f ⊆ Y) :
    PARTFUN1.isPartFunc f X Y := by
  refine ⟨hf, fun z hz => ?_⟩
  obtain ⟨a, b, rfl⟩ := hf.1 z hz
  exact ZFMISC_1.th87.mpr ⟨hdom a ((RELAT_1.dom_iff f a).mpr ⟨b, hz⟩),
                           hrng b ((RELAT_1.rng_iff f b).mpr ⟨a, hz⟩)⟩

private theorem mk_isFunctionOf {f X Y : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hdom : RELAT_1.dom f = X) (hrng : RELAT_1.rng f ⊆ Y) :
    FUNCT_2.isFunctionOf f X Y := by
  refine ⟨mk_isPartFunc hf (fun _ h => hdom ▸ h) hrng, fun _ => hdom, fun hY => ?_⟩
  apply TARSKI.th1; intro z; constructor
  · intro hz; obtain ⟨a, b, rfl⟩ := hf.1 z hz
    exact ((XBOOLE_0.empty_iff b).mp (hY ▸ hrng b ((RELAT_1.rng_iff f b).mpr ⟨a, hz⟩))).elim
  · intro hz; exact ((XBOOLE_0.empty_iff z).mp hz).elim

private theorem nat_le_cases {k m : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hm : ORDINAL1.isNatural m)
    (hle : k ≤ᵉ m +ᶜ FUNCT_3.one) : k ≤ᵉ m ∨ k = m +ᶜ FUNCT_3.one :=
  NAT_1.th8 hk hm hle

private theorem nat_lt_succ_le {k m : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hm : ORDINAL1.isNatural m)
    (hlt : k <ᵉ m +ᶜ FUNCT_3.one) : k ≤ᵉ m :=
  (NAT_1.th13 hk hm).mp hlt

private theorem nat_le_zero_eq {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k)
    (hle : k ≤ᵉ ∅) : k = ∅ :=
  le_antisymm_r (nat_isReal hk) zero_isReal hle (NAT_1.th2 hk)

private theorem div_mod_residue {d n r : TarskiSet.{u}}
    (hd : ORDINAL1.isNatural d) (hn : ORDINAL1.isNatural n) (hr : ORDINAL1.isNatural r)
    (hd0 : (∅ : TarskiSet.{u}) <ᵉ d) (hrd : r <ᵉ d) :
    INT_1.intMod (d *ᶜ n +ᶜ r) d = r ∧ INT_1.intDiv (d *ᶜ n +ᶜ r) d = n := by
  have hdn := NAT_1.mul_isNatural hd hn
  have hmod0 : INT_1.intMod (d *ᶜ n) d = ∅ := NAT_D.th13 hd hn
  refine ⟨NAT_D.th16 hdn hr hd hd0.2.symm hmod0 hrd, ?_⟩
  rw [NAT_D.th19 hdn hr hd hmod0, NAT_D.th18 hd hn hd0.2.symm, NAT_D.th27 hr hd hrd, add_zero_r (nat_isReal hn)]

/-! ## Modular residue theorems (Th1-Th4) -/

/-- SCHEME1:1 — Every natural number has the form 2 * m or 2 * m + 1. -/
theorem th1 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ∃ m, ORDINAL1.isNatural m ∧ (n = XCMPLX_1.two *ᶜ m ∨ n = XCMPLX_1.two *ᶜ m +ᶜ FUNCT_3.one) := by
  refine ⟨INT_1.intDiv n XCMPLX_1.two, (ORDINAL1.def12 _).mpr (NAT_D.intDiv_mem_NAT hn two_isNatural), ?_⟩
  have hdiv := NAT_D.th2 two_isNatural hn zero_lt_two
  rcases NAT_D.th12 hn with h0 | h1
  · left; rw [h0, add_zero_r (nat_isReal (NAT_1.mul_isNatural two_isNatural ((ORDINAL1.def12 _).mpr (NAT_D.intDiv_mem_NAT hn two_isNatural))))] at hdiv; exact hdiv
  · right; rw [h1] at hdiv; exact hdiv

/-- SCHEME1:2 (Th2) — Every natural number has the form 3 * m + r for r in {0, 1, 2}. -/
theorem th2 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    let three := XCMPLX_1.two +ᶜ FUNCT_3.one
    ∃ m, ORDINAL1.isNatural m ∧
      (n = three *ᶜ m ∨ n = three *ᶜ m +ᶜ FUNCT_3.one ∨ n = three *ᶜ m +ᶜ XCMPLX_1.two) := by
  intro three
  have hmN : ORDINAL1.isNatural (INT_1.intDiv n three) := (ORDINAL1.def12 _).mpr (NAT_D.intDiv_mem_NAT hn three_isNatural)
  have hwN : ORDINAL1.isNatural (INT_1.intMod n three) := (ORDINAL1.def12 _).mpr (NAT_D.intMod_mem_NAT hn three_isNatural)
  have hdiv := NAT_D.th2 three_isNatural hn zero_lt_three
  have hw_le2 : INT_1.intMod n three ≤ᵉ XCMPLX_1.two := nat_lt_succ_le hwN two_isNatural (NAT_D.th1 three_isNatural hn zero_lt_three)
  refine ⟨INT_1.intDiv n three, hmN, ?_⟩
  rcases nat_le_cases hwN one_isNatural (two_eq_one_add_one ▸ hw_le2) with hw_le1 | hw2
  · rcases nat_le_cases hwN zero_isNatural (by rwa [XCMPLX_0.add_comm (rc zero_isReal) (rc one_isReal), add_zero_r one_isReal]) with hw0 | hw1
    · left; rw [nat_le_zero_eq hwN hw0, add_zero_r (nat_isReal (NAT_1.mul_isNatural three_isNatural hmN))] at hdiv; exact hdiv
    · right; left; rw [XCMPLX_0.add_comm (rc zero_isReal) (rc one_isReal), add_zero_r one_isReal] at hw1; rw [hw1] at hdiv; exact hdiv
  · right; right; rw [← two_eq_one_add_one] at hw2; rw [hw2] at hdiv; exact hdiv

/-- SCHEME1:3 (Th3) — Every natural number has the form 4 * m + r for r in {0, 1, 2, 3}. -/
theorem th3 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    let three := XCMPLX_1.two +ᶜ FUNCT_3.one
    let four := three +ᶜ FUNCT_3.one
    ∃ m, ORDINAL1.isNatural m ∧
      (n = four *ᶜ m ∨ n = four *ᶜ m +ᶜ FUNCT_3.one ∨ n = four *ᶜ m +ᶜ XCMPLX_1.two ∨ n = four *ᶜ m +ᶜ three) := by
  intro three four
  have hmN : ORDINAL1.isNatural (INT_1.intDiv n four) := (ORDINAL1.def12 _).mpr (NAT_D.intDiv_mem_NAT hn four_isNatural)
  have hwN : ORDINAL1.isNatural (INT_1.intMod n four) := (ORDINAL1.def12 _).mpr (NAT_D.intMod_mem_NAT hn four_isNatural)
  have hdiv := NAT_D.th2 four_isNatural hn zero_lt_four
  have hw_le3 : INT_1.intMod n four ≤ᵉ three := nat_lt_succ_le hwN three_isNatural (NAT_D.th1 four_isNatural hn zero_lt_four)
  refine ⟨INT_1.intDiv n four, hmN, ?_⟩
  rcases nat_le_cases hwN two_isNatural hw_le3 with hw_le2 | hw3
  · rcases nat_le_cases hwN one_isNatural (two_eq_one_add_one ▸ hw_le2) with hw_le1 | hw2
    · rcases nat_le_cases hwN zero_isNatural (by rwa [XCMPLX_0.add_comm (rc zero_isReal) (rc one_isReal), add_zero_r one_isReal]) with hw0 | hw1
      · left; rw [nat_le_zero_eq hwN hw0, add_zero_r (nat_isReal (NAT_1.mul_isNatural four_isNatural hmN))] at hdiv; exact hdiv
      · right; left; rw [XCMPLX_0.add_comm (rc zero_isReal) (rc one_isReal), add_zero_r one_isReal] at hw1; rw [hw1] at hdiv; exact hdiv
    · right; right; left; rw [← two_eq_one_add_one] at hw2; rw [hw2] at hdiv; exact hdiv
  · right; right; right; rw [hw3] at hdiv; exact hdiv

/-- SCHEME1:4 (Th4) — Every natural number has the form 5 * m + r for r in {0, 1, 2, 3, 4}. -/
theorem th4 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    let three := XCMPLX_1.two +ᶜ FUNCT_3.one
    let four := three +ᶜ FUNCT_3.one
    let five := four +ᶜ FUNCT_3.one
    ∃ m, ORDINAL1.isNatural m ∧
      (n = five *ᶜ m ∨ n = five *ᶜ m +ᶜ FUNCT_3.one ∨ n = five *ᶜ m +ᶜ XCMPLX_1.two ∨ n = five *ᶜ m +ᶜ three ∨ n = five *ᶜ m +ᶜ four) := by
  intro three four five
  have hmN : ORDINAL1.isNatural (INT_1.intDiv n five) := (ORDINAL1.def12 _).mpr (NAT_D.intDiv_mem_NAT hn five_isNatural)
  have hwN : ORDINAL1.isNatural (INT_1.intMod n five) := (ORDINAL1.def12 _).mpr (NAT_D.intMod_mem_NAT hn five_isNatural)
  have hdiv := NAT_D.th2 five_isNatural hn zero_lt_five
  have hw_le4 : INT_1.intMod n five ≤ᵉ four := nat_lt_succ_le hwN four_isNatural (NAT_D.th1 five_isNatural hn zero_lt_five)
  refine ⟨INT_1.intDiv n five, hmN, ?_⟩
  rcases nat_le_cases hwN three_isNatural hw_le4 with hw_le3 | hw4
  · rcases nat_le_cases hwN two_isNatural hw_le3 with hw_le2 | hw3
    · rcases nat_le_cases hwN one_isNatural (two_eq_one_add_one ▸ hw_le2) with hw_le1 | hw2
      · rcases nat_le_cases hwN zero_isNatural (by rwa [XCMPLX_0.add_comm (rc zero_isReal) (rc one_isReal), add_zero_r one_isReal]) with hw0 | hw1
        · left; rw [nat_le_zero_eq hwN hw0, add_zero_r (nat_isReal (NAT_1.mul_isNatural five_isNatural hmN))] at hdiv; exact hdiv
        · right; left; rw [XCMPLX_0.add_comm (rc zero_isReal) (rc one_isReal), add_zero_r one_isReal] at hw1; rw [hw1] at hdiv; exact hdiv
      · right; right; left; rw [← two_eq_one_add_one] at hw2; rw [hw2] at hdiv; exact hdiv
    · right; right; right; left; rw [hw3] at hdiv; exact hdiv
  · right; right; right; right; rw [hw4] at hdiv; exact hdiv

/-! ## Subsequence and interleaved real-sequence schemes (Sch1-Sch5) -/

/-- SCHEME1:sch 1 (ExRealSubseq) — Existence of a subsequence picking out all terms satisfying P. -/
theorem sch1_ExRealSubseq {s : TarskiSet.{u}} {P : TarskiSet.{u} → Prop}
    (hs : SEQ_1.isRealSequence s)
    (hinf : ∀ n, ORDINAL1.isNatural n → ∃ m, ORDINAL1.isNatural m ∧ n ≤ᵉ m ∧ P (FUNCT_1.apply s m)) :
    ∃ q, SEQ_1.isRealSequence q ∧ VALUED_0.isSubsequence s q ∧
      (∀ n, ORDINAL1.isNatural n → P (FUNCT_1.apply q n)) ∧
      (∀ n, ORDINAL1.isNatural n → (∀ r, XREAL_0.isReal r → r = FUNCT_1.apply s n → P r) →
        ∃ m, ORDINAL1.isNatural m ∧ FUNCT_1.apply s n = FUNCT_1.apply q m) := by
  have hRne : (NUMBERS.REAL : TarskiSet.{u}) ≠ ∅ := fun h0 =>
    (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h0 ▸ NUMBERS.NAT_sub_REAL ∅ NUMBERS.zero_mem_NAT)
  have hs_dom : RELAT_1.dom s = NUMBERS.NAT := hs.2.1 hRne
  let minNext (a : TarskiSet.{u}) : TarskiSet.{u} :=
    if ha : ORDINAL1.isNatural a then
      Classical.choose (NAT_1.sch_Min (fun m => a ≤ᵉ m ∧ P (FUNCT_1.apply s m)) (hinf a ha))
    else ∅
  have hminNext : ∀ a, ORDINAL1.isNatural a →
      ORDINAL1.isNatural (minNext a) ∧ a ≤ᵉ minNext a ∧ P (FUNCT_1.apply s (minNext a)) ∧
      ∀ k, ORDINAL1.isNatural k → a ≤ᵉ k → P (FUNCT_1.apply s k) → minNext a ≤ᵉ k := fun a ha => by
    have hspec := Classical.choose_spec (NAT_1.sch_Min (fun m => a ≤ᵉ m ∧ P (FUNCT_1.apply s m)) (hinf a ha))
    have hdef : minNext a = Classical.choose (NAT_1.sch_Min (fun m => a ≤ᵉ m ∧ P (FUNCT_1.apply s m)) (hinf a ha)) :=
      dite_eq_left ha
    rw [hdef]
    exact ⟨hspec.1, hspec.2.1.1, hspec.2.1.2, fun k hk hak hPk => hspec.2.2 k hk ⟨hak, hPk⟩⟩
  obtain ⟨N, hNf, hNdom, hN0, hNstep⟩ :=
    NAT_1.sch_LambdaRecEx (minNext ∅) (fun _ v => minNext (v +ᶜ FUNCT_3.one))
  have hN_prop : ∀ k, ORDINAL1.isNatural k →
      ORDINAL1.isNatural (FUNCT_1.apply N k) ∧ P (FUNCT_1.apply s (FUNCT_1.apply N k)) ∧ k ≤ᵉ FUNCT_1.apply N k := by
    refine NAT_1.sch_NatInd (fun k => ORDINAL1.isNatural (FUNCT_1.apply N k) ∧ P (FUNCT_1.apply s (FUNCT_1.apply N k)) ∧ k ≤ᵉ FUNCT_1.apply N k) ?_ ?_
    · rw [hN0]; have ⟨h1, h2, h3, _⟩ := hminNext ∅ zero_isNatural; exact ⟨h1, h3, h2⟩
    · intro k hk ⟨hNkN, _, hk_le⟩
      rw [hNstep k hk]
      have hNk1 := NAT_1.add_isNatural hNkN one_isNatural
      have ⟨h1, h2, h3, _⟩ := hminNext _ hNk1
      refine ⟨h1, h3, le_trans_r (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) (nat_isReal hNk1) (nat_isReal h1) ?_ h2⟩
      exact XREAL_1.th7 (nat_isReal hk) (nat_isReal hNkN) one_isReal one_isReal hk_le (XXREAL_0.le_refl (re one_isReal))
  have hN_succ_lt : ∀ k, ORDINAL1.isNatural k → FUNCT_1.apply N k <ᵉ FUNCT_1.apply N (k +ᶜ FUNCT_3.one) := fun k hk => by
    have hNkN := (hN_prop k hk).1
    have hNk1 := NAT_1.add_isNatural hNkN one_isNatural
    have ⟨h1, h2, _, _⟩ := hminNext _ hNk1
    rw [hNstep k hk]
    exact lt_of_lt_of_le_r (nat_isReal hNkN) (nat_isReal hNk1) (nat_isReal h1) (lt_succ_nat hNkN) h2
  have hN_inc : VALUED_0.isIncreasing N := by
    intro e1 e2 _ _ he1 he2 hlt
    have he1N : ORDINAL1.isNatural e1 := (ORDINAL1.def12 e1).mpr (hNdom ▸ he1)
    have he2N : ORDINAL1.isNatural e2 := (ORDINAL1.def12 e2).mpr (hNdom ▸ he2)
    have hstep_le : e1 +ᶜ FUNCT_3.one ≤ᵉ e2 := by
      rcases XXREAL_0.le_connected (re (nat_isReal (NAT_1.add_isNatural he1N one_isNatural))) (re (nat_isReal he2N)) with h | h
      · exact h
      · by_cases heq : e2 = e1 +ᶜ FUNCT_3.one
        · rw [heq]; exact XXREAL_0.le_refl (re (nat_isReal (NAT_1.add_isNatural he1N one_isNatural)))
        · have hle : e2 ≤ᵉ e1 := nat_lt_succ_le he2N he1N ⟨h, heq⟩
          exact (hlt.2 (le_antisymm_r (nat_isReal he1N) (nat_isReal he2N) hlt.1 hle)).elim
    obtain ⟨d, hdN, hd_eq⟩ := NAT_1.th10 (NAT_1.add_isNatural he1N one_isNatural) he2N hstep_le
    have hall : ∀ t, ORDINAL1.isNatural t → FUNCT_1.apply N e1 <ᵉ FUNCT_1.apply N ((e1 +ᶜ FUNCT_3.one) +ᶜ t) := by
      refine NAT_1.sch_NatInd (fun t => FUNCT_1.apply N e1 <ᵉ FUNCT_1.apply N ((e1 +ᶜ FUNCT_3.one) +ᶜ t)) ?_ ?_
      · rw [add_zero_r (nat_isReal (NAT_1.add_isNatural he1N one_isNatural))]; exact hN_succ_lt e1 he1N
      · intro t ht ih
        have hbase := NAT_1.add_isNatural he1N one_isNatural
        have hassoc : (e1 +ᶜ FUNCT_3.one) +ᶜ (t +ᶜ FUNCT_3.one) = ((e1 +ᶜ FUNCT_3.one) +ᶜ t) +ᶜ FUNCT_3.one :=
          XCMPLX_1.th1 (rc (nat_isReal hbase)) (rc (nat_isReal ht)) (rc one_isReal)
        rw [hassoc]
        exact lt_trans_r (nat_isReal (hN_prop e1 he1N).1) (nat_isReal (hN_prop _ (NAT_1.add_isNatural hbase ht)).1)
          (nat_isReal (hN_prop _ (NAT_1.add_isNatural (NAT_1.add_isNatural hbase ht) one_isNatural)).1)
          ih (hN_succ_lt _ (NAT_1.add_isNatural hbase ht))
    rw [hd_eq]; exact hall d hdN
  have hN_rng : RELAT_1.rng N ⊆ NUMBERS.NAT := fun y hy => by
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hNf.2).mp hy
    exact (ORDINAL1.def12 _).mp (hN_prop k ((ORDINAL1.def12 k).mpr (hNdom ▸ hk))).1
  have hN_seq : NAT_1.isSequence ORDINAL1.omega N :=
    mk_isFunctionOf hNf hNdom hN_rng
  let q := RELAT_1.comp N s
  have hqf : FUNCT_1.isFunction q := FUNCT_1.comp_isFunction hNf hs.1.1
  have hq_dom : RELAT_1.dom q = NUMBERS.NAT := by
    apply TARSKI.th1; intro k
    rw [FUNCT_1.th11 hNf.2, hNdom, hs_dom]
    exact ⟨fun ⟨hk, _⟩ => hk, fun hk => ⟨hk, (ORDINAL1.def12 _).mp (hN_prop k ((ORDINAL1.def12 k).mpr hk)).1⟩⟩
  have hq_rng : RELAT_1.rng q ⊆ NUMBERS.REAL :=
    fun y hy => FUNCT_2.functionOf_rng_sub hs y (RELAT_1.th26 (P := N) (R := s) y hy)
  have hq_app : ∀ k, ORDINAL1.isNatural k → FUNCT_1.apply q k = FUNCT_1.apply s (FUNCT_1.apply N k) := fun k hk =>
    FUNCT_1.th12 hNf.2 hs.1.1.2 (hq_dom.symm ▸ (ORDINAL1.def12 k).mp hk)
  refine ⟨q, mk_isFunctionOf hqf hq_dom hq_rng,
    ⟨⟨hqf, hq_dom⟩, N, hN_seq, hN_inc, rfl⟩,
    fun n hn => by rw [hq_app n hn]; exact (hN_prop n hn).2.1,
    fun n hn hPn_imp => ?_⟩
  have hsn_real : XREAL_0.isReal (FUNCT_1.apply s n) :=
    (XREAL_0.def1 _).mpr (FUNCT_2.functionOf_rng_sub hs _ ((FUNCT_1.def3 hs.1.1.2).mpr ⟨n, hs_dom.symm ▸ (ORDINAL1.def12 n).mp hn, rfl⟩))
  have hPn : P (FUNCT_1.apply s n) := hPn_imp (FUNCT_1.apply s n) hsn_real rfl
  have hex_ge : ∃ m, ORDINAL1.isNatural m ∧ n ≤ᵉ FUNCT_1.apply N m := ⟨n, hn, (hN_prop n hn).2.2⟩
  obtain ⟨m, hmN, hn_le_Nm, hm_min⟩ := NAT_1.sch_Min (fun m => n ≤ᵉ FUNCT_1.apply N m) hex_ge
  refine ⟨m, hmN, ?_⟩
  rw [hq_app m hmN]
  have hNm_eq : FUNCT_1.apply N m = n := by
    by_cases hm0 : m = ∅
    · subst hm0
      rw [hN0] at hn_le_Nm ⊢
      have ⟨h1, _, _, hmin0⟩ := hminNext ∅ zero_isNatural
      exact le_antisymm_r (nat_isReal h1) (nat_isReal hn) (hmin0 n hn (NAT_1.th2 hn) hPn) hn_le_Nm
    · obtain ⟨k, hkN, rfl⟩ := (NAT_1.th6 hmN).resolve_left hm0
      have hNk_lt_n : FUNCT_1.apply N k <ᵉ n := by
        rcases XXREAL_0.le_connected (re (nat_isReal (hN_prop k hkN).1)) (re (nat_isReal hn)) with h | h
        · refine ⟨h, fun heq => ?_⟩
          have h1 := hm_min k hkN (heq.symm ▸ XXREAL_0.le_refl (re (nat_isReal hn)))
          exact (lt_succ_nat hkN).2 (le_antisymm_r (nat_isReal hkN) (nat_isReal (NAT_1.add_isNatural hkN one_isNatural)) (lt_succ_nat hkN).1 h1)
        · have h1 := hm_min k hkN h
          exact ((lt_succ_nat hkN).2 (le_antisymm_r (nat_isReal hkN) (nat_isReal (NAT_1.add_isNatural hkN one_isNatural)) (lt_succ_nat hkN).1 h1)).elim
      have hNk1_le_n : FUNCT_1.apply N k +ᶜ FUNCT_3.one ≤ᵉ n := by
        rcases XXREAL_0.le_connected (re (nat_isReal (NAT_1.add_isNatural (hN_prop k hkN).1 one_isNatural))) (re (nat_isReal hn)) with h | h
        · exact h
        · by_cases heq : n = FUNCT_1.apply N k +ᶜ FUNCT_3.one
          · rw [heq]; exact XXREAL_0.le_refl (re (nat_isReal (NAT_1.add_isNatural (hN_prop k hkN).1 one_isNatural)))
          · have hle := nat_lt_succ_le hn (hN_prop k hkN).1 ⟨h, heq⟩
            exact (hNk_lt_n.2 (le_antisymm_r (nat_isReal (hN_prop k hkN).1) (nat_isReal hn) hNk_lt_n.1 hle)).elim
      have ⟨h1, _, _, hmink⟩ := hminNext _ (NAT_1.add_isNatural (hN_prop k hkN).1 one_isNatural)
      rw [hNstep k hkN] at hn_le_Nm ⊢
      exact le_antisymm_r (nat_isReal h1) (nat_isReal hn) (hmink n hn hNk1_le_n hPn) hn_le_Nm
  rw [hNm_eq]

/-- SCHEME1:sch 2 (ExRealSeq2) — Interleaved real sequence of period 2. -/
theorem sch2_ExRealSeq2 {F G : TarskiSet.{u} → TarskiSet.{u}}
    (hF : ∀ x, XREAL_0.isReal (F x)) (hG : ∀ x, XREAL_0.isReal (G x)) :
    ∃ s, SEQ_1.isRealSequence s ∧
      ∀ n, ORDINAL1.isNatural n →
        FUNCT_1.apply s (XCMPLX_1.two *ᶜ n) = F n ∧
        FUNCT_1.apply s (XCMPLX_1.two *ᶜ n +ᶜ FUNCT_3.one) = G n := by
  let val (k : TarskiSet.{u}) : TarskiSet.{u} :=
    if INT_1.intMod k XCMPLX_1.two = ∅ then F (INT_1.intDiv k XCMPLX_1.two)
    else G (INT_1.intDiv k XCMPLX_1.two)
  obtain ⟨s, hsf, hsdom, hsapp⟩ := FUNCT_1.sch_Lambda NUMBERS.NAT val
  have hsrng : RELAT_1.rng s ⊆ NUMBERS.REAL := fun y hy => by
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hsf.2).mp hy
    rw [hsapp k (hsdom ▸ hk)]
    unfold val; by_cases h : INT_1.intMod k XCMPLX_1.two = ∅
    · rw [ite_eq_left h]; exact (XREAL_0.def1 _).mp (hF _)
    · rw [ite_eq_right h]; exact (XREAL_0.def1 _).mp (hG _)
  refine ⟨s, mk_isFunctionOf hsf hsdom hsrng, fun n hn => ⟨?_, ?_⟩⟩
  · have h2n := NAT_1.mul_isNatural two_isNatural hn
    rw [hsapp _ ((ORDINAL1.def12 _).mp h2n)]
    unfold val; rw [ite_eq_left (NAT_D.th13 two_isNatural hn), NAT_D.th18 two_isNatural hn zero_lt_two.2.symm]
  · have h2n1 := NAT_1.add_isNatural (NAT_1.mul_isNatural two_isNatural hn) one_isNatural
    have ⟨hm, hd⟩ := div_mod_residue two_isNatural hn one_isNatural zero_lt_two one_lt_two
    rw [hsapp _ ((ORDINAL1.def12 _).mp h2n1)]
    unfold val; rw [hm, ite_eq_right zero_lt_one.2.symm, hd]

/-- SCHEME1:sch 3 (ExRealSeq3) — Interleaved real sequence of period 3. -/
theorem sch3_ExRealSeq3 {F G H : TarskiSet.{u} → TarskiSet.{u}}
    (hF : ∀ x, XREAL_0.isReal (F x)) (hG : ∀ x, XREAL_0.isReal (G x)) (hH : ∀ x, XREAL_0.isReal (H x)) :
    let three := XCMPLX_1.two +ᶜ FUNCT_3.one
    ∃ s, SEQ_1.isRealSequence s ∧
      ∀ n, ORDINAL1.isNatural n →
        FUNCT_1.apply s (three *ᶜ n) = F n ∧
        FUNCT_1.apply s (three *ᶜ n +ᶜ FUNCT_3.one) = G n ∧
        FUNCT_1.apply s (three *ᶜ n +ᶜ XCMPLX_1.two) = H n := by
  intro three
  let val (k : TarskiSet.{u}) : TarskiSet.{u} :=
    if INT_1.intMod k three = ∅ then F (INT_1.intDiv k three)
    else if INT_1.intMod k three = FUNCT_3.one then G (INT_1.intDiv k three)
    else H (INT_1.intDiv k three)
  obtain ⟨s, hsf, hsdom, hsapp⟩ := FUNCT_1.sch_Lambda NUMBERS.NAT val
  have hsrng : RELAT_1.rng s ⊆ NUMBERS.REAL := fun y hy => by
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hsf.2).mp hy
    rw [hsapp k (hsdom ▸ hk)]
    unfold val
    by_cases h0 : INT_1.intMod k three = ∅
    · rw [ite_eq_left h0]; exact (XREAL_0.def1 _).mp (hF _)
    · rw [ite_eq_right h0]; by_cases h1 : INT_1.intMod k three = FUNCT_3.one
      · rw [ite_eq_left h1]; exact (XREAL_0.def1 _).mp (hG _)
      · rw [ite_eq_right h1]; exact (XREAL_0.def1 _).mp (hH _)
  refine ⟨s, mk_isFunctionOf hsf hsdom hsrng, fun n hn => ⟨?_, ?_, ?_⟩⟩
  · have h3n := NAT_1.mul_isNatural three_isNatural hn
    rw [hsapp _ ((ORDINAL1.def12 _).mp h3n)]
    unfold val; rw [ite_eq_left (NAT_D.th13 three_isNatural hn), NAT_D.th18 three_isNatural hn zero_lt_three.2.symm]
  · have h3n1 := NAT_1.add_isNatural (NAT_1.mul_isNatural three_isNatural hn) one_isNatural
    have ⟨hm, hd⟩ := div_mod_residue three_isNatural hn one_isNatural zero_lt_three (lt_trans_r one_isReal two_isReal three_isReal one_lt_two two_lt_three)
    rw [hsapp _ ((ORDINAL1.def12 _).mp h3n1)]
    unfold val; rw [hm, ite_eq_right zero_lt_one.2.symm, ite_eq_left rfl, hd]
  · have h3n2 := NAT_1.add_isNatural (NAT_1.mul_isNatural three_isNatural hn) two_isNatural
    have ⟨hm, hd⟩ := div_mod_residue three_isNatural hn two_isNatural zero_lt_three two_lt_three
    rw [hsapp _ ((ORDINAL1.def12 _).mp h3n2)]
    unfold val; rw [hm, ite_eq_right zero_lt_two.2.symm, ite_eq_right one_lt_two.2.symm, hd]

/-- SCHEME1:sch 4 (ExRealSeq4) — Interleaved real sequence of period 4. -/
theorem sch4_ExRealSeq4 {F G H I : TarskiSet.{u} → TarskiSet.{u}}
    (hF : ∀ x, XREAL_0.isReal (F x)) (hG : ∀ x, XREAL_0.isReal (G x))
    (hH : ∀ x, XREAL_0.isReal (H x)) (hI : ∀ x, XREAL_0.isReal (I x)) :
    let three := XCMPLX_1.two +ᶜ FUNCT_3.one
    let four := three +ᶜ FUNCT_3.one
    ∃ s, SEQ_1.isRealSequence s ∧
      ∀ n, ORDINAL1.isNatural n →
        FUNCT_1.apply s (four *ᶜ n) = F n ∧
        FUNCT_1.apply s (four *ᶜ n +ᶜ FUNCT_3.one) = G n ∧
        FUNCT_1.apply s (four *ᶜ n +ᶜ XCMPLX_1.two) = H n ∧
        FUNCT_1.apply s (four *ᶜ n +ᶜ three) = I n := by
  intro three four
  let val (k : TarskiSet.{u}) : TarskiSet.{u} :=
    if INT_1.intMod k four = ∅ then F (INT_1.intDiv k four)
    else if INT_1.intMod k four = FUNCT_3.one then G (INT_1.intDiv k four)
    else if INT_1.intMod k four = XCMPLX_1.two then H (INT_1.intDiv k four)
    else I (INT_1.intDiv k four)
  obtain ⟨s, hsf, hsdom, hsapp⟩ := FUNCT_1.sch_Lambda NUMBERS.NAT val
  have hsrng : RELAT_1.rng s ⊆ NUMBERS.REAL := fun y hy => by
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hsf.2).mp hy
    rw [hsapp k (hsdom ▸ hk)]
    unfold val
    by_cases h0 : INT_1.intMod k four = ∅
    · rw [ite_eq_left h0]; exact (XREAL_0.def1 _).mp (hF _)
    · rw [ite_eq_right h0]; by_cases h1 : INT_1.intMod k four = FUNCT_3.one
      · rw [ite_eq_left h1]; exact (XREAL_0.def1 _).mp (hG _)
      · rw [ite_eq_right h1]; by_cases h2 : INT_1.intMod k four = XCMPLX_1.two
        · rw [ite_eq_left h2]; exact (XREAL_0.def1 _).mp (hH _)
        · rw [ite_eq_right h2]; exact (XREAL_0.def1 _).mp (hI _)
  have h14 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ four :=
    lt_trans_r one_isReal three_isReal four_isReal (lt_trans_r one_isReal two_isReal three_isReal one_lt_two two_lt_three) three_lt_four
  have h24 : (XCMPLX_1.two : TarskiSet.{u}) <ᵉ four := lt_trans_r two_isReal three_isReal four_isReal two_lt_three three_lt_four
  refine ⟨s, mk_isFunctionOf hsf hsdom hsrng, fun n hn => ⟨?_, ?_, ?_, ?_⟩⟩
  · have h4n := NAT_1.mul_isNatural four_isNatural hn
    rw [hsapp _ ((ORDINAL1.def12 _).mp h4n)]
    unfold val; rw [ite_eq_left (NAT_D.th13 four_isNatural hn), NAT_D.th18 four_isNatural hn zero_lt_four.2.symm]
  · have h4n1 := NAT_1.add_isNatural (NAT_1.mul_isNatural four_isNatural hn) one_isNatural
    have ⟨hm, hd⟩ := div_mod_residue four_isNatural hn one_isNatural zero_lt_four h14
    rw [hsapp _ ((ORDINAL1.def12 _).mp h4n1)]
    unfold val; rw [hm, ite_eq_right zero_lt_one.2.symm, ite_eq_left rfl, hd]
  · have h4n2 := NAT_1.add_isNatural (NAT_1.mul_isNatural four_isNatural hn) two_isNatural
    have ⟨hm, hd⟩ := div_mod_residue four_isNatural hn two_isNatural zero_lt_four h24
    rw [hsapp _ ((ORDINAL1.def12 _).mp h4n2)]
    unfold val; rw [hm, ite_eq_right zero_lt_two.2.symm, ite_eq_right one_lt_two.2.symm, ite_eq_left rfl, hd]
  · have h4n3 := NAT_1.add_isNatural (NAT_1.mul_isNatural four_isNatural hn) three_isNatural
    have ⟨hm, hd⟩ := div_mod_residue four_isNatural hn three_isNatural zero_lt_four three_lt_four
    rw [hsapp _ ((ORDINAL1.def12 _).mp h4n3)]
    unfold val; rw [hm, ite_eq_right zero_lt_three.2.symm,
      ite_eq_right (lt_trans_r one_isReal two_isReal three_isReal one_lt_two two_lt_three).2.symm,
      ite_eq_right two_lt_three.2.symm, hd]

/-- SCHEME1:sch 5 (ExRealSeq5) — Interleaved real sequence of period 5. -/
theorem sch5_ExRealSeq5 {F G H I J : TarskiSet.{u} → TarskiSet.{u}}
    (hF : ∀ x, XREAL_0.isReal (F x)) (hG : ∀ x, XREAL_0.isReal (G x))
    (hH : ∀ x, XREAL_0.isReal (H x)) (hI : ∀ x, XREAL_0.isReal (I x)) (hJ : ∀ x, XREAL_0.isReal (J x)) :
    let three := XCMPLX_1.two +ᶜ FUNCT_3.one
    let four := three +ᶜ FUNCT_3.one
    let five := four +ᶜ FUNCT_3.one
    ∃ s, SEQ_1.isRealSequence s ∧
      ∀ n, ORDINAL1.isNatural n →
        FUNCT_1.apply s (five *ᶜ n) = F n ∧
        FUNCT_1.apply s (five *ᶜ n +ᶜ FUNCT_3.one) = G n ∧
        FUNCT_1.apply s (five *ᶜ n +ᶜ XCMPLX_1.two) = H n ∧
        FUNCT_1.apply s (five *ᶜ n +ᶜ three) = I n ∧
        FUNCT_1.apply s (five *ᶜ n +ᶜ four) = J n := by
  intro three four five
  let val (k : TarskiSet.{u}) : TarskiSet.{u} :=
    if INT_1.intMod k five = ∅ then F (INT_1.intDiv k five)
    else if INT_1.intMod k five = FUNCT_3.one then G (INT_1.intDiv k five)
    else if INT_1.intMod k five = XCMPLX_1.two then H (INT_1.intDiv k five)
    else if INT_1.intMod k five = three then I (INT_1.intDiv k five)
    else J (INT_1.intDiv k five)
  obtain ⟨s, hsf, hsdom, hsapp⟩ := FUNCT_1.sch_Lambda NUMBERS.NAT val
  have hsrng : RELAT_1.rng s ⊆ NUMBERS.REAL := fun y hy => by
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hsf.2).mp hy
    rw [hsapp k (hsdom ▸ hk)]
    unfold val
    by_cases h0 : INT_1.intMod k five = ∅
    · rw [ite_eq_left h0]; exact (XREAL_0.def1 _).mp (hF _)
    · rw [ite_eq_right h0]; by_cases h1 : INT_1.intMod k five = FUNCT_3.one
      · rw [ite_eq_left h1]; exact (XREAL_0.def1 _).mp (hG _)
      · rw [ite_eq_right h1]; by_cases h2 : INT_1.intMod k five = XCMPLX_1.two
        · rw [ite_eq_left h2]; exact (XREAL_0.def1 _).mp (hH _)
        · rw [ite_eq_right h2]; by_cases h3 : INT_1.intMod k five = three
          · rw [ite_eq_left h3]; exact (XREAL_0.def1 _).mp (hI _)
          · rw [ite_eq_right h3]; exact (XREAL_0.def1 _).mp (hJ _)
  have h13 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ three := lt_trans_r one_isReal two_isReal three_isReal one_lt_two two_lt_three
  have h14 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ four := lt_trans_r one_isReal three_isReal four_isReal h13 three_lt_four
  have h24 : (XCMPLX_1.two : TarskiSet.{u}) <ᵉ four := lt_trans_r two_isReal three_isReal four_isReal two_lt_three three_lt_four
  have h15 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ five := lt_trans_r one_isReal four_isReal five_isReal h14 four_lt_five
  have h25 : (XCMPLX_1.two : TarskiSet.{u}) <ᵉ five := lt_trans_r two_isReal four_isReal five_isReal h24 four_lt_five
  have h35 : three <ᵉ five := lt_trans_r three_isReal four_isReal five_isReal three_lt_four four_lt_five
  refine ⟨s, mk_isFunctionOf hsf hsdom hsrng, fun n hn => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · have h5n := NAT_1.mul_isNatural five_isNatural hn
    rw [hsapp _ ((ORDINAL1.def12 _).mp h5n)]
    unfold val; rw [ite_eq_left (NAT_D.th13 five_isNatural hn), NAT_D.th18 five_isNatural hn zero_lt_five.2.symm]
  · have h5n1 := NAT_1.add_isNatural (NAT_1.mul_isNatural five_isNatural hn) one_isNatural
    have ⟨hm, hd⟩ := div_mod_residue five_isNatural hn one_isNatural zero_lt_five h15
    rw [hsapp _ ((ORDINAL1.def12 _).mp h5n1)]
    unfold val; rw [hm, ite_eq_right zero_lt_one.2.symm, ite_eq_left rfl, hd]
  · have h5n2 := NAT_1.add_isNatural (NAT_1.mul_isNatural five_isNatural hn) two_isNatural
    have ⟨hm, hd⟩ := div_mod_residue five_isNatural hn two_isNatural zero_lt_five h25
    rw [hsapp _ ((ORDINAL1.def12 _).mp h5n2)]
    unfold val; rw [hm, ite_eq_right zero_lt_two.2.symm, ite_eq_right one_lt_two.2.symm, ite_eq_left rfl, hd]
  · have h5n3 := NAT_1.add_isNatural (NAT_1.mul_isNatural five_isNatural hn) three_isNatural
    have ⟨hm, hd⟩ := div_mod_residue five_isNatural hn three_isNatural zero_lt_five h35
    rw [hsapp _ ((ORDINAL1.def12 _).mp h5n3)]
    unfold val; rw [hm, ite_eq_right zero_lt_three.2.symm, ite_eq_right h13.2.symm, ite_eq_right two_lt_three.2.symm, ite_eq_left rfl, hd]
  · have h5n4 := NAT_1.add_isNatural (NAT_1.mul_isNatural five_isNatural hn) four_isNatural
    have ⟨hm, hd⟩ := div_mod_residue five_isNatural hn four_isNatural zero_lt_five four_lt_five
    rw [hsapp _ ((ORDINAL1.def12 _).mp h5n4)]
    unfold val; rw [hm, ite_eq_right zero_lt_four.2.symm, ite_eq_right h14.2.symm, ite_eq_right h24.2.symm, ite_eq_right three_lt_four.2.symm, hd]

/-! ## Piecewise partial-function and function existence schemes (Sch6-Sch22) -/

/-- SCHEME1:sch 6 (PartFuncExD2) — Piecewise partial function on C -> D with 2 disjoint guards. -/
theorem sch6_PartFuncExD2 {C D : TarskiSet.{u}} {P Q : TarskiSet.{u} → Prop} {F G : TarskiSet.{u} → TarskiSet.{u}}
    (_hC : C ≠ ∅) (_hD : D ≠ ∅)
    (hF : ∀ c, c ∈ C → F c ∈ D) (hG : ∀ c, c ∈ C → G c ∈ D)
    (hdisj : ∀ c, c ∈ C → P c → ¬ Q c) :
    ∃ f, PARTFUN1.isPartFunc f C D ∧
      (∀ c, c ∈ C → (c ∈ RELAT_1.dom f ↔ P c ∨ Q c)) ∧
      (∀ c, c ∈ C → c ∈ RELAT_1.dom f → (P c → FUNCT_1.apply f c = F c) ∧ (Q c → FUNCT_1.apply f c = G c)) := by
  obtain ⟨A, hA⟩ := XBOOLE_0.sch_separation C (fun c => P c ∨ Q c)
  let val (c : TarskiSet.{u}) : TarskiSet.{u} := if P c then F c else G c
  obtain ⟨f, hf, hdom, happ⟩ := FUNCT_1.sch_Lambda A val
  have hsub : RELAT_1.dom f ⊆ C := fun c hc => ((hA c).mp (hdom ▸ hc)).1
  have hrng : RELAT_1.rng f ⊆ D := fun y hy => by
    obtain ⟨c, hc, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    have hcC := ((hA c).mp (hdom ▸ hc)).1
    rw [happ c (hdom ▸ hc)]; unfold val; by_cases hP : P c
    · rw [ite_eq_left hP]; exact hF c hcC
    · rw [ite_eq_right hP]; exact hG c hcC
  refine ⟨f, mk_isPartFunc hf hsub hrng,
    fun c hcC => by rw [hdom, hA c]; exact ⟨fun h => h.2, fun h => ⟨hcC, h⟩⟩,
    fun c hcC hcf => ?_⟩
  rw [happ c (hdom ▸ hcf)]; unfold val
  exact ⟨fun hP => ite_eq_left hP, fun hQ => ite_eq_right (fun hP => hdisj c hcC hP hQ)⟩

/-- SCHEME1:sch 7 (PartFuncExD29) — Piecewise partial function on C -> D with 2 compatible guards. -/
theorem sch7_PartFuncExD29 {C D : TarskiSet.{u}} {P Q : TarskiSet.{u} → Prop} {F G : TarskiSet.{u} → TarskiSet.{u}}
    (_hC : C ≠ ∅) (_hD : D ≠ ∅)
    (hF : ∀ c, c ∈ C → F c ∈ D) (hG : ∀ c, c ∈ C → G c ∈ D)
    (hcompat : ∀ c, c ∈ C → P c → Q c → F c = G c) :
    ∃ f, PARTFUN1.isPartFunc f C D ∧
      (∀ c, c ∈ C → (c ∈ RELAT_1.dom f ↔ P c ∨ Q c)) ∧
      (∀ c, c ∈ C → c ∈ RELAT_1.dom f → (P c → FUNCT_1.apply f c = F c) ∧ (Q c → FUNCT_1.apply f c = G c)) := by
  obtain ⟨A, hA⟩ := XBOOLE_0.sch_separation C (fun c => P c ∨ Q c)
  let val (c : TarskiSet.{u}) : TarskiSet.{u} := if P c then F c else G c
  obtain ⟨f, hf, hdom, happ⟩ := FUNCT_1.sch_Lambda A val
  have hsub : RELAT_1.dom f ⊆ C := fun c hc => ((hA c).mp (hdom ▸ hc)).1
  have hrng : RELAT_1.rng f ⊆ D := fun y hy => by
    obtain ⟨c, hc, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    have hcC := ((hA c).mp (hdom ▸ hc)).1
    rw [happ c (hdom ▸ hc)]; unfold val; by_cases hP : P c
    · rw [ite_eq_left hP]; exact hF c hcC
    · rw [ite_eq_right hP]; exact hG c hcC
  refine ⟨f, mk_isPartFunc hf hsub hrng,
    fun c hcC => by rw [hdom, hA c]; exact ⟨fun h => h.2, fun h => ⟨hcC, h⟩⟩,
    fun c hcC hcf => ?_⟩
  rw [happ c (hdom ▸ hcf)]; unfold val
  refine ⟨fun hP => ite_eq_left hP, fun hQ => ?_⟩
  by_cases hP : P c
  · rw [ite_eq_left hP]; exact hcompat c hcC hP hQ
  · rw [ite_eq_right hP]

/-- SCHEME1:sch 8 (PartFuncExD299) — Total piecewise partial function on C -> D by P / not P. -/
theorem sch8_PartFuncExD299 {C D : TarskiSet.{u}} {P : TarskiSet.{u} → Prop} {F G : TarskiSet.{u} → TarskiSet.{u}}
    (hC : C ≠ ∅) (hD : D ≠ ∅)
    (hF : ∀ c, c ∈ C → F c ∈ D) (hG : ∀ c, c ∈ C → G c ∈ D) :
    ∃ f, PARTFUN1.isPartFunc f C D ∧ PARTFUN1.isTotal f C ∧
      (∀ c, c ∈ C → c ∈ RELAT_1.dom f → (P c → FUNCT_1.apply f c = F c) ∧ (¬ P c → FUNCT_1.apply f c = G c)) := by
  obtain ⟨f, hpf, hdom, happ⟩ := sch6_PartFuncExD2 (Q := fun c => ¬ P c) hC hD hF hG (fun _ _ hP hnP => hnP hP)
  have htot : PARTFUN1.isTotal f C := TARSKI.th1 fun c =>
    ⟨fun hc => by obtain ⟨y, hy⟩ := (RELAT_1.dom_iff f c).mp hc; exact (ZFMISC_1.th87.mp (hpf.2 _ hy)).1,
     fun hcC => (hdom c hcC).mpr (Classical.em (P c))⟩
  exact ⟨f, hpf, htot, happ⟩

/-- SCHEME1:sch 9 (PartFuncExD3) — Piecewise partial function on C -> D with 3 disjoint guards. -/
theorem sch9_PartFuncExD3 {C D : TarskiSet.{u}} {P Q R : TarskiSet.{u} → Prop} {F G H : TarskiSet.{u} → TarskiSet.{u}}
    (_hC : C ≠ ∅) (_hD : D ≠ ∅)
    (hF : ∀ c, c ∈ C → F c ∈ D) (hG : ∀ c, c ∈ C → G c ∈ D) (hH : ∀ c, c ∈ C → H c ∈ D)
    (hdisj : ∀ c, c ∈ C → (P c → ¬ Q c) ∧ (P c → ¬ R c) ∧ (Q c → ¬ R c)) :
    ∃ f, PARTFUN1.isPartFunc f C D ∧
      (∀ c, c ∈ C → (c ∈ RELAT_1.dom f ↔ P c ∨ Q c ∨ R c)) ∧
      (∀ c, c ∈ C → c ∈ RELAT_1.dom f →
        (P c → FUNCT_1.apply f c = F c) ∧ (Q c → FUNCT_1.apply f c = G c) ∧ (R c → FUNCT_1.apply f c = H c)) := by
  obtain ⟨A, hA⟩ := XBOOLE_0.sch_separation C (fun c => P c ∨ Q c ∨ R c)
  let val (c : TarskiSet.{u}) : TarskiSet.{u} := if P c then F c else if Q c then G c else H c
  obtain ⟨f, hf, hdom, happ⟩ := FUNCT_1.sch_Lambda A val
  have hsub : RELAT_1.dom f ⊆ C := fun c hc => ((hA c).mp (hdom ▸ hc)).1
  have hrng : RELAT_1.rng f ⊆ D := fun y hy => by
    obtain ⟨c, hc, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    have hcC := ((hA c).mp (hdom ▸ hc)).1
    rw [happ c (hdom ▸ hc)]; unfold val
    by_cases hP : P c
    · rw [ite_eq_left hP]; exact hF c hcC
    · rw [ite_eq_right hP]; by_cases hQ : Q c
      · rw [ite_eq_left hQ]; exact hG c hcC
      · rw [ite_eq_right hQ]; exact hH c hcC
  refine ⟨f, mk_isPartFunc hf hsub hrng,
    fun c hcC => by rw [hdom, hA c]; exact ⟨fun h => h.2, fun h => ⟨hcC, h⟩⟩,
    fun c hcC hcf => ?_⟩
  have ⟨hPQ, hPR, hQR⟩ := hdisj c hcC
  rw [happ c (hdom ▸ hcf)]; unfold val
  exact ⟨fun hP => ite_eq_left hP,
         fun hQ => by rw [ite_eq_right (fun hP => hPQ hP hQ), ite_eq_left hQ],
         fun hR => by rw [ite_eq_right (fun hP => hPR hP hR), ite_eq_right (fun hQ => hQR hQ hR)]⟩

/-- SCHEME1:sch 10 (PartFuncExD39) — Piecewise partial function on C -> D with 3 compatible guards. -/
theorem sch10_PartFuncExD39 {C D : TarskiSet.{u}} {P Q R : TarskiSet.{u} → Prop} {F G H : TarskiSet.{u} → TarskiSet.{u}}
    (_hC : C ≠ ∅) (_hD : D ≠ ∅)
    (hF : ∀ c, c ∈ C → F c ∈ D) (hG : ∀ c, c ∈ C → G c ∈ D) (hH : ∀ c, c ∈ C → H c ∈ D)
    (hcompat : ∀ c, c ∈ C → (P c ∧ Q c → F c = G c) ∧ (P c ∧ R c → F c = H c) ∧ (Q c ∧ R c → G c = H c)) :
    ∃ f, PARTFUN1.isPartFunc f C D ∧
      (∀ c, c ∈ C → (c ∈ RELAT_1.dom f ↔ P c ∨ Q c ∨ R c)) ∧
      (∀ c, c ∈ C → c ∈ RELAT_1.dom f →
        (P c → FUNCT_1.apply f c = F c) ∧ (Q c → FUNCT_1.apply f c = G c) ∧ (R c → FUNCT_1.apply f c = H c)) := by
  obtain ⟨A, hA⟩ := XBOOLE_0.sch_separation C (fun c => P c ∨ Q c ∨ R c)
  let val (c : TarskiSet.{u}) : TarskiSet.{u} := if P c then F c else if Q c then G c else H c
  obtain ⟨f, hf, hdom, happ⟩ := FUNCT_1.sch_Lambda A val
  have hsub : RELAT_1.dom f ⊆ C := fun c hc => ((hA c).mp (hdom ▸ hc)).1
  have hrng : RELAT_1.rng f ⊆ D := fun y hy => by
    obtain ⟨c, hc, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    have hcC := ((hA c).mp (hdom ▸ hc)).1
    rw [happ c (hdom ▸ hc)]; unfold val
    by_cases hP : P c
    · rw [ite_eq_left hP]; exact hF c hcC
    · rw [ite_eq_right hP]; by_cases hQ : Q c
      · rw [ite_eq_left hQ]; exact hG c hcC
      · rw [ite_eq_right hQ]; exact hH c hcC
  refine ⟨f, mk_isPartFunc hf hsub hrng,
    fun c hcC => by rw [hdom, hA c]; exact ⟨fun h => h.2, fun h => ⟨hcC, h⟩⟩,
    fun c hcC hcf => ?_⟩
  have ⟨hPQ, hPR, hQR⟩ := hcompat c hcC
  rw [happ c (hdom ▸ hcf)]; unfold val
  refine ⟨fun hP => ite_eq_left hP, fun hQ => ?_, fun hR => ?_⟩
  · by_cases hP : P c
    · rw [ite_eq_left hP]; exact hPQ ⟨hP, hQ⟩
    · rw [ite_eq_right hP, ite_eq_left hQ]
  · by_cases hP : P c
    · rw [ite_eq_left hP]; exact hPR ⟨hP, hR⟩
    · rw [ite_eq_right hP]; by_cases hQ : Q c
      · rw [ite_eq_left hQ]; exact hQR ⟨hQ, hR⟩
      · rw [ite_eq_right hQ]

/-- SCHEME1:sch 11 (PartFuncExD4) — Piecewise partial function on C -> D with 4 disjoint guards. -/
theorem sch11_PartFuncExD4 {C D : TarskiSet.{u}} {P Q R S : TarskiSet.{u} → Prop} {F G H I : TarskiSet.{u} → TarskiSet.{u}}
    (_hC : C ≠ ∅) (_hD : D ≠ ∅)
    (hF : ∀ c, c ∈ C → F c ∈ D) (hG : ∀ c, c ∈ C → G c ∈ D)
    (hH : ∀ c, c ∈ C → H c ∈ D) (hI : ∀ c, c ∈ C → I c ∈ D)
    (hdisj : ∀ c, c ∈ C → (P c → ¬ Q c) ∧ (P c → ¬ R c) ∧ (P c → ¬ S c) ∧
      (Q c → ¬ R c) ∧ (Q c → ¬ S c) ∧ (R c → ¬ S c)) :
    ∃ f, PARTFUN1.isPartFunc f C D ∧
      (∀ c, c ∈ C → (c ∈ RELAT_1.dom f ↔ P c ∨ Q c ∨ R c ∨ S c)) ∧
      (∀ c, c ∈ C → c ∈ RELAT_1.dom f →
        (P c → FUNCT_1.apply f c = F c) ∧ (Q c → FUNCT_1.apply f c = G c) ∧
        (R c → FUNCT_1.apply f c = H c) ∧ (S c → FUNCT_1.apply f c = I c)) := by
  obtain ⟨A, hA⟩ := XBOOLE_0.sch_separation C (fun c => P c ∨ Q c ∨ R c ∨ S c)
  let val (c : TarskiSet.{u}) : TarskiSet.{u} :=
    if P c then F c else if Q c then G c else if R c then H c else I c
  obtain ⟨f, hf, hdom, happ⟩ := FUNCT_1.sch_Lambda A val
  have hsub : RELAT_1.dom f ⊆ C := fun c hc => ((hA c).mp (hdom ▸ hc)).1
  have hrng : RELAT_1.rng f ⊆ D := fun y hy => by
    obtain ⟨c, hc, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    have hcC := ((hA c).mp (hdom ▸ hc)).1
    rw [happ c (hdom ▸ hc)]; unfold val
    by_cases hP : P c
    · rw [ite_eq_left hP]; exact hF c hcC
    · rw [ite_eq_right hP]; by_cases hQ : Q c
      · rw [ite_eq_left hQ]; exact hG c hcC
      · rw [ite_eq_right hQ]; by_cases hR : R c
        · rw [ite_eq_left hR]; exact hH c hcC
        · rw [ite_eq_right hR]; exact hI c hcC
  refine ⟨f, mk_isPartFunc hf hsub hrng,
    fun c hcC => by rw [hdom, hA c]; exact ⟨fun h => h.2, fun h => ⟨hcC, h⟩⟩,
    fun c hcC hcf => ?_⟩
  have ⟨hPQ, hPR, hPS, hQR, hQS, hRS⟩ := hdisj c hcC
  rw [happ c (hdom ▸ hcf)]; unfold val
  exact ⟨fun hP => ite_eq_left hP,
         fun hQ => by rw [ite_eq_right (fun hP => hPQ hP hQ), ite_eq_left hQ],
         fun hR => by rw [ite_eq_right (fun hP => hPR hP hR), ite_eq_right (fun hQ => hQR hQ hR), ite_eq_left hR],
         fun hS => by rw [ite_eq_right (fun hP => hPS hP hS), ite_eq_right (fun hQ => hQS hQ hS), ite_eq_right (fun hR => hRS hR hS)]⟩

/-- SCHEME1:sch 12 (PartFuncExS2) — Piecewise partial function on arbitrary sets X, Y with 2 disjoint guards. -/
theorem sch12_PartFuncExS2 {X Y : TarskiSet.{u}} {P Q : TarskiSet.{u} → Prop} {F G : TarskiSet.{u} → TarskiSet.{u}}
    (hdisj : ∀ x, x ∈ X → P x → ¬ Q x)
    (hF : ∀ x, x ∈ X → P x → F x ∈ Y) (hG : ∀ x, x ∈ X → Q x → G x ∈ Y) :
    ∃ f, PARTFUN1.isPartFunc f X Y ∧
      (∀ x, x ∈ RELAT_1.dom f ↔ x ∈ X ∧ (P x ∨ Q x)) ∧
      (∀ x, x ∈ RELAT_1.dom f → (P x → FUNCT_1.apply f x = F x) ∧ (Q x → FUNCT_1.apply f x = G x)) := by
  obtain ⟨A, hA⟩ := XBOOLE_0.sch_separation X (fun x => P x ∨ Q x)
  let val (x : TarskiSet.{u}) : TarskiSet.{u} := if P x then F x else G x
  obtain ⟨f, hf, hdom, happ⟩ := FUNCT_1.sch_Lambda A val
  have hsub : RELAT_1.dom f ⊆ X := fun x hx => ((hA x).mp (hdom ▸ hx)).1
  have hrng : RELAT_1.rng f ⊆ Y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    have ⟨hxX, hPQ⟩ := (hA x).mp (hdom ▸ hx)
    rw [happ x (hdom ▸ hx)]; unfold val
    by_cases hP : P x
    · rw [ite_eq_left hP]; exact hF x hxX hP
    · rw [ite_eq_right hP]; exact hG x hxX (hPQ.resolve_left hP)
  refine ⟨f, mk_isPartFunc hf hsub hrng, fun x => by rw [hdom, hA x], fun x hxf => ?_⟩
  have hxX := ((hA x).mp (hdom ▸ hxf)).1
  rw [happ x (hdom ▸ hxf)]; unfold val
  exact ⟨fun hP => ite_eq_left hP, fun hQ => ite_eq_right (fun hP => hdisj x hxX hP hQ)⟩

/-- SCHEME1:sch 13 (PartFuncExS3) — Piecewise partial function on arbitrary sets X, Y with 3 disjoint guards. -/
theorem sch13_PartFuncExS3 {X Y : TarskiSet.{u}} {P Q R : TarskiSet.{u} → Prop} {F G H : TarskiSet.{u} → TarskiSet.{u}}
    (hdisj : ∀ x, x ∈ X → (P x → ¬ Q x) ∧ (P x → ¬ R x) ∧ (Q x → ¬ R x))
    (hF : ∀ x, x ∈ X → P x → F x ∈ Y) (hG : ∀ x, x ∈ X → Q x → G x ∈ Y) (hH : ∀ x, x ∈ X → R x → H x ∈ Y) :
    ∃ f, PARTFUN1.isPartFunc f X Y ∧
      (∀ x, x ∈ RELAT_1.dom f ↔ x ∈ X ∧ (P x ∨ Q x ∨ R x)) ∧
      (∀ x, x ∈ RELAT_1.dom f →
        (P x → FUNCT_1.apply f x = F x) ∧ (Q x → FUNCT_1.apply f x = G x) ∧ (R x → FUNCT_1.apply f x = H x)) := by
  obtain ⟨A, hA⟩ := XBOOLE_0.sch_separation X (fun x => P x ∨ Q x ∨ R x)
  let val (x : TarskiSet.{u}) : TarskiSet.{u} := if P x then F x else if Q x then G x else H x
  obtain ⟨f, hf, hdom, happ⟩ := FUNCT_1.sch_Lambda A val
  have hsub : RELAT_1.dom f ⊆ X := fun x hx => ((hA x).mp (hdom ▸ hx)).1
  have hrng : RELAT_1.rng f ⊆ Y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    have ⟨hxX, hPQR⟩ := (hA x).mp (hdom ▸ hx)
    rw [happ x (hdom ▸ hx)]; unfold val
    by_cases hP : P x
    · rw [ite_eq_left hP]; exact hF x hxX hP
    · rw [ite_eq_right hP]; by_cases hQ : Q x
      · rw [ite_eq_left hQ]; exact hG x hxX hQ
      · rw [ite_eq_right hQ]; exact hH x hxX ((hPQR.resolve_left hP).resolve_left hQ)
  refine ⟨f, mk_isPartFunc hf hsub hrng, fun x => by rw [hdom, hA x], fun x hxf => ?_⟩
  have ⟨hPQ, hPR, hQR⟩ := hdisj x ((hA x).mp (hdom ▸ hxf)).1
  rw [happ x (hdom ▸ hxf)]; unfold val
  exact ⟨fun hP => ite_eq_left hP,
         fun hQ => by rw [ite_eq_right (fun hP => hPQ hP hQ), ite_eq_left hQ],
         fun hR => by rw [ite_eq_right (fun hP => hPR hP hR), ite_eq_right (fun hQ => hQR hQ hR)]⟩

/-- SCHEME1:sch 14 (PartFuncExS4) — Piecewise partial function on arbitrary sets X, Y with 4 disjoint guards. -/
theorem sch14_PartFuncExS4 {X Y : TarskiSet.{u}} {P Q R S : TarskiSet.{u} → Prop} {F G H I : TarskiSet.{u} → TarskiSet.{u}}
    (hdisj : ∀ x, x ∈ X → (P x → ¬ Q x) ∧ (P x → ¬ R x) ∧ (P x → ¬ S x) ∧
      (Q x → ¬ R x) ∧ (Q x → ¬ S x) ∧ (R x → ¬ S x))
    (hF : ∀ x, x ∈ X → P x → F x ∈ Y) (hG : ∀ x, x ∈ X → Q x → G x ∈ Y)
    (hH : ∀ x, x ∈ X → R x → H x ∈ Y) (hI : ∀ x, x ∈ X → S x → I x ∈ Y) :
    ∃ f, PARTFUN1.isPartFunc f X Y ∧
      (∀ x, x ∈ RELAT_1.dom f ↔ x ∈ X ∧ (P x ∨ Q x ∨ R x ∨ S x)) ∧
      (∀ x, x ∈ RELAT_1.dom f →
        (P x → FUNCT_1.apply f x = F x) ∧ (Q x → FUNCT_1.apply f x = G x) ∧
        (R x → FUNCT_1.apply f x = H x) ∧ (S x → FUNCT_1.apply f x = I x)) := by
  obtain ⟨A, hA⟩ := XBOOLE_0.sch_separation X (fun x => P x ∨ Q x ∨ R x ∨ S x)
  let val (x : TarskiSet.{u}) : TarskiSet.{u} :=
    if P x then F x else if Q x then G x else if R x then H x else I x
  obtain ⟨f, hf, hdom, happ⟩ := FUNCT_1.sch_Lambda A val
  have hsub : RELAT_1.dom f ⊆ X := fun x hx => ((hA x).mp (hdom ▸ hx)).1
  have hrng : RELAT_1.rng f ⊆ Y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    have ⟨hxX, hPQRS⟩ := (hA x).mp (hdom ▸ hx)
    rw [happ x (hdom ▸ hx)]; unfold val
    by_cases hP : P x
    · rw [ite_eq_left hP]; exact hF x hxX hP
    · rw [ite_eq_right hP]; by_cases hQ : Q x
      · rw [ite_eq_left hQ]; exact hG x hxX hQ
      · rw [ite_eq_right hQ]; by_cases hR : R x
        · rw [ite_eq_left hR]; exact hH x hxX hR
        · rw [ite_eq_right hR]; exact hI x hxX (((hPQRS.resolve_left hP).resolve_left hQ).resolve_left hR)
  refine ⟨f, mk_isPartFunc hf hsub hrng, fun x => by rw [hdom, hA x], fun x hxf => ?_⟩
  have ⟨hPQ, hPR, hPS, hQR, hQS, hRS⟩ := hdisj x ((hA x).mp (hdom ▸ hxf)).1
  rw [happ x (hdom ▸ hxf)]; unfold val
  exact ⟨fun hP => ite_eq_left hP,
         fun hQ => by rw [ite_eq_right (fun hP => hPQ hP hQ), ite_eq_left hQ],
         fun hR => by rw [ite_eq_right (fun hP => hPR hP hR), ite_eq_right (fun hQ => hQR hQ hR), ite_eq_left hR],
         fun hS => by rw [ite_eq_right (fun hP => hPS hP hS), ite_eq_right (fun hQ => hQS hQ hS), ite_eq_right (fun hR => hRS hR hS)]⟩

/-- SCHEME1:sch 15 (PartFuncExCD2) — 2-variable piecewise partial function on [:C, D:] -> E with 2 disjoint guards. -/
theorem sch15_PartFuncExCD2 {C D E : TarskiSet.{u}} {P Q : TarskiSet.{u} → TarskiSet.{u} → Prop}
    {F G : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (_hC : C ≠ ∅) (_hD : D ≠ ∅) (_hE : E ≠ ∅)
    (hF : ∀ c d, c ∈ C → d ∈ D → F c d ∈ E) (hG : ∀ c d, c ∈ C → d ∈ D → G c d ∈ E)
    (hdisj : ∀ c d, c ∈ C → d ∈ D → P c d → ¬ Q c d) :
    ∃ f, PARTFUN1.isPartFunc f (ZFMISC_1.product C D) E ∧
      (∀ c d, c ∈ C → d ∈ D → (TARSKI.pair c d ∈ RELAT_1.dom f ↔ P c d ∨ Q c d)) ∧
      (∀ c d, c ∈ C → d ∈ D → TARSKI.pair c d ∈ RELAT_1.dom f →
        (P c d → FUNCT_1.apply f (TARSKI.pair c d) = F c d) ∧
        (Q c d → FUNCT_1.apply f (TARSKI.pair c d) = G c d)) := by
  let P' (z : TarskiSet.{u}) : Prop := P (XTUPLE_0.fst z) (XTUPLE_0.snd z)
  let Q' (z : TarskiSet.{u}) : Prop := Q (XTUPLE_0.fst z) (XTUPLE_0.snd z)
  let F' (z : TarskiSet.{u}) : TarskiSet.{u} := F (XTUPLE_0.fst z) (XTUPLE_0.snd z)
  let G' (z : TarskiSet.{u}) : TarskiSet.{u} := G (XTUPLE_0.fst z) (XTUPLE_0.snd z)
  obtain ⟨f, hpf, hdom, happ⟩ := sch12_PartFuncExS2 (X := ZFMISC_1.product C D) (Y := E)
    (P := P') (Q := Q') (F := F') (G := G')
    (fun z hz => by
      obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 C D z).mp hz
      simpa only [P', Q', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using hdisj c d hc hd)
    (fun z hz _ => by
      obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 C D z).mp hz
      simpa only [F', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using hF c d hc hd)
    (fun z hz _ => by
      obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 C D z).mp hz
      simpa only [G', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using hG c d hc hd)
  refine ⟨f, hpf, fun c d hc hd => ?_, fun c d _ _ hcd => ?_⟩
  · rw [hdom (TARSKI.pair c d)]
    simp only [P', Q', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact ⟨fun h => h.2, fun h => ⟨ZFMISC_1.th87.mpr ⟨hc, hd⟩, h⟩⟩
  · have h := happ (TARSKI.pair c d) hcd
    simpa only [P', Q', F', G', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using h

/-- SCHEME1:sch 16 (PartFuncExCD3) — 2-variable piecewise partial function on [:C, D:] -> E with 3 disjoint guards. -/
theorem sch16_PartFuncExCD3 {C D E : TarskiSet.{u}} {P Q R : TarskiSet.{u} → TarskiSet.{u} → Prop}
    {F G H : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (_hC : C ≠ ∅) (_hD : D ≠ ∅) (_hE : E ≠ ∅)
    (hF : ∀ c d, c ∈ C → d ∈ D → F c d ∈ E) (hG : ∀ c d, c ∈ C → d ∈ D → G c d ∈ E)
    (hH : ∀ c d, c ∈ C → d ∈ D → H c d ∈ E)
    (hdisj : ∀ c d, c ∈ C → d ∈ D → (P c d → ¬ Q c d) ∧ (P c d → ¬ R c d) ∧ (Q c d → ¬ R c d)) :
    ∃ f, PARTFUN1.isPartFunc f (ZFMISC_1.product C D) E ∧
      (∀ c d, c ∈ C → d ∈ D → (TARSKI.pair c d ∈ RELAT_1.dom f ↔ P c d ∨ Q c d ∨ R c d)) ∧
      (∀ c d, c ∈ C → d ∈ D → TARSKI.pair c d ∈ RELAT_1.dom f →
        (P c d → FUNCT_1.apply f (TARSKI.pair c d) = F c d) ∧
        (Q c d → FUNCT_1.apply f (TARSKI.pair c d) = G c d) ∧
        (R c d → FUNCT_1.apply f (TARSKI.pair c d) = H c d)) := by
  let P' (z : TarskiSet.{u}) : Prop := P (XTUPLE_0.fst z) (XTUPLE_0.snd z)
  let Q' (z : TarskiSet.{u}) : Prop := Q (XTUPLE_0.fst z) (XTUPLE_0.snd z)
  let R' (z : TarskiSet.{u}) : Prop := R (XTUPLE_0.fst z) (XTUPLE_0.snd z)
  let F' (z : TarskiSet.{u}) : TarskiSet.{u} := F (XTUPLE_0.fst z) (XTUPLE_0.snd z)
  let G' (z : TarskiSet.{u}) : TarskiSet.{u} := G (XTUPLE_0.fst z) (XTUPLE_0.snd z)
  let H' (z : TarskiSet.{u}) : TarskiSet.{u} := H (XTUPLE_0.fst z) (XTUPLE_0.snd z)
  obtain ⟨f, hpf, hdom, happ⟩ := sch13_PartFuncExS3 (X := ZFMISC_1.product C D) (Y := E)
    (P := P') (Q := Q') (R := R') (F := F') (G := G') (H := H')
    (fun z hz => by
      obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 C D z).mp hz
      simpa only [P', Q', R', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using hdisj c d hc hd)
    (fun z hz _ => by
      obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 C D z).mp hz
      simpa only [F', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using hF c d hc hd)
    (fun z hz _ => by
      obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 C D z).mp hz
      simpa only [G', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using hG c d hc hd)
    (fun z hz _ => by
      obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 C D z).mp hz
      simpa only [H', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using hH c d hc hd)
  refine ⟨f, hpf, fun c d hc hd => ?_, fun c d _ _ hcd => ?_⟩
  · rw [hdom (TARSKI.pair c d)]
    simp only [P', Q', R', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact ⟨fun h => h.2, fun h => ⟨ZFMISC_1.th87.mpr ⟨hc, hd⟩, h⟩⟩
  · have h := happ (TARSKI.pair c d) hcd
    simpa only [P', Q', R', F', G', H', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using h

/-- SCHEME1:sch 17 (PartFuncExCS2) — 2-variable piecewise partial function on arbitrary sets [:X, Y:] -> Z with 2 disjoint guards. -/
theorem sch17_PartFuncExCS2 {X Y Z : TarskiSet.{u}} {P Q : TarskiSet.{u} → TarskiSet.{u} → Prop}
    {F G : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hdisj : ∀ x y, x ∈ X → y ∈ Y → P x y → ¬ Q x y)
    (hF : ∀ x y, x ∈ X → y ∈ Y → P x y → F x y ∈ Z)
    (hG : ∀ x y, x ∈ X → y ∈ Y → Q x y → G x y ∈ Z) :
    ∃ f, PARTFUN1.isPartFunc f (ZFMISC_1.product X Y) Z ∧
      (∀ x y, TARSKI.pair x y ∈ RELAT_1.dom f ↔ x ∈ X ∧ y ∈ Y ∧ (P x y ∨ Q x y)) ∧
      (∀ x y, TARSKI.pair x y ∈ RELAT_1.dom f →
        (P x y → FUNCT_1.apply f (TARSKI.pair x y) = F x y) ∧
        (Q x y → FUNCT_1.apply f (TARSKI.pair x y) = G x y)) := by
  let P' (z : TarskiSet.{u}) : Prop := P (XTUPLE_0.fst z) (XTUPLE_0.snd z)
  let Q' (z : TarskiSet.{u}) : Prop := Q (XTUPLE_0.fst z) (XTUPLE_0.snd z)
  let F' (z : TarskiSet.{u}) : TarskiSet.{u} := F (XTUPLE_0.fst z) (XTUPLE_0.snd z)
  let G' (z : TarskiSet.{u}) : TarskiSet.{u} := G (XTUPLE_0.fst z) (XTUPLE_0.snd z)
  obtain ⟨f, hpf, hdom, happ⟩ := sch12_PartFuncExS2 (X := ZFMISC_1.product X Y) (Y := Z)
    (P := P') (Q := Q') (F := F') (G := G')
    (fun z hz => by
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 X Y z).mp hz
      simpa only [P', Q', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using hdisj x y hx hy)
    (fun z hz hP => by
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 X Y z).mp hz
      simp only [P', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hP
      simpa only [F', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using hF x y hx hy hP)
    (fun z hz hQ => by
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 X Y z).mp hz
      simp only [Q', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hQ
      simpa only [G', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using hG x y hx hy hQ)
  refine ⟨f, hpf, fun x y => ?_, fun x y hxy => ?_⟩
  · rw [hdom (TARSKI.pair x y), ZFMISC_1.th87]
    simp only [P', Q', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, and_assoc]
  · have h := happ (TARSKI.pair x y) hxy
    simpa only [P', Q', F', G', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using h

/-- SCHEME1:sch 18 (PartFuncExCS3) — 2-variable piecewise partial function on arbitrary sets [:X, Y:] -> Z with 3 disjoint guards. -/
theorem sch18_PartFuncExCS3 {X Y Z : TarskiSet.{u}} {P Q R : TarskiSet.{u} → TarskiSet.{u} → Prop}
    {F G H : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hdisj : ∀ x y, x ∈ X → y ∈ Y → (P x y → ¬ Q x y) ∧ (P x y → ¬ R x y) ∧ (Q x y → ¬ R x y))
    (hF : ∀ x y, x ∈ X → y ∈ Y → P x y → F x y ∈ Z)
    (hG : ∀ x y, x ∈ X → y ∈ Y → Q x y → G x y ∈ Z)
    (hH : ∀ x y, x ∈ X → y ∈ Y → R x y → H x y ∈ Z) :
    ∃ f, PARTFUN1.isPartFunc f (ZFMISC_1.product X Y) Z ∧
      (∀ x y, TARSKI.pair x y ∈ RELAT_1.dom f ↔ x ∈ X ∧ y ∈ Y ∧ (P x y ∨ Q x y ∨ R x y)) ∧
      (∀ x y, TARSKI.pair x y ∈ RELAT_1.dom f →
        (P x y → FUNCT_1.apply f (TARSKI.pair x y) = F x y) ∧
        (Q x y → FUNCT_1.apply f (TARSKI.pair x y) = G x y) ∧
        (R x y → FUNCT_1.apply f (TARSKI.pair x y) = H x y)) := by
  let P' (z : TarskiSet.{u}) : Prop := P (XTUPLE_0.fst z) (XTUPLE_0.snd z)
  let Q' (z : TarskiSet.{u}) : Prop := Q (XTUPLE_0.fst z) (XTUPLE_0.snd z)
  let R' (z : TarskiSet.{u}) : Prop := R (XTUPLE_0.fst z) (XTUPLE_0.snd z)
  let F' (z : TarskiSet.{u}) : TarskiSet.{u} := F (XTUPLE_0.fst z) (XTUPLE_0.snd z)
  let G' (z : TarskiSet.{u}) : TarskiSet.{u} := G (XTUPLE_0.fst z) (XTUPLE_0.snd z)
  let H' (z : TarskiSet.{u}) : TarskiSet.{u} := H (XTUPLE_0.fst z) (XTUPLE_0.snd z)
  obtain ⟨f, hpf, hdom, happ⟩ := sch13_PartFuncExS3 (X := ZFMISC_1.product X Y) (Y := Z)
    (P := P') (Q := Q') (R := R') (F := F') (G := G') (H := H')
    (fun z hz => by
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 X Y z).mp hz
      simpa only [P', Q', R', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using hdisj x y hx hy)
    (fun z hz hP => by
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 X Y z).mp hz
      simp only [P', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hP
      simpa only [F', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using hF x y hx hy hP)
    (fun z hz hQ => by
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 X Y z).mp hz
      simp only [Q', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hQ
      simpa only [G', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using hG x y hx hy hQ)
    (fun z hz hR => by
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 X Y z).mp hz
      simp only [R', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hR
      simpa only [H', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using hH x y hx hy hR)
  refine ⟨f, hpf, fun x y => ?_, fun x y hxy => ?_⟩
  · rw [hdom (TARSKI.pair x y), ZFMISC_1.th87]
    simp only [P', Q', R', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, and_assoc]
  · have h := happ (TARSKI.pair x y) hxy
    simpa only [P', Q', R', F', G', H', XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using h

/-- SCHEME1:sch 19 (ExFuncD3) — Total function on C -> D with 3 disjoint exhaustive guards. -/
theorem sch19_ExFuncD3 {C D : TarskiSet.{u}} {P Q R : TarskiSet.{u} → Prop} {F G H : TarskiSet.{u} → TarskiSet.{u}}
    (hC : C ≠ ∅) (hD : D ≠ ∅)
    (hF : ∀ c, c ∈ C → F c ∈ D) (hG : ∀ c, c ∈ C → G c ∈ D) (hH : ∀ c, c ∈ C → H c ∈ D)
    (hdisj : ∀ c, c ∈ C → (P c → ¬ Q c) ∧ (P c → ¬ R c) ∧ (Q c → ¬ R c))
    (hexh : ∀ c, c ∈ C → P c ∨ Q c ∨ R c) :
    ∃ f, FUNCT_2.isFunctionOf f C D ∧
      ∀ c, c ∈ C → (P c → FUNCT_1.apply f c = F c) ∧ (Q c → FUNCT_1.apply f c = G c) ∧ (R c → FUNCT_1.apply f c = H c) := by
  obtain ⟨f, hpf, hdom, happ⟩ := sch9_PartFuncExD3 hC hD hF hG hH hdisj
  have hdom_eq : RELAT_1.dom f = C := TARSKI.th1 fun c =>
    ⟨fun hc => by obtain ⟨y, hy⟩ := (RELAT_1.dom_iff f c).mp hc; exact (ZFMISC_1.th87.mp (hpf.2 _ hy)).1,
     fun hcC => (hdom c hcC).mpr (hexh c hcC)⟩
  refine ⟨f, ⟨hpf, fun _ => hdom_eq, fun h => (hD h).elim⟩,
    fun c hcC => happ c hcC (hdom_eq.symm ▸ hcC)⟩

/-- SCHEME1:sch 20 (ExFuncD4) — Total function on C -> D with 4 disjoint exhaustive guards. -/
theorem sch20_ExFuncD4 {C D : TarskiSet.{u}} {P Q R S : TarskiSet.{u} → Prop} {F G H I : TarskiSet.{u} → TarskiSet.{u}}
    (hC : C ≠ ∅) (hD : D ≠ ∅)
    (hF : ∀ c, c ∈ C → F c ∈ D) (hG : ∀ c, c ∈ C → G c ∈ D)
    (hH : ∀ c, c ∈ C → H c ∈ D) (hI : ∀ c, c ∈ C → I c ∈ D)
    (hdisj : ∀ c, c ∈ C → (P c → ¬ Q c) ∧ (P c → ¬ R c) ∧ (P c → ¬ S c) ∧
      (Q c → ¬ R c) ∧ (Q c → ¬ S c) ∧ (R c → ¬ S c))
    (hexh : ∀ c, c ∈ C → P c ∨ Q c ∨ R c ∨ S c) :
    ∃ f, FUNCT_2.isFunctionOf f C D ∧
      ∀ c, c ∈ C →
        (P c → FUNCT_1.apply f c = F c) ∧ (Q c → FUNCT_1.apply f c = G c) ∧
        (R c → FUNCT_1.apply f c = H c) ∧ (S c → FUNCT_1.apply f c = I c) := by
  obtain ⟨f, hpf, hdom, happ⟩ := sch11_PartFuncExD4 hC hD hF hG hH hI hdisj
  have hdom_eq : RELAT_1.dom f = C := TARSKI.th1 fun c =>
    ⟨fun hc => by obtain ⟨y, hy⟩ := (RELAT_1.dom_iff f c).mp hc; exact (ZFMISC_1.th87.mp (hpf.2 _ hy)).1,
     fun hcC => (hdom c hcC).mpr (hexh c hcC)⟩
  refine ⟨f, ⟨hpf, fun _ => hdom_eq, fun h => (hD h).elim⟩,
    fun c hcC => happ c hcC (hdom_eq.symm ▸ hcC)⟩

/-- SCHEME1:sch 21 (FuncExCD2) — Total 2-variable function on [:C, D:] -> E by P / not P. -/
theorem sch21_FuncExCD2 {C D E : TarskiSet.{u}} {P : TarskiSet.{u} → TarskiSet.{u} → Prop}
    {F G : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hC : C ≠ ∅) (hD : D ≠ ∅) (hE : E ≠ ∅)
    (hF : ∀ c d, c ∈ C → d ∈ D → F c d ∈ E) (hG : ∀ c d, c ∈ C → d ∈ D → G c d ∈ E) :
    ∃ f, FUNCT_2.isFunctionOf f (ZFMISC_1.product C D) E ∧
      ∀ c d, c ∈ C → d ∈ D → TARSKI.pair c d ∈ RELAT_1.dom f →
        (P c d → FUNCT_1.apply f (TARSKI.pair c d) = F c d) ∧
        (¬ P c d → FUNCT_1.apply f (TARSKI.pair c d) = G c d) := by
  obtain ⟨f, hpf, hdom, happ⟩ := sch15_PartFuncExCD2 (Q := fun c d => ¬ P c d) hC hD hE hF hG (fun _ _ _ _ hP hnP => hnP hP)
  have hdom_eq : RELAT_1.dom f = ZFMISC_1.product C D := TARSKI.th1 fun z =>
    ⟨fun hz => by obtain ⟨y, hy⟩ := (RELAT_1.dom_iff f z).mp hz; exact (ZFMISC_1.th87.mp (hpf.2 _ hy)).1,
     fun hz => by
       obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 C D z).mp hz
       exact (hdom c d hc hd).mpr (Classical.em (P c d))⟩
  exact ⟨f, ⟨hpf, fun _ => hdom_eq, fun h => (hE h).elim⟩, happ⟩

/-- SCHEME1:sch 22 (FuncExCD3) — Total 2-variable function on [:C, D:] -> E with 3 disjoint exhaustive guards. -/
theorem sch22_FuncExCD3 {C D E : TarskiSet.{u}} {P Q R : TarskiSet.{u} → TarskiSet.{u} → Prop}
    {F G H : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hC : C ≠ ∅) (hD : D ≠ ∅) (hE : E ≠ ∅)
    (hF : ∀ c d, c ∈ C → d ∈ D → F c d ∈ E) (hG : ∀ c d, c ∈ C → d ∈ D → G c d ∈ E)
    (hH : ∀ c d, c ∈ C → d ∈ D → H c d ∈ E)
    (hdisj : ∀ c d, c ∈ C → d ∈ D → (P c d → ¬ Q c d) ∧ (P c d → ¬ R c d) ∧ (Q c d → ¬ R c d))
    (hexh : ∀ c d, c ∈ C → d ∈ D → P c d ∨ Q c d ∨ R c d) :
    ∃ f, FUNCT_2.isFunctionOf f (ZFMISC_1.product C D) E ∧
      (∀ c d, c ∈ C → d ∈ D → (TARSKI.pair c d ∈ RELAT_1.dom f ↔ P c d ∨ Q c d ∨ R c d)) ∧
      (∀ c d, c ∈ C → d ∈ D → TARSKI.pair c d ∈ RELAT_1.dom f →
        (P c d → FUNCT_1.apply f (TARSKI.pair c d) = F c d) ∧
        (Q c d → FUNCT_1.apply f (TARSKI.pair c d) = G c d) ∧
        (R c d → FUNCT_1.apply f (TARSKI.pair c d) = H c d)) := by
  obtain ⟨f, hpf, hdom, happ⟩ := sch16_PartFuncExCD3 hC hD hE hF hG hH hdisj
  have hdom_eq : RELAT_1.dom f = ZFMISC_1.product C D := TARSKI.th1 fun z =>
    ⟨fun hz => by obtain ⟨y, hy⟩ := (RELAT_1.dom_iff f z).mp hz; exact (ZFMISC_1.th87.mp (hpf.2 _ hy)).1,
     fun hz => by
       obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 C D z).mp hz
       exact (hdom c d hc hd).mpr (hexh c d hc hd)⟩
  exact ⟨f, ⟨hpf, fun _ => hdom_eq, fun h => (hE h).elim⟩, hdom, happ⟩

end SCHEME1
