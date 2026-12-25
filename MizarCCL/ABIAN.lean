module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELAT_2
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.FINSET_1
public import MizarCCL.EQREL_1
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
public import MizarCCL.NAT_D
public import MizarCCL.MEMBERED
public import MizarCCL.XXREAL_2
public import MizarCCL.FUNCT_7
public import MizarCCL.FUNCT_3
public import MizarCCL.XTUPLE_0

/-!
# ABIAN — Abian's Fixed Point Theorem

Faithful Lean 4 translation of MML article `ABIAN` (index 111) by Piotr Rudnicki
and Andrzej Trybulec (1997).

- 12 theorems (`th1`–`th12`, 0 canceled)
- 5 definitions (`isEven`/`isOdd`, `isAFixpointOf`, `withFixpoint`/`withoutFixpoints`,
  `isCovering`, `eqRel`), 3 redefinitions (`def2`, `iter_isFunctionOf`, `def4`)
- 21 registration clusters
- 0 schemes
-/

@[expose] public section

namespace ABIAN

open TARSKI XBOOLE_0

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

universe u

/-! ## Local helpers -/

private noncomputable def sep (X : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation X P)

private theorem mem_sep_iff {X : TarskiSet.{u}} {P : TarskiSet.{u} → Prop} {x : TarskiSet.{u}} :
    x ∈ sep X P ↔ x ∈ X ∧ P x :=
  Classical.choose_spec (XBOOLE_0.sch_separation X P) x

private theorem eq_of_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  TARSKI.th1 fun x => ⟨h1 x, h2 x⟩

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

private theorem nat_isInteger {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    INT_1.isInteger n :=
  (INT_1.def2 n).mpr (NUMBERS.lm5 n ((ORDINAL1.def12 n).mp hn))

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XREAL_0.isReal n :=
  (XREAL_0.def1 n).mpr (NUMBERS.NAT_sub_REAL n ((ORDINAL1.def12 n).mp hn))

private theorem zero_isInteger : INT_1.isInteger (∅ : TarskiSet.{u}) := nat_isInteger zero_isNatural
private theorem one_isInteger : INT_1.isInteger (FUNCT_3.one : TarskiSet.{u}) := nat_isInteger one_isNatural
private theorem two_isInteger : INT_1.isInteger (XCMPLX_1.two : TarskiSet.{u}) := nat_isInteger two_isNatural

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := nat_isReal zero_isNatural
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := nat_isReal one_isNatural
private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) := nat_isReal two_isNatural

private theorem re {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XXREAL_0.isExtReal a :=
  XXREAL_0.real_isExtReal ha

private theorem rc {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XCMPLX_0.isComplex a :=
  XREAL_0.real_isComplex ha

private theorem int_isReal {i : TarskiSet.{u}} (hi : INT_1.isInteger i) : XREAL_0.isReal i :=
  INT_1.integer_isReal hi

private theorem int_isComplex {i : TarskiSet.{u}} (hi : INT_1.isInteger i) : XCMPLX_0.isComplex i :=
  rc (int_isReal hi)

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XCMPLX_0.isComplex n :=
  rc (nat_isReal hn)

private theorem zero_isComplex : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) := rc zero_isReal
private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) := rc one_isReal
private theorem two_isComplex : XCMPLX_0.isComplex (XCMPLX_1.two : TarskiSet.{u}) := rc two_isReal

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

private theorem lt_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a <ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc h1.1 h2.1, fun h => h1.2 (le_antisymm_r ha hb h1.1 (h ▸ h2.1))⟩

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

private theorem two_ne_zero : (XCMPLX_1.two : TarskiSet.{u}) ≠ ∅ :=
  fun h => zero_lt_two.2 h.symm

private theorem add_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ ∅ = a := by
  rw [XCMPLX_0.add_real ha zero_isReal, ARYTM_0.th11 ha zero_isReal rfl]

private theorem zero_add_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) +ᶜ a = a := by
  rw [XCMPLX_0.add_comm zero_isComplex (rc ha), add_zero_r ha]

private theorem mul_one_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ FUNCT_3.one = a := by
  rw [XCMPLX_0.mul_real ha one_isReal, ARYTM_0.th19 ha one_isReal rfl]

private theorem mul_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ ∅ = ∅ := by
  rw [XCMPLX_0.mul_real ha zero_isReal, ARYTM_0.th12 ha zero_isReal rfl]

private theorem sub_add_cancel_c {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) : (a -ᶜ b) +ᶜ b = a :=
  (XCMPLX_1.th27 ha hb).symm

private theorem add_sub_cancel_c {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) : (a +ᶜ b) -ᶜ b = a :=
  (XCMPLX_1.th26 ha hb).symm

private theorem one_le_of_pos_nat {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hpos : (∅ : TarskiSet.{u}) <ᵉ n) : FUNCT_3.one ≤ᵉ n := by
  have h := INT_1.th7 zero_isInteger (nat_isInteger hn) hpos
  rwa [zero_add_r one_isReal] at h

private theorem sub_isNatural {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hle : b ≤ᵉ a) :
    ORDINAL1.isNatural (a -ᶜ b) :=
  (ORDINAL1.def12 _).mpr (INT_1.th5 (nat_isInteger ha) (nat_isInteger hb) hle)

private theorem funOf_dom {f E : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f E E) (hE : E ≠ ∅) :
    RELAT_1.dom f = E :=
  hf.2.1 hE

private theorem funOf_isFunctionLike {f A B : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f A B) :
    FUNCT_1.isFunctionLike f :=
  hf.1.1.2

private theorem relOf_isRelation {R X Y : TarskiSet.{u}} (hR : RELSET_1.isRelationOf R X Y) :
    RELAT_1.isRelation R := by
  intro z hz
  obtain ⟨a, b, _, _, rfl⟩ := (ZFMISC_1.def2 X Y z).mp (hR z hz)
  exact ⟨a, b, rfl⟩

private theorem funOf_isRelation {f A B : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f A B) :
    RELAT_1.isRelation f :=
  hf.1.1.1

private theorem dom_sub_of_relOf {R X Y : TarskiSet.{u}} (hR : RELSET_1.isRelationOf R X Y) :
    RELAT_1.dom R ⊆ X := by
  intro x hx
  obtain ⟨y, hp⟩ := (RELAT_1.dom_iff R x).mp hx
  exact (ZFMISC_1.th87.mp (hR _ hp)).1

private theorem misses_elim {X Y : TarskiSet.{u}} (h : XBOOLE_0.misses X Y)
    {x : TarskiSet.{u}} (hx : x ∈ X) (hy : x ∈ Y) : False := by
  have hmem : x ∈ X ∩ Y := (XBOOLE_0.def4 X Y x).mpr ⟨hx, hy⟩
  rw [h] at hmem
  exact (XBOOLE_0.empty_iff x).mp hmem

private theorem misses_intro {X Y : TarskiSet.{u}} (h : ∀ x, x ∈ X → x ∈ Y → False) :
    XBOOLE_0.misses X Y :=
  XBOOLE_0.misses_of fun hm => by
    obtain ⟨x, hx, hy⟩ := (XBOOLE_0.th3 X Y).mp hm
    exact h x hx hy

/-! ## Even and odd integers (`Def1`, `Def2`, `Th1`, `Th9`, `Th11`, `Th12`, registrations) -/

/-- `ABIAN:def 1` — `i is even` (`2 divides i`). -/
def isEven (i : TarskiSet.{u}) : Prop :=
  INT_1.divides XCMPLX_1.two i

/-- Antonym of `isEven`: `i is odd`. -/
def isOdd (i : TarskiSet.{u}) : Prop :=
  ¬ isEven i

theorem def1 (i : TarskiSet.{u}) : isEven i ↔ INT_1.divides XCMPLX_1.two i := Iff.rfl

/-- `ABIAN:Lm1` / `ABIAN:11` — `i is even ↔ ∃ j : Integer, i = 2 * j`. -/
theorem th11 {i : TarskiSet.{u}} (_hi : INT_1.isInteger i) :
    isEven i ↔ ∃ j, INT_1.isInteger j ∧ i = XCMPLX_1.two *ᶜ j := by
  unfold isEven
  rw [INT_1.def3]

/-- `ABIAN:def 2` (redefinition) — for `n ∈ NAT`, `n is even ↔ ∃ k ∈ NAT, n = 2 * k`. -/
theorem def2 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    isEven n ↔ ∃ k, ORDINAL1.isNatural k ∧ n = XCMPLX_1.two *ᶜ k := by
  rw [th11 (nat_isInteger hn)]
  constructor
  · rintro ⟨j, hj, hnj⟩
    have hrj := int_isReal hj
    have hjge : (∅ : TarskiSet.{u}) ≤ᵉ j := by
      rcases XXREAL_0.le_connected (re zero_isReal) (re hrj) with hge | hle
      · exact hge
      · by_cases hj0 : j = ∅
        · rw [hj0]; exact le_refl_r zero_isReal
        · have hjlt : j <ᵉ (∅ : TarskiSet.{u}) := ⟨hle, hj0⟩
          have hmul : j *ᶜ XCMPLX_1.two <ᵉ (∅ : TarskiSet.{u}) *ᶜ XCMPLX_1.two :=
            XREAL_1.th68 hrj zero_isReal two_isReal zero_lt_two hjlt
          rw [XCMPLX_0.mul_comm (rc hrj) two_isComplex,
              XCMPLX_0.mul_comm zero_isComplex two_isComplex,
              mul_zero_r two_isReal, ← hnj] at hmul
          exact (not_lt_of_le_r zero_isReal (nat_isReal hn) (NAT_1.th2 hn) hmul).elim
    exact ⟨j, (ORDINAL1.def12 j).mpr (INT_1.th3 hj hjge), hnj⟩
  · rintro ⟨k, hk, hnk⟩
    exact ⟨k, nat_isInteger hk, hnk⟩

/-- Registration: `0` is an even natural number (and even integer). -/
theorem zero_isEven : isEven (∅ : TarskiSet.{u}) := by
  rw [def2 zero_isNatural]
  exact ⟨∅, zero_isNatural, (mul_zero_r two_isReal).symm⟩

/-- Registration: `1` is an odd natural number (and odd integer). -/
theorem one_isOdd : isOdd (FUNCT_3.one : TarskiSet.{u}) := by
  intro hev
  obtain ⟨k, hk, hk1⟩ := (def2 one_isNatural).mp hev
  by_cases hk0 : k = ∅
  · rw [hk0, mul_zero_r two_isReal] at hk1
    exact zero_lt_one.2 hk1.symm
  · have hkpos : (∅ : TarskiSet.{u}) <ᵉ k := ⟨NAT_1.th2 hk, fun h => hk0 h.symm⟩
    have h1le : FUNCT_3.one ≤ᵉ k := one_le_of_pos_nat hk hkpos
    have h2le : FUNCT_3.one *ᶜ XCMPLX_1.two ≤ᵉ k *ᶜ XCMPLX_1.two :=
      XREAL_1.th64 one_isReal (nat_isReal hk) two_isReal h1le zero_lt_two.1
    rw [XCMPLX_0.mul_comm one_isComplex two_isComplex,
        XCMPLX_0.mul_comm (nat_isComplex hk) two_isComplex,
        mul_one_r two_isReal, ← hk1] at h2le
    have h1lt2 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
      rw [two_eq_one_add_one]
      exact XREAL_1.th29 one_isReal one_isReal zero_lt_one
    exact not_lt_of_le_r two_isReal one_isReal h2le h1lt2

/-- Registration: `2 * i` is even for any integer `i`. -/
theorem two_mul_isEven {i : TarskiSet.{u}} (hi : INT_1.isInteger i) :
    isEven (XCMPLX_1.two *ᶜ i) :=
  (th11 (INT_1.mul_isInteger two_isInteger hi)).mpr ⟨i, hi, rfl⟩

/-- `ABIAN:1` (`Th1`) — `i is odd ↔ ∃ j : Integer, i = 2 * j + 1`. -/
theorem th1 {i : TarskiSet.{u}} (hi : INT_1.isInteger i) :
    isOdd i ↔ ∃ j, INT_1.isInteger j ∧ i = XCMPLX_1.two *ᶜ j +ᶜ FUNCT_3.one := by
  constructor
  · intro hodd
    have hdiv := INT_1.th59 hi two_isInteger two_ne_zero
    have hq_int : INT_1.isInteger (INT_1.intDiv i XCMPLX_1.two) := INT_1.intDiv_isInteger i XCMPLX_1.two
    have hr_int : INT_1.isInteger (INT_1.intMod i XCMPLX_1.two) := INT_1.intMod_isInteger hi two_isInteger
    have hr_ge : (∅ : TarskiSet.{u}) ≤ᵉ INT_1.intMod i XCMPLX_1.two := INT_1.th57 hi two_isInteger zero_lt_two.1
    have hr_lt : INT_1.intMod i XCMPLX_1.two <ᵉ XCMPLX_1.two := INT_1.th58 hi two_isInteger zero_lt_two
    have hr_nat : ORDINAL1.isNatural (INT_1.intMod i XCMPLX_1.two) :=
      (ORDINAL1.def12 _).mpr (INT_1.th3 hr_int hr_ge)
    have hr_ne0 : INT_1.intMod i XCMPLX_1.two ≠ ∅ := by
      intro h0
      rw [h0, add_zero_r (XREAL_0.mul_isReal (int_isReal hq_int) two_isReal),
          XCMPLX_0.mul_comm (int_isComplex hq_int) two_isComplex] at hdiv
      exact hodd ((th11 hi).mpr ⟨INT_1.intDiv i XCMPLX_1.two, hq_int, hdiv⟩)
    have hr_ge1 : FUNCT_3.one ≤ᵉ INT_1.intMod i XCMPLX_1.two :=
      one_le_of_pos_nat hr_nat ⟨hr_ge, fun h => hr_ne0 h.symm⟩
    have hr_lt' : INT_1.intMod i XCMPLX_1.two <ᵉ FUNCT_3.one +ᶜ FUNCT_3.one :=
      two_eq_one_add_one ▸ hr_lt
    have hr_le1 : INT_1.intMod i XCMPLX_1.two ≤ᵉ FUNCT_3.one :=
      (NAT_1.th13 hr_nat one_isNatural).mp hr_lt'
    have hr_eq1 : INT_1.intMod i XCMPLX_1.two = FUNCT_3.one :=
      le_antisymm_r (nat_isReal hr_nat) one_isReal hr_le1 hr_ge1
    refine ⟨INT_1.intDiv i XCMPLX_1.two, hq_int, ?_⟩
    rw [hr_eq1, XCMPLX_0.mul_comm (int_isComplex hq_int) two_isComplex] at hdiv
    exact hdiv
  · rintro ⟨j, hj, hij⟩ hev
    obtain ⟨k, hk, hik⟩ := (th11 hi).mp hev
    have hkj_int : INT_1.isInteger (k -ᶜ j) := INT_1.sub_isInteger hk hj
    have h1eq : XCMPLX_1.two *ᶜ (k -ᶜ j) = FUNCT_3.one := by
      rw [XCMPLX_1.th40 two_isComplex (int_isComplex hk) (int_isComplex hj), ← hik, hij,
          XCMPLX_0.add_comm (XCMPLX_0.mul_isComplex two_isComplex (int_isComplex hj)) one_isComplex]
      exact add_sub_cancel_c one_isComplex (XCMPLX_0.mul_isComplex two_isComplex (int_isComplex hj))
    exact one_isOdd ((th11 one_isInteger).mpr ⟨k -ᶜ j, hkj_int, h1eq.symm⟩)

/-- Registration: `even + 1` is odd. -/
theorem even_add_one_isOdd {i : TarskiSet.{u}} (hi : INT_1.isInteger i) (hev : isEven i) :
    isOdd (i +ᶜ FUNCT_3.one) := by
  obtain ⟨j, hj, rfl⟩ := (th11 hi).mp hev
  exact (th1 (INT_1.add_isInteger hi one_isInteger)).mpr ⟨j, hj, rfl⟩

/-- Registration: `odd + 1` is even. -/
theorem odd_add_one_isEven {i : TarskiSet.{u}} (hi : INT_1.isInteger i) (hodd : isOdd i) :
    isEven (i +ᶜ FUNCT_3.one) := by
  obtain ⟨j, hj, rfl⟩ := (th1 hi).mp hodd
  refine (th11 (INT_1.add_isInteger hi one_isInteger)).mpr
    ⟨j +ᶜ FUNCT_3.one, INT_1.add_isInteger hj one_isInteger, ?_⟩
  rw [XCMPLX_1.th8 two_isComplex (int_isComplex hj) one_isComplex,
      mul_one_r two_isReal, two_eq_one_add_one,
      XCMPLX_1.th1 (XCMPLX_0.mul_isComplex (XCMPLX_0.add_isComplex one_isComplex one_isComplex) (int_isComplex hj))
        one_isComplex one_isComplex]

/-- Registration: `even - 1` is odd. -/
theorem even_sub_one_isOdd {i : TarskiSet.{u}} (hi : INT_1.isInteger i) (hev : isEven i) :
    isOdd (i -ᶜ FUNCT_3.one) := by
  obtain ⟨j, hj, rfl⟩ := (th11 hi).mp hev
  refine (th1 (INT_1.sub_isInteger hi one_isInteger)).mpr
    ⟨j -ᶜ FUNCT_3.one, INT_1.sub_isInteger hj one_isInteger, ?_⟩
  have h2j := XCMPLX_0.mul_isComplex two_isComplex (int_isComplex hj)
  have hstep : XCMPLX_1.two *ᶜ (j -ᶜ FUNCT_3.one) = XCMPLX_1.two *ᶜ j -ᶜ XCMPLX_1.two := by
    rw [XCMPLX_1.th40 two_isComplex (int_isComplex hj) one_isComplex, mul_one_r two_isReal]
  rw [hstep]
  have hsub : XCMPLX_1.two *ᶜ j -ᶜ XCMPLX_1.two = (XCMPLX_1.two *ᶜ j -ᶜ FUNCT_3.one) -ᶜ FUNCT_3.one :=
    (congrArg (XCMPLX_0.sub (XCMPLX_1.two *ᶜ j)) two_eq_one_add_one).trans
      (XCMPLX_1.th36 h2j one_isComplex one_isComplex)
  rw [hsub, sub_add_cancel_c (XCMPLX_0.sub_isComplex h2j one_isComplex) one_isComplex]

/-- Registration: `odd - 1` is even. -/
theorem odd_sub_one_isEven {i : TarskiSet.{u}} (hi : INT_1.isInteger i) (hodd : isOdd i) :
    isEven (i -ᶜ FUNCT_3.one) := by
  obtain ⟨j, hj, rfl⟩ := (th1 hi).mp hodd
  rw [add_sub_cancel_c (XCMPLX_0.mul_isComplex two_isComplex (int_isComplex hj)) one_isComplex]
  exact two_mul_isEven hj

/-- Registration: `even * j` is even. -/
theorem even_mul_isEven {i j : TarskiSet.{u}} (hi : INT_1.isInteger i) (hj : INT_1.isInteger j)
    (hev : isEven i) : isEven (i *ᶜ j) := by
  obtain ⟨k, hk, rfl⟩ := (th11 hi).mp hev
  refine (th11 (INT_1.mul_isInteger hi hj)).mpr ⟨k *ᶜ j, INT_1.mul_isInteger hk hj, ?_⟩
  exact (XCMPLX_1.th4 two_isComplex (int_isComplex hk) (int_isComplex hj)).symm

/-- Registration: `j * even` is even. -/
theorem mul_even_isEven {i j : TarskiSet.{u}} (hi : INT_1.isInteger i) (hj : INT_1.isInteger j)
    (hev : isEven i) : isEven (j *ᶜ i) := by
  rw [XCMPLX_0.mul_comm (int_isComplex hj) (int_isComplex hi)]
  exact even_mul_isEven hi hj hev

/-- Registration: `odd * odd` is odd. -/
theorem odd_mul_odd_isOdd {i j : TarskiSet.{u}} (hi : INT_1.isInteger i) (hj : INT_1.isInteger j)
    (hoi : isOdd i) (hoj : isOdd j) : isOdd (i *ᶜ j) := by
  obtain ⟨k, hk, rfl⟩ := (th1 hi).mp hoi
  obtain ⟨l, hl, rfl⟩ := (th1 hj).mp hoj
  have hck := int_isComplex hk
  have hcl := int_isComplex hl
  have hc2k := XCMPLX_0.mul_isComplex two_isComplex hck
  have hc2l := XCMPLX_0.mul_isComplex two_isComplex hcl
  have hkl := XCMPLX_0.mul_isComplex hck hcl
  have h2kl := XCMPLX_0.mul_isComplex two_isComplex hkl
  have h2k_r := XREAL_0.mul_isReal two_isReal (int_isReal hk)
  have h2l_r := XREAL_0.mul_isReal two_isReal (int_isReal hl)
  refine (th1 (INT_1.mul_isInteger hi hj)).mpr
    ⟨XCMPLX_1.two *ᶜ (k *ᶜ l) +ᶜ k +ᶜ l,
     INT_1.add_isInteger (INT_1.add_isInteger (INT_1.mul_isInteger two_isInteger (INT_1.mul_isInteger hk hl)) hk) hl, ?_⟩
  rw [XCMPLX_1.th8 (XCMPLX_0.add_isComplex hc2k one_isComplex) hc2l one_isComplex,
      mul_one_r (XREAL_0.add_isReal h2k_r one_isReal),
      XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex hc2k one_isComplex) hc2l,
      XCMPLX_1.th8 hc2l hc2k one_isComplex,
      mul_one_r h2l_r]
  rw [XCMPLX_1.th8 two_isComplex (XCMPLX_0.add_isComplex h2kl hck) hcl,
      XCMPLX_1.th8 two_isComplex h2kl hck]
  have hterm : (XCMPLX_1.two *ᶜ l) *ᶜ (XCMPLX_1.two *ᶜ k) = XCMPLX_1.two *ᶜ (XCMPLX_1.two *ᶜ (k *ᶜ l)) := by
    rw [XCMPLX_0.mul_comm hc2l hc2k,
        ← XCMPLX_1.th4 two_isComplex hck hc2l,
        XCMPLX_0.mul_comm hck hc2l,
        ← XCMPLX_1.th4 two_isComplex hcl hck,
        XCMPLX_0.mul_comm hcl hck]
  rw [hterm]
  have hA := XCMPLX_0.mul_isComplex two_isComplex h2kl
  rw [XCMPLX_1.th1 (XCMPLX_0.add_isComplex hA hc2l) hc2k one_isComplex]
  congr 1
  rw [← XCMPLX_1.th1 hA hc2l hc2k, XCMPLX_0.add_comm hc2l hc2k, XCMPLX_1.th1 hA hc2k hc2l]

/-- Registration: `even + even` is even. -/
theorem even_add_even_isEven {i j : TarskiSet.{u}} (hi : INT_1.isInteger i) (hj : INT_1.isInteger j)
    (hei : isEven i) (hej : isEven j) : isEven (i +ᶜ j) := by
  obtain ⟨k, hk, rfl⟩ := (th11 hi).mp hei
  obtain ⟨l, hl, rfl⟩ := (th11 hj).mp hej
  refine (th11 (INT_1.add_isInteger hi hj)).mpr ⟨k +ᶜ l, INT_1.add_isInteger hk hl, ?_⟩
  exact (XCMPLX_1.th8 two_isComplex (int_isComplex hk) (int_isComplex hl)).symm

/-- Registration: `even + odd` is odd. -/
theorem even_add_odd_isOdd {i j : TarskiSet.{u}} (hi : INT_1.isInteger i) (hj : INT_1.isInteger j)
    (hei : isEven i) (hoj : isOdd j) : isOdd (i +ᶜ j) := by
  obtain ⟨k, hk, rfl⟩ := (th11 hi).mp hei
  obtain ⟨l, hl, rfl⟩ := (th1 hj).mp hoj
  refine (th1 (INT_1.add_isInteger hi hj)).mpr ⟨k +ᶜ l, INT_1.add_isInteger hk hl, ?_⟩
  rw [XCMPLX_1.th8 two_isComplex (int_isComplex hk) (int_isComplex hl),
      XCMPLX_1.th1 (XCMPLX_0.mul_isComplex two_isComplex (int_isComplex hk))
        (XCMPLX_0.mul_isComplex two_isComplex (int_isComplex hl)) one_isComplex]

/-- Registration: `odd + even` is odd. -/
theorem odd_add_even_isOdd {i j : TarskiSet.{u}} (hi : INT_1.isInteger i) (hj : INT_1.isInteger j)
    (hoi : isOdd i) (hej : isEven j) : isOdd (i +ᶜ j) := by
  rw [XCMPLX_0.add_comm (int_isComplex hi) (int_isComplex hj)]
  exact even_add_odd_isOdd hj hi hej hoi

/-- Registration: `odd + odd` is even. -/
theorem odd_add_odd_isEven {i j : TarskiSet.{u}} (hi : INT_1.isInteger i) (hj : INT_1.isInteger j)
    (hoi : isOdd i) (hoj : isOdd j) : isEven (i +ᶜ j) := by
  obtain ⟨k, hk, rfl⟩ := (th1 hi).mp hoi
  obtain ⟨l, hl, rfl⟩ := (th1 hj).mp hoj
  have hc2k := XCMPLX_0.mul_isComplex two_isComplex (int_isComplex hk)
  have hc2l := XCMPLX_0.mul_isComplex two_isComplex (int_isComplex hl)
  refine (th11 (INT_1.add_isInteger hi hj)).mpr
    ⟨k +ᶜ l +ᶜ FUNCT_3.one, INT_1.add_isInteger (INT_1.add_isInteger hk hl) one_isInteger, ?_⟩
  rw [XCMPLX_1.th8 two_isComplex (XCMPLX_0.add_isComplex (int_isComplex hk) (int_isComplex hl)) one_isComplex,
      XCMPLX_1.th8 two_isComplex (int_isComplex hk) (int_isComplex hl),
      mul_one_r two_isReal]
  calc (XCMPLX_1.two *ᶜ k +ᶜ FUNCT_3.one) +ᶜ (XCMPLX_1.two *ᶜ l +ᶜ FUNCT_3.one)
      = XCMPLX_1.two *ᶜ k +ᶜ (FUNCT_3.one +ᶜ (XCMPLX_1.two *ᶜ l +ᶜ FUNCT_3.one)) :=
        (XCMPLX_1.th1 hc2k one_isComplex (XCMPLX_0.add_isComplex hc2l one_isComplex)).symm
    _ = XCMPLX_1.two *ᶜ k +ᶜ ((FUNCT_3.one +ᶜ XCMPLX_1.two *ᶜ l) +ᶜ FUNCT_3.one) := by
        rw [XCMPLX_1.th1 one_isComplex hc2l one_isComplex]
    _ = XCMPLX_1.two *ᶜ k +ᶜ ((XCMPLX_1.two *ᶜ l +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) := by
        rw [XCMPLX_0.add_comm one_isComplex hc2l]
    _ = XCMPLX_1.two *ᶜ k +ᶜ (XCMPLX_1.two *ᶜ l +ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one)) := by
        rw [← XCMPLX_1.th1 hc2l one_isComplex one_isComplex]
    _ = (XCMPLX_1.two *ᶜ k +ᶜ XCMPLX_1.two *ᶜ l) +ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) :=
        XCMPLX_1.th1 hc2k hc2l (XCMPLX_0.add_isComplex one_isComplex one_isComplex)
    _ = (XCMPLX_1.two *ᶜ k +ᶜ XCMPLX_1.two *ᶜ l) +ᶜ XCMPLX_1.two := by
        rw [← two_eq_one_add_one]

/-- Registration: `even - odd` is odd. -/
theorem even_sub_odd_isOdd {i j : TarskiSet.{u}} (hi : INT_1.isInteger i) (hj : INT_1.isInteger j)
    (hei : isEven i) (hoj : isOdd j) : isOdd (i -ᶜ j) := by
  have heq : (i -ᶜ j) +ᶜ j = i := sub_add_cancel_c (int_isComplex hi) (int_isComplex hj)
  intro hev
  exact even_add_odd_isOdd (INT_1.sub_isInteger hi hj) hj hev hoj (heq.symm ▸ hei)

/-- Registration: `odd - even` is odd. -/
theorem odd_sub_even_isOdd {i j : TarskiSet.{u}} (hi : INT_1.isInteger i) (hj : INT_1.isInteger j)
    (hoi : isOdd i) (hej : isEven j) : isOdd (i -ᶜ j) := by
  have heq : (i -ᶜ j) +ᶜ j = i := sub_add_cancel_c (int_isComplex hi) (int_isComplex hj)
  intro hev
  exact hoi (heq ▸ even_add_even_isEven (INT_1.sub_isInteger hi hj) hj hev hej)

/-- Registration: `odd - odd` is even. -/
theorem odd_sub_odd_isEven {i j : TarskiSet.{u}} (hi : INT_1.isInteger i) (hj : INT_1.isInteger j)
    (hoi : isOdd i) (hoj : isOdd j) : isEven (i -ᶜ j) :=
  Classical.byContradiction fun hodd => by
    have heq : (i -ᶜ j) +ᶜ j = i := sub_add_cancel_c (int_isComplex hi) (int_isComplex hj)
    exact hoi (heq ▸ odd_add_odd_isEven (INT_1.sub_isInteger hi hj) hj hodd hoj)

/-- Registration: `even - even` is even. -/
theorem even_sub_even_isEven {i j : TarskiSet.{u}} (hi : INT_1.isInteger i) (hj : INT_1.isInteger j)
    (hei : isEven i) (hej : isEven j) : isEven (i -ᶜ j) :=
  Classical.byContradiction fun hodd => by
    have heq : (i -ᶜ j) +ᶜ j = i := sub_add_cancel_c (int_isComplex hi) (int_isComplex hj)
    exact odd_add_even_isOdd (INT_1.sub_isInteger hi hj) hj hodd hej (heq.symm ▸ hei)

/-- Registration: `even + 2` is even. -/
theorem even_add_two_isEven {m : TarskiSet.{u}} (hm : INT_1.isInteger m) (hem : isEven m) :
    isEven (m +ᶜ XCMPLX_1.two) :=
  even_add_even_isEven hm two_isInteger hem
    (by rw [← mul_one_r two_isReal]; exact two_mul_isEven one_isInteger)

/-- Registration: `odd + 2` is odd. -/
theorem odd_add_two_isOdd {m : TarskiSet.{u}} (hm : INT_1.isInteger m) (hom : isOdd m) :
    isOdd (m +ᶜ XCMPLX_1.two) :=
  odd_add_even_isOdd hm two_isInteger hom
    (by rw [← mul_one_r two_isReal]; exact two_mul_isEven one_isInteger)

/-- `ABIAN:9` — for `n : Nat`, `n is odd ↔ ∃ k : Nat, n = 2 * k + 1`. -/
theorem th9 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    isOdd n ↔ ∃ k, ORDINAL1.isNatural k ∧ n = XCMPLX_1.two *ᶜ k +ᶜ FUNCT_3.one := by
  rw [th1 (nat_isInteger hn)]
  constructor
  · rintro ⟨j, hj, hnj⟩
    have hrj := int_isReal hj
    have hjge : (∅ : TarskiSet.{u}) ≤ᵉ j := by
      rcases XXREAL_0.le_connected (re zero_isReal) (re hrj) with hge | hle
      · exact hge
      · by_cases hj0 : j = ∅
        · rw [hj0]; exact le_refl_r zero_isReal
        · have hjlt : j <ᵉ (∅ : TarskiSet.{u}) := ⟨hle, hj0⟩
          have hle_m1 : j ≤ᵉ (∅ : TarskiSet.{u}) -ᶜ FUNCT_3.one := INT_1.th52 hj zero_isInteger hjlt
          have hrm1 := XREAL_0.sub_isReal zero_isReal one_isReal
          have h1 : j *ᶜ XCMPLX_1.two ≤ᵉ ((∅ : TarskiSet.{u}) -ᶜ FUNCT_3.one) *ᶜ XCMPLX_1.two :=
            XREAL_1.th64 hrj hrm1 two_isReal hle_m1 zero_lt_two.1
          rw [XCMPLX_0.mul_comm (rc hrj) two_isComplex,
              XCMPLX_0.mul_comm (rc hrm1) two_isComplex] at h1
          have h2 : XCMPLX_1.two *ᶜ j +ᶜ FUNCT_3.one ≤ᵉ
              XCMPLX_1.two *ᶜ ((∅ : TarskiSet.{u}) -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one :=
            (XREAL_1.th6 (XREAL_0.mul_isReal two_isReal hrj) (XREAL_0.mul_isReal two_isReal hrm1)
              one_isReal).mp h1
          have h3 : XCMPLX_1.two *ᶜ ((∅ : TarskiSet.{u}) -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one =
              (∅ : TarskiSet.{u}) -ᶜ FUNCT_3.one := by
            have ha : XCMPLX_1.two *ᶜ ((∅ : TarskiSet.{u}) -ᶜ FUNCT_3.one) = (∅ : TarskiSet.{u}) -ᶜ XCMPLX_1.two := by
              rw [XCMPLX_1.th40 two_isComplex zero_isComplex one_isComplex,
                  mul_zero_r two_isReal, mul_one_r two_isReal]
            rw [ha]
            have hb : (∅ : TarskiSet.{u}) -ᶜ XCMPLX_1.two = ((∅ : TarskiSet.{u}) -ᶜ FUNCT_3.one) -ᶜ FUNCT_3.one :=
              (congrArg (XCMPLX_0.sub (∅ : TarskiSet.{u})) two_eq_one_add_one).trans
                (XCMPLX_1.th36 zero_isComplex one_isComplex one_isComplex)
            rw [hb, sub_add_cancel_c (XCMPLX_0.sub_isComplex zero_isComplex one_isComplex) one_isComplex]
          rw [h3, ← hnj] at h2
          have hm1_lt0 : ((∅ : TarskiSet.{u}) -ᶜ FUNCT_3.one) <ᵉ ∅ :=
            XREAL_1.th49 zero_isReal one_isReal zero_lt_one
          have hn_lt0 : n <ᵉ ∅ :=
            ⟨le_trans_r (nat_isReal hn) hrm1 zero_isReal h2 hm1_lt0.1,
             fun h => hm1_lt0.2 (le_antisymm_r hrm1 zero_isReal hm1_lt0.1 (h ▸ h2))⟩
          exact (not_lt_of_le_r zero_isReal (nat_isReal hn) (NAT_1.th2 hn) hn_lt0).elim
    exact ⟨j, (ORDINAL1.def12 j).mpr (INT_1.th3 hj hjge), hnj⟩
  · rintro ⟨k, hk, hnk⟩
    exact ⟨k, nat_isInteger hk, hnk⟩

/-- `ABIAN:12` (`Th12`) — for odd natural number `n`, `1 ≤ n`. -/
theorem th12 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hodd : isOdd n) :
    FUNCT_3.one ≤ᵉ n := by
  have hne : n ≠ ∅ := fun h0 => hodd (h0 ▸ zero_isEven)
  exact one_le_of_pos_nat hn ⟨NAT_1.th2 hn, fun h => hne h.symm⟩

/-- Registration: odd integer is non-zero. -/
theorem odd_ne_zero {i : TarskiSet.{u}} (hodd : isOdd i) : i ≠ ∅ :=
  fun h0 => hodd (h0 ▸ zero_isEven)

/-! ## Iteration, fixpoints, and coverings (`Th2`–`Th5`, `Th10`, `Def3`–`Def6`) -/

/-- Redefinition: `iter(f, n)` is a `Function of E, E` for `f : Function of E, E`. -/
theorem iter_isFunctionOf {E f n : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f E E) (hn : ORDINAL1.isNatural n) :
    FUNCT_2.isFunctionOf (FUNCT_7.iter f n) E E :=
  FUNCT_7.th83 hf hn

/-- `ABIAN:2` (`Th2`) — for non-empty `S ⊆ NAT`, `0 ∈ S → min S = 0`. -/
theorem th2 {S : TarskiSet.{u}} (hS : S ⊆ NUMBERS.NAT) (h0 : (∅ : TarskiSet.{u}) ∈ S) :
    XXREAL_2.min S = ∅ := by
  have hmem : MEMBERED.isExtRealMembered S :=
    fun x hx => re (nat_isReal ((ORDINAL1.def12 x).mpr (hS x hx)))
  have hmin_ge : (∅ : TarskiSet.{u}) ≤ᵉ XXREAL_2.min S := by
    have hlb : XXREAL_2.isLowerBound S (∅ : TarskiSet.{u}) :=
      ⟨re zero_isReal, fun x hx => NAT_1.th2 ((ORDINAL1.def12 x).mpr (hS x hx))⟩
    exact (XXREAL_2.def4_spec hmem).2 (∅ : TarskiSet.{u}) hlb
  have hmin_le : XXREAL_2.min S ≤ᵉ ∅ :=
    (XXREAL_2.def4_spec hmem).1.2 (∅ : TarskiSet.{u}) h0
  exact XXREAL_0.th1 (XXREAL_2.def4_spec hmem).1.1 (re zero_isReal) hmin_le hmin_ge

/-- `ABIAN:3` (`Th3`) — for `f : Function of E, E` and `x ∈ E`, `iter(f, 0).x = x`. -/
theorem th3 {E f x : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f E E) (hx : x ∈ E) :
    FUNCT_1.apply (FUNCT_7.iter f ∅) x = x := by
  have hE : E ≠ ∅ := fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hx)
  have hdom : RELAT_1.dom f = E := funOf_dom hf hE
  have hxf : x ∈ RELAT_1.field f := by
    unfold RELAT_1.field
    exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl (hdom ▸ hx))
  rw [FUNCT_7.th68 f]
  exact FUNCT_1.id_apply hxf

/-- `ABIAN:10` — for `f : Function of A, A`, `x ∈ A`, `n : Nat`, `iter(f, n+1).x = f.(iter(f, n).x)`. -/
theorem th10 {A f x n : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f A A)
    (hx : x ∈ A) (hn : ORDINAL1.isNatural n) :
    FUNCT_1.apply (FUNCT_7.iter f (n +ᶜ FUNCT_3.one)) x =
      FUNCT_1.apply f (FUNCT_1.apply (FUNCT_7.iter f n) x) := by
  have hA : A ≠ ∅ := fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hx)
  have hf_rel : RELAT_1.isRelation f := funOf_isRelation hf
  have hiter_f : FUNCT_2.isFunctionOf (FUNCT_7.iter f n) A A := iter_isFunctionOf hf hn
  have hdom_iter : RELAT_1.dom (FUNCT_7.iter f n) = A := funOf_dom hiter_f hA
  rw [FUNCT_7.th69 f hn]
  exact FUNCT_1.th13 (funOf_isFunctionLike hiter_f) (funOf_isFunctionLike hf) (hdom_iter ▸ hx)

/-- `ABIAN:def 3` — `x is_a_fixpoint_of f`. -/
def isAFixpointOf (x f : TarskiSet.{u}) : Prop :=
  x ∈ RELAT_1.dom f ∧ x = FUNCT_1.apply f x

theorem def3 (x f : TarskiSet.{u}) :
    isAFixpointOf x f ↔ x ∈ RELAT_1.dom f ∧ x = FUNCT_1.apply f x := Iff.rfl

/-- `ABIAN:def 4` (redefinition) — for `f : Function of A, A` and `a ∈ A`, `a is_a_fixpoint_of f ↔ a = f.a`. -/
theorem def4 {A a f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f A A) (ha : a ∈ A) :
    isAFixpointOf a f ↔ a = FUNCT_1.apply f a := by
  have hA : A ≠ ∅ := fun h => (XBOOLE_0.empty_iff a).mp (h ▸ ha)
  have hdom : RELAT_1.dom f = A := funOf_dom hf hA
  exact ⟨fun h => h.2, fun h => ⟨hdom ▸ ha, h⟩⟩

/-- `ABIAN:def 5` — `f is with_fixpoint`. -/
def withFixpoint (f : TarskiSet.{u}) : Prop :=
  ∃ x, isAFixpointOf x f

/-- Antonym of `withFixpoint`: `f is without_fixpoints`. -/
def withoutFixpoints (f : TarskiSet.{u}) : Prop :=
  ¬ withFixpoint f

theorem def5 (f : TarskiSet.{u}) : withFixpoint f ↔ ∃ x, isAFixpointOf x f := Iff.rfl

/-- `ABIAN:def 6` — `x is covering` (for `x ∈ X`). -/
def isCovering (X x : TarskiSet.{u}) : Prop :=
  TARSKI.union x = TARSKI.union (TARSKI.union X)

theorem def6 (X x : TarskiSet.{u}) :
    isCovering X x ↔ TARSKI.union x = TARSKI.union (TARSKI.union X) := Iff.rfl

/-- `ABIAN:4` (`Th4`) — for a subset-family `sE` of `E`, `sE is covering ↔ union sE = E`. -/
theorem th4 (E sE : TarskiSet.{u}) :
    isCovering (ZFMISC_1.bool (ZFMISC_1.bool E)) sE ↔ TARSKI.union sE = E := by
  unfold isCovering
  rw [ZFMISC_1.th81, ZFMISC_1.th81]

/-- Registration: `{E}` is a non-empty finite covering subset-family of `E`. -/
theorem singleton_covering (E : TarskiSet.{u}) :
    SETFAM_1.isSubsetFamily (TARSKI.singleton E) E ∧
    TARSKI.singleton E ≠ ∅ ∧
    FINSET_1.isFinite (TARSKI.singleton E) ∧
    isCovering (ZFMISC_1.bool (ZFMISC_1.bool E)) (TARSKI.singleton E) := by
  refine ⟨?_, ?_, FINSET_1.singleton_isFinite E, ?_⟩
  · intro X hX
    rw [TARSKI.def1] at hX
    rw [ZFMISC_1.def1, hX]
  · intro h; exact (XBOOLE_0.empty_iff E).mp (h ▸ (TARSKI.def1 E E).mpr rfl)
  · rw [th4]; exact ZFMISC_1.th25

/-- `ABIAN:5` — if a covering family `sE` of `E` satisfies `X misses f.:X` for all `X ∈ sE`, then `f is without_fixpoints`. -/
theorem th5 {E f sE : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f E E)
    (hsE_cov : isCovering (ZFMISC_1.bool (ZFMISC_1.bool E)) sE)
    (hmiss : ∀ X, X ∈ sE → XBOOLE_0.misses X (RELAT_1.image f X)) :
    withoutFixpoints f := by
  rintro ⟨x, hxdom, hxeq⟩
  have hE : E ≠ ∅ := by
    intro h0
    have hsub : RELAT_1.dom f ⊆ E := dom_sub_of_relOf hf.1.2
    exact (XBOOLE_0.empty_iff x).mp (h0 ▸ hsub x hxdom)
  have hxE : x ∈ E := (funOf_dom hf hE) ▸ hxdom
  rw [← (th4 E sE).mp hsE_cov] at hxE
  obtain ⟨X, hxX, hXsE⟩ := (TARSKI.def4 sE x).mp hxE
  have hfx_img : FUNCT_1.apply f x ∈ RELAT_1.image f X :=
    (FUNCT_1.def6 (funOf_isFunctionLike hf)).mpr ⟨x, hxdom, hxX, rfl⟩
  rw [← hxeq] at hfx_img
  exact misses_elim (hmiss X hXsE) hxX hfx_img

/-! ## Orbit equivalence relation `=_f` (`Def7`, `Th6`, `Th7`) -/

/-- `ABIAN:def 7` — orbit equivalence relation `=_f` on `E`. -/
noncomputable def eqRel (E f : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.product E E) (fun p =>
    ∃ x y, p = TARSKI.pair x y ∧
      ∃ k l, ORDINAL1.isNatural k ∧ ORDINAL1.isNatural l ∧
        FUNCT_1.apply (FUNCT_7.iter f k) x = FUNCT_1.apply (FUNCT_7.iter f l) y))

/-- Specification `ABIAN:def 7`: `[x, y] ∈ =_f ↔ ∃ k l : Nat, iter(f,k).x = iter(f,l).y`. -/
theorem def7 {E f x y : TarskiSet.{u}} (hx : x ∈ E) (hy : y ∈ E) :
    TARSKI.pair x y ∈ eqRel E f ↔
      ∃ k l, ORDINAL1.isNatural k ∧ ORDINAL1.isNatural l ∧
        FUNCT_1.apply (FUNCT_7.iter f k) x = FUNCT_1.apply (FUNCT_7.iter f l) y := by
  unfold eqRel
  rw [Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.product E E) _)]
  constructor
  · rintro ⟨_, x', y', hp, hkl⟩
    obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 hp
    exact hkl
  · intro hkl
    exact ⟨ZFMISC_1.th87.mpr ⟨hx, hy⟩, x, y, rfl, hkl⟩

private theorem iter_add_apply {E f x m n : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f E E) (hx : x ∈ E)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    FUNCT_1.apply (FUNCT_7.iter f (m +ᶜ n)) x =
      FUNCT_1.apply (FUNCT_7.iter f m) (FUNCT_1.apply (FUNCT_7.iter f n) x) := by
  have hE : E ≠ ∅ := fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hx)
  have hf_rel : RELAT_1.isRelation f := funOf_isRelation hf
  have hiter_n : FUNCT_2.isFunctionOf (FUNCT_7.iter f n) E E := iter_isFunctionOf hf hn
  have hiter_m : FUNCT_2.isFunctionOf (FUNCT_7.iter f m) E E := iter_isFunctionOf hf hm
  have hdom_n : RELAT_1.dom (FUNCT_7.iter f n) = E := funOf_dom hiter_n hE
  rw [XCMPLX_0.add_comm (nat_isComplex hm) (nat_isComplex hn), ← FUNCT_7.th77 hf_rel hm hn]
  exact FUNCT_1.th13 (funOf_isFunctionLike hiter_n) (funOf_isFunctionLike hiter_m) (hdom_n ▸ hx)

private theorem iter_apply_mem {E f x n : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f E E) (hx : x ∈ E) (hn : ORDINAL1.isNatural n) :
    FUNCT_1.apply (FUNCT_7.iter f n) x ∈ E :=
  FUNCT_2.th5 (iter_isFunctionOf hf hn) (fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hx)) hx

/-- `eqRel E f` is an equivalence relation on `E`. -/
theorem eqRel_isEquivalenceRelation {E f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f E E) :
    EQREL_1.isEquivalenceRelation E (eqRel E f) := by
  have hrel : RELSET_1.isRelationOf (eqRel E f) E E := fun p hp =>
    ((Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.product E E) _)) p |>.mp hp).1
  have hdom : PARTFUN1.isTotal (eqRel E f) E := by
    apply eq_of_sub (dom_sub_of_relOf hrel)
    intro x hx
    exact (RELAT_1.dom_iff (eqRel E f) x).mpr ⟨x, (def7 hx hx).mpr ⟨∅, ∅, zero_isNatural, zero_isNatural, rfl⟩⟩
  have hsym : RELAT_2.isSymmetric (eqRel E f) := by
    intro x y _ _ hxy
    have ⟨hx, hy⟩ := EQREL_1.lm1 hrel hxy
    obtain ⟨k, l, hk, hl, heq⟩ := (def7 hx hy).mp hxy
    exact (def7 hy hx).mpr ⟨l, k, hl, hk, heq.symm⟩
  have htrans : RELAT_2.isTransitive (eqRel E f) := by
    intro x y z _ _ _ hxy hyz
    have ⟨hx, hy⟩ := EQREL_1.lm1 hrel hxy
    have ⟨_, hz⟩ := EQREL_1.lm1 hrel hyz
    obtain ⟨k, l, hk, hl, h1⟩ := (def7 hx hy).mp hxy
    obtain ⟨m, n, hm, hn, h2⟩ := (def7 hy hz).mp hyz
    refine (def7 hx hz).mpr ⟨m +ᶜ k, l +ᶜ n, NAT_1.add_isNatural hm hk, NAT_1.add_isNatural hl hn, ?_⟩
    rw [iter_add_apply hf hx hm hk, h1, ← iter_add_apply hf hy hm hl,
        XCMPLX_0.add_comm (nat_isComplex hm) (nat_isComplex hl),
        iter_add_apply hf hy hl hm, h2, ← iter_add_apply hf hz hl hn]
  exact ⟨hrel, hdom, hsym, htrans⟩

/-- `ABIAN:6` (`Th6`) — for `c ∈ Class =_f` and `e ∈ c`, `f.e ∈ c`. -/
theorem th6 {E f c e : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f E E)
    (hc : c ∈ EQREL_1.Classes E (eqRel E f)) (he : e ∈ c) :
    FUNCT_1.apply f e ∈ c := by
  have hEq := eqRel_isEquivalenceRelation hf
  obtain ⟨x0, hx0, rfl⟩ := (EQREL_1.def3 hEq).mp hc
  have heE : e ∈ E := ((ZFMISC_1.def1 E _).mp (EQREL_1.Classes_isSubsetFamily E (eqRel E f) _ hc)) e he
  have hE : E ≠ ∅ := fun h => (XBOOLE_0.empty_iff e).mp (h ▸ heE)
  have hfeE : FUNCT_1.apply f e ∈ E := FUNCT_2.th5 hf hE heE
  have hce : EQREL_1.Class (eqRel E f) x0 = EQREL_1.Class (eqRel E f) e :=
    (EQREL_1.th23 hEq hx0).mp he
  rw [hce]
  have hrel : TARSKI.pair (FUNCT_1.apply f e) e ∈ eqRel E f := by
    refine (def7 hfeE heE).mpr ⟨∅, FUNCT_3.one, zero_isNatural, one_isNatural, ?_⟩
    rw [th3 hf hfeE, FUNCT_7.th70 (funOf_isRelation hf)]
  exact (EQREL_1.th19 hEq.1 hEq.2.1 hEq.2.2.1).mpr hrel

/-- `ABIAN:7` (`Th7`) — for `c ∈ Class =_f`, `e ∈ c`, `n : Nat`, `iter(f, n).e ∈ c`. -/
theorem th7 {E f c e n : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f E E)
    (hc : c ∈ EQREL_1.Classes E (eqRel E f)) (he : e ∈ c) (hn : ORDINAL1.isNatural n) :
    FUNCT_1.apply (FUNCT_7.iter f n) e ∈ c := by
  have hEq := eqRel_isEquivalenceRelation hf
  obtain ⟨x0, hx0, rfl⟩ := (EQREL_1.def3 hEq).mp hc
  have heE : e ∈ E := ((ZFMISC_1.def1 E _).mp (EQREL_1.Classes_isSubsetFamily E (eqRel E f) _ hc)) e he
  have hneE : FUNCT_1.apply (FUNCT_7.iter f n) e ∈ E := iter_apply_mem hf heE hn
  have hce : EQREL_1.Class (eqRel E f) x0 = EQREL_1.Class (eqRel E f) e :=
    (EQREL_1.th23 hEq hx0).mp he
  rw [hce]
  have hrel : TARSKI.pair (FUNCT_1.apply (FUNCT_7.iter f n) e) e ∈ eqRel E f := by
    refine (def7 hneE heE).mpr ⟨∅, n, zero_isNatural, hn, ?_⟩
    rw [th3 hf hneE]
  exact (EQREL_1.th19 hEq.1 hEq.2.1 hEq.2.2.1).mpr hrel

/-! ## Additional registrations (`empty-membered -> trivial`, `non-empty`, `bool X`) -/

/-- Registration: `empty-membered → trivial`. -/
theorem emptyMembered_isTrivial {X : TarskiSet.{u}} (h : SETFAM_1.isEmptyMembered X) :
    ZFMISC_1.isTrivial X := by
  intro x y hx hy
  have hx0 : x = ∅ := Classical.byContradiction fun hne => h ⟨x, fun he => hne (TARSKI.th1 fun z => ⟨fun hz => (he ⟨z, hz⟩).elim, fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩), hx⟩
  have hy0 : y = ∅ := Classical.byContradiction fun hne => h ⟨y, fun he => hne (TARSKI.th1 fun z => ⟨fun hz => (he ⟨z, hz⟩).elim, fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩), hy⟩
  exact hx0.trans hy0.symm

/-- Registration: for `B` with a non-empty element, `A --> X` is a non-empty `Function of A, B`. -/
theorem exists_nonEmpty_functionOf {A B : TarskiSet.{u}} (hB : SETFAM_1.withNonemptyElement B) :
    ∃ f, FUNCT_2.isFunctionOf f A B ∧ RELAT_1.isEmptyYielding f := by
  obtain ⟨X, hXne, hXB⟩ := SETFAM_1.withNonemptyElement_exists hB
  refine ⟨FUNCOP_1.mapsTo A X, FUNCOP_1.th45 A B X hXB, ?_⟩
  intro hmem
  have hsub := (FUNCOP_1.th13 A X).2
  have heq : (∅ : TarskiSet.{u}) = X := (TARSKI.def1 X ∅).mp (hsub ∅ hmem)
  exact hXne (heq ▸ fun ⟨z, hz⟩ => (XBOOLE_0.empty_iff z).mp hz)

/-- Registration: for non-empty `f : Function of A, B` and `a ∈ A`, `f.a ≠ ∅`. -/
theorem nonEmpty_apply_ne_empty {A B f a : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hnev : RELAT_1.isEmptyYielding f) (ha : a ∈ A)
    (hB : B ≠ ∅) :
    FUNCT_1.apply f a ≠ ∅ := by
  have hdom : RELAT_1.dom f = A := hf.2.1 hB
  have hrng : FUNCT_1.apply f a ∈ RELAT_1.rng f :=
    (FUNCT_1.def3 hf.1.1.2).mpr ⟨a, hdom ▸ ha, rfl⟩
  intro h0
  rw [h0] at hrng
  exact hnev hrng

/-- Registration: for non-empty `X`, `bool X` has a non-empty element. -/
theorem bool_withNonemptyElement {X : TarskiSet.{u}} (hX : ¬ XBOOLE_0.isEmpty X) :
    SETFAM_1.withNonemptyElement (ZFMISC_1.bool X) :=
  fun hem => hem ⟨X, hX, (ZFMISC_1.def1 X X).mpr (fun _ h => h)⟩

/-! ## Abian's 3-Coloring Theorem (`ABIAN:8`) -/

private theorem iter_mul_fixed {E f z p j : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f E E) (hz : z ∈ E)
    (hp : ORDINAL1.isNatural p) (hfp : FUNCT_1.apply (FUNCT_7.iter f p) z = z)
    (hj : ORDINAL1.isNatural j) :
    FUNCT_1.apply (FUNCT_7.iter f (p *ᶜ j)) z = z := by
  let P : TarskiSet.{u} → Prop := fun n =>
    FUNCT_1.apply (FUNCT_7.iter f (p *ᶜ n)) z = z
  have h0 : P ∅ := by
    show FUNCT_1.apply (FUNCT_7.iter f (p *ᶜ ∅)) z = z
    rw [mul_zero_r (nat_isReal hp)]
    exact th3 hf hz
  have hstep : ∀ n, ORDINAL1.isNatural n → P n → P (n +ᶜ FUNCT_3.one) := by
    intro n hn hPn
    show FUNCT_1.apply (FUNCT_7.iter f (p *ᶜ (n +ᶜ FUNCT_3.one))) z = z
    rw [XCMPLX_1.th8 (nat_isComplex hp) (nat_isComplex hn) one_isComplex,
        mul_one_r (nat_isReal hp),
        XCMPLX_0.add_comm (XCMPLX_0.mul_isComplex (nat_isComplex hp) (nat_isComplex hn)) (nat_isComplex hp),
        iter_add_apply hf hz hp (NAT_1.mul_isNatural hp hn),
        hPn, hfp]
  exact NAT_1.sch_NatInd P h0 hstep j hj

private theorem abian_orbit_coloring {E f c : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f E E)
    (hwo : withoutFixpoints f)
    (hc : c ∈ EQREL_1.Classes E (eqRel E f)) :
    ∃ c1 c2 c3,
      c1 ⊆ c ∧ c2 ⊆ c ∧ c3 ⊆ c ∧
      (c1 ∪ c2) ∪ c3 = c ∧
      XBOOLE_0.misses (RELAT_1.image f c1) c1 ∧
      XBOOLE_0.misses (RELAT_1.image f c2) c2 ∧
      XBOOLE_0.misses (RELAT_1.image f c3) c3 := by
  have hEq := eqRel_isEquivalenceRelation hf
  obtain ⟨x0, hx0, rfl⟩ := (EQREL_1.def3 hEq).mp hc
  have hE : E ≠ ∅ := fun h => (XBOOLE_0.empty_iff x0).mp (h ▸ hx0)
  have hdom : RELAT_1.dom f = E := funOf_dom hf hE
  have hc_sub_E : EQREL_1.Class (eqRel E f) x0 ⊆ E :=
    (ZFMISC_1.def1 E _).mp (EQREL_1.Classes_isSubsetFamily E (eqRel E f) _ hc)
  have hno_fix : ∀ x, x ∈ E → FUNCT_1.apply f x ≠ x := by
    intro x hx hfx
    exact hwo ⟨x, hdom ▸ hx, hfx.symm⟩
  have mk_misses : ∀ A, A ⊆ E → (∀ x, x ∈ A → FUNCT_1.apply f x ∉ A) →
      XBOOLE_0.misses (RELAT_1.image f A) A := by
    intro A _ hnot
    refine misses_intro fun y hy1 hy2 => ?_
    obtain ⟨x, _, hxA, hyfx⟩ := (FUNCT_1.def6 (funOf_isFunctionLike hf)).mp hy1
    exact hnot x hxA (hyfx ▸ hy2)
  by_cases hcyc : ∃ a b, ORDINAL1.isNatural a ∧ ORDINAL1.isNatural b ∧ a <ᵉ b ∧
      FUNCT_1.apply (FUNCT_7.iter f a) x0 = FUNCT_1.apply (FUNCT_7.iter f b) x0
  · -- Case A: forward orbit of x0 repeats
    obtain ⟨a, b, ha, hb, hab, hfab⟩ := hcyc
    let z := FUNCT_1.apply (FUNCT_7.iter f a) x0
    have hzE : z ∈ E := iter_apply_mem hf hx0 ha
    have hx0_c : x0 ∈ EQREL_1.Class (eqRel E f) x0 :=
      EQREL_1.th20 (EQREL_1.isEquivalenceRelation_isTolerance hEq) hx0
    have hzc : z ∈ EQREL_1.Class (eqRel E f) x0 := th7 hf hc hx0_c ha
    have hp_nat : ORDINAL1.isNatural (b -ᶜ a) :=
      sub_isNatural hb ha hab.1
    let p := b -ᶜ a
    have hp_pos : (∅ : TarskiSet.{u}) <ᵉ p :=
      XREAL_1.th50 (nat_isReal ha) (nat_isReal hb) hab
    have hp_ge1 : FUNCT_3.one ≤ᵉ p := one_le_of_pos_nat hp_nat hp_pos
    have hpa_eq_b : p +ᶜ a = b :=
      sub_add_cancel_c (nat_isComplex hb) (nat_isComplex ha)
    have hfpz : FUNCT_1.apply (FUNCT_7.iter f p) z = z := by
      show FUNCT_1.apply (FUNCT_7.iter f p) (FUNCT_1.apply (FUNCT_7.iter f a) x0) = z
      rw [← iter_add_apply hf hx0 hp_nat ha, hpa_eq_b]
      exact hfab.symm
    have hreach : ∀ x, x ∈ EQREL_1.Class (eqRel E f) x0 →
        ∃ m, ORDINAL1.isNatural m ∧ FUNCT_1.apply (FUNCT_7.iter f m) x = z := by
      intro x hx
      have hxE : x ∈ E := hc_sub_E x hx
      have hrel : TARSKI.pair x x0 ∈ eqRel E f := (EQREL_1.th19 hEq.1 hEq.2.1 hEq.2.2.1).mp hx
      obtain ⟨k, l, hk, hl, hkl⟩ := (def7 hxE hx0).mp hrel
      have hpl_nat : ORDINAL1.isNatural (p *ᶜ l) := NAT_1.mul_isNatural hp_nat hl
      have hl_le_pl : l ≤ᵉ p *ᶜ l := by
        have h := XREAL_1.th64 one_isReal (nat_isReal hp_nat) (nat_isReal hl) hp_ge1 (NAT_1.th2 hl)
        rw [XCMPLX_0.mul_comm one_isComplex (nat_isComplex hl),
            mul_one_r (nat_isReal hl)] at h
        exact h
      have hpl_le_apl : p *ᶜ l ≤ᵉ a +ᶜ p *ᶜ l :=
        XREAL_1.th31 (nat_isReal ha) (nat_isReal hpl_nat) (NAT_1.th2 ha)
      have hl_le_apl : l ≤ᵉ a +ᶜ p *ᶜ l :=
        le_trans_r (nat_isReal hl) (nat_isReal hpl_nat)
          (nat_isReal (NAT_1.add_isNatural ha hpl_nat)) hl_le_pl hpl_le_apl
      have hap_nat : ORDINAL1.isNatural (a +ᶜ p *ᶜ l) := NAT_1.add_isNatural ha hpl_nat
      let r := (a +ᶜ p *ᶜ l) -ᶜ l
      have hr_nat : ORDINAL1.isNatural r := sub_isNatural hap_nat hl hl_le_apl
      refine ⟨r +ᶜ k, NAT_1.add_isNatural hr_nat hk, ?_⟩
      rw [iter_add_apply hf hxE hr_nat hk, hkl, ← iter_add_apply hf hx0 hr_nat hl,
          sub_add_cancel_c (nat_isComplex hap_nat) (nat_isComplex hl),
          XCMPLX_0.add_comm (nat_isComplex ha) (nat_isComplex hpl_nat),
          iter_add_apply hf hx0 hpl_nat ha]
      exact iter_mul_fixed hf hzE hp_nat hfpz hl
    let isMinDist : TarskiSet.{u} → TarskiSet.{u} → Prop := fun x m =>
      ORDINAL1.isNatural m ∧ FUNCT_1.apply (FUNCT_7.iter f m) x = z ∧
      ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply (FUNCT_7.iter f n) x = z → m ≤ᵉ n
    have hexMinDist : ∀ x, x ∈ EQREL_1.Class (eqRel E f) x0 → ∃ m, isMinDist x m := by
      intro x hx
      exact NAT_1.sch_Min (fun m => FUNCT_1.apply (FUNCT_7.iter f m) x = z) (hreach x hx)
    have hMinDist_step : ∀ x m mf, x ∈ EQREL_1.Class (eqRel E f) x0 → x ≠ z →
        isMinDist x m → isMinDist (FUNCT_1.apply f x) mf → m = mf +ᶜ FUNCT_3.one := by
      intro x m mf hx hxz hm hmf
      have hxE : x ∈ E := hc_sub_E x hx
      have hm_ne0 : m ≠ ∅ := by
        intro h0
        have := hm.2.1
        rw [h0, th3 hf hxE] at this
        exact hxz this
      have hm_ge1 : FUNCT_3.one ≤ᵉ m := one_le_of_pos_nat hm.1 ⟨NAT_1.th2 hm.1, fun h => hm_ne0 h.symm⟩
      have hm1_nat : ORDINAL1.isNatural (m -ᶜ FUNCT_3.one) := sub_isNatural hm.1 one_isNatural hm_ge1
      have hfx_reach : FUNCT_1.apply (FUNCT_7.iter f (m -ᶜ FUNCT_3.one)) (FUNCT_1.apply f x) = z := by
        have h1 : FUNCT_1.apply (FUNCT_7.iter f ((m -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one)) x =
            FUNCT_1.apply (FUNCT_7.iter f (m -ᶜ FUNCT_3.one)) (FUNCT_1.apply f x) := by
          rw [iter_add_apply hf hxE hm1_nat one_isNatural, FUNCT_7.th70 (funOf_isRelation hf)]
        rw [sub_add_cancel_c (nat_isComplex hm.1) one_isComplex] at h1
        exact h1.symm.trans hm.2.1
      have hmf_le : mf ≤ᵉ m -ᶜ FUNCT_3.one := hmf.2.2 (m -ᶜ FUNCT_3.one) hm1_nat hfx_reach
      have hmf1_le_m : mf +ᶜ FUNCT_3.one ≤ᵉ m := by
        have h := (XREAL_1.th6 (nat_isReal hmf.1) (nat_isReal hm1_nat) one_isReal).mp hmf_le
        rwa [sub_add_cancel_c (nat_isComplex hm.1) one_isComplex] at h
      have hx_reach : FUNCT_1.apply (FUNCT_7.iter f (mf +ᶜ FUNCT_3.one)) x = z := by
        rw [iter_add_apply hf hxE hmf.1 one_isNatural, FUNCT_7.th70 (funOf_isRelation hf)]
        exact hmf.2.1
      have hm_le_mf1 : m ≤ᵉ mf +ᶜ FUNCT_3.one :=
        hm.2.2 (mf +ᶜ FUNCT_3.one) (NAT_1.add_isNatural hmf.1 one_isNatural) hx_reach
      exact le_antisymm_r (nat_isReal hm.1) (nat_isReal (NAT_1.add_isNatural hmf.1 one_isNatural))
        hm_le_mf1 hmf1_le_m
    let c1 := sep (EQREL_1.Class (eqRel E f) x0) (fun x => x ≠ z ∧ ∃ m, isMinDist x m ∧ isOdd m)
    let c2 := sep (EQREL_1.Class (eqRel E f) x0) (fun x => x ≠ z ∧ ∃ m, isMinDist x m ∧ isEven m)
    let c3 := TARSKI.singleton z
    have hc1_sub : c1 ⊆ EQREL_1.Class (eqRel E f) x0 := fun _ h => (mem_sep_iff.mp h).1
    have hc2_sub : c2 ⊆ EQREL_1.Class (eqRel E f) x0 := fun _ h => (mem_sep_iff.mp h).1
    have hc3_sub : c3 ⊆ EQREL_1.Class (eqRel E f) x0 := fun x hx => ((TARSKI.def1 z x).mp hx) ▸ hzc
    refine ⟨c1, c2, c3, hc1_sub, hc2_sub, hc3_sub, ?_, ?_, ?_, ?_⟩
    · apply eq_of_sub
      · intro x hx
        rcases (XBOOLE_0.def3 _ _ x).mp hx with hx12 | hx3
        · rcases (XBOOLE_0.def3 _ _ x).mp hx12 with hx1 | hx2
          · exact hc1_sub x hx1
          · exact hc2_sub x hx2
        · exact hc3_sub x hx3
      · intro x hx
        by_cases hxz : x = z
        · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr ((TARSKI.def1 z x).mpr hxz))
        · obtain ⟨m, hm⟩ := hexMinDist x hx
          by_cases hev : isEven m
          · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((XBOOLE_0.def3 _ _ x).mpr (Or.inr
              (mem_sep_iff.mpr ⟨hx, hxz, m, hm, hev⟩))))
          · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((XBOOLE_0.def3 _ _ x).mpr (Or.inl
              (mem_sep_iff.mpr ⟨hx, hxz, m, hm, hev⟩))))
    · refine mk_misses c1 (XBOOLE_1.th1 hc1_sub hc_sub_E) fun x hx1 hfx1 => ?_
      obtain ⟨hxc, hxz, m, hm, hmodd⟩ := mem_sep_iff.mp hx1
      obtain ⟨_, _, mf, hmf, hmfodd⟩ := mem_sep_iff.mp hfx1
      have hstep := hMinDist_step x m mf hxc hxz hm hmf
      rw [hstep] at hmodd
      exact hmodd (odd_add_one_isEven (nat_isInteger hmf.1) hmfodd)
    · refine mk_misses c2 (XBOOLE_1.th1 hc2_sub hc_sub_E) fun x hx2 hfx2 => ?_
      obtain ⟨hxc, hxz, m, hm, hmev⟩ := mem_sep_iff.mp hx2
      obtain ⟨_, _, mf, hmf, hmfev⟩ := mem_sep_iff.mp hfx2
      have hstep := hMinDist_step x m mf hxc hxz hm hmf
      rw [hstep] at hmev
      exact (even_add_one_isOdd (nat_isInteger hmf.1) hmfev) hmev
    · refine mk_misses c3 (XBOOLE_1.th1 hc3_sub hc_sub_E) fun x hx3 hfx3 => ?_
      have hxz : x = z := (TARSKI.def1 z x).mp hx3
      have hfxz : FUNCT_1.apply f x = z := (TARSKI.def1 z _).mp hfx3
      exact hno_fix z hzE (hxz ▸ hfxz)
  · -- Case B: forward orbit of x0 is injective; 2-coloring suffices
    have hinj : ∀ a b, ORDINAL1.isNatural a → ORDINAL1.isNatural b →
        FUNCT_1.apply (FUNCT_7.iter f a) x0 = FUNCT_1.apply (FUNCT_7.iter f b) x0 → a = b := by
      intro a b ha hb heq
      by_cases hab : a = b
      · exact hab
      · rcases XXREAL_0.le_connected (re (nat_isReal ha)) (re (nat_isReal hb)) with hle | hge
        · exact (hcyc ⟨a, b, ha, hb, ⟨hle, hab⟩, heq⟩).elim
        · exact (hcyc ⟨b, a, hb, ha, ⟨hge, fun h => hab h.symm⟩, heq.symm⟩).elim
    have hpar : ∀ x k l k' l', x ∈ E →
        ORDINAL1.isNatural k → ORDINAL1.isNatural l →
        ORDINAL1.isNatural k' → ORDINAL1.isNatural l' →
        FUNCT_1.apply (FUNCT_7.iter f k) x = FUNCT_1.apply (FUNCT_7.iter f l) x0 →
        FUNCT_1.apply (FUNCT_7.iter f k') x = FUNCT_1.apply (FUNCT_7.iter f l') x0 →
        ((isEven k ↔ isEven l) ↔ (isEven k' ↔ isEven l')) := by
      intro x k l k' l' hxE hk hl hk' hl' h1 h2
      have heq_x0 : FUNCT_1.apply (FUNCT_7.iter f (k' +ᶜ l)) x0 =
          FUNCT_1.apply (FUNCT_7.iter f (k +ᶜ l')) x0 := by
        rw [iter_add_apply hf hx0 hk' hl, ← h1, ← iter_add_apply hf hxE hk' hk,
            XCMPLX_0.add_comm (nat_isComplex hk') (nat_isComplex hk),
            iter_add_apply hf hxE hk hk', h2, ← iter_add_apply hf hx0 hk hl']
      have hsum : k' +ᶜ l = k +ᶜ l' :=
        hinj (k' +ᶜ l) (k +ᶜ l') (NAT_1.add_isNatural hk' hl) (NAT_1.add_isNatural hk hl') heq_x0
      have hki := nat_isInteger hk
      have hli := nat_isInteger hl
      have hk'i := nat_isInteger hk'
      have hl'i := nat_isInteger hl'
      have add_even_iff : ∀ a b, INT_1.isInteger a → INT_1.isInteger b →
          (isEven (a +ᶜ b) ↔ (isEven a ↔ isEven b)) := by
        intro a b ha hb
        by_cases hea : isEven a <;> by_cases heb : isEven b
        · exact iff_of_true (even_add_even_isEven ha hb hea heb) (iff_of_true hea heb)
        · exact iff_of_false (even_add_odd_isOdd ha hb hea heb) (fun h => heb (h.mp hea))
        · exact iff_of_false (odd_add_even_isOdd ha hb hea heb) (fun h => hea (h.mpr heb))
        · exact iff_of_true (odd_add_odd_isEven ha hb hea heb) (iff_of_false hea heb)
      have hiff : (isEven k' ↔ isEven l) ↔ (isEven k ↔ isEven l') := by
        rw [← add_even_iff k' l hk'i hli, ← add_even_iff k l' hki hl'i, hsum]
      by_cases hek : isEven k <;> by_cases hel : isEven l <;>
        by_cases hek' : isEven k' <;> by_cases hel' : isEven l' <;>
        simp_all
    let c1 := sep (EQREL_1.Class (eqRel E f) x0) (fun x =>
      ∃ k l, ORDINAL1.isNatural k ∧ ORDINAL1.isNatural l ∧
        FUNCT_1.apply (FUNCT_7.iter f k) x = FUNCT_1.apply (FUNCT_7.iter f l) x0 ∧
        (isEven k ↔ isEven l))
    let c2 := (EQREL_1.Class (eqRel E f) x0) \ c1
    let c3 : TarskiSet.{u} := ∅
    have hc1_sub : c1 ⊆ EQREL_1.Class (eqRel E f) x0 := fun _ h => (mem_sep_iff.mp h).1
    have hc2_sub : c2 ⊆ EQREL_1.Class (eqRel E f) x0 := fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1
    have hc3_sub : c3 ⊆ EQREL_1.Class (eqRel E f) x0 := XBOOLE_1.th2
    refine ⟨c1, c2, c3, hc1_sub, hc2_sub, hc3_sub, ?_, ?_, ?_, ?_⟩
    · apply eq_of_sub
      · intro x hx
        rcases (XBOOLE_0.def3 _ _ x).mp hx with hx12 | hx3
        · rcases (XBOOLE_0.def3 _ _ x).mp hx12 with hx1 | hx2
          · exact hc1_sub x hx1
          · exact hc2_sub x hx2
        · exact ((XBOOLE_0.empty_iff x).mp hx3).elim
      · intro x hx
        by_cases hx1 : x ∈ c1
        · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((XBOOLE_0.def3 _ _ x).mpr (Or.inl hx1)))
        · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((XBOOLE_0.def3 _ _ x).mpr (Or.inr
            ((XBOOLE_0.def5 _ _ x).mpr ⟨hx, hx1⟩))))
    · refine mk_misses c1 (XBOOLE_1.th1 hc1_sub hc_sub_E) fun x hx1 hfx1 => ?_
      obtain ⟨hxc, k, l, hk, hl, h1, hkl_par⟩ := mem_sep_iff.mp hx1
      obtain ⟨_, k', l', hk', hl', h2, hk'l'_par⟩ := mem_sep_iff.mp hfx1
      have hxE : x ∈ E := hc_sub_E x hxc
      have h2' : FUNCT_1.apply (FUNCT_7.iter f (k' +ᶜ FUNCT_3.one)) x =
          FUNCT_1.apply (FUNCT_7.iter f l') x0 := by
        rw [iter_add_apply hf hxE hk' one_isNatural, FUNCT_7.th70 (funOf_isRelation hf)]
        exact h2
      have hpar' := (hpar x k l (k' +ᶜ FUNCT_3.one) l' hxE hk hl
        (NAT_1.add_isNatural hk' one_isNatural) hl' h1 h2').mp hkl_par
      by_cases hek' : isEven k'
      · exact (even_add_one_isOdd (nat_isInteger hk') hek') (hpar'.mpr (hk'l'_par.mp hek'))
      · exact hek' (hk'l'_par.mpr (hpar'.mp (odd_add_one_isEven (nat_isInteger hk') hek')))
    · refine mk_misses c2 (XBOOLE_1.th1 hc2_sub hc_sub_E) fun x hx2 hfx2 => ?_
      obtain ⟨hxc, hx_not_c1⟩ := (XBOOLE_0.def5 _ _ x).mp hx2
      obtain ⟨hfxc, hfx_not_c1⟩ := (XBOOLE_0.def5 _ _ _).mp hfx2
      have hxE : x ∈ E := hc_sub_E x hxc
      obtain ⟨k, l, hk, hl, hkl⟩ := (def7 hxE hx0).mp ((EQREL_1.th19 hEq.1 hEq.2.1 hEq.2.2.1).mp hxc)
      have hnot_par : ¬ (isEven k ↔ isEven l) := fun h =>
        hx_not_c1 (mem_sep_iff.mpr ⟨hxc, k, l, hk, hl, hkl, h⟩)
      have hfx_eq : FUNCT_1.apply (FUNCT_7.iter f k) (FUNCT_1.apply f x) =
          FUNCT_1.apply (FUNCT_7.iter f (l +ᶜ FUNCT_3.one)) x0 := by
        have h1 : FUNCT_1.apply f x = FUNCT_1.apply (FUNCT_7.iter f FUNCT_3.one) x := by
          rw [FUNCT_7.th70 (funOf_isRelation hf)]
        rw [h1, ← iter_add_apply hf hxE hk one_isNatural,
            XCMPLX_0.add_comm (nat_isComplex hk) one_isComplex,
            iter_add_apply hf hxE one_isNatural hk, hkl,
            ← iter_add_apply hf hx0 one_isNatural hl,
            XCMPLX_0.add_comm one_isComplex (nat_isComplex hl)]
      have hfx_par : isEven k ↔ isEven (l +ᶜ FUNCT_3.one) := by
        by_cases hel : isEven l
        · have hnotk : ¬ isEven k := fun hek => hnot_par (iff_of_true hek hel)
          exact iff_of_false hnotk (even_add_one_isOdd (nat_isInteger hl) hel)
        · have hek : isEven k := Classical.byContradiction fun hnk => hnot_par (iff_of_false hnk hel)
          exact iff_of_true hek (odd_add_one_isEven (nat_isInteger hl) hel)
      exact hfx_not_c1 (mem_sep_iff.mpr
        ⟨hfxc, k, l +ᶜ FUNCT_3.one, hk, NAT_1.add_isNatural hl one_isNatural, hfx_eq, hfx_par⟩)
    · exact XBOOLE_1.th65

/-- `ABIAN:8` — Abian's Fixed Point Theorem (3-coloring of fixpoint-free endofunctions):
for non-empty `E` and fixpoint-free `f : Function of E, E`, there exist `E1, E2, E3`
such that `E1 ∪ E2 ∪ E3 = E` and `f.:Ei` misses `Ei` for `i = 1, 2, 3`. -/
theorem th8 {E f : TarskiSet.{u}} (_hE : E ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f E E) (hwo : withoutFixpoints f) :
    ∃ E1 E2 E3,
      (E1 ∪ E2) ∪ E3 = E ∧
      XBOOLE_0.misses (RELAT_1.image f E1) E1 ∧
      XBOOLE_0.misses (RELAT_1.image f E2) E2 ∧
      XBOOLE_0.misses (RELAT_1.image f E3) E3 := by
  have hEq := eqRel_isEquivalenceRelation hf
  let col : ∀ c, c ∈ EQREL_1.Classes E (eqRel E f) →
      TarskiSet.{u} × TarskiSet.{u} × TarskiSet.{u} :=
    fun c hc =>
      let h := abian_orbit_coloring hf hwo hc
      (Classical.choose h,
       Classical.choose (Classical.choose_spec h),
       Classical.choose (Classical.choose_spec (Classical.choose_spec h)))
  have hcol : ∀ c (hc : c ∈ EQREL_1.Classes E (eqRel E f)),
      let t := col c hc
      t.1 ⊆ c ∧ t.2.1 ⊆ c ∧ t.2.2 ⊆ c ∧
      (t.1 ∪ t.2.1) ∪ t.2.2 = c ∧
      XBOOLE_0.misses (RELAT_1.image f t.1) t.1 ∧
      XBOOLE_0.misses (RELAT_1.image f t.2.1) t.2.1 ∧
      XBOOLE_0.misses (RELAT_1.image f t.2.2) t.2.2 := by
    intro c hc
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (abian_orbit_coloring hf hwo hc)))
  let E1 := sep E (fun x => ∃ c, ∃ hc : c ∈ EQREL_1.Classes E (eqRel E f), x ∈ (col c hc).1)
  let E2 := sep E (fun x => ∃ c, ∃ hc : c ∈ EQREL_1.Classes E (eqRel E f), x ∈ (col c hc).2.1)
  let E3 := sep E (fun x => ∃ c, ∃ hc : c ∈ EQREL_1.Classes E (eqRel E f), x ∈ (col c hc).2.2)
  have hclass_mem : ∀ x, x ∈ E →
      ∃ c, ∃ hc : c ∈ EQREL_1.Classes E (eqRel E f), x ∈ c := by
    intro x hx
    exact ⟨EQREL_1.Class (eqRel E f) x, (EQREL_1.def3 hEq).mpr ⟨x, hx, rfl⟩,
      EQREL_1.th20 (EQREL_1.isEquivalenceRelation_isTolerance hEq) hx⟩
  have hclass_uniq : ∀ x c1 c2,
      c1 ∈ EQREL_1.Classes E (eqRel E f) → c2 ∈ EQREL_1.Classes E (eqRel E f) →
      x ∈ c1 → x ∈ c2 → c1 = c2 := by
    intro x c1 c2 hc1 hc2 hx1 hx2
    obtain ⟨a1, ha1, rfl⟩ := (EQREL_1.def3 hEq).mp hc1
    obtain ⟨a2, ha2, rfl⟩ := (EQREL_1.def3 hEq).mp hc2
    exact ((EQREL_1.th23 hEq ha1).mp hx1).trans ((EQREL_1.th23 hEq ha2).mp hx2).symm
  have hmisses_proj : ∀ (proj : TarskiSet.{u} × TarskiSet.{u} × TarskiSet.{u} → TarskiSet.{u}),
      (∀ c (hc : c ∈ EQREL_1.Classes E (eqRel E f)),
        proj (col c hc) ⊆ c ∧ XBOOLE_0.misses (RELAT_1.image f (proj (col c hc))) (proj (col c hc))) →
      XBOOLE_0.misses
        (RELAT_1.image f (sep E (fun x => ∃ c, ∃ hc : c ∈ EQREL_1.Classes E (eqRel E f), x ∈ proj (col c hc))))
        (sep E (fun x => ∃ c, ∃ hc : c ∈ EQREL_1.Classes E (eqRel E f), x ∈ proj (col c hc))) := by
    intro proj hproj
    refine misses_intro fun y hy1 hy2 => ?_
    obtain ⟨x, hxdom, hxS, hyfx⟩ := (FUNCT_1.def6 (funOf_isFunctionLike hf)).mp hy1
    obtain ⟨_, cx, hcx, hxp⟩ := mem_sep_iff.mp hxS
    obtain ⟨_, cy, hcy, hyp⟩ := mem_sep_iff.mp hy2
    have hxcx : x ∈ cx := (hproj cx hcx).1 x hxp
    have hycx : y ∈ cx := hyfx ▸ th6 hf hcx hxcx
    have hycy : y ∈ cy := (hproj cy hcy).1 y hyp
    have hceq : cx = cy := hclass_uniq y cx cy hcx hcy hycx hycy
    subst hceq
    have hyimg : y ∈ RELAT_1.image f (proj (col cx hcx)) :=
      (FUNCT_1.def6 (funOf_isFunctionLike hf)).mpr ⟨x, hxdom, hxp, hyfx⟩
    exact misses_elim (hproj cx hcx).2 hyimg hyp
  refine ⟨E1, E2, E3, ?_, ?_, ?_, ?_⟩
  · apply eq_of_sub
    · intro x hx
      rcases (XBOOLE_0.def3 _ _ x).mp hx with hx12 | hx3
      · rcases (XBOOLE_0.def3 _ _ x).mp hx12 with hx1 | hx2
        · exact (mem_sep_iff.mp hx1).1
        · exact (mem_sep_iff.mp hx2).1
      · exact (mem_sep_iff.mp hx3).1
    · intro x hx
      obtain ⟨c, hc, hxc⟩ := hclass_mem x hx
      have hcov := (hcol c hc).2.2.2.1
      rw [← hcov] at hxc
      rcases (XBOOLE_0.def3 _ _ x).mp hxc with hx12 | hx3
      · rcases (XBOOLE_0.def3 _ _ x).mp hx12 with hx1 | hx2
        · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((XBOOLE_0.def3 _ _ x).mpr (Or.inl
            (mem_sep_iff.mpr ⟨hx, c, hc, hx1⟩))))
        · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((XBOOLE_0.def3 _ _ x).mpr (Or.inr
            (mem_sep_iff.mpr ⟨hx, c, hc, hx2⟩))))
      · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr (mem_sep_iff.mpr ⟨hx, c, hc, hx3⟩))
  · exact hmisses_proj (fun t => t.1) fun c hc => ⟨(hcol c hc).1, (hcol c hc).2.2.2.2.1⟩
  · exact hmisses_proj (fun t => t.2.1) fun c hc => ⟨(hcol c hc).2.1, (hcol c hc).2.2.2.2.2.1⟩
  · exact hmisses_proj (fun t => t.2.2) fun c hc => ⟨(hcol c hc).2.2.1, (hcol c hc).2.2.2.2.2.2⟩

end ABIAN
