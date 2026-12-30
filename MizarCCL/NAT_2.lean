module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.ORDINAL1
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NUMBERS
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.NAT_D
public import MizarCCL.ABIAN
public import MizarCCL.POWER
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_3
public import MizarCCL.PARTFUN1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_4
public import MizarCCL.RECDEF_1
public import MizarCCL.CARD_1
public import MizarCCL.AXIOMS

/-!
# NAT_2 — Natural Numbers

Complete Lean 4 translation of Mizar MML article `NAT_2` (index 135, by Robert Milewski).

Contains:
- 2 schemes: `sch_NonUniqPiFinRecExD` (`NAT_2:sch 1`), `sch_Indfrom2` (`NAT_2:sch 2`)
- 1 redefinition: `def1` (`n is trivial ↔ n = 0 ∨ n = 1`)
- 1 registration: `reg_nat_nonTrivial`
- 30 theorems: `th1`–`th30`
-/

@[expose] public section

namespace NAT_2

open TarskiSet
open XCMPLX_0 (add mul sub div neg)
open XXREAL_0 (le lt)
open XREAL_0 (subPlus)
open ORDINAL1 (isNatural)

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ " => XCMPLX_0.neg
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " -' " => XREAL_0.subPlus

/-! ## Local arithmetic helpers -/

private theorem natR {n : TarskiSet.{u}} (hn : isNatural n) : XREAL_0.isReal n :=
  INT_1.integer_isReal (INT_1.natural_isInteger hn)

private theorem natC {n : TarskiSet.{u}} (hn : isNatural n) : XCMPLX_0.isComplex n :=
  XREAL_0.real_isComplex (natR hn)

private theorem natE {n : TarskiSet.{u}} (hn : isNatural n) : XXREAL_0.isExtReal n :=
  XREAL_0.real_isExtReal (natR hn)

private theorem rC {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  XREAL_0.real_isComplex hx

private theorem rE {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  XREAL_0.real_isExtReal hx

private theorem zero_isNat : isNatural (∅ : TarskiSet.{u}) := ORDINAL1.empty_isNatural
private theorem one_isNat : isNatural (FUNCT_3.one : TarskiSet.{u}) := ARYTM_3.lm2
private theorem two_isNat : isNatural (XCMPLX_1.two : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural one_isNat

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := natR zero_isNat
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := natR one_isNat
private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) := natR two_isNat

private theorem one_ne_zero : (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := by
  intro h
  have h1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
    rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
  rw [h] at h1; exact (XBOOLE_0.empty_iff _).mp h1

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨NAT_1.th2 one_isNat, fun h => one_ne_zero h.symm⟩

private theorem two_eq_one_add_one : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
  have h1w : (FUNCT_3.one : TarskiSet.{u}) ∈ ORDINAL1.omega := (ORDINAL1.def12 _).mp one_isNat
  have h1p : (FUNCT_3.one : TarskiSet.{u}) ∈ ARYTM_2.REALplus := ARYTM_2.th20.{u, u}.2
  rw [XCMPLX_0.add_real one_isReal one_isReal, ARYTM_0.add_pos_pos h1p h1p,
      ARYTM_2.lm47 (ARYTM_2.lm5 _ h1w) (ARYTM_2.lm5 _ h1w), ← ARYTM_2.lm45 h1w h1w]
  have h1s : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ := NUMBERS.lm2
  have hstep := ORDINAL2.th28 (ORDINAL1.natural_isOrdinal one_isNat)
                              (ORDINAL1.natural_isOrdinal zero_isNat)
  rw [ORDINAL2.th27 (ORDINAL1.natural_isOrdinal one_isNat), ← h1s] at hstep
  exact hstep.symm

private theorem one_lt_two : (FUNCT_3.one : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
  rw [two_eq_one_add_one]
  exact (NAT_1.th13 one_isNat one_isNat).mpr (XXREAL_0.le_refl (natE one_isNat))

private theorem lt_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 (rE ha) (rE hb) (rE hc) hab.1 hbc.1, fun heq => by
    subst heq; exact hab.2 (XXREAL_0.th1 (rE ha) (rE hb) hab.1 hbc.1)⟩

private theorem lt_of_lt_of_le_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hbc : b ≤ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 (rE ha) (rE hb) (rE hc) hab.1 hbc, fun heq => by
    subst heq; exact hab.2 (XXREAL_0.th1 (rE ha) (rE hb) hab.1 hbc)⟩

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two :=
  lt_trans_r zero_isReal one_isReal two_isReal zero_lt_one one_lt_two

private theorem two_ne_zero : (XCMPLX_1.two : TarskiSet.{u}) ≠ ∅ := zero_lt_two.2.symm

private theorem nat_pos_of_ne_zero {n : TarskiSet.{u}} (hn : isNatural n) (hn0 : n ≠ ∅) :
    (∅ : TarskiSet.{u}) <ᵉ n :=
  ⟨NAT_1.th2 hn, fun h => hn0 h.symm⟩

private theorem nat_one_le_of_pos {n : TarskiSet.{u}} (hn : isNatural n) (h : (∅ : TarskiSet.{u}) <ᵉ n) :
    FUNCT_3.one ≤ᵉ n := by
  rcases XXREAL_0.le_connected (natE one_isNat) (natE hn) with hle | hle
  · exact hle
  · by_cases h1 : n = FUNCT_3.one
    · rw [h1]; exact XXREAL_0.le_refl (natE one_isNat)
    · exact absurd (NAT_1.th14 hn ⟨hle, h1⟩) h.2.symm

private theorem nat_one_le_of_ne_zero {n : TarskiSet.{u}} (hn : isNatural n) (hn0 : n ≠ ∅) :
    FUNCT_3.one ≤ᵉ n :=
  nat_one_le_of_pos hn (nat_pos_of_ne_zero hn hn0)

private theorem nat_succ_le_of_lt {i j : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) (hlt : i <ᵉ j) :
    (i +ᶜ FUNCT_3.one) ≤ᵉ j := by
  rcases XXREAL_0.le_connected (natE (NAT_1.add_isNatural hi one_isNat)) (natE hj) with hle | hle
  · exact hle
  · by_cases heq : j = i +ᶜ FUNCT_3.one
    · rw [heq]; exact XXREAL_0.le_refl (natE (NAT_1.add_isNatural hi one_isNat))
    · have hji := (NAT_1.th13 hj hi).mp ⟨hle, heq⟩
      exact absurd (XXREAL_0.th1 (natE hi) (natE hj) hlt.1 hji) hlt.2

private theorem subNat_isNat {i j : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) :
    isNatural (i -' j) := by
  by_cases hle : j ≤ᵉ i
  · rw [XREAL_1.th233 (natR hi) (natR hj) hle]
    have hge : (∅ : TarskiSet.{u}) ≤ᵉ (i -ᶜ j) := by
      have h := (XREAL_1.th9 (natR hj) (natR hi) (natR hj)).mp hle
      rwa [XCMPLX_1.th14 (natC hj)] at h
    exact (ORDINAL1.def12 _).mpr (INT_1.th3 (INT_1.sub_isInteger (INT_1.natural_isInteger hi) (INT_1.natural_isInteger hj)) hge)
  · have hneg : ¬ ((∅ : TarskiSet.{u}) ≤ᵉ (i -ᶜ j)) := by
      intro hge
      have h := (XREAL_1.th9 (natR hj) (natR hi) (natR hj)).mpr (by rwa [XCMPLX_1.th14 (natC hj)])
      exact hle h
    rw [XREAL_0.def2 i j, ite_eq_right hneg]
    exact zero_isNat

private theorem add_zero_c {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x) : x +ᶜ ∅ = x := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 hx
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs zero_isReal zero_isReal,
      ARYTM_0.th11 hr zero_isReal rfl, ARYTM_0.th11 hs zero_isReal rfl]

private theorem zero_add_c {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x) : (∅ : TarskiSet.{u}) +ᶜ x = x := by
  rw [XCMPLX_0.add_comm (natC zero_isNat) hx, add_zero_c hx]

private theorem mul_one_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a *ᶜ FUNCT_3.one = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ARYTM_0.mkComplex FUNCT_3.one ∅ :=
    ((ARYTM_0.def5 FUNCT_3.one ∅).1 rfl).symm
  rw [h1, XCMPLX_0.mul_mkComplex hr hs one_isReal zero_isReal,
      ARYTM_0.th19 hr one_isReal rfl, ARYTM_0.th12 hs zero_isReal rfl, ARYTM_0.opp_zero,
      ARYTM_0.th11 hr zero_isReal rfl, ARYTM_0.th12 hr zero_isReal rfl,
      ARYTM_0.th19 hs one_isReal rfl, ARYTM_0.add_comm zero_isReal hs,
      ARYTM_0.th11 hs zero_isReal rfl]


private theorem one_mul_c {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x) : FUNCT_3.one *ᶜ x = x := by
  rw [XCMPLX_0.mul_comm (natC one_isNat) hx, mul_one_c hx]

private theorem mul_zero_c {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x) : x *ᶜ ∅ = ∅ := by
  have h : (x *ᶜ ∅) +ᶜ (x *ᶜ ∅) = (x *ᶜ ∅) +ᶜ ∅ := by
    rw [← XCMPLX_1.th8 hx (natC zero_isNat) (natC zero_isNat), add_zero_c (natC zero_isNat), add_zero_c (XCMPLX_0.mul_isComplex hx (natC zero_isNat))]
  exact XCMPLX_1.th2 (XCMPLX_0.mul_isComplex hx (natC zero_isNat)) (natC zero_isNat) (XCMPLX_0.mul_isComplex hx (natC zero_isNat)) (by rwa [XCMPLX_0.add_comm (XCMPLX_0.mul_isComplex hx (natC zero_isNat)) (natC zero_isNat)] at h)

private theorem zero_mul_c {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x) : (∅ : TarskiSet.{u}) *ᶜ x = ∅ := by
  rw [XCMPLX_0.mul_comm (natC zero_isNat) hx, mul_zero_c hx]

private theorem pow2_isNat {n : TarskiSet.{u}} (hn : isNatural n) :
    isNatural (POWER.toPower XCMPLX_1.two n) := by
  refine NAT_1.sch_NatInd (fun k => isNatural (POWER.toPower XCMPLX_1.two k)) ?_ ?_ n hn
  · rw [POWER.th24 two_isReal]; exact one_isNat
  · intro k hk ih
    rw [POWER.th27 two_isReal (natR hk) one_isReal zero_lt_two, POWER.th25 two_isReal]
    exact NAT_1.mul_isNatural ih two_isNat

/-! ## Preliminaries: `sch_NonUniqPiFinRecExD` and `Th1` -/

/-- `NAT_2:sch 1` (`NonUniqPiFinRecExD`) — finite non-unique recursive existence using `p/.n`. -/
theorem sch_NonUniqPiFinRecExD {D A N : TarskiSet.{u}}
    (hD : D ≠ ∅) (hA : A ∈ D) (hN : isNatural N)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hP : ∀ n, isNatural n → FUNCT_3.one ≤ᵉ n → n <ᵉ N → ∀ x, x ∈ D → ∃ y, y ∈ D ∧ P n x y) :
    ∃ p : TarskiSet.{u}, FINSEQ_1.isFinSequenceOf D p ∧ FINSEQ_1.len p = N ∧
      (PARTFUN1.apply_at p FUNCT_3.one = A ∨ N = ∅) ∧
      ∀ n, isNatural n → FUNCT_3.one ≤ᵉ n → n <ᵉ N →
        P n (PARTFUN1.apply_at p n) (PARTFUN1.apply_at p (n +ᶜ FUNCT_3.one)) := by
  obtain ⟨p, hpD, hlen, h1, hstep⟩ := RECDEF_1.sch_FinRecExD hD hA hN P hP
  refine ⟨p, hpD, hlen, ?_, ?_⟩
  · by_cases hN0 : N = ∅
    · exact Or.inr hN0
    · left
      have h1N : FUNCT_3.one ≤ᵉ N := nat_one_le_of_ne_zero hN hN0
      rw [FINSEQ_4.th15 hpD.1 one_isNat (XXREAL_0.le_refl (natE one_isNat)) (hlen.symm ▸ h1N)]
      exact h1.resolve_right hN0
  · intro n hn h1n hnN
    have hn1N : n +ᶜ FUNCT_3.one ≤ᵉ N := nat_succ_le_of_lt hn hN hnN
    rw [FINSEQ_4.th15 hpD.1 hn h1n (hlen.symm ▸ hnN.1),
        FINSEQ_4.th15 hpD.1 (NAT_1.add_isNatural hn one_isNat)
          (XXREAL_0.th2 (natE one_isNat) (natE hn) (natE (NAT_1.add_isNatural hn one_isNat))
            h1n (NAT_1.th11 hn one_isNat))
          (hlen.symm ▸ hn1N)]
    exact hstep n hn h1n hnN

/-- `NAT_2:1` — `x ≥ 0 ∧ y > 0 → x / (⌊x / y⌋ + 1) < y`. -/
theorem th1 {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y)
    (hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x) (hy0 : (∅ : TarskiSet.{u}) <ᵉ y) :
    (x /ᶜ (INT_1.floor (x /ᶜ y) +ᶜ FUNCT_3.one)) <ᵉ y := by
  have hxyR : XREAL_0.isReal (x /ᶜ y) := XREAL_0.div_isReal hx hy
  have hflR : XREAL_0.isReal (INT_1.floor (x /ᶜ y)) := INT_1.integer_isReal (INT_1.floor_isInteger _)
  have hfl1R : XREAL_0.isReal (INT_1.floor (x /ᶜ y) +ᶜ FUNCT_3.one) := XREAL_0.add_isReal hflR one_isReal
  have hlt1 : (x /ᶜ y) *ᶜ y <ᵉ (INT_1.floor (x /ᶜ y) +ᶜ FUNCT_3.one) *ᶜ y :=
    XREAL_1.th68 hxyR hfl1R hy hy0 (INT_1.th29 hxyR)
  rw [XCMPLX_1.th87 (rC hx) (rC hy) hy0.2.symm] at hlt1
  have hxy0 : (∅ : TarskiSet.{u}) ≤ᵉ (x /ᶜ y) := XREAL_1.th136 hx hy hx0 hy0.1
  have hfl0 : (∅ : TarskiSet.{u}) ≤ᵉ INT_1.floor (x /ᶜ y) := (INT_1.th53 hxyR hxy0).2.1
  have hfl1pos : (∅ : TarskiSet.{u}) <ᵉ (INT_1.floor (x /ᶜ y) +ᶜ FUNCT_3.one) :=
    XREAL_1.th34 hflR one_isReal hfl0 zero_lt_one
  rw [XCMPLX_0.mul_comm (rC hfl1R) (rC hy)] at hlt1
  exact XREAL_1.th83 hy hfl1R hx hfl1pos hlt1

/-! ## Division and Rest of Division (`Th2`–`Th27`) -/

/-- `NAT_2:2` — `0 div n = 0`. -/
theorem th2 {n : TarskiSet.{u}} (hn : isNatural n) :
    INT_1.intDiv (∅ : TarskiSet.{u}) n = ∅ := by
  symm
  rw [NAT_D.def1 zero_isNat hn zero_isNat]
  by_cases hn0 : n = ∅
  · exact Or.inr ⟨rfl, hn0⟩
  · exact Or.inl ⟨∅, zero_isNat, by rw [mul_zero_c (natC hn), add_zero_c (natC zero_isNat)], nat_pos_of_ne_zero hn hn0⟩

/-- `NAT_2:3` — `n ≠ 0 → n div n = 1`. -/
theorem th3 {n : TarskiSet.{u}} (hn : isNatural n) (hn0 : n ≠ ∅) :
    INT_1.intDiv n n = FUNCT_3.one := by
  have h := NAT_D.th18 hn one_isNat hn0
  rwa [mul_one_c (natC hn)] at h

/-- `NAT_2:4` — `n div 1 = n`. -/
theorem th4 {n : TarskiSet.{u}} (hn : isNatural n) :
    INT_1.intDiv n FUNCT_3.one = n := by
  symm
  rw [NAT_D.def1 hn one_isNat hn]
  exact Or.inl ⟨∅, zero_isNat, by rw [one_mul_c (natC hn), add_zero_c (natC hn)], zero_lt_one⟩

/-- `NAT_2:5` — `i ≤ j ∧ k ≤ j ∧ i = (j -' k) + l → k = (j -' i) + l`. -/
theorem th5 {i j k l : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j)
    (hk : isNatural k) (hl : isNatural l)
    (hij : i ≤ᵉ j) (hkj : k ≤ᵉ j) (heq : i = (j -' k) +ᶜ l) :
    k = (j -' i) +ᶜ l := by
  rw [XREAL_1.th233 (natR hj) (natR hk) hkj] at heq
  rw [XREAL_1.th233 (natR hj) (natR hi) hij]
  -- i = (j - k) + l → k = (j - i) + l
  have h1 : (j -ᶜ i) +ᶜ l = (j -ᶜ ((j -ᶜ k) +ᶜ l)) +ᶜ l := by rw [← heq]
  rw [h1]
  have hji : j -ᶜ ((j -ᶜ k) +ᶜ l) = (j -ᶜ (j -ᶜ k)) -ᶜ l :=
    XCMPLX_1.th36 (natC hj) (XCMPLX_0.sub_isComplex (natC hj) (natC hk)) (natC hl)
  rw [hji, XCMPLX_1.th18 (natC hj) (natC hk), ← XCMPLX_1.th27 (natC hk) (natC hl)]

/-- `NAT_2:6` — `i ∈ Seg n → (n -' i) + 1 ∈ Seg n`. -/
theorem th6 {i n : TarskiSet.{u}} (hi : isNatural i) (hn : isNatural n)
    (hseg : i ∈ FINSEQ_1.Seg n) : ((n -' i) +ᶜ FUNCT_3.one) ∈ FINSEQ_1.Seg n := by
  have ⟨h1i, hin⟩ := (FINSEQ_1.th1 hi).mp hseg
  have hge1 : FUNCT_3.one ≤ᵉ ((n -' i) +ᶜ FUNCT_3.one) := by
    rw [XCMPLX_0.add_comm (natC (subNat_isNat hn hi)) (natC one_isNat)]
    exact NAT_1.th11 one_isNat (subNat_isNat hn hi)
  have hle : ((n -' i) +ᶜ FUNCT_3.one) ≤ᵉ n := by
    rw [XREAL_1.th233 (natR hn) (natR hi) hin]
    have hsub : (n -ᶜ i) ≤ᵉ (n -ᶜ FUNCT_3.one) := XREAL_1.th13 (natR hn) (natR hn) one_isReal (natR hi) (XXREAL_0.le_refl (natE hn)) h1i
    have hadd := (XREAL_1.th6 (XREAL_0.sub_isReal (natR hn) (natR hi))
      (XREAL_0.sub_isReal (natR hn) one_isReal) one_isReal).mp hsub
    rwa [← XCMPLX_1.th27 (natC hn) (natC one_isNat)] at hadd
  exact (FINSEQ_1.th1 (NAT_1.add_isNatural (subNat_isNat hn hi) one_isNat)).mpr ⟨hge1, hle⟩

/-- `NAT_2:7` — `j < i → (i -' (j + 1)) + 1 = i -' j`. -/
theorem th7 {i j : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) (hji : j <ᵉ i) :
    ((i -' (j +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one) = (i -' j) := by
  have hj1i : (j +ᶜ FUNCT_3.one) ≤ᵉ i := nat_succ_le_of_lt hj hi hji
  rw [XREAL_1.th233 (natR hi) (natR (NAT_1.add_isNatural hj one_isNat)) hj1i,
      XREAL_1.th233 (natR hi) (natR hj) hji.1,
      XCMPLX_1.th36 (natC hi) (natC hj) (natC one_isNat),
      ← XCMPLX_1.th27 (XCMPLX_0.sub_isComplex (natC hi) (natC hj)) (natC one_isNat)]

/-- `NAT_2:8` — `j ≤ i → j -' i = 0`. -/
theorem th8 {i j : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) (hji : j ≤ᵉ i) :
    (j -' i) = ∅ := by
  by_cases heq : j = i
  · subst heq
    rw [XREAL_1.th233 (natR hi) (natR hi) (XXREAL_0.le_refl (natE hi)), XCMPLX_1.th14 (natC hi)]
  · have hneg : ¬ ((∅ : TarskiSet.{u}) ≤ᵉ (j -ᶜ i)) := by
      intro hge
      have hij := (XREAL_1.th9 (natR hi) (natR hj) (natR hi)).mpr (by rwa [XCMPLX_1.th14 (natC hi)])
      exact heq (XXREAL_0.th1 (natE hj) (natE hi) hji hij)
    rw [XREAL_0.def2 j i, ite_eq_right hneg]

/-- `NAT_2:9` — `i ≠ 0 ∧ j ≠ 0 → i -' j < i`. -/
theorem th9 {i j : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j)
    (hi0 : i ≠ ∅) (hj0 : j ≠ ∅) : (i -' j) <ᵉ i := by
  by_cases hji : j ≤ᵉ i
  · rw [XREAL_1.th233 (natR hi) (natR hj) hji]
    exact XREAL_1.th44 (natR hj) (natR hi) (nat_pos_of_ne_zero hj hj0)
  · have hij : i ≤ᵉ j := by
      rcases XXREAL_0.le_connected (natE hj) (natE hi) with h | h
      · exact absurd h hji
      · exact h
    rw [th8 hj hi hij]
    exact nat_pos_of_ne_zero hi hi0

/-- `NAT_2:10` — `k ≤ n → 2^n = 2^k * 2^(n -' k)`. -/
theorem th10 {k n : TarskiSet.{u}} (hk : isNatural k) (hn : isNatural n) (hkn : k ≤ᵉ n) :
    POWER.toPower XCMPLX_1.two n =
      POWER.toPower XCMPLX_1.two k *ᶜ POWER.toPower XCMPLX_1.two (n -' k) := by
  have hsum : n = k +ᶜ (n -' k) := by
    rw [XCMPLX_0.add_comm (natC hk) (natC (subNat_isNat hn hk)),
        XREAL_1.th235 (natR hn) (natR hk) hkn]
  have hpow := POWER.th27 two_isReal (natR hk) (natR (subNat_isNat hn hk)) zero_lt_two
  rwa [← hsum] at hpow

/-- `NAT_2:11` — `k ≤ n → 2^k ∣ 2^n`. -/
theorem th11 {k n : TarskiSet.{u}} (hk : isNatural k) (hn : isNatural n) (hkn : k ≤ᵉ n) :
    INT_1.divides (POWER.toPower XCMPLX_1.two k) (POWER.toPower XCMPLX_1.two n) := by
  rw [NAT_D.def3 (pow2_isNat hk) (pow2_isNat hn)]
  exact ⟨POWER.toPower XCMPLX_1.two (n -' k), pow2_isNat (subNat_isNat hn hk), th10 hk hn hkn⟩

/-- `NAT_2:12` — `0 < k ∧ n div k = 0 → n < k`. -/
theorem th12 {k n : TarskiSet.{u}} (hk : isNatural k) (hn : isNatural n)
    (hk0 : (∅ : TarskiSet.{u}) <ᵉ k) (hdiv : INT_1.intDiv n k = ∅) : n <ᵉ k := by
  have h := NAT_D.th2 hk hn hk0
  rw [hdiv, mul_zero_c (natC hk), zero_add_c (natC (NAT_D.lm2 hn hk))] at h
  rw [h]
  exact NAT_D.th1 hk hn hk0

/-- `NAT_2:13` — `0 < k ∧ k ≤ n → 1 ≤ n div k`. -/
theorem th13 {k n : TarskiSet.{u}} (hk : isNatural k) (hn : isNatural n)
    (hk0 : (∅ : TarskiSet.{u}) <ᵉ k) (hkn : k ≤ᵉ n) :
    FUNCT_3.one ≤ᵉ INT_1.intDiv n k := by
  have hne : INT_1.intDiv n k ≠ ∅ := by
    intro h0
    have hlt := th12 hk hn hk0 h0
    exact hlt.2 (XXREAL_0.th1 (natE hn) (natE hk) hlt.1 hkn)
  exact nat_one_le_of_ne_zero (NAT_D.lm1 hn hk) hne

/-- `NAT_2:14` — `k ≠ 0 → (n + k) div k = (n div k) + 1`. -/
theorem th14 {k n : TarskiSet.{u}} (hk : isNatural k) (hn : isNatural n) (hk0 : k ≠ ∅) :
    INT_1.intDiv (n +ᶜ k) k = INT_1.intDiv n k +ᶜ FUNCT_3.one := by
  have hkpos := nat_pos_of_ne_zero hk hk0
  symm
  rw [NAT_D.def1 (NAT_1.add_isNatural hn hk) hk (NAT_1.add_isNatural (NAT_D.lm1 hn hk) one_isNat)]
  refine Or.inl ⟨INT_1.intMod n k, NAT_D.lm2 hn hk, ?_, NAT_D.th1 hk hn hkpos⟩
  have hdiv := NAT_D.th2 hk hn hkpos
  have hmul : k *ᶜ (INT_1.intDiv n k +ᶜ FUNCT_3.one) = (k *ᶜ INT_1.intDiv n k) +ᶜ k := by
    rw [XCMPLX_1.th8 (natC hk) (natC (NAT_D.lm1 hn hk)) (natC one_isNat), mul_one_c (natC hk)]
  rw [hmul, XCMPLX_0.add_comm (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex (natC hk) (natC (NAT_D.lm1 hn hk))) (natC hk)) (natC (NAT_D.lm2 hn hk)),
      XCMPLX_1.th1 (natC (NAT_D.lm2 hn hk)) (XCMPLX_0.mul_isComplex (natC hk) (natC (NAT_D.lm1 hn hk))) (natC hk),
      XCMPLX_0.add_comm (natC (NAT_D.lm2 hn hk)) (XCMPLX_0.mul_isComplex (natC hk) (natC (NAT_D.lm1 hn hk))),
      ← hdiv]

/-- `NAT_2:15` — `k ∣ n ∧ 1 ≤ n ∧ 1 ≤ i ∧ i ≤ k → (n -' i) div k = (n div k) - 1`. -/
theorem th15 {i k n : TarskiSet.{u}} (hi : isNatural i) (hk : isNatural k) (hn : isNatural n)
    (hdvd : INT_1.divides k n) (h1n : FUNCT_3.one ≤ᵉ n) (h1i : FUNCT_3.one ≤ᵉ i) (hik : i ≤ᵉ k) :
    INT_1.intDiv (n -' i) k = INT_1.intDiv n k -ᶜ FUNCT_3.one := by
  have hkpos : (∅ : TarskiSet.{u}) <ᵉ k :=
    lt_of_lt_of_le_r zero_isReal one_isReal (natR hk) zero_lt_one
      (XXREAL_0.th2 (natE one_isNat) (natE hi) (natE hk) h1i hik)
  have h1k : FUNCT_3.one ≤ᵉ k := XXREAL_0.th2 (natE one_isNat) (natE hi) (natE hk) h1i hik
  have hkn : k ≤ᵉ n := by
    obtain ⟨t, ht, hnt⟩ := (NAT_D.def3 hk hn).mp hdvd
    have ht0 : t ≠ ∅ := by
      intro h0; subst h0; rw [mul_zero_c (natC hk)] at hnt
      have h10 := hnt ▸ h1n
      exact zero_lt_one.2 (XXREAL_0.th1 (natE zero_isNat) (natE one_isNat) zero_lt_one.1 h10)
    have h1t := nat_one_le_of_ne_zero ht ht0
    have h := XREAL_1.th64 (natR one_isNat) (natR ht) (natR hk) h1t (NAT_1.th2 hk)
    rw [one_mul_c (natC hk), XCMPLX_0.mul_comm (natC ht) (natC hk)] at h
    rwa [hnt]
  have h1div : FUNCT_3.one ≤ᵉ INT_1.intDiv n k := th13 hk hn hkpos hkn
  have hin : i ≤ᵉ n := XXREAL_0.th2 (natE hi) (natE hk) (natE hn) hik hkn
  have hdiv1Nat : isNatural (INT_1.intDiv n k -' FUNCT_3.one) := subNat_isNat (NAT_D.lm1 hn hk) one_isNat
  have hdiv1Eq : INT_1.intDiv n k -' FUNCT_3.one = INT_1.intDiv n k -ᶜ FUNCT_3.one :=
    XREAL_1.th233 (natR (NAT_D.lm1 hn hk)) one_isReal h1div
  rw [← hdiv1Eq]
  symm
  rw [NAT_D.def1 (subNat_isNat hn hi) hk hdiv1Nat]
  refine Or.inl ⟨k -' i, subNat_isNat hk hi, ?_, th9 hk hi hkpos.2.symm (lt_of_lt_of_le_r zero_isReal one_isReal (natR hi) zero_lt_one h1i).2.symm⟩
  have hnd : n = k *ᶜ INT_1.intDiv n k := (NAT_D.th3 hn hk).mp hdvd
  rw [XREAL_1.th233 (natR hn) (natR hi) hin, hdiv1Eq, XREAL_1.th233 (natR hk) (natR hi) hik]
  have hqC := natC (NAT_D.lm1 hn hk)
  rw [XCMPLX_1.th40 (natC hk) hqC (natC one_isNat), mul_one_c (natC hk),
      XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex (XCMPLX_0.mul_isComplex (natC hk) hqC) (natC hk)) (XCMPLX_0.sub_isComplex (natC hk) (natC hi)),
      ← XCMPLX_1.th29 (natC hk) (XCMPLX_0.sub_isComplex (XCMPLX_0.mul_isComplex (natC hk) hqC) (natC hk)) (natC hi),
      XCMPLX_0.add_comm (natC hk) (XCMPLX_0.sub_isComplex (XCMPLX_0.mul_isComplex (natC hk) hqC) (natC hk)),
      ← XCMPLX_1.th27 (XCMPLX_0.mul_isComplex (natC hk) hqC) (natC hk), ← hnd]

/-- `NAT_2:16` — `k ≤ n → (2^n) div (2^k) = 2^(n -' k)`. -/
theorem th16 {k n : TarskiSet.{u}} (hk : isNatural k) (hn : isNatural n) (hkn : k ≤ᵉ n) :
    INT_1.intDiv (POWER.toPower XCMPLX_1.two n) (POWER.toPower XCMPLX_1.two k) =
      POWER.toPower XCMPLX_1.two (n -' k) := by
  have hpos : (∅ : TarskiSet.{u}) <ᵉ POWER.toPower XCMPLX_1.two k :=
    POWER.th34 two_isReal (natR hk) zero_lt_two
  rw [th10 hk hn hkn]
  exact NAT_D.th18 (pow2_isNat hk) (pow2_isNat (subNat_isNat hn hk)) hpos.2.symm

/-- `NAT_2:17` — `0 < n → (2^n) mod 2 = 0`. -/
theorem th17 {n : TarskiSet.{u}} (hn : isNatural n) (hn0 : (∅ : TarskiSet.{u}) <ᵉ n) :
    INT_1.intMod (POWER.toPower XCMPLX_1.two n) XCMPLX_1.two = ∅ := by
  have h1n := nat_one_le_of_pos hn hn0
  rw [th10 one_isNat hn h1n, POWER.th25 two_isReal]
  exact NAT_D.th13 two_isNat (pow2_isNat (subNat_isNat hn one_isNat))

/-- `NAT_2:18` — `0 < n → (n mod 2 = 0 ↔ (n -' 1) mod 2 = 1)`. -/
theorem th18 {n : TarskiSet.{u}} (hn : isNatural n) (hn0 : (∅ : TarskiSet.{u}) <ᵉ n) :
    INT_1.intMod n XCMPLX_1.two = ∅ ↔ INT_1.intMod (n -' FUNCT_3.one) XCMPLX_1.two = FUNCT_3.one := by
  have h1n := nat_one_le_of_pos hn hn0
  have hn1 := subNat_isNat hn one_isNat
  have hsum : n = (n -' FUNCT_3.one) +ᶜ FUNCT_3.one := (XREAL_1.th235 (natR hn) one_isReal h1n).symm
  constructor
  · intro h0
    rcases NAT_D.th12 hn1 with hm0 | hm1
    · exfalso
      have hdiv := NAT_D.th2 two_isNat hn1 zero_lt_two
      rw [hm0, add_zero_c (XCMPLX_0.mul_isComplex (natC two_isNat) (natC (NAT_D.lm1 hn1 two_isNat)))] at hdiv
      have hmod1 : INT_1.intMod n XCMPLX_1.two = FUNCT_3.one := by
        symm
        rw [NAT_D.def2 hn two_isNat one_isNat]
        exact Or.inl ⟨INT_1.intDiv (n -' FUNCT_3.one) XCMPLX_1.two, NAT_D.lm1 hn1 two_isNat,
          by rw [← hdiv, ← hsum], one_lt_two⟩
      rw [h0] at hmod1
      exact one_ne_zero hmod1.symm
    · exact hm1
  · intro h1
    have hdiv := NAT_D.th2 two_isNat hn1 zero_lt_two
    rw [h1] at hdiv
    have hnEq : n = XCMPLX_1.two *ᶜ (INT_1.intDiv (n -' FUNCT_3.one) XCMPLX_1.two +ᶜ FUNCT_3.one) := by
      have h1 : XCMPLX_1.two *ᶜ (INT_1.intDiv (n -' FUNCT_3.one) XCMPLX_1.two +ᶜ FUNCT_3.one) =
          (XCMPLX_1.two *ᶜ INT_1.intDiv (n -' FUNCT_3.one) XCMPLX_1.two) +ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) := by
        rw [XCMPLX_1.th8 (natC two_isNat) (natC (NAT_D.lm1 hn1 two_isNat)) (natC one_isNat),
            mul_one_c (natC two_isNat), ← two_eq_one_add_one]
      rw [h1, XCMPLX_1.th1 (XCMPLX_0.mul_isComplex (natC two_isNat) (natC (NAT_D.lm1 hn1 two_isNat))) (natC one_isNat) (natC one_isNat),
          ← hdiv, ← hsum]
    rw [hnEq]
    exact NAT_D.th13 two_isNat (NAT_1.add_isNatural (NAT_D.lm1 hn1 two_isNat) one_isNat)

/-- `NAT_2:19` — `n ≠ 0 ∧ n ≠ 1 → 1 < n`. -/
theorem th19 {n : TarskiSet.{u}} (hn : isNatural n) (hn0 : n ≠ ∅) (hn1 : n ≠ FUNCT_3.one) :
    FUNCT_3.one <ᵉ n :=
  ⟨nat_one_le_of_ne_zero hn hn0, fun h => hn1 h.symm⟩

/-- `NAT_2:20` — `n ≤ k ∧ k < n + n → k div n = 1`. -/
theorem th20 {k n : TarskiSet.{u}} (hk : isNatural k) (hn : isNatural n)
    (hnk : n ≤ᵉ k) (hk2n : k <ᵉ (n +ᶜ n)) :
    INT_1.intDiv k n = FUNCT_3.one := by
  symm
  rw [NAT_D.def1 hk hn one_isNat]
  refine Or.inl ⟨k -' n, subNat_isNat hk hn, ?_, ?_⟩
  · rw [mul_one_c (natC hn), XCMPLX_0.add_comm (natC hn) (natC (subNat_isNat hk hn)),
        XREAL_1.th235 (natR hk) (natR hn) hnk]
  · rw [XREAL_1.th233 (natR hk) (natR hn) hnk]
    have h := (XREAL_1.th9 (natR hk) (natR (NAT_1.add_isNatural hn hn)) (natR hn)).mp hk2n.1
    have hlt : (k -ᶜ n) <ᵉ ((n +ᶜ n) -ᶜ n) := by
      refine ⟨h, fun heq => hk2n.2 ?_⟩
      have h1 : ((k -ᶜ n) +ᶜ n) = (((n +ᶜ n) -ᶜ n) +ᶜ n) := congrArg (fun z => z +ᶜ n) heq
      rwa [← XCMPLX_1.th27 (natC hk) (natC hn), ← XCMPLX_1.th27 (natC (NAT_1.add_isNatural hn hn)) (natC hn)] at h1
    rw [← XCMPLX_1.th26 (natC hn) (natC hn)] at hlt; exact hlt

/-- `NAT_2:21` — `n is even ↔ n mod 2 = 0`. -/
theorem th21 {n : TarskiSet.{u}} (hn : isNatural n) :
    ABIAN.isEven n ↔ INT_1.intMod n XCMPLX_1.two = ∅ := by
  constructor
  · intro hev
    obtain ⟨k, hk, hnk⟩ := (ABIAN.def2 hn).mp hev
    rw [hnk]
    exact NAT_D.th13 two_isNat ((ORDINAL1.def12 _).mpr hk)
  · intro h0
    have hdiv := NAT_D.th2 two_isNat hn zero_lt_two
    rw [h0, add_zero_c (XCMPLX_0.mul_isComplex (natC two_isNat) (natC (NAT_D.lm1 hn two_isNat)))] at hdiv
    exact (ABIAN.def2 hn).mpr ⟨INT_1.intDiv n XCMPLX_1.two, NAT_D.intDiv_mem_NAT hn two_isNat, hdiv⟩

/-- `NAT_2:22` — `n is odd ↔ n mod 2 = 1`. -/
theorem th22 {n : TarskiSet.{u}} (hn : isNatural n) :
    ABIAN.isOdd n ↔ INT_1.intMod n XCMPLX_1.two = FUNCT_3.one := by
  have hnot : ABIAN.isOdd n ↔ INT_1.intMod n XCMPLX_1.two ≠ ∅ := by
    change ¬ ABIAN.isEven n ↔ _; exact not_congr (th21 hn)
  rw [hnot]
  constructor
  · intro hne
    exact (NAT_D.th12 hn).resolve_left hne
  · intro h1 h0; rw [h1] at h0; exact one_ne_zero h0

/-- `NAT_2:23` — `1 ≤ t ∧ k ≤ n ∧ (2 * t) ∣ k → (n div t is even ↔ (n -' k) div t is even)`. -/
theorem th23 {k n t : TarskiSet.{u}} (hk : isNatural k) (hn : isNatural n) (ht : isNatural t)
    (h1t : FUNCT_3.one ≤ᵉ t) (hkn : k ≤ᵉ n) (hdvd : INT_1.divides (XCMPLX_1.two *ᶜ t) k) :
    ABIAN.isEven (INT_1.intDiv n t) ↔ ABIAN.isEven (INT_1.intDiv (n -' k) t) := by
  have htpos : (∅ : TarskiSet.{u}) <ᵉ t :=
    lt_of_lt_of_le_r zero_isReal one_isReal (natR ht) zero_lt_one h1t
  have h2tNat : isNatural (XCMPLX_1.two *ᶜ t) := NAT_1.mul_isNatural two_isNat ht
  obtain ⟨r, hr, hkr⟩ := (NAT_D.def3 h2tNat hk).mp hdvd
  -- Notice: k = (2 * t) * r = t * (2 * r), so n = (n -' k) + k
  -- Hence n div t = (n -' k) div t + 2 * r! That proves BOTH directions in 5 lines!!
  have h2rNat : isNatural (XCMPLX_1.two *ᶜ r) := NAT_1.mul_isNatural two_isNat hr
  have hdivEq : INT_1.intDiv n t = INT_1.intDiv (n -' k) t +ᶜ (XCMPLX_1.two *ᶜ r) := by
    symm
    rw [NAT_D.def1 hn ht (NAT_1.add_isNatural (NAT_D.lm1 (subNat_isNat hn hk) ht) h2rNat)]
    refine Or.inl ⟨INT_1.intMod (n -' k) t, NAT_D.lm2 (subNat_isNat hn hk) ht, ?_,
      NAT_D.th1 ht (subNat_isNat hn hk) htpos⟩
    have hsub := NAT_D.th2 ht (subNat_isNat hn hk) htpos
    have hnk : n = (n -' k) +ᶜ k := (XREAL_1.th235 (natR hn) (natR hk) hkn).symm
    have hkr' : k = t *ᶜ (XCMPLX_1.two *ᶜ r) := by
      rw [hkr, XCMPLX_0.mul_comm (natC two_isNat) (natC ht),
          ← XCMPLX_1.th4 (natC ht) (natC two_isNat) (natC hr)]
    rw [XCMPLX_1.th8 (natC ht) (natC (NAT_D.lm1 (subNat_isNat hn hk) ht)) (natC h2rNat),
        ← hkr',
        XCMPLX_0.add_comm (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex (natC ht) (natC (NAT_D.lm1 (subNat_isNat hn hk) ht))) (natC hk)) (natC (NAT_D.lm2 (subNat_isNat hn hk) ht)),
        XCMPLX_1.th1 (natC (NAT_D.lm2 (subNat_isNat hn hk) ht)) (XCMPLX_0.mul_isComplex (natC ht) (natC (NAT_D.lm1 (subNat_isNat hn hk) ht))) (natC hk),
        XCMPLX_0.add_comm (natC (NAT_D.lm2 (subNat_isNat hn hk) ht)) (XCMPLX_0.mul_isComplex (natC ht) (natC (NAT_D.lm1 (subNat_isNat hn hk) ht))),
        ← hsub, ← hnk]
  rw [hdivEq]
  have h2rEv : ABIAN.isEven (XCMPLX_1.two *ᶜ r) := ABIAN.two_mul_isEven (INT_1.natural_isInteger hr)
  have hqInt := INT_1.natural_isInteger (NAT_D.lm1 (subNat_isNat hn hk) ht)
  have h2rInt := INT_1.natural_isInteger h2rNat
  constructor
  · intro hev
    by_cases hq : ABIAN.isEven (INT_1.intDiv (n -' k) t)
    · exact hq
    · exfalso
      have hodd : ABIAN.isOdd (INT_1.intDiv (n -' k) t +ᶜ (XCMPLX_1.two *ᶜ r)) :=
        ABIAN.odd_add_even_isOdd hqInt h2rInt hq h2rEv
      exact hodd hev
  · intro hq
    exact ABIAN.even_add_even_isEven hqInt h2rInt hq h2rEv

/-- `NAT_2:24` — `n ≤ m → n div k ≤ m div k`. -/
theorem th24 {k m n : TarskiSet.{u}} (hk : isNatural k) (hm : isNatural m) (hn : isNatural n)
    (hnm : n ≤ᵉ m) : INT_1.intDiv n k ≤ᵉ INT_1.intDiv m k := by
  by_cases hk0 : k = ∅
  · subst hk0
    rw [INT_1.th48 (INT_1.natural_isInteger hn), INT_1.th48 (INT_1.natural_isInteger hm)]
    exact XXREAL_0.le_refl (natE zero_isNat)
  · have hkpos := nat_pos_of_ne_zero hk hk0
    have hqn := NAT_D.lm1 hn hk
    have hqm := NAT_D.lm1 hm hk
    rcases XXREAL_0.le_connected (natE hqn) (natE hqm) with hle | hle
    · exact hle
    · by_cases heq : INT_1.intDiv n k = INT_1.intDiv m k
      · rw [heq]; exact XXREAL_0.le_refl (natE hqm)
      · exfalso
        have hqm_lt_qn : INT_1.intDiv m k <ᵉ INT_1.intDiv n k := ⟨hle, fun h => heq h.symm⟩
        have hqm1_le : INT_1.intDiv m k +ᶜ FUNCT_3.one ≤ᵉ INT_1.intDiv n k := nat_succ_le_of_lt hqm hqn hqm_lt_qn
        have hmEq := NAT_D.th2 hk hm hkpos
        have hnEq := NAT_D.th2 hk hn hkpos
        have hrm_lt : INT_1.intMod m k <ᵉ k := NAT_D.th1 hk hm hkpos
        have hm_lt : m <ᵉ k *ᶜ (INT_1.intDiv m k +ᶜ FUNCT_3.one) := by
          have hstep : (k *ᶜ INT_1.intDiv m k) +ᶜ INT_1.intMod m k <ᵉ (k *ᶜ INT_1.intDiv m k) +ᶜ k := by
            rw [XCMPLX_0.add_comm (natC (NAT_1.mul_isNatural hk hqm)) (natC (NAT_D.lm2 hm hk)),
                XCMPLX_0.add_comm (natC (NAT_1.mul_isNatural hk hqm)) (natC hk)]
            exact XREAL_1.th8 (natR (NAT_D.lm2 hm hk)) (natR hk) (natR (NAT_1.mul_isNatural hk hqm))
              (natR (NAT_1.mul_isNatural hk hqm)) hrm_lt (XXREAL_0.le_refl (natE (NAT_1.mul_isNatural hk hqm)))
          rw [XCMPLX_1.th8 (natC hk) (natC hqm) (natC one_isNat), mul_one_c (natC hk)]
          rwa [← hmEq] at hstep
        have hmul_le : k *ᶜ (INT_1.intDiv m k +ᶜ FUNCT_3.one) ≤ᵉ k *ᶜ INT_1.intDiv n k := by
          rw [XCMPLX_0.mul_comm (natC hk) (natC (NAT_1.add_isNatural hqm one_isNat)), XCMPLX_0.mul_comm (natC hk) (natC hqn)]
          exact XREAL_1.th64 (natR (NAT_1.add_isNatural hqm one_isNat)) (natR hqn) (natR hk) hqm1_le (NAT_1.th2 hk)
        have hkn_le_n : k *ᶜ INT_1.intDiv n k ≤ᵉ n := by
          have h := NAT_1.th11 (NAT_1.mul_isNatural hk hqn) (NAT_D.lm2 hn hk)
          rwa [← hnEq] at h
        have hm_lt_n : m <ᵉ n :=
          lt_of_lt_of_le_r (natR hm) (natR (NAT_1.mul_isNatural hk (NAT_1.add_isNatural hqm one_isNat))) (natR hn)
            hm_lt (XXREAL_0.th2 (natE (NAT_1.mul_isNatural hk (NAT_1.add_isNatural hqm one_isNat)))
              (natE (NAT_1.mul_isNatural hk hqn)) (natE hn) hmul_le hkn_le_n)
        exact hm_lt_n.2 (XXREAL_0.th1 (natE hm) (natE hn) hm_lt_n.1 hnm)

/-- `NAT_2:25` — `k ≤ 2 * n → (k + 1) div 2 ≤ n`. -/
theorem th25 {k n : TarskiSet.{u}} (hk : isNatural k) (hn : isNatural n)
    (hle : k ≤ᵉ (XCMPLX_1.two *ᶜ n)) :
    INT_1.intDiv (k +ᶜ FUNCT_3.one) XCMPLX_1.two ≤ᵉ n := by
  have h2n := NAT_1.mul_isNatural two_isNat hn
  have hle1 : (k +ᶜ FUNCT_3.one) ≤ᵉ ((XCMPLX_1.two *ᶜ n) +ᶜ FUNCT_3.one) :=
    (XREAL_1.th6 (natR hk) (natR h2n) one_isReal).mp hle
  have hdiv := th24 two_isNat (NAT_1.add_isNatural h2n one_isNat) (NAT_1.add_isNatural hk one_isNat) hle1
  have h2n1 : INT_1.intDiv ((XCMPLX_1.two *ᶜ n) +ᶜ FUNCT_3.one) XCMPLX_1.two = n := by
    symm
    rw [NAT_D.def1 (NAT_1.add_isNatural h2n one_isNat) two_isNat hn]
    exact Or.inl ⟨FUNCT_3.one, one_isNat, rfl, one_lt_two⟩
  rwa [h2n1] at hdiv

/-- `NAT_2:26` — `n is even → n div 2 = (n + 1) div 2`. -/
theorem th26 {n : TarskiSet.{u}} (hn : isNatural n) (hev : ABIAN.isEven n) :
    INT_1.intDiv n XCMPLX_1.two = INT_1.intDiv (n +ᶜ FUNCT_3.one) XCMPLX_1.two := by
  have hdiv := NAT_D.th2 two_isNat hn zero_lt_two
  rw [(th21 hn).mp hev, add_zero_c (XCMPLX_0.mul_isComplex (natC two_isNat) (natC (NAT_D.lm1 hn two_isNat)))] at hdiv
  rw [NAT_D.def1 (NAT_1.add_isNatural hn one_isNat) two_isNat (NAT_D.lm1 hn two_isNat)]
  exact Or.inl ⟨FUNCT_3.one, one_isNat, by rw [← hdiv], one_lt_two⟩

/-- `NAT_2:27` — `(n div k) div i = n div (k * i)`. -/
theorem th27 {i k n : TarskiSet.{u}} (hi : isNatural i) (hk : isNatural k) (hn : isNatural n) :
    INT_1.intDiv (INT_1.intDiv n k) i = INT_1.intDiv n (k *ᶜ i) := by
  by_cases hi0 : i = ∅
  · subst hi0
    rw [mul_zero_c (natC hk), INT_1.th48 (INT_1.natural_isInteger (NAT_D.lm1 hn hk)),
        INT_1.th48 (INT_1.natural_isInteger hn)]
  · by_cases hk0 : k = ∅
    · subst hk0
      rw [zero_mul_c (natC hi), INT_1.th48 (INT_1.natural_isInteger hn), th2 hi]
    · have hipos := nat_pos_of_ne_zero hi hi0
      have hkpos := nat_pos_of_ne_zero hk hk0
      have hq := NAT_D.lm1 (NAT_D.lm1 hn hk) hi
      rw [NAT_D.def1 hn (NAT_1.mul_isNatural hk hi) hq]
      have ht2 := NAT_D.lm2 (NAT_D.lm1 hn hk) hi
      have ht1 := NAT_D.lm2 hn hk
      have heq2 := NAT_D.th2 hi (NAT_D.lm1 hn hk) hipos
      have heq1 := NAT_D.th2 hk hn hkpos
      have hlt2 : INT_1.intMod (INT_1.intDiv n k) i <ᵉ i := NAT_D.th1 hi (NAT_D.lm1 hn hk) hipos
      have hlt1 : INT_1.intMod n k <ᵉ k := NAT_D.th1 hk hn hkpos
      have ht21_le : INT_1.intMod (INT_1.intDiv n k) i +ᶜ FUNCT_3.one ≤ᵉ i :=
        nat_succ_le_of_lt ht2 hi hlt2
      have hkt21_le : k *ᶜ (INT_1.intMod (INT_1.intDiv n k) i +ᶜ FUNCT_3.one) ≤ᵉ k *ᶜ i := by
        rw [XCMPLX_0.mul_comm (natC hk) (natC (NAT_1.add_isNatural ht2 one_isNat)), XCMPLX_0.mul_comm (natC hk) (natC hi)]
        exact XREAL_1.th64 (natR (NAT_1.add_isNatural ht2 one_isNat)) (natR hi) (natR hk) ht21_le (NAT_1.th2 hk)
      have hrem_lt : (k *ᶜ INT_1.intMod (INT_1.intDiv n k) i) +ᶜ INT_1.intMod n k <ᵉ k *ᶜ i := by
        have h1 : (k *ᶜ INT_1.intMod (INT_1.intDiv n k) i) +ᶜ INT_1.intMod n k <ᵉ
            (k *ᶜ INT_1.intMod (INT_1.intDiv n k) i) +ᶜ k := by
          rw [XCMPLX_0.add_comm (natC (NAT_1.mul_isNatural hk ht2)) (natC ht1),
              XCMPLX_0.add_comm (natC (NAT_1.mul_isNatural hk ht2)) (natC hk)]
          exact XREAL_1.th8 (natR ht1) (natR hk) (natR (NAT_1.mul_isNatural hk ht2))
            (natR (NAT_1.mul_isNatural hk ht2)) hlt1 (XXREAL_0.le_refl (natE (NAT_1.mul_isNatural hk ht2)))
        have h2 : (k *ᶜ INT_1.intMod (INT_1.intDiv n k) i) +ᶜ k =
            k *ᶜ (INT_1.intMod (INT_1.intDiv n k) i +ᶜ FUNCT_3.one) := by
          rw [XCMPLX_1.th8 (natC hk) (natC ht2) (natC one_isNat), mul_one_c (natC hk)]
        rw [h2] at h1
        exact lt_of_lt_of_le_r (natR (NAT_1.add_isNatural (NAT_1.mul_isNatural hk ht2) ht1))
          (natR (NAT_1.mul_isNatural hk (NAT_1.add_isNatural ht2 one_isNat)))
          (natR (NAT_1.mul_isNatural hk hi)) h1 hkt21_le
      refine Or.inl ⟨(k *ᶜ INT_1.intMod (INT_1.intDiv n k) i) +ᶜ INT_1.intMod n k,
        NAT_1.add_isNatural (NAT_1.mul_isNatural hk ht2) ht1, ?_, hrem_lt⟩
      have hbody : ((k *ᶜ i) *ᶜ INT_1.intDiv (INT_1.intDiv n k) i) +ᶜ
          ((k *ᶜ INT_1.intMod (INT_1.intDiv n k) i) +ᶜ INT_1.intMod n k) =
          (k *ᶜ INT_1.intDiv n k) +ᶜ INT_1.intMod n k := by
        rw [XCMPLX_1.th1 (natC (NAT_1.mul_isNatural (NAT_1.mul_isNatural hk hi) hq))
              (natC (NAT_1.mul_isNatural hk ht2)) (natC ht1),
            ← XCMPLX_1.th4 (natC hk) (natC hi) (natC hq),
            ← XCMPLX_1.th8 (natC hk) (natC (NAT_1.mul_isNatural hi hq)) (natC ht2),
            ← heq2]
      rw [hbody, ← heq1]

/-! ## Trivial / Non-trivial Natural Numbers (`Def1`, registration, `Th28`–`Th29`, `sch_Indfrom2`) -/

/-- `NAT_2:def 1` — redefinition of `trivial` for natural numbers: `n is trivial ↔ n = 0 ∨ n = 1`. -/
theorem def1 {n : TarskiSet.{u}} (hn : isNatural n) :
    ZFMISC_1.isTrivial n ↔ n = ∅ ∨ n = FUNCT_3.one := by
  constructor
  · intro htr
    by_cases h0 : n = ∅
    · exact Or.inl h0
    · by_cases h1 : n = FUNCT_3.one
      · exact Or.inr h1
      · exfalso
        have hgt1 : FUNCT_3.one <ᵉ n := th19 hn h0 h1
        have h0n : (∅ : TarskiSet.{u}) ∈ n := by
          rw [AXIOMS.th4 hn, AXIOMS.sep_iff]; exact ⟨(ORDINAL1.def12 _).mp zero_isNat, nat_pos_of_ne_zero hn h0⟩
        have h1n : (FUNCT_3.one : TarskiSet.{u}) ∈ n := by
          rw [AXIOMS.th4 hn, AXIOMS.sep_iff]; exact ⟨(ORDINAL1.def12 _).mp one_isNat, hgt1⟩
        exact one_ne_zero (htr FUNCT_3.one ∅ h1n h0n)
  · rintro (rfl | rfl)
    · intro a b ha _; exact ((XBOOLE_0.empty_iff _).mp ha).elim
    · intro a b ha hb
      rw [ORDINAL3.th15] at ha hb
      rw [(TARSKI.def1 ∅ a).mp ha, (TARSKI.def1 ∅ b).mp hb]

/-- Existential registration: `non trivial` for `Nat`. -/
theorem reg_nat_nonTrivial : ∃ n : TarskiSet.{u}, isNatural n ∧ ¬ ZFMISC_1.isTrivial n :=
  ⟨XCMPLX_1.two, two_isNat, fun htr => by
    rcases (def1 two_isNat).mp htr with h0 | h1
    · exact two_ne_zero h0
    · exact one_lt_two.2 h1.symm⟩

/-- `NAT_2:28` — `k is non trivial ↔ k ≠ 0 ∧ k ≠ 1`. -/
theorem th28 {k : TarskiSet.{u}} (hk : isNatural k) :
    ¬ ZFMISC_1.isTrivial k ↔ k ≠ ∅ ∧ k ≠ FUNCT_3.one := by
  rw [def1 hk, not_or]

/-- `NAT_2:29` — `k is non trivial → 2 ≤ k`. -/
theorem th29 {k : TarskiSet.{u}} (hk : isNatural k) (hnt : ¬ ZFMISC_1.isTrivial k) :
    XCMPLX_1.two ≤ᵉ k := by
  have ⟨h0, h1⟩ := (th28 hk).mp hnt
  have hgt1 := th19 hk h0 h1
  rw [two_eq_one_add_one]
  exact nat_succ_le_of_lt one_isNat hk hgt1

/-- `NAT_2:sch 2` (`Indfrom2`) — induction on non-trivial natural numbers starting at `2`. -/
theorem sch_Indfrom2 (P : TarskiSet.{u} → Prop)
    (h2 : P XCMPLX_1.two)
    (hstep : ∀ k, isNatural k → ¬ ZFMISC_1.isTrivial k → P k → P (k +ᶜ FUNCT_3.one)) :
    ∀ k, isNatural k → ¬ ZFMISC_1.isTrivial k → P k := by
  intro k hk
  refine NAT_1.sch_NatInd (fun m => ¬ ZFMISC_1.isTrivial m → P m) ?_ ?_ k hk
  · intro hnt; exact absurd ((def1 zero_isNat).mpr (Or.inl rfl)) hnt
  · intro m hm ih hnt
    by_cases hm0 : m = ∅
    · subst hm0
      rw [zero_add_c (natC one_isNat)] at hnt
      exact absurd ((def1 one_isNat).mpr (Or.inr rfl)) hnt
    · by_cases hm1 : m = FUNCT_3.one
      · subst hm1; rw [← two_eq_one_add_one]; exact h2
      · have hmnt : ¬ ZFMISC_1.isTrivial m := (th28 hm).mpr ⟨hm0, hm1⟩
        exact hstep m hm hmnt (ih hmnt)

/-! ## Addenda (`Th30`) -/

/-- `NAT_2:30` — `(i -' j) -' k = i -' (j + k)`. -/
theorem th30 {i j k : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) (hk : isNatural k) :
    ((i -' j) -' k) = (i -' (j +ᶜ k)) := by
  rcases XXREAL_0.le_connected (natE hi) (natE hj) with hij | hji
  · rw [th8 hj hi hij, th8 hk zero_isNat (NAT_1.th2 hk),
        th8 (NAT_1.add_isNatural hj hk) hi
          (XXREAL_0.th2 (natE hi) (natE hj) (natE (NAT_1.add_isNatural hj hk)) hij (NAT_1.th11 hj hk))]
  · have hsub := XREAL_1.th233 (natR hi) (natR hj) hji
    have hijNat : isNatural (i -' j) := subNat_isNat hi hj
    rcases XXREAL_0.le_connected (natE hijNat) (natE hk) with hlek | hkle
    · have hijk : i ≤ᵉ (j +ᶜ k) := by
        have h1 := (XREAL_1.th6 (natR hijNat) (natR hk) (natR hj)).mp hlek
        rwa [XREAL_1.th235 (natR hi) (natR hj) hji, XCMPLX_0.add_comm (natC hk) (natC hj)] at h1
      rw [th8 hk hijNat hlek, th8 (NAT_1.add_isNatural hj hk) hi hijk]
    · have hjk_le_i : (j +ᶜ k) ≤ᵉ i := by
        have h1 := (XREAL_1.th6 (natR hk) (natR hijNat) (natR hj)).mp hkle
        rwa [XREAL_1.th235 (natR hi) (natR hj) hji, XCMPLX_0.add_comm (natC hk) (natC hj)] at h1
      rw [XREAL_1.th233 (natR hijNat) (natR hk) hkle, hsub,
          XREAL_1.th233 (natR hi) (natR (NAT_1.add_isNatural hj hk)) hjk_le_i,
          XCMPLX_1.th36 (natC hi) (natC hj) (natC hk)]

end NAT_2
