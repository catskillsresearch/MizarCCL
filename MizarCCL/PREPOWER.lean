module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.SUBSET_1
public import MizarCCL.NUMBERS
public import MizarCCL.ORDINAL1
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XXREAL_1
public import MizarCCL.XXREAL_2
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.RAT_1
public import MizarCCL.NAT_D
public import MizarCCL.INT_2
public import MizarCCL.COMPLEX1
public import MizarCCL.ABSVALUE
public import MizarCCL.SQUARE_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.VALUED_0
public import MizarCCL.VALUED_1
public import MizarCCL.SEQ_1
public import MizarCCL.SEQ_2
public import MizarCCL.COMSEQ_2
public import MizarCCL.SEQM_3
public import MizarCCL.SEQ_4
public import MizarCCL.NEWTON

/-!
# PREPOWER — Real Exponents and Logarithms (Preliminaries)

Translation of `vendor/mml/prepower.miz` (100 theorems, 7 definitions with 1 canceled,
4 redefinitions, 4 registrations, 0 schemes).
-/

@[expose] public section

namespace PREPOWER

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ" => XCMPLX_0.neg
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

-- ============================================================================
-- Internal helpers
-- ============================================================================

private theorem rc {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  XREAL_0.real_isComplex hx

private theorem re {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  XXREAL_0.real_isExtReal hx

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  NUMBERS.zero_mem_NAT

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ := by
  apply TARSKI.th1; intro x
  constructor
  · intro hx; exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx)
  · intro hx; rcases (XBOOLE_0.def3 _ _ x).mp hx with h0 | h1
    · exact ((XBOOLE_0.empty_iff x).mp h0).elim
    · exact h1

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  show (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.NAT
  rw [one_eq_succ_zero]
  exact (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1

private theorem nat_mem_NAT {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n ∈ NUMBERS.NAT :=
  (ORDINAL1.def12 n).mp hn

theorem mem_NAT_nat {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : ORDINAL1.isNatural n :=
  (ORDINAL1.def12 n).mpr hn

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  NUMBERS.NAT_sub_REAL n (nat_mem_NAT hn)

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := nat_isReal zero_isNatural
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := nat_isReal one_isNatural

private theorem two_eq_one_add_one : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one :=
  NAT_1.th38 one_isNatural

private theorem two_isNatural : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) :=
  two_eq_one_add_one ▸ NAT_1.add_isNatural one_isNatural one_isNatural

private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) := nat_isReal two_isNatural

private theorem three_isNatural : ORDINAL1.isNatural (XCMPLX_1.two +ᶜ FUNCT_3.one : TarskiSet.{u}) :=
  NAT_1.add_isNatural two_isNatural one_isNatural

private theorem three_isReal : XREAL_0.isReal (XCMPLX_1.two +ᶜ FUNCT_3.one : TarskiSet.{u}) :=
  nat_isReal three_isNatural

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨NAT_1.th2 one_isNatural, fun h => by
    have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 _ _).mpr rfl
    rw [← h] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem⟩

private theorem le_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hbc : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (re ha) (re hb) (re hc) hab hbc

private theorem le_antisymm_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hab : a ≤ᵉ b) (hba : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (re ha) (re hb) hab hba

private theorem lt_of_le_of_lt_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc hab hbc.1, fun h => hbc.2 (le_antisymm_r hb hc hbc.1 (h ▸ hab))⟩

private theorem lt_of_lt_of_le_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hbc : b ≤ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc hab.1 hbc, fun h => hab.2 (le_antisymm_r ha hb hab.1 (h ▸ hbc))⟩

private theorem lt_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  lt_of_lt_of_le_r ha hb hc hab hbc.1

private theorem lt_asymm_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (h1 : a <ᵉ b) (h2 : b <ᵉ a) : False :=
  h1.2 (le_antisymm_r ha hb h1.1 h2.1)

private theorem neg_zero_c : (-ᶜ (∅ : TarskiSet.{u})) = ∅ := by
  have h0 := rc zero_isReal
  have h1 := XCMPLX_0.def6 h0
  rw [XCMPLX_0.add_comm h0 (XCMPLX_0.neg_isComplex h0)] at h1
  have h3 : (∅ : TarskiSet.{u}) +ᶜ (∅ : TarskiSet.{u}) = ∅ := by
    have := XCMPLX_1.th27 h0 h0; rw [XCMPLX_0.def8, XCMPLX_0.def6 h0] at this; exact this.symm
  exact XCMPLX_1.th2 (XCMPLX_0.neg_isComplex h0) h0 h0 (h1.trans h3.symm)

private theorem add_zero_r {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : x +ᶜ ∅ = x := by
  have h := XCMPLX_1.th17 (rc hx) (rc hx)
  have h0 : x -ᶜ x = ∅ := XCMPLX_1.th14 (rc hx)
  rw [h0, XCMPLX_0.def8, neg_zero_c] at h; exact h.symm

private theorem zero_add_r {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : ∅ +ᶜ x = x := by
  rw [XCMPLX_0.add_comm (rc zero_isReal) (rc hx)]; exact add_zero_r hx

private theorem mul_one_r {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : x *ᶜ FUNCT_3.one = x := by
  have h := NEWTON.th5 (rc hx)
  have h0 : (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one = FUNCT_3.one := zero_add_r one_isReal
  rw [← h0, NEWTON.th6 (rc hx) zero_isNatural, NEWTON.th4, XCMPLX_0.mul_comm (rc one_isReal) (rc hx)] at h
  exact h

private theorem one_mul_r {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : FUNCT_3.one *ᶜ x = x := by
  rw [XCMPLX_0.mul_comm (rc one_isReal) (rc hx)]; exact mul_one_r hx

private theorem zero_mul_r {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : ∅ *ᶜ x = ∅ := by
  have h0 : (∅ : TarskiSet.{u}) +ᶜ (∅ : TarskiSet.{u}) = ∅ := add_zero_r zero_isReal
  have h1 : x *ᶜ (∅ : TarskiSet.{u}) = x *ᶜ ∅ +ᶜ x *ᶜ ∅ := by
    have := XCMPLX_1.th8 (rc hx) (rc zero_isReal) (rc zero_isReal); rwa [h0] at this
  have h2 : (x *ᶜ ∅) +ᶜ (x *ᶜ ∅) = (∅ : TarskiSet.{u}) +ᶜ (x *ᶜ ∅) := by
    rw [← h1, zero_add_r (XREAL_0.mul_isReal hx zero_isReal)]
  rw [XCMPLX_0.mul_comm (rc zero_isReal) (rc hx)]
  exact XCMPLX_1.th2 (rc (XREAL_0.mul_isReal hx zero_isReal)) (rc zero_isReal) (rc (XREAL_0.mul_isReal hx zero_isReal)) h2

private theorem mul_zero_r {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : x *ᶜ ∅ = ∅ := by
  rw [XCMPLX_0.mul_comm (rc hx) (rc zero_isReal)]; exact zero_mul_r hx

private theorem sub_add_c {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a -ᶜ b) +ᶜ b = a := (XCMPLX_1.th27 (rc ha) (rc hb)).symm

private theorem add_sub_c {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a +ᶜ b) -ᶜ b = a := (XCMPLX_1.th26 (rc ha) (rc hb)).symm

private theorem add_sub_left_c {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a +ᶜ b) -ᶜ a = b := by rw [XCMPLX_0.add_comm (rc ha) (rc hb)]; exact add_sub_c hb ha

theorem pow_isReal {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n) :
    XREAL_0.isReal (NEWTON.pow a n) := by
  refine NAT_1.sch_NatInd (P := fun k => XREAL_0.isReal (NEWTON.pow a k)) ?_ ?_ n hn
  · rw [NEWTON.th4]; exact one_isReal
  · intro m hm ih; rw [NEWTON.th6 (rc ha) hm]; exact XREAL_0.mul_isReal ih ha

private theorem NAT_nonempty : (NUMBERS.NAT : TarskiSet.{u}) ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff _).mp (h ▸ NUMBERS.zero_mem_NAT)

private theorem REAL_nonempty : (NUMBERS.REAL : TarskiSet.{u}) ≠ ∅ :=
  fun h => by
    have h0 : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := zero_isReal
    rw [h] at h0; exact (XBOOLE_0.empty_iff _).mp h0

private theorem seq_dom {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    RELAT_1.dom s = NUMBERS.NAT := hs.2.1 REAL_nonempty

private theorem realSeq_apply_isReal {s n : TarskiSet.{u}}
    (hs : SEQ_1.isRealSequence s) (hn : n ∈ NUMBERS.NAT) : XREAL_0.isReal (FUNCT_1.apply s n) :=
  FUNCT_2.th5 hs REAL_nonempty hn

theorem mkRealSeq {F : TarskiSet.{u} → TarskiSet.{u}}
    (hF : ∀ n, n ∈ NUMBERS.NAT → F n ∈ NUMBERS.REAL) :
    ∃ s, SEQ_1.isRealSequence s ∧ ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s n = F n :=
  FUNCT_2.sch_LambdaD NUMBERS.NAT NUMBERS.REAL NAT_nonempty REAL_nonempty F hF

private theorem constRealSeq {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    ∃ s, SEQ_1.isRealSequence s ∧ (∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s n = r) ∧
      COMSEQ_2.isConvergent s ∧ SEQ_2.lim s = r := by
  obtain ⟨s, hs, happ⟩ := mkRealSeq (fun _ _ => hr)
  have hconst : FUNCT_1.isConstant s := fun x y hx hy => by
    rw [happ x ((seq_dom hs) ▸ hx), happ y ((seq_dom hs) ▸ hy)]
  obtain ⟨hc, hlim⟩ := SEQ_4.th25 hs hconst (Or.inr ⟨∅, NUMBERS.zero_mem_NAT, happ ∅ NUMBERS.zero_mem_NAT⟩)
  exact ⟨s, hs, happ, hc, hlim⟩

-- ============================================================================
-- Registration, limit bounds, GeoSeq, and natural-power inequalities (Th1–Th18)
-- ============================================================================

/-- Registration (`PREPOWER` line 41): `abs i` is natural for every integer `i`. -/
theorem abs_int_isNatural {i : TarskiSet.{u}} (hi : INT_1.isInteger i) :
    ORDINAL1.isNatural (COMPLEX1.cabs i) := by
  have hiR : XREAL_0.isReal i := NUMBERS.th15 i hi
  rcases XXREAL_0.le_connected (re zero_isReal) (re hiR) with h0 | h0
  · rw [COMPLEX1.th43 hiR h0]; exact mem_NAT_nat (INT_1.th3 hi h0)
  · rw [COMPLEX1.th70 hiR h0]
    have hni : INT_1.isInteger (-ᶜ i) := INT_1.neg_isInteger hi
    have hni0 : (∅ : TarskiSet.{u}) ≤ᵉ -ᶜ i := by
      have h := (XREAL_1.th24 hiR zero_isReal).mp h0; rwa [neg_zero_c] at h
    exact mem_NAT_nat (INT_1.th3 hni hni0)

/-- `PREPOWER:1` (`Th1`): `s1` convergent and `∀ n, a ≤ s1.n` implies `a ≤ lim s1`. -/
theorem th1 {s1 a : TarskiSet.{u}} (hs1 : SEQ_1.isRealSequence s1) (ha : XREAL_0.isReal a)
    (hconv : COMSEQ_2.isConvergent s1) (hge : ∀ n, n ∈ NUMBERS.NAT → a ≤ᵉ FUNCT_1.apply s1 n) :
    a ≤ᵉ SEQ_2.lim s1 := by
  obtain ⟨ca, hca, hca_app, hca_conv, hca_lim⟩ := constRealSeq ha
  rw [← hca_lim]
  exact SEQ_2.th18 hca hs1 hca_conv hconv fun n hn => by rw [hca_app n hn]; exact hge n hn

/-- `PREPOWER:2` (`Th2`): `s1` convergent and `∀ n, s1.n ≤ a` implies `lim s1 ≤ a`. -/
theorem th2 {s1 a : TarskiSet.{u}} (hs1 : SEQ_1.isRealSequence s1) (ha : XREAL_0.isReal a)
    (hconv : COMSEQ_2.isConvergent s1) (hle : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s1 n ≤ᵉ a) :
    SEQ_2.lim s1 ≤ᵉ a := by
  obtain ⟨ca, hca, hca_app, hca_conv, hca_lim⟩ := constRealSeq ha
  rw [← hca_lim]
  exact SEQ_2.th18 hs1 hca hconv hca_conv fun n hn => by rw [hca_app n hn]; exact hle n hn

/-- `PREPOWER:def 1` (`Def1`): `a GeoSeq`, the geometric real sequence `m ↦ a |^ m`. -/
noncomputable def GeoSeq (a : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable (XREAL_0.isReal a)
  if ha : XREAL_0.isReal a then
    Classical.choose (mkRealSeq (F := fun m => NEWTON.pow a m) (fun _ hm => pow_isReal ha (mem_NAT_nat hm)))
  else ∅

/-- Specification of `GeoSeq a` (`PREPOWER:def 1`). -/
theorem def1 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    SEQ_1.isRealSequence (GeoSeq a) ∧
    ∀ m, m ∈ NUMBERS.NAT → FUNCT_1.apply (GeoSeq a) m = NEWTON.pow a m := by
  unfold GeoSeq; rw [dite_eq_left ha]
  exact Classical.choose_spec (mkRealSeq (F := fun m => NEWTON.pow a m) (fun _ hm => pow_isReal ha (mem_NAT_nat hm)))

/-- `PREPOWER:3` (`Th3`): `s1 = a GeoSeq ↔ s1.0 = 1 ∧ ∀ m, s1.(m+1) = s1.m * a`. -/
theorem th3 {s1 a : TarskiSet.{u}} (hs1 : SEQ_1.isRealSequence s1) (ha : XREAL_0.isReal a) :
    s1 = GeoSeq a ↔
      FUNCT_1.apply s1 ∅ = FUNCT_3.one ∧
      ∀ m, m ∈ NUMBERS.NAT → FUNCT_1.apply s1 (m +ᶜ FUNCT_3.one) = FUNCT_1.apply s1 m *ᶜ a := by
  obtain ⟨hgs, hgs_app⟩ := def1 ha
  constructor
  · rintro rfl
    refine ⟨by rw [hgs_app ∅ NUMBERS.zero_mem_NAT, NEWTON.th4], fun m hm => ?_⟩
    have hmN := mem_NAT_nat hm
    have hm1 := nat_mem_NAT (NAT_1.add_isNatural hmN one_isNatural)
    rw [hgs_app _ hm1, hgs_app _ hm, NEWTON.th6 (rc ha) hmN]
  · rintro ⟨h0, hstep⟩
    refine FUNCT_1.th2 hs1.1.1 hgs.1.1 ((seq_dom hs1).trans (seq_dom hgs).symm) fun m hm => ?_
    have hmN := mem_NAT_nat ((seq_dom hs1) ▸ hm)
    refine NAT_1.sch_NatInd (P := fun k => FUNCT_1.apply s1 k = FUNCT_1.apply (GeoSeq a) k) ?_ ?_ m hmN
    · rw [h0, hgs_app ∅ NUMBERS.zero_mem_NAT, NEWTON.th4]
    · intro k hk ih
      have hk_in := nat_mem_NAT hk
      have hk1_in := nat_mem_NAT (NAT_1.add_isNatural hk one_isNatural)
      rw [hstep k hk_in, ih, hgs_app k hk_in, hgs_app _ hk1_in, NEWTON.th6 (rc ha) hk]

/-- `PREPOWER:4`: `a ≠ 0 → ∀ m ∈ NAT, (a GeoSeq).m ≠ 0`. -/
theorem th4 {a m : TarskiSet.{u}} (ha : XREAL_0.isReal a) (ha0 : a ≠ ∅) (hm : m ∈ NUMBERS.NAT) :
    FUNCT_1.apply (GeoSeq a) m ≠ ∅ := by
  rw [(def1 ha).2 m hm]
  refine NAT_1.sch_NatInd (P := fun k => NEWTON.pow a k ≠ ∅) ?_ ?_ m (mem_NAT_nat hm)
  · rw [NEWTON.th4]; exact Ne.symm zero_lt_one.2
  · intro k hk ih h0
    rw [NEWTON.th6 (rc ha) hk] at h0
    rcases XCMPLX_1.th6 (rc (pow_isReal ha hk)) (rc ha) h0 with h1 | h2
    · exact ih h1
    · exact ha0 h2

/-- `PREPOWER:5` (`Th5`): `a ≠ 0 → a |^ n ≠ 0`. -/
theorem th5 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n) (ha0 : a ≠ ∅) :
    NEWTON.pow a n ≠ ∅ := by
  rw [← (def1 ha).2 n (nat_mem_NAT hn)]; exact th4 ha ha0 (nat_mem_NAT hn)

/-- `PREPOWER:6` (`Th6`): `0 < a → 0 < a |^ n`. -/
theorem th6 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) : (∅ : TarskiSet.{u}) <ᵉ NEWTON.pow a n := by
  refine NAT_1.sch_NatInd (P := fun k => (∅ : TarskiSet.{u}) <ᵉ NEWTON.pow a k) ?_ ?_ n hn
  · rw [NEWTON.th4]; exact zero_lt_one
  · intro k hk ih; rw [NEWTON.th6 (rc ha) hk]; exact XREAL_1.th129 (pow_isReal ha hk) ha ih ha0

/-- `PREPOWER:7` (`Th7`): `(1 / a) |^ n = 1 / (a |^ n)`. -/
theorem th7 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n) :
    NEWTON.pow (FUNCT_3.one /ᶜ a) n = FUNCT_3.one /ᶜ NEWTON.pow a n := by
  refine NAT_1.sch_NatInd (P := fun k => NEWTON.pow (FUNCT_3.one /ᶜ a) k = FUNCT_3.one /ᶜ NEWTON.pow a k) ?_ ?_ n hn
  · rw [NEWTON.th4, NEWTON.th4, XCMPLX_1.th60 (rc one_isReal) (Ne.symm zero_lt_one.2)]
  · intro k hk ih
    rw [NEWTON.th6 (rc (XREAL_0.div_isReal one_isReal ha)) hk, ih, NEWTON.th6 (rc ha) hk,
      XCMPLX_1.th76 (rc one_isReal) (rc (pow_isReal ha hk)) (rc one_isReal) (rc ha), mul_one_r one_isReal]

/-- `PREPOWER:8`: `(b / a) |^ n = b |^ n / a |^ n`. -/
theorem th8 {a b n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hn : ORDINAL1.isNatural n) :
    NEWTON.pow (b /ᶜ a) n = NEWTON.pow b n /ᶜ NEWTON.pow a n := by
  have hba : b /ᶜ a = b *ᶜ (FUNCT_3.one /ᶜ a) := by
    rw [XCMPLX_1.th215 (rc ha)]; exact XCMPLX_0.def9 b a
  rw [hba, NEWTON.th7 (rc hb) (rc (XREAL_0.div_isReal one_isReal ha)) hn, th7 ha hn,
    XCMPLX_1.th215 (rc (pow_isReal ha hn)), ← XCMPLX_0.def9]

/-- `PREPOWER:9` (`Th9`): `0 < a ∧ a ≤ b → a |^ n ≤ b |^ n`. -/
theorem th9 {a b n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hn : ORDINAL1.isNatural n) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hab : a ≤ᵉ b) :
    NEWTON.pow a n ≤ᵉ NEWTON.pow b n := by
  have hb0 : (∅ : TarskiSet.{u}) <ᵉ b := lt_of_lt_of_le_r zero_isReal ha hb ha0 hab
  refine NAT_1.sch_NatInd (P := fun k => NEWTON.pow a k ≤ᵉ NEWTON.pow b k) ?_ ?_ n hn
  · rw [NEWTON.th4, NEWTON.th4]; exact XXREAL_0.le_refl (re one_isReal)
  · intro k hk ih
    rw [NEWTON.th6 (rc ha) hk, NEWTON.th6 (rc hb) hk]
    exact XREAL_1.th66 (pow_isReal ha hk) (pow_isReal hb hk) ha hb (th6 ha hk ha0).1 ih ha0.1 hab

/-- `PREPOWER:10` (`Th10`): `0 ≤ a ∧ a < b ∧ 1 ≤ n → a |^ n < b |^ n`. -/
theorem th10 {a b n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hn : ORDINAL1.isNatural n) (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hab : a <ᵉ b)
    (h1 : FUNCT_3.one ≤ᵉ n) : NEWTON.pow a n <ᵉ NEWTON.pow b n := by
  have hb0 : (∅ : TarskiSet.{u}) <ᵉ b := lt_of_le_of_lt_r zero_isReal ha hb ha0 hab
  by_cases ha_eq : a = ∅
  · rw [ha_eq, NEWTON.th11 hn h1]; exact th6 hb hn hb0
  · have ha_pos : (∅ : TarskiSet.{u}) <ᵉ a := ⟨ha0, Ne.symm ha_eq⟩
    obtain ⟨k, hk, rfl⟩ := (NAT_1.th6 hn).resolve_left (fun h0 => zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (h0 ▸ h1)))
    refine NAT_1.sch_NatInd (P := fun m => NEWTON.pow a (m +ᶜ FUNCT_3.one) <ᵉ NEWTON.pow b (m +ᶜ FUNCT_3.one)) ?_ ?_ k hk
    · rw [zero_add_r one_isReal, NEWTON.th5 (rc ha), NEWTON.th5 (rc hb)]; exact hab
    · intro m hm ih
      have hm1 := NAT_1.add_isNatural hm one_isNatural
      rw [NEWTON.th6 (rc ha) hm1, NEWTON.th6 (rc hb) hm1]
      have h1' := XREAL_1.th68 (pow_isReal ha hm1) (pow_isReal hb hm1) ha ha_pos ih
      have h2' := XREAL_1.th68 ha hb (pow_isReal hb hm1) (th6 hb hm1 hb0) hab
      rw [XCMPLX_0.mul_comm (rc ha) (rc (pow_isReal hb hm1)), XCMPLX_0.mul_comm (rc hb) (rc (pow_isReal hb hm1))] at h2'
      exact lt_trans_r (XREAL_0.mul_isReal (pow_isReal ha hm1) ha) (XREAL_0.mul_isReal (pow_isReal hb hm1) ha)
        (XREAL_0.mul_isReal (pow_isReal hb hm1) hb) h1' h2'

/-- `PREPOWER:11` (`Th11`): `1 ≤ a → 1 ≤ a |^ n`. -/
theorem th11 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha1 : FUNCT_3.one ≤ᵉ a) : FUNCT_3.one ≤ᵉ NEWTON.pow a n := by
  have h := th9 one_isReal ha hn zero_lt_one ha1
  rwa [NEWTON.th10 hn] at h

/-- `PREPOWER:12` (`Th12`): `1 ≤ a ∧ 1 ≤ n → a ≤ a |^ n`. -/
theorem th12 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha1 : FUNCT_3.one ≤ᵉ a) (h1 : FUNCT_3.one ≤ᵉ n) : a ≤ᵉ NEWTON.pow a n := by
  obtain ⟨k, hk, rfl⟩ := (NAT_1.th6 hn).resolve_left (fun h0 => zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (h0 ▸ h1)))
  rw [NEWTON.th6 (rc ha) hk]
  have h := XREAL_1.th64 one_isReal (pow_isReal ha hk) ha (th11 ha hk ha1) (le_trans_r zero_isReal one_isReal ha zero_lt_one.1 ha1)
  rwa [one_mul_r ha] at h

/-- `PREPOWER:13`: `1 < a ∧ 2 ≤ n → a < a |^ n`. -/
theorem th13 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha1 : FUNCT_3.one <ᵉ a) (h2 : XCMPLX_1.two ≤ᵉ n) : a <ᵉ NEWTON.pow a n := by
  have ha0 := lt_trans_r zero_isReal one_isReal ha zero_lt_one ha1
  have h1 : FUNCT_3.one ≤ᵉ n := le_trans_r one_isReal two_isReal (nat_isReal hn)
    (two_eq_one_add_one ▸ NAT_1.th11 one_isNatural one_isNatural) h2
  obtain ⟨k, hk, rfl⟩ := (NAT_1.th6 hn).resolve_left (fun h0 => zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (h0 ▸ h1)))
  have hk1 : FUNCT_3.one ≤ᵉ k := by
    rw [two_eq_one_add_one] at h2
    exact (XREAL_1.th6 one_isReal (nat_isReal hk) one_isReal).mpr h2
  rw [NEWTON.th6 (rc ha) hk]
  have hpow1 : FUNCT_3.one <ᵉ NEWTON.pow a k := by
    have h := th10 one_isReal ha hk zero_lt_one.1 ha1 hk1
    rwa [NEWTON.th10 hk] at h
  have h := XREAL_1.th68 one_isReal (pow_isReal ha hk) ha ha0 hpow1
  rwa [one_mul_r ha] at h

/-- `PREPOWER:14` (`Th14`): `0 < a ∧ a ≤ 1 ∧ 1 ≤ n → a |^ n ≤ a`. -/
theorem th14 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (ha1 : a ≤ᵉ FUNCT_3.one) (h1 : FUNCT_3.one ≤ᵉ n) :
    NEWTON.pow a n ≤ᵉ a := by
  obtain ⟨k, hk, rfl⟩ := (NAT_1.th6 hn).resolve_left (fun h0 => zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (h0 ▸ h1)))
  rw [NEWTON.th6 (rc ha) hk]
  have hpow1 : NEWTON.pow a k ≤ᵉ FUNCT_3.one := by
    have h := th9 ha one_isReal hk ha0 ha1; rwa [NEWTON.th10 hk] at h
  have h := XREAL_1.th64 (pow_isReal ha hk) one_isReal ha hpow1 ha0.1
  rwa [one_mul_r ha] at h

/-- `PREPOWER:15`: `0 < a ∧ a < 1 ∧ 2 ≤ n → a |^ n < a`. -/
theorem th15 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (ha1 : a <ᵉ FUNCT_3.one) (h2 : XCMPLX_1.two ≤ᵉ n) :
    NEWTON.pow a n <ᵉ a := by
  have h1 : FUNCT_3.one ≤ᵉ n := le_trans_r one_isReal two_isReal (nat_isReal hn)
    (two_eq_one_add_one ▸ NAT_1.th11 one_isNatural one_isNatural) h2
  obtain ⟨k, hk, rfl⟩ := (NAT_1.th6 hn).resolve_left (fun h0 => zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (h0 ▸ h1)))
  have hk1 : FUNCT_3.one ≤ᵉ k := by
    rw [two_eq_one_add_one] at h2
    exact (XREAL_1.th6 one_isReal (nat_isReal hk) one_isReal).mpr h2
  rw [NEWTON.th6 (rc ha) hk]
  have hpow1 : NEWTON.pow a k <ᵉ FUNCT_3.one := by
    have h := th10 ha one_isReal hk ha0.1 ha1 hk1; rwa [NEWTON.th10 hk] at h
  have h := XREAL_1.th68 (pow_isReal ha hk) one_isReal ha ha0 hpow1
  rwa [one_mul_r ha] at h

/-- `PREPOWER:16` (`Th16`, Bernoulli's inequality): `-1 < a → 1 + n * a ≤ (1 + a) |^ n`. -/
theorem th16 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha1 : (-ᶜ FUNCT_3.one) <ᵉ a) :
    FUNCT_3.one +ᶜ (n *ᶜ a) ≤ᵉ NEWTON.pow (FUNCT_3.one +ᶜ a) n := by
  have h1aR := XREAL_0.add_isReal one_isReal ha
  have h1a0 : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one +ᶜ a := by
    have h := XREAL_1.th8 (XREAL_0.neg_isReal one_isReal) ha one_isReal one_isReal ha1 (XXREAL_0.le_refl (re one_isReal))
    rw [XCMPLX_0.add_comm (rc (XREAL_0.neg_isReal one_isReal)) (rc one_isReal), XCMPLX_0.def6 (rc one_isReal),
      XCMPLX_0.add_comm (rc ha) (rc one_isReal)] at h
    exact h
  refine NAT_1.sch_NatInd (P := fun k => FUNCT_3.one +ᶜ (k *ᶜ a) ≤ᵉ NEWTON.pow (FUNCT_3.one +ᶜ a) k) ?_ ?_ n hn
  · rw [NEWTON.th4, zero_mul_r ha, add_zero_r one_isReal]; exact XXREAL_0.le_refl (re one_isReal)
  · intro k hk ih
    have hkR := nat_isReal hk
    rw [NEWTON.th6 (rc h1aR) hk]
    have hmul := XREAL_1.th64 (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal hkR ha)) (pow_isReal h1aR hk) h1aR ih h1a0.1
    have hexp : (FUNCT_3.one +ᶜ (k *ᶜ a)) *ᶜ (FUNCT_3.one +ᶜ a) =
        (FUNCT_3.one +ᶜ ((k +ᶜ FUNCT_3.one) *ᶜ a)) +ᶜ (k *ᶜ (a *ᶜ a)) := by
      rw [XCMPLX_1.th8 (rc (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal hkR ha))) (rc one_isReal) (rc ha),
        mul_one_r (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal hkR ha)),
        XCMPLX_0.mul_comm (rc (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal hkR ha))) (rc ha),
        XCMPLX_1.th8 (rc ha) (rc one_isReal) (rc (XREAL_0.mul_isReal hkR ha)), mul_one_r ha,
        XCMPLX_0.mul_comm (rc ha) (rc (XREAL_0.mul_isReal hkR ha)),
        ← XCMPLX_1.th4 (rc hkR) (rc ha) (rc ha),
        XCMPLX_1.th1 (rc (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal hkR ha))) (rc ha) (rc (XREAL_0.mul_isReal hkR (XREAL_0.mul_isReal ha ha))),
        ← XCMPLX_1.th1 (rc one_isReal) (rc (XREAL_0.mul_isReal hkR ha)) (rc ha),
        XCMPLX_0.mul_comm (rc (XREAL_0.add_isReal hkR one_isReal)) (rc ha),
        XCMPLX_1.th8 (rc ha) (rc hkR) (rc one_isReal), mul_one_r ha, XCMPLX_0.mul_comm (rc ha) (rc hkR)]
    have hsq0 : (∅ : TarskiSet.{u}) ≤ᵉ k *ᶜ (a *ᶜ a) :=
      XREAL_1.th127 hkR (XREAL_0.mul_isReal ha ha) (NAT_1.th2 hk) (XREAL_1.th63 ha)
    have hge : FUNCT_3.one +ᶜ ((k +ᶜ FUNCT_3.one) *ᶜ a) ≤ᵉ (FUNCT_3.one +ᶜ (k *ᶜ a)) *ᶜ (FUNCT_3.one +ᶜ a) := by
      rw [hexp, XCMPLX_0.add_comm (rc (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal (XREAL_0.add_isReal hkR one_isReal) ha))) (rc (XREAL_0.mul_isReal hkR (XREAL_0.mul_isReal ha ha)))]
      exact XREAL_1.th31 (XREAL_0.mul_isReal hkR (XREAL_0.mul_isReal ha ha)) (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal (XREAL_0.add_isReal hkR one_isReal) ha)) hsq0
    exact le_trans_r (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal (XREAL_0.add_isReal hkR one_isReal) ha))
      (XREAL_0.mul_isReal (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal hkR ha)) h1aR)
      (XREAL_0.mul_isReal (pow_isReal h1aR hk) h1aR) hge hmul

/-- `PREPOWER:17` (`Th17`): `0 < a ∧ a < 1 → (1 + a) |^ n ≤ 1 + 3 |^ n * a`. -/
theorem th17 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (ha1 : a <ᵉ FUNCT_3.one) :
    NEWTON.pow (FUNCT_3.one +ᶜ a) n ≤ᵉ FUNCT_3.one +ᶜ (NEWTON.pow (XCMPLX_1.two +ᶜ FUNCT_3.one) n *ᶜ a) := by
  let three := (XCMPLX_1.two +ᶜ FUNCT_3.one : TarskiSet.{u})
  have h3R : XREAL_0.isReal three := three_isReal
  have h1aR := XREAL_0.add_isReal one_isReal ha
  have h1a0 : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one +ᶜ a :=
    lt_trans_r zero_isReal one_isReal h1aR zero_lt_one (XREAL_1.th29 ha one_isReal ha0)
  refine NAT_1.sch_NatInd (P := fun k => NEWTON.pow (FUNCT_3.one +ᶜ a) k ≤ᵉ FUNCT_3.one +ᶜ (NEWTON.pow three k *ᶜ a)) ?_ ?_ n hn
  · rw [NEWTON.th4, NEWTON.th4, one_mul_r ha]
    exact (XREAL_1.th29 ha one_isReal ha0).1
  · intro k hk ih
    have h3kR := pow_isReal h3R hk
    have h3k_ge1 : FUNCT_3.one ≤ᵉ NEWTON.pow three k := by
      have h13 : FUNCT_3.one ≤ᵉ three := le_trans_r one_isReal two_isReal h3R
        (two_eq_one_add_one ▸ NAT_1.th11 one_isNatural one_isNatural) (NAT_1.th11 two_isNatural one_isNatural)
      exact th11 h3R hk h13
    rw [NEWTON.th6 (rc h1aR) hk, NEWTON.th6 (rc h3R) hk]
    have hmul := XREAL_1.th64 (pow_isReal h1aR hk) (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal h3kR ha)) h1aR ih h1a0.1
    -- (1 + 3^k * a)*(1 + a) = 1 + (1 + 3^k + 3^k * a)*a ≤ 1 + (3^k + 3^k + 3^k)*a = 1 + (3^k * 3)*a
    have h3ka_le : NEWTON.pow three k *ᶜ a ≤ᵉ NEWTON.pow three k := by
      have h := XREAL_1.th64 ha one_isReal h3kR ha1.1 (le_trans_r zero_isReal one_isReal h3kR zero_lt_one.1 h3k_ge1)
      rwa [XCMPLX_0.mul_comm (rc ha) (rc h3kR), one_mul_r h3kR] at h
    have hcoeff : FUNCT_3.one +ᶜ (NEWTON.pow three k +ᶜ (NEWTON.pow three k *ᶜ a)) ≤ᵉ NEWTON.pow three k *ᶜ three := by
      have h3eq : NEWTON.pow three k *ᶜ three = NEWTON.pow three k +ᶜ (NEWTON.pow three k +ᶜ NEWTON.pow three k) := by
        show NEWTON.pow three k *ᶜ (XCMPLX_1.two +ᶜ FUNCT_3.one) = _
        rw [XCMPLX_1.th8 (rc h3kR) (rc two_isReal) (rc one_isReal), mul_one_r h3kR,
          XCMPLX_0.mul_comm (rc h3kR) (rc two_isReal), XCMPLX_1.th11 (rc h3kR),
          ← XCMPLX_1.th1 (rc h3kR) (rc h3kR) (rc h3kR)]
      rw [h3eq]
      exact XREAL_1.th7 one_isReal h3kR (XREAL_0.add_isReal h3kR (XREAL_0.mul_isReal h3kR ha)) (XREAL_0.add_isReal h3kR h3kR)
        h3k_ge1 (XREAL_1.th7 h3kR h3kR (XREAL_0.mul_isReal h3kR ha) h3kR (XXREAL_0.le_refl (re h3kR)) h3ka_le)
    have hexp : (FUNCT_3.one +ᶜ (NEWTON.pow three k *ᶜ a)) *ᶜ (FUNCT_3.one +ᶜ a) =
        FUNCT_3.one +ᶜ ((FUNCT_3.one +ᶜ (NEWTON.pow three k +ᶜ (NEWTON.pow three k *ᶜ a))) *ᶜ a) := by
      rw [XCMPLX_1.th8 (rc (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal h3kR ha))) (rc one_isReal) (rc ha),
        mul_one_r (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal h3kR ha)),
        XCMPLX_0.mul_comm (rc (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal h3kR ha))) (rc ha),
        XCMPLX_1.th8 (rc ha) (rc one_isReal) (rc (XREAL_0.mul_isReal h3kR ha)), mul_one_r ha,
        XCMPLX_0.mul_comm (rc ha) (rc (XREAL_0.mul_isReal h3kR ha)),
        ← XCMPLX_1.th1 (rc one_isReal) (rc (XREAL_0.mul_isReal h3kR ha)) (rc (XREAL_0.add_isReal ha (XREAL_0.mul_isReal (XREAL_0.mul_isReal h3kR ha) ha))),
        XCMPLX_0.mul_comm (rc (XREAL_0.add_isReal one_isReal (XREAL_0.add_isReal h3kR (XREAL_0.mul_isReal h3kR ha)))) (rc ha),
        XCMPLX_1.th8 (rc ha) (rc one_isReal) (rc (XREAL_0.add_isReal h3kR (XREAL_0.mul_isReal h3kR ha))), mul_one_r ha,
        XCMPLX_1.th8 (rc ha) (rc h3kR) (rc (XREAL_0.mul_isReal h3kR ha)),
        XCMPLX_0.mul_comm (rc ha) (rc h3kR), XCMPLX_0.mul_comm (rc ha) (rc (XREAL_0.mul_isReal h3kR ha)),
        XCMPLX_1.th1 (rc (XREAL_0.mul_isReal h3kR ha)) (rc ha) (rc (XREAL_0.mul_isReal (XREAL_0.mul_isReal h3kR ha) ha)),
        XCMPLX_0.add_comm (rc (XREAL_0.mul_isReal h3kR ha)) (rc ha),
        ← XCMPLX_1.th1 (rc ha) (rc (XREAL_0.mul_isReal h3kR ha)) (rc (XREAL_0.mul_isReal (XREAL_0.mul_isReal h3kR ha) ha))]
    have hstep := XREAL_1.th7 one_isReal one_isReal
      (XREAL_0.mul_isReal (XREAL_0.add_isReal one_isReal (XREAL_0.add_isReal h3kR (XREAL_0.mul_isReal h3kR ha))) ha)
      (XREAL_0.mul_isReal (XREAL_0.mul_isReal h3kR h3R) ha) (XXREAL_0.le_refl (re one_isReal))
      (XREAL_1.th64 (XREAL_0.add_isReal one_isReal (XREAL_0.add_isReal h3kR (XREAL_0.mul_isReal h3kR ha))) (XREAL_0.mul_isReal h3kR h3R) ha hcoeff ha0.1)
    rw [← hexp] at hstep
    exact le_trans_r (XREAL_0.mul_isReal (pow_isReal h1aR hk) h1aR)
      (XREAL_0.mul_isReal (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal h3kR ha)) h1aR)
      (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal (XREAL_0.mul_isReal h3kR h3R) ha)) hmul hstep

/-- `PREPOWER:18` (`Th18`): if `s1` is convergent and `s2.n = (s1.n) |^ m`, then
    `s2` is convergent and `lim s2 = (lim s1) |^ m`. -/
theorem th18 {s1 s2 m : TarskiSet.{u}} (hs1 : SEQ_1.isRealSequence s1) (hs2 : SEQ_1.isRealSequence s2)
    (hm : ORDINAL1.isNatural m) (hconv : COMSEQ_2.isConvergent s1)
    (happ : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s2 n = NEWTON.pow (FUNCT_1.apply s1 n) m) :
    COMSEQ_2.isConvergent s2 ∧ SEQ_2.lim s2 = NEWTON.pow (SEQ_2.lim s1) m := by
  have hall : ∀ k, ORDINAL1.isNatural k → ∀ s, SEQ_1.isRealSequence s →
      (∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s n = NEWTON.pow (FUNCT_1.apply s1 n) k) →
      COMSEQ_2.isConvergent s ∧ SEQ_2.lim s = NEWTON.pow (SEQ_2.lim s1) k := by
    intro k hk
    refine NAT_1.sch_NatInd (P := fun k => ∀ s, SEQ_1.isRealSequence s →
      (∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s n = NEWTON.pow (FUNCT_1.apply s1 n) k) →
      COMSEQ_2.isConvergent s ∧ SEQ_2.lim s = NEWTON.pow (SEQ_2.lim s1) k) ?_ ?_ k hk
    · intro s hs hsp
      have hconst : FUNCT_1.isConstant s := fun x y hx hy => by
        rw [hsp x ((seq_dom hs) ▸ hx), hsp y ((seq_dom hs) ▸ hy), NEWTON.th4, NEWTON.th4]
      rw [NEWTON.th4]
      exact SEQ_4.th25 hs hconst (Or.inr ⟨∅, NUMBERS.zero_mem_NAT, by rw [hsp ∅ NUMBERS.zero_mem_NAT, NEWTON.th4]⟩)
    · intro k hk ih s hs hsp
      obtain ⟨sk, hsk, hsk_app⟩ := mkRealSeq (F := fun n => NEWTON.pow (FUNCT_1.apply s1 n) k)
        (fun n hn => pow_isReal (realSeq_apply_isReal hs1 hn) hk)
      obtain ⟨hsk_c, hsk_l⟩ := ih sk hsk hsk_app
      have hseq : s = VALUED_1.fmul sk s1 := by
        have hmd : RELAT_1.dom (VALUED_1.fmul sk s1) = NUMBERS.NAT := by
          rw [VALUED_1.def4_dom, seq_dom hsk, seq_dom hs1]; exact XBOOLE_1.th28 fun _ h => h
        refine FUNCT_1.th2 hs.1.1 (VALUED_1.fmul_isFunction sk s1) ((seq_dom hs).trans hmd.symm) fun n hn => ?_
        have hnN := (seq_dom hs) ▸ hn
        rw [VALUED_1.def4_apply (hmd.symm ▸ hnN), hsp n hnN, hsk_app n hnN, NEWTON.th6 (rc (realSeq_apply_isReal hs1 hnN)) hk]
      rw [hseq, NEWTON.th6 (rc (SEQ_2.lim_isReal hs1 hconv)) hk, ← hsk_l]
      exact ⟨SEQ_2.th14 hsk hs1 hsk_c hconv, SEQ_2.th15 hsk hs1 hsk_c hconv⟩
  exact hall m hm s2 hs2 happ

-- ============================================================================
-- n-th root `n -Root a` (Def2, Th19–Th33)
-- ============================================================================

/-- Existence of `n -Root a` for `1 ≤ n` and `0 < a` via `upperBound { x ∈ REAL | 0 ≤ x ∧ x |^ n ≤ a }`. -/
theorem exists_pos_nRoot {n a : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h1 : FUNCT_3.one ≤ᵉ n) (ha : XREAL_0.isReal a) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧ NEWTON.pow r n = a := by
  let S := Classical.choose (XBOOLE_0.sch_separation NUMBERS.REAL (fun x => (∅ : TarskiSet.{u}) ≤ᵉ x ∧ NEWTON.pow x n ≤ᵉ a))
  have hS_mem : ∀ x, x ∈ S ↔ XREAL_0.isReal x ∧ (∅ : TarskiSet.{u}) ≤ᵉ x ∧ NEWTON.pow x n ≤ᵉ a :=
    fun x => Classical.choose_spec (XBOOLE_0.sch_separation NUMBERS.REAL (fun x => (∅ : TarskiSet.{u}) ≤ᵉ x ∧ NEWTON.pow x n ≤ᵉ a)) x
  have hSR : S ⊆ NUMBERS.REAL := fun x hx => ((hS_mem x).mp hx).1
  have hSe : MEMBERED.isExtRealMembered S := fun x hx => re (hSR x hx)
  have h0S : (∅ : TarskiSet.{u}) ∈ S := (hS_mem ∅).mpr ⟨zero_isReal, XXREAL_0.le_refl (re zero_isReal), by rw [NEWTON.th11 hn h1]; exact ha0.1⟩
  have hSne : S ≠ ∅ := fun h => (XBOOLE_0.empty_iff ∅).mp (h ▸ h0S)
  let U := a +ᶜ FUNCT_3.one
  have hUR := XREAL_0.add_isReal ha one_isReal
  have hU1 : FUNCT_3.one ≤ᵉ U := (XREAL_1.th29 ha one_isReal ha0).1 |> fun h => by rwa [XCMPLX_0.add_comm (rc one_isReal) (rc ha)] at h
  have hSba : XXREAL_2.isBoundedAbove S := by
    refine ⟨U, hUR, re hUR, fun x hx => ?_⟩
    obtain ⟨hxR, hx0, hxpow⟩ := (hS_mem x).mp hx
    rcases XXREAL_0.le_connected (re hxR) (re hUR) with hle | hle
    · exact hle
    · by_cases heq : x = U
      · rw [heq]; exact XXREAL_0.le_refl (re hUR)
      · have hU_lt_x : U <ᵉ x := ⟨hle, Ne.symm heq⟩
        have ha_lt_U : a <ᵉ U := XREAL_1.th29 one_isReal ha zero_lt_one
        have hU_le_Un : U ≤ᵉ NEWTON.pow U n := th12 hUR hn hU1 h1
        have hUn_lt_xn : NEWTON.pow U n <ᵉ NEWTON.pow x n := th10 hUR hxR hn (le_trans_r zero_isReal one_isReal hUR zero_lt_one.1 hU1) hU_lt_x h1
        exact (lt_asymm_r ha (pow_isReal hxR hn) (lt_trans_r ha (pow_isReal hUR hn) (pow_isReal hxR hn) (lt_of_lt_of_le_r ha hUR (pow_isReal hUR hn) ha_lt_U hU_le_Un) hUn_lt_xn) ⟨hxpow, fun h => (lt_trans_r ha (pow_isReal hUR hn) (pow_isReal hxR hn) (lt_of_lt_of_le_r ha hUR (pow_isReal hUR hn) ha_lt_U hU_le_Un) hUn_lt_xn).2 h.symm⟩).elim
  let r := SEQ_4.upperBound S
  have hrR : XREAL_0.isReal r := XXREAL_2.th16 hSR hSne hSba
  have hr_pos : (∅ : TarskiSet.{u}) <ᵉ r := by
    -- Witness eps = min (1/2) (a / (a + 1))? Even simpler: let c = a / (a + 1) ∈ (0, 1); then c^n ≤ c < a so c ∈ S!
    let c := a /ᶜ (a +ᶜ FUNCT_3.one)
    have hcR := XREAL_0.div_isReal ha hUR
    have hU0 := lt_trans_r zero_isReal one_isReal hUR zero_lt_one (lt_of_lt_of_le_r zero_isReal one_isReal hUR zero_lt_one hU1 |> fun _ => XREAL_1.th29 ha one_isReal ha0 |> fun h => by rwa [XCMPLX_0.add_comm (rc one_isReal) (rc ha)] at h)
    have hc0 : (∅ : TarskiSet.{u}) <ᵉ c := XREAL_1.th139 ha hUR ha0 hU0
    have hc1 : c ≤ᵉ FUNCT_3.one := by
      have h := XREAL_1.th72 hUR ha hUR hU0.1 (XREAL_1.th29 one_isReal ha zero_lt_one).1
      rwa [XCMPLX_1.th60 (rc hUR) (Ne.symm hU0.2)] at h
    have hc_le_a : c ≤ᵉ a := by
      have h := XREAL_1.th64 one_isReal hUR hcR hU1 hc0.1
      rwa [one_mul_r hcR, XCMPLX_0.mul_comm (rc hUR) (rc hcR), XCMPLX_1.th87 (rc ha) (rc hUR) (Ne.symm hU0.2)] at h
    have hc_in_S : c ∈ S := (hS_mem c).mpr ⟨hcR, hc0.1, le_trans_r (pow_isReal hcR hn) hcR ha (th14 hcR hn hc0 hc1 h1) hc_le_a⟩
    exact lt_of_lt_of_le_r zero_isReal hcR hrR hc0 (XXREAL_2.th4 hSe hc_in_S)
  have hrpow : NEWTON.pow r n = a := by
    have h3nR := pow_isReal three_isReal hn
    have h3n0 : (∅ : TarskiSet.{u}) <ᵉ NEWTON.pow (XCMPLX_1.two +ᶜ FUNCT_3.one) n := by
      have h30 : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two +ᶜ FUNCT_3.one :=
        lt_trans_r zero_isReal one_isReal three_isReal zero_lt_one
          (le_trans_r one_isReal two_isReal three_isReal (two_eq_one_add_one ▸ NAT_1.th11 one_isNatural one_isNatural) (NAT_1.th11 two_isNatural one_isNatural) |> fun h => ⟨h, fun h0 => by
            have hlt : FUNCT_3.one <ᵉ XCMPLX_1.two +ᶜ FUNCT_3.one := lt_of_le_of_lt_r one_isReal two_isReal three_isReal (two_eq_one_add_one ▸ NAT_1.th11 one_isNatural one_isNatural) (XREAL_1.th29 one_isReal two_isReal zero_lt_one)
            exact hlt.2 h0⟩)
      exact th6 three_isReal hn h30
    have hle : NEWTON.pow r n ≤ᵉ a := Classical.byContradiction fun hnot => by
      have hgt : a <ᵉ NEWTON.pow r n := by
        rcases XXREAL_0.le_connected (re (pow_isReal hrR hn)) (re ha) with h | h
        · exact (hnot h).elim
        · exact ⟨h, fun heq => hnot (heq ▸ XXREAL_0.le_refl (re ha))⟩
      -- Pick t ∈ (0, 1) small enough that r*(1 - t) is still an upper bound? No, pick x = r / (1 + d) with (1+d)^n < r^n / a!
      -- By th17: (1 + d)^n ≤ 1 + 3^n * d. Pick d = min (1/2) ((r^n / a - 1) / (2 * 3^n)) > 0.
      have hdiffR := XREAL_0.sub_isReal (pow_isReal hrR hn) ha
      have hdiff0 : (∅ : TarskiSet.{u}) <ᵉ NEWTON.pow r n -ᶜ a := XREAL_1.th50 ha (pow_isReal hrR hn) hgt
      let den := (XCMPLX_1.two *ᶜ NEWTON.pow (XCMPLX_1.two +ᶜ FUNCT_3.one) n) *ᶜ a
      have hdenR := XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal h3nR) ha
      have h20 : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two := two_eq_one_add_one ▸ lt_trans_r zero_isReal one_isReal (XREAL_0.add_isReal one_isReal one_isReal) zero_lt_one (XREAL_1.th29 one_isReal one_isReal zero_lt_one)
      have hden0 : (∅ : TarskiSet.{u}) <ᵉ den := XREAL_1.th129 (XREAL_0.mul_isReal two_isReal h3nR) ha (XREAL_1.th129 two_isReal h3nR h20 h3n0) ha0
      let d0 := (NEWTON.pow r n -ᶜ a) /ᶜ den
      have hd0R := XREAL_0.div_isReal hdiffR hdenR
      have hd0_pos : (∅ : TarskiSet.{u}) <ᵉ d0 := XREAL_1.th139 hdiffR hdenR hdiff0 hden0
      let half := FUNCT_3.one /ᶜ XCMPLX_1.two
      have hhalfR := XREAL_0.div_isReal one_isReal two_isReal
      have hhalf0 : (∅ : TarskiSet.{u}) <ᵉ half := XREAL_1.th215 one_isReal zero_lt_one
      let d := XXREAL_0.min half d0
      have hdR : XREAL_0.isReal d := by
        show XREAL_0.isReal (XXREAL_0.min half d0)
        rcases XXREAL_0.th15 half d0 with h | h <;> rw [h]
        · exact hhalfR
        · exact hd0R
      have hd_pos : (∅ : TarskiSet.{u}) <ᵉ d := by
        show (∅ : TarskiSet.{u}) <ᵉ XXREAL_0.min half d0
        rcases XXREAL_0.th15 half d0 with h | h <;> rw [h]
        · exact hhalf0
        · exact hd0_pos
      have hd_lt1 : d <ᵉ FUNCT_3.one :=
        lt_of_le_of_lt_r hdR hhalfR one_isReal (XXREAL_0.th17 (re hhalfR) (re hd0R)) (XREAL_1.th216 one_isReal zero_lt_one)
      have hd_le_d0 : d ≤ᵉ d0 := by
        have h : d = XXREAL_0.min half d0 := rfl
        rw [h, XXREAL_0.min_comm (re hhalfR) (re hd0R)]
        exact XXREAL_0.th17 (re hd0R) (re hhalfR)
      -- Show (1 + d)^n * a < r^n
      have h1d_pow := th17 hdR hn hd_pos hd_lt1
      have h3nd_a_lt : (NEWTON.pow (XCMPLX_1.two +ᶜ FUNCT_3.one) n *ᶜ d) *ᶜ a <ᵉ NEWTON.pow r n -ᶜ a := by
        have h1' : (NEWTON.pow (XCMPLX_1.two +ᶜ FUNCT_3.one) n *ᶜ d) *ᶜ a ≤ᵉ (NEWTON.pow (XCMPLX_1.two +ᶜ FUNCT_3.one) n *ᶜ d0) *ᶜ a :=
          XREAL_1.th64 (XREAL_0.mul_isReal h3nR hdR) (XREAL_0.mul_isReal h3nR hd0R) ha
            (by rw [XCMPLX_0.mul_comm (rc h3nR) (rc hdR), XCMPLX_0.mul_comm (rc h3nR) (rc hd0R)]; exact XREAL_1.th64 hdR hd0R h3nR hd_le_d0 h3n0.1) ha0.1
        have heq : (NEWTON.pow (XCMPLX_1.two +ᶜ FUNCT_3.one) n *ᶜ d0) *ᶜ a = (NEWTON.pow r n -ᶜ a) /ᶜ XCMPLX_1.two := by
          have hden_ne : den ≠ ∅ := Ne.symm hden0.2
          have h2_ne : XCMPLX_1.two ≠ ∅ := Ne.symm h20.2
          have hmul_den : ((NEWTON.pow (XCMPLX_1.two +ᶜ FUNCT_3.one) n *ᶜ d0) *ᶜ a) *ᶜ XCMPLX_1.two = NEWTON.pow r n -ᶜ a := by
            have hrearr : ((NEWTON.pow (XCMPLX_1.two +ᶜ FUNCT_3.one) n *ᶜ d0) *ᶜ a) *ᶜ XCMPLX_1.two = d0 *ᶜ den := by
              show ((NEWTON.pow (XCMPLX_1.two +ᶜ FUNCT_3.one) n *ᶜ d0) *ᶜ a) *ᶜ XCMPLX_1.two = d0 *ᶜ ((XCMPLX_1.two *ᶜ NEWTON.pow (XCMPLX_1.two +ᶜ FUNCT_3.one) n) *ᶜ a)
              rw [XCMPLX_0.mul_comm (rc h3nR) (rc hd0R), ← XCMPLX_1.th4 (rc hd0R) (rc h3nR) (rc ha),
                ← XCMPLX_1.th4 (rc hd0R) (rc (XREAL_0.mul_isReal h3nR ha)) (rc two_isReal),
                XCMPLX_0.mul_comm (rc (XREAL_0.mul_isReal h3nR ha)) (rc two_isReal),
                XCMPLX_1.th4 (rc two_isReal) (rc h3nR) (rc ha)]
            rw [hrearr]; exact XCMPLX_1.th87 (rc hdiffR) (rc hdenR) hden_ne
          have := congrArg (fun t => t /ᶜ XCMPLX_1.two) hmul_den
          rwa [← XCMPLX_1.th89 (rc (XREAL_0.mul_isReal (XREAL_0.mul_isReal h3nR hd0R) ha)) (rc two_isReal) h2_ne] at this
        rw [heq] at h1'
        exact lt_of_le_of_lt_r (XREAL_0.mul_isReal (XREAL_0.mul_isReal h3nR hdR) ha) (XREAL_0.div_isReal hdiffR two_isReal) hdiffR h1' (XREAL_1.th216 hdiffR hdiff0)
      have h1d_a_lt : NEWTON.pow (FUNCT_3.one +ᶜ d) n *ᶜ a <ᵉ NEWTON.pow r n := by
        have h1' := XREAL_1.th64 (pow_isReal (XREAL_0.add_isReal one_isReal hdR) hn) (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal h3nR hdR)) ha h1d_pow ha0.1
        have h2' : (FUNCT_3.one +ᶜ (NEWTON.pow (XCMPLX_1.two +ᶜ FUNCT_3.one) n *ᶜ d)) *ᶜ a <ᵉ NEWTON.pow r n := by
          rw [XCMPLX_0.mul_comm (rc (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal h3nR hdR))) (rc ha),
            XCMPLX_1.th8 (rc ha) (rc one_isReal) (rc (XREAL_0.mul_isReal h3nR hdR)), mul_one_r ha,
            XCMPLX_0.mul_comm (rc ha) (rc (XREAL_0.mul_isReal h3nR hdR))]
          have h := XREAL_1.th8 (XREAL_0.mul_isReal (XREAL_0.mul_isReal h3nR hdR) ha) hdiffR ha ha h3nd_a_lt (XXREAL_0.le_refl (re ha))
          rwa [XCMPLX_0.add_comm (rc (XREAL_0.mul_isReal (XREAL_0.mul_isReal h3nR hdR) ha)) (rc ha), sub_add_c (pow_isReal hrR hn) ha] at h
        exact lt_of_le_of_lt_r (XREAL_0.mul_isReal (pow_isReal (XREAL_0.add_isReal one_isReal hdR) hn) ha)
          (XREAL_0.mul_isReal (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal h3nR hdR)) ha) (pow_isReal hrR hn) h1' h2'
      -- So q = r / (1 + d) < r satisfies a < q^n, hence q is an upper bound of S!
      let q := r /ᶜ (FUNCT_3.one +ᶜ d)
      have h1dR := XREAL_0.add_isReal one_isReal hdR
      have h1d0 : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one +ᶜ d := lt_trans_r zero_isReal one_isReal h1dR zero_lt_one (XREAL_1.th29 hdR one_isReal hd_pos)
      have hqR := XREAL_0.div_isReal hrR h1dR
      have hq0 : (∅ : TarskiSet.{u}) <ᵉ q := XREAL_1.th139 hrR h1dR hr_pos h1d0
      have hq_lt_r : q <ᵉ r := by
        have h := XREAL_1.th68 one_isReal h1dR hqR hq0 (XREAL_1.th29 hdR one_isReal hd_pos)
        rwa [one_mul_r hqR, XCMPLX_0.mul_comm (rc h1dR) (rc hqR), XCMPLX_1.th87 (rc hrR) (rc h1dR) (Ne.symm h1d0.2)] at h
      have ha_lt_qn : a <ᵉ NEWTON.pow q n := by
        rw [th8 h1dR hrR hn]
        have h := XREAL_1.th74 (XREAL_0.mul_isReal (pow_isReal h1dR hn) ha) (pow_isReal hrR hn) (pow_isReal h1dR hn) (th6 h1dR hn h1d0) h1d_a_lt
        rwa [XCMPLX_0.mul_comm (rc (pow_isReal h1dR hn)) (rc ha), ← XCMPLX_1.th89 (rc ha) (rc (pow_isReal h1dR hn)) (Ne.symm (th6 h1dR hn h1d0).2)] at h
      have hq_ub : XXREAL_2.isUpperBound S q := ⟨re hqR, fun x hx => by
        obtain ⟨hxR, hx0, hxpow⟩ := (hS_mem x).mp hx
        rcases XXREAL_0.le_connected (re hxR) (re hqR) with hle' | hle'
        · exact hle'
        · by_cases heq : x = q
          · rw [heq]; exact XXREAL_0.le_refl (re hqR)
          · have hqn_lt := th10 hqR hxR hn hq0.1 ⟨hle', Ne.symm heq⟩ h1
            exact (lt_asymm_r ha (pow_isReal hxR hn) (lt_trans_r ha (pow_isReal hqR hn) (pow_isReal hxR hn) ha_lt_qn hqn_lt)
              ⟨hxpow, fun h => (lt_trans_r ha (pow_isReal hqR hn) (pow_isReal hxR hn) ha_lt_qn hqn_lt).2 h.symm⟩).elim⟩
      have hr_le_q : r ≤ᵉ q := (XXREAL_2.def3_spec hSe).2 q hq_ub
      exact lt_asymm_r hqR hrR hq_lt_r ⟨hr_le_q, Ne.symm hq_lt_r.2⟩
    have hge : a ≤ᵉ NEWTON.pow r n := Classical.byContradiction fun hnot => by
      have hlt : NEWTON.pow r n <ᵉ a := by
        rcases XXREAL_0.le_connected (re ha) (re (pow_isReal hrR hn)) with h | h
        · exact (hnot h).elim
        · exact ⟨h, fun heq => hnot (heq.symm ▸ XXREAL_0.le_refl (re ha))⟩
      -- Pick d ∈ (0, 1) small enough that (r*(1+d))^n ≤ a, contradicting r = sup S!
      have hdiffR := XREAL_0.sub_isReal ha (pow_isReal hrR hn)
      have hdiff0 : (∅ : TarskiSet.{u}) <ᵉ a -ᶜ NEWTON.pow r n := XREAL_1.th50 (pow_isReal hrR hn) ha hlt
      let den := (XCMPLX_1.two *ᶜ NEWTON.pow (XCMPLX_1.two +ᶜ FUNCT_3.one) n) *ᶜ NEWTON.pow r n
      have hrn0 := th6 hrR hn hr_pos
      have h20 : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two := two_eq_one_add_one ▸ lt_trans_r zero_isReal one_isReal (XREAL_0.add_isReal one_isReal one_isReal) zero_lt_one (XREAL_1.th29 one_isReal one_isReal zero_lt_one)
      have hdenR := XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal h3nR) (pow_isReal hrR hn)
      have hden0 : (∅ : TarskiSet.{u}) <ᵉ den := XREAL_1.th129 (XREAL_0.mul_isReal two_isReal h3nR) (pow_isReal hrR hn) (XREAL_1.th129 two_isReal h3nR h20 h3n0) hrn0
      let d0 := (a -ᶜ NEWTON.pow r n) /ᶜ den
      have hd0R := XREAL_0.div_isReal hdiffR hdenR
      have hd0_pos : (∅ : TarskiSet.{u}) <ᵉ d0 := XREAL_1.th139 hdiffR hdenR hdiff0 hden0
      let half := FUNCT_3.one /ᶜ XCMPLX_1.two
      have hhalfR := XREAL_0.div_isReal one_isReal two_isReal
      have hhalf0 : (∅ : TarskiSet.{u}) <ᵉ half := XREAL_1.th215 one_isReal zero_lt_one
      let d := XXREAL_0.min half d0
      have hdR : XREAL_0.isReal d := by
        show XREAL_0.isReal (XXREAL_0.min half d0)
        rcases XXREAL_0.th15 half d0 with h | h <;> rw [h]
        · exact hhalfR
        · exact hd0R
      have hd_pos : (∅ : TarskiSet.{u}) <ᵉ d := by
        show (∅ : TarskiSet.{u}) <ᵉ XXREAL_0.min half d0
        rcases XXREAL_0.th15 half d0 with h | h <;> rw [h]
        · exact hhalf0
        · exact hd0_pos
      have hd_lt1 : d <ᵉ FUNCT_3.one :=
        lt_of_le_of_lt_r hdR hhalfR one_isReal (XXREAL_0.th17 (re hhalfR) (re hd0R)) (XREAL_1.th216 one_isReal zero_lt_one)
      have hd_le_d0 : d ≤ᵉ d0 := by
        have h : d = XXREAL_0.min half d0 := rfl
        rw [h, XXREAL_0.min_comm (re hhalfR) (re hd0R)]
        exact XXREAL_0.th17 (re hd0R) (re hhalfR)
      have h1d_pow := th17 hdR hn hd_pos hd_lt1
      have h3nd_rn_lt : (NEWTON.pow (XCMPLX_1.two +ᶜ FUNCT_3.one) n *ᶜ d) *ᶜ NEWTON.pow r n <ᵉ a -ᶜ NEWTON.pow r n := by
        have h1' : (NEWTON.pow (XCMPLX_1.two +ᶜ FUNCT_3.one) n *ᶜ d) *ᶜ NEWTON.pow r n ≤ᵉ (NEWTON.pow (XCMPLX_1.two +ᶜ FUNCT_3.one) n *ᶜ d0) *ᶜ NEWTON.pow r n :=
          XREAL_1.th64 (XREAL_0.mul_isReal h3nR hdR) (XREAL_0.mul_isReal h3nR hd0R) (pow_isReal hrR hn)
            (by rw [XCMPLX_0.mul_comm (rc h3nR) (rc hdR), XCMPLX_0.mul_comm (rc h3nR) (rc hd0R)]; exact XREAL_1.th64 hdR hd0R h3nR hd_le_d0 h3n0.1) hrn0.1
        have heq : (NEWTON.pow (XCMPLX_1.two +ᶜ FUNCT_3.one) n *ᶜ d0) *ᶜ NEWTON.pow r n = (a -ᶜ NEWTON.pow r n) /ᶜ XCMPLX_1.two := by
          have hden_ne : den ≠ ∅ := Ne.symm hden0.2
          have h2_ne : XCMPLX_1.two ≠ ∅ := Ne.symm h20.2
          have hmul_den : ((NEWTON.pow (XCMPLX_1.two +ᶜ FUNCT_3.one) n *ᶜ d0) *ᶜ NEWTON.pow r n) *ᶜ XCMPLX_1.two = a -ᶜ NEWTON.pow r n := by
            have hrearr : ((NEWTON.pow (XCMPLX_1.two +ᶜ FUNCT_3.one) n *ᶜ d0) *ᶜ NEWTON.pow r n) *ᶜ XCMPLX_1.two = d0 *ᶜ den := by
              show ((NEWTON.pow (XCMPLX_1.two +ᶜ FUNCT_3.one) n *ᶜ d0) *ᶜ NEWTON.pow r n) *ᶜ XCMPLX_1.two = d0 *ᶜ ((XCMPLX_1.two *ᶜ NEWTON.pow (XCMPLX_1.two +ᶜ FUNCT_3.one) n) *ᶜ NEWTON.pow r n)
              rw [XCMPLX_0.mul_comm (rc h3nR) (rc hd0R), ← XCMPLX_1.th4 (rc hd0R) (rc h3nR) (rc (pow_isReal hrR hn)),
                ← XCMPLX_1.th4 (rc hd0R) (rc (XREAL_0.mul_isReal h3nR (pow_isReal hrR hn))) (rc two_isReal),
                XCMPLX_0.mul_comm (rc (XREAL_0.mul_isReal h3nR (pow_isReal hrR hn))) (rc two_isReal),
                XCMPLX_1.th4 (rc two_isReal) (rc h3nR) (rc (pow_isReal hrR hn))]
            rw [hrearr]; exact XCMPLX_1.th87 (rc hdiffR) (rc hdenR) hden_ne
          have := congrArg (fun t => t /ᶜ XCMPLX_1.two) hmul_den
          rwa [← XCMPLX_1.th89 (rc (XREAL_0.mul_isReal (XREAL_0.mul_isReal h3nR hd0R) (pow_isReal hrR hn))) (rc two_isReal) h2_ne] at this
        rw [heq] at h1'
        exact lt_of_le_of_lt_r (XREAL_0.mul_isReal (XREAL_0.mul_isReal h3nR hdR) (pow_isReal hrR hn)) (XREAL_0.div_isReal hdiffR two_isReal) hdiffR h1' (XREAL_1.th216 hdiffR hdiff0)
      let q := r *ᶜ (FUNCT_3.one +ᶜ d)
      have h1dR := XREAL_0.add_isReal one_isReal hdR
      have hqR := XREAL_0.mul_isReal hrR h1dR
      have h1d0 : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one +ᶜ d := lt_trans_r zero_isReal one_isReal h1dR zero_lt_one (XREAL_1.th29 hdR one_isReal hd_pos)
      have hq0 : (∅ : TarskiSet.{u}) <ᵉ q := XREAL_1.th129 hrR h1dR hr_pos h1d0
      have hqn_le : NEWTON.pow q n ≤ᵉ a := by
        rw [NEWTON.th7 (rc hrR) (rc h1dR) hn, XCMPLX_0.mul_comm (rc (pow_isReal hrR hn)) (rc (pow_isReal h1dR hn))]
        have h1' := XREAL_1.th64 (pow_isReal h1dR hn) (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal h3nR hdR)) (pow_isReal hrR hn) h1d_pow hrn0.1
        have h2' : (FUNCT_3.one +ᶜ (NEWTON.pow (XCMPLX_1.two +ᶜ FUNCT_3.one) n *ᶜ d)) *ᶜ NEWTON.pow r n <ᵉ a := by
          rw [XCMPLX_0.mul_comm (rc (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal h3nR hdR))) (rc (pow_isReal hrR hn)),
            XCMPLX_1.th8 (rc (pow_isReal hrR hn)) (rc one_isReal) (rc (XREAL_0.mul_isReal h3nR hdR)), mul_one_r (pow_isReal hrR hn),
            XCMPLX_0.mul_comm (rc (pow_isReal hrR hn)) (rc (XREAL_0.mul_isReal h3nR hdR))]
          have h := XREAL_1.th8 (XREAL_0.mul_isReal (XREAL_0.mul_isReal h3nR hdR) (pow_isReal hrR hn)) hdiffR (pow_isReal hrR hn) (pow_isReal hrR hn) h3nd_rn_lt (XXREAL_0.le_refl (re (pow_isReal hrR hn)))
          rwa [XCMPLX_0.add_comm (rc (XREAL_0.mul_isReal (XREAL_0.mul_isReal h3nR hdR) (pow_isReal hrR hn))) (rc (pow_isReal hrR hn)), sub_add_c ha (pow_isReal hrR hn)] at h
        exact (lt_of_le_of_lt_r (XREAL_0.mul_isReal (pow_isReal h1dR hn) (pow_isReal hrR hn)) (XREAL_0.mul_isReal (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal h3nR hdR)) (pow_isReal hrR hn)) ha h1' h2').1
      have hq_in_S : q ∈ S := (hS_mem q).mpr ⟨hqR, hq0.1, hqn_le⟩
      have hr_lt_q : r <ᵉ q := by
        have h := XREAL_1.th68 one_isReal h1dR hrR hr_pos (XREAL_1.th29 hdR one_isReal hd_pos)
        rwa [one_mul_r hrR, XCMPLX_0.mul_comm (rc h1dR) (rc hrR)] at h
      exact lt_asymm_r hrR hqR hr_lt_q ⟨XXREAL_2.th4 hSe hq_in_S, Ne.symm hr_lt_q.2⟩
    exact le_antisymm_r (pow_isReal hrR hn) ha hle hge
  exact ⟨r, hrR, hr_pos, hrpow⟩

/-- `PREPOWER:def 2` (`Def2`): `n -Root a`, the unique non-negative real `n`-th root of `a ≥ 0` (`n ≥ 1`). -/
noncomputable def nRoot (n a : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable (ORDINAL1.isNatural n ∧ FUNCT_3.one ≤ᵉ n ∧ XREAL_0.isReal a ∧ (∅ : TarskiSet.{u}) <ᵉ a)
  if h : ORDINAL1.isNatural n ∧ FUNCT_3.one ≤ᵉ n ∧ XREAL_0.isReal a ∧ (∅ : TarskiSet.{u}) <ᵉ a then
    Classical.choose (exists_pos_nRoot h.1 h.2.1 h.2.2.1 h.2.2.2)
  else ∅

/-- `PREPOWER:def 2` specification for `a > 0`. -/
theorem def2_pos {n a : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (h1 : FUNCT_3.one ≤ᵉ n)
    (ha : XREAL_0.isReal a) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    XREAL_0.isReal (nRoot n a) ∧ (∅ : TarskiSet.{u}) <ᵉ nRoot n a ∧ NEWTON.pow (nRoot n a) n = a := by
  unfold nRoot; rw [dite_eq_left ⟨hn, h1, ha, ha0⟩]
  exact Classical.choose_spec (exists_pos_nRoot hn h1 ha ha0)

/-- `PREPOWER:def 2` specification for `a = 0`. -/
theorem def2_zero (n : TarskiSet.{u}) : nRoot n ∅ = ∅ := by
  unfold nRoot; rw [dite_eq_right (fun h => h.2.2.2.2 rfl)]

/-- Redefinition (`PREPOWER` line 813): `n -Root a` is real. -/
theorem nRoot_isReal (n a : TarskiSet.{u}) : XREAL_0.isReal (nRoot n a) := by
  unfold nRoot
  by_cases h : ORDINAL1.isNatural n ∧ FUNCT_3.one ≤ᵉ n ∧ XREAL_0.isReal a ∧ (∅ : TarskiSet.{u}) <ᵉ a
  · rw [dite_eq_left h]; exact (Classical.choose_spec (exists_pos_nRoot h.1 h.2.1 h.2.2.1 h.2.2.2)).1
  · rw [dite_eq_right h]; exact zero_isReal

/-- Non-negativity of `n -Root a`. -/
theorem nRoot_nonneg (n a : TarskiSet.{u}) : (∅ : TarskiSet.{u}) ≤ᵉ nRoot n a := by
  unfold nRoot
  by_cases h : ORDINAL1.isNatural n ∧ FUNCT_3.one ≤ᵉ n ∧ XREAL_0.isReal a ∧ (∅ : TarskiSet.{u}) <ᵉ a
  · rw [dite_eq_left h]; exact (Classical.choose_spec (exists_pos_nRoot h.1 h.2.1 h.2.2.1 h.2.2.2)).2.1.1
  · rw [dite_eq_right h]; exact XXREAL_0.le_refl (re zero_isReal)

/-- Uniqueness of `n -Root a` for `a ≥ 0, n ≥ 1`. -/
theorem def2_unique {n a r : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (h1 : FUNCT_3.one ≤ᵉ n)
    (ha : XREAL_0.isReal a) (hr : XREAL_0.isReal r) (hr0 : (∅ : TarskiSet.{u}) ≤ᵉ r)
    (hpow : NEWTON.pow r n = a) : r = nRoot n a := by
  by_cases hr_eq : r = ∅
  · rw [hr_eq] at hpow; rw [NEWTON.th11 hn h1] at hpow
    rw [hr_eq, ← hpow, def2_zero]
  · have hr_pos : (∅ : TarskiSet.{u}) <ᵉ r := ⟨hr0, Ne.symm hr_eq⟩
    have ha_pos : (∅ : TarskiSet.{u}) <ᵉ a := hpow ▸ th6 hr hn hr_pos
    obtain ⟨hsR, hs0, hspow⟩ := def2_pos hn h1 ha ha_pos
    rcases XXREAL_0.le_connected (re hr) (re hsR) with hle | hle
    · by_cases heq : r = nRoot n a; · exact heq
      · exact ((th10 hr hsR hn hr0 ⟨hle, heq⟩ h1).2 (hpow.trans hspow.symm)).elim
    · by_cases heq : nRoot n a = r; · exact heq.symm
      · exact ((th10 hsR hr hn hs0.1 ⟨hle, heq⟩ h1).2 (hspow.trans hpow.symm)).elim

/-- `PREPOWER:19` (`Th19`): `a ≥ 0 ∧ n ≥ 1 → (n -Root a) |^ n = a ∧ n -Root (a |^ n) = a`. -/
theorem th19 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (h1 : FUNCT_3.one ≤ᵉ n) :
    NEWTON.pow (nRoot n a) n = a ∧ nRoot n (NEWTON.pow a n) = a := by
  refine ⟨?_, (def2_unique hn h1 (pow_isReal ha hn) ha ha0 rfl).symm⟩
  by_cases ha_eq : a = ∅
  · rw [ha_eq, def2_zero, NEWTON.th11 hn h1]
  · exact (def2_pos hn h1 ha ⟨ha0, Ne.symm ha_eq⟩).2.2

/-- `PREPOWER:20` (`Th20`): `n ≥ 1 → n -Root 1 = 1`. -/
theorem th20 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (h1 : FUNCT_3.one ≤ᵉ n) :
    nRoot n FUNCT_3.one = FUNCT_3.one :=
  (def2_unique hn h1 one_isReal one_isReal zero_lt_one.1 (NEWTON.th10 hn)).symm

/-- `PREPOWER:21` (`Th21`): `a ≥ 0 → 1 -Root a = a`. -/
theorem th21 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) :
    nRoot FUNCT_3.one a = a :=
  (def2_unique one_isNatural (XXREAL_0.le_refl (re one_isReal)) ha ha ha0 (NEWTON.th5 (rc ha))).symm

/-- `PREPOWER:22` (`Th22`): `a ≥ 0 ∧ b ≥ 0 ∧ n ≥ 1 → n -Root (a * b) = n -Root a * n -Root b`. -/
theorem th22 {a b n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hn : ORDINAL1.isNatural n) (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b)
    (h1 : FUNCT_3.one ≤ᵉ n) :
    nRoot n (a *ᶜ b) = nRoot n a *ᶜ nRoot n b := by
  have hpow : NEWTON.pow (nRoot n a *ᶜ nRoot n b) n = a *ᶜ b := by
    rw [NEWTON.th7 (rc (nRoot_isReal n a)) (rc (nRoot_isReal n b)) hn, (th19 ha hn ha0 h1).1, (th19 hb hn hb0 h1).1]
  exact (def2_unique hn h1 (XREAL_0.mul_isReal ha hb) (XREAL_0.mul_isReal (nRoot_isReal n a) (nRoot_isReal n b))
    (XREAL_1.th127 (nRoot_isReal n a) (nRoot_isReal n b) (nRoot_nonneg n a) (nRoot_nonneg n b)) hpow).symm

/-- `PREPOWER:23` (`Th23`): `a > 0 ∧ n ≥ 1 → n -Root (1 / a) = 1 / (n -Root a)`. -/
theorem th23 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (h1 : FUNCT_3.one ≤ᵉ n) :
    nRoot n (FUNCT_3.one /ᶜ a) = FUNCT_3.one /ᶜ nRoot n a := by
  obtain ⟨hrR, hr0, hrpow⟩ := def2_pos hn h1 ha ha0
  have hpow : NEWTON.pow (FUNCT_3.one /ᶜ nRoot n a) n = FUNCT_3.one /ᶜ a := by
    rw [th7 hrR hn, hrpow]
  exact (def2_unique hn h1 (XREAL_0.div_isReal one_isReal ha) (XREAL_0.div_isReal one_isReal hrR)
    (XREAL_1.th139 one_isReal hrR zero_lt_one hr0).1 hpow).symm

/-- `PREPOWER:24`: `a ≥ 0 ∧ b > 0 ∧ n ≥ 1 → n -Root (a / b) = n -Root a / n -Root b`. -/
theorem th24 {a b n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hn : ORDINAL1.isNatural n) (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b)
    (h1 : FUNCT_3.one ≤ᵉ n) :
    nRoot n (a /ᶜ b) = nRoot n a /ᶜ nRoot n b := by
  have hab : a /ᶜ b = a *ᶜ (FUNCT_3.one /ᶜ b) := by rw [XCMPLX_1.th215 (rc hb)]; exact XCMPLX_0.def9 a b
  rw [hab, th22 ha (XREAL_0.div_isReal one_isReal hb) hn ha0 (XREAL_1.th139 one_isReal hb zero_lt_one hb0).1 h1,
    th23 hb hn hb0 h1, XCMPLX_1.th215 (rc (nRoot_isReal n b)), ← XCMPLX_0.def9]

/-- `PREPOWER:25` (`Th25`): `a ≥ 0 ∧ n ≥ 1 ∧ m ≥ 1 → n -Root (m -Root a) = (n * m) -Root a`. -/
theorem th25 {a n m : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (h1n : FUNCT_3.one ≤ᵉ n) (h1m : FUNCT_3.one ≤ᵉ m) :
    nRoot n (nRoot m a) = nRoot (n *ᶜ m) a := by
  have hnm : ORDINAL1.isNatural (n *ᶜ m) := NAT_1.mul_isNatural hn hm
  have h1nm : FUNCT_3.one ≤ᵉ n *ᶜ m := by
    have h := XREAL_1.th66 one_isReal (nat_isReal hn) one_isReal (nat_isReal hm) zero_lt_one.1 h1n zero_lt_one.1 h1m
    rwa [one_mul_r one_isReal] at h
  have hpow : NEWTON.pow (nRoot n (nRoot m a)) (n *ᶜ m) = a := by
    rw [← NEWTON.th9 (rc (nRoot_isReal n (nRoot m a))) hn hm,
      (th19 (nRoot_isReal m a) hn (nRoot_nonneg m a) h1n).1, (th19 ha hm ha0 h1m).1]
  exact def2_unique hnm h1nm ha (nRoot_isReal n (nRoot m a)) (nRoot_nonneg n (nRoot m a)) hpow

/-- `PREPOWER:26` (`Th26`): `a ≥ 0 ∧ n ≥ 1 ∧ m ≥ 1 → n -Root a * m -Root a = (n * m) -Root (a |^ (n + m))`. -/
theorem th26 {a n m : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (h1n : FUNCT_3.one ≤ᵉ n) (h1m : FUNCT_3.one ≤ᵉ m) :
    nRoot n a *ᶜ nRoot m a = nRoot (n *ᶜ m) (NEWTON.pow a (n +ᶜ m)) := by
  have hnm := NAT_1.mul_isNatural hn hm
  have h1nm : FUNCT_3.one ≤ᵉ n *ᶜ m := by
    have h := XREAL_1.th66 one_isReal (nat_isReal hn) one_isReal (nat_isReal hm) zero_lt_one.1 h1n zero_lt_one.1 h1m
    rwa [one_mul_r one_isReal] at h
  have hpow : NEWTON.pow (nRoot n a *ᶜ nRoot m a) (n *ᶜ m) = NEWTON.pow a (n +ᶜ m) := by
    rw [NEWTON.th7 (rc (nRoot_isReal n a)) (rc (nRoot_isReal m a)) hnm,
      ← NEWTON.th9 (rc (nRoot_isReal n a)) hn hm, (th19 ha hn ha0 h1n).1,
      XCMPLX_0.mul_comm (rc (nat_isReal hn)) (rc (nat_isReal hm)),
      ← NEWTON.th9 (rc (nRoot_isReal m a)) hm hn, (th19 ha hm ha0 h1m).1,
      ← NEWTON.th8 (rc ha) hm hn, XCMPLX_0.add_comm (rc (nat_isReal hm)) (rc (nat_isReal hn))]
  exact def2_unique hnm h1nm (pow_isReal ha (NAT_1.add_isNatural hn hm))
    (XREAL_0.mul_isReal (nRoot_isReal n a) (nRoot_isReal m a))
    (XREAL_1.th127 (nRoot_isReal n a) (nRoot_isReal m a) (nRoot_nonneg n a) (nRoot_nonneg m a)) hpow

/-- `PREPOWER:27` (`Th27`): `0 ≤ a ∧ a ≤ b ∧ n ≥ 1 → n -Root a ≤ n -Root b`. -/
theorem th27 {a b n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hn : ORDINAL1.isNatural n) (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hab : a ≤ᵉ b)
    (h1 : FUNCT_3.one ≤ᵉ n) : nRoot n a ≤ᵉ nRoot n b := by
  have hb0 := le_trans_r zero_isReal ha hb ha0 hab
  rcases XXREAL_0.le_connected (re (nRoot_isReal n a)) (re (nRoot_isReal n b)) with hle | hle
  · exact hle
  · by_cases heq : nRoot n b = nRoot n a
    · rw [heq]; exact XXREAL_0.le_refl (re (nRoot_isReal n a))
    · have hlt := th10 (nRoot_isReal n b) (nRoot_isReal n a) hn (nRoot_nonneg n b) ⟨hle, heq⟩ h1
      rw [(th19 hb hn hb0 h1).1, (th19 ha hn ha0 h1).1] at hlt
      exact (lt_asymm_r hb ha hlt ⟨hab, Ne.symm hlt.2⟩).elim

/-- `PREPOWER:28` (`Th28`): `0 ≤ a ∧ a < b ∧ n ≥ 1 → n -Root a < n -Root b`. -/
theorem th28 {a b n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hn : ORDINAL1.isNatural n) (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hab : a <ᵉ b)
    (h1 : FUNCT_3.one ≤ᵉ n) : nRoot n a <ᵉ nRoot n b := by
  have hb0 := le_trans_r zero_isReal ha hb ha0 hab.1
  refine ⟨th27 ha hb hn ha0 hab.1 h1, fun heq => hab.2 ?_⟩
  rw [← (th19 ha hn ha0 h1).1, ← (th19 hb hn hb0 h1).1, heq]

/-- `PREPOWER:29` (`Th29`): `a ≥ 1 ∧ n ≥ 1 → 1 ≤ n -Root a ∧ n -Root a ≤ a`. -/
theorem th29 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha1 : FUNCT_3.one ≤ᵉ a) (h1 : FUNCT_3.one ≤ᵉ n) :
    FUNCT_3.one ≤ᵉ nRoot n a ∧ nRoot n a ≤ᵉ a := by
  have h1r : FUNCT_3.one ≤ᵉ nRoot n a := by
    rw [← th20 hn h1]; exact th27 one_isReal ha hn zero_lt_one.1 ha1 h1
  have hra : nRoot n a ≤ᵉ a := by
    have h := th12 (nRoot_isReal n a) hn h1r h1
    rwa [(th19 ha hn (le_trans_r zero_isReal one_isReal ha zero_lt_one.1 ha1) h1).1] at h
  exact ⟨h1r, hra⟩

/-- `PREPOWER:30` (`Th30`): `0 ≤ a ∧ a < 1 ∧ n ≥ 1 → a ≤ n -Root a ∧ n -Root a < 1`. -/
theorem th30 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (ha1 : a <ᵉ FUNCT_3.one) (h1 : FUNCT_3.one ≤ᵉ n) :
    a ≤ᵉ nRoot n a ∧ nRoot n a <ᵉ FUNCT_3.one := by
  have hr1 : nRoot n a <ᵉ FUNCT_3.one := by
    rw [← th20 hn h1]; exact th28 ha one_isReal hn ha0 ha1 h1
  refine ⟨?_, hr1⟩
  by_cases ha_eq : a = ∅
  · rw [ha_eq, def2_zero]; exact XXREAL_0.le_refl (re zero_isReal)
  · have hr0 := (def2_pos hn h1 ha ⟨ha0, Ne.symm ha_eq⟩).2.1
    have h := th14 (nRoot_isReal n a) hn hr0 hr1.1 h1
    rwa [(th19 ha hn ha0 h1).1] at h

/-- `PREPOWER:31` (`Th31`): `a > 0 ∧ n ≥ 1 → n -Root a - 1 ≤ (a - 1) / n`. -/
theorem th31 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (h1 : FUNCT_3.one ≤ᵉ n) :
    nRoot n a -ᶜ FUNCT_3.one ≤ᵉ (a -ᶜ FUNCT_3.one) /ᶜ n := by
  obtain ⟨hrR, hr0, hrpow⟩ := def2_pos hn h1 ha ha0
  have hnR := nat_isReal hn
  have hn0 : (∅ : TarskiSet.{u}) <ᵉ n := lt_of_lt_of_le_r zero_isReal one_isReal hnR zero_lt_one h1
  let d := nRoot n a -ᶜ FUNCT_3.one
  have hdR := XREAL_0.sub_isReal hrR one_isReal
  have hd_gt : (-ᶜ FUNCT_3.one) <ᵉ d := by
    have h := XREAL_1.th14 zero_isReal hrR one_isReal one_isReal hr0 (XXREAL_0.le_refl (re one_isReal))
    rwa [XCMPLX_0.def8, zero_add_r (XREAL_0.neg_isReal one_isReal)] at h
  have hbern := th16 hdR hn hd_gt
  have h1d : FUNCT_3.one +ᶜ d = nRoot n a := by
    rw [XCMPLX_0.add_comm (rc one_isReal) (rc hdR)]; exact sub_add_c hrR one_isReal
  rw [h1d, hrpow] at hbern
  have hnd : n *ᶜ d ≤ᵉ a -ᶜ FUNCT_3.one := by
    have h := (XREAL_1.th9 (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal hnR hdR)) ha one_isReal).mp hbern
    rwa [add_sub_left_c one_isReal (XREAL_0.mul_isReal hnR hdR)] at h
  have hdiv := XREAL_1.th72 (XREAL_0.sub_isReal ha one_isReal) (XREAL_0.mul_isReal hnR hdR) hnR hn0.1 hnd
  rwa [XCMPLX_0.mul_comm (rc hnR) (rc hdR), ← XCMPLX_1.th89 (rc hdR) (rc hnR) (Ne.symm hn0.2)] at hdiv

/-- `PREPOWER:32`: `a ≥ 0 → 2 -Root a = sqrt a`. -/
theorem th32 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) :
    nRoot XCMPLX_1.two a = SQUARE_1.sqrt a := by
  have h12 : FUNCT_3.one ≤ᵉ XCMPLX_1.two := two_eq_one_add_one ▸ NAT_1.th11 one_isNatural one_isNatural
  have hsqR := SQUARE_1.sqrt_isReal a
  have hsq0 := (SQUARE_1.def2 ha ha0).1
  have hpow : NEWTON.pow (SQUARE_1.sqrt a) XCMPLX_1.two = a := by
    rw [two_eq_one_add_one, NEWTON.th6 (rc hsqR) one_isNatural, NEWTON.th5 (rc hsqR)]
    exact (SQUARE_1.def2 ha ha0).2
  exact (def2_unique two_isNatural h12 ha hsqR hsq0 hpow).symm

/-- `PREPOWER:33`: for `a > 0`, `s.n = n -Root a` (`n ≥ 1`) converges to `1`. -/
theorem th33 {s a : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) (ha : XREAL_0.isReal a)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a)
    (happ : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → FUNCT_1.apply s n = nRoot n a) :
    COMSEQ_2.isConvergent s ∧ SEQ_2.lim s = FUNCT_3.one := by
  -- First prove the a ≥ 1 case: 0 ≤ nRoot n a - 1 ≤ (a - 1) / n → 0
  have hge1 : ∀ b, XREAL_0.isReal b → FUNCT_3.one ≤ᵉ b → ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ N, ORDINAL1.isNatural N ∧ FUNCT_3.one ≤ᵉ N ∧
        ∀ m, ORDINAL1.isNatural m → N ≤ᵉ m → COMPLEX1.cabs (nRoot m b -ᶜ FUNCT_3.one) <ᵉ p := by
    intro b hb hb1 p hp hp0
    have hb0 := lt_of_lt_of_le_r zero_isReal one_isReal hb zero_lt_one hb1
    obtain ⟨N0, hN0, hN0gt⟩ := SEQ_4.th3 (XREAL_0.div_isReal (XREAL_0.sub_isReal hb one_isReal) hp)
    let N := N0 +ᶜ FUNCT_3.one
    have hN := NAT_1.add_isNatural hN0 one_isNatural
    have h1N : FUNCT_3.one ≤ᵉ N := by show FUNCT_3.one ≤ᵉ N0 +ᶜ FUNCT_3.one; rw [XCMPLX_0.add_comm (rc (nat_isReal hN0)) (rc one_isReal)]; exact NAT_1.th11 one_isNatural hN0
    refine ⟨N, hN, h1N, fun m hm hNm => ?_⟩
    have h1m := le_trans_r one_isReal (nat_isReal hN) (nat_isReal hm) h1N hNm
    have hmR := nat_isReal hm
    have hm0 := lt_of_lt_of_le_r zero_isReal one_isReal hmR zero_lt_one h1m
    have hr_ge1 := (th29 hb hm hb1 h1m).1
    have hsub0 : (∅ : TarskiSet.{u}) ≤ᵉ nRoot m b -ᶜ FUNCT_3.one := XREAL_1.th48 one_isReal (nRoot_isReal m b) hr_ge1
    rw [COMPLEX1.th43 (XREAL_0.sub_isReal (nRoot_isReal m b) one_isReal) hsub0]
    have h31 := th31 hb hm hb0 h1m
    have hN0_lt_m : (b -ᶜ FUNCT_3.one) /ᶜ p <ᵉ m :=
      lt_of_lt_of_le_r (XREAL_0.div_isReal (XREAL_0.sub_isReal hb one_isReal) hp) (nat_isReal hN0) hmR hN0gt
        (le_trans_r (nat_isReal hN0) (nat_isReal hN) hmR (NAT_1.th11 hN0 one_isNatural) hNm)
    have hdiv_lt : (b -ᶜ FUNCT_3.one) /ᶜ m <ᵉ p := by
      have h1' := XREAL_1.th68 (XREAL_0.div_isReal (XREAL_0.sub_isReal hb one_isReal) hp) hmR hp hp0 hN0_lt_m
      rw [XCMPLX_1.th87 (rc (XREAL_0.sub_isReal hb one_isReal)) (rc hp) (Ne.symm hp0.2)] at h1'
      have h2' := XREAL_1.th74 (XREAL_0.sub_isReal hb one_isReal) (XREAL_0.mul_isReal hmR hp) hmR hm0 h1'
      rwa [XCMPLX_0.mul_comm (rc hmR) (rc hp), ← XCMPLX_1.th89 (rc hp) (rc hmR) (Ne.symm hm0.2)] at h2'
    exact lt_of_le_of_lt_r (XREAL_0.sub_isReal (nRoot_isReal m b) one_isReal) (XREAL_0.div_isReal (XREAL_0.sub_isReal hb one_isReal) hmR) hp h31 hdiv_lt
  have hconv_1 : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ N, ORDINAL1.isNatural N ∧ ∀ m, ORDINAL1.isNatural m → N ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply s m -ᶜ FUNCT_3.one) <ᵉ p := by
    intro p hp hp0
    rcases XXREAL_0.le_connected (re one_isReal) (re ha) with ha1 | ha1
    · obtain ⟨N, hN, h1N, hm⟩ := hge1 a ha ha1 p hp hp0
      refine ⟨N, hN, fun m hmN hNm => ?_⟩
      rw [happ m hmN (le_trans_r one_isReal (nat_isReal hN) (nat_isReal hmN) h1N hNm)]
      exact hm m hmN hNm
    · -- 0 < a ≤ 1: let b = 1 / a ≥ 1; then 1 - nRoot m a = (nRoot m b - 1) / nRoot m b ≤ nRoot m b - 1!
      let b := FUNCT_3.one /ᶜ a
      have hbR := XREAL_0.div_isReal one_isReal ha
      have hb1 : FUNCT_3.one ≤ᵉ b := by
        have h := XREAL_1.th72 one_isReal ha ha ha0.1 ha1
        rwa [XCMPLX_1.th60 (rc ha) (Ne.symm ha0.2)] at h
      obtain ⟨N, hN, h1N, hmb⟩ := hge1 b hbR hb1 p hp hp0
      refine ⟨N, hN, fun m hmN hNm => ?_⟩
      have h1m := le_trans_r one_isReal (nat_isReal hN) (nat_isReal hmN) h1N hNm
      rw [happ m hmN h1m]
      have hr_le1 : nRoot m a ≤ᵉ FUNCT_3.one := by rw [← th20 hmN h1m]; exact th27 ha one_isReal hmN ha0.1 ha1 h1m
      have hr0 := (def2_pos hmN h1m ha ha0).2.1
      have hrb_eq : nRoot m b = FUNCT_3.one /ᶜ nRoot m a := th23 ha hmN ha0 h1m
      have hrb_ge1 := (th29 hbR hmN hb1 h1m).1
      have hsub_le : nRoot m a -ᶜ FUNCT_3.one ≤ᵉ ∅ := XREAL_1.th47 (nRoot_isReal m a) one_isReal hr_le1
      rw [COMPLEX1.th70 (XREAL_0.sub_isReal (nRoot_isReal m a) one_isReal) hsub_le,
        XCMPLX_1.th142 (rc (nRoot_isReal m a)) (rc one_isReal)]
      have hle_b : FUNCT_3.one -ᶜ nRoot m a ≤ᵉ nRoot m b -ᶜ FUNCT_3.one := by
        have h1' : FUNCT_3.one -ᶜ nRoot m a = (nRoot m b -ᶜ FUNCT_3.one) *ᶜ nRoot m a := by
          rw [hrb_eq, XCMPLX_0.mul_comm (rc (XREAL_0.sub_isReal (XREAL_0.div_isReal one_isReal (nRoot_isReal m a)) one_isReal)) (rc (nRoot_isReal m a)),
            XCMPLX_1.th40 (rc (nRoot_isReal m a)) (rc (XREAL_0.div_isReal one_isReal (nRoot_isReal m a))) (rc one_isReal),
            mul_one_r (nRoot_isReal m a), XCMPLX_0.mul_comm (rc (nRoot_isReal m a)) (rc (XREAL_0.div_isReal one_isReal (nRoot_isReal m a))),
            XCMPLX_1.th87 (rc one_isReal) (rc (nRoot_isReal m a)) (Ne.symm hr0.2)]
        rw [h1']
        have h := XREAL_1.th64 (nRoot_isReal m a) one_isReal (XREAL_0.sub_isReal (nRoot_isReal m b) one_isReal)
          hr_le1 (XREAL_1.th48 one_isReal (nRoot_isReal m b) hrb_ge1)
        rwa [XCMPLX_0.mul_comm (rc (nRoot_isReal m a)) (rc (XREAL_0.sub_isReal (nRoot_isReal m b) one_isReal)),
          one_mul_r (XREAL_0.sub_isReal (nRoot_isReal m b) one_isReal)] at h
      have hmb' := hmb m hmN hNm
      rw [COMPLEX1.th43 (XREAL_0.sub_isReal (nRoot_isReal m b) one_isReal) (XREAL_1.th48 one_isReal (nRoot_isReal m b) hrb_ge1)] at hmb'
      exact lt_of_le_of_lt_r (XREAL_0.sub_isReal one_isReal (nRoot_isReal m a)) (XREAL_0.sub_isReal (nRoot_isReal m b) one_isReal) hp hle_b hmb'
  have hconv : COMSEQ_2.isConvergent s := (SEQ_2.def6 hs).mpr ⟨FUNCT_3.one, one_isReal, hconv_1⟩
  exact ⟨hconv, ((SEQ_2.def7 hs hconv one_isReal).mpr hconv_1).symm⟩


-- ============================================================================
-- Integer powers `a #Z k` (Def3, Th34–Th46)
-- ============================================================================

private theorem int_isReal {k : TarskiSet.{u}} (hk : INT_1.isInteger k) : XREAL_0.isReal k :=
  NUMBERS.th15 k hk

private theorem rat_isReal {p : TarskiSet.{u}} (hp : RAT_1.isRational p) : XREAL_0.isReal p :=
  NUMBERS.th12 p hp

private theorem nat_isInt {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : INT_1.isInteger n :=
  NUMBERS.th17 n (nat_mem_NAT hn)

private theorem int_isRat {k : TarskiSet.{u}} (hk : INT_1.isInteger k) : RAT_1.isRational k :=
  NUMBERS.th14 k hk

private theorem zero_isInt : INT_1.isInteger (∅ : TarskiSet.{u}) := nat_isInt zero_isNatural
private theorem one_isInt : INT_1.isInteger (FUNCT_3.one : TarskiSet.{u}) := nat_isInt one_isNatural
private theorem zero_isRat : RAT_1.isRational (∅ : TarskiSet.{u}) := int_isRat zero_isInt
private theorem one_isRat : RAT_1.isRational (FUNCT_3.one : TarskiSet.{u}) := int_isRat one_isInt

private theorem inv_one_r : XCMPLX_0.inv (FUNCT_3.one : TarskiSet.{u}) = FUNCT_3.one := by
  rw [← XCMPLX_1.th215 (rc one_isReal), XCMPLX_1.th60 (rc one_isReal) (Ne.symm zero_lt_one.2)]

private theorem inv_ne_zero {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) (ha0 : a ≠ ∅) :
    XCMPLX_0.inv a ≠ ∅ := fun h => by
  have h1 := (XCMPLX_0.def7 (rc ha)).1 ha0
  rw [h, mul_zero_r ha] at h1
  exact zero_lt_one.2 h1

/-- `PREPOWER:def 3` (`Def3`): `a #Z k`, integer power of a real number `a` by an integer `k`. -/
noncomputable def powZ (a k : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable ((∅ : TarskiSet.{u}) ≤ᵉ k)
  if (∅ : TarskiSet.{u}) ≤ᵉ k then NEWTON.pow a (COMPLEX1.cabs k)
  else XCMPLX_0.inv (NEWTON.pow a (COMPLEX1.cabs k))

/-- `PREPOWER:def 3` for `0 ≤ k`. -/
theorem def3_nonneg {a k : TarskiSet.{u}} (hk0 : (∅ : TarskiSet.{u}) ≤ᵉ k) :
    powZ a k = NEWTON.pow a (COMPLEX1.cabs k) := by
  unfold powZ; rw [ite_eq_left hk0]

/-- `PREPOWER:def 3` for `k < 0`. -/
theorem def3_neg {a k : TarskiSet.{u}} (hk : XREAL_0.isReal k) (hk0 : k <ᵉ ∅) :
    powZ a k = XCMPLX_0.inv (NEWTON.pow a (COMPLEX1.cabs k)) := by
  unfold powZ
  rw [ite_eq_right (fun h => hk0.2 (le_antisymm_r hk zero_isReal hk0.1 h))]

/-- Registration / Redefinition (`PREPOWER` line 1244): `a #Z k` is real. -/
theorem powZ_isReal {a k : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hk : INT_1.isInteger k) :
    XREAL_0.isReal (powZ a k) := by
  unfold powZ
  have hpowR := pow_isReal ha (abs_int_isNatural hk)
  by_cases h : (∅ : TarskiSet.{u}) ≤ᵉ k
  · rw [ite_eq_left h]; exact hpowR
  · rw [ite_eq_right h]; exact XREAL_0.inv_isReal hpowR

/-- `PREPOWER:34` (`Th34`): `a #Z 0 = 1`. -/
theorem th34 (a : TarskiSet.{u}) : powZ a ∅ = FUNCT_3.one := by
  rw [def3_nonneg (XXREAL_0.le_refl (re zero_isReal)), COMPLEX1.th44, NEWTON.th4]

/-- `PREPOWER:35` (`Th35`): `a #Z 1 = a`. -/
theorem th35 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : powZ a FUNCT_3.one = a := by
  rw [def3_nonneg zero_lt_one.1, COMPLEX1.th43 one_isReal zero_lt_one.1, NEWTON.th5 (rc ha)]

/-- `PREPOWER:36` (`Th36`): for natural `n`, `a #Z n = a |^ n`. -/
theorem th36 {a n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    powZ a n = NEWTON.pow a n := by
  rw [def3_nonneg (NAT_1.th2 hn), COMPLEX1.th43 (nat_isReal hn) (NAT_1.th2 hn)]

/-- `PREPOWER:37`: `1 #Z k = 1`. -/
theorem th37 {k : TarskiSet.{u}} (hk : INT_1.isInteger k) : powZ FUNCT_3.one k = FUNCT_3.one := by
  unfold powZ
  have h1 : NEWTON.pow (FUNCT_3.one : TarskiSet.{u}) (COMPLEX1.cabs k) = FUNCT_3.one :=
    NEWTON.th10 (abs_int_isNatural hk)
  by_cases h : (∅ : TarskiSet.{u}) ≤ᵉ k
  · rw [ite_eq_left h, h1]
  · rw [ite_eq_right h, h1, inv_one_r]

/-- `PREPOWER:38` (`Th38`): `a ≠ 0 → a #Z k ≠ 0`. -/
theorem th38 {a k : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hk : INT_1.isInteger k) (ha0 : a ≠ ∅) :
    powZ a k ≠ ∅ := by
  have hne := th5 ha (abs_int_isNatural hk) ha0
  unfold powZ
  by_cases h : (∅ : TarskiSet.{u}) ≤ᵉ k
  · rw [ite_eq_left h]; exact hne
  · rw [ite_eq_right h]; exact inv_ne_zero (pow_isReal ha (abs_int_isNatural hk)) hne

/-- `PREPOWER:39` (`Th39`): `0 < a → 0 < a #Z k`. -/
theorem th39 {a k : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hk : INT_1.isInteger k)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) : (∅ : TarskiSet.{u}) <ᵉ powZ a k := by
  have hpos := th6 ha (abs_int_isNatural hk) ha0
  unfold powZ
  by_cases h : (∅ : TarskiSet.{u}) ≤ᵉ k
  · rw [ite_eq_left h]; exact hpos
  · rw [ite_eq_right h, ← XCMPLX_1.th215 (rc (pow_isReal ha (abs_int_isNatural hk)))]
    exact XREAL_1.th139 one_isReal (pow_isReal ha (abs_int_isNatural hk)) zero_lt_one hpos

/-- `PREPOWER:40`: `(a * b) #Z k = (a #Z k) * (b #Z k)`. -/
theorem th40 {a b k : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hk : INT_1.isInteger k) :
    powZ (a *ᶜ b) k = powZ a k *ᶜ powZ b k := by
  have habs := abs_int_isNatural hk
  unfold powZ
  by_cases h : (∅ : TarskiSet.{u}) ≤ᵉ k
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, NEWTON.th7 (rc ha) (rc hb) habs]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, NEWTON.th7 (rc ha) (rc hb) habs,
      ← XCMPLX_1.th204 (rc (pow_isReal ha habs)) (rc (pow_isReal hb habs))]

/-- `PREPOWER:41` (`Th41`): `a #Z (-k) = 1 / (a #Z k)`. -/
theorem th41 {a k : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hk : INT_1.isInteger k) :
    powZ a (-ᶜ k) = FUNCT_3.one /ᶜ powZ a k := by
  have hkR := int_isReal hk
  have habs := abs_int_isNatural hk
  rw [XCMPLX_1.th215 (rc (powZ_isReal ha hk))]
  by_cases hk0 : k = ∅
  · rw [hk0, neg_zero_c, th34, inv_one_r]
  · rcases XXREAL_0.le_connected (re zero_isReal) (re hkR) with hle | hle
    · have hneg : (-ᶜ k) <ᵉ ∅ := by
        have h := (XREAL_1.th24 zero_isReal hkR).mp hle
        rw [neg_zero_c] at h
        exact ⟨h, fun heq => hk0 (by have := congrArg XCMPLX_0.neg heq; rwa [XCMPLX_0.neg_involutive (rc hkR), neg_zero_c] at this)⟩
      rw [def3_nonneg hle, def3_neg (XREAL_0.neg_isReal hkR) hneg, COMPLEX1.th52 (rc hkR)]
    · have hneg : k <ᵉ ∅ := ⟨hle, hk0⟩
      have hpos : (∅ : TarskiSet.{u}) ≤ᵉ -ᶜ k := by
        have h := (XREAL_1.th24 hkR zero_isReal).mp hle; rwa [neg_zero_c] at h
      rw [def3_neg hkR hneg, def3_nonneg hpos, COMPLEX1.th52 (rc hkR),
        XCMPLX_0.inv_involutive (rc (pow_isReal ha habs))]

/-- `PREPOWER:42`: `(1 / a) #Z k = 1 / (a #Z k)`. -/
theorem th42 {a k : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hk : INT_1.isInteger k) :
    powZ (FUNCT_3.one /ᶜ a) k = FUNCT_3.one /ᶜ powZ a k := by
  have habs := abs_int_isNatural hk
  unfold powZ
  by_cases h : (∅ : TarskiSet.{u}) ≤ᵉ k
  · rw [ite_eq_left h, ite_eq_left h, th7 ha habs]
  · rw [ite_eq_right h, ite_eq_right h, th7 ha habs, XCMPLX_1.th215 (rc (pow_isReal ha habs)),
      XCMPLX_0.inv_involutive (rc (pow_isReal ha habs)),
      XCMPLX_1.th215 (rc (XREAL_0.inv_isReal (pow_isReal ha habs))),
      XCMPLX_0.inv_involutive (rc (pow_isReal ha habs))]

/-- `PREPOWER:43` (`Th43`): `a ≠ 0 → a #Z (m - n) = (a |^ m) / (a |^ n)`. -/
theorem th43 {a m n : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) (ha0 : a ≠ ∅) :
    powZ a (m -ᶜ n) = NEWTON.pow a m /ᶜ NEWTON.pow a n := by
  have hmR := nat_isReal hm; have hnR := nat_isReal hn
  rcases XXREAL_0.le_connected (re hnR) (re hmR) with hnm | hmn
  · obtain ⟨k, hk, hmk⟩ := NAT_1.th10 hn hm hnm
    have hsub : m -ᶜ n = k := by rw [hmk, add_sub_left_c hnR (nat_isReal hk)]
    rw [hsub, th36 hk, hmk, NEWTON.th8 (rc ha) hn hk,
      XCMPLX_0.mul_comm (rc (pow_isReal ha hn)) (rc (pow_isReal ha hk)),
      ← XCMPLX_1.th89 (rc (pow_isReal ha hk)) (rc (pow_isReal ha hn)) (th5 ha hn ha0)]
  · obtain ⟨k, hk, hnk⟩ := NAT_1.th10 hm hn hmn
    have hsub : m -ᶜ n = -ᶜ k := by
      rw [hnk, XCMPLX_0.def8, XCMPLX_1.th160 (rc hmR) (rc (nat_isReal hk)),
        XCMPLX_0.def8, XCMPLX_0.add_comm (rc (XREAL_0.neg_isReal (nat_isReal hk))) (rc (XREAL_0.neg_isReal hmR)),
        XCMPLX_1.th1 (rc hmR) (rc (XREAL_0.neg_isReal hmR)) (rc (XREAL_0.neg_isReal (nat_isReal hk))),
        XCMPLX_0.def6 (rc hmR), zero_add_r (XREAL_0.neg_isReal (nat_isReal hk))]
    rw [hsub, th41 ha (nat_isInt hk), th36 hk, hnk, NEWTON.th8 (rc ha) hm hk]
    have h1 : NEWTON.pow a m /ᶜ (NEWTON.pow a m *ᶜ NEWTON.pow a k) = FUNCT_3.one /ᶜ NEWTON.pow a k := by
      have := XCMPLX_1.th91 (rc one_isReal) (rc (pow_isReal ha hk)) (rc (pow_isReal ha hm)) (th5 ha hm ha0)
      rw [one_mul_r (pow_isReal ha hm), XCMPLX_0.mul_comm (rc (pow_isReal ha hk)) (rc (pow_isReal ha hm))] at this
      exact this.symm
    exact h1.symm

/-- `PREPOWER:44` (`Th44`): `a ≠ 0 → a #Z (k + l) = (a #Z k) * (a #Z l)`. -/
theorem th44 {a k l : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hk : INT_1.isInteger k) (hl : INT_1.isInteger l) (ha0 : a ≠ ∅) :
    powZ a (k +ᶜ l) = powZ a k *ᶜ powZ a l := by
  have hkR := int_isReal hk; have hlR := int_isReal hl
  rcases XXREAL_0.le_connected (re zero_isReal) (re hkR) with hk0 | hk0
  · have hkN : ORDINAL1.isNatural k := mem_NAT_nat (INT_1.th3 hk hk0)
    rcases XXREAL_0.le_connected (re zero_isReal) (re hlR) with hl0 | hl0
    · have hlN : ORDINAL1.isNatural l := mem_NAT_nat (INT_1.th3 hl hl0)
      rw [th36 (NAT_1.add_isNatural hkN hlN), th36 hkN, th36 hlN, NEWTON.th8 (rc ha) hkN hlN]
    · have hnlN : ORDINAL1.isNatural (-ᶜ l) := mem_NAT_nat (INT_1.th3 (INT_1.neg_isInteger hl)
        (by have h := (XREAL_1.th24 hlR zero_isReal).mp hl0; rwa [neg_zero_c] at h))
      have hkl : k +ᶜ l = k -ᶜ (-ᶜ l) := by rw [XCMPLX_0.def8, XCMPLX_0.neg_involutive (rc hlR)]
      have hl_eq : powZ a l = FUNCT_3.one /ᶜ NEWTON.pow a (-ᶜ l) := by
        have := th41 ha (nat_isInt hnlN); rw [XCMPLX_0.neg_involutive (rc hlR), th36 hnlN] at this; exact this
      rw [hkl, th43 ha hkN hnlN ha0, th36 hkN, hl_eq, XCMPLX_1.th215 (rc (pow_isReal ha hnlN)), ← XCMPLX_0.def9]
  · have hnkN : ORDINAL1.isNatural (-ᶜ k) := mem_NAT_nat (INT_1.th3 (INT_1.neg_isInteger hk)
      (by have h := (XREAL_1.th24 hkR zero_isReal).mp hk0; rwa [neg_zero_c] at h))
    have hk_eq : powZ a k = FUNCT_3.one /ᶜ NEWTON.pow a (-ᶜ k) := by
      have := th41 ha (nat_isInt hnkN); rw [XCMPLX_0.neg_involutive (rc hkR), th36 hnkN] at this; exact this
    rcases XXREAL_0.le_connected (re zero_isReal) (re hlR) with hl0 | hl0
    · have hlN : ORDINAL1.isNatural l := mem_NAT_nat (INT_1.th3 hl hl0)
      have hkl : k +ᶜ l = l -ᶜ (-ᶜ k) := by rw [XCMPLX_0.add_comm (rc hkR) (rc hlR), XCMPLX_0.def8, XCMPLX_0.neg_involutive (rc hkR)]
      rw [hkl, th43 ha hlN hnkN ha0, th36 hlN, hk_eq,
        XCMPLX_0.mul_comm (rc (XREAL_0.div_isReal one_isReal (pow_isReal ha hnkN))) (rc (pow_isReal ha hlN)),
        XCMPLX_1.th215 (rc (pow_isReal ha hnkN)), ← XCMPLX_0.def9]
    · have hnlN : ORDINAL1.isNatural (-ᶜ l) := mem_NAT_nat (INT_1.th3 (INT_1.neg_isInteger hl)
        (by have h := (XREAL_1.th24 hlR zero_isReal).mp hl0; rwa [neg_zero_c] at h))
      have hl_eq : powZ a l = FUNCT_3.one /ᶜ NEWTON.pow a (-ᶜ l) := by
        have := th41 ha (nat_isInt hnlN); rw [XCMPLX_0.neg_involutive (rc hlR), th36 hnlN] at this; exact this
      have hkl : k +ᶜ l = -ᶜ ((-ᶜ k) +ᶜ (-ᶜ l)) := by
        rw [XCMPLX_1.th160 (rc (XREAL_0.neg_isReal hkR)) (rc (XREAL_0.neg_isReal hlR)),
          XCMPLX_0.def8, XCMPLX_0.neg_involutive (rc hkR), XCMPLX_0.neg_involutive (rc hlR),
          XCMPLX_0.add_comm (rc hlR) (rc hkR)]
      rw [hkl, th41 ha (nat_isInt (NAT_1.add_isNatural hnkN hnlN)), th36 (NAT_1.add_isNatural hnkN hnlN),
        NEWTON.th8 (rc ha) hnkN hnlN, hk_eq, hl_eq,
        XCMPLX_1.th76 (rc one_isReal) (rc (pow_isReal ha hnkN)) (rc one_isReal) (rc (pow_isReal ha hnlN)), mul_one_r one_isReal]

/-- `PREPOWER:45` (`Th45`): `(a #Z k) #Z l = a #Z (k * l)`. -/
theorem th45 {a k l : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hk : INT_1.isInteger k) (hl : INT_1.isInteger l) :
    powZ (powZ a k) l = powZ a (k *ᶜ l) := by
  have hnat : ∀ n, ORDINAL1.isNatural n → powZ (powZ a k) n = powZ a (k *ᶜ n) := by
    intro n hn
    have hkR := int_isReal hk; have hnR := nat_isReal hn
    have hkA := abs_int_isNatural hk
    have habs_kn : COMPLEX1.cabs (k *ᶜ n) = COMPLEX1.cabs k *ᶜ n := by
      rw [COMPLEX1.th65 (rc hkR) (rc hnR), COMPLEX1.th43 hnR (NAT_1.th2 hn)]
    rw [th36 hn]
    by_cases hn0 : n = ∅
    · rw [hn0, NEWTON.th4, mul_zero_r hkR, th34]
    · have hn_pos : (∅ : TarskiSet.{u}) <ᵉ n := ⟨NAT_1.th2 hn, Ne.symm hn0⟩
      rcases XXREAL_0.le_connected (re zero_isReal) (re hkR) with hk0 | hk0
      · have hkn0 : (∅ : TarskiSet.{u}) ≤ᵉ k *ᶜ n := XREAL_1.th127 hkR hnR hk0 hn_pos.1
        rw [def3_nonneg hk0, def3_nonneg hkn0, habs_kn, NEWTON.th9 (rc ha) hkA hn]
      · by_cases hk_eq : k = ∅
        · rw [hk_eq, th34, NEWTON.th10 hn, zero_mul_r hnR, th34]
        · have hk_neg : k <ᵉ ∅ := ⟨hk0, hk_eq⟩
          have hkn_neg : (k *ᶜ n) <ᵉ ∅ := by
            have h := XREAL_1.th68 hkR zero_isReal hnR hn_pos hk_neg
            rwa [zero_mul_r hnR] at h
          rw [def3_neg hkR hk_neg, def3_neg (XREAL_0.mul_isReal hkR hnR) hkn_neg, habs_kn,
            ← XCMPLX_1.th215 (rc (pow_isReal ha hkA)), th7 (pow_isReal ha hkA) hn,
            NEWTON.th9 (rc ha) hkA hn, XCMPLX_1.th215 (rc (pow_isReal ha (NAT_1.mul_isNatural hkA hn)))]
  have hlR := int_isReal hl
  rcases XXREAL_0.le_connected (re zero_isReal) (re hlR) with hl0 | hl0
  · exact hnat l (mem_NAT_nat (INT_1.th3 hl hl0))
  · have hnlN : ORDINAL1.isNatural (-ᶜ l) := mem_NAT_nat (INT_1.th3 (INT_1.neg_isInteger hl)
      (by have h := (XREAL_1.th24 hlR zero_isReal).mp hl0; rwa [neg_zero_c] at h))
    have h1 := th41 (powZ_isReal ha hk) (nat_isInt hnlN)
    rw [XCMPLX_0.neg_involutive (rc hlR)] at h1
    rw [h1, hnat (-ᶜ l) hnlN]
    have hknl : k *ᶜ (-ᶜ l) = -ᶜ (k *ᶜ l) := by
      rw [XCMPLX_0.mul_comm (rc (int_isReal hk)) (rc (XREAL_0.neg_isReal hlR)),
        XCMPLX_1.th174 (rc hlR) (rc (int_isReal hk)), XCMPLX_0.mul_comm (rc hlR) (rc (int_isReal hk))]
    rw [hknl, th41 ha (INT_1.mul_isInteger hk hl),
      XCMPLX_1.th215 (rc (XREAL_0.div_isReal one_isReal (powZ_isReal ha (INT_1.mul_isInteger hk hl)))),
      XCMPLX_1.th215 (rc (powZ_isReal ha (INT_1.mul_isInteger hk hl))),
      XCMPLX_0.inv_involutive (rc (powZ_isReal ha (INT_1.mul_isInteger hk hl)))]

/-- `PREPOWER:46` (`Th46`): `a > 0 ∧ n ≥ 1 → (n -Root a) #Z k = n -Root (a #Z k)`. -/
theorem th46 {a n k : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (hk : INT_1.isInteger k) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (h1 : FUNCT_3.one ≤ᵉ n) :
    powZ (nRoot n a) k = nRoot n (powZ a k) := by
  obtain ⟨hrR, hr0, hrpow⟩ := def2_pos hn h1 ha ha0
  have hpow : NEWTON.pow (powZ (nRoot n a) k) n = powZ a k := by
    rw [← th36 hn, th45 hrR hk (nat_isInt hn), XCMPLX_0.mul_comm (rc (int_isReal hk)) (rc (nat_isReal hn)),
      ← th45 hrR (nat_isInt hn) hk, th36 hn, hrpow]
  exact def2_unique hn h1 (powZ_isReal ha hk) (powZ_isReal hrR hk) (th39 hrR hk hr0).1 hpow

-- ============================================================================
-- Rational powers `a #Q p` (Def4, Th47–Th66)
-- ============================================================================

/-- `PREPOWER:def 4` (`Def4`): `a #Q p = (denominator p) -Root (a #Z (numerator p))`. -/
noncomputable def powQ (a p : TarskiSet.{u}) : TarskiSet.{u} :=
  nRoot (RAT_1.denominator p) (powZ a (RAT_1.numerator p))

/-- Registration / Redefinition (`PREPOWER` line 1500): `a #Q p` is real. -/
theorem powQ_isReal (a p : TarskiSet.{u}) : XREAL_0.isReal (powQ a p) :=
  nRoot_isReal (RAT_1.denominator p) (powZ a (RAT_1.numerator p))

/-- Representation-independence of `powQ`: if `a > 0`, `m ∈ INT`, `k ∈ NAT`, `1 ≤ k`, `p = m / k`,
    then `a #Q p = k -Root (a #Z m)`. -/
theorem powQ_eq_nRoot_powZ {a p m k : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hp : RAT_1.isRational p) (hm : INT_1.isInteger m) (hk : ORDINAL1.isNatural k)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (h1k : FUNCT_3.one ≤ᵉ k) (hpmk : p = m /ᶜ k) :
    powQ a p = nRoot k (powZ a m) := by
  have hk0 : k ≠ ∅ := fun h => zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (h ▸ h1k))
  obtain ⟨l, hl_mem, hml, hkl⟩ := RAT_1.th27 hp hm (nat_mem_NAT hk) hk0 hpmk
  have hlN := mem_NAT_nat hl_mem
  have hdenN := mem_NAT_nat (RAT_1.denominator_mem_NAT p)
  have h1den : FUNCT_3.one ≤ᵉ RAT_1.denominator p := RAT_1.th11 hp
  have hl_ne0 : l ≠ ∅ := fun h => hk0 (by rw [hkl, h, mul_zero_r (nat_isReal hdenN)])
  have h1l : FUNCT_3.one ≤ᵉ l := by
    rcases NAT_1.th6 hlN with h0 | ⟨j, hj, rfl⟩
    · exact (hl_ne0 h0).elim
    · rw [XCMPLX_0.add_comm (rc (nat_isReal hj)) (rc one_isReal)]; exact NAT_1.th11 one_isNatural hj
  have hnumI := RAT_1.numerator_isInteger hp
  unfold powQ
  rw [hkl, hml, ← th25 (powZ_isReal ha (INT_1.mul_isInteger hnumI (nat_isInt hlN))) hdenN hlN
    (th39 ha (INT_1.mul_isInteger hnumI (nat_isInt hlN)) ha0).1 h1den h1l,
    ← th45 ha hnumI (nat_isInt hlN), th36 hlN,
    (th19 (powZ_isReal ha hnumI) hlN (th39 ha hnumI ha0).1 h1l).2]

/-- `PREPOWER:47` (`Th47`): `a > 0 ∧ p = 0 → a #Q p = 1`. -/
theorem th47 {a p : TarskiSet.{u}} (_ha : XREAL_0.isReal a) (_ha0 : (∅ : TarskiSet.{u}) <ᵉ a)
    (hp0 : p = ∅) : powQ a p = FUNCT_3.one := by
  rw [hp0]; unfold powQ
  obtain ⟨hd, hn⟩ := RAT_1.th17 zero_isInt
  rw [hd, hn, th34, th21 one_isReal zero_lt_one.1]

/-- `PREPOWER:48` (`Th48`): `a > 0 ∧ p = 1 → a #Q p = a`. -/
theorem th48 {a p : TarskiSet.{u}} (ha : XREAL_0.isReal a) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a)
    (hp1 : p = FUNCT_3.one) : powQ a p = a := by
  rw [hp1]; unfold powQ
  obtain ⟨hd, hn⟩ := RAT_1.th17 one_isInt
  rw [hd, hn, th35 ha, th21 ha ha0.1]

/-- `PREPOWER:49`: `a > 0 → a #Q n = a |^ n` for natural `n`. -/
theorem th49 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) : powQ a n = NEWTON.pow a n := by
  unfold powQ
  obtain ⟨hd, hnum⟩ := RAT_1.th17 (nat_isInt hn)
  rw [hd, hnum, th36 hn, th21 (pow_isReal ha hn) (th6 ha hn ha0).1]

/-- `PREPOWER:50`: `a > 0 ∧ n ≥ 1 → a #Q (n") = n -Root a`. -/
theorem th50 {a n : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hn : ORDINAL1.isNatural n)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (h1 : FUNCT_3.one ≤ᵉ n) :
    powQ a (XCMPLX_0.inv n) = nRoot n a := by
  have hinv_eq : XCMPLX_0.inv n = FUNCT_3.one /ᶜ n := (XCMPLX_1.th215 (rc (nat_isReal hn))).symm
  have hrat : RAT_1.isRational (XCMPLX_0.inv n) := hinv_eq ▸ RAT_1.div_isRational one_isRat (int_isRat (nat_isInt hn))
  rw [powQ_eq_nRoot_powZ ha hrat one_isInt hn ha0 h1 hinv_eq, th35 ha]

/-- `PREPOWER:51`: `1 #Q p = 1`. -/
theorem th51 {p : TarskiSet.{u}} (hp : RAT_1.isRational p) : powQ FUNCT_3.one p = FUNCT_3.one := by
  unfold powQ
  rw [th37 (RAT_1.numerator_isInteger hp), th20 (mem_NAT_nat (RAT_1.denominator_mem_NAT p)) (RAT_1.th11 hp)]

/-- `PREPOWER:52` (`Th52`): `a > 0 → 0 < a #Q p`. -/
theorem th52 {a p : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hp : RAT_1.isRational p)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) : (∅ : TarskiSet.{u}) <ᵉ powQ a p := by
  unfold powQ
  exact (def2_pos (mem_NAT_nat (RAT_1.denominator_mem_NAT p)) (RAT_1.th11 hp)
    (powZ_isReal ha (RAT_1.numerator_isInteger hp)) (th39 ha (RAT_1.numerator_isInteger hp) ha0)).2.1

/-- `PREPOWER:53` (`Th53`): `a > 0 → a #Q (p + q) = (a #Q p) * (a #Q q)`. -/
theorem th53 {a p q : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hp : RAT_1.isRational p) (hq : RAT_1.isRational q) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    powQ a (p +ᶜ q) = powQ a p *ᶜ powQ a q := by
  let dp := RAT_1.denominator p; let np := RAT_1.numerator p
  let dq := RAT_1.denominator q; let nq := RAT_1.numerator q
  have hdpN := mem_NAT_nat (RAT_1.denominator_mem_NAT p); have hdqN := mem_NAT_nat (RAT_1.denominator_mem_NAT q)
  have h1dp := RAT_1.th11 hp; have h1dq := RAT_1.th11 hq
  have hnpI := RAT_1.numerator_isInteger hp; have hnqI := RAT_1.numerator_isInteger hq
  have hdp0 : dp ≠ ∅ := fun h => zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (h ▸ h1dp))
  have hdq0 : dq ≠ ∅ := fun h => zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (h ▸ h1dq))
  have hdpdqN := NAT_1.mul_isNatural hdpN hdqN
  have h1dpdq : FUNCT_3.one ≤ᵉ dp *ᶜ dq := by
    have h := XREAL_1.th66 one_isReal (nat_isReal hdpN) one_isReal (nat_isReal hdqN) zero_lt_one.1 h1dp zero_lt_one.1 h1dq
    rwa [one_mul_r one_isReal] at h
  have hpq_rep : p +ᶜ q = (np *ᶜ dq +ᶜ nq *ᶜ dp) /ᶜ (dp *ᶜ dq) := by
    have h1 := (RAT_1.th15 hp).1; have h2 := (RAT_1.th15 hq).1
    have := XCMPLX_1.th116 (rc (int_isReal hnpI)) (rc (nat_isReal hdpN)) (rc (int_isReal hnqI)) (rc (nat_isReal hdqN)) hdp0 hdq0
    rwa [← h1, ← h2] at this
  have hp_rep : p = (np *ᶜ dq) /ᶜ (dp *ᶜ dq) := RAT_1.th26 hp (nat_isInt hdqN) hdq0
  have hq_rep : q = (nq *ᶜ dp) /ᶜ (dp *ᶜ dq) := by
    rw [XCMPLX_0.mul_comm (rc (nat_isReal hdpN)) (rc (nat_isReal hdqN))]
    exact RAT_1.th26 hq (nat_isInt hdpN) hdp0
  have hm1I := INT_1.mul_isInteger hnpI (nat_isInt hdqN)
  have hm2I := INT_1.mul_isInteger hnqI (nat_isInt hdpN)
  rw [powQ_eq_nRoot_powZ ha (RAT_1.add_isRational hp hq) (INT_1.add_isInteger hm1I hm2I) hdpdqN ha0 h1dpdq hpq_rep,
    powQ_eq_nRoot_powZ ha hp hm1I hdpdqN ha0 h1dpdq hp_rep,
    powQ_eq_nRoot_powZ ha hq hm2I hdpdqN ha0 h1dpdq hq_rep,
    th44 ha hm1I hm2I (Ne.symm ha0.2),
    th22 (powZ_isReal ha hm1I) (powZ_isReal ha hm2I) hdpdqN (th39 ha hm1I ha0).1 (th39 ha hm2I ha0).1 h1dpdq]

/-- `PREPOWER:54` (`Th54`): `a > 0 → a #Q (-p) = 1 / (a #Q p)`. -/
theorem th54 {a p : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hp : RAT_1.isRational p)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) : powQ a (-ᶜ p) = FUNCT_3.one /ᶜ powQ a p := by
  have hdpN := mem_NAT_nat (RAT_1.denominator_mem_NAT p)
  have h1dp := RAT_1.th11 hp
  have hnpI := RAT_1.numerator_isInteger hp
  have hneg_rep : -ᶜ p = (-ᶜ RAT_1.numerator p) /ᶜ RAT_1.denominator p := by
    have h1 := (RAT_1.th15 hp).1
    have h2 := XCMPLX_1.th187 (rc (int_isReal hnpI)) (rc (nat_isReal hdpN))
    rwa [← h1] at h2
  rw [powQ_eq_nRoot_powZ ha (RAT_1.neg_isRational hp) (INT_1.neg_isInteger hnpI) hdpN ha0 h1dp hneg_rep,
    th41 ha hnpI, th23 (powZ_isReal ha hnpI) hdpN (th39 ha hnpI ha0) h1dp]; rfl

/-- `PREPOWER:55` (`Th55`): `a > 0 → a #Q (p - q) = (a #Q p) / (a #Q q)`. -/
theorem th55 {a p q : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hp : RAT_1.isRational p) (hq : RAT_1.isRational q) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    powQ a (p -ᶜ q) = powQ a p /ᶜ powQ a q := by
  rw [XCMPLX_0.def8, th53 ha hp (RAT_1.neg_isRational hq) ha0, th54 ha hq ha0,
    XCMPLX_1.th215 (rc (powQ_isReal a q)), ← XCMPLX_0.def9]

/-- `PREPOWER:56`: `a > 0 ∧ b > 0 → (a * b) #Q p = (a #Q p) * (b #Q p)`. -/
theorem th56 {a b p : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hp : RAT_1.isRational p) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) :
    powQ (a *ᶜ b) p = powQ a p *ᶜ powQ b p := by
  unfold powQ
  have hnpI := RAT_1.numerator_isInteger hp
  rw [th40 ha hb hnpI,
    th22 (powZ_isReal ha hnpI) (powZ_isReal hb hnpI) (mem_NAT_nat (RAT_1.denominator_mem_NAT p))
      (th39 ha hnpI ha0).1 (th39 hb hnpI hb0).1 (RAT_1.th11 hp)]

/-- `PREPOWER:57`: `a > 0 → (1 / a) #Q p = 1 / (a #Q p)`. -/
theorem th57 {a p : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hp : RAT_1.isRational p)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) : powQ (FUNCT_3.one /ᶜ a) p = FUNCT_3.one /ᶜ powQ a p := by
  unfold powQ
  have hnpI := RAT_1.numerator_isInteger hp
  rw [th42 ha hnpI, th23 (powZ_isReal ha hnpI) (mem_NAT_nat (RAT_1.denominator_mem_NAT p)) (th39 ha hnpI ha0) (RAT_1.th11 hp)]

/-- `PREPOWER:58`: `a > 0 ∧ b > 0 → (a / b) #Q p = (a #Q p) / (b #Q p)`. -/
theorem th58 {a b p : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hp : RAT_1.isRational p) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) :
    powQ (a /ᶜ b) p = powQ a p /ᶜ powQ b p := by
  have hab : a /ᶜ b = a *ᶜ (FUNCT_3.one /ᶜ b) := by rw [XCMPLX_1.th215 (rc hb)]; exact XCMPLX_0.def9 a b
  rw [hab, th56 ha (XREAL_0.div_isReal one_isReal hb) hp ha0 (XREAL_1.th139 one_isReal hb zero_lt_one hb0),
    th57 hb hp hb0, XCMPLX_1.th215 (rc (powQ_isReal b p)), ← XCMPLX_0.def9]

/-- `PREPOWER:59` (`Th59`): `a > 0 → (a #Q p) #Q q = a #Q (p * q)`. -/
theorem th59 {a p q : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hp : RAT_1.isRational p) (hq : RAT_1.isRational q) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    powQ (powQ a p) q = powQ a (p *ᶜ q) := by
  let dp := RAT_1.denominator p; let np := RAT_1.numerator p
  let dq := RAT_1.denominator q; let nq := RAT_1.numerator q
  have hdpN := mem_NAT_nat (RAT_1.denominator_mem_NAT p); have hdqN := mem_NAT_nat (RAT_1.denominator_mem_NAT q)
  have h1dp := RAT_1.th11 hp; have h1dq := RAT_1.th11 hq
  have hnpI := RAT_1.numerator_isInteger hp; have hnqI := RAT_1.numerator_isInteger hq
  have hdpdqN := NAT_1.mul_isNatural hdpN hdqN
  have h1dpdq : FUNCT_3.one ≤ᵉ dp *ᶜ dq := by
    have h := XREAL_1.th66 one_isReal (nat_isReal hdpN) one_isReal (nat_isReal hdqN) zero_lt_one.1 h1dp zero_lt_one.1 h1dq
    rwa [one_mul_r one_isReal] at h
  have hpq_rep : p *ᶜ q = (np *ᶜ nq) /ᶜ (dp *ᶜ dq) := by
    have h1 := (RAT_1.th15 hp).1; have h2 := (RAT_1.th15 hq).1
    have h3 := XCMPLX_1.th76 (rc (int_isReal hnpI)) (rc (nat_isReal hdpN)) (rc (int_isReal hnqI)) (rc (nat_isReal hdqN))
    rwa [← h1, ← h2] at h3
  rw [powQ_eq_nRoot_powZ ha (RAT_1.mul_isRational hp hq) (INT_1.mul_isInteger hnpI hnqI) hdpdqN ha0 h1dpdq hpq_rep]
  unfold powQ
  rw [th46 (powZ_isReal ha hnpI) hdpN hnqI (th39 ha hnpI ha0) h1dp, th45 ha hnpI hnqI,
    th25 (powZ_isReal ha (INT_1.mul_isInteger hnpI hnqI)) hdqN hdpN (th39 ha (INT_1.mul_isInteger hnpI hnqI) ha0).1 h1dq h1dp,
    XCMPLX_0.mul_comm (rc (nat_isReal hdqN)) (rc (nat_isReal hdpN))]

/-- `PREPOWER:60` (`Th60`): `a ≥ 1 ∧ p ≥ 0 → a #Q p ≥ 1`. -/
theorem th60 {a p : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hp : RAT_1.isRational p)
    (ha1 : FUNCT_3.one ≤ᵉ a) (hp0 : (∅ : TarskiSet.{u}) ≤ᵉ p) :
    FUNCT_3.one ≤ᵉ powQ a p := by
  have hdpN := mem_NAT_nat (RAT_1.denominator_mem_NAT p); have h1dp := RAT_1.th11 hp
  have hnpI := RAT_1.numerator_isInteger hp
  have hnp0 : (∅ : TarskiSet.{u}) ≤ᵉ RAT_1.numerator p := by
    have h1 := (RAT_1.th15 hp).1
    have hdp0 : (∅ : TarskiSet.{u}) <ᵉ RAT_1.denominator p := lt_of_lt_of_le_r zero_isReal one_isReal (nat_isReal hdpN) zero_lt_one h1dp
    have h := XREAL_1.th64 zero_isReal (rat_isReal hp) (nat_isReal hdpN) hp0 hdp0.1
    rw [zero_mul_r (nat_isReal hdpN)] at h
    have hmul : p *ᶜ RAT_1.denominator p = RAT_1.numerator p := by
      have hm := congrArg (fun t => t *ᶜ RAT_1.denominator p) h1
      rwa [XCMPLX_1.th87 (rc (int_isReal hnpI)) (rc (nat_isReal hdpN)) (Ne.symm hdp0.2)] at hm
    rwa [hmul] at h
  have hnpN := mem_NAT_nat (INT_1.th3 hnpI hnp0)
  unfold powQ; rw [th36 hnpN]
  exact (th29 (pow_isReal ha hnpN) hdpN (th11 ha hnpN ha1) h1dp).1

/-- `PREPOWER:61`: `a ≥ 1 ∧ p ≤ 0 → a #Q p ≤ 1`. -/
theorem th61 {a p : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hp : RAT_1.isRational p)
    (ha1 : FUNCT_3.one ≤ᵉ a) (hp0 : p ≤ᵉ ∅) :
    powQ a p ≤ᵉ FUNCT_3.one := by
  have ha0 := lt_of_lt_of_le_r zero_isReal one_isReal ha zero_lt_one ha1
  have hnp0 : (∅ : TarskiSet.{u}) ≤ᵉ -ᶜ p := by
    have h := (XREAL_1.th24 (rat_isReal hp) zero_isReal).mp hp0; rwa [neg_zero_c] at h
  have hge1 := th60 ha (RAT_1.neg_isRational hp) ha1 hnp0
  rw [th54 ha hp ha0] at hge1
  have hmul := XREAL_1.th64 one_isReal (XREAL_0.div_isReal one_isReal (powQ_isReal a p)) (powQ_isReal a p) hge1 (th52 ha hp ha0).1
  rwa [one_mul_r (powQ_isReal a p), XCMPLX_1.th87 (rc one_isReal) (rc (powQ_isReal a p)) (Ne.symm (th52 ha hp ha0).2)] at hmul

/-- `PREPOWER:62` (`Th62`): `a > 1 ∧ p > 0 → a #Q p > 1`. -/
theorem th62 {a p : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hp : RAT_1.isRational p)
    (ha1 : FUNCT_3.one <ᵉ a) (hp0 : (∅ : TarskiSet.{u}) <ᵉ p) :
    FUNCT_3.one <ᵉ powQ a p := by
  have hdpN := mem_NAT_nat (RAT_1.denominator_mem_NAT p); have h1dp := RAT_1.th11 hp
  have hnpI := RAT_1.numerator_isInteger hp
  have hdp0 : (∅ : TarskiSet.{u}) <ᵉ RAT_1.denominator p := lt_of_lt_of_le_r zero_isReal one_isReal (nat_isReal hdpN) zero_lt_one h1dp
  have hnp_pos : (∅ : TarskiSet.{u}) <ᵉ RAT_1.numerator p := by
    have h1 := (RAT_1.th15 hp).1
    have h := XREAL_1.th68 zero_isReal (rat_isReal hp) (nat_isReal hdpN) hdp0 hp0
    rw [zero_mul_r (nat_isReal hdpN)] at h
    have hmul : p *ᶜ RAT_1.denominator p = RAT_1.numerator p := by
      have hm := congrArg (fun t => t *ᶜ RAT_1.denominator p) h1
      rwa [XCMPLX_1.th87 (rc (int_isReal hnpI)) (rc (nat_isReal hdpN)) (Ne.symm hdp0.2)] at hm
    rwa [hmul] at h
  have hnpN := mem_NAT_nat (INT_1.th3 hnpI hnp_pos.1)
  have h1np : FUNCT_3.one ≤ᵉ RAT_1.numerator p := by
    rcases NAT_1.th6 hnpN with h0 | ⟨j, hj, hj_eq⟩
    · exact (hnp_pos.2 h0.symm).elim
    · rw [hj_eq, XCMPLX_0.add_comm (rc (nat_isReal hj)) (rc one_isReal)]; exact NAT_1.th11 one_isNatural hj
  have hpow1 : FUNCT_3.one <ᵉ NEWTON.pow a (RAT_1.numerator p) := by
    have h := th10 one_isReal ha hnpN zero_lt_one.1 ha1 h1np; rwa [NEWTON.th10 hnpN] at h
  unfold powQ; rw [th36 hnpN, ← th20 hdpN h1dp]
  exact th28 one_isReal (pow_isReal ha hnpN) hdpN zero_lt_one.1 hpow1 h1dp

/-- `PREPOWER:63` (`Th63`): `a ≥ 1 ∧ p ≥ q → a #Q p ≥ a #Q q`. -/
theorem th63 {a p q : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hp : RAT_1.isRational p) (hq : RAT_1.isRational q)
    (ha1 : FUNCT_3.one ≤ᵉ a) (hqp : q ≤ᵉ p) : powQ a q ≤ᵉ powQ a p := by
  have ha0 := lt_of_lt_of_le_r zero_isReal one_isReal ha zero_lt_one ha1
  have hge1 := th60 ha (RAT_1.sub_isRational hp hq) ha1 (XREAL_1.th48 (rat_isReal hq) (rat_isReal hp) hqp)
  rw [th55 ha hp hq ha0] at hge1
  have hmul := XREAL_1.th64 one_isReal (XREAL_0.div_isReal (powQ_isReal a p) (powQ_isReal a q)) (powQ_isReal a q) hge1 (th52 ha hq ha0).1
  rwa [one_mul_r (powQ_isReal a q), XCMPLX_1.th87 (rc (powQ_isReal a p)) (rc (powQ_isReal a q)) (Ne.symm (th52 ha hq ha0).2)] at hmul

/-- `PREPOWER:64` (`Th64`): `a > 1 ∧ p > q → a #Q p > a #Q q`. -/
theorem th64 {a p q : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hp : RAT_1.isRational p) (hq : RAT_1.isRational q)
    (ha1 : FUNCT_3.one <ᵉ a) (hqp : q <ᵉ p) : powQ a q <ᵉ powQ a p := by
  have ha0 := lt_trans_r zero_isReal one_isReal ha zero_lt_one ha1
  have hgt1 := th62 ha (RAT_1.sub_isRational hp hq) ha1 (XREAL_1.th50 (rat_isReal hq) (rat_isReal hp) hqp)
  rw [th55 ha hp hq ha0] at hgt1
  have hmul := XREAL_1.th68 one_isReal (XREAL_0.div_isReal (powQ_isReal a p) (powQ_isReal a q)) (powQ_isReal a q) (th52 ha hq ha0) hgt1
  rwa [one_mul_r (powQ_isReal a q), XCMPLX_1.th87 (rc (powQ_isReal a p)) (rc (powQ_isReal a q)) (Ne.symm (th52 ha hq ha0).2)] at hmul

/-- `PREPOWER:65`: `0 < a ∧ a ≤ 1 ∧ p ≥ q → a #Q p ≤ a #Q q`. -/
theorem th65 {a p q : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hp : RAT_1.isRational p) (hq : RAT_1.isRational q)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (ha1 : a ≤ᵉ FUNCT_3.one) (hqp : q ≤ᵉ p) :
    powQ a p ≤ᵉ powQ a q := by
  let b := FUNCT_3.one /ᶜ a
  have hbR := XREAL_0.div_isReal one_isReal ha
  have hb1 : FUNCT_3.one ≤ᵉ b := by
    have h := XREAL_1.th72 one_isReal ha ha ha0.1 ha1; rwa [XCMPLX_1.th60 (rc ha) (Ne.symm ha0.2)] at h
  have hle := th63 hbR hp hq hb1 hqp
  rw [th57 ha hp ha0, th57 ha hq ha0] at hle
  have h1 := XREAL_1.th64 (XREAL_0.div_isReal one_isReal (powQ_isReal a q)) (XREAL_0.div_isReal one_isReal (powQ_isReal a p)) (powQ_isReal a p) hle (th52 ha hp ha0).1
  rw [XCMPLX_1.th87 (rc one_isReal) (rc (powQ_isReal a p)) (Ne.symm (th52 ha hp ha0).2)] at h1
  have h2 := XREAL_1.th64 (XREAL_0.mul_isReal (XREAL_0.div_isReal one_isReal (powQ_isReal a q)) (powQ_isReal a p)) one_isReal (powQ_isReal a q) h1 (th52 ha hq ha0).1
  rw [one_mul_r (powQ_isReal a q), XCMPLX_0.mul_comm (rc (XREAL_0.div_isReal one_isReal (powQ_isReal a q))) (rc (powQ_isReal a p)),
    ← XCMPLX_1.th4 (rc (powQ_isReal a p)) (rc (XREAL_0.div_isReal one_isReal (powQ_isReal a q))) (rc (powQ_isReal a q)),
    XCMPLX_1.th87 (rc one_isReal) (rc (powQ_isReal a q)) (Ne.symm (th52 ha hq ha0).2), mul_one_r (powQ_isReal a p)] at h2
  exact h2

/-- `PREPOWER:66`: `0 < a ∧ a < 1 ∧ p > q → a #Q p < a #Q q`. -/
theorem th66 {a p q : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hp : RAT_1.isRational p) (hq : RAT_1.isRational q)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (ha1 : a <ᵉ FUNCT_3.one) (hqp : q <ᵉ p) :
    powQ a p <ᵉ powQ a q := by
  let b := FUNCT_3.one /ᶜ a
  have hbR := XREAL_0.div_isReal one_isReal ha
  have hb1 : FUNCT_3.one <ᵉ b := by
    have h := XREAL_1.th74 ha one_isReal ha ha0 ha1; rwa [XCMPLX_1.th60 (rc ha) (Ne.symm ha0.2)] at h
  have hlt := th64 hbR hp hq hb1 hqp
  rw [th57 ha hp ha0, th57 ha hq ha0] at hlt
  have h1 := XREAL_1.th68 (XREAL_0.div_isReal one_isReal (powQ_isReal a q)) (XREAL_0.div_isReal one_isReal (powQ_isReal a p)) (powQ_isReal a p) (th52 ha hp ha0) hlt
  rw [XCMPLX_1.th87 (rc one_isReal) (rc (powQ_isReal a p)) (Ne.symm (th52 ha hp ha0).2)] at h1
  have h2 := XREAL_1.th68 (XREAL_0.mul_isReal (XREAL_0.div_isReal one_isReal (powQ_isReal a q)) (powQ_isReal a p)) one_isReal (powQ_isReal a q) (th52 ha hq ha0) h1
  rw [one_mul_r (powQ_isReal a q), XCMPLX_0.mul_comm (rc (XREAL_0.div_isReal one_isReal (powQ_isReal a q))) (rc (powQ_isReal a p)),
    ← XCMPLX_1.th4 (rc (powQ_isReal a p)) (rc (XREAL_0.div_isReal one_isReal (powQ_isReal a q))) (rc (powQ_isReal a q)),
    XCMPLX_1.th87 (rc one_isReal) (rc (powQ_isReal a q)) (Ne.symm (th52 ha hq ha0).2), mul_one_r (powQ_isReal a p)] at h2
  exact h2

-- ============================================================================
-- Rational sequences (canceled Def5, mode `Rational_Sequence`, Th67–Th68)
-- ============================================================================

-- PREPOWER:def 5 is canceled;

/-- Mode `Rational_Sequence` (`PREPOWER` line 2097): a real sequence with `rng s ⊆ RAT`. -/
def isRationalSequence (s : TarskiSet.{u}) : Prop :=
  SEQ_1.isRealSequence s ∧ RELAT_1.rng s ⊆ NUMBERS.RAT

/-- Helper: every term of a rational sequence is rational. -/
theorem ratSeq_apply_isRat {s n : TarskiSet.{u}} (hs : isRationalSequence s)
    (hn : n ∈ NUMBERS.NAT) : RAT_1.isRational (FUNCT_1.apply s n) :=
  hs.2 (FUNCT_1.apply s n) ((FUNCT_1.def3 hs.1.1.1.2).mpr ⟨n, (seq_dom hs.1).symm ▸ hn, rfl⟩)

/-- Registration (`PREPOWER` line 2104): existence of a rational sequence. -/
theorem exists_rational_sequence : ∃ s : TarskiSet.{u}, isRationalSequence s := by
  obtain ⟨s, hs, happ, _, _⟩ := constRealSeq zero_isReal
  refine ⟨s, hs, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hs.1.1.2).mp hy
  rw [happ x ((seq_dom hs) ▸ hx)]; exact zero_isRat

/-- `PREPOWER:67` (`Th67`): for every real `a`, there exists a convergent rational sequence
    `s` with `lim s = a` and `∀ n, s.n ≤ a`. -/
theorem th67 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    ∃ s, isRationalSequence s ∧ COMSEQ_2.isConvergent s ∧ SEQ_2.lim s = a ∧
      ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s n ≤ᵉ a := by
  let F : TarskiSet.{u} → TarskiSet.{u} := fun n => INT_1.floor (a *ᶜ (n +ᶜ FUNCT_3.one)) /ᶜ (n +ᶜ FUNCT_3.one)
  have hF_rat : ∀ n, n ∈ NUMBERS.NAT → RAT_1.isRational (F n) := fun n hn =>
    RAT_1.div_isRational (int_isRat (INT_1.floor_isInteger _)) (int_isRat (nat_isInt (NAT_1.add_isNatural (mem_NAT_nat hn) one_isNatural)))
  obtain ⟨s, hs, happ⟩ := mkRealSeq (F := F) (fun n hn => rat_isReal (hF_rat n hn))
  have hrs : isRationalSequence s := ⟨hs, fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hs.1.1.2).mp hy
    rw [happ x ((seq_dom hs) ▸ hx)]; exact hF_rat x ((seq_dom hs) ▸ hx)⟩
  have hle : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s n ≤ᵉ a := fun n hn => by
    have hn1N := NAT_1.add_isNatural (mem_NAT_nat hn) one_isNatural
    have hn1R := nat_isReal hn1N
    have hn1_pos : (∅ : TarskiSet.{u}) <ᵉ n +ᶜ FUNCT_3.one :=
      lt_of_lt_of_le_r zero_isReal one_isReal hn1R zero_lt_one (by rw [XCMPLX_0.add_comm (rc (nat_isReal (mem_NAT_nat hn))) (rc one_isReal)]; exact NAT_1.th11 one_isNatural (mem_NAT_nat hn))
    rw [happ n hn]
    have hf := (INT_1.def6_spec (XREAL_0.mul_isReal ha hn1R)).1
    have hdiv := XREAL_1.th72 (XREAL_0.mul_isReal ha hn1R) (int_isReal (INT_1.floor_isInteger _)) hn1R hn1_pos.1 hf
    rwa [← XCMPLX_1.th89 (rc ha) (rc hn1R) (Ne.symm hn1_pos.2)] at hdiv
  have hconv_a : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ N, ORDINAL1.isNatural N ∧ ∀ m, ORDINAL1.isNatural m → N ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply s m -ᶜ a) <ᵉ p := by
    intro p hp hp0
    obtain ⟨N, hN, hNgt⟩ := SEQ_4.th3 (XREAL_0.div_isReal one_isReal hp)
    refine ⟨N, hN, fun m hm hNm => ?_⟩
    have hm_in := nat_mem_NAT hm
    have hm1N := NAT_1.add_isNatural hm one_isNatural
    have hm1R := nat_isReal hm1N
    have hm1_pos : (∅ : TarskiSet.{u}) <ᵉ m +ᶜ FUNCT_3.one :=
      lt_of_lt_of_le_r zero_isReal one_isReal hm1R zero_lt_one (by rw [XCMPLX_0.add_comm (rc (nat_isReal hm)) (rc one_isReal)]; exact NAT_1.th11 one_isNatural hm)
    have hsub_le : FUNCT_1.apply s m -ᶜ a ≤ᵉ ∅ := XREAL_1.th47 (realSeq_apply_isReal hs hm_in) ha (hle m hm_in)
    rw [COMPLEX1.th70 (XREAL_0.sub_isReal (realSeq_apply_isReal hs hm_in) ha) hsub_le,
      XCMPLX_1.th142 (rc (realSeq_apply_isReal hs hm_in)) (rc ha)]
    -- a - s.m < 1 / (m + 1) < p
    have hf2 := (INT_1.def6_spec (XREAL_0.mul_isReal ha hm1R)).2
    have hdiv2 := XREAL_1.th74 (XREAL_0.sub_isReal (XREAL_0.mul_isReal ha hm1R) one_isReal) (int_isReal (INT_1.floor_isInteger _)) hm1R hm1_pos hf2
    rw [← XCMPLX_1.th120 (rc (XREAL_0.mul_isReal ha hm1R)) (rc one_isReal) (rc hm1R),
      ← XCMPLX_1.th89 (rc ha) (rc hm1R) (Ne.symm hm1_pos.2)] at hdiv2
    have hdiv2 : a -ᶜ FUNCT_3.one /ᶜ (m +ᶜ FUNCT_3.one) <ᵉ FUNCT_1.apply s m := by
      rw [happ m hm_in]; exact hdiv2
    have hdiff_lt : a -ᶜ FUNCT_1.apply s m <ᵉ FUNCT_3.one /ᶜ (m +ᶜ FUNCT_3.one) := by
      have h1 := XREAL_1.th8 (XREAL_0.sub_isReal ha (XREAL_0.div_isReal one_isReal hm1R)) (realSeq_apply_isReal hs hm_in)
        (XREAL_0.div_isReal one_isReal hm1R) (XREAL_0.div_isReal one_isReal hm1R) hdiv2 (XXREAL_0.le_refl (re (XREAL_0.div_isReal one_isReal hm1R)))
      rw [sub_add_c ha (XREAL_0.div_isReal one_isReal hm1R)] at h1
      have h2 := XREAL_1.th14 ha (XREAL_0.add_isReal (realSeq_apply_isReal hs hm_in) (XREAL_0.div_isReal one_isReal hm1R))
        (realSeq_apply_isReal hs hm_in) (realSeq_apply_isReal hs hm_in) h1 (XXREAL_0.le_refl (re (realSeq_apply_isReal hs hm_in)))
      rwa [add_sub_left_c (realSeq_apply_isReal hs hm_in) (XREAL_0.div_isReal one_isReal hm1R)] at h2
    have h1p_lt_m1 : FUNCT_3.one /ᶜ p <ᵉ m +ᶜ FUNCT_3.one :=
      lt_of_lt_of_le_r (XREAL_0.div_isReal one_isReal hp) (nat_isReal hN) hm1R hNgt
        (le_trans_r (nat_isReal hN) (nat_isReal hm) hm1R hNm (NAT_1.th11 hm one_isNatural))
    have h1m1_lt_p : FUNCT_3.one /ᶜ (m +ᶜ FUNCT_3.one) <ᵉ p := by
      have h1 := XREAL_1.th68 (XREAL_0.div_isReal one_isReal hp) hm1R hp hp0 h1p_lt_m1
      rw [XCMPLX_1.th87 (rc one_isReal) (rc hp) (Ne.symm hp0.2)] at h1
      have h2 := XREAL_1.th74 one_isReal (XREAL_0.mul_isReal hm1R hp) hm1R hm1_pos h1
      rwa [XCMPLX_0.mul_comm (rc hm1R) (rc hp), ← XCMPLX_1.th89 (rc hp) (rc hm1R) (Ne.symm hm1_pos.2)] at h2
    exact lt_trans_r (XREAL_0.sub_isReal ha (realSeq_apply_isReal hs hm_in)) (XREAL_0.div_isReal one_isReal hm1R) hp hdiff_lt h1m1_lt_p
  have hconv : COMSEQ_2.isConvergent s := (SEQ_2.def6 hs).mpr ⟨a, ha, hconv_a⟩
  exact ⟨s, hrs, hconv, ((SEQ_2.def7 hs hconv ha).mpr hconv_a).symm, hle⟩

/-- `PREPOWER:68` (`Th68`): for every real `a`, there exists a convergent rational sequence
    `s` with `lim s = a` and `∀ n, a ≤ s.n`. -/
theorem th68 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    ∃ s, isRationalSequence s ∧ COMSEQ_2.isConvergent s ∧ SEQ_2.lim s = a ∧
      ∀ n, n ∈ NUMBERS.NAT → a ≤ᵉ FUNCT_1.apply s n := by
  obtain ⟨s0, hs0, hc0, hl0, hle0⟩ := th67 (XREAL_0.neg_isReal ha)
  obtain ⟨s, hs, happ⟩ := mkRealSeq (F := fun n => -ᶜ FUNCT_1.apply s0 n)
    (fun n hn => XREAL_0.neg_isReal (realSeq_apply_isReal hs0.1 hn))
  have hrs : isRationalSequence s := ⟨hs, fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hs.1.1.2).mp hy
    rw [happ x ((seq_dom hs) ▸ hx)]; exact RAT_1.neg_isRational (ratSeq_apply_isRat hs0 ((seq_dom hs) ▸ hx))⟩
  have hconv_a : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ N, ORDINAL1.isNatural N ∧ ∀ m, ORDINAL1.isNatural m → N ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply s m -ᶜ a) <ᵉ p := by
    intro p hp hp0
    obtain ⟨N, hN, hNm⟩ := (SEQ_2.def7 hs0.1 hc0 (XREAL_0.neg_isReal ha)).mp hl0.symm p hp hp0
    refine ⟨N, mem_NAT_nat hN, fun m hm hle => ?_⟩
    have hm_in := nat_mem_NAT hm
    rw [happ m hm_in]
    have heq : (-ᶜ FUNCT_1.apply s0 m) -ᶜ a = -ᶜ (FUNCT_1.apply s0 m -ᶜ (-ᶜ a)) := by
      rw [XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_0.neg_involutive (rc ha),
        XCMPLX_1.th160 (rc (realSeq_apply_isReal hs0.1 hm_in)) (rc ha), XCMPLX_0.def8,
        XCMPLX_0.add_comm (rc (XREAL_0.neg_isReal (realSeq_apply_isReal hs0.1 hm_in))) (rc (XREAL_0.neg_isReal ha))]
    rw [heq, COMPLEX1.th52 (rc (XREAL_0.sub_isReal (realSeq_apply_isReal hs0.1 hm_in) (XREAL_0.neg_isReal ha)))]
    exact hNm m hm_in hle
  have hconv : COMSEQ_2.isConvergent s := (SEQ_2.def6 hs).mpr ⟨a, ha, hconv_a⟩
  have hlim : SEQ_2.lim s = a := ((SEQ_2.def7 hs hconv ha).mpr hconv_a).symm
  have hge : ∀ n, n ∈ NUMBERS.NAT → a ≤ᵉ FUNCT_1.apply s n := fun n hn => by
    rw [happ n hn]
    have h := (XREAL_1.th24 (realSeq_apply_isReal hs0.1 hn) (XREAL_0.neg_isReal ha)).mp (hle0 n hn)
    rwa [XCMPLX_0.neg_involutive (rc ha)] at h
  exact ⟨s, hrs, hconv, hlim, hge⟩


-- ============================================================================
-- Rational-exponent sequence `a #Q s` and real powers `a #R b` (Def6–Def7, Th69–Th91)
-- ============================================================================

/-- `PREPOWER:def 6` (`Def6`): `a #Q s`, the real sequence `n ↦ a #Q (s.n)`. -/
noncomputable def powQSeq (a s : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (mkRealSeq (F := fun n => powQ a (FUNCT_1.apply s n)) (fun n _ => powQ_isReal a (FUNCT_1.apply s n)))

/-- Specification of `powQSeq a s` (`PREPOWER:def 6`). -/
theorem def6 (a s : TarskiSet.{u}) :
    SEQ_1.isRealSequence (powQSeq a s) ∧
    ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply (powQSeq a s) n = powQ a (FUNCT_1.apply s n) :=
  Classical.choose_spec (mkRealSeq (F := fun n => powQ a (FUNCT_1.apply s n)) (fun n _ => powQ_isReal a (FUNCT_1.apply s n)))

/-- Helper: for `a ≥ 1` and `p > 0`, there is `K ≥ 1` (`K ∈ NAT`) with `K -Root a - 1 < p`. -/
private theorem exists_nRoot_sub_one_lt {a p : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (ha1 : FUNCT_3.one ≤ᵉ a) (hp : XREAL_0.isReal p) (hp0 : (∅ : TarskiSet.{u}) <ᵉ p) :
    ∃ K, ORDINAL1.isNatural K ∧ FUNCT_3.one ≤ᵉ K ∧ nRoot K a -ᶜ FUNCT_3.one <ᵉ p := by
  have ha0 := lt_of_lt_of_le_r zero_isReal one_isReal ha zero_lt_one ha1
  obtain ⟨s, hs, happ⟩ := mkRealSeq (F := fun n => nRoot n a) (fun n _ => nRoot_isReal n a)
  obtain ⟨hc, hl⟩ := th33 hs ha ha0 (fun n hn _ => happ n (nat_mem_NAT hn))
  obtain ⟨N, hN, hNm⟩ := (SEQ_2.def7 hs hc one_isReal).mp hl.symm p hp hp0
  let K := N +ᶜ FUNCT_3.one
  have hKN := NAT_1.add_isNatural (mem_NAT_nat hN) one_isNatural
  have h1K : FUNCT_3.one ≤ᵉ K := by
    show FUNCT_3.one ≤ᵉ N +ᶜ FUNCT_3.one
    rw [XCMPLX_0.add_comm (rc (nat_isReal (mem_NAT_nat hN))) (rc one_isReal)]
    exact NAT_1.th11 one_isNatural (mem_NAT_nat hN)
  have hNK : N ≤ᵉ K := NAT_1.th11 (mem_NAT_nat hN) one_isNatural
  have hlt := hNm K (nat_mem_NAT hKN) hNK
  rw [happ K (nat_mem_NAT hKN), COMPLEX1.th43 (XREAL_0.sub_isReal (nRoot_isReal K a) one_isReal)
    (XREAL_1.th48 one_isReal (nRoot_isReal K a) (th29 ha hKN ha1 h1K).1)] at hlt
  exact ⟨K, hKN, h1K, hlt⟩

/-- Helper: if `a > 0` and `s` is a rational sequence converging to `0`, then `a #Q s → 1`. -/
private theorem powQSeq_tendsto_zero {a s : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hs : isRationalSequence s)
    (hc : COMSEQ_2.isConvergent s) (hl : SEQ_2.lim s = ∅) :
    COMSEQ_2.isConvergent (powQSeq a s) ∧ SEQ_2.lim (powQSeq a s) = FUNCT_3.one := by
  have hge1 : ∀ b, XREAL_0.isReal b → FUNCT_3.one ≤ᵉ b →
      COMSEQ_2.isConvergent (powQSeq b s) ∧ SEQ_2.lim (powQSeq b s) = FUNCT_3.one := by
    intro b hb hb1
    have hb0 := lt_of_lt_of_le_r zero_isReal one_isReal hb zero_lt_one hb1
    obtain ⟨hps, hps_app⟩ := def6 b s
    have hconv1 : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
        ∃ N, ORDINAL1.isNatural N ∧ ∀ m, ORDINAL1.isNatural m → N ≤ᵉ m →
          COMPLEX1.cabs (FUNCT_1.apply (powQSeq b s) m -ᶜ FUNCT_3.one) <ᵉ p := by
      intro p hp hp0
      obtain ⟨K, hKN, h1K, hKlt⟩ := exists_nRoot_sub_one_lt hb hb1 hp hp0
      have hKR := nat_isReal hKN
      have hK0 : (∅ : TarskiSet.{u}) <ᵉ K := lt_of_lt_of_le_r zero_isReal one_isReal hKR zero_lt_one h1K
      have h1K_pos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one /ᶜ K := XREAL_1.th139 one_isReal hKR zero_lt_one hK0
      obtain ⟨N, hN, hNm⟩ := (SEQ_2.def7 hs.1 hc zero_isReal).mp hl.symm (FUNCT_3.one /ᶜ K) (XREAL_0.div_isReal one_isReal hKR) h1K_pos
      refine ⟨N, mem_NAT_nat hN, fun m hm hle => ?_⟩
      have hm_in := nat_mem_NAT hm
      have hsmR := realSeq_apply_isReal hs.1 hm_in
      have hsmQ := ratSeq_apply_isRat hs hm_in
      have hcab := hNm m hm_in hle
      rw [XCMPLX_0.def8, neg_zero_c, add_zero_r hsmR] at hcab
      have hinv_eq : FUNCT_3.one /ᶜ K = XCMPLX_0.inv K := XCMPLX_1.th215 (rc hKR)
      have hinvQ : RAT_1.isRational (XCMPLX_0.inv K) := hinv_eq ▸ RAT_1.div_isRational one_isRat (int_isRat (nat_isInt hKN))
      have hsm_le : FUNCT_1.apply s m ≤ᵉ XCMPLX_0.inv K := by
        rw [← hinv_eq]; exact le_trans_r hsmR (COMPLEX1.cabs_isReal (FUNCT_1.apply s m)) (XREAL_0.div_isReal one_isReal hKR) (ABSVALUE.th4 hsmR).2 hcab.1
      have hnsm_le : (-ᶜ XCMPLX_0.inv K) ≤ᵉ FUNCT_1.apply s m := by
        have h1 : (-ᶜ FUNCT_1.apply s m) ≤ᵉ FUNCT_3.one /ᶜ K := by
          have h := (ABSVALUE.th4 (XREAL_0.neg_isReal hsmR)).2
          rw [COMPLEX1.th52 (rc hsmR)] at h
          exact le_trans_r (XREAL_0.neg_isReal hsmR) (COMPLEX1.cabs_isReal (FUNCT_1.apply s m)) (XREAL_0.div_isReal one_isReal hKR) h hcab.1
        have h2 := (XREAL_1.th24 (XREAL_0.neg_isReal hsmR) (XREAL_0.div_isReal one_isReal hKR)).mp h1
        rwa [XCMPLX_0.neg_involutive (rc hsmR), hinv_eq] at h2
      rw [hps_app m hm_in]
      have hup : powQ b (FUNCT_1.apply s m) ≤ᵉ nRoot K b := by
        rw [← th50 hb hKN hb0 h1K]; exact th63 hb hinvQ hsmQ hb1 hsm_le
      have hlo : FUNCT_3.one /ᶜ nRoot K b ≤ᵉ powQ b (FUNCT_1.apply s m) := by
        rw [← th50 hb hKN hb0 h1K, ← th54 hb hinvQ hb0]; exact th63 hb hsmQ (RAT_1.neg_isRational hinvQ) hb1 hnsm_le
      have hr_ge1 := (th29 hb hKN hb1 h1K).1
      have hr0 := (def2_pos hKN h1K hb hb0).2.1
      have hlo2 : FUNCT_3.one -ᶜ nRoot K b ≤ᵉ FUNCT_3.one /ᶜ nRoot K b -ᶜ FUNCT_3.one := by
        -- 1 - r ≤ 1/r - 1 ↔ (1 - 1/r) ≤ r - 1 ↔ (r - 1)/r ≤ r - 1, true since r ≥ 1!
        have h1 : FUNCT_3.one -ᶜ (FUNCT_3.one /ᶜ nRoot K b) ≤ᵉ nRoot K b -ᶜ FUNCT_3.one := by
          have heq : FUNCT_3.one -ᶜ (FUNCT_3.one /ᶜ nRoot K b) = (nRoot K b -ᶜ FUNCT_3.one) /ᶜ nRoot K b := by
            rw [← XCMPLX_1.th120 (rc (nRoot_isReal K b)) (rc one_isReal) (rc (nRoot_isReal K b)),
              XCMPLX_1.th60 (rc (nRoot_isReal K b)) (Ne.symm hr0.2)]
          rw [heq]
          have h := XREAL_1.th64 one_isReal (nRoot_isReal K b) (XREAL_0.div_isReal (XREAL_0.sub_isReal (nRoot_isReal K b) one_isReal) (nRoot_isReal K b))
            hr_ge1 (XREAL_1.th136 (XREAL_0.sub_isReal (nRoot_isReal K b) one_isReal) (nRoot_isReal K b) (XREAL_1.th48 one_isReal (nRoot_isReal K b) hr_ge1) hr0.1)
          rwa [one_mul_r (XREAL_0.div_isReal (XREAL_0.sub_isReal (nRoot_isReal K b) one_isReal) (nRoot_isReal K b)),
            XCMPLX_0.mul_comm (rc (nRoot_isReal K b)) (rc (XREAL_0.div_isReal (XREAL_0.sub_isReal (nRoot_isReal K b) one_isReal) (nRoot_isReal K b))),
            XCMPLX_1.th87 (rc (XREAL_0.sub_isReal (nRoot_isReal K b) one_isReal)) (rc (nRoot_isReal K b)) (Ne.symm hr0.2)] at h
        have h2 := (XREAL_1.th24 (XREAL_0.sub_isReal one_isReal (XREAL_0.div_isReal one_isReal (nRoot_isReal K b))) (XREAL_0.sub_isReal (nRoot_isReal K b) one_isReal)).mp h1
        rwa [XCMPLX_1.th142 (rc (nRoot_isReal K b)) (rc one_isReal),
          XCMPLX_1.th142 (rc one_isReal) (rc (XREAL_0.div_isReal one_isReal (nRoot_isReal K b)))] at h2
      have hsub_up : powQ b (FUNCT_1.apply s m) -ᶜ FUNCT_3.one ≤ᵉ nRoot K b -ᶜ FUNCT_3.one :=
        (XREAL_1.th9 (powQ_isReal b (FUNCT_1.apply s m)) (nRoot_isReal K b) one_isReal).mp hup
      have hsub_lo : (-ᶜ (nRoot K b -ᶜ FUNCT_3.one)) ≤ᵉ powQ b (FUNCT_1.apply s m) -ᶜ FUNCT_3.one := by
        rw [XCMPLX_1.th142 (rc (nRoot_isReal K b)) (rc one_isReal)]
        exact le_trans_r (XREAL_0.sub_isReal one_isReal (nRoot_isReal K b)) (XREAL_0.sub_isReal (XREAL_0.div_isReal one_isReal (nRoot_isReal K b)) one_isReal)
          (XREAL_0.sub_isReal (powQ_isReal b (FUNCT_1.apply s m)) one_isReal) hlo2
          ((XREAL_1.th9 (XREAL_0.div_isReal one_isReal (nRoot_isReal K b)) (powQ_isReal b (FUNCT_1.apply s m)) one_isReal).mp hlo)
      have hcab_le : COMPLEX1.cabs (powQ b (FUNCT_1.apply s m) -ᶜ FUNCT_3.one) ≤ᵉ nRoot K b -ᶜ FUNCT_3.one :=
        (ABSVALUE.th5 (XREAL_0.sub_isReal (powQ_isReal b (FUNCT_1.apply s m)) one_isReal) (XREAL_0.sub_isReal (nRoot_isReal K b) one_isReal)).mp ⟨hsub_lo, hsub_up⟩
      exact lt_of_le_of_lt_r (COMPLEX1.cabs_isReal (powQ b (FUNCT_1.apply s m) -ᶜ FUNCT_3.one))
        (XREAL_0.sub_isReal (nRoot_isReal K b) one_isReal) hp hcab_le hKlt
    have hconv : COMSEQ_2.isConvergent (powQSeq b s) := (SEQ_2.def6 hps).mpr ⟨FUNCT_3.one, one_isReal, hconv1⟩
    exact ⟨hconv, ((SEQ_2.def7 hps hconv one_isReal).mpr hconv1).symm⟩
  rcases XXREAL_0.le_connected (re one_isReal) (re ha) with ha1 | ha1
  · exact hge1 a ha ha1
  · let b := FUNCT_3.one /ᶜ a
    have hbR := XREAL_0.div_isReal one_isReal ha
    have hb1 : FUNCT_3.one ≤ᵉ b := by
      have h := XREAL_1.th72 one_isReal ha ha ha0.1 ha1; rwa [XCMPLX_1.th60 (rc ha) (Ne.symm ha0.2)] at h
    obtain ⟨hbc, hbl⟩ := hge1 b hbR hb1
    obtain ⟨hps, hps_app⟩ := def6 a s
    obtain ⟨hpbs, hpbs_app⟩ := def6 b s
    have hinv_seq : powQSeq a s = VALUED_1.finv (powQSeq b s) := by
      have hdom : RELAT_1.dom (VALUED_1.finv (powQSeq b s)) = NUMBERS.NAT := by rw [VALUED_1.def7_dom, seq_dom hpbs]
      refine FUNCT_1.th2 hps.1.1 (VALUED_1.finv_isFunction (powQSeq b s)) ((seq_dom hps).trans hdom.symm) fun n hn => ?_
      have hnN := (seq_dom hps) ▸ hn
      rw [hps_app n hnN, VALUED_1.def7_apply (hdom.symm ▸ hnN), hpbs_app n hnN,
        th57 ha (ratSeq_apply_isRat hs hnN) ha0, XCMPLX_1.th215 (rc (powQ_isReal a (FUNCT_1.apply s n))),
        XCMPLX_0.inv_involutive (rc (powQ_isReal a (FUNCT_1.apply s n)))]
    have hnz : SEQ_1.isNonZero (powQSeq b s) := fun h0 => by
      obtain ⟨n, hn, h0n⟩ := (FUNCT_1.def3 hpbs.1.1.2).mp h0
      rw [hpbs_app n ((seq_dom hpbs) ▸ hn)] at h0n
      exact (th52 hbR (ratSeq_apply_isRat hs ((seq_dom hpbs) ▸ hn)) (lt_of_lt_of_le_r zero_isReal one_isReal hbR zero_lt_one hb1)).2 h0n
    have hlim_ne : SEQ_2.lim (powQSeq b s) ≠ ∅ := by rw [hbl]; exact Ne.symm zero_lt_one.2
    rw [hinv_seq]
    refine ⟨SEQ_2.th21 hpbs hbc hlim_ne hnz, ?_⟩
    rw [SEQ_2.th22 hpbs hbc hlim_ne hnz, hbl, inv_one_r]

/-- `PREPOWER:69` (`Th69`): if `s` is a convergent rational sequence and `a > 0`,
    then `a #Q s` is convergent. -/
theorem th69 {a s : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hs : isRationalSequence s)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hc : COMSEQ_2.isConvergent s) :
    COMSEQ_2.isConvergent (powQSeq a s) := by
  have hge1 : ∀ b, XREAL_0.isReal b → FUNCT_3.one ≤ᵉ b → COMSEQ_2.isConvergent (powQSeq b s) := by
    intro b hb hb1
    have hb0 := lt_of_lt_of_le_r zero_isReal one_isReal hb zero_lt_one hb1
    obtain ⟨hps, hps_app⟩ := def6 b s
    obtain ⟨M0, hM0R, hM0_abs⟩ := SEQ_2.th13 hs.1 hc
    obtain ⟨M, hMN, hMgt⟩ := SEQ_4.th3 hM0R
    let B := NEWTON.pow b M
    have hBR := pow_isReal hb hMN
    have hB0 : (∅ : TarskiSet.{u}) <ᵉ B := th6 hb hMN hb0
    have hleB : ∀ n, n ∈ NUMBERS.NAT → powQ b (FUNCT_1.apply s n) ≤ᵉ B := fun n hn => by
      have hsn_le : FUNCT_1.apply s n ≤ᵉ M :=
        le_trans_r (realSeq_apply_isReal hs.1 hn) hM0R (nat_isReal hMN)
          (le_trans_r (realSeq_apply_isReal hs.1 hn) (COMPLEX1.cabs_isReal (FUNCT_1.apply s n)) hM0R
            (ABSVALUE.th4 (realSeq_apply_isReal hs.1 hn)).2 (hM0_abs n ((seq_dom hs.1).symm ▸ hn)).1) hMgt.1
      show powQ b (FUNCT_1.apply s n) ≤ᵉ NEWTON.pow b M
      rw [← th49 hb hMN hb0]
      exact th63 hb (int_isRat (nat_isInt hMN)) (ratSeq_apply_isRat hs hn) hb1 hsn_le
    -- Prove Cauchy criterion (SEQ_4.th41)
    refine (SEQ_4.th41 hps).mpr fun p hp hp0 => ?_
    have hpBR := XREAL_0.div_isReal hp hBR
    have hpB0 : (∅ : TarskiSet.{u}) <ᵉ p /ᶜ B := XREAL_1.th139 hp hBR hp0 hB0
    obtain ⟨K, hKN, h1K, hKlt⟩ := exists_nRoot_sub_one_lt hb hb1 hpBR hpB0
    have hKR := nat_isReal hKN
    have hK0 := lt_of_lt_of_le_r zero_isReal one_isReal hKR zero_lt_one h1K
    have h1K_pos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one /ᶜ K := XREAL_1.th139 one_isReal hKR zero_lt_one hK0
    obtain ⟨N, hN, hCauchy⟩ := (SEQ_4.th41 hs.1).mp hc (FUNCT_3.one /ᶜ K) (XREAL_0.div_isReal one_isReal hKR) h1K_pos
    refine ⟨N, hN, fun m hm hNm => ?_⟩
    rw [hps_app m hm, hps_app N hN]
    have hsmR := realSeq_apply_isReal hs.1 hm; have hsNR := realSeq_apply_isReal hs.1 hN
    have hbound : ∀ u v, u ∈ NUMBERS.NAT → v ∈ NUMBERS.NAT →
        COMPLEX1.cabs (FUNCT_1.apply s u -ᶜ FUNCT_1.apply s v) <ᵉ FUNCT_3.one /ᶜ K →
        FUNCT_1.apply s v ≤ᵉ FUNCT_1.apply s u →
        COMPLEX1.cabs (powQ b (FUNCT_1.apply s u) -ᶜ powQ b (FUNCT_1.apply s v)) <ᵉ p := by
      intro u v hu hv hdiff_lt hvu
      have hsuR := realSeq_apply_isReal hs.1 hu; have hsvR := realSeq_apply_isReal hs.1 hv
      have hsuQ := ratSeq_apply_isRat hs hu; have hsvQ := ratSeq_apply_isRat hs hv
      have hdiff0 : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply s u -ᶜ FUNCT_1.apply s v := XREAL_1.th48 hsvR hsuR hvu
      rw [COMPLEX1.th43 (XREAL_0.sub_isReal hsuR hsvR) hdiff0] at hdiff_lt
      have hinv_eq : FUNCT_3.one /ᶜ K = XCMPLX_0.inv K := XCMPLX_1.th215 (rc hKR)
      have hinvQ : RAT_1.isRational (XCMPLX_0.inv K) := hinv_eq ▸ RAT_1.div_isRational one_isRat (int_isRat (nat_isInt hKN))
      have hpow_ge : powQ b (FUNCT_1.apply s v) ≤ᵉ powQ b (FUNCT_1.apply s u) := th63 hb hsuQ hsvQ hb1 hvu
      rw [COMPLEX1.th43 (XREAL_0.sub_isReal (powQ_isReal b (FUNCT_1.apply s u)) (powQ_isReal b (FUNCT_1.apply s v)))
        (XREAL_1.th48 (powQ_isReal b (FUNCT_1.apply s v)) (powQ_isReal b (FUNCT_1.apply s u)) hpow_ge)]
      have hfac : powQ b (FUNCT_1.apply s u) -ᶜ powQ b (FUNCT_1.apply s v) =
          powQ b (FUNCT_1.apply s v) *ᶜ (powQ b (FUNCT_1.apply s u -ᶜ FUNCT_1.apply s v) -ᶜ FUNCT_3.one) := by
        rw [XCMPLX_1.th40 (rc (powQ_isReal b (FUNCT_1.apply s v))) (rc (powQ_isReal b (FUNCT_1.apply s u -ᶜ FUNCT_1.apply s v))) (rc one_isReal),
          mul_one_r (powQ_isReal b (FUNCT_1.apply s v)), ← th53 hb hsvQ (RAT_1.sub_isRational hsuQ hsvQ) hb0,
          XCMPLX_0.add_comm (rc hsvR) (rc (XREAL_0.sub_isReal hsuR hsvR)), sub_add_c hsuR hsvR]
      rw [hfac]
      have hq_le : powQ b (FUNCT_1.apply s u -ᶜ FUNCT_1.apply s v) -ᶜ FUNCT_3.one ≤ᵉ nRoot K b -ᶜ FUNCT_3.one := by
        have h1 : powQ b (FUNCT_1.apply s u -ᶜ FUNCT_1.apply s v) ≤ᵉ nRoot K b := by
          rw [← th50 hb hKN hb0 h1K]
          exact th63 hb hinvQ (RAT_1.sub_isRational hsuQ hsvQ) hb1 (hinv_eq ▸ hdiff_lt.1)
        exact (XREAL_1.th9 (powQ_isReal b (FUNCT_1.apply s u -ᶜ FUNCT_1.apply s v)) (nRoot_isReal K b) one_isReal).mp h1
      have hq0 : (∅ : TarskiSet.{u}) ≤ᵉ powQ b (FUNCT_1.apply s u -ᶜ FUNCT_1.apply s v) -ᶜ FUNCT_3.one :=
        XREAL_1.th48 one_isReal (powQ_isReal b (FUNCT_1.apply s u -ᶜ FUNCT_1.apply s v)) (th60 hb (RAT_1.sub_isRational hsuQ hsvQ) hb1 hdiff0)
      have hmul1 : powQ b (FUNCT_1.apply s v) *ᶜ (powQ b (FUNCT_1.apply s u -ᶜ FUNCT_1.apply s v) -ᶜ FUNCT_3.one) ≤ᵉ
          B *ᶜ (nRoot K b -ᶜ FUNCT_3.one) :=
        XREAL_1.th66 (powQ_isReal b (FUNCT_1.apply s v)) hBR
          (XREAL_0.sub_isReal (powQ_isReal b (FUNCT_1.apply s u -ᶜ FUNCT_1.apply s v)) one_isReal)
          (XREAL_0.sub_isReal (nRoot_isReal K b) one_isReal) (th52 hb hsvQ hb0).1 (hleB v hv) hq0 hq_le
      have hmul2 : B *ᶜ (nRoot K b -ᶜ FUNCT_3.one) <ᵉ p := by
        have h := XREAL_1.th68 (XREAL_0.sub_isReal (nRoot_isReal K b) one_isReal) hpBR hBR hB0 hKlt
        rwa [XCMPLX_0.mul_comm (rc (XREAL_0.sub_isReal (nRoot_isReal K b) one_isReal)) (rc hBR),
          XCMPLX_1.th87 (rc hp) (rc hBR) (Ne.symm hB0.2)] at h
      exact lt_of_le_of_lt_r (XREAL_0.mul_isReal (powQ_isReal b (FUNCT_1.apply s v)) (XREAL_0.sub_isReal (powQ_isReal b (FUNCT_1.apply s u -ᶜ FUNCT_1.apply s v)) one_isReal))
        (XREAL_0.mul_isReal hBR (XREAL_0.sub_isReal (nRoot_isReal K b) one_isReal)) hp hmul1 hmul2
    rcases XXREAL_0.le_connected (re hsNR) (re hsmR) with hNm_le | hmN_le
    · exact hbound m N hm hN (hCauchy m hm hNm) hNm_le
    · rw [COMPLEX1.th60 (rc (powQ_isReal b (FUNCT_1.apply s m))) (rc (powQ_isReal b (FUNCT_1.apply s N)))]
      have hcm := hCauchy m hm hNm
      rw [COMPLEX1.th60 (rc hsmR) (rc hsNR)] at hcm
      exact hbound N m hN hm hcm hmN_le
  rcases XXREAL_0.le_connected (re one_isReal) (re ha) with ha1 | ha1
  · exact hge1 a ha ha1
  · let b := FUNCT_3.one /ᶜ a
    have hbR := XREAL_0.div_isReal one_isReal ha
    have hb1 : FUNCT_3.one ≤ᵉ b := by
      have h := XREAL_1.th72 one_isReal ha ha ha0.1 ha1; rwa [XCMPLX_1.th60 (rc ha) (Ne.symm ha0.2)] at h
    have hb0 := lt_of_lt_of_le_r zero_isReal one_isReal hbR zero_lt_one hb1
    have hbc := hge1 b hbR hb1
    obtain ⟨hps, hps_app⟩ := def6 a s
    obtain ⟨hpbs, hpbs_app⟩ := def6 b s
    -- Show lim (b #Q s) > 0 since s is bounded below!
    obtain ⟨M0, hM0R, hM0_abs⟩ := SEQ_2.th13 hs.1 hc
    obtain ⟨L, hLN, hLgt⟩ := SEQ_4.th3 hM0R
    have hlb : ∀ n, n ∈ NUMBERS.NAT → powQ b (-ᶜ L) ≤ᵉ FUNCT_1.apply (powQSeq b s) n := fun n hn => by
      rw [hpbs_app n hn]
      have hnegL_le : (-ᶜ L) ≤ᵉ FUNCT_1.apply s n := by
        have h1 : COMPLEX1.cabs (FUNCT_1.apply s n) ≤ᵉ L :=
          le_trans_r (COMPLEX1.cabs_isReal (FUNCT_1.apply s n)) hM0R (nat_isReal hLN) (hM0_abs n ((seq_dom hs.1).symm ▸ hn)).1 hLgt.1
        have h2 := (XREAL_1.th24 (COMPLEX1.cabs_isReal (FUNCT_1.apply s n)) (nat_isReal hLN)).mp h1
        exact le_trans_r (XREAL_0.neg_isReal (nat_isReal hLN)) (XREAL_0.neg_isReal (COMPLEX1.cabs_isReal (FUNCT_1.apply s n)))
          (realSeq_apply_isReal hs.1 hn) h2 (ABSVALUE.th4 (realSeq_apply_isReal hs.1 hn)).1
      exact th63 hbR (ratSeq_apply_isRat hs hn) (RAT_1.neg_isRational (int_isRat (nat_isInt hLN))) hb1 hnegL_le
    have hlim_pos : (∅ : TarskiSet.{u}) <ᵉ SEQ_2.lim (powQSeq b s) :=
      lt_of_lt_of_le_r zero_isReal (powQ_isReal b (-ᶜ L)) (SEQ_2.lim_isReal hpbs hbc)
        (th52 hbR (RAT_1.neg_isRational (int_isRat (nat_isInt hLN))) hb0) (th1 hpbs (powQ_isReal b (-ᶜ L)) hbc hlb)
    have hnz : SEQ_1.isNonZero (powQSeq b s) := fun h0 => by
      obtain ⟨n, hn, h0n⟩ := (FUNCT_1.def3 hpbs.1.1.2).mp h0
      rw [hpbs_app n ((seq_dom hpbs) ▸ hn)] at h0n
      exact (th52 hbR (ratSeq_apply_isRat hs ((seq_dom hpbs) ▸ hn)) hb0).2 h0n
    have hinv_seq : powQSeq a s = VALUED_1.finv (powQSeq b s) := by
      have hdom : RELAT_1.dom (VALUED_1.finv (powQSeq b s)) = NUMBERS.NAT := by rw [VALUED_1.def7_dom, seq_dom hpbs]
      refine FUNCT_1.th2 hps.1.1 (VALUED_1.finv_isFunction (powQSeq b s)) ((seq_dom hps).trans hdom.symm) fun n hn => ?_
      have hnN := (seq_dom hps) ▸ hn
      rw [hps_app n hnN, VALUED_1.def7_apply (hdom.symm ▸ hnN), hpbs_app n hnN,
        th57 ha (ratSeq_apply_isRat hs hnN) ha0, XCMPLX_1.th215 (rc (powQ_isReal a (FUNCT_1.apply s n))),
        XCMPLX_0.inv_involutive (rc (powQ_isReal a (FUNCT_1.apply s n)))]
    rw [hinv_seq]
    exact SEQ_2.th21 hpbs hbc (Ne.symm hlim_pos.2) hnz

/-- `PREPOWER:70` (`Th70`): if `s1, s2` are convergent rational sequences with `lim s1 = lim s2`
    and `a > 0`, then `lim (a #Q s1) = lim (a #Q s2)`. -/
theorem th70 {a s1 s2 : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hs1 : isRationalSequence s1) (hs2 : isRationalSequence s2)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hc1 : COMSEQ_2.isConvergent s1) (hc2 : COMSEQ_2.isConvergent s2)
    (heq : SEQ_2.lim s1 = SEQ_2.lim s2) :
    SEQ_2.lim (powQSeq a s1) = SEQ_2.lim (powQSeq a s2) := by
  let t := VALUED_1.fsub s1 s2
  have ht_seq : SEQ_1.isRealSequence t := SEQ_1.fsub_isRealSequence hs1.1 hs2.1
  have ht_dom : RELAT_1.dom t = NUMBERS.NAT := seq_dom ht_seq
  have ht_rat : isRationalSequence t := ⟨ht_seq, fun y hy => by
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 ht_seq.1.1.2).mp hy
    have hnN := ht_dom ▸ hn
    rw [VALUED_1.th13 hs2.1.1.1 (fun y hy => by obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hs2.1.1.1.2).mp hy; exact rc (realSeq_apply_isReal hs2.1 ((seq_dom hs2.1) ▸ hk))) hn]
    exact RAT_1.sub_isRational (ratSeq_apply_isRat hs1 hnN) (ratSeq_apply_isRat hs2 hnN)⟩
  have htc : COMSEQ_2.isConvergent t := SEQ_2.th11 hs1.1 hs2.1 hc1 hc2
  have htl : SEQ_2.lim t = ∅ := by
    rw [SEQ_2.th12 hs1.1 hs2.1 hc1 hc2, heq, XCMPLX_1.th14 (rc (SEQ_2.lim_isReal hs2.1 hc2))]
  obtain ⟨hptc, hptl⟩ := powQSeq_tendsto_zero ha ha0 ht_rat htc htl
  obtain ⟨hps1, hps1_app⟩ := def6 a s1
  obtain ⟨hps2, hps2_app⟩ := def6 a s2
  obtain ⟨hpt, hpt_app⟩ := def6 a t
  have hmul_seq : powQSeq a s1 = VALUED_1.fmul (powQSeq a s2) (powQSeq a t) := by
    have hmd : RELAT_1.dom (VALUED_1.fmul (powQSeq a s2) (powQSeq a t)) = NUMBERS.NAT := by
      rw [VALUED_1.def4_dom, seq_dom hps2, seq_dom hpt]; exact XBOOLE_1.th28 fun _ h => h
    refine FUNCT_1.th2 hps1.1.1 (VALUED_1.fmul_isFunction (powQSeq a s2) (powQSeq a t)) ((seq_dom hps1).trans hmd.symm) fun n hn => ?_
    have hnN := (seq_dom hps1) ▸ hn
    rw [hps1_app n hnN, VALUED_1.def4_apply (hmd.symm ▸ hnN), hps2_app n hnN, hpt_app n hnN,
      VALUED_1.th13 hs2.1.1.1 (fun y hy => by obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hs2.1.1.1.2).mp hy; exact rc (realSeq_apply_isReal hs2.1 ((seq_dom hs2.1) ▸ hk))) (ht_dom.symm ▸ hnN), ← th53 ha (ratSeq_apply_isRat hs2 hnN) (RAT_1.sub_isRational (ratSeq_apply_isRat hs1 hnN) (ratSeq_apply_isRat hs2 hnN)) ha0,
      XCMPLX_0.add_comm (rc (realSeq_apply_isReal hs2.1 hnN)) (rc (XREAL_0.sub_isReal (realSeq_apply_isReal hs1.1 hnN) (realSeq_apply_isReal hs2.1 hnN))),
      sub_add_c (realSeq_apply_isReal hs1.1 hnN) (realSeq_apply_isReal hs2.1 hnN)]
  rw [hmul_seq, SEQ_2.th15 hps2 hpt (th69 ha hs2 ha0 hc2) hptc, hptl,
    mul_one_r (SEQ_2.lim_isReal hps2 (th69 ha hs2 ha0 hc2))]

/-- `PREPOWER:def 7` (`Def7`): `a #R b`, real power of `a > 0` by real `b`. -/
noncomputable def powR (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable (XREAL_0.isReal a ∧ XREAL_0.isReal b ∧ (∅ : TarskiSet.{u}) <ᵉ a)
  if h : XREAL_0.isReal a ∧ XREAL_0.isReal b ∧ (∅ : TarskiSet.{u}) <ᵉ a then
    SEQ_2.lim (powQSeq a (Classical.choose (th67 h.2.1)))
  else ∅

/-- Redefinition (`PREPOWER` line 2741): `a #R b` is real. -/
theorem powR_isReal (a b : TarskiSet.{u}) : XREAL_0.isReal (powR a b) := by
  unfold powR
  by_cases h : XREAL_0.isReal a ∧ XREAL_0.isReal b ∧ (∅ : TarskiSet.{u}) <ᵉ a
  · rw [dite_eq_left h]
    have hs := Classical.choose_spec (th67 h.2.1)
    exact SEQ_2.lim_isReal (def6 a _).1 (th69 h.1 hs.1 h.2.2 hs.2.1)
  · rw [dite_eq_right h]; exact zero_isReal

/-- `PREPOWER:def 7` specification: for any convergent rational sequence `s → b` and `a > 0`,
    `a #R b = lim (a #Q s)`. -/
theorem def7 {a b s : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hs : isRationalSequence s)
    (hc : COMSEQ_2.isConvergent s) (hl : SEQ_2.lim s = b) :
    powR a b = SEQ_2.lim (powQSeq a s) := by
  unfold powR; rw [dite_eq_left ⟨ha, hb, ha0⟩]
  have h0 := Classical.choose_spec (th67 hb)
  exact th70 ha h0.1 hs ha0 h0.2.1 hc (h0.2.2.1.trans hl.symm)

/-- Helper: constant rational sequence at `p ∈ RAT`. -/
private theorem constRatSeq {p : TarskiSet.{u}} (hp : RAT_1.isRational p) :
    ∃ s, isRationalSequence s ∧ (∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s n = p) ∧
      COMSEQ_2.isConvergent s ∧ SEQ_2.lim s = p := by
  obtain ⟨s, hs, happ, hc, hl⟩ := constRealSeq (rat_isReal hp)
  refine ⟨s, ⟨hs, fun y hy => ?_⟩, happ, hc, hl⟩
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hs.1.1.2).mp hy
  rw [happ x ((seq_dom hs) ▸ hx)]; exact hp

/-- `PREPOWER:74` (`Th74`, proved first for reuse in `Th71`–`Th73`): `a > 0 → a #R p = a #Q p`. -/
theorem th74 {a p : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hp : RAT_1.isRational p)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) : powR a p = powQ a p := by
  obtain ⟨s, hs, happ, hc, hl⟩ := constRatSeq hp
  rw [def7 ha (rat_isReal hp) ha0 hs hc hl]
  obtain ⟨hps, hps_app⟩ := def6 a s
  have hconst : FUNCT_1.isConstant (powQSeq a s) := fun x y hx hy => by
    rw [hps_app x ((seq_dom hps) ▸ hx), hps_app y ((seq_dom hps) ▸ hy),
      happ x ((seq_dom hps) ▸ hx), happ y ((seq_dom hps) ▸ hy)]
  exact (SEQ_4.th25 hps hconst (Or.inr ⟨∅, NUMBERS.zero_mem_NAT, by rw [hps_app ∅ NUMBERS.zero_mem_NAT, happ ∅ NUMBERS.zero_mem_NAT]⟩)).2

/-- `PREPOWER:71` (`Th71`): `a > 0 → a #R 0 = 1`. -/
theorem th71 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    powR a ∅ = FUNCT_3.one := by
  rw [th74 ha zero_isRat ha0, th47 ha ha0 rfl]

/-- `PREPOWER:72`: `a > 0 → a #R 1 = a`. -/
theorem th72 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    powR a FUNCT_3.one = a := by
  rw [th74 ha one_isRat ha0, th48 ha ha0 rfl]

/-- `PREPOWER:73` (`Th73`): `1 #R a = 1`. -/
theorem th73 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : powR FUNCT_3.one a = FUNCT_3.one := by
  obtain ⟨s, hs, hc, hl, _⟩ := th67 ha
  rw [def7 one_isReal ha zero_lt_one hs hc hl]
  obtain ⟨hps, hps_app⟩ := def6 FUNCT_3.one s
  have hconst : FUNCT_1.isConstant (powQSeq FUNCT_3.one s) := fun x y hx hy => by
    rw [hps_app x ((seq_dom hps) ▸ hx), hps_app y ((seq_dom hps) ▸ hy),
      th51 (ratSeq_apply_isRat hs ((seq_dom hps) ▸ hx)), th51 (ratSeq_apply_isRat hs ((seq_dom hps) ▸ hy))]
  exact (SEQ_4.th25 hps hconst (Or.inr ⟨∅, NUMBERS.zero_mem_NAT, by rw [hps_app ∅ NUMBERS.zero_mem_NAT, th51 (ratSeq_apply_isRat hs NUMBERS.zero_mem_NAT)]⟩)).2

/-- `PREPOWER:75` (`Th75`): `a > 0 → a #R (b + c) = (a #R b) * (a #R c)`. -/
theorem th75 {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    powR a (b +ᶜ c) = powR a b *ᶜ powR a c := by
  obtain ⟨s1, hs1, hc1, hl1, _⟩ := th67 hb
  obtain ⟨s2, hs2, hc2, hl2, _⟩ := th67 hc
  let s := VALUED_1.fadd s1 s2
  have hs_seq : SEQ_1.isRealSequence s := SEQ_1.fadd_isRealSequence hs1.1 hs2.1
  have hs_dom : RELAT_1.dom s = NUMBERS.NAT := seq_dom hs_seq
  have hs_rat : isRationalSequence s := ⟨hs_seq, fun y hy => by
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hs_seq.1.1.2).mp hy
    rw [VALUED_1.def1_apply hn]
    exact RAT_1.add_isRational (ratSeq_apply_isRat hs1 (hs_dom ▸ hn)) (ratSeq_apply_isRat hs2 (hs_dom ▸ hn))⟩
  have hsc : COMSEQ_2.isConvergent s := SEQ_2.th5 hs1.1 hs2.1 hc1 hc2
  have hsl : SEQ_2.lim s = b +ᶜ c := by rw [SEQ_2.th6 hs1.1 hs2.1 hc1 hc2, hl1, hl2]
  rw [def7 ha (XREAL_0.add_isReal hb hc) ha0 hs_rat hsc hsl, def7 ha hb ha0 hs1 hc1 hl1, def7 ha hc ha0 hs2 hc2 hl2]
  obtain ⟨hps, hps_app⟩ := def6 a s
  obtain ⟨hps1, hps1_app⟩ := def6 a s1
  obtain ⟨hps2, hps2_app⟩ := def6 a s2
  have hmul : powQSeq a s = VALUED_1.fmul (powQSeq a s1) (powQSeq a s2) := by
    have hmd : RELAT_1.dom (VALUED_1.fmul (powQSeq a s1) (powQSeq a s2)) = NUMBERS.NAT := by
      rw [VALUED_1.def4_dom, seq_dom hps1, seq_dom hps2]; exact XBOOLE_1.th28 fun _ h => h
    refine FUNCT_1.th2 hps.1.1 (VALUED_1.fmul_isFunction (powQSeq a s1) (powQSeq a s2)) ((seq_dom hps).trans hmd.symm) fun n hn => ?_
    have hnN := (seq_dom hps) ▸ hn
    rw [hps_app n hnN, VALUED_1.def4_apply (hmd.symm ▸ hnN), hps1_app n hnN, hps2_app n hnN,
      VALUED_1.def1_apply (hs_dom.symm ▸ hnN), th53 ha (ratSeq_apply_isRat hs1 hnN) (ratSeq_apply_isRat hs2 hnN) ha0]
  rw [hmul, SEQ_2.th15 hps1 hps2 (th69 ha hs1 ha0 hc1) (th69 ha hs2 ha0 hc2)]

/-- `PREPOWER:81` (`Th81`, proved early for reuse): `a > 0 → 0 < a #R b`. -/
theorem th81 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) : (∅ : TarskiSet.{u}) <ᵉ powR a b := by
  have hne : powR a b ≠ ∅ := fun h0 => by
    have h1 := th75 ha hb (XREAL_0.neg_isReal hb) ha0
    rw [XCMPLX_0.def6 (rc hb), th71 ha ha0, h0, zero_mul_r (powR_isReal a (-ᶜ b))] at h1
    exact zero_lt_one.2 h1.symm
  obtain ⟨s, hs, hc, hl, _⟩ := th67 hb
  have hge0 := th1 (def6 a s).1 zero_isReal (th69 ha hs ha0 hc) fun n hn => by
    rw [(def6 a s).2 n hn]; exact (th52 ha (ratSeq_apply_isRat hs hn) ha0).1
  rw [← def7 ha hb ha0 hs hc hl] at hge0
  exact ⟨hge0, Ne.symm hne⟩

/-- `PREPOWER:76` (`Th76`): `a > 0 → a #R (-c) = 1 / (a #R c)`. -/
theorem th76 {a c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hc : XREAL_0.isReal c)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) : powR a (-ᶜ c) = FUNCT_3.one /ᶜ powR a c := by
  have hmul : powR a (-ᶜ c) *ᶜ powR a c = FUNCT_3.one := by
    rw [← th75 ha (XREAL_0.neg_isReal hc) hc ha0, XCMPLX_0.add_comm (rc (XREAL_0.neg_isReal hc)) (rc hc),
      XCMPLX_0.def6 (rc hc), th71 ha ha0]
  have := congrArg (fun t => t /ᶜ powR a c) hmul
  rwa [← XCMPLX_1.th89 (rc (powR_isReal a (-ᶜ c))) (rc (powR_isReal a c)) (Ne.symm (th81 ha hc ha0).2)] at this

/-- `PREPOWER:77` (`Th77`): `a > 0 → a #R (b - c) = (a #R b) / (a #R c)`. -/
theorem th77 {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    powR a (b -ᶜ c) = powR a b /ᶜ powR a c := by
  rw [XCMPLX_0.def8, th75 ha hb (XREAL_0.neg_isReal hc) ha0, th76 ha hc ha0,
    XCMPLX_1.th215 (rc (powR_isReal a c)), ← XCMPLX_0.def9]

/-- `PREPOWER:78` (`Th78`): `a > 0 ∧ b > 0 → (a * b) #R c = (a #R c) * (b #R c)`. -/
theorem th78 {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) :
    powR (a *ᶜ b) c = powR a c *ᶜ powR b c := by
  obtain ⟨s, hs, hsc, hsl, _⟩ := th67 hc
  rw [def7 (XREAL_0.mul_isReal ha hb) hc (XREAL_1.th129 ha hb ha0 hb0) hs hsc hsl,
    def7 ha hc ha0 hs hsc hsl, def7 hb hc hb0 hs hsc hsl]
  obtain ⟨hpab, hpab_app⟩ := def6 (a *ᶜ b) s
  obtain ⟨hpa, hpa_app⟩ := def6 a s
  obtain ⟨hpb, hpb_app⟩ := def6 b s
  have hmul : powQSeq (a *ᶜ b) s = VALUED_1.fmul (powQSeq a s) (powQSeq b s) := by
    have hmd : RELAT_1.dom (VALUED_1.fmul (powQSeq a s) (powQSeq b s)) = NUMBERS.NAT := by
      rw [VALUED_1.def4_dom, seq_dom hpa, seq_dom hpb]; exact XBOOLE_1.th28 fun _ h => h
    refine FUNCT_1.th2 hpab.1.1 (VALUED_1.fmul_isFunction (powQSeq a s) (powQSeq b s)) ((seq_dom hpab).trans hmd.symm) fun n hn => ?_
    have hnN := (seq_dom hpab) ▸ hn
    rw [hpab_app n hnN, VALUED_1.def4_apply (hmd.symm ▸ hnN), hpa_app n hnN, hpb_app n hnN,
      th56 ha hb (ratSeq_apply_isRat hs hnN) ha0 hb0]
  rw [hmul, SEQ_2.th15 hpa hpb (th69 ha hs ha0 hsc) (th69 hb hs hb0 hsc)]

/-- `PREPOWER:79` (`Th79`): `a > 0 → (1 / a) #R c = 1 / (a #R c)`. -/
theorem th79 {a c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hc : XREAL_0.isReal c)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) : powR (FUNCT_3.one /ᶜ a) c = FUNCT_3.one /ᶜ powR a c := by
  have hmul : powR (FUNCT_3.one /ᶜ a) c *ᶜ powR a c = FUNCT_3.one := by
    rw [← th78 (XREAL_0.div_isReal one_isReal ha) ha hc (XREAL_1.th139 one_isReal ha zero_lt_one ha0) ha0,
      XCMPLX_1.th87 (rc one_isReal) (rc ha) (Ne.symm ha0.2), th73 hc]
  have := congrArg (fun t => t /ᶜ powR a c) hmul
  rwa [← XCMPLX_1.th89 (rc (powR_isReal (FUNCT_3.one /ᶜ a) c)) (rc (powR_isReal a c)) (Ne.symm (th81 ha hc ha0).2)] at this

/-- `PREPOWER:80`: `a > 0 ∧ b > 0 → (a / b) #R c = (a #R c) / (b #R c)`. -/
theorem th80 {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) :
    powR (a /ᶜ b) c = powR a c /ᶜ powR b c := by
  have hab : a /ᶜ b = a *ᶜ (FUNCT_3.one /ᶜ b) := by rw [XCMPLX_1.th215 (rc hb)]; exact XCMPLX_0.def9 a b
  rw [hab, th78 ha (XREAL_0.div_isReal one_isReal hb) hc ha0 (XREAL_1.th139 one_isReal hb zero_lt_one hb0),
    th79 hb hc hb0, XCMPLX_1.th215 (rc (powR_isReal b c)), ← XCMPLX_0.def9]

/-- `PREPOWER:82` (`Th82`): `a ≥ 1 ∧ c ≥ b → a #R c ≥ a #R b`. -/
theorem th82 {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (ha1 : FUNCT_3.one ≤ᵉ a) (hbc : b ≤ᵉ c) :
    powR a b ≤ᵉ powR a c := by
  have ha0 := lt_of_lt_of_le_r zero_isReal one_isReal ha zero_lt_one ha1
  obtain ⟨s1, hs1, hc1, hl1, hle1⟩ := th67 hb
  obtain ⟨s2, hs2, hc2, hl2, hge2⟩ := th68 hc
  rw [def7 ha hb ha0 hs1 hc1 hl1, def7 ha hc ha0 hs2 hc2 hl2]
  exact SEQ_2.th18 (def6 a s1).1 (def6 a s2).1 (th69 ha hs1 ha0 hc1) (th69 ha hs2 ha0 hc2) fun n hn => by
    rw [(def6 a s1).2 n hn, (def6 a s2).2 n hn]
    exact th63 ha (ratSeq_apply_isRat hs2 hn) (ratSeq_apply_isRat hs1 hn) ha1
      (le_trans_r (realSeq_apply_isReal hs1.1 hn) hb (realSeq_apply_isReal hs2.1 hn) (hle1 n hn)
        (le_trans_r hb hc (realSeq_apply_isReal hs2.1 hn) hbc (hge2 n hn)))

/-- `PREPOWER:83` (`Th83`): `a > 1 ∧ c > b → a #R c > a #R b`. -/
theorem th83 {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (ha1 : FUNCT_3.one <ᵉ a) (hbc : b <ᵉ c) :
    powR a b <ᵉ powR a c := by
  have ha0 := lt_trans_r zero_isReal one_isReal ha zero_lt_one ha1
  -- Pick two rationals p1 < p2 with b ≤ p1 < p2 ≤ c via th68/th67 on (b+c)/2!
  let mid := (b +ᶜ c) /ᶜ XCMPLX_1.two
  have hmidR := XREAL_0.div_isReal (XREAL_0.add_isReal hb hc) two_isReal
  have h20 : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two := two_eq_one_add_one ▸ lt_trans_r zero_isReal one_isReal (XREAL_0.add_isReal one_isReal one_isReal) zero_lt_one (XREAL_1.th29 one_isReal one_isReal zero_lt_one)
  have hb_lt_mid : b <ᵉ mid := by
    have h1 := XREAL_1.th8 hb hc hb hb hbc (XXREAL_0.le_refl (re hb))
    rw [XCMPLX_0.add_comm (rc hc) (rc hb), ← XCMPLX_1.th11 (rc hb)] at h1
    have h2 := XREAL_1.th74 (XREAL_0.mul_isReal two_isReal hb) (XREAL_0.add_isReal hb hc) two_isReal h20 h1
    rwa [XCMPLX_0.mul_comm (rc two_isReal) (rc hb), ← XCMPLX_1.th89 (rc hb) (rc two_isReal) (Ne.symm h20.2)] at h2
  have hmid_lt_c : mid <ᵉ c := by
    have h1 := XREAL_1.th8 hb hc hc hc hbc (XXREAL_0.le_refl (re hc))
    rw [← XCMPLX_1.th11 (rc hc)] at h1
    have h2 := XREAL_1.th74 (XREAL_0.add_isReal hb hc) (XREAL_0.mul_isReal two_isReal hc) two_isReal h20 h1
    rwa [XCMPLX_0.mul_comm (rc two_isReal) (rc hc), ← XCMPLX_1.th89 (rc hc) (rc two_isReal) (Ne.symm h20.2)] at h2
  -- Pick rational p1 ∈ [b, mid) via th68 b, and rational p2 ∈ (mid, c] via th67 c!
  obtain ⟨s1, hs1, hc1, hl1, hge1⟩ := th68 hb
  obtain ⟨N1, hN1, hN1m⟩ := (SEQ_2.def7 hs1.1 hc1 hb).mp hl1.symm (mid -ᶜ b) (XREAL_0.sub_isReal hmidR hb) (XREAL_1.th50 hb hmidR hb_lt_mid)
  let p1 := FUNCT_1.apply s1 N1
  have hp1Q := ratSeq_apply_isRat hs1 hN1; have hp1R := rat_isReal hp1Q
  have hb_le_p1 : b ≤ᵉ p1 := hge1 N1 hN1
  have hp1_lt_mid : p1 <ᵉ mid := by
    have h1 := hN1m N1 hN1 (XXREAL_0.le_refl (re (nat_isReal (mem_NAT_nat hN1))))
    rw [COMPLEX1.th43 (XREAL_0.sub_isReal hp1R hb) (XREAL_1.th48 hb hp1R hb_le_p1)] at h1
    have h2 := XREAL_1.th8 (XREAL_0.sub_isReal hp1R hb) (XREAL_0.sub_isReal hmidR hb) hb hb h1 (XXREAL_0.le_refl (re hb))
    rwa [sub_add_c hp1R hb, sub_add_c hmidR hb] at h2
  obtain ⟨s2, hs2, hc2, hl2, hle2⟩ := th67 hc
  obtain ⟨N2, hN2, hN2m⟩ := (SEQ_2.def7 hs2.1 hc2 hc).mp hl2.symm (c -ᶜ mid) (XREAL_0.sub_isReal hc hmidR) (XREAL_1.th50 hmidR hc hmid_lt_c)
  let p2 := FUNCT_1.apply s2 N2
  have hp2Q := ratSeq_apply_isRat hs2 hN2; have hp2R := rat_isReal hp2Q
  have hp2_le_c : p2 ≤ᵉ c := hle2 N2 hN2
  have hmid_lt_p2 : mid <ᵉ p2 := by
    have h1 := hN2m N2 hN2 (XXREAL_0.le_refl (re (nat_isReal (mem_NAT_nat hN2))))
    rw [COMPLEX1.th70 (XREAL_0.sub_isReal hp2R hc) (XREAL_1.th47 hp2R hc hp2_le_c), XCMPLX_1.th142 (rc hp2R) (rc hc)] at h1
    have h2 := XREAL_1.th8 (XREAL_0.sub_isReal hc hp2R) (XREAL_0.sub_isReal hc hmidR) hp2R hp2R h1 (XXREAL_0.le_refl (re hp2R))
    rw [sub_add_c hc hp2R] at h2
    have h3 := XREAL_1.th8 hc (XREAL_0.add_isReal (XREAL_0.sub_isReal hc hmidR) hp2R) hmidR hmidR h2 (XXREAL_0.le_refl (re hmidR))
    rw [XCMPLX_0.add_comm (rc (XREAL_0.sub_isReal hc hmidR)) (rc hp2R), ← XCMPLX_1.th1 (rc hp2R) (rc (XREAL_0.sub_isReal hc hmidR)) (rc hmidR),
      sub_add_c hc hmidR] at h3
    have h4 := XREAL_1.th14 (XREAL_0.add_isReal hc hmidR) (XREAL_0.add_isReal hp2R hc) hc hc h3 (XXREAL_0.le_refl (re hc))
    rwa [add_sub_left_c hc hmidR, add_sub_c hp2R hc] at h4
  have hp1_lt_p2 : p1 <ᵉ p2 := lt_trans_r hp1R hmidR hp2R hp1_lt_mid hmid_lt_p2
  have hq_lt : powR a p1 <ᵉ powR a p2 := by rw [th74 ha hp1Q ha0, th74 ha hp2Q ha0]; exact th64 ha hp2Q hp1Q ha1 hp1_lt_p2
  exact lt_of_le_of_lt_r (powR_isReal a b) (powR_isReal a p1) (powR_isReal a c) (th82 ha hb hp1R ha1.1 hb_le_p1)
    (lt_of_lt_of_le_r (powR_isReal a p1) (powR_isReal a p2) (powR_isReal a c) hq_lt (th82 ha hp2R hc ha1.1 hp2_le_c))

/-- `PREPOWER:84` (`Th84`): `0 < a ∧ a ≤ 1 ∧ c ≥ b → a #R c ≤ a #R b`. -/
theorem th84 {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (ha1 : a ≤ᵉ FUNCT_3.one)
    (hbc : b ≤ᵉ c) : powR a c ≤ᵉ powR a b := by
  let a' := FUNCT_3.one /ᶜ a
  have ha'R := XREAL_0.div_isReal one_isReal ha
  have ha'1 : FUNCT_3.one ≤ᵉ a' := by
    have h := XREAL_1.th72 one_isReal ha ha ha0.1 ha1; rwa [XCMPLX_1.th60 (rc ha) (Ne.symm ha0.2)] at h
  have hle := th82 ha'R hb hc ha'1 hbc
  rw [th79 ha hb ha0, th79 ha hc ha0] at hle
  have h1 := XREAL_1.th64 (XREAL_0.div_isReal one_isReal (powR_isReal a b)) (XREAL_0.div_isReal one_isReal (powR_isReal a c)) (powR_isReal a c) hle (th81 ha hc ha0).1
  rw [XCMPLX_1.th87 (rc one_isReal) (rc (powR_isReal a c)) (Ne.symm (th81 ha hc ha0).2)] at h1
  have h2 := XREAL_1.th64 (XREAL_0.mul_isReal (XREAL_0.div_isReal one_isReal (powR_isReal a b)) (powR_isReal a c)) one_isReal (powR_isReal a b) h1 (th81 ha hb ha0).1
  rwa [one_mul_r (powR_isReal a b), XCMPLX_0.mul_comm (rc (XREAL_0.div_isReal one_isReal (powR_isReal a b))) (rc (powR_isReal a c)),
    ← XCMPLX_1.th4 (rc (powR_isReal a c)) (rc (XREAL_0.div_isReal one_isReal (powR_isReal a b))) (rc (powR_isReal a b)),
    XCMPLX_1.th87 (rc one_isReal) (rc (powR_isReal a b)) (Ne.symm (th81 ha hb ha0).2), mul_one_r (powR_isReal a c)] at h2

/-- `PREPOWER:85` (`Th85`): `a ≥ 1 ∧ b ≥ 0 → a #R b ≥ 1`. -/
theorem th85 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha1 : FUNCT_3.one ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) : FUNCT_3.one ≤ᵉ powR a b := by
  rw [← th71 ha (lt_of_lt_of_le_r zero_isReal one_isReal ha zero_lt_one ha1)]
  exact th82 ha zero_isReal hb ha1 hb0

/-- `PREPOWER:86` (`Th86`): `a > 1 ∧ b > 0 → a #R b > 1`. -/
theorem th86 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha1 : FUNCT_3.one <ᵉ a) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) : FUNCT_3.one <ᵉ powR a b := by
  rw [← th71 ha (lt_trans_r zero_isReal one_isReal ha zero_lt_one ha1)]
  exact th83 ha zero_isReal hb ha1 hb0

/-- `PREPOWER:87` (`Th87`): `a ≥ 1 ∧ b ≤ 0 → a #R b ≤ 1`. -/
theorem th87 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha1 : FUNCT_3.one ≤ᵉ a) (hb0 : b ≤ᵉ ∅) : powR a b ≤ᵉ FUNCT_3.one := by
  rw [← th71 ha (lt_of_lt_of_le_r zero_isReal one_isReal ha zero_lt_one ha1)]
  exact th82 ha hb zero_isReal ha1 hb0

/-- `PREPOWER:88`: `a > 1 ∧ b < 0 → a #R b < 1`. -/
theorem th88 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha1 : FUNCT_3.one <ᵉ a) (hb0 : b <ᵉ ∅) : powR a b <ᵉ FUNCT_3.one := by
  rw [← th71 ha (lt_trans_r zero_isReal one_isReal ha zero_lt_one ha1)]
  exact th83 ha hb zero_isReal ha1 hb0

/-- `PREPOWER:89` (`Th89`): continuity of `x ↦ x #Q p` on `(0, ∞)`. -/
theorem th89 {s1 s2 p : TarskiSet.{u}} (hs1 : SEQ_1.isRealSequence s1) (hs2 : SEQ_1.isRealSequence s2)
    (hp : RAT_1.isRational p) (hc1 : COMSEQ_2.isConvergent s1) (hc2 : COMSEQ_2.isConvergent s2)
    (hlim1_pos : (∅ : TarskiSet.{u}) <ᵉ SEQ_2.lim s1)
    (happ : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply s1 n ∧ FUNCT_1.apply s2 n = powQ (FUNCT_1.apply s1 n) p) :
    SEQ_2.lim s2 = powQ (SEQ_2.lim s1) p := by
  let d := RAT_1.denominator p; let k := RAT_1.numerator p
  have hdN := mem_NAT_nat (RAT_1.denominator_mem_NAT p); have h1d := RAT_1.th11 hp
  have hkI := RAT_1.numerator_isInteger hp; have hkR := int_isReal hkI; have hkA := abs_int_isNatural hkI
  have hlim1R := SEQ_2.lim_isReal hs1 hc1
  have hlim2R := SEQ_2.lim_isReal hs2 hc2
  have hlim2_nonneg : (∅ : TarskiSet.{u}) ≤ᵉ SEQ_2.lim s2 :=
    th1 hs2 zero_isReal hc2 fun n hn => by rw [(happ n hn).2]; exact (th52 (realSeq_apply_isReal hs1 hn) hp (happ n hn).1).1
  -- Build t.n = (s2.n) |^ d = (s1.n) #Z k
  obtain ⟨t, ht, ht_app⟩ := mkRealSeq (F := fun n => NEWTON.pow (FUNCT_1.apply s2 n) d)
    (fun n hn => pow_isReal (realSeq_apply_isReal hs2 hn) hdN)
  obtain ⟨htc, htl⟩ := th18 hs2 ht hdN hc2 ht_app
  -- Also t.n = (s1.n) #Z k, so lim t = (lim s1) #Z k!
  obtain ⟨u, hu, hu_app⟩ := mkRealSeq (F := fun n => NEWTON.pow (FUNCT_1.apply s1 n) (COMPLEX1.cabs k))
    (fun n hn => pow_isReal (realSeq_apply_isReal hs1 hn) hkA)
  obtain ⟨huc, hul⟩ := th18 hs1 hu hkA hc1 hu_app
  have htl_eq : SEQ_2.lim t = powZ (SEQ_2.lim s1) k := by
    rcases XXREAL_0.le_connected (re zero_isReal) (re hkR) with hk0 | hk0
    · have htu : t = u := by
        refine FUNCT_1.th2 ht.1.1 hu.1.1 ((seq_dom ht).trans (seq_dom hu).symm) fun n hn => ?_
        have hnN := (seq_dom ht) ▸ hn
        rw [ht_app n hnN, hu_app n hnN, (happ n hnN).2]
        unfold powQ
        rw [(th19 (powZ_isReal (realSeq_apply_isReal hs1 hnN) hkI) hdN (th39 (realSeq_apply_isReal hs1 hnN) hkI (happ n hnN).1).1 h1d).1,
          def3_nonneg hk0]
      rw [htu, hul, def3_nonneg hk0]
    · by_cases hk_eq : k = ∅
      · have htu : t = u := by
          refine FUNCT_1.th2 ht.1.1 hu.1.1 ((seq_dom ht).trans (seq_dom hu).symm) fun n hn => ?_
          have hnN := (seq_dom ht) ▸ hn
          rw [ht_app n hnN, hu_app n hnN, (happ n hnN).2]
          unfold powQ
          rw [(th19 (powZ_isReal (realSeq_apply_isReal hs1 hnN) hkI) hdN (th39 (realSeq_apply_isReal hs1 hnN) hkI (happ n hnN).1).1 h1d).1]
          show powZ (FUNCT_1.apply s1 n) k = NEWTON.pow (FUNCT_1.apply s1 n) (COMPLEX1.cabs k)
          rw [hk_eq, th34, COMPLEX1.th44, NEWTON.th4]
        rw [htu, hul]; show NEWTON.pow (SEQ_2.lim s1) (COMPLEX1.cabs k) = powZ (SEQ_2.lim s1) k
        rw [hk_eq, th34, COMPLEX1.th44, NEWTON.th4]
      · have hk_neg : k <ᵉ ∅ := ⟨hk0, hk_eq⟩
        have htu : t = VALUED_1.finv u := by
          have hdom : RELAT_1.dom (VALUED_1.finv u) = NUMBERS.NAT := by rw [VALUED_1.def7_dom, seq_dom hu]
          refine FUNCT_1.th2 ht.1.1 (VALUED_1.finv_isFunction u) ((seq_dom ht).trans hdom.symm) fun n hn => ?_
          have hnN := (seq_dom ht) ▸ hn
          rw [ht_app n hnN, VALUED_1.def7_apply (hdom.symm ▸ hnN), hu_app n hnN, (happ n hnN).2]
          unfold powQ
          rw [(th19 (powZ_isReal (realSeq_apply_isReal hs1 hnN) hkI) hdN (th39 (realSeq_apply_isReal hs1 hnN) hkI (happ n hnN).1).1 h1d).1,
            def3_neg hkR hk_neg]
        have hnz : SEQ_1.isNonZero u := fun h0 => by
          obtain ⟨n, hn, h0n⟩ := (FUNCT_1.def3 hu.1.1.2).mp h0
          rw [hu_app n ((seq_dom hu) ▸ hn)] at h0n
          exact (th6 (realSeq_apply_isReal hs1 ((seq_dom hu) ▸ hn)) hkA (happ n ((seq_dom hu) ▸ hn)).1).2 h0n
        have hul_ne : SEQ_2.lim u ≠ ∅ := by rw [hul]; exact Ne.symm (th6 hlim1R hkA hlim1_pos).2
        rw [htu, SEQ_2.th22 hu huc hul_ne hnz, hul, def3_neg hkR hk_neg]
  have hpow : NEWTON.pow (SEQ_2.lim s2) d = powZ (SEQ_2.lim s1) k := htl.symm.trans htl_eq
  exact def2_unique hdN h1d (powZ_isReal hlim1R hkI) hlim2R hlim2_nonneg hpow

/-- `PREPOWER:90` (`Th90`): continuity of `x ↦ a #R x` for `a > 0`. -/
theorem th90 {a s1 s2 : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hs1 : SEQ_1.isRealSequence s1) (hs2 : SEQ_1.isRealSequence s2)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hc1 : COMSEQ_2.isConvergent s1) (hc2 : COMSEQ_2.isConvergent s2)
    (happ : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s2 n = powR a (FUNCT_1.apply s1 n)) :
    SEQ_2.lim s2 = powR a (SEQ_2.lim s1) := by
  let L := SEQ_2.lim s1
  have hLR := SEQ_2.lim_isReal hs1 hc1
  have hge1 : ∀ b, XREAL_0.isReal b → FUNCT_3.one ≤ᵉ b → ∀ t, SEQ_1.isRealSequence t →
      COMSEQ_2.isConvergent t → (∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply t n = powR b (FUNCT_1.apply s1 n)) →
      SEQ_2.lim t = powR b L := by
    intro b hb hb1 t ht htc ht_app
    have hb0 := lt_of_lt_of_le_r zero_isReal one_isReal hb zero_lt_one hb1
    have hAL_pos := th81 hb hLR hb0
    have hALR := powR_isReal b L
    refine ((SEQ_2.def7 ht htc hALR).mpr fun p hp hp0 => ?_).symm
    have hpALR := XREAL_0.div_isReal hp hALR
    have hpAL0 := XREAL_1.th139 hp hALR hp0 hAL_pos
    obtain ⟨K, hKN, h1K, hKlt⟩ := exists_nRoot_sub_one_lt hb hb1 hpALR hpAL0
    have hKR := nat_isReal hKN
    have hK0 := lt_of_lt_of_le_r zero_isReal one_isReal hKR zero_lt_one h1K
    have h1K_pos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one /ᶜ K := XREAL_1.th139 one_isReal hKR zero_lt_one hK0
    obtain ⟨N, hN, hNm⟩ := (SEQ_2.def7 hs1 hc1 hLR).mp rfl (FUNCT_3.one /ᶜ K) (XREAL_0.div_isReal one_isReal hKR) h1K_pos
    refine ⟨N, mem_NAT_nat hN, fun m hm hle => ?_⟩
    have hm_in := nat_mem_NAT hm
    have hsmR := realSeq_apply_isReal hs1 hm_in
    have hcab := hNm m hm_in hle
    have hinv_eq : FUNCT_3.one /ᶜ K = XCMPLX_0.inv K := XCMPLX_1.th215 (rc hKR)
    have hinvQ : RAT_1.isRational (XCMPLX_0.inv K) := hinv_eq ▸ RAT_1.div_isRational one_isRat (int_isRat (nat_isInt hKN))
    have hinvR := rat_isReal hinvQ
    have hdiff_le : FUNCT_1.apply s1 m -ᶜ L ≤ᵉ XCMPLX_0.inv K := by
      rw [← hinv_eq]; exact le_trans_r (XREAL_0.sub_isReal hsmR hLR) (COMPLEX1.cabs_isReal (FUNCT_1.apply s1 m -ᶜ L)) (XREAL_0.div_isReal one_isReal hKR) (ABSVALUE.th4 (XREAL_0.sub_isReal hsmR hLR)).2 hcab.1
    have hndiff_le : (-ᶜ XCMPLX_0.inv K) ≤ᵉ FUNCT_1.apply s1 m -ᶜ L := by
      have h1 : (-ᶜ (FUNCT_1.apply s1 m -ᶜ L)) ≤ᵉ FUNCT_3.one /ᶜ K := by
        have h := (ABSVALUE.th4 (XREAL_0.neg_isReal (XREAL_0.sub_isReal hsmR hLR))).2
        rw [COMPLEX1.th52 (rc (XREAL_0.sub_isReal hsmR hLR))] at h
        exact le_trans_r (XREAL_0.neg_isReal (XREAL_0.sub_isReal hsmR hLR)) (COMPLEX1.cabs_isReal (FUNCT_1.apply s1 m -ᶜ L)) (XREAL_0.div_isReal one_isReal hKR) h hcab.1
      have h2 := (XREAL_1.th24 (XREAL_0.neg_isReal (XREAL_0.sub_isReal hsmR hLR)) (XREAL_0.div_isReal one_isReal hKR)).mp h1
      rwa [XCMPLX_0.neg_involutive (rc (XREAL_0.sub_isReal hsmR hLR)), hinv_eq] at h2
    rw [ht_app m hm_in]
    have hfac : powR b (FUNCT_1.apply s1 m) -ᶜ powR b L = powR b L *ᶜ (powR b (FUNCT_1.apply s1 m -ᶜ L) -ᶜ FUNCT_3.one) := by
      rw [XCMPLX_1.th40 (rc hALR) (rc (powR_isReal b (FUNCT_1.apply s1 m -ᶜ L))) (rc one_isReal), mul_one_r hALR,
        ← th75 hb hLR (XREAL_0.sub_isReal hsmR hLR) hb0, XCMPLX_0.add_comm (rc hLR) (rc (XREAL_0.sub_isReal hsmR hLR)), sub_add_c hsmR hLR]
    rw [hfac, COMPLEX1.th65 (rc hALR) (rc (XREAL_0.sub_isReal (powR_isReal b (FUNCT_1.apply s1 m -ᶜ L)) one_isReal)),
      COMPLEX1.th43 hALR hAL_pos.1]
    have hr_ge1 := (th29 hb hKN hb1 h1K).1
    have hr0 := (def2_pos hKN h1K hb hb0).2.1
    have hup : powR b (FUNCT_1.apply s1 m -ᶜ L) ≤ᵉ nRoot K b := by
      rw [← th50 hb hKN hb0 h1K, ← th74 hb hinvQ hb0]; exact th82 hb (XREAL_0.sub_isReal hsmR hLR) hinvR hb1 hdiff_le
    have hlo : FUNCT_3.one /ᶜ nRoot K b ≤ᵉ powR b (FUNCT_1.apply s1 m -ᶜ L) := by
      rw [← th50 hb hKN hb0 h1K, ← th74 hb hinvQ hb0, ← th76 hb hinvR hb0]
      exact th82 hb (XREAL_0.neg_isReal hinvR) (XREAL_0.sub_isReal hsmR hLR) hb1 hndiff_le
    have hlo2 : FUNCT_3.one -ᶜ nRoot K b ≤ᵉ FUNCT_3.one /ᶜ nRoot K b -ᶜ FUNCT_3.one := by
      have h1 : FUNCT_3.one -ᶜ (FUNCT_3.one /ᶜ nRoot K b) ≤ᵉ nRoot K b -ᶜ FUNCT_3.one := by
        have heq : FUNCT_3.one -ᶜ (FUNCT_3.one /ᶜ nRoot K b) = (nRoot K b -ᶜ FUNCT_3.one) /ᶜ nRoot K b := by
          rw [← XCMPLX_1.th120 (rc (nRoot_isReal K b)) (rc one_isReal) (rc (nRoot_isReal K b)), XCMPLX_1.th60 (rc (nRoot_isReal K b)) (Ne.symm hr0.2)]
        rw [heq]
        have h := XREAL_1.th64 one_isReal (nRoot_isReal K b) (XREAL_0.div_isReal (XREAL_0.sub_isReal (nRoot_isReal K b) one_isReal) (nRoot_isReal K b))
          hr_ge1 (XREAL_1.th136 (XREAL_0.sub_isReal (nRoot_isReal K b) one_isReal) (nRoot_isReal K b) (XREAL_1.th48 one_isReal (nRoot_isReal K b) hr_ge1) hr0.1)
        rwa [one_mul_r (XREAL_0.div_isReal (XREAL_0.sub_isReal (nRoot_isReal K b) one_isReal) (nRoot_isReal K b)),
          XCMPLX_0.mul_comm (rc (nRoot_isReal K b)) (rc (XREAL_0.div_isReal (XREAL_0.sub_isReal (nRoot_isReal K b) one_isReal) (nRoot_isReal K b))),
          XCMPLX_1.th87 (rc (XREAL_0.sub_isReal (nRoot_isReal K b) one_isReal)) (rc (nRoot_isReal K b)) (Ne.symm hr0.2)] at h
      have h2 := (XREAL_1.th24 (XREAL_0.sub_isReal one_isReal (XREAL_0.div_isReal one_isReal (nRoot_isReal K b))) (XREAL_0.sub_isReal (nRoot_isReal K b) one_isReal)).mp h1
      rwa [XCMPLX_1.th142 (rc (nRoot_isReal K b)) (rc one_isReal), XCMPLX_1.th142 (rc one_isReal) (rc (XREAL_0.div_isReal one_isReal (nRoot_isReal K b)))] at h2
    have hcab_le : COMPLEX1.cabs (powR b (FUNCT_1.apply s1 m -ᶜ L) -ᶜ FUNCT_3.one) ≤ᵉ nRoot K b -ᶜ FUNCT_3.one :=
      (ABSVALUE.th5 (XREAL_0.sub_isReal (powR_isReal b (FUNCT_1.apply s1 m -ᶜ L)) one_isReal) (XREAL_0.sub_isReal (nRoot_isReal K b) one_isReal)).mp
        ⟨by rw [XCMPLX_1.th142 (rc (nRoot_isReal K b)) (rc one_isReal)]; exact le_trans_r (XREAL_0.sub_isReal one_isReal (nRoot_isReal K b)) (XREAL_0.sub_isReal (XREAL_0.div_isReal one_isReal (nRoot_isReal K b)) one_isReal) (XREAL_0.sub_isReal (powR_isReal b (FUNCT_1.apply s1 m -ᶜ L)) one_isReal) hlo2 ((XREAL_1.th9 (XREAL_0.div_isReal one_isReal (nRoot_isReal K b)) (powR_isReal b (FUNCT_1.apply s1 m -ᶜ L)) one_isReal).mp hlo),
          (XREAL_1.th9 (powR_isReal b (FUNCT_1.apply s1 m -ᶜ L)) (nRoot_isReal K b) one_isReal).mp hup⟩
    have hmul_lt := XREAL_1.th68 (COMPLEX1.cabs_isReal (powR b (FUNCT_1.apply s1 m -ᶜ L) -ᶜ FUNCT_3.one)) hpALR hALR hAL_pos
      (lt_of_le_of_lt_r (COMPLEX1.cabs_isReal (powR b (FUNCT_1.apply s1 m -ᶜ L) -ᶜ FUNCT_3.one)) (XREAL_0.sub_isReal (nRoot_isReal K b) one_isReal) hpALR hcab_le hKlt)
    rwa [XCMPLX_0.mul_comm (rc (COMPLEX1.cabs_isReal (powR b (FUNCT_1.apply s1 m -ᶜ L) -ᶜ FUNCT_3.one))) (rc hALR),
      XCMPLX_1.th87 (rc hp) (rc hALR) (Ne.symm hAL_pos.2)] at hmul_lt
  rcases XXREAL_0.le_connected (re one_isReal) (re ha) with ha1 | ha1
  · exact hge1 a ha ha1 s2 hs2 hc2 happ
  · let b := FUNCT_3.one /ᶜ a
    have hbR := XREAL_0.div_isReal one_isReal ha
    have hb1 : FUNCT_3.one ≤ᵉ b := by
      have h := XREAL_1.th72 one_isReal ha ha ha0.1 ha1; rwa [XCMPLX_1.th60 (rc ha) (Ne.symm ha0.2)] at h
    have hb0 := lt_of_lt_of_le_r zero_isReal one_isReal hbR zero_lt_one hb1
    -- t = 1 / s2 satisfies t.n = b #R (s1.n) and is convergent!
    have hnz : SEQ_1.isNonZero s2 := fun h0 => by
      obtain ⟨n, hn, h0n⟩ := (FUNCT_1.def3 hs2.1.1.2).mp h0
      rw [happ n ((seq_dom hs2) ▸ hn)] at h0n
      exact (th81 ha (realSeq_apply_isReal hs1 ((seq_dom hs2) ▸ hn)) ha0).2 h0n
    -- lim s2 > 0 since s1 is bounded above!
    obtain ⟨M0, hM0R, hM0_abs⟩ := SEQ_2.th13 hs1 hc1
    have hlim2_pos : (∅ : TarskiSet.{u}) <ᵉ SEQ_2.lim s2 :=
      lt_of_lt_of_le_r zero_isReal (powR_isReal a M0) (SEQ_2.lim_isReal hs2 hc2) (th81 ha hM0R ha0)
        (th1 hs2 (powR_isReal a M0) hc2 fun n hn => by
          rw [happ n hn]
          exact th84 ha (realSeq_apply_isReal hs1 hn) hM0R ha0 ha1
            (le_trans_r (realSeq_apply_isReal hs1 hn) (COMPLEX1.cabs_isReal (FUNCT_1.apply s1 n)) hM0R
              (ABSVALUE.th4 (realSeq_apply_isReal hs1 hn)).2 (hM0_abs n ((seq_dom hs1).symm ▸ hn)).1))
    let t := VALUED_1.finv s2
    have ht_seq : SEQ_1.isRealSequence t := SEQ_1.finv_isRealSequence hs2
    have htc := SEQ_2.th21 hs2 hc2 (Ne.symm hlim2_pos.2) hnz
    have ht_app : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply t n = powR b (FUNCT_1.apply s1 n) := fun n hn => by
      rw [VALUED_1.def7_apply ((seq_dom ht_seq).symm ▸ hn), happ n hn, th79 ha (realSeq_apply_isReal hs1 hn) ha0,
        XCMPLX_1.th215 (rc (powR_isReal a (FUNCT_1.apply s1 n)))]
    have htl := hge1 b hbR hb1 t ht_seq htc ht_app
    rw [SEQ_2.th22 hs2 hc2 (Ne.symm hlim2_pos.2) hnz, th79 ha hLR ha0, XCMPLX_1.th215 (rc (powR_isReal a L))] at htl
    exact XCMPLX_1.th201 (rc (SEQ_2.lim_isReal hs2 hc2)) (rc (powR_isReal a L)) htl

/-- `PREPOWER:91`: `a > 0 → (a #R b) #R c = a #R (b * c)`. -/
theorem th91 {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    powR (powR a b) c = powR a (b *ᶜ c) := by
  -- First show (a #R b) #Q q = a #R (b * q) for every rational q!
  have hrat : ∀ q, RAT_1.isRational q → powQ (powR a b) q = powR a (b *ᶜ q) := by
    intro q hq
    obtain ⟨t, ht, htc, htl, _⟩ := th67 hb
    obtain ⟨hs1, hs1_app⟩ := def6 a t
    have hs1_c := th69 ha ht ha0 htc
    have hs1_l : SEQ_2.lim (powQSeq a t) = powR a b := (def7 ha hb ha0 ht htc htl).symm
    obtain ⟨s2, hs2, hs2_app⟩ := mkRealSeq (F := fun n => powQ (FUNCT_1.apply (powQSeq a t) n) q)
      (fun n _ => powQ_isReal _ q)
    -- Also build tq.n = t.n * q, which is a rational sequence converging to b * q!
    obtain ⟨tq, htq, htq_app⟩ := mkRealSeq (F := fun n => FUNCT_1.apply t n *ᶜ q)
      (fun n hn => XREAL_0.mul_isReal (realSeq_apply_isReal ht.1 hn) (rat_isReal hq))
    have htq_rat : isRationalSequence tq := ⟨htq, fun y hy => by
      obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 htq.1.1.2).mp hy
      rw [htq_app n ((seq_dom htq) ▸ hn)]
      exact RAT_1.mul_isRational (ratSeq_apply_isRat ht ((seq_dom htq) ▸ hn)) hq⟩
    have htq_smul : tq = VALUED_1.smul q t := by
      have hdom : RELAT_1.dom (VALUED_1.smul q t) = NUMBERS.NAT := by rw [VALUED_1.def5_dom, seq_dom ht.1]
      refine FUNCT_1.th2 htq.1.1 (VALUED_1.smul_isFunction q t) ((seq_dom htq).trans hdom.symm) fun n hn => ?_
      have hnN := (seq_dom htq) ▸ hn
      rw [htq_app n hnN, VALUED_1.def5_apply (hdom.symm ▸ hnN), XCMPLX_0.mul_comm (rc (realSeq_apply_isReal ht.1 hnN)) (rc (rat_isReal hq))]
    have htqc : COMSEQ_2.isConvergent tq := htq_smul ▸ SEQ_2.th7 (rat_isReal hq) ht.1 htc
    have htql : SEQ_2.lim tq = b *ᶜ q := by
      rw [htq_smul, SEQ_2.th8 (rat_isReal hq) ht.1 htc, htl, XCMPLX_0.mul_comm (rc (rat_isReal hq)) (rc hb)]
    have hs2_eq : s2 = powQSeq a tq := by
      obtain ⟨hptq, hptq_app⟩ := def6 a tq
      refine FUNCT_1.th2 hs2.1.1 hptq.1.1 ((seq_dom hs2).trans (seq_dom hptq).symm) fun n hn => ?_
      have hnN := (seq_dom hs2) ▸ hn
      rw [hs2_app n hnN, hptq_app n hnN, hs1_app n hnN, htq_app n hnN, th59 ha (ratSeq_apply_isRat ht hnN) hq ha0]
    have hs2_c : COMSEQ_2.isConvergent s2 := hs2_eq ▸ th69 ha htq_rat ha0 htqc
    have h89 := th89 hs1 hs2 hq hs1_c hs2_c (hs1_l.symm ▸ th81 ha hb ha0) fun n hn =>
      ⟨by rw [hs1_app n hn]; exact th52 ha (ratSeq_apply_isRat ht hn) ha0, hs2_app n hn⟩
    rw [hs1_l, hs2_eq, ← def7 ha (XREAL_0.mul_isReal hb (rat_isReal hq)) ha0 htq_rat htqc htql] at h89
    exact h89.symm
  -- Now pick rational sequence s → c, apply th90 to b * s → b * c!
  obtain ⟨s, hs, hsc, hsl, _⟩ := th67 hc
  rw [def7 (powR_isReal a b) hc (th81 ha hb ha0) hs hsc hsl]
  let bs := VALUED_1.smul b s
  have hbs_seq : SEQ_1.isRealSequence bs := SEQ_1.smul_isRealSequence hb hs.1
  have hbsc : COMSEQ_2.isConvergent bs := SEQ_2.th7 hb hs.1 hsc
  have hbsl : SEQ_2.lim bs = b *ᶜ c := by rw [SEQ_2.th8 hb hs.1 hsc, hsl]
  rw [← hbsl]
  exact th90 ha hbs_seq (def6 (powR a b) s).1 ha0 hbsc (th69 (powR_isReal a b) hs (th81 ha hb ha0) hsc) fun n hn => by
    rw [(def6 (powR a b) s).2 n hn, hrat (FUNCT_1.apply s n) (ratSeq_apply_isRat hs hn),
      VALUED_1.def5_apply ((seq_dom hbs_seq).symm ▸ hn)]

-- ============================================================================
-- Addenda (Th92–Th100)
-- ============================================================================

/-- `PREPOWER:92`: `r > 0 ∧ u > 0 → ∃ k ∈ NAT, u / (2 |^ k) ≤ r`. -/
theorem th92 {r u : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hu : XREAL_0.isReal u)
    (hr0 : (∅ : TarskiSet.{u}) <ᵉ r) (_hu0 : (∅ : TarskiSet.{u}) <ᵉ u) :
    ∃ k, k ∈ NUMBERS.NAT ∧ u /ᶜ NEWTON.pow XCMPLX_1.two k ≤ᵉ r := by
  have hle_pow2 : ∀ k, ORDINAL1.isNatural k → k ≤ᵉ NEWTON.pow XCMPLX_1.two k := by
    intro k hk
    refine NAT_1.sch_NatInd (P := fun m => m ≤ᵉ NEWTON.pow XCMPLX_1.two m) ?_ ?_ k hk
    · rw [NEWTON.th4]; exact zero_lt_one.1
    · intro m hm ih
      rw [NEWTON.th6 (rc two_isReal) hm, XCMPLX_0.mul_comm (rc (pow_isReal two_isReal hm)) (rc two_isReal),
        XCMPLX_1.th11 (rc (pow_isReal two_isReal hm))]
      have h1 : m +ᶜ FUNCT_3.one ≤ᵉ NEWTON.pow XCMPLX_1.two m +ᶜ FUNCT_3.one :=
        XREAL_1.th7 (nat_isReal hm) (pow_isReal two_isReal hm) one_isReal one_isReal ih (XXREAL_0.le_refl (re one_isReal))
      have h2 : NEWTON.pow XCMPLX_1.two m +ᶜ FUNCT_3.one ≤ᵉ NEWTON.pow XCMPLX_1.two m +ᶜ NEWTON.pow XCMPLX_1.two m :=
        XREAL_1.th7 (pow_isReal two_isReal hm) (pow_isReal two_isReal hm) one_isReal (pow_isReal two_isReal hm)
          (XXREAL_0.le_refl (re (pow_isReal two_isReal hm))) (th11 two_isReal hm (two_eq_one_add_one ▸ NAT_1.th11 one_isNatural one_isNatural))
      exact le_trans_r (XREAL_0.add_isReal (nat_isReal hm) one_isReal) (XREAL_0.add_isReal (pow_isReal two_isReal hm) one_isReal)
        (XREAL_0.add_isReal (pow_isReal two_isReal hm) (pow_isReal two_isReal hm)) h1 h2
  obtain ⟨n, hn, hngt⟩ := SEQ_4.th3 (XREAL_0.div_isReal hu hr)
  refine ⟨n, nat_mem_NAT hn, ?_⟩
  have h2n_gt : u /ᶜ r <ᵉ NEWTON.pow XCMPLX_1.two n :=
    lt_of_lt_of_le_r (XREAL_0.div_isReal hu hr) (nat_isReal hn) (pow_isReal two_isReal hn) hngt (hle_pow2 n hn)
  have h2n_pos : (∅ : TarskiSet.{u}) <ᵉ NEWTON.pow XCMPLX_1.two n :=
    th6 two_isReal hn (two_eq_one_add_one ▸ lt_trans_r zero_isReal one_isReal (XREAL_0.add_isReal one_isReal one_isReal) zero_lt_one (XREAL_1.th29 one_isReal one_isReal zero_lt_one))
  have h1 := XREAL_1.th68 (XREAL_0.div_isReal hu hr) (pow_isReal two_isReal hn) hr hr0 h2n_gt
  rw [XCMPLX_1.th87 (rc hu) (rc hr) (Ne.symm hr0.2)] at h1
  have h2 := XREAL_1.th74 hu (XREAL_0.mul_isReal (pow_isReal two_isReal hn) hr) (pow_isReal two_isReal hn) h2n_pos h1
  rw [XCMPLX_0.mul_comm (rc (pow_isReal two_isReal hn)) (rc hr), ← XCMPLX_1.th89 (rc hr) (rc (pow_isReal two_isReal hn)) (Ne.symm h2n_pos.2)] at h2
  exact h2.1

/-- `PREPOWER:93`: `k ≥ n ∧ r ≥ 1 → r |^ k ≥ r |^ n`. -/
theorem th93 {k n r : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n)
    (hr : XREAL_0.isReal r) (hkn : n ≤ᵉ k) (hr1 : FUNCT_3.one ≤ᵉ r) :
    NEWTON.pow r n ≤ᵉ NEWTON.pow r k := by
  obtain ⟨m, hm, hkm⟩ := NAT_1.th10 hn hk hkn
  rw [hkm, NEWTON.th8 (rc hr) hn hm]
  have h := XREAL_1.th64 one_isReal (pow_isReal hr hm) (pow_isReal hr hn) (th11 hr hm hr1) (th6 hr hn (lt_of_lt_of_le_r zero_isReal one_isReal hr zero_lt_one hr1)).1
  rwa [one_mul_r (pow_isReal hr hn), XCMPLX_0.mul_comm (rc (pow_isReal hr hm)) (rc (pow_isReal hr hn))] at h

/-- `PREPOWER:94` (`Th94`): `n divides m ∧ n divides l → n divides (m - l)` (as integers). -/
theorem th94 {n m l : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (hl : ORDINAL1.isNatural l) (hnm : INT_1.divides n m) (hnl : INT_1.divides n l) :
    INT_1.divides n (m -ᶜ l) :=
  INT_2.divides_sub (nat_isInt hn) (nat_isInt hm) (nat_isInt hl) hnm hnl

/-- `PREPOWER:95`: for natural `m, n`, `m divides n` (natural witness) iff `m divides n` (in `INT`). -/
theorem th95 {m n : TarskiSet.{u}} (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    (∃ t, ORDINAL1.isNatural t ∧ n = m *ᶜ t) ↔ INT_1.divides m n :=
  (NAT_D.def3 hm hn).symm

/-- `PREPOWER:96` (`Th96`): `m gcd n = m gcd |n - m|`. -/
theorem th96 {m n : TarskiSet.{u}} (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    INT_2.gcd m n = INT_2.gcd m (COMPLEX1.cabs (n -ᶜ m)) := by
  let x := INT_2.gcd m n; let y := INT_2.gcd m (COMPLEX1.cabs (n -ᶜ m))
  have hnmI := INT_1.sub_isInteger (nat_isInt hn) (nat_isInt hm)
  have hnmR := int_isReal hnmI
  have habsN := abs_int_isNatural hnmI
  have hxN := mem_NAT_nat (NAT_D.gcd_mem_NAT m n)
  have hyN := mem_NAT_nat (NAT_D.gcd_mem_NAT m (COMPLEX1.cabs (n -ᶜ m)))
  obtain ⟨hxm, hxn, hx_max⟩ := (NAT_D.def5 hm hn hxN).mp rfl
  obtain ⟨hym, hya, hy_max⟩ := (NAT_D.def5 hm habsN hyN).mp rfl
  rcases XXREAL_0.le_connected (re zero_isReal) (re hnmR) with hge0 | hle0
  · have hnmN := mem_NAT_nat (INT_1.th3 hnmI hge0)
    have habs_eq : COMPLEX1.cabs (n -ᶜ m) = n -ᶜ m := COMPLEX1.th43 hnmR hge0
    have hya' : INT_1.divides y (n -ᶜ m) := habs_eq ▸ hya
    have hyn : INT_1.divides y n := by
      have h := NAT_D.th8 hyN hnmN hm hya' hym
      rwa [sub_add_c (nat_isReal hn) (nat_isReal hm)] at h
    have hyx : INT_1.divides y x := hx_max y hyN hym hyn
    have hxa : INT_1.divides x (COMPLEX1.cabs (n -ᶜ m)) := by
      rw [habs_eq]; exact th94 hxN hn hm hxn hxm
    have hxy : INT_1.divides x y := hy_max x hxN hxm hxa
    exact NAT_D.th5 hxN hyN hxy hyx
  · have habs_eq : COMPLEX1.cabs (n -ᶜ m) = m -ᶜ n := by
      rw [COMPLEX1.th70 hnmR hle0, XCMPLX_1.th142 (rc (nat_isReal hn)) (rc (nat_isReal hm))]
    have hmnN : ORDINAL1.isNatural (m -ᶜ n) := habs_eq ▸ habsN
    have hya' : INT_1.divides y (m -ᶜ n) := habs_eq ▸ hya
    have hyn : INT_1.divides y n := by
      have h1 : INT_1.divides y ((m -ᶜ n) -ᶜ m) := th94 hyN hmnN hm hya' hym
      have heq : (m -ᶜ n) -ᶜ m = -ᶜ n := by
        rw [XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_0.add_comm (rc (nat_isReal hm)) (rc (XREAL_0.neg_isReal (nat_isReal hn))),
          ← XCMPLX_1.th1 (rc (XREAL_0.neg_isReal (nat_isReal hn))) (rc (nat_isReal hm)) (rc (XREAL_0.neg_isReal (nat_isReal hm))),
          XCMPLX_0.def6 (rc (nat_isReal hm)), add_zero_r (XREAL_0.neg_isReal (nat_isReal hn))]
      rw [heq] at h1
      exact (INT_2.th10 (nat_isInt hyN) (nat_isInt hn)).1.mpr h1
    have hyx : INT_1.divides y x := hx_max y hyN hym hyn
    have hxa : INT_1.divides x (COMPLEX1.cabs (n -ᶜ m)) := by
      rw [habs_eq]; exact th94 hxN hm hn hxm hxn
    have hxy : INT_1.divides x y := hy_max x hxN hxm hxa
    exact NAT_D.th5 hxN hyN hxy hyx

/-- `PREPOWER:97`: for integers `a ≥ 0, b ≥ 0`, `a gcd b = a gcd (b - a)`. -/
theorem th97 {a b : TarskiSet.{u}} (ha : INT_1.isInteger a) (hb : INT_1.isInteger b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) :
    INT_2.gcd a b = INT_2.gcd a (b -ᶜ a) := by
  have haN := mem_NAT_nat (INT_1.th3 ha ha0); have hbN := mem_NAT_nat (INT_1.th3 hb hb0)
  have h1 := INT_2.th34 ha hb
  have h2 := INT_2.th34 ha (INT_1.sub_isInteger hb ha)
  rw [h1, h2, COMPLEX1.th43 (int_isReal ha) ha0, COMPLEX1.th43 (int_isReal hb) hb0]
  exact th96 haN hbN

/-- `PREPOWER:98`: `a ≥ 0 → a #Z l ≥ 0`. -/
theorem th98 {a l : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hl : INT_1.isInteger l)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) : (∅ : TarskiSet.{u}) ≤ᵉ powZ a l := by
  by_cases ha_eq : a = ∅
  · rw [ha_eq]; unfold powZ
    have hpow0 : (∅ : TarskiSet.{u}) ≤ᵉ NEWTON.pow (∅ : TarskiSet.{u}) (COMPLEX1.cabs l) := by
      rcases NAT_1.th6 (abs_int_isNatural hl) with h0 | ⟨j, hj, hj_eq⟩
      · rw [h0, NEWTON.th4]; exact zero_lt_one.1
      · have h1j : FUNCT_3.one ≤ᵉ COMPLEX1.cabs l := by
          rw [hj_eq, XCMPLX_0.add_comm (rc (nat_isReal hj)) (rc one_isReal)]; exact NAT_1.th11 one_isNatural hj
        rw [NEWTON.th11 (abs_int_isNatural hl) h1j]; exact XXREAL_0.le_refl (re zero_isReal)
    by_cases h : (∅ : TarskiSet.{u}) ≤ᵉ l
    · rw [ite_eq_left h]; exact hpow0
    · rw [ite_eq_right h, ← XCMPLX_1.th215 (rc (pow_isReal zero_isReal (abs_int_isNatural hl)))]
      exact XREAL_1.th136 one_isReal (pow_isReal zero_isReal (abs_int_isNatural hl)) zero_lt_one.1 hpow0
  · exact (th39 ha hl ⟨ha0, Ne.symm ha_eq⟩).1

/-- `PREPOWER:99`: `a > 0 → a #Q l = a #Z l` for every integer `l`. -/
theorem th99 {a l : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hl : INT_1.isInteger l)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) : powQ a l = powZ a l := by
  unfold powQ
  obtain ⟨hd, hn⟩ := RAT_1.th17 hl
  rw [hd, hn, th21 (powZ_isReal ha hl) (th39 ha hl ha0).1]

/-- `PREPOWER:100`: `l ≠ 0 → 0 #Z l = 0`. -/
theorem th100 {l : TarskiSet.{u}} (hl : INT_1.isInteger l) (hl0 : l ≠ ∅) :
    powZ ∅ l = ∅ := by
  have habsN := abs_int_isNatural hl
  have habs_ne0 : COMPLEX1.cabs l ≠ ∅ := fun h => hl0 (COMPLEX1.th45 (rc (int_isReal hl)) h)
  have h1abs : FUNCT_3.one ≤ᵉ COMPLEX1.cabs l := by
    rcases NAT_1.th6 habsN with h0 | ⟨j, hj, hj_eq⟩
    · exact (habs_ne0 h0).elim
    · rw [hj_eq, XCMPLX_0.add_comm (rc (nat_isReal hj)) (rc one_isReal)]; exact NAT_1.th11 one_isNatural hj
  have hpow0 : NEWTON.pow (∅ : TarskiSet.{u}) (COMPLEX1.cabs l) = ∅ := NEWTON.th11 habsN h1abs
  unfold powZ
  by_cases h : (∅ : TarskiSet.{u}) ≤ᵉ l
  · rw [ite_eq_left h, hpow0]
  · rw [ite_eq_right h, hpow0, XCMPLX_0.inv_zero]

end PREPOWER
