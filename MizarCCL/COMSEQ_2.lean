module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ORDINAL1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.COMPLEX1
public import MizarCCL.VALUED_0
public import MizarCCL.VALUED_1
public import MizarCCL.COMSEQ_1

/-!
# COMSEQ_2 — Convergent Complex Sequences

Mizar Mathematical Library article `COMSEQ_2` (index 84).
Translates all 6 definitions (`conj` / `def1`, redef `def2`, `isBounded` / `def3`,
redef `def4`, `isConvergent` / `def5`, `lim` / `def6`), all 31 active theorems
(`th1`–`th10`, `th12`, `th14`, `th16`, `th18`, `th20`, `th22`, `th24`,
`th26`, `th28`, `th30`, `th32`–`th35`, `th37`–`th39`, `th41`–`th43`, `th45`;
14 canceled in MML: `th11`, `th13`, `th15`, `th17`, `th19`, `th21`, `th23`,
`th25`, `th27`, `th29`, `th31`, `th36`, `th40`, `th44`), and all cluster
registrations.
-/

@[expose] public section

namespace COMSEQ_2

open TarskiSet TARSKI

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ" => XCMPLX_0.neg
local postfix:80 "⁻¹ᶜ" => XCMPLX_0.inv
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Private arithmetic & sequence helpers -/

private theorem eq_of_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem NAT_ne_empty : (NUMBERS.NAT : TarskiSet.{u}) ≠ ∅ := fun h0 =>
  (XBOOLE_0.empty_iff ∅).mp (h0 ▸ NUMBERS.zero_mem_NAT)

private theorem COMPLEX_ne_empty : (NUMBERS.COMPLEX : TarskiSet.{u}) ≠ ∅ := fun h0 => by
  have hmem : (∅ : TarskiSet.{u}) ∈ NUMBERS.COMPLEX := XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL ∅ NUMBERS.zero_mem_NAT)
  rw [h0] at hmem; exact (XBOOLE_0.empty_iff ∅).mp hmem

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ :=
  eq_of_sub
    (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx))
    (fun x hx => by
      rcases (XBOOLE_0.def3 _ _ x).mp hx with h0 | h1
      · exact ((XBOOLE_0.empty_iff x).mp h0).elim
      · exact h1)

private theorem isNatural_iff_mem_NAT {n : TarskiSet.{u}} :
    ORDINAL1.isNatural n ↔ n ∈ NUMBERS.NAT := Iff.rfl

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  NUMBERS.zero_mem_NAT

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [isNatural_iff_mem_NAT, one_eq_succ_zero]
  exact (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1

private theorem two_isNatural : ORDINAL1.isNatural (FUNCT_3.one +ᶜ FUNCT_3.one : TarskiSet.{u}) :=
  NAT_1.add_isNatural one_isNatural one_isNatural

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  NUMBERS.NAT_sub_REAL n hn

private theorem real_isExtReal {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) : XXREAL_0.isExtReal r :=
  XREAL_0.real_isExtReal hr

private theorem real_isComplex {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) : XCMPLX_0.isComplex r :=
  XREAL_0.real_isComplex hr

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XXREAL_0.isExtReal n :=
  real_isExtReal (nat_isReal hn)

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XCMPLX_0.isComplex n :=
  real_isComplex (nat_isReal hn)

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := nat_isReal zero_isNatural
private theorem zero_isExtReal : XXREAL_0.isExtReal (∅ : TarskiSet.{u}) := real_isExtReal zero_isReal
private theorem zero_isComplex : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) := real_isComplex zero_isReal
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := nat_isReal one_isNatural
private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) := nat_isComplex one_isNatural

private noncomputable def two : TarskiSet.{u} := FUNCT_3.one +ᶜ FUNCT_3.one

private theorem two_isReal : XREAL_0.isReal (two : TarskiSet.{u}) := nat_isReal two_isNatural
private theorem two_isComplex : XCMPLX_0.isComplex (two : TarskiSet.{u}) := nat_isComplex two_isNatural

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one := by
  refine ⟨NAT_1.th2 one_isNatural, fun h0 => ?_⟩
  have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by rw [one_eq_succ_zero]; exact ORDINAL1.th6 ∅
  exact (XBOOLE_0.empty_iff ∅).mp (h0.symm ▸ hmem)


private theorem add_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a +ᶜ ∅ = a := by
  have h := XCMPLX_1.th17 ha ha
  have h0 : a -ᶜ a = ∅ := by rw [XCMPLX_0.def8]; exact XCMPLX_0.def6 ha
  rw [h0] at h
  have hneg0 : XCMPLX_0.neg (∅ : TarskiSet.{u}) = ∅ :=
    XCMPLX_1.th3 zero_isComplex (XCMPLX_0.neg_isComplex zero_isComplex) (XCMPLX_0.def6 zero_isComplex).symm
  rw [XCMPLX_0.def8, hneg0] at h; exact h.symm

private theorem zero_add_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : (∅ : TarskiSet.{u}) +ᶜ a = a := by
  rw [XCMPLX_0.add_comm zero_isComplex ha]; exact add_zero_c ha

private theorem mul_one_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a *ᶜ FUNCT_3.one = a := by
  have hneg1 := XCMPLX_0.neg_isComplex one_isComplex
  rw [XCMPLX_0.mul_comm ha one_isComplex, ← XCMPLX_0.neg_involutive one_isComplex,
      ← XCMPLX_1.th179 hneg1, ← XCMPLX_1.th4 hneg1 hneg1 ha,
      XCMPLX_1.th179 ha, XCMPLX_1.th179 (XCMPLX_0.neg_isComplex ha), XCMPLX_0.neg_involutive ha]

private theorem one_mul_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_comm one_isComplex ha]; exact mul_one_c ha


private theorem mul_inv_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (ha0 : a ≠ ∅) :
    a *ᶜ a⁻¹ᶜ = FUNCT_3.one := by
  rw [← XCMPLX_1.th215 ha]; exact XCMPLX_1.th106 ha ha0

private theorem zero_mul_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : (∅ : TarskiSet.{u}) *ᶜ a = ∅ := by
  have h := XCMPLX_1.th8 ha zero_isComplex zero_isComplex
  rw [add_zero_c zero_isComplex, XCMPLX_0.mul_comm ha zero_isComplex] at h
  have hc := XCMPLX_0.mul_isComplex zero_isComplex ha
  have hsub : ((∅ : TarskiSet.{u}) *ᶜ a +ᶜ (∅ : TarskiSet.{u}) *ᶜ a) -ᶜ ((∅ : TarskiSet.{u}) *ᶜ a) =
      ((∅ : TarskiSet.{u}) *ᶜ a) -ᶜ ((∅ : TarskiSet.{u}) *ᶜ a) := by rw [← h]
  rw [← XCMPLX_1.th26 hc hc, XCMPLX_0.def8, XCMPLX_0.def6 hc] at hsub
  exact hsub

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ two := by
  have h := XREAL_1.th8 zero_isReal one_isReal zero_isReal one_isReal zero_lt_one zero_lt_one.1
  have h00 : (∅ : TarskiSet.{u}) +ᶜ ∅ = ∅ := add_zero_c zero_isComplex
  rw [h00] at h; exact h

private theorem two_ne_zero : (two : TarskiSet.{u}) ≠ ∅ := fun h => zero_lt_two.2 h.symm

private theorem sub_zero_eq {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a -ᶜ ∅ = a := by
  have hneg0 : XCMPLX_0.neg (∅ : TarskiSet.{u}) = ∅ :=
    XCMPLX_1.th3 zero_isComplex (XCMPLX_0.neg_isComplex zero_isComplex) (XCMPLX_0.def6 zero_isComplex).symm
  rw [XCMPLX_0.def8, hneg0, add_zero_c ha]

private theorem half_pos {p : TarskiSet.{u}} (hp : XREAL_0.isReal p) (hp0 : (∅ : TarskiSet.{u}) <ᵉ p) :
    (∅ : TarskiSet.{u}) <ᵉ p /ᶜ two :=
  XREAL_1.th139 hp two_isReal hp0 zero_lt_two

private theorem half_add_half {p : TarskiSet.{u}} (hp : XREAL_0.isReal p) :
    (p /ᶜ two) +ᶜ (p /ᶜ two) = p := by
  have hc := real_isComplex hp
  have h2 := two_isComplex
  have h1 : (p /ᶜ two) +ᶜ (p /ᶜ two) = (p /ᶜ two) *ᶜ two := by
    change (p /ᶜ two) +ᶜ (p /ᶜ two) = (p /ᶜ two) *ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one)
    rw [XCMPLX_1.th8 (XCMPLX_0.div_isComplex hc h2) one_isComplex one_isComplex,
        mul_one_c (XCMPLX_0.div_isComplex hc h2)]
  rw [h1, XCMPLX_1.th87 hc h2 two_ne_zero]

private theorem add_lt_add_right {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) : a +ᶜ c <ᵉ b +ᶜ c :=
  ⟨(XREAL_1.th6 ha hb hc).mp hab.1,
   fun heq => hab.2 (XCMPLX_1.th2 (real_isComplex ha) (real_isComplex hb) (real_isComplex hc) heq)⟩

private theorem lt_of_add_lt_add_right {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : a +ᶜ c <ᵉ b +ᶜ c) : a <ᵉ b :=
  ⟨(XREAL_1.th6 ha hb hc).mpr h.1, fun heq => h.2 (heq ▸ rfl)⟩

private theorem lt_of_le_of_lt {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 (real_isExtReal ha) (real_isExtReal hb) (real_isExtReal hc) hab hbc.1,
   fun heq => hbc.2 (XXREAL_0.th1 (real_isExtReal hb) (real_isExtReal hc) hbc.1 (heq ▸ hab))⟩

private theorem lt_of_lt_of_le {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hbc : b ≤ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 (real_isExtReal ha) (real_isExtReal hb) (real_isExtReal hc) hab.1 hbc,
   fun heq => hab.2 (XXREAL_0.th1 (real_isExtReal ha) (real_isExtReal hb) hab.1 (heq.symm ▸ hbc))⟩

private theorem lt_trans {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  lt_of_lt_of_le ha hb hc hab hbc.1


private theorem const_isComplexSequence {c : TarskiSet.{u}} (hc : XCMPLX_0.isComplex c) :
    COMSEQ_1.isComplexSequence (FUNCOP_1.mapsTo NUMBERS.NAT c) :=
  (COMSEQ_1.th1 (FUNCOP_1.mapsTo_isFunction NUMBERS.NAT c)).mpr
    ⟨(FUNCOP_1.th13 _ _).1, fun x hx => by rw [FUNCOP_1.th7 hx]; exact hc⟩

private theorem cabs_isReal (z : TarskiSet.{u}) : XREAL_0.isReal (COMPLEX1.cabs z) :=
  COMPLEX1.cabs_isReal z

private theorem cabs_isComplex (z : TarskiSet.{u}) : XCMPLX_0.isComplex (COMPLEX1.cabs z) :=
  real_isComplex (cabs_isReal z)

private theorem fadd_apply {s1 s2 n : TarskiSet.{u}}
    (h1 : COMSEQ_1.isComplexSequence s1) (h2 : COMSEQ_1.isComplexSequence s2) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fadd s1 s2) n = FUNCT_1.apply s1 n +ᶜ FUNCT_1.apply s2 n :=
  VALUED_1.def1_apply (COMSEQ_1.isComplexSequence_dom (COMSEQ_1.fadd_isComplexSequence h1 h2) ▸ hn)

private theorem fmul_apply {s1 s2 n : TarskiSet.{u}}
    (h1 : COMSEQ_1.isComplexSequence s1) (h2 : COMSEQ_1.isComplexSequence s2) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fmul s1 s2) n = FUNCT_1.apply s1 n *ᶜ FUNCT_1.apply s2 n :=
  VALUED_1.def4_apply (COMSEQ_1.isComplexSequence_dom (COMSEQ_1.fmul_isComplexSequence h1 h2) ▸ hn)

private theorem smul_apply {r s n : TarskiSet.{u}}
    (hr : XCMPLX_0.isComplex r) (hs : COMSEQ_1.isComplexSequence s) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.smul r s) n = r *ᶜ FUNCT_1.apply s n :=
  VALUED_1.def5_apply (COMSEQ_1.isComplexSequence_dom (COMSEQ_1.smul_isComplexSequence hr hs) ▸ hn)

private theorem fneg_apply {s n : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence s) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fneg s) n = -ᶜ (FUNCT_1.apply s n) := by
  have hneg1 : XCMPLX_0.isComplex (-ᶜ (FUNCT_3.one : TarskiSet.{u})) := XCMPLX_0.neg_isComplex one_isComplex
  rw [VALUED_1.fneg, smul_apply hneg1 hs hn]
  exact XCMPLX_1.th179 (COMSEQ_1.isComplexSequence_apply_isComplex hs)

private theorem finv_apply {s n : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence s) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.finv s) n = (FUNCT_1.apply s n)⁻¹ᶜ :=
  VALUED_1.def7_apply (COMSEQ_1.isComplexSequence_dom (COMSEQ_1.finv_isComplexSequence hs) ▸ hn)

/-! ## Preliminaries (`th1`–`th2`) -/

/-- `COMSEQ_2:1` (`Th1`) — For `g ≠ 0` and `r ≠ 0`, `|g⁻¹ - r⁻¹| = |g - r| / (|g| * |r|)`. -/
theorem th1 {g r : TarskiSet.{u}} (hg : XCMPLX_0.isComplex g) (hr : XCMPLX_0.isComplex r)
    (hg0 : g ≠ ∅) (hr0 : r ≠ ∅) :
    COMPLEX1.cabs (g⁻¹ᶜ -ᶜ r⁻¹ᶜ) = COMPLEX1.cabs (g -ᶜ r) /ᶜ (COMPLEX1.cabs g *ᶜ COMPLEX1.cabs r) := by
  have h1 : g⁻¹ᶜ -ᶜ r⁻¹ᶜ = (r -ᶜ g) /ᶜ (g *ᶜ r) := by
    have hinvg : g⁻¹ᶜ = FUNCT_3.one /ᶜ g := (XCMPLX_1.th215 hg).symm
    have hinvr : r⁻¹ᶜ = FUNCT_3.one /ᶜ r := (XCMPLX_1.th215 hr).symm
    rw [hinvg, hinvr, XCMPLX_1.th130 one_isComplex hg one_isComplex hr hg0 hr0,
        one_mul_c hr, one_mul_c hg]
  rw [h1, ← COMPLEX1.th67 (XCMPLX_0.sub_isComplex hr hg) (XCMPLX_0.mul_isComplex hg hr),
      COMPLEX1.th60 hr hg, COMPLEX1.th65 hg hr]

/-- `COMSEQ_2:2` (`Th2`) — For every `n ∈ NAT`, there exists `r > 0` bounding `|s.m| < r` for all `m ≤ n`. -/
theorem th2 {s n : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) (hn : n ∈ NUMBERS.NAT) :
    ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
      ∀ m, m ∈ NUMBERS.NAT → m ≤ᵉ n → COMPLEX1.cabs (FUNCT_1.apply s m) <ᵉ r := by
  refine NAT_1.sch_Ind
    (fun k => ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
      ∀ m, m ∈ NUMBERS.NAT → m ≤ᵉ k → COMPLEX1.cabs (FUNCT_1.apply s m) <ᵉ r) ?_ ?_ n (hn)
  · refine ⟨COMPLEX1.cabs (FUNCT_1.apply s ∅) +ᶜ FUNCT_3.one,
      XREAL_0.add_isReal (cabs_isReal _) one_isReal, ?_, ?_⟩
    · have h0 := COMPLEX1.th46 (COMSEQ_1.isComplexSequence_apply_isComplex hs (n := ∅))
      have ha : (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one ≤ᵉ COMPLEX1.cabs (FUNCT_1.apply s ∅) +ᶜ FUNCT_3.one :=
        (XREAL_1.th6 zero_isReal (cabs_isReal _) one_isReal).mp h0
      rw [zero_add_c one_isComplex] at ha
      exact lt_of_lt_of_le zero_isReal one_isReal (XREAL_0.add_isReal (cabs_isReal _) one_isReal) zero_lt_one ha
    · intro m hm hm0
      have hmeq : m = ∅ := XXREAL_0.th1 (nat_isExtReal (hm)) zero_isExtReal hm0
        (NAT_1.th2 (hm))
      subst hmeq
      exact XREAL_1.th29 one_isReal (cabs_isReal (FUNCT_1.apply s ∅)) zero_lt_one
  · rintro k hk ⟨r, hr, hr0, hbound⟩
    let r' := r +ᶜ COMPLEX1.cabs (FUNCT_1.apply s (k +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one
    have hck1 := cabs_isReal (FUNCT_1.apply s (k +ᶜ FUNCT_3.one))
    have hck1_ge0 := COMPLEX1.th46 (COMSEQ_1.isComplexSequence_apply_isComplex hs (n := k +ᶜ FUNCT_3.one))
    have hrc : XREAL_0.isReal (r +ᶜ COMPLEX1.cabs (FUNCT_1.apply s (k +ᶜ FUNCT_3.one))) :=
      XREAL_0.add_isReal hr hck1
    have hr' : XREAL_0.isReal r' := XREAL_0.add_isReal hrc one_isReal
    have hr_le_rc : r ≤ᵉ r +ᶜ COMPLEX1.cabs (FUNCT_1.apply s (k +ᶜ FUNCT_3.one)) := by
      have h := (XREAL_1.th6 zero_isReal hck1 hr).mp hck1_ge0
      rw [zero_add_c (real_isComplex hr),
          XCMPLX_0.add_comm (real_isComplex hck1) (real_isComplex hr)] at h
      exact h
    have hrc_lt_r' : r +ᶜ COMPLEX1.cabs (FUNCT_1.apply s (k +ᶜ FUNCT_3.one)) <ᵉ r' :=
      XREAL_1.th29 one_isReal hrc zero_lt_one
    have hr_lt_r' : r <ᵉ r' := lt_of_le_of_lt hr hrc hr' hr_le_rc hrc_lt_r'
    have hck1_le_rc : COMPLEX1.cabs (FUNCT_1.apply s (k +ᶜ FUNCT_3.one)) ≤ᵉ
        r +ᶜ COMPLEX1.cabs (FUNCT_1.apply s (k +ᶜ FUNCT_3.one)) := by
      have h := (XREAL_1.th6 zero_isReal hr hck1).mp hr0.1
      rw [zero_add_c (real_isComplex hck1)] at h
      exact h
    refine ⟨r', hr', lt_trans zero_isReal hr hr' hr0 hr_lt_r', fun m hm hmle => ?_⟩
    by_cases hmeq : m = k +ᶜ FUNCT_3.one
    · subst hmeq
      exact lt_of_le_of_lt hck1 hrc hr' hck1_le_rc hrc_lt_r'
    · have hmlt : m <ᵉ k +ᶜ FUNCT_3.one := ⟨hmle, hmeq⟩
      have hmk : m ≤ᵉ k := (NAT_1.th13 (hm) hk).mp hmlt
      exact lt_trans (cabs_isReal _) hr hr' (hbound m hm hmk) hr_lt_r'

/-! ## Conjugate Sequences (`def1`, `def2`, registrations, `th3`–`th7`) -/

/-- `COMSEQ_2:def 1` — Pointwise complex conjugate `f*'` of a complex-valued function `f`. -/
noncomputable def conj (f : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom f) (fun c => COMPLEX1.conj (FUNCT_1.apply f c))

theorem conj_isFunction (f : TarskiSet.{u}) : FUNCT_1.isFunction (conj f) :=
  VALUED_1.mkFun_isFunction _ _

theorem conj_dom (f : TarskiSet.{u}) : RELAT_1.dom (conj f) = RELAT_1.dom f :=
  VALUED_1.mkFun_dom _ _

theorem conj_apply {f c : TarskiSet.{u}} (hc : c ∈ RELAT_1.dom f) :
    FUNCT_1.apply (conj f) c = COMPLEX1.conj (FUNCT_1.apply f c) :=
  VALUED_1.mkFun_apply hc

theorem conj_isComplexValued {f : TarskiSet.{u}} (_hf : FUNCT_1.isFunction f)
    (hfc : VALUED_0.isComplexValued f) : VALUED_0.isComplexValued (conj f) := by
  intro y hy
  obtain ⟨c, hc⟩ := (RELAT_1.rng_iff (conj f) y).mp hy
  have hcd : c ∈ RELAT_1.dom (conj f) := (RELAT_1.dom_iff (conj f) c).mpr ⟨y, hc⟩
  have hcdf : c ∈ RELAT_1.dom f := conj_dom f ▸ hcd
  have hy_eq : y = FUNCT_1.apply (conj f) c := (conj_isFunction f).2 c y _ hc (FUNCT_1.apply_spec hcd)
  rw [hy_eq, conj_apply hcdf]
  have hfc_apply : XCMPLX_0.isComplex (FUNCT_1.apply f c) :=
    (hfc _ ((RELAT_1.rng_iff f _).mpr ⟨c, FUNCT_1.apply_spec hcdf⟩))
  exact COMPLEX1.conj_mem_COMPLEX hfc_apply

/-- `COMSEQ_2:def 1` characterization. -/
theorem def1 {f it : TarskiSet.{u}} (hit : FUNCT_1.isFunction it) :
    it = conj f ↔ RELAT_1.dom it = RELAT_1.dom f ∧
      ∀ c, c ∈ RELAT_1.dom it → FUNCT_1.apply it c = COMPLEX1.conj (FUNCT_1.apply f c) := by
  constructor
  · rintro rfl; exact ⟨conj_dom f, fun c hc => conj_apply (conj_dom f ▸ hc)⟩
  · rintro ⟨hdom, happ⟩
    exact FUNCT_1.th2 hit (conj_isFunction f) (hdom.trans (conj_dom f).symm)
      (fun c hc => (happ c hc).trans (conj_apply (hdom ▸ hc)).symm)

theorem conj_isFunctionOf {C f : TarskiSet.{u}} (_hC : C ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f C NUMBERS.COMPLEX) :
    FUNCT_2.isFunctionOf (conj f) C NUMBERS.COMPLEX := by
  have hdomf : RELAT_1.dom f = C := hf.2.1 COMPLEX_ne_empty
  have hdom : RELAT_1.dom (conj f) = C := (conj_dom f).trans hdomf
  have hval : VALUED_0.isComplexValued f := fun y hy => by obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff f y).mp hy; exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2
  have hcv := conj_isComplexValued hf.1.1 hval
  have hrel : RELSET_1.isRelationOf (conj f) C NUMBERS.COMPLEX := fun z hz => by
    obtain ⟨a, b, rfl⟩ := (conj_isFunction f).1 z hz
    exact ZFMISC_1.th87.mpr ⟨hdom ▸ (RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩,
      hcv b ((RELAT_1.rng_iff _ b).mpr ⟨a, hz⟩)⟩
  exact ⟨⟨conj_isFunction f, hrel⟩, fun _ => hdom, fun h0 => (COMPLEX_ne_empty h0).elim⟩

/-- `COMSEQ_2:def 2` — Redefinition of `f*'` for `f : Function of C, COMPLEX`. -/
theorem def2 {C f it : TarskiSet.{u}} (_hC : C ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f C NUMBERS.COMPLEX)
    (hit : FUNCT_2.isFunctionOf it C NUMBERS.COMPLEX) :
    it = conj f ↔ RELAT_1.dom it = C ∧ ∀ n, n ∈ C → FUNCT_1.apply it n = COMPLEX1.conj (FUNCT_1.apply f n) := by
  have hdomf : RELAT_1.dom f = C := hf.2.1 COMPLEX_ne_empty
  rw [def1 hit.1.1, hdomf]
  constructor
  · rintro ⟨hd, ha⟩; exact ⟨hd, fun n hn => ha n (hd.symm ▸ hn)⟩
  · rintro ⟨hd, ha⟩; exact ⟨hd, fun n hn => ha n (hd ▸ hn)⟩

theorem conj_isComplexSequence {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) :
    COMSEQ_1.isComplexSequence (conj s) :=
  conj_isFunctionOf NAT_ne_empty hs

/-- `COMSEQ_2` registration: `s*'` is `C`-defined and total when `s` is a ManySortedSet of `C`. -/
theorem conj_isCDefined_total {C s : TarskiSet.{u}} (ht : PARTFUN1.isTotal s C) :
    RELAT_1.dom (conj s) ⊆ C ∧ PARTFUN1.isTotal (conj s) C := by
  have h : RELAT_1.dom (conj s) = C := (conj_dom s).trans ht
  exact ⟨fun x hx => h ▸ hx, h⟩

/-- `COMSEQ_2:3` — `s is non-zero → s*' is non-zero`. -/
theorem th3 {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) (hnz : COMSEQ_1.isNonZero s) :
    COMSEQ_1.isNonZero (conj s) := by
  rw [COMSEQ_1.th4 (conj_isComplexSequence hs)]
  intro n hn h0
  rw [conj_apply (COMSEQ_1.isComplexSequence_dom hs ▸ hn)] at h0
  have hsn := COMSEQ_1.isComplexSequence_apply_isComplex hs (n := n)
  have hinv := COMPLEX1.conj_involutive hsn
  rw [h0, COMPLEX1.th28] at hinv
  exact (COMSEQ_1.th4 hs).mp hnz n hn hinv.symm

/-- `COMSEQ_2:4` — `(r (#) s)*' = (r*') (#) (s*')`. -/
theorem th4 {r s : TarskiSet.{u}} (hr : XCMPLX_0.isComplex r) (hs : COMSEQ_1.isComplexSequence s) :
    conj (VALUED_1.smul r s) = VALUED_1.smul (COMPLEX1.conj r) (conj s) := by
  have hL := conj_isComplexSequence (COMSEQ_1.smul_isComplexSequence hr hs)
  have hR := COMSEQ_1.smul_isComplexSequence (COMPLEX1.conj_isComplex hr) (conj_isComplexSequence hs)
  refine (COMSEQ_1.seq_eq_iff hL hR).mpr fun n hn => ?_
  rw [conj_apply (COMSEQ_1.isComplexSequence_dom (COMSEQ_1.smul_isComplexSequence hr hs) ▸ hn),
      smul_apply hr hs hn,
      COMPLEX1.th35 hr (COMSEQ_1.isComplexSequence_apply_isComplex hs),
      smul_apply (COMPLEX1.conj_isComplex hr) (conj_isComplexSequence hs) hn,
      conj_apply (COMSEQ_1.isComplexSequence_dom hs ▸ hn)]

/-- `COMSEQ_2:5` — `(s (#) s9)*' = (s*') (#) (s9*')`. -/
theorem th5 {s s9 : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) (hs9 : COMSEQ_1.isComplexSequence s9) :
    conj (VALUED_1.fmul s s9) = VALUED_1.fmul (conj s) (conj s9) := by
  have hL := conj_isComplexSequence (COMSEQ_1.fmul_isComplexSequence hs hs9)
  have hR := COMSEQ_1.fmul_isComplexSequence (conj_isComplexSequence hs) (conj_isComplexSequence hs9)
  refine (COMSEQ_1.seq_eq_iff hL hR).mpr fun n hn => ?_
  rw [conj_apply (COMSEQ_1.isComplexSequence_dom (COMSEQ_1.fmul_isComplexSequence hs hs9) ▸ hn),
      fmul_apply hs hs9 hn,
      COMPLEX1.th35 (COMSEQ_1.isComplexSequence_apply_isComplex hs) (COMSEQ_1.isComplexSequence_apply_isComplex hs9),
      fmul_apply (conj_isComplexSequence hs) (conj_isComplexSequence hs9) hn,
      conj_apply (COMSEQ_1.isComplexSequence_dom hs ▸ hn),
      conj_apply (COMSEQ_1.isComplexSequence_dom hs9 ▸ hn)]

/-- `COMSEQ_2:6` — `(s*')⁻¹ = (s⁻¹)*'`. -/
theorem th6 {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) :
    VALUED_1.finv (conj s) = conj (VALUED_1.finv s) := by
  have hL := COMSEQ_1.finv_isComplexSequence (conj_isComplexSequence hs)
  have hR := conj_isComplexSequence (COMSEQ_1.finv_isComplexSequence hs)
  refine (COMSEQ_1.seq_eq_iff hL hR).mpr fun n hn => ?_
  have hsn := COMSEQ_1.isComplexSequence_apply_isComplex hs (n := n)
  rw [finv_apply (conj_isComplexSequence hs) hn,
      conj_apply (COMSEQ_1.isComplexSequence_dom hs ▸ hn),
      conj_apply (COMSEQ_1.isComplexSequence_dom (COMSEQ_1.finv_isComplexSequence hs) ▸ hn),
      finv_apply hs hn]
  exact (COMPLEX1.th36 hsn).symm

/-- `COMSEQ_2:7` — `(s9 /" s)*' = (s9*') /" (s*')`. -/
theorem th7 {s s9 : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) (hs9 : COMSEQ_1.isComplexSequence s9) :
    conj (VALUED_1.fdiv s9 s) = VALUED_1.fdiv (conj s9) (conj s) := by
  rw [VALUED_1.fdiv, VALUED_1.fdiv, th5 hs9 (COMSEQ_1.finv_isComplexSequence hs), th6 hs]

/-! ## Bounded Complex Sequences (`def3`, `def4`, registration, `th8`) -/

/-- `COMSEQ_2:def 3` (via `SEQ_2:def 5`) — A complex-valued function `f` is bounded. -/
def isBounded (f : TarskiSet.{u}) : Prop :=
  ∃ r, XREAL_0.isReal r ∧ ∀ y, y ∈ RELAT_1.dom f → COMPLEX1.cabs (FUNCT_1.apply f y) <ᵉ r

/-- `COMSEQ_2:def 4` — Redefinition of `isBounded` for `Complex_Sequence`. -/
theorem def4 {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) :
    isBounded s ↔ ∃ r, XREAL_0.isReal r ∧ ∀ n, n ∈ NUMBERS.NAT → COMPLEX1.cabs (FUNCT_1.apply s n) <ᵉ r := by
  unfold isBounded
  rw [COMSEQ_1.isComplexSequence_dom hs]

/-- `COMSEQ_2` registration: existence of a bounded `Complex_Sequence`. -/
theorem bounded_exists : ∃ s : TarskiSet.{u}, COMSEQ_1.isComplexSequence s ∧ isBounded s := by
  let s := FUNCOP_1.mapsTo NUMBERS.NAT (∅ : TarskiSet.{u})
  have hs : COMSEQ_1.isComplexSequence s := const_isComplexSequence zero_isComplex
  refine ⟨s, hs, (def4 hs).mpr ⟨FUNCT_3.one, one_isReal, fun n hn => ?_⟩⟩
  rw [FUNCOP_1.th7 hn, COMPLEX1.th44]
  exact zero_lt_one

/-- `COMSEQ_2:8` (`Th8`) — `s is bounded ↔ ∃ r > 0, ∀ n ∈ NAT, |s.n| < r`. -/
theorem th8 {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) :
    isBounded s ↔ ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
      ∀ n, n ∈ NUMBERS.NAT → COMPLEX1.cabs (FUNCT_1.apply s n) <ᵉ r := by
  rw [def4 hs]
  constructor
  · rintro ⟨r, hr, hbound⟩
    have h0 := COMPLEX1.th46 (COMSEQ_1.isComplexSequence_apply_isComplex hs (n := ∅))
    have h0r : (∅ : TarskiSet.{u}) <ᵉ r :=
      lt_of_le_of_lt zero_isReal (cabs_isReal _) hr h0 (hbound ∅ NUMBERS.zero_mem_NAT)
    exact ⟨r, hr, h0r, hbound⟩
  · rintro ⟨r, hr, _, hbound⟩
    exact ⟨r, hr, hbound⟩

/-! ## Convergent Complex Sequences & Limit (`def5`, `def6`, `th9`–`th12`) -/

/-- `COMSEQ_2:def 5` — `s is convergent`. -/
def isConvergent (s : TarskiSet.{u}) : Prop :=
  ∃ g, g ∈ NUMBERS.COMPLEX ∧ ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
    ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
      COMPLEX1.cabs (FUNCT_1.apply s m -ᶜ g) <ᵉ p

private theorem sub_split {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    a -ᶜ c = (a -ᶜ b) +ᶜ (b -ᶜ c) := by
  rw [XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex ha hb) (XCMPLX_0.sub_isComplex hb hc),
      ← XCMPLX_1.th29 hb (XCMPLX_0.sub_isComplex ha hb) hc,
      XCMPLX_0.add_comm hb (XCMPLX_0.sub_isComplex ha hb),
      ← XCMPLX_1.th27 ha hb]

theorem lim_unique {s g1 g2 : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s)
    (hg1 : g1 ∈ NUMBERS.COMPLEX) (hg2 : g2 ∈ NUMBERS.COMPLEX)
    (h1 : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply s m -ᶜ g1) <ᵉ p)
    (h2 : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply s m -ᶜ g2) <ᵉ p) :
    g1 = g2 := by
  apply Classical.byContradiction; intro hne
  have hc1 := hg1
  have hc2 := hg2
  have hdiff_ne : g1 -ᶜ g2 ≠ ∅ := fun h0 => hne (by have h := XCMPLX_1.th27 hc1 hc2; rw [h0, zero_add_c hc2] at h; exact h)
  have hd_pos : (∅ : TarskiSet.{u}) <ᵉ COMPLEX1.cabs (g1 -ᶜ g2) :=
    (COMPLEX1.th47 (XCMPLX_0.sub_isComplex hc1 hc2)).mp hdiff_ne
  have hp : XREAL_0.isReal (COMPLEX1.cabs (g1 -ᶜ g2) /ᶜ two) :=
    XREAL_0.div_isReal (cabs_isReal _) two_isReal
  have hp0 : (∅ : TarskiSet.{u}) <ᵉ COMPLEX1.cabs (g1 -ᶜ g2) /ᶜ two :=
    half_pos (cabs_isReal _) hd_pos
  obtain ⟨n1, hn1, hlt1⟩ := h1 _ hp hp0
  obtain ⟨n2, hn2, hlt2⟩ := h2 _ hp hp0
  have hn1N := hn1
  have hn2N := hn2
  have hmN := NAT_1.add_isNatural hn1N hn2N
  have hm : n1 +ᶜ n2 ∈ NUMBERS.NAT := hmN
  have hle1 : n1 ≤ᵉ n1 +ᶜ n2 := NAT_1.th11 hn1N hn2N
  have hle2 : n2 ≤ᵉ n1 +ᶜ n2 := by
    rw [XCMPLX_0.add_comm (nat_isComplex hn1N) (nat_isComplex hn2N)]
    exact NAT_1.th11 hn2N hn1N
  have ha := hlt1 _ hm hle1
  have hb := hlt2 _ hm hle2
  have hsm := COMSEQ_1.isComplexSequence_apply_isComplex hs (n := n1 +ᶜ n2)
  have htri : COMPLEX1.cabs (g1 -ᶜ g2) ≤ᵉ
      COMPLEX1.cabs (FUNCT_1.apply s (n1 +ᶜ n2) -ᶜ g1) +ᶜ COMPLEX1.cabs (FUNCT_1.apply s (n1 +ᶜ n2) -ᶜ g2) := by
    rw [sub_split hc1 hsm hc2]
    have h := COMPLEX1.th56 (XCMPLX_0.sub_isComplex hc1 hsm) (XCMPLX_0.sub_isComplex hsm hc2)
    rw [COMPLEX1.th60 hc1 hsm] at h
    exact h
  have hsum := XREAL_1.th8 (cabs_isReal _) hp (cabs_isReal _) hp ha hb.1
  rw [half_add_half (cabs_isReal _)] at hsum
  exact (lt_of_le_of_lt (cabs_isReal _) (XREAL_0.add_isReal (cabs_isReal _) (cabs_isReal _))
    (cabs_isReal _) htri hsum).2 rfl

/-- `COMSEQ_2:def 6` — Limit `lim s` of a convergent complex sequence `s`. -/
noncomputable def lim (s : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable (isConvergent s)
  if h : isConvergent s then Classical.choose h else ∅

theorem lim_mem_COMPLEX {s : TarskiSet.{u}} (hc : isConvergent s) :
    lim s ∈ NUMBERS.COMPLEX := by
  unfold lim; rw [dite_eq_left hc]; exact (Classical.choose_spec hc).1

theorem lim_isComplex {s : TarskiSet.{u}} (hc : isConvergent s) :
    XCMPLX_0.isComplex (lim s) :=
  (lim_mem_COMPLEX hc)

theorem lim_spec {s : TarskiSet.{u}} (hc : isConvergent s) :
    ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply s m -ᶜ lim s) <ᵉ p := by
  unfold lim; rw [dite_eq_left hc]; exact (Classical.choose_spec hc).2

/-- `COMSEQ_2:def 6` characterization. -/
theorem def6 {s g : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) (hc : isConvergent s)
    (hg : g ∈ NUMBERS.COMPLEX) :
    g = lim s ↔ ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply s m -ᶜ g) <ᵉ p :=
  ⟨fun h => h ▸ lim_spec hc, fun h => lim_unique hs hg (lim_mem_COMPLEX hc) h (lim_spec hc)⟩

/-- `COMSEQ_2:9` (`Th9`) — A constant complex sequence is convergent. -/
theorem th9 {s : TarskiSet.{u}} (hconst : ∃ g, g ∈ NUMBERS.COMPLEX ∧ ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s n = g) :
    isConvergent s := by
  obtain ⟨g, hg, hfg⟩ := hconst
  refine ⟨g, hg, fun p _ hp0 => ⟨∅, NUMBERS.zero_mem_NAT, fun m hm _ => ?_⟩⟩
  rw [hfg m hm, XCMPLX_0.def8, XCMPLX_0.def6 (hg), COMPLEX1.th44]
  exact hp0

/-- `COMSEQ_2:10` (`Th10`) — The limit of a constant sequence `s.n = g` is `g`. -/
theorem th10 {s g : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) (hg : g ∈ NUMBERS.COMPLEX)
    (hconst : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s n = g) :
    lim s = g := by
  have hc : isConvergent s := th9 ⟨g, hg, hconst⟩
  exact ((def6 hs hc hg).mpr fun p _ hp0 => ⟨∅, NUMBERS.zero_mem_NAT, fun m hm _ => by
    rw [hconst m hm, XCMPLX_0.def8, XCMPLX_0.def6 (hg), COMPLEX1.th44]
    exact hp0⟩).symm

/-- `COMSEQ_2` registration: existence of a convergent `Complex_Sequence`. -/
theorem convergent_exists : ∃ s : TarskiSet.{u}, COMSEQ_1.isComplexSequence s ∧ isConvergent s := by
  let s := FUNCOP_1.mapsTo NUMBERS.NAT (∅ : TarskiSet.{u})
  exact ⟨s, const_isComplexSequence zero_isComplex,
    th9 ⟨∅, zero_isComplex, fun n hn => FUNCOP_1.th7 hn⟩⟩

/-- `COMSEQ_2` registration: `s is convergent → s*' is convergent`. -/
theorem conj_isConvergent {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) (hc : isConvergent s) :
    isConvergent (conj s) := by
  obtain ⟨g, hg, hspec⟩ := hc
  have hgc := hg
  refine ⟨COMPLEX1.conj g, COMPLEX1.conj_mem_COMPLEX hgc, fun p hp hp0 => ?_⟩
  obtain ⟨n, hn, hbound⟩ := hspec p hp hp0
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  rw [conj_apply (COMSEQ_1.isComplexSequence_dom hs ▸ hm),
      ← COMPLEX1.th34 (COMSEQ_1.isComplexSequence_apply_isComplex hs) hgc,
      COMPLEX1.th53 (XCMPLX_0.sub_isComplex (COMSEQ_1.isComplexSequence_apply_isComplex hs) hgc)]
  exact hbound m hm hnm

-- COMSEQ_2:11 is canceled in MML.

/-- `COMSEQ_2:12` (`Th12`) — `s is convergent → lim (s*') = (lim s)*'`. -/
theorem th12 {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) (hc : isConvergent s) :
    lim (conj s) = COMPLEX1.conj (lim s) := by
  have hcc := conj_isConvergent hs hc
  have hgl := lim_isComplex hc
  refine ((def6 (conj_isComplexSequence hs) hcc (COMPLEX1.conj_mem_COMPLEX hgl)).mpr ?_).symm
  intro p hp hp0
  obtain ⟨n, hn, hbound⟩ := lim_spec hc p hp hp0
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  rw [conj_apply (COMSEQ_1.isComplexSequence_dom hs ▸ hm),
      ← COMPLEX1.th34 (COMSEQ_1.isComplexSequence_apply_isComplex hs) hgl,
      COMPLEX1.th53 (XCMPLX_0.sub_isComplex (COMSEQ_1.isComplexSequence_apply_isComplex hs) hgl)]
  exact hbound m hm hnm

/-! ## Main Theorems: Limits of Sum, Scalar Multiple, Negation, Difference (`th14`–`th28`) -/

private theorem sub_add_sub_eq {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d) :
    (a +ᶜ b) -ᶜ (c +ᶜ d) = (a -ᶜ c) +ᶜ (b -ᶜ d) := by
  rw [XCMPLX_1.th36 (XCMPLX_0.add_isComplex ha hb) hc hd,
      XCMPLX_1.th29 ha hb hc,
      XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex ha hc) hb,
      XCMPLX_1.th29 hb (XCMPLX_0.sub_isComplex ha hc) hd,
      XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex hb hd) (XCMPLX_0.sub_isComplex ha hc)]

/-- `COMSEQ_2` registration: `s1 + s2` is convergent when `s1, s2` are convergent. -/
theorem add_isConvergent {s1 s2 : TarskiSet.{u}}
    (h1 : COMSEQ_1.isComplexSequence s1) (h2 : COMSEQ_1.isComplexSequence s2)
    (hc1 : isConvergent s1) (hc2 : isConvergent s2) :
    isConvergent (VALUED_1.fadd s1 s2) := by
  have hg1 := lim_isComplex hc1
  have hg2 := lim_isComplex hc2
  refine ⟨lim s1 +ᶜ lim s2, (XCMPLX_0.add_isComplex hg1 hg2),
    fun p hp hp0 => ?_⟩
  have hp2 := XREAL_0.div_isReal hp two_isReal
  have hp20 := half_pos hp hp0
  obtain ⟨n1, hn1, hb1⟩ := lim_spec hc1 _ hp2 hp20
  obtain ⟨n2, hn2, hb2⟩ := lim_spec hc2 _ hp2 hp20
  have hn1N := hn1
  have hn2N := hn2
  refine ⟨n1 +ᶜ n2, (NAT_1.add_isNatural hn1N hn2N), fun m hm hnm => ?_⟩
  have hmN := hm
  have h1m := XXREAL_0.th2 (nat_isExtReal hn1N) (nat_isExtReal (NAT_1.add_isNatural hn1N hn2N))
    (nat_isExtReal hmN) (NAT_1.th11 hn1N hn2N) hnm
  have h2m := XXREAL_0.th2 (nat_isExtReal hn2N) (nat_isExtReal (NAT_1.add_isNatural hn1N hn2N))
    (nat_isExtReal hmN)
    (by rw [XCMPLX_0.add_comm (nat_isComplex hn1N) (nat_isComplex hn2N)]; exact NAT_1.th11 hn2N hn1N) hnm
  have hs1m := COMSEQ_1.isComplexSequence_apply_isComplex h1 (n := m)
  have hs2m := COMSEQ_1.isComplexSequence_apply_isComplex h2 (n := m)
  rw [fadd_apply h1 h2 hm, sub_add_sub_eq hs1m hs2m hg1 hg2]
  have htri := COMPLEX1.th56 (XCMPLX_0.sub_isComplex hs1m hg1) (XCMPLX_0.sub_isComplex hs2m hg2)
  have hsum := XREAL_1.th8 (cabs_isReal _) hp2 (cabs_isReal _) hp2 (hb1 m hm h1m) (hb2 m hm h2m).1
  rw [half_add_half hp] at hsum
  exact lt_of_le_of_lt (cabs_isReal _) (XREAL_0.add_isReal (cabs_isReal _) (cabs_isReal _)) hp htri hsum

-- COMSEQ_2:13 is canceled in MML.

/-- `COMSEQ_2:14` (`Th14`) — `lim (s + s9) = lim s + lim s9`. -/
theorem th14 {s s9 : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence s) (hs9 : COMSEQ_1.isComplexSequence s9)
    (hc : isConvergent s) (hc9 : isConvergent s9) :
    lim (VALUED_1.fadd s s9) = lim s +ᶜ lim s9 := by
  have hadd := add_isConvergent hs hs9 hc hc9
  have hg := lim_isComplex hc
  have hg9 := lim_isComplex hc9
  refine ((def6 (COMSEQ_1.fadd_isComplexSequence hs hs9) hadd
    ((XCMPLX_0.add_isComplex hg hg9))).mpr ?_).symm
  intro p hp hp0
  have hp2 := XREAL_0.div_isReal hp two_isReal
  have hp20 := half_pos hp hp0
  obtain ⟨n1, hn1, hb1⟩ := lim_spec hc _ hp2 hp20
  obtain ⟨n2, hn2, hb2⟩ := lim_spec hc9 _ hp2 hp20
  have hn1N := hn1
  have hn2N := hn2
  refine ⟨n1 +ᶜ n2, (NAT_1.add_isNatural hn1N hn2N), fun m hm hnm => ?_⟩
  have hmN := hm
  have h1m := XXREAL_0.th2 (nat_isExtReal hn1N) (nat_isExtReal (NAT_1.add_isNatural hn1N hn2N))
    (nat_isExtReal hmN) (NAT_1.th11 hn1N hn2N) hnm
  have h2m := XXREAL_0.th2 (nat_isExtReal hn2N) (nat_isExtReal (NAT_1.add_isNatural hn1N hn2N))
    (nat_isExtReal hmN)
    (by rw [XCMPLX_0.add_comm (nat_isComplex hn1N) (nat_isComplex hn2N)]; exact NAT_1.th11 hn2N hn1N) hnm
  have hsm := COMSEQ_1.isComplexSequence_apply_isComplex hs (n := m)
  have hs9m := COMSEQ_1.isComplexSequence_apply_isComplex hs9 (n := m)
  rw [fadd_apply hs hs9 hm, sub_add_sub_eq hsm hs9m hg hg9]
  have htri := COMPLEX1.th56 (XCMPLX_0.sub_isComplex hsm hg) (XCMPLX_0.sub_isComplex hs9m hg9)
  have hsum := XREAL_1.th8 (cabs_isReal _) hp2 (cabs_isReal _) hp2 (hb1 m hm h1m) (hb2 m hm h2m).1
  rw [half_add_half hp] at hsum
  exact lt_of_le_of_lt (cabs_isReal _) (XREAL_0.add_isReal (cabs_isReal _) (cabs_isReal _)) hp htri hsum

-- COMSEQ_2:15 is canceled in MML.

/-- `COMSEQ_2:16` — `lim (s + s9)*' = (lim s)*' + (lim s9)*'`. -/
theorem th16 {s s9 : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence s) (hs9 : COMSEQ_1.isComplexSequence s9)
    (hc : isConvergent s) (hc9 : isConvergent s9) :
    lim (conj (VALUED_1.fadd s s9)) = COMPLEX1.conj (lim s) +ᶜ COMPLEX1.conj (lim s9) := by
  rw [th12 (COMSEQ_1.fadd_isComplexSequence hs hs9) (add_isConvergent hs hs9 hc hc9),
      th14 hs hs9 hc hc9, COMPLEX1.th32 (lim_isComplex hc) (lim_isComplex hc9)]

/-- `COMSEQ_2` registration: `c (#) s` is convergent when `s` is convergent. -/
theorem smul_isConvergent {c s : TarskiSet.{u}} (hc_c : XCMPLX_0.isComplex c)
    (hs : COMSEQ_1.isComplexSequence s) (hc : isConvergent s) :
    isConvergent (VALUED_1.smul c s) := by
  by_cases hc0 : c = ∅
  · subst hc0
    refine th9 ⟨∅, zero_isComplex, fun n hn => ?_⟩
    rw [smul_apply zero_isComplex hs hn, zero_mul_c (COMSEQ_1.isComplexSequence_apply_isComplex hs)]
  · have hg := lim_isComplex hc
    have hca := cabs_isReal c
    have hca_pos : (∅ : TarskiSet.{u}) <ᵉ COMPLEX1.cabs c := (COMPLEX1.th47 hc_c).mp hc0
    refine ⟨c *ᶜ lim s, (XCMPLX_0.mul_isComplex hc_c hg),
      fun p hp hp0 => ?_⟩
    have hpc : XREAL_0.isReal (p /ᶜ COMPLEX1.cabs c) := XREAL_0.div_isReal hp hca
    have hpc0 : (∅ : TarskiSet.{u}) <ᵉ p /ᶜ COMPLEX1.cabs c := XREAL_1.th139 hp hca hp0 hca_pos
    obtain ⟨n, hn, hbound⟩ := lim_spec hc _ hpc hpc0
    refine ⟨n, hn, fun m hm hnm => ?_⟩
    have hsm := COMSEQ_1.isComplexSequence_apply_isComplex hs (n := m)
    rw [smul_apply hc_c hs hm, ← XCMPLX_1.th40 hc_c hsm hg,
        COMPLEX1.th65 hc_c (XCMPLX_0.sub_isComplex hsm hg)]
    have hmul := XREAL_1.th68 (cabs_isReal _) hpc hca hca_pos (hbound m hm hnm)
    rw [XCMPLX_0.mul_comm (cabs_isComplex _) (real_isComplex hca),
        XCMPLX_1.th87 (real_isComplex hp) (real_isComplex hca) (fun h => hca_pos.2 h.symm)] at hmul
    exact hmul

-- COMSEQ_2:17 is canceled in MML.

/-- `COMSEQ_2:18` (`Th18`) — `lim (r (#) s) = r * lim s`. -/
theorem th18 {r s : TarskiSet.{u}} (hr : XCMPLX_0.isComplex r)
    (hs : COMSEQ_1.isComplexSequence s) (hc : isConvergent s) :
    lim (VALUED_1.smul r s) = r *ᶜ lim s := by
  by_cases hr0 : r = ∅
  · subst hr0
    rw [zero_mul_c (lim_isComplex hc)]
    exact th10 (COMSEQ_1.smul_isComplexSequence zero_isComplex hs)
      (zero_isComplex)
      (fun n hn => by rw [smul_apply zero_isComplex hs hn,
        zero_mul_c (COMSEQ_1.isComplexSequence_apply_isComplex hs)])
  · have hg := lim_isComplex hc
    have hsc := smul_isConvergent hr hs hc
    have hra := cabs_isReal r
    have hra_pos : (∅ : TarskiSet.{u}) <ᵉ COMPLEX1.cabs r := (COMPLEX1.th47 hr).mp hr0
    refine ((def6 (COMSEQ_1.smul_isComplexSequence hr hs) hsc
      ((XCMPLX_0.mul_isComplex hr hg))).mpr ?_).symm
    intro p hp hp0
    have hpr := XREAL_0.div_isReal hp hra
    have hpr0 := XREAL_1.th139 hp hra hp0 hra_pos
    obtain ⟨n, hn, hbound⟩ := lim_spec hc _ hpr hpr0
    refine ⟨n, hn, fun m hm hnm => ?_⟩
    have hsm := COMSEQ_1.isComplexSequence_apply_isComplex hs (n := m)
    rw [smul_apply hr hs hm, ← XCMPLX_1.th40 hr hsm hg,
        COMPLEX1.th65 hr (XCMPLX_0.sub_isComplex hsm hg)]
    have hmul := XREAL_1.th68 (cabs_isReal _) hpr hra hra_pos (hbound m hm hnm)
    rw [XCMPLX_0.mul_comm (cabs_isComplex _) (real_isComplex hra),
        XCMPLX_1.th87 (real_isComplex hp) (real_isComplex hra) (fun h => hra_pos.2 h.symm)] at hmul
    exact hmul

-- COMSEQ_2:19 is canceled in MML.

/-- `COMSEQ_2:20` — `lim (r (#) s)*' = (r*') * (lim s)*'`. -/
theorem th20 {r s : TarskiSet.{u}} (hr : XCMPLX_0.isComplex r)
    (hs : COMSEQ_1.isComplexSequence s) (hc : isConvergent s) :
    lim (conj (VALUED_1.smul r s)) = COMPLEX1.conj r *ᶜ COMPLEX1.conj (lim s) := by
  rw [th12 (COMSEQ_1.smul_isComplexSequence hr hs) (smul_isConvergent hr hs hc),
      th18 hr hs hc, COMPLEX1.th35 hr (lim_isComplex hc)]

/-- `COMSEQ_2` registration: `-s` is convergent when `s` is convergent. -/
theorem neg_isConvergent {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) (hc : isConvergent s) :
    isConvergent (VALUED_1.fneg s) :=
  smul_isConvergent (XCMPLX_0.neg_isComplex one_isComplex) hs hc

-- COMSEQ_2:21 is canceled in MML.

/-- `COMSEQ_2:22` (`Th22`) — `lim (-s) = -(lim s)`. -/
theorem th22 {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) (hc : isConvergent s) :
    lim (VALUED_1.fneg s) = -ᶜ (lim s) := by
  rw [VALUED_1.fneg, th18 (XCMPLX_0.neg_isComplex one_isComplex) hs hc,
      XCMPLX_1.th179 (lim_isComplex hc)]

-- COMSEQ_2:23 is canceled in MML.

/-- `COMSEQ_2:24` — `lim (-s)*' = -(lim s)*'`. -/
theorem th24 {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) (hc : isConvergent s) :
    lim (conj (VALUED_1.fneg s)) = -ᶜ (COMPLEX1.conj (lim s)) := by
  rw [th12 (COMSEQ_1.fneg_isComplexSequence hs) (neg_isConvergent hs hc),
      th22 hs hc, COMPLEX1.th33 (lim_isComplex hc)]

/-- `COMSEQ_2` registration: `s1 - s2` is convergent when `s1, s2` are convergent. -/
theorem sub_isConvergent {s1 s2 : TarskiSet.{u}}
    (h1 : COMSEQ_1.isComplexSequence s1) (h2 : COMSEQ_1.isComplexSequence s2)
    (hc1 : isConvergent s1) (hc2 : isConvergent s2) :
    isConvergent (VALUED_1.fsub s1 s2) :=
  add_isConvergent h1 (COMSEQ_1.fneg_isComplexSequence h2) hc1 (neg_isConvergent h2 hc2)

-- COMSEQ_2:25 is canceled in MML.

/-- `COMSEQ_2:26` (`Th26`) — `lim (s - s9) = lim s - lim s9`. -/
theorem th26 {s s9 : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence s) (hs9 : COMSEQ_1.isComplexSequence s9)
    (hc : isConvergent s) (hc9 : isConvergent s9) :
    lim (VALUED_1.fsub s s9) = lim s -ᶜ lim s9 := by
  rw [VALUED_1.fsub, th14 hs (COMSEQ_1.fneg_isComplexSequence hs9) hc (neg_isConvergent hs9 hc9),
      th22 hs9 hc9]
  rfl

-- COMSEQ_2:27 is canceled in MML.

/-- `COMSEQ_2:28` — `lim (s - s9)*' = (lim s)*' - (lim s9)*'`. -/
theorem th28 {s s9 : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence s) (hs9 : COMSEQ_1.isComplexSequence s9)
    (hc : isConvergent s) (hc9 : isConvergent s9) :
    lim (conj (VALUED_1.fsub s s9)) = COMPLEX1.conj (lim s) -ᶜ COMPLEX1.conj (lim s9) := by
  rw [th12 (COMSEQ_1.fsub_isComplexSequence hs hs9) (sub_isConvergent hs hs9 hc hc9),
      th26 hs hs9 hc hc9, COMPLEX1.th34 (lim_isComplex hc) (lim_isComplex hc9)]

/-! ## Convergent ⇒ Bounded & Product / Reciprocal / Quotient (`th30`–`th45`) -/

/-- `COMSEQ_2` registration: every convergent `Complex_Sequence` is bounded. -/
theorem convergent_isBounded {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s)
    (hc : isConvergent s) : isBounded s := by
  obtain ⟨g, hg, hspec⟩ := hc
  have hgc := hg
  obtain ⟨n1, hn1, hbound1⟩ := hspec FUNCT_3.one one_isReal zero_lt_one
  let R1 := COMPLEX1.cabs g +ᶜ FUNCT_3.one
  have hR1 : XREAL_0.isReal R1 := XREAL_0.add_isReal (cabs_isReal g) one_isReal
  have hR1_pos : (∅ : TarskiSet.{u}) <ᵉ R1 := by
    have h0 := (XREAL_1.th6 zero_isReal (cabs_isReal g) one_isReal).mp (COMPLEX1.th46 hgc)
    rw [zero_add_c one_isComplex] at h0
    exact lt_of_lt_of_le zero_isReal one_isReal hR1 zero_lt_one h0
  obtain ⟨R2, hR2, hR2_pos, hbound2⟩ := th2 hs hn1
  have hR : XREAL_0.isReal (R1 +ᶜ R2) := XREAL_0.add_isReal hR1 hR2
  have hR1_lt : R1 <ᵉ R1 +ᶜ R2 := XREAL_1.th29 hR2 hR1 hR2_pos
  have hR2_lt : R2 <ᵉ R1 +ᶜ R2 := by
    rw [XCMPLX_0.add_comm (real_isComplex hR1) (real_isComplex hR2)]
    exact XREAL_1.th29 hR1 hR2 hR1_pos
  refine (def4 hs).mpr ⟨R1 +ᶜ R2, hR, fun m hm => ?_⟩
  rcases XXREAL_0.le_connected (nat_isExtReal (hm))
      (nat_isExtReal (hn1)) with hle | hge
  · exact lt_trans (cabs_isReal _) hR2 hR (hbound2 m hm hle) hR2_lt
  · have hsm := COMSEQ_1.isComplexSequence_apply_isComplex hs (n := m)
    have h1 := hbound1 m hm hge
    have htri : COMPLEX1.cabs (FUNCT_1.apply s m) ≤ᵉ
        COMPLEX1.cabs (FUNCT_1.apply s m -ᶜ g) +ᶜ COMPLEX1.cabs g := by
      have h := COMPLEX1.th56 (XCMPLX_0.sub_isComplex hsm hgc) hgc
      rw [← XCMPLX_1.th27 hsm hgc] at h
      exact h
    have hadd : COMPLEX1.cabs (FUNCT_1.apply s m -ᶜ g) +ᶜ COMPLEX1.cabs g <ᵉ R1 := by
      have h' := add_lt_add_right (cabs_isReal _) one_isReal (cabs_isReal g) h1
      rw [XCMPLX_0.add_comm one_isComplex (cabs_isComplex g)] at h'
      exact h'
    exact lt_trans (cabs_isReal _) hR1 hR
      (lt_of_le_of_lt (cabs_isReal _) (XREAL_0.add_isReal (cabs_isReal _) (cabs_isReal g)) hR1 htri hadd)
      hR1_lt

/-- `COMSEQ_2` registration: non-bounded implies non-convergent. -/
theorem nonBounded_nonConvergent {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s)
    (hnb : ¬ isBounded s) : ¬ isConvergent s :=
  fun hc => hnb (convergent_isBounded hs hc)

private theorem mul_sub_mul_eq {a b c d : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b)
    (hc : XCMPLX_0.isComplex c) (hd : XCMPLX_0.isComplex d) :
    a *ᶜ b -ᶜ c *ᶜ d = a *ᶜ (b -ᶜ d) +ᶜ (a -ᶜ c) *ᶜ d := by
  rw [XCMPLX_1.th40 ha hb hd,
      XCMPLX_0.mul_comm (XCMPLX_0.sub_isComplex ha hc) hd,
      XCMPLX_1.th40 hd ha hc,
      XCMPLX_0.mul_comm hd ha,
      XCMPLX_0.mul_comm hd hc,
      ← sub_split (XCMPLX_0.mul_isComplex ha hb) (XCMPLX_0.mul_isComplex ha hd) (XCMPLX_0.mul_isComplex hc hd)]

private theorem mul_lim_helper {s1 s2 g1 g2 : TarskiSet.{u}}
    (h1 : COMSEQ_1.isComplexSequence s1) (h2 : COMSEQ_1.isComplexSequence s2)
    (hc1 : isConvergent s1) (hg1 : XCMPLX_0.isComplex g1) (hg2 : XCMPLX_0.isComplex g2)
    (hs1 : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply s1 m -ᶜ g1) <ᵉ p)
    (hs2 : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply s2 m -ᶜ g2) <ᵉ p) :
    ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply (VALUED_1.fmul s1 s2) m -ᶜ (g1 *ᶜ g2)) <ᵉ p := by
  obtain ⟨R, hR, hR0, hRbound⟩ := (th8 h1).mp (convergent_isBounded h1 hc1)
  have hD : XREAL_0.isReal (COMPLEX1.cabs g2 +ᶜ R) := XREAL_0.add_isReal (cabs_isReal g2) hR
  have hD0 : (∅ : TarskiSet.{u}) <ᵉ COMPLEX1.cabs g2 +ᶜ R := by
    have h := (XREAL_1.th6 zero_isReal (cabs_isReal g2) hR).mp (COMPLEX1.th46 hg2)
    rw [zero_add_c (real_isComplex hR)] at h
    exact lt_of_lt_of_le zero_isReal hR hD hR0 h
  have hDne : COMPLEX1.cabs g2 +ᶜ R ≠ ∅ := fun h => hD0.2 h.symm
  intro p hp hp0
  have hq : XREAL_0.isReal (p /ᶜ (COMPLEX1.cabs g2 +ᶜ R)) := XREAL_0.div_isReal hp hD
  have hq0 : (∅ : TarskiSet.{u}) <ᵉ p /ᶜ (COMPLEX1.cabs g2 +ᶜ R) := XREAL_1.th139 hp hD hp0 hD0
  obtain ⟨n1, hn1, hb1⟩ := hs1 _ hq hq0
  obtain ⟨n2, hn2, hb2⟩ := hs2 _ hq hq0
  have hn1N := hn1
  have hn2N := hn2
  refine ⟨n1 +ᶜ n2, (NAT_1.add_isNatural hn1N hn2N), fun m hm hnm => ?_⟩
  have hmN := hm
  have h1m := XXREAL_0.th2 (nat_isExtReal hn1N) (nat_isExtReal (NAT_1.add_isNatural hn1N hn2N))
    (nat_isExtReal hmN) (NAT_1.th11 hn1N hn2N) hnm
  have h2m := XXREAL_0.th2 (nat_isExtReal hn2N) (nat_isExtReal (NAT_1.add_isNatural hn1N hn2N))
    (nat_isExtReal hmN)
    (by rw [XCMPLX_0.add_comm (nat_isComplex hn1N) (nat_isComplex hn2N)]; exact NAT_1.th11 hn2N hn1N) hnm
  have hs1m := COMSEQ_1.isComplexSequence_apply_isComplex h1 (n := m)
  have hs2m := COMSEQ_1.isComplexSequence_apply_isComplex h2 (n := m)
  rw [fmul_apply h1 h2 hm, mul_sub_mul_eq hs1m hs2m hg1 hg2]
  have htri := COMPLEX1.th56
    (XCMPLX_0.mul_isComplex hs1m (XCMPLX_0.sub_isComplex hs2m hg2))
    (XCMPLX_0.mul_isComplex (XCMPLX_0.sub_isComplex hs1m hg1) hg2)
  have ht1 : COMPLEX1.cabs (FUNCT_1.apply s1 m *ᶜ (FUNCT_1.apply s2 m -ᶜ g2)) <ᵉ
      R *ᶜ (p /ᶜ (COMPLEX1.cabs g2 +ᶜ R)) := by
    rw [COMPLEX1.th65 hs1m (XCMPLX_0.sub_isComplex hs2m hg2)]
    exact XREAL_1.th96 (cabs_isReal _) hR (cabs_isReal _) hq
      (COMPLEX1.th46 hs1m) (COMPLEX1.th46 (XCMPLX_0.sub_isComplex hs2m hg2))
      (hRbound m hm) (hb2 m hm h2m)
  have ht2 : COMPLEX1.cabs ((FUNCT_1.apply s1 m -ᶜ g1) *ᶜ g2) ≤ᵉ
      COMPLEX1.cabs g2 *ᶜ (p /ᶜ (COMPLEX1.cabs g2 +ᶜ R)) := by
    rw [COMPLEX1.th65 (XCMPLX_0.sub_isComplex hs1m hg1) hg2,
        XCMPLX_0.mul_comm (cabs_isComplex _) (cabs_isComplex g2)]
    have h := XREAL_1.th64 (cabs_isReal _) hq (cabs_isReal g2) (hb1 m hm h1m).1 (COMPLEX1.th46 hg2)
    rw [XCMPLX_0.mul_comm (cabs_isComplex _) (cabs_isComplex g2),
        XCMPLX_0.mul_comm (real_isComplex hq) (cabs_isComplex g2)] at h
    exact h
  have hsum_eq : R *ᶜ (p /ᶜ (COMPLEX1.cabs g2 +ᶜ R)) +ᶜ
      COMPLEX1.cabs g2 *ᶜ (p /ᶜ (COMPLEX1.cabs g2 +ᶜ R)) = p := by
    rw [XCMPLX_0.mul_comm (real_isComplex hR) (real_isComplex hq),
        XCMPLX_0.mul_comm (cabs_isComplex g2) (real_isComplex hq),
        ← XCMPLX_1.th8 (real_isComplex hq) (real_isComplex hR) (cabs_isComplex g2),
        XCMPLX_0.add_comm (real_isComplex hR) (cabs_isComplex g2),
        XCMPLX_1.th87 (real_isComplex hp) (real_isComplex hD) hDne]
  have hsum_lt : COMPLEX1.cabs (FUNCT_1.apply s1 m *ᶜ (FUNCT_1.apply s2 m -ᶜ g2)) +ᶜ
      COMPLEX1.cabs ((FUNCT_1.apply s1 m -ᶜ g1) *ᶜ g2) <ᵉ p := by
    rw [← hsum_eq]
    have hstep1 : COMPLEX1.cabs (FUNCT_1.apply s1 m *ᶜ (FUNCT_1.apply s2 m -ᶜ g2)) +ᶜ
        COMPLEX1.cabs ((FUNCT_1.apply s1 m -ᶜ g1) *ᶜ g2) ≤ᵉ
        COMPLEX1.cabs (FUNCT_1.apply s1 m *ᶜ (FUNCT_1.apply s2 m -ᶜ g2)) +ᶜ
        COMPLEX1.cabs g2 *ᶜ (p /ᶜ (COMPLEX1.cabs g2 +ᶜ R)) := by
      have h := (XREAL_1.th6 (cabs_isReal ((FUNCT_1.apply s1 m -ᶜ g1) *ᶜ g2))
        (XREAL_0.mul_isReal (cabs_isReal g2) hq)
        (cabs_isReal (FUNCT_1.apply s1 m *ᶜ (FUNCT_1.apply s2 m -ᶜ g2)))).mp ht2
      rw [XCMPLX_0.add_comm (cabs_isComplex ((FUNCT_1.apply s1 m -ᶜ g1) *ᶜ g2))
            (cabs_isComplex (FUNCT_1.apply s1 m *ᶜ (FUNCT_1.apply s2 m -ᶜ g2))),
          XCMPLX_0.add_comm (XCMPLX_0.mul_isComplex (cabs_isComplex g2) (real_isComplex hq))
            (cabs_isComplex (FUNCT_1.apply s1 m *ᶜ (FUNCT_1.apply s2 m -ᶜ g2)))] at h
      exact h
    have hstep2 : COMPLEX1.cabs (FUNCT_1.apply s1 m *ᶜ (FUNCT_1.apply s2 m -ᶜ g2)) +ᶜ
        COMPLEX1.cabs g2 *ᶜ (p /ᶜ (COMPLEX1.cabs g2 +ᶜ R)) <ᵉ
        R *ᶜ (p /ᶜ (COMPLEX1.cabs g2 +ᶜ R)) +ᶜ
        COMPLEX1.cabs g2 *ᶜ (p /ᶜ (COMPLEX1.cabs g2 +ᶜ R)) :=
      add_lt_add_right (cabs_isReal _) (XREAL_0.mul_isReal hR hq) (XREAL_0.mul_isReal (cabs_isReal g2) hq) ht1
    exact lt_of_le_of_lt (XREAL_0.add_isReal (cabs_isReal _) (cabs_isReal _))
      (XREAL_0.add_isReal (cabs_isReal _) (XREAL_0.mul_isReal (cabs_isReal g2) hq))
      (XREAL_0.add_isReal (XREAL_0.mul_isReal hR hq) (XREAL_0.mul_isReal (cabs_isReal g2) hq))
      hstep1 hstep2
  exact lt_of_le_of_lt (cabs_isReal _) (XREAL_0.add_isReal (cabs_isReal _) (cabs_isReal _)) hp htri hsum_lt

/-- `COMSEQ_2` registration: `s1 (#) s2` is convergent when `s1, s2` are convergent. -/
theorem mul_isConvergent {s1 s2 : TarskiSet.{u}}
    (h1 : COMSEQ_1.isComplexSequence s1) (h2 : COMSEQ_1.isComplexSequence s2)
    (hc1 : isConvergent s1) (hc2 : isConvergent s2) :
    isConvergent (VALUED_1.fmul s1 s2) :=
  ⟨lim s1 *ᶜ lim s2,
   (XCMPLX_0.mul_isComplex (lim_isComplex hc1) (lim_isComplex hc2)),
   mul_lim_helper h1 h2 hc1 (lim_isComplex hc1) (lim_isComplex hc2) (lim_spec hc1) (lim_spec hc2)⟩

-- COMSEQ_2:29 is canceled in MML.

/-- `COMSEQ_2:30` (`Th30`) — `lim (s (#) s9) = lim s * lim s9`. -/
theorem th30 {s s9 : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence s) (hs9 : COMSEQ_1.isComplexSequence s9)
    (hc : isConvergent s) (hc9 : isConvergent s9) :
    lim (VALUED_1.fmul s s9) = lim s *ᶜ lim s9 :=
  ((def6 (COMSEQ_1.fmul_isComplexSequence hs hs9) (mul_isConvergent hs hs9 hc hc9)
    ((XCMPLX_0.mul_isComplex (lim_isComplex hc) (lim_isComplex hc9)))).mpr
    (mul_lim_helper hs hs9 hc (lim_isComplex hc) (lim_isComplex hc9) (lim_spec hc) (lim_spec hc9))).symm

-- COMSEQ_2:31 is canceled in MML.

/-- `COMSEQ_2:32` — `lim (s (#) s9)*' = (lim s)*' * (lim s9)*'`. -/
theorem th32 {s s9 : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence s) (hs9 : COMSEQ_1.isComplexSequence s9)
    (hc : isConvergent s) (hc9 : isConvergent s9) :
    lim (conj (VALUED_1.fmul s s9)) = COMPLEX1.conj (lim s) *ᶜ COMPLEX1.conj (lim s9) := by
  rw [th12 (COMSEQ_1.fmul_isComplexSequence hs hs9) (mul_isConvergent hs hs9 hc hc9),
      th30 hs hs9 hc hc9, COMPLEX1.th35 (lim_isComplex hc) (lim_isComplex hc9)]

/-- `COMSEQ_2:33` (`Th33`) — If `lim s ≠ 0`, eventually `|lim s| / 2 < |s.m|`. -/
theorem th33 {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) (hc : isConvergent s)
    (hlim : lim s ≠ ∅) :
    ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
      COMPLEX1.cabs (lim s) /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) <ᵉ COMPLEX1.cabs (FUNCT_1.apply s m) := by
  change ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m → COMPLEX1.cabs (lim s) /ᶜ two <ᵉ COMPLEX1.cabs (FUNCT_1.apply s m)
  have hg := lim_isComplex hc
  have hga := cabs_isReal (lim s)
  have hga_pos : (∅ : TarskiSet.{u}) <ᵉ COMPLEX1.cabs (lim s) := (COMPLEX1.th47 hg).mp hlim
  have hp := XREAL_0.div_isReal hga two_isReal
  have hp0 := half_pos hga hga_pos
  obtain ⟨n, hn, hbound⟩ := lim_spec hc _ hp hp0
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  have hsm := COMSEQ_1.isComplexSequence_apply_isComplex hs (n := m)
  have hrev : COMPLEX1.cabs (lim s) -ᶜ COMPLEX1.cabs (FUNCT_1.apply s m) ≤ᵉ
      COMPLEX1.cabs (FUNCT_1.apply s m -ᶜ lim s) := by
    rw [COMPLEX1.th60 hsm hg]; exact COMPLEX1.th59 hg hsm
  have hlt : COMPLEX1.cabs (lim s) -ᶜ COMPLEX1.cabs (FUNCT_1.apply s m) <ᵉ COMPLEX1.cabs (lim s) /ᶜ two :=
    lt_of_le_of_lt (XREAL_0.sub_isReal hga (cabs_isReal _)) (cabs_isReal _) hp hrev (hbound m hm hnm)
  have h1 := add_lt_add_right (XREAL_0.sub_isReal hga (cabs_isReal (FUNCT_1.apply s m))) hp (cabs_isReal (FUNCT_1.apply s m)) hlt
  rw [← XCMPLX_1.th27 (cabs_isComplex (lim s)) (cabs_isComplex (FUNCT_1.apply s m)),
      XCMPLX_0.add_comm (real_isComplex hp) (cabs_isComplex (FUNCT_1.apply s m))] at h1
  have h1' : COMPLEX1.cabs (lim s) /ᶜ two +ᶜ COMPLEX1.cabs (lim s) /ᶜ two <ᵉ
      COMPLEX1.cabs (FUNCT_1.apply s m) +ᶜ COMPLEX1.cabs (lim s) /ᶜ two := by
    rw [half_add_half hga]; exact h1
  exact lt_of_add_lt_add_right hp (cabs_isReal _) hp h1'

/-- `COMSEQ_2:34` (`Th34`) — If `s` is convergent, `lim s ≠ 0`, and `s` is non-zero, then `s⁻¹` is convergent. -/
theorem th34 {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) (hc : isConvergent s)
    (hlim : lim s ≠ ∅) (hnz : COMSEQ_1.isNonZero s) :
    isConvergent (VALUED_1.finv s) := by
  have hg := lim_isComplex hc
  have hga := cabs_isReal (lim s)
  have hga_pos : (∅ : TarskiSet.{u}) <ᵉ COMPLEX1.cabs (lim s) := (COMPLEX1.th47 hg).mp hlim
  obtain ⟨n1, hn1, hlb⟩ := th33 hs hc hlim
  refine ⟨(lim s)⁻¹ᶜ, (XCMPLX_0.inv_isComplex hg), fun p hp hp0 => ?_⟩
  let q := (p *ᶜ (COMPLEX1.cabs (lim s) *ᶜ COMPLEX1.cabs (lim s))) /ᶜ two
  have hga2 := XREAL_0.mul_isReal hga hga
  have hga2_pos := XREAL_1.th129 hga hga hga_pos hga_pos
  have hq : XREAL_0.isReal q := XREAL_0.div_isReal (XREAL_0.mul_isReal hp hga2) two_isReal
  have hq0 : (∅ : TarskiSet.{u}) <ᵉ q :=
    half_pos (XREAL_0.mul_isReal hp hga2) (XREAL_1.th129 hp hga2 hp0 hga2_pos)
  obtain ⟨n2, hn2, hb2⟩ := lim_spec hc q hq hq0
  have hn1N := hn1
  have hn2N := hn2
  refine ⟨n1 +ᶜ n2, (NAT_1.add_isNatural hn1N hn2N), fun m hm hnm => ?_⟩
  have hmN := hm
  have h1m := XXREAL_0.th2 (nat_isExtReal hn1N) (nat_isExtReal (NAT_1.add_isNatural hn1N hn2N))
    (nat_isExtReal hmN) (NAT_1.th11 hn1N hn2N) hnm
  have h2m := XXREAL_0.th2 (nat_isExtReal hn2N) (nat_isExtReal (NAT_1.add_isNatural hn1N hn2N))
    (nat_isExtReal hmN)
    (by rw [XCMPLX_0.add_comm (nat_isComplex hn1N) (nat_isComplex hn2N)]; exact NAT_1.th11 hn2N hn1N) hnm
  have hsm := COMSEQ_1.isComplexSequence_apply_isComplex hs (n := m)
  have hsm0 : FUNCT_1.apply s m ≠ ∅ := (COMSEQ_1.th4 hs).mp hnz m hm
  rw [finv_apply hs hm, th1 hsm hg hsm0 hlim]
  have hsm_a := cabs_isReal (FUNCT_1.apply s m)
  have hsm_pos : (∅ : TarskiSet.{u}) <ᵉ COMPLEX1.cabs (FUNCT_1.apply s m) := (COMPLEX1.th47 hsm).mp hsm0
  have hprod_pos : (∅ : TarskiSet.{u}) <ᵉ COMPLEX1.cabs (FUNCT_1.apply s m) *ᶜ COMPLEX1.cabs (lim s) :=
    XREAL_1.th129 hsm_a hga hsm_pos hga_pos
  have hden_lt : (COMPLEX1.cabs (lim s) *ᶜ COMPLEX1.cabs (lim s)) /ᶜ two <ᵉ
      COMPLEX1.cabs (FUNCT_1.apply s m) *ᶜ COMPLEX1.cabs (lim s) := by
    have h := XREAL_1.th68 (XREAL_0.div_isReal hga two_isReal) hsm_a hga hga_pos (hlb m hm h1m)
    have heq : (COMPLEX1.cabs (lim s) /ᶜ two) *ᶜ COMPLEX1.cabs (lim s) =
        (COMPLEX1.cabs (lim s) *ᶜ COMPLEX1.cabs (lim s)) /ᶜ two := by
      rw [XCMPLX_0.def9, XCMPLX_0.def9,
          ← XCMPLX_1.th4 (cabs_isComplex (lim s)) (XCMPLX_0.inv_isComplex two_isComplex) (cabs_isComplex (lim s)),
          XCMPLX_0.mul_comm (XCMPLX_0.inv_isComplex two_isComplex) (cabs_isComplex (lim s)),
          XCMPLX_1.th4 (cabs_isComplex (lim s)) (cabs_isComplex (lim s)) (XCMPLX_0.inv_isComplex two_isComplex)]
    rw [heq] at h; exact h
  have hnum_lt := hb2 m hm h2m
  have hq_eq : q = p *ᶜ ((COMPLEX1.cabs (lim s) *ᶜ COMPLEX1.cabs (lim s)) /ᶜ two) := by
    unfold q
    rw [XCMPLX_0.def9, XCMPLX_0.def9,
        XCMPLX_1.th4 (real_isComplex hp) (real_isComplex hga2) (XCMPLX_0.inv_isComplex two_isComplex)]
  have hpden : q <ᵉ p *ᶜ (COMPLEX1.cabs (FUNCT_1.apply s m) *ᶜ COMPLEX1.cabs (lim s)) := by
    rw [hq_eq]
    have h := XREAL_1.th68 (XREAL_0.div_isReal hga2 two_isReal) (XREAL_0.mul_isReal hsm_a hga) hp hp0 hden_lt
    rw [XCMPLX_0.mul_comm (real_isComplex (XREAL_0.div_isReal hga2 two_isReal)) (real_isComplex hp),
        XCMPLX_0.mul_comm (real_isComplex (XREAL_0.mul_isReal hsm_a hga)) (real_isComplex hp)] at h
    exact h
  have hnum_lt2 := lt_trans (cabs_isReal _) hq
    (XREAL_0.mul_isReal hp (XREAL_0.mul_isReal hsm_a hga)) hnum_lt hpden
  have hinv_pos : (∅ : TarskiSet.{u}) <ᵉ (COMPLEX1.cabs (FUNCT_1.apply s m) *ᶜ COMPLEX1.cabs (lim s))⁻¹ᶜ := by
    have h1 := XREAL_1.th139 one_isReal (XREAL_0.mul_isReal hsm_a hga) zero_lt_one hprod_pos
    rwa [XCMPLX_1.th215 (real_isComplex (XREAL_0.mul_isReal hsm_a hga))] at h1
  have hdiv := XREAL_1.th68 (cabs_isReal _) (XREAL_0.mul_isReal hp (XREAL_0.mul_isReal hsm_a hga))
    (XREAL_0.inv_isReal (XREAL_0.mul_isReal hsm_a hga)) hinv_pos hnum_lt2
  have hL : COMPLEX1.cabs (FUNCT_1.apply s m -ᶜ lim s) *ᶜ
      (COMPLEX1.cabs (FUNCT_1.apply s m) *ᶜ COMPLEX1.cabs (lim s))⁻¹ᶜ =
      COMPLEX1.cabs (FUNCT_1.apply s m -ᶜ lim s) /ᶜ
      (COMPLEX1.cabs (FUNCT_1.apply s m) *ᶜ COMPLEX1.cabs (lim s)) := rfl
  have hR : (p *ᶜ (COMPLEX1.cabs (FUNCT_1.apply s m) *ᶜ COMPLEX1.cabs (lim s))) *ᶜ
      (COMPLEX1.cabs (FUNCT_1.apply s m) *ᶜ COMPLEX1.cabs (lim s))⁻¹ᶜ = p := by
    rw [← XCMPLX_1.th4 (real_isComplex hp) (real_isComplex (XREAL_0.mul_isReal hsm_a hga))
        (XCMPLX_0.inv_isComplex (real_isComplex (XREAL_0.mul_isReal hsm_a hga))),
        mul_inv_c (real_isComplex (XREAL_0.mul_isReal hsm_a hga)) (fun h => hprod_pos.2 h.symm),
        mul_one_c (real_isComplex hp)]
  rw [hL, hR] at hdiv; exact hdiv

/-- `COMSEQ_2:35` (`Th35`) — `lim (s⁻¹) = (lim s)⁻¹`. -/
theorem th35 {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) (hc : isConvergent s)
    (hlim : lim s ≠ ∅) (hnz : COMSEQ_1.isNonZero s) :
    lim (VALUED_1.finv s) = (lim s)⁻¹ᶜ := by
  have hinv_c := th34 hs hc hlim hnz
  have hg := lim_isComplex hc
  have h1 : VALUED_1.fmul s (VALUED_1.finv s) = FUNCOP_1.mapsTo NUMBERS.NAT FUNCT_3.one := by
    refine (COMSEQ_1.seq_eq_iff (COMSEQ_1.fmul_isComplexSequence hs (COMSEQ_1.finv_isComplexSequence hs))
      (const_isComplexSequence one_isComplex)).mpr fun n hn => ?_
    rw [fmul_apply hs (COMSEQ_1.finv_isComplexSequence hs) hn, finv_apply hs hn,
        mul_inv_c (COMSEQ_1.isComplexSequence_apply_isComplex hs) ((COMSEQ_1.th4 hs).mp hnz n hn),
        FUNCOP_1.th7 hn]
  have hprod : lim s *ᶜ lim (VALUED_1.finv s) = FUNCT_3.one := by
    rw [← th30 hs (COMSEQ_1.finv_isComplexSequence hs) hc hinv_c, h1]
    exact th10 (const_isComplexSequence one_isComplex) one_isComplex
      (fun n hn => FUNCOP_1.th7 hn)
  have hli := lim_isComplex hinv_c
  calc lim (VALUED_1.finv s)
      = FUNCT_3.one *ᶜ lim (VALUED_1.finv s) := (one_mul_c hli).symm
    _ = ((lim s)⁻¹ᶜ *ᶜ lim s) *ᶜ lim (VALUED_1.finv s) := by
        rw [XCMPLX_0.mul_comm (XCMPLX_0.inv_isComplex hg) hg, mul_inv_c hg hlim]
    _ = (lim s)⁻¹ᶜ *ᶜ (lim s *ᶜ lim (VALUED_1.finv s)) :=
        (XCMPLX_1.th4 (XCMPLX_0.inv_isComplex hg) hg hli).symm
    _ = (lim s)⁻¹ᶜ *ᶜ FUNCT_3.one := by rw [hprod]
    _ = (lim s)⁻¹ᶜ := mul_one_c (XCMPLX_0.inv_isComplex hg)

-- COMSEQ_2:36 is canceled in MML.

/-- `COMSEQ_2:37` — `lim (s⁻¹)*' = ((lim s)*')⁻¹`. -/
theorem th37 {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) (hc : isConvergent s)
    (hlim : lim s ≠ ∅) (hnz : COMSEQ_1.isNonZero s) :
    lim (conj (VALUED_1.finv s)) = (COMPLEX1.conj (lim s))⁻¹ᶜ := by
  have hcs := conj_isComplexSequence hs
  have hcc := conj_isConvergent hs hc
  have hcl : lim (conj s) ≠ ∅ := by
    rw [th12 hs hc]
    intro h0
    have hinv := COMPLEX1.conj_involutive (lim_isComplex hc)
    rw [h0, COMPLEX1.th28] at hinv
    exact hlim hinv.symm
  rw [← th6 hs, th35 hcs hcc hcl (th3 hs hnz), th12 hs hc]

/-- `COMSEQ_2:38` (`Th38`) — `s9 /" s` is convergent. -/
theorem th38 {s s9 : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence s) (hs9 : COMSEQ_1.isComplexSequence s9)
    (hc9 : isConvergent s9) (hc : isConvergent s) (hlim : lim s ≠ ∅) (hnz : COMSEQ_1.isNonZero s) :
    isConvergent (VALUED_1.fdiv s9 s) :=
  mul_isConvergent hs9 (COMSEQ_1.finv_isComplexSequence hs) hc9 (th34 hs hc hlim hnz)

/-- `COMSEQ_2:39` (`Th39`) — `lim (s9 /" s) = lim s9 / lim s`. -/
theorem th39 {s s9 : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence s) (hs9 : COMSEQ_1.isComplexSequence s9)
    (hc9 : isConvergent s9) (hc : isConvergent s) (hlim : lim s ≠ ∅) (hnz : COMSEQ_1.isNonZero s) :
    lim (VALUED_1.fdiv s9 s) = lim s9 /ᶜ lim s := by
  rw [VALUED_1.fdiv, th30 hs9 (COMSEQ_1.finv_isComplexSequence hs) hc9 (th34 hs hc hlim hnz),
      th35 hs hc hlim hnz]
  rfl

-- COMSEQ_2:40 is canceled in MML.

/-- `COMSEQ_2:41` — `lim (s9 /" s)*' = (lim s9)*' / (lim s)*'`. -/
theorem th41 {s s9 : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence s) (hs9 : COMSEQ_1.isComplexSequence s9)
    (hc9 : isConvergent s9) (hc : isConvergent s) (hlim : lim s ≠ ∅) (hnz : COMSEQ_1.isNonZero s) :
    lim (conj (VALUED_1.fdiv s9 s)) = COMPLEX1.conj (lim s9) /ᶜ COMPLEX1.conj (lim s) := by
  rw [th12 (COMSEQ_1.fdiv_isComplexSequence hs9 hs) (th38 hs hs9 hc9 hc hlim hnz),
      th39 hs hs9 hc9 hc hlim hnz, COMPLEX1.th37 (lim_isComplex hc9) (lim_isComplex hc)]

private theorem zero_mul_bounded_helper {s s1 : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence s) (hs1 : COMSEQ_1.isComplexSequence s1)
    (hc : isConvergent s) (hb : isBounded s1) (hlim : lim s = ∅) :
    ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply (VALUED_1.fmul s s1) m -ᶜ ∅) <ᵉ p := by
  obtain ⟨R, hR, hR0, hRbound⟩ := (th8 hs1).mp hb
  have hRne : R ≠ ∅ := fun h => hR0.2 h.symm
  intro p hp hp0
  have hq : XREAL_0.isReal (p /ᶜ R) := XREAL_0.div_isReal hp hR
  have hq0 : (∅ : TarskiSet.{u}) <ᵉ p /ᶜ R := XREAL_1.th139 hp hR hp0 hR0
  obtain ⟨n, hn, hbound⟩ := lim_spec hc (p /ᶜ R) hq hq0
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  have hsm := COMSEQ_1.isComplexSequence_apply_isComplex hs (n := m)
  have hs1m := COMSEQ_1.isComplexSequence_apply_isComplex hs1 (n := m)
  have hbm := hbound m hm hnm
  rw [hlim, sub_zero_eq hsm] at hbm
  rw [fmul_apply hs hs1 hm, sub_zero_eq (XCMPLX_0.mul_isComplex hsm hs1m),
      COMPLEX1.th65 hsm hs1m]
  have hmul := XREAL_1.th96 (cabs_isReal _) hq (cabs_isReal _) hR
    (COMPLEX1.th46 hsm) (COMPLEX1.th46 hs1m) hbm (hRbound m hm)
  rw [XCMPLX_1.th87 (real_isComplex hp) (real_isComplex hR) hRne] at hmul
  exact hmul

/-- `COMSEQ_2:42` (`Th42`) — `s` convergent to `0` and `s1` bounded ⇒ `s (#) s1` is convergent. -/
theorem th42 {s s1 : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence s) (hs1 : COMSEQ_1.isComplexSequence s1)
    (hc : isConvergent s) (hb : isBounded s1) (hlim : lim s = ∅) :
    isConvergent (VALUED_1.fmul s s1) :=
  ⟨∅, zero_isComplex, zero_mul_bounded_helper hs hs1 hc hb hlim⟩

/-- `COMSEQ_2:43` (`Th43`) — `s` convergent to `0` and `s1` bounded ⇒ `lim (s (#) s1) = 0`. -/
theorem th43 {s s1 : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence s) (hs1 : COMSEQ_1.isComplexSequence s1)
    (hc : isConvergent s) (hb : isBounded s1) (hlim : lim s = ∅) :
    lim (VALUED_1.fmul s s1) = ∅ :=
  ((def6 (COMSEQ_1.fmul_isComplexSequence hs hs1) (th42 hs hs1 hc hb hlim)
    (zero_isComplex)).mpr
    (zero_mul_bounded_helper hs hs1 hc hb hlim)).symm

-- COMSEQ_2:44 is canceled in MML.

/-- `COMSEQ_2:45` — `s` convergent to `0` and `s1` bounded ⇒ `lim (s (#) s1)*' = 0`. -/
theorem th45 {s s1 : TarskiSet.{u}}
    (hs : COMSEQ_1.isComplexSequence s) (hs1 : COMSEQ_1.isComplexSequence s1)
    (hc : isConvergent s) (hb : isBounded s1) (hlim : lim s = ∅) :
    lim (conj (VALUED_1.fmul s s1)) = ∅ := by
  rw [th12 (COMSEQ_1.fmul_isComplexSequence hs hs1) (th42 hs hs1 hc hb hlim),
      th43 hs hs1 hc hb hlim, COMPLEX1.th28]

end COMSEQ_2
