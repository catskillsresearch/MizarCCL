module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.XXREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.NEWTON
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.CONNSP_2

/-!
# MizarCCL.URYSOHN1 — Dyadic Numbers and T_4 Spaces (Urysohn's Lemma Preparation)

Translation of Mizar MML article `URYSOHN1` (Józef Białas & Andrzej Trybulec, 1992).
Covers:
- `dyadic` (`Def1`), `DYADIC` (`Def2`), `DOM` (`Def3`), `dyad` (`Def4`), `axis` (`Def5`),
  `Nbhd` (`Def6` / synonym for `CONNSP_2.isNeighborhoodOfPoint`), `T_1` redefinition (`Def7`),
  and `isBetween` (`Def8`)
- Registrations: `dyadic n`, `DYADIC`, and `DOM` are nonempty
- All 24 theorems (`th1`–`th24`): dyadic rational arithmetic in `[0, 1]`,
  neighborhood characterizations of open sets, `T_1`/regular/normal separation,
  and Urysohn's dyadic refinement step (`th24`).
-/

@[expose] public section

namespace URYSOHN1

attribute [local instance] Classical.propDecidable

open TarskiSet XCMPLX_0 XXREAL_0 PRE_TOPC TOPS_1

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

universe u

-- =========================================================================
-- Private helpers (set theory & real/natural arithmetic)
-- =========================================================================

private theorem subset_antisymm {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  TARSKI.extensionality fun x => ⟨h1 x, h2 x⟩

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (hne : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X :=
  Classical.byContradiction fun h =>
    hne (TARSKI.extensionality fun x =>
      ⟨fun hx => absurd ⟨x, hx⟩ h, fun hx => absurd hx (not_mem_empty x)⟩)

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  ORDINAL1.empty_isNatural

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) :=
  ARYTM_3.lm2

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  NUMBERS.th15 _ (NUMBERS.th17 _ ((ORDINAL1.def12 _).mp hn))

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XCMPLX_0.isComplex n :=
  XCMPLX_0.real_isComplex (nat_isReal hn)

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := nat_isReal zero_isNatural
private theorem zero_isComplex : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) := nat_isComplex zero_isNatural
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := nat_isReal one_isNatural
private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) := nat_isComplex one_isNatural

private theorem zero_ne_one : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := by
  intro h
  have h1 : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
  rw [← h] at h1
  exact not_mem_empty _ h1

private theorem zero_add {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : ∅ +ᶜ a = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex zero_isReal zero_isReal hr hs,
      ARYTM_0.add_comm zero_isReal hr, ARYTM_0.th11 hr zero_isReal rfl,
      ARYTM_0.add_comm zero_isReal hs, ARYTM_0.th11 hs zero_isReal rfl]

private theorem mul_one {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a *ᶜ FUNCT_3.one = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ARYTM_0.mkComplex FUNCT_3.one ∅ :=
    ((ARYTM_0.def5 FUNCT_3.one ∅).1 rfl).symm
  rw [h1, XCMPLX_0.mul_mkComplex hr hs one_isReal zero_isReal,
      ARYTM_0.th19 hr one_isReal rfl, ARYTM_0.th12 hs zero_isReal rfl, ARYTM_0.opp_zero,
      ARYTM_0.th11 hr zero_isReal rfl, ARYTM_0.th12 hr zero_isReal rfl,
      ARYTM_0.th19 hs one_isReal rfl, ARYTM_0.add_comm zero_isReal hs,
      ARYTM_0.th11 hs zero_isReal rfl]

private theorem zero_mul {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : ∅ *ᶜ a = ∅ := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  rw [XCMPLX_0.lm1, XCMPLX_0.mul_mkComplex zero_isReal zero_isReal hr hs,
      ARYTM_0.mul_comm zero_isReal hr, ARYTM_0.th12 hr zero_isReal rfl,
      ARYTM_0.mul_comm zero_isReal hs, ARYTM_0.th12 hs zero_isReal rfl,
      ARYTM_0.opp_zero, ARYTM_0.th11 zero_isReal zero_isReal rfl]

private theorem right_distrib {a b c : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (hc : XCMPLX_0.isComplex c) :
    (a +ᶜ b) *ᶜ c = a *ᶜ c +ᶜ b *ᶜ c := by
  rw [XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex ha hb) hc, XCMPLX_1.th8 hc ha hb,
      XCMPLX_0.mul_comm hc ha, XCMPLX_0.mul_comm hc hb]

private theorem two_eq_one_add_one : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
  have h2 := XCMPLX_1.th11 one_isComplex
  have h2c : XCMPLX_0.isComplex (XCMPLX_1.two : TarskiSet.{u}) :=
    nat_isComplex (ORDINAL1.succ_isNatural one_isNatural)
  rw [mul_one h2c] at h2
  exact h2

private theorem two_isNatural : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) := by
  rw [two_eq_one_add_one]
  exact NAT_1.add_isNatural one_isNatural one_isNatural

private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) := nat_isReal two_isNatural
private theorem two_isComplex : XCMPLX_0.isComplex (XCMPLX_1.two : TarskiSet.{u}) := nat_isComplex two_isNatural

private theorem rE {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  XREAL_0.real_isExtReal hx

private theorem le_antisymm {a b : TarskiSet.{u}} (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 ha hb h1 h2

private theorem le_trans {a b c : TarskiSet.{u}} (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b)
    (hc : XXREAL_0.isExtReal c) (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 ha hb hc h1 h2

private theorem lt_trans {a b c : TarskiSet.{u}} (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b)
    (hc : XXREAL_0.isExtReal c) (h1 : a <ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans ha hb hc h1.1 h2.1, fun heq => h1.2 (le_antisymm ha hb h1.1 (heq ▸ h2.1))⟩

private theorem lt_of_lt_of_le {a b c : TarskiSet.{u}} (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b)
    (hc : XXREAL_0.isExtReal c) (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c :=
  ⟨le_trans ha hb hc h1.1 h2, fun heq => h1.2 (le_antisymm ha hb h1.1 (heq ▸ h2))⟩

private theorem not_lt_iff_le {a b : TarskiSet.{u}} (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) :
    ¬ (a <ᵉ b) ↔ b ≤ᵉ a := by
  constructor
  · intro h
    rcases XXREAL_0.le_connected ha hb with hab | hba
    · by_cases heq : a = b
      · rw [heq]; exact XXREAL_0.le_refl hb
      · exact absurd ⟨hab, heq⟩ h
    · exact hba
  · intro hba hlt
    exact hlt.2 (le_antisymm ha hb hlt.1 hba)

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one : TarskiSet.{u}) :=
  ⟨NAT_1.th2 one_isNatural, zero_ne_one⟩

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ (XCMPLX_1.two : TarskiSet.{u}) := by
  have h12 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
    rw [two_eq_one_add_one]
    exact XREAL_1.th29 one_isReal one_isReal zero_lt_one
  exact lt_trans (rE zero_isReal) (rE one_isReal) (rE two_isReal) zero_lt_one h12

private theorem pow2_isNatural {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ORDINAL1.isNatural (NEWTON.pow XCMPLX_1.two n) :=
  NEWTON.pow_isNatural two_isNatural hn

private theorem pow2_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XREAL_0.isReal (NEWTON.pow XCMPLX_1.two n) :=
  nat_isReal (pow2_isNatural hn)

private theorem pow2_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XCMPLX_0.isComplex (NEWTON.pow XCMPLX_1.two n) :=
  nat_isComplex (pow2_isNatural hn)

private theorem pow2_pos {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    (∅ : TarskiSet.{u}) <ᵉ NEWTON.pow XCMPLX_1.two n :=
  NEWTON.th83 two_isReal hn zero_lt_two

private theorem pow2_ne_zero {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    NEWTON.pow XCMPLX_1.two n ≠ ∅ :=
  (pow2_pos hn).2.symm

private theorem pow2_succ {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    NEWTON.pow XCMPLX_1.two (n +ᶜ FUNCT_3.one) = NEWTON.pow XCMPLX_1.two n *ᶜ XCMPLX_1.two :=
  NEWTON.th6 two_isComplex hn

private theorem div_zero_num {c : TarskiSet.{u}} (hc : XCMPLX_0.isComplex c) :
    (∅ : TarskiSet.{u}) /ᶜ c = ∅ := by
  rw [XCMPLX_0.def9]
  exact zero_mul (XCMPLX_0.inv_isComplex hc)

private theorem div_self_eq_one {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hne : a ≠ ∅) :
    a /ᶜ a = FUNCT_3.one :=
  XCMPLX_1.th60 ha hne

private theorem div_one_den {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    a /ᶜ FUNCT_3.one = a := by
  have h := XCMPLX_1.th51 ha one_isComplex zero_ne_one.symm
  rw [XCMPLX_1.th60 one_isComplex zero_ne_one.symm] at h
  exact h.symm

private theorem div_mul_two_cancel {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) (_hb0 : b ≠ ∅) :
    (a *ᶜ XCMPLX_1.two) /ᶜ (b *ᶜ XCMPLX_1.two) = a /ᶜ b := by
  have h2ne : (XCMPLX_1.two : TarskiSet.{u}) ≠ ∅ := zero_lt_two.2.symm
  exact (XCMPLX_1.th91 ha hb two_isComplex h2ne).symm


private theorem one_mul {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_comm one_isComplex ha, mul_one ha]

private theorem nat_even_or_odd {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    (∃ m, ORDINAL1.isNatural m ∧ k = m *ᶜ XCMPLX_1.two) ∨
    (∃ m, ORDINAL1.isNatural m ∧ k = (m *ᶜ XCMPLX_1.two) +ᶜ FUNCT_3.one) := by
  have hP := NAT_1.sch_NatInd
    (P := fun j => (∃ m, ORDINAL1.isNatural m ∧ j = m *ᶜ XCMPLX_1.two) ∨
      (∃ m, ORDINAL1.isNatural m ∧ j = (m *ᶜ XCMPLX_1.two) +ᶜ FUNCT_3.one))
    (Or.inl ⟨∅, zero_isNatural, (zero_mul two_isComplex).symm⟩)
    (fun j hj ih => by
      rcases ih with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
      · exact Or.inr ⟨m, hm, rfl⟩
      · refine Or.inl ⟨m +ᶜ FUNCT_3.one, NAT_1.add_isNatural hm one_isNatural, ?_⟩
        rw [right_distrib (nat_isComplex hm) one_isComplex two_isComplex, one_mul two_isComplex,
            ← XCMPLX_1.th1 (nat_isComplex (NAT_1.mul_isNatural hm two_isNatural)) one_isComplex one_isComplex, ← two_eq_one_add_one])
  exact hP k hk

private theorem mul_two_le_cancel {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : (a *ᶜ XCMPLX_1.two) ≤ᵉ (b *ᶜ XCMPLX_1.two)) : a ≤ᵉ b :=
  (not_lt_iff_le (rE hb) (rE ha)).mp fun hlt =>
    have hmul : (b *ᶜ XCMPLX_1.two) <ᵉ (a *ᶜ XCMPLX_1.two) :=
      XREAL_1.th68 hb ha two_isReal zero_lt_two hlt
    hmul.2 (le_antisymm (rE (XREAL_0.mul_isReal hb two_isReal))
      (rE (XREAL_0.mul_isReal ha two_isReal)) hmul.1 h)

private theorem mul_two_lt_cancel {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h : (a *ᶜ XCMPLX_1.two) <ᵉ (b *ᶜ XCMPLX_1.two)) : a <ᵉ b :=
  ⟨mul_two_le_cancel ha hb h.1, fun heq => h.2 (congrArg (fun z => z *ᶜ XCMPLX_1.two) heq)⟩

private theorem succ_mul_two {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    ((k +ᶜ FUNCT_3.one) *ᶜ XCMPLX_1.two) = ((k *ᶜ XCMPLX_1.two) +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
  rw [right_distrib (nat_isComplex hk) one_isComplex two_isComplex, one_mul two_isComplex,
      ← XCMPLX_1.th1 (nat_isComplex (NAT_1.mul_isNatural hk two_isNatural)) one_isComplex one_isComplex,
      ← two_eq_one_add_one]

private theorem even_ne_odd {m k : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hk : ORDINAL1.isNatural k) :
    (m *ᶜ XCMPLX_1.two) ≠ (k *ᶜ XCMPLX_1.two) +ᶜ FUNCT_3.one := by
  have hP := NAT_1.sch_NatInd
    (P := fun a => ∀ b, ORDINAL1.isNatural b → (a *ᶜ XCMPLX_1.two) ≠ (b *ᶜ XCMPLX_1.two) +ᶜ FUNCT_3.one)
    (fun b hb heq => by
      rw [zero_mul two_isComplex] at heq
      have hge : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (b *ᶜ XCMPLX_1.two) +ᶜ FUNCT_3.one :=
        XREAL_1.th31 (nat_isReal (NAT_1.mul_isNatural hb two_isNatural)) one_isReal
          (NAT_1.th2 (NAT_1.mul_isNatural hb two_isNatural))
      rw [← heq] at hge
      exact zero_ne_one (le_antisymm (rE zero_isReal) (rE one_isReal) zero_lt_one.1 hge))
    (fun a ha ih b hb heq => by
      rcases NAT_1.th6 hb with rfl | ⟨b', hb', rfl⟩
      · rw [zero_mul two_isComplex, zero_add one_isComplex,
            right_distrib (nat_isComplex ha) one_isComplex two_isComplex, one_mul two_isComplex] at heq
        have h2le : (XCMPLX_1.two : TarskiSet.{u}) ≤ᵉ (a *ᶜ XCMPLX_1.two) +ᶜ XCMPLX_1.two :=
          XREAL_1.th31 (nat_isReal (NAT_1.mul_isNatural ha two_isNatural)) two_isReal
            (NAT_1.th2 (NAT_1.mul_isNatural ha two_isNatural))
        rw [heq] at h2le
        have h12 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
          rw [two_eq_one_add_one]; exact XREAL_1.th29 one_isReal one_isReal zero_lt_one
        exact h12.2 (le_antisymm (rE one_isReal) (rE two_isReal) h12.1 h2le)
      · rw [right_distrib (nat_isComplex ha) one_isComplex two_isComplex, one_mul two_isComplex,
            right_distrib (nat_isComplex hb') one_isComplex two_isComplex, one_mul two_isComplex,
            ← XCMPLX_1.th1 (nat_isComplex (NAT_1.mul_isNatural hb' two_isNatural)) two_isComplex one_isComplex,
            XCMPLX_0.add_comm two_isComplex one_isComplex,
            XCMPLX_1.th1 (nat_isComplex (NAT_1.mul_isNatural hb' two_isNatural)) one_isComplex two_isComplex] at heq
        exact ih b' hb' (XCMPLX_1.th2 (nat_isComplex (NAT_1.mul_isNatural ha two_isNatural))
          (nat_isComplex (NAT_1.add_isNatural (NAT_1.mul_isNatural hb' two_isNatural) one_isNatural))
          two_isComplex heq))
  exact hP m hm k hk
/-- Mizar `URYSOHN1:def 1`: `dyadic(n) = {i / 2|^n : i ∈ NAT, i ≤ 2|^n}`. -/
noncomputable def dyadic (n : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep NUMBERS.REAL
    (fun x => ∃ i, ORDINAL1.isNatural i ∧ i ≤ᵉ NEWTON.pow XCMPLX_1.two n ∧
      x = i /ᶜ NEWTON.pow XCMPLX_1.two n)

theorem mem_dyadic_iff {n x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    x ∈ dyadic n ↔ ∃ i, ORDINAL1.isNatural i ∧ i ≤ᵉ NEWTON.pow XCMPLX_1.two n ∧
      x = i /ᶜ NEWTON.pow XCMPLX_1.two n := by
  unfold dyadic; rw [AXIOMS.sep_iff]
  refine ⟨fun h => h.2, fun ⟨i, hi, hle, hx⟩ => ⟨?_, i, hi, hle, hx⟩⟩
  rw [hx]
  exact (XREAL_0.def1 _).mp (XREAL_0.div_isReal (nat_isReal hi) (pow2_isReal hn))

/-- Mizar `URYSOHN1:def 2`: `DYADIC = {a ∈ REAL : ∃ n ∈ NAT, a ∈ dyadic(n)}`. -/
noncomputable def DYADIC : TarskiSet.{u} :=
  AXIOMS.sep NUMBERS.REAL (fun a => ∃ n, ORDINAL1.isNatural n ∧ a ∈ dyadic n)

theorem mem_DYADIC_iff {a : TarskiSet.{u}} :
    a ∈ DYADIC ↔ ∃ n, ORDINAL1.isNatural n ∧ a ∈ dyadic n := by
  unfold DYADIC; rw [AXIOMS.sep_iff]
  refine ⟨fun h => h.2, fun ⟨n, hn, ha⟩ => ⟨((AXIOMS.sep_iff _ _ a).mp ha).1, n, hn, ha⟩⟩

/-- Mizar `URYSOHN1:def 3`: `DOM = halfline(0) ∪ DYADIC ∪ right_open_halfline(1)`. -/
noncomputable def DOM : TarskiSet.{u} :=
  XXREAL_1.openInt XXREAL_0.negInfty (∅ : TarskiSet.{u}) ∪ DYADIC ∪
    XXREAL_1.halfOpenR (FUNCT_3.one : TarskiSet.{u}) XXREAL_0.posInfty

/-- Mizar `URYSOHN1:1`: every `x ∈ dyadic(n)` satisfies `0 ≤ x ≤ 1`. -/
theorem th1 {n x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hx : x ∈ dyadic n) :
    (∅ : TarskiSet.{u}) ≤ᵉ x ∧ x ≤ᵉ (FUNCT_3.one : TarskiSet.{u}) := by
  rcases (mem_dyadic_iff hn).mp hx with ⟨i, hi, hle, rfl⟩
  have hp := pow2_pos hn
  have hpr := pow2_isReal hn
  have hir := nat_isReal hi
  constructor
  · have h := XREAL_1.th72 hir zero_isReal hpr hp.1 (NAT_1.th2 hi)
    rwa [div_zero_num (pow2_isComplex hn)] at h
  · have h := XREAL_1.th72 hpr hir hpr hp.1 hle
    rwa [div_self_eq_one (pow2_isComplex hn) (pow2_ne_zero hn)] at h

/-- Mizar `URYSOHN1:6`: `0 ∈ dyadic(n)` and `1 ∈ dyadic(n)`. -/
theorem th6 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    (∅ : TarskiSet.{u}) ∈ dyadic n ∧ (FUNCT_3.one : TarskiSet.{u}) ∈ dyadic n := by
  constructor
  · exact (mem_dyadic_iff hn).mpr ⟨∅, zero_isNatural, (pow2_pos hn).1, (div_zero_num (pow2_isComplex hn)).symm⟩
  · exact (mem_dyadic_iff hn).mpr ⟨NEWTON.pow XCMPLX_1.two n, pow2_isNatural hn,
      XXREAL_0.le_refl (XREAL_0.real_isExtReal (pow2_isReal hn)),
      (div_self_eq_one (pow2_isComplex hn) (pow2_ne_zero hn)).symm⟩

/-- Registration: `dyadic(n)` is nonempty. -/
theorem dyadic_nonempty {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    dyadic n ≠ (∅ : TarskiSet.{u}) :=
  fun h => not_mem_empty (∅ : TarskiSet.{u}) (h ▸ (th6 hn).1)

/-- Registration: `DYADIC` is nonempty. -/
theorem DYADIC_nonempty : (DYADIC : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) :=
  fun h => not_mem_empty (∅ : TarskiSet.{u})
    (h ▸ (mem_DYADIC_iff (a := (∅ : TarskiSet.{u}))).mpr ⟨∅, zero_isNatural, (th6 zero_isNatural).1⟩)

/-- Registration: `DOM` is nonempty. -/
theorem DOM_nonempty : (DOM : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have h0 : (∅ : TarskiSet.{u}) ∈ DYADIC := mem_DYADIC_iff.mpr ⟨∅, zero_isNatural, (th6 zero_isNatural).1⟩
  have h1 : (∅ : TarskiSet.{u}) ∈ DOM :=
    (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def3 _ _ _).mpr (Or.inr h0)))
  exact not_mem_empty _ (h ▸ h1)

/-- Mizar `URYSOHN1:2`: `dyadic(0) = {0, 1}`. -/
theorem th2 : dyadic (∅ : TarskiSet.{u}) = TARSKI.upair (∅ : TarskiSet.{u}) FUNCT_3.one := by
  apply TARSKI.extensionality; intro x
  rw [mem_dyadic_iff zero_isNatural, TARSKI.def2, NEWTON.th4]
  constructor
  · rintro ⟨i, hi, hle, rfl⟩
    rw [div_one_den (nat_isComplex hi)]
    by_cases h0 : i = (∅ : TarskiSet.{u})
    · exact Or.inl h0
    · right
      have h1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i := by
        rcases NAT_1.th6 hi with rfl | ⟨k, hk, rfl⟩
        · exact absurd rfl h0
        · exact XREAL_1.th31 (nat_isReal hk) one_isReal (NAT_1.th2 hk)
      exact le_antisymm (XREAL_0.real_isExtReal (nat_isReal hi))
        (XREAL_0.real_isExtReal one_isReal) hle h1
  · rintro (rfl | rfl)
    · exact ⟨∅, zero_isNatural, zero_lt_one.1, (div_one_den (nat_isComplex zero_isNatural)).symm⟩
    · exact ⟨FUNCT_3.one, one_isNatural, XXREAL_0.le_refl (XREAL_0.real_isExtReal one_isReal),
        (div_one_den (nat_isComplex one_isNatural)).symm⟩

/-- Mizar `URYSOHN1:3`: `dyadic(1) = {0, 1/2, 1}`. -/
theorem th3 :
    dyadic (FUNCT_3.one : TarskiSet.{u}) =
      TARSKI.upair (∅ : TarskiSet.{u}) ((FUNCT_3.one : TarskiSet.{u}) /ᶜ XCMPLX_1.two) ∪
        TARSKI.singleton (FUNCT_3.one : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro x
  rw [mem_dyadic_iff one_isNatural, XBOOLE_0.def3, TARSKI.def2, TARSKI.def1, NEWTON.th5 two_isComplex]
  constructor
  · rintro ⟨i, hi, hle, rfl⟩
    rcases NAT_1.th6 hi with rfl | ⟨k, hk, rfl⟩
    · exact Or.inl (Or.inl (div_zero_num two_isComplex))
    · rcases NAT_1.th6 hk with rfl | ⟨m, hm, rfl⟩
      · rw [zero_add (nat_isComplex one_isNatural)]
        exact Or.inl (Or.inr rfl)
      · have h2le : XCMPLX_1.two ≤ᵉ ((m +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) := by
          have h1 : FUNCT_3.one ≤ᵉ (m +ᶜ FUNCT_3.one) :=
            XREAL_1.th31 (nat_isReal hm) one_isReal (NAT_1.th2 hm)
          rw [two_eq_one_add_one]; exact (XREAL_1.th6 one_isReal (nat_isReal (NAT_1.add_isNatural hm one_isNatural)) one_isReal).mp h1
        have heq : (m +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = XCMPLX_1.two :=
          le_antisymm
            (XREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural (NAT_1.add_isNatural hm one_isNatural) one_isNatural)))
            (XREAL_0.real_isExtReal two_isReal) hle h2le
        rw [heq]
        exact Or.inr (div_self_eq_one two_isComplex (fun h => zero_lt_two.2 h.symm))
  · rintro ((rfl | rfl) | rfl)
    · exact ⟨∅, zero_isNatural, zero_lt_two.1, (div_zero_num two_isComplex).symm⟩
    · exact ⟨FUNCT_3.one, one_isNatural, two_eq_one_add_one ▸ (XREAL_1.th29 one_isReal one_isReal zero_lt_one).1, rfl⟩
    · exact ⟨XCMPLX_1.two, two_isNatural, XXREAL_0.le_refl (XREAL_0.real_isExtReal two_isReal),
        (div_self_eq_one two_isComplex (fun h => zero_lt_two.2 h.symm)).symm⟩

/-- Mizar `URYSOHN1:def 4`: `dyad(n)` is the finite sequence on `Seg(2|^n + 1)`
with `dyad(n).i = (i - 1) / 2|^n`. -/
noncomputable def dyad (n : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (FINSEQ_1.Seg (NEWTON.pow XCMPLX_1.two n +ᶜ FUNCT_3.one)) (dyadic n))
    (fun p => ∃ i, i ∈ FINSEQ_1.Seg (NEWTON.pow XCMPLX_1.two n +ᶜ FUNCT_3.one) ∧
      p = TARSKI.pair i ((i -ᶜ FUNCT_3.one) /ᶜ NEWTON.pow XCMPLX_1.two n))

/-- Mizar `URYSOHN1:4`: `dyad(n)` is a FinSequence with `dom (dyad n) = Seg (2|^n + 1)`
and `rng (dyad n) = dyadic n`. -/
theorem th4 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    RELAT_1.isRelation (dyad n) ∧ FUNCT_1.isFunction (dyad n) ∧
    RELAT_1.dom (dyad n) = FINSEQ_1.Seg (NEWTON.pow XCMPLX_1.two n +ᶜ FUNCT_3.one) ∧
    RELAT_1.rng (dyad n) = dyadic n ∧
    ∀ i, i ∈ FINSEQ_1.Seg (NEWTON.pow XCMPLX_1.two n +ᶜ FUNCT_3.one) →
      FUNCT_1.apply (dyad n) i = (i -ᶜ FUNCT_3.one) /ᶜ NEWTON.pow XCMPLX_1.two n := by
  have hrel : RELAT_1.isRelation (dyad n) := fun p hp => by
    rcases ((AXIOMS.sep_iff _ _ p).mp hp).2 with ⟨i, _, rfl⟩
    exact ⟨i, _, rfl⟩
  have hfunlike : FUNCT_1.isFunctionLike (dyad n) := fun x y1 y2 h1 h2 => by
    rcases ((AXIOMS.sep_iff _ _ _).mp h1).2 with ⟨i1, _, heq1⟩
    rcases ((AXIOMS.sep_iff _ _ _).mp h2).2 with ⟨i2, _, heq2⟩
    rcases TARSKI.pair_inj.mp heq1 with ⟨rfl, rfl⟩
    rcases TARSKI.pair_inj.mp heq2 with ⟨rfl, rfl⟩
    rfl
  have hfun : FUNCT_1.isFunction (dyad n) := ⟨hrel, hfunlike⟩
  have hseg_mem : ∀ i, i ∈ FINSEQ_1.Seg (NEWTON.pow XCMPLX_1.two n +ᶜ FUNCT_3.one) →
      ∃ k, ORDINAL1.isNatural k ∧ i = k +ᶜ FUNCT_3.one ∧ k ≤ᵉ NEWTON.pow XCMPLX_1.two n := by
    intro i hi
    rcases (FINSEQ_1.def1 _ _).mp hi with ⟨hnat, h1i, hile⟩
    rcases NAT_1.th6 hnat with rfl | ⟨k, hk, rfl⟩
    · exact absurd (le_antisymm (XREAL_0.real_isExtReal one_isReal)
        (XREAL_0.real_isExtReal zero_isReal) h1i zero_lt_one.1) (fun h => zero_ne_one h.symm)
    · refine ⟨k, hk, rfl, ?_⟩
      exact (XREAL_1.th6 (nat_isReal hk) (pow2_isReal hn) one_isReal).mpr hile
  have hsub_add : ∀ k, ORDINAL1.isNatural k → (k +ᶜ FUNCT_3.one) -ᶜ FUNCT_3.one = k := fun k hk =>
    (XCMPLX_1.th26 (nat_isComplex hk) (nat_isComplex one_isNatural)).symm
  have hmem_dyad : ∀ i, i ∈ FINSEQ_1.Seg (NEWTON.pow XCMPLX_1.two n +ᶜ FUNCT_3.one) →
      TARSKI.pair i ((i -ᶜ FUNCT_3.one) /ᶜ NEWTON.pow XCMPLX_1.two n) ∈ dyad n := by
    intro i hi
    rcases hseg_mem i hi with ⟨k, hk, rfl, hkle⟩
    have hval : (((k +ᶜ FUNCT_3.one) -ᶜ FUNCT_3.one) /ᶜ NEWTON.pow XCMPLX_1.two n) ∈ dyadic n := by
      rw [hsub_add k hk]; exact (mem_dyadic_iff hn).mpr ⟨k, hk, hkle, rfl⟩
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.th87).mpr ⟨hi, hval⟩, k +ᶜ FUNCT_3.one, hi, rfl⟩
  have hdom : RELAT_1.dom (dyad n) = FINSEQ_1.Seg (NEWTON.pow XCMPLX_1.two n +ᶜ FUNCT_3.one) := by
    apply TARSKI.extensionality; intro i
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨y, hy⟩
      rcases ((AXIOMS.sep_iff _ _ _).mp hy).2 with ⟨j, hj, heq⟩
      rcases TARSKI.pair_inj.mp heq with ⟨rfl, _⟩
      exact hj
    · intro hi; exact ⟨_, hmem_dyad i hi⟩
  have hrng : RELAT_1.rng (dyad n) = dyadic n := by
    apply TARSKI.extensionality; intro y
    rw [RELAT_1.rng_iff]
    constructor
    · rintro ⟨i, hi⟩
      exact ((ZFMISC_1.th87).mp ((AXIOMS.sep_iff _ _ _).mp hi).1).2
    · intro hy
      rcases (mem_dyadic_iff hn).mp hy with ⟨k, hk, hkle, rfl⟩
      have hseg : (k +ᶜ FUNCT_3.one) ∈ FINSEQ_1.Seg (NEWTON.pow XCMPLX_1.two n +ᶜ FUNCT_3.one) := by
        apply (FINSEQ_1.th1 (NAT_1.add_isNatural hk one_isNatural)).mpr
        exact ⟨
          XREAL_1.th31 (nat_isReal hk) one_isReal (NAT_1.th2 hk),
          (XREAL_1.th6 (nat_isReal hk) (pow2_isReal hn) one_isReal).mp hkle⟩
      refine ⟨k +ᶜ FUNCT_3.one, ?_⟩
      have hm := hmem_dyad (k +ᶜ FUNCT_3.one) hseg
      rwa [hsub_add k hk] at hm
  refine ⟨hrel, hfun, hdom, hrng, fun i hi => ?_⟩
  exact ((FUNCT_1.th1 hfunlike).mp (hmem_dyad i hi)).2.symm

/-- Mizar `URYSOHN1:5`: `dyadic(n) ⊆ dyadic(n + 1)`. -/
theorem th5 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    dyadic n ⊆ dyadic (n +ᶜ FUNCT_3.one) := by
  intro x hx
  rcases (mem_dyadic_iff hn).mp hx with ⟨i, hi, hle, rfl⟩
  have hn1 := NAT_1.add_isNatural hn one_isNatural
  apply (mem_dyadic_iff hn1).mpr
  refine ⟨i *ᶜ XCMPLX_1.two, NAT_1.mul_isNatural hi two_isNatural, ?_, ?_⟩
  · rw [NEWTON.th6 two_isComplex hn]
    exact XREAL_1.th64 (nat_isReal hi) (pow2_isReal hn) two_isReal hle zero_lt_two.1
  · rw [NEWTON.th6 two_isComplex hn]
    exact (div_mul_two_cancel (nat_isComplex hi) (pow2_isComplex hn) (pow2_ne_zero hn)).symm

/-- Mizar `URYSOHN1:7`: for `0 < i ≤ 2|^n`, `(i*2 - 1) / 2|^(n+1) ∈ dyadic(n+1) \ dyadic(n)`. -/
theorem th7 {n i : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hi : ORDINAL1.isNatural i)
    (hi0 : (∅ : TarskiSet.{u}) <ᵉ i) (hile : i ≤ᵉ NEWTON.pow XCMPLX_1.two n) :
    (((i *ᶜ XCMPLX_1.two) -ᶜ FUNCT_3.one) /ᶜ NEWTON.pow XCMPLX_1.two (n +ᶜ FUNCT_3.one)) ∈
      dyadic (n +ᶜ FUNCT_3.one) \ dyadic n := by
  rcases NAT_1.th6 hi with rfl | ⟨k, hk, rfl⟩
  · exact absurd rfl hi0.2
  have hn1 := NAT_1.add_isNatural hn one_isNatural
  have hnum : ((k +ᶜ FUNCT_3.one) *ᶜ XCMPLX_1.two) -ᶜ FUNCT_3.one =
      (k *ᶜ XCMPLX_1.two) +ᶜ FUNCT_3.one := by
    rw [succ_mul_two hk, ← XCMPLX_1.th26 (XCMPLX_0.add_isComplex
      (nat_isComplex (NAT_1.mul_isNatural hk two_isNatural)) one_isComplex) one_isComplex]
  have hnum_le : ((k *ᶜ XCMPLX_1.two) +ᶜ FUNCT_3.one) ≤ᵉ NEWTON.pow XCMPLX_1.two (n +ᶜ FUNCT_3.one) := by
    rw [NEWTON.th6 two_isComplex hn]
    have h1 := XREAL_1.th64 (nat_isReal (NAT_1.add_isNatural hk one_isNatural))
      (pow2_isReal hn) two_isReal hile zero_lt_two.1
    have hstep : ((k *ᶜ XCMPLX_1.two) +ᶜ FUNCT_3.one) ≤ᵉ ((k +ᶜ FUNCT_3.one) *ᶜ XCMPLX_1.two) := by
      rw [succ_mul_two hk]
      exact (XREAL_1.th29 one_isReal
        (nat_isReal (NAT_1.add_isNatural (NAT_1.mul_isNatural hk two_isNatural) one_isNatural)) zero_lt_one).1
    exact le_trans
      (XREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural (NAT_1.mul_isNatural hk two_isNatural) one_isNatural)))
      (XREAL_0.real_isExtReal (nat_isReal (NAT_1.mul_isNatural (NAT_1.add_isNatural hk one_isNatural) two_isNatural)))
      (XREAL_0.real_isExtReal (nat_isReal (NAT_1.mul_isNatural (pow2_isNatural hn) two_isNatural)))
      hstep h1
  apply (XBOOLE_0.def5 _ _ _).mpr
  rw [hnum]
  refine ⟨(mem_dyadic_iff hn1).mpr ⟨(k *ᶜ XCMPLX_1.two) +ᶜ FUNCT_3.one,
    NAT_1.add_isNatural (NAT_1.mul_isNatural hk two_isNatural) one_isNatural, hnum_le, rfl⟩, ?_⟩
  intro hmem
  rcases (mem_dyadic_iff hn).mp hmem with ⟨m, hm, _, heq⟩
  rw [NEWTON.th6 two_isComplex hn] at heq
  have heq2 : ((k *ᶜ XCMPLX_1.two) +ᶜ FUNCT_3.one) /ᶜ (NEWTON.pow XCMPLX_1.two n *ᶜ XCMPLX_1.two) =
      (m *ᶜ XCMPLX_1.two) /ᶜ (NEWTON.pow XCMPLX_1.two n *ᶜ XCMPLX_1.two) :=
    heq.trans (div_mul_two_cancel (nat_isComplex hm) (pow2_isComplex hn) (pow2_ne_zero hn)).symm
  have hden_ne : NEWTON.pow XCMPLX_1.two n *ᶜ XCMPLX_1.two ≠ (∅ : TarskiSet.{u}) :=
    fun h => (pow2_ne_zero hn1) ((NEWTON.th6 two_isComplex hn).trans h)
  have hnum_eq := XCMPLX_1.th53
    (nat_isComplex (NAT_1.add_isNatural (NAT_1.mul_isNatural hk two_isNatural) one_isNatural))
    (nat_isComplex (NAT_1.mul_isNatural hm two_isNatural))
    (XCMPLX_0.mul_isComplex (pow2_isComplex hn) two_isComplex) hden_ne heq2
  exact even_ne_odd hm hk hnum_eq.symm

/-- Mizar `URYSOHN1:8`: for `0 ≤ i < 2|^n`, `(i*2 + 1) / 2|^(n+1) ∈ dyadic(n+1) \ dyadic(n)`. -/
theorem th8 {n i : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hi : ORDINAL1.isNatural i)
    (hilt : i <ᵉ NEWTON.pow XCMPLX_1.two n) :
    (((i *ᶜ XCMPLX_1.two) +ᶜ FUNCT_3.one) /ᶜ NEWTON.pow XCMPLX_1.two (n +ᶜ FUNCT_3.one)) ∈
      dyadic (n +ᶜ FUNCT_3.one) \ dyadic n := by
  have hi1_le : (i +ᶜ FUNCT_3.one) ≤ᵉ NEWTON.pow XCMPLX_1.two n :=
    by
      rcases NAT_1.th6 (pow2_isNatural hn) with h0 | ⟨m, hm, hmeq⟩
      · exact absurd h0 (pow2_ne_zero hn)
      · rw [hmeq] at hilt ⊢
        exact (XREAL_1.th6 (nat_isReal hi) (nat_isReal hm) one_isReal).mp ((NAT_1.th13 hi hm).mp hilt)
  have hi1_pos : (∅ : TarskiSet.{u}) <ᵉ (i +ᶜ FUNCT_3.one) :=
    lt_of_lt_of_le (XREAL_0.real_isExtReal zero_isReal)
      (XREAL_0.real_isExtReal one_isReal)
      (XREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural hi one_isNatural)))
      zero_lt_one (XREAL_1.th31 (nat_isReal hi) one_isReal (NAT_1.th2 hi))
  have h7 := th7 hn (NAT_1.add_isNatural hi one_isNatural) hi1_pos hi1_le
  have hnum : ((i +ᶜ FUNCT_3.one) *ᶜ XCMPLX_1.two) -ᶜ FUNCT_3.one =
      (i *ᶜ XCMPLX_1.two) +ᶜ FUNCT_3.one := by
    rw [succ_mul_two hi, ← XCMPLX_1.th26 (XCMPLX_0.add_isComplex
      (nat_isComplex (NAT_1.mul_isNatural hi two_isNatural)) one_isComplex) one_isComplex]
  rwa [hnum] at h7

/-- Mizar `URYSOHN1:9`: `1 / 2|^(n+1) ∈ dyadic(n+1) \ dyadic(n)`. -/
theorem th9 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ((FUNCT_3.one : TarskiSet.{u}) /ᶜ NEWTON.pow XCMPLX_1.two (n +ᶜ FUNCT_3.one)) ∈
      dyadic (n +ᶜ FUNCT_3.one) \ dyadic n := by
  have h := th8 hn zero_isNatural (pow2_pos hn)
  rwa [zero_mul two_isComplex, zero_add (nat_isComplex one_isNatural)] at h

/-- Mizar `URYSOHN1:def 5`: `axis(n, x)` is the unique natural `i ≤ 2|^n` with `x = i / 2|^n`. -/
noncomputable def axis (n x : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ∃ i, ORDINAL1.isNatural i ∧ i ≤ᵉ NEWTON.pow XCMPLX_1.two n ∧
      x = i /ᶜ NEWTON.pow XCMPLX_1.two n
  then Classical.choose h
  else (∅ : TarskiSet.{u})

theorem axis_spec {n x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hx : x ∈ dyadic n) :
    ORDINAL1.isNatural (axis n x) ∧ axis n x ≤ᵉ NEWTON.pow XCMPLX_1.two n ∧
    x = axis n x /ᶜ NEWTON.pow XCMPLX_1.two n := by
  have hex : ∃ i, ORDINAL1.isNatural i ∧ i ≤ᵉ NEWTON.pow XCMPLX_1.two n ∧
      x = i /ᶜ NEWTON.pow XCMPLX_1.two n := (mem_dyadic_iff hn).mp hx
  unfold axis; rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem axis_unique {n x i : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hx : x ∈ dyadic n)
    (hi : ORDINAL1.isNatural i) (heq : x = i /ᶜ NEWTON.pow XCMPLX_1.two n) :
    axis n x = i := by
  have hsp := axis_spec hn hx
  exact XCMPLX_1.th53 (nat_isComplex hsp.1) (nat_isComplex hi) (pow2_isComplex hn)
    (pow2_ne_zero hn) (hsp.2.2.symm.trans heq)

/-- Mizar `URYSOHN1:10`: `x = axis(n, x) / 2|^n ∧ axis(n, x) ≤ 2|^n`. -/
theorem th10 {n x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hx : x ∈ dyadic n) :
    x = axis n x /ᶜ NEWTON.pow XCMPLX_1.two n ∧ axis n x ≤ᵉ NEWTON.pow XCMPLX_1.two n :=
  ⟨(axis_spec hn hx).2.2, (axis_spec hn hx).2.1⟩

/-- Mizar `URYSOHN1:11`: `(axis(n, x) - 1) / 2|^n < x < (axis(n, x) + 1) / 2|^n`. -/
theorem th11 {n x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hx : x ∈ dyadic n) :
    ((axis n x -ᶜ FUNCT_3.one) /ᶜ NEWTON.pow XCMPLX_1.two n) <ᵉ x ∧
    x <ᵉ ((axis n x +ᶜ FUNCT_3.one) /ᶜ NEWTON.pow XCMPLX_1.two n) := by
  have hsp := axis_spec hn hx
  have ha := nat_isReal hsp.1
  have hp := pow2_pos hn
  have hpr := pow2_isReal hn
  have hlt1 : (axis n x -ᶜ FUNCT_3.one) <ᵉ axis n x := by
    have h1 := XREAL_1.th29 one_isReal (XREAL_0.sub_isReal ha one_isReal) zero_lt_one
    rwa [← XCMPLX_1.th27 (nat_isComplex hsp.1) (nat_isComplex one_isNatural)] at h1
  have hL : ((axis n x -ᶜ FUNCT_3.one) /ᶜ NEWTON.pow XCMPLX_1.two n) <ᵉ
      (axis n x /ᶜ NEWTON.pow XCMPLX_1.two n) :=
    XREAL_1.th74 (XREAL_0.sub_isReal ha one_isReal) ha hpr hp hlt1
  have hR : (axis n x /ᶜ NEWTON.pow XCMPLX_1.two n) <ᵉ
      ((axis n x +ᶜ FUNCT_3.one) /ᶜ NEWTON.pow XCMPLX_1.two n) :=
    XREAL_1.th74 ha (XREAL_0.add_isReal ha one_isReal) hpr hp (XREAL_1.th29 one_isReal ha zero_lt_one)
  exact ⟨Eq.subst (motive := fun z => ((axis n x -ᶜ FUNCT_3.one) /ᶜ NEWTON.pow XCMPLX_1.two n) <ᵉ z) hsp.2.2.symm hL,
         Eq.subst (motive := fun z => z <ᵉ ((axis n x +ᶜ FUNCT_3.one) /ᶜ NEWTON.pow XCMPLX_1.two n)) hsp.2.2.symm hR⟩

/-- Mizar `URYSOHN1:12`: `(axis(n, x) - 1) / 2|^n < (axis(n, x) + 1) / 2|^n`. -/
theorem th12 {n x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hx : x ∈ dyadic n) :
    ((axis n x -ᶜ FUNCT_3.one) /ᶜ NEWTON.pow XCMPLX_1.two n) <ᵉ
      ((axis n x +ᶜ FUNCT_3.one) /ᶜ NEWTON.pow XCMPLX_1.two n) := by
  have h11 := th11 hn hx
  have hsp := axis_spec hn hx
  have ha := nat_isReal hsp.1
  have hpr := pow2_isReal hn
  have hxR : XREAL_0.isReal x := by rw [hsp.2.2]; exact XREAL_0.div_isReal ha hpr
  exact lt_trans
    (XREAL_0.real_isExtReal (XREAL_0.div_isReal (XREAL_0.sub_isReal ha one_isReal) hpr))
    (XREAL_0.real_isExtReal hxR)
    (XREAL_0.real_isExtReal (XREAL_0.div_isReal (XREAL_0.add_isReal ha one_isReal) hpr))
    h11.1 h11.2

/-- Mizar `URYSOHN1:13`: if `x ∈ dyadic(n+1) \ dyadic(n)`, then
`(axis(n+1, x) - 1) / 2|^(n+1) ∈ dyadic(n)` and `(axis(n+1, x) + 1) / 2|^(n+1) ∈ dyadic(n)`. -/
theorem th13 {n x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx : x ∈ dyadic (n +ᶜ FUNCT_3.one)) (hnot : x ∉ dyadic n) :
    ((axis (n +ᶜ FUNCT_3.one) x -ᶜ FUNCT_3.one) /ᶜ NEWTON.pow XCMPLX_1.two (n +ᶜ FUNCT_3.one)) ∈ dyadic n ∧
    ((axis (n +ᶜ FUNCT_3.one) x +ᶜ FUNCT_3.one) /ᶜ NEWTON.pow XCMPLX_1.two (n +ᶜ FUNCT_3.one)) ∈ dyadic n := by
  have hn1 := NAT_1.add_isNatural hn one_isNatural
  have hsp := axis_spec hn1 hx
  rcases nat_even_or_odd hsp.1 with ⟨m, hm, hmeq⟩ | ⟨m, hm, hmeq⟩
  · exfalso
    apply hnot
    have hmle : m ≤ᵉ NEWTON.pow XCMPLX_1.two n := by
      have hle := hsp.2.1
      rw [hmeq, NEWTON.th6 two_isComplex hn] at hle
      exact mul_two_le_cancel (nat_isReal hm) (pow2_isReal hn) hle
    apply (mem_dyadic_iff hn).mpr
    refine ⟨m, hm, hmle, ?_⟩
    rw [hsp.2.2, hmeq, NEWTON.th6 two_isComplex hn]
    exact div_mul_two_cancel (nat_isComplex hm) (pow2_isComplex hn) (pow2_ne_zero hn)
  · have hm_lt : m <ᵉ NEWTON.pow XCMPLX_1.two n := by
      have hle := hsp.2.1
      rw [hmeq, NEWTON.th6 two_isComplex hn] at hle
      have hstrict : (m *ᶜ XCMPLX_1.two) <ᵉ (NEWTON.pow XCMPLX_1.two n *ᶜ XCMPLX_1.two) :=
        lt_of_lt_of_le
          (XREAL_0.real_isExtReal (nat_isReal (NAT_1.mul_isNatural hm two_isNatural)))
          (XREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural (NAT_1.mul_isNatural hm two_isNatural) one_isNatural)))
          (XREAL_0.real_isExtReal (nat_isReal (NAT_1.mul_isNatural (pow2_isNatural hn) two_isNatural)))
          (XREAL_1.th29 one_isReal (nat_isReal (NAT_1.mul_isNatural hm two_isNatural)) zero_lt_one) hle
      exact mul_two_lt_cancel (nat_isReal hm) (pow2_isReal hn) hstrict
    have hm1_le : (m +ᶜ FUNCT_3.one) ≤ᵉ NEWTON.pow XCMPLX_1.two n := by
      rcases NAT_1.th6 (pow2_isNatural hn) with h0 | ⟨q, hq, hqeq⟩
      · exact absurd h0 (pow2_ne_zero hn)
      · rw [hqeq] at hm_lt ⊢
        exact (XREAL_1.th6 (nat_isReal hm) (nat_isReal hq) one_isReal).mp ((NAT_1.th13 hm hq).mp hm_lt)
    constructor
    · apply (mem_dyadic_iff hn).mpr
      refine ⟨m, hm, hm_lt.1, ?_⟩
      rw [hmeq, ← XCMPLX_1.th26 (nat_isComplex (NAT_1.mul_isNatural hm two_isNatural)) (nat_isComplex one_isNatural),
          NEWTON.th6 two_isComplex hn]
      exact div_mul_two_cancel (nat_isComplex hm) (pow2_isComplex hn) (pow2_ne_zero hn)
    · apply (mem_dyadic_iff hn).mpr
      refine ⟨m +ᶜ FUNCT_3.one, NAT_1.add_isNatural hm one_isNatural, hm1_le, ?_⟩
      have hplus : ((m *ᶜ XCMPLX_1.two) +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = (m +ᶜ FUNCT_3.one) *ᶜ XCMPLX_1.two := by
        rw [right_distrib (nat_isComplex hm) (nat_isComplex one_isNatural) two_isComplex,
            one_mul two_isComplex,
            ← XCMPLX_1.th1 (nat_isComplex (NAT_1.mul_isNatural hm two_isNatural))
              one_isComplex one_isComplex, ← two_eq_one_add_one]
      rw [hmeq, hplus, NEWTON.th6 two_isComplex hn]
      exact div_mul_two_cancel (nat_isComplex (NAT_1.add_isNatural hm one_isNatural))
        (pow2_isComplex hn) (pow2_ne_zero hn)

/-- Mizar `URYSOHN1:14`: for `x1, x2 ∈ dyadic(n)`, `x1 < x2 → axis(n, x1) < axis(n, x2)`. -/
theorem th14 {n x1 x2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx1 : x1 ∈ dyadic n) (hx2 : x2 ∈ dyadic n) (hlt : x1 <ᵉ x2) :
    axis n x1 <ᵉ axis n x2 := by
  have h1 := axis_spec hn hx1
  have h2 := axis_spec hn hx2
  apply Classical.byContradiction; intro hnot
  have hle : axis n x2 ≤ᵉ axis n x1 :=
    (not_lt_iff_le (XREAL_0.real_isExtReal (nat_isReal h1.1))
      (XREAL_0.real_isExtReal (nat_isReal h2.1))).mp hnot
  have hdle := XREAL_1.th72 (nat_isReal h1.1) (nat_isReal h2.1) (pow2_isReal hn) (pow2_pos hn).1 hle
  rw [← h1.2.2, ← h2.2.2] at hdle
  exact hlt.2 (le_antisymm
    (XREAL_0.real_isExtReal (XREAL_0.div_isReal (nat_isReal h1.1) (pow2_isReal hn) |> fun h => h1.2.2.symm ▸ h))
    (XREAL_0.real_isExtReal (XREAL_0.div_isReal (nat_isReal h2.1) (pow2_isReal hn) |> fun h => h2.2.2.symm ▸ h))
    hlt.1 hdle)

/-- Mizar `URYSOHN1:15`: for `x1 < x2` in `dyadic(n)`,
`x1 ≤ (axis(n, x2) - 1) / 2|^n` and `(axis(n, x1) + 1) / 2|^n ≤ x2`. -/
theorem th15 {n x1 x2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx1 : x1 ∈ dyadic n) (hx2 : x2 ∈ dyadic n) (hlt : x1 <ᵉ x2) :
    x1 ≤ᵉ ((axis n x2 -ᶜ FUNCT_3.one) /ᶜ NEWTON.pow XCMPLX_1.two n) ∧
    ((axis n x1 +ᶜ FUNCT_3.one) /ᶜ NEWTON.pow XCMPLX_1.two n) ≤ᵉ x2 := by
  have h1 := axis_spec hn hx1
  have h2 := axis_spec hn hx2
  have halt := th14 hn hx1 hx2 hlt
  have ha1_le : (axis n x1 +ᶜ FUNCT_3.one) ≤ᵉ axis n x2 := by
    rcases NAT_1.th6 h2.1 with h0 | ⟨m, hm, hmeq⟩
    · rw [h0] at halt
      exact absurd (le_antisymm (XREAL_0.real_isExtReal (nat_isReal h1.1))
        (XREAL_0.real_isExtReal zero_isReal) halt.1 (NAT_1.th2 h1.1)) halt.2
    · rw [hmeq] at halt ⊢
      exact (XREAL_1.th6 (nat_isReal h1.1) (nat_isReal hm) one_isReal).mp ((NAT_1.th13 h1.1 hm).mp halt)
  have hsub_le : axis n x1 ≤ᵉ (axis n x2 -ᶜ FUNCT_3.one) := by
    have h := (XREAL_1.th6 (nat_isReal h1.1) (XREAL_0.sub_isReal (nat_isReal h2.1) one_isReal) one_isReal).mpr
    rw [← XCMPLX_1.th27 (nat_isComplex h2.1) (nat_isComplex one_isNatural)] at h
    exact h ha1_le
  constructor
  · rw [h1.2.2]
    exact XREAL_1.th72 (XREAL_0.sub_isReal (nat_isReal h2.1) one_isReal) (nat_isReal h1.1)
      (pow2_isReal hn) (pow2_pos hn).1 hsub_le
  · rw [h2.2.2]
    exact XREAL_1.th72 (nat_isReal h2.1) (XREAL_0.add_isReal (nat_isReal h1.1) one_isReal)
      (pow2_isReal hn) (pow2_pos hn).1 ha1_le

/-- Mizar `URYSOHN1:16`: for `x1 < x2` in `dyadic(n+1) \ dyadic(n)`,
`(axis(n+1, x1) + 1) / 2|^(n+1) ≤ (axis(n+1, x2) - 1) / 2|^(n+1)`. -/
theorem th16 {n x1 x2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx1 : x1 ∈ dyadic (n +ᶜ FUNCT_3.one)) (hx2 : x2 ∈ dyadic (n +ᶜ FUNCT_3.one))
    (hlt : x1 <ᵉ x2) (hn1 : x1 ∉ dyadic n) (hn2 : x2 ∉ dyadic n) :
    ((axis (n +ᶜ FUNCT_3.one) x1 +ᶜ FUNCT_3.one) /ᶜ NEWTON.pow XCMPLX_1.two (n +ᶜ FUNCT_3.one)) ≤ᵉ
      ((axis (n +ᶜ FUNCT_3.one) x2 -ᶜ FUNCT_3.one) /ᶜ NEWTON.pow XCMPLX_1.two (n +ᶜ FUNCT_3.one)) := by
  have hn1nat := NAT_1.add_isNatural hn one_isNatural
  have h1 := axis_spec hn1nat hx1
  have h2 := axis_spec hn1nat hx2
  have hodd : ∀ x, x ∈ dyadic (n +ᶜ FUNCT_3.one) → x ∉ dyadic n →
      ∃ m, ORDINAL1.isNatural m ∧ axis (n +ᶜ FUNCT_3.one) x = (m *ᶜ XCMPLX_1.two) +ᶜ FUNCT_3.one := by
    intro x hx hnx
    have hsp := axis_spec hn1nat hx
    rcases nat_even_or_odd hsp.1 with ⟨m, hm, hmeq⟩ | ⟨m, hm, hmeq⟩
    · exfalso; apply hnx
      have hmle : m ≤ᵉ NEWTON.pow XCMPLX_1.two n := by
        have hle := hsp.2.1; rw [hmeq, NEWTON.th6 two_isComplex hn] at hle
        exact mul_two_le_cancel (nat_isReal hm) (pow2_isReal hn) hle
      apply (mem_dyadic_iff hn).mpr
      refine ⟨m, hm, hmle, ?_⟩
      rw [hsp.2.2, hmeq, NEWTON.th6 two_isComplex hn]
      exact div_mul_two_cancel (nat_isComplex hm) (pow2_isComplex hn) (pow2_ne_zero hn)
    · exact ⟨m, hm, hmeq⟩
  rcases hodd x1 hx1 hn1 with ⟨m1, hm1, hm1eq⟩
  rcases hodd x2 hx2 hn2 with ⟨m2, hm2, hm2eq⟩
  have halt := th14 hn1nat hx1 hx2 hlt
  rw [hm1eq, hm2eq] at halt
  have hm12 : m1 <ᵉ m2 := by
    have hlt2 : (m1 *ᶜ XCMPLX_1.two) <ᵉ (m2 *ᶜ XCMPLX_1.two) :=
      ⟨(XREAL_1.th6 (nat_isReal (NAT_1.mul_isNatural hm1 two_isNatural))
          (nat_isReal (NAT_1.mul_isNatural hm2 two_isNatural)) one_isReal).mpr halt.1,
       fun heq => halt.2 (congrArg (fun z => z +ᶜ FUNCT_3.one) heq)⟩
    exact mul_two_lt_cancel (nat_isReal hm1) (nat_isReal hm2) hlt2
  have hm11_le : (m1 +ᶜ FUNCT_3.one) ≤ᵉ m2 := by
    rcases NAT_1.th6 hm2 with rfl | ⟨q, hq, rfl⟩
    · exact absurd (le_antisymm (XREAL_0.real_isExtReal (nat_isReal hm1))
        (XREAL_0.real_isExtReal zero_isReal) hm12.1 (NAT_1.th2 hm1)) hm12.2
    · exact (XREAL_1.th6 (nat_isReal hm1) (nat_isReal hq) one_isReal).mp ((NAT_1.th13 hm1 hq).mp hm12)
  have hnum_le : (axis (n +ᶜ FUNCT_3.one) x1 +ᶜ FUNCT_3.one) ≤ᵉ (axis (n +ᶜ FUNCT_3.one) x2 -ᶜ FUNCT_3.one) := by
    rw [hm1eq, hm2eq, ← XCMPLX_1.th26 (nat_isComplex (NAT_1.mul_isNatural hm2 two_isNatural)) (nat_isComplex one_isNatural)]
    have hL : ((m1 *ᶜ XCMPLX_1.two) +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = (m1 +ᶜ FUNCT_3.one) *ᶜ XCMPLX_1.two := by
      rw [right_distrib (nat_isComplex hm1) (nat_isComplex one_isNatural) two_isComplex,
          one_mul two_isComplex,
          ← XCMPLX_1.th1 (nat_isComplex (NAT_1.mul_isNatural hm1 two_isNatural))
            one_isComplex one_isComplex, ← two_eq_one_add_one]
    rw [hL]
    exact XREAL_1.th64 (nat_isReal (NAT_1.add_isNatural hm1 one_isNatural)) (nat_isReal hm2) two_isReal hm11_le zero_lt_two.1
  exact XREAL_1.th72
    (XREAL_0.sub_isReal (nat_isReal h2.1) one_isReal)
    (XREAL_0.add_isReal (nat_isReal h1.1) one_isReal)
    (pow2_isReal hn1nat) (pow2_pos hn1nat).1 hnum_le



-- =========================================================================
-- Section 2: Neighborhoods, T_1, regular, normal spaces, and Urysohn step (Def6–Def8, Th17–Th24)
-- =========================================================================

private theorem compl_iff {T : TopStruct.{u}} {A x : TarskiSet.{u}} :
    x ∈ PRE_TOPC.compl T.toOneSorted A ↔ x ∈ T.carrier ∧ x ∉ A := by
  unfold PRE_TOPC.compl STRUCT_0.wholeSubset
  exact XBOOLE_0.sdiffSet_iff T.carrier A x

private theorem compl_sub {T : TopStruct.{u}} {A : TarskiSet.{u}} :
    PRE_TOPC.compl T.toOneSorted A ⊆ T.carrier := fun _ h => (compl_iff.mp h).1

private theorem compl_compl {T : TopStruct.{u}} {A : TarskiSet.{u}} (hA : A ⊆ T.carrier) :
    PRE_TOPC.compl T.toOneSorted (PRE_TOPC.compl T.toOneSorted A) = A := by
  apply TARSKI.extensionality; intro x
  rw [compl_iff, compl_iff]
  exact ⟨fun ⟨hxT, hna⟩ => Classical.byContradiction fun h => hna ⟨hxT, h⟩,
         fun hxA => ⟨hA x hxA, fun h => h.2 hxA⟩⟩

private theorem Cl_isClosed {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A : TarskiSet.{u}} :
    PRE_TOPC.isClosed T (PRE_TOPC.Cl T A) :=
  (PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset T A)).2 hT PRE_TOPC.Cl_idempotent

/-- Mizar `URYSOHN1:def 6` (synonym): `Nbhd x T B` for `CONNSP_2.isNeighborhoodOfPoint T x B`. -/
abbrev isNbhd (T : TopStruct.{u}) (x B : TarskiSet.{u}) : Prop :=
  CONNSP_2.isNeighborhoodOfPoint T x B

theorem def6 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {x B : TarskiSet.{u}}
    (hB : B ⊆ T.carrier) :
    isNbhd T x B ↔ ∃ A, A ⊆ T.carrier ∧ PRE_TOPC.isOpen T A ∧ x ∈ A ∧ A ⊆ B := by
  unfold isNbhd CONNSP_2.isNeighborhoodOfPoint
  constructor
  · intro hxI
    exact ⟨TOPS_1.Int T B, compl_sub, TOPS_1.Int_isOpen hT B, hxI.2, TOPS_1.th16 hB⟩
  · rintro ⟨A, hA, hAop, hxA, hAB⟩
    exact ⟨hB, TOPS_1.th24 hT hA hAop hAB x hxA⟩

/-- Mizar `URYSOHN1:17`: `A is open ↔ ∀ x ∈ A, ∃ B, isNbhd T x B ∧ B ⊆ A`. -/
theorem th17 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) :
    PRE_TOPC.isOpen T A ↔ ∀ x, x ∈ A → ∃ B, B ⊆ T.carrier ∧ isNbhd T x B ∧ B ⊆ A := by
  constructor
  · intro hAop x hxA
    exact ⟨A, hA, (def6 hT hA).mpr ⟨A, hA, hAop, hxA, fun _ h => h⟩, fun _ h => h⟩
  · intro h
    apply (TOPS_1.th23 hT hA).2
    apply subset_antisymm (TOPS_1.th16 hA)
    intro x hxA
    rcases h x hxA with ⟨B, hB, hnb, hBA⟩
    rcases (def6 hT hB).mp hnb with ⟨U, hU, hUop, hxU, hUB⟩
    exact TOPS_1.th24 hT hU hUop (fun y hy => hBA y (hUB y hy)) x hxU

/-- Mizar `URYSOHN1:18`: if `A` is a neighborhood of every `x ∈ A`, then `A` is open. -/
theorem th18 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {A : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (h : ∀ x, x ∈ A → isNbhd T x A) : PRE_TOPC.isOpen T A :=
  (th17 hT hA).mpr fun x hxA => ⟨A, hA, h x hxA, fun _ hy => hy⟩

/-- Mizar `URYSOHN1:def 7`: redefinition of `T_1` space. -/
private theorem isPoint_iff {T : TopStruct.{u}} (hne : T.carrier ≠ (∅ : TarskiSet.{u})) {p : TarskiSet.{u}} :
    PRE_TOPC.isPoint p T.toOneSorted ↔ p ∈ T.carrier := by
  unfold PRE_TOPC.isPoint STRUCT_0.isElement SUBSET_1.isElement
  exact ⟨fun h => (h.resolve_left (fun h0 => absurd (TARSKI.extensionality (fun z => ⟨fun hz => ((XBOOLE_0.def1 _).mp h0.1 ⟨z, hz⟩).elim, fun hz => (not_mem_empty z hz).elim⟩)) hne)).2, fun hp => Or.inr ⟨fun hemp => ((XBOOLE_0.def1 _).mp hemp) ⟨p, hp⟩, hp⟩⟩

theorem def7 {T : TopStruct.{u}} (hne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    PRE_TOPC.isT1 T ↔
      ∀ p q, p ∈ T.carrier → q ∈ T.carrier → p ≠ q →
        ∃ W V, W ⊆ T.carrier ∧ V ⊆ T.carrier ∧ PRE_TOPC.isOpen T W ∧ PRE_TOPC.isOpen T V ∧
          p ∈ W ∧ q ∉ W ∧ q ∈ V ∧ p ∉ V := by
  constructor
  · intro hT1 p q hp hq hne'
    rcases hT1 p q ((isPoint_iff hne).mpr hp) ((isPoint_iff hne).mpr hq) hne' with ⟨W, hW, hWop, hpW, hqWc⟩
    rcases hT1 q p ((isPoint_iff hne).mpr hq) ((isPoint_iff hne).mpr hp) hne'.symm with ⟨V, hV, hVop, hqV, hpVc⟩
    exact ⟨W, V, hW, hV, hWop, hVop, hpW, (compl_iff.mp hqWc).2, hqV, (compl_iff.mp hpVc).2⟩
  · intro h p q hp hq hne'
    have hp' := (isPoint_iff hne).mp hp
    have hq' := (isPoint_iff hne).mp hq
    rcases h p q hp' hq' hne' with ⟨W, _, hW, _, hWop, _, hpW, hqnW, _, _⟩
    exact ⟨W, hW, hWop, hpW, compl_iff.mpr ⟨hq', hqnW⟩⟩

/-- Mizar `URYSOHN1:19`: `T is T_1 ↔ ∀ p ∈ T, {p} is closed`. -/
theorem th19 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) (hne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    PRE_TOPC.isT1 T ↔ ∀ p, p ∈ T.carrier → PRE_TOPC.isClosed T (TARSKI.singleton p) := by
  rw [def7 hne]
  constructor
  · intro h p hp
    apply (th17 hT compl_sub).mpr
    intro q hq
    have hqT : q ∈ T.carrier := (compl_iff.mp hq).1
    have hqp : q ≠ p := fun heq => (compl_iff.mp hq).2 ((TARSKI.def1 p q).mpr heq)
    rcases h q p hqT hp hqp with ⟨W, _, hW, _, hWop, _, hqW, hpnW, _, _⟩
    refine ⟨W, hW, (def6 hT hW).mpr ⟨W, hW, hWop, hqW, fun _ hx => hx⟩, ?_⟩
    intro x hxW
    exact compl_iff.mpr ⟨hW x hxW, fun hxp => hpnW (((TARSKI.def1 p x).mp hxp) ▸ hxW)⟩
  · intro h p q hp hq hne
    have hW := h q hq
    have hV := h p hp
    refine ⟨PRE_TOPC.compl T.toOneSorted (TARSKI.singleton q),
            PRE_TOPC.compl T.toOneSorted (TARSKI.singleton p),
            compl_sub, compl_sub, hW, hV,
            compl_iff.mpr ⟨hp, fun h1 => hne ((TARSKI.def1 q p).mp h1)⟩,
            fun h1 => (compl_iff.mp h1).2 ((TARSKI.def1 q q).mpr rfl),
            compl_iff.mpr ⟨hq, fun h1 => hne.symm ((TARSKI.def1 p q).mp h1)⟩,
            fun h1 => (compl_iff.mp h1).2 ((TARSKI.def1 p p).mpr rfl)⟩

/-- Mizar `URYSOHN1:20`: in a normal space, if `A, B` are open, `A ≠ ∅`, and `Cl A ⊆ B`,
there exists open `C ≠ ∅` with `Cl A ⊆ C` and `Cl C ⊆ B`. -/
theorem th20 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) (hnorm : PRE_TOPC.isNormal T)
    {A B : TarskiSet.{u}} (hA : A ⊆ T.carrier) (hB : B ⊆ T.carrier)
    (_hAop : PRE_TOPC.isOpen T A) (hBop : PRE_TOPC.isOpen T B)
    (hAne : A ≠ (∅ : TarskiSet.{u})) (hClB : PRE_TOPC.Cl T A ⊆ B) :
    ∃ C, C ⊆ T.carrier ∧ C ≠ (∅ : TarskiSet.{u}) ∧ PRE_TOPC.isOpen T C ∧
      PRE_TOPC.Cl T A ⊆ C ∧ PRE_TOPC.Cl T C ⊆ B := by
  let F1 := PRE_TOPC.Cl T A
  let F2 := PRE_TOPC.compl T.toOneSorted B
  have hF1cl : PRE_TOPC.isClosed T F1 := Cl_isClosed hT
  have hF2cl : PRE_TOPC.isClosed T F2 := by unfold PRE_TOPC.isClosed; rw [compl_compl hB]; exact hBop
  have hmiss : XBOOLE_0.misses F1 F2 := by
    apply TARSKI.extensionality; intro x
    refine ⟨fun hx => ?_, fun hx => absurd hx (not_mem_empty x)⟩
    rcases (XBOOLE_0.def4 F1 F2 x).mp hx with ⟨hx1, hx2⟩
    exact False.elim ((compl_iff.mp hx2).2 (hClB x hx1))
  rcases hnorm F1 F2 (PRE_TOPC.Cl_isSubset T A) compl_sub hF1cl hF2cl hmiss with
    ⟨G1, G2, hG1, hG2, hG1op, hG2op, hF1G1, hF2G2, hGmiss⟩
  have hG1ne : G1 ≠ (∅ : TarskiSet.{u}) := by
    intro h0
    rcases exists_mem_of_ne_empty hAne with ⟨x, hxA⟩
    exact not_mem_empty x (h0 ▸ hF1G1 x (PRE_TOPC.th18 hA x hxA))
  have hClG1 : PRE_TOPC.Cl T G1 ⊆ B := by
    have hG1sub : G1 ⊆ PRE_TOPC.compl T.toOneSorted G2 := by
      intro x hx1
      refine compl_iff.mpr ⟨hG1 x hx1, fun hx2 => ?_⟩
      exact not_mem_empty x (hGmiss ▸ (XBOOLE_0.def4 G1 G2 x).mpr ⟨hx1, hx2⟩)
    have hcl := PRE_TOPC.th19 (T := T) hG1sub
    have hG2ccl : PRE_TOPC.isClosed T (PRE_TOPC.compl T.toOneSorted G2) := by
      unfold PRE_TOPC.isClosed; rw [compl_compl hG2]; exact hG2op
    rw [(PRE_TOPC.th22 compl_sub).1 hG2ccl] at hcl
    intro x hx
    have hxG2c := hcl x hx
    apply Classical.byContradiction; intro hnxB
    exact (compl_iff.mp hxG2c).2 (hF2G2 x (compl_iff.mpr ⟨compl_sub x hxG2c, hnxB⟩))
  exact ⟨G1, hG1, hG1ne, hG1op, hF1G1, hClG1⟩

/-- Mizar `URYSOHN1:21`: `T is regular ↔ ∀ open A, ∀ p ∈ A, ∃ open B, p ∈ B ∧ Cl B ⊆ A`. -/
theorem th21 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) (hne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    PRE_TOPC.isRegular T ↔
      ∀ A p, A ⊆ T.carrier → PRE_TOPC.isOpen T A → p ∈ A →
        ∃ B, B ⊆ T.carrier ∧ PRE_TOPC.isOpen T B ∧ p ∈ B ∧ PRE_TOPC.Cl T B ⊆ A := by
  constructor
  · intro hreg A p hA hAop hpA
    let F := PRE_TOPC.compl T.toOneSorted A
    have hFcl : PRE_TOPC.isClosed T F := by unfold PRE_TOPC.isClosed; rw [compl_compl hA]; exact hAop
    have hpFc : p ∈ PRE_TOPC.compl T.toOneSorted F := by rw [compl_compl hA]; exact hpA
    rcases hreg p F ((isPoint_iff hne).mpr (hA p hpA)) compl_sub hFcl hpFc with
      ⟨G1, G2, hG1, hG2, hG1op, hG2op, hpG1, hFG2, hmiss⟩
    have hClG1 : PRE_TOPC.Cl T G1 ⊆ A := by
      have hsub : G1 ⊆ PRE_TOPC.compl T.toOneSorted G2 := by
        intro x hx1
        refine compl_iff.mpr ⟨hG1 x hx1, fun hx2 => ?_⟩
        exact not_mem_empty x (hmiss ▸ (XBOOLE_0.def4 G1 G2 x).mpr ⟨hx1, hx2⟩)
      have hcl := PRE_TOPC.th19 (T := T) hsub
      have hG2ccl : PRE_TOPC.isClosed T (PRE_TOPC.compl T.toOneSorted G2) := by
        unfold PRE_TOPC.isClosed; rw [compl_compl hG2]; exact hG2op
      rw [(PRE_TOPC.th22 compl_sub).1 hG2ccl] at hcl
      intro x hx
      have hxc := hcl x hx
      apply Classical.byContradiction; intro hnxA
      exact (compl_iff.mp hxc).2 (hFG2 x (compl_iff.mpr ⟨compl_sub x hxc, hnxA⟩))
    exact ⟨G1, hG1, hG1op, hpG1, hClG1⟩
  · intro h p F _ hF hFcl hpFc
    rcases h (PRE_TOPC.compl T.toOneSorted F) p compl_sub hFcl hpFc with
      ⟨B, hB, hBop, hpB, hClB⟩
    let G2 := PRE_TOPC.compl T.toOneSorted (PRE_TOPC.Cl T B)
    have hG2op : PRE_TOPC.isOpen T G2 := Cl_isClosed hT
    have hFG2 : F ⊆ G2 := by
      intro x hxF
      refine compl_iff.mpr ⟨hF x hxF, fun hxClB => (compl_iff.mp (hClB x hxClB)).2 hxF⟩
    have hmiss : XBOOLE_0.misses B G2 := by
      apply TARSKI.extensionality; intro x
      refine ⟨fun hx => ?_, fun hx => absurd hx (not_mem_empty x)⟩
      rcases (XBOOLE_0.def4 B G2 x).mp hx with ⟨hxB, hx2⟩
      exact False.elim ((compl_iff.mp hx2).2 (PRE_TOPC.th18 hB x hxB))
    exact ⟨B, G2, hB, compl_sub, hBop, hG2op, hpB, hFG2, hmiss⟩

/-- Mizar `URYSOHN1:22`: in a normal `T_1` space, every nonempty open `A` contains `Cl B` for some nonempty `B`. -/
theorem th22 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hnorm : PRE_TOPC.isNormal T) (hT1 : PRE_TOPC.isT1 T)
    {A : TarskiSet.{u}} (hA : A ⊆ T.carrier) (hAop : PRE_TOPC.isOpen T A)
    (hAne : A ≠ (∅ : TarskiSet.{u})) :
    ∃ B, B ⊆ T.carrier ∧ B ≠ (∅ : TarskiSet.{u}) ∧ PRE_TOPC.Cl T B ⊆ A := by
  rcases exists_mem_of_ne_empty hAne with ⟨p, hpA⟩
  have hpsub : TARSKI.singleton p ⊆ T.carrier := fun x hx => ((TARSKI.def1 p x).mp hx) ▸ hA p hpA
  have hTne : T.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty p (h0 ▸ hA p hpA)
  have hpcl : PRE_TOPC.isClosed T (TARSKI.singleton p) := (th19 hT hTne).mp hT1 p (hA p hpA)
  let F2 := PRE_TOPC.compl T.toOneSorted A
  have hF2cl : PRE_TOPC.isClosed T F2 := by unfold PRE_TOPC.isClosed; rw [compl_compl hA]; exact hAop
  have hmiss : XBOOLE_0.misses (TARSKI.singleton p) F2 := by
    apply TARSKI.extensionality; intro x
    refine ⟨fun hx => ?_, fun hx => absurd hx (not_mem_empty x)⟩
    rcases (XBOOLE_0.def4 _ F2 x).mp hx with ⟨hxp, hx2⟩
    exact False.elim ((compl_iff.mp hx2).2 (((TARSKI.def1 p x).mp hxp) ▸ hpA))
  rcases hnorm (TARSKI.singleton p) F2 hpsub compl_sub hpcl hF2cl hmiss with
    ⟨G1, G2, hG1, hG2, _, hG2op, hpG1, hF2G2, hGmiss⟩
  have hG1ne : G1 ≠ (∅ : TarskiSet.{u}) :=
    fun h0 => not_mem_empty p (h0 ▸ hpG1 p ((TARSKI.def1 p p).mpr rfl))
  have hClG1 : PRE_TOPC.Cl T G1 ⊆ A := by
    have hsub : G1 ⊆ PRE_TOPC.compl T.toOneSorted G2 := by
      intro x hx1
      refine compl_iff.mpr ⟨hG1 x hx1, fun hx2 => ?_⟩
      exact not_mem_empty x (hGmiss ▸ (XBOOLE_0.def4 G1 G2 x).mpr ⟨hx1, hx2⟩)
    have hcl := PRE_TOPC.th19 (T := T) hsub
    have hG2ccl : PRE_TOPC.isClosed T (PRE_TOPC.compl T.toOneSorted G2) := by
      unfold PRE_TOPC.isClosed; rw [compl_compl hG2]; exact hG2op
    rw [(PRE_TOPC.th22 compl_sub).1 hG2ccl] at hcl
    intro x hx
    have hxc := hcl x hx
    apply Classical.byContradiction; intro hnxA
    exact (compl_iff.mp hxc).2 (hF2G2 x (compl_iff.mpr ⟨compl_sub x hxc, hnxA⟩))
  exact ⟨G1, hG1, hG1ne, hClG1⟩

/-- Mizar `URYSOHN1:23`: in a normal space, if `A` is open, `B` is closed, `B ≠ ∅`, `B ⊆ A`,
there exists open `C` with `B ⊆ C` and `Cl C ⊆ A`. -/
theorem th23 {T : TopStruct.{u}} (_hT : PRE_TOPC.isTopSpace T) (hnorm : PRE_TOPC.isNormal T)
    {A B : TarskiSet.{u}} (hA : A ⊆ T.carrier) (hB : B ⊆ T.carrier)
    (hAop : PRE_TOPC.isOpen T A) (hBcl : PRE_TOPC.isClosed T B)
    (_hBne : B ≠ (∅ : TarskiSet.{u})) (hBA : B ⊆ A) :
    ∃ C, C ⊆ T.carrier ∧ PRE_TOPC.isOpen T C ∧ B ⊆ C ∧ PRE_TOPC.Cl T C ⊆ A := by
  let F2 := PRE_TOPC.compl T.toOneSorted A
  have hF2cl : PRE_TOPC.isClosed T F2 := by unfold PRE_TOPC.isClosed; rw [compl_compl hA]; exact hAop
  have hmiss : XBOOLE_0.misses B F2 := by
    apply TARSKI.extensionality; intro x
    refine ⟨fun hx => ?_, fun hx => absurd hx (not_mem_empty x)⟩
    rcases (XBOOLE_0.def4 B F2 x).mp hx with ⟨hxB, hx2⟩
    exact False.elim ((compl_iff.mp hx2).2 (hBA x hxB))
  rcases hnorm B F2 hB compl_sub hBcl hF2cl hmiss with
    ⟨G1, G2, hG1, hG2, hG1op, hG2op, hBG1, hF2G2, hGmiss⟩
  have hClG1 : PRE_TOPC.Cl T G1 ⊆ A := by
    have hsub : G1 ⊆ PRE_TOPC.compl T.toOneSorted G2 := by
      intro x hx1
      refine compl_iff.mpr ⟨hG1 x hx1, fun hx2 => ?_⟩
      exact not_mem_empty x (hGmiss ▸ (XBOOLE_0.def4 G1 G2 x).mpr ⟨hx1, hx2⟩)
    have hcl := PRE_TOPC.th19 (T := T) hsub
    have hG2ccl : PRE_TOPC.isClosed T (PRE_TOPC.compl T.toOneSorted G2) := by
      unfold PRE_TOPC.isClosed; rw [compl_compl hG2]; exact hG2op
    rw [(PRE_TOPC.th22 compl_sub).1 hG2ccl] at hcl
    intro x hx
    have hxc := hcl x hx
    apply Classical.byContradiction; intro hnxA
    exact (compl_iff.mp hxc).2 (hF2G2 x (compl_iff.mpr ⟨compl_sub x hxc, hnxA⟩))
  exact ⟨G1, hG1, hG1op, hBG1, hClG1⟩

/-- Mizar `URYSOHN1:def 8`: `C isBetween A B` iff `C ≠ ∅ ∧ C open ∧ Cl A ⊆ C ∧ Cl C ⊆ B`. -/
def isBetween (T : TopStruct.{u}) (A B C : TarskiSet.{u}) : Prop :=
  C ⊆ T.carrier ∧ C ≠ (∅ : TarskiSet.{u}) ∧ PRE_TOPC.isOpen T C ∧
    PRE_TOPC.Cl T A ⊆ C ∧ PRE_TOPC.Cl T C ⊆ B

/-- Mizar `URYSOHN1:24`: Urysohn's dyadic refinement step from `dyadic(n)` to `dyadic(n+1)`. -/
theorem th24 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) (hnorm : PRE_TOPC.isNormal T)
    {A B n G : TarskiSet.{u}}
    (hAne : A ≠ (∅ : TarskiSet.{u}))
    (hn : ORDINAL1.isNatural n)
    (hG : FUNCT_2.isFunctionOf G (dyadic n) (ZFMISC_1.bool T.carrier))
    (hAG0 : A ⊆ FUNCT_1.apply G (∅ : TarskiSet.{u}))
    (hBG1 : B = T.carrier \ FUNCT_1.apply G (FUNCT_3.one : TarskiSet.{u}))
    (hGmono : ∀ r1 r2, r1 ∈ dyadic n → r2 ∈ dyadic n → r1 <ᵉ r2 →
      PRE_TOPC.isOpen T (FUNCT_1.apply G r1) ∧
      PRE_TOPC.isOpen T (FUNCT_1.apply G r2) ∧
      PRE_TOPC.Cl T (FUNCT_1.apply G r1) ⊆ FUNCT_1.apply G r2) :
    ∃ F, FUNCT_2.isFunctionOf F (dyadic (n +ᶜ FUNCT_3.one)) (ZFMISC_1.bool T.carrier) ∧
      A ⊆ FUNCT_1.apply F (∅ : TarskiSet.{u}) ∧
      B = T.carrier \ FUNCT_1.apply F (FUNCT_3.one : TarskiSet.{u}) ∧
      (∀ r1 r2, r1 ∈ dyadic (n +ᶜ FUNCT_3.one) → r2 ∈ dyadic (n +ᶜ FUNCT_3.one) → r1 <ᵉ r2 →
        PRE_TOPC.isOpen T (FUNCT_1.apply F r1) ∧
        PRE_TOPC.isOpen T (FUNCT_1.apply F r2) ∧
        PRE_TOPC.Cl T (FUNCT_1.apply F r1) ⊆ FUNCT_1.apply F r2) ∧
      (∀ r, r ∈ dyadic n → FUNCT_1.apply F r = FUNCT_1.apply G r) := by
  have hn1 := NAT_1.add_isNatural hn one_isNatural
  have hGdom : RELAT_1.dom G = dyadic n := hG.2.1 (by
    intro h0; exact not_mem_empty (∅ : TarskiSet.{u}) (h0 ▸ (ZFMISC_1.def1 T.carrier (∅ : TarskiSet.{u})).mpr XBOOLE_1.th2))
  have hGsub : ∀ r, r ∈ dyadic n → FUNCT_1.apply G r ⊆ T.carrier := fun r hr => by
    have hp := (FUNCT_1.th1 hG.1.1.2).mpr ⟨hGdom.symm ▸ hr, rfl⟩
    exact (ZFMISC_1.def1 T.carrier _).mp ((ZFMISC_1.th87).mp (hG.1.2 _ hp)).2
  have hGne : ∀ r, r ∈ dyadic n → FUNCT_1.apply G r ≠ (∅ : TarskiSet.{u}) := fun r hr => by
    intro h0
    rcases exists_mem_of_ne_empty hAne with ⟨x, hxA⟩
    have hxG0 : x ∈ FUNCT_1.apply G (∅ : TarskiSet.{u}) := hAG0 x hxA
    by_cases hr0 : r = (∅ : TarskiSet.{u})
    · rw [hr0] at h0; exact not_mem_empty x (h0 ▸ hxG0)
    · have h0lt : (∅ : TarskiSet.{u}) <ᵉ r := ⟨(th1 hn hr).1, fun e => hr0 e.symm⟩
      have hcl := (hGmono (∅ : TarskiSet.{u}) r (th6 hn).1 hr h0lt).2.2
      exact not_mem_empty x (h0 ▸ hcl x (PRE_TOPC.th18 (hGsub (∅ : TarskiSet.{u}) (th6 hn).1) x hxG0))
  have hGle : ∀ r1 r2, r1 ∈ dyadic n → r2 ∈ dyadic n → r1 ≤ᵉ r2 →
      FUNCT_1.apply G r1 ⊆ FUNCT_1.apply G r2 := fun r1 r2 hr1 hr2 hle => by
    by_cases heq : r1 = r2
    · rcases heq with rfl; exact fun _ h => h
    · have hlt : r1 <ᵉ r2 := ⟨hle, heq⟩
      have hcl := (hGmono r1 r2 hr1 hr2 hlt).2.2
      exact fun x hx => hcl x (PRE_TOPC.th18 (hGsub r1 hr1) x hx)
  -- For each r ∈ dyadic(n+1)  dyadic(n), choose a Between set for G(r⁻) and G(r⁺)
  let rMinus (r : TarskiSet.{u}) :=
    (axis (n +ᶜ FUNCT_3.one) r -ᶜ FUNCT_3.one) /ᶜ NEWTON.pow XCMPLX_1.two (n +ᶜ FUNCT_3.one)
  let rPlus (r : TarskiSet.{u}) :=
    (axis (n +ᶜ FUNCT_3.one) r +ᶜ FUNCT_3.one) /ᶜ NEWTON.pow XCMPLX_1.two (n +ᶜ FUNCT_3.one)
  have hexC : ∀ r, r ∈ dyadic (n +ᶜ FUNCT_3.one) → r ∉ dyadic n →
      ∃ C, isBetween T (FUNCT_1.apply G (rMinus r)) (FUNCT_1.apply G (rPlus r)) C := by
    intro r hr hnr
    have h13 := th13 hn hr hnr
    have h12 := th12 hn1 hr
    have hm := hGmono (rMinus r) (rPlus r) h13.1 h13.2 h12
    rcases th20 hT hnorm (hGsub _ h13.1) (hGsub _ h13.2) hm.1 hm.2.1 (hGne _ h13.1) hm.2.2 with
      ⟨C, hC, hCne, hCop, hCl1, hCl2⟩
    exact ⟨C, hC, hCne, hCop, hCl1, hCl2⟩
  let val (r : TarskiSet.{u}) : TarskiSet.{u} :=
    if h : r ∈ dyadic n then FUNCT_1.apply G r
    else if h1 : r ∈ dyadic (n +ᶜ FUNCT_3.one) then Classical.choose (hexC r h1 h)
    else (∅ : TarskiSet.{u})
  have hval_sub : ∀ r, r ∈ dyadic (n +ᶜ FUNCT_3.one) → val r ⊆ T.carrier := by
    intro r hr
    unfold val
    by_cases h : r ∈ dyadic n
    · rw [dite_eq_left h]; exact hGsub r h
    · rw [dite_eq_right h, dite_eq_left hr]; exact (Classical.choose_spec (hexC r hr h)).1
  have hval_open : ∀ r, r ∈ dyadic (n +ᶜ FUNCT_3.one) → PRE_TOPC.isOpen T (val r) := by
    intro r hr
    unfold val
    by_cases h : r ∈ dyadic n
    · rw [dite_eq_left h]
      by_cases hr0 : r = (∅ : TarskiSet.{u})
      · rw [hr0]; exact (hGmono (∅ : TarskiSet.{u}) FUNCT_3.one (th6 hn).1 (th6 hn).2 zero_lt_one).1
      · exact (hGmono (∅ : TarskiSet.{u}) r (th6 hn).1 h ⟨(th1 hn h).1, fun e => hr0 e.symm⟩).2.1
    · rw [dite_eq_right h, dite_eq_left hr]; exact (Classical.choose_spec (hexC r hr h)).2.2.1
  let F := AXIOMS.sep (ZFMISC_1.product (dyadic (n +ᶜ FUNCT_3.one)) (ZFMISC_1.bool T.carrier))
    (fun p => ∃ r, r ∈ dyadic (n +ᶜ FUNCT_3.one) ∧ p = TARSKI.pair r (val r))
  have hFrel : RELAT_1.isRelation F := fun p hp => by
    rcases ((AXIOMS.sep_iff _ _ p).mp hp).2 with ⟨r, _, rfl⟩; exact ⟨r, val r, rfl⟩
  have hFfun : FUNCT_1.isFunctionLike F := fun x y1 y2 h1 h2 => by
    rcases ((AXIOMS.sep_iff _ _ _).mp h1).2 with ⟨r1, _, e1⟩
    rcases ((AXIOMS.sep_iff _ _ _).mp h2).2 with ⟨r2, _, e2⟩
    rcases TARSKI.pair_inj.mp e1 with ⟨rfl, rfl⟩
    rcases TARSKI.pair_inj.mp e2 with ⟨rfl, rfl⟩
    rfl
  have hFsub : F ⊆ ZFMISC_1.product (dyadic (n +ᶜ FUNCT_3.one)) (ZFMISC_1.bool T.carrier) :=
    fun p hp => ((AXIOMS.sep_iff _ _ p).mp hp).1
  have hFdom : RELAT_1.dom F = dyadic (n +ᶜ FUNCT_3.one) := by
    apply TARSKI.extensionality; intro r
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨y, hy⟩
      exact ((ZFMISC_1.th87).mp (hFsub _ hy)).1
    · intro hr
      refine ⟨val r, (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.th87).mpr ⟨hr, (ZFMISC_1.def1 T.carrier _).mpr (hval_sub r hr)⟩, r, hr, rfl⟩⟩
  have hFapp : ∀ r, r ∈ dyadic (n +ᶜ FUNCT_3.one) → FUNCT_1.apply F r = val r := fun r hr => by
    have hm : TARSKI.pair r (val r) ∈ F :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.th87).mpr ⟨hr, (ZFMISC_1.def1 T.carrier _).mpr (hval_sub r hr)⟩, r, hr, rfl⟩
    exact ((FUNCT_1.th1 hFfun).mp hm).2.symm
  have hFof : FUNCT_2.isFunctionOf F (dyadic (n +ᶜ FUNCT_3.one)) (ZFMISC_1.bool T.carrier) :=
    ⟨⟨⟨hFrel, hFfun⟩, hFsub⟩, fun _ => hFdom, fun h => absurd h (by
      intro h0; exact not_mem_empty (∅ : TarskiSet.{u}) (h0 ▸ (ZFMISC_1.def1 T.carrier (∅ : TarskiSet.{u})).mpr XBOOLE_1.th2))⟩
  have hFext : ∀ r, r ∈ dyadic n → FUNCT_1.apply F r = FUNCT_1.apply G r := fun r hr => by
    rw [hFapp r (th5 hn r hr)]
    unfold val; rw [dite_eq_left hr]
  refine ⟨F, hFof, ?_, ?_, ?_, hFext⟩
  · rw [hFext (∅ : TarskiSet.{u}) (th6 hn).1]; exact hAG0
  · rw [hFext FUNCT_3.one (th6 hn).2]; exact hBG1
  · intro r1 r2 hr1 hr2 hlt
    rw [hFapp r1 hr1, hFapp r2 hr2]
    refine ⟨hval_open r1 hr1, hval_open r2 hr2, ?_⟩
    by_cases h1 : r1 ∈ dyadic n
    · by_cases h2 : r2 ∈ dyadic n
      · unfold val; rw [dite_eq_left h1, dite_eq_left h2]
        exact (hGmono r1 r2 h1 h2 hlt).2.2
      · unfold val; rw [dite_eq_left h1, dite_eq_right h2, dite_eq_left hr2]
        have hsp := Classical.choose_spec (hexC r2 hr2 h2)
        have h13 := th13 hn hr2 h2
        have h15 := (th15 hn1 hr1 hr2 hlt).1
        have hcl : PRE_TOPC.Cl T (FUNCT_1.apply G r1) ⊆ PRE_TOPC.Cl T (FUNCT_1.apply G (rMinus r2)) :=
          PRE_TOPC.th19 (hGle r1 (rMinus r2) h1 h13.1 h15)
        exact fun x hx => hsp.2.2.2.1 x (hcl x hx)
    · by_cases h2 : r2 ∈ dyadic n
      · unfold val; rw [dite_eq_right h1, dite_eq_left hr1, dite_eq_left h2]
        have hsp := Classical.choose_spec (hexC r1 hr1 h1)
        have h13 := th13 hn hr1 h1
        have h15 := (th15 hn1 hr1 hr2 hlt).2
        exact fun x hx => hGle (rPlus r1) r2 h13.2 h2 h15 x (hsp.2.2.2.2 x hx)
      · unfold val; rw [dite_eq_right h1, dite_eq_left hr1, dite_eq_right h2, dite_eq_left hr2]
        have hsp1 := Classical.choose_spec (hexC r1 hr1 h1)
        have hsp2 := Classical.choose_spec (hexC r2 hr2 h2)
        have h13_1 := th13 hn hr1 h1
        have h13_2 := th13 hn hr2 h2
        have h16 := th16 hn hr1 hr2 hlt h1 h2
        intro x hx
        have hx1 := hsp1.2.2.2.2 x hx
        have hx2 := hGle (rPlus r1) (rMinus r2) h13_1.2 h13_2.1 h16 x hx1
        exact hsp2.2.2.2.1 x (PRE_TOPC.th18 (hGsub _ h13_2.1) x hx2)

end URYSOHN1

