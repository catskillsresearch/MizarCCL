module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.FINSET_1
public import MizarCCL.SEQ_4
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_2
public import MizarCCL.COMPTS_1
public import MizarCCL.METRIC_1
public import MizarCCL.PCOMPS_1

/-!
# MizarCCL.ALI2 — Fix Point Theorem for Compact Spaces

Formalization of Mizar MML article ALI2 (Alicia de la Cruz, 1991):
contractions on non-empty metric spaces (Def1), existence registration
(constant map with Lipschitz constant 1/2), Contraction mode, and
Theorem 1 (Banach Fixed Point Theorem for Compact Metric Spaces).
-/

@[expose] public section

namespace ALI2

-- ============================================================================
-- Local Arithmetic & Set Helpers
-- ============================================================================

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro x
    rw [FUNCT_3.one, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    exact ⟨fun hx => Or.inr hx, fun h => h.elim (fun he => False.elim ((XBOOLE_0.empty_iff x).mp he)) id⟩
  rw [h]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem two_isNatural : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural one_isNatural

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  NUMBERS.th19 _ ORDINAL1.empty_isNatural

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  NUMBERS.th19 _ one_isNatural

private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) :=
  NUMBERS.th19 _ two_isNatural

private theorem real_isComplex {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XCMPLX_0.isComplex a :=
  XCMPLX_0.real_isComplex ha

private theorem add_zero_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.add a (∅ : TarskiSet.{u}) = a := by
  rw [XCMPLX_0.add_real ha zero_isReal, ARYTM_0.th11 ha zero_isReal rfl]

private theorem zero_add_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.add (∅ : TarskiSet.{u}) a = a := by
  rw [XCMPLX_0.add_comm (real_isComplex zero_isReal) (real_isComplex ha), add_zero_real ha]

private theorem mul_one_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.mul a FUNCT_3.one = a := by
  rw [XCMPLX_0.mul_real ha one_isReal, ARYTM_0.th19 ha one_isReal rfl]

private theorem one_mul_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.mul FUNCT_3.one a = a := by
  rw [XCMPLX_0.mul_comm (real_isComplex one_isReal) (real_isComplex ha), mul_one_real ha]

private theorem mul_zero_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.mul a (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  rw [XCMPLX_0.mul_real ha zero_isReal, ARYTM_0.th12 ha zero_isReal rfl]

private theorem zero_mul_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.mul (∅ : TarskiSet.{u}) a = (∅ : TarskiSet.{u}) := by
  rw [XCMPLX_0.mul_comm (real_isComplex zero_isReal) (real_isComplex ha), mul_zero_real ha]

private theorem zero_lt_one : XXREAL_0.lt (∅ : TarskiSet.{u}) FUNCT_3.one := by
  refine ⟨NAT_1.th2 one_isNatural, fun h => ?_⟩
  have hm : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 _ _).mpr rfl
  rw [← h] at hm
  exact (XBOOLE_0.empty_iff _).mp hm

private theorem zero_lt_two : XXREAL_0.lt (∅ : TarskiSet.{u}) XCMPLX_1.two := by
  refine ⟨NAT_1.th2 two_isNatural, fun h => ?_⟩
  have hm : FUNCT_3.one ∈ XCMPLX_1.two := by
    change FUNCT_3.one ∈ ORDINAL1.succ FUNCT_3.one
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
  rw [← h] at hm
  exact (XBOOLE_0.empty_iff _).mp hm

private theorem one_add_one_eq_two :
    XCMPLX_0.add (FUNCT_3.one : TarskiSet.{u}) FUNCT_3.one = XCMPLX_1.two := by
  have h1 := XCMPLX_1.th11 (real_isComplex one_isReal)
  rw [mul_one_real two_isReal] at h1
  exact h1.symm

private theorem le_trans_real {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : XXREAL_0.le a b) (h2 : XXREAL_0.le b c) : XXREAL_0.le a c :=
  XXREAL_0.th2 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hb) (XXREAL_0.real_isExtReal hc) h1 h2

private theorem lt_of_le_of_lt_real {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : XXREAL_0.le a b) (h2 : XXREAL_0.lt b c) : XXREAL_0.lt a c := by
  refine ⟨le_trans_real ha hb hc h1 h2.1, ?_⟩
  intro heq; subst heq
  exact h2.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal hb) (XXREAL_0.real_isExtReal ha) h2.1 h1)

private theorem lt_of_lt_of_le_real {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : XXREAL_0.lt a b) (h2 : XXREAL_0.le b c) : XXREAL_0.lt a c := by
  refine ⟨le_trans_real ha hb hc h1.1 h2, ?_⟩
  intro heq; subst heq
  exact h1.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hb) h1.1 h2)

private theorem real_not_le_iff_lt {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    ¬ XXREAL_0.le a b ↔ XXREAL_0.lt b a := by
  constructor
  · intro hnot
    rcases XXREAL_0.le_connected (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hb) with h | h
    · exact False.elim (hnot h)
    · exact ⟨h, fun heq => hnot (heq ▸ XXREAL_0.le_refl (XXREAL_0.real_isExtReal hb))⟩
  · intro hlt hle
    exact hlt.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal hb) (XXREAL_0.real_isExtReal ha) hlt.1 hle)

private theorem ne_empty_not_isEmpty {X : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u})) :
    ¬ XBOOLE_0.isEmpty X :=
  fun hE => hE (XBOOLE_0.th7 hX)

private theorem elem_mem {X x : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u}))
    (hx : SUBSET_1.isElement x X) : x ∈ X :=
  (SUBSET_1.isElement_iff_mem (ne_empty_not_isEmpty hX)).mp hx

private theorem fn_apply_mem {D f x : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f D D) (hx : x ∈ D) : FUNCT_1.apply f x ∈ D := by
  have hd : x ∈ RELAT_1.dom f := (hf.2.1 hD).symm ▸ hx
  have hpair : TARSKI.pair x (FUNCT_1.apply f x) ∈ f := (@FUNCT_1.def2 f x).1 hd
  exact ((ZFMISC_1.th87).mp (hf.1.2 _ hpair)).2

-- Natural embedding and real powers on Nat
private noncomputable def natEmb : Nat → TarskiSet.{u}
  | 0 => (∅ : TarskiSet.{u})
  | k + 1 => XCMPLX_0.add (natEmb k) FUNCT_3.one

private theorem natEmb_isNatural (k : Nat) : ORDINAL1.isNatural (natEmb.{u} k) := by
  induction k with
  | zero => exact ORDINAL1.empty_isNatural
  | succ k ih => exact NAT_1.add_isNatural ih one_isNatural

private theorem natEmb_isReal (k : Nat) : XREAL_0.isReal (natEmb.{u} k) :=
  NUMBERS.th19 _ (natEmb_isNatural k)

private theorem exists_natEmb {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ∃ k : Nat, natEmb.{u} k = n := by
  refine NAT_1.sch_NatInd (fun m => ∃ k : Nat, natEmb.{u} k = m) ⟨0, rfl⟩ ?_ n hn
  intro m _ ⟨k, hk⟩
  exact ⟨k + 1, by dsimp only [natEmb]; rw [hk]⟩

private noncomputable def realPow (L : TarskiSet.{u}) : Nat → TarskiSet.{u}
  | 0 => FUNCT_3.one
  | k + 1 => XCMPLX_0.mul L (realPow L k)

private theorem realPow_isReal {L : TarskiSet.{u}} (hL : XREAL_0.isReal L) (k : Nat) :
    XREAL_0.isReal (realPow L k) := by
  induction k with
  | zero => exact one_isReal
  | succ k ih => exact XREAL_0.mul_isReal hL ih

private theorem realPow_pos {L : TarskiSet.{u}} (hL : XREAL_0.isReal L)
    (hLpos : XXREAL_0.lt (∅ : TarskiSet.{u}) L) (k : Nat) :
    XXREAL_0.lt (∅ : TarskiSet.{u}) (realPow L k) := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih => exact XREAL_1.th129 hL (realPow_isReal hL k) hLpos ih

private theorem realPow_anti {L : TarskiSet.{u}} (hL : XREAL_0.isReal L)
    (hLpos : XXREAL_0.lt (∅ : TarskiSet.{u}) L) (hLlt1 : XXREAL_0.lt L FUNCT_3.one)
    {n m : Nat} (hnm : n ≤ m) :
    XXREAL_0.le (realPow L m) (realPow L n) := by
  induction hnm with
  | refl => exact XXREAL_0.le_refl (XXREAL_0.real_isExtReal (realPow_isReal hL n))
  | @step m _ ih =>
    have hstep : XXREAL_0.le (realPow L (m + 1)) (realPow L m) := by
      dsimp only [realPow]
      have h1 := XREAL_1.th64 hL one_isReal (realPow_isReal hL m) hLlt1.1 (realPow_pos hL hLpos m).1
      rw [one_mul_real (realPow_isReal hL m)] at h1
      exact h1
    exact le_trans_real (realPow_isReal hL (m + 1)) (realPow_isReal hL m) (realPow_isReal hL n) hstep ih

private theorem realPow_mul_inv {L : TarskiSet.{u}} (hL : XREAL_0.isReal L)
    (hLne : L ≠ (∅ : TarskiSet.{u})) (k : Nat) :
    XCMPLX_0.mul (realPow L k) (realPow (XCMPLX_0.div FUNCT_3.one L) k) = FUNCT_3.one := by
  have hinvR : XREAL_0.isReal (XCMPLX_0.div FUNCT_3.one L) := XREAL_0.div_isReal one_isReal hL
  induction k with
  | zero => exact mul_one_real one_isReal
  | succ k ih =>
    dsimp only [realPow]
    have hLk := real_isComplex (realPow_isReal hL k)
    have hIk := real_isComplex (realPow_isReal hinvR k)
    have hLc := real_isComplex hL
    have hIc := real_isComplex hinvR
    have hrearr : XCMPLX_0.mul (XCMPLX_0.mul L (realPow L k))
                    (XCMPLX_0.mul (XCMPLX_0.div FUNCT_3.one L) (realPow (XCMPLX_0.div FUNCT_3.one L) k)) =
                  XCMPLX_0.mul (XCMPLX_0.mul L (XCMPLX_0.div FUNCT_3.one L))
                    (XCMPLX_0.mul (realPow L k) (realPow (XCMPLX_0.div FUNCT_3.one L) k)) := by
      rw [← XCMPLX_1.th4 hLc hLk (XCMPLX_0.mul_isComplex hIc hIk),
          XCMPLX_1.th4 hLk hIc hIk,
          XCMPLX_0.mul_comm hLk hIc,
          ← XCMPLX_1.th4 hIc hLk hIk,
          XCMPLX_1.th4 hLc hIc (XCMPLX_0.mul_isComplex hLk hIk)]
    rw [hrearr, ih, mul_one_real (XREAL_0.mul_isReal hL hinvR)]
    rw [XCMPLX_0.mul_comm hLc hIc]
    exact XCMPLX_1.th87 (real_isComplex one_isReal) hLc hLne

private theorem bernoulli {d : TarskiSet.{u}} (hd : XREAL_0.isReal d)
    (hd0 : XXREAL_0.le (∅ : TarskiSet.{u}) d) (k : Nat) :
    XXREAL_0.le (XCMPLX_0.add FUNCT_3.one (XCMPLX_0.mul (natEmb.{u} k) d))
                (realPow (XCMPLX_0.add FUNCT_3.one d) k) := by
  have h1d : XREAL_0.isReal (XCMPLX_0.add FUNCT_3.one d) := XREAL_0.add_isReal one_isReal hd
  have h1d_ge0 : XXREAL_0.le (∅ : TarskiSet.{u}) (XCMPLX_0.add FUNCT_3.one d) := by
    have h := XREAL_1.th7 zero_isReal one_isReal zero_isReal hd zero_lt_one.1 hd0
    rw [add_zero_real zero_isReal] at h
    exact h
  induction k with
  | zero =>
    dsimp only [natEmb, realPow]
    rw [zero_mul_real hd, add_zero_real one_isReal]
    exact XXREAL_0.le_refl (XXREAL_0.real_isExtReal one_isReal)
  | succ k ih =>
    dsimp only [natEmb, realPow]
    have hkd : XREAL_0.isReal (XCMPLX_0.mul (natEmb.{u} k) d) := XREAL_0.mul_isReal (natEmb_isReal k) hd
    have h1kd : XREAL_0.isReal (XCMPLX_0.add FUNCT_3.one (XCMPLX_0.mul (natEmb.{u} k) d)) :=
      XREAL_0.add_isReal one_isReal hkd
    have hstep1 : XXREAL_0.le (XCMPLX_0.mul (XCMPLX_0.add FUNCT_3.one d)
                                (XCMPLX_0.add FUNCT_3.one (XCMPLX_0.mul (natEmb.{u} k) d)))
                              (XCMPLX_0.mul (XCMPLX_0.add FUNCT_3.one d)
                                (realPow (XCMPLX_0.add FUNCT_3.one d) k)) := by
      have h := XREAL_1.th64 h1kd (realPow_isReal h1d k) h1d ih h1d_ge0
      rw [XCMPLX_0.mul_comm (real_isComplex h1kd) (real_isComplex h1d),
          XCMPLX_0.mul_comm (real_isComplex (realPow_isReal h1d k)) (real_isComplex h1d)] at h
      exact h
    -- (1 + d) * (1 + k*d) = 1 + (k + 1)*d + d*(k*d) ≥ 1 + (k + 1)*d
    have hexpand : XCMPLX_0.mul (XCMPLX_0.add FUNCT_3.one d)
                     (XCMPLX_0.add FUNCT_3.one (XCMPLX_0.mul (natEmb.{u} k) d)) =
                   XCMPLX_0.add
                     (XCMPLX_0.add FUNCT_3.one (XCMPLX_0.mul (XCMPLX_0.add (natEmb.{u} k) FUNCT_3.one) d))
                     (XCMPLX_0.mul d (XCMPLX_0.mul (natEmb.{u} k) d)) := by
      have h1c := real_isComplex one_isReal
      have hdc := real_isComplex hd
      have hkc := real_isComplex (natEmb_isReal k)
      have hkdc := real_isComplex hkd
      rw [XCMPLX_0.mul_comm (real_isComplex h1d) (real_isComplex h1kd),
          XCMPLX_1.th8 (real_isComplex h1kd) h1c hdc,
          XCMPLX_0.mul_comm (real_isComplex h1kd) h1c, one_mul_real h1kd,
          XCMPLX_0.mul_comm (real_isComplex h1kd) hdc,
          XCMPLX_1.th8 hdc h1c hkdc,
          mul_one_real hd,
          XCMPLX_1.th1 (XCMPLX_0.add_isComplex h1c hkdc) hdc (XCMPLX_0.mul_isComplex hdc hkdc)]
      -- Now LHS is ((1 + k*d) + d) + d*(k*d), RHS is (1 + (k+1)*d) + d*(k*d)
      congr 1
      rw [← XCMPLX_1.th1 h1c hkdc hdc]
      congr 1
      rw [XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex hkc h1c) hdc,
          XCMPLX_1.th8 hdc hkc h1c,
          XCMPLX_0.mul_comm hdc hkc, mul_one_real hd]
    have hdkd_ge0 : XXREAL_0.le (∅ : TarskiSet.{u}) (XCMPLX_0.mul d (XCMPLX_0.mul (natEmb.{u} k) d)) := by
      have hk_ge0 : XXREAL_0.le (∅ : TarskiSet.{u}) (natEmb.{u} k) := NAT_1.th2 (natEmb_isNatural k)
      have hkd_ge0 : XXREAL_0.le (∅ : TarskiSet.{u}) (XCMPLX_0.mul (natEmb.{u} k) d) := by
        have h := XREAL_1.th64 zero_isReal (natEmb_isReal k) hd hk_ge0 hd0
        rw [zero_mul_real hd] at h; exact h
      have h := XREAL_1.th64 zero_isReal hd hkd hd0 hkd_ge0
      rw [zero_mul_real hkd] at h; exact h
    have hlhsR : XREAL_0.isReal (XCMPLX_0.add FUNCT_3.one (XCMPLX_0.mul (XCMPLX_0.add (natEmb.{u} k) FUNCT_3.one) d)) :=
      XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal (XREAL_0.add_isReal (natEmb_isReal k) one_isReal) hd)
    have hstep0 : XXREAL_0.le
                    (XCMPLX_0.add FUNCT_3.one (XCMPLX_0.mul (XCMPLX_0.add (natEmb.{u} k) FUNCT_3.one) d))
                    (XCMPLX_0.mul (XCMPLX_0.add FUNCT_3.one d)
                      (XCMPLX_0.add FUNCT_3.one (XCMPLX_0.mul (natEmb.{u} k) d))) := by
      rw [hexpand]
      have h := XREAL_1.th7 hlhsR hlhsR zero_isReal (XREAL_0.mul_isReal hd hkd)
                  (XXREAL_0.le_refl (XXREAL_0.real_isExtReal hlhsR)) hdkd_ge0
      rw [add_zero_real hlhsR] at h
      exact h
    exact le_trans_real hlhsR (XREAL_0.mul_isReal h1d h1kd) (realPow_isReal h1d (k + 1)) hstep0 hstep1

private theorem realPow_lt_any {L a eps : TarskiSet.{u}}
    (hL : XREAL_0.isReal L) (hLpos : XXREAL_0.lt (∅ : TarskiSet.{u}) L)
    (hLlt1 : XXREAL_0.lt L FUNCT_3.one)
    (ha : XREAL_0.isReal a) (ha0 : XXREAL_0.le (∅ : TarskiSet.{u}) a)
    (heps : XREAL_0.isReal eps) (hepspos : XXREAL_0.lt (∅ : TarskiSet.{u}) eps) :
    ∃ k : Nat, XXREAL_0.lt (XCMPLX_0.mul a (realPow L k)) eps := by
  by_cases ha_eq0 : a = (∅ : TarskiSet.{u})
  · refine ⟨0, ?_⟩
    rw [ha_eq0, zero_mul_real (realPow_isReal hL 0)]
    exact hepspos
  · have ha_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) a := ⟨ha0, fun h => ha_eq0 h.symm⟩
    have hLne : L ≠ (∅ : TarskiSet.{u}) := fun h => hLpos.2 h.symm
    let invL := XCMPLX_0.div FUNCT_3.one L
    have hinvLR : XREAL_0.isReal invL := XREAL_0.div_isReal one_isReal hL
    have hinvL_gt1 : XXREAL_0.lt FUNCT_3.one invL := by
      -- Wait: let's prove 1 < 1/L directly from L < 1 and 0 < L:
      -- (1/L) * L = 1, so if 1/L ≤ 1 then 1 = (1/L)*L ≤ 1*L = L, contradicting L < 1.
      exact (real_not_le_iff_lt hinvLR one_isReal).mp (fun hle => by
        have hm := XREAL_1.th64 hinvLR one_isReal hL hle hLpos.1
        rw [one_mul_real hL, XCMPLX_1.th87 (real_isComplex one_isReal) (real_isComplex hL) hLne] at hm
        exact (real_not_le_iff_lt one_isReal hL).mpr hLlt1 hm)
    let d := XCMPLX_0.sub invL FUNCT_3.one
    have hdR : XREAL_0.isReal d := XREAL_0.sub_isReal hinvLR one_isReal
    have hd_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) d := XREAL_1.th50 one_isReal hinvLR hinvL_gt1
    have hinvL_eq : invL = XCMPLX_0.add FUNCT_3.one d := by
      rw [XCMPLX_0.add_comm (real_isComplex one_isReal) (real_isComplex hdR)]
      exact XCMPLX_1.th27 (real_isComplex hinvLR) (real_isComplex one_isReal)
    let bound := XCMPLX_0.div (XCMPLX_0.div a eps) d
    have hboundR : XREAL_0.isReal bound := XREAL_0.div_isReal (XREAL_0.div_isReal ha heps) hdR
    rcases SEQ_4.th3 hboundR with ⟨n, hnNat, hbound_lt_n⟩
    rcases exists_natEmb hnNat with ⟨k, hk⟩
    rw [← hk] at hbound_lt_n
    refine ⟨k, ?_⟩
    -- a/eps < k*d < 1 + k*d ≤ (1+d)^k = invL^k
    have hdne : d ≠ (∅ : TarskiSet.{u}) := fun h => hd_pos.2 h.symm
    have hae_lt_kd : XXREAL_0.lt (XCMPLX_0.div a eps) (XCMPLX_0.mul (natEmb.{u} k) d) := by
      have h := XREAL_1.th68 hboundR (natEmb_isReal k) hdR hd_pos hbound_lt_n
      rw [XCMPLX_1.th87 (real_isComplex (XREAL_0.div_isReal ha heps)) (real_isComplex hdR) hdne] at h
      exact h
    have hkd_lt_1kd : XXREAL_0.lt (XCMPLX_0.mul (natEmb.{u} k) d)
                        (XCMPLX_0.add FUNCT_3.one (XCMPLX_0.mul (natEmb.{u} k) d)) := by
      have hkdR := XREAL_0.mul_isReal (natEmb_isReal k) hdR
      have h := XREAL_1.th8 zero_isReal one_isReal hkdR hkdR zero_lt_one (XXREAL_0.le_refl (XXREAL_0.real_isExtReal hkdR))
      rw [zero_add_real hkdR] at h
      exact h
    have hae_lt_invLk : XXREAL_0.lt (XCMPLX_0.div a eps) (realPow invL k) := by
      have h1 := lt_of_lt_of_le_real (XREAL_0.div_isReal ha heps) (XREAL_0.mul_isReal (natEmb_isReal k) hdR)
                   (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal (natEmb_isReal k) hdR)) hae_lt_kd hkd_lt_1kd.1
      have h2 := bernoulli hdR hd_pos.1 k
      rw [← hinvL_eq] at h2
      exact lt_of_lt_of_le_real (XREAL_0.div_isReal ha heps)
              (XREAL_0.add_isReal one_isReal (XREAL_0.mul_isReal (natEmb_isReal k) hdR)) (realPow_isReal hinvLR k) h1 h2
    -- Multiply by eps * L^k > 0:
    have hLk_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) (realPow L k) := realPow_pos hL hLpos k
    have h1 := XREAL_1.th68 (XREAL_0.div_isReal ha heps) (realPow_isReal hinvLR k) heps hepspos hae_lt_invLk
    have hepsne : eps ≠ (∅ : TarskiSet.{u}) := fun h => hepspos.2 h.symm
    rw [XCMPLX_1.th87 (real_isComplex ha) (real_isComplex heps) hepsne] at h1
    have h2 := XREAL_1.th68 ha (XREAL_0.mul_isReal (realPow_isReal hinvLR k) heps) (realPow_isReal hL k) hLk_pos h1
    have hrhs : XCMPLX_0.mul (XCMPLX_0.mul (realPow invL k) eps) (realPow L k) = eps := by
      have hIkc := real_isComplex (realPow_isReal hinvLR k)
      have hLkc := real_isComplex (realPow_isReal hL k)
      have hepsc := real_isComplex heps
      rw [XCMPLX_0.mul_comm (XCMPLX_0.mul_isComplex hIkc hepsc) hLkc,
          XCMPLX_1.th4 hLkc hIkc hepsc,
          realPow_mul_inv hL hLne k,
          one_mul_real heps]
    rw [hrhs] at h2
    exact h2

-- Iterate f^n(x0) on Nat
private noncomputable def fnIter (f x0 : TarskiSet.{u}) : Nat → TarskiSet.{u}
  | 0 => x0
  | k + 1 => FUNCT_1.apply f (fnIter f x0 k)

private theorem fnIter_mem {D f x0 : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f D D) (hx0 : x0 ∈ D) (k : Nat) :
    fnIter f x0 k ∈ D := by
  induction k with
  | zero => exact hx0
  | succ k ih => exact fn_apply_mem hD hf ih

-- ============================================================================
-- Contraction Definition, Registration, and Mode (Def1)
-- ============================================================================

/-- Mizar ALI2:def 1: f is a contraction on non-empty MetrSpace M. -/
def isContraction (M : METRIC_1.MetrStruct.{u}) (f : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf f M.carrier M.carrier ∧
  ∃ L, XREAL_0.isReal L ∧ XXREAL_0.lt (∅ : TarskiSet.{u}) L ∧ XXREAL_0.lt L FUNCT_3.one ∧
    ∀ x y, STRUCT_0.isElement x M.toOneSorted → STRUCT_0.isElement y M.toOneSorted →
      XXREAL_0.le (METRIC_1.dist M (FUNCT_1.apply f x) (FUNCT_1.apply f y))
        (XCMPLX_0.mul L (METRIC_1.dist M x y))

/-- Mizar ALI2 registration 1: existence of a contraction on any non-empty MetrSpace M. -/
theorem contraction_exists {M : METRIC_1.MetrStruct.{u}}
    (hMne : M.carrier ≠ (∅ : TarskiSet.{u})) (hM : METRIC_1.isMetrSpace M) :
    ∃ f, isContraction M f := by
  rcases XBOOLE_0.th7 hMne with ⟨x0, hx0⟩
  let f := FUNCOP_1.mapsTo M.carrier x0
  have hfn : FUNCT_1.isFunction f := FUNCOP_1.mapsTo_isFunction M.carrier x0
  have hdom : RELAT_1.dom f = M.carrier := FUNCOP_1.mapsTo_dom M.carrier x0
  have hrng : RELAT_1.rng f ⊆ M.carrier := by
    intro y hy
    rcases (FUNCT_1.def3 hfn.2).mp hy with ⟨z, hz, rfl⟩
    rw [hdom] at hz
    rw [FUNCOP_1.th7 hz]
    exact hx0
  have hhalfR : XREAL_0.isReal (XCMPLX_0.div FUNCT_3.one XCMPLX_1.two) :=
    XREAL_0.div_isReal one_isReal two_isReal
  have hhalf_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) (XCMPLX_0.div FUNCT_3.one XCMPLX_1.two) :=
    XREAL_1.th139 one_isReal two_isReal zero_lt_one zero_lt_two
  have h1lt2 : XXREAL_0.lt (FUNCT_3.one : TarskiSet.{u}) XCMPLX_1.two := by
    have h := XREAL_1.th8 zero_isReal one_isReal one_isReal one_isReal
                zero_lt_one (XXREAL_0.le_refl (XXREAL_0.real_isExtReal one_isReal))
    rw [zero_add_real one_isReal, one_add_one_eq_two] at h
    exact h
  have hhalf_lt1 : XXREAL_0.lt (XCMPLX_0.div FUNCT_3.one XCMPLX_1.two) FUNCT_3.one := by
    have h2ne : (XCMPLX_1.two : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := fun h => zero_lt_two.2 h.symm
    exact (real_not_le_iff_lt one_isReal hhalfR).mp (fun hle => by
      have hm := XREAL_1.th64 one_isReal hhalfR two_isReal hle zero_lt_two.1
      rw [one_mul_real two_isReal,
          XCMPLX_1.th87 (real_isComplex one_isReal) (real_isComplex two_isReal) h2ne] at hm
      exact (real_not_le_iff_lt two_isReal one_isReal).mpr h1lt2 hm)
  refine ⟨f, FUNCT_2.functionOf_of hfn hdom hrng, XCMPLX_0.div FUNCT_3.one XCMPLX_1.two, hhalfR, hhalf_pos, hhalf_lt1, ?_⟩
  intro z y hz hy
  have hfz : FUNCT_1.apply f z = x0 := FUNCOP_1.th7 (elem_mem hMne hz)
  have hfy : FUNCT_1.apply f y = x0 := FUNCOP_1.th7 (elem_mem hMne hy)
  rw [hfz, hfy]
  have hd0 : METRIC_1.dist M x0 x0 = (∅ : TarskiSet.{u}) := hM.1 x0 (SUBSET_1.isElement_of hx0)
  rw [hd0]
  have hdzy_ge0 : XXREAL_0.le (∅ : TarskiSet.{u}) (METRIC_1.dist M z y) :=
    METRIC_1.th5 hM.2.2.1 hM.2.2.2 hM.1 hz hy
  have hmul := XREAL_1.th64 zero_isReal (METRIC_1.dist_isReal hz hy) hhalfR hdzy_ge0 hhalf_pos.1
  rw [zero_mul_real hhalfR, XCMPLX_0.mul_comm (real_isComplex (METRIC_1.dist_isReal hz hy)) (real_isComplex hhalfR)] at hmul
  exact hmul

/-- Mizar ALI2 mode Contraction of M. -/
abbrev isContractionOf (M : METRIC_1.MetrStruct.{u}) (f : TarskiSet.{u}) : Prop :=
  isContraction M f

-- ============================================================================
-- Theorem 1: Banach Fixed Point Theorem for Compact Metric Spaces
-- ============================================================================

/-- Mizar ALI2:1: Every contraction f on a non-empty compact MetrSpace M has a unique fixed point. -/
theorem th1 {M : METRIC_1.MetrStruct.{u}}
    (hMne : M.carrier ≠ (∅ : TarskiSet.{u})) (hM : METRIC_1.isMetrSpace M)
    (hcomp : COMPTS_1.isCompact (PCOMPS_1.TopSpaceMetr M))
    {f : TarskiSet.{u}} (hf : isContraction M f) :
    ∃ c, STRUCT_0.isElement c M.toOneSorted ∧
      FUNCT_1.apply f c = c ∧
      ∀ x, STRUCT_0.isElement x M.toOneSorted → FUNCT_1.apply f x = x → x = c := by
  rcases hf with ⟨hffn, L, hLR, hLpos, hLlt1, hLip⟩
  rcases XBOOLE_0.th7 hMne with ⟨x0, hx0⟩
  have hx0e : STRUCT_0.isElement x0 M.toOneSorted := SUBSET_1.isElement_of hx0
  have hfx0e : STRUCT_0.isElement (FUNCT_1.apply f x0) M.toOneSorted :=
    SUBSET_1.isElement_of (fn_apply_mem hMne hffn hx0)
  let a := METRIC_1.dist M x0 (FUNCT_1.apply f x0)
  have haR : XREAL_0.isReal a := METRIC_1.dist_isReal hx0e hfx0e
  have ha0 : XXREAL_0.le (∅ : TarskiSet.{u}) a := METRIC_1.th5 hM.2.2.1 hM.2.2.2 hM.1 hx0e hfx0e
  -- Closed sets B_k = { x ∈ M.carrier | dist(x, f(x)) ≤ a * L^k }
  let B : Nat → TarskiSet.{u} := fun k =>
    AXIOMS.sep M.carrier (fun x =>
      XXREAL_0.le (METRIC_1.dist M x (FUNCT_1.apply f x)) (XCMPLX_0.mul a (realPow L k)))
  have hB_sub : ∀ k, B k ⊆ M.carrier := fun k x hx => ((AXIOMS.sep_iff _ _ x).mp hx).1
  have hB_anti : ∀ {n m : Nat}, n ≤ m → B m ⊆ B n := by
    intro n m hnm x hx
    rcases (AXIOMS.sep_iff _ _ x).mp hx with ⟨hxM, hle⟩
    refine (AXIOMS.sep_iff _ _ x).mpr ⟨hxM, ?_⟩
    have hxe : STRUCT_0.isElement x M.toOneSorted := SUBSET_1.isElement_of hxM
    have hfxe : STRUCT_0.isElement (FUNCT_1.apply f x) M.toOneSorted :=
      SUBSET_1.isElement_of (fn_apply_mem hMne hffn hxM)
    have hpow := realPow_anti hLR hLpos hLlt1 hnm
    have hmul := XREAL_1.th64 (realPow_isReal hLR m) (realPow_isReal hLR n) haR hpow ha0
    rw [XCMPLX_0.mul_comm (real_isComplex (realPow_isReal hLR m)) (real_isComplex haR),
        XCMPLX_0.mul_comm (real_isComplex (realPow_isReal hLR n)) (real_isComplex haR)] at hmul
    exact le_trans_real (METRIC_1.dist_isReal hxe hfxe)
      (XREAL_0.mul_isReal haR (realPow_isReal hLR m))
      (XREAL_0.mul_isReal haR (realPow_isReal hLR n)) hle hmul
  -- Iterates f^k(x0) lie in B k
  have hiter_dist : ∀ k : Nat,
      XXREAL_0.le (METRIC_1.dist M (fnIter f x0 k) (FUNCT_1.apply f (fnIter f x0 k)))
                  (XCMPLX_0.mul a (realPow L k)) := by
    intro k
    induction k with
    | zero =>
      dsimp only [fnIter, realPow]
      rw [mul_one_real haR]
      exact XXREAL_0.le_refl (XXREAL_0.real_isExtReal haR)
    | succ k ih =>
      dsimp only [fnIter, realPow]
      have hyk := fnIter_mem hMne hffn hx0 k
      have hyke : STRUCT_0.isElement (fnIter f x0 k) M.toOneSorted := SUBSET_1.isElement_of hyk
      have hfke : STRUCT_0.isElement (FUNCT_1.apply f (fnIter f x0 k)) M.toOneSorted :=
        SUBSET_1.isElement_of (fn_apply_mem hMne hffn hyk)
      have hffke : STRUCT_0.isElement (FUNCT_1.apply f (FUNCT_1.apply f (fnIter f x0 k))) M.toOneSorted :=
        SUBSET_1.isElement_of (fn_apply_mem hMne hffn (fn_apply_mem hMne hffn hyk))
      have hstep := hLip (fnIter f x0 k) (FUNCT_1.apply f (fnIter f x0 k)) hyke hfke
      have hmul := XREAL_1.th64 (METRIC_1.dist_isReal hyke hfke)
                     (XREAL_0.mul_isReal haR (realPow_isReal hLR k)) hLR ih hLpos.1
      rw [XCMPLX_0.mul_comm (real_isComplex (METRIC_1.dist_isReal hyke hfke)) (real_isComplex hLR),
          XCMPLX_0.mul_comm (real_isComplex (XREAL_0.mul_isReal haR (realPow_isReal hLR k))) (real_isComplex hLR)] at hmul
      have hassoc : XCMPLX_0.mul L (XCMPLX_0.mul a (realPow L k)) =
                    XCMPLX_0.mul a (XCMPLX_0.mul L (realPow L k)) := by
        rw [XCMPLX_1.th4 (real_isComplex hLR) (real_isComplex haR) (real_isComplex (realPow_isReal hLR k)),
            XCMPLX_0.mul_comm (real_isComplex hLR) (real_isComplex haR),
            ← XCMPLX_1.th4 (real_isComplex haR) (real_isComplex hLR) (real_isComplex (realPow_isReal hLR k))]
      rw [hassoc] at hmul
      exact le_trans_real (METRIC_1.dist_isReal hfke hffke)
        (XREAL_0.mul_isReal hLR (METRIC_1.dist_isReal hyke hfke))
        (XREAL_0.mul_isReal haR (XREAL_0.mul_isReal hLR (realPow_isReal hLR k))) hstep hmul
  have hB_nonempty : ∀ k : Nat, fnIter f x0 k ∈ B k := fun k =>
    (AXIOMS.sep_iff _ _ _).mpr ⟨fnIter_mem hMne hffn hx0 k, hiter_dist k⟩
  -- Each B k is closed in TopSpaceMetr M
  have hB_closed : ∀ k : Nat, PRE_TOPC.isClosed (PCOMPS_1.TopSpaceMetr M) (B k) := by
    intro k
    change (M.carrier \ B k) ∈ PCOMPS_1.Family_open_set M
    have hcomp_sub : (M.carrier \ B k) ⊆ M.carrier := fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1
    rw [PCOMPS_1.mem_Family_open_set_iff hcomp_sub]
    intro x hx
    rcases (XBOOLE_0.def5 _ _ x).mp hx with ⟨hxM, hxnotB⟩
    have hxe : STRUCT_0.isElement x M.toOneSorted := SUBSET_1.isElement_of hxM
    have hfxM : FUNCT_1.apply f x ∈ M.carrier := fn_apply_mem hMne hffn hxM
    have hfxe : STRUCT_0.isElement (FUNCT_1.apply f x) M.toOneSorted := SUBSET_1.isElement_of hfxM
    have hdxR : XREAL_0.isReal (METRIC_1.dist M x (FUNCT_1.apply f x)) := METRIC_1.dist_isReal hxe hfxe
    have hbkR : XREAL_0.isReal (XCMPLX_0.mul a (realPow L k)) := XREAL_0.mul_isReal haR (realPow_isReal hLR k)
    have hgt : XXREAL_0.lt (XCMPLX_0.mul a (realPow L k)) (METRIC_1.dist M x (FUNCT_1.apply f x)) :=
      (real_not_le_iff_lt hdxR hbkR).mp (fun hle => hxnotB ((AXIOMS.sep_iff _ _ x).mpr ⟨hxM, hle⟩))
    let diff := XCMPLX_0.sub (METRIC_1.dist M x (FUNCT_1.apply f x)) (XCMPLX_0.mul a (realPow L k))
    have hdiffR : XREAL_0.isReal diff := XREAL_0.sub_isReal hdxR hbkR
    have hdiff_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) diff := XREAL_1.th50 hbkR hdxR hgt
    let r := XCMPLX_0.div diff XCMPLX_1.two
    have hrR : XREAL_0.isReal r := XREAL_0.div_isReal hdiffR two_isReal
    have hr_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) r := XREAL_1.th139 hdiffR two_isReal hdiff_pos zero_lt_two
    refine ⟨r, hrR, hr_pos, ?_⟩
    intro y hy
    have hyM : y ∈ M.carrier := METRIC_1.Ball_sub M x r y hy
    have hye : STRUCT_0.isElement y M.toOneSorted := SUBSET_1.isElement_of hyM
    have hfyM : FUNCT_1.apply f y ∈ M.carrier := fn_apply_mem hMne hffn hyM
    have hfye : STRUCT_0.isElement (FUNCT_1.apply f y) M.toOneSorted := SUBSET_1.isElement_of hfyM
    have hdxy_lt_r : XXREAL_0.lt (METRIC_1.dist M x y) r :=
      ((METRIC_1.th11 hxe hye).mp hy).2
    refine (XBOOLE_0.def5 _ _ y).mpr ⟨hyM, fun hyB => ?_⟩
    have hdy_le : XXREAL_0.le (METRIC_1.dist M y (FUNCT_1.apply f y)) (XCMPLX_0.mul a (realPow L k)) :=
      ((AXIOMS.sep_iff _ _ y).mp hyB).2
    -- dist(x, f(x)) ≤ dist(x, y) + dist(y, f(x)) ≤ dist(x, y) + dist(y, f(y)) + dist(f(y), f(x))
    have htri1 := hM.2.2.2 x y (FUNCT_1.apply f x) hxe hye hfxe
    have htri2 := hM.2.2.2 y (FUNCT_1.apply f y) (FUNCT_1.apply f x) hye hfye hfxe
    have hsym_fyfx : METRIC_1.dist M (FUNCT_1.apply f y) (FUNCT_1.apply f x) =
                     METRIC_1.dist M (FUNCT_1.apply f x) (FUNCT_1.apply f y) :=
      hM.2.2.1 (FUNCT_1.apply f y) (FUNCT_1.apply f x) hfye hfxe
    have hlip_xy := hLip x y hxe hye
    have hdxyR := METRIC_1.dist_isReal hxe hye
    have hdyfyR := METRIC_1.dist_isReal hye hfye
    have hdfxfyR := METRIC_1.dist_isReal hfxe hfye
    have hdxy_ge0 : XXREAL_0.le (∅ : TarskiSet.{u}) (METRIC_1.dist M x y) :=
      METRIC_1.th5 hM.2.2.1 hM.2.2.2 hM.1 hxe hye
    have hLxy_le_xy : XXREAL_0.le (XCMPLX_0.mul L (METRIC_1.dist M x y)) (METRIC_1.dist M x y) := by
      have h := XREAL_1.th64 hLR one_isReal hdxyR hLlt1.1 hdxy_ge0
      rw [one_mul_real hdxyR] at h; exact h
    have hdfyfx_lt_r : XXREAL_0.lt (METRIC_1.dist M (FUNCT_1.apply f y) (FUNCT_1.apply f x)) r := by
      rw [hsym_fyfx]
      exact lt_of_le_of_lt_real hdfxfyR hdxyR hrR
        (le_trans_real hdfxfyR (XREAL_0.mul_isReal hLR hdxyR) hdxyR hlip_xy hLxy_le_xy) hdxy_lt_r
    -- dist(y, f(x)) ≤ dist(y, f(y)) + dist(f(y), f(x)) < a*L^k + r
    have hdyfx_lt : XXREAL_0.lt (METRIC_1.dist M y (FUNCT_1.apply f x)) (XCMPLX_0.add (XCMPLX_0.mul a (realPow L k)) r) := by
      have hadd := XREAL_1.th8 (METRIC_1.dist_isReal hfye hfxe) hrR hdyfyR hbkR hdfyfx_lt_r hdy_le
      rw [XCMPLX_0.add_comm (real_isComplex (METRIC_1.dist_isReal hfye hfxe)) (real_isComplex hdyfyR),
          XCMPLX_0.add_comm (real_isComplex hrR) (real_isComplex hbkR)] at hadd
      exact lt_of_le_of_lt_real (METRIC_1.dist_isReal hye hfxe)
        (XREAL_0.add_isReal hdyfyR (METRIC_1.dist_isReal hfye hfxe))
        (XREAL_0.add_isReal hbkR hrR) htri2 hadd
    -- dist(x, f(x)) ≤ dist(x, y) + dist(y, f(x)) < r + (a*L^k + r) = a*L^k + (r + r) = dist(x, f(x))
    have hsum_lt : XXREAL_0.lt (METRIC_1.dist M x (FUNCT_1.apply f x))
                     (XCMPLX_0.add r (XCMPLX_0.add (XCMPLX_0.mul a (realPow L k)) r)) :=
      lt_of_le_of_lt_real hdxR (XREAL_0.add_isReal hdxyR (METRIC_1.dist_isReal hye hfxe))
        (XREAL_0.add_isReal hrR (XREAL_0.add_isReal hbkR hrR)) htri1
        (XREAL_1.th8 hdxyR hrR (METRIC_1.dist_isReal hye hfxe) (XREAL_0.add_isReal hbkR hrR) hdxy_lt_r hdyfx_lt.1)
    have hr_add_r : XCMPLX_0.add r r = diff := by
      have h2ne : (XCMPLX_1.two : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := fun h => zero_lt_two.2 h.symm
      have h1 := XCMPLX_1.th11 (real_isComplex hrR)
      rw [← h1, XCMPLX_0.mul_comm (real_isComplex two_isReal) (real_isComplex hrR)]
      exact XCMPLX_1.th87 (real_isComplex hdiffR) (real_isComplex two_isReal) h2ne
    have htot_eq : XCMPLX_0.add r (XCMPLX_0.add (XCMPLX_0.mul a (realPow L k)) r) =
                   METRIC_1.dist M x (FUNCT_1.apply f x) := by
      rw [XCMPLX_0.add_comm (real_isComplex hbkR) (real_isComplex hrR),
          XCMPLX_1.th1 (real_isComplex hrR) (real_isComplex hrR) (real_isComplex hbkR),
          hr_add_r,
          XCMPLX_1.th27 (real_isComplex hdxR) (real_isComplex hbkR)]
    rw [htot_eq] at hsum_lt
    exact hsum_lt.2 rfl
  -- Form the family F = { B k | k : Nat } as a subset of bool(M.carrier)
  let F : TarskiSet.{u} := AXIOMS.sep (ZFMISC_1.bool M.carrier) (fun Y => ∃ k : Nat, Y = B k)
  have hF_fam : SETFAM_1.isSubsetFamily F M.carrier := fun Y hY => ((AXIOMS.sep_iff _ _ Y).mp hY).1
  have hBk_mem_F : ∀ k : Nat, B k ∈ F := fun k =>
    (AXIOMS.sep_iff _ _ (B k)).mpr ⟨(ZFMISC_1.def1 M.carrier (B k)).mpr (hB_sub k), k, rfl⟩
  have hF_ne : F ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    (XBOOLE_0.empty_iff (B 0)).mp (h0 ▸ hBk_mem_F 0)
  -- F is centered because any finite nonempty G ⊆ F has a maximum index m, and B m ⊆ meet G
  have hF_centered : FINSET_1.isCentered F := by
    refine ⟨hF_ne, ?_⟩
    intro G hGne hGF hGfin
    have hmax : ∀ H, FINSET_1.isFinite H → H ⊆ F → H ≠ (∅ : TarskiSet.{u}) →
        ∃ m : Nat, ∀ Y, Y ∈ H → B m ⊆ Y := by
      intro H hHfin
      refine FINSET_1.sch_Finite (fun H => H ⊆ F → H ≠ (∅ : TarskiSet.{u}) → ∃ m : Nat, ∀ Y, Y ∈ H → B m ⊆ Y)
        hHfin (fun _ h0 => False.elim (h0 rfl)) ?_
      intro Y X _ _ ih hXYF _
      have hYF : Y ∈ F := hXYF Y ((XBOOLE_0.def3 _ _ Y).mpr (Or.inr ((TARSKI.def1 Y Y).mpr rfl)))
      rcases ((AXIOMS.sep_iff _ _ Y).mp hYF).2 with ⟨k, rfl⟩
      by_cases hX0 : X = (∅ : TarskiSet.{u})
      · refine ⟨k, fun Z hZ => ?_⟩
        rcases (XBOOLE_0.def3 _ _ Z).mp hZ with hZX | hZY
        · rw [hX0] at hZX; exact False.elim ((XBOOLE_0.empty_iff Z).mp hZX)
        · rw [(TARSKI.def1 (B k) Z).mp hZY]
      · have hXF : X ⊆ F := fun Z hZ => hXYF Z ((XBOOLE_0.def3 _ _ Z).mpr (Or.inl hZ))
        rcases ih hXF hX0 with ⟨m, hm⟩
        refine ⟨Nat.max m k, fun Z hZ => ?_⟩
        rcases (XBOOLE_0.def3 _ _ Z).mp hZ with hZX | hZY
        · exact fun z hz => hm Z hZX z (hB_anti (Nat.le_max_left m k) z hz)
        · rw [(TARSKI.def1 (B k) Z).mp hZY]
          exact hB_anti (Nat.le_max_right m k)
    rcases hmax G hGfin hGF hGne with ⟨m, hm⟩
    intro hmeet0
    have hmem : fnIter f x0 m ∈ SETFAM_1.meet G :=
      (SETFAM_1.def1 hGne).mpr (fun Y hY => hm Y hY (fnIter f x0 m) (hB_nonempty m))
    rw [hmeet0] at hmem
    exact (XBOOLE_0.empty_iff _).mp hmem
  have hF_closed : TOPS_2.isClosedFamily (PCOMPS_1.TopSpaceMetr M) F := by
    intro Y hY
    rcases ((AXIOMS.sep_iff _ _ Y).mp hY).2 with ⟨k, rfl⟩
    exact hB_closed k
  -- Apply compactness (COMPTS_1.th4)
  have hmeet_ne : SETFAM_1.meet F ≠ (∅ : TarskiSet.{u}) :=
    (COMPTS_1.th4 (PCOMPS_1.TopSpaceMetr_nonempty hMne) (PCOMPS_1.th33 M)).mp hcomp F hF_fam hF_centered hF_closed
  rcases XBOOLE_0.th7 hmeet_ne with ⟨c, hc_meet⟩
  have hc_in_B : ∀ k : Nat, c ∈ B k := fun k =>
    (SETFAM_1.def1 hF_ne).mp hc_meet (B k) (hBk_mem_F k)
  have hcM : c ∈ M.carrier := hB_sub 0 c (hc_in_B 0)
  have hce : STRUCT_0.isElement c M.toOneSorted := SUBSET_1.isElement_of hcM
  have hfce : STRUCT_0.isElement (FUNCT_1.apply f c) M.toOneSorted :=
    SUBSET_1.isElement_of (fn_apply_mem hMne hffn hcM)
  -- Show dist(c, f(c)) = 0, hence f(c) = c
  have hdc_eq0 : METRIC_1.dist M c (FUNCT_1.apply f c) = (∅ : TarskiSet.{u}) := by
    apply Classical.byContradiction; intro hne0
    have hdc_ge0 : XXREAL_0.le (∅ : TarskiSet.{u}) (METRIC_1.dist M c (FUNCT_1.apply f c)) :=
      METRIC_1.th5 hM.2.2.1 hM.2.2.2 hM.1 hce hfce
    have hdc_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) (METRIC_1.dist M c (FUNCT_1.apply f c)) :=
      ⟨hdc_ge0, fun h => hne0 h.symm⟩
    rcases realPow_lt_any hLR hLpos hLlt1 haR ha0 (METRIC_1.dist_isReal hce hfce) hdc_pos with ⟨k, hk⟩
    have hle : XXREAL_0.le (METRIC_1.dist M c (FUNCT_1.apply f c)) (XCMPLX_0.mul a (realPow L k)) :=
      ((AXIOMS.sep_iff _ _ c).mp (hc_in_B k)).2
    exact (real_not_le_iff_lt (METRIC_1.dist_isReal hce hfce) (XREAL_0.mul_isReal haR (realPow_isReal hLR k))).mpr hk hle
  have hfc_eq_c : FUNCT_1.apply f c = c := (hM.2.1 c (FUNCT_1.apply f c) hce hfce hdc_eq0).symm
  -- Uniqueness of fixed point
  refine ⟨c, hce, hfc_eq_c, ?_⟩
  intro x hxe hfx
  apply Classical.byContradiction; intro hxc
  have hdx_ne0 : METRIC_1.dist M x c ≠ (∅ : TarskiSet.{u}) :=
    fun hd0 => hxc (hM.2.1 x c hxe hce hd0)
  have hdx_ge0 : XXREAL_0.le (∅ : TarskiSet.{u}) (METRIC_1.dist M x c) :=
    METRIC_1.th5 hM.2.2.1 hM.2.2.2 hM.1 hxe hce
  have hdx_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) (METRIC_1.dist M x c) :=
    ⟨hdx_ge0, fun h => hdx_ne0 h.symm⟩
  have hlip := hLip x c hxe hce
  rw [hfx, hfc_eq_c] at hlip
  have hlt := XREAL_1.th68 hLR one_isReal (METRIC_1.dist_isReal hxe hce) hdx_pos hLlt1
  rw [one_mul_real (METRIC_1.dist_isReal hxe hce)] at hlt
  exact (real_not_le_iff_lt (METRIC_1.dist_isReal hxe hce) (XREAL_0.mul_isReal hLR (METRIC_1.dist_isReal hxe hce))).mpr hlt hlip

end ALI2

end
