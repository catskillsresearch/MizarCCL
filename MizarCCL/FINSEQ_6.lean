module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ENUMSET1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.GRFUNC_1
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.XBOOLEAN
public import MizarCCL.NAT_1
public import MizarCCL.NAT_D
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3
public import MizarCCL.FINSEQ_4
public import MizarCCL.FINSEQ_5
public import MizarCCL.RFINSEQ

/-!
# MML Article `FINSEQ_6` (index 123)

Translation of MML article `FINSEQ_6` ("Circular Finite Sequences", by Robert Milewski).

Contents:
- Definitions: `isCircular` (`Def1`), `Rotate` (`Def2`), `mid` (`Def3`),
  and redefinition `mid_isFinSequenceOf`;
- Cluster registrations for `<*x,y,z*>` non-trivial, `Rev f` non-empty, `f1 | Seg i` FinSequence-like,
  `Rotate(f, p)` non-empty and circular, and existence of circular 1-element and non-trivial FinSequences;
- Theorems `th1`–`th126` (0 canceled).
-/

@[expose] public section

namespace FINSEQ_6

attribute [local instance] Classical.propDecidable

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:70 " ^ᶠ " => FINSEQ_1.concat

-- ============================================================================
-- Internal arithmetic and sequence helpers
-- ============================================================================

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  (XREAL_0.def1 n).mpr (NUMBERS.NAT_sub_REAL _ hn)

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XCMPLX_0.isComplex n :=
  XREAL_0.real_isComplex (nat_isReal hn)

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XXREAL_0.isExtReal n :=
  XREAL_0.real_isExtReal (nat_isReal hn)

private theorem zero_nat : ORDINAL1.isNatural (∅ : TarskiSet.{u}) := ORDINAL1.empty_isNatural

private theorem num1_eq_one : (CARD_1.num1 : TarskiSet.{u}) = FUNCT_3.one := by
  unfold CARD_1.num1 CARD_1.num0 ORDINAL1.succ FUNCT_3.one
  exact TARSKI.extensionality fun z => by
    rw [XBOOLE_0.def3, TARSKI.def1]
    exact ⟨fun h => h.elim (fun h0 => ((XBOOLE_0.empty_iff z).mp h0).elim) id, Or.inr⟩

private theorem one_nat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) :=
  num1_eq_one ▸ ORDINAL1.succ_isNatural zero_nat

private theorem two_nat : ORDINAL1.isNatural (CARD_1.num2 : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural zero_nat)

private theorem three_nat : ORDINAL1.isNatural (CARD_1.num3 : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural two_nat

private theorem one_add_one : (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one = CARD_1.num2 := by
  rw [← NAT_1.th38 one_nat, ← num1_eq_one]; rfl

private theorem two_add_one : (CARD_1.num2 : TarskiSet.{u}) +ᶜ FUNCT_3.one = CARD_1.num3 :=
  (NAT_1.th38 two_nat).symm

private theorem add_le_add_left_nat {c a b : TarskiSet.{u}}
    (hc : ORDINAL1.isNatural c) (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (hab : a ≤ᵉ b) : (c +ᶜ a) ≤ᵉ (c +ᶜ b) := by
  rw [XCMPLX_0.add_comm (nat_isComplex hc) (nat_isComplex ha),
      XCMPLX_0.add_comm (nat_isComplex hc) (nat_isComplex hb)]
  exact (XREAL_1.th6 (nat_isReal ha) (nat_isReal hb) (nat_isReal hc)).mp hab

private theorem add_le_add_left_iff_nat {c a b : TarskiSet.{u}}
    (hc : ORDINAL1.isNatural c) (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    (c +ᶜ a) ≤ᵉ (c +ᶜ b) ↔ a ≤ᵉ b := by
  rw [XCMPLX_0.add_comm (nat_isComplex hc) (nat_isComplex ha),
      XCMPLX_0.add_comm (nat_isComplex hc) (nat_isComplex hb)]
  exact (XREAL_1.th6 (nat_isReal ha) (nat_isReal hb) (nat_isReal hc)).symm

private theorem add_lt_add_left_iff_nat {c a b : TarskiSet.{u}}
    (hc : ORDINAL1.isNatural c) (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    (c +ᶜ a) <ᵉ (c +ᶜ b) ↔ a <ᵉ b :=
  ⟨fun h => ⟨(add_le_add_left_iff_nat hc ha hb).mp h.1, fun heq => h.2 (heq ▸ rfl)⟩,
   fun h => ⟨add_le_add_left_nat hc ha hb h.1, fun heq => h.2 (XCMPLX_1.th2 (nat_isComplex ha) (nat_isComplex hb) (nat_isComplex hc)
     (by rw [XCMPLX_0.add_comm (nat_isComplex ha) (nat_isComplex hc), XCMPLX_0.add_comm (nat_isComplex hb) (nat_isComplex hc)]; exact heq))⟩⟩

private theorem one_lt_two : (FUNCT_3.one : TarskiSet.{u}) <ᵉ CARD_1.num2 := by
  rw [← one_add_one]
  exact XREAL_1.th29 (nat_isReal one_nat) (nat_isReal one_nat) ⟨NAT_1.th2 one_nat, XBOOLEAN.FALSE_ne_TRUE⟩

private theorem two_lt_three : (CARD_1.num2 : TarskiSet.{u}) <ᵉ CARD_1.num3 := by
  rw [← two_add_one]
  exact XREAL_1.th29 (nat_isReal one_nat) (nat_isReal two_nat) ⟨NAT_1.th2 one_nat, XBOOLEAN.FALSE_ne_TRUE⟩

private theorem one_lt_three : (FUNCT_3.one : TarskiSet.{u}) <ᵉ CARD_1.num3 :=
  ⟨XXREAL_0.th2 (nat_isExtReal one_nat) (nat_isExtReal two_nat) (nat_isExtReal three_nat) one_lt_two.1 two_lt_three.1,
   fun heq => one_lt_two.2 (XXREAL_0.th1 (nat_isExtReal one_nat) (nat_isExtReal two_nat)
     one_lt_two.1 (heq ▸ two_lt_three.1))⟩

private theorem lt_of_add_one_le {k n : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n)
    (hle : k +ᶜ FUNCT_3.one ≤ᵉ n) : k <ᵉ n := by
  have hklt : k <ᵉ (k +ᶜ FUNCT_3.one) :=
    XREAL_1.th29 (nat_isReal one_nat) (nat_isReal hk) ⟨NAT_1.th2 one_nat, XBOOLEAN.FALSE_ne_TRUE⟩
  exact ⟨XXREAL_0.th2 (nat_isExtReal hk) (nat_isExtReal (NAT_1.add_isNatural hk one_nat))
    (nat_isExtReal hn) hklt.1 hle,
    fun heq => hklt.2 (XXREAL_0.th1 (nat_isExtReal hk) (nat_isExtReal (NAT_1.add_isNatural hk one_nat))
      hklt.1 (by rw [← heq] at hle; exact hle))⟩

private theorem add_one_le_of_lt {k n : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n)
    (hlt : k <ᵉ n) : k +ᶜ FUNCT_3.one ≤ᵉ n :=
  Classical.byContradiction fun h => by
    have hlt' : n <ᵉ (k +ᶜ FUNCT_3.one) :=
      ⟨(XXREAL_0.le_connected (nat_isExtReal (NAT_1.add_isNatural hk one_nat)) (nat_isExtReal hn)).resolve_left h,
       fun heq => h (heq ▸ XXREAL_0.le_refl (nat_isExtReal hn))⟩
    exact hlt.2 (XXREAL_0.th1 (nat_isExtReal hk) (nat_isExtReal hn) hlt.1 ((NAT_1.th13 hn hk).mp hlt'))

private theorem nat_pos_of_ne_zero {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (h0 : n ≠ ∅) :
    FUNCT_3.one ≤ᵉ n :=
  Classical.byContradiction fun h =>
    h0 (NAT_1.th14 hn ⟨(XXREAL_0.le_connected (nat_isExtReal hn) (nat_isExtReal one_nat)).resolve_right h,
      fun heq => h (heq ▸ XXREAL_0.le_refl (nat_isExtReal hn))⟩)

private theorem sub_nat_of_le {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hle : b ≤ᵉ a) :
    ORDINAL1.isNatural (a -ᶜ b) :=
  NAT_1.th21 hb ha hle

private theorem le_trans_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (hab : a ≤ᵉ b) (hbc : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (nat_isExtReal ha) (nat_isExtReal hb) (nat_isExtReal hc) hab hbc

private theorem le_antisymm_nat {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (hab : a ≤ᵉ b) (hba : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (nat_isExtReal ha) (nat_isExtReal hb) hab hba

private theorem le_refl_nat {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) : a ≤ᵉ a :=
  XXREAL_0.le_refl (nat_isExtReal ha)

private theorem mem_dom_iff {f i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    i ∈ RELAT_1.dom f ↔ ORDINAL1.isNatural i ∧ FUNCT_3.one ≤ᵉ i ∧ i ≤ᵉ FINSEQ_1.len f := by
  rw [← FINSEQ_1.def3 hf]
  exact FINSEQ_1.def1 (FINSEQ_1.len f) i

private theorem finseq_ext {f g : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hg : FINSEQ_1.isFinSequence g)
    (hlen : FINSEQ_1.len f = FINSEQ_1.len g)
    (hval : ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i ≤ᵉ FINSEQ_1.len f →
      FUNCT_1.apply f i = FUNCT_1.apply g i) : f = g := by
  have hdom : RELAT_1.dom f = RELAT_1.dom g := by
    rw [← FINSEQ_1.def3 hf, ← FINSEQ_1.def3 hg, hlen]
  refine FUNCT_1.th2 hf.1 hg.1 hdom fun i hi => ?_
  obtain ⟨hiN, h1, hle⟩ := (mem_dom_iff hf).mp hi
  exact hval i hiN h1 hle

private theorem cut_isFinSequence {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hi : ORDINAL1.isNatural i) :
    FINSEQ_1.isFinSequence (FINSEQ_1.cut f i) :=
  FINSEQ_1.th15 hf hi

private theorem cut_len {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hi : ORDINAL1.isNatural i) (hle : i ≤ᵉ FINSEQ_1.len f) :
    FINSEQ_1.len (FINSEQ_1.cut f i) = i :=
  FINSEQ_1.th59 hf hi hle

private theorem single_spec (x : TarskiSet.{u}) :
    FINSEQ_1.len (FINSEQ_1.singletonSeq x) = FUNCT_3.one ∧
    FUNCT_1.apply (FINSEQ_1.singletonSeq x) FUNCT_3.one = x :=
  (FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl

private theorem pair_spec (x y : TarskiSet.{u}) :
    FINSEQ_1.len (FINSEQ_1.pairSeq x y) = CARD_1.num2 ∧
    FUNCT_1.apply (FINSEQ_1.pairSeq x y) FUNCT_3.one = x ∧
    FUNCT_1.apply (FINSEQ_1.pairSeq x y) CARD_1.num2 = y :=
  (FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x y)).mp rfl

private theorem triple_spec (x y z : TarskiSet.{u}) :
    FINSEQ_1.len (FINSEQ_1.tripleSeq x y z) = CARD_1.num3 ∧
    FUNCT_1.apply (FINSEQ_1.tripleSeq x y z) FUNCT_3.one = x ∧
    FUNCT_1.apply (FINSEQ_1.tripleSeq x y z) CARD_1.num2 = y ∧
    FUNCT_1.apply (FINSEQ_1.tripleSeq x y z) CARD_1.num3 = z :=
  (FINSEQ_1.th45 (FINSEQ_1.tripleSeq_isFinSequence x y z)).mp rfl

private theorem zero_add_nat {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) :
    (∅ : TarskiSet.{u}) +ᶜ a = a := by
  have h14 : a -ᶜ a = (∅ : TarskiSet.{u}) := XCMPLX_1.th14 (nat_isComplex ha)
  rw [← h14]
  exact (XCMPLX_1.th27 (nat_isComplex ha) (nat_isComplex ha)).symm

private theorem add_sub_add_left {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c) :
    (a +ᶜ b) -ᶜ (a +ᶜ c) = b -ᶜ c := by
  have haC := nat_isComplex ha; have hbC := nat_isComplex hb; have hcC := nat_isComplex hc
  rw [XCMPLX_1.th36 (XCMPLX_0.add_isComplex haC hbC) haC hcC,
      XCMPLX_0.add_comm haC hbC, ← XCMPLX_1.th26 hbC haC]

private theorem add_sub_assoc_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c) :
    (a +ᶜ b) -ᶜ c = a +ᶜ (b -ᶜ c) := by
  have haC := nat_isComplex ha; have hbC := nat_isComplex hb; have hcC := nat_isComplex hc
  rw [XCMPLX_0.add_comm haC hbC, XCMPLX_1.th29 hbC haC hcC,
      XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex hbC hcC) haC]

private theorem cut_apply {f i k : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hk : k ∈ RELAT_1.dom (FINSEQ_1.cut f i)) :
    FUNCT_1.apply (FINSEQ_1.cut f i) k = FUNCT_1.apply f k := by
  unfold FINSEQ_1.cut at hk ⊢
  exact FUNCT_1.th47 hf.1.2 hk

private theorem apply_at_eq (f i : TarskiSet.{u}) :
    PARTFUN1.apply_at f i = FUNCT_1.apply f i := rfl

-- ============================================================================
-- Preliminaries & Registrations
-- ============================================================================

/-- Registration: `<*x, y, z*>` is non-trivial. -/
theorem tripleSeq_nonTrivial (x y z : TarskiSet.{u}) :
    ¬ ZFMISC_1.isTrivial (FINSEQ_1.tripleSeq x y z) := by
  intro htr
  have h3 := triple_spec x y z
  have h1_in : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.tripleSeq x y z) :=
    (mem_dom_iff (FINSEQ_1.tripleSeq_isFinSequence x y z)).mpr
      ⟨one_nat, le_refl_nat one_nat, h3.1.symm ▸ one_lt_three.1⟩
  have h2_in : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq x y z) :=
    (mem_dom_iff (FINSEQ_1.tripleSeq_isFinSequence x y z)).mpr
      ⟨two_nat, one_lt_two.1, h3.1.symm ▸ two_lt_three.1⟩
  have hp1 : TARSKI.pair FUNCT_3.one x ∈ FINSEQ_1.tripleSeq x y z :=
    (FUNCT_1.th1 (FINSEQ_1.tripleSeq_isFinSequence x y z).1.2).mpr ⟨h1_in, h3.2.1.symm⟩
  have hp2 : TARSKI.pair CARD_1.num2 y ∈ FINSEQ_1.tripleSeq x y z :=
    (FUNCT_1.th1 (FINSEQ_1.tripleSeq_isFinSequence x y z).1.2).mpr ⟨h2_in, h3.2.2.1.symm⟩
  have heq := htr _ _ hp1 hp2
  exact one_lt_two.2 (XTUPLE_0.th1 heq).1

/-- Registration: `Rev f` is non-empty for non-empty FinSequence `f`. -/
theorem Rev_nonEmpty {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hne : f ≠ ∅) :
    FINSEQ_5.Rev f ≠ ∅ := by
  intro h0
  have hdom : RELAT_1.dom f = ∅ := by
    rw [(FINSEQ_5.th57 hf).1, h0]; exact RELAT_1.th38.1
  exact hne (TARSKI.extensionality fun z => ⟨fun hz => by
    obtain ⟨a, b, rfl⟩ := hf.1.1 z hz
    exact ((XBOOLE_0.empty_iff a).mp (hdom ▸ ((FUNCT_1.th1 hf.1.2).mp hz).1)).elim,
    fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩)

/-- Registration: `f1 | Seg i` is a FinSequence. -/
theorem restrict_Seg_isFinSequence {f1 i : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hi : ORDINAL1.isNatural i) :
    FINSEQ_1.isFinSequence (FINSEQ_1.cut f1 i) :=
  FINSEQ_1.th15 hf1 hi

-- ============================================================================
-- Section 1: Sgm, indexOf, prefixBefore, suffixAfter, concat, cut, Rev (th1–th39)
-- ============================================================================

/-- `FINSEQ_6:1`: for `X ⊆ Seg i` with `1 ∈ X`, `(Sgm X).1 = 1`. -/
theorem th1 {X i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hX : X ⊆ FINSEQ_1.Seg i) (h1 : FUNCT_3.one ∈ X) :
    FUNCT_1.apply (FINSEQ_1.Sgm X) FUNCT_3.one = FUNCT_3.one := by
  have hSgm := FINSEQ_1.def13 ⟨i, hi, hX⟩
  have hSgm_seq := hSgm.1.1
  have hrng := hSgm.2.1
  have hmono := hSgm.2.2
  obtain ⟨k, hk_dom, hk_eq⟩ := (FUNCT_1.def3 hSgm_seq.1.2).mp (hrng.symm ▸ h1)
  obtain ⟨hkN, h1k, hkle⟩ := (mem_dom_iff hSgm_seq).mp hk_dom
  by_cases hk1 : k = FUNCT_3.one
  · rw [hk1] at hk_eq; exact hk_eq.symm
  · have h1_dom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.Sgm X) :=
      (mem_dom_iff hSgm_seq).mpr ⟨one_nat, le_refl_nat one_nat, le_trans_nat one_nat hkN (FINSEQ_1.len_isNatural hSgm_seq) h1k hkle⟩
    have hv1_rng : FUNCT_1.apply (FINSEQ_1.Sgm X) FUNCT_3.one ∈ RELAT_1.rng (FINSEQ_1.Sgm X) :=
      (FUNCT_1.def3 hSgm_seq.1.2).mpr ⟨FUNCT_3.one, h1_dom, rfl⟩
    have hv1_in_X : FUNCT_1.apply (FINSEQ_1.Sgm X) FUNCT_3.one ∈ X := by rw [hrng] at hv1_rng; exact hv1_rng
    obtain ⟨hv1N, h1_le_v1, _⟩ := (FINSEQ_1.def1 i _).mp (hX _ hv1_in_X)
    have hlt := hmono FUNCT_3.one k _ _ one_nat hkN hv1N one_nat (le_refl_nat one_nat) ⟨h1k, fun h => hk1 h.symm⟩ hkle rfl hk_eq
    exact (hlt.2 (le_antisymm_nat hv1N one_nat hlt.1 h1_le_v1)).elim

/-- `FINSEQ_6:2`: if `k ∈ dom f` and `f.i ≠ f.k` for all `1 ≤ i < k`, then `(f.k)..f = k`. -/
theorem th2 {f k : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hk : k ∈ RELAT_1.dom f)
    (hmin : ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i <ᵉ k →
      FUNCT_1.apply f i ≠ FUNCT_1.apply f k) :
    FINSEQ_4.indexOf (FUNCT_1.apply f k) f = k := by
  have hfk_rng : FUNCT_1.apply f k ∈ RELAT_1.rng f :=
    (FUNCT_1.def3 hf.1.2).mpr ⟨k, hk, rfl⟩
  have hidx_dom := FINSEQ_4.th20 hf hfk_rng
  obtain ⟨hidxN, h1_idx, _⟩ := (mem_dom_iff hf).mp hidx_dom
  obtain ⟨hkN, _, _⟩ := (mem_dom_iff hf).mp hk
  rcases XXREAL_0.le_connected (nat_isExtReal hidxN) (nat_isExtReal hkN) with hle | hge
  · by_cases heq : FINSEQ_4.indexOf (FUNCT_1.apply f k) f = k
    · exact heq
    · exact (hmin _ hidxN h1_idx ⟨hle, heq⟩ (FINSEQ_4.th19 hf hfk_rng)).elim
  · by_cases heq : k = FINSEQ_4.indexOf (FUNCT_1.apply f k) f
    · exact heq.symm
    · exact (FINSEQ_4.th24 hf hkN hk ⟨hge, heq⟩ rfl).elim

/-- `FINSEQ_6:3`: `<*p1, p2*> | Seg 1 = <*p1*>`. -/
theorem th3 (p1 p2 : TarskiSet.{u}) :
    FINSEQ_1.cut (FINSEQ_1.pairSeq p1 p2) FUNCT_3.one = FINSEQ_1.singletonSeq p1 := by
  have hp := FINSEQ_1.pairSeq_isFinSequence p1 p2
  have hs := FINSEQ_1.singletonSeq_isFinSequence p1
  have hlenp := (pair_spec p1 p2).1
  have hlens := ((FINSEQ_1.th40 hs).mp rfl).1
  refine finseq_ext (cut_isFinSequence hp one_nat) hs
    ((cut_len hp one_nat (hlenp.symm ▸ one_lt_two.1)).trans hlens.symm) fun i hiN h1 hle => ?_
  rw [cut_len hp one_nat (hlenp.symm ▸ one_lt_two.1)] at hle
  have hi1 : i = FUNCT_3.one := le_antisymm_nat hiN one_nat hle h1
  subst hi1
  have h1_dom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.cut (FINSEQ_1.pairSeq p1 p2) FUNCT_3.one) :=
    (mem_dom_iff (cut_isFinSequence hp one_nat)).mpr
      ⟨one_nat, le_refl_nat one_nat, (cut_len hp one_nat (hlenp.symm ▸ one_lt_two.1)).symm ▸ le_refl_nat one_nat⟩
  rw [cut_apply hp h1_dom, (pair_spec p1 p2).2.1, ((FINSEQ_1.th40 hs).mp rfl).2]

/-- `FINSEQ_6:4`: `<*p1, p2, p3*> | Seg 1 = <*p1*>`. -/
theorem th4 (p1 p2 p3 : TarskiSet.{u}) :
    FINSEQ_1.cut (FINSEQ_1.tripleSeq p1 p2 p3) FUNCT_3.one = FINSEQ_1.singletonSeq p1 := by
  have ht := FINSEQ_1.tripleSeq_isFinSequence p1 p2 p3
  have hs := FINSEQ_1.singletonSeq_isFinSequence p1
  have hlent := (triple_spec p1 p2 p3).1
  have hlens := ((FINSEQ_1.th40 hs).mp rfl).1
  refine finseq_ext (cut_isFinSequence ht one_nat) hs
    ((cut_len ht one_nat (hlent.symm ▸ one_lt_three.1)).trans hlens.symm) fun i hiN h1 hle => ?_
  rw [cut_len ht one_nat (hlent.symm ▸ one_lt_three.1)] at hle
  have hi1 : i = FUNCT_3.one := le_antisymm_nat hiN one_nat hle h1
  subst hi1
  have h1_dom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.cut (FINSEQ_1.tripleSeq p1 p2 p3) FUNCT_3.one) :=
    (mem_dom_iff (cut_isFinSequence ht one_nat)).mpr
      ⟨one_nat, le_refl_nat one_nat, (cut_len ht one_nat (hlent.symm ▸ one_lt_three.1)).symm ▸ le_refl_nat one_nat⟩
  rw [cut_apply ht h1_dom, (triple_spec p1 p2 p3).2.1, ((FINSEQ_1.th40 hs).mp rfl).2]

/-- `FINSEQ_6:5`: `<*p1, p2, p3*> | Seg 2 = <*p1, p2*>`. -/
theorem th5 (p1 p2 p3 : TarskiSet.{u}) :
    FINSEQ_1.cut (FINSEQ_1.tripleSeq p1 p2 p3) CARD_1.num2 = FINSEQ_1.pairSeq p1 p2 := by
  have ht := FINSEQ_1.tripleSeq_isFinSequence p1 p2 p3
  have hp := FINSEQ_1.pairSeq_isFinSequence p1 p2
  have hlent := (triple_spec p1 p2 p3).1
  have hlenp := (pair_spec p1 p2).1
  refine finseq_ext (cut_isFinSequence ht two_nat) hp
    ((cut_len ht two_nat (hlent.symm ▸ two_lt_three.1)).trans hlenp.symm) fun i hiN h1 hle => ?_
  rw [cut_len ht two_nat (hlent.symm ▸ two_lt_three.1)] at hle
  have hi_dom : i ∈ RELAT_1.dom (FINSEQ_1.cut (FINSEQ_1.tripleSeq p1 p2 p3) CARD_1.num2) :=
    (mem_dom_iff (cut_isFinSequence ht two_nat)).mpr
      ⟨hiN, h1, (cut_len ht two_nat (hlent.symm ▸ two_lt_three.1)).symm ▸ hle⟩
  rw [cut_apply ht hi_dom]
  by_cases hi1 : i = FUNCT_3.one
  · subst hi1; rw [(triple_spec p1 p2 p3).2.1, (pair_spec p1 p2).2.1]
  · have hi2 : i = CARD_1.num2 := by
      have hge := add_one_le_of_lt one_nat hiN ⟨h1, fun h => hi1 h.symm⟩
      rw [one_add_one] at hge
      exact le_antisymm_nat hiN two_nat hle hge
    subst hi2; rw [(triple_spec p1 p2 p3).2.2.1, (pair_spec p1 p2).2.2]

/-- `FINSEQ_6:6`: `p ∈ rng f1 → p..(f1 ^ f2) = p..f1`. -/
theorem th6 {f1 f2 p : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2)
    (hp : p ∈ RELAT_1.rng f1) :
    FINSEQ_4.indexOf p (f1 ^ᶠ f2) = FINSEQ_4.indexOf p f1 := by
  have hk_dom := FINSEQ_4.th20 hf1 hp
  have hk_dom_cat : FINSEQ_4.indexOf p f1 ∈ RELAT_1.dom (f1 ^ᶠ f2) := by
    obtain ⟨hkN, h1, hle⟩ := (mem_dom_iff hf1).mp hk_dom
    have hle' : FINSEQ_4.indexOf p f1 ≤ᵉ FINSEQ_1.len (f1 ^ᶠ f2) := by
      rw [FINSEQ_1.th22 hf1 hf2]
      exact le_trans_nat hkN (FINSEQ_1.len_isNatural hf1)
        (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hf1) (FINSEQ_1.len_isNatural hf2)) hle
        (NAT_1.th11 (FINSEQ_1.len_isNatural hf1) (FINSEQ_1.len_isNatural hf2))
    exact (mem_dom_iff (FINSEQ_1.concat_isFinSequence hf1 hf2)).mpr ⟨hkN, h1, hle'⟩
  have hval : FUNCT_1.apply (f1 ^ᶠ f2) (FINSEQ_4.indexOf p f1) = p := by
    rw [(FINSEQ_1.def7 hf1 hf2).2.1 _ hk_dom, FINSEQ_4.th19 hf1 hp]
  have h := th2 (FINSEQ_1.concat_isFinSequence hf1 hf2) hk_dom_cat fun i hiN h1 hlt => by
    have hi_dom1 : i ∈ RELAT_1.dom f1 := (mem_dom_iff hf1).mpr
      ⟨hiN, h1, le_trans_nat hiN (FINSEQ_4.def4_isNatural hf1) (FINSEQ_1.len_isNatural hf1)
        hlt.1 ((mem_dom_iff hf1).mp hk_dom).2.2⟩
    rw [(FINSEQ_1.def7 hf1 hf2).2.1 _ hi_dom1, hval]
    exact FINSEQ_4.th24 hf1 hiN hi_dom1 hlt
  rw [hval] at h; exact h


/-- `FINSEQ_6:7`: `p ∈ rng f2 \ rng f1 → p..(f1 ^ f2) = len f1 + p..f2`. -/
theorem th7 {f1 f2 p : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2)
    (hp : p ∈ RELAT_1.rng f2 \ RELAT_1.rng f1) :
    FINSEQ_4.indexOf p (f1 ^ᶠ f2) = FINSEQ_1.len f1 +ᶜ FINSEQ_4.indexOf p f2 := by
  obtain ⟨hp2, hnp1⟩ := (XBOOLE_0.def5 _ _ _).mp hp
  have hk2_dom := FINSEQ_4.th20 hf2 hp2
  have hk2N := FINSEQ_4.def4_isNatural hf2 (x := p)
  have hlen1N := FINSEQ_1.len_isNatural hf1
  have hcat_dom : FINSEQ_1.len f1 +ᶜ FINSEQ_4.indexOf p f2 ∈ RELAT_1.dom (f1 ^ᶠ f2) :=
    FINSEQ_1.th28 hf1 hf2 hk2_dom
  have hval : FUNCT_1.apply (f1 ^ᶠ f2) (FINSEQ_1.len f1 +ᶜ FINSEQ_4.indexOf p f2) = p := by
    rw [(FINSEQ_1.def7 hf1 hf2).2.2 _ hk2_dom, FINSEQ_4.th19 hf2 hp2]
  suffices h : FINSEQ_4.indexOf (FUNCT_1.apply (f1 ^ᶠ f2) (FINSEQ_1.len f1 +ᶜ FINSEQ_4.indexOf p f2)) (f1 ^ᶠ f2) =
      FINSEQ_1.len f1 +ᶜ FINSEQ_4.indexOf p f2 by rw [hval] at h; exact h
  refine th2 (FINSEQ_1.concat_isFinSequence hf1 hf2) hcat_dom fun i hiN h1 hlt => ?_
  rw [hval]
  by_cases hle1 : i ≤ᵉ FINSEQ_1.len f1
  · have hi1 : i ∈ RELAT_1.dom f1 := (mem_dom_iff hf1).mpr ⟨hiN, h1, hle1⟩
    rw [(FINSEQ_1.def7 hf1 hf2).2.1 _ hi1]
    intro heq; exact hnp1 (heq ▸ (FUNCT_1.def3 hf1.1.2).mpr ⟨i, hi1, rfl⟩)
  · have hgt1 : FINSEQ_1.len f1 <ᵉ i :=
      ⟨(XXREAL_0.le_connected (nat_isExtReal hiN) (nat_isExtReal hlen1N)).resolve_left hle1,
       fun h => hle1 (h.symm ▸ le_refl_nat hiN)⟩
    let j := i -ᶜ FINSEQ_1.len f1
    have hjN : ORDINAL1.isNatural j := sub_nat_of_le hiN hlen1N hgt1.1
    have hj_add : FINSEQ_1.len f1 +ᶜ j = i := by
      rw [XCMPLX_0.add_comm (nat_isComplex hlen1N) (nat_isComplex hjN)]
      exact (XCMPLX_1.th27 (nat_isComplex hiN) (nat_isComplex hlen1N)).symm
    have h1j : FUNCT_3.one ≤ᵉ j := nat_pos_of_ne_zero hjN fun hj0 => by
      have hsub := hj_add
      rw [hj0, XCMPLX_0.add_comm (nat_isComplex hlen1N) (nat_isComplex zero_nat),
          zero_add_nat (hlen1N)] at hsub
      exact hgt1.2 hsub
    have hj_lt : j <ᵉ FINSEQ_4.indexOf p f2 := by
      have hlt' : FINSEQ_1.len f1 +ᶜ j <ᵉ FINSEQ_1.len f1 +ᶜ FINSEQ_4.indexOf p f2 := hj_add.symm ▸ hlt
      exact (add_lt_add_left_iff_nat hlen1N hjN hk2N).mp hlt'
    have hj_dom2 : j ∈ RELAT_1.dom f2 := (mem_dom_iff hf2).mpr
      ⟨hjN, h1j, le_trans_nat hjN hk2N (FINSEQ_1.len_isNatural hf2) hj_lt.1 ((mem_dom_iff hf2).mp hk2_dom).2.2⟩
    have hi_eq : FUNCT_1.apply (f1 ^ᶠ f2) i = FUNCT_1.apply f2 j := by
      rw [← hj_add]; exact (FINSEQ_1.def7 hf1 hf2).2.2 j hj_dom2
    rw [hi_eq]
    exact FINSEQ_4.th24 hf2 hjN hj_dom2 hj_lt

/-- `FINSEQ_6:8`: `p ∈ rng f1 → (f1 ^ f2) |-- p = (f1 |-- p) ^ f2`. -/
theorem th8 {f1 f2 p : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2)
    (hp : p ∈ RELAT_1.rng f1) :
    FINSEQ_4.suffixAfter (f1 ^ᶠ f2) p = (FINSEQ_4.suffixAfter f1 p) ^ᶠ f2 := by
  have hp_cat : p ∈ RELAT_1.rng (f1 ^ᶠ f2) := by
    rw [FINSEQ_1.th31 hf1 hf2]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hp)
  have hcat := FINSEQ_1.concat_isFinSequence hf1 hf2
  rw [FINSEQ_5.th35 hcat hp_cat, FINSEQ_5.th35 hf1 hp, th6 hf1 hf2 hp]
  have hkN := FINSEQ_4.def4_isNatural hf1 (x := p)
  have hk_le1 := (FINSEQ_4.th21 hf1 hp).2
  have hlen1N := FINSEQ_1.len_isNatural hf1
  have hlen2N := FINSEQ_1.len_isNatural hf2
  have hd1 := RFINSEQ.def1_pos hf1 hkN hk_le1
  have hdcat := RFINSEQ.def1_pos hcat hkN (by
    rw [FINSEQ_1.th22 hf1 hf2]
    exact le_trans_nat hkN hlen1N (NAT_1.add_isNatural hlen1N hlen2N) hk_le1 (NAT_1.th11 hlen1N hlen2N))
  have hlen_eq : FINSEQ_1.len (RFINSEQ.drop (f1 ^ᶠ f2) (FINSEQ_4.indexOf p f1)) =
      FINSEQ_1.len (RFINSEQ.drop f1 (FINSEQ_4.indexOf p f1) ^ᶠ f2) := by
    rw [hdcat.1, FINSEQ_1.th22 (RFINSEQ.drop_isFinSequence f1 _) hf2, hd1.1, FINSEQ_1.th22 hf1 hf2]
    exact XCMPLX_1.th29 (nat_isComplex hlen1N) (nat_isComplex hlen2N) (nat_isComplex hkN)
  refine finseq_ext (RFINSEQ.drop_isFinSequence _ _)
    (FINSEQ_1.concat_isFinSequence (RFINSEQ.drop_isFinSequence _ _) hf2) hlen_eq fun i hiN h1 hle => ?_
  have hi_dom_cat : i ∈ RELAT_1.dom (RFINSEQ.drop (f1 ^ᶠ f2) (FINSEQ_4.indexOf p f1)) :=
    (mem_dom_iff (RFINSEQ.drop_isFinSequence _ _)).mpr ⟨hiN, h1, hle⟩
  rw [hdcat.2 i hi_dom_cat]
  by_cases hi_le1 : i ≤ᵉ FINSEQ_1.len (RFINSEQ.drop f1 (FINSEQ_4.indexOf p f1))
  · have hi_dom1 : i ∈ RELAT_1.dom (RFINSEQ.drop f1 (FINSEQ_4.indexOf p f1)) :=
      (mem_dom_iff (RFINSEQ.drop_isFinSequence _ _)).mpr ⟨hiN, h1, hi_le1⟩
    rw [(FINSEQ_1.def7 (RFINSEQ.drop_isFinSequence _ _) hf2).2.1 i hi_dom1, hd1.2 i hi_dom1]
    have hki_dom : i +ᶜ FINSEQ_4.indexOf p f1 ∈ RELAT_1.dom f1 := by
      refine (mem_dom_iff hf1).mpr ⟨NAT_1.add_isNatural hiN hkN,
        le_trans_nat one_nat hiN (NAT_1.add_isNatural hiN hkN) h1 (NAT_1.th11 hiN hkN), ?_⟩
      rw [hd1.1] at hi_le1
      have hadd := add_le_add_left_nat hkN hiN (sub_nat_of_le hlen1N hkN hk_le1) hi_le1
      rw [XCMPLX_0.add_comm (nat_isComplex hkN) (nat_isComplex hiN),
          XCMPLX_0.add_comm (nat_isComplex hkN) (nat_isComplex (sub_nat_of_le hlen1N hkN hk_le1)),
          ← XCMPLX_1.th27 (nat_isComplex hlen1N) (nat_isComplex hkN)] at hadd
      exact hadd
    exact (FINSEQ_1.def7 hf1 hf2).2.1 _ hki_dom
  · have hgt1 : FINSEQ_1.len (RFINSEQ.drop f1 (FINSEQ_4.indexOf p f1)) <ᵉ i :=
      ⟨(XXREAL_0.le_connected (nat_isExtReal hiN) (nat_isExtReal (FINSEQ_1.len_isNatural (RFINSEQ.drop_isFinSequence _ _)))).resolve_left hi_le1,
       fun h => hi_le1 (h.symm ▸ le_refl_nat hiN)⟩
    let j := i -ᶜ FINSEQ_1.len (RFINSEQ.drop f1 (FINSEQ_4.indexOf p f1))
    have hd1N := FINSEQ_1.len_isNatural (RFINSEQ.drop_isFinSequence f1 (FINSEQ_4.indexOf p f1))
    have hjN : ORDINAL1.isNatural j := sub_nat_of_le hiN hd1N hgt1.1
    have hj_add : FINSEQ_1.len (RFINSEQ.drop f1 (FINSEQ_4.indexOf p f1)) +ᶜ j = i := by
      rw [XCMPLX_0.add_comm (nat_isComplex hd1N) (nat_isComplex hjN)]
      exact (XCMPLX_1.th27 (nat_isComplex hiN) (nat_isComplex hd1N)).symm
    have h1j : FUNCT_3.one ≤ᵉ j := nat_pos_of_ne_zero hjN fun hj0 => by
      have hsub := hj_add
      rw [hj0, XCMPLX_0.add_comm (nat_isComplex hd1N) (nat_isComplex zero_nat),
          zero_add_nat (hd1N)] at hsub
      exact hgt1.2 hsub
    have hj_le2 : j ≤ᵉ FINSEQ_1.len f2 := by
      rw [hlen_eq, FINSEQ_1.th22 (RFINSEQ.drop_isFinSequence _ _) hf2, ← hj_add] at hle
      exact (add_le_add_left_iff_nat hd1N hjN hlen2N).mp hle
    have hj_dom2 : j ∈ RELAT_1.dom f2 := (mem_dom_iff hf2).mpr ⟨hjN, h1j, hj_le2⟩
    have hshift : i +ᶜ FINSEQ_4.indexOf p f1 = FINSEQ_1.len f1 +ᶜ j := by
      rw [← hj_add, hd1.1]
      rw [XCMPLX_0.add_comm (nat_isComplex (sub_nat_of_le hlen1N hkN hk_le1)) (nat_isComplex hjN),
          ← XCMPLX_1.th1 (nat_isComplex hjN) (nat_isComplex (sub_nat_of_le hlen1N hkN hk_le1)) (nat_isComplex hkN),
          ← XCMPLX_1.th27 (nat_isComplex hlen1N) (nat_isComplex hkN),
          XCMPLX_0.add_comm (nat_isComplex hjN) (nat_isComplex hlen1N)]
    rw [hshift, (FINSEQ_1.def7 hf1 hf2).2.2 j hj_dom2, ← hj_add,
        (FINSEQ_1.def7 (RFINSEQ.drop_isFinSequence _ _) hf2).2.2 j hj_dom2]

/-- `FINSEQ_6:9`: `p ∈ rng f2 \ rng f1 → (f1 ^ f2) |-- p = f2 |-- p`. -/
theorem th9 {f1 f2 p : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2)
    (hp : p ∈ RELAT_1.rng f2 \ RELAT_1.rng f1) :
    FINSEQ_4.suffixAfter (f1 ^ᶠ f2) p = FINSEQ_4.suffixAfter f2 p := by
  obtain ⟨hp2, _⟩ := (XBOOLE_0.def5 _ _ _).mp hp
  have hp_cat : p ∈ RELAT_1.rng (f1 ^ᶠ f2) := by
    rw [FINSEQ_1.th31 hf1 hf2]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hp2)
  have hcat := FINSEQ_1.concat_isFinSequence hf1 hf2
  rw [FINSEQ_5.th35 hcat hp_cat, FINSEQ_5.th35 hf2 hp2, th7 hf1 hf2 hp]
  have hk2N := FINSEQ_4.def4_isNatural hf2 (x := p)
  have hk2_le := (FINSEQ_4.th21 hf2 hp2).2
  have hlen1N := FINSEQ_1.len_isNatural hf1
  have hlen2N := FINSEQ_1.len_isNatural hf2
  have hd2 := RFINSEQ.def1_pos hf2 hk2N hk2_le
  have hdcat := RFINSEQ.def1_pos hcat (NAT_1.add_isNatural hlen1N hk2N) (by
    rw [FINSEQ_1.th22 hf1 hf2]
    exact add_le_add_left_nat hlen1N hk2N hlen2N hk2_le)
  have hlen_eq : FINSEQ_1.len (RFINSEQ.drop (f1 ^ᶠ f2) (FINSEQ_1.len f1 +ᶜ FINSEQ_4.indexOf p f2)) =
      FINSEQ_1.len (RFINSEQ.drop f2 (FINSEQ_4.indexOf p f2)) := by
    rw [hdcat.1, hd2.1, FINSEQ_1.th22 hf1 hf2]
    exact add_sub_add_left hlen1N hlen2N hk2N
  refine finseq_ext (RFINSEQ.drop_isFinSequence _ _) (RFINSEQ.drop_isFinSequence _ _) hlen_eq fun i hiN h1 hle => ?_
  have hi_cat : i ∈ RELAT_1.dom (RFINSEQ.drop (f1 ^ᶠ f2) (FINSEQ_1.len f1 +ᶜ FINSEQ_4.indexOf p f2)) :=
    (mem_dom_iff (RFINSEQ.drop_isFinSequence _ _)).mpr ⟨hiN, h1, hle⟩
  have hi_2 : i ∈ RELAT_1.dom (RFINSEQ.drop f2 (FINSEQ_4.indexOf p f2)) :=
    (mem_dom_iff (RFINSEQ.drop_isFinSequence _ _)).mpr ⟨hiN, h1, hlen_eq ▸ hle⟩
  rw [hdcat.2 i hi_cat, hd2.2 i hi_2]
  have hik_dom2 : i +ᶜ FINSEQ_4.indexOf p f2 ∈ RELAT_1.dom f2 := by
    refine (mem_dom_iff hf2).mpr ⟨NAT_1.add_isNatural hiN hk2N,
      le_trans_nat one_nat hiN (NAT_1.add_isNatural hiN hk2N) h1 (NAT_1.th11 hiN hk2N), ?_⟩
    rw [hlen_eq, hd2.1] at hle
    have hadd := add_le_add_left_nat hk2N hiN (sub_nat_of_le hlen2N hk2N hk2_le) hle
    rw [XCMPLX_0.add_comm (nat_isComplex hk2N) (nat_isComplex hiN),
        XCMPLX_0.add_comm (nat_isComplex hk2N) (nat_isComplex (sub_nat_of_le hlen2N hk2N hk2_le)),
        ← XCMPLX_1.th27 (nat_isComplex hlen2N) (nat_isComplex hk2N)] at hadd
    exact hadd
  have hshift : i +ᶜ (FINSEQ_1.len f1 +ᶜ FINSEQ_4.indexOf p f2) =
      FINSEQ_1.len f1 +ᶜ (i +ᶜ FINSEQ_4.indexOf p f2) := by
    rw [XCMPLX_1.th1 (nat_isComplex hiN) (nat_isComplex hlen1N) (nat_isComplex hk2N),
        XCMPLX_0.add_comm (nat_isComplex hiN) (nat_isComplex hlen1N),
        ← XCMPLX_1.th1 (nat_isComplex hlen1N) (nat_isComplex hiN) (nat_isComplex hk2N)]
  rw [hshift]
  exact (FINSEQ_1.def7 hf1 hf2).2.2 _ hik_dom2

/-- `FINSEQ_6:10`: `f1 ⊆ f1 ^ f2`. -/
theorem th10 {f1 f2 : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2) :
    f1 ⊆ f1 ^ᶠ f2 := fun z hz => by
  obtain ⟨x, y, rfl⟩ := hf1.1.1 z hz
  obtain ⟨hx, hy⟩ := (FUNCT_1.th1 hf1.1.2).mp hz
  obtain ⟨hxN, h1, hle⟩ := (mem_dom_iff hf1).mp hx
  have hx_le : x ≤ᵉ FINSEQ_1.len (f1 ^ᶠ f2) := by
    rw [FINSEQ_1.th22 hf1 hf2]
    exact le_trans_nat hxN (FINSEQ_1.len_isNatural hf1)
      (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hf1) (FINSEQ_1.len_isNatural hf2)) hle
      (NAT_1.th11 (FINSEQ_1.len_isNatural hf1) (FINSEQ_1.len_isNatural hf2))
  have hx_cat : x ∈ RELAT_1.dom (f1 ^ᶠ f2) := (mem_dom_iff (FINSEQ_1.concat_isFinSequence hf1 hf2)).mpr ⟨hxN, h1, hx_le⟩
  exact (FUNCT_1.th1 (FINSEQ_1.concat_isFinSequence hf1 hf2).1.2).mpr
    ⟨hx_cat, hy.trans ((FINSEQ_1.def7 hf1 hf2).2.1 x hx).symm⟩

/-- `FINSEQ_6:11`: `A ⊆ dom f1 → (f1 ^ f2) | A = f1 | A`. -/
theorem th11 {f1 f2 A : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2)
    (hA : A ⊆ RELAT_1.dom f1) :
    RELAT_1.restrict (f1 ^ᶠ f2) A = RELAT_1.restrict f1 A :=
  (GRFUNC_1.th27 hf1.1 (FINSEQ_1.concat_isFinSequence hf1 hf2).1 hA (th10 hf1 hf2)).symm

/-- `FINSEQ_6:12`: `p ∈ rng f1 → (f1 ^ f2) -| p = f1 -| p`. -/
theorem th12 {f1 f2 p : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2)
    (hp : p ∈ RELAT_1.rng f1) :
    FINSEQ_4.prefixBefore (f1 ^ᶠ f2) p = FINSEQ_4.prefixBefore f1 p := by
  have hp_cat : p ∈ RELAT_1.rng (f1 ^ᶠ f2) := by
    rw [FINSEQ_1.th31 hf1 hf2]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hp)
  have hcat := FINSEQ_1.concat_isFinSequence hf1 hf2
  have hnN := (FINSEQ_4.th22 hf1 hp).1
  rw [← FINSEQ_4.th33 hp_cat (n := FINSEQ_4.indexOf p f1 -ᶜ FUNCT_3.one) (by rw [th6 hf1 hf2 hp]),
      ← FINSEQ_4.th33 hp rfl]
  refine th11 hf1 hf2 fun z hz => ?_
  obtain ⟨hzN, h1, hle⟩ := (FINSEQ_1.def1 _ z).mp hz
  refine (mem_dom_iff hf1).mpr ⟨hzN, h1, ?_⟩
  have hk_le := (FINSEQ_4.th21 hf1 hp).2
  have hn_le : FINSEQ_4.indexOf p f1 -ᶜ FUNCT_3.one ≤ᵉ FINSEQ_4.indexOf p f1 := by
    have h := NAT_1.th11 hnN one_nat
    rw [← XCMPLX_1.th27 (nat_isComplex (FINSEQ_4.def4_isNatural hf1)) (nat_isComplex one_nat)] at h
    exact h
  exact le_trans_nat hzN hnN (FINSEQ_1.len_isNatural hf1) hle
    (le_trans_nat hnN (FINSEQ_4.def4_isNatural hf1) (FINSEQ_1.len_isNatural hf1) hn_le hk_le)

/-- `FINSEQ_6:13`: `f1 ⊆ f2 → f3 ^ f1 ⊆ f3 ^ f2`. -/
theorem th13 {f1 f2 f3 : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2) (hf3 : FINSEQ_1.isFinSequence f3)
    (hsub : f1 ⊆ f2) : f3 ^ᶠ f1 ⊆ f3 ^ᶠ f2 := fun z hz => by
  have h31 := FINSEQ_1.concat_isFinSequence hf3 hf1
  have h32 := FINSEQ_1.concat_isFinSequence hf3 hf2
  obtain ⟨k, v, rfl⟩ := h31.1.1 z hz
  obtain ⟨hk, hv⟩ := (FUNCT_1.th1 h31.1.2).mp hz
  obtain ⟨hkN, h1, hle⟩ := (mem_dom_iff h31).mp hk
  by_cases hle3 : k ≤ᵉ FINSEQ_1.len f3
  · have hk3 : k ∈ RELAT_1.dom f3 := (mem_dom_iff hf3).mpr ⟨hkN, h1, hle3⟩
    have hpair3 : TARSKI.pair k v ∈ f3 := (FUNCT_1.th1 hf3.1.2).mpr ⟨hk3, hv.trans ((FINSEQ_1.def7 hf3 hf1).2.1 k hk3)⟩
    exact th10 hf3 hf2 _ hpair3
  · have hgt3 : FINSEQ_1.len f3 <ᵉ k :=
      ⟨(XXREAL_0.le_connected (nat_isExtReal hkN) (nat_isExtReal (FINSEQ_1.len_isNatural hf3))).resolve_left hle3,
       fun h => hle3 (h.symm ▸ le_refl_nat hkN)⟩
    have hl3N := FINSEQ_1.len_isNatural hf3
    let j := k -ᶜ FINSEQ_1.len f3
    have hjN : ORDINAL1.isNatural j := sub_nat_of_le hkN hl3N hgt3.1
    have hj_add : FINSEQ_1.len f3 +ᶜ j = k := by
      rw [XCMPLX_0.add_comm (nat_isComplex hl3N) (nat_isComplex hjN)]
      exact (XCMPLX_1.th27 (nat_isComplex hkN) (nat_isComplex hl3N)).symm
    have h1j : FUNCT_3.one ≤ᵉ j := nat_pos_of_ne_zero hjN fun hj0 => by
      have hsub' := hj_add
      rw [hj0, XCMPLX_0.add_comm (nat_isComplex hl3N) (nat_isComplex zero_nat),
          zero_add_nat (hl3N)] at hsub'
      exact hgt3.2 hsub'
    have hj_le1 : j ≤ᵉ FINSEQ_1.len f1 := by
      rw [FINSEQ_1.th22 hf3 hf1, ← hj_add] at hle
      exact (add_le_add_left_iff_nat hl3N hjN (FINSEQ_1.len_isNatural hf1)).mp hle
    have hj1 : j ∈ RELAT_1.dom f1 := (mem_dom_iff hf1).mpr ⟨hjN, h1j, hj_le1⟩
    have hv1 : v = FUNCT_1.apply f1 j := by
      rw [← (FINSEQ_1.def7 hf3 hf1).2.2 j hj1, hj_add]; exact hv
    have hp2 : TARSKI.pair j v ∈ f2 := hsub _ ((FUNCT_1.th1 hf1.1.2).mpr ⟨hj1, hv1⟩)
    obtain ⟨hj2, hv2⟩ := (FUNCT_1.th1 hf2.1.2).mp hp2
    have hk_dom32 : k ∈ RELAT_1.dom (f3 ^ᶠ f2) := hj_add ▸ FINSEQ_1.th28 hf3 hf2 hj2
    exact (FUNCT_1.th1 h32.1.2).mpr ⟨hk_dom32, by rw [← hj_add, (FINSEQ_1.def7 hf3 hf2).2.2 j hj2]; exact hv2⟩

/-- `FINSEQ_6:14`: `(f1 ^ f2) | Seg (len f1 + i) = f1 ^ (f2 | Seg i)`. -/
theorem th14 {f1 f2 i : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2) (hi : ORDINAL1.isNatural i) :
    FINSEQ_1.cut (f1 ^ᶠ f2) (FINSEQ_1.len f1 +ᶜ i) = f1 ^ᶠ (FINSEQ_1.cut f2 i) := by
  have hl1N := FINSEQ_1.len_isNatural hf1
  have hl2N := FINSEQ_1.len_isNatural hf2
  have hcat := FINSEQ_1.concat_isFinSequence hf1 hf2
  have hcut2 := cut_isFinSequence hf2 hi
  have hcut_cat := cut_isFinSequence hcat (NAT_1.add_isNatural hl1N hi)
  by_cases hle2 : i ≤ᵉ FINSEQ_1.len f2
  · have hlen_lhs : FINSEQ_1.len (FINSEQ_1.cut (f1 ^ᶠ f2) (FINSEQ_1.len f1 +ᶜ i)) = FINSEQ_1.len f1 +ᶜ i :=
      cut_len hcat (NAT_1.add_isNatural hl1N hi) (by
        rw [FINSEQ_1.th22 hf1 hf2]; exact add_le_add_left_nat hl1N hi hl2N hle2)
    have hlen_rhs : FINSEQ_1.len (f1 ^ᶠ (FINSEQ_1.cut f2 i)) = FINSEQ_1.len f1 +ᶜ i := by
      rw [FINSEQ_1.th22 hf1 hcut2, cut_len hf2 hi hle2]
    refine finseq_ext hcut_cat (FINSEQ_1.concat_isFinSequence hf1 hcut2) (hlen_lhs.trans hlen_rhs.symm) fun k hkN h1 hle => ?_
    have hk_dom_lhs : k ∈ RELAT_1.dom (FINSEQ_1.cut (f1 ^ᶠ f2) (FINSEQ_1.len f1 +ᶜ i)) :=
      (mem_dom_iff hcut_cat).mpr ⟨hkN, h1, hle⟩
    rw [cut_apply hcat hk_dom_lhs]
    by_cases hk1 : k ≤ᵉ FINSEQ_1.len f1
    · have hk_dom1 : k ∈ RELAT_1.dom f1 := (mem_dom_iff hf1).mpr ⟨hkN, h1, hk1⟩
      rw [(FINSEQ_1.def7 hf1 hf2).2.1 k hk_dom1, (FINSEQ_1.def7 hf1 hcut2).2.1 k hk_dom1]
    · have hgt1 : FINSEQ_1.len f1 <ᵉ k :=
        ⟨(XXREAL_0.le_connected (nat_isExtReal hkN) (nat_isExtReal hl1N)).resolve_left hk1,
         fun h => hk1 (h.symm ▸ le_refl_nat hkN)⟩
      let j := k -ᶜ FINSEQ_1.len f1
      have hjN : ORDINAL1.isNatural j := sub_nat_of_le hkN hl1N hgt1.1
      have hj_add : FINSEQ_1.len f1 +ᶜ j = k := by
        rw [XCMPLX_0.add_comm (nat_isComplex hl1N) (nat_isComplex hjN)]
        exact (XCMPLX_1.th27 (nat_isComplex hkN) (nat_isComplex hl1N)).symm
      have h1j : FUNCT_3.one ≤ᵉ j := nat_pos_of_ne_zero hjN fun hj0 => by
        have hsub' := hj_add
        rw [hj0, XCMPLX_0.add_comm (nat_isComplex hl1N) (nat_isComplex zero_nat),
            zero_add_nat (hl1N)] at hsub'
        exact hgt1.2 hsub'
      have hj_lei : j ≤ᵉ i := by
        rw [hlen_lhs, ← hj_add] at hle
        exact (add_le_add_left_iff_nat hl1N hjN hi).mp hle
      have hj_cut2 : j ∈ RELAT_1.dom (FINSEQ_1.cut f2 i) :=
        (mem_dom_iff hcut2).mpr ⟨hjN, h1j, (cut_len hf2 hi hle2).symm ▸ hj_lei⟩
      have hj_dom2 : j ∈ RELAT_1.dom f2 :=
        (mem_dom_iff hf2).mpr ⟨hjN, h1j, le_trans_nat hjN hi hl2N hj_lei hle2⟩
      rw [← hj_add, (FINSEQ_1.def7 hf1 hf2).2.2 j hj_dom2, (FINSEQ_1.def7 hf1 hcut2).2.2 j hj_cut2,
          cut_apply hf2 hj_cut2]
  · have hge2 : FINSEQ_1.len f2 ≤ᵉ i :=
      (XXREAL_0.le_connected (nat_isExtReal hi) (nat_isExtReal hl2N)).resolve_left hle2
    have hcut2_eq : FINSEQ_1.cut f2 i = f2 := FINSEQ_1.th58 hf2 hi hge2
    have hcut_cat_eq : FINSEQ_1.cut (f1 ^ᶠ f2) (FINSEQ_1.len f1 +ᶜ i) = f1 ^ᶠ f2 :=
      FINSEQ_1.th58 hcat (NAT_1.add_isNatural hl1N hi) (by
        rw [FINSEQ_1.th22 hf1 hf2]; exact add_le_add_left_nat hl1N hl2N hi hge2)
    rw [hcut2_eq, hcut_cat_eq]

/-- `FINSEQ_6:15`: `p ∈ rng f2 \ rng f1 → (f1 ^ f2) -| p = f1 ^ (f2 -| p)`. -/
theorem th15 {f1 f2 p : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2)
    (hp : p ∈ RELAT_1.rng f2 \ RELAT_1.rng f1) :
    FINSEQ_4.prefixBefore (f1 ^ᶠ f2) p = f1 ^ᶠ (FINSEQ_4.prefixBefore f2 p) := by
  obtain ⟨hp2, _⟩ := (XBOOLE_0.def5 _ _ _).mp hp
  have hp_cat : p ∈ RELAT_1.rng (f1 ^ᶠ f2) := by
    rw [FINSEQ_1.th31 hf1 hf2]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hp2)
  have hn2N := (FINSEQ_4.th22 hf2 hp2).1
  have hn_eq : FINSEQ_4.indexOf p (f1 ^ᶠ f2) -ᶜ FUNCT_3.one =
      FINSEQ_1.len f1 +ᶜ (FINSEQ_4.indexOf p f2 -ᶜ FUNCT_3.one) := by
    rw [th7 hf1 hf2 hp]
    exact add_sub_assoc_nat (FINSEQ_1.len_isNatural hf1) (FINSEQ_4.def4_isNatural hf2) one_nat
  rw [← FINSEQ_4.th33 hp_cat hn_eq.symm, ← FINSEQ_4.th33 hp2 rfl]
  exact th14 hf1 hf2 hn2N

/-- `FINSEQ_6:16`: `(f1 ^ f2) just_once_values p → p ∈ rng f1 \+\ rng f2`. -/
theorem th16 {f1 f2 p : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2)
    (hjo : FINSEQ_4.justOnceValues (f1 ^ᶠ f2) p) :
    p ∈ XBOOLE_0.symmdiff (RELAT_1.rng f1) (RELAT_1.rng f2) := by
  have hcat := FINSEQ_1.concat_isFinSequence hf1 hf2
  have hp_cat : p ∈ RELAT_1.rng (f1 ^ᶠ f2) := ((FINSEQ_4.th28 hcat).mp hjo).1
  rw [FINSEQ_1.th31 hf1 hf2, XBOOLE_0.def3] at hp_cat
  rw [XBOOLE_0.def6, XBOOLE_0.def3, XBOOLE_0.def5, XBOOLE_0.def5]
  rcases hp_cat with hp1 | hp2
  · refine Or.inl ⟨hp1, fun hp2 => ?_⟩
    obtain ⟨k1, hk1, hval1⟩ := (FUNCT_1.def3 hf1.1.2).mp hp1
    obtain ⟨k2, hk2, hval2⟩ := (FUNCT_1.def3 hf2.1.2).mp hp2
    have h1_cat : k1 ∈ RELAT_1.dom (f1 ^ᶠ f2) := by
      obtain ⟨hk1N, h1, hle⟩ := (mem_dom_iff hf1).mp hk1
      exact (mem_dom_iff hcat).mpr ⟨hk1N, h1, by
        rw [FINSEQ_1.th22 hf1 hf2]
        exact le_trans_nat hk1N (FINSEQ_1.len_isNatural hf1)
          (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hf1) (FINSEQ_1.len_isNatural hf2)) hle
          (NAT_1.th11 (FINSEQ_1.len_isNatural hf1) (FINSEQ_1.len_isNatural hf2))⟩
    have h2_cat : FINSEQ_1.len f1 +ᶜ k2 ∈ RELAT_1.dom (f1 ^ᶠ f2) := FINSEQ_1.th28 hf1 hf2 hk2
    have hv1 : FUNCT_1.apply (f1 ^ᶠ f2) k1 = p := ((FINSEQ_1.def7 hf1 hf2).2.1 k1 hk1).trans hval1.symm
    have hv2 : FUNCT_1.apply (f1 ^ᶠ f2) (FINSEQ_1.len f1 +ᶜ k2) = p := ((FINSEQ_1.def7 hf1 hf2).2.2 k2 hk2).trans hval2.symm
    have heq1 : k1 = FINSEQ_4.indexOf p (f1 ^ᶠ f2) :=
      Classical.byContradiction fun hne => FINSEQ_4.th26 hcat hjo k1 h1_cat hne hv1
    have heq2 : FINSEQ_1.len f1 +ᶜ k2 = FINSEQ_4.indexOf p (f1 ^ᶠ f2) :=
      Classical.byContradiction fun hne => FINSEQ_4.th26 hcat hjo _ h2_cat hne hv2
    have hlt : k1 <ᵉ FINSEQ_1.len f1 +ᶜ k2 := by
      obtain ⟨hk1N, _, hk1le⟩ := (mem_dom_iff hf1).mp hk1
      obtain ⟨hk2N, h1k2, _⟩ := (mem_dom_iff hf2).mp hk2
      have hk2_pos : (∅ : TarskiSet.{u}) <ᵉ k2 :=
        ⟨NAT_1.th2 hk2N, fun h0 => XBOOLEAN.TRUE_ne_FALSE (le_antisymm_nat one_nat zero_nat (by rw [← h0] at h1k2; exact h1k2) (NAT_1.th2 one_nat))⟩
      have hstrict := XREAL_1.th29 (nat_isReal hk2N) (nat_isReal (FINSEQ_1.len_isNatural hf1)) hk2_pos
      exact ⟨le_trans_nat hk1N (FINSEQ_1.len_isNatural hf1) (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hf1) hk2N) hk1le hstrict.1,
        fun heq => hstrict.2 (le_antisymm_nat (FINSEQ_1.len_isNatural hf1) (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hf1) hk2N)
          hstrict.1 (by rw [← heq]; exact hk1le))⟩
    exact hlt.2 (heq1.trans heq2.symm)
  · by_cases hp1 : p ∈ RELAT_1.rng f1
    · exfalso
      obtain ⟨k1, hk1, hval1⟩ := (FUNCT_1.def3 hf1.1.2).mp hp1
      obtain ⟨k2, hk2, hval2⟩ := (FUNCT_1.def3 hf2.1.2).mp hp2
      have h1_cat : k1 ∈ RELAT_1.dom (f1 ^ᶠ f2) := by
        obtain ⟨hk1N, h1, hle⟩ := (mem_dom_iff hf1).mp hk1
        exact (mem_dom_iff hcat).mpr ⟨hk1N, h1, by
          rw [FINSEQ_1.th22 hf1 hf2]
          exact le_trans_nat hk1N (FINSEQ_1.len_isNatural hf1)
            (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hf1) (FINSEQ_1.len_isNatural hf2)) hle
            (NAT_1.th11 (FINSEQ_1.len_isNatural hf1) (FINSEQ_1.len_isNatural hf2))⟩
      have h2_cat : FINSEQ_1.len f1 +ᶜ k2 ∈ RELAT_1.dom (f1 ^ᶠ f2) := FINSEQ_1.th28 hf1 hf2 hk2
      have heq1 : k1 = FINSEQ_4.indexOf p (f1 ^ᶠ f2) :=
        Classical.byContradiction fun hne => FINSEQ_4.th26 hcat hjo k1 h1_cat hne (((FINSEQ_1.def7 hf1 hf2).2.1 k1 hk1).trans hval1.symm)
      have heq2 : FINSEQ_1.len f1 +ᶜ k2 = FINSEQ_4.indexOf p (f1 ^ᶠ f2) :=
        Classical.byContradiction fun hne => FINSEQ_4.th26 hcat hjo _ h2_cat hne (((FINSEQ_1.def7 hf1 hf2).2.2 k2 hk2).trans hval2.symm)
      obtain ⟨hk1N, _, hk1le⟩ := (mem_dom_iff hf1).mp hk1
      obtain ⟨hk2N, h1k2, _⟩ := (mem_dom_iff hf2).mp hk2
      have hk2_pos : (∅ : TarskiSet.{u}) <ᵉ k2 :=
        ⟨NAT_1.th2 hk2N, fun h0 => XBOOLEAN.TRUE_ne_FALSE (le_antisymm_nat one_nat zero_nat (by rw [← h0] at h1k2; exact h1k2) (NAT_1.th2 one_nat))⟩
      have hstrict := XREAL_1.th29 (nat_isReal hk2N) (nat_isReal (FINSEQ_1.len_isNatural hf1)) hk2_pos
      exact hstrict.2 (le_antisymm_nat (FINSEQ_1.len_isNatural hf1) (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hf1) hk2N)
        hstrict.1 (by rw [← heq1.trans heq2.symm]; exact hk1le))
    · exact Or.inr ⟨hp2, hp1⟩

/-- `FINSEQ_6:17`: `(f1 ^ f2) just_once_values p ∧ p ∈ rng f1 → f1 just_once_values p`. -/
theorem th17 {f1 f2 p : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2)
    (hjo : FINSEQ_4.justOnceValues (f1 ^ᶠ f2) p) (hp : p ∈ RELAT_1.rng f1) :
    FINSEQ_4.justOnceValues f1 p := by
  have hcat := FINSEQ_1.concat_isFinSequence hf1 hf2
  refine FINSEQ_4.th27 hf1 hp fun k hk hne => ?_
  have hk_cat : k ∈ RELAT_1.dom (f1 ^ᶠ f2) := by
    obtain ⟨hkN, h1, hle⟩ := (mem_dom_iff hf1).mp hk
    exact (mem_dom_iff hcat).mpr ⟨hkN, h1, by
      rw [FINSEQ_1.th22 hf1 hf2]
      exact le_trans_nat hkN (FINSEQ_1.len_isNatural hf1)
        (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hf1) (FINSEQ_1.len_isNatural hf2)) hle
        (NAT_1.th11 (FINSEQ_1.len_isNatural hf1) (FINSEQ_1.len_isNatural hf2))⟩
  rw [← (FINSEQ_1.def7 hf1 hf2).2.1 k hk]
  exact FINSEQ_4.th26 hcat hjo k hk_cat (by rw [th6 hf1 hf2 hp]; exact hne)

/-- `FINSEQ_6:18`: `p .. <*p*> = 1`. -/
theorem th18 (p : TarskiSet.{u}) :
    FINSEQ_4.indexOf p (FINSEQ_1.singletonSeq p) = FUNCT_3.one := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence p
  have h1_dom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq p) :=
    (mem_dom_iff hs).mpr ⟨one_nat, le_refl_nat one_nat, ((FINSEQ_1.th40 hs).mp rfl).1.symm ▸ le_refl_nat one_nat⟩
  have h := th2 hs h1_dom fun i hiN h1 hlt => (hlt.2 (le_antisymm_nat hiN one_nat hlt.1 h1)).elim
  rw [(single_spec p).2] at h; exact h

/-- `FINSEQ_6:19`: `p1 .. <*p1, p2*> = 1`. -/
theorem th19 (p1 p2 : TarskiSet.{u}) :
    FINSEQ_4.indexOf p1 (FINSEQ_1.pairSeq p1 p2) = FUNCT_3.one := by
  have hp := FINSEQ_1.pairSeq_isFinSequence p1 p2
  have h1_dom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.pairSeq p1 p2) :=
    (mem_dom_iff hp).mpr ⟨one_nat, le_refl_nat one_nat, (pair_spec p1 p2).1.symm ▸ one_lt_two.1⟩
  have h := th2 hp h1_dom fun i hiN h1 hlt => (hlt.2 (le_antisymm_nat hiN one_nat hlt.1 h1)).elim
  rw [(pair_spec p1 p2).2.1] at h; exact h

/-- `FINSEQ_6:20`: `p1 ≠ p2 → p2 .. <*p1, p2*> = 2`. -/
theorem th20 {p1 p2 : TarskiSet.{u}} (hne : p1 ≠ p2) :
    FINSEQ_4.indexOf p2 (FINSEQ_1.pairSeq p1 p2) = CARD_1.num2 := by
  have hp := FINSEQ_1.pairSeq_isFinSequence p1 p2
  have h2_dom : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.pairSeq p1 p2) :=
    (mem_dom_iff hp).mpr ⟨two_nat, one_lt_two.1, (pair_spec p1 p2).1.symm ▸ le_refl_nat two_nat⟩
  suffices h : FINSEQ_4.indexOf (FUNCT_1.apply (FINSEQ_1.pairSeq p1 p2) CARD_1.num2) (FINSEQ_1.pairSeq p1 p2) = CARD_1.num2 by
    rw [(pair_spec p1 p2).2.2] at h; exact h
  refine th2 hp h2_dom fun i hiN h1 hlt => ?_
  have hi1 : i = FUNCT_3.one := by
    rw [← one_add_one] at hlt
    exact le_antisymm_nat hiN one_nat ((NAT_1.th13 hiN one_nat).mp hlt) h1
  subst hi1; rw [(pair_spec p1 p2).2.1, (pair_spec p1 p2).2.2]; exact hne

/-- `FINSEQ_6:21`: `p1 .. <*p1, p2, p3*> = 1`. -/
theorem th21 (p1 p2 p3 : TarskiSet.{u}) :
    FINSEQ_4.indexOf p1 (FINSEQ_1.tripleSeq p1 p2 p3) = FUNCT_3.one := by
  have ht := FINSEQ_1.tripleSeq_isFinSequence p1 p2 p3
  have h1_dom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.tripleSeq p1 p2 p3) :=
    (mem_dom_iff ht).mpr ⟨one_nat, le_refl_nat one_nat, (triple_spec p1 p2 p3).1.symm ▸ one_lt_three.1⟩
  have h := th2 ht h1_dom fun i hiN h1 hlt => (hlt.2 (le_antisymm_nat hiN one_nat hlt.1 h1)).elim
  rw [(triple_spec p1 p2 p3).2.1] at h; exact h

/-- `FINSEQ_6:22`: `p1 ≠ p2 → p2 .. <*p1, p2, p3*> = 2`. -/
theorem th22 {p1 p2 p3 : TarskiSet.{u}} (hne : p1 ≠ p2) :
    FINSEQ_4.indexOf p2 (FINSEQ_1.tripleSeq p1 p2 p3) = CARD_1.num2 := by
  have ht := FINSEQ_1.tripleSeq_isFinSequence p1 p2 p3
  have h2_dom : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq p1 p2 p3) :=
    (mem_dom_iff ht).mpr ⟨two_nat, one_lt_two.1, (triple_spec p1 p2 p3).1.symm ▸ two_lt_three.1⟩
  suffices h : FINSEQ_4.indexOf (FUNCT_1.apply (FINSEQ_1.tripleSeq p1 p2 p3) CARD_1.num2) (FINSEQ_1.tripleSeq p1 p2 p3) = CARD_1.num2 by
    rw [(triple_spec p1 p2 p3).2.2.1] at h; exact h
  refine th2 ht h2_dom fun i hiN h1 hlt => ?_
  have hi1 : i = FUNCT_3.one := by
    rw [← one_add_one] at hlt
    exact le_antisymm_nat hiN one_nat ((NAT_1.th13 hiN one_nat).mp hlt) h1
  subst hi1; rw [(triple_spec p1 p2 p3).2.1, (triple_spec p1 p2 p3).2.2.1]; exact hne

/-- `FINSEQ_6:23`: `p1 ≠ p3 ∧ p2 ≠ p3 → p3 .. <*p1, p2, p3*> = 3`. -/
theorem th23 {p1 p2 p3 : TarskiSet.{u}} (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) :
    FINSEQ_4.indexOf p3 (FINSEQ_1.tripleSeq p1 p2 p3) = CARD_1.num3 := by
  have ht := FINSEQ_1.tripleSeq_isFinSequence p1 p2 p3
  have h3_dom : CARD_1.num3 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq p1 p2 p3) :=
    (mem_dom_iff ht).mpr ⟨three_nat, one_lt_three.1, (triple_spec p1 p2 p3).1.symm ▸ le_refl_nat three_nat⟩
  suffices h : FINSEQ_4.indexOf (FUNCT_1.apply (FINSEQ_1.tripleSeq p1 p2 p3) CARD_1.num3) (FINSEQ_1.tripleSeq p1 p2 p3) = CARD_1.num3 by
    rw [(triple_spec p1 p2 p3).2.2.2] at h; exact h
  refine th2 ht h3_dom fun i hiN h1 hlt => ?_
  rw [← two_add_one] at hlt
  have hi_le2 := (NAT_1.th13 hiN two_nat).mp hlt
  by_cases hi1 : i = FUNCT_3.one
  · subst hi1; rw [(triple_spec p1 p2 p3).2.1, (triple_spec p1 p2 p3).2.2.2]; exact h13
  · have hi2 : i = CARD_1.num2 := by
      have hge := add_one_le_of_lt one_nat hiN ⟨h1, fun h => hi1 h.symm⟩
      rw [one_add_one] at hge
      exact le_antisymm_nat hiN two_nat hi_le2 hge
    subst hi2; rw [(triple_spec p1 p2 p3).2.2.1, (triple_spec p1 p2 p3).2.2.2]; exact h23

/-- `FINSEQ_6:24`: `Rev (<*p*> ^ f) = Rev f ^ <*p*>`. -/
theorem th24 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (p : TarskiSet.{u}) :
    FINSEQ_5.Rev ((FINSEQ_1.singletonSeq p) ^ᶠ f) = (FINSEQ_5.Rev f) ^ᶠ (FINSEQ_1.singletonSeq p) := by
  rw [FINSEQ_5.th64 (FINSEQ_1.singletonSeq_isFinSequence p) hf, FINSEQ_5.th60]

/-- `FINSEQ_6:25`: `Rev (Rev f) = f`. -/
theorem th25 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSEQ_5.Rev (FINSEQ_5.Rev f) = f := by
  have hrev := (FINSEQ_5.def3 hf).1
  have hrev2 := (FINSEQ_5.def3 hrev).1
  have hlen : FINSEQ_1.len (FINSEQ_5.Rev (FINSEQ_5.Rev f)) = FINSEQ_1.len f := by
    show CARD_1.card (FINSEQ_5.Rev (FINSEQ_5.Rev f)) = CARD_1.card f
    rw [CARD_1.th62 hrev2.1, ← (FINSEQ_5.th57 hrev).1, ← (FINSEQ_5.th57 hf).1, ← CARD_1.th62 hf.1]
  refine finseq_ext hrev2 hf hlen fun i hiN h1 hle => ?_
  have hi_dom : i ∈ RELAT_1.dom f := (mem_dom_iff hf).mpr ⟨hiN, h1, hlen ▸ hle⟩
  have hi_dom_r : i ∈ RELAT_1.dom (FINSEQ_5.Rev f) := (FINSEQ_5.th57 hf).1 ▸ hi_dom
  have hlen_r : FINSEQ_1.len (FINSEQ_5.Rev f) = FINSEQ_1.len f := by
    show CARD_1.card (FINSEQ_5.Rev f) = CARD_1.card f
    rw [CARD_1.th62 hrev.1, ← (FINSEQ_5.th57 hf).1, ← CARD_1.th62 hf.1]
  rw [FINSEQ_5.th58 hrev hi_dom_r, hlen_r]
  have hj_dom : FINSEQ_1.len f -ᶜ i +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
    have hsubN := sub_nat_of_le (FINSEQ_1.len_isNatural hf) hiN (hlen ▸ hle)
    refine (mem_dom_iff hf).mpr ⟨NAT_1.add_isNatural hsubN one_nat,
      by rw [XCMPLX_0.add_comm (nat_isComplex hsubN) (nat_isComplex one_nat)]; exact NAT_1.th11 one_nat hsubN, ?_⟩
    have h1' := (XREAL_1.th10 (nat_isReal one_nat) (nat_isReal hiN) (nat_isReal (FINSEQ_1.len_isNatural hf))).mp h1
    have h1le_lf := le_trans_nat one_nat hiN (FINSEQ_1.len_isNatural hf) h1 (hlen ▸ hle)
    have h2' := add_le_add_left_nat one_nat hsubN (sub_nat_of_le (FINSEQ_1.len_isNatural hf) one_nat h1le_lf) h1'
    rw [XCMPLX_0.add_comm (nat_isComplex one_nat) (nat_isComplex hsubN),
        XCMPLX_0.add_comm (nat_isComplex one_nat) (nat_isComplex (sub_nat_of_le (FINSEQ_1.len_isNatural hf) one_nat h1le_lf)),
        ← XCMPLX_1.th27 (nat_isComplex (FINSEQ_1.len_isNatural hf)) (nat_isComplex one_nat)] at h2'
    exact h2'
  rw [FINSEQ_5.th58 hf hj_dom]
  have heq_idx : FINSEQ_1.len f -ᶜ (FINSEQ_1.len f -ᶜ i +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = i := by
    have hlfC := nat_isComplex (FINSEQ_1.len_isNatural hf)
    have hiC := nat_isComplex hiN
    have h1C := nat_isComplex one_nat
    rw [XCMPLX_1.th36 hlfC (XCMPLX_0.sub_isComplex hlfC hiC) h1C,
        ← XCMPLX_1.th27 (XCMPLX_0.sub_isComplex hlfC (XCMPLX_0.sub_isComplex hlfC hiC)) h1C,
        XCMPLX_1.th18 hlfC hiC]
  rw [heq_idx]

/-- `FINSEQ_6:26`: `x ≠ y → <*x, y*> -| y = <*x*>`. -/
theorem th26 {x y : TarskiSet.{u}} (hne : x ≠ y) :
    FINSEQ_4.prefixBefore (FINSEQ_1.pairSeq x y) y = FINSEQ_1.singletonSeq x := by
  have hy : y ∈ RELAT_1.rng (FINSEQ_1.pairSeq x y) := by
    have h2 : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.pairSeq x y) :=
      (mem_dom_iff (FINSEQ_1.pairSeq_isFinSequence x y)).mpr ⟨two_nat, one_lt_two.1, (pair_spec x y).1.symm ▸ le_refl_nat two_nat⟩
    exact (FUNCT_1.def3 (FINSEQ_1.pairSeq_isFinSequence x y).1.2).mpr ⟨CARD_1.num2, h2, (pair_spec x y).2.2.symm⟩
  rw [← FINSEQ_4.th33 hy (n := FUNCT_3.one) (by
    rw [th20 hne, ← one_add_one, ← XCMPLX_1.th26 (nat_isComplex one_nat) (nat_isComplex one_nat)])]
  exact th3 x y

/-- `FINSEQ_6:27`: `x ≠ y → <*x, y, z*> -| y = <*x*>`. -/
theorem th27 {x y z : TarskiSet.{u}} (hne : x ≠ y) :
    FINSEQ_4.prefixBefore (FINSEQ_1.tripleSeq x y z) y = FINSEQ_1.singletonSeq x := by
  have hy : y ∈ RELAT_1.rng (FINSEQ_1.tripleSeq x y z) := by
    have h2 : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq x y z) :=
      (mem_dom_iff (FINSEQ_1.tripleSeq_isFinSequence x y z)).mpr ⟨two_nat, one_lt_two.1, (triple_spec x y z).1.symm ▸ two_lt_three.1⟩
    exact (FUNCT_1.def3 (FINSEQ_1.tripleSeq_isFinSequence x y z).1.2).mpr ⟨CARD_1.num2, h2, (triple_spec x y z).2.2.1.symm⟩
  rw [← FINSEQ_4.th33 hy (n := FUNCT_3.one) (by
    rw [th22 hne, ← one_add_one, ← XCMPLX_1.th26 (nat_isComplex one_nat) (nat_isComplex one_nat)])]
  exact th4 x y z

/-- `FINSEQ_6:28`: `x ≠ z ∧ y ≠ z → <*x, y, z*> -| z = <*x, y*>`. -/
theorem th28 {x y z : TarskiSet.{u}} (hxz : x ≠ z) (hyz : y ≠ z) :
    FINSEQ_4.prefixBefore (FINSEQ_1.tripleSeq x y z) z = FINSEQ_1.pairSeq x y := by
  have hz : z ∈ RELAT_1.rng (FINSEQ_1.tripleSeq x y z) := by
    have h3 : CARD_1.num3 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq x y z) :=
      (mem_dom_iff (FINSEQ_1.tripleSeq_isFinSequence x y z)).mpr ⟨three_nat, one_lt_three.1, (triple_spec x y z).1.symm ▸ le_refl_nat three_nat⟩
    exact (FUNCT_1.def3 (FINSEQ_1.tripleSeq_isFinSequence x y z).1.2).mpr ⟨CARD_1.num3, h3, (triple_spec x y z).2.2.2.symm⟩
  rw [← FINSEQ_4.th33 hz (n := CARD_1.num2) (by
    rw [th23 hxz hyz, ← two_add_one, ← XCMPLX_1.th26 (nat_isComplex two_nat) (nat_isComplex one_nat)])]
  exact th5 x y z

/-- `FINSEQ_6:29`: `<*x, y*> |-- x = <*y*>`. -/
theorem th29 (x y : TarskiSet.{u}) :
    FINSEQ_4.suffixAfter (FINSEQ_1.pairSeq x y) x = FINSEQ_1.singletonSeq y := by
  have hp := FINSEQ_1.pairSeq_isFinSequence x y
  have hs := FINSEQ_1.singletonSeq_isFinSequence y
  have hx : x ∈ RELAT_1.rng (FINSEQ_1.pairSeq x y) := by
    have h1 : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.pairSeq x y) :=
      (mem_dom_iff hp).mpr ⟨one_nat, le_refl_nat one_nat, (pair_spec x y).1.symm ▸ one_lt_two.1⟩
    exact (FUNCT_1.def3 hp.1.2).mpr ⟨FUNCT_3.one, h1, (pair_spec x y).2.1.symm⟩
  rw [FINSEQ_5.th35 hp hx, th19 x y]
  have hd := RFINSEQ.def1_pos hp one_nat ((pair_spec x y).1.symm ▸ one_lt_two.1)
  have hlen : FINSEQ_1.len (RFINSEQ.drop (FINSEQ_1.pairSeq x y) FUNCT_3.one) = FINSEQ_1.len (FINSEQ_1.singletonSeq y) := by
    rw [hd.1, (pair_spec x y).1, ← one_add_one, ← XCMPLX_1.th26 (nat_isComplex one_nat) (nat_isComplex one_nat),
        ((FINSEQ_1.th40 hs).mp rfl).1]
  refine finseq_ext (RFINSEQ.drop_isFinSequence _ _) hs hlen fun i hiN h1 hle => ?_
  have hi1 : i = FUNCT_3.one := le_antisymm_nat hiN one_nat (by rw [hlen, ((FINSEQ_1.th40 hs).mp rfl).1] at hle; exact hle) h1
  subst hi1
  have h1_dom : FUNCT_3.one ∈ RELAT_1.dom (RFINSEQ.drop (FINSEQ_1.pairSeq x y) FUNCT_3.one) :=
    (mem_dom_iff (RFINSEQ.drop_isFinSequence _ _)).mpr ⟨one_nat, le_refl_nat one_nat, hle⟩
  rw [hd.2 FUNCT_3.one h1_dom, one_add_one, (pair_spec x y).2.2, ((FINSEQ_1.th40 hs).mp rfl).2]

/-- `FINSEQ_6:30`: `x ≠ y → <*x, y, z*> |-- y = <*z*>`. -/
theorem th30 {x y z : TarskiSet.{u}} (hne : x ≠ y) :
    FINSEQ_4.suffixAfter (FINSEQ_1.tripleSeq x y z) y = FINSEQ_1.singletonSeq z := by
  have ht := FINSEQ_1.tripleSeq_isFinSequence x y z
  have hs := FINSEQ_1.singletonSeq_isFinSequence z
  have hy : y ∈ RELAT_1.rng (FINSEQ_1.tripleSeq x y z) := by
    have h2 : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq x y z) :=
      (mem_dom_iff ht).mpr ⟨two_nat, one_lt_two.1, (triple_spec x y z).1.symm ▸ two_lt_three.1⟩
    exact (FUNCT_1.def3 ht.1.2).mpr ⟨CARD_1.num2, h2, (triple_spec x y z).2.2.1.symm⟩
  rw [FINSEQ_5.th35 ht hy, th22 hne]
  have hd := RFINSEQ.def1_pos ht two_nat ((triple_spec x y z).1.symm ▸ two_lt_three.1)
  have hlen : FINSEQ_1.len (RFINSEQ.drop (FINSEQ_1.tripleSeq x y z) CARD_1.num2) = FINSEQ_1.len (FINSEQ_1.singletonSeq z) := by
    rw [hd.1, (triple_spec x y z).1, ← two_add_one,
        XCMPLX_0.add_comm (nat_isComplex two_nat) (nat_isComplex one_nat),
        ← XCMPLX_1.th26 (nat_isComplex one_nat) (nat_isComplex two_nat),
        ((FINSEQ_1.th40 hs).mp rfl).1]
  refine finseq_ext (RFINSEQ.drop_isFinSequence _ _) hs hlen fun i hiN h1 hle => ?_
  have hi1 : i = FUNCT_3.one := le_antisymm_nat hiN one_nat (by rw [hlen, ((FINSEQ_1.th40 hs).mp rfl).1] at hle; exact hle) h1
  subst hi1
  have h1_dom : FUNCT_3.one ∈ RELAT_1.dom (RFINSEQ.drop (FINSEQ_1.tripleSeq x y z) CARD_1.num2) :=
    (mem_dom_iff (RFINSEQ.drop_isFinSequence _ _)).mpr ⟨one_nat, le_refl_nat one_nat, hle⟩
  rw [hd.2 FUNCT_3.one h1_dom, XCMPLX_0.add_comm (nat_isComplex one_nat) (nat_isComplex two_nat),
      two_add_one, (triple_spec x y z).2.2.2, ((FINSEQ_1.th40 hs).mp rfl).2]

/-- `FINSEQ_6:31`: `<*x, y, z*> |-- x = <*y, z*>`. -/
theorem th31 (x y z : TarskiSet.{u}) :
    FINSEQ_4.suffixAfter (FINSEQ_1.tripleSeq x y z) x = FINSEQ_1.pairSeq y z := by
  have ht := FINSEQ_1.tripleSeq_isFinSequence x y z
  have hp := FINSEQ_1.pairSeq_isFinSequence y z
  have hx : x ∈ RELAT_1.rng (FINSEQ_1.tripleSeq x y z) := by
    have h1 : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.tripleSeq x y z) :=
      (mem_dom_iff ht).mpr ⟨one_nat, le_refl_nat one_nat, (triple_spec x y z).1.symm ▸ one_lt_three.1⟩
    exact (FUNCT_1.def3 ht.1.2).mpr ⟨FUNCT_3.one, h1, (triple_spec x y z).2.1.symm⟩
  rw [FINSEQ_5.th35 ht hx, th21 x y z]
  have hd := RFINSEQ.def1_pos ht one_nat ((triple_spec x y z).1.symm ▸ one_lt_three.1)
  have hlen : FINSEQ_1.len (RFINSEQ.drop (FINSEQ_1.tripleSeq x y z) FUNCT_3.one) = FINSEQ_1.len (FINSEQ_1.pairSeq y z) := by
    rw [hd.1, (triple_spec x y z).1, ← two_add_one,
        ← XCMPLX_1.th26 (nat_isComplex two_nat) (nat_isComplex one_nat), (pair_spec y z).1]
  refine finseq_ext (RFINSEQ.drop_isFinSequence _ _) hp hlen fun i hiN h1 hle => ?_
  have hi_dom : i ∈ RELAT_1.dom (RFINSEQ.drop (FINSEQ_1.tripleSeq x y z) FUNCT_3.one) :=
    (mem_dom_iff (RFINSEQ.drop_isFinSequence _ _)).mpr ⟨hiN, h1, hle⟩
  rw [hd.2 i hi_dom]
  rw [hlen, (pair_spec y z).1] at hle
  by_cases hi1 : i = FUNCT_3.one
  · subst hi1; rw [one_add_one, (triple_spec x y z).2.2.1, (pair_spec y z).2.1]
  · have hi2 : i = CARD_1.num2 := by
      have hge := add_one_le_of_lt one_nat hiN ⟨h1, fun h => hi1 h.symm⟩
      rw [one_add_one] at hge
      exact le_antisymm_nat hiN two_nat hle hge
    subst hi2; rw [two_add_one, (triple_spec x y z).2.2.2, (pair_spec y z).2.2]

/-- `FINSEQ_6:32`: `<*z*> |-- z = ∅ ∧ <*z*> -| z = ∅`. -/
theorem th32 (z : TarskiSet.{u}) :
    FINSEQ_4.suffixAfter (FINSEQ_1.singletonSeq z) z = ∅ ∧
    FINSEQ_4.prefixBefore (FINSEQ_1.singletonSeq z) z = ∅ := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence z
  have hz : z ∈ RELAT_1.rng (FINSEQ_1.singletonSeq z) := by
    have h1 : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq z) :=
      (mem_dom_iff hs).mpr ⟨one_nat, le_refl_nat one_nat, ((FINSEQ_1.th40 hs).mp rfl).1.symm ▸ le_refl_nat one_nat⟩
    exact (FUNCT_1.def3 hs.1.2).mpr ⟨FUNCT_3.one, h1, ((FINSEQ_1.th40 hs).mp rfl).2.symm⟩
  constructor
  · rw [FINSEQ_5.th35 hs hz, th18 z]
    exact FINSEQ_5.th32 hs one_nat (((FINSEQ_1.th40 hs).mp rfl).1.symm ▸ le_refl_nat one_nat)
  · rw [← FINSEQ_4.th33 hz (n := ∅) (by rw [th18 z, XCMPLX_1.th14 (nat_isComplex one_nat)])]
    refine finseq_ext (cut_isFinSequence hs zero_nat) FINSEQ_1.empty_isFinSequence
      ((cut_len hs zero_nat (NAT_1.th2 (FINSEQ_1.len_isNatural hs))).trans FINSEQ_1.len_empty.symm) fun i hiN h1 hle => ?_
    rw [cut_len hs zero_nat (NAT_1.th2 (FINSEQ_1.len_isNatural hs))] at hle
    exact (XBOOLEAN.TRUE_ne_FALSE (le_antisymm_nat one_nat zero_nat (le_trans_nat one_nat hiN zero_nat h1 hle) (NAT_1.th2 one_nat))).elim

/-- `FINSEQ_6:33`: `x ≠ y → <*x, y*> |-- y = ∅`. -/
theorem th33 {x y : TarskiSet.{u}} (hne : x ≠ y) :
    FINSEQ_4.suffixAfter (FINSEQ_1.pairSeq x y) y = ∅ := by
  have hp := FINSEQ_1.pairSeq_isFinSequence x y
  have hy : y ∈ RELAT_1.rng (FINSEQ_1.pairSeq x y) := by
    have h2 : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.pairSeq x y) :=
      (mem_dom_iff hp).mpr ⟨two_nat, one_lt_two.1, (pair_spec x y).1.symm ▸ le_refl_nat two_nat⟩
    exact (FUNCT_1.def3 hp.1.2).mpr ⟨CARD_1.num2, h2, (pair_spec x y).2.2.symm⟩
  rw [FINSEQ_5.th35 hp hy, th20 hne]
  exact FINSEQ_5.th32 hp two_nat ((pair_spec x y).1.symm ▸ le_refl_nat two_nat)

/-- `FINSEQ_6:34`: `x ≠ z ∧ y ≠ z → <*x, y, z*> |-- z = ∅`. -/
theorem th34 {x y z : TarskiSet.{u}} (hxz : x ≠ z) (hyz : y ≠ z) :
    FINSEQ_4.suffixAfter (FINSEQ_1.tripleSeq x y z) z = ∅ := by
  have ht := FINSEQ_1.tripleSeq_isFinSequence x y z
  have hz : z ∈ RELAT_1.rng (FINSEQ_1.tripleSeq x y z) := by
    have h3 : CARD_1.num3 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq x y z) :=
      (mem_dom_iff ht).mpr ⟨three_nat, one_lt_three.1, (triple_spec x y z).1.symm ▸ le_refl_nat three_nat⟩
    exact (FUNCT_1.def3 ht.1.2).mpr ⟨CARD_1.num3, h3, (triple_spec x y z).2.2.2.symm⟩
  rw [FINSEQ_5.th35 ht hz, th23 hxz hyz]
  exact FINSEQ_5.th32 ht three_nat ((triple_spec x y z).1.symm ▸ le_refl_nat three_nat)

/-- `FINSEQ_6:35`: `x ∈ rng f ∧ y ∈ rng (f -| x) → (f -| x) -| y = f -| y`. -/
theorem th35 {f x y : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hx : x ∈ RELAT_1.rng f) (hy : y ∈ RELAT_1.rng (FINSEQ_4.prefixBefore f x)) :
    FINSEQ_4.prefixBefore (FINSEQ_4.prefixBefore f x) y = FINSEQ_4.prefixBefore f y := by
  have hdecomp : f = (FINSEQ_4.prefixBefore f x) ^ᶠ ((FINSEQ_1.singletonSeq x) ^ᶠ (FINSEQ_4.suffixAfter f x)) := by
    rw [← FINSEQ_1.th32 (FINSEQ_4.prefixBefore_isFinSequence hf hx) (FINSEQ_1.singletonSeq_isFinSequence x) (FINSEQ_4.suffixAfter_isFinSequence hf hx)]
    exact FINSEQ_4.th51 hf hx
  have h12 := th12 (FINSEQ_4.prefixBefore_isFinSequence hf hx)
    (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence x) (FINSEQ_4.suffixAfter_isFinSequence hf hx)) hy
  rw [← hdecomp] at h12
  exact h12.symm

/-- `FINSEQ_6:36`: `x ∉ rng f1 → x .. (f1 ^ <*x*> ^ f2) = len f1 + 1`. -/
theorem th36 {f1 f2 x : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2)
    (hnx : x ∉ RELAT_1.rng f1) :
    FINSEQ_4.indexOf x ((f1 ^ᶠ (FINSEQ_1.singletonSeq x)) ^ᶠ f2) = FINSEQ_1.len f1 +ᶜ FUNCT_3.one := by
  have hx_s : x ∈ RELAT_1.rng (FINSEQ_1.singletonSeq x) := by
    have hs := FINSEQ_1.singletonSeq_isFinSequence x
    have h1 : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq x) :=
      (mem_dom_iff hs).mpr ⟨one_nat, le_refl_nat one_nat, ((FINSEQ_1.th40 hs).mp rfl).1.symm ▸ le_refl_nat one_nat⟩
    exact (FUNCT_1.def3 hs.1.2).mpr ⟨FUNCT_3.one, h1, ((FINSEQ_1.th40 hs).mp rfl).2.symm⟩
  have hx_1s : x ∈ RELAT_1.rng (f1 ^ᶠ (FINSEQ_1.singletonSeq x)) := by
    rw [FINSEQ_1.th31 hf1 (FINSEQ_1.singletonSeq_isFinSequence x)]
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx_s)
  rw [th6 (FINSEQ_1.concat_isFinSequence hf1 (FINSEQ_1.singletonSeq_isFinSequence x)) hf2 hx_1s,
      th7 hf1 (FINSEQ_1.singletonSeq_isFinSequence x) ((XBOOLE_0.def5 _ _ _).mpr ⟨hx_s, hnx⟩),
      th18 x]

/-- `FINSEQ_6:37`: `f just_once_values x → x..f + x..(Rev f) = len f + 1`. -/
theorem th37 {f x : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hjo : FINSEQ_4.justOnceValues f x) :
    FINSEQ_4.indexOf x f +ᶜ FINSEQ_4.indexOf x (FINSEQ_5.Rev f) = FINSEQ_1.len f +ᶜ FUNCT_3.one := by
  have hx : x ∈ RELAT_1.rng f := ((FINSEQ_4.th28 hf).mp hjo).1
  have hrev := (FINSEQ_5.def3 hf).1
  have hlen_r : FINSEQ_1.len (FINSEQ_5.Rev f) = FINSEQ_1.len f := by
    show CARD_1.card (FINSEQ_5.Rev f) = CARD_1.card f
    rw [CARD_1.th62 hrev.1, ← (FINSEQ_5.th57 hf).1, ← CARD_1.th62 hf.1]
  have hx_r : x ∈ RELAT_1.rng (FINSEQ_5.Rev f) := (FINSEQ_5.th57 hf).2 ▸ hx
  have hk_dom := FINSEQ_4.th20 hf hx
  have hkr_dom := FINSEQ_4.th20 hrev hx_r
  have hkr_dom_f : FINSEQ_4.indexOf x (FINSEQ_5.Rev f) ∈ RELAT_1.dom f := (FINSEQ_5.th57 hf).1.symm ▸ hkr_dom
  have hval_r : FUNCT_1.apply f (FINSEQ_1.len f -ᶜ FINSEQ_4.indexOf x (FINSEQ_5.Rev f) +ᶜ FUNCT_3.one) = x := by
    rw [← FINSEQ_5.th58 hf hkr_dom_f]; exact FINSEQ_4.th19 hrev hx_r
  have hidx_dom_f : FINSEQ_1.len f -ᶜ FINSEQ_4.indexOf x (FINSEQ_5.Rev f) +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
    obtain ⟨hkrN, h1kr, hkrle⟩ := (mem_dom_iff hf).mp hkr_dom_f
    have hsubN := sub_nat_of_le (FINSEQ_1.len_isNatural hf) hkrN hkrle
    refine (mem_dom_iff hf).mpr ⟨NAT_1.add_isNatural hsubN one_nat,
      by rw [XCMPLX_0.add_comm (nat_isComplex hsubN) (nat_isComplex one_nat)]; exact NAT_1.th11 one_nat hsubN, ?_⟩
    have h1' := (XREAL_1.th10 (nat_isReal one_nat) (nat_isReal hkrN) (nat_isReal (FINSEQ_1.len_isNatural hf))).mp h1kr
    have h1le_lf := le_trans_nat one_nat hkrN (FINSEQ_1.len_isNatural hf) h1kr hkrle
    have h2' := add_le_add_left_nat one_nat hsubN (sub_nat_of_le (FINSEQ_1.len_isNatural hf) one_nat h1le_lf) h1'
    rw [XCMPLX_0.add_comm (nat_isComplex one_nat) (nat_isComplex hsubN),
        XCMPLX_0.add_comm (nat_isComplex one_nat) (nat_isComplex (sub_nat_of_le (FINSEQ_1.len_isNatural hf) one_nat h1le_lf)),
        ← XCMPLX_1.th27 (nat_isComplex (FINSEQ_1.len_isNatural hf)) (nat_isComplex one_nat)] at h2'
    exact h2'
  have heq : FINSEQ_1.len f -ᶜ FINSEQ_4.indexOf x (FINSEQ_5.Rev f) +ᶜ FUNCT_3.one = FINSEQ_4.indexOf x f :=
    Classical.byContradiction fun hne => FINSEQ_4.th26 hf hjo _ hidx_dom_f hne hval_r
  rw [← heq]
  have hlfC := nat_isComplex (FINSEQ_1.len_isNatural hf)
  have hkrC := nat_isComplex (FINSEQ_4.def4_isNatural hrev (x := x))
  have h1C := nat_isComplex one_nat
  rw [XCMPLX_0.add_comm (XCMPLX_0.add_isComplex (XCMPLX_0.sub_isComplex hlfC hkrC) h1C) hkrC,
      XCMPLX_1.th1 hkrC (XCMPLX_0.sub_isComplex hlfC hkrC) h1C,
      XCMPLX_0.add_comm hkrC (XCMPLX_0.sub_isComplex hlfC hkrC),
      ← XCMPLX_1.th27 hlfC hkrC]

/-- `FINSEQ_6:38`: `f just_once_values x → Rev (f -| x) = (Rev f) |-- x`. -/
theorem th38 {f x : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hjo : FINSEQ_4.justOnceValues f x) :
    FINSEQ_5.Rev (FINSEQ_4.prefixBefore f x) = FINSEQ_4.suffixAfter (FINSEQ_5.Rev f) x := by
  have hx : x ∈ RELAT_1.rng f := ((FINSEQ_4.th28 hf).mp hjo).1
  have hrev := (FINSEQ_5.def3 hf).1
  have hx_r : x ∈ RELAT_1.rng (FINSEQ_5.Rev f) := (FINSEQ_5.th57 hf).2 ▸ hx
  have hpb := FINSEQ_4.prefixBefore_isFinSequence hf hx
  have hrev_pb := (FINSEQ_5.def3 hpb).1
  have hlen_r : FINSEQ_1.len (FINSEQ_5.Rev f) = FINSEQ_1.len f := by
    show CARD_1.card (FINSEQ_5.Rev f) = CARD_1.card f
    rw [CARD_1.th62 hrev.1, ← (FINSEQ_5.th57 hf).1, ← CARD_1.th62 hf.1]
  have hlen_pb : FINSEQ_1.len (FINSEQ_4.prefixBefore f x) = FINSEQ_4.indexOf x f -ᶜ FUNCT_3.one :=
    FINSEQ_4.th34 hf hx
  have hlen_rev_pb : FINSEQ_1.len (FINSEQ_5.Rev (FINSEQ_4.prefixBefore f x)) = FINSEQ_4.indexOf x f -ᶜ FUNCT_3.one := by
    rw [← hlen_pb]
    show CARD_1.card (FINSEQ_5.Rev (FINSEQ_4.prefixBefore f x)) = CARD_1.card (FINSEQ_4.prefixBefore f x)
    rw [CARD_1.th62 hrev_pb.1, ← (FINSEQ_5.th57 hpb).1, ← CARD_1.th62 hpb.1]
  rw [FINSEQ_5.th35 hrev hx_r]
  have hkrN := FINSEQ_4.def4_isNatural hrev (x := x)
  have hkr_le := (FINSEQ_4.th21 hrev hx_r).2
  have hd := RFINSEQ.def1_pos hrev hkrN hkr_le
  have hsum := th37 hf hjo
  have hlen_eq : FINSEQ_1.len (FINSEQ_5.Rev (FINSEQ_4.prefixBefore f x)) =
      FINSEQ_1.len (RFINSEQ.drop (FINSEQ_5.Rev f) (FINSEQ_4.indexOf x (FINSEQ_5.Rev f))) := by
    rw [hlen_rev_pb, hd.1, hlen_r]
    have hlfC := nat_isComplex (FINSEQ_1.len_isNatural hf)
    have hkC := nat_isComplex (FINSEQ_4.def4_isNatural hf (x := x))
    have hkrC := nat_isComplex hkrN
    have h1C := nat_isComplex one_nat
    have hsub := congrArg (fun z => z -ᶜ (FINSEQ_4.indexOf x (FINSEQ_5.Rev f) +ᶜ FUNCT_3.one)) hsum
    rw [XCMPLX_1.th36 (XCMPLX_0.add_isComplex hkC hkrC) hkrC h1C,
        ← XCMPLX_1.th26 hkC hkrC,
        XCMPLX_1.th36 (XCMPLX_0.add_isComplex hlfC h1C) hkrC h1C,
        XCMPLX_1.th29 hlfC h1C hkrC,
        ← XCMPLX_1.th26 (XCMPLX_0.sub_isComplex hlfC hkrC) h1C] at hsub
    exact hsub
  refine finseq_ext hrev_pb (RFINSEQ.drop_isFinSequence _ _) hlen_eq fun i hiN h1 hle => ?_
  have hi_dom_pb : i ∈ RELAT_1.dom (FINSEQ_4.prefixBefore f x) :=
    (mem_dom_iff hpb).mpr ⟨hiN, h1, by rw [hlen_pb, ← hlen_rev_pb]; exact hle⟩
  have hi_dom_drop : i ∈ RELAT_1.dom (RFINSEQ.drop (FINSEQ_5.Rev f) (FINSEQ_4.indexOf x (FINSEQ_5.Rev f))) :=
    (mem_dom_iff (RFINSEQ.drop_isFinSequence _ _)).mpr ⟨hiN, h1, hlen_eq ▸ hle⟩
  rw [FINSEQ_5.th58 hpb hi_dom_pb, hd.2 i hi_dom_drop]
  have hik_dom : i +ᶜ FINSEQ_4.indexOf x (FINSEQ_5.Rev f) ∈ RELAT_1.dom f := by
    refine (mem_dom_iff hf).mpr ⟨NAT_1.add_isNatural hiN hkrN,
      le_trans_nat one_nat hiN (NAT_1.add_isNatural hiN hkrN) h1 (NAT_1.th11 hiN hkrN), ?_⟩
    rw [hlen_eq, hd.1, hlen_r] at hle
    have hkr_le' : FINSEQ_4.indexOf x (FINSEQ_5.Rev f) ≤ᵉ FINSEQ_1.len f := hlen_r ▸ hkr_le
    have hadd := add_le_add_left_nat hkrN hiN (sub_nat_of_le (FINSEQ_1.len_isNatural hf) hkrN hkr_le') hle
    rw [XCMPLX_0.add_comm (nat_isComplex hkrN) (nat_isComplex hiN),
        XCMPLX_0.add_comm (nat_isComplex hkrN) (nat_isComplex (sub_nat_of_le (FINSEQ_1.len_isNatural hf) hkrN hkr_le')),
        ← XCMPLX_1.th27 (nat_isComplex (FINSEQ_1.len_isNatural hf)) (nat_isComplex hkrN)] at hadd
    exact hadd
  rw [FINSEQ_5.th58 hf hik_dom, hlen_pb]
  have hidx_pb : FINSEQ_4.indexOf x f -ᶜ FUNCT_3.one -ᶜ i +ᶜ FUNCT_3.one =
      FINSEQ_1.len f -ᶜ (i +ᶜ FINSEQ_4.indexOf x (FINSEQ_5.Rev f)) +ᶜ FUNCT_3.one := by
    have hlfC := nat_isComplex (FINSEQ_1.len_isNatural hf)
    have hkC := nat_isComplex (FINSEQ_4.def4_isNatural hf (x := x))
    have hkrC := nat_isComplex hkrN
    have hiC := nat_isComplex hiN
    have hk_eq : FINSEQ_4.indexOf x f -ᶜ FUNCT_3.one = FINSEQ_1.len f -ᶜ FINSEQ_4.indexOf x (FINSEQ_5.Rev f) := by
      rw [← hlen_rev_pb, hlen_eq, hd.1, hlen_r]
    rw [hk_eq, XCMPLX_0.add_comm hiC hkrC, XCMPLX_1.th36 hlfC hkrC hiC]
  have hidx_dom_pb : FINSEQ_4.indexOf x f -ᶜ FUNCT_3.one -ᶜ i +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_4.prefixBefore f x) := by
    have hsubN := sub_nat_of_le (FINSEQ_4.th22 hf hx).1 hiN (hlen_rev_pb ▸ hle)
    refine (mem_dom_iff hpb).mpr ⟨NAT_1.add_isNatural hsubN one_nat,
      by rw [XCMPLX_0.add_comm (nat_isComplex hsubN) (nat_isComplex one_nat)]; exact NAT_1.th11 one_nat hsubN, ?_⟩
    rw [hlen_pb]
    have h1' := (XREAL_1.th10 (nat_isReal one_nat) (nat_isReal hiN) (nat_isReal (FINSEQ_4.th22 hf hx).1)).mp h1
    have h1le_pb := le_trans_nat one_nat hiN (FINSEQ_4.th22 hf hx).1 h1 (hlen_rev_pb ▸ hle)
    have h2' := add_le_add_left_nat one_nat hsubN (sub_nat_of_le (FINSEQ_4.th22 hf hx).1 one_nat h1le_pb) h1'
    rw [XCMPLX_0.add_comm (nat_isComplex one_nat) (nat_isComplex hsubN),
        XCMPLX_0.add_comm (nat_isComplex one_nat) (nat_isComplex (sub_nat_of_le (FINSEQ_4.th22 hf hx).1 one_nat h1le_pb)),
        ← XCMPLX_1.th27 (nat_isComplex (FINSEQ_4.th22 hf hx).1) (nat_isComplex one_nat)] at h2'
    exact h2'
  have hpb_eq : FINSEQ_4.prefixBefore f x = FINSEQ_1.cut f (FINSEQ_4.indexOf x f -ᶜ FUNCT_3.one) := (FINSEQ_4.th33 hx rfl).symm
  rw [hpb_eq] at hidx_dom_pb ⊢
  rw [cut_apply hf hidx_dom_pb, hidx_pb]

/-- `FINSEQ_6:39`: `f just_once_values x → (Rev f) just_once_values x`. -/
theorem th39 {f x : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hjo : FINSEQ_4.justOnceValues f x) :
    FINSEQ_4.justOnceValues (FINSEQ_5.Rev f) x := by
  have hx : x ∈ RELAT_1.rng f := ((FINSEQ_4.th28 hf).mp hjo).1
  have hrev := (FINSEQ_5.def3 hf).1
  have hx_r : x ∈ RELAT_1.rng (FINSEQ_5.Rev f) := (FINSEQ_5.th57 hf).2 ▸ hx
  refine FINSEQ_4.th27 hrev hx_r fun k hk hne hval => ?_
  have hk_f : k ∈ RELAT_1.dom f := (FINSEQ_5.th57 hf).1.symm ▸ hk
  rw [FINSEQ_5.th58 hf hk_f] at hval
  have hkr_f : FINSEQ_4.indexOf x (FINSEQ_5.Rev f) ∈ RELAT_1.dom f := (FINSEQ_5.th57 hf).1.symm ▸ FINSEQ_4.th20 hrev hx_r
  have hval_r : FUNCT_1.apply f (FINSEQ_1.len f -ᶜ FINSEQ_4.indexOf x (FINSEQ_5.Rev f) +ᶜ FUNCT_3.one) = x := by
    rw [← FINSEQ_5.th58 hf hkr_f]; exact FINSEQ_4.th19 hrev hx_r
  have hmk_dom : ∀ j, j ∈ RELAT_1.dom f → FINSEQ_1.len f -ᶜ j +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := fun j hj => by
    obtain ⟨hjN, h1j, hjle⟩ := (mem_dom_iff hf).mp hj
    have hsubN := sub_nat_of_le (FINSEQ_1.len_isNatural hf) hjN hjle
    refine (mem_dom_iff hf).mpr ⟨NAT_1.add_isNatural hsubN one_nat,
      by rw [XCMPLX_0.add_comm (nat_isComplex hsubN) (nat_isComplex one_nat)]; exact NAT_1.th11 one_nat hsubN, ?_⟩
    have h1' := (XREAL_1.th10 (nat_isReal one_nat) (nat_isReal hjN) (nat_isReal (FINSEQ_1.len_isNatural hf))).mp h1j
    have h1le_lf := le_trans_nat one_nat hjN (FINSEQ_1.len_isNatural hf) h1j hjle
    have h2' := add_le_add_left_nat one_nat hsubN (sub_nat_of_le (FINSEQ_1.len_isNatural hf) one_nat h1le_lf) h1'
    rw [XCMPLX_0.add_comm (nat_isComplex one_nat) (nat_isComplex hsubN),
        XCMPLX_0.add_comm (nat_isComplex one_nat) (nat_isComplex (sub_nat_of_le (FINSEQ_1.len_isNatural hf) one_nat h1le_lf)),
        ← XCMPLX_1.th27 (nat_isComplex (FINSEQ_1.len_isNatural hf)) (nat_isComplex one_nat)] at h2'
    exact h2'
  have heq1 : FINSEQ_1.len f -ᶜ k +ᶜ FUNCT_3.one = FINSEQ_4.indexOf x f :=
    Classical.byContradiction fun h => FINSEQ_4.th26 hf hjo _ (hmk_dom k hk_f) h hval
  have heq2 : FINSEQ_1.len f -ᶜ FINSEQ_4.indexOf x (FINSEQ_5.Rev f) +ᶜ FUNCT_3.one = FINSEQ_4.indexOf x f :=
    Classical.byContradiction fun h => FINSEQ_4.th26 hf hjo _ (hmk_dom _ hkr_f) h hval_r
  have heq12 := heq1.trans heq2.symm
  have hlfC := nat_isComplex (FINSEQ_1.len_isNatural hf)
  have hkC := nat_isComplex ((mem_dom_iff hf).mp hk_f).1
  have hkrC := nat_isComplex ((mem_dom_iff hf).mp hkr_f).1
  have h1C := nat_isComplex one_nat
  have hsub_eq := XCMPLX_1.th2 (XCMPLX_0.sub_isComplex hlfC hkC) (XCMPLX_0.sub_isComplex hlfC hkrC) h1C heq12
  have hk_eq : k = FINSEQ_4.indexOf x (FINSEQ_5.Rev f) := by
    have h := congrArg (fun z => FINSEQ_1.len f -ᶜ z) hsub_eq
    rw [XCMPLX_1.th18 hlfC hkC, XCMPLX_1.th18 hlfC hkrC] at h
    exact h
  exact hne hk_eq


-- ============================================================================
-- Section 2: cutBefore (-:), cutAfter (:-), drop (/^), and Rev (th40–th88)
-- ============================================================================

private theorem rev_len {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSEQ_1.len (FINSEQ_5.Rev f) = FINSEQ_1.len f := by
  have hrev := (FINSEQ_5.def3 hf).1
  show CARD_1.card (FINSEQ_5.Rev f) = CARD_1.card f
  rw [CARD_1.th62 hrev.1, ← (FINSEQ_5.th57 hf).1, ← CARD_1.th62 hf.1]

private theorem rev_idx_dom {f i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hi : i ∈ RELAT_1.dom f) :
    FINSEQ_1.len f -ᶜ i +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
  obtain ⟨hiN, h1, hle⟩ := (mem_dom_iff hf).mp hi
  have hlfN := FINSEQ_1.len_isNatural hf
  have hsubN := sub_nat_of_le hlfN hiN hle
  refine (mem_dom_iff hf).mpr ⟨NAT_1.add_isNatural hsubN one_nat,
    by rw [XCMPLX_0.add_comm (nat_isComplex hsubN) (nat_isComplex one_nat)]; exact NAT_1.th11 one_nat hsubN, ?_⟩
  have h1le_lf := le_trans_nat one_nat hiN hlfN h1 hle
  have h1' := (XREAL_1.th10 (nat_isReal one_nat) (nat_isReal hiN) (nat_isReal hlfN)).mp h1
  have h2' := add_le_add_left_nat one_nat hsubN (sub_nat_of_le hlfN one_nat h1le_lf) h1'
  rw [XCMPLX_0.add_comm (nat_isComplex one_nat) (nat_isComplex hsubN),
      XCMPLX_0.add_comm (nat_isComplex one_nat) (nat_isComplex (sub_nat_of_le hlfN one_nat h1le_lf)),
      ← XCMPLX_1.th27 (nat_isComplex hlfN) (nat_isComplex one_nat)] at h2'
  exact h2'

private theorem cutBefore_isFinSequence {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSEQ_1.isFinSequence (FINSEQ_5.cutBefore f p) :=
  cut_isFinSequence hf (FINSEQ_4.def4_isNatural hf)

private theorem cutAfter_isFinSequence {f p : TarskiSet.{u}} (_hf : FINSEQ_1.isFinSequence f) :
    FINSEQ_1.isFinSequence (FINSEQ_5.cutAfter f p) :=
  FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence p)
    (RFINSEQ.drop_isFinSequence f (FINSEQ_4.indexOf p f))

private theorem single_mem_rng (x : TarskiSet.{u}) :
    x ∈ RELAT_1.rng (FINSEQ_1.singletonSeq x) := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence x
  have h1 : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq x) :=
    (mem_dom_iff hs).mpr ⟨one_nat, le_refl_nat one_nat, (single_spec x).1.symm ▸ le_refl_nat one_nat⟩
  exact (FUNCT_1.def3 hs.1.2).mpr ⟨FUNCT_3.one, h1, (single_spec x).2.symm⟩

/-- `FINSEQ_6:40`: `p ∈ rng f → f -: p = (f -| p) ^ <*p*>`. -/
theorem th40 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hp : p ∈ RELAT_1.rng f) :
    FINSEQ_5.cutBefore f p = (FINSEQ_4.prefixBefore f p) ^ᶠ (FINSEQ_1.singletonSeq p) :=
  (FINSEQ_5.th24 hf hp).symm

/-- `FINSEQ_6:41`: `p ∈ rng f → f :- p = <*p*> ^ (f |-- p)`. -/
theorem th41 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hp : p ∈ RELAT_1.rng f) :
    FINSEQ_5.cutAfter f p = (FINSEQ_1.singletonSeq p) ^ᶠ (FINSEQ_4.suffixAfter f p) := by
  unfold FINSEQ_5.cutAfter
  rw [FINSEQ_5.th35 hf hp]

/-- `FINSEQ_6:42`: `f ≠ ∅ → f/.1 ∈ rng f`. -/
theorem th42 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hne : f ≠ ∅) :
    PARTFUN1.apply_at f FUNCT_3.one ∈ RELAT_1.rng f := by
  have hlen0 : FINSEQ_1.len f ≠ ∅ := fun h0 => hne (by
    have hdom0 : RELAT_1.dom f = ∅ := by
      rw [← FINSEQ_1.def3 hf, h0]
      exact TARSKI.extensionality fun z => ⟨fun hz => by
        obtain ⟨hn, h1, hle⟩ := (FINSEQ_1.def1 ∅ z).mp hz
        exact (XBOOLEAN.TRUE_ne_FALSE (le_antisymm_nat one_nat zero_nat (le_trans_nat one_nat hn zero_nat h1 hle) (NAT_1.th2 one_nat))).elim,
        fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩
    exact TARSKI.extensionality fun z => ⟨fun hz => by
      obtain ⟨a, b, rfl⟩ := hf.1.1 z hz
      exact ((XBOOLE_0.empty_iff a).mp (hdom0 ▸ ((FUNCT_1.th1 hf.1.2).mp hz).1)).elim,
      fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩)
  have h1_dom : FUNCT_3.one ∈ RELAT_1.dom f :=
    (mem_dom_iff hf).mpr ⟨one_nat, le_refl_nat one_nat, nat_pos_of_ne_zero (FINSEQ_1.len_isNatural hf) hlen0⟩
  exact (FUNCT_1.def3 hf.1.2).mpr ⟨FUNCT_3.one, h1_dom, rfl⟩

/-- `FINSEQ_6:43`: `f ≠ ∅ → (f/.1)..f = 1`. -/
theorem th43 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hne : f ≠ ∅) :
    FINSEQ_4.indexOf (PARTFUN1.apply_at f FUNCT_3.one) f = FUNCT_3.one := by
  have h1_in : FUNCT_3.one ∈ RELAT_1.dom f := by
    have hr := th42 hf hne
    have hle := (FINSEQ_4.th21 hf hr)
    exact (mem_dom_iff hf).mpr ⟨one_nat, le_refl_nat one_nat, le_trans_nat one_nat (FINSEQ_4.def4_isNatural hf) (FINSEQ_1.len_isNatural hf) hle.1 hle.2⟩
  exact th2 hf h1_in fun i hiN h1 hlt => (hlt.2 (le_antisymm_nat hiN one_nat hlt.1 h1)).elim

/-- `FINSEQ_6:44`: `f ≠ ∅ ∧ f/.1 = p → f -: p = <*p*> ∧ f :- p = f`. -/
theorem th44 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hne : f ≠ ∅)
    (hp1 : PARTFUN1.apply_at f FUNCT_3.one = p) :
    FINSEQ_5.cutBefore f p = FINSEQ_1.singletonSeq p ∧ FINSEQ_5.cutAfter f p = f := by
  have hp_rng : p ∈ RELAT_1.rng f := hp1 ▸ th42 hf hne
  have hidx1 : FINSEQ_4.indexOf p f = FUNCT_3.one := hp1 ▸ th43 hf hne
  constructor
  · unfold FINSEQ_5.cutBefore
    rw [hidx1]
    have h1_le : FUNCT_3.one ≤ᵉ FINSEQ_1.len f := hidx1 ▸ (FINSEQ_4.th21 hf hp_rng).2
    refine finseq_ext (cut_isFinSequence hf one_nat) (FINSEQ_1.singletonSeq_isFinSequence p)
      ((cut_len hf one_nat h1_le).trans (single_spec p).1.symm) fun i hiN h1 hle => ?_
    rw [cut_len hf one_nat h1_le] at hle
    have hi1 : i = FUNCT_3.one := le_antisymm_nat hiN one_nat hle h1
    subst hi1
    have h1_dom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.cut f FUNCT_3.one) :=
      (mem_dom_iff (cut_isFinSequence hf one_nat)).mpr ⟨one_nat, le_refl_nat one_nat, (cut_len hf one_nat h1_le).symm ▸ le_refl_nat one_nat⟩
    rw [cut_apply hf h1_dom, (single_spec p).2]; exact hp1
  · unfold FINSEQ_5.cutAfter
    rw [hidx1, ← hp1]
    exact (FINSEQ_5.th29 hf hne).symm

/-- `FINSEQ_6:45`: `(<*p1*> ^ f) /^ 1 = f`. -/
theorem th45 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (p1 : TarskiSet.{u}) :
    RFINSEQ.drop ((FINSEQ_1.singletonSeq p1) ^ᶠ f) FUNCT_3.one = f := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence p1
  have hcat := FINSEQ_1.concat_isFinSequence hs hf
  have hlfN := FINSEQ_1.len_isNatural hf
  have hlen_cat : FINSEQ_1.len ((FINSEQ_1.singletonSeq p1) ^ᶠ f) = FUNCT_3.one +ᶜ FINSEQ_1.len f := by
    rw [FINSEQ_1.th22 hs hf, (single_spec p1).1]
  have hd := RFINSEQ.def1_pos hcat one_nat (hlen_cat.symm ▸ NAT_1.th11 one_nat hlfN)
  have hlen : FINSEQ_1.len (RFINSEQ.drop ((FINSEQ_1.singletonSeq p1) ^ᶠ f) FUNCT_3.one) = FINSEQ_1.len f := by
    rw [hd.1, hlen_cat, XCMPLX_0.add_comm (nat_isComplex one_nat) (nat_isComplex hlfN),
        ← XCMPLX_1.th26 (nat_isComplex hlfN) (nat_isComplex one_nat)]
  refine finseq_ext (RFINSEQ.drop_isFinSequence _ _) hf hlen fun i hiN h1 hle => ?_
  have hi_dom_d : i ∈ RELAT_1.dom (RFINSEQ.drop ((FINSEQ_1.singletonSeq p1) ^ᶠ f) FUNCT_3.one) :=
    (mem_dom_iff (RFINSEQ.drop_isFinSequence _ _)).mpr ⟨hiN, h1, hle⟩
  have hi_dom_f : i ∈ RELAT_1.dom f := (mem_dom_iff hf).mpr ⟨hiN, h1, hlen ▸ hle⟩
  rw [hd.2 i hi_dom_d, XCMPLX_0.add_comm (nat_isComplex hiN) (nat_isComplex one_nat), ← (single_spec p1).1]
  exact (FINSEQ_1.def7 hs hf).2.2 i hi_dom_f

/-- `FINSEQ_6:46`: `<*p1, p2*> /^ 1 = <*p2*>`. -/
theorem th46 (p1 p2 : TarskiSet.{u}) :
    RFINSEQ.drop (FINSEQ_1.pairSeq p1 p2) FUNCT_3.one = FINSEQ_1.singletonSeq p2 :=
  th45 (FINSEQ_1.singletonSeq_isFinSequence p2) p1

/-- `FINSEQ_6:47`: `<*p1, p2, p3*> /^ 1 = <*p2, p3*>`. -/
theorem th47 (p1 p2 p3 : TarskiSet.{u}) :
    RFINSEQ.drop (FINSEQ_1.tripleSeq p1 p2 p3) FUNCT_3.one = FINSEQ_1.pairSeq p2 p3 := by
  have h : FINSEQ_1.tripleSeq p1 p2 p3 = (FINSEQ_1.singletonSeq p1) ^ᶠ (FINSEQ_1.pairSeq p2 p3) := by
    unfold FINSEQ_1.tripleSeq FINSEQ_1.pairSeq
    exact FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence p1)
      (FINSEQ_1.singletonSeq_isFinSequence p2) (FINSEQ_1.singletonSeq_isFinSequence p3)
  rw [h]
  exact th45 (FINSEQ_1.pairSeq_isFinSequence p2 p3) p1

/-- `FINSEQ_6:48`: `k ∈ dom f ∧ (∀ i, 1 ≤ i < k → f/.i ≠ f/.k) → (f/.k)..f = k`. -/
theorem th48 {f k : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hk : k ∈ RELAT_1.dom f)
    (hmin : ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i <ᵉ k →
      PARTFUN1.apply_at f i ≠ PARTFUN1.apply_at f k) :
    FINSEQ_4.indexOf (PARTFUN1.apply_at f k) f = k :=
  th2 hf hk hmin

/-- `FINSEQ_6:49`: `p1 ≠ p2 → <*p1, p2*> -: p2 = <*p1, p2*>`. -/
theorem th49 {p1 p2 : TarskiSet.{u}} (hne : p1 ≠ p2) :
    FINSEQ_5.cutBefore (FINSEQ_1.pairSeq p1 p2) p2 = FINSEQ_1.pairSeq p1 p2 := by
  unfold FINSEQ_5.cutBefore
  rw [th20 hne]
  exact FINSEQ_1.th58 (FINSEQ_1.pairSeq_isFinSequence p1 p2) two_nat ((pair_spec p1 p2).1.symm ▸ le_refl_nat two_nat)

/-- `FINSEQ_6:50`: `p1 ≠ p2 → <*p1, p2, p3*> -: p2 = <*p1, p2*>`. -/
theorem th50 {p1 p2 p3 : TarskiSet.{u}} (hne : p1 ≠ p2) :
    FINSEQ_5.cutBefore (FINSEQ_1.tripleSeq p1 p2 p3) p2 = FINSEQ_1.pairSeq p1 p2 := by
  unfold FINSEQ_5.cutBefore
  rw [th22 hne]
  exact th5 p1 p2 p3

/-- `FINSEQ_6:51`: `p1 ≠ p3 ∧ p2 ≠ p3 → <*p1, p2, p3*> -: p3 = <*p1, p2, p3*>`. -/
theorem th51 {p1 p2 p3 : TarskiSet.{u}} (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) :
    FINSEQ_5.cutBefore (FINSEQ_1.tripleSeq p1 p2 p3) p3 = FINSEQ_1.tripleSeq p1 p2 p3 := by
  unfold FINSEQ_5.cutBefore
  rw [th23 h13 h23]
  exact FINSEQ_1.th58 (FINSEQ_1.tripleSeq_isFinSequence p1 p2 p3) three_nat ((triple_spec p1 p2 p3).1.symm ▸ le_refl_nat three_nat)

/-- `FINSEQ_6:52`: `<*p*> :- p = <*p*> ∧ <*p*> -: p = <*p*>`. -/
theorem th52 (p : TarskiSet.{u}) :
    FINSEQ_5.cutAfter (FINSEQ_1.singletonSeq p) p = FINSEQ_1.singletonSeq p ∧
    FINSEQ_5.cutBefore (FINSEQ_1.singletonSeq p) p = FINSEQ_1.singletonSeq p := by
  have hne : FINSEQ_1.singletonSeq p ≠ ∅ := FINSEQ_1.singletonSeq_nonempty p
  have h44 := th44 (FINSEQ_1.singletonSeq_isFinSequence p) hne (single_spec p).2
  exact ⟨h44.2, h44.1⟩

/-- `FINSEQ_6:53`: `p1 ≠ p2 → <*p1, p2*> :- p2 = <*p2*>`. -/
theorem th53 {p1 p2 : TarskiSet.{u}} (hne : p1 ≠ p2) :
    FINSEQ_5.cutAfter (FINSEQ_1.pairSeq p1 p2) p2 = FINSEQ_1.singletonSeq p2 := by
  have hp := FINSEQ_1.pairSeq_isFinSequence p1 p2
  have hp2 : p2 ∈ RELAT_1.rng (FINSEQ_1.pairSeq p1 p2) := by
    have h2 : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.pairSeq p1 p2) :=
      (mem_dom_iff hp).mpr ⟨two_nat, one_lt_two.1, (pair_spec p1 p2).1.symm ▸ le_refl_nat two_nat⟩
    exact (FUNCT_1.def3 hp.1.2).mpr ⟨CARD_1.num2, h2, (pair_spec p1 p2).2.2.symm⟩
  rw [th41 hp hp2, th33 hne]
  exact (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence p2)).1

/-- `FINSEQ_6:54`: `p1 ≠ p2 → <*p1, p2, p3*> :- p2 = <*p2, p3*>`. -/
theorem th54 {p1 p2 p3 : TarskiSet.{u}} (hne : p1 ≠ p2) :
    FINSEQ_5.cutAfter (FINSEQ_1.tripleSeq p1 p2 p3) p2 = FINSEQ_1.pairSeq p2 p3 := by
  have ht := FINSEQ_1.tripleSeq_isFinSequence p1 p2 p3
  have hp2 : p2 ∈ RELAT_1.rng (FINSEQ_1.tripleSeq p1 p2 p3) := by
    have h2 : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq p1 p2 p3) :=
      (mem_dom_iff ht).mpr ⟨two_nat, one_lt_two.1, (triple_spec p1 p2 p3).1.symm ▸ two_lt_three.1⟩
    exact (FUNCT_1.def3 ht.1.2).mpr ⟨CARD_1.num2, h2, (triple_spec p1 p2 p3).2.2.1.symm⟩
  rw [th41 ht hp2, th30 hne]; rfl

/-- `FINSEQ_6:55`: `p1 ≠ p3 ∧ p2 ≠ p3 → <*p1, p2, p3*> :- p3 = <*p3*>`. -/
theorem th55 {p1 p2 p3 : TarskiSet.{u}} (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) :
    FINSEQ_5.cutAfter (FINSEQ_1.tripleSeq p1 p2 p3) p3 = FINSEQ_1.singletonSeq p3 := by
  have ht := FINSEQ_1.tripleSeq_isFinSequence p1 p2 p3
  have hp3 : p3 ∈ RELAT_1.rng (FINSEQ_1.tripleSeq p1 p2 p3) := by
    have h3 : CARD_1.num3 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq p1 p2 p3) :=
      (mem_dom_iff ht).mpr ⟨three_nat, one_lt_three.1, (triple_spec p1 p2 p3).1.symm ▸ le_refl_nat three_nat⟩
    exact (FUNCT_1.def3 ht.1.2).mpr ⟨CARD_1.num3, h3, (triple_spec p1 p2 p3).2.2.2.symm⟩
  rw [th41 ht hp3, th34 h13 h23]
  exact (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence p3)).1

/-- `FINSEQ_6:56`: `p ∈ rng f ∧ k < p..f → p..f = k + p..(f /^ k)`. -/
theorem th56 {f p k : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hk : ORDINAL1.isNatural k) (hp : p ∈ RELAT_1.rng f) (hlt : k <ᵉ FINSEQ_4.indexOf p f) :
    FINSEQ_4.indexOf p f = k +ᶜ FINSEQ_4.indexOf p (RFINSEQ.drop f k) := by
  have hlfN := FINSEQ_1.len_isNatural hf
  have hidxN := FINSEQ_4.def4_isNatural hf (x := p)
  have hidx_le := (FINSEQ_4.th21 hf hp).2
  have hk_le : k ≤ᵉ FINSEQ_1.len f := le_trans_nat hk hidxN hlfN hlt.1 hidx_le
  have hd := RFINSEQ.def1_pos hf hk hk_le
  let j := FINSEQ_4.indexOf p f -ᶜ k
  have hjN : ORDINAL1.isNatural j := sub_nat_of_le hidxN hk hlt.1
  have hj_add : k +ᶜ j = FINSEQ_4.indexOf p f := by
    rw [XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex hjN)]
    exact (XCMPLX_1.th27 (nat_isComplex hidxN) (nat_isComplex hk)).symm
  have h1j : FUNCT_3.one ≤ᵉ j := nat_pos_of_ne_zero hjN fun hj0 => by
    have h := hj_add
    rw [hj0, XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex zero_nat), zero_add_nat hk] at h
    exact hlt.2 h
  have hj_le : j ≤ᵉ FINSEQ_1.len (RFINSEQ.drop f k) := by
    rw [hd.1]
    exact (XREAL_1.th9 (nat_isReal hidxN) (nat_isReal hlfN) (nat_isReal hk)).mp hidx_le
  have hj_dom : j ∈ RELAT_1.dom (RFINSEQ.drop f k) := (mem_dom_iff (RFINSEQ.drop_isFinSequence f k)).mpr ⟨hjN, h1j, hj_le⟩
  have hval : FUNCT_1.apply (RFINSEQ.drop f k) j = p := by
    rw [hd.2 j hj_dom, XCMPLX_0.add_comm (nat_isComplex hjN) (nat_isComplex hk), hj_add]
    exact FINSEQ_4.th19 hf hp
  have hj_eq : FINSEQ_4.indexOf p (RFINSEQ.drop f k) = j := by
    suffices h : FINSEQ_4.indexOf (FUNCT_1.apply (RFINSEQ.drop f k) j) (RFINSEQ.drop f k) = j by
      rw [hval] at h; exact h
    refine th2 (RFINSEQ.drop_isFinSequence f k) hj_dom fun i hiN h1 hilt => ?_
    have hi_dom : i ∈ RELAT_1.dom (RFINSEQ.drop f k) :=
      (mem_dom_iff (RFINSEQ.drop_isFinSequence f k)).mpr ⟨hiN, h1, le_trans_nat hiN hjN (FINSEQ_1.len_isNatural (RFINSEQ.drop_isFinSequence f k)) hilt.1 hj_le⟩
    rw [hd.2 i hi_dom, hval]
    have hik_lt : i +ᶜ k <ᵉ FINSEQ_4.indexOf p f := by
      rw [← hj_add, XCMPLX_0.add_comm (nat_isComplex hiN) (nat_isComplex hk)]
      exact (add_lt_add_left_iff_nat hk hiN hjN).mpr hilt
    have hik_dom : i +ᶜ k ∈ RELAT_1.dom f := (mem_dom_iff hf).mpr
      ⟨NAT_1.add_isNatural hiN hk, le_trans_nat one_nat hiN (NAT_1.add_isNatural hiN hk) h1 (NAT_1.th11 hiN hk),
       le_trans_nat (NAT_1.add_isNatural hiN hk) hidxN hlfN hik_lt.1 hidx_le⟩
    exact FINSEQ_4.th24 hf (NAT_1.add_isNatural hiN hk) hik_dom hik_lt
  rw [hj_eq, hj_add]

/-- `FINSEQ_6:57`: `p ∈ rng f ∧ k < p..f → p ∈ rng (f /^ k)`. -/
theorem th57 {f p k : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hk : ORDINAL1.isNatural k) (hp : p ∈ RELAT_1.rng f) (hlt : k <ᵉ FINSEQ_4.indexOf p f) :
    p ∈ RELAT_1.rng (RFINSEQ.drop f k) := by
  have hlfN := FINSEQ_1.len_isNatural hf
  have hidxN := FINSEQ_4.def4_isNatural hf (x := p)
  have hidx_le := (FINSEQ_4.th21 hf hp).2
  have hd := RFINSEQ.def1_pos hf hk (le_trans_nat hk hidxN hlfN hlt.1 hidx_le)
  let j := FINSEQ_4.indexOf p f -ᶜ k
  have hjN : ORDINAL1.isNatural j := sub_nat_of_le hidxN hk hlt.1
  have hj_add : k +ᶜ j = FINSEQ_4.indexOf p f := by
    rw [XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex hjN)]
    exact (XCMPLX_1.th27 (nat_isComplex hidxN) (nat_isComplex hk)).symm
  have h1j : FUNCT_3.one ≤ᵉ j := nat_pos_of_ne_zero hjN fun hj0 => by
    have h := hj_add
    rw [hj0, XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex zero_nat), zero_add_nat hk] at h
    exact hlt.2 h
  have hj_dom : j ∈ RELAT_1.dom (RFINSEQ.drop f k) :=
    (mem_dom_iff (RFINSEQ.drop_isFinSequence f k)).mpr
      ⟨hjN, h1j, by rw [hd.1]; exact (XREAL_1.th9 (nat_isReal hidxN) (nat_isReal hlfN) (nat_isReal hk)).mp hidx_le⟩
  refine (FUNCT_1.def3 (RFINSEQ.drop_isFinSequence f k).1.2).mpr ⟨j, hj_dom, ?_⟩
  rw [hd.2 j hj_dom, XCMPLX_0.add_comm (nat_isComplex hjN) (nat_isComplex hk), hj_add, FINSEQ_4.th19 hf hp]

/-- `FINSEQ_6:58`: `k < i ∧ i ∈ dom f → f/.i ∈ rng (f /^ k)`. -/
theorem th58 {f k i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hk : ORDINAL1.isNatural k) (hi : i ∈ RELAT_1.dom f) (hlt : k <ᵉ i) :
    PARTFUN1.apply_at f i ∈ RELAT_1.rng (RFINSEQ.drop f k) := by
  obtain ⟨hiN, _, hile⟩ := (mem_dom_iff hf).mp hi
  have hlfN := FINSEQ_1.len_isNatural hf
  have hd := RFINSEQ.def1_pos hf hk (le_trans_nat hk hiN hlfN hlt.1 hile)
  let j := i -ᶜ k
  have hjN : ORDINAL1.isNatural j := sub_nat_of_le hiN hk hlt.1
  have hj_add : k +ᶜ j = i := by
    rw [XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex hjN)]
    exact (XCMPLX_1.th27 (nat_isComplex hiN) (nat_isComplex hk)).symm
  have h1j : FUNCT_3.one ≤ᵉ j := nat_pos_of_ne_zero hjN fun hj0 => by
    have h := hj_add
    rw [hj0, XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex zero_nat), zero_add_nat hk] at h
    exact hlt.2 h
  have hj_dom : j ∈ RELAT_1.dom (RFINSEQ.drop f k) :=
    (mem_dom_iff (RFINSEQ.drop_isFinSequence f k)).mpr
      ⟨hjN, h1j, by rw [hd.1]; exact (XREAL_1.th9 (nat_isReal hiN) (nat_isReal hlfN) (nat_isReal hk)).mp hile⟩
  refine (FUNCT_1.def3 (RFINSEQ.drop_isFinSequence f k).1.2).mpr ⟨j, hj_dom, ?_⟩
  rw [hd.2 j hj_dom, XCMPLX_0.add_comm (nat_isComplex hjN) (nat_isComplex hk), hj_add]; rfl

/-- `FINSEQ_6:59`: `p ∈ rng f ∧ k < p..f → (f /^ k) -: p = (f -: p) /^ k`. -/
theorem th59 {f p k : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hk : ORDINAL1.isNatural k) (hp : p ∈ RELAT_1.rng f) (hlt : k <ᵉ FINSEQ_4.indexOf p f) :
    FINSEQ_5.cutBefore (RFINSEQ.drop f k) p = RFINSEQ.drop (FINSEQ_5.cutBefore f p) k := by
  have h56 := th56 hf hk hp hlt
  have hidxN := FINSEQ_4.def4_isNatural hf (x := p)
  have hidx_dN := FINSEQ_4.def4_isNatural (RFINSEQ.drop_isFinSequence f k) (x := p)
  have hsub_eq : FINSEQ_4.indexOf p (RFINSEQ.drop f k) = FINSEQ_4.indexOf p f -ᶜ k := by
    rw [h56, XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex hidx_dN),
        ← XCMPLX_1.th26 (nat_isComplex hidx_dN) (nat_isComplex hk)]
  have hsub_plus : XREAL_0.subPlus (FINSEQ_4.indexOf p f) k = FINSEQ_4.indexOf p f -ᶜ k := by
    rw [XREAL_0.def2, ite_eq_left (XREAL_1.th48 (nat_isReal hk) (nat_isReal hidxN) hlt.1)]
  unfold FINSEQ_5.cutBefore
  rw [hsub_eq, ← hsub_plus]
  exact FINSEQ_5.th80 hf hk hidxN

/-- `FINSEQ_6:60`: `p ∈ rng f ∧ p..f ≠ 1 → (f /^ 1) -: p = (f -: p) /^ 1`. -/
theorem th60 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hp : p ∈ RELAT_1.rng f) (hne1 : FINSEQ_4.indexOf p f ≠ FUNCT_3.one) :
    FINSEQ_5.cutBefore (RFINSEQ.drop f FUNCT_3.one) p = RFINSEQ.drop (FINSEQ_5.cutBefore f p) FUNCT_3.one :=
  th59 hf one_nat hp ⟨(FINSEQ_4.th21 hf hp).1, fun h => hne1 h.symm⟩

/-- `FINSEQ_6:61`: `p ∈ rng (f :- p)`. -/
theorem th61 {f : TarskiSet.{u}} (_hf : FINSEQ_1.isFinSequence f) (p : TarskiSet.{u}) :
    p ∈ RELAT_1.rng (FINSEQ_5.cutAfter f p) := by
  unfold FINSEQ_5.cutAfter
  rw [FINSEQ_1.th31 (FINSEQ_1.singletonSeq_isFinSequence p) (RFINSEQ.drop_isFinSequence f _)]
  exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (single_mem_rng p))

/-- `FINSEQ_6:62`: `x ∈ rng f ∧ p ∈ rng f ∧ p..f ≤ x..f → x ∈ rng (f :- p)`. -/
theorem th62 {f x p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hx : x ∈ RELAT_1.rng f) (hp : p ∈ RELAT_1.rng f)
    (hle : FINSEQ_4.indexOf p f ≤ᵉ FINSEQ_4.indexOf x f) :
    x ∈ RELAT_1.rng (FINSEQ_5.cutAfter f p) := by
  by_cases heq : FINSEQ_4.indexOf p f = FINSEQ_4.indexOf x f
  · have hxp : x = p := by
      rw [← FINSEQ_4.th19 hf hx, ← heq, FINSEQ_4.th19 hf hp]
    rw [hxp]; exact th61 hf p
  · unfold FINSEQ_5.cutAfter
    rw [FINSEQ_1.th31 (FINSEQ_1.singletonSeq_isFinSequence p) (RFINSEQ.drop_isFinSequence f _)]
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr (th57 hf (FINSEQ_4.def4_isNatural hf) hx ⟨hle, heq⟩))

/-- `FINSEQ_6:63`: `p ∈ rng f ∧ p..f ≤ k ∧ k ≤ len f → f/.k ∈ rng (f :- p)`. -/
theorem th63 {f p k : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hk : ORDINAL1.isNatural k) (hp : p ∈ RELAT_1.rng f)
    (hle1 : FINSEQ_4.indexOf p f ≤ᵉ k) (hle2 : k ≤ᵉ FINSEQ_1.len f) :
    PARTFUN1.apply_at f k ∈ RELAT_1.rng (FINSEQ_5.cutAfter f p) := by
  by_cases heq : FINSEQ_4.indexOf p f = k
  · rw [← heq, FINSEQ_5.th38 hf hp]; exact th61 hf p
  · unfold FINSEQ_5.cutAfter
    rw [FINSEQ_1.th31 (FINSEQ_1.singletonSeq_isFinSequence p) (RFINSEQ.drop_isFinSequence f _)]
    have hk_dom : k ∈ RELAT_1.dom f := (mem_dom_iff hf).mpr
      ⟨hk, le_trans_nat one_nat (FINSEQ_4.def4_isNatural hf) hk (FINSEQ_4.th21 hf hp).1 hle1, hle2⟩
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr (th58 hf (FINSEQ_4.def4_isNatural hf) hk_dom ⟨hle1, heq⟩))

/-- `FINSEQ_6:64`: `p ∈ rng f1 → (f1 ^ f2) :- p = (f1 :- p) ^ f2`. -/
theorem th64 {f1 f2 p : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2)
    (hp : p ∈ RELAT_1.rng f1) :
    FINSEQ_5.cutAfter (f1 ^ᶠ f2) p = (FINSEQ_5.cutAfter f1 p) ^ᶠ f2 := by
  have hp_cat : p ∈ RELAT_1.rng (f1 ^ᶠ f2) := by
    rw [FINSEQ_1.th31 hf1 hf2]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hp)
  rw [th41 (FINSEQ_1.concat_isFinSequence hf1 hf2) hp_cat, th41 hf1 hp, th8 hf1 hf2 hp]
  exact (FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence p) (FINSEQ_4.suffixAfter_isFinSequence hf1 hp) hf2).symm

/-- `FINSEQ_6:65`: `p ∈ rng f2 \ rng f1 → (f1 ^ f2) :- p = f2 :- p`. -/
theorem th65 {f1 f2 p : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2)
    (hp : p ∈ RELAT_1.rng f2 \ RELAT_1.rng f1) :
    FINSEQ_5.cutAfter (f1 ^ᶠ f2) p = FINSEQ_5.cutAfter f2 p := by
  obtain ⟨hp2, _⟩ := (XBOOLE_0.def5 _ _ _).mp hp
  have hp_cat : p ∈ RELAT_1.rng (f1 ^ᶠ f2) := by
    rw [FINSEQ_1.th31 hf1 hf2]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hp2)
  rw [th41 (FINSEQ_1.concat_isFinSequence hf1 hf2) hp_cat, th41 hf2 hp2, th9 hf1 hf2 hp]

/-- `FINSEQ_6:66`: `p ∈ rng f1 → (f1 ^ f2) -: p = f1 -: p`. -/
theorem th66 {f1 f2 p : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2)
    (hp : p ∈ RELAT_1.rng f1) :
    FINSEQ_5.cutBefore (f1 ^ᶠ f2) p = FINSEQ_5.cutBefore f1 p := by
  have hp_cat : p ∈ RELAT_1.rng (f1 ^ᶠ f2) := by
    rw [FINSEQ_1.th31 hf1 hf2]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hp)
  rw [th40 (FINSEQ_1.concat_isFinSequence hf1 hf2) hp_cat, th40 hf1 hp, th12 hf1 hf2 hp]

/-- `FINSEQ_6:67`: `p ∈ rng f2 \ rng f1 → (f1 ^ f2) -: p = f1 ^ (f2 -: p)`. -/
theorem th67 {f1 f2 p : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2)
    (hp : p ∈ RELAT_1.rng f2 \ RELAT_1.rng f1) :
    FINSEQ_5.cutBefore (f1 ^ᶠ f2) p = f1 ^ᶠ (FINSEQ_5.cutBefore f2 p) := by
  obtain ⟨hp2, _⟩ := (XBOOLE_0.def5 _ _ _).mp hp
  have hp_cat : p ∈ RELAT_1.rng (f1 ^ᶠ f2) := by
    rw [FINSEQ_1.th31 hf1 hf2]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hp2)
  rw [th40 (FINSEQ_1.concat_isFinSequence hf1 hf2) hp_cat, th40 hf2 hp2, th15 hf1 hf2 hp]
  exact FINSEQ_1.th32 hf1 (FINSEQ_4.prefixBefore_isFinSequence hf2 hp2) (FINSEQ_1.singletonSeq_isFinSequence p)

/-- `FINSEQ_6:68`: `(f :- p) :- p = f :- p`. -/
theorem th68 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (p : TarskiSet.{u}) :
    FINSEQ_5.cutAfter (FINSEQ_5.cutAfter f p) p = FINSEQ_5.cutAfter f p := by
  have hca := cutAfter_isFinSequence hf (p := p)
  have hne : FINSEQ_5.cutAfter f p ≠ ∅ := fun h0 =>
    ((XBOOLE_0.empty_iff p).mp (RELAT_1.th38.2 ▸ h0 ▸ th61 hf p)).elim
  exact (th44 hca hne (FINSEQ_5.th53 f p)).2

/-- `FINSEQ_6:69`: `p1 ∈ rng f ∧ p2 ∈ rng f \ rng (f -: p1) → f |-- p2 = (f |-- p1) |-- p2`. -/
theorem th69 {f p1 p2 : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hp1 : p1 ∈ RELAT_1.rng f) (hp2 : p2 ∈ RELAT_1.rng f \ RELAT_1.rng (FINSEQ_5.cutBefore f p1)) :
    FINSEQ_4.suffixAfter f p2 = FINSEQ_4.suffixAfter (FINSEQ_4.suffixAfter f p1) p2 := by
  obtain ⟨hp2_f, hnp2_cb⟩ := (XBOOLE_0.def5 _ _ _).mp hp2
  have hdecomp : f = (FINSEQ_5.cutBefore f p1) ^ᶠ (FINSEQ_4.suffixAfter f p1) := by
    rw [th40 hf hp1]; exact FINSEQ_4.th51 hf hp1
  have hp2_sa : p2 ∈ RELAT_1.rng (FINSEQ_4.suffixAfter f p1) := by
    have h := hp2_f
    rw [hdecomp, FINSEQ_1.th31 (cutBefore_isFinSequence hf) (FINSEQ_4.suffixAfter_isFinSequence hf hp1),
        XBOOLE_0.def3] at h
    exact h.resolve_left hnp2_cb
  have h9 := th9 (cutBefore_isFinSequence hf (p := p1)) (FINSEQ_4.suffixAfter_isFinSequence hf hp1)
    ((XBOOLE_0.def5 _ _ _).mpr ⟨hp2_sa, hnp2_cb⟩)
  rw [← hdecomp] at h9; exact h9

/-- `FINSEQ_6:70`: `p ∈ rng f → rng f = rng (f -: p) ∪ rng (f :- p)`. -/
theorem th70 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hp : p ∈ RELAT_1.rng f) :
    RELAT_1.rng f = RELAT_1.rng (FINSEQ_5.cutBefore f p) ∪ RELAT_1.rng (FINSEQ_5.cutAfter f p) := by
  refine TARSKI.extensionality fun x => ?_
  rw [XBOOLE_0.def3]
  constructor
  · intro hx
    rcases XXREAL_0.le_connected (nat_isExtReal (FINSEQ_4.def4_isNatural hf (x := x)))
        (nat_isExtReal (FINSEQ_4.def4_isNatural hf (x := p))) with hle | hge
    · exact Or.inl (FINSEQ_5.th46 hf hx hp hle)
    · exact Or.inr (th62 hf hx hp hge)
  · rintro (h1 | h2)
    · exact FINSEQ_5.th48 hf _ h1
    · unfold FINSEQ_5.cutAfter at h2
      rw [FINSEQ_1.th31 (FINSEQ_1.singletonSeq_isFinSequence p) (RFINSEQ.drop_isFinSequence f _), XBOOLE_0.def3] at h2
      rcases h2 with hs | hd
      · have hxp : x = p := by
          obtain ⟨i, hi, heq⟩ := (FUNCT_1.def3 (FINSEQ_1.singletonSeq_isFinSequence p).1.2).mp hs
          obtain ⟨hiN, h1, hle⟩ := (mem_dom_iff (FINSEQ_1.singletonSeq_isFinSequence p)).mp hi
          rw [(single_spec p).1] at hle
          have hi1 := le_antisymm_nat hiN one_nat hle h1
          rw [hi1, (single_spec p).2] at heq; exact heq
        exact hxp ▸ hp
      · exact FINSEQ_5.th33 hf (FINSEQ_4.def4_isNatural hf) _ hd

/-- `FINSEQ_6:71`: `p1 ∈ rng f ∧ p2 ∈ rng f \ rng (f -: p1) → (f :- p1) :- p2 = f :- p2`. -/
theorem th71 {f p1 p2 : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hp1 : p1 ∈ RELAT_1.rng f) (hp2 : p2 ∈ RELAT_1.rng f \ RELAT_1.rng (FINSEQ_5.cutBefore f p1)) :
    FINSEQ_5.cutAfter (FINSEQ_5.cutAfter f p1) p2 = FINSEQ_5.cutAfter f p2 := by
  obtain ⟨hp2_f, hnp2_cb⟩ := (XBOOLE_0.def5 _ _ _).mp hp2
  have hp1_in_cb : p1 ∈ RELAT_1.rng (FINSEQ_5.cutBefore f p1) :=
    FINSEQ_5.th46 hf hp1 hp1 (le_refl_nat (FINSEQ_4.def4_isNatural hf))
  have hne : p2 ≠ p1 := fun h => hnp2_cb (h ▸ hp1_in_cb)
  have hdecomp : f = (FINSEQ_5.cutBefore f p1) ^ᶠ (FINSEQ_4.suffixAfter f p1) := by
    rw [th40 hf hp1]; exact FINSEQ_4.th51 hf hp1
  have hp2_sa : p2 ∈ RELAT_1.rng (FINSEQ_4.suffixAfter f p1) := by
    have h := hp2_f
    rw [hdecomp, FINSEQ_1.th31 (cutBefore_isFinSequence hf) (FINSEQ_4.suffixAfter_isFinSequence hf hp1),
        XBOOLE_0.def3] at h
    exact h.resolve_left hnp2_cb
  have hnp2_s1 : p2 ∉ RELAT_1.rng (FINSEQ_1.singletonSeq p1) := fun hs => by
    obtain ⟨i, hi, heq⟩ := (FUNCT_1.def3 (FINSEQ_1.singletonSeq_isFinSequence p1).1.2).mp hs
    obtain ⟨hiN, h1, hle⟩ := (mem_dom_iff (FINSEQ_1.singletonSeq_isFinSequence p1)).mp hi
    rw [(single_spec p1).1] at hle
    have hi1 := le_antisymm_nat hiN one_nat hle h1
    rw [hi1, (single_spec p1).2] at heq; exact hne heq
  rw [th41 hf hp1, th65 (FINSEQ_1.singletonSeq_isFinSequence p1) (FINSEQ_4.suffixAfter_isFinSequence hf hp1)
        ((XBOOLE_0.def5 _ _ _).mpr ⟨hp2_sa, hnp2_s1⟩),
      th41 (FINSEQ_4.suffixAfter_isFinSequence hf hp1) hp2_sa, ← th69 hf hp1 hp2, ← th41 hf hp2_f]

/-- `FINSEQ_6:72`: `p ∈ rng f → p .. (f -: p) = p .. f`. -/
theorem th72 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hp : p ∈ RELAT_1.rng f) :
    FINSEQ_4.indexOf p (FINSEQ_5.cutBefore f p) = FINSEQ_4.indexOf p f := by
  have hdecomp : f = (FINSEQ_5.cutBefore f p) ^ᶠ (FINSEQ_4.suffixAfter f p) := by
    rw [th40 hf hp]; exact FINSEQ_4.th51 hf hp
  have hp_cb : p ∈ RELAT_1.rng (FINSEQ_5.cutBefore f p) :=
    FINSEQ_5.th46 hf hp hp (le_refl_nat (FINSEQ_4.def4_isNatural hf))
  have h6 := th6 (cutBefore_isFinSequence hf (p := p)) (FINSEQ_4.suffixAfter_isFinSequence hf hp) hp_cb
  rw [← hdecomp] at h6; exact h6.symm

/-- `FINSEQ_6:73`: `(f | i) | i = f | i`. -/
theorem th73 {f i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hi : ORDINAL1.isNatural i) :
    FINSEQ_1.cut (FINSEQ_1.cut f i) i = FINSEQ_1.cut f i := by
  refine finseq_ext (cut_isFinSequence (cut_isFinSequence hf hi) hi) (cut_isFinSequence hf hi)
    (by
      have hle : FINSEQ_1.len (FINSEQ_1.cut f i) ≤ᵉ i := by
        by_cases h : i ≤ᵉ FINSEQ_1.len f
        · rw [cut_len hf hi h]; exact le_refl_nat hi
        · have hge := (XXREAL_0.le_connected (nat_isExtReal hi) (nat_isExtReal (FINSEQ_1.len_isNatural hf))).resolve_left h
          rw [FINSEQ_1.th58 hf hi hge]; exact hge
      rw [FINSEQ_1.th58 (cut_isFinSequence hf hi) hi hle])
    fun k hkN h1 hkle => by
      have hk_dom : k ∈ RELAT_1.dom (FINSEQ_1.cut (FINSEQ_1.cut f i) i) :=
        (mem_dom_iff (cut_isFinSequence (cut_isFinSequence hf hi) hi)).mpr ⟨hkN, h1, hkle⟩
      exact cut_apply (cut_isFinSequence hf hi) hk_dom

/-- `FINSEQ_6:74`: `p ∈ rng f → (f -: p) -: p = f -: p`. -/
theorem th74 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hp : p ∈ RELAT_1.rng f) :
    FINSEQ_5.cutBefore (FINSEQ_5.cutBefore f p) p = FINSEQ_5.cutBefore f p := by
  show FINSEQ_1.cut (FINSEQ_5.cutBefore f p) (FINSEQ_4.indexOf p (FINSEQ_5.cutBefore f p)) = FINSEQ_5.cutBefore f p
  rw [th72 hf hp]
  exact th73 hf (FINSEQ_4.def4_isNatural hf)

/-- `FINSEQ_6:75`: `p1 ∈ rng f ∧ p2 ∈ rng (f -: p1) → (f -: p1) -: p2 = f -: p2`. -/
theorem th75 {f p1 p2 : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hp1 : p1 ∈ RELAT_1.rng f) (hp2 : p2 ∈ RELAT_1.rng (FINSEQ_5.cutBefore f p1)) :
    FINSEQ_5.cutBefore (FINSEQ_5.cutBefore f p1) p2 = FINSEQ_5.cutBefore f p2 := by
  have hdecomp : f = (FINSEQ_5.cutBefore f p1) ^ᶠ (FINSEQ_4.suffixAfter f p1) := by
    rw [th40 hf hp1]; exact FINSEQ_4.th51 hf hp1
  have h66 := th66 (cutBefore_isFinSequence hf (p := p1)) (FINSEQ_4.suffixAfter_isFinSequence hf hp1) hp2
  rw [← hdecomp] at h66; exact h66.symm

/-- `FINSEQ_6:76`: `p ∈ rng f → (f -: p) ^ ((f :- p) /^ 1) = f`. -/
theorem th76 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hp : p ∈ RELAT_1.rng f) :
    (FINSEQ_5.cutBefore f p) ^ᶠ (RFINSEQ.drop (FINSEQ_5.cutAfter f p) FUNCT_3.one) = f := by
  rw [th41 hf hp, th45 (FINSEQ_4.suffixAfter_isFinSequence hf hp) p, th40 hf hp]
  exact (FINSEQ_4.th51 hf hp).symm

/-- `FINSEQ_6:77`: `f1 ≠ ∅ → (f1 ^ f2) /^ 1 = (f1 /^ 1) ^ f2`. -/
theorem th77 {f1 f2 : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2) (hne : f1 ≠ ∅) :
    RFINSEQ.drop (f1 ^ᶠ f2) FUNCT_3.one = (RFINSEQ.drop f1 FUNCT_3.one) ^ᶠ f2 := by
  have hdecomp := FINSEQ_5.th29 hf1 hne
  have hcat_eq : f1 ^ᶠ f2 = (FINSEQ_1.singletonSeq (PARTFUN1.apply_at f1 FUNCT_3.one)) ^ᶠ ((RFINSEQ.drop f1 FUNCT_3.one) ^ᶠ f2) := by
    rw [← FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence _) (RFINSEQ.drop_isFinSequence f1 _) hf2, ← hdecomp]
  rw [hcat_eq]
  exact th45 (FINSEQ_1.concat_isFinSequence (RFINSEQ.drop_isFinSequence f1 _) hf2) _

/-- `FINSEQ_6:78`: `p2 ∈ rng f ∧ p2..f ≠ 1 → p2 ∈ rng (f /^ 1)`. -/
theorem th78 {f p2 : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hp2 : p2 ∈ RELAT_1.rng f) (hne1 : FINSEQ_4.indexOf p2 f ≠ FUNCT_3.one) :
    p2 ∈ RELAT_1.rng (RFINSEQ.drop f FUNCT_3.one) :=
  th57 hf one_nat hp2 ⟨(FINSEQ_4.th21 hf hp2).1, fun h => hne1 h.symm⟩

/-- `FINSEQ_6:79`: `p .. (f :- p) = 1`. -/
theorem th79 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (p : TarskiSet.{u}) :
    FINSEQ_4.indexOf p (FINSEQ_5.cutAfter f p) = FUNCT_3.one := by
  have hca := cutAfter_isFinSequence hf (p := p)
  have hne : FINSEQ_5.cutAfter f p ≠ ∅ := fun h0 =>
    ((XBOOLE_0.empty_iff p).mp (RELAT_1.th38.2 ▸ h0 ▸ th61 hf p)).elim
  have h := th43 hca hne
  rw [FINSEQ_5.th53 f p] at h; exact h

/-- `FINSEQ_6:80`: `(<*> D) /^ k = <*> D`. -/
theorem th80 (D : TarskiSet.{u}) {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    RFINSEQ.drop (FINSEQ_1.emptySeq D) k = FINSEQ_1.emptySeq D :=
  FINSEQ_5.th32 FINSEQ_1.empty_isFinSequence hk (FINSEQ_1.len_empty.symm ▸ NAT_1.th2 hk)

/-- `FINSEQ_6:81`: `f /^ (i + k) = (f /^ i) /^ k`. -/
theorem th81 {f i k : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hi : ORDINAL1.isNatural i) (hk : ORDINAL1.isNatural k) :
    RFINSEQ.drop f (i +ᶜ k) = RFINSEQ.drop (RFINSEQ.drop f i) k := by
  have hlfN := FINSEQ_1.len_isNatural hf
  have hikN := NAT_1.add_isNatural hi hk
  by_cases hle : i +ᶜ k ≤ᵉ FINSEQ_1.len f
  · have hi_le : i ≤ᵉ FINSEQ_1.len f := le_trans_nat hi hikN hlfN (NAT_1.th11 hi hk) hle
    have hdi := RFINSEQ.def1_pos hf hi hi_le
    have hdiN := FINSEQ_1.len_isNatural (RFINSEQ.drop_isFinSequence f i)
    have hk_le : k ≤ᵉ FINSEQ_1.len (RFINSEQ.drop f i) := by
      rw [hdi.1]
      have h := (XREAL_1.th9 (nat_isReal hikN) (nat_isReal hlfN) (nat_isReal hi)).mp hle
      rw [XCMPLX_0.add_comm (nat_isComplex hi) (nat_isComplex hk), ← XCMPLX_1.th26 (nat_isComplex hk) (nat_isComplex hi)] at h
      exact h
    have hdik := RFINSEQ.def1_pos hf hikN hle
    have hdk := RFINSEQ.def1_pos (RFINSEQ.drop_isFinSequence f i) hk hk_le
    have hlen : FINSEQ_1.len (RFINSEQ.drop f (i +ᶜ k)) = FINSEQ_1.len (RFINSEQ.drop (RFINSEQ.drop f i) k) := by
      rw [hdik.1, hdk.1, hdi.1]
      exact XCMPLX_1.th36 (nat_isComplex hlfN) (nat_isComplex hi) (nat_isComplex hk)
    refine finseq_ext (RFINSEQ.drop_isFinSequence _ _) (RFINSEQ.drop_isFinSequence _ _) hlen fun m hmN h1 hmle => ?_
    have hm_lhs : m ∈ RELAT_1.dom (RFINSEQ.drop f (i +ᶜ k)) :=
      (mem_dom_iff (RFINSEQ.drop_isFinSequence _ _)).mpr ⟨hmN, h1, hmle⟩
    have hm_rhs : m ∈ RELAT_1.dom (RFINSEQ.drop (RFINSEQ.drop f i) k) :=
      (mem_dom_iff (RFINSEQ.drop_isFinSequence _ _)).mpr ⟨hmN, h1, hlen ▸ hmle⟩
    have hmk_dom : m +ᶜ k ∈ RELAT_1.dom (RFINSEQ.drop f i) := by
      refine (mem_dom_iff (RFINSEQ.drop_isFinSequence f i)).mpr
        ⟨NAT_1.add_isNatural hmN hk, le_trans_nat one_nat hmN (NAT_1.add_isNatural hmN hk) h1 (NAT_1.th11 hmN hk), ?_⟩
      rw [hlen, hdk.1] at hmle
      have hadd := add_le_add_left_nat hk hmN (sub_nat_of_le hdiN hk hk_le) hmle
      rw [XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex hmN),
          XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex (sub_nat_of_le hdiN hk hk_le)),
          ← XCMPLX_1.th27 (nat_isComplex hdiN) (nat_isComplex hk)] at hadd
      exact hadd
    rw [hdik.2 m hm_lhs, hdk.2 m hm_rhs, hdi.2 (m +ᶜ k) hmk_dom]
    have hshift : m +ᶜ (i +ᶜ k) = (m +ᶜ k) +ᶜ i := by
      rw [XCMPLX_0.add_comm (nat_isComplex hi) (nat_isComplex hk),
          XCMPLX_1.th1 (nat_isComplex hmN) (nat_isComplex hk) (nat_isComplex hi)]
    rw [hshift]
  · have hge : FINSEQ_1.len f ≤ᵉ i +ᶜ k :=
      (XXREAL_0.le_connected (nat_isExtReal hikN) (nat_isExtReal hlfN)).resolve_left hle
    rw [FINSEQ_5.th32 hf hikN hge]
    by_cases hi_le : i ≤ᵉ FINSEQ_1.len f
    · have hdi := RFINSEQ.def1_pos hf hi hi_le
      refine (FINSEQ_5.th32 (RFINSEQ.drop_isFinSequence f i) hk ?_).symm
      rw [hdi.1]
      have h := (XREAL_1.th9 (nat_isReal hlfN) (nat_isReal hikN) (nat_isReal hi)).mp hge
      rw [XCMPLX_0.add_comm (nat_isComplex hi) (nat_isComplex hk), ← XCMPLX_1.th26 (nat_isComplex hk) (nat_isComplex hi)] at h
      exact h
    · have hige : FINSEQ_1.len f ≤ᵉ i :=
        (XXREAL_0.le_connected (nat_isExtReal hi) (nat_isExtReal hlfN)).resolve_left hi_le
      rw [FINSEQ_5.th32 hf hi hige]
      exact (FINSEQ_5.th32 FINSEQ_1.empty_isFinSequence hk (FINSEQ_1.len_empty.symm ▸ NAT_1.th2 hk)).symm

/-- `FINSEQ_6:82`: `p ∈ rng f ∧ k < p..f → (f /^ k) :- p = f :- p`. -/
theorem th82 {f p k : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hk : ORDINAL1.isNatural k) (hp : p ∈ RELAT_1.rng f) (hlt : k <ᵉ FINSEQ_4.indexOf p f) :
    FINSEQ_5.cutAfter (RFINSEQ.drop f k) p = FINSEQ_5.cutAfter f p := by
  unfold FINSEQ_5.cutAfter
  rw [← th81 hf hk (FINSEQ_4.def4_isNatural (RFINSEQ.drop_isFinSequence f k)), ← th56 hf hk hp hlt]

/-- `FINSEQ_6:83`: `p ∈ rng f ∧ p..f ≠ 1 → (f /^ 1) :- p = f :- p`. -/
theorem th83 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hp : p ∈ RELAT_1.rng f) (hne1 : FINSEQ_4.indexOf p f ≠ FUNCT_3.one) :
    FINSEQ_5.cutAfter (RFINSEQ.drop f FUNCT_3.one) p = FINSEQ_5.cutAfter f p :=
  th82 hf one_nat hp ⟨(FINSEQ_4.th21 hf hp).1, fun h => hne1 h.symm⟩

/-- `FINSEQ_6:84`: `i + k = len f → Rev (f /^ k) = (Rev f) | i`. -/
theorem th84 {f i k : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hi : ORDINAL1.isNatural i) (hk : ORDINAL1.isNatural k)
    (hsum : i +ᶜ k = FINSEQ_1.len f) :
    FINSEQ_5.Rev (RFINSEQ.drop f k) = FINSEQ_1.cut (FINSEQ_5.Rev f) i := by
  have hlfN := FINSEQ_1.len_isNatural hf
  have hrev := (FINSEQ_5.def3 hf).1
  have hdrop := RFINSEQ.drop_isFinSequence f k
  have hk_le : k ≤ᵉ FINSEQ_1.len f := by
    rw [← hsum, XCMPLX_0.add_comm (nat_isComplex hi) (nat_isComplex hk)]; exact NAT_1.th11 hk hi
  have hi_le : i ≤ᵉ FINSEQ_1.len (FINSEQ_5.Rev f) := by
    rw [rev_len hf, ← hsum]; exact NAT_1.th11 hi hk
  have hd := RFINSEQ.def1_pos hf hk hk_le
  have hlen_d : FINSEQ_1.len (RFINSEQ.drop f k) = i := by
    rw [hd.1, ← hsum, ← XCMPLX_1.th26 (nat_isComplex hi) (nat_isComplex hk)]
  have hlen_eq : FINSEQ_1.len (FINSEQ_5.Rev (RFINSEQ.drop f k)) = FINSEQ_1.len (FINSEQ_1.cut (FINSEQ_5.Rev f) i) := by
    rw [rev_len hdrop, hlen_d, cut_len hrev hi hi_le]
  refine finseq_ext (FINSEQ_5.def3 hdrop).1 (cut_isFinSequence hrev hi) hlen_eq fun m hmN h1 hmle => ?_
  rw [rev_len hdrop, hlen_d] at hmle
  have hm_dom_d : m ∈ RELAT_1.dom (RFINSEQ.drop f k) := (mem_dom_iff hdrop).mpr ⟨hmN, h1, hlen_d.symm ▸ hmle⟩
  have hm_dom_c : m ∈ RELAT_1.dom (FINSEQ_1.cut (FINSEQ_5.Rev f) i) :=
    (mem_dom_iff (cut_isFinSequence hrev hi)).mpr ⟨hmN, h1, (cut_len hrev hi hi_le).symm ▸ hmle⟩
  have hm_dom_f : m ∈ RELAT_1.dom f := (mem_dom_iff hf).mpr
    ⟨hmN, h1, le_trans_nat hmN hi hlfN hmle (rev_len hf ▸ hi_le)⟩
  rw [FINSEQ_5.th58 hdrop hm_dom_d, cut_apply hrev hm_dom_c, FINSEQ_5.th58 hf hm_dom_f]
  have hrev_m_dom := rev_idx_dom hdrop hm_dom_d
  rw [hd.2 _ hrev_m_dom, hlen_d]
  have hidx_eq : ((i -ᶜ m) +ᶜ FUNCT_3.one) +ᶜ k = (FINSEQ_1.len f -ᶜ m) +ᶜ FUNCT_3.one := by
    have hiC := nat_isComplex hi; have hmC := nat_isComplex hmN; have hkC := nat_isComplex hk; have h1C := nat_isComplex one_nat
    rw [← hsum, XCMPLX_1.th29 hiC hkC hmC,
        XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex hiC hmC) h1C,
        ← XCMPLX_1.th1 h1C (XCMPLX_0.sub_isComplex hiC hmC) hkC,
        XCMPLX_0.add_comm h1C (XCMPLX_0.add_isComplex (XCMPLX_0.sub_isComplex hiC hmC) hkC)]
  rw [hidx_eq]

/-- `FINSEQ_6:85`: `i + k = len f → Rev (f | k) = (Rev f) /^ i`. -/
theorem th85 {f i k : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hi : ORDINAL1.isNatural i) (hk : ORDINAL1.isNatural k)
    (hsum : i +ᶜ k = FINSEQ_1.len f) :
    FINSEQ_5.Rev (FINSEQ_1.cut f k) = RFINSEQ.drop (FINSEQ_5.Rev f) i := by
  have hrev := (FINSEQ_5.def3 hf).1
  have hsum' : k +ᶜ i = FINSEQ_1.len (FINSEQ_5.Rev f) := by
    rw [rev_len hf, XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex hi)]; exact hsum
  have h84 := th84 hrev hk hi hsum'
  rw [th25 hf] at h84
  have h := congrArg FINSEQ_5.Rev h84
  rw [th25 (RFINSEQ.drop_isFinSequence (FINSEQ_5.Rev f) i)] at h
  exact h.symm

/-- `FINSEQ_6:86`: `f just_once_values p → Rev (f |-- p) = (Rev f) -| p`. -/
theorem th86 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hjo : FINSEQ_4.justOnceValues f p) :
    FINSEQ_5.Rev (FINSEQ_4.suffixAfter f p) = FINSEQ_4.prefixBefore (FINSEQ_5.Rev f) p := by
  have h38 := th38 (FINSEQ_5.def3 hf).1 (th39 hf hjo)
  rw [th25 hf] at h38
  have h := congrArg FINSEQ_5.Rev h38
  rw [th25 (FINSEQ_4.prefixBefore_isFinSequence (FINSEQ_5.def3 hf).1 ((FINSEQ_5.th57 hf).2 ▸ ((FINSEQ_4.th28 hf).mp hjo).1))] at h
  exact h.symm

/-- `FINSEQ_6:87`: `f just_once_values p → Rev (f :- p) = (Rev f) -: p`. -/
theorem th87 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hjo : FINSEQ_4.justOnceValues f p) :
    FINSEQ_5.Rev (FINSEQ_5.cutAfter f p) = FINSEQ_5.cutBefore (FINSEQ_5.Rev f) p := by
  have hp : p ∈ RELAT_1.rng f := ((FINSEQ_4.th28 hf).mp hjo).1
  have hrev := (FINSEQ_5.def3 hf).1
  have hp_r : p ∈ RELAT_1.rng (FINSEQ_5.Rev f) := (FINSEQ_5.th57 hf).2 ▸ hp
  rw [th41 hf hp, th24 (FINSEQ_4.suffixAfter_isFinSequence hf hp) p, th86 hf hjo, ← th40 hrev hp_r]

/-- `FINSEQ_6:88`: `f just_once_values p → Rev (f -: p) = (Rev f) :- p`. -/
theorem th88 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hjo : FINSEQ_4.justOnceValues f p) :
    FINSEQ_5.Rev (FINSEQ_5.cutBefore f p) = FINSEQ_5.cutAfter (FINSEQ_5.Rev f) p := by
  have h87 := th87 (FINSEQ_5.def3 hf).1 (th39 hf hjo)
  rw [th25 hf] at h87
  have h := congrArg FINSEQ_5.Rev h87
  rw [th25 (cutAfter_isFinSequence (FINSEQ_5.def3 hf).1)] at h
  exact h.symm


-- ============================================================================
-- Section 3: Circular FinSequences & Rotate (Def1–Def2, registrations, th89–th107)
-- ============================================================================

/-- `FINSEQ_6:def 1` (`Def1`): a FinSequence `f` is circular iff `f/.1 = f/.(len f)`. -/
def isCircular (f : TarskiSet.{u}) : Prop :=
  PARTFUN1.apply_at f FUNCT_3.one = PARTFUN1.apply_at f (FINSEQ_1.len f)

/-- `FINSEQ_6:def 2` (`Def2`): `Rotate(f, p) = (f :- p) ^ ((f -: p) /^ 1)` if `p ∈ rng f`, else `f`. -/
noncomputable def Rotate (f p : TarskiSet.{u}) : TarskiSet.{u} :=
  if p ∈ RELAT_1.rng f
  then (FINSEQ_5.cutAfter f p) ^ᶠ (RFINSEQ.drop (FINSEQ_5.cutBefore f p) FUNCT_3.one)
  else f

theorem Rotate_isFinSequence {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSEQ_1.isFinSequence (Rotate f p) := by
  unfold Rotate
  split
  · exact FINSEQ_1.concat_isFinSequence (cutAfter_isFinSequence hf) (RFINSEQ.drop_isFinSequence _ _)
  · exact hf

theorem Rotate_isFinSequenceOf {D f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequenceOf D f) :
    FINSEQ_1.isFinSequenceOf D (Rotate f p) := by
  refine ⟨Rotate_isFinSequence hf.1, ?_⟩
  unfold Rotate
  split
  · rename_i hp
    rw [FINSEQ_1.th31 (cutAfter_isFinSequence hf.1) (RFINSEQ.drop_isFinSequence _ _)]
    intro y hy
    rcases (XBOOLE_0.def3 _ _ y).mp hy with h1 | h2
    · exact hf.2 y (by rw [th70 hf.1 hp]; exact (XBOOLE_0.def3 _ _ y).mpr (Or.inr h1))
    · exact hf.2 y (FINSEQ_5.th48 hf.1 y (FINSEQ_5.th33 (cutBefore_isFinSequence hf.1) one_nat y h2))
  · exact hf.2

/-- Registration: `Rotate(f, p)` is non-empty for non-empty `f`. -/
theorem Rotate_nonEmpty {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hne : f ≠ ∅) :
    Rotate f p ≠ ∅ := by
  unfold Rotate
  split
  · intro h0
    have hca_rng : p ∈ RELAT_1.rng ((FINSEQ_5.cutAfter f p) ^ᶠ (RFINSEQ.drop (FINSEQ_5.cutBefore f p) FUNCT_3.one)) := by
      rw [FINSEQ_1.th31 (cutAfter_isFinSequence hf) (RFINSEQ.drop_isFinSequence _ _)]
      exact (XBOOLE_0.def3 _ _ p).mpr (Or.inl (th61 hf p))
    rw [h0, RELAT_1.th38.2] at hca_rng
    exact (XBOOLE_0.empty_iff p).mp hca_rng
  · exact hne

/-- Registration: existence of a circular 1-element FinSequence of non-empty `D`. -/
theorem exists_circular_singleton {D : TarskiSet.{u}} (hD : D ≠ ∅) :
    ∃ f, FINSEQ_1.isFinSequenceOf D f ∧ isCircular f ∧ FINSEQ_1.len f = FUNCT_3.one := by
  obtain ⟨d, hd⟩ := XBOOLE_0.th7 hD
  refine ⟨FINSEQ_1.singletonSeq d, ⟨FINSEQ_1.singletonSeq_isFinSequence d, fun y hy => ?_⟩, ?_, (single_spec d).1⟩
  · obtain ⟨i, hi, heq⟩ := (FUNCT_1.def3 (FINSEQ_1.singletonSeq_isFinSequence d).1.2).mp hy
    obtain ⟨hiN, h1, hle⟩ := (mem_dom_iff (FINSEQ_1.singletonSeq_isFinSequence d)).mp hi
    rw [(single_spec d).1] at hle
    have hi1 := le_antisymm_nat hiN one_nat hle h1
    rw [hi1, (single_spec d).2] at heq; exact heq ▸ hd
  · unfold isCircular; rw [(single_spec d).1]

/-- Registration: existence of a circular non-trivial FinSequence of non-empty `D`. -/
theorem exists_circular_nonTrivial {D : TarskiSet.{u}} (hD : D ≠ ∅) :
    ∃ f, FINSEQ_1.isFinSequenceOf D f ∧ isCircular f ∧ ¬ ZFMISC_1.isTrivial f := by
  obtain ⟨d, hd⟩ := XBOOLE_0.th7 hD
  refine ⟨FINSEQ_1.pairSeq d d, ⟨FINSEQ_1.pairSeq_isFinSequence d d, fun y hy => ?_⟩, ?_, ?_⟩
  · obtain ⟨i, hi, heq⟩ := (FUNCT_1.def3 (FINSEQ_1.pairSeq_isFinSequence d d).1.2).mp hy
    obtain ⟨hiN, h1, hle⟩ := (mem_dom_iff (FINSEQ_1.pairSeq_isFinSequence d d)).mp hi
    rw [(pair_spec d d).1] at hle
    by_cases hi1 : i = FUNCT_3.one
    · rw [hi1, (pair_spec d d).2.1] at heq; exact heq ▸ hd
    · have hi2 : i = CARD_1.num2 := by
        have hge := add_one_le_of_lt one_nat hiN ⟨h1, fun h => hi1 h.symm⟩
        rw [one_add_one] at hge; exact le_antisymm_nat hiN two_nat hle hge
      rw [hi2, (pair_spec d d).2.2] at heq; exact heq ▸ hd
  · unfold isCircular PARTFUN1.apply_at
    rw [(pair_spec d d).1, (pair_spec d d).2.1, (pair_spec d d).2.2]
  · intro htr
    have hp := FINSEQ_1.pairSeq_isFinSequence d d
    have h1_in : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.pairSeq d d) :=
      (mem_dom_iff hp).mpr ⟨one_nat, le_refl_nat one_nat, (pair_spec d d).1.symm ▸ one_lt_two.1⟩
    have h2_in : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.pairSeq d d) :=
      (mem_dom_iff hp).mpr ⟨two_nat, one_lt_two.1, (pair_spec d d).1.symm ▸ le_refl_nat two_nat⟩
    have heq := htr _ _ ((FUNCT_1.th1 hp.1.2).mpr ⟨h1_in, (pair_spec d d).2.1.symm⟩)
      ((FUNCT_1.th1 hp.1.2).mpr ⟨h2_in, (pair_spec d d).2.2.symm⟩)
    exact one_lt_two.2 (XTUPLE_0.th1 heq).1

/-- `FINSEQ_6:89`: `Rotate(f, f/.1) = f`. -/
theorem th89 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    Rotate f (PARTFUN1.apply_at f FUNCT_3.one) = f := by
  by_cases hne : f = ∅
  · subst hne; unfold Rotate; rw [ite_eq_right]; rw [RELAT_1.th38.2]; exact fun h => (XBOOLE_0.empty_iff _).mp h
  · have hp : PARTFUN1.apply_at f FUNCT_3.one ∈ RELAT_1.rng f := th42 hf hne
    unfold Rotate; rw [ite_eq_left hp]
    have h44 := th44 hf hne rfl
    rw [h44.2, h44.1, FINSEQ_5.th32 (FINSEQ_1.singletonSeq_isFinSequence _) one_nat ((single_spec _).1.symm ▸ le_refl_nat one_nat)]
    exact (FINSEQ_1.th34 hf).1

/-- Helper: `(f ^ g).len (f ^ g) = g.(len g)` when `g ≠ ∅`. -/
private theorem concat_last {f g : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hg : FINSEQ_1.isFinSequence g) (hgne : g ≠ ∅) :
    FUNCT_1.apply (f ^ᶠ g) (FINSEQ_1.len (f ^ᶠ g)) = FUNCT_1.apply g (FINSEQ_1.len g) := by
  rw [FINSEQ_1.th22 hf hg]
  have hlg0 : FINSEQ_1.len g ≠ ∅ := fun h0 => hgne (by
    have hdom0 : RELAT_1.dom g = ∅ := by
      rw [← FINSEQ_1.def3 hg, h0]
      exact TARSKI.extensionality fun z => ⟨fun hz => by
        obtain ⟨hn, h1, hle⟩ := (FINSEQ_1.def1 ∅ z).mp hz
        exact (XBOOLEAN.TRUE_ne_FALSE (le_antisymm_nat one_nat zero_nat (le_trans_nat one_nat hn zero_nat h1 hle) (NAT_1.th2 one_nat))).elim,
        fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩
    exact TARSKI.extensionality fun z => ⟨fun hz => by
      obtain ⟨a, b, rfl⟩ := hg.1.1 z hz
      exact ((XBOOLE_0.empty_iff a).mp (hdom0 ▸ ((FUNCT_1.th1 hg.1.2).mp hz).1)).elim,
      fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩)
  have hlg_dom : FINSEQ_1.len g ∈ RELAT_1.dom g :=
    (mem_dom_iff hg).mpr ⟨FINSEQ_1.len_isNatural hg, nat_pos_of_ne_zero (FINSEQ_1.len_isNatural hg) hlg0, le_refl_nat (FINSEQ_1.len_isNatural hg)⟩
  exact (FINSEQ_1.def7 hf hg).2.2 (FINSEQ_1.len g) hlg_dom

/-- Registration: `Rotate(f, p)` is circular when `f` is circular and non-empty. -/
theorem Rotate_isCircular {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (_hne : f ≠ ∅) (hcirc : isCircular f) :
    isCircular (Rotate f p) := by
  by_cases hp : p ∈ RELAT_1.rng f
  · by_cases hp1 : FINSEQ_4.indexOf p f = FUNCT_3.one
    · have hf1p : PARTFUN1.apply_at f FUNCT_3.one = p := by
        rw [← hp1]; exact FINSEQ_5.th38 hf hp
      rw [← hf1p, th89 hf]; exact hcirc
    · unfold Rotate; rw [ite_eq_left hp]
      have hca := cutAfter_isFinSequence hf (p := p)
      have hcb := cutBefore_isFinSequence hf (p := p)
      have hdrop := RFINSEQ.drop_isFinSequence (FINSEQ_5.cutBefore f p) FUNCT_3.one
      have hidxN := FINSEQ_4.def4_isNatural hf (x := p)
      have h1_lt : FUNCT_3.one <ᵉ FINSEQ_4.indexOf p f := ⟨(FINSEQ_4.th21 hf hp).1, fun h => hp1 h.symm⟩
      have hlen_cb : FINSEQ_1.len (FINSEQ_5.cutBefore f p) = FINSEQ_4.indexOf p f := FINSEQ_5.th42 hf hp
      have hd := RFINSEQ.def1_pos hcb one_nat (hlen_cb.symm ▸ h1_lt.1)
      have hdrop_ne : RFINSEQ.drop (FINSEQ_5.cutBefore f p) FUNCT_3.one ≠ ∅ := fun h0 => by
        have hlen0 : FINSEQ_1.len (RFINSEQ.drop (FINSEQ_5.cutBefore f p) FUNCT_3.one) = ∅ := h0 ▸ FINSEQ_1.len_empty
        rw [hd.1, hlen_cb] at hlen0
        have heq1 := (XCMPLX_1.th27 (nat_isComplex hidxN) (nat_isComplex one_nat))
        rw [hlen0, zero_add_nat one_nat] at heq1
        exact hp1 heq1
      have h1_dom_ca : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_5.cutAfter f p) :=
        (mem_dom_iff hca).mpr ⟨one_nat, le_refl_nat one_nat, by
          rw [FINSEQ_5.th50 hf hp, XCMPLX_0.add_comm (nat_isComplex (sub_nat_of_le (FINSEQ_1.len_isNatural hf) hidxN (FINSEQ_4.th21 hf hp).2)) (nat_isComplex one_nat)]
          exact NAT_1.th11 one_nat (sub_nat_of_le (FINSEQ_1.len_isNatural hf) hidxN (FINSEQ_4.th21 hf hp).2)⟩
      unfold isCircular PARTFUN1.apply_at
      rw [(FINSEQ_1.def7 hca hdrop).2.1 FUNCT_3.one h1_dom_ca, ← apply_at_eq, FINSEQ_5.th53 f p, concat_last hca hdrop hdrop_ne]
      have hld_dom : FINSEQ_1.len (RFINSEQ.drop (FINSEQ_5.cutBefore f p) FUNCT_3.one) ∈ RELAT_1.dom (RFINSEQ.drop (FINSEQ_5.cutBefore f p) FUNCT_3.one) :=
        (mem_dom_iff hdrop).mpr ⟨FINSEQ_1.len_isNatural hdrop, by
          rw [hd.1, hlen_cb]
          exact nat_pos_of_ne_zero (sub_nat_of_le hidxN one_nat h1_lt.1) fun h0 => by
            have heq1 := XCMPLX_1.th27 (nat_isComplex hidxN) (nat_isComplex one_nat)
            rw [h0, zero_add_nat one_nat] at heq1; exact hp1 heq1,
          le_refl_nat (FINSEQ_1.len_isNatural hdrop)⟩
      rw [hd.2 _ hld_dom, hd.1, hlen_cb, ← XCMPLX_1.th27 (nat_isComplex hidxN) (nat_isComplex one_nat)]
      exact (FINSEQ_5.th45 hf hp).symm
  · unfold Rotate; rw [ite_eq_right hp]; exact hcirc

/-- `FINSEQ_6:90`: `f is circular ∧ p ∈ rng f → rng (Rotate(f, p)) = rng f`. -/
theorem th90 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hcirc : isCircular f) (hp : p ∈ RELAT_1.rng f) :
    RELAT_1.rng (Rotate f p) = RELAT_1.rng f := by
  have hne : f ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff p).mp (RELAT_1.th38.2 ▸ h0 ▸ hp)
  refine TARSKI.extensionality fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · unfold Rotate at hx; rw [ite_eq_left hp] at hx
    rw [FINSEQ_1.th31 (cutAfter_isFinSequence hf) (RFINSEQ.drop_isFinSequence _ _), XBOOLE_0.def3] at hx
    rcases hx with h1 | h2
    · rw [th70 hf hp]; exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr h1)
    · exact FINSEQ_5.th48 hf x (FINSEQ_5.th33 (cutBefore_isFinSequence hf) one_nat x h2)
  · unfold Rotate; rw [ite_eq_left hp]
    rw [FINSEQ_1.th31 (cutAfter_isFinSequence hf) (RFINSEQ.drop_isFinSequence _ _), XBOOLE_0.def3]
    by_cases hx1 : FINSEQ_4.indexOf x f = FUNCT_3.one
    · refine Or.inl ?_
      have hx_eq : x = PARTFUN1.apply_at f (FINSEQ_1.len f) := by
        rw [← hcirc, ← hx1]; exact (FINSEQ_5.th38 hf hx).symm
      rw [hx_eq]
      exact th63 hf (FINSEQ_1.len_isNatural hf) hp (FINSEQ_4.th21 hf hp).2 (le_refl_nat (FINSEQ_1.len_isNatural hf))
    · rcases XXREAL_0.le_connected (nat_isExtReal (FINSEQ_4.def4_isNatural hf (x := p)))
          (nat_isExtReal (FINSEQ_4.def4_isNatural hf (x := x))) with hle | hge
      · exact Or.inl (th62 hf hx hp hle)
      · refine Or.inr ?_
        have h1_lt_x : FUNCT_3.one <ᵉ FINSEQ_4.indexOf x f := ⟨(FINSEQ_4.th21 hf hx).1, fun h => hx1 h.symm⟩
        have hx_cb : x ∈ RELAT_1.rng (FINSEQ_5.cutBefore f p) := FINSEQ_5.th46 hf hx hp hge
        have hidx_cb : FINSEQ_4.indexOf x (FINSEQ_5.cutBefore f p) = FINSEQ_4.indexOf x f := by
          have hdecomp : f = (FINSEQ_5.cutBefore f p) ^ᶠ (FINSEQ_4.suffixAfter f p) := by
            rw [th40 hf hp]; exact FINSEQ_4.th51 hf hp
          have h6 := th6 (cutBefore_isFinSequence hf (p := p)) (FINSEQ_4.suffixAfter_isFinSequence hf hp) hx_cb
          rw [← hdecomp] at h6; exact h6.symm
        exact th57 (cutBefore_isFinSequence hf) one_nat hx_cb (hidx_cb.symm ▸ h1_lt_x)

/-- `FINSEQ_6:91`: `p ∈ rng f → p ∈ rng (Rotate(f, p))`. -/
theorem th91 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hp : p ∈ RELAT_1.rng f) :
    p ∈ RELAT_1.rng (Rotate f p) := by
  unfold Rotate; rw [ite_eq_left hp]
  rw [FINSEQ_1.th31 (cutAfter_isFinSequence hf) (RFINSEQ.drop_isFinSequence _ _)]
  exact (XBOOLE_0.def3 _ _ p).mpr (Or.inl (th61 hf p))

/-- `FINSEQ_6:92`: `p ∈ rng f → (Rotate(f, p))/.1 = p`. -/
theorem th92 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hp : p ∈ RELAT_1.rng f) :
    PARTFUN1.apply_at (Rotate f p) FUNCT_3.one = p := by
  unfold Rotate; rw [ite_eq_left hp]
  have hca := cutAfter_isFinSequence hf (p := p)
  have h1_dom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_5.cutAfter f p) :=
    (mem_dom_iff hca).mpr ⟨one_nat, le_refl_nat one_nat, by
      rw [FINSEQ_5.th50 hf hp, XCMPLX_0.add_comm (nat_isComplex (sub_nat_of_le (FINSEQ_1.len_isNatural hf) (FINSEQ_4.def4_isNatural hf) (FINSEQ_4.th21 hf hp).2)) (nat_isComplex one_nat)]
      exact NAT_1.th11 one_nat (sub_nat_of_le (FINSEQ_1.len_isNatural hf) (FINSEQ_4.def4_isNatural hf) (FINSEQ_4.th21 hf hp).2)⟩
  show FUNCT_1.apply ((FINSEQ_5.cutAfter f p) ^ᶠ (RFINSEQ.drop (FINSEQ_5.cutBefore f p) FUNCT_3.one)) FUNCT_3.one = p
  rw [(FINSEQ_1.def7 hca (RFINSEQ.drop_isFinSequence _ _)).2.1 FUNCT_3.one h1_dom]
  exact FINSEQ_5.th53 f p

/-- `FINSEQ_6:93`: `Rotate(Rotate(f, p), p) = Rotate(f, p)`. -/
theorem th93 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    Rotate (Rotate f p) p = Rotate f p := by
  by_cases hp : p ∈ RELAT_1.rng f
  · have h := th89 (Rotate_isFinSequence hf (p := p)); rw [th92 hf hp] at h; exact h
  · unfold Rotate; rw [ite_eq_right hp, ite_eq_right hp]

/-- `FINSEQ_6:94`: `Rotate(<*p*>, p) = <*p*>`. -/
theorem th94 (p : TarskiSet.{u}) :
    Rotate (FINSEQ_1.singletonSeq p) p = FINSEQ_1.singletonSeq p := by
  have h := th89 (FINSEQ_1.singletonSeq_isFinSequence p)
  rw [show PARTFUN1.apply_at (FINSEQ_1.singletonSeq p) FUNCT_3.one = p from (single_spec p).2] at h
  exact h

/-- `FINSEQ_6:95`: `Rotate(<*p1, p2*>, p1) = <*p1, p2*>`. -/
theorem th95 (p1 p2 : TarskiSet.{u}) :
    Rotate (FINSEQ_1.pairSeq p1 p2) p1 = FINSEQ_1.pairSeq p1 p2 := by
  have h := th89 (FINSEQ_1.pairSeq_isFinSequence p1 p2)
  rw [show PARTFUN1.apply_at (FINSEQ_1.pairSeq p1 p2) FUNCT_3.one = p1 from (pair_spec p1 p2).2.1] at h
  exact h

/-- `FINSEQ_6:96`: `Rotate(<*p1, p2*>, p2) = <*p2, p2*>`. -/
theorem th96 (p1 p2 : TarskiSet.{u}) :
    Rotate (FINSEQ_1.pairSeq p1 p2) p2 = FINSEQ_1.pairSeq p2 p2 := by
  by_cases h : p1 = p2
  · subst h; exact th95 p1 p1
  · have hp := FINSEQ_1.pairSeq_isFinSequence p1 p2
    have hp2 : p2 ∈ RELAT_1.rng (FINSEQ_1.pairSeq p1 p2) := by
      have h2 : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.pairSeq p1 p2) :=
        (mem_dom_iff hp).mpr ⟨two_nat, one_lt_two.1, (pair_spec p1 p2).1.symm ▸ le_refl_nat two_nat⟩
      exact (FUNCT_1.def3 hp.1.2).mpr ⟨CARD_1.num2, h2, (pair_spec p1 p2).2.2.symm⟩
    unfold Rotate; rw [ite_eq_left hp2, th53 h, th49 h, th46 p1 p2]; rfl

/-- `FINSEQ_6:97`: `Rotate(<*p1, p2, p3*>, p1) = <*p1, p2, p3*>`. -/
theorem th97 (p1 p2 p3 : TarskiSet.{u}) :
    Rotate (FINSEQ_1.tripleSeq p1 p2 p3) p1 = FINSEQ_1.tripleSeq p1 p2 p3 := by
  have h := th89 (FINSEQ_1.tripleSeq_isFinSequence p1 p2 p3)
  rw [show PARTFUN1.apply_at (FINSEQ_1.tripleSeq p1 p2 p3) FUNCT_3.one = p1 from (triple_spec p1 p2 p3).2.1] at h
  exact h

/-- `FINSEQ_6:98`: `p1 ≠ p2 → Rotate(<*p1, p2, p3*>, p2) = <*p2, p3, p2*>`. -/
theorem th98 {p1 p2 p3 : TarskiSet.{u}} (hne : p1 ≠ p2) :
    Rotate (FINSEQ_1.tripleSeq p1 p2 p3) p2 = FINSEQ_1.tripleSeq p2 p3 p2 := by
  have ht := FINSEQ_1.tripleSeq_isFinSequence p1 p2 p3
  have hp2 : p2 ∈ RELAT_1.rng (FINSEQ_1.tripleSeq p1 p2 p3) := by
    have h2 : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq p1 p2 p3) :=
      (mem_dom_iff ht).mpr ⟨two_nat, one_lt_two.1, (triple_spec p1 p2 p3).1.symm ▸ two_lt_three.1⟩
    exact (FUNCT_1.def3 ht.1.2).mpr ⟨CARD_1.num2, h2, (triple_spec p1 p2 p3).2.2.1.symm⟩
  unfold Rotate; rw [ite_eq_left hp2, th54 hne, th50 hne, th46 p1 p2]; rfl

/-- `FINSEQ_6:99`: `p2 ≠ p3 → Rotate(<*p1, p2, p3*>, p3) = <*p3, p2, p3*>`. -/
theorem th99 {p1 p2 p3 : TarskiSet.{u}} (h23 : p2 ≠ p3) :
    Rotate (FINSEQ_1.tripleSeq p1 p2 p3) p3 = FINSEQ_1.tripleSeq p3 p2 p3 := by
  by_cases h13 : p1 = p3
  · subst h13; exact th97 p1 p2 p1
  · have ht := FINSEQ_1.tripleSeq_isFinSequence p1 p2 p3
    have hp3 : p3 ∈ RELAT_1.rng (FINSEQ_1.tripleSeq p1 p2 p3) := by
      have h3 : CARD_1.num3 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq p1 p2 p3) :=
        (mem_dom_iff ht).mpr ⟨three_nat, one_lt_three.1, (triple_spec p1 p2 p3).1.symm ▸ le_refl_nat three_nat⟩
      exact (FUNCT_1.def3 ht.1.2).mpr ⟨CARD_1.num3, h3, (triple_spec p1 p2 p3).2.2.2.symm⟩
    unfold Rotate; rw [ite_eq_left hp3, th55 h13 h23, th51 h13 h23, th47 p1 p2 p3]
    unfold FINSEQ_1.tripleSeq FINSEQ_1.pairSeq
    exact (FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence p3)
      (FINSEQ_1.singletonSeq_isFinSequence p2) (FINSEQ_1.singletonSeq_isFinSequence p3)).symm

/-- `FINSEQ_6:100`: for circular non-trivial `f`, `rng (f /^ 1) = rng f`. -/
theorem th100 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hcirc : isCircular f) (hnt : ¬ ZFMISC_1.isTrivial f) :
    RELAT_1.rng (RFINSEQ.drop f FUNCT_3.one) = RELAT_1.rng f := by
  have h1_lt : FUNCT_3.one <ᵉ FINSEQ_1.len f := by
    have hlfN := FINSEQ_1.len_isNatural hf
    have hne : f ≠ ∅ := fun h0 => hnt (h0 ▸ ZFMISC_1.empty_trivial)
    have h1_le : FUNCT_3.one ≤ᵉ FINSEQ_1.len f := by
      have hr := th42 hf hne
      exact le_trans_nat one_nat (FINSEQ_4.def4_isNatural hf) hlfN (FINSEQ_4.th21 hf hr).1 (FINSEQ_4.th21 hf hr).2
    refine ⟨h1_le, fun h1eq => hnt fun a b ha hb => ?_⟩
    obtain ⟨ia, va, rfl⟩ := hf.1.1 a ha
    obtain ⟨ib, vb, rfl⟩ := hf.1.1 b hb
    obtain ⟨hia, hva⟩ := (FUNCT_1.th1 hf.1.2).mp ha
    obtain ⟨hib, hvb⟩ := (FUNCT_1.th1 hf.1.2).mp hb
    obtain ⟨hiaN, h1a, hale⟩ := (mem_dom_iff hf).mp hia
    obtain ⟨hibN, h1b, hble⟩ := (mem_dom_iff hf).mp hib
    have hia1 : ia = FUNCT_3.one := le_antisymm_nat hiaN one_nat (h1eq ▸ hale) h1a
    have hib1 : ib = FUNCT_3.one := le_antisymm_nat hibN one_nat (h1eq ▸ hble) h1b
    rw [hia1] at hva; rw [hib1] at hvb
    rw [hia1, hib1, hva, hvb]
  refine TARSKI.extensionality fun x => ⟨fun hx => FINSEQ_5.th33 hf one_nat x hx, fun hx => ?_⟩
  by_cases hx1 : FINSEQ_4.indexOf x f = FUNCT_3.one
  · have hx_last : x = PARTFUN1.apply_at f (FINSEQ_1.len f) := by
      rw [← hcirc, ← hx1]; exact (FINSEQ_5.th38 hf hx).symm
    rw [hx_last]
    have hlf_dom : FINSEQ_1.len f ∈ RELAT_1.dom f :=
      (mem_dom_iff hf).mpr ⟨FINSEQ_1.len_isNatural hf, h1_lt.1, le_refl_nat (FINSEQ_1.len_isNatural hf)⟩
    exact th58 hf one_nat hlf_dom h1_lt
  · exact th78 hf hx hx1

/-- `FINSEQ_6:101`: `rng (f /^ 1) ⊆ rng (Rotate(f, p))`. -/
theorem th101 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    RELAT_1.rng (RFINSEQ.drop f FUNCT_3.one) ⊆ RELAT_1.rng (Rotate f p) := by
  intro x hx
  by_cases hp : p ∈ RELAT_1.rng f
  · unfold Rotate; rw [ite_eq_left hp]
    rw [FINSEQ_1.th31 (cutAfter_isFinSequence hf) (RFINSEQ.drop_isFinSequence _ _), XBOOLE_0.def3]
    have hx_f : x ∈ RELAT_1.rng f := FINSEQ_5.th33 hf one_nat x hx
    rcases XXREAL_0.le_connected (nat_isExtReal (FINSEQ_4.def4_isNatural hf (x := p)))
        (nat_isExtReal (FINSEQ_4.def4_isNatural hf (x := x))) with hle | hge
    · exact Or.inl (th62 hf hx_f hp hle)
    · by_cases hx1 : FINSEQ_4.indexOf x f = FUNCT_3.one
      · -- x occurs in f /^ 1 at some j, so f.(j+1) = x with j+1 > 1!
        obtain ⟨j, hj, hval⟩ := (FUNCT_1.def3 (RFINSEQ.drop_isFinSequence f FUNCT_3.one).1.2).mp hx
        obtain ⟨hjN, h1j, hjle⟩ := (mem_dom_iff (RFINSEQ.drop_isFinSequence f FUNCT_3.one)).mp hj
        have h1_le_f : FUNCT_3.one ≤ᵉ FINSEQ_1.len f := (FINSEQ_4.th21 hf hp).1 |> fun h =>
          le_trans_nat one_nat (FINSEQ_4.def4_isNatural hf) (FINSEQ_1.len_isNatural hf) h (FINSEQ_4.th21 hf hp).2
        have hd := RFINSEQ.def1_pos hf one_nat h1_le_f
        rw [hd.2 j hj] at hval
        have hj1_le_f : j +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := by
          rw [hd.1] at hjle
          have hadd := add_le_add_left_nat one_nat hjN (sub_nat_of_le (FINSEQ_1.len_isNatural hf) one_nat h1_le_f) hjle
          rw [XCMPLX_0.add_comm (nat_isComplex one_nat) (nat_isComplex hjN),
              XCMPLX_0.add_comm (nat_isComplex one_nat) (nat_isComplex (sub_nat_of_le (FINSEQ_1.len_isNatural hf) one_nat h1_le_f)),
              ← XCMPLX_1.th27 (nat_isComplex (FINSEQ_1.len_isNatural hf)) (nat_isComplex one_nat)] at hadd
          exact hadd
        rcases XXREAL_0.le_connected (nat_isExtReal (FINSEQ_4.def4_isNatural hf (x := p)))
            (nat_isExtReal (NAT_1.add_isNatural hjN one_nat)) with hple | hpge
        · refine Or.inl ?_
          rw [hval]; exact th63 hf (NAT_1.add_isNatural hjN one_nat) hp hple hj1_le_f
        · refine Or.inr ?_
          have hcb := cutBefore_isFinSequence hf (p := p)
          have hj1_dom_cb : j +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_5.cutBefore f p) :=
            (mem_dom_iff hcb).mpr ⟨NAT_1.add_isNatural hjN one_nat,
              by rw [XCMPLX_0.add_comm (nat_isComplex hjN) (nat_isComplex one_nat)]; exact NAT_1.th11 one_nat hjN,
              by rw [FINSEQ_5.th42 hf hp]; exact hpge⟩
          have h1_lt_j1 : FUNCT_3.one <ᵉ j +ᶜ FUNCT_3.one := by
            rw [XCMPLX_0.add_comm (nat_isComplex hjN) (nat_isComplex one_nat)]
            exact XREAL_1.th29 (nat_isReal hjN) (nat_isReal one_nat)
              ⟨NAT_1.th2 hjN, fun h0 => XBOOLEAN.TRUE_ne_FALSE (le_antisymm_nat one_nat zero_nat (by rw [← h0] at h1j; exact h1j) (NAT_1.th2 one_nat))⟩
          have h58 := th58 hcb one_nat hj1_dom_cb h1_lt_j1
          have hcut_val : PARTFUN1.apply_at (FINSEQ_5.cutBefore f p) (j +ᶜ FUNCT_3.one) = x := by
            show FUNCT_1.apply (FINSEQ_1.cut f (FINSEQ_4.indexOf p f)) (j +ᶜ FUNCT_3.one) = x
            rw [cut_apply hf hj1_dom_cb]; exact hval.symm
          rw [hcut_val] at h58; exact h58
      · refine Or.inr ?_
        have hx_cb : x ∈ RELAT_1.rng (FINSEQ_5.cutBefore f p) := FINSEQ_5.th46 hf hx_f hp hge
        have hdecomp : f = (FINSEQ_5.cutBefore f p) ^ᶠ (FINSEQ_4.suffixAfter f p) := by
          rw [th40 hf hp]; exact FINSEQ_4.th51 hf hp
        have hidx_cb : FINSEQ_4.indexOf x (FINSEQ_5.cutBefore f p) = FINSEQ_4.indexOf x f := by
          have h6 := th6 (cutBefore_isFinSequence hf (p := p)) (FINSEQ_4.suffixAfter_isFinSequence hf hp) hx_cb
          rw [← hdecomp] at h6; exact h6.symm
        exact th57 (cutBefore_isFinSequence hf) one_nat hx_cb
          ⟨(FINSEQ_4.th21 hf hx_f).1 |> fun h => hidx_cb.symm ▸ h, fun h => hx1 (hidx_cb ▸ h.symm)⟩
  · unfold Rotate; rw [ite_eq_right hp]; exact FINSEQ_5.th33 hf one_nat x hx

/-- `FINSEQ_6:102`: `p2 ∈ rng f \ rng (f -: p1) → Rotate(Rotate(f, p1), p2) = Rotate(f, p2)`. -/
theorem th102 {f p1 p2 : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hp2 : p2 ∈ RELAT_1.rng f \ RELAT_1.rng (FINSEQ_5.cutBefore f p1)) :
    Rotate (Rotate f p1) p2 = Rotate f p2 := by
  obtain ⟨hp2_f, hnp2_cb⟩ := (XBOOLE_0.def5 _ _ _).mp hp2
  by_cases hp1 : p1 ∈ RELAT_1.rng f
  · have hca := cutAfter_isFinSequence hf (p := p1)
    have hcb := cutBefore_isFinSequence hf (p := p1)
    have hdrop_cb := RFINSEQ.drop_isFinSequence (FINSEQ_5.cutBefore f p1) FUNCT_3.one
    have hp2_ca : p2 ∈ RELAT_1.rng (FINSEQ_5.cutAfter f p1) := by
      have h := hp2_f; rw [th70 hf hp1, XBOOLE_0.def3] at h; exact h.resolve_left hnp2_cb
    have hp2_rot : p2 ∈ RELAT_1.rng (Rotate f p1) := by
      unfold Rotate; rw [ite_eq_left hp1, FINSEQ_1.th31 hca hdrop_cb]
      exact (XBOOLE_0.def3 _ _ p2).mpr (Or.inl hp2_ca)
    have hca_ne : FINSEQ_5.cutAfter f p1 ≠ ∅ := fun h0 =>
      (XBOOLE_0.empty_iff p1).mp (RELAT_1.th38.2 ▸ h0 ▸ th61 hf p1)
    have hp1_cb : p1 ∈ RELAT_1.rng (FINSEQ_5.cutBefore f p1) := by
      have hlen := FINSEQ_5.th42 hf hp1
      have hdom : FINSEQ_4.indexOf p1 f ∈ RELAT_1.dom (FINSEQ_5.cutBefore f p1) :=
        (mem_dom_iff hcb).mpr ⟨FINSEQ_4.def4_isNatural hf, (FINSEQ_4.th21 hf hp1).1, hlen.symm ▸ le_refl_nat (FINSEQ_4.def4_isNatural hf)⟩
      have happ := FINSEQ_5.th45 hf hp1
      exact (FUNCT_1.def3 hcb.1.2).mpr ⟨FINSEQ_4.indexOf p1 f, hdom, happ.symm⟩
    have hcb_ne : FINSEQ_5.cutBefore f p1 ≠ ∅ := fun h0 =>
      (XBOOLE_0.empty_iff p1).mp (RELAT_1.th38.2 ▸ h0 ▸ hp1_cb)
    have hp2_ne_p1 : p2 ≠ p1 := fun h => hnp2_cb (h ▸ hp1_cb)
    have hcb_p2 : FINSEQ_5.cutBefore (Rotate f p1) p2 = FINSEQ_5.cutBefore (FINSEQ_5.cutAfter f p1) p2 := by
      unfold Rotate; rw [ite_eq_left hp1]; exact th66 hca hdrop_cb hp2_ca
    have hca_p2 : FINSEQ_5.cutAfter (Rotate f p1) p2 = (FINSEQ_5.cutAfter f p2) ^ᶠ (RFINSEQ.drop (FINSEQ_5.cutBefore f p1) FUNCT_3.one) := by
      unfold Rotate; rw [ite_eq_left hp1, th64 hca hdrop_cb hp2_ca, th71 hf hp1 hp2]
    have hcb_eq : FINSEQ_5.cutBefore f p2 = (FINSEQ_5.cutBefore f p1) ^ᶠ (RFINSEQ.drop (FINSEQ_5.cutBefore (FINSEQ_5.cutAfter f p1) p2) FUNCT_3.one) := by
      have hdecomp := th76 hf hp1
      have hp2_drop_ca : p2 ∈ RELAT_1.rng (RFINSEQ.drop (FINSEQ_5.cutAfter f p1) FUNCT_3.one) := by
        have h := hp2_f; rw [← hdecomp, FINSEQ_1.th31 hcb (RFINSEQ.drop_isFinSequence _ _), XBOOLE_0.def3] at h
        exact h.resolve_left hnp2_cb
      have hidx_ca_ne1 : FINSEQ_4.indexOf p2 (FINSEQ_5.cutAfter f p1) ≠ FUNCT_3.one := fun h1 => by
        have heq := FINSEQ_5.th38 hca hp2_ca
        rw [h1, FINSEQ_5.th53 f p1] at heq; exact hp2_ne_p1 heq.symm
      have h67 := th67 hcb (RFINSEQ.drop_isFinSequence (FINSEQ_5.cutAfter f p1) FUNCT_3.one)
        ((XBOOLE_0.def5 _ _ _).mpr ⟨hp2_drop_ca, hnp2_cb⟩)
      rw [hdecomp, th60 hca hp2_ca hidx_ca_ne1] at h67; exact h67
    have hL : Rotate (Rotate f p1) p2 = (FINSEQ_5.cutAfter (Rotate f p1) p2) ^ᶠ (RFINSEQ.drop (FINSEQ_5.cutBefore (Rotate f p1) p2) FUNCT_3.one) := by
      show (if p2 ∈ RELAT_1.rng (Rotate f p1) then _ else _) = _; rw [ite_eq_left hp2_rot]
    have hR : Rotate f p2 = (FINSEQ_5.cutAfter f p2) ^ᶠ (RFINSEQ.drop (FINSEQ_5.cutBefore f p2) FUNCT_3.one) := by
      show (if p2 ∈ RELAT_1.rng f then _ else _) = _; rw [ite_eq_left hp2_f]
    rw [hL, hR, hca_p2, hcb_p2, hcb_eq, th77 hcb (RFINSEQ.drop_isFinSequence _ _) hcb_ne]
    exact FINSEQ_1.th32 (cutAfter_isFinSequence hf) hdrop_cb (RFINSEQ.drop_isFinSequence _ _)
  · unfold Rotate; rw [ite_eq_right hp1]

/-- `FINSEQ_6:103`: `p2..f ≠ 1 ∧ p2 ∈ rng f \ rng (f :- p1) → Rotate(Rotate(f, p1), p2) = Rotate(f, p2)`. -/
theorem th103 {f p1 p2 : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hne1 : FINSEQ_4.indexOf p2 f ≠ FUNCT_3.one)
    (hp2 : p2 ∈ RELAT_1.rng f \ RELAT_1.rng (FINSEQ_5.cutAfter f p1)) :
    Rotate (Rotate f p1) p2 = Rotate f p2 := by
  obtain ⟨hp2_f, hnp2_ca⟩ := (XBOOLE_0.def5 _ _ _).mp hp2
  by_cases hp1 : p1 ∈ RELAT_1.rng f
  · have hca := cutAfter_isFinSequence hf (p := p1)
    have hcb := cutBefore_isFinSequence hf (p := p1)
    have hdrop_cb := RFINSEQ.drop_isFinSequence (FINSEQ_5.cutBefore f p1) FUNCT_3.one
    have hp2_cb : p2 ∈ RELAT_1.rng (FINSEQ_5.cutBefore f p1) := by
      have h := hp2_f; rw [th70 hf hp1, XBOOLE_0.def3] at h; exact h.resolve_right hnp2_ca
    have hdecomp1 : f = (FINSEQ_5.cutBefore f p1) ^ᶠ (FINSEQ_4.suffixAfter f p1) := by
      rw [th40 hf hp1]; exact FINSEQ_4.th51 hf hp1
    have hidx_cb : FINSEQ_4.indexOf p2 (FINSEQ_5.cutBefore f p1) = FINSEQ_4.indexOf p2 f := by
      have h6 := th6 hcb (FINSEQ_4.suffixAfter_isFinSequence hf hp1) hp2_cb
      rw [← hdecomp1] at h6; exact h6.symm
    have hp2_drop_cb : p2 ∈ RELAT_1.rng (RFINSEQ.drop (FINSEQ_5.cutBefore f p1) FUNCT_3.one) :=
      th78 hcb hp2_cb (hidx_cb.symm ▸ hne1)
    have hp2_rot : p2 ∈ RELAT_1.rng (Rotate f p1) := by
      unfold Rotate; rw [ite_eq_left hp1, FINSEQ_1.th31 hca hdrop_cb]
      exact (XBOOLE_0.def3 _ _ p2).mpr (Or.inr hp2_drop_cb)
    have hca_rot : FINSEQ_5.cutAfter (Rotate f p1) p2 = FINSEQ_5.cutAfter (FINSEQ_5.cutBefore f p1) p2 := by
      unfold Rotate; rw [ite_eq_left hp1, th65 hca hdrop_cb ((XBOOLE_0.def5 _ _ _).mpr ⟨hp2_drop_cb, hnp2_ca⟩),
        th83 hcb hp2_cb (hidx_cb.symm ▸ hne1)]
    have hcb_rot : FINSEQ_5.cutBefore (Rotate f p1) p2 = (FINSEQ_5.cutAfter f p1) ^ᶠ (RFINSEQ.drop (FINSEQ_5.cutBefore f p2) FUNCT_3.one) := by
      unfold Rotate; rw [ite_eq_left hp1, th67 hca hdrop_cb ((XBOOLE_0.def5 _ _ _).mpr ⟨hp2_drop_cb, hnp2_ca⟩),
        th60 hcb hp2_cb (hidx_cb.symm ▸ hne1), th75 hf hp1 hp2_cb]
    have hca_ne : FINSEQ_5.cutAfter f p1 ≠ ∅ := fun h0 =>
      (XBOOLE_0.empty_iff p1).mp (RELAT_1.th38.2 ▸ h0 ▸ th61 hf p1)
    have hca_eq : FINSEQ_5.cutAfter f p2 = (FINSEQ_5.cutAfter (FINSEQ_5.cutBefore f p1) p2) ^ᶠ (RFINSEQ.drop (FINSEQ_5.cutAfter f p1) FUNCT_3.one) := by
      have h76 := th76 hf hp1
      have h64 := th64 hcb (RFINSEQ.drop_isFinSequence (FINSEQ_5.cutAfter f p1) FUNCT_3.one) hp2_cb
      rw [h76] at h64; exact h64
    have hL : Rotate (Rotate f p1) p2 = (FINSEQ_5.cutAfter (Rotate f p1) p2) ^ᶠ (RFINSEQ.drop (FINSEQ_5.cutBefore (Rotate f p1) p2) FUNCT_3.one) := by
      show (if p2 ∈ RELAT_1.rng (Rotate f p1) then _ else _) = _; rw [ite_eq_left hp2_rot]
    have hR : Rotate f p2 = (FINSEQ_5.cutAfter f p2) ^ᶠ (RFINSEQ.drop (FINSEQ_5.cutBefore f p2) FUNCT_3.one) := by
      show (if p2 ∈ RELAT_1.rng f then _ else _) = _; rw [ite_eq_left hp2_f]
    rw [hL, hR, hca_rot, hcb_rot, th77 hca (RFINSEQ.drop_isFinSequence _ _) hca_ne, hca_eq]
    exact (FINSEQ_1.th32 (cutAfter_isFinSequence hcb) (RFINSEQ.drop_isFinSequence _ _) (RFINSEQ.drop_isFinSequence _ _)).symm
  · unfold Rotate; rw [ite_eq_right hp1]

/-- `FINSEQ_6:104`: `p2 ∈ rng (f /^ 1) ∧ f just_once_values p2 → Rotate(Rotate(f, p1), p2) = Rotate(f, p2)`. -/
theorem th104 {f p1 p2 : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hp2_d : p2 ∈ RELAT_1.rng (RFINSEQ.drop f FUNCT_3.one))
    (hjo : FINSEQ_4.justOnceValues f p2) :
    Rotate (Rotate f p1) p2 = Rotate f p2 := by
  have hp2_f : p2 ∈ RELAT_1.rng f := FINSEQ_5.th33 hf one_nat p2 hp2_d
  have hne1 : FINSEQ_4.indexOf p2 f ≠ FUNCT_3.one := by
    obtain ⟨j, hj, hval⟩ := (FUNCT_1.def3 (RFINSEQ.drop_isFinSequence f FUNCT_3.one).1.2).mp hp2_d
    obtain ⟨hjN, h1j, hjle⟩ := (mem_dom_iff (RFINSEQ.drop_isFinSequence f FUNCT_3.one)).mp hj
    have h1_le : FUNCT_3.one ≤ᵉ FINSEQ_1.len f :=
      le_trans_nat one_nat (FINSEQ_4.def4_isNatural hf) (FINSEQ_1.len_isNatural hf) (FINSEQ_4.th21 hf hp2_f).1 (FINSEQ_4.th21 hf hp2_f).2
    have hd := RFINSEQ.def1_pos hf one_nat h1_le
    rw [hd.2 j hj] at hval
    have hj1_dom : j +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
      refine (mem_dom_iff hf).mpr ⟨NAT_1.add_isNatural hjN one_nat,
        by rw [XCMPLX_0.add_comm (nat_isComplex hjN) (nat_isComplex one_nat)]; exact NAT_1.th11 one_nat hjN, ?_⟩
      rw [hd.1] at hjle
      have hadd := add_le_add_left_nat one_nat hjN (sub_nat_of_le (FINSEQ_1.len_isNatural hf) one_nat h1_le) hjle
      rw [XCMPLX_0.add_comm (nat_isComplex one_nat) (nat_isComplex hjN),
          XCMPLX_0.add_comm (nat_isComplex one_nat) (nat_isComplex (sub_nat_of_le (FINSEQ_1.len_isNatural hf) one_nat h1_le)),
          ← XCMPLX_1.th27 (nat_isComplex (FINSEQ_1.len_isNatural hf)) (nat_isComplex one_nat)] at hadd
      exact hadd
    have heq : j +ᶜ FUNCT_3.one = FINSEQ_4.indexOf p2 f :=
      Classical.byContradiction fun h => FINSEQ_4.th26 hf hjo _ hj1_dom h hval.symm
    rw [← heq]
    have h1_lt : FUNCT_3.one <ᵉ j +ᶜ FUNCT_3.one := by
      rw [XCMPLX_0.add_comm (nat_isComplex hjN) (nat_isComplex one_nat)]
      exact XREAL_1.th29 (nat_isReal hjN) (nat_isReal one_nat)
        ⟨NAT_1.th2 hjN, fun h0 => XBOOLEAN.TRUE_ne_FALSE (le_antisymm_nat one_nat zero_nat (by rw [← h0] at h1j; exact h1j) (NAT_1.th2 one_nat))⟩
    exact fun h => h1_lt.2 h.symm
  by_cases h12 : p1 = p2
  · subst h12; exact th93 hf
  · by_cases hcb : p2 ∈ RELAT_1.rng (FINSEQ_5.cutBefore f p1)
    · by_cases hp1 : p1 ∈ RELAT_1.rng f
      · have hnp2_ca : p2 ∉ RELAT_1.rng (FINSEQ_5.cutAfter f p1) := fun hca => by
          have hdecomp := th76 hf hp1
          have hcb_s := cutBefore_isFinSequence hf (p := p1)
          have hdrop_ca := RFINSEQ.drop_isFinSequence (FINSEQ_5.cutAfter f p1) FUNCT_3.one
          have hidx_ca_ne1 : FINSEQ_4.indexOf p2 (FINSEQ_5.cutAfter f p1) ≠ FUNCT_3.one := fun h1 => by
            have heq := FINSEQ_5.th38 (cutAfter_isFinSequence hf) hca
            rw [h1, FINSEQ_5.th53 f p1] at heq; exact h12 heq
          have hp2_dca : p2 ∈ RELAT_1.rng (RFINSEQ.drop (FINSEQ_5.cutAfter f p1) FUNCT_3.one) :=
            th78 (cutAfter_isFinSequence hf) hca hidx_ca_ne1
          have hjo' : FINSEQ_4.justOnceValues ((FINSEQ_5.cutBefore f p1) ^ᶠ (RFINSEQ.drop (FINSEQ_5.cutAfter f p1) FUNCT_3.one)) p2 :=
            hdecomp.symm ▸ hjo
          have hsd := th16 hcb_s hdrop_ca hjo'
          rw [XBOOLE_0.def6, XBOOLE_0.def3, XBOOLE_0.def5, XBOOLE_0.def5] at hsd
          exact hsd.elim (fun h => h.2 hp2_dca) (fun h => h.2 hcb)
        exact th103 hf hne1 ((XBOOLE_0.def5 _ _ _).mpr ⟨hp2_f, hnp2_ca⟩)
      · unfold Rotate; rw [ite_eq_right hp1]
    · exact th102 hf ((XBOOLE_0.def5 _ _ _).mpr ⟨hp2_f, hcb⟩)

/-- `FINSEQ_6:105`: `f is circular ∧ f just_once_values p2 → Rotate(Rotate(f, p1), p2) = Rotate(f, p2)`. -/
theorem th105 {f p1 p2 : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hcirc : isCircular f) (hjo : FINSEQ_4.justOnceValues f p2) :
    Rotate (Rotate f p1) p2 = Rotate f p2 := by
  have hp2_f : p2 ∈ RELAT_1.rng f := ((FINSEQ_4.th28 hf).mp hjo).1
  by_cases htr : ZFMISC_1.isTrivial f
  · have hne : f ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff p2).mp (RELAT_1.th38.2 ▸ h0 ▸ hp2_f)
    have h1_in : FUNCT_3.one ∈ RELAT_1.dom f :=
      (mem_dom_iff hf).mpr ⟨one_nat, le_refl_nat one_nat,
        le_trans_nat one_nat (FINSEQ_4.def4_isNatural hf) (FINSEQ_1.len_isNatural hf) (FINSEQ_4.th21 hf hp2_f).1 (FINSEQ_4.th21 hf hp2_f).2⟩
    have hf_eq : f = FINSEQ_1.singletonSeq p2 := by
      have hlen1 : FINSEQ_1.len f = FUNCT_3.one := by
        have hlf_dom : FINSEQ_1.len f ∈ RELAT_1.dom f :=
          (mem_dom_iff hf).mpr ⟨FINSEQ_1.len_isNatural hf, ((mem_dom_iff hf).mp h1_in).2.2, le_refl_nat (FINSEQ_1.len_isNatural hf)⟩
        have heq := htr _ _ ((FUNCT_1.th1 hf.1.2).mpr ⟨h1_in, rfl⟩) ((FUNCT_1.th1 hf.1.2).mpr ⟨hlf_dom, rfl⟩)
        exact (XTUPLE_0.th1 heq).1.symm
      refine finseq_ext hf (FINSEQ_1.singletonSeq_isFinSequence p2) (hlen1.trans (single_spec p2).1.symm) fun i hiN h1 hle => ?_
      rw [hlen1] at hle
      have hi1 := le_antisymm_nat hiN one_nat hle h1; subst hi1
      obtain ⟨k, hk, hval⟩ := (FUNCT_1.def3 hf.1.2).mp hp2_f
      obtain ⟨hkN, h1k, hkle⟩ := (mem_dom_iff hf).mp hk
      rw [hlen1] at hkle
      have hk1 := le_antisymm_nat hkN one_nat hkle h1k
      rw [hk1] at hval; rw [(single_spec p2).2]; exact hval.symm
    rw [hf_eq]
    by_cases h12 : p1 = p2
    · subst h12; rw [th94 p1, th94 p1]
    · have hnp1 : p1 ∉ RELAT_1.rng (FINSEQ_1.singletonSeq p2) := fun h => by
        obtain ⟨i, hi, heq⟩ := (FUNCT_1.def3 (FINSEQ_1.singletonSeq_isFinSequence p2).1.2).mp h
        obtain ⟨hiN, h1, hle⟩ := (mem_dom_iff (FINSEQ_1.singletonSeq_isFinSequence p2)).mp hi
        rw [(single_spec p2).1] at hle
        have hi1 := le_antisymm_nat hiN one_nat hle h1
        rw [hi1, (single_spec p2).2] at heq; exact h12 heq
      unfold Rotate; rw [ite_eq_right hnp1]
  · exact th104 hf (by rw [th100 hf hcirc htr]; exact hp2_f) hjo

/-- `FINSEQ_6:106`: `f is circular ∧ f just_once_values p → Rev (Rotate(f, p)) = Rotate(Rev f, p)`. -/
theorem th106 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hcirc : isCircular f) (hjo : FINSEQ_4.justOnceValues f p) :
    FINSEQ_5.Rev (Rotate f p) = Rotate (FINSEQ_5.Rev f) p := by
  have hp : p ∈ RELAT_1.rng f := ((FINSEQ_4.th28 hf).mp hjo).1
  have hrev := (FINSEQ_5.def3 hf).1
  have hp_r : p ∈ RELAT_1.rng (FINSEQ_5.Rev f) := (FINSEQ_5.th57 hf).2 ▸ hp
  have hne : f ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff p).mp (RELAT_1.th38.2 ▸ h0 ▸ hp)
  have h1_dom : FUNCT_3.one ∈ RELAT_1.dom f :=
    (mem_dom_iff hf).mpr ⟨one_nat, le_refl_nat one_nat,
      le_trans_nat one_nat (FINSEQ_4.def4_isNatural hf) (FINSEQ_1.len_isNatural hf) (FINSEQ_4.th21 hf hp).1 (FINSEQ_4.th21 hf hp).2⟩
  have hrev_last : PARTFUN1.apply_at (FINSEQ_5.Rev f) FUNCT_3.one = PARTFUN1.apply_at f FUNCT_3.one := by
    show FUNCT_1.apply (FINSEQ_5.Rev f) FUNCT_3.one = FUNCT_1.apply f FUNCT_3.one
    rw [FINSEQ_5.th58 hf h1_dom, ← XCMPLX_1.th27 (nat_isComplex (FINSEQ_1.len_isNatural hf)) (nat_isComplex one_nat)]
    exact hcirc.symm
  -- Direct index-wise equality via FINSEQ_5.th64 and th87/th88!
  by_cases hp1 : FINSEQ_4.indexOf p f = FUNCT_3.one
  · have hfp1 : PARTFUN1.apply_at f FUNCT_3.one = p := by rw [← hp1]; exact FINSEQ_5.th38 hf hp
    rw [← hfp1, th89 hf, ← hrev_last, th89 hrev]
  · -- Rev ((f :- p) ^ ((f -: p) /^ 1)) = Rev ((f -: p) /^ 1) ^ Rev (f :- p)
    -- and (Rev f :- p) ^ ((Rev f -: p) /^ 1) = (Rev (f -: p)) ^ ((Rev (f :- p)) /^ 1)
    have hca := cutAfter_isFinSequence hf (p := p)
    have hcb := cutBefore_isFinSequence hf (p := p)
    have h1_lt_p : FUNCT_3.one <ᵉ FINSEQ_4.indexOf p f := ⟨(FINSEQ_4.th21 hf hp).1, fun h => hp1 h.symm⟩
    have hcb_len : FINSEQ_1.len (FINSEQ_5.cutBefore f p) = FINSEQ_4.indexOf p f := FINSEQ_5.th42 hf hp
    have hca_len : FINSEQ_1.len (FINSEQ_5.cutAfter f p) = FINSEQ_1.len f -ᶜ FINSEQ_4.indexOf p f +ᶜ FUNCT_3.one := FINSEQ_5.th50 hf hp
    have hrev_drop_cb : FINSEQ_5.Rev (RFINSEQ.drop (FINSEQ_5.cutBefore f p) FUNCT_3.one) =
        FINSEQ_1.cut (FINSEQ_5.Rev (FINSEQ_5.cutBefore f p)) (FINSEQ_4.indexOf p f -ᶜ FUNCT_3.one) := by
      refine th84 hcb (sub_nat_of_le (FINSEQ_4.def4_isNatural hf) one_nat h1_lt_p.1) one_nat ?_
      rw [hcb_len]; exact (XCMPLX_1.th27 (nat_isComplex (FINSEQ_4.def4_isNatural hf)) (nat_isComplex one_nat)).symm
    have hcb_last : FUNCT_1.apply (FINSEQ_5.Rev (FINSEQ_5.cutBefore f p)) (FINSEQ_4.indexOf p f) = PARTFUN1.apply_at f FUNCT_3.one := by
      have hk_dom : FINSEQ_4.indexOf p f ∈ RELAT_1.dom (FINSEQ_5.cutBefore f p) :=
        (mem_dom_iff hcb).mpr ⟨FINSEQ_4.def4_isNatural hf, h1_lt_p.1, hcb_len.symm ▸ le_refl_nat (FINSEQ_4.def4_isNatural hf)⟩
      rw [FINSEQ_5.th58 hcb hk_dom, hcb_len, XCMPLX_1.th14 (nat_isComplex (FINSEQ_4.def4_isNatural hf)), zero_add_nat one_nat]
      exact FINSEQ_5.th44 hf hp
    have hca_first : PARTFUN1.apply_at (FINSEQ_5.Rev (FINSEQ_5.cutAfter f p)) FUNCT_3.one = PARTFUN1.apply_at f FUNCT_3.one := by
      have h1_dom_ca : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_5.cutAfter f p) :=
        (mem_dom_iff hca).mpr ⟨one_nat, le_refl_nat one_nat, by
          rw [hca_len, XCMPLX_0.add_comm (nat_isComplex (sub_nat_of_le (FINSEQ_1.len_isNatural hf) (FINSEQ_4.def4_isNatural hf) (FINSEQ_4.th21 hf hp).2)) (nat_isComplex one_nat)]
          exact NAT_1.th11 one_nat (sub_nat_of_le (FINSEQ_1.len_isNatural hf) (FINSEQ_4.def4_isNatural hf) (FINSEQ_4.th21 hf hp).2)⟩
      show FUNCT_1.apply (FINSEQ_5.Rev (FINSEQ_5.cutAfter f p)) FUNCT_3.one = FUNCT_1.apply f FUNCT_3.one
      rw [FINSEQ_5.th58 hca h1_dom_ca, ← XCMPLX_1.th27 (nat_isComplex (FINSEQ_1.len_isNatural hca)) (nat_isComplex one_nat)]
      rw [hca_len, th41 hf hp]
      have hsa := FINSEQ_4.suffixAfter_isFinSequence hf hp
      have hsa_len : FINSEQ_1.len (FINSEQ_4.suffixAfter f p) = FINSEQ_1.len f -ᶜ FINSEQ_4.indexOf p f := by
        rw [FINSEQ_5.th35 hf hp, (RFINSEQ.def1_pos hf (FINSEQ_4.def4_isNatural hf) (FINSEQ_4.th21 hf hp).2).1]
      by_cases hsa0 : FINSEQ_4.suffixAfter f p = ∅
      · have hlf_eq : FINSEQ_1.len f = FINSEQ_4.indexOf p f := by
          have h0 : FINSEQ_1.len f -ᶜ FINSEQ_4.indexOf p f = ∅ := by rw [← hsa_len, hsa0]; exact FINSEQ_1.len_empty
          have h := XCMPLX_1.th27 (nat_isComplex (FINSEQ_1.len_isNatural hf)) (nat_isComplex (FINSEQ_4.def4_isNatural hf (x := p)))
          rw [h0, zero_add_nat (FINSEQ_4.def4_isNatural hf)] at h; exact h
        rw [hsa0, (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence p)).1, hlf_eq,
            XCMPLX_1.th14 (nat_isComplex (FINSEQ_4.def4_isNatural hf)), zero_add_nat one_nat, (single_spec p).2]
        have hf_last : FUNCT_1.apply f (FINSEQ_1.len f) = p := by rw [hlf_eq]; exact FINSEQ_4.th19 hf hp
        exact hf_last.symm.trans hcirc.symm
      · have hidx_eq : FINSEQ_1.len f -ᶜ FINSEQ_4.indexOf p f +ᶜ FUNCT_3.one =
            FINSEQ_1.len ((FINSEQ_1.singletonSeq p) ^ᶠ (FINSEQ_4.suffixAfter f p)) := by
          rw [FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence p) hsa, (single_spec p).1, hsa_len,
              XCMPLX_0.add_comm (nat_isComplex one_nat) (nat_isComplex (sub_nat_of_le (FINSEQ_1.len_isNatural hf) (FINSEQ_4.def4_isNatural hf) (FINSEQ_4.th21 hf hp).2))]
        rw [hidx_eq, concat_last (FINSEQ_1.singletonSeq_isFinSequence p) hsa hsa0, FINSEQ_5.th35 hf hp]
        have hd := RFINSEQ.def1_pos hf (FINSEQ_4.def4_isNatural hf) (FINSEQ_4.th21 hf hp).2
        have hld_dom : FINSEQ_1.len (RFINSEQ.drop f (FINSEQ_4.indexOf p f)) ∈ RELAT_1.dom (RFINSEQ.drop f (FINSEQ_4.indexOf p f)) := by
          rw [← FINSEQ_5.th35 hf hp]
          exact (mem_dom_iff hsa).mpr ⟨FINSEQ_1.len_isNatural hsa,
            nat_pos_of_ne_zero (FINSEQ_1.len_isNatural hsa) (fun h0 => hsa0 (by
              have hdom0 : RELAT_1.dom (FINSEQ_4.suffixAfter f p) = ∅ := by
                rw [← FINSEQ_1.def3 hsa, h0]
                exact TARSKI.extensionality fun z => ⟨fun hz => by
                  obtain ⟨hn, h1, hle⟩ := (FINSEQ_1.def1 ∅ z).mp hz
                  exact (XBOOLEAN.TRUE_ne_FALSE (le_antisymm_nat one_nat zero_nat (le_trans_nat one_nat hn zero_nat h1 hle) (NAT_1.th2 one_nat))).elim,
                  fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩
              exact TARSKI.extensionality fun z => ⟨fun hz => by
                obtain ⟨a, b, rfl⟩ := hsa.1.1 z hz
                exact ((XBOOLE_0.empty_iff a).mp (hdom0 ▸ ((FUNCT_1.th1 hsa.1.2).mp hz).1)).elim,
                fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩)),
            le_refl_nat (FINSEQ_1.len_isNatural hsa)⟩
        rw [hd.2 _ hld_dom, hd.1, ← XCMPLX_1.th27 (nat_isComplex (FINSEQ_1.len_isNatural hf)) (nat_isComplex (FINSEQ_4.def4_isNatural hf))]
        exact hcirc.symm
    -- Now both sides equal (Rev (f -: p) | (p..f - 1)) ^ <*f/.1*> ^ (Rev (f :- p) /^ 1)!
    have hsplit_cb : FINSEQ_5.Rev (FINSEQ_5.cutBefore f p) =
        (FINSEQ_1.cut (FINSEQ_5.Rev (FINSEQ_5.cutBefore f p)) (FINSEQ_4.indexOf p f -ᶜ FUNCT_3.one)) ^ᶠ
        (FINSEQ_1.singletonSeq (PARTFUN1.apply_at f FUNCT_3.one)) := by
      have hrcb := (FINSEQ_5.def3 hcb).1
      have hcut_rcb := cut_isFinSequence hrcb (sub_nat_of_le (FINSEQ_4.def4_isNatural hf) one_nat h1_lt_p.1)
      have hsub_le : FINSEQ_4.indexOf p f -ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_5.Rev (FINSEQ_5.cutBefore f p)) := by
        rw [rev_len hcb, hcb_len]
        have h := NAT_1.th11 (sub_nat_of_le (FINSEQ_4.def4_isNatural hf) one_nat h1_lt_p.1) one_nat
        rw [← XCMPLX_1.th27 (nat_isComplex (FINSEQ_4.def4_isNatural hf)) (nat_isComplex one_nat)] at h; exact h
      have hlen_eq : FINSEQ_1.len (FINSEQ_5.Rev (FINSEQ_5.cutBefore f p)) =
          FINSEQ_1.len ((FINSEQ_1.cut (FINSEQ_5.Rev (FINSEQ_5.cutBefore f p)) (FINSEQ_4.indexOf p f -ᶜ FUNCT_3.one)) ^ᶠ
            (FINSEQ_1.singletonSeq (PARTFUN1.apply_at f FUNCT_3.one))) := by
        rw [FINSEQ_1.th22 hcut_rcb (FINSEQ_1.singletonSeq_isFinSequence _), cut_len hrcb (sub_nat_of_le (FINSEQ_4.def4_isNatural hf) one_nat h1_lt_p.1) hsub_le,
            (single_spec _).1, rev_len hcb, hcb_len]
        exact XCMPLX_1.th27 (nat_isComplex (FINSEQ_4.def4_isNatural hf)) (nat_isComplex one_nat)
      refine finseq_ext hrcb (FINSEQ_1.concat_isFinSequence hcut_rcb (FINSEQ_1.singletonSeq_isFinSequence _)) hlen_eq fun i hiN h1 hle => ?_
      rw [rev_len hcb, hcb_len] at hle
      by_cases hi_last : i = FINSEQ_4.indexOf p f
      · subst hi_last
        have h1_s : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq (PARTFUN1.apply_at f FUNCT_3.one)) :=
          (mem_dom_iff (FINSEQ_1.singletonSeq_isFinSequence _)).mpr ⟨one_nat, le_refl_nat one_nat, (single_spec _).1.symm ▸ le_refl_nat one_nat⟩
        have heq_idx : FINSEQ_1.len (FINSEQ_1.cut (FINSEQ_5.Rev (FINSEQ_5.cutBefore f p)) (FINSEQ_4.indexOf p f -ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one = FINSEQ_4.indexOf p f := by
          rw [cut_len hrcb (sub_nat_of_le (FINSEQ_4.def4_isNatural hf) one_nat h1_lt_p.1) hsub_le]
          exact (XCMPLX_1.th27 (nat_isComplex (FINSEQ_4.def4_isNatural hf)) (nat_isComplex one_nat)).symm
        have h := (FINSEQ_1.def7 hcut_rcb (FINSEQ_1.singletonSeq_isFinSequence _)).2.2 FUNCT_3.one h1_s
        rw [heq_idx, (single_spec _).2] at h
        exact hcb_last.trans h.symm
      · have hi_le_sub : i ≤ᵉ FINSEQ_4.indexOf p f -ᶜ FUNCT_3.one := by
          have h := add_one_le_of_lt hiN (FINSEQ_4.def4_isNatural hf) ⟨hle, hi_last⟩
          have h9 := (XREAL_1.th9 (nat_isReal (NAT_1.add_isNatural hiN one_nat)) (nat_isReal (FINSEQ_4.def4_isNatural hf)) (nat_isReal one_nat)).mp h
          rw [← XCMPLX_1.th26 (nat_isComplex hiN) (nat_isComplex one_nat)] at h9; exact h9
        have hi_dom_c : i ∈ RELAT_1.dom (FINSEQ_1.cut (FINSEQ_5.Rev (FINSEQ_5.cutBefore f p)) (FINSEQ_4.indexOf p f -ᶜ FUNCT_3.one)) :=
          (mem_dom_iff hcut_rcb).mpr ⟨hiN, h1, (cut_len hrcb (sub_nat_of_le (FINSEQ_4.def4_isNatural hf) one_nat h1_lt_p.1) hsub_le).symm ▸ hi_le_sub⟩
        rw [(FINSEQ_1.def7 hcut_rcb (FINSEQ_1.singletonSeq_isFinSequence _)).2.1 i hi_dom_c, cut_apply hrcb hi_dom_c]
    have hsplit_ca : FINSEQ_5.Rev (FINSEQ_5.cutAfter f p) =
        (FINSEQ_1.singletonSeq (PARTFUN1.apply_at f FUNCT_3.one)) ^ᶠ (RFINSEQ.drop (FINSEQ_5.Rev (FINSEQ_5.cutAfter f p)) FUNCT_3.one) := by
      have hrca_ne : FINSEQ_5.Rev (FINSEQ_5.cutAfter f p) ≠ ∅ :=
        Rev_nonEmpty hca (fun h0 => (XBOOLE_0.empty_iff p).mp (RELAT_1.th38.2 ▸ h0 ▸ th61 hf p))
      rw [← hca_first]; exact FINSEQ_5.th29 (FINSEQ_5.def3 hca).1 hrca_ne
    unfold Rotate
    rw [ite_eq_left hp, ite_eq_left hp_r,
        FINSEQ_5.th64 hca (RFINSEQ.drop_isFinSequence _ _),
        ← th87 hf hjo, ← th88 hf hjo,
        hrev_drop_cb]
    have hL : (FINSEQ_1.cut (FINSEQ_5.Rev (FINSEQ_5.cutBefore f p)) (FINSEQ_4.indexOf p f -ᶜ FUNCT_3.one)) ^ᶠ (FINSEQ_5.Rev (FINSEQ_5.cutAfter f p)) =
        (FINSEQ_1.cut (FINSEQ_5.Rev (FINSEQ_5.cutBefore f p)) (FINSEQ_4.indexOf p f -ᶜ FUNCT_3.one)) ^ᶠ
        ((FINSEQ_1.singletonSeq (PARTFUN1.apply_at f FUNCT_3.one)) ^ᶠ (RFINSEQ.drop (FINSEQ_5.Rev (FINSEQ_5.cutAfter f p)) FUNCT_3.one)) :=
      congrArg (fun z => (FINSEQ_1.cut (FINSEQ_5.Rev (FINSEQ_5.cutBefore f p)) (FINSEQ_4.indexOf p f -ᶜ FUNCT_3.one)) ^ᶠ z) hsplit_ca
    have hR : (FINSEQ_5.Rev (FINSEQ_5.cutBefore f p)) ^ᶠ (RFINSEQ.drop (FINSEQ_5.Rev (FINSEQ_5.cutAfter f p)) FUNCT_3.one) =
        ((FINSEQ_1.cut (FINSEQ_5.Rev (FINSEQ_5.cutBefore f p)) (FINSEQ_4.indexOf p f -ᶜ FUNCT_3.one)) ^ᶠ
          (FINSEQ_1.singletonSeq (PARTFUN1.apply_at f FUNCT_3.one))) ^ᶠ
        (RFINSEQ.drop (FINSEQ_5.Rev (FINSEQ_5.cutAfter f p)) FUNCT_3.one) :=
      congrArg (fun z => z ^ᶠ (RFINSEQ.drop (FINSEQ_5.Rev (FINSEQ_5.cutAfter f p)) FUNCT_3.one)) hsplit_cb
    exact hL.trans ((FINSEQ_1.th32 (cut_isFinSequence (FINSEQ_5.def3 hcb).1 (sub_nat_of_le (FINSEQ_4.def4_isNatural hf) one_nat h1_lt_p.1)) (FINSEQ_1.singletonSeq_isFinSequence (PARTFUN1.apply_at f FUNCT_3.one)) (RFINSEQ.drop_isFinSequence (FINSEQ_5.Rev (FINSEQ_5.cutAfter f p)) FUNCT_3.one)).symm.trans hR.symm)

/-- `FINSEQ_6:107`: every trivial FinSequence of `D` is empty or a singleton `<*x*>` with `x ∈ D`. -/
theorem th107 {D f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequenceOf D f)
    (htr : ZFMISC_1.isTrivial f) :
    f = ∅ ∨ ∃ x, x ∈ D ∧ f = FINSEQ_1.singletonSeq x := by
  by_cases h0 : f = ∅
  · exact Or.inl h0
  · refine Or.inr ⟨PARTFUN1.apply_at f FUNCT_3.one, hf.2 _ (th42 hf.1 h0), ?_⟩
    have hr := th42 hf.1 h0
    have h1_le : FUNCT_3.one ≤ᵉ FINSEQ_1.len f :=
      le_trans_nat one_nat (FINSEQ_4.def4_isNatural hf.1) (FINSEQ_1.len_isNatural hf.1) (FINSEQ_4.th21 hf.1 hr).1 (FINSEQ_4.th21 hf.1 hr).2
    have h1_in : FUNCT_3.one ∈ RELAT_1.dom f := (mem_dom_iff hf.1).mpr ⟨one_nat, le_refl_nat one_nat, h1_le⟩
    have hlf_in : FINSEQ_1.len f ∈ RELAT_1.dom f := (mem_dom_iff hf.1).mpr ⟨FINSEQ_1.len_isNatural hf.1, h1_le, le_refl_nat (FINSEQ_1.len_isNatural hf.1)⟩
    have hlen1 : FINSEQ_1.len f = FUNCT_3.one :=
      (XTUPLE_0.th1 (htr _ _ ((FUNCT_1.th1 hf.1.1.2).mpr ⟨h1_in, rfl⟩) ((FUNCT_1.th1 hf.1.1.2).mpr ⟨hlf_in, rfl⟩))).1.symm
    refine finseq_ext hf.1 (FINSEQ_1.singletonSeq_isFinSequence _) (hlen1.trans (single_spec _).1.symm) fun i hiN h1 hle => ?_
    rw [hlen1] at hle
    have hi1 := le_antisymm_nat hiN one_nat hle h1; subst hi1
    exact ((single_spec _).2).symm

-- ============================================================================
-- Section 4: mid(f, k1, k2) and index/length/Rev/rng properties (Def3, th108–th126)
-- ============================================================================

/-- `FINSEQ_6:108`: `len p < i ∧ (i ≤ len p + len q ∨ i ≤ len (p ^ q)) → (p ^ q).i = q.(i - len p)`. -/
theorem th108 {p q i : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) (hi : ORDINAL1.isNatural i)
    (hlt : FINSEQ_1.len p <ᵉ i)
    (hle : i ≤ᵉ FINSEQ_1.len p +ᶜ FINSEQ_1.len q ∨ i ≤ᵉ FINSEQ_1.len (p ^ᶠ q)) :
    FUNCT_1.apply (p ^ᶠ q) i = FUNCT_1.apply q (i -ᶜ FINSEQ_1.len p) := by
  have hlpN := FINSEQ_1.len_isNatural hp
  have hlqN := FINSEQ_1.len_isNatural hq
  have hle' : i ≤ᵉ FINSEQ_1.len p +ᶜ FINSEQ_1.len q := hle.elim id (fun h => FINSEQ_1.th22 hp hq ▸ h)
  let j := i -ᶜ FINSEQ_1.len p
  have hjN : ORDINAL1.isNatural j := sub_nat_of_le hi hlpN hlt.1
  have hj_add : FINSEQ_1.len p +ᶜ j = i := by
    rw [XCMPLX_0.add_comm (nat_isComplex hlpN) (nat_isComplex hjN)]
    exact (XCMPLX_1.th27 (nat_isComplex hi) (nat_isComplex hlpN)).symm
  have h1j : FUNCT_3.one ≤ᵉ j := nat_pos_of_ne_zero hjN fun hj0 => by
    have h := hj_add
    rw [hj0, XCMPLX_0.add_comm (nat_isComplex hlpN) (nat_isComplex zero_nat), zero_add_nat hlpN] at h
    exact hlt.2 h
  have hj_leq : j ≤ᵉ FINSEQ_1.len q := (add_le_add_left_iff_nat hlpN hjN hlqN).mp (hj_add.symm ▸ hle')
  have hj_dom : j ∈ RELAT_1.dom q := (mem_dom_iff hq).mpr ⟨hjN, h1j, hj_leq⟩
  have h := (FINSEQ_1.def7 hp hq).2.2 j hj_dom; rw [hj_add] at h; exact h

/-- `FINSEQ_6:109`: for `1 ≤ len f`, `(f ^ <*x*>).1 = f.1 = f/.1` and `(<*x*> ^ f).(len f + 1) = f.(len f) = f/.(len f)`. -/
theorem th109 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (h1 : FUNCT_3.one ≤ᵉ FINSEQ_1.len f) (x : TarskiSet.{u}) :
    FUNCT_1.apply (f ^ᶠ (FINSEQ_1.singletonSeq x)) FUNCT_3.one = FUNCT_1.apply f FUNCT_3.one ∧
    FUNCT_1.apply (f ^ᶠ (FINSEQ_1.singletonSeq x)) FUNCT_3.one = PARTFUN1.apply_at f FUNCT_3.one ∧
    FUNCT_1.apply ((FINSEQ_1.singletonSeq x) ^ᶠ f) (FINSEQ_1.len f +ᶜ FUNCT_3.one) = FUNCT_1.apply f (FINSEQ_1.len f) ∧
    FUNCT_1.apply ((FINSEQ_1.singletonSeq x) ^ᶠ f) (FINSEQ_1.len f +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f (FINSEQ_1.len f) := by
  have h1_dom : FUNCT_3.one ∈ RELAT_1.dom f := (mem_dom_iff hf).mpr ⟨one_nat, le_refl_nat one_nat, h1⟩
  have hlf_dom : FINSEQ_1.len f ∈ RELAT_1.dom f := (mem_dom_iff hf).mpr ⟨FINSEQ_1.len_isNatural hf, h1, le_refl_nat (FINSEQ_1.len_isNatural hf)⟩
  have hfirst := (FINSEQ_1.def7 hf (FINSEQ_1.singletonSeq_isFinSequence x)).2.1 FUNCT_3.one h1_dom
  have hlast : FUNCT_1.apply ((FINSEQ_1.singletonSeq x) ^ᶠ f) (FINSEQ_1.len f +ᶜ FUNCT_3.one) = FUNCT_1.apply f (FINSEQ_1.len f) := by
    rw [XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hf)) (nat_isComplex one_nat), ← (single_spec x).1]
    exact (FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence x) hf).2.2 (FINSEQ_1.len f) hlf_dom
  exact ⟨hfirst, hfirst, hlast, hlast⟩

/-- `FINSEQ_6:110`: `len f = 1 → Rev f = f`. -/
theorem th110 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (h1 : FINSEQ_1.len f = FUNCT_3.one) :
    FINSEQ_5.Rev f = f := by
  refine finseq_ext (FINSEQ_5.def3 hf).1 hf (rev_len hf) fun i hiN h1i hle => ?_
  rw [rev_len hf, h1] at hle
  have hi1 := le_antisymm_nat hiN one_nat hle h1i; subst hi1
  have h1_dom : FUNCT_3.one ∈ RELAT_1.dom f := (mem_dom_iff hf).mpr ⟨one_nat, le_refl_nat one_nat, h1.symm ▸ le_refl_nat one_nat⟩
  rw [FINSEQ_5.th58 hf h1_dom, h1, XCMPLX_1.th14 (nat_isComplex one_nat), zero_add_nat one_nat]

/-- `FINSEQ_6:111`: `len (f /^ k) = len f -' k`. -/
theorem th111 {D f k : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequenceOf D f) (hk : ORDINAL1.isNatural k) :
    FINSEQ_1.len (RFINSEQ.drop f k) = XREAL_0.subPlus (FINSEQ_1.len f) k :=
  RFINSEQ.th29 hf hk

/-- `FINSEQ_6:112`: `(f /^ l1) | (l2 -' l1) = (f | l2) /^ l1`. -/
theorem th112 {f l1 l2 : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hl1 : ORDINAL1.isNatural l1) (hl2 : ORDINAL1.isNatural l2) :
    FINSEQ_1.cut (RFINSEQ.drop f l1) (XREAL_0.subPlus l2 l1) = RFINSEQ.drop (FINSEQ_1.cut f l2) l1 :=
  FINSEQ_5.th80 hf hl1 hl2

/-- `FINSEQ_6:def 3` (`Def3`): `mid(f, k1, k2)`. -/
noncomputable def mid (f k1 k2 : TarskiSet.{u}) : TarskiSet.{u} :=
  if k1 ≤ᵉ k2
  then FINSEQ_1.cut (RFINSEQ.drop f (XREAL_0.subPlus k1 FUNCT_3.one)) (XREAL_0.subPlus k2 k1 +ᶜ FUNCT_3.one)
  else FINSEQ_5.Rev (FINSEQ_1.cut (RFINSEQ.drop f (XREAL_0.subPlus k2 FUNCT_3.one)) (XREAL_0.subPlus k1 k2 +ᶜ FUNCT_3.one))

private theorem le_of_zero_le_sub {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (h : (∅ : TarskiSet.{u}) ≤ᵉ (a -ᶜ b)) : b ≤ᵉ a := by
  have h6 := (XREAL_1.th6 (nat_isReal zero_nat) (XREAL_0.sub_isReal (nat_isReal ha) (nat_isReal hb)) (nat_isReal hb)).mp h
  rw [zero_add_nat hb, ← XCMPLX_1.th27 (nat_isComplex ha) (nat_isComplex hb)] at h6
  exact h6

private theorem subPlus_isNatural {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    ORDINAL1.isNatural (XREAL_0.subPlus a b) := by
  unfold XREAL_0.subPlus
  split
  · rename_i h
    exact sub_nat_of_le ha hb (le_of_zero_le_sub ha hb h)
  · exact zero_nat

theorem mid_isFinSequence {f k1 k2 : TarskiSet.{u}}
    (hk1 : ORDINAL1.isNatural k1) (hk2 : ORDINAL1.isNatural k2) :
    FINSEQ_1.isFinSequence (mid f k1 k2) := by
  unfold mid
  split
  · exact cut_isFinSequence (RFINSEQ.drop_isFinSequence _ _) (NAT_1.add_isNatural (subPlus_isNatural hk2 hk1) one_nat)
  · exact (FINSEQ_5.def3 (cut_isFinSequence (RFINSEQ.drop_isFinSequence _ _) (NAT_1.add_isNatural (subPlus_isNatural hk1 hk2) one_nat))).1

/-- `FINSEQ_6:119` (helper before redefinition): `rng (mid(f, k1, k2)) ⊆ rng f`. -/
theorem th119 {f k1 k2 : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hk1 : ORDINAL1.isNatural k1) (hk2 : ORDINAL1.isNatural k2) :
    RELAT_1.rng (mid f k1 k2) ⊆ RELAT_1.rng f := by
  intro y hy
  unfold mid at hy
  split at hy
  · have hcut := cut_isFinSequence (RFINSEQ.drop_isFinSequence f (XREAL_0.subPlus k1 FUNCT_3.one))
      (NAT_1.add_isNatural (subPlus_isNatural hk2 hk1) one_nat)
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hcut.1.2).mp hy
    rw [cut_apply (RFINSEQ.drop_isFinSequence _ _) hi]
    have hi_d : i ∈ RELAT_1.dom (RFINSEQ.drop f (XREAL_0.subPlus k1 FUNCT_3.one)) :=
      ((XBOOLE_0.def4 _ _ i).mp (RELAT_1.th61 ▸ hi)).1
    exact FINSEQ_5.th33 hf (subPlus_isNatural hk1 one_nat) _
      ((FUNCT_1.def3 (RFINSEQ.drop_isFinSequence _ _).1.2).mpr ⟨i, hi_d, rfl⟩)
  · have hcut := cut_isFinSequence (RFINSEQ.drop_isFinSequence f (XREAL_0.subPlus k2 FUNCT_3.one))
      (NAT_1.add_isNatural (subPlus_isNatural hk1 hk2) one_nat)
    rw [← (FINSEQ_5.th57 hcut).2] at hy
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hcut.1.2).mp hy
    rw [cut_apply (RFINSEQ.drop_isFinSequence _ _) hi]
    have hi_d : i ∈ RELAT_1.dom (RFINSEQ.drop f (XREAL_0.subPlus k2 FUNCT_3.one)) :=
      ((XBOOLE_0.def4 _ _ i).mp (RELAT_1.th61 ▸ hi)).1
    exact FINSEQ_5.th33 hf (subPlus_isNatural hk2 one_nat) _
      ((FUNCT_1.def3 (RFINSEQ.drop_isFinSequence _ _).1.2).mpr ⟨i, hi_d, rfl⟩)

/-- Redefinition of `mid(f, k1, k2)` as a `FinSequence of D`. -/
theorem mid_isFinSequenceOf {D f k1 k2 : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf D f) (hk1 : ORDINAL1.isNatural k1) (hk2 : ORDINAL1.isNatural k2) :
    FINSEQ_1.isFinSequenceOf D (mid f k1 k2) :=
  ⟨mid_isFinSequence hk1 hk2, fun y hy => hf.2 y (th119 hf.1 hk1 hk2 y hy)⟩

private theorem subPlus_eq_sub {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hle : b ≤ᵉ a) :
    XREAL_0.subPlus a b = a -ᶜ b := by
  rw [XREAL_0.def2, ite_eq_left (XREAL_1.th48 (nat_isReal hb) (nat_isReal ha) hle)]

/-- `FINSEQ_6:114`: `1 ≤ m ∧ m + n ≤ len f → (f /^ n).m = f.(m + n)`. -/
theorem th114 {f n m : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (h1m : FUNCT_3.one ≤ᵉ m) (hle : m +ᶜ n ≤ᵉ FINSEQ_1.len f) :
    FUNCT_1.apply (RFINSEQ.drop f n) m = FUNCT_1.apply f (m +ᶜ n) := by
  have hlfN := FINSEQ_1.len_isNatural hf
  have hn_le : n ≤ᵉ FINSEQ_1.len f := le_trans_nat hn (NAT_1.add_isNatural hm hn) hlfN
    (by rw [XCMPLX_0.add_comm (nat_isComplex hm) (nat_isComplex hn)]; exact NAT_1.th11 hn hm) hle
  have hd := RFINSEQ.def1_pos hf hn hn_le
  have hm_le : m ≤ᵉ FINSEQ_1.len (RFINSEQ.drop f n) := by
    rw [hd.1]
    have h9 := (XREAL_1.th9 (nat_isReal (NAT_1.add_isNatural hm hn)) (nat_isReal hlfN) (nat_isReal hn)).mp hle
    rw [← XCMPLX_1.th26 (nat_isComplex hm) (nat_isComplex hn)] at h9; exact h9
  exact hd.2 m ((mem_dom_iff (RFINSEQ.drop_isFinSequence f n)).mpr ⟨hm, h1m, hm_le⟩)

/-- `FINSEQ_6:115`: `1 ≤ i ∧ i ≤ len f → (Rev f).i = f.(len f - i + 1)`. -/
theorem th115 {f i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hi : ORDINAL1.isNatural i) (h1i : FUNCT_3.one ≤ᵉ i) (hle : i ≤ᵉ FINSEQ_1.len f) :
    FUNCT_1.apply (FINSEQ_5.Rev f) i = FUNCT_1.apply f ((FINSEQ_1.len f -ᶜ i) +ᶜ FUNCT_3.one) :=
  FINSEQ_5.th58 hf ((mem_dom_iff hf).mpr ⟨hi, h1i, hle⟩)

/-- `FINSEQ_6:113`: `1 ≤ k1 ≤ len f ∧ 1 ≤ k2 ≤ len f → Rev (mid(f, k1, k2)) = mid(Rev f, len f -' k2 + 1, len f -' k1 + 1)`. -/
theorem th113 {f k1 k2 : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hk1 : ORDINAL1.isNatural k1) (hk2 : ORDINAL1.isNatural k2)
    (h1k1 : FUNCT_3.one ≤ᵉ k1) (hk1le : k1 ≤ᵉ FINSEQ_1.len f)
    (h1k2 : FUNCT_3.one ≤ᵉ k2) (hk2le : k2 ≤ᵉ FINSEQ_1.len f) :
    FINSEQ_5.Rev (mid f k1 k2) =
      mid (FINSEQ_5.Rev f) (XREAL_0.subPlus (FINSEQ_1.len f) k2 +ᶜ FUNCT_3.one)
        (XREAL_0.subPlus (FINSEQ_1.len f) k1 +ᶜ FUNCT_3.one) := by
  have hlfN := FINSEQ_1.len_isNatural hf
  have hrev := (FINSEQ_5.def3 hf).1
  rw [subPlus_eq_sub hlfN hk2 hk2le, subPlus_eq_sub hlfN hk1 hk1le]
  let a := (FINSEQ_1.len f -ᶜ k2) +ᶜ FUNCT_3.one
  let b := (FINSEQ_1.len f -ᶜ k1) +ᶜ FUNCT_3.one
  have haN : ORDINAL1.isNatural a := NAT_1.add_isNatural (sub_nat_of_le hlfN hk2 hk2le) one_nat
  have hbN : ORDINAL1.isNatural b := NAT_1.add_isNatural (sub_nat_of_le hlfN hk1 hk1le) one_nat
  have h_core : ∀ x y, ORDINAL1.isNatural x → ORDINAL1.isNatural y →
      FUNCT_3.one ≤ᵉ x → x ≤ᵉ y → y ≤ᵉ FINSEQ_1.len f →
      FINSEQ_5.Rev (FINSEQ_1.cut (RFINSEQ.drop f (XREAL_0.subPlus x FUNCT_3.one)) (XREAL_0.subPlus y x +ᶜ FUNCT_3.one)) =
      FINSEQ_1.cut (RFINSEQ.drop (FINSEQ_5.Rev f) (XREAL_0.subPlus ((FINSEQ_1.len f -ᶜ y) +ᶜ FUNCT_3.one) FUNCT_3.one))
        (XREAL_0.subPlus ((FINSEQ_1.len f -ᶜ x) +ᶜ FUNCT_3.one) ((FINSEQ_1.len f -ᶜ y) +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) := by
    intro x y hx hy h1x hxy hyle
    have hxle : x ≤ᵉ FINSEQ_1.len f := le_trans_nat hx hy hlfN hxy hyle
    have h1y : FUNCT_3.one ≤ᵉ y := le_trans_nat one_nat hx hy h1x hxy
    have hsub_yN := sub_nat_of_le hlfN hy hyle
    have hsub_xN := sub_nat_of_le hlfN hx hxle
    have hsub_x1N := sub_nat_of_le hx one_nat h1x
    have hsub_yxN := sub_nat_of_le hy hx hxy
    have hle_ab : (FINSEQ_1.len f -ᶜ y) +ᶜ FUNCT_3.one ≤ᵉ (FINSEQ_1.len f -ᶜ x) +ᶜ FUNCT_3.one :=
      (XREAL_1.th6 (nat_isReal hsub_yN) (nat_isReal hsub_xN) (nat_isReal one_nat)).mp
        ((XREAL_1.th10 (nat_isReal hx) (nat_isReal hy) (nat_isReal hlfN)).mp hxy)
    have h1_le_y1 : FUNCT_3.one ≤ᵉ (FINSEQ_1.len f -ᶜ y) +ᶜ FUNCT_3.one := by
      rw [XCMPLX_0.add_comm (nat_isComplex hsub_yN) (nat_isComplex one_nat)]; exact NAT_1.th11 one_nat hsub_yN
    rw [subPlus_eq_sub hx one_nat h1x, subPlus_eq_sub hy hx hxy,
        subPlus_eq_sub (NAT_1.add_isNatural hsub_yN one_nat) one_nat h1_le_y1,
        ← XCMPLX_1.th26 (nat_isComplex hsub_yN) (nat_isComplex one_nat),
        subPlus_eq_sub (NAT_1.add_isNatural hsub_xN one_nat) (NAT_1.add_isNatural hsub_yN one_nat) hle_ab]
    have hdiff_eq : ((FINSEQ_1.len f -ᶜ x) +ᶜ FUNCT_3.one) -ᶜ ((FINSEQ_1.len f -ᶜ y) +ᶜ FUNCT_3.one) = y -ᶜ x := by
      have hlfC := nat_isComplex hlfN; have hxC := nat_isComplex hx; have hyC := nat_isComplex hy; have h1C := nat_isComplex one_nat
      rw [XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex hlfC hxC) h1C,
          XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex hlfC hyC) h1C,
          add_sub_add_left one_nat hsub_xN hsub_yN]
      have h1 := XCMPLX_1.th27 hlfC hyC
      have h2 := XCMPLX_1.th27 hlfC hxC
      have h3 : (FINSEQ_1.len f -ᶜ x) -ᶜ (FINSEQ_1.len f -ᶜ y) = y -ᶜ x := by
        refine XCMPLX_1.th2 (XCMPLX_0.sub_isComplex (XCMPLX_0.sub_isComplex hlfC hxC) (XCMPLX_0.sub_isComplex hlfC hyC))
          (XCMPLX_0.sub_isComplex hyC hxC) (XCMPLX_0.sub_isComplex hlfC hyC) ?_
        rw [← XCMPLX_1.th27 (XCMPLX_0.sub_isComplex hlfC hxC) (XCMPLX_0.sub_isComplex hlfC hyC),
            XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex hyC hxC) (XCMPLX_0.sub_isComplex hlfC hyC),
            ← add_sub_assoc_nat hsub_yN hy hx, ← h1]
      exact h3
    rw [hdiff_eq]
    have hL_drop := RFINSEQ.def1_pos hf hsub_x1N (le_trans_nat hsub_x1N hx hlfN (by
      have h := NAT_1.th11 hsub_x1N one_nat; rw [← XCMPLX_1.th27 (nat_isComplex hx) (nat_isComplex one_nat)] at h; exact h) hxle)
    have hR_drop := RFINSEQ.def1_pos hrev hsub_yN (by
      rw [rev_len hf]; have h := NAT_1.th11 hsub_yN hy; rw [← XCMPLX_1.th27 (nat_isComplex hlfN) (nat_isComplex hy)] at h; exact h)
    have hL_cut_le : (y -ᶜ x) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (RFINSEQ.drop f (x -ᶜ FUNCT_3.one)) := by
      rw [hL_drop.1]
      have h9 := (XREAL_1.th9 (nat_isReal hy) (nat_isReal hlfN) (nat_isReal hsub_x1N)).mp hyle
      have heq : y -ᶜ (x -ᶜ FUNCT_3.one) = (y -ᶜ x) +ᶜ FUNCT_3.one := by
        have hyC := nat_isComplex hy; have hxC := nat_isComplex hx; have h1C := nat_isComplex one_nat
        refine XCMPLX_1.th2 (XCMPLX_0.sub_isComplex hyC (XCMPLX_0.sub_isComplex hxC h1C))
          (XCMPLX_0.add_isComplex (XCMPLX_0.sub_isComplex hyC hxC) h1C) (XCMPLX_0.sub_isComplex hxC h1C) ?_
        rw [← XCMPLX_1.th27 hyC (XCMPLX_0.sub_isComplex hxC h1C),
            ← XCMPLX_1.th1 (XCMPLX_0.sub_isComplex hyC hxC) h1C (XCMPLX_0.sub_isComplex hxC h1C),
            XCMPLX_0.add_comm h1C (XCMPLX_0.sub_isComplex hxC h1C), ← XCMPLX_1.th27 hxC h1C,
            ← XCMPLX_1.th27 hyC hxC]
      rw [heq] at h9; exact h9
    have hR_cut_le : (y -ᶜ x) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (RFINSEQ.drop (FINSEQ_5.Rev f) (FINSEQ_1.len f -ᶜ y)) := by
      rw [hR_drop.1, rev_len hf, XCMPLX_1.th18 (nat_isComplex hlfN) (nat_isComplex hy)]
      have h9 := (XREAL_1.th10 (nat_isReal one_nat) (nat_isReal hx) (nat_isReal hy)).mp h1x
      have h6 := (XREAL_1.th6 (nat_isReal hsub_yxN) (nat_isReal (sub_nat_of_le hy one_nat h1y)) (nat_isReal one_nat)).mp h9
      rw [← XCMPLX_1.th27 (nat_isComplex hy) (nat_isComplex one_nat)] at h6; exact h6
    have hL_seq := cut_isFinSequence (RFINSEQ.drop_isFinSequence f (x -ᶜ FUNCT_3.one)) (NAT_1.add_isNatural hsub_yxN one_nat)
    have hR_seq := cut_isFinSequence (RFINSEQ.drop_isFinSequence (FINSEQ_5.Rev f) (FINSEQ_1.len f -ᶜ y)) (NAT_1.add_isNatural hsub_yxN one_nat)
    -- Direct finseq_ext!
    have hlen_eq : FINSEQ_1.len (FINSEQ_5.Rev (FINSEQ_1.cut (RFINSEQ.drop f (x -ᶜ FUNCT_3.one)) ((y -ᶜ x) +ᶜ FUNCT_3.one))) =
        FINSEQ_1.len (FINSEQ_1.cut (RFINSEQ.drop (FINSEQ_5.Rev f) (FINSEQ_1.len f -ᶜ y)) ((y -ᶜ x) +ᶜ FUNCT_3.one)) := by
      rw [rev_len hL_seq, cut_len (RFINSEQ.drop_isFinSequence _ _) (NAT_1.add_isNatural hsub_yxN one_nat) hL_cut_le,
          cut_len (RFINSEQ.drop_isFinSequence _ _) (NAT_1.add_isNatural hsub_yxN one_nat) hR_cut_le]
    refine finseq_ext (FINSEQ_5.def3 hL_seq).1 hR_seq hlen_eq fun i hiN h1 hle => ?_
    rw [rev_len hL_seq, cut_len (RFINSEQ.drop_isFinSequence _ _) (NAT_1.add_isNatural hsub_yxN one_nat) hL_cut_le] at hle
    have hi_L : i ∈ RELAT_1.dom (FINSEQ_1.cut (RFINSEQ.drop f (x -ᶜ FUNCT_3.one)) ((y -ᶜ x) +ᶜ FUNCT_3.one)) :=
      (mem_dom_iff hL_seq).mpr ⟨hiN, h1, (cut_len (RFINSEQ.drop_isFinSequence _ _) (NAT_1.add_isNatural hsub_yxN one_nat) hL_cut_le).symm ▸ hle⟩
    have hi_R : i ∈ RELAT_1.dom (FINSEQ_1.cut (RFINSEQ.drop (FINSEQ_5.Rev f) (FINSEQ_1.len f -ᶜ y)) ((y -ᶜ x) +ᶜ FUNCT_3.one)) :=
      (mem_dom_iff hR_seq).mpr ⟨hiN, h1, (cut_len (RFINSEQ.drop_isFinSequence _ _) (NAT_1.add_isNatural hsub_yxN one_nat) hR_cut_le).symm ▸ hle⟩
    rw [FINSEQ_5.th58 hL_seq hi_L, cut_apply (RFINSEQ.drop_isFinSequence _ _) (rev_idx_dom hL_seq hi_L),
        cut_apply (RFINSEQ.drop_isFinSequence _ _) hi_R]
    have hjL_d : ((FINSEQ_1.len (FINSEQ_1.cut (RFINSEQ.drop f (x -ᶜ FUNCT_3.one)) ((y -ᶜ x) +ᶜ FUNCT_3.one)) -ᶜ i) +ᶜ FUNCT_3.one) ∈
        RELAT_1.dom (RFINSEQ.drop f (x -ᶜ FUNCT_3.one)) :=
      ((XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ rev_idx_dom hL_seq hi_L)).1
    have hiR_d : i ∈ RELAT_1.dom (RFINSEQ.drop (FINSEQ_5.Rev f) (FINSEQ_1.len f -ᶜ y)) :=
      ((XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hi_R)).1
    rw [hL_drop.2 _ hjL_d, hR_drop.2 i hiR_d,
        cut_len (RFINSEQ.drop_isFinSequence _ _) (NAT_1.add_isNatural hsub_yxN one_nat) hL_cut_le]
    have hiy_dom : i +ᶜ (FINSEQ_1.len f -ᶜ y) ∈ RELAT_1.dom f := by
      refine (mem_dom_iff hf).mpr ⟨NAT_1.add_isNatural hiN hsub_yN,
        le_trans_nat one_nat hiN (NAT_1.add_isNatural hiN hsub_yN) h1 (NAT_1.th11 hiN hsub_yN), ?_⟩
      have hle_y : i ≤ᵉ y := le_trans_nat hiN (NAT_1.add_isNatural hsub_yxN one_nat) hy hle
        (by
          have h9 := (XREAL_1.th10 (nat_isReal one_nat) (nat_isReal hx) (nat_isReal hy)).mp h1x
          have h6 := (XREAL_1.th6 (nat_isReal hsub_yxN) (nat_isReal (sub_nat_of_le hy one_nat h1y)) (nat_isReal one_nat)).mp h9
          rw [← XCMPLX_1.th27 (nat_isComplex hy) (nat_isComplex one_nat)] at h6; exact h6)
      have hadd := (XREAL_1.th6 (nat_isReal hiN) (nat_isReal hy) (nat_isReal hsub_yN)).mp hle_y
      rw [XCMPLX_0.add_comm (nat_isComplex hy) (nat_isComplex hsub_yN),
          ← XCMPLX_1.th27 (nat_isComplex hlfN) (nat_isComplex hy)] at hadd
      exact hadd
    rw [FINSEQ_5.th58 hf hiy_dom]
    have hidx_eq : (((y -ᶜ x) +ᶜ FUNCT_3.one -ᶜ i) +ᶜ FUNCT_3.one) +ᶜ (x -ᶜ FUNCT_3.one) =
        (FINSEQ_1.len f -ᶜ (i +ᶜ (FINSEQ_1.len f -ᶜ y))) +ᶜ FUNCT_3.one := by
      have hlfC := nat_isComplex hlfN; have hxC := nat_isComplex hx; have hyC := nat_isComplex hy
      have hiC := nat_isComplex hiN; have h1C := nat_isComplex one_nat
      have hR : FINSEQ_1.len f -ᶜ (i +ᶜ (FINSEQ_1.len f -ᶜ y)) = y -ᶜ i := by
        rw [XCMPLX_0.add_comm hiC (XCMPLX_0.sub_isComplex hlfC hyC),
            XCMPLX_1.th36 hlfC (XCMPLX_0.sub_isComplex hlfC hyC) hiC,
            XCMPLX_1.th18 hlfC hyC]
      rw [hR]
      rw [← XCMPLX_1.th1 (XCMPLX_0.sub_isComplex (XCMPLX_0.add_isComplex (XCMPLX_0.sub_isComplex hyC hxC) h1C) hiC) h1C (XCMPLX_0.sub_isComplex hxC h1C),
          XCMPLX_0.add_comm h1C (XCMPLX_0.sub_isComplex hxC h1C), ← XCMPLX_1.th27 hxC h1C,
          ← XCMPLX_1.th29 (XCMPLX_0.add_isComplex (XCMPLX_0.sub_isComplex hyC hxC) h1C) hxC hiC,
          XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex hyC hxC) h1C,
          ← XCMPLX_1.th1 h1C (XCMPLX_0.sub_isComplex hyC hxC) hxC,
          ← XCMPLX_1.th27 hyC hxC,
          XCMPLX_0.add_comm h1C hyC, XCMPLX_1.th29 hyC h1C hiC]
    rw [hidx_eq]
  by_cases h12 : k1 ≤ᵉ k2
  · have hab : a ≤ᵉ b := (XREAL_1.th6 (nat_isReal (sub_nat_of_le hlfN hk2 hk2le)) (nat_isReal (sub_nat_of_le hlfN hk1 hk1le)) (nat_isReal one_nat)).mp
      ((XREAL_1.th10 (nat_isReal hk1) (nat_isReal hk2) (nat_isReal hlfN)).mp h12)
    unfold mid; rw [ite_eq_left h12, ite_eq_left hab]
    exact h_core k1 k2 hk1 hk2 h1k1 h12 hk2le
  · have h21 : k2 ≤ᵉ k1 := (XXREAL_0.le_connected (nat_isExtReal hk1) (nat_isExtReal hk2)).resolve_left h12
    have hnab : ¬ a ≤ᵉ b := fun hab => h12 ((XREAL_1.th10 (nat_isReal hk1) (nat_isReal hk2) (nat_isReal hlfN)).mpr
      ((XREAL_1.th6 (nat_isReal (sub_nat_of_le hlfN hk2 hk2le)) (nat_isReal (sub_nat_of_le hlfN hk1 hk1le)) (nat_isReal one_nat)).mpr hab))
    unfold mid; rw [ite_eq_right h12, ite_eq_right hnab]
    rw [th25 (cut_isFinSequence (RFINSEQ.drop_isFinSequence _ _) (NAT_1.add_isNatural (subPlus_isNatural hk1 hk2) one_nat))]
    have h := congrArg FINSEQ_5.Rev (h_core k2 k1 hk2 hk1 h1k2 h21 hk1le)
    rw [th25 (cut_isFinSequence (RFINSEQ.drop_isFinSequence _ _) (NAT_1.add_isNatural (subPlus_isNatural hk1 hk2) one_nat))] at h
    exact h

/-- `FINSEQ_6:116`: `1 ≤ k → mid(f, 1, k) = f | k`. -/
theorem th116 {f k : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hk : ORDINAL1.isNatural k) (h1k : FUNCT_3.one ≤ᵉ k) :
    mid f FUNCT_3.one k = FINSEQ_1.cut f k := by
  unfold mid; rw [ite_eq_left h1k, subPlus_eq_sub one_nat one_nat (le_refl_nat one_nat),
    XCMPLX_1.th14 (nat_isComplex one_nat), FINSEQ_5.th28 hf,
    subPlus_eq_sub hk one_nat h1k, ← XCMPLX_1.th27 (nat_isComplex hk) (nat_isComplex one_nat)]

/-- `FINSEQ_6:117`: `k ≤ len f → mid(f, k, len f) = f /^ (k -' 1)`. -/
theorem th117 {f k : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hk : ORDINAL1.isNatural k) (hle : k ≤ᵉ FINSEQ_1.len f) :
    mid f k (FINSEQ_1.len f) = RFINSEQ.drop f (XREAL_0.subPlus k FUNCT_3.one) := by
  have hlfN := FINSEQ_1.len_isNatural hf
  unfold mid; rw [ite_eq_left hle, subPlus_eq_sub hlfN hk hle]
  have hsubN := sub_nat_of_le hlfN hk hle
  have hk1N := subPlus_isNatural hk one_nat
  refine FINSEQ_1.th58 (RFINSEQ.drop_isFinSequence f _) (NAT_1.add_isNatural hsubN one_nat) ?_
  by_cases h1k : FUNCT_3.one ≤ᵉ k
  · rw [subPlus_eq_sub hk one_nat h1k]
    have hk1_le : k -ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := le_trans_nat (sub_nat_of_le hk one_nat h1k) hk hlfN
      (by have h := NAT_1.th11 (sub_nat_of_le hk one_nat h1k) one_nat; rw [← XCMPLX_1.th27 (nat_isComplex hk) (nat_isComplex one_nat)] at h; exact h) hle
    rw [(RFINSEQ.def1_pos hf (sub_nat_of_le hk one_nat h1k) hk1_le).1]
    have heq : FINSEQ_1.len f -ᶜ (k -ᶜ FUNCT_3.one) = (FINSEQ_1.len f -ᶜ k) +ᶜ FUNCT_3.one := by
      have hlfC := nat_isComplex hlfN; have hkC := nat_isComplex hk; have h1C := nat_isComplex one_nat
      refine XCMPLX_1.th2 (XCMPLX_0.sub_isComplex hlfC (XCMPLX_0.sub_isComplex hkC h1C))
        (XCMPLX_0.add_isComplex (XCMPLX_0.sub_isComplex hlfC hkC) h1C) (XCMPLX_0.sub_isComplex hkC h1C) ?_
      rw [← XCMPLX_1.th27 hlfC (XCMPLX_0.sub_isComplex hkC h1C),
          ← XCMPLX_1.th1 (XCMPLX_0.sub_isComplex hlfC hkC) h1C (XCMPLX_0.sub_isComplex hkC h1C),
          XCMPLX_0.add_comm h1C (XCMPLX_0.sub_isComplex hkC h1C), ← XCMPLX_1.th27 hkC h1C,
          ← XCMPLX_1.th27 hlfC hkC]
    rw [heq]; exact le_refl_nat (NAT_1.add_isNatural hsubN one_nat)
  · have hk0 : k = ∅ := NAT_1.th14 hk ⟨(XXREAL_0.le_connected (nat_isExtReal hk) (nat_isExtReal one_nat)).resolve_right h1k,
      fun h => h1k (h ▸ le_refl_nat hk)⟩
    subst hk0
    have hsp0 : XREAL_0.subPlus (∅ : TarskiSet.{u}) FUNCT_3.one = ∅ := by
      rw [XREAL_0.def2, ite_eq_right]; intro h
      have hle' := le_of_zero_le_sub zero_nat one_nat h
      exact XBOOLEAN.TRUE_ne_FALSE (le_antisymm_nat one_nat zero_nat hle' (NAT_1.th2 one_nat))
    rw [hsp0, FINSEQ_5.th28 hf]
    have hsub0 : FINSEQ_1.len f -ᶜ (∅ : TarskiSet.{u}) = FINSEQ_1.len f := by
      have h := XCMPLX_1.th26 (nat_isComplex hlfN) (nat_isComplex zero_nat)
      rw [XCMPLX_0.add_comm (nat_isComplex hlfN) (nat_isComplex zero_nat), zero_add_nat hlfN] at h; exact h.symm
    rw [hsub0]; exact NAT_1.th11 hlfN one_nat

/-- `FINSEQ_6:118`: first element, length, and pointwise values of `mid(f, k1, k2)`. -/
theorem th118 {f k1 k2 : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hk1 : ORDINAL1.isNatural k1) (hk2 : ORDINAL1.isNatural k2)
    (h1k1 : FUNCT_3.one ≤ᵉ k1) (hk1le : k1 ≤ᵉ FINSEQ_1.len f)
    (h1k2 : FUNCT_3.one ≤ᵉ k2) (hk2le : k2 ≤ᵉ FINSEQ_1.len f) :
    FUNCT_1.apply (mid f k1 k2) FUNCT_3.one = FUNCT_1.apply f k1 ∧
    (k1 ≤ᵉ k2 →
      FINSEQ_1.len (mid f k1 k2) = XREAL_0.subPlus k2 k1 +ᶜ FUNCT_3.one ∧
      ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i ≤ᵉ FINSEQ_1.len (mid f k1 k2) →
        FUNCT_1.apply (mid f k1 k2) i = FUNCT_1.apply f (XREAL_0.subPlus (i +ᶜ k1) FUNCT_3.one)) ∧
    (k2 <ᵉ k1 →
      FINSEQ_1.len (mid f k1 k2) = XREAL_0.subPlus k1 k2 +ᶜ FUNCT_3.one ∧
      ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i ≤ᵉ FINSEQ_1.len (mid f k1 k2) →
        FUNCT_1.apply (mid f k1 k2) i = FUNCT_1.apply f (XREAL_0.subPlus k1 i +ᶜ FUNCT_3.one)) := by
  have hlfN := FINSEQ_1.len_isNatural hf
  have h_le_case : ∀ x y, ORDINAL1.isNatural x → ORDINAL1.isNatural y →
      FUNCT_3.one ≤ᵉ x → x ≤ᵉ y → y ≤ᵉ FINSEQ_1.len f →
      FINSEQ_1.len (FINSEQ_1.cut (RFINSEQ.drop f (XREAL_0.subPlus x FUNCT_3.one)) (XREAL_0.subPlus y x +ᶜ FUNCT_3.one)) =
        XREAL_0.subPlus y x +ᶜ FUNCT_3.one ∧
      ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i ≤ᵉ XREAL_0.subPlus y x +ᶜ FUNCT_3.one →
        FUNCT_1.apply (FINSEQ_1.cut (RFINSEQ.drop f (XREAL_0.subPlus x FUNCT_3.one)) (XREAL_0.subPlus y x +ᶜ FUNCT_3.one)) i =
          FUNCT_1.apply f (XREAL_0.subPlus (i +ᶜ x) FUNCT_3.one) := by
    intro x y hx hy h1x hxy hyle
    have hsub_x1N := sub_nat_of_le hx one_nat h1x
    have hsub_yxN := sub_nat_of_le hy hx hxy
    rw [subPlus_eq_sub hx one_nat h1x, subPlus_eq_sub hy hx hxy]
    have hx1_le : x -ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := le_trans_nat hsub_x1N hx hlfN
      (by have h := NAT_1.th11 hsub_x1N one_nat; rw [← XCMPLX_1.th27 (nat_isComplex hx) (nat_isComplex one_nat)] at h; exact h)
      (le_trans_nat hx hy hlfN hxy hyle)
    have hd := RFINSEQ.def1_pos hf hsub_x1N hx1_le
    have hcut_le : (y -ᶜ x) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (RFINSEQ.drop f (x -ᶜ FUNCT_3.one)) := by
      rw [hd.1]
      have h9 := (XREAL_1.th9 (nat_isReal hy) (nat_isReal hlfN) (nat_isReal hsub_x1N)).mp hyle
      have heq : y -ᶜ (x -ᶜ FUNCT_3.one) = (y -ᶜ x) +ᶜ FUNCT_3.one := by
        have hyC := nat_isComplex hy; have hxC := nat_isComplex hx; have h1C := nat_isComplex one_nat
        refine XCMPLX_1.th2 (XCMPLX_0.sub_isComplex hyC (XCMPLX_0.sub_isComplex hxC h1C))
          (XCMPLX_0.add_isComplex (XCMPLX_0.sub_isComplex hyC hxC) h1C) (XCMPLX_0.sub_isComplex hxC h1C) ?_
        rw [← XCMPLX_1.th27 hyC (XCMPLX_0.sub_isComplex hxC h1C),
            ← XCMPLX_1.th1 (XCMPLX_0.sub_isComplex hyC hxC) h1C (XCMPLX_0.sub_isComplex hxC h1C),
            XCMPLX_0.add_comm h1C (XCMPLX_0.sub_isComplex hxC h1C), ← XCMPLX_1.th27 hxC h1C,
            ← XCMPLX_1.th27 hyC hxC]
      rw [heq] at h9; exact h9
    refine ⟨cut_len (RFINSEQ.drop_isFinSequence _ _) (NAT_1.add_isNatural hsub_yxN one_nat) hcut_le, fun i hiN h1i hile => ?_⟩
    have hi_dom : i ∈ RELAT_1.dom (FINSEQ_1.cut (RFINSEQ.drop f (x -ᶜ FUNCT_3.one)) ((y -ᶜ x) +ᶜ FUNCT_3.one)) :=
      (mem_dom_iff (cut_isFinSequence (RFINSEQ.drop_isFinSequence _ _) (NAT_1.add_isNatural hsub_yxN one_nat))).mpr
        ⟨hiN, h1i, (cut_len (RFINSEQ.drop_isFinSequence _ _) (NAT_1.add_isNatural hsub_yxN one_nat) hcut_le).symm ▸ hile⟩
    rw [cut_apply (RFINSEQ.drop_isFinSequence _ _) hi_dom,
        hd.2 i ((mem_dom_iff (RFINSEQ.drop_isFinSequence _ _)).mpr ⟨hiN, h1i, le_trans_nat hiN (NAT_1.add_isNatural hsub_yxN one_nat) (FINSEQ_1.len_isNatural (RFINSEQ.drop_isFinSequence _ _)) hile hcut_le⟩),
        subPlus_eq_sub (NAT_1.add_isNatural hiN hx) one_nat (le_trans_nat one_nat hiN (NAT_1.add_isNatural hiN hx) h1i (NAT_1.th11 hiN hx)),
        add_sub_assoc_nat hiN hx one_nat]
  have hpart2 : k1 ≤ᵉ k2 →
      FINSEQ_1.len (mid f k1 k2) = XREAL_0.subPlus k2 k1 +ᶜ FUNCT_3.one ∧
      ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i ≤ᵉ FINSEQ_1.len (mid f k1 k2) →
        FUNCT_1.apply (mid f k1 k2) i = FUNCT_1.apply f (XREAL_0.subPlus (i +ᶜ k1) FUNCT_3.one) := fun h12 => by
    unfold mid; rw [ite_eq_left h12]
    have hc := h_le_case k1 k2 hk1 hk2 h1k1 h12 hk2le
    exact ⟨hc.1, fun i hiN h1i hile => hc.2 i hiN h1i (hc.1 ▸ hile)⟩
  have hpart3 : k2 <ᵉ k1 →
      FINSEQ_1.len (mid f k1 k2) = XREAL_0.subPlus k1 k2 +ᶜ FUNCT_3.one ∧
      ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i ≤ᵉ FINSEQ_1.len (mid f k1 k2) →
        FUNCT_1.apply (mid f k1 k2) i = FUNCT_1.apply f (XREAL_0.subPlus k1 i +ᶜ FUNCT_3.one) := fun h21 => by
    have hn12 : ¬ k1 ≤ᵉ k2 := fun h => h21.2 (le_antisymm_nat hk2 hk1 h21.1 h)
    unfold mid; rw [ite_eq_right hn12]
    have hc := h_le_case k2 k1 hk2 hk1 h1k2 h21.1 hk1le
    have hcut_s := cut_isFinSequence (RFINSEQ.drop_isFinSequence f (XREAL_0.subPlus k2 FUNCT_3.one))
      (NAT_1.add_isNatural (subPlus_isNatural hk1 hk2) one_nat)
    have hlen_rev : FINSEQ_1.len (FINSEQ_5.Rev (FINSEQ_1.cut (RFINSEQ.drop f (XREAL_0.subPlus k2 FUNCT_3.one)) (XREAL_0.subPlus k1 k2 +ᶜ FUNCT_3.one))) =
        XREAL_0.subPlus k1 k2 +ᶜ FUNCT_3.one := by rw [rev_len hcut_s, hc.1]
    refine ⟨hlen_rev, fun i hiN h1i hile => ?_⟩
    rw [hlen_rev] at hile
    have hi_dom : i ∈ RELAT_1.dom (FINSEQ_1.cut (RFINSEQ.drop f (XREAL_0.subPlus k2 FUNCT_3.one)) (XREAL_0.subPlus k1 k2 +ᶜ FUNCT_3.one)) :=
      (mem_dom_iff hcut_s).mpr ⟨hiN, h1i, hc.1.symm ▸ hile⟩
    rw [FINSEQ_5.th58 hcut_s hi_dom, hc.1]
    have hrev_dom := rev_idx_dom hcut_s hi_dom
    obtain ⟨hjN, h1j, hjle⟩ := (mem_dom_iff hcut_s).mp hrev_dom
    rw [hc.1] at hjN h1j hjle
    rw [hc.2 _ hjN h1j hjle]
    rw [subPlus_eq_sub hk1 hk2 h21.1] at hile hjN h1j hjle ⊢
    have hi_le_k1 : i ≤ᵉ k1 := le_trans_nat hiN (NAT_1.add_isNatural (sub_nat_of_le hk1 hk2 h21.1) one_nat) hk1 hile
      (by
        have h9 := (XREAL_1.th10 (nat_isReal one_nat) (nat_isReal hk2) (nat_isReal hk1)).mp h1k2
        have h6 := (XREAL_1.th6 (nat_isReal (sub_nat_of_le hk1 hk2 h21.1)) (nat_isReal (sub_nat_of_le hk1 one_nat h1k1)) (nat_isReal one_nat)).mp h9
        rw [← XCMPLX_1.th27 (nat_isComplex hk1) (nat_isComplex one_nat)] at h6; exact h6)
    rw [subPlus_eq_sub hk1 hiN hi_le_k1,
        subPlus_eq_sub (NAT_1.add_isNatural hjN hk2) one_nat (le_trans_nat one_nat hjN (NAT_1.add_isNatural hjN hk2) h1j (NAT_1.th11 hjN hk2))]
    have hidx_eq : (((((k1 -ᶜ k2) +ᶜ FUNCT_3.one) -ᶜ i) +ᶜ FUNCT_3.one) +ᶜ k2) -ᶜ FUNCT_3.one = (k1 -ᶜ i) +ᶜ FUNCT_3.one := by
      have hk1C := nat_isComplex hk1; have hk2C := nat_isComplex hk2; have hiC := nat_isComplex hiN; have h1C := nat_isComplex one_nat
      rw [XCMPLX_0.add_comm (XCMPLX_0.add_isComplex (XCMPLX_0.sub_isComplex (XCMPLX_0.add_isComplex (XCMPLX_0.sub_isComplex hk1C hk2C) h1C) hiC) h1C) hk2C,
          add_sub_assoc_nat hk2 hjN one_nat,
          ← XCMPLX_1.th26 (XCMPLX_0.sub_isComplex (XCMPLX_0.add_isComplex (XCMPLX_0.sub_isComplex hk1C hk2C) h1C) hiC) h1C,
          XCMPLX_0.add_comm hk2C (XCMPLX_0.sub_isComplex (XCMPLX_0.add_isComplex (XCMPLX_0.sub_isComplex hk1C hk2C) h1C) hiC),
          ← XCMPLX_1.th29 (XCMPLX_0.add_isComplex (XCMPLX_0.sub_isComplex hk1C hk2C) h1C) hk2C hiC,
          XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex hk1C hk2C) h1C,
          ← XCMPLX_1.th1 h1C (XCMPLX_0.sub_isComplex hk1C hk2C) hk2C, ← XCMPLX_1.th27 hk1C hk2C,
          XCMPLX_0.add_comm h1C hk1C, XCMPLX_1.th29 hk1C h1C hiC]
    rw [hidx_eq]
  refine ⟨?_, hpart2, hpart3⟩
  rcases XXREAL_0.le_connected (nat_isExtReal hk1) (nat_isExtReal hk2) with h12 | h21
  · have h := hpart2 h12
    have h1le : FUNCT_3.one ≤ᵉ FINSEQ_1.len (mid f k1 k2) := by
      rw [h.1, XCMPLX_0.add_comm (nat_isComplex (subPlus_isNatural hk2 hk1)) (nat_isComplex one_nat)]
      exact NAT_1.th11 one_nat (subPlus_isNatural hk2 hk1)
    rw [h.2 FUNCT_3.one one_nat (le_refl_nat one_nat) h1le,
        subPlus_eq_sub (NAT_1.add_isNatural one_nat hk1) one_nat (NAT_1.th11 one_nat hk1),
        XCMPLX_0.add_comm (nat_isComplex one_nat) (nat_isComplex hk1),
        ← XCMPLX_1.th26 (nat_isComplex hk1) (nat_isComplex one_nat)]
  · by_cases heq : k2 = k1
    · have h := hpart2 (heq ▸ le_refl_nat hk2)
      have h1le : FUNCT_3.one ≤ᵉ FINSEQ_1.len (mid f k1 k2) := by
        rw [h.1, XCMPLX_0.add_comm (nat_isComplex (subPlus_isNatural hk2 hk1)) (nat_isComplex one_nat)]
        exact NAT_1.th11 one_nat (subPlus_isNatural hk2 hk1)
      rw [h.2 FUNCT_3.one one_nat (le_refl_nat one_nat) h1le,
          subPlus_eq_sub (NAT_1.add_isNatural one_nat hk1) one_nat (NAT_1.th11 one_nat hk1),
          XCMPLX_0.add_comm (nat_isComplex one_nat) (nat_isComplex hk1),
          ← XCMPLX_1.th26 (nat_isComplex hk1) (nat_isComplex one_nat)]
    · have h := hpart3 ⟨h21, heq⟩
      have h1le : FUNCT_3.one ≤ᵉ FINSEQ_1.len (mid f k1 k2) := by
        rw [h.1, XCMPLX_0.add_comm (nat_isComplex (subPlus_isNatural hk1 hk2)) (nat_isComplex one_nat)]
        exact NAT_1.th11 one_nat (subPlus_isNatural hk1 hk2)
      rw [h.2 FUNCT_3.one one_nat (le_refl_nat one_nat) h1le,
          subPlus_eq_sub hk1 one_nat h1k1, ← XCMPLX_1.th27 (nat_isComplex hk1) (nat_isComplex one_nat)]

/-- `FINSEQ_6:120`: `1 ≤ len f → mid(f, 1, len f) = f`. -/
theorem th120 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (h1 : FUNCT_3.one ≤ᵉ FINSEQ_1.len f) :
    mid f FUNCT_3.one (FINSEQ_1.len f) = f := by
  rw [th116 hf (FINSEQ_1.len_isNatural hf) h1]
  exact FINSEQ_1.th58 hf (FINSEQ_1.len_isNatural hf) (le_refl_nat (FINSEQ_1.len_isNatural hf))

/-- `FINSEQ_6:121`: `1 ≤ len f → mid(f, len f, 1) = Rev f`. -/
theorem th121 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (h1 : FUNCT_3.one ≤ᵉ FINSEQ_1.len f) :
    mid f (FINSEQ_1.len f) FUNCT_3.one = FINSEQ_5.Rev f := by
  by_cases hlen1 : FINSEQ_1.len f = FUNCT_3.one
  · have h120 := th120 hf h1
    rw [hlen1] at h120 ⊢
    rw [h120]
    refine (finseq_ext (FINSEQ_5.def3 hf).1 hf (rev_len hf) fun i hiN h1i hile => ?_).symm
    rw [rev_len hf, hlen1] at hile
    have hi1 : i = FUNCT_3.one := le_antisymm_nat hiN one_nat hile h1i
    subst hi1
    have h1_dom : FUNCT_3.one ∈ RELAT_1.dom f := (mem_dom_iff hf).mpr ⟨one_nat, le_refl_nat one_nat, hlen1.symm ▸ le_refl_nat one_nat⟩
    rw [FINSEQ_5.th58 hf h1_dom, hlen1, XCMPLX_1.th14 (nat_isComplex one_nat), zero_add_nat one_nat]
  · have hlt : FUNCT_3.one <ᵉ FINSEQ_1.len f := ⟨h1, fun h => hlen1 h.symm⟩
    have hnot : ¬ (FINSEQ_1.len f ≤ᵉ FUNCT_3.one) := fun hle => hlt.2 (le_antisymm_nat one_nat (FINSEQ_1.len_isNatural hf) h1 hle)
    have hmid : mid f (FINSEQ_1.len f) FUNCT_3.one = FINSEQ_5.Rev (mid f FUNCT_3.one (FINSEQ_1.len f)) := by
      unfold mid; rw [ite_eq_right hnot, ite_eq_left h1]
    rw [hmid, th120 hf h1]

/-- `FINSEQ_6:122`: four equivalent index formulas for `mid(f, k1, k2).i` when `1 ≤ k1 ≤ k2 ≤ len f`. -/
theorem th122 {f k1 k2 i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hk1 : ORDINAL1.isNatural k1) (hk2 : ORDINAL1.isNatural k2) (hi : ORDINAL1.isNatural i)
    (h1k1 : FUNCT_3.one ≤ᵉ k1) (h12 : k1 ≤ᵉ k2) (hk2le : k2 ≤ᵉ FINSEQ_1.len f) (h1i : FUNCT_3.one ≤ᵉ i)
    (hile : i ≤ᵉ XREAL_0.subPlus k2 k1 +ᶜ FUNCT_3.one ∨ i ≤ᵉ (k2 -ᶜ k1) +ᶜ FUNCT_3.one ∨ i ≤ᵉ (k2 +ᶜ FUNCT_3.one) -ᶜ k1) :
    FUNCT_1.apply (mid f k1 k2) i = FUNCT_1.apply f (XREAL_0.subPlus (i +ᶜ k1) FUNCT_3.one) ∧
    FUNCT_1.apply (mid f k1 k2) i = FUNCT_1.apply f (XREAL_0.subPlus i FUNCT_3.one +ᶜ k1) ∧
    FUNCT_1.apply (mid f k1 k2) i = FUNCT_1.apply f ((i +ᶜ k1) -ᶜ FUNCT_3.one) ∧
    FUNCT_1.apply (mid f k1 k2) i = FUNCT_1.apply f ((i -ᶜ FUNCT_3.one) +ᶜ k1) := by
  have hsp : XREAL_0.subPlus k2 k1 = k2 -ᶜ k1 := subPlus_eq_sub hk2 hk1 h12
  have hle_sp : i ≤ᵉ XREAL_0.subPlus k2 k1 +ᶜ FUNCT_3.one := by
    rcases hile with h | h | h
    · exact h
    · exact hsp.symm ▸ h
    · rw [hsp, ← XCMPLX_1.th29 (nat_isComplex hk2) (nat_isComplex one_nat) (nat_isComplex hk1)]; exact h
  have h118 := (th118 hf hk1 hk2 h1k1 (le_trans_nat hk1 hk2 (FINSEQ_1.len_isNatural hf) h12 hk2le)
    (le_trans_nat one_nat hk1 hk2 h1k1 h12) hk2le).2.1 h12
  have hv := h118.2 i hi h1i (h118.1.symm ▸ hle_sp)
  have hsp1 : XREAL_0.subPlus (i +ᶜ k1) FUNCT_3.one = (i +ᶜ k1) -ᶜ FUNCT_3.one :=
    subPlus_eq_sub (NAT_1.add_isNatural hi hk1) one_nat (le_trans_nat one_nat hi (NAT_1.add_isNatural hi hk1) h1i (NAT_1.th11 hi hk1))
  have hsp2 : XREAL_0.subPlus i FUNCT_3.one = i -ᶜ FUNCT_3.one := subPlus_eq_sub hi one_nat h1i
  have heq_idx : (i +ᶜ k1) -ᶜ FUNCT_3.one = (i -ᶜ FUNCT_3.one) +ᶜ k1 :=
    XCMPLX_1.th29 (nat_isComplex hi) (nat_isComplex hk1) (nat_isComplex one_nat)
  exact ⟨hv, by rw [hv, hsp1, hsp2, heq_idx], by rw [hv, hsp1], by rw [hv, hsp1, heq_idx]⟩

/-- `FINSEQ_6:123`: `1 ≤ i ≤ k ≤ len f → mid(f, 1, k).i = f.i`. -/
theorem th123 {f k i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hk : ORDINAL1.isNatural k) (hi : ORDINAL1.isNatural i)
    (h1i : FUNCT_3.one ≤ᵉ i) (hik : i ≤ᵉ k) (hkle : k ≤ᵉ FINSEQ_1.len f) :
    FUNCT_1.apply (mid f FUNCT_3.one k) i = FUNCT_1.apply f i := by
  have h1k := le_trans_nat one_nat hi hk h1i hik
  rw [th116 hf hk h1k]
  have hi_dom : i ∈ RELAT_1.dom (FINSEQ_1.cut f k) :=
    (mem_dom_iff (cut_isFinSequence hf hk)).mpr ⟨hi, h1i, (cut_len hf hk hkle).symm ▸ hik⟩
  exact cut_apply hf hi_dom

/-- `FINSEQ_6:124`: `1 ≤ k1 ≤ k2 ≤ len f → len (mid(f, k1, k2)) ≤ len f`. -/
theorem th124 {f k1 k2 : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hk1 : ORDINAL1.isNatural k1) (hk2 : ORDINAL1.isNatural k2)
    (h1k1 : FUNCT_3.one ≤ᵉ k1) (h12 : k1 ≤ᵉ k2) (hk2le : k2 ≤ᵉ FINSEQ_1.len f) :
    FINSEQ_1.len (mid f k1 k2) ≤ᵉ FINSEQ_1.len f := by
  have h1k2 := le_trans_nat one_nat hk1 hk2 h1k1 h12
  have h118 := (th118 hf hk1 hk2 h1k1 (le_trans_nat hk1 hk2 (FINSEQ_1.len_isNatural hf) h12 hk2le) h1k2 hk2le).2.1 h12
  rw [h118.1, subPlus_eq_sub hk2 hk1 h12]
  have h9 := (XREAL_1.th10 (nat_isReal one_nat) (nat_isReal hk1) (nat_isReal hk2)).mp h1k1
  have h6 := (XREAL_1.th6 (nat_isReal (sub_nat_of_le hk2 hk1 h12)) (nat_isReal (sub_nat_of_le hk2 one_nat h1k2)) (nat_isReal one_nat)).mp h9
  rw [← XCMPLX_1.th27 (nat_isComplex hk2) (nat_isComplex one_nat)] at h6
  exact le_trans_nat (NAT_1.add_isNatural (sub_nat_of_le hk2 hk1 h12) one_nat) hk2 (FINSEQ_1.len_isNatural hf) h6 hk2le

/-- `FINSEQ_6:125`: `(<*p*> ^ f) | (k + 1) = <*p*> ^ (f | k)`. -/
theorem th125 {f k : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hk : ORDINAL1.isNatural k) (p : TarskiSet.{u}) :
    FINSEQ_1.cut ((FINSEQ_1.singletonSeq p) ^ᶠ f) (k +ᶜ FUNCT_3.one) =
      (FINSEQ_1.singletonSeq p) ^ᶠ (FINSEQ_1.cut f k) := by
  rw [XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex one_nat), ← (single_spec p).1]
  exact th14 (FINSEQ_1.singletonSeq_isFinSequence p) hf hk

/-- `FINSEQ_6:126`: `k1 < k2 ∧ k1 ∈ dom f → mid(f, k1, k2) = <*f.k1*> ^ mid(f, k1 + 1, k2)`. -/
theorem th126 {f k1 k2 : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hk1 : ORDINAL1.isNatural k1) (hk2 : ORDINAL1.isNatural k2)
    (hlt : k1 <ᵉ k2) (hk1_dom : k1 ∈ RELAT_1.dom f) :
    mid f k1 k2 = (FINSEQ_1.singletonSeq (FUNCT_1.apply f k1)) ^ᶠ (mid f (k1 +ᶜ FUNCT_3.one) k2) := by
  obtain ⟨_, h1k1, hk1le⟩ := (mem_dom_iff hf).mp hk1_dom
  have hk11_le : k1 +ᶜ FUNCT_3.one ≤ᵉ k2 := add_one_le_of_lt hk1 hk2 hlt
  have h1k11 : FUNCT_3.one ≤ᵉ k1 +ᶜ FUNCT_3.one := by
    rw [XCMPLX_0.add_comm (nat_isComplex hk1) (nat_isComplex one_nat)]; exact NAT_1.th11 one_nat hk1
  have hk11N := NAT_1.add_isNatural hk1 one_nat
  have hsub1N := sub_nat_of_le hk1 one_nat h1k1
  have hd_ne : RFINSEQ.drop f (k1 -ᶜ FUNCT_3.one) ≠ ∅ := fun h0 => by
    have hlen0 : FINSEQ_1.len (RFINSEQ.drop f (k1 -ᶜ FUNCT_3.one)) = ∅ := h0 ▸ FINSEQ_1.len_empty
    have hk1m1_le : k1 -ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := le_trans_nat hsub1N hk1 (FINSEQ_1.len_isNatural hf)
      (by have h := NAT_1.th11 hsub1N one_nat; rw [← XCMPLX_1.th27 (nat_isComplex hk1) (nat_isComplex one_nat)] at h; exact h) hk1le
    rw [(RFINSEQ.def1_pos hf hsub1N hk1m1_le).1] at hlen0
    have hlf_eq : FINSEQ_1.len f = k1 -ᶜ FUNCT_3.one := by
      have h := XCMPLX_1.th27 (nat_isComplex (FINSEQ_1.len_isNatural hf)) (nat_isComplex hsub1N)
      rw [hlen0, zero_add_nat hsub1N] at h; exact h
    have hlt_k1 : k1 -ᶜ FUNCT_3.one <ᵉ k1 := by
      have h := XREAL_1.th29 (nat_isReal one_nat) (nat_isReal hsub1N) ⟨NAT_1.th2 one_nat, XBOOLEAN.FALSE_ne_TRUE⟩
      rw [← XCMPLX_1.th27 (nat_isComplex hk1) (nat_isComplex one_nat)] at h; exact h
    exact hlt_k1.2 (le_antisymm_nat hsub1N hk1 hlt_k1.1 (hlf_eq ▸ hk1le))
  have hd_first : PARTFUN1.apply_at (RFINSEQ.drop f (k1 -ᶜ FUNCT_3.one)) FUNCT_3.one = FUNCT_1.apply f k1 := by
    show FUNCT_1.apply (RFINSEQ.drop f (k1 -ᶜ FUNCT_3.one)) FUNCT_3.one = FUNCT_1.apply f k1
    have h1_add : FUNCT_3.one +ᶜ (k1 -ᶜ FUNCT_3.one) = k1 := by
      rw [XCMPLX_0.add_comm (nat_isComplex one_nat) (nat_isComplex hsub1N)]
      exact (XCMPLX_1.th27 (nat_isComplex hk1) (nat_isComplex one_nat)).symm
    rw [th114 hf hsub1N one_nat (le_refl_nat one_nat) (h1_add.symm ▸ hk1le), h1_add]
  have hd_drop : RFINSEQ.drop (RFINSEQ.drop f (k1 -ᶜ FUNCT_3.one)) FUNCT_3.one = RFINSEQ.drop f k1 := by
    rw [← th81 hf hsub1N one_nat, ← XCMPLX_1.th27 (nat_isComplex hk1) (nat_isComplex one_nat)]
  have hdiff : (k2 -ᶜ k1) +ᶜ FUNCT_3.one = ((k2 -ᶜ (k1 +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
    have hk2C := nat_isComplex hk2; have hk1C := nat_isComplex hk1; have h1C := nat_isComplex one_nat
    rw [XCMPLX_1.th36 hk2C hk1C h1C, ← XCMPLX_1.th27 (XCMPLX_0.sub_isComplex hk2C hk1C) h1C]
  unfold mid
  rw [ite_eq_left hlt.1, ite_eq_left hk11_le,
      subPlus_eq_sub hk1 one_nat h1k1, subPlus_eq_sub hk2 hk1 hlt.1,
      subPlus_eq_sub hk11N one_nat h1k11, ← XCMPLX_1.th26 (nat_isComplex hk1) (nat_isComplex one_nat),
      subPlus_eq_sub hk2 hk11N hk11_le, hdiff]
  have hdecomp := FINSEQ_5.th29 (RFINSEQ.drop_isFinSequence f (k1 -ᶜ FUNCT_3.one)) hd_ne
  rw [hd_first, hd_drop] at hdecomp
  rw [hdecomp]
  exact th125 (RFINSEQ.drop_isFinSequence f k1) (NAT_1.add_isNatural (sub_nat_of_le hk2 hk11N hk11_le) one_nat) (FUNCT_1.apply f k1)

end FINSEQ_6
