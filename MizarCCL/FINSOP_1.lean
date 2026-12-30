module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_4
public import MizarCCL.FUNCOP_1
public import MizarCCL.PARTFUN1
public import MizarCCL.ORDINAL1
public import MizarCCL.NAT_1
public import MizarCCL.CARD_1
public import MizarCCL.FINSET_1
public import MizarCCL.FINSUB_1
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.XXREAL_0
public import MizarCCL.BINOP_1
public import MizarCCL.SETWISEO
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3
public import MizarCCL.FINSEQ_4

@[expose] public section

namespace FINSOP_1

universe u

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Local arithmetic and sequence helpers -/

private theorem eq_of_mem {X Y : TarskiSet.{u}} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  XBOOLE_0.def10.mpr ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  FINSEQ_1.len_empty ▸ FINSEQ_1.len_isNatural FINSEQ_1.empty_isFinSequence

private theorem one_eq_num1 : (FUNCT_3.one : TarskiSet.{u}) = CARD_1.num1 := by
  apply eq_of_mem; intro x
  show x ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ x ∈ ORDINAL1.succ (∅ : TarskiSet.{u})
  rw [TARSKI.def1, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
  exact ⟨Or.inr, fun h => h.elim (fun h0 => ((XBOOLE_0.empty_iff x).mp h0).elim) id⟩

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_num1]
  exact (ORDINAL1.def12 _).mpr ((ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1)

private theorem num_succ_isNatural {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ORDINAL1.isNatural (ORDINAL1.succ n) :=
  (ORDINAL1.def12 _).mpr ((ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 n ((ORDINAL1.def12 n).mp hn))

private theorem num1_isNatural : ORDINAL1.isNatural (CARD_1.num1 : TarskiSet.{u}) := one_eq_num1 ▸ one_isNatural
private theorem num2_isNatural : ORDINAL1.isNatural (CARD_1.num2 : TarskiSet.{u}) := num_succ_isNatural num1_isNatural

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  XREAL_0.natural_isReal hn

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XCMPLX_0.isComplex n :=
  XREAL_0.real_isComplex (nat_isReal hn)

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XXREAL_0.isExtReal n :=
  XXREAL_0.real_isExtReal (nat_isReal hn)

private theorem nat_le_refl {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) : a ≤ᵉ a :=
  XXREAL_0.le_refl (nat_isExtReal ha)

private theorem nat_le_antisymm {a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (nat_isExtReal ha) (nat_isExtReal hb) h1 h2

private theorem nat_le_trans {a b c : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (hc : ORDINAL1.isNatural c) (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (nat_isExtReal ha) (nat_isExtReal hb) (nat_isExtReal hc) h1 h2

private theorem nat_le_total {a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    a ≤ᵉ b ∨ b ≤ᵉ a :=
  XXREAL_0.le_connected (nat_isExtReal ha) (nat_isExtReal hb)

private theorem nat_lt_of_le_of_lt {a b c : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (hc : ORDINAL1.isNatural c) (h1 : a ≤ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨nat_le_trans ha hb hc h1 h2.1, fun heq => h2.2 (nat_le_antisymm hb hc h2.1 (heq ▸ h1))⟩

private theorem nat_lt_of_lt_of_le {a b c : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (hc : ORDINAL1.isNatural c) (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c :=
  ⟨nat_le_trans ha hb hc h1.1 h2, fun heq => h1.2 (nat_le_antisymm ha hb h1.1 (heq.symm ▸ h2))⟩

private theorem zero_le_nat {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : (∅ : TarskiSet.{u}) ≤ᵉ n :=
  NAT_1.th2 hn

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one : TarskiSet.{u}) :=
  ⟨zero_le_nat one_isNatural, fun h => by
    have hm : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
    rw [← h] at hm; exact (XBOOLE_0.empty_iff _).mp hm⟩

private theorem nat_add_zero {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n +ᶜ (∅ : TarskiSet.{u}) = n := by
  have h := FINSEQ_1.th22 (FINSEQ_2.constSeq_isFinSequence hn (∅ : TarskiSet.{u})) FINSEQ_1.empty_isFinSequence
  rw [(FINSEQ_1.th34 (FINSEQ_2.constSeq_isFinSequence hn (∅ : TarskiSet.{u}))).1, FINSEQ_2.constSeq_len hn, FINSEQ_1.len_empty] at h
  exact h.symm

private theorem nat_zero_add {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : (∅ : TarskiSet.{u}) +ᶜ n = n := by
  rw [XCMPLX_0.add_comm (nat_isComplex zero_isNatural) (nat_isComplex hn), nat_add_zero hn]

private theorem nat_le_add_right {a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    a ≤ᵉ a +ᶜ b := by
  have h := XREAL_1.th7 (nat_isReal ha) (nat_isReal ha) (nat_isReal zero_isNatural) (nat_isReal hb) (nat_le_refl ha) (zero_le_nat hb)
  rwa [nat_add_zero ha] at h

private theorem nat_lt_add_one {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n <ᵉ n +ᶜ FUNCT_3.one := by
  have h := XREAL_1.th8 (nat_isReal zero_isNatural) (nat_isReal one_isNatural) (nat_isReal hn) (nat_isReal hn) zero_lt_one (nat_le_refl hn)
  rwa [nat_zero_add hn, XCMPLX_0.add_comm (nat_isComplex one_isNatural) (nat_isComplex hn)] at h

private theorem one_le_of_ne_zero {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hne : n ≠ ∅) :
    FUNCT_3.one ≤ᵉ n := by
  rcases nat_le_total one_isNatural hn with h | h
  · exact h
  · by_cases h1 : n = FUNCT_3.one
    · exact h1.symm ▸ nat_le_refl one_isNatural
    · exfalso
      have hlt : n <ᵉ (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one := by
        rw [nat_zero_add one_isNatural]; exact ⟨h, h1⟩
      exact hne (nat_le_antisymm hn zero_isNatural ((NAT_1.th13 hn zero_isNatural).mp hlt) (zero_le_nat hn))

private theorem ne_zero_of_one_le {n : TarskiSet.{u}} (_hn : ORDINAL1.isNatural n) (h : FUNCT_3.one ≤ᵉ n) :
    n ≠ ∅ := fun h0 => by
  rw [h0] at h
  exact zero_lt_one.2 (nat_le_antisymm zero_isNatural one_isNatural (zero_le_nat one_isNatural) h)

private theorem nat_sub_eq_of_add {a b c : TarskiSet.{u}} (_ha : ORDINAL1.isNatural a)
    (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c) (h : a = b +ᶜ c) : a -ᶜ c = b := by
  rw [h]; exact (XCMPLX_1.th26 (nat_isComplex hb) (nat_isComplex hc)).symm

private theorem nat_sub_add_cancel {a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a)
    (hb : ORDINAL1.isNatural b) (hle : b ≤ᵉ a) : (a -ᶜ b) +ᶜ b = a := by
  obtain ⟨c, hc, heq⟩ := NAT_1.th10 hb ha hle
  rw [XCMPLX_0.add_comm (nat_isComplex hb) (nat_isComplex hc)] at heq
  rw [nat_sub_eq_of_add ha hc hb heq, ← heq]

private theorem nat_sub_isNatural {a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a)
    (hb : ORDINAL1.isNatural b) (hle : b ≤ᵉ a) : ORDINAL1.isNatural (a -ᶜ b) := by
  obtain ⟨c, hc, heq⟩ := NAT_1.th10 hb ha hle
  rw [XCMPLX_0.add_comm (nat_isComplex hb) (nat_isComplex hc)] at heq
  rw [nat_sub_eq_of_add ha hc hb heq]; exact hc

private theorem num2_eq_add : (CARD_1.num2 : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
  have h : CARD_1.num2 = CARD_1.num1 +ᶜ FUNCT_3.one := NAT_1.th38 num1_isNatural
  rwa [← one_eq_num1] at h

private theorem nat_mul_zero {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    k *ᶜ (∅ : TarskiSet.{u}) = ∅ := by
  have hc := nat_isComplex hk
  have hz : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) := nat_isComplex zero_isNatural
  have h1 : k *ᶜ (∅ : TarskiSet.{u}) = k *ᶜ (∅ : TarskiSet.{u}) +ᶜ k *ᶜ (∅ : TarskiSet.{u}) := by
    calc k *ᶜ (∅ : TarskiSet.{u}) = k *ᶜ ((∅ : TarskiSet.{u}) +ᶜ (∅ : TarskiSet.{u})) := by
          rw [nat_zero_add zero_isNatural]
      _ = k *ᶜ (∅ : TarskiSet.{u}) +ᶜ k *ᶜ (∅ : TarskiSet.{u}) := XCMPLX_1.th8 hc hz hz
  exact XCMPLX_1.th3 (XCMPLX_0.mul_isComplex hc hz) (XCMPLX_0.mul_isComplex hc hz) h1

private theorem nat_mul_one {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    k *ᶜ (FUNCT_3.one : TarskiSet.{u}) = k := by
  have hkR : k ∈ NUMBERS.REAL := nat_isReal hk
  have h1R : (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.REAL := nat_isReal one_isNatural
  have h0R : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := nat_isReal zero_isNatural
  have hkC : k = ARYTM_0.mkComplex k ∅ := ((ARYTM_0.def5 k ∅).1 rfl).symm
  have h1C : (FUNCT_3.one : TarskiSet.{u}) = ARYTM_0.mkComplex FUNCT_3.one ∅ :=
    ((ARYTM_0.def5 FUNCT_3.one ∅).1 rfl).symm
  calc k *ᶜ (FUNCT_3.one : TarskiSet.{u})
      = ARYTM_0.mkComplex k ∅ *ᶜ ARYTM_0.mkComplex FUNCT_3.one ∅ := by rw [← hkC, ← h1C]
    _ = ARYTM_0.mkComplex k ∅ := by
        rw [XCMPLX_0.mul_mkComplex hkR h0R h1R h0R,
            ARYTM_0.th19 hkR h1R rfl,
            ARYTM_0.th12 h0R h0R rfl, ARYTM_0.opp_zero,
            ARYTM_0.th11 hkR h0R rfl,
            ARYTM_0.th12 hkR h0R rfl,
            ARYTM_0.th19 h0R h1R rfl,
            ARYTM_0.th11 h0R h0R rfl]
    _ = k := hkC.symm

private theorem nat_mul_add_one {k l : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hl : ORDINAL1.isNatural l) :
    k *ᶜ (l +ᶜ FUNCT_3.one) = k *ᶜ l +ᶜ k := by
  rw [XCMPLX_1.th8 (nat_isComplex hk) (nat_isComplex hl) (nat_isComplex one_isNatural),
      nat_mul_one hk]

private theorem omega_ne_empty : (ORDINAL1.omega : TarskiSet.{u}) ≠ ∅ := fun h => by
  have hm : (∅ : TarskiSet.{u}) ∈ ORDINAL1.omega := (ORDINAL1.def12 _).mp zero_isNatural
  rw [h] at hm; exact (XBOOLE_0.empty_iff _).mp hm

private theorem isNat_iff_omega {n : TarskiSet.{u}} :
    ORDINAL1.isNatural n ↔ n ∈ ORDINAL1.omega :=
  ORDINAL1.def12 n

private theorem finSeqOf_empty {D F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf D F)
    (hlen : FINSEQ_1.len F = ∅) : F = ∅ := by
  have hd : RELAT_1.dom F = ∅ :=
    ((FINSEQ_3.th29 hF.1 FINSEQ_1.empty_isFinSequence).mp (hlen.trans FINSEQ_1.len_empty.symm)).trans RELAT_1.th38.1
  exact RELAT_1.th41 hF.1.1.1 (Or.inl hd)

private theorem finSeq_apply_mem {D F k : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf D F)
    (hk : k ∈ RELAT_1.dom F) : FUNCT_1.apply F k ∈ D :=
  hF.2 _ ((FUNCT_1.def3 hF.1.1.2).mpr ⟨k, hk, rfl⟩)

private theorem binop_apply_mem {D g a b : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D)
    (ha : a ∈ D) (hb : b ∈ D) : BINOP_1.apply2 g a b ∈ D := by
  have hmem := BINOP_1.apply2_binop_isElement hg (SUBSET_1.isElement_of ha) (SUBSET_1.isElement_of hb)
  exact SUBSET_1.isElement_mem (fun he => hD (XBOOLE_0.empty_eq he)) hmem

private theorem unity_mem_total {D g : TarskiSet.{u}} (hD : D ≠ ∅) :
    SETWISEO.unity g D ∈ D := by
  classical
  unfold SETWISEO.unity
  by_cases hu : SETWISEO.isHavingAUnity g D
  · rw [dite_eq_left hu]
    exact SUBSET_1.isElement_mem (fun he => hD (XBOOLE_0.empty_eq he)) (BINOP_1.the_unity_wrt_isElement hu)
  · rw [dite_eq_right hu]
    exact SUBSET_1.isElement_mem (fun he => hD (XBOOLE_0.empty_eq he)) (SUBSET_1.choose_isElement D)

private theorem binop_assoc_mem {D g a b c : TarskiSet.{u}} (hassoc : BINOP_1.isAssociative g D)
    (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) :
    BINOP_1.apply2 g a (BINOP_1.apply2 g b c) = BINOP_1.apply2 g (BINOP_1.apply2 g a b) c :=
  hassoc a b c (SUBSET_1.isElement_of ha) (SUBSET_1.isElement_of hb) (SUBSET_1.isElement_of hc)

private theorem binop_comm_mem {D g a b : TarskiSet.{u}} (hcomm : BINOP_1.isCommutative g D)
    (ha : a ∈ D) (hb : b ∈ D) :
    BINOP_1.apply2 g a b = BINOP_1.apply2 g b a :=
  hcomm a b (SUBSET_1.isElement_of ha) (SUBSET_1.isElement_of hb)

private theorem binop_unity_left {D g a : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D)
    (hu : SETWISEO.isHavingAUnity g D) (ha : a ∈ D) :
    BINOP_1.apply2 g (SETWISEO.unity g D) a = a :=
  (SETWISEO.th15 hD hg hu a (SUBSET_1.isElement_of ha)).1

private theorem binop_unity_right {D g a : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D)
    (hu : SETWISEO.isHavingAUnity g D) (ha : a ∈ D) :
    BINOP_1.apply2 g a (SETWISEO.unity g D) = a :=
  (SETWISEO.th15 hD hg hu a (SUBSET_1.isElement_of ha)).2

private theorem finSeq_eq_of_len_apply {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hlen : FINSEQ_1.len p = FINSEQ_1.len q)
    (hval : ∀ k, k ∈ FINSEQ_1.Seg (FINSEQ_1.len p) → FUNCT_1.apply p k = FUNCT_1.apply q k) :
    p = q :=
  FUNCT_1.th2 hp.1 hq.1 ((FINSEQ_3.th29 hp hq).mp hlen) fun k hk => hval k ((FINSEQ_1.def3 hp) ▸ hk)

private theorem finSeq_split_last {D F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf D F)
    (h1 : FUNCT_3.one ≤ᵉ FINSEQ_1.len F) :
    let m := FINSEQ_1.len F -ᶜ FUNCT_3.one
    let F' := FINSEQ_1.cut F m
    FINSEQ_1.isFinSequenceOf D F' ∧ FINSEQ_1.len F' = m ∧
      F = FINSEQ_1.concat F' (FINSEQ_1.singletonSeq (FUNCT_1.apply F (FINSEQ_1.len F))) := by
  have hlenN := FINSEQ_1.len_isNatural hF.1
  have hmN := nat_sub_isNatural hlenN one_isNatural h1
  have hmle : FINSEQ_1.len F -ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len F := by
    have := nat_le_add_right hmN one_isNatural
    rwa [nat_sub_add_cancel hlenN one_isNatural h1] at this
  have hF'fs : FINSEQ_1.isFinSequence (FINSEQ_1.cut F (FINSEQ_1.len F -ᶜ FUNCT_3.one)) :=
    FINSEQ_1.cut_isFinSequence hF.1 hmN
  have hF'rng : RELAT_1.rng (FINSEQ_1.cut F (FINSEQ_1.len F -ᶜ FUNCT_3.one)) ⊆ D :=
    XBOOLE_1.th1 RELAT_1.th70 hF.2
  have hF'len : FINSEQ_1.len (FINSEQ_1.cut F (FINSEQ_1.len F -ᶜ FUNCT_3.one)) = FINSEQ_1.len F -ᶜ FUNCT_3.one :=
    FINSEQ_1.th59 hF.1 hmN hmle
  refine ⟨⟨hF'fs, hF'rng⟩, hF'len, ?_⟩
  have hs := FINSEQ_1.singletonSeq_isFinSequence (FUNCT_1.apply F (FINSEQ_1.len F))
  have hc_len : FINSEQ_1.len F = FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.cut F (FINSEQ_1.len F -ᶜ FUNCT_3.one)) (FINSEQ_1.singletonSeq (FUNCT_1.apply F (FINSEQ_1.len F)))) := by
    rw [FINSEQ_1.th22 hF'fs hs, hF'len, ((FINSEQ_1.th39 hs).mp rfl).1, nat_sub_add_cancel hlenN one_isNatural h1]
  refine finSeq_eq_of_len_apply hF.1 (FINSEQ_1.concat_isFinSequence hF'fs hs) hc_len fun k hk => ?_
  have hkN := ((FINSEQ_1.def1 _ k).mp hk).1
  have ⟨h1k, hklen⟩ := ((FINSEQ_1.def1 _ k).mp hk).2
  by_cases hkeq : k = FINSEQ_1.len F
  · rw [hkeq]
    have hlast : FINSEQ_1.len F = FINSEQ_1.len (FINSEQ_1.cut F (FINSEQ_1.len F -ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one := by
      rw [hF'len, nat_sub_add_cancel hlenN one_isNatural h1]
    have h42 := FINSEQ_1.th42 hF'fs (FUNCT_1.apply F (FINSEQ_1.len F))
    rw [← hlast] at h42
    exact h42.symm
  · have hkm : k ≤ᵉ FINSEQ_1.len F -ᶜ FUNCT_3.one :=
      (NAT_1.th13 hkN hmN).mp (by rw [nat_sub_add_cancel hlenN one_isNatural h1]; exact ⟨hklen, hkeq⟩)
    have hkS : k ∈ FINSEQ_1.Seg (FINSEQ_1.len F -ᶜ FUNCT_3.one) := (FINSEQ_1.def1 _ k).mpr ⟨hkN, h1k, hkm⟩
    have hkD : k ∈ RELAT_1.dom (FINSEQ_1.cut F (FINSEQ_1.len F -ᶜ FUNCT_3.one)) := by
      rw [← FINSEQ_1.def3 hF'fs, hF'len]; exact hkS
    rw [(FINSEQ_1.def7 hF'fs hs).2.1 k hkD]
    exact (FUNCT_1.th49 hF.1.1.2 hkS).symm

private theorem seg_add_one {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSEQ_1.Seg (n +ᶜ FUNCT_3.one) = FINSEQ_1.Seg n ∪ TARSKI.singleton (n +ᶜ FUNCT_3.one) :=
  (FINSEQ_1.th9 hn).symm

private theorem add_one_not_mem_seg {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n +ᶜ FUNCT_3.one ∉ FINSEQ_1.Seg n := fun hm =>
  (nat_lt_of_lt_of_le hn (NAT_1.add_isNatural hn one_isNatural) hn (nat_lt_add_one hn)
    (((FINSEQ_1.def1 n _).mp hm).2.2)).2 rfl

/-! ## FINSOP_1:def 1 — Folding a binary operation over a finite sequence -/

/-- Step-function witness for FINSOP_1:def 1. -/
def FoldStepWitness (D g F f : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf f ORDINAL1.omega D ∧
  FUNCT_1.apply f FUNCT_3.one = FUNCT_1.apply F FUNCT_3.one ∧
  ∀ n, ORDINAL1.isNatural n → (∅ : TarskiSet.{u}) ≠ n → n <ᵉ FINSEQ_1.len F →
    FUNCT_1.apply f (n +ᶜ FUNCT_3.one) =
      BINOP_1.apply2 g (FUNCT_1.apply f n) (FUNCT_1.apply F (n +ᶜ FUNCT_3.one))

private theorem mk_nat_fun {D : TarskiSet.{u}} (hD : D ≠ ∅) (V : TarskiSet.{u} → TarskiSet.{u})
    (hV : ∀ n, n ∈ ORDINAL1.omega → V n ∈ D) :
    ∃ f, FUNCT_2.isFunctionOf f ORDINAL1.omega D ∧
      ∀ n, n ∈ ORDINAL1.omega → FUNCT_1.apply f n = V n := by
  obtain ⟨f, hf_fn, hf_dom, hf_app⟩ := FUNCT_1.sch_Lambda ORDINAL1.omega V
  have hf_rel : RELSET_1.isRelationOf f ORDINAL1.omega D := fun z hz => by
    obtain ⟨a, b, rfl⟩ := hf_fn.1 z hz
    have ha : a ∈ ORDINAL1.omega := hf_dom ▸ (RELAT_1.dom_iff f a).mpr ⟨b, hz⟩
    have hb : b = FUNCT_1.apply f a := ((FUNCT_1.th1 hf_fn.2).mp hz).2
    exact (ZFMISC_1.def2 ORDINAL1.omega D _).mpr ⟨a, b, ha, hb ▸ hf_app a ha ▸ hV a ha, rfl⟩
  exact ⟨f, ⟨⟨hf_fn, hf_rel⟩, ⟨fun _ => hf_dom, fun h => absurd h hD⟩⟩, hf_app⟩

private theorem foldStep_exists {D g F : TarskiSet.{u}} (hD : D ≠ ∅)
    (hg : BINOP_1.isBinOp g D) (hF : FINSEQ_1.isFinSequenceOf D F)
    (h1 : FUNCT_3.one ≤ᵉ FINSEQ_1.len F) :
    ∃ f, FoldStepWitness D g F f := by
  classical
  let P : TarskiSet.{u} → Prop := fun m =>
    FUNCT_3.one ≤ᵉ m → m ≤ᵉ FINSEQ_1.len F →
      ∃ f, FUNCT_2.isFunctionOf f ORDINAL1.omega D ∧
        FUNCT_1.apply f FUNCT_3.one = FUNCT_1.apply F FUNCT_3.one ∧
        ∀ n, ORDINAL1.isNatural n → (∅ : TarskiSet.{u}) ≠ n → n <ᵉ m →
          FUNCT_1.apply f (n +ᶜ FUNCT_3.one) =
            BINOP_1.apply2 g (FUNCT_1.apply f n) (FUNCT_1.apply F (n +ᶜ FUNCT_3.one))
  have hP : ∀ m, ORDINAL1.isNatural m → P m := NAT_1.sch_NatInd P
    (fun h10 _ => False.elim (ne_zero_of_one_le zero_isNatural h10 rfl))
    (fun k hk ih _ hle => by
      by_cases hk0 : k = ∅
      · subst hk0
        have h1d : FUNCT_3.one ∈ RELAT_1.dom F := (FINSEQ_3.th25 hF.1 one_isNatural).mpr ⟨nat_le_refl one_isNatural, h1⟩
        have hd1 : FUNCT_1.apply F FUNCT_3.one ∈ D := finSeq_apply_mem hF h1d
        obtain ⟨f, hf_fun, hf_app⟩ := mk_nat_fun hD (fun _ => FUNCT_1.apply F FUNCT_3.one) (fun _ _ => hd1)
        refine ⟨f, hf_fun, hf_app FUNCT_3.one (isNat_iff_omega.mp one_isNatural), fun n hn hne hlt => ?_⟩
        have hle0 : n ≤ᵉ (∅ : TarskiSet.{u}) := (NAT_1.th13 hn zero_isNatural).mp hlt
        exact False.elim (hne (nat_le_antisymm hn zero_isNatural hle0 (zero_le_nat hn)).symm)
      · have h1k : FUNCT_3.one ≤ᵉ k := one_le_of_ne_zero hk hk0
        have hkle : k ≤ᵉ FINSEQ_1.len F :=
          nat_le_trans hk (NAT_1.add_isNatural hk one_isNatural) (FINSEQ_1.len_isNatural hF.1) (nat_le_add_right hk one_isNatural) hle
        obtain ⟨f0, hf0_fun, hf0_1, hf0_step⟩ := ih h1k hkle
        have hk1N := NAT_1.add_isNatural hk one_isNatural
        have hk1d : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom F :=
          (FINSEQ_3.th25 hF.1 hk1N).mpr ⟨nat_le_trans one_isNatural hk hk1N h1k (nat_le_add_right hk one_isNatural), hle⟩
        have hfk_mem : FUNCT_1.apply f0 k ∈ D := by
          have hkdom : k ∈ RELAT_1.dom f0 := (hf0_fun.2.1 hD).symm ▸ isNat_iff_omega.mp hk
          exact (ZFMISC_1.th87.mp (hf0_fun.1.2 _ ((FUNCT_1.th1 hf0_fun.1.1.2).mpr ⟨hkdom, rfl⟩))).2
        have hnew_mem : BINOP_1.apply2 g (FUNCT_1.apply f0 k) (FUNCT_1.apply F (k +ᶜ FUNCT_3.one)) ∈ D :=
          binop_apply_mem hD hg hfk_mem (finSeq_apply_mem hF hk1d)
        let V : TarskiSet.{u} → TarskiSet.{u} := fun n =>
          if n = k +ᶜ FUNCT_3.one then BINOP_1.apply2 g (FUNCT_1.apply f0 k) (FUNCT_1.apply F (k +ᶜ FUNCT_3.one))
          else FUNCT_1.apply f0 n
        obtain ⟨f, hf_fun, hf_app⟩ := mk_nat_fun hD V fun n hn => by
          dsimp only [V]
          by_cases he : n = k +ᶜ FUNCT_3.one
          · rw [ite_eq_left he]; exact hnew_mem
          · rw [ite_eq_right he]
            have hndom : n ∈ RELAT_1.dom f0 := (hf0_fun.2.1 hD).symm ▸ hn
            exact (ZFMISC_1.th87.mp (hf0_fun.1.2 _ ((FUNCT_1.th1 hf0_fun.1.1.2).mpr ⟨hndom, rfl⟩))).2
        have h1ne : FUNCT_3.one ≠ k +ᶜ FUNCT_3.one :=
          (nat_lt_of_le_of_lt one_isNatural hk hk1N h1k (nat_lt_add_one hk)).2
        refine ⟨f, hf_fun, ?_, fun n hn hne hlt => ?_⟩
        · rw [hf_app FUNCT_3.one (isNat_iff_omega.mp one_isNatural)]; dsimp only [V]; rw [ite_eq_right h1ne]; exact hf0_1
        · have hnle : n ≤ᵉ k := (NAT_1.th13 hn hk).mp hlt
          have hn_ne_k1 : n ≠ k +ᶜ FUNCT_3.one := (nat_lt_of_le_of_lt hn hk hk1N hnle (nat_lt_add_one hk)).2
          rw [hf_app n (isNat_iff_omega.mp hn)]; dsimp only [V]; rw [ite_eq_right hn_ne_k1]
          rw [hf_app (n +ᶜ FUNCT_3.one) (isNat_iff_omega.mp (NAT_1.add_isNatural hn one_isNatural))]; dsimp only [V]
          by_cases hnk : n = k
          · subst hnk; rw [ite_eq_left rfl]
          · have hlt_k : n <ᵉ k := ⟨hnle, hnk⟩
            have hn1_ne : n +ᶜ FUNCT_3.one ≠ k +ᶜ FUNCT_3.one := fun h => by
              have h1 := (XREAL_1.th6 (nat_isReal hn) (nat_isReal hk) (nat_isReal one_isNatural)).mpr (by rw [h]; exact nat_le_refl hk1N)
              have h2 := (XREAL_1.th6 (nat_isReal hk) (nat_isReal hn) (nat_isReal one_isNatural)).mpr (by rw [← h]; exact nat_le_refl (NAT_1.add_isNatural hn one_isNatural))
              exact hnk (nat_le_antisymm hn hk h1 h2)
            rw [ite_eq_right hn1_ne]; exact hf0_step n hn hne hlt_k)
  exact hP (FINSEQ_1.len F) (FINSEQ_1.len_isNatural hF.1) h1 (nat_le_refl (FINSEQ_1.len_isNatural hF.1))

private theorem foldStep_agree {D g F f1 f2 : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf D F)
    (hw1 : FoldStepWitness D g F f1) (hw2 : FoldStepWitness D g F f2) :
    ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len F →
      FUNCT_1.apply f1 n = FUNCT_1.apply f2 n := by
  refine NAT_1.sch_NatInd (fun n => FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len F → FUNCT_1.apply f1 n = FUNCT_1.apply f2 n)
    (fun h10 _ => False.elim (ne_zero_of_one_le zero_isNatural h10 rfl))
    (fun k hk ih _ hle => ?_)
  by_cases hk0 : k = ∅
  · subst hk0; rw [nat_zero_add one_isNatural, hw1.2.1, hw2.2.1]
  · have h1k : FUNCT_3.one ≤ᵉ k := one_le_of_ne_zero hk hk0
    have hlt : k <ᵉ FINSEQ_1.len F :=
      nat_lt_of_lt_of_le hk (NAT_1.add_isNatural hk one_isNatural) (FINSEQ_1.len_isNatural hF.1) (nat_lt_add_one hk) hle
    rw [hw1.2.2 k hk (fun h => hk0 h.symm) hlt, hw2.2.2 k hk (fun h => hk0 h.symm) hlt, ih h1k hlt.1]

/-- FINSOP_1:def 1 — g "**" F, folding binary operation g over finite sequence F. -/
noncomputable def foldOp (D g F : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable
  if SETWISEO.isHavingAUnity g D ∧ FINSEQ_1.len F = ∅ then SETWISEO.unity g D
  else if h : ∃ f, FoldStepWitness D g F f then FUNCT_1.apply (Classical.choose h) (FINSEQ_1.len F)
  else ∅

theorem def1 {D g F : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D)
    (hF : FINSEQ_1.isFinSequenceOf D F)
    (hcond : SETWISEO.isHavingAUnity g D ∨ FUNCT_3.one ≤ᵉ FINSEQ_1.len F) :
    (SETWISEO.isHavingAUnity g D ∧ FINSEQ_1.len F = ∅ → foldOp D g F = SETWISEO.unity g D) ∧
    (¬ (SETWISEO.isHavingAUnity g D ∧ FINSEQ_1.len F = ∅) →
      ∃ f, FoldStepWitness D g F f ∧ foldOp D g F = FUNCT_1.apply f (FINSEQ_1.len F)) := by
  classical
  constructor
  · intro h; unfold foldOp; rw [ite_eq_left h]
  · intro hnot
    have h1 : FUNCT_3.one ≤ᵉ FINSEQ_1.len F := by
      rcases hcond with hu | h1
      · exact one_le_of_ne_zero (FINSEQ_1.len_isNatural hF.1) (fun h0 => hnot ⟨hu, h0⟩)
      · exact h1
    have hex := foldStep_exists hD hg hF h1
    refine ⟨Classical.choose hex, Classical.choose_spec hex, ?_⟩
    unfold foldOp; rw [ite_eq_right hnot, dite_eq_left hex]

theorem foldOp_mem {D g F : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D)
    (hF : FINSEQ_1.isFinSequenceOf D F)
    (hcond : SETWISEO.isHavingAUnity g D ∨ FUNCT_3.one ≤ᵉ FINSEQ_1.len F) :
    foldOp D g F ∈ D := by
  by_cases h0 : SETWISEO.isHavingAUnity g D ∧ FINSEQ_1.len F = ∅
  · rw [(def1 hD hg hF hcond).1 h0]; exact unity_mem_total hD
  · obtain ⟨f, hw, heq⟩ := (def1 hD hg hF hcond).2 h0
    rw [heq]
    have hdom : FINSEQ_1.len F ∈ RELAT_1.dom f :=
      (hw.1.2.1 hD).symm ▸ isNat_iff_omega.mp (FINSEQ_1.len_isNatural hF.1)
    exact (ZFMISC_1.th87.mp (hw.1.1.2 _ ((FUNCT_1.th1 hw.1.1.1.2).mpr ⟨hdom, rfl⟩))).2

/-- FINSOP_1:1 (Th1) — len F ≥ 1 → ∃ f, FoldStepWitness D g F f ∧ g "**" F = f.(len F). -/
theorem th1 {D g F : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D)
    (hF : FINSEQ_1.isFinSequenceOf D F) (h1 : FUNCT_3.one ≤ᵉ FINSEQ_1.len F) :
    ∃ f, FoldStepWitness D g F f ∧ foldOp D g F = FUNCT_1.apply f (FINSEQ_1.len F) :=
  (def1 hD hg hF (Or.inr h1)).2 fun h => ne_zero_of_one_le (FINSEQ_1.len_isNatural hF.1) h1 h.2

/-- FINSOP_1:2 (Th2) — len F ≥ 1 ∧ (∃ f, FoldStepWitness D g F f ∧ d = f.(len F)) → d = g "**" F. -/
theorem th2 {D g F d : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D)
    (hF : FINSEQ_1.isFinSequenceOf D F) (h1 : FUNCT_3.one ≤ᵉ FINSEQ_1.len F)
    (hex : ∃ f, FoldStepWitness D g F f ∧ d = FUNCT_1.apply f (FINSEQ_1.len F)) :
    d = foldOp D g F := by
  obtain ⟨f1, hw1, hd⟩ := hex
  obtain ⟨f2, hw2, hfold⟩ := th1 hD hg hF h1
  rw [hd, hfold]
  exact foldStep_agree hF hw1 hw2 (FINSEQ_1.len F) (FINSEQ_1.len_isNatural hF.1) h1 (nat_le_refl (FINSEQ_1.len_isNatural hF.1))

/-! ## Redefinitions (FINSOP_1 L230 and L247) -/

/-- FINSOP_1 redefinition: F +* p is a Function of NAT, A when F : NAT → A and p : FinSequence of A. -/
theorem override_isFunctionOf {A F p : TarskiSet.{u}} (hA : A ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F ORDINAL1.omega A) (hp : FINSEQ_1.isFinSequenceOf A p) :
    FUNCT_2.isFunctionOf (FUNCT_4.override F p) ORDINAL1.omega A := by
  have hdef := FUNCT_4.def1 F p
  have hdom_F : RELAT_1.dom F = ORDINAL1.omega := hF.2.1 hA
  have hdom_p_sub : RELAT_1.dom p ⊆ ORDINAL1.omega := fun k hk =>
    isNat_iff_omega.mp ((FINSEQ_1.def1 _ k).mp ((FINSEQ_1.def3 hp.1).symm ▸ hk)).1
  have hdom_ov : RELAT_1.dom (FUNCT_4.override F p) = ORDINAL1.omega := by
    rw [hdef.2.1, hdom_F]
    exact eq_of_mem fun z => ⟨fun hz => by
      rcases (XBOOLE_0.def3 _ _ z).mp hz with h1 | h2
      · exact h1
      · exact hdom_p_sub z h2, fun hz => (XBOOLE_0.def3 _ _ z).mpr (Or.inl hz)⟩
  have hrel : RELSET_1.isRelationOf (FUNCT_4.override F p) ORDINAL1.omega A := fun z hz => by
    obtain ⟨a, b, rfl⟩ := hdef.1.1 z hz
    have ha_dom : a ∈ RELAT_1.dom (FUNCT_4.override F p) := (RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩
    have ha : a ∈ ORDINAL1.omega := hdom_ov ▸ ha_dom
    have hb_eq : b = FUNCT_1.apply (FUNCT_4.override F p) a :=
      ((FUNCT_1.th1 hdef.1.2).mp hz).2
    have hb : b ∈ A := by
      rw [hb_eq]
      by_cases hap : a ∈ RELAT_1.dom p
      · rw [FUNCT_4.th13 hap]; exact finSeq_apply_mem hp hap
      · rw [FUNCT_4.th11 hap]
        have haF : a ∈ RELAT_1.dom F := hdom_F.symm ▸ ha
        exact (ZFMISC_1.th87.mp (hF.1.2 _ ((FUNCT_1.th1 hF.1.1.2).mpr ⟨haF, rfl⟩))).2
    exact (ZFMISC_1.def2 ORDINAL1.omega A _).mpr ⟨a, b, ha, hb, rfl⟩
  exact ⟨⟨hdef.1, hrel⟩, ⟨fun _ => hdom_ov, fun h => absurd h hA⟩⟩

/-- FINSOP_1 redefinition: dom f ∈ Fin NAT for any FinSequence f. -/
theorem findom_mem_Fin {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    RELAT_1.dom f ∈ FINSUB_1.Fin ORDINAL1.omega :=
  (FINSUB_1.def5 ORDINAL1.omega (RELAT_1.dom f)).mpr
    ⟨fun k hk => isNat_iff_omega.mp ((FINSEQ_1.def1 _ k).mp ((FINSEQ_1.def3 hf).symm ▸ hk)).1,
     (FINSEQ_1.def3 hf) ▸ FINSEQ_1.seg_isFinite (FINSEQ_1.len_isNatural hf)⟩

/-! ## Core folding theorems (Th10, Th11, Th4, Th3, Th5–Th21) -/

/-- FINSOP_1:10 (Th10) — g is having_a_unity → g "**" <*>D = the_unity_wrt g. -/
theorem th10 {D g : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D)
    (hu : SETWISEO.isHavingAUnity g D) :
    foldOp D g (∅ : TarskiSet.{u}) = SETWISEO.unity g D :=
  (def1 hD hg ⟨FINSEQ_1.empty_isFinSequence, by rw [RELAT_1.th38.2]; exact XBOOLE_1.th2⟩ (Or.inl hu)).1
    ⟨hu, FINSEQ_1.len_empty⟩

/-- FINSOP_1:11 (Th11) — g "**" <*d*> = d. -/
theorem th11 {D g d : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D) (hd : d ∈ D) :
    foldOp D g (FINSEQ_1.singletonSeq d) = d := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence d
  have hs_of : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq d) :=
    ⟨hs, fun z hz => by
      rw [((FINSEQ_1.th39 hs).mp rfl).2] at hz; exact ((TARSKI.def1 d z).mp hz) ▸ hd⟩
  have hlen : FINSEQ_1.len (FINSEQ_1.singletonSeq d) = FUNCT_3.one := ((FINSEQ_1.th39 hs).mp rfl).1
  obtain ⟨f, hw, hfold⟩ := th1 hD hg hs_of (hlen.symm ▸ nat_le_refl one_isNatural)
  rw [hfold, hlen, hw.2.1, ((FINSEQ_1.th40 hs).mp rfl).2]

/-- FINSOP_1:4 (Th4) — (g is having_a_unity ∨ len F ≥ 1) → g "**" (F ^ <*d*>) = g.(g "**" F, d). -/
theorem th4 {D g F d : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D)
    (hF : FINSEQ_1.isFinSequenceOf D F) (hd : d ∈ D)
    (hcond : SETWISEO.isHavingAUnity g D ∨ FUNCT_3.one ≤ᵉ FINSEQ_1.len F) :
    foldOp D g (FINSEQ_1.concat F (FINSEQ_1.singletonSeq d)) = BINOP_1.apply2 g (foldOp D g F) d := by
  classical
  have hs := FINSEQ_1.singletonSeq_isFinSequence d
  have hFc_fs := FINSEQ_1.concat_isFinSequence hF.1 hs
  have hFc_of : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.concat F (FINSEQ_1.singletonSeq d)) :=
    ⟨hFc_fs, fun z hz => by
      rw [FINSEQ_1.th31 hF.1 hs] at hz
      rcases (XBOOLE_0.def3 _ _ z).mp hz with h1 | h2
      · exact hF.2 z h1
      · rw [((FINSEQ_1.th39 hs).mp rfl).2] at h2; exact ((TARSKI.def1 d z).mp h2) ▸ hd⟩
  by_cases hlen0 : FINSEQ_1.len F = ∅
  · have hFe : F = ∅ := finSeqOf_empty hF hlen0
    have hu : SETWISEO.isHavingAUnity g D :=
      hcond.resolve_right fun h1 => ne_zero_of_one_le (FINSEQ_1.len_isNatural hF.1) h1 hlen0
    rw [hFe, (FINSEQ_1.th34 hs).2, th11 hD hg hd, th10 hD hg hu, binop_unity_left hD hg hu hd]
  · have h1F : FUNCT_3.one ≤ᵉ FINSEQ_1.len F := one_le_of_ne_zero (FINSEQ_1.len_isNatural hF.1) hlen0
    have hlenN := FINSEQ_1.len_isNatural hF.1
    have hFc_len : FINSEQ_1.len (FINSEQ_1.concat F (FINSEQ_1.singletonSeq d)) = FINSEQ_1.len F +ᶜ FUNCT_3.one := by
      rw [FINSEQ_1.th22 hF.1 hs, ((FINSEQ_1.th39 hs).mp rfl).1]
    have h1Fc : FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.concat F (FINSEQ_1.singletonSeq d)) := by
      rw [hFc_len]; exact nat_le_trans one_isNatural hlenN (NAT_1.add_isNatural hlenN one_isNatural) h1F (nat_le_add_right hlenN one_isNatural)
    obtain ⟨f0, hw0, hfold0⟩ := th1 hD hg hF h1F
    have hnew_mem : BINOP_1.apply2 g (FUNCT_1.apply f0 (FINSEQ_1.len F)) d ∈ D :=
      binop_apply_mem hD hg (hfold0 ▸ foldOp_mem hD hg hF (Or.inr h1F)) hd
    let V : TarskiSet.{u} → TarskiSet.{u} := fun n =>
      if n = FINSEQ_1.len F +ᶜ FUNCT_3.one then BINOP_1.apply2 g (FUNCT_1.apply f0 (FINSEQ_1.len F)) d
      else FUNCT_1.apply f0 n
    obtain ⟨f, hf_fun, hf_app⟩ := mk_nat_fun hD V fun n hn => by
      dsimp only [V]
      by_cases he : n = FINSEQ_1.len F +ᶜ FUNCT_3.one
      · rw [ite_eq_left he]; exact hnew_mem
      · rw [ite_eq_right he]
        have hndom : n ∈ RELAT_1.dom f0 := (hw0.1.2.1 hD).symm ▸ hn
        exact (ZFMISC_1.th87.mp (hw0.1.1.2 _ ((FUNCT_1.th1 hw0.1.1.1.2).mpr ⟨hndom, rfl⟩))).2
    have h1ne : FUNCT_3.one ≠ FINSEQ_1.len F +ᶜ FUNCT_3.one :=
      (nat_lt_of_le_of_lt one_isNatural hlenN (NAT_1.add_isNatural hlenN one_isNatural) h1F (nat_lt_add_one hlenN)).2
    have hw : FoldStepWitness D g (FINSEQ_1.concat F (FINSEQ_1.singletonSeq d)) f := by
      refine ⟨hf_fun, ?_, fun n hn hne hlt => ?_⟩
      · rw [hf_app FUNCT_3.one (isNat_iff_omega.mp one_isNatural)]; dsimp only [V]; rw [ite_eq_right h1ne, hw0.2.1]
        have h1d : FUNCT_3.one ∈ RELAT_1.dom F := (FINSEQ_3.th25 hF.1 one_isNatural).mpr ⟨nat_le_refl one_isNatural, h1F⟩
        exact ((FINSEQ_1.def7 hF.1 hs).2.1 FUNCT_3.one h1d).symm
      · rw [hFc_len] at hlt
        have hnle : n ≤ᵉ FINSEQ_1.len F := (NAT_1.th13 hn hlenN).mp hlt
        have hn_ne : n ≠ FINSEQ_1.len F +ᶜ FUNCT_3.one :=
          (nat_lt_of_le_of_lt hn hlenN (NAT_1.add_isNatural hlenN one_isNatural) hnle (nat_lt_add_one hlenN)).2
        rw [hf_app n (isNat_iff_omega.mp hn)]; dsimp only [V]; rw [ite_eq_right hn_ne]
        rw [hf_app (n +ᶜ FUNCT_3.one) (isNat_iff_omega.mp (NAT_1.add_isNatural hn one_isNatural))]; dsimp only [V]
        by_cases hneq : n = FINSEQ_1.len F
        · subst hneq; rw [ite_eq_left rfl, FINSEQ_1.th42 hF.1 d]
        · have hltF : n <ᵉ FINSEQ_1.len F := ⟨hnle, hneq⟩
          have hn1_ne : n +ᶜ FUNCT_3.one ≠ FINSEQ_1.len F +ᶜ FUNCT_3.one := fun h => by
            have h1 := (XREAL_1.th6 (nat_isReal hn) (nat_isReal hlenN) (nat_isReal one_isNatural)).mpr (by rw [h]; exact nat_le_refl (NAT_1.add_isNatural hlenN one_isNatural))
            have h2 := (XREAL_1.th6 (nat_isReal hlenN) (nat_isReal hn) (nat_isReal one_isNatural)).mpr (by rw [← h]; exact nat_le_refl (NAT_1.add_isNatural hn one_isNatural))
            exact hneq (nat_le_antisymm hn hlenN h1 h2)
          rw [ite_eq_right hn1_ne, hw0.2.2 n hn hne hltF]
          have hn1N := NAT_1.add_isNatural hn one_isNatural
          have h1n : FUNCT_3.one ≤ᵉ n := one_le_of_ne_zero hn (fun h => hne h.symm)
          have hn1le : n +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len F := by
            have h1 : n +ᶜ FUNCT_3.one ≤ᵉ (FINSEQ_1.len F -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one :=
              XREAL_1.th7 (nat_isReal hn) (nat_isReal (nat_sub_isNatural hlenN one_isNatural h1F)) (nat_isReal one_isNatural) (nat_isReal one_isNatural)
                ((NAT_1.th13 hn (nat_sub_isNatural hlenN one_isNatural h1F)).mp (by rwa [nat_sub_add_cancel hlenN one_isNatural h1F]))
                (nat_le_refl one_isNatural)
            rwa [nat_sub_add_cancel hlenN one_isNatural h1F] at h1
          have hn1d : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom F :=
            (FINSEQ_3.th25 hF.1 hn1N).mpr ⟨nat_le_trans one_isNatural hn hn1N h1n (nat_le_add_right hn one_isNatural), hn1le⟩
          rw [(FINSEQ_1.def7 hF.1 hs).2.1 (n +ᶜ FUNCT_3.one) hn1d]
    have heq : BINOP_1.apply2 g (foldOp D g F) d = foldOp D g (FINSEQ_1.concat F (FINSEQ_1.singletonSeq d)) :=
      th2 hD hg hFc_of h1Fc ⟨f, hw, by
        rw [hFc_len, hf_app (FINSEQ_1.len F +ᶜ FUNCT_3.one) (isNat_iff_omega.mp (NAT_1.add_isNatural hlenN one_isNatural))]
        dsimp only [V]; rw [ite_eq_left rfl, ← hfold0]⟩
    exact heq.symm

/-- FINSOP_1:3 (Th3) — g "**" F = g $$(findom F, (NAT --> the_unity_wrt g) +* F) for associative commutative g. -/
theorem th3 {D g F : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D)
    (hF : FINSEQ_1.isFinSequenceOf D F)
    (hcond : SETWISEO.isHavingAUnity g D ∨ FUNCT_3.one ≤ᵉ FINSEQ_1.len F)
    (hassoc : BINOP_1.isAssociative g D) (hcomm : BINOP_1.isCommutative g D) :
    foldOp D g F =
      SETWISEO.setwiseFold g (RELAT_1.dom F)
        (FUNCT_4.override (FUNCOP_1.mapsTo ORDINAL1.omega (SETWISEO.unity g D)) F)
        ORDINAL1.omega D hD (findom_mem_Fin hF.1) := by
  let u := SETWISEO.unity g D
  have hu_mem : u ∈ D := unity_mem_total hD
  let base := FUNCOP_1.mapsTo ORDINAL1.omega u
  have hbase_fn : FUNCT_1.isFunction base := FUNCOP_1.mapsTo_isFunction ORDINAL1.omega u
  have hbase_dom : RELAT_1.dom base = ORDINAL1.omega := (FUNCOP_1.th13 ORDINAL1.omega u).1
  have hbase_fun : FUNCT_2.isFunctionOf base ORDINAL1.omega D := by
    refine ⟨⟨hbase_fn, fun z hz => ?_⟩, ⟨fun _ => hbase_dom, fun h => absurd h hD⟩⟩
    obtain ⟨a, b, rfl⟩ := hbase_fn.1 z hz
    have ha : a ∈ ORDINAL1.omega := hbase_dom ▸ (RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩
    have hb : b = FUNCT_1.apply base a := ((FUNCT_1.th1 hbase_fn.2).mp hz).2
    rw [hb, FUNCOP_1.th7 ha]
    exact (ZFMISC_1.def2 ORDINAL1.omega D _).mpr ⟨a, u, ha, hu_mem, rfl⟩
  let ov := FUNCT_4.override base F
  have hov_fun : FUNCT_2.isFunctionOf ov ORDINAL1.omega D := override_isFunctionOf hD hbase_fun hF
  by_cases hlen0 : FINSEQ_1.len F = ∅
  · have hFe : F = ∅ := finSeqOf_empty hF hlen0
    have hu : SETWISEO.isHavingAUnity g D :=
      hcond.resolve_right fun h1 => ne_zero_of_one_le (FINSEQ_1.len_isNatural hF.1) h1 hlen0
    subst hFe
    rw [th10 hD hg hu]
    have h31 := SETWISEO.th31 omega_ne_empty hD hg hov_fun hcomm hassoc hu
    have hd : RELAT_1.dom (∅ : TarskiSet.{u}) = SETWISEO.emptyFin ORDINAL1.omega := RELAT_1.th38.1
    have hcongr : ∀ (A : TarskiSet.{u}) (hA : A ∈ FINSUB_1.Fin ORDINAL1.omega),
        A = SETWISEO.emptyFin ORDINAL1.omega →
        SETWISEO.setwiseFold g A ov ORDINAL1.omega D hD hA =
          SETWISEO.setwiseFold g (SETWISEO.emptyFin ORDINAL1.omega) ov ORDINAL1.omega D hD (SETWISEO.empty_mem_Fin ORDINAL1.omega) := by
      rintro A hA rfl; rfl
    exact h31.symm.trans (hcongr _ (findom_mem_Fin hF.1) hd).symm
  · have h1F : FUNCT_3.one ≤ᵉ FINSEQ_1.len F := one_le_of_ne_zero (FINSEQ_1.len_isNatural hF.1) hlen0
    have hdom_ne : RELAT_1.dom F ≠ ∅ := fun h0 => by
      have hm : FUNCT_3.one ∈ RELAT_1.dom F := (FINSEQ_3.th25 hF.1 one_isNatural).mpr ⟨nat_le_refl one_isNatural, h1F⟩
      rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm
    obtain ⟨f, hw, hfold⟩ := th1 hD hg hF h1F
    have hsf_mem : SETWISEO.setwiseFold g (RELAT_1.dom F) ov ORDINAL1.omega D hD (findom_mem_Fin hF.1) ∈ D :=
      SETWISEO.setwiseFold_mem hD (findom_mem_Fin hF.1) hdom_ne hg hov_fun
    obtain ⟨G, _, hG_B, _, hG_sing, hG_step⟩ :=
      (SETWISEO.def3 omega_ne_empty hD hsf_mem (findom_mem_Fin hF.1) (Or.inl hdom_ne) hg hov_fun hcomm hassoc).mp rfl
    have hG_seg : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len F →
        FUNCT_1.apply G (FINSEQ_1.Seg n) = FUNCT_1.apply f n := by
      refine NAT_1.sch_NatInd (fun n => FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len F → FUNCT_1.apply G (FINSEQ_1.Seg n) = FUNCT_1.apply f n)
        (fun h10 _ => False.elim (ne_zero_of_one_le zero_isNatural h10 rfl))
        (fun k hk ih _ hle => ?_)
      by_cases hk0 : k = ∅
      · subst hk0
        rw [nat_zero_add one_isNatural, FINSEQ_1.th2.1,
            hG_sing FUNCT_3.one (isNat_iff_omega.mp one_isNatural), hw.2.1]
        have h1d : FUNCT_3.one ∈ RELAT_1.dom F := (FINSEQ_3.th25 hF.1 one_isNatural).mpr ⟨nat_le_refl one_isNatural, h1F⟩
        exact FUNCT_4.th13 h1d
      · have h1k : FUNCT_3.one ≤ᵉ k := one_le_of_ne_zero hk hk0
        have hk1N := NAT_1.add_isNatural hk one_isNatural
        have hlt : k <ᵉ FINSEQ_1.len F := nat_lt_of_lt_of_le hk hk1N (FINSEQ_1.len_isNatural hF.1) (nat_lt_add_one hk) hle
        have hCk_fin : FINSEQ_1.Seg k ∈ FINSUB_1.Fin ORDINAL1.omega :=
          (FINSUB_1.def5 ORDINAL1.omega _).mpr ⟨fun z hz => isNat_iff_omega.mp ((FINSEQ_1.def1 k z).mp hz).1, FINSEQ_1.seg_isFinite hk⟩
        have hCk_sub : FINSEQ_1.Seg k ⊆ RELAT_1.dom F := by
          rw [← FINSEQ_1.def3 hF.1]; exact (FINSEQ_1.th5 hk (FINSEQ_1.len_isNatural hF.1)).mp hlt.1
        have hCk_ne : FINSEQ_1.Seg k ≠ ∅ := fun h0 => by
          have hm : FUNCT_3.one ∈ FINSEQ_1.Seg k := (FINSEQ_1.def1 k _).mpr ⟨one_isNatural, nat_le_refl one_isNatural, h1k⟩
          rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm
        have hk1d : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom F :=
          (FINSEQ_3.th25 hF.1 hk1N).mpr ⟨nat_le_trans one_isNatural hk hk1N h1k (nat_le_add_right hk one_isNatural), hle⟩
        have hk1_diff : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom F \ FINSEQ_1.Seg k :=
          (XBOOLE_0.def5 _ _ _).mpr ⟨hk1d, add_one_not_mem_seg hk⟩
        rw [seg_add_one hk,
            hG_step (FINSEQ_1.Seg k) hCk_fin hCk_sub hCk_ne (k +ᶜ FUNCT_3.one) (isNat_iff_omega.mp hk1N) hk1_diff,
            ih h1k hlt.1, hw.2.2 k hk (fun h => hk0 h.symm) hlt,
            FUNCT_4.th13 hk1d]
    rw [hfold, hG_B, ← FINSEQ_1.def3 hF.1]
    exact (hG_seg (FINSEQ_1.len F) (FINSEQ_1.len_isNatural hF.1) h1F (nat_le_refl (FINSEQ_1.len_isNatural hF.1))).symm

/-- FINSOP_1:5 (Th5) — g is associative → g "**" (F ^ G) = g.(g "**" F, g "**" G). -/
theorem th5 {D g F G : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D)
    (hF : FINSEQ_1.isFinSequenceOf D F) (hG : FINSEQ_1.isFinSequenceOf D G)
    (hassoc : BINOP_1.isAssociative g D)
    (hcond : SETWISEO.isHavingAUnity g D ∨ (FUNCT_3.one ≤ᵉ FINSEQ_1.len F ∧ FUNCT_3.one ≤ᵉ FINSEQ_1.len G)) :
    foldOp D g (FINSEQ_1.concat F G) = BINOP_1.apply2 g (foldOp D g F) (foldOp D g G) := by
  let P : TarskiSet.{u} → Prop := fun n =>
    ∀ G, FINSEQ_1.isFinSequenceOf D G → FINSEQ_1.len G = n →
      (SETWISEO.isHavingAUnity g D ∨ (FUNCT_3.one ≤ᵉ FINSEQ_1.len F ∧ FUNCT_3.one ≤ᵉ FINSEQ_1.len G)) →
      foldOp D g (FINSEQ_1.concat F G) = BINOP_1.apply2 g (foldOp D g F) (foldOp D g G)
  have hP : ∀ n, ORDINAL1.isNatural n → P n := NAT_1.sch_NatInd P
    (fun G hG hlen0 hcond' => by
      have hGe : G = ∅ := finSeqOf_empty hG hlen0
      have hu : SETWISEO.isHavingAUnity g D :=
        hcond'.resolve_right fun h => ne_zero_of_one_le (FINSEQ_1.len_isNatural hG.1) h.2 hlen0
      rw [hGe, (FINSEQ_1.th34 hF.1).1, th10 hD hg hu,
          binop_unity_right hD hg hu (foldOp_mem hD hg hF (Or.inl hu))])
    (fun k hk ih G hG hlen hcond' => by
      have h1G : FUNCT_3.one ≤ᵉ FINSEQ_1.len G := by
        rw [hlen, XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex one_isNatural)]
        exact nat_le_add_right one_isNatural hk
      have ⟨hG'of, hG'len, hGeq⟩ := finSeq_split_last hG h1G
      have hG'len_eq : FINSEQ_1.len (FINSEQ_1.cut G (FINSEQ_1.len G -ᶜ FUNCT_3.one)) = k :=
        hG'len.trans (nat_sub_eq_of_add (FINSEQ_1.len_isNatural hG.1) hk one_isNatural hlen)
      have hd_mem : FUNCT_1.apply G (FINSEQ_1.len G) ∈ D :=
        finSeq_apply_mem hG ((FINSEQ_3.th25 hG.1 (FINSEQ_1.len_isNatural hG.1)).mpr ⟨h1G, nat_le_refl (FINSEQ_1.len_isNatural hG.1)⟩)
      have hs := FINSEQ_1.singletonSeq_isFinSequence (FUNCT_1.apply G (FINSEQ_1.len G))
      by_cases hk0 : k = ∅
      · have hG'e : FINSEQ_1.cut G (FINSEQ_1.len G -ᶜ FUNCT_3.one) = ∅ := finSeqOf_empty hG'of (hG'len_eq.trans hk0)
        have hGsing : G = FINSEQ_1.singletonSeq (FUNCT_1.apply G (FINSEQ_1.len G)) :=
          hGeq.trans (by rw [hG'e, (FINSEQ_1.th34 hs).2])
        have hcondF : SETWISEO.isHavingAUnity g D ∨ FUNCT_3.one ≤ᵉ FINSEQ_1.len F :=
          hcond'.imp_right fun h => h.1
        rw [hGsing, th4 hD hg hF hd_mem hcondF, th11 hD hg hd_mem]
      · have h1k : FUNCT_3.one ≤ᵉ k := one_le_of_ne_zero hk hk0
        have hcondG' : SETWISEO.isHavingAUnity g D ∨ (FUNCT_3.one ≤ᵉ FINSEQ_1.len F ∧ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.cut G (FINSEQ_1.len G -ᶜ FUNCT_3.one))) :=
          hcond'.imp_right fun h => ⟨h.1, hG'len_eq.symm ▸ h1k⟩
        have hFG'_of : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.concat F (FINSEQ_1.cut G (FINSEQ_1.len G -ᶜ FUNCT_3.one))) :=
          ⟨FINSEQ_1.concat_isFinSequence hF.1 hG'of.1, fun z hz => by
            rw [FINSEQ_1.th31 hF.1 hG'of.1] at hz
            rcases (XBOOLE_0.def3 _ _ z).mp hz with h1 | h2
            · exact hF.2 z h1
            · exact hG'of.2 z h2⟩
        have h1FG' : FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.concat F (FINSEQ_1.cut G (FINSEQ_1.len G -ᶜ FUNCT_3.one))) := by
          rw [FINSEQ_1.th22 hF.1 hG'of.1, hG'len_eq, XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hF.1)) (nat_isComplex hk)]
          exact nat_le_trans one_isNatural hk (NAT_1.add_isNatural hk (FINSEQ_1.len_isNatural hF.1)) h1k (nat_le_add_right hk (FINSEQ_1.len_isNatural hF.1))
        rw [hGeq, ← FINSEQ_1.th32 hF.1 hG'of.1 hs,
            th4 hD hg hFG'_of hd_mem (Or.inr h1FG'),
            th4 hD hg hG'of hd_mem (Or.inr (hG'len_eq.symm ▸ h1k)),
            ih _ hG'of hG'len_eq hcondG']
        exact (binop_assoc_mem hassoc
          (foldOp_mem hD hg hF (hcond'.imp_right fun h => h.1))
          (foldOp_mem hD hg hG'of (Or.inr (hG'len_eq.symm ▸ h1k))) hd_mem).symm)
  exact hP (FINSEQ_1.len G) (FINSEQ_1.len_isNatural hG.1) G hG rfl hcond

/-- FINSOP_1:6 (Th6) — g is associative → g "**" (<*d*> ^ F) = g.(d, g "**" F). -/
theorem th6 {D g F d : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D)
    (hF : FINSEQ_1.isFinSequenceOf D F) (hd : d ∈ D)
    (hassoc : BINOP_1.isAssociative g D)
    (hcond : SETWISEO.isHavingAUnity g D ∨ FUNCT_3.one ≤ᵉ FINSEQ_1.len F) :
    foldOp D g (FINSEQ_1.concat (FINSEQ_1.singletonSeq d) F) = BINOP_1.apply2 g d (foldOp D g F) := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence d
  have hs_of : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq d) :=
    ⟨hs, fun z hz => by rw [((FINSEQ_1.th39 hs).mp rfl).2] at hz; exact ((TARSKI.def1 d z).mp hz) ▸ hd⟩
  have h1s : FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.singletonSeq d) :=
    ((FINSEQ_1.th39 hs).mp rfl).1.symm ▸ nat_le_refl one_isNatural
  rw [th5 hD hg hs_of hF hassoc (hcond.imp_right fun h => ⟨h1s, h⟩), th11 hD hg hd]

/-- FINSOP_1:7 (Th7) — Permutation invariance: G = F * P → g "**" F = g "**" G for commutative associative g. -/
theorem th7 {D g F G P : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D)
    (hF : FINSEQ_1.isFinSequenceOf D F) (hG : FINSEQ_1.isFinSequenceOf D G)
    (hcomm : BINOP_1.isCommutative g D) (hassoc : BINOP_1.isAssociative g D)
    (hcond : SETWISEO.isHavingAUnity g D ∨ FUNCT_3.one ≤ᵉ FINSEQ_1.len F)
    (hP : FUNCT_2.isPermutation P (RELAT_1.dom F))
    (hcomp : G = RELAT_1.comp P F) :
    foldOp D g F = foldOp D g G := by
  let Q : TarskiSet.{u} → Prop := fun n =>
    ∀ F G P, FINSEQ_1.isFinSequenceOf D F → FINSEQ_1.isFinSequenceOf D G →
      FINSEQ_1.len F = n →
      (SETWISEO.isHavingAUnity g D ∨ FUNCT_3.one ≤ᵉ n) →
      FUNCT_2.isPermutation P (RELAT_1.dom F) →
      G = RELAT_1.comp P F →
      foldOp D g F = foldOp D g G
  have hQ : ∀ n, ORDINAL1.isNatural n → Q n := NAT_1.sch_NatInd Q
    (fun F G P hF _ hlen0 _ _ hcomp => by
      have hFe : F = ∅ := finSeqOf_empty hF hlen0
      have hGe : G = ∅ := by rw [hcomp, hFe]; exact RELAT_1.th39.2
      rw [hFe, hGe])
    (fun k hk ih F G P hF hG hlen _ hP hcomp => by
      classical
      have hk1N := NAT_1.add_isNatural hk one_isNatural
      have h1F : FUNCT_3.one ≤ᵉ FINSEQ_1.len F := by
        rw [hlen, XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex one_isNatural)]
        exact nat_le_add_right one_isNatural hk
      have hdomF : RELAT_1.dom F = FINSEQ_1.Seg (k +ᶜ FUNCT_3.one) := by
        rw [← FINSEQ_1.def3 hF.1, hlen]
      have hdomF_ne : RELAT_1.dom F ≠ ∅ := fun h0 => by
        have hm : FUNCT_3.one ∈ RELAT_1.dom F := (FINSEQ_3.th25 hF.1 one_isNatural).mpr ⟨nat_le_refl one_isNatural, h1F⟩
        rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm
      have hP_dom : RELAT_1.dom P = RELAT_1.dom F := hP.1.2.1 hdomF_ne
      have hP_rng : RELAT_1.rng P = RELAT_1.dom F := hP.2.2
      have hP_11 : FUNCT_1.isOneToOne P := hP.2.1
      have hP_fn : FUNCT_1.isFunction P := hP.1.1.1
      have hdomG : RELAT_1.dom G = RELAT_1.dom F := by
        rw [hcomp, RELAT_1.th27 (hP_rng ▸ fun _ h => h), hP_dom]
      have hlenG : FINSEQ_1.len G = k +ᶜ FUNCT_3.one :=
        ((FINSEQ_3.th29 hG.1 hF.1).mpr hdomG).trans hlen
      by_cases hk0 : k = ∅
      · have hlen1 : FINSEQ_1.len F = FUNCT_3.one := by rw [hlen, hk0, nat_zero_add one_isNatural]
        have hlenG1 : FINSEQ_1.len G = FUNCT_3.one := by rw [hlenG, hk0, nat_zero_add one_isNatural]
        have h1d : FUNCT_3.one ∈ RELAT_1.dom F := (FINSEQ_3.th25 hF.1 one_isNatural).mpr ⟨nat_le_refl one_isNatural, h1F⟩
        have hP1 : FUNCT_1.apply P FUNCT_3.one = FUNCT_3.one := by
          have hm : FUNCT_1.apply P FUNCT_3.one ∈ RELAT_1.dom F :=
            hP_rng ▸ (FUNCT_1.def3 hP_fn.2).mpr ⟨FUNCT_3.one, hP_dom.symm ▸ h1d, rfl⟩
          rw [← FINSEQ_1.def3 hF.1, hlen1, FINSEQ_1.th2.1] at hm
          exact (TARSKI.def1 _ _).mp hm
        have hFG : F = G := finSeq_eq_of_len_apply hF.1 hG.1 (hlen1.trans hlenG1.symm) fun j hj => by
          rw [hlen1, FINSEQ_1.th2.1] at hj
          rw [(TARSKI.def1 _ _).mp hj, hcomp, FUNCT_1.th13 hP_fn.2 hF.1.1.2 (hP_dom.symm ▸ h1d), hP1]
        rw [hFG]
      · have h1k : FUNCT_3.one ≤ᵉ k := one_le_of_ne_zero hk hk0
        have ⟨hF'of, hF'len, hFeq⟩ := finSeq_split_last hF h1F
        have hF'len_k : FINSEQ_1.len (FINSEQ_1.cut F (FINSEQ_1.len F -ᶜ FUNCT_3.one)) = k :=
          hF'len.trans (nat_sub_eq_of_add (FINSEQ_1.len_isNatural hF.1) hk one_isNatural hlen)
        have hk1_dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom F :=
          (FINSEQ_3.th25 hF.1 hk1N).mpr ⟨nat_le_trans one_isNatural hk hk1N h1k (nat_le_add_right hk one_isNatural), hlen.symm ▸ nat_le_refl hk1N⟩
        have hd_mem : FUNCT_1.apply F (k +ᶜ FUNCT_3.one) ∈ D := finSeq_apply_mem hF hk1_dom
        obtain ⟨m, hmD, hmP⟩ := (FUNCT_1.def3 hP_fn.2).mp (hP_rng.symm ▸ hk1_dom)
        have hmF : m ∈ RELAT_1.dom F := hP_dom ▸ hmD
        have hmS : m ∈ FINSEQ_1.Seg (k +ᶜ FUNCT_3.one) := hdomF ▸ hmF
        have hmN : ORDINAL1.isNatural m := ((FINSEQ_1.def1 _ m).mp hmS).1
        have ⟨h1m, hmk1⟩ := ((FINSEQ_1.def1 _ m).mp hmS).2
        have hGm : FUNCT_1.apply G m = FUNCT_1.apply F (k +ᶜ FUNCT_3.one) := by
          rw [hcomp, FUNCT_1.th13 hP_fn.2 hF.1.1.2 hmD, ← hmP]
        let m1 := m -ᶜ FUNCT_3.one
        have hm1N := nat_sub_isNatural hmN one_isNatural h1m
        have hm1le : m1 ≤ᵉ k := by
          have h1 : m1 +ᶜ FUNCT_3.one ≤ᵉ k +ᶜ FUNCT_3.one := by rwa [nat_sub_add_cancel hmN one_isNatural h1m]
          exact (XREAL_1.th6 (nat_isReal hm1N) (nat_isReal hk) (nat_isReal one_isNatural)).mpr h1
        let m2 := (k +ᶜ FUNCT_3.one) -ᶜ m
        have hm2N := nat_sub_isNatural hk1N hmN hmk1
        have hm12 : m1 +ᶜ m2 = k := by
          have h1 : (m1 +ᶜ m2) +ᶜ FUNCT_3.one = k +ᶜ FUNCT_3.one := by
            rw [← XCMPLX_1.th1 (nat_isComplex hm1N) (nat_isComplex hm2N) (nat_isComplex one_isNatural),
                XCMPLX_0.add_comm (nat_isComplex hm2N) (nat_isComplex one_isNatural),
                XCMPLX_1.th1 (nat_isComplex hm1N) (nat_isComplex one_isNatural) (nat_isComplex hm2N),
                nat_sub_add_cancel hmN one_isNatural h1m,
                XCMPLX_0.add_comm (nat_isComplex hmN) (nat_isComplex hm2N),
                nat_sub_add_cancel hk1N hmN hmk1]
          exact (nat_sub_eq_of_add hk1N (NAT_1.add_isNatural hm1N hm2N) one_isNatural h1.symm).symm.trans
            (nat_sub_eq_of_add hk1N hk one_isNatural rfl)
        let G1 := FINSEQ_1.cut G m1
        have hG1fs : FINSEQ_1.isFinSequence G1 := FINSEQ_1.cut_isFinSequence hG.1 hm1N
        have hG1of : FINSEQ_1.isFinSequenceOf D G1 := ⟨hG1fs, XBOOLE_1.th1 RELAT_1.th70 hG.2⟩
        have hG1len : FINSEQ_1.len G1 = m1 :=
          FINSEQ_1.th59 hG.1 hm1N (hlenG.symm ▸ nat_le_trans hm1N hk hk1N hm1le (nat_le_add_right hk one_isNatural))
        obtain ⟨G2, hG2_fn, hG2_dom, hG2_app⟩ := FUNCT_1.sch_Lambda (FINSEQ_1.Seg m2) (fun j => FUNCT_1.apply G (m +ᶜ j))
        have hG2fs : FINSEQ_1.isFinSequence G2 := ⟨hG2_fn, m2, hm2N, hG2_dom⟩
        have hG2len : FINSEQ_1.len G2 = m2 :=
          FINSEQ_1.th6 (FINSEQ_1.len_isNatural hG2fs) hm2N ((FINSEQ_1.def3 hG2fs).trans hG2_dom)
        have hshiftG : ∀ j, j ∈ FINSEQ_1.Seg m2 → m +ᶜ j ∈ RELAT_1.dom G := fun j hj => by
          have hjN := ((FINSEQ_1.def1 _ j).mp hj).1
          have ⟨h1j, hjm2⟩ := ((FINSEQ_1.def1 _ j).mp hj).2
          refine (FINSEQ_3.th25 hG.1 (NAT_1.add_isNatural hmN hjN)).mpr ⟨?_, ?_⟩
          · exact nat_le_trans one_isNatural hmN (NAT_1.add_isNatural hmN hjN) h1m (nat_le_add_right hmN hjN)
          · rw [hlenG]
            have h1 := XREAL_1.th7 (nat_isReal hmN) (nat_isReal hmN) (nat_isReal hjN) (nat_isReal hm2N) (nat_le_refl hmN) hjm2
            rwa [XCMPLX_0.add_comm (nat_isComplex hmN) (nat_isComplex hm2N), nat_sub_add_cancel hk1N hmN hmk1] at h1
        have hG2of : FINSEQ_1.isFinSequenceOf D G2 := ⟨hG2fs, fun y hy => by
          obtain ⟨j, hj, rfl⟩ := (FUNCT_1.def3 hG2_fn.2).mp hy
          rw [hG2_app j (hG2_dom ▸ hj)]; exact finSeq_apply_mem hG (hshiftG j (hG2_dom ▸ hj))⟩
        let d := FUNCT_1.apply F (k +ᶜ FUNCT_3.one)
        have hsd := FINSEQ_1.singletonSeq_isFinSequence d
        have hsd_of : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq d) :=
          ⟨hsd, fun z hz => by rw [((FINSEQ_1.th39 hsd).mp rfl).2] at hz; exact ((TARSKI.def1 d z).mp hz) ▸ hd_mem⟩
        have hG1d_fs := FINSEQ_1.concat_isFinSequence hG1fs hsd
        have hG1d_len : FINSEQ_1.len (FINSEQ_1.concat G1 (FINSEQ_1.singletonSeq d)) = m := by
          rw [FINSEQ_1.th22 hG1fs hsd, hG1len, ((FINSEQ_1.th39 hsd).mp rfl).1, nat_sub_add_cancel hmN one_isNatural h1m]
        have hG_decomp : G = FINSEQ_1.concat (FINSEQ_1.concat G1 (FINSEQ_1.singletonSeq d)) G2 := by
          have hlen_eq : FINSEQ_1.len G = FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.concat G1 (FINSEQ_1.singletonSeq d)) G2) := by
            rw [FINSEQ_1.th22 hG1d_fs hG2fs, hG1d_len, hG2len, hlenG,
                XCMPLX_0.add_comm (nat_isComplex hmN) (nat_isComplex hm2N), nat_sub_add_cancel hk1N hmN hmk1]
          refine finSeq_eq_of_len_apply hG.1 (FINSEQ_1.concat_isFinSequence hG1d_fs hG2fs) hlen_eq fun j hj => ?_
          rw [hlenG] at hj
          have hjN := ((FINSEQ_1.def1 _ j).mp hj).1
          have ⟨h1j, hjk1⟩ := ((FINSEQ_1.def1 _ j).mp hj).2
          by_cases hjm : j ≤ᵉ m
          · have hjD1 : j ∈ RELAT_1.dom (FINSEQ_1.concat G1 (FINSEQ_1.singletonSeq d)) :=
              (FINSEQ_3.th25 hG1d_fs hjN).mpr ⟨h1j, hG1d_len.symm ▸ hjm⟩
            rw [(FINSEQ_1.def7 hG1d_fs hG2fs).2.1 j hjD1]
            by_cases hjeq : j = m
            · rw [hjeq]
              have hm_eq : m = FINSEQ_1.len G1 +ᶜ FUNCT_3.one := by rw [hG1len, nat_sub_add_cancel hmN one_isNatural h1m]
              have h42 := FINSEQ_1.th42 hG1fs d
              rw [← hm_eq] at h42
              rw [h42]; exact hGm
            · have hjm1 : j ≤ᵉ m1 := (NAT_1.th13 hjN hm1N).mp (by rw [nat_sub_add_cancel hmN one_isNatural h1m]; exact ⟨hjm, hjeq⟩)
              have hjS1 : j ∈ FINSEQ_1.Seg m1 := (FINSEQ_1.def1 _ j).mpr ⟨hjN, h1j, hjm1⟩
              have hjG1 : j ∈ RELAT_1.dom G1 := (FINSEQ_3.th25 hG1fs hjN).mpr ⟨h1j, hG1len.symm ▸ hjm1⟩
              rw [(FINSEQ_1.def7 hG1fs hsd).2.1 j hjG1]; dsimp only [G1]; unfold FINSEQ_1.cut; rw [FUNCT_1.th49 hG.1.1.2 hjS1]
          · have hmj : m <ᵉ j := by
              rcases nat_le_total hmN hjN with h | h
              · exact ⟨h, fun he => hjm (he ▸ nat_le_refl hmN)⟩
              · exact absurd h hjm
            let r := j -ᶜ m
            have hrN := nat_sub_isNatural hjN hmN hmj.1
            have h1r : FUNCT_3.one ≤ᵉ r := one_le_of_ne_zero hrN fun h0 => by
              have hs' : r +ᶜ m = j := nat_sub_add_cancel hjN hmN hmj.1
              rw [h0, nat_zero_add hmN] at hs'; exact hmj.2 hs'
            have hrm2 : r ≤ᵉ m2 := by
              have h1 : r +ᶜ m ≤ᵉ m2 +ᶜ m := by
                rw [nat_sub_add_cancel hjN hmN hmj.1, nat_sub_add_cancel hk1N hmN hmk1]; exact hjk1
              exact (XREAL_1.th6 (nat_isReal hrN) (nat_isReal hm2N) (nat_isReal hmN)).mpr h1
            have hrS : r ∈ FINSEQ_1.Seg m2 := (FINSEQ_1.def1 _ r).mpr ⟨hrN, h1r, hrm2⟩
            have hrD : r ∈ RELAT_1.dom G2 := hG2_dom.symm ▸ hrS
            have hj_eq : j = FINSEQ_1.len (FINSEQ_1.concat G1 (FINSEQ_1.singletonSeq d)) +ᶜ r := by
              rw [hG1d_len, XCMPLX_0.add_comm (nat_isComplex hmN) (nat_isComplex hrN), nat_sub_add_cancel hjN hmN hmj.1]
            have hdef7 := (FINSEQ_1.def7 hG1d_fs hG2fs).2.2 r hrD
            rw [← hj_eq] at hdef7
            rw [hdef7, hG2_app r hrS, XCMPLX_0.add_comm (nat_isComplex hmN) (nat_isComplex hrN), nat_sub_add_cancel hjN hmN hmj.1]
        let G' := FINSEQ_1.concat G1 G2
        have hG'fs := FINSEQ_1.concat_isFinSequence hG1fs hG2fs
        have hG'of : FINSEQ_1.isFinSequenceOf D G' := ⟨hG'fs, fun z hz => by
          rw [FINSEQ_1.th31 hG1fs hG2fs] at hz
          rcases (XBOOLE_0.def3 _ _ z).mp hz with h1 | h2
          · exact hG1of.2 z h1
          · exact hG2of.2 z h2⟩
        have hG'len : FINSEQ_1.len G' = k := by rw [FINSEQ_1.th22 hG1fs hG2fs, hG1len, hG2len, hm12]
        have hfold_G : foldOp D g G = BINOP_1.apply2 g (foldOp D g G') d := by
          rw [hG_decomp]
          by_cases hm1_0 : m1 = ∅
          · have hG1e : G1 = ∅ := finSeqOf_empty hG1of (hG1len.trans hm1_0)
            have hG2_ne0 : m2 ≠ ∅ := fun h0 => by rw [hm1_0, h0, nat_add_zero zero_isNatural] at hm12; exact hk0 hm12.symm
            have h1G2 : FUNCT_3.one ≤ᵉ FINSEQ_1.len G2 := hG2len.symm ▸ one_le_of_ne_zero hm2N hG2_ne0
            have hG'eq : G' = G2 := by rw [show G' = FINSEQ_1.concat G1 G2 from rfl, hG1e, (FINSEQ_1.th34 hG2fs).2]
            rw [hG1e, (FINSEQ_1.th34 hsd).2, th6 hD hg hG2of hd_mem hassoc (Or.inr h1G2), hG'eq]
            exact binop_comm_mem hcomm hd_mem (foldOp_mem hD hg hG2of (Or.inr h1G2))
          · have h1G1 : FUNCT_3.one ≤ᵉ FINSEQ_1.len G1 := hG1len.symm ▸ one_le_of_ne_zero hm1N hm1_0
            by_cases hm2_0 : m2 = ∅
            · have hG2e : G2 = ∅ := finSeqOf_empty hG2of (hG2len.trans hm2_0)
              have hG'eq : G' = G1 := by rw [show G' = FINSEQ_1.concat G1 G2 from rfl, hG2e, (FINSEQ_1.th34 hG1fs).1]
              rw [hG2e, (FINSEQ_1.th34 hG1d_fs).1, hG'eq, th4 hD hg hG1of hd_mem (Or.inr h1G1)]
            · have h1G2 : FUNCT_3.one ≤ᵉ FINSEQ_1.len G2 := hG2len.symm ▸ one_le_of_ne_zero hm2N hm2_0
              have hG1d_of : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.concat G1 (FINSEQ_1.singletonSeq d)) :=
                ⟨hG1d_fs, fun z hz => by
                  rw [FINSEQ_1.th31 hG1fs hsd] at hz
                  rcases (XBOOLE_0.def3 _ _ z).mp hz with h1 | h2
                  · exact hG1of.2 z h1
                  · exact hsd_of.2 z h2⟩
              have h1G1d : FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.concat G1 (FINSEQ_1.singletonSeq d)) := hG1d_len.symm ▸ h1m
              rw [th5 hD hg hG1d_of hG2of hassoc (Or.inr ⟨h1G1d, h1G2⟩),
                  th4 hD hg hG1of hd_mem (Or.inr h1G1),
                  th5 hD hg hG1of hG2of hassoc (Or.inr ⟨h1G1, h1G2⟩)]
              have ha1 := foldOp_mem hD hg hG1of (Or.inr h1G1)
              have ha2 := foldOp_mem hD hg hG2of (Or.inr h1G2)
              rw [← binop_assoc_mem hassoc ha1 hd_mem ha2,
                  binop_comm_mem hcomm hd_mem ha2,
                  binop_assoc_mem hassoc ha1 ha2 hd_mem]
        let F' := FINSEQ_1.cut F (FINSEQ_1.len F -ᶜ FUNCT_3.one)
        have hdomF' : RELAT_1.dom F' = FINSEQ_1.Seg k := by rw [← FINSEQ_1.def3 hF'of.1, hF'len_k]
        let shift : TarskiSet.{u} → TarskiSet.{u} := fun j => if j ≤ᵉ m1 then j else j +ᶜ FUNCT_3.one
        obtain ⟨P', hP'_fn, hP'_dom, hP'_app⟩ := FUNCT_1.sch_Lambda (FINSEQ_1.Seg k) (fun j => FUNCT_1.apply P (shift j))
        have hshift_in : ∀ j, j ∈ FINSEQ_1.Seg k → shift j ∈ RELAT_1.dom F ∧ shift j ≠ m := fun j hj => by
          have hjN := ((FINSEQ_1.def1 _ j).mp hj).1
          have ⟨h1j, hjk⟩ := ((FINSEQ_1.def1 _ j).mp hj).2
          dsimp only [shift]
          by_cases hle : j ≤ᵉ m1
          · rw [ite_eq_left hle]
            refine ⟨(FINSEQ_3.th25 hF.1 hjN).mpr ⟨h1j, hlen.symm ▸ nat_le_trans hjN hk hk1N hjk (nat_le_add_right hk one_isNatural)⟩, ?_⟩
            intro heq; subst heq
            have hlt := nat_lt_add_one hm1N
            rw [nat_sub_add_cancel hmN one_isNatural h1m] at hlt
            exact (nat_lt_of_lt_of_le hm1N hmN hm1N hlt hle).2 rfl
          · rw [ite_eq_right hle]
            have hmj : m ≤ᵉ j := by
              rcases nat_le_total hmN hjN with h | h
              · exact h
              · by_cases heq : j = m
                · exact heq.symm ▸ nat_le_refl hmN
                · exact absurd ((NAT_1.th13 hjN hm1N).mp (by rw [nat_sub_add_cancel hmN one_isNatural h1m]; exact ⟨h, heq⟩)) hle
            have hj1N := NAT_1.add_isNatural hjN one_isNatural
            refine ⟨(FINSEQ_3.th25 hF.1 hj1N).mpr ⟨nat_le_trans one_isNatural hjN hj1N h1j (nat_le_add_right hjN one_isNatural),
              hlen.symm ▸ XREAL_1.th7 (nat_isReal hjN) (nat_isReal hk) (nat_isReal one_isNatural) (nat_isReal one_isNatural) hjk (nat_le_refl one_isNatural)⟩, ?_⟩
            exact (nat_lt_of_le_of_lt hmN hjN hj1N hmj (nat_lt_add_one hjN)).2.symm
        have hP'_rng_sub : RELAT_1.rng P' ⊆ FINSEQ_1.Seg k := fun y hy => by
          obtain ⟨j, hj, rfl⟩ := (FUNCT_1.def3 hP'_fn.2).mp hy
          have hjS : j ∈ FINSEQ_1.Seg k := hP'_dom ▸ hj
          rw [hP'_app j hjS]
          have ⟨hsF, hsne⟩ := hshift_in j hjS
          have hPyF : FUNCT_1.apply P (shift j) ∈ RELAT_1.dom F :=
            hP_rng ▸ (FUNCT_1.def3 hP_fn.2).mpr ⟨shift j, hP_dom.symm ▸ hsF, rfl⟩
          have hPyS : FUNCT_1.apply P (shift j) ∈ FINSEQ_1.Seg (k +ᶜ FUNCT_3.one) := hdomF ▸ hPyF
          have hPy_ne : FUNCT_1.apply P (shift j) ≠ k +ᶜ FUNCT_3.one := fun heq =>
            hsne ((FUNCT_1.def4 P).mp hP_11 (shift j) m (hP_dom.symm ▸ hsF) hmD (heq.trans hmP))
          have hPyN := ((FINSEQ_1.def1 _ _).mp hPyS).1
          have ⟨h1y, hyk1⟩ := ((FINSEQ_1.def1 _ _).mp hPyS).2
          exact (FINSEQ_1.def1 _ _).mpr ⟨hPyN, h1y, (NAT_1.th13 hPyN hk).mp ⟨hyk1, hPy_ne⟩⟩
        have hP'_11 : FUNCT_1.isOneToOne P' := (FUNCT_1.def4 P').mpr fun j1 j2 hj1 hj2 heq => by
          have hj1S : j1 ∈ FINSEQ_1.Seg k := hP'_dom ▸ hj1
          have hj2S : j2 ∈ FINSEQ_1.Seg k := hP'_dom ▸ hj2
          rw [hP'_app j1 hj1S, hP'_app j2 hj2S] at heq
          have hsh_eq : shift j1 = shift j2 :=
            (FUNCT_1.def4 P).mp hP_11 (shift j1) (shift j2)
              (hP_dom.symm ▸ (hshift_in j1 hj1S).1) (hP_dom.symm ▸ (hshift_in j2 hj2S).1) heq
          have hj1N := ((FINSEQ_1.def1 _ j1).mp hj1S).1
          have hj2N := ((FINSEQ_1.def1 _ j2).mp hj2S).1
          dsimp only [shift] at hsh_eq
          by_cases h1 : j1 ≤ᵉ m1 <;> by_cases h2 : j2 ≤ᵉ m1
          · rwa [ite_eq_left h1, ite_eq_left h2] at hsh_eq
          · exfalso
            rw [ite_eq_left h1, ite_eq_right h2] at hsh_eq
            have hmj2 : m ≤ᵉ j2 := by
              rcases nat_le_total hmN hj2N with h | h
              · exact h
              · by_cases he : j2 = m
                · exact he.symm ▸ nat_le_refl hmN
                · exact absurd ((NAT_1.th13 hj2N hm1N).mp (by rw [nat_sub_add_cancel hmN one_isNatural h1m]; exact ⟨h, he⟩)) h2
            have hlt1 := nat_lt_add_one hm1N
            rw [nat_sub_add_cancel hmN one_isNatural h1m] at hlt1
            have hlt2 := nat_lt_of_lt_of_le hm1N hmN (NAT_1.add_isNatural hj2N one_isNatural) hlt1
              (nat_le_trans hmN hj2N (NAT_1.add_isNatural hj2N one_isNatural) hmj2 (nat_le_add_right hj2N one_isNatural))
            rw [← hsh_eq] at hlt2
            exact (nat_lt_of_lt_of_le hm1N hj1N hm1N hlt2 h1).2 rfl
          · exfalso
            rw [ite_eq_right h1, ite_eq_left h2] at hsh_eq
            have hmj1 : m ≤ᵉ j1 := by
              rcases nat_le_total hmN hj1N with h | h
              · exact h
              · by_cases he : j1 = m
                · exact he.symm ▸ nat_le_refl hmN
                · exact absurd ((NAT_1.th13 hj1N hm1N).mp (by rw [nat_sub_add_cancel hmN one_isNatural h1m]; exact ⟨h, he⟩)) h1
            have hlt1 := nat_lt_add_one hm1N
            rw [nat_sub_add_cancel hmN one_isNatural h1m] at hlt1
            have hlt2 := nat_lt_of_lt_of_le hm1N hmN (NAT_1.add_isNatural hj1N one_isNatural) hlt1
              (nat_le_trans hmN hj1N (NAT_1.add_isNatural hj1N one_isNatural) hmj1 (nat_le_add_right hj1N one_isNatural))
            rw [hsh_eq] at hlt2
            exact (nat_lt_of_lt_of_le hm1N hj2N hm1N hlt2 h2).2 rfl
          · rw [ite_eq_right h1, ite_eq_right h2] at hsh_eq
            have ha := (XREAL_1.th6 (nat_isReal hj1N) (nat_isReal hj2N) (nat_isReal one_isNatural)).mpr (by rw [hsh_eq]; exact nat_le_refl (NAT_1.add_isNatural hj2N one_isNatural))
            have hb := (XREAL_1.th6 (nat_isReal hj2N) (nat_isReal hj1N) (nat_isReal one_isNatural)).mpr (by rw [← hsh_eq]; exact nat_le_refl (NAT_1.add_isNatural hj1N one_isNatural))
            exact nat_le_antisymm hj1N hj2N ha hb
        have hP'_fs : FINSEQ_1.isFinSequence P' := ⟨hP'_fn, k, hk, hP'_dom⟩
        have hP'_rng : RELAT_1.rng P' = FINSEQ_1.Seg k :=
          (FINSEQ_4.th59 hP'_fs (hP'_dom.symm ▸ hP'_rng_sub) hP'_11).trans hP'_dom
        have hsegk_ne : FINSEQ_1.Seg k ≠ ∅ := fun h0 => by
          have hm : FUNCT_3.one ∈ FINSEQ_1.Seg k := (FINSEQ_1.def1 k _).mpr ⟨one_isNatural, nat_le_refl one_isNatural, h1k⟩
          rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm
        have hP'_rel : RELSET_1.isRelationOf P' (RELAT_1.dom F') (RELAT_1.dom F') := fun z hz => by
          obtain ⟨a, b, rfl⟩ := hP'_fn.1 z hz
          have ha : a ∈ RELAT_1.dom F' := hdomF'.symm ▸ hP'_dom ▸ (RELAT_1.dom_iff P' a).mpr ⟨b, hz⟩
          have hb : b ∈ RELAT_1.dom F' := hdomF'.symm ▸ hP'_rng ▸ (RELAT_1.rng_iff P' b).mpr ⟨a, hz⟩
          exact (ZFMISC_1.def2 _ _ _).mpr ⟨a, b, ha, hb, rfl⟩
        have hP'_perm : FUNCT_2.isPermutation P' (RELAT_1.dom F') :=
          ⟨⟨⟨hP'_fn, hP'_rel⟩, ⟨fun _ => hP'_dom.trans hdomF'.symm, fun h => absurd h (hdomF'.symm ▸ hsegk_ne)⟩⟩,
           hP'_11, hP'_rng.trans hdomF'.symm⟩
        have hG'_comp : G' = RELAT_1.comp P' F' := by
          have hc_fn : FUNCT_1.isFunction (RELAT_1.comp P' F') := FUNCT_1.comp_isFunction hP'_fn hF'of.1.1
          have hc_dom : RELAT_1.dom (RELAT_1.comp P' F') = FINSEQ_1.Seg k := by
            rw [RELAT_1.th27 (by rw [hdomF', hP'_rng]), hP'_dom]
          have hc_fs : FINSEQ_1.isFinSequence (RELAT_1.comp P' F') := ⟨hc_fn, k, hk, hc_dom⟩
          have hc_len : FINSEQ_1.len (RELAT_1.comp P' F') = k :=
            FINSEQ_1.th6 (FINSEQ_1.len_isNatural hc_fs) hk ((FINSEQ_1.def3 hc_fs).trans hc_dom)
          refine finSeq_eq_of_len_apply hG'fs hc_fs (hG'len.trans hc_len.symm) fun j hj => ?_
          rw [hG'len] at hj
          have hjN := ((FINSEQ_1.def1 _ j).mp hj).1
          have ⟨h1j, hjk⟩ := ((FINSEQ_1.def1 _ j).mp hj).2
          rw [FUNCT_1.th13 hP'_fn.2 hF'of.1.1.2 (hP'_dom.symm ▸ hj), hP'_app j hj]
          have hPyS : FUNCT_1.apply P (shift j) ∈ FINSEQ_1.Seg k :=
            hP'_rng_sub _ (hP'_app j hj ▸ (FUNCT_1.def3 hP'_fn.2).mpr ⟨j, hP'_dom.symm ▸ hj, rfl⟩)
          have hcut_eq : FINSEQ_1.len F -ᶜ FUNCT_3.one = k := nat_sub_eq_of_add (FINSEQ_1.len_isNatural hF.1) hk one_isNatural hlen
          have hF'_app : FUNCT_1.apply F' (FUNCT_1.apply P (shift j)) = FUNCT_1.apply F (FUNCT_1.apply P (shift j)) := by
            dsimp only [F']; rw [hcut_eq]; exact FUNCT_1.th49 hF.1.1.2 hPyS
          rw [hF'_app, ← FUNCT_1.th13 hP_fn.2 hF.1.1.2 (hP_dom.symm ▸ (hshift_in j hj).1), ← hcomp]
          dsimp only [shift]
          by_cases hle : j ≤ᵉ m1
          · rw [ite_eq_left hle]
            have hjG1 : j ∈ RELAT_1.dom G1 := (FINSEQ_3.th25 hG1fs hjN).mpr ⟨h1j, hG1len.symm ▸ hle⟩
            rw [(FINSEQ_1.def7 hG1fs hG2fs).2.1 j hjG1]
            exact FUNCT_1.th49 hG.1.1.2 ((FINSEQ_1.def1 _ j).mpr ⟨hjN, h1j, hle⟩)
          · rw [ite_eq_right hle]
            have hm1_lt : m1 <ᵉ j := by
              rcases nat_le_total hm1N hjN with h | h
              · exact ⟨h, fun he => hle (he ▸ nat_le_refl hm1N)⟩
              · exact absurd h hle
            let r := j -ᶜ m1
            have hrN := nat_sub_isNatural hjN hm1N hm1_lt.1
            have h1r : FUNCT_3.one ≤ᵉ r := one_le_of_ne_zero hrN fun h0 => by
              have hs' : r +ᶜ m1 = j := nat_sub_add_cancel hjN hm1N hm1_lt.1
              rw [h0, nat_zero_add hm1N] at hs'; exact hm1_lt.2 hs'
            have hrm2 : r ≤ᵉ m2 := by
              have h1 : r +ᶜ m1 ≤ᵉ m2 +ᶜ m1 := by
                rw [nat_sub_add_cancel hjN hm1N hm1_lt.1, XCMPLX_0.add_comm (nat_isComplex hm2N) (nat_isComplex hm1N), hm12]
                exact hjk
              exact (XREAL_1.th6 (nat_isReal hrN) (nat_isReal hm2N) (nat_isReal hm1N)).mpr h1
            have hrS : r ∈ FINSEQ_1.Seg m2 := (FINSEQ_1.def1 _ r).mpr ⟨hrN, h1r, hrm2⟩
            have hrD : r ∈ RELAT_1.dom G2 := hG2_dom.symm ▸ hrS
            have hj_eq : j = FINSEQ_1.len G1 +ᶜ r := by
              rw [hG1len, XCMPLX_0.add_comm (nat_isComplex hm1N) (nat_isComplex hrN), nat_sub_add_cancel hjN hm1N hm1_lt.1]
            have hdef7 := (FINSEQ_1.def7 hG1fs hG2fs).2.2 r hrD
            rw [← hj_eq] at hdef7
            rw [hdef7, hG2_app r hrS]
            congr 1
            have h3 : (m1 +ᶜ r) +ᶜ FUNCT_3.one = m +ᶜ r := by
              rw [← XCMPLX_1.th1 (nat_isComplex hm1N) (nat_isComplex hrN) (nat_isComplex one_isNatural),
                  XCMPLX_0.add_comm (nat_isComplex hrN) (nat_isComplex one_isNatural),
                  XCMPLX_1.th1 (nat_isComplex hm1N) (nat_isComplex one_isNatural) (nat_isComplex hrN),
                  nat_sub_add_cancel hmN one_isNatural h1m]
            rw [← h3, XCMPLX_0.add_comm (nat_isComplex hm1N) (nat_isComplex hrN), nat_sub_add_cancel hjN hm1N hm1_lt.1]
        have hF_fold : foldOp D g F = BINOP_1.apply2 g (foldOp D g F') d := by
          have heq' : F = FINSEQ_1.concat F' (FINSEQ_1.singletonSeq d) := by
            dsimp only [F', d]; rw [← hlen]; exact hFeq
          have h4 := th4 hD hg hF'of hd_mem (Or.inr (hF'len_k.symm ▸ h1k))
          rwa [← heq'] at h4
        rw [hF_fold, hfold_G, ih F' G' P' hF'of hG'of hF'len_k (Or.inr h1k) hP'_perm hG'_comp])
  exact hQ (FINSEQ_1.len F) (FINSEQ_1.len_isNatural hF.1) F G P hF hG rfl hcond hP hcomp

/-- FINSOP_1:8 (Th8) — For 1-1 sequences F, G with rng F = rng G, g "**" F = g "**" G. -/
theorem th8 {D g F G : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D)
    (hF : FINSEQ_1.isFinSequenceOf D F) (hG : FINSEQ_1.isFinSequenceOf D G)
    (hcond : SETWISEO.isHavingAUnity g D ∨ FUNCT_3.one ≤ᵉ FINSEQ_1.len F)
    (hassoc : BINOP_1.isAssociative g D) (hcomm : BINOP_1.isCommutative g D)
    (hF11 : FUNCT_1.isOneToOne F) (hG11 : FUNCT_1.isOneToOne G)
    (hrng : RELAT_1.rng F = RELAT_1.rng G) :
    foldOp D g F = foldOp D g G := by
  have hlen_eq : FINSEQ_1.len F = FINSEQ_1.len G := by
    rw [← (FINSEQ_4.th62 hF.1).mp hF11, hrng, (FINSEQ_4.th62 hG.1).mp hG11]
  have hdom_eq : RELAT_1.dom F = RELAT_1.dom G := (FINSEQ_3.th29 hF.1 hG.1).mp hlen_eq
  let P := RELAT_1.comp G (FUNCT_1.inv F)
  have hinv_fn : FUNCT_1.isFunction (FUNCT_1.inv F) := FUNCT_1.inv_isFunction hF.1.1 hF11
  have hinv_11 : FUNCT_1.isOneToOne (FUNCT_1.inv F) := FUNCT_1.th40 hF.1.1 hF11
  have hP_fn : FUNCT_1.isFunction P := FUNCT_1.comp_isFunction hG.1.1 hinv_fn
  have hP_11 : FUNCT_1.isOneToOne P := FUNCT_1.th24 hG.1.1.2 hinv_fn.2 hG11 hinv_11
  have hP_dom : RELAT_1.dom P = RELAT_1.dom F := by
    rw [RELAT_1.th27 (by rw [← (FUNCT_1.th33 hF11).1, hrng]), hdom_eq]
  have hP_rng : RELAT_1.rng P = RELAT_1.dom F := by
    rw [RELAT_1.th28 (by rw [← (FUNCT_1.th33 hF11).1, hrng]), ← (FUNCT_1.th33 hF11).2]
  have hP_rel : RELSET_1.isRelationOf P (RELAT_1.dom F) (RELAT_1.dom F) := fun z hz => by
    obtain ⟨a, b, rfl⟩ := hP_fn.1 z hz
    exact (ZFMISC_1.def2 _ _ _).mpr ⟨a, b, hP_dom ▸ (RELAT_1.dom_iff P a).mpr ⟨b, hz⟩,
      hP_rng ▸ (RELAT_1.rng_iff P b).mpr ⟨a, hz⟩, rfl⟩
  have hP_perm : FUNCT_2.isPermutation P (RELAT_1.dom F) := by
    refine ⟨⟨⟨hP_fn, hP_rel⟩, ⟨fun _ => hP_dom, fun h0 => ?_⟩⟩, hP_11, hP_rng⟩
    exact RELAT_1.th41 hP_fn.1 (Or.inl (hP_dom.trans h0))
  have hcomp : G = RELAT_1.comp P F := by
    have hc_fn : FUNCT_1.isFunction (RELAT_1.comp P F) := FUNCT_1.comp_isFunction hP_fn hF.1.1
    have hc_dom : RELAT_1.dom (RELAT_1.comp P F) = RELAT_1.dom G := by
      rw [RELAT_1.th27 (hP_rng ▸ fun _ h => h), hP_dom, hdom_eq]
    refine FUNCT_1.th2 hG.1.1 hc_fn hc_dom.symm fun k hk => ?_
    have hkP : k ∈ RELAT_1.dom P := hP_dom.symm ▸ hdom_eq ▸ hk
    rw [FUNCT_1.th13 hP_fn.2 hF.1.1.2 hkP, FUNCT_1.th13 hG.1.1.2 hinv_fn.2 hk]
    have hGk_rng : FUNCT_1.apply G k ∈ RELAT_1.rng F :=
      hrng.symm ▸ (FUNCT_1.def3 hG.1.1.2).mpr ⟨k, hk, rfl⟩
    exact (FUNCT_1.th35 hF.1.1 hF11 hGk_rng).1.symm
  exact th7 hD hg hF hG hcomm hassoc hcond hP_perm hcomp

/-- FINSOP_1:9 (Th9) — Pointwise product: F.k = g.(G.k, H.k) → g "**" F = g.(g "**" G, g "**" H). -/
theorem th9 {D g F G H : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D)
    (hF : FINSEQ_1.isFinSequenceOf D F) (hG : FINSEQ_1.isFinSequenceOf D G)
    (hH : FINSEQ_1.isFinSequenceOf D H)
    (hassoc : BINOP_1.isAssociative g D) (hcomm : BINOP_1.isCommutative g D)
    (hcond : SETWISEO.isHavingAUnity g D ∨ FUNCT_3.one ≤ᵉ FINSEQ_1.len F)
    (hlenG : FINSEQ_1.len F = FINSEQ_1.len G) (hlenH : FINSEQ_1.len F = FINSEQ_1.len H)
    (hpt : ∀ k, k ∈ RELAT_1.dom F → FUNCT_1.apply F k = BINOP_1.apply2 g (FUNCT_1.apply G k) (FUNCT_1.apply H k)) :
    foldOp D g F = BINOP_1.apply2 g (foldOp D g G) (foldOp D g H) := by
  let Q : TarskiSet.{u} → Prop := fun n =>
    ∀ F G H, FINSEQ_1.isFinSequenceOf D F → FINSEQ_1.isFinSequenceOf D G → FINSEQ_1.isFinSequenceOf D H →
      FINSEQ_1.len F = n → FINSEQ_1.len G = n → FINSEQ_1.len H = n →
      (SETWISEO.isHavingAUnity g D ∨ FUNCT_3.one ≤ᵉ n) →
      (∀ k, k ∈ RELAT_1.dom F → FUNCT_1.apply F k = BINOP_1.apply2 g (FUNCT_1.apply G k) (FUNCT_1.apply H k)) →
      foldOp D g F = BINOP_1.apply2 g (foldOp D g G) (foldOp D g H)
  have hQ : ∀ n, ORDINAL1.isNatural n → Q n := NAT_1.sch_NatInd Q
    (fun F G H hF hG hH hlF hlG hlH hcond' _ => by
      have hu : SETWISEO.isHavingAUnity g D :=
        hcond'.resolve_right fun h1 => ne_zero_of_one_le zero_isNatural h1 rfl
      rw [finSeqOf_empty hF hlF, finSeqOf_empty hG hlG, finSeqOf_empty hH hlH,
          th10 hD hg hu, binop_unity_left hD hg hu (unity_mem_total hD)])
    (fun k hk ih F G H hF hG hH hlF hlG hlH _ hpt' => by
      have hk1N := NAT_1.add_isNatural hk one_isNatural
      have h1k1 : FUNCT_3.one ≤ᵉ k +ᶜ FUNCT_3.one := by
        rw [XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex one_isNatural)]
        exact nat_le_add_right one_isNatural hk
      have ⟨hF'of, hF'len, hFeq⟩ := finSeq_split_last hF (hlF.symm ▸ h1k1)
      have ⟨hG'of, hG'len, hGeq⟩ := finSeq_split_last hG (hlG.symm ▸ h1k1)
      have ⟨hH'of, hH'len, hHeq⟩ := finSeq_split_last hH (hlH.symm ▸ h1k1)
      have hF'k : FINSEQ_1.len (FINSEQ_1.cut F (FINSEQ_1.len F -ᶜ FUNCT_3.one)) = k :=
        hF'len.trans (nat_sub_eq_of_add (FINSEQ_1.len_isNatural hF.1) hk one_isNatural hlF)
      have hG'k : FINSEQ_1.len (FINSEQ_1.cut G (FINSEQ_1.len G -ᶜ FUNCT_3.one)) = k :=
        hG'len.trans (nat_sub_eq_of_add (FINSEQ_1.len_isNatural hG.1) hk one_isNatural hlG)
      have hH'k : FINSEQ_1.len (FINSEQ_1.cut H (FINSEQ_1.len H -ᶜ FUNCT_3.one)) = k :=
        hH'len.trans (nat_sub_eq_of_add (FINSEQ_1.len_isNatural hH.1) hk one_isNatural hlH)
      have hFd : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom F := (FINSEQ_3.th25 hF.1 hk1N).mpr ⟨h1k1, hlF.symm ▸ nat_le_refl hk1N⟩
      have hGd : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom G := (FINSEQ_3.th25 hG.1 hk1N).mpr ⟨h1k1, hlG.symm ▸ nat_le_refl hk1N⟩
      have hHd : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom H := (FINSEQ_3.th25 hH.1 hk1N).mpr ⟨h1k1, hlH.symm ▸ nat_le_refl hk1N⟩
      have hdF : FUNCT_1.apply F (FINSEQ_1.len F) ∈ D := finSeq_apply_mem hF (hlF.symm ▸ hFd)
      have hdG : FUNCT_1.apply G (FINSEQ_1.len G) ∈ D := finSeq_apply_mem hG (hlG.symm ▸ hGd)
      have hdH : FUNCT_1.apply H (FINSEQ_1.len H) ∈ D := finSeq_apply_mem hH (hlH.symm ▸ hHd)
      have hlast_pt : FUNCT_1.apply F (FINSEQ_1.len F) = BINOP_1.apply2 g (FUNCT_1.apply G (FINSEQ_1.len G)) (FUNCT_1.apply H (FINSEQ_1.len H)) := by
        rw [hlF, hlG, hlH]; exact hpt' (k +ᶜ FUNCT_3.one) hFd
      by_cases hk0 : k = ∅
      · have hF'e := finSeqOf_empty hF'of (hF'k.trans hk0)
        have hG'e := finSeqOf_empty hG'of (hG'k.trans hk0)
        have hH'e := finSeqOf_empty hH'of (hH'k.trans hk0)
        rw [hFeq, hF'e, (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence _)).2,
            hGeq, hG'e, (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence _)).2,
            hHeq, hH'e, (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence _)).2,
            th11 hD hg hdF, th11 hD hg hdG, th11 hD hg hdH, hlast_pt]
      · have h1k : FUNCT_3.one ≤ᵉ k := one_le_of_ne_zero hk hk0
        have hpt_cut : ∀ j, j ∈ RELAT_1.dom (FINSEQ_1.cut F (FINSEQ_1.len F -ᶜ FUNCT_3.one)) →
            FUNCT_1.apply (FINSEQ_1.cut F (FINSEQ_1.len F -ᶜ FUNCT_3.one)) j =
              BINOP_1.apply2 g (FUNCT_1.apply (FINSEQ_1.cut G (FINSEQ_1.len G -ᶜ FUNCT_3.one)) j)
                               (FUNCT_1.apply (FINSEQ_1.cut H (FINSEQ_1.len H -ᶜ FUNCT_3.one)) j) := fun j hj => by
          have hjS : j ∈ FINSEQ_1.Seg k := by rw [← FINSEQ_1.def3 hF'of.1, hF'k] at hj; exact hj
          have hsubF : FINSEQ_1.len F -ᶜ FUNCT_3.one = k := nat_sub_eq_of_add (FINSEQ_1.len_isNatural hF.1) hk one_isNatural hlF
          have hsubG : FINSEQ_1.len G -ᶜ FUNCT_3.one = k := nat_sub_eq_of_add (FINSEQ_1.len_isNatural hG.1) hk one_isNatural hlG
          have hsubH : FINSEQ_1.len H -ᶜ FUNCT_3.one = k := nat_sub_eq_of_add (FINSEQ_1.len_isNatural hH.1) hk one_isNatural hlH
          rw [hsubF, hsubG, hsubH]; unfold FINSEQ_1.cut; rw [FUNCT_1.th49 hF.1.1.2 hjS, FUNCT_1.th49 hG.1.1.2 hjS, FUNCT_1.th49 hH.1.1.2 hjS]
          have hjF : j ∈ RELAT_1.dom F := by
            rw [← FINSEQ_1.def3 hF.1, hlF]
            exact (FINSEQ_1.th5 hk hk1N).mp (nat_le_add_right hk one_isNatural) j hjS
          exact hpt' j hjF
        have hih := ih _ _ _ hF'of hG'of hH'of hF'k hG'k hH'k (Or.inr h1k) hpt_cut
        rw [hFeq, hGeq, hHeq,
            th4 hD hg hF'of hdF (Or.inr (hF'k.symm ▸ h1k)),
            th4 hD hg hG'of hdG (Or.inr (hG'k.symm ▸ h1k)),
            th4 hD hg hH'of hdH (Or.inr (hH'k.symm ▸ h1k)),
            hih, hlast_pt]
        have ha1 := foldOp_mem hD hg hG'of (Or.inr (hG'k.symm ▸ h1k))
        have ha2 := foldOp_mem hD hg hH'of (Or.inr (hH'k.symm ▸ h1k))
        rw [binop_assoc_mem hassoc (binop_apply_mem hD hg ha1 ha2) hdG hdH,
            ← binop_assoc_mem hassoc ha1 ha2 hdG,
            binop_comm_mem hcomm ha2 hdG,
            binop_assoc_mem hassoc ha1 hdG ha2,
            ← binop_assoc_mem hassoc (binop_apply_mem hD hg ha1 hdG) ha2 hdH])
  exact hQ (FINSEQ_1.len F) (FINSEQ_1.len_isNatural hF.1) F G H hF hG hH rfl hlenG.symm hlenH.symm hcond hpt

/-! ## Short-sequence and constant-sequence folding corollaries (Th12–Th21) -/

/-- FINSOP_1:12 (Th12) — g "**" <*d1, d2*> = g.(d1, d2). -/
theorem th12 {D g d1 d2 : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D)
    (hd1 : d1 ∈ D) (hd2 : d2 ∈ D) :
    foldOp D g (FINSEQ_1.pairSeq d1 d2) = BINOP_1.apply2 g d1 d2 := by
  have hs1 := FINSEQ_1.singletonSeq_isFinSequence d1
  have hs1_of : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq d1) :=
    ⟨hs1, fun z hz => by rw [((FINSEQ_1.th39 hs1).mp rfl).2] at hz; exact ((TARSKI.def1 d1 z).mp hz) ▸ hd1⟩
  have h1s : FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.singletonSeq d1) :=
    ((FINSEQ_1.th39 hs1).mp rfl).1.symm ▸ nat_le_refl one_isNatural
  unfold FINSEQ_1.pairSeq
  rw [th4 hD hg hs1_of hd2 (Or.inr h1s), th11 hD hg hd1]

/-- FINSOP_1:13 (Th13) — g is commutative → g "**" <*d1, d2*> = g "**" <*d2, d1*>. -/
theorem th13 {D g d1 d2 : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D)
    (hd1 : d1 ∈ D) (hd2 : d2 ∈ D) (hcomm : BINOP_1.isCommutative g D) :
    foldOp D g (FINSEQ_1.pairSeq d1 d2) = foldOp D g (FINSEQ_1.pairSeq d2 d1) := by
  rw [th12 hD hg hd1 hd2, th12 hD hg hd2 hd1]
  exact binop_comm_mem hcomm hd1 hd2

/-- FINSOP_1:14 (Th14) — g "**" <*d1, d2, d3*> = g.(g.(d1, d2), d3). -/
theorem th14 {D g d1 d2 d3 : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D)
    (hd1 : d1 ∈ D) (hd2 : d2 ∈ D) (hd3 : d3 ∈ D) :
    foldOp D g (FINSEQ_1.tripleSeq d1 d2 d3) = BINOP_1.apply2 g (BINOP_1.apply2 g d1 d2) d3 := by
  have hp := FINSEQ_1.pairSeq_isFinSequence d1 d2
  have hp_of : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.pairSeq d1 d2) :=
    ⟨hp, fun z hz => by
      unfold FINSEQ_1.pairSeq at hz
      rw [FINSEQ_1.th31 (FINSEQ_1.singletonSeq_isFinSequence d1) (FINSEQ_1.singletonSeq_isFinSequence d2)] at hz
      rcases (XBOOLE_0.def3 _ _ z).mp hz with h1 | h2
      · rw [((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence d1)).mp rfl).2] at h1; exact ((TARSKI.def1 d1 z).mp h1) ▸ hd1
      · rw [((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence d2)).mp rfl).2] at h2; exact ((TARSKI.def1 d2 z).mp h2) ▸ hd2⟩
  have h1p : FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.pairSeq d1 d2) := by
    rw [((FINSEQ_1.th44 hp).mp rfl).1, num2_eq_add]; exact nat_le_add_right one_isNatural one_isNatural
  change foldOp D g (FINSEQ_1.concat (FINSEQ_1.pairSeq d1 d2) (FINSEQ_1.singletonSeq d3)) = _
  rw [th4 hD hg hp_of hd3 (Or.inr h1p), th12 hD hg hd1 hd2]

/-- FINSOP_1:15 (Th15) — g is commutative → g "**" <*d1, d2, d3*> = g "**" <*d2, d1, d3*>. -/
theorem th15 {D g d1 d2 d3 : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D)
    (hd1 : d1 ∈ D) (hd2 : d2 ∈ D) (hd3 : d3 ∈ D) (hcomm : BINOP_1.isCommutative g D) :
    foldOp D g (FINSEQ_1.tripleSeq d1 d2 d3) = foldOp D g (FINSEQ_1.tripleSeq d2 d1 d3) := by
  rw [th14 hD hg hd1 hd2 hd3, th14 hD hg hd2 hd1 hd3, binop_comm_mem hcomm hd1 hd2]

/-- FINSOP_1:16 (Th16) — g "**" (1 |-> d) = d. -/
theorem th16 {D g d : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D) (hd : d ∈ D) :
    foldOp D g (FINSEQ_2.constSeq FUNCT_3.one d) = d := by
  rw [FINSEQ_2.th59 d]; exact th11 hD hg hd

/-- FINSOP_1:17 (Th17) — g "**" (2 |-> d) = g.(d, d). -/
theorem th17 {D g d : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D) (hd : d ∈ D) :
    foldOp D g (FINSEQ_2.constSeq CARD_1.num2 d) = BINOP_1.apply2 g d d := by
  rw [FINSEQ_2.th61 d]; exact th12 hD hg hd hd

private theorem constSeq_isFinSequenceOf {D k d : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hd : d ∈ D) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_2.constSeq k d) :=
  ⟨FINSEQ_2.constSeq_isFinSequence hk d, fun y hy => by
    obtain ⟨w, hw, rfl⟩ := (FUNCT_1.def3 (FINSEQ_2.constSeq_isFinSequence hk d).1.2).mp hy
    have hwS : w ∈ FINSEQ_1.Seg k := by
      rw [← FINSEQ_2.constSeq_len hk d, FINSEQ_1.def3 (FINSEQ_2.constSeq_isFinSequence hk d)]; exact hw
    rw [FINSEQ_2.th57 hwS]; exact hd⟩

private theorem constSeq_add {k l d : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hl : ORDINAL1.isNatural l) :
    FINSEQ_2.constSeq (k +ᶜ l) d = FINSEQ_1.concat (FINSEQ_2.constSeq k d) (FINSEQ_2.constSeq l d) := by
  have h1 := FINSEQ_2.constSeq_isFinSequence (NAT_1.add_isNatural hk hl) d
  have h2 := FINSEQ_1.concat_isFinSequence (FINSEQ_2.constSeq_isFinSequence hk d) (FINSEQ_2.constSeq_isFinSequence hl d)
  have hlen : FINSEQ_1.len (FINSEQ_2.constSeq (k +ᶜ l) d) =
      FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_2.constSeq k d) (FINSEQ_2.constSeq l d)) := by
    rw [FINSEQ_2.constSeq_len (NAT_1.add_isNatural hk hl), FINSEQ_1.th22 (FINSEQ_2.constSeq_isFinSequence hk d) (FINSEQ_2.constSeq_isFinSequence hl d),
        FINSEQ_2.constSeq_len hk, FINSEQ_2.constSeq_len hl]
  refine finSeq_eq_of_len_apply h1 h2 hlen fun w hw => ?_
  rw [FINSEQ_2.constSeq_len (NAT_1.add_isNatural hk hl)] at hw
  rw [FINSEQ_2.th57 hw]
  have hwN := ((FINSEQ_1.def1 _ w).mp hw).1
  have ⟨h1w, hwkl⟩ := ((FINSEQ_1.def1 _ w).mp hw).2
  by_cases hwk : w ≤ᵉ k
  · have hwS : w ∈ FINSEQ_1.Seg k := (FINSEQ_1.def1 _ w).mpr ⟨hwN, h1w, hwk⟩
    have hwD : w ∈ RELAT_1.dom (FINSEQ_2.constSeq k d) := by
      rw [← FINSEQ_1.def3 (FINSEQ_2.constSeq_isFinSequence hk d), FINSEQ_2.constSeq_len hk]; exact hwS
    rw [(FINSEQ_1.def7 (FINSEQ_2.constSeq_isFinSequence hk d) (FINSEQ_2.constSeq_isFinSequence hl d)).2.1 w hwD, FINSEQ_2.th57 hwS]
  · have hkw : k <ᵉ w := by
      rcases nat_le_total hk hwN with h | h
      · exact ⟨h, fun he => hwk (he ▸ nat_le_refl hk)⟩
      · exact absurd h hwk
    let r := w -ᶜ k
    have hrN := nat_sub_isNatural hwN hk hkw.1
    have h1r : FUNCT_3.one ≤ᵉ r := one_le_of_ne_zero hrN fun h0 => by
      have hs' : r +ᶜ k = w := nat_sub_add_cancel hwN hk hkw.1
      rw [h0, nat_zero_add hk] at hs'; exact hkw.2 hs'
    have hrl : r ≤ᵉ l := by
      have h1 : r +ᶜ k ≤ᵉ l +ᶜ k := by
        rw [nat_sub_add_cancel hwN hk hkw.1, XCMPLX_0.add_comm (nat_isComplex hl) (nat_isComplex hk)]; exact hwkl
      exact (XREAL_1.th6 (nat_isReal hrN) (nat_isReal hl) (nat_isReal hk)).mpr h1
    have hrS : r ∈ FINSEQ_1.Seg l := (FINSEQ_1.def1 _ r).mpr ⟨hrN, h1r, hrl⟩
    have hrD : r ∈ RELAT_1.dom (FINSEQ_2.constSeq l d) := by
      rw [← FINSEQ_1.def3 (FINSEQ_2.constSeq_isFinSequence hl d), FINSEQ_2.constSeq_len hl]; exact hrS
    have hw_eq : w = FINSEQ_1.len (FINSEQ_2.constSeq k d) +ᶜ r := by
      rw [FINSEQ_2.constSeq_len hk, XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex hrN), nat_sub_add_cancel hwN hk hkw.1]
    have hdef7 := (FINSEQ_1.def7 (FINSEQ_2.constSeq_isFinSequence hk d) (FINSEQ_2.constSeq_isFinSequence hl d)).2.2 r hrD
    rw [← hw_eq] at hdef7
    rw [hdef7, FINSEQ_2.th57 hrS]

/-- FINSOP_1:18 (Th18) — g is associative → g "**" ((k + l) |-> d) = g.(g "**" (k |-> d), g "**" (l |-> d)). -/
theorem th18 {D g d k l : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D)
    (hd : d ∈ D) (hk : ORDINAL1.isNatural k) (hl : ORDINAL1.isNatural l)
    (hassoc : BINOP_1.isAssociative g D)
    (hcond : SETWISEO.isHavingAUnity g D ∨ (k ≠ ∅ ∧ l ≠ ∅)) :
    foldOp D g (FINSEQ_2.constSeq (k +ᶜ l) d) =
      BINOP_1.apply2 g (foldOp D g (FINSEQ_2.constSeq k d)) (foldOp D g (FINSEQ_2.constSeq l d)) := by
  rw [constSeq_add hk hl]
  refine th5 hD hg (constSeq_isFinSequenceOf hk hd) (constSeq_isFinSequenceOf hl hd) hassoc ?_
  exact hcond.imp_right fun ⟨hk0, hl0⟩ =>
    ⟨(FINSEQ_2.constSeq_len hk d).symm ▸ one_le_of_ne_zero hk hk0,
     (FINSEQ_2.constSeq_len hl d).symm ▸ one_le_of_ne_zero hl hl0⟩

/-- FINSOP_1:19 (Th19) — g is associative → g "**" ((k * l) |-> d) = g "**" (l |-> (g "**" (k |-> d))). -/
theorem th19 {D g d k l : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D)
    (hd : d ∈ D) (hk : ORDINAL1.isNatural k) (hl : ORDINAL1.isNatural l)
    (hassoc : BINOP_1.isAssociative g D)
    (hcond : SETWISEO.isHavingAUnity g D ∨ (k ≠ ∅ ∧ l ≠ ∅)) :
    foldOp D g (FINSEQ_2.constSeq (k *ᶜ l) d) =
      foldOp D g (FINSEQ_2.constSeq l (foldOp D g (FINSEQ_2.constSeq k d))) := by
  let Q : TarskiSet.{u} → Prop := fun l =>
    (SETWISEO.isHavingAUnity g D ∨ (k ≠ ∅ ∧ l ≠ ∅)) →
    foldOp D g (FINSEQ_2.constSeq (k *ᶜ l) d) =
      foldOp D g (FINSEQ_2.constSeq l (foldOp D g (FINSEQ_2.constSeq k d)))
  have hQ : ∀ l, ORDINAL1.isNatural l → Q l := NAT_1.sch_NatInd Q
    (fun hcond' => by
      have hu : SETWISEO.isHavingAUnity g D := hcond'.resolve_right fun h => h.2 rfl
      rw [nat_mul_zero hk, FINSEQ_2.th58 d, FINSEQ_2.th58 _])
    (fun l hl ih hcond' => by
      have hkd_mem : foldOp D g (FINSEQ_2.constSeq k d) ∈ D :=
        foldOp_mem hD hg (constSeq_isFinSequenceOf hk hd)
          (hcond'.imp_right fun ⟨hk0, _⟩ => (FINSEQ_2.constSeq_len hk d).symm ▸ one_le_of_ne_zero hk hk0)
      by_cases hl0 : l = ∅
      · subst hl0
        rw [nat_zero_add one_isNatural, nat_mul_one hk, th16 hD hg hkd_mem]
      · have hcond_l : SETWISEO.isHavingAUnity g D ∨ (k ≠ ∅ ∧ l ≠ ∅) :=
          hcond'.imp_right fun ⟨hk0, _⟩ => ⟨hk0, hl0⟩
        have hkl_N : ORDINAL1.isNatural (k *ᶜ l) := NAT_1.mul_isNatural hk hl
        have hkl_cond : SETWISEO.isHavingAUnity g D ∨ (k *ᶜ l ≠ ∅ ∧ k ≠ ∅) :=
          hcond_l.imp_right fun ⟨hk0, hl0'⟩ =>
            ⟨fun h0 => by
              rcases XCMPLX_1.th6 (nat_isComplex hk) (nat_isComplex hl) h0 with h1 | h2
              · exact hk0 h1
              · exact hl0' h2, hk0⟩
        rw [nat_mul_add_one hk hl, th18 hD hg hd hkl_N hk hassoc hkl_cond, ih hcond_l,
            FINSEQ_2.th60 hl (foldOp D g (FINSEQ_2.constSeq k d)),
            th4 hD hg (constSeq_isFinSequenceOf hl hkd_mem) hkd_mem
              (Or.inr ((FINSEQ_2.constSeq_len hl _).symm ▸ one_le_of_ne_zero hl hl0))])
  exact hQ l hl hcond

/-- FINSOP_1:20 (Th20) — len F = 1 → g "**" F = F.1. -/
theorem th20 {D g F : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D)
    (hF : FINSEQ_1.isFinSequenceOf D F) (hlen : FINSEQ_1.len F = FUNCT_3.one) :
    foldOp D g F = FUNCT_1.apply F FUNCT_3.one := by
  have h1d : FUNCT_3.one ∈ RELAT_1.dom F :=
    (FINSEQ_3.th25 hF.1 one_isNatural).mpr ⟨nat_le_refl one_isNatural, hlen.symm ▸ nat_le_refl one_isNatural⟩
  have hFeq : F = FINSEQ_1.singletonSeq (FUNCT_1.apply F FUNCT_3.one) :=
    (FINSEQ_1.th40 hF.1).mpr ⟨hlen, rfl⟩
  have h11 := th11 hD hg (finSeq_apply_mem hF h1d)
  rwa [← hFeq] at h11

/-- FINSOP_1:21 (Th21) — len F = 2 → g "**" F = g.(F.1, F.2). -/
theorem th21 {D g F : TarskiSet.{u}} (hD : D ≠ ∅) (hg : BINOP_1.isBinOp g D)
    (hF : FINSEQ_1.isFinSequenceOf D F) (hlen : FINSEQ_1.len F = CARD_1.num2) :
    foldOp D g F = BINOP_1.apply2 g (FUNCT_1.apply F FUNCT_3.one) (FUNCT_1.apply F CARD_1.num2) := by
  have h1le2 : FUNCT_3.one ≤ᵉ CARD_1.num2 := num2_eq_add.symm ▸ nat_le_add_right one_isNatural one_isNatural
  have h1d : FUNCT_3.one ∈ RELAT_1.dom F := (FINSEQ_3.th25 hF.1 one_isNatural).mpr ⟨nat_le_refl one_isNatural, hlen.symm ▸ h1le2⟩
  have h2d : CARD_1.num2 ∈ RELAT_1.dom F := (FINSEQ_3.th25 hF.1 num2_isNatural).mpr ⟨h1le2, hlen.symm ▸ nat_le_refl num2_isNatural⟩
  have hFeq : F = FINSEQ_1.pairSeq (FUNCT_1.apply F FUNCT_3.one) (FUNCT_1.apply F CARD_1.num2) :=
    (FINSEQ_1.th44 hF.1).mpr ⟨hlen, rfl, rfl⟩
  have h12 := th12 hD hg (finSeq_apply_mem hF h1d) (finSeq_apply_mem hF h2d)
  rwa [← hFeq] at h12

end FINSOP_1
