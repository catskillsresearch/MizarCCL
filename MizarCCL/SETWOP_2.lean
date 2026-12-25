module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ENUMSET1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_4
public import MizarCCL.FUNCOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.FINSET_1
public import MizarCCL.FINSUB_1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.CARD_1
public import MizarCCL.BINOP_1
public import MizarCCL.SETWISEO
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3
public import MizarCCL.FINSEQOP
public import MizarCCL.FINSOP_1

/-!
# SETWOP_2 — Semigroup operations on finite subsets

Translation of Mizar 7.13.01 / MML 4.181.1147 `vendor/mml/setwop_2.miz`
(by Czeslaw Bylinski, May 4, 1990) into Lean 4 using pure `TarskiSet`.

Contains:
- 1 definition (`padSeq` / `[#](p, d)`, `def1`) and 2 redefinitions
  (`finSeg_mem_Fin`, `def2`).
- All 41 numbered theorems (`th1`–`th41`, 0 canceled).
-/

@[expose] public section

namespace SETWOP_2

open TarskiSet
open scoped XBOOLE_0
local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Local helpers -/

private theorem eq_of_mem {X Y : TarskiSet.{u}} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  XBOOLE_0.def10.mpr ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

private theorem empty_union (A : TarskiSet.{u}) : (∅ : TarskiSet.{u}) ∪ A = A :=
  eq_of_mem fun x => by
    rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim (fun h0 => ((XBOOLE_0.empty_iff x).mp h0).elim) id, Or.inr⟩

private theorem union_empty (A : TarskiSet.{u}) : A ∪ (∅ : TarskiSet.{u}) = A :=
  eq_of_mem fun x => by
    rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim id (fun h0 => ((XBOOLE_0.empty_iff x).mp h0).elim), Or.inl⟩

private theorem el {A x : TarskiSet.{u}} (_hA : A ≠ ∅) (hx : x ∈ A) :
    SUBSET_1.isElement x A :=
  SUBSET_1.isElement_of hx

private theorem mem_of_el {A x : TarskiSet.{u}} (hA : A ≠ ∅) (hx : SUBSET_1.isElement x A) :
    x ∈ A :=
  ((SUBSET_1.def1 x A).mp hx).resolve_left (fun h => hA (eq_of_mem fun z => ⟨fun hz => (h.1 ⟨z, hz⟩).elim, fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩)) |>.2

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

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XREAL_0.isReal n :=
  XREAL_0.natural_isReal hn

private theorem nat_mem_REAL {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n ∈ NUMBERS.REAL :=
  (XREAL_0.def1 n).mp (nat_isReal hn)

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XCMPLX_0.isComplex n :=
  XREAL_0.real_isComplex (nat_isReal hn)

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XXREAL_0.isExtReal n :=
  XXREAL_0.real_isExtReal (nat_isReal hn)

private theorem nat_le_refl {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n ≤ᵉ n :=
  XXREAL_0.le_refl (nat_isExtReal hn)

private theorem nat_le_trans {a b c : TarskiSet.{u}} (ha : ORDINAL1.isNatural a)
    (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (nat_isExtReal ha) (nat_isExtReal hb) (nat_isExtReal hc) h1 h2

private theorem nat_le_antisymm {a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a)
    (hb : ORDINAL1.isNatural b) (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (nat_isExtReal ha) (nat_isExtReal hb) h1 h2

private theorem zero_le_nat {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    (∅ : TarskiSet.{u}) ≤ᵉ n :=
  NAT_1.th2 hn

private theorem nat_add_zero {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n +ᶜ (∅ : TarskiSet.{u}) = n := by
  have h := FINSEQ_1.th22 (FINSEQ_2.constSeq_isFinSequence hn (∅ : TarskiSet.{u})) FINSEQ_1.empty_isFinSequence
  rw [(FINSEQ_1.th34 (FINSEQ_2.constSeq_isFinSequence hn (∅ : TarskiSet.{u}))).1, FINSEQ_2.constSeq_len hn, FINSEQ_1.len_empty] at h
  exact h.symm

private theorem nat_zero_add {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    (∅ : TarskiSet.{u}) +ᶜ n = n := by
  rw [XCMPLX_0.add_comm (nat_isComplex zero_isNatural) (nat_isComplex hn), nat_add_zero hn]

private theorem nat_le_add_right {a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a)
    (hb : ORDINAL1.isNatural b) : a ≤ᵉ a +ᶜ b := by
  have h := XREAL_1.th7 (nat_isReal ha) (nat_isReal ha) (nat_isReal zero_isNatural)
    (nat_isReal hb) (nat_le_refl ha) (zero_le_nat hb)
  rwa [nat_add_zero ha] at h

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨zero_le_nat one_isNatural, fun h => by
    have hm : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 _ _).mpr rfl
    rw [← h] at hm; exact (XBOOLE_0.empty_iff _).mp hm⟩

private theorem one_le_of_ne_zero {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hne : n ≠ ∅) :
    FUNCT_3.one ≤ᵉ n := by
  exact Classical.byContradiction fun h => by
    have hlt : n <ᵉ FUNCT_3.one := by
      rcases XXREAL_0.le_connected (nat_isExtReal one_isNatural) (nat_isExtReal hn) with h1 | h1
      · exact absurd h1 h
      · exact ⟨h1, fun heq => h (by rw [heq]; exact nat_le_refl one_isNatural)⟩
    have hlt0 : n <ᵉ (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one := by rwa [nat_zero_add one_isNatural]
    exact hne (nat_le_antisymm hn zero_isNatural ((NAT_1.th13 hn zero_isNatural).mp hlt0) (zero_le_nat hn))

private theorem ne_zero_of_one_le {n : TarskiSet.{u}} (_hn : ORDINAL1.isNatural n)
    (h : FUNCT_3.one ≤ᵉ n) : n ≠ ∅ := fun h0 => by
  rw [h0] at h
  exact zero_lt_one.2 (nat_le_antisymm zero_isNatural one_isNatural (zero_le_nat one_isNatural) h)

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
  have hkR : k ∈ NUMBERS.REAL := nat_mem_REAL hk
  have h1R : (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.REAL := nat_mem_REAL one_isNatural
  have h0R : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := nat_mem_REAL zero_isNatural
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

private theorem nat_mul_add_one {k l : TarskiSet.{u}} (hk : ORDINAL1.isNatural k)
    (hl : ORDINAL1.isNatural l) : k *ᶜ (l +ᶜ FUNCT_3.one) = k *ᶜ l +ᶜ k := by
  rw [XCMPLX_1.th8 (nat_isComplex hk) (nat_isComplex hl) (nat_isComplex one_isNatural),
      nat_mul_one hk]

private theorem nat_mul_isNatural {k l : TarskiSet.{u}} (hk : ORDINAL1.isNatural k)
    (hl : ORDINAL1.isNatural l) : ORDINAL1.isNatural (k *ᶜ l) := by
  let P : TarskiSet.{u} → Prop := fun n => ORDINAL1.isNatural (k *ᶜ n)
  exact NAT_1.sch_NatInd P (by show P ∅; dsimp only [P]; rw [nat_mul_zero hk]; exact zero_isNatural)
    (fun n hn ih => by
      show P (n +ᶜ FUNCT_3.one); dsimp only [P]
      rw [nat_mul_add_one hk hn]; exact NAT_1.add_isNatural ih hk) l hl

private theorem isNat_iff_omega {n : TarskiSet.{u}} :
    ORDINAL1.isNatural n ↔ n ∈ ORDINAL1.omega :=
  ORDINAL1.def12 n

private theorem omega_ne_empty : (ORDINAL1.omega : TarskiSet.{u}) ≠ ∅ := fun h => by
  have hm : (∅ : TarskiSet.{u}) ∈ ORDINAL1.omega := isNat_iff_omega.mp zero_isNatural
  rw [h] at hm; exact (XBOOLE_0.empty_iff _).mp hm

private theorem fin_sub_finite {C B : TarskiSet.{u}} (hB : B ∈ FINSUB_1.Fin C) :
    B ⊆ C ∧ FINSET_1.isFinite B :=
  (FINSUB_1.def5 C B).mp hB

private theorem fin_mem_of_sub_finite {C B : TarskiSet.{u}} (hsub : B ⊆ C)
    (hfin : FINSET_1.isFinite B) : B ∈ FINSUB_1.Fin C :=
  (FINSUB_1.def5 C B).mpr ⟨hsub, hfin⟩

private theorem exists_mem_of_ne_empty {A : TarskiSet.{u}} (hne : A ≠ ∅) : ∃ x, x ∈ A :=
  Classical.byContradiction fun h => hne (eq_of_mem fun z =>
    ⟨fun hz => (h ⟨z, hz⟩).elim, fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩)

private theorem mem_image_iff {f A y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    y ∈ RELAT_1.image f A ↔ ∃ x, x ∈ RELAT_1.dom f ∧ x ∈ A ∧ y = FUNCT_1.apply f x := by
  constructor
  · intro hy
    obtain ⟨x, hxy, hxA⟩ := (RELAT_1.def13 f A y).mp hy
    have ⟨hxd, hyeq⟩ := (FUNCT_1.th1 hf.2).mp hxy
    exact ⟨x, hxd, hxA, hyeq⟩
  · rintro ⟨x, hxd, hxA, rfl⟩
    exact (RELAT_1.def13 f A _).mpr ⟨x, (FUNCT_1.th1 hf.2).mpr ⟨hxd, rfl⟩, hxA⟩

private theorem fin_sub_mem {C B1 B2 : TarskiSet.{u}} (hB2 : B2 ∈ FINSUB_1.Fin C)
    (hsub : B1 ⊆ B2) : B1 ∈ FINSUB_1.Fin C := by
  have ⟨h2C, h2fin⟩ := fin_sub_finite hB2
  exact fin_mem_of_sub_finite (XBOOLE_1.th1 hsub h2C) (FINSET_1.subset_isFinite hsub h2fin)

/-- Finite-subset induction on `Fin C` with `c ∉ B'` in the inductive step (Mizar `SETWISEO:sch 2`). -/
private theorem fin_ind {C : TarskiSet.{u}} (P : TarskiSet.{u} → Prop)
    (h0 : P (∅ : TarskiSet.{u}))
    (hstep : ∀ B c, B ∈ FINSUB_1.Fin C → c ∈ C → c ∉ B → P B → P (B ∪ TARSKI.singleton c)) :
    ∀ B, B ∈ FINSUB_1.Fin C → P B := fun B hB => by
  have ⟨hBC, hBfin⟩ := fin_sub_finite hB
  refine FINSET_1.sch_Finite P hBfin h0 (fun x B' hx hB'B ih => ?_)
  have hxC : x ∈ C := hBC x hx
  have hB'Fin : B' ∈ FINSUB_1.Fin C := fin_sub_mem hB hB'B
  by_cases hxm : x ∈ B'
  · have heq : B' ∪ TARSKI.singleton x = B' := by
      refine eq_of_mem fun z => ⟨fun hz => ?_, fun hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inl hz)⟩
      rcases (XBOOLE_0.def3 _ _ _).mp hz with h | h
      · exact h
      · rw [(TARSKI.def1 _ _).mp h]; exact hxm
    rwa [heq]
  · exact hstep B' x hB'Fin hxC hxm ih

private theorem setwiseFold_mem_any {F X Y B f : TarskiSet.{u}}
    (hX : X ≠ ∅) (hY : Y ≠ ∅) (hB : B ∈ FINSUB_1.Fin X)
    (hcond : B ≠ ∅ ∨ SETWISEO.isHavingAUnity F Y)
    (hF : BINOP_1.isBinOp F Y) (hf : FUNCT_2.isFunctionOf f X Y)
    (hcomm : BINOP_1.isCommutative F Y) (hassoc : BINOP_1.isAssociative F Y) :
    SETWISEO.setwiseFold F B f X Y hY hB ∈ Y := by
  by_cases hBe : B = ∅
  · subst hBe
    have hu : SETWISEO.isHavingAUnity F Y := hcond.resolve_left (fun h => h rfl)
    have h1 : SETWISEO.setwiseFold F (∅ : TarskiSet.{u}) f X Y hY hB = SETWISEO.unity F Y := by
      have hc : SETWISEO.setwiseFold F (∅ : TarskiSet.{u}) f X Y hY hB =
          SETWISEO.setwiseFold F (SETWISEO.emptyFin X) f X Y hY (SETWISEO.empty_mem_Fin X) := rfl
      exact hc.trans (SETWISEO.th31 hX hY hF hf hcomm hassoc hu)
    rw [h1]; exact mem_of_el hY (SETWISEO.unity_isElement hu)
  · exact SETWISEO.setwiseFold_mem hY hB hBe hF hf

private theorem setwiseFold_congr {F X Y B1 B2 f : TarskiSet.{u}}
    (hY : Y ≠ ∅) (h1 : B1 ∈ FINSUB_1.Fin X) (h2 : B2 ∈ FINSUB_1.Fin X) (heq : B1 = B2) :
    SETWISEO.setwiseFold F B1 f X Y hY h1 = SETWISEO.setwiseFold F B2 f X Y hY h2 := by
  subst heq; rfl

private theorem funOf_dom {f A B : TarskiSet.{u}} (hB : B ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A B) : RELAT_1.dom f = A :=
  hf.2.1 (fun h => absurd h hB)

private theorem funOf_apply_mem {f A B x : TarskiSet.{u}} (hB : B ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A B) (hx : x ∈ A) : FUNCT_1.apply f x ∈ B := by
  have hxd : x ∈ RELAT_1.dom f := (funOf_dom hB hf).symm ▸ hx
  have hp : TARSKI.pair x (FUNCT_1.apply f x) ∈ f := (FUNCT_1.th1 hf.1.1.2).mpr ⟨hxd, rfl⟩
  exact (ZFMISC_1.th87.mp (hf.1.2 _ hp)).2

private theorem binOp_apply2_mem {D g a b : TarskiSet.{u}} (hD : D ≠ ∅)
    (hg : BINOP_1.isBinOp g D) (ha : a ∈ D) (hb : b ∈ D) :
    BINOP_1.apply2 g a b ∈ D :=
  funOf_apply_mem hD hg ((ZFMISC_1.def2 D D _).mpr ⟨a, b, ha, hb, rfl⟩)

private theorem finSeq_apply_mem {D p k : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf D p)
    (hk : k ∈ RELAT_1.dom p) : FUNCT_1.apply p k ∈ D :=
  hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨k, hk, rfl⟩)

private theorem funOf_eq {A B f1 f2 : TarskiSet.{u}} (hB : B ≠ ∅)
    (h1 : FUNCT_2.isFunctionOf f1 A B) (h2 : FUNCT_2.isFunctionOf f2 A B)
    (hpt : ∀ x, x ∈ A → FUNCT_1.apply f1 x = FUNCT_1.apply f2 x) : f1 = f2 :=
  FUNCT_1.th2 h1.1.1 h2.1.1 ((funOf_dom hB h1).trans (funOf_dom hB h2).symm) (fun x hx => hpt x (funOf_dom hB h1 ▸ hx))

private theorem comp_isFunctionOf {A B C f g : TarskiSet.{u}} (hB : B ≠ ∅) (hC : C ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A B) (hg : FUNCT_2.isFunctionOf g B C) :
    FUNCT_2.isFunctionOf (RELAT_1.comp f g) A C := by
  have hfn := FUNCT_1.comp_isFunction hf.1.1 hg.1.1
  have hrng_sub : RELAT_1.rng f ⊆ RELAT_1.dom g := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp hy
    exact (funOf_dom hC hg).symm ▸ funOf_apply_mem hB hf (funOf_dom hB hf ▸ hx)
  have hdom : RELAT_1.dom (RELAT_1.comp f g) = A :=
    (RELAT_1.th27 hrng_sub).trans (funOf_dom hB hf)
  have hrel : RELSET_1.isRelationOf (RELAT_1.comp f g) A C := fun z hz => by
    obtain ⟨a, c, rfl⟩ := hfn.1 z hz
    have ha : a ∈ A := hdom ▸ (RELAT_1.dom_iff _ a).mpr ⟨c, hz⟩
    have hc_eq : c = FUNCT_1.apply (RELAT_1.comp f g) a := ((FUNCT_1.th1 hfn.2).mp hz).2
    have ha_f : a ∈ RELAT_1.dom f := (funOf_dom hB hf).symm ▸ ha
    have hc : c ∈ C := by
      rw [hc_eq, FUNCT_1.th13 hf.1.1.2 hg.1.1.2 ha_f]
      exact funOf_apply_mem hC hg (funOf_apply_mem hB hf ha)
    exact (ZFMISC_1.def2 A C _).mpr ⟨a, c, ha, hc, rfl⟩
  exact ⟨⟨hfn, hrel⟩, ⟨fun _ => hdom, fun h => absurd h hC⟩⟩

private theorem comp_apply {A B C f g x : TarskiSet.{u}} (hB : B ≠ ∅) (_hC : C ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A B) (hg : FUNCT_2.isFunctionOf g B C) (hx : x ∈ A) :
    FUNCT_1.apply (RELAT_1.comp f g) x = FUNCT_1.apply g (FUNCT_1.apply f x) := by
  exact FUNCT_1.th13 hf.1.1.2 hg.1.1.2 ((funOf_dom hB hf).symm ▸ hx)

private theorem applied_dom_eq {D G f1 f2 : TarskiSet.{u}} (hD : D ≠ ∅)
    (hG : BINOP_1.isBinOp G D) (h1 : FUNCT_1.isFunction f1) (h2 : FUNCT_1.isFunction f2)
    (hr1 : RELAT_1.rng f1 ⊆ D) (hr2 : RELAT_1.rng f2 ⊆ D) :
    RELAT_1.dom (FUNCOP_1.applied G f1 f2) = RELAT_1.dom f1 ∩ RELAT_1.dom f2 := by
  have hcx := FUNCT_3.complex_isFunction f1 f2
  have hdom_cx : RELAT_1.dom (FUNCT_3.complex f1 f2) = RELAT_1.dom f1 ∩ RELAT_1.dom f2 :=
    FUNCT_3.complex_dom f1 f2
  have hrng_cx : RELAT_1.rng (FUNCT_3.complex f1 f2) ⊆ RELAT_1.dom G := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hcx.2).mp hy
    have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp (hdom_cx ▸ hx)
    rw [FUNCT_3.def7 hx, funOf_dom hD hG]
    exact (ZFMISC_1.def2 D D _).mpr
      ⟨FUNCT_1.apply f1 x, FUNCT_1.apply f2 x,
       hr1 _ ((FUNCT_1.def3 h1.2).mpr ⟨x, hx1, rfl⟩),
       hr2 _ ((FUNCT_1.def3 h2.2).mpr ⟨x, hx2, rfl⟩), rfl⟩
  exact (RELAT_1.th27 hrng_cx).trans hdom_cx

private theorem applied_isFunctionOf {C D G f1 f2 : TarskiSet.{u}} (hD : D ≠ ∅)
    (hG : BINOP_1.isBinOp G D) (h1 : FUNCT_2.isFunctionOf f1 C D)
    (h2 : FUNCT_2.isFunctionOf f2 C D) :
    FUNCT_2.isFunctionOf (FUNCOP_1.applied G f1 f2) C D := by
  have hfn := FUNCOP_1.applied_isFunction hG.1.1 h1.1.1 h2.1.1
  have hr1 : RELAT_1.rng f1 ⊆ D := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 h1.1.1.2).mp hy
    exact funOf_apply_mem hD h1 (funOf_dom hD h1 ▸ hx)
  have hr2 : RELAT_1.rng f2 ⊆ D := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 h2.1.1.2).mp hy
    exact funOf_apply_mem hD h2 (funOf_dom hD h2 ▸ hx)
  have hdom : RELAT_1.dom (FUNCOP_1.applied G f1 f2) = C := by
    rw [applied_dom_eq hD hG h1.1.1 h2.1.1 hr1 hr2, funOf_dom hD h1, funOf_dom hD h2]
    exact eq_of_mem fun x => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  have hrel : RELSET_1.isRelationOf (FUNCOP_1.applied G f1 f2) C D := fun z hz => by
    obtain ⟨a, b, rfl⟩ := hfn.1 z hz
    have ha : a ∈ C := hdom ▸ (RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩
    have hb_eq : b = FUNCT_1.apply (FUNCOP_1.applied G f1 f2) a := ((FUNCT_1.th1 hfn.2).mp hz).2
    have hb : b ∈ D := by
      rw [hb_eq, FUNCOP_1.th22 hG.1.1 h1.1.1 h2.1.1 (hdom.symm ▸ ha)]
      exact binOp_apply2_mem hD hG (funOf_apply_mem hD h1 ha) (funOf_apply_mem hD h2 ha)
    exact (ZFMISC_1.def2 C D _).mpr ⟨a, b, ha, hb, rfl⟩
  exact ⟨⟨hfn, hrel⟩, ⟨fun _ => hdom, fun h => absurd h hD⟩⟩

private theorem applied_apply {C D G f1 f2 x : TarskiSet.{u}} (hD : D ≠ ∅)
    (hG : BINOP_1.isBinOp G D) (h1 : FUNCT_2.isFunctionOf f1 C D)
    (h2 : FUNCT_2.isFunctionOf f2 C D) (hx : x ∈ C) :
    FUNCT_1.apply (FUNCOP_1.applied G f1 f2) x =
      BINOP_1.apply2 G (FUNCT_1.apply f1 x) (FUNCT_1.apply f2 x) := by
  have haf := applied_isFunctionOf hD hG h1 h2
  exact FUNCOP_1.th22 hG.1.1 h1.1.1 h2.1.1 ((funOf_dom hD haf).symm ▸ hx)

private theorem appliedLeft_isFunctionOf {C D G d f : TarskiSet.{u}} (hD : D ≠ ∅)
    (hG : BINOP_1.isBinOp G D) (hd : d ∈ D) (hf : FUNCT_2.isFunctionOf f C D) :
    FUNCT_2.isFunctionOf (FUNCOP_1.appliedLeft G d f) C D := by
  rw [FUNCOP_1.th31, funOf_dom hD hf]
  exact applied_isFunctionOf hD hG (FUNCOP_1.th45 C D d hd) hf

private theorem appliedLeft_apply {C D G d f x : TarskiSet.{u}} (hD : D ≠ ∅)
    (hG : BINOP_1.isBinOp G D) (hd : d ∈ D) (hf : FUNCT_2.isFunctionOf f C D) (hx : x ∈ C) :
    FUNCT_1.apply (FUNCOP_1.appliedLeft G d f) x = BINOP_1.apply2 G d (FUNCT_1.apply f x) := by
  have haf := appliedLeft_isFunctionOf hD hG hd hf
  exact FUNCOP_1.th32 hG.1.1 hf.1.1 ((funOf_dom hD haf).symm ▸ hx)

private theorem appliedRight_isFunctionOf {C D G f d : TarskiSet.{u}} (hD : D ≠ ∅)
    (hG : BINOP_1.isBinOp G D) (hf : FUNCT_2.isFunctionOf f C D) (hd : d ∈ D) :
    FUNCT_2.isFunctionOf (FUNCOP_1.appliedRight G f d) C D := by
  rw [FUNCOP_1.th26, funOf_dom hD hf]
  exact applied_isFunctionOf hD hG hf (FUNCOP_1.th45 C D d hd)

private theorem appliedRight_apply {C D G f d x : TarskiSet.{u}} (hD : D ≠ ∅)
    (hG : BINOP_1.isBinOp G D) (hf : FUNCT_2.isFunctionOf f C D) (hd : d ∈ D) (hx : x ∈ C) :
    FUNCT_1.apply (FUNCOP_1.appliedRight G f d) x = BINOP_1.apply2 G (FUNCT_1.apply f x) d := by
  have haf := appliedRight_isFunctionOf hD hG hf hd
  exact FUNCOP_1.th27 hG.1.1 hf.1.1 ((funOf_dom hD haf).symm ▸ hx)

private theorem id_isFunctionOf (D : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (RELAT_1.id D) D D := by
  have hfn := FUNCT_1.id_isFunction D
  have hdom : RELAT_1.dom (RELAT_1.id D) = D := RELAT_1.th45.1
  have hrel : RELSET_1.isRelationOf (RELAT_1.id D) D D := fun z hz => by
    obtain ⟨a, b, rfl⟩ := hfn.1 z hz
    have ⟨ha, hab⟩ := (RELAT_1.def10 D a b).mp hz
    exact (ZFMISC_1.def2 D D _).mpr ⟨a, b, ha, hab ▸ ha, rfl⟩
  exact ⟨⟨hfn, hrel⟩, ⟨fun _ => hdom, fun h => eq_of_mem fun z => ⟨fun hz => by obtain ⟨a, _, rfl⟩ := hfn.1 z hz; have ha := ((RELAT_1.def10 D a _).mp hz).1; rw [h] at ha; exact ((XBOOLE_0.empty_iff _).mp ha).elim, fun hz => ((XBOOLE_0.empty_iff _).mp hz).elim⟩⟩⟩

private theorem finSeq_split_last {D p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf D p)
    (h1 : FUNCT_3.one ≤ᵉ FINSEQ_1.len p) :
    ∃ p' d, FINSEQ_1.isFinSequenceOf D p' ∧ d ∈ D ∧
      FINSEQ_1.len p = FINSEQ_1.len p' +ᶜ FUNCT_3.one ∧
      p = FINSEQ_1.concat p' (FINSEQ_1.singletonSeq d) := by
  have hlenN := FINSEQ_1.len_isNatural hp.1
  obtain ⟨k, hk, hlenk⟩ := NAT_1.th10 one_isNatural hlenN h1
  rw [XCMPLX_0.add_comm (nat_isComplex one_isNatural) (nat_isComplex hk)] at hlenk
  let p' := FINSEQ_1.cut p k
  let d := FUNCT_1.apply p (FINSEQ_1.len p)
  have hkle : k ≤ᵉ FINSEQ_1.len p := hlenk.symm ▸ nat_le_add_right hk one_isNatural
  have hp'fs : FINSEQ_1.isFinSequence p' := FINSEQ_1.cut_isFinSequence hp.1 hk
  have hp'len : FINSEQ_1.len p' = k := FINSEQ_1.th59 hp.1 hk hkle
  have hp'of : FINSEQ_1.isFinSequenceOf D p' :=
    ⟨hp'fs, XBOOLE_1.th1 RELAT_1.th70 hp.2⟩
  have hd : d ∈ D := finSeq_apply_mem hp
    ((FINSEQ_3.th25 hp.1 hlenN).mpr ⟨h1, nat_le_refl hlenN⟩)
  have hs := FINSEQ_1.singletonSeq_isFinSequence d
  have hcat := FINSEQ_1.concat_isFinSequence hp'fs hs
  have hcat_len : FINSEQ_1.len (FINSEQ_1.concat p' (FINSEQ_1.singletonSeq d)) = FINSEQ_1.len p := by
    rw [FINSEQ_1.th22 hp'fs hs, hp'len, ((FINSEQ_1.th39 hs).mp rfl).1, ← hlenk]
  have heq : p = FINSEQ_1.concat p' (FINSEQ_1.singletonSeq d) := by
    refine FINSEQ_1.th14 hp.1 hcat hcat_len.symm fun j hjN h1j hjlen => ?_
    by_cases hje : j = FINSEQ_1.len p
    · rw [hje, hlenk, ← hp'len, FINSEQ_1.th42 hp'fs d, hp'len, ← hlenk]
    · have hjlt : j <ᵉ k +ᶜ FUNCT_3.one := ⟨hlenk ▸ hjlen, hlenk ▸ hje⟩
      have hjk : j ≤ᵉ k := (NAT_1.th13 hjN hk).mp hjlt
      have hjS : j ∈ FINSEQ_1.Seg k := (FINSEQ_1.def1 k j).mpr ⟨hjN, h1j, hjk⟩
      have hjp' : j ∈ RELAT_1.dom p' := (FINSEQ_1.def3 hp'fs).symm ▸ (hp'len.symm ▸ hjS)
      rw [(FINSEQ_1.def7 hp'fs hs).2.1 j hjp']
      dsimp only [p']; unfold FINSEQ_1.cut
      rw [FUNCT_1.th49 hp.1.1.2 hjS]
  exact ⟨p', d, hp'of, hd, hp'len.symm ▸ hlenk, heq⟩

private theorem finSeqOf_empty {D p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf D p)
    (h0 : FINSEQ_1.len p = ∅) : p = ∅ := by
  have hd : RELAT_1.dom p = ∅ := by
    rw [← FINSEQ_1.def3 hp.1, h0]
    exact eq_of_mem fun z => ⟨fun hz => by have h := (FINSEQ_1.def1 _ z).mp hz; exact (ne_zero_of_one_le zero_isNatural (nat_le_trans one_isNatural h.1 zero_isNatural h.2.1 h.2.2) rfl).elim, fun hz => ((XBOOLE_0.empty_iff _).mp hz).elim⟩
  exact eq_of_mem fun z => ⟨fun hz => by
    obtain ⟨a, b, rfl⟩ := hp.1.1.1 z hz
    have ha : a ∈ RELAT_1.dom p := (RELAT_1.dom_iff p a).mpr ⟨b, hz⟩
    rw [hd] at ha; exact ((XBOOLE_0.empty_iff _).mp ha).elim,
    fun hz => ((XBOOLE_0.empty_iff _).mp hz).elim⟩

private theorem comp_finSeqOf {D E h p : TarskiSet.{u}} (hE : E ≠ ∅)
    (hh : FUNCT_2.isFunctionOf h D E) (hp : FINSEQ_1.isFinSequenceOf D p) :
    FINSEQ_1.isFinSequenceOf E (RELAT_1.comp p h) ∧
    FINSEQ_1.len (RELAT_1.comp p h) = FINSEQ_1.len p := by
  have hfn := FUNCT_1.comp_isFunction hp.1.1 hh.1.1
  have hrng_sub : RELAT_1.rng p ⊆ RELAT_1.dom h :=
    XBOOLE_1.th1 hp.2 (funOf_dom hE hh ▸ (fun _ h => h))
  have hdom : RELAT_1.dom (RELAT_1.comp p h) = RELAT_1.dom p := RELAT_1.th27 hrng_sub
  have hfs : FINSEQ_1.isFinSequence (RELAT_1.comp p h) :=
    ⟨hfn, FINSEQ_1.len p, FINSEQ_1.len_isNatural hp.1, hdom.trans (FINSEQ_1.def3 hp.1).symm⟩
  have hlen : FINSEQ_1.len (RELAT_1.comp p h) = FINSEQ_1.len p :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfs) (FINSEQ_1.len_isNatural hp.1)
      ((FINSEQ_1.def3 hfs).trans (hdom.trans (FINSEQ_1.def3 hp.1).symm))
  have hrng : RELAT_1.rng (RELAT_1.comp p h) ⊆ E := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hfn.2).mp hy
    rw [FUNCT_1.th13 hp.1.1.2 hh.1.1.2 (hdom ▸ hx)]
    exact funOf_apply_mem hE hh (finSeq_apply_mem hp (hdom ▸ hx))
  exact ⟨⟨hfs, hrng⟩, hlen⟩

private theorem comp_singleton {D E h d : TarskiSet.{u}} (hE : E ≠ ∅)
    (hh : FUNCT_2.isFunctionOf h D E) (hd : d ∈ D) :
    RELAT_1.comp (FINSEQ_1.singletonSeq d) h = FINSEQ_1.singletonSeq (FUNCT_1.apply h d) := by
  have hs : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq d) :=
    ⟨FINSEQ_1.singletonSeq_isFinSequence d, by
      rw [((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence d)).mp rfl).2]; exact fun x hx => (TARSKI.def1 _ _).mp hx ▸ hd⟩
  have ⟨hcf, hclen⟩ := comp_finSeqOf hE hh hs
  refine (FINSEQ_1.th40 hcf.1).mpr ⟨hclen.trans ((FINSEQ_1.th39 hs.1).mp rfl).1, ?_⟩

  have h1s : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq d) := by
    rw [← FINSEQ_1.def3 hs.1, ((FINSEQ_1.th39 hs.1).mp rfl).1, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
  rw [FUNCT_1.th13 hs.1.1.2 hh.1.1.2 h1s, ((FINSEQ_1.th40 hs.1).mp rfl).2]

private theorem comp_concat {D E h p q : TarskiSet.{u}} (hE : E ≠ ∅)
    (hh : FUNCT_2.isFunctionOf h D E)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D q) :
    RELAT_1.comp (FINSEQ_1.concat p q) h =
      FINSEQ_1.concat (RELAT_1.comp p h) (RELAT_1.comp q h) := by
  have hpq : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.concat p q) :=
    ⟨FINSEQ_1.concat_isFinSequence hp.1 hq.1, by
      rw [FINSEQ_1.th31 hp.1 hq.1]; exact XBOOLE_1.th8 hp.2 hq.2⟩
  have ⟨hL, hLlen⟩ := comp_finSeqOf hE hh hpq
  have ⟨hcp, hcp_len⟩ := comp_finSeqOf hE hh hp
  have ⟨hcq, hcq_len⟩ := comp_finSeqOf hE hh hq
  have hRfs := FINSEQ_1.concat_isFinSequence hcp.1 hcq.1
  have hlen_eq : FINSEQ_1.len (RELAT_1.comp (FINSEQ_1.concat p q) h) =
      FINSEQ_1.len (FINSEQ_1.concat (RELAT_1.comp p h) (RELAT_1.comp q h)) := by
    rw [hLlen, FINSEQ_1.th22 hp.1 hq.1, FINSEQ_1.th22 hcp.1 hcq.1, hcp_len, hcq_len]
  refine FINSEQ_1.th14 hL.1 hRfs hlen_eq fun j hjN h1j hjlen => ?_
  have hjpq : j ∈ RELAT_1.dom (FINSEQ_1.concat p q) :=
    (FINSEQ_3.th25 hpq.1 hjN).mpr ⟨h1j, hLlen ▸ hjlen⟩
  rw [FUNCT_1.th13 hpq.1.1.2 hh.1.1.2 hjpq]
  rcases FINSEQ_1.th25 hp.1 hq.1 hjN hjpq with hjp | ⟨k, _, hk, hjk⟩
  · have hjcp : j ∈ RELAT_1.dom (RELAT_1.comp p h) := by
      rw [← FINSEQ_1.def3 hcp.1, hcp_len, FINSEQ_1.def3 hp.1]; exact hjp
    rw [(FINSEQ_1.def7 hp.1 hq.1).2.1 j hjp, (FINSEQ_1.def7 hcp.1 hcq.1).2.1 j hjcp,
        FUNCT_1.th13 hp.1.1.2 hh.1.1.2 hjp]
  · have hkcq : k ∈ RELAT_1.dom (RELAT_1.comp q h) := by
      rw [← FINSEQ_1.def3 hcq.1, hcq_len, FINSEQ_1.def3 hq.1]; exact hk
    rw [hjk, (FINSEQ_1.def7 hp.1 hq.1).2.2 k hk, ← hcp_len,
        (FINSEQ_1.def7 hcp.1 hcq.1).2.2 k hkcq, FUNCT_1.th13 hq.1.1.2 hh.1.1.2 hk]

private theorem applied_finSeqOf {D G p q : TarskiSet.{u}} (hD : D ≠ ∅)
    (hG : BINOP_1.isBinOp G D) (hp : FINSEQ_1.isFinSequenceOf D p)
    (hq : FINSEQ_1.isFinSequenceOf D q) (hlen : FINSEQ_1.len p = FINSEQ_1.len q) :
    FINSEQ_1.isFinSequenceOf D (FUNCOP_1.applied G p q) ∧
    FINSEQ_1.len (FUNCOP_1.applied G p q) = FINSEQ_1.len p := by
  have hfn := FUNCOP_1.applied_isFunction hG.1.1 hp.1.1 hq.1.1
  have hdom_pq : RELAT_1.dom p = RELAT_1.dom q := by
    rw [← FINSEQ_1.def3 hp.1, ← FINSEQ_1.def3 hq.1, hlen]
  have hdom : RELAT_1.dom (FUNCOP_1.applied G p q) = RELAT_1.dom p := by
    rw [applied_dom_eq hD hG hp.1.1 hq.1.1 hp.2 hq.2, hdom_pq]
    exact eq_of_mem fun x => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  have hfs : FINSEQ_1.isFinSequence (FUNCOP_1.applied G p q) :=
    ⟨hfn, FINSEQ_1.len p, FINSEQ_1.len_isNatural hp.1, hdom.trans (FINSEQ_1.def3 hp.1).symm⟩
  have hlen' : FINSEQ_1.len (FUNCOP_1.applied G p q) = FINSEQ_1.len p :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfs) (FINSEQ_1.len_isNatural hp.1)
      ((FINSEQ_1.def3 hfs).trans (hdom.trans (FINSEQ_1.def3 hp.1).symm))
  have hrng : RELAT_1.rng (FUNCOP_1.applied G p q) ⊆ D := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hfn.2).mp hy
    rw [FUNCOP_1.th22 hG.1.1 hp.1.1 hq.1.1 hx]
    exact binOp_apply2_mem hD hG (finSeq_apply_mem hp (hdom ▸ hx)) (finSeq_apply_mem hq (hdom_pq ▸ hdom ▸ hx))
  exact ⟨⟨hfs, hrng⟩, hlen'⟩

private theorem applied_concat_singleton {D G p q a b : TarskiSet.{u}} (hD : D ≠ ∅)
    (hG : BINOP_1.isBinOp G D) (hp : FINSEQ_1.isFinSequenceOf D p)
    (hq : FINSEQ_1.isFinSequenceOf D q) (hlen : FINSEQ_1.len p = FINSEQ_1.len q)
    (ha : a ∈ D) (hb : b ∈ D) :
    FUNCOP_1.applied G (FINSEQ_1.concat p (FINSEQ_1.singletonSeq a))
                       (FINSEQ_1.concat q (FINSEQ_1.singletonSeq b)) =
      FINSEQ_1.concat (FUNCOP_1.applied G p q) (FINSEQ_1.singletonSeq (BINOP_1.apply2 G a b)) := by
  have hsa : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq a) :=
    ⟨FINSEQ_1.singletonSeq_isFinSequence a, by rw [((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence a)).mp rfl).2]; exact fun x hx => (TARSKI.def1 _ _).mp hx ▸ ha⟩
  have hsb : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq b) :=
    ⟨FINSEQ_1.singletonSeq_isFinSequence b, by rw [((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence b)).mp rfl).2]; exact fun x hx => (TARSKI.def1 _ _).mp hx ▸ hb⟩
  have hp1 : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.concat p (FINSEQ_1.singletonSeq a)) :=
    ⟨FINSEQ_1.concat_isFinSequence hp.1 hsa.1, by rw [FINSEQ_1.th31 hp.1 hsa.1]; exact XBOOLE_1.th8 hp.2 hsa.2⟩
  have hq1 : FINSEQ_1.isFinSequenceOf D (FINSEQ_1.concat q (FINSEQ_1.singletonSeq b)) :=
    ⟨FINSEQ_1.concat_isFinSequence hq.1 hsb.1, by rw [FINSEQ_1.th31 hq.1 hsb.1]; exact XBOOLE_1.th8 hq.2 hsb.2⟩
  have hlen1 : FINSEQ_1.len (FINSEQ_1.concat p (FINSEQ_1.singletonSeq a)) =
      FINSEQ_1.len (FINSEQ_1.concat q (FINSEQ_1.singletonSeq b)) := by
    rw [FINSEQ_1.th22 hp.1 hsa.1, FINSEQ_1.th22 hq.1 hsb.1, ((FINSEQ_1.th39 hsa.1).mp rfl).1, ((FINSEQ_1.th39 hsb.1).mp rfl).1, hlen]
  have ⟨hL, hLlen⟩ := applied_finSeqOf hD hG hp1 hq1 hlen1
  have ⟨hM, hMlen⟩ := applied_finSeqOf hD hG hp hq hlen
  have hsab := FINSEQ_1.singletonSeq_isFinSequence (BINOP_1.apply2 G a b)
  have hRfs := FINSEQ_1.concat_isFinSequence hM.1 hsab
  have hlen_eq : FINSEQ_1.len (FUNCOP_1.applied G (FINSEQ_1.concat p (FINSEQ_1.singletonSeq a))
      (FINSEQ_1.concat q (FINSEQ_1.singletonSeq b))) =
      FINSEQ_1.len (FINSEQ_1.concat (FUNCOP_1.applied G p q) (FINSEQ_1.singletonSeq (BINOP_1.apply2 G a b))) := by
    rw [hLlen, FINSEQ_1.th22 hp.1 hsa.1, FINSEQ_1.th22 hM.1 hsab, hMlen, ((FINSEQ_1.th39 hsa.1).mp rfl).1, ((FINSEQ_1.th39 hsab).mp rfl).1]
  refine FINSEQ_1.th14 hL.1 hRfs hlen_eq fun j hjN h1j hjlen => ?_
  have hj : j ∈ RELAT_1.dom (FUNCOP_1.applied G (FINSEQ_1.concat p (FINSEQ_1.singletonSeq a))
      (FINSEQ_1.concat q (FINSEQ_1.singletonSeq b))) := (FINSEQ_3.th25 hL.1 hjN).mpr ⟨h1j, hjlen⟩
  rw [FUNCOP_1.th22 hG.1.1 hp1.1.1 hq1.1.1 hj]
  have hjle : j ≤ᵉ FINSEQ_1.len p +ᶜ FUNCT_3.one := by
    rw [← ((FINSEQ_1.th39 hsa.1).mp rfl).1, ← FINSEQ_1.th22 hp.1 hsa.1, ← hLlen]; exact hjlen
  by_cases hje : j = FINSEQ_1.len p +ᶜ FUNCT_3.one
  · rw [hje, FINSEQ_1.th42 hp.1 a, hlen, FINSEQ_1.th42 hq.1 b, ← hlen, ← hMlen, FINSEQ_1.th42 hM.1]
  · have hjp_le : j ≤ᵉ FINSEQ_1.len p := (NAT_1.th13 hjN (FINSEQ_1.len_isNatural hp.1)).mp ⟨hjle, hje⟩
    have hjp : j ∈ RELAT_1.dom p := (FINSEQ_3.th25 hp.1 hjN).mpr ⟨h1j, hjp_le⟩
    have hjq : j ∈ RELAT_1.dom q := (FINSEQ_3.th25 hq.1 hjN).mpr ⟨h1j, hlen ▸ hjp_le⟩
    have hjM : j ∈ RELAT_1.dom (FUNCOP_1.applied G p q) := by
      rw [← FINSEQ_1.def3 hM.1, hMlen, FINSEQ_1.def3 hp.1]; exact hjp
    rw [(FINSEQ_1.def7 hp.1 hsa.1).2.1 j hjp, (FINSEQ_1.def7 hq.1 hsb.1).2.1 j hjq,
        (FINSEQ_1.def7 hM.1 hsab).2.1 j hjM, FUNCOP_1.th22 hG.1.1 hp.1.1 hq.1.1 hjM]

/-! ## Theorems 1–19: Semigroup operations on finite subsets -/

/-- `SETWOP_2:2` (`Th2`) — `F $$ (B ∪ {c}, f) = F.(F $$ (B, f), f.c)` for `c ∉ B`. -/
theorem th2 {C D F B f c : TarskiSet.{u}} (hC : C ≠ ∅) (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hf : FUNCT_2.isFunctionOf f C D)
    (hB : B ∈ FINSUB_1.Fin C) (hc : c ∈ C)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hcond : B ≠ ∅ ∨ SETWISEO.isHavingAUnity F D) (hnot : c ∉ B) :
    SETWISEO.setwiseFold F (B ∪ TARSKI.singleton c) f C D hD (SETWISEO.union_mem_Fin hB (SETWISEO.singleton_mem_Fin_aux hc)) =
      BINOP_1.apply2 F (SETWISEO.setwiseFold F B f C D hD hB) (FUNCT_1.apply f c) := by
  by_cases hBe : B = ∅
  · subst hBe
    have hu : SETWISEO.isHavingAUnity F D := hcond.resolve_left (fun h => h rfl)
    have hU : (∅ : TarskiSet.{u}) ∪ TARSKI.singleton c = TARSKI.singleton c := empty_union _
    have hL : SETWISEO.setwiseFold F ((∅ : TarskiSet.{u}) ∪ TARSKI.singleton c) f C D hD
        (SETWISEO.union_mem_Fin hB (SETWISEO.singleton_mem_Fin_aux hc)) = FUNCT_1.apply f c :=
      (setwiseFold_congr hD (SETWISEO.union_mem_Fin hB (SETWISEO.singleton_mem_Fin_aux hc)) (SETWISEO.singleton_mem_Fin_aux hc) hU).trans
        (SETWISEO.th17 hC hD hc hF hf hcomm hassoc)
    have hR : SETWISEO.setwiseFold F (∅ : TarskiSet.{u}) f C D hD hB = SETWISEO.unity F D :=
      (setwiseFold_congr hD hB (SETWISEO.empty_mem_Fin C) rfl).trans
        (SETWISEO.th31 hC hD hF hf hcomm hassoc hu)
    rw [hL, hR]
    exact ((SETWISEO.unity_spec hu).1 _ (el hD (funOf_apply_mem hD hf hc))).symm
  · have hBc_ne : B ∪ TARSKI.singleton c ≠ ∅ := fun h0 => by
      have hm : c ∈ B ∪ TARSKI.singleton c := (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
      rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm
    have hB_mem : SETWISEO.setwiseFold F B f C D hD hB ∈ D :=
      SETWISEO.setwiseFold_mem hD hB hBe hF hf
    have hBc_mem : SETWISEO.setwiseFold F (B ∪ TARSKI.singleton c) f C D hD (SETWISEO.union_mem_Fin hB (SETWISEO.singleton_mem_Fin_aux hc)) ∈ D :=
      SETWISEO.setwiseFold_mem hD (SETWISEO.union_mem_Fin hB (SETWISEO.singleton_mem_Fin_aux hc)) hBc_ne hF hf
    obtain ⟨g9, hg9⟩ := (SETWISEO.def3 hC hD hB_mem hB (Or.inl hBe) hF hf hcomm hassoc).mp rfl
    obtain ⟨g, hg⟩ := (SETWISEO.def3 hC hD hBc_mem (SETWISEO.union_mem_Fin hB (SETWISEO.singleton_mem_Fin_aux hc)) (Or.inl hBc_ne) hF hf hcomm hassoc).mp rfl
    have hagree : ∀ B', B' ∈ FINSUB_1.Fin C → B' ≠ ∅ → B' ⊆ B →
        FUNCT_1.apply g B' = FUNCT_1.apply g9 B' := by
      refine fin_ind (fun B' => B' ≠ ∅ → B' ⊆ B → FUNCT_1.apply g B' = FUNCT_1.apply g9 B')
        (fun hne _ => absurd rfl hne) (fun B' b hB' hbC hnotb ih _ hsub => ?_)
      have hbB : b ∈ B := hsub b ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))
      by_cases hB'e : B' = ∅
      · subst hB'e
        rw [empty_union, hg.2.2.2.1 b hbC, hg9.2.2.2.1 b hbC]
      · have hB'B : B' ⊆ B := XBOOLE_1.th1 (XBOOLE_1.th7) hsub
        have hB'Bc : B' ⊆ B ∪ TARSKI.singleton c := XBOOLE_1.th1 hB'B (XBOOLE_1.th7)
        have hb_diff1 : b ∈ B \ B' := (XBOOLE_0.def5 _ _ _).mpr ⟨hbB, hnotb⟩
        have hb_diff2 : b ∈ (B ∪ TARSKI.singleton c) \ B' :=
          (XBOOLE_0.def5 _ _ _).mpr ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inl hbB), hnotb⟩
        rw [hg.2.2.2.2 B' hB' hB'Bc hB'e b hbC hb_diff2,
            ih hB'e hB'B,
            ← hg9.2.2.2.2 B' hB' hB'B hB'e b hbC hb_diff1]
    have hc_diff : c ∈ (B ∪ TARSKI.singleton c) \ B :=
      (XBOOLE_0.def5 _ _ _).mpr
        ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)), hnot⟩
    rw [hg.2.1, hg.2.2.2.2 B hB (XBOOLE_1.th7) hBe c hc hc_diff,
        hagree B hB hBe ((fun _ h => h)), ← hg9.2.1]

/-- `SETWOP_2:1` (`Th1`) — `F $$ ({c1, c2}, f) = F.(f.c1, f.c2)` for `c1 ≠ c2`. -/
theorem th1 {C D F f c1 c2 : TarskiSet.{u}} (hC : C ≠ ∅) (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hf : FUNCT_2.isFunctionOf f C D)
    (hc1 : c1 ∈ C) (hc2 : c2 ∈ C)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hne : c1 ≠ c2) :
    SETWISEO.setwiseFold F (TARSKI.upair c1 c2) f C D hD (SETWISEO.upair_mem_Fin_aux hc1 hc2) =
      BINOP_1.apply2 F (FUNCT_1.apply f c1) (FUNCT_1.apply f c2) := by
  have heq : TARSKI.upair c1 c2 = TARSKI.singleton c1 ∪ TARSKI.singleton c2 :=
    ENUMSET1.th1
  have h1ne : TARSKI.singleton c1 ≠ ∅ := fun h0 => by
    have hm : c1 ∈ TARSKI.singleton c1 := (TARSKI.def1 _ _).mpr rfl
    rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm
  have hnot : c2 ∉ TARSKI.singleton c1 := fun hm => hne ((TARSKI.def1 _ _).mp hm).symm
  rw [setwiseFold_congr hD (SETWISEO.upair_mem_Fin_aux hc1 hc2)
        (SETWISEO.union_mem_Fin (SETWISEO.singleton_mem_Fin_aux hc1) (SETWISEO.singleton_mem_Fin_aux hc2)) heq,
      th2 hC hD hF hf (SETWISEO.singleton_mem_Fin_aux hc1) hc2 hcomm hassoc (Or.inl h1ne) hnot,
      SETWISEO.th17 hC hD hc1 hF hf hcomm hassoc]

/-- `SETWOP_2:3` — `F $$ ({c1, c2, c3}, f) = F.(F.(f.c1, f.c2), f.c3)` for distinct `c1, c2, c3`. -/
theorem th3 {C D F f c1 c2 c3 : TarskiSet.{u}} (hC : C ≠ ∅) (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hf : FUNCT_2.isFunctionOf f C D)
    (hc1 : c1 ∈ C) (hc2 : c2 ∈ C) (hc3 : c3 ∈ C)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3) :
    SETWISEO.setwiseFold F (ENUMSET1.enumset3 c1 c2 c3) f C D hD (SETWISEO.enumset3_mem_Fin_aux hc1 hc2 hc3) =
      BINOP_1.apply2 F (BINOP_1.apply2 F (FUNCT_1.apply f c1) (FUNCT_1.apply f c2)) (FUNCT_1.apply f c3) := by
  have heq : ENUMSET1.enumset3 c1 c2 c3 = TARSKI.upair c1 c2 ∪ TARSKI.singleton c3 :=
    ENUMSET1.th3
  have h12ne : TARSKI.upair c1 c2 ≠ ∅ := fun h0 => by
    have hm : c1 ∈ TARSKI.upair c1 c2 := (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
    rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm
  have hnot : c3 ∉ TARSKI.upair c1 c2 := fun hm => by
    rcases (TARSKI.def2 _ _ _).mp hm with h | h
    · exact h13 h.symm
    · exact h23 h.symm
  rw [setwiseFold_congr hD (SETWISEO.enumset3_mem_Fin_aux hc1 hc2 hc3)
        (SETWISEO.union_mem_Fin (SETWISEO.upair_mem_Fin_aux hc1 hc2) (SETWISEO.singleton_mem_Fin_aux hc3)) heq,
      th2 hC hD hF hf (SETWISEO.upair_mem_Fin_aux hc1 hc2) hc3 hcomm hassoc (Or.inl h12ne) hnot,
      th1 hC hD hF hf hc1 hc2 hcomm hassoc h12]

/-- `SETWOP_2:4` — `F $$ (B1 ∪ B2, f) = F.(F $$ (B1, f), F $$ (B2, f))` for disjoint `B1, B2`. -/
theorem th4 {C D F B1 B2 f : TarskiSet.{u}} (hC : C ≠ ∅) (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hf : FUNCT_2.isFunctionOf f C D)
    (hB1 : B1 ∈ FINSUB_1.Fin C) (hB2 : B2 ∈ FINSUB_1.Fin C)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hcond : (B1 ≠ ∅ ∧ B2 ≠ ∅) ∨ SETWISEO.isHavingAUnity F D)
    (hdisj : XBOOLE_0.misses B1 B2) :
    SETWISEO.setwiseFold F (B1 ∪ B2) f C D hD (SETWISEO.union_mem_Fin hB1 hB2) =
      BINOP_1.apply2 F (SETWISEO.setwiseFold F B1 f C D hD hB1)
                       (SETWISEO.setwiseFold F B2 f C D hD hB2) := by
  by_cases h1e : B1 = ∅
  · subst h1e
    have hu : SETWISEO.isHavingAUnity F D := hcond.resolve_left (fun h => h.1 rfl)
    have hL : SETWISEO.setwiseFold F (∅ ∪ B2) f C D hD (SETWISEO.union_mem_Fin hB1 hB2) =
        SETWISEO.setwiseFold F B2 f C D hD hB2 :=
      setwiseFold_congr hD (SETWISEO.union_mem_Fin hB1 hB2) hB2 (empty_union B2)
    have hR : SETWISEO.setwiseFold F (∅ : TarskiSet.{u}) f C D hD hB1 = SETWISEO.unity F D :=
      (setwiseFold_congr hD hB1 (SETWISEO.empty_mem_Fin C) rfl).trans
        (SETWISEO.th31 hC hD hF hf hcomm hassoc hu)
    rw [hL, hR]
    have hm2 := setwiseFold_mem_any hC hD hB2 (Or.inr hu) hF hf hcomm hassoc
    exact ((SETWISEO.unity_spec hu).1 _ (el hD hm2)).symm
  · by_cases h2e : B2 = ∅
    · subst h2e
      have hu : SETWISEO.isHavingAUnity F D := hcond.resolve_left (fun h => h.2 rfl)
      have hL : SETWISEO.setwiseFold F (B1 ∪ ∅) f C D hD (SETWISEO.union_mem_Fin hB1 hB2) =
          SETWISEO.setwiseFold F B1 f C D hD hB1 :=
        setwiseFold_congr hD (SETWISEO.union_mem_Fin hB1 hB2) hB1 (union_empty B1)
      have hR : SETWISEO.setwiseFold F (∅ : TarskiSet.{u}) f C D hD hB2 = SETWISEO.unity F D :=
        (setwiseFold_congr hD hB2 (SETWISEO.empty_mem_Fin C) rfl).trans
          (SETWISEO.th31 hC hD hF hf hcomm hassoc hu)
      rw [hL, hR]
      have hm1 := setwiseFold_mem_any hC hD hB1 (Or.inr hu) hF hf hcomm hassoc
      exact ((SETWISEO.unity_spec hu).2 _ (el hD hm1)).symm
    · have hind : ∀ B, B ∈ FINSUB_1.Fin C → ∀ (hB : B ∈ FINSUB_1.Fin C), B ≠ ∅ → XBOOLE_0.misses B1 B →
          SETWISEO.setwiseFold F (B1 ∪ B) f C D hD (SETWISEO.union_mem_Fin hB1 hB) =
            BINOP_1.apply2 F (SETWISEO.setwiseFold F B1 f C D hD hB1)
                             (SETWISEO.setwiseFold F B f C D hD hB) := by
        refine fin_ind (fun B => ∀ (hB : B ∈ FINSUB_1.Fin C), B ≠ ∅ → XBOOLE_0.misses B1 B →
            SETWISEO.setwiseFold F (B1 ∪ B) f C D hD (SETWISEO.union_mem_Fin hB1 hB) =
              BINOP_1.apply2 F (SETWISEO.setwiseFold F B1 f C D hD hB1)
                               (SETWISEO.setwiseFold F B f C D hD hB))
          (fun _ hne _ => absurd rfl hne) (fun B b hB hbC hnotb ih hBb _ hmiss => ?_)
        have hbnot1 : b ∉ B1 := fun hb1 => by
          have hm : b ∈ B1 ∩ (B ∪ TARSKI.singleton b) :=
            (XBOOLE_0.def4 _ _ _).mpr ⟨hb1, (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))⟩
          rw [hmiss] at hm; exact (XBOOLE_0.empty_iff _).mp hm
        by_cases hBe : B = ∅
        · subst hBe
          have heq1 : B1 ∪ (∅ ∪ TARSKI.singleton b) = B1 ∪ TARSKI.singleton b := by rw [empty_union]
          have heq2 : (∅ : TarskiSet.{u}) ∪ TARSKI.singleton b = TARSKI.singleton b := empty_union _
          rw [setwiseFold_congr hD (SETWISEO.union_mem_Fin hB1 hBb) (SETWISEO.union_mem_Fin hB1 (SETWISEO.singleton_mem_Fin_aux hbC)) heq1,
              setwiseFold_congr hD hBb (SETWISEO.singleton_mem_Fin_aux hbC) heq2,
              th2 hC hD hF hf hB1 hbC hcomm hassoc (Or.inl h1e) hbnot1,
              SETWISEO.th17 hC hD hbC hF hf hcomm hassoc]
        · have hmissB : XBOOLE_0.misses B1 B := by
            exact eq_of_mem fun z => ⟨fun hz => by
            have ⟨hz1, hzB⟩ := (XBOOLE_0.def4 _ _ _).mp hz
            have hm : z ∈ B1 ∩ (B ∪ TARSKI.singleton b) :=
              (XBOOLE_0.def4 _ _ _).mpr ⟨hz1, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hzB)⟩
            rw [hmiss] at hm; exact ((XBOOLE_0.empty_iff _).mp hm).elim,
            fun hz => ((XBOOLE_0.empty_iff _).mp hz).elim⟩

          have hbnotU : b ∉ B1 ∪ B := fun hm => by
            rcases (XBOOLE_0.def3 _ _ _).mp hm with h | h
            · exact hbnot1 h
            · exact hnotb h
          have h1Bne : B1 ∪ B ≠ ∅ := fun h0 => by
            obtain ⟨x, hx⟩ := exists_mem_of_ne_empty h1e
            have hm : x ∈ B1 ∪ B := (XBOOLE_0.def3 _ _ _).mpr (Or.inl hx)
            rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm
          have hassocU : B1 ∪ (B ∪ TARSKI.singleton b) = (B1 ∪ B) ∪ TARSKI.singleton b :=
            (XBOOLE_1.th4).symm
          rw [setwiseFold_congr hD (SETWISEO.union_mem_Fin hB1 hBb) (SETWISEO.union_mem_Fin (SETWISEO.union_mem_Fin hB1 hB) (SETWISEO.singleton_mem_Fin_aux hbC)) hassocU,
              th2 hC hD hF hf (SETWISEO.union_mem_Fin hB1 hB) hbC hcomm hassoc (Or.inl h1Bne) hbnotU,
              ih hB hBe hmissB,
              setwiseFold_congr hD hBb (SETWISEO.union_mem_Fin hB (SETWISEO.singleton_mem_Fin_aux hbC)) rfl,
              th2 hC hD hF hf hB hbC hcomm hassoc (Or.inl hBe) hnotb]
          exact (hassoc _ _ _
            (el hD (SETWISEO.setwiseFold_mem hD hB1 h1e hF hf))
            (el hD (SETWISEO.setwiseFold_mem hD hB hBe hF hf))
            (el hD (funOf_apply_mem hD hf hbC))).symm
      exact hind B2 hB2 hB2 h2e hdisj

/-- `SETWOP_2:5` (`Th5`) — Bijective reindexing invariance of `setwiseFold`. -/
theorem th5 {C C9 D F A B f g : TarskiSet.{u}} (hC : C ≠ ∅) (hC9 : C9 ≠ ∅) (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hf : FUNCT_2.isFunctionOf f C D)
    (hg : FUNCT_2.isFunctionOf g C9 D)
    (hA : A ∈ FINSUB_1.Fin C9) (hB : B ∈ FINSUB_1.Fin C)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hcond : A ≠ ∅ ∨ SETWISEO.isHavingAUnity F D)
    (hbij : ∃ s, FUNCT_1.isFunction s ∧ RELAT_1.dom s = A ∧ RELAT_1.rng s = B ∧
      FUNCT_1.isOneToOne s ∧ RELAT_1.restrict g A = RELAT_1.comp s f) :
    SETWISEO.setwiseFold F A g C9 D hD hA = SETWISEO.setwiseFold F B f C D hD hB := by
  obtain ⟨s, hs_fn, hs_dom, hs_rng, hs_11, hgf⟩ := hbij
  have him_empty : RELAT_1.image s (∅ : TarskiSet.{u}) = ∅ :=
    eq_of_mem fun y => ⟨fun hy => by
      obtain ⟨_, _, hx, _⟩ := (mem_image_iff hs_fn).mp hy
      exact ((XBOOLE_0.empty_iff _).mp hx).elim,
      fun hy => ((XBOOLE_0.empty_iff _).mp hy).elim⟩
  have hind : ∀ A', A' ∈ FINSUB_1.Fin C9 → ∀ (hA' : A' ∈ FINSUB_1.Fin C9), A' ⊆ A →
      ∀ (hB' : RELAT_1.image s A' ∈ FINSUB_1.Fin C),
      (A' ≠ ∅ ∨ SETWISEO.isHavingAUnity F D) →
      SETWISEO.setwiseFold F A' g C9 D hD hA' =
        SETWISEO.setwiseFold F (RELAT_1.image s A') f C D hD hB' := by
    refine fin_ind (fun A' => ∀ (hA' : A' ∈ FINSUB_1.Fin C9), A' ⊆ A →
        ∀ (hB' : RELAT_1.image s A' ∈ FINSUB_1.Fin C),
        (A' ≠ ∅ ∨ SETWISEO.isHavingAUnity F D) →
        SETWISEO.setwiseFold F A' g C9 D hD hA' =
          SETWISEO.setwiseFold F (RELAT_1.image s A') f C D hD hB')
      (fun hA' _ hB' hcond' => by
        have hu : SETWISEO.isHavingAUnity F D := hcond'.resolve_left (fun h => h rfl)
        have h1 : SETWISEO.setwiseFold F (∅ : TarskiSet.{u}) g C9 D hD hA' = SETWISEO.unity F D :=
          (setwiseFold_congr hD hA' (SETWISEO.empty_mem_Fin C9) rfl).trans
            (SETWISEO.th31 hC9 hD hF hg hcomm hassoc hu)
        have h2 : SETWISEO.setwiseFold F (RELAT_1.image s ∅) f C D hD hB' = SETWISEO.unity F D :=
          (setwiseFold_congr hD hB' (SETWISEO.empty_mem_Fin C) him_empty).trans
            (SETWISEO.th31 hC hD hF hf hcomm hassoc hu)
        exact h1.trans h2.symm)
      (fun A' a hA' haC9 hnota ih hAa hsub hB' _ => by
        have haA : a ∈ A := hsub a ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))
        have ha_s : a ∈ RELAT_1.dom s := hs_dom.symm ▸ haA
        have hsa_B : FUNCT_1.apply s a ∈ B := hs_rng ▸ (FUNCT_1.def3 hs_fn.2).mpr ⟨a, ha_s, rfl⟩
        have hsa_C : FUNCT_1.apply s a ∈ C := (fin_sub_finite hB).1 _ hsa_B
        have him_eq : RELAT_1.image s (A' ∪ TARSKI.singleton a) =
            RELAT_1.image s A' ∪ TARSKI.singleton (FUNCT_1.apply s a) := by
          refine eq_of_mem fun y => ⟨fun hy => ?_, fun hy => ?_⟩
          · obtain ⟨x, hx_s, hxU, rfl⟩ := (mem_image_iff hs_fn).mp hy
            rcases (XBOOLE_0.def3 _ _ _).mp hxU with h | h
            · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((mem_image_iff hs_fn).mpr ⟨x, hx_s, h, rfl⟩))
            · rw [(TARSKI.def1 _ _).mp h]
              exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
          · rcases (XBOOLE_0.def3 _ _ _).mp hy with h | h
            · obtain ⟨x, hx_s, hxA', rfl⟩ := (mem_image_iff hs_fn).mp h
              exact (mem_image_iff hs_fn).mpr ⟨x, hx_s, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hxA'), rfl⟩
            · rw [(TARSKI.def1 _ _).mp h]
              exact (mem_image_iff hs_fn).mpr ⟨a, ha_s, (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)), rfl⟩
        have hA'A : A' ⊆ A := XBOOLE_1.th1 (XBOOLE_1.th7) hsub
        have hImA' : RELAT_1.image s A' ∈ FINSUB_1.Fin C :=
          fin_sub_mem hB' (RELAT_1.th123 (XBOOLE_1.th7))
        have hsa_not : FUNCT_1.apply s a ∉ RELAT_1.image s A' := fun hm => by
          obtain ⟨x, hx_s, hxA', hxeq⟩ := (mem_image_iff hs_fn).mp hm
          have hax : a = x := hs_11 _ _ ha_s hx_s hxeq
          exact hnota (hax ▸ hxA')
        have hga_eq : FUNCT_1.apply g a = FUNCT_1.apply f (FUNCT_1.apply s a) := by
          have h1 : FUNCT_1.apply (RELAT_1.restrict g A) a = FUNCT_1.apply g a := FUNCT_1.th49 hg.1.1.2 haA
          have h2 : a ∈ RELAT_1.dom (RELAT_1.comp s f) := by
            rw [← hgf, RELAT_1.th61, funOf_dom hD hg]
            exact (XBOOLE_0.def4 _ _ _).mpr ⟨haC9, haA⟩
          rw [← h1, hgf, FUNCT_1.th13 hs_fn.2 hf.1.1.2 ha_s]
        by_cases hA'e : A' = ∅
        · subst hA'e
          have h1 : (∅ : TarskiSet.{u}) ∪ TARSKI.singleton a = TARSKI.singleton a := empty_union _
          have h2 : RELAT_1.image s (∅ ∪ TARSKI.singleton a) = TARSKI.singleton (FUNCT_1.apply s a) := by
            rw [him_eq, him_empty, empty_union]
          have hL : SETWISEO.setwiseFold F (∅ ∪ TARSKI.singleton a) g C9 D hD hAa = FUNCT_1.apply g a :=
            (setwiseFold_congr hD hAa (SETWISEO.singleton_mem_Fin_aux haC9) h1).trans
              (SETWISEO.th17 hC9 hD haC9 hF hg hcomm hassoc)
          have hR : SETWISEO.setwiseFold F (RELAT_1.image s (∅ ∪ TARSKI.singleton a)) f C D hD hB' =
              FUNCT_1.apply f (FUNCT_1.apply s a) :=
            (setwiseFold_congr hD hB' (SETWISEO.singleton_mem_Fin_aux hsa_C) h2).trans
              (SETWISEO.th17 hC hD hsa_C hF hf hcomm hassoc)
          exact hL.trans (hga_eq.trans hR.symm)
        · have hImA'_ne : RELAT_1.image s A' ≠ ∅ := fun h0 => by
            obtain ⟨x, hx⟩ := exists_mem_of_ne_empty hA'e
            have hm : FUNCT_1.apply s x ∈ RELAT_1.image s A' :=
              (mem_image_iff hs_fn).mpr ⟨x, hs_dom.symm ▸ hA'A x hx, hx, rfl⟩
            rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm
          have hL : SETWISEO.setwiseFold F (A' ∪ TARSKI.singleton a) g C9 D hD hAa =
              BINOP_1.apply2 F (SETWISEO.setwiseFold F A' g C9 D hD hA') (FUNCT_1.apply g a) :=
            (setwiseFold_congr hD hAa (SETWISEO.union_mem_Fin hA' (SETWISEO.singleton_mem_Fin_aux haC9)) rfl).trans
              (th2 hC9 hD hF hg hA' haC9 hcomm hassoc (Or.inl hA'e) hnota)
          have hR : SETWISEO.setwiseFold F (RELAT_1.image s (A' ∪ TARSKI.singleton a)) f C D hD hB' =
              BINOP_1.apply2 F (SETWISEO.setwiseFold F (RELAT_1.image s A') f C D hD hImA')
                               (FUNCT_1.apply f (FUNCT_1.apply s a)) :=
            (setwiseFold_congr hD hB' (SETWISEO.union_mem_Fin hImA' (SETWISEO.singleton_mem_Fin_aux hsa_C)) him_eq).trans
              (th2 hC hD hF hf hImA' hsa_C hcomm hassoc (Or.inl hImA'_ne) hsa_not)
          have hmid : BINOP_1.apply2 F (SETWISEO.setwiseFold F A' g C9 D hD hA') (FUNCT_1.apply g a) =
              BINOP_1.apply2 F (SETWISEO.setwiseFold F (RELAT_1.image s A') f C D hD hImA') (FUNCT_1.apply f (FUNCT_1.apply s a)) := by
            rw [ih hA' hA'A hImA' (Or.inl hA'e), hga_eq]
          exact hL.trans (hmid.trans hR.symm))
  have himA : RELAT_1.image s A = B := by rw [← hs_dom, RELAT_1.th113, hs_rng]
  have hImFin : RELAT_1.image s A ∈ FINSUB_1.Fin C := by rw [himA]; exact hB
  exact (hind A hA hA (fun _ h => h) hImFin hcond).trans (setwiseFold_congr hD hImFin hB himA)

/-- `SETWOP_2:6` — `H $$ (f.:B, h) = H $$ (B, h * f)` for one-to-one `f`. -/
theorem th6 {C D E H B f h : TarskiSet.{u}} (hC : C ≠ ∅) (hD : D ≠ ∅) (hE : E ≠ ∅)
    (hH : BINOP_1.isBinOp H E) (hf : FUNCT_2.isFunctionOf f C D)
    (hh : FUNCT_2.isFunctionOf h D E) (hB : B ∈ FINSUB_1.Fin C)
    (hIm : RELAT_1.image f B ∈ FINSUB_1.Fin D)
    (hcomm : BINOP_1.isCommutative H E) (hassoc : BINOP_1.isAssociative H E)
    (hcond : B ≠ ∅ ∨ SETWISEO.isHavingAUnity H E) (hf11 : FUNCT_1.isOneToOne f) :
    SETWISEO.setwiseFold H (RELAT_1.image f B) h D E hE hIm =
      SETWISEO.setwiseFold H B (RELAT_1.comp f h) C E hE hB := by
  let s := RELAT_1.restrict f B
  have hs_fn : FUNCT_1.isFunction s := FUNCT_1.restrict_isFunction hf.1.1
  have hs_dom : RELAT_1.dom s = B := by
    rw [RELAT_1.th61, funOf_dom hD hf]
    exact eq_of_mem fun x => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.2, fun h => ⟨(fin_sub_finite hB).1 x h, h⟩⟩
  have hs_rng : RELAT_1.rng s = RELAT_1.image f B := RELAT_1.th115
  have hs_11 : FUNCT_1.isOneToOne s := FUNCT_1.th52 hf.1.1.2 hf11
  have hcomp_eq : RELAT_1.restrict (RELAT_1.comp f h) B = RELAT_1.comp s h :=
    RELAT_1.th83
  exact (th5 hD hC hE hH hh (comp_isFunctionOf hD hE hf hh) hB hIm hcomm hassoc hcond
    ⟨s, hs_fn, hs_dom, hs_rng, hs_11, hcomp_eq⟩).symm

/-- `SETWOP_2:7` — `f|B = f9|B → F $$ (B, f) = F $$ (B, f9)`. -/
theorem th7 {C D F B f f9 : TarskiSet.{u}} (hC : C ≠ ∅) (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hf : FUNCT_2.isFunctionOf f C D)
    (hf9 : FUNCT_2.isFunctionOf f9 C D) (hB : B ∈ FINSUB_1.Fin C)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hcond : B ≠ ∅ ∨ SETWISEO.isHavingAUnity F D)
    (heq : RELAT_1.restrict f B = RELAT_1.restrict f9 B) :
    SETWISEO.setwiseFold F B f C D hD hB = SETWISEO.setwiseFold F B f9 C D hD hB :=
  th5 hC hC hD hF hf9 hf hB hB hcomm hassoc hcond
    ⟨RELAT_1.id B, FUNCT_1.id_isFunction B, RELAT_1.th45.1, RELAT_1.th45.2,
     FUNCT_1.id_isOneToOne B,
     heq.trans RELAT_1.th65⟩

/-- `SETWOP_2:8` — `f.:B = {e} → F $$ (B, f) = e` when `e = the_unity_wrt F`. -/
theorem th8 {C D F B f e : TarskiSet.{u}} (hC : C ≠ ∅) (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hf : FUNCT_2.isFunctionOf f C D)
    (hB : B ∈ FINSUB_1.Fin C)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hu : SETWISEO.isHavingAUnity F D) (he : e = SETWISEO.unity F D)
    (him : RELAT_1.image f B = TARSKI.singleton e) :
    SETWISEO.setwiseFold F B f C D hD hB = e := by
  subst he
  have hval : ∀ x, x ∈ B → FUNCT_1.apply f x = SETWISEO.unity F D := fun x hx => by
    have hm : FUNCT_1.apply f x ∈ RELAT_1.image f B :=
      (mem_image_iff hf.1.1).mpr ⟨x, (funOf_dom hD hf).symm ▸ (fin_sub_finite hB).1 x hx, hx, rfl⟩
    rw [him] at hm; exact (TARSKI.def1 _ _).mp hm
  have hind : ∀ B', B' ∈ FINSUB_1.Fin C → ∀ (hB' : B' ∈ FINSUB_1.Fin C), B' ⊆ B →
      SETWISEO.setwiseFold F B' f C D hD hB' = SETWISEO.unity F D := by
    refine fin_ind (fun B' => ∀ (hB' : B' ∈ FINSUB_1.Fin C), B' ⊆ B →
        SETWISEO.setwiseFold F B' f C D hD hB' = SETWISEO.unity F D)
      (fun hB' _ => (setwiseFold_congr hD hB' (SETWISEO.empty_mem_Fin C) rfl).trans
        (SETWISEO.th31 hC hD hF hf hcomm hassoc hu))
      (fun B' b hB' hbC hnotb ih hBb hsub => by
        rw [setwiseFold_congr hD hBb (SETWISEO.union_mem_Fin hB' (SETWISEO.singleton_mem_Fin_aux hbC)) rfl,
            th2 hC hD hF hf hB' hbC hcomm hassoc (Or.inr hu) hnotb,
            ih hB' (XBOOLE_1.th1 (XBOOLE_1.th7) hsub),
            hval b (hsub b ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))))]
        exact (SETWISEO.unity_spec hu).1 _ (SETWISEO.unity_isElement hu))
  exact hind B hB hB (fun _ h => h)

/-- `SETWOP_2:9` (`Th9`) — Interchange law for `setwiseFold`. -/
theorem th9 {C D F G B f f9 e : TarskiSet.{u}} (hC : C ≠ ∅) (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hf : FUNCT_2.isFunctionOf f C D) (hf9 : FUNCT_2.isFunctionOf f9 C D)
    (hB : B ∈ FINSUB_1.Fin C)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hu : SETWISEO.isHavingAUnity F D) (he : e = SETWISEO.unity F D)
    (hGe : BINOP_1.apply2 G e e = e)
    (hinter : ∀ d1 d2 d3 d4, d1 ∈ D → d2 ∈ D → d3 ∈ D → d4 ∈ D →
      BINOP_1.apply2 F (BINOP_1.apply2 G d1 d2) (BINOP_1.apply2 G d3 d4) =
        BINOP_1.apply2 G (BINOP_1.apply2 F d1 d3) (BINOP_1.apply2 F d2 d4)) :
    BINOP_1.apply2 G (SETWISEO.setwiseFold F B f C D hD hB)
                     (SETWISEO.setwiseFold F B f9 C D hD hB) =
      SETWISEO.setwiseFold F B (FUNCOP_1.applied G f f9) C D hD hB := by
  subst he
  have haf := applied_isFunctionOf hD hG hf hf9
  refine fin_ind (fun B' => ∀ (hB' : B' ∈ FINSUB_1.Fin C),
      BINOP_1.apply2 G (SETWISEO.setwiseFold F B' f C D hD hB')
                       (SETWISEO.setwiseFold F B' f9 C D hD hB') =
        SETWISEO.setwiseFold F B' (FUNCOP_1.applied G f f9) C D hD hB')
    (fun hB' => by
      have h1 : SETWISEO.setwiseFold F ∅ f C D hD hB' = SETWISEO.unity F D :=
        (setwiseFold_congr hD hB' (SETWISEO.empty_mem_Fin C) rfl).trans (SETWISEO.th31 hC hD hF hf hcomm hassoc hu)
      have h2 : SETWISEO.setwiseFold F ∅ f9 C D hD hB' = SETWISEO.unity F D :=
        (setwiseFold_congr hD hB' (SETWISEO.empty_mem_Fin C) rfl).trans (SETWISEO.th31 hC hD hF hf9 hcomm hassoc hu)
      have h3 : SETWISEO.setwiseFold F ∅ (FUNCOP_1.applied G f f9) C D hD hB' = SETWISEO.unity F D :=
        (setwiseFold_congr hD hB' (SETWISEO.empty_mem_Fin C) rfl).trans (SETWISEO.th31 hC hD hF haf hcomm hassoc hu)
      rw [h1, h2, h3, hGe])
    (fun B' b hB' hbC hnotb ih hBb => by
      rw [setwiseFold_congr hD hBb (SETWISEO.union_mem_Fin hB' (SETWISEO.singleton_mem_Fin_aux hbC)) rfl,
          th2 hC hD hF hf hB' hbC hcomm hassoc (Or.inr hu) hnotb,
          th2 hC hD hF hf9 hB' hbC hcomm hassoc (Or.inr hu) hnotb,
          th2 hC hD hF haf hB' hbC hcomm hassoc (Or.inr hu) hnotb,
          applied_apply hD hG hf hf9 hbC, ← ih hB']
      exact (hinter _ _ _ _
        (setwiseFold_mem_any hC hD hB' (Or.inr hu) hF hf hcomm hassoc)
        (setwiseFold_mem_any hC hD hB' (Or.inr hu) hF hf9 hcomm hassoc)
        (funOf_apply_mem hD hf hbC) (funOf_apply_mem hD hf9 hbC)).symm)
    B hB hB

/-- `SETWOP_2:10` — `F.(F $$ (B, f), F $$ (B, f9)) = F $$ (B, F.:(f, f9))`. -/
theorem th10 {C D F B f f9 : TarskiSet.{u}} (hC : C ≠ ∅) (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hf : FUNCT_2.isFunctionOf f C D)
    (hf9 : FUNCT_2.isFunctionOf f9 C D) (hB : B ∈ FINSUB_1.Fin C)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hu : SETWISEO.isHavingAUnity F D) :
    BINOP_1.apply2 F (SETWISEO.setwiseFold F B f C D hD hB)
                     (SETWISEO.setwiseFold F B f9 C D hD hB) =
      SETWISEO.setwiseFold F B (FUNCOP_1.applied F f f9) C D hD hB :=
  th9 hC hD hF hF hf hf9 hB hcomm hassoc hu rfl
    ((SETWISEO.unity_spec hu).1 _ (SETWISEO.unity_isElement hu))
    (fun d1 d2 d3 d4 h1 h2 h3 h4 => by
      have h12 := binOp_apply2_mem hD hF h1 h2
      have h34 := binOp_apply2_mem hD hF h3 h4
      have h13 := binOp_apply2_mem hD hF h1 h3
      have h23 := binOp_apply2_mem hD hF h2 h3
      calc BINOP_1.apply2 F (BINOP_1.apply2 F d1 d2) (BINOP_1.apply2 F d3 d4)
          = BINOP_1.apply2 F (BINOP_1.apply2 F (BINOP_1.apply2 F d1 d2) d3) d4 :=
            hassoc _ _ _ (el hD h12) (el hD h3) (el hD h4)
        _ = BINOP_1.apply2 F (BINOP_1.apply2 F d1 (BINOP_1.apply2 F d2 d3)) d4 := by
            rw [← hassoc _ _ _ (el hD h1) (el hD h2) (el hD h3)]
        _ = BINOP_1.apply2 F (BINOP_1.apply2 F d1 (BINOP_1.apply2 F d3 d2)) d4 := by
            rw [hcomm _ _ (el hD h2) (el hD h3)]
        _ = BINOP_1.apply2 F (BINOP_1.apply2 F (BINOP_1.apply2 F d1 d3) d2) d4 := by
            rw [hassoc _ _ _ (el hD h1) (el hD h3) (el hD h2)]
        _ = BINOP_1.apply2 F (BINOP_1.apply2 F d1 d3) (BINOP_1.apply2 F d2 d4) :=
            (hassoc _ _ _ (el hD h13) (el hD h2) (el hD h4)).symm)

/-- `SETWOP_2:11` — `G = F*(id D, the_inverseOp_wrt F)` commutes with `F $$`. -/
theorem th11 {C D F G B f f9 : TarskiSet.{u}} (hC : C ≠ ∅) (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hf : FUNCT_2.isFunctionOf f C D) (hf9 : FUNCT_2.isFunctionOf f9 C D)
    (hB : B ∈ FINSUB_1.Fin C)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hu : SETWISEO.isHavingAUnity F D) (hinv : FINSEQOP.isHavingAnInverseOp D F)
    (hGeq : G = FINSEQOP.binComp F (RELAT_1.id D) (FINSEQOP.theInverseOpWrt D F)) :
    BINOP_1.apply2 G (SETWISEO.setwiseFold F B f C D hD hB)
                     (SETWISEO.setwiseFold F B f9 C D hD hB) =
      SETWISEO.setwiseFold F B (FUNCOP_1.applied G f f9) C D hD hB := by
  have huf := FINSEQOP.theInverseOpWrt_isUnOp hinv
  have hid := id_isFunctionOf D
  have hGapp : ∀ a b, a ∈ D → b ∈ D →
      BINOP_1.apply2 G a b = BINOP_1.apply2 F a (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) b) :=
    fun a b ha hb => by
      have hdomG : TARSKI.pair a b ∈ RELAT_1.dom (FINSEQOP.binComp F (RELAT_1.id D) (FINSEQOP.theInverseOpWrt D F)) := by
        rw [← hGeq, funOf_dom hD hG]; exact (ZFMISC_1.def2 D D _).mpr ⟨a, b, ha, hb, rfl⟩
      rw [hGeq, FINSEQOP.th77 hF.1.1 hdomG, FUNCT_1.th18 ha]
  have he : SETWISEO.unity F D ∈ D := mem_of_el hD (SETWISEO.unity_isElement hu)
  have hGe : BINOP_1.apply2 G (SETWISEO.unity F D) (SETWISEO.unity F D) = SETWISEO.unity F D := by
    rw [hGapp _ _ he he, FINSEQOP.th61 hD hF hu hassoc hinv]
    exact (SETWISEO.unity_spec hu).1 _ (el hD he)
  have hdist := FINSEQOP.th63 hD hF hu hassoc hcomm hinv
  exact th9 hC hD hF hG hf hf9 hB hcomm hassoc hu rfl hGe (fun d1 d2 d3 d4 h1 h2 h3 h4 => by
    have hu2 := funOf_apply_mem hD huf h2
    have hu4 := funOf_apply_mem hD huf h4
    have h13 := binOp_apply2_mem hD hF h1 h3
    have h24 := binOp_apply2_mem hD hF h2 h4
    rw [hGapp d1 d2 h1 h2, hGapp d3 d4 h3 h4, hGapp _ _ h13 h24,
        hdist d2 d4 (el hD h2) (el hD h4)]
    have h1u2 := binOp_apply2_mem hD hF h1 hu2
    calc BINOP_1.apply2 F (BINOP_1.apply2 F d1 (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d2))
                          (BINOP_1.apply2 F d3 (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d4))
        = BINOP_1.apply2 F (BINOP_1.apply2 F (BINOP_1.apply2 F d1 (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d2)) d3)
                           (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d4) :=
          hassoc _ _ _ (el hD h1u2) (el hD h3) (el hD hu4)
      _ = BINOP_1.apply2 F (BINOP_1.apply2 F d1 (BINOP_1.apply2 F (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d2) d3))
                           (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d4) := by
          rw [← hassoc _ _ _ (el hD h1) (el hD hu2) (el hD h3)]
      _ = BINOP_1.apply2 F (BINOP_1.apply2 F d1 (BINOP_1.apply2 F d3 (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d2)))
                           (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d4) := by
          rw [hcomm _ _ (el hD hu2) (el hD h3)]
      _ = BINOP_1.apply2 F (BINOP_1.apply2 F (BINOP_1.apply2 F d1 d3) (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d2))
                           (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d4) := by
          rw [hassoc _ _ _ (el hD h1) (el hD h3) (el hD hu2)]
      _ = BINOP_1.apply2 F (BINOP_1.apply2 F d1 d3)
                           (BINOP_1.apply2 F (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d2)
                                             (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d4)) :=
          (hassoc _ _ _ (el hD h13) (el hD hu2) (el hD hu4)).symm)

/-- `SETWOP_2:12` (`Th12`) — Left distributivity over `setwiseFold`. -/
theorem th12 {C D F G B f d e : TarskiSet.{u}} (hC : C ≠ ∅) (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hf : FUNCT_2.isFunctionOf f C D) (hB : B ∈ FINSUB_1.Fin C) (hd : d ∈ D)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hu : SETWISEO.isHavingAUnity F D) (he : e = SETWISEO.unity F D)
    (hdist : BINOP_1.is_distributive_wrt G F D) (hGde : BINOP_1.apply2 G d e = e) :
    BINOP_1.apply2 G d (SETWISEO.setwiseFold F B f C D hD hB) =
      SETWISEO.setwiseFold F B (FUNCOP_1.appliedLeft G d f) C D hD hB := by
  subst he
  have haf := appliedLeft_isFunctionOf hD hG hd hf
  refine fin_ind (fun B' => ∀ (hB' : B' ∈ FINSUB_1.Fin C),
      BINOP_1.apply2 G d (SETWISEO.setwiseFold F B' f C D hD hB') =
        SETWISEO.setwiseFold F B' (FUNCOP_1.appliedLeft G d f) C D hD hB')
    (fun hB' => by
      have h1 : SETWISEO.setwiseFold F ∅ f C D hD hB' = SETWISEO.unity F D :=
        (setwiseFold_congr hD hB' (SETWISEO.empty_mem_Fin C) rfl).trans (SETWISEO.th31 hC hD hF hf hcomm hassoc hu)
      have h2 : SETWISEO.setwiseFold F ∅ (FUNCOP_1.appliedLeft G d f) C D hD hB' = SETWISEO.unity F D :=
        (setwiseFold_congr hD hB' (SETWISEO.empty_mem_Fin C) rfl).trans (SETWISEO.th31 hC hD hF haf hcomm hassoc hu)
      rw [h1, h2, hGde])
    (fun B' b hB' hbC hnotb ih hBb => by
      rw [setwiseFold_congr hD hBb (SETWISEO.union_mem_Fin hB' (SETWISEO.singleton_mem_Fin_aux hbC)) rfl,
          th2 hC hD hF hf hB' hbC hcomm hassoc (Or.inr hu) hnotb,
          th2 hC hD hF haf hB' hbC hcomm hassoc (Or.inr hu) hnotb,
          appliedLeft_apply hD hG hd hf hbC, ← ih hB']
      exact hdist.1 d _ _ (el hD hd)
        (el hD (setwiseFold_mem_any hC hD hB' (Or.inr hu) hF hf hcomm hassoc))
        (el hD (funOf_apply_mem hD hf hbC)))
    B hB hB

/-- `SETWOP_2:13` (`Th13`) — Right distributivity over `setwiseFold`. -/
theorem th13 {C D F G B f d e : TarskiSet.{u}} (hC : C ≠ ∅) (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hf : FUNCT_2.isFunctionOf f C D) (hB : B ∈ FINSUB_1.Fin C) (hd : d ∈ D)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hu : SETWISEO.isHavingAUnity F D) (he : e = SETWISEO.unity F D)
    (hdist : BINOP_1.is_distributive_wrt G F D) (hGed : BINOP_1.apply2 G e d = e) :
    BINOP_1.apply2 G (SETWISEO.setwiseFold F B f C D hD hB) d =
      SETWISEO.setwiseFold F B (FUNCOP_1.appliedRight G f d) C D hD hB := by
  subst he
  have haf := appliedRight_isFunctionOf hD hG hf hd
  refine fin_ind (fun B' => ∀ (hB' : B' ∈ FINSUB_1.Fin C),
      BINOP_1.apply2 G (SETWISEO.setwiseFold F B' f C D hD hB') d =
        SETWISEO.setwiseFold F B' (FUNCOP_1.appliedRight G f d) C D hD hB')
    (fun hB' => by
      have h1 : SETWISEO.setwiseFold F ∅ f C D hD hB' = SETWISEO.unity F D :=
        (setwiseFold_congr hD hB' (SETWISEO.empty_mem_Fin C) rfl).trans (SETWISEO.th31 hC hD hF hf hcomm hassoc hu)
      have h2 : SETWISEO.setwiseFold F ∅ (FUNCOP_1.appliedRight G f d) C D hD hB' = SETWISEO.unity F D :=
        (setwiseFold_congr hD hB' (SETWISEO.empty_mem_Fin C) rfl).trans (SETWISEO.th31 hC hD hF haf hcomm hassoc hu)
      rw [h1, h2, hGed])
    (fun B' b hB' hbC hnotb ih hBb => by
      rw [setwiseFold_congr hD hBb (SETWISEO.union_mem_Fin hB' (SETWISEO.singleton_mem_Fin_aux hbC)) rfl,
          th2 hC hD hF hf hB' hbC hcomm hassoc (Or.inr hu) hnotb,
          th2 hC hD hF haf hB' hbC hcomm hassoc (Or.inr hu) hnotb,
          appliedRight_apply hD hG hf hd hbC, ← ih hB']
      exact hdist.2 _ _ d
        (el hD (setwiseFold_mem_any hC hD hB' (Or.inr hu) hF hf hcomm hassoc))
        (el hD (funOf_apply_mem hD hf hbC))
        (el hD hd))
    B hB hB

/-- `SETWOP_2:14` — Left distributivity over `setwiseFold` when `F` has an inverse operation. -/
theorem th14 {C D F G B f d : TarskiSet.{u}} (hC : C ≠ ∅) (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hf : FUNCT_2.isFunctionOf f C D) (hB : B ∈ FINSUB_1.Fin C) (hd : d ∈ D)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hu : SETWISEO.isHavingAUnity F D) (hinv : FINSEQOP.isHavingAnInverseOp D F)
    (hdist : BINOP_1.is_distributive_wrt G F D) :
    BINOP_1.apply2 G d (SETWISEO.setwiseFold F B f C D hD hB) =
      SETWISEO.setwiseFold F B (FUNCOP_1.appliedLeft G d f) C D hD hB :=
  th12 hC hD hF hG hf hB hd hcomm hassoc hu rfl hdist
    (FINSEQOP.th66 hD hF hG hassoc hu hinv hdist rfl d hd).2

/-- `SETWOP_2:15` — Right distributivity over `setwiseFold` when `F` has an inverse operation. -/
theorem th15 {C D F G B f d : TarskiSet.{u}} (hC : C ≠ ∅) (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hf : FUNCT_2.isFunctionOf f C D) (hB : B ∈ FINSUB_1.Fin C) (hd : d ∈ D)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hu : SETWISEO.isHavingAUnity F D) (hinv : FINSEQOP.isHavingAnInverseOp D F)
    (hdist : BINOP_1.is_distributive_wrt G F D) :
    BINOP_1.apply2 G (SETWISEO.setwiseFold F B f C D hD hB) d =
      SETWISEO.setwiseFold F B (FUNCOP_1.appliedRight G f d) C D hD hB :=
  th13 hC hD hF hG hf hB hd hcomm hassoc hu rfl hdist
    (FINSEQOP.th66 hD hF hG hassoc hu hinv hdist rfl d hd).1

/-- `SETWOP_2:16` (`Th16`) — Homomorphism preservation of `setwiseFold`. -/
theorem th16 {C D E F H B f h : TarskiSet.{u}} (hC : C ≠ ∅) (hD : D ≠ ∅) (hE : E ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hH : BINOP_1.isBinOp H E)
    (hf : FUNCT_2.isFunctionOf f C D) (hh : FUNCT_2.isFunctionOf h D E)
    (hB : B ∈ FINSUB_1.Fin C)
    (hcommF : BINOP_1.isCommutative F D) (hassocF : BINOP_1.isAssociative F D)
    (huF : SETWISEO.isHavingAUnity F D)
    (hcommH : BINOP_1.isCommutative H E) (hassocH : BINOP_1.isAssociative H E)
    (huH : SETWISEO.isHavingAUnity H E)
    (hhe : FUNCT_1.apply h (SETWISEO.unity F D) = SETWISEO.unity H E)
    (hhom : ∀ d1 d2, d1 ∈ D → d2 ∈ D →
      FUNCT_1.apply h (BINOP_1.apply2 F d1 d2) =
        BINOP_1.apply2 H (FUNCT_1.apply h d1) (FUNCT_1.apply h d2)) :
    FUNCT_1.apply h (SETWISEO.setwiseFold F B f C D hD hB) =
      SETWISEO.setwiseFold H B (RELAT_1.comp f h) C E hE hB := by
  have hcf := comp_isFunctionOf hD hE hf hh
  refine fin_ind (fun B' => ∀ (hB' : B' ∈ FINSUB_1.Fin C),
      FUNCT_1.apply h (SETWISEO.setwiseFold F B' f C D hD hB') =
        SETWISEO.setwiseFold H B' (RELAT_1.comp f h) C E hE hB')
    (fun hB' => by
      have h1 : SETWISEO.setwiseFold F ∅ f C D hD hB' = SETWISEO.unity F D :=
        (setwiseFold_congr hD hB' (SETWISEO.empty_mem_Fin C) rfl).trans (SETWISEO.th31 hC hD hF hf hcommF hassocF huF)
      have h2 : SETWISEO.setwiseFold H ∅ (RELAT_1.comp f h) C E hE hB' = SETWISEO.unity H E :=
        (setwiseFold_congr hE hB' (SETWISEO.empty_mem_Fin C) rfl).trans (SETWISEO.th31 hC hE hH hcf hcommH hassocH huH)
      rw [h1, h2, hhe])
    (fun B' b hB' hbC hnotb ih hBb => by
      rw [setwiseFold_congr hD hBb (SETWISEO.union_mem_Fin hB' (SETWISEO.singleton_mem_Fin_aux hbC)) rfl,
          setwiseFold_congr hE hBb (SETWISEO.union_mem_Fin hB' (SETWISEO.singleton_mem_Fin_aux hbC)) rfl,
          th2 hC hD hF hf hB' hbC hcommF hassocF (Or.inr huF) hnotb,
          th2 hC hE hH hcf hB' hbC hcommH hassocH (Or.inr huH) hnotb,
          hhom _ _ (setwiseFold_mem_any hC hD hB' (Or.inr huF) hF hf hcommF hassocF) (funOf_apply_mem hD hf hbC),
          ih hB', comp_apply hD hE hf hh hbC])
    B hB hB

/-- `SETWOP_2:17` — Distributive unary operation commutes with `setwiseFold`. -/
theorem th17 {C D F u B f : TarskiSet.{u}} (hC : C ≠ ∅) (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hu_op : BINOP_1.isUnOp u D)
    (hf : FUNCT_2.isFunctionOf f C D) (hB : B ∈ FINSUB_1.Fin C)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hu : SETWISEO.isHavingAUnity F D)
    (hue : FUNCT_1.apply u (SETWISEO.unity F D) = SETWISEO.unity F D)
    (hdist : BINOP_1.is_unOp_distributive_wrt u F D) :
    FUNCT_1.apply u (SETWISEO.setwiseFold F B f C D hD hB) =
      SETWISEO.setwiseFold F B (RELAT_1.comp f u) C D hD hB :=
  th16 hC hD hD hF hF hf hu_op hB hcomm hassoc hu hcomm hassoc hu hue
    (fun d1 d2 h1 h2 => hdist d1 d2 (el hD h1) (el hD h2))

/-- `SETWOP_2:18` — `G[;](d, id D)` commutes with `setwiseFold`. -/
theorem th18 {C D F G B f d : TarskiSet.{u}} (hC : C ≠ ∅) (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hf : FUNCT_2.isFunctionOf f C D) (hB : B ∈ FINSUB_1.Fin C) (hd : d ∈ D)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hu : SETWISEO.isHavingAUnity F D) (hinv : FINSEQOP.isHavingAnInverseOp D F)
    (hdist : BINOP_1.is_distributive_wrt G F D) :
    FUNCT_1.apply (FUNCOP_1.appliedLeft G d (RELAT_1.id D)) (SETWISEO.setwiseFold F B f C D hD hB) =
      SETWISEO.setwiseFold F B (RELAT_1.comp f (FUNCOP_1.appliedLeft G d (RELAT_1.id D))) C D hD hB :=
  th17 hC hD hF (appliedLeft_isFunctionOf hD hG hd (id_isFunctionOf D)) hf hB hcomm hassoc hu
    (FINSEQOP.th69 hD hF hG hassoc hu hinv hdist hd)
    (FINSEQOP.th54 hD hF hG hdist hd rfl)

/-- `SETWOP_2:19` — `the_inverseOp_wrt F` commutes with `setwiseFold`. -/
theorem th19 {C D F B f : TarskiSet.{u}} (hC : C ≠ ∅) (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hf : FUNCT_2.isFunctionOf f C D)
    (hB : B ∈ FINSUB_1.Fin C)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hu : SETWISEO.isHavingAUnity F D) (hinv : FINSEQOP.isHavingAnInverseOp D F) :
    FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) (SETWISEO.setwiseFold F B f C D hD hB) =
      SETWISEO.setwiseFold F B (RELAT_1.comp f (FINSEQOP.theInverseOpWrt D F)) C D hD hB :=
  th17 hC hD hF (FINSEQOP.theInverseOpWrt_isUnOp hinv) hf hB hcomm hassoc hu
    (FINSEQOP.th61 hD hF hu hassoc hinv)
    (FINSEQOP.th63 hD hF hu hassoc hcomm hinv)

/-! ## SETWOP_2:def 1 — `[#](p, d)` and Theorems 20–24 -/

/-- `SETWOP_2:def 1` — `[#](p, d) = (NAT --> d) +* p`. -/
noncomputable def padSeq (p d : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_4.override (FUNCOP_1.mapsTo ORDINAL1.omega d) p

theorem def1 (p d : TarskiSet.{u}) :
    padSeq p d = FUNCT_4.override (FUNCOP_1.mapsTo ORDINAL1.omega d) p := rfl

theorem padSeq_isFunctionOf {D p d : TarskiSet.{u}} (hD : D ≠ ∅)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hd : d ∈ D) :
    FUNCT_2.isFunctionOf (padSeq p d) ORDINAL1.omega D :=
  FINSOP_1.override_isFunctionOf hD (FUNCOP_1.th45 ORDINAL1.omega D d hd) hp

/-- `SETWOP_2:20` (`Th20`) — Evaluation of `[#](p, d)` on `i ∈ NAT`. -/
theorem th20 {p d i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    (i ∈ RELAT_1.dom p → FUNCT_1.apply (padSeq p d) i = FUNCT_1.apply p i) ∧
    (i ∉ RELAT_1.dom p → FUNCT_1.apply (padSeq p d) i = d) := by
  refine ⟨fun h => FUNCT_4.th13 h, fun h => ?_⟩
  rw [padSeq, FUNCT_4.th11 h, FUNCOP_1.th7 (isNat_iff_omega.mp hi)]

/-- `SETWOP_2:21` — `[#](p, d) | (dom p) = p`. -/
theorem th21 {p d : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    RELAT_1.restrict (padSeq p d) (RELAT_1.dom p) = p := by
  have hfn : FUNCT_1.isFunction (padSeq p d) := (FUNCT_4.def1 (FUNCOP_1.mapsTo ORDINAL1.omega d) p).1
  have hres : FUNCT_1.isFunction (RELAT_1.restrict (padSeq p d) (RELAT_1.dom p)) := FUNCT_1.restrict_isFunction hfn
  have hdom_sub : RELAT_1.dom p ⊆ RELAT_1.dom (padSeq p d) := fun k hk => by
    rw [padSeq, (FUNCT_4.def1 _ p).2.1]
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hk)
  have hinter : RELAT_1.dom (padSeq p d) ∩ RELAT_1.dom p = RELAT_1.dom p :=
    eq_of_mem fun x => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.2, fun h => ⟨hdom_sub x h, h⟩⟩
  refine FUNCT_1.th2 hres hp.1 (by rw [RELAT_1.th61, hinter]) fun x hx => ?_
  have hxp : x ∈ RELAT_1.dom p := by rwa [RELAT_1.th61, hinter] at hx
  rw [FUNCT_1.th49 hfn.2 hxp, padSeq, FUNCT_4.th13 hxp]

/-- `SETWOP_2:22` — `[#](p ^ q, d) | (dom p) = p`. -/
theorem th22 {p q d : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hq : FINSEQ_1.isFinSequence q) :
    RELAT_1.restrict (padSeq (FINSEQ_1.concat p q) d) (RELAT_1.dom p) = p := by
  have hpq := FINSEQ_1.concat_isFinSequence hp hq
  have hfn : FUNCT_1.isFunction (padSeq (FINSEQ_1.concat p q) d) :=
    (FUNCT_4.def1 (FUNCOP_1.mapsTo ORDINAL1.omega d) (FINSEQ_1.concat p q)).1
  have hres : FUNCT_1.isFunction (RELAT_1.restrict (padSeq (FINSEQ_1.concat p q) d) (RELAT_1.dom p)) := FUNCT_1.restrict_isFunction hfn
  have hdom_sub : RELAT_1.dom p ⊆ RELAT_1.dom (FINSEQ_1.concat p q) := fun x hx => by
    rw [← FINSEQ_1.def3 hpq, FINSEQ_1.th22 hp hq]
    have hx' : x ∈ FINSEQ_1.Seg (FINSEQ_1.len p) := (FINSEQ_1.def3 hp).symm ▸ hx
    exact (FINSEQ_1.th5 (FINSEQ_1.len_isNatural hp) (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp) (FINSEQ_1.len_isNatural hq))).mp
      (nat_le_add_right (FINSEQ_1.len_isNatural hp) (FINSEQ_1.len_isNatural hq)) x hx'
  have hdom_ov : RELAT_1.dom p ⊆ RELAT_1.dom (padSeq (FINSEQ_1.concat p q) d) := fun x hx => by
    rw [padSeq, (FUNCT_4.def1 _ _).2.1]
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr (hdom_sub x hx))
  have hinter : RELAT_1.dom (padSeq (FINSEQ_1.concat p q) d) ∩ RELAT_1.dom p = RELAT_1.dom p :=
    eq_of_mem fun x => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.2, fun h => ⟨hdom_ov x h, h⟩⟩
  refine FUNCT_1.th2 hres hp.1 (by rw [RELAT_1.th61, hinter]) fun x hx => ?_
  have hxp : x ∈ RELAT_1.dom p := by rwa [RELAT_1.th61, hinter] at hx
  rw [FUNCT_1.th49 hfn.2 hxp, padSeq, FUNCT_4.th13 (hdom_sub x hxp), (FINSEQ_1.def7 hp hq).2.1 x hxp]

/-- `SETWOP_2:23` — `rng [#](p, d) = rng p ∪ {d}`. -/
theorem th23 {D p d : TarskiSet.{u}} (hD : D ≠ ∅)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hd : d ∈ D) :
    RELAT_1.rng (padSeq p d) = RELAT_1.rng p ∪ TARSKI.singleton d := by
  have hpf := padSeq_isFunctionOf hD hp hd
  refine eq_of_mem fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hpf.1.1.2).mp hy
    have hxN : ORDINAL1.isNatural x := isNat_iff_omega.mpr (funOf_dom hD hpf ▸ hx)
    by_cases hxp : x ∈ RELAT_1.dom p
    · rw [(th20 hxN).1 hxp]
      exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((FUNCT_1.def3 hp.1.1.2).mpr ⟨x, hxp, rfl⟩))
    · rw [(th20 hxN).2 hxp]
      exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
  · rcases (XBOOLE_0.def3 _ _ _).mp hy with hyp | hyd
    · obtain ⟨x, hxp, rfl⟩ := (FUNCT_1.def3 hp.1.1.2).mp hyp
      have hxN : ORDINAL1.isNatural x := ((FINSEQ_1.def1 _ x).mp ((FINSEQ_1.def3 hp.1).symm ▸ hxp)).1
      exact (FUNCT_1.def3 hpf.1.1.2).mpr
        ⟨x, (funOf_dom hD hpf).symm ▸ isNat_iff_omega.mp hxN, ((th20 hxN).1 hxp).symm⟩
    · rw [(TARSKI.def1 _ _).mp hyd]
      have h0not : (∅ : TarskiSet.{u}) ∉ RELAT_1.dom p := fun hm => by
        have h1 : FUNCT_3.one ≤ᵉ (∅ : TarskiSet.{u}) :=
          ((FINSEQ_1.def1 _ _).mp ((FINSEQ_1.def3 hp.1).symm ▸ hm)).2.1
        exact ne_zero_of_one_le zero_isNatural h1 rfl
      exact (FUNCT_1.def3 hpf.1.1.2).mpr
        ⟨∅, (funOf_dom hD hpf).symm ▸ isNat_iff_omega.mp zero_isNatural, ((th20 zero_isNatural).2 h0not).symm⟩

/-- `SETWOP_2:24` — `h * [#](p, d) = [#](h * p, h.d)`. -/
theorem th24 {D E h p d : TarskiSet.{u}} (hD : D ≠ ∅) (hE : E ≠ ∅)
    (hh : FUNCT_2.isFunctionOf h D E) (hp : FINSEQ_1.isFinSequenceOf D p) (hd : d ∈ D) :
    RELAT_1.comp (padSeq p d) h = padSeq (RELAT_1.comp p h) (FUNCT_1.apply h d) := by
  have hpf := padSeq_isFunctionOf hD hp hd
  have hL := comp_isFunctionOf hD hE hpf hh
  have ⟨hcp, hcp_len⟩ := comp_finSeqOf hE hh hp
  have hR := padSeq_isFunctionOf hE hcp (funOf_apply_mem hE hh hd)
  refine funOf_eq hE hL hR fun x hx => ?_
  have hxN : ORDINAL1.isNatural x := isNat_iff_omega.mpr hx
  rw [comp_apply hD hE hpf hh hx]
  have hdom_eq : RELAT_1.dom (RELAT_1.comp p h) = RELAT_1.dom p := by
    rw [← FINSEQ_1.def3 hcp.1, hcp_len, FINSEQ_1.def3 hp.1]
  by_cases hxp : x ∈ RELAT_1.dom p
  · have hxcp : x ∈ RELAT_1.dom (RELAT_1.comp p h) := hdom_eq.symm ▸ hxp
    rw [(th20 hxN).1 hxp, (th20 hxN).1 hxcp, FUNCT_1.th13 hp.1.1.2 hh.1.1.2 hxp]
  · have hxcp : x ∉ RELAT_1.dom (RELAT_1.comp p h) := fun hm => hxp (hdom_eq ▸ hm)
    rw [(th20 hxN).2 hxp, (th20 hxN).2 hxcp]

/-! ## Redefinitions: `finSeg_mem_Fin` and `SETWOP_2:def 2` -/

theorem finSeg_mem_Fin {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    FINSEQ_1.Seg i ∈ FINSUB_1.Fin ORDINAL1.omega :=
  fin_mem_of_sub_finite
    (fun k hk => isNat_iff_omega.mp ((FINSEQ_1.def1 i k).mp hk).1)
    (FINSEQ_1.seg_isFinite hi)

/-- `SETWOP_2:def 2` — Redefinition of `F $$ p` (= `F "**" p`) via `setwiseFold`. -/
theorem def2 {D F p : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hp : FINSEQ_1.isFinSequenceOf D p)
    (hcond : SETWISEO.isHavingAUnity F D ∨ FUNCT_3.one ≤ᵉ FINSEQ_1.len p)
    (hassoc : BINOP_1.isAssociative F D) (hcomm : BINOP_1.isCommutative F D) :
    FINSOP_1.foldOp D F p =
      SETWISEO.setwiseFold F (RELAT_1.dom p) (padSeq p (SETWISEO.unity F D))
        ORDINAL1.omega D hD (FINSOP_1.findom_mem_Fin hp.1) :=
  FINSOP_1.th3 hD hF hp hcond hassoc hcomm

/-! ## Theorems 25–41: Folding finite sequences and tuples -/

/-- `SETWOP_2:25` (`Th25`) — `F "**" (i |-> the_unity_wrt F) = the_unity_wrt F`. -/
theorem th25 {D F i : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hi : ORDINAL1.isNatural i) (hu : SETWISEO.isHavingAUnity F D) :
    FINSOP_1.foldOp D F (FINSEQ_2.constSeq i (SETWISEO.unity F D)) = SETWISEO.unity F D := by
  have he : SETWISEO.unity F D ∈ D := mem_of_el hD (SETWISEO.unity_isElement hu)
  refine NAT_1.sch_NatInd (fun n => FINSOP_1.foldOp D F (FINSEQ_2.constSeq n (SETWISEO.unity F D)) = SETWISEO.unity F D)
    (by rw [FINSEQ_2.th58]; exact FINSOP_1.th10 hD hF hu)
    (fun n hn ih => by
      have hof : FINSEQ_1.isFinSequenceOf D (FINSEQ_2.constSeq n (SETWISEO.unity F D)) :=
        ⟨FINSEQ_2.constSeq_isFinSequence hn _, fun y hy => by
          have hs := (FUNCOP_1.th13 (FINSEQ_1.Seg n) (SETWISEO.unity F D)).2 y hy
          rw [(TARSKI.def1 _ _).mp hs]; exact he⟩
      rw [FINSEQ_2.th60 hn, FINSOP_1.th4 hD hF hof he (Or.inl hu), ih]
      exact (SETWISEO.unity_spec hu).1 _ (el hD he))
    i hi

/-- `SETWOP_2:26` (`Th26`) — `F "**" ((i + j) |-> d) = F.(F "**" (i |-> d), F "**" (j |-> d))`. -/
theorem th26 {D F i j d : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j) (hd : d ∈ D)
    (hassoc : BINOP_1.isAssociative F D)
    (hcond : (FUNCT_3.one ≤ᵉ i ∧ FUNCT_3.one ≤ᵉ j) ∨ SETWISEO.isHavingAUnity F D) :
    FINSOP_1.foldOp D F (FINSEQ_2.constSeq (i +ᶜ j) d) =
      BINOP_1.apply2 F (FINSOP_1.foldOp D F (FINSEQ_2.constSeq i d))
                       (FINSOP_1.foldOp D F (FINSEQ_2.constSeq j d)) := by
  have hi_of : FINSEQ_1.isFinSequenceOf D (FINSEQ_2.constSeq i d) :=
    ⟨FINSEQ_2.constSeq_isFinSequence hi d, fun y hy => by
      rw [(TARSKI.def1 _ _).mp ((FUNCOP_1.th13 (FINSEQ_1.Seg i) d).2 y hy)]; exact hd⟩
  have hj_of : FINSEQ_1.isFinSequenceOf D (FINSEQ_2.constSeq j d) :=
    ⟨FINSEQ_2.constSeq_isFinSequence hj d, fun y hy => by
      rw [(TARSKI.def1 _ _).mp ((FUNCOP_1.th13 (FINSEQ_1.Seg j) d).2 y hy)]; exact hd⟩
  have hcond' : SETWISEO.isHavingAUnity F D ∨
      (FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_2.constSeq i d) ∧
       FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_2.constSeq j d)) := by
    rw [FINSEQ_2.constSeq_len hi, FINSEQ_2.constSeq_len hj]
    exact hcond.symm
  rw [FINSEQ_2.th123 hi hj d]
  exact FINSOP_1.th5 hD hF hi_of hj_of hassoc hcond'

/-- `SETWOP_2:27` — `F "**" ((i * j) |-> d) = F "**" (j |-> (F "**" (i |-> d)))`. -/
theorem th27 {D F i j d : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j) (hd : d ∈ D)
    (_hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hcond : (FUNCT_3.one ≤ᵉ i ∧ FUNCT_3.one ≤ᵉ j) ∨ SETWISEO.isHavingAUnity F D) :
    FINSOP_1.foldOp D F (FINSEQ_2.constSeq (i *ᶜ j) d) =
      FINSOP_1.foldOp D F (FINSEQ_2.constSeq j (FINSOP_1.foldOp D F (FINSEQ_2.constSeq i d))) := by
  have hi_of : FINSEQ_1.isFinSequenceOf D (FINSEQ_2.constSeq i d) :=
    ⟨FINSEQ_2.constSeq_isFinSequence hi d, fun y hy => by
      rw [(TARSKI.def1 _ _).mp ((FUNCOP_1.th13 (FINSEQ_1.Seg i) d).2 y hy)]; exact hd⟩
  have ha_mem : FINSOP_1.foldOp D F (FINSEQ_2.constSeq i d) ∈ D := by
    refine FINSOP_1.foldOp_mem hD hF hi_of ?_
    rw [FINSEQ_2.constSeq_len hi]
    exact hcond.symm.imp_right (fun h => h.1)
  have hconst_of : ∀ k, ORDINAL1.isNatural k →
      FINSEQ_1.isFinSequenceOf D (FINSEQ_2.constSeq k (FINSOP_1.foldOp D F (FINSEQ_2.constSeq i d))) :=
    fun k hk => ⟨FINSEQ_2.constSeq_isFinSequence hk _, fun y hy => by
      rw [(TARSKI.def1 _ _).mp ((FUNCOP_1.th13 (FINSEQ_1.Seg k) _).2 y hy)]; exact ha_mem⟩
  rcases hcond with ⟨h1i, h1j⟩ | hu
  · have hind : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n →
        FINSOP_1.foldOp D F (FINSEQ_2.constSeq (i *ᶜ n) d) =
          FINSOP_1.foldOp D F (FINSEQ_2.constSeq n (FINSOP_1.foldOp D F (FINSEQ_2.constSeq i d))) := by
      refine NAT_1.sch_NatInd (fun n => FUNCT_3.one ≤ᵉ n →
          FINSOP_1.foldOp D F (FINSEQ_2.constSeq (i *ᶜ n) d) =
            FINSOP_1.foldOp D F (FINSEQ_2.constSeq n (FINSOP_1.foldOp D F (FINSEQ_2.constSeq i d))))
        (fun h => absurd rfl (ne_zero_of_one_le zero_isNatural h))
        (fun n hn ih _ => by
          by_cases hn0 : n = ∅
          · subst hn0
            rw [nat_zero_add one_isNatural, nat_mul_one hi, FINSEQ_2.th59, FINSOP_1.th11 hD hF ha_mem]
          · have h1n : FUNCT_3.one ≤ᵉ n := one_le_of_ne_zero hn hn0
            have hin : ORDINAL1.isNatural (i *ᶜ n) := nat_mul_isNatural hi hn
            have h1in : FUNCT_3.one ≤ᵉ i *ᶜ n := by
              have hne : i *ᶜ n ≠ ∅ := fun h0 => by
                rcases XCMPLX_1.th6 (nat_isComplex hi) (nat_isComplex hn) h0 with h | h
                · exact ne_zero_of_one_le hi h1i h
                · exact hn0 h
              exact one_le_of_ne_zero hin hne
            rw [nat_mul_add_one hi hn, th26 hD hF hin hi hd hassoc (Or.inl ⟨h1in, h1i⟩),
                ih h1n, FINSEQ_2.th60 hn]
            exact (FINSOP_1.th4 hD hF (hconst_of n hn) ha_mem
              (Or.inr (by rw [FINSEQ_2.constSeq_len hn]; exact h1n))).symm)
    exact hind j hj h1j
  · refine NAT_1.sch_NatInd (fun n =>
        FINSOP_1.foldOp D F (FINSEQ_2.constSeq (i *ᶜ n) d) =
          FINSOP_1.foldOp D F (FINSEQ_2.constSeq n (FINSOP_1.foldOp D F (FINSEQ_2.constSeq i d))))
      (by rw [nat_mul_zero hi, FINSEQ_2.th58, FINSEQ_2.th58])
      (fun n hn ih => by
        rw [nat_mul_add_one hi hn, th26 hD hF (nat_mul_isNatural hi hn) hi hd hassoc (Or.inr hu),
            ih, FINSEQ_2.th60 hn]
        exact (FINSOP_1.th4 hD hF (hconst_of n hn) ha_mem (Or.inl hu)).symm)
      j hj

/-- `SETWOP_2:28` (`Th28`) — Homomorphism preservation of `foldOp`. -/
theorem th28 {D E F H h p : TarskiSet.{u}} (hD : D ≠ ∅) (hE : E ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hH : BINOP_1.isBinOp H E)
    (hh : FUNCT_2.isFunctionOf h D E) (hp : FINSEQ_1.isFinSequenceOf D p)
    (huF : SETWISEO.isHavingAUnity F D) (huH : SETWISEO.isHavingAUnity H E)
    (hhe : FUNCT_1.apply h (SETWISEO.unity F D) = SETWISEO.unity H E)
    (hhom : ∀ d1 d2, d1 ∈ D → d2 ∈ D →
      FUNCT_1.apply h (BINOP_1.apply2 F d1 d2) =
        BINOP_1.apply2 H (FUNCT_1.apply h d1) (FUNCT_1.apply h d2)) :
    FUNCT_1.apply h (FINSOP_1.foldOp D F p) = FINSOP_1.foldOp E H (RELAT_1.comp p h) := by
  have hind : ∀ n, ORDINAL1.isNatural n → ∀ q, FINSEQ_1.isFinSequenceOf D q →
      FINSEQ_1.len q = n →
      FUNCT_1.apply h (FINSOP_1.foldOp D F q) = FINSOP_1.foldOp E H (RELAT_1.comp q h) := by
    refine NAT_1.sch_NatInd (fun n => ∀ q, FINSEQ_1.isFinSequenceOf D q → FINSEQ_1.len q = n →
        FUNCT_1.apply h (FINSOP_1.foldOp D F q) = FINSOP_1.foldOp E H (RELAT_1.comp q h))
      (fun q hq hlen => by
        have hqe : q = ∅ := finSeqOf_empty hq hlen
        subst hqe
        have hce : RELAT_1.comp (∅ : TarskiSet.{u}) h = ∅ := eq_of_mem fun z => ⟨fun hz => by
          obtain ⟨a, c, rfl⟩ := (FUNCT_1.comp_isFunction hq.1.1 hh.1.1).1 z hz
          obtain ⟨b, hab, _⟩ := (RELAT_1.def8 _ _ a c).mp hz
          exact ((XBOOLE_0.empty_iff _).mp hab).elim, fun hz => ((XBOOLE_0.empty_iff _).mp hz).elim⟩
        rw [hce, FINSOP_1.th10 hD hF huF, FINSOP_1.th10 hE hH huH, hhe])
      (fun n hn ih q hq hlen => by
        have h1q : FUNCT_3.one ≤ᵉ FINSEQ_1.len q := by
          rw [hlen, XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex one_isNatural)]
          exact nat_le_add_right one_isNatural hn
        obtain ⟨q', d, hq'of, hd, hqlen, hqeq⟩ := finSeq_split_last hq h1q
        have hq'n : FINSEQ_1.len q' = n := by
          have h1 : FINSEQ_1.len q' +ᶜ FUNCT_3.one = n +ᶜ FUNCT_3.one := hqlen.symm.trans hlen
          have ha := (XREAL_1.th6 (nat_isReal (FINSEQ_1.len_isNatural hq'of.1)) (nat_isReal hn) (nat_isReal one_isNatural)).mpr
            (by rw [h1]; exact nat_le_refl (NAT_1.add_isNatural hn one_isNatural))
          have hb := (XREAL_1.th6 (nat_isReal hn) (nat_isReal (FINSEQ_1.len_isNatural hq'of.1)) (nat_isReal one_isNatural)).mpr
            (by rw [← h1]; exact nat_le_refl (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hq'of.1) one_isNatural))
          exact nat_le_antisymm (FINSEQ_1.len_isNatural hq'of.1) hn ha hb
        have ⟨hcq', _⟩ := comp_finSeqOf hE hh hq'of
        rw [hqeq, FINSOP_1.th4 hD hF hq'of hd (Or.inl huF),
            hhom _ _ (FINSOP_1.foldOp_mem hD hF hq'of (Or.inl huF)) hd,
            ih q' hq'of hq'n,
            comp_concat hE hh hq'of ⟨FINSEQ_1.singletonSeq_isFinSequence d, by rw [((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence d)).mp rfl).2]; exact fun x hx => (TARSKI.def1 _ _).mp hx ▸ hd⟩,
            comp_singleton hE hh hd,
            FINSOP_1.th4 hE hH hcq' (funOf_apply_mem hE hh hd) (Or.inl huH)])
  exact hind (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hp.1) p hp rfl

/-- `SETWOP_2:29` — Distributive unary operation commutes with `foldOp`. -/
theorem th29 {D F u p : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hu_op : BINOP_1.isUnOp u D) (hp : FINSEQ_1.isFinSequenceOf D p)
    (hu : SETWISEO.isHavingAUnity F D)
    (hue : FUNCT_1.apply u (SETWISEO.unity F D) = SETWISEO.unity F D)
    (hdist : BINOP_1.is_unOp_distributive_wrt u F D) :
    FUNCT_1.apply u (FINSOP_1.foldOp D F p) = FINSOP_1.foldOp D F (RELAT_1.comp p u) :=
  th28 hD hD hF hF hu_op hp hu hu hue (fun d1 d2 h1 h2 => hdist d1 d2 (el hD h1) (el hD h2))

/-- `SETWOP_2:30` — `G[;](d, id D)` commutes with `foldOp`. -/
theorem th30 {D F G d p : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hG : BINOP_1.isBinOp G D) (hd : d ∈ D) (hp : FINSEQ_1.isFinSequenceOf D p)
    (hassoc : BINOP_1.isAssociative F D) (hu : SETWISEO.isHavingAUnity F D)
    (hinv : FINSEQOP.isHavingAnInverseOp D F) (hdist : BINOP_1.is_distributive_wrt G F D) :
    FUNCT_1.apply (FUNCOP_1.appliedLeft G d (RELAT_1.id D)) (FINSOP_1.foldOp D F p) =
      FINSOP_1.foldOp D F (RELAT_1.comp p (FUNCOP_1.appliedLeft G d (RELAT_1.id D))) :=
  th29 hD hF (appliedLeft_isFunctionOf hD hG hd (id_isFunctionOf D)) hp hu
    (FINSEQOP.th69 hD hF hG hassoc hu hinv hdist hd)
    (FINSEQOP.th54 hD hF hG hdist hd rfl)

/-- `SETWOP_2:31` — `the_inverseOp_wrt F` commutes with `foldOp`. -/
theorem th31 {D F p : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hp : FINSEQ_1.isFinSequenceOf D p)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hu : SETWISEO.isHavingAUnity F D) (hinv : FINSEQOP.isHavingAnInverseOp D F) :
    FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) (FINSOP_1.foldOp D F p) =
      FINSOP_1.foldOp D F (RELAT_1.comp p (FINSEQOP.theInverseOpWrt D F)) :=
  th29 hD hF (FINSEQOP.theInverseOpWrt_isUnOp hinv) hp hu
    (FINSEQOP.th61 hD hF hu hassoc hinv)
    (FINSEQOP.th63 hD hF hu hassoc hcomm hinv)

/-- `SETWOP_2:32` (`Th32`) — Interchange law for `foldOp` on equal-length finite sequences. -/
theorem th32 {D F G e p q : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D q)
    (_hcomm : BINOP_1.isCommutative F D) (_hassoc : BINOP_1.isAssociative F D)
    (hu : SETWISEO.isHavingAUnity F D) (he : e = SETWISEO.unity F D)
    (hGe : BINOP_1.apply2 G e e = e)
    (hinter : ∀ d1 d2 d3 d4, d1 ∈ D → d2 ∈ D → d3 ∈ D → d4 ∈ D →
      BINOP_1.apply2 F (BINOP_1.apply2 G d1 d2) (BINOP_1.apply2 G d3 d4) =
        BINOP_1.apply2 G (BINOP_1.apply2 F d1 d3) (BINOP_1.apply2 F d2 d4))
    (hlen : FINSEQ_1.len p = FINSEQ_1.len q) :
    BINOP_1.apply2 G (FINSOP_1.foldOp D F p) (FINSOP_1.foldOp D F q) =
      FINSOP_1.foldOp D F (FUNCOP_1.applied G p q) := by
  subst he
  have hind : ∀ n, ORDINAL1.isNatural n → ∀ p1 q1,
      FINSEQ_1.isFinSequenceOf D p1 → FINSEQ_1.isFinSequenceOf D q1 →
      FINSEQ_1.len p1 = n → FINSEQ_1.len q1 = n →
      BINOP_1.apply2 G (FINSOP_1.foldOp D F p1) (FINSOP_1.foldOp D F q1) =
        FINSOP_1.foldOp D F (FUNCOP_1.applied G p1 q1) := by
    refine NAT_1.sch_NatInd (fun n => ∀ p1 q1,
        FINSEQ_1.isFinSequenceOf D p1 → FINSEQ_1.isFinSequenceOf D q1 →
        FINSEQ_1.len p1 = n → FINSEQ_1.len q1 = n →
        BINOP_1.apply2 G (FINSOP_1.foldOp D F p1) (FINSOP_1.foldOp D F q1) =
          FINSOP_1.foldOp D F (FUNCOP_1.applied G p1 q1))
      (fun p1 q1 hp1 hq1 hl1 hl2 => by
        have hp1e : p1 = ∅ := finSeqOf_empty hp1 hl1
        have hq1e : q1 = ∅ := finSeqOf_empty hq1 hl2
        subst hp1e; subst hq1e
        have ⟨haof, halen⟩ := applied_finSeqOf hD hG hp1 hq1 rfl
        have hae : FUNCOP_1.applied G ∅ ∅ = ∅ := finSeqOf_empty haof (halen.trans FINSEQ_1.len_empty)
        rw [hae, FINSOP_1.th10 hD hF hu, hGe])
      (fun n hn ih p1 q1 hp1 hq1 hl1 hl2 => by
        have h1p : FUNCT_3.one ≤ᵉ FINSEQ_1.len p1 := by
          rw [hl1, XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex one_isNatural)]
          exact nat_le_add_right one_isNatural hn
        have h1q : FUNCT_3.one ≤ᵉ FINSEQ_1.len q1 := by
          rw [hl2, XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex one_isNatural)]
          exact nat_le_add_right one_isNatural hn
        obtain ⟨p', a, hp'of, ha, hplen, hpeq⟩ := finSeq_split_last hp1 h1p
        obtain ⟨q', b, hq'of, hb, hqlen, hqeq⟩ := finSeq_split_last hq1 h1q
        have hp'n : FINSEQ_1.len p' = n := by
          have h1 : FINSEQ_1.len p' +ᶜ FUNCT_3.one = n +ᶜ FUNCT_3.one := hplen.symm.trans hl1
          exact nat_le_antisymm (FINSEQ_1.len_isNatural hp'of.1) hn
            ((XREAL_1.th6 (nat_isReal (FINSEQ_1.len_isNatural hp'of.1)) (nat_isReal hn) (nat_isReal one_isNatural)).mpr
              (by rw [h1]; exact nat_le_refl (NAT_1.add_isNatural hn one_isNatural)))
            ((XREAL_1.th6 (nat_isReal hn) (nat_isReal (FINSEQ_1.len_isNatural hp'of.1)) (nat_isReal one_isNatural)).mpr
              (by rw [← h1]; exact nat_le_refl (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp'of.1) one_isNatural)))
        have hq'n : FINSEQ_1.len q' = n := by
          have h1 : FINSEQ_1.len q' +ᶜ FUNCT_3.one = n +ᶜ FUNCT_3.one := hqlen.symm.trans hl2
          exact nat_le_antisymm (FINSEQ_1.len_isNatural hq'of.1) hn
            ((XREAL_1.th6 (nat_isReal (FINSEQ_1.len_isNatural hq'of.1)) (nat_isReal hn) (nat_isReal one_isNatural)).mpr
              (by rw [h1]; exact nat_le_refl (NAT_1.add_isNatural hn one_isNatural)))
            ((XREAL_1.th6 (nat_isReal hn) (nat_isReal (FINSEQ_1.len_isNatural hq'of.1)) (nat_isReal one_isNatural)).mpr
              (by rw [← h1]; exact nat_le_refl (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hq'of.1) one_isNatural)))
        have ⟨haof, _⟩ := applied_finSeqOf hD hG hp'of hq'of (hp'n.trans hq'n.symm)
        rw [hpeq, hqeq,
            FINSOP_1.th4 hD hF hp'of ha (Or.inl hu),
            FINSOP_1.th4 hD hF hq'of hb (Or.inl hu),
            applied_concat_singleton hD hG hp'of hq'of (hp'n.trans hq'n.symm) ha hb,
            FINSOP_1.th4 hD hF haof (binOp_apply2_mem hD hG ha hb) (Or.inl hu),
            ← ih p' q' hp'of hq'of hp'n hq'n]
        exact (hinter _ _ _ _
          (FINSOP_1.foldOp_mem hD hF hp'of (Or.inl hu))
          (FINSOP_1.foldOp_mem hD hF hq'of (Or.inl hu)) ha hb).symm)
  exact hind (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hp.1) p q hp hq rfl hlen.symm

/-- `SETWOP_2:33` (`Th33`) — Interchange law for `foldOp` on `i`-tuples. -/
theorem th33 {D F G e i T1 T2 : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hT1 : FINSEQ_2.isTupleOf i D T1) (hT2 : FINSEQ_2.isTupleOf i D T2)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hu : SETWISEO.isHavingAUnity F D) (he : e = SETWISEO.unity F D)
    (hGe : BINOP_1.apply2 G e e = e)
    (hinter : ∀ d1 d2 d3 d4, d1 ∈ D → d2 ∈ D → d3 ∈ D → d4 ∈ D →
      BINOP_1.apply2 F (BINOP_1.apply2 G d1 d2) (BINOP_1.apply2 G d3 d4) =
        BINOP_1.apply2 G (BINOP_1.apply2 F d1 d3) (BINOP_1.apply2 F d2 d4)) :
    BINOP_1.apply2 G (FINSOP_1.foldOp D F T1) (FINSOP_1.foldOp D F T2) =
      FINSOP_1.foldOp D F (FUNCOP_1.applied G T1 T2) :=
  th32 hD hF hG hT1.1 hT2.1 hcomm hassoc hu he hGe hinter (hT1.2.trans hT2.2.symm)

/-- `SETWOP_2:34` (`Th34`) — `F.(F "**" p, F "**" q) = F "**" (F.:(p, q))` for equal-length sequences. -/
theorem th34 {D F p q : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D q)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hu : SETWISEO.isHavingAUnity F D) (hlen : FINSEQ_1.len p = FINSEQ_1.len q) :
    BINOP_1.apply2 F (FINSOP_1.foldOp D F p) (FINSOP_1.foldOp D F q) =
      FINSOP_1.foldOp D F (FUNCOP_1.applied F p q) :=
  th32 hD hF hF hp hq hcomm hassoc hu rfl
    ((SETWISEO.unity_spec hu).1 _ (SETWISEO.unity_isElement hu))
    (fun d1 d2 d3 d4 h1 h2 h3 h4 => by
      have h12 := binOp_apply2_mem hD hF h1 h2
      have h13 := binOp_apply2_mem hD hF h1 h3
      calc BINOP_1.apply2 F (BINOP_1.apply2 F d1 d2) (BINOP_1.apply2 F d3 d4)
          = BINOP_1.apply2 F (BINOP_1.apply2 F (BINOP_1.apply2 F d1 d2) d3) d4 :=
            hassoc _ _ _ (el hD h12) (el hD h3) (el hD h4)
        _ = BINOP_1.apply2 F (BINOP_1.apply2 F d1 (BINOP_1.apply2 F d2 d3)) d4 := by
            rw [← hassoc _ _ _ (el hD h1) (el hD h2) (el hD h3)]
        _ = BINOP_1.apply2 F (BINOP_1.apply2 F d1 (BINOP_1.apply2 F d3 d2)) d4 := by
            rw [hcomm _ _ (el hD h2) (el hD h3)]
        _ = BINOP_1.apply2 F (BINOP_1.apply2 F (BINOP_1.apply2 F d1 d3) d2) d4 := by
            rw [hassoc _ _ _ (el hD h1) (el hD h3) (el hD h2)]
        _ = BINOP_1.apply2 F (BINOP_1.apply2 F d1 d3) (BINOP_1.apply2 F d2 d4) :=
            (hassoc _ _ _ (el hD h13) (el hD h2) (el hD h4)).symm)
    hlen

/-- SETWOP_2:35 (Th35) — F.(F "**" T1, F "**" T2) = F "**" (F.:(T1, T2)) for i-tuples. -/
theorem th35 {D F i T1 T2 : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hT1 : FINSEQ_2.isTupleOf i D T1) (hT2 : FINSEQ_2.isTupleOf i D T2)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hu : SETWISEO.isHavingAUnity F D) :
    BINOP_1.apply2 F (FINSOP_1.foldOp D F T1) (FINSOP_1.foldOp D F T2) =
      FINSOP_1.foldOp D F (FUNCOP_1.applied F T1 T2) :=
  th34 hD hF hT1.1 hT2.1 hcomm hassoc hu (hT1.2.trans hT2.2.symm)

/-- SETWOP_2:36 — F "**" (i |-> F.(d1, d2)) = F.(F "**" (i |-> d1), F "**" (i |-> d2)). -/
theorem th36 {D F i d1 d2 : TarskiSet.{u}} (hD : D ≠ ∅) (hF : BINOP_1.isBinOp F D)
    (hi : ORDINAL1.isNatural i) (hd1 : d1 ∈ D) (hd2 : d2 ∈ D)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hu : SETWISEO.isHavingAUnity F D) :
    FINSOP_1.foldOp D F (FINSEQ_2.constSeq i (BINOP_1.apply2 F d1 d2)) =
      BINOP_1.apply2 F (FINSOP_1.foldOp D F (FINSEQ_2.constSeq i d1))
                       (FINSOP_1.foldOp D F (FINSEQ_2.constSeq i d2)) := by
  have h1 : FINSEQ_1.isFinSequenceOf D (FINSEQ_2.constSeq i d1) :=
    ⟨FINSEQ_2.constSeq_isFinSequence hi d1, fun y hy => by
      rw [(TARSKI.def1 _ _).mp ((FUNCOP_1.th13 (FINSEQ_1.Seg i) d1).2 y hy)]; exact hd1⟩
  have h2 : FINSEQ_1.isFinSequenceOf D (FINSEQ_2.constSeq i d2) :=
    ⟨FINSEQ_2.constSeq_isFinSequence hi d2, fun y hy => by
      rw [(TARSKI.def1 _ _).mp ((FUNCOP_1.th13 (FINSEQ_1.Seg i) d2).2 y hy)]; exact hd2⟩
  have h12 : FINSEQ_2.constSeq i (BINOP_1.apply2 F d1 d2) =
      FUNCOP_1.applied F (FINSEQ_2.constSeq i d1) (FINSEQ_2.constSeq i d2) := by
    have hlen12 : FINSEQ_1.len (FINSEQ_2.constSeq i d1) = FINSEQ_1.len (FINSEQ_2.constSeq i d2) :=
      (FINSEQ_2.constSeq_len hi d1).trans (FINSEQ_2.constSeq_len hi d2).symm
    have ⟨haof, halen⟩ := applied_finSeqOf hD hF h1 h2 hlen12
    refine FINSEQ_1.th14 (FINSEQ_2.constSeq_isFinSequence hi _) haof.1
      ((FINSEQ_2.constSeq_len hi _).trans (halen.trans (FINSEQ_2.constSeq_len hi d1)).symm) fun j hjN h1j hjlen => ?_
    have hjS : j ∈ FINSEQ_1.Seg i := (FINSEQ_1.def1 i j).mpr ⟨hjN, h1j, FINSEQ_2.constSeq_len hi _ ▸ hjlen⟩
    have hjA : j ∈ RELAT_1.dom (FUNCOP_1.applied F (FINSEQ_2.constSeq i d1) (FINSEQ_2.constSeq i d2)) := by
      rw [← FINSEQ_1.def3 haof.1, halen, FINSEQ_2.constSeq_len hi d1]; exact hjS
    rw [FUNCOP_1.th22 hF.1.1 h1.1.1 h2.1.1 hjA]
    change FUNCT_1.apply (FUNCOP_1.mapsTo (FINSEQ_1.Seg i) (BINOP_1.apply2 F d1 d2)) j =
      BINOP_1.apply2 F (FUNCT_1.apply (FUNCOP_1.mapsTo (FINSEQ_1.Seg i) d1) j)
                       (FUNCT_1.apply (FUNCOP_1.mapsTo (FINSEQ_1.Seg i) d2) j)
    rw [FUNCOP_1.th7 hjS, FUNCOP_1.th7 hjS, FUNCOP_1.th7 hjS]
  rw [h12]
  exact (th34 hD hF h1 h2 hcomm hassoc hu
    ((FINSEQ_2.constSeq_len hi d1).trans (FINSEQ_2.constSeq_len hi d2).symm)).symm

/-- SETWOP_2:37 — G = F*(id D, the_inverseOp_wrt F) commutes with foldOp on i-tuples. -/
theorem th37 {D F G i T1 T2 : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hT1 : FINSEQ_2.isTupleOf i D T1) (hT2 : FINSEQ_2.isTupleOf i D T2)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hu : SETWISEO.isHavingAUnity F D) (hinv : FINSEQOP.isHavingAnInverseOp D F)
    (hGeq : G = FINSEQOP.binComp F (RELAT_1.id D) (FINSEQOP.theInverseOpWrt D F)) :
    BINOP_1.apply2 G (FINSOP_1.foldOp D F T1) (FINSOP_1.foldOp D F T2) =
      FINSOP_1.foldOp D F (FUNCOP_1.applied G T1 T2) := by
  have huf := FINSEQOP.theInverseOpWrt_isUnOp hinv
  have hGapp : ∀ a b, a ∈ D → b ∈ D →
      BINOP_1.apply2 G a b = BINOP_1.apply2 F a (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) b) :=
    fun a b ha hb => by
      have hdomG : TARSKI.pair a b ∈ RELAT_1.dom (FINSEQOP.binComp F (RELAT_1.id D) (FINSEQOP.theInverseOpWrt D F)) := by
        rw [← hGeq, funOf_dom hD hG]; exact (ZFMISC_1.def2 D D _).mpr ⟨a, b, ha, hb, rfl⟩
      rw [hGeq, FINSEQOP.th77 hF.1.1 hdomG, FUNCT_1.th18 ha]
  have he : SETWISEO.unity F D ∈ D := mem_of_el hD (SETWISEO.unity_isElement hu)
  have hGe : BINOP_1.apply2 G (SETWISEO.unity F D) (SETWISEO.unity F D) = SETWISEO.unity F D := by
    rw [hGapp _ _ he he, FINSEQOP.th61 hD hF hu hassoc hinv]
    exact (SETWISEO.unity_spec hu).1 _ (el hD he)
  have hdist := FINSEQOP.th63 hD hF hu hassoc hcomm hinv
  exact th33 hD hF hG hT1 hT2 hcomm hassoc hu rfl hGe (fun d1 d2 d3 d4 h1 h2 h3 h4 => by
    have hu2 := funOf_apply_mem hD huf h2
    have hu4 := funOf_apply_mem hD huf h4
    have h13 := binOp_apply2_mem hD hF h1 h3
    have h24 := binOp_apply2_mem hD hF h2 h4
    rw [hGapp d1 d2 h1 h2, hGapp d3 d4 h3 h4, hGapp _ _ h13 h24,
        hdist d2 d4 (el hD h2) (el hD h4)]
    have h1u2 := binOp_apply2_mem hD hF h1 hu2
    calc BINOP_1.apply2 F (BINOP_1.apply2 F d1 (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d2))
                          (BINOP_1.apply2 F d3 (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d4))
        = BINOP_1.apply2 F (BINOP_1.apply2 F (BINOP_1.apply2 F d1 (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d2)) d3)
                           (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d4) :=
          hassoc _ _ _ (el hD h1u2) (el hD h3) (el hD hu4)
      _ = BINOP_1.apply2 F (BINOP_1.apply2 F d1 (BINOP_1.apply2 F (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d2) d3))
                           (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d4) := by
          rw [← hassoc _ _ _ (el hD h1) (el hD hu2) (el hD h3)]
      _ = BINOP_1.apply2 F (BINOP_1.apply2 F d1 (BINOP_1.apply2 F d3 (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d2)))
                           (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d4) := by
          rw [hcomm _ _ (el hD hu2) (el hD h3)]
      _ = BINOP_1.apply2 F (BINOP_1.apply2 F (BINOP_1.apply2 F d1 d3) (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d2))
                           (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d4) := by
          rw [hassoc _ _ _ (el hD h1) (el hD h3) (el hD hu2)]
      _ = BINOP_1.apply2 F (BINOP_1.apply2 F d1 d3)
                           (BINOP_1.apply2 F (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d2)
                                             (FUNCT_1.apply (FINSEQOP.theInverseOpWrt D F) d4)) :=
          (hassoc _ _ _ (el hD h13) (el hD hu2) (el hD hu4)).symm)

/-- SETWOP_2:38 (Th38) — Left distributivity over foldOp. -/
theorem th38 {D F G d e p : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hd : d ∈ D) (hp : FINSEQ_1.isFinSequenceOf D p)
    (_hcomm : BINOP_1.isCommutative F D) (_hassoc : BINOP_1.isAssociative F D)
    (hu : SETWISEO.isHavingAUnity F D) (he : e = SETWISEO.unity F D)
    (hdist : BINOP_1.is_distributive_wrt G F D) (hGde : BINOP_1.apply2 G d e = e) :
    BINOP_1.apply2 G d (FINSOP_1.foldOp D F p) =
      FINSOP_1.foldOp D F (FUNCOP_1.appliedLeft G d p) := by
  subst he
  have h1 : BINOP_1.apply2 G d (FINSOP_1.foldOp D F p) =
      FUNCT_1.apply (FUNCOP_1.appliedLeft G d (RELAT_1.id D)) (FINSOP_1.foldOp D F p) := by
    have hfm := FINSOP_1.foldOp_mem hD hF hp (Or.inl hu)
    rw [appliedLeft_apply hD hG hd (id_isFunctionOf D) hfm, FUNCT_1.th18 hfm]
  have h2 : RELAT_1.comp p (FUNCOP_1.appliedLeft G d (RELAT_1.id D)) =
      FUNCOP_1.appliedLeft G d p := by
    have huf := appliedLeft_isFunctionOf hD hG hd (id_isFunctionOf D)
    have ⟨hcp, hcp_len⟩ := comp_finSeqOf hD huf hp
    have hfn : FUNCT_1.isFunction (FUNCOP_1.appliedLeft G d p) := FUNCOP_1.appliedLeft_isFunction hG.1.1 hp.1.1
    have hdom : RELAT_1.dom (FUNCOP_1.appliedLeft G d p) = RELAT_1.dom p := by
      rw [FUNCOP_1.th31, applied_dom_eq hD hG (FUNCOP_1.mapsTo_isFunction _ _) hp.1.1
            (fun y hy => (TARSKI.def1 _ _).mp ((FUNCOP_1.th13 _ _).2 y hy) ▸ hd) hp.2,
          (FUNCOP_1.th13 _ _).1]
      exact eq_of_mem fun x => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
    have hdom_c : RELAT_1.dom (RELAT_1.comp p (FUNCOP_1.appliedLeft G d (RELAT_1.id D))) = RELAT_1.dom p := by
      rw [← FINSEQ_1.def3 hcp.1, hcp_len, FINSEQ_1.def3 hp.1]
    refine FUNCT_1.th2 hcp.1.1 hfn (hdom_c.trans hdom.symm) fun x hx => ?_
    have hxp : x ∈ RELAT_1.dom p := hdom_c ▸ hx
    rw [FUNCT_1.th13 hp.1.1.2 huf.1.1.2 hxp,
        appliedLeft_apply hD hG hd (id_isFunctionOf D) (finSeq_apply_mem hp hxp),
        FUNCT_1.th18 (finSeq_apply_mem hp hxp),
        FUNCOP_1.th32 hG.1.1 hp.1.1 (hdom.symm ▸ hxp)]
  rw [h1, ← h2]
  have hue : FUNCT_1.apply (FUNCOP_1.appliedLeft G d (RELAT_1.id D)) (SETWISEO.unity F D) = SETWISEO.unity F D := by
    have heD := mem_of_el hD (SETWISEO.unity_isElement hu)
    rw [appliedLeft_apply hD hG hd (id_isFunctionOf D) heD, FUNCT_1.th18 heD, hGde]
  exact th29 hD hF (appliedLeft_isFunctionOf hD hG hd (id_isFunctionOf D)) hp hu hue
    (FINSEQOP.th54 hD hF hG hdist hd rfl)

/-- SETWOP_2:39 (Th39) — Right distributivity over foldOp. -/
theorem th39 {D F G d e p : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hd : d ∈ D) (hp : FINSEQ_1.isFinSequenceOf D p)
    (_hcomm : BINOP_1.isCommutative F D) (_hassoc : BINOP_1.isAssociative F D)
    (hu : SETWISEO.isHavingAUnity F D) (he : e = SETWISEO.unity F D)
    (hdist : BINOP_1.is_distributive_wrt G F D) (hGed : BINOP_1.apply2 G e d = e) :
    BINOP_1.apply2 G (FINSOP_1.foldOp D F p) d =
      FINSOP_1.foldOp D F (FUNCOP_1.appliedRight G p d) := by
  subst he
  have h1 : BINOP_1.apply2 G (FINSOP_1.foldOp D F p) d =
      FUNCT_1.apply (FUNCOP_1.appliedRight G (RELAT_1.id D) d) (FINSOP_1.foldOp D F p) := by
    have hfm := FINSOP_1.foldOp_mem hD hF hp (Or.inl hu)
    rw [appliedRight_apply hD hG (id_isFunctionOf D) hd hfm, FUNCT_1.th18 hfm]
  have h2 : RELAT_1.comp p (FUNCOP_1.appliedRight G (RELAT_1.id D) d) =
      FUNCOP_1.appliedRight G p d := by
    have huf := appliedRight_isFunctionOf hD hG (id_isFunctionOf D) hd
    have ⟨hcp, hcp_len⟩ := comp_finSeqOf hD huf hp
    have hfn : FUNCT_1.isFunction (FUNCOP_1.appliedRight G p d) := FUNCOP_1.appliedRight_isFunction hG.1.1 hp.1.1
    have hdom : RELAT_1.dom (FUNCOP_1.appliedRight G p d) = RELAT_1.dom p := by
      rw [FUNCOP_1.th26, applied_dom_eq hD hG hp.1.1 (FUNCOP_1.mapsTo_isFunction _ _)
            hp.2 (fun y hy => (TARSKI.def1 _ _).mp ((FUNCOP_1.th13 _ _).2 y hy) ▸ hd),
          (FUNCOP_1.th13 _ _).1]
      exact eq_of_mem fun x => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
    have hdom_c : RELAT_1.dom (RELAT_1.comp p (FUNCOP_1.appliedRight G (RELAT_1.id D) d)) = RELAT_1.dom p := by
      rw [← FINSEQ_1.def3 hcp.1, hcp_len, FINSEQ_1.def3 hp.1]
    refine FUNCT_1.th2 hcp.1.1 hfn (hdom_c.trans hdom.symm) fun x hx => ?_
    have hxp : x ∈ RELAT_1.dom p := hdom_c ▸ hx
    rw [FUNCT_1.th13 hp.1.1.2 huf.1.1.2 hxp,
        appliedRight_apply hD hG (id_isFunctionOf D) hd (finSeq_apply_mem hp hxp),
        FUNCT_1.th18 (finSeq_apply_mem hp hxp),
        FUNCOP_1.th27 hG.1.1 hp.1.1 (hdom.symm ▸ hxp)]
  rw [h1, ← h2]
  have hue : FUNCT_1.apply (FUNCOP_1.appliedRight G (RELAT_1.id D) d) (SETWISEO.unity F D) = SETWISEO.unity F D := by
    have heD := mem_of_el hD (SETWISEO.unity_isElement hu)
    rw [appliedRight_apply hD hG (id_isFunctionOf D) hd heD, FUNCT_1.th18 heD, hGed]
  exact th29 hD hF (appliedRight_isFunctionOf hD hG (id_isFunctionOf D) hd) hp hu hue
    (FINSEQOP.th55 hD hF hG hdist hd rfl)

/-- SETWOP_2:40 — Left distributivity over foldOp when F has an inverse operation. -/
theorem th40 {D F G d p : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hd : d ∈ D) (hp : FINSEQ_1.isFinSequenceOf D p)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hu : SETWISEO.isHavingAUnity F D) (hinv : FINSEQOP.isHavingAnInverseOp D F)
    (hdist : BINOP_1.is_distributive_wrt G F D) :
    BINOP_1.apply2 G d (FINSOP_1.foldOp D F p) =
      FINSOP_1.foldOp D F (FUNCOP_1.appliedLeft G d p) :=
  th38 hD hF hG hd hp hcomm hassoc hu rfl hdist
    (FINSEQOP.th66 hD hF hG hassoc hu hinv hdist rfl d hd).2

/-- SETWOP_2:41 — Right distributivity over foldOp when F has an inverse operation. -/
theorem th41 {D F G d p : TarskiSet.{u}} (hD : D ≠ ∅)
    (hF : BINOP_1.isBinOp F D) (hG : BINOP_1.isBinOp G D)
    (hd : d ∈ D) (hp : FINSEQ_1.isFinSequenceOf D p)
    (hcomm : BINOP_1.isCommutative F D) (hassoc : BINOP_1.isAssociative F D)
    (hu : SETWISEO.isHavingAUnity F D) (hinv : FINSEQOP.isHavingAnInverseOp D F)
    (hdist : BINOP_1.is_distributive_wrt G F D) :
    BINOP_1.apply2 G (FINSOP_1.foldOp D F p) d =
      FINSOP_1.foldOp D F (FUNCOP_1.appliedRight G p d) :=
  th39 hD hF hG hd hp hcomm hassoc hu rfl hdist
    (FINSEQOP.th66 hD hF hG hassoc hu hinv hdist rfl d hd).1

end SETWOP_2
