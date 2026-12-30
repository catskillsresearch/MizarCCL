module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ENUMSET1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.FINSET_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.SETFAM_1
public import MizarCCL.EQREL_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3

@[expose] public section

/-!
# FINSEQ_4 — Pigeon Hole Principle

Translation of `vendor/mml/finseq_4.miz` (Wojciech A. Trybulec, 1990).

- All 89 active numbered theorems (`th1`–`th76`, `th78`, `th80`–`th91`; `th77`, `th79` canceled in MML).
- All 8 definitions (`isOneToOneAt` `def1`, `justOnceValues` `def2`, `invAt` `f <- y` `def3`,
  `indexOf` `x..p` `def4`, `prefixBefore` `p -| x` `def5`, `suffixAfter` `p |-- x` `def6`,
  `quadSeq` `<*x1,x2,x3,x4*>` `def7`, `quintSeq` `<*x1,x2,x3,x4,x5*>` `def8`).
- Both schemes (`sch_Sch1`, `sch_PiLambdaD`).
-/

namespace FINSEQ_4

universe u

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Local helpers -/

private theorem eq_of_mem {X Y : TarskiSet.{u}} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  XBOOLE_0.def10.mpr ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

private theorem eq_of_sub {X Y : TarskiSet.{u}} (h1 : X ⊆ Y) (h2 : Y ⊆ X) : X = Y :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem nonempty_ex {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) : ∃ x, x ∈ X :=
  Classical.byContradiction fun hall =>
    h (eq_of_mem fun x => ⟨fun hx => (hall ⟨x, hx⟩).elim, fun hx => ((XBOOLE_0.empty_iff x).mp hx).elim⟩)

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

private theorem num2_isNatural : ORDINAL1.isNatural (CARD_1.num2 : TarskiSet.{u}) := num_succ_isNatural (one_eq_num1 ▸ one_isNatural)
private theorem num3_isNatural : ORDINAL1.isNatural (CARD_1.num3 : TarskiSet.{u}) := num_succ_isNatural num2_isNatural
private theorem num4_isNatural : ORDINAL1.isNatural (CARD_1.num4 : TarskiSet.{u}) := num_succ_isNatural num3_isNatural
private theorem num5_isNatural : ORDINAL1.isNatural (CARD_1.num5 : TarskiSet.{u}) := num_succ_isNatural num4_isNatural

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

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨zero_le_nat one_isNatural, fun h => by
    have hm : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 _ _).mpr rfl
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

private theorem nat_add_left_cancel {a b c : TarskiSet.{u}} (ha : ORDINAL1.isNatural a)
    (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c) (h : a +ᶜ b = a +ᶜ c) : b = c := by
  have h1 : b +ᶜ a ≤ᵉ c +ᶜ a := by
    rw [XCMPLX_0.add_comm (nat_isComplex hb) (nat_isComplex ha), XCMPLX_0.add_comm (nat_isComplex hc) (nat_isComplex ha), h]
    exact nat_le_refl (NAT_1.add_isNatural ha hc)
  have h2 : c +ᶜ a ≤ᵉ b +ᶜ a := by
    rw [XCMPLX_0.add_comm (nat_isComplex hb) (nat_isComplex ha), XCMPLX_0.add_comm (nat_isComplex hc) (nat_isComplex ha), h]
    exact nat_le_refl (NAT_1.add_isNatural ha hc)
  exact nat_le_antisymm hb hc
    ((XREAL_1.th6 (nat_isReal hb) (nat_isReal hc) (nat_isReal ha)).mpr h1)
    ((XREAL_1.th6 (nat_isReal hc) (nat_isReal hb) (nat_isReal ha)).mpr h2)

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

private theorem mem_seg_isNatural {n k : TarskiSet.{u}} (hk : k ∈ FINSEQ_1.Seg n) : ORDINAL1.isNatural k :=
  ((FINSEQ_1.def1 n k).mp hk).1

private theorem finSeq_eq_of_len_apply {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hlen : FINSEQ_1.len p = FINSEQ_1.len q)
    (hval : ∀ k, k ∈ FINSEQ_1.Seg (FINSEQ_1.len p) → FUNCT_1.apply p k = FUNCT_1.apply q k) :
    p = q :=
  FUNCT_1.th2 hp.1 hq.1 ((FINSEQ_3.th29 hp hq).mp hlen) fun k hk => hval k ((FINSEQ_1.def3 hp) ▸ hk)

private theorem empty_of_len_zero {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (h : FINSEQ_1.len p = ∅) : p = ∅ := by
  have hd : RELAT_1.dom p = ∅ :=
    ((FINSEQ_3.th29 hp FINSEQ_1.empty_isFinSequence).mp (h.trans FINSEQ_1.len_empty.symm)).trans RELAT_1.th38.1
  exact RELAT_1.th41 hp.1.1 (Or.inl hd)

private theorem len_singleton (x : TarskiSet.{u}) : FINSEQ_1.len (FINSEQ_1.singletonSeq x) = FUNCT_3.one :=
  ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).1

private theorem apply_singleton (x : TarskiSet.{u}) : FUNCT_1.apply (FINSEQ_1.singletonSeq x) FUNCT_3.one = x :=
  ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2

private theorem card_eq_one_iff {A : TarskiSet.{u}} :
    CARD_1.card A = CARD_1.num1 ↔ ∃ x, A = TARSKI.singleton x := by
  constructor
  · intro hc
    have hne : A ≠ ∅ := fun h0 => by
      rw [h0, CARD_1.th27, ← one_eq_num1] at hc; exact zero_lt_one.2 hc
    obtain ⟨x, hxA⟩ := nonempty_ex hne
    refine ⟨x, eq_of_mem fun y => ⟨fun hyA => (TARSKI.def1 x y).mpr ?_, fun hy => (TARSKI.def1 x y).mp hy ▸ hxA⟩⟩
    exact Classical.byContradiction fun hne_xy => by
      have hsub : TARSKI.upair x y ⊆ A := fun z hz => by rcases (TARSKI.def2 x y z).mp hz with rfl | rfl <;> assumption
      have hss : XBOOLE_0.ssubset (TARSKI.singleton x) (TARSKI.upair x y) :=
        ⟨fun z hz => (TARSKI.def2 x y z).mpr (Or.inl ((TARSKI.def1 x z).mp hz)),
         fun heq => by
           have hyS : y ∈ TARSKI.singleton x := heq ▸ (TARSKI.def2 x y y).mpr (Or.inr rfl)
           exact hne_xy ((TARSKI.def1 x y).mp hyS)⟩
      have hlt : CARD_1.card (TARSKI.singleton x) <ᵉ CARD_1.card (TARSKI.upair x y) :=
        (CARD_2.th48 (FINSET_1.singleton_isFinite x) (FINSET_1.upair_isFinite x y) hss).1
      have h1N : ORDINAL1.isNatural CARD_1.num1 := one_eq_num1 ▸ one_isNatural
      have hupN : ORDINAL1.isNatural (CARD_1.card (TARSKI.upair x y)) := by
        obtain ⟨n, hn, heq⟩ := CARD_1.th43 (FINSET_1.upair_isFinite x y)
        exact (((CARD_1.th5 _ n).mp heq).trans ((FINSEQ_1.th55 hn).symm.trans (FINSEQ_1.th57 hn))) ▸ hn
      have hle : CARD_1.card (TARSKI.upair x y) ≤ᵉ CARD_1.card A :=
        (NAT_1.th39 hupN (hc ▸ h1N)).mpr (CARD_1.th11 hsub)
      rw [CARD_1.th30 x] at hlt; rw [hc] at hle
      exact (nat_lt_of_lt_of_le h1N hupN h1N hlt hle).2 rfl
  · rintro ⟨x, rfl⟩; exact CARD_1.th30 x

private theorem mem_invimage_singleton {f x y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    x ∈ RELAT_1.invimage f (TARSKI.singleton y) ↔ x ∈ RELAT_1.dom f ∧ FUNCT_1.apply f x = y := by
  rw [FUNCT_1.def7 hf.2, TARSKI.def1]

private theorem mem_image_singleton {f x y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    y ∈ RELAT_1.image f (TARSKI.singleton x) ↔ x ∈ RELAT_1.dom f ∧ y = FUNCT_1.apply f x := by
  rw [FUNCT_1.def6 hf.2]
  constructor
  · rintro ⟨a, haD, haS, rfl⟩; rw [(TARSKI.def1 x a).mp haS] at haD ⊢; exact ⟨haD, rfl⟩
  · rintro ⟨hxD, rfl⟩; exact ⟨x, hxD, (TARSKI.def1 x x).mpr rfl, rfl⟩

/-! ## `is_one-to-one_at`, `just_once_values`, and `f <- y` (`Def1`–`Def3`, `Th1`–`Th14`) -/

/-- `FINSEQ_4:def 1` — `f is_one-to-one_at x`. -/
def isOneToOneAt (f x : TarskiSet.{u}) : Prop :=
  RELAT_1.invimage f (RELAT_1.image f (TARSKI.singleton x)) = TARSKI.singleton x

/-- `FINSEQ_4:1` (`Th1`) — `f is_one-to-one_at x → x ∈ dom f`. -/
theorem th1 {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h : isOneToOneAt f x) :
    x ∈ RELAT_1.dom f := by
  have hx : x ∈ RELAT_1.invimage f (RELAT_1.image f (TARSKI.singleton x)) :=
    h.symm ▸ (TARSKI.def1 x x).mpr rfl
  exact ((FUNCT_1.def7 hf.2).mp hx).1

/-- `FINSEQ_4:2` (`Th2`) — `f is_one-to-one_at x ↔ x ∈ dom f ∧ f " {f.x} = {x}`. -/
theorem th2 {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isOneToOneAt f x ↔ x ∈ RELAT_1.dom f ∧ RELAT_1.invimage f (TARSKI.singleton (FUNCT_1.apply f x)) = TARSKI.singleton x := by
  constructor
  · intro h
    have hx := th1 hf h
    have him : RELAT_1.image f (TARSKI.singleton x) = TARSKI.singleton (FUNCT_1.apply f x) :=
      eq_of_mem fun y => by rw [mem_image_singleton hf, TARSKI.def1]; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    exact ⟨hx, him ▸ h⟩
  · rintro ⟨hx, hinv⟩
    have him : RELAT_1.image f (TARSKI.singleton x) = TARSKI.singleton (FUNCT_1.apply f x) :=
      eq_of_mem fun y => by rw [mem_image_singleton hf, TARSKI.def1]; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    unfold isOneToOneAt; rw [him]; exact hinv

/-- `FINSEQ_4:3` (`Th3`) — `f is_one-to-one_at x ↔ x ∈ dom f ∧ ∀ z ∈ dom f, x ≠ z → f.x ≠ f.z`. -/
theorem th3 {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isOneToOneAt f x ↔ x ∈ RELAT_1.dom f ∧ ∀ z, z ∈ RELAT_1.dom f → x ≠ z → FUNCT_1.apply f x ≠ FUNCT_1.apply f z := by
  rw [th2 hf]
  constructor
  · rintro ⟨hx, hinv⟩
    refine ⟨hx, fun z hz hne heq => hne ?_⟩
    have hzS : z ∈ TARSKI.singleton x := hinv ▸ (mem_invimage_singleton hf).mpr ⟨hz, heq.symm⟩
    exact ((TARSKI.def1 x z).mp hzS).symm
  · rintro ⟨hx, hall⟩
    refine ⟨hx, eq_of_mem fun z => ?_⟩
    rw [mem_invimage_singleton hf, TARSKI.def1]
    constructor
    · rintro ⟨hz, heq⟩
      exact Classical.byContradiction fun hne => hall z hz (fun h => hne h.symm) heq.symm
    · rintro rfl; exact ⟨hx, rfl⟩

/-- `FINSEQ_4:4` (`Th4`) — `(∀ x ∈ dom f, f is_one-to-one_at x) ↔ f is one-to-one`. -/
theorem th4 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    (∀ x, x ∈ RELAT_1.dom f → isOneToOneAt f x) ↔ FUNCT_1.isOneToOne f := by
  rw [FUNCT_1.def4 f]
  constructor
  · intro hall x1 x2 h1 h2 heq
    exact Classical.byContradiction fun hne => ((th3 hf).mp (hall x1 h1)).2 x2 h2 hne heq
  · intro h11 x hx
    exact (th3 hf).mpr ⟨hx, fun z hz hne heq => hne (h11 x z hx hz heq)⟩

/-- `FINSEQ_4:def 2` — `R just_once_values y`: `card (R " {y}) = 1`. -/
def justOnceValues (R y : TarskiSet.{u}) : Prop :=
  CARD_1.card (RELAT_1.invimage R (TARSKI.singleton y)) = CARD_1.num1

/-- `FINSEQ_4:5` (`Th5`) — `f just_once_values y → y ∈ rng f`. -/
theorem th5 {f y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h : justOnceValues f y) :
    y ∈ RELAT_1.rng f := by
  obtain ⟨x, hx⟩ := card_eq_one_iff.mp h
  have hxm : x ∈ RELAT_1.invimage f (TARSKI.singleton y) := hx.symm ▸ (TARSKI.def1 x x).mpr rfl
  have ⟨hxd, heq⟩ := (mem_invimage_singleton hf).mp hxm
  exact (FUNCT_1.def3 hf.2).mpr ⟨x, hxd, heq.symm⟩

/-- `FINSEQ_4:6` (`Th6`) — `f just_once_values y ↔ ∃ x, {x} = f " {y}`. -/
theorem th6 (f y : TarskiSet.{u}) :
    justOnceValues f y ↔ ∃ x, TARSKI.singleton x = RELAT_1.invimage f (TARSKI.singleton y) := by
  unfold justOnceValues; rw [card_eq_one_iff]
  exact ⟨fun ⟨x, h⟩ => ⟨x, h.symm⟩, fun ⟨x, h⟩ => ⟨x, h.symm⟩⟩

/-- `FINSEQ_4:7` (`Th7`) — `f just_once_values y ↔ ∃ x ∈ dom f, y = f.x ∧ ∀ z ∈ dom f, z ≠ x → f.z ≠ y`. -/
theorem th7 {f y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    justOnceValues f y ↔ ∃ x, x ∈ RELAT_1.dom f ∧ y = FUNCT_1.apply f x ∧
      ∀ z, z ∈ RELAT_1.dom f → z ≠ x → FUNCT_1.apply f z ≠ y := by
  rw [th6]
  constructor
  · rintro ⟨x, hx⟩
    have hxm : x ∈ RELAT_1.invimage f (TARSKI.singleton y) := hx ▸ (TARSKI.def1 x x).mpr rfl
    have ⟨hxd, heq⟩ := (mem_invimage_singleton hf).mp hxm
    refine ⟨x, hxd, heq.symm, fun z hzd hne hfz => hne ?_⟩
    have hzS : z ∈ TARSKI.singleton x := hx.symm ▸ (mem_invimage_singleton hf).mpr ⟨hzd, hfz⟩
    exact (TARSKI.def1 x z).mp hzS
  · rintro ⟨x, hxd, rfl, hall⟩
    refine ⟨x, eq_of_mem fun z => ?_⟩
    rw [TARSKI.def1, mem_invimage_singleton hf]
    exact ⟨fun h => ⟨h ▸ hxd, h ▸ rfl⟩, fun ⟨hzd, hfz⟩ => Classical.byContradiction fun hne => hall z hzd hne hfz⟩

/-- `FINSEQ_4:8` (`Th8`) — `f is one-to-one ↔ ∀ y ∈ rng f, f just_once_values y`. -/
theorem th8 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    FUNCT_1.isOneToOne f ↔ ∀ y, y ∈ RELAT_1.rng f → justOnceValues f y := by
  rw [FUNCT_1.def4 f]
  constructor
  · intro h11 y hy
    obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    exact (th7 hf).mpr ⟨x, hxd, rfl, fun z hzd hne hfz => hne (h11 z x hzd hxd hfz)⟩
  · intro hall x1 x2 h1 h2 heq
    have hy : FUNCT_1.apply f x1 ∈ RELAT_1.rng f := (FUNCT_1.def3 hf.2).mpr ⟨x1, h1, rfl⟩
    obtain ⟨x, _, _, huniq⟩ := (th7 hf).mp (hall _ hy)
    have h1x : x1 = x := Classical.byContradiction fun hne => huniq x1 h1 hne rfl
    have h2x : x2 = x := Classical.byContradiction fun hne => huniq x2 h2 hne heq.symm
    exact h1x.trans h2x.symm

/-- `FINSEQ_4:9` (`Th9`) — `f is_one-to-one_at x ↔ x ∈ dom f ∧ f just_once_values f.x`. -/
theorem th9 {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isOneToOneAt f x ↔ x ∈ RELAT_1.dom f ∧ justOnceValues f (FUNCT_1.apply f x) := by
  rw [th3 hf, th7 hf]
  constructor
  · rintro ⟨hx, hall⟩; exact ⟨hx, x, hx, rfl, fun z hzd hne hfz => hall z hzd (fun h => hne h.symm) hfz.symm⟩
  · rintro ⟨hx, x0, _, heq, hall⟩
    have hxx0 : x = x0 := Classical.byContradiction fun hne => hall x hx hne rfl
    subst hxx0
    exact ⟨hx, fun z hzd hne hfz => hall z hzd (fun h => hne h.symm) hfz.symm⟩

/-- `FINSEQ_4:def 3` — `f <- y`: the unique `x ∈ dom f` with `f.x = y` when `f just_once_values y`. -/
noncomputable def invAt (f y : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable
  if h : ∃ x, x ∈ RELAT_1.dom f ∧ FUNCT_1.apply f x = y then Classical.choose h else ∅

theorem def3 {f y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h : justOnceValues f y) :
    invAt f y ∈ RELAT_1.dom f ∧ FUNCT_1.apply f (invAt f y) = y := by
  obtain ⟨x, hxd, heq, _⟩ := (th7 hf).mp h
  have hex : ∃ x, x ∈ RELAT_1.dom f ∧ FUNCT_1.apply f x = y := ⟨x, hxd, heq.symm⟩
  unfold invAt; rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem def3_unique {f y x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h : justOnceValues f y)
    (hxd : x ∈ RELAT_1.dom f) (hfx : FUNCT_1.apply f x = y) : x = invAt f y := by
  have hd := def3 hf h
  obtain ⟨x0, _, _, hall⟩ := (th7 hf).mp h
  have h1 : x = x0 := Classical.byContradiction fun hne => hall x hxd hne hfx
  have h2 : invAt f y = x0 := Classical.byContradiction fun hne => hall (invAt f y) hd.1 hne hd.2
  exact h1.trans h2.symm

/-- `FINSEQ_4:10` (`Th10`) — `f just_once_values y → Im(f, f <- y) = {y}`. -/
theorem th10 {f y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h : justOnceValues f y) :
    RELAT_1.image f (TARSKI.singleton (invAt f y)) = TARSKI.singleton y := by
  have hd := def3 hf h
  apply eq_of_mem; intro z
  rw [mem_image_singleton hf, TARSKI.def1, hd.2]
  exact ⟨fun h => h.2, fun h => ⟨hd.1, h⟩⟩

/-- `FINSEQ_4:11` (`Th11`) — `f just_once_values y → f " {y} = {f <- y}`. -/
theorem th11 {f y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h : justOnceValues f y) :
    RELAT_1.invimage f (TARSKI.singleton y) = TARSKI.singleton (invAt f y) := by
  have hd := def3 hf h
  apply eq_of_mem; intro x
  rw [mem_invimage_singleton hf, TARSKI.def1]
  exact ⟨fun ⟨hxd, hfx⟩ => def3_unique hf h hxd hfx, fun heq => heq ▸ hd⟩

/-- `FINSEQ_4:12` (`Th12`) — `f is one-to-one ∧ y ∈ rng f → (f").y = f <- y`. -/
theorem th12 {f y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h11 : FUNCT_1.isOneToOne f)
    (hy : y ∈ RELAT_1.rng f) : FUNCT_1.apply (FUNCT_1.inv f) y = invAt f y := by
  have hjo := (th8 hf).mp h11 y hy
  have hd := def3 hf hjo
  have hinv := (FUNCT_1.th34 hf h11 hd.1).1
  rw [hd.2] at hinv
  exact hinv

/-- `FINSEQ_4:13` (`Th13`) — `f is_one-to-one_at x → f <- (f.x) = x`. -/
theorem th13 {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h : isOneToOneAt f x) :
    invAt f (FUNCT_1.apply f x) = x := by
  have ⟨hx, hjo⟩ := (th9 hf).mp h
  exact (def3_unique hf hjo hx rfl).symm

/-- `FINSEQ_4:14` (`Th14`) — `f just_once_values y → f is_one-to-one_at (f <- y)`. -/
theorem th14 {f y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h : justOnceValues f y) :
    isOneToOneAt f (invAt f y) := by
  have hd := def3 hf h
  exact (th9 hf).mpr ⟨hd.1, hd.2.symm ▸ h⟩

/-! ## `p/.i` on FinSequences and `x..p` (`Def4`, `Th15`–`Th32`) -/

/-- `FINSEQ_4:15` (`Th15`) — `1 ≤ i ∧ i ≤ len P → P/.i = P.i`. -/
theorem th15 {P i : TarskiSet.{u}} (_hP : FINSEQ_1.isFinSequence P) (_hi : ORDINAL1.isNatural i)
    (_h1 : FUNCT_3.one ≤ᵉ i) (_h2 : i ≤ᵉ FINSEQ_1.len P) :
    PARTFUN1.apply_at P i = FUNCT_1.apply P i := rfl

/-- `FINSEQ_4:16` (`Th16`) — `<*d*>/.1 = d`. -/
theorem th16 (d : TarskiSet.{u}) :
    PARTFUN1.apply_at (FINSEQ_1.singletonSeq d) FUNCT_3.one = d := apply_singleton d

/-- `FINSEQ_4:17` (`Th17`) — `<*d1, d2*>/.1 = d1 ∧ <*d1, d2*>/.2 = d2`. -/
theorem th17 (d1 d2 : TarskiSet.{u}) :
    PARTFUN1.apply_at (FINSEQ_1.pairSeq d1 d2) FUNCT_3.one = d1 ∧
    PARTFUN1.apply_at (FINSEQ_1.pairSeq d1 d2) CARD_1.num2 = d2 :=
  ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence d1 d2)).mp rfl).2

/-- `FINSEQ_4:18` (`Th18`) — `<*d1, d2, d3*>/.1 = d1 ∧ <*d1, d2, d3*>/.2 = d2 ∧ <*d1, d2, d3*>/.3 = d3`. -/
theorem th18 (d1 d2 d3 : TarskiSet.{u}) :
    PARTFUN1.apply_at (FINSEQ_1.tripleSeq d1 d2 d3) FUNCT_3.one = d1 ∧
    PARTFUN1.apply_at (FINSEQ_1.tripleSeq d1 d2 d3) CARD_1.num2 = d2 ∧
    PARTFUN1.apply_at (FINSEQ_1.tripleSeq d1 d2 d3) CARD_1.num3 = d3 :=
  ((FINSEQ_1.th45 (FINSEQ_1.tripleSeq_isFinSequence d1 d2 d3)).mp rfl).2

/-- `FINSEQ_4:def 4` — `x..p = Sgm(p " {x}).1` (least index `k ∈ dom p` with `p.k = x`). -/
noncomputable def indexOf (x p : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.invimage p (TARSKI.singleton x))) FUNCT_3.one

private theorem invimage_sub_seg {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    RELAT_1.invimage p (TARSKI.singleton x) ⊆ FINSEQ_1.Seg (FINSEQ_1.len p) := fun _ hk =>
  (FINSEQ_1.def3 hp) ▸ ((FUNCT_1.def7 hp.1.2).mp hk).1

theorem def4_isNatural {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    ORDINAL1.isNatural (indexOf x p) := by
  have hS := FINSEQ_1.def13 (X := RELAT_1.invimage p (TARSKI.singleton x)) ⟨FINSEQ_1.len p, FINSEQ_1.len_isNatural hp, invimage_sub_seg (x := x) hp⟩
  by_cases h1 : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.Sgm (RELAT_1.invimage p (TARSKI.singleton x)))
  · exact (ORDINAL1.def12 _).mpr (hS.1.2 _ ((FUNCT_1.def3 hS.1.1.1.2).mpr ⟨FUNCT_3.one, h1, rfl⟩))
  · unfold indexOf; rw [(FUNCT_1.def2 (f := _) (x := FUNCT_3.one)).2 h1]; exact zero_isNatural

private theorem sgm_invimage_one_mem {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hx : x ∈ RELAT_1.rng p) :
    FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.Sgm (RELAT_1.invimage p (TARSKI.singleton x))) := by
  have hS := FINSEQ_1.def13 (X := RELAT_1.invimage p (TARSKI.singleton x)) ⟨FINSEQ_1.len p, FINSEQ_1.len_isNatural hp, invimage_sub_seg (x := x) hp⟩
  obtain ⟨k, hkd, hkx⟩ := (FUNCT_1.def3 hp.1.2).mp hx
  have hkI : k ∈ RELAT_1.invimage p (TARSKI.singleton x) := (mem_invimage_singleton hp.1).mpr ⟨hkd, hkx.symm⟩
  have hne : FINSEQ_1.len (FINSEQ_1.Sgm (RELAT_1.invimage p (TARSKI.singleton x))) ≠ ∅ := fun h0 => by
    have hq0 := empty_of_len_zero hS.1.1 h0
    rw [← hS.2.1, hq0, RELAT_1.th38.2] at hkI
    exact (XBOOLE_0.empty_iff k).mp hkI
  rcases NAT_1.th6 (FINSEQ_1.len_isNatural hS.1.1) with h0 | ⟨m, hm, hl⟩
  · exact (hne h0).elim
  · refine (FINSEQ_3.th25 hS.1.1 one_isNatural).mpr ⟨nat_le_refl one_isNatural, ?_⟩
    rw [hl, XCMPLX_0.add_comm (nat_isComplex hm) (nat_isComplex one_isNatural)]
    exact nat_le_add_right one_isNatural hm

/-- `FINSEQ_4:23` (`Th23`) — `x ∈ rng p → x..p ∈ p " {x}`. -/
theorem th23 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.rng p) :
    indexOf x p ∈ RELAT_1.invimage p (TARSKI.singleton x) := by
  have hS := FINSEQ_1.def13 (X := RELAT_1.invimage p (TARSKI.singleton x)) ⟨FINSEQ_1.len p, FINSEQ_1.len_isNatural hp, invimage_sub_seg (x := x) hp⟩
  rw [← hS.2.1]
  exact (FUNCT_1.def3 hS.1.1.1.2).mpr ⟨FUNCT_3.one, sgm_invimage_one_mem hp hx, rfl⟩

/-- `FINSEQ_4:19` (`Th19`) — `x ∈ rng p → p.(x..p) = x`. -/
theorem th19 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.rng p) :
    FUNCT_1.apply p (indexOf x p) = x :=
  ((mem_invimage_singleton hp.1).mp (th23 hp hx)).2

/-- `FINSEQ_4:20` (`Th20`) — `x ∈ rng p → x..p ∈ dom p`. -/
theorem th20 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.rng p) :
    indexOf x p ∈ RELAT_1.dom p :=
  ((mem_invimage_singleton hp.1).mp (th23 hp hx)).1

/-- `FINSEQ_4:21` (`Th21`) — `x ∈ rng p → 1 ≤ x..p ∧ x..p ≤ len p`. -/
theorem th21 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.rng p) :
    FUNCT_3.one ≤ᵉ indexOf x p ∧ indexOf x p ≤ᵉ FINSEQ_1.len p :=
  (FINSEQ_3.th25 hp (def4_isNatural (x := x) hp)).mp (th20 hp hx)

/-- `FINSEQ_4:22` (`Th22`) — `x ∈ rng p → x..p - 1 ∈ NAT ∧ len p - x..p ∈ NAT`. -/
theorem th22 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.rng p) :
    ORDINAL1.isNatural (indexOf x p -ᶜ FUNCT_3.one) ∧
    ORDINAL1.isNatural (FINSEQ_1.len p -ᶜ indexOf x p) :=
  have ⟨h1, h2⟩ := th21 hp hx
  ⟨nat_sub_isNatural (def4_isNatural (x := x) hp) one_isNatural h1,
   nat_sub_isNatural (FINSEQ_1.len_isNatural hp) (def4_isNatural (x := x) hp) h2⟩

/-- `FINSEQ_4:24` (`Th24`) — `k ∈ dom p ∧ k < x..p → p.k ≠ x`. -/
theorem th24 {p x k : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hk : ORDINAL1.isNatural k)
    (hkd : k ∈ RELAT_1.dom p) (hlt : k <ᵉ indexOf x p) : FUNCT_1.apply p k ≠ x := by
  intro hpk
  have hx : x ∈ RELAT_1.rng p := (FUNCT_1.def3 hp.1.2).mpr ⟨k, hkd, hpk.symm⟩
  have hS := FINSEQ_1.def13 (X := RELAT_1.invimage p (TARSKI.singleton x)) ⟨FINSEQ_1.len p, FINSEQ_1.len_isNatural hp, invimage_sub_seg (x := x) hp⟩
  have hkI : k ∈ RELAT_1.rng (FINSEQ_1.Sgm (RELAT_1.invimage p (TARSKI.singleton x))) :=
    hS.2.1.symm ▸ (mem_invimage_singleton hp.1).mpr ⟨hkd, hpk⟩
  obtain ⟨j, hjD, hjk⟩ := (FUNCT_1.def3 hS.1.1.1.2).mp hkI
  have hjN := mem_seg_isNatural ((FINSEQ_1.def3 hS.1.1) ▸ hjD)
  have ⟨h1j, hjlen⟩ := (FINSEQ_3.th25 hS.1.1 hjN).mp hjD
  by_cases hj1 : j = FUNCT_3.one
  · rw [hj1] at hjk; exact hlt.2 hjk
  · have hlt_v := hS.2.2 FUNCT_3.one j (indexOf x p) k one_isNatural hjN (def4_isNatural (x := x) hp) hk
      (nat_le_refl one_isNatural) ⟨h1j, fun h => hj1 h.symm⟩ hjlen rfl hjk
    exact (nat_lt_of_lt_of_le hk (def4_isNatural (x := x) hp) hk hlt hlt_v.1).2 rfl

/-- `FINSEQ_4:25` (`Th25`) — `p just_once_values x → p <- x = x..p`. -/
theorem th25 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (h : justOnceValues p x) :
    invAt p x = indexOf x p := by
  have hx := th5 hp.1 h
  exact (def3_unique hp.1 h (th20 hp hx) (th19 hp hx)).symm

/-- `FINSEQ_4:26` (`Th26`) — `p just_once_values x → ∀ k ∈ dom p, k ≠ x..p → p.k ≠ x`. -/
theorem th26 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (h : justOnceValues p x) :
    ∀ k, k ∈ RELAT_1.dom p → k ≠ indexOf x p → FUNCT_1.apply p k ≠ x := by
  intro k hkd hne hpk
  exact hne ((def3_unique hp.1 h hkd hpk).trans (th25 hp h))

/-- `FINSEQ_4:27` (`Th27`) — `x ∈ rng p ∧ (∀ k ∈ dom p, k ≠ x..p → p.k ≠ x) → p just_once_values x`. -/
theorem th27 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.rng p)
    (hall : ∀ k, k ∈ RELAT_1.dom p → k ≠ indexOf x p → FUNCT_1.apply p k ≠ x) :
    justOnceValues p x :=
  (th7 hp.1).mpr ⟨indexOf x p, th20 hp hx, (th19 hp hx).symm, hall⟩

/-- `FINSEQ_4:28` (`Th28`) — `p just_once_values x ↔ x ∈ rng p ∧ {x..p} = p " {x}`. -/
theorem th28 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    justOnceValues p x ↔ x ∈ RELAT_1.rng p ∧ TARSKI.singleton (indexOf x p) = RELAT_1.invimage p (TARSKI.singleton x) := by
  constructor
  · intro h; exact ⟨th5 hp.1 h, (th25 hp h) ▸ (th11 hp.1 h).symm⟩
  · rintro ⟨_, heq⟩; exact (th6 p x).mpr ⟨indexOf x p, heq⟩

/-- `FINSEQ_4:29` (`Th29`) — `p is one-to-one ∧ x ∈ rng p → {x..p} = p " {x}`. -/
theorem th29 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (h11 : FUNCT_1.isOneToOne p)
    (hx : x ∈ RELAT_1.rng p) :
    TARSKI.singleton (indexOf x p) = RELAT_1.invimage p (TARSKI.singleton x) :=
  ((th28 hp).mp ((th8 hp.1).mp h11 x hx)).2

/-- `FINSEQ_4:30` (`Th30`) — `p just_once_values x ↔ len (p - {x}) = len p - 1`. -/
theorem th30 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    justOnceValues p x ↔ FINSEQ_1.len (FINSEQ_3.subseqDiff p (TARSKI.singleton x)) = FINSEQ_1.len p -ᶜ FUNCT_3.one := by
  have h59 := FINSEQ_3.th59 (A := TARSKI.singleton x) hp
  -- FINSEQ_3.th59 gives len (p - {x}) = len p - card (p " {x})!
  have hcardN : ORDINAL1.isNatural (CARD_1.card (RELAT_1.invimage p (TARSKI.singleton x))) := by
    have hsub := invimage_sub_seg (x := x) hp
    have hfin := FINSET_1.subset_isFinite hsub (FINSEQ_1.seg_isFinite (FINSEQ_1.len_isNatural hp))
    obtain ⟨n, hn, heq⟩ := CARD_1.th43 hfin
    exact (((CARD_1.th5 _ n).mp heq).trans ((FINSEQ_1.th55 hn).symm.trans (FINSEQ_1.th57 hn))) ▸ hn
  have hle : CARD_1.card (RELAT_1.invimage p (TARSKI.singleton x)) ≤ᵉ FINSEQ_1.len p := by
    have hsub := invimage_sub_seg (x := x) hp
    have h1 := CARD_1.th11 hsub
    rw [FINSEQ_1.th57 (FINSEQ_1.len_isNatural hp)] at h1
    exact (NAT_1.th39 hcardN (FINSEQ_1.len_isNatural hp)).mpr h1
  unfold justOnceValues
  rw [h59, ← one_eq_num1]
  constructor
  · intro hc; rw [hc]
  · intro hlen
    have hp_ne : FINSEQ_1.len p ≠ ∅ := by
      intro h0
      have hsub := invimage_sub_seg (x := x) hp
      rw [h0] at hlen
      have hc0 : CARD_1.card (RELAT_1.invimage p (TARSKI.singleton x)) = ∅ :=
        nat_le_antisymm hcardN zero_isNatural (h0 ▸ hle) (zero_le_nat hcardN)
      rw [hc0] at hlen
      -- 0 - 0 = 0 - 1 => 0 = -1, impossible
      have h1 := congrArg (fun t => t +ᶜ FUNCT_3.one) hlen
      have hL : (∅ : TarskiSet.{u}) -ᶜ ∅ = ∅ := nat_sub_eq_of_add zero_isNatural zero_isNatural zero_isNatural (nat_add_zero zero_isNatural).symm
      rw [hL, nat_zero_add one_isNatural, (XCMPLX_1.th27 (nat_isComplex zero_isNatural) (nat_isComplex one_isNatural)).symm] at h1
      exact zero_lt_one.2 h1.symm
    have h1le : FUNCT_3.one ≤ᵉ FINSEQ_1.len p := by
      rcases NAT_1.th6 (FINSEQ_1.len_isNatural hp) with h0 | ⟨m, hm, hl⟩
      · exact (hp_ne h0).elim
      · rw [hl, XCMPLX_0.add_comm (nat_isComplex hm) (nat_isComplex one_isNatural)]
        exact nat_le_add_right one_isNatural hm
    have h1 := congrArg (fun t => t +ᶜ CARD_1.card (RELAT_1.invimage p (TARSKI.singleton x))) hlen
    rw [nat_sub_add_cancel (FINSEQ_1.len_isNatural hp) hcardN hle] at h1
    have h2 : (FINSEQ_1.len p -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = (FINSEQ_1.len p -ᶜ FUNCT_3.one) +ᶜ CARD_1.card (RELAT_1.invimage p (TARSKI.singleton x)) :=
      (nat_sub_add_cancel (FINSEQ_1.len_isNatural hp) one_isNatural h1le).trans h1
    exact (nat_add_left_cancel (nat_sub_isNatural (FINSEQ_1.len_isNatural hp) one_isNatural h1le) one_isNatural hcardN h2).symm

/-- `FINSEQ_4:31` (`Th31`) — `p just_once_values x → (p - {x}) = Del(p, x..p)` pointwise. -/
theorem th31 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (h : justOnceValues p x) :
    ∀ k, ORDINAL1.isNatural k → k ∈ RELAT_1.dom (FINSEQ_3.subseqDiff p (TARSKI.singleton x)) →
      (k <ᵉ indexOf x p → FUNCT_1.apply (FINSEQ_3.subseqDiff p (TARSKI.singleton x)) k = FUNCT_1.apply p k) ∧
      (indexOf x p ≤ᵉ k → FUNCT_1.apply (FINSEQ_3.subseqDiff p (TARSKI.singleton x)) k = FUNCT_1.apply p (k +ᶜ FUNCT_3.one)) := by
  have hx := th5 hp.1 h
  have hinv := ((th28 hp).mp h).2
  have hdel_eq : FINSEQ_3.subseqDiff p (TARSKI.singleton x) = FINSEQ_3.Del p (indexOf x p) := by
    unfold FINSEQ_3.subseqDiff FINSEQ_3.Del
    rw [hinv]
  rw [hdel_eq]
  have hlenN := FINSEQ_1.len_isNatural hp
  have hxN := def4_isNatural (x := x) hp
  have hxd := th20 hp hx
  have ⟨h1x, hxle⟩ := th21 hp hx
  have h1p : FUNCT_3.one ≤ᵉ FINSEQ_1.len p := nat_le_trans one_isNatural hxN hlenN h1x hxle
  obtain ⟨m, hmN, hmlen⟩ := NAT_1.th10 one_isNatural hlenN h1p
  rw [XCMPLX_0.add_comm (nat_isComplex one_isNatural) (nat_isComplex hmN)] at hmlen
  have hdel_len : FINSEQ_1.len (FINSEQ_3.Del p (indexOf x p)) = m := FINSEQ_3.th109 hp hmN hmlen hxd
  intro k hk hkd
  have hkm : k ≤ᵉ m := hdel_len ▸ ((FINSEQ_3.th25 (FINSEQ_3.del_isFinSequence hp) hk).mp hkd).2
  exact ⟨fun hlt => FINSEQ_3.th110 hp hk hxN hlt, fun hle => FINSEQ_3.th111 hp hk hmN hxN hmlen hxd hle hkm⟩

/-- `FINSEQ_4:32` (`Th32`) — For one-to-one `p` and `x ∈ rng p`, iff-version of `Th31`. -/
theorem th32 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (h11 : FUNCT_1.isOneToOne p)
    (hx : x ∈ RELAT_1.rng p) :
    ∀ k, ORDINAL1.isNatural k → k ∈ RELAT_1.dom (FINSEQ_3.subseqDiff p (TARSKI.singleton x)) →
      (FUNCT_1.apply (FINSEQ_3.subseqDiff p (TARSKI.singleton x)) k = FUNCT_1.apply p k ↔ k <ᵉ indexOf x p) ∧
      (FUNCT_1.apply (FINSEQ_3.subseqDiff p (TARSKI.singleton x)) k = FUNCT_1.apply p (k +ᶜ FUNCT_3.one) ↔ indexOf x p ≤ᵉ k) := by
  have hjo := (th8 hp.1).mp h11 x hx
  have h31 := th31 hp hjo
  have hlenN := FINSEQ_1.len_isNatural hp
  have hxN := def4_isNatural (x := x) hp
  have ⟨h1x, hxle⟩ := th21 hp hx
  have h1p : FUNCT_3.one ≤ᵉ FINSEQ_1.len p := nat_le_trans one_isNatural hxN hlenN h1x hxle
  obtain ⟨m, hmN, hmlen⟩ := NAT_1.th10 one_isNatural hlenN h1p
  rw [XCMPLX_0.add_comm (nat_isComplex one_isNatural) (nat_isComplex hmN)] at hmlen
  have hinv := ((th28 hp).mp hjo).2
  have hdel_eq : FINSEQ_3.subseqDiff p (TARSKI.singleton x) = FINSEQ_3.Del p (indexOf x p) := by
    unfold FINSEQ_3.subseqDiff FINSEQ_3.Del; rw [hinv]
  have hlen_sub : FINSEQ_1.len (FINSEQ_3.subseqDiff p (TARSKI.singleton x)) = m :=
    hdel_eq ▸ FINSEQ_3.th109 hp hmN hmlen (th20 hp hx)
  intro k hk hkd
  have ⟨h1k, hkm⟩ := (FINSEQ_3.th25 (FINSEQ_3.subseqDiff_isFinSequence (A := TARSKI.singleton x) hp) hk).mp hkd
  rw [hlen_sub] at hkm
  have hkd_p : k ∈ RELAT_1.dom p := (FINSEQ_3.th25 hp hk).mpr
    ⟨h1k, nat_le_trans hk hmN hlenN hkm (hmlen ▸ nat_le_add_right hmN one_isNatural)⟩
  have hk1d_p : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := (FINSEQ_3.th25 hp (NAT_1.add_isNatural hk one_isNatural)).mpr
    ⟨by rw [XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex one_isNatural)]; exact nat_le_add_right one_isNatural hk,
     hmlen ▸ XREAL_1.th7 (nat_isReal hk) (nat_isReal hmN) (nat_isReal one_isNatural) (nat_isReal one_isNatural) hkm (nat_le_refl one_isNatural)⟩
  constructor
  · refine ⟨fun heq => ?_, (h31 k hk hkd).1⟩
    rcases nat_le_total hk hxN with hle | hle
    · by_cases hkeq : k = indexOf x p
      · exfalso
        have h2 := (h31 k hk hkd).2 (hkeq.symm ▸ nat_le_refl hxN)
        have hsame := (FUNCT_1.def4 p).mp h11 k (k +ᶜ FUNCT_3.one) hkd_p hk1d_p (heq.symm.trans h2)
        exact (nat_lt_add_one hk).2 hsame
      · exact ⟨hle, hkeq⟩
    · exfalso
      have h2 := (h31 k hk hkd).2 hle
      have hsame := (FUNCT_1.def4 p).mp h11 k (k +ᶜ FUNCT_3.one) hkd_p hk1d_p (heq.symm.trans h2)
      exact (nat_lt_add_one hk).2 hsame
  · refine ⟨fun heq => ?_, (h31 k hk hkd).2⟩
    rcases nat_le_total hxN hk with hle | hle
    · exact hle
    · by_cases hkeq : k = indexOf x p
      · exact hkeq.symm ▸ nat_le_refl hxN
      · exfalso
        have h1 := (h31 k hk hkd).1 ⟨hle, hkeq⟩
        have hsame := (FUNCT_1.def4 p).mp h11 k (k +ᶜ FUNCT_3.one) hkd_p hk1d_p (h1.symm.trans heq)
        exact (nat_lt_add_one hk).2 hsame

/-! ## `p -| x` and `p |-- x` (`Def5`–`Def6`, `Th33`–`Th57`) -/

/-- `FINSEQ_4:def 5` — `p -| x = p | Seg (x..p - 1)`. -/
noncomputable def prefixBefore (p x : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSEQ_1.cut p (indexOf x p -ᶜ FUNCT_3.one)

/-- `FINSEQ_4:33` (`Th33`) — `x ∈ rng p ∧ n = x..p - 1 → p | Seg n = p -| x`. -/
theorem th33 {p x n : TarskiSet.{u}} (_hx : x ∈ RELAT_1.rng p) (hn : n = indexOf x p -ᶜ FUNCT_3.one) :
    FINSEQ_1.cut p n = prefixBefore p x := hn ▸ rfl

theorem prefixBefore_isFinSequence {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.rng p) :
    FINSEQ_1.isFinSequence (prefixBefore p x) :=
  FINSEQ_1.cut_isFinSequence hp (th22 hp hx).1

/-- `FINSEQ_4:34` (`Th34`) — `x ∈ rng p → len (p -| x) = x..p - 1`. -/
theorem th34 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.rng p) :
    FINSEQ_1.len (prefixBefore p x) = indexOf x p -ᶜ FUNCT_3.one := by
  have hxN := def4_isNatural (x := x) hp
  have hmN := (th22 hp hx).1
  have ⟨h1x, hxle⟩ := th21 hp hx
  have hle : indexOf x p -ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len p :=
    nat_le_trans hmN hxN (FINSEQ_1.len_isNatural hp)
      (by
        have h := nat_le_add_right hmN one_isNatural
        rwa [nat_sub_add_cancel hxN one_isNatural h1x] at h) hxle
  exact FINSEQ_1.th59 hp hmN hle

/-- `FINSEQ_4:35` (`Th35`) — `x ∈ rng p ∧ n = x..p - 1 → dom (p -| x) = Seg n`. -/
theorem th35 {p x n : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.rng p)
    (hn : n = indexOf x p -ᶜ FUNCT_3.one) :
    RELAT_1.dom (prefixBefore p x) = FINSEQ_1.Seg n := by
  rw [← FINSEQ_1.def3 (prefixBefore_isFinSequence hp hx), th34 hp hx, hn]

/-- `FINSEQ_4:36` (`Th36`) — `x ∈ rng p ∧ k ∈ dom (p -| x) → p.k = (p -| x).k`. -/
theorem th36 {p x k : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.rng p)
    (hk : k ∈ RELAT_1.dom (prefixBefore p x)) :
    FUNCT_1.apply p k = FUNCT_1.apply (prefixBefore p x) k := by
  have hkS : k ∈ FINSEQ_1.Seg (indexOf x p -ᶜ FUNCT_3.one) := (th35 hp hx rfl) ▸ hk
  exact (FUNCT_1.th49 hp.1.2 hkS).symm

/-- `FINSEQ_4:37` (`Th37`) — `x ∈ rng p → x ∉ rng (p -| x)`. -/
theorem th37 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.rng p) :
    x ∉ RELAT_1.rng (prefixBefore p x) := by
  intro hmem
  have hpf := prefixBefore_isFinSequence hp hx
  obtain ⟨k, hkd, hkx⟩ := (FUNCT_1.def3 hpf.1.2).mp hmem
  have hkS : k ∈ FINSEQ_1.Seg (indexOf x p -ᶜ FUNCT_3.one) := (th35 hp hx rfl) ▸ hkd
  have hkN := mem_seg_isNatural hkS
  have ⟨h1k, hkle⟩ := (FINSEQ_1.th1 hkN).mp hkS
  have hxN := def4_isNatural (x := x) hp
  have hmN := (th22 hp hx).1
  have ⟨h1x, hxle⟩ := th21 hp hx
  have hklt : k <ᵉ indexOf x p := by
    have hlt := nat_lt_of_le_of_lt hkN hmN hxN hkle
      (by have h := nat_lt_add_one hmN; rwa [nat_sub_add_cancel hxN one_isNatural h1x] at h)
    exact hlt
  have hkd_p : k ∈ RELAT_1.dom p := (FINSEQ_3.th25 hp hkN).mpr
    ⟨h1k, nat_le_trans hkN hxN (FINSEQ_1.len_isNatural hp) hklt.1 hxle⟩
  exact th24 hp hkN hkd_p hklt ((th36 hp hx hkd).trans hkx.symm)

/-- `FINSEQ_4:38` (`Th38`) — `x ∈ rng p → rng (p -| x) misses {x}`. -/
theorem th38 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.rng p) :
    XBOOLE_0.misses (RELAT_1.rng (prefixBefore p x)) (TARSKI.singleton x) := by
  apply eq_of_mem; intro y
  rw [XBOOLE_0.def4, TARSKI.def1]
  exact ⟨fun ⟨hy, hyx⟩ => (th37 hp hx (hyx ▸ hy)).elim, fun h => ((XBOOLE_0.empty_iff y).mp h).elim⟩

/-- `FINSEQ_4:39` (`Th39`) — `x ∈ rng p → rng (p -| x) ⊆ rng p`. -/
theorem th39 {p x : TarskiSet.{u}} (_hx : x ∈ RELAT_1.rng p) :
    RELAT_1.rng (prefixBefore p x) ⊆ RELAT_1.rng p :=
  RELAT_1.th70

/-- `FINSEQ_4:40` (`Th40`) — `x ∈ rng p → (x..p = 1 ↔ p -| x = ∅)`. -/
theorem th40 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.rng p) :
    indexOf x p = FUNCT_3.one ↔ prefixBefore p x = ∅ := by
  have hpf := prefixBefore_isFinSequence hp hx
  have hxN := def4_isNatural (x := x) hp
  have ⟨h1x, _⟩ := th21 hp hx
  constructor
  · intro h1
    have hl : FINSEQ_1.len (prefixBefore p x) = ∅ := by
      rw [th34 hp hx, h1]; exact nat_sub_eq_of_add one_isNatural zero_isNatural one_isNatural (nat_zero_add one_isNatural).symm
    exact empty_of_len_zero hpf hl
  · intro h0
    have hl : indexOf x p -ᶜ FUNCT_3.one = ∅ := by rw [← th34 hp hx, h0, FINSEQ_1.len_empty]
    have h1 := nat_sub_add_cancel hxN one_isNatural h1x
    rw [hl, nat_zero_add one_isNatural] at h1
    exact h1.symm

/-- `FINSEQ_4:41` (`Th41`) — `x ∈ rng p ∧ p is FinSequence of D → p -| x is FinSequence of D`. -/
theorem th41 {D p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf D p) (hx : x ∈ RELAT_1.rng p) :
    FINSEQ_1.isFinSequenceOf D (prefixBefore p x) :=
  ⟨prefixBefore_isFinSequence hp.1 hx, XBOOLE_1.th1 (th39 hx) hp.2⟩

/-- `FINSEQ_4:def 6` — `p |-- x`: suffix of `p` strictly after `x..p`. -/
noncomputable def suffixAfter (p x : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (FINSEQ_1.Seg (FINSEQ_1.len p -ᶜ indexOf x p))
    (fun k => FUNCT_1.apply p (k +ᶜ indexOf x p)))

theorem suffixAfter_isFinSequence {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.rng p) :
    FINSEQ_1.isFinSequence (suffixAfter p x) :=
  let h := Classical.choose_spec (FUNCT_1.sch_Lambda (FINSEQ_1.Seg (FINSEQ_1.len p -ᶜ indexOf x p))
    (fun k => FUNCT_1.apply p (k +ᶜ indexOf x p)))
  ⟨h.1, FINSEQ_1.len p -ᶜ indexOf x p, (th22 hp hx).2, h.2.1⟩

theorem def6 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.rng p) :
    FINSEQ_1.len (suffixAfter p x) = FINSEQ_1.len p -ᶜ indexOf x p ∧
    ∀ k, k ∈ RELAT_1.dom (suffixAfter p x) →
      FUNCT_1.apply (suffixAfter p x) k = FUNCT_1.apply p (k +ᶜ indexOf x p) := by
  have h := Classical.choose_spec (FUNCT_1.sch_Lambda (FINSEQ_1.Seg (FINSEQ_1.len p -ᶜ indexOf x p))
    (fun k => FUNCT_1.apply p (k +ᶜ indexOf x p)))
  have hsf := suffixAfter_isFinSequence hp hx
  exact ⟨FINSEQ_1.th6 (FINSEQ_1.len_isNatural hsf) (th22 hp hx).2 ((FINSEQ_1.def3 hsf).trans h.2.1),
         fun k hk => h.2.2 k (h.2.1 ▸ hk)⟩

/-- `FINSEQ_4:42` (`Th42`) — `x ∈ rng p ∧ n = len p - x..p → dom (p |-- x) = Seg n`. -/
theorem th42 {p x n : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.rng p)
    (hn : n = FINSEQ_1.len p -ᶜ indexOf x p) :
    RELAT_1.dom (suffixAfter p x) = FINSEQ_1.Seg n := by
  rw [← FINSEQ_1.def3 (suffixAfter_isFinSequence hp hx), (def6 hp hx).1, hn]

/-- `FINSEQ_4:43` (`Th43`) — `x ∈ rng p ∧ n ∈ dom (p |-- x) → n + x..p ∈ dom p`. -/
theorem th43 {p x n : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.rng p)
    (hn : n ∈ RELAT_1.dom (suffixAfter p x)) :
    n +ᶜ indexOf x p ∈ RELAT_1.dom p := by
  have hnS : n ∈ FINSEQ_1.Seg (FINSEQ_1.len p -ᶜ indexOf x p) := (th42 hp hx rfl) ▸ hn
  have hnN := mem_seg_isNatural hnS
  have ⟨h1n, hnle⟩ := (FINSEQ_1.th1 hnN).mp hnS
  have hxN := def4_isNatural (x := x) hp
  have ⟨_, hxle⟩ := th21 hp hx
  refine (FINSEQ_3.th25 hp (NAT_1.add_isNatural hnN hxN)).mpr
    ⟨nat_le_trans one_isNatural hnN (NAT_1.add_isNatural hnN hxN) h1n (nat_le_add_right hnN hxN), ?_⟩
  have h1 := XREAL_1.th7 (nat_isReal hnN) (nat_isReal (th22 hp hx).2) (nat_isReal hxN) (nat_isReal hxN) hnle (nat_le_refl hxN)
  rwa [nat_sub_add_cancel (FINSEQ_1.len_isNatural hp) hxN hxle] at h1

/-- `FINSEQ_4:44` (`Th44`) — `x ∈ rng p → rng (p |-- x) ⊆ rng p`. -/
theorem th44 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.rng p) :
    RELAT_1.rng (suffixAfter p x) ⊆ RELAT_1.rng p := by
  intro y hy
  obtain ⟨k, hkd, rfl⟩ := (FUNCT_1.def3 (suffixAfter_isFinSequence hp hx).1.2).mp hy
  rw [(def6 hp hx).2 k hkd]
  exact (FUNCT_1.def3 hp.1.2).mpr ⟨k +ᶜ indexOf x p, th43 hp hx hkd, rfl⟩

/-- `FINSEQ_4:45` (`Th45`) — `p just_once_values x ↔ x ∈ rng p ∧ x ∉ rng (p |-- x)`. -/
theorem th45 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    justOnceValues p x ↔ x ∈ RELAT_1.rng p ∧ x ∉ RELAT_1.rng (suffixAfter p x) := by
  constructor
  · intro h
    have hx := th5 hp.1 h
    refine ⟨hx, fun hmem => ?_⟩
    obtain ⟨k, hkd, hkx⟩ := (FUNCT_1.def3 (suffixAfter_isFinSequence hp hx).1.2).mp hmem
    have hkN := mem_seg_isNatural ((th42 hp hx rfl) ▸ hkd)
    have ⟨h1k, _⟩ := (FINSEQ_1.th1 hkN).mp ((th42 hp hx rfl) ▸ hkd)
    have hxN := def4_isNatural (x := x) hp
    have hne : k +ᶜ indexOf x p ≠ indexOf x p := fun heq => by
      have hk0 : k = ∅ := by
        rw [XCMPLX_0.add_comm (nat_isComplex hkN) (nat_isComplex hxN)] at heq
        exact nat_add_left_cancel hxN hkN zero_isNatural (heq.trans (nat_add_zero hxN).symm)
      exact (nat_lt_of_lt_of_le zero_isNatural one_isNatural zero_isNatural zero_lt_one (hk0 ▸ h1k)).2 rfl
    exact th26 hp h (k +ᶜ indexOf x p) (th43 hp hx hkd) hne ((def6 hp hx).2 k hkd ▸ hkx.symm)
  · rintro ⟨hx, hnot⟩
    refine th27 hp hx fun k hkd hne hpk => ?_
    have hkN := mem_seg_isNatural ((FINSEQ_1.def3 hp) ▸ hkd)
    have hxN := def4_isNatural (x := x) hp
    have ⟨_, hkle⟩ := (FINSEQ_3.th25 hp hkN).mp hkd
    rcases nat_le_total hkN hxN with hkx | hxk
    · exact th24 hp hkN hkd ⟨hkx, hne⟩ hpk
    · obtain ⟨j, hjN, hkj⟩ := NAT_1.th10 hxN hkN hxk
      have hj0 : j ≠ ∅ := fun h0 => hne (by rw [hkj, h0, nat_add_zero hxN])
      have h1j : FUNCT_3.one ≤ᵉ j := by
        rcases NAT_1.th6 hjN with h0 | ⟨j', hj', rfl⟩
        · exact (hj0 h0).elim
        · rw [XCMPLX_0.add_comm (nat_isComplex hj') (nat_isComplex one_isNatural)]; exact nat_le_add_right one_isNatural hj'
      have hjle : j ≤ᵉ FINSEQ_1.len p -ᶜ indexOf x p := by
        have h1 : j +ᶜ indexOf x p ≤ᵉ (FINSEQ_1.len p -ᶜ indexOf x p) +ᶜ indexOf x p := by
          rw [XCMPLX_0.add_comm (nat_isComplex hjN) (nat_isComplex hxN), ← hkj,
              nat_sub_add_cancel (FINSEQ_1.len_isNatural hp) hxN (th21 hp hx).2]
          exact hkle
        exact (XREAL_1.th6 (nat_isReal hjN) (nat_isReal (th22 hp hx).2) (nat_isReal hxN)).mpr h1
      have hjd : j ∈ RELAT_1.dom (suffixAfter p x) := (th42 hp hx rfl).symm ▸ (FINSEQ_1.th1 hjN).mpr ⟨h1j, hjle⟩
      have hval : FUNCT_1.apply (suffixAfter p x) j = x := by
        rw [(def6 hp hx).2 j hjd, XCMPLX_0.add_comm (nat_isComplex hjN) (nat_isComplex hxN), ← hkj, hpk]
      exact hnot ((FUNCT_1.def3 (suffixAfter_isFinSequence hp hx).1.2).mpr ⟨j, hjd, hval.symm⟩)

/-- `FINSEQ_4:46` (`Th46`) — `x ∈ rng p ∧ p is one-to-one → x ∉ rng (p |-- x)`. -/
theorem th46 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (h11 : FUNCT_1.isOneToOne p)
    (hx : x ∈ RELAT_1.rng p) : x ∉ RELAT_1.rng (suffixAfter p x) :=
  ((th45 hp).mp ((th8 hp.1).mp h11 x hx)).2

/-- `FINSEQ_4:47` (`Th47`) — `p just_once_values x ↔ x ∈ rng p ∧ rng (p |-- x) misses {x}`. -/
theorem th47 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    justOnceValues p x ↔ x ∈ RELAT_1.rng p ∧ XBOOLE_0.misses (RELAT_1.rng (suffixAfter p x)) (TARSKI.singleton x) := by
  rw [th45 hp]
  constructor
  · rintro ⟨hx, hnot⟩
    refine ⟨hx, eq_of_mem fun y => ?_⟩
    rw [XBOOLE_0.def4, TARSKI.def1]
    exact ⟨fun ⟨hy, hyx⟩ => (hnot (hyx ▸ hy)).elim, fun h => ((XBOOLE_0.empty_iff y).mp h).elim⟩
  · rintro ⟨hx, hm⟩
    refine ⟨hx, fun hmem => ?_⟩
    have h0 : x ∈ RELAT_1.rng (suffixAfter p x) ∩ TARSKI.singleton x :=
      (XBOOLE_0.def4 _ _ x).mpr ⟨hmem, (TARSKI.def1 x x).mpr rfl⟩
    rw [hm] at h0; exact (XBOOLE_0.empty_iff x).mp h0

/-- `FINSEQ_4:48` (`Th48`) — `x ∈ rng p ∧ p is one-to-one → rng (p |-- x) misses {x}`. -/
theorem th48 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (h11 : FUNCT_1.isOneToOne p)
    (hx : x ∈ RELAT_1.rng p) : XBOOLE_0.misses (RELAT_1.rng (suffixAfter p x)) (TARSKI.singleton x) :=
  ((th47 hp).mp ((th8 hp.1).mp h11 x hx)).2

/-- `FINSEQ_4:49` (`Th49`) — `x ∈ rng p → (x..p = len p ↔ p |-- x = ∅)`. -/
theorem th49 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.rng p) :
    indexOf x p = FINSEQ_1.len p ↔ suffixAfter p x = ∅ := by
  have hsf := suffixAfter_isFinSequence hp hx
  have hxN := def4_isNatural (x := x) hp
  have hlenN := FINSEQ_1.len_isNatural hp
  have ⟨_, hxle⟩ := th21 hp hx
  constructor
  · intro heq
    have hl : FINSEQ_1.len (suffixAfter p x) = ∅ := by
      rw [(def6 hp hx).1, heq]; exact nat_sub_eq_of_add hlenN zero_isNatural hlenN (nat_zero_add hlenN).symm
    exact empty_of_len_zero hsf hl
  · intro h0
    have hl : FINSEQ_1.len p -ᶜ indexOf x p = ∅ := by rw [← (def6 hp hx).1, h0, FINSEQ_1.len_empty]
    have h1 := nat_sub_add_cancel hlenN hxN hxle
    rw [hl, nat_zero_add hxN] at h1
    exact h1

/-- `FINSEQ_4:50` (`Th50`) — `x ∈ rng p ∧ p is FinSequence of D → p |-- x is FinSequence of D`. -/
theorem th50 {D p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf D p) (hx : x ∈ RELAT_1.rng p) :
    FINSEQ_1.isFinSequenceOf D (suffixAfter p x) :=
  ⟨suffixAfter_isFinSequence hp.1 hx, XBOOLE_1.th1 (th44 hp.1 hx) hp.2⟩

/-- `FINSEQ_4:51` (`Th51`) — `x ∈ rng p → p = (p -| x) ^ <*x*> ^ (p |-- x)`. -/
theorem th51 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.rng p) :
    p = FINSEQ_1.concat (FINSEQ_1.concat (prefixBefore p x) (FINSEQ_1.singletonSeq x)) (suffixAfter p x) := by
  have hpf := prefixBefore_isFinSequence hp hx
  have hsf := suffixAfter_isFinSequence hp hx
  have hsing := FINSEQ_1.singletonSeq_isFinSequence x
  have hps := FINSEQ_1.concat_isFinSequence hpf hsing
  have hrhs := FINSEQ_1.concat_isFinSequence hps hsf
  have hxN := def4_isNatural (x := x) hp
  have hlenN := FINSEQ_1.len_isNatural hp
  have ⟨h1x, hxle⟩ := th21 hp hx
  have hlen_ps : FINSEQ_1.len (FINSEQ_1.concat (prefixBefore p x) (FINSEQ_1.singletonSeq x)) = indexOf x p := by
    rw [FINSEQ_1.th22 hpf hsing, th34 hp hx, len_singleton, nat_sub_add_cancel hxN one_isNatural h1x]
  have hlen_eq : FINSEQ_1.len p = FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.concat (prefixBefore p x) (FINSEQ_1.singletonSeq x)) (suffixAfter p x)) := by
    rw [FINSEQ_1.th22 hps hsf, hlen_ps, (def6 hp hx).1,
        XCMPLX_0.add_comm (nat_isComplex hxN) (nat_isComplex (th22 hp hx).2),
        nat_sub_add_cancel hlenN hxN hxle]
  refine finSeq_eq_of_len_apply hp hrhs hlen_eq fun k hk => ?_
  have hkN := mem_seg_isNatural hk
  have ⟨h1k, hkle⟩ := (FINSEQ_1.th1 hkN).mp hk
  rcases nat_le_total hkN hxN with hkx | hxk
  · have hk_ps : k ∈ RELAT_1.dom (FINSEQ_1.concat (prefixBefore p x) (FINSEQ_1.singletonSeq x)) :=
      (FINSEQ_3.th25 hps hkN).mpr ⟨h1k, hlen_ps.symm ▸ hkx⟩
    rw [(FINSEQ_1.def7 hps hsf).2.1 k hk_ps]
    by_cases hkeq : k = indexOf x p
    · subst hkeq
      have h1s : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq x) := by
        rw [((FINSEQ_1.th38 hsing).mp rfl).1, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
      have hkx_eq : indexOf x p = FINSEQ_1.len (prefixBefore p x) +ᶜ FUNCT_3.one := by
        rw [th34 hp hx, nat_sub_add_cancel hxN one_isNatural h1x]
      conv => rhs; rw [hkx_eq]
      rw [(FINSEQ_1.def7 hpf hsing).2.2 FUNCT_3.one h1s, apply_singleton x, th19 hp hx]
    · have hkm : k ≤ᵉ indexOf x p -ᶜ FUNCT_3.one := by
        have hlt : k <ᵉ (indexOf x p -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
          rw [nat_sub_add_cancel hxN one_isNatural h1x]; exact ⟨hkx, hkeq⟩
        exact (NAT_1.th13 hkN (th22 hp hx).1).mp hlt
      have hk_pf : k ∈ RELAT_1.dom (prefixBefore p x) := (th35 hp hx rfl).symm ▸ (FINSEQ_1.th1 hkN).mpr ⟨h1k, hkm⟩
      rw [(FINSEQ_1.def7 hpf hsing).2.1 k hk_pf, th36 hp hx hk_pf]
  · by_cases hkeq : k = indexOf x p
    · subst hkeq
      have hk_ps : indexOf x p ∈ RELAT_1.dom (FINSEQ_1.concat (prefixBefore p x) (FINSEQ_1.singletonSeq x)) :=
        (FINSEQ_3.th25 hps hxN).mpr ⟨h1k, hlen_ps.symm ▸ nat_le_refl hxN⟩
      have h1s : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq x) := by
        rw [((FINSEQ_1.th38 hsing).mp rfl).1, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
      have hkx_eq : indexOf x p = FINSEQ_1.len (prefixBefore p x) +ᶜ FUNCT_3.one := by
        rw [th34 hp hx, nat_sub_add_cancel hxN one_isNatural h1x]
      rw [(FINSEQ_1.def7 hps hsf).2.1 _ hk_ps]
      conv => rhs; rw [hkx_eq]
      rw [(FINSEQ_1.def7 hpf hsing).2.2 FUNCT_3.one h1s, apply_singleton x, th19 hp hx]
    · obtain ⟨j, hjN, hkj⟩ := NAT_1.th10 hxN hkN hxk
      have hj0 : j ≠ ∅ := fun h0 => hkeq (by rw [hkj, h0, nat_add_zero hxN])
      have h1j : FUNCT_3.one ≤ᵉ j := by
        rcases NAT_1.th6 hjN with h0 | ⟨j', hj', rfl⟩
        · exact (hj0 h0).elim
        · rw [XCMPLX_0.add_comm (nat_isComplex hj') (nat_isComplex one_isNatural)]; exact nat_le_add_right one_isNatural hj'
      have hjle : j ≤ᵉ FINSEQ_1.len p -ᶜ indexOf x p := by
        have h1 : j +ᶜ indexOf x p ≤ᵉ (FINSEQ_1.len p -ᶜ indexOf x p) +ᶜ indexOf x p := by
          rw [XCMPLX_0.add_comm (nat_isComplex hjN) (nat_isComplex hxN), ← hkj, nat_sub_add_cancel hlenN hxN hxle]
          exact hkle
        exact (XREAL_1.th6 (nat_isReal hjN) (nat_isReal (th22 hp hx).2) (nat_isReal hxN)).mpr h1
      have hjd : j ∈ RELAT_1.dom (suffixAfter p x) := (th42 hp hx rfl).symm ▸ (FINSEQ_1.th1 hjN).mpr ⟨h1j, hjle⟩
      conv => rhs; rw [hkj, ← hlen_ps]
      rw [(FINSEQ_1.def7 hps hsf).2.2 j hjd, (def6 hp hx).2 j hjd,
          XCMPLX_0.add_comm (nat_isComplex hjN) (nat_isComplex hxN), ← hkj]

/-- `FINSEQ_4:52` (`Th52`) — `x ∈ rng p ∧ p is one-to-one → p -| x is one-to-one`. -/
theorem th52 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (h11 : FUNCT_1.isOneToOne p)
    (hx : x ∈ RELAT_1.rng p) : FUNCT_1.isOneToOne (prefixBefore p x) := by
  have hpf := prefixBefore_isFinSequence hp hx
  refine (FUNCT_1.def4 (prefixBefore p x)).mpr fun a b ha hb heq => ?_
  have had : a ∈ RELAT_1.dom p := (RELAT_1.th11 RELAT_1.th59).1 a ha
  have hbd : b ∈ RELAT_1.dom p := (RELAT_1.th11 RELAT_1.th59).1 b hb
  rw [← th36 hp hx ha, ← th36 hp hx hb] at heq
  exact (FUNCT_1.def4 p).mp h11 a b had hbd heq

/-- `FINSEQ_4:53` (`Th53`) — `x ∈ rng p ∧ p is one-to-one → p |-- x is one-to-one`. -/
theorem th53 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (h11 : FUNCT_1.isOneToOne p)
    (hx : x ∈ RELAT_1.rng p) : FUNCT_1.isOneToOne (suffixAfter p x) := by
  have hsf := suffixAfter_isFinSequence hp hx
  refine (FUNCT_1.def4 (suffixAfter p x)).mpr fun a b ha hb heq => ?_
  rw [(def6 hp hx).2 a ha, (def6 hp hx).2 b hb] at heq
  have heq' := (FUNCT_1.def4 p).mp h11 _ _ (th43 hp hx ha) (th43 hp hx hb) heq
  have haN := mem_seg_isNatural ((th42 hp hx rfl) ▸ ha)
  have hbN := mem_seg_isNatural ((th42 hp hx rfl) ▸ hb)
  have hxN := def4_isNatural (x := x) hp
  rw [XCMPLX_0.add_comm (nat_isComplex haN) (nat_isComplex hxN),
      XCMPLX_0.add_comm (nat_isComplex hbN) (nat_isComplex hxN)] at heq'
  exact nat_add_left_cancel hxN haN hbN heq'

/-- `FINSEQ_4:54` (`Th54`) — `p just_once_values x ↔ x ∈ rng p ∧ p - {x} = (p -| x) ^ (p |-- x)`. -/
theorem th54 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    justOnceValues p x ↔ x ∈ RELAT_1.rng p ∧ FINSEQ_3.subseqDiff p (TARSKI.singleton x) = FINSEQ_1.concat (prefixBefore p x) (suffixAfter p x) := by
  have add_len : ∀ (hx : x ∈ RELAT_1.rng p),
      (indexOf x p -ᶜ FUNCT_3.one) +ᶜ (FINSEQ_1.len p -ᶜ indexOf x p) = FINSEQ_1.len p -ᶜ FUNCT_3.one := by
    intro hx
    have hxN := def4_isNatural (x := x) hp
    have hlenN := FINSEQ_1.len_isNatural hp
    have ⟨h1x, hxle⟩ := th21 hp hx
    have h1 : ((indexOf x p -ᶜ FUNCT_3.one) +ᶜ (FINSEQ_1.len p -ᶜ indexOf x p)) +ᶜ FUNCT_3.one = FINSEQ_1.len p := by
      rw [← XCMPLX_1.th1 (nat_isComplex (th22 hp hx).1) (nat_isComplex (th22 hp hx).2) (nat_isComplex one_isNatural),
          XCMPLX_0.add_comm (nat_isComplex (th22 hp hx).2) (nat_isComplex one_isNatural),
          XCMPLX_1.th1 (nat_isComplex (th22 hp hx).1) (nat_isComplex one_isNatural) (nat_isComplex (th22 hp hx).2),
          nat_sub_add_cancel hxN one_isNatural h1x,
          XCMPLX_0.add_comm (nat_isComplex hxN) (nat_isComplex (th22 hp hx).2),
          nat_sub_add_cancel hlenN hxN hxle]
    exact (nat_sub_eq_of_add hlenN (NAT_1.add_isNatural (th22 hp hx).1 (th22 hp hx).2) one_isNatural h1.symm).symm
  constructor
  · intro h
    have hx := th5 hp.1 h
    refine ⟨hx, ?_⟩
    have hpf := prefixBefore_isFinSequence hp hx
    have hsf := suffixAfter_isFinSequence hp hx
    have hsub_fs := FINSEQ_3.subseqDiff_isFinSequence (A := TARSKI.singleton x) hp
    have hrhs := FINSEQ_1.concat_isFinSequence hpf hsf
    have hxN := def4_isNatural (x := x) hp
    have hlenN := FINSEQ_1.len_isNatural hp
    have ⟨h1x, hxle⟩ := th21 hp hx
    have h1p : FUNCT_3.one ≤ᵉ FINSEQ_1.len p := nat_le_trans one_isNatural hxN hlenN h1x hxle
    have hlen_sub : FINSEQ_1.len (FINSEQ_3.subseqDiff p (TARSKI.singleton x)) = FINSEQ_1.len p -ᶜ FUNCT_3.one := (th30 hp).mp h
    have hlen_eq : FINSEQ_1.len (FINSEQ_3.subseqDiff p (TARSKI.singleton x)) = FINSEQ_1.len (FINSEQ_1.concat (prefixBefore p x) (suffixAfter p x)) := by
      rw [hlen_sub, FINSEQ_1.th22 hpf hsf, th34 hp hx, (def6 hp hx).1, add_len hx]
    have h31 := th31 hp h
    refine finSeq_eq_of_len_apply hsub_fs hrhs hlen_eq fun k hk => ?_
    have hkD : k ∈ RELAT_1.dom (FINSEQ_3.subseqDiff p (TARSKI.singleton x)) := (FINSEQ_1.def3 hsub_fs).symm ▸ hk
    rw [hlen_sub] at hk
    have hkN := mem_seg_isNatural hk
    have ⟨h1k, hkle⟩ := ((FINSEQ_1.def1 _ k).mp hk).2
    by_cases hlt : k <ᵉ indexOf x p
    · have hle : k ≤ᵉ indexOf x p -ᶜ FUNCT_3.one :=
        (NAT_1.th13 hkN (th22 hp hx).1).mp (by rwa [nat_sub_add_cancel hxN one_isNatural h1x])
      have hkpf : k ∈ RELAT_1.dom (prefixBefore p x) := by
        rw [← FINSEQ_1.def3 hpf, th34 hp hx]; exact (FINSEQ_1.def1 _ k).mpr ⟨hkN, h1k, hle⟩
      rw [(h31 k hkN hkD).1 hlt, (FINSEQ_1.def7 hpf hsf).2.1 k hkpf, ← th36 hp hx hkpf]
    · have hxle_k : indexOf x p ≤ᵉ k := by
        rcases nat_le_total hkN hxN with h1 | h1
        · by_cases heq : k = indexOf x p
          · exact heq.symm ▸ nat_le_refl hxN
          · exact absurd ⟨h1, heq⟩ hlt
        · exact h1
      have hxm1_lt : indexOf x p -ᶜ FUNCT_3.one <ᵉ indexOf x p := by
        have hlt1 := nat_lt_add_one (th22 hp hx).1
        rwa [nat_sub_add_cancel hxN one_isNatural h1x] at hlt1
      have hlt_m1 : indexOf x p -ᶜ FUNCT_3.one <ᵉ k :=
        nat_lt_of_lt_of_le (th22 hp hx).1 hxN hkN hxm1_lt hxle_k
      let m := k -ᶜ (indexOf x p -ᶜ FUNCT_3.one)
      have hmN : ORDINAL1.isNatural m := nat_sub_isNatural hkN (th22 hp hx).1 hlt_m1.1
      have h1m : FUNCT_3.one ≤ᵉ m := by
        have hne0 : m ≠ ∅ := fun h0 => by
          have hsub : m +ᶜ (indexOf x p -ᶜ FUNCT_3.one) = k := nat_sub_add_cancel hkN (th22 hp hx).1 hlt_m1.1
          rw [h0, nat_zero_add (th22 hp hx).1] at hsub
          exact hlt_m1.2 hsub
        rcases nat_le_total one_isNatural hmN with h | h
        · exact h
        · by_cases hm1 : m = FUNCT_3.one
          · exact hm1.symm ▸ nat_le_refl one_isNatural
          · exfalso
            have hlt1 : m <ᵉ (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one := by
              rw [nat_zero_add one_isNatural]; exact ⟨h, hm1⟩
            exact hne0 (nat_le_antisymm hmN zero_isNatural ((NAT_1.th13 hmN zero_isNatural).mp hlt1) (zero_le_nat hmN))
      have hmle : m ≤ᵉ FINSEQ_1.len p -ᶜ indexOf x p := by
        have h1 : m +ᶜ (indexOf x p -ᶜ FUNCT_3.one) ≤ᵉ (FINSEQ_1.len p -ᶜ indexOf x p) +ᶜ (indexOf x p -ᶜ FUNCT_3.one) := by
          rw [nat_sub_add_cancel hkN (th22 hp hx).1 hlt_m1.1,
              XCMPLX_0.add_comm (nat_isComplex (th22 hp hx).2) (nat_isComplex (th22 hp hx).1), add_len hx]
          exact hkle
        exact (XREAL_1.th6 (nat_isReal hmN) (nat_isReal (th22 hp hx).2) (nat_isReal (th22 hp hx).1)).mpr h1
      have hmsf : m ∈ RELAT_1.dom (suffixAfter p x) := by
        rw [← FINSEQ_1.def3 hsf, (def6 hp hx).1]; exact (FINSEQ_1.def1 _ m).mpr ⟨hmN, h1m, hmle⟩
      have hk_eq : k = FINSEQ_1.len (prefixBefore p x) +ᶜ m := by
        rw [th34 hp hx, XCMPLX_0.add_comm (nat_isComplex (th22 hp hx).1) (nat_isComplex hmN),
            nat_sub_add_cancel hkN (th22 hp hx).1 hlt_m1.1]
      rw [(h31 k hkN hkD).2 hxle_k]
      have hconcat_at : FUNCT_1.apply (FINSEQ_1.concat (prefixBefore p x) (suffixAfter p x)) k =
          FUNCT_1.apply (suffixAfter p x) m := by
        rw [hk_eq]; exact (FINSEQ_1.def7 hpf hsf).2.2 m hmsf
      rw [hconcat_at, (def6 hp hx).2 m hmsf]
      congr 1
      have h3 : (indexOf x p -ᶜ FUNCT_3.one) +ᶜ m = k := by
        rw [XCMPLX_0.add_comm (nat_isComplex (th22 hp hx).1) (nat_isComplex hmN)]
        exact nat_sub_add_cancel hkN (th22 hp hx).1 hlt_m1.1
      rw [← h3, ← XCMPLX_1.th1 (nat_isComplex (th22 hp hx).1) (nat_isComplex hmN) (nat_isComplex one_isNatural),
          XCMPLX_0.add_comm (nat_isComplex hmN) (nat_isComplex one_isNatural),
          XCMPLX_1.th1 (nat_isComplex (th22 hp hx).1) (nat_isComplex one_isNatural) (nat_isComplex hmN),
          nat_sub_add_cancel hxN one_isNatural h1x, XCMPLX_0.add_comm (nat_isComplex hxN) (nat_isComplex hmN)]
  · rintro ⟨hx, heq⟩
    rw [th30 hp, heq, FINSEQ_1.th22 (prefixBefore_isFinSequence hp hx) (suffixAfter_isFinSequence hp hx),
        th34 hp hx, (def6 hp hx).1, add_len hx]

/-- `FINSEQ_4:55` (`Th55`) — `p is one-to-one → x ∈ rng p → p - {x} = (p -| x) ^ (p |-- x)`. -/
theorem th55 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (h11 : FUNCT_1.isOneToOne p)
    (hx : x ∈ RELAT_1.rng p) :
    FINSEQ_3.subseqDiff p (TARSKI.singleton x) = FINSEQ_1.concat (prefixBefore p x) (suffixAfter p x) :=
  ((th54 hp).mp ((th8 hp.1).mp h11 x hx)).2

/-- `FINSEQ_4:56` (`Th56`) — `p is one-to-one → x ∈ rng p → rng (p -| x) misses rng (p |-- x)`. -/
theorem th56 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (h11 : FUNCT_1.isOneToOne p)
    (hx : x ∈ RELAT_1.rng p) :
    XBOOLE_0.misses (RELAT_1.rng (prefixBefore p x)) (RELAT_1.rng (suffixAfter p x)) := by
  have h11_sub : FUNCT_1.isOneToOne (FINSEQ_3.subseqDiff p (TARSKI.singleton x)) := FINSEQ_3.th87 (A := TARSKI.singleton x) hp h11
  rw [th55 hp h11 hx] at h11_sub
  exact ((FINSEQ_3.th91 (prefixBefore_isFinSequence hp hx) (suffixAfter_isFinSequence hp hx)).mpr h11_sub).1

/-- `FINSEQ_4:57` (`Th57`) — `x ∈ rng p → p is one-to-one ↔ (p -| x) ^ (p |-- x) is one-to-one ∧ x ∉ rng (p |-- x)`. -/
theorem th57 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.rng p) :
    FUNCT_1.isOneToOne p ↔
      FUNCT_1.isOneToOne (FINSEQ_1.concat (prefixBefore p x) (suffixAfter p x)) ∧
        x ∉ RELAT_1.rng (suffixAfter p x) := by
  have hpf := prefixBefore_isFinSequence hp hx
  have hsf := suffixAfter_isFinSequence hp hx
  constructor
  · intro h11
    refine ⟨?_, ((th45 hp).mp ((th8 hp.1).mp h11 x hx)).2⟩
    rw [← th55 hp h11 hx]
    exact FINSEQ_3.th87 (A := TARSKI.singleton x) hp h11
  · rintro ⟨h11c, hnx⟩
    have hmiss : XBOOLE_0.misses (RELAT_1.rng (prefixBefore p x)) (RELAT_1.rng (suffixAfter p x)) :=
      ((FINSEQ_3.th91 hpf hsf).mpr h11c).1
    have h11_1 : FUNCT_1.isOneToOne (prefixBefore p x) := ((FINSEQ_3.th91 hpf hsf).mpr h11c).2.1
    have h11_2 : FUNCT_1.isOneToOne (suffixAfter p x) := ((FINSEQ_3.th91 hpf hsf).mpr h11c).2.2
    have hsing := FINSEQ_1.singletonSeq_isFinSequence x
    have h11_sing : FUNCT_1.isOneToOne (FINSEQ_1.singletonSeq x) := FINSEQ_3.th93 x
    have hsing_rng : RELAT_1.rng (FINSEQ_1.singletonSeq x) = TARSKI.singleton x :=
      ((FINSEQ_1.th39 hsing).mp rfl).2
    have hmiss1 : XBOOLE_0.misses (RELAT_1.rng (prefixBefore p x)) (RELAT_1.rng (FINSEQ_1.singletonSeq x)) := by
      rw [hsing_rng]; exact th38 hp hx
    have h11_ps : FUNCT_1.isOneToOne (FINSEQ_1.concat (prefixBefore p x) (FINSEQ_1.singletonSeq x)) :=
      (FINSEQ_3.th91 hpf hsing).mp ⟨hmiss1, h11_1, h11_sing⟩
    have hmiss_all : XBOOLE_0.misses (RELAT_1.rng (FINSEQ_1.concat (prefixBefore p x) (FINSEQ_1.singletonSeq x))) (RELAT_1.rng (suffixAfter p x)) := by
      rw [FINSEQ_1.th31 hpf hsing, hsing_rng, XBOOLE_0.def7]
      exact eq_of_mem fun z => ⟨fun hz => by
        have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ z).mp hz
        rcases (XBOOLE_0.def3 _ _ z).mp h1 with h1a | h1b
        · have : z ∈ RELAT_1.rng (prefixBefore p x) ∩ RELAT_1.rng (suffixAfter p x) := (XBOOLE_0.def4 _ _ z).mpr ⟨h1a, h2⟩
          rwa [(XBOOLE_0.def7 _ _).mp hmiss] at this
        · rw [(TARSKI.def1 x z).mp h1b] at h2; exact absurd h2 hnx, fun hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩
    rw [th51 hp hx]
    exact (FINSEQ_3.th91 (FINSEQ_1.concat_isFinSequence hpf hsing) hsf).mp ⟨hmiss_all, h11_ps, h11_2⟩


/-! ## Finite bijections, pigeonhole, apply_at, 4-tuples, 5-tuples, and partitions (`Th58`–`Th91`, `Def7`–`Def8`, `Sch1`, `PiLambdaD`) -/

private theorem card_isNatural_of_finite {A : TarskiSet.{u}} (hA : FINSET_1.isFinite A) :
    ORDINAL1.isNatural (CARD_1.card A) := by
  obtain ⟨n, hn, heq⟩ := CARD_1.th43 hA
  exact (((CARD_1.th5 _ n).mp heq).trans ((FINSEQ_1.th55 hn).symm.trans (FINSEQ_1.th57 hn))) ▸ hn

private theorem finSeq_card_dom {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    CARD_1.card (RELAT_1.dom p) = FINSEQ_1.len p := by
  rw [← FINSEQ_1.def3 hp, FINSEQ_1.th57 (FINSEQ_1.len_isNatural hp)]

private theorem finSeq_dom_isFinite {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    FINSET_1.isFinite (RELAT_1.dom p) := by
  rw [← FINSEQ_1.def3 hp]; exact FINSEQ_1.seg_isFinite (FINSEQ_1.len_isNatural hp)

private theorem finSeq_rng_isFinite {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    FINSET_1.isFinite (RELAT_1.rng p) :=
  CARD_2.th49 (Or.inl (CARD_2.th61 hp.1)) (finSeq_dom_isFinite hp)

private theorem card_rng_eq_of_oneToOne {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (h11 : FUNCT_1.isOneToOne f) : CARD_1.card (RELAT_1.rng f) = CARD_1.card (RELAT_1.dom f) :=
  ((CARD_1.th5 (RELAT_1.dom f) (RELAT_1.rng f)).mp
    ((WELLORD2.are_equipotent_fun (RELAT_1.dom f) (RELAT_1.rng f)).mpr ⟨f, hf, h11, rfl, rfl⟩)).symm

private theorem relset_dom_sub {R X Y : TarskiSet.{u}} (hR : RELSET_1.isRelationOf R X Y) :
    RELAT_1.dom R ⊆ X := fun x hx => by
  obtain ⟨y, hxy⟩ := (RELAT_1.dom_iff R x).mp hx
  exact (ZFMISC_1.th87.mp (hR _ hxy)).1

private theorem relset_rng_sub {R X Y : TarskiSet.{u}} (hR : RELSET_1.isRelationOf R X Y) :
    RELAT_1.rng R ⊆ Y := fun y hy => by
  obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff R y).mp hy
  exact (ZFMISC_1.th87.mp (hR _ hxy)).2

private theorem card_rng_lt_of_not_oneToOne {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hdom : FINSET_1.isFinite (RELAT_1.dom f)) (hn11 : ¬ FUNCT_1.isOneToOne f) :
    CARD_1.card (RELAT_1.rng f) <ᵉ CARD_1.card (RELAT_1.dom f) := by
  have hnot : ¬ ∀ x1 x2, x1 ∈ RELAT_1.dom f → x2 ∈ RELAT_1.dom f → FUNCT_1.apply f x1 = FUNCT_1.apply f x2 → x1 = x2 :=
    fun h => hn11 ((FUNCT_1.def4 f).mpr h)
  have ⟨x1, x2, hx1, hx2, heq, hne⟩ : ∃ x1 x2, x1 ∈ RELAT_1.dom f ∧ x2 ∈ RELAT_1.dom f ∧
      FUNCT_1.apply f x1 = FUNCT_1.apply f x2 ∧ x1 ≠ x2 :=
    Classical.byContradiction fun h => hnot fun x1 x2 h1 h2 he =>
      Classical.byContradiction fun hne => h ⟨x1, x2, h1, h2, he, hne⟩
  let D' := RELAT_1.dom f \ TARSKI.singleton x2
  have hD'sub : D' ⊆ RELAT_1.dom f := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
  have hD'prop : XBOOLE_0.ssubset D' (RELAT_1.dom f) :=
    ⟨hD'sub, fun hEq => ((XBOOLE_0.def5 _ _ x2).mp (hEq ▸ hx2)).2 ((TARSKI.def1 x2 x2).mpr rfl)⟩
  have hD'fin : FINSET_1.isFinite D' := FINSET_1.subset_isFinite hD'sub hdom
  let g := RELAT_1.restrict f D'
  have hg_fn : FUNCT_1.isFunction g := FUNCT_1.restrict_isFunction hf
  have hg_dom : RELAT_1.dom g = D' := RELAT_1.th62 hD'sub
  have hg_rng : RELAT_1.rng g = RELAT_1.rng f := eq_of_mem fun y => by
    rw [FUNCT_1.def3 hg_fn.2, FUNCT_1.def3 hf.2]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzD : z ∈ D' := hg_dom ▸ hz
      exact ⟨z, hD'sub z hzD, FUNCT_1.th49 hf.2 hzD⟩
    · rintro ⟨z, hz, rfl⟩
      by_cases hzx : z = x2
      · have hx1D : x1 ∈ D' := (XBOOLE_0.def5 _ _ x1).mpr ⟨hx1, fun hs => hne ((TARSKI.def1 x2 x1).mp hs)⟩
        exact ⟨x1, hg_dom.symm ▸ hx1D, (hzx.symm ▸ heq.symm).trans (FUNCT_1.th49 hf.2 hx1D).symm⟩
      · have hzD : z ∈ D' := (XBOOLE_0.def5 _ _ z).mpr ⟨hz, fun hs => hzx ((TARSKI.def1 x2 z).mp hs)⟩
        exact ⟨z, hg_dom.symm ▸ hzD, (FUNCT_1.th49 hf.2 hzD).symm⟩
  have hcard_le : CARD_1.card (RELAT_1.rng f) ≤ᵉ CARD_1.card D' := by
    rw [← hg_rng, ← hg_dom]
    exact (NAT_1.th39 (card_isNatural_of_finite (CARD_2.th49 (Or.inl (CARD_2.th61 hg_fn)) (hg_dom ▸ hD'fin)))
      (card_isNatural_of_finite (hg_dom ▸ hD'fin))).mpr (CARD_2.th61 hg_fn)
  have hlt := (CARD_2.th48 hD'fin hdom hD'prop).1
  exact nat_lt_of_le_of_lt (card_isNatural_of_finite (CARD_2.th49 (Or.inl (CARD_2.th61 hf)) hdom))
    (card_isNatural_of_finite hD'fin) (card_isNatural_of_finite hdom) hcard_le hlt

/-- `FINSEQ_4:58` (`Th58`) — `A is finite → ∃ p, rng p = A ∧ p is one-to-one`. -/
theorem th58 {A : TarskiSet.{u}} (hA : FINSET_1.isFinite A) :
    ∃ p, FINSEQ_1.isFinSequence p ∧ RELAT_1.rng p = A ∧ FUNCT_1.isOneToOne p := by
  obtain ⟨n, hn, heq⟩ := CARD_1.th43 hA
  have hseg : TARSKI.are_equipotent (FINSEQ_1.Seg n) A :=
    (CARD_1.th5 (FINSEQ_1.Seg n) A).mpr ((FINSEQ_1.th55 hn).trans ((CARD_1.th5 A n).mp heq).symm)
  obtain ⟨p, hp_fn, hp_11, hp_dom, hp_rng⟩ := (WELLORD2.are_equipotent_fun (FINSEQ_1.Seg n) A).mp hseg
  exact ⟨p, ⟨hp_fn, n, hn, hp_dom⟩, hp_rng, hp_11⟩

/-- `FINSEQ_4:59` (`Th59`) — `rng p ⊆ dom p ∧ p is one-to-one → rng p = dom p`. -/
theorem th59 {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hsub : RELAT_1.rng p ⊆ RELAT_1.dom p) (h11 : FUNCT_1.isOneToOne p) :
    RELAT_1.rng p = RELAT_1.dom p := by
  by_cases heq : RELAT_1.rng p = RELAT_1.dom p
  · exact heq
  · exfalso
    have hlt := (CARD_2.th48 (finSeq_rng_isFinite hp) (finSeq_dom_isFinite hp) ⟨hsub, heq⟩).1
    exact hlt.2 (card_rng_eq_of_oneToOne hp.1 h11)

/-- `FINSEQ_4:60` (`Th60`) — `rng p = dom p → p is one-to-one`. -/
theorem th60 {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (heq : RELAT_1.rng p = RELAT_1.dom p) : FUNCT_1.isOneToOne p :=
  Classical.byContradiction fun hn11 =>
    (card_rng_lt_of_not_oneToOne hp.1 (finSeq_dom_isFinite hp) hn11).2 (congrArg CARD_1.card heq)

/-- `FINSEQ_4:61` (`Th61`) — `rng p = rng q ∧ len p = len q ∧ q is one-to-one → p is one-to-one`. -/
theorem th61 {p q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hrng : RELAT_1.rng p = RELAT_1.rng q) (hlen : FINSEQ_1.len p = FINSEQ_1.len q)
    (h11 : FUNCT_1.isOneToOne q) : FUNCT_1.isOneToOne p :=
  Classical.byContradiction fun hn11 => by
    have hlt := card_rng_lt_of_not_oneToOne hp.1 (finSeq_dom_isFinite hp) hn11
    rw [hrng, card_rng_eq_of_oneToOne hq.1 h11, finSeq_card_dom hq, finSeq_card_dom hp, hlen] at hlt
    exact hlt.2 rfl

/-- `FINSEQ_4:62` (`Th62`) — `p is one-to-one ↔ card (rng p) = len p`. -/
theorem th62 {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    FUNCT_1.isOneToOne p ↔ CARD_1.card (RELAT_1.rng p) = FINSEQ_1.len p := by
  constructor
  · intro h11; rw [card_rng_eq_of_oneToOne hp.1 h11, finSeq_card_dom hp]
  · intro hc
    exact Classical.byContradiction fun hn11 => by
      have hlt := card_rng_lt_of_not_oneToOne hp.1 (finSeq_dom_isFinite hp) hn11
      rw [hc, finSeq_card_dom hp] at hlt
      exact hlt.2 rfl

/-- `FINSEQ_4:63` (`Th63`) — For finite `A, B` and `f : A → B`, `card A = card B ∧ f is 1-1 → rng f = B`. -/
theorem th63 {A B f : TarskiSet.{u}} (_hA : FINSET_1.isFinite A) (hB : FINSET_1.isFinite B)
    (hf : FUNCT_2.isFunctionOf f A B) (hcard : CARD_1.card A = CARD_1.card B)
    (h11 : FUNCT_1.isOneToOne f) : RELAT_1.rng f = B := by
  have hrng_sub : RELAT_1.rng f ⊆ B := relset_rng_sub hf.1.2
  by_cases hBe : B = ∅
  · subst hBe
    exact eq_of_mem fun z => ⟨fun hz => hrng_sub z hz, fun hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩
  · have hdom : RELAT_1.dom f = A := hf.2.1 hBe
    by_cases hrng : RELAT_1.rng f = B
    · exact hrng
    · exfalso
      have hlt := (CARD_2.th48 (FINSET_1.subset_isFinite hrng_sub hB) hB ⟨hrng_sub, hrng⟩).1
      rw [card_rng_eq_of_oneToOne hf.1.1 h11, hdom, hcard] at hlt
      exact hlt.2 rfl

/-- `FINSEQ_4:64` (`Th64`) — For finite `A, B` and `f : A → B`, `card A = card B ∧ rng f = B → f is 1-1`. -/
theorem th64 {A B f : TarskiSet.{u}} (hA : FINSET_1.isFinite A) (_hB : FINSET_1.isFinite B)
    (hf : FUNCT_2.isFunctionOf f A B) (hcard : CARD_1.card A = CARD_1.card B)
    (hrng : RELAT_1.rng f = B) : FUNCT_1.isOneToOne f := by
  by_cases hBe : B = ∅
  · subst hBe
    have hfe : f = ∅ := hf.2.2 rfl
    subst hfe
    exact (FUNCT_1.def4 ∅).mpr fun x1 _ hx1 => False.elim ((XBOOLE_0.empty_iff x1).mp (RELAT_1.th38.1 ▸ hx1))
  · have hdom : RELAT_1.dom f = A := hf.2.1 hBe
    exact Classical.byContradiction fun hn11 => by
      have hlt := card_rng_lt_of_not_oneToOne hf.1.1 (hdom ▸ hA) hn11
      rw [hrng, hdom, hcard] at hlt
      exact hlt.2 rfl

/-- `FINSEQ_4:65` (`Th65`) — Pigeonhole principle: `card B ∈ card A ∧ B ≠ ∅ → ∃ x ≠ y ∈ A, f.x = f.y`. -/
theorem th65 {A B f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f A B)
    (hcard : CARD_1.card B ∈ CARD_1.card A) (hB : B ≠ ∅) :
    ∃ x y, x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ FUNCT_1.apply f x = FUNCT_1.apply f y := by
  have hdom : RELAT_1.dom f = A := hf.2.1 hB
  have hrng_sub : RELAT_1.rng f ⊆ B := relset_rng_sub hf.1.2
  have hn11 : ¬ FUNCT_1.isOneToOne f := fun h11 => by
    have hle : CARD_1.card A ⊆ CARD_1.card B := by
      rw [← hdom, ← card_rng_eq_of_oneToOne hf.1.1 h11]
      exact CARD_1.th11 hrng_sub
    exact ORDINAL1.th5 hcard hle
  have hnot : ¬ ∀ x1 x2, x1 ∈ RELAT_1.dom f → x2 ∈ RELAT_1.dom f → FUNCT_1.apply f x1 = FUNCT_1.apply f x2 → x1 = x2 :=
    fun h => hn11 ((FUNCT_1.def4 f).mpr h)
  exact Classical.byContradiction fun h => hnot fun x1 x2 h1 h2 he =>
    Classical.byContradiction fun hne => h ⟨x1, x2, hdom ▸ h1, hdom ▸ h2, hne, he⟩

/-- `FINSEQ_4:66` (`Th66`) — `card A ∈ card B → ∃ x ∈ B, ∀ y ∈ A, f.y ≠ x`. -/
theorem th66 {A B f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f A B)
    (hcard : CARD_1.card A ∈ CARD_1.card B) :
    ∃ x, x ∈ B ∧ ∀ y, y ∈ A → FUNCT_1.apply f y ≠ x := by
  have hB : B ≠ ∅ := fun hBe => by
    rw [hBe, CARD_1.th27] at hcard; exact (XBOOLE_0.empty_iff _).mp hcard
  have hdom : RELAT_1.dom f = A := hf.2.1 hB
  have hrng_sub : RELAT_1.rng f ⊆ B := relset_rng_sub hf.1.2
  have hnrng : RELAT_1.rng f ≠ B := fun hrng => by
    have hle : CARD_1.card B ⊆ CARD_1.card A := by
      rw [← hrng, ← hdom]; exact CARD_2.th61 hf.1.1
    exact ORDINAL1.th5 hcard hle
  obtain ⟨x, hxB, hnx⟩ : ∃ x, x ∈ B ∧ x ∉ RELAT_1.rng f :=
    Classical.byContradiction fun h => hnrng (eq_of_mem fun z =>
      ⟨fun hz => hrng_sub z hz, fun hz => Classical.byContradiction fun hnz => h ⟨z, hz, hnz⟩⟩)
  exact ⟨x, hxB, fun y hy heq => hnx ((FUNCT_1.def3 hf.1.1.2).mpr ⟨y, hdom.symm ▸ hy, heq.symm⟩)⟩

/-- `FINSEQ_4:67` (`Th67`) — `(f ^ <*p*>)/.(len f + 1) = p`. -/
theorem th67 {D f p : TarskiSet.{u}} (_hD : D ≠ ∅) (hf : FINSEQ_1.isFinSequenceOf D f) (_hp : p ∈ D) :
    PARTFUN1.apply_at (FINSEQ_1.concat f (FINSEQ_1.singletonSeq p)) (FINSEQ_1.len f +ᶜ FUNCT_3.one) = p :=
  FINSEQ_1.th42 hf.1 p

/-- `FINSEQ_4:68` (`Th68`) — `k ∈ dom p → (p ^ q)/.k = p/.k`. -/
theorem th68 {E p q k : TarskiSet.{u}} (_hE : E ≠ ∅) (hp : FINSEQ_1.isFinSequenceOf E p)
    (hq : FINSEQ_1.isFinSequenceOf E q) (hk : k ∈ RELAT_1.dom p) :
    PARTFUN1.apply_at (FINSEQ_1.concat p q) k = PARTFUN1.apply_at p k :=
  (FINSEQ_1.def7 hp.1 hq.1).2.1 k hk

/-- `FINSEQ_4:69` (`Th69`) — `k ∈ dom q → (p ^ q)/.(len p + k) = q/.k`. -/
theorem th69 {E p q k : TarskiSet.{u}} (_hE : E ≠ ∅) (hp : FINSEQ_1.isFinSequenceOf E p)
    (hq : FINSEQ_1.isFinSequenceOf E q) (hk : k ∈ RELAT_1.dom q) :
    PARTFUN1.apply_at (FINSEQ_1.concat p q) (FINSEQ_1.len p +ᶜ k) = PARTFUN1.apply_at q k :=
  (FINSEQ_1.def7 hp.1 hq.1).2.2 k hk

/-- `FINSEQ_4:70` (`Th70`) — `a ∈ dom (p | m) → (p | m)/.a = p/.a`. -/
theorem th70 {D p m a : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf D p)
    (_hm : ORDINAL1.isNatural m) (ha : a ∈ RELAT_1.dom (FINSEQ_1.cut p m)) :
    PARTFUN1.apply_at (FINSEQ_1.cut p m) a = PARTFUN1.apply_at p a := by
  have haS : a ∈ FINSEQ_1.Seg m := by
    unfold FINSEQ_1.cut at ha
    exact ((XBOOLE_0.def4 _ _ a).mp ((RELAT_1.th61 (R := p) (X := FINSEQ_1.Seg m)) ▸ ha)).2
  exact FUNCT_1.th49 hp.1.1.2 haS

/-- `FINSEQ_4:71` (`Th71`) — `n ∈ dom f ∧ m ∈ Seg n → m ∈ dom f ∧ (f | n)/.m = f/.m`. -/
theorem th71 {D f n m : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequenceOf D f)
    (hn : ORDINAL1.isNatural n) (_hm : ORDINAL1.isNatural m)
    (hnd : n ∈ RELAT_1.dom f) (hms : m ∈ FINSEQ_1.Seg n) :
    m ∈ RELAT_1.dom f ∧ PARTFUN1.apply_at (FINSEQ_1.cut f n) m = PARTFUN1.apply_at f m := by
  have hle : n ≤ᵉ FINSEQ_1.len f := ((FINSEQ_3.th25 hf.1 hn).mp hnd).2
  have hseg : FINSEQ_1.Seg n ⊆ FINSEQ_1.Seg (FINSEQ_1.len f) := (FINSEQ_1.th5 hn (FINSEQ_1.len_isNatural hf.1)).mp hle
  have hmd : m ∈ RELAT_1.dom f := (FINSEQ_1.def3 hf.1) ▸ hseg m hms
  exact ⟨hmd, FUNCT_1.th49 hf.1.1.2 hms⟩

/-- `FINSEQ_4:72` (`Th72`) — `X is finite ∧ n ≤ card X → ∃ A ⊆ X, A is finite ∧ card A = n`. -/
theorem th72 {X n : TarskiSet.{u}} (hX : FINSET_1.isFinite X) (hn : ORDINAL1.isNatural n)
    (hle : n ≤ᵉ CARD_1.card X) :
    ∃ A, A ⊆ X ∧ FINSET_1.isFinite A ∧ CARD_1.card A = n := by
  obtain ⟨p, hp, hrng, h11⟩ := th58 hX
  have hlen : FINSEQ_1.len p = CARD_1.card X := by rw [← hrng, (th62 hp).mp h11]
  let q := FINSEQ_1.cut p n
  have hq : FINSEQ_1.isFinSequence q := FINSEQ_1.cut_isFinSequence hp hn
  have hq_len : FINSEQ_1.len q = n := FINSEQ_1.th59 hp hn (hlen.symm ▸ hle)
  have hq_11 : FUNCT_1.isOneToOne q := FUNCT_1.th52 hp.1.2 h11
  have hq_sub : RELAT_1.rng q ⊆ X := by
    rw [← hrng]; exact RELAT_1.th70
  exact ⟨RELAT_1.rng q, hq_sub, FINSET_1.subset_isFinite hq_sub hX, ((th62 hq).mp hq_11).trans hq_len⟩

/-- `FINSEQ_4:73` (`Th73`) — `f is one-to-one ∧ x ∈ rng f → card (f " {x}) = 1`. -/
theorem th73 {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h11 : FUNCT_1.isOneToOne f)
    (hx : x ∈ RELAT_1.rng f) :
    CARD_1.card (RELAT_1.invimage f (TARSKI.singleton x)) = CARD_1.num1 :=
  (th8 hf).mp h11 x hx

/-! ### 4-tuples and 5-tuples (`Def7`–`Def8`, `Th74`–`Th81`) -/

/-- `FINSEQ_4:def 7` — `<*x1, x2, x3, x4*> = <*x1, x2, x3*> ^ <*x4*>`. -/
noncomputable def quadSeq (x1 x2 x3 x4 : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSEQ_1.concat (FINSEQ_1.tripleSeq x1 x2 x3) (FINSEQ_1.singletonSeq x4)

/-- `FINSEQ_4:def 8` — `<*x1, x2, x3, x4, x5*> = <*x1, x2, x3, x4*> ^ <*x5*>`. -/
noncomputable def quintSeq (x1 x2 x3 x4 x5 : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSEQ_1.concat (quadSeq x1 x2 x3 x4) (FINSEQ_1.singletonSeq x5)

theorem quadSeq_isFinSequence (x1 x2 x3 x4 : TarskiSet.{u}) :
    FINSEQ_1.isFinSequence (quadSeq x1 x2 x3 x4) :=
  FINSEQ_1.concat_isFinSequence (FINSEQ_1.tripleSeq_isFinSequence x1 x2 x3) (FINSEQ_1.singletonSeq_isFinSequence x4)

theorem quintSeq_isFinSequence (x1 x2 x3 x4 x5 : TarskiSet.{u}) :
    FINSEQ_1.isFinSequence (quintSeq x1 x2 x3 x4 x5) :=
  FINSEQ_1.concat_isFinSequence (quadSeq_isFinSequence x1 x2 x3 x4) (FINSEQ_1.singletonSeq_isFinSequence x5)

theorem quadSeq_isFinSequenceOf {D x1 x2 x3 x4 : TarskiSet.{u}}
    (h1 : x1 ∈ D) (h2 : x2 ∈ D) (h3 : x3 ∈ D) (h4 : x4 ∈ D) :
    FINSEQ_1.isFinSequenceOf D (quadSeq x1 x2 x3 x4) := by
  have hq := quadSeq_isFinSequence x1 x2 x3 x4
  refine ⟨hq, fun z hz => ?_⟩
  rw [quadSeq, FINSEQ_1.th31 (FINSEQ_1.tripleSeq_isFinSequence x1 x2 x3) (FINSEQ_1.singletonSeq_isFinSequence x4)] at hz
  rcases (XBOOLE_0.def3 _ _ z).mp hz with hL | hR
  · rw [FINSEQ_1.tripleSeq, FINSEQ_1.th31 (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence x1) (FINSEQ_1.singletonSeq_isFinSequence x2)) (FINSEQ_1.singletonSeq_isFinSequence x3)] at hL
    rcases (XBOOLE_0.def3 _ _ z).mp hL with hL1 | hL2
    · rw [FINSEQ_1.th31 (FINSEQ_1.singletonSeq_isFinSequence x1) (FINSEQ_1.singletonSeq_isFinSequence x2)] at hL1
      rcases (XBOOLE_0.def3 _ _ z).mp hL1 with ha | hb
      · rw [((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence x1)).mp rfl).2] at ha
        exact ((TARSKI.def1 x1 z).mp ha) ▸ h1
      · rw [((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence x2)).mp rfl).2] at hb
        exact ((TARSKI.def1 x2 z).mp hb) ▸ h2
    · rw [((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence x3)).mp rfl).2] at hL2
      exact ((TARSKI.def1 x3 z).mp hL2) ▸ h3
  · rw [((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence x4)).mp rfl).2] at hR
    exact ((TARSKI.def1 x4 z).mp hR) ▸ h4

theorem quintSeq_isFinSequenceOf {D x1 x2 x3 x4 x5 : TarskiSet.{u}}
    (h1 : x1 ∈ D) (h2 : x2 ∈ D) (h3 : x3 ∈ D) (h4 : x4 ∈ D) (h5 : x5 ∈ D) :
    FINSEQ_1.isFinSequenceOf D (quintSeq x1 x2 x3 x4 x5) := by
  have hq := quintSeq_isFinSequence x1 x2 x3 x4 x5
  refine ⟨hq, fun z hz => ?_⟩
  rw [quintSeq, FINSEQ_1.th31 (quadSeq_isFinSequence x1 x2 x3 x4) (FINSEQ_1.singletonSeq_isFinSequence x5)] at hz
  rcases (XBOOLE_0.def3 _ _ z).mp hz with hL | hR
  · exact (quadSeq_isFinSequenceOf h1 h2 h3 h4).2 z hL
  · rw [((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence x5)).mp rfl).2] at hR
    exact ((TARSKI.def1 x5 z).mp hR) ▸ h5

/-- `FINSEQ_4:74` (`Th74`) — Associative decompositions of `<*x1, x2, x3, x4*>`. -/
theorem th74 (x1 x2 x3 x4 : TarskiSet.{u}) :
    quadSeq x1 x2 x3 x4 = FINSEQ_1.concat (FINSEQ_1.tripleSeq x1 x2 x3) (FINSEQ_1.singletonSeq x4) ∧
    quadSeq x1 x2 x3 x4 = FINSEQ_1.concat (FINSEQ_1.pairSeq x1 x2) (FINSEQ_1.pairSeq x3 x4) ∧
    quadSeq x1 x2 x3 x4 = FINSEQ_1.concat (FINSEQ_1.singletonSeq x1) (FINSEQ_1.tripleSeq x2 x3 x4) ∧
    quadSeq x1 x2 x3 x4 = FINSEQ_1.concat (FINSEQ_1.concat (FINSEQ_1.concat (FINSEQ_1.singletonSeq x1) (FINSEQ_1.singletonSeq x2)) (FINSEQ_1.singletonSeq x3)) (FINSEQ_1.singletonSeq x4) := by
  have s1 := FINSEQ_1.singletonSeq_isFinSequence x1
  have s2 := FINSEQ_1.singletonSeq_isFinSequence x2
  have s3 := FINSEQ_1.singletonSeq_isFinSequence x3
  have s4 := FINSEQ_1.singletonSeq_isFinSequence x4
  have p12 := FINSEQ_1.pairSeq_isFinSequence x1 x2
  refine ⟨rfl, ?_, ?_, rfl⟩
  · exact FINSEQ_1.th32 p12 s3 s4
  · have h1 : quadSeq x1 x2 x3 x4 = FINSEQ_1.concat (FINSEQ_1.pairSeq x1 x2) (FINSEQ_1.pairSeq x3 x4) :=
      FINSEQ_1.th32 p12 s3 s4
    rw [h1]
    exact (FINSEQ_1.th32 s1 s2 (FINSEQ_1.pairSeq_isFinSequence x3 x4)).trans
      (congrArg (FINSEQ_1.concat (FINSEQ_1.singletonSeq x1)) (FINSEQ_1.th32 s2 s3 s4).symm)

/-- `FINSEQ_4:75` (`Th75`) — Associative decompositions of `<*x1, x2, x3, x4, x5*>`. -/
theorem th75 (x1 x2 x3 x4 x5 : TarskiSet.{u}) :
    quintSeq x1 x2 x3 x4 x5 = FINSEQ_1.concat (FINSEQ_1.tripleSeq x1 x2 x3) (FINSEQ_1.pairSeq x4 x5) ∧
    quintSeq x1 x2 x3 x4 x5 = FINSEQ_1.concat (quadSeq x1 x2 x3 x4) (FINSEQ_1.singletonSeq x5) ∧
    quintSeq x1 x2 x3 x4 x5 = FINSEQ_1.concat (FINSEQ_1.concat (FINSEQ_1.concat (FINSEQ_1.concat (FINSEQ_1.singletonSeq x1) (FINSEQ_1.singletonSeq x2)) (FINSEQ_1.singletonSeq x3)) (FINSEQ_1.singletonSeq x4)) (FINSEQ_1.singletonSeq x5) ∧
    quintSeq x1 x2 x3 x4 x5 = FINSEQ_1.concat (FINSEQ_1.pairSeq x1 x2) (FINSEQ_1.tripleSeq x3 x4 x5) ∧
    quintSeq x1 x2 x3 x4 x5 = FINSEQ_1.concat (FINSEQ_1.singletonSeq x1) (quadSeq x2 x3 x4 x5) := by
  have s1 := FINSEQ_1.singletonSeq_isFinSequence x1
  have s4 := FINSEQ_1.singletonSeq_isFinSequence x4
  have s5 := FINSEQ_1.singletonSeq_isFinSequence x5
  have p12 := FINSEQ_1.pairSeq_isFinSequence x1 x2
  have p34 := FINSEQ_1.pairSeq_isFinSequence x3 x4
  have t123 := FINSEQ_1.tripleSeq_isFinSequence x1 x2 x3
  have t234 := FINSEQ_1.tripleSeq_isFinSequence x2 x3 x4
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  · exact FINSEQ_1.th32 t123 s4 s5
  · unfold quintSeq
    rw [(th74 x1 x2 x3 x4).2.1]
    exact FINSEQ_1.th32 p12 p34 s5
  · unfold quintSeq
    rw [(th74 x1 x2 x3 x4).2.2.1]
    exact FINSEQ_1.th32 s1 t234 s5

private theorem num1_isNatural : ORDINAL1.isNatural CARD_1.num1 := one_eq_num1 ▸ one_isNatural

private theorem num2_eq_add : CARD_1.num2 = FUNCT_3.one +ᶜ FUNCT_3.one := by
  have h : CARD_1.num2 = CARD_1.num1 +ᶜ FUNCT_3.one := NAT_1.th38 num1_isNatural
  rwa [← one_eq_num1] at h

private theorem num3_eq_add : CARD_1.num3 = CARD_1.num2 +ᶜ FUNCT_3.one := by
  rw [← NAT_1.th38 num2_isNatural]; rfl

private theorem num4_eq_add : CARD_1.num4 = CARD_1.num3 +ᶜ FUNCT_3.one := by
  rw [← NAT_1.th38 num3_isNatural]; rfl

private theorem num5_eq_add : CARD_1.num5 = CARD_1.num4 +ᶜ FUNCT_3.one := by
  rw [← NAT_1.th38 num4_isNatural]; rfl

/-- `FINSEQ_4:76` (`Th76`) — `p = <*x1, x2, x3, x4*> ↔ len p = 4 ∧ p.1 = x1 ∧ p.2 = x2 ∧ p.3 = x3 ∧ p.4 = x4`. -/
theorem th76 {p x1 x2 x3 x4 : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    p = quadSeq x1 x2 x3 x4 ↔
      FINSEQ_1.len p = CARD_1.num4 ∧
      FUNCT_1.apply p FUNCT_3.one = x1 ∧ FUNCT_1.apply p CARD_1.num2 = x2 ∧
      FUNCT_1.apply p CARD_1.num3 = x3 ∧ FUNCT_1.apply p CARD_1.num4 = x4 := by
  have ht := FINSEQ_1.tripleSeq_isFinSequence x1 x2 x3
  have hs := FINSEQ_1.singletonSeq_isFinSequence x4
  have hq := quadSeq_isFinSequence x1 x2 x3 x4
  have ht45 := (FINSEQ_1.th45 ht).mp rfl
  have hq_len : FINSEQ_1.len (quadSeq x1 x2 x3 x4) = CARD_1.num4 := by
    rw [quadSeq, FINSEQ_1.th22 ht hs, ht45.1, ((FINSEQ_1.th39 hs).mp rfl).1, ← num4_eq_add]
  have h1le2 : FUNCT_3.one ≤ᵉ CARD_1.num2 := num2_eq_add.symm ▸ nat_le_add_right one_isNatural one_isNatural
  have h2le3 : CARD_1.num2 ≤ᵉ CARD_1.num3 := num3_eq_add.symm ▸ nat_le_add_right num2_isNatural one_isNatural
  have h1le3 := nat_le_trans one_isNatural num2_isNatural num3_isNatural h1le2 h2le3
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.tripleSeq x1 x2 x3) :=
    (FINSEQ_3.th25 ht one_isNatural).mpr ⟨nat_le_refl one_isNatural, ht45.1.symm ▸ h1le3⟩
  have h2d : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq x1 x2 x3) :=
    (FINSEQ_3.th25 ht num2_isNatural).mpr ⟨h1le2, ht45.1.symm ▸ h2le3⟩
  have h3d : CARD_1.num3 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq x1 x2 x3) :=
    (FINSEQ_3.th25 ht num3_isNatural).mpr ⟨h1le3, ht45.1.symm ▸ nat_le_refl num3_isNatural⟩
  have hq1 : FUNCT_1.apply (quadSeq x1 x2 x3 x4) FUNCT_3.one = x1 :=
    ((FINSEQ_1.def7 ht hs).2.1 FUNCT_3.one h1d).trans ht45.2.1
  have hq2 : FUNCT_1.apply (quadSeq x1 x2 x3 x4) CARD_1.num2 = x2 :=
    ((FINSEQ_1.def7 ht hs).2.1 CARD_1.num2 h2d).trans ht45.2.2.1
  have hq3 : FUNCT_1.apply (quadSeq x1 x2 x3 x4) CARD_1.num3 = x3 :=
    ((FINSEQ_1.def7 ht hs).2.1 CARD_1.num3 h3d).trans ht45.2.2.2
  have hq4 : FUNCT_1.apply (quadSeq x1 x2 x3 x4) CARD_1.num4 = x4 := by
    rw [quadSeq, num4_eq_add, ← ht45.1]; exact FINSEQ_1.th42 ht x4
  constructor
  · rintro rfl; exact ⟨hq_len, hq1, hq2, hq3, hq4⟩
  · rintro ⟨hl, ha1, ha2, ha3, ha4⟩
    refine finSeq_eq_of_len_apply hp hq (hl.trans hq_len.symm) fun k hk => ?_
    rw [hl] at hk
    have hkN := mem_seg_isNatural hk
    have ⟨h1k, hk4⟩ := ((FINSEQ_1.def1 _ k).mp hk).2
    by_cases h4 : k = CARD_1.num4
    · rw [h4, ha4, hq4]
    · have hk3 : k ≤ᵉ CARD_1.num3 := (NAT_1.th13 hkN num3_isNatural).mp (num4_eq_add ▸ ⟨hk4, h4⟩)
      by_cases h3 : k = CARD_1.num3
      · rw [h3, ha3, hq3]
      · have hk2 : k ≤ᵉ CARD_1.num2 := (NAT_1.th13 hkN num2_isNatural).mp (num3_eq_add ▸ ⟨hk3, h3⟩)
        by_cases h2 : k = CARD_1.num2
        · rw [h2, ha2, hq2]
        · have hk1 : k ≤ᵉ FUNCT_3.one := (NAT_1.th13 hkN one_isNatural).mp (num2_eq_add ▸ ⟨hk2, h2⟩)
          have h1 : k = FUNCT_3.one := nat_le_antisymm hkN one_isNatural hk1 h1k
          rw [h1, ha1, hq1]

-- FINSEQ_4:77 is canceled in MML.

/-- `FINSEQ_4:78` (`Th78`) — `p = <*x1, x2, x3, x4, x5*> ↔ len p = 5 ∧ p.1 = x1 ∧ ... ∧ p.5 = x5`. -/
theorem th78 {p x1 x2 x3 x4 x5 : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    p = quintSeq x1 x2 x3 x4 x5 ↔
      FINSEQ_1.len p = CARD_1.num5 ∧
      FUNCT_1.apply p FUNCT_3.one = x1 ∧ FUNCT_1.apply p CARD_1.num2 = x2 ∧
      FUNCT_1.apply p CARD_1.num3 = x3 ∧ FUNCT_1.apply p CARD_1.num4 = x4 ∧
      FUNCT_1.apply p CARD_1.num5 = x5 := by
  have hq := quadSeq_isFinSequence x1 x2 x3 x4
  have hs := FINSEQ_1.singletonSeq_isFinSequence x5
  have h5 := quintSeq_isFinSequence x1 x2 x3 x4 x5
  have hq76 := (th76 hq).mp rfl
  have h5_len : FINSEQ_1.len (quintSeq x1 x2 x3 x4 x5) = CARD_1.num5 := by
    rw [quintSeq, FINSEQ_1.th22 hq hs, hq76.1, ((FINSEQ_1.th39 hs).mp rfl).1, ← num5_eq_add]
  have h1le2 : FUNCT_3.one ≤ᵉ CARD_1.num2 := num2_eq_add.symm ▸ nat_le_add_right one_isNatural one_isNatural
  have h2le3 : CARD_1.num2 ≤ᵉ CARD_1.num3 := num3_eq_add.symm ▸ nat_le_add_right num2_isNatural one_isNatural
  have h3le4 : CARD_1.num3 ≤ᵉ CARD_1.num4 := num4_eq_add.symm ▸ nat_le_add_right num3_isNatural one_isNatural
  have h1le3 := nat_le_trans one_isNatural num2_isNatural num3_isNatural h1le2 h2le3
  have h1le4 := nat_le_trans one_isNatural num3_isNatural num4_isNatural h1le3 h3le4
  have h2le4 := nat_le_trans num2_isNatural num3_isNatural num4_isNatural h2le3 h3le4
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (quadSeq x1 x2 x3 x4) :=
    (FINSEQ_3.th25 hq one_isNatural).mpr ⟨nat_le_refl one_isNatural, hq76.1.symm ▸ h1le4⟩
  have h2d : CARD_1.num2 ∈ RELAT_1.dom (quadSeq x1 x2 x3 x4) :=
    (FINSEQ_3.th25 hq num2_isNatural).mpr ⟨h1le2, hq76.1.symm ▸ h2le4⟩
  have h3d : CARD_1.num3 ∈ RELAT_1.dom (quadSeq x1 x2 x3 x4) :=
    (FINSEQ_3.th25 hq num3_isNatural).mpr ⟨h1le3, hq76.1.symm ▸ h3le4⟩
  have h4d : CARD_1.num4 ∈ RELAT_1.dom (quadSeq x1 x2 x3 x4) :=
    (FINSEQ_3.th25 hq num4_isNatural).mpr ⟨h1le4, hq76.1.symm ▸ nat_le_refl num4_isNatural⟩
  have ha1 : FUNCT_1.apply (quintSeq x1 x2 x3 x4 x5) FUNCT_3.one = x1 :=
    ((FINSEQ_1.def7 hq hs).2.1 FUNCT_3.one h1d).trans hq76.2.1
  have ha2 : FUNCT_1.apply (quintSeq x1 x2 x3 x4 x5) CARD_1.num2 = x2 :=
    ((FINSEQ_1.def7 hq hs).2.1 CARD_1.num2 h2d).trans hq76.2.2.1
  have ha3 : FUNCT_1.apply (quintSeq x1 x2 x3 x4 x5) CARD_1.num3 = x3 :=
    ((FINSEQ_1.def7 hq hs).2.1 CARD_1.num3 h3d).trans hq76.2.2.2.1
  have ha4 : FUNCT_1.apply (quintSeq x1 x2 x3 x4 x5) CARD_1.num4 = x4 :=
    ((FINSEQ_1.def7 hq hs).2.1 CARD_1.num4 h4d).trans hq76.2.2.2.2
  have ha5 : FUNCT_1.apply (quintSeq x1 x2 x3 x4 x5) CARD_1.num5 = x5 := by
    rw [quintSeq, num5_eq_add, ← hq76.1]; exact FINSEQ_1.th42 hq x5
  constructor
  · rintro rfl; exact ⟨h5_len, ha1, ha2, ha3, ha4, ha5⟩
  · rintro ⟨hl, hb1, hb2, hb3, hb4, hb5⟩
    refine finSeq_eq_of_len_apply hp h5 (hl.trans h5_len.symm) fun k hk => ?_
    rw [hl] at hk
    have hkN := mem_seg_isNatural hk
    have ⟨h1k, hk5⟩ := ((FINSEQ_1.def1 _ k).mp hk).2
    by_cases h5e : k = CARD_1.num5
    · rw [h5e, hb5, ha5]
    · have hk4 : k ≤ᵉ CARD_1.num4 := (NAT_1.th13 hkN num4_isNatural).mp (num5_eq_add ▸ ⟨hk5, h5e⟩)
      by_cases h4e : k = CARD_1.num4
      · rw [h4e, hb4, ha4]
      · have hk3 : k ≤ᵉ CARD_1.num3 := (NAT_1.th13 hkN num3_isNatural).mp (num4_eq_add ▸ ⟨hk4, h4e⟩)
        by_cases h3e : k = CARD_1.num3
        · rw [h3e, hb3, ha3]
        · have hk2 : k ≤ᵉ CARD_1.num2 := (NAT_1.th13 hkN num2_isNatural).mp (num3_eq_add ▸ ⟨hk3, h3e⟩)
          by_cases h2e : k = CARD_1.num2
          · rw [h2e, hb2, ha2]
          · have hk1 : k ≤ᵉ FUNCT_3.one := (NAT_1.th13 hkN one_isNatural).mp (num2_eq_add ▸ ⟨hk2, h2e⟩)
            have h1e : k = FUNCT_3.one := nat_le_antisymm hkN one_isNatural hk1 h1k
            rw [h1e, hb1, ha1]

-- FINSEQ_4:79 is canceled in MML.

/-- `FINSEQ_4:80` (`Th80`) — `<*y1, y2, y3, y4*>/.1 = y1 ∧ ... ∧ /.4 = y4`. -/
theorem th80 {ND y1 y2 y3 y4 : TarskiSet.{u}} (_hND : ND ≠ ∅)
    (_h1 : y1 ∈ ND) (_h2 : y2 ∈ ND) (_h3 : y3 ∈ ND) (_h4 : y4 ∈ ND) :
    PARTFUN1.apply_at (quadSeq y1 y2 y3 y4) FUNCT_3.one = y1 ∧
    PARTFUN1.apply_at (quadSeq y1 y2 y3 y4) CARD_1.num2 = y2 ∧
    PARTFUN1.apply_at (quadSeq y1 y2 y3 y4) CARD_1.num3 = y3 ∧
    PARTFUN1.apply_at (quadSeq y1 y2 y3 y4) CARD_1.num4 = y4 :=
  ((th76 (quadSeq_isFinSequence y1 y2 y3 y4)).mp rfl).2

/-- `FINSEQ_4:81` (`Th81`) — `<*y1, y2, y3, y4, y5*>/.1 = y1 ∧ ... ∧ /.5 = y5`. -/
theorem th81 {ND y1 y2 y3 y4 y5 : TarskiSet.{u}} (_hND : ND ≠ ∅)
    (_h1 : y1 ∈ ND) (_h2 : y2 ∈ ND) (_h3 : y3 ∈ ND) (_h4 : y4 ∈ ND) (_h5 : y5 ∈ ND) :
    PARTFUN1.apply_at (quintSeq y1 y2 y3 y4 y5) FUNCT_3.one = y1 ∧
    PARTFUN1.apply_at (quintSeq y1 y2 y3 y4 y5) CARD_1.num2 = y2 ∧
    PARTFUN1.apply_at (quintSeq y1 y2 y3 y4 y5) CARD_1.num3 = y3 ∧
    PARTFUN1.apply_at (quintSeq y1 y2 y3 y4 y5) CARD_1.num4 = y4 ∧
    PARTFUN1.apply_at (quintSeq y1 y2 y3 y4 y5) CARD_1.num5 = y5 :=
  ((th78 (quintSeq_isFinSequence y1 y2 y3 y4 y5)).mp rfl).2

/-! ### Schemes and prefix / bijection / partition theorems (`Sch1`, `Th82`–`Th91`, `PiLambdaD`) -/

/-- `FINSEQ_4:sch 1` (`Sch1`) — Choice of a `FinSequence of D` of length `N` satisfying `P[n, f/.n]`. -/
theorem sch_Sch1 {D N : TarskiSet.{u}} (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (_hD : D ≠ ∅) (hN : ORDINAL1.isNatural N)
    (hEx : ∀ n, n ∈ FINSEQ_1.Seg N → ∃ d, d ∈ D ∧ P n d) :
    ∃ f, FINSEQ_1.isFinSequenceOf D f ∧ FINSEQ_1.len f = N ∧
      ∀ n, n ∈ FINSEQ_1.Seg N → P n (PARTFUN1.apply_at f n) := by
  classical
  let F : TarskiSet.{u} → TarskiSet.{u} := fun n =>
    if h : n ∈ FINSEQ_1.Seg N then Classical.choose (hEx n h) else ∅
  obtain ⟨f, hf_fn, hf_dom, hf_app⟩ := FUNCT_1.sch_Lambda (FINSEQ_1.Seg N) F
  have hf_fs : FINSEQ_1.isFinSequence f := ⟨hf_fn, N, hN, hf_dom⟩
  have hf_len : FINSEQ_1.len f = N :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hf_fs) hN ((FINSEQ_1.def3 hf_fs).trans hf_dom)
  have hf_rng : RELAT_1.rng f ⊆ D := fun y hy => by
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hf_fn.2).mp hy
    have hnS : n ∈ FINSEQ_1.Seg N := hf_dom ▸ hn
    rw [hf_app n hnS]; dsimp only [F]; rw [dite_eq_left hnS]
    exact (Classical.choose_spec (hEx n hnS)).1
  refine ⟨f, ⟨hf_fs, hf_rng⟩, hf_len, fun n hnS => ?_⟩
  change P n (FUNCT_1.apply f n)
  rw [hf_app n hnS]; dsimp only [F]; rw [dite_eq_left hnS]
  exact (Classical.choose_spec (hEx n hnS)).2

/-- `FINSEQ_4:82` (`Th82`) — `p ⊆ q → ∃ p', p ^ p' = q`. -/
theorem th82 {D p q : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D q)
    (hsub : p ⊆ q) :
    ∃ p', FINSEQ_1.isFinSequenceOf D p' ∧ FINSEQ_1.concat p p' = q := by
  have hdom_sub : RELAT_1.dom p ⊆ RELAT_1.dom q := (RELAT_1.th11 hsub).1
  have hlen_le : FINSEQ_1.len p ≤ᵉ FINSEQ_1.len q := by
    rw [← FINSEQ_1.def3 hp.1, ← FINSEQ_1.def3 hq.1] at hdom_sub
    rcases nat_le_total (FINSEQ_1.len_isNatural hp.1) (FINSEQ_1.len_isNatural hq.1) with h | h
    · exact h
    · by_cases hpe : FINSEQ_1.len p = ∅
      · rw [hpe]; exact zero_le_nat (FINSEQ_1.len_isNatural hq.1)
      · have h1p : FUNCT_3.one ≤ᵉ FINSEQ_1.len p := by
          rcases nat_le_total one_isNatural (FINSEQ_1.len_isNatural hp.1) with h1 | h1
          · exact h1
          · by_cases h1e : FINSEQ_1.len p = FUNCT_3.one
            · exact h1e.symm ▸ nat_le_refl one_isNatural
            · exfalso
              have hlt1 : FINSEQ_1.len p <ᵉ (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one := by
                rw [nat_zero_add one_isNatural]; exact ⟨h1, h1e⟩
              exact hpe (nat_le_antisymm (FINSEQ_1.len_isNatural hp.1) zero_isNatural
                ((NAT_1.th13 (FINSEQ_1.len_isNatural hp.1) zero_isNatural).mp hlt1) (zero_le_nat (FINSEQ_1.len_isNatural hp.1)))
        have hm : FINSEQ_1.len p ∈ FINSEQ_1.Seg (FINSEQ_1.len p) :=
          (FINSEQ_1.def1 _ _).mpr ⟨FINSEQ_1.len_isNatural hp.1, h1p, nat_le_refl (FINSEQ_1.len_isNatural hp.1)⟩
        exact ((FINSEQ_1.def1 _ _).mp (hdom_sub _ hm)).2.2
  let m := FINSEQ_1.len q -ᶜ FINSEQ_1.len p
  have hmN : ORDINAL1.isNatural m := nat_sub_isNatural (FINSEQ_1.len_isNatural hq.1) (FINSEQ_1.len_isNatural hp.1) hlen_le
  obtain ⟨p', hp'_fn, hp'_dom, hp'_app⟩ :=
    FUNCT_1.sch_Lambda (FINSEQ_1.Seg m) (fun k => FUNCT_1.apply q (FINSEQ_1.len p +ᶜ k))
  have hp'_fs : FINSEQ_1.isFinSequence p' := ⟨hp'_fn, m, hmN, hp'_dom⟩
  have hp'_len : FINSEQ_1.len p' = m :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hp'_fs) hmN ((FINSEQ_1.def3 hp'_fs).trans hp'_dom)
  have hshift_in : ∀ k, k ∈ FINSEQ_1.Seg m → FINSEQ_1.len p +ᶜ k ∈ RELAT_1.dom q := fun k hk => by
    have hkN := mem_seg_isNatural hk
    have ⟨h1k, hkm⟩ := ((FINSEQ_1.def1 _ k).mp hk).2
    refine (FINSEQ_3.th25 hq.1 (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp.1) hkN)).mpr ⟨?_, ?_⟩
    · rw [XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hp.1)) (nat_isComplex hkN)]
      exact nat_le_trans one_isNatural hkN (NAT_1.add_isNatural hkN (FINSEQ_1.len_isNatural hp.1)) h1k
        (nat_le_add_right hkN (FINSEQ_1.len_isNatural hp.1))
    · have h1 := XREAL_1.th7 (nat_isReal (FINSEQ_1.len_isNatural hp.1)) (nat_isReal (FINSEQ_1.len_isNatural hp.1))
        (nat_isReal hkN) (nat_isReal hmN) (nat_le_refl (FINSEQ_1.len_isNatural hp.1)) hkm
      rwa [XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hp.1)) (nat_isComplex hmN),
           nat_sub_add_cancel (FINSEQ_1.len_isNatural hq.1) (FINSEQ_1.len_isNatural hp.1) hlen_le] at h1
  have hp'_rng : RELAT_1.rng p' ⊆ D := fun y hy => by
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hp'_fn.2).mp hy
    have hkS : k ∈ FINSEQ_1.Seg m := hp'_dom ▸ hk
    rw [hp'_app k hkS]
    exact hq.2 _ ((FUNCT_1.def3 hq.1.1.2).mpr ⟨_, hshift_in k hkS, rfl⟩)
  refine ⟨p', ⟨hp'_fs, hp'_rng⟩, ?_⟩
  have hc_len : FINSEQ_1.len (FINSEQ_1.concat p p') = FINSEQ_1.len q := by
    rw [FINSEQ_1.th22 hp.1 hp'_fs, hp'_len,
        XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hp.1)) (nat_isComplex hmN),
        nat_sub_add_cancel (FINSEQ_1.len_isNatural hq.1) (FINSEQ_1.len_isNatural hp.1) hlen_le]
  refine finSeq_eq_of_len_apply (FINSEQ_1.concat_isFinSequence hp.1 hp'_fs) hq.1 hc_len fun k hk => ?_
  rw [hc_len] at hk
  have hkN := mem_seg_isNatural hk
  have ⟨h1k, hkq⟩ := ((FINSEQ_1.def1 _ k).mp hk).2
  by_cases hkp : k ≤ᵉ FINSEQ_1.len p
  · have hkd : k ∈ RELAT_1.dom p := (FINSEQ_3.th25 hp.1 hkN).mpr ⟨h1k, hkp⟩
    rw [(FINSEQ_1.def7 hp.1 hp'_fs).2.1 k hkd]
    exact ((GRFUNC_1.th2 hp.1.1 hq.1.1).mp hsub).2 k hkd
  · have hpk : FINSEQ_1.len p <ᵉ k := by
      rcases nat_le_total (FINSEQ_1.len_isNatural hp.1) hkN with h | h
      · exact ⟨h, fun heq => hkp (heq ▸ nat_le_refl (FINSEQ_1.len_isNatural hp.1))⟩
      · exact absurd h hkp
    let j := k -ᶜ FINSEQ_1.len p
    have hjN : ORDINAL1.isNatural j := nat_sub_isNatural hkN (FINSEQ_1.len_isNatural hp.1) hpk.1
    have h1j : FUNCT_3.one ≤ᵉ j := by
      have hne0 : j ≠ ∅ := fun h0 => by
        have hsub' : j +ᶜ FINSEQ_1.len p = k := nat_sub_add_cancel hkN (FINSEQ_1.len_isNatural hp.1) hpk.1
        rw [h0, nat_zero_add (FINSEQ_1.len_isNatural hp.1)] at hsub'
        exact hpk.2 hsub'
      rcases nat_le_total one_isNatural hjN with h | h
      · exact h
      · by_cases hj1 : j = FUNCT_3.one
        · exact hj1.symm ▸ nat_le_refl one_isNatural
        · exfalso
          have hlt1 : j <ᵉ (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one := by
            rw [nat_zero_add one_isNatural]; exact ⟨h, hj1⟩
          exact hne0 (nat_le_antisymm hjN zero_isNatural ((NAT_1.th13 hjN zero_isNatural).mp hlt1) (zero_le_nat hjN))
    have hjm : j ≤ᵉ m := by
      have h1 : j +ᶜ FINSEQ_1.len p ≤ᵉ m +ᶜ FINSEQ_1.len p := by
        rw [nat_sub_add_cancel hkN (FINSEQ_1.len_isNatural hp.1) hpk.1,
            nat_sub_add_cancel (FINSEQ_1.len_isNatural hq.1) (FINSEQ_1.len_isNatural hp.1) hlen_le]
        exact hkq
      exact (XREAL_1.th6 (nat_isReal hjN) (nat_isReal hmN) (nat_isReal (FINSEQ_1.len_isNatural hp.1))).mpr h1
    have hjS : j ∈ FINSEQ_1.Seg m := (FINSEQ_1.def1 _ j).mpr ⟨hjN, h1j, hjm⟩
    have hjD : j ∈ RELAT_1.dom p' := hp'_dom.symm ▸ hjS
    have hk_eq : k = FINSEQ_1.len p +ᶜ j := by
      rw [XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hp.1)) (nat_isComplex hjN),
          nat_sub_add_cancel hkN (FINSEQ_1.len_isNatural hp.1) hpk.1]
    rw [hk_eq, (FINSEQ_1.def7 hp.1 hp'_fs).2.2 j hjD, hp'_app j hjS]

/-- `FINSEQ_4:83` (`Th83`) — `p ⊆ q ∧ 1 ≤ i ∧ i ≤ len p → q.i = p.i`. -/
theorem th83 {D p q i : TarskiSet.{u}} (_hD : D ≠ ∅)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D q)
    (hi : ORDINAL1.isNatural i) (hsub : p ⊆ q)
    (h1i : FUNCT_3.one ≤ᵉ i) (hil : i ≤ᵉ FINSEQ_1.len p) :
    FUNCT_1.apply q i = FUNCT_1.apply p i :=
  (((GRFUNC_1.th2 hp.1.1 hq.1.1).mp hsub).2 i ((FINSEQ_3.th25 hp.1 hi).mpr ⟨h1i, hil⟩)).symm

/-- `FINSEQ_4:sch 2` (`PiLambdaD`) — Build a `FinSequence of D` of length `l` with `g/.n = F(n)`. -/
theorem sch_PiLambdaD {D l : TarskiSet.{u}} (F : TarskiSet.{u} → TarskiSet.{u})
    (_hD : D ≠ ∅) (hl : ORDINAL1.isNatural l) (hF : ∀ n, n ∈ FINSEQ_1.Seg l → F n ∈ D) :
    ∃ g, FINSEQ_1.isFinSequenceOf D g ∧ FINSEQ_1.len g = l ∧
      ∀ n, ORDINAL1.isNatural n → n ∈ RELAT_1.dom g → PARTFUN1.apply_at g n = F n := by
  obtain ⟨g, hg_fn, hg_dom, hg_app⟩ := FUNCT_1.sch_Lambda (FINSEQ_1.Seg l) F
  have hg_fs : FINSEQ_1.isFinSequence g := ⟨hg_fn, l, hl, hg_dom⟩
  have hg_len : FINSEQ_1.len g = l :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hg_fs) hl ((FINSEQ_1.def3 hg_fs).trans hg_dom)
  have hg_rng : RELAT_1.rng g ⊆ D := fun y hy => by
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hg_fn.2).mp hy
    rw [hg_app n (hg_dom ▸ hn)]; exact hF n (hg_dom ▸ hn)
  exact ⟨g, ⟨hg_fs, hg_rng⟩, hg_len, fun n _ hn => hg_app n (hg_dom ▸ hn)⟩

/-- `FINSEQ_4:84` (`Th84`) — `m < n → ∃ p ∈ NAT, n = m + p ∧ 1 ≤ p`. -/
theorem th84 {m n : TarskiSet.{u}} (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (hlt : m <ᵉ n) :
    ∃ p, ORDINAL1.isNatural p ∧ n = m +ᶜ p ∧ FUNCT_3.one ≤ᵉ p := by
  obtain ⟨p, hp, heq⟩ := NAT_1.th10 hm hn hlt.1
  have hne0 : p ≠ ∅ := fun h0 => hlt.2 (by rw [heq, h0, nat_add_zero hm])
  have h1p : FUNCT_3.one ≤ᵉ p := by
    rcases nat_le_total one_isNatural hp with h | h
    · exact h
    · by_cases hp1 : p = FUNCT_3.one
      · exact hp1.symm ▸ nat_le_refl one_isNatural
      · exfalso
        have hlt1 : p <ᵉ (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one := by
          rw [nat_zero_add one_isNatural]; exact ⟨h, hp1⟩
        exact hne0 (nat_le_antisymm hp zero_isNatural ((NAT_1.th13 hp zero_isNatural).mp hlt1) (zero_le_nat hp))
  exact ⟨p, hp, heq, h1p⟩

/-- `FINSEQ_4:85` (`Th85`) — Composition of bijections is bijective. -/
theorem th85 {S D1 D2 f1 f2 : TarskiSet.{u}} (_hD1 : D1 ≠ ∅) (hD2 : D2 ≠ ∅)
    (hf1 : FUNCT_2.isFunctionOf f1 S D1) (hf2 : FUNCT_2.isFunctionOf f2 D1 D2)
    (hb1 : FUNCT_2.isBijective f1 D1) (hb2 : FUNCT_2.isBijective f2 D2) :
    FUNCT_2.isBijective (RELAT_1.comp f1 f2) D2 := by
  refine ⟨FUNCT_1.th24 hf1.1.1.2 hf2.1.1.2 hb1.1 hb2.1, ?_⟩
  show RELAT_1.rng (RELAT_1.comp f1 f2) = D2
  have hdom2 : RELAT_1.dom f2 = D1 := hf2.2.1 hD2
  have hrng1 : RELAT_1.rng f1 = D1 := hb1.2
  rw [RELAT_1.th28 (by rw [hdom2, hrng1])]
  exact hb2.2

/-- `FINSEQ_4:86` (`Th86`) — For equivalence relations `E1, E2` on `Y`, `Class E1 = Class E2 → E1 = E2`. -/
theorem th86 {Y E1 E2 : TarskiSet.{u}}
    (hE1 : EQREL_1.isEquivalenceRelation Y E1) (hE2 : EQREL_1.isEquivalenceRelation Y E2)
    (heq : EQREL_1.Classes Y E1 = EQREL_1.Classes Y E2) : E1 = E2 := by
  have hsym : ∀ {E1 E2 : TarskiSet.{u}},
      EQREL_1.isEquivalenceRelation Y E1 → EQREL_1.isEquivalenceRelation Y E2 →
      EQREL_1.Classes Y E1 = EQREL_1.Classes Y E2 → E1 ⊆ E2 := by
    intro E1 E2 h1 h2 hcl z hz
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 Y Y z).mp (h1.1 z hz)
    have hcx_in : EQREL_1.Class E1 x ∈ EQREL_1.Classes Y E1 :=
      (EQREL_1.def3 h1).mpr ⟨x, hx, rfl⟩
    rw [hcl] at hcx_in
    obtain ⟨u, hu, hcu⟩ := (EQREL_1.def3 h2).mp hcx_in
    have hR1 : RELAT_1.isRelation E1 := fun w hw => by
      obtain ⟨a, b, _, _, hab⟩ := (ZFMISC_1.def2 Y Y w).mp (h1.1 w hw); exact ⟨a, b, hab⟩
    have hR2 : RELAT_1.isRelation E2 := fun w hw => by
      obtain ⟨a, b, _, _, hab⟩ := (ZFMISC_1.def2 Y Y w).mp (h2.1 w hw); exact ⟨a, b, hab⟩
    have hx_in : x ∈ EQREL_1.Class E2 u := hcu ▸ (EQREL_1.th20 (EQREL_1.isEquivalenceRelation_isTolerance h1) hx)
    have hy_in : y ∈ EQREL_1.Class E2 u := hcu ▸ ((EQREL_1.th18 hR1 x y).mpr hz)
    have hux : TARSKI.pair u x ∈ E2 := (EQREL_1.th18 hR2 u x).mp hx_in
    have hcu_eq : EQREL_1.Class E2 u = EQREL_1.Class E2 x := (EQREL_1.th35 h2 hu).mp hux
    exact (EQREL_1.th18 hR2 x y).mp (hcu_eq ▸ hy_in)
  exact eq_of_mem fun z => ⟨fun h => hsym hE1 hE2 heq z h, fun h => hsym hE2 hE1 heq.symm z h⟩

/-- `FINSEQ_4:87` (`Th87`) — Every block `Pi` of a partition `PX` of `X` contains an element of `X`. -/
theorem th87 {X PX Pi : TarskiSet.{u}} (_hX : X ≠ ∅)
    (hP : EQREL_1.isPartition X PX) (hPi : Pi ∈ PX) :
    ∃ x, x ∈ X ∧ x ∈ Pi := by
  have hne : Pi ≠ ∅ := (hP.2.2 Pi hPi).1
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hne
  exact ⟨x, ((ZFMISC_1.def1 X Pi).mp (hP.1 Pi hPi)) x hx, hx⟩

/-- `FINSEQ_4:88` (`Th88`) — `card PX ≤ card X` for a partition `PX` of a finite nonempty set `X`. -/
theorem th88 {X PX : TarskiSet.{u}} (hX : X ≠ ∅) (hXf : FINSET_1.isFinite X)
    (hP : EQREL_1.isPartition X PX) :
    CARD_1.card PX ≤ᵉ CARD_1.card X := by
  classical
  have hPXf : FINSET_1.isFinite PX := FINSET_1.subset_isFinite hP.1 (FINSET_1.bool_isFinite hXf)
  let choose_x : TarskiSet.{u} → TarskiSet.{u} := fun Pi =>
    if h : Pi ∈ PX then Classical.choose (th87 hX hP h) else ∅
  obtain ⟨f, hf_fn, hf_dom, hf_app⟩ := FUNCT_1.sch_Lambda PX choose_x
  have hf_rng : RELAT_1.rng f ⊆ X := fun y hy => by
    obtain ⟨Pi, hPi, rfl⟩ := (FUNCT_1.def3 hf_fn.2).mp hy
    have hPi' : Pi ∈ PX := hf_dom ▸ hPi
    rw [hf_app Pi hPi']; dsimp only [choose_x]; rw [dite_eq_left hPi']
    exact (Classical.choose_spec (th87 hX hP hPi')).1
  have hf_11 : FUNCT_1.isOneToOne f := (FUNCT_1.def4 f).mpr fun A B hA hB heq => by
    have hA' : A ∈ PX := hf_dom ▸ hA
    have hB' : B ∈ PX := hf_dom ▸ hB
    rw [hf_app A hA', hf_app B hB'] at heq
    dsimp only [choose_x] at heq; rw [dite_eq_left hA', dite_eq_left hB'] at heq
    have hxA := (Classical.choose_spec (th87 hX hP hA')).2
    have hxB : Classical.choose (th87 hX hP hA') ∈ B := heq ▸ (Classical.choose_spec (th87 hX hP hB')).2
    rcases (hP.2.2 A hA').2 B hB' with hEq | hmiss
    · exact hEq
    · exfalso
      have hm : Classical.choose (th87 hX hP hA') ∈ A ∩ B := (XBOOLE_0.def4 _ _ _).mpr ⟨hxA, hxB⟩
      rw [(XBOOLE_0.def7 A B).mp hmiss] at hm
      exact (XBOOLE_0.empty_iff _).mp hm
  have hsub : CARD_1.card PX ⊆ CARD_1.card X := by
    rw [← hf_dom, ← card_rng_eq_of_oneToOne hf_fn hf_11]
    exact CARD_1.th11 hf_rng
  exact (NAT_1.th39 (card_isNatural_of_finite hPXf) (card_isNatural_of_finite hXf)).mpr hsub

/-- `FINSEQ_4:89` (`Th89`) — `PA1 is_finer_than PA2 → card PA2 ≤ card PA1`. -/
theorem th89 {A PA1 PA2 : TarskiSet.{u}} (hA : A ≠ ∅) (hAf : FINSET_1.isFinite A)
    (hP1 : EQREL_1.isPartition A PA1) (hP2 : EQREL_1.isPartition A PA2)
    (hfiner : SETFAM_1.isFiner PA1 PA2) :
    CARD_1.card PA2 ≤ᵉ CARD_1.card PA1 := by
  classical
  have h1f : FINSET_1.isFinite PA1 := FINSET_1.subset_isFinite hP1.1 (FINSET_1.bool_isFinite hAf)
  have h2f : FINSET_1.isFinite PA2 := FINSET_1.subset_isFinite hP2.1 (FINSET_1.bool_isFinite hAf)
  let F : TarskiSet.{u} → TarskiSet.{u} := fun p1 =>
    if h : p1 ∈ PA1 then Classical.choose (hfiner p1 h) else ∅
  obtain ⟨f, hf_fn, hf_dom, hf_app⟩ := FUNCT_1.sch_Lambda PA1 F
  have hrng : PA2 ⊆ RELAT_1.rng f := fun p2 hp2 => by
    obtain ⟨x, hxA, hxp2⟩ := th87 hA hP2 hp2
    have hxU : x ∈ TARSKI.union PA1 := hP1.2.1.symm ▸ hxA
    obtain ⟨p1, hxp1, hp1⟩ := (TARSKI.def4 PA1 x).mp hxU
    have ⟨hFp2, hsub⟩ := Classical.choose_spec (hfiner p1 hp1)
    have hEq : Classical.choose (hfiner p1 hp1) = p2 := by
      rcases (hP2.2.2 _ hFp2).2 p2 hp2 with heq | hmiss
      · exact heq
      · exfalso
        have hm : x ∈ Classical.choose (hfiner p1 hp1) ∩ p2 := (XBOOLE_0.def4 _ _ x).mpr ⟨hsub x hxp1, hxp2⟩
        rw [(XBOOLE_0.def7 _ _).mp hmiss] at hm
        exact (XBOOLE_0.empty_iff x).mp hm
    refine (FUNCT_1.def3 hf_fn.2).mpr ⟨p1, hf_dom.symm ▸ hp1, ?_⟩
    rw [hf_app p1 hp1]; dsimp only [F]; rw [dite_eq_left hp1]; exact hEq.symm
  have hsub : CARD_1.card PA2 ⊆ CARD_1.card PA1 :=
    XBOOLE_1.th1 (CARD_1.th11 hrng) (hf_dom ▸ CARD_2.th61 hf_fn)
  exact (NAT_1.th39 (card_isNatural_of_finite h2f) (card_isNatural_of_finite h1f)).mpr hsub

/-- `FINSEQ_4:90` (`Th90`) — `PA1 is_finer_than PA2 → ∀ p2 ∈ PA2, ∃ p1 ∈ PA1, p1 ⊆ p2`. -/
theorem th90 {A PA1 PA2 p2 : TarskiSet.{u}} (hA : A ≠ ∅)
    (hP1 : EQREL_1.isPartition A PA1) (hP2 : EQREL_1.isPartition A PA2)
    (hfiner : SETFAM_1.isFiner PA1 PA2) (hp2 : p2 ∈ PA2) :
    ∃ p1, p1 ∈ PA1 ∧ p1 ⊆ p2 := by
  obtain ⟨x, hxA, hxp2⟩ := th87 hA hP2 hp2
  have hxU : x ∈ TARSKI.union PA1 := hP1.2.1.symm ▸ hxA
  obtain ⟨p1, hxp1, hp1⟩ := (TARSKI.def4 PA1 x).mp hxU
  obtain ⟨q2, hq2, hsub⟩ := hfiner p1 hp1
  rcases (hP2.2.2 q2 hq2).2 p2 hp2 with heq | hmiss
  · exact ⟨p1, hp1, heq ▸ hsub⟩
  · exfalso
    have hm : x ∈ q2 ∩ p2 := (XBOOLE_0.def4 _ _ x).mpr ⟨hsub x hxp1, hxp2⟩
    rw [(XBOOLE_0.def7 q2 p2).mp hmiss] at hm
    exact (XBOOLE_0.empty_iff x).mp hm

/-- `FINSEQ_4:91` (`Th91`) — `PA1 is_finer_than PA2 ∧ card PA1 = card PA2 → PA1 = PA2`. -/
theorem th91 {A PA1 PA2 : TarskiSet.{u}} (hA : A ≠ ∅) (hAf : FINSET_1.isFinite A)
    (hP1 : EQREL_1.isPartition A PA1) (hP2 : EQREL_1.isPartition A PA2)
    (hfiner : SETFAM_1.isFiner PA1 PA2) (hcard : CARD_1.card PA1 = CARD_1.card PA2) :
    PA1 = PA2 := by
  classical
  have h1f : FINSET_1.isFinite PA1 := FINSET_1.subset_isFinite hP1.1 (FINSET_1.bool_isFinite hAf)
  have h2f : FINSET_1.isFinite PA2 := FINSET_1.subset_isFinite hP2.1 (FINSET_1.bool_isFinite hAf)
  let F : TarskiSet.{u} → TarskiSet.{u} := fun p1 =>
    if h : p1 ∈ PA1 then Classical.choose (hfiner p1 h) else ∅
  obtain ⟨f, hf_fn, hf_dom, hf_app⟩ := FUNCT_1.sch_Lambda PA1 F
  have hf_rng_sub : RELAT_1.rng f ⊆ PA2 := fun y hy => by
    obtain ⟨p1, hp1, rfl⟩ := (FUNCT_1.def3 hf_fn.2).mp hy
    have hp1' : p1 ∈ PA1 := hf_dom ▸ hp1
    rw [hf_app p1 hp1']; dsimp only [F]; rw [dite_eq_left hp1']
    exact (Classical.choose_spec (hfiner p1 hp1')).1
  have hf_rng_sup : PA2 ⊆ RELAT_1.rng f := fun p2 hp2 => by
    obtain ⟨p1, hp1, hsub⟩ := th90 hA hP1 hP2 hfiner hp2
    have ⟨hFp2, hsubF⟩ := Classical.choose_spec (hfiner p1 hp1)
    obtain ⟨x, _, hxp1⟩ := th87 hA hP1 hp1
    have hEq : Classical.choose (hfiner p1 hp1) = p2 := by
      rcases (hP2.2.2 _ hFp2).2 p2 hp2 with heq | hmiss
      · exact heq
      · exfalso
        have hm : x ∈ Classical.choose (hfiner p1 hp1) ∩ p2 := (XBOOLE_0.def4 _ _ x).mpr ⟨hsubF x hxp1, hsub x hxp1⟩
        rw [(XBOOLE_0.def7 _ _).mp hmiss] at hm
        exact (XBOOLE_0.empty_iff x).mp hm
    refine (FUNCT_1.def3 hf_fn.2).mpr ⟨p1, hf_dom.symm ▸ hp1, ?_⟩
    rw [hf_app p1 hp1]; dsimp only [F]; rw [dite_eq_left hp1]; exact hEq.symm
  have hf_rng : RELAT_1.rng f = PA2 := eq_of_mem fun z => ⟨fun h => hf_rng_sub z h, fun h => hf_rng_sup z h⟩
  have hf_rel : RELSET_1.isRelationOf f PA1 PA2 := fun z hz => by
    obtain ⟨a, b, rfl⟩ := hf_fn.1 z hz
    have ha : a ∈ PA1 := hf_dom ▸ (RELAT_1.dom_iff f a).mpr ⟨b, hz⟩
    have hb : b ∈ PA2 := hf_rng_sub b ((RELAT_1.rng_iff f b).mpr ⟨a, hz⟩)
    exact (ZFMISC_1.def2 PA1 PA2 _).mpr ⟨a, b, ha, hb, rfl⟩
  have hPA2_ne : PA2 ≠ ∅ := fun he => by
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hA
    have hxU : x ∈ TARSKI.union PA2 := hP2.2.1.symm ▸ hx
    obtain ⟨p2, _, hp2⟩ := (TARSKI.def4 PA2 x).mp hxU
    rw [he] at hp2; exact (XBOOLE_0.empty_iff p2).mp hp2
  have hf_fun : FUNCT_2.isFunctionOf f PA1 PA2 :=
    ⟨⟨hf_fn, hf_rel⟩, ⟨fun _ => hf_dom, fun h => absurd h hPA2_ne⟩⟩
  have hf_11 : FUNCT_1.isOneToOne f := th64 h1f h2f hf_fun hcard hf_rng
  have h1_eq_2 : ∀ p1, p1 ∈ PA1 → p1 = FUNCT_1.apply f p1 := fun p1 hp1 => by
    have hsub : p1 ⊆ FUNCT_1.apply f p1 := by
      rw [hf_app p1 hp1]; dsimp only [F]; rw [dite_eq_left hp1]
      exact (Classical.choose_spec (hfiner p1 hp1)).2
    refine eq_of_mem fun x => ⟨fun h => hsub x h, fun hxf => ?_⟩
    have hfp2 : FUNCT_1.apply f p1 ∈ PA2 := hf_rng_sub _ ((FUNCT_1.def3 hf_fn.2).mpr ⟨p1, hf_dom.symm ▸ hp1, rfl⟩)
    have hxA : x ∈ A := ((ZFMISC_1.def1 A _).mp (hP2.1 _ hfp2)) x hxf
    obtain ⟨q1, hxq1, hq1⟩ := (TARSKI.def4 PA1 x).mp (hP1.2.1.symm ▸ hxA)
    have hfq_sub : q1 ⊆ FUNCT_1.apply f q1 := by
      rw [hf_app q1 hq1]; dsimp only [F]; rw [dite_eq_left hq1]
      exact (Classical.choose_spec (hfiner q1 hq1)).2
    have hfq2 : FUNCT_1.apply f q1 ∈ PA2 := hf_rng_sub _ ((FUNCT_1.def3 hf_fn.2).mpr ⟨q1, hf_dom.symm ▸ hq1, rfl⟩)
    have hfeq : FUNCT_1.apply f q1 = FUNCT_1.apply f p1 := by
      rcases (hP2.2.2 _ hfq2).2 _ hfp2 with heq | hmiss
      · exact heq
      · exfalso
        have hm : x ∈ FUNCT_1.apply f q1 ∩ FUNCT_1.apply f p1 := (XBOOLE_0.def4 _ _ x).mpr ⟨hfq_sub x hxq1, hxf⟩
        rw [(XBOOLE_0.def7 _ _).mp hmiss] at hm
        exact (XBOOLE_0.empty_iff x).mp hm
    have hqp : q1 = p1 := (FUNCT_1.def4 f).mp hf_11 q1 p1 (hf_dom.symm ▸ hq1) (hf_dom.symm ▸ hp1) hfeq
    exact hqp ▸ hxq1
  exact eq_of_mem fun z => ⟨fun hz => h1_eq_2 z hz ▸ hf_rng_sub _ ((FUNCT_1.def3 hf_fn.2).mpr ⟨z, hf_dom.symm ▸ hz, rfl⟩),
    fun hz => by
      obtain ⟨p1, hp1, heq⟩ := (FUNCT_1.def3 hf_fn.2).mp (hf_rng.symm ▸ hz)
      have hp1' : p1 ∈ PA1 := hf_dom ▸ hp1
      exact (heq.trans (h1_eq_2 p1 hp1').symm) ▸ hp1'⟩

end FINSEQ_4
