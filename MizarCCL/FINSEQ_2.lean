module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ENUMSET1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.GRFUNC_1
public import MizarCCL.ORDINAL1
public import MizarCCL.RELSET_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.FINSET_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_3
public import MizarCCL.CLASSES1
public import MizarCCL.PBOOLE
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.VALUED_1

/-
Translated from MML 4.181.1147 `FINSEQ_2` (`vendor/mml/finseq_2.miz`).
Original Mizar article copyright (c) 1990-2012 Association of Mizar Users,
by Czeslaw Bylinski.
See `doc/COPYING.*` and the notices in `vendor/mml/finseq_2.miz`.
-/

/-!
# `FINSEQ_2` — Finite Sequences and Tuples of Elements of a Non-empty Set

Translates MML 4.181.1147 `FINSEQ_2` (`vendor/mml/finseq_2.miz`, index 79 of 368).

Covers:
- All 7 definitions: `idseq` (`def1`), `constSeq` `i |-> a` (`def2`), `isFinSequenceSetOf` (`def3`),
  `isTupleOf` (`def4`), `tuplesOn` `i-tuples_on D` (`def4b`), `manySortedProd` `M#` (`def5`),
  `starMapsTo` `*-->a` (`def6`).
- Both schemes: `sch_SeqLambdaD`, `sch_IndSeqD`.
- All 146 theorems (`th1`–`th146`, 0 canceled) and all cluster registrations.
-/

@[expose] public section

open TarskiSet TARSKI

namespace FINSEQ_2

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Private helpers -/

private theorem eq_of_sub {X Y : TarskiSet.{u}} (h1 : X ⊆ Y) (h2 : Y ⊆ X) : X = Y :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem nat_mem_omega {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n ∈ ORDINAL1.omega := (ORDINAL1.def12 n).mp hn

private theorem mem_omega_nat {n : TarskiSet.{u}} (hn : n ∈ ORDINAL1.omega) :
    ORDINAL1.isNatural n := (ORDINAL1.def12 n).mpr hn

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XREAL_0.isReal n := NUMBERS.NAT_sub_REAL n (nat_mem_omega hn)

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XCMPLX_0.isComplex n := XREAL_0.real_isComplex (nat_isReal hn)

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XXREAL_0.isExtReal n := XXREAL_0.real_isExtReal (nat_isReal hn)

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  (ORDINAL1.def12 ∅).mpr ORDINAL1.def11.2.1

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
  unfold FUNCT_3.one ORDINAL1.succ
  exact eq_of_sub
    (fun z hz => (XBOOLE_0.def3 ∅ (TARSKI.singleton ∅) z).mpr (Or.inr hz))
    (fun z hz => by
      rcases (XBOOLE_0.def3 ∅ (TARSKI.singleton ∅) z).mp hz with h | h
      · exact ((XBOOLE_0.empty_iff z).mp h).elim
      · exact h)

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_succ_zero]
  exact (ORDINAL1.def12 _).mpr ((ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1)

private theorem two_isNatural : ORDINAL1.isNatural (CARD_1.num2 : TarskiSet.{u}) := by
  show ORDINAL1.isNatural (ORDINAL1.succ CARD_1.num1)
  rw [show (CARD_1.num1 : TarskiSet.{u}) = FUNCT_3.one from one_eq_succ_zero.symm]
  exact ORDINAL1.succ_isNatural one_isNatural

private theorem three_isNatural : ORDINAL1.isNatural (CARD_1.num3 : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural two_isNatural

private theorem two_eq_one_add_one : (CARD_1.num2 : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
  have h1 : (CARD_1.num1 : TarskiSet.{u}) = FUNCT_3.one := one_eq_succ_zero.symm
  show ORDINAL1.succ CARD_1.num1 = FUNCT_3.one +ᶜ FUNCT_3.one
  rw [h1, NAT_1.th38 one_isNatural]

private theorem three_eq_two_add_one : (CARD_1.num3 : TarskiSet.{u}) = CARD_1.num2 +ᶜ FUNCT_3.one := by
  show ORDINAL1.succ CARD_1.num2 = CARD_1.num2 +ᶜ FUNCT_3.one
  exact NAT_1.th38 two_isNatural

private theorem add_isNatural {a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    ORDINAL1.isNatural (a +ᶜ b) := NAT_1.add_isNatural ha hb

private theorem apply_mem_rng {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hx : x ∈ RELAT_1.dom f) : FUNCT_1.apply f x ∈ RELAT_1.rng f :=
  (FUNCT_1.def3 hf.2).mpr ⟨x, hx, rfl⟩

private theorem rng_sub_of_relOf {f X Y : TarskiSet.{u}} (hf : RELSET_1.isRelationOf f X Y) :
    RELAT_1.rng f ⊆ Y := by
  intro y hy
  obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff f y).mp hy
  exact (ZFMISC_1.th87.mp (hf _ hxy)).2

private theorem dom_sub_of_relOf {f X Y : TarskiSet.{u}} (hf : RELSET_1.isRelationOf f X Y) :
    RELAT_1.dom f ⊆ X := by
  intro x hx
  obtain ⟨y, hxy⟩ := (RELAT_1.dom_iff f x).mp hx
  exact (ZFMISC_1.th87.mp (hf _ hxy)).1

private theorem funOf_dom {f X Y : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X Y)
    (h : Y ≠ ∅ ∨ X = ∅) : RELAT_1.dom f = X := by
  rcases h with hY | hX
  · exact hf.2.1 hY
  · subst hX
    have hsub : RELAT_1.dom f ⊆ ∅ := dom_sub_of_relOf hf.1.2
    exact eq_of_sub hsub (fun x hx => ((XBOOLE_0.empty_iff x).mp hx).elim)

private theorem len_eq_of_dom {p n : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hn : ORDINAL1.isNatural n) (hdom : RELAT_1.dom p = FINSEQ_1.Seg n) :
    FINSEQ_1.len p = n :=
  FINSEQ_1.th6 (FINSEQ_1.len_isNatural hp) hn ((FINSEQ_1.def3 hp).trans hdom)

private theorem seg_zero : FINSEQ_1.Seg (∅ : TarskiSet.{u}) = ∅ := FINSEQ_1.seg_zero

private theorem seg_one : FINSEQ_1.Seg (FUNCT_3.one : TarskiSet.{u}) = TARSKI.singleton FUNCT_3.one :=
  FINSEQ_1.th2.1

private theorem one_ne_zero : (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := fun h0 => by
  have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by rw [one_eq_succ_zero]; exact ORDINAL1.th6 ∅
  exact (XBOOLE_0.empty_iff ∅).mp (h0 ▸ hmem)

private theorem seg_nonempty_of_ne_zero {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hne : i ≠ ∅) :
    FINSEQ_1.Seg i ≠ ∅ := by
  intro h0
  rcases NAT_1.th6 hi with rfl | ⟨k, hk, rfl⟩
  · exact hne rfl
  · have h1le : FUNCT_3.one ≤ᵉ k +ᶜ FUNCT_3.one := by
      rw [XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex one_isNatural)]
      exact NAT_1.th11 one_isNatural hk
    have hmem : FUNCT_3.one ∈ FINSEQ_1.Seg (k +ᶜ FUNCT_3.one) :=
      (FINSEQ_1.th1 one_isNatural).mpr ⟨XXREAL_0.le_refl (nat_isExtReal one_isNatural), h1le⟩
    exact (XBOOLE_0.empty_iff _).mp (h0 ▸ hmem)

private theorem eq_empty_of_len_zero {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hlen : FINSEQ_1.len p = ∅) : p = ∅ :=
  Classical.byContradiction fun hne => by
    have h1 : FUNCT_3.one ≤ᵉ FINSEQ_1.len p := (FINSEQ_1.th20 hp).mp hne
    rw [hlen] at h1
    exact one_ne_zero (XXREAL_0.th1 (nat_isExtReal one_isNatural) (nat_isExtReal zero_isNatural) h1 (NAT_1.th2 one_isNatural))

/-! ## `Th1`–`Th23`: `min`/`max`, `Seg`, basic `FinSequence` operations -/



private theorem singletonSeq_isFinSequenceOf {D x : TarskiSet.{u}} (hx : x ∈ D) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq x) :=
  ⟨FINSEQ_1.singletonSeq_isFinSequence x, by
    rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2]
    intro y hy; rw [(TARSKI.def1 _ y).mp hy]; exact hx⟩

private theorem rng_singletonSeq (x : TarskiSet.{u}) :
    RELAT_1.rng (FINSEQ_1.singletonSeq x) = TARSKI.singleton x :=
  ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2

private theorem sub_isNatural {n k : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hk : ORDINAL1.isNatural k)
    (h : k ≤ᵉ n) : ORDINAL1.isNatural (n -ᶜ k) :=
  mem_omega_nat (NAT_1.th21 hk hn h)

private theorem mem_sep_iff {X : TarskiSet.{u}} {P : TarskiSet.{u} → Prop} {x : TarskiSet.{u}} :
    x ∈ CLASSES1.sep X P ↔ x ∈ X ∧ P x :=
  Classical.choose_spec (CLASSES1.sep_exists X P) x

private theorem prod_mem_exists {X Y z : TarskiSet.{u}} (hz : z ∈ ZFMISC_1.product X Y) :
    ∃ x y, z = TARSKI.pair x y :=
  let ⟨x, y, _, _, hxy⟩ := (ZFMISC_1.def2 X Y z).mp hz
  ⟨x, y, hxy⟩

private theorem min_eq_left {a b : TarskiSet.{u}} (h : a ≤ᵉ b) : XXREAL_0.min a b = a := by
  rw [XXREAL_0.def9, ite_eq_left h]

private theorem min_eq_right {a b : TarskiSet.{u}} (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b)
    (h : b ≤ᵉ a) : XXREAL_0.min a b = b := by
  rw [XXREAL_0.min_comm ha hb, min_eq_left h]

private theorem max_eq_left {a b : TarskiSet.{u}} (h : b ≤ᵉ a) : XXREAL_0.max a b = a := by
  rw [XXREAL_0.def10, ite_eq_left h]

private theorem max_eq_right {a b : TarskiSet.{u}} (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b)
    (h : a ≤ᵉ b) : XXREAL_0.max a b = b := by
  rw [XXREAL_0.max_comm ha hb, max_eq_left h]

private theorem concat_isFinSequenceOf {D p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D q) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.concat p q) :=
  ⟨FINSEQ_1.concat_isFinSequence hp.1 hq.1, by
    rw [FINSEQ_1.th31 hp.1 hq.1]
    exact XBOOLE_1.th8 hp.2 hq.2⟩

private theorem def7_left {p q k : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hk : k ∈ RELAT_1.dom p) : FUNCT_1.apply (FINSEQ_1.concat p q) k = FUNCT_1.apply p k :=
  (FINSEQ_1.def7 hp hq).2.1 k hk

private theorem def7_right {p q k : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hk : k ∈ RELAT_1.dom q) : FUNCT_1.apply (FINSEQ_1.concat p q) (FINSEQ_1.len p +ᶜ k) = FUNCT_1.apply q k :=
  (FINSEQ_1.def7 hp hq).2.2 k hk

private theorem th20_empty : FINSEQ_1.len (∅ : TarskiSet.{u}) = ∅ := FINSEQ_1.len_empty

private theorem th40_len (x : TarskiSet.{u}) : FINSEQ_1.len (FINSEQ_1.singletonSeq x) = FUNCT_3.one :=
  ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).1

private theorem th40_apply (x : TarskiSet.{u}) : FUNCT_1.apply (FINSEQ_1.singletonSeq x) FUNCT_3.one = x :=
  ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2

private theorem th44_len (x y : TarskiSet.{u}) : FINSEQ_1.len (FINSEQ_1.pairSeq x y) = CARD_1.num2 :=
  ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x y)).mp rfl).1

private theorem th44_apply (x y : TarskiSet.{u}) :
    FUNCT_1.apply (FINSEQ_1.pairSeq x y) FUNCT_3.one = x ∧
    FUNCT_1.apply (FINSEQ_1.pairSeq x y) CARD_1.num2 = y :=
  ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x y)).mp rfl).2

private theorem th45_len (x y z : TarskiSet.{u}) : FINSEQ_1.len (FINSEQ_1.tripleSeq x y z) = CARD_1.num3 :=
  ((FINSEQ_1.th45 (FINSEQ_1.tripleSeq_isFinSequence x y z)).mp rfl).1

private theorem th45_apply (x y z : TarskiSet.{u}) :
    FUNCT_1.apply (FINSEQ_1.tripleSeq x y z) FUNCT_3.one = x ∧
    FUNCT_1.apply (FINSEQ_1.tripleSeq x y z) CARD_1.num2 = y ∧
    FUNCT_1.apply (FINSEQ_1.tripleSeq x y z) CARD_1.num3 = z :=
  ((FINSEQ_1.th45 (FINSEQ_1.tripleSeq_isFinSequence x y z)).mp rfl).2

/-- `FINSEQ_2:1` (`Th1`) — `min(i,j)` and `max(i,j)` are in `NAT`. -/
theorem th1 {i j : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j) :
    XXREAL_0.min i j ∈ NUMBERS.NAT ∧ XXREAL_0.max i j ∈ NUMBERS.NAT := by
  rcases XXREAL_0.le_connected (nat_isExtReal hi) (nat_isExtReal hj) with hij | hji
  · rw [min_eq_left hij, max_eq_right (nat_isExtReal hi) (nat_isExtReal hj) hij]
    exact ⟨nat_mem_omega hi, nat_mem_omega hj⟩
  · rw [min_eq_right (nat_isExtReal hi) (nat_isExtReal hj) hji,
        max_eq_left hji]
    exact ⟨nat_mem_omega hj, nat_mem_omega hi⟩

/-- `FINSEQ_2:2` (`Th2`) — `l = min(i,j) → Seg i ∩ Seg j = Seg l`. -/
theorem th2 {i j l : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hl : l = XXREAL_0.min i j) :
    FINSEQ_1.Seg i ∩ FINSEQ_1.Seg j = FINSEQ_1.Seg l := by
  subst hl
  rcases XXREAL_0.le_connected (nat_isExtReal hi) (nat_isExtReal hj) with hij | hji
  · rw [min_eq_left hij]
    exact eq_of_sub XBOOLE_1.th17 (fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨hx, (FINSEQ_1.th5 hi hj).mp hij x hx⟩)
  · rw [min_eq_right (nat_isExtReal hi) (nat_isExtReal hj) hji]
    exact eq_of_sub (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2)
      (fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨(FINSEQ_1.th5 hj hi).mp hji x hx, hx⟩)

/-- `FINSEQ_2:3` (`Th3`) — `i ≤ j → max(0, i - j) = 0`. -/
theorem th3 {i j : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hij : i ≤ᵉ j) : XXREAL_0.max (∅ : TarskiSet.{u}) (i -ᶜ j) = ∅ := by
  have hle : i -ᶜ j ≤ᵉ (∅ : TarskiSet.{u}) := XREAL_1.th47 (nat_isReal hi) (nat_isReal hj) hij
  exact max_eq_left hle

/-- `FINSEQ_2:4` (`Th4`) — `j ≤ i → max(0, i - j) = i - j`. -/
theorem th4 {i j : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hji : j ≤ᵉ i) : XXREAL_0.max (∅ : TarskiSet.{u}) (i -ᶜ j) = i -ᶜ j := by
  have hge : (∅ : TarskiSet.{u}) ≤ᵉ i -ᶜ j := XREAL_1.th48 (nat_isReal hj) (nat_isReal hi) hji
  exact max_eq_right (nat_isExtReal zero_isNatural) (XXREAL_0.real_isExtReal (XREAL_0.sub_isReal (nat_isReal hi) (nat_isReal hj))) hge

/-- `FINSEQ_2:5` (`Th5`) — `max(0, i - j) ∈ NAT`. -/
theorem th5 {i j : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j) :
    XXREAL_0.max (∅ : TarskiSet.{u}) (i -ᶜ j) ∈ NUMBERS.NAT := by
  rcases XXREAL_0.le_connected (nat_isExtReal hi) (nat_isExtReal hj) with hij | hji
  · rw [th3 hi hj hij]; exact nat_mem_omega zero_isNatural
  · rw [th4 hi hj hji]
    exact nat_mem_omega (sub_isNatural hi hj hji)

/-- `FINSEQ_2:6` (`Th6`) — `min(0, i) = 0 ∧ min(i, 0) = 0 ∧ max(0, i) = i ∧ max(i, 0) = i`. -/
theorem th6 {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    XXREAL_0.min (∅ : TarskiSet.{u}) i = ∅ ∧ XXREAL_0.min i (∅ : TarskiSet.{u}) = ∅ ∧
    XXREAL_0.max (∅ : TarskiSet.{u}) i = i ∧ XXREAL_0.max i (∅ : TarskiSet.{u}) = i := by
  have h0i : (∅ : TarskiSet.{u}) ≤ᵉ i := NAT_1.th2 hi
  exact ⟨min_eq_left h0i,
    min_eq_right (nat_isExtReal hi) (nat_isExtReal zero_isNatural) h0i,
    max_eq_right (nat_isExtReal zero_isNatural) (nat_isExtReal hi) h0i,
    max_eq_left h0i⟩

/-- `FINSEQ_2:7` (`Th7`) — `i ∈ Seg (l + 1) → i ∈ Seg l ∨ i = l + 1`. -/
theorem th7 {i l : TarskiSet.{u}} (hl : ORDINAL1.isNatural l)
    (hi : i ∈ FINSEQ_1.Seg (l +ᶜ FUNCT_3.one)) :
    i ∈ FINSEQ_1.Seg l ∨ i = l +ᶜ FUNCT_3.one := by
  rw [← FINSEQ_1.th9 hl] at hi
  rcases (XBOOLE_0.def3 _ _ i).mp hi with h1 | h2
  · exact Or.inl h1
  · exact Or.inr ((TARSKI.def1 _ _).mp h2)

/-- `FINSEQ_2:8` (`Th8`) — `i ∈ Seg l → i ∈ Seg (l + j)`. -/
theorem th8 {i l j : TarskiSet.{u}} (hl : ORDINAL1.isNatural l) (hj : ORDINAL1.isNatural j)
    (hi : i ∈ FINSEQ_1.Seg l) : i ∈ FINSEQ_1.Seg (l +ᶜ j) :=
  (FINSEQ_1.th5 hl (add_isNatural hl hj)).mp (NAT_1.th11 hl hj) i hi

/-- `FINSEQ_2:9` (`Th9`) — Extensionality of finite sequences by length and domain values. -/
theorem th9 {p q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hlen : FINSEQ_1.len p = FINSEQ_1.len q)
    (hval : ∀ j, ORDINAL1.isNatural j → j ∈ RELAT_1.dom p → FUNCT_1.apply p j = FUNCT_1.apply q j) :
    p = q :=
  FINSEQ_1.th13 hp hq ((FINSEQ_1.def3 hp).symm.trans (hlen ▸ FINSEQ_1.def3 hq)) hval

/-- `FINSEQ_2:10` (`Th10`) — `b ∈ rng p → ∃ i : Nat, i ∈ dom p ∧ p.i = b`. -/
theorem th10 {p b : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hb : b ∈ RELAT_1.rng p) :
    ∃ i, ORDINAL1.isNatural i ∧ i ∈ RELAT_1.dom p ∧ FUNCT_1.apply p i = b := by
  obtain ⟨i, hi, heq⟩ := (FUNCT_1.def3 hp.1.2).mp hb
  exact ⟨i, mem_omega_nat (FINSEQ_1.dom_subset_NAT hp i hi), hi, heq.symm⟩

/-- `FINSEQ_2:11` (`Th11`) — For `p : FinSequence of D` and `i ∈ dom p`, `p.i ∈ D`. -/
theorem th11 {D p i : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf D p)
    (hi : i ∈ RELAT_1.dom p) : FUNCT_1.apply p i ∈ D :=
  hp.2 _ (apply_mem_rng hp.1.1 hi)

/-- `FINSEQ_2:12` (`Th12`) — If `∀ i ∈ dom p, p.i ∈ D`, then `p` is a `FinSequence of D`. -/
theorem th12 {D p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (h : ∀ i, ORDINAL1.isNatural i → i ∈ RELAT_1.dom p → FUNCT_1.apply p i ∈ D) :
    FINSEQ_1.isFinSequenceOf D p := by
  refine ⟨hp, fun y hy => ?_⟩
  obtain ⟨i, hi, hid, rfl⟩ := th10 hp hy
  exact h i hi hid

/-- `FINSEQ_2:13` (`Th13`) — `<*d1, d2*>` is a `FinSequence of D`. -/
theorem th13 {D d1 d2 : TarskiSet.{u}} (h1 : d1 ∈ D) (h2 : d2 ∈ D) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.pairSeq d1 d2) :=
  concat_isFinSequenceOf (singletonSeq_isFinSequenceOf h1)
    (singletonSeq_isFinSequenceOf h2)

/-- `FINSEQ_2:14` (`Th14`) — `<*d1, d2, d3*>` is a `FinSequence of D`. -/
theorem th14 {D d1 d2 d3 : TarskiSet.{u}} (h1 : d1 ∈ D) (h2 : d2 ∈ D) (h3 : d3 ∈ D) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.tripleSeq d1 d2 d3) :=
  concat_isFinSequenceOf (th13 h1 h2) (singletonSeq_isFinSequenceOf h3)

/-- `FINSEQ_2:15` (`Th15`) — `i ∈ dom p → i ∈ dom (p ^ q)`. -/
theorem th15 {p q i : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hi : i ∈ RELAT_1.dom p) : i ∈ RELAT_1.dom (FINSEQ_1.concat p q) := by
  rw [← FINSEQ_1.def3 (FINSEQ_1.concat_isFinSequence hp hq), FINSEQ_1.th22 hp hq]
  rw [← FINSEQ_1.def3 hp] at hi
  exact th8 (FINSEQ_1.len_isNatural hp) (FINSEQ_1.len_isNatural hq) hi

/-- `FINSEQ_2:16` (`Th16`) — `len (p ^ <*a*>) = len p + 1`. -/
theorem th16 {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (a : TarskiSet.{u}) :
    FINSEQ_1.len (FINSEQ_1.concat p (FINSEQ_1.singletonSeq a)) = FINSEQ_1.len p +ᶜ FUNCT_3.one := by
  rw [FINSEQ_1.th22 hp (FINSEQ_1.singletonSeq_isFinSequence a), th40_len]

/-- `FINSEQ_2:17` (`Th17`) — `p ^ <*a*> = q ^ <*b*> → p = q ∧ a = b`. -/
theorem th17 {p q a b : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (heq : FINSEQ_1.concat p (FINSEQ_1.singletonSeq a) = FINSEQ_1.concat q (FINSEQ_1.singletonSeq b)) :
    p = q ∧ a = b := by
  have hlen : FINSEQ_1.len p = FINSEQ_1.len q := by
    have h := congrArg FINSEQ_1.len heq
    rw [th16 hp a, th16 hq b] at h
    exact XCMPLX_1.th2 (nat_isComplex (FINSEQ_1.len_isNatural hp))
      (nat_isComplex (FINSEQ_1.len_isNatural hq)) (nat_isComplex one_isNatural) h
  have hpq : p = q := by
    refine th9 hp hq hlen fun j _ hj => ?_
    have h1 := def7_left hp (FINSEQ_1.singletonSeq_isFinSequence a) hj
    have hjq : j ∈ RELAT_1.dom q := (FINSEQ_1.def3 hq).symm ▸ hlen ▸ (FINSEQ_1.def3 hp ▸ hj)
    have h2 := def7_left hq (FINSEQ_1.singletonSeq_isFinSequence b) hjq
    rw [← h1, heq, h2]
  refine ⟨hpq, ?_⟩
  have hab := congrArg (fun s => FUNCT_1.apply s (FINSEQ_1.len p +ᶜ FUNCT_3.one)) heq
  rw [FINSEQ_1.th42 hp a, hpq, FINSEQ_1.th42 hq b] at hab
  exact hab

/-- `FINSEQ_2:18` (`Th18`) — `len p = i + 1 → ∃ q a, p = q ^ <*a*>`. -/
theorem th18 {p i : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hi : ORDINAL1.isNatural i)
    (hlen : FINSEQ_1.len p = i +ᶜ FUNCT_3.one) :
    ∃ q a, FINSEQ_1.isFinSequence q ∧ p = FINSEQ_1.concat q (FINSEQ_1.singletonSeq a) := by
  have hne : p ≠ ∅ := by
    intro h0; subst h0
    have hlen0 : FINSEQ_1.len (∅ : TarskiSet.{u}) = ∅ := th20_empty
    rw [hlen0] at hlen
    have h1le : FUNCT_3.one ≤ᵉ i +ᶜ FUNCT_3.one := by
      rw [XCMPLX_0.add_comm (nat_isComplex hi) (nat_isComplex one_isNatural)]
      exact NAT_1.th11 one_isNatural hi
    rw [← hlen] at h1le
    exact one_ne_zero (XXREAL_0.th1 (nat_isExtReal one_isNatural) (nat_isExtReal zero_isNatural) h1le (NAT_1.th2 one_isNatural))
  exact FINSEQ_1.th46 hp hne

/-- `FINSEQ_2:19` (`Th19`) — For `p : FinSequence of A` with `len p ≠ 0`, `∃ q : FinSequence of A, d ∈ A, p = q ^ <*d*>`. -/
theorem th19 {A p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf A p)
    (hlen : FINSEQ_1.len p ≠ ∅) :
    ∃ q d, FINSEQ_1.isFinSequenceOf A q ∧ d ∈ A ∧ p = FINSEQ_1.concat q (FINSEQ_1.singletonSeq d) := by
  have hne : p ≠ ∅ := fun h0 => hlen (h0 ▸ th20_empty)
  obtain ⟨q, d, hq, heq⟩ := FINSEQ_1.th46 hp.1 hne
  have hrng : RELAT_1.rng q ∪ RELAT_1.rng (FINSEQ_1.singletonSeq d) ⊆ A := by
    rw [← FINSEQ_1.th31 hq (FINSEQ_1.singletonSeq_isFinSequence d), ← heq]; exact hp.2
  have hqA : FINSEQ_1.isFinSequenceOf A q := ⟨hq, XBOOLE_1.th1 XBOOLE_1.th7 hrng⟩
  have hdA : d ∈ A := hrng d ((XBOOLE_0.def3 _ _ d).mpr (Or.inr (by rw [rng_singletonSeq]; exact (TARSKI.def1 _ _).mpr rfl)))
  exact ⟨q, d, hqA, hdA, heq⟩

/-- `FINSEQ_2:20` (`Th20`) — `q = p | Seg i ∧ len p ≤ i → p = q`. -/
theorem th20 {p q i : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hi : ORDINAL1.isNatural i)
    (hq : q = RELAT_1.restrict p (FINSEQ_1.Seg i)) (hle : FINSEQ_1.len p ≤ᵉ i) :
    p = q := by
  rw [hq]
  have hsub : RELAT_1.dom p ⊆ FINSEQ_1.Seg i := by
    rw [← FINSEQ_1.def3 hp]; exact (FINSEQ_1.th5 (FINSEQ_1.len_isNatural hp) hi).mp hle
  exact (RELAT_1.th68 hp.1.1 hsub).symm

/-- `FINSEQ_2:21` (`Th21`) — `q = p | Seg i → len q = min(i, len p)`. -/
theorem th21 {p q i : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hi : ORDINAL1.isNatural i)
    (hq : q = RELAT_1.restrict p (FINSEQ_1.Seg i)) :
    FINSEQ_1.len q = XXREAL_0.min i (FINSEQ_1.len p) := by
  have hqfs : FINSEQ_1.isFinSequence q := hq ▸ FINSEQ_1.th15 hp hi
  have hminNat : ORDINAL1.isNatural (XXREAL_0.min i (FINSEQ_1.len p)) :=
    mem_omega_nat (th1 hi (FINSEQ_1.len_isNatural hp)).1
  refine len_eq_of_dom hqfs hminNat ?_
  rw [hq, RELAT_1.th61, ← FINSEQ_1.def3 hp, XBOOLE_0.inter_comm]
  exact th2 hi (FINSEQ_1.len_isNatural hp) rfl

/-- `FINSEQ_2:22` (`Th22`) — `len r = i + j → ∃ p q, len p = i ∧ len q = j ∧ r = p ^ q`. -/
theorem th22 {r i j : TarskiSet.{u}} (hr : FINSEQ_1.isFinSequence r)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hlen : FINSEQ_1.len r = i +ᶜ j) :
    ∃ p q, FINSEQ_1.isFinSequence p ∧ FINSEQ_1.isFinSequence q ∧
      FINSEQ_1.len p = i ∧ FINSEQ_1.len q = j ∧ r = FINSEQ_1.concat p q := by
  obtain ⟨p, hp, hlenp, hvalp⟩ := FINSEQ_1.sch_SeqLambda hi (fun k => FUNCT_1.apply r k)
  obtain ⟨q, hq, hlenq, hvalq⟩ := FINSEQ_1.sch_SeqLambda hj (fun k => FUNCT_1.apply r (i +ᶜ k))
  refine ⟨p, q, hp, hq, hlenp, hlenq, ?_⟩
  refine th9 hr (FINSEQ_1.concat_isFinSequence hp hq) (by rw [FINSEQ_1.th22 hp hq, hlenp, hlenq, hlen]) ?_
  intro k hk hkr
  rw [← FINSEQ_1.def3 hr, hlen] at hkr
  have ⟨h1k, hkij⟩ := (FINSEQ_1.th1 hk).mp hkr
  rcases XXREAL_0.le_connected (nat_isExtReal hk) (nat_isExtReal hi) with hki | hik
  · have hkp : k ∈ RELAT_1.dom p := (FINSEQ_1.def3 hp).symm ▸ hlenp.symm ▸ (FINSEQ_1.th1 hk).mpr ⟨h1k, hki⟩
    rw [def7_left hp hq hkp, hvalp k hkp]
  · by_cases hkeq : k = i
    · subst hkeq
      have hkp : k ∈ RELAT_1.dom p := (FINSEQ_1.def3 hp).symm ▸ hlenp.symm ▸ (FINSEQ_1.th1 hk).mpr ⟨h1k, XXREAL_0.le_refl (nat_isExtReal hk)⟩
      rw [def7_left hp hq hkp, hvalp k hkp]
    · have hiklt : i <ᵉ k := ⟨hik, fun h => hkeq h.symm⟩
      have hm : ORDINAL1.isNatural (k -ᶜ i) := sub_isNatural hk hi hik
      have h1m : FUNCT_3.one ≤ᵉ k -ᶜ i := by
        have h1 : i +ᶜ FUNCT_3.one ≤ᵉ k := by
          rcases NAT_1.th6 hk with rfl | ⟨t, ht, rfl⟩
          · exact (hiklt.2 (XXREAL_0.th1 (nat_isExtReal hi) (nat_isExtReal zero_isNatural) hiklt.1 (NAT_1.th2 hi))).elim
          · exact (XREAL_1.th6 (nat_isReal hi) (nat_isReal ht) (nat_isReal one_isNatural)).mp ((NAT_1.th13 hi ht).mp hiklt)
        rw [XCMPLX_0.add_comm (nat_isComplex hi) (nat_isComplex one_isNatural)] at h1
        exact (XREAL_1.th19 (nat_isReal one_isNatural) (nat_isReal hi) (nat_isReal hk)).mp h1
      have hmj : k -ᶜ i ≤ᵉ j := by
        have h := (XREAL_1.th19 (nat_isReal hm) (nat_isReal hi) (nat_isReal (add_isNatural hi hj)))
        rw [XCMPLX_0.add_comm (nat_isComplex hi) (nat_isComplex hj)] at hkij
        have h' := (XREAL_1.th19 (nat_isReal hk) (nat_isReal hi) (nat_isReal (add_isNatural hi hj)))
        -- Direct: k - i ≤ j ↔ k ≤ j + i
        have hsub : k -ᶜ i ≤ᵉ j := by
          have := (XREAL_1.th6 (nat_isReal hk) (XREAL_0.add_isReal (nat_isReal hj) (nat_isReal hi)) (XREAL_0.neg_isReal (nat_isReal hi))).mp hkij
          change k -ᶜ i ≤ᵉ (j +ᶜ i) -ᶜ i at this
          rw [← XCMPLX_1.th26 (nat_isComplex hj) (nat_isComplex hi)] at this
          exact this
        exact hsub
      have hmq : k -ᶜ i ∈ RELAT_1.dom q := (FINSEQ_1.def3 hq).symm ▸ hlenq.symm ▸ (FINSEQ_1.th1 hm).mpr ⟨h1m, hmj⟩
      have hkeq2 : i +ᶜ (k -ᶜ i) = k := by
        rw [XCMPLX_0.add_comm (nat_isComplex hi) (nat_isComplex hm)]
        exact (XCMPLX_1.th27 (nat_isComplex hk) (nat_isComplex hi)).symm
      have hright := def7_right hp hq hmq
      rw [hlenp, hkeq2] at hright
      rw [hright, hvalq (k -ᶜ i) hmq, hkeq2]

/-- `FINSEQ_2:23` (`Th23`) — Splitting a `FinSequence of D` of length `i + j`. -/
theorem th23 {D r i j : TarskiSet.{u}} (hr : FINSEQ_1.isFinSequenceOf D r)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hlen : FINSEQ_1.len r = i +ᶜ j) :
    ∃ p q, FINSEQ_1.isFinSequenceOf D p ∧ FINSEQ_1.isFinSequenceOf D q ∧
      FINSEQ_1.len p = i ∧ FINSEQ_1.len q = j ∧ r = FINSEQ_1.concat p q := by
  obtain ⟨p, q, hp, hq, hlenp, hlenq, heq⟩ := th22 hr.1 hi hj hlen
  have hrng : RELAT_1.rng p ∪ RELAT_1.rng q ⊆ D := by
    rw [← FINSEQ_1.th31 hp hq, ← heq]; exact hr.2
  exact ⟨p, q, ⟨hp, XBOOLE_1.th1 XBOOLE_1.th7 hrng⟩,
    ⟨hq, XBOOLE_1.th1 (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx)) hrng⟩,
    hlenp, hlenq, heq⟩

/-! ## Schemes `SeqLambdaD` and `IndSeqD` -/

/-- `FINSEQ_2:sch 1` (`SeqLambdaD`) — Lambda construction of a `FinSequence of D` of length `i`. -/
theorem sch_SeqLambdaD {i D : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (F : TarskiSet.{u} → TarskiSet.{u}) (hF : ∀ j, ORDINAL1.isNatural j → j ∈ FINSEQ_1.Seg i → F j ∈ D) :
    ∃ z, FINSEQ_1.isFinSequenceOf D z ∧ FINSEQ_1.len z = i ∧
      ∀ j, ORDINAL1.isNatural j → j ∈ RELAT_1.dom z → FUNCT_1.apply z j = F j := by
  obtain ⟨z, hz, hlen, hval⟩ := FINSEQ_1.sch_SeqLambda hi F
  have hdom : RELAT_1.dom z = FINSEQ_1.Seg i := hlen ▸ (FINSEQ_1.def3 hz).symm
  have hzD : FINSEQ_1.isFinSequenceOf D z := th12 hz fun j hj hjd => by
    rw [hval j hjd]; exact hF j hj (hdom ▸ hjd)
  exact ⟨z, hzD, hlen, fun j _ hjd => hval j hjd⟩

/-- `FINSEQ_2:sch 2` (`IndSeqD`) — Structural induction on `FinSequence of D`. -/
theorem sch_IndSeqD {D : TarskiSet.{u}} (P : TarskiSet.{u} → Prop)
    (h0 : P (∅ : TarskiSet.{u}))
    (hstep : ∀ p x, FINSEQ_1.isFinSequenceOf D p → x ∈ D → P p →
      P (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)))
    {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf D p) : P p := by
  have hQ : ∀ q, FINSEQ_1.isFinSequence q → (FINSEQ_1.isFinSequenceOf D q → P q) :=
    FINSEQ_1.sch_IndSeq (fun q => FINSEQ_1.isFinSequenceOf D q → P q)
      (fun _ => h0)
      (fun q x hq ih hqxD => by
        have hrng : RELAT_1.rng q ∪ RELAT_1.rng (FINSEQ_1.singletonSeq x) ⊆ D := by
          rw [← FINSEQ_1.th31 hq (FINSEQ_1.singletonSeq_isFinSequence x)]; exact hqxD.2
        have hqD : FINSEQ_1.isFinSequenceOf D q := ⟨hq, XBOOLE_1.th1 XBOOLE_1.th7 hrng⟩
        have hxD : x ∈ D := hrng x ((XBOOLE_0.def3 _ _ x).mpr (Or.inr (by rw [rng_singletonSeq]; exact (TARSKI.def1 _ _).mpr rfl)))
        exact hstep q x hqD hxD (ih hqD))
  exact hQ p hp.1 hp

/-! ## `Th24`–`Th48`: composition of `FinSequence`s and functions -/

/-- `FINSEQ_2:24` (`Th24`) — Monotonicity of `FinSequence of D` in `D`. -/
theorem th24 {D D1 p : TarskiSet.{u}} (hsub : D1 ⊆ D) (hp : FINSEQ_1.isFinSequenceOf D1 p) :
    FINSEQ_1.isFinSequenceOf D p :=
  ⟨hp.1, XBOOLE_1.th1 hp.2 hsub⟩

/-- `FINSEQ_2:25` (`Th25`) — A `Function of Seg i, D` (with `D ≠ ∅ ∨ i = 0`) is a `FinSequence of D`. -/
theorem th25 {i D f : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hf : FUNCT_2.isFunctionOf f (FINSEQ_1.Seg i) D) (h : D ≠ ∅ ∨ i = ∅) :
    FINSEQ_1.isFinSequenceOf D f := by
  have hdom : RELAT_1.dom f = FINSEQ_1.Seg i :=
    funOf_dom hf (h.imp id (fun h0 => by rw [h0]; exact seg_zero))
  exact ⟨⟨hf.1.1, i, hi, hdom⟩, rng_sub_of_relOf hf.1.2⟩

/-- `FINSEQ_2:26` (`Th26`) — Every `FinSequence of D` is a `Function of dom p, D`. -/
theorem th26 {D p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf D p) :
    FUNCT_2.isFunctionOf p (RELAT_1.dom p) D := by
  refine ⟨⟨hp.1.1, RELSET_1.th4 hp.1.1.1 (subset_refl _) hp.2⟩, ⟨fun _ => rfl, fun hD0 => ?_⟩⟩
  exact RELAT_1.th41 hp.1.1.1 (Or.inr (XBOOLE_1.th3 (hD0 ▸ hp.2)))

/-- `FINSEQ_2:27` (`Th27`) — `f | Seg i` is a `FinSequence of D` for `f : NAT → D`. -/
theorem th27 {i D f : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hD : D ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f NUMBERS.NAT D) :
    FINSEQ_1.isFinSequenceOf D (RELAT_1.restrict f (FINSEQ_1.Seg i)) := by
  have hsub : FINSEQ_1.Seg i ⊆ RELAT_1.dom f := by
    rw [hf.2.1 hD]; exact FINSEQ_1.seg_subset_NAT i
  have hdom : RELAT_1.dom (RELAT_1.restrict f (FINSEQ_1.Seg i)) = FINSEQ_1.Seg i := by
    rw [RELAT_1.th61]
    exact eq_of_sub (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2)
      (fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨hsub x hx, hx⟩)
  exact ⟨⟨FUNCT_1.restrict_isFunction hf.1.1, i, hi, hdom⟩,
    XBOOLE_1.th1 RELAT_1.th70 (rng_sub_of_relOf hf.1.2)⟩

/-- `FINSEQ_2:28` (`Th28`) — `len (f | Seg i) = i` for `f : NAT → D`. -/
theorem th28 {i D f q : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hD : D ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f NUMBERS.NAT D) (hq : q = RELAT_1.restrict f (FINSEQ_1.Seg i)) :
    FINSEQ_1.len q = i := by
  have hqfs := (hq ▸ th27 hi hD hf).1
  have hsub : FINSEQ_1.Seg i ⊆ RELAT_1.dom f := by rw [hf.2.1 hD]; exact FINSEQ_1.seg_subset_NAT i
  have hdom : RELAT_1.dom q = FINSEQ_1.Seg i := by
    rw [hq, RELAT_1.th61]
    exact eq_of_sub (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2)
      (fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨hsub x hx, hx⟩)
  exact len_eq_of_dom hqfs hi hdom

/-- `FINSEQ_2:29` (`Th29`) — If `rng p ⊆ dom f`, then `f * p` is a `FinSequence` of length `len p`. -/
theorem th29 {p f q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hf : FUNCT_1.isFunction f)
    (hrng : RELAT_1.rng p ⊆ RELAT_1.dom f) (hq : q = RELAT_1.comp p f) :
    FINSEQ_1.isFinSequence q ∧ FINSEQ_1.len q = FINSEQ_1.len p := by
  have hdom : RELAT_1.dom q = RELAT_1.dom p := by
    rw [hq]; exact RELAT_1.th27 hrng
  have hqfs : FINSEQ_1.isFinSequence q :=
    ⟨hq ▸ FUNCT_1.comp_isFunction hp.1 hf, FINSEQ_1.len p, FINSEQ_1.len_isNatural hp,
     hdom.trans (FINSEQ_1.def3 hp).symm⟩
  exact ⟨hqfs, len_eq_of_dom hqfs (FINSEQ_1.len_isNatural hp) (hdom.trans (FINSEQ_1.def3 hp).symm)⟩

/-- `FINSEQ_2:30` (`Th30`) — If `q` is a `FinSequence of Seg i` and `i ≤ len p`, then `p * q` is a `FinSequence`. -/
theorem th30 {i p q : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequenceOf (FINSEQ_1.Seg i) q)
    (hle : i ≤ᵉ FINSEQ_1.len p) :
    FINSEQ_1.isFinSequence (RELAT_1.comp q p) := by
  have hsub : RELAT_1.rng q ⊆ RELAT_1.dom p := by
    rw [← FINSEQ_1.def3 hp]
    exact XBOOLE_1.th1 hq.2 ((FINSEQ_1.th5 hi (FINSEQ_1.len_isNatural hp)).mp hle)
  exact (th29 hq.1 hp.1 hsub rfl).1

/-- `FINSEQ_2:31` (`Th31`) — Same as `Th30` with `p : FinSequence of D'`. -/
theorem th31 {i D' p q : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hp : FINSEQ_1.isFinSequenceOf D' p) (hq : FINSEQ_1.isFinSequenceOf (FINSEQ_1.Seg i) q)
    (hle : i ≤ᵉ FINSEQ_1.len p) :
    FINSEQ_1.isFinSequenceOf D' (RELAT_1.comp q p) :=
  ⟨th30 hi hp.1 hq hle, XBOOLE_1.th1 RELAT_1.th26 hp.2⟩

/-- `FINSEQ_2:32` (`Th32`) — For `p : FinSequence of A` and `f : A → D` (`D ≠ ∅ ∨ A = ∅`), `f * p` is a `FinSequence of D`. -/
theorem th32 {A D p f : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf A p)
    (hf : FUNCT_2.isFunctionOf f A D) (h : D ≠ ∅ ∨ A = ∅) :
    FINSEQ_1.isFinSequenceOf D (RELAT_1.comp p f) := by
  have hdomf : RELAT_1.dom f = A := funOf_dom hf h
  exact ⟨(th29 hp.1 hf.1.1 (hdomf.symm ▸ hp.2) rfl).1,
    XBOOLE_1.th1 RELAT_1.th26 (rng_sub_of_relOf hf.1.2)⟩

/-- `FINSEQ_2:33` (`Th33`) — `len (f * p) = len p` for `p : FinSequence of A`, `f : A → D'`. -/
theorem th33 {A D' p f q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf A p)
    (hf : FUNCT_2.isFunctionOf f A D') (h : D' ≠ ∅ ∨ A = ∅) (hq : q = RELAT_1.comp p f) :
    FINSEQ_1.len q = FINSEQ_1.len p :=
  (th29 hp.1 hf.1.1 ((funOf_dom hf h).symm ▸ hp.2) hq).2

/-- `FINSEQ_2:34` (`Th34`) — `x ∈ dom f → f * <*x*> = <*f.x*>`. -/
theorem th34 {x f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hx : x ∈ RELAT_1.dom f) :
    RELAT_1.comp (FINSEQ_1.singletonSeq x) f = FINSEQ_1.singletonSeq (FUNCT_1.apply f x) := by
  have h1 := FINSEQ_1.singletonSeq_isFinSequence x
  have hrng : RELAT_1.rng (FINSEQ_1.singletonSeq x) ⊆ RELAT_1.dom f := by
    rw [rng_singletonSeq]; exact fun z hz => (TARSKI.def1 _ _).mp hz ▸ hx
  have ⟨hcomp, hlen⟩ := th29 h1 hf hrng rfl
  refine th9 hcomp (FINSEQ_1.singletonSeq_isFinSequence _) (by rw [hlen, th40_len, th40_len]) ?_
  intro j _ hj
  have hj1 : j = FUNCT_3.one := by
    rw [← FINSEQ_1.def3 hcomp, hlen, th40_len, seg_one] at hj
    exact (TARSKI.def1 _ _).mp hj
  subst hj1
  have h1dom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq x) := by
    rw [← FINSEQ_1.def3 h1, th40_len, seg_one]; exact (TARSKI.def1 _ _).mpr rfl
  rw [FUNCT_1.th12 h1.1.2 hf.2 hj, th40_apply, th40_apply]

/-- `FINSEQ_2:35` (`Th35`) — `f * <*x1*> = <*f.x1*>` for `f : D → D'`. -/
theorem th35 {D D' p f x1 : TarskiSet.{u}} (hD' : D' ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f D D') (hx1 : x1 ∈ D) (hp : p = FINSEQ_1.singletonSeq x1) :
    RELAT_1.comp p f = FINSEQ_1.singletonSeq (FUNCT_1.apply f x1) := by
  rw [hp]; exact th34 hf.1.1 (hf.2.1 hD' ▸ hx1)

/-- `FINSEQ_2:125` (`Th125`) — `x ∈ dom f ∧ y ∈ dom f → f * <*x, y*> = <*f.x, f.y*>`. -/
theorem th125 {f x y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hx : x ∈ RELAT_1.dom f) (hy : y ∈ RELAT_1.dom f) :
    RELAT_1.comp (FINSEQ_1.pairSeq x y) f = FINSEQ_1.pairSeq (FUNCT_1.apply f x) (FUNCT_1.apply f y) := by
  have hp := FINSEQ_1.pairSeq_isFinSequence x y
  have hq := FINSEQ_1.pairSeq_isFinSequence (FUNCT_1.apply f x) (FUNCT_1.apply f y)
  have hrng : RELAT_1.rng (FINSEQ_1.pairSeq x y) ⊆ RELAT_1.dom f := by
    rw [FINSEQ_1.pairSeq, FINSEQ_1.th31 (FINSEQ_1.singletonSeq_isFinSequence x) (FINSEQ_1.singletonSeq_isFinSequence y),
        rng_singletonSeq, rng_singletonSeq]
    intro z hz
    rcases (XBOOLE_0.def3 _ _ z).mp hz with h1 | h2
    · exact (TARSKI.def1 _ _).mp h1 ▸ hx
    · exact (TARSKI.def1 _ _).mp h2 ▸ hy
  have ⟨hcomp, hlen⟩ := th29 hp hf hrng rfl
  refine th9 hcomp hq (by rw [hlen, th44_len, th44_len]) ?_
  intro j _ hj
  rw [← FINSEQ_1.def3 hcomp, hlen, th44_len, two_eq_one_add_one] at hj
  rcases th7 one_isNatural hj with hj1 | hj2
  · rw [seg_one] at hj1
    have h1 := (TARSKI.def1 _ _).mp hj1; subst h1
    have hdom1 : FUNCT_3.one ∈ RELAT_1.dom (RELAT_1.comp (FINSEQ_1.pairSeq x y) f) := by
      rw [← FINSEQ_1.def3 hcomp, hlen, th44_len, two_eq_one_add_one]
      exact th8 one_isNatural one_isNatural (seg_one.symm ▸ (TARSKI.def1 _ _).mpr rfl)
    rw [FUNCT_1.th12 hp.1.2 hf.2 hdom1, (th44_apply x y).1, (th44_apply _ _).1]
  · subst hj2
    have hdom2 : FUNCT_3.one +ᶜ FUNCT_3.one ∈ RELAT_1.dom (RELAT_1.comp (FINSEQ_1.pairSeq x y) f) := by
      rw [← FINSEQ_1.def3 hcomp, hlen, th44_len, two_eq_one_add_one, ← FINSEQ_1.th9 one_isNatural]
      exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
    rw [FUNCT_1.th12 hp.1.2 hf.2 hdom2, ← two_eq_one_add_one,
        (th44_apply x y).2, (th44_apply _ _).2]

/-- `FINSEQ_2:36` (`Th36`) — `f * <*x1, x2*> = <*f.x1, f.x2*>` for `f : D → D'`. -/
theorem th36 {D D' p f x1 x2 : TarskiSet.{u}} (hD' : D' ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f D D') (hx1 : x1 ∈ D) (hx2 : x2 ∈ D)
    (hp : p = FINSEQ_1.pairSeq x1 x2) :
    RELAT_1.comp p f = FINSEQ_1.pairSeq (FUNCT_1.apply f x1) (FUNCT_1.apply f x2) := by
  rw [hp]; exact th125 hf.1.1 (hf.2.1 hD' ▸ hx1) (hf.2.1 hD' ▸ hx2)

/-- `FINSEQ_2:126` (`Th126`) — `x, y, z ∈ dom f → f * <*x, y, z*> = <*f.x, f.y, f.z*>`. -/
theorem th126 {f x y z : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hx : x ∈ RELAT_1.dom f) (hy : y ∈ RELAT_1.dom f) (hz : z ∈ RELAT_1.dom f) :
    RELAT_1.comp (FINSEQ_1.tripleSeq x y z) f =
      FINSEQ_1.tripleSeq (FUNCT_1.apply f x) (FUNCT_1.apply f y) (FUNCT_1.apply f z) := by
  have hp := FINSEQ_1.tripleSeq_isFinSequence x y z
  have hq := FINSEQ_1.tripleSeq_isFinSequence (FUNCT_1.apply f x) (FUNCT_1.apply f y) (FUNCT_1.apply f z)
  have hrng : RELAT_1.rng (FINSEQ_1.tripleSeq x y z) ⊆ RELAT_1.dom f := by
    rw [(FINSEQ_1.th43 x y z).2, FINSEQ_1.th31 (FINSEQ_1.pairSeq_isFinSequence x y) (FINSEQ_1.singletonSeq_isFinSequence z),
        FINSEQ_1.pairSeq, FINSEQ_1.th31 (FINSEQ_1.singletonSeq_isFinSequence x) (FINSEQ_1.singletonSeq_isFinSequence y),
        rng_singletonSeq, rng_singletonSeq, rng_singletonSeq]
    intro w hw
    rcases (XBOOLE_0.def3 _ _ w).mp hw with h12 | h3
    · rcases (XBOOLE_0.def3 _ _ w).mp h12 with h1 | h2
      · exact (TARSKI.def1 _ _).mp h1 ▸ hx
      · exact (TARSKI.def1 _ _).mp h2 ▸ hy
    · exact (TARSKI.def1 _ _).mp h3 ▸ hz
  have ⟨hcomp, hlen⟩ := th29 hp hf hrng rfl
  refine th9 hcomp hq (by rw [hlen, th45_len, th45_len]) ?_
  intro j _ hj
  have hjdom : j ∈ RELAT_1.dom (RELAT_1.comp (FINSEQ_1.tripleSeq x y z) f) := hj
  rw [← FINSEQ_1.def3 hcomp, hlen, th45_len, three_eq_two_add_one] at hj
  rcases th7 two_isNatural hj with hj12 | hj3
  · rw [two_eq_one_add_one] at hj12
    rcases th7 one_isNatural hj12 with hj1 | hj2
    · rw [seg_one] at hj1
      have h1 := (TARSKI.def1 _ _).mp hj1; subst h1
      rw [FUNCT_1.th12 hp.1.2 hf.2 hjdom, (th45_apply x y z).1, (th45_apply _ _ _).1]
    · subst hj2
      rw [FUNCT_1.th12 hp.1.2 hf.2 hjdom, ← two_eq_one_add_one,
          (th45_apply x y z).2.1, (th45_apply _ _ _).2.1]
  · subst hj3
    rw [FUNCT_1.th12 hp.1.2 hf.2 hjdom, ← three_eq_two_add_one,
        (th45_apply x y z).2.2, (th45_apply _ _ _).2.2]

/-- `FINSEQ_2:37` (`Th37`) — `f * <*x1, x2, x3*> = <*f.x1, f.x2, f.x3*>` for `f : D → D'`. -/
theorem th37 {D D' p f x1 x2 x3 : TarskiSet.{u}} (hD' : D' ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f D D') (hx1 : x1 ∈ D) (hx2 : x2 ∈ D) (hx3 : x3 ∈ D)
    (hp : p = FINSEQ_1.tripleSeq x1 x2 x3) :
    RELAT_1.comp p f = FINSEQ_1.tripleSeq (FUNCT_1.apply f x1) (FUNCT_1.apply f x2) (FUNCT_1.apply f x3) := by
  rw [hp]; exact th126 hf.1.1 (hf.2.1 hD' ▸ hx1) (hf.2.1 hD' ▸ hx2) (hf.2.1 hD' ▸ hx3)

/-- `FINSEQ_2:38` (`Th38`) — For `f : Seg i → Seg j` with `(j = 0 → i = 0)` and `j ≤ len p`, `p * f` is a `FinSequence`. -/
theorem th38 {i j p f : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hp : FINSEQ_1.isFinSequence p) (hf : FUNCT_2.isFunctionOf f (FINSEQ_1.Seg i) (FINSEQ_1.Seg j))
    (hji : j = ∅ → i = ∅) (hle : j ≤ᵉ FINSEQ_1.len p) :
    FINSEQ_1.isFinSequence (RELAT_1.comp f p) := by
  have hdj : FINSEQ_1.Seg j ≠ ∅ ∨ i = ∅ := by
    by_cases hj0 : j = ∅
    · exact Or.inr (hji hj0)
    · exact Or.inl (seg_nonempty_of_ne_zero hj hj0)
  exact th30 hj hp (th25 hi hf hdj) hle

/-- `FINSEQ_2:39` (`Th39`) — For `f : Seg i → Seg i` and `i ≤ len p`, `p * f` is a `FinSequence`. -/
theorem th39 {i p f : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hp : FINSEQ_1.isFinSequence p) (hf : FUNCT_2.isFunctionOf f (FINSEQ_1.Seg i) (FINSEQ_1.Seg i))
    (hle : i ≤ᵉ FINSEQ_1.len p) :
    FINSEQ_1.isFinSequence (RELAT_1.comp f p) :=
  th38 hi hi hp hf id hle

/-- `FINSEQ_2:40` (`Th40`) — For `f : dom p → dom p`, `p * f` is a `FinSequence`. -/
theorem th40 {p f : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hf : FUNCT_2.isFunctionOf f (RELAT_1.dom p) (RELAT_1.dom p)) :
    FINSEQ_1.isFinSequence (RELAT_1.comp f p) := by
  rw [← FINSEQ_1.def3 hp] at hf
  exact th39 (FINSEQ_1.len_isNatural hp) hp hf (XXREAL_0.le_refl (nat_isExtReal (FINSEQ_1.len_isNatural hp)))

/-- `FINSEQ_2:41` (`Th41`) — For `f : Seg i → Seg i` onto `Seg i` and `i ≤ len p`, `len (p * f) = i`. -/
theorem th41 {i p f q : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hp : FINSEQ_1.isFinSequence p) (hf : FUNCT_2.isFunctionOf f (FINSEQ_1.Seg i) (FINSEQ_1.Seg i))
    (_honto : RELAT_1.rng f = FINSEQ_1.Seg i) (hle : i ≤ᵉ FINSEQ_1.len p) (hq : q = RELAT_1.comp f p) :
    FINSEQ_1.len q = i := by
  have hdi : FINSEQ_1.Seg i ≠ ∅ ∨ i = ∅ := by
    by_cases h0 : i = ∅
    · exact Or.inr h0
    · exact Or.inl (seg_nonempty_of_ne_zero hi h0)
  have hfseq := th25 hi hf hdi
  have hsub : RELAT_1.rng f ⊆ RELAT_1.dom p := by
    rw [← FINSEQ_1.def3 hp]
    exact XBOOLE_1.th1 hfseq.2 ((FINSEQ_1.th5 hi (FINSEQ_1.len_isNatural hp)).mp hle)
  have hlenf : FINSEQ_1.len f = i :=
    len_eq_of_dom hfseq.1 hi (funOf_dom hf (hdi.imp id (fun h0 => by rw [h0]; exact seg_zero)))
  exact (th29 hfseq.1 hp.1 hsub hq).2.trans hlenf

/-- `FINSEQ_2:42` (`Th42`) — For `f : dom p → dom p` onto `dom p`, `len (p * f) = len p`. -/
theorem th42 {p f q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hf : FUNCT_2.isFunctionOf f (RELAT_1.dom p) (RELAT_1.dom p))
    (honto : RELAT_1.rng f = RELAT_1.dom p) (hq : q = RELAT_1.comp f p) :
    FINSEQ_1.len q = FINSEQ_1.len p := by
  rw [← FINSEQ_1.def3 hp] at hf honto
  exact th41 (FINSEQ_1.len_isNatural hp) hp hf honto
    (XXREAL_0.le_refl (nat_isExtReal (FINSEQ_1.len_isNatural hp))) hq

/-- `FINSEQ_2:43` (`Th43`) — For a permutation `f` of `Seg i` and `i ≤ len p`, `len (p * f) = i`. -/
theorem th43 {i p f q : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hp : FINSEQ_1.isFinSequence p) (hf : FUNCT_2.isPermutation f (FINSEQ_1.Seg i))
    (hle : i ≤ᵉ FINSEQ_1.len p) (hq : q = RELAT_1.comp f p) :
    FINSEQ_1.len q = i :=
  th41 hi hp hf.1 hf.2.2 hle hq

/-- `FINSEQ_2:44` (`Th44`) — For a permutation `f` of `dom p`, `len (p * f) = len p`. -/
theorem th44 {p f q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hf : FUNCT_2.isPermutation f (RELAT_1.dom p)) (hq : q = RELAT_1.comp f p) :
    FINSEQ_1.len q = FINSEQ_1.len p :=
  th42 hp hf.1 hf.2.2 hq

/-- `FINSEQ_2:45` (`Th45`) — `p * f` is a `FinSequence of D` for `p : FinSequence of D`, `f : Seg i → Seg j`. -/
theorem th45 {D i j p f : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hf : FUNCT_2.isFunctionOf f (FINSEQ_1.Seg i) (FINSEQ_1.Seg j))
    (hji : j = ∅ → i = ∅) (hle : j ≤ᵉ FINSEQ_1.len p) :
    FINSEQ_1.isFinSequenceOf D (RELAT_1.comp f p) :=
  ⟨th38 hi hj hp.1 hf hji hle, XBOOLE_1.th1 RELAT_1.th26 hp.2⟩

/-- `FINSEQ_2:46` (`Th46`) — `p * f` is a `FinSequence of D` for `f : Seg i → Seg i`, `i ≤ len p`. -/
theorem th46 {D i p f : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hf : FUNCT_2.isFunctionOf f (FINSEQ_1.Seg i) (FINSEQ_1.Seg i))
    (hle : i ≤ᵉ FINSEQ_1.len p) :
    FINSEQ_1.isFinSequenceOf D (RELAT_1.comp f p) :=
  th45 hi hi hp hf id hle

/-- `FINSEQ_2:47` (`Th47`) — `p * f` is a `FinSequence of D` for `f : dom p → dom p`. -/
theorem th47 {D p f : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf D p)
    (hf : FUNCT_2.isFunctionOf f (RELAT_1.dom p) (RELAT_1.dom p)) :
    FINSEQ_1.isFinSequenceOf D (RELAT_1.comp f p) :=
  ⟨th40 hp.1 hf, XBOOLE_1.th1 RELAT_1.th26 hp.2⟩

/-- `FINSEQ_2:48` (`Th48`) — `id Seg k` is a `FinSequence of NAT`. -/
theorem th48 {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    FINSEQ_1.isFinSequenceOf NUMBERS.NAT (RELAT_1.id (FINSEQ_1.Seg k)) :=
  ⟨⟨FUNCT_1.id_isFunction _, k, hk, RELAT_1.th45.1⟩,
   by rw [RELAT_1.th45.2]; exact FINSEQ_1.seg_subset_NAT k⟩

/-! ## `idseq` (`Def1`, `Th49`–`Th55`) and `i |-> a` (`Def2`, `Th56`–`Th63`) -/

/-- `FINSEQ_2:def 1` — Identity finite sequence `idseq i = id Seg i`. -/
noncomputable def idseq (i : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.id (FINSEQ_1.Seg i)

theorem idseq_isFinSequence {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    FINSEQ_1.isFinSequence (idseq i) := (th48 hi).1

theorem idseq_isFinSequenceOf_NAT {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    FINSEQ_1.isFinSequenceOf NUMBERS.NAT (idseq i) := th48 hi

theorem idseq_len {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    FINSEQ_1.len (idseq i) = i :=
  len_eq_of_dom (idseq_isFinSequence hi) hi RELAT_1.th45.1

/-- `FINSEQ_2:49` (`Th49`) — `k ∈ Seg i → (idseq i).k = k`. -/
theorem th49 {i k : TarskiSet.{u}} (hk : k ∈ FINSEQ_1.Seg i) :
    FUNCT_1.apply (idseq i) k = k :=
  FUNCT_1.th18 hk

/-- `FINSEQ_2:50` (`Th50`) — `idseq 1 = <*1*>`. -/
theorem th50 : idseq (FUNCT_3.one : TarskiSet.{u}) = FINSEQ_1.singletonSeq FUNCT_3.one := by
  refine th9 (idseq_isFinSequence one_isNatural) (FINSEQ_1.singletonSeq_isFinSequence _)
    (by rw [idseq_len one_isNatural, th40_len]) ?_
  intro j _ hj
  rw [idseq, RELAT_1.th45.1, seg_one] at hj
  have hj1 := (TARSKI.def1 _ _).mp hj; subst hj1
  rw [th49 (seg_one.symm ▸ (TARSKI.def1 _ _).mpr rfl), th40_apply]

/-- `FINSEQ_2:51` (`Th51`) — `idseq (i + 1) = (idseq i) ^ <*i + 1*>`. -/
theorem th51 {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    idseq (i +ᶜ FUNCT_3.one) = FINSEQ_1.concat (idseq i) (FINSEQ_1.singletonSeq (i +ᶜ FUNCT_3.one)) := by
  have hi1 := add_isNatural hi one_isNatural
  have hL := idseq_isFinSequence hi1
  have hR := FINSEQ_1.concat_isFinSequence (idseq_isFinSequence hi) (FINSEQ_1.singletonSeq_isFinSequence (i +ᶜ FUNCT_3.one))
  refine th9 hL hR (by rw [idseq_len hi1, th16 (idseq_isFinSequence hi), idseq_len hi]) ?_
  intro j _ hj
  rw [idseq, RELAT_1.th45.1] at hj
  rw [th49 hj]
  rcases th7 hi hj with hji | hjeq
  · have hjdom : j ∈ RELAT_1.dom (idseq i) := by rw [idseq, RELAT_1.th45.1]; exact hji
    rw [def7_left (idseq_isFinSequence hi) (FINSEQ_1.singletonSeq_isFinSequence _) hjdom, th49 hji]
  · subst hjeq
    have h42 := FINSEQ_1.th42 (idseq_isFinSequence hi) (i +ᶜ FUNCT_3.one)
    rw [idseq_len hi] at h42
    exact h42.symm

/-- `FINSEQ_2:52` (`Th52`) — `idseq 2 = <*1, 2*>`. -/
theorem th52 : idseq (CARD_1.num2 : TarskiSet.{u}) = FINSEQ_1.pairSeq FUNCT_3.one CARD_1.num2 := by
  rw [two_eq_one_add_one, th51 one_isNatural, th50]; rfl

/-- `FINSEQ_2:53` (`Th53`) — `idseq 3 = <*1, 2, 3*>`. -/
theorem th53 : idseq (CARD_1.num3 : TarskiSet.{u}) = FINSEQ_1.tripleSeq FUNCT_3.one CARD_1.num2 CARD_1.num3 := by
  rw [three_eq_two_add_one, th51 two_isNatural, th52]; rfl

/-- `FINSEQ_2:54` (`Th54`) — `len p ≤ k → p * idseq k = p`. -/
theorem th54 {p k : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hk : ORDINAL1.isNatural k)
    (hle : FINSEQ_1.len p ≤ᵉ k) :
    RELAT_1.comp (idseq k) p = p := by
  have hsub : RELAT_1.dom p ⊆ FINSEQ_1.Seg k := by
    rw [← FINSEQ_1.def3 hp]; exact (FINSEQ_1.th5 (FINSEQ_1.len_isNatural hp) hk).mp hle
  exact RELAT_1.th51 hp.1.1 hsub

/-- `FINSEQ_2:55` (`Th55`) — `idseq k` is a `Permutation of Seg k`. -/
theorem th55 (k : TarskiSet.{u}) :
    FUNCT_2.isPermutation (idseq k) (FINSEQ_1.Seg k) :=
  FUNCT_2.id_isPermutation (FINSEQ_1.Seg k)

/-- `FINSEQ_2:56` (`Th56`) — `Seg k --> a` is a `FinSequence`. -/
theorem th56 {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (a : TarskiSet.{u}) :
    FINSEQ_1.isFinSequence (FUNCOP_1.mapsTo (FINSEQ_1.Seg k) a) :=
  ⟨FUNCOP_1.mapsTo_isFunction _ _, k, hk, (FUNCOP_1.th13 _ _).1⟩

/-- `FINSEQ_2:def 2` — Constant finite sequence `i |-> a = Seg i --> a`. -/
noncomputable def constSeq (i a : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCOP_1.mapsTo (FINSEQ_1.Seg i) a

theorem constSeq_isFinSequence {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (a : TarskiSet.{u}) :
    FINSEQ_1.isFinSequence (constSeq i a) := th56 hi a

theorem constSeq_len {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (a : TarskiSet.{u}) :
    FINSEQ_1.len (constSeq i a) = i :=
  len_eq_of_dom (constSeq_isFinSequence hi a) hi (FUNCOP_1.th13 _ _).1

/-- `FINSEQ_2:57` (`Th57`) — `w ∈ Seg k → (k |-> d).w = d`. -/
theorem th57 {k d w : TarskiSet.{u}} (hw : w ∈ FINSEQ_1.Seg k) :
    FUNCT_1.apply (constSeq k d) w = d :=
  FUNCOP_1.th7 hw

/-- `FINSEQ_2:58` (`Th58`) — `0 |-> a = ∅`. -/
theorem th58 (a : TarskiSet.{u}) : constSeq (∅ : TarskiSet.{u}) a = ∅ :=
  eq_empty_of_len_zero (constSeq_isFinSequence zero_isNatural a) (constSeq_len zero_isNatural a)

/-- `FINSEQ_2:59` (`Th59`) — `1 |-> a = <*a*>`. -/
theorem th59 (a : TarskiSet.{u}) : constSeq (FUNCT_3.one : TarskiSet.{u}) a = FINSEQ_1.singletonSeq a := by
  refine th9 (constSeq_isFinSequence one_isNatural a) (FINSEQ_1.singletonSeq_isFinSequence a)
    (by rw [constSeq_len one_isNatural, th40_len]) ?_
  intro j _ hj
  rw [constSeq, (FUNCOP_1.th13 _ _).1, seg_one] at hj
  have h1 := (TARSKI.def1 _ _).mp hj; subst h1
  rw [th57 (seg_one.symm ▸ (TARSKI.def1 _ _).mpr rfl), th40_apply]

/-- `FINSEQ_2:60` (`Th60`) — `(i + 1) |-> a = (i |-> a) ^ <*a*>`. -/
theorem th60 {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (a : TarskiSet.{u}) :
    constSeq (i +ᶜ FUNCT_3.one) a = FINSEQ_1.concat (constSeq i a) (FINSEQ_1.singletonSeq a) := by
  have hi1 := add_isNatural hi one_isNatural
  have hL := constSeq_isFinSequence hi1 a
  have hR := FINSEQ_1.concat_isFinSequence (constSeq_isFinSequence hi a) (FINSEQ_1.singletonSeq_isFinSequence a)
  refine th9 hL hR (by rw [constSeq_len hi1, th16 (constSeq_isFinSequence hi a), constSeq_len hi]) ?_
  intro j _ hj
  rw [constSeq, (FUNCOP_1.th13 _ _).1] at hj
  rw [th57 hj]
  rcases th7 hi hj with hji | hjeq
  · have hjdom : j ∈ RELAT_1.dom (constSeq i a) := by rw [constSeq, (FUNCOP_1.th13 _ _).1]; exact hji
    rw [def7_left (constSeq_isFinSequence hi a) (FINSEQ_1.singletonSeq_isFinSequence a) hjdom, th57 hji]
  · subst hjeq
    have h42 := FINSEQ_1.th42 (constSeq_isFinSequence hi a) a
    rw [constSeq_len hi] at h42
    exact h42.symm

/-- `FINSEQ_2:61` (`Th61`) — `2 |-> a = <*a, a*>`. -/
theorem th61 (a : TarskiSet.{u}) : constSeq (CARD_1.num2 : TarskiSet.{u}) a = FINSEQ_1.pairSeq a a := by
  rw [two_eq_one_add_one, th60 one_isNatural, th59]; rfl

/-- `FINSEQ_2:62` (`Th62`) — `3 |-> a = <*a, a, a*>`. -/
theorem th62 (a : TarskiSet.{u}) : constSeq (CARD_1.num3 : TarskiSet.{u}) a = FINSEQ_1.tripleSeq a a a := by
  rw [three_eq_two_add_one, th60 two_isNatural, th61]; rfl

/-- `FINSEQ_2:63` (`Th63`) — `k |-> d` is a `FinSequence of D` for `d ∈ D`. -/
theorem th63 {k D d : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hd : d ∈ D) :
    FINSEQ_1.isFinSequenceOf D (constSeq k d) :=
  ⟨constSeq_isFinSequence hk d, XBOOLE_1.th1 (FUNCOP_1.th13 _ _).2 (fun _ hz => (TARSKI.def1 _ _).mp hz ▸ hd)⟩

/-! ## `Th64`–`Th88`: `F.:(p, q)`, `F[;](a, p)`, `F[:](p, a)` on `FinSequence`s -/

private theorem dom_applied_eq {F p q : TarskiSet.{u}} (_hF : FUNCT_1.isFunction F)
    (hp : FUNCT_1.isFunction p) (hq : FUNCT_1.isFunction q)
    (hsub : ZFMISC_1.product (RELAT_1.rng p) (RELAT_1.rng q) ⊆ RELAT_1.dom F) :
    RELAT_1.dom (FUNCOP_1.applied F p q) = RELAT_1.dom p ∩ RELAT_1.dom q := by
  have hcp := FUNCT_3.complex_isFunction p q
  rw [FUNCOP_1.def3]
  have hrng : RELAT_1.rng (FUNCT_3.complex p q) ⊆ RELAT_1.dom F := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hcp.2).mp hy
    have hdomx : x ∈ RELAT_1.dom p ∩ RELAT_1.dom q := (FUNCT_3.complex_dom p q) ▸ hx
    have ⟨hxp, hxq⟩ := (XBOOLE_0.def4 _ _ x).mp hdomx
    rw [FUNCT_3.def7 hx]
    exact hsub _ (ZFMISC_1.th87.mpr ⟨apply_mem_rng hp hxp, apply_mem_rng hq hxq⟩)
  rw [RELAT_1.th27 hrng, (FUNCT_3.complex_dom p q)]

/-- `FINSEQ_2:64` (`Th64`) — `[:rng p, rng q:] ⊆ dom F → F.:(p, q)` is a `FinSequence`. -/
theorem th64 {F p q : TarskiSet.{u}} (hF : FUNCT_1.isFunction F)
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hsub : ZFMISC_1.product (RELAT_1.rng p) (RELAT_1.rng q) ⊆ RELAT_1.dom F) :
    FINSEQ_1.isFinSequence (FUNCOP_1.applied F p q) :=
  VALUED_1.th19 hp hq (FUNCOP_1.applied_isFunction hF hp.1 hq.1) (dom_applied_eq hF hp.1 hq.1 hsub)

/-- `FINSEQ_2:65` (`Th65`) — `len (F.:(p, q)) = min(len p, len q)`. -/
theorem th65 {F p q r : TarskiSet.{u}} (hF : FUNCT_1.isFunction F)
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hsub : ZFMISC_1.product (RELAT_1.rng p) (RELAT_1.rng q) ⊆ RELAT_1.dom F)
    (hr : r = FUNCOP_1.applied F p q) :
    FINSEQ_1.len r = XXREAL_0.min (FINSEQ_1.len p) (FINSEQ_1.len q) := by
  have hrfs := hr ▸ th64 hF hp hq hsub
  have hminNat := mem_omega_nat (th1 (FINSEQ_1.len_isNatural hp) (FINSEQ_1.len_isNatural hq)).1
  refine len_eq_of_dom hrfs hminNat ?_
  rw [hr, dom_applied_eq hF hp.1 hq.1 hsub, ← FINSEQ_1.def3 hp, ← FINSEQ_1.def3 hq]
  exact th2 (FINSEQ_1.len_isNatural hp) (FINSEQ_1.len_isNatural hq) rfl

private theorem dom_appliedLeft_eq {F a p : TarskiSet.{u}} (hF : FUNCT_1.isFunction F)
    (hp : FUNCT_1.isFunction p)
    (hsub : ZFMISC_1.product (TARSKI.singleton a) (RELAT_1.rng p) ⊆ RELAT_1.dom F) :
    RELAT_1.dom (FUNCOP_1.appliedLeft F a p) = RELAT_1.dom p := by
  rw [FUNCOP_1.th31]
  have hsub' : ZFMISC_1.product (RELAT_1.rng (FUNCOP_1.mapsTo (RELAT_1.dom p) a)) (RELAT_1.rng p) ⊆ RELAT_1.dom F := by
    intro z hz
    obtain ⟨x, y, rfl⟩ := prod_mem_exists hz
    have ⟨hx, hy⟩ := ZFMISC_1.th87.mp hz
    exact hsub _ (ZFMISC_1.th87.mpr ⟨(FUNCOP_1.th13 _ _).2 x hx, hy⟩)
  rw [dom_applied_eq hF (FUNCOP_1.mapsTo_isFunction _ _) hp hsub', (FUNCOP_1.th13 _ _).1]
  exact eq_of_sub XBOOLE_1.th17 (fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨hx, hx⟩)

/-- `FINSEQ_2:66` (`Th66`) — `[:{a}, rng p:] ⊆ dom F → F[;](a, p)` is a `FinSequence`. -/
theorem th66 {F a p : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) (hp : FINSEQ_1.isFinSequence p)
    (hsub : ZFMISC_1.product (TARSKI.singleton a) (RELAT_1.rng p) ⊆ RELAT_1.dom F) :
    FINSEQ_1.isFinSequence (FUNCOP_1.appliedLeft F a p) :=
  ⟨FUNCOP_1.applied_isFunction hF (FUNCOP_1.mapsTo_isFunction _ _) hp.1,
   FINSEQ_1.len p, FINSEQ_1.len_isNatural hp,
   (dom_appliedLeft_eq hF hp.1 hsub).trans (FINSEQ_1.def3 hp).symm⟩

/-- `FINSEQ_2:67` (`Th67`) — `len (F[;](a, p)) = len p`. -/
theorem th67 {F a p r : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) (hp : FINSEQ_1.isFinSequence p)
    (hsub : ZFMISC_1.product (TARSKI.singleton a) (RELAT_1.rng p) ⊆ RELAT_1.dom F)
    (hr : r = FUNCOP_1.appliedLeft F a p) :
    FINSEQ_1.len r = FINSEQ_1.len p :=
  len_eq_of_dom (hr ▸ th66 hF hp hsub) (FINSEQ_1.len_isNatural hp)
    (hr ▸ (dom_appliedLeft_eq hF hp.1 hsub).trans (FINSEQ_1.def3 hp).symm)

private theorem dom_appliedRight_eq {F p a : TarskiSet.{u}} (hF : FUNCT_1.isFunction F)
    (hp : FUNCT_1.isFunction p)
    (hsub : ZFMISC_1.product (RELAT_1.rng p) (TARSKI.singleton a) ⊆ RELAT_1.dom F) :
    RELAT_1.dom (FUNCOP_1.appliedRight F p a) = RELAT_1.dom p := by
  rw [FUNCOP_1.th26]
  have hsub' : ZFMISC_1.product (RELAT_1.rng p) (RELAT_1.rng (FUNCOP_1.mapsTo (RELAT_1.dom p) a)) ⊆ RELAT_1.dom F := by
    intro z hz
    obtain ⟨x, y, rfl⟩ := prod_mem_exists hz
    have ⟨hx, hy⟩ := ZFMISC_1.th87.mp hz
    exact hsub _ (ZFMISC_1.th87.mpr ⟨hx, (FUNCOP_1.th13 _ _).2 y hy⟩)
  rw [dom_applied_eq hF hp (FUNCOP_1.mapsTo_isFunction _ _) hsub', (FUNCOP_1.th13 _ _).1]
  exact eq_of_sub XBOOLE_1.th17 (fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨hx, hx⟩)

/-- `FINSEQ_2:68` (`Th68`) — `[:rng p, {a}:] ⊆ dom F → F[:](p, a)` is a `FinSequence`. -/
theorem th68 {F p a : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) (hp : FINSEQ_1.isFinSequence p)
    (hsub : ZFMISC_1.product (RELAT_1.rng p) (TARSKI.singleton a) ⊆ RELAT_1.dom F) :
    FINSEQ_1.isFinSequence (FUNCOP_1.appliedRight F p a) :=
  ⟨FUNCOP_1.applied_isFunction hF hp.1 (FUNCOP_1.mapsTo_isFunction _ _),
   FINSEQ_1.len p, FINSEQ_1.len_isNatural hp,
   (dom_appliedRight_eq hF hp.1 hsub).trans (FINSEQ_1.def3 hp).symm⟩

/-- `FINSEQ_2:69` (`Th69`) — `len (F[:](p, a)) = len p`. -/
theorem th69 {F p a r : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) (hp : FINSEQ_1.isFinSequence p)
    (hsub : ZFMISC_1.product (RELAT_1.rng p) (TARSKI.singleton a) ⊆ RELAT_1.dom F)
    (hr : r = FUNCOP_1.appliedRight F p a) :
    FINSEQ_1.len r = FINSEQ_1.len p :=
  len_eq_of_dom (hr ▸ th68 hF hp hsub) (FINSEQ_1.len_isNatural hp)
    (hr ▸ (dom_appliedRight_eq hF hp.1 hsub).trans (FINSEQ_1.def3 hp).symm)

private theorem prod_rng_sub_dom {D D' E F p q : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D' q) :
    ZFMISC_1.product (RELAT_1.rng p) (RELAT_1.rng q) ⊆ RELAT_1.dom F := by
  rw [hF.2.1 hE]
  intro z hz
  obtain ⟨x, y, rfl⟩ := prod_mem_exists hz
  have ⟨hx, hy⟩ := ZFMISC_1.th87.mp hz
  exact ZFMISC_1.th87.mpr ⟨hp.2 x hx, hq.2 y hy⟩

/-- `FINSEQ_2:70` (`Th70`) — `F.:(p, q)` is a `FinSequence of E`. -/
theorem th70 {D D' E F p q : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D' q) :
    FINSEQ_1.isFinSequenceOf E (FUNCOP_1.applied F p q) :=
  ⟨th64 hF.1.1 hp.1 hq.1 (prod_rng_sub_dom hE hF hp hq),
   by rw [FUNCOP_1.def3]; exact XBOOLE_1.th1 RELAT_1.th26 (rng_sub_of_relOf hF.1.2)⟩

/-- `FINSEQ_2:71` (`Th71`) — `len (F.:(p, q)) = min(len p, len q)`. -/
theorem th71 {D D' E F p q r : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D' q)
    (hr : r = FUNCOP_1.applied F p q) :
    FINSEQ_1.len r = XXREAL_0.min (FINSEQ_1.len p) (FINSEQ_1.len q) :=
  th65 hF.1.1 hp.1 hq.1 (prod_rng_sub_dom hE hF hp hq) hr

/-- `FINSEQ_2:72` (`Th72`) — If `len p = len q`, then `len (F.:(p, q)) = len p = len q`. -/
theorem th72 {D D' E F p q r : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D' q)
    (hlen : FINSEQ_1.len p = FINSEQ_1.len q) (hr : r = FUNCOP_1.applied F p q) :
    FINSEQ_1.len r = FINSEQ_1.len p ∧ FINSEQ_1.len r = FINSEQ_1.len q := by
  have h := th71 hE hF hp hq hr
  rw [← hlen, min_eq_left (XXREAL_0.le_refl (nat_isExtReal (FINSEQ_1.len_isNatural hp.1)))] at h
  exact ⟨h, h.trans hlen⟩

/-- `FINSEQ_2:73` (`Th73`) — `F.:(<*>D, p') = <*>E ∧ F.:(p, <*>D') = <*>E`. -/
theorem th73 {D D' E F p p' : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hp' : FINSEQ_1.isFinSequenceOf D' p') :
    FUNCOP_1.applied F (∅ : TarskiSet.{u}) p' = ∅ ∧ FUNCOP_1.applied F p (∅ : TarskiSet.{u}) = ∅ := by
  have h0D : FINSEQ_1.isFinSequenceOf D (∅ : TarskiSet.{u}) := FINSEQ_1.emptySeq_isFinSequenceOf D
  have h0D' : FINSEQ_1.isFinSequenceOf D' (∅ : TarskiSet.{u}) := FINSEQ_1.emptySeq_isFinSequenceOf D'
  constructor
  · refine eq_empty_of_len_zero (th70 hE hF h0D hp').1 ?_
    rw [th71 hE hF h0D hp' rfl, th20_empty, (th6 (FINSEQ_1.len_isNatural hp'.1)).1]
  · refine eq_empty_of_len_zero (th70 hE hF hp h0D').1 ?_
    rw [th71 hE hF hp h0D' rfl, th20_empty, (th6 (FINSEQ_1.len_isNatural hp.1)).2.1]

/-- `FINSEQ_2:74` (`Th74`) — `F.:(<*d1*>, <*d1'*>) = <*F.(d1, d1')*>`. -/
theorem th74 {D D' E F p q d1 d1' : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D' q)
    (hp1 : p = FINSEQ_1.singletonSeq d1) (hq1 : q = FINSEQ_1.singletonSeq d1') :
    FUNCOP_1.applied F p q = FINSEQ_1.singletonSeq (FUNCT_1.apply F (TARSKI.pair d1 d1')) := by
  have hfs := (th70 hE hF hp hq).1
  have hlen : FINSEQ_1.len (FUNCOP_1.applied F p q) = FUNCT_3.one := by
    rw [th71 hE hF hp hq rfl, hp1, hq1, th40_len, th40_len,
        min_eq_left (XXREAL_0.le_refl (nat_isExtReal one_isNatural))]
  refine th9 hfs (FINSEQ_1.singletonSeq_isFinSequence _) (by rw [hlen, th40_len]) ?_
  intro j _ hj
  have hjd := hj
  rw [← FINSEQ_1.def3 hfs, hlen, seg_one] at hj
  have h1 := (TARSKI.def1 _ _).mp hj; subst h1
  rw [FUNCOP_1.th22 hF.1.1 hp.1.1 hq.1.1 hjd, hp1, hq1, th40_apply, th40_apply, th40_apply]; rfl

/-- `FINSEQ_2:75` (`Th75`) — `F.:(<*d1, d2*>, <*d1', d2'*>) = <*F.(d1, d1'), F.(d2, d2')*>`. -/
theorem th75 {D D' E F p q d1 d2 d1' d2' : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D' q)
    (hp2 : p = FINSEQ_1.pairSeq d1 d2) (hq2 : q = FINSEQ_1.pairSeq d1' d2') :
    FUNCOP_1.applied F p q =
      FINSEQ_1.pairSeq (FUNCT_1.apply F (TARSKI.pair d1 d1')) (FUNCT_1.apply F (TARSKI.pair d2 d2')) := by
  have hfs := (th70 hE hF hp hq).1
  have hlen : FINSEQ_1.len (FUNCOP_1.applied F p q) = CARD_1.num2 := by
    rw [th71 hE hF hp hq rfl, hp2, hq2, th44_len, th44_len,
        min_eq_left (XXREAL_0.le_refl (nat_isExtReal two_isNatural))]
  refine th9 hfs (FINSEQ_1.pairSeq_isFinSequence _ _) (by rw [hlen, th44_len]) ?_
  intro j _ hj
  have hjd := hj
  rw [← FINSEQ_1.def3 hfs, hlen, two_eq_one_add_one] at hj
  rcases th7 one_isNatural hj with hj1 | hj2
  · rw [seg_one] at hj1
    have h1 := (TARSKI.def1 _ _).mp hj1; subst h1
    rw [FUNCOP_1.th22 hF.1.1 hp.1.1 hq.1.1 hjd, hp2, hq2,
        (th44_apply d1 d2).1, (th44_apply d1' d2').1, (th44_apply _ _).1]; rfl
  · subst hj2
    rw [FUNCOP_1.th22 hF.1.1 hp.1.1 hq.1.1 hjd, hp2, hq2, ← two_eq_one_add_one,
        (th44_apply d1 d2).2, (th44_apply d1' d2').2, (th44_apply _ _).2]; rfl

/-- `FINSEQ_2:76` (`Th76`) — `F.:(<*d1, d2, d3*>, <*d1', d2', d3'*>) = <*F.(d1, d1'), F.(d2, d2'), F.(d3, d3')*>`. -/
theorem th76 {D D' E F p q d1 d2 d3 d1' d2' d3' : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D' q)
    (hp3 : p = FINSEQ_1.tripleSeq d1 d2 d3) (hq3 : q = FINSEQ_1.tripleSeq d1' d2' d3') :
    FUNCOP_1.applied F p q =
      FINSEQ_1.tripleSeq (FUNCT_1.apply F (TARSKI.pair d1 d1'))
        (FUNCT_1.apply F (TARSKI.pair d2 d2')) (FUNCT_1.apply F (TARSKI.pair d3 d3')) := by
  have hfs := (th70 hE hF hp hq).1
  have hlen : FINSEQ_1.len (FUNCOP_1.applied F p q) = CARD_1.num3 := by
    rw [th71 hE hF hp hq rfl, hp3, hq3, th45_len, th45_len,
        min_eq_left (XXREAL_0.le_refl (nat_isExtReal three_isNatural))]
  refine th9 hfs (FINSEQ_1.tripleSeq_isFinSequence _ _ _) (by rw [hlen, th45_len]) ?_
  intro j _ hj
  have hjd := hj
  rw [← FINSEQ_1.def3 hfs, hlen, three_eq_two_add_one] at hj
  rcases th7 two_isNatural hj with hj12 | hj3
  · rw [two_eq_one_add_one] at hj12
    rcases th7 one_isNatural hj12 with hj1 | hj2
    · rw [seg_one] at hj1
      have h1 := (TARSKI.def1 _ _).mp hj1; subst h1
      rw [FUNCOP_1.th22 hF.1.1 hp.1.1 hq.1.1 hjd, hp3, hq3,
          (th45_apply d1 d2 d3).1, (th45_apply d1' d2' d3').1, (th45_apply _ _ _).1]; rfl
    · subst hj2
      rw [FUNCOP_1.th22 hF.1.1 hp.1.1 hq.1.1 hjd, hp3, hq3, ← two_eq_one_add_one,
          (th45_apply d1 d2 d3).2.1, (th45_apply d1' d2' d3').2.1, (th45_apply _ _ _).2.1]; rfl
  · subst hj3
    rw [FUNCOP_1.th22 hF.1.1 hp.1.1 hq.1.1 hjd, hp3, hq3, ← three_eq_two_add_one,
        (th45_apply d1 d2 d3).2.2, (th45_apply d1' d2' d3').2.2, (th45_apply _ _ _).2.2]; rfl

private theorem prod_sing_rng_sub_dom {D D' E F d p : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hd : d ∈ D) (hp : FINSEQ_1.isFinSequenceOf D' p) :
    ZFMISC_1.product (TARSKI.singleton d) (RELAT_1.rng p) ⊆ RELAT_1.dom F := by
  rw [hF.2.1 hE]
  intro z hz
  obtain ⟨x, y, rfl⟩ := prod_mem_exists hz
  have ⟨hx, hy⟩ := ZFMISC_1.th87.mp hz
  exact ZFMISC_1.th87.mpr ⟨(TARSKI.def1 _ _).mp hx ▸ hd, hp.2 y hy⟩

/-- `FINSEQ_2:77` (`Th77`) — `F[;](d, p)` is a `FinSequence of E`. -/
theorem th77 {D D' E F d p : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hd : d ∈ D) (hp : FINSEQ_1.isFinSequenceOf D' p) :
    FINSEQ_1.isFinSequenceOf E (FUNCOP_1.appliedLeft F d p) :=
  ⟨th66 hF.1.1 hp.1 (prod_sing_rng_sub_dom hE hF hd hp),
   by rw [FUNCOP_1.th31, FUNCOP_1.def3]; exact XBOOLE_1.th1 RELAT_1.th26 (rng_sub_of_relOf hF.1.2)⟩

/-- `FINSEQ_2:78` (`Th78`) — `len (F[;](d, p)) = len p`. -/
theorem th78 {D D' E F d p r : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hd : d ∈ D) (hp : FINSEQ_1.isFinSequenceOf D' p) (hr : r = FUNCOP_1.appliedLeft F d p) :
    FINSEQ_1.len r = FINSEQ_1.len p :=
  th67 hF.1.1 hp.1 (prod_sing_rng_sub_dom hE hF hd hp) hr

/-- `FINSEQ_2:79` (`Th79`) — `F[;](d, <*>D') = <*>E`. -/
theorem th79 {D D' E F d : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E) (hd : d ∈ D) :
    FUNCOP_1.appliedLeft F d (∅ : TarskiSet.{u}) = ∅ := by
  have h0 : FINSEQ_1.isFinSequenceOf D' (∅ : TarskiSet.{u}) := FINSEQ_1.emptySeq_isFinSequenceOf D'
  exact eq_empty_of_len_zero (th77 hE hF hd h0).1 (by rw [th78 hE hF hd h0 rfl, th20_empty])

/-- `FINSEQ_2:80` (`Th80`) — `F[;](d, <*d1'*>) = <*F.(d, d1')*>`. -/
theorem th80 {D D' E F d p d1' : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E) (hd : d ∈ D)
    (hp : FINSEQ_1.isFinSequenceOf D' p) (hp1 : p = FINSEQ_1.singletonSeq d1') :
    FUNCOP_1.appliedLeft F d p = FINSEQ_1.singletonSeq (FUNCT_1.apply F (TARSKI.pair d d1')) := by
  rw [FUNCOP_1.th31]
  have hdom : RELAT_1.dom p = FINSEQ_1.Seg FUNCT_3.one := by rw [← FINSEQ_1.def3 hp.1, hp1, th40_len]
  rw [hdom]
  exact th74 hE hF (th63 one_isNatural hd) hp (th59 d) hp1

/-- `FINSEQ_2:81` (`Th81`) — `F[;](d, <*d1', d2'*>) = <*F.(d, d1'), F.(d, d2')*>`. -/
theorem th81 {D D' E F d p d1' d2' : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E) (hd : d ∈ D)
    (hp : FINSEQ_1.isFinSequenceOf D' p) (hp2 : p = FINSEQ_1.pairSeq d1' d2') :
    FUNCOP_1.appliedLeft F d p =
      FINSEQ_1.pairSeq (FUNCT_1.apply F (TARSKI.pair d d1')) (FUNCT_1.apply F (TARSKI.pair d d2')) := by
  rw [FUNCOP_1.th31]
  have hdom : RELAT_1.dom p = FINSEQ_1.Seg CARD_1.num2 := by rw [← FINSEQ_1.def3 hp.1, hp2, th44_len]
  rw [hdom]
  exact th75 hE hF (th63 two_isNatural hd) hp (th61 d) hp2

/-- `FINSEQ_2:82` (`Th82`) — `F[;](d, <*d1', d2', d3'*>) = <*F.(d, d1'), F.(d, d2'), F.(d, d3')*>`. -/
theorem th82 {D D' E F d p d1' d2' d3' : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E) (hd : d ∈ D)
    (hp : FINSEQ_1.isFinSequenceOf D' p) (hp3 : p = FINSEQ_1.tripleSeq d1' d2' d3') :
    FUNCOP_1.appliedLeft F d p =
      FINSEQ_1.tripleSeq (FUNCT_1.apply F (TARSKI.pair d d1'))
        (FUNCT_1.apply F (TARSKI.pair d d2')) (FUNCT_1.apply F (TARSKI.pair d d3')) := by
  rw [FUNCOP_1.th31]
  have hdom : RELAT_1.dom p = FINSEQ_1.Seg CARD_1.num3 := by rw [← FINSEQ_1.def3 hp.1, hp3, th45_len]
  rw [hdom]
  exact th76 hE hF (th63 three_isNatural hd) hp (th62 d) hp3

private theorem prod_rng_sing_sub_dom {D D' E F p d' : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hd' : d' ∈ D') :
    ZFMISC_1.product (RELAT_1.rng p) (TARSKI.singleton d') ⊆ RELAT_1.dom F := by
  rw [hF.2.1 hE]
  intro z hz
  obtain ⟨x, y, rfl⟩ := prod_mem_exists hz
  have ⟨hx, hy⟩ := ZFMISC_1.th87.mp hz
  exact ZFMISC_1.th87.mpr ⟨hp.2 x hx, (TARSKI.def1 _ _).mp hy ▸ hd'⟩

/-- `FINSEQ_2:83` (`Th83`) — `F[:](p, d')` is a `FinSequence of E`. -/
theorem th83 {D D' E F p d' : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hd' : d' ∈ D') :
    FINSEQ_1.isFinSequenceOf E (FUNCOP_1.appliedRight F p d') :=
  ⟨th68 hF.1.1 hp.1 (prod_rng_sing_sub_dom hE hF hp hd'),
   by rw [FUNCOP_1.th26, FUNCOP_1.def3]; exact XBOOLE_1.th1 RELAT_1.th26 (rng_sub_of_relOf hF.1.2)⟩

/-- `FINSEQ_2:84` (`Th84`) — `len (F[:](p, d')) = len p`. -/
theorem th84 {D D' E F p d' r : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hd' : d' ∈ D') (hr : r = FUNCOP_1.appliedRight F p d') :
    FINSEQ_1.len r = FINSEQ_1.len p :=
  th69 hF.1.1 hp.1 (prod_rng_sing_sub_dom hE hF hp hd') hr

/-- `FINSEQ_2:85` (`Th85`) — `F[:](<*>D, d') = <*>E`. -/
theorem th85 {D D' E F d' : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E) (hd' : d' ∈ D') :
    FUNCOP_1.appliedRight F (∅ : TarskiSet.{u}) d' = ∅ := by
  have h0 : FINSEQ_1.isFinSequenceOf D (∅ : TarskiSet.{u}) := FINSEQ_1.emptySeq_isFinSequenceOf D
  exact eq_empty_of_len_zero (th83 hE hF h0 hd').1 (by rw [th84 hE hF h0 hd' rfl, th20_empty])

/-- `FINSEQ_2:86` (`Th86`) — `F[:](<*d1*>, d') = <*F.(d1, d')*>`. -/
theorem th86 {D D' E F p d' d1 : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hd' : d' ∈ D') (hp1 : p = FINSEQ_1.singletonSeq d1) :
    FUNCOP_1.appliedRight F p d' = FINSEQ_1.singletonSeq (FUNCT_1.apply F (TARSKI.pair d1 d')) := by
  rw [FUNCOP_1.th26]
  have hdom : RELAT_1.dom p = FINSEQ_1.Seg FUNCT_3.one := by rw [← FINSEQ_1.def3 hp.1, hp1, th40_len]
  rw [hdom]
  exact th74 hE hF hp (th63 one_isNatural hd') hp1 (th59 d')

/-- `FINSEQ_2:87` (`Th87`) — `F[:](<*d1, d2*>, d') = <*F.(d1, d'), F.(d2, d')*>`. -/
theorem th87 {D D' E F p d' d1 d2 : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hd' : d' ∈ D') (hp2 : p = FINSEQ_1.pairSeq d1 d2) :
    FUNCOP_1.appliedRight F p d' =
      FINSEQ_1.pairSeq (FUNCT_1.apply F (TARSKI.pair d1 d')) (FUNCT_1.apply F (TARSKI.pair d2 d')) := by
  rw [FUNCOP_1.th26]
  have hdom : RELAT_1.dom p = FINSEQ_1.Seg CARD_1.num2 := by rw [← FINSEQ_1.def3 hp.1, hp2, th44_len]
  rw [hdom]
  exact th75 hE hF hp (th63 two_isNatural hd') hp2 (th61 d')

/-- `FINSEQ_2:88` (`Th88`) — `F[:](<*d1, d2, d3*>, d') = <*F.(d1, d'), F.(d2, d'), F.(d3, d')*>`. -/
theorem th88 {D D' E F p d' d1 d2 d3 : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hp : FINSEQ_1.isFinSequenceOf D p) (hd' : d' ∈ D') (hp3 : p = FINSEQ_1.tripleSeq d1 d2 d3) :
    FUNCOP_1.appliedRight F p d' =
      FINSEQ_1.tripleSeq (FUNCT_1.apply F (TARSKI.pair d1 d'))
        (FUNCT_1.apply F (TARSKI.pair d2 d')) (FUNCT_1.apply F (TARSKI.pair d3 d')) := by
  rw [FUNCOP_1.th26]
  have hdom : RELAT_1.dom p = FINSEQ_1.Seg CARD_1.num3 := by rw [← FINSEQ_1.def3 hp.1, hp3, th45_len]
  rw [hdom]
  exact th76 hE hF hp (th63 three_isNatural hd') hp3 (th62 d')

/-! ## `FinSequenceSet of D`, `Tuple of i, D`, `i-tuples_on D` (`Def3`–`Def4b`, `Th89`–`Th143`) -/

/-- `FINSEQ_2:def 3` — Mode `FinSequenceSet of D`. -/
def isFinSequenceSetOf (D X : TarskiSet.{u}) : Prop :=
  ∀ a, a ∈ X → FINSEQ_1.isFinSequenceOf D a

/-- `FINSEQ_2:89` (`Th89`) — `D*` is a `FinSequenceSet of D`. -/
theorem th89 (D : TarskiSet.{u}) : isFinSequenceSetOf D (FINSEQ_1.finSeqs D) :=
  fun a ha => (FINSEQ_1.def11 D a).mp ha

/-- `FINSEQ_2:90` (`Th90`) — Every `FinSequenceSet of D` is a subset of `D*`. -/
theorem th90 {D D' : TarskiSet.{u}} (h : isFinSequenceSetOf D D') : D' ⊆ FINSEQ_1.finSeqs D :=
  fun a ha => (FINSEQ_1.def11 D a).mpr (h a ha)

/-- `FINSEQ_2:91` (`Th91`) — Monotonicity of `FinSequenceSet of D` in `D`. -/
theorem th91 {D D' S : TarskiSet.{u}} (hsub : D' ⊆ D) (hS : isFinSequenceSetOf D' S) :
    isFinSequenceSetOf D S :=
  fun a ha => th24 hsub (hS a ha)

/-- `FINSEQ_2:def 4` — Mode `Tuple of i, D`: `i`-element `FinSequence of D`. -/
def isTupleOf (i D p : TarskiSet.{u}) : Prop :=
  FINSEQ_1.isFinSequenceOf D p ∧ FINSEQ_1.len p = i

/-- `FINSEQ_2` — `i-tuples_on D = { s ∈ D* | len s = i }`. -/
noncomputable def tuplesOn (i D : TarskiSet.{u}) : TarskiSet.{u} :=
  CLASSES1.sep (FINSEQ_1.finSeqs D) (fun s => FINSEQ_1.len s = i)

theorem mem_tuplesOn_iff (i D s : TarskiSet.{u}) :
    s ∈ tuplesOn i D ↔ isTupleOf i D s := by
  unfold tuplesOn isTupleOf
  rw [mem_sep_iff, FINSEQ_1.def11]

theorem tuplesOn_isFinSequenceSetOf (i D : TarskiSet.{u}) :
    isFinSequenceSetOf D (tuplesOn i D) :=
  fun s hs => ((mem_tuplesOn_iff i D s).mp hs).1

/-- `FINSEQ_2:92` (`Th92`) — `z ∈ (len z)-tuples_on D`. -/
theorem th92 {D z : TarskiSet.{u}} (hz : FINSEQ_1.isFinSequenceOf D z) :
    z ∈ tuplesOn (FINSEQ_1.len z) D :=
  (mem_tuplesOn_iff _ D z).mpr ⟨hz, rfl⟩

/-- `FINSEQ_2:93` (`Th93`) — `i-tuples_on D = Funcs(Seg i, D)`. -/
theorem th93 {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (D : TarskiSet.{u}) :
    tuplesOn i D = FUNCT_2.Funcs (FINSEQ_1.Seg i) D := by
  apply eq_of_sub
  · intro x hx
    have ⟨⟨hxfs, hxrng⟩, hxlen⟩ := (mem_tuplesOn_iff i D x).mp hx
    exact (FUNCT_2.def2 (FINSEQ_1.Seg i) D x).mpr
      ⟨x, hxfs.1, rfl, (FINSEQ_1.def3 hxfs).symm.trans (by rw [hxlen]), hxrng⟩
  · intro x hx
    obtain ⟨f, hf, hEq, hdom, hrng⟩ := (FUNCT_2.def2 (FINSEQ_1.Seg i) D x).mp hx
    rw [hEq]
    have hfs : FINSEQ_1.isFinSequence f := ⟨hf, i, hi, hdom⟩
    exact (mem_tuplesOn_iff i D f).mpr ⟨⟨hfs, hrng⟩, len_eq_of_dom hfs hi hdom⟩

/-- `FINSEQ_2:94` (`Th94`) — `0-tuples_on D = {<*>D}`. -/
theorem th94 (D : TarskiSet.{u}) : tuplesOn (∅ : TarskiSet.{u}) D = TARSKI.singleton (∅ : TarskiSet.{u}) := by
  apply eq_of_sub
  · intro x hx
    have ⟨hxD, hxlen⟩ := (mem_tuplesOn_iff ∅ D x).mp hx
    exact (TARSKI.def1 _ _).mpr (eq_empty_of_len_zero hxD.1 hxlen)
  · intro x hx
    rw [(TARSKI.def1 _ _).mp hx]
    exact (mem_tuplesOn_iff ∅ D ∅).mpr ⟨FINSEQ_1.emptySeq_isFinSequenceOf D, th20_empty⟩

/-- `FINSEQ_2:95` (`Th95`) — For `z : Tuple of 0, D` and `t : Tuple of i, D`, `z ^ t = t ∧ t ^ z = t`. -/
theorem th95 {i D z t : TarskiSet.{u}} (hz : isTupleOf (∅ : TarskiSet.{u}) D z) (ht : isTupleOf i D t) :
    FINSEQ_1.concat z t = t ∧ FINSEQ_1.concat t z = t := by
  have hz0 : z = ∅ := eq_empty_of_len_zero hz.1.1 hz.2
  rw [hz0]
  exact let h := FINSEQ_1.th34 ht.1.1; ⟨h.2, h.1⟩

/-- `FINSEQ_2:131` (`Th131`) — `z is Tuple of i, D ↔ z ∈ i-tuples_on D`. -/
theorem th131 (i D z : TarskiSet.{u}) : isTupleOf i D z ↔ z ∈ tuplesOn i D :=
  (mem_tuplesOn_iff i D z).symm

/-- `FINSEQ_2:132` (`Th132`) — For `p : FinSequence`, `p ∈ i-tuples_on A ↔ len p = i ∧ rng p ⊆ A`. -/
theorem th132 {A i p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    p ∈ tuplesOn i A ↔ FINSEQ_1.len p = i ∧ RELAT_1.rng p ⊆ A := by
  rw [mem_tuplesOn_iff, isTupleOf]
  exact ⟨fun ⟨⟨_, hr⟩, hl⟩ => ⟨hl, hr⟩, fun ⟨hl, hr⟩ => ⟨⟨hp, hr⟩, hl⟩⟩

/-- `FINSEQ_2:133` (`Th133`) — For `p : FinSequence of A`, `p ∈ i-tuples_on A ↔ len p = i`. -/
theorem th133 {A i p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf A p) :
    p ∈ tuplesOn i A ↔ FINSEQ_1.len p = i := by
  rw [th132 hp.1]
  exact ⟨fun h => h.1, fun h => ⟨h, hp.2⟩⟩

/-- `FINSEQ_2:134` (`Th134`) — `i-tuples_on A ⊆ A*`. -/
theorem th134 (A i : TarskiSet.{u}) : tuplesOn i A ⊆ FINSEQ_1.finSeqs A :=
  th90 (tuplesOn_isFinSequenceSetOf i A)

/-- `FINSEQ_2:135` (`Th135`) — `x ∈ 1-tuples_on A ↔ ∃ a ∈ A, x = <*a*>`. -/
theorem th135 (A x : TarskiSet.{u}) :
    x ∈ tuplesOn FUNCT_3.one A ↔ ∃ a, a ∈ A ∧ x = FINSEQ_1.singletonSeq a := by
  rw [mem_tuplesOn_iff]
  constructor
  · rintro ⟨⟨hxfs, hxrng⟩, hxlen⟩
    have h1dom : FUNCT_3.one ∈ RELAT_1.dom x := by
      rw [← FINSEQ_1.def3 hxfs, hxlen, seg_one]; exact (TARSKI.def1 _ _).mpr rfl
    refine ⟨FUNCT_1.apply x FUNCT_3.one, hxrng _ (apply_mem_rng hxfs.1 h1dom), ?_⟩
    refine th9 hxfs (FINSEQ_1.singletonSeq_isFinSequence _) (by rw [hxlen, th40_len]) ?_
    intro j _ hj
    rw [← FINSEQ_1.def3 hxfs, hxlen, seg_one] at hj
    have h1 := (TARSKI.def1 _ _).mp hj; subst h1
    rw [th40_apply]
  · rintro ⟨a, ha, rfl⟩
    exact ⟨singletonSeq_isFinSequenceOf ha, th40_len a⟩

/-- `FINSEQ_2:96` (`Th96`) — `1-tuples_on D` consists precisely of `<*d*>` for `d ∈ D`. -/
theorem th96 (D x : TarskiSet.{u}) :
    x ∈ tuplesOn FUNCT_3.one D ↔ ∃ d, d ∈ D ∧ x = FINSEQ_1.singletonSeq d := th135 D x

/-- `FINSEQ_2:97` (`Th97`) — For `z : Tuple of 1, D`, `∃ d ∈ D, z = <*d*>`. -/
theorem th97 {D z : TarskiSet.{u}} (hz : isTupleOf FUNCT_3.one D z) :
    ∃ d, d ∈ D ∧ z = FINSEQ_1.singletonSeq d :=
  (th135 D z).mp ((mem_tuplesOn_iff _ D z).mpr hz)

/-- `FINSEQ_2:98` (`Th98`) — `d ∈ D → <*d*> ∈ 1-tuples_on D`. -/
theorem th98 {D d : TarskiSet.{u}} (hd : d ∈ D) :
    FINSEQ_1.singletonSeq d ∈ tuplesOn FUNCT_3.one D :=
  (th135 D _).mpr ⟨d, hd, rfl⟩

/-- `FINSEQ_2:136` (`Th136`) — `<*a*> ∈ 1-tuples_on A → a ∈ A`. -/
theorem th136 {A a : TarskiSet.{u}} (h : FINSEQ_1.singletonSeq a ∈ tuplesOn FUNCT_3.one A) : a ∈ A := by
  have ⟨hxD, _⟩ := (mem_tuplesOn_iff _ A _).mp h
  exact hxD.2 a (by rw [rng_singletonSeq]; exact (TARSKI.def1 _ _).mpr rfl)

/-- `FINSEQ_2:137` (`Th137`) — `x ∈ 2-tuples_on A ↔ ∃ a ∈ A, ∃ b ∈ A, x = <*a, b*>`. -/
theorem th137 (A x : TarskiSet.{u}) :
    x ∈ tuplesOn CARD_1.num2 A ↔ ∃ a, a ∈ A ∧ ∃ b, b ∈ A ∧ x = FINSEQ_1.pairSeq a b := by
  rw [mem_tuplesOn_iff]
  constructor
  · rintro ⟨hxD, hxlen⟩
    obtain ⟨p, q, hp, hq, hlenp, hlenq, rfl⟩ :=
      th23 hxD one_isNatural one_isNatural (hxlen.trans two_eq_one_add_one)
    obtain ⟨a, ha, rfl⟩ := th97 ⟨hp, hlenp⟩
    obtain ⟨b, hb, rfl⟩ := th97 ⟨hq, hlenq⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨th13 ha hb, th44_len a b⟩

/-- `FINSEQ_2:99` (`Th99`) — `2-tuples_on D` consists precisely of `<*d1, d2*>` for `d1, d2 ∈ D`. -/
theorem th99 (D x : TarskiSet.{u}) :
    x ∈ tuplesOn CARD_1.num2 D ↔ ∃ d1, d1 ∈ D ∧ ∃ d2, d2 ∈ D ∧ x = FINSEQ_1.pairSeq d1 d2 :=
  th137 D x

/-- `FINSEQ_2:100` (`Th100`) — For `z : Tuple of 2, D`, `∃ d1 d2 ∈ D, z = <*d1, d2*>`. -/
theorem th100 {D z : TarskiSet.{u}} (hz : isTupleOf CARD_1.num2 D z) :
    ∃ d1, d1 ∈ D ∧ ∃ d2, d2 ∈ D ∧ z = FINSEQ_1.pairSeq d1 d2 :=
  (th137 D z).mp ((mem_tuplesOn_iff _ D z).mpr hz)

/-- `FINSEQ_2:101` (`Th101`) — `d1, d2 ∈ D → <*d1, d2*> ∈ 2-tuples_on D`. -/
theorem th101 {D d1 d2 : TarskiSet.{u}} (h1 : d1 ∈ D) (h2 : d2 ∈ D) :
    FINSEQ_1.pairSeq d1 d2 ∈ tuplesOn CARD_1.num2 D :=
  (th137 D _).mpr ⟨d1, h1, d2, h2, rfl⟩

/-- `FINSEQ_2:138` (`Th138`) — `<*a, b*> ∈ 2-tuples_on A → a ∈ A ∧ b ∈ A`. -/
theorem th138 {A a b : TarskiSet.{u}} (h : FINSEQ_1.pairSeq a b ∈ tuplesOn CARD_1.num2 A) :
    a ∈ A ∧ b ∈ A := by
  have ⟨hxD, _⟩ := (mem_tuplesOn_iff _ A _).mp h
  have h1 : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.pairSeq a b) := by
    rw [← FINSEQ_1.def3 hxD.1, th44_len, two_eq_one_add_one]
    exact th8 one_isNatural one_isNatural (seg_one.symm ▸ (TARSKI.def1 _ _).mpr rfl)
  have h2 : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.pairSeq a b) := by
    rw [← FINSEQ_1.def3 hxD.1, th44_len, two_eq_one_add_one, ← FINSEQ_1.th9 one_isNatural]
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
  exact ⟨(th44_apply a b).1 ▸ th11 hxD h1, (th44_apply a b).2 ▸ th11 hxD h2⟩

/-- `FINSEQ_2:139` (`Th139`) — `x ∈ 3-tuples_on A ↔ ∃ a b c ∈ A, x = <*a, b, c*>`. -/
theorem th139 (A x : TarskiSet.{u}) :
    x ∈ tuplesOn CARD_1.num3 A ↔
      ∃ a, a ∈ A ∧ ∃ b, b ∈ A ∧ ∃ c, c ∈ A ∧ x = FINSEQ_1.tripleSeq a b c := by
  rw [mem_tuplesOn_iff]
  constructor
  · rintro ⟨hxD, hxlen⟩
    obtain ⟨p, q, hp, hq, hlenp, hlenq, rfl⟩ :=
      th23 hxD two_isNatural one_isNatural (hxlen.trans three_eq_two_add_one)
    obtain ⟨a, ha, b, hb, rfl⟩ := th100 ⟨hp, hlenp⟩
    obtain ⟨c, hc, rfl⟩ := th97 ⟨hq, hlenq⟩
    exact ⟨a, ha, b, hb, c, hc, rfl⟩
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
    exact ⟨th14 ha hb hc, th45_len a b c⟩

/-- `FINSEQ_2:102` (`Th102`) — `3-tuples_on D` consists precisely of `<*d1, d2, d3*>`. -/
theorem th102 (D x : TarskiSet.{u}) :
    x ∈ tuplesOn CARD_1.num3 D ↔
      ∃ d1, d1 ∈ D ∧ ∃ d2, d2 ∈ D ∧ ∃ d3, d3 ∈ D ∧ x = FINSEQ_1.tripleSeq d1 d2 d3 :=
  th139 D x

/-- `FINSEQ_2:103` (`Th103`) — For `z : Tuple of 3, D`, `∃ d1 d2 d3 ∈ D, z = <*d1, d2, d3*>`. -/
theorem th103 {D z : TarskiSet.{u}} (hz : isTupleOf CARD_1.num3 D z) :
    ∃ d1, d1 ∈ D ∧ ∃ d2, d2 ∈ D ∧ ∃ d3, d3 ∈ D ∧ z = FINSEQ_1.tripleSeq d1 d2 d3 :=
  (th139 D z).mp ((mem_tuplesOn_iff _ D z).mpr hz)

/-- `FINSEQ_2:104` (`Th104`) — `d1, d2, d3 ∈ D → <*d1, d2, d3*> ∈ 3-tuples_on D`. -/
theorem th104 {D d1 d2 d3 : TarskiSet.{u}} (h1 : d1 ∈ D) (h2 : d2 ∈ D) (h3 : d3 ∈ D) :
    FINSEQ_1.tripleSeq d1 d2 d3 ∈ tuplesOn CARD_1.num3 D :=
  (th139 D _).mpr ⟨d1, h1, d2, h2, d3, h3, rfl⟩

/-- `FINSEQ_2:140` (`Th140`) — `<*a, b, c*> ∈ 3-tuples_on A → a ∈ A ∧ b ∈ A ∧ c ∈ A`. -/
theorem th140 {A a b c : TarskiSet.{u}} (h : FINSEQ_1.tripleSeq a b c ∈ tuplesOn CARD_1.num3 A) :
    a ∈ A ∧ b ∈ A ∧ c ∈ A := by
  have ⟨hxD, _⟩ := (mem_tuplesOn_iff _ A _).mp h
  have h3 : CARD_1.num3 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq a b c) := by
    rw [← FINSEQ_1.def3 hxD.1, th45_len, three_eq_two_add_one, ← FINSEQ_1.th9 two_isNatural]
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
  have h2 : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq a b c) := by
    rw [← FINSEQ_1.def3 hxD.1, th45_len, three_eq_two_add_one]
    exact th8 two_isNatural one_isNatural (by rw [two_eq_one_add_one, ← FINSEQ_1.th9 one_isNatural]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))
  have h1 : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.tripleSeq a b c) := by
    rw [← FINSEQ_1.def3 hxD.1, th45_len, three_eq_two_add_one]
    exact th8 two_isNatural one_isNatural (by rw [two_eq_one_add_one]; exact th8 one_isNatural one_isNatural (seg_one.symm ▸ (TARSKI.def1 _ _).mpr rfl))
  exact ⟨(th45_apply a b c).1 ▸ th11 hxD h1,
    (th45_apply a b c).2.1 ▸ th11 hxD h2,
    (th45_apply a b c).2.2 ▸ th11 hxD h3⟩

/-- `FINSEQ_2:105` (`Th105`) — `x ∈ (i + j)-tuples_on D ↔ ∃ z : Tuple of i, D, ∃ t : Tuple of j, D, x = z ^ t`. -/
theorem th105 {i j : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (D x : TarskiSet.{u}) :
    x ∈ tuplesOn (i +ᶜ j) D ↔ ∃ z t, isTupleOf i D z ∧ isTupleOf j D t ∧ x = FINSEQ_1.concat z t := by
  rw [mem_tuplesOn_iff]
  constructor
  · rintro ⟨hxD, hxlen⟩
    obtain ⟨z, t, hz, ht, hlenz, hlent, rfl⟩ := th23 hxD hi hj hxlen
    exact ⟨z, t, ⟨hz, hlenz⟩, ⟨ht, hlent⟩, rfl⟩
  · rintro ⟨z, t, ⟨hz, hlenz⟩, ⟨ht, hlent⟩, rfl⟩
    exact ⟨concat_isFinSequenceOf hz ht, by rw [FINSEQ_1.th22 hz.1 ht.1, hlenz, hlent]⟩

/-- `FINSEQ_2:106` (`Th106`) — Splitting a `Tuple of i + j, D`. -/
theorem th106 {i j D s : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hs : isTupleOf (i +ᶜ j) D s) :
    ∃ z t, z ∈ tuplesOn i D ∧ t ∈ tuplesOn j D ∧ s = FINSEQ_1.concat z t := by
  obtain ⟨z, t, hz, ht, heq⟩ := (th105 hi hj D s).mp ((mem_tuplesOn_iff _ D s).mpr hs)
  exact ⟨z, t, (mem_tuplesOn_iff i D z).mpr hz, (mem_tuplesOn_iff j D t).mpr ht, heq⟩

/-- `FINSEQ_2:107` (`Th107`) — Concatenation of an `i`-tuple and a `j`-tuple is an `(i + j)`-tuple. -/
theorem th107 {i j D z t : TarskiSet.{u}} (hz : isTupleOf i D z) (ht : isTupleOf j D t) :
    isTupleOf (i +ᶜ j) D (FINSEQ_1.concat z t) :=
  ⟨concat_isFinSequenceOf hz.1 ht.1, by rw [FINSEQ_1.th22 hz.1.1 ht.1.1, hz.2, ht.2]⟩

/-- `FINSEQ_2:108` (`Th108`) — `D* = ⋃_{i ∈ NAT} (i-tuples_on D)`. -/
theorem th108 (D : TarskiSet.{u}) :
    FINSEQ_1.finSeqs D = TARSKI.union (RELAT_1.rng (VALUED_1.mkFun NUMBERS.NAT (fun i => tuplesOn i D))) := by
  apply eq_of_sub
  · intro x hx
    have hxD := (FINSEQ_1.def11 D x).mp hx
    have hlenNat := FINSEQ_1.len_isNatural hxD.1
    refine (TARSKI.def4 _ x).mpr ⟨tuplesOn (FINSEQ_1.len x) D, th92 hxD, ?_⟩
    have hmem : FINSEQ_1.len x ∈ RELAT_1.dom (VALUED_1.mkFun NUMBERS.NAT (fun i => tuplesOn i D)) := by
      rw [VALUED_1.mkFun_dom]; exact nat_mem_omega hlenNat
    have heq := VALUED_1.mkFun_apply (D := NUMBERS.NAT) (F := fun i => tuplesOn i D) (nat_mem_omega hlenNat)
    rw [← heq]
    exact apply_mem_rng (VALUED_1.mkFun_isFunction _ _) hmem
  · intro x hx
    obtain ⟨Y, hxY, hYr⟩ := (TARSKI.def4 _ x).mp hx
    obtain ⟨i, hi, heq⟩ := (FUNCT_1.def3 (VALUED_1.mkFun_isFunction _ _).2).mp hYr
    rw [VALUED_1.mkFun_dom] at hi
    rw [VALUED_1.mkFun_apply hi] at heq
    rw [heq] at hxY
    exact th134 D i x hxY

/-- `FINSEQ_2:109` (`Th109`) — Monotonicity of `i-tuples_on D` in `D`. -/
theorem th109 {i D D' z : TarskiSet.{u}} (hsub : D' ⊆ D) (hz : isTupleOf i D' z) :
    z ∈ tuplesOn i D :=
  (mem_tuplesOn_iff i D z).mpr ⟨th24 hsub hz.1, hz.2⟩

/-- `FINSEQ_2:110` (`Th110`) — For non-empty `D, A`, `i-tuples_on D = j-tuples_on A → i = j`. -/
theorem th110 {i j D A : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hD : D ≠ ∅)
    (heq : tuplesOn i D = tuplesOn j A) : i = j := by
  obtain ⟨d, hd⟩ := XBOOLE_0.th7 hD
  have hmem : constSeq i d ∈ tuplesOn i D := (mem_tuplesOn_iff i D _).mpr ⟨th63 hi hd, constSeq_len hi d⟩
  rw [heq] at hmem
  have ⟨_, hlen⟩ := (mem_tuplesOn_iff j A _).mp hmem
  exact (constSeq_len hi d).symm.trans hlen

/-- `FINSEQ_2:111` (`Th111`) — `idseq i ∈ i-tuples_on NAT`. -/
theorem th111 {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    idseq i ∈ tuplesOn i NUMBERS.NAT :=
  (mem_tuplesOn_iff i NUMBERS.NAT _).mpr ⟨idseq_isFinSequenceOf_NAT hi, idseq_len hi⟩

/-- `FINSEQ_2:112` (`Th112`) — `d ∈ D → i |-> d ∈ i-tuples_on D`. -/
theorem th112 {i D d : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hd : d ∈ D) :
    constSeq i d ∈ tuplesOn i D :=
  (mem_tuplesOn_iff i D _).mpr ⟨th63 hi hd, constSeq_len hi d⟩

/-- `FINSEQ_2:113` (`Th113`) — For `z : Tuple of i, D` and `f : D → D'`, `f * z ∈ i-tuples_on D'`. -/
theorem th113 {i D D' z f : TarskiSet.{u}} (hD' : D' ≠ ∅)
    (hz : isTupleOf i D z) (hf : FUNCT_2.isFunctionOf f D D') :
    RELAT_1.comp z f ∈ tuplesOn i D' :=
  (mem_tuplesOn_iff i D' _).mpr ⟨th32 hz.1 hf (Or.inl hD'), (th33 hz.1 hf (Or.inl hD') rfl).trans hz.2⟩

/-- `FINSEQ_2:114` (`Th114`) — For `z : Tuple of i, D` and `f : Seg i → Seg i` onto `Seg i`, `z * f ∈ i-tuples_on D`. -/
theorem th114 {i D z f : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hz : isTupleOf i D z)
    (hf : FUNCT_2.isFunctionOf f (FINSEQ_1.Seg i) (FINSEQ_1.Seg i)) (honto : RELAT_1.rng f = FINSEQ_1.Seg i) :
    RELAT_1.comp f z ∈ tuplesOn i D := by
  have hle : i ≤ᵉ FINSEQ_1.len z := by rw [hz.2]; exact XXREAL_0.le_refl (nat_isExtReal hi)
  exact (mem_tuplesOn_iff i D _).mpr ⟨th46 hi hz.1 hf hle, th41 hi hz.1.1 hf honto hle rfl⟩

/-- `FINSEQ_2:115` (`Th115`) — For `z : Tuple of i, D` and a permutation `f` of `Seg i`, `z * f` is a `Tuple of i, D`. -/
theorem th115 {i D z f : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hz : isTupleOf i D z)
    (hf : FUNCT_2.isPermutation f (FINSEQ_1.Seg i)) :
    isTupleOf i D (RELAT_1.comp f z) :=
  (mem_tuplesOn_iff i D _).mp (th114 hi hz hf.1 hf.2.2)

/-- `FINSEQ_2:116` (`Th116`) — For `z : Tuple of i, D`, `(z ^ <*d*>).(i + 1) = d`. -/
theorem th116 {i D z d : TarskiSet.{u}} (hz : isTupleOf i D z) :
    FUNCT_1.apply (FINSEQ_1.concat z (FINSEQ_1.singletonSeq d)) (i +ᶜ FUNCT_3.one) = d := by
  rw [← hz.2]; exact FINSEQ_1.th42 hz.1.1 d

/-- `FINSEQ_2:117` (`Th117`) — For `z : Tuple of i + 1, D`, `∃ t ∈ i-tuples_on D, ∃ d ∈ D, z = t ^ <*d*>`. -/
theorem th117 {i D z : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hz : isTupleOf (i +ᶜ FUNCT_3.one) D z) :
    ∃ t d, t ∈ tuplesOn i D ∧ d ∈ D ∧ z = FINSEQ_1.concat t (FINSEQ_1.singletonSeq d) := by
  obtain ⟨t, q, ht, hq, heq⟩ := th106 hi one_isNatural hz
  obtain ⟨d, hd, rfl⟩ := th97 ((mem_tuplesOn_iff _ D q).mp hq)
  exact ⟨t, d, ht, hd, heq⟩

/-- `FINSEQ_2:118` (`Th118`) — For `z : Tuple of i, D`, `z * idseq i = z`. -/
theorem th118 {i D z : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hz : isTupleOf i D z) :
    RELAT_1.comp (idseq i) z = z :=
  th54 hz.1.1 hi (by rw [hz.2]; exact XXREAL_0.le_refl (nat_isExtReal hi))

/-- `FINSEQ_2:119` (`Th119`) — Extensionality of `Tuple of i, D` on `Seg i`. -/
theorem th119 {i D z1 z2 : TarskiSet.{u}} (hz1 : isTupleOf i D z1) (hz2 : isTupleOf i D z2)
    (hval : ∀ j, ORDINAL1.isNatural j → j ∈ FINSEQ_1.Seg i → FUNCT_1.apply z1 j = FUNCT_1.apply z2 j) :
    z1 = z2 :=
  th9 hz1.1.1 hz2.1.1 (hz1.2.trans hz2.2.symm)
    (fun j hj hjd => hval j hj (hz1.2 ▸ (FINSEQ_1.def3 hz1.1.1 ▸ hjd)))

/-- `FINSEQ_2:120` (`Th120`) — `F.:(z1, z2) ∈ i-tuples_on E` for `z1 : Tuple of i, D`, `z2 : Tuple of i, D'`. -/
theorem th120 {i D D' E F z1 z2 : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hz1 : isTupleOf i D z1) (hz2 : isTupleOf i D' z2) :
    FUNCOP_1.applied F z1 z2 ∈ tuplesOn i E :=
  (mem_tuplesOn_iff i E _).mpr ⟨th70 hE hF hz1.1 hz2.1,
    (th72 hE hF hz1.1 hz2.1 (hz1.2.trans hz2.2.symm) rfl).1.trans hz1.2⟩

/-- `FINSEQ_2:121` (`Th121`) — `F[;](d, z) ∈ i-tuples_on E`. -/
theorem th121 {i D D' E F d z : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hd : d ∈ D) (hz : isTupleOf i D' z) :
    FUNCOP_1.appliedLeft F d z ∈ tuplesOn i E :=
  (mem_tuplesOn_iff i E _).mpr ⟨th77 hE hF hd hz.1, (th78 hE hF hd hz.1 rfl).trans hz.2⟩

/-- `FINSEQ_2:122` (`Th122`) — `F[:](z, d') ∈ i-tuples_on E`. -/
theorem th122 {i D D' E F z d' : TarskiSet.{u}} (hE : E ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product D D') E)
    (hz : isTupleOf i D z) (hd' : d' ∈ D') :
    FUNCOP_1.appliedRight F z d' ∈ tuplesOn i E :=
  (mem_tuplesOn_iff i E _).mpr ⟨th83 hE hF hz.1 hd', (th84 hE hF hz.1 hd' rfl).trans hz.2⟩

/-- `FINSEQ_2:123` (`Th123`) — `(i + j) |-> x = (i |-> x) ^ (j |-> x)`. -/
theorem th123 {i j : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (x : TarskiSet.{u}) :
    constSeq (i +ᶜ j) x = FINSEQ_1.concat (constSeq i x) (constSeq j x) := by
  have hL := constSeq_isFinSequence (add_isNatural hi hj) x
  have hRi := constSeq_isFinSequence hi x
  have hRj := constSeq_isFinSequence hj x
  have hR := FINSEQ_1.concat_isFinSequence hRi hRj
  refine th9 hL hR (by rw [constSeq_len (add_isNatural hi hj), FINSEQ_1.th22 hRi hRj, constSeq_len hi, constSeq_len hj]) ?_
  intro k hk hkd
  have hkSeg : k ∈ FINSEQ_1.Seg (i +ᶜ j) := by rw [constSeq, (FUNCOP_1.th13 _ _).1] at hkd; exact hkd
  rw [th57 hkSeg]
  have ⟨h1k, hkij⟩ := (FINSEQ_1.th1 hk).mp hkSeg
  rcases XXREAL_0.le_connected (nat_isExtReal hk) (nat_isExtReal hi) with hki | hik
  · have hkiSeg : k ∈ FINSEQ_1.Seg i := (FINSEQ_1.th1 hk).mpr ⟨h1k, hki⟩
    have hkid : k ∈ RELAT_1.dom (constSeq i x) := by rw [constSeq, (FUNCOP_1.th13 _ _).1]; exact hkiSeg
    rw [def7_left hRi hRj hkid, th57 hkiSeg]
  · by_cases hkeq : k = i
    · subst hkeq
      have hkiSeg : k ∈ FINSEQ_1.Seg k := (FINSEQ_1.th1 hk).mpr ⟨h1k, XXREAL_0.le_refl (nat_isExtReal hk)⟩
      have hkid : k ∈ RELAT_1.dom (constSeq k x) := by rw [constSeq, (FUNCOP_1.th13 _ _).1]; exact hkiSeg
      rw [def7_left hRi hRj hkid, th57 hkiSeg]
    · have hiklt : i <ᵉ k := ⟨hik, fun h => hkeq h.symm⟩
      have hm : ORDINAL1.isNatural (k -ᶜ i) := sub_isNatural hk hi hik
      have h1m : FUNCT_3.one ≤ᵉ k -ᶜ i := by
        have h1 : i +ᶜ FUNCT_3.one ≤ᵉ k := by
          rcases NAT_1.th6 hk with rfl | ⟨t, ht, rfl⟩
          · exact (hiklt.2 (XXREAL_0.th1 (nat_isExtReal hi) (nat_isExtReal zero_isNatural) hiklt.1 (NAT_1.th2 hi))).elim
          · exact (XREAL_1.th6 (nat_isReal hi) (nat_isReal ht) (nat_isReal one_isNatural)).mp ((NAT_1.th13 hi ht).mp hiklt)
        rw [XCMPLX_0.add_comm (nat_isComplex hi) (nat_isComplex one_isNatural)] at h1
        exact (XREAL_1.th19 (nat_isReal one_isNatural) (nat_isReal hi) (nat_isReal hk)).mp h1
      have hmj : k -ᶜ i ≤ᵉ j := by
        rw [XCMPLX_0.add_comm (nat_isComplex hi) (nat_isComplex hj)] at hkij
        have hsub := (XREAL_1.th6 (nat_isReal hk) (XREAL_0.add_isReal (nat_isReal hj) (nat_isReal hi)) (XREAL_0.neg_isReal (nat_isReal hi))).mp hkij
        change k -ᶜ i ≤ᵉ (j +ᶜ i) -ᶜ i at hsub
        rw [← XCMPLX_1.th26 (nat_isComplex hj) (nat_isComplex hi)] at hsub
        exact hsub
      have hmSeg : k -ᶜ i ∈ FINSEQ_1.Seg j := (FINSEQ_1.th1 hm).mpr ⟨h1m, hmj⟩
      have hmd : k -ᶜ i ∈ RELAT_1.dom (constSeq j x) := by rw [constSeq, (FUNCOP_1.th13 _ _).1]; exact hmSeg
      have hkeq2 : i +ᶜ (k -ᶜ i) = k := by
        rw [XCMPLX_0.add_comm (nat_isComplex hi) (nat_isComplex hm)]
        exact (XCMPLX_1.th27 (nat_isComplex hk) (nat_isComplex hi)).symm
      have hright := def7_right hRi hRj hmd
      rw [constSeq_len hi, hkeq2] at hright
      rw [hright, th57 hmSeg]

/-- `FINSEQ_2:124` (`Th124`) — For `x : Tuple of i, D`, `dom x = Seg i`. -/
theorem th124 {i D x : TarskiSet.{u}} (hx : isTupleOf i D x) :
    RELAT_1.dom x = FINSEQ_1.Seg i :=
  (FINSEQ_1.def3 hx.1.1).symm.trans (by rw [hx.2])

/-- `FINSEQ_2:127` (`Th127`) — `rng <*x1, x2*> = {x1, x2}`. -/
theorem th127 (x1 x2 : TarskiSet.{u}) :
    RELAT_1.rng (FINSEQ_1.pairSeq x1 x2) = TARSKI.upair x1 x2 := by
  rw [FINSEQ_1.pairSeq, FINSEQ_1.th31 (FINSEQ_1.singletonSeq_isFinSequence x1) (FINSEQ_1.singletonSeq_isFinSequence x2),
      rng_singletonSeq, rng_singletonSeq]
  exact ENUMSET1.th1.symm

/-- `FINSEQ_2:128` (`Th128`) — `rng <*x1, x2, x3*> = {x1, x2, x3}`. -/
theorem th128 (x1 x2 x3 : TarskiSet.{u}) :
    RELAT_1.rng (FINSEQ_1.tripleSeq x1 x2 x3) = ENUMSET1.enumset3 x1 x2 x3 := by
  rw [(FINSEQ_1.th43 x1 x2 x3).2, FINSEQ_1.th31 (FINSEQ_1.pairSeq_isFinSequence x1 x2) (FINSEQ_1.singletonSeq_isFinSequence x3),
      th127, rng_singletonSeq]
  exact ENUMSET1.th3.symm

/-- `FINSEQ_2:129` (`Th129`) — `p1 ⊆ q ∧ p2 ⊆ q ∧ len p1 = len p2 → p1 = p2`. -/
theorem th129 {p1 p2 q : TarskiSet.{u}} (hp1 : FINSEQ_1.isFinSequence p1)
    (hp2 : FINSEQ_1.isFinSequence p2) (hq : FINSEQ_1.isFinSequence q)
    (h1 : p1 ⊆ q) (h2 : p2 ⊆ q) (hlen : FINSEQ_1.len p1 = FINSEQ_1.len p2) :
    p1 = p2 := by
  have ⟨hd1, hv1⟩ := (GRFUNC_1.th2 hp1.1 hq.1).mp h1
  have ⟨_, hv2⟩ := (GRFUNC_1.th2 hp2.1 hq.1).mp h2
  refine th9 hp1 hp2 hlen fun j _ hj => ?_
  have hj2 : j ∈ RELAT_1.dom p2 := (FINSEQ_1.def3 hp2).symm ▸ hlen ▸ (FINSEQ_1.def3 hp1 ▸ hj)
  exact (hv1 j hj).trans (hv2 j hj2).symm

/-- `FINSEQ_2:130` (`Th130`) — Non-empty `s : FinSequence of D` splits as `<*n*> ^ w`. -/
theorem th130 {D s : TarskiSet.{u}} (hs : FINSEQ_1.isFinSequenceOf D s) (hne : s ≠ ∅) :
    ∃ w n, FINSEQ_1.isFinSequenceOf D w ∧ n ∈ D ∧ s = FINSEQ_1.concat (FINSEQ_1.singletonSeq n) w := by
  have h1le : FUNCT_3.one ≤ᵉ FINSEQ_1.len s := (FINSEQ_1.th20 hs.1).mp hne
  have hlenNat := FINSEQ_1.len_isNatural hs.1
  have hm : ORDINAL1.isNatural (FINSEQ_1.len s -ᶜ FUNCT_3.one) := sub_isNatural hlenNat one_isNatural h1le
  have hlen : FINSEQ_1.len s = FUNCT_3.one +ᶜ (FINSEQ_1.len s -ᶜ FUNCT_3.one) := by
    rw [XCMPLX_0.add_comm (nat_isComplex one_isNatural) (nat_isComplex hm)]
    exact XCMPLX_1.th27 (nat_isComplex hlenNat) (nat_isComplex one_isNatural)
  obtain ⟨p, w, hp, hw, hlenp, _, rfl⟩ := th23 hs one_isNatural hm hlen
  obtain ⟨n, hn, rfl⟩ := th97 ⟨hp, hlenp⟩
  exact ⟨w, n, hw, hn, rfl⟩

/-- `FINSEQ_2:141` (`Th141`) — `x ∈ i-tuples_on A → x` is an `i`-element `FinSequence`. -/
theorem th141 {i A x : TarskiSet.{u}} (hx : x ∈ tuplesOn i A) :
    FINSEQ_1.isFinSequence x ∧ FINSEQ_1.len x = i :=
  let h := (mem_tuplesOn_iff i A x).mp hx
  ⟨h.1.1, h.2⟩

/-- `FINSEQ_2:142` (`Th142`) — `n-tuples_on A ⊆ A*`. -/
theorem th142 (A n : TarskiSet.{u}) : tuplesOn n A ⊆ FINSEQ_1.finSeqs A :=
  th134 A n

/-- `FINSEQ_2:143` (`Th143`) — `n |-> x = m |-> x → n = m`. -/
theorem th143 {n m : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (x : TarskiSet.{u}) (heq : constSeq n x = constSeq m x) : n = m := by
  have h := congrArg FINSEQ_1.len heq
  rw [constSeq_len hn x, constSeq_len hm x] at h
  exact h

/-! ## `M#` (`Def5`), `*-->a` (`Def6`), and `Th144`–`Th146` -/

/-- `FINSEQ_2:def 5` — `M# : ManySortedSet of I*` with `(M#).i = product (M * i)`. -/
noncomputable def manySortedProd (I M : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (FINSEQ_1.finSeqs I) (fun i => CARD_3.product (RELAT_1.comp i M))

theorem manySortedProd_isManySortedSet (I M : TarskiSet.{u}) :
    PBOOLE.isManySortedSet (FINSEQ_1.finSeqs I) (manySortedProd I M) :=
  PBOOLE.msLambda_isManySortedSet _ _

theorem def5 {I M i : TarskiSet.{u}} (hi : i ∈ FINSEQ_1.finSeqs I) :
    FUNCT_1.apply (manySortedProd I M) i = CARD_3.product (RELAT_1.comp i M) :=
  PBOOLE.msLambda_apply _ hi

/-- `FINSEQ_2:def 6` — `*-->a : Function of NAT, {a}*` with `(*-->a).n = n |-> a`. -/
noncomputable def starMapsTo (a : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun NUMBERS.NAT (fun n => constSeq n a)

theorem starMapsTo_isFunctionOf (a : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (starMapsTo a) NUMBERS.NAT (FINSEQ_1.finSeqs (TARSKI.singleton a)) := by
  have hf := VALUED_1.mkFun_isFunction NUMBERS.NAT (fun n => constSeq n a)
  have hdom : RELAT_1.dom (starMapsTo a) = NUMBERS.NAT := VALUED_1.mkFun_dom _ _
  have hrng : RELAT_1.rng (starMapsTo a) ⊆ FINSEQ_1.finSeqs (TARSKI.singleton a) := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    have hnNat : n ∈ NUMBERS.NAT := (VALUED_1.mkFun_dom NUMBERS.NAT (fun n => constSeq n a)) ▸ hn
    rw [VALUED_1.mkFun_apply hnNat]
    exact (FINSEQ_1.def11 _ _).mpr (th63 (mem_omega_nat hnNat) ((TARSKI.def1 _ _).mpr rfl))
  have hne : FINSEQ_1.finSeqs (TARSKI.singleton a) ≠ ∅ := fun h0 =>
    (XBOOLE_0.empty_iff ∅).mp (h0 ▸ (FINSEQ_1.def11 (TARSKI.singleton a) ∅).mpr (FINSEQ_1.emptySeq_isFinSequenceOf (TARSKI.singleton a)))
  exact ⟨⟨hf, RELSET_1.th4 hf.1 (hdom ▸ subset_refl _) hrng⟩, ⟨fun _ => hdom, fun h => (hne h).elim⟩⟩

theorem def6 {a n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FUNCT_1.apply (starMapsTo a) n = constSeq n a :=
  VALUED_1.mkFun_apply (nat_mem_omega hn)

/-- `FINSEQ_2:144` (`Th144`) — `(a .--> b) * (n |-> a) = n |-> b`. -/
theorem th144 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (a b : TarskiSet.{u}) :
    RELAT_1.comp (constSeq n a) (FUNCOP_1.dotArrow a b) = constSeq n b := by
  have hcn := constSeq_isFinSequence hn a
  have hda := FUNCOP_1.dotArrow_isFunction a b
  have hrng : RELAT_1.rng (constSeq n a) ⊆ RELAT_1.dom (FUNCOP_1.dotArrow a b) := by
    rw [FUNCOP_1.dotArrow, (FUNCOP_1.th13 (TARSKI.singleton a) b).1]
    exact (FUNCOP_1.th13 _ _).2
  have ⟨hcomp, hlen⟩ := th29 hcn hda hrng rfl
  refine th9 hcomp (constSeq_isFinSequence hn b) (by rw [hlen, constSeq_len hn, constSeq_len hn]) ?_
  intro j _ hj
  have hjSeg : j ∈ FINSEQ_1.Seg n := by rw [← FINSEQ_1.def3 hcomp, hlen, constSeq_len hn] at hj; exact hj
  rw [FUNCT_1.th12 hcn.1.2 hda.2 hj, th57 hjSeg, FUNCOP_1.th72, th57 hjSeg]

/-- `FINSEQ_2:145` (`Th145`) — For `M = a .--> D`, `(M# * (*-->a)).n = Funcs(Seg n, D)`. -/
theorem th145 {a D n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FUNCT_1.apply (RELAT_1.comp (starMapsTo a) (manySortedProd (TARSKI.singleton a) (FUNCOP_1.dotArrow a D))) n =
      FUNCT_2.Funcs (FINSEQ_1.Seg n) D := by
  have hst := (starMapsTo_isFunctionOf a).1.1
  have hmp := (manySortedProd_isManySortedSet (TARSKI.singleton a) (FUNCOP_1.dotArrow a D)).1
  have hndom : n ∈ RELAT_1.dom (starMapsTo a) := by rw [starMapsTo, VALUED_1.mkFun_dom]; exact nat_mem_omega hn
  have hval : FUNCT_1.apply (starMapsTo a) n ∈ RELAT_1.dom (manySortedProd (TARSKI.singleton a) (FUNCOP_1.dotArrow a D)) := by
    rw [def6 hn, (manySortedProd_isManySortedSet _ _).2]
    exact (FINSEQ_1.def11 _ _).mpr (th63 hn ((TARSKI.def1 _ _).mpr rfl))
  have hcompDom : n ∈ RELAT_1.dom (RELAT_1.comp (starMapsTo a) (manySortedProd (TARSKI.singleton a) (FUNCOP_1.dotArrow a D))) :=
    (FUNCT_1.th11 hst.2).mpr ⟨hndom, hval⟩
  rw [FUNCT_1.th12 hst.2 hmp.2 hcompDom, def6 hn,
      def5 ((FINSEQ_1.def11 _ _).mpr (th63 hn ((TARSKI.def1 _ _).mpr rfl))),
      th144 hn a D, constSeq]
  exact (CARD_3.th11 (FINSEQ_1.Seg n) D).symm

/-- `FINSEQ_2:146` (`Th146`) — If `Shift(p, n) ⊆ F` and `i ∈ dom p`, then `F.(n + i) = p.i`. -/
theorem th146 {F p n i : TarskiSet.{u}} (hF : FUNCT_1.isFunction F)
    (hn : ORDINAL1.isNatural n) (hi : ORDINAL1.isNatural i)
    (hsub : VALUED_1.Shift p n ⊆ F) (hid : i ∈ RELAT_1.dom p) :
    FUNCT_1.apply F (n +ᶜ i) = FUNCT_1.apply p i := by
  have ⟨_, hval⟩ := (GRFUNC_1.th2 (VALUED_1.Shift_isFunction p n) hF).mp hsub
  have hmem : i +ᶜ n ∈ RELAT_1.dom (VALUED_1.Shift p n) := VALUED_1.th24 hi hid
  rw [XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex hi), ← hval (i +ᶜ n) hmem]
  exact VALUED_1.def12_apply hn hi hid

end FINSEQ_2
