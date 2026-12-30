/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/nat_1.miz`.
Authors: Grzegorz Bancerek (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ENUMSET1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.ORDINAL1
public import MizarCCL.RELSET_1
public import MizarCCL.PARTFUN1
public import MizarCCL.WELLORD2
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_4
public import MizarCCL.ORDINAL2
public import MizarCCL.ORDINAL3
public import MizarCCL.FINSET_1
public import MizarCCL.FRAENKEL
public import MizarCCL.CARD_1
public import MizarCCL.PBOOLE
public import MizarCCL.ARYTM_2
public import MizarCCL.ARYTM_1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_1
public import MizarCCL.AXIOMS
public import MizarCCL.REAL_1

/-!
# The Fundamental Properties of Natural Numbers

1–1 Lean rendering of Mizar article `NAT_1`
(`vendor/mml/nat_1.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 56 in `mizarccl_translation_order.yaml`).

Covers:
- All 60 theorems (`th1`–`th60`, zero canceled slots);
- All 3 definitions (`def1`: `min*`; `def2`: mode `sequence of X`;
  `def3`: sequence shift `s ^\ k`);
- Local lemma `lm1` (`rng (s ^\ k) ⊆ rng s`);
- All 18 schemes (`sch_Ind`, `sch_NatInd`, `sch_DefbyInd`, `sch_CompInd`,
  `sch_Min`, `sch_Max`, `sch_Regr`, `sch_Ind1`, `sch_CompInd1`,
  `sch_Indfrom1`, `sch_LambdaRecEx`, `sch_LambdaRecExD`, `sch_RecUn`,
  `sch_RecUnD`, `sch_LambdaRecUn`, `sch_LambdaRecUnD`, `sch_MinIndex`,
  `sch_MinPred`);
- All cluster registrations and functor redefinitions.
-/

@[expose] public section

universe u

open TarskiSet TARSKI

attribute [local instance] Classical.propDecidable

namespace NAT_1

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local prefix:75 " -ᶜ " => XCMPLX_0.neg
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Numerals `11`–`14` and private helpers -/

noncomputable def num11 : TarskiSet.{u} := ORDINAL1.succ CARD_1.num10
noncomputable def num12 : TarskiSet.{u} := ORDINAL1.succ num11
noncomputable def num13 : TarskiSet.{u} := ORDINAL1.succ num12
noncomputable def num14 : TarskiSet.{u} := ORDINAL1.succ num13

private theorem nat_mem_omega {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n ∈ ORDINAL1.omega := (ORDINAL1.def12 n).mp hn

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XREAL_0.isReal n := NUMBERS.NAT_sub_REAL n (nat_mem_omega hn)

private theorem rC {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XCMPLX_0.isComplex a :=
  XREAL_0.real_isComplex ha

private theorem rE {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XXREAL_0.isExtReal a :=
  XREAL_0.real_isExtReal ha

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  ORDINAL1.empty_isNatural

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) :=
  ARYTM_3.lm2

private theorem num1_eq_one : (CARD_1.num1 : TarskiSet.{u}) = FUNCT_3.one :=
  NUMBERS.lm2.symm

private theorem omega_ne_empty : (ORDINAL1.omega : TarskiSet.{u}) ≠ ∅ := by
  intro h
  have h0 : (∅ : TarskiSet.{u}) ∈ ORDINAL1.omega := nat_mem_omega zero_isNatural
  rw [h] at h0
  exact (XBOOLE_0.empty_iff _).mp h0

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := nat_isReal zero_isNatural
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := nat_isReal one_isNatural

private theorem zero_ne_one : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := by
  intro h
  have h1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
    rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
  rw [← h] at h1
  exact (XBOOLE_0.empty_iff _).mp h1

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨XREAL_0.lm8, zero_ne_one⟩

private theorem add_zero {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ ∅ = a := by
  rw [XCMPLX_0.add_real ha zero_isReal, ARYTM_0.th11 ha zero_isReal rfl]

private theorem zero_add {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (rC zero_isReal) (rC ha), add_zero ha]

private theorem mul_one {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ FUNCT_3.one = a := by
  rw [XCMPLX_0.mul_real ha one_isReal, ARYTM_0.th19 ha one_isReal rfl]

private theorem one_mul {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_comm (rC one_isReal) (rC ha), mul_one ha]

private theorem mul_zero {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ ∅ = ∅ := by
  rw [XCMPLX_0.mul_real ha zero_isReal, ARYTM_0.th12 ha zero_isReal rfl]

private theorem zero_mul {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) *ᶜ a = ∅ := by
  rw [XCMPLX_0.mul_comm (rC zero_isReal) (rC ha), mul_zero ha]

private theorem le_refl {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a ≤ᵉ a :=
  XXREAL_0.le_refl (rE ha)

private theorem le_trans {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hbc : b ≤ᵉ c) : a ≤ᵉ c :=
  XREAL_0.lm6 ha hb hc hab hbc

private theorem le_antisymm {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hab : a ≤ᵉ b) (hba : b ≤ᵉ a) : a = b :=
  XREAL_0.lm4 ha hb hab hba

private theorem le_total {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) : a ≤ᵉ b ∨ b ≤ᵉ a :=
  XXREAL_0.le_connected (rE ha) (rE hb)

private theorem lt_of_le_of_lt {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans ha hb hc hab hbc.1, fun h => hbc.2 (le_antisymm hb hc hbc.1 (h ▸ hab))⟩

private theorem lt_of_lt_of_le {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hbc : b ≤ᵉ c) : a <ᵉ c :=
  ⟨le_trans ha hb hc hab.1 hbc, fun h => hab.2 (le_antisymm ha hb hab.1 (h ▸ hbc))⟩

private theorem lt_trans {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  lt_of_le_of_lt ha hb hc hab.1 hbc

private theorem not_le_iff_lt {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) : ¬ (a ≤ᵉ b) ↔ b <ᵉ a := by
  constructor
  · intro h
    rcases le_total ha hb with hab | hba
    · exact (h hab).elim
    · exact ⟨hba, fun heq => h (heq ▸ le_refl hb)⟩
  · intro hba hab
    exact hba.2 (le_antisymm hb ha hba.1 hab)

private theorem not_lt_iff_le {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) : ¬ (a <ᵉ b) ↔ b ≤ᵉ a := by
  constructor
  · intro h
    rcases le_total ha hb with hab | hba
    · by_cases heq : a = b
      · rw [heq]; exact le_refl hb
      · exact (h ⟨hab, heq⟩).elim
    · exact hba
  · intro hba hab
    exact hab.2 (le_antisymm ha hb hab.1 hba)

/-! ## `Th1`, addition/multiplication closure, and induction schemes -/

/-- `NAT_1:1` — if `X ⊆ REAL`, `0 ∈ X`, and `∀ x ∈ X, x + 1 ∈ X`, then `∀ n : Nat, n ∈ X`. -/
theorem th1 {X : TarskiSet.{u}} (hX : X ⊆ NUMBERS.REAL)
    (h0 : (∅ : TarskiSet.{u}) ∈ X)
    (hstep : ∀ x : TarskiSet.{u}, XREAL_0.isReal x → x ∈ X → (x +ᶜ FUNCT_3.one) ∈ X)
    {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n ∈ X :=
  AXIOMS.th3 hX h0 hstep n (nat_mem_omega hn)

/-- `NAT_1` registration: `cluster n + k -> natural` for `n, k : Nat`. -/
theorem add_isNatural {n k : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hk : ORDINAL1.isNatural k) :
    ORDINAL1.isNatural (n +ᶜ k) :=
  (ORDINAL1.def12 _).mpr (AXIOMS.th2 (nat_mem_omega hn) (nat_mem_omega hk))

/-- `NAT_1` redefinition: `n + k -> Element of NAT`. -/
theorem add_mem_NAT {n k : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hk : ORDINAL1.isNatural k) :
    (n +ᶜ k) ∈ ORDINAL1.omega :=
  nat_mem_omega (add_isNatural hn hk)

/-- `NAT_1:sch Ind` — induction on `Element of NAT`. -/
theorem sch_Ind (P : TarskiSet.{u} → Prop)
    (h0 : P (∅ : TarskiSet.{u}))
    (hstep : ∀ k : TarskiSet.{u}, ORDINAL1.isNatural k → P k → P (k +ᶜ FUNCT_3.one)) :
    ∀ k : TarskiSet.{u}, k ∈ ORDINAL1.omega → P k := by
  let A := AXIOMS.sep ORDINAL1.omega P
  have hAsub : A ⊆ NUMBERS.REAL := fun x hx =>
    NUMBERS.NAT_sub_REAL x ((AXIOMS.sep_iff _ _ _).mp hx).1
  have h0A : (∅ : TarskiSet.{u}) ∈ A :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨nat_mem_omega zero_isNatural, h0⟩
  have hstepA : ∀ x : TarskiSet.{u}, XREAL_0.isReal x → x ∈ A → (x +ᶜ FUNCT_3.one) ∈ A := by
    intro x _ hxA
    have ⟨hxom, hxP⟩ := (AXIOMS.sep_iff _ _ _).mp hxA
    have hxN : ORDINAL1.isNatural x := (ORDINAL1.def12 x).mpr hxom
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨add_mem_NAT hxN one_isNatural, hstep x hxN hxP⟩
  intro k hk
  exact ((AXIOMS.sep_iff _ _ _).mp (th1 hAsub h0A hstepA ((ORDINAL1.def12 k).mpr hk))).2

/-- `NAT_1:sch NatInd` — induction on `Nat`. -/
theorem sch_NatInd (P : TarskiSet.{u} → Prop)
    (h0 : P (∅ : TarskiSet.{u}))
    (hstep : ∀ k : TarskiSet.{u}, ORDINAL1.isNatural k → P k → P (k +ᶜ FUNCT_3.one)) :
    ∀ k : TarskiSet.{u}, ORDINAL1.isNatural k → P k := fun k hk =>
  sch_Ind P h0 hstep k (nat_mem_omega hk)

/-- `NAT_1` registration: `cluster n * k -> natural` for `n, k : Nat`. -/
theorem mul_isNatural {n k : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hk : ORDINAL1.isNatural k) :
    ORDINAL1.isNatural (n *ᶜ k) := by
  refine sch_NatInd (fun k => ORDINAL1.isNatural (n *ᶜ k)) ?_ ?_ k hk
  · rw [mul_zero (nat_isReal hn)]; exact zero_isNatural
  · intro m hm hnm
    rw [XCMPLX_1.th8 (rC (nat_isReal hn)) (rC (nat_isReal hm)) (rC one_isReal), mul_one (nat_isReal hn)]
    exact add_isNatural hnm hn

/-- `NAT_1` redefinition: `n * k -> Element of NAT`. -/
theorem mul_mem_NAT {n k : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hk : ORDINAL1.isNatural k) :
    (n *ᶜ k) ∈ ORDINAL1.omega :=
  nat_mem_omega (mul_isNatural hn hk)

/-! ## `Th2`–`Th24` and Schemes `DefbyInd`, `CompInd`, `Min`, `Max`, `Regr`, `Ind1`, `CompInd1` -/

/-- `NAT_1:2` — `0 ≤ i`. -/
theorem th2 {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) : (∅ : TarskiSet.{u}) ≤ᵉ i :=
  (XREAL_0.nonneg_iff_mem_REALplus (nat_isReal hi)).mpr (ARYTM_2.th2 i (nat_mem_omega hi))

/-- `NAT_1:3` — `0 ≠ i → 0 < i`. -/
theorem th3 {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (h : (∅ : TarskiSet.{u}) ≠ i) :
    (∅ : TarskiSet.{u}) <ᵉ i :=
  ⟨th2 hi, h⟩

/-- `NAT_1:4` — `i ≤ j → i * h ≤ j * h`. -/
theorem th4 {i j h : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j) (hh : ORDINAL1.isNatural h)
    (hij : i ≤ᵉ j) : (i *ᶜ h) ≤ᵉ (j *ᶜ h) :=
  XREAL_1.th64 (nat_isReal hi) (nat_isReal hj) (nat_isReal hh) hij (th2 hh)

/-- `NAT_1:5` — `0 < i + 1`. -/
theorem th5 {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    (∅ : TarskiSet.{u}) <ᵉ (i +ᶜ FUNCT_3.one) :=
  XREAL_1.th34 (nat_isReal hi) one_isReal (th2 hi) zero_lt_one

/-- `NAT_1:6` — `i = 0 ∨ ∃ k : Nat, i = k + 1`. -/
theorem th6 {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    i = ∅ ∨ ∃ k : TarskiSet.{u}, ORDINAL1.isNatural k ∧ i = k +ᶜ FUNCT_3.one := by
  refine sch_NatInd (fun i => i = ∅ ∨ ∃ k, ORDINAL1.isNatural k ∧ i = k +ᶜ FUNCT_3.one)
    (Or.inl rfl) (fun k hk _ => Or.inr ⟨k, hk, rfl⟩) i hi

/-- `NAT_1:7` — `i + j = 0 → i = 0 ∧ j = 0`. -/
theorem th7 {i j : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h : i +ᶜ j = ∅) : i = ∅ ∧ j = ∅ := by
  have hi0 := XREAL_1.th27 (nat_isReal hi) (nat_isReal hj) (th2 hi) (th2 hj) h
  rw [hi0, zero_add (nat_isReal hj)] at h
  exact ⟨hi0, h⟩

/-- `NAT_1` registration: `cluster non zero for Nat`. -/
theorem exists_nonzero_Nat : ∃ n : TarskiSet.{u}, ORDINAL1.isNatural n ∧ n ≠ ∅ :=
  ⟨FUNCT_3.one, one_isNatural, zero_ne_one.symm⟩

/-- `NAT_1` registration: `cluster m + n -> non zero` for `n` non-zero. -/
theorem add_nonzero_Nat {m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅) :
    (m +ᶜ n) ≠ ∅ := fun h => hn0 (th7 hm hn h).2

/-- `NAT_1:sch DefbyInd` — existence and uniqueness of recursively defined relation on `Nat`. -/
theorem sch_DefbyInd {N : TarskiSet.{u}} (hN : ORDINAL1.isNatural N)
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ k l, ORDINAL1.isNatural k → ORDINAL1.isNatural l → ORDINAL1.isNatural (F k l))
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hP : ∀ k n, ORDINAL1.isNatural k → ORDINAL1.isNatural n →
      (P k n ↔ (k = ∅ ∧ n = N) ∨ ∃ m l, ORDINAL1.isNatural m ∧ ORDINAL1.isNatural l ∧
        k = m +ᶜ FUNCT_3.one ∧ P m l ∧ n = F k l)) :
    (∀ k, ORDINAL1.isNatural k → ∃ n, ORDINAL1.isNatural n ∧ P k n) ∧
    (∀ k n m, ORDINAL1.isNatural k → ORDINAL1.isNatural n → ORDINAL1.isNatural m →
      P k n → P k m → n = m) := by
  constructor
  · apply sch_NatInd (fun k => ∃ n, ORDINAL1.isNatural n ∧ P k n)
    · exact ⟨N, hN, (hP ∅ N zero_isNatural hN).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · intro k hk ⟨l, hl, hkl⟩
      have hk1 := add_isNatural hk one_isNatural
      have hFk := hF (k +ᶜ FUNCT_3.one) l hk1 hl
      exact ⟨F (k +ᶜ FUNCT_3.one) l, hFk,
        (hP (k +ᶜ FUNCT_3.one) (F (k +ᶜ FUNCT_3.one) l) hk1 hFk).mpr
          (Or.inr ⟨k, l, hk, hl, rfl, hkl, rfl⟩)⟩
  · intro k n m hk hn hm h1 h2
    revert n m
    refine sch_NatInd (fun k => ∀ n m, ORDINAL1.isNatural n → ORDINAL1.isNatural m → P k n → P k m → n = m) ?_ ?_ k hk
    · intro n m hn hm h0n h0m
      rcases (hP ∅ n zero_isNatural hn).mp h0n with ⟨_, rfl⟩ | ⟨k, _, hk, _, h0eq, _, _⟩
      · rcases (hP ∅ m zero_isNatural hm).mp h0m with ⟨_, rfl⟩ | ⟨k, _, hk, _, h0eq, _, _⟩
        · rfl
        · exact ((th5 hk).2 h0eq).elim
      · exact ((th5 hk).2 h0eq).elim
    · intro k hk ih n m hn hm h1n h1m
      have hk1 := add_isNatural hk one_isNatural
      rcases (hP (k +ᶜ FUNCT_3.one) n hk1 hn).mp h1n with ⟨h0eq, _⟩ | ⟨l, u, hl, hu, heq1, hlu, rfl⟩
      · exact ((th5 hk).2 h0eq.symm).elim
      · rcases (hP (k +ᶜ FUNCT_3.one) m hk1 hm).mp h1m with ⟨h0eq, _⟩ | ⟨v, w, hv, hw, heq2, hvw, rfl⟩
        · exact ((th5 hk).2 h0eq.symm).elim
        · have hkl : k = l := XCMPLX_1.th2 (rC (nat_isReal hk)) (rC (nat_isReal hl)) (rC one_isReal) heq1
          have hkv : k = v := XCMPLX_1.th2 (rC (nat_isReal hk)) (rC (nat_isReal hv)) (rC one_isReal) heq2
          subst hkl; subst hkv
          rw [ih u w hu hw hlu hvw]

/-- `NAT_1:8` — `i ≤ j + 1 → i ≤ j ∨ i = j + 1`. -/
theorem th8 {i j : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h : i ≤ᵉ (j +ᶜ FUNCT_3.one)) : i ≤ᵉ j ∨ i = j +ᶜ FUNCT_3.one := by
  refine sch_NatInd (fun j => ∀ i, ORDINAL1.isNatural i → i ≤ᵉ (j +ᶜ FUNCT_3.one) → i ≤ᵉ j ∨ i = j +ᶜ FUNCT_3.one)
    ?_ ?_ j hj i hi h
  · intro i hi hle
    rw [zero_add one_isReal] at hle
    rcases th6 hi with rfl | ⟨k, hk, rfl⟩
    · exact Or.inl (le_refl zero_isReal)
    · have hk0 : k ≤ᵉ ∅ := by
        have := (XREAL_1.th6 (nat_isReal hk) zero_isReal one_isReal).mpr (by rw [zero_add one_isReal]; exact hle)
        exact this
      have hk_eq : k = ∅ := le_antisymm (nat_isReal hk) zero_isReal hk0 (th2 hk)
      rw [hk_eq, zero_add one_isReal]; exact Or.inr rfl
  · intro j hj ih i hi hle
    rcases th6 hi with rfl | ⟨k, hk, rfl⟩
    · exact Or.inl (th2 (add_isNatural hj one_isNatural))
    · have hkj : k ≤ᵉ (j +ᶜ FUNCT_3.one) :=
        (XREAL_1.th6 (nat_isReal hk) (nat_isReal (add_isNatural hj one_isNatural)) one_isReal).mpr hle
      rcases ih k hk hkj with h1 | h2
      · exact Or.inl ((XREAL_1.th6 (nat_isReal hk) (nat_isReal hj) one_isReal).mp h1)
      · exact Or.inr (congrArg (fun x => x +ᶜ FUNCT_3.one) h2)

/-- `NAT_1:9` — `i ≤ j ∧ j ≤ i + 1 → i = j ∨ j = i + 1`. -/
theorem th9 {i j : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1 : i ≤ᵉ j) (h2 : j ≤ᵉ (i +ᶜ FUNCT_3.one)) : i = j ∨ j = i +ᶜ FUNCT_3.one := by
  rcases th8 hj hi h2 with hji | heq
  · exact Or.inl (le_antisymm (nat_isReal hi) (nat_isReal hj) h1 hji)
  · exact Or.inr heq

/-- `NAT_1:10` — `i ≤ j → ∃ k : Nat, j = i + k`. -/
theorem th10 {i j : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h : i ≤ᵉ j) : ∃ k : TarskiSet.{u}, ORDINAL1.isNatural k ∧ j = i +ᶜ k := by
  refine sch_NatInd (fun j => i ≤ᵉ j → ∃ k, ORDINAL1.isNatural k ∧ j = i +ᶜ k) ?_ ?_ j hj h
  · intro hi0
    have hi_eq : i = ∅ := le_antisymm (nat_isReal hi) zero_isReal hi0 (th2 hi)
    exact ⟨∅, zero_isNatural, by rw [hi_eq, add_zero zero_isReal]⟩
  · intro j hj ih hij1
    rcases th8 hi hj hij1 with hij | rfl
    · obtain ⟨k, hk, rfl⟩ := ih hij
      exact ⟨k +ᶜ FUNCT_3.one, add_isNatural hk one_isNatural,
        (XCMPLX_1.th1 (rC (nat_isReal hi)) (rC (nat_isReal hk)) (rC one_isReal)).symm⟩
    · exact ⟨∅, zero_isNatural, (add_zero (nat_isReal (add_isNatural hj one_isNatural))).symm⟩

/-- `NAT_1:11` — `i ≤ i + j`. -/
theorem th11 {i j : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j) :
    i ≤ᵉ (i +ᶜ j) := by
  rw [XCMPLX_0.add_comm (rC (nat_isReal hi)) (rC (nat_isReal hj))]
  exact XREAL_1.th31 (nat_isReal hj) (nat_isReal hi) (th2 hj)

/-- `NAT_1:sch CompInd` — complete (strong) induction on `Nat`. -/
theorem sch_CompInd (P : TarskiSet.{u} → Prop)
    (h : ∀ k, ORDINAL1.isNatural k → (∀ n, ORDINAL1.isNatural n → n <ᵉ k → P n) → P k) :
    ∀ k, ORDINAL1.isNatural k → P k := by
  have hall : ∀ k, ORDINAL1.isNatural k → ∀ n, ORDINAL1.isNatural n → n ≤ᵉ k → P n := by
    apply sch_NatInd (fun k => ∀ n, ORDINAL1.isNatural n → n ≤ᵉ k → P n)
    · intro n hn hn0
      have hne : n = ∅ := le_antisymm (nat_isReal hn) zero_isReal hn0 (th2 hn)
      rw [hne]; exact h ∅ zero_isNatural (fun m hm hm0 => (hm0.2 (le_antisymm (nat_isReal hm) zero_isReal hm0.1 (th2 hm))).elim)
    · intro k hk ih n hn hnk1
      rcases th8 hn hk hnk1 with hnk | rfl
      · exact ih n hn hnk
      · exact h (k +ᶜ FUNCT_3.one) (add_isNatural hk one_isNatural) (fun m hm hmk1 => by
          rcases th8 hm hk hmk1.1 with hmk | heq
          · exact ih m hm hmk
          · exact (hmk1.2 heq).elim)
  exact fun k hk => hall k hk k hk (le_refl (nat_isReal hk))

/-- `NAT_1:sch Min` — well-ordering of `Nat`: least `k` satisfying `P`. -/
theorem sch_Min (P : TarskiSet.{u} → Prop)
    (hex : ∃ k, ORDINAL1.isNatural k ∧ P k) :
    ∃ k, ORDINAL1.isNatural k ∧ P k ∧ ∀ n, ORDINAL1.isNatural n → P n → k ≤ᵉ n := by
  refine Classical.byContradiction fun hno => ?_
  have hnot : ∀ k, ORDINAL1.isNatural k → ¬ P k := by
    apply sch_CompInd (fun k => ¬ P k)
    intro k hk ih hPk
    apply hno
    refine ⟨k, hk, hPk, fun n hn hPn => ?_⟩
    rw [← not_lt_iff_le (nat_isReal hn) (nat_isReal hk)]
    intro hnk
    exact ih n hn hnk hPn
  obtain ⟨k, hk, hPk⟩ := hex
  exact hnot k hk hPk

/-- `NAT_1:sch Max` — greatest `k` satisfying `P` below an upper bound `N`. -/
theorem sch_Max (P : TarskiSet.{u} → Prop) {N : TarskiSet.{u}} (hN : ORDINAL1.isNatural N)
    (hbnd : ∀ k, ORDINAL1.isNatural k → P k → k ≤ᵉ N)
    (hex : ∃ k, ORDINAL1.isNatural k ∧ P k) :
    ∃ k, ORDINAL1.isNatural k ∧ P k ∧ ∀ n, ORDINAL1.isNatural n → P n → n ≤ᵉ k := by
  let Q : TarskiSet.{u} → Prop := fun m => ∀ n, ORDINAL1.isNatural n → P n → n ≤ᵉ m
  have hQex : ∃ m, ORDINAL1.isNatural m ∧ Q m := ⟨N, hN, hbnd⟩
  obtain ⟨k, hk, hQk, hkmin⟩ := sch_Min Q hQex
  refine ⟨k, hk, ?_, hQk⟩
  refine Classical.byContradiction fun hnPk => ?_
  rcases th6 hk with rfl | ⟨m, hm, rfl⟩
  · obtain ⟨n, hn, hPn⟩ := hex
    have hn0 : n = ∅ := le_antisymm (nat_isReal hn) zero_isReal (hQk n hn hPn) (th2 hn)
    exact hnPk (hn0 ▸ hPn)
  · have hQm : Q m := by
      intro n hn hPn
      rcases th8 hn hm (hQk n hn hPn) with hnm | rfl
      · exact hnm
      · exact (hnPk hPn).elim
    have hle := hkmin m hm hQm
    have hlt := XREAL_1.th29 one_isReal (nat_isReal hm) zero_lt_one
    exact hlt.2 (le_antisymm (nat_isReal hm) (nat_isReal (add_isNatural hm one_isNatural)) hlt.1 hle)

/-- `NAT_1:12` — `i ≤ j → i ≤ j + h`. -/
theorem th12 {i j h : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j) (hh : ORDINAL1.isNatural h)
    (hij : i ≤ᵉ j) : i ≤ᵉ (j +ᶜ h) :=
  le_trans (nat_isReal hi) (nat_isReal hj) (nat_isReal (add_isNatural hj hh)) hij (th11 hj hh)

/-- `NAT_1:13` — `i < j + 1 ↔ i ≤ j`. -/
theorem th13 {i j : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j) :
    i <ᵉ (j +ᶜ FUNCT_3.one) ↔ i ≤ᵉ j := by
  constructor
  · intro h
    rcases th8 hi hj h.1 with hij | heq
    · exact hij
    · exact (h.2 heq).elim
  · intro h
    exact lt_of_le_of_lt (nat_isReal hi) (nat_isReal hj) (nat_isReal (add_isNatural hj one_isNatural))
      h (XREAL_1.th29 one_isReal (nat_isReal hj) zero_lt_one)

/-- `NAT_1:14` — `j < 1 → j = 0`. -/
theorem th14 {j : TarskiSet.{u}} (hj : ORDINAL1.isNatural j)
    (h : j <ᵉ FUNCT_3.one) : j = ∅ := by
  rw [← zero_add one_isReal] at h
  exact le_antisymm (nat_isReal hj) zero_isReal ((th13 hj zero_isNatural).mp h) (th2 hj)

/-- `NAT_1:15` — `i * j = 1 → i = 1`. -/
theorem th15 {i j : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h : i *ᶜ j = FUNCT_3.one) : i = FUNCT_3.one := by
  have hjne : j ≠ ∅ := by
    intro h0; rw [h0, mul_zero (nat_isReal hi)] at h; exact zero_ne_one h
  have hj1 : FUNCT_3.one ≤ᵉ j := by
    rcases th6 hj with rfl | ⟨k, hk, rfl⟩
    · exact (hjne rfl).elim
    · exact XREAL_1.th31 (nat_isReal hk) one_isReal (th2 hk)
  have hi_le : i ≤ᵉ FUNCT_3.one := by
    rw [← h]; exact XREAL_1.th151 (nat_isReal hi) (nat_isReal hj) (th2 hi) hj1
  have hine : i ≠ ∅ := by
    intro h0; rw [h0, zero_mul (nat_isReal hj)] at h; exact zero_ne_one h
  have hi1 : FUNCT_3.one ≤ᵉ i := by
    rcases th6 hi with rfl | ⟨k, hk, rfl⟩
    · exact (hine rfl).elim
    · exact XREAL_1.th31 (nat_isReal hk) one_isReal (th2 hk)
  exact le_antisymm (nat_isReal hi) one_isReal hi_le hi1

/-- `NAT_1:16` — `k ≠ 0 → n < n + k`. -/
theorem th16 {k n : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n)
    (hk0 : k ≠ ∅) : n <ᵉ (n +ᶜ k) :=
  XREAL_1.th29 (nat_isReal hk) (nat_isReal hn) (th3 hk hk0.symm)

/-- `NAT_1:sch Regr` — downward induction (regression) to `0`. -/
theorem sch_Regr (P : TarskiSet.{u} → Prop)
    (hex : ∃ k, ORDINAL1.isNatural k ∧ P k)
    (hstep : ∀ k, ORDINAL1.isNatural k → k ≠ ∅ → P k →
      ∃ n, ORDINAL1.isNatural n ∧ n <ᵉ k ∧ P n) :
    P (∅ : TarskiSet.{u}) := by
  obtain ⟨k, hk, hPk, hkmin⟩ := sch_Min P hex
  by_cases h0 : k = ∅
  · exact h0 ▸ hPk
  · obtain ⟨n, hn, hnk, hPn⟩ := hstep k hk h0 hPk
    exact (hnk.2 (le_antisymm (nat_isReal hn) (nat_isReal hk) hnk.1 (hkmin n hn hPn))).elim

/-- `NAT_1:17` — Euclidean division existence: `0 < m → ∀ n, ∃ k t, n = m * k + t ∧ t < m`. -/
theorem th17 {m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (hm0 : (∅ : TarskiSet.{u}) <ᵉ m) :
    ∃ k t : TarskiSet.{u}, ORDINAL1.isNatural k ∧ ORDINAL1.isNatural t ∧
      n = (m *ᶜ k) +ᶜ t ∧ t <ᵉ m := by
  refine sch_NatInd (fun n => ∃ k t, ORDINAL1.isNatural k ∧ ORDINAL1.isNatural t ∧ n = (m *ᶜ k) +ᶜ t ∧ t <ᵉ m)
    ?_ ?_ n hn
  · exact ⟨∅, ∅, zero_isNatural, zero_isNatural, by rw [mul_zero (nat_isReal hm), add_zero zero_isReal], hm0⟩
  · intro n hn ⟨k, t, hk, ht, hneq, htm⟩
    rw [hneq]
    have ht1_le : (t +ᶜ FUNCT_3.one) ≤ᵉ m := by
      rcases th6 hm with rfl | ⟨m', hm', rfl⟩
      · exact (hm0.2 rfl).elim
      · exact (XREAL_1.th6 (nat_isReal ht) (nat_isReal hm') one_isReal).mp ((th13 ht hm').mp htm)
    by_cases heq : t +ᶜ FUNCT_3.one = m
    · refine ⟨k +ᶜ FUNCT_3.one, ∅, add_isNatural hk one_isNatural, zero_isNatural, ?_, hm0⟩
      rw [add_zero (nat_isReal (mul_isNatural hm (add_isNatural hk one_isNatural))),
          XCMPLX_1.th8 (rC (nat_isReal hm)) (rC (nat_isReal hk)) (rC one_isReal),
          mul_one (nat_isReal hm),
          ← XCMPLX_1.th1 (rC (nat_isReal (mul_isNatural hm hk))) (rC (nat_isReal ht)) (rC one_isReal), heq]
    · refine ⟨k, t +ᶜ FUNCT_3.one, hk, add_isNatural ht one_isNatural, ?_, ⟨ht1_le, heq⟩⟩
      exact (XCMPLX_1.th1 (rC (nat_isReal (mul_isNatural hm hk))) (rC (nat_isReal ht)) (rC one_isReal)).symm

/-- `NAT_1:18` — Euclidean division uniqueness. -/
theorem th18 {n m k t k1 t1 : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hk : ORDINAL1.isNatural k) (ht : ORDINAL1.isNatural t)
    (hk1 : ORDINAL1.isNatural k1) (ht1 : ORDINAL1.isNatural t1)
    (heq1 : n = (m *ᶜ k) +ᶜ t) (htm : t <ᵉ m)
    (heq2 : n = (m *ᶜ k1) +ᶜ t1) (ht1m : t1 <ᵉ m) :
    k = k1 ∧ t = t1 := by
  have hmain : (m *ᶜ k) +ᶜ t = (m *ᶜ k1) +ᶜ t1 := heq1.symm.trans heq2
  have hk_eq : k = k1 := by
    have hlt_imp : ∀ a b c d : TarskiSet.{u},
        ORDINAL1.isNatural a → ORDINAL1.isNatural b → ORDINAL1.isNatural c → ORDINAL1.isNatural d →
        (m *ᶜ a) +ᶜ c = (m *ᶜ b) +ᶜ d → c <ᵉ m → a <ᵉ b → False := by
      intro a b c d ha hb hc hd heq hcm hab
      have ha1 : (a +ᶜ FUNCT_3.one) ≤ᵉ b := by
        rcases th6 hb with rfl | ⟨b', hb', rfl⟩
        · exact (hab.2 (le_antisymm (nat_isReal ha) zero_isReal hab.1 (th2 ha))).elim
        · exact (XREAL_1.th6 (nat_isReal ha) (nat_isReal hb') one_isReal).mp ((th13 ha hb').mp hab)
      have hm1 : (m *ᶜ (a +ᶜ FUNCT_3.one)) ≤ᵉ (m *ᶜ b) := by
        rw [XCMPLX_0.mul_comm (rC (nat_isReal hm)) (rC (nat_isReal (add_isNatural ha one_isNatural))),
            XCMPLX_0.mul_comm (rC (nat_isReal hm)) (rC (nat_isReal hb))]
        exact th4 (add_isNatural ha one_isNatural) hb hm ha1
      rw [XCMPLX_1.th8 (rC (nat_isReal hm)) (rC (nat_isReal ha)) (rC one_isReal), mul_one (nat_isReal hm)] at hm1
      have hlt : ((m *ᶜ a) +ᶜ c) <ᵉ ((m *ᶜ a) +ᶜ m) := by
        have := XREAL_1.th8 (nat_isReal hc) (nat_isReal hm) (nat_isReal (mul_isNatural hm ha))
          (nat_isReal (mul_isNatural hm ha)) hcm (le_refl (nat_isReal (mul_isNatural hm ha)))
        rw [XCMPLX_0.add_comm (rC (nat_isReal hc)) (rC (nat_isReal (mul_isNatural hm ha))),
            XCMPLX_0.add_comm (rC (nat_isReal hm)) (rC (nat_isReal (mul_isNatural hm ha)))] at this
        exact this
      have hle2 := le_trans (nat_isReal (add_isNatural (mul_isNatural hm ha) hm))
        (nat_isReal (mul_isNatural hm hb)) (nat_isReal (add_isNatural (mul_isNatural hm hb) hd))
        hm1 (th11 (mul_isNatural hm hb) hd)
      have hlt2 := lt_of_lt_of_le (nat_isReal (add_isNatural (mul_isNatural hm ha) hc))
        (nat_isReal (add_isNatural (mul_isNatural hm ha) hm))
        (nat_isReal (add_isNatural (mul_isNatural hm hb) hd)) hlt hle2
      exact hlt2.2 heq
    rcases le_total (nat_isReal hk) (nat_isReal hk1) with hle | hge
    · by_cases heq : k = k1
      · exact heq
      · exact (hlt_imp k k1 t t1 hk hk1 ht ht1 hmain htm ⟨hle, heq⟩).elim
    · by_cases heq : k1 = k
      · exact heq.symm
      · exact (hlt_imp k1 k t1 t hk1 hk ht1 ht hmain.symm ht1m ⟨hge, heq⟩).elim
  subst hk_eq
  rw [XCMPLX_0.add_comm (rC (nat_isReal (mul_isNatural hm hk))) (rC (nat_isReal ht)),
      XCMPLX_0.add_comm (rC (nat_isReal (mul_isNatural hm hk))) (rC (nat_isReal ht1))] at hmain
  exact ⟨rfl, XCMPLX_1.th2 (rC (nat_isReal ht)) (rC (nat_isReal ht1)) (rC (nat_isReal (mul_isNatural hm hk))) hmain⟩

/-- `NAT_1` registration: `cluster -> ordinal for Nat`. -/
theorem nat_isOrdinal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : ORDINAL1.isOrdinal n :=
  ORDINAL1.natural_isOrdinal hn

/-- `NAT_1` registration: `cluster non empty ordinal for Subset of REAL`. -/
theorem exists_nonempty_ordinal_REAL_subset :
    ∃ X : TarskiSet.{u}, X ⊆ NUMBERS.REAL ∧ X ≠ ∅ ∧ ORDINAL1.isOrdinal X :=
  ⟨ORDINAL1.omega, NUMBERS.NAT_sub_REAL,
    omega_ne_empty,
    ORDINAL1.def11.1⟩

/-- `NAT_1:19` — `k < k + n ↔ 1 ≤ n`. -/
theorem th19 {k n : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n) :
    k <ᵉ (k +ᶜ n) ↔ FUNCT_3.one ≤ᵉ n := by
  constructor
  · intro h
    have hne : n ≠ ∅ := fun h0 => by rw [h0, add_zero (nat_isReal hk)] at h; exact h.2 rfl
    rcases th6 hn with rfl | ⟨m, hm, rfl⟩
    · exact (hne rfl).elim
    · exact XREAL_1.th31 (nat_isReal hm) one_isReal (th2 hm)
  · intro h
    exact XREAL_1.th29 (nat_isReal hn) (nat_isReal hk)
      (lt_of_lt_of_le zero_isReal one_isReal (nat_isReal hn) zero_lt_one h)

/-- `NAT_1:20` — `k < n → n - 1 ∈ NAT`. -/
theorem th20 {k n : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n)
    (h : k <ᵉ n) : (n -ᶜ FUNCT_3.one) ∈ ORDINAL1.omega := by
  rcases th6 hn with rfl | ⟨m, hm, rfl⟩
  · exact (h.2 (le_antisymm (nat_isReal hk) zero_isReal h.1 (th2 hk))).elim
  · rw [← XCMPLX_1.th26 (rC (nat_isReal hm)) (rC one_isReal)]
    exact nat_mem_omega hm

/-- `NAT_1:21` — `k ≤ n → n - k ∈ NAT`. -/
theorem th21 {k n : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n)
    (h : k ≤ᵉ n) : (n -ᶜ k) ∈ ORDINAL1.omega := by
  obtain ⟨m, hm, rfl⟩ := th10 hk hn h
  rw [XCMPLX_0.add_comm (rC (nat_isReal hk)) (rC (nat_isReal hm)),
      ← XCMPLX_1.th26 (rC (nat_isReal hm)) (rC (nat_isReal hk))]
  exact nat_mem_omega hm

/-- `NAT_1:22` — `m < n + 1 → m < n ∨ m = n`. -/
theorem th22 {m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (h : m <ᵉ (n +ᶜ FUNCT_3.one)) : m <ᵉ n ∨ m = n := by
  have hle := (th13 hm hn).mp h
  by_cases heq : m = n
  · exact Or.inr heq
  · exact Or.inl ⟨hle, heq⟩

/-- `NAT_1:23` — `k < 2 → k = 0 ∨ k = 1`. -/
theorem th23 {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k)
    (h : k <ᵉ XCMPLX_1.two) : k = ∅ ∨ k = FUNCT_3.one := by
  have h2 : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
    have h1P : (FUNCT_3.one : TarskiSet.{u}) ∈ ARYTM_2.REALplus := ARYTM_2.th20.{u, u}.2
    rw [XCMPLX_0.add_real one_isReal one_isReal, ARYTM_0.add_pos_pos h1P h1P,
        ARYTM_2.lm47 (ARYTM_2.lm5 FUNCT_3.one (nat_mem_omega one_isNatural))
                     (ARYTM_2.lm5 FUNCT_3.one (nat_mem_omega one_isNatural)),
        ← ARYTM_2.lm45 (nat_mem_omega one_isNatural) (nat_mem_omega one_isNatural), NUMBERS.lm2,
        ORDINAL2.th28 (ORDINAL1.natural_isOrdinal (ORDINAL1.succ_isNatural zero_isNatural)) (ORDINAL1.natural_isOrdinal zero_isNatural),
        ORDINAL2.th27 (ORDINAL1.natural_isOrdinal (ORDINAL1.succ_isNatural zero_isNatural)), ← NUMBERS.lm2]
    rfl
  rw [h2] at h
  rcases th22 hk one_isNatural h with hlt | heq
  · exact Or.inl (th14 hk hlt)
  · exact Or.inr heq

/-- `NAT_1` registration: `cluster non zero for Element of NAT`. -/
theorem exists_nonzero_NAT : ∃ n : TarskiSet.{u}, n ∈ ORDINAL1.omega ∧ n ≠ ∅ :=
  ⟨FUNCT_3.one, nat_mem_omega one_isNatural, zero_ne_one.symm⟩

/-- `NAT_1` registration: `cluster -> non negative for Element of NAT`. -/
theorem NAT_nonneg {n : TarskiSet.{u}} (hn : n ∈ ORDINAL1.omega) : (∅ : TarskiSet.{u}) ≤ᵉ n :=
  th2 ((ORDINAL1.def12 n).mpr hn)

/-- `NAT_1` registration: `cluster -> non negative for Nat`. -/
theorem nat_nonneg {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : (∅ : TarskiSet.{u}) ≤ᵉ n :=
  th2 hn

/-- `NAT_1:24` — `i ≠ 0 ∧ h = j * i → j ≤ h`. -/
theorem th24 {i j h : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hi0 : i ≠ ∅) (heq : h = j *ᶜ i) : j ≤ᵉ h := by
  rw [heq]
  have hi1 : FUNCT_3.one ≤ᵉ i := by
    rcases th6 hi with rfl | ⟨k, hk, rfl⟩
    · exact (hi0 rfl).elim
    · exact XREAL_1.th31 (nat_isReal hk) one_isReal (th2 hk)
  exact XREAL_1.th151 (nat_isReal hj) (nat_isReal hi) (th2 hj) hi1

/-- `NAT_1:sch Ind1` — induction starting at `M`. -/
theorem sch_Ind1 {M : TarskiSet.{u}} (hM : ORDINAL1.isNatural M) (P : TarskiSet.{u} → Prop)
    (h0 : P M)
    (hstep : ∀ i, ORDINAL1.isNatural i → M ≤ᵉ i → P i → P (i +ᶜ FUNCT_3.one)) :
    ∀ i, ORDINAL1.isNatural i → M ≤ᵉ i → P i := by
  have haux : ∀ k, ORDINAL1.isNatural k → P (M +ᶜ k) := by
    apply sch_NatInd (fun k => P (M +ᶜ k))
    · rw [add_zero (nat_isReal hM)]; exact h0
    · intro k hk ih
      rw [XCMPLX_1.th1 (rC (nat_isReal hM)) (rC (nat_isReal hk)) (rC one_isReal)]
      exact hstep (M +ᶜ k) (add_isNatural hM hk) (th11 hM hk) ih
  intro i hi hMi
  obtain ⟨k, hk, rfl⟩ := th10 hM hi hMi
  exact haux k hk

/-- `NAT_1:sch CompInd1` — strong induction starting at `a`. -/
theorem sch_CompInd1 {a : TarskiSet.{u}} (_ha : ORDINAL1.isNatural a) (P : TarskiSet.{u} → Prop)
    (h : ∀ k, ORDINAL1.isNatural k → a ≤ᵉ k →
      (∀ n, ORDINAL1.isNatural n → a ≤ᵉ n → n <ᵉ k → P n) → P k) :
    ∀ k, ORDINAL1.isNatural k → a ≤ᵉ k → P k := by
  have hall : ∀ k, ORDINAL1.isNatural k → a ≤ᵉ k → P k :=
    sch_CompInd (fun k => a ≤ᵉ k → P k) (fun k hk ih hak =>
      h k hk hak (fun n hn han hnk => ih n hn hnk han))
  exact hall

/-! ## `succ n = n + 1` helper and `Th25`–`Th37` -/

private theorem succ_eq_add_one {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ORDINAL1.succ n = n +ᶜ FUNCT_3.one := by
  have hnP : n ∈ ARYTM_2.REALplus := ARYTM_2.th2 n (nat_mem_omega hn)
  have h1P : (FUNCT_3.one : TarskiSet.{u}) ∈ ARYTM_2.REALplus := ARYTM_2.th20.{u, u}.2
  rw [XCMPLX_0.add_real (nat_isReal hn) one_isReal, ARYTM_0.add_pos_pos hnP h1P,
      ARYTM_2.lm47 (ARYTM_2.lm5 n (nat_mem_omega hn))
                   (ARYTM_2.lm5 FUNCT_3.one (nat_mem_omega one_isNatural)),
      ← ARYTM_2.lm45 (nat_mem_omega hn) (nat_mem_omega one_isNatural), NUMBERS.lm2,
      ORDINAL2.th28 (ORDINAL1.natural_isOrdinal hn) (ORDINAL1.natural_isOrdinal zero_isNatural),
      ORDINAL2.th27 (ORDINAL1.natural_isOrdinal hn)]

private theorem le_succ_cases {n k : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hk : ORDINAL1.isNatural k)
    (h : n ≤ᵉ ORDINAL1.succ k) : n ≤ᵉ k ∨ n = ORDINAL1.succ k := by
  rw [succ_eq_add_one hk] at h ⊢
  exact th8 hn hk h

private theorem num_isNatural_1 : ORDINAL1.isNatural (CARD_1.num1 : TarskiSet.{u}) := ORDINAL1.succ_isNatural zero_isNatural
private theorem num_isNatural_2 : ORDINAL1.isNatural (CARD_1.num2 : TarskiSet.{u}) := ORDINAL1.succ_isNatural num_isNatural_1
private theorem num_isNatural_3 : ORDINAL1.isNatural (CARD_1.num3 : TarskiSet.{u}) := ORDINAL1.succ_isNatural num_isNatural_2
private theorem num_isNatural_4 : ORDINAL1.isNatural (CARD_1.num4 : TarskiSet.{u}) := ORDINAL1.succ_isNatural num_isNatural_3
private theorem num_isNatural_5 : ORDINAL1.isNatural (CARD_1.num5 : TarskiSet.{u}) := ORDINAL1.succ_isNatural num_isNatural_4
private theorem num_isNatural_6 : ORDINAL1.isNatural (CARD_1.num6 : TarskiSet.{u}) := ORDINAL1.succ_isNatural num_isNatural_5
private theorem num_isNatural_7 : ORDINAL1.isNatural (CARD_1.num7 : TarskiSet.{u}) := ORDINAL1.succ_isNatural num_isNatural_6
private theorem num_isNatural_8 : ORDINAL1.isNatural (CARD_1.num8 : TarskiSet.{u}) := ORDINAL1.succ_isNatural num_isNatural_7
private theorem num_isNatural_9 : ORDINAL1.isNatural (CARD_1.num9 : TarskiSet.{u}) := ORDINAL1.succ_isNatural num_isNatural_8
private theorem num_isNatural_10 : ORDINAL1.isNatural (CARD_1.num10 : TarskiSet.{u}) := ORDINAL1.succ_isNatural num_isNatural_9
private theorem num_isNatural_11 : ORDINAL1.isNatural (num11 : TarskiSet.{u}) := ORDINAL1.succ_isNatural num_isNatural_10
private theorem num_isNatural_12 : ORDINAL1.isNatural (num12 : TarskiSet.{u}) := ORDINAL1.succ_isNatural num_isNatural_11
private theorem num_isNatural_13 : ORDINAL1.isNatural (num13 : TarskiSet.{u}) := ORDINAL1.succ_isNatural num_isNatural_12

/-- `NAT_1:25` — `n ≤ 1 → n = 0 ∨ n = 1`. -/
theorem th25 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h : n ≤ᵉ CARD_1.num1) : n = CARD_1.num0 ∨ n = CARD_1.num1 := by
  rcases le_succ_cases hn zero_isNatural h with h0 | h1
  · exact Or.inl (le_antisymm (nat_isReal hn) zero_isReal h0 (th2 hn))
  · exact Or.inr h1

/-- `NAT_1:26` — `n ≤ 2 → n = 0 ∨ n = 1 ∨ n = 2`. -/
theorem th26 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h : n ≤ᵉ CARD_1.num2) : n = CARD_1.num0 ∨ n = CARD_1.num1 ∨ n = CARD_1.num2 := by
  rcases le_succ_cases hn num_isNatural_1 h with h1 | h2
  · rcases th25 hn h1 with h0 | h1; exact Or.inl h0; exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)

/-- `NAT_1:27` — `n ≤ 3 → n = 0 ∨ … ∨ n = 3`. -/
theorem th27 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h : n ≤ᵉ CARD_1.num3) :
    n = CARD_1.num0 ∨ n = CARD_1.num1 ∨ n = CARD_1.num2 ∨ n = CARD_1.num3 := by
  rcases le_succ_cases hn num_isNatural_2 h with h1 | h2
  · rcases th26 hn h1 with a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
  · exact Or.inr (Or.inr (Or.inr h2))

/-- `NAT_1:28` — `n ≤ 4 → n = 0 ∨ … ∨ n = 4`. -/
theorem th28 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h : n ≤ᵉ CARD_1.num4) :
    n = CARD_1.num0 ∨ n = CARD_1.num1 ∨ n = CARD_1.num2 ∨ n = CARD_1.num3 ∨ n = CARD_1.num4 := by
  rcases le_succ_cases hn num_isNatural_3 h with h1 | h2
  · rcases th27 hn h1 with a | a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h2)))

/-- `NAT_1:29` — `n ≤ 5 → n = 0 ∨ … ∨ n = 5`. -/
theorem th29 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h : n ≤ᵉ CARD_1.num5) :
    n = CARD_1.num0 ∨ n = CARD_1.num1 ∨ n = CARD_1.num2 ∨ n = CARD_1.num3 ∨
    n = CARD_1.num4 ∨ n = CARD_1.num5 := by
  rcases le_succ_cases hn num_isNatural_4 h with h1 | h2
  · rcases th28 hn h1 with a | a | a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))

/-- `NAT_1:30` — `n ≤ 6 → n = 0 ∨ … ∨ n = 6`. -/
theorem th30 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h : n ≤ᵉ CARD_1.num6) :
    n = CARD_1.num0 ∨ n = CARD_1.num1 ∨ n = CARD_1.num2 ∨ n = CARD_1.num3 ∨
    n = CARD_1.num4 ∨ n = CARD_1.num5 ∨ n = CARD_1.num6 := by
  rcases le_succ_cases hn num_isNatural_5 h with h1 | h2
  · rcases th29 hn h1 with a | a | a | a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2)))))

/-- `NAT_1:31` — `n ≤ 7 → n = 0 ∨ … ∨ n = 7`. -/
theorem th31 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h : n ≤ᵉ CARD_1.num7) :
    n = CARD_1.num0 ∨ n = CARD_1.num1 ∨ n = CARD_1.num2 ∨ n = CARD_1.num3 ∨
    n = CARD_1.num4 ∨ n = CARD_1.num5 ∨ n = CARD_1.num6 ∨ n = CARD_1.num7 := by
  rcases le_succ_cases hn num_isNatural_6 h with h1 | h2
  · rcases th30 hn h1 with a | a | a | a | a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))))

/-- `NAT_1:32` — `n ≤ 8 → n = 0 ∨ … ∨ n = 8`. -/
theorem th32 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h : n ≤ᵉ CARD_1.num8) :
    n = CARD_1.num0 ∨ n = CARD_1.num1 ∨ n = CARD_1.num2 ∨ n = CARD_1.num3 ∨
    n = CARD_1.num4 ∨ n = CARD_1.num5 ∨ n = CARD_1.num6 ∨ n = CARD_1.num7 ∨
    n = CARD_1.num8 := by
  rcases le_succ_cases hn num_isNatural_7 h with h1 | h2
  · rcases th31 hn h1 with a | a | a | a | a | a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2)))))))

/-- `NAT_1:33` — `n ≤ 9 → n = 0 ∨ … ∨ n = 9`. -/
theorem th33 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h : n ≤ᵉ CARD_1.num9) :
    n = CARD_1.num0 ∨ n = CARD_1.num1 ∨ n = CARD_1.num2 ∨ n = CARD_1.num3 ∨
    n = CARD_1.num4 ∨ n = CARD_1.num5 ∨ n = CARD_1.num6 ∨ n = CARD_1.num7 ∨
    n = CARD_1.num8 ∨ n = CARD_1.num9 := by
  rcases le_succ_cases hn num_isNatural_8 h with h1 | h2
  · rcases th32 hn h1 with a | a | a | a | a | a | a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))))))

/-- `NAT_1:34` — `n ≤ 10 → n = 0 ∨ … ∨ n = 10`. -/
theorem th34 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h : n ≤ᵉ CARD_1.num10) :
    n = CARD_1.num0 ∨ n = CARD_1.num1 ∨ n = CARD_1.num2 ∨ n = CARD_1.num3 ∨
    n = CARD_1.num4 ∨ n = CARD_1.num5 ∨ n = CARD_1.num6 ∨ n = CARD_1.num7 ∨
    n = CARD_1.num8 ∨ n = CARD_1.num9 ∨ n = CARD_1.num10 := by
  rcases le_succ_cases hn num_isNatural_9 h with h1 | h2
  · rcases th33 hn h1 with a | a | a | a | a | a | a | a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2)))))))))

/-- `NAT_1:35` — `n ≤ 11 → n = 0 ∨ … ∨ n = 11`. -/
theorem th35 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h : n ≤ᵉ num11) :
    n = CARD_1.num0 ∨ n = CARD_1.num1 ∨ n = CARD_1.num2 ∨ n = CARD_1.num3 ∨
    n = CARD_1.num4 ∨ n = CARD_1.num5 ∨ n = CARD_1.num6 ∨ n = CARD_1.num7 ∨
    n = CARD_1.num8 ∨ n = CARD_1.num9 ∨ n = CARD_1.num10 ∨ n = num11 := by
  rcases le_succ_cases hn num_isNatural_10 h with h1 | h2
  · rcases th34 hn h1 with a | a | a | a | a | a | a | a | a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))))))))

/-- `NAT_1:36` — `n ≤ 12 → n = 0 ∨ … ∨ n = 12`. -/
theorem th36 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h : n ≤ᵉ num12) :
    n = CARD_1.num0 ∨ n = CARD_1.num1 ∨ n = CARD_1.num2 ∨ n = CARD_1.num3 ∨
    n = CARD_1.num4 ∨ n = CARD_1.num5 ∨ n = CARD_1.num6 ∨ n = CARD_1.num7 ∨
    n = CARD_1.num8 ∨ n = CARD_1.num9 ∨ n = CARD_1.num10 ∨ n = num11 ∨ n = num12 := by
  rcases le_succ_cases hn num_isNatural_11 h with h1 | h2
  · rcases th35 hn h1 with a | a | a | a | a | a | a | a | a | a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2)))))))))))

/-- `NAT_1:37` — `n ≤ 13 → n = 0 ∨ … ∨ n = 13`. -/
theorem th37 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h : n ≤ᵉ num13) :
    n = CARD_1.num0 ∨ n = CARD_1.num1 ∨ n = CARD_1.num2 ∨ n = CARD_1.num3 ∨
    n = CARD_1.num4 ∨ n = CARD_1.num5 ∨ n = CARD_1.num6 ∨ n = CARD_1.num7 ∨
    n = CARD_1.num8 ∨ n = CARD_1.num9 ∨ n = CARD_1.num10 ∨ n = num11 ∨ n = num12 ∨ n = num13 := by
  rcases le_succ_cases hn num_isNatural_12 h with h1 | h2
  · rcases th36 hn h1 with a | a | a | a | a | a | a | a | a | a | a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))))))))))

/-! ## `Th38`–`Th46`, `Def1` (`min*`), and recursion schemes -/

/-- `NAT_1:38` — `succ n = n + 1`. -/
theorem th38 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ORDINAL1.succ n = n +ᶜ FUNCT_3.one :=
  succ_eq_add_one hn

/-- `NAT_1:39` — `n ≤ m ↔ n ⊆ m`. -/
theorem th39 {n m : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) :
    n ≤ᵉ m ↔ n ⊆ m := by
  have h1 : ∀ n m, ORDINAL1.isNatural n → ORDINAL1.isNatural m → n ≤ᵉ m → n ⊆ m := by
    intro n m hn hm hnm
    obtain ⟨k, hk, rfl⟩ := th10 hn hm hnm
    refine sch_NatInd (fun k => n ⊆ (n +ᶜ k)) ?_ ?_ k hk
    · rw [add_zero (nat_isReal hn)]
    · intro k hk ih
      rw [XCMPLX_1.th1 (rC (nat_isReal hn)) (rC (nat_isReal hk)) (rC one_isReal),
          ← th38 (add_isNatural hn hk)]
      exact XBOOLE_1.th1 ih
        (fun x hx => (ORDINAL1.succ_def _ ▸ XBOOLE_0.def3 _ _ x).mpr (Or.inl hx))
  constructor
  · exact h1 n m hn hm
  · intro hsub
    rcases le_total (nat_isReal hn) (nat_isReal hm) with hle | hge
    · exact hle
    · have hmn : m ⊆ n := h1 m n hm hn hge
      have heq : n = m := TARSKI.th1 (fun x => ⟨hsub x, hmn x⟩)
      rw [heq]; exact le_refl (nat_isReal hm)

/-- `NAT_1:40` — `card n ≤ card m ↔ n ≤ m`. -/
theorem th40 {n m : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) :
    CARD_1.card n ≤ᵉ CARD_1.card m ↔ n ≤ᵉ m := by
  rw [CARD_1.card_of_cardinal (CARD_1.th37 hn), CARD_1.card_of_cardinal (CARD_1.th37 hm)]

/-- `NAT_1:41` — `card n ∈ card m ↔ n < m`. -/
theorem th41 {n m : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) :
    CARD_1.card n ∈ CARD_1.card m ↔ n <ᵉ m := by
  rw [CARD_1.th42 hn hm]
  constructor
  · intro hmem
    have hsub : n ⊆ m := (ORDINAL1.natural_isOrdinal hm).1 n hmem
    exact ⟨(th39 hn hm).mpr hsub, fun heq => ORDINAL1.th5 (heq ▸ hmem) (subset_refl m)⟩
  · intro hlt
    have hsub : n ⊆ m := (th39 hn hm).mp hlt.1
    rcases ORDINAL1.th14 (ORDINAL1.natural_isOrdinal hn) (ORDINAL1.natural_isOrdinal hm) with h | h | h
    · exact h
    · exact (hlt.2 h).elim
    · exact (ORDINAL1.th5 h hsub).elim

/-- `NAT_1:42` — `nextcard (card n) = card (n + 1)`. -/
theorem th42 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    CARD_1.nextcard (CARD_1.card n) = CARD_1.card (n +ᶜ FUNCT_3.one) := by
  rw [← th38 hn]; exact CARD_1.th44 hn

/-- `NAT_1:43` — `X` finite, `Y` finite, and `X ⊆ Y` implies `card X ≤ card Y`. -/
theorem th43 {X Y : TarskiSet.{u}}
    (hX : FINSET_1.isFinite X) (hY : FINSET_1.isFinite Y) (hsub : X ⊆ Y) :
    CARD_1.card X ≤ᵉ CARD_1.card Y := by
  have hcX : ORDINAL1.isNatural (CARD_1.card X) := (ORDINAL1.def12 _).mpr (CARD_1.card_finite_mem_omega hX)
  have hcY : ORDINAL1.isNatural (CARD_1.card Y) := (ORDINAL1.def12 _).mpr (CARD_1.card_finite_mem_omega hY)
  exact (th39 hcX hcY).mpr (CARD_1.th11 hsub)

/-- `NAT_1:44` — `k ∈ n ↔ k < n`. -/
theorem th44 {k n : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n) :
    k ∈ n ↔ k <ᵉ n := by
  rw [← CARD_1.th42 hk hn]; exact th41 hk hn

/-- `NAT_1:45` — `k ∈ n + 1 ↔ k ≤ n`. -/
theorem th45 {k n : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n) :
    k ∈ (n +ᶜ FUNCT_3.one) ↔ k ≤ᵉ n := by
  rw [th44 hk (add_isNatural hn one_isNatural)]; exact th13 hk hn

/-- `NAT_1:46` — `succ n = n + 1` (re-exported for `Element of NAT`). -/
theorem th46 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ORDINAL1.succ n = n +ᶜ FUNCT_3.one :=
  th38 hn

/-- `NAT_1` registration/redefinition: `min (m, n)` is natural. -/
theorem min_isNatural {m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    ORDINAL1.isNatural (XXREAL_0.min m n) := by
  unfold XXREAL_0.min; split <;> assumption

/-- `NAT_1` registration/redefinition: `max (m, n)` is natural. -/
theorem max_isNatural {m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    ORDINAL1.isNatural (XXREAL_0.max m n) := by
  unfold XXREAL_0.max; split <;> assumption

/-- `NAT_1:sch Indfrom1` — induction starting from `1`. -/
theorem sch_Indfrom1 (P : TarskiSet.{u} → Prop)
    (h1 : P FUNCT_3.one)
    (hstep : ∀ k, ORDINAL1.isNatural k → FUNCT_3.one ≤ᵉ k → P k → P (k +ᶜ FUNCT_3.one)) :
    ∀ k, ORDINAL1.isNatural k → FUNCT_3.one ≤ᵉ k → P k :=
  sch_Ind1 one_isNatural P h1 hstep

/-- `NAT_1:def 1` helper: existence of least element of a nonempty subset of `NAT`. -/
theorem minStar_exists {A : TarskiSet.{u}} (hA : A ⊆ ORDINAL1.omega) (hne : A ≠ ∅) :
    ∃ m : TarskiSet.{u}, ORDINAL1.isNatural m ∧ m ∈ A ∧
      ∀ k : TarskiSet.{u}, ORDINAL1.isNatural k → k ∈ A → m ≤ᵉ k := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hne
  exact sch_Min (fun k => k ∈ A) ⟨x, (ORDINAL1.def12 x).mpr (hA x hx), hx⟩

/-- `NAT_1:def 1` — `min* A`, the least element of a nonempty subset `A ⊆ NAT` (and `0` otherwise). -/
noncomputable def minStar (A : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : A ⊆ ORDINAL1.omega ∧ A ≠ ∅ then
    Classical.choose (minStar_exists h.1 h.2)
  else ∅

/-- `NAT_1:def 1` specification of `min* A`. -/
theorem def1 {A : TarskiSet.{u}} (hA : A ⊆ ORDINAL1.omega) (hne : A ≠ ∅) :
    ORDINAL1.isNatural (minStar A) ∧ minStar A ∈ A ∧
      ∀ k : TarskiSet.{u}, ORDINAL1.isNatural k → k ∈ A → minStar A ≤ᵉ k := by
  unfold minStar
  rw [dite_eq_left ⟨hA, hne⟩]
  exact Classical.choose_spec (minStar_exists hA hne)

/-- `NAT_1:def 1` uniqueness of `min* A`. -/
theorem def1_uniq {A m : TarskiSet.{u}} (hA : A ⊆ ORDINAL1.omega) (hne : A ≠ ∅)
    (hm : ORDINAL1.isNatural m) (hmA : m ∈ A)
    (hmin : ∀ k, ORDINAL1.isNatural k → k ∈ A → m ≤ᵉ k) :
    m = minStar A := by
  have ⟨hN, hmem, hle⟩ := def1 hA hne
  exact le_antisymm (nat_isReal hm) (nat_isReal hN) (hmin _ hN hmem) (hle m hm hmA)

/-! ## Recursion schemes on `NAT` (`LambdaRecEx`, `LambdaRecExD`, `RecUn`, `RecUnD`, `LambdaRecUn`, `LambdaRecUnD`, `MinIndex`) -/

/-- `NAT_1:sch LambdaRecEx` — existence of a function `f : NAT → _` defined by primitive recursion. -/
theorem sch_LambdaRecEx (A : TarskiSet.{u}) (RecFun : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}) :
    ∃ f : TarskiSet.{u}, FUNCT_1.isFunction f ∧ RELAT_1.dom f = ORDINAL1.omega ∧
      FUNCT_1.apply f (∅ : TarskiSet.{u}) = A ∧
      ∀ n : TarskiSet.{u}, ORDINAL1.isNatural n →
        FUNCT_1.apply f (n +ᶜ FUNCT_3.one) = RecFun n (FUNCT_1.apply f n) := by
  obtain ⟨L, hLTS, hdom, h0, hsucc, _⟩ :=
    ORDINAL2.sch_TSExist1 (A := ORDINAL1.omega) (B0 := A) ORDINAL1.def11.1 RecFun (fun _ _ => ∅)
  refine ⟨L, hLTS.1, hdom, h0 (nat_mem_omega zero_isNatural), ?_⟩
  intro n hn
  rw [← th38 hn]
  exact hsucc n (ORDINAL1.natural_isOrdinal hn) (nat_mem_omega (ORDINAL1.succ_isNatural hn))

/-- `NAT_1:sch LambdaRecExD` — existence of a `Function of NAT, D` defined by primitive recursion. -/
theorem sch_LambdaRecExD {D : TarskiSet.{u}} (hD : D ≠ ∅)
    {A : TarskiSet.{u}} (hA : A ∈ D)
    (RecFun : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hRec : ∀ n x, ORDINAL1.isNatural n → x ∈ D → RecFun n x ∈ D) :
    ∃ f : TarskiSet.{u}, FUNCT_2.isFunctionOf f ORDINAL1.omega D ∧
      FUNCT_1.apply f (∅ : TarskiSet.{u}) = A ∧
      ∀ n : TarskiSet.{u}, ORDINAL1.isNatural n →
        FUNCT_1.apply f (n +ᶜ FUNCT_3.one) = RecFun n (FUNCT_1.apply f n) := by
  obtain ⟨f, hf, hdom, h0, hstep⟩ := sch_LambdaRecEx A RecFun
  have hval : ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply f n ∈ D := by
    apply sch_NatInd (fun n => FUNCT_1.apply f n ∈ D)
    · rw [h0]; exact hA
    · intro n hn ih; rw [hstep n hn]; exact hRec n (FUNCT_1.apply f n) hn ih
  have hrng : RELAT_1.rng f ⊆ D := by
    intro y hy
    obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    rw [hdom] at hxdom
    exact hval x ((ORDINAL1.def12 x).mpr hxdom)
  have hrelOf : RELSET_1.isRelationOf f ORDINAL1.omega D :=
    RELSET_1.th4 hf.1 (hdom ▸ subset_refl ORDINAL1.omega) hrng
  have hfunOf : FUNCT_2.isFunctionOf f ORDINAL1.omega D :=
    ⟨⟨hf, hrelOf⟩, ⟨fun _ => hdom, fun h0 => (hD h0).elim⟩⟩
  exact ⟨f, hfunOf, h0, hstep⟩

/-- `NAT_1:sch RecUn` — uniqueness of a recursively specified function on `NAT`. -/
theorem sch_RecUn (A : TarskiSet.{u}) (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    {F G : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) (hG : FUNCT_1.isFunction G)
    (hdomF : RELAT_1.dom F = ORDINAL1.omega) (hF0 : FUNCT_1.apply F ∅ = A)
    (hFP : ∀ n, ORDINAL1.isNatural n → P n (FUNCT_1.apply F n) (FUNCT_1.apply F (n +ᶜ FUNCT_3.one)))
    (hdomG : RELAT_1.dom G = ORDINAL1.omega) (hG0 : FUNCT_1.apply G ∅ = A)
    (hGP : ∀ n, ORDINAL1.isNatural n → P n (FUNCT_1.apply G n) (FUNCT_1.apply G (n +ᶜ FUNCT_3.one)))
    (huniq : ∀ n x y1 y2, ORDINAL1.isNatural n → P n x y1 → P n x y2 → y1 = y2) :
    F = G := by
  have heq : ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply F n = FUNCT_1.apply G n := by
    apply sch_NatInd (fun n => FUNCT_1.apply F n = FUNCT_1.apply G n)
    · rw [hF0, hG0]
    · intro n hn ih
      exact huniq n (FUNCT_1.apply F n) _ _ hn (hFP n hn) (ih ▸ hGP n hn)
  exact FUNCT_1.th2 hF hG (hdomF.trans hdomG.symm)
    (fun x hx => heq x ((ORDINAL1.def12 x).mpr (hdomF ▸ hx)))

/-- `NAT_1:sch RecUnD` — uniqueness of a recursively specified `Function of NAT, D`. -/
theorem sch_RecUnD {D : TarskiSet.{u}} (hD : D ≠ ∅) {A : TarskiSet.{u}}
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    {F G : TarskiSet.{u}}
    (hF : FUNCT_2.isFunctionOf F ORDINAL1.omega D) (hG : FUNCT_2.isFunctionOf G ORDINAL1.omega D)
    (hF0 : FUNCT_1.apply F ∅ = A)
    (hFP : ∀ n, ORDINAL1.isNatural n → P n (FUNCT_1.apply F n) (FUNCT_1.apply F (n +ᶜ FUNCT_3.one)))
    (hG0 : FUNCT_1.apply G ∅ = A)
    (hGP : ∀ n, ORDINAL1.isNatural n → P n (FUNCT_1.apply G n) (FUNCT_1.apply G (n +ᶜ FUNCT_3.one)))
    (huniq : ∀ n x y1 y2, ORDINAL1.isNatural n → x ∈ D → y1 ∈ D → y2 ∈ D →
      P n x y1 → P n x y2 → y1 = y2) :
    F = G := by
  have hdomF : RELAT_1.dom F = ORDINAL1.omega := hF.2.1 hD
  have hdomG : RELAT_1.dom G = ORDINAL1.omega := hG.2.1 hD
  have hvalF : ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply F n ∈ D := fun n hn =>
    FUNCT_2.th5 hF hD (nat_mem_omega hn)
  have hvalG : ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply G n ∈ D := fun n hn =>
    FUNCT_2.th5 hG hD (nat_mem_omega hn)
  have heq : ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply F n = FUNCT_1.apply G n := by
    apply sch_NatInd (fun n => FUNCT_1.apply F n = FUNCT_1.apply G n)
    · rw [hF0, hG0]
    · intro n hn ih
      have hn1 := add_isNatural hn one_isNatural
      exact huniq n (FUNCT_1.apply F n) (FUNCT_1.apply F (n +ᶜ FUNCT_3.one))
        (FUNCT_1.apply G (n +ᶜ FUNCT_3.one)) hn (hvalF n hn) (hvalF _ hn1) (hvalG _ hn1)
        (hFP n hn) (ih ▸ hGP n hn)
  exact FUNCT_1.th2 hF.1.1 hG.1.1 (hdomF.trans hdomG.symm)
    (fun x hx => heq x ((ORDINAL1.def12 x).mpr (hdomF ▸ hx)))

/-- `NAT_1:sch LambdaRecUn` — uniqueness for `LambdaRecEx`. -/
theorem sch_LambdaRecUn (A : TarskiSet.{u}) (RecFun : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    {F G : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) (hG : FUNCT_1.isFunction G)
    (hdomF : RELAT_1.dom F = ORDINAL1.omega) (hF0 : FUNCT_1.apply F ∅ = A)
    (hFstep : ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply F (n +ᶜ FUNCT_3.one) = RecFun n (FUNCT_1.apply F n))
    (hdomG : RELAT_1.dom G = ORDINAL1.omega) (hG0 : FUNCT_1.apply G ∅ = A)
    (hGstep : ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply G (n +ᶜ FUNCT_3.one) = RecFun n (FUNCT_1.apply G n)) :
    F = G :=
  sch_RecUn A (fun n x y => y = RecFun n x) hF hG hdomF hF0 hFstep hdomG hG0 hGstep
    (fun _ _ _ _ _ h1 h2 => h1.trans h2.symm)

/-- `NAT_1:sch LambdaRecUnD` — uniqueness for `LambdaRecExD`. -/
theorem sch_LambdaRecUnD {D : TarskiSet.{u}} (hD : D ≠ ∅) {A : TarskiSet.{u}}
    (RecFun : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    {F G : TarskiSet.{u}}
    (hF : FUNCT_2.isFunctionOf F ORDINAL1.omega D) (hG : FUNCT_2.isFunctionOf G ORDINAL1.omega D)
    (hF0 : FUNCT_1.apply F ∅ = A)
    (hFstep : ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply F (n +ᶜ FUNCT_3.one) = RecFun n (FUNCT_1.apply F n))
    (hG0 : FUNCT_1.apply G ∅ = A)
    (hGstep : ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply G (n +ᶜ FUNCT_3.one) = RecFun n (FUNCT_1.apply G n)) :
    F = G :=
  sch_RecUnD hD (A := A) (fun n x y => y = RecFun n x) hF hG hF0 hFstep hG0 hGstep
    (fun _ _ _ _ _ _ _ _ h1 h2 => h1.trans h2.symm)

/-- `NAT_1:sch MinIndex` — least `k` where a descending function `F : Nat → Nat` hits `0`. -/
theorem sch_MinIndex (F : TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ k, ORDINAL1.isNatural k → ORDINAL1.isNatural (F k))
    (hstep : ∀ k, ORDINAL1.isNatural k → F (k +ᶜ FUNCT_3.one) <ᵉ F k ∨ F k = ∅) :
    ∃ k, ORDINAL1.isNatural k ∧ F k = ∅ ∧ ∀ n, ORDINAL1.isNatural n → F n = ∅ → k ≤ᵉ n := by
  have h0 : ∃ n, ORDINAL1.isNatural n ∧ F n = ∅ := by
    let P : TarskiSet.{u} → Prop := fun m => ∃ n, ORDINAL1.isNatural n ∧ m = F n
    have hP0 : P ∅ := sch_Regr P ⟨F ∅, hF ∅ zero_isNatural, ∅, zero_isNatural, rfl⟩ (by
      intro k hk hk0 ⟨n, hn, hkeq⟩
      rw [hkeq] at hk0 ⊢
      rcases hstep n hn with hlt | heq
      · exact ⟨F (n +ᶜ FUNCT_3.one), hF _ (add_isNatural hn one_isNatural), hlt,
          n +ᶜ FUNCT_3.one, add_isNatural hn one_isNatural, rfl⟩
      · exact (hk0 heq).elim)
    obtain ⟨n, hn, hFn⟩ := hP0
    exact ⟨n, hn, hFn.symm⟩
  exact sch_Min (fun n => F n = ∅) h0

/-- `NAT_1` redefinition: `f.n` is an `Element of D` for `f : Function of NAT, D` and `n : Nat`. -/
theorem apply_mem_codomain {D f n : TarskiSet.{u}} (hD : D ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f ORDINAL1.omega D) (hn : ORDINAL1.isNatural n) :
    FUNCT_1.apply f n ∈ D :=
  FUNCT_2.th5 hf hD (nat_mem_omega hn)

/-! ## Sequences (`Def2`), Shift (`Def3`, `Lm1`), `Th47`–`Th60`, and `MinPred` -/

/-- `NAT_1:def 2` — mode `sequence of X` is `Function of NAT, X`. -/
def isSequence (X s : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf s ORDINAL1.omega X

/-- `NAT_1:def 3` — sequence shift `s ^\ k`, sending `n ↦ s.(n + k)`. -/
noncomputable def shift (s k : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda ORDINAL1.omega (fun n => FUNCT_1.apply s (n +ᶜ k))

/-- `NAT_1:def 3` — `s ^\ k` is a `ManySortedSet of NAT`. -/
theorem shift_isManySortedSet (s k : TarskiSet.{u}) :
    PBOOLE.isManySortedSet ORDINAL1.omega (shift s k) :=
  PBOOLE.msLambda_isManySortedSet ORDINAL1.omega _

/-- `NAT_1:def 3` — `(s ^\ k).n = s.(n + k)`. -/
theorem def3 (s k : TarskiSet.{u}) {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FUNCT_1.apply (shift s k) n = FUNCT_1.apply s (n +ᶜ k) :=
  PBOOLE.msLambda_apply _ (nat_mem_omega hn)

/-- `NAT_1:def 3` uniqueness. -/
theorem def3_uniq {s s1 k : TarskiSet.{u}}
    (hs1 : PBOOLE.isManySortedSet ORDINAL1.omega s1)
    (h : ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply s1 n = FUNCT_1.apply s (n +ᶜ k)) :
    s1 = shift s k := by
  have hs2 := shift_isManySortedSet s k
  exact FUNCT_1.th2 hs1.1 hs2.1 (hs1.2.trans hs2.2.symm) (fun x hx => by
    have hxN := (ORDINAL1.def12 x).mpr (hs1.2 ▸ hx)
    rw [h x hxN, def3 s k hxN])

/-- `NAT_1:Lm1` — `rng (s ^\ k) ⊆ rng s`. -/
theorem lm1 {s k : TarskiSet.{u}}
    (hs : PBOOLE.isManySortedSet ORDINAL1.omega s) (hk : ORDINAL1.isNatural k) :
    RELAT_1.rng (shift s k) ⊆ RELAT_1.rng s := by
  intro y hy
  have hsh := shift_isManySortedSet s k
  obtain ⟨u, hudom, rfl⟩ := (FUNCT_1.def3 hsh.1.2).mp hy
  have huN := (ORDINAL1.def12 u).mpr (hsh.2 ▸ hudom)
  rw [def3 s k huN]
  exact FUNCT_1.th3 hs.1.2 (hs.2.symm ▸ add_mem_NAT huN hk)

/-- `NAT_1` registration: `s ^\ k` is `X`-valued when `s` is `X`-valued. -/
theorem shift_valued {X s k : TarskiSet.{u}}
    (hs : PBOOLE.isManySortedSet ORDINAL1.omega s) (hval : RELAT_1.rng s ⊆ X)
    (hk : ORDINAL1.isNatural k) :
    RELAT_1.rng (shift s k) ⊆ X :=
  XBOOLE_1.th1 (lm1 hs hk) hval

/-- `NAT_1` redefinition: `s ^\ k` is a `sequence of X` for `s : sequence of X`. -/
theorem shift_isSequence {X s k : TarskiSet.{u}} (hX : X ≠ ∅)
    (hs : isSequence X s) (hk : ORDINAL1.isNatural k) :
    isSequence X (shift s k) := by
  have hsMS : PBOOLE.isManySortedSet ORDINAL1.omega s := ⟨hs.1.1, hs.2.1 hX⟩
  have hsh := shift_isManySortedSet s k
  have hrng : RELAT_1.rng (shift s k) ⊆ X := shift_valued hsMS (FUNCT_2.functionOf_rng_sub hs) hk
  exact ⟨⟨hsh.1, RELSET_1.th4 hsh.1.1 (hsh.2 ▸ subset_refl ORDINAL1.omega) hrng⟩, ⟨fun _ => hsh.2, fun h0 => (hX h0).elim⟩⟩

/-- `NAT_1:47` — `s ^\ 0 = s`. -/
theorem th47 {X s : TarskiSet.{u}} (hX : X ≠ ∅) (hs : isSequence X s) :
    shift s ∅ = s := by
  have hsMS : PBOOLE.isManySortedSet ORDINAL1.omega s := ⟨hs.1.1, hs.2.1 hX⟩
  exact (def3_uniq hsMS (fun n hn => by rw [add_zero (nat_isReal hn)])).symm

/-- `NAT_1:48` — `(s ^\ k) ^\ m = s ^\ (k + m)`. -/
theorem th48 (s : TarskiSet.{u}) {k m : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hm : ORDINAL1.isNatural m) :
    shift (shift s k) m = shift s (k +ᶜ m) := by
  apply def3_uniq (shift_isManySortedSet (shift s k) m)
  intro n hn
  rw [def3 (shift s k) m hn, def3 s k (add_isNatural hn hm),
      ← XCMPLX_1.th1 (rC (nat_isReal hn)) (rC (nat_isReal hm)) (rC (nat_isReal hk)),
      XCMPLX_0.add_comm (rC (nat_isReal hm)) (rC (nat_isReal hk))]

/-- `NAT_1:49` — `(s ^\ k) ^\ m = (s ^\ m) ^\ k`. -/
theorem th49 (s : TarskiSet.{u}) {k m : TarskiSet.{u}}
    (hk : ORDINAL1.isNatural k) (hm : ORDINAL1.isNatural m) :
    shift (shift s k) m = shift (shift s m) k := by
  rw [th48 s hk hm, th48 s hm hk, XCMPLX_0.add_comm (rC (nat_isReal hk)) (rC (nat_isReal hm))]

/-- `NAT_1` registration: `s * N` (composition `RELAT_1.comp N s`) is a `sequence of X`. -/
theorem comp_seq_isSequence {X s N : TarskiSet.{u}} (hX : X ≠ ∅)
    (hs : isSequence X s) (hN : isSequence ORDINAL1.omega N) :
    isSequence X (RELAT_1.comp N s) := by
  have hNe : (ORDINAL1.omega : TarskiSet.{u}) ≠ ∅ := omega_ne_empty
  have hdomN : RELAT_1.dom N = ORDINAL1.omega := hN.2.1 hNe
  have hdoms : RELAT_1.dom s = ORDINAL1.omega := hs.2.1 hX
  have hfun : FUNCT_1.isFunction (RELAT_1.comp N s) := FUNCT_1.comp_isFunction hN.1.1 hs.1.1
  have hdom : RELAT_1.dom (RELAT_1.comp N s) = ORDINAL1.omega := by
    apply TARSKI.th1; intro x
    rw [FUNCT_1.th11 hN.1.1.2, hdomN, hdoms]
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, FUNCT_2.th5 hN hNe hx⟩⟩
  have hrng : RELAT_1.rng (RELAT_1.comp N s) ⊆ X :=
    XBOOLE_1.th1 (RELAT_1.th26 (P := N) (R := s)) (FUNCT_2.functionOf_rng_sub hs)
  exact ⟨⟨hfun, RELSET_1.th4 hfun.1 (hdom ▸ subset_refl ORDINAL1.omega) hrng⟩, ⟨fun _ => hdom, fun h0 => (hX h0).elim⟩⟩

/-- `NAT_1:50` — `(s * N) ^\ k = s * (N ^\ k)` (in Mizar notation `s * N = RELAT_1.comp N s`). -/
theorem th50 {X s N k : TarskiSet.{u}} (hX : X ≠ ∅)
    (hs : isSequence X s) (hN : isSequence ORDINAL1.omega N) (hk : ORDINAL1.isNatural k) :
    shift (RELAT_1.comp N s) k = RELAT_1.comp (shift N k) s := by
  have hNe : (ORDINAL1.omega : TarskiSet.{u}) ≠ ∅ := omega_ne_empty
  have hshN : isSequence ORDINAL1.omega (shift N k) := shift_isSequence hNe hN hk
  have hR : isSequence X (RELAT_1.comp (shift N k) s) := comp_seq_isSequence hX hs hshN
  have hRMS : PBOOLE.isManySortedSet ORDINAL1.omega (RELAT_1.comp (shift N k) s) :=
    ⟨hR.1.1, hR.2.1 hX⟩
  refine (def3_uniq hRMS (fun n hn => ?_)).symm
  have h1 : n ∈ RELAT_1.dom (RELAT_1.comp (shift N k) s) := hRMS.2.symm ▸ nat_mem_omega hn
  have h2 : (n +ᶜ k) ∈ RELAT_1.dom (RELAT_1.comp N s) :=
    ((comp_seq_isSequence hX hs hN).2.1 hX).symm ▸ add_mem_NAT hn hk
  rw [FUNCT_1.th12 hshN.1.1.2 hs.1.1.2 h1, def3 N k hn, FUNCT_1.th12 hN.1.1.2 hs.1.1.2 h2]

/-- `NAT_1:51` — `s.n ∈ rng s`. -/
theorem th51 {X s n : TarskiSet.{u}} (hX : X ≠ ∅)
    (hs : isSequence X s) (hn : ORDINAL1.isNatural n) :
    FUNCT_1.apply s n ∈ RELAT_1.rng s :=
  FUNCT_1.th3 hs.1.1.2 ((hs.2.1 hX).symm ▸ nat_mem_omega hn)

/-- `NAT_1:52` — `(∀ n : Nat, s.n ∈ Y) → rng s ⊆ Y`. -/
theorem th52 {X Y s : TarskiSet.{u}} (hX : X ≠ ∅)
    (hs : isSequence X s)
    (h : ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply s n ∈ Y) :
    RELAT_1.rng s ⊆ Y := by
  intro y hy
  obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 hs.1.1.2).mp hy
  rw [hs.2.1 hX] at hxdom
  exact h x ((ORDINAL1.def12 x).mpr hxdom)

/-- `NAT_1:53` — `n ≠ 0 → n = 1 ∨ 1 < n`. -/
theorem th53 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (h : n ≠ ∅) :
    n = FUNCT_3.one ∨ FUNCT_3.one <ᵉ n := by
  have h1 : FUNCT_3.one ≤ᵉ n := by
    rcases th6 hn with rfl | ⟨k, hk, rfl⟩
    · exact (h rfl).elim
    · exact XREAL_1.th31 (nat_isReal hk) one_isReal (th2 hk)
  by_cases heq : n = FUNCT_3.one
  · exact Or.inl heq
  · exact Or.inr ⟨h1, Ne.symm heq⟩

/-- `NAT_1:54` — `succ n = { l ∈ NAT | l ≤ n }`. -/
theorem th54 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ORDINAL1.succ n = AXIOMS.sep ORDINAL1.omega (fun l => l ≤ᵉ n) := by
  apply TARSKI.th1; intro l
  rw [AXIOMS.sep_iff, th38 hn]
  constructor
  · intro hl
    have hlN : ORDINAL1.isNatural l :=
      (ORDINAL1.def12 l).mpr (ORDINAL1.def11.1.1 _ (nat_mem_omega (add_isNatural hn one_isNatural)) l hl)
    exact ⟨nat_mem_omega hlN, (th45 hlN hn).mp hl⟩
  · intro ⟨hlom, hle⟩
    exact (th45 ((ORDINAL1.def12 l).mpr hlom) hn).mpr hle

/-- `NAT_1:sch MinPred` — least `k ∈ NAT` satisfying `P` when `F(k+1) < F(k) ∨ P k`. -/
theorem sch_MinPred (F : TarskiSet.{u} → TarskiSet.{u}) (P : TarskiSet.{u} → Prop)
    (hF : ∀ k, k ∈ ORDINAL1.omega → F k ∈ ORDINAL1.omega)
    (hstep : ∀ k, k ∈ ORDINAL1.omega → F (k +ᶜ FUNCT_3.one) <ᵉ F k ∨ P k) :
    ∃ k, k ∈ ORDINAL1.omega ∧ P k ∧ ∀ n, n ∈ ORDINAL1.omega → P n → k ≤ᵉ n := by
  have hex : ∃ k, ORDINAL1.isNatural k ∧ P k := by
    refine Classical.byContradiction fun hno => ?_
    have hdesc : ∀ k, ORDINAL1.isNatural k → F (k +ᶜ FUNCT_3.one) <ᵉ F k := by
      intro k hk
      rcases hstep k (nat_mem_omega hk) with hlt | hPk
      · exact hlt
      · exact (hno ⟨k, hk, hPk⟩).elim
    obtain ⟨m, hm, ⟨k, hk, rfl⟩, hmin⟩ :=
      sch_Min (fun m => ∃ k, ORDINAL1.isNatural k ∧ m = F k)
        ⟨F ∅, (ORDINAL1.def12 _).mpr (hF ∅ (nat_mem_omega zero_isNatural)), ∅, zero_isNatural, rfl⟩
    have hlt := hdesc k hk
    have hk1 := add_isNatural hk one_isNatural
    have hFk1 := (ORDINAL1.def12 _).mpr (hF _ (nat_mem_omega hk1))
    have hle := hmin (F (k +ᶜ FUNCT_3.one)) hFk1 ⟨k +ᶜ FUNCT_3.one, hk1, rfl⟩
    exact hlt.2 (le_antisymm (nat_isReal hFk1) (nat_isReal hm) hlt.1 hle)
  obtain ⟨k, hk, hPk, hkmin⟩ := sch_Min P hex
  exact ⟨k, nat_mem_omega hk, hPk, fun n hn hPn => hkmin n ((ORDINAL1.def12 n).mpr hn) hPn⟩

/-- `NAT_1` registration: `k --> x` is `T-Sequence-like` for ordinal `k`. -/
theorem const_isTSequence {k : TarskiSet.{u}} (hk : ORDINAL1.isOrdinal k) (x : TarskiSet.{u}) :
    ORDINAL1.isTSequence (FUNCOP_1.mapsTo k x) :=
  ⟨FUNCOP_1.mapsTo_isFunction k x, by rw [ORDINAL1.def7, (FUNCOP_1.th13 k x).1]; exact hk⟩

/-- `NAT_1:55` — `rng (s ^\ k) ⊆ rng s`. -/
theorem th55 {s k : TarskiSet.{u}}
    (hs : PBOOLE.isManySortedSet ORDINAL1.omega s) (hk : ORDINAL1.isNatural k) :
    RELAT_1.rng (shift s k) ⊆ RELAT_1.rng s :=
  lm1 hs hk

/-- `NAT_1:56` — `n ≤ m ∧ m ≤ n + 2 → m = n ∨ m = n + 1 ∨ m = n + 2`. -/
theorem th56 {n m : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (h1 : n ≤ᵉ m) (h2 : m ≤ᵉ (n +ᶜ CARD_1.num2)) :
    m = n ∨ m = n +ᶜ CARD_1.num1 ∨ m = n +ᶜ CARD_1.num2 := by
  have h2eq : (n +ᶜ CARD_1.num2) = (n +ᶜ CARD_1.num1) +ᶜ FUNCT_3.one := by
    have hnum2 : (CARD_1.num2 : TarskiSet.{u}) = CARD_1.num1 +ᶜ FUNCT_3.one := th38 num_isNatural_1
    rw [hnum2, XCMPLX_1.th1 (rC (nat_isReal hn)) (rC (nat_isReal num_isNatural_1)) (rC one_isReal)]
  rw [h2eq] at h2
  rcases th8 hm (add_isNatural hn num_isNatural_1) h2 with hle | heq
  · rw [num1_eq_one] at hle ⊢
    rcases th9 hn hm h1 hle with heq | heq
    · exact Or.inl heq.symm
    · exact Or.inr (Or.inl heq)
  · exact Or.inr (Or.inr (heq.trans h2eq.symm))

/-- `NAT_1:57` — `n ≤ m ∧ m ≤ n + 3 → m = n ∨ m = n + 1 ∨ m = n + 2 ∨ m = n + 3`. -/
theorem th57 {n m : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (h1 : n ≤ᵉ m) (h2 : m ≤ᵉ (n +ᶜ CARD_1.num3)) :
    m = n ∨ m = n +ᶜ CARD_1.num1 ∨ m = n +ᶜ CARD_1.num2 ∨ m = n +ᶜ CARD_1.num3 := by
  have h3eq : (n +ᶜ CARD_1.num3) = (n +ᶜ CARD_1.num2) +ᶜ FUNCT_3.one := by
    have hnum3 : (CARD_1.num3 : TarskiSet.{u}) = CARD_1.num2 +ᶜ FUNCT_3.one := th38 num_isNatural_2
    rw [hnum3, XCMPLX_1.th1 (rC (nat_isReal hn)) (rC (nat_isReal num_isNatural_2)) (rC one_isReal)]
  rw [h3eq] at h2
  rcases th8 hm (add_isNatural hn num_isNatural_2) h2 with hle | heq
  · rcases th56 hn hm h1 hle with a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
  · exact Or.inr (Or.inr (Or.inr (heq.trans h3eq.symm)))

/-- `NAT_1:58` — `n ≤ m ∧ m ≤ n + 4 → m = n ∨ m = n + 1 ∨ m = n + 2 ∨ m = n + 3 ∨ m = n + 4`. -/
theorem th58 {n m : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (h1 : n ≤ᵉ m) (h2 : m ≤ᵉ (n +ᶜ CARD_1.num4)) :
    m = n ∨ m = n +ᶜ CARD_1.num1 ∨ m = n +ᶜ CARD_1.num2 ∨ m = n +ᶜ CARD_1.num3 ∨ m = n +ᶜ CARD_1.num4 := by
  have h4eq : (n +ᶜ CARD_1.num4) = (n +ᶜ CARD_1.num3) +ᶜ FUNCT_3.one := by
    have hnum4 : (CARD_1.num4 : TarskiSet.{u}) = CARD_1.num3 +ᶜ FUNCT_3.one := th38 num_isNatural_3
    rw [hnum4, XCMPLX_1.th1 (rC (nat_isReal hn)) (rC (nat_isReal num_isNatural_3)) (rC one_isReal)]
  rw [h4eq] at h2
  rcases th8 hm (add_isNatural hn num_isNatural_3) h2 with hle | heq
  · rcases th57 hn hm h1 hle with a | a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (heq.trans h4eq.symm))))

/-- `NAT_1:59` — for finite `X`, `1 < card X → ∃ x1 x2, x1 ∈ X ∧ x2 ∈ X ∧ x1 ≠ x2`. -/
theorem th59 {X : TarskiSet.{u}} (_hX : FINSET_1.isFinite X)
    (h : FUNCT_3.one <ᵉ CARD_1.card X) :
    ∃ x1 x2 : TarskiSet.{u}, x1 ∈ X ∧ x2 ∈ X ∧ x1 ≠ x2 := by
  have hne : X ≠ ∅ := by
    intro h0; rw [h0, CARD_1.th27] at h
    exact (not_le_iff_lt one_isReal zero_isReal).mpr zero_lt_one h.1
  obtain ⟨x1, hx1⟩ := XBOOLE_0.th7 hne
  refine Classical.byContradiction fun hno => ?_
  have hXeq : X = TARSKI.singleton x1 := by
    apply TARSKI.th1; intro x
    rw [TARSKI.def1]
    constructor
    · intro hx
      refine Classical.byContradiction fun hne2 => hno ⟨x1, x, hx1, hx, Ne.symm hne2⟩
    · intro rfl; exact hx1
  rw [hXeq, CARD_1.th30, num1_eq_one] at h
  exact h.2 rfl

/-- `NAT_1:60` — `n ≤ 14 → n = 0 ∨ … ∨ n = 14`. -/
theorem th60 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h : n ≤ᵉ num14) :
    n = CARD_1.num0 ∨ n = CARD_1.num1 ∨ n = CARD_1.num2 ∨ n = CARD_1.num3 ∨
    n = CARD_1.num4 ∨ n = CARD_1.num5 ∨ n = CARD_1.num6 ∨ n = CARD_1.num7 ∨
    n = CARD_1.num8 ∨ n = CARD_1.num9 ∨ n = CARD_1.num10 ∨ n = num11 ∨ n = num12 ∨
    n = num13 ∨ n = num14 := by
  rcases le_succ_cases hn num_isNatural_13 h with h1 | h2
  · rcases th37 hn h1 with a | a | a | a | a | a | a | a | a | a | a | a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2)))))))))))))

end NAT_1
