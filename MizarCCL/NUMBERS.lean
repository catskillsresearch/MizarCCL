/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/numbers.miz`.
Authors: Grzegorz Bancerek (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ENUMSET1
public import MizarCCL.XTUPLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.ORDINAL1
public import MizarCCL.FUNCT_2
public import MizarCCL.DOMAIN_1
public import MizarCCL.FUNCT_4
public import MizarCCL.ORDINAL2
public import MizarCCL.ORDINAL3
public import MizarCCL.FINSET_1
public import MizarCCL.CARD_1
public import MizarCCL.ARYTM_3
public import MizarCCL.ARYTM_2

/-!
# Subsets of Complex Numbers

1–1 Lean rendering of Mizar article `NUMBERS`
(`vendor/mml/numbers.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 46 in `mizarccl_translation_order.yaml`).

Covers:
- Number sets `REAL` (`def1`), `COMPLEX` (`def2`), `RAT` (`def3`),
  `INT` (`def4`), and `ExtREAL` (`def5`), with `NAT = ORDINAL1.omega`;
- All 33 theorem slots (`th1`–`th33`; no canceled slots), including
  the irrationality of `√2` (`th2`), lemmas `lm1`–`lm15`,
  redefinitions, and non-emptiness / infinitude registrations.
-/

@[expose] public section

universe u

open TarskiSet TARSKI

attribute [local instance] Classical.propDecidable

namespace NUMBERS

local infixl:65 " +ᵒ " => ORDINAL2.ordinalAdd
local infixl:70 " *ᵒ " => ORDINAL2.ordinalMul
local infixl:65 " +ʳ " => ARYTM_3.add
local infixl:70 " *ʳ " => ARYTM_3.mul
local infix:50 " ≤ʳ " => ARYTM_3.le
local infix:50 " <ʳ " => ARYTM_3.lt

/-- `NAT` is `ORDINAL1.omega`. -/
noncomputable abbrev NAT : TarskiSet.{u} := ORDINAL1.omega

/-- `0 = ∅`, `1 = FUNCT_3.one`, `2 = succ 1`. -/
noncomputable def two : TarskiSet.{u} := ORDINAL1.succ FUNCT_3.one

private theorem zero_ne_one : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := by
  intro h
  have h1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
    rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
  rw [← h] at h1
  exact (XBOOLE_0.empty_iff _).mp h1

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := ARYTM_3.lm2

private theorem two_isNatural : ORDINAL1.isNatural (two : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural one_isNatural

private theorem two_ne_zero : (two : TarskiSet.{u}) ≠ ∅ := by
  intro h
  have h1 : (FUNCT_3.one : TarskiSet.{u}) ∈ two := ORDINAL1.th6 FUNCT_3.one
  rw [h] at h1
  exact (XBOOLE_0.empty_iff _).mp h1

private theorem two_ne_one : (two : TarskiSet.{u}) ≠ FUNCT_3.one := by
  intro h
  have h1 : (FUNCT_3.one : TarskiSet.{u}) ∈ two := ORDINAL1.th6 FUNCT_3.one
  rw [h] at h1
  exact ORDINAL1.th5 h1 (TARSKI.subset_refl _)

/-- `NUMBERS:Lm1`. -/
theorem lm1 : (ORDINAL1.omega : TarskiSet.{u}) ⊆ ARYTM_3.RATplus := ARYTM_3.lm5

/-- `NUMBERS:Lm2`. -/
theorem lm2 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ := ORDINAL3.lm1

/-- `NUMBERS:def 1` (`REAL`). -/
noncomputable def REAL : TarskiSet.{u} :=
  (ARYTM_2.REALplus ∪ ZFMISC_1.product (TARSKI.singleton ∅) ARYTM_2.REALplus) \
    TARSKI.singleton (TARSKI.pair ∅ ∅)

theorem def1 :
    (REAL : TarskiSet.{u}) =
      (ARYTM_2.REALplus ∪ ZFMISC_1.product (TARSKI.singleton ∅) ARYTM_2.REALplus) \
        TARSKI.singleton (TARSKI.pair ∅ ∅) := rfl

/-- `NUMBERS:Lm3`. -/
theorem lm3 : (ARYTM_2.REALplus : TarskiSet.{u}) ⊆ REAL := by
  intro x hx
  unfold REAL
  rw [XBOOLE_0.def5, XBOOLE_0.def3, TARSKI.def1]
  refine ⟨Or.inl hx, ?_⟩
  intro hEq
  exact ARYTM_2.th3 ⟨∅, hEq ▸ hx⟩

/-- Registration: `REAL` is non empty. -/
theorem REAL_nonempty : ¬ XBOOLE_0.isEmpty (REAL : TarskiSet.{u}) :=
  fun h => ARYTM_2.REALplus_nonempty fun ⟨x, hx⟩ => h ⟨x, lm3 x hx⟩

/-- `NUMBERS:def 2` (`COMPLEX`). -/
noncomputable def COMPLEX : TarskiSet.{u} :=
  (FUNCT_2.Funcs (TARSKI.upair ∅ FUNCT_3.one) REAL \
    Classical.choose (XBOOLE_0.sch_separation (FUNCT_2.Funcs (TARSKI.upair ∅ FUNCT_3.one) REAL)
      (fun x => FUNCT_1.apply x FUNCT_3.one = ∅))) ∪ REAL

theorem def2 (z : TarskiSet.{u}) :
    z ∈ (COMPLEX : TarskiSet.{u}) ↔
      (z ∈ FUNCT_2.Funcs (TARSKI.upair ∅ FUNCT_3.one) REAL ∧ FUNCT_1.apply z FUNCT_3.one ≠ ∅) ∨
      z ∈ REAL := by
  unfold COMPLEX
  rw [XBOOLE_0.def3, XBOOLE_0.def5]
  have hspec := Classical.choose_spec
    (XBOOLE_0.sch_separation (FUNCT_2.Funcs (TARSKI.upair ∅ FUNCT_3.one) REAL)
      (fun x => FUNCT_1.apply x FUNCT_3.one = ∅)) z
  rw [hspec]
  constructor
  · rintro (⟨hF, hnot⟩ | hR)
    · exact Or.inl ⟨hF, fun h0 => hnot ⟨hF, h0⟩⟩
    · exact Or.inr hR
  · rintro (⟨hF, hne⟩ | hR)
    · exact Or.inl ⟨hF, fun hc => hne hc.2⟩
    · exact Or.inr hR

/-- `NUMBERS:def 3` (`RAT`). -/
noncomputable def RAT : TarskiSet.{u} :=
  (ARYTM_3.RATplus ∪ ZFMISC_1.product (TARSKI.singleton ∅) ARYTM_3.RATplus) \
    TARSKI.singleton (TARSKI.pair ∅ ∅)

theorem def3 :
    (RAT : TarskiSet.{u}) =
      (ARYTM_3.RATplus ∪ ZFMISC_1.product (TARSKI.singleton ∅) ARYTM_3.RATplus) \
        TARSKI.singleton (TARSKI.pair ∅ ∅) := rfl

/-- `NUMBERS:def 4` (`INT`). -/
noncomputable def INT : TarskiSet.{u} :=
  (NAT ∪ ZFMISC_1.product (TARSKI.singleton ∅) NAT) \
    TARSKI.singleton (TARSKI.pair ∅ ∅)

theorem def4 :
    (INT : TarskiSet.{u}) =
      (NAT ∪ ZFMISC_1.product (TARSKI.singleton ∅) NAT) \
        TARSKI.singleton (TARSKI.pair ∅ ∅) := rfl

/-- Redefinition: `NAT ⊆ REAL`. -/
theorem NAT_sub_REAL : (NAT : TarskiSet.{u}) ⊆ REAL :=
  XBOOLE_1.th1 ARYTM_2.th2 lm3

/-- `NUMBERS:Lm4`. -/
theorem lm4 : (ARYTM_3.RATplus : TarskiSet.{u}) ⊆ RAT := by
  intro x hx
  unfold RAT
  rw [XBOOLE_0.def5, XBOOLE_0.def3, TARSKI.def1]
  refine ⟨Or.inl hx, ?_⟩
  intro hEq
  exact ARYTM_3.th61 ⟨∅, hEq ▸ hx⟩

/-- `NUMBERS:Lm5`. -/
theorem lm5 : (NAT : TarskiSet.{u}) ⊆ INT := by
  intro x hx
  unfold INT
  rw [XBOOLE_0.def5, XBOOLE_0.def3, TARSKI.def1]
  refine ⟨Or.inl hx, ?_⟩
  intro hEq
  exact ARYTM_3.th32 ⟨∅, ∅, hEq ▸ hx⟩

/-- Registrations: `COMPLEX`, `RAT`, `INT` are non empty. -/
theorem COMPLEX_nonempty : ¬ XBOOLE_0.isEmpty (COMPLEX : TarskiSet.{u}) :=
  fun h => REAL_nonempty fun ⟨x, hx⟩ => h ⟨x, (def2 x).mpr (Or.inr hx)⟩

theorem RAT_nonempty : ¬ XBOOLE_0.isEmpty (RAT : TarskiSet.{u}) :=
  fun h => ARYTM_3.RATplus_nonempty fun ⟨x, hx⟩ => h ⟨x, lm4 x hx⟩

theorem INT_nonempty : ¬ XBOOLE_0.isEmpty (INT : TarskiSet.{u}) :=
  fun h => h ⟨∅, lm5 ∅ ARYTM_3.lm1⟩

/-- Redefinition: `0 ∈ NAT`. -/
theorem zero_mem_NAT : (∅ : TarskiSet.{u}) ∈ NAT := ARYTM_3.lm1

/-- `NUMBERS:Lm6`. -/
theorem lm6 {x y z : TarskiSet.{u}} (h : TARSKI.pair x y = TARSKI.singleton z) :
    z = TARSKI.singleton x ∧ x = y := by
  have h1 : TARSKI.singleton x ∈ TARSKI.singleton z := h ▸ (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  have hz : TARSKI.singleton x = z := (TARSKI.def1 _ _).mp h1
  have h2 : TARSKI.upair x y ∈ TARSKI.singleton z := h ▸ (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  have hup : TARSKI.upair x y = TARSKI.singleton x := ((TARSKI.def1 _ _).mp h2).trans hz.symm
  have hy : y ∈ TARSKI.singleton x := hup ▸ (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  exact ⟨hz.symm, ((TARSKI.def1 _ _).mp hy).symm⟩

/-- `NUMBERS:Lm7`. -/
theorem lm7 {a b : TarskiSet.{u}} (_ha : a ∈ REAL) (_hb : b ∈ REAL) :
    FUNCT_4.pairMapsTo ∅ FUNCT_3.one a b ∉ REAL := by
  intro hmem
  have hf : FUNCT_4.pairMapsTo ∅ FUNCT_3.one a b =
      TARSKI.upair (TARSKI.pair ∅ a) (TARSKI.pair FUNCT_3.one b) :=
    FUNCT_4.th67 zero_ne_one
  rw [hf] at hmem
  obtain ⟨hU, _⟩ := (XBOOLE_0.def5 _ _ _).mp hmem
  rcases (XBOOLE_0.def3 _ _ _).mp hU with hRp | hProd
  · -- f ∈ REAL+ ⊆ RAT+ ∪ IR
    rcases (XBOOLE_0.def3 _ _ _).mp (ARYTM_2.lm3 _ hRp) with hRat | hIR
    · rcases ARYTM_3.th29 hRat with hw | ⟨i, j, hi, _, hEq, _, _, _⟩
      · -- f ∈ omega, so [0, a] ∈ f is an ordinal, contradicting ARYTM_3.th30
        have hpa : TARSKI.pair ∅ a ∈ TARSKI.upair (TARSKI.pair ∅ a) (TARSKI.pair FUNCT_3.one b) :=
          (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
        exact ARYTM_3.th30 ⟨∅, a, ORDINAL1.th13 (ORDINAL1.natural_isOrdinal hw) hpa⟩
      · -- f = [i, j] = {{i, j}, {i}}, so {i} ∈ {[0, a], [1, b]}
        have hsi : TARSKI.singleton i ∈ TARSKI.upair (TARSKI.pair ∅ a) (TARSKI.pair FUNCT_3.one b) :=
          hEq ▸ (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
        rcases (TARSKI.def2 _ _ _).mp hsi with h1 | h2
        · obtain ⟨hi0, ha0⟩ := lm6 h1.symm
          -- i = {0} = 1, a = 0, so [0, a] = {1} = {i}; hence {i, j} = [1, b]
          have hi1 : i = FUNCT_3.one := by rw [hi0, ← ORDINAL3.th15]
          have hpair : TARSKI.upair i j ∈ TARSKI.upair (TARSKI.pair ∅ a) (TARSKI.pair FUNCT_3.one b) :=
            hEq ▸ (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
          rcases (TARSKI.def2 _ _ _).mp hpair with hp1 | hp2
          · -- {i, j} = [0, 0] = {{0}} = {1} = {i}, so i = j = 1, wait: j ≠ 1!
            -- Even simpler: [1, b] ∈ {{i, j}, {i}} = { {1} }, so [1, b] = {1}, impossible!
            have h1b : TARSKI.pair FUNCT_3.one b ∈ TARSKI.pair i j :=
              hEq ▸ (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
            rcases (TARSKI.def2 _ _ _).mp h1b with h1b' | h1b'
            · rw [hp1] at h1b'
              have := (XTUPLE_0.th1 h1b').1
              exact zero_ne_one this.symm
            · obtain ⟨hi1', _⟩ := lm6 h1b'
              have h0i : (∅ : TarskiSet.{u}) ∈ i := by
                rw [hi1, ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
              rw [hi1'] at h0i
              exact zero_ne_one ((TARSKI.def1 _ _).mp h0i)
          · -- {i, j} = [1, b] = {{1, b}, {1}}, so 1 = i ∈ {{1, b}, {1}},
            -- hence 1 = {1, b} or 1 = {1}, both contradicting 1 = {0}!
            have hiIn : i ∈ TARSKI.pair FUNCT_3.one b := hp2 ▸ (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
            rw [hi1] at hiIn
            rcases (TARSKI.def2 _ _ _).mp hiIn with h1' | h1'
            · have hmem1 : (FUNCT_3.one : TarskiSet.{u}) ∈ TARSKI.upair FUNCT_3.one b :=
                (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
              rw [← h1'] at hmem1
              exact ORDINAL1.th5 hmem1 (TARSKI.subset_refl _)
            · have hmem1 : (FUNCT_3.one : TarskiSet.{u}) ∈ TARSKI.singleton FUNCT_3.one :=
                (TARSKI.def1 _ _).mpr rfl
              rw [← h1'] at hmem1
              exact ORDINAL1.th5 hmem1 (TARSKI.subset_refl _)
        · obtain ⟨hi1, _⟩ := lm6 h2.symm
          -- i = {1} ∈ omega, so 0 ∈ 1 ∈ i implies 0 ∈ i = {1}, so 0 = 1!
          have h1i : (FUNCT_3.one : TarskiSet.{u}) ∈ i := hi1 ▸ (TARSKI.def1 _ _).mpr rfl
          have h01 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
            rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
          have h0i : (∅ : TarskiSet.{u}) ∈ i :=
            ORDINAL1.th10 (ORDINAL1.natural_isOrdinal hi).1 h01 h1i
          rw [hi1] at h0i
          exact zero_ne_one ((TARSKI.def1 _ _).mp h0i)
    · -- f ∈ IR, so f ⊆ RAT+, hence [0, a] ∈ RAT+, contradicting ARYTM_3.th61
      have hpa : TARSKI.pair ∅ a ∈ ARYTM_3.RATplus :=
        (ARYTM_2.mem_IR.mp hIR).1 _ ((TARSKI.def2 _ _ _).mpr (Or.inl rfl))
      exact ARYTM_3.th61 ⟨a, hpa⟩
  · -- f ∈ {0} × REAL+, so f = [0, y] = {{0, y}, {0}}
    obtain ⟨u, y, hu, _, hEq⟩ := (ZFMISC_1.def2 _ _ _).mp hProd
    have hu0 : u = ∅ := (TARSKI.def1 _ _).mp hu
    subst hu0
    have hs0 : TARSKI.singleton (∅ : TarskiSet.{u}) ∈
        TARSKI.upair (TARSKI.pair ∅ a) (TARSKI.pair FUNCT_3.one b) :=
      hEq ▸ (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
    rcases (TARSKI.def2 _ _ _).mp hs0 with h1 | h2
    · obtain ⟨h0, _⟩ := lm6 h1.symm
      have hmem0 : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton ∅ := (TARSKI.def1 _ _).mpr rfl
      rw [← h0] at hmem0
      exact (XBOOLE_0.empty_iff _).mp hmem0
    · obtain ⟨h0, _⟩ := lm6 h2.symm
      have : (FUNCT_3.one : TarskiSet.{u}) ∈ (∅ : TarskiSet.{u}) := by
        rw [h0]; exact (TARSKI.def1 _ _).mpr rfl
      exact (XBOOLE_0.empty_iff _).mp this

/-- `NUMBERS:1` (`Th1`). -/
theorem th1 : (REAL : TarskiSet.{u}) ⊂ COMPLEX := by
  refine ⟨fun x hx => (def2 x).mpr (Or.inr hx), ?_⟩
  intro hEq
  have h0R : (∅ : TarskiSet.{u}) ∈ REAL := lm3 ∅ ARYTM_2.th20.{u, u}.1
  have h1R : (FUNCT_3.one : TarskiSet.{u}) ∈ REAL := lm3 FUNCT_3.one ARYTM_2.th20.{u, u}.2
  let f := FUNCT_4.pairMapsTo (∅ : TarskiSet.{u}) FUNCT_3.one ∅ FUNCT_3.one
  have hfFun : FUNCT_1.isFunction f := FUNCT_4.pairMapsTo_isFunction _ _ _ _
  have hfDom : RELAT_1.dom f = TARSKI.upair ∅ FUNCT_3.one := (FUNCT_4.th62 _ _ _ _).1
  have hfRng : RELAT_1.rng f ⊆ REAL := by
    intro y hy
    have hyU := (FUNCT_4.th62 (∅ : TarskiSet.{u}) FUNCT_3.one ∅ FUNCT_3.one).2 y hy
    rcases (TARSKI.def2 _ _ _).mp hyU with rfl | rfl
    · exact h0R
    · exact h1R
  have hfF : f ∈ FUNCT_2.Funcs (TARSKI.upair ∅ FUNCT_3.one) REAL :=
    (FUNCT_2.def2 _ _ _).mpr ⟨f, hfFun, rfl, hfDom, hfRng⟩
  have hf1 : FUNCT_1.apply f FUNCT_3.one = FUNCT_3.one := (FUNCT_4.th63 _ _ _ _).2
  have hfC : f ∈ COMPLEX := (def2 f).mpr (Or.inl ⟨hfF, by rw [hf1]; exact zero_ne_one.symm⟩)
  rw [← hEq] at hfC
  exact lm7 h0R h1R hfC

/-- `NUMBERS:Lm8`. -/
theorem lm8 : (RAT : TarskiSet.{u}) ⊆ REAL := by
  intro x hx
  obtain ⟨hU, hne⟩ := (XBOOLE_0.def5 _ _ _).mp hx
  rw [def1, XBOOLE_0.def5]
  refine ⟨?_, hne⟩
  rw [XBOOLE_0.def3]
  rcases (XBOOLE_0.def3 _ _ _).mp hU with hR | hP
  · exact Or.inl (ARYTM_2.th1 x hR)
  · right
    obtain ⟨u, v, hu, hv, hEq⟩ := (ZFMISC_1.def2 _ _ _).mp hP
    exact (ZFMISC_1.def2 _ _ _).mpr ⟨u, v, hu, ARYTM_2.th1 v hv, hEq⟩

/-- `NUMBERS:Lm9`. -/
theorem lm9 {i j : TarskiSet.{u}}
    (hi : i ∈ ARYTM_3.RATplus) (hj : j ∈ ARYTM_3.RATplus)
    (hiOrd : ORDINAL1.isOrdinal i) (hjOrd : ORDINAL1.isOrdinal j)
    (h : i ∈ j) : i <ʳ j := by
  obtain ⟨c, hcOrd, hcEq, hcNe⟩ := ORDINAL3.th28 hiOrd hjOrd h
  have hcNat : ORDINAL1.isNatural c :=
    (ORDINAL3.th74 hiOrd hcOrd (hcEq ▸ ARYTM_3.th31 hjOrd hj)).2
  have hcR : c ∈ ARYTM_3.RATplus := ARYTM_3.lm5 c hcNat
  rw [ARYTM_3.th68 hi hj]
  refine ⟨⟨c, hcR, by rw [ARYTM_3.th58 hi hcR hiOrd hcOrd]; exact hcEq⟩, ?_⟩
  intro hEq; subst hEq
  exact ORDINAL1.th5 h (TARSKI.subset_refl _)

/-- `NUMBERS:Lm10`. -/
theorem lm10 {i j : TarskiSet.{u}}
    (hi : i ∈ ARYTM_3.RATplus) (hj : j ∈ ARYTM_3.RATplus)
    (hiOrd : ORDINAL1.isOrdinal i) (hjOrd : ORDINAL1.isOrdinal j)
    (h : i ⊆ j) : i ≤ʳ j := by
  obtain ⟨c, hcOrd, hcEq⟩ := ORDINAL3.th27 hiOrd hjOrd h
  have hcNat : ORDINAL1.isNatural c :=
    (ORDINAL3.th74 hiOrd hcOrd (hcEq ▸ ARYTM_3.th31 hjOrd hj)).2
  exact ⟨c, ARYTM_3.lm5 c hcNat, by rw [ARYTM_3.th58 hi (ARYTM_3.lm5 c hcNat) hiOrd hcOrd]; exact hcEq⟩

/-- `NUMBERS:Lm11`. -/
theorem lm11 : (two : TarskiSet.{u}) = TARSKI.upair ∅ FUNCT_3.one := by
  unfold two
  rw [ORDINAL1.succ_def, ORDINAL3.th15]
  apply TARSKI.th1; intro x
  rw [XBOOLE_0.def3, TARSKI.def1, TARSKI.def1, TARSKI.def2]

/-- `NUMBERS:Lm12`: if `i * i = 2 * k` for natural `i, k`, then `2 ∣ i`. -/
theorem lm12 {i k : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hk : ORDINAL1.isNatural k)
    (h : i *ᵒ i = two *ᵒ k) : ∃ m, ORDINAL1.isNatural m ∧ i = two *ᵒ m := by
  have hiOrd := ORDINAL1.natural_isOrdinal hi
  have h2Ord := ORDINAL1.natural_isOrdinal two_isNatural
  have hq := ARYTM_3.div_natural hi two_isNatural
  have hr := ARYTM_3.mod_natural hi two_isNatural
  have hdecomp : i = ORDINAL3.ordinalDiv i two *ᵒ two +ᵒ ORDINAL3.ordinalMod i two :=
    ORDINAL3.th65 hiOrd h2Ord
  have hrLt : ORDINAL3.ordinalMod i two ∈ TARSKI.upair ∅ FUNCT_3.one :=
    lm11 ▸ ARYTM_3.th6 two_isNatural hi (ORDINAL3.th8 h2Ord two_ne_zero)
  rcases (TARSKI.def2 _ _ _).mp hrLt with hr0 | hr1
  · rw [hr0, ORDINAL2.th27 (ORDINAL1.natural_isOrdinal (ORDINAL3.mul_natural hq two_isNatural)),
        ORDINAL3.mul_comm_natural hq two_isNatural] at hdecomp
    exact ⟨ORDINAL3.ordinalDiv i two, hq, hdecomp⟩
  · -- i = 2*q + 1, so 2 divides i*i = 2*k and 2 divides (2*q)*i + 2*q, hence 2 divides 1!
    exfalso
    let q := ORDINAL3.ordinalDiv i two
    have hiEq : i = two *ᵒ q +ᵒ FUNCT_3.one := by
      rw [hr1, ORDINAL3.mul_comm_natural hq two_isNatural] at hdecomp
      exact hdecomp
    have h2q := ORDINAL3.mul_natural two_isNatural hq
    have hsq : i *ᵒ i = two *ᵒ (q *ᵒ i +ᵒ q) +ᵒ FUNCT_3.one := by
      calc i *ᵒ i = (two *ᵒ q +ᵒ FUNCT_3.one) *ᵒ i := by rw [← hiEq]
        _ = (two *ᵒ q) *ᵒ i +ᵒ FUNCT_3.one *ᵒ i :=
            ORDINAL3.th46 (ORDINAL1.natural_isOrdinal h2q) (ORDINAL1.natural_isOrdinal one_isNatural) hiOrd
        _ = two *ᵒ (q *ᵒ i) +ᵒ (two *ᵒ q +ᵒ FUNCT_3.one) := by
            rw [ORDINAL3.th50 h2Ord (ORDINAL1.natural_isOrdinal hq) hiOrd,
                (ORDINAL2.th39 hiOrd).1, ← hiEq]
        _ = (two *ᵒ (q *ᵒ i) +ᵒ two *ᵒ q) +ᵒ FUNCT_3.one :=
            (ORDINAL3.th30 (ORDINAL1.natural_isOrdinal (ORDINAL3.mul_natural two_isNatural (ORDINAL3.mul_natural hq hi)))
                           (ORDINAL1.natural_isOrdinal h2q) (ORDINAL1.natural_isOrdinal one_isNatural)).symm
        _ = two *ᵒ (q *ᵒ i +ᵒ q) +ᵒ FUNCT_3.one := by
            rw [ORDINAL3.mul_comm_natural two_isNatural (ORDINAL2.add_natural (ORDINAL3.mul_natural hq hi) hq),
                ORDINAL3.th46 (ORDINAL1.natural_isOrdinal (ORDINAL3.mul_natural hq hi))
                              (ORDINAL1.natural_isOrdinal hq) h2Ord,
                ORDINAL3.mul_comm_natural (ORDINAL3.mul_natural hq hi) two_isNatural,
                ORDINAL3.mul_comm_natural hq two_isNatural]
    have hdivProd : ARYTM_3.divides two (two *ᵒ (q *ᵒ i +ᵒ q)) :=
      ⟨q *ᵒ i +ᵒ q, ORDINAL1.natural_isOrdinal (ORDINAL2.add_natural (ORDINAL3.mul_natural hq hi) hq), rfl⟩
    have hdivSq : ARYTM_3.divides two (two *ᵒ (q *ᵒ i +ᵒ q) +ᵒ FUNCT_3.one) := by
      rw [← hsq, h]; exact ⟨k, ORDINAL1.natural_isOrdinal hk, rfl⟩
    have hdiv1 : ARYTM_3.divides two FUNCT_3.one :=
      ARYTM_3.th11 two_isNatural
        (ORDINAL3.mul_natural two_isNatural (ORDINAL2.add_natural (ORDINAL3.mul_natural hq hi) hq))
        one_isNatural hdivProd hdivSq
    have h2sub1 : two ⊆ FUNCT_3.one :=
      ARYTM_3.th10 two_isNatural one_isNatural
        (by rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl) hdiv1
    have h1in1 : (FUNCT_3.one : TarskiSet.{u}) ∈ FUNCT_3.one := h2sub1 _ (ORDINAL1.th6 FUNCT_3.one)
    exact ORDINAL1.th5 h1in1 (TARSKI.subset_refl _)

/-- `NUMBERS:Lm13`. -/
theorem lm13 : ARYTM_3.one +ʳ ARYTM_3.one = two := by
  rw [ARYTM_3.th58 ARYTM_3.one_mem_RATplus ARYTM_3.one_mem_RATplus
        (ORDINAL1.natural_isOrdinal one_isNatural) (ORDINAL1.natural_isOrdinal one_isNatural),
      ARYTM_3.def1, ORDINAL2.th31 (ORDINAL1.natural_isOrdinal one_isNatural)]
  rfl

/-- `NUMBERS:Lm14`. -/
theorem lm14 {i : TarskiSet.{u}} (hi : i ∈ ARYTM_3.RATplus) :
    i +ʳ i = two *ʳ i := by
  rw [← lm13, ARYTM_3.mul_comm (ARYTM_3.add_mem_RATplus ARYTM_3.one_mem_RATplus ARYTM_3.one_mem_RATplus) hi,
      ARYTM_3.th57 hi ARYTM_3.one_mem_RATplus ARYTM_3.one_mem_RATplus, ARYTM_3.th53 hi]


private theorem two_mem_RATplus : (two : TarskiSet.{u}) ∈ ARYTM_3.RATplus :=
  ARYTM_3.lm5 two two_isNatural

/-- `NUMBERS:2` (`Th2`, irrationality of `√2`). -/
theorem th2 : (RAT : TarskiSet.{u}) ⊂ REAL := by
  refine ⟨lm8, ?_⟩
  intro hEq
  -- Construct the Dedekind cut A = {r ∈ RAT+ : r * r < 2}
  let A : TarskiSet.{u} :=
    Classical.choose (XBOOLE_0.sch_separation ARYTM_3.RATplus (fun r => r *ʳ r <ʳ two))
  have hA : ∀ r, r ∈ A ↔ r ∈ ARYTM_3.RATplus ∧ r *ʳ r <ʳ two :=
    Classical.choose_spec (XBOOLE_0.sch_separation ARYTM_3.RATplus (fun r => r *ʳ r <ʳ two))
  have h0lt2 : (∅ : TarskiSet.{u}) <ʳ two := by
    rw [ARYTM_3.th68 ARYTM_3.empty_mem_RATplus two_mem_RATplus]
    exact ⟨ARYTM_3.th64 two_mem_RATplus, two_ne_zero.symm⟩
  have h0A : (∅ : TarskiSet.{u}) ∈ A :=
    (hA ∅).mpr ⟨ARYTM_3.empty_mem_RATplus, by rw [ARYTM_3.th48 ARYTM_3.empty_mem_RATplus]; exact h0lt2⟩
  have hAD : A ∈ ARYTM_2.DEDEKIND_CUTS := by
    rw [ARYTM_2.mem_DEDEKIND_CUTS, ARYTM_2.mem_IR]
    refine ⟨⟨fun r hr => (hA r).mp hr |>.1, ?_⟩, ?_⟩
    · intro r hr hrA
      have hrr2 : r *ʳ r <ʳ two := (hA r).mp hrA |>.2
      constructor
      · intro s hs hsr
        have h1 : s *ʳ s ≤ʳ r *ʳ s := ARYTM_3.th82 hr hs hs hsr
        have h2 : r *ʳ s ≤ʳ r *ʳ r := by
          rw [ARYTM_3.mul_comm hr hs, ARYTM_3.mul_comm hr hr]
          exact ARYTM_3.th82 hr hs hr hsr
        have hle : s *ʳ s ≤ʳ r *ʳ r := ARYTM_3.th67 (ARYTM_3.mul_mem_RATplus hs hs)
          (ARYTM_3.mul_mem_RATplus hr hs) (ARYTM_3.mul_mem_RATplus hr hr) h1 h2
        exact (hA s).mpr ⟨hs, ARYTM_3.th69 (ARYTM_3.mul_mem_RATplus hs hs)
          (ARYTM_3.mul_mem_RATplus hr hr) two_mem_RATplus (Or.inr ⟨hle, hrr2⟩)⟩
      · -- Find s = r + d ∈ A with d > 0
        obtain ⟨gap, hgapR, hgapEq⟩ :=
          ((ARYTM_3.th68 (ARYTM_3.mul_mem_RATplus hr hr) two_mem_RATplus).mp hrr2).1
        have hgap0 : gap ≠ ∅ := fun h0 =>
          ((ARYTM_3.th68 (ARYTM_3.mul_mem_RATplus hr hr) two_mem_RATplus).mp hrr2).2
            (by rw [hgapEq, h0, ARYTM_3.th50 (ARYTM_3.mul_mem_RATplus hr hr)])
        let M := (r +ʳ r) +ʳ ARYTM_3.one
        have hMR : M ∈ ARYTM_3.RATplus :=
          ARYTM_3.add_mem_RATplus (ARYTM_3.add_mem_RATplus hr hr) ARYTM_3.one_mem_RATplus
        have hM0 : M ≠ ∅ := fun h0 => by
          have h10 := ARYTM_3.th63 ARYTM_3.one_mem_RATplus (ARYTM_3.add_mem_RATplus hr hr)
            (by rw [ARYTM_3.add_comm ARYTM_3.one_mem_RATplus (ARYTM_3.add_mem_RATplus hr hr)]; exact h0)
          exact zero_ne_one.symm h10
        obtain ⟨u, huR, hMu⟩ := ARYTM_3.th55 hMR hgapR hM0
        have hu0 : u ≠ ∅ := fun h0 => hgap0 (by rw [hMu, h0, ARYTM_3.th48 hMR])
        have h0u : (∅ : TarskiSet.{u}) <ʳ u :=
          (ARYTM_3.th68 ARYTM_3.empty_mem_RATplus huR).mpr ⟨ARYTM_3.th64 huR, hu0.symm⟩
        have h01 : (∅ : TarskiSet.{u}) <ʳ ARYTM_3.one :=
          (ARYTM_3.th68 ARYTM_3.empty_mem_RATplus ARYTM_3.one_mem_RATplus).mpr
            ⟨ARYTM_3.th64 ARYTM_3.one_mem_RATplus, zero_ne_one⟩
        obtain ⟨t0, ht0R, ht0u, ht01, h0t0⟩ :=
          ARYTM_3.th88 ARYTM_3.empty_mem_RATplus huR ARYTM_3.one_mem_RATplus h0u h01
        obtain ⟨d, hdR, ht0d⟩ := ARYTM_3.th60 ht0R
        have ht0ne : t0 ≠ ∅ := ((ARYTM_3.th68 ARYTM_3.empty_mem_RATplus ht0R).mp h0t0).2.symm
        have hd0 : d ≠ ∅ := fun h0 => ht0ne (by rw [ht0d, h0, ARYTM_3.th50 ARYTM_3.empty_mem_RATplus])
        have hdLtT0 : d <ʳ t0 := by
          rw [ARYTM_3.th68 hdR ht0R]
          refine ⟨⟨d, hdR, ht0d⟩, fun hEq' => hd0 ((ARYTM_3.th84 hdR hdR).mpr (by rw [← ht0d, hEq']))⟩
        have hdLtU : d <ʳ u := ARYTM_3.th69 hdR ht0R huR (Or.inl ⟨hdLtT0, ht0u⟩)
        have hdLe1 : d ≤ʳ ARYTM_3.one :=
          ARYTM_3.th67 hdR ht0R ARYTM_3.one_mem_RATplus ((ARYTM_3.th68 hdR ht0R).mp hdLtT0).1 ht01
        let s := r +ʳ d
        have hsR : s ∈ ARYTM_3.RATplus := ARYTM_3.add_mem_RATplus hr hdR
        have hrs : r <ʳ s := by
          rw [ARYTM_3.th68 hr hsR]
          refine ⟨ARYTM_3.th77 hr hdR, fun hEq' => hd0 ((ARYTM_3.th84 hdR hr).mpr (by rw [ARYTM_3.add_comm hdR hr]; exact hEq'.symm))⟩
        -- Show s * s = r * r + d * ((r + r) + d) < r * r + u * M = 2
        have hssEq : s *ʳ s = (r *ʳ r) +ʳ (d *ʳ ((r +ʳ r) +ʳ d)) := by
          calc (r +ʳ d) *ʳ (r +ʳ d)
              = (r +ʳ d) *ʳ r +ʳ (r +ʳ d) *ʳ d := ARYTM_3.th57 hsR hr hdR
            _ = (r *ʳ r +ʳ d *ʳ r) +ʳ (r *ʳ d +ʳ d *ʳ d) := by
                rw [ARYTM_3.mul_comm hsR hr, ARYTM_3.th57 hr hr hdR, ARYTM_3.mul_comm hr hdR,
                    ARYTM_3.mul_comm hsR hdR, ARYTM_3.th57 hdR hr hdR, ARYTM_3.mul_comm hdR hr]
            _ = (r *ʳ r) +ʳ ((d *ʳ r +ʳ d *ʳ r) +ʳ d *ʳ d) := by
                rw [ARYTM_3.mul_comm hr hdR,
                    ARYTM_3.th51 (ARYTM_3.mul_mem_RATplus hr hr) (ARYTM_3.mul_mem_RATplus hdR hr)
                      (ARYTM_3.add_mem_RATplus (ARYTM_3.mul_mem_RATplus hdR hr) (ARYTM_3.mul_mem_RATplus hdR hdR)),
                    ← ARYTM_3.th51 (ARYTM_3.mul_mem_RATplus hdR hr) (ARYTM_3.mul_mem_RATplus hdR hr) (ARYTM_3.mul_mem_RATplus hdR hdR)]
            _ = (r *ʳ r) +ʳ (d *ʳ ((r +ʳ r) +ʳ d)) := by
                rw [← ARYTM_3.th57 hdR hr hr, ← ARYTM_3.th57 hdR (ARYTM_3.add_mem_RATplus hr hr) hdR]
        have hstep1 : d *ʳ ((r +ʳ r) +ʳ d) ≤ʳ d *ʳ M := by
          rw [ARYTM_3.mul_comm hdR (ARYTM_3.add_mem_RATplus (ARYTM_3.add_mem_RATplus hr hr) hdR),
              ARYTM_3.mul_comm hdR hMR]
          have hleM : (r +ʳ r) +ʳ d ≤ʳ M := by
            change (r +ʳ r) +ʳ d ≤ʳ (r +ʳ r) +ʳ ARYTM_3.one
            rw [ARYTM_3.add_comm (ARYTM_3.add_mem_RATplus hr hr) hdR,
                ARYTM_3.add_comm (ARYTM_3.add_mem_RATplus hr hr) ARYTM_3.one_mem_RATplus]
            exact (ARYTM_3.th76 ARYTM_3.one_mem_RATplus hdR (ARYTM_3.add_mem_RATplus hr hr)).mpr hdLe1
          exact ARYTM_3.th82 hMR (ARYTM_3.add_mem_RATplus (ARYTM_3.add_mem_RATplus hr hr) hdR) hdR hleM
        have hstep2 : d *ʳ M <ʳ gap := by
          rw [hMu, ARYTM_3.mul_comm hMR huR,
              ARYTM_3.th68 (ARYTM_3.mul_mem_RATplus hdR hMR) (ARYTM_3.mul_mem_RATplus huR hMR)]
          refine ⟨ARYTM_3.th82 huR hdR hMR ((ARYTM_3.th68 hdR huR).mp hdLtU).1, ?_⟩
          intro hEq'
          rw [ARYTM_3.mul_comm hdR hMR, ARYTM_3.mul_comm huR hMR] at hEq'
          exact ((ARYTM_3.th68 hdR huR).mp hdLtU).2 (ARYTM_3.th56 hMR hdR huR hM0 hEq')
        have hltGap : d *ʳ ((r +ʳ r) +ʳ d) <ʳ gap :=
          ARYTM_3.th69 (ARYTM_3.mul_mem_RATplus hdR (ARYTM_3.add_mem_RATplus (ARYTM_3.add_mem_RATplus hr hr) hdR))
            (ARYTM_3.mul_mem_RATplus hdR hMR) hgapR (Or.inr ⟨hstep1, hstep2⟩)
        have hssLt2 : s *ʳ s <ʳ two := by
          rw [hssEq, hgapEq,
              ARYTM_3.th68 (ARYTM_3.add_mem_RATplus (ARYTM_3.mul_mem_RATplus hr hr)
                              (ARYTM_3.mul_mem_RATplus hdR (ARYTM_3.add_mem_RATplus (ARYTM_3.add_mem_RATplus hr hr) hdR)))
                           (ARYTM_3.add_mem_RATplus (ARYTM_3.mul_mem_RATplus hr hr) hgapR)]
          refine ⟨by rw [ARYTM_3.add_comm (ARYTM_3.mul_mem_RATplus hr hr)
                           (ARYTM_3.mul_mem_RATplus hdR (ARYTM_3.add_mem_RATplus (ARYTM_3.add_mem_RATplus hr hr) hdR)),
                         ARYTM_3.add_comm (ARYTM_3.mul_mem_RATplus hr hr) hgapR]
                     exact (ARYTM_3.th76 hgapR
                       (ARYTM_3.mul_mem_RATplus hdR (ARYTM_3.add_mem_RATplus (ARYTM_3.add_mem_RATplus hr hr) hdR))
                       (ARYTM_3.mul_mem_RATplus hr hr)).mpr
                       ((ARYTM_3.th68 (ARYTM_3.mul_mem_RATplus hdR (ARYTM_3.add_mem_RATplus (ARYTM_3.add_mem_RATplus hr hr) hdR)) hgapR).mp hltGap).1, ?_⟩
          intro hEq'
          rw [ARYTM_3.add_comm (ARYTM_3.mul_mem_RATplus hr hr)
                (ARYTM_3.mul_mem_RATplus hdR (ARYTM_3.add_mem_RATplus (ARYTM_3.add_mem_RATplus hr hr) hdR)),
              ARYTM_3.add_comm (ARYTM_3.mul_mem_RATplus hr hr) hgapR] at hEq'
          exact ((ARYTM_3.th68 (ARYTM_3.mul_mem_RATplus hdR (ARYTM_3.add_mem_RATplus (ARYTM_3.add_mem_RATplus hr hr) hdR)) hgapR).mp hltGap).2
            (ARYTM_3.th62 hgapR
              (ARYTM_3.mul_mem_RATplus hdR (ARYTM_3.add_mem_RATplus (ARYTM_3.add_mem_RATplus hr hr) hdR))
              (ARYTM_3.mul_mem_RATplus hr hr) hEq')
        exact ⟨s, hsR, (hA s).mpr ⟨hsR, hssLt2⟩, hrs⟩
    · -- A ≠ RAT+ since 2 ∉ A
      intro hARat
      have h2A : (two : TarskiSet.{u}) ∈ A := hARat ▸ two_mem_RATplus
      have h22 : two *ʳ two <ʳ two := (hA two).mp h2A |>.2
      have hle : two ≤ʳ two *ʳ two := by
        rw [← lm14 two_mem_RATplus]
        exact ARYTM_3.th77 two_mem_RATplus two_mem_RATplus
      exact h22 hle
  -- Show A ∉ RA (because √2 is irrational!)
  have hAnRA : A ∉ ARYTM_2.RA := by
    intro hARA
    obtain ⟨t, htR, ht0, hAt⟩ := ARYTM_2.mem_RA.mp hARA
    have htt : t *ʳ t = two := by
      rcases ARYTM_3.le_connected (ARYTM_3.mul_mem_RATplus htR htR) two_mem_RATplus with hle | hge
      · apply Classical.byContradiction; intro hne
        have hlt : t *ʳ t <ʳ two :=
          (ARYTM_3.th68 (ARYTM_3.mul_mem_RATplus htR htR) two_mem_RATplus).mpr ⟨hle, hne⟩
        have htA : t ∈ A := (hA t).mpr ⟨htR, hlt⟩
        rw [hAt] at htA
        exact (ARYTM_2.mem_lowerRay.mp htA).2 ⟨∅, ARYTM_3.empty_mem_RATplus, (ARYTM_3.th50 htR).symm⟩
      · apply Classical.byContradiction; intro hne
        have hgt : two <ʳ t *ʳ t :=
          (ARYTM_3.th68 two_mem_RATplus (ARYTM_3.mul_mem_RATplus htR htR)).mpr ⟨hge, Ne.symm hne⟩
        obtain ⟨gap, hgapR, hgapEq⟩ := hge
        have hgap0 : gap ≠ ∅ := fun h0 =>
          hne (by rw [hgapEq, h0, ARYTM_3.th50 two_mem_RATplus])
        let M := t +ʳ t
        have hMR : M ∈ ARYTM_3.RATplus := ARYTM_3.add_mem_RATplus htR htR
        have hM0 : M ≠ ∅ := fun h0 => ht0 (ARYTM_3.th63 htR htR h0)
        obtain ⟨u, huR, hMu⟩ := ARYTM_3.th55 hMR hgapR hM0
        have hu0 : u ≠ ∅ := fun h0 => hgap0 (by rw [hMu, h0, ARYTM_3.th48 hMR])
        have h0u : (∅ : TarskiSet.{u}) <ʳ u :=
          (ARYTM_3.th68 ARYTM_3.empty_mem_RATplus huR).mpr ⟨ARYTM_3.th64 huR, hu0.symm⟩
        have h0t : (∅ : TarskiSet.{u}) <ʳ t :=
          (ARYTM_3.th68 ARYTM_3.empty_mem_RATplus htR).mpr ⟨ARYTM_3.th64 htR, ht0.symm⟩
        obtain ⟨t0, ht0R, ht0u, ht0t, h0t0⟩ :=
          ARYTM_3.th88 ARYTM_3.empty_mem_RATplus huR htR h0u h0t
        obtain ⟨d, hdR, ht0d⟩ := ARYTM_3.th60 ht0R
        have ht0ne : t0 ≠ ∅ := ((ARYTM_3.th68 ARYTM_3.empty_mem_RATplus ht0R).mp h0t0).2.symm
        have hd0 : d ≠ ∅ := fun h0 => ht0ne (by rw [ht0d, h0, ARYTM_3.th50 ARYTM_3.empty_mem_RATplus])
        have hdLtT0 : d <ʳ t0 := by
          rw [ARYTM_3.th68 hdR ht0R]
          refine ⟨⟨d, hdR, ht0d⟩, fun hEq' => hd0 ((ARYTM_3.th84 hdR hdR).mpr (by rw [← ht0d, hEq']))⟩
        have hdLtU : d <ʳ u := ARYTM_3.th69 hdR ht0R huR (Or.inl ⟨hdLtT0, ht0u⟩)
        have hdLtT : d <ʳ t := ARYTM_3.th69 hdR ht0R htR (Or.inl ⟨hdLtT0, ht0t⟩)
        obtain ⟨s, hsR, htEq⟩ := ((ARYTM_3.th68 hdR htR).mp hdLtT).1
        have hst : s <ʳ t := by
          rw [ARYTM_3.th68 hsR htR]
          refine ⟨⟨d, hdR, by rw [htEq, ARYTM_3.add_comm hdR hsR]⟩, ?_⟩
          intro hEq'
          exact hd0 ((ARYTM_3.th84 hdR hsR).mpr (by rw [← htEq, hEq']))
        have hsA : s ∈ A := hAt ▸ ARYTM_2.mem_lowerRay.mpr ⟨hsR, hst⟩
        have hss2 : s *ʳ s <ʳ two := (hA s).mp hsA |>.2
        -- Yet t * t = (s + d) * (s + d) = s * s + d * (s + t) ≤ s * s + d * M < 2 + gap = t * t!
        have httEq : t *ʳ t = s *ʳ s +ʳ d *ʳ (s +ʳ t) := by
          calc t *ʳ t = (s +ʳ d) *ʳ (s +ʳ d) := by rw [htEq, ARYTM_3.add_comm hdR hsR]
            _ = (s +ʳ d) *ʳ s +ʳ (s +ʳ d) *ʳ d := ARYTM_3.th57 (ARYTM_3.add_mem_RATplus hsR hdR) hsR hdR
            _ = (s *ʳ s +ʳ d *ʳ s) +ʳ d *ʳ t := by
                rw [ARYTM_3.mul_comm (ARYTM_3.add_mem_RATplus hsR hdR) hsR,
                    ARYTM_3.th57 hsR hsR hdR, ARYTM_3.mul_comm hsR hdR,
                    ARYTM_3.mul_comm (ARYTM_3.add_mem_RATplus hsR hdR) hdR,
                    ARYTM_3.add_comm hsR hdR, ← htEq]
            _ = s *ʳ s +ʳ (d *ʳ s +ʳ d *ʳ t) :=
                ARYTM_3.th51 (ARYTM_3.mul_mem_RATplus hsR hsR) (ARYTM_3.mul_mem_RATplus hdR hsR)
                  (ARYTM_3.mul_mem_RATplus hdR htR)
            _ = s *ʳ s +ʳ d *ʳ (s +ʳ t) := by rw [← ARYTM_3.th57 hdR hsR htR]
        have hdstLe : d *ʳ (s +ʳ t) ≤ʳ d *ʳ M := by
          rw [ARYTM_3.mul_comm hdR (ARYTM_3.add_mem_RATplus hsR htR), ARYTM_3.mul_comm hdR hMR]
          exact ARYTM_3.th82 hMR (ARYTM_3.add_mem_RATplus hsR htR) hdR
            ((ARYTM_3.th76 htR hsR htR).mpr ((ARYTM_3.th68 hsR htR).mp hst).1)
        have hdMLtGap : d *ʳ M <ʳ gap := by
          rw [hMu, ARYTM_3.mul_comm hMR huR,
              ARYTM_3.th68 (ARYTM_3.mul_mem_RATplus hdR hMR) (ARYTM_3.mul_mem_RATplus huR hMR)]
          refine ⟨ARYTM_3.th82 huR hdR hMR ((ARYTM_3.th68 hdR huR).mp hdLtU).1, ?_⟩
          intro hEq'
          rw [ARYTM_3.mul_comm hdR hMR, ARYTM_3.mul_comm huR hMR] at hEq'
          exact ((ARYTM_3.th68 hdR huR).mp hdLtU).2 (ARYTM_3.th56 hMR hdR huR hM0 hEq')
        have h1 : t *ʳ t ≤ʳ s *ʳ s +ʳ gap := by
          rw [httEq, ARYTM_3.add_comm (ARYTM_3.mul_mem_RATplus hsR hsR) (ARYTM_3.mul_mem_RATplus hdR (ARYTM_3.add_mem_RATplus hsR htR)),
              ARYTM_3.add_comm (ARYTM_3.mul_mem_RATplus hsR hsR) hgapR]
          exact (ARYTM_3.th76 hgapR (ARYTM_3.mul_mem_RATplus hdR (ARYTM_3.add_mem_RATplus hsR htR))
            (ARYTM_3.mul_mem_RATplus hsR hsR)).mpr
            ((ARYTM_3.th68 (ARYTM_3.mul_mem_RATplus hdR (ARYTM_3.add_mem_RATplus hsR htR)) hgapR).mp
              (ARYTM_3.th69 (ARYTM_3.mul_mem_RATplus hdR (ARYTM_3.add_mem_RATplus hsR htR))
                (ARYTM_3.mul_mem_RATplus hdR hMR) hgapR (Or.inr ⟨hdstLe, hdMLtGap⟩))).1
        rw [hgapEq] at h1
        have h2 : two ≤ʳ s *ʳ s := (ARYTM_3.th76 (ARYTM_3.mul_mem_RATplus hsR hsR) two_mem_RATplus hgapR).mp h1
        exact hss2 h2
    -- Now t * t = 2 with t = p / q, coprime p, q!
    let p := ARYTM_3.numerator t
    let q := ARYTM_3.denominator t
    have hp := ARYTM_3.numerator_isNatural htR
    have hq := ARYTM_3.denominator_isNatural htR
    have hq0 : q ≠ ∅ := ARYTM_3.th35 htR
    have hrp : ARYTM_3.areRelativePrime p q := ARYTM_3.th34 htR
    have hqq0 : q *ᵒ q ≠ ∅ := fun h => by
      rcases ORDINAL3.th31 (ORDINAL1.natural_isOrdinal hq) (ORDINAL1.natural_isOrdinal hq) h with h' | h' <;>
        exact hq0 h'
    have hpqEq : ARYTM_3.quotient (p *ᵒ p) (q *ᵒ q) = ARYTM_3.quotient two FUNCT_3.one := by
      rw [← ARYTM_3.th49 hp hq hp hq, ARYTM_3.th39 htR, htt, (ARYTM_3.th40 two_isNatural one_isNatural).2]
    have hmulEq : p *ᵒ p = two *ᵒ (q *ᵒ q) := by
      have h := (ARYTM_3.th45 (ORDINAL3.mul_natural hp hp) (ORDINAL3.mul_natural hq hq)
                  two_isNatural one_isNatural hqq0 zero_ne_one.symm).mp hpqEq
      rw [(ORDINAL2.th39 (ORDINAL1.natural_isOrdinal (ORDINAL3.mul_natural hp hp))).2,
          ORDINAL3.mul_comm_natural (ORDINAL3.mul_natural hq hq) two_isNatural] at h
      exact h
    obtain ⟨p', hp', hpEq⟩ := lm12 hp (ORDINAL3.mul_natural hq hq) hmulEq
    have hqqEq : q *ᵒ q = two *ᵒ (p' *ᵒ p') := by
      have h1 : two *ᵒ (two *ᵒ (p' *ᵒ p')) = two *ᵒ (q *ᵒ q) := by
        calc two *ᵒ (two *ᵒ (p' *ᵒ p'))
            = (two *ᵒ p') *ᵒ (two *ᵒ p') := by
              rw [ORDINAL3.th50 (ORDINAL1.natural_isOrdinal two_isNatural)
                    (ORDINAL1.natural_isOrdinal hp') (ORDINAL1.natural_isOrdinal (ORDINAL3.mul_natural two_isNatural hp')),
                  ← ORDINAL3.th50 (ORDINAL1.natural_isOrdinal hp')
                    (ORDINAL1.natural_isOrdinal two_isNatural) (ORDINAL1.natural_isOrdinal hp'),
                  ORDINAL3.mul_comm_natural hp' two_isNatural,
                  ORDINAL3.th50 (ORDINAL1.natural_isOrdinal two_isNatural)
                    (ORDINAL1.natural_isOrdinal hp') (ORDINAL1.natural_isOrdinal hp')]
          _ = p *ᵒ p := by rw [← hpEq]
          _ = two *ᵒ (q *ᵒ q) := hmulEq
      rw [ORDINAL3.mul_comm_natural two_isNatural (ORDINAL3.mul_natural two_isNatural (ORDINAL3.mul_natural hp' hp')),
          ORDINAL3.mul_comm_natural two_isNatural (ORDINAL3.mul_natural hq hq)] at h1
      exact (ORDINAL3.th33 (ORDINAL1.natural_isOrdinal two_isNatural)
        (ORDINAL1.natural_isOrdinal (ORDINAL3.mul_natural two_isNatural (ORDINAL3.mul_natural hp' hp')))
        (ORDINAL1.natural_isOrdinal (ORDINAL3.mul_natural hq hq)) two_ne_zero h1).symm
    obtain ⟨q', hq', hqEq⟩ := lm12 hq (ORDINAL3.mul_natural hp' hp') hqqEq
    exact two_ne_one (hrp two p' q'
      (ORDINAL1.natural_isOrdinal two_isNatural)
      (ORDINAL1.natural_isOrdinal hp') (ORDINAL1.natural_isOrdinal hq') hpEq hqEq)
  have hAReal : A ∈ REAL := lm3 A (ARYTM_2.lm4 A ((XBOOLE_0.def5 _ _ _).mpr ⟨hAD, hAnRA⟩))
  rw [← hEq] at hAReal
  obtain ⟨hU, _⟩ := (XBOOLE_0.def5 _ _ _).mp hAReal
  rcases (XBOOLE_0.def3 _ _ _).mp hU with hARat | hAProd
  · have hmem : A ∈ ARYTM_2.DEDEKIND_CUTS ∩ ARYTM_3.RATplus := (XBOOLE_0.def4 _ _ _).mpr ⟨hAD, hARat⟩
    rw [ARYTM_2.lm9] at hmem
    have hA0 : A = ∅ := (TARSKI.def1 _ _).mp hmem
    rw [hA0] at h0A
    exact (XBOOLE_0.empty_iff _).mp h0A
  · obtain ⟨u, v, _, _, hApair⟩ := (ZFMISC_1.def2 _ _ _).mp hAProd
    exact ARYTM_2.lm1 ⟨u, v, hApair ▸ (ARYTM_2.mem_DEDEKIND_CUTS.mp hAD).1⟩

/-- `NUMBERS:3` (`Th3`). -/
theorem th3 : (RAT : TarskiSet.{u}) ⊂ COMPLEX := XBOOLE_1.th56 th2 th1

/-- `NUMBERS:Lm15`. -/
theorem lm15 : (INT : TarskiSet.{u}) ⊆ RAT := by
  intro x hx
  obtain ⟨hU, hne⟩ := (XBOOLE_0.def5 _ _ _).mp hx
  rw [def3, XBOOLE_0.def5]
  refine ⟨?_, hne⟩
  rw [XBOOLE_0.def3]
  rcases (XBOOLE_0.def3 _ _ _).mp hU with hN | hP
  · exact Or.inl (ARYTM_3.lm5 x hN)
  · right
    obtain ⟨u, v, hu, hv, hEq⟩ := (ZFMISC_1.def2 _ _ _).mp hP
    exact (ZFMISC_1.def2 _ _ _).mpr ⟨u, v, hu, ARYTM_3.lm5 v hv, hEq⟩

/-- `NUMBERS:4` (`Th4`). -/
theorem th4 : (INT : TarskiSet.{u}) ⊂ RAT := by
  refine ⟨lm15, ?_⟩
  intro hEq
  have h12 : TARSKI.pair FUNCT_3.one two ∈ ARYTM_3.RATplus :=
    (ARYTM_3.th33 one_isNatural two_isNatural).mpr
      ⟨ARYTM_3.th2 (ORDINAL1.natural_isOrdinal two_isNatural), two_ne_zero, two_ne_one⟩
  have hmem : TARSKI.pair FUNCT_3.one two ∈ INT := hEq ▸ lm4 _ h12
  obtain ⟨hU, _⟩ := (XBOOLE_0.def5 _ _ _).mp hmem
  rcases (XBOOLE_0.def3 _ _ _).mp hU with hN | hP
  · exact ARYTM_3.th32 ⟨FUNCT_3.one, two, hN⟩
  · obtain ⟨u, _, hu, _, hPeq⟩ := (ZFMISC_1.def2 _ _ _).mp hP
    have hu0 : u = ∅ := (TARSKI.def1 _ _).mp hu
    exact zero_ne_one (hu0 ▸ (XTUPLE_0.th1 hPeq).1.symm)

/-- `NUMBERS:5` (`Th5`). -/
theorem th5 : (INT : TarskiSet.{u}) ⊂ REAL := XBOOLE_1.th56 th4 th2

/-- `NUMBERS:6` (`Th6`). -/
theorem th6 : (INT : TarskiSet.{u}) ⊂ COMPLEX := XBOOLE_1.th56 th5 th1

/-- `NUMBERS:7` (`Th7`). -/
theorem th7 : (NAT : TarskiSet.{u}) ⊂ INT := by
  refine ⟨lm5, ?_⟩
  intro hEq
  have h01 : TARSKI.pair (∅ : TarskiSet.{u}) FUNCT_3.one ∈ INT := by
    unfold INT
    rw [XBOOLE_0.def5, XBOOLE_0.def3, TARSKI.def1]
    refine ⟨Or.inr ((ZFMISC_1.def2 _ _ _).mpr
      ⟨∅, FUNCT_3.one, (TARSKI.def1 _ _).mpr rfl, one_isNatural, rfl⟩), ?_⟩
    intro h
    exact zero_ne_one (XTUPLE_0.th1 h).2.symm
  rw [← hEq] at h01
  exact ARYTM_3.th32 ⟨∅, FUNCT_3.one, h01⟩

/-- `NUMBERS:8` (`Th8`). -/
theorem th8 : (NAT : TarskiSet.{u}) ⊂ RAT := XBOOLE_1.th56 th7 th4

/-- `NUMBERS:9` (`Th9`). -/
theorem th9 : (NAT : TarskiSet.{u}) ⊂ REAL := XBOOLE_1.th56 th8 th2

/-- `NUMBERS:10` (`Th10`). -/
theorem th10 : (NAT : TarskiSet.{u}) ⊂ COMPLEX := XBOOLE_1.th56 th9 th1

/-- `NUMBERS:11`. -/
theorem th11 : (REAL : TarskiSet.{u}) ⊆ COMPLEX := th1.1

/-- `NUMBERS:12`. -/
theorem th12 : (RAT : TarskiSet.{u}) ⊆ REAL := th2.1

/-- `NUMBERS:13`. -/
theorem th13 : (RAT : TarskiSet.{u}) ⊆ COMPLEX := th3.1

/-- `NUMBERS:14`. -/
theorem th14 : (INT : TarskiSet.{u}) ⊆ RAT := th4.1

/-- `NUMBERS:15`. -/
theorem th15 : (INT : TarskiSet.{u}) ⊆ REAL := th5.1

/-- `NUMBERS:16`. -/
theorem th16 : (INT : TarskiSet.{u}) ⊆ COMPLEX := th6.1

/-- `NUMBERS:17`. -/
theorem th17 : (NAT : TarskiSet.{u}) ⊆ INT := lm5

/-- `NUMBERS:18` (`Th18`). -/
theorem th18 : (NAT : TarskiSet.{u}) ⊆ RAT := th8.1

/-- `NUMBERS:19` (`Th19`). -/
theorem th19 : (NAT : TarskiSet.{u}) ⊆ REAL := th9.1

/-- `NUMBERS:20` (`Th20`). -/
theorem th20 : (NAT : TarskiSet.{u}) ⊆ COMPLEX := th10.1

/-- `NUMBERS:21`. -/
theorem th21 : (REAL : TarskiSet.{u}) ≠ COMPLEX := th1.2

/-- `NUMBERS:22`. -/
theorem th22 : (RAT : TarskiSet.{u}) ≠ REAL := th2.2

/-- `NUMBERS:23`. -/
theorem th23 : (RAT : TarskiSet.{u}) ≠ COMPLEX := th3.2

/-- `NUMBERS:24`. -/
theorem th24 : (INT : TarskiSet.{u}) ≠ RAT := th4.2

/-- `NUMBERS:25`. -/
theorem th25 : (INT : TarskiSet.{u}) ≠ REAL := th5.2

/-- `NUMBERS:26`. -/
theorem th26 : (INT : TarskiSet.{u}) ≠ COMPLEX := th6.2

/-- `NUMBERS:27`. -/
theorem th27 : (NAT : TarskiSet.{u}) ≠ INT := th7.2

/-- `NUMBERS:28`. -/
theorem th28 : (NAT : TarskiSet.{u}) ≠ RAT := th8.2

/-- `NUMBERS:29`. -/
theorem th29 : (NAT : TarskiSet.{u}) ≠ REAL := th9.2

/-- `NUMBERS:30`. -/
theorem th30 : (NAT : TarskiSet.{u}) ≠ COMPLEX := th10.2

/-- `NUMBERS:def 5` (`ExtREAL`). -/
noncomputable def ExtREAL : TarskiSet.{u} :=
  REAL ∪ TARSKI.upair REAL (TARSKI.pair ∅ REAL)

theorem def5 : (ExtREAL : TarskiSet.{u}) = REAL ∪ TARSKI.upair REAL (TARSKI.pair ∅ REAL) := rfl

/-- Registration: `ExtREAL` is non empty. -/
theorem ExtREAL_nonempty : ¬ XBOOLE_0.isEmpty (ExtREAL : TarskiSet.{u}) :=
  fun h => REAL_nonempty fun ⟨x, hx⟩ => h ⟨x, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hx)⟩

/-- `NUMBERS:31` (`Th31`). -/
theorem th31 : (REAL : TarskiSet.{u}) ⊆ ExtREAL := XBOOLE_1.th7

/-- `NUMBERS:32` (`Th32`). -/
theorem th32 : (REAL : TarskiSet.{u}) ≠ ExtREAL := by
  intro hEq
  have hmem : (REAL : TarskiSet.{u}) ∈ ExtREAL :=
    (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
  rw [← hEq] at hmem
  exact ORDINAL1.th5 hmem (TARSKI.subset_refl _)

/-- `NUMBERS:33` (`Th33`). -/
theorem th33 : (REAL : TarskiSet.{u}) ⊂ ExtREAL := ⟨th31, th32⟩

/-- Registrations: `INT`, `RAT`, `REAL`, `COMPLEX` are infinite. -/
theorem INT_isInfinite : FINSET_1.isInfinite (INT : TarskiSet.{u}) :=
  fun hfin => CARD_1.omega_isInfinite (FINSET_1.th1 th17 hfin)

theorem RAT_isInfinite : FINSET_1.isInfinite (RAT : TarskiSet.{u}) :=
  fun hfin => CARD_1.omega_isInfinite (FINSET_1.th1 th18 hfin)

theorem REAL_isInfinite : FINSET_1.isInfinite (REAL : TarskiSet.{u}) :=
  fun hfin => CARD_1.omega_isInfinite (FINSET_1.th1 th19 hfin)

theorem COMPLEX_isInfinite : FINSET_1.isInfinite (COMPLEX : TarskiSet.{u}) :=
  fun hfin => CARD_1.omega_isInfinite (FINSET_1.th1 th20 hfin)

end NUMBERS
