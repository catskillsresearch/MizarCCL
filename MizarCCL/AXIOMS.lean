/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/axioms.miz`.
Authors: Andrzej Trybulec (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.FUNCT_4
public import MizarCCL.ARYTM_3
public import MizarCCL.ARYTM_2
public import MizarCCL.ARYTM_1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0

/-!
# Strong arithmetic of real numbers

1–1 Lean rendering of Mizar article `AXIOMS`
(`vendor/mml/axioms.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 53 in `mizarccl_translation_order.yaml`).

Covers:
- All 4 local lemmas (`lm1`–`lm4`);
- All 4 theorems (`th1`–`th4`, zero canceled slots):
  - `th1`: Dedekind completeness of `NUMBERS.REAL`;
  - `th2`: closure of `ORDINAL1.omega` (`NAT`) under `XCMPLX_0.add`;
  - `th3`: induction principle for subsets of `NUMBERS.REAL` containing `0`
    and closed under `+ 1`;
  - `th4`: `k = { i ∈ NAT | i < k }`.
-/

@[expose] public section

universe u

open TarskiSet TARSKI

attribute [local instance] Classical.propDecidable

namespace AXIOMS

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infix:50 " ≤ᵖ " => ARYTM_2.le

/-- Separation helper `{ x ∈ A | P x }` via `XBOOLE_0.sch_separation`. -/
noncomputable def sep (A : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation A P)

theorem sep_iff (A : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) (x : TarskiSet.{u}) :
    x ∈ sep A P ↔ x ∈ A ∧ P x :=
  Classical.choose_spec (XBOOLE_0.sch_separation A P) x

/-! ## Local Lemmas `Lm1`–`Lm4` -/

/-- `AXIOMS:Lm1` — case-wise sufficient condition for `r ≤ s`. -/
theorem lm1 {r s : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hs : XREAL_0.isReal s)
    (h : (r ∈ ARYTM_2.REALplus ∧ s ∈ ARYTM_2.REALplus ∧
            ∃ x' y', x' ∈ ARYTM_2.REALplus ∧ y' ∈ ARYTM_2.REALplus ∧ r = x' ∧ s = y' ∧ x' ≤ᵖ y') ∨
         (r ∈ ARYTM_0.negSet ∧ s ∈ ARYTM_0.negSet ∧
            ∃ x' y', x' ∈ ARYTM_2.REALplus ∧ y' ∈ ARYTM_2.REALplus ∧
              r = TARSKI.pair ∅ x' ∧ s = TARSKI.pair ∅ y' ∧ y' ≤ᵖ x') ∨
         (s ∈ ARYTM_2.REALplus ∧ r ∈ ARYTM_0.negSet)) :
    r ≤ᵉ s := by
  rcases h with ⟨hrP, hsP, x', y', _, _, rfl, rfl, hxy⟩ | ⟨hrN, hsN, h⟩ | ⟨hsP, hrN⟩
  · exact XREAL_0.lm2 hr hs (Or.inl ⟨hrP, hsP, hxy⟩)
  · exact XREAL_0.lm2 hr hs (Or.inr (Or.inl ⟨hrN, hsN, h⟩))
  · exact XREAL_0.lm2 hr hs (Or.inr (Or.inr ⟨hsP, hrN⟩))

/-- `AXIOMS:Lm2` — if `x` is real and `x = [*x1, x2*]`, then `x2 = 0 ∧ x = x1`. -/
theorem lm2 {x x1 x2 : TarskiSet.{u}} (hx : XREAL_0.isReal x)
    (hx1 : x1 ∈ NUMBERS.REAL) (hx2 : x2 ∈ NUMBERS.REAL)
    (h : x = ARYTM_0.mkComplex x1 x2) : x2 = ∅ ∧ x = x1 :=
  XREAL_0.lm1 hx hx1 hx2 h

/-- `AXIOMS:Lm3` — `+(x', y') = x + y` on `REAL`. -/
theorem lm3 {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) :
    ARYTM_0.add x y = x +ᶜ y :=
  (XCMPLX_0.add_real hx hy).symm

/-- `AXIOMS:Lm4` — `{} ∈ {{}}`. -/
theorem lm4 : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) :=
  XREAL_0.lm3

/-! ## Theorems `Th1`–`Th4` -/

private theorem real_subset_union :
    (NUMBERS.REAL : TarskiSet.{u}) ⊆ (ARYTM_2.REALplus : TarskiSet.{u}) ∪ ARYTM_0.negSet := by
  intro x hx
  rw [NUMBERS.def1, XBOOLE_0.def5] at hx
  exact hx.1

private theorem zero_mem_REAL : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL :=
  ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.1

private theorem one_mem_REAL : (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.REAL :=
  ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.2

/-- `AXIOMS:1` (Dedekind completeness of `REAL`) —
    if `X, Y ⊆ REAL` and `∀ x ∈ X, ∀ y ∈ Y, x ≤ y`, then
    `∃ z ∈ REAL, ∀ x ∈ X, ∀ y ∈ Y, x ≤ z ∧ z ≤ y`. -/
theorem th1 {X Y : TarskiSet.{u}}
    (hX : X ⊆ NUMBERS.REAL) (hY : Y ⊆ NUMBERS.REAL)
    (hle : ∀ x y : TarskiSet.{u}, x ∈ X → y ∈ Y → x ≤ᵉ y) :
    ∃ z : TarskiSet.{u}, XREAL_0.isReal z ∧
      ∀ x y : TarskiSet.{u}, x ∈ X → y ∈ Y → x ≤ᵉ z ∧ z ≤ᵉ y := by
  by_cases hEmp : X = ∅ ∨ Y = ∅
  · refine ⟨FUNCT_3.one, one_mem_REAL, fun x y hx hy => ?_⟩
    rcases hEmp with rfl | rfl
    · exact ((XBOOLE_0.empty_iff _).mp hx).elim
    · exact ((XBOOLE_0.empty_iff _).mp hy).elim
  · have hXne : X ≠ ∅ := fun h => hEmp (Or.inl h)
    have hYne : Y ≠ ∅ := fun h => hEmp (Or.inr h)
    obtain ⟨x1, hx1⟩ := XBOOLE_0.th7 hXne
    obtain ⟨y1, hy1⟩ := XBOOLE_0.th7 hYne
    have hXsub : X ⊆ (ARYTM_2.REALplus : TarskiSet.{u}) ∪ ARYTM_0.negSet :=
      XBOOLE_1.th1 hX real_subset_union
    have hYsub : Y ⊆ (ARYTM_2.REALplus : TarskiSet.{u}) ∪ ARYTM_0.negSet :=
      XBOOLE_1.th1 hY real_subset_union
    by_cases hYN : ∃ e, e ∈ Y ∧ e ∈ ARYTM_0.negSet
    · -- Case: Y meets [:{0}, REAL+:]
      obtain ⟨e, heY, heN⟩ := hYN
      obtain ⟨u, r0, hu, hr0, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp heN
      have hu0 : u = ∅ := (TARSKI.def1 _ _).mp hu
      subst hu0
      have hr0_ne : r0 ≠ ∅ := ARYTM_0.th3 (hY _ heY)
      have hX_neg : X ⊆ ARYTM_0.negSet := by
        intro x hx
        rcases (XBOOLE_0.def3 _ _ _).mp (hXsub x hx) with hxP | hxN
        · exfalso
          exact XXREAL_0.not_le_pos_neg hxP hr0 (hle x (TARSKI.pair ∅ r0) hx heY)
        · exact hxN
      -- X' = { r ∈ REAL+ | [0, r] ∈ X }, Y' = { r ∈ REAL+ | [0, r] ∈ Y }
      let X' : TarskiSet.{u} := sep ARYTM_2.REALplus (fun r => TARSKI.pair ∅ r ∈ X)
      let Y' : TarskiSet.{u} := sep ARYTM_2.REALplus (fun r => TARSKI.pair ∅ r ∈ Y)
      have hX'sub : X' ⊆ ARYTM_2.REALplus := fun r hr => ((sep_iff _ _ _).mp hr).1
      have hY'sub : Y' ⊆ ARYTM_2.REALplus := fun r hr => ((sep_iff _ _ _).mp hr).1
      have hX'ne : ∃ r, r ∈ X' := by
        obtain ⟨u', x3, hu', hx3, hx1eq⟩ := (ZFMISC_1.def2 _ _ _).mp (hX_neg x1 hx1)
        have hu'0 : u' = ∅ := (TARSKI.def1 _ _).mp hu'
        subst hu'0; subst hx1eq
        exact ⟨x3, (sep_iff _ _ _).mpr ⟨hx3, hx1⟩⟩
      have hr0_mem : r0 ∈ Y' := (sep_iff _ _ _).mpr ⟨hr0, heY⟩
      have hle' : ∀ y' x', y' ∈ Y' → x' ∈ X' → y' ≤ᵖ x' := by
        intro y' x' hy' hx'
        have ⟨hy'P, hy'Y⟩ := (sep_iff _ _ _).mp hy'
        have ⟨hx'P, hx'X⟩ := (sep_iff _ _ _).mp hx'
        have hxy := hle (TARSKI.pair ∅ x') (TARSKI.pair ∅ y') hx'X hy'Y
        exact (XXREAL_0.le_neg_neg hx'P hy'P).mp hxy
      obtain ⟨z', hz'P, hz'⟩ := ARYTM_2.th8 hY'sub hX'sub hX'ne hle'
      have hz'_ne : z' ≠ ∅ := by
        intro h0
        have hr0_le : r0 ≤ᵖ z' := (hz' r0 _ hr0_mem hX'ne.choose_spec).1
        exact hr0_ne (ARYTM_1.th5 hr0 hz'P hr0_le h0)
      have hzR : XREAL_0.isReal (TARSKI.pair ∅ z') := ARYTM_0.th2 hz'P hz'_ne
      refine ⟨TARSKI.pair ∅ z', hzR, fun x y hx hy => ?_⟩
      obtain ⟨ux, x', hux, hx'P, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp (hX_neg x hx)
      have hux0 : ux = ∅ := (TARSKI.def1 _ _).mp hux
      subst hux0
      have hx'mem : x' ∈ X' := (sep_iff _ _ _).mpr ⟨hx'P, hx⟩
      rcases (XBOOLE_0.def3 _ _ _).mp (hYsub y hy) with hyP | hyN
      · refine ⟨(XXREAL_0.le_neg_neg hx'P hz'P).mpr (hz' r0 x' hr0_mem hx'mem).2,
                XXREAL_0.le_neg_pos hz'P hyP⟩
      · obtain ⟨uy, y', huy, hy'P, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hyN
        have huy0 : uy = ∅ := (TARSKI.def1 _ _).mp huy
        subst huy0
        have hy'mem : y' ∈ Y' := (sep_iff _ _ _).mpr ⟨hy'P, hy⟩
        have ⟨hyz, hzx⟩ := hz' y' x' hy'mem hx'mem
        exact ⟨(XXREAL_0.le_neg_neg hx'P hz'P).mpr hzx, (XXREAL_0.le_neg_neg hz'P hy'P).mpr hyz⟩
    · by_cases hXP : ∃ e, e ∈ X ∧ e ∈ ARYTM_2.REALplus
      · -- Case: X meets REAL+
        obtain ⟨x0, hx0X, hx0P⟩ := hXP
        have hY_pos : Y ⊆ ARYTM_2.REALplus := by
          intro y hy
          rcases (XBOOLE_0.def3 _ _ _).mp (hYsub y hy) with hyP | hyN
          · exact hyP
          · exact (hYN ⟨y, hy, hyN⟩).elim
        let X' : TarskiSet.{u} := X ∩ ARYTM_2.REALplus
        have hX'sub : X' ⊆ ARYTM_2.REALplus := fun x hx => ((XBOOLE_0.def4 _ _ _).mp hx).2
        have hx0_mem : x0 ∈ X' := (XBOOLE_0.def4 _ _ _).mpr ⟨hx0X, hx0P⟩
        have hle' : ∀ x' y', x' ∈ X' → y' ∈ Y → x' ≤ᵖ y' := by
          intro x' y' hx' hy'
          have ⟨hx'X, hx'P⟩ := (XBOOLE_0.def4 _ _ _).mp hx'
          have hy'P : y' ∈ ARYTM_2.REALplus := hY_pos y' hy'
          have hxy := hle x' y' hx'X hy'
          exact (XXREAL_0.le_pos_pos hx'P hy'P).mp hxy
        obtain ⟨z', hz'P, hz'⟩ := ARYTM_2.th8 hX'sub hY_pos ⟨y1, hy1⟩ hle'
        refine ⟨z', ARYTM_0.th1 _ hz'P, fun x y hx hy => ?_⟩
        have hyP : y ∈ ARYTM_2.REALplus := hY_pos y hy
        rcases (XBOOLE_0.def3 _ _ _).mp (hXsub x hx) with hxP | hxN
        · have ⟨hxz, hzy⟩ := hz' x y ((XBOOLE_0.def4 _ _ _).mpr ⟨hx, hxP⟩) hy
          exact ⟨(XXREAL_0.le_pos_pos hxP hz'P).mpr hxz, (XXREAL_0.le_pos_pos hz'P hyP).mpr hzy⟩
        · obtain ⟨ux, x', hux, hx'P, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hxN
          have hux0 : ux = ∅ := (TARSKI.def1 _ _).mp hux
          subst hux0
          exact ⟨XXREAL_0.le_neg_pos hx'P hz'P,
                 (XXREAL_0.le_pos_pos hz'P hyP).mpr (hz' x0 y hx0_mem hy).2⟩
      · -- Case: X misses REAL+ and Y misses [:{0}, REAL+:] → take z = 0
        refine ⟨∅, zero_mem_REAL, fun x y hx hy => ?_⟩
        have hxN : x ∈ ARYTM_0.negSet := by
          rcases (XBOOLE_0.def3 _ _ _).mp (hXsub x hx) with hxP | hxN
          · exact (hXP ⟨x, hx, hxP⟩).elim
          · exact hxN
        have hyP : y ∈ ARYTM_2.REALplus := by
          rcases (XBOOLE_0.def3 _ _ _).mp (hYsub y hy) with hyP | hyN
          · exact hyP
          · exact (hYN ⟨y, hy, hyN⟩).elim
        obtain ⟨ux, x', hux, hx'P, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hxN
        have hux0 : ux = ∅ := (TARSKI.def1 _ _).mp hux
        subst hux0
        exact ⟨XXREAL_0.le_neg_pos hx'P ARYTM_2.th20.{u, u}.1,
               (XXREAL_0.le_pos_pos ARYTM_2.th20.{u, u}.1 hyP).mpr (ARYTM_1.th6 ARYTM_2.th20.{u, u}.1 hyP rfl)⟩

/-- `AXIOMS:2` — `x ∈ NAT ∧ y ∈ NAT → x + y ∈ NAT`. -/
theorem th2 {x y : TarskiSet.{u}}
    (hx : x ∈ ORDINAL1.omega) (hy : y ∈ ORDINAL1.omega) :
    (x +ᶜ y) ∈ ORDINAL1.omega := by
  have hxR : XREAL_0.isReal x := NUMBERS.NAT_sub_REAL x hx
  have hyR : XREAL_0.isReal y := NUMBERS.NAT_sub_REAL y hy
  have hxP : x ∈ ARYTM_2.REALplus := ARYTM_2.th2 x hx
  have hyP : y ∈ ARYTM_2.REALplus := ARYTM_2.th2 y hy
  rw [XCMPLX_0.add_real hxR hyR, ARYTM_0.add_pos_pos hxP hyP]
  exact ARYTM_2.th16 hy hx

/-- `AXIOMS:3` — if `A ⊆ REAL`, `0 ∈ A`, and `∀ x ∈ A, x + 1 ∈ A`, then `NAT ⊆ A`. -/
theorem th3 {A : TarskiSet.{u}} (hA : A ⊆ NUMBERS.REAL)
    (h0 : (∅ : TarskiSet.{u}) ∈ A)
    (hstep : ∀ x : TarskiSet.{u}, XREAL_0.isReal x → x ∈ A → (x +ᶜ FUNCT_3.one) ∈ A) :
    ORDINAL1.omega ⊆ A := by
  let B : TarskiSet.{u} := A ∩ ARYTM_2.REALplus
  have hBsubA : B ⊆ A := XBOOLE_1.th17
  have hBsubP : B ⊆ ARYTM_2.REALplus := fun x hx => ((XBOOLE_0.def4 _ _ _).mp hx).2
  have h0B : (∅ : TarskiSet.{u}) ∈ B := (XBOOLE_0.def4 _ _ _).mpr ⟨h0, ARYTM_2.th20.{u, u}.1⟩
  have hstepB : ∀ x, x ∈ ARYTM_2.REALplus → x ∈ B → ARYTM_2.add x ARYTM_3.one ∈ B := by
    intro x hxP hxB
    have hxA : x ∈ A := hBsubA x hxB
    have hxR : XREAL_0.isReal x := hA x hxA
    have h1P : (FUNCT_3.one : TarskiSet.{u}) ∈ ARYTM_2.REALplus := ARYTM_2.th20.{u, u}.2
    have hadd : x +ᶜ FUNCT_3.one = ARYTM_2.add x ARYTM_3.one := by
      rw [XCMPLX_0.add_real hxR one_mem_REAL, ARYTM_0.add_pos_pos hxP h1P]
      rfl
    have hmemA : ARYTM_2.add x ARYTM_3.one ∈ A := hadd ▸ hstep x hxR hxA
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨hmemA, ARYTM_2.add_mem_REALplus hxP h1P⟩
  exact XBOOLE_1.th1 (ARYTM_2.th17 hBsubP h0B hstepB) hBsubA

/-- `AXIOMS:4` — for `k : Nat`, `k = { i ∈ NAT | i < k }`. -/
theorem th4 {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    k = sep ORDINAL1.omega (fun i => i <ᵉ k) := by
  have hk_om : k ∈ ORDINAL1.omega := (ORDINAL1.def12 k).mp hk
  have hkP : k ∈ ARYTM_2.REALplus := ARYTM_2.th2 k hk_om
  apply TARSKI.th1
  intro e
  rw [sep_iff]
  constructor
  · intro hek
    have hk_sub : k ⊆ ORDINAL1.omega := (ORDINAL1.def2 _).mp ORDINAL1.def11.1.1 k hk_om
    have he_om : e ∈ ORDINAL1.omega := hk_sub e hek
    have heP : e ∈ ARYTM_2.REALplus := ARYTM_2.th2 e he_om
    have ⟨_, hne, hleP⟩ := (ARYTM_2.th18 hk_om heP).mp hek
    exact ⟨he_om, (XXREAL_0.le_pos_pos heP hkP).mpr hleP, hne⟩
  · rintro ⟨he_om, hle, hne⟩
    have heP : e ∈ ARYTM_2.REALplus := ARYTM_2.th2 e he_om
    have hleP : e ≤ᵖ k := (XXREAL_0.le_pos_pos heP hkP).mp hle
    exact (ARYTM_2.th18 hk_om heP).mpr ⟨he_om, hne, hleP⟩

end AXIOMS
