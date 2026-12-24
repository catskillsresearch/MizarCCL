module

public import MizarCCL.AXIOMS
public import MizarCCL.MEMBERED
public import MizarCCL.XREAL_1

/-
Copyright (c) 2005-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/xxreal_1.miz`.
Authors: Library Committee (Mizar), Lars Warren Ericson (Lean 4).
-/

/-!
# Intervals

1–1 Lean 4 translation of Mizar article `XXREAL_1` (`vendor/mml/xxreal_1.miz`).
Proves the extended-real Dedekind completeness scheme `sch_Conti`, defines the
four interval constructors `[.r,s.]`, `[.r,s.[`, `].r,s.]`, `].r,s.[`
(`def1`–`def4`), proves their `ext-real-membered`, `real-membered`, `empty`,
and `non empty` cluster registrations, and proves all 428 theorems (`th1`–`th428`,
0 canceled).
-/

@[expose] public section

universe u

open TarskiSet TARSKI XXREAL_0 XREAL_0

local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

namespace XXREAL_1

/-- Separation helper `{x ∈ A | P x}` via `XBOOLE_0.sch_separation`. -/
noncomputable def sepSet (A : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation A P)

theorem sepSet_iff (A : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) (x : TarskiSet.{u}) :
    x ∈ sepSet A P ↔ x ∈ A ∧ P x :=
  Classical.choose_spec (XBOOLE_0.sch_separation A P) x

/-! ## Order & density helpers on `ExtREAL` -/

private theorem real_isExtReal {x : TarskiSet.{u}} (hx : isReal x) : isExtReal x :=
  NUMBERS.th31 x hx

private theorem le_refl' {x : TarskiSet.{u}} (hx : isExtReal x) : x ≤ᵉ x :=
  XXREAL_0.le_refl hx

private theorem le_trans' {a b c : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b)
    (hc : isExtReal c) (hab : a ≤ᵉ b) (hbc : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 ha hb hc hab hbc

private theorem le_antisymm' {a b : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b)
    (hab : a ≤ᵉ b) (hba : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 ha hb hab hba

private theorem lt_irrefl' {a : TarskiSet.{u}} (h : a <ᵉ a) : False := h.2 rfl

private theorem not_lt_of_le' {a b : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b)
    (hab : a ≤ᵉ b) (hba : b <ᵉ a) : False :=
  hba.2 (le_antisymm' hb ha hba.1 hab)

private theorem le_of_not_lt' {a b : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b)
    (h : ¬ (b <ᵉ a)) : a ≤ᵉ b := by
  rcases XXREAL_0.le_connected ha hb with h1 | h2
  · exact h1
  · by_cases heq : b = a
    · exact heq.symm ▸ le_refl' ha
    · exact (h ⟨h2, heq⟩).elim

private theorem lt_of_not_le' {a b : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b)
    (h : ¬ (b ≤ᵉ a)) : a <ᵉ b := by
  rcases XXREAL_0.le_connected ha hb with h1 | h2
  · exact ⟨h1, fun heq => h (heq ▸ le_refl' ha)⟩
  · exact (h h2).elim

private theorem le_lt_trans' {a b c : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b)
    (hc : isExtReal c) (hab : a ≤ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans' ha hb hc hab hbc.1, fun heq => hbc.2 (le_antisymm' hb hc hbc.1 (heq ▸ hab))⟩

private theorem lt_le_trans' {a b c : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b)
    (hc : isExtReal c) (hab : a <ᵉ b) (hbc : b ≤ᵉ c) : a <ᵉ c :=
  ⟨le_trans' ha hb hc hab.1 hbc, fun heq => hab.2 (le_antisymm' ha hb hab.1 (heq ▸ hbc))⟩

private theorem lt_trans' {a b c : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b)
    (hc : isExtReal c) (hab : a <ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  lt_le_trans' ha hb hc hab hbc.1

private theorem le_iff_lt_or_eq' {a b : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b) :
    a ≤ᵉ b ↔ a <ᵉ b ∨ a = b := by
  constructor
  · intro h; by_cases heq : a = b
    · exact Or.inr heq
    · exact Or.inl ⟨h, heq⟩
  · rintro (h | rfl)
    · exact h.1
    · exact le_refl' ha

private theorem extReal_dense {p q : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hpq : p <ᵉ q) : ∃ t : TarskiSet.{u}, isReal t ∧ p <ᵉ t ∧ t <ᵉ q := by
  rcases XXREAL_0.th14 hp with hpR | rfl | rfl
  · rcases XXREAL_0.th14 hq with hqR | rfl | rfl
    · exact XREAL_1.th5 hpR hqR hpq
    · obtain ⟨t, ht, hpt⟩ := XREAL_1.th1 hpR
      exact ⟨t, ht, hpt, XXREAL_0.th9 ht⟩
    · exact (not_lt_of_le' XXREAL_0.negInfty_isExtReal hp (XXREAL_0.th5 p) hpq).elim
  · exact (not_lt_of_le' hq XXREAL_0.posInfty_isExtReal (XXREAL_0.th3 q) hpq).elim
  · rcases XXREAL_0.th14 hq with hqR | rfl | rfl
    · obtain ⟨t, ht, htq⟩ := XREAL_1.th2 hqR
      exact ⟨t, ht, XXREAL_0.th12 ht, htq⟩
    · exact ⟨∅, NUMBERS.th19 ∅ ((ORDINAL1.def12 ∅).mp ORDINAL1.empty_isNatural),
        XXREAL_0.th12 (NUMBERS.th19 ∅ ((ORDINAL1.def12 ∅).mp ORDINAL1.empty_isNatural)),
        XXREAL_0.th9 (NUMBERS.th19 ∅ ((ORDINAL1.def12 ∅).mp ORDINAL1.empty_isNatural))⟩
    · exact (lt_irrefl' hpq).elim

private theorem max_isExtReal {a b : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b) :
    isExtReal (XXREAL_0.max a b) := by
  rcases XXREAL_0.th16 a b with h | h <;> rw [h] <;> assumption

private theorem min_isExtReal {a b : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b) :
    isExtReal (XXREAL_0.min a b) := by
  rcases XXREAL_0.th15 a b with h | h <;> rw [h] <;> assumption

private theorem max_le_iff {a b c : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b)
    (hc : isExtReal c) : XXREAL_0.max a b ≤ᵉ c ↔ a ≤ᵉ c ∧ b ≤ᵉ c :=
  ⟨fun h => ⟨XXREAL_0.th30 hc ha hb h,
    XXREAL_0.th30 hc hb ha (XXREAL_0.max_comm ha hb ▸ h)⟩,
   fun ⟨h1, h2⟩ => XXREAL_0.th28 h1 h2⟩

private theorem max_lt_iff {a b c : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b)
    (hc : isExtReal c) : XXREAL_0.max a b <ᵉ c ↔ a <ᵉ c ∧ b <ᵉ c := by
  constructor
  · intro h
    exact ⟨le_lt_trans' ha (max_isExtReal ha hb) hc (XXREAL_0.th25 ha hb) h,
           le_lt_trans' hb (max_isExtReal ha hb) hc (XXREAL_0.max_comm ha hb ▸ XXREAL_0.th25 hb ha) h⟩
  · rintro ⟨h1, h2⟩; exact XXREAL_0.th29 h1 h2

private theorem le_min_iff {a b c : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b)
    (hc : isExtReal c) : a ≤ᵉ XXREAL_0.min b c ↔ a ≤ᵉ b ∧ a ≤ᵉ c := by
  constructor
  · intro h
    exact ⟨le_trans' ha (min_isExtReal hb hc) hb h (XXREAL_0.th17 hb hc),
           le_trans' ha (min_isExtReal hb hc) hc h (XXREAL_0.min_comm hb hc ▸ XXREAL_0.th17 hc hb)⟩
  · rintro ⟨h1, h2⟩; exact XXREAL_0.th20 h1 h2

private theorem lt_min_iff {a b c : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b)
    (hc : isExtReal c) : a <ᵉ XXREAL_0.min b c ↔ a <ᵉ b ∧ a <ᵉ c := by
  constructor
  · intro h
    exact ⟨lt_le_trans' ha (min_isExtReal hb hc) hb h (XXREAL_0.th17 hb hc),
           lt_le_trans' ha (min_isExtReal hb hc) hc h (XXREAL_0.min_comm hb hc ▸ XXREAL_0.th17 hc hb)⟩
  · rintro ⟨h1, h2⟩; exact XXREAL_0.th21 h1 h2

/-! ## Dedekind completeness scheme on `ExtREAL` (`XXREAL_1:sch Conti`) -/

/-- `XXREAL_1:sch Conti`: Dedekind completeness for predicates `P, Q` on `ExtREAL`. -/
theorem sch_Conti (P Q : TarskiSet.{u} → Prop)
    (hPQ : ∀ r s, isExtReal r → isExtReal s → P r → Q s → r ≤ᵉ s) :
    ∃ s, isExtReal s ∧ (∀ r, isExtReal r → P r → r ≤ᵉ s) ∧ (∀ r, isExtReal r → Q r → s ≤ᵉ r) := by
  let A := sepSet NUMBERS.ExtREAL P
  let B := sepSet NUMBERS.ExtREAL Q
  let X := A ∩ NUMBERS.REAL
  let Y := B ∩ NUMBERS.REAL
  by_cases hX : X = ∅
  · by_cases hpi : XXREAL_0.posInfty ∈ A
    · refine ⟨XXREAL_0.posInfty, XXREAL_0.posInfty_isExtReal,
        fun r _ _ => XXREAL_0.th3 r, fun r hr hQr => ?_⟩
      exact hPQ XXREAL_0.posInfty r XXREAL_0.posInfty_isExtReal hr
        ((sepSet_iff _ _ _).mp hpi).2 hQr
    · refine ⟨XXREAL_0.negInfty, XXREAL_0.negInfty_isExtReal,
        fun r hr hPr => ?_, fun r _ _ => XXREAL_0.th5 r⟩
      have hrA : r ∈ A := (sepSet_iff _ _ _).mpr ⟨hr, hPr⟩
      rcases XXREAL_0.th14 hr with hrR | rfl | rfl
      · exfalso
        have hrX : r ∈ X := (XBOOLE_0.def4 _ _ _).mpr ⟨hrA, hrR⟩
        exact (XBOOLE_0.empty_iff r).mp (hX ▸ hrX)
      · exact (hpi hrA).elim
      · exact le_refl' XXREAL_0.negInfty_isExtReal
  · by_cases hY : Y = ∅
    · by_cases hni : XXREAL_0.negInfty ∈ B
      · refine ⟨XXREAL_0.negInfty, XXREAL_0.negInfty_isExtReal,
          fun r hr hPr => ?_, fun r _ _ => XXREAL_0.th5 r⟩
        exact hPQ r XXREAL_0.negInfty hr XXREAL_0.negInfty_isExtReal hPr
          ((sepSet_iff _ _ _).mp hni).2
      · refine ⟨XXREAL_0.posInfty, XXREAL_0.posInfty_isExtReal,
          fun r _ _ => XXREAL_0.th3 r, fun r hr hQr => ?_⟩
        have hrB : r ∈ B := (sepSet_iff _ _ _).mpr ⟨hr, hQr⟩
        rcases XXREAL_0.th14 hr with hrR | rfl | rfl
        · exfalso
          have hrY : r ∈ Y := (XBOOLE_0.def4 _ _ _).mpr ⟨hrB, hrR⟩
          exact (XBOOLE_0.empty_iff r).mp (hY ▸ hrY)
        · exact le_refl' XXREAL_0.posInfty_isExtReal
        · exact (hni hrB).elim
    · have hXsub : X ⊆ NUMBERS.REAL := fun _ hx => ((XBOOLE_0.def4 _ _ _).mp hx).2
      have hYsub : Y ⊆ NUMBERS.REAL := fun _ hy => ((XBOOLE_0.def4 _ _ _).mp hy).2
      have hXYle : ∀ x y, x ∈ X → y ∈ Y → x ≤ᵉ y := by
        intro x y hx hy
        have hxA := ((XBOOLE_0.def4 _ _ _).mp hx).1
        have hyB := ((XBOOLE_0.def4 _ _ _).mp hy).1
        exact hPQ x y ((sepSet_iff _ _ _).mp hxA).1 ((sepSet_iff _ _ _).mp hyB).1
          ((sepSet_iff _ _ _).mp hxA).2 ((sepSet_iff _ _ _).mp hyB).2
      obtain ⟨s, hsR, hs⟩ := AXIOMS.th1 hXsub hYsub hXYle
      obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hX
      obtain ⟨y0, hy0⟩ := XBOOLE_0.th7 hY
      have hx0A := ((XBOOLE_0.def4 _ _ _).mp hx0).1
      have hy0B := ((XBOOLE_0.def4 _ _ _).mp hy0).1
      have hx0R := ((XBOOLE_0.def4 _ _ _).mp hx0).2
      have hy0R := ((XBOOLE_0.def4 _ _ _).mp hy0).2
      refine ⟨s, real_isExtReal hsR, fun r hr hPr => ?_, fun r hr hQr => ?_⟩
      · have hry0 : r ≤ᵉ y0 :=
          hPQ r y0 hr (real_isExtReal hy0R) hPr ((sepSet_iff _ _ _).mp hy0B).2
        rcases XXREAL_0.th13 hy0R hr hry0 with hrR | rfl
        · exact (hs r y0 ((XBOOLE_0.def4 _ _ _).mpr ⟨(sepSet_iff _ _ _).mpr ⟨hr, hPr⟩, hrR⟩) hy0).1
        · exact XXREAL_0.th5 s
      · have hx0r : x0 ≤ᵉ r :=
          hPQ x0 r (real_isExtReal hx0R) hr ((sepSet_iff _ _ _).mp hx0A).2 hQr
        rcases XXREAL_0.th10 hx0R hr hx0r with hrR | rfl
        · exact (hs x0 r hx0 ((XBOOLE_0.def4 _ _ _).mpr ⟨(sepSet_iff _ _ _).mpr ⟨hr, hQr⟩, hrR⟩)).2
        · exact XXREAL_0.th3 s

/-! ## Interval definitions `def1`–`def4` -/

/-- `XXREAL_1:def 1` — closed interval `[.r,s.]`. -/
noncomputable def closedInt (r s : TarskiSet.{u}) : TarskiSet.{u} :=
  sepSet NUMBERS.ExtREAL (fun a => r ≤ᵉ a ∧ a ≤ᵉ s)

/-- `XXREAL_1:def 2` — right-half-open interval `[.r,s.[`. -/
noncomputable def halfOpenR (r s : TarskiSet.{u}) : TarskiSet.{u} :=
  sepSet NUMBERS.ExtREAL (fun a => r ≤ᵉ a ∧ a <ᵉ s)

/-- `XXREAL_1:def 3` — left-half-open interval `].r,s.]`. -/
noncomputable def halfOpenL (r s : TarskiSet.{u}) : TarskiSet.{u} :=
  sepSet NUMBERS.ExtREAL (fun a => r <ᵉ a ∧ a ≤ᵉ s)

/-- `XXREAL_1:def 4` — open interval `].r,s.[`. -/
noncomputable def openInt (r s : TarskiSet.{u}) : TarskiSet.{u} :=
  sepSet NUMBERS.ExtREAL (fun a => r <ᵉ a ∧ a <ᵉ s)

theorem def1 (r s : TarskiSet.{u}) :
    closedInt r s = sepSet NUMBERS.ExtREAL (fun a => r ≤ᵉ a ∧ a ≤ᵉ s) := rfl
theorem def2 (r s : TarskiSet.{u}) :
    halfOpenR r s = sepSet NUMBERS.ExtREAL (fun a => r ≤ᵉ a ∧ a <ᵉ s) := rfl
theorem def3 (r s : TarskiSet.{u}) :
    halfOpenL r s = sepSet NUMBERS.ExtREAL (fun a => r <ᵉ a ∧ a ≤ᵉ s) := rfl
theorem def4 (r s : TarskiSet.{u}) :
    openInt r s = sepSet NUMBERS.ExtREAL (fun a => r <ᵉ a ∧ a <ᵉ s) := rfl

/-! ## Membership characterizations `th1`–`th4` & `ext-real-membered` registrations -/

/-- `XXREAL_1:1`: `t ∈ [.r,s.] ↔ r ≤ t ∧ t ≤ s`. -/
theorem th1 {r s t : TarskiSet.{u}} (ht : isExtReal t) :
    t ∈ closedInt r s ↔ r ≤ᵉ t ∧ t ≤ᵉ s :=
  ⟨fun h => ((sepSet_iff _ _ _).mp h).2, fun h => (sepSet_iff _ _ _).mpr ⟨ht, h⟩⟩

/-- `XXREAL_1:2`: `t ∈ ].r,s.] ↔ r < t ∧ t ≤ s`. -/
theorem th2 {r s t : TarskiSet.{u}} (ht : isExtReal t) :
    t ∈ halfOpenL r s ↔ r <ᵉ t ∧ t ≤ᵉ s :=
  ⟨fun h => ((sepSet_iff _ _ _).mp h).2, fun h => (sepSet_iff _ _ _).mpr ⟨ht, h⟩⟩

/-- `XXREAL_1:3`: `t ∈ [.r,s.[ ↔ r ≤ t ∧ t < s`. -/
theorem th3 {r s t : TarskiSet.{u}} (ht : isExtReal t) :
    t ∈ halfOpenR r s ↔ r ≤ᵉ t ∧ t <ᵉ s :=
  ⟨fun h => ((sepSet_iff _ _ _).mp h).2, fun h => (sepSet_iff _ _ _).mpr ⟨ht, h⟩⟩

/-- `XXREAL_1:4`: `t ∈ ].r,s.[ ↔ r < t ∧ t < s`. -/
theorem th4 {r s t : TarskiSet.{u}} (ht : isExtReal t) :
    t ∈ openInt r s ↔ r <ᵉ t ∧ t <ᵉ s :=
  ⟨fun h => ((sepSet_iff _ _ _).mp h).2, fun h => (sepSet_iff _ _ _).mpr ⟨ht, h⟩⟩

theorem closedInt_isExtRealMembered (r s : TarskiSet.{u}) :
    MEMBERED.isExtRealMembered (closedInt r s) :=
  fun _ hx => ((sepSet_iff _ _ _).mp hx).1

theorem halfOpenR_isExtRealMembered (r s : TarskiSet.{u}) :
    MEMBERED.isExtRealMembered (halfOpenR r s) :=
  fun _ hx => ((sepSet_iff _ _ _).mp hx).1

theorem halfOpenL_isExtRealMembered (r s : TarskiSet.{u}) :
    MEMBERED.isExtRealMembered (halfOpenL r s) :=
  fun _ hx => ((sepSet_iff _ _ _).mp hx).1

theorem openInt_isExtRealMembered (r s : TarskiSet.{u}) :
    MEMBERED.isExtRealMembered (openInt r s) :=
  fun _ hx => ((sepSet_iff _ _ _).mp hx).1

private theorem mem_closedInt_iff {r s x : TarskiSet.{u}} :
    x ∈ closedInt r s ↔ isExtReal x ∧ r ≤ᵉ x ∧ x ≤ᵉ s :=
  sepSet_iff _ _ _
private theorem mem_halfOpenR_iff {r s x : TarskiSet.{u}} :
    x ∈ halfOpenR r s ↔ isExtReal x ∧ r ≤ᵉ x ∧ x <ᵉ s :=
  sepSet_iff _ _ _
private theorem mem_halfOpenL_iff {r s x : TarskiSet.{u}} :
    x ∈ halfOpenL r s ↔ isExtReal x ∧ r <ᵉ x ∧ x ≤ᵉ s :=
  sepSet_iff _ _ _
private theorem mem_openInt_iff {r s x : TarskiSet.{u}} :
    x ∈ openInt r s ↔ isExtReal x ∧ r <ᵉ x ∧ x <ᵉ s :=
  sepSet_iff _ _ _

private theorem eq_empty_of_no_extReal {A : TarskiSet.{u}}
    (hA : ∀ x, x ∈ A → False) : A = ∅ :=
  TARSKI.th1 fun x => ⟨fun hx => (hA x hx).elim, fun hx => ((XBOOLE_0.empty_iff x).mp hx).elim⟩

private theorem extReal_set_eq {A B : TarskiSet.{u}}
    (hA : ∀ x, x ∈ A → isExtReal x) (hB : ∀ x, x ∈ B → isExtReal x)
    (h : ∀ x, isExtReal x → (x ∈ A ↔ x ∈ B)) : A = B :=
  TARSKI.th1 fun x => ⟨fun hx => (h x (hA x hx)).mp hx, fun hx => (h x (hB x hx)).mpr hx⟩

/-! ## Elementwise decomposition `th5`–`th16` -/

theorem th5 {p q x : TarskiSet.{u}} (hx : x ∈ closedInt p q) :
    x ∈ openInt p q ∨ x = p ∨ x = q := by
  obtain ⟨hxE, hpx, hxq⟩ := mem_closedInt_iff.mp hx
  by_cases h1 : x = p; · exact Or.inr (Or.inl h1)
  by_cases h2 : x = q; · exact Or.inr (Or.inr h2)
  exact Or.inl (mem_openInt_iff.mpr ⟨hxE, ⟨hpx, Ne.symm h1⟩, ⟨hxq, h2⟩⟩)

theorem th6 {p q x : TarskiSet.{u}} (hx : x ∈ closedInt p q) :
    x ∈ halfOpenL p q ∨ x = p := by
  obtain ⟨hxE, hpx, hxq⟩ := mem_closedInt_iff.mp hx
  by_cases h1 : x = p
  · exact Or.inr h1
  · exact Or.inl (mem_halfOpenL_iff.mpr ⟨hxE, ⟨hpx, Ne.symm h1⟩, hxq⟩)

theorem th7 {p q x : TarskiSet.{u}} (hx : x ∈ closedInt p q) :
    x ∈ halfOpenR p q ∨ x = q := by
  obtain ⟨hxE, hpx, hxq⟩ := mem_closedInt_iff.mp hx
  by_cases h2 : x = q
  · exact Or.inr h2
  · exact Or.inl (mem_halfOpenR_iff.mpr ⟨hxE, hpx, ⟨hxq, h2⟩⟩)

theorem th8 {p q x : TarskiSet.{u}} (hx : x ∈ halfOpenR p q) :
    x ∈ openInt p q ∨ x = p := by
  obtain ⟨hxE, hpx, hxq⟩ := mem_halfOpenR_iff.mp hx
  by_cases h1 : x = p
  · exact Or.inr h1
  · exact Or.inl (mem_openInt_iff.mpr ⟨hxE, ⟨hpx, Ne.symm h1⟩, hxq⟩)

theorem th9 {p q x : TarskiSet.{u}} (hx : x ∈ halfOpenL p q) :
    x ∈ openInt p q ∨ x = q := by
  obtain ⟨hxE, hpx, hxq⟩ := mem_halfOpenL_iff.mp hx
  by_cases h2 : x = q
  · exact Or.inr h2
  · exact Or.inl (mem_openInt_iff.mpr ⟨hxE, hpx, ⟨hxq, h2⟩⟩)

theorem th10 {p q x : TarskiSet.{u}} (hx : x ∈ halfOpenR p q) :
    (x ∈ halfOpenL p q ∧ x ≠ q) ∨ x = p := by
  obtain ⟨hxE, hpx, hxq⟩ := mem_halfOpenR_iff.mp hx
  by_cases h1 : x = p
  · exact Or.inr h1
  · exact Or.inl ⟨mem_halfOpenL_iff.mpr ⟨hxE, ⟨hpx, Ne.symm h1⟩, hxq.1⟩, hxq.2⟩

theorem th11 {p q x : TarskiSet.{u}} (hx : x ∈ halfOpenL p q) :
    (x ∈ halfOpenR p q ∧ x ≠ p) ∨ x = q := by
  obtain ⟨hxE, hpx, hxq⟩ := mem_halfOpenL_iff.mp hx
  by_cases h2 : x = q
  · exact Or.inr h2
  · exact Or.inl ⟨mem_halfOpenR_iff.mpr ⟨hxE, hpx.1, ⟨hxq, h2⟩⟩, Ne.symm hpx.2⟩

theorem th12 {p q x : TarskiSet.{u}} (hx : x ∈ halfOpenL p q) :
    x ∈ closedInt p q ∧ x ≠ p := by
  obtain ⟨hxE, hpx, hxq⟩ := mem_halfOpenL_iff.mp hx
  exact ⟨mem_closedInt_iff.mpr ⟨hxE, hpx.1, hxq⟩, Ne.symm hpx.2⟩

theorem th13 {p q x : TarskiSet.{u}} (hx : x ∈ halfOpenR p q) :
    x ∈ closedInt p q ∧ x ≠ q := by
  obtain ⟨hxE, hpx, hxq⟩ := mem_halfOpenR_iff.mp hx
  exact ⟨mem_closedInt_iff.mpr ⟨hxE, hpx, hxq.1⟩, hxq.2⟩

theorem th14 {p q x : TarskiSet.{u}} (hx : x ∈ openInt p q) :
    x ∈ halfOpenR p q ∧ x ≠ p := by
  obtain ⟨hxE, hpx, hxq⟩ := mem_openInt_iff.mp hx
  exact ⟨mem_halfOpenR_iff.mpr ⟨hxE, hpx.1, hxq⟩, Ne.symm hpx.2⟩

theorem th15 {p q x : TarskiSet.{u}} (hx : x ∈ openInt p q) :
    x ∈ halfOpenL p q ∧ x ≠ q := by
  obtain ⟨hxE, hpx, hxq⟩ := mem_openInt_iff.mp hx
  exact ⟨mem_halfOpenL_iff.mpr ⟨hxE, hpx, hxq.1⟩, hxq.2⟩

theorem th16 {p q x : TarskiSet.{u}} (hx : x ∈ openInt p q) :
    x ∈ closedInt p q ∧ x ≠ p ∧ x ≠ q := by
  obtain ⟨hxE, hpx, hxq⟩ := mem_openInt_iff.mp hx
  exact ⟨mem_closedInt_iff.mpr ⟨hxE, hpx.1, hxq.1⟩, Ne.symm hpx.2, hxq.2⟩

/-! ## Degenerate intervals `th17`–`th20` & emptiness registrations -/

theorem th17 {r : TarskiSet.{u}} (hr : isExtReal r) : closedInt r r = TARSKI.singleton r := by
  refine TARSKI.th1 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨hxE, h1, h2⟩ := mem_closedInt_iff.mp hx
    exact (TARSKI.def1 _ _).mpr (le_antisymm' hxE hr h2 h1)
  · rw [(TARSKI.def1 _ _).mp hx]
    exact mem_closedInt_iff.mpr ⟨hr, le_refl' hr, le_refl' hr⟩

theorem th18 {r : TarskiSet.{u}} (hr : isExtReal r) : halfOpenR r r = ∅ :=
  eq_empty_of_no_extReal fun x hx => by
    obtain ⟨hxE, h1, h2⟩ := mem_halfOpenR_iff.mp hx
    exact not_lt_of_le' hr hxE h1 h2

theorem th19 {r : TarskiSet.{u}} (hr : isExtReal r) : halfOpenL r r = ∅ :=
  eq_empty_of_no_extReal fun x hx => by
    obtain ⟨hxE, h1, h2⟩ := mem_halfOpenL_iff.mp hx
    exact not_lt_of_le' hxE hr h2 h1

theorem th20 {r : TarskiSet.{u}} (hr : isExtReal r) : openInt r r = ∅ :=
  eq_empty_of_no_extReal fun x hx => by
    obtain ⟨hxE, h1, h2⟩ := mem_openInt_iff.mp hx
    exact not_lt_of_le' hr hxE h1.1 h2

theorem closedInt_self_nonempty {r : TarskiSet.{u}} (hr : isExtReal r) :
    ¬ XBOOLE_0.isEmpty (closedInt r r) :=
  fun he => (XBOOLE_0.empty_iff r).mp (XBOOLE_0.empty_eq he ▸ mem_closedInt_iff.mpr ⟨hr, le_refl' hr, le_refl' hr⟩)

theorem halfOpenR_self_empty {r : TarskiSet.{u}} (hr : isExtReal r) :
    XBOOLE_0.isEmpty (halfOpenR r r) := th18 hr ▸ XBOOLE_0.emptySet_isEmpty

theorem halfOpenL_self_empty {r : TarskiSet.{u}} (hr : isExtReal r) :
    XBOOLE_0.isEmpty (halfOpenL r r) := th19 hr ▸ XBOOLE_0.emptySet_isEmpty

theorem openInt_self_empty {r : TarskiSet.{u}} (hr : isExtReal r) :
    XBOOLE_0.isEmpty (openInt r r) := th20 hr ▸ XBOOLE_0.emptySet_isEmpty

/-! ## Basic inclusions `th21`–`th25` -/

theorem th21 (p q : TarskiSet.{u}) : openInt p q ⊆ halfOpenL p q := fun _ hx => (th15 hx).1
theorem th22 (p q : TarskiSet.{u}) : openInt p q ⊆ halfOpenR p q := fun _ hx => (th14 hx).1
theorem th23 (p q : TarskiSet.{u}) : halfOpenL p q ⊆ closedInt p q := fun _ hx => (th12 hx).1
theorem th24 (p q : TarskiSet.{u}) : halfOpenR p q ⊆ closedInt p q := fun _ hx => (th13 hx).1
theorem th25 (p q : TarskiSet.{u}) : openInt p q ⊆ closedInt p q := fun _ hx => (th16 hx).1

/-! ## Empty reversed intervals `th26`–`th29` & nonemptiness `th30`–`th33` -/

theorem th26 {p q : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (h : p ≤ᵉ q) :
    halfOpenL q p = ∅ :=
  eq_empty_of_no_extReal fun x hx => by
    obtain ⟨hxE, h1, h2⟩ := mem_halfOpenL_iff.mp hx
    exact not_lt_of_le' hp hq h (lt_le_trans' hq hxE hp h1 h2)

theorem th27 {p q : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (h : p ≤ᵉ q) :
    halfOpenR q p = ∅ :=
  eq_empty_of_no_extReal fun x hx => by
    obtain ⟨hxE, h1, h2⟩ := mem_halfOpenR_iff.mp hx
    exact not_lt_of_le' hp hq h (le_lt_trans' hq hxE hp h1 h2)

theorem th28 {p q : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (h : p ≤ᵉ q) :
    openInt q p = ∅ :=
  eq_empty_of_no_extReal fun x hx => by
    obtain ⟨hxE, h1, h2⟩ := mem_openInt_iff.mp hx
    exact not_lt_of_le' hp hq h (lt_trans' hq hxE hp h1 h2)

theorem th29 {p q : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (h : p <ᵉ q) :
    closedInt q p = ∅ :=
  eq_empty_of_no_extReal fun x hx => by
    obtain ⟨hxE, h1, h2⟩ := mem_closedInt_iff.mp hx
    exact not_lt_of_le' hq hp (le_trans' hq hxE hp h1 h2) h

theorem th30 {r s : TarskiSet.{u}} (hr : isExtReal r) (_hs : isExtReal s) (h : r ≤ᵉ s) :
    ¬ XBOOLE_0.isEmpty (closedInt r s) :=
  fun he => (XBOOLE_0.empty_iff r).mp (XBOOLE_0.empty_eq he ▸ mem_closedInt_iff.mpr ⟨hr, le_refl' hr, h⟩)

theorem th31 {p q : TarskiSet.{u}} (hp : isExtReal p) (_hq : isExtReal q) (h : p <ᵉ q) :
    ¬ XBOOLE_0.isEmpty (halfOpenR p q) :=
  fun he => (XBOOLE_0.empty_iff p).mp (XBOOLE_0.empty_eq he ▸ mem_halfOpenR_iff.mpr ⟨hp, le_refl' hp, h⟩)

theorem th32 {p q : TarskiSet.{u}} (_hp : isExtReal p) (hq : isExtReal q) (h : p <ᵉ q) :
    ¬ XBOOLE_0.isEmpty (halfOpenL p q) :=
  fun he => (XBOOLE_0.empty_iff q).mp (XBOOLE_0.empty_eq he ▸ mem_halfOpenL_iff.mpr ⟨hq, h, le_refl' hq⟩)

theorem th33 {p q : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (h : p <ᵉ q) :
    ¬ XBOOLE_0.isEmpty (openInt p q) := by
  obtain ⟨t, htR, hpt, htq⟩ := extReal_dense hp hq h
  exact fun he => (XBOOLE_0.empty_iff t).mp
    (XBOOLE_0.empty_eq he ▸ mem_openInt_iff.mpr ⟨real_isExtReal htR, hpt, htq⟩)

/-! ## Monotonicity of interval inclusion `th34`–`th49` -/

theorem th34 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ r) (h2 : s ≤ᵉ q) :
    closedInt r s ⊆ closedInt p q := fun x hx => by
  obtain ⟨hxE, hrx, hxs⟩ := mem_closedInt_iff.mp hx
  exact mem_closedInt_iff.mpr ⟨hxE, le_trans' hp hr hxE h1 hrx, le_trans' hxE hs hq hxs h2⟩

theorem th35 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ r) (h2 : s ≤ᵉ q) :
    halfOpenR r s ⊆ closedInt p q := fun _ hx => th34 hp hq hr hs h1 h2 _ (th24 r s _ hx)

theorem th36 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ r) (h2 : s ≤ᵉ q) :
    halfOpenL r s ⊆ closedInt p q := fun _ hx => th34 hp hq hr hs h1 h2 _ (th23 r s _ hx)

theorem th37 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ r) (h2 : s ≤ᵉ q) :
    openInt r s ⊆ closedInt p q := fun _ hx => th34 hp hq hr hs h1 h2 _ (th25 r s _ hx)

theorem th38 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ r) (h2 : s ≤ᵉ q) :
    halfOpenR r s ⊆ halfOpenR p q := fun x hx => by
  obtain ⟨hxE, hrx, hxs⟩ := mem_halfOpenR_iff.mp hx
  exact mem_halfOpenR_iff.mpr ⟨hxE, le_trans' hp hr hxE h1 hrx, lt_le_trans' hxE hs hq hxs h2⟩

theorem th39 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p <ᵉ r) (h2 : s ≤ᵉ q) :
    closedInt r s ⊆ halfOpenL p q := fun x hx => by
  obtain ⟨hxE, hrx, hxs⟩ := mem_closedInt_iff.mp hx
  exact mem_halfOpenL_iff.mpr ⟨hxE, lt_le_trans' hp hr hxE h1 hrx, le_trans' hxE hs hq hxs h2⟩

theorem th40 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p <ᵉ r) (h2 : s ≤ᵉ q) :
    halfOpenR r s ⊆ halfOpenL p q := fun _ hx => th39 hp hq hr hs h1 h2 _ (th24 r s _ hx)

theorem th41 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ r) (h2 : s ≤ᵉ q) :
    openInt r s ⊆ halfOpenL p q := fun x hx => by
  obtain ⟨hxE, hrx, hxs⟩ := mem_openInt_iff.mp hx
  exact mem_halfOpenL_iff.mpr ⟨hxE, le_lt_trans' hp hr hxE h1 hrx, le_trans' hxE hs hq hxs.1 h2⟩

theorem th42 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ r) (h2 : s ≤ᵉ q) :
    halfOpenL r s ⊆ halfOpenL p q := fun x hx => by
  obtain ⟨hxE, hrx, hxs⟩ := mem_halfOpenL_iff.mp hx
  exact mem_halfOpenL_iff.mpr ⟨hxE, le_lt_trans' hp hr hxE h1 hrx, le_trans' hxE hs hq hxs h2⟩

theorem th43 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ r) (h2 : s <ᵉ q) :
    closedInt r s ⊆ halfOpenR p q := fun x hx => by
  obtain ⟨hxE, hrx, hxs⟩ := mem_closedInt_iff.mp hx
  exact mem_halfOpenR_iff.mpr ⟨hxE, le_trans' hp hr hxE h1 hrx, le_lt_trans' hxE hs hq hxs h2⟩

theorem th44 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ r) (h2 : s <ᵉ q) :
    halfOpenL r s ⊆ halfOpenR p q := fun _ hx => th43 hp hq hr hs h1 h2 _ (th23 r s _ hx)

theorem th45 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ r) (h2 : s ≤ᵉ q) :
    openInt r s ⊆ halfOpenR p q := fun x hx => by
  obtain ⟨hxE, hrx, hxs⟩ := mem_openInt_iff.mp hx
  exact mem_halfOpenR_iff.mpr ⟨hxE, le_trans' hp hr hxE h1 hrx.1, lt_le_trans' hxE hs hq hxs h2⟩

theorem th46 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ r) (h2 : s ≤ᵉ q) :
    openInt r s ⊆ openInt p q := fun x hx => by
  obtain ⟨hxE, hrx, hxs⟩ := mem_openInt_iff.mp hx
  exact mem_openInt_iff.mpr ⟨hxE, le_lt_trans' hp hr hxE h1 hrx, lt_le_trans' hxE hs hq hxs h2⟩

theorem th47 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p <ᵉ r) (h2 : s <ᵉ q) :
    closedInt r s ⊆ openInt p q := fun x hx => by
  obtain ⟨hxE, hrx, hxs⟩ := mem_closedInt_iff.mp hx
  exact mem_openInt_iff.mpr ⟨hxE, lt_le_trans' hp hr hxE h1 hrx, le_lt_trans' hxE hs hq hxs h2⟩

theorem th48 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p <ᵉ r) (h2 : s ≤ᵉ q) :
    halfOpenR r s ⊆ openInt p q := fun x hx => by
  obtain ⟨hxE, hrx, hxs⟩ := mem_halfOpenR_iff.mp hx
  exact mem_openInt_iff.mpr ⟨hxE, lt_le_trans' hp hr hxE h1 hrx, lt_le_trans' hxE hs hq hxs h2⟩

theorem th49 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ r) (h2 : s <ᵉ q) :
    halfOpenL r s ⊆ openInt p q := fun x hx => by
  obtain ⟨hxE, hrx, hxs⟩ := mem_halfOpenL_iff.mp hx
  exact mem_openInt_iff.mpr ⟨hxE, le_lt_trans' hp hr hxE h1 hrx, le_lt_trans' hxE hs hq hxs h2⟩

/-! ## Converse inclusion theorems `th50`–`th65` -/

theorem th50 {p q r s : TarskiSet.{u}} (_hp : isExtReal p) (_hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r ≤ᵉ s) (hsub : closedInt r s ⊆ closedInt p q) :
    p ≤ᵉ r ∧ s ≤ᵉ q :=
  ⟨(mem_closedInt_iff.mp (hsub r (mem_closedInt_iff.mpr ⟨hr, le_refl' hr, hrs⟩))).2.1,
   (mem_closedInt_iff.mp (hsub s (mem_closedInt_iff.mpr ⟨hs, hrs, le_refl' hs⟩))).2.2⟩

theorem th51 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r <ᵉ s) (hsub : openInt r s ⊆ closedInt p q) :
    p ≤ᵉ r ∧ s ≤ᵉ q := by
  constructor
  · apply le_of_not_lt' hp hr; intro hrp
    have hm : r <ᵉ XXREAL_0.min p s := (lt_min_iff hr hp hs).mpr ⟨hrp, hrs⟩
    obtain ⟨t, htR, hrt, htm⟩ := extReal_dense hr (min_isExtReal hp hs) hm
    obtain ⟨htp, hts⟩ := (lt_min_iff (real_isExtReal htR) hp hs).mp htm
    have hpt := (mem_closedInt_iff.mp (hsub t (mem_openInt_iff.mpr ⟨real_isExtReal htR, hrt, hts⟩))).2.1
    exact not_lt_of_le' hp (real_isExtReal htR) hpt htp
  · apply le_of_not_lt' hs hq; intro hqs
    have hm : XXREAL_0.max r q <ᵉ s := (max_lt_iff hr hq hs).mpr ⟨hrs, hqs⟩
    obtain ⟨t, htR, hmt, hts⟩ := extReal_dense (max_isExtReal hr hq) hs hm
    have hrt : r <ᵉ t := le_lt_trans' hr (max_isExtReal hr hq) (real_isExtReal htR) (XXREAL_0.th25 hr hq) hmt
    have hqt : q <ᵉ t := le_lt_trans' hq (max_isExtReal hr hq) (real_isExtReal htR)
      (XXREAL_0.max_comm hr hq ▸ XXREAL_0.th25 hq hr) hmt
    have htq := (mem_closedInt_iff.mp (hsub t (mem_openInt_iff.mpr ⟨real_isExtReal htR, hrt, hts⟩))).2.2
    exact not_lt_of_le' (real_isExtReal htR) hq htq hqt

theorem th52 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r <ᵉ s) (hsub : halfOpenR r s ⊆ closedInt p q) :
    p ≤ᵉ r ∧ s ≤ᵉ q :=
  th51 hp hq hr hs hrs (XBOOLE_1.th1 (th22 r s) hsub)

theorem th53 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r <ᵉ s) (hsub : halfOpenL r s ⊆ closedInt p q) :
    p ≤ᵉ r ∧ s ≤ᵉ q :=
  th51 hp hq hr hs hrs (XBOOLE_1.th1 (th21 r s) hsub)

theorem th54 {p q r s : TarskiSet.{u}} (_hp : isExtReal p) (_hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r ≤ᵉ s) (hsub : closedInt r s ⊆ halfOpenR p q) :
    p ≤ᵉ r ∧ s <ᵉ q :=
  ⟨(mem_halfOpenR_iff.mp (hsub r (mem_closedInt_iff.mpr ⟨hr, le_refl' hr, hrs⟩))).2.1,
   (mem_halfOpenR_iff.mp (hsub s (mem_closedInt_iff.mpr ⟨hs, hrs, le_refl' hs⟩))).2.2⟩

theorem th55 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r <ᵉ s) (hsub : halfOpenR r s ⊆ halfOpenR p q) :
    p ≤ᵉ r ∧ s ≤ᵉ q :=
  th52 hp hq hr hs hrs (XBOOLE_1.th1 hsub (th24 p q))

theorem th56 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r <ᵉ s) (hsub : openInt r s ⊆ halfOpenR p q) :
    p ≤ᵉ r ∧ s ≤ᵉ q :=
  th51 hp hq hr hs hrs (XBOOLE_1.th1 hsub (th24 p q))

theorem th57 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r <ᵉ s) (hsub : halfOpenL r s ⊆ halfOpenR p q) :
    p ≤ᵉ r ∧ s <ᵉ q :=
  ⟨(th53 hp hq hr hs hrs (XBOOLE_1.th1 hsub (th24 p q))).1,
   (mem_halfOpenR_iff.mp (hsub s (mem_halfOpenL_iff.mpr ⟨hs, hrs, le_refl' hs⟩))).2.2⟩

theorem th58 {p q r s : TarskiSet.{u}} (_hp : isExtReal p) (_hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r ≤ᵉ s) (hsub : closedInt r s ⊆ halfOpenL p q) :
    p <ᵉ r ∧ s ≤ᵉ q :=
  ⟨(mem_halfOpenL_iff.mp (hsub r (mem_closedInt_iff.mpr ⟨hr, le_refl' hr, hrs⟩))).2.1,
   (mem_halfOpenL_iff.mp (hsub s (mem_closedInt_iff.mpr ⟨hs, hrs, le_refl' hs⟩))).2.2⟩

theorem th59 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r <ᵉ s) (hsub : openInt r s ⊆ halfOpenL p q) :
    p ≤ᵉ r ∧ s ≤ᵉ q :=
  th51 hp hq hr hs hrs (XBOOLE_1.th1 hsub (th23 p q))

theorem th60 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r <ᵉ s) (hsub : halfOpenR r s ⊆ halfOpenL p q) :
    p <ᵉ r ∧ s ≤ᵉ q :=
  ⟨(mem_halfOpenL_iff.mp (hsub r (mem_halfOpenR_iff.mpr ⟨hr, le_refl' hr, hrs⟩))).2.1,
   (th52 hp hq hr hs hrs (XBOOLE_1.th1 hsub (th23 p q))).2⟩

theorem th61 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r <ᵉ s) (hsub : halfOpenL r s ⊆ halfOpenL p q) :
    p ≤ᵉ r ∧ s ≤ᵉ q :=
  th53 hp hq hr hs hrs (XBOOLE_1.th1 hsub (th23 p q))

theorem th62 {p q r s : TarskiSet.{u}} (_hp : isExtReal p) (_hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r ≤ᵉ s) (hsub : closedInt r s ⊆ openInt p q) :
    p <ᵉ r ∧ s <ᵉ q :=
  ⟨(mem_openInt_iff.mp (hsub r (mem_closedInt_iff.mpr ⟨hr, le_refl' hr, hrs⟩))).2.1,
   (mem_openInt_iff.mp (hsub s (mem_closedInt_iff.mpr ⟨hs, hrs, le_refl' hs⟩))).2.2⟩

theorem th63 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r <ᵉ s) (hsub : openInt r s ⊆ openInt p q) :
    p ≤ᵉ r ∧ s ≤ᵉ q :=
  th51 hp hq hr hs hrs (XBOOLE_1.th1 hsub (th25 p q))

theorem th64 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r <ᵉ s) (hsub : halfOpenR r s ⊆ openInt p q) :
    p <ᵉ r ∧ s ≤ᵉ q :=
  ⟨(mem_openInt_iff.mp (hsub r (mem_halfOpenR_iff.mpr ⟨hr, le_refl' hr, hrs⟩))).2.1,
   (th52 hp hq hr hs hrs (XBOOLE_1.th1 hsub (th25 p q))).2⟩

theorem th65 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r <ᵉ s) (hsub : halfOpenL r s ⊆ openInt p q) :
    p ≤ᵉ r ∧ s <ᵉ q :=
  ⟨(th53 hp hq hr hs hrs (XBOOLE_1.th1 hsub (th25 p q))).1,
   (mem_openInt_iff.mp (hsub s (mem_halfOpenL_iff.mpr ⟨hs, hrs, le_refl' hs⟩))).2.2⟩

/-! ## Uniqueness of endpoints `th66`–`th69` & distinct interval types `th70`–`th81` -/

theorem th66 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hpq : p ≤ᵉ q) (heq : closedInt p q = closedInt r s) :
    p = r ∧ q = s := by
  have ⟨h1, h2⟩ := th50 hr hs hp hq hpq (heq ▸ (fun _ h => h))
  have hrs : r ≤ᵉ s := le_trans' hr hp hs h1 (le_trans' hp hq hs hpq h2)
  have ⟨h3, h4⟩ := th50 hp hq hr hs hrs (heq.symm ▸ (fun _ h => h))
  exact ⟨le_antisymm' hp hr h3 h1, le_antisymm' hq hs h2 h4⟩

theorem th67 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hpq : p <ᵉ q) (heq : openInt p q = openInt r s) :
    p = r ∧ q = s := by
  have ⟨h1, h2⟩ := th63 hr hs hp hq hpq (heq ▸ (fun _ h => h))
  have hrs : r <ᵉ s := le_lt_trans' hr hp hs h1 (lt_le_trans' hp hq hs hpq h2)
  have ⟨h3, h4⟩ := th63 hp hq hr hs hrs (heq.symm ▸ (fun _ h => h))
  exact ⟨le_antisymm' hp hr h3 h1, le_antisymm' hq hs h2 h4⟩

theorem th68 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hpq : p <ᵉ q) (heq : halfOpenL p q = halfOpenL r s) :
    p = r ∧ q = s := by
  have ⟨h1, h2⟩ := th61 hr hs hp hq hpq (heq ▸ (fun _ h => h))
  have hrs : r <ᵉ s := le_lt_trans' hr hp hs h1 (lt_le_trans' hp hq hs hpq h2)
  have ⟨h3, h4⟩ := th61 hp hq hr hs hrs (heq.symm ▸ (fun _ h => h))
  exact ⟨le_antisymm' hp hr h3 h1, le_antisymm' hq hs h2 h4⟩

theorem th69 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hpq : p <ᵉ q) (heq : halfOpenR p q = halfOpenR r s) :
    p = r ∧ q = s := by
  have ⟨h1, h2⟩ := th55 hr hs hp hq hpq (heq ▸ (fun _ h => h))
  have hrs : r <ᵉ s := le_lt_trans' hr hp hs h1 (lt_le_trans' hp hq hs hpq h2)
  have ⟨h3, h4⟩ := th55 hp hq hr hs hrs (heq.symm ▸ (fun _ h => h))
  exact ⟨le_antisymm' hp hr h3 h1, le_antisymm' hq hs h2 h4⟩

theorem th70 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r ≤ᵉ s) : closedInt r s ≠ halfOpenL p q := by
  intro heq
  have ⟨h1, h2⟩ := th58 hp hq hr hs hrs (heq ▸ (fun _ h => h))
  have hpq : p <ᵉ q := lt_le_trans' hp hr hq h1 (le_trans' hr hs hq hrs h2)
  have ⟨h3, _⟩ := th53 hr hs hp hq hpq (heq.symm ▸ (fun _ h => h))
  exact not_lt_of_le' hr hp h3 h1

theorem th71 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r ≤ᵉ s) : closedInt r s ≠ halfOpenR p q := by
  intro heq
  have ⟨h1, h2⟩ := th54 hp hq hr hs hrs (heq ▸ (fun _ h => h))
  have hpq : p <ᵉ q := le_lt_trans' hp hr hq h1 (le_lt_trans' hr hs hq hrs h2)
  have ⟨_, h4⟩ := th52 hr hs hp hq hpq (heq.symm ▸ (fun _ h => h))
  exact not_lt_of_le' hq hs h4 h2

theorem th72 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r ≤ᵉ s) : closedInt r s ≠ openInt p q := by
  intro heq
  have ⟨h1, h2⟩ := th62 hp hq hr hs hrs (heq ▸ (fun _ h => h))
  have hpq : p <ᵉ q := lt_le_trans' hp hr hq h1 (le_trans' hr hs hq hrs h2.1)
  have ⟨h3, _⟩ := th51 hr hs hp hq hpq (heq.symm ▸ (fun _ h => h))
  exact not_lt_of_le' hr hp h3 h1

theorem th73 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r <ᵉ s) : halfOpenR r s ≠ closedInt p q := by
  intro heq
  have ⟨h1, h2⟩ := th52 hp hq hr hs hrs (heq ▸ (fun _ h => h))
  have hpq : p ≤ᵉ q := le_trans' hp hr hq h1 (le_trans' hr hs hq hrs.1 h2)
  exact th71 hr hs hp hq hpq heq.symm

theorem th74 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r <ᵉ s) : halfOpenR r s ≠ halfOpenL p q := by
  intro heq
  have ⟨h1, h2⟩ := th60 hp hq hr hs hrs (heq ▸ (fun _ h => h))
  have hpq : p <ᵉ q := lt_le_trans' hp hr hq h1 (le_trans' hr hs hq hrs.1 h2)
  have ⟨h3, _⟩ := th57 hr hs hp hq hpq (heq.symm ▸ (fun _ h => h))
  exact not_lt_of_le' hr hp h3 h1

theorem th75 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r <ᵉ s) : halfOpenR r s ≠ openInt p q := by
  intro heq
  have ⟨h1, h2⟩ := th64 hp hq hr hs hrs (heq ▸ (fun _ h => h))
  have hpq : p <ᵉ q := lt_le_trans' hp hr hq h1 (le_trans' hr hs hq hrs.1 h2)
  have ⟨h3, _⟩ := th56 hr hs hp hq hpq (heq.symm ▸ (fun _ h => h))
  exact not_lt_of_le' hr hp h3 h1

theorem th76 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r <ᵉ s) : halfOpenL r s ≠ closedInt p q := by
  intro heq
  have ⟨h1, h2⟩ := th53 hp hq hr hs hrs (heq ▸ (fun _ h => h))
  have hpq : p ≤ᵉ q := le_trans' hp hr hq h1 (le_trans' hr hs hq hrs.1 h2)
  exact th70 hr hs hp hq hpq heq.symm

theorem th77 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r <ᵉ s) : halfOpenL r s ≠ halfOpenR p q := by
  intro heq
  have ⟨h1, h2⟩ := th57 hp hq hr hs hrs (heq ▸ (fun _ h => h))
  have hpq : p <ᵉ q := le_lt_trans' hp hr hq h1 (lt_trans' hr hs hq hrs h2)
  exact th74 hr hs hp hq hpq heq.symm

theorem th78 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r <ᵉ s) : halfOpenL r s ≠ openInt p q := by
  intro heq
  have ⟨h1, h2⟩ := th65 hp hq hr hs hrs (heq ▸ (fun _ h => h))
  have hpq : p <ᵉ q := le_lt_trans' hp hr hq h1 (lt_trans' hr hs hq hrs h2)
  have ⟨_, h4⟩ := th59 hr hs hp hq hpq (heq.symm ▸ (fun _ h => h))
  exact not_lt_of_le' hq hs h4 h2

theorem th79 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r <ᵉ s) : openInt r s ≠ closedInt p q := by
  intro heq
  have ⟨h1, h2⟩ := th51 hp hq hr hs hrs (heq ▸ (fun _ h => h))
  have hpq : p ≤ᵉ q := le_trans' hp hr hq h1 (le_trans' hr hs hq hrs.1 h2)
  exact th72 hr hs hp hq hpq heq.symm

theorem th80 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r <ᵉ s) : openInt r s ≠ halfOpenL p q := by
  intro heq
  have ⟨h1, h2⟩ := th59 hp hq hr hs hrs (heq ▸ (fun _ h => h))
  have hpq : p <ᵉ q := le_lt_trans' hp hr hq h1 (lt_le_trans' hr hs hq hrs h2)
  exact th78 hr hs hp hq hpq heq.symm

theorem th81 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r <ᵉ s) : openInt r s ≠ halfOpenR p q := by
  intro heq
  have ⟨h1, h2⟩ := th56 hp hq hr hs hrs (heq ▸ (fun _ h => h))
  have hpq : p <ᵉ q := le_lt_trans' hp hr hq h1 (lt_le_trans' hr hs hq hrs h2)
  exact th75 hr hs hp hq hpq heq.symm

/-! ## Strict inclusion, closure, and disjointness `th82`–`th96` -/

theorem th82 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r ≤ᵉ s)
    (hsub : XBOOLE_0.ssubset (closedInt r s) (closedInt p q)) : p <ᵉ r ∨ s <ᵉ q := by
  have ⟨h1, h2⟩ := th50 hp hq hr hs hrs hsub.1
  by_cases hpr : p = r
  · by_cases hsq : s = q
    · exact (hsub.2 (by rw [hpr, hsq])).elim
    · exact Or.inr ⟨h2, hsq⟩
  · exact Or.inl ⟨h1, hpr⟩

theorem th83 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hrs : r <ᵉ s) (hsub : openInt r s ⊆ closedInt p q) :
    closedInt r s ⊆ closedInt p q := by
  have ⟨h1, h2⟩ := th51 hp hq hr hs hrs hsub
  exact th34 hp hq hr hs h1 h2

theorem th84 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s)
    (hrs : r <ᵉ s) : halfOpenR s p ⊆ openInt r p :=
  th48 hr hp hs hp hrs (le_refl' hp)

theorem th85 {r s : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (h : s ≤ᵉ r) :
    closedInt r s ⊆ TARSKI.singleton r ∧ closedInt r s ⊆ TARSKI.singleton s := by
  by_cases heq : s = r
  · subst heq; rw [th17 hs]; exact ⟨(fun _ h => h), (fun _ h => h)⟩
  · rw [th29 hs hr ⟨h, heq⟩]; exact ⟨XBOOLE_1.th2, XBOOLE_1.th2⟩

private theorem set_eq_of_subset {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  TARSKI.th1 fun x => ⟨fun hx => h1 x hx, fun hx => h2 x hx⟩

private theorem union_empty (A : TarskiSet.{u}) : A ∪ ∅ = A :=
  TARSKI.th1 fun x => by
    rw [XBOOLE_0.def3]
    exact ⟨fun h => h.elim id (fun e => ((XBOOLE_0.empty_iff x).mp e).elim), Or.inl⟩

private theorem misses_of {A B : TarskiSet.{u}} (h : ∀ x, x ∈ A → x ∈ B → False) :
    XBOOLE_0.misses A B :=
  eq_empty_of_no_extReal fun x hx =>
    let ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp hx; h x h1 h2

theorem th86 (r s : TarskiSet.{u}) : XBOOLE_0.misses (openInt r s) (TARSKI.upair r s) :=
  misses_of fun x hx1 hx2 => by
  have ⟨_, h1, h2⟩ := th16 hx1
  rcases (TARSKI.def2 _ _ _).mp hx2 with rfl | rfl
  · exact h1 rfl
  · exact h2 rfl

theorem th87 (r s : TarskiSet.{u}) : XBOOLE_0.misses (halfOpenR r s) (TARSKI.singleton s) :=
  misses_of fun x hx1 hx2 => by
  exact (th13 hx1).2 ((TARSKI.def1 _ _).mp hx2)

theorem th88 (r s : TarskiSet.{u}) : XBOOLE_0.misses (halfOpenL r s) (TARSKI.singleton r) :=
  misses_of fun x hx1 hx2 => by
  exact (th12 hx1).2 ((TARSKI.def1 _ _).mp hx2)

theorem th89 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) (h : s ≤ᵉ p) :
    XBOOLE_0.misses (closedInt r s) (openInt p q) :=
  misses_of fun x hx1 hx2 => by
  obtain ⟨hxE, _, hxs⟩ := mem_closedInt_iff.mp hx1
  obtain ⟨_, hpx, _⟩ := mem_openInt_iff.mp hx2
  exact not_lt_of_le' hxE hp (le_trans' hxE hs hp hxs h) hpx

theorem th90 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) (h : s ≤ᵉ p) :
    XBOOLE_0.misses (closedInt r s) (halfOpenL p q) :=
  misses_of fun x hx1 hx2 => by
  obtain ⟨hxE, _, hxs⟩ := mem_closedInt_iff.mp hx1
  obtain ⟨_, hpx, _⟩ := mem_halfOpenL_iff.mp hx2
  exact not_lt_of_le' hxE hp (le_trans' hxE hs hp hxs h) hpx

theorem th91 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) (h : s ≤ᵉ p) :
    XBOOLE_0.misses (halfOpenL r s) (openInt p q) :=
  XBOOLE_1.th63 (th23 r s) (th89 hp hs h)

theorem th92 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) (h : s ≤ᵉ p) :
    XBOOLE_0.misses (halfOpenL r s) (halfOpenL p q) :=
  XBOOLE_1.th63 (th23 r s) (th90 hp hs h)

theorem th93 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) (h : s ≤ᵉ p) :
    XBOOLE_0.misses (openInt r s) (closedInt p q) :=
  misses_of fun x hx1 hx2 => by
  obtain ⟨hxE, _, hxs⟩ := mem_openInt_iff.mp hx1
  obtain ⟨_, hpx, _⟩ := mem_closedInt_iff.mp hx2
  exact not_lt_of_le' hp hxE hpx (lt_le_trans' hxE hs hp hxs h)

theorem th94 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) (h : s ≤ᵉ p) :
    XBOOLE_0.misses (openInt r s) (halfOpenR p q) :=
  misses_of fun x hx1 hx2 => by
    obtain ⟨hxE, _, hxs⟩ := mem_openInt_iff.mp hx1
    obtain ⟨_, hpx, _⟩ := mem_halfOpenR_iff.mp hx2
    exact not_lt_of_le' hp hxE hpx (lt_le_trans' hxE hs hp hxs h)

theorem th95 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) (h : s ≤ᵉ p) :
    XBOOLE_0.misses (halfOpenR r s) (closedInt p q) :=
  misses_of fun x hx1 hx2 => by
  obtain ⟨hxE, _, hxs⟩ := mem_halfOpenR_iff.mp hx1
  obtain ⟨_, hpx, _⟩ := mem_closedInt_iff.mp hx2
  exact not_lt_of_le' hp hxE hpx (lt_le_trans' hxE hs hp hxs h)

theorem th96 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) (h : s ≤ᵉ p) :
    XBOOLE_0.misses (halfOpenR r s) (halfOpenR p q) :=
  misses_of fun x hx1 hx2 => by
    obtain ⟨hxE, _, hxs⟩ := mem_halfOpenR_iff.mp hx1
    obtain ⟨_, hpx, _⟩ := mem_halfOpenR_iff.mp hx2
    exact not_lt_of_le' hp hxE hpx (lt_le_trans' hxE hs hp hxs h)


/-! ## Non-inclusion theorems `th97`–`th127` -/

theorem th97 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : r <ᵉ p) (h2 : r <ᵉ s) : ¬ (openInt r s ⊆ closedInt p q) :=
  fun h => not_lt_of_le' hp hr (th51 hp hq hr hs h2 h).1 h1

theorem th98 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : r <ᵉ p) (h2 : r <ᵉ s) : ¬ (halfOpenR r s ⊆ closedInt p q) :=
  fun h => not_lt_of_le' hp hr (th52 hp hq hr hs h2 h).1 h1

theorem th99 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : r <ᵉ p) (h2 : r <ᵉ s) : ¬ (halfOpenL r s ⊆ closedInt p q) :=
  fun h => not_lt_of_le' hp hr (th53 hp hq hr hs h2 h).1 h1

theorem th100 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : r <ᵉ p) (h2 : r ≤ᵉ s) : ¬ (closedInt r s ⊆ closedInt p q) :=
  fun h => not_lt_of_le' hp hr (th50 hp hq hr hs h2 h).1 h1

theorem th101 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : r <ᵉ p) (h2 : r <ᵉ s) : ¬ (openInt r s ⊆ halfOpenR p q) :=
  fun h => not_lt_of_le' hp hr (th56 hp hq hr hs h2 h).1 h1

theorem th102 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : r <ᵉ p) (h2 : r <ᵉ s) : ¬ (halfOpenL r s ⊆ halfOpenR p q) :=
  fun h => not_lt_of_le' hp hr (th57 hp hq hr hs h2 h).1 h1

theorem th103 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : r <ᵉ p) (h2 : r <ᵉ s) : ¬ (halfOpenR r s ⊆ halfOpenR p q) :=
  fun h => not_lt_of_le' hp hr (th55 hp hq hr hs h2 h).1 h1

theorem th104 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : r <ᵉ p) (h2 : r ≤ᵉ s) : ¬ (closedInt r s ⊆ halfOpenR p q) :=
  fun h => not_lt_of_le' hp hr (th54 hp hq hr hs h2 h).1 h1

theorem th105 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : r <ᵉ p) (h2 : r <ᵉ s) : ¬ (openInt r s ⊆ halfOpenL p q) :=
  fun h => not_lt_of_le' hp hr (th59 hp hq hr hs h2 h).1 h1

theorem th106 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : r ≤ᵉ p) (h2 : r <ᵉ s) : ¬ (halfOpenR r s ⊆ halfOpenL p q) :=
  fun h => not_lt_of_le' hr hp h1 (th60 hp hq hr hs h2 h).1

theorem th107 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : r <ᵉ p) (h2 : r <ᵉ s) : ¬ (halfOpenL r s ⊆ halfOpenL p q) :=
  fun h => not_lt_of_le' hp hr (th61 hp hq hr hs h2 h).1 h1

theorem th108 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : r ≤ᵉ p) (h2 : r ≤ᵉ s) : ¬ (closedInt r s ⊆ halfOpenL p q) :=
  fun h => not_lt_of_le' hr hp h1 (th58 hp hq hr hs h2 h).1

theorem th109 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : r ≤ᵉ p) (h2 : r ≤ᵉ s) : ¬ (closedInt r s ⊆ openInt p q) :=
  fun h => not_lt_of_le' hr hp h1 (th62 hp hq hr hs h2 h).1

theorem th110 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : r ≤ᵉ p) (h2 : r <ᵉ s) : ¬ (halfOpenR r s ⊆ openInt p q) :=
  fun h => not_lt_of_le' hr hp h1 (th64 hp hq hr hs h2 h).1

theorem th111 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : r <ᵉ p) (h2 : r <ᵉ s) : ¬ (halfOpenL r s ⊆ openInt p q) :=
  fun h => not_lt_of_le' hp hr (th65 hp hq hr hs h2 h).1 h1

theorem th112 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : r <ᵉ p) (h2 : r <ᵉ s) : ¬ (openInt r s ⊆ openInt p q) :=
  fun h => not_lt_of_le' hp hr (th63 hp hq hr hs h2 h).1 h1

theorem th113 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : q <ᵉ s) (h2 : r <ᵉ s) : ¬ (openInt r s ⊆ closedInt p q) :=
  fun h => not_lt_of_le' hs hq (th51 hp hq hr hs h2 h).2 h1

theorem th114 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : q <ᵉ s) (h2 : r <ᵉ s) : ¬ (halfOpenR r s ⊆ closedInt p q) :=
  fun h => not_lt_of_le' hs hq (th52 hp hq hr hs h2 h).2 h1

theorem th115 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : q <ᵉ s) (h2 : r <ᵉ s) : ¬ (halfOpenL r s ⊆ closedInt p q) :=
  fun h => not_lt_of_le' hs hq (th53 hp hq hr hs h2 h).2 h1

theorem th116 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : q <ᵉ s) (h2 : r ≤ᵉ s) : ¬ (closedInt r s ⊆ closedInt p q) :=
  fun h => not_lt_of_le' hs hq (th50 hp hq hr hs h2 h).2 h1

theorem th117 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : q <ᵉ s) (h2 : r <ᵉ s) : ¬ (openInt r s ⊆ halfOpenR p q) :=
  fun h => not_lt_of_le' hs hq (th56 hp hq hr hs h2 h).2 h1

theorem th118 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : q ≤ᵉ s) (h2 : r <ᵉ s) : ¬ (halfOpenL r s ⊆ halfOpenR p q) :=
  fun h => not_lt_of_le' hq hs h1 (th57 hp hq hr hs h2 h).2

theorem th119 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : q <ᵉ s) (h2 : r <ᵉ s) : ¬ (halfOpenR r s ⊆ halfOpenR p q) :=
  fun h => not_lt_of_le' hs hq (th55 hp hq hr hs h2 h).2 h1

theorem th120 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : q <ᵉ s) (h2 : r <ᵉ s) : ¬ (openInt r s ⊆ halfOpenL p q) :=
  fun h => not_lt_of_le' hs hq (th59 hp hq hr hs h2 h).2 h1

theorem th121 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : q <ᵉ s) (h2 : r ≤ᵉ s) : ¬ (closedInt r s ⊆ halfOpenL p q) :=
  fun h => not_lt_of_le' hs hq (th58 hp hq hr hs h2 h).2 h1

theorem th122 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : q <ᵉ s) (h2 : r <ᵉ s) : ¬ (halfOpenR r s ⊆ halfOpenL p q) :=
  fun h => not_lt_of_le' hs hq (th60 hp hq hr hs h2 h).2 h1

theorem th123 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : q <ᵉ s) (h2 : r <ᵉ s) : ¬ (halfOpenL r s ⊆ halfOpenL p q) :=
  fun h => not_lt_of_le' hs hq (th61 hp hq hr hs h2 h).2 h1

theorem th124 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : q ≤ᵉ s) (h2 : r ≤ᵉ s) : ¬ (closedInt r s ⊆ openInt p q) :=
  fun h => not_lt_of_le' hq hs h1 (th62 hp hq hr hs h2 h).2

theorem th125 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : q <ᵉ s) (h2 : r <ᵉ s) : ¬ (halfOpenR r s ⊆ openInt p q) :=
  fun h => not_lt_of_le' hs hq (th64 hp hq hr hs h2 h).2 h1

theorem th126 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : q ≤ᵉ s) (h2 : r <ᵉ s) : ¬ (halfOpenL r s ⊆ openInt p q) :=
  fun h => not_lt_of_le' hq hs h1 (th65 hp hq hr hs h2 h).2

theorem th127 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h1 : q <ᵉ s) (h2 : r <ᵉ s) : ¬ (openInt r s ⊆ openInt p q) :=
  fun h => not_lt_of_le' hs hq (th63 hp hq hr hs h2 h).2 h1

/-! ## Endpoint unions and differences `th128`–`th137` -/

theorem th128 {r s : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (h : r ≤ᵉ s) :
    closedInt r s = openInt r s ∪ TARSKI.upair r s := by
  refine TARSKI.th1 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [XBOOLE_0.def3]; rcases th5 hx with h1 | rfl | rfl
    · exact Or.inl h1
    · exact Or.inr ((TARSKI.def2 _ _ _).mpr (Or.inl rfl))
    · exact Or.inr ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))
  · rcases (XBOOLE_0.def3 _ _ _).mp hx with h1 | h2
    · exact th25 r s x h1
    · rcases (TARSKI.def2 _ _ _).mp h2 with rfl | rfl
      · exact mem_closedInt_iff.mpr ⟨hr, le_refl' hr, h⟩
      · exact mem_closedInt_iff.mpr ⟨hs, h, le_refl' hs⟩

theorem th129 {r s : TarskiSet.{u}} (_hr : isExtReal r) (hs : isExtReal s) (h : r ≤ᵉ s) :
    closedInt r s = halfOpenR r s ∪ TARSKI.singleton s := by
  refine TARSKI.th1 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [XBOOLE_0.def3]; rcases th7 hx with h1 | rfl
    · exact Or.inl h1
    · exact Or.inr ((TARSKI.def1 _ _).mpr rfl)
  · rcases (XBOOLE_0.def3 _ _ _).mp hx with h1 | h2
    · exact th24 r s x h1
    · rw [(TARSKI.def1 _ _).mp h2]; exact mem_closedInt_iff.mpr ⟨hs, h, le_refl' hs⟩

theorem th130 {r s : TarskiSet.{u}} (hr : isExtReal r) (_hs : isExtReal s) (h : r ≤ᵉ s) :
    closedInt r s = TARSKI.singleton r ∪ halfOpenL r s := by
  refine TARSKI.th1 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [XBOOLE_0.def3]; rcases th6 hx with h1 | rfl
    · exact Or.inr h1
    · exact Or.inl ((TARSKI.def1 _ _).mpr rfl)
  · rcases (XBOOLE_0.def3 _ _ _).mp hx with h1 | h2
    · rw [(TARSKI.def1 _ _).mp h1]; exact mem_closedInt_iff.mpr ⟨hr, le_refl' hr, h⟩
    · exact th23 r s x h2

theorem th131 {r s : TarskiSet.{u}} (hr : isExtReal r) (_hs : isExtReal s) (h : r <ᵉ s) :
    halfOpenR r s = TARSKI.singleton r ∪ openInt r s := by
  refine TARSKI.th1 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [XBOOLE_0.def3]; rcases th8 hx with h1 | rfl
    · exact Or.inr h1
    · exact Or.inl ((TARSKI.def1 _ _).mpr rfl)
  · rcases (XBOOLE_0.def3 _ _ _).mp hx with h1 | h2
    · rw [(TARSKI.def1 _ _).mp h1]; exact mem_halfOpenR_iff.mpr ⟨hr, le_refl' hr, h⟩
    · exact th22 r s x h2

theorem th132 {r s : TarskiSet.{u}} (_hr : isExtReal r) (hs : isExtReal s) (h : r <ᵉ s) :
    halfOpenL r s = openInt r s ∪ TARSKI.singleton s := by
  refine TARSKI.th1 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [XBOOLE_0.def3]; rcases th9 hx with h1 | rfl
    · exact Or.inl h1
    · exact Or.inr ((TARSKI.def1 _ _).mpr rfl)
  · rcases (XBOOLE_0.def3 _ _ _).mp hx with h1 | h2
    · exact th21 r s x h1
    · rw [(TARSKI.def1 _ _).mp h2]; exact mem_halfOpenL_iff.mpr ⟨hs, h, le_refl' hs⟩

theorem th133 {r s : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (h : r ≤ᵉ s) :
    closedInt r s \ TARSKI.upair r s = openInt r s := by
  rw [th128 hr hs h]; exact XBOOLE_1.th88 (th86 r s)

theorem th134 {r s : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (h : r ≤ᵉ s) :
    closedInt r s \ TARSKI.singleton r = halfOpenL r s := by
  rw [th130 hr hs h, XBOOLE_0.union_comm]; exact XBOOLE_1.th88 (th88 r s)

theorem th135 {r s : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (h : r ≤ᵉ s) :
    closedInt r s \ TARSKI.singleton s = halfOpenR r s := by
  rw [th129 hr hs h]; exact XBOOLE_1.th88 (th87 r s)

theorem th136 {r s : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (h : r <ᵉ s) :
    halfOpenR r s \ TARSKI.singleton r = openInt r s := by
  rw [th131 hr hs h, XBOOLE_0.union_comm]
  exact XBOOLE_1.th88 (misses_of fun x hx1 hx2 => (th14 hx1).2 ((TARSKI.def1 _ _).mp hx2))

theorem th137 {r s : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (h : r <ᵉ s) :
    halfOpenL r s \ TARSKI.singleton s = openInt r s := by
  rw [th132 hr hs h]
  exact XBOOLE_1.th88 (misses_of fun x hx1 hx2 => (th15 hx1).2 ((TARSKI.def1 _ _).mp hx2))

/-! ## Interval intersections `th138`–`th160` -/

theorem th138 {r s t : TarskiSet.{u}} (_hr : isExtReal r) (hs : isExtReal s) (_ht : isExtReal t)
    (h1 : r <ᵉ s) (h2 : s <ᵉ t) :
    halfOpenL r s ∩ halfOpenR s t = TARSKI.singleton s := by
  refine TARSKI.th1 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    obtain ⟨hxE, _, hxs⟩ := mem_halfOpenL_iff.mp hx1
    obtain ⟨_, hsx, _⟩ := mem_halfOpenR_iff.mp hx2
    exact (TARSKI.def1 _ _).mpr (le_antisymm' hxE hs hxs hsx)
  · rw [(TARSKI.def1 _ _).mp hx]
    exact (XBOOLE_0.def4 _ _ _).mpr
      ⟨mem_halfOpenL_iff.mpr ⟨hs, h1, le_refl' hs⟩, mem_halfOpenR_iff.mpr ⟨hs, le_refl' hs, h2⟩⟩

theorem th139 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) :
    halfOpenR r s ∩ halfOpenR p q = halfOpenR (XXREAL_0.max r p) (XXREAL_0.min s q) := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def4, mem_halfOpenR_iff, mem_halfOpenR_iff, mem_halfOpenR_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxs⟩, ⟨_, hpx, hxq⟩⟩
    exact ⟨hxE, (max_le_iff hr hp hxE).mpr ⟨hrx, hpx⟩, (lt_min_iff hxE hs hq).mpr ⟨hxs, hxq⟩⟩
  · rintro ⟨hxE, hmx, hxm⟩
    obtain ⟨hrx, hpx⟩ := (max_le_iff hr hp hxE).mp hmx
    obtain ⟨hxs, hxq⟩ := (lt_min_iff hxE hs hq).mp hxm
    exact ⟨⟨hxE, hrx, hxs⟩, ⟨hxE, hpx, hxq⟩⟩

theorem th140 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) :
    closedInt r s ∩ closedInt p q = closedInt (XXREAL_0.max r p) (XXREAL_0.min s q) := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def4, mem_closedInt_iff, mem_closedInt_iff, mem_closedInt_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxs⟩, ⟨_, hpx, hxq⟩⟩
    exact ⟨hxE, (max_le_iff hr hp hxE).mpr ⟨hrx, hpx⟩, (le_min_iff hxE hs hq).mpr ⟨hxs, hxq⟩⟩
  · rintro ⟨hxE, hmx, hxm⟩
    obtain ⟨hrx, hpx⟩ := (max_le_iff hr hp hxE).mp hmx
    obtain ⟨hxs, hxq⟩ := (le_min_iff hxE hs hq).mp hxm
    exact ⟨⟨hxE, hrx, hxs⟩, ⟨hxE, hpx, hxq⟩⟩

theorem th141 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) :
    halfOpenL r s ∩ halfOpenL p q = halfOpenL (XXREAL_0.max r p) (XXREAL_0.min s q) := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def4, mem_halfOpenL_iff, mem_halfOpenL_iff, mem_halfOpenL_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxs⟩, ⟨_, hpx, hxq⟩⟩
    exact ⟨hxE, (max_lt_iff hr hp hxE).mpr ⟨hrx, hpx⟩, (le_min_iff hxE hs hq).mpr ⟨hxs, hxq⟩⟩
  · rintro ⟨hxE, hmx, hxm⟩
    obtain ⟨hrx, hpx⟩ := (max_lt_iff hr hp hxE).mp hmx
    obtain ⟨hxs, hxq⟩ := (le_min_iff hxE hs hq).mp hxm
    exact ⟨⟨hxE, hrx, hxs⟩, ⟨hxE, hpx, hxq⟩⟩

theorem th142 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) :
    openInt r s ∩ openInt p q = openInt (XXREAL_0.max r p) (XXREAL_0.min s q) := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def4, mem_openInt_iff, mem_openInt_iff, mem_openInt_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxs⟩, ⟨_, hpx, hxq⟩⟩
    exact ⟨hxE, (max_lt_iff hr hp hxE).mpr ⟨hrx, hpx⟩, (lt_min_iff hxE hs hq).mpr ⟨hxs, hxq⟩⟩
  · rintro ⟨hxE, hmx, hxm⟩
    obtain ⟨hrx, hpx⟩ := (max_lt_iff hr hp hxE).mp hmx
    obtain ⟨hxs, hxq⟩ := (lt_min_iff hxE hs hq).mp hxm
    exact ⟨⟨hxE, hrx, hxs⟩, ⟨hxE, hpx, hxq⟩⟩

theorem th143 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r ≤ᵉ p) (h2 : s ≤ᵉ q) :
    closedInt r s ∩ closedInt p q = closedInt p s := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def4, mem_closedInt_iff, mem_closedInt_iff, mem_closedInt_iff]
  exact ⟨fun ⟨⟨hxE, _, hxs⟩, ⟨_, hpx, _⟩⟩ => ⟨hxE, hpx, hxs⟩,
         fun ⟨hxE, hpx, hxs⟩ => ⟨⟨hxE, le_trans' hr hp hxE h1 hpx, hxs⟩, ⟨hxE, hpx, le_trans' hxE hs hq hxs h2⟩⟩⟩

theorem th144 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r ≤ᵉ p) (h2 : s ≤ᵉ q) :
    halfOpenR r s ∩ closedInt p q = halfOpenR p s := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def4, mem_halfOpenR_iff, mem_closedInt_iff, mem_halfOpenR_iff]
  exact ⟨fun ⟨⟨hxE, _, hxs⟩, ⟨_, hpx, _⟩⟩ => ⟨hxE, hpx, hxs⟩,
         fun ⟨hxE, hpx, hxs⟩ => ⟨⟨hxE, le_trans' hr hp hxE h1 hpx, hxs⟩, ⟨hxE, hpx, le_trans' hxE hs hq hxs.1 h2⟩⟩⟩

theorem th145 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ r) (h2 : q <ᵉ s) :
    halfOpenR r s ∩ closedInt p q = closedInt r q := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def4, mem_halfOpenR_iff, mem_closedInt_iff, mem_closedInt_iff]
  exact ⟨fun ⟨⟨hxE, hrx, _⟩, ⟨_, _, hxq⟩⟩ => ⟨hxE, hrx, hxq⟩,
         fun ⟨hxE, hrx, hxq⟩ => ⟨⟨hxE, hrx, le_lt_trans' hxE hq hs hxq h2⟩, ⟨hxE, le_trans' hp hr hxE h1 hrx, hxq⟩⟩⟩

theorem th146 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r <ᵉ p) (h2 : s ≤ᵉ q) :
    halfOpenL r s ∩ closedInt p q = closedInt p s := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def4, mem_halfOpenL_iff, mem_closedInt_iff, mem_closedInt_iff]
  exact ⟨fun ⟨⟨hxE, _, hxs⟩, ⟨_, hpx, _⟩⟩ => ⟨hxE, hpx, hxs⟩,
         fun ⟨hxE, hpx, hxs⟩ => ⟨⟨hxE, lt_le_trans' hr hp hxE h1 hpx, hxs⟩, ⟨hxE, hpx, le_trans' hxE hs hq hxs h2⟩⟩⟩

theorem th147 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ r) (h2 : q ≤ᵉ s) :
    halfOpenL r s ∩ closedInt p q = halfOpenL r q := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def4, mem_halfOpenL_iff, mem_closedInt_iff, mem_halfOpenL_iff]
  exact ⟨fun ⟨⟨hxE, hrx, _⟩, ⟨_, _, hxq⟩⟩ => ⟨hxE, hrx, hxq⟩,
         fun ⟨hxE, hrx, hxq⟩ => ⟨⟨hxE, hrx, le_trans' hxE hq hs hxq h2⟩, ⟨hxE, le_trans' hp hr hxE h1 hrx.1, hxq⟩⟩⟩

theorem th148 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r <ᵉ p) (h2 : s ≤ᵉ q) :
    openInt r s ∩ closedInt p q = halfOpenR p s := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def4, mem_openInt_iff, mem_closedInt_iff, mem_halfOpenR_iff]
  exact ⟨fun ⟨⟨hxE, _, hxs⟩, ⟨_, hpx, _⟩⟩ => ⟨hxE, hpx, hxs⟩,
         fun ⟨hxE, hpx, hxs⟩ => ⟨⟨hxE, lt_le_trans' hr hp hxE h1 hpx, hxs⟩, ⟨hxE, hpx, le_trans' hxE hs hq hxs.1 h2⟩⟩⟩

theorem th149 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ r) (h2 : q <ᵉ s) :
    openInt r s ∩ closedInt p q = halfOpenL r q := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def4, mem_openInt_iff, mem_closedInt_iff, mem_halfOpenL_iff]
  exact ⟨fun ⟨⟨hxE, hrx, _⟩, ⟨_, _, hxq⟩⟩ => ⟨hxE, hrx, hxq⟩,
         fun ⟨hxE, hrx, hxq⟩ => ⟨⟨hxE, hrx, le_lt_trans' hxE hq hs hxq h2⟩, ⟨hxE, le_trans' hp hr hxE h1 hrx.1, hxq⟩⟩⟩

theorem th150 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r ≤ᵉ p) (h2 : s ≤ᵉ q) :
    halfOpenR r s ∩ halfOpenR p q = halfOpenR p s := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def4, mem_halfOpenR_iff, mem_halfOpenR_iff, mem_halfOpenR_iff]
  exact ⟨fun ⟨⟨hxE, _, hxs⟩, ⟨_, hpx, _⟩⟩ => ⟨hxE, hpx, hxs⟩,
         fun ⟨hxE, hpx, hxs⟩ => ⟨⟨hxE, le_trans' hr hp hxE h1 hpx, hxs⟩, ⟨hxE, hpx, lt_le_trans' hxE hs hq hxs h2⟩⟩⟩

theorem th151 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ r) (h2 : q ≤ᵉ s) :
    halfOpenR r s ∩ halfOpenR p q = halfOpenR r q := by
  rw [XBOOLE_0.inter_comm]; exact th150 hr hs hp hq h1 h2

theorem th152 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r <ᵉ p) (h2 : s <ᵉ q) :
    halfOpenL r s ∩ halfOpenR p q = closedInt p s := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def4, mem_halfOpenL_iff, mem_halfOpenR_iff, mem_closedInt_iff]
  exact ⟨fun ⟨⟨hxE, _, hxs⟩, ⟨_, hpx, _⟩⟩ => ⟨hxE, hpx, hxs⟩,
         fun ⟨hxE, hpx, hxs⟩ => ⟨⟨hxE, lt_le_trans' hr hp hxE h1 hpx, hxs⟩, ⟨hxE, hpx, le_lt_trans' hxE hs hq hxs h2⟩⟩⟩

theorem th153 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ r) (h2 : q ≤ᵉ s) :
    halfOpenL r s ∩ halfOpenR p q = openInt r q := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def4, mem_halfOpenL_iff, mem_halfOpenR_iff, mem_openInt_iff]
  exact ⟨fun ⟨⟨hxE, hrx, _⟩, ⟨_, _, hxq⟩⟩ => ⟨hxE, hrx, hxq⟩,
         fun ⟨hxE, hrx, hxq⟩ => ⟨⟨hxE, hrx, le_trans' hxE hq hs hxq.1 h2⟩, ⟨hxE, le_trans' hp hr hxE h1 hrx.1, hxq⟩⟩⟩

theorem th154 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r <ᵉ p) (h2 : s ≤ᵉ q) :
    openInt r s ∩ halfOpenR p q = halfOpenR p s := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def4, mem_openInt_iff, mem_halfOpenR_iff, mem_halfOpenR_iff]
  exact ⟨fun ⟨⟨hxE, _, hxs⟩, ⟨_, hpx, _⟩⟩ => ⟨hxE, hpx, hxs⟩,
         fun ⟨hxE, hpx, hxs⟩ => ⟨⟨hxE, lt_le_trans' hr hp hxE h1 hpx, hxs⟩, ⟨hxE, hpx, lt_le_trans' hxE hs hq hxs h2⟩⟩⟩

theorem th155 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ r) (h2 : q ≤ᵉ s) :
    openInt r s ∩ halfOpenR p q = openInt r q := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def4, mem_openInt_iff, mem_halfOpenR_iff, mem_openInt_iff]
  exact ⟨fun ⟨⟨hxE, hrx, _⟩, ⟨_, _, hxq⟩⟩ => ⟨hxE, hrx, hxq⟩,
         fun ⟨hxE, hrx, hxq⟩ => ⟨⟨hxE, hrx, lt_le_trans' hxE hq hs hxq h2⟩, ⟨hxE, le_trans' hp hr hxE h1 hrx.1, hxq⟩⟩⟩

theorem th156 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r ≤ᵉ p) (h2 : s ≤ᵉ q) :
    halfOpenL r s ∩ halfOpenL p q = halfOpenL p s := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def4, mem_halfOpenL_iff, mem_halfOpenL_iff, mem_halfOpenL_iff]
  exact ⟨fun ⟨⟨hxE, _, hxs⟩, ⟨_, hpx, _⟩⟩ => ⟨hxE, hpx, hxs⟩,
         fun ⟨hxE, hpx, hxs⟩ => ⟨⟨hxE, le_lt_trans' hr hp hxE h1 hpx, hxs⟩, ⟨hxE, hpx, le_trans' hxE hs hq hxs h2⟩⟩⟩

theorem th157 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ r) (h2 : q ≤ᵉ s) :
    halfOpenL r s ∩ halfOpenL p q = halfOpenL r q := by
  rw [XBOOLE_0.inter_comm]; exact th156 hr hs hp hq h1 h2

theorem th158 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r ≤ᵉ p) (h2 : s ≤ᵉ q) :
    openInt r s ∩ halfOpenL p q = openInt p s := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def4, mem_openInt_iff, mem_halfOpenL_iff, mem_openInt_iff]
  exact ⟨fun ⟨⟨hxE, _, hxs⟩, ⟨_, hpx, _⟩⟩ => ⟨hxE, hpx, hxs⟩,
         fun ⟨hxE, hpx, hxs⟩ => ⟨⟨hxE, le_lt_trans' hr hp hxE h1 hpx, hxs⟩, ⟨hxE, hpx, le_trans' hxE hs hq hxs.1 h2⟩⟩⟩

theorem th159 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ r) (h2 : q <ᵉ s) :
    openInt r s ∩ halfOpenL p q = halfOpenL r q := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def4, mem_openInt_iff, mem_halfOpenL_iff, mem_halfOpenL_iff]
  exact ⟨fun ⟨⟨hxE, hrx, _⟩, ⟨_, _, hxq⟩⟩ => ⟨hxE, hrx, hxq⟩,
         fun ⟨hxE, hrx, hxq⟩ => ⟨⟨hxE, hrx, le_lt_trans' hxE hq hs hxq h2⟩, ⟨hxE, le_lt_trans' hp hr hxE h1 hrx, hxq⟩⟩⟩

theorem th160 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r ≤ᵉ p) (h2 : s ≤ᵉ q) :
    openInt r s ∩ openInt p q = openInt p s := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def4, mem_openInt_iff, mem_openInt_iff, mem_openInt_iff]
  exact ⟨fun ⟨⟨hxE, _, hxs⟩, ⟨_, hpx, _⟩⟩ => ⟨hxE, hpx, hxs⟩,
         fun ⟨hxE, hpx, hxs⟩ => ⟨⟨hxE, le_lt_trans' hr hp hxE h1 hpx, hxs⟩, ⟨hxE, hpx, lt_le_trans' hxE hs hq hxs h2⟩⟩⟩

/-! ## Interval unions `th161`–`th181` -/

theorem th161 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) :
    halfOpenR r s ∪ halfOpenR p q ⊆ halfOpenR (XXREAL_0.min r p) (XXREAL_0.max s q) :=
  XBOOLE_1.th8
    (th38 (min_isExtReal hr hp) (max_isExtReal hs hq) hr hs (XXREAL_0.th17 hr hp) (XXREAL_0.th25 hs hq))
    (th38 (min_isExtReal hr hp) (max_isExtReal hs hq) hp hq
      (XXREAL_0.min_comm hr hp ▸ XXREAL_0.th17 hp hr) (XXREAL_0.max_comm hs hq ▸ XXREAL_0.th25 hq hs))

theorem th162 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hm : XBOOLE_0.meets (halfOpenR r s) (halfOpenR p q)) :
    halfOpenR r s ∪ halfOpenR p q = halfOpenR (XXREAL_0.min r p) (XXREAL_0.max s q) := by
  obtain ⟨z, hz1, hz2⟩ := (XBOOLE_0.th3 _ _).mp hm
  obtain ⟨hzE, hrz, hzs⟩ := mem_halfOpenR_iff.mp hz1
  obtain ⟨_, hpz, hzq⟩ := mem_halfOpenR_iff.mp hz2
  refine set_eq_of_subset (th161 hp hq hr hs) fun x hx => ?_
  obtain ⟨hxE, hmin, hmax⟩ := mem_halfOpenR_iff.mp hx
  rw [XBOOLE_0.def3]
  rcases XXREAL_0.le_connected hxE hzE with hxz | hzx
  · rcases XXREAL_0.th15 r p with hEq | hEq
    · rw [hEq] at hmin; exact Or.inl (mem_halfOpenR_iff.mpr ⟨hxE, hmin, le_lt_trans' hxE hzE hs hxz hzs⟩)
    · rw [hEq] at hmin; exact Or.inr (mem_halfOpenR_iff.mpr ⟨hxE, hmin, le_lt_trans' hxE hzE hq hxz hzq⟩)
  · rcases XXREAL_0.th16 s q with hEq | hEq
    · rw [hEq] at hmax; exact Or.inl (mem_halfOpenR_iff.mpr ⟨hxE, le_trans' hr hzE hxE hrz hzx, hmax⟩)
    · rw [hEq] at hmax; exact Or.inr (mem_halfOpenR_iff.mpr ⟨hxE, le_trans' hp hzE hxE hpz hzx, hmax⟩)

theorem th163 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) :
    halfOpenL r s ∪ halfOpenL p q ⊆ halfOpenL (XXREAL_0.min r p) (XXREAL_0.max s q) :=
  XBOOLE_1.th8
    (th42 (min_isExtReal hr hp) (max_isExtReal hs hq) hr hs (XXREAL_0.th17 hr hp) (XXREAL_0.th25 hs hq))
    (th42 (min_isExtReal hr hp) (max_isExtReal hs hq) hp hq
      (XXREAL_0.min_comm hr hp ▸ XXREAL_0.th17 hp hr) (XXREAL_0.max_comm hs hq ▸ XXREAL_0.th25 hq hs))

theorem th164 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hm : XBOOLE_0.meets (halfOpenL r s) (halfOpenL p q)) :
    halfOpenL r s ∪ halfOpenL p q = halfOpenL (XXREAL_0.min r p) (XXREAL_0.max s q) := by
  obtain ⟨z, hz1, hz2⟩ := (XBOOLE_0.th3 _ _).mp hm
  obtain ⟨hzE, hrz, hzs⟩ := mem_halfOpenL_iff.mp hz1
  obtain ⟨_, hpz, hzq⟩ := mem_halfOpenL_iff.mp hz2
  refine set_eq_of_subset (th163 hp hq hr hs) fun x hx => ?_
  obtain ⟨hxE, hmin, hmax⟩ := mem_halfOpenL_iff.mp hx
  rw [XBOOLE_0.def3]
  rcases XXREAL_0.le_connected hxE hzE with hxz | hzx
  · rcases XXREAL_0.th15 r p with hEq | hEq
    · rw [hEq] at hmin; exact Or.inl (mem_halfOpenL_iff.mpr ⟨hxE, hmin, le_trans' hxE hzE hs hxz hzs⟩)
    · rw [hEq] at hmin; exact Or.inr (mem_halfOpenL_iff.mpr ⟨hxE, hmin, le_trans' hxE hzE hq hxz hzq⟩)
  · rcases XXREAL_0.th16 s q with hEq | hEq
    · rw [hEq] at hmax; exact Or.inl (mem_halfOpenL_iff.mpr ⟨hxE, lt_le_trans' hr hzE hxE hrz hzx, hmax⟩)
    · rw [hEq] at hmax; exact Or.inr (mem_halfOpenL_iff.mpr ⟨hxE, lt_le_trans' hp hzE hxE hpz hzx, hmax⟩)

theorem th165 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h1 : r ≤ᵉ s) (h2 : s ≤ᵉ t) : closedInt r s ∪ closedInt s t = closedInt r t := by
  refine set_eq_of_subset (XBOOLE_1.th8 (th34 hr ht hr hs (le_refl' hr) h2) (th34 hr ht hs ht h1 (le_refl' ht))) fun x hx => ?_
  obtain ⟨hxE, hrx, hxt⟩ := mem_closedInt_iff.mp hx; rw [XBOOLE_0.def3]
  rcases XXREAL_0.le_connected hxE hs with hxs | hsx
  · exact Or.inl (mem_closedInt_iff.mpr ⟨hxE, hrx, hxs⟩)
  · exact Or.inr (mem_closedInt_iff.mpr ⟨hxE, hsx, hxt⟩)

theorem th166 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h1 : r ≤ᵉ s) (h2 : s ≤ᵉ t) : halfOpenR r s ∪ closedInt s t = closedInt r t := by
  refine set_eq_of_subset (XBOOLE_1.th8 (th35 hr ht hr hs (le_refl' hr) h2) (th34 hr ht hs ht h1 (le_refl' ht))) fun x hx => ?_
  obtain ⟨hxE, hrx, hxt⟩ := mem_closedInt_iff.mp hx; rw [XBOOLE_0.def3]
  by_cases hsx : s ≤ᵉ x
  · exact Or.inr (mem_closedInt_iff.mpr ⟨hxE, hsx, hxt⟩)
  · exact Or.inl (mem_halfOpenR_iff.mpr ⟨hxE, hrx, lt_of_not_le' hxE hs hsx⟩)

theorem th167 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h1 : r ≤ᵉ s) (h2 : s ≤ᵉ t) : closedInt r s ∪ halfOpenL s t = closedInt r t := by
  refine set_eq_of_subset (XBOOLE_1.th8 (th34 hr ht hr hs (le_refl' hr) h2) (th36 hr ht hs ht h1 (le_refl' ht))) fun x hx => ?_
  obtain ⟨hxE, hrx, hxt⟩ := mem_closedInt_iff.mp hx; rw [XBOOLE_0.def3]
  by_cases hxs : x ≤ᵉ s
  · exact Or.inl (mem_closedInt_iff.mpr ⟨hxE, hrx, hxs⟩)
  · exact Or.inr (mem_halfOpenL_iff.mpr ⟨hxE, lt_of_not_le' hs hxE hxs, hxt⟩)

theorem th168 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h1 : r ≤ᵉ s) (h2 : s ≤ᵉ t) : halfOpenR r s ∪ halfOpenR s t = halfOpenR r t := by
  refine set_eq_of_subset (XBOOLE_1.th8 (th38 hr ht hr hs (le_refl' hr) h2) (th38 hr ht hs ht h1 (le_refl' ht))) fun x hx => ?_
  obtain ⟨hxE, hrx, hxt⟩ := mem_halfOpenR_iff.mp hx; rw [XBOOLE_0.def3]
  by_cases hsx : s ≤ᵉ x
  · exact Or.inr (mem_halfOpenR_iff.mpr ⟨hxE, hsx, hxt⟩)
  · exact Or.inl (mem_halfOpenR_iff.mpr ⟨hxE, hrx, lt_of_not_le' hxE hs hsx⟩)

theorem th169 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h1 : r ≤ᵉ s) (h2 : s <ᵉ t) : closedInt r s ∪ openInt s t = halfOpenR r t := by
  refine set_eq_of_subset (XBOOLE_1.th8 (th43 hr ht hr hs (le_refl' hr) h2) (th45 hr ht hs ht h1 (le_refl' ht))) fun x hx => ?_
  obtain ⟨hxE, hrx, hxt⟩ := mem_halfOpenR_iff.mp hx; rw [XBOOLE_0.def3]
  by_cases hxs : x ≤ᵉ s
  · exact Or.inl (mem_closedInt_iff.mpr ⟨hxE, hrx, hxs⟩)
  · exact Or.inr (mem_openInt_iff.mpr ⟨hxE, lt_of_not_le' hs hxE hxs, hxt⟩)

theorem th170 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h1 : r ≤ᵉ s) (h2 : s ≤ᵉ t) : halfOpenL r s ∪ halfOpenL s t = halfOpenL r t := by
  refine set_eq_of_subset (XBOOLE_1.th8 (th42 hr ht hr hs (le_refl' hr) h2) (th42 hr ht hs ht h1 (le_refl' ht))) fun x hx => ?_
  obtain ⟨hxE, hrx, hxt⟩ := mem_halfOpenL_iff.mp hx; rw [XBOOLE_0.def3]
  by_cases hxs : x ≤ᵉ s
  · exact Or.inl (mem_halfOpenL_iff.mpr ⟨hxE, hrx, hxs⟩)
  · exact Or.inr (mem_halfOpenL_iff.mpr ⟨hxE, lt_of_not_le' hs hxE hxs, hxt⟩)

theorem th171 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h1 : r ≤ᵉ s) (h2 : s <ᵉ t) : halfOpenL r s ∪ openInt s t = openInt r t := by
  refine set_eq_of_subset (XBOOLE_1.th8 (th49 hr ht hr hs (le_refl' hr) h2) (th46 hr ht hs ht h1 (le_refl' ht))) fun x hx => ?_
  obtain ⟨hxE, hrx, hxt⟩ := mem_openInt_iff.mp hx; rw [XBOOLE_0.def3]
  by_cases hxs : x ≤ᵉ s
  · exact Or.inl (mem_halfOpenL_iff.mpr ⟨hxE, hrx, hxs⟩)
  · exact Or.inr (mem_openInt_iff.mpr ⟨hxE, lt_of_not_le' hs hxE hxs, hxt⟩)

theorem th172 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h1 : r <ᵉ s) (h2 : s <ᵉ t) : halfOpenL r s ∪ halfOpenR s t = openInt r t := by
  refine set_eq_of_subset (XBOOLE_1.th8 (th49 hr ht hr hs (le_refl' hr) h2) (th48 hr ht hs ht h1 (le_refl' ht))) fun x hx => ?_
  obtain ⟨hxE, hrx, hxt⟩ := mem_openInt_iff.mp hx; rw [XBOOLE_0.def3]
  rcases XXREAL_0.le_connected hxE hs with hxs | hsx
  · exact Or.inl (mem_halfOpenL_iff.mpr ⟨hxE, hrx, hxs⟩)
  · exact Or.inr (mem_halfOpenR_iff.mpr ⟨hxE, hsx, hxt⟩)

theorem th173 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h1 : r <ᵉ s) (h2 : s <ᵉ t) : openInt r s ∪ halfOpenR s t = openInt r t := by
  refine set_eq_of_subset (XBOOLE_1.th8 (th46 hr ht hr hs (le_refl' hr) h2.1) (th48 hr ht hs ht h1 (le_refl' ht))) fun x hx => ?_
  obtain ⟨hxE, hrx, hxt⟩ := mem_openInt_iff.mp hx; rw [XBOOLE_0.def3]
  by_cases hsx : s ≤ᵉ x
  · exact Or.inr (mem_halfOpenR_iff.mpr ⟨hxE, hsx, hxt⟩)
  · exact Or.inl (mem_openInt_iff.mpr ⟨hxE, hrx, lt_of_not_le' hxE hs hsx⟩)

theorem th174 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ s) (h2 : r ≤ᵉ q) (h3 : s ≤ᵉ r) :
    closedInt p r ∪ closedInt s q = closedInt p q := by
  refine set_eq_of_subset (XBOOLE_1.th8 (th34 hp hq hp hr (le_refl' hp) h2) (th34 hp hq hs hq h1 (le_refl' hq))) fun x hx => ?_
  obtain ⟨hxE, hpx, hxq⟩ := mem_closedInt_iff.mp hx; rw [XBOOLE_0.def3]
  rcases XXREAL_0.le_connected hxE hr with hxr | hrx
  · exact Or.inl (mem_closedInt_iff.mpr ⟨hxE, hpx, hxr⟩)
  · exact Or.inr (mem_closedInt_iff.mpr ⟨hxE, le_trans' hs hr hxE h3 hrx, hxq⟩)

theorem th175 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ s) (h2 : r ≤ᵉ q) (h3 : s <ᵉ r) :
    halfOpenR p r ∪ halfOpenL s q = closedInt p q := by
  refine set_eq_of_subset (XBOOLE_1.th8 (th35 hp hq hp hr (le_refl' hp) h2) (th36 hp hq hs hq h1 (le_refl' hq))) fun x hx => ?_
  obtain ⟨hxE, hpx, hxq⟩ := mem_closedInt_iff.mp hx; rw [XBOOLE_0.def3]
  by_cases hrx : r ≤ᵉ x
  · exact Or.inr (mem_halfOpenL_iff.mpr ⟨hxE, lt_le_trans' hs hr hxE h3 hrx, hxq⟩)
  · exact Or.inl (mem_halfOpenR_iff.mpr ⟨hxE, hpx, lt_of_not_le' hxE hr hrx⟩)

theorem th176 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ s) (h2 : s ≤ᵉ r) (h3 : r <ᵉ q) :
    closedInt p r ∪ halfOpenR s q = halfOpenR p q := by
  refine set_eq_of_subset (XBOOLE_1.th8 (th43 hp hq hp hr (le_refl' hp) h3) (th38 hp hq hs hq h1 (le_refl' hq))) fun x hx => ?_
  obtain ⟨hxE, hpx, hxq⟩ := mem_halfOpenR_iff.mp hx; rw [XBOOLE_0.def3]
  rcases XXREAL_0.le_connected hxE hr with hxr | hrx
  · exact Or.inl (mem_closedInt_iff.mpr ⟨hxE, hpx, hxr⟩)
  · exact Or.inr (mem_halfOpenR_iff.mpr ⟨hxE, le_trans' hs hr hxE h2 hrx, hxq⟩)

theorem th177 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p <ᵉ s) (h2 : r ≤ᵉ q) (h3 : s ≤ᵉ r) :
    halfOpenL p r ∪ closedInt s q = halfOpenL p q := by
  refine set_eq_of_subset (XBOOLE_1.th8 (th42 hp hq hp hr (le_refl' hp) h2) (th39 hp hq hs hq h1 (le_refl' hq))) fun x hx => ?_
  obtain ⟨hxE, hpx, hxq⟩ := mem_halfOpenL_iff.mp hx; rw [XBOOLE_0.def3]
  rcases XXREAL_0.le_connected hxE hr with hxr | hrx
  · exact Or.inl (mem_halfOpenL_iff.mpr ⟨hxE, hpx, hxr⟩)
  · exact Or.inr (mem_closedInt_iff.mpr ⟨hxE, le_trans' hs hr hxE h3 hrx, hxq⟩)

theorem th178 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p <ᵉ s) (h2 : r <ᵉ q) (h3 : s ≤ᵉ r) :
    halfOpenL p r ∪ halfOpenR s q = openInt p q := by
  refine set_eq_of_subset (XBOOLE_1.th8 (th49 hp hq hp hr (le_refl' hp) h2) (th48 hp hq hs hq h1 (le_refl' hq))) fun x hx => ?_
  obtain ⟨hxE, hpx, hxq⟩ := mem_openInt_iff.mp hx; rw [XBOOLE_0.def3]
  rcases XXREAL_0.le_connected hxE hr with hxr | hrx
  · exact Or.inl (mem_halfOpenL_iff.mpr ⟨hxE, hpx, hxr⟩)
  · exact Or.inr (mem_halfOpenR_iff.mpr ⟨hxE, le_trans' hs hr hxE h3 hrx, hxq⟩)

theorem th179 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ r) (h2 : p ≤ᵉ s) (h3 : r ≤ᵉ q) (h4 : s ≤ᵉ q) :
    (halfOpenR p r ∪ closedInt r s) ∪ halfOpenL s q = closedInt p q := by
  rcases XXREAL_0.le_connected hr hs with hrs | hsr
  · rw [th166 hp hr hs h1 hrs, th167 hp hs hq h2 h4]
  · rw [XBOOLE_1.th4]
    have heq : closedInt r s ∪ halfOpenL s q ⊆ closedInt p q :=
      XBOOLE_1.th8 (th34 hp hq hr hs h1 h4) (th36 hp hq hs hq h2 (le_refl' hq))
    refine set_eq_of_subset (XBOOLE_1.th8 (th35 hp hq hp hr (le_refl' hp) h3) heq) fun x hx => ?_
    obtain ⟨hxE, hpx, hxq⟩ := mem_closedInt_iff.mp hx; rw [XBOOLE_0.def3, XBOOLE_0.def3]
    by_cases hxr : x <ᵉ r
    · exact Or.inl (mem_halfOpenR_iff.mpr ⟨hxE, hpx, hxr⟩)
    · have hrx := le_of_not_lt' hr hxE hxr
      by_cases hxs : x ≤ᵉ s
      · exact Or.inr (Or.inl (mem_closedInt_iff.mpr ⟨hxE, hrx, hxs⟩))
      · exact Or.inr (Or.inr (mem_halfOpenL_iff.mpr ⟨hxE, lt_of_not_le' hs hxE hxs, hxq⟩))

theorem th180 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p <ᵉ r) (h2 : p <ᵉ s) (h3 : r <ᵉ q) (h4 : s <ᵉ q) :
    (halfOpenL p r ∪ openInt r s) ∪ halfOpenR s q = openInt p q := by
  rcases XXREAL_0.le_connected hr hs with hrs | hsr
  · by_cases heq : r = s
    · subst heq; rw [th20 hr, union_empty]; exact th172 hp hr hq h1 h3
    · rw [th171 hp hr hs h1.1 ⟨hrs, heq⟩, th173 hp hs hq h2 h4]
  · refine set_eq_of_subset
      (XBOOLE_1.th8 (XBOOLE_1.th8 (th49 hp hq hp hr (le_refl' hp) h3) (th46 hp hq hr hs h1.1 h4.1))
        (th48 hp hq hs hq h2 (le_refl' hq))) fun x hx => ?_
    obtain ⟨hxE, hpx, hxq⟩ := mem_openInt_iff.mp hx; rw [XBOOLE_0.def3, XBOOLE_0.def3]
    rcases XXREAL_0.le_connected hxE hr with hxr | hrx
    · exact Or.inl (Or.inl (mem_halfOpenL_iff.mpr ⟨hxE, hpx, hxr⟩))
    · exact Or.inr (mem_halfOpenR_iff.mpr ⟨hxE, le_trans' hs hr hxE hsr hrx, hxq⟩)

theorem th181 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ r) (h2 : r ≤ᵉ s) (h3 : s ≤ᵉ q) :
    (closedInt p r ∪ openInt r s) ∪ closedInt s q = closedInt p q := by
  by_cases heq : r = s
  · subst heq; rw [th20 hr, union_empty]; exact th165 hp hr hq h1 h3
  · rw [th169 hp hr hs h1 ⟨h2, heq⟩, th166 hp hs hq (le_trans' hp hr hs h1 h2) h3]

/-! ## Interval differences `th182`–`th208` -/

theorem th182 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (_ht : isExtReal t)
    (h : r ≤ᵉ s) : closedInt r t \ closedInt r s = halfOpenL s t := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def5, mem_closedInt_iff, mem_closedInt_iff, mem_halfOpenL_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxt⟩, hnot⟩
    exact ⟨hxE, lt_of_not_le' hs hxE (fun hxs => hnot ⟨hxE, hrx, hxs⟩), hxt⟩
  · rintro ⟨hxE, hsx, hxt⟩
    exact ⟨⟨hxE, le_trans' hr hs hxE h hsx.1, hxt⟩, fun ⟨_, _, hxs⟩ => not_lt_of_le' hxE hs hxs hsx⟩

theorem th183 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (_ht : isExtReal t)
    (h : r ≤ᵉ s) : halfOpenR r t \ closedInt r s = openInt s t := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def5, mem_halfOpenR_iff, mem_closedInt_iff, mem_openInt_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxt⟩, hnot⟩
    exact ⟨hxE, lt_of_not_le' hs hxE (fun hxs => hnot ⟨hxE, hrx, hxs⟩), hxt⟩
  · rintro ⟨hxE, hsx, hxt⟩
    exact ⟨⟨hxE, le_trans' hr hs hxE h hsx.1, hxt⟩, fun ⟨_, _, hxs⟩ => not_lt_of_le' hxE hs hxs hsx⟩

theorem th184 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (_ht : isExtReal t)
    (h : r <ᵉ s) : closedInt r t \ halfOpenR r s = closedInt s t := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def5, mem_closedInt_iff, mem_halfOpenR_iff, mem_closedInt_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxt⟩, hnot⟩
    exact ⟨hxE, le_of_not_lt' hs hxE (fun hxs => hnot ⟨hxE, hrx, hxs⟩), hxt⟩
  · rintro ⟨hxE, hsx, hxt⟩
    exact ⟨⟨hxE, le_trans' hr hs hxE h.1 hsx, hxt⟩, fun ⟨_, _, hxs⟩ => not_lt_of_le' hs hxE hsx hxs⟩

theorem th185 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (_ht : isExtReal t)
    (h : r <ᵉ s) : halfOpenR r t \ halfOpenR r s = halfOpenR s t := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def5, mem_halfOpenR_iff, mem_halfOpenR_iff, mem_halfOpenR_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxt⟩, hnot⟩
    exact ⟨hxE, le_of_not_lt' hs hxE (fun hxs => hnot ⟨hxE, hrx, hxs⟩), hxt⟩
  · rintro ⟨hxE, hsx, hxt⟩
    exact ⟨⟨hxE, le_trans' hr hs hxE h.1 hsx, hxt⟩, fun ⟨_, _, hxs⟩ => not_lt_of_le' hs hxE hsx hxs⟩

theorem th186 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h : r ≤ᵉ s) : closedInt r t \ closedInt r s = halfOpenL s t :=
  th182 hr hs ht h

theorem th187 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (_ht : isExtReal t)
    (h : r <ᵉ s) : openInt r t \ halfOpenL r s = openInt s t := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def5, mem_openInt_iff, mem_halfOpenL_iff, mem_openInt_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxt⟩, hnot⟩
    exact ⟨hxE, lt_of_not_le' hs hxE (fun hxs => hnot ⟨hxE, hrx, hxs⟩), hxt⟩
  · rintro ⟨hxE, hsx, hxt⟩
    exact ⟨⟨hxE, lt_trans' hr hs hxE h hsx, hxt⟩, fun ⟨_, _, hxs⟩ => not_lt_of_le' hxE hs hxs hsx⟩

theorem th188 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (_ht : isExtReal t)
    (h : r <ᵉ s) : halfOpenL r t \ openInt r s = closedInt s t := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def5, mem_halfOpenL_iff, mem_openInt_iff, mem_closedInt_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxt⟩, hnot⟩
    exact ⟨hxE, le_of_not_lt' hs hxE (fun hxs => hnot ⟨hxE, hrx, hxs⟩), hxt⟩
  · rintro ⟨hxE, hsx, hxt⟩
    exact ⟨⟨hxE, lt_le_trans' hr hs hxE h hsx, hxt⟩, fun ⟨_, _, hxs⟩ => not_lt_of_le' hs hxE hsx hxs⟩

theorem th189 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (_ht : isExtReal t)
    (h : r <ᵉ s) : openInt r t \ openInt r s = halfOpenR s t := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def5, mem_openInt_iff, mem_openInt_iff, mem_halfOpenR_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxt⟩, hnot⟩
    exact ⟨hxE, le_of_not_lt' hs hxE (fun hxs => hnot ⟨hxE, hrx, hxs⟩), hxt⟩
  · rintro ⟨hxE, hsx, hxt⟩
    exact ⟨⟨hxE, lt_le_trans' hr hs hxE h hsx, hxt⟩, fun ⟨_, _, hxs⟩ => not_lt_of_le' hs hxE hsx hxs⟩

theorem th190 {r s t : TarskiSet.{u}} (_hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h : s ≤ᵉ t) : closedInt r t \ closedInt s t = halfOpenR r s := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def5, mem_closedInt_iff, mem_closedInt_iff, mem_halfOpenR_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxt⟩, hnot⟩
    exact ⟨hxE, hrx, lt_of_not_le' hxE hs (fun hsx => hnot ⟨hxE, hsx, hxt⟩)⟩
  · rintro ⟨hxE, hrx, hxs⟩
    exact ⟨⟨hxE, hrx, le_trans' hxE hs ht hxs.1 h⟩, fun ⟨_, hsx, _⟩ => not_lt_of_le' hs hxE hsx hxs⟩

theorem th191 {r s t : TarskiSet.{u}} (_hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h : s ≤ᵉ t) : halfOpenL r t \ closedInt s t = openInt r s := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def5, mem_halfOpenL_iff, mem_closedInt_iff, mem_openInt_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxt⟩, hnot⟩
    exact ⟨hxE, hrx, lt_of_not_le' hxE hs (fun hsx => hnot ⟨hxE, hsx, hxt⟩)⟩
  · rintro ⟨hxE, hrx, hxs⟩
    exact ⟨⟨hxE, hrx, le_trans' hxE hs ht hxs.1 h⟩, fun ⟨_, hsx, _⟩ => not_lt_of_le' hs hxE hsx hxs⟩

theorem th192 {r s t : TarskiSet.{u}} (_hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h : s <ᵉ t) : closedInt r t \ halfOpenL s t = closedInt r s := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def5, mem_closedInt_iff, mem_halfOpenL_iff, mem_closedInt_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxt⟩, hnot⟩
    exact ⟨hxE, hrx, le_of_not_lt' hxE hs (fun hsx => hnot ⟨hxE, hsx, hxt⟩)⟩
  · rintro ⟨hxE, hrx, hxs⟩
    exact ⟨⟨hxE, hrx, le_trans' hxE hs ht hxs h.1⟩, fun ⟨_, hsx, _⟩ => not_lt_of_le' hxE hs hxs hsx⟩

theorem th193 {r s t : TarskiSet.{u}} (_hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h : s <ᵉ t) : halfOpenL r t \ halfOpenL s t = halfOpenL r s := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def5, mem_halfOpenL_iff, mem_halfOpenL_iff, mem_halfOpenL_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxt⟩, hnot⟩
    exact ⟨hxE, hrx, le_of_not_lt' hxE hs (fun hsx => hnot ⟨hxE, hsx, hxt⟩)⟩
  · rintro ⟨hxE, hrx, hxs⟩
    exact ⟨⟨hxE, hrx, le_trans' hxE hs ht hxs h.1⟩, fun ⟨_, hsx, _⟩ => not_lt_of_le' hxE hs hxs hsx⟩

theorem th194 {r s t : TarskiSet.{u}} (_hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h : s <ᵉ t) : halfOpenR r t \ halfOpenR s t = halfOpenR r s := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def5, mem_halfOpenR_iff, mem_halfOpenR_iff, mem_halfOpenR_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxt⟩, hnot⟩
    exact ⟨hxE, hrx, lt_of_not_le' hxE hs (fun hsx => hnot ⟨hxE, hsx, hxt⟩)⟩
  · rintro ⟨hxE, hrx, hxs⟩
    exact ⟨⟨hxE, hrx, lt_trans' hxE hs ht hxs h⟩, fun ⟨_, hsx, _⟩ => not_lt_of_le' hs hxE hsx hxs⟩

theorem th195 {r s t : TarskiSet.{u}} (_hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h : s <ᵉ t) : openInt r t \ halfOpenR s t = openInt r s := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def5, mem_openInt_iff, mem_halfOpenR_iff, mem_openInt_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxt⟩, hnot⟩
    exact ⟨hxE, hrx, lt_of_not_le' hxE hs (fun hsx => hnot ⟨hxE, hsx, hxt⟩)⟩
  · rintro ⟨hxE, hrx, hxs⟩
    exact ⟨⟨hxE, hrx, lt_trans' hxE hs ht hxs h⟩, fun ⟨_, hsx, _⟩ => not_lt_of_le' hs hxE hsx hxs⟩

theorem th196 {r s t : TarskiSet.{u}} (_hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h : s <ᵉ t) : halfOpenR r t \ openInt s t = closedInt r s := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def5, mem_halfOpenR_iff, mem_openInt_iff, mem_closedInt_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxt⟩, hnot⟩
    exact ⟨hxE, hrx, le_of_not_lt' hxE hs (fun hsx => hnot ⟨hxE, hsx, hxt⟩)⟩
  · rintro ⟨hxE, hrx, hxs⟩
    exact ⟨⟨hxE, hrx, le_lt_trans' hxE hs ht hxs h⟩, fun ⟨_, hsx, _⟩ => not_lt_of_le' hxE hs hxs hsx⟩

theorem th197 {r s t : TarskiSet.{u}} (_hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h : s <ᵉ t) : openInt r t \ openInt s t = halfOpenL r s := by
  refine TARSKI.th1 fun x => ?_; rw [XBOOLE_0.def5, mem_openInt_iff, mem_openInt_iff, mem_halfOpenL_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxt⟩, hnot⟩
    exact ⟨hxE, hrx, le_of_not_lt' hxE hs (fun hsx => hnot ⟨hxE, hsx, hxt⟩)⟩
  · rintro ⟨hxE, hrx, hxs⟩
    exact ⟨⟨hxE, hrx, le_lt_trans' hxE hs ht hxs h⟩, fun ⟨_, hsx, _⟩ => not_lt_of_le' hxE hs hxs hsx⟩

theorem th198 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hm : XBOOLE_0.meets (halfOpenR p q) (halfOpenR r s)) :
    halfOpenR p q \ halfOpenR r s = halfOpenR p r ∪ halfOpenR s q := by
  obtain ⟨z, hz1, hz2⟩ := (XBOOLE_0.th3 _ _).mp hm
  obtain ⟨hzE, hpz, hzq⟩ := mem_halfOpenR_iff.mp hz1
  obtain ⟨_, hrz, hzs⟩ := mem_halfOpenR_iff.mp hz2
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def3, mem_halfOpenR_iff, mem_halfOpenR_iff, mem_halfOpenR_iff, mem_halfOpenR_iff]
  constructor
  · rintro ⟨⟨hxE, hpx, hxq⟩, hnot⟩
    by_cases hxr : x <ᵉ r
    · exact Or.inl ⟨hxE, hpx, hxr⟩
    · have hrx := le_of_not_lt' hr hxE hxr
      exact Or.inr ⟨hxE, le_of_not_lt' hs hxE (fun hxs => hnot ⟨hxE, hrx, hxs⟩), hxq⟩
  · rintro (⟨hxE, hpx, hxr⟩ | ⟨hxE, hsx, hxq⟩)
    · exact ⟨⟨hxE, hpx, lt_trans' hxE hr hq hxr (le_lt_trans' hr hzE hq hrz hzq)⟩,
             fun ⟨_, hrx, _⟩ => not_lt_of_le' hr hxE hrx hxr⟩
    · exact ⟨⟨hxE, le_trans' hp hs hxE (le_trans' hp hzE hs hpz hzs.1) hsx, hxq⟩,
             fun ⟨_, _, hxs⟩ => not_lt_of_le' hs hxE hsx hxs⟩

theorem th199 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (hm : XBOOLE_0.meets (halfOpenL p q) (halfOpenL r s)) :
    halfOpenL p q \ halfOpenL r s = halfOpenL p r ∪ halfOpenL s q := by
  obtain ⟨z, hz1, hz2⟩ := (XBOOLE_0.th3 _ _).mp hm
  obtain ⟨hzE, hpz, hzq⟩ := mem_halfOpenL_iff.mp hz1
  obtain ⟨_, hrz, hzs⟩ := mem_halfOpenL_iff.mp hz2
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def3, mem_halfOpenL_iff, mem_halfOpenL_iff, mem_halfOpenL_iff, mem_halfOpenL_iff]
  constructor
  · rintro ⟨⟨hxE, hpx, hxq⟩, hnot⟩
    by_cases hxr : x ≤ᵉ r
    · exact Or.inl ⟨hxE, hpx, hxr⟩
    · have hrx := lt_of_not_le' hr hxE hxr
      exact Or.inr ⟨hxE, lt_of_not_le' hs hxE (fun hxs => hnot ⟨hxE, hrx, hxs⟩), hxq⟩
  · rintro (⟨hxE, hpx, hxr⟩ | ⟨hxE, hsx, hxq⟩)
    · exact ⟨⟨hxE, hpx, le_trans' hxE hr hq hxr (le_trans' hr hzE hq hrz.1 hzq)⟩,
             fun ⟨_, hrx, _⟩ => not_lt_of_le' hxE hr hxr hrx⟩
    · exact ⟨⟨hxE, lt_trans' hp hs hxE (lt_le_trans' hp hzE hs hpz hzs) hsx, hxq⟩,
             fun ⟨_, _, hxs⟩ => not_lt_of_le' hxE hs hxs hsx⟩

theorem th200 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : p ≤ᵉ r) (h2 : s ≤ᵉ q) :
    closedInt p q \ (closedInt p r ∪ closedInt s q) = openInt r s := by
  rw [← XBOOLE_1.th41, th182 hp hr hq h1, th191 hr hs hq h2]

theorem th201 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h1 : r ≤ᵉ s) (h2 : s ≤ᵉ t) : closedInt r t \ TARSKI.singleton s = halfOpenR r s ∪ halfOpenL s t := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def3, TARSKI.def1, mem_closedInt_iff, mem_halfOpenR_iff, mem_halfOpenL_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxt⟩, hne⟩
    rcases XXREAL_0.le_connected hxE hs with hxs | hsx
    · exact Or.inl ⟨hxE, hrx, ⟨hxs, hne⟩⟩
    · exact Or.inr ⟨hxE, ⟨hsx, Ne.symm hne⟩, hxt⟩
  · rintro (⟨hxE, hrx, hxs⟩ | ⟨hxE, hsx, hxt⟩)
    · exact ⟨⟨hxE, hrx, le_trans' hxE hs ht hxs.1 h2⟩, hxs.2⟩
    · exact ⟨⟨hxE, le_trans' hr hs hxE h1 hsx.1, hxt⟩, Ne.symm hsx.2⟩

theorem th202 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h1 : r ≤ᵉ s) (h2 : s <ᵉ t) : halfOpenR r t \ TARSKI.singleton s = halfOpenR r s ∪ openInt s t := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def3, TARSKI.def1, mem_halfOpenR_iff, mem_halfOpenR_iff, mem_openInt_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxt⟩, hne⟩
    rcases XXREAL_0.le_connected hxE hs with hxs | hsx
    · exact Or.inl ⟨hxE, hrx, ⟨hxs, hne⟩⟩
    · exact Or.inr ⟨hxE, ⟨hsx, Ne.symm hne⟩, hxt⟩
  · rintro (⟨hxE, hrx, hxs⟩ | ⟨hxE, hsx, hxt⟩)
    · exact ⟨⟨hxE, hrx, lt_trans' hxE hs ht hxs h2⟩, hxs.2⟩
    · exact ⟨⟨hxE, le_trans' hr hs hxE h1 hsx.1, hxt⟩, Ne.symm hsx.2⟩

theorem th203 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h1 : r <ᵉ s) (h2 : s ≤ᵉ t) : halfOpenL r t \ TARSKI.singleton s = openInt r s ∪ halfOpenL s t := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def3, TARSKI.def1, mem_halfOpenL_iff, mem_openInt_iff, mem_halfOpenL_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxt⟩, hne⟩
    rcases XXREAL_0.le_connected hxE hs with hxs | hsx
    · exact Or.inl ⟨hxE, hrx, ⟨hxs, hne⟩⟩
    · exact Or.inr ⟨hxE, ⟨hsx, Ne.symm hne⟩, hxt⟩
  · rintro (⟨hxE, hrx, hxs⟩ | ⟨hxE, hsx, hxt⟩)
    · exact ⟨⟨hxE, hrx, le_trans' hxE hs ht hxs.1 h2⟩, hxs.2⟩
    · exact ⟨⟨hxE, lt_trans' hr hs hxE h1 hsx, hxt⟩, Ne.symm hsx.2⟩

theorem th204 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h1 : r <ᵉ s) (h2 : s <ᵉ t) : openInt r t \ TARSKI.singleton s = openInt r s ∪ openInt s t := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def3, TARSKI.def1, mem_openInt_iff, mem_openInt_iff, mem_openInt_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxt⟩, hne⟩
    rcases XXREAL_0.le_connected hxE hs with hxs | hsx
    · exact Or.inl ⟨hxE, hrx, ⟨hxs, hne⟩⟩
    · exact Or.inr ⟨hxE, ⟨hsx, Ne.symm hne⟩, hxt⟩
  · rintro (⟨hxE, hrx, hxs⟩ | ⟨hxE, hsx, hxt⟩)
    · exact ⟨⟨hxE, hrx, lt_trans' hxE hs ht hxs h2⟩, hxs.2⟩
    · exact ⟨⟨hxE, lt_trans' hr hs hxE h1 hsx, hxt⟩, Ne.symm hsx.2⟩

theorem th205 (r s t : TarskiSet.{u}) : s ∉ openInt r s ∪ openInt s t := by
  intro h; rcases (XBOOLE_0.def3 _ _ _).mp h with h1 | h2
  · exact (th16 h1).2.2 rfl
  · exact (th16 h2).2.1 rfl

theorem th206 (r s t : TarskiSet.{u}) : s ∉ halfOpenR r s ∪ openInt s t := by
  intro h; rcases (XBOOLE_0.def3 _ _ _).mp h with h1 | h2
  · exact (th13 h1).2 rfl
  · exact (th16 h2).2.1 rfl

theorem th207 (r s t : TarskiSet.{u}) : s ∉ openInt r s ∪ halfOpenL s t := by
  intro h; rcases (XBOOLE_0.def3 _ _ _).mp h with h1 | h2
  · exact (th16 h1).2.2 rfl
  · exact (th12 h2).2 rfl

theorem th208 (r s t : TarskiSet.{u}) : s ∉ halfOpenR r s ∪ halfOpenL s t := by
  intro h; rcases (XBOOLE_0.def3 _ _ _).mp h with h1 | h2
  · exact (th13 h1).2 rfl
  · exact (th12 h2).2 rfl


/-! ## Extended-real infinity and `REAL` identities `th209`–`th228` + `real-membered` registrations -/

theorem th209 : closedInt (XXREAL_0.negInfty : TarskiSet.{u}) XXREAL_0.posInfty = NUMBERS.ExtREAL :=
  TARSKI.th1 fun x => ⟨fun hx => (mem_closedInt_iff.mp hx).1,
    fun hx => mem_closedInt_iff.mpr ⟨hx, XXREAL_0.th5 x, XXREAL_0.th3 x⟩⟩

theorem th210 {p : TarskiSet.{u}} (hp : isExtReal p) : openInt p XXREAL_0.negInfty = ∅ :=
  th28 XXREAL_0.negInfty_isExtReal hp (XXREAL_0.th5 p)

theorem th211 {p : TarskiSet.{u}} (hp : isExtReal p) : halfOpenR p XXREAL_0.negInfty = ∅ :=
  th27 XXREAL_0.negInfty_isExtReal hp (XXREAL_0.th5 p)

theorem th212 {p : TarskiSet.{u}} (hp : isExtReal p) : halfOpenL p XXREAL_0.negInfty = ∅ :=
  th26 XXREAL_0.negInfty_isExtReal hp (XXREAL_0.th5 p)

theorem th213 {p : TarskiSet.{u}} (hp : isExtReal p) (hne : p ≠ XXREAL_0.negInfty) :
    closedInt p XXREAL_0.negInfty = ∅ :=
  th29 XXREAL_0.negInfty_isExtReal hp ⟨XXREAL_0.th5 p, Ne.symm hne⟩

theorem th214 {p : TarskiSet.{u}} (hp : isExtReal p) : openInt XXREAL_0.posInfty p = ∅ :=
  th28 hp XXREAL_0.posInfty_isExtReal (XXREAL_0.th3 p)

theorem th215 {p : TarskiSet.{u}} (hp : isExtReal p) : halfOpenR XXREAL_0.posInfty p = ∅ :=
  th27 hp XXREAL_0.posInfty_isExtReal (XXREAL_0.th3 p)

theorem th216 {p : TarskiSet.{u}} (hp : isExtReal p) : halfOpenL XXREAL_0.posInfty p = ∅ :=
  th26 hp XXREAL_0.posInfty_isExtReal (XXREAL_0.th3 p)

theorem th217 {p : TarskiSet.{u}} (hp : isExtReal p) (hne : p ≠ XXREAL_0.posInfty) :
    closedInt XXREAL_0.posInfty p = ∅ :=
  th29 hp XXREAL_0.posInfty_isExtReal ⟨XXREAL_0.th3 p, hne⟩

theorem th218 {p q : TarskiSet.{u}} (hp : isExtReal p) (h : q <ᵉ p) :
    p ∈ halfOpenL q XXREAL_0.posInfty :=
  mem_halfOpenL_iff.mpr ⟨hp, h, XXREAL_0.th3 p⟩

theorem th219 {p q : TarskiSet.{u}} (hp : isExtReal p) (h : q ≤ᵉ p) :
    p ∈ closedInt q XXREAL_0.posInfty :=
  mem_closedInt_iff.mpr ⟨hp, h, XXREAL_0.th3 p⟩

theorem th220 {p q : TarskiSet.{u}} (hp : isExtReal p) (h : p ≤ᵉ q) :
    p ∈ closedInt XXREAL_0.negInfty q :=
  mem_closedInt_iff.mpr ⟨hp, XXREAL_0.th5 p, h⟩

theorem th221 {p q : TarskiSet.{u}} (hp : isExtReal p) (h : p <ᵉ q) :
    p ∈ halfOpenR XXREAL_0.negInfty q :=
  mem_halfOpenR_iff.mpr ⟨hp, XXREAL_0.th5 p, h⟩

theorem th222 {p q : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (h : p ≤ᵉ q) :
    closedInt p q = closedInt p q ∪ closedInt q p := by
  by_cases heq : p = q
  · subst heq; exact (XBOOLE_0.union_idem _).symm
  · rw [th29 hp hq ⟨h, heq⟩, union_empty]

theorem th223 {p r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h1 : r ≤ᵉ s) (h2 : s ≤ᵉ t) : r ∉ openInt s t ∪ openInt t p := by
  intro h; rcases (XBOOLE_0.def3 _ _ _).mp h with h3 | h4
  · exact not_lt_of_le' hr hs h1 (mem_openInt_iff.mp h3).2.1
  · exact not_lt_of_le' hr ht (le_trans' hr hs ht h1 h2) (mem_openInt_iff.mp h4).2.1

theorem th224 : (NUMBERS.REAL : TarskiSet.{u}) = openInt XXREAL_0.negInfty XXREAL_0.posInfty := by
  refine TARSKI.th1 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · exact mem_openInt_iff.mpr ⟨real_isExtReal hx, XXREAL_0.th12 hx, XXREAL_0.th9 hx⟩
  · obtain ⟨hxE, h1, h2⟩ := mem_openInt_iff.mp hx
    rcases XXREAL_0.th14 hxE with hxR | rfl | rfl
    · exact hxR
    · exact (lt_irrefl' h2).elim
    · exact (lt_irrefl' h1).elim

theorem th225 {p q : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) :
    openInt p q ⊆ NUMBERS.REAL := by
  rw [th224]; exact th46 XXREAL_0.negInfty_isExtReal XXREAL_0.posInfty_isExtReal hp hq
    (XXREAL_0.th5 p) (XXREAL_0.th3 q)

theorem th226 {p q : TarskiSet.{u}} (hp : isReal p) (hq : isExtReal q) :
    halfOpenR p q ⊆ NUMBERS.REAL := by
  rw [th224]; exact th48 XXREAL_0.negInfty_isExtReal XXREAL_0.posInfty_isExtReal (real_isExtReal hp) hq
    (XXREAL_0.th12 hp) (XXREAL_0.th3 q)

theorem th227 {p q : TarskiSet.{u}} (hp : isExtReal p) (hq : isReal q) :
    halfOpenL p q ⊆ NUMBERS.REAL := by
  rw [th224]; exact th49 XXREAL_0.negInfty_isExtReal XXREAL_0.posInfty_isExtReal hp (real_isExtReal hq)
    (XXREAL_0.th5 p) (XXREAL_0.th9 hq)

theorem th228 {p q : TarskiSet.{u}} (hp : isReal p) (hq : isReal q) :
    closedInt p q ⊆ NUMBERS.REAL := by
  rw [th224]; exact th47 XXREAL_0.negInfty_isExtReal XXREAL_0.posInfty_isExtReal
    (real_isExtReal hp) (real_isExtReal hq) (XXREAL_0.th12 hp) (XXREAL_0.th9 hq)

/-- Registration: `].p,q.[` is real-membered. -/
theorem openInt_isRealMembered {p q : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) :
    MEMBERED.isRealMembered (openInt p q) :=
  fun x hx => th225 hp hq x hx

/-- Registration: `[.p,q.[` is real-membered when `p` is real. -/
theorem halfOpenR_isRealMembered {p q : TarskiSet.{u}} (hp : isReal p) (hq : isExtReal q) :
    MEMBERED.isRealMembered (halfOpenR p q) :=
  fun x hx => th226 hp hq x hx

/-- Registration: `].p,q.]` is real-membered when `q` is real. -/
theorem halfOpenL_isRealMembered {p q : TarskiSet.{u}} (hp : isExtReal p) (hq : isReal q) :
    MEMBERED.isRealMembered (halfOpenL p q) :=
  fun x hx => th227 hp hq x hx

/-- Registration: `[.p,q.]` is real-membered when `p, q` are real. -/
theorem closedInt_isRealMembered {p q : TarskiSet.{u}} (hp : isReal p) (hq : isReal q) :
    MEMBERED.isRealMembered (closedInt p q) :=
  fun x hx => th228 hp hq x hx

/-! ## Ray characterizations `th229`–`th236` -/

theorem th229 {s : TarskiSet.{u}} (hs : isExtReal s) :
    openInt XXREAL_0.negInfty s = sepSet NUMBERS.REAL (fun g => g <ᵉ s) := by
  refine TARSKI.th1 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · exact (sepSet_iff _ _ _).mpr ⟨th225 XXREAL_0.negInfty_isExtReal hs x hx, (mem_openInt_iff.mp hx).2.2⟩
  · obtain ⟨hxR, hxs⟩ := (sepSet_iff _ _ _).mp hx
    exact mem_openInt_iff.mpr ⟨real_isExtReal hxR, XXREAL_0.th12 hxR, hxs⟩

theorem th230 {s : TarskiSet.{u}} (hs : isExtReal s) :
    openInt s XXREAL_0.posInfty = sepSet NUMBERS.REAL (fun g => s <ᵉ g) := by
  refine TARSKI.th1 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · exact (sepSet_iff _ _ _).mpr ⟨th225 hs XXREAL_0.posInfty_isExtReal x hx, (mem_openInt_iff.mp hx).2.1⟩
  · obtain ⟨hxR, hsx⟩ := (sepSet_iff _ _ _).mp hx
    exact mem_openInt_iff.mpr ⟨real_isExtReal hxR, hsx, XXREAL_0.th9 hxR⟩

theorem th231 {s : TarskiSet.{u}} (hs : isReal s) :
    halfOpenL XXREAL_0.negInfty s = sepSet NUMBERS.REAL (fun g => g ≤ᵉ s) := by
  refine TARSKI.th1 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · exact (sepSet_iff _ _ _).mpr ⟨th227 XXREAL_0.negInfty_isExtReal hs x hx, (mem_halfOpenL_iff.mp hx).2.2⟩
  · obtain ⟨hxR, hxs⟩ := (sepSet_iff _ _ _).mp hx
    exact mem_halfOpenL_iff.mpr ⟨real_isExtReal hxR, XXREAL_0.th12 hxR, hxs⟩

theorem th232 {s : TarskiSet.{u}} (hs : isReal s) :
    halfOpenR s XXREAL_0.posInfty = sepSet NUMBERS.REAL (fun g => s ≤ᵉ g) := by
  refine TARSKI.th1 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · exact (sepSet_iff _ _ _).mpr ⟨th226 hs XXREAL_0.posInfty_isExtReal x hx, (mem_halfOpenR_iff.mp hx).2.1⟩
  · obtain ⟨hxR, hsx⟩ := (sepSet_iff _ _ _).mp hx
    exact mem_halfOpenR_iff.mpr ⟨real_isExtReal hxR, hsx, XXREAL_0.th9 hxR⟩

theorem th233 {x u : TarskiSet.{u}} (hx : isReal x) :
    x ∈ openInt XXREAL_0.negInfty u ↔ x <ᵉ u :=
  ⟨fun h => (mem_openInt_iff.mp h).2.2, fun h => mem_openInt_iff.mpr ⟨real_isExtReal hx, XXREAL_0.th12 hx, h⟩⟩

theorem th234 {x u : TarskiSet.{u}} (hx : isReal x) :
    x ∈ halfOpenL XXREAL_0.negInfty u ↔ x ≤ᵉ u :=
  ⟨fun h => (mem_halfOpenL_iff.mp h).2.2, fun h => mem_halfOpenL_iff.mpr ⟨real_isExtReal hx, XXREAL_0.th12 hx, h⟩⟩

theorem th235 {x u : TarskiSet.{u}} (hx : isReal x) :
    x ∈ openInt u XXREAL_0.posInfty ↔ u <ᵉ x :=
  ⟨fun h => (mem_openInt_iff.mp h).2.1, fun h => mem_openInt_iff.mpr ⟨real_isExtReal hx, h, XXREAL_0.th9 hx⟩⟩

theorem th236 {x u : TarskiSet.{u}} (hx : isReal x) :
    x ∈ halfOpenR u XXREAL_0.posInfty ↔ u ≤ᵉ x :=
  ⟨fun h => (mem_halfOpenR_iff.mp h).2.1, fun h => mem_halfOpenR_iff.mpr ⟨real_isExtReal hx, h, XXREAL_0.th9 hx⟩⟩

/-! ## Ray inclusion theorems `th237`–`th268` -/

theorem th237 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s)
    (h : p ≤ᵉ r) : closedInt r s ⊆ closedInt p XXREAL_0.posInfty :=
  th34 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 s)

theorem th238 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s)
    (h : p ≤ᵉ r) : halfOpenR r s ⊆ closedInt p XXREAL_0.posInfty :=
  th35 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 s)

theorem th239 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s)
    (h : p ≤ᵉ r) : halfOpenL r s ⊆ closedInt p XXREAL_0.posInfty :=
  th36 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 s)

theorem th240 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s)
    (h : p ≤ᵉ r) : openInt r s ⊆ closedInt p XXREAL_0.posInfty :=
  th37 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 s)

theorem th241 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s)
    (h : p ≤ᵉ r) : halfOpenR r s ⊆ halfOpenR p XXREAL_0.posInfty :=
  th38 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 s)

theorem th242 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s)
    (h : p <ᵉ r) : closedInt r s ⊆ halfOpenL p XXREAL_0.posInfty :=
  th39 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 s)

theorem th243 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s)
    (h : p <ᵉ r) : halfOpenR r s ⊆ halfOpenL p XXREAL_0.posInfty :=
  th40 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 s)

theorem th244 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s)
    (h : p ≤ᵉ r) : openInt r s ⊆ halfOpenL p XXREAL_0.posInfty :=
  th41 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 s)

theorem th245 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s)
    (h : p ≤ᵉ r) : halfOpenL r s ⊆ halfOpenL p XXREAL_0.posInfty :=
  th42 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 s)

theorem th246 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s)
    (h : p ≤ᵉ r) : openInt r s ⊆ halfOpenR p XXREAL_0.posInfty :=
  th45 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 s)

theorem th247 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s)
    (h : p ≤ᵉ r) : openInt r s ⊆ openInt p XXREAL_0.posInfty :=
  th46 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 s)

theorem th248 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s)
    (h : p <ᵉ r) : halfOpenR r s ⊆ openInt p XXREAL_0.posInfty :=
  th48 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 s)

theorem th249 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isReal s)
    (h : p <ᵉ r) : closedInt r s ⊆ openInt p XXREAL_0.posInfty :=
  th47 hp XXREAL_0.posInfty_isExtReal hr (real_isExtReal hs) h (XXREAL_0.th9 hs)

theorem th250 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isReal s)
    (h : p ≤ᵉ r) : halfOpenL r s ⊆ openInt p XXREAL_0.posInfty :=
  th49 hp XXREAL_0.posInfty_isExtReal hr (real_isExtReal hs) h (XXREAL_0.th9 hs)

theorem th251 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isReal s)
    (h : p ≤ᵉ r) : closedInt r s ⊆ halfOpenR p XXREAL_0.posInfty :=
  th43 hp XXREAL_0.posInfty_isExtReal hr (real_isExtReal hs) h (XXREAL_0.th9 hs)

theorem th252 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isReal s)
    (h : p ≤ᵉ r) : halfOpenL r s ⊆ halfOpenR p XXREAL_0.posInfty :=
  th44 hp XXREAL_0.posInfty_isExtReal hr (real_isExtReal hs) h (XXREAL_0.th9 hs)

theorem th253 {q r s : TarskiSet.{u}} (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h : s ≤ᵉ q) : closedInt r s ⊆ closedInt XXREAL_0.negInfty q :=
  th34 XXREAL_0.negInfty_isExtReal hq hr hs (XXREAL_0.th5 r) h

theorem th254 {q r s : TarskiSet.{u}} (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h : s ≤ᵉ q) : halfOpenR r s ⊆ closedInt XXREAL_0.negInfty q :=
  th35 XXREAL_0.negInfty_isExtReal hq hr hs (XXREAL_0.th5 r) h

theorem th255 {q r s : TarskiSet.{u}} (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h : s ≤ᵉ q) : halfOpenL r s ⊆ closedInt XXREAL_0.negInfty q :=
  th36 XXREAL_0.negInfty_isExtReal hq hr hs (XXREAL_0.th5 r) h

theorem th256 {q r s : TarskiSet.{u}} (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h : s ≤ᵉ q) : openInt r s ⊆ closedInt XXREAL_0.negInfty q :=
  th37 XXREAL_0.negInfty_isExtReal hq hr hs (XXREAL_0.th5 r) h

theorem th257 {q r s : TarskiSet.{u}} (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h : s ≤ᵉ q) : halfOpenR r s ⊆ halfOpenR XXREAL_0.negInfty q :=
  th38 XXREAL_0.negInfty_isExtReal hq hr hs (XXREAL_0.th5 r) h

theorem th258 {q r s : TarskiSet.{u}} (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h : s ≤ᵉ q) : openInt r s ⊆ halfOpenL XXREAL_0.negInfty q :=
  th41 XXREAL_0.negInfty_isExtReal hq hr hs (XXREAL_0.th5 r) h

theorem th259 {q r s : TarskiSet.{u}} (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h : s ≤ᵉ q) : halfOpenL r s ⊆ halfOpenL XXREAL_0.negInfty q :=
  th42 XXREAL_0.negInfty_isExtReal hq hr hs (XXREAL_0.th5 r) h

theorem th260 {q r s : TarskiSet.{u}} (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h : s <ᵉ q) : closedInt r s ⊆ halfOpenR XXREAL_0.negInfty q :=
  th43 XXREAL_0.negInfty_isExtReal hq hr hs (XXREAL_0.th5 r) h

theorem th261 {q r s : TarskiSet.{u}} (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h : s <ᵉ q) : halfOpenL r s ⊆ halfOpenR XXREAL_0.negInfty q :=
  th44 XXREAL_0.negInfty_isExtReal hq hr hs (XXREAL_0.th5 r) h

theorem th262 {q r s : TarskiSet.{u}} (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h : s ≤ᵉ q) : openInt r s ⊆ halfOpenR XXREAL_0.negInfty q :=
  th45 XXREAL_0.negInfty_isExtReal hq hr hs (XXREAL_0.th5 r) h

theorem th263 {q r s : TarskiSet.{u}} (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h : s ≤ᵉ q) : openInt r s ⊆ openInt XXREAL_0.negInfty q :=
  th46 XXREAL_0.negInfty_isExtReal hq hr hs (XXREAL_0.th5 r) h

theorem th264 {q r s : TarskiSet.{u}} (hq : isExtReal q) (hr : isExtReal r) (hs : isExtReal s)
    (h : s <ᵉ q) : halfOpenL r s ⊆ openInt XXREAL_0.negInfty q :=
  th49 XXREAL_0.negInfty_isExtReal hq hr hs (XXREAL_0.th5 r) h

theorem th265 {q r s : TarskiSet.{u}} (hq : isExtReal q) (hr : isReal r) (hs : isExtReal s)
    (h : s ≤ᵉ q) : closedInt r s ⊆ halfOpenL XXREAL_0.negInfty q :=
  th39 XXREAL_0.negInfty_isExtReal hq (real_isExtReal hr) hs (XXREAL_0.th12 hr) h

theorem th266 {q r s : TarskiSet.{u}} (hq : isExtReal q) (hr : isReal r) (hs : isExtReal s)
    (h : s ≤ᵉ q) : halfOpenR r s ⊆ halfOpenL XXREAL_0.negInfty q :=
  th40 XXREAL_0.negInfty_isExtReal hq (real_isExtReal hr) hs (XXREAL_0.th12 hr) h

theorem th267 {q r s : TarskiSet.{u}} (hq : isExtReal q) (hr : isReal r) (hs : isExtReal s)
    (h : s <ᵉ q) : closedInt r s ⊆ openInt XXREAL_0.negInfty q :=
  th47 XXREAL_0.negInfty_isExtReal hq (real_isExtReal hr) hs (XXREAL_0.th12 hr) h

theorem th268 {q r s : TarskiSet.{u}} (hq : isExtReal q) (hr : isReal r) (hs : isExtReal s)
    (h : s ≤ᵉ q) : halfOpenR r s ⊆ openInt XXREAL_0.negInfty q :=
  th48 XXREAL_0.negInfty_isExtReal hq (real_isExtReal hr) hs (XXREAL_0.th12 hr) h

/-! ## Ray intersections `th269`–`th272`, disjointness `th273`–`th280`, ray differences `th281`–`th296` -/

theorem th269 {a b : TarskiSet.{u}} (ha : isExtReal a) (hb : isExtReal b) :
    openInt XXREAL_0.negInfty b ∩ openInt a XXREAL_0.posInfty = openInt a b :=
  th160 ha XXREAL_0.posInfty_isExtReal XXREAL_0.negInfty_isExtReal hb (XXREAL_0.th5 a) (XXREAL_0.th3 b)

theorem th270 {p b : TarskiSet.{u}} (hp : isExtReal p) (hb : isReal b) :
    halfOpenL XXREAL_0.negInfty b ∩ openInt p XXREAL_0.posInfty = halfOpenL p b := by
  rw [XBOOLE_0.inter_comm]
  exact th159 XXREAL_0.negInfty_isExtReal (real_isExtReal hb) hp XXREAL_0.posInfty_isExtReal
    (XXREAL_0.th5 p) (XXREAL_0.th9 hb)

theorem th271 {p a : TarskiSet.{u}} (hp : isExtReal p) (ha : isReal a) :
    openInt XXREAL_0.negInfty p ∩ halfOpenR a XXREAL_0.posInfty = halfOpenR a p :=
  th154 (real_isExtReal ha) XXREAL_0.posInfty_isExtReal XXREAL_0.negInfty_isExtReal hp
    (XXREAL_0.th12 ha) (XXREAL_0.th3 p)

theorem th272 {a b : TarskiSet.{u}} (ha : isReal a) (hb : isReal b) :
    halfOpenL XXREAL_0.negInfty a ∩ halfOpenR b XXREAL_0.posInfty = closedInt b a :=
  th152 (real_isExtReal hb) XXREAL_0.posInfty_isExtReal XXREAL_0.negInfty_isExtReal (real_isExtReal ha)
    (XXREAL_0.th12 hb) (XXREAL_0.th9 ha)

theorem th273 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) (h : s ≤ᵉ p) :
    XBOOLE_0.misses (halfOpenR r s) (openInt p q) :=
  XBOOLE_1.th63 (th24 r s) (th89 hp hs h)

theorem th274 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) (h : s ≤ᵉ p) :
    XBOOLE_0.misses (halfOpenR r s) (halfOpenL p q) :=
  XBOOLE_1.th63 (th24 r s) (th90 hp hs h)

theorem th275 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) (h : s ≤ᵉ p) :
    XBOOLE_0.misses (openInt r s) (openInt p q) :=
  XBOOLE_1.th63 (th25 r s) (th89 hp hs h)

theorem th276 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) (h : s ≤ᵉ p) :
    XBOOLE_0.misses (openInt r s) (halfOpenL p q) :=
  XBOOLE_1.th63 (th25 r s) (th90 hp hs h)

theorem th277 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) (h : s <ᵉ p) :
    XBOOLE_0.misses (closedInt r s) (halfOpenR p q) :=
  misses_of fun x hx1 hx2 => by
    obtain ⟨hxE, _, hxs⟩ := mem_closedInt_iff.mp hx1
    obtain ⟨_, hpx, _⟩ := mem_halfOpenR_iff.mp hx2
    exact not_lt_of_le' hp hxE hpx (le_lt_trans' hxE hs hp hxs h)

theorem th278 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) (h : s <ᵉ p) :
    XBOOLE_0.misses (closedInt r s) (closedInt p q) :=
  misses_of fun x hx1 hx2 => by
    obtain ⟨hxE, _, hxs⟩ := mem_closedInt_iff.mp hx1
    obtain ⟨_, hpx, _⟩ := mem_closedInt_iff.mp hx2
    exact not_lt_of_le' hp hxE hpx (le_lt_trans' hxE hs hp hxs h)

theorem th279 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) (h : s <ᵉ p) :
    XBOOLE_0.misses (halfOpenL r s) (halfOpenR p q) :=
  XBOOLE_1.th63 (th23 r s) (th277 hp hs h)

theorem th280 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) (h : s <ᵉ p) :
    XBOOLE_0.misses (halfOpenL r s) (closedInt p q) :=
  XBOOLE_1.th63 (th23 r s) (th278 hp hs h)

theorem th281 {s t : TarskiSet.{u}} (hs : isExtReal s) (ht : isExtReal t) :
    closedInt XXREAL_0.negInfty t \ closedInt XXREAL_0.negInfty s = halfOpenL s t :=
  th182 XXREAL_0.negInfty_isExtReal hs ht (XXREAL_0.th5 s)

theorem th282 {s t : TarskiSet.{u}} (hs : isExtReal s) (ht : isExtReal t) :
    halfOpenR XXREAL_0.negInfty t \ closedInt XXREAL_0.negInfty s = openInt s t :=
  th183 XXREAL_0.negInfty_isExtReal hs ht (XXREAL_0.th5 s)

theorem th283 {s t : TarskiSet.{u}} (hs : isExtReal s) (ht : isExtReal t) :
    closedInt XXREAL_0.negInfty t \ closedInt XXREAL_0.negInfty s = halfOpenL s t :=
  th186 XXREAL_0.negInfty_isExtReal hs ht (XXREAL_0.th5 s)

theorem th284 {r s : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) :
    closedInt r XXREAL_0.posInfty \ closedInt s XXREAL_0.posInfty = halfOpenR r s :=
  th190 hr hs XXREAL_0.posInfty_isExtReal (XXREAL_0.th3 s)

theorem th285 {r s : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) :
    halfOpenL r XXREAL_0.posInfty \ closedInt s XXREAL_0.posInfty = openInt r s :=
  th191 hr hs XXREAL_0.posInfty_isExtReal (XXREAL_0.th3 s)

theorem th286 {s t : TarskiSet.{u}} (hs : isReal s) (ht : isExtReal t) :
    closedInt XXREAL_0.negInfty t \ halfOpenR XXREAL_0.negInfty s = closedInt s t :=
  th184 XXREAL_0.negInfty_isExtReal (real_isExtReal hs) ht (XXREAL_0.th12 hs)

theorem th287 {s t : TarskiSet.{u}} (hs : isReal s) (ht : isExtReal t) :
    halfOpenR XXREAL_0.negInfty t \ halfOpenR XXREAL_0.negInfty s = halfOpenR s t :=
  th185 XXREAL_0.negInfty_isExtReal (real_isExtReal hs) ht (XXREAL_0.th12 hs)

theorem th288 {s t : TarskiSet.{u}} (hs : isReal s) (ht : isExtReal t) :
    openInt XXREAL_0.negInfty t \ halfOpenL XXREAL_0.negInfty s = openInt s t :=
  th187 XXREAL_0.negInfty_isExtReal (real_isExtReal hs) ht (XXREAL_0.th12 hs)

theorem th289 {s t : TarskiSet.{u}} (hs : isReal s) (ht : isExtReal t) :
    halfOpenL XXREAL_0.negInfty t \ openInt XXREAL_0.negInfty s = closedInt s t :=
  th188 XXREAL_0.negInfty_isExtReal (real_isExtReal hs) ht (XXREAL_0.th12 hs)

theorem th290 {s t : TarskiSet.{u}} (hs : isReal s) (ht : isExtReal t) :
    openInt XXREAL_0.negInfty t \ openInt XXREAL_0.negInfty s = halfOpenR s t :=
  th189 XXREAL_0.negInfty_isExtReal (real_isExtReal hs) ht (XXREAL_0.th12 hs)

theorem th291 {r s : TarskiSet.{u}} (hr : isExtReal r) (hs : isReal s) :
    closedInt r XXREAL_0.posInfty \ halfOpenL s XXREAL_0.posInfty = closedInt r s :=
  th192 hr (real_isExtReal hs) XXREAL_0.posInfty_isExtReal (XXREAL_0.th9 hs)

theorem th292 {r s : TarskiSet.{u}} (hr : isExtReal r) (hs : isReal s) :
    halfOpenL r XXREAL_0.posInfty \ halfOpenL s XXREAL_0.posInfty = halfOpenL r s :=
  th193 hr (real_isExtReal hs) XXREAL_0.posInfty_isExtReal (XXREAL_0.th9 hs)

theorem th293 {r s : TarskiSet.{u}} (hr : isExtReal r) (hs : isReal s) :
    halfOpenR r XXREAL_0.posInfty \ halfOpenR s XXREAL_0.posInfty = halfOpenR r s :=
  th194 hr (real_isExtReal hs) XXREAL_0.posInfty_isExtReal (XXREAL_0.th9 hs)

theorem th294 {r s : TarskiSet.{u}} (hr : isExtReal r) (hs : isReal s) :
    openInt r XXREAL_0.posInfty \ halfOpenR s XXREAL_0.posInfty = openInt r s :=
  th195 hr (real_isExtReal hs) XXREAL_0.posInfty_isExtReal (XXREAL_0.th9 hs)

theorem th295 {r s : TarskiSet.{u}} (hr : isExtReal r) (hs : isReal s) :
    halfOpenR r XXREAL_0.posInfty \ openInt s XXREAL_0.posInfty = closedInt r s :=
  th196 hr (real_isExtReal hs) XXREAL_0.posInfty_isExtReal (XXREAL_0.th9 hs)

theorem th296 {r s : TarskiSet.{u}} (hr : isExtReal r) (hs : isReal s) :
    openInt r XXREAL_0.posInfty \ openInt s XXREAL_0.posInfty = halfOpenL r s :=
  th197 hr (real_isExtReal hs) XXREAL_0.posInfty_isExtReal (XXREAL_0.th9 hs)


/-! ## General interval differences `th297`–`th324` -/

theorem th297 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r <ᵉ s) (h2 : p <ᵉ q) :
    openInt r q \ openInt p s = halfOpenL r p ∪ halfOpenR s q := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def3, mem_openInt_iff, mem_openInt_iff, mem_halfOpenL_iff, mem_halfOpenR_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxq⟩, hnot⟩
    by_cases hxp : x ≤ᵉ p
    · exact Or.inl ⟨hxE, hrx, hxp⟩
    · exact Or.inr ⟨hxE, le_of_not_lt' hs hxE (fun hxs => hnot ⟨hxE, lt_of_not_le' hp hxE hxp, hxs⟩), hxq⟩
  · rintro (⟨hxE, hrx, hxp⟩ | ⟨hxE, hsx, hxq⟩)
    · exact ⟨⟨hxE, hrx, le_lt_trans' hxE hp hq hxp h2⟩, fun ⟨_, hpx, _⟩ => not_lt_of_le' hxE hp hxp hpx⟩
    · exact ⟨⟨hxE, lt_le_trans' hr hs hxE h1 hsx, hxq⟩, fun ⟨_, _, hxs⟩ => not_lt_of_le' hs hxE hsx hxs⟩

theorem th298 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r ≤ᵉ s) (h2 : p <ᵉ q) :
    halfOpenR r q \ openInt p s = closedInt r p ∪ halfOpenR s q := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def3, mem_halfOpenR_iff, mem_openInt_iff, mem_closedInt_iff, mem_halfOpenR_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxq⟩, hnot⟩
    by_cases hxp : x ≤ᵉ p
    · exact Or.inl ⟨hxE, hrx, hxp⟩
    · exact Or.inr ⟨hxE, le_of_not_lt' hs hxE (fun hxs => hnot ⟨hxE, lt_of_not_le' hp hxE hxp, hxs⟩), hxq⟩
  · rintro (⟨hxE, hrx, hxp⟩ | ⟨hxE, hsx, hxq⟩)
    · exact ⟨⟨hxE, hrx, le_lt_trans' hxE hp hq hxp h2⟩, fun ⟨_, hpx, _⟩ => not_lt_of_le' hxE hp hxp hpx⟩
    · exact ⟨⟨hxE, le_trans' hr hs hxE h1 hsx, hxq⟩, fun ⟨_, _, hxs⟩ => not_lt_of_le' hs hxE hsx hxs⟩

theorem th299 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r <ᵉ s) (h2 : p ≤ᵉ q) :
    halfOpenL r q \ openInt p s = halfOpenL r p ∪ closedInt s q := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def3, mem_halfOpenL_iff, mem_openInt_iff, mem_halfOpenL_iff, mem_closedInt_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxq⟩, hnot⟩
    by_cases hxp : x ≤ᵉ p
    · exact Or.inl ⟨hxE, hrx, hxp⟩
    · exact Or.inr ⟨hxE, le_of_not_lt' hs hxE (fun hxs => hnot ⟨hxE, lt_of_not_le' hp hxE hxp, hxs⟩), hxq⟩
  · rintro (⟨hxE, hrx, hxp⟩ | ⟨hxE, hsx, hxq⟩)
    · exact ⟨⟨hxE, hrx, le_trans' hxE hp hq hxp h2⟩, fun ⟨_, hpx, _⟩ => not_lt_of_le' hxE hp hxp hpx⟩
    · exact ⟨⟨hxE, lt_le_trans' hr hs hxE h1 hsx, hxq⟩, fun ⟨_, _, hxs⟩ => not_lt_of_le' hs hxE hsx hxs⟩

theorem th300 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r ≤ᵉ s) (h2 : p ≤ᵉ q) :
    closedInt r q \ openInt p s = closedInt r p ∪ closedInt s q := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def3, mem_closedInt_iff, mem_openInt_iff, mem_closedInt_iff, mem_closedInt_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxq⟩, hnot⟩
    by_cases hxp : x ≤ᵉ p
    · exact Or.inl ⟨hxE, hrx, hxp⟩
    · exact Or.inr ⟨hxE, le_of_not_lt' hs hxE (fun hxs => hnot ⟨hxE, lt_of_not_le' hp hxE hxp, hxs⟩), hxq⟩
  · rintro (⟨hxE, hrx, hxp⟩ | ⟨hxE, hsx, hxq⟩)
    · exact ⟨⟨hxE, hrx, le_trans' hxE hp hq hxp h2⟩, fun ⟨_, hpx, _⟩ => not_lt_of_le' hxE hp hxp hpx⟩
    · exact ⟨⟨hxE, le_trans' hr hs hxE h1 hsx, hxq⟩, fun ⟨_, _, hxs⟩ => not_lt_of_le' hs hxE hsx hxs⟩

theorem th301 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r <ᵉ s) (h2 : p ≤ᵉ q) :
    openInt r q \ halfOpenR p s = openInt r p ∪ halfOpenR s q := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def3, mem_openInt_iff, mem_halfOpenR_iff, mem_openInt_iff, mem_halfOpenR_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxq⟩, hnot⟩
    by_cases hxp : x <ᵉ p
    · exact Or.inl ⟨hxE, hrx, hxp⟩
    · exact Or.inr ⟨hxE, le_of_not_lt' hs hxE (fun hxs => hnot ⟨hxE, le_of_not_lt' hp hxE hxp, hxs⟩), hxq⟩
  · rintro (⟨hxE, hrx, hxp⟩ | ⟨hxE, hsx, hxq⟩)
    · exact ⟨⟨hxE, hrx, lt_le_trans' hxE hp hq hxp h2⟩, fun ⟨_, hpx, _⟩ => not_lt_of_le' hp hxE hpx hxp⟩
    · exact ⟨⟨hxE, lt_le_trans' hr hs hxE h1 hsx, hxq⟩, fun ⟨_, _, hxs⟩ => not_lt_of_le' hs hxE hsx hxs⟩

theorem th302 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r ≤ᵉ s) (h2 : p ≤ᵉ q) :
    halfOpenR r q \ halfOpenR p s = halfOpenR r p ∪ halfOpenR s q := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def3, mem_halfOpenR_iff, mem_halfOpenR_iff, mem_halfOpenR_iff, mem_halfOpenR_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxq⟩, hnot⟩
    by_cases hxp : x <ᵉ p
    · exact Or.inl ⟨hxE, hrx, hxp⟩
    · exact Or.inr ⟨hxE, le_of_not_lt' hs hxE (fun hxs => hnot ⟨hxE, le_of_not_lt' hp hxE hxp, hxs⟩), hxq⟩
  · rintro (⟨hxE, hrx, hxp⟩ | ⟨hxE, hsx, hxq⟩)
    · exact ⟨⟨hxE, hrx, lt_le_trans' hxE hp hq hxp h2⟩, fun ⟨_, hpx, _⟩ => not_lt_of_le' hp hxE hpx hxp⟩
    · exact ⟨⟨hxE, le_trans' hr hs hxE h1 hsx, hxq⟩, fun ⟨_, _, hxs⟩ => not_lt_of_le' hs hxE hsx hxs⟩

theorem th303 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r <ᵉ s) (h2 : p ≤ᵉ q) :
    halfOpenL r q \ halfOpenR p s = openInt r p ∪ closedInt s q := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def3, mem_halfOpenL_iff, mem_halfOpenR_iff, mem_openInt_iff, mem_closedInt_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxq⟩, hnot⟩
    by_cases hxp : x <ᵉ p
    · exact Or.inl ⟨hxE, hrx, hxp⟩
    · exact Or.inr ⟨hxE, le_of_not_lt' hs hxE (fun hxs => hnot ⟨hxE, le_of_not_lt' hp hxE hxp, hxs⟩), hxq⟩
  · rintro (⟨hxE, hrx, hxp⟩ | ⟨hxE, hsx, hxq⟩)
    · exact ⟨⟨hxE, hrx, le_trans' hxE hp hq hxp.1 h2⟩, fun ⟨_, hpx, _⟩ => not_lt_of_le' hp hxE hpx hxp⟩
    · exact ⟨⟨hxE, lt_le_trans' hr hs hxE h1 hsx, hxq⟩, fun ⟨_, _, hxs⟩ => not_lt_of_le' hs hxE hsx hxs⟩

theorem th304 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r ≤ᵉ s) (h2 : p ≤ᵉ q) :
    closedInt r q \ halfOpenR p s = halfOpenR r p ∪ closedInt s q := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def3, mem_closedInt_iff, mem_halfOpenR_iff, mem_halfOpenR_iff, mem_closedInt_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxq⟩, hnot⟩
    by_cases hxp : x <ᵉ p
    · exact Or.inl ⟨hxE, hrx, hxp⟩
    · exact Or.inr ⟨hxE, le_of_not_lt' hs hxE (fun hxs => hnot ⟨hxE, le_of_not_lt' hp hxE hxp, hxs⟩), hxq⟩
  · rintro (⟨hxE, hrx, hxp⟩ | ⟨hxE, hsx, hxq⟩)
    · exact ⟨⟨hxE, hrx, le_trans' hxE hp hq hxp.1 h2⟩, fun ⟨_, hpx, _⟩ => not_lt_of_le' hp hxE hpx hxp⟩
    · exact ⟨⟨hxE, le_trans' hr hs hxE h1 hsx, hxq⟩, fun ⟨_, _, hxs⟩ => not_lt_of_le' hs hxE hsx hxs⟩

theorem th305 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r <ᵉ s) (h2 : p <ᵉ q) :
    openInt r q \ halfOpenL p s = halfOpenL r p ∪ openInt s q := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def3, mem_openInt_iff, mem_halfOpenL_iff, mem_halfOpenL_iff, mem_openInt_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxq⟩, hnot⟩
    by_cases hxp : x ≤ᵉ p
    · exact Or.inl ⟨hxE, hrx, hxp⟩
    · exact Or.inr ⟨hxE, lt_of_not_le' hs hxE (fun hxs => hnot ⟨hxE, lt_of_not_le' hp hxE hxp, hxs⟩), hxq⟩
  · rintro (⟨hxE, hrx, hxp⟩ | ⟨hxE, hsx, hxq⟩)
    · exact ⟨⟨hxE, hrx, le_lt_trans' hxE hp hq hxp h2⟩, fun ⟨_, hpx, _⟩ => not_lt_of_le' hxE hp hxp hpx⟩
    · exact ⟨⟨hxE, lt_trans' hr hs hxE h1 hsx, hxq⟩, fun ⟨_, _, hxs⟩ => not_lt_of_le' hxE hs hxs hsx⟩

theorem th306 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r ≤ᵉ s) (h2 : p <ᵉ q) :
    halfOpenR r q \ halfOpenL p s = closedInt r p ∪ openInt s q := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def3, mem_halfOpenR_iff, mem_halfOpenL_iff, mem_closedInt_iff, mem_openInt_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxq⟩, hnot⟩
    by_cases hxp : x ≤ᵉ p
    · exact Or.inl ⟨hxE, hrx, hxp⟩
    · exact Or.inr ⟨hxE, lt_of_not_le' hs hxE (fun hxs => hnot ⟨hxE, lt_of_not_le' hp hxE hxp, hxs⟩), hxq⟩
  · rintro (⟨hxE, hrx, hxp⟩ | ⟨hxE, hsx, hxq⟩)
    · exact ⟨⟨hxE, hrx, le_lt_trans' hxE hp hq hxp h2⟩, fun ⟨_, hpx, _⟩ => not_lt_of_le' hxE hp hxp hpx⟩
    · exact ⟨⟨hxE, le_trans' hr hs hxE h1 hsx.1, hxq⟩, fun ⟨_, _, hxs⟩ => not_lt_of_le' hxE hs hxs hsx⟩

theorem th307 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r <ᵉ s) (h2 : p ≤ᵉ q) :
    halfOpenL r q \ halfOpenL p s = halfOpenL r p ∪ halfOpenL s q := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def3, mem_halfOpenL_iff, mem_halfOpenL_iff, mem_halfOpenL_iff, mem_halfOpenL_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxq⟩, hnot⟩
    by_cases hxp : x ≤ᵉ p
    · exact Or.inl ⟨hxE, hrx, hxp⟩
    · exact Or.inr ⟨hxE, lt_of_not_le' hs hxE (fun hxs => hnot ⟨hxE, lt_of_not_le' hp hxE hxp, hxs⟩), hxq⟩
  · rintro (⟨hxE, hrx, hxp⟩ | ⟨hxE, hsx, hxq⟩)
    · exact ⟨⟨hxE, hrx, le_trans' hxE hp hq hxp h2⟩, fun ⟨_, hpx, _⟩ => not_lt_of_le' hxE hp hxp hpx⟩
    · exact ⟨⟨hxE, lt_trans' hr hs hxE h1 hsx, hxq⟩, fun ⟨_, _, hxs⟩ => not_lt_of_le' hxE hs hxs hsx⟩

theorem th308 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r ≤ᵉ s) (h2 : p ≤ᵉ q) :
    closedInt r q \ halfOpenL p s = closedInt r p ∪ halfOpenL s q := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def3, mem_closedInt_iff, mem_halfOpenL_iff, mem_closedInt_iff, mem_halfOpenL_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxq⟩, hnot⟩
    by_cases hxp : x ≤ᵉ p
    · exact Or.inl ⟨hxE, hrx, hxp⟩
    · exact Or.inr ⟨hxE, lt_of_not_le' hs hxE (fun hxs => hnot ⟨hxE, lt_of_not_le' hp hxE hxp, hxs⟩), hxq⟩
  · rintro (⟨hxE, hrx, hxp⟩ | ⟨hxE, hsx, hxq⟩)
    · exact ⟨⟨hxE, hrx, le_trans' hxE hp hq hxp h2⟩, fun ⟨_, hpx, _⟩ => not_lt_of_le' hxE hp hxp hpx⟩
    · exact ⟨⟨hxE, le_trans' hr hs hxE h1 hsx.1, hxq⟩, fun ⟨_, _, hxs⟩ => not_lt_of_le' hxE hs hxs hsx⟩

theorem th309 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r ≤ᵉ s) (h2 : p ≤ᵉ q) :
    openInt r q \ closedInt p s = openInt r p ∪ openInt s q := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def3, mem_openInt_iff, mem_closedInt_iff, mem_openInt_iff, mem_openInt_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxq⟩, hnot⟩
    by_cases hxp : x <ᵉ p
    · exact Or.inl ⟨hxE, hrx, hxp⟩
    · exact Or.inr ⟨hxE, lt_of_not_le' hs hxE (fun hxs => hnot ⟨hxE, le_of_not_lt' hp hxE hxp, hxs⟩), hxq⟩
  · rintro (⟨hxE, hrx, hxp⟩ | ⟨hxE, hsx, hxq⟩)
    · exact ⟨⟨hxE, hrx, lt_le_trans' hxE hp hq hxp h2⟩, fun ⟨_, hpx, _⟩ => not_lt_of_le' hp hxE hpx hxp⟩
    · exact ⟨⟨hxE, le_lt_trans' hr hs hxE h1 hsx, hxq⟩, fun ⟨_, _, hxs⟩ => not_lt_of_le' hxE hs hxs hsx⟩

theorem th310 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r ≤ᵉ s) (h2 : p ≤ᵉ q) :
    halfOpenR r q \ closedInt p s = halfOpenR r p ∪ openInt s q := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def3, mem_halfOpenR_iff, mem_closedInt_iff, mem_halfOpenR_iff, mem_openInt_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxq⟩, hnot⟩
    by_cases hxp : x <ᵉ p
    · exact Or.inl ⟨hxE, hrx, hxp⟩
    · exact Or.inr ⟨hxE, lt_of_not_le' hs hxE (fun hxs => hnot ⟨hxE, le_of_not_lt' hp hxE hxp, hxs⟩), hxq⟩
  · rintro (⟨hxE, hrx, hxp⟩ | ⟨hxE, hsx, hxq⟩)
    · exact ⟨⟨hxE, hrx, lt_le_trans' hxE hp hq hxp h2⟩, fun ⟨_, hpx, _⟩ => not_lt_of_le' hp hxE hpx hxp⟩
    · exact ⟨⟨hxE, le_trans' hr hs hxE h1 hsx.1, hxq⟩, fun ⟨_, _, hxs⟩ => not_lt_of_le' hxE hs hxs hsx⟩

theorem th311 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r <ᵉ s) (h2 : p ≤ᵉ q) :
    halfOpenL r q \ closedInt p s = openInt r p ∪ halfOpenL s q := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def3, mem_halfOpenL_iff, mem_closedInt_iff, mem_openInt_iff, mem_halfOpenL_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxq⟩, hnot⟩
    by_cases hxp : x <ᵉ p
    · exact Or.inl ⟨hxE, hrx, hxp⟩
    · exact Or.inr ⟨hxE, lt_of_not_le' hs hxE (fun hxs => hnot ⟨hxE, le_of_not_lt' hp hxE hxp, hxs⟩), hxq⟩
  · rintro (⟨hxE, hrx, hxp⟩ | ⟨hxE, hsx, hxq⟩)
    · exact ⟨⟨hxE, hrx, le_trans' hxE hp hq hxp.1 h2⟩, fun ⟨_, hpx, _⟩ => not_lt_of_le' hp hxE hpx hxp⟩
    · exact ⟨⟨hxE, lt_trans' hr hs hxE h1 hsx, hxq⟩, fun ⟨_, _, hxs⟩ => not_lt_of_le' hxE hs hxs hsx⟩

theorem th312 {p q r s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q)
    (hr : isExtReal r) (hs : isExtReal s) (h1 : r ≤ᵉ s) (h2 : p ≤ᵉ q) :
    closedInt r q \ closedInt p s = halfOpenR r p ∪ halfOpenL s q := by
  refine TARSKI.th1 fun x => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def3, mem_closedInt_iff, mem_closedInt_iff, mem_halfOpenR_iff, mem_halfOpenL_iff]
  constructor
  · rintro ⟨⟨hxE, hrx, hxq⟩, hnot⟩
    by_cases hxp : x <ᵉ p
    · exact Or.inl ⟨hxE, hrx, hxp⟩
    · exact Or.inr ⟨hxE, lt_of_not_le' hs hxE (fun hxs => hnot ⟨hxE, le_of_not_lt' hp hxE hxp, hxs⟩), hxq⟩
  · rintro (⟨hxE, hrx, hxp⟩ | ⟨hxE, hsx, hxq⟩)
    · exact ⟨⟨hxE, hrx, le_trans' hxE hp hq hxp.1 h2⟩, fun ⟨_, hpx, _⟩ => not_lt_of_le' hp hxE hpx hxp⟩
    · exact ⟨⟨hxE, le_trans' hr hs hxE h1 hsx.1, hxq⟩, fun ⟨_, _, hxs⟩ => not_lt_of_le' hxE hs hxs hsx⟩

theorem th313 {p q r : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r)
    (h1 : r ≤ᵉ p) (h2 : p ≤ᵉ q) : openInt r q \ TARSKI.singleton p = openInt r p ∪ openInt p q := by
  rw [← th17 hp]; exact th309 hp hq hr hp h1 h2

theorem th314 {p q r : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r)
    (h1 : r ≤ᵉ p) (h2 : p ≤ᵉ q) : halfOpenR r q \ TARSKI.singleton p = halfOpenR r p ∪ openInt p q := by
  rw [← th17 hp]; exact th310 hp hq hr hp h1 h2

theorem th315 {p q r : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r)
    (h1 : r <ᵉ p) (h2 : p ≤ᵉ q) : halfOpenL r q \ TARSKI.singleton p = openInt r p ∪ halfOpenL p q := by
  rw [← th17 hp]; exact th311 hp hq hr hp h1 h2

theorem th316 {p q r : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r)
    (h1 : r ≤ᵉ p) (h2 : p ≤ᵉ q) : closedInt r q \ TARSKI.singleton p = halfOpenR r p ∪ halfOpenL p q := by
  rw [← th17 hp]; exact th312 hp hq hr hp h1 h2

theorem th317 {p q r : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r)
    (h1 : r <ᵉ q) (h2 : p ≤ᵉ q) : halfOpenL r q \ openInt p q = halfOpenL r p ∪ TARSKI.singleton q := by
  rw [← th17 hq]; exact th299 hp hq hr hq h1 h2

theorem th318 {p q r : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r)
    (h1 : r ≤ᵉ q) (h2 : p ≤ᵉ q) : closedInt r q \ openInt p q = closedInt r p ∪ TARSKI.singleton q := by
  rw [← th17 hq]; exact th300 hp hq hr hq h1 h2

theorem th319 {p q r : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r)
    (h1 : r <ᵉ q) (h2 : p ≤ᵉ q) : halfOpenL r q \ halfOpenR p q = openInt r p ∪ TARSKI.singleton q := by
  rw [← th17 hq]; exact th303 hp hq hr hq h1 h2

theorem th320 {p q r : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hr : isExtReal r)
    (h1 : r ≤ᵉ q) (h2 : p ≤ᵉ q) : closedInt r q \ halfOpenR p q = halfOpenR r p ∪ TARSKI.singleton q := by
  rw [← th17 hq]; exact th304 hp hq hr hq h1 h2

theorem th321 {p q s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hs : isExtReal s)
    (h1 : p ≤ᵉ s) (h2 : p <ᵉ q) : halfOpenR p q \ openInt p s = TARSKI.singleton p ∪ halfOpenR s q := by
  rw [← th17 hp]; exact th298 hp hq hp hs h1 h2

theorem th322 {p q s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hs : isExtReal s)
    (h1 : p ≤ᵉ s) (h2 : p ≤ᵉ q) : closedInt p q \ openInt p s = TARSKI.singleton p ∪ closedInt s q := by
  rw [← th17 hp]; exact th300 hp hq hp hs h1 h2

theorem th323 {p q s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hs : isExtReal s)
    (h1 : p ≤ᵉ s) (h2 : p <ᵉ q) : halfOpenR p q \ halfOpenL p s = TARSKI.singleton p ∪ openInt s q := by
  rw [← th17 hp]; exact th306 hp hq hp hs h1 h2

theorem th324 {p q s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hs : isExtReal s)
    (h1 : p ≤ᵉ s) (h2 : p ≤ᵉ q) : closedInt p q \ halfOpenL p s = TARSKI.singleton p ∪ halfOpenL s q := by
  rw [← th17 hp]; exact th308 hp hq hp hs h1 h2

/-! ## Ray and `REAL` differences `th325`–`th400` -/

theorem th325 {p q s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hs : isExtReal s) (h : p <ᵉ q) :
    halfOpenR XXREAL_0.negInfty q \ openInt p s = closedInt XXREAL_0.negInfty p ∪ halfOpenR s q :=
  th298 hp hq XXREAL_0.negInfty_isExtReal hs (XXREAL_0.th5 s) h

theorem th326 {p q s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hs : isExtReal s) (h : p ≤ᵉ q) :
    closedInt XXREAL_0.negInfty q \ openInt p s = closedInt XXREAL_0.negInfty p ∪ closedInt s q :=
  th300 hp hq XXREAL_0.negInfty_isExtReal hs (XXREAL_0.th5 s) h

theorem th327 {p q s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hs : isExtReal s) (h : p ≤ᵉ q) :
    halfOpenR XXREAL_0.negInfty q \ halfOpenR p s = halfOpenR XXREAL_0.negInfty p ∪ halfOpenR s q :=
  th302 hp hq XXREAL_0.negInfty_isExtReal hs (XXREAL_0.th5 s) h

theorem th328 {p q s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hs : isExtReal s) (h : p ≤ᵉ q) :
    closedInt XXREAL_0.negInfty q \ halfOpenR p s = halfOpenR XXREAL_0.negInfty p ∪ closedInt s q :=
  th304 hp hq XXREAL_0.negInfty_isExtReal hs (XXREAL_0.th5 s) h

theorem th329 {p q s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hs : isExtReal s) (h : p <ᵉ q) :
    halfOpenR XXREAL_0.negInfty q \ halfOpenL p s = closedInt XXREAL_0.negInfty p ∪ openInt s q :=
  th306 hp hq XXREAL_0.negInfty_isExtReal hs (XXREAL_0.th5 s) h

theorem th330 {p q s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hs : isExtReal s) (h : p ≤ᵉ q) :
    closedInt XXREAL_0.negInfty q \ halfOpenL p s = closedInt XXREAL_0.negInfty p ∪ halfOpenL s q :=
  th308 hp hq XXREAL_0.negInfty_isExtReal hs (XXREAL_0.th5 s) h

theorem th331 {p q s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hs : isExtReal s) (h : p ≤ᵉ q) :
    halfOpenR XXREAL_0.negInfty q \ closedInt p s = halfOpenR XXREAL_0.negInfty p ∪ openInt s q :=
  th310 hp hq XXREAL_0.negInfty_isExtReal hs (XXREAL_0.th5 s) h

theorem th332 {p q s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hs : isExtReal s) (h : p ≤ᵉ q) :
    closedInt XXREAL_0.negInfty q \ closedInt p s = halfOpenR XXREAL_0.negInfty p ∪ halfOpenL s q :=
  th312 hp hq XXREAL_0.negInfty_isExtReal hs (XXREAL_0.th5 s) h

theorem th333 {p q s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hs : isReal s) (h : p <ᵉ q) :
    openInt XXREAL_0.negInfty q \ openInt p s = halfOpenL XXREAL_0.negInfty p ∪ halfOpenR s q :=
  th297 hp hq XXREAL_0.negInfty_isExtReal (real_isExtReal hs) (XXREAL_0.th12 hs) h

theorem th334 {p q s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hs : isReal s) (h : p ≤ᵉ q) :
    halfOpenL XXREAL_0.negInfty q \ openInt p s = halfOpenL XXREAL_0.negInfty p ∪ closedInt s q :=
  th299 hp hq XXREAL_0.negInfty_isExtReal (real_isExtReal hs) (XXREAL_0.th12 hs) h

theorem th335 {p q s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hs : isReal s) (h : p ≤ᵉ q) :
    openInt XXREAL_0.negInfty q \ halfOpenR p s = openInt XXREAL_0.negInfty p ∪ halfOpenR s q :=
  th301 hp hq XXREAL_0.negInfty_isExtReal (real_isExtReal hs) (XXREAL_0.th12 hs) h

theorem th336 {p q s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hs : isReal s) (h : p ≤ᵉ q) :
    halfOpenL XXREAL_0.negInfty q \ halfOpenR p s = openInt XXREAL_0.negInfty p ∪ closedInt s q :=
  th303 hp hq XXREAL_0.negInfty_isExtReal (real_isExtReal hs) (XXREAL_0.th12 hs) h

theorem th337 {p q s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hs : isReal s) (h : p <ᵉ q) :
    openInt XXREAL_0.negInfty q \ halfOpenL p s = halfOpenL XXREAL_0.negInfty p ∪ openInt s q :=
  th305 hp hq XXREAL_0.negInfty_isExtReal (real_isExtReal hs) (XXREAL_0.th12 hs) h

theorem th338 {p q s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hs : isReal s) (h : p ≤ᵉ q) :
    halfOpenL XXREAL_0.negInfty q \ halfOpenL p s = halfOpenL XXREAL_0.negInfty p ∪ halfOpenL s q :=
  th307 hp hq XXREAL_0.negInfty_isExtReal (real_isExtReal hs) (XXREAL_0.th12 hs) h

theorem th339 {p q s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hs : isExtReal s) (h : p ≤ᵉ q) :
    openInt XXREAL_0.negInfty q \ closedInt p s = openInt XXREAL_0.negInfty p ∪ openInt s q :=
  th309 hp hq XXREAL_0.negInfty_isExtReal hs (XXREAL_0.th5 s) h

theorem th340 {p q s : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (hs : isReal s) (h : p ≤ᵉ q) :
    halfOpenL XXREAL_0.negInfty q \ closedInt p s = openInt XXREAL_0.negInfty p ∪ halfOpenL s q :=
  th311 hp hq XXREAL_0.negInfty_isExtReal (real_isExtReal hs) (XXREAL_0.th12 hs) h

theorem th341 {p q : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (h : p ≤ᵉ q) :
    halfOpenR XXREAL_0.negInfty q \ TARSKI.singleton p = halfOpenR XXREAL_0.negInfty p ∪ openInt p q :=
  th314 hp hq XXREAL_0.negInfty_isExtReal (XXREAL_0.th5 p) h

theorem th342 {p q : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (h : p ≤ᵉ q) :
    closedInt XXREAL_0.negInfty q \ TARSKI.singleton p = halfOpenR XXREAL_0.negInfty p ∪ halfOpenL p q :=
  th316 hp hq XXREAL_0.negInfty_isExtReal (XXREAL_0.th5 p) h

theorem th343 {p q : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (h : p ≤ᵉ q) :
    closedInt XXREAL_0.negInfty q \ openInt p q = closedInt XXREAL_0.negInfty p ∪ TARSKI.singleton q :=
  th318 hp hq XXREAL_0.negInfty_isExtReal (XXREAL_0.th5 q) h

theorem th344 {p q : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (h : p ≤ᵉ q) :
    closedInt XXREAL_0.negInfty q \ halfOpenR p q = halfOpenR XXREAL_0.negInfty p ∪ TARSKI.singleton q :=
  th320 hp hq XXREAL_0.negInfty_isExtReal (XXREAL_0.th5 q) h

theorem th345 {q s : TarskiSet.{u}} (hq : isExtReal q) (hs : isExtReal s) :
    closedInt XXREAL_0.negInfty q \ openInt XXREAL_0.negInfty s = TARSKI.singleton XXREAL_0.negInfty ∪ closedInt s q :=
  th322 XXREAL_0.negInfty_isExtReal hq hs (XXREAL_0.th5 s) (XXREAL_0.th5 q)

theorem th346 {q s : TarskiSet.{u}} (hq : isExtReal q) (hs : isExtReal s) :
    closedInt XXREAL_0.negInfty q \ halfOpenL XXREAL_0.negInfty s = TARSKI.singleton XXREAL_0.negInfty ∪ halfOpenL s q :=
  th324 XXREAL_0.negInfty_isExtReal hq hs (XXREAL_0.th5 s) (XXREAL_0.th5 q)

theorem th347 {q s : TarskiSet.{u}} (hq : isReal q) (hs : isExtReal s) :
    halfOpenR XXREAL_0.negInfty q \ openInt XXREAL_0.negInfty s = TARSKI.singleton XXREAL_0.negInfty ∪ halfOpenR s q :=
  th321 XXREAL_0.negInfty_isExtReal (real_isExtReal hq) hs (XXREAL_0.th5 s) (XXREAL_0.th12 hq)

theorem th348 {q s : TarskiSet.{u}} (hq : isReal q) (hs : isExtReal s) :
    halfOpenR XXREAL_0.negInfty q \ halfOpenL XXREAL_0.negInfty s = TARSKI.singleton XXREAL_0.negInfty ∪ openInt s q :=
  th323 XXREAL_0.negInfty_isExtReal (real_isExtReal hq) hs (XXREAL_0.th5 s) (XXREAL_0.th12 hq)

theorem th349 {p q : TarskiSet.{u}} (hp : isExtReal p) (hq : isExtReal q) (h : p ≤ᵉ q) :
    openInt XXREAL_0.negInfty q \ TARSKI.singleton p = openInt XXREAL_0.negInfty p ∪ openInt p q :=
  th313 hp hq XXREAL_0.negInfty_isExtReal (XXREAL_0.th5 p) h

theorem th350 {p q : TarskiSet.{u}} (hp : isReal p) (hq : isExtReal q) (h : p ≤ᵉ q) :
    halfOpenL XXREAL_0.negInfty q \ TARSKI.singleton p = openInt XXREAL_0.negInfty p ∪ halfOpenL p q :=
  th315 (real_isExtReal hp) hq XXREAL_0.negInfty_isExtReal (XXREAL_0.th12 hp) h

theorem th351 {p q : TarskiSet.{u}} (hp : isExtReal p) (hq : isReal q) (h : p ≤ᵉ q) :
    halfOpenL XXREAL_0.negInfty q \ openInt p q = halfOpenL XXREAL_0.negInfty p ∪ TARSKI.singleton q :=
  th317 hp (real_isExtReal hq) XXREAL_0.negInfty_isExtReal (XXREAL_0.th12 hq) h

theorem th352 {p q : TarskiSet.{u}} (hp : isExtReal p) (hq : isReal q) (h : p ≤ᵉ q) :
    halfOpenL XXREAL_0.negInfty q \ halfOpenR p q = openInt XXREAL_0.negInfty p ∪ TARSKI.singleton q :=
  th319 hp (real_isExtReal hq) XXREAL_0.negInfty_isExtReal (XXREAL_0.th12 hq) h

theorem th353 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s) (h : r <ᵉ s) :
    halfOpenL r XXREAL_0.posInfty \ openInt p s = halfOpenL r p ∪ closedInt s XXREAL_0.posInfty :=
  th299 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 p)

theorem th354 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s) (h : r ≤ᵉ s) :
    closedInt r XXREAL_0.posInfty \ openInt p s = closedInt r p ∪ closedInt s XXREAL_0.posInfty :=
  th300 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 p)

theorem th355 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s) (h : r <ᵉ s) :
    openInt r XXREAL_0.posInfty \ halfOpenR p s = openInt r p ∪ halfOpenR s XXREAL_0.posInfty :=
  th301 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 p)

theorem th356 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s) (h : r ≤ᵉ s) :
    halfOpenR r XXREAL_0.posInfty \ halfOpenR p s = halfOpenR r p ∪ halfOpenR s XXREAL_0.posInfty :=
  th302 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 p)

theorem th357 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s) (h : r <ᵉ s) :
    halfOpenL r XXREAL_0.posInfty \ halfOpenR p s = openInt r p ∪ closedInt s XXREAL_0.posInfty :=
  th303 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 p)

theorem th358 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s) (h : r ≤ᵉ s) :
    closedInt r XXREAL_0.posInfty \ halfOpenR p s = halfOpenR r p ∪ closedInt s XXREAL_0.posInfty :=
  th304 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 p)

theorem th359 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s) (h : r <ᵉ s) :
    halfOpenL r XXREAL_0.posInfty \ halfOpenL p s = halfOpenL r p ∪ halfOpenL s XXREAL_0.posInfty :=
  th307 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 p)

theorem th360 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s) (h : r ≤ᵉ s) :
    closedInt r XXREAL_0.posInfty \ halfOpenL p s = closedInt r p ∪ halfOpenL s XXREAL_0.posInfty :=
  th308 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 p)

theorem th361 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s) (h : r ≤ᵉ s) :
    openInt r XXREAL_0.posInfty \ closedInt p s = openInt r p ∪ openInt s XXREAL_0.posInfty :=
  th309 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 p)

theorem th362 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s) (h : r ≤ᵉ s) :
    halfOpenR r XXREAL_0.posInfty \ closedInt p s = halfOpenR r p ∪ openInt s XXREAL_0.posInfty :=
  th310 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 p)

theorem th363 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s) (h : r <ᵉ s) :
    halfOpenL r XXREAL_0.posInfty \ closedInt p s = openInt r p ∪ halfOpenL s XXREAL_0.posInfty :=
  th311 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 p)

theorem th364 {p r s : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (hs : isExtReal s) (h : r ≤ᵉ s) :
    closedInt r XXREAL_0.posInfty \ closedInt p s = halfOpenR r p ∪ halfOpenL s XXREAL_0.posInfty :=
  th312 hp XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th3 p)

theorem th365 {p r : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (h : r ≤ᵉ p) :
    openInt r XXREAL_0.posInfty \ TARSKI.singleton p = openInt r p ∪ openInt p XXREAL_0.posInfty :=
  th313 hp XXREAL_0.posInfty_isExtReal hr h (XXREAL_0.th3 p)

theorem th366 {p r : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (h : r ≤ᵉ p) :
    halfOpenR r XXREAL_0.posInfty \ TARSKI.singleton p = halfOpenR r p ∪ openInt p XXREAL_0.posInfty :=
  th314 hp XXREAL_0.posInfty_isExtReal hr h (XXREAL_0.th3 p)

theorem th367 {p r : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (h : r <ᵉ p) :
    halfOpenL r XXREAL_0.posInfty \ TARSKI.singleton p = openInt r p ∪ halfOpenL p XXREAL_0.posInfty :=
  th315 hp XXREAL_0.posInfty_isExtReal hr h (XXREAL_0.th3 p)

theorem th368 {p r : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) (h : r ≤ᵉ p) :
    closedInt r XXREAL_0.posInfty \ TARSKI.singleton p = halfOpenR r p ∪ halfOpenL p XXREAL_0.posInfty :=
  th316 hp XXREAL_0.posInfty_isExtReal hr h (XXREAL_0.th3 p)

theorem th369 {p r : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) :
    closedInt r XXREAL_0.posInfty \ openInt p XXREAL_0.posInfty = closedInt r p ∪ TARSKI.singleton XXREAL_0.posInfty :=
  th318 hp XXREAL_0.posInfty_isExtReal hr (XXREAL_0.th3 r) (XXREAL_0.th3 p)

theorem th370 {p r : TarskiSet.{u}} (hp : isExtReal p) (hr : isExtReal r) :
    closedInt r XXREAL_0.posInfty \ halfOpenR p XXREAL_0.posInfty = halfOpenR r p ∪ TARSKI.singleton XXREAL_0.posInfty :=
  th320 hp XXREAL_0.posInfty_isExtReal hr (XXREAL_0.th3 r) (XXREAL_0.th3 p)

theorem th371 {p r : TarskiSet.{u}} (hp : isExtReal p) (hr : isReal r) :
    halfOpenL r XXREAL_0.posInfty \ openInt p XXREAL_0.posInfty = halfOpenL r p ∪ TARSKI.singleton XXREAL_0.posInfty :=
  th317 hp XXREAL_0.posInfty_isExtReal (real_isExtReal hr) (XXREAL_0.th9 hr) (XXREAL_0.th3 p)

theorem th372 {p r : TarskiSet.{u}} (hp : isExtReal p) (hr : isReal r) :
    halfOpenL r XXREAL_0.posInfty \ halfOpenR p XXREAL_0.posInfty = openInt r p ∪ TARSKI.singleton XXREAL_0.posInfty :=
  th319 hp XXREAL_0.posInfty_isExtReal (real_isExtReal hr) (XXREAL_0.th9 hr) (XXREAL_0.th3 p)

theorem th373 {p s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) (h : p ≤ᵉ s) :
    closedInt p XXREAL_0.posInfty \ openInt p s = TARSKI.singleton p ∪ closedInt s XXREAL_0.posInfty :=
  th322 hp XXREAL_0.posInfty_isExtReal hs h (XXREAL_0.th3 p)

theorem th374 {p s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) (h : p ≤ᵉ s) :
    closedInt p XXREAL_0.posInfty \ halfOpenL p s = TARSKI.singleton p ∪ halfOpenL s XXREAL_0.posInfty :=
  th324 hp XXREAL_0.posInfty_isExtReal hs h (XXREAL_0.th3 p)

theorem th375 {p s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) :
    closedInt XXREAL_0.negInfty XXREAL_0.posInfty \ openInt p s =
      closedInt XXREAL_0.negInfty p ∪ closedInt s XXREAL_0.posInfty :=
  th326 hp XXREAL_0.posInfty_isExtReal hs (XXREAL_0.th3 p)

theorem th376 {p s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) :
    halfOpenR XXREAL_0.negInfty XXREAL_0.posInfty \ halfOpenR p s =
      halfOpenR XXREAL_0.negInfty p ∪ halfOpenR s XXREAL_0.posInfty :=
  th327 hp XXREAL_0.posInfty_isExtReal hs (XXREAL_0.th3 p)

theorem th377 {p s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) :
    closedInt XXREAL_0.negInfty XXREAL_0.posInfty \ halfOpenR p s =
      halfOpenR XXREAL_0.negInfty p ∪ closedInt s XXREAL_0.posInfty :=
  th328 hp XXREAL_0.posInfty_isExtReal hs (XXREAL_0.th3 p)

theorem th378 {p s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) :
    closedInt XXREAL_0.negInfty XXREAL_0.posInfty \ halfOpenL p s =
      closedInt XXREAL_0.negInfty p ∪ halfOpenL s XXREAL_0.posInfty :=
  th330 hp XXREAL_0.posInfty_isExtReal hs (XXREAL_0.th3 p)

theorem th379 {p s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) :
    halfOpenR XXREAL_0.negInfty XXREAL_0.posInfty \ closedInt p s =
      halfOpenR XXREAL_0.negInfty p ∪ openInt s XXREAL_0.posInfty :=
  th331 hp XXREAL_0.posInfty_isExtReal hs (XXREAL_0.th3 p)

theorem th380 {p s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) :
    closedInt XXREAL_0.negInfty XXREAL_0.posInfty \ closedInt p s =
      halfOpenR XXREAL_0.negInfty p ∪ halfOpenL s XXREAL_0.posInfty :=
  th332 hp XXREAL_0.posInfty_isExtReal hs (XXREAL_0.th3 p)

theorem th381 {p s : TarskiSet.{u}} (hp : isExtReal p) (hs : isReal s) :
    halfOpenL XXREAL_0.negInfty XXREAL_0.posInfty \ openInt p s =
      halfOpenL XXREAL_0.negInfty p ∪ closedInt s XXREAL_0.posInfty :=
  th334 hp XXREAL_0.posInfty_isExtReal hs (XXREAL_0.th3 p)

theorem th382 {p s : TarskiSet.{u}} (hp : isExtReal p) (hs : isReal s) :
    NUMBERS.REAL \ halfOpenR p s =
      openInt XXREAL_0.negInfty p ∪ halfOpenR s XXREAL_0.posInfty := by
  rw [th224]; exact th335 hp XXREAL_0.posInfty_isExtReal hs (XXREAL_0.th3 p)

theorem th383 {p s : TarskiSet.{u}} (hp : isExtReal p) (hs : isReal s) :
    halfOpenL XXREAL_0.negInfty XXREAL_0.posInfty \ halfOpenR p s =
      openInt XXREAL_0.negInfty p ∪ closedInt s XXREAL_0.posInfty :=
  th336 hp XXREAL_0.posInfty_isExtReal hs (XXREAL_0.th3 p)

theorem th384 {p s : TarskiSet.{u}} (hp : isExtReal p) (hs : isReal s) :
    halfOpenL XXREAL_0.negInfty XXREAL_0.posInfty \ halfOpenL p s =
      halfOpenL XXREAL_0.negInfty p ∪ halfOpenL s XXREAL_0.posInfty :=
  th338 hp XXREAL_0.posInfty_isExtReal hs (XXREAL_0.th3 p)

theorem th385 {p s : TarskiSet.{u}} (hp : isExtReal p) (hs : isExtReal s) :
    NUMBERS.REAL \ closedInt p s =
      openInt XXREAL_0.negInfty p ∪ openInt s XXREAL_0.posInfty := by
  rw [th224]; exact th339 hp XXREAL_0.posInfty_isExtReal hs (XXREAL_0.th3 p)

theorem th386 {p s : TarskiSet.{u}} (hp : isExtReal p) (hs : isReal s) :
    halfOpenL XXREAL_0.negInfty XXREAL_0.posInfty \ closedInt p s =
      openInt XXREAL_0.negInfty p ∪ halfOpenL s XXREAL_0.posInfty :=
  th340 hp XXREAL_0.posInfty_isExtReal hs (XXREAL_0.th3 p)

theorem th387 {p : TarskiSet.{u}} (hp : isExtReal p) :
    halfOpenR XXREAL_0.negInfty XXREAL_0.posInfty \ TARSKI.singleton p =
      halfOpenR XXREAL_0.negInfty p ∪ openInt p XXREAL_0.posInfty :=
  th341 hp XXREAL_0.posInfty_isExtReal (XXREAL_0.th3 p)

theorem th388 {p : TarskiSet.{u}} (hp : isExtReal p) :
    closedInt XXREAL_0.negInfty XXREAL_0.posInfty \ TARSKI.singleton p =
      halfOpenR XXREAL_0.negInfty p ∪ halfOpenL p XXREAL_0.posInfty :=
  th342 hp XXREAL_0.posInfty_isExtReal (XXREAL_0.th3 p)

theorem th389 {p : TarskiSet.{u}} (hp : isExtReal p) :
    NUMBERS.REAL \ TARSKI.singleton p =
      openInt XXREAL_0.negInfty p ∪ openInt p XXREAL_0.posInfty := by
  rw [th224]; exact th349 hp XXREAL_0.posInfty_isExtReal (XXREAL_0.th3 p)

theorem th390 {p : TarskiSet.{u}} (hp : isReal p) :
    halfOpenL XXREAL_0.negInfty XXREAL_0.posInfty \ TARSKI.singleton p =
      openInt XXREAL_0.negInfty p ∪ halfOpenL p XXREAL_0.posInfty :=
  th350 hp XXREAL_0.posInfty_isExtReal (XXREAL_0.th3 p)

theorem th391 {p r s : TarskiSet.{u}} (hp : isReal p) (hr : isExtReal r) (hs : isExtReal s) (h : r <ᵉ s) :
    openInt r XXREAL_0.posInfty \ openInt p s = halfOpenL r p ∪ halfOpenR s XXREAL_0.posInfty :=
  th297 (real_isExtReal hp) XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th9 hp)

theorem th392 {p r s : TarskiSet.{u}} (hp : isReal p) (hr : isExtReal r) (hs : isExtReal s) (h : r ≤ᵉ s) :
    halfOpenR r XXREAL_0.posInfty \ openInt p s = closedInt r p ∪ halfOpenR s XXREAL_0.posInfty :=
  th298 (real_isExtReal hp) XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th9 hp)

theorem th393 {p r s : TarskiSet.{u}} (hp : isReal p) (hr : isExtReal r) (hs : isExtReal s) (h : r <ᵉ s) :
    openInt r XXREAL_0.posInfty \ halfOpenL p s = halfOpenL r p ∪ openInt s XXREAL_0.posInfty :=
  th305 (real_isExtReal hp) XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th9 hp)

theorem th394 {p r s : TarskiSet.{u}} (hp : isReal p) (hr : isExtReal r) (hs : isExtReal s) (h : r ≤ᵉ s) :
    halfOpenR r XXREAL_0.posInfty \ halfOpenL p s = closedInt r p ∪ openInt s XXREAL_0.posInfty :=
  th306 (real_isExtReal hp) XXREAL_0.posInfty_isExtReal hr hs h (XXREAL_0.th9 hp)

theorem th395 {p s : TarskiSet.{u}} (hp : isReal p) (hs : isExtReal s) (h : p ≤ᵉ s) :
    halfOpenR p XXREAL_0.posInfty \ halfOpenL p s = TARSKI.singleton p ∪ openInt s XXREAL_0.posInfty :=
  th323 (real_isExtReal hp) XXREAL_0.posInfty_isExtReal hs h (XXREAL_0.th9 hp)

theorem th396 {p s : TarskiSet.{u}} (hp : isReal p) (hs : isExtReal s) :
    halfOpenR XXREAL_0.negInfty XXREAL_0.posInfty \ openInt p s =
      closedInt XXREAL_0.negInfty p ∪ halfOpenR s XXREAL_0.posInfty :=
  th325 (real_isExtReal hp) XXREAL_0.posInfty_isExtReal hs (XXREAL_0.th9 hp)

theorem th397 {p s : TarskiSet.{u}} (hp : isReal p) (hs : isExtReal s) :
    halfOpenR XXREAL_0.negInfty XXREAL_0.posInfty \ halfOpenL p s =
      closedInt XXREAL_0.negInfty p ∪ openInt s XXREAL_0.posInfty :=
  th329 (real_isExtReal hp) XXREAL_0.posInfty_isExtReal hs (XXREAL_0.th9 hp)

theorem th398 {p s : TarskiSet.{u}} (hp : isReal p) (hs : isReal s) :
    NUMBERS.REAL \ openInt p s =
      halfOpenL XXREAL_0.negInfty p ∪ halfOpenR s XXREAL_0.posInfty := by
  rw [th224]; exact th333 (real_isExtReal hp) XXREAL_0.posInfty_isExtReal hs (XXREAL_0.th9 hp)

theorem th399 {p s : TarskiSet.{u}} (hp : isReal p) (hs : isReal s) :
    NUMBERS.REAL \ halfOpenL p s =
      halfOpenL XXREAL_0.negInfty p ∪ openInt s XXREAL_0.posInfty := by
  rw [th224]; exact th337 (real_isExtReal hp) XXREAL_0.posInfty_isExtReal hs (XXREAL_0.th9 hp)

theorem th400 {p s : TarskiSet.{u}} (hp : isReal p) (hs : isExtReal s) (h : p ≤ᵉ s) :
    halfOpenR p XXREAL_0.posInfty \ openInt p s = TARSKI.singleton p ∪ halfOpenR s XXREAL_0.posInfty :=
  th321 (real_isExtReal hp) XXREAL_0.posInfty_isExtReal hs h (XXREAL_0.th9 hp)

/-! ## Endpoint differences `th401`–`th412`, adjacent ops `th413`–`th418`, ray endpoint unions `th419`–`th428` -/

theorem th401 {r s : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (h : r <ᵉ s) :
    closedInt r s \ halfOpenR r s = TARSKI.singleton s := by
  rw [th184 hr hs hs h, th17 hs]

theorem th402 {r s : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (h : r <ᵉ s) :
    halfOpenL r s \ openInt r s = TARSKI.singleton s := by
  rw [th188 hr hs hs h, th17 hs]

theorem th403 {r t : TarskiSet.{u}} (hr : isExtReal r) (ht : isExtReal t) (h : r <ᵉ t) :
    closedInt r t \ halfOpenL r t = TARSKI.singleton r := by
  rw [th192 hr hr ht h, th17 hr]

theorem th404 {r t : TarskiSet.{u}} (hr : isExtReal r) (ht : isExtReal t) (h : r <ᵉ t) :
    halfOpenR r t \ openInt r t = TARSKI.singleton r := by
  rw [th196 hr hr ht h, th17 hr]

theorem th405 {s : TarskiSet.{u}} (hs : isReal s) :
    closedInt XXREAL_0.negInfty s \ halfOpenR XXREAL_0.negInfty s = TARSKI.singleton s :=
  th401 XXREAL_0.negInfty_isExtReal (real_isExtReal hs) (XXREAL_0.th12 hs)

theorem th406 {s : TarskiSet.{u}} (hs : isReal s) :
    halfOpenL XXREAL_0.negInfty s \ openInt XXREAL_0.negInfty s = TARSKI.singleton s :=
  th402 XXREAL_0.negInfty_isExtReal (real_isExtReal hs) (XXREAL_0.th12 hs)

theorem th407 {s : TarskiSet.{u}} (hs : isReal s) :
    closedInt XXREAL_0.negInfty s \ halfOpenL XXREAL_0.negInfty s = TARSKI.singleton XXREAL_0.negInfty :=
  th403 XXREAL_0.negInfty_isExtReal (real_isExtReal hs) (XXREAL_0.th12 hs)

theorem th408 {s : TarskiSet.{u}} (hs : isReal s) :
    halfOpenR XXREAL_0.negInfty s \ openInt XXREAL_0.negInfty s = TARSKI.singleton XXREAL_0.negInfty :=
  th404 XXREAL_0.negInfty_isExtReal (real_isExtReal hs) (XXREAL_0.th12 hs)

theorem th409 {s : TarskiSet.{u}} (hs : isReal s) :
    closedInt s XXREAL_0.posInfty \ halfOpenR s XXREAL_0.posInfty = TARSKI.singleton XXREAL_0.posInfty :=
  th401 (real_isExtReal hs) XXREAL_0.posInfty_isExtReal (XXREAL_0.th9 hs)

theorem th410 {s : TarskiSet.{u}} (hs : isReal s) :
    halfOpenL s XXREAL_0.posInfty \ openInt s XXREAL_0.posInfty = TARSKI.singleton XXREAL_0.posInfty :=
  th402 (real_isExtReal hs) XXREAL_0.posInfty_isExtReal (XXREAL_0.th9 hs)

theorem th411 {s : TarskiSet.{u}} (hs : isReal s) :
    closedInt s XXREAL_0.posInfty \ halfOpenL s XXREAL_0.posInfty = TARSKI.singleton s :=
  th403 (real_isExtReal hs) XXREAL_0.posInfty_isExtReal (XXREAL_0.th9 hs)

theorem th412 {s : TarskiSet.{u}} (hs : isReal s) :
    halfOpenR s XXREAL_0.posInfty \ openInt s XXREAL_0.posInfty = TARSKI.singleton s :=
  th404 (real_isExtReal hs) XXREAL_0.posInfty_isExtReal (XXREAL_0.th9 hs)

theorem th413 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h1 : r ≤ᵉ s) (h2 : s <ᵉ t) : closedInt r s ∪ halfOpenR s t = halfOpenR r t :=
  th176 hr ht hs hs h1 (le_refl' hs) h2

theorem th414 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h1 : r <ᵉ s) (h2 : s ≤ᵉ t) : halfOpenL r s ∪ closedInt s t = halfOpenL r t :=
  th177 hr ht hs hs h1 h2 (le_refl' hs)

theorem th415 {r s t : TarskiSet.{u}} (hr : isExtReal r) (hs : isExtReal s) (ht : isExtReal t)
    (h1 : r <ᵉ s) (h2 : s <ᵉ t) : halfOpenL r s ∪ halfOpenR s t = openInt r t :=
  th172 hr hs ht h1 h2

theorem th416 {r s t : TarskiSet.{u}} (_hr : isExtReal r) (hs : isExtReal s) (_ht : isExtReal t)
    (h1 : r ≤ᵉ s) (h2 : s <ᵉ t) : closedInt r s ∩ halfOpenR s t = TARSKI.singleton s := by
  refine TARSKI.th1 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    obtain ⟨hxE, _, hxs⟩ := mem_closedInt_iff.mp hx1
    obtain ⟨_, hsx, _⟩ := mem_halfOpenR_iff.mp hx2
    exact (TARSKI.def1 _ _).mpr (le_antisymm' hxE hs hxs hsx)
  · rw [(TARSKI.def1 _ _).mp hx]
    exact (XBOOLE_0.def4 _ _ _).mpr
      ⟨mem_closedInt_iff.mpr ⟨hs, h1, le_refl' hs⟩, mem_halfOpenR_iff.mpr ⟨hs, le_refl' hs, h2⟩⟩

theorem th417 {r s t : TarskiSet.{u}} (_hr : isExtReal r) (hs : isExtReal s) (_ht : isExtReal t)
    (h1 : r <ᵉ s) (h2 : s ≤ᵉ t) : halfOpenL r s ∩ closedInt s t = TARSKI.singleton s := by
  refine TARSKI.th1 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    obtain ⟨hxE, _, hxs⟩ := mem_halfOpenL_iff.mp hx1
    obtain ⟨_, hsx, _⟩ := mem_closedInt_iff.mp hx2
    exact (TARSKI.def1 _ _).mpr (le_antisymm' hxE hs hxs hsx)
  · rw [(TARSKI.def1 _ _).mp hx]
    exact (XBOOLE_0.def4 _ _ _).mpr
      ⟨mem_halfOpenL_iff.mpr ⟨hs, h1, le_refl' hs⟩, mem_closedInt_iff.mpr ⟨hs, le_refl' hs, h2⟩⟩

theorem th418 {r s t : TarskiSet.{u}} (_hr : isExtReal r) (hs : isExtReal s) (_ht : isExtReal t)
    (h1 : r ≤ᵉ s) (h2 : s ≤ᵉ t) : closedInt r s ∩ closedInt s t = TARSKI.singleton s := by
  refine TARSKI.th1 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    obtain ⟨hxE, _, hxs⟩ := mem_closedInt_iff.mp hx1
    obtain ⟨_, hsx, _⟩ := mem_closedInt_iff.mp hx2
    exact (TARSKI.def1 _ _).mpr (le_antisymm' hxE hs hxs hsx)
  · rw [(TARSKI.def1 _ _).mp hx]
    exact (XBOOLE_0.def4 _ _ _).mpr
      ⟨mem_closedInt_iff.mpr ⟨hs, h1, le_refl' hs⟩, mem_closedInt_iff.mpr ⟨hs, le_refl' hs, h2⟩⟩

theorem th419 {s : TarskiSet.{u}} (hs : isExtReal s) :
    closedInt XXREAL_0.negInfty s = openInt XXREAL_0.negInfty s ∪ TARSKI.upair XXREAL_0.negInfty s :=
  th128 XXREAL_0.negInfty_isExtReal hs (XXREAL_0.th5 s)

theorem th420 {s : TarskiSet.{u}} (hs : isExtReal s) :
    closedInt XXREAL_0.negInfty s = halfOpenR XXREAL_0.negInfty s ∪ TARSKI.singleton s :=
  th129 XXREAL_0.negInfty_isExtReal hs (XXREAL_0.th5 s)

theorem th421 {s : TarskiSet.{u}} (hs : isExtReal s) :
    closedInt XXREAL_0.negInfty s = TARSKI.singleton XXREAL_0.negInfty ∪ halfOpenL XXREAL_0.negInfty s :=
  th130 XXREAL_0.negInfty_isExtReal hs (XXREAL_0.th5 s)

theorem th422 {s : TarskiSet.{u}} (hs : isReal s) :
    halfOpenR XXREAL_0.negInfty s = TARSKI.singleton XXREAL_0.negInfty ∪ openInt XXREAL_0.negInfty s :=
  th131 XXREAL_0.negInfty_isExtReal (real_isExtReal hs) (XXREAL_0.th12 hs)

theorem th423 {s : TarskiSet.{u}} (hs : isReal s) :
    halfOpenL XXREAL_0.negInfty s = openInt XXREAL_0.negInfty s ∪ TARSKI.singleton s :=
  th132 XXREAL_0.negInfty_isExtReal (real_isExtReal hs) (XXREAL_0.th12 hs)

theorem th424 {r : TarskiSet.{u}} (hr : isExtReal r) :
    closedInt r XXREAL_0.posInfty = openInt r XXREAL_0.posInfty ∪ TARSKI.upair r XXREAL_0.posInfty :=
  th128 hr XXREAL_0.posInfty_isExtReal (XXREAL_0.th3 r)

theorem th425 {r : TarskiSet.{u}} (hr : isExtReal r) :
    closedInt r XXREAL_0.posInfty = halfOpenR r XXREAL_0.posInfty ∪ TARSKI.singleton XXREAL_0.posInfty :=
  th129 hr XXREAL_0.posInfty_isExtReal (XXREAL_0.th3 r)

theorem th426 {r : TarskiSet.{u}} (hr : isExtReal r) :
    closedInt r XXREAL_0.posInfty = TARSKI.singleton r ∪ halfOpenL r XXREAL_0.posInfty :=
  th130 hr XXREAL_0.posInfty_isExtReal (XXREAL_0.th3 r)

theorem th427 {r : TarskiSet.{u}} (hr : isReal r) :
    halfOpenR r XXREAL_0.posInfty = TARSKI.singleton r ∪ openInt r XXREAL_0.posInfty :=
  th131 (real_isExtReal hr) XXREAL_0.posInfty_isExtReal (XXREAL_0.th9 hr)

theorem th428 {r : TarskiSet.{u}} (hr : isReal r) :
    halfOpenL r XXREAL_0.posInfty = openInt r XXREAL_0.posInfty ∪ TARSKI.singleton XXREAL_0.posInfty :=
  th132 (real_isExtReal hr) XXREAL_0.posInfty_isExtReal (XXREAL_0.th9 hr)

end XXREAL_1
