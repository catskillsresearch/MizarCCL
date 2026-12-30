/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/arytm_2.miz`.
Authors: Grzegorz Bancerek (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.ORDINAL1
public import MizarCCL.ORDINAL2
public import MizarCCL.ORDINAL3
public import MizarCCL.ARYTM_3

/-!
# Non Negative Real Numbers

1–1 Lean rendering of Mizar article `ARYTM_2`
(`vendor/mml/arytm_2.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 44 in `mizarccl_translation_order.yaml`).

Covers:
- Dedekind cuts `DEDEKIND_CUTS` (`def1`), non-negative reals `REALplus` (`def2`),
  `DEDEKIND_CUT` (`def3`), `GLUED` (`def4`), order `le` / `lt` (`def5`),
  cut addition `cutAdd` (`def6`), cut multiplication `cutMul` (`def7`),
  real addition `add` (`def8`), real multiplication `mul` (`def9`);
- All 21 theorem slots (`th1`–`th21`; no canceled slots), lemmas `lm1`–`lm47`,
  and registrations.
-/

@[expose] public section

universe u

open TarskiSet TARSKI

attribute [local instance] Classical.propDecidable

namespace ARYTM_2

local infixl:65 " +ʳ " => ARYTM_3.add
local infixl:70 " *ʳ " => ARYTM_3.mul
local infix:50 " ≤ʳ " => ARYTM_3.le
local infix:50 " <ʳ " => ARYTM_3.lt

private theorem eq_of_mem {X Y : TarskiSet.{u}}
    (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  TARSKI.th1 h

private theorem le_refl_rat {r : TarskiSet.{u}} (hr : r ∈ ARYTM_3.RATplus) : r ≤ʳ r :=
  ⟨∅, ARYTM_3.empty_mem_RATplus, (ARYTM_3.th50 hr).symm⟩

private theorem not_lt_self_rat {r : TarskiSet.{u}} (hr : r ∈ ARYTM_3.RATplus) : ¬ (r <ʳ r) :=
  fun h => h (le_refl_rat hr)

/-- The rational lower ray `{s ∈ RAT+ : s < t}`. -/
noncomputable def lowerRay (t : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation ARYTM_3.RATplus (fun s => s <ʳ t))

theorem mem_lowerRay {t s : TarskiSet.{u}} :
    s ∈ lowerRay t ↔ s ∈ ARYTM_3.RATplus ∧ s <ʳ t :=
  Classical.choose_spec (XBOOLE_0.sch_separation ARYTM_3.RATplus (fun s => s <ʳ t)) s

theorem lowerRay_sub (t : TarskiSet.{u}) : lowerRay t ⊆ ARYTM_3.RATplus :=
  fun _ hs => (mem_lowerRay.mp hs).1

theorem lowerRay_empty : lowerRay (∅ : TarskiSet.{u}) = ∅ :=
  XBOOLE_0.empty_eq fun ⟨_s, hs⟩ =>
    let ⟨hsR, hlt⟩ := mem_lowerRay.mp hs
    hlt (ARYTM_3.th64 hsR)

/-- `IR`: downward-closed subsets of `RAT+` with no greatest element. -/
noncomputable def IR : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool ARYTM_3.RATplus)
    (fun A => ∀ r, r ∈ ARYTM_3.RATplus → r ∈ A →
      (∀ s, s ∈ ARYTM_3.RATplus → s ≤ʳ r → s ∈ A) ∧
      (∃ s, s ∈ ARYTM_3.RATplus ∧ s ∈ A ∧ r <ʳ s)))

theorem mem_IR {A : TarskiSet.{u}} :
    A ∈ IR ↔
      A ⊆ ARYTM_3.RATplus ∧
      ∀ r, r ∈ ARYTM_3.RATplus → r ∈ A →
        (∀ s, s ∈ ARYTM_3.RATplus → s ≤ʳ r → s ∈ A) ∧
        (∃ s, s ∈ ARYTM_3.RATplus ∧ s ∈ A ∧ r <ʳ s) := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.bool ARYTM_3.RATplus)
    (fun A => ∀ r, r ∈ ARYTM_3.RATplus → r ∈ A →
      (∀ s, s ∈ ARYTM_3.RATplus → s ≤ʳ r → s ∈ A) ∧
      (∃ s, s ∈ ARYTM_3.RATplus ∧ s ∈ A ∧ r <ʳ s))) A
  unfold IR
  rw [hspec, ZFMISC_1.def1]

/-- `RA`: rational lower rays `{s < t}` for `t ∈ RAT+, t ≠ ∅`. -/
noncomputable def RA : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool ARYTM_3.RATplus)
    (fun A => ∃ t, t ∈ ARYTM_3.RATplus ∧ t ≠ ∅ ∧ A = lowerRay t))

theorem mem_RA {A : TarskiSet.{u}} :
    A ∈ RA ↔ ∃ t, t ∈ ARYTM_3.RATplus ∧ t ≠ ∅ ∧ A = lowerRay t := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.bool ARYTM_3.RATplus)
    (fun A => ∃ t, t ∈ ARYTM_3.RATplus ∧ t ≠ ∅ ∧ A = lowerRay t)) A
  unfold RA
  rw [hspec, ZFMISC_1.def1]
  constructor
  · exact fun h => h.2
  · rintro ⟨t, ht, ht0, rfl⟩
    exact ⟨lowerRay_sub t, t, ht, ht0, rfl⟩

/-- `ARYTM_2:def 1` (`DEDEKIND_CUTS`). -/
noncomputable def DEDEKIND_CUTS : TarskiSet.{u} :=
  IR \ TARSKI.singleton ARYTM_3.RATplus

theorem def1 : DEDEKIND_CUTS = IR \ TARSKI.singleton ARYTM_3.RATplus := rfl

theorem mem_DEDEKIND_CUTS {A : TarskiSet.{u}} :
    A ∈ DEDEKIND_CUTS ↔ A ∈ IR ∧ A ≠ ARYTM_3.RATplus := by
  unfold DEDEKIND_CUTS
  rw [XBOOLE_0.def5, TARSKI.def1]

theorem DEDEKIND_CUTS_sub : DEDEKIND_CUTS ⊆ ZFMISC_1.bool ARYTM_3.RATplus := by
  intro A hA
  exact (ZFMISC_1.def1 _ _).mpr (mem_IR.mp (mem_DEDEKIND_CUTS.mp hA).1).1

/-- `ARYTM_2:Lm8`. -/
theorem lm8 : (∅ : TarskiSet.{u}) ∈ DEDEKIND_CUTS := by
  rw [mem_DEDEKIND_CUTS, mem_IR]
  refine ⟨⟨XBOOLE_1.th2, fun r _ hr => ((XBOOLE_0.empty_iff r).mp hr).elim⟩, ?_⟩
  intro h
  exact ARYTM_3.RATplus_nonempty (h ▸ XBOOLE_0.emptySet_empty)

/-- Registration: `DEDEKIND_CUTS` is non empty. -/
theorem DEDEKIND_CUTS_nonempty : ¬ XBOOLE_0.isEmpty (DEDEKIND_CUTS : TarskiSet.{u}) :=
  fun h => h ⟨∅, lm8⟩

theorem lowerRay_mem_DEDEKIND_CUTS {t : TarskiSet.{u}} (ht : t ∈ ARYTM_3.RATplus) :
    lowerRay t ∈ DEDEKIND_CUTS := by
  rw [mem_DEDEKIND_CUTS, mem_IR]
  refine ⟨⟨lowerRay_sub t, ?_⟩, ?_⟩
  · intro r hr hrL
    have hrt : r <ʳ t := (mem_lowerRay.mp hrL).2
    constructor
    · intro s hs hsr
      exact mem_lowerRay.mpr ⟨hs, ARYTM_3.th69 hs hr ht (Or.inr ⟨hsr, hrt⟩)⟩
    · obtain ⟨s, hs, hrs, hst⟩ := ARYTM_3.th93 hr ht hrt
      exact ⟨s, hs, mem_lowerRay.mpr ⟨hs, hst⟩, hrs⟩
  · intro hEq
    have htIn : t ∈ lowerRay t := hEq ▸ ht
    exact not_lt_self_rat ht (mem_lowerRay.mp htIn).2

/-- `ARYTM_2:def 2` (`REAL+`). -/
noncomputable def REALplus : TarskiSet.{u} :=
  (ARYTM_3.RATplus ∪ DEDEKIND_CUTS) \ RA

theorem def2 : REALplus = (ARYTM_3.RATplus ∪ DEDEKIND_CUTS) \ RA := rfl

/-- `ARYTM_2:Lm1`. -/
theorem lm1 : ¬ ∃ x y : TarskiSet.{u}, TARSKI.pair x y ∈ IR := by
  rintro ⟨x, y, hIR⟩
  obtain ⟨hsub, hcl⟩ := mem_IR.mp hIR
  -- TARSKI.pair x y = {{x, y}, {x}} has at most 2 elements and is nonempty
  have h1 : TARSKI.singleton x ∈ TARSKI.pair x y := (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  have h2 : TARSKI.upair x y ∈ TARSKI.pair x y := (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  have h1R : TARSKI.singleton x ∈ ARYTM_3.RATplus := hsub _ h1
  have h2R : TARSKI.upair x y ∈ ARYTM_3.RATplus := hsub _ h2
  -- By hcl, there is no max element, yet {a, b} has a max!
  rcases ARYTM_3.le_connected h1R h2R with hle | hle
  · obtain ⟨s, hsR, hsIn, hlt⟩ := (hcl _ h2R h2).2
    rcases (TARSKI.def2 _ _ _).mp hsIn with rfl | rfl
    · exact not_lt_self_rat h2R hlt
    · exact hlt hle
  · obtain ⟨s, hsR, hsIn, hlt⟩ := (hcl _ h1R h1).2
    rcases (TARSKI.def2 _ _ _).mp hsIn with rfl | rfl
    · exact hlt hle
    · exact not_lt_self_rat h1R hlt

/-- `ARYTM_2:Lm2`. -/
theorem lm2 : XBOOLE_0.misses (ARYTM_3.RATplus : TarskiSet.{u}) RA := by
  rw [XBOOLE_0.def7]
  apply XBOOLE_0.empty_eq
  rintro ⟨A, hA⟩
  obtain ⟨hAR, hARA⟩ := (XBOOLE_0.def4 _ _ _).mp hA
  obtain ⟨t, ht, ht0, rfl⟩ := mem_RA.mp hARA
  exact ht0 ((ARYTM_3.th74 ht).mp hAR)

/-- `ARYTM_2:1` (`Th1`). -/
theorem th1 : (ARYTM_3.RATplus : TarskiSet.{u}) ⊆ REALplus := by
  intro r hr
  unfold REALplus
  rw [XBOOLE_0.def5, XBOOLE_0.def3]
  refine ⟨Or.inl hr, ?_⟩
  intro hRA
  have hmem : r ∈ ARYTM_3.RATplus ∩ RA := (XBOOLE_0.def4 _ _ _).mpr ⟨hr, hRA⟩
  rw [(XBOOLE_0.def7 _ _).mp lm2] at hmem
  exact (XBOOLE_0.empty_iff r).mp hmem

/-- `ARYTM_2:Lm3`. -/
theorem lm3 : (REALplus : TarskiSet.{u}) ⊆ ARYTM_3.RATplus ∪ IR := by
  intro x hx
  obtain ⟨h1, _⟩ := (XBOOLE_0.def5 _ _ _).mp hx
  rcases (XBOOLE_0.def3 _ _ _).mp h1 with hR | hD
  · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hR)
  · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr (mem_DEDEKIND_CUTS.mp hD).1)

/-- `ARYTM_2:Lm4`. -/
theorem lm4 : (DEDEKIND_CUTS \ RA : TarskiSet.{u}) ⊆ REALplus := by
  intro x hx
  obtain ⟨hD, hnRA⟩ := (XBOOLE_0.def5 _ _ _).mp hx
  exact (XBOOLE_0.def5 _ _ _).mpr ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inr hD), hnRA⟩

/-- `ARYTM_2:Lm5`. -/
theorem lm5 : (ORDINAL1.omega : TarskiSet.{u}) ⊆ ARYTM_3.RATplus :=
  ARYTM_3.lm5

/-- `ARYTM_2:2`. -/
theorem th2 : (ORDINAL1.omega : TarskiSet.{u}) ⊆ REALplus :=
  XBOOLE_1.th1 lm5 th1

/-- Registration: `REAL+` is non empty. -/
theorem REALplus_nonempty : ¬ XBOOLE_0.isEmpty (REALplus : TarskiSet.{u}) :=
  fun h => ARYTM_3.RATplus_nonempty fun ⟨x, hx⟩ => h ⟨x, th1 x hx⟩

/-- `ARYTM_2:def 3` (`DEDEKIND_CUT x`). -/
noncomputable def DEDEKIND_CUT (x : TarskiSet.{u}) : TarskiSet.{u} :=
  if x ∈ ARYTM_3.RATplus then lowerRay x else x

theorem DEDEKIND_CUT_mem {x : TarskiSet.{u}} (hx : x ∈ REALplus) :
    DEDEKIND_CUT x ∈ DEDEKIND_CUTS := by
  unfold DEDEKIND_CUT
  by_cases h : x ∈ ARYTM_3.RATplus
  · rw [ite_eq_left h]; exact lowerRay_mem_DEDEKIND_CUTS h
  · rw [ite_eq_right h]
    obtain ⟨h1, _⟩ := (XBOOLE_0.def5 _ _ _).mp hx
    rcases (XBOOLE_0.def3 _ _ _).mp h1 with hR | hD
    · exact (h hR).elim
    · exact hD

theorem def3 {x : TarskiSet.{u}} (_hx : x ∈ REALplus) :
    (x ∈ ARYTM_3.RATplus → DEDEKIND_CUT x = lowerRay x) ∧
    (x ∉ ARYTM_3.RATplus → DEDEKIND_CUT x = x) :=
  ⟨fun h => by unfold DEDEKIND_CUT; rw [ite_eq_left h],
   fun h => by unfold DEDEKIND_CUT; rw [ite_eq_right h]⟩

/-- `ARYTM_2:3`. -/
theorem th3 : ¬ ∃ y : TarskiSet.{u}, TARSKI.pair (∅ : TarskiSet.{u}) y ∈ REALplus := by
  rintro ⟨y, hy⟩
  rcases (XBOOLE_0.def3 _ _ _).mp (lm3 _ hy) with hR | hIR
  · exact ARYTM_3.th61 ⟨y, hR⟩
  · exact lm1 ⟨∅, y, hIR⟩

/-- `ARYTM_2:Lm6`. -/
theorem lm6 {s t : TarskiSet.{u}}
    (hs : s ∈ ARYTM_3.RATplus) (ht : t ∈ ARYTM_3.RATplus)
    (h : ∀ r, r ∈ ARYTM_3.RATplus → (r <ʳ s ↔ r <ʳ t)) : s = t := by
  apply Classical.byContradiction
  intro hne
  rcases ARYTM_3.le_connected hs ht with hst | hts
  · have hlt : s <ʳ t := (ARYTM_3.th68 hs ht).mpr ⟨hst, hne⟩
    exact not_lt_self_rat hs ((h s hs).mpr hlt)
  · have hlt : t <ʳ s := (ARYTM_3.th68 ht hs).mpr ⟨hts, Ne.symm hne⟩
    exact not_lt_self_rat ht ((h t ht).mp hlt)

/-- `ARYTM_2:def 4` (`GLUED x`). -/
noncomputable def GLUED (A : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ∃ r, r ∈ ARYTM_3.RATplus ∧ A = lowerRay r then Classical.choose h else A

theorem GLUED_mem {A : TarskiSet.{u}} (hA : A ∈ DEDEKIND_CUTS) :
    GLUED A ∈ REALplus := by
  unfold GLUED
  by_cases h : ∃ r, r ∈ ARYTM_3.RATplus ∧ A = lowerRay r
  · rw [dite_eq_left h]
    exact th1 _ (Classical.choose_spec h).1
  · rw [dite_eq_right h]
    apply lm4
    rw [XBOOLE_0.def5]
    refine ⟨hA, ?_⟩
    intro hRA
    obtain ⟨t, ht, _, hEq⟩ := mem_RA.mp hRA
    exact h ⟨t, ht, hEq⟩

theorem def4 {A : TarskiSet.{u}} (_hA : A ∈ DEDEKIND_CUTS) :
    (∀ r, r ∈ ARYTM_3.RATplus → A = lowerRay r → GLUED A = r) ∧
    ((¬ ∃ r, r ∈ ARYTM_3.RATplus ∧ A = lowerRay r) → GLUED A = A) := by
  constructor
  · intro r hr hEq
    have hex : ∃ t, t ∈ ARYTM_3.RATplus ∧ A = lowerRay t := ⟨r, hr, hEq⟩
    unfold GLUED
    rw [dite_eq_left hex]
    obtain ⟨hr', hEq'⟩ := Classical.choose_spec hex
    apply lm6 hr' hr
    intro s hs
    have h1 : s ∈ lowerRay (Classical.choose hex) ↔ s ∈ lowerRay r := by rw [← hEq', hEq]
    rw [mem_lowerRay, mem_lowerRay] at h1
    exact ⟨fun h => (h1.mp ⟨hs, h⟩).2, fun h => (h1.mpr ⟨hs, h⟩).2⟩
  · intro hno
    unfold GLUED
    rw [dite_eq_right hno]

/-- `ARYTM_2:Lm7`. -/
theorem lm7 {B r : TarskiSet.{u}} (hB : B ∈ DEDEKIND_CUTS)
    (hr : r ∈ ARYTM_3.RATplus) (hrB : r ∈ B) :
    ∃ s, s ∈ ARYTM_3.RATplus ∧ s ∈ B ∧ r <ʳ s :=
  ((mem_IR.mp (mem_DEDEKIND_CUTS.mp hB).1).2 r hr hrB).2

/-- `ARYTM_2:Lm16`. -/
theorem lm16 {B r s : TarskiSet.{u}} (hB : B ∈ DEDEKIND_CUTS)
    (hr : r ∈ ARYTM_3.RATplus) (hs : s ∈ ARYTM_3.RATplus)
    (hrB : r ∈ B) (hsr : s ≤ʳ r) : s ∈ B :=
  ((mem_IR.mp (mem_DEDEKIND_CUTS.mp hB).1).2 r hr hrB).1 s hs hsr

/-- `ARYTM_2:Lm9`. -/
theorem lm9 : (DEDEKIND_CUTS ∩ ARYTM_3.RATplus : TarskiSet.{u}) = TARSKI.singleton ∅ := by
  apply eq_of_mem
  intro A
  rw [XBOOLE_0.def4, TARSKI.def1]
  constructor
  · rintro ⟨hAD, hAR⟩
    apply Classical.byContradiction
    intro hne
    have hsub := (mem_IR.mp (mem_DEDEKIND_CUTS.mp hAD).1).1
    have hAne : ¬ XBOOLE_0.isEmpty A := fun h => hne (XBOOLE_0.empty_eq h)
    obtain ⟨s, hsR, hsA, hmax⟩ := ARYTM_3.th91 hsub hAne hAR
    obtain ⟨t, htR, htA, hst⟩ := lm7 hAD hsR hsA
    exact hst (hmax t htR htA)
  · rintro rfl
    exact ⟨lm8, ARYTM_3.empty_mem_RATplus⟩

/-- `ARYTM_2:Lm10`. -/
theorem lm10 {x : TarskiSet.{u}} (hx : x ∈ REALplus) :
    DEDEKIND_CUT x = ∅ ↔ x = ∅ := by
  by_cases h : x ∈ ARYTM_3.RATplus
  · rw [(def3 hx).1 h]
    constructor
    · intro hEq
      apply Classical.byContradiction
      intro hx0
      have h0 : (∅ : TarskiSet.{u}) ∈ lowerRay x :=
        mem_lowerRay.mpr ⟨ARYTM_3.empty_mem_RATplus,
          (ARYTM_3.th68 ARYTM_3.empty_mem_RATplus h).mpr ⟨ARYTM_3.th64 h, Ne.symm hx0⟩⟩
      rw [hEq] at h0
      exact (XBOOLE_0.empty_iff _).mp h0
    · rintro rfl; exact lowerRay_empty
  · rw [(def3 hx).2 h]

/-- `ARYTM_2:Lm11`. -/
theorem lm11 {A : TarskiSet.{u}} (hA : A ∈ DEDEKIND_CUTS) :
    GLUED A = ∅ ↔ A = ∅ := by
  constructor
  · intro hG
    by_cases hex : ∃ r, r ∈ ARYTM_3.RATplus ∧ A = lowerRay r
    · obtain ⟨r, hr, hEq⟩ := hex
      have hr0 : r = ∅ := by rw [← (def4 hA).1 r hr hEq, hG]
      rw [hEq, hr0, lowerRay_empty]
    · rw [(def4 hA).2 hex] at hG; exact hG
  · rintro rfl
    exact (def4 lm8).1 ∅ ARYTM_3.empty_mem_RATplus lowerRay_empty.symm

/-- `ARYTM_2:Lm12`. -/
theorem lm12 {A : TarskiSet.{u}} (hA : A ∈ DEDEKIND_CUTS) :
    DEDEKIND_CUT (GLUED A) = A := by
  by_cases hex : ∃ r, r ∈ ARYTM_3.RATplus ∧ A = lowerRay r
  · obtain ⟨r, hr, hEq⟩ := hex
    rw [(def4 hA).1 r hr hEq, (def3 (th1 r hr)).1 hr, hEq]
  · rw [(def4 hA).2 hex]
    have hnotR : A ∉ ARYTM_3.RATplus := by
      intro hAR
      have hmem : A ∈ DEDEKIND_CUTS ∩ ARYTM_3.RATplus := (XBOOLE_0.def4 _ _ _).mpr ⟨hA, hAR⟩
      rw [lm9] at hmem
      have hA0 : A = ∅ := (TARSKI.def1 _ _).mp hmem
      exact hex ⟨∅, ARYTM_3.empty_mem_RATplus, hA0.trans lowerRay_empty.symm⟩
    have hAReal : A ∈ REALplus := by
      have hG := GLUED_mem hA
      rw [(def4 hA).2 hex] at hG; exact hG
    exact (def3 hAReal).2 hnotR

/-- `ARYTM_2:Lm13`. -/
theorem lm13 {x y : TarskiSet.{u}} (hx : x ∈ IR) (hy : y ∈ IR) :
    x ⊆ y ∨ y ⊆ x := by
  apply Classical.byContradiction
  intro hno
  have h1 : ¬ x ⊆ y := fun h => hno (Or.inl h)
  have h2 : ¬ y ⊆ x := fun h => hno (Or.inr h)
  have hex1 : ∃ r, r ∈ x ∧ r ∉ y := by
    apply Classical.byContradiction
    intro h; exact h1 (fun r hr => Classical.byContradiction fun hr' => h ⟨r, hr, hr'⟩)
  have hex2 : ∃ s, s ∈ y ∧ s ∉ x := by
    apply Classical.byContradiction
    intro h; exact h2 (fun s hs => Classical.byContradiction fun hs' => h ⟨s, hs, hs'⟩)
  obtain ⟨r, hrx, hrny⟩ := hex1
  obtain ⟨s, hsy, hsnx⟩ := hex2
  have hrR : r ∈ ARYTM_3.RATplus := (mem_IR.mp hx).1 r hrx
  have hsR : s ∈ ARYTM_3.RATplus := (mem_IR.mp hy).1 s hsy
  rcases ARYTM_3.le_connected hrR hsR with hrs | hsr
  · exact hrny (((mem_IR.mp hy).2 s hsR hsy).1 r hrR hrs)
  · exact hsnx (((mem_IR.mp hx).2 r hrR hrx).1 s hsR hsr)

/-- `ARYTM_2:Lm29`. -/
theorem lm29 {B r s : TarskiSet.{u}} (hB : B ∈ IR)
    (hr : r ∈ ARYTM_3.RATplus) (hs : s ∈ ARYTM_3.RATplus)
    (hrB : r ∈ B) (hsr : s ≤ʳ r) : s ∈ B :=
  ((mem_IR.mp hB).2 r hr hrB).1 s hs hsr

/-- `ARYTM_2:def 5` (`x <=' y` on `REAL+`). -/
def le (x y : TarskiSet.{u}) : Prop :=
  if x ∈ ARYTM_3.RATplus ∧ y ∈ ARYTM_3.RATplus then x ≤ʳ y
  else if x ∈ ARYTM_3.RATplus ∧ y ∉ ARYTM_3.RATplus then x ∈ y
  else if x ∉ ARYTM_3.RATplus ∧ y ∈ ARYTM_3.RATplus then y ∉ x
  else x ⊆ y

/-- Antonym `x < y` for `y <=' x` on `REAL+`. -/
def lt (x y : TarskiSet.{u}) : Prop := ¬ le y x

theorem def5 {x y : TarskiSet.{u}} :
    (x ∈ ARYTM_3.RATplus → y ∈ ARYTM_3.RATplus → (le x y ↔ x ≤ʳ y)) ∧
    (x ∈ ARYTM_3.RATplus → y ∉ ARYTM_3.RATplus → (le x y ↔ x ∈ y)) ∧
    (x ∉ ARYTM_3.RATplus → y ∈ ARYTM_3.RATplus → (le x y ↔ y ∉ x)) ∧
    (x ∉ ARYTM_3.RATplus → y ∉ ARYTM_3.RATplus → (le x y ↔ x ⊆ y)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hx hy; unfold le; rw [ite_eq_left ⟨hx, hy⟩]
  · intro hx hy; unfold le; rw [ite_eq_right (fun h => hy h.2), ite_eq_left ⟨hx, hy⟩]
  · intro hx hy; unfold le
    rw [ite_eq_right (fun h => hx h.1), ite_eq_right (fun h => hx h.1), ite_eq_left ⟨hx, hy⟩]
  · intro hx hy; unfold le
    rw [ite_eq_right (fun h => hx h.1), ite_eq_right (fun h => hx h.1), ite_eq_right (fun h => hy h.2)]

/-- Connectedness of `le` on `REAL+`. -/
theorem le_connected {x y : TarskiSet.{u}} (hx : x ∈ REALplus) (hy : y ∈ REALplus) :
    le x y ∨ le y x := by
  by_cases hxR : x ∈ ARYTM_3.RATplus <;> by_cases hyR : y ∈ ARYTM_3.RATplus
  · rw [def5.1 hxR hyR, def5.1 hyR hxR]
    exact ARYTM_3.le_connected hxR hyR
  · rw [def5.2.1 hxR hyR, def5.2.2.1 hyR hxR]
    exact Classical.em (x ∈ y)
  · rw [def5.2.2.1 hxR hyR, def5.2.1 hyR hxR]
    exact (Classical.em (y ∈ x)).symm
  · rw [def5.2.2.2 hxR hyR, def5.2.2.2 hyR hxR]
    have hxD : x ∈ DEDEKIND_CUTS := by
      rw [← (def3 hx).2 hxR]; exact DEDEKIND_CUT_mem hx
    have hyD : y ∈ DEDEKIND_CUTS := by
      rw [← (def3 hy).2 hyR]; exact DEDEKIND_CUT_mem hy
    exact lm13 (mem_DEDEKIND_CUTS.mp hxD).1 (mem_DEDEKIND_CUTS.mp hyD).1

/-- `ARYTM_2:Lm14`. -/
theorem lm14 {x y : TarskiSet.{u}}
    (hx : x ∈ ARYTM_3.RATplus) (hy : y ∈ ARYTM_3.RATplus) :
    le x y ↔ x ≤ʳ y :=
  def5.1 hx hy

/-- `ARYTM_2:Lm15`. -/
theorem lm15 {B : TarskiSet.{u}} (hB : B ∈ DEDEKIND_CUTS) (hB0 : B ≠ ∅) :
    ∃ r, r ∈ ARYTM_3.RATplus ∧ r ∈ B ∧ r ≠ ∅ := by
  have hex : ∃ s, s ∈ B := Classical.byContradiction fun h => hB0 (XBOOLE_0.empty_eq h)
  obtain ⟨s, hsB⟩ := hex
  have hsR : s ∈ ARYTM_3.RATplus := (mem_IR.mp (mem_DEDEKIND_CUTS.mp hB).1).1 s hsB
  obtain ⟨r, hrR, hrB, hsr⟩ := lm7 hB hsR hsB
  refine ⟨r, hrR, hrB, ?_⟩
  intro hr0; subst hr0
  exact hsr (ARYTM_3.th64 hsR)

/-- `ARYTM_2:Lm17`. -/
theorem lm17 {B : TarskiSet.{u}} (hB : B ∈ DEDEKIND_CUTS) (hB0 : B ≠ ∅) :
    (∅ : TarskiSet.{u}) ∈ B := by
  obtain ⟨r, hrR, hrB, _⟩ := lm15 hB hB0
  exact lm16 hB hrR ARYTM_3.empty_mem_RATplus hrB (ARYTM_3.th64 hrR)

/-- `ARYTM_2:Lm18`. -/
theorem lm18 {B r : TarskiSet.{u}}
    (hB : B ∈ DEDEKIND_CUTS \ RA) (hr : r ∈ ARYTM_3.RATplus)
    (hrnB : r ∉ B) (hB0 : B ≠ ∅) :
    ∃ s, s ∈ ARYTM_3.RATplus ∧ s ∉ B ∧ s <ʳ r := by
  obtain ⟨hBD, hBnRA⟩ := (XBOOLE_0.def5 _ _ _).mp hB
  apply Classical.byContradiction
  intro hno
  -- Then every s < r is in B, and every s ∈ B satisfies s < r, so B = lowerRay r!
  have hEq : B = lowerRay r := by
    apply eq_of_mem
    intro s
    rw [mem_lowerRay]
    constructor
    · intro hsB
      have hsR : s ∈ ARYTM_3.RATplus := (mem_IR.mp (mem_DEDEKIND_CUTS.mp hBD).1).1 s hsB
      refine ⟨hsR, ?_⟩
      intro hrs
      exact hrnB (lm16 hBD hsR hr hsB hrs)
    · rintro ⟨hsR, hsr⟩
      exact Classical.byContradiction fun hsnB => hno ⟨s, hsR, hsnB, hsr⟩
  have hr0 : r ≠ ∅ := by
    intro h0; subst h0
    rw [lowerRay_empty] at hEq
    exact hB0 hEq
  exact hBnRA (mem_RA.mpr ⟨r, hr, hr0, hEq⟩)

/-- `ARYTM_2:Lm19`. -/
theorem lm19 {x : TarskiSet.{u}} (hx : x ∈ REALplus) (h : DEDEKIND_CUT x ∈ RA) :
    x ∈ ARYTM_3.RATplus := by
  apply Classical.byContradiction
  intro hxR
  rw [(def3 hx).2 hxR] at h
  exact ((XBOOLE_0.def5 _ _ _).mp hx).2 h

/-- `ARYTM_2:Lm20`. -/
theorem lm20 {x y : TarskiSet.{u}} (hx : x ∈ REALplus) (hy : y ∈ REALplus)
    (h : DEDEKIND_CUT x ⊆ DEDEKIND_CUT y) : le x y := by
  by_cases hxR : x ∈ ARYTM_3.RATplus <;> by_cases hyR : y ∈ ARYTM_3.RATplus
  · rw [def5.1 hxR hyR]
    rw [(def3 hx).1 hxR, (def3 hy).1 hyR] at h
    apply Classical.byContradiction
    intro hnotle
    have hyx : y <ʳ x := hnotle
    have hyIn : y ∈ lowerRay x := mem_lowerRay.mpr ⟨hyR, hyx⟩
    exact not_lt_self_rat hyR (mem_lowerRay.mp (h y hyIn)).2
  · rw [def5.2.1 hxR hyR]
    rw [(def3 hx).1 hxR, (def3 hy).2 hyR] at h
    have hyD : y ∈ DEDEKIND_CUTS := by rw [← (def3 hy).2 hyR]; exact DEDEKIND_CUT_mem hy
    have hyNotRA : y ∉ RA := ((XBOOLE_0.def5 _ _ _).mp hy).2
    by_cases hx0 : x = ∅
    · subst hx0
      have hy0 : y ≠ ∅ := fun h0 => hyR (h0 ▸ ARYTM_3.empty_mem_RATplus)
      exact lm17 hyD hy0
    · apply Classical.byContradiction
      intro hxny
      have hy0 : y ≠ ∅ := fun h0 => hyR (h0 ▸ ARYTM_3.empty_mem_RATplus)
      obtain ⟨s, hsR, hsny, hsx⟩ :=
        lm18 ((XBOOLE_0.def5 _ _ _).mpr ⟨hyD, hyNotRA⟩) hxR hxny hy0
      exact hsny (h s (mem_lowerRay.mpr ⟨hsR, hsx⟩))
  · rw [def5.2.2.1 hxR hyR]
    rw [(def3 hx).2 hxR, (def3 hy).1 hyR] at h
    intro hyx
    exact not_lt_self_rat hyR (mem_lowerRay.mp (h y hyx)).2
  · rw [def5.2.2.2 hxR hyR]
    rw [(def3 hx).2 hxR, (def3 hy).2 hyR] at h
    exact h

/-- `ARYTM_2:Lm37` (proved early because it is the converse of `Lm20`). -/
theorem lm37 {x y : TarskiSet.{u}} (hx : x ∈ REALplus) (hy : y ∈ REALplus)
    (h : le x y) : DEDEKIND_CUT x ⊆ DEDEKIND_CUT y := by
  by_cases hxR : x ∈ ARYTM_3.RATplus <;> by_cases hyR : y ∈ ARYTM_3.RATplus
  · rw [def5.1 hxR hyR] at h
    rw [(def3 hx).1 hxR, (def3 hy).1 hyR]
    intro s hs
    obtain ⟨hsR, hsx⟩ := mem_lowerRay.mp hs
    exact mem_lowerRay.mpr ⟨hsR, ARYTM_3.th69 hsR hxR hyR (Or.inl ⟨hsx, h⟩)⟩
  · rw [def5.2.1 hxR hyR] at h
    rw [(def3 hx).1 hxR, (def3 hy).2 hyR]
    have hyD : y ∈ DEDEKIND_CUTS := by rw [← (def3 hy).2 hyR]; exact DEDEKIND_CUT_mem hy
    intro s hs
    obtain ⟨hsR, hsx⟩ := mem_lowerRay.mp hs
    exact lm16 hyD hxR hsR h ((ARYTM_3.th68 hsR hxR).mp hsx).1
  · rw [def5.2.2.1 hxR hyR] at h
    rw [(def3 hx).2 hxR, (def3 hy).1 hyR]
    have hxD : x ∈ DEDEKIND_CUTS := by rw [← (def3 hx).2 hxR]; exact DEDEKIND_CUT_mem hx
    intro s hs
    have hsR : s ∈ ARYTM_3.RATplus := (mem_IR.mp (mem_DEDEKIND_CUTS.mp hxD).1).1 s hs
    refine mem_lowerRay.mpr ⟨hsR, ?_⟩
    intro hys
    exact h (lm16 hxD hsR hyR hs hys)
  · rw [def5.2.2.2 hxR hyR] at h
    rw [(def3 hx).2 hxR, (def3 hy).2 hyR]
    exact h

/-- `ARYTM_2:Lm21`. -/
theorem lm21 {x y : TarskiSet.{u}} (_hx : x ∈ REALplus) (_hy : y ∈ REALplus)
    (h1 : le x y) (h2 : le y x) : x = y := by
  by_cases hxR : x ∈ ARYTM_3.RATplus <;> by_cases hyR : y ∈ ARYTM_3.RATplus
  · rw [def5.1 hxR hyR] at h1; rw [def5.1 hyR hxR] at h2
    exact ARYTM_3.th66 hxR hyR h1 h2
  · rw [def5.2.1 hxR hyR] at h1; rw [def5.2.2.1 hyR hxR] at h2
    exact (h2 h1).elim
  · rw [def5.2.2.1 hxR hyR] at h1; rw [def5.2.1 hyR hxR] at h2
    exact (h1 h2).elim
  · rw [def5.2.2.2 hxR hyR] at h1; rw [def5.2.2.2 hyR hxR] at h2
    exact XBOOLE_0.def10.mpr ⟨h1, h2⟩

/-- `ARYTM_2:Lm22`. -/
theorem lm22 {x y : TarskiSet.{u}} (hx : x ∈ REALplus) (hy : y ∈ REALplus)
    (h : DEDEKIND_CUT x = DEDEKIND_CUT y) : x = y :=
  lm21 hx hy (lm20 hx hy (h ▸ TARSKI.subset_refl _)) (lm20 hy hx (h ▸ TARSKI.subset_refl _))

/-- `ARYTM_2:Lm23`. -/
theorem lm23 {x : TarskiSet.{u}} (hx : x ∈ REALplus) :
    GLUED (DEDEKIND_CUT x) = x :=
  lm22 (GLUED_mem (DEDEKIND_CUT_mem hx)) hx (lm12 (DEDEKIND_CUT_mem hx))

/-- `ARYTM_2:Lm24`. -/
theorem lm24 {B : TarskiSet.{u}} (hB : B ∈ DEDEKIND_CUTS) :
    ∃ r, r ∈ ARYTM_3.RATplus ∧ r ∉ B := by
  obtain ⟨hBIR, hBne⟩ := mem_DEDEKIND_CUTS.mp hB
  apply Classical.byContradiction
  intro hno
  apply hBne
  apply XBOOLE_0.def10.mpr
  refine ⟨(mem_IR.mp hBIR).1, fun r hr => Classical.byContradiction fun hrn => hno ⟨r, hr, hrn⟩⟩

/-- `ARYTM_2:Lm28`. -/
theorem lm28 {e : TarskiSet.{u}} (he : e ∈ REALplus) : e ≠ ARYTM_3.RATplus := by
  intro hEq; subst hEq
  rcases (XBOOLE_0.def3 _ _ _).mp ((XBOOLE_0.def5 _ _ _).mp he).1 with hR | hD
  · exact ORDINAL1.th5 hR (TARSKI.subset_refl _)
  · exact (mem_DEDEKIND_CUTS.mp hD).2 rfl

/-- `ARYTM_2:Lm31`. -/
theorem lm31 {x y z : TarskiSet.{u}}
    (hx : x ∈ REALplus) (hy : y ∈ REALplus) (hz : z ∈ REALplus)
    (h1 : le x y) (h2 : le y z) : le x z :=
  lm20 hx hz (XBOOLE_1.th1 (lm37 hx hy h1) (lm37 hy hz h2))

/-- `ARYTM_2:Lm30`. -/
theorem lm30 {x y : TarskiSet.{u}} (hx : x ∈ REALplus) (hy : y ∈ REALplus)
    (h : lt y x) : ∃ z, z ∈ ARYTM_3.RATplus ∧ lt z x ∧ lt y z := by
  have hnotSub : ¬ DEDEKIND_CUT x ⊆ DEDEKIND_CUT y := fun hsub => h (lm20 hx hy hsub)
  have hex : ∃ r, r ∈ DEDEKIND_CUT x ∧ r ∉ DEDEKIND_CUT y :=
    Classical.byContradiction fun hno =>
      hnotSub (fun r hr => Classical.byContradiction fun hrn => hno ⟨r, hr, hrn⟩)
  obtain ⟨r, hrx, hrny⟩ := hex
  have hxD := DEDEKIND_CUT_mem hx
  have hrR : r ∈ ARYTM_3.RATplus := (mem_IR.mp (mem_DEDEKIND_CUTS.mp hxD).1).1 r hrx
  obtain ⟨z, hzR, hzx, hrz⟩ := lm7 hxD hrR hrx
  refine ⟨z, hzR, ?_, ?_⟩
  · intro hxz
    have hsub := lm37 hx (th1 z hzR) hxz
    rw [(def3 (th1 z hzR)).1 hzR] at hsub
    exact not_lt_self_rat hzR (mem_lowerRay.mp (hsub z hzx)).2
  · intro hzy
    have hsub := lm37 (th1 z hzR) hy hzy
    rw [(def3 (th1 z hzR)).1 hzR] at hsub
    exact hrny (hsub r (mem_lowerRay.mpr ⟨hrR, hrz⟩))

/-- `ARYTM_2:7`. -/
theorem th7 : ORDINAL1.isCLinear (IR : TarskiSet.{u}) := by
  intro x y hx hy
  exact lm13 hx hy

/-- `ARYTM_2:8` (Dedekind completeness of `REAL+`). -/
theorem th8 {X Y : TarskiSet.{u}}
    (hXsub : X ⊆ REALplus) (hYsub : Y ⊆ REALplus)
    (hYne : ∃ y, y ∈ Y)
    (hle : ∀ x y, x ∈ X → y ∈ Y → le x y) :
    ∃ z, z ∈ REALplus ∧ ∀ x y, x ∈ X → y ∈ Y → le x z ∧ le z y := by
  -- Take the union of DEDEKIND_CUT x for x ∈ X!
  let U : TarskiSet.{u} :=
    Classical.choose (XBOOLE_0.sch_separation ARYTM_3.RATplus
      (fun r => ∃ x, x ∈ X ∧ r ∈ DEDEKIND_CUT x))
  have hU : ∀ r, r ∈ U ↔ r ∈ ARYTM_3.RATplus ∧ ∃ x, x ∈ X ∧ r ∈ DEDEKIND_CUT x :=
    Classical.choose_spec (XBOOLE_0.sch_separation ARYTM_3.RATplus
      (fun r => ∃ x, x ∈ X ∧ r ∈ DEDEKIND_CUT x))
  have hUD : U ∈ DEDEKIND_CUTS := by
    rw [mem_DEDEKIND_CUTS, mem_IR]
    refine ⟨⟨fun r hr => (hU r).mp hr |>.1, ?_⟩, ?_⟩
    · intro r hr hrU
      obtain ⟨_, x, hxX, hrx⟩ := (hU r).mp hrU
      have hxD := DEDEKIND_CUT_mem (hXsub x hxX)
      constructor
      · intro s hs hsr
        exact (hU s).mpr ⟨hs, x, hxX, lm16 hxD hr hs hrx hsr⟩
      · obtain ⟨s, hs, hsx, hrs⟩ := lm7 hxD hr hrx
        exact ⟨s, hs, (hU s).mpr ⟨hs, x, hxX, hsx⟩, hrs⟩
    · intro hEq
      obtain ⟨y0, hy0Y⟩ := hYne
      have hy0D := DEDEKIND_CUT_mem (hYsub y0 hy0Y)
      obtain ⟨r, hrR, hrnY0⟩ := lm24 hy0D
      have hrU : r ∈ U := hEq ▸ hrR
      obtain ⟨_, x, hxX, hrx⟩ := (hU r).mp hrU
      exact hrnY0 (lm37 (hXsub x hxX) (hYsub y0 hy0Y) (hle x y0 hxX hy0Y) r hrx)
  let z := GLUED U
  have hz : z ∈ REALplus := GLUED_mem hUD
  refine ⟨z, hz, ?_⟩
  intro x y hxX hyY
  have hxR := hXsub x hxX
  have hyR := hYsub y hyY
  have hzCut : DEDEKIND_CUT z = U := lm12 hUD
  constructor
  · apply lm20 hxR hz
    rw [hzCut]
    intro r hrx
    have hrR := (mem_IR.mp (mem_DEDEKIND_CUTS.mp (DEDEKIND_CUT_mem hxR)).1).1 r hrx
    exact (hU r).mpr ⟨hrR, x, hxX, hrx⟩
  · apply lm20 hz hyR
    rw [hzCut]
    intro r hrU
    obtain ⟨_, x', hx'X, hrx'⟩ := (hU r).mp hrU
    exact lm37 (hXsub x' hx'X) hyR (hle x' y hx'X hyY) r hrx'


/-! ## Addition and multiplication on Dedekind cuts and `REAL+` -/

/-- `ARYTM_2:def 6` (`A + B` on `DEDEKIND_CUTS`). -/
noncomputable def cutAdd (A B : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation ARYTM_3.RATplus
    (fun t => ∃ r s, r ∈ ARYTM_3.RATplus ∧ s ∈ ARYTM_3.RATplus ∧ r ∈ A ∧ s ∈ B ∧ t = r +ʳ s))

theorem mem_cutAdd {A B t : TarskiSet.{u}} :
    t ∈ cutAdd A B ↔
      ∃ r s, r ∈ ARYTM_3.RATplus ∧ s ∈ ARYTM_3.RATplus ∧ r ∈ A ∧ s ∈ B ∧ t = r +ʳ s := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation ARYTM_3.RATplus
    (fun t => ∃ r s, r ∈ ARYTM_3.RATplus ∧ s ∈ ARYTM_3.RATplus ∧ r ∈ A ∧ s ∈ B ∧ t = r +ʳ s)) t
  unfold cutAdd
  rw [hspec]
  constructor
  · exact fun h => h.2
  · rintro ⟨r, s, hr, hs, hrA, hsB, rfl⟩
    exact ⟨ARYTM_3.add_mem_RATplus hr hs, r, s, hr, hs, hrA, hsB, rfl⟩

theorem def6 {A B t : TarskiSet.{u}} :
    t ∈ cutAdd A B ↔
      ∃ r s, r ∈ ARYTM_3.RATplus ∧ s ∈ ARYTM_3.RATplus ∧ r ∈ A ∧ s ∈ B ∧ t = r +ʳ s :=
  mem_cutAdd

theorem cutAdd_mem_DEDEKIND_CUTS {A B : TarskiSet.{u}}
    (hA : A ∈ DEDEKIND_CUTS) (hB : B ∈ DEDEKIND_CUTS) :
    cutAdd A B ∈ DEDEKIND_CUTS := by
  rw [mem_DEDEKIND_CUTS, mem_IR]
  refine ⟨⟨fun t ht => by
    obtain ⟨r, s, hr, hs, _, _, rfl⟩ := mem_cutAdd.mp ht
    exact ARYTM_3.add_mem_RATplus hr hs, ?_⟩, ?_⟩
  · intro t ht htAB
    obtain ⟨r, s, hr, hs, hrA, hsB, rfl⟩ := mem_cutAdd.mp htAB
    constructor
    · intro u hu hur
      obtain ⟨r0, s0, hr0, hs0, huEq, hr0r, hs0s⟩ := ARYTM_3.th87 hu hr hs hur
      exact mem_cutAdd.mpr ⟨r0, s0, hr0, hs0, lm16 hA hr hr0 hrA hr0r, lm16 hB hs hs0 hsB hs0s, huEq⟩
    · obtain ⟨r', hr', hr'A, hrr'⟩ := lm7 hA hr hrA
      refine ⟨r' +ʳ s, ARYTM_3.add_mem_RATplus hr' hs,
        mem_cutAdd.mpr ⟨r', s, hr', hs, hr'A, hsB, rfl⟩, ?_⟩
      rw [ARYTM_3.th68 (ARYTM_3.add_mem_RATplus hr hs) (ARYTM_3.add_mem_RATplus hr' hs)]
      refine ⟨(ARYTM_3.th76 hr' hr hs).mpr ((ARYTM_3.th68 hr hr').mp hrr').1, ?_⟩
      intro hEq
      exact ((ARYTM_3.th68 hr hr').mp hrr').2 (ARYTM_3.th62 hr' hr hs hEq)
  · intro hEq
    obtain ⟨r0, hr0, hr0nA⟩ := lm24 hA
    obtain ⟨s0, hs0, hs0nB⟩ := lm24 hB
    have hmem : r0 +ʳ s0 ∈ cutAdd A B := hEq ▸ ARYTM_3.add_mem_RATplus hr0 hs0
    obtain ⟨r, s, hr, hs, hrA, hsB, hsum⟩ := mem_cutAdd.mp hmem
    rcases ARYTM_3.th81 hr0 hs0 hr hs hsum with h1 | h2
    · exact hr0nA (lm16 hA hr hr0 hrA h1)
    · exact hs0nB (lm16 hB hs hs0 hsB h2)

theorem cutAdd_comm (A B : TarskiSet.{u}) : cutAdd A B = cutAdd B A := by
  apply eq_of_mem; intro t; rw [mem_cutAdd, mem_cutAdd]
  constructor
  · rintro ⟨r, s, hr, hs, hrA, hsB, rfl⟩
    exact ⟨s, r, hs, hr, hsB, hrA, ARYTM_3.add_comm hr hs⟩
  · rintro ⟨r, s, hr, hs, hrB, hsA, rfl⟩
    exact ⟨s, r, hs, hr, hsA, hrB, ARYTM_3.add_comm hr hs⟩

/-- `ARYTM_2:def 7` (`A *' B` on `DEDEKIND_CUTS`). -/
noncomputable def cutMul (A B : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation ARYTM_3.RATplus
    (fun t => ∃ r s, r ∈ ARYTM_3.RATplus ∧ s ∈ ARYTM_3.RATplus ∧ r ∈ A ∧ s ∈ B ∧ t = r *ʳ s))

theorem mem_cutMul {A B t : TarskiSet.{u}} :
    t ∈ cutMul A B ↔
      ∃ r s, r ∈ ARYTM_3.RATplus ∧ s ∈ ARYTM_3.RATplus ∧ r ∈ A ∧ s ∈ B ∧ t = r *ʳ s := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation ARYTM_3.RATplus
    (fun t => ∃ r s, r ∈ ARYTM_3.RATplus ∧ s ∈ ARYTM_3.RATplus ∧ r ∈ A ∧ s ∈ B ∧ t = r *ʳ s)) t
  unfold cutMul
  rw [hspec]
  constructor
  · exact fun h => h.2
  · rintro ⟨r, s, hr, hs, hrA, hsB, rfl⟩
    exact ⟨ARYTM_3.mul_mem_RATplus hr hs, r, s, hr, hs, hrA, hsB, rfl⟩

theorem def7 {A B t : TarskiSet.{u}} :
    t ∈ cutMul A B ↔
      ∃ r s, r ∈ ARYTM_3.RATplus ∧ s ∈ ARYTM_3.RATplus ∧ r ∈ A ∧ s ∈ B ∧ t = r *ʳ s :=
  mem_cutMul

theorem cutMul_mem_DEDEKIND_CUTS {A B : TarskiSet.{u}}
    (hA : A ∈ DEDEKIND_CUTS) (hB : B ∈ DEDEKIND_CUTS) :
    cutMul A B ∈ DEDEKIND_CUTS := by
  rw [mem_DEDEKIND_CUTS, mem_IR]
  refine ⟨⟨fun t ht => by
    obtain ⟨r, s, hr, hs, _, _, rfl⟩ := mem_cutMul.mp ht
    exact ARYTM_3.mul_mem_RATplus hr hs, ?_⟩, ?_⟩
  · intro t ht htAB
    obtain ⟨r, s, hr, hs, hrA, hsB, rfl⟩ := mem_cutMul.mp htAB
    constructor
    · intro u hu hur
      obtain ⟨s0, hs0, huEq, hs0s⟩ := ARYTM_3.th79 hu hr hs hur
      exact mem_cutMul.mpr ⟨r, s0, hr, hs0, hrA, lm16 hB hs hs0 hsB hs0s, huEq⟩
    · obtain ⟨r', hr', hr'A, hrr'⟩ := lm7 hA hr hrA
      obtain ⟨s', hs', hs'B, hss'⟩ := lm7 hB hs hsB
      have hs'0 : s' ≠ ∅ := fun h0 => hss' (h0 ▸ ARYTM_3.th64 hs)
      refine ⟨r' *ʳ s', ARYTM_3.mul_mem_RATplus hr' hs',
        mem_cutMul.mpr ⟨r', s', hr', hs', hr'A, hs'B, rfl⟩, ?_⟩
      have h1 : r *ʳ s ≤ʳ r *ʳ s' := by
        rw [ARYTM_3.mul_comm hr hs, ARYTM_3.mul_comm hr hs']
        exact ARYTM_3.th82 hs' hs hr ((ARYTM_3.th68 hs hs').mp hss').1
      have h2 : r *ʳ s' <ʳ r' *ʳ s' := by
        rw [ARYTM_3.th68 (ARYTM_3.mul_mem_RATplus hr hs') (ARYTM_3.mul_mem_RATplus hr' hs')]
        refine ⟨ARYTM_3.th82 hr' hr hs' ((ARYTM_3.th68 hr hr').mp hrr').1, ?_⟩
        intro hEq
        rw [ARYTM_3.mul_comm hr hs', ARYTM_3.mul_comm hr' hs'] at hEq
        exact ((ARYTM_3.th68 hr hr').mp hrr').2 (ARYTM_3.th56 hs' hr hr' hs'0 hEq)
      exact ARYTM_3.th69 (ARYTM_3.mul_mem_RATplus hr hs) (ARYTM_3.mul_mem_RATplus hr hs')
        (ARYTM_3.mul_mem_RATplus hr' hs') (Or.inr ⟨h1, h2⟩)
  · intro hEq
    obtain ⟨r0, hr0, hr0nA⟩ := lm24 hA
    obtain ⟨s0, hs0, hs0nB⟩ := lm24 hB
    have hmem : r0 *ʳ s0 ∈ cutMul A B := hEq ▸ ARYTM_3.mul_mem_RATplus hr0 hs0
    obtain ⟨r, s, hr, hs, hrA, hsB, hprod⟩ := mem_cutMul.mp hmem
    rcases ARYTM_3.th83 hr0 hs0 hr hs hprod with h1 | h2
    · exact hr0nA (lm16 hA hr hr0 hrA h1)
    · exact hs0nB (lm16 hB hs hs0 hsB h2)

theorem cutMul_comm (A B : TarskiSet.{u}) : cutMul A B = cutMul B A := by
  apply eq_of_mem; intro t; rw [mem_cutMul, mem_cutMul]
  constructor
  · rintro ⟨r, s, hr, hs, hrA, hsB, rfl⟩
    exact ⟨s, r, hs, hr, hsB, hrA, ARYTM_3.mul_comm hr hs⟩
  · rintro ⟨r, s, hr, hs, hrB, hsA, rfl⟩
    exact ⟨s, r, hs, hr, hsA, hrB, ARYTM_3.mul_comm hr hs⟩

/-- `ARYTM_2:def 8` (`x + y` on `REAL+`). -/
noncomputable def add (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  if y = ∅ then x
  else if x = ∅ then y
  else GLUED (cutAdd (DEDEKIND_CUT x) (DEDEKIND_CUT y))

theorem def8 (x y : TarskiSet.{u}) :
    add x y =
      if y = ∅ then x
      else if x = ∅ then y
      else GLUED (cutAdd (DEDEKIND_CUT x) (DEDEKIND_CUT y)) := rfl

theorem add_mem_REALplus {x y : TarskiSet.{u}} (hx : x ∈ REALplus) (hy : y ∈ REALplus) :
    add x y ∈ REALplus := by
  unfold add
  by_cases hy0 : y = ∅
  · rw [ite_eq_left hy0]; exact hx
  · rw [ite_eq_right hy0]
    by_cases hx0 : x = ∅
    · rw [ite_eq_left hx0]; exact hy
    · rw [ite_eq_right hx0]
      exact GLUED_mem (cutAdd_mem_DEDEKIND_CUTS (DEDEKIND_CUT_mem hx) (DEDEKIND_CUT_mem hy))

theorem add_comm (x y : TarskiSet.{u}) : add x y = add y x := by
  unfold add
  by_cases hy0 : y = ∅ <;> by_cases hx0 : x = ∅
  · subst hx0; subst hy0; rw [ite_eq_left rfl]
  · rw [ite_eq_left hy0, ite_eq_right hx0, ite_eq_left hy0]
  · rw [ite_eq_right hy0, ite_eq_left hx0, ite_eq_left hx0]
  · rw [ite_eq_right hy0, ite_eq_right hx0, ite_eq_right hx0, ite_eq_right hy0, cutAdd_comm]

/-- `ARYTM_2:def 9` (`x *' y` on `REAL+`). -/
noncomputable def mul (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  GLUED (cutMul (DEDEKIND_CUT x) (DEDEKIND_CUT y))

theorem def9 (x y : TarskiSet.{u}) :
    mul x y = GLUED (cutMul (DEDEKIND_CUT x) (DEDEKIND_CUT y)) := rfl

theorem mul_mem_REALplus {x y : TarskiSet.{u}} (hx : x ∈ REALplus) (hy : y ∈ REALplus) :
    mul x y ∈ REALplus :=
  GLUED_mem (cutMul_mem_DEDEKIND_CUTS (DEDEKIND_CUT_mem hx) (DEDEKIND_CUT_mem hy))

theorem mul_comm (x y : TarskiSet.{u}) : mul x y = mul y x := by
  unfold mul; rw [cutMul_comm]

/-- `ARYTM_2:4` (`Th4`). -/
theorem th4 {x y : TarskiSet.{u}} (hx : x ∈ REALplus) (_hy : y ∈ REALplus) (hx0 : x = ∅) :
    mul x y = ∅ := by
  unfold mul
  have hcut0 : DEDEKIND_CUT x = ∅ := (lm10 hx).mpr hx0
  have hcm0 : cutMul (DEDEKIND_CUT x) (DEDEKIND_CUT y) = ∅ := by
    apply XBOOLE_0.empty_eq
    rintro ⟨t, ht⟩
    obtain ⟨r, _, _, _, hrA, _, _⟩ := mem_cutMul.mp ht
    rw [hcut0] at hrA
    exact (XBOOLE_0.empty_iff r).mp hrA
  rw [hcm0]
  exact (lm11 lm8).mpr rfl

/-- `ARYTM_2:Lm27`. -/
theorem lm27 {A B : TarskiSet.{u}} (hA : A ∈ DEDEKIND_CUTS) (hB : B ∈ DEDEKIND_CUTS)
    (h : cutAdd A B = ∅) : A = ∅ ∨ B = ∅ := by
  by_cases hA0 : A = ∅
  · exact Or.inl hA0
  · right
    apply Classical.byContradiction
    intro hB0
    have h0A : (∅ : TarskiSet.{u}) ∈ A := lm17 hA hA0
    have h0B : (∅ : TarskiSet.{u}) ∈ B := lm17 hB hB0
    have hmem : (∅ : TarskiSet.{u}) ∈ cutAdd A B :=
      mem_cutAdd.mpr ⟨∅, ∅, ARYTM_3.empty_mem_RATplus, ARYTM_3.empty_mem_RATplus,
        h0A, h0B, (ARYTM_3.th50 ARYTM_3.empty_mem_RATplus).symm⟩
    rw [h] at hmem
    exact (XBOOLE_0.empty_iff _).mp hmem

/-- `ARYTM_2:5` (`Th5`). -/
theorem th5 {x y : TarskiSet.{u}} (hx : x ∈ REALplus) (hy : y ∈ REALplus)
    (h : add x y = ∅) : x = ∅ := by
  unfold add at h
  by_cases hy0 : y = ∅
  · rw [ite_eq_left hy0] at h; exact h
  · rw [ite_eq_right hy0] at h
    by_cases hx0 : x = ∅
    · exact hx0
    · rw [ite_eq_right hx0] at h
      have hAB0 : cutAdd (DEDEKIND_CUT x) (DEDEKIND_CUT y) = ∅ :=
        (lm11 (cutAdd_mem_DEDEKIND_CUTS (DEDEKIND_CUT_mem hx) (DEDEKIND_CUT_mem hy))).mp h
      rcases lm27 (DEDEKIND_CUT_mem hx) (DEDEKIND_CUT_mem hy) hAB0 with h1 | h2
      · exact (lm10 hx).mp h1
      · exact (hy0 ((lm10 hy).mp h2)).elim

/-- `ARYTM_2:Lm25`. -/
theorem lm25 {A B C : TarskiSet.{u}} :
    cutAdd A (cutAdd B C) ⊆ cutAdd (cutAdd A B) C := by
  intro t ht
  obtain ⟨r, u, hr, hu, hrA, huBC, rfl⟩ := mem_cutAdd.mp ht
  obtain ⟨s, v, hs, hv, hsB, hvC, rfl⟩ := mem_cutAdd.mp huBC
  refine mem_cutAdd.mpr ⟨r +ʳ s, v, ARYTM_3.add_mem_RATplus hr hs, hv,
    mem_cutAdd.mpr ⟨r, s, hr, hs, hrA, hsB, rfl⟩, hvC, (ARYTM_3.th51 hr hs hv).symm⟩

/-- `ARYTM_2:Lm26`. -/
theorem lm26 (A B C : TarskiSet.{u}) :
    cutAdd A (cutAdd B C) = cutAdd (cutAdd A B) C := by
  apply XBOOLE_0.def10.mpr
  refine ⟨lm25, ?_⟩
  have h : cutAdd C (cutAdd B A) ⊆ cutAdd (cutAdd C B) A := lm25
  rw [cutAdd_comm C (cutAdd B A), cutAdd_comm B A, cutAdd_comm (cutAdd C B) A, cutAdd_comm C B] at h
  exact h

/-- `ARYTM_2:6` (`Th6`). -/
theorem th6 {x y z : TarskiSet.{u}}
    (hx : x ∈ REALplus) (hy : y ∈ REALplus) (hz : z ∈ REALplus) :
    add x (add y z) = add (add x y) z := by
  by_cases hx0 : x = ∅
  · subst hx0
    have h1 : add ∅ (add y z) = add y z := by
      rw [add_comm]; unfold add; rw [ite_eq_left rfl]
    have h2 : add ∅ y = y := by
      rw [add_comm]; unfold add; rw [ite_eq_left rfl]
    rw [h1, h2]
  · by_cases hy0 : y = ∅
    · subst hy0
      have h1 : add ∅ z = z := by rw [add_comm]; unfold add; rw [ite_eq_left rfl]
      have h2 : add x ∅ = x := by unfold add; rw [ite_eq_left rfl]
      rw [h1, h2]
    · by_cases hz0 : z = ∅
      · subst hz0
        have h1 : add y ∅ = y := by unfold add; rw [ite_eq_left rfl]
        have h2 : add (add x y) ∅ = add x y := by unfold add; rw [ite_eq_left rfl]
        rw [h1, h2]
      · have hyz0 : add y z ≠ ∅ := fun h => hy0 (th5 hy hz h)
        have hxy0 : add x y ≠ ∅ := fun h => hx0 (th5 hx hy h)
        have hL : add x (add y z) = GLUED (cutAdd (DEDEKIND_CUT x) (cutAdd (DEDEKIND_CUT y) (DEDEKIND_CUT z))) := by
          rw [def8 x (add y z), ite_eq_right hyz0, ite_eq_right hx0]
          have hyzEq : add y z = GLUED (cutAdd (DEDEKIND_CUT y) (DEDEKIND_CUT z)) := by
            rw [def8 y z, ite_eq_right hz0, ite_eq_right hy0]
          rw [hyzEq, lm12 (cutAdd_mem_DEDEKIND_CUTS (DEDEKIND_CUT_mem hy) (DEDEKIND_CUT_mem hz))]
        have hR : add (add x y) z = GLUED (cutAdd (cutAdd (DEDEKIND_CUT x) (DEDEKIND_CUT y)) (DEDEKIND_CUT z)) := by
          rw [def8 (add x y) z, ite_eq_right hz0, ite_eq_right hxy0]
          have hxyEq : add x y = GLUED (cutAdd (DEDEKIND_CUT x) (DEDEKIND_CUT y)) := by
            rw [def8 x y, ite_eq_right hy0, ite_eq_right hx0]
          rw [hxyEq, lm12 (cutAdd_mem_DEDEKIND_CUTS (DEDEKIND_CUT_mem hx) (DEDEKIND_CUT_mem hy))]
        rw [hL, hR, lm26]

/-- `ARYTM_2:Lm32`. -/
theorem lm32 : (ARYTM_3.one : TarskiSet.{u}) = FUNCT_3.one := ARYTM_3.def1

/-- `ARYTM_2:Lm33`. -/
theorem lm33 : (∅ : TarskiSet.{u}) = ∅ := rfl

/-- `ARYTM_2:Lm34`. -/
theorem lm34 {A B : TarskiSet.{u}}
    (hA : A ∈ DEDEKIND_CUTS) (hB : B ∈ DEDEKIND_CUTS)
    (hAB : cutAdd A B = A) (hA0 : A ≠ ∅) : B = ∅ := by
  apply Classical.byContradiction
  intro hB0
  obtain ⟨t, htR, htB, ht0⟩ := lm15 hB hB0
  obtain ⟨r0, hr0R, hr0nA⟩ := lm24 hA
  -- By Archimedean property ARYTM_3.th95 + ARYTM_3.sch_DisNat, find n ∈ omega with n*t ∈ A and (n+1)*t ∉ A
  obtain ⟨n2, hn2R, hn2w, hr0le⟩ := ARYTM_3.th95 hr0R htR ht0
  let P : TarskiSet.{u} → Prop := fun s => s *ʳ t ∈ A
  have hP0 : P ∅ := by
    change (∅ : TarskiSet.{u}) *ʳ t ∈ A
    rw [ARYTM_3.mul_comm ARYTM_3.empty_mem_RATplus htR, ARYTM_3.th48 htR]
    exact lm17 hA hA0
  have hnotPn2 : ¬ P n2 := by
    intro hmem
    exact hr0nA (lm16 hA (ARYTM_3.mul_mem_RATplus hn2R htR) hr0R hmem hr0le)
  obtain ⟨s, hsR, _, hPs, hnotPs1⟩ :=
    ARYTM_3.sch_DisNat P ARYTM_3.empty_mem_RATplus ARYTM_3.one_mem_RATplus hn2R
      rfl rfl hn2w hP0 hnotPn2
  have hmem : (s +ʳ ARYTM_3.one) *ʳ t ∈ cutAdd A B := by
    rw [ARYTM_3.mul_comm (ARYTM_3.add_mem_RATplus hsR ARYTM_3.one_mem_RATplus) htR,
        ARYTM_3.th57 htR hsR ARYTM_3.one_mem_RATplus,
        ARYTM_3.mul_comm htR hsR, ARYTM_3.th53 htR]
    exact mem_cutAdd.mpr ⟨s *ʳ t, t, ARYTM_3.mul_mem_RATplus hsR htR, htR, hPs, htB, rfl⟩
  rw [hAB] at hmem
  exact hnotPs1 hmem

/-- `ARYTM_2:Lm35`. -/
theorem lm35 {x y : TarskiSet.{u}} (hx : x ∈ REALplus) (hy : y ∈ REALplus)
    (h : add x y = x) : y = ∅ := by
  by_cases hy0 : y = ∅
  · exact hy0
  · by_cases hx0 : x = ∅
    · subst hx0
      have h1 : add ∅ y = y := by rw [add_comm]; unfold add; rw [ite_eq_left rfl]
      rw [h1] at h; exact h
    · unfold add at h
      rw [ite_eq_right hy0, ite_eq_right hx0] at h
      have hcut : cutAdd (DEDEKIND_CUT x) (DEDEKIND_CUT y) = DEDEKIND_CUT x := by
        rw [← lm12 (cutAdd_mem_DEDEKIND_CUTS (DEDEKIND_CUT_mem hx) (DEDEKIND_CUT_mem hy)), h]
      have hB0 : DEDEKIND_CUT y = ∅ :=
        lm34 (DEDEKIND_CUT_mem hx) (DEDEKIND_CUT_mem hy) hcut (fun h0 => hx0 ((lm10 hx).mp h0))
      exact (lm10 hy).mp hB0

/-- `ARYTM_2:Lm36`. -/
theorem lm36 {A B : TarskiSet.{u}}
    (hA : A ∈ DEDEKIND_CUTS) (hB : B ∈ DEDEKIND_CUTS)
    (hA0 : A ≠ ∅) (hAB : A ⊆ B) (hAneB : A ≠ B) :
    ∃ C, C ∈ DEDEKIND_CUTS ∧ cutAdd A C = B := by
  -- C = {t ∈ RAT+ | ∃ r s ∈ RAT+, r ∉ A ∧ s ∈ B ∧ r + t = s}
  let C : TarskiSet.{u} :=
    Classical.choose (XBOOLE_0.sch_separation ARYTM_3.RATplus
      (fun t => ∃ r s, r ∈ ARYTM_3.RATplus ∧ s ∈ ARYTM_3.RATplus ∧ r ∉ A ∧ s ∈ B ∧ r +ʳ t = s))
  have hC : ∀ t, t ∈ C ↔
      t ∈ ARYTM_3.RATplus ∧
      ∃ r s, r ∈ ARYTM_3.RATplus ∧ s ∈ ARYTM_3.RATplus ∧ r ∉ A ∧ s ∈ B ∧ r +ʳ t = s :=
    Classical.choose_spec (XBOOLE_0.sch_separation ARYTM_3.RATplus
      (fun t => ∃ r s, r ∈ ARYTM_3.RATplus ∧ s ∈ ARYTM_3.RATplus ∧ r ∉ A ∧ s ∈ B ∧ r +ʳ t = s))
  have hCD : C ∈ DEDEKIND_CUTS := by
    rw [mem_DEDEKIND_CUTS, mem_IR]
    refine ⟨⟨fun t ht => (hC t).mp ht |>.1, ?_⟩, ?_⟩
    · intro t ht htC
      obtain ⟨_, r, s, hr, hs, hrnA, hsB, hEq⟩ := (hC t).mp htC
      constructor
      · intro u hu hut
        have hle : r +ʳ u ≤ʳ s := by
          rw [← hEq, ARYTM_3.add_comm hr hu, ARYTM_3.add_comm hr ht]
          exact (ARYTM_3.th76 ht hu hr).mpr hut
        exact (hC u).mpr ⟨hu, r, r +ʳ u, hr, ARYTM_3.add_mem_RATplus hr hu, hrnA,
          lm16 hB hs (ARYTM_3.add_mem_RATplus hr hu) hsB hle, rfl⟩
      · obtain ⟨s', hs', hs'B, hss'⟩ := lm7 hB hs hsB
        obtain ⟨d, hd, hs'Eq⟩ := ((ARYTM_3.th68 hs hs').mp hss').1
        have hd0 : d ≠ ∅ := fun h0 => ((ARYTM_3.th68 hs hs').mp hss').2 (by rw [hs'Eq, h0, ARYTM_3.th50 hs])
        refine ⟨t +ʳ d, ARYTM_3.add_mem_RATplus ht hd,
          (hC _).mpr ⟨ARYTM_3.add_mem_RATplus ht hd, r, s', hr, hs', hrnA, hs'B,
            by rw [← ARYTM_3.th51 hr ht hd, hEq, hs'Eq]⟩, ?_⟩
        rw [ARYTM_3.th68 ht (ARYTM_3.add_mem_RATplus ht hd)]
        refine ⟨ARYTM_3.th77 ht hd, ?_⟩
        intro hEq'
        exact hd0 ((ARYTM_3.th84 hd ht).mpr (by rw [ARYTM_3.add_comm hd ht, ← hEq']))
    · intro hEq
      obtain ⟨s0, hs0, hs0nB⟩ := lm24 hB
      have hs0C : s0 ∈ C := hEq ▸ hs0
      obtain ⟨_, r, s, hr, hs, _, hsB, hsum⟩ := (hC s0).mp hs0C
      have hs0le : s0 ≤ʳ s := ⟨r, hr, by rw [ARYTM_3.add_comm hs0 hr, hsum]⟩
      exact hs0nB (lm16 hB hs hs0 hsB hs0le)
  refine ⟨C, hCD, ?_⟩
  apply eq_of_mem
  intro x
  constructor
  · intro hx
    obtain ⟨a, t, ha, ht, haA, htC, rfl⟩ := mem_cutAdd.mp hx
    obtain ⟨_, r, s, hr, hs, hrnA, hsB, hEq⟩ := (hC t).mp htC
    have har : a ≤ʳ r := by
      rcases ARYTM_3.le_connected ha hr with h1 | h2
      · exact h1
      · exact (hrnA (lm16 hA ha hr haA h2)).elim
    have hle : a +ʳ t ≤ʳ s := by
      rw [← hEq]
      exact (ARYTM_3.th76 hr ha ht).mpr har
    exact lm16 hB hs (ARYTM_3.add_mem_RATplus ha ht) hsB hle
  · intro hxB
    have hxR : x ∈ ARYTM_3.RATplus := (mem_IR.mp (mem_DEDEKIND_CUTS.mp hB).1).1 x hxB
    -- Find s1 ∈ B  A (exists since A ⊆ B and A ≠ B)
    have hexBA : ∃ s1, s1 ∈ B ∧ s1 ∉ A := by
      apply Classical.byContradiction
      intro hno
      apply hAneB
      exact XBOOLE_0.def10.mpr ⟨hAB, fun s hs => Classical.byContradiction fun hsn => hno ⟨s, hs, hsn⟩⟩
    obtain ⟨s1, hs1B, hs1nA⟩ := hexBA
    have hs1R : s1 ∈ ARYTM_3.RATplus := (mem_IR.mp (mem_DEDEKIND_CUTS.mp hB).1).1 s1 hs1B
    by_cases hxA : x ∈ A
    · have h0C : (∅ : TarskiSet.{u}) ∈ C :=
        (hC ∅).mpr ⟨ARYTM_3.empty_mem_RATplus, s1, s1, hs1R, hs1R, hs1nA, hs1B, ARYTM_3.th50 hs1R⟩
      exact mem_cutAdd.mpr ⟨x, ∅, hxR, ARYTM_3.empty_mem_RATplus, hxA, h0C, (ARYTM_3.th50 hxR).symm⟩
    · -- x ∈ B  A! Pick x' ∈ B with x < x', let d = x' - x > 0.
      -- By Archimedean + DisNat, find n with n*d ∈ A and (n+1)*d ∉ A.
      -- Then a = n*d ∈ A, r = (n+1)*d ∉ A, and since a < x (as a ∈ A, x ∉ A), let t = x - a;
      -- then r + t = (n+1)*d + (x - n*d) = x + d = x' ∈ B, so t ∈ C and a + t = x!
      obtain ⟨x', hx'R, hx'B, hxx'⟩ := lm7 hB hxR hxB
      obtain ⟨d, hdR, hx'Eq⟩ := ((ARYTM_3.th68 hxR hx'R).mp hxx').1
      have hd0 : d ≠ ∅ := fun h0 => ((ARYTM_3.th68 hxR hx'R).mp hxx').2 (by rw [hx'Eq, h0, ARYTM_3.th50 hxR])
      obtain ⟨n2, hn2R, hn2w, hxle⟩ := ARYTM_3.th95 hxR hdR hd0
      let P : TarskiSet.{u} → Prop := fun s => s *ʳ d ∈ A
      have hP0 : P ∅ := by
        change (∅ : TarskiSet.{u}) *ʳ d ∈ A
        rw [ARYTM_3.mul_comm ARYTM_3.empty_mem_RATplus hdR, ARYTM_3.th48 hdR]
        exact lm17 hA hA0
      have hnotPn2 : ¬ P n2 := fun hm => hxA (lm16 hA (ARYTM_3.mul_mem_RATplus hn2R hdR) hxR hm hxle)
      obtain ⟨n, hnR, _, hPn, hnotPn1⟩ :=
        ARYTM_3.sch_DisNat P ARYTM_3.empty_mem_RATplus ARYTM_3.one_mem_RATplus hn2R
          rfl rfl hn2w hP0 hnotPn2
      let a := n *ʳ d
      have haR : a ∈ ARYTM_3.RATplus := ARYTM_3.mul_mem_RATplus hnR hdR
      have haA : a ∈ A := hPn
      have hax : a ≤ʳ x := by
        rcases ARYTM_3.le_connected haR hxR with h1 | h2
        · exact h1
        · exact (hxA (lm16 hA haR hxR haA h2)).elim
      obtain ⟨t, htR, hxEq⟩ := hax
      let r := a +ʳ d
      have hrR : r ∈ ARYTM_3.RATplus := ARYTM_3.add_mem_RATplus haR hdR
      have hrEq : r = (n +ʳ ARYTM_3.one) *ʳ d := by
        rw [ARYTM_3.mul_comm (ARYTM_3.add_mem_RATplus hnR ARYTM_3.one_mem_RATplus) hdR,
            ARYTM_3.th57 hdR hnR ARYTM_3.one_mem_RATplus,
            ARYTM_3.mul_comm hdR hnR, ARYTM_3.th53 hdR]
      have hrnA : r ∉ A := hrEq ▸ hnotPn1
      have hrtEq : r +ʳ t = x' := by
        calc (a +ʳ d) +ʳ t = a +ʳ (d +ʳ t) := ARYTM_3.th51 haR hdR htR
          _ = a +ʳ (t +ʳ d) := by rw [ARYTM_3.add_comm hdR htR]
          _ = (a +ʳ t) +ʳ d := (ARYTM_3.th51 haR htR hdR).symm
          _ = x +ʳ d := by rw [← hxEq]
          _ = x' := hx'Eq.symm
      have htC : t ∈ C := (hC t).mpr ⟨htR, r, x', hrR, hx'R, hrnA, hx'B, hrtEq⟩
      exact mem_cutAdd.mpr ⟨a, t, haR, htR, haA, htC, hxEq⟩

/-- `ARYTM_2:9` (`Th9`). -/
theorem th9 {x y : TarskiSet.{u}} (hx : x ∈ REALplus) (hy : y ∈ REALplus)
    (h : le x y) : ∃ z, z ∈ REALplus ∧ add x z = y := by
  by_cases hx0 : x = ∅
  · subst hx0
    exact ⟨y, hy, by rw [add_comm]; unfold add; rw [ite_eq_left rfl]⟩
  · by_cases hxy : x = y
    · subst hxy
      exact ⟨∅, th1 ∅ ARYTM_3.empty_mem_RATplus, by unfold add; rw [ite_eq_left rfl]⟩
    · have hA0 : DEDEKIND_CUT x ≠ ∅ := fun h0 => hx0 ((lm10 hx).mp h0)
      have hsub : DEDEKIND_CUT x ⊆ DEDEKIND_CUT y := lm37 hx hy h
      have hne : DEDEKIND_CUT x ≠ DEDEKIND_CUT y := fun hEq => hxy (lm22 hx hy hEq)
      obtain ⟨C, hCD, hAC⟩ := lm36 (DEDEKIND_CUT_mem hx) (DEDEKIND_CUT_mem hy) hA0 hsub hne
      let z := GLUED C
      have hz : z ∈ REALplus := GLUED_mem hCD
      have hz0 : z ≠ ∅ := by
        intro h0
        have hC0 : C = ∅ := (lm11 hCD).mp h0
        have hy0 : DEDEKIND_CUT y = ∅ := by
          rw [← hAC, hC0]
          apply XBOOLE_0.empty_eq
          rintro ⟨t, ht⟩
          obtain ⟨_, s, _, _, _, hsC, _⟩ := mem_cutAdd.mp ht
          exact (XBOOLE_0.empty_iff s).mp hsC
        have hyEq0 : y = ∅ := (lm10 hy).mp hy0
        subst hyEq0
        exact hx0 (lm21 hx (th1 ∅ ARYTM_3.empty_mem_RATplus) h
          (lm20 (th1 ∅ ARYTM_3.empty_mem_RATplus) hx (by rw [(lm10 (th1 ∅ ARYTM_3.empty_mem_RATplus)).mpr rfl]; exact XBOOLE_1.th2)))
      refine ⟨z, hz, ?_⟩
      unfold add
      rw [ite_eq_right hz0, ite_eq_right hx0, lm12 hCD, hAC, lm23 hy]

/-- `ARYTM_2:10` (`Th10`). -/
theorem th10 {x y : TarskiSet.{u}} (hx : x ∈ REALplus) (hy : y ∈ REALplus) :
    ∃ z, z ∈ REALplus ∧ (add x z = y ∨ add y z = x) := by
  rcases le_connected hx hy with h | h
  · obtain ⟨z, hz, hEq⟩ := th9 hx hy h; exact ⟨z, hz, Or.inl hEq⟩
  · obtain ⟨z, hz, hEq⟩ := th9 hy hx h; exact ⟨z, hz, Or.inr hEq⟩

/-- `ARYTM_2:11` (`Th11`). -/
theorem th11 {x y z : TarskiSet.{u}}
    (hx : x ∈ REALplus) (hy : y ∈ REALplus) (hz : z ∈ REALplus)
    (h : add x y = add x z) : y = z := by
  rcases th10 hy hz with ⟨u, hu, hEq | hEq⟩
  · have h1 : add (add x y) u = add x y := by rw [← th6 hx hy hu, hEq, ← h]
    have hu0 : u = ∅ := lm35 (add_mem_REALplus hx hy) hu h1
    rw [← hEq, hu0]; unfold add; rw [ite_eq_left rfl]
  · have h1 : add (add x z) u = add x z := by rw [← th6 hx hz hu, hEq, h]
    have hu0 : u = ∅ := lm35 (add_mem_REALplus hx hz) hu h1
    rw [← hEq, hu0]; unfold add; rw [ite_eq_left rfl]

/-- `ARYTM_2:Lm38`. -/
theorem lm38 {A B C : TarskiSet.{u}} :
    cutMul A (cutMul B C) ⊆ cutMul (cutMul A B) C := by
  intro t ht
  obtain ⟨r, u, hr, hu, hrA, huBC, rfl⟩ := mem_cutMul.mp ht
  obtain ⟨s, v, hs, hv, hsB, hvC, rfl⟩ := mem_cutMul.mp huBC
  exact mem_cutMul.mpr ⟨r *ʳ s, v, ARYTM_3.mul_mem_RATplus hr hs, hv,
    mem_cutMul.mpr ⟨r, s, hr, hs, hrA, hsB, rfl⟩, hvC, (ARYTM_3.th52 hr hs hv).symm⟩

/-- `ARYTM_2:Lm39`. -/
theorem lm39 (A B C : TarskiSet.{u}) :
    cutMul A (cutMul B C) = cutMul (cutMul A B) C := by
  apply XBOOLE_0.def10.mpr
  refine ⟨lm38, ?_⟩
  have h : cutMul C (cutMul B A) ⊆ cutMul (cutMul C B) A := lm38
  rw [cutMul_comm C (cutMul B A), cutMul_comm B A, cutMul_comm (cutMul C B) A, cutMul_comm C B] at h
  exact h

/-- `ARYTM_2:12`. -/
theorem th12 {x y z : TarskiSet.{u}}
    (hx : x ∈ REALplus) (hy : y ∈ REALplus) (hz : z ∈ REALplus) :
    mul x (mul y z) = mul (mul x y) z := by
  unfold mul
  rw [lm12 (cutMul_mem_DEDEKIND_CUTS (DEDEKIND_CUT_mem hy) (DEDEKIND_CUT_mem hz)),
      lm12 (cutMul_mem_DEDEKIND_CUTS (DEDEKIND_CUT_mem hx) (DEDEKIND_CUT_mem hy)),
      lm39]

/-- `ARYTM_2:Lm40`. -/
theorem lm40 {x y : TarskiSet.{u}} (hx : x ∈ REALplus) (hy : y ∈ REALplus)
    (h : mul x y = ∅) : x = ∅ ∨ y = ∅ := by
  by_cases hx0 : x = ∅
  · exact Or.inl hx0
  · right
    apply Classical.byContradiction
    intro hy0
    have hA0 : DEDEKIND_CUT x ≠ ∅ := fun h0 => hx0 ((lm10 hx).mp h0)
    have hB0 : DEDEKIND_CUT y ≠ ∅ := fun h0 => hy0 ((lm10 hy).mp h0)
    have h0A := lm17 (DEDEKIND_CUT_mem hx) hA0
    have h0B := lm17 (DEDEKIND_CUT_mem hy) hB0
    have hcm0 : cutMul (DEDEKIND_CUT x) (DEDEKIND_CUT y) = ∅ :=
      (lm11 (cutMul_mem_DEDEKIND_CUTS (DEDEKIND_CUT_mem hx) (DEDEKIND_CUT_mem hy))).mp h
    have hmem : (∅ : TarskiSet.{u}) ∈ cutMul (DEDEKIND_CUT x) (DEDEKIND_CUT y) :=
      mem_cutMul.mpr ⟨∅, ∅, ARYTM_3.empty_mem_RATplus, ARYTM_3.empty_mem_RATplus,
        h0A, h0B, (ARYTM_3.th48 ARYTM_3.empty_mem_RATplus).symm⟩
    rw [hcm0] at hmem
    exact (XBOOLE_0.empty_iff _).mp hmem

/-- `ARYTM_2:Lm41`. -/
theorem lm41 {A B C : TarskiSet.{u}}
    (hA : A ∈ DEDEKIND_CUTS) (hB : B ∈ DEDEKIND_CUTS) (hC : C ∈ DEDEKIND_CUTS) :
    cutMul A (cutAdd B C) = cutAdd (cutMul A B) (cutMul A C) := by
  apply eq_of_mem
  intro t
  constructor
  · intro ht
    obtain ⟨r, u, hr, hu, hrA, huBC, rfl⟩ := mem_cutMul.mp ht
    obtain ⟨s, v, hs, hv, hsB, hvC, rfl⟩ := mem_cutAdd.mp huBC
    exact mem_cutAdd.mpr ⟨r *ʳ s, r *ʳ v,
      ARYTM_3.mul_mem_RATplus hr hs, ARYTM_3.mul_mem_RATplus hr hv,
      mem_cutMul.mpr ⟨r, s, hr, hs, hrA, hsB, rfl⟩,
      mem_cutMul.mpr ⟨r, v, hr, hv, hrA, hvC, rfl⟩,
      ARYTM_3.th57 hr hs hv⟩
  · intro ht
    obtain ⟨u, v, hu, hv, huAB, hvAC, rfl⟩ := mem_cutAdd.mp ht
    obtain ⟨r1, s, hr1, hs, hr1A, hsB, rfl⟩ := mem_cutMul.mp huAB
    obtain ⟨r2, w, hr2, hw, hr2A, hwC, rfl⟩ := mem_cutMul.mp hvAC
    rcases ARYTM_3.le_connected hr1 hr2 with h12 | h21
    · have hle : r1 *ʳ s +ʳ r2 *ʳ w ≤ʳ r2 *ʳ (s +ʳ w) := by
        rw [ARYTM_3.th57 hr2 hs hw]
        have h1 : r1 *ʳ s ≤ʳ r2 *ʳ s := ARYTM_3.th82 hr2 hr1 hs h12
        exact (ARYTM_3.th76 (ARYTM_3.mul_mem_RATplus hr2 hs) (ARYTM_3.mul_mem_RATplus hr1 hs)
          (ARYTM_3.mul_mem_RATplus hr2 hw)).mpr h1
      have hmem : r2 *ʳ (s +ʳ w) ∈ cutMul A (cutAdd B C) :=
        mem_cutMul.mpr ⟨r2, s +ʳ w, hr2, ARYTM_3.add_mem_RATplus hs hw, hr2A,
          mem_cutAdd.mpr ⟨s, w, hs, hw, hsB, hwC, rfl⟩, rfl⟩
      exact lm16 (cutMul_mem_DEDEKIND_CUTS hA (cutAdd_mem_DEDEKIND_CUTS hB hC))
        (ARYTM_3.mul_mem_RATplus hr2 (ARYTM_3.add_mem_RATplus hs hw))
        (ARYTM_3.add_mem_RATplus (ARYTM_3.mul_mem_RATplus hr1 hs) (ARYTM_3.mul_mem_RATplus hr2 hw))
        hmem hle
    · have hle : r1 *ʳ s +ʳ r2 *ʳ w ≤ʳ r1 *ʳ (s +ʳ w) := by
        rw [ARYTM_3.th57 hr1 hs hw,
            ARYTM_3.add_comm (ARYTM_3.mul_mem_RATplus hr1 hs) (ARYTM_3.mul_mem_RATplus hr2 hw),
            ARYTM_3.add_comm (ARYTM_3.mul_mem_RATplus hr1 hs) (ARYTM_3.mul_mem_RATplus hr1 hw)]
        have h2 : r2 *ʳ w ≤ʳ r1 *ʳ w := ARYTM_3.th82 hr1 hr2 hw h21
        exact (ARYTM_3.th76 (ARYTM_3.mul_mem_RATplus hr1 hw) (ARYTM_3.mul_mem_RATplus hr2 hw)
          (ARYTM_3.mul_mem_RATplus hr1 hs)).mpr h2
      have hmem : r1 *ʳ (s +ʳ w) ∈ cutMul A (cutAdd B C) :=
        mem_cutMul.mpr ⟨r1, s +ʳ w, hr1, ARYTM_3.add_mem_RATplus hs hw, hr1A,
          mem_cutAdd.mpr ⟨s, w, hs, hw, hsB, hwC, rfl⟩, rfl⟩
      exact lm16 (cutMul_mem_DEDEKIND_CUTS hA (cutAdd_mem_DEDEKIND_CUTS hB hC))
        (ARYTM_3.mul_mem_RATplus hr1 (ARYTM_3.add_mem_RATplus hs hw))
        (ARYTM_3.add_mem_RATplus (ARYTM_3.mul_mem_RATplus hr1 hs) (ARYTM_3.mul_mem_RATplus hr2 hw))
        hmem hle

/-- `ARYTM_2:13`. -/
theorem th13 {x y z : TarskiSet.{u}}
    (hx : x ∈ REALplus) (hy : y ∈ REALplus) (hz : z ∈ REALplus) :
    mul x (add y z) = add (mul x y) (mul x z) := by
  by_cases hx0 : x = ∅
  · subst hx0
    rw [th4 hx (add_mem_REALplus hy hz) rfl, th4 hx hy rfl, th4 hx hz rfl]
    unfold add; rw [ite_eq_left rfl]
  · by_cases hy0 : y = ∅
    · subst hy0
      have h1 : add ∅ z = z := by rw [add_comm]; unfold add; rw [ite_eq_left rfl]
      have h2 : mul x ∅ = ∅ := by rw [mul_comm]; exact th4 hy hx rfl
      have h3 : add ∅ (mul x z) = mul x z := by rw [add_comm]; unfold add; rw [ite_eq_left rfl]
      rw [h1, h2, h3]
    · by_cases hz0 : z = ∅
      · subst hz0
        have h1 : add y ∅ = y := by unfold add; rw [ite_eq_left rfl]
        have h2 : mul x ∅ = ∅ := by rw [mul_comm]; exact th4 hz hx rfl
        have h3 : add (mul x y) ∅ = mul x y := by unfold add; rw [ite_eq_left rfl]
        rw [h1, h2, h3]
      · have hxy0 : mul x y ≠ ∅ := fun h => by
          rcases lm40 hx hy h with h1 | h2
          · exact hx0 h1
          · exact hy0 h2
        have hxz0 : mul x z ≠ ∅ := fun h => by
          rcases lm40 hx hz h with h1 | h2
          · exact hx0 h1
          · exact hz0 h2
        have hyzEq : add y z = GLUED (cutAdd (DEDEKIND_CUT y) (DEDEKIND_CUT z)) := by
          unfold add; rw [ite_eq_right hz0, ite_eq_right hy0]
        have hR : add (mul x y) (mul x z) =
            GLUED (cutAdd (cutMul (DEDEKIND_CUT x) (DEDEKIND_CUT y))
                          (cutMul (DEDEKIND_CUT x) (DEDEKIND_CUT z))) := by
          unfold add
          rw [ite_eq_right hxz0, ite_eq_right hxy0]
          unfold mul
          rw [lm12 (cutMul_mem_DEDEKIND_CUTS (DEDEKIND_CUT_mem hx) (DEDEKIND_CUT_mem hy)),
              lm12 (cutMul_mem_DEDEKIND_CUTS (DEDEKIND_CUT_mem hx) (DEDEKIND_CUT_mem hz))]
        rw [hR, ← lm41 (DEDEKIND_CUT_mem hx) (DEDEKIND_CUT_mem hy) (DEDEKIND_CUT_mem hz)]
        unfold mul
        rw [hyzEq, lm12 (cutAdd_mem_DEDEKIND_CUTS (DEDEKIND_CUT_mem hy) (DEDEKIND_CUT_mem hz))]

/-- `ARYTM_2:Lm42`. -/
theorem lm42 {B : TarskiSet.{u}} (hB : B ∈ IR) (hB0 : B ≠ ∅) :
    ∃ r, r ∈ ARYTM_3.RATplus ∧ r ∈ B ∧ r ≠ ∅ := by
  have hex : ∃ s, s ∈ B := Classical.byContradiction fun h => hB0 (XBOOLE_0.empty_eq h)
  obtain ⟨s, hsB⟩ := hex
  have hsR : s ∈ ARYTM_3.RATplus := (mem_IR.mp hB).1 s hsB
  obtain ⟨r, hrR, hrB, hsr⟩ := ((mem_IR.mp hB).2 s hsR hsB).2
  exact ⟨r, hrR, hrB, fun h0 => hsr (h0 ▸ ARYTM_3.th64 hsR)⟩

/-- `ARYTM_2:Lm43`. -/
theorem lm43 {A : TarskiSet.{u}} (hA : A ∈ DEDEKIND_CUTS) (hA0 : A ≠ ∅) :
    ∃ B, B ∈ DEDEKIND_CUTS ∧ cutMul A B = DEDEKIND_CUT ARYTM_3.one := by
  have h1Cut : DEDEKIND_CUT ARYTM_3.one = lowerRay ARYTM_3.one :=
    (def3 (th1 ARYTM_3.one ARYTM_3.one_mem_RATplus)).1 ARYTM_3.one_mem_RATplus
  by_cases hARA : A ∈ RA
  · obtain ⟨r0, hr0, hr0ne, rfl⟩ := mem_RA.mp hARA
    obtain ⟨s0, hs0, hrs1⟩ := ARYTM_3.th54 hr0 hr0ne
    refine ⟨lowerRay s0, lowerRay_mem_DEDEKIND_CUTS hs0, ?_⟩
    rw [h1Cut]
    apply eq_of_mem; intro t
    rw [mem_cutMul, mem_lowerRay]
    constructor
    · rintro ⟨r, s, hr, hs, hrL, hsL, rfl⟩
      have hrr0 : r <ʳ r0 := (mem_lowerRay.mp hrL).2
      have hss0 : s <ʳ s0 := (mem_lowerRay.mp hsL).2
      refine ⟨ARYTM_3.mul_mem_RATplus hr hs, ?_⟩
      have hs0ne : s0 ≠ ∅ := fun h0 => by
        rw [h0, ARYTM_3.th48 hr0] at hrs1
        have h1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
          rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
        rw [← hrs1] at h1; exact (XBOOLE_0.empty_iff _).mp h1
      have h1 : r *ʳ s ≤ʳ r *ʳ s0 := by
        rw [ARYTM_3.mul_comm hr hs, ARYTM_3.mul_comm hr hs0]
        exact ARYTM_3.th82 hs0 hs hr ((ARYTM_3.th68 hs hs0).mp hss0).1
      have h2 : r *ʳ s0 <ʳ r0 *ʳ s0 := by
        rw [ARYTM_3.th68 (ARYTM_3.mul_mem_RATplus hr hs0) (ARYTM_3.mul_mem_RATplus hr0 hs0)]
        refine ⟨ARYTM_3.th82 hr0 hr hs0 ((ARYTM_3.th68 hr hr0).mp hrr0).1, ?_⟩
        intro hEq
        rw [ARYTM_3.mul_comm hr hs0, ARYTM_3.mul_comm hr0 hs0] at hEq
        exact ((ARYTM_3.th68 hr hr0).mp hrr0).2 (ARYTM_3.th56 hs0 hr hr0 hs0ne hEq)
      rw [hrs1, ← ARYTM_3.def1] at h2
      exact ARYTM_3.th69 (ARYTM_3.mul_mem_RATplus hr hs) (ARYTM_3.mul_mem_RATplus hr hs0)
        ARYTM_3.one_mem_RATplus (Or.inr ⟨h1, h2⟩)
    · rintro ⟨htR, ht1⟩
      -- Pick r < r0 with t * s0 < r? Wait: t < 1 = r0 * s0, so t / s0 < r0!
      -- Pick r with t / s0 < r < r0, then s = t / r < s0 and r * s = t!
      have hs0ne : s0 ≠ ∅ := fun h0 => by
        rw [h0, ARYTM_3.th48 hr0] at hrs1
        have h1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
          rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
        rw [← hrs1] at h1; exact (XBOOLE_0.empty_iff _).mp h1
      obtain ⟨u, huR, htu⟩ := ARYTM_3.th55 hs0 htR hs0ne
      have hur0 : u <ʳ r0 := by
        intro hr0u
        have hle : ARYTM_3.one ≤ʳ t := by
          rw [htu, ARYTM_3.mul_comm hs0 huR, ARYTM_3.def1, ← hrs1]
          exact ARYTM_3.th82 huR hr0 hs0 hr0u
        exact ht1 hle
      obtain ⟨r, hrR, hur, hrr0⟩ := ARYTM_3.th93 huR hr0 hur0
      have hrne : r ≠ ∅ := fun h0 => hur (h0 ▸ ARYTM_3.th64 huR)
      obtain ⟨s, hsR, hts⟩ := ARYTM_3.th55 hrR htR hrne
      have hss0 : s <ʳ s0 := by
        intro hs0s
        have hle1 : r *ʳ s0 ≤ʳ t := by
          rw [hts, ARYTM_3.mul_comm hrR hs0, ARYTM_3.mul_comm hrR hsR]
          exact ARYTM_3.th82 hsR hs0 hrR hs0s
        have hlt2 : t <ʳ r *ʳ s0 := by
          rw [htu, ARYTM_3.mul_comm hs0 huR, ARYTM_3.th68 (ARYTM_3.mul_mem_RATplus huR hs0) (ARYTM_3.mul_mem_RATplus hrR hs0)]
          refine ⟨ARYTM_3.th82 hrR huR hs0 ((ARYTM_3.th68 huR hrR).mp hur).1, ?_⟩
          intro hEq
          rw [ARYTM_3.mul_comm huR hs0, ARYTM_3.mul_comm hrR hs0] at hEq
          exact ((ARYTM_3.th68 huR hrR).mp hur).2 (ARYTM_3.th56 hs0 huR hrR hs0ne hEq)
        exact hlt2 hle1
      exact ⟨r, s, hrR, hsR, mem_lowerRay.mpr ⟨hrR, hrr0⟩, mem_lowerRay.mpr ⟨hsR, hss0⟩, hts⟩
  · -- A ∈ DEDEKIND_CUTS  RA, A ≠ ∅
    -- Let B = {s ∈ RAT+ | ∃ r ∈ RAT+, r ∉ A ∧ r * s < 1}
    let B : TarskiSet.{u} :=
      Classical.choose (XBOOLE_0.sch_separation ARYTM_3.RATplus
        (fun s => ∃ r, r ∈ ARYTM_3.RATplus ∧ r ∉ A ∧ r *ʳ s <ʳ ARYTM_3.one))
    have hB : ∀ s, s ∈ B ↔
        s ∈ ARYTM_3.RATplus ∧ ∃ r, r ∈ ARYTM_3.RATplus ∧ r ∉ A ∧ r *ʳ s <ʳ ARYTM_3.one :=
      Classical.choose_spec (XBOOLE_0.sch_separation ARYTM_3.RATplus
        (fun s => ∃ r, r ∈ ARYTM_3.RATplus ∧ r ∉ A ∧ r *ʳ s <ʳ ARYTM_3.one))
    have hBD : B ∈ DEDEKIND_CUTS := by
      rw [mem_DEDEKIND_CUTS, mem_IR]
      refine ⟨⟨fun s hs => (hB s).mp hs |>.1, ?_⟩, ?_⟩
      · intro s hs hsB
        obtain ⟨_, r, hr, hrnA, hrs1⟩ := (hB s).mp hsB
        constructor
        · intro u hu hus
          have hle : r *ʳ u ≤ʳ r *ʳ s := by
            rw [ARYTM_3.mul_comm hr hu, ARYTM_3.mul_comm hr hs]
            exact ARYTM_3.th82 hs hu hr hus
          exact (hB u).mpr ⟨hu, r, hr, hrnA,
            ARYTM_3.th69 (ARYTM_3.mul_mem_RATplus hr hu) (ARYTM_3.mul_mem_RATplus hr hs)
              ARYTM_3.one_mem_RATplus (Or.inr ⟨hle, hrs1⟩)⟩
        · have hrne : r ≠ ∅ := fun h0 => hrnA (h0 ▸ lm17 hA hA0)
          obtain ⟨q, hqR, hrsq, hq1⟩ := ARYTM_3.th93 (ARYTM_3.mul_mem_RATplus hr hs) ARYTM_3.one_mem_RATplus hrs1
          obtain ⟨s', hs'R, hqs'⟩ := ARYTM_3.th55 hr hqR hrne
          have hss' : s <ʳ s' := by
            intro hs's
            have hle : q ≤ʳ r *ʳ s := by
              rw [hqs', ARYTM_3.mul_comm hr hs'R, ARYTM_3.mul_comm hr hs]
              exact ARYTM_3.th82 hs hs'R hr hs's
            exact hrsq hle
          exact ⟨s', hs'R, (hB s').mpr ⟨hs'R, r, hr, hrnA, hqs' ▸ hq1⟩, hss'⟩
      · intro hEq
        obtain ⟨a, haR, haA, ha0⟩ := lm15 hA hA0
        obtain ⟨s0, hs0, has1⟩ := ARYTM_3.th54 haR ha0
        have hs0B : s0 ∈ B := hEq ▸ hs0
        obtain ⟨_, r, hr, hrnA, hrs1⟩ := (hB s0).mp hs0B
        have har : a ≤ʳ r := by
          rcases ARYTM_3.le_connected haR hr with h1 | h2
          · exact h1
          · exact (hrnA (lm16 hA haR hr haA h2)).elim
        have h1le : ARYTM_3.one ≤ʳ r *ʳ s0 := by
          rw [ARYTM_3.def1, ← has1]
          exact ARYTM_3.th82 hr haR hs0 har
        exact hrs1 h1le
    refine ⟨B, hBD, ?_⟩
    rw [h1Cut]
    apply eq_of_mem; intro t
    rw [mem_cutMul, mem_lowerRay]
    constructor
    · rintro ⟨a, s, ha, hs, haA, hsB, rfl⟩
      obtain ⟨_, r, hr, hrnA, hrs1⟩ := (hB s).mp hsB
      have har : a ≤ʳ r := by
        rcases ARYTM_3.le_connected ha hr with h1 | h2
        · exact h1
        · exact (hrnA (lm16 hA ha hr haA h2)).elim
      have hle : a *ʳ s ≤ʳ r *ʳ s := ARYTM_3.th82 hr ha hs har
      exact ⟨ARYTM_3.mul_mem_RATplus ha hs,
        ARYTM_3.th69 (ARYTM_3.mul_mem_RATplus ha hs) (ARYTM_3.mul_mem_RATplus hr hs)
          ARYTM_3.one_mem_RATplus (Or.inr ⟨hle, hrs1⟩)⟩
    · rintro ⟨htR, ht1⟩
      by_cases ht0 : t = ∅
      · subst ht0
        obtain ⟨r0, hr0, hr0nA⟩ := lm24 hA
        have h0B : (∅ : TarskiSet.{u}) ∈ B :=
          (hB ∅).mpr ⟨ARYTM_3.empty_mem_RATplus, r0, hr0, hr0nA, by
            rw [ARYTM_3.th48 hr0, ARYTM_3.th68 ARYTM_3.empty_mem_RATplus ARYTM_3.one_mem_RATplus]
            refine ⟨ARYTM_3.th64 ARYTM_3.one_mem_RATplus, ?_⟩
            intro h
            have h1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
              rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
            rw [← ARYTM_3.def1, ← h] at h1; exact (XBOOLE_0.empty_iff _).mp h1⟩
        exact ⟨∅, ∅, ARYTM_3.empty_mem_RATplus, ARYTM_3.empty_mem_RATplus,
          lm17 hA hA0, h0B, (ARYTM_3.th48 ARYTM_3.empty_mem_RATplus).symm⟩
      · -- t > 0 and t < 1. Pick q with t < q < 1, and a0 ∈ A with a0 > 0.
        -- Let d = a0 * (1 - q) > 0? Simpler: pick a0 ∈ A with a0 > 0, let delta = a0 * (1 - q) / ...
        -- Wait: we want a ∈ A, r ∉ A with r * t < a!
        -- Pick q with t < q < 1, let eps be such that q + eps = 1 (so eps > 0),
        -- pick a0 ∈ A with a0 > 0, let d = a0 * eps > 0.
        -- By Archimedean + DisNat, find n with n*d ∈ A and (n+1)*d ∉ A.
        -- Wait: we need a = n*d ≥ a0 so that a * eps ≥ a0 * eps = d, hence (a + d) * q = a*q + d*q ≤ a*q + a*eps = a!
        -- Since a0 ∈ A, if n*d < a0 then take d' such that a0 = k * d' or simply:
        -- Let d = a0 * (1 - q)! Then d ≤ a0 (since 1 - q < 1), so d ∈ A!
        -- Since d ∈ A and n*d ∈ A with (n+1)*d ∉ A, we have n ≥ 1, so a = n*d ≥ d!
        -- Even better: for ANY n ≥ 1, does (n+1)*d * q < n*d? Not if n = 1 and q > 1/2!
        -- Instead: we want (n+1)*d * t < n*d, i.e., d * t < n * d * (1 - t), i.e. n * (1 - t) > t!
        -- Just pick d = a0 * (1 - q) where q ∈ (t, 1) and check: since a0 ∈ A and (n+1)*d ∉ A,
        -- a0 < (n+1)*d!Wait: if we pick d such that d < a0 * (1 - q), then a0 ≤ n*d (if a0 ≥ d)!!
        -- CHECK THAT! Let eps > 0 with q + eps = 1, and let d = a0 * eps / 2 (by th60 on a0 * eps)!
        -- Wait: (n+1)*d ∉ A and a0 ∈ A implies a0 < (n+1)*d!
        -- Since d < a0 * eps < a0 (as eps < 1), we have n*d + d = (n+1)*d > a0,
        -- and we want (n+1)*d * t < n*d!
        -- Note: (n+1)*d * q = n*d * q + d * q < n*d * q + d.
        -- And n*d = n*d * q + n*d * eps. So we just need d < n*d * eps, i.e. 1 < n * eps!
        -- Since a0 < (n+1)*d = n*d + d and d = a0 * (eps / 2) ≤ a0 / 2, we have n*d > a0 / 2,
        -- Wait: let d = a0 * eps * eps / 2? No, even simpler:
        -- Let e = (1 - t) / 2? No, just let d = a0 * eps_2 where eps + q = 1 and d + d = a0 * eps?
        -- Let's check: if d ≤ a0 * eps / 2, then a0 < n*d + d ≤ n*d + a0/2 (since eps < 1), so a0/2 < n*d!
        -- Wait: then n*d * eps > (a0/2) * eps = d!!
        -- CHECK THE ALGEBRA:
        -- 1. q + eps = 1 with t < q < 1, so eps ≠ 0 and eps ≤ 1.
        -- 2. Take half_a0 with half_a0 + half_a0 = a0 (th60), and let d = half_a0 * eps!
        -- 3. Then d ≤ half_a0 (since eps ≤ 1), so d + d ≤ half_a0 + half_a0 = a0, wait:
        --    we need a0 < (n+1)*d = n*d + d. Since d ≤ half_a0 and half_a0 + half_a0 = a0,
        --    n*d + d > half_a0 + half_a0 and d ≤ half_a0 implies n*d > half_a0!! (by th85/th76!)
        -- 4. Therefore n*d * eps > half_a0 * eps = d!!
        -- 5. Therefore (n+1)*d * q = (n*d + d) * q = n*d * q + d * q ≤ n*d * q + d < n*d * q + n*d * eps = n*d * (q + eps) = n*d * 1 = n*d!!
        -- 6. Since t < q, (n+1)*d * t < (n+1)*d * q < n*d!
        -- 7. Let a = n*d ∈ A (note a > half_a0 > 0) and r = (n+1)*d ∉ A!
        --    Let s = t / a (by th55 since a ≠ 0). Then a * s = t, and
        --    r * s * a = r * t < a = 1 * a, so r * s < 1 (by th80), hence s ∈ B!!
        -- BOOM!! That algebra is 100% elementary, airtight, and uses ZERO division tricks!
        obtain ⟨q, hqR, htq, hq1⟩ := ARYTM_3.th93 htR ARYTM_3.one_mem_RATplus ht1
        obtain ⟨eps, hepsR, h1Eq⟩ := ((ARYTM_3.th68 hqR ARYTM_3.one_mem_RATplus).mp hq1).1
        have heps0 : eps ≠ ∅ := fun h0 => ((ARYTM_3.th68 hqR ARYTM_3.one_mem_RATplus).mp hq1).2 (by rw [h1Eq, h0, ARYTM_3.th50 hqR])
        have hepsLe1 : eps ≤ʳ ARYTM_3.one := ⟨q, hqR, by rw [h1Eq, ARYTM_3.add_comm hqR hepsR]⟩
        obtain ⟨a0, ha0R, ha0A, ha0ne⟩ := lm15 hA hA0
        obtain ⟨h0, hh0R, ha0Eq⟩ := ARYTM_3.th60 ha0R
        have hh0ne : h0 ≠ ∅ := fun h => ha0ne (by rw [ha0Eq, h, ARYTM_3.th50 ARYTM_3.empty_mem_RATplus])
        let d := h0 *ʳ eps
        have hdR : d ∈ ARYTM_3.RATplus := ARYTM_3.mul_mem_RATplus hh0R hepsR
        have hd0 : d ≠ ∅ := fun h => by
          rcases ARYTM_3.th78 hh0R hepsR h with h1 | h2
          · exact hh0ne h1
          · exact heps0 h2
        have hdLeH0 : d ≤ʳ h0 := by
          have h := ARYTM_3.th82 ARYTM_3.one_mem_RATplus hepsR hh0R hepsLe1
          rw [ARYTM_3.mul_comm hepsR hh0R, ARYTM_3.mul_comm ARYTM_3.one_mem_RATplus hh0R, ARYTM_3.th53 hh0R] at h
          exact h
        obtain ⟨r0, hr0R, hr0nA⟩ := lm24 hA
        obtain ⟨n2, hn2R, hn2w, hr0le⟩ := ARYTM_3.th95 hr0R hdR hd0
        let P : TarskiSet.{u} → Prop := fun s => s *ʳ d ∈ A
        have hP0 : P ∅ := by
          change (∅ : TarskiSet.{u}) *ʳ d ∈ A
          rw [ARYTM_3.mul_comm ARYTM_3.empty_mem_RATplus hdR, ARYTM_3.th48 hdR]
          exact lm17 hA hA0
        have hnotPn2 : ¬ P n2 := fun hm => hr0nA (lm16 hA (ARYTM_3.mul_mem_RATplus hn2R hdR) hr0R hm hr0le)
        obtain ⟨n, hnR, _, hPn, hnotPn1⟩ :=
          ARYTM_3.sch_DisNat P ARYTM_3.empty_mem_RATplus ARYTM_3.one_mem_RATplus hn2R
            rfl rfl hn2w hP0 hnotPn2
        let a := n *ʳ d
        let r := a +ʳ d
        have haR : a ∈ ARYTM_3.RATplus := ARYTM_3.mul_mem_RATplus hnR hdR
        have hrR : r ∈ ARYTM_3.RATplus := ARYTM_3.add_mem_RATplus haR hdR
        have hrEq : r = (n +ʳ ARYTM_3.one) *ʳ d := by
          rw [ARYTM_3.mul_comm (ARYTM_3.add_mem_RATplus hnR ARYTM_3.one_mem_RATplus) hdR,
              ARYTM_3.th57 hdR hnR ARYTM_3.one_mem_RATplus,
              ARYTM_3.mul_comm hdR hnR, ARYTM_3.th53 hdR]
        have hrnA : r ∉ A := hrEq ▸ hnotPn1
        have ha0LtR : a0 <ʳ r := fun hra0 => hrnA (lm16 hA ha0R hrR ha0A hra0)
        -- Show h0 < a
        have hh0LtA : h0 <ʳ a := by
          intro hah0
          have hrLeA0 : r ≤ʳ a0 := by
            rw [ha0Eq]
            have h1 : a +ʳ d ≤ʳ h0 +ʳ d := (ARYTM_3.th76 hh0R haR hdR).mpr hah0
            have h2 : h0 +ʳ d ≤ʳ h0 +ʳ h0 := by
              rw [ARYTM_3.add_comm hh0R hdR, ARYTM_3.add_comm hh0R hh0R]
              exact (ARYTM_3.th76 hh0R hdR hh0R).mpr hdLeH0
            exact ARYTM_3.th67 hrR (ARYTM_3.add_mem_RATplus hh0R hdR) (ARYTM_3.add_mem_RATplus hh0R hh0R) h1 h2
          exact ha0LtR hrLeA0
        have haNe0 : a ≠ ∅ := fun h0' => hh0LtA (h0' ▸ ARYTM_3.th64 hh0R)
        -- Show d < a * eps
        have hdLtAEps : d <ʳ a *ʳ eps := by
          rw [ARYTM_3.th68 hdR (ARYTM_3.mul_mem_RATplus haR hepsR)]
          refine ⟨ARYTM_3.th82 haR hh0R hepsR ((ARYTM_3.th68 hh0R haR).mp hh0LtA).1, ?_⟩
          intro hEq
          change h0 *ʳ eps = a *ʳ eps at hEq
          rw [ARYTM_3.mul_comm hh0R hepsR, ARYTM_3.mul_comm haR hepsR] at hEq
          exact ((ARYTM_3.th68 hh0R haR).mp hh0LtA).2 (ARYTM_3.th56 hepsR hh0R haR heps0 hEq)
        -- Show r * q < a
        have hrqLtA : r *ʳ q <ʳ a := by
          have hqLe1 : q ≤ʳ ARYTM_3.one := ((ARYTM_3.th68 hqR ARYTM_3.one_mem_RATplus).mp hq1).1
          have hdqLeD : d *ʳ q ≤ʳ d := by
            have h := ARYTM_3.th82 ARYTM_3.one_mem_RATplus hqR hdR hqLe1
            rw [ARYTM_3.mul_comm hqR hdR, ARYTM_3.mul_comm ARYTM_3.one_mem_RATplus hdR, ARYTM_3.th53 hdR] at h
            exact h
          have hstep1 : r *ʳ q ≤ʳ a *ʳ q +ʳ d := by
            rw [ARYTM_3.mul_comm hrR hqR, ARYTM_3.th57 hqR haR hdR,
                ARYTM_3.mul_comm hqR haR, ARYTM_3.mul_comm hqR hdR,
                ARYTM_3.add_comm (ARYTM_3.mul_mem_RATplus haR hqR) (ARYTM_3.mul_mem_RATplus hdR hqR),
                ARYTM_3.add_comm (ARYTM_3.mul_mem_RATplus haR hqR) hdR]
            exact (ARYTM_3.th76 hdR (ARYTM_3.mul_mem_RATplus hdR hqR) (ARYTM_3.mul_mem_RATplus haR hqR)).mpr hdqLeD
          have hstep2 : a *ʳ q +ʳ d <ʳ a := by
            have haEq : a *ʳ q +ʳ a *ʳ eps = a := by
              rw [← ARYTM_3.th57 haR hqR hepsR, ← h1Eq, ARYTM_3.th53 haR]
            have hstep2' : a *ʳ q +ʳ d <ʳ a *ʳ q +ʳ a *ʳ eps := by
              rw [ARYTM_3.th68 (ARYTM_3.add_mem_RATplus (ARYTM_3.mul_mem_RATplus haR hqR) hdR)
                               (ARYTM_3.add_mem_RATplus (ARYTM_3.mul_mem_RATplus haR hqR) (ARYTM_3.mul_mem_RATplus haR hepsR))]
              refine ⟨by rw [ARYTM_3.add_comm (ARYTM_3.mul_mem_RATplus haR hqR) hdR,
                             ARYTM_3.add_comm (ARYTM_3.mul_mem_RATplus haR hqR) (ARYTM_3.mul_mem_RATplus haR hepsR)]
                         exact (ARYTM_3.th76 (ARYTM_3.mul_mem_RATplus haR hepsR) hdR (ARYTM_3.mul_mem_RATplus haR hqR)).mpr
                           ((ARYTM_3.th68 hdR (ARYTM_3.mul_mem_RATplus haR hepsR)).mp hdLtAEps).1, ?_⟩
              intro hEq
              rw [ARYTM_3.add_comm (ARYTM_3.mul_mem_RATplus haR hqR) hdR,
                  ARYTM_3.add_comm (ARYTM_3.mul_mem_RATplus haR hqR) (ARYTM_3.mul_mem_RATplus haR hepsR)] at hEq
              exact ((ARYTM_3.th68 hdR (ARYTM_3.mul_mem_RATplus haR hepsR)).mp hdLtAEps).2
                (ARYTM_3.th62 (ARYTM_3.mul_mem_RATplus haR hepsR) hdR (ARYTM_3.mul_mem_RATplus haR hqR) hEq)
            rw [haEq] at hstep2'; exact hstep2'
          exact ARYTM_3.th69 (ARYTM_3.mul_mem_RATplus hrR hqR)
            (ARYTM_3.add_mem_RATplus (ARYTM_3.mul_mem_RATplus haR hqR) hdR) haR (Or.inr ⟨hstep1, hstep2⟩)
        -- Let s = t / a (so t = a * s)
        obtain ⟨s, hsR, hts⟩ := ARYTM_3.th55 haR htR haNe0
        have hrsLt1 : r *ʳ s <ʳ ARYTM_3.one := by
          intro h1rs
          have haLeRT : a ≤ʳ r *ʳ t := by
            have h := ARYTM_3.th82 (ARYTM_3.mul_mem_RATplus hrR hsR) ARYTM_3.one_mem_RATplus haR h1rs
            rw [ARYTM_3.mul_comm ARYTM_3.one_mem_RATplus haR, ARYTM_3.th53 haR,
                ARYTM_3.th52 hrR hsR haR, ARYTM_3.mul_comm hsR haR, ← hts] at h
            exact h
          have hrtLeRQ : r *ʳ t ≤ʳ r *ʳ q := by
            rw [ARYTM_3.mul_comm hrR htR, ARYTM_3.mul_comm hrR hqR]
            exact ARYTM_3.th82 hqR htR hrR ((ARYTM_3.th68 htR hqR).mp htq).1
          exact hrqLtA (ARYTM_3.th67 haR (ARYTM_3.mul_mem_RATplus hrR htR) (ARYTM_3.mul_mem_RATplus hrR hqR) haLeRT hrtLeRQ)
        have hsB : s ∈ B := (hB s).mpr ⟨hsR, r, hrR, hrnA, hrsLt1⟩
        exact ⟨a, s, haR, hsR, hPn, hsB, hts⟩

/-- `ARYTM_2:14`. -/
theorem th14 {x : TarskiSet.{u}} (hx : x ∈ REALplus) (hx0 : x ≠ ∅) :
    ∃ y, y ∈ REALplus ∧ mul x y = ARYTM_3.one := by
  have hA0 : DEDEKIND_CUT x ≠ ∅ := fun h => hx0 ((lm10 hx).mp h)
  obtain ⟨B, hBD, hAB⟩ := lm43 (DEDEKIND_CUT_mem hx) hA0
  refine ⟨GLUED B, GLUED_mem hBD, ?_⟩
  unfold mul
  rw [lm12 hBD, hAB, lm23 (th1 ARYTM_3.one ARYTM_3.one_mem_RATplus)]

/-- `ARYTM_2:Lm44`. -/
theorem lm44 {A B : TarskiSet.{u}}
    (hA : A ∈ DEDEKIND_CUTS) (hB : B ∈ DEDEKIND_CUTS)
    (hA1 : A = lowerRay ARYTM_3.one) : cutMul A B = B := by
  subst hA1
  apply eq_of_mem; intro t
  rw [mem_cutMul]
  constructor
  · rintro ⟨r, s, hr, hs, hrL, hsB, rfl⟩
    have hr1 : r ≤ʳ ARYTM_3.one := ((ARYTM_3.th68 hr ARYTM_3.one_mem_RATplus).mp (mem_lowerRay.mp hrL).2).1
    have hle : r *ʳ s ≤ʳ s := by
      have h := ARYTM_3.th82 ARYTM_3.one_mem_RATplus hr hs hr1
      rw [ARYTM_3.mul_comm ARYTM_3.one_mem_RATplus hs, ARYTM_3.th53 hs] at h
      exact h
    exact lm16 hB hs (ARYTM_3.mul_mem_RATplus hr hs) hsB hle
  · intro htB
    have htR : t ∈ ARYTM_3.RATplus := (mem_IR.mp (mem_DEDEKIND_CUTS.mp hB).1).1 t htB
    obtain ⟨s, hsR, hsB, hts⟩ := lm7 hB htR htB
    have hs0 : s ≠ ∅ := fun h => hts (h ▸ ARYTM_3.th64 htR)
    obtain ⟨r, hrR, htr⟩ := ARYTM_3.th55 hsR htR hs0
    have hr1 : r <ʳ ARYTM_3.one := by
      intro h1r
      have hslt : s ≤ʳ t := by
        have h := ARYTM_3.th82 hrR ARYTM_3.one_mem_RATplus hsR h1r
        rw [ARYTM_3.mul_comm ARYTM_3.one_mem_RATplus hsR, ARYTM_3.th53 hsR,
            ARYTM_3.mul_comm hrR hsR, ← htr] at h
        exact h
      exact hts hslt
    exact ⟨r, s, hrR, hsR, mem_lowerRay.mpr ⟨hrR, hr1⟩, hsB, by rw [htr, ARYTM_3.mul_comm hsR hrR]⟩

/-- `ARYTM_2:15`. -/
theorem th15 {x y : TarskiSet.{u}} (hx : x ∈ REALplus) (hy : y ∈ REALplus)
    (hx1 : x = ARYTM_3.one) : mul x y = y := by
  subst hx1
  unfold mul
  rw [lm44 (DEDEKIND_CUT_mem hx) (DEDEKIND_CUT_mem hy)
        ((def3 hx).1 ARYTM_3.one_mem_RATplus),
      lm23 hy]

/-- `ARYTM_2:Lm45`. -/
theorem lm45 {i j : TarskiSet.{u}} (hi : i ∈ ORDINAL1.omega) (hj : j ∈ ORDINAL1.omega) :
    ORDINAL2.ordinalAdd i j = i +ʳ j :=
  (ARYTM_3.th58 (ARYTM_3.lm5 i hi) (ARYTM_3.lm5 j hj)
    (ORDINAL1.natural_isOrdinal hi) (ORDINAL1.natural_isOrdinal hj)).symm

/-- `ARYTM_2:Lm46`. -/
theorem lm46 {x y z : TarskiSet.{u}}
    (hx : x ∈ ARYTM_3.RATplus) (hy : y ∈ ARYTM_3.RATplus) (hz : z ∈ ARYTM_3.RATplus)
    (h : z <ʳ x +ʳ y) (hx0 : x ≠ ∅) (hy0 : y ≠ ∅) :
    ∃ r s, r ∈ ARYTM_3.RATplus ∧ s ∈ ARYTM_3.RATplus ∧ z = r +ʳ s ∧ r <ʳ x ∧ s <ʳ y := by
  obtain ⟨r0, s0, hr0, hs0, hzEq, hr0x, hs0y, hs0ne⟩ := ARYTM_3.th90 hx hz hy h hy0
  have hs0lt : s0 <ʳ y := (ARYTM_3.th68 hs0 hy).mpr ⟨hs0y, hs0ne⟩
  by_cases hr0ne : r0 ≠ x
  · exact ⟨r0, s0, hr0, hs0, hzEq, (ARYTM_3.th68 hr0 hx).mpr ⟨hr0x, hr0ne⟩, hs0lt⟩
  · have hr0Eq : r0 = x := Classical.not_not.mp hr0ne
    rw [hr0Eq] at hzEq
    -- z = x + s0 with s0 < y. Pick s with s0 < s < y, let d = s - s0 > 0;
    -- pick d' = min(d, x) / 2? Simpler: pick t with s0 < t < y, let d = t - s0 > 0,
    -- if d < x then r = x - d < x, s = s0 + d = t < y, and r + s = x + s0 = z!
    -- If x ≤ d then pick r with 0 < r < x (by th60), let d' = x - r > 0 (so d' < x ≤ d),
    -- then s = s0 + d' < s0 + d = t < y, and r + s = (r + d') + s0 = x + s0 = z!
    obtain ⟨t, htR, hs0t, hty⟩ := ARYTM_3.th93 hs0 hy hs0lt
    obtain ⟨d, hdR, htEq⟩ := ((ARYTM_3.th68 hs0 htR).mp hs0t).1
    have hd0 : d ≠ ∅ := fun h0 => ((ARYTM_3.th68 hs0 htR).mp hs0t).2 (by rw [htEq, h0, ARYTM_3.th50 hs0])
    rcases ARYTM_3.le_connected hx hdR with hxd | hdx
    · obtain ⟨r, hrR, hxr⟩ := ARYTM_3.th60 hx
      have hr0' : r ≠ ∅ := fun h0 => hx0 (by rw [hxr, h0, ARYTM_3.th50 ARYTM_3.empty_mem_RATplus])
      have hrx : r <ʳ x := by
        rw [ARYTM_3.th68 hrR hx]
        refine ⟨⟨r, hrR, hxr⟩, fun hEq => hr0' ((ARYTM_3.th84 hrR hrR).mpr (by rw [← hxr, hEq]))⟩
      have hrd : r ≤ʳ d := ARYTM_3.th67 hrR hx hdR ((ARYTM_3.th68 hrR hx).mp hrx).1 hxd
      let s := s0 +ʳ r
      have hsR : s ∈ ARYTM_3.RATplus := ARYTM_3.add_mem_RATplus hs0 hrR
      have hst : s ≤ʳ t := by
        change s0 +ʳ r ≤ʳ t
        rw [htEq, ARYTM_3.add_comm hs0 hrR, ARYTM_3.add_comm hs0 hdR]
        exact (ARYTM_3.th76 hdR hrR hs0).mpr hrd
      refine ⟨r, s, hrR, hsR, ?_, hrx, ARYTM_3.th69 hsR htR hy (Or.inr ⟨hst, hty⟩)⟩
      calc z = (r +ʳ r) +ʳ s0 := by rw [hzEq, hxr]
        _ = r +ʳ (r +ʳ s0) := ARYTM_3.th51 hrR hrR hs0
        _ = r +ʳ (s0 +ʳ r) := by rw [ARYTM_3.add_comm hrR hs0]
    · obtain ⟨r, hrR, hxEq⟩ := hdx
      have hrx : r <ʳ x := by
        rw [ARYTM_3.th68 hrR hx]
        refine ⟨⟨d, hdR, by rw [hxEq, ARYTM_3.add_comm hdR hrR]⟩, ?_⟩
        intro hEq
        exact hd0 ((ARYTM_3.th84 hdR hrR).mpr (by rw [← hxEq, hEq]))
      refine ⟨r, t, hrR, htR, ?_, hrx, hty⟩
      calc z = (d +ʳ r) +ʳ s0 := by rw [hzEq, hxEq]
        _ = (r +ʳ d) +ʳ s0 := by rw [ARYTM_3.add_comm hdR hrR]
        _ = r +ʳ (d +ʳ s0) := ARYTM_3.th51 hrR hdR hs0
        _ = r +ʳ (s0 +ʳ d) := by rw [ARYTM_3.add_comm hdR hs0]
        _ = r +ʳ t := by rw [← htEq]

/-- `ARYTM_2:Lm47`. -/
theorem lm47 {x y : TarskiSet.{u}} (hx : x ∈ ARYTM_3.RATplus) (hy : y ∈ ARYTM_3.RATplus) :
    add x y = x +ʳ y := by
  by_cases hy0 : y = ∅
  · subst hy0
    unfold add; rw [ite_eq_left rfl, ARYTM_3.th50 hx]
  · by_cases hx0 : x = ∅
    · subst hx0
      unfold add; rw [ite_eq_right hy0, ite_eq_left rfl, ARYTM_3.add_comm ARYTM_3.empty_mem_RATplus hy, ARYTM_3.th50 hy]
    · unfold add
      rw [ite_eq_right hy0, ite_eq_right hx0, (def3 (th1 x hx)).1 hx, (def3 (th1 y hy)).1 hy]
      have hcut : cutAdd (lowerRay x) (lowerRay y) = lowerRay (x +ʳ y) := by
        apply eq_of_mem; intro z
        rw [mem_cutAdd, mem_lowerRay]
        constructor
        · rintro ⟨r, s, hr, hs, hrL, hsL, rfl⟩
          have hrx := (mem_lowerRay.mp hrL).2
          have hsy := (mem_lowerRay.mp hsL).2
          refine ⟨ARYTM_3.add_mem_RATplus hr hs, ?_⟩
          have h1 : r +ʳ s <ʳ x +ʳ s := by
            rw [ARYTM_3.th68 (ARYTM_3.add_mem_RATplus hr hs) (ARYTM_3.add_mem_RATplus hx hs)]
            refine ⟨(ARYTM_3.th76 hx hr hs).mpr ((ARYTM_3.th68 hr hx).mp hrx).1, ?_⟩
            intro hEq
            exact ((ARYTM_3.th68 hr hx).mp hrx).2 (ARYTM_3.th62 hx hr hs hEq)
          have h2 : x +ʳ s ≤ʳ x +ʳ y := by
            rw [ARYTM_3.add_comm hx hs, ARYTM_3.add_comm hx hy]
            exact (ARYTM_3.th76 hy hs hx).mpr ((ARYTM_3.th68 hs hy).mp hsy).1
          exact ARYTM_3.th69 (ARYTM_3.add_mem_RATplus hr hs) (ARYTM_3.add_mem_RATplus hx hs)
            (ARYTM_3.add_mem_RATplus hx hy) (Or.inl ⟨h1, h2⟩)
        · rintro ⟨hzR, hzxy⟩
          obtain ⟨r, s, hr, hs, hzEq, hrx, hsy⟩ := lm46 hx hy hzR hzxy hx0 hy0
          exact ⟨r, s, hr, hs, mem_lowerRay.mpr ⟨hr, hrx⟩, mem_lowerRay.mpr ⟨hs, hsy⟩, hzEq⟩
      rw [hcut]
      exact (def4 (lowerRay_mem_DEDEKIND_CUTS (ARYTM_3.add_mem_RATplus hx hy))).1
        (x +ʳ y) (ARYTM_3.add_mem_RATplus hx hy) rfl

/-- `ARYTM_2:16`. -/
theorem th16 {x y : TarskiSet.{u}} (hx : x ∈ ORDINAL1.omega) (hy : y ∈ ORDINAL1.omega) :
    add y x ∈ ORDINAL1.omega := by
  rw [lm47 (lm5 y hy) (lm5 x hx), ← lm45 hy hx]
  exact ORDINAL2.add_natural hy hx

/-- `ARYTM_2:17`. -/
theorem th17 {A : TarskiSet.{u}} (_hAsub : A ⊆ REALplus)
    (h0 : (∅ : TarskiSet.{u}) ∈ A)
    (hstep : ∀ x, x ∈ REALplus → x ∈ A → add x ARYTM_3.one ∈ A) :
    ORDINAL1.omega ⊆ A := by
  intro n hn
  let P : TarskiSet.{u} → Prop := fun k => k ∈ A
  have hs : ∀ k, ORDINAL1.isNatural k → P k → P (ORDINAL1.succ k) := by
    intro k hk hPk
    change ORDINAL1.succ k ∈ A
    have hEq : ORDINAL1.succ k = add k ARYTM_3.one := by
      rw [lm47 (lm5 k hk) ARYTM_3.one_mem_RATplus, ARYTM_3.def1, ← lm45 hk ARYTM_3.lm2,
          ORDINAL2.th31 (ORDINAL1.natural_isOrdinal hk)]
    rw [hEq]
    exact hstep k (th2 k hk) hPk
  exact ORDINAL2.sch_OmegaInd hn P h0 hs

/-- `ARYTM_2:18`. -/
theorem th18 {x y : TarskiSet.{u}} (hx : x ∈ ORDINAL1.omega) (_hy : y ∈ REALplus) :
    y ∈ x ↔ y ∈ ORDINAL1.omega ∧ y ≠ x ∧ le y x := by
  constructor
  · intro hyx
    have hyw : y ∈ ORDINAL1.omega := ORDINAL1.def11.1.1 x hx y hyx
    refine ⟨hyw, fun hEq => ORDINAL1.th5 (hEq ▸ hyx) (TARSKI.subset_refl x), ?_⟩
    rw [lm14 (lm5 y hyw) (lm5 x hx)]
    have hsub : y ⊆ x := (ORDINAL1.def2 x).mp (ORDINAL1.natural_isOrdinal hx).1 y hyx
    obtain ⟨c, hcOrd, hcEq⟩ := ORDINAL3.th27 (ORDINAL1.natural_isOrdinal hyw) (ORDINAL1.natural_isOrdinal hx) hsub
    have hcw : c ∈ ORDINAL1.omega := (ORDINAL3.th74 (ORDINAL1.natural_isOrdinal hyw) hcOrd (hcEq ▸ hx)).2
    exact ⟨c, lm5 c hcw, by rw [← lm45 hyw hcw]; exact hcEq⟩
  · rintro ⟨hyw, hyxNe, hle⟩
    rw [lm14 (lm5 y hyw) (lm5 x hx)] at hle
    obtain ⟨z, hzR, hxEq⟩ := hle
    have hzw : z ∈ ORDINAL1.omega := ARYTM_3.th71 (lm5 y hyw) hzR hyw (hxEq ▸ hx)
    have hordEq : x = ORDINAL2.ordinalAdd y z := by rw [lm45 hyw hzw]; exact hxEq
    have hsub : y ⊆ x := by
      rw [hordEq]
      exact (ORDINAL3.th24 (ORDINAL1.natural_isOrdinal hyw) (ORDINAL1.natural_isOrdinal hzw)).1
    exact ORDINAL1.th11 (ORDINAL1.natural_isOrdinal hyw).1 (ORDINAL1.natural_isOrdinal hx) ⟨hsub, hyxNe⟩

/-- `ARYTM_2:19`. -/
theorem th19 {x y z : TarskiSet.{u}}
    (hx : x ∈ REALplus) (hy : y ∈ REALplus) (hz : z ∈ REALplus)
    (h : x = add y z) : le z x := by
  subst h
  by_cases hy0 : y = ∅
  · subst hy0
    have h1 : add ∅ z = z := by rw [add_comm]; unfold add; rw [ite_eq_left rfl]
    rw [h1]
    exact lm20 hz hz (TARSKI.subset_refl _)
  · by_cases hz0 : z = ∅
    · subst hz0
      have h1 : add y ∅ = y := by unfold add; rw [ite_eq_left rfl]
      rw [h1]
      exact lm20 hz hy (by rw [(lm10 hz).mpr rfl]; exact XBOOLE_1.th2)
    · apply lm20 hz (add_mem_REALplus hy hz)
      have hEq : add y z = GLUED (cutAdd (DEDEKIND_CUT y) (DEDEKIND_CUT z)) := by
        unfold add; rw [ite_eq_right hz0, ite_eq_right hy0]
      rw [hEq, lm12 (cutAdd_mem_DEDEKIND_CUTS (DEDEKIND_CUT_mem hy) (DEDEKIND_CUT_mem hz))]
      intro s hsZ
      have hsR := (mem_IR.mp (mem_DEDEKIND_CUTS.mp (DEDEKIND_CUT_mem hz)).1).1 s hsZ
      have h0Y : (∅ : TarskiSet.{u}) ∈ DEDEKIND_CUT y :=
        lm17 (DEDEKIND_CUT_mem hy) (fun h0 => hy0 ((lm10 hy).mp h0))
      exact mem_cutAdd.mpr ⟨∅, s, ARYTM_3.empty_mem_RATplus, hsR, h0Y, hsZ,
        by rw [ARYTM_3.add_comm ARYTM_3.empty_mem_RATplus hsR, ARYTM_3.th50 hsR]⟩

/-- `ARYTM_2:20`. -/
theorem th20 : (∅ : TarskiSet.{u}) ∈ REALplus ∧ ARYTM_3.one ∈ REALplus :=
  ⟨th1 ∅ ARYTM_3.empty_mem_RATplus, th1 ARYTM_3.one ARYTM_3.one_mem_RATplus⟩

/-- `ARYTM_2:21`. -/
theorem th21 {x y : TarskiSet.{u}} (hx : x ∈ ARYTM_3.RATplus) (hy : y ∈ ARYTM_3.RATplus) :
    mul x y = x *ʳ y := by
  by_cases hx0 : x = ∅
  · subst hx0
    rw [th4 (th1 ∅ hx) (th1 y hy) rfl, ARYTM_3.mul_comm hx hy, ARYTM_3.th48 hy]
  · by_cases hy0 : y = ∅
    · subst hy0
      rw [mul_comm, th4 (th1 ∅ hy) (th1 x hx) rfl, ARYTM_3.th48 hx]
    · unfold mul
      rw [(def3 (th1 x hx)).1 hx, (def3 (th1 y hy)).1 hy]
      have hcut : cutMul (lowerRay x) (lowerRay y) = lowerRay (x *ʳ y) := by
        apply eq_of_mem; intro z
        rw [mem_cutMul, mem_lowerRay]
        constructor
        · rintro ⟨r, s, hr, hs, hrL, hsL, rfl⟩
          have hrx := (mem_lowerRay.mp hrL).2
          have hsy := (mem_lowerRay.mp hsL).2
          refine ⟨ARYTM_3.mul_mem_RATplus hr hs, ?_⟩
          have h1 : r *ʳ s ≤ʳ r *ʳ y := by
            rw [ARYTM_3.mul_comm hr hs, ARYTM_3.mul_comm hr hy]
            exact ARYTM_3.th82 hy hs hr ((ARYTM_3.th68 hs hy).mp hsy).1
          have h2 : r *ʳ y <ʳ x *ʳ y := by
            rw [ARYTM_3.th68 (ARYTM_3.mul_mem_RATplus hr hy) (ARYTM_3.mul_mem_RATplus hx hy)]
            refine ⟨ARYTM_3.th82 hx hr hy ((ARYTM_3.th68 hr hx).mp hrx).1, ?_⟩
            intro hEq
            rw [ARYTM_3.mul_comm hr hy, ARYTM_3.mul_comm hx hy] at hEq
            exact ((ARYTM_3.th68 hr hx).mp hrx).2 (ARYTM_3.th56 hy hr hx hy0 hEq)
          exact ARYTM_3.th69 (ARYTM_3.mul_mem_RATplus hr hs) (ARYTM_3.mul_mem_RATplus hr hy)
            (ARYTM_3.mul_mem_RATplus hx hy) (Or.inr ⟨h1, h2⟩)
        · rintro ⟨hzR, hzxy⟩
          obtain ⟨u, huR, hzu⟩ := ARYTM_3.th55 hy hzR hy0
          have hux : u <ʳ x := by
            intro hxu
            have hle : x *ʳ y ≤ʳ z := by
              rw [hzu, ARYTM_3.mul_comm hy huR]
              exact ARYTM_3.th82 huR hx hy hxu
            exact hzxy hle
          obtain ⟨r, hrR, hur, hrx⟩ := ARYTM_3.th93 huR hx hux
          have hrne : r ≠ ∅ := fun h0 => hur (h0 ▸ ARYTM_3.th64 huR)
          obtain ⟨s, hsR, hzs⟩ := ARYTM_3.th55 hrR hzR hrne
          have hsy : s <ʳ y := by
            intro hys
            have hle1 : r *ʳ y ≤ʳ z := by
              rw [hzs, ARYTM_3.mul_comm hrR hy, ARYTM_3.mul_comm hrR hsR]
              exact ARYTM_3.th82 hsR hy hrR hys
            have hlt2 : z <ʳ r *ʳ y := by
              rw [hzu, ARYTM_3.mul_comm hy huR, ARYTM_3.th68 (ARYTM_3.mul_mem_RATplus huR hy) (ARYTM_3.mul_mem_RATplus hrR hy)]
              refine ⟨ARYTM_3.th82 hrR huR hy ((ARYTM_3.th68 huR hrR).mp hur).1, ?_⟩
              intro hEq
              rw [ARYTM_3.mul_comm huR hy, ARYTM_3.mul_comm hrR hy] at hEq
              exact ((ARYTM_3.th68 huR hrR).mp hur).2 (ARYTM_3.th56 hy huR hrR hy0 hEq)
            exact hlt2 hle1
          exact ⟨r, s, hrR, hsR, mem_lowerRay.mpr ⟨hrR, hrx⟩, mem_lowerRay.mpr ⟨hsR, hsy⟩, hzs⟩
      rw [hcut]
      exact (def4 (lowerRay_mem_DEDEKIND_CUTS (ARYTM_3.mul_mem_RATplus hx hy))).1
        (x *ʳ y) (ARYTM_3.mul_mem_RATplus hx hy) rfl

end ARYTM_2
