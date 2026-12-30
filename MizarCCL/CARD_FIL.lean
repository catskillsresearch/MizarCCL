module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.ORDINAL1
public import MizarCCL.ORDINAL2
public import MizarCCL.ORDINAL3
public import MizarCCL.WELLORD2
public import MizarCCL.ORDERS_1
public import MizarCCL.CARD_1
public import MizarCCL.FINSET_1
public import MizarCCL.CARD_2
public import MizarCCL.CARD_3
public import MizarCCL.CARD_4
public import MizarCCL.CARD_5

/-!
# MML Article `CARD_FIL` (index 120)

Translation of MML article `CARD_FIL` ("Basic Properties of Filters on Sets and
Inaccessible and Measurable Cardinals", by Josef Urban).

Contents:
- Scheme `ElemProp`;
- Definitions `Def1`–`Def18`: `Filter of X`, `Ideal of X`, `dual`,
  `is_multiplicative_with`, `is_additive_with`, `uniform`, `principal`,
  `being_ultrafilter`, `Extend_Filter`, `Filters(X)`, `Frechet_Filter(X)`,
  `Frechet_Ideal(X)`, `GCH`, `inaccessible`, `strong_limit`,
  `strongly_inaccessible`, `measurable`, `predecessor M`, `Inf_Matrix`,
  `is_Ulam_Matrix_of`;
- Redefinition `dual F -> Ideal of X` and cluster registrations;
- Theorems `th1`–`th41` (0 canceled).
-/

@[expose] public section

namespace CARD_FIL

open TARSKI (pair upair)
attribute [local instance] Classical.propDecidable

-- ============================================================================
-- Local helpers
-- ============================================================================

noncomputable def sep (X : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation X P)

theorem sep_iff (X : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) (x : TarskiSet.{u}) :
    x ∈ sep X P ↔ x ∈ X ∧ P x :=
  Classical.choose_spec (XBOOLE_0.sch_separation X P) x

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (hX : X ≠ ∅) : ∃ x, x ∈ X :=
  Classical.byContradiction fun h => hX (TARSKI.extensionality fun x =>
    ⟨fun hx => (h ⟨x, hx⟩).elim, fun hx => ((XBOOLE_0.empty_iff x).mp hx).elim⟩)

private theorem ne_empty_of_mem {X x : TarskiSet.{u}} (hx : x ∈ X) : X ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hx)

private theorem ord_lt_or_ge {A B : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B) : A ∈ B ∨ B ⊆ A := by
  rcases ORDINAL1.th14 hA hB with h | h | h
  · exact Or.inl h
  · exact Or.inr (h ▸ fun _ hx => hx)
  · exact Or.inr (hA.1 B h)

private theorem ord_sub_lt {A B C : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B) (hC : ORDINAL1.isOrdinal C)
    (hAB : A ⊆ B) (hBC : B ∈ C) : A ∈ C := by
  rcases ORDINAL1.th14 hA hB with h | h | h
  · exact hC.1 B hBC A h
  · rwa [h]
  · exact (ORDINAL1.not_mem_self B (hAB B h)).elim

private theorem card_le_of_not_lt {N M : TarskiSet.{u}}
    (hN : CARD_1.isCardinal N) (hM : CARD_1.isCardinal M) (h : N ∉ M) : M ⊆ N :=
  (ord_lt_or_ge (CARD_1.cardinal_isOrdinal hN) (CARD_1.cardinal_isOrdinal hM)).resolve_left h

private theorem card_lt_of_not_le {N M : TarskiSet.{u}}
    (hN : CARD_1.isCardinal N) (hM : CARD_1.isCardinal M) (h : ¬ M ⊆ N) : N ∈ M :=
  (ord_lt_or_ge (CARD_1.cardinal_isOrdinal hN) (CARD_1.cardinal_isOrdinal hM)).resolve_right h

private theorem card_antisymm {N M : TarskiSet.{u}} (h1 : N ⊆ M) (h2 : M ⊆ N) : N = M :=
  TARSKI.extensionality fun x => ⟨h1 x, h2 x⟩

private theorem sdiff_sdiff_self {X Y : TarskiSet.{u}} (hYX : Y ⊆ X) : X \ (X \ Y) = Y := by
  refine TARSKI.extensionality fun z => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def5]
  exact ⟨fun ⟨hzX, h⟩ => Classical.byContradiction fun hny => h ⟨hzX, hny⟩,
         fun hy => ⟨hYX z hy, fun ⟨_, hny⟩ => hny hy⟩⟩

private theorem sdiff_subset_of_subset {X Y1 Y2 : TarskiSet.{u}} (h : Y1 ⊆ Y2) : X \ Y2 ⊆ X \ Y1 :=
  fun z hz => (XBOOLE_0.def5 X Y1 z).mpr
    ⟨((XBOOLE_0.def5 X Y2 z).mp hz).1, fun h1 => ((XBOOLE_0.def5 X Y2 z).mp hz).2 (h z h1)⟩

private theorem sdiff_inter {X Y1 Y2 : TarskiSet.{u}} : X \ (Y1 ∩ Y2) = (X \ Y1) ∪ (X \ Y2) := by
  refine TARSKI.extensionality fun z => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def4, XBOOLE_0.def3, XBOOLE_0.def5, XBOOLE_0.def5]
  exact ⟨fun ⟨hzX, hn⟩ => Classical.byContradiction fun h =>
           hn ⟨Classical.byContradiction fun h1 => h (Or.inl ⟨hzX, h1⟩),
               Classical.byContradiction fun h2 => h (Or.inr ⟨hzX, h2⟩)⟩,
         fun h => h.elim (fun ⟨hzX, h1⟩ => ⟨hzX, fun ⟨a, _⟩ => h1 a⟩)
                         (fun ⟨hzX, h2⟩ => ⟨hzX, fun ⟨_, b⟩ => h2 b⟩)⟩

private theorem sdiff_union {X Y1 Y2 : TarskiSet.{u}} : X \ (Y1 ∪ Y2) = (X \ Y1) ∩ (X \ Y2) := by
  refine TARSKI.extensionality fun z => ?_
  rw [XBOOLE_0.def5, XBOOLE_0.def3, XBOOLE_0.def4, XBOOLE_0.def5, XBOOLE_0.def5]
  exact ⟨fun ⟨hzX, hn⟩ => ⟨⟨hzX, fun h1 => hn (Or.inl h1)⟩, ⟨hzX, fun h2 => hn (Or.inr h2)⟩⟩,
         fun ⟨⟨hzX, h1⟩, ⟨_, h2⟩⟩ => ⟨hzX, fun h => h.elim h1 h2⟩⟩

private theorem omega_isOrdinal : ORDINAL1.isOrdinal (ORDINAL1.omega : TarskiSet.{u}) :=
  CARD_1.cardinal_isOrdinal CARD_1.omega_isCardinal

private theorem card_rng_le_dom {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    CARD_1.card (RELAT_1.rng f) ⊆ CARD_1.card (RELAT_1.dom f) :=
  (CARD_1.th12 (RELAT_1.rng f) (RELAT_1.dom f)).mpr ⟨f, hf, rfl, fun _ h => h⟩

private theorem equipotent_isFinite {X Y : TarskiSet.{u}}
    (hX : FINSET_1.isFinite X) (heq : TARSKI.are_equipotent X Y) : FINSET_1.isFinite Y := by
  obtain ⟨p, hpf, hprng, hpnat⟩ := hX
  obtain ⟨f, hff, _, hfdom, hfrng⟩ := (WELLORD2.are_equipotent_fun X Y).mp heq
  obtain ⟨g, hgf, hgdom, hgapp⟩ := FUNCT_1.sch_Lambda (RELAT_1.dom p) (fun a => FUNCT_1.apply f (FUNCT_1.apply p a))
  refine ⟨g, hgf, ?_, hgdom.symm ▸ hpnat⟩
  refine TARSKI.extensionality fun y => ?_
  rw [← hfrng, FUNCT_1.def3 hgf.2, FUNCT_1.def3 hff.2, hgdom]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [hgapp a ha]
    exact ⟨FUNCT_1.apply p a, by rw [hfdom, ← hprng]; exact (FUNCT_1.def3 hpf.2).mpr ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rw [hfdom, ← hprng, FUNCT_1.def3 hpf.2] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨a, ha, (hgapp a ha).symm⟩

private theorem omega_isAleph : CARD_5.isAleph (ORDINAL1.omega : TarskiSet.{u}) :=
  ⟨CARD_1.omega_isCardinal, fun hfin => by
    obtain ⟨p, hpf, hprng, hpnat⟩ := hfin
    have hcard_le : CARD_1.card (ORDINAL1.omega : TarskiSet.{u}) ⊆ CARD_1.card (RELAT_1.dom p) :=
      hprng ▸ card_rng_le_dom hpf
    rw [CARD_1.card_of_cardinal CARD_1.omega_isCardinal] at hcard_le
    have hdomO : ORDINAL1.isOrdinal (RELAT_1.dom p) := ORDINAL1.th13 omega_isOrdinal hpnat
    have hle : (ORDINAL1.omega : TarskiSet.{u}) ⊆ RELAT_1.dom p :=
      XBOOLE_1.th1 hcard_le (CARD_1.th8 hdomO)
    exact ORDINAL1.not_mem_self _ (hle _ hpnat)⟩

private theorem mem_omega_isFinite {n : TarskiSet.{u}} (hn : n ∈ (ORDINAL1.omega : TarskiSet.{u})) :
    FINSET_1.isFinite n := by
  obtain ⟨f, hff, hfdom, hfapp⟩ := FUNCT_1.sch_Lambda n id
  refine ⟨f, hff, ?_, hfdom.symm ▸ hn⟩
  refine TARSKI.extensionality fun y => ?_
  rw [FUNCT_1.def3 hff.2, hfdom]
  exact ⟨fun ⟨x, hx, heq⟩ => heq.symm ▸ (hfapp x hx).symm ▸ hx,
         fun hy => ⟨y, hy, (hfapp y hy).symm⟩⟩

private theorem num1_eq_singleton : (CARD_1.num1 : TarskiSet.{u}) = TARSKI.singleton ∅ := by
  refine TARSKI.extensionality fun w => ?_
  change w ∈ (∅ : TarskiSet.{u}) ∪ TARSKI.singleton ∅ ↔ w ∈ TARSKI.singleton ∅
  rw [XBOOLE_0.def3]
  exact ⟨fun h => h.elim (fun h0 => ((XBOOLE_0.empty_iff w).mp h0).elim) id, Or.inr⟩

private theorem num0_ne_num1 : (CARD_1.num0 : TarskiSet.{u}) ≠ CARD_1.num1 := fun h => by
  have hmem : (∅ : TarskiSet.{u}) ∈ CARD_1.num1 := by
    rw [num1_eq_singleton]; exact (TARSKI.def1 ∅ ∅).mpr rfl
  rw [← h] at hmem
  exact (XBOOLE_0.empty_iff ∅).mp hmem

private theorem replace_card_le {A : TarskiSet.{u}} (F : TarskiSet.{u} → TarskiSet.{u}) :
    ∃ R : TarskiSet.{u}, (∀ y, y ∈ R ↔ ∃ x, x ∈ A ∧ y = F x) ∧ CARD_1.card R ⊆ CARD_1.card A := by
  obtain ⟨f, hff, hfdom, hfapp⟩ := FUNCT_1.sch_Lambda A F
  refine ⟨RELAT_1.rng f, fun y => ?_, ?_⟩
  · rw [FUNCT_1.def3 hff.2, hfdom]
    exact ⟨fun ⟨x, hx, heq⟩ => ⟨x, hx, heq.trans (hfapp x hx)⟩,
           fun ⟨x, hx, heq⟩ => ⟨x, hx, heq.trans (hfapp x hx).symm⟩⟩
  · rw [← hfdom]; exact card_rng_le_dom hff

private theorem aleph_ne_empty {M : TarskiSet.{u}} (hM : CARD_5.isAleph M) : M ≠ ∅ :=
  fun h => hM.2 (h ▸ FINSET_1.empty_isFinite)

private theorem succ_isOrdinal {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    ORDINAL1.isOrdinal (ORDINAL1.succ A) := by
  refine ⟨fun x hx z hz => ?_, fun x y hx hy => ?_⟩
  · rcases (XBOOLE_0.def3 A (TARSKI.singleton A) x).mp hx with h | h
    · exact (XBOOLE_0.def3 A (TARSKI.singleton A) z).mpr (Or.inl (hA.1 x h z hz))
    · exact (XBOOLE_0.def3 A (TARSKI.singleton A) z).mpr (Or.inl ((TARSKI.def1 A x).mp h ▸ hz))
  · rcases (XBOOLE_0.def3 A (TARSKI.singleton A) x).mp hx with hxA | hxE <;>
    rcases (XBOOLE_0.def3 A (TARSKI.singleton A) y).mp hy with hyA | hyE
    · exact hA.2 x y hxA hyA
    · exact Or.inl ((TARSKI.def1 A y).mp hyE ▸ hxA)
    · exact Or.inr (Or.inr ((TARSKI.def1 A x).mp hxE ▸ hyA))
    · exact Or.inr (Or.inl (((TARSKI.def1 A x).mp hxE).trans ((TARSKI.def1 A y).mp hyE).symm))

private theorem inf_card_isLimitOrdinal {M : TarskiSet.{u}} (hM : CARD_5.isAleph M) :
    ORDINAL1.isLimitOrdinal M := by
  have hMO := CARD_1.cardinal_isOrdinal hM.1
  rw [ORDINAL1.th28 hMO]
  intro A hAM
  have hAO := ORDINAL1.th13 hMO hAM
  have hsuccO := succ_isOrdinal hAO
  rcases ORDINAL1.th14 hsuccO hMO with hlt | heq | hgt
  · exact hlt
  · exfalso
    have hcard_le : CARD_1.card (ORDINAL1.succ A) ⊆ CARD_2.cardAdd (CARD_1.card A) (CARD_1.card (TARSKI.singleton A)) :=
      CARD_2.th34 A (TARSKI.singleton A)
    have h1fin : FINSET_1.isFinite (CARD_1.card (TARSKI.singleton A)) :=
      equipotent_isFinite (FINSET_1.singleton_isFinite A) (CARD_1.def2 _)
    have hA_inf : ¬ FINSET_1.isFinite A := fun hAfin =>
      hM.2 (heq ▸ FINSET_1.union_isFinite hAfin (FINSET_1.singleton_isFinite A))
    have hcA_inf : ¬ FINSET_1.isFinite (CARD_1.card A) := fun hf =>
      hA_inf (equipotent_isFinite hf (WELLORD2.are_equipotent_symm (CARD_1.def2 A)))
    have h1_lt : CARD_1.card (TARSKI.singleton A) ∈ CARD_1.card A :=
      (CARD_3.th86 (CARD_1.card_isCardinal _) (CARD_1.card_isCardinal A) h1fin hcA_inf).1
    have hsum := (CARD_2.th76 (CARD_1.card_isCardinal A) (CARD_1.card_isCardinal _) hcA_inf (Or.inr h1_lt)).1
    rw [hsum, heq, CARD_1.card_of_cardinal hM.1] at hcard_le
    have hM_le_A : M ⊆ A := XBOOLE_1.th1 hcard_le (CARD_1.th8 hAO)
    exact ORDINAL1.not_mem_self A (hM_le_A A hAM)
  · exfalso
    have hM_in_A_or_eq : M ∈ A ∨ M = A := by
      rcases (XBOOLE_0.def3 A (TARSKI.singleton A) M).mp hgt with h | h
      · exact Or.inl h
      · exact Or.inr ((TARSKI.def1 A M).mp h)
    rcases hM_in_A_or_eq with h | h
    · exact ORDINAL1.not_mem_self A (hAO.1 M h A hAM)
    · exact ORDINAL1.not_mem_self A (h ▸ hAM)

-- ============================================================================
-- Section 1: Initial facts, Filters, Ideals, Ultrafilters, Frechet (th1–th23)
-- ============================================================================

/-- `CARD_FIL:1`: for any `x` and infinite `X`, `card {x} ∈ card X`. -/
theorem th1 (x : TarskiSet.{u}) {X : TarskiSet.{u}} (hinf : ¬ FINSET_1.isFinite X) :
    CARD_1.card (TARSKI.singleton x) ∈ CARD_1.card X := by
  have hfin1 : FINSET_1.isFinite (CARD_1.card (TARSKI.singleton x)) :=
    equipotent_isFinite (FINSET_1.singleton_isFinite x) (CARD_1.def2 _)
  have hinfC : ¬ FINSET_1.isFinite (CARD_1.card X) := fun hf =>
    hinf (equipotent_isFinite hf (WELLORD2.are_equipotent_symm (CARD_1.def2 X)))
  exact (CARD_3.th86 (CARD_1.card_isCardinal _) (CARD_1.card_isCardinal _) hfin1 hinfC).1

/-- `CARD_FIL:sch 1` (`ElemProp`). -/
theorem sch_ElemProp {D x : TarskiSet.{u}} {P : TarskiSet.{u} → Prop}
    (hx : x ∈ sep D P) : P x := ((sep_iff D P x).mp hx).2

/-- `CARD_FIL:2`: `{X}` satisfies the filter axioms on `X ≠ ∅`. -/
theorem th2 {X : TarskiSet.{u}} (hX : X ≠ ∅) :
    TARSKI.singleton X ≠ ∅ ∧
    SETFAM_1.isSubsetFamily (TARSKI.singleton X) X ∧
    (∅ : TarskiSet.{u}) ∉ TARSKI.singleton X ∧
    ∀ Y1 Y2, Y1 ⊆ X → Y2 ⊆ X →
      ((Y1 ∈ TARSKI.singleton X ∧ Y2 ∈ TARSKI.singleton X → Y1 ∩ Y2 ∈ TARSKI.singleton X) ∧
       (Y1 ∈ TARSKI.singleton X ∧ Y1 ⊆ Y2 → Y2 ∈ TARSKI.singleton X)) := by
  refine ⟨ne_empty_of_mem ((TARSKI.def1 X X).mpr rfl),
          fun Z hZ => (ZFMISC_1.def1 X Z).mpr ((TARSKI.def1 X Z).mp hZ ▸ fun _ h => h),
          fun h0 => hX ((TARSKI.def1 X ∅).mp h0).symm,
          fun Y1 Y2 _ hY2 => ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h12⟩ => ?_⟩⟩
  · rw [(TARSKI.def1 X Y1).mp h1, (TARSKI.def1 X Y2).mp h2]
    have : X ∩ X = X := TARSKI.extensionality fun z => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
    rw [this]; exact (TARSKI.def1 X X).mpr rfl
  · rw [(TARSKI.def1 X Y1).mp h1] at h12
    rw [card_antisymm hY2 h12]; exact (TARSKI.def1 X X).mpr rfl

/-- `CARD_FIL:def 1`: `F is Filter of X`. -/
def isFilter (X F : TarskiSet.{u}) : Prop :=
  F ≠ ∅ ∧ SETFAM_1.isSubsetFamily F X ∧ (∅ : TarskiSet.{u}) ∉ F ∧
  ∀ Y1 Y2, Y1 ⊆ X → Y2 ⊆ X →
    ((Y1 ∈ F ∧ Y2 ∈ F → Y1 ∩ Y2 ∈ F) ∧ (Y1 ∈ F ∧ Y1 ⊆ Y2 → Y2 ∈ F))

/-- `CARD_FIL:3`: characterization of `Filter of X`. -/
theorem th3 {X F : TarskiSet.{u}} :
    isFilter X F ↔
      (F ≠ ∅ ∧ SETFAM_1.isSubsetFamily F X ∧ (∅ : TarskiSet.{u}) ∉ F ∧
       ∀ Y1 Y2, Y1 ⊆ X → Y2 ⊆ X →
         ((Y1 ∈ F ∧ Y2 ∈ F → Y1 ∩ Y2 ∈ F) ∧ (Y1 ∈ F ∧ Y1 ⊆ Y2 → Y2 ∈ F))) := Iff.rfl

/-- `CARD_FIL:4`: `{X}` is a Filter of `X`. -/
theorem th4 {X : TarskiSet.{u}} (hX : X ≠ ∅) : isFilter X (TARSKI.singleton X) := th2 hX

/-- `CARD_FIL:5`: `X ∈ F` for any Filter `F` of `X`. -/
theorem th5 {X F : TarskiSet.{u}} (hF : isFilter X F) : X ∈ F := by
  obtain ⟨Y, hYF⟩ := exists_mem_of_ne_empty hF.1
  have hYX : Y ⊆ X := (ZFMISC_1.def1 X Y).mp (hF.2.1 Y hYF)
  exact (hF.2.2.2 Y X hYX (fun _ h => h)).2 ⟨hYF, hYX⟩

/-- `CARD_FIL:6`: `Y ∈ F → X \ Y ∉ F`. -/
theorem th6 {X F Y : TarskiSet.{u}} (hF : isFilter X F) (hYX : Y ⊆ X) (hYF : Y ∈ F) :
    X \ Y ∉ F := fun hcomp => by
  have hint := (hF.2.2.2 Y (X \ Y) hYX XBOOLE_1.th36).1 ⟨hYF, hcomp⟩
  have h0 : Y ∩ (X \ Y) = ∅ := TARSKI.extensionality fun z =>
    ⟨fun hz => (((XBOOLE_0.def5 X Y z).mp ((XBOOLE_0.def4 Y (X \ Y) z).mp hz).2).2
                ((XBOOLE_0.def4 Y (X \ Y) z).mp hz).1).elim,
     fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩
  exact hF.2.2.1 (h0 ▸ hint)

/-- `CARD_FIL:7`: duality between Filter and Ideal axioms. -/
theorem th7 {X F I : TarskiSet.{u}} (hF : isFilter X F)
    (hI : ∀ Y, Y ⊆ X → (Y ∈ I ↔ X \ Y ∈ F)) :
    X ∉ I ∧ ∀ Y1 Y2, Y1 ⊆ X → Y2 ⊆ X →
      ((Y1 ∈ I ∧ Y2 ∈ I → Y1 ∪ Y2 ∈ I) ∧ (Y1 ∈ I ∧ Y2 ⊆ Y1 → Y2 ∈ I)) := by
  refine ⟨fun hXI => ?_, fun Y1 Y2 h1 h2 => ⟨fun ⟨hi1, hi2⟩ => ?_, fun ⟨hi1, h21⟩ => ?_⟩⟩
  · have h := (hI X (fun _ h => h)).mp hXI
    have h0 : X \ X = ∅ := TARSKI.extensionality fun z =>
      ⟨fun hz => (((XBOOLE_0.def5 X X z).mp hz).2 ((XBOOLE_0.def5 X X z).mp hz).1).elim,
       fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩
    rw [h0] at h; exact hF.2.2.1 h
  · refine (hI (Y1 ∪ Y2) (XBOOLE_1.th8 h1 h2)).mpr ?_
    rw [sdiff_union]
    exact (hF.2.2.2 (X \ Y1) (X \ Y2) XBOOLE_1.th36 XBOOLE_1.th36).1
      ⟨(hI Y1 h1).mp hi1, (hI Y2 h2).mp hi2⟩
  · refine (hI Y2 h2).mpr ?_
    exact (hF.2.2.2 (X \ Y1) (X \ Y2) XBOOLE_1.th36 XBOOLE_1.th36).2
      ⟨(hI Y1 h1).mp hi1, sdiff_subset_of_subset h21⟩

/-- `CARD_FIL` synonym `dual S = COMPLEMENT S`. -/
noncomputable def dual (X S : TarskiSet.{u}) : TarskiSet.{u} :=
  SETFAM_1.complement X S

/-- Registration: `dual S` is non-empty for non-empty `S ⊆ bool X`. -/
theorem dual_ne_empty {X S : TarskiSet.{u}} (hSne : S ≠ ∅) (hS : SETFAM_1.isSubsetFamily S X) :
    dual X S ≠ ∅ := by
  obtain ⟨Y, hYS⟩ := exists_mem_of_ne_empty hSne
  have hYX : Y ⊆ X := (ZFMISC_1.def1 X Y).mp (hS Y hYS)
  refine ne_empty_of_mem ((SETFAM_1.def7 (D := X) (F := S) (P := X \ Y) XBOOLE_1.th36).mpr ?_)
  change X \ (X \ Y) ∈ S
  rwa [sdiff_sdiff_self hYX]

/-- `CARD_FIL:8`: `dual S = {Y ⊆ X | X \ Y ∈ S}`. -/
theorem th8 {X S : TarskiSet.{u}} :
    dual X S = sep (ZFMISC_1.bool X) (fun Y => X \ Y ∈ S) := by
  refine TARSKI.extensionality fun Y => ?_
  rw [sep_iff, ZFMISC_1.def1]
  constructor
  · intro hY
    have hYX : Y ⊆ X := (ZFMISC_1.def1 X Y).mp (SETFAM_1.complement_isSubsetFamily X S Y hY)
    exact ⟨hYX, (SETFAM_1.def7 (D := X) (F := S) hYX).mp hY⟩
  · rintro ⟨hYX, hmem⟩
    exact (SETFAM_1.def7 (D := X) (F := S) hYX).mpr hmem

/-- `CARD_FIL:9`: `dual S = {X \ Y | Y ∈ S}`. -/
theorem th9 {X S : TarskiSet.{u}} (_hS : SETFAM_1.isSubsetFamily S X) (Z : TarskiSet.{u}) :
    Z ∈ dual X S ↔ ∃ Y, Y ⊆ X ∧ Y ∈ S ∧ Z = X \ Y := by
  rw [th8, sep_iff, ZFMISC_1.def1]
  constructor
  · rintro ⟨hZX, hmem⟩
    exact ⟨X \ Z, XBOOLE_1.th36, hmem, (sdiff_sdiff_self hZX).symm⟩
  · rintro ⟨Y, hYX, hYS, rfl⟩
    exact ⟨XBOOLE_1.th36, by rwa [sdiff_sdiff_self hYX]⟩

/-- `CARD_FIL:def 2`: `I is Ideal of X`. -/
def isIdeal (X I : TarskiSet.{u}) : Prop :=
  I ≠ ∅ ∧ SETFAM_1.isSubsetFamily I X ∧ X ∉ I ∧
  ∀ Y1 Y2, Y1 ⊆ X → Y2 ⊆ X →
    ((Y1 ∈ I ∧ Y2 ∈ I → Y1 ∪ Y2 ∈ I) ∧ (Y1 ∈ I ∧ Y2 ⊆ Y1 → Y2 ∈ I))

/-- Redefinition: `dual F` is an `Ideal of X` for any `Filter F` of `X`. -/
theorem dual_isIdeal {X F : TarskiSet.{u}} (hF : isFilter X F) :
    isIdeal X (dual X F) := by
  have h7 := th7 (I := dual X F) hF (fun Y hYX => by rw [th8, sep_iff, ZFMISC_1.def1]; exact ⟨fun h => h.2, fun h => ⟨hYX, h⟩⟩)
  exact ⟨dual_ne_empty hF.1 hF.2.1, SETFAM_1.complement_isSubsetFamily X F, h7.1, h7.2⟩

/-- `CARD_FIL:10`: `F` and `dual F` are disjoint; `I` and `dual I` are disjoint. -/
theorem th10 {X F I : TarskiSet.{u}} (hF : isFilter X F) (hI : isIdeal X I) :
    (∀ Y, Y ⊆ X → ¬ (Y ∈ F ∧ Y ∈ dual X F)) ∧
    (∀ Y, Y ⊆ X → ¬ (Y ∈ I ∧ Y ∈ dual X I)) := by
  constructor
  · intro Y hYX ⟨hYF, hYd⟩
    rw [th8, sep_iff] at hYd
    exact th6 hF hYX hYF hYd.2
  · intro Y hYX ⟨hYI, hYd⟩
    rw [th8, sep_iff] at hYd
    have hu := (hI.2.2.2 Y (X \ Y) hYX XBOOLE_1.th36).1 ⟨hYI, hYd.2⟩
    have hXeq : Y ∪ (X \ Y) = X := TARSKI.extensionality fun z => by
      rw [XBOOLE_0.def3, XBOOLE_0.def5]
      exact ⟨fun h => h.elim (hYX z) (fun h => h.1),
             fun hzX => Classical.em (z ∈ Y) |>.elim Or.inl (fun hny => Or.inr ⟨hzX, hny⟩)⟩
    exact hI.2.2.1 (hXeq ▸ hu)

/-- `CARD_FIL:11`: `∅ ∈ I` for any Ideal `I` of `X`. -/
theorem th11 {X I : TarskiSet.{u}} (hI : isIdeal X I) : (∅ : TarskiSet.{u}) ∈ I := by
  obtain ⟨Y, hYI⟩ := exists_mem_of_ne_empty hI.1
  have hYX : Y ⊆ X := (ZFMISC_1.def1 X Y).mp (hI.2.1 Y hYI)
  exact (hI.2.2.2 Y ∅ hYX XBOOLE_1.th2).2 ⟨hYI, XBOOLE_1.th2⟩

/-- `CARD_FIL:def 3`: `S is_multiplicative_with N` (also `F is_complete_with N`). -/
def isMultiplicativeWith (N S : TarskiSet.{u}) : Prop :=
  ∀ S1, S1 ≠ ∅ → S1 ⊆ S → CARD_1.card S1 ∈ N → SETFAM_1.meet S1 ∈ S

/-- `CARD_FIL:def 4`: `S is_additive_with N` (also `I is_complete_with N`). -/
def isAdditiveWith (N S : TarskiSet.{u}) : Prop :=
  ∀ S1, S1 ≠ ∅ → S1 ⊆ S → CARD_1.card S1 ∈ N → TARSKI.union S1 ∈ S

/-- `CARD_FIL:12`: `S is_multiplicative_with N → dual S is_additive_with N`. -/
theorem th12 {X N S : TarskiSet.{u}} (hN : CARD_1.isCardinal N)
    (_hS : SETFAM_1.isSubsetFamily S X) (hmult : isMultiplicativeWith N S) :
    isAdditiveWith N (dual X S) := by
  intro S1 hS1ne hS1sub hcard
  have hS1fam : SETFAM_1.isSubsetFamily S1 X :=
    XBOOLE_1.th1 hS1sub (SETFAM_1.complement_isSubsetFamily X S)
  have hdual_ne : dual X S1 ≠ ∅ := dual_ne_empty hS1ne hS1fam
  have hdual_sub : dual X S1 ⊆ S := by
    intro Z hZ
    obtain ⟨Y, _, hYS1, rfl⟩ := (th9 hS1fam Z).mp hZ
    have hYd := hS1sub Y hYS1
    rw [th8, sep_iff] at hYd; exact hYd.2
  have hdual_card : CARD_1.card (dual X S1) ⊆ CARD_1.card S1 := by
    obtain ⟨R, hRmem, hRcard⟩ := replace_card_le (A := S1) (fun Y => X \ Y)
    have hReq : dual X S1 = R := TARSKI.extensionality fun Z => by
      rw [th9 hS1fam, hRmem]
      exact ⟨fun ⟨Y, _, hY, hZ⟩ => ⟨Y, hY, hZ⟩,
             fun ⟨Y, hY, hZ⟩ => ⟨Y, (ZFMISC_1.def1 X Y).mp (hS1fam Y hY), hY, hZ⟩⟩
    rwa [hReq]
  have hdual_lt : CARD_1.card (dual X S1) ∈ N :=
    ord_sub_lt (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _))
      (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _))
      (CARD_1.cardinal_isOrdinal hN) hdual_card hcard
  have hmeet_in : SETFAM_1.meet (dual X S1) ∈ S := hmult (dual X S1) hdual_ne hdual_sub hdual_lt
  have hunion_sub : TARSKI.union S1 ⊆ X := by
    intro z hz
    obtain ⟨Y, hzY, hYS1⟩ := (TARSKI.def4 S1 z).mp hz
    exact (ZFMISC_1.def1 X Y).mp (hS1fam Y hYS1) z hzY
  have hdemorgan : X \ TARSKI.union S1 = SETFAM_1.meet (dual X S1) := by
    refine TARSKI.extensionality fun z => ?_
    rw [XBOOLE_0.def5, SETFAM_1.def1 hdual_ne]
    constructor
    · rintro ⟨hzX, hnu⟩ Z hZd
      obtain ⟨Y, _, hYS1, rfl⟩ := (th9 hS1fam Z).mp hZd
      exact (XBOOLE_0.def5 X Y z).mpr ⟨hzX, fun hzY => hnu ((TARSKI.def4 S1 z).mpr ⟨Y, hzY, hYS1⟩)⟩
    · intro hall
      obtain ⟨Y0, hY0⟩ := exists_mem_of_ne_empty hS1ne
      have hY0X := (ZFMISC_1.def1 X Y0).mp (hS1fam Y0 hY0)
      have hzX : z ∈ X := ((XBOOLE_0.def5 X Y0 z).mp
        (hall (X \ Y0) ((th9 hS1fam _).mpr ⟨Y0, hY0X, hY0, rfl⟩))).1
      refine ⟨hzX, fun hzu => ?_⟩
      obtain ⟨Y, hzY, hYS1⟩ := (TARSKI.def4 S1 z).mp hzu
      have hYX := (ZFMISC_1.def1 X Y).mp (hS1fam Y hYS1)
      exact ((XBOOLE_0.def5 X Y z).mp (hall (X \ Y) ((th9 hS1fam _).mpr ⟨Y, hYX, hYS1, rfl⟩))).2 hzY
  rw [th8, sep_iff, ZFMISC_1.def1]
  exact ⟨hunion_sub, hdemorgan.symm ▸ hmeet_in⟩

/-- `CARD_FIL:def 5`: `F is uniform`. -/
def isUniform (X F : TarskiSet.{u}) : Prop :=
  ∀ Y, Y ⊆ X → Y ∈ F → CARD_1.card Y = CARD_1.card X

/-- `CARD_FIL:def 6`: `F is principal`. -/
def isPrincipal (X F : TarskiSet.{u}) : Prop :=
  ∃ Y, Y ⊆ X ∧ Y ∈ F ∧ ∀ Z, Z ⊆ X → Z ∈ F → Y ⊆ Z

/-- `CARD_FIL:def 7`: `F is being_ultrafilter`. -/
def isUltrafilter (X F : TarskiSet.{u}) : Prop :=
  ∀ Y, Y ⊆ X → Y ∈ F ∨ X \ Y ∈ F

/-- `CARD_FIL:def 8`: `Extend_Filter(F, Z)`. -/
noncomputable def ExtendFilter (X F Z : TarskiSet.{u}) : TarskiSet.{u} :=
  sep (ZFMISC_1.bool X) (fun Y => ∃ Y1, Y1 ⊆ X ∧ Y1 ∈ F ∧ Y1 ∩ Z ⊆ Y)

/-- `CARD_FIL:13`. -/
theorem th13 {X F Z Z1 : TarskiSet.{u}} (hZ1 : Z1 ⊆ X) :
    Z1 ∈ ExtendFilter X F Z ↔ ∃ Z2, Z2 ⊆ X ∧ Z2 ∈ F ∧ Z2 ∩ Z ⊆ Z1 := by
  rw [ExtendFilter, sep_iff, ZFMISC_1.def1]
  exact ⟨fun h => h.2, fun h => ⟨hZ1, h⟩⟩

/-- `CARD_FIL:14`. -/
theorem th14 {X F Z : TarskiSet.{u}} (hF : isFilter X F) (hZX : Z ⊆ X)
    (hmeets : ∀ Y1, Y1 ⊆ X → Y1 ∈ F → Y1 ∩ Z ≠ ∅) :
    Z ∈ ExtendFilter X F Z ∧ isFilter X (ExtendFilter X F Z) ∧ F ⊆ ExtendFilter X F Z := by
  have hZin : Z ∈ ExtendFilter X F Z :=
    (th13 hZX).mpr ⟨X, fun _ h => h, th5 hF, fun z hz => ((XBOOLE_0.def4 X Z z).mp hz).2⟩
  have hFsub : F ⊆ ExtendFilter X F Z := fun Y hYF =>
    (th13 ((ZFMISC_1.def1 X Y).mp (hF.2.1 Y hYF))).mpr
      ⟨Y, (ZFMISC_1.def1 X Y).mp (hF.2.1 Y hYF), hYF, XBOOLE_1.th17⟩
  refine ⟨hZin, ⟨ne_empty_of_mem hZin, fun Y hY => ((sep_iff _ _ Y).mp hY).1, ?_, ?_⟩, hFsub⟩
  · intro h0
    obtain ⟨Y1, hY1X, hY1F, hsub0⟩ := (th13 XBOOLE_1.th2).mp h0
    exact hmeets Y1 hY1X hY1F (XBOOLE_1.th3 hsub0)
  · intro Y1 Y2 h1 h2
    constructor
    · rintro ⟨hy1, hy2⟩
      obtain ⟨A1, hA1X, hA1F, hA1sub⟩ := (th13 h1).mp hy1
      obtain ⟨A2, hA2X, hA2F, hA2sub⟩ := (th13 h2).mp hy2
      refine (th13 (XBOOLE_1.th1 XBOOLE_1.th17 h1)).mpr ⟨A1 ∩ A2, XBOOLE_1.th1 XBOOLE_1.th17 hA1X,
        (hF.2.2.2 A1 A2 hA1X hA2X).1 ⟨hA1F, hA2F⟩, fun z hz => ?_⟩
      have h12 := (XBOOLE_0.def4 (A1 ∩ A2) Z z).mp hz
      have ha12 := (XBOOLE_0.def4 A1 A2 z).mp h12.1
      exact (XBOOLE_0.def4 Y1 Y2 z).mpr
        ⟨hA1sub z ((XBOOLE_0.def4 A1 Z z).mpr ⟨ha12.1, h12.2⟩),
         hA2sub z ((XBOOLE_0.def4 A2 Z z).mpr ⟨ha12.2, h12.2⟩)⟩
    · rintro ⟨hy1, h12⟩
      obtain ⟨A1, hA1X, hA1F, hA1sub⟩ := (th13 h1).mp hy1
      exact (th13 h2).mpr ⟨A1, hA1X, hA1F, XBOOLE_1.th1 hA1sub h12⟩

/-- `CARD_FIL:def 9`: `Filters(X)`. -/
noncomputable def Filters (X : TarskiSet.{u}) : TarskiSet.{u} :=
  sep (ZFMISC_1.bool (ZFMISC_1.bool X)) (isFilter X)

/-- `CARD_FIL:15`: `S ∈ Filters(X) ↔ isFilter X S`. -/
theorem th15 {X S : TarskiSet.{u}} : S ∈ Filters X ↔ isFilter X S := by
  rw [Filters, sep_iff, ZFMISC_1.def1]
  exact ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩

/-- `CARD_FIL:16`: union of a non-empty `⊆`-linear family of filters is a Filter. -/
theorem th16 {X FS : TarskiSet.{u}} (hFSne : FS ≠ ∅) (hFSsub : FS ⊆ Filters X)
    (hlin : ORDINAL1.isCLinear FS) : isFilter X (TARSKI.union FS) := by
  obtain ⟨S0, hS0⟩ := exists_mem_of_ne_empty hFSne
  have hS0F := th15.mp (hFSsub S0 hS0)
  have hX_in : X ∈ TARSKI.union FS := (TARSKI.def4 FS X).mpr ⟨S0, th5 hS0F, hS0⟩
  refine ⟨ne_empty_of_mem hX_in, fun Y hY => ?_, ?_, ?_⟩
  · obtain ⟨S, hYS, hSFS⟩ := (TARSKI.def4 FS Y).mp hY
    exact (th15.mp (hFSsub S hSFS)).2.1 Y hYS
  · intro h0
    obtain ⟨S, h0S, hSFS⟩ := (TARSKI.def4 FS ∅).mp h0
    exact (th15.mp (hFSsub S hSFS)).2.2.1 h0S
  · intro Y1 Y2 h1 h2
    constructor
    · rintro ⟨hy1, hy2⟩
      obtain ⟨S1, h1S1, hS1FS⟩ := (TARSKI.def4 FS Y1).mp hy1
      obtain ⟨S2, h2S2, hS2FS⟩ := (TARSKI.def4 FS Y2).mp hy2
      rcases hlin S1 S2 hS1FS hS2FS with h12 | h21
      · have hF2 := th15.mp (hFSsub S2 hS2FS)
        exact (TARSKI.def4 FS _).mpr ⟨S2, (hF2.2.2.2 Y1 Y2 h1 h2).1 ⟨h12 Y1 h1S1, h2S2⟩, hS2FS⟩
      · have hF1 := th15.mp (hFSsub S1 hS1FS)
        exact (TARSKI.def4 FS _).mpr ⟨S1, (hF1.2.2.2 Y1 Y2 h1 h2).1 ⟨h1S1, h21 Y2 h2S2⟩, hS1FS⟩
    · rintro ⟨hy1, h12⟩
      obtain ⟨S1, h1S1, hS1FS⟩ := (TARSKI.def4 FS Y1).mp hy1
      have hF1 := th15.mp (hFSsub S1 hS1FS)
      exact (TARSKI.def4 FS Y2).mpr ⟨S1, (hF1.2.2.2 Y1 Y2 h1 h2).2 ⟨h1S1, h12⟩, hS1FS⟩

/-- `CARD_FIL:17`: Ultrafilter Lemma — every Filter extends to an ultrafilter. -/
theorem th17 {X F : TarskiSet.{u}} (hF : isFilter X F) :
    ∃ Uf, isFilter X Uf ∧ F ⊆ Uf ∧ isUltrafilter X Uf := by
  let Ext := sep (Filters X) (fun G => F ⊆ G)
  have hF_in : F ∈ Ext := (sep_iff _ _ F).mpr ⟨th15.mpr hF, fun _ h => h⟩
  obtain ⟨Uf, hUf_in, hUf_max⟩ := ORDERS_1.th65 (ne_empty_of_mem hF_in) fun Z hZsub hZlin => by
    by_cases hZ0 : Z = ∅
    · subst hZ0; exact ⟨F, hF_in, fun _ h => ((XBOOLE_0.empty_iff _).mp h).elim⟩
    · have hZF : Z ⊆ Filters X := fun G hG => ((sep_iff _ _ G).mp (hZsub G hG)).1
      have hU_filt : isFilter X (TARSKI.union Z) := th16 hZ0 hZF hZlin
      obtain ⟨G0, hG0⟩ := exists_mem_of_ne_empty hZ0
      have hF_sub_U : F ⊆ TARSKI.union Z := fun y hy =>
        (TARSKI.def4 Z y).mpr ⟨G0, ((sep_iff _ _ G0).mp (hZsub G0 hG0)).2 y hy, hG0⟩
      exact ⟨TARSKI.union Z, (sep_iff _ _ _).mpr ⟨th15.mpr hU_filt, hF_sub_U⟩,
             fun G hG y hy => (TARSKI.def4 Z y).mpr ⟨G, hy, hG⟩⟩
  have hUf_filt : isFilter X Uf := th15.mp ((sep_iff _ _ Uf).mp hUf_in).1
  have hF_sub : F ⊆ Uf := ((sep_iff _ _ Uf).mp hUf_in).2
  refine ⟨Uf, hUf_filt, hF_sub, fun Y hYX => ?_⟩
  by_cases hmeets : ∀ Y1, Y1 ⊆ X → Y1 ∈ Uf → Y1 ∩ Y ≠ ∅
  · have h14 := th14 hUf_filt hYX hmeets
    have hExt_in : ExtendFilter X Uf Y ∈ Ext :=
      (sep_iff _ _ _).mpr ⟨th15.mpr h14.2.1, XBOOLE_1.th1 hF_sub h14.2.2⟩
    have heq : ExtendFilter X Uf Y = Uf :=
      Classical.byContradiction fun hne => hUf_max _ hExt_in hne h14.2.2
    exact Or.inl (heq ▸ h14.1)
  · have hex : ∃ Y1, Y1 ⊆ X ∧ Y1 ∈ Uf ∧ Y1 ∩ Y = ∅ :=
      Classical.byContradiction fun h => hmeets fun Y1 h1 h2 h0 => h ⟨Y1, h1, h2, h0⟩
    obtain ⟨Y1, hY1X, hY1U, hdisj⟩ := hex
    have hsub : Y1 ⊆ X \ Y := fun z hz =>
      (XBOOLE_0.def5 X Y z).mpr ⟨hY1X z hz, fun hzY =>
        (XBOOLE_0.empty_iff z).mp (hdisj ▸ (XBOOLE_0.def4 Y1 Y z).mpr ⟨hz, hzY⟩)⟩
    exact Or.inr ((hUf_filt.2.2.2 Y1 (X \ Y) hY1X XBOOLE_1.th36).2 ⟨hY1U, hsub⟩)

/-- `CARD_FIL:def 10`: `Frechet_Filter(X)` (for infinite `X`). -/
noncomputable def FrechetFilter (X : TarskiSet.{u}) : TarskiSet.{u} :=
  sep (ZFMISC_1.bool X) (fun Y => CARD_1.card (X \ Y) ∈ CARD_1.card X)

/-- `CARD_FIL:def 11`: `Frechet_Ideal(X) = dual (Frechet_Filter(X))`. -/
noncomputable def FrechetIdeal (X : TarskiSet.{u}) : TarskiSet.{u} :=
  dual X (FrechetFilter X)

/-- `CARD_FIL:18`: `Y ∈ Frechet_Filter(X) ↔ card (X \ Y) ∈ card X`. -/
theorem th18 {X Y : TarskiSet.{u}} (hYX : Y ⊆ X) :
    Y ∈ FrechetFilter X ↔ CARD_1.card (X \ Y) ∈ CARD_1.card X := by
  rw [FrechetFilter, sep_iff, ZFMISC_1.def1]
  exact ⟨fun h => h.2, fun h => ⟨hYX, h⟩⟩

/-- Coherence of `Frechet_Filter(X)`: for infinite `X`, `Frechet_Filter(X)` is a Filter of `X`. -/
theorem FrechetFilter_isFilter {X : TarskiSet.{u}} (hinf : ¬ FINSET_1.isFinite X) :
    isFilter X (FrechetFilter X) := by
  have hinfC : ¬ FINSET_1.isFinite (CARD_1.card X) := fun hf =>
    hinf (equipotent_isFinite hf (WELLORD2.are_equipotent_symm (CARD_1.def2 X)))
  have hX_in : X ∈ FrechetFilter X := by
    refine (th18 (fun _ h => h)).mpr ?_
    have h0 : X \ X = ∅ := TARSKI.extensionality fun z =>
      ⟨fun hz => (((XBOOLE_0.def5 X X z).mp hz).2 ((XBOOLE_0.def5 X X z).mp hz).1).elim,
       fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩
    rw [h0, CARD_1.th27]
    exact (CARD_3.th86 CARD_1.empty_isCardinal (CARD_1.card_isCardinal X) FINSET_1.empty_isFinite hinfC).1
  refine ⟨ne_empty_of_mem hX_in, fun Y hY => ((sep_iff _ _ Y).mp hY).1, ?_, ?_⟩
  · intro h0
    have h := (th18 XBOOLE_1.th2).mp h0
    have hX0 : X \ ∅ = X := TARSKI.extensionality fun z => by
      rw [XBOOLE_0.def5]; exact ⟨fun h => h.1, fun hz => ⟨hz, (XBOOLE_0.empty_iff z).mp⟩⟩
    rw [hX0] at h
    exact ORDINAL1.not_mem_self _ h
  · intro Y1 Y2 h1 h2
    constructor
    · rintro ⟨hy1, hy2⟩
      have hc1 := (th18 h1).mp hy1
      have hc2 := (th18 h2).mp hy2
      refine (th18 (XBOOLE_1.th1 XBOOLE_1.th17 h1)).mpr ?_
      rw [sdiff_inter]
      by_cases hboth_fin : FINSET_1.isFinite (X \ Y1) ∧ FINSET_1.isFinite (X \ Y2)
      · have hufin : FINSET_1.isFinite ((X \ Y1) ∪ (X \ Y2)) :=
          FINSET_1.union_isFinite hboth_fin.1 hboth_fin.2
        have hcfin : FINSET_1.isFinite (CARD_1.card ((X \ Y1) ∪ (X \ Y2))) :=
          equipotent_isFinite hufin (CARD_1.def2 _)
        exact (CARD_3.th86 (CARD_1.card_isCardinal _) (CARD_1.card_isCardinal X) hcfin hinfC).1
      · have hcard_le : CARD_1.card ((X \ Y1) ∪ (X \ Y2)) ⊆
            CARD_2.cardAdd (CARD_1.card (X \ Y1)) (CARD_1.card (X \ Y2)) :=
          CARD_2.th34 (X \ Y1) (X \ Y2)
        have hC1 := CARD_1.card_isCardinal (X \ Y1)
        have hC2 := CARD_1.card_isCardinal (X \ Y2)
        have hsum_lt : CARD_2.cardAdd (CARD_1.card (X \ Y1)) (CARD_1.card (X \ Y2)) ∈ CARD_1.card X := by
          rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal hC1) (CARD_1.cardinal_isOrdinal hC2) with h12 | h21
          · have h2inf : ¬ FINSET_1.isFinite (CARD_1.card (X \ Y2)) := fun h2f => by
              have h1f : FINSET_1.isFinite (CARD_1.card (X \ Y1)) :=
                FINSET_1.th1 ((CARD_1.cardinal_isOrdinal hC2).1 _ h12) h2f
              exact hboth_fin ⟨equipotent_isFinite h1f (WELLORD2.are_equipotent_symm (CARD_1.def2 _)),
                               equipotent_isFinite h2f (WELLORD2.are_equipotent_symm (CARD_1.def2 _))⟩
            rw [(CARD_2.th76 hC2 hC1 h2inf (Or.inr h12)).2]; exact hc2
          · have h1inf : ¬ FINSET_1.isFinite (CARD_1.card (X \ Y1)) := fun h1f => by
              have h2f : FINSET_1.isFinite (CARD_1.card (X \ Y2)) := FINSET_1.th1 h21 h1f
              exact hboth_fin ⟨equipotent_isFinite h1f (WELLORD2.are_equipotent_symm (CARD_1.def2 _)),
                               equipotent_isFinite h2f (WELLORD2.are_equipotent_symm (CARD_1.def2 _))⟩
            rw [(CARD_2.th76 hC1 hC2 h1inf (Or.inl h21)).1]; exact hc1
        exact ord_sub_lt (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _))
          (CARD_1.cardinal_isOrdinal (CARD_2.cardAdd_isCardinal _ _))
          (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X)) hcard_le hsum_lt
    · rintro ⟨hy1, h12⟩
      refine (th18 h2).mpr (ord_sub_lt (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _))
        (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _))
        (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X))
        (CARD_1.th11 (sdiff_subset_of_subset h12)) ((th18 h1).mp hy1))

/-- `CARD_FIL:19`: `Y ∈ Frechet_Ideal(X) ↔ card Y ∈ card X`. -/
theorem th19 {X Y : TarskiSet.{u}} (hYX : Y ⊆ X) :
    Y ∈ FrechetIdeal X ↔ CARD_1.card Y ∈ CARD_1.card X := by
  rw [FrechetIdeal, th8, sep_iff, ZFMISC_1.def1, th18 XBOOLE_1.th36, sdiff_sdiff_self hYX]
  exact ⟨fun h => h.2, fun h => ⟨hYX, h⟩⟩

/-- `CARD_FIL:20`: `Frechet_Filter(X) ⊆ F → F is uniform`. -/
theorem th20 {X F : TarskiSet.{u}} (hF : isFilter X F)
    (hsub : FrechetFilter X ⊆ F) : isUniform X F := by
  intro Y hYX hYF
  refine card_antisymm (CARD_1.th11 hYX)
    (card_le_of_not_lt (CARD_1.card_isCardinal Y) (CARD_1.card_isCardinal X) fun hlt => ?_)
  have hcomp : X \ Y ∈ FrechetFilter X := by
    refine (th18 XBOOLE_1.th36).mpr ?_; rwa [sdiff_sdiff_self hYX]
  exact th6 hF hYX hYF (hsub _ hcomp)

/-- `CARD_FIL:21`: `Uf is uniform being_ultrafilter → Frechet_Filter(X) ⊆ Uf`. -/
theorem th21 {X Uf : TarskiSet.{u}} (_hF : isFilter X Uf)
    (hunif : isUniform X Uf) (hultra : isUltrafilter X Uf) :
    FrechetFilter X ⊆ Uf := by
  intro Y hY
  have hYX : Y ⊆ X := (ZFMISC_1.def1 X Y).mp ((sep_iff _ _ Y).mp hY).1
  have hlt := (th18 hYX).mp hY
  rcases hultra Y hYX with h | h
  · exact h
  · exfalso
    have heq := hunif (X \ Y) XBOOLE_1.th36 h
    rw [heq] at hlt
    exact ORDINAL1.not_mem_self _ hlt

/-- Registration: for infinite `X`, every uniform ultrafilter is non-principal. -/
theorem uniform_ultrafilter_non_principal {X F : TarskiSet.{u}} (hinf : ¬ FINSET_1.isFinite X)
    (hF : isFilter X F) (hunif : isUniform X F) (hultra : isUltrafilter X F) :
    ¬ isPrincipal X F := by
  rintro ⟨Y, hYX, hYF, hmin⟩
  have hYne : Y ≠ ∅ := fun h0 => hF.2.2.1 (h0 ▸ hYF)
  obtain ⟨y, hy⟩ := exists_mem_of_ne_empty hYne
  have hsub : FrechetFilter X ⊆ F := th21 hF hunif hultra
  have hcomp_in : X \ TARSKI.singleton y ∈ FrechetFilter X := by
    refine (th18 XBOOLE_1.th36).mpr ?_
    rw [sdiff_sdiff_self (fun z hz => (TARSKI.def1 y z).mp hz ▸ hYX y hy)]
    exact th1 y hinf
  have hYsub := hmin (X \ TARSKI.singleton y) XBOOLE_1.th36 (hsub _ hcomp_in)
  exact ((XBOOLE_0.def5 X (TARSKI.singleton y) y).mp (hYsub y hy)).2 ((TARSKI.def1 y y).mpr rfl)

/-- Registration: existence of a non-principal ultrafilter on infinite `X`. -/
theorem exists_non_principal_ultrafilter {X : TarskiSet.{u}} (hinf : ¬ FINSET_1.isFinite X) :
    ∃ Uf, isFilter X Uf ∧ ¬ isPrincipal X Uf ∧ isUltrafilter X Uf := by
  obtain ⟨Uf, hUf, hsub, hultra⟩ := th17 (FrechetFilter_isFilter hinf)
  exact ⟨Uf, hUf, uniform_ultrafilter_non_principal hinf hUf (th20 hUf hsub) hultra, hultra⟩

/-- `CARD_FIL:22`: for an ultrafilter `F`, `Y ∈ F ↔ Y ∉ dual F`. -/
theorem th22 {X F Y : TarskiSet.{u}} (hF : isFilter X F) (hultra : isUltrafilter X F)
    (hYX : Y ⊆ X) : Y ∈ F ↔ Y ∉ dual X F := by
  constructor
  · intro hYF hYd; exact (th10 hF (dual_isIdeal hF)).1 Y hYX ⟨hYF, hYd⟩
  · intro hnYd
    rcases hultra Y hYX with h | h
    · exact h
    · exfalso; exact hnYd (by rw [th8, sep_iff, ZFMISC_1.def1]; exact ⟨hYX, h⟩)

/-- `CARD_FIL:23`: non-principal `card X`-complete ultrafilter is uniform. -/
theorem th23 {X F : TarskiSet.{u}} (hF : isFilter X F) (hnp : ¬ isPrincipal X F)
    (hultra : isUltrafilter X F) (hcomp : isMultiplicativeWith (CARD_1.card X) F) :
    isUniform X F := by
  have hsingle_notin : ∀ x, x ∈ X → TARSKI.singleton x ∉ F := by
    intro x hx hxin
    refine hnp ⟨TARSKI.singleton x, fun z hz => (TARSKI.def1 x z).mp hz ▸ hx, hxin, fun Z hZX hZF => ?_⟩
    intro z hz; rw [(TARSKI.def1 x z).mp hz]
    have hint := (hF.2.2.2 (TARSKI.singleton x) Z (fun w hw => (TARSKI.def1 x w).mp hw ▸ hx) hZX).1 ⟨hxin, hZF⟩
    have hne : TARSKI.singleton x ∩ Z ≠ ∅ := fun h0 => hF.2.2.1 (h0 ▸ hint)
    obtain ⟨w, hw⟩ := exists_mem_of_ne_empty hne
    obtain ⟨hw1, hw2⟩ := (XBOOLE_0.def4 _ Z w).mp hw
    rwa [← (TARSKI.def1 x w).mp hw1]
  have hIadd : isAdditiveWith (CARD_1.card X) (dual X F) :=
    th12 (CARD_1.card_isCardinal X) hF.2.1 hcomp
  refine th20 hF fun Y hY => ?_
  have hYX : Y ⊆ X := (ZFMISC_1.def1 X Y).mp ((sep_iff _ _ Y).mp hY).1
  have hlt := (th18 hYX).mp hY
  by_cases hcomp0 : X \ Y = ∅
  · have hYe : Y = X := card_antisymm hYX (fun z hz => Classical.byContradiction fun hny =>
      (XBOOLE_0.empty_iff z).mp (hcomp0 ▸ (XBOOLE_0.def5 X Y z).mpr ⟨hz, hny⟩))
    rw [hYe]; exact th5 hF
  · obtain ⟨S1, hS1mem, hS1card⟩ := replace_card_le (A := X \ Y) TARSKI.singleton
    have hS1ne : S1 ≠ ∅ := by
      obtain ⟨x, hx⟩ := exists_mem_of_ne_empty hcomp0
      exact ne_empty_of_mem ((hS1mem _).mpr ⟨x, hx, rfl⟩)
    have hS1sub : S1 ⊆ dual X F := by
      intro Z hZ
      obtain ⟨x, hx, rfl⟩ := (hS1mem Z).mp hZ
      have hxX : x ∈ X := ((XBOOLE_0.def5 X Y x).mp hx).1
      have hsX : TARSKI.singleton x ⊆ X := fun z hz => (TARSKI.def1 x z).mp hz ▸ hxX
      exact Classical.byContradiction fun hnd => hsingle_notin x hxX ((th22 hF hultra hsX).mpr hnd)
    have hS1lt : CARD_1.card S1 ∈ CARD_1.card X :=
      ord_sub_lt (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _))
        (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _))
        (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X)) hS1card hlt
    have hunion_eq : TARSKI.union S1 = X \ Y := by
      refine TARSKI.extensionality fun z => ?_
      rw [TARSKI.def4]
      constructor
      · rintro ⟨Z, hzZ, hZS1⟩
        obtain ⟨x, hx, rfl⟩ := (hS1mem Z).mp hZS1
        rwa [(TARSKI.def1 x z).mp hzZ]
      · intro hz; exact ⟨TARSKI.singleton z, (TARSKI.def1 z z).mpr rfl, (hS1mem _).mpr ⟨z, hz, rfl⟩⟩
    have hcomp_dual : X \ Y ∈ dual X F := hunion_eq ▸ hIadd S1 hS1ne hS1sub hS1lt
    rw [th8, sep_iff, sdiff_sdiff_self hYX] at hcomp_dual
    exact hcomp_dual.2

-- ============================================================================
-- Section 2: Inaccessible, strong limit, and measurable cardinals (th24–th33)
-- ============================================================================

/-- `CARD_FIL:24`: `nextcard N ⊆ exp(2, N)`. -/
theorem th24 {N : TarskiSet.{u}} (hN : CARD_1.isCardinal N) :
    CARD_1.nextcard N ⊆ CARD_2.cardExp CARD_1.num2 N := by
  have h14 := CARD_1.th14 N
  rw [CARD_1.card_of_cardinal hN, ← CARD_2.th31 N, CARD_1.card_of_cardinal hN] at h14
  exact (CARD_3.th90 hN (CARD_2.cardExp_isCardinal CARD_1.num2 N)).mp h14

/-- `CARD_FIL:def 12`: `GCH` (Generalized Continuum Hypothesis). -/
def GCH.{u} : Prop :=
  ∀ N : TarskiSet.{u}, CARD_5.isAleph N → CARD_1.nextcard N = CARD_2.cardExp CARD_1.num2 N

/-- `CARD_FIL:def 13`: `M is inaccessible`. -/
def isInaccessible (M : TarskiSet.{u}) : Prop :=
  CARD_5.isRegular M ∧ CARD_1.isLimitCardinal M

/-- `CARD_FIL:25`: `omega` is inaccessible. -/
theorem th25 : isInaccessible (ORDINAL1.omega : TarskiSet.{u}) :=
  ⟨CARD_5.th22, CARD_1.omega_isLimitCardinal⟩

/-- `CARD_FIL:def 14`: `M is strong_limit`. -/
def isStrongLimit (M : TarskiSet.{u}) : Prop :=
  ∀ N, CARD_1.isCardinal N → N ∈ M → CARD_2.cardExp CARD_1.num2 N ∈ M

/-- `CARD_FIL:26`: `omega` is strong_limit. -/
theorem th26 : isStrongLimit (ORDINAL1.omega : TarskiSet.{u}) := by
  intro N hN hNom
  have hNfin : FINSET_1.isFinite N := mem_omega_isFinite hNom
  have hbfin : FINSET_1.isFinite (ZFMISC_1.bool N) := FINSET_1.bool_isFinite hNfin
  have hexp_fin : FINSET_1.isFinite (CARD_2.cardExp CARD_1.num2 N) := by
    rw [← CARD_1.card_of_cardinal hN, CARD_2.th31 N]
    exact equipotent_isFinite hbfin (CARD_1.def2 _)
  exact (CARD_3.th86 (CARD_2.cardExp_isCardinal _ _) omega_isAleph.1 hexp_fin omega_isAleph.2).1

/-- `CARD_FIL:27`: `M is strong_limit → M is limit_cardinal`. -/
theorem th27 {M : TarskiSet.{u}} (_hM : CARD_5.isAleph M) (hsl : isStrongLimit M) :
    CARD_1.isLimitCardinal M := by
  rintro ⟨N, hN, rfl⟩
  have hNin : N ∈ CARD_1.nextcard N :=
    (CARD_3.th90 hN (CARD_1.nextcard_isCardinal N)).mpr (fun _ hx => hx)
  have hexp_in := hsl N hN hNin
  exact ORDINAL1.not_mem_self _ (th24 hN _ hexp_in)

/-- `CARD_FIL:28`: `GCH → (M is limit_cardinal → M is strong_limit)`. -/
theorem th28 (hgch : GCH.{u}) {M : TarskiSet.{u}} (hM : CARD_5.isAleph M)
    (hlim : CARD_1.isLimitCardinal M) : isStrongLimit M := by
  intro N hN hNM
  by_cases hNfin : FINSET_1.isFinite N
  · have hbfin : FINSET_1.isFinite (ZFMISC_1.bool N) := FINSET_1.bool_isFinite hNfin
    have hexp_fin : FINSET_1.isFinite (CARD_2.cardExp CARD_1.num2 N) := by
      rw [← CARD_1.card_of_cardinal hN, CARD_2.th31 N]
      exact equipotent_isFinite hbfin (CARD_1.def2 _)
    exact (CARD_3.th86 (CARD_2.cardExp_isCardinal _ _) hM.1 hexp_fin hM.2).1
  · have hNaleph : CARD_5.isAleph N := ⟨hN, hNfin⟩
    rw [← hgch N hNaleph]
    have hle : CARD_1.nextcard N ⊆ M := (CARD_3.th90 hN hM.1).mp hNM
    have hne : CARD_1.nextcard N ≠ M := fun heq => hlim ⟨N, hN, heq.symm⟩
    exact card_lt_of_not_le (CARD_1.nextcard_isCardinal N) hM.1 fun hge => hne (card_antisymm hle hge)

/-- `CARD_FIL:def 15`: `M is strongly_inaccessible`. -/
def isStronglyInaccessible (M : TarskiSet.{u}) : Prop :=
  CARD_5.isRegular M ∧ isStrongLimit M

/-- `CARD_FIL:29`: `omega` is strongly_inaccessible. -/
theorem th29 : isStronglyInaccessible (ORDINAL1.omega : TarskiSet.{u}) :=
  ⟨CARD_5.th22, th26⟩

/-- `CARD_FIL:30`: `M is strongly_inaccessible → M is inaccessible`. -/
theorem th30 {M : TarskiSet.{u}} (hM : CARD_5.isAleph M) (hsi : isStronglyInaccessible M) :
    isInaccessible M := ⟨hsi.1, th27 hM hsi.2⟩

/-- `CARD_FIL:31`: `GCH → (M is inaccessible → M is strongly_inaccessible)`. -/
theorem th31 (hgch : GCH.{u}) {M : TarskiSet.{u}} (hM : CARD_5.isAleph M)
    (hin : isInaccessible M) : isStronglyInaccessible M :=
  ⟨hin.1, th28 hgch hM hin.2⟩

/-- `CARD_FIL:def 16`: `M is measurable`. -/
def isMeasurable (M : TarskiSet.{u}) : Prop :=
  ∃ Uf, isFilter M Uf ∧ isMultiplicativeWith M Uf ∧ ¬ isPrincipal M Uf ∧ isUltrafilter M Uf

/-- `CARD_FIL:32`: for a limit ordinal `A` and `X ⊆ A`, `sup X = A → union X = A`. -/
theorem th32 {A X : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) (hAlim : ORDINAL1.isLimitOrdinal A)
    (hXA : X ⊆ A) (hsup : ORDINAL2.sup X = A) : TARSKI.union X = A := by
  refine TARSKI.extensionality fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨B, hzB, hBX⟩ := (TARSKI.def4 X z).mp hz
    exact hA.1 B (hXA B hBX) z hzB
  · have hsucc_in : ORDINAL1.succ z ∈ A := (ORDINAL1.th28 hA).mp hAlim z hz
    have hsuccO := ORDINAL1.th13 hA hsucc_in
    rw [← hsup] at hsucc_in
    obtain ⟨B, _, hBX, hle⟩ := ORDINAL2.th21 hsuccO hsucc_in
    have hz_in_succ : z ∈ ORDINAL1.succ z := (XBOOLE_0.def3 _ _ z).mpr (Or.inr ((TARSKI.def1 z z).mpr rfl))
    exact (TARSKI.def4 X z).mpr ⟨B, hle z hz_in_succ, hBX⟩

/-- `CARD_FIL:33`: every measurable cardinal is regular. -/
theorem th33 {M : TarskiSet.{u}} (hM : CARD_5.isAleph M) (hmeas : isMeasurable M) :
    CARD_5.isRegular M := by
  obtain ⟨Uf, hUf, hcomp, hnp, hultra⟩ := hmeas
  have hunif : isUniform M Uf :=
    th23 hUf hnp hultra (by rwa [CARD_1.card_of_cardinal hM.1])
  have hIadd : isAdditiveWith M (dual M Uf) := th12 hM.1 hUf.2.1 hcomp
  have hMO := CARD_1.cardinal_isOrdinal hM.1
  have hcf_le : CARD_5.cf M ⊆ M := CARD_5.cf_subset hM.1
  refine Classical.byContradiction fun hnotreg => ?_
  have hcf_lt : CARD_5.cf M ∈ M :=
    card_lt_of_not_le (CARD_5.cf_isCardinal hM.1) hM.1 fun hge => hnotreg (card_antisymm hcf_le hge)
  obtain ⟨f, hff, hfdom, hfrng, _, hfsup⟩ := (CARD_5.def1 hM.1).1
  let X := RELAT_1.rng f
  have hXM : X ⊆ M := hfrng
  have hXcard : CARD_1.card X ⊆ CARD_5.cf M := by
    rw [← CARD_1.card_of_cardinal (CARD_5.cf_isCardinal hM.1), ← hfdom]
    exact card_rng_le_dom hff.1.1
  have hXcard_lt : CARD_1.card X ∈ M :=
    ord_sub_lt (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X))
      (CARD_1.cardinal_isOrdinal (CARD_5.cf_isCardinal hM.1)) hMO hXcard hcf_lt
  have hMlim : ORDINAL1.isLimitOrdinal M := inf_card_isLimitOrdinal hM
  have hXunion : TARSKI.union X = M := th32 hMO hMlim hXM hfsup.symm
  have hXne : X ≠ ∅ := fun h0 => aleph_ne_empty hM (by rw [← hXunion, h0, ZFMISC_1.th2])
  have hXsub_dual : X ⊆ dual M Uf := by
    intro A hAX
    have hAM : A ⊆ M := hMO.1 A (hXM A hAX)
    have hAcard_lt : CARD_1.card A ∈ CARD_1.card M := by
      rw [CARD_1.card_of_cardinal hM.1]
      exact ord_sub_lt (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal A))
        (ORDINAL1.th13 hMO (hXM A hAX)) hMO (CARD_1.th8 (ORDINAL1.th13 hMO (hXM A hAX))) (hXM A hAX)
    have hA_notUf : A ∉ Uf := fun hAU =>
      ORDINAL1.not_mem_self _ (hunif A hAM hAU ▸ hAcard_lt)
    exact Classical.byContradiction fun hnd => hA_notUf ((th22 hUf hultra hAM).mpr hnd)
  have hM_in_dual : M ∈ dual M Uf := hXunion ▸ hIadd X hXne hXsub_dual hXcard_lt
  exact (dual_isIdeal hUf).2.2.1 hM_in_dual

-- ============================================================================
-- Section 3: Successor cardinals, Ulam matrices, and Ulam's Theorem (th34–th41)
-- ============================================================================

/-- Registration: `nextcard M` is non limit_cardinal. -/
theorem nextcard_non_limit {M : TarskiSet.{u}} (hM : CARD_1.isCardinal M) :
    ¬ CARD_1.isLimitCardinal (CARD_1.nextcard M) :=
  fun hlim => hlim ⟨M, hM, rfl⟩

/-- Registration: non-limit Alephs are regular. -/
theorem non_limit_aleph_isRegular {M : TarskiSet.{u}} (hM : CARD_5.isAleph M)
    (hnl : ¬ CARD_1.isLimitCardinal M) : CARD_5.isRegular M :=
  Classical.byContradiction fun hnr =>
    hnl (CARD_5.th28 hM (card_lt_of_not_le (CARD_5.cf_isCardinal hM.1) hM.1
      fun hge => hnr (card_antisymm (CARD_5.cf_subset hM.1) hge)))

/-- `CARD_FIL:def 17`: `predecessor M` for a non-limit cardinal `M`. -/
noncomputable def predecessor (M : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ∃ N, CARD_1.isCardinal N ∧ M = CARD_1.nextcard N then Classical.choose h else ∅

theorem predecessor_spec {M : TarskiSet.{u}} (_hM : CARD_1.isCardinal M)
    (hnl : ¬ CARD_1.isLimitCardinal M) :
    CARD_1.isCardinal (predecessor M) ∧ M = CARD_1.nextcard (predecessor M) := by
  have hex : ∃ N, CARD_1.isCardinal N ∧ M = CARD_1.nextcard N :=
    Classical.byContradiction fun h => hnl h
  simpa [predecessor, dite_eq_left hex] using Classical.choose_spec hex

theorem predecessor_isAleph {M : TarskiSet.{u}} (hM : CARD_5.isAleph M)
    (hnl : ¬ CARD_1.isLimitCardinal M) : CARD_5.isAleph (predecessor M) := by
  obtain ⟨hNc, hMeq⟩ := predecessor_spec hM.1 hnl
  refine ⟨hNc, fun hNfin => hM.2 ?_⟩
  have hNlt_om : predecessor M ∈ (ORDINAL1.omega : TarskiSet.{u}) :=
    (CARD_3.th86 hNc omega_isAleph.1 hNfin omega_isAleph.2).1
  have hM_le_om : M ⊆ (ORDINAL1.omega : TarskiSet.{u}) :=
    hMeq ▸ (CARD_3.th90 hNc omega_isAleph.1).mp hNlt_om
  have hM_ne_om : M ≠ (ORDINAL1.omega : TarskiSet.{u}) := fun h =>
    CARD_1.omega_isLimitCardinal (h ▸ ⟨predecessor M, hNc, hMeq⟩)
  have hM_lt_om : M ∈ (ORDINAL1.omega : TarskiSet.{u}) :=
    card_lt_of_not_le hM.1 omega_isAleph.1 fun hge => hM_ne_om (card_antisymm hM_le_om hge)
  exact mem_omega_isFinite hM_lt_om

/-- `CARD_FIL` mode `Inf_Matrix of N, M` (function `N × M → bool M`). -/
def isInfMatrix (N M T : TarskiSet.{u}) : Prop :=
  FUNCT_1.isFunction T ∧ RELAT_1.dom T = ZFMISC_1.product N M ∧ RELAT_1.rng T ⊆ ZFMISC_1.bool M

/-- `CARD_FIL:def 18`: `T is_Ulam_Matrix_of M` (where `N = predecessor M`). -/
def isUlamMatrixOf (M T : TarskiSet.{u}) : Prop :=
  let N := predecessor M
  isInfMatrix N M T ∧
  (∀ n k1 k2, n ∈ N → k1 ∈ M → k2 ∈ M → k1 ≠ k2 →
    FUNCT_1.apply T (pair n k1) ∩ FUNCT_1.apply T (pair n k2) = ∅) ∧
  (∀ k n1 n2, k ∈ M → n1 ∈ N → n2 ∈ N → n1 ≠ n2 →
    FUNCT_1.apply T (pair n1 k) ∩ FUNCT_1.apply T (pair n2 k) = ∅) ∧
  (∀ n, n ∈ N → ∃ U, (∀ z, z ∈ U ↔ ∃ k, k ∈ M ∧ z ∈ FUNCT_1.apply T (pair n k)) ∧
    CARD_1.card (M \ U) ⊆ N) ∧
  (∀ k, k ∈ M → ∃ U, (∀ z, z ∈ U ↔ ∃ n, n ∈ N ∧ z ∈ FUNCT_1.apply T (pair n k)) ∧
    CARD_1.card (M \ U) ⊆ N)

/-- `CARD_FIL:34`: every non-limit Aleph `M` has an Ulam matrix. -/
theorem th34 {M : TarskiSet.{u}} (hM : CARD_5.isAleph M) (hnl : ¬ CARD_1.isLimitCardinal M) :
    ∃ T, isUlamMatrixOf M T := by
  let N := predecessor M
  have hNaleph : CARD_5.isAleph N := predecessor_isAleph hM hnl
  have hNc : CARD_1.isCardinal N := hNaleph.1
  have hMeq : M = CARD_1.nextcard N := (predecessor_spec hM.1 hnl).2
  have hMO : ORDINAL1.isOrdinal M := CARD_1.cardinal_isOrdinal hM.1
  have hNO : ORDINAL1.isOrdinal N := CARD_1.cardinal_isOrdinal hNc
  have hbij : ∀ α, α ∈ M \ N →
      ∃ f, FUNCT_1.isFunction f ∧ FUNCT_1.isOneToOne f ∧ RELAT_1.dom f = N ∧ RELAT_1.rng f = α := by
    intro α hα
    have hαM : α ∈ M := ((XBOOLE_0.def5 M N α).mp hα).1
    have hαnN : α ∉ N := ((XBOOLE_0.def5 M N α).mp hα).2
    have hαO : ORDINAL1.isOrdinal α := ORDINAL1.th13 hMO hαM
    have hN_le_α : N ⊆ α := (ord_lt_or_ge hαO hNO).resolve_left hαnN
    have hcard_ge : N ⊆ CARD_1.card α := by
      rw [← CARD_1.card_of_cardinal hNc]; exact CARD_1.th11 hN_le_α
    have hcard_lt_M : CARD_1.card α ∈ M :=
      ord_sub_lt (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal α)) hαO hMO
        (CARD_1.th8 hαO) hαM
    have hcard_le : CARD_1.card α ⊆ N := by
      rw [hMeq] at hcard_lt_M
      exact card_le_of_not_lt hNc (CARD_1.card_isCardinal α) fun hlt =>
        ORDINAL1.not_mem_self (CARD_1.nextcard N)
          (ord_sub_lt (CARD_1.cardinal_isOrdinal (CARD_1.nextcard_isCardinal N))
            (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal α))
            (CARD_1.cardinal_isOrdinal (CARD_1.nextcard_isCardinal N))
            ((CARD_3.th90 hNc (CARD_1.card_isCardinal α)).mp hlt) hcard_lt_M)
    have heq : CARD_1.card α = N := card_antisymm hcard_le hcard_ge
    have hequip : TARSKI.are_equipotent N α :=
      WELLORD2.are_equipotent_symm ((CARD_1.card_eq_iff hNc).mp heq)
    exact (WELLORD2.are_equipotent_fun N α).mp hequip
  let h : TarskiSet.{u} → TarskiSet.{u} := fun α =>
    if hα : α ∈ M \ N then Classical.choose (hbij α hα) else ∅
  have hspec : ∀ α (hα : α ∈ M \ N),
      FUNCT_1.isFunction (h α) ∧ FUNCT_1.isOneToOne (h α) ∧
      RELAT_1.dom (h α) = N ∧ RELAT_1.rng (h α) = α := by
    intro α hα; simp only [h, dite_eq_left hα]; exact Classical.choose_spec (hbij α hα)
  let cell : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun n k =>
    sep (M \ N) (fun α => FUNCT_1.apply (h α) n = k)
  obtain ⟨T, hTf, hTdom, hTapp⟩ :=
    FUNCT_1.sch_Lambda (ZFMISC_1.product N M) (fun p => cell (XTUPLE_0.fst p) (XTUPLE_0.snd p))
  have hTval : ∀ n k, n ∈ N → k ∈ M → FUNCT_1.apply T (pair n k) = cell n k := by
    intro n k hn hk
    have hp : pair n k ∈ ZFMISC_1.product N M := (ZFMISC_1.lm17).mpr ⟨hn, hk⟩
    rw [hTapp (pair n k) hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  refine ⟨T, ⟨hTf, hTdom, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [FUNCT_1.def3 hTf.2, hTdom] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    rw [hTapp p hp, ZFMISC_1.def1]
    exact fun α hα => ((XBOOLE_0.def5 M N α).mp ((sep_iff _ _ α).mp hα).1).1
  · intro n k1 k2 hn hk1 hk2 hne
    rw [hTval n k1 hn hk1, hTval n k2 hn hk2]
    refine TARSKI.extensionality fun α => ⟨fun hα => ?_, fun hα => ((XBOOLE_0.empty_iff α).mp hα).elim⟩
    obtain ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ α).mp hα
    exact (hne (((sep_iff _ _ α).mp h1).2.symm.trans ((sep_iff _ _ α).mp h2).2)).elim
  · intro k n1 n2 hk hn1 hn2 hne
    rw [hTval n1 k hn1 hk, hTval n2 k hn2 hk]
    refine TARSKI.extensionality fun α => ⟨fun hα => ?_, fun hα => ((XBOOLE_0.empty_iff α).mp hα).elim⟩
    obtain ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ α).mp hα
    have hαMN := ((sep_iff _ _ α).mp h1).1
    obtain ⟨hff, hfo, hdom, _⟩ := hspec α hαMN
    have heq := ((sep_iff _ _ α).mp h1).2.trans ((sep_iff _ _ α).mp h2).2.symm
    exact (hne (hfo n1 n2 (hdom.symm ▸ hn1) (hdom.symm ▸ hn2) heq)).elim
  · intro n hn
    refine ⟨M \ N, fun α => ?_, ?_⟩
    · constructor
      · intro hα
        obtain ⟨hff, _, hdom, hrng⟩ := hspec α hα
        have hk_in_α : FUNCT_1.apply (h α) n ∈ α := by
          have hn' : n ∈ RELAT_1.dom (h α) := by rw [hdom]; exact hn
          have hmem : FUNCT_1.apply (h α) n ∈ RELAT_1.rng (h α) := (FUNCT_1.def3 hff.2).mpr ⟨n, hn', rfl⟩
          rwa [hrng] at hmem
        have hαM : α ∈ M := ((XBOOLE_0.def5 M N α).mp hα).1
        have hkM : FUNCT_1.apply (h α) n ∈ M := hMO.1 α hαM _ hk_in_α
        refine ⟨FUNCT_1.apply (h α) n, hkM, ?_⟩
        rw [hTval n _ hn hkM]
        exact (sep_iff _ _ α).mpr ⟨hα, rfl⟩
      · rintro ⟨k, hkM, hα⟩
        rw [hTval n k hn hkM] at hα
        exact ((sep_iff _ _ α).mp hα).1
    · have hsub : M \ (M \ N) ⊆ N := fun z hz =>
        Classical.byContradiction fun hnz =>
          ((XBOOLE_0.def5 M (M \ N) z).mp hz).2
            ((XBOOLE_0.def5 M N z).mpr ⟨((XBOOLE_0.def5 M (M \ N) z).mp hz).1, hnz⟩)
      have hc := CARD_1.th11 hsub
      rwa [CARD_1.card_of_cardinal hNc] at hc
  · intro k hk
    let U := sep M (fun α => ∃ n, n ∈ N ∧ α ∈ FUNCT_1.apply T (pair n k))
    refine ⟨U, fun α => ?_, ?_⟩
    · rw [sep_iff]
      constructor
      · exact fun h => h.2
      · rintro ⟨n, hn, hα⟩
        rw [hTval n k hn hk] at hα
        exact ⟨((XBOOLE_0.def5 M N α).mp ((sep_iff _ _ α).mp hα).1).1, ⟨n, hn, by rwa [hTval n k hn hk]⟩⟩
    · have hsub : M \ U ⊆ N ∪ ORDINAL1.succ k := by
        intro α hα
        obtain ⟨hαM, hαnU⟩ := (XBOOLE_0.def5 M U α).mp hα
        by_cases hαN : α ∈ N
        · exact (XBOOLE_0.def3 _ _ α).mpr (Or.inl hαN)
        · have hαMN : α ∈ M \ N := (XBOOLE_0.def5 M N α).mpr ⟨hαM, hαN⟩
          have hαO := ORDINAL1.th13 hMO hαM
          have hkO := ORDINAL1.th13 hMO hk
          rcases ORDINAL1.th14 hkO hαO with hlt | heq | hgt
          · exfalso
            obtain ⟨hff, _, hdom, hrng⟩ := hspec α hαMN
            obtain ⟨n, hn, hfn⟩ := (FUNCT_1.def3 hff.2).mp (hrng.symm ▸ hlt)
            rw [hdom] at hn
            refine hαnU ((sep_iff _ _ α).mpr ⟨hαM, n, hn, ?_⟩)
            rw [hTval n k hn hk]
            exact (sep_iff _ _ α).mpr ⟨hαMN, hfn.symm⟩
          · exact (XBOOLE_0.def3 _ _ α).mpr (Or.inr ((XBOOLE_0.def3 _ _ α).mpr (Or.inr ((TARSKI.def1 k α).mpr heq.symm))))
          · exact (XBOOLE_0.def3 _ _ α).mpr (Or.inr ((XBOOLE_0.def3 _ _ α).mpr (Or.inl hgt)))
      have hsucc_lt_M : ORDINAL1.succ k ∈ M :=
        (ORDINAL1.th28 hMO).mp (inf_card_isLimitOrdinal hM) k hk
      have hcard_succ_le : CARD_1.card (ORDINAL1.succ k) ⊆ N := by
        have hlt : CARD_1.card (ORDINAL1.succ k) ∈ M :=
          ord_sub_lt (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _))
            (ORDINAL1.th13 hMO hsucc_lt_M) hMO (CARD_1.th8 (ORDINAL1.th13 hMO hsucc_lt_M)) hsucc_lt_M
        rw [hMeq] at hlt
        exact card_le_of_not_lt hNc (CARD_1.card_isCardinal _) fun h =>
          ORDINAL1.not_mem_self _ (ord_sub_lt (CARD_1.cardinal_isOrdinal (CARD_1.nextcard_isCardinal N))
            (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _))
            (CARD_1.cardinal_isOrdinal (CARD_1.nextcard_isCardinal N))
            ((CARD_3.th90 hNc (CARD_1.card_isCardinal _)).mp h) hlt)
      have hsum_eq : CARD_2.cardAdd (CARD_1.card N) (CARD_1.card (ORDINAL1.succ k)) = N := by
        rw [CARD_1.card_of_cardinal hNc]
        exact (CARD_2.th76 hNc (CARD_1.card_isCardinal _) hNaleph.2 (Or.inl hcard_succ_le)).1
      have h1 := CARD_1.th11 hsub
      have h2 := CARD_2.th34 N (ORDINAL1.succ k)
      rw [hsum_eq] at h2
      exact XBOOLE_1.th1 h1 h2

/-- `CARD_FIL:35`: for a non-limit Aleph `M` and `M`-complete ideal `I ⊇ Frechet_Ideal(M)`,
there exists a family `S` of `M` pairwise-disjoint subsets of `M` none of which lies in `I`. -/
theorem th35 {M I : TarskiSet.{u}} (hM : CARD_5.isAleph M) (hnl : ¬ CARD_1.isLimitCardinal M)
    (hI : isIdeal M I) (hIcomp : isAdditiveWith M I) (hFI : FrechetIdeal M ⊆ I) :
    ∃ S, SETFAM_1.isSubsetFamily S M ∧ CARD_1.card S = M ∧
      (∀ X1, X1 ∈ S → X1 ∉ I) ∧
      (∀ X1 X2, X1 ∈ S → X2 ∈ S → X1 ≠ X2 → X1 ∩ X2 = ∅) := by
  let N := predecessor M
  have hNaleph : CARD_5.isAleph N := predecessor_isAleph hM hnl
  have hNc : CARD_1.isCardinal N := hNaleph.1
  have hMeq : M = CARD_1.nextcard N := (predecessor_spec hM.1 hnl).2
  have hNM : N ∈ M := hMeq ▸ (CARD_3.th90 hNc (CARD_1.nextcard_isCardinal N)).mpr (fun _ h => h)
  have hMO := CARD_1.cardinal_isOrdinal hM.1
  obtain ⟨T, ⟨hTf, hTdom, hTrng⟩, hrow_disj, _, _, hcol_cov⟩ := th34 hM hnl
  have hT_sub_M : ∀ n k, n ∈ N → k ∈ M → FUNCT_1.apply T (pair n k) ⊆ M := fun n k hn hk =>
    (ZFMISC_1.def1 M _).mp (hTrng _ ((FUNCT_1.def3 hTf.2).mpr ⟨pair n k, hTdom.symm ▸ (ZFMISC_1.lm17).mpr ⟨hn, hk⟩, rfl⟩))
  have hex_n : ∀ k, k ∈ M → ∃ n, n ∈ N ∧ FUNCT_1.apply T (pair n k) ∉ I := by
    intro k hk
    refine Classical.byContradiction fun h => ?_
    obtain ⟨U, hUmem, hUcard⟩ := hcol_cov k hk
    have hUsub : U ⊆ M := fun z hz => by
      obtain ⟨n, hn, hzn⟩ := (hUmem z).mp hz
      exact hT_sub_M n k hn hk z hzn
    have hcomp_lt : CARD_1.card (M \ U) ∈ CARD_1.card M := by
      rw [CARD_1.card_of_cardinal hM.1]
      exact ord_sub_lt (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _))
        (CARD_1.cardinal_isOrdinal hNc) hMO hUcard hNM
    have hcomp_in_I : M \ U ∈ I := hFI _ ((th19 XBOOLE_1.th36).mpr hcomp_lt)
    obtain ⟨R, hRmem, hRcard⟩ := replace_card_le (A := N) (fun n => FUNCT_1.apply T (pair n k))
    have hRne : R ≠ ∅ := by
      obtain ⟨n0, hn0⟩ := exists_mem_of_ne_empty (aleph_ne_empty hNaleph)
      exact ne_empty_of_mem ((hRmem _).mpr ⟨n0, hn0, rfl⟩)
    have hRsub : R ⊆ I := by
      intro Z hZ
      obtain ⟨n, hn, rfl⟩ := (hRmem Z).mp hZ
      exact Classical.byContradiction fun hni => h ⟨n, hn, hni⟩
    have hRlt : CARD_1.card R ∈ M :=
      ord_sub_lt (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal R))
        (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal N)) hMO hRcard (by rwa [CARD_1.card_of_cardinal hNc])
    have hUeq : U = TARSKI.union R := TARSKI.extensionality fun z => by
      rw [hUmem, TARSKI.def4]
      exact ⟨fun ⟨n, hn, hz⟩ => ⟨FUNCT_1.apply T (pair n k), hz, (hRmem _).mpr ⟨n, hn, rfl⟩⟩,
             fun ⟨Z, hzZ, hZR⟩ => by obtain ⟨n, hn, rfl⟩ := (hRmem Z).mp hZR; exact ⟨n, hn, hzZ⟩⟩
    have hU_in_I : U ∈ I := hUeq.symm ▸ hIcomp R hRne hRsub hRlt
    have hMeq_u : M = (M \ U) ∪ U := TARSKI.extensionality fun z => by
      rw [XBOOLE_0.def3, XBOOLE_0.def5]
      exact ⟨fun hzM => Classical.em (z ∈ U) |>.elim Or.inr (fun hnu => Or.inl ⟨hzM, hnu⟩),
             fun h => h.elim (fun h1 => h1.1) (hUsub z)⟩
    exact hI.2.2.1 (hMeq_u.symm ▸ (hI.2.2.2 (M \ U) U XBOOLE_1.th36 hUsub).1 ⟨hcomp_in_I, hU_in_I⟩)
  let fiber : TarskiSet.{u} → TarskiSet.{u} := fun n =>
    sep M (fun k => FUNCT_1.apply T (pair n k) ∉ I)
  have hex_n0 : ∃ n0, n0 ∈ N ∧ CARD_1.card (fiber n0) = M := by
    refine Classical.byContradiction fun h => ?_
    have hfib_le : ∀ n, n ∈ N → CARD_1.card (fiber n) ⊆ N := by
      intro n hn
      have hne : CARD_1.card (fiber n) ≠ M := fun heq => h ⟨n, hn, heq⟩
      have hle_M : CARD_1.card (fiber n) ⊆ M :=
        CARD_1.card_of_cardinal hM.1 ▸ CARD_1.th11 (fun k hk => ((sep_iff M _ k).mp hk).1)
      have hlt_M : CARD_1.card (fiber n) ∈ M :=
        card_lt_of_not_le (CARD_1.card_isCardinal _) hM.1 fun hge => hne (card_antisymm hle_M hge)
      rw [hMeq] at hlt_M
      exact card_le_of_not_lt hNc (CARD_1.card_isCardinal _) fun hlt =>
        ORDINAL1.not_mem_self _ (ord_sub_lt (CARD_1.cardinal_isOrdinal (CARD_1.nextcard_isCardinal N))
          (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _))
          (CARD_1.cardinal_isOrdinal (CARD_1.nextcard_isCardinal N))
          ((CARD_3.th90 hNc (CARD_1.card_isCardinal _)).mp hlt) hlt_M)
    have hinj : ∀ n, n ∈ N → ∃ g, FUNCT_1.isFunction g ∧ FUNCT_1.isOneToOne g ∧
        RELAT_1.dom g = fiber n ∧ RELAT_1.rng g ⊆ N := by
      intro n hn
      exact (CARD_1.th10 (fiber n) N).mp (by rw [CARD_1.card_of_cardinal hNc]; exact hfib_le n hn)
    let g : TarskiSet.{u} → TarskiSet.{u} := fun n =>
      if hn : n ∈ N then Classical.choose (hinj n hn) else ∅
    let pickN : TarskiSet.{u} → TarskiSet.{u} := fun k =>
      if hk : k ∈ M then Classical.choose (hex_n k hk) else ∅
    obtain ⟨F, hFf, hFdom, hFapp⟩ :=
      FUNCT_1.sch_Lambda M (fun k => pair (pickN k) (FUNCT_1.apply (g (pickN k)) k))
    have hF11 : FUNCT_1.isOneToOne F := by
      intro k1 k2 hk1 hk2 heq
      rw [hFdom] at hk1 hk2
      rw [hFapp k1 hk1, hFapp k2 hk2] at heq
      have ⟨hpeq, hgeq⟩ := (TARSKI.pair_inj).mp heq
      have hn1 : pickN k1 ∈ N := by
        simp only [pickN, dite_eq_left hk1]; exact (Classical.choose_spec (hex_n k1 hk1)).1
      have hkf1 : k1 ∈ fiber (pickN k1) :=
        (sep_iff M _ k1).mpr ⟨hk1, by simp only [pickN, dite_eq_left hk1]; exact (Classical.choose_spec (hex_n k1 hk1)).2⟩
      have hkf2 : k2 ∈ fiber (pickN k1) :=
        (sep_iff M _ k2).mpr ⟨hk2, by rw [hpeq]; simp only [pickN, dite_eq_left hk2]; exact (Classical.choose_spec (hex_n k2 hk2)).2⟩
      have hgspec : FUNCT_1.isFunction (g (pickN k1)) ∧ FUNCT_1.isOneToOne (g (pickN k1)) ∧
          RELAT_1.dom (g (pickN k1)) = fiber (pickN k1) ∧ RELAT_1.rng (g (pickN k1)) ⊆ N := by
        simp only [g, dite_eq_left hn1]; exact Classical.choose_spec (hinj (pickN k1) hn1)
      rw [← hpeq] at hgeq
      exact hgspec.2.1 k1 k2 (hgspec.2.2.1.symm ▸ hkf1) (hgspec.2.2.1.symm ▸ hkf2) hgeq
    have hFrng : RELAT_1.rng F ⊆ ZFMISC_1.product N N := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hFf.2).mp hy
      rw [hFdom] at hk; rw [hFapp k hk]
      have hn : pickN k ∈ N := by simp only [pickN, dite_eq_left hk]; exact (Classical.choose_spec (hex_n k hk)).1
      have hkf : k ∈ fiber (pickN k) :=
        (sep_iff M _ k).mpr ⟨hk, by simp only [pickN, dite_eq_left hk]; exact (Classical.choose_spec (hex_n k hk)).2⟩
      have hgspec : FUNCT_1.isFunction (g (pickN k)) ∧ FUNCT_1.isOneToOne (g (pickN k)) ∧
          RELAT_1.dom (g (pickN k)) = fiber (pickN k) ∧ RELAT_1.rng (g (pickN k)) ⊆ N := by
        simp only [g, dite_eq_left hn]; exact Classical.choose_spec (hinj (pickN k) hn)
      have hval_in_N : FUNCT_1.apply (g (pickN k)) k ∈ N :=
        hgspec.2.2.2 _ ((FUNCT_1.def3 hgspec.1.2).mpr ⟨k, hgspec.2.2.1.symm ▸ hkf, rfl⟩)
      exact (ZFMISC_1.lm17).mpr ⟨hn, hval_in_N⟩
    have hM_le_NN : M ⊆ CARD_1.card (ZFMISC_1.product N N) := by
      rw [← CARD_1.card_of_cardinal hM.1]
      exact (CARD_1.th10 M (ZFMISC_1.product N N)).mpr ⟨F, hFf, hF11, hFdom, hFrng⟩
    have hNN_eq_N : CARD_1.card (ZFMISC_1.product N N) = N := by
      change CARD_2.cardMul N N = N
      exact CARD_4.th15 hNc hNaleph.2
    rw [hNN_eq_N] at hM_le_NN
    exact ORDINAL1.not_mem_self N (hM_le_NN N hNM)
  obtain ⟨n0, hn0, hfib_card⟩ := hex_n0
  obtain ⟨fS, hfSf, hfSdom, hfSapp⟩ :=
    FUNCT_1.sch_Lambda (fiber n0) (fun k => FUNCT_1.apply T (pair n0 k))
  have hfS11 : FUNCT_1.isOneToOne fS := by
    intro k1 k2 hk1 hk2 heq
    rw [hfSdom] at hk1 hk2
    rw [hfSapp k1 hk1, hfSapp k2 hk2] at heq
    have hk1M := ((sep_iff M _ k1).mp hk1).1
    have hk2M := ((sep_iff M _ k2).mp hk2).1
    refine Classical.byContradiction fun hne => ?_
    have hdisj := hrow_disj n0 k1 k2 hn0 hk1M hk2M hne
    rw [← heq] at hdisj
    have h0 : FUNCT_1.apply T (pair n0 k1) = ∅ := TARSKI.extensionality fun z =>
      ⟨fun hz => hdisj ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hz, hz⟩, fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩
    exact ((sep_iff M _ k1).mp hk1).2 (h0.symm ▸ th11 hI)
  refine ⟨RELAT_1.rng fS, ?_, ?_, ?_, ?_⟩
  · intro X1 hX1
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hfSf.2).mp hX1
    rw [hfSdom] at hk; rw [hfSapp k hk]
    exact (ZFMISC_1.def1 M _).mpr (hT_sub_M n0 k hn0 ((sep_iff M _ k).mp hk).1)
  · have hequip : TARSKI.are_equipotent (fiber n0) (RELAT_1.rng fS) :=
      (WELLORD2.are_equipotent_fun (fiber n0) (RELAT_1.rng fS)).mpr ⟨fS, hfSf, hfS11, hfSdom, rfl⟩
    exact ((CARD_1.th5 _ _).mp (WELLORD2.are_equipotent_symm hequip)).trans hfib_card
  · intro X1 hX1
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hfSf.2).mp hX1
    rw [hfSdom] at hk; rw [hfSapp k hk]
    exact ((sep_iff M _ k).mp hk).2
  · intro X1 X2 hX1 hX2 hne
    obtain ⟨k1, hk1, rfl⟩ := (FUNCT_1.def3 hfSf.2).mp hX1
    obtain ⟨k2, hk2, rfl⟩ := (FUNCT_1.def3 hfSf.2).mp hX2
    rw [hfSdom] at hk1 hk2; rw [hfSapp k1 hk1, hfSapp k2 hk2] at hne ⊢
    have hkne : k1 ≠ k2 := fun heq => hne (heq ▸ rfl)
    exact hrow_disj n0 k1 k2 hn0 ((sep_iff M _ k1).mp hk1).1 ((sep_iff M _ k2).mp hk2).1 hkne

/-- `CARD_FIL:36`: for any `X` and cardinal `N ⊆ card X`, `∃ Y ⊆ X, card Y = N`. -/
theorem th36 {X N : TarskiSet.{u}} (hN : CARD_1.isCardinal N) (hle : N ⊆ CARD_1.card X) :
    ∃ Y, Y ⊆ X ∧ CARD_1.card Y = N := by
  have hle' : CARD_1.card N ⊆ CARD_1.card X := by rwa [CARD_1.card_of_cardinal hN]
  obtain ⟨f, hff, hfo, hdom, hrng⟩ := (CARD_1.th10 N X).mp hle'
  refine ⟨RELAT_1.rng f, hrng, ?_⟩
  exact (CARD_1.card_eq_iff hN).mpr (WELLORD2.are_equipotent_symm
    ((WELLORD2.are_equipotent_fun N (RELAT_1.rng f)).mpr ⟨f, hff, hfo, hdom, rfl⟩))

/-- `CARD_FIL:37`: on a non-limit Aleph `M`, there is no uniform `M`-complete ultrafilter. -/
theorem th37 {M : TarskiSet.{u}} (hM : CARD_5.isAleph M) (hnl : ¬ CARD_1.isLimitCardinal M) :
    ¬ ∃ F, isFilter M F ∧ isUniform M F ∧ isUltrafilter M F ∧ isMultiplicativeWith M F := by
  rintro ⟨F, hF, hunif, hultra, hcomp⟩
  have hI : isIdeal M (dual M F) := dual_isIdeal hF
  have hIcomp : isAdditiveWith M (dual M F) := th12 hM.1 hF.2.1 hcomp
  have hFF : FrechetFilter M ⊆ F := th21 hF hunif hultra
  have hFI : FrechetIdeal M ⊆ dual M F := by
    intro Y hY
    rw [FrechetIdeal, th8, sep_iff] at hY
    rw [th8, sep_iff]
    exact ⟨hY.1, hFF _ hY.2⟩
  obtain ⟨S, hSfam, hScard, hSnotI, hSdisj⟩ := th35 hM hnl hI hIcomp hFI
  have hSne : S ≠ ∅ := fun h0 => aleph_ne_empty hM (by rw [← hScard, h0, CARD_1.th27])
  obtain ⟨X1, hX1⟩ := exists_mem_of_ne_empty hSne
  have hS_ne_s1 : S ≠ TARSKI.singleton X1 := fun heq => by
    have h1fin : FINSET_1.isFinite (TARSKI.singleton X1) := FINSET_1.singleton_isFinite X1
    have hMfin : FINSET_1.isFinite M :=
      hScard ▸ equipotent_isFinite (heq ▸ h1fin) (CARD_1.def2 S)
    exact hM.2 hMfin
  have hex2 : ∃ X2, X2 ∈ S ∧ X2 ≠ X1 := Classical.byContradiction fun h =>
    hS_ne_s1 (TARSKI.extensionality fun Z =>
      ⟨fun hZ => (TARSKI.def1 X1 Z).mpr (Classical.byContradiction fun hne => h ⟨Z, hZ, hne⟩),
       fun hZ => (TARSKI.def1 X1 Z).mp hZ ▸ hX1⟩)
  obtain ⟨X2, hX2, hne⟩ := hex2
  have hX1M : X1 ⊆ M := (ZFMISC_1.def1 M X1).mp (hSfam X1 hX1)
  have hX2M : X2 ⊆ M := (ZFMISC_1.def1 M X2).mp (hSfam X2 hX2)
  have hX1F : X1 ∈ F := (th22 hF hultra hX1M).mpr (hSnotI X1 hX1)
  have hX2F : X2 ∈ F := (th22 hF hultra hX2M).mpr (hSnotI X2 hX2)
  have hint := (hF.2.2.2 X1 X2 hX1M hX2M).1 ⟨hX1F, hX2F⟩
  rw [hSdisj X1 X2 hX1 hX2 hne.symm] at hint
  exact hF.2.2.1 hint

/-- `CARD_FIL:38`: every measurable cardinal is a limit cardinal. -/
theorem th38 {M : TarskiSet.{u}} (hM : CARD_5.isAleph M) (hmeas : isMeasurable M) :
    CARD_1.isLimitCardinal M := by
  refine Classical.byContradiction fun hnl => ?_
  obtain ⟨Uf, hUf, hcomp, hnp, hultra⟩ := hmeas
  have hunif := th23 hUf hnp hultra (by rwa [CARD_1.card_of_cardinal hM.1])
  exact th37 hM hnl ⟨Uf, hUf, hunif, hultra, hcomp⟩

/-- `CARD_FIL:39`: every measurable cardinal is inaccessible. -/
theorem th39 {M : TarskiSet.{u}} (hM : CARD_5.isAleph M) (hmeas : isMeasurable M) :
    isInaccessible M := ⟨th33 hM hmeas, th38 hM hmeas⟩

/-- `CARD_FIL:40`: every measurable cardinal is a strong limit cardinal. -/
theorem th40 {M : TarskiSet.{u}} (hM : CARD_5.isAleph M) (hmeas : isMeasurable M) :
    isStrongLimit M := by
  intro N hN hNM
  refine Classical.byContradiction fun hnotlt => ?_
  have hMle : M ⊆ CARD_2.cardExp CARD_1.num2 N :=
    card_le_of_not_lt (CARD_2.cardExp_isCardinal CARD_1.num2 N) hM.1 hnotlt
  have hExp_eq : CARD_2.cardExp CARD_1.num2 N = CARD_1.card (FUNCT_2.Funcs N CARD_1.num2) := by
    unfold CARD_2.cardExp; rfl
  obtain ⟨Y, hYsub, hYcard⟩ := th36 hM.1 (hExp_eq ▸ hMle)
  obtain ⟨Uf, hUf, hcomp, hnp, hultra⟩ := hmeas
  have hunif : isUniform M Uf :=
    th23 hUf hnp hultra (by rwa [CARD_1.card_of_cardinal hM.1])
  obtain ⟨b, hbf, hbo, hbdom, hbrng⟩ :=
    (WELLORD2.are_equipotent_fun Y M).mp ((CARD_1.card_eq_iff hM.1).mp hYcard)
  let img : TarskiSet.{u} → TarskiSet.{u} := fun Z =>
    sep M (fun m => ∃ y, y ∈ Z ∧ m = FUNCT_1.apply b y)
  have himg_sub : ∀ Z, Z ⊆ Y → img Z ⊆ M := fun Z _ m hm => ((sep_iff M _ m).mp hm).1
  have himg_sdiff : ∀ Z, Z ⊆ Y → img (Y \ Z) = M \ img Z := by
    intro Z hZY
    refine TARSKI.extensionality fun m => ?_
    rw [sep_iff, XBOOLE_0.def5, sep_iff]
    constructor
    · rintro ⟨hmM, y, hyYZ, rfl⟩
      obtain ⟨hyY, hynZ⟩ := (XBOOLE_0.def5 Y Z y).mp hyYZ
      refine ⟨hmM, fun ⟨_, y', hy'Z, heq⟩ => ?_⟩
      exact hynZ (hbo y y' (hbdom.symm ▸ hyY) (hbdom.symm ▸ hZY y' hy'Z) heq ▸ hy'Z)
    · rintro ⟨hmM, hnim⟩
      obtain ⟨y, hy_dom, rfl⟩ := (FUNCT_1.def3 hbf.2).mp (hbrng.symm ▸ hmM)
      have hyY : y ∈ Y := hbdom ▸ hy_dom
      exact ⟨hmM, y, (XBOOLE_0.def5 Y Z y).mpr ⟨hyY, fun hyZ => hnim ⟨hmM, y, hyZ, rfl⟩⟩, rfl⟩
  let A0 : TarskiSet.{u} → TarskiSet.{u} := fun x =>
    sep Y (fun f => FUNCT_1.apply f x = CARD_1.num0)
  let A1 : TarskiSet.{u} → TarskiSet.{u} := fun x =>
    sep Y (fun f => FUNCT_1.apply f x = CARD_1.num1)
  have hA1_eq : ∀ x, x ∈ N → A1 x = Y \ A0 x := by
    intro x hx
    refine TARSKI.extensionality fun f => ?_
    rw [sep_iff, XBOOLE_0.def5, sep_iff]
    constructor
    · rintro ⟨hfY, hf1⟩
      refine ⟨hfY, fun ⟨_, hf0⟩ => num0_ne_num1 (hf0.symm.trans hf1)⟩
    · rintro ⟨hfY, hn0⟩
      obtain ⟨g, hff, rfl, hfdom, hfrng⟩ := (FUNCT_2.def2 N CARD_1.num2 f).mp (hYsub f hfY)
      have hfx : FUNCT_1.apply f x ∈ CARD_1.num2 :=
        hfrng _ ((FUNCT_1.def3 hff.2).mpr ⟨x, hfdom.symm ▸ hx, rfl⟩)
      have h01 : FUNCT_1.apply f x = CARD_1.num0 ∨ FUNCT_1.apply f x = CARD_1.num1 := by
        change FUNCT_1.apply f x ∈ CARD_1.num1 ∪ TARSKI.singleton CARD_1.num1 at hfx
        rcases (XBOOLE_0.def3 _ _ _).mp hfx with h1 | h2
        · change FUNCT_1.apply f x ∈ (∅ : TarskiSet.{u}) ∪ TARSKI.singleton (∅ : TarskiSet.{u}) at h1
          rcases (XBOOLE_0.def3 _ _ _).mp h1 with h0 | hs
          · exact ((XBOOLE_0.empty_iff _).mp h0).elim
          · exact Or.inl ((TARSKI.def1 _ _).mp hs)
        · exact Or.inr ((TARSKI.def1 _ _).mp h2)
      exact ⟨hfY, h01.resolve_left (fun h0 => hn0 ⟨hfY, h0⟩)⟩
  let pick : TarskiSet.{u} → TarskiSet.{u} := fun x =>
    if img (A0 x) ∈ Uf then A0 x else A1 x
  have hpick_in : ∀ x, x ∈ N → img (pick x) ∈ Uf := by
    intro x hx
    by_cases h0 : img (A0 x) ∈ Uf
    · simp only [pick, ite_eq_left h0]; exact h0
    · simp only [pick, ite_eq_right h0, hA1_eq x hx, himg_sdiff (A0 x) (fun f hf => ((sep_iff Y _ f).mp hf).1)]
      exact (hultra (img (A0 x)) (himg_sub _ (fun f hf => ((sep_iff Y _ f).mp hf).1))).resolve_left h0
  by_cases hN0 : N = ∅
  · subst hN0
    have hexp0 : CARD_2.cardExp CARD_1.num2 ∅ = CARD_1.num1 := CARD_2.th25 CARD_1.num2
    have h1fin : FINSET_1.isFinite (CARD_2.cardExp CARD_1.num2 ∅) :=
      hexp0.symm ▸ num1_eq_singleton.symm ▸ FINSET_1.singleton_isFinite ∅
    exact hnotlt (CARD_3.th86 (CARD_2.cardExp_isCardinal CARD_1.num2 ∅) hM.1 h1fin hM.2).1
  · obtain ⟨S1, hS1mem, hS1card⟩ := replace_card_le (A := N) (fun x => img (pick x))
    have hS1ne : S1 ≠ ∅ := by
      obtain ⟨x0, hx0⟩ := exists_mem_of_ne_empty hN0
      exact ne_empty_of_mem ((hS1mem _).mpr ⟨x0, hx0, rfl⟩)
    have hS1sub : S1 ⊆ Uf := by
      intro Z hZ; obtain ⟨x, hx, rfl⟩ := (hS1mem Z).mp hZ; exact hpick_in x hx
    have hS1lt : CARD_1.card S1 ∈ M :=
      ord_sub_lt (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal S1))
        (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal N))
        (CARD_1.cardinal_isOrdinal hM.1) hS1card (by rwa [CARD_1.card_of_cardinal hN])
    have hmeet_in : SETFAM_1.meet S1 ∈ Uf := hcomp S1 hS1ne hS1sub hS1lt
    have hmeet_sub_M : SETFAM_1.meet S1 ⊆ M :=
      (ZFMISC_1.def1 M _).mp (hUf.2.1 _ hmeet_in)
    have hsubsingleton : ∀ m1 m2, m1 ∈ SETFAM_1.meet S1 → m2 ∈ SETFAM_1.meet S1 → m1 = m2 := by
      intro m1 m2 hm1 hm2
      obtain ⟨f1, hf1d, rfl⟩ := (FUNCT_1.def3 hbf.2).mp (hbrng.symm ▸ hmeet_sub_M m1 hm1)
      obtain ⟨f2, hf2d, rfl⟩ := (FUNCT_1.def3 hbf.2).mp (hbrng.symm ▸ hmeet_sub_M m2 hm2)
      have hf1Y : f1 ∈ Y := hbdom ▸ hf1d
      have hf2Y : f2 ∈ Y := hbdom ▸ hf2d
      obtain ⟨_, hf1f, rfl, hf1dom, _⟩ := (FUNCT_2.def2 N CARD_1.num2 f1).mp (hYsub f1 hf1Y)
      obtain ⟨_, hf2f, rfl, hf2dom, _⟩ := (FUNCT_2.def2 N CARD_1.num2 f2).mp (hYsub f2 hf2Y)
      have hf_eq : f1 = f2 := FUNCT_1.th2 hf1f hf2f (hf1dom.trans hf2dom.symm) fun x hx => by
        rw [hf1dom] at hx
        have hS1x : img (pick x) ∈ S1 := (hS1mem _).mpr ⟨x, hx, rfl⟩
        have hm1x := (SETFAM_1.def1 hS1ne).mp hm1 _ hS1x
        have hm2x := (SETFAM_1.def1 hS1ne).mp hm2 _ hS1x
        obtain ⟨_, g1, hg1, heq1⟩ := (sep_iff M _ _).mp hm1x
        obtain ⟨_, g2, hg2, heq2⟩ := (sep_iff M _ _).mp hm2x
        have hpick_sub : pick x ⊆ Y := by
          by_cases h0 : img (A0 x) ∈ Uf
          · simp only [pick, ite_eq_left h0]; exact fun f hf => ((sep_iff Y _ f).mp hf).1
          · simp only [pick, ite_eq_right h0]; exact fun f hf => ((sep_iff Y _ f).mp hf).1
        have hf1p : f1 ∈ pick x := hbo f1 g1 hf1d (hbdom.symm ▸ hpick_sub g1 hg1) heq1 ▸ hg1
        have hf2p : f2 ∈ pick x := hbo f2 g2 hf2d (hbdom.symm ▸ hpick_sub g2 hg2) heq2 ▸ hg2
        by_cases h0 : img (A0 x) ∈ Uf
        · simp only [pick, ite_eq_left h0] at hf1p hf2p
          exact ((sep_iff Y _ f1).mp hf1p).2.trans ((sep_iff Y _ f2).mp hf2p).2.symm
        · simp only [pick, ite_eq_right h0] at hf1p hf2p
          exact ((sep_iff Y _ f1).mp hf1p).2.trans ((sep_iff Y _ f2).mp hf2p).2.symm
      rw [hf_eq]
    have hmeet_ne : SETFAM_1.meet S1 ≠ ∅ := fun h0 => hUf.2.2.1 (h0 ▸ hmeet_in)
    obtain ⟨m0, hm0⟩ := exists_mem_of_ne_empty hmeet_ne
    have hmeet_eq_s : SETFAM_1.meet S1 = TARSKI.singleton m0 := TARSKI.extensionality fun m =>
      ⟨fun hm => (TARSKI.def1 m0 m).mpr (hsubsingleton m m0 hm hm0),
       fun hm => (TARSKI.def1 m0 m).mp hm ▸ hm0⟩
    have hcard_eq : CARD_1.card (SETFAM_1.meet S1) = CARD_1.card M := hunif _ hmeet_sub_M hmeet_in
    rw [hmeet_eq_s, CARD_1.card_of_cardinal hM.1] at hcard_eq
    have hMfin : FINSET_1.isFinite M :=
      hcard_eq ▸ equipotent_isFinite (FINSET_1.singleton_isFinite m0) (CARD_1.def2 _)
    exact hM.2 hMfin

/-- `CARD_FIL:41`: every measurable cardinal is strongly inaccessible. -/
theorem th41 {M : TarskiSet.{u}} (hM : CARD_5.isAleph M) (hmeas : isMeasurable M) :
    isStronglyInaccessible M := ⟨th33 hM hmeas, th40 hM hmeas⟩

end CARD_FIL
