/-
  MizarCCL.MEASURE1 — Translation of MML article MEASURE1
  "The Basic Concepts of Measure Theory" by Józef Białas.

  Translates all 38 theorems, 1 scheme (DomsetFamEx), 7 definitions/modes/attributes,
  1 notation synonym, and all cluster registrations from vendor/mml/measure1.miz
  into pure TarskiSet constructions.
-/
module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ENUMSET1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_3
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_3
public import MizarCCL.FINSET_1
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.XXREAL_2
public import MizarCCL.XXREAL_3
public import MizarCCL.VALUED_0
public import MizarCCL.SUPINF_2
public import MizarCCL.FINSUB_1
public import MizarCCL.PROB_1
public import MizarCCL.PROB_2

@[expose] public section

namespace MEASURE1

open TARSKI XBOOLE_0

attribute [local instance] Classical.propDecidable

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " +ᵉ " => XXREAL_3.extAdd
local infixl:65 " -ᵉ " => XXREAL_3.extSub

universe u

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem eq_of_mem {A B : TarskiSet.{u}}
    (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  TARSKI.extensionality h

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem compl_compl_eq {X A : TarskiSet.{u}} (hAX : A ⊆ X) :
    X \ (X \ A) = A := by
  rw [XBOOLE_1.th48, XBOOLE_0.inter_comm, XBOOLE_1.th28 hAX]

private theorem ext_lt_of_lt_of_le {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (hxy : x <ᵉ y) (hyz : y ≤ᵉ z) : x <ᵉ z :=
  ⟨XXREAL_0.th2 hx hy hz hxy.1 hyz,
   fun heq => hxy.2 (XXREAL_0.th1 hx hy hxy.1 (heq ▸ hyz))⟩

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.1

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.2

private theorem zero_isComplex : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) :=
  XREAL_0.real_isComplex zero_isReal

private theorem zero_isExtReal : XXREAL_0.isExtReal (∅ : TarskiSet.{u}) :=
  XREAL_0.real_isExtReal zero_isReal

private theorem one_isExtReal : XXREAL_0.isExtReal (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.real_isExtReal one_isReal

private theorem real_zero_add {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    (∅ : TarskiSet.{u}) +ᶜ r = r := by
  have hc := XREAL_0.real_isComplex hr
  have h := XCMPLX_1.th27 hc hc
  rw [XCMPLX_1.th14 hc] at h
  exact h.symm

private theorem real_add_zero {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r +ᶜ (∅ : TarskiSet.{u}) = r := by
  rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex hr) zero_isComplex, real_zero_add hr]

private theorem extREAL_ne_empty : (NUMBERS.ExtREAL : TarskiSet.{u}) ≠ ∅ := by
  intro h
  have h0 : (∅ : TarskiSet.{u}) ∈ (NUMBERS.ExtREAL : TarskiSet.{u}) :=
    (XXREAL_0.def1 (∅ : TarskiSet.{u})).mp zero_isExtReal
  rw [h] at h0
  exact not_mem_empty ∅ h0

private theorem nat_ne_empty : (NUMBERS.NAT : TarskiSet.{u}) ≠ ∅ :=
  fun h => not_mem_empty ∅ (h ▸ NUMBERS.zero_mem_NAT)

private theorem bool_ne_empty (X : TarskiSet.{u}) : ZFMISC_1.bool X ≠ ∅ :=
  fun h => not_mem_empty ∅ (h ▸ (ZFMISC_1.def1 X ∅).mpr XBOOLE_1.th2)

private theorem empty_sub (X : TarskiSet.{u}) : (∅ : TarskiSet.{u}) ⊆ X :=
  XBOOLE_1.th2

private theorem nonempty_of_mem {X x : TarskiSet.{u}} (hx : x ∈ X) : X ≠ ∅ :=
  fun h => not_mem_empty x (h ▸ hx)

private theorem funcOf_dom {f A B : TarskiSet.{u}} (hB : B ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A B) : RELAT_1.dom f = A :=
  hf.2.1 hB

private theorem funcOf_rng_sub {f A B : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) : RELAT_1.rng f ⊆ B := by
  intro y hy
  obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff f y).mp hy
  exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2

private theorem funcOf_apply_mem {f A B x : TarskiSet.{u}} (hB : B ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A B) (hx : x ∈ A) :
    FUNCT_1.apply f x ∈ B := by
  have hdom : x ∈ RELAT_1.dom f := funcOf_dom hB hf ▸ hx
  exact funcOf_rng_sub hf _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨x, hdom, rfl⟩)

private theorem funcOf_apply_isExtReal {f A x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A NUMBERS.ExtREAL) (hx : x ∈ A) :
    XXREAL_0.isExtReal (FUNCT_1.apply f x) :=
  (XXREAL_0.def1 _).mpr (funcOf_apply_mem extREAL_ne_empty hf hx)

private theorem mapsTo_isFunctionOf {A B z : TarskiSet.{u}} (hz : z ∈ B) :
    FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo A z) A B := by
  have hfun : FUNCT_1.isFunction (FUNCOP_1.mapsTo A z) :=
    ⟨FUNCOP_1.mapsTo_isRelation A z, FUNCOP_1.mapsTo_isFunctionLike A z⟩
  have hdom : RELAT_1.dom (FUNCOP_1.mapsTo A z) = A := (FUNCOP_1.th13 A z).1
  have hsub : FUNCOP_1.mapsTo A z ⊆ ZFMISC_1.product A B := by
    intro p hp
    obtain ⟨x, y, rfl⟩ := (FUNCOP_1.mapsTo_isRelation A z) p hp
    have hx : x ∈ RELAT_1.dom (FUNCOP_1.mapsTo A z) := (RELAT_1.dom_iff _ _).mpr ⟨y, hp⟩
    rw [hdom] at hx
    have hy : y = z := by
      have happ := FUNCT_1.apply_of_mem hfun.2 hp
      rw [FUNCOP_1.th7 hx] at happ
      exact happ.symm
    rw [hy]
    exact ZFMISC_1.th87.mpr ⟨hx, hz⟩
  have hB : B ≠ ∅ := nonempty_of_mem hz
  exact ⟨⟨hfun, hsub⟩, fun _ => hdom, fun h => absurd h hB⟩

private theorem comp_isFunctionOf {F M Y S Z : TarskiSet.{u}}
    (hS : S ≠ ∅) (hZ : Z ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F Y S) (hM : FUNCT_2.isFunctionOf M S Z) :
    FUNCT_2.isFunctionOf (RELAT_1.comp F M) Y Z := by
  have hfun : FUNCT_1.isFunction (RELAT_1.comp F M) :=
    ⟨RELAT_1.comp_isRelation F M, FUNCT_1.comp_isFunctionLike hF.1.1.2 hM.1.1.2⟩
  have hdom : RELAT_1.dom (RELAT_1.comp F M) = Y := by
    apply eq_of_mem
    intro x
    rw [FUNCT_1.th11 hF.1.1.2, funcOf_dom hS hF, funcOf_dom hZ hM]
    exact ⟨And.left, fun hx => ⟨hx, funcOf_apply_mem hS hF hx⟩⟩
  have hsub : RELAT_1.comp F M ⊆ ZFMISC_1.product Y Z := by
    intro p hp
    obtain ⟨x, z, rfl⟩ := (RELAT_1.comp_isRelation F M) p hp
    have hx : x ∈ Y := hdom ▸ (RELAT_1.dom_iff _ _).mpr ⟨z, hp⟩
    have hz : z ∈ Z :=
      funcOf_rng_sub hM _ (RELAT_1.th26 _ ((RELAT_1.rng_iff _ _).mpr ⟨x, hp⟩))
    exact ZFMISC_1.th87.mpr ⟨hx, hz⟩
  exact ⟨⟨hfun, hsub⟩, fun _ => hdom, fun h => absurd h hZ⟩

private theorem comp_apply {F M Y S Z x : TarskiSet.{u}}
    (hS : S ≠ ∅) (hZ : Z ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F Y S) (hM : FUNCT_2.isFunctionOf M S Z)
    (hx : x ∈ Y) :
    FUNCT_1.apply (RELAT_1.comp F M) x = FUNCT_1.apply M (FUNCT_1.apply F x) := by
  have hdomF : x ∈ RELAT_1.dom F := funcOf_dom hS hF ▸ hx
  have hdomC : x ∈ RELAT_1.dom (RELAT_1.comp F M) := by
    rw [FUNCT_1.th11 hF.1.1.2, funcOf_dom hZ hM]
    exact ⟨hdomF, funcOf_apply_mem hS hF hx⟩
  exact FUNCT_1.th12 hF.1.1.2 hM.1.1.2 hdomC

private theorem isFieldSubset_nonempty {X S : TarskiSet.{u}}
    (hS : PROB_1.isFieldSubset X S) : S ≠ ∅ :=
  hS.2.1

private theorem elem_sub_of_subsetFamily {X S A : TarskiSet.{u}}
    (hS : SETFAM_1.isSubsetFamily S X) (hA : A ∈ S) : A ⊆ X :=
  (ZFMISC_1.def1 X A).mp (hS A hA)

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
  refine XBOOLE_0.eq_iff_subset.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx)
  · rcases (XBOOLE_0.def3 _ _ _).mp hx with h0 | h1
    · exact absurd h0 (not_mem_empty x)
    · exact h1

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_succ_zero]
  exact ORDINAL1.succ_isNatural ((ORDINAL1.def12 (∅ : TarskiSet.{u})).mp NUMBERS.zero_mem_NAT)

private theorem one_mem_NAT : (FUNCT_3.one : TarskiSet.{u}) ∈ (NUMBERS.NAT : TarskiSet.{u}) :=
  (ORDINAL1.def12 _).mpr one_isNatural

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one : TarskiSet.{u}) := by
  refine ⟨NAT_1.nat_nonneg one_isNatural, ?_⟩
  intro h
  have h0 : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := by
    rw [one_eq_succ_zero]
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 ∅ ∅).mpr rfl))
  rw [← h] at h0
  exact not_mem_empty ∅ h0

private theorem two_isNatural :
    ORDINAL1.isNatural ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) :=
  NAT_1.add_isNatural one_isNatural one_isNatural

private theorem two_mem_NAT :
    ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) ∈ (NUMBERS.NAT : TarskiSet.{u}) :=
  (ORDINAL1.def12 _).mpr two_isNatural

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XREAL_0.isReal n :=
  NUMBERS.NAT_sub_REAL n ((ORDINAL1.def12 n).mpr hn)

private theorem mem_NAT_isReal {n : TarskiSet.{u}} (hn : n ∈ (NUMBERS.NAT : TarskiSet.{u})) :
    XREAL_0.isReal n :=
  NUMBERS.NAT_sub_REAL n hn

private theorem one_lt_two :
    (FUNCT_3.one : TarskiSet.{u}) <ᵉ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) := by
  have h := XREAL_1.th8 zero_isReal one_isReal one_isReal one_isReal
    zero_lt_one (XXREAL_0.le_refl one_isExtReal)
  rwa [real_zero_add one_isReal] at h

private theorem nat_cases_gt_zero {n : TarskiSet.{u}} (hn : n ∈ (NUMBERS.NAT : TarskiSet.{u})) :
    n = ∅ ∨ (∅ : TarskiSet.{u}) <ᵉ n := by
  by_cases h0 : n = ∅
  · exact Or.inl h0
  · exact Or.inr ⟨NAT_1.nat_nonneg ((ORDINAL1.def12 _).mp hn), Ne.symm h0⟩

private theorem nat_cases_0_1_gt1 {n : TarskiSet.{u}} (hn : n ∈ (NUMBERS.NAT : TarskiSet.{u})) :
    n = ∅ ∨ n = FUNCT_3.one ∨ (FUNCT_3.one : TarskiSet.{u}) <ᵉ n := by
  have hnat : ORDINAL1.isNatural n := (ORDINAL1.def12 _).mp hn
  rcases NAT_1.th6 hnat with rfl | ⟨k, hk, rfl⟩
  · exact Or.inl rfl
  · rcases NAT_1.th6 hk with rfl | ⟨m, hm, rfl⟩
    · right; left
      exact real_zero_add one_isReal
    · right; right
      have hmr : XREAL_0.isReal m := nat_isReal hm
      have h1le : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (m +ᶜ FUNCT_3.one) := by
        have h := XREAL_1.th7 zero_isReal hmr one_isReal one_isReal
          (NAT_1.nat_nonneg hm) (XXREAL_0.le_refl one_isExtReal)
        rwa [real_zero_add one_isReal] at h
      have h2le : ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) ≤ᵉ
          ((m +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) :=
        XREAL_1.th7 one_isReal (XREAL_0.add_isReal hmr one_isReal) one_isReal one_isReal
          h1le (XXREAL_0.le_refl one_isExtReal)
      exact ext_lt_of_lt_of_le one_isExtReal
        (XREAL_0.real_isExtReal (XREAL_0.add_isReal one_isReal one_isReal))
        (XREAL_0.real_isExtReal (XREAL_0.add_isReal (XREAL_0.add_isReal hmr one_isReal) one_isReal))
        one_lt_two h2le

-- ============================================================================
-- Theorems 1–3 and Scheme DomsetFamEx
-- ============================================================================

/-- MEASURE1:1 (Th1): union {X, Y, ∅} = union {X, Y}. -/
theorem th1 (X Y : TarskiSet.{u}) :
    TARSKI.union (ENUMSET1.enumset3 X Y ∅) = TARSKI.union (TARSKI.upair X Y) := by
  apply eq_of_mem; intro x
  rw [TARSKI.def4, TARSKI.def4]
  constructor
  · rintro ⟨Z, hxZ, hZ⟩
    rcases (ENUMSET1.def1 X Y ∅ Z).mp hZ with h | h | h
    · rw [h] at hxZ; exact ⟨X, hxZ, (TARSKI.def2 X Y X).mpr (Or.inl rfl)⟩
    · rw [h] at hxZ; exact ⟨Y, hxZ, (TARSKI.def2 X Y Y).mpr (Or.inr rfl)⟩
    · rw [h] at hxZ; exact absurd hxZ (not_mem_empty x)
  · rintro ⟨Z, hxZ, hZ⟩
    rcases (TARSKI.def2 X Y Z).mp hZ with h | h
    · rw [h] at hxZ; exact ⟨X, hxZ, (ENUMSET1.def1 X Y ∅ X).mpr (Or.inl rfl)⟩
    · rw [h] at hxZ; exact ⟨Y, hxZ, (ENUMSET1.def1 X Y ∅ Y).mpr (Or.inr (Or.inl rfl))⟩

/-- MEASURE1:2: {A, B} is a Subset-Family of X for A, B ⊆ X. -/
theorem th2 {X A B : TarskiSet.{u}} (hA : A ⊆ X) (hB : B ⊆ X) :
    SETFAM_1.isSubsetFamily (TARSKI.upair A B) X := by
  intro x hx
  rcases (TARSKI.def2 A B x).mp hx with h | h
  · rw [h]; exact (ZFMISC_1.def1 X A).mpr hA
  · rw [h]; exact (ZFMISC_1.def1 X B).mpr hB

/-- MEASURE1:3: {A, B, C} is a Subset-Family of X for A, B, C ⊆ X. -/
theorem th3 {X A B C : TarskiSet.{u}} (hA : A ⊆ X) (hB : B ⊆ X) (hC : C ⊆ X) :
    SETFAM_1.isSubsetFamily (ENUMSET1.enumset3 A B C) X := by
  intro x hx
  rcases (ENUMSET1.def1 A B C x).mp hx with h | h | h
  · rw [h]; exact (ZFMISC_1.def1 X A).mpr hA
  · rw [h]; exact (ZFMISC_1.def1 X B).mpr hB
  · rw [h]; exact (ZFMISC_1.def1 X C).mpr hC

/-- MEASURE1:sch 1 (DomsetFamEx): Existence of a non-empty subset family of A
satisfying predicate P, provided some B ⊆ A satisfies P B. -/
theorem sch_DomsetFamEx (A : TarskiSet.{u}) (P : TarskiSet.{u} → Prop)
    (hex : ∃ B, B ⊆ A ∧ P B) :
    ∃ F, SETFAM_1.isSubsetFamily F A ∧ F ≠ ∅ ∧
      ∀ B, B ∈ F ↔ B ⊆ A ∧ P B := by
  obtain ⟨F, hF⟩ := XBOOLE_0.sch_separation (ZFMISC_1.bool A) P
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x hx
    exact ((hF x).mp hx).1
  · intro hne
    obtain ⟨B, hBA, hPB⟩ := hex
    have hmem : B ∈ F := (hF B).mpr ⟨(ZFMISC_1.def1 A B).mpr hBA, hPB⟩
    rw [hne] at hmem
    exact not_mem_empty B hmem
  · intro B
    rw [hF B, ZFMISC_1.def1 A B]

-- ============================================================================
-- Notation synonym X \ S for COMPLEMENT S, registration, and Theorem 4
-- ============================================================================

/-- Notation synonym MEASURE1 (X \ S for COMPLEMENT S). -/
noncomputable def complFamily (X S : TarskiSet.{u}) : TarskiSet.{u} :=
  SETFAM_1.complement X S

/-- Registration: for non-empty S : Subset-Family of X, X \ S is non-empty. -/
theorem complFamily_nonempty {X S : TarskiSet.{u}}
    (hS : SETFAM_1.isSubsetFamily S X) (hne : S ≠ ∅) :
    complFamily X S ≠ ∅ := by
  obtain ⟨A, hA⟩ := XBOOLE_0.th7 hne
  have hAX : A ⊆ X := elem_sub_of_subsetFamily hS hA
  have hcA : (X \ A) ⊆ X := XBOOLE_1.th36
  have hmem : (X \ A) ∈ complFamily X S := by
    rw [complFamily, SETFAM_1.def7 hcA]
    unfold SUBSET_1.compl
    rw [compl_compl_eq hAX]
    exact hA
  exact nonempty_of_mem hmem

/-- MEASURE1:4 (Th4): De Morgan laws for meet and union of a non-empty subset family. -/
theorem th4 {X S : TarskiSet.{u}}
    (hS : SETFAM_1.isSubsetFamily S X) (hne : S ≠ ∅) :
    SETFAM_1.meet S = X \ TARSKI.union (complFamily X S) ∧
    TARSKI.union S = X \ SETFAM_1.meet (complFamily X S) := by
  have hneC : complFamily X S ≠ ∅ := complFamily_nonempty hS hne
  constructor
  · apply eq_of_mem; intro x
    rw [SETFAM_1.def1 hne, XBOOLE_0.def5, TARSKI.def4]
    constructor
    · intro hx
      obtain ⟨A0, hA0⟩ := XBOOLE_0.th7 hne
      have hxX : x ∈ X := elem_sub_of_subsetFamily hS hA0 x (hx A0 hA0)
      refine ⟨hxX, ?_⟩
      rintro ⟨B, hxB, hBC⟩
      have hBX : B ⊆ X := elem_sub_of_subsetFamily (SETFAM_1.complement_isSubsetFamily X S) hBC
      have hcB : (X \ B) ∈ S := (SETFAM_1.def7 hBX).mp hBC
      have hx_cB : x ∈ X \ B := hx (X \ B) hcB
      exact ((XBOOLE_0.def5 X B x).mp hx_cB).2 hxB
    · rintro ⟨hxX, hnot⟩ A hA
      exact Classical.byContradiction fun hxA => by
        have hAX : A ⊆ X := elem_sub_of_subsetFamily hS hA
        have hcA_sub : (X \ A) ⊆ X := XBOOLE_1.th36
        have hcA_mem : (X \ A) ∈ complFamily X S := by
          rw [complFamily, SETFAM_1.def7 hcA_sub]
          unfold SUBSET_1.compl
          rw [compl_compl_eq hAX]
          exact hA
        exact hnot ⟨X \ A, (XBOOLE_0.def5 X A x).mpr ⟨hxX, hxA⟩, hcA_mem⟩
  · apply eq_of_mem; intro x
    rw [TARSKI.def4, XBOOLE_0.def5, SETFAM_1.def1 hneC]
    constructor
    · rintro ⟨A, hxA, hA⟩
      have hAX : A ⊆ X := elem_sub_of_subsetFamily hS hA
      refine ⟨hAX x hxA, ?_⟩
      intro hall
      have hcA_sub : (X \ A) ⊆ X := XBOOLE_1.th36
      have hcA_mem : (X \ A) ∈ complFamily X S := by
        rw [complFamily, SETFAM_1.def7 hcA_sub]
        unfold SUBSET_1.compl
        rw [compl_compl_eq hAX]
        exact hA
      exact ((XBOOLE_0.def5 X A x).mp (hall (X \ A) hcA_mem)).2 hxA
    · rintro ⟨hxX, hnot⟩
      exact Classical.byContradiction fun hex => by
        apply hnot
        intro B hBC
        have hBX : B ⊆ X := elem_sub_of_subsetFamily (SETFAM_1.complement_isSubsetFamily X S) hBC
        have hcB : (X \ B) ∈ S := (SETFAM_1.def7 hBX).mp hBC
        exact Classical.byContradiction fun hxB =>
          hex ⟨X \ B, (XBOOLE_0.def5 X B x).mpr ⟨hxX, hxB⟩, hcB⟩

-- ============================================================================
-- Def1, Registrations, and Theorems 5–7
-- ============================================================================

/-- MEASURE1:def 1 (Def1): Redefinition of compl-closed for Subset-Family of X. -/
theorem def1 {X IT : TarskiSet.{u}} (hIT : SETFAM_1.isSubsetFamily IT X) :
    PROB_1.isComplClosed X IT ↔ ∀ A, A ∈ IT → (X \ A) ∈ IT := by
  constructor
  · intro h A hA
    exact h A (elem_sub_of_subsetFamily hIT hA) hA
  · intro h A _ hA
    exact h A hA

/-- Registration: cup-closed compl-closed -> cap-closed for Subset-Family of X. -/
theorem reg_cupClosed_complClosed_capClosed {X IT : TarskiSet.{u}}
    (hIT : SETFAM_1.isSubsetFamily IT X)
    (hcup : FINSUB_1.isCupClosed IT) (hcompl : PROB_1.isComplClosed X IT) :
    FINSUB_1.isCapClosed IT := by
  intro A B hA hB
  have hAX : A ⊆ X := elem_sub_of_subsetFamily hIT hA
  have hcA : (X \ A) ∈ IT := (def1 hIT).mp hcompl A hA
  have hcB : (X \ B) ∈ IT := (def1 hIT).mp hcompl B hB
  have hu : ((X \ A) ∪ (X \ B)) ∈ IT := hcup (X \ A) (X \ B) hcA hcB
  have hcu : (X \ ((X \ A) ∪ (X \ B))) ∈ IT := (def1 hIT).mp hcompl _ hu
  have heq : X \ ((X \ A) ∪ (X \ B)) = A ∩ B := by
    apply eq_of_mem; intro x
    rw [XBOOLE_0.def5, XBOOLE_0.def3, XBOOLE_0.def5, XBOOLE_0.def5, XBOOLE_0.def4]
    constructor
    · rintro ⟨hxX, hnot⟩
      exact ⟨Classical.byContradiction fun hxA => hnot (Or.inl ⟨hxX, hxA⟩),
             Classical.byContradiction fun hxB => hnot (Or.inr ⟨hxX, hxB⟩)⟩
    · rintro ⟨hxA, hxB⟩
      refine ⟨hAX x hxA, ?_⟩
      rintro (⟨_, hna⟩ | ⟨_, hnb⟩)
      · exact hna hxA
      · exact hnb hxB
  rwa [heq] at hcu

/-- MEASURE1:5: For S : Field_Subset of X, S = X \ S. -/
theorem th5 {X S : TarskiSet.{u}} (hS : PROB_1.isFieldSubset X S) :
    S = complFamily X S := by
  apply eq_of_mem; intro A
  constructor
  · intro hA
    have hAX : A ⊆ X := elem_sub_of_subsetFamily hS.1 hA
    rw [complFamily, SETFAM_1.def7 hAX]
    exact hS.2.2.1 A hAX hA
  · intro hA
    have hAX : A ⊆ X := elem_sub_of_subsetFamily (SETFAM_1.complement_isSubsetFamily X S) hA
    have hcA : (X \ A) ∈ S := (SETFAM_1.def7 hAX).mp hA
    have hccA : (X \ (X \ A)) ∈ S := hS.2.2.1 (X \ A) XBOOLE_1.th36 hcA
    rwa [compl_compl_eq hAX] at hccA

/-- Registration: compl-closed cap-closed -> diff-closed for Subset-Family of X. -/
theorem reg_complClosed_capClosed_diffClosed {X IT : TarskiSet.{u}}
    (hIT : SETFAM_1.isSubsetFamily IT X)
    (hcompl : PROB_1.isComplClosed X IT) (hcap : FINSUB_1.isCapClosed IT) :
    FINSUB_1.isDiffClosed IT := by
  intro A B hA hB
  have hAX : A ⊆ X := elem_sub_of_subsetFamily hIT hA
  have hcB : (X \ B) ∈ IT := (def1 hIT).mp hcompl B hB
  have hi : (A ∩ (X \ B)) ∈ IT := hcap A (X \ B) hA hcB
  have heq : A ∩ (X \ B) = A \ B := by
    apply eq_of_mem; intro x
    rw [XBOOLE_0.def4, XBOOLE_0.def5, XBOOLE_0.def5]
    exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, hAX x h1, h2⟩⟩
  rwa [heq] at hi

/-- MEASURE1:6: For S : Field_Subset of X, A ∈ S → B ∈ S → A \ B ∈ S. -/
theorem th6 {X S A B : TarskiSet.{u}} (hS : PROB_1.isFieldSubset X S)
    (hA : A ∈ S) (hB : B ∈ S) : (A \ B) ∈ S :=
  reg_complClosed_capClosed_diffClosed hS.1 hS.2.2.1 hS.2.2.2 A B hA hB

/-- MEASURE1:7: For S : Field_Subset of X, ∅ ∈ S ∧ X ∈ S. -/
theorem th7 {X S : TarskiSet.{u}} (hS : PROB_1.isFieldSubset X S) :
    (∅ : TarskiSet.{u}) ∈ S ∧ X ∈ S :=
  ⟨PROB_1.th4 hS, PROB_1.th5 hS⟩

-- ============================================================================
-- Def2, Def3, Measure of S, and Theorems 8–11
-- ============================================================================

/-- MEASURE1:def 2 (Def2): Redefinition of nonnegative for F : Function of X, ExtREAL. -/
theorem def2 {X F : TarskiSet.{u}} (_hX : X ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F X NUMBERS.ExtREAL) :
    SUPINF_2.isNonNegativeRel F ↔ ∀ A, A ∈ X → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply F A := by
  exact SUPINF_2.th39 hF.1

/-- MEASURE1:def 3 (Def3): F is additive for F : Function of S, ExtREAL. -/
def isAdditive (S F : TarskiSet.{u}) : Prop :=
  ∀ A B, A ∈ S → B ∈ S → XBOOLE_0.misses A B →
    FUNCT_1.apply F (A ∪ B) = FUNCT_1.apply F A +ᵉ FUNCT_1.apply F B

theorem def3 (S F : TarskiSet.{u}) :
    isAdditive S F ↔
      ∀ A B, A ∈ S → B ∈ S → XBOOLE_0.misses A B →
        FUNCT_1.apply F (A ∪ B) = FUNCT_1.apply F A +ᵉ FUNCT_1.apply F B :=
  Iff.rfl

/-- Mode Measure of S: nonnegative additive zeroed Function of S, ExtREAL. -/
def isMeasure (S M : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf M S NUMBERS.ExtREAL ∧
    SUPINF_2.isNonNegativeRel M ∧
    isAdditive S M ∧
    VALUED_0.isZeroed M

/-- Registration: Existence of a Measure of S (the identically-zero measure S --> 0.). -/
theorem reg_measure_exists {X S : TarskiSet.{u}} (hS : PROB_1.isFieldSubset X S) :
    ∃ M, isMeasure S M := by
  let M := FUNCOP_1.mapsTo S (∅ : TarskiSet.{u})
  have h0E : (∅ : TarskiSet.{u}) ∈ (NUMBERS.ExtREAL : TarskiSet.{u}) :=
    (XXREAL_0.def1 _).mp zero_isExtReal
  have hM : FUNCT_2.isFunctionOf M S NUMBERS.ExtREAL := mapsTo_isFunctionOf h0E
  have hM_app : ∀ A, A ∈ S → FUNCT_1.apply M A = ∅ :=
    fun A hA => FUNCOP_1.th7 hA
  refine ⟨M, hM, ?_, ?_, ?_⟩
  · exact (def2 (isFieldSubset_nonempty hS) hM).mpr fun A hA => by
      rw [hM_app A hA]; exact XXREAL_0.le_refl zero_isExtReal
  · intro A B hA hB _
    have hAB : (A ∪ B) ∈ S := PROB_1.th3 hS hA hB
    rw [hM_app (A ∪ B) hAB, hM_app A hA, hM_app B hB, XXREAL_3.th4 zero_isExtReal]
  · unfold VALUED_0.isZeroed
    exact hM_app ∅ (PROB_1.th4 hS)

/-- MEASURE1:8 (Th8): Monotonicity of a Measure: A ⊆ B → M.A ≤ M.B. -/
theorem th8 {X S M A B : TarskiSet.{u}}
    (hS : PROB_1.isFieldSubset X S) (hM : isMeasure S M)
    (hA : A ∈ S) (hB : B ∈ S) (hAB : A ⊆ B) :
    FUNCT_1.apply M A ≤ᵉ FUNCT_1.apply M B := by
  have hBA : (B \ A) ∈ S := th6 hS hB hA
  have hdisj : XBOOLE_0.misses A (B \ A) := XBOOLE_0.misses_symm XBOOLE_1.th79
  have hunion : B = A ∪ (B \ A) := XBOOLE_1.th45 hAB
  have hadd : FUNCT_1.apply M B = FUNCT_1.apply M A +ᵉ FUNCT_1.apply M (B \ A) :=
    calc FUNCT_1.apply M B
        = FUNCT_1.apply M (A ∪ (B \ A)) := congrArg (FUNCT_1.apply M) hunion
      _ = FUNCT_1.apply M A +ᵉ FUNCT_1.apply M (B \ A) := hM.2.2.1 A (B \ A) hA hBA hdisj
  have h0le : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply M (B \ A) :=
    (def2 (isFieldSubset_nonempty hS) hM.1).mp hM.2.1 (B \ A) hBA
  rw [hadd]
  exact XXREAL_3.th39 (funcOf_apply_isExtReal hM.1 hA) (funcOf_apply_isExtReal hM.1 hBA) h0le

/-- MEASURE1:9 (Th9): Subtraction for a Measure:
A ⊆ B ∧ M.A < +infty → M.(B \ A) = M.B - M.A. -/
theorem th9 {X S M A B : TarskiSet.{u}}
    (hS : PROB_1.isFieldSubset X S) (hM : isMeasure S M)
    (hA : A ∈ S) (hB : B ∈ S) (hAB : A ⊆ B)
    (hfin : FUNCT_1.apply M A <ᵉ XXREAL_0.posInfty) :
    FUNCT_1.apply M (B \ A) = FUNCT_1.apply M B -ᵉ FUNCT_1.apply M A := by
  have hBA : (B \ A) ∈ S := th6 hS hB hA
  have hdisj : XBOOLE_0.misses (B \ A) A := XBOOLE_1.th79
  have hunion : B = (B \ A) ∪ A := by rw [XBOOLE_0.union_comm]; exact XBOOLE_1.th45 hAB
  have hadd : FUNCT_1.apply M B = FUNCT_1.apply M (B \ A) +ᵉ FUNCT_1.apply M A :=
    calc FUNCT_1.apply M B
        = FUNCT_1.apply M ((B \ A) ∪ A) := congrArg (FUNCT_1.apply M) hunion
      _ = FUNCT_1.apply M (B \ A) +ᵉ FUNCT_1.apply M A := hM.2.2.1 (B \ A) A hBA hA hdisj
  have h0le : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply M A :=
    (def2 (isFieldSubset_nonempty hS) hM.1).mp hM.2.1 A hA
  rw [hadd]
  exact XXREAL_3.th28 (funcOf_apply_isExtReal hM.1 hA) (funcOf_apply_isExtReal hM.1 hBA) h0le hfin

/-- Registration: Existence of a non-empty compl-closed cap-closed Subset-Family of X. -/
theorem reg_complClosed_capClosed_exists (X : TarskiSet.{u}) :
    ∃ S, SETFAM_1.isSubsetFamily S X ∧ S ≠ ∅ ∧
      PROB_1.isComplClosed X S ∧ FINSUB_1.isCapClosed S := by
  refine ⟨ZFMISC_1.bool X, TARSKI.subset_refl _, bool_ne_empty X,
    PROB_1.bool_isComplClosed X, ?_⟩
  intro A B hA _
  exact (ZFMISC_1.def1 X (A ∩ B)).mpr (XBOOLE_1.th1 XBOOLE_1.th17 ((ZFMISC_1.def1 X A).mp hA))

/-- Redefinition: A ∪ B ∈ S for S cup-closed. -/
theorem redef_cup_elem {S A B : TarskiSet.{u}}
    (hcup : FINSUB_1.isCupClosed S) (hA : A ∈ S) (hB : B ∈ S) : (A ∪ B) ∈ S :=
  hcup A B hA hB

/-- Redefinition: A ∩ B ∈ S for S : Field_Subset of X. -/
theorem redef_cap_elem {X S A B : TarskiSet.{u}}
    (hS : PROB_1.isFieldSubset X S) (hA : A ∈ S) (hB : B ∈ S) : (A ∩ B) ∈ S :=
  hS.2.2.2 A B hA hB

/-- Redefinition: A \ B ∈ S for S : Field_Subset of X. -/
theorem redef_diff_elem {X S A B : TarskiSet.{u}}
    (hS : PROB_1.isFieldSubset X S) (hA : A ∈ S) (hB : B ∈ S) : (A \ B) ∈ S :=
  th6 hS hA hB

/-- MEASURE1:10 (Th10): Finite subadditivity of a Measure: M.(A ∪ B) ≤ M.A + M.B. -/
theorem th10 {X S M A B : TarskiSet.{u}}
    (hS : PROB_1.isFieldSubset X S) (hM : isMeasure S M)
    (hA : A ∈ S) (hB : B ∈ S) :
    FUNCT_1.apply M (A ∪ B) ≤ᵉ FUNCT_1.apply M A +ᵉ FUNCT_1.apply M B := by
  have hBA : (B \ A) ∈ S := th6 hS hB hA
  have hdisj : XBOOLE_0.misses A (B \ A) := XBOOLE_0.misses_symm XBOOLE_1.th79
  have hunion : A ∪ B = A ∪ (B \ A) := XBOOLE_1.th39.symm
  have hadd : FUNCT_1.apply M (A ∪ B) = FUNCT_1.apply M A +ᵉ FUNCT_1.apply M (B \ A) :=
    calc FUNCT_1.apply M (A ∪ B)
        = FUNCT_1.apply M (A ∪ (B \ A)) := congrArg (FUNCT_1.apply M) hunion
      _ = FUNCT_1.apply M A +ᵉ FUNCT_1.apply M (B \ A) := hM.2.2.1 A (B \ A) hA hBA hdisj
  rw [hadd]
  exact XXREAL_3.th36
    (funcOf_apply_isExtReal hM.1 hA) (funcOf_apply_isExtReal hM.1 hA)
    (funcOf_apply_isExtReal hM.1 hBA) (funcOf_apply_isExtReal hM.1 hB)
    (XXREAL_0.le_refl (funcOf_apply_isExtReal hM.1 hA))
    (th8 hS hM hBA hB XBOOLE_1.th36)

/-- MEASURE1:11: Basic closure properties of S : Field_Subset of X carrying a Measure. -/
theorem th11 {X S M : TarskiSet.{u}}
    (hS : PROB_1.isFieldSubset X S) (_hM : isMeasure S M) :
    (∅ : TarskiSet.{u}) ∈ S ∧ X ∈ S ∧
      ∀ A B, A ∈ S → B ∈ S → (X \ A) ∈ S ∧ (A ∪ B) ∈ S ∧ (A ∩ B) ∈ S :=
  ⟨PROB_1.th4 hS, PROB_1.th5 hS, fun A _B hA hB =>
    ⟨(def1 hS.1).mp hS.2.2.1 A hA, PROB_1.th3 hS hA hB, redef_cap_elem hS hA hB⟩⟩

-- ============================================================================
-- Def4 (measure_zero of M) and Theorems 12–14
-- ============================================================================

/-- MEASURE1:def 4 (Def4): Mode measure_zero of M for a Measure M of S. -/
def isMeasureZero (S M A : TarskiSet.{u}) : Prop :=
  A ∈ S ∧ FUNCT_1.apply M A = ∅

theorem def4 (S M A : TarskiSet.{u}) :
    isMeasureZero S M A ↔ A ∈ S ∧ FUNCT_1.apply M A = ∅ := Iff.rfl

/-- Existence of measure_zero of M: ∅ is a measure_zero of M. -/
theorem measureZero_exists {X S M : TarskiSet.{u}}
    (hS : PROB_1.isFieldSubset X S) (hM : isMeasure S M) :
    ∃ A, isMeasureZero S M A :=
  ⟨∅, PROB_1.th4 hS, hM.2.2.2⟩

/-- MEASURE1:12: Any measurable subset of a measure-zero set has measure zero. -/
theorem th12 {X S M A B : TarskiSet.{u}}
    (hS : PROB_1.isFieldSubset X S) (hM : isMeasure S M)
    (hA : A ∈ S) (hB : isMeasureZero S M B) (hAB : A ⊆ B) :
    isMeasureZero S M A := by
  refine ⟨hA, ?_⟩
  have hle : FUNCT_1.apply M A ≤ᵉ (∅ : TarskiSet.{u}) := by
    rw [← hB.2]; exact th8 hS hM hA hB.1 hAB
  have hge : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply M A :=
    (def2 (isFieldSubset_nonempty hS) hM.1).mp hM.2.1 A hA
  exact XXREAL_0.th1 (funcOf_apply_isExtReal hM.1 hA) zero_isExtReal hle hge

/-- MEASURE1:13: Union, intersection, and difference of measure-zero sets have measure zero. -/
theorem th13 {X S M A B : TarskiSet.{u}}
    (hS : PROB_1.isFieldSubset X S) (hM : isMeasure S M)
    (hA : isMeasureZero S M A) (hB : isMeasureZero S M B) :
    isMeasureZero S M (A ∪ B) ∧ isMeasureZero S M (A ∩ B) ∧ isMeasureZero S M (A \ B) := by
  have hABu : (A ∪ B) ∈ S := PROB_1.th3 hS hA.1 hB.1
  have hABi : (A ∩ B) ∈ S := redef_cap_elem hS hA.1 hB.1
  have hABd : (A \ B) ∈ S := th6 hS hA.1 hB.1
  have hzu : isMeasureZero S M (A ∪ B) := by
    refine ⟨hABu, ?_⟩
    have hle : FUNCT_1.apply M (A ∪ B) ≤ᵉ (∅ : TarskiSet.{u}) := by
      have h := th10 hS hM hA.1 hB.1
      rwa [hA.2, hB.2, XXREAL_3.th4 zero_isExtReal] at h
    have hge : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply M (A ∪ B) :=
      (def2 (isFieldSubset_nonempty hS) hM.1).mp hM.2.1 (A ∪ B) hABu
    exact XXREAL_0.th1 (funcOf_apply_isExtReal hM.1 hABu) zero_isExtReal hle hge
  exact ⟨hzu, th12 hS hM hABi hA XBOOLE_1.th17, th12 hS hM hABd hA XBOOLE_1.th36⟩

/-- MEASURE1:14: Modifying a measurable set by a measure-zero set preserves its measure. -/
theorem th14 {X S M A B : TarskiSet.{u}}
    (hS : PROB_1.isFieldSubset X S) (hM : isMeasure S M)
    (hA : A ∈ S) (hB : isMeasureZero S M B) :
    FUNCT_1.apply M (A ∪ B) = FUNCT_1.apply M A ∧
    FUNCT_1.apply M (A ∩ B) = ∅ ∧
    FUNCT_1.apply M (A \ B) = FUNCT_1.apply M A := by
  have hABu : (A ∪ B) ∈ S := PROB_1.th3 hS hA hB.1
  have hABi : (A ∩ B) ∈ S := redef_cap_elem hS hA hB.1
  have hABd : (A \ B) ∈ S := th6 hS hA hB.1
  have hu : FUNCT_1.apply M (A ∪ B) = FUNCT_1.apply M A := by
    have hle : FUNCT_1.apply M (A ∪ B) ≤ᵉ FUNCT_1.apply M A := by
      have h := th10 hS hM hA hB.1
      rwa [hB.2, XXREAL_3.th4 (funcOf_apply_isExtReal hM.1 hA)] at h
    have hge : FUNCT_1.apply M A ≤ᵉ FUNCT_1.apply M (A ∪ B) :=
      th8 hS hM hA hABu XBOOLE_1.th7
    exact XXREAL_0.th1 (funcOf_apply_isExtReal hM.1 hABu) (funcOf_apply_isExtReal hM.1 hA) hle hge
  have hi : FUNCT_1.apply M (A ∩ B) = ∅ := by
    have hsub : (A ∩ B) ⊆ B := by rw [XBOOLE_0.inter_comm]; exact XBOOLE_1.th17
    exact (th12 hS hM hABi hB hsub).2
  have hd : FUNCT_1.apply M (A \ B) = FUNCT_1.apply M A := by
    have hdisj : XBOOLE_0.misses (A \ B) (A ∩ B) := by
      rw [XBOOLE_0.def7]
      apply eq_of_mem; intro x
      rw [XBOOLE_0.def4, XBOOLE_0.def5, XBOOLE_0.def4]
      exact ⟨fun ⟨⟨_, hnb⟩, ⟨_, hb⟩⟩ => absurd hb hnb, fun h => absurd h (not_mem_empty x)⟩
    have hunion : A = (A \ B) ∪ (A ∩ B) := by
      rw [XBOOLE_0.union_comm]; exact XBOOLE_1.th51.symm
    have hadd : FUNCT_1.apply M A = FUNCT_1.apply M (A \ B) +ᵉ FUNCT_1.apply M (A ∩ B) :=
      calc FUNCT_1.apply M A
          = FUNCT_1.apply M ((A \ B) ∪ (A ∩ B)) := congrArg (FUNCT_1.apply M) hunion
        _ = FUNCT_1.apply M (A \ B) +ᵉ FUNCT_1.apply M (A ∩ B) := hM.2.2.1 (A \ B) (A ∩ B) hABd hABi hdisj
    rw [hadd, hi, XXREAL_3.th4 (funcOf_apply_isExtReal hM.1 hABd)]
  exact ⟨hu, hi, hd⟩

-- ============================================================================
-- Theorems 15–21 and Mode N_Sub_set_fam of X
-- ============================================================================

/-- MEASURE1:15 (Th15): Constant sequence NAT → bool X with range {A}. -/
theorem th15 {X A : TarskiSet.{u}} (hA : A ⊆ X) :
    ∃ F, FUNCT_2.isFunctionOf F NUMBERS.NAT (ZFMISC_1.bool X) ∧
      RELAT_1.rng F = TARSKI.singleton A := by
  let F := FUNCOP_1.mapsTo (NUMBERS.NAT : TarskiSet.{u}) A
  have hAb : A ∈ ZFMISC_1.bool X := (ZFMISC_1.def1 X A).mpr hA
  exact ⟨F, mapsTo_isFunctionOf hAb, FUNCOP_1.th8 nat_ne_empty⟩

/-- MEASURE1:16 (Th16): Constant function NAT → {A}. -/
theorem th16 (A : TarskiSet.{u}) :
    ∃ F, FUNCT_2.isFunctionOf F NUMBERS.NAT (TARSKI.singleton A) ∧
      ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) → FUNCT_1.apply F n = A := by
  let F := FUNCOP_1.mapsTo (NUMBERS.NAT : TarskiSet.{u}) A
  have hAs : A ∈ TARSKI.singleton A := (TARSKI.def1 A A).mpr rfl
  exact ⟨F, mapsTo_isFunctionOf hAs, fun _ hn => FUNCOP_1.th7 hn⟩

/-- Mode N_Sub_set_fam of X: non-empty countable Subset-Family of X. -/
def isNSubSetFam (X M : TarskiSet.{u}) : Prop :=
  SETFAM_1.isSubsetFamily M X ∧ M ≠ ∅ ∧ CARD_3.isCountable M

/-- Registration: Existence of a non-empty countable Subset-Family of X. -/
theorem reg_nSubSetFam_exists (X : TarskiSet.{u}) :
    ∃ M, isNSubSetFam X M := by
  refine ⟨TARSKI.singleton (∅ : TarskiSet.{u}), ?_, ?_, ?_⟩
  · intro x hx
    rw [(TARSKI.def1 ∅ x).mp hx]
    exact (ZFMISC_1.def1 X ∅).mpr (empty_sub X)
  · exact nonempty_of_mem ((TARSKI.def1 ∅ ∅).mpr rfl)
  · exact CARD_3.finite_isCountable (FINSET_1.singleton_isFinite ∅)

/-- MEASURE1:17 (Th17): Sequence NAT → bool X with F.0 = A, F.1 = B, F.n = C for 1 < n. -/
theorem th17 {X A B C : TarskiSet.{u}} (hA : A ⊆ X) (hB : B ⊆ X) (hC : C ⊆ X) :
    ∃ F, FUNCT_2.isFunctionOf F NUMBERS.NAT (ZFMISC_1.bool X) ∧
      RELAT_1.rng F = ENUMSET1.enumset3 A B C ∧
      FUNCT_1.apply F (∅ : TarskiSet.{u}) = A ∧
      FUNCT_1.apply F FUNCT_3.one = B ∧
      ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) → (FUNCT_3.one : TarskiSet.{u}) <ᵉ n →
        FUNCT_1.apply F n = C := by
  let g : TarskiSet.{u} → TarskiSet.{u} := fun n =>
    if n = ∅ then A else if n = FUNCT_3.one then B else C
  have hg : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) → g n ∈ ZFMISC_1.bool X := by
    intro n _
    dsimp [g]
    by_cases h0 : n = ∅
    · rw [ite_eq_left h0]; exact (ZFMISC_1.def1 X A).mpr hA
    · rw [ite_eq_right h0]
      by_cases h1 : n = FUNCT_3.one
      · rw [ite_eq_left h1]; exact (ZFMISC_1.def1 X B).mpr hB
      · rw [ite_eq_right h1]; exact (ZFMISC_1.def1 X C).mpr hC
  obtain ⟨F, hF, hFapp⟩ := FUNCT_2.sch_Lambda1 NUMBERS.NAT (ZFMISC_1.bool X) g hg
  have hF0 : FUNCT_1.apply F (∅ : TarskiSet.{u}) = A := by
    rw [hFapp ∅ NUMBERS.zero_mem_NAT]; dsimp [g]; rw [ite_eq_left rfl]
  have h1ne0 : (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := Ne.symm zero_lt_one.2
  have hF1 : FUNCT_1.apply F FUNCT_3.one = B := by
    rw [hFapp FUNCT_3.one one_mem_NAT]; dsimp [g]; rw [ite_eq_right h1ne0, ite_eq_left rfl]
  have hFgt1 : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) → (FUNCT_3.one : TarskiSet.{u}) <ᵉ n →
      FUNCT_1.apply F n = C := by
    intro n hn hgt
    have hn0 : n ≠ ∅ := by
      intro h; rw [h] at hgt
      exact hgt.2 (XXREAL_0.th1 one_isExtReal zero_isExtReal hgt.1 (NAT_1.nat_nonneg one_isNatural))
    have hn1 : n ≠ FUNCT_3.one := Ne.symm hgt.2
    rw [hFapp n hn]; dsimp [g]; rw [ite_eq_right hn0, ite_eq_right hn1]
  have hrng : RELAT_1.rng F = ENUMSET1.enumset3 A B C := by
    apply eq_of_mem; intro y
    rw [FUNCT_1.def3 hF.1.1.2, funcOf_dom (bool_ne_empty X) hF, ENUMSET1.def1]
    constructor
    · rintro ⟨n, hn, rfl⟩
      rcases nat_cases_0_1_gt1 hn with h0 | h1 | hgt
      · rw [h0]; exact Or.inl hF0
      · rw [h1]; exact Or.inr (Or.inl hF1)
      · exact Or.inr (Or.inr (hFgt1 n hn hgt))
    · rintro (h | h | h)
      · rw [h]; exact ⟨∅, NUMBERS.zero_mem_NAT, hF0.symm⟩
      · rw [h]; exact ⟨FUNCT_3.one, one_mem_NAT, hF1.symm⟩
      · rw [h]; exact ⟨FUNCT_3.one +ᶜ FUNCT_3.one, two_mem_NAT, (hFgt1 _ two_mem_NAT one_lt_two).symm⟩
  exact ⟨F, hF, hrng, hF0, hF1, hFgt1⟩

/-- MEASURE1:18: {A, B, ∅} is an N_Sub_set_fam of X for A, B ⊆ X. -/
theorem th18 {X A B : TarskiSet.{u}} (hA : A ⊆ X) (hB : B ⊆ X) :
    isNSubSetFam X (ENUMSET1.enumset3 A B ∅) := by
  refine ⟨th3 hA hB (empty_sub X), ?_, ?_⟩
  · exact nonempty_of_mem ((ENUMSET1.def1 A B ∅ A).mpr (Or.inl rfl))
  · obtain ⟨F, hF, hrng, _, _, _⟩ := th17 hA hB (empty_sub X)
    exact (CARD_3.th93 _).mpr ⟨F, hF.1.1, funcOf_dom (bool_ne_empty X) hF, by rw [hrng]⟩

/-- MEASURE1:19 (Th19): Sequence NAT → bool X with F.0 = A, F.n = B for 0 < n. -/
theorem th19 {X A B : TarskiSet.{u}} (hA : A ⊆ X) (hB : B ⊆ X) :
    ∃ F, FUNCT_2.isFunctionOf F NUMBERS.NAT (ZFMISC_1.bool X) ∧
      RELAT_1.rng F = TARSKI.upair A B ∧
      FUNCT_1.apply F (∅ : TarskiSet.{u}) = A ∧
      ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) → (∅ : TarskiSet.{u}) <ᵉ n →
        FUNCT_1.apply F n = B := by
  let g : TarskiSet.{u} → TarskiSet.{u} := fun n => if n = ∅ then A else B
  have hg : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) → g n ∈ ZFMISC_1.bool X := by
    intro n _; dsimp [g]
    by_cases h0 : n = ∅
    · rw [ite_eq_left h0]; exact (ZFMISC_1.def1 X A).mpr hA
    · rw [ite_eq_right h0]; exact (ZFMISC_1.def1 X B).mpr hB
  obtain ⟨F, hF, hFapp⟩ := FUNCT_2.sch_Lambda1 NUMBERS.NAT (ZFMISC_1.bool X) g hg
  have hF0 : FUNCT_1.apply F (∅ : TarskiSet.{u}) = A := by
    rw [hFapp ∅ NUMBERS.zero_mem_NAT]; dsimp [g]; rw [ite_eq_left rfl]
  have hFgt0 : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) → (∅ : TarskiSet.{u}) <ᵉ n →
      FUNCT_1.apply F n = B := by
    intro n hn hgt
    rw [hFapp n hn]; dsimp [g]; rw [ite_eq_right (Ne.symm hgt.2)]
  have hrng : RELAT_1.rng F = TARSKI.upair A B := by
    apply eq_of_mem; intro y
    rw [FUNCT_1.def3 hF.1.1.2, funcOf_dom (bool_ne_empty X) hF, TARSKI.def2]
    constructor
    · rintro ⟨n, hn, rfl⟩
      rcases nat_cases_gt_zero hn with h0 | hgt
      · rw [h0]; exact Or.inl hF0
      · exact Or.inr (hFgt0 n hn hgt)
    · rintro (h | h)
      · rw [h]; exact ⟨∅, NUMBERS.zero_mem_NAT, hF0.symm⟩
      · rw [h]; exact ⟨FUNCT_3.one, one_mem_NAT, (hFgt0 FUNCT_3.one one_mem_NAT zero_lt_one).symm⟩
  exact ⟨F, hF, hrng, hF0, hFgt0⟩

/-- MEASURE1:20: {A, B} is an N_Sub_set_fam of X for A, B ⊆ X. -/
theorem th20 {X A B : TarskiSet.{u}} (hA : A ⊆ X) (hB : B ⊆ X) :
    isNSubSetFam X (TARSKI.upair A B) := by
  refine ⟨th2 hA hB, ?_, ?_⟩
  · exact nonempty_of_mem ((TARSKI.def2 A B A).mpr (Or.inl rfl))
  · obtain ⟨F, hF, hrng, _, _⟩ := th19 hA hB
    exact (CARD_3.th93 _).mpr ⟨F, hF.1.1, funcOf_dom (bool_ne_empty X) hF, by rw [hrng]⟩

/-- MEASURE1:21 (Th21): If S is N_Sub_set_fam of X, then X \ S is N_Sub_set_fam of X. -/
theorem th21 {X S : TarskiSet.{u}} (hS : isNSubSetFam X S) :
    isNSubSetFam X (complFamily X S) := by
  refine ⟨SETFAM_1.complement_isSubsetFamily X S, complFamily_nonempty hS.1 hS.2.1, ?_⟩
  obtain ⟨f, hf, hdom, hsub⟩ := (CARD_3.th93 S).mp hS.2.2
  let g : TarskiSet.{u} → TarskiSet.{u} := fun n => X \ FUNCT_1.apply f n
  have hg : ∀ n, n ∈ (ORDINAL1.omega : TarskiSet.{u}) → g n ∈ ZFMISC_1.bool X :=
    fun n _ => (ZFMISC_1.def1 X (g n)).mpr XBOOLE_1.th36
  obtain ⟨F, hF, hFapp⟩ := FUNCT_2.sch_Lambda1 ORDINAL1.omega (ZFMISC_1.bool X) g hg
  refine (CARD_3.th93 _).mpr ⟨F, hF.1.1, funcOf_dom (bool_ne_empty X) hF, ?_⟩
  intro B hBC
  have hBX : B ⊆ X := elem_sub_of_subsetFamily (SETFAM_1.complement_isSubsetFamily X S) hBC
  have hcB : (X \ B) ∈ S := (SETFAM_1.def7 hBX).mp hBC
  obtain ⟨n, hn, hfn⟩ := (FUNCT_1.def3 hf.2).mp (hsub (X \ B) hcB)
  have hnw : n ∈ (ORDINAL1.omega : TarskiSet.{u}) := hdom ▸ hn
  refine (FUNCT_1.def3 hF.1.1.2).mpr ⟨n, (funcOf_dom (bool_ne_empty X) hF).symm ▸ hnw, ?_⟩
  rw [hFapp n hnw]
  dsimp [g]
  rw [← hfn, compl_compl_eq hBX]

-- ============================================================================
-- Def5 (sigma-additive family), Registrations, and Theorem 22
-- ============================================================================

/-- MEASURE1:def 5 (Def5): IT is sigma-additive for Subset-Family of X. -/
def isSigmaAdditiveFam (X IT : TarskiSet.{u}) : Prop :=
  ∀ M, isNSubSetFam X M → M ⊆ IT → TARSKI.union M ∈ IT

theorem def5 (X IT : TarskiSet.{u}) :
    isSigmaAdditiveFam X IT ↔
      ∀ M, isNSubSetFam X M → M ⊆ IT → TARSKI.union M ∈ IT := Iff.rfl

/-- Registration: Existence of non-empty compl-closed sigma-additive Subset-Family of X. -/
theorem reg_complClosed_sigmaAdditiveFam_exists (X : TarskiSet.{u}) :
    ∃ S, SETFAM_1.isSubsetFamily S X ∧ S ≠ ∅ ∧
      PROB_1.isComplClosed X S ∧ isSigmaAdditiveFam X S := by
  let S := TARSKI.upair (∅ : TarskiSet.{u}) X
  have hS : SETFAM_1.isSubsetFamily S X := th2 (empty_sub X) (TARSKI.subset_refl X)
  refine ⟨S, hS, nonempty_of_mem ((TARSKI.def2 ∅ X ∅).mpr (Or.inl rfl)), ?_, ?_⟩
  · intro A _ hA
    rcases (TARSKI.def2 ∅ X A).mp hA with h | h
    · rw [h]
      have hX0 : X \ (∅ : TarskiSet.{u}) = X := by
        apply eq_of_mem; intro x; rw [XBOOLE_0.def5]
        exact ⟨And.left, fun hx => ⟨hx, not_mem_empty x⟩⟩
      rw [hX0]; exact (TARSKI.def2 ∅ X X).mpr (Or.inr rfl)
    · rw [h]
      have hXX : X \ X = (∅ : TarskiSet.{u}) := by
        apply eq_of_mem; intro x; rw [XBOOLE_0.def5]
        exact ⟨fun ⟨h1, h2⟩ => absurd h1 h2, fun hx => absurd hx (not_mem_empty x)⟩
      rw [hXX]; exact (TARSKI.def2 ∅ X ∅).mpr (Or.inl rfl)
  · intro M hM hMS
    by_cases hXM : X ∈ M
    · have hu : TARSKI.union M = X := by
        apply eq_of_mem; intro x
        rw [TARSKI.def4]
        constructor
        · rintro ⟨A, hxA, hAM⟩; exact elem_sub_of_subsetFamily hM.1 hAM x hxA
        · intro hx; exact ⟨X, hx, hXM⟩
      rw [hu]; exact (TARSKI.def2 ∅ X X).mpr (Or.inr rfl)
    · have hu : TARSKI.union M = ∅ := by
        apply eq_of_mem; intro x
        rw [TARSKI.def4]
        refine ⟨?_, fun h => absurd h (not_mem_empty x)⟩
        rintro ⟨A, hxA, hAM⟩
        rcases (TARSKI.def2 ∅ X A).mp (hMS A hAM) with h | h
        · rw [h] at hxA; exact hxA
        · rw [h] at hAM; exact absurd hAM hXM
      rw [hu]; exact (TARSKI.def2 ∅ X ∅).mpr (Or.inl rfl)

/-- Registration: compl-closed sigma-multiplicative -> sigma-additive for Subset-Family of X. -/
theorem reg_complClosed_sigmaMultiplicative_sigmaAdditive {X S : TarskiSet.{u}}
    (hS : SETFAM_1.isSubsetFamily S X)
    (hcompl : PROB_1.isComplClosed X S) (hmul : PROB_1.isSigmaMultiplicative X S) :
    isSigmaAdditiveFam X S := by
  intro M hM hMS
  obtain ⟨f, hf, hdom, hsub⟩ := (CARD_3.th93 M).mp hM.2.2
  obtain ⟨A0, hA0⟩ := XBOOLE_0.th7 hM.2.1
  let g : TarskiSet.{u} → TarskiSet.{u} := fun n =>
    if FUNCT_1.apply f n ∈ M then X \ FUNCT_1.apply f n else X \ A0
  have hg_pos : ∀ n, FUNCT_1.apply f n ∈ M → g n = X \ FUNCT_1.apply f n :=
    fun _ h => ite_eq_left h
  have hg_neg : ∀ n, FUNCT_1.apply f n ∉ M → g n = X \ A0 :=
    fun _ h => ite_eq_right h
  have hg : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) → g n ∈ ZFMISC_1.bool X := by
    intro n _
    by_cases h : FUNCT_1.apply f n ∈ M
    · rw [hg_pos n h]; exact (ZFMISC_1.def1 X _).mpr XBOOLE_1.th36
    · rw [hg_neg n h]; exact (ZFMISC_1.def1 X _).mpr XBOOLE_1.th36
  obtain ⟨G, hG, hGapp⟩ := FUNCT_2.sch_Lambda1 NUMBERS.NAT (ZFMISC_1.bool X) g hg
  have hGrng : RELAT_1.rng G ⊆ S := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hG.1.1.2).mp hy
    have hnN : n ∈ (NUMBERS.NAT : TarskiSet.{u}) := funcOf_dom (bool_ne_empty X) hG ▸ hn
    rw [hGapp n hnN]
    by_cases h : FUNCT_1.apply f n ∈ M
    · rw [hg_pos n h]; exact (def1 hS).mp hcompl _ (hMS _ h)
    · rw [hg_neg n h]; exact (def1 hS).mp hcompl _ (hMS _ hA0)
  have hinter : PROB_1.Intersection X G ∈ S := hmul G hG hGrng
  have hci : (X \ PROB_1.Intersection X G) ∈ S := (def1 hS).mp hcompl _ hinter
  have heq : TARSKI.union M = X \ PROB_1.Intersection X G := by
    apply eq_of_mem; intro x
    rw [TARSKI.def4, XBOOLE_0.def5, PROB_1.th13 hG]
    constructor
    · rintro ⟨A, hxA, hAM⟩
      have hAX : A ⊆ X := elem_sub_of_subsetFamily hM.1 hAM
      refine ⟨hAX x hxA, ?_⟩
      intro hall
      obtain ⟨n, hn, hfn⟩ := (FUNCT_1.def3 hf.2).mp (hsub A hAM)
      have hnN : n ∈ (NUMBERS.NAT : TarskiSet.{u}) := by change n ∈ ORDINAL1.omega; rw [← hdom]; exact hn
      have hfnM : FUNCT_1.apply f n ∈ M := hfn ▸ hAM
      have hxn : x ∈ FUNCT_1.apply G n := hall n hnN
      rw [hGapp n hnN, hg_pos n hfnM, ← hfn] at hxn
      exact ((XBOOLE_0.def5 X A x).mp hxn).2 hxA
    · rintro ⟨hxX, hnot⟩
      exact Classical.byContradiction fun hex => by
        apply hnot
        intro n hnN
        rw [hGapp n hnN]
        by_cases h : FUNCT_1.apply f n ∈ M
        · rw [hg_pos n h]; exact (XBOOLE_0.def5 X _ x).mpr ⟨hxX, fun hx => hex ⟨_, hx, h⟩⟩
        · rw [hg_neg n h]; exact (XBOOLE_0.def5 X _ x).mpr ⟨hxX, fun hx => hex ⟨A0, hx, hA0⟩⟩
  rw [heq]; exact hci

/-- Registration: every SigmaField of X is non-empty. -/
theorem reg_sigmaField_nonempty {X S : TarskiSet.{u}} (hS : PROB_1.isSigmaField X S) :
    S ≠ ∅ := hS.2.1

/-- MEASURE1:22 (Th22): Characterization of SigmaField of X via complement closure
and closure under countable intersections meet M. -/
theorem th22 {X S : TarskiSet.{u}}
    (hS : SETFAM_1.isSubsetFamily S X) (hne : S ≠ ∅) :
    ((∀ A, A ∈ S → (X \ A) ∈ S) ∧
     (∀ M, isNSubSetFam X M → M ⊆ S → SETFAM_1.meet M ∈ S)) ↔
    PROB_1.isSigmaField X S := by
  constructor
  · rintro ⟨hcompl, hmeet⟩
    refine ⟨hS, hne, (def1 hS).mpr hcompl, ?_⟩
    intro A1 hA1 hrng
    have hM : isNSubSetFam X (RELAT_1.rng A1) := by
      refine ⟨XBOOLE_1.th1 hrng hS, ?_, ?_⟩
      · exact nonempty_of_mem
          ((FUNCT_1.def3 hA1.1.1.2).mpr ⟨∅, (funcOf_dom (bool_ne_empty X) hA1).symm ▸ NUMBERS.zero_mem_NAT, rfl⟩)
      · exact (CARD_3.th93 _).mpr
          ⟨A1, hA1.1.1, funcOf_dom (bool_ne_empty X) hA1, TARSKI.subset_refl _⟩
    have hm : SETFAM_1.meet (RELAT_1.rng A1) ∈ S := hmeet _ hM hrng
    have heq : PROB_1.Intersection X A1 = SETFAM_1.meet (RELAT_1.rng A1) := by
      apply eq_of_mem; intro x
      rw [PROB_1.th13 hA1, SETFAM_1.def1 hM.2.1]
      constructor
      · intro hx B hB
        obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hA1.1.1.2).mp hB
        exact hx n (funcOf_dom (bool_ne_empty X) hA1 ▸ hn)
      · intro hx n hn
        exact hx (FUNCT_1.apply A1 n)
          ((FUNCT_1.def3 hA1.1.1.2).mpr ⟨n, (funcOf_dom (bool_ne_empty X) hA1).symm ▸ hn, rfl⟩)
    rw [heq]; exact hm
  · intro hSF
    have hcompl : ∀ A, A ∈ S → (X \ A) ∈ S := (def1 hS).mp hSF.2.2.1
    refine ⟨hcompl, ?_⟩
    intro M hM hMS
    have hsig : isSigmaAdditiveFam X S :=
      reg_complClosed_sigmaMultiplicative_sigmaAdditive hS hSF.2.2.1 hSF.2.2.2
    have hCM : isNSubSetFam X (complFamily X M) := th21 hM
    have hCMsub : complFamily X M ⊆ S := by
      intro B hBC
      have hBX : B ⊆ X := elem_sub_of_subsetFamily (SETFAM_1.complement_isSubsetFamily X M) hBC
      have hcB : (X \ B) ∈ S := hMS _ ((SETFAM_1.def7 hBX).mp hBC)
      have hccB : (X \ (X \ B)) ∈ S := hcompl _ hcB
      rwa [compl_compl_eq hBX] at hccB
    have hu : TARSKI.union (complFamily X M) ∈ S := hsig _ hCM hCMsub
    have hcu : (X \ TARSKI.union (complFamily X M)) ∈ S := hcompl _ hu
    rwa [← (th4 hM.1 hM.2.1).1] at hcu

/-- Registration: sigma-additive compl-closed -> cup-closed for non-empty Subset-Family of X. -/
theorem reg_sigmaAdditive_complClosed_cupClosed {X S : TarskiSet.{u}}
    (hS : SETFAM_1.isSubsetFamily S X) (_hne : S ≠ ∅)
    (hsig : isSigmaAdditiveFam X S) (_hcompl : PROB_1.isComplClosed X S) :
    FINSUB_1.isCupClosed S := by
  intro A B hA hB
  have hAX : A ⊆ X := elem_sub_of_subsetFamily hS hA
  have hBX : B ⊆ X := elem_sub_of_subsetFamily hS hB
  have hM : isNSubSetFam X (TARSKI.upair A B) := th20 hAX hBX
  have hMS : TARSKI.upair A B ⊆ S := fun x hx => by
    rcases (TARSKI.def2 A B x).mp hx with h | h
    · rw [h]; exact hA
    · rw [h]; exact hB
  have hu : TARSKI.union (TARSKI.upair A B) ∈ S := hsig _ hM hMS
  rwa [ZFMISC_1.th75] at hu

private theorem sigmaField_isFieldSubset {X S : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) : PROB_1.isFieldSubset X S := by
  have hcup := reg_sigmaAdditive_complClosed_cupClosed hS.1 hS.2.1
    (reg_complClosed_sigmaMultiplicative_sigmaAdditive hS.1 hS.2.2.1 hS.2.2.2) hS.2.2.1
  exact ⟨hS.1, hS.2.1, hS.2.2.1, reg_cupClosed_complClosed_capClosed hS.1 hcup hS.2.2.1⟩

-- ============================================================================
-- Sep_Sequence of S, Registrations, and Theorems 23–28
-- ============================================================================

/-- Mode Sep_Sequence of S: disjoint_valued Function of NAT, S. -/
def isSepSequence (S F : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf F NUMBERS.NAT S ∧ PROB_2.isDisjointValued F

/-- Registration: Existence of a Sep_Sequence of S (the constant-empty sequence). -/
theorem reg_sepSequence_exists {X S : TarskiSet.{u}} (hS : PROB_1.isSigmaField X S) :
    ∃ F, isSepSequence S F := by
  have h0S : (∅ : TarskiSet.{u}) ∈ S := PROB_1.th4 (sigmaField_isFieldSubset hS)
  let F := FUNCOP_1.mapsTo (NUMBERS.NAT : TarskiSet.{u}) (∅ : TarskiSet.{u})
  have hF : FUNCT_2.isFunctionOf F NUMBERS.NAT S := mapsTo_isFunctionOf h0S
  refine ⟨F, hF, ?_⟩
  intro x y _
  by_cases hx : x ∈ (NUMBERS.NAT : TarskiSet.{u})
  · rw [FUNCOP_1.th7 hx]; exact XBOOLE_0.misses_symm XBOOLE_1.th65
  · have hnd : x ∉ RELAT_1.dom F := by rw [funcOf_dom hS.2.1 hF]; exact hx
    rw [(FUNCT_1.def2).2 hnd]; exact XBOOLE_0.misses_symm XBOOLE_1.th65

/-- Redefinition: rng F is a non-empty Subset-Family of X for F : Function of NAT, S. -/
theorem redef_rng_isNonEmptySubsetFamily {X S F : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hF : FUNCT_2.isFunctionOf F NUMBERS.NAT S) :
    SETFAM_1.isSubsetFamily (RELAT_1.rng F) X ∧ RELAT_1.rng F ≠ ∅ := by
  refine ⟨XBOOLE_1.th1 (funcOf_rng_sub hF) hS.1, ?_⟩
  exact nonempty_of_mem
    ((FUNCT_1.def3 hF.1.1.2).mpr ⟨∅, (funcOf_dom hS.2.1 hF).symm ▸ NUMBERS.zero_mem_NAT, rfl⟩)

/-- MEASURE1:23 (Th23): rng F is an N_Sub_set_fam of X for F : Function of NAT, S. -/
theorem th23 {X S F : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hF : FUNCT_2.isFunctionOf F NUMBERS.NAT S) :
    isNSubSetFam X (RELAT_1.rng F) := by
  obtain ⟨hsub, hne⟩ := redef_rng_isNonEmptySubsetFamily hS hF
  exact ⟨hsub, hne, (CARD_3.th93 _).mpr ⟨F, hF.1.1, funcOf_dom hS.2.1 hF, TARSKI.subset_refl _⟩⟩

/-- MEASURE1:24 (Th24): union (rng F) ∈ S for F : Function of NAT, S. -/
theorem th24 {X S F : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hF : FUNCT_2.isFunctionOf F NUMBERS.NAT S) :
    TARSKI.union (RELAT_1.rng F) ∈ S :=
  reg_complClosed_sigmaMultiplicative_sigmaAdditive hS.1 hS.2.2.1 hS.2.2.2
    (RELAT_1.rng F) (th23 hS hF) (funcOf_rng_sub hF)

/-- MEASURE1:25 (Th25): Composition of a nonnegative M : S → ExtREAL with F : Y → S
is nonnegative. -/
theorem th25 {Y S F M : TarskiSet.{u}}
    (hY : Y ≠ ∅) (hS : S ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F Y S) (hM : FUNCT_2.isFunctionOf M S NUMBERS.ExtREAL)
    (hnn : SUPINF_2.isNonNegativeRel M) :
    SUPINF_2.isNonNegativeRel (RELAT_1.comp F M) := by
  have hC := comp_isFunctionOf hS extREAL_ne_empty hF hM
  refine (def2 hY hC).mpr fun y hy => ?_
  rw [comp_apply hS extREAL_ne_empty hF hM hy]
  exact (def2 hS hM).mp hnn (FUNCT_1.apply F y) (funcOf_apply_mem hS hF hy)

/-- MEASURE1:26 (Th26): Existence of M : S → ExtREAL taking a on ∅ and b on A ≠ ∅. -/
theorem th26 {X S a b : TarskiSet.{u}}
    (_hS : PROB_1.isSigmaField X S)
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) :
    ∃ M, FUNCT_2.isFunctionOf M S NUMBERS.ExtREAL ∧
      ∀ A, A ∈ S → (A = ∅ → FUNCT_1.apply M A = a) ∧ (A ≠ ∅ → FUNCT_1.apply M A = b) := by
  let g : TarskiSet.{u} → TarskiSet.{u} := fun A => if A = ∅ then a else b
  have hg : ∀ A, A ∈ S → g A ∈ (NUMBERS.ExtREAL : TarskiSet.{u}) := by
    intro A _; dsimp [g]
    by_cases h0 : A = ∅
    · rw [ite_eq_left h0]; exact (XXREAL_0.def1 _).mp ha
    · rw [ite_eq_right h0]; exact (XXREAL_0.def1 _).mp hb
  obtain ⟨M, hM, hMapp⟩ := FUNCT_2.sch_Lambda1 S NUMBERS.ExtREAL g hg
  refine ⟨M, hM, fun A hA => ⟨fun h0 => ?_, fun hne => ?_⟩⟩
  · rw [hMapp A hA]; dsimp [g]; rw [ite_eq_left h0]
  · rw [hMapp A hA]; dsimp [g]; rw [ite_eq_right hne]

/-- MEASURE1:27: Existence of M : S → ExtREAL taking 0. on ∅ and +infty on A ≠ ∅. -/
theorem th27 {X S : TarskiSet.{u}} (hS : PROB_1.isSigmaField X S) :
    ∃ M, FUNCT_2.isFunctionOf M S NUMBERS.ExtREAL ∧
      ∀ A, A ∈ S →
        (A = ∅ → FUNCT_1.apply M A = ∅) ∧
        (A ≠ ∅ → FUNCT_1.apply M A = XXREAL_0.posInfty) :=
  th26 hS zero_isExtReal XXREAL_0.posInfty_isExtReal

/-- MEASURE1:28 (Th28): Existence of the identically-zero M : S → ExtREAL. -/
theorem th28 {X S : TarskiSet.{u}} (hS : PROB_1.isSigmaField X S) :
    ∃ M, FUNCT_2.isFunctionOf M S NUMBERS.ExtREAL ∧
      ∀ A, A ∈ S → FUNCT_1.apply M A = ∅ := by
  obtain ⟨M, hM, hMapp⟩ := th26 hS zero_isExtReal zero_isExtReal
  refine ⟨M, hM, fun A hA => ?_⟩
  by_cases h0 : A = ∅
  · exact (hMapp A hA).1 h0
  · exact (hMapp A hA).2 h0

-- ============================================================================
-- Def6 (sigma-additive measure), sigma_Measure of S, and Theorems 29–38
-- ============================================================================

/-- MEASURE1:def 6 (Def6): F is sigma-additive for F : Function of S, ExtREAL. -/
def isSigmaAdditive (S F : TarskiSet.{u}) : Prop :=
  ∀ s, isSepSequence S s →
    SUPINF_2.SUMF (RELAT_1.comp s F) = FUNCT_1.apply F (TARSKI.union (RELAT_1.rng s))

theorem def6 (S F : TarskiSet.{u}) :
    isSigmaAdditive S F ↔
      ∀ s, isSepSequence S s →
        SUPINF_2.SUMF (RELAT_1.comp s F) = FUNCT_1.apply F (TARSKI.union (RELAT_1.rng s)) :=
  Iff.rfl

/-- Mode sigma_Measure of S: nonnegative sigma-additive zeroed Function of S, ExtREAL. -/
def isSigmaMeasure (S M : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf M S NUMBERS.ExtREAL ∧
    SUPINF_2.isNonNegativeRel M ∧
    isSigmaAdditive S M ∧
    VALUED_0.isZeroed M

/-- Registration: Existence of a sigma_Measure of S (the identically-zero measure). -/
theorem reg_sigmaMeasure_exists {X S : TarskiSet.{u}} (hS : PROB_1.isSigmaField X S) :
    ∃ M, isSigmaMeasure S M := by
  obtain ⟨M, hM, hMapp⟩ := th28 hS
  have hnn : SUPINF_2.isNonNegativeRel M :=
    (def2 hS.2.1 hM).mpr fun A hA => by rw [hMapp A hA]; exact XXREAL_0.le_refl zero_isExtReal
  refine ⟨M, hM, hnn, ?_, hMapp ∅ (PROB_1.th4 (sigmaField_isFieldSubset hS))⟩
  intro F hF
  have hC := comp_isFunctionOf hS.2.1 extREAL_ne_empty hF.1 hM
  have hCnn := th25 nat_ne_empty hS.2.1 hF.1 hM hnn
  have hC0 : ∀ r, r ∈ (NUMBERS.NAT : TarskiSet.{u}) → (∅ : TarskiSet.{u}) ≤ᵉ r →
      FUNCT_1.apply (RELAT_1.comp F M) r = ∅ := by
    intro r hr _
    rw [comp_apply hS.2.1 extREAL_ne_empty hF.1 hM hr]
    exact hMapp _ (funcOf_apply_mem hS.2.1 hF.1 hr)
  rw [SUPINF_2.th48 hC hCnn ORDINAL1.empty_isNatural hC0,
      (SUPINF_2.th44 hC).1,
      hC0 ∅ NUMBERS.zero_mem_NAT (XXREAL_0.le_refl zero_isExtReal),
      hMapp _ (th24 hS hF.1)]

/-- MEASURE1:29 (Th29): Every sigma_Measure of S is a Measure of S. -/
theorem th29 {X S M : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hM : isSigmaMeasure S M) :
    isMeasure S M := by
  refine ⟨hM.1, hM.2.1, ?_, hM.2.2.2⟩
  intro A B hA hB hdisj
  have h0S : (∅ : TarskiSet.{u}) ∈ S := PROB_1.th4 (sigmaField_isFieldSubset hS)
  let g : TarskiSet.{u} → TarskiSet.{u} := fun n =>
    if n = ∅ then A else if n = FUNCT_3.one then B else ∅
  have hg : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) → g n ∈ S := by
    intro n _; dsimp [g]
    by_cases h0 : n = ∅
    · rw [ite_eq_left h0]; exact hA
    · rw [ite_eq_right h0]
      by_cases h1 : n = FUNCT_3.one
      · rw [ite_eq_left h1]; exact hB
      · rw [ite_eq_right h1]; exact h0S
  obtain ⟨F, hF, hFapp⟩ := FUNCT_2.sch_Lambda1 NUMBERS.NAT S g hg
  have h1ne0 : (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := Ne.symm zero_lt_one.2
  have hF0 : FUNCT_1.apply F (∅ : TarskiSet.{u}) = A := by
    rw [hFapp ∅ NUMBERS.zero_mem_NAT]; dsimp [g]; rw [ite_eq_left rfl]
  have hF1 : FUNCT_1.apply F FUNCT_3.one = B := by
    rw [hFapp FUNCT_3.one one_mem_NAT]; dsimp [g]; rw [ite_eq_right h1ne0, ite_eq_left rfl]
  have hFgt1 : ∀ n, n ∈ (NUMBERS.NAT : TarskiSet.{u}) → (FUNCT_3.one : TarskiSet.{u}) <ᵉ n →
      FUNCT_1.apply F n = ∅ := by
    intro n hn hgt
    have hn0 : n ≠ ∅ := by
      intro h; rw [h] at hgt
      exact hgt.2 (XXREAL_0.th1 one_isExtReal zero_isExtReal hgt.1 (NAT_1.nat_nonneg one_isNatural))
    rw [hFapp n hn]; dsimp [g]; rw [ite_eq_right hn0, ite_eq_right (Ne.symm hgt.2)]
  have hFsep : isSepSequence S F := by
    refine ⟨hF, ?_⟩
    intro x y hxy
    by_cases hx : x ∈ (NUMBERS.NAT : TarskiSet.{u})
    · by_cases hy : y ∈ (NUMBERS.NAT : TarskiSet.{u})
      · rcases nat_cases_0_1_gt1 hx with hx0 | hx1 | hgx
        · rcases nat_cases_0_1_gt1 hy with hy0 | hy1 | hgy
          · exact absurd (hx0.trans hy0.symm) hxy
          · rw [hx0, hy1, hF0, hF1]; exact hdisj
          · rw [hFgt1 y hy hgy]; exact XBOOLE_1.th65
        · rcases nat_cases_0_1_gt1 hy with hy0 | hy1 | hgy
          · rw [hx1, hy0, hF1, hF0]; exact XBOOLE_0.misses_symm hdisj
          · exact absurd (hx1.trans hy1.symm) hxy
          · rw [hFgt1 y hy hgy]; exact XBOOLE_1.th65
        · rw [hFgt1 x hx hgx]; exact XBOOLE_0.misses_symm XBOOLE_1.th65
      · have hnd : y ∉ RELAT_1.dom F := by rw [funcOf_dom hS.2.1 hF]; exact hy
        rw [(FUNCT_1.def2).2 hnd]; exact XBOOLE_1.th65
    · have hnd : x ∉ RELAT_1.dom F := by rw [funcOf_dom hS.2.1 hF]; exact hx
      rw [(FUNCT_1.def2).2 hnd]; exact XBOOLE_0.misses_symm XBOOLE_1.th65
  have hrng : RELAT_1.rng F = ENUMSET1.enumset3 A B ∅ := by
    apply eq_of_mem; intro y
    rw [FUNCT_1.def3 hF.1.1.2, funcOf_dom hS.2.1 hF, ENUMSET1.def1]
    constructor
    · rintro ⟨n, hn, rfl⟩
      rcases nat_cases_0_1_gt1 hn with h0 | h1 | hgt
      · rw [h0]; exact Or.inl hF0
      · rw [h1]; exact Or.inr (Or.inl hF1)
      · exact Or.inr (Or.inr (hFgt1 n hn hgt))
    · rintro (h | h | h)
      · rw [h]; exact ⟨∅, NUMBERS.zero_mem_NAT, hF0.symm⟩
      · rw [h]; exact ⟨FUNCT_3.one, one_mem_NAT, hF1.symm⟩
      · rw [h]; exact ⟨FUNCT_3.one +ᶜ FUNCT_3.one, two_mem_NAT, (hFgt1 _ two_mem_NAT one_lt_two).symm⟩
  have hC := comp_isFunctionOf hS.2.1 extREAL_ne_empty hF hM.1
  have hCnn := th25 nat_ne_empty hS.2.1 hF hM.1 hM.2.1
  have hCzero : ∀ r, r ∈ (NUMBERS.NAT : TarskiSet.{u}) →
      ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) ≤ᵉ r →
      FUNCT_1.apply (RELAT_1.comp F M) r = ∅ := by
    intro r hr hle
    have hgt1 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ r :=
      ext_lt_of_lt_of_le one_isExtReal
        (XREAL_0.real_isExtReal (mem_NAT_isReal two_mem_NAT))
        (XREAL_0.real_isExtReal (mem_NAT_isReal hr))
        one_lt_two hle
    rw [comp_apply hS.2.1 extREAL_ne_empty hF hM.1 hr, hFgt1 r hr hgt1]
    exact hM.2.2.2
  have hsum := hM.2.2.1 F hFsep
  rw [hrng, th1, ZFMISC_1.th75] at hsum
  rw [← hsum, SUPINF_2.th48 hC hCnn two_isNatural hCzero]
  have hstep1 := (SUPINF_2.th44 hC).2 FUNCT_3.one one_isNatural
  have hstep0 := (SUPINF_2.th44 hC).2 ∅ ORDINAL1.empty_isNatural
  rw [real_zero_add one_isReal] at hstep0
  rw [hstep1, hstep0, (SUPINF_2.th44 hC).1,
      hCzero _ two_mem_NAT (XXREAL_0.le_refl (XREAL_0.real_isExtReal (mem_NAT_isReal two_mem_NAT))),
      comp_apply hS.2.1 extREAL_ne_empty hF hM.1 NUMBERS.zero_mem_NAT,
      comp_apply hS.2.1 extREAL_ne_empty hF hM.1 one_mem_NAT,
      hF0, hF1,
      XXREAL_3.th4 XXREAL_3.extAdd_isExtReal]

/-- MEASURE1:30: Additivity of a sigma_Measure. -/
theorem th30 {X S M A B : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hM : isSigmaMeasure S M)
    (hA : A ∈ S) (hB : B ∈ S) (hdisj : XBOOLE_0.misses A B) :
    FUNCT_1.apply M (A ∪ B) = FUNCT_1.apply M A +ᵉ FUNCT_1.apply M B :=
  (th29 hS hM).2.2.1 A B hA hB hdisj

/-- MEASURE1:31 (Th31): Monotonicity of a sigma_Measure. -/
theorem th31 {X S M A B : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hM : isSigmaMeasure S M)
    (hA : A ∈ S) (hB : B ∈ S) (hAB : A ⊆ B) :
    FUNCT_1.apply M A ≤ᵉ FUNCT_1.apply M B :=
  th8 (sigmaField_isFieldSubset hS) (th29 hS hM) hA hB hAB

/-- MEASURE1:32: Subtraction for a sigma_Measure. -/
theorem th32 {X S M A B : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hM : isSigmaMeasure S M)
    (hA : A ∈ S) (hB : B ∈ S) (hAB : A ⊆ B)
    (hfin : FUNCT_1.apply M A <ᵉ XXREAL_0.posInfty) :
    FUNCT_1.apply M (B \ A) = FUNCT_1.apply M B -ᵉ FUNCT_1.apply M A :=
  th9 (sigmaField_isFieldSubset hS) (th29 hS hM) hA hB hAB hfin

/-- MEASURE1:33 (Th33): Finite subadditivity of a sigma_Measure. -/
theorem th33 {X S M A B : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hM : isSigmaMeasure S M)
    (hA : A ∈ S) (hB : B ∈ S) :
    FUNCT_1.apply M (A ∪ B) ≤ᵉ FUNCT_1.apply M A +ᵉ FUNCT_1.apply M B :=
  th10 (sigmaField_isFieldSubset hS) (th29 hS hM) hA hB

/-- MEASURE1:34: Basic closure properties of S : SigmaField of X carrying a sigma_Measure. -/
theorem th34 {X S M : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hM : isSigmaMeasure S M) :
    (∅ : TarskiSet.{u}) ∈ S ∧ X ∈ S ∧
      ∀ A B, A ∈ S → B ∈ S → (X \ A) ∈ S ∧ (A ∪ B) ∈ S ∧ (A ∩ B) ∈ S :=
  th11 (sigmaField_isFieldSubset hS) (th29 hS hM)

/-- MEASURE1:35: Countable union and intersection of a subfamily T ⊆ S lie in S. -/
theorem th35 {X S M T : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (_hM : isSigmaMeasure S M)
    (hT : isNSubSetFam X T) (hTS : ∀ A, A ∈ T → A ∈ S) :
    TARSKI.union T ∈ S ∧ SETFAM_1.meet T ∈ S :=
  ⟨reg_complClosed_sigmaMultiplicative_sigmaAdditive hS.1 hS.2.2.1 hS.2.2.2 T hT hTS,
   ((th22 hS.1 hS.2.1).mpr hS).2 T hT hTS⟩

/-- MEASURE1:def 7 (Def7): Mode measure_zero of M for a sigma_Measure M of S. -/
def isSigmaMeasureZero (S M A : TarskiSet.{u}) : Prop :=
  A ∈ S ∧ FUNCT_1.apply M A = ∅

theorem def7 (S M A : TarskiSet.{u}) :
    isSigmaMeasureZero S M A ↔ A ∈ S ∧ FUNCT_1.apply M A = ∅ := Iff.rfl

/-- Existence of measure_zero of M for a sigma_Measure: ∅ has measure zero. -/
theorem sigmaMeasureZero_exists {X S M : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hM : isSigmaMeasure S M) :
    ∃ A, isSigmaMeasureZero S M A :=
  ⟨∅, PROB_1.th4 (sigmaField_isFieldSubset hS), hM.2.2.2⟩

/-- MEASURE1:36: Measurable subset of a measure-zero set has measure zero (sigma_Measure). -/
theorem th36 {X S M A B : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hM : isSigmaMeasure S M)
    (hA : A ∈ S) (hB : isSigmaMeasureZero S M B) (hAB : A ⊆ B) :
    isSigmaMeasureZero S M A :=
  th12 (sigmaField_isFieldSubset hS) (th29 hS hM) hA hB hAB

/-- MEASURE1:37: Union, intersection, difference of measure-zero sets have measure zero (sigma_Measure). -/
theorem th37 {X S M A B : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hM : isSigmaMeasure S M)
    (hA : isSigmaMeasureZero S M A) (hB : isSigmaMeasureZero S M B) :
    isSigmaMeasureZero S M (A ∪ B) ∧ isSigmaMeasureZero S M (A ∩ B) ∧ isSigmaMeasureZero S M (A \ B) :=
  th13 (sigmaField_isFieldSubset hS) (th29 hS hM) hA hB

/-- MEASURE1:38: Modifying a measurable set by a measure-zero set preserves its measure (sigma_Measure). -/
theorem th38 {X S M A B : TarskiSet.{u}}
    (hS : PROB_1.isSigmaField X S) (hM : isSigmaMeasure S M)
    (hA : A ∈ S) (hB : isSigmaMeasureZero S M B) :
    FUNCT_1.apply M (A ∪ B) = FUNCT_1.apply M A ∧
    FUNCT_1.apply M (A ∩ B) = ∅ ∧
    FUNCT_1.apply M (A \ B) = FUNCT_1.apply M A :=
  th14 (sigmaField_isFieldSubset hS) (th29 hS hM) hA hB

end MEASURE1
