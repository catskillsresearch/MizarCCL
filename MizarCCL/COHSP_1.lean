module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ENUMSET1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.CARD_3
public import MizarCCL.NUMBERS
public import MizarCCL.NAT_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSET_1
public import MizarCCL.FINSUB_1
public import MizarCCL.CLASSES1
public import MizarCCL.COH_SP
public import MizarCCL.EQREL_1
public import MizarCCL.PBOOLE
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_5
public import MizarCCL.AXIOMS

/-
Copyright (c) 1995-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/

/-!
# COHSP_1 — Continuous, Stable, and Linear Maps of Coherence Spaces

Faithful 1–1 Lean 4 translation of Mizar MML article `COHSP_1`
("Continuous, Stable, and Linear Maps of Coherence Spaces" by Grzegorz Bancerek).
-/

@[expose] public section

namespace COHSP_1

universe u

-- ============================================================================
-- Small local set helpers
-- ============================================================================

private theorem mem_empty_false {x : TarskiSet.{u}} (h : x ∈ (∅ : TarskiSet.{u})) : False :=
  (XBOOLE_0.empty_iff x).mp h

private theorem subset_refl (A : TarskiSet.{u}) : A ⊆ A := fun _ h => h

private theorem subset_trans {A B C : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ C) : A ⊆ C :=
  fun x hx => h2 x (h1 x hx)

private theorem subset_antisymm {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  TARSKI.th1 fun x => ⟨h1 x, h2 x⟩

private theorem empty_sub (A : TarskiSet.{u}) : (∅ : TarskiSet.{u}) ⊆ A :=
  fun _ h => False.elim (mem_empty_false h)

private theorem mem_singleton_iff {x y : TarskiSet.{u}} : x ∈ TARSKI.singleton y ↔ x = y :=
  TARSKI.def1 y x

private theorem mem_upair_iff {x a b : TarskiSet.{u}} : x ∈ TARSKI.upair a b ↔ x = a ∨ x = b :=
  TARSKI.def2 a b x

private theorem mem_union_iff {x A B : TarskiSet.{u}} : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B :=
  XBOOLE_0.def3 A B x

private theorem mem_inter_iff {x A B : TarskiSet.{u}} : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B :=
  XBOOLE_0.def4 A B x

private theorem mem_Union_iff {x A : TarskiSet.{u}} : x ∈ TARSKI.union A ↔ ∃ Y, x ∈ Y ∧ Y ∈ A :=
  TARSKI.def4 A x

private theorem union_self (A : TarskiSet.{u}) : A ∪ A = A :=
  subset_antisymm (fun _ h => (mem_union_iff.mp h).elim id id) (fun _ h => mem_union_iff.mpr (Or.inl h))

private theorem inter_self (A : TarskiSet.{u}) : A ∩ A = A :=
  subset_antisymm (fun _ h => (mem_inter_iff.mp h).1) (fun _ h => mem_inter_iff.mpr ⟨h, h⟩)

private theorem union_comm (A B : TarskiSet.{u}) : A ∪ B = B ∪ A :=
  subset_antisymm
    (fun _ h => mem_union_iff.mpr ((mem_union_iff.mp h).symm))
    (fun _ h => mem_union_iff.mpr ((mem_union_iff.mp h).symm))

private theorem inter_comm (A B : TarskiSet.{u}) : A ∩ B = B ∩ A :=
  subset_antisymm
    (fun _ h => mem_inter_iff.mpr (mem_inter_iff.mp h).symm)
    (fun _ h => mem_inter_iff.mpr (mem_inter_iff.mp h).symm)

private theorem id_isTolerance (X : TarskiSet.{u}) : EQREL_1.isTolerance X (RELAT_1.id X) := by
  have h := EQREL_1.th3 X
  refine ⟨h.1, h.2.1, ?_, h.2.2.1⟩
  intro x hx
  have hxX : x ∈ X := by
    rcases mem_union_iff.mp hx with hdom | hrng
    · obtain ⟨y, hy⟩ := (RELAT_1.dom_iff (RELAT_1.id X) x).mp hdom
      exact ((RELAT_1.def10 X x y).mp hy).1
    · obtain ⟨y, hy⟩ := (RELAT_1.rng_iff (RELAT_1.id X) x).mp hrng
      have ⟨hyX, hyx⟩ := (RELAT_1.def10 X y x).mp hy
      exact hyx ▸ hyX
  exact (RELAT_1.def10 X x x).mpr ⟨hxX, rfl⟩

-- ============================================================================
-- Section 1: Directed Sets (Lm1, Def1–Def8, Th1–Th16, Scheme, Lm2–Lm3)
-- ============================================================================

/-- `COHSP_1:Lm1` — if `f : X → Y` and `y ∈ f.x`, then `y ∈ union Y`. -/
theorem lm1 {X Y f x y : TarskiSet.{u}} (hYne : Y ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f X Y) (hx : x ∈ X) (hy : y ∈ FUNCT_1.apply f x) :
    y ∈ TARSKI.union Y := by
  have hdom : RELAT_1.dom f = X := FUNCT_2.functionOf_dom_eq hf hYne
  have hfxY : FUNCT_1.apply f x ∈ Y :=
    (ZFMISC_1.th87.mp (hf.1.2 _ ((FUNCT_1.th1 hf.1.1.2).mpr ⟨hdom.symm ▸ hx, rfl⟩))).2
  exact mem_Union_iff.mpr ⟨FUNCT_1.apply f x, hy, hfxY⟩

/-- `COHSP_1:def 1` — compatibility of `binary_complete` without the redundant `A ⊆ X` assumption. -/
theorem def1 (X : TarskiSet.{u}) :
    COH_SP.isBinaryComplete X ↔
      ∀ A, (∀ a b, a ∈ A → b ∈ A → a ∪ b ∈ X) → TARSKI.union A ∈ X := by
  constructor
  · intro hBC A hA
    have hAsub : A ⊆ X := fun a ha => by
      have h := hA a a ha ha
      rwa [union_self] at h
    exact hBC A hAsub hA
  · intro h A _ hA
    exact h A hA

/-- Registration: there exists a finite Coherence_Space (`{{}}`). -/
theorem exists_finite_CoherenceSpace :
    ∃ C : TarskiSet.{u}, FINSET_1.isFinite C ∧ COH_SP.isCoherenceSpace C :=
  ⟨TARSKI.singleton (∅ : TarskiSet.{u}), FINSET_1.singleton_isFinite _, COH_SP.th3⟩

/-- `COHSP_1:def 2` — `FlatCoh X = CohSp (id X)`. -/
noncomputable def FlatCoh (X : TarskiSet.{u}) : TarskiSet.{u} :=
  COH_SP.CohSp X (RELAT_1.id X)

/-- `COHSP_1:def 3` — `Sub_of_Fin X = {x ∈ X : x is finite}`. -/
noncomputable def Sub_of_Fin (X : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep X FINSET_1.isFinite

/-- `COHSP_1:def 3` specification. -/
theorem def3 (X x : TarskiSet.{u}) :
    x ∈ Sub_of_Fin X ↔ x ∈ X ∧ FINSET_1.isFinite x :=
  AXIOMS.sep_iff X FINSET_1.isFinite x

theorem Sub_of_Fin_sub (X : TarskiSet.{u}) : Sub_of_Fin X ⊆ X :=
  fun _ hx => ((def3 X _).mp hx).1

/-- `COHSP_1:1` — `x ∈ FlatCoh X ↔ x = {} ∨ ∃ y, x = {y} ∧ y ∈ X`. -/
theorem th1 (X x : TarskiSet.{u}) :
    x ∈ FlatCoh X ↔ x = (∅ : TarskiSet.{u}) ∨ ∃ y, x = TARSKI.singleton y ∧ y ∈ X := by
  have hT := id_isTolerance X
  rw [FlatCoh, COH_SP.def3 hT x]
  constructor
  · intro h
    by_cases he : x = (∅ : TarskiSet.{u})
    · exact Or.inl he
    · right
      obtain ⟨y, hyx⟩ := XBOOLE_0.th7 he
      refine ⟨y, ?_, ?_⟩
      · apply subset_antisymm
        · intro z hzx
          have hpair : TARSKI.pair y z ∈ RELAT_1.id X := h y z hyx hzx
          have ⟨_, hyz⟩ := (RELAT_1.def10 X y z).mp hpair
          exact mem_singleton_iff.mpr hyz.symm
        · intro z hz
          rw [mem_singleton_iff.mp hz]; exact hyx
      · have hpair : TARSKI.pair y y ∈ RELAT_1.id X := h y y hyx hyx
        exact ((RELAT_1.def10 X y y).mp hpair).1
  · intro h a b ha hb
    rcases h with rfl | ⟨y, rfl, hyX⟩
    · exact False.elim (mem_empty_false ha)
    · rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb]
      exact (RELAT_1.def10 X y y).mpr ⟨hyX, rfl⟩

/-- `COHSP_1:2` — `union (FlatCoh X) = X`. -/
theorem th2 (X : TarskiSet.{u}) : TARSKI.union (FlatCoh X) = X := by
  apply subset_antisymm
  · intro x hx
    obtain ⟨Y, hxY, hYF⟩ := mem_Union_iff.mp hx
    rcases (th1 X Y).mp hYF with rfl | ⟨y, rfl, hyX⟩
    · exact False.elim (mem_empty_false hxY)
    · rwa [mem_singleton_iff.mp hxY]
  · intro x hx
    exact mem_Union_iff.mpr ⟨TARSKI.singleton x, mem_singleton_iff.mpr rfl,
      (th1 X _).mpr (Or.inr ⟨x, rfl, hx⟩)⟩

/-- `COHSP_1:3` — if `X` is finite and subset-closed, then `Sub_of_Fin X = X`. -/
theorem th3 {X : TarskiSet.{u}} (hfin : FINSET_1.isFinite X) (hsc : CLASSES1.isSubsetClosed X) :
    Sub_of_Fin X = X := by
  apply subset_antisymm (Sub_of_Fin_sub X)
  intro x hxX
  refine (def3 X x).mpr ⟨hxX, ?_⟩
  -- For every y ∈ x, {y} ∈ X (by subset-closedness), so x embeds into X via y ↦ {y}, hence x is finite.
  have hsub : AXIOMS.sep X (fun s => ∃ y, y ∈ x ∧ s = TARSKI.singleton y) ⊆ X :=
    fun _ hs => ((AXIOMS.sep_iff _ _ _).mp hs).1
  have hSfin : FINSET_1.isFinite (AXIOMS.sep X (fun s => ∃ y, y ∈ x ∧ s = TARSKI.singleton y)) :=
    FINSET_1.subset_isFinite hsub hfin
  -- Map each {y} ∈ S to y via TARSKI.union: union {y} = y, so x = union '' S is finite
  let S := AXIOMS.sep X (fun s => ∃ y, y ∈ x ∧ s = TARSKI.singleton y)
  let f := AXIOMS.sep (ZFMISC_1.product S x) (fun p => ∃ y, y ∈ x ∧ p = TARSKI.pair (TARSKI.singleton y) y)
  have hfrel : RELAT_1.isRelation f := fun p hp => by
    obtain ⟨_, y, _, rfl⟩ := (AXIOMS.sep_iff _ _ p).mp hp; exact ⟨TARSKI.singleton y, y, rfl⟩
  have hflike : FUNCT_1.isFunctionLike f := by
    intro a b1 b2 h1 h2
    obtain ⟨_, y1, _, heq1⟩ := (AXIOMS.sep_iff _ _ _).mp h1
    obtain ⟨_, y2, _, heq2⟩ := (AXIOMS.sep_iff _ _ _).mp h2
    have h1' := XTUPLE_0.th1 heq1
    have h2' := XTUPLE_0.th1 heq2
    have hsing : TARSKI.singleton y1 = TARSKI.singleton y2 := h1'.1.symm.trans h2'.1
    have hy12 : y1 = y2 := mem_singleton_iff.mp (hsing ▸ mem_singleton_iff.mpr rfl)
    rw [h1'.2, h2'.2, hy12]
  have hdom_sub : RELAT_1.dom f ⊆ S := fun s hs => by
    obtain ⟨b, hb⟩ := (RELAT_1.dom_iff f s).mp hs
    exact (ZFMISC_1.th87.mp ((AXIOMS.sep_iff _ _ _).mp hb).1).1
  have hrng_eq : RELAT_1.rng f = x := by
    apply subset_antisymm
    · intro y hy
      obtain ⟨a, ha⟩ := (RELAT_1.rng_iff f y).mp hy
      exact (ZFMISC_1.th87.mp ((AXIOMS.sep_iff _ _ _).mp ha).1).2
    · intro y hy
      have hsingX : TARSKI.singleton y ∈ X := hsc x (TARSKI.singleton y) hxX
        (fun z hz => by rw [mem_singleton_iff.mp hz]; exact hy)
      have hsingS : TARSKI.singleton y ∈ S := (AXIOMS.sep_iff _ _ _).mpr ⟨hsingX, y, hy, rfl⟩
      refine (RELAT_1.rng_iff f y).mpr ⟨TARSKI.singleton y, ?_⟩
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hsingS, hy⟩, y, hy, rfl⟩
  have hdom_fin : FINSET_1.isFinite (RELAT_1.dom f) := FINSET_1.subset_isFinite hdom_sub hSfin
  have himg_eq : RELAT_1.image f (RELAT_1.dom f) = x := by
    rw [← hrng_eq]
    apply subset_antisymm
    · intro y hy
      obtain ⟨a, hpair, _⟩ := (RELAT_1.def13 f (RELAT_1.dom f) y).mp hy
      exact (RELAT_1.rng_iff f y).mpr ⟨a, hpair⟩
    · intro y hy
      obtain ⟨a, hpair⟩ := (RELAT_1.rng_iff f y).mp hy
      exact (RELAT_1.def13 f (RELAT_1.dom f) y).mpr ⟨a, hpair, (RELAT_1.dom_iff f a).mpr ⟨y, hpair⟩⟩
  rw [← himg_eq]
  exact FINSET_1.image_isFinite ⟨hfrel, hflike⟩ hdom_fin

/-- Registration: `{{}}`, `bool X`, and `FlatCoh X` are Coherence_Spaces. -/
theorem singleton_empty_isCoherenceSpace :
    COH_SP.isCoherenceSpace (TARSKI.singleton (∅ : TarskiSet.{u})) := COH_SP.th3

theorem bool_isCoherenceSpace (X : TarskiSet.{u}) :
    COH_SP.isCoherenceSpace (ZFMISC_1.bool X) := COH_SP.th2 X

theorem FlatCoh_isCoherenceSpace (X : TarskiSet.{u}) :
    COH_SP.isCoherenceSpace (FlatCoh X) :=
  COH_SP.CohSp_isCoherenceSpace (id_isTolerance X)

/-- Registration: if `C` is nonempty and subset-closed, then `Sub_of_Fin C` is nonempty and subset-closed. -/
theorem Sub_of_Fin_nonempty_subsetClosed {C : TarskiSet.{u}}
    (hCne : C ≠ ∅) (hCsc : CLASSES1.isSubsetClosed C) :
    Sub_of_Fin C ≠ ∅ ∧ CLASSES1.isSubsetClosed (Sub_of_Fin C) := by
  obtain ⟨c, hc⟩ := XBOOLE_0.th7 hCne
  have hempty : (∅ : TarskiSet.{u}) ∈ C := hCsc c ∅ hc (empty_sub c)
  refine ⟨fun h => mem_empty_false (h ▸ (def3 C ∅).mpr ⟨hempty, FINSET_1.empty_isFinite⟩), ?_⟩
  intro x y hx hyx
  have ⟨hxC, hxfin⟩ := (def3 C x).mp hx
  exact (def3 C y).mpr ⟨hCsc x y hxC hyx, FINSET_1.subset_isFinite hyx hxfin⟩

/-- `COHSP_1:4` — `Web {{}} = {}`. -/
theorem th4 : COH_SP.Web (TARSKI.singleton (∅ : TarskiSet.{u})) = (∅ : TarskiSet.{u}) := by
  apply subset_antisymm _ (empty_sub _)
  intro p hp
  have hT := COH_SP.Web_isTolerance (TARSKI.singleton (∅ : TarskiSet.{u}))
  have hU : TARSKI.union (TARSKI.singleton (∅ : TarskiSet.{u})) = (∅ : TarskiSet.{u}) :=
    ZFMISC_1.th25
  have hprod := hT.1 p hp
  rw [hU] at hprod
  obtain ⟨a, b, ha, _, _⟩ := (ZFMISC_1.def2 _ _ p).mp hprod
  exact False.elim (mem_empty_false ha)

/-- `COHSP_1:sch MinimalElementwrtIncl` — every finite set `a ∈ A` satisfying `P` contains an inclusion-minimal element of `A` satisfying `P`. -/
theorem sch_MinimalElementwrtIncl {a0 A : TarskiSet.{u}} (P : TarskiSet.{u} → Prop)
    (ha0A : a0 ∈ A) (hPa0 : P a0) (ha0fin : FINSET_1.isFinite a0) :
    ∃ a, a ∈ A ∧ P a ∧ ∀ b, b ∈ A → P b → b ⊆ a → b = a := by
  have key : ∀ B, FINSET_1.isFinite B →
      ∀ (Q : TarskiSet.{u} → Prop),
      (∃ b, b ⊆ B ∧ Q b) →
      ∃ a, a ⊆ B ∧ Q a ∧ ∀ c, c ⊆ a → Q c → c = a := by
    intro B hBfin
    refine FINSET_1.sch_Finite
      (fun S => ∀ (Q : TarskiSet.{u} → Prop), (∃ b, b ⊆ S ∧ Q b) →
        ∃ a, a ⊆ S ∧ Q a ∧ ∀ c, c ⊆ a → Q c → c = a) hBfin ?_ ?_
    · intro Q ⟨b, hb0, hQb⟩
      have hb : b = ∅ := subset_antisymm hb0 (empty_sub b)
      subst hb
      exact ⟨∅, empty_sub _, hQb, fun c hc _ => subset_antisymm hc (empty_sub c)⟩
    · intro x S _ _ ih Q ⟨b, hbSx, hQb⟩
      by_cases hexS : ∃ d, d ⊆ S ∧ Q d
      · obtain ⟨a, haS, hQa, hmin⟩ := ih Q hexS
        exact ⟨a, fun t ht => mem_union_iff.mpr (Or.inl (haS t ht)), hQa, hmin⟩
      · -- Every d with Q d and d ⊆ S ∪ {x} must contain x
        let Q' : TarskiSet.{u} → Prop := fun d => Q (d ∪ TARSKI.singleton x)
        have hb' : ∃ d, d ⊆ S ∧ Q' d := by
          let d := b \ TARSKI.singleton x
          have hdS : d ⊆ S := fun t ht => by
            have ⟨htb, htx⟩ := (XBOOLE_0.def5 b (TARSKI.singleton x) t).mp ht
            rcases mem_union_iff.mp (hbSx t htb) with htS | hts
            · exact htS
            · exact False.elim (htx hts)
          have hxb : x ∈ b := Classical.byContradiction fun hnx =>
            hexS ⟨b, fun t htb => (mem_union_iff.mp (hbSx t htb)).resolve_right
              (fun hts => hnx (mem_singleton_iff.mp hts ▸ htb)), hQb⟩
          have hdeq : d ∪ TARSKI.singleton x = b := by
            apply subset_antisymm
            · intro t ht
              rcases mem_union_iff.mp ht with htd | htx
              · exact ((XBOOLE_0.def5 b (TARSKI.singleton x) t).mp htd).1
              · rw [mem_singleton_iff.mp htx]; exact hxb
            · intro t htb
              by_cases htx : t = x
              · exact mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr htx))
              · exact mem_union_iff.mpr (Or.inl ((XBOOLE_0.def5 b (TARSKI.singleton x) t).mpr
                  ⟨htb, fun h => htx (mem_singleton_iff.mp h)⟩))
          exact ⟨d, hdS, by dsimp [Q']; rw [hdeq]; exact hQb⟩
        obtain ⟨a', ha'S, hQa', hmin'⟩ := ih Q' hb'
        refine ⟨a' ∪ TARSKI.singleton x, fun t ht => ?_, hQa', ?_⟩
        · rcases mem_union_iff.mp ht with hta' | htx
          · exact mem_union_iff.mpr (Or.inl (ha'S t hta'))
          · exact mem_union_iff.mpr (Or.inr htx)
        · intro c hca hQc
          have hxc : x ∈ c := Classical.byContradiction fun hnx =>
            hexS ⟨c, fun t htc => by
              rcases mem_union_iff.mp (hca t htc) with hta' | htx
              · exact ha'S t hta'
              · exact False.elim (hnx (mem_singleton_iff.mp htx ▸ htc)), hQc⟩
          let c' := c \ TARSKI.singleton x
          have hc'a' : c' ⊆ a' := fun t ht => by
            have ⟨htc, htx⟩ := (XBOOLE_0.def5 c (TARSKI.singleton x) t).mp ht
            exact (mem_union_iff.mp (hca t htc)).resolve_right htx
          have hc'eq : c' ∪ TARSKI.singleton x = c := by
            apply subset_antisymm
            · intro t ht
              rcases mem_union_iff.mp ht with htc' | htx
              · exact ((XBOOLE_0.def5 c (TARSKI.singleton x) t).mp htc').1
              · rw [mem_singleton_iff.mp htx]; exact hxc
            · intro t htc
              by_cases htx : t = x
              · exact mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr htx))
              · exact mem_union_iff.mpr (Or.inl ((XBOOLE_0.def5 c (TARSKI.singleton x) t).mpr
                  ⟨htc, fun h => htx (mem_singleton_iff.mp h)⟩))
          have hQc' : Q' c' := by dsimp [Q']; rw [hc'eq]; exact hQc
          have heq' : c' = a' := hmin' c' hc'a' hQc'
          rw [← hc'eq, heq']
  obtain ⟨a, _, ⟨haA, hPa⟩, hmin⟩ := key a0 ha0fin (fun x => x ∈ A ∧ P x) ⟨a0, subset_refl a0, ha0A, hPa0⟩
  exact ⟨a, haA, hPa, fun b hbA hPb hba => hmin b hba ⟨hbA, hPb⟩⟩

/-- Registration: every Coherence_Space has a finite element (`{}`). -/
theorem exists_finite_elem_CoherenceSpace {C : TarskiSet.{u}} (hC : COH_SP.isCoherenceSpace C) :
    ∃ a, a ∈ C ∧ FINSET_1.isFinite a :=
  ⟨∅, COH_SP.th1 hC, FINSET_1.empty_isFinite⟩

/-- `COHSP_1:def 4` — `X is c=directed`. -/
def isDirected (X : TarskiSet.{u}) : Prop :=
  ∀ Y, Y ⊆ X → FINSET_1.isFinite Y → ∃ a, TARSKI.union Y ⊆ a ∧ a ∈ X

/-- `COHSP_1:def 5` — `X is c=filtered`. -/
def isFiltered (X : TarskiSet.{u}) : Prop :=
  ∀ Y, Y ⊆ X → FINSET_1.isFinite Y → ∃ a, (∀ y, y ∈ Y → a ⊆ y) ∧ a ∈ X

/-- Registration: `c=directed → non empty`. -/
theorem isDirected_nonempty {X : TarskiSet.{u}} (hX : isDirected X) : X ≠ ∅ := by
  obtain ⟨a, _, haX⟩ := hX ∅ (empty_sub X) FINSET_1.empty_isFinite
  exact fun h => mem_empty_false (h ▸ haX)

/-- Registration: `c=filtered → non empty`. -/
theorem isFiltered_nonempty {X : TarskiSet.{u}} (hX : isFiltered X) : X ≠ ∅ := by
  obtain ⟨a, _, haX⟩ := hX ∅ (empty_sub X) FINSET_1.empty_isFinite
  exact fun h => mem_empty_false (h ▸ haX)

/-- `COHSP_1:5` — if `X` is `c=directed`, every pair `a, b ∈ X` has an upper bound `c ∈ X`. -/
theorem th5 {X : TarskiSet.{u}} (hX : isDirected X) {a b : TarskiSet.{u}}
    (ha : a ∈ X) (hb : b ∈ X) : ∃ c, a ∪ b ⊆ c ∧ c ∈ X := by
  have hsub : TARSKI.upair a b ⊆ X := fun z hz => by
    rcases mem_upair_iff.mp hz with rfl | rfl <;> assumption
  obtain ⟨c, hc, hcX⟩ := hX (TARSKI.upair a b) hsub (FINSET_1.upair_isFinite a b)
  rw [ZFMISC_1.th75] at hc
  exact ⟨c, hc, hcX⟩

/-- `COHSP_1:6` — nonempty `X` with pairwise upper bounds is `c=directed`. -/
theorem th6 {X : TarskiSet.{u}} (hXne : X ≠ ∅)
    (hpair : ∀ a b, a ∈ X → b ∈ X → ∃ c, a ∪ b ⊆ c ∧ c ∈ X) : isDirected X := by
  intro Y hYX hYfin
  refine FINSET_1.sch_Finite (fun B => ∃ a, TARSKI.union B ⊆ a ∧ a ∈ X) hYfin ?_ ?_
  · obtain ⟨a, ha⟩ := XBOOLE_0.th7 hXne
    exact ⟨a, fun z hz => by
      obtain ⟨Z, _, hZ⟩ := mem_Union_iff.mp hz; exact False.elim (mem_empty_false hZ), ha⟩
  · intro x B hxY _ ⟨a, haB, haX⟩
    obtain ⟨c, hc, hcX⟩ := hpair a x haX (hYX x hxY)
    refine ⟨c, fun z hz => ?_, hcX⟩
    obtain ⟨Z, hzZ, hZ⟩ := mem_Union_iff.mp hz
    rcases mem_union_iff.mp hZ with hZB | hZx
    · exact hc z (mem_union_iff.mpr (Or.inl (haB z (mem_Union_iff.mpr ⟨Z, hzZ, hZB⟩))))
    · rw [mem_singleton_iff.mp hZx] at hzZ
      exact hc z (mem_union_iff.mpr (Or.inr hzZ))

/-- `COHSP_1:7` — if `X` is `c=filtered`, every pair `a, b ∈ X` has a lower bound `c ∈ X`. -/
theorem th7 {X : TarskiSet.{u}} (hX : isFiltered X) {a b : TarskiSet.{u}}
    (ha : a ∈ X) (hb : b ∈ X) : ∃ c, c ⊆ a ∩ b ∧ c ∈ X := by
  have hsub : TARSKI.upair a b ⊆ X := fun z hz => by
    rcases mem_upair_iff.mp hz with rfl | rfl <;> assumption
  obtain ⟨c, hc, hcX⟩ := hX (TARSKI.upair a b) hsub (FINSET_1.upair_isFinite a b)
  refine ⟨c, fun z hzc => mem_inter_iff.mpr ⟨hc a (mem_upair_iff.mpr (Or.inl rfl)) z hzc,
    hc b (mem_upair_iff.mpr (Or.inr rfl)) z hzc⟩, hcX⟩

/-- `COHSP_1:8` — nonempty `X` with pairwise lower bounds is `c=filtered`. -/
theorem th8 {X : TarskiSet.{u}} (hXne : X ≠ ∅)
    (hpair : ∀ a b, a ∈ X → b ∈ X → ∃ c, c ⊆ a ∩ b ∧ c ∈ X) : isFiltered X := by
  intro Y hYX hYfin
  refine FINSET_1.sch_Finite (fun B => ∃ a, (∀ y, y ∈ B → a ⊆ y) ∧ a ∈ X) hYfin ?_ ?_
  · obtain ⟨a, ha⟩ := XBOOLE_0.th7 hXne
    exact ⟨a, fun _ hy => False.elim (mem_empty_false hy), ha⟩
  · intro x B hxY _ ⟨a, haB, haX⟩
    obtain ⟨c, hc, hcX⟩ := hpair a x haX (hYX x hxY)
    refine ⟨c, fun y hy => ?_, hcX⟩
    rcases mem_union_iff.mp hy with hyB | hyx
    · exact subset_trans (fun z hz => (mem_inter_iff.mp (hc z hz)).1) (haB y hyB)
    · rw [mem_singleton_iff.mp hyx]
      exact fun z hz => (mem_inter_iff.mp (hc z hz)).2

/-- `COHSP_1:9` — `{x}` is both `c=directed` and `c=filtered`. -/
theorem th9 (x : TarskiSet.{u}) :
    isDirected (TARSKI.singleton x) ∧ isFiltered (TARSKI.singleton x) := by
  have hne : TARSKI.singleton x ≠ ∅ := fun h => mem_empty_false (h ▸ mem_singleton_iff.mpr rfl)
  refine ⟨th6 hne ?_, th8 hne ?_⟩
  · intro a b ha hb
    rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb, union_self]
    exact ⟨x, subset_refl x, mem_singleton_iff.mpr rfl⟩
  · intro a b ha hb
    rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb, inter_self]
    exact ⟨x, subset_refl x, mem_singleton_iff.mpr rfl⟩

/-- `COHSP_1:Lm2` — `union {x, y, x ∪ y} = x ∪ y`. -/
theorem lm2 (x y : TarskiSet.{u}) :
    TARSKI.union (ENUMSET1.enumset3 x y (x ∪ y)) = x ∪ y := by
  apply subset_antisymm
  · intro z hz
    obtain ⟨W, hzW, hW⟩ := mem_Union_iff.mp hz
    rcases (ENUMSET1.def1 x y (x ∪ y) W).mp hW with rfl | rfl | rfl
    · exact mem_union_iff.mpr (Or.inl hzW)
    · exact mem_union_iff.mpr (Or.inr hzW)
    · exact hzW
  · intro z hz
    exact mem_Union_iff.mpr ⟨x ∪ y, hz, (ENUMSET1.def1 x y (x ∪ y) _).mpr (Or.inr (Or.inr rfl))⟩

/-- `COHSP_1:10` — `{x, y, x ∪ y}` is `c=directed`. -/
theorem th10 (x y : TarskiSet.{u}) : isDirected (ENUMSET1.enumset3 x y (x ∪ y)) := by
  have hne : ENUMSET1.enumset3 x y (x ∪ y) ≠ ∅ :=
    fun h => mem_empty_false (h ▸ (ENUMSET1.def1 x y (x ∪ y) x).mpr (Or.inl rfl))
  refine th6 hne fun a b ha hb => ⟨x ∪ y, fun z hz => ?_, (ENUMSET1.def1 x y (x ∪ y) _).mpr (Or.inr (Or.inr rfl))⟩
  have hsub : ∀ w, w ∈ ENUMSET1.enumset3 x y (x ∪ y) → w ⊆ x ∪ y := fun w hw => by
    rcases (ENUMSET1.def1 x y (x ∪ y) w).mp hw with rfl | rfl | rfl
    · exact fun t ht => mem_union_iff.mpr (Or.inl ht)
    · exact fun t ht => mem_union_iff.mpr (Or.inr ht)
    · exact subset_refl _
  rcases mem_union_iff.mp hz with hza | hzb
  · exact hsub a ha z hza
  · exact hsub b hb z hzb

/-- `COHSP_1:11` — `{x, y, x ∩ y}` is `c=filtered`. -/
theorem th11 (x y : TarskiSet.{u}) : isFiltered (ENUMSET1.enumset3 x y (x ∩ y)) := by
  have hne : ENUMSET1.enumset3 x y (x ∩ y) ≠ ∅ :=
    fun h => mem_empty_false (h ▸ (ENUMSET1.def1 x y (x ∩ y) x).mpr (Or.inl rfl))
  refine th8 hne fun a b ha hb => ⟨x ∩ y, fun z hz => ?_, (ENUMSET1.def1 x y (x ∩ y) _).mpr (Or.inr (Or.inr rfl))⟩
  have hsup : ∀ w, w ∈ ENUMSET1.enumset3 x y (x ∩ y) → x ∩ y ⊆ w := fun w hw => by
    rcases (ENUMSET1.def1 x y (x ∩ y) w).mp hw with rfl | rfl | rfl
    · exact fun t ht => (mem_inter_iff.mp ht).1
    · exact fun t ht => (mem_inter_iff.mp ht).2
    · exact subset_refl _
  exact mem_inter_iff.mpr ⟨hsup a ha z hz, hsup b hb z hz⟩

/-- Registration: existence of a finite `c=directed` `c=filtered` set (and subset of any nonempty `C`). -/
theorem exists_directed_filtered_finite :
    ∃ A : TarskiSet.{u}, isDirected A ∧ isFiltered A ∧ FINSET_1.isFinite A :=
  ⟨TARSKI.singleton (∅ : TarskiSet.{u}), (th9 ∅).1, (th9 ∅).2, FINSET_1.singleton_isFinite _⟩

theorem exists_directed_filtered_finite_subset {C : TarskiSet.{u}} (hCne : C ≠ ∅) :
    ∃ A : TarskiSet.{u}, A ⊆ C ∧ isDirected A ∧ isFiltered A ∧ FINSET_1.isFinite A := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hCne
  exact ⟨TARSKI.singleton x, fun z hz => by rw [mem_singleton_iff.mp hz]; exact hx,
    (th9 x).1, (th9 x).2, FINSET_1.singleton_isFinite x⟩

/-- `COHSP_1:12` — `Fin X` is `c=directed` and `c=filtered`. -/
theorem th12 (X : TarskiSet.{u}) : isDirected (FINSUB_1.Fin X) ∧ isFiltered (FINSUB_1.Fin X) := by
  have hne : FINSUB_1.Fin X ≠ ∅ := fun h =>
    mem_empty_false (h ▸ (FINSUB_1.def5 X ∅).mpr ⟨empty_sub X, FINSET_1.empty_isFinite⟩)
  refine ⟨th6 hne ?_, th8 hne ?_⟩
  · intro a b ha hb
    have ⟨haX, hafin⟩ := (FINSUB_1.def5 X a).mp ha
    have ⟨hbX, hbfin⟩ := (FINSUB_1.def5 X b).mp hb
    exact ⟨a ∪ b, subset_refl _, (FINSUB_1.def5 X _).mpr
      ⟨fun z hz => by rcases mem_union_iff.mp hz with h | h; exact haX z h; exact hbX z h,
       FINSET_1.union_isFinite hafin hbfin⟩⟩
  · intro a b ha hb
    have ⟨haX, hafin⟩ := (FINSUB_1.def5 X a).mp ha
    exact ⟨a ∩ b, subset_refl _, (FINSUB_1.def5 X _).mpr
      ⟨fun z hz => haX z (mem_inter_iff.mp hz).1,
       FINSET_1.subset_isFinite (fun z hz => (mem_inter_iff.mp hz).1) hafin⟩⟩

/-- `COHSP_1:Lm3` — if `C` is nonempty and subset-closed and `a ∈ C`, then `Fin a ⊆ C`. -/
theorem lm3 {C a : TarskiSet.{u}} (hCsc : CLASSES1.isSubsetClosed C) (ha : a ∈ C) :
    FINSUB_1.Fin a ⊆ C :=
  fun x hx => hCsc a x ha ((FINSUB_1.def5 a x).mp hx).1

/-- Registration: every nonempty subset-closed `C` has a nonempty preBoolean subset (`Fin a`). -/
theorem exists_preBoolean_nonempty_subset {C : TarskiSet.{u}}
    (hCne : C ≠ ∅) (hCsc : CLASSES1.isSubsetClosed C) :
    ∃ A, A ⊆ C ∧ FINSUB_1.isPreBoolean A ∧ A ≠ ∅ := by
  obtain ⟨a, ha⟩ := XBOOLE_0.th7 hCne
  exact ⟨FINSUB_1.Fin a, lm3 hCsc ha, FINSUB_1.Fin_isPreBoolean a,
    fun h => mem_empty_false (h ▸ (FINSUB_1.def5 a ∅).mpr ⟨empty_sub a, FINSET_1.empty_isFinite⟩)⟩

/-- `COHSP_1:13` — if `X` is `c=directed`, `Y ⊆ union X`, and `Y` is finite, then `∃ Z ∈ X, Y ⊆ Z`. -/
theorem th13 {X Y : TarskiSet.{u}} (hX : isDirected X) (hYX : Y ⊆ TARSKI.union X)
    (hYfin : FINSET_1.isFinite Y) : ∃ Z, Z ∈ X ∧ Y ⊆ Z := by
  refine FINSET_1.sch_Finite (fun B => ∃ Z, Z ∈ X ∧ B ⊆ Z) hYfin ?_ ?_
  · obtain ⟨Z, hZX⟩ := XBOOLE_0.th7 (isDirected_nonempty hX)
    exact ⟨Z, hZX, empty_sub Z⟩
  · intro y B hyY _ ⟨Z1, hZ1X, hBZ1⟩
    obtain ⟨Z2, hyZ2, hZ2X⟩ := mem_Union_iff.mp (hYX y hyY)
    obtain ⟨Z, hsub, hZX⟩ := th5 hX hZ1X hZ2X
    refine ⟨Z, hZX, fun t ht => ?_⟩
    rcases mem_union_iff.mp ht with htB | hty
    · exact hsub t (mem_union_iff.mpr (Or.inl (hBZ1 t htB)))
    · rw [mem_singleton_iff.mp hty]
      exact hsub y (mem_union_iff.mpr (Or.inr hyZ2))

/-- Synonym: `X is multiplicative` means `X is cap-closed`. -/
abbrev isMultiplicative (X : TarskiSet.{u}) : Prop := FINSUB_1.isCapClosed X

/-- `COHSP_1:def 6` — `X is d.union-closed`. -/
def isDUnionClosed (X : TarskiSet.{u}) : Prop :=
  ∀ A, A ⊆ X → isDirected A → TARSKI.union A ∈ X

/-- Registration: `subset-closed → multiplicative`. -/
theorem subsetClosed_isMultiplicative {X : TarskiSet.{u}} (hX : CLASSES1.isSubsetClosed X) :
    isMultiplicative X :=
  fun a b ha _ => hX a (a ∩ b) ha (fun _ hz => (mem_inter_iff.mp hz).1)

/-- `COHSP_1:14` — every Coherence_Space is `d.union-closed`. -/
theorem th14 {C A : TarskiSet.{u}} (hC : COH_SP.isCoherenceSpace C)
    (hAC : A ⊆ C) (hAdir : isDirected A) : TARSKI.union A ∈ C := by
  refine (def1 C).mp hC.2.1 A fun a b ha hb => ?_
  obtain ⟨c, habc, hcA⟩ := th5 hAdir ha hb
  exact hC.1 c (a ∪ b) (hAC c hcA) habc

/-- Registration: Coherence_Space → `d.union-closed` and `multiplicative`. -/
theorem CoherenceSpace_isDUnionClosed {C : TarskiSet.{u}} (hC : COH_SP.isCoherenceSpace C) :
    isDUnionClosed C :=
  fun _ hAC hAdir => th14 hC hAC hAdir

theorem CoherenceSpace_isMultiplicative {C : TarskiSet.{u}} (hC : COH_SP.isCoherenceSpace C) :
    isMultiplicative C :=
  subsetClosed_isMultiplicative hC.1

/-- `COHSP_1:def 7` — `X includes_lattice_of Y`. -/
def includesLatticeOf (X Y : TarskiSet.{u}) : Prop :=
  ∀ a b, a ∈ Y → b ∈ Y → a ∩ b ∈ X ∧ a ∪ b ∈ X

/-- `COHSP_1:15` — nonempty `X` with `X includes_lattice_of X` is `c=directed` and `c=filtered`. -/
theorem th15 {X : TarskiSet.{u}} (hXne : X ≠ ∅) (hlat : includesLatticeOf X X) :
    isDirected X ∧ isFiltered X :=
  ⟨th6 hXne fun a b ha hb => ⟨a ∪ b, subset_refl _, (hlat a b ha hb).2⟩,
   th8 hXne fun a b ha hb => ⟨a ∩ b, subset_refl _, (hlat a b ha hb).1⟩⟩

/-- `COHSP_1:def 8` — `X includes_lattice_of x, y`. -/
def includesLatticeOf2 (X x y : TarskiSet.{u}) : Prop :=
  includesLatticeOf X (TARSKI.upair x y)

/-- `COHSP_1:16` — `X includes_lattice_of x, y ↔ x ∈ X ∧ y ∈ X ∧ x ∩ y ∈ X ∧ x ∪ y ∈ X`. -/
theorem th16 (X x y : TarskiSet.{u}) :
    includesLatticeOf2 X x y ↔ x ∈ X ∧ y ∈ X ∧ x ∩ y ∈ X ∧ x ∪ y ∈ X := by
  constructor
  · intro h
    have hx : x ∈ X := by
      have h1 := (h x x (mem_upair_iff.mpr (Or.inl rfl)) (mem_upair_iff.mpr (Or.inl rfl))).1
      rwa [inter_self] at h1
    have hy : y ∈ X := by
      have h1 := (h y y (mem_upair_iff.mpr (Or.inr rfl)) (mem_upair_iff.mpr (Or.inr rfl))).1
      rwa [inter_self] at h1
    have hxy := h x y (mem_upair_iff.mpr (Or.inl rfl)) (mem_upair_iff.mpr (Or.inr rfl))
    exact ⟨hx, hy, hxy.1, hxy.2⟩
  · rintro ⟨hx, hy, hcap, hcup⟩ a b ha hb
    rcases mem_upair_iff.mp ha with rfl | rfl <;> rcases mem_upair_iff.mp hb with rfl | rfl
    · rw [inter_self, union_self]; exact ⟨hx, hx⟩
    · exact ⟨hcap, hcup⟩
    · rw [inter_comm, union_comm]; exact ⟨hcap, hcup⟩
    · rw [inter_self, union_self]; exact ⟨hy, hy⟩


-- ============================================================================
-- Section 2: Continuous, Stable, and Linear Functions (Def9–Def15, Th17–Th23)
-- ============================================================================

/-- `COHSP_1:def 9` — `f is union-distributive`. -/
def isUnionDistributive (f : TarskiSet.{u}) : Prop :=
  ∀ A, A ⊆ RELAT_1.dom f → TARSKI.union A ∈ RELAT_1.dom f →
    FUNCT_1.apply f (TARSKI.union A) = TARSKI.union (RELAT_1.image f A)

/-- `COHSP_1:def 10` — `f is d.union-distributive`. -/
def isDUnionDistributive (f : TarskiSet.{u}) : Prop :=
  ∀ A, A ⊆ RELAT_1.dom f → isDirected A → TARSKI.union A ∈ RELAT_1.dom f →
    FUNCT_1.apply f (TARSKI.union A) = TARSKI.union (RELAT_1.image f A)

/-- `COHSP_1:def 11` — `f is c=-monotone`. -/
def isSubMonotone (f : TarskiSet.{u}) : Prop :=
  ∀ a b, a ∈ RELAT_1.dom f → b ∈ RELAT_1.dom f → a ⊆ b → FUNCT_1.apply f a ⊆ FUNCT_1.apply f b

/-- `COHSP_1:def 12` — `f is cap-distributive`. -/
def isCapDistributive (f : TarskiSet.{u}) : Prop :=
  ∀ a b, includesLatticeOf2 (RELAT_1.dom f) a b →
    FUNCT_1.apply f (a ∩ b) = FUNCT_1.apply f a ∩ FUNCT_1.apply f b

/-- Registration: `d.union-distributive → c=-monotone`. -/
theorem dUnionDistributive_isSubMonotone {f : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hd : isDUnionDistributive f) : isSubMonotone f := by
  intro a b ha hb hab
  have hab_eq : a ∪ b = b := subset_antisymm
    (fun z hz => (mem_union_iff.mp hz).elim (hab z) id)
    (fun z hz => mem_union_iff.mpr (Or.inr hz))
  have hAdir : isDirected (ENUMSET1.enumset3 a b (a ∪ b)) := th10 a b
  have hAsub : ENUMSET1.enumset3 a b (a ∪ b) ⊆ RELAT_1.dom f := fun w hw => by
    rcases (ENUMSET1.def1 a b (a ∪ b) w).mp hw with rfl | rfl | rfl
    · exact ha
    · exact hb
    · rw [hab_eq]; exact hb
  have hU : TARSKI.union (ENUMSET1.enumset3 a b (a ∪ b)) = b := by rw [lm2, hab_eq]
  have heq := hd (ENUMSET1.enumset3 a b (a ∪ b)) hAsub hAdir (hU.symm ▸ hb)
  rw [hU] at heq
  intro y hy
  rw [heq]
  exact mem_Union_iff.mpr ⟨FUNCT_1.apply f a, hy,
    (FUNCT_1.def6 hf.2).mpr ⟨a, ha, (ENUMSET1.def1 a b (a ∪ b) a).mpr (Or.inl rfl), rfl⟩⟩

/-- Registration: `union-distributive → d.union-distributive`. -/
theorem unionDistributive_isDUnionDistributive {f : TarskiSet.{u}}
    (hu : isUnionDistributive f) : isDUnionDistributive f :=
  fun A hA _ hU => hu A hA hU

/-- `COHSP_1:17` — if `f` is union-distributive, then `f.(x ∪ y) = f.x ∪ f.y`. -/
theorem th17 {f x y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hu : isUnionDistributive f)
    (hx : x ∈ RELAT_1.dom f) (hy : y ∈ RELAT_1.dom f) (hxy : x ∪ y ∈ RELAT_1.dom f) :
    FUNCT_1.apply f (x ∪ y) = FUNCT_1.apply f x ∪ FUNCT_1.apply f y := by
  have hsub : TARSKI.upair x y ⊆ RELAT_1.dom f := fun w hw => by
    rcases mem_upair_iff.mp hw with rfl | rfl <;> assumption
  have hU : TARSKI.union (TARSKI.upair x y) = x ∪ y := ZFMISC_1.th75
  have heq := hu (TARSKI.upair x y) hsub (hU.symm ▸ hxy)
  rw [hU] at heq
  rw [heq]
  apply subset_antisymm
  · intro z hz
    obtain ⟨Y, hzY, hYimg⟩ := mem_Union_iff.mp hz
    obtain ⟨a, _, ha, rfl⟩ := (FUNCT_1.def6 hf.2).mp hYimg
    rcases mem_upair_iff.mp ha with rfl | rfl
    · exact mem_union_iff.mpr (Or.inl hzY)
    · exact mem_union_iff.mpr (Or.inr hzY)
  · intro z hz
    rcases mem_union_iff.mp hz with hzx | hzy
    · exact mem_Union_iff.mpr ⟨FUNCT_1.apply f x, hzx,
        (FUNCT_1.def6 hf.2).mpr ⟨x, hx, mem_upair_iff.mpr (Or.inl rfl), rfl⟩⟩
    · exact mem_Union_iff.mpr ⟨FUNCT_1.apply f y, hzy,
        (FUNCT_1.def6 hf.2).mpr ⟨y, hy, mem_upair_iff.mpr (Or.inr rfl), rfl⟩⟩

/-- `COHSP_1:18` — if `f` is union-distributive, then `f.{} = {}`. -/
theorem th18 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hu : isUnionDistributive f) :
    FUNCT_1.apply f (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  by_cases h0 : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom f
  · have hU : TARSKI.union (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := ZFMISC_1.th2
    have heq := hu ∅ (empty_sub _) (hU.symm ▸ h0)
    rw [hU] at heq
    rw [heq]
    apply subset_antisymm _ (empty_sub _)
    intro z hz
    obtain ⟨Y, _, hY⟩ := mem_Union_iff.mp hz
    obtain ⟨a, _, ha0, _⟩ := (FUNCT_1.def6 hf.2).mp hY
    exact False.elim (mem_empty_false ha0)
  · exact FUNCT_1.def2.2 h0

/-- Helper: building a function on `C1` into `C2` given a map `g : TarskiSet → TarskiSet`. -/
private noncomputable def mkCohFunc (C1 C2 : TarskiSet.{u}) (g : TarskiSet.{u} → TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product C1 C2) (fun p => ∃ x, x ∈ C1 ∧ p = TARSKI.pair x (g x))

private theorem mkCohFunc_isFunctionOf {C1 C2 : TarskiSet.{u}} {g : TarskiSet.{u} → TarskiSet.{u}}
    (hC2ne : C2 ≠ ∅) (hg : ∀ x, x ∈ C1 → g x ∈ C2) :
    FUNCT_2.isFunctionOf (mkCohFunc C1 C2 g) C1 C2 := by
  have hsub : mkCohFunc C1 C2 g ⊆ ZFMISC_1.product C1 C2 :=
    fun p hp => ((AXIOMS.sep_iff _ _ p).mp hp).1
  have hrel : RELAT_1.isRelation (mkCohFunc C1 C2 g) := fun p hp => by
    obtain ⟨_, x, _, rfl⟩ := (AXIOMS.sep_iff _ _ p).mp hp; exact ⟨x, g x, rfl⟩
  have hlike : FUNCT_1.isFunctionLike (mkCohFunc C1 C2 g) := by
    intro a b1 b2 h1 h2
    obtain ⟨_, x1, _, heq1⟩ := (AXIOMS.sep_iff _ _ _).mp h1
    obtain ⟨_, x2, _, heq2⟩ := (AXIOMS.sep_iff _ _ _).mp h2
    have h1' := XTUPLE_0.th1 heq1
    have h2' := XTUPLE_0.th1 heq2
    rw [h1'.2, h2'.2, ← h1'.1, ← h2'.1]
  have hdom : RELAT_1.dom (mkCohFunc C1 C2 g) = C1 := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨b, hb⟩ := (RELAT_1.dom_iff _ x).mp hx
      exact (ZFMISC_1.th87.mp ((AXIOMS.sep_iff _ _ _).mp hb).1).1
    · intro x hx
      exact (RELAT_1.dom_iff _ x).mpr ⟨g x,
        (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hg x hx⟩, x, hx, rfl⟩⟩
  exact ⟨⟨⟨hrel, hlike⟩, hsub⟩, ⟨fun _ => hdom, fun h => False.elim (hC2ne h)⟩⟩

private theorem mkCohFunc_apply {C1 C2 : TarskiSet.{u}} {g : TarskiSet.{u} → TarskiSet.{u}}
    (hC2ne : C2 ≠ ∅) (hg : ∀ x, x ∈ C1 → g x ∈ C2) {x : TarskiSet.{u}} (hx : x ∈ C1) :
    FUNCT_1.apply (mkCohFunc C1 C2 g) x = g x := by
  have hf := mkCohFunc_isFunctionOf hC2ne hg
  have hpair : TARSKI.pair x (g x) ∈ mkCohFunc C1 C2 g :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hg x hx⟩, x, hx, rfl⟩
  exact ((FUNCT_1.th1 hf.1.1.2).mp hpair).2.symm

/-- Registration: there exists a `union-distributive cap-distributive` Function of `C1, C2` (the constant `∅` function). -/
theorem exists_unionDist_capDist_FunctionOf {C1 C2 : TarskiSet.{u}}
    (hC2 : COH_SP.isCoherenceSpace C2) :
    ∃ f, FUNCT_2.isFunctionOf f C1 C2 ∧ isUnionDistributive f ∧ isCapDistributive f := by
  let f := mkCohFunc C1 C2 (fun _ => ∅)
  have hf := mkCohFunc_isFunctionOf (C1 := C1) hC2.2.2 (fun _ _ => COH_SP.th1 hC2)
  have hdom : RELAT_1.dom f = C1 := FUNCT_2.functionOf_dom_eq hf hC2.2.2
  have happ : ∀ x, x ∈ C1 → FUNCT_1.apply f x = ∅ :=
    fun x hx => mkCohFunc_apply (C1 := C1) hC2.2.2 (fun _ _ => COH_SP.th1 hC2) hx
  refine ⟨f, hf, ?_, ?_⟩
  · intro A _ hU
    rw [happ _ (hdom ▸ hU)]
    apply subset_antisymm (empty_sub _)
    intro z hz
    obtain ⟨Y, hzY, hY⟩ := mem_Union_iff.mp hz
    obtain ⟨a, ha, _, rfl⟩ := (FUNCT_1.def6 hf.1.1.2).mp hY
    rw [happ a (hdom ▸ ha)] at hzY
    exact False.elim (mem_empty_false hzY)
  · intro a b hlat
    have ⟨ha, hb, hab, _⟩ := (th16 _ a b).mp hlat
    rw [happ _ (hdom ▸ hab), happ _ (hdom ▸ ha), happ _ (hdom ▸ hb), inter_self]

/-- `COHSP_1:def 13` — `f is U-continuous`. -/
def isUContinuous (f : TarskiSet.{u}) : Prop :=
  isDUnionClosed (RELAT_1.dom f) ∧ isDUnionDistributive f

/-- `COHSP_1:def 14` — `f is U-stable`. -/
def isUStable (f : TarskiSet.{u}) : Prop :=
  isMultiplicative (RELAT_1.dom f) ∧ isUContinuous f ∧ isCapDistributive f

/-- `COHSP_1:def 15` — `f is U-linear`. -/
def isULinear (f : TarskiSet.{u}) : Prop :=
  isUStable f ∧ isUnionDistributive f

/-- Registration cluster implications for `U-continuous`, `U-stable`, `U-linear`. -/
theorem exists_ULinear_FunctionOf {C1 C2 : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2) :
    ∃ f, FUNCT_2.isFunctionOf f C1 C2 ∧ isULinear f := by
  obtain ⟨f, hf, hu, hcap⟩ := exists_unionDist_capDist_FunctionOf (C1 := C1) hC2
  have hdom : RELAT_1.dom f = C1 := FUNCT_2.functionOf_dom_eq hf hC2.2.2
  refine ⟨f, hf, ⟨⟨hdom.symm ▸ CoherenceSpace_isMultiplicative hC1,
    ⟨hdom.symm ▸ CoherenceSpace_isDUnionClosed hC1, unionDistributive_isDUnionDistributive hu⟩,
    hcap⟩, hu⟩⟩

/-- `COHSP_1:19` — `union (Fin X) = X`. -/
theorem th19 (X : TarskiSet.{u}) : TARSKI.union (FINSUB_1.Fin X) = X := by
  apply subset_antisymm
  · intro x hx
    obtain ⟨Y, hxY, hY⟩ := mem_Union_iff.mp hx
    exact ((FINSUB_1.def5 X Y).mp hY).1 x hxY
  · intro x hx
    exact mem_Union_iff.mpr ⟨TARSKI.singleton x, mem_singleton_iff.mpr rfl,
      (FINSUB_1.def5 X _).mpr ⟨fun z hz => by rw [mem_singleton_iff.mp hz]; exact hx,
        FINSET_1.singleton_isFinite x⟩⟩

/-- `COHSP_1:20` — if `f` is U-continuous with subset-closed domain and `a ∈ dom f`, then `f.a = union (f.:Fin a)`. -/
theorem th20 {f a : TarskiSet.{u}} (hcont : isUContinuous f)
    (hsc : CLASSES1.isSubsetClosed (RELAT_1.dom f)) (ha : a ∈ RELAT_1.dom f) :
    FUNCT_1.apply f a = TARSKI.union (RELAT_1.image f (FINSUB_1.Fin a)) := by
  have hU : TARSKI.union (FINSUB_1.Fin a) = a := th19 a
  have heq := hcont.2 (FINSUB_1.Fin a) (lm3 hsc ha) (th12 a).1 (hU.symm ▸ ha)
  rwa [hU] at heq

/-- `COHSP_1:21` — characterization of `U-continuous` for functions with subset-closed domain. -/
theorem th21 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hsc : CLASSES1.isSubsetClosed (RELAT_1.dom f)) :
    isUContinuous f ↔
      isDUnionClosed (RELAT_1.dom f) ∧ isSubMonotone f ∧
      ∀ a y, a ∈ RELAT_1.dom f → y ∈ FUNCT_1.apply f a →
        ∃ b, FINSET_1.isFinite b ∧ b ⊆ a ∧ y ∈ FUNCT_1.apply f b := by
  constructor
  · intro hcont
    refine ⟨hcont.1, dUnionDistributive_isSubMonotone hf hcont.2, ?_⟩
    intro a y ha hy
    rw [th20 hcont hsc ha] at hy
    obtain ⟨Y, hyY, hYimg⟩ := mem_Union_iff.mp hy
    obtain ⟨b, _, hbFin, rfl⟩ := (FUNCT_1.def6 hf.2).mp hYimg
    have ⟨hba, hbfin⟩ := (FINSUB_1.def5 a b).mp hbFin
    exact ⟨b, hbfin, hba, hyY⟩
  · rintro ⟨hdcl, hmono, hfin⟩
    refine ⟨hdcl, fun A hA hAdir hU => ?_⟩
    apply subset_antisymm
    · intro y hy
      obtain ⟨b, hbfin, hbU, hyfb⟩ := hfin (TARSKI.union A) y hU hy
      obtain ⟨Z, hZA, hbZ⟩ := th13 hAdir hbU hbfin
      have hbdom : b ∈ RELAT_1.dom f := hsc (TARSKI.union A) b hU hbU
      have hyfZ : y ∈ FUNCT_1.apply f Z := hmono b Z hbdom (hA Z hZA) hbZ y hyfb
      exact mem_Union_iff.mpr ⟨FUNCT_1.apply f Z, hyfZ,
        (FUNCT_1.def6 hf.2).mpr ⟨Z, hA Z hZA, hZA, rfl⟩⟩
    · intro y hy
      obtain ⟨Y, hyY, hYimg⟩ := mem_Union_iff.mp hy
      obtain ⟨Z, hZdom, hZA, rfl⟩ := (FUNCT_1.def6 hf.2).mp hYimg
      have hZU : Z ⊆ TARSKI.union A := fun t ht => mem_Union_iff.mpr ⟨Z, ht, hZA⟩
      exact hmono Z (TARSKI.union A) hZdom hU hZU y hyY

/-- `COHSP_1:22` — characterization of `U-stable` for functions with subset-closed d.union-closed domain. -/
theorem th22 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hsc : CLASSES1.isSubsetClosed (RELAT_1.dom f))
    (hdcl : isDUnionClosed (RELAT_1.dom f)) :
    isUStable f ↔
      isSubMonotone f ∧
      ∀ a y, a ∈ RELAT_1.dom f → y ∈ FUNCT_1.apply f a →
        ∃ b, FINSET_1.isFinite b ∧ b ⊆ a ∧ y ∈ FUNCT_1.apply f b ∧
          ∀ c, c ⊆ a → y ∈ FUNCT_1.apply f c → b ⊆ c := by
  constructor
  · intro hst
    have hcont : isUContinuous f := hst.2.1
    have hcap : isCapDistributive f := hst.2.2
    have ⟨_, hmono, hfin⟩ := (th21 hf hsc).mp hcont
    refine ⟨hmono, fun a y ha hy => ?_⟩
    obtain ⟨b0, hb0fin, hb0a, hyb0⟩ := hfin a y ha hy
    -- Apply MinimalElementwrtIncl to A = {b ⊆ a : y ∈ f.b} with starting finite b0
    let A := AXIOMS.sep (ZFMISC_1.bool a) (fun b => y ∈ FUNCT_1.apply f b)
    have hb0A : b0 ∈ A := (AXIOMS.sep_iff _ _ b0).mpr ⟨(ZFMISC_1.def1 a b0).mpr hb0a, hyb0⟩
    obtain ⟨b, hbA, _, hmin⟩ := sch_MinimalElementwrtIncl (fun _ => True) hb0A trivial hb0fin
    have ⟨hb_bool, hyb⟩ := (AXIOMS.sep_iff _ _ b).mp hbA
    have hba : b ⊆ a := (ZFMISC_1.def1 a b).mp hb_bool
    have hbfin : FINSET_1.isFinite b := by
      -- b is finite because by continuity there is a finite b1 ⊆ b with y ∈ f.b1, hence b1 = b
      obtain ⟨b1, hb1fin, hb1b, hyb1⟩ := hfin b y (hsc a b ha hba) hyb
      have hb1A : b1 ∈ A := (AXIOMS.sep_iff _ _ b1).mpr ⟨(ZFMISC_1.def1 a b1).mpr (subset_trans hb1b hba), hyb1⟩
      have heq : b1 = b := hmin b1 hb1A trivial hb1b
      exact heq ▸ hb1fin
    refine ⟨b, hbfin, hba, hyb, fun c hca hyc => ?_⟩
    have hbc_sub : b ∪ c ⊆ a := fun t ht => (mem_union_iff.mp ht).elim (hba t) (hca t)
    have hlat : includesLatticeOf2 (RELAT_1.dom f) b c :=
      (th16 _ b c).mpr ⟨hsc a b ha hba, hsc a c ha hca,
        hsc a (b ∩ c) ha (fun t ht => hba t (mem_inter_iff.mp ht).1), hsc a (b ∪ c) ha hbc_sub⟩
    have hybc : y ∈ FUNCT_1.apply f (b ∩ c) := by
      rw [hcap b c hlat]; exact mem_inter_iff.mpr ⟨hyb, hyc⟩
    have hbcA : b ∩ c ∈ A := (AXIOMS.sep_iff _ _ _).mpr
      ⟨(ZFMISC_1.def1 a _).mpr (fun t ht => hba t (mem_inter_iff.mp ht).1), hybc⟩
    have heq : b ∩ c = b := hmin (b ∩ c) hbcA trivial (fun t ht => (mem_inter_iff.mp ht).1)
    intro t htb
    rw [← heq] at htb
    exact (mem_inter_iff.mp htb).2
  · rintro ⟨hmono, hmin⟩
    have hcont : isUContinuous f := (th21 hf hsc).mpr ⟨hdcl, hmono, fun a y ha hy => by
      obtain ⟨b, hbfin, hba, hyb, _⟩ := hmin a y ha hy; exact ⟨b, hbfin, hba, hyb⟩⟩
    refine ⟨subsetClosed_isMultiplicative hsc, hcont, fun a b hlat => ?_⟩
    have ⟨ha, hb, hab_cap, hab_cup⟩ := (th16 _ a b).mp hlat
    apply subset_antisymm
    · intro y hy
      exact mem_inter_iff.mpr
        ⟨hmono (a ∩ b) a hab_cap ha (fun _ h => (mem_inter_iff.mp h).1) y hy,
         hmono (a ∩ b) b hab_cap hb (fun _ h => (mem_inter_iff.mp h).2) y hy⟩
    · intro y hy
      have ⟨hya, hyb⟩ := mem_inter_iff.mp hy
      have hycup : y ∈ FUNCT_1.apply f (a ∪ b) :=
        hmono a (a ∪ b) ha hab_cup (fun _ h => mem_union_iff.mpr (Or.inl h)) y hya
      obtain ⟨d, _, hdcup, hyd, hdmin⟩ := hmin (a ∪ b) y hab_cup hycup
      have hda : d ⊆ a := hdmin a (fun _ h => mem_union_iff.mpr (Or.inl h)) hya
      have hdb : d ⊆ b := hdmin b (fun _ h => mem_union_iff.mpr (Or.inr h)) hyb
      have hdcap : d ⊆ a ∩ b := fun t ht => mem_inter_iff.mpr ⟨hda t ht, hdb t ht⟩
      exact hmono d (a ∩ b) (hsc (a ∪ b) d hab_cup hdcup) hab_cap hdcap y hyd

/-- `COHSP_1:23` — characterization of `U-linear` for functions with subset-closed d.union-closed domain. -/
theorem th23 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hsc : CLASSES1.isSubsetClosed (RELAT_1.dom f))
    (hdcl : isDUnionClosed (RELAT_1.dom f)) :
    isULinear f ↔
      isSubMonotone f ∧
      ∀ a y, a ∈ RELAT_1.dom f → y ∈ FUNCT_1.apply f a →
        ∃ x, x ∈ a ∧ y ∈ FUNCT_1.apply f (TARSKI.singleton x) ∧
          ∀ b, b ⊆ a → y ∈ FUNCT_1.apply f b → x ∈ b := by
  constructor
  · intro hlin
    have ⟨hmono, hmin⟩ := (th22 hf hsc hdcl).mp hlin.1
    have hu : isUnionDistributive f := hlin.2
    refine ⟨hmono, fun a y ha hy => ?_⟩
    -- a = union { {x} : x ∈ a }
    let S := AXIOMS.sep (ZFMISC_1.bool a) (fun s => ∃ x, x ∈ a ∧ s = TARSKI.singleton x)
    have hSsub : S ⊆ RELAT_1.dom f := fun s hs =>
      hsc a s ha ((ZFMISC_1.def1 a s).mp ((AXIOMS.sep_iff _ _ s).mp hs).1)
    have hSU : TARSKI.union S = a := by
      apply subset_antisymm
      · intro z hz
        obtain ⟨W, hzW, hWS⟩ := mem_Union_iff.mp hz
        exact ((ZFMISC_1.def1 a W).mp ((AXIOMS.sep_iff _ _ W).mp hWS).1) z hzW
      · intro z hz
        exact mem_Union_iff.mpr ⟨TARSKI.singleton z, mem_singleton_iff.mpr rfl,
          (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 a _).mpr (fun t ht => by rw [mem_singleton_iff.mp ht]; exact hz),
            z, hz, rfl⟩⟩
    have heq := hu S hSsub (hSU.symm ▸ ha)
    rw [hSU] at heq
    rw [heq] at hy
    obtain ⟨Y, hyY, hYimg⟩ := mem_Union_iff.mp hy
    obtain ⟨s, _, hsS, rfl⟩ := (FUNCT_1.def6 hf.2).mp hYimg
    obtain ⟨_, x, hxa, rfl⟩ := (AXIOMS.sep_iff _ _ s).mp hsS
    obtain ⟨b0, _, hb0a, hyb0, hb0min⟩ := hmin a y ha (heq.symm ▸ mem_Union_iff.mpr ⟨_, hyY, hYimg⟩)
    have hb0sub : b0 ⊆ TARSKI.singleton x := hb0min (TARSKI.singleton x)
      (fun t ht => by rw [mem_singleton_iff.mp ht]; exact hxa) hyY
    have hb0ne : b0 ≠ ∅ := fun h0 => by
      rw [h0, th18 hf hu] at hyb0; exact mem_empty_false hyb0
    have hb0eq : b0 = TARSKI.singleton x := by
      obtain ⟨w, hwb0⟩ := XBOOLE_0.th7 hb0ne
      have hwx : w = x := mem_singleton_iff.mp (hb0sub w hwb0)
      apply subset_antisymm hb0sub
      intro t ht; rw [mem_singleton_iff.mp ht, ← hwx]; exact hwb0
    refine ⟨x, hxa, hyY, fun b hba hyb => ?_⟩
    have hxsub := hb0min b hba hyb
    rw [hb0eq] at hxsub
    exact hxsub x (mem_singleton_iff.mpr rfl)
  · rintro ⟨hmono, hsing⟩
    have hst : isUStable f := (th22 hf hsc hdcl).mpr ⟨hmono, fun a y ha hy => by
      obtain ⟨x, hxa, hyx, hmin⟩ := hsing a y ha hy
      exact ⟨TARSKI.singleton x, FINSET_1.singleton_isFinite x,
        fun t ht => by rw [mem_singleton_iff.mp ht]; exact hxa, hyx,
        fun c hca hyc t ht => by rw [mem_singleton_iff.mp ht]; exact hmin c hca hyc⟩⟩
    refine ⟨hst, fun A hA hU => ?_⟩
    apply subset_antisymm
    · intro y hy
      obtain ⟨x, hxU, hyx, _⟩ := hsing (TARSKI.union A) y hU hy
      obtain ⟨Z, hxZ, hZA⟩ := mem_Union_iff.mp hxU
      have hsingZ : TARSKI.singleton x ⊆ Z := fun t ht => by rw [mem_singleton_iff.mp ht]; exact hxZ
      have hsingdom : TARSKI.singleton x ∈ RELAT_1.dom f := hsc Z (TARSKI.singleton x) (hA Z hZA) hsingZ
      have hyfZ : y ∈ FUNCT_1.apply f Z := hmono (TARSKI.singleton x) Z hsingdom (hA Z hZA) hsingZ y hyx
      exact mem_Union_iff.mpr ⟨FUNCT_1.apply f Z, hyfZ,
        (FUNCT_1.def6 hf.2).mpr ⟨Z, hA Z hZA, hZA, rfl⟩⟩
    · intro y hy
      obtain ⟨Y, hyY, hYimg⟩ := mem_Union_iff.mp hy
      obtain ⟨Z, hZdom, hZA, rfl⟩ := (FUNCT_1.def6 hf.2).mp hYimg
      have hZU : Z ⊆ TARSKI.union A := fun t ht => mem_Union_iff.mpr ⟨Z, ht, hZA⟩
      exact hmono Z (TARSKI.union A) hZdom hU hZU y hyY

-- ============================================================================
-- Section 3: Graph of Continuous Function (Def16, Th24–Th30, Lm4)
-- ============================================================================

/-- `COHSP_1:def 16` — `graph f = {[y, z] : y finite, y ∈ dom f, z ∈ f.y}`. -/
noncomputable def graph (f : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (RELAT_1.dom f) (TARSKI.union (RELAT_1.rng f)))
    (fun p => ∃ y z, FINSET_1.isFinite y ∧ p = TARSKI.pair y z ∧ y ∈ RELAT_1.dom f ∧ z ∈ FUNCT_1.apply f y)

/-- `COHSP_1:def 16` specification. -/
theorem def16 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (x : TarskiSet.{u}) :
    x ∈ graph f ↔ ∃ y z, FINSET_1.isFinite y ∧ x = TARSKI.pair y z ∧
      y ∈ RELAT_1.dom f ∧ z ∈ FUNCT_1.apply f y := by
  constructor
  · intro hx; exact ((AXIOMS.sep_iff _ _ x).mp hx).2
  · rintro ⟨y, z, hyfin, rfl, hydom, hzy⟩
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hydom, ?_⟩, y, z, hyfin, rfl, hydom, hzy⟩
    exact mem_Union_iff.mpr ⟨FUNCT_1.apply f y, hzy,
      (FUNCT_1.def3 hf.2).mpr ⟨y, hydom, rfl⟩⟩

/-- Coherence: `graph f ⊆ [:C1, union C2:]` and `graph f` is a Relation. -/
theorem graph_sub {C1 C2 f : TarskiSet.{u}} (hC2ne : C2 ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f C1 C2) :
    graph f ⊆ ZFMISC_1.product C1 (TARSKI.union C2) := by
  have hdom : RELAT_1.dom f = C1 := FUNCT_2.functionOf_dom_eq hf hC2ne
  intro p hp
  obtain ⟨y, z, _, rfl, hydom, hzy⟩ := (def16 hf.1.1 p).mp hp
  exact ZFMISC_1.th87.mpr ⟨hdom ▸ hydom, lm1 hC2ne hf (hdom ▸ hydom) hzy⟩

theorem graph_isRelation (f : TarskiSet.{u}) : RELAT_1.isRelation (graph f) := by
  intro p hp
  obtain ⟨_, y, z, _, rfl, _, _⟩ := (AXIOMS.sep_iff _ _ p).mp hp
  exact ⟨y, z, rfl⟩

/-- `COHSP_1:24` — `[x, y] ∈ graph f ↔ x is finite ∧ x ∈ dom f ∧ y ∈ f.x`. -/
theorem th24 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (x y : TarskiSet.{u}) :
    TARSKI.pair x y ∈ graph f ↔ FINSET_1.isFinite x ∧ x ∈ RELAT_1.dom f ∧ y ∈ FUNCT_1.apply f x := by
  rw [def16 hf]
  constructor
  · rintro ⟨x', y', hx'fin, heq, hx'dom, hy'⟩
    have h1 := XTUPLE_0.th1 heq
    rw [h1.1, h1.2]; exact ⟨hx'fin, hx'dom, hy'⟩
  · rintro ⟨hxfin, hxdom, hy⟩
    exact ⟨x, y, hxfin, rfl, hxdom, hy⟩

/-- `COHSP_1:25` — `c=-monotone` `f`: `[a, y] ∈ graph f ∧ a ⊆ b ∧ b ∈ dom f ∧ b finite → [b, y] ∈ graph f`. -/
theorem th25 {f a b y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hmono : isSubMonotone f)
    (hbdom : b ∈ RELAT_1.dom f) (hab : a ⊆ b) (hbfin : FINSET_1.isFinite b)
    (hmem : TARSKI.pair a y ∈ graph f) : TARSKI.pair b y ∈ graph f := by
  have ⟨_, hadom, hya⟩ := (th24 hf a y).mp hmem
  exact (th24 hf b y).mpr ⟨hbfin, hbdom, hmono a b hadom hbdom hab y hya⟩

/-- `COHSP_1:26` — if `[a, y1] ∈ graph f` and `[a, y2] ∈ graph f`, then `{y1, y2} ∈ C2`. -/
theorem th26 {C1 C2 f a y1 y2 : TarskiSet.{u}}
    (hC2 : COH_SP.isCoherenceSpace C2) (hf : FUNCT_2.isFunctionOf f C1 C2)
    (h1 : TARSKI.pair a y1 ∈ graph f) (h2 : TARSKI.pair a y2 ∈ graph f) :
    TARSKI.upair y1 y2 ∈ C2 := by
  have ⟨_, hadom, hy1⟩ := (th24 hf.1.1 a y1).mp h1
  have ⟨_, _, hy2⟩ := (th24 hf.1.1 a y2).mp h2
  have hfaC2 : FUNCT_1.apply f a ∈ C2 :=
    (ZFMISC_1.th87.mp (hf.1.2 _ ((FUNCT_1.th1 hf.1.1.2).mpr ⟨hadom, rfl⟩))).2
  exact hC2.1 (FUNCT_1.apply f a) (TARSKI.upair y1 y2) hfaC2 (fun z hz => by
    rcases mem_upair_iff.mp hz with rfl | rfl <;> assumption)

/-- `COHSP_1:27` — if `f` is `c=-monotone`, `a ∪ b ∈ C1`, `[a, y1] ∈ graph f`, `[b, y2] ∈ graph f`, then `{y1, y2} ∈ C2`. -/
theorem th27 {C1 C2 f a b y1 y2 : TarskiSet.{u}}
    (hC2 : COH_SP.isCoherenceSpace C2) (hf : FUNCT_2.isFunctionOf f C1 C2)
    (hmono : isSubMonotone f) (habC1 : a ∪ b ∈ C1)
    (h1 : TARSKI.pair a y1 ∈ graph f) (h2 : TARSKI.pair b y2 ∈ graph f) :
    TARSKI.upair y1 y2 ∈ C2 := by
  have hdom : RELAT_1.dom f = C1 := FUNCT_2.functionOf_dom_eq hf hC2.2.2
  have ⟨hafin, hadom, _⟩ := (th24 hf.1.1 a y1).mp h1
  have ⟨hbfin, _, _⟩ := (th24 hf.1.1 b y2).mp h2
  have habfin : FINSET_1.isFinite (a ∪ b) := FINSET_1.union_isFinite hafin hbfin
  have h1' := th25 hf.1.1 hmono (hdom.symm ▸ habC1) (fun _ h => mem_union_iff.mpr (Or.inl h)) habfin h1
  have h2' := th25 hf.1.1 hmono (hdom.symm ▸ habC1) (fun _ h => mem_union_iff.mpr (Or.inr h)) habfin h2
  exact th26 hC2 hf h1' h2'

/-- `COHSP_1:28` — U-continuous functions between Coherence_Spaces are uniquely determined by their graphs. -/
theorem th28 {C1 C2 f g : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hf : FUNCT_2.isFunctionOf f C1 C2) (hg : FUNCT_2.isFunctionOf g C1 C2)
    (hfc : isUContinuous f) (hgc : isUContinuous g)
    (hgr : graph f = graph g) : f = g := by
  have hdomf : RELAT_1.dom f = C1 := FUNCT_2.functionOf_dom_eq hf hC2.2.2
  have hdomg : RELAT_1.dom g = C1 := FUNCT_2.functionOf_dom_eq hg hC2.2.2
  refine FUNCT_1.th2 hf.1.1 hg.1.1 (hdomf.trans hdomg.symm) fun a ha => ?_
  have haC1 : a ∈ C1 := hdomf ▸ ha
  rw [th20 hfc (hdomf.symm ▸ hC1.1) ha, th20 hgc (hdomg.symm ▸ hC1.1) (hdomg.symm ▸ haC1)]
  apply subset_antisymm
  · intro y hy
    obtain ⟨Y, hyY, hYimg⟩ := mem_Union_iff.mp hy
    obtain ⟨b, hbdom, hbFin, rfl⟩ := (FUNCT_1.def6 hf.1.1.2).mp hYimg
    have ⟨_, hbfin⟩ := (FINSUB_1.def5 a b).mp hbFin
    have hbg : TARSKI.pair b y ∈ graph g := hgr ▸ (th24 hf.1.1 b y).mpr ⟨hbfin, hbdom, hyY⟩
    have ⟨_, hbdomg, hygb⟩ := (th24 hg.1.1 b y).mp hbg
    exact mem_Union_iff.mpr ⟨FUNCT_1.apply g b, hygb, (FUNCT_1.def6 hg.1.1.2).mpr ⟨b, hbdomg, hbFin, rfl⟩⟩
  · intro y hy
    obtain ⟨Y, hyY, hYimg⟩ := mem_Union_iff.mp hy
    obtain ⟨b, hbdomg, hbFin, rfl⟩ := (FUNCT_1.def6 hg.1.1.2).mp hYimg
    have ⟨_, hbfin⟩ := (FINSUB_1.def5 a b).mp hbFin
    have hbf : TARSKI.pair b y ∈ graph f := hgr.symm ▸ (th24 hg.1.1 b y).mpr ⟨hbfin, hbdomg, hyY⟩
    have ⟨_, hbdomf, hyfb⟩ := (th24 hf.1.1 b y).mp hbf
    exact mem_Union_iff.mpr ⟨FUNCT_1.apply f b, hyfb, (FUNCT_1.def6 hf.1.1.2).mpr ⟨b, hbdomf, hbFin, rfl⟩⟩

/-- `COHSP_1:Lm4` — reconstructing a U-continuous function from a valid graph `X ⊆ [:C1, union C2:]`. -/
theorem lm4 {C1 C2 X : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hXsub : X ⊆ ZFMISC_1.product C1 (TARSKI.union C2))
    (hXfin : ∀ x, x ∈ X → FINSET_1.isFinite (XTUPLE_0.fst x))
    (hXup : ∀ a b, a ∈ C1 → FINSET_1.isFinite a → b ∈ C1 → FINSET_1.isFinite b → a ⊆ b →
      ∀ y, TARSKI.pair a y ∈ X → TARSKI.pair b y ∈ X)
    (hXcoh : ∀ a, a ∈ C1 → FINSET_1.isFinite a → ∀ y1 y2,
      TARSKI.pair a y1 ∈ X → TARSKI.pair a y2 ∈ X → TARSKI.upair y1 y2 ∈ C2) :
    ∃ f, FUNCT_2.isFunctionOf f C1 C2 ∧ isUContinuous f ∧ X = graph f ∧
      ∀ a, a ∈ C1 → FUNCT_1.apply f a = RELAT_1.image X (FINSUB_1.Fin a) := by
  have hgC2 : ∀ a, a ∈ C1 → RELAT_1.image X (FINSUB_1.Fin a) ∈ C2 := by
    intro a haC1
    refine (COH_SP.th6 hC2).mpr ?_
    intro y1 y2 hy1 hy2
    obtain ⟨b1, hpair1, hb1Fin⟩ := (RELAT_1.def13 X (FINSUB_1.Fin a) y1).mp hy1
    obtain ⟨b2, hpair2, hb2Fin⟩ := (RELAT_1.def13 X (FINSUB_1.Fin a) y2).mp hy2
    have ⟨hb1a, hb1fin⟩ := (FINSUB_1.def5 a b1).mp hb1Fin
    have ⟨hb2a, hb2fin⟩ := (FINSUB_1.def5 a b2).mp hb2Fin
    have hb12sub : b1 ∪ b2 ⊆ a := fun t ht => (mem_union_iff.mp ht).elim (hb1a t) (hb2a t)
    have hb12C1 : b1 ∪ b2 ∈ C1 := hC1.1 a (b1 ∪ b2) haC1 hb12sub
    have hb12fin : FINSET_1.isFinite (b1 ∪ b2) := FINSET_1.union_isFinite hb1fin hb2fin
    have h1' := hXup b1 (b1 ∪ b2) (hC1.1 a b1 haC1 hb1a) hb1fin hb12C1 hb12fin
      (fun _ h => mem_union_iff.mpr (Or.inl h)) y1 hpair1
    have h2' := hXup b2 (b1 ∪ b2) (hC1.1 a b2 haC1 hb2a) hb2fin hb12C1 hb12fin
      (fun _ h => mem_union_iff.mpr (Or.inr h)) y2 hpair2
    exact hXcoh (b1 ∪ b2) hb12C1 hb12fin y1 y2 h1' h2'
  let f := mkCohFunc C1 C2 (fun a => RELAT_1.image X (FINSUB_1.Fin a))
  have hf := mkCohFunc_isFunctionOf hC2.2.2 hgC2
  have hdom : RELAT_1.dom f = C1 := FUNCT_2.functionOf_dom_eq hf hC2.2.2
  have happ : ∀ a, a ∈ C1 → FUNCT_1.apply f a = RELAT_1.image X (FINSUB_1.Fin a) :=
    fun a ha => mkCohFunc_apply hC2.2.2 hgC2 ha
  have hfc : isUContinuous f := by
    refine (th21 hf.1.1 (hdom.symm ▸ hC1.1)).mpr ⟨hdom.symm ▸ CoherenceSpace_isDUnionClosed hC1, ?_, ?_⟩
    · intro a b ha hb hab y hy
      rw [happ a (hdom ▸ ha)] at hy
      rw [happ b (hdom ▸ hb)]
      obtain ⟨c, hpair, hcFin⟩ := (RELAT_1.def13 X (FINSUB_1.Fin a) y).mp hy
      have ⟨hca, hcfin⟩ := (FINSUB_1.def5 a c).mp hcFin
      exact (RELAT_1.def13 X (FINSUB_1.Fin b) y).mpr ⟨c, hpair, (FINSUB_1.def5 b c).mpr ⟨subset_trans hca hab, hcfin⟩⟩
    · intro a y ha hy
      rw [happ a (hdom ▸ ha)] at hy
      obtain ⟨b, hpair, hbFin⟩ := (RELAT_1.def13 X (FINSUB_1.Fin a) y).mp hy
      have ⟨hba, hbfin⟩ := (FINSUB_1.def5 a b).mp hbFin
      refine ⟨b, hbfin, hba, ?_⟩
      rw [happ b (hC1.1 a b (hdom ▸ ha) hba)]
      exact (RELAT_1.def13 X (FINSUB_1.Fin b) y).mpr ⟨b, hpair, (FINSUB_1.def5 b b).mpr ⟨subset_refl b, hbfin⟩⟩
  have hgr : X = graph f := by
    apply subset_antisymm
    · intro p hp
      obtain ⟨a, y, haC1, _, rfl⟩ := (ZFMISC_1.def2 C1 (TARSKI.union C2) p).mp (hXsub p hp)
      have hafin : FINSET_1.isFinite a := by
        have h := hXfin (TARSKI.pair a y) hp
        rwa [XTUPLE_0.fst_pair] at h
      refine (th24 hf.1.1 a y).mpr ⟨hafin, hdom.symm ▸ haC1, ?_⟩
      rw [happ a haC1]
      exact (RELAT_1.def13 X (FINSUB_1.Fin a) y).mpr ⟨a, hp, (FINSUB_1.def5 a a).mpr ⟨subset_refl a, hafin⟩⟩
    · intro p hp
      obtain ⟨a, y, hafin, rfl, hadom, hya⟩ := (def16 hf.1.1 p).mp hp
      have haC1 : a ∈ C1 := hdom ▸ hadom
      rw [happ a haC1] at hya
      obtain ⟨b, hpair, hbFin⟩ := (RELAT_1.def13 X (FINSUB_1.Fin a) y).mp hya
      have ⟨hba, hbfin⟩ := (FINSUB_1.def5 a b).mp hbFin
      exact hXup b a (hC1.1 a b haC1 hba) hbfin haC1 hafin hba y hpair
  exact ⟨f, hf, hfc, hgr, happ⟩

/-- `COHSP_1:29` — existence of a U-continuous function with given graph `X`. -/
theorem th29 {C1 C2 X : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hXsub : X ⊆ ZFMISC_1.product C1 (TARSKI.union C2))
    (hXfin : ∀ x, x ∈ X → FINSET_1.isFinite (XTUPLE_0.fst x))
    (hXup : ∀ a b, a ∈ C1 → FINSET_1.isFinite a → b ∈ C1 → FINSET_1.isFinite b → a ⊆ b →
      ∀ y, TARSKI.pair a y ∈ X → TARSKI.pair b y ∈ X)
    (hXcoh : ∀ a, a ∈ C1 → FINSET_1.isFinite a → ∀ y1 y2,
      TARSKI.pair a y1 ∈ X → TARSKI.pair a y2 ∈ X → TARSKI.upair y1 y2 ∈ C2) :
    ∃ f, FUNCT_2.isFunctionOf f C1 C2 ∧ isUContinuous f ∧ X = graph f := by
  obtain ⟨f, hf, hfc, hgr, _⟩ := lm4 hC1 hC2 hXsub hXfin hXup hXcoh
  exact ⟨f, hf, hfc, hgr⟩

/-- `COHSP_1:30` — for any U-continuous `f : C1 → C2` and `a ∈ C1`, `f.a = (graph f).:Fin a`. -/
theorem th30 {C1 C2 f a : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hf : FUNCT_2.isFunctionOf f C1 C2) (hfc : isUContinuous f) (ha : a ∈ C1) :
    FUNCT_1.apply f a = RELAT_1.image (graph f) (FINSUB_1.Fin a) := by
  have hdom : RELAT_1.dom f = C1 := FUNCT_2.functionOf_dom_eq hf hC2.2.2
  rw [th20 hfc (hdom.symm ▸ hC1.1) (hdom.symm ▸ ha)]
  apply subset_antisymm
  · intro y hy
    obtain ⟨Y, hyY, hYimg⟩ := mem_Union_iff.mp hy
    obtain ⟨b, hbdom, hbFin, rfl⟩ := (FUNCT_1.def6 hf.1.1.2).mp hYimg
    have ⟨_, hbfin⟩ := (FINSUB_1.def5 a b).mp hbFin
    exact (RELAT_1.def13 (graph f) (FINSUB_1.Fin a) y).mpr
      ⟨b, (th24 hf.1.1 b y).mpr ⟨hbfin, hbdom, hyY⟩, hbFin⟩
  · intro y hy
    obtain ⟨b, hpair, hbFin⟩ := (RELAT_1.def13 (graph f) (FINSUB_1.Fin a) y).mp hy
    have ⟨_, hbdom, hyfb⟩ := (th24 hf.1.1 b y).mp hpair
    exact mem_Union_iff.mpr ⟨FUNCT_1.apply f b, hyfb,
      (FUNCT_1.def6 hf.1.1.2).mpr ⟨b, hbdom, hbFin, rfl⟩⟩


-- ============================================================================
-- Section 4: Trace of Stable Function (Def17–Def18, Th31–Th48, Lm5)
-- ============================================================================

/-- `COHSP_1:def 17` — `Trace f = {[a, y] : a ∈ dom f, y ∈ f.a, ∀ b ∈ dom f, b ⊆ a → y ∈ f.b → a = b}`. -/
noncomputable def Trace (f : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (RELAT_1.dom f) (TARSKI.union (RELAT_1.rng f)))
    (fun p => ∃ a y, p = TARSKI.pair a y ∧ a ∈ RELAT_1.dom f ∧ y ∈ FUNCT_1.apply f a ∧
      ∀ b, b ∈ RELAT_1.dom f → b ⊆ a → y ∈ FUNCT_1.apply f b → a = b)

/-- `COHSP_1:def 17` specification. -/
theorem def17 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (x : TarskiSet.{u}) :
    x ∈ Trace f ↔ ∃ a y, x = TARSKI.pair a y ∧ a ∈ RELAT_1.dom f ∧ y ∈ FUNCT_1.apply f a ∧
      ∀ b, b ∈ RELAT_1.dom f → b ⊆ a → y ∈ FUNCT_1.apply f b → a = b := by
  constructor
  · intro hx; exact ((AXIOMS.sep_iff _ _ x).mp hx).2
  · rintro ⟨a, y, rfl, hadom, hya, hmin⟩
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hadom, ?_⟩, a, y, rfl, hadom, hya, hmin⟩
    exact mem_Union_iff.mpr ⟨FUNCT_1.apply f a, hya, (FUNCT_1.def3 hf.2).mpr ⟨a, hadom, rfl⟩⟩

/-- `COHSP_1:31` — `[a, y] ∈ Trace f ↔ a ∈ dom f ∧ y ∈ f.a ∧ ∀ b ∈ dom f, b ⊆ a → y ∈ f.b → a = b`. -/
theorem th31 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (a y : TarskiSet.{u}) :
    TARSKI.pair a y ∈ Trace f ↔ a ∈ RELAT_1.dom f ∧ y ∈ FUNCT_1.apply f a ∧
      ∀ b, b ∈ RELAT_1.dom f → b ⊆ a → y ∈ FUNCT_1.apply f b → a = b := by
  rw [def17 hf]
  constructor
  · rintro ⟨a', y', heq, ha', hy', hmin⟩
    have h1 := XTUPLE_0.th1 heq
    rw [h1.1, h1.2]; exact ⟨ha', hy', hmin⟩
  · rintro ⟨ha, hy, hmin⟩
    exact ⟨a, y, rfl, ha, hy, hmin⟩

/-- Coherence: `Trace f ⊆ [:C1, union C2:]` and `Trace f` is a Relation. -/
theorem Trace_sub {C1 C2 f : TarskiSet.{u}} (hC2ne : C2 ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f C1 C2) :
    Trace f ⊆ ZFMISC_1.product C1 (TARSKI.union C2) := by
  have hdom : RELAT_1.dom f = C1 := FUNCT_2.functionOf_dom_eq hf hC2ne
  intro p hp
  obtain ⟨a, y, rfl, hadom, hya, _⟩ := (def17 hf.1.1 p).mp hp
  exact ZFMISC_1.th87.mpr ⟨hdom ▸ hadom, lm1 hC2ne hf (hdom ▸ hadom) hya⟩

theorem Trace_isRelation (f : TarskiSet.{u}) : RELAT_1.isRelation (Trace f) := by
  intro p hp
  obtain ⟨_, a, y, rfl, _, _, _⟩ := (AXIOMS.sep_iff _ _ p).mp hp
  exact ⟨a, y, rfl⟩

/-- `COHSP_1:32` — if `f` is U-continuous with subset-closed domain, `Trace f ⊆ graph f`. -/
theorem th32 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfc : isUContinuous f)
    (hsc : CLASSES1.isSubsetClosed (RELAT_1.dom f)) : Trace f ⊆ graph f := by
  have ⟨_, _, hfin⟩ := (th21 hf hsc).mp hfc
  intro p hp
  obtain ⟨a, y, rfl, hadom, hya, hmin⟩ := (def17 hf p).mp hp
  obtain ⟨b, hbfin, hba, hyb⟩ := hfin a y hadom hya
  have hab : a = b := hmin b (hsc a b hadom hba) hba hyb
  exact (th24 hf a y).mpr ⟨hab ▸ hbfin, hadom, hya⟩

/-- `COHSP_1:33` — if `f` is U-continuous with subset-closed domain and `[a, y] ∈ Trace f`, then `a` is finite. -/
theorem th33 {f a y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfc : isUContinuous f)
    (hsc : CLASSES1.isSubsetClosed (RELAT_1.dom f)) (h : TARSKI.pair a y ∈ Trace f) :
    FINSET_1.isFinite a :=
  ((th24 hf a y).mp (th32 hf hfc hsc _ h)).1

/-- `COHSP_1:34` — if `f` is `c=-monotone`, `a1 ∪ a2 ∈ C1`, `[a1,y1], [a2,y2] ∈ Trace f`, then `{y1,y2} ∈ C2`. -/
theorem th34 {C1 C2 f a1 a2 y1 y2 : TarskiSet.{u}}
    (hC2 : COH_SP.isCoherenceSpace C2) (hf : FUNCT_2.isFunctionOf f C1 C2)
    (hmono : isSubMonotone f) (hu : a1 ∪ a2 ∈ C1)
    (h1 : TARSKI.pair a1 y1 ∈ Trace f) (h2 : TARSKI.pair a2 y2 ∈ Trace f) :
    TARSKI.upair y1 y2 ∈ C2 := by
  have hdom : RELAT_1.dom f = C1 := FUNCT_2.functionOf_dom_eq hf hC2.2.2
  have ⟨ha1, hy1, _⟩ := (th31 hf.1.1 a1 y1).mp h1
  have ⟨ha2, hy2, _⟩ := (th31 hf.1.1 a2 y2).mp h2
  have hy1u : y1 ∈ FUNCT_1.apply f (a1 ∪ a2) :=
    hmono a1 (a1 ∪ a2) ha1 (hdom.symm ▸ hu) (fun _ h => mem_union_iff.mpr (Or.inl h)) y1 hy1
  have hy2u : y2 ∈ FUNCT_1.apply f (a1 ∪ a2) :=
    hmono a2 (a1 ∪ a2) ha2 (hdom.symm ▸ hu) (fun _ h => mem_union_iff.mpr (Or.inr h)) y2 hy2
  have hfuC2 : FUNCT_1.apply f (a1 ∪ a2) ∈ C2 :=
    (ZFMISC_1.th87.mp (hf.1.2 _ ((FUNCT_1.th1 hf.1.1.2).mpr ⟨hdom.symm ▸ hu, rfl⟩))).2
  exact hC2.1 _ (TARSKI.upair y1 y2) hfuC2 fun z hz => by
    rcases mem_upair_iff.mp hz with rfl | rfl <;> assumption

/-- `COHSP_1:35` — if `f` is `cap-distributive`, `a1 ∪ a2 ∈ C1`, `[a1,y], [a2,y] ∈ Trace f`, then `a1 = a2`. -/
theorem th35 {C1 C2 f a1 a2 y : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hf : FUNCT_2.isFunctionOf f C1 C2) (hcap : isCapDistributive f) (hu : a1 ∪ a2 ∈ C1)
    (h1 : TARSKI.pair a1 y ∈ Trace f) (h2 : TARSKI.pair a2 y ∈ Trace f) : a1 = a2 := by
  have hdom : RELAT_1.dom f = C1 := FUNCT_2.functionOf_dom_eq hf hC2.2.2
  have ⟨ha1, hy1, hmin1⟩ := (th31 hf.1.1 a1 y).mp h1
  have ⟨ha2, hy2, hmin2⟩ := (th31 hf.1.1 a2 y).mp h2
  have hcapC1 : a1 ∩ a2 ∈ C1 := hC1.1 a1 (a1 ∩ a2) (hdom ▸ ha1) (fun _ h => (mem_inter_iff.mp h).1)
  have hlat : includesLatticeOf2 (RELAT_1.dom f) a1 a2 :=
    (th16 _ a1 a2).mpr ⟨ha1, ha2, hdom.symm ▸ hcapC1, hdom.symm ▸ hu⟩
  have hycap : y ∈ FUNCT_1.apply f (a1 ∩ a2) := by
    rw [hcap a1 a2 hlat]; exact mem_inter_iff.mpr ⟨hy1, hy2⟩
  have heq1 : a1 = a1 ∩ a2 := hmin1 (a1 ∩ a2) (hdom.symm ▸ hcapC1) (fun _ h => (mem_inter_iff.mp h).1) hycap
  have heq2 : a2 = a1 ∩ a2 := hmin2 (a1 ∩ a2) (hdom.symm ▸ hcapC1) (fun _ h => (mem_inter_iff.mp h).2) hycap
  exact heq1.trans heq2.symm

/-- `COHSP_1:36` — for U-stable `f, g : C1 → C2`, `Trace f ⊆ Trace g → ∀ a ∈ C1, f.a ⊆ g.a`. -/
theorem th36 {C1 C2 f g a : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hf : FUNCT_2.isFunctionOf f C1 C2) (hg : FUNCT_2.isFunctionOf g C1 C2)
    (hfs : isUStable f) (hgs : isUStable g) (hsub : Trace f ⊆ Trace g) (ha : a ∈ C1) :
    FUNCT_1.apply f a ⊆ FUNCT_1.apply g a := by
  have hdomf : RELAT_1.dom f = C1 := FUNCT_2.functionOf_dom_eq hf hC2.2.2
  have hdomg : RELAT_1.dom g = C1 := FUNCT_2.functionOf_dom_eq hg hC2.2.2
  have ⟨_, hminf⟩ := (th22 hf.1.1 (hdomf.symm ▸ hC1.1) (hdomf.symm ▸ CoherenceSpace_isDUnionClosed hC1)).mp hfs
  have ⟨hmonog, _⟩ := (th22 hg.1.1 (hdomg.symm ▸ hC1.1) (hdomg.symm ▸ CoherenceSpace_isDUnionClosed hC1)).mp hgs
  intro y hy
  obtain ⟨b, _, hba, hyfb, hbmin⟩ := hminf a y (hdomf.symm ▸ ha) hy
  have hbC1 : b ∈ C1 := hC1.1 a b ha hba
  have hpairf : TARSKI.pair b y ∈ Trace f := (th31 hf.1.1 b y).mpr ⟨hdomf.symm ▸ hbC1, hyfb,
    fun c _ hcb hyfc => subset_antisymm (hbmin c (subset_trans hcb hba) hyfc) hcb⟩
  have ⟨hbdomg, hygb, _⟩ := (th31 hg.1.1 b y).mp (hsub _ hpairf)
  exact hmonog b a hbdomg (hdomg.symm ▸ ha) hba y hygb

/-- `COHSP_1:37` — U-stable functions between Coherence_Spaces are uniquely determined by their Traces. -/
theorem th37 {C1 C2 f g : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hf : FUNCT_2.isFunctionOf f C1 C2) (hg : FUNCT_2.isFunctionOf g C1 C2)
    (hfs : isUStable f) (hgs : isUStable g) (htr : Trace f = Trace g) : f = g := by
  have hdomf : RELAT_1.dom f = C1 := FUNCT_2.functionOf_dom_eq hf hC2.2.2
  have hdomg : RELAT_1.dom g = C1 := FUNCT_2.functionOf_dom_eq hg hC2.2.2
  refine FUNCT_1.th2 hf.1.1 hg.1.1 (hdomf.trans hdomg.symm) fun a ha => ?_
  have haC1 : a ∈ C1 := hdomf ▸ ha
  exact subset_antisymm
    (th36 hC1 hC2 hf hg hfs hgs (htr ▸ subset_refl _) haC1)
    (th36 hC1 hC2 hg hf hgs hfs (htr.symm ▸ subset_refl _) haC1)

/-- `COHSP_1:Lm5` — reconstructing a U-stable function from a valid Trace `X ⊆ [:C1, union C2:]`. -/
theorem lm5 {C1 C2 X : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hXsub : X ⊆ ZFMISC_1.product C1 (TARSKI.union C2))
    (hXfin : ∀ x, x ∈ X → FINSET_1.isFinite (XTUPLE_0.fst x))
    (hXcoh : ∀ a b, a ∈ C1 → b ∈ C1 → a ∪ b ∈ C1 → ∀ y1 y2,
      TARSKI.pair a y1 ∈ X → TARSKI.pair b y2 ∈ X → TARSKI.upair y1 y2 ∈ C2)
    (hXinj : ∀ a b, a ∈ C1 → b ∈ C1 → a ∪ b ∈ C1 → ∀ y,
      TARSKI.pair a y ∈ X → TARSKI.pair b y ∈ X → a = b) :
    ∃ f, FUNCT_2.isFunctionOf f C1 C2 ∧ isUStable f ∧ X = Trace f ∧
      ∀ a, a ∈ C1 → FUNCT_1.apply f a = RELAT_1.image X (FINSUB_1.Fin a) := by
  have hgC2 : ∀ a, a ∈ C1 → RELAT_1.image X (FINSUB_1.Fin a) ∈ C2 := by
    intro a haC1
    refine (COH_SP.th6 hC2).mpr fun y1 y2 hy1 hy2 => ?_
    obtain ⟨b1, hpair1, hb1Fin⟩ := (RELAT_1.def13 X (FINSUB_1.Fin a) y1).mp hy1
    obtain ⟨b2, hpair2, hb2Fin⟩ := (RELAT_1.def13 X (FINSUB_1.Fin a) y2).mp hy2
    have hb1a := ((FINSUB_1.def5 a b1).mp hb1Fin).1
    have hb2a := ((FINSUB_1.def5 a b2).mp hb2Fin).1
    have hb12C1 : b1 ∪ b2 ∈ C1 := hC1.1 a (b1 ∪ b2) haC1 fun t ht => (mem_union_iff.mp ht).elim (hb1a t) (hb2a t)
    exact hXcoh b1 b2 (hC1.1 a b1 haC1 hb1a) (hC1.1 a b2 haC1 hb2a) hb12C1 y1 y2 hpair1 hpair2
  let f := mkCohFunc C1 C2 (fun a => RELAT_1.image X (FINSUB_1.Fin a))
  have hf := mkCohFunc_isFunctionOf hC2.2.2 hgC2
  have hdom : RELAT_1.dom f = C1 := FUNCT_2.functionOf_dom_eq hf hC2.2.2
  have happ : ∀ a, a ∈ C1 → FUNCT_1.apply f a = RELAT_1.image X (FINSUB_1.Fin a) :=
    fun a ha => mkCohFunc_apply hC2.2.2 hgC2 ha
  have hfs : isUStable f := by
    refine (th22 hf.1.1 (hdom.symm ▸ hC1.1) (hdom.symm ▸ CoherenceSpace_isDUnionClosed hC1)).mpr ⟨?_, ?_⟩
    · intro a b ha hb hab y hy
      rw [happ a (hdom ▸ ha)] at hy; rw [happ b (hdom ▸ hb)]
      obtain ⟨c, hpair, hcFin⟩ := (RELAT_1.def13 X (FINSUB_1.Fin a) y).mp hy
      have ⟨hca, hcfin⟩ := (FINSUB_1.def5 a c).mp hcFin
      exact (RELAT_1.def13 X (FINSUB_1.Fin b) y).mpr ⟨c, hpair, (FINSUB_1.def5 b c).mpr ⟨subset_trans hca hab, hcfin⟩⟩
    · intro a y ha hy
      have haC1 : a ∈ C1 := hdom ▸ ha
      rw [happ a haC1] at hy
      obtain ⟨b, hpair, hbFin⟩ := (RELAT_1.def13 X (FINSUB_1.Fin a) y).mp hy
      have ⟨hba, hbfin⟩ := (FINSUB_1.def5 a b).mp hbFin
      have hbC1 : b ∈ C1 := hC1.1 a b haC1 hba
      refine ⟨b, hbfin, hba, ?_, ?_⟩
      · rw [happ b hbC1]
        exact (RELAT_1.def13 X (FINSUB_1.Fin b) y).mpr ⟨b, hpair, (FINSUB_1.def5 b b).mpr ⟨subset_refl b, hbfin⟩⟩
      · intro c hca hyc
        have hcC1 : c ∈ C1 := hC1.1 a c haC1 hca
        rw [happ c hcC1] at hyc
        obtain ⟨d, hpaird, hdFin⟩ := (RELAT_1.def13 X (FINSUB_1.Fin c) y).mp hyc
        have hdc := ((FINSUB_1.def5 c d).mp hdFin).1
        have hdC1 : d ∈ C1 := hC1.1 c d hcC1 hdc
        have hbdC1 : b ∪ d ∈ C1 := hC1.1 a (b ∪ d) haC1 fun t ht =>
          (mem_union_iff.mp ht).elim (hba t) (fun h => hca t (hdc t h))
        have hbd : b = d := hXinj b d hbC1 hdC1 hbdC1 y hpair hpaird
        exact hbd ▸ hdc
  have htr : X = Trace f := by
    apply subset_antisymm
    · intro p hp
      obtain ⟨a, y, haC1, _, rfl⟩ := (ZFMISC_1.def2 C1 (TARSKI.union C2) p).mp (hXsub p hp)
      have hafin : FINSET_1.isFinite a := by
        have h := hXfin (TARSKI.pair a y) hp; rwa [XTUPLE_0.fst_pair] at h
      refine (th31 hf.1.1 a y).mpr ⟨hdom.symm ▸ haC1, ?_, ?_⟩
      · rw [happ a haC1]
        exact (RELAT_1.def13 X (FINSUB_1.Fin a) y).mpr ⟨a, hp, (FINSUB_1.def5 a a).mpr ⟨subset_refl a, hafin⟩⟩
      · intro b hbdom hba hyfb
        have hbC1 : b ∈ C1 := hdom ▸ hbdom
        rw [happ b hbC1] at hyfb
        obtain ⟨c, hpairc, hcFin⟩ := (RELAT_1.def13 X (FINSUB_1.Fin b) y).mp hyfb
        have hcb := ((FINSUB_1.def5 b c).mp hcFin).1
        have hcC1 : c ∈ C1 := hC1.1 b c hbC1 hcb
        have hacC1 : a ∪ c ∈ C1 := hC1.1 a (a ∪ c) haC1 fun t ht =>
          (mem_union_iff.mp ht).elim id (fun h => hba t (hcb t h))
        have hac : a = c := hXinj a c haC1 hcC1 hacC1 y hp hpairc
        exact subset_antisymm (hac ▸ hcb) hba
    · intro p hp
      obtain ⟨a, y, rfl, hadom, hya, hmin⟩ := (def17 hf.1.1 p).mp hp
      have haC1 : a ∈ C1 := hdom ▸ hadom
      rw [happ a haC1] at hya
      obtain ⟨b, hpairb, hbFin⟩ := (RELAT_1.def13 X (FINSUB_1.Fin a) y).mp hya
      have ⟨hba, hbfin⟩ := (FINSUB_1.def5 a b).mp hbFin
      have hbC1 : b ∈ C1 := hC1.1 a b haC1 hba
      have hyfb : y ∈ FUNCT_1.apply f b := by
        rw [happ b hbC1]
        exact (RELAT_1.def13 X (FINSUB_1.Fin b) y).mpr ⟨b, hpairb, (FINSUB_1.def5 b b).mpr ⟨subset_refl b, hbfin⟩⟩
      have hab : a = b := hmin b (hdom.symm ▸ hbC1) hba hyfb
      exact hab ▸ hpairb
  exact ⟨f, hf, hfs, htr, happ⟩

/-- `COHSP_1:38` — existence of a U-stable function with given Trace `X`. -/
theorem th38 {C1 C2 X : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hXsub : X ⊆ ZFMISC_1.product C1 (TARSKI.union C2))
    (hXfin : ∀ x, x ∈ X → FINSET_1.isFinite (XTUPLE_0.fst x))
    (hXcoh : ∀ a b, a ∈ C1 → b ∈ C1 → a ∪ b ∈ C1 → ∀ y1 y2,
      TARSKI.pair a y1 ∈ X → TARSKI.pair b y2 ∈ X → TARSKI.upair y1 y2 ∈ C2)
    (hXinj : ∀ a b, a ∈ C1 → b ∈ C1 → a ∪ b ∈ C1 → ∀ y,
      TARSKI.pair a y ∈ X → TARSKI.pair b y ∈ X → a = b) :
    ∃ f, FUNCT_2.isFunctionOf f C1 C2 ∧ isUStable f ∧ X = Trace f := by
  obtain ⟨f, hf, hfs, htr, _⟩ := lm5 hC1 hC2 hXsub hXfin hXcoh hXinj
  exact ⟨f, hf, hfs, htr⟩

/-- `COHSP_1:39` — for any U-stable `f : C1 → C2` and `a ∈ C1`, `f.a = (Trace f).:Fin a`. -/
theorem th39 {C1 C2 f a : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hf : FUNCT_2.isFunctionOf f C1 C2) (hfs : isUStable f) (ha : a ∈ C1) :
    FUNCT_1.apply f a = RELAT_1.image (Trace f) (FINSUB_1.Fin a) := by
  have hdom : RELAT_1.dom f = C1 := FUNCT_2.functionOf_dom_eq hf hC2.2.2
  have ⟨hmono, hmin⟩ := (th22 hf.1.1 (hdom.symm ▸ hC1.1) (hdom.symm ▸ CoherenceSpace_isDUnionClosed hC1)).mp hfs
  apply subset_antisymm
  · intro y hy
    obtain ⟨b, hbfin, hba, hyfb, hbmin⟩ := hmin a y (hdom.symm ▸ ha) hy
    have hbC1 : b ∈ C1 := hC1.1 a b ha hba
    have htr : TARSKI.pair b y ∈ Trace f := (th31 hf.1.1 b y).mpr ⟨hdom.symm ▸ hbC1, hyfb,
      fun c _ hcb hyfc => subset_antisymm (hbmin c (subset_trans hcb hba) hyfc) hcb⟩
    exact (RELAT_1.def13 (Trace f) (FINSUB_1.Fin a) y).mpr ⟨b, htr, (FINSUB_1.def5 a b).mpr ⟨hba, hbfin⟩⟩
  · intro y hy
    obtain ⟨b, hpair, hbFin⟩ := (RELAT_1.def13 (Trace f) (FINSUB_1.Fin a) y).mp hy
    have hba := ((FINSUB_1.def5 a b).mp hbFin).1
    have ⟨hbdom, hyfb, _⟩ := (th31 hf.1.1 b y).mp hpair
    exact hmono b a hbdom (hdom.symm ▸ ha) hba y hyfb

/-- `COHSP_1:40` — for U-stable `f : C1 → C2`, `y ∈ f.a ↔ ∃ b ∈ C1, [b, y] ∈ Trace f ∧ b ⊆ a`. -/
theorem th40 {C1 C2 f a y : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hf : FUNCT_2.isFunctionOf f C1 C2) (hfs : isUStable f) (ha : a ∈ C1) :
    y ∈ FUNCT_1.apply f a ↔ ∃ b, b ∈ C1 ∧ TARSKI.pair b y ∈ Trace f ∧ b ⊆ a := by
  have hdom : RELAT_1.dom f = C1 := FUNCT_2.functionOf_dom_eq hf hC2.2.2
  rw [th39 hC1 hC2 hf hfs ha]
  constructor
  · intro hy
    obtain ⟨b, hpair, hbFin⟩ := (RELAT_1.def13 (Trace f) (FINSUB_1.Fin a) y).mp hy
    have hba := ((FINSUB_1.def5 a b).mp hbFin).1
    exact ⟨b, hC1.1 a b ha hba, hpair, hba⟩
  · rintro ⟨b, _, hpair, hba⟩
    have hbfin : FINSET_1.isFinite b := th33 hf.1.1 hfs.2.1 (hdom.symm ▸ hC1.1) hpair
    exact (RELAT_1.def13 (Trace f) (FINSUB_1.Fin a) y).mpr ⟨b, hpair, (FINSUB_1.def5 a b).mpr ⟨hba, hbfin⟩⟩

/-- `COHSP_1:41` — there exists a U-stable `f : C1 → C2` with `Trace f = {}`. -/
theorem th41 {C1 C2 : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2) :
    ∃ f, FUNCT_2.isFunctionOf f C1 C2 ∧ isUStable f ∧ Trace f = (∅ : TarskiSet.{u}) := by
  obtain ⟨f, hf, hfs, htr⟩ := th38 (X := ∅) hC1 hC2 (empty_sub _)
    (fun _ h => False.elim (mem_empty_false h))
    (fun _ _ _ _ _ _ _ h => False.elim (mem_empty_false h))
    (fun _ _ _ _ _ _ h => False.elim (mem_empty_false h))
  exact ⟨f, hf, hfs, htr.symm⟩

/-- `COHSP_1:42` — for finite `a ∈ C1` and `y ∈ union C2`, there exists U-stable `f` with `Trace f = {[a, y]}`. -/
theorem th42 {C1 C2 a y : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (haC1 : a ∈ C1) (hafin : FINSET_1.isFinite a) (hy : y ∈ TARSKI.union C2) :
    ∃ f, FUNCT_2.isFunctionOf f C1 C2 ∧ isUStable f ∧ Trace f = TARSKI.singleton (TARSKI.pair a y) := by
  let X := TARSKI.singleton (TARSKI.pair a y)
  have hXsub : X ⊆ ZFMISC_1.product C1 (TARSKI.union C2) := fun p hp => by
    rw [mem_singleton_iff.mp hp]; exact ZFMISC_1.th87.mpr ⟨haC1, hy⟩
  have hXfin : ∀ x, x ∈ X → FINSET_1.isFinite (XTUPLE_0.fst x) := fun x hx => by
    rw [mem_singleton_iff.mp hx, XTUPLE_0.fst_pair]; exact hafin
  have hXcoh : ∀ a1 a2, a1 ∈ C1 → a2 ∈ C1 → a1 ∪ a2 ∈ C1 → ∀ y1 y2,
      TARSKI.pair a1 y1 ∈ X → TARSKI.pair a2 y2 ∈ X → TARSKI.upair y1 y2 ∈ C2 := by
    intro a1 a2 _ _ _ y1 y2 h1 h2
    have hy1 : y1 = y := (XTUPLE_0.th1 (mem_singleton_iff.mp h1)).2
    have hy2 : y2 = y := (XTUPLE_0.th1 (mem_singleton_iff.mp h2)).2
    rw [hy1, hy2]
    have hsing : TARSKI.upair y y = TARSKI.singleton y := ENUMSET1.th29
    rw [hsing]; exact COH_SP.th4 hC2 hy
  have hXinj : ∀ a1 a2, a1 ∈ C1 → a2 ∈ C1 → a1 ∪ a2 ∈ C1 → ∀ y0,
      TARSKI.pair a1 y0 ∈ X → TARSKI.pair a2 y0 ∈ X → a1 = a2 := by
    intro a1 a2 _ _ _ y0 h1 h2
    have ha1 := (XTUPLE_0.th1 (mem_singleton_iff.mp h1)).1
    have ha2 := (XTUPLE_0.th1 (mem_singleton_iff.mp h2)).1
    exact ha1.trans ha2.symm
  obtain ⟨f, hf, hfs, htr⟩ := th38 hC1 hC2 hXsub hXfin hXcoh hXinj
  exact ⟨f, hf, hfs, htr.symm⟩

/-- `COHSP_1:43` — if `Trace f = {[a, y]}`, then `f.b = {y}` when `a ⊆ b` and `f.b = {}` otherwise. -/
theorem th43 {C1 C2 a y f b : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hf : FUNCT_2.isFunctionOf f C1 C2) (hfs : isUStable f)
    (htr : Trace f = TARSKI.singleton (TARSKI.pair a y)) (hb : b ∈ C1) :
    (a ⊆ b → FUNCT_1.apply f b = TARSKI.singleton y) ∧
    (¬ a ⊆ b → FUNCT_1.apply f b = (∅ : TarskiSet.{u})) := by
  have hdom : RELAT_1.dom f = C1 := FUNCT_2.functionOf_dom_eq hf hC2.2.2
  have haC1 : a ∈ C1 := by
    have hmem : TARSKI.pair a y ∈ Trace f := htr.symm ▸ mem_singleton_iff.mpr rfl
    exact hdom ▸ ((th31 hf.1.1 a y).mp hmem).1
  constructor
  · intro hab
    apply subset_antisymm
    · intro z hz
      obtain ⟨c, _, hc, _⟩ := (th40 hC1 hC2 hf hfs hb).mp hz
      rw [htr] at hc
      exact mem_singleton_iff.mpr (XTUPLE_0.th1 (mem_singleton_iff.mp hc)).2
    · intro z hz
      rw [mem_singleton_iff.mp hz]
      exact (th40 hC1 hC2 hf hfs hb).mpr ⟨a, haC1, htr.symm ▸ mem_singleton_iff.mpr rfl, hab⟩
  · intro hnab
    apply subset_antisymm _ (empty_sub _)
    intro z hz
    obtain ⟨c, _, hc, hcb⟩ := (th40 hC1 hC2 hf hfs hb).mp hz
    rw [htr] at hc
    have hca : c = a := (XTUPLE_0.th1 (mem_singleton_iff.mp hc)).1
    exact False.elim (hnab (hca ▸ hcb))

/-- `COHSP_1:44` — every subset `X ⊆ Trace f` of a U-stable trace is the Trace of some U-stable `g`. -/
theorem th44 {C1 C2 f X : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hf : FUNCT_2.isFunctionOf f C1 C2) (hfs : isUStable f) (hX : X ⊆ Trace f) :
    ∃ g, FUNCT_2.isFunctionOf g C1 C2 ∧ isUStable g ∧ Trace g = X := by
  have hdom : RELAT_1.dom f = C1 := FUNCT_2.functionOf_dom_eq hf hC2.2.2
  have hXsub : X ⊆ ZFMISC_1.product C1 (TARSKI.union C2) := subset_trans hX (Trace_sub hC2.2.2 hf)
  have hXfin : ∀ x, x ∈ X → FINSET_1.isFinite (XTUPLE_0.fst x) := fun x hx => by
    obtain ⟨a, y, rfl, _, _, _⟩ := (def17 hf.1.1 x).mp (hX x hx)
    rw [XTUPLE_0.fst_pair]
    exact th33 hf.1.1 hfs.2.1 (hdom.symm ▸ hC1.1) (hX _ hx)
  have hmono : isSubMonotone f := dUnionDistributive_isSubMonotone hf.1.1 hfs.2.1.2
  obtain ⟨g, hg, hgs, htr⟩ := th38 hC1 hC2 hXsub hXfin
    (fun a b _ _ hu y1 y2 h1 h2 => th34 hC2 hf hmono hu (hX _ h1) (hX _ h2))
    (fun a b _ _ hu y h1 h2 => th35 hC1 hC2 hf hfs.2.2 hu (hX _ h1) (hX _ h2))
  exact ⟨g, hg, hgs, htr.symm⟩

/-- `COHSP_1:45` — binary completeness of U-stable traces. -/
theorem th45 {C1 C2 A : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hA : ∀ x y, x ∈ A → y ∈ A → ∃ f, FUNCT_2.isFunctionOf f C1 C2 ∧ isUStable f ∧ x ∪ y = Trace f) :
    ∃ f, FUNCT_2.isFunctionOf f C1 C2 ∧ isUStable f ∧ TARSKI.union A = Trace f := by
  have hUsub : TARSKI.union A ⊆ ZFMISC_1.product C1 (TARSKI.union C2) := fun p hp => by
    obtain ⟨x, hpx, hxA⟩ := mem_Union_iff.mp hp
    obtain ⟨f, hf, _, htr⟩ := hA x x hxA hxA
    rw [union_self] at htr
    exact Trace_sub hC2.2.2 hf p (htr ▸ hpx)
  have hUfin : ∀ p, p ∈ TARSKI.union A → FINSET_1.isFinite (XTUPLE_0.fst p) := fun p hp => by
    obtain ⟨x, hpx, hxA⟩ := mem_Union_iff.mp hp
    obtain ⟨f, hf, hfs, htr⟩ := hA x x hxA hxA
    rw [union_self] at htr
    have hdom : RELAT_1.dom f = C1 := FUNCT_2.functionOf_dom_eq hf hC2.2.2
    obtain ⟨a, y, rfl, _, _, _⟩ := (def17 hf.1.1 p).mp (htr ▸ hpx)
    rw [XTUPLE_0.fst_pair]
    exact th33 hf.1.1 hfs.2.1 (hdom.symm ▸ hC1.1) (htr ▸ hpx)
  have hUcoh : ∀ a b, a ∈ C1 → b ∈ C1 → a ∪ b ∈ C1 → ∀ y1 y2,
      TARSKI.pair a y1 ∈ TARSKI.union A → TARSKI.pair b y2 ∈ TARSKI.union A → TARSKI.upair y1 y2 ∈ C2 := by
    intro a b _ _ hu y1 y2 h1 h2
    obtain ⟨x1, h1x, hx1A⟩ := mem_Union_iff.mp h1
    obtain ⟨x2, h2x, hx2A⟩ := mem_Union_iff.mp h2
    obtain ⟨f, hf, hfs, htr⟩ := hA x1 x2 hx1A hx2A
    have hmono : isSubMonotone f := dUnionDistributive_isSubMonotone hf.1.1 hfs.2.1.2
    exact th34 hC2 hf hmono hu
      (htr ▸ mem_union_iff.mpr (Or.inl h1x)) (htr ▸ mem_union_iff.mpr (Or.inr h2x))
  have hUinj : ∀ a b, a ∈ C1 → b ∈ C1 → a ∪ b ∈ C1 → ∀ y,
      TARSKI.pair a y ∈ TARSKI.union A → TARSKI.pair b y ∈ TARSKI.union A → a = b := by
    intro a b _ _ hu y h1 h2
    obtain ⟨x1, h1x, hx1A⟩ := mem_Union_iff.mp h1
    obtain ⟨x2, h2x, hx2A⟩ := mem_Union_iff.mp h2
    obtain ⟨f, hf, hfs, htr⟩ := hA x1 x2 hx1A hx2A
    exact th35 hC1 hC2 hf hfs.2.2 hu
      (htr ▸ mem_union_iff.mpr (Or.inl h1x)) (htr ▸ mem_union_iff.mpr (Or.inr h2x))
  exact th38 hC1 hC2 hUsub hUfin hUcoh hUinj

/-- `COHSP_1:def 18` — `StabCoh(C1, C2) = {Trace f : f U-stable Function of C1, C2}`. -/
noncomputable def StabCoh (C1 C2 : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product C1 (TARSKI.union C2)))
    (fun x => ∃ f, FUNCT_2.isFunctionOf f C1 C2 ∧ isUStable f ∧ x = Trace f)

/-- `COHSP_1:def 18` specification. -/
theorem def18 {C1 C2 : TarskiSet.{u}} (hC2ne : C2 ≠ ∅) (x : TarskiSet.{u}) :
    x ∈ StabCoh C1 C2 ↔ ∃ f, FUNCT_2.isFunctionOf f C1 C2 ∧ isUStable f ∧ x = Trace f := by
  constructor
  · intro hx; exact ((AXIOMS.sep_iff _ _ x).mp hx).2
  · rintro ⟨f, hf, hfs, rfl⟩
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (Trace_sub hC2ne hf), f, hf, hfs, rfl⟩

/-- Registration: `StabCoh(C1, C2)` is a Coherence_Space. -/
theorem StabCoh_isCoherenceSpace {C1 C2 : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2) :
    COH_SP.isCoherenceSpace (StabCoh C1 C2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hyx
    obtain ⟨f, hf, hfs, rfl⟩ := (def18 hC2.2.2 x).mp hx
    obtain ⟨g, hg, hgs, htr⟩ := th44 hC1 hC2 hf hfs hyx
    exact (def18 hC2.2.2 y).mpr ⟨g, hg, hgs, htr.symm⟩
  · refine (def1 _).mpr fun A hA => ?_
    obtain ⟨f, hf, hfs, htr⟩ := th45 hC1 hC2 fun x y hx hy => (def18 hC2.2.2 (x ∪ y)).mp (hA x y hx hy)
    exact (def18 hC2.2.2 _).mpr ⟨f, hf, hfs, htr⟩
  · obtain ⟨f, hf, hfs, htr⟩ := th41 hC1 hC2
    exact fun h0 => mem_empty_false (h0 ▸ (def18 hC2.2.2 ∅).mpr ⟨f, hf, hfs, htr.symm⟩)

/-- `COHSP_1:46` — `Trace f ⊆ [:Sub_of_Fin C1, union C2:]`. -/
theorem th46 {C1 C2 f : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hf : FUNCT_2.isFunctionOf f C1 C2) (hfs : isUStable f) :
    Trace f ⊆ ZFMISC_1.product (Sub_of_Fin C1) (TARSKI.union C2) := by
  have hdom : RELAT_1.dom f = C1 := FUNCT_2.functionOf_dom_eq hf hC2.2.2
  intro p hp
  obtain ⟨a, y, rfl, hadom, hya, _⟩ := (def17 hf.1.1 p).mp hp
  have hafin := th33 hf.1.1 hfs.2.1 (hdom.symm ▸ hC1.1) hp
  exact ZFMISC_1.th87.mpr ⟨(def3 C1 a).mpr ⟨hdom ▸ hadom, hafin⟩, lm1 hC2.2.2 hf (hdom ▸ hadom) hya⟩

/-- `COHSP_1:47` — `union StabCoh(C1, C2) = [:Sub_of_Fin C1, union C2:]`. -/
theorem th47 {C1 C2 : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2) :
    TARSKI.union (StabCoh C1 C2) = ZFMISC_1.product (Sub_of_Fin C1) (TARSKI.union C2) := by
  apply subset_antisymm
  · intro p hp
    obtain ⟨x, hpx, hxS⟩ := mem_Union_iff.mp hp
    obtain ⟨f, hf, hfs, rfl⟩ := (def18 hC2.2.2 x).mp hxS
    exact th46 hC1 hC2 hf hfs p hpx
  · intro p hp
    obtain ⟨a, y, haSub, hyU, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    have ⟨haC1, hafin⟩ := (def3 C1 a).mp haSub
    obtain ⟨f, hf, hfs, htr⟩ := th42 hC1 hC2 haC1 hafin hyU
    exact mem_Union_iff.mpr ⟨Trace f, htr.symm ▸ mem_singleton_iff.mpr rfl,
      (def18 hC2.2.2 _).mpr ⟨f, hf, hfs, rfl⟩⟩

/-- `COHSP_1:48` — Web of `StabCoh(C1, C2)`. -/
theorem th48 {C1 C2 a b y1 y2 : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (haC1 : a ∈ C1) (hafin : FINSET_1.isFinite a) (hbC1 : b ∈ C1) (hbfin : FINSET_1.isFinite b) :
    TARSKI.pair (TARSKI.pair a y1) (TARSKI.pair b y2) ∈ COH_SP.Web (StabCoh C1 C2) ↔
      (¬ a ∪ b ∈ C1 ∧ y1 ∈ TARSKI.union C2 ∧ y2 ∈ TARSKI.union C2) ∨
      (TARSKI.pair y1 y2 ∈ COH_SP.Web C2 ∧ (y1 = y2 → a = b)) := by
  rw [COH_SP.def2]
  constructor
  · rintro ⟨X, hXS, h1, h2⟩
    obtain ⟨f, hf, hfs, rfl⟩ := (def18 hC2.2.2 X).mp hXS
    have hsub := th46 hC1 hC2 hf hfs
    have hy1 : y1 ∈ TARSKI.union C2 := (ZFMISC_1.th87.mp (hsub _ h1)).2
    have hy2 : y2 ∈ TARSKI.union C2 := (ZFMISC_1.th87.mp (hsub _ h2)).2
    by_cases hu : a ∪ b ∈ C1
    · right
      have hmono : isSubMonotone f := dUnionDistributive_isSubMonotone hf.1.1 hfs.2.1.2
      have hy12 : TARSKI.upair y1 y2 ∈ C2 := th34 hC2 hf hmono hu h1 h2
      refine ⟨(COH_SP.def2 C2 y1 y2).mpr ⟨TARSKI.upair y1 y2, hy12, mem_upair_iff.mpr (Or.inl rfl), mem_upair_iff.mpr (Or.inr rfl)⟩, fun hy => ?_⟩
      subst hy
      exact th35 hC1 hC2 hf hfs.2.2 hu h1 h2
    · exact Or.inl ⟨hu, hy1, hy2⟩
  · intro h
    let X := TARSKI.upair (TARSKI.pair a y1) (TARSKI.pair b y2)
    have hy12U : y1 ∈ TARSKI.union C2 ∧ y2 ∈ TARSKI.union C2 := by
      rcases h with ⟨_, h1, h2⟩ | ⟨hW, _⟩
      · exact ⟨h1, h2⟩
      · obtain ⟨Y, hYC2, hy1Y, hy2Y⟩ := (COH_SP.def2 C2 y1 y2).mp hW
        exact ⟨mem_Union_iff.mpr ⟨Y, hy1Y, hYC2⟩, mem_Union_iff.mpr ⟨Y, hy2Y, hYC2⟩⟩
    have hXsub : X ⊆ ZFMISC_1.product C1 (TARSKI.union C2) := fun p hp => by
      rcases mem_upair_iff.mp hp with rfl | rfl
      · exact ZFMISC_1.th87.mpr ⟨haC1, hy12U.1⟩
      · exact ZFMISC_1.th87.mpr ⟨hbC1, hy12U.2⟩
    have hXfin : ∀ x, x ∈ X → FINSET_1.isFinite (XTUPLE_0.fst x) := fun x hx => by
      rcases mem_upair_iff.mp hx with rfl | rfl
      · rw [XTUPLE_0.fst_pair]; exact hafin
      · rw [XTUPLE_0.fst_pair]; exact hbfin
    have hXcoh : ∀ a1 a2, a1 ∈ C1 → a2 ∈ C1 → a1 ∪ a2 ∈ C1 → ∀ z1 z2,
        TARSKI.pair a1 z1 ∈ X → TARSKI.pair a2 z2 ∈ X → TARSKI.upair z1 z2 ∈ C2 := by
      intro a1 a2 _ _ hu z1 z2 h1 h2
      rcases mem_upair_iff.mp h1 with heq1 | heq1 <;> rcases mem_upair_iff.mp h2 with heq2 | heq2
      · have e1 := XTUPLE_0.th1 heq1; have e2 := XTUPLE_0.th1 heq2
        rw [e1.2, e2.2, ENUMSET1.th29]; exact COH_SP.th4 hC2 hy12U.1
      · have e1 := XTUPLE_0.th1 heq1; have e2 := XTUPLE_0.th1 heq2
        rw [e1.1, e2.1] at hu; rw [e1.2, e2.2]
        rcases h with ⟨hnu, _, _⟩ | ⟨hW, _⟩
        · exact False.elim (hnu hu)
        · obtain ⟨Y, hYC2, hy1Y, hy2Y⟩ := (COH_SP.def2 C2 y1 y2).mp hW
          exact hC2.1 Y _ hYC2 fun t ht => by rcases mem_upair_iff.mp ht with rfl | rfl <;> assumption
      · have e1 := XTUPLE_0.th1 heq1; have e2 := XTUPLE_0.th1 heq2
        rw [e1.1, e2.1, union_comm] at hu; rw [e1.2, e2.2]
        rcases h with ⟨hnu, _, _⟩ | ⟨hW, _⟩
        · exact False.elim (hnu hu)
        · obtain ⟨Y, hYC2, hy1Y, hy2Y⟩ := (COH_SP.def2 C2 y1 y2).mp hW
          exact hC2.1 Y _ hYC2 fun t ht => by rcases mem_upair_iff.mp ht with rfl | rfl <;> assumption
      · have e1 := XTUPLE_0.th1 heq1; have e2 := XTUPLE_0.th1 heq2
        rw [e1.2, e2.2, ENUMSET1.th29]; exact COH_SP.th4 hC2 hy12U.2
    have hXinj : ∀ a1 a2, a1 ∈ C1 → a2 ∈ C1 → a1 ∪ a2 ∈ C1 → ∀ z,
        TARSKI.pair a1 z ∈ X → TARSKI.pair a2 z ∈ X → a1 = a2 := by
      intro a1 a2 _ _ hu z h1 h2
      rcases mem_upair_iff.mp h1 with heq1 | heq1 <;> rcases mem_upair_iff.mp h2 with heq2 | heq2
      · exact (XTUPLE_0.th1 heq1).1.trans (XTUPLE_0.th1 heq2).1.symm
      · have e1 := XTUPLE_0.th1 heq1; have e2 := XTUPLE_0.th1 heq2
        rw [e1.1, e2.1] at hu
        rcases h with ⟨hnu, _, _⟩ | ⟨_, hinj⟩
        · exact False.elim (hnu hu)
        · rw [e1.1, e2.1]; exact hinj (e1.2.symm.trans e2.2)
      · have e1 := XTUPLE_0.th1 heq1; have e2 := XTUPLE_0.th1 heq2
        rw [e1.1, e2.1, union_comm] at hu
        rcases h with ⟨hnu, _, _⟩ | ⟨_, hinj⟩
        · exact False.elim (hnu hu)
        · rw [e1.1, e2.1]; exact (hinj (e2.2.symm.trans e1.2)).symm
      · exact (XTUPLE_0.th1 heq1).1.trans (XTUPLE_0.th1 heq2).1.symm
    obtain ⟨f, hf, hfs, htr⟩ := th38 hC1 hC2 hXsub hXfin hXcoh hXinj
    exact ⟨X, (def18 hC2.2.2 X).mpr ⟨f, hf, hfs, htr⟩, mem_upair_iff.mpr (Or.inl rfl), mem_upair_iff.mpr (Or.inr rfl)⟩

-- ============================================================================
-- Section 5: Trace of Linear Function (Th49–Th64, Def19–Def20, Lm6)
-- ============================================================================

/-- `COHSP_1:49` — a U-stable `f : C1 → C2` is U-linear iff every `[a, y] ∈ Trace f` has singleton `a = {x}`. -/
theorem th49 {C1 C2 f : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hf : FUNCT_2.isFunctionOf f C1 C2) (hfs : isUStable f) :
    isULinear f ↔ ∀ a y, TARSKI.pair a y ∈ Trace f → ∃ x, a = TARSKI.singleton x := by
  have hdom : RELAT_1.dom f = C1 := FUNCT_2.functionOf_dom_eq hf hC2.2.2
  have hsc : CLASSES1.isSubsetClosed (RELAT_1.dom f) := hdom.symm ▸ hC1.1
  have hdcl : isDUnionClosed (RELAT_1.dom f) := hdom.symm ▸ CoherenceSpace_isDUnionClosed hC1
  constructor
  · intro hlin a y hpair
    have ⟨_, hsing⟩ := (th23 hf.1.1 hsc hdcl).mp hlin
    have ⟨hadom, hya, hmin⟩ := (th31 hf.1.1 a y).mp hpair
    obtain ⟨x, hxa, hyx, _⟩ := hsing a y hadom hya
    have hsub : TARSKI.singleton x ⊆ a := fun t ht => by rw [mem_singleton_iff.mp ht]; exact hxa
    exact ⟨x, hmin (TARSKI.singleton x) (hsc a _ hadom hsub) hsub hyx⟩
  · intro hsing
    have hmono : isSubMonotone f := dUnionDistributive_isSubMonotone hf.1.1 hfs.2.1.2
    refine (th23 hf.1.1 hsc hdcl).mpr ⟨hmono, fun a y ha hy => ?_⟩
    have haC1 : a ∈ C1 := hdom ▸ ha
    obtain ⟨b, hbC1, hpair, hba⟩ := (th40 hC1 hC2 hf hfs haC1).mp hy
    obtain ⟨x, rfl⟩ := hsing b y hpair
    have hxa : x ∈ a := hba x (mem_singleton_iff.mpr rfl)
    have ⟨_, hyx, _⟩ := (th31 hf.1.1 (TARSKI.singleton x) y).mp hpair
    refine ⟨x, hxa, hyx, fun c hca hyc => ?_⟩
    have hcC1 : c ∈ C1 := hC1.1 a c haC1 hca
    obtain ⟨d, hdC1, hpaird, hdc⟩ := (th40 hC1 hC2 hf hfs hcC1).mp hyc
    have huC1 : TARSKI.singleton x ∪ d ∈ C1 := hC1.1 a _ haC1 fun t ht =>
      (mem_union_iff.mp ht).elim (hba t) (fun h => hca t (hdc t h))
    have heq : TARSKI.singleton x = d := th35 hC1 hC2 hf hfs.2.2 huC1 hpair hpaird
    exact hdc x (heq ▸ mem_singleton_iff.mpr rfl)

/-- `COHSP_1:def 19` — `LinTrace f = {[x, y] : [{x}, y] ∈ Trace f}`. -/
noncomputable def LinTrace (f : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (TARSKI.union (RELAT_1.dom f)) (TARSKI.union (RELAT_1.rng f)))
    (fun p => ∃ y z, p = TARSKI.pair y z ∧ TARSKI.pair (TARSKI.singleton y) z ∈ Trace f)

/-- `COHSP_1:def 19` specification. -/
theorem def19 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (x : TarskiSet.{u}) :
    x ∈ LinTrace f ↔ ∃ y z, x = TARSKI.pair y z ∧ TARSKI.pair (TARSKI.singleton y) z ∈ Trace f := by
  constructor
  · intro hx; exact ((AXIOMS.sep_iff _ _ x).mp hx).2
  · rintro ⟨y, z, rfl, htr⟩
    have ⟨hsdom, hzs, _⟩ := (th31 hf (TARSKI.singleton y) z).mp htr
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨?_, ?_⟩, y, z, rfl, htr⟩
    · exact mem_Union_iff.mpr ⟨TARSKI.singleton y, mem_singleton_iff.mpr rfl, hsdom⟩
    · exact mem_Union_iff.mpr ⟨FUNCT_1.apply f (TARSKI.singleton y), hzs,
        (FUNCT_1.def3 hf.2).mpr ⟨TARSKI.singleton y, hsdom, rfl⟩⟩

/-- `COHSP_1:50` — `[x, y] ∈ LinTrace f ↔ [{x}, y] ∈ Trace f`. -/
theorem th50 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (x y : TarskiSet.{u}) :
    TARSKI.pair x y ∈ LinTrace f ↔ TARSKI.pair (TARSKI.singleton x) y ∈ Trace f := by
  rw [def19 hf]
  constructor
  · rintro ⟨x', y', heq, htr⟩
    have h1 := XTUPLE_0.th1 heq; rwa [h1.1, h1.2]
  · intro htr; exact ⟨x, y, rfl, htr⟩

/-- `COHSP_1:51` — if `f.{} = {}`, `{x} ∈ dom f`, and `y ∈ f.{x}`, then `[x, y] ∈ LinTrace f`. -/
theorem th51 {f x y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (h0 : FUNCT_1.apply f (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}))
    (hx : TARSKI.singleton x ∈ RELAT_1.dom f) (hy : y ∈ FUNCT_1.apply f (TARSKI.singleton x)) :
    TARSKI.pair x y ∈ LinTrace f := by
  refine (th50 hf x y).mpr ((th31 hf (TARSKI.singleton x) y).mpr ⟨hx, hy, fun b _ hbs hyb => ?_⟩)
  by_cases hb0 : b = ∅
  · rw [hb0, h0] at hyb; exact False.elim (mem_empty_false hyb)
  · obtain ⟨w, hwb⟩ := XBOOLE_0.th7 hb0
    have hwx : w = x := mem_singleton_iff.mp (hbs w hwb)
    exact subset_antisymm (fun t ht => by rw [mem_singleton_iff.mp ht, ← hwx]; exact hwb) hbs

/-- `COHSP_1:52` — if `[x, y] ∈ LinTrace f`, then `{x} ∈ dom f` and `y ∈ f.{x}`. -/
theorem th52 {f x y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (h : TARSKI.pair x y ∈ LinTrace f) :
    TARSKI.singleton x ∈ RELAT_1.dom f ∧ y ∈ FUNCT_1.apply f (TARSKI.singleton x) := by
  have h1 := (th31 hf (TARSKI.singleton x) y).mp ((th50 hf x y).mp h)
  exact ⟨h1.1, h1.2.1⟩

/-- Coherence: `LinTrace f ⊆ [:union C1, union C2:]` and `LinTrace f` is a Relation. -/
theorem LinTrace_sub {C1 C2 f : TarskiSet.{u}} (hC2ne : C2 ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f C1 C2) :
    LinTrace f ⊆ ZFMISC_1.product (TARSKI.union C1) (TARSKI.union C2) := by
  have hdom : RELAT_1.dom f = C1 := FUNCT_2.functionOf_dom_eq hf hC2ne
  intro p hp
  obtain ⟨x, y, rfl, htr⟩ := (def19 hf.1.1 p).mp hp
  have ⟨hsdom, hys, _⟩ := (th31 hf.1.1 (TARSKI.singleton x) y).mp htr
  exact ZFMISC_1.th87.mpr
    ⟨mem_Union_iff.mpr ⟨TARSKI.singleton x, mem_singleton_iff.mpr rfl, hdom ▸ hsdom⟩,
     lm1 hC2ne hf (hdom ▸ hsdom) hys⟩

theorem LinTrace_isRelation (f : TarskiSet.{u}) : RELAT_1.isRelation (LinTrace f) := by
  intro p hp
  obtain ⟨_, y, z, rfl, _⟩ := (AXIOMS.sep_iff _ _ p).mp hp
  exact ⟨y, z, rfl⟩

/-- `COHSP_1:def 20` — `LinCoh(C1, C2) = {LinTrace f : f U-linear Function of C1, C2}`. -/
noncomputable def LinCoh (C1 C2 : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product (TARSKI.union C1) (TARSKI.union C2)))
    (fun x => ∃ f, FUNCT_2.isFunctionOf f C1 C2 ∧ isULinear f ∧ x = LinTrace f)

/-- `COHSP_1:def 20` specification. -/
theorem def20 {C1 C2 : TarskiSet.{u}} (hC2ne : C2 ≠ ∅) (x : TarskiSet.{u}) :
    x ∈ LinCoh C1 C2 ↔ ∃ f, FUNCT_2.isFunctionOf f C1 C2 ∧ isULinear f ∧ x = LinTrace f := by
  constructor
  · intro hx; exact ((AXIOMS.sep_iff _ _ x).mp hx).2
  · rintro ⟨f, hf, hfl, rfl⟩
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (LinTrace_sub hC2ne hf), f, hf, hfl, rfl⟩

/-- `COHSP_1:53` — if `f` is `c=-monotone`, `{x1,x2} ∈ C1`, `[x1,y1], [x2,y2] ∈ LinTrace f`, then `{y1,y2} ∈ C2`. -/
theorem th53 {C1 C2 f x1 x2 y1 y2 : TarskiSet.{u}}
    (hC2 : COH_SP.isCoherenceSpace C2) (hf : FUNCT_2.isFunctionOf f C1 C2)
    (hmono : isSubMonotone f) (hx12 : TARSKI.upair x1 x2 ∈ C1)
    (h1 : TARSKI.pair x1 y1 ∈ LinTrace f) (h2 : TARSKI.pair x2 y2 ∈ LinTrace f) :
    TARSKI.upair y1 y2 ∈ C2 := by
  have hu : TARSKI.singleton x1 ∪ TARSKI.singleton x2 = TARSKI.upair x1 x2 := ENUMSET1.th1.symm
  exact th34 hC2 hf hmono (hu.symm ▸ hx12) ((th50 hf.1.1 x1 y1).mp h1) ((th50 hf.1.1 x2 y2).mp h2)

/-- `COHSP_1:54` — if `f` is `cap-distributive`, `{x1,x2} ∈ C1`, `[x1,y], [x2,y] ∈ LinTrace f`, then `x1 = x2`. -/
theorem th54 {C1 C2 f x1 x2 y : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hf : FUNCT_2.isFunctionOf f C1 C2) (hcap : isCapDistributive f)
    (hx12 : TARSKI.upair x1 x2 ∈ C1)
    (h1 : TARSKI.pair x1 y ∈ LinTrace f) (h2 : TARSKI.pair x2 y ∈ LinTrace f) : x1 = x2 := by
  have hu : TARSKI.singleton x1 ∪ TARSKI.singleton x2 = TARSKI.upair x1 x2 := ENUMSET1.th1.symm
  have heq := th35 hC1 hC2 hf hcap (hu.symm ▸ hx12) ((th50 hf.1.1 x1 y).mp h1) ((th50 hf.1.1 x2 y).mp h2)
  exact mem_singleton_iff.mp (heq ▸ mem_singleton_iff.mpr rfl)

/-- `COHSP_1:55` — U-linear functions are uniquely determined by their `LinTrace`. -/
theorem th55 {C1 C2 f g : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hf : FUNCT_2.isFunctionOf f C1 C2) (hg : FUNCT_2.isFunctionOf g C1 C2)
    (hfl : isULinear f) (hgl : isULinear g) (hlt : LinTrace f = LinTrace g) : f = g := by
  refine th37 hC1 hC2 hf hg hfl.1 hgl.1 ?_
  apply subset_antisymm
  · intro p hp
    obtain ⟨a, y, rfl, _, _, _⟩ := (def17 hf.1.1 p).mp hp
    obtain ⟨x, rfl⟩ := (th49 hC1 hC2 hf hfl.1).mp hfl a y hp
    exact (th50 hg.1.1 x y).mp (hlt ▸ (th50 hf.1.1 x y).mpr hp)
  · intro p hp
    obtain ⟨a, y, rfl, _, _, _⟩ := (def17 hg.1.1 p).mp hp
    obtain ⟨x, rfl⟩ := (th49 hC1 hC2 hg hgl.1).mp hgl a y hp
    exact (th50 hf.1.1 x y).mp (hlt.symm ▸ (th50 hg.1.1 x y).mpr hp)

/-- `COHSP_1:Lm6` — reconstructing a U-linear function from a valid `LinTrace` `X ⊆ [:union C1, union C2:]`. -/
theorem lm6 {C1 C2 X : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hXsub : X ⊆ ZFMISC_1.product (TARSKI.union C1) (TARSKI.union C2))
    (hXcoh : ∀ a b, TARSKI.upair a b ∈ C1 → ∀ y1 y2,
      TARSKI.pair a y1 ∈ X → TARSKI.pair b y2 ∈ X → TARSKI.upair y1 y2 ∈ C2)
    (hXinj : ∀ a b, TARSKI.upair a b ∈ C1 → ∀ y,
      TARSKI.pair a y ∈ X → TARSKI.pair b y ∈ X → a = b) :
    ∃ f, FUNCT_2.isFunctionOf f C1 C2 ∧ isULinear f ∧ X = LinTrace f ∧
      ∀ a, a ∈ C1 → FUNCT_1.apply f a = RELAT_1.image X a := by
  have hgC2 : ∀ a, a ∈ C1 → RELAT_1.image X a ∈ C2 := by
    intro a haC1
    refine (COH_SP.th6 hC2).mpr fun y1 y2 hy1 hy2 => ?_
    obtain ⟨x1, h1, hx1a⟩ := (RELAT_1.def13 X a y1).mp hy1
    obtain ⟨x2, h2, hx2a⟩ := (RELAT_1.def13 X a y2).mp hy2
    have hx12C1 : TARSKI.upair x1 x2 ∈ C1 := hC1.1 a _ haC1 fun t ht => by
      rcases mem_upair_iff.mp ht with rfl | rfl <;> assumption
    exact hXcoh x1 x2 hx12C1 y1 y2 h1 h2
  let f := mkCohFunc C1 C2 (fun a => RELAT_1.image X a)
  have hf := mkCohFunc_isFunctionOf hC2.2.2 hgC2
  have hdom : RELAT_1.dom f = C1 := FUNCT_2.functionOf_dom_eq hf hC2.2.2
  have happ : ∀ a, a ∈ C1 → FUNCT_1.apply f a = RELAT_1.image X a :=
    fun a ha => mkCohFunc_apply hC2.2.2 hgC2 ha
  have hfl : isULinear f := by
    refine (th23 hf.1.1 (hdom.symm ▸ hC1.1) (hdom.symm ▸ CoherenceSpace_isDUnionClosed hC1)).mpr ⟨?_, ?_⟩
    · intro a b ha hb hab y hy
      rw [happ a (hdom ▸ ha)] at hy; rw [happ b (hdom ▸ hb)]
      obtain ⟨x, hpair, hxa⟩ := (RELAT_1.def13 X a y).mp hy
      exact (RELAT_1.def13 X b y).mpr ⟨x, hpair, hab x hxa⟩
    · intro a y ha hy
      have haC1 : a ∈ C1 := hdom ▸ ha
      rw [happ a haC1] at hy
      obtain ⟨x, hpair, hxa⟩ := (RELAT_1.def13 X a y).mp hy
      have hsingC1 : TARSKI.singleton x ∈ C1 := hC1.1 a _ haC1 fun t ht => by rw [mem_singleton_iff.mp ht]; exact hxa
      refine ⟨x, hxa, ?_, ?_⟩
      · rw [happ _ hsingC1]
        exact (RELAT_1.def13 X (TARSKI.singleton x) y).mpr ⟨x, hpair, mem_singleton_iff.mpr rfl⟩
      · intro b hba hyb
        rw [happ b (hC1.1 a b haC1 hba)] at hyb
        obtain ⟨x', hpair', hx'b⟩ := (RELAT_1.def13 X b y).mp hyb
        have hxx'C1 : TARSKI.upair x x' ∈ C1 := hC1.1 a _ haC1 fun t ht => by
          rcases mem_upair_iff.mp ht with rfl | rfl
          · exact hxa
          · exact hba _ hx'b
        have heq : x = x' := hXinj x x' hxx'C1 y hpair hpair'
        exact heq ▸ hx'b
  have hlt : X = LinTrace f := by
    apply subset_antisymm
    · intro p hp
      obtain ⟨x, y, hxU, _, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp (hXsub p hp)
      have hsingC1 : TARSKI.singleton x ∈ C1 := COH_SP.th4 hC1 hxU
      refine th51 hf.1.1 (th18 hf.1.1 hfl.2) (hdom.symm ▸ hsingC1) ?_
      rw [happ _ hsingC1]
      exact (RELAT_1.def13 X (TARSKI.singleton x) y).mpr ⟨x, hp, mem_singleton_iff.mpr rfl⟩
    · intro p hp
      obtain ⟨x, y, rfl, htr⟩ := (def19 hf.1.1 p).mp hp
      have ⟨hsdom, hys, _⟩ := (th31 hf.1.1 (TARSKI.singleton x) y).mp htr
      rw [happ _ (hdom ▸ hsdom)] at hys
      obtain ⟨x', hpair', hx's⟩ := (RELAT_1.def13 X (TARSKI.singleton x) y).mp hys
      exact (mem_singleton_iff.mp hx's) ▸ hpair'
  exact ⟨f, hf, hfl, hlt, happ⟩

/-- `COHSP_1:56` — existence of a U-linear function with given `LinTrace` `X`. -/
theorem th56 {C1 C2 X : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hXsub : X ⊆ ZFMISC_1.product (TARSKI.union C1) (TARSKI.union C2))
    (hXcoh : ∀ a b, TARSKI.upair a b ∈ C1 → ∀ y1 y2,
      TARSKI.pair a y1 ∈ X → TARSKI.pair b y2 ∈ X → TARSKI.upair y1 y2 ∈ C2)
    (hXinj : ∀ a b, TARSKI.upair a b ∈ C1 → ∀ y,
      TARSKI.pair a y ∈ X → TARSKI.pair b y ∈ X → a = b) :
    ∃ f, FUNCT_2.isFunctionOf f C1 C2 ∧ isULinear f ∧ X = LinTrace f := by
  obtain ⟨f, hf, hfl, hlt, _⟩ := lm6 hC1 hC2 hXsub hXcoh hXinj
  exact ⟨f, hf, hfl, hlt⟩

/-- `COHSP_1:57` — for any U-linear `f : C1 → C2` and `a ∈ C1`, `f.a = (LinTrace f).:a`. -/
theorem th57 {C1 C2 f a : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hf : FUNCT_2.isFunctionOf f C1 C2) (hfl : isULinear f) (ha : a ∈ C1) :
    FUNCT_1.apply f a = RELAT_1.image (LinTrace f) a := by
  have hdom : RELAT_1.dom f = C1 := FUNCT_2.functionOf_dom_eq hf hC2.2.2
  have hmono : isSubMonotone f := dUnionDistributive_isSubMonotone hf.1.1 hfl.1.2.1.2
  apply subset_antisymm
  · intro y hy
    obtain ⟨b, _, htr, hba⟩ := (th40 hC1 hC2 hf hfl.1 ha).mp hy
    obtain ⟨x, rfl⟩ := (th49 hC1 hC2 hf hfl.1).mp hfl b y htr
    exact (RELAT_1.def13 (LinTrace f) a y).mpr
      ⟨x, (th50 hf.1.1 x y).mpr htr, hba x (mem_singleton_iff.mpr rfl)⟩
  · intro y hy
    obtain ⟨x, hpair, hxa⟩ := (RELAT_1.def13 (LinTrace f) a y).mp hy
    have ⟨hsdom, hys⟩ := th52 hf.1.1 hpair
    exact hmono (TARSKI.singleton x) a hsdom (hdom.symm ▸ ha)
      (fun t ht => by rw [mem_singleton_iff.mp ht]; exact hxa) y hys

/-- `COHSP_1:58` — there exists a U-linear `f : C1 → C2` with `LinTrace f = {}`. -/
theorem th58 {C1 C2 : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2) :
    ∃ f, FUNCT_2.isFunctionOf f C1 C2 ∧ isULinear f ∧ LinTrace f = (∅ : TarskiSet.{u}) := by
  obtain ⟨f, hf, hfl, hlt⟩ := th56 (X := ∅) hC1 hC2 (empty_sub _)
    (fun _ _ _ _ _ h => False.elim (mem_empty_false h))
    (fun _ _ _ _ h => False.elim (mem_empty_false h))
  exact ⟨f, hf, hfl, hlt.symm⟩

/-- `COHSP_1:59` — for `x ∈ union C1` and `y ∈ union C2`, there exists U-linear `f` with `LinTrace f = {[x, y]}`. -/
theorem th59 {C1 C2 x y : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hx : x ∈ TARSKI.union C1) (hy : y ∈ TARSKI.union C2) :
    ∃ f, FUNCT_2.isFunctionOf f C1 C2 ∧ isULinear f ∧ LinTrace f = TARSKI.singleton (TARSKI.pair x y) := by
  let X := TARSKI.singleton (TARSKI.pair x y)
  have hXsub : X ⊆ ZFMISC_1.product (TARSKI.union C1) (TARSKI.union C2) := fun p hp => by
    rw [mem_singleton_iff.mp hp]; exact ZFMISC_1.th87.mpr ⟨hx, hy⟩
  have hXcoh : ∀ a b, TARSKI.upair a b ∈ C1 → ∀ y1 y2,
      TARSKI.pair a y1 ∈ X → TARSKI.pair b y2 ∈ X → TARSKI.upair y1 y2 ∈ C2 := by
    intro a b _ y1 y2 h1 h2
    rw [(XTUPLE_0.th1 (mem_singleton_iff.mp h1)).2, (XTUPLE_0.th1 (mem_singleton_iff.mp h2)).2, ENUMSET1.th29]
    exact COH_SP.th4 hC2 hy
  have hXinj : ∀ a b, TARSKI.upair a b ∈ C1 → ∀ y0,
      TARSKI.pair a y0 ∈ X → TARSKI.pair b y0 ∈ X → a = b := by
    intro a b _ y0 h1 h2
    exact (XTUPLE_0.th1 (mem_singleton_iff.mp h1)).1.trans (XTUPLE_0.th1 (mem_singleton_iff.mp h2)).1.symm
  obtain ⟨f, hf, hfl, hlt⟩ := th56 hC1 hC2 hXsub hXcoh hXinj
  exact ⟨f, hf, hfl, hlt.symm⟩

/-- `COHSP_1:60` — if `LinTrace f = {[x, y]}`, then `f.a = {y}` when `x ∈ a` and `f.a = {}` otherwise. -/
theorem th60 {C1 C2 x y f a : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hf : FUNCT_2.isFunctionOf f C1 C2) (hfl : isULinear f)
    (hlt : LinTrace f = TARSKI.singleton (TARSKI.pair x y)) (ha : a ∈ C1) :
    (x ∈ a → FUNCT_1.apply f a = TARSKI.singleton y) ∧
    (x ∉ a → FUNCT_1.apply f a = (∅ : TarskiSet.{u})) := by
  rw [th57 hC1 hC2 hf hfl ha, hlt]
  constructor
  · intro hxa
    apply subset_antisymm
    · intro z hz
      obtain ⟨w, hpair, _⟩ := (RELAT_1.def13 _ a z).mp hz
      exact mem_singleton_iff.mpr (XTUPLE_0.th1 (mem_singleton_iff.mp hpair)).2
    · intro z hz
      rw [mem_singleton_iff.mp hz]
      exact (RELAT_1.def13 _ a y).mpr ⟨x, mem_singleton_iff.mpr rfl, hxa⟩
  · intro hnxa
    apply subset_antisymm _ (empty_sub _)
    intro z hz
    obtain ⟨w, hpair, hwa⟩ := (RELAT_1.def13 _ a z).mp hz
    have hwx := (XTUPLE_0.th1 (mem_singleton_iff.mp hpair)).1
    exact False.elim (hnxa (hwx ▸ hwa))

/-- `COHSP_1:61` — every subset `X ⊆ LinTrace f` is the `LinTrace` of some U-linear `g`. -/
theorem th61 {C1 C2 f X : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hf : FUNCT_2.isFunctionOf f C1 C2) (hfl : isULinear f) (hX : X ⊆ LinTrace f) :
    ∃ g, FUNCT_2.isFunctionOf g C1 C2 ∧ isULinear g ∧ LinTrace g = X := by
  have hmono : isSubMonotone f := dUnionDistributive_isSubMonotone hf.1.1 hfl.1.2.1.2
  obtain ⟨g, hg, hgl, hlt⟩ := th56 hC1 hC2 (subset_trans hX (LinTrace_sub hC2.2.2 hf))
    (fun a b hab y1 y2 h1 h2 => th53 hC2 hf hmono hab (hX _ h1) (hX _ h2))
    (fun a b hab y h1 h2 => th54 hC1 hC2 hf hfl.1.2.2 hab (hX _ h1) (hX _ h2))
  exact ⟨g, hg, hgl, hlt.symm⟩

/-- `COHSP_1:62` — binary completeness of U-linear traces. -/
theorem th62 {C1 C2 A : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hA : ∀ x y, x ∈ A → y ∈ A → ∃ f, FUNCT_2.isFunctionOf f C1 C2 ∧ isULinear f ∧ x ∪ y = LinTrace f) :
    ∃ f, FUNCT_2.isFunctionOf f C1 C2 ∧ isULinear f ∧ TARSKI.union A = LinTrace f := by
  have hUsub : TARSKI.union A ⊆ ZFMISC_1.product (TARSKI.union C1) (TARSKI.union C2) := fun p hp => by
    obtain ⟨x, hpx, hxA⟩ := mem_Union_iff.mp hp
    obtain ⟨f, hf, _, hlt⟩ := hA x x hxA hxA
    rw [union_self] at hlt
    exact LinTrace_sub hC2.2.2 hf p (hlt ▸ hpx)
  have hUcoh : ∀ a b, TARSKI.upair a b ∈ C1 → ∀ y1 y2,
      TARSKI.pair a y1 ∈ TARSKI.union A → TARSKI.pair b y2 ∈ TARSKI.union A → TARSKI.upair y1 y2 ∈ C2 := by
    intro a b hab y1 y2 h1 h2
    obtain ⟨x1, h1x, hx1A⟩ := mem_Union_iff.mp h1
    obtain ⟨x2, h2x, hx2A⟩ := mem_Union_iff.mp h2
    obtain ⟨f, hf, hfl, hlt⟩ := hA x1 x2 hx1A hx2A
    have hmono : isSubMonotone f := dUnionDistributive_isSubMonotone hf.1.1 hfl.1.2.1.2
    exact th53 hC2 hf hmono hab
      (hlt ▸ mem_union_iff.mpr (Or.inl h1x)) (hlt ▸ mem_union_iff.mpr (Or.inr h2x))
  have hUinj : ∀ a b, TARSKI.upair a b ∈ C1 → ∀ y,
      TARSKI.pair a y ∈ TARSKI.union A → TARSKI.pair b y ∈ TARSKI.union A → a = b := by
    intro a b hab y h1 h2
    obtain ⟨x1, h1x, hx1A⟩ := mem_Union_iff.mp h1
    obtain ⟨x2, h2x, hx2A⟩ := mem_Union_iff.mp h2
    obtain ⟨f, hf, hfl, hlt⟩ := hA x1 x2 hx1A hx2A
    exact th54 hC1 hC2 hf hfl.1.2.2 hab
      (hlt ▸ mem_union_iff.mpr (Or.inl h1x)) (hlt ▸ mem_union_iff.mpr (Or.inr h2x))
  exact th56 hC1 hC2 hUsub hUcoh hUinj

/-- Registration: `LinCoh(C1, C2)` is a Coherence_Space. -/
theorem LinCoh_isCoherenceSpace {C1 C2 : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2) :
    COH_SP.isCoherenceSpace (LinCoh C1 C2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hyx
    obtain ⟨f, hf, hfl, rfl⟩ := (def20 hC2.2.2 x).mp hx
    obtain ⟨g, hg, hgl, hlt⟩ := th61 hC1 hC2 hf hfl hyx
    exact (def20 hC2.2.2 y).mpr ⟨g, hg, hgl, hlt.symm⟩
  · refine (def1 _).mpr fun A hA => ?_
    obtain ⟨f, hf, hfl, hlt⟩ := th62 hC1 hC2 fun x y hx hy => (def20 hC2.2.2 (x ∪ y)).mp (hA x y hx hy)
    exact (def20 hC2.2.2 _).mpr ⟨f, hf, hfl, hlt⟩
  · obtain ⟨f, hf, hfl, hlt⟩ := th58 hC1 hC2
    exact fun h0 => mem_empty_false (h0 ▸ (def20 hC2.2.2 ∅).mpr ⟨f, hf, hfl, hlt.symm⟩)

/-- `COHSP_1:63` — `union LinCoh(C1, C2) = [:union C1, union C2:]`. -/
theorem th63 {C1 C2 : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2) :
    TARSKI.union (LinCoh C1 C2) = ZFMISC_1.product (TARSKI.union C1) (TARSKI.union C2) := by
  apply subset_antisymm
  · intro p hp
    obtain ⟨x, hpx, hxL⟩ := mem_Union_iff.mp hp
    obtain ⟨f, hf, _, rfl⟩ := (def20 hC2.2.2 x).mp hxL
    exact LinTrace_sub hC2.2.2 hf p hpx
  · intro p hp
    obtain ⟨x, y, hxU, hyU, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    obtain ⟨f, hf, hfl, hlt⟩ := th59 hC1 hC2 hxU hyU
    exact mem_Union_iff.mpr ⟨LinTrace f, hlt.symm ▸ mem_singleton_iff.mpr rfl,
      (def20 hC2.2.2 _).mpr ⟨f, hf, hfl, rfl⟩⟩

/-- `COHSP_1:64` — Web of `LinCoh(C1, C2)`. -/
theorem th64 {C1 C2 x1 x2 y1 y2 : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2) :
    TARSKI.pair (TARSKI.pair x1 y1) (TARSKI.pair x2 y2) ∈ COH_SP.Web (LinCoh C1 C2) ↔
      x1 ∈ TARSKI.union C1 ∧ x2 ∈ TARSKI.union C1 ∧
      ((TARSKI.pair x1 x2 ∉ COH_SP.Web C1 ∧ y1 ∈ TARSKI.union C2 ∧ y2 ∈ TARSKI.union C2) ∨
       (TARSKI.pair y1 y2 ∈ COH_SP.Web C2 ∧ (y1 = y2 → x1 = x2))) := by
  rw [COH_SP.def2]
  constructor
  · rintro ⟨X, hXL, h1, h2⟩
    obtain ⟨f, hf, hfl, rfl⟩ := (def20 hC2.2.2 X).mp hXL
    have hsub := LinTrace_sub hC2.2.2 hf
    have ⟨hx1, hy1⟩ := ZFMISC_1.th87.mp (hsub _ h1)
    have ⟨hx2, hy2⟩ := ZFMISC_1.th87.mp (hsub _ h2)
    refine ⟨hx1, hx2, ?_⟩
    by_cases hW1 : TARSKI.pair x1 x2 ∈ COH_SP.Web C1
    · right
      obtain ⟨Z, hZC1, hx1Z, hx2Z⟩ := (COH_SP.def2 C1 x1 x2).mp hW1
      have hx12C1 : TARSKI.upair x1 x2 ∈ C1 := hC1.1 Z _ hZC1 fun t ht => by
        rcases mem_upair_iff.mp ht with rfl | rfl <;> assumption
      have hmono : isSubMonotone f := dUnionDistributive_isSubMonotone hf.1.1 hfl.1.2.1.2
      have hy12C2 := th53 hC2 hf hmono hx12C1 h1 h2
      refine ⟨(COH_SP.def2 C2 y1 y2).mpr ⟨TARSKI.upair y1 y2, hy12C2, mem_upair_iff.mpr (Or.inl rfl), mem_upair_iff.mpr (Or.inr rfl)⟩, fun hy => ?_⟩
      subst hy
      exact th54 hC1 hC2 hf hfl.1.2.2 hx12C1 h1 h2
    · exact Or.inl ⟨hW1, hy1, hy2⟩
  · rintro ⟨hx1, hx2, h⟩
    let X := TARSKI.upair (TARSKI.pair x1 y1) (TARSKI.pair x2 y2)
    have hy12U : y1 ∈ TARSKI.union C2 ∧ y2 ∈ TARSKI.union C2 := by
      rcases h with ⟨_, h1, h2⟩ | ⟨hW, _⟩
      · exact ⟨h1, h2⟩
      · obtain ⟨Y, hYC2, hy1Y, hy2Y⟩ := (COH_SP.def2 C2 y1 y2).mp hW
        exact ⟨mem_Union_iff.mpr ⟨Y, hy1Y, hYC2⟩, mem_Union_iff.mpr ⟨Y, hy2Y, hYC2⟩⟩
    have hXsub : X ⊆ ZFMISC_1.product (TARSKI.union C1) (TARSKI.union C2) := fun p hp => by
      rcases mem_upair_iff.mp hp with rfl | rfl
      · exact ZFMISC_1.th87.mpr ⟨hx1, hy12U.1⟩
      · exact ZFMISC_1.th87.mpr ⟨hx2, hy12U.2⟩
    have hXcoh : ∀ a b, TARSKI.upair a b ∈ C1 → ∀ z1 z2,
        TARSKI.pair a z1 ∈ X → TARSKI.pair b z2 ∈ X → TARSKI.upair z1 z2 ∈ C2 := by
      intro a b hab z1 z2 h1 h2
      rcases mem_upair_iff.mp h1 with heq1 | heq1 <;> rcases mem_upair_iff.mp h2 with heq2 | heq2
      · have e1 := XTUPLE_0.th1 heq1; have e2 := XTUPLE_0.th1 heq2
        rw [e1.2, e2.2, ENUMSET1.th29]; exact COH_SP.th4 hC2 hy12U.1
      · have e1 := XTUPLE_0.th1 heq1; have e2 := XTUPLE_0.th1 heq2
        rw [e1.1, e2.1] at hab; rw [e1.2, e2.2]
        rcases h with ⟨hnW, _, _⟩ | ⟨hW, _⟩
        · exact False.elim (hnW ((COH_SP.def2 C1 x1 x2).mpr ⟨_, hab, mem_upair_iff.mpr (Or.inl rfl), mem_upair_iff.mpr (Or.inr rfl)⟩))
        · obtain ⟨Y, hYC2, hy1Y, hy2Y⟩ := (COH_SP.def2 C2 y1 y2).mp hW
          exact hC2.1 Y _ hYC2 fun t ht => by rcases mem_upair_iff.mp ht with rfl | rfl <;> assumption
      · have e1 := XTUPLE_0.th1 heq1; have e2 := XTUPLE_0.th1 heq2
        have hcomm : TARSKI.upair x2 x1 = TARSKI.upair x1 x2 :=
          subset_antisymm
            (fun t ht => mem_upair_iff.mpr (mem_upair_iff.mp ht).symm)
            (fun t ht => mem_upair_iff.mpr (mem_upair_iff.mp ht).symm)
        rw [e1.1, e2.1, hcomm] at hab; rw [e1.2, e2.2]
        rcases h with ⟨hnW, _, _⟩ | ⟨hW, _⟩
        · exact False.elim (hnW ((COH_SP.def2 C1 x1 x2).mpr ⟨_, hab, mem_upair_iff.mpr (Or.inl rfl), mem_upair_iff.mpr (Or.inr rfl)⟩))
        · obtain ⟨Y, hYC2, hy1Y, hy2Y⟩ := (COH_SP.def2 C2 y1 y2).mp hW
          exact hC2.1 Y _ hYC2 fun t ht => by rcases mem_upair_iff.mp ht with rfl | rfl <;> assumption
      · have e1 := XTUPLE_0.th1 heq1; have e2 := XTUPLE_0.th1 heq2
        rw [e1.2, e2.2, ENUMSET1.th29]; exact COH_SP.th4 hC2 hy12U.2
    have hXinj : ∀ a b, TARSKI.upair a b ∈ C1 → ∀ z,
        TARSKI.pair a z ∈ X → TARSKI.pair b z ∈ X → a = b := by
      intro a b hab z h1 h2
      rcases mem_upair_iff.mp h1 with heq1 | heq1 <;> rcases mem_upair_iff.mp h2 with heq2 | heq2
      · exact (XTUPLE_0.th1 heq1).1.trans (XTUPLE_0.th1 heq2).1.symm
      · have e1 := XTUPLE_0.th1 heq1; have e2 := XTUPLE_0.th1 heq2
        rw [e1.1, e2.1] at hab
        rcases h with ⟨hnW, _, _⟩ | ⟨_, hinj⟩
        · exact False.elim (hnW ((COH_SP.def2 C1 x1 x2).mpr ⟨_, hab, mem_upair_iff.mpr (Or.inl rfl), mem_upair_iff.mpr (Or.inr rfl)⟩))
        · rw [e1.1, e2.1]; exact hinj (e1.2.symm.trans e2.2)
      · have e1 := XTUPLE_0.th1 heq1; have e2 := XTUPLE_0.th1 heq2
        have hcomm : TARSKI.upair x2 x1 = TARSKI.upair x1 x2 :=
          subset_antisymm
            (fun t ht => mem_upair_iff.mpr (mem_upair_iff.mp ht).symm)
            (fun t ht => mem_upair_iff.mpr (mem_upair_iff.mp ht).symm)
        rw [e1.1, e2.1, hcomm] at hab
        rcases h with ⟨hnW, _, _⟩ | ⟨_, hinj⟩
        · exact False.elim (hnW ((COH_SP.def2 C1 x1 x2).mpr ⟨_, hab, mem_upair_iff.mpr (Or.inl rfl), mem_upair_iff.mpr (Or.inr rfl)⟩))
        · rw [e1.1, e2.1]; exact (hinj (e2.2.symm.trans e1.2)).symm
      · exact (XTUPLE_0.th1 heq1).1.trans (XTUPLE_0.th1 heq2).1.symm
    obtain ⟨f, hf, hfl, hlt⟩ := th56 hC1 hC2 hXsub hXcoh hXinj
    exact ⟨X, (def20 hC2.2.2 X).mpr ⟨f, hf, hfl, hlt⟩, mem_upair_iff.mpr (Or.inl rfl), mem_upair_iff.mpr (Or.inr rfl)⟩


-- ============================================================================
-- Section 6: Negation of Coherence Spaces (Def21, Th65–Th72, Lm7)
-- ============================================================================

/-- `COHSP_1:def 21` — `'not' C = {a ⊆ union C : ∀ b ∈ C, ∃ x, a ∩ b ⊆ {x}}`. -/
noncomputable def negCoh (C : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool (TARSKI.union C))
    (fun a => ∀ b, b ∈ C → ∃ x, a ∩ b ⊆ TARSKI.singleton x)

/-- `COHSP_1:65` — `x ∈ 'not' C ↔ x ⊆ union C ∧ ∀ a ∈ C, ∃ z, x ∩ a ⊆ {z}`. -/
theorem th65 (C x : TarskiSet.{u}) :
    x ∈ negCoh C ↔ x ⊆ TARSKI.union C ∧ ∀ a, a ∈ C → ∃ z, x ∩ a ⊆ TARSKI.singleton z := by
  rw [negCoh, AXIOMS.sep_iff, ZFMISC_1.def1]

/-- Registration: `'not' C` is a Coherence_Space. -/
theorem negCoh_isCoherenceSpace {C : TarskiSet.{u}} (_hC : COH_SP.isCoherenceSpace C) :
    COH_SP.isCoherenceSpace (negCoh C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hyx
    have ⟨hxU, hxcap⟩ := (th65 C x).mp hx
    refine (th65 C y).mpr ⟨subset_trans hyx hxU, fun a haC => ?_⟩
    obtain ⟨z, hz⟩ := hxcap a haC
    exact ⟨z, fun t ht => hz t (mem_inter_iff.mpr ⟨hyx t (mem_inter_iff.mp ht).1, (mem_inter_iff.mp ht).2⟩)⟩
  · refine (def1 _).mpr fun A hA => ?_
    refine (th65 C _).mpr ⟨?_, ?_⟩
    · intro t ht
      obtain ⟨a, hta, haA⟩ := mem_Union_iff.mp ht
      have haN : a ∈ negCoh C := by have h := hA a a haA haA; rwa [union_self] at h
      exact ((th65 C a).mp haN).1 t hta
    · intro b hbC
      by_cases hne : TARSKI.union A ∩ b = ∅
      · exact ⟨∅, fun t ht => False.elim (mem_empty_false (hne ▸ ht))⟩
      · obtain ⟨x, hx⟩ := XBOOLE_0.th7 hne
        have ⟨hxU, hxb⟩ := mem_inter_iff.mp hx
        obtain ⟨a1, hxa1, ha1A⟩ := mem_Union_iff.mp hxU
        refine ⟨x, fun y hy => ?_⟩
        have ⟨hyU, hyb⟩ := mem_inter_iff.mp hy
        obtain ⟨a2, hya2, ha2A⟩ := mem_Union_iff.mp hyU
        have h12 : a1 ∪ a2 ∈ negCoh C := hA a1 a2 ha1A ha2A
        obtain ⟨z, hz⟩ := ((th65 C _).mp h12).2 b hbC
        have hxz : x = z := mem_singleton_iff.mp (hz x (mem_inter_iff.mpr ⟨mem_union_iff.mpr (Or.inl hxa1), hxb⟩))
        have hyz : y = z := mem_singleton_iff.mp (hz y (mem_inter_iff.mpr ⟨mem_union_iff.mpr (Or.inr hya2), hyb⟩))
        exact mem_singleton_iff.mpr (hyz.trans hxz.symm)
  · have h0 : (∅ : TarskiSet.{u}) ∈ negCoh C :=
      (th65 C ∅).mpr ⟨empty_sub _, fun _ _ => ⟨∅, fun _ h => False.elim (mem_empty_false (mem_inter_iff.mp h).1)⟩⟩
    exact fun h => mem_empty_false (h ▸ h0)

/-- `COHSP_1:66` — `union ('not' C) = union C`. -/
theorem th66 {C : TarskiSet.{u}} (_hC : COH_SP.isCoherenceSpace C) :
    TARSKI.union (negCoh C) = TARSKI.union C := by
  apply subset_antisymm
  · intro x hx
    obtain ⟨a, hxa, haN⟩ := mem_Union_iff.mp hx
    exact ((th65 C a).mp haN).1 x hxa
  · intro x hx
    have hsing : TARSKI.singleton x ∈ negCoh C := (th65 C _).mpr
      ⟨fun t ht => by rw [mem_singleton_iff.mp ht]; exact hx,
       fun _ _ => ⟨x, fun t ht => (mem_inter_iff.mp ht).1⟩⟩
    exact mem_Union_iff.mpr ⟨TARSKI.singleton x, mem_singleton_iff.mpr rfl, hsing⟩

/-- `COHSP_1:67` — if `x ≠ y` and `{x, y} ∈ C`, then `{x, y} ∉ 'not' C`. -/
theorem th67 {C x y : TarskiSet.{u}} (hne : x ≠ y) (hxy : TARSKI.upair x y ∈ C) :
    TARSKI.upair x y ∉ negCoh C := by
  intro hN
  obtain ⟨z, hz⟩ := ((th65 C _).mp hN).2 (TARSKI.upair x y) hxy
  have hxz : x = z := mem_singleton_iff.mp (hz x (mem_inter_iff.mpr ⟨mem_upair_iff.mpr (Or.inl rfl), mem_upair_iff.mpr (Or.inl rfl)⟩))
  have hyz : y = z := mem_singleton_iff.mp (hz y (mem_inter_iff.mpr ⟨mem_upair_iff.mpr (Or.inr rfl), mem_upair_iff.mpr (Or.inr rfl)⟩))
  exact hne (hxz.trans hyz.symm)

/-- `COHSP_1:68` — if `{x, y} ⊆ union C` and `{x, y} ∉ C`, then `{x, y} ∈ 'not' C`. -/
theorem th68 {C x y : TarskiSet.{u}} (hC : COH_SP.isCoherenceSpace C)
    (hsub : TARSKI.upair x y ⊆ TARSKI.union C) (hnot : TARSKI.upair x y ∉ C) :
    TARSKI.upair x y ∈ negCoh C := by
  refine (th65 C _).mpr ⟨hsub, fun a haC => ?_⟩
  by_cases hxa : x ∈ a
  · refine ⟨x, fun t ht => ?_⟩
    have ⟨htxy, hta⟩ := mem_inter_iff.mp ht
    rcases mem_upair_iff.mp htxy with htx | hty
    · exact mem_singleton_iff.mpr htx
    · exfalso
      have hya : y ∈ a := hty ▸ hta
      exact hnot (hC.1 a (TARSKI.upair x y) haC fun w hw => by
        rcases mem_upair_iff.mp hw with rfl | rfl <;> assumption)
  · refine ⟨y, fun t ht => ?_⟩
    have ⟨htxy, hta⟩ := mem_inter_iff.mp ht
    rcases mem_upair_iff.mp htxy with rfl | rfl
    · exact False.elim (hxa hta)
    · exact mem_singleton_iff.mpr rfl

/-- `COHSP_1:69` — `[x, y] ∈ Web ('not' C) ↔ x ∈ union C ∧ y ∈ union C ∧ (x = y ∨ [x, y] ∉ Web C)`. -/
theorem th69 {C x y : TarskiSet.{u}} (hC : COH_SP.isCoherenceSpace C) :
    TARSKI.pair x y ∈ COH_SP.Web (negCoh C) ↔
      x ∈ TARSKI.union C ∧ y ∈ TARSKI.union C ∧ (x = y ∨ TARSKI.pair x y ∉ COH_SP.Web C) := by
  rw [COH_SP.def2]
  constructor
  · rintro ⟨a, haN, hxa, hya⟩
    have hU := ((th65 C a).mp haN).1
    refine ⟨hU x hxa, hU y hya, ?_⟩
    by_cases hxy : x = y
    · exact Or.inl hxy
    · right
      intro hW
      obtain ⟨b, hbC, hxb, hyb⟩ := (COH_SP.def2 C x y).mp hW
      obtain ⟨z, hz⟩ := ((th65 C a).mp haN).2 b hbC
      have hxz : x = z := mem_singleton_iff.mp (hz x (mem_inter_iff.mpr ⟨hxa, hxb⟩))
      have hyz : y = z := mem_singleton_iff.mp (hz y (mem_inter_iff.mpr ⟨hya, hyb⟩))
      exact hxy (hxz.trans hyz.symm)
  · rintro ⟨hxU, hyU, h⟩
    rcases h with rfl | hnW
    · have hsing : TARSKI.singleton x ∈ negCoh C := (th65 C _).mpr
        ⟨fun t ht => by rw [mem_singleton_iff.mp ht]; exact hxU,
         fun _ _ => ⟨x, fun _ ht => (mem_inter_iff.mp ht).1⟩⟩
      exact ⟨TARSKI.singleton x, hsing, mem_singleton_iff.mpr rfl, mem_singleton_iff.mpr rfl⟩
    · have hnotC : TARSKI.upair x y ∉ C := fun hmem =>
        hnW ((COH_SP.def2 C x y).mpr ⟨_, hmem, mem_upair_iff.mpr (Or.inl rfl), mem_upair_iff.mpr (Or.inr rfl)⟩)
      have hsub : TARSKI.upair x y ⊆ TARSKI.union C := fun t ht => by
        rcases mem_upair_iff.mp ht with rfl | rfl <;> assumption
      exact ⟨TARSKI.upair x y, th68 hC hsub hnotC, mem_upair_iff.mpr (Or.inl rfl), mem_upair_iff.mpr (Or.inr rfl)⟩

/-- `COHSP_1:Lm7` — `'not' ('not' C) ⊆ C`. -/
theorem lm7 {C : TarskiSet.{u}} (hC : COH_SP.isCoherenceSpace C) : negCoh (negCoh C) ⊆ C := by
  intro a haNN
  have ⟨haU, hacap⟩ := (th65 (negCoh C) a).mp haNN
  rw [th66 hC] at haU
  refine (COH_SP.th6 hC).mpr fun x y hxa hya => ?_
  by_cases hxy : x = y
  · rw [hxy, ENUMSET1.th29]; exact COH_SP.th4 hC (haU y hya)
  · apply Classical.byContradiction; intro hnotC
    have hsub : TARSKI.upair x y ⊆ TARSKI.union C := fun t ht => by
      rcases mem_upair_iff.mp ht with rfl | rfl
      · exact haU _ hxa
      · exact haU _ hya
    have hN : TARSKI.upair x y ∈ negCoh C := th68 hC hsub hnotC
    obtain ⟨z, hz⟩ := hacap (TARSKI.upair x y) hN
    have hxz : x = z := mem_singleton_iff.mp (hz x (mem_inter_iff.mpr ⟨hxa, mem_upair_iff.mpr (Or.inl rfl)⟩))
    have hyz : y = z := mem_singleton_iff.mp (hz y (mem_inter_iff.mpr ⟨hya, mem_upair_iff.mpr (Or.inr rfl)⟩))
    exact hxy (hxz.trans hyz.symm)

/-- `COHSP_1:70` — `'not' ('not' C) = C`. -/
theorem th70 {C : TarskiSet.{u}} (hC : COH_SP.isCoherenceSpace C) : negCoh (negCoh C) = C := by
  apply subset_antisymm (lm7 hC)
  intro a haC
  refine (th65 (negCoh C) a).mpr ⟨?_, ?_⟩
  · rw [th66 hC]; exact fun x hxa => mem_Union_iff.mpr ⟨a, hxa, haC⟩
  · intro b hbN
    obtain ⟨z, hz⟩ := ((th65 C b).mp hbN).2 a haC
    exact ⟨z, fun t ht => hz t (mem_inter_iff.mpr (mem_inter_iff.mp ht).symm)⟩

/-- `COHSP_1:71` — `'not' {{}} = {{}}`. -/
theorem th71 : negCoh (TARSKI.singleton (∅ : TarskiSet.{u})) = TARSKI.singleton (∅ : TarskiSet.{u}) := by
  apply subset_antisymm
  · intro a ha
    have hsub := ((th65 _ a).mp ha).1
    rw [ZFMISC_1.th25] at hsub
    exact mem_singleton_iff.mpr (subset_antisymm hsub (empty_sub a))
  · intro a ha
    rw [mem_singleton_iff.mp ha]
    exact (th65 _ ∅).mpr ⟨empty_sub _, fun _ _ => ⟨∅, fun _ h => False.elim (mem_empty_false (mem_inter_iff.mp h).1)⟩⟩

/-- `COHSP_1:72` — `'not' (FlatCoh X) = bool X` and `'not' (bool X) = FlatCoh X`. -/
theorem th72 (X : TarskiSet.{u}) :
    negCoh (FlatCoh X) = ZFMISC_1.bool X ∧ negCoh (ZFMISC_1.bool X) = FlatCoh X := by
  have h1 : negCoh (FlatCoh X) = ZFMISC_1.bool X := by
    apply subset_antisymm
    · intro a ha
      have hsub := ((th65 _ a).mp ha).1
      rw [th2 X] at hsub
      exact (ZFMISC_1.def1 X a).mpr hsub
    · intro a ha
      have haX : a ⊆ X := (ZFMISC_1.def1 X a).mp ha
      refine (th65 _ a).mpr ⟨by rw [th2 X]; exact haX, fun b hbF => ?_⟩
      rcases (th1 X b).mp hbF with rfl | ⟨y, rfl, _⟩
      · exact ⟨∅, fun _ h => False.elim (mem_empty_false (mem_inter_iff.mp h).2)⟩
      · exact ⟨y, fun _ h => (mem_inter_iff.mp h).2⟩
  refine ⟨h1, ?_⟩
  rw [← h1]
  exact th70 (FlatCoh_isCoherenceSpace X)

-- ============================================================================
-- Section 7: Product and Coproduct on Coherence Spaces (Def22–Def24, Th73–Th95)
-- ============================================================================

/-- `COHSP_1:def 22` — `x U+ y = Union disjoin <*x, y*>`. -/
noncomputable def disjUnion (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  CARD_3.Union (CARD_3.disjoin (FINSEQ_1.pairSeq x y))

private theorem one_ne_two : (FUNCT_3.one : TarskiSet.{u}) ≠ CARD_1.num2 := fun h => by
  have h1eq : (FUNCT_3.one : TarskiSet.{u}) = CARD_1.num1 := by
    rw [ORDINAL3.th15]
    unfold CARD_1.num1 CARD_1.num0 ORDINAL1.succ
    apply subset_antisymm
    · intro z hz; exact mem_union_iff.mpr (Or.inr hz)
    · intro z hz
      rcases mem_union_iff.mp hz with h0 | hs
      · exact False.elim (mem_empty_false h0)
      · exact hs
  have h1in2 : (FUNCT_3.one : TarskiSet.{u}) ∈ CARD_1.num2 := by
    rw [h1eq]; exact ORDINAL1.th6 CARD_1.num1
  rw [← h] at h1in2
  exact ORDINAL1.th5 h1in2 (subset_refl _)

/-- `COHSP_1:73` — `x U+ y = [:x, {1}:] ∪ [:y, {2}:]`. -/
theorem th73 (x y : TarskiSet.{u}) :
    disjUnion x y = ZFMISC_1.product x (TARSKI.singleton FUNCT_3.one) ∪
                    ZFMISC_1.product y (TARSKI.singleton CARD_1.num2) := by
  let p := FINSEQ_1.pairSeq x y
  have hpfs : FINSEQ_1.isFinSequence p := FINSEQ_1.pairSeq_isFinSequence x y
  have ⟨hlen, hp1, hp2⟩ := (FINSEQ_1.th44 hpfs).mp rfl
  have hdomp : RELAT_1.dom p = TARSKI.upair FUNCT_3.one CARD_1.num2 := by
    rw [← FINSEQ_1.def3 hpfs, hlen, FINSEQ_1.th2.2]
  have ⟨hdomd, happd⟩ := CARD_3.def3 p
  have hdfun : FUNCT_1.isFunction (CARD_3.disjoin p) := CARD_3.disjoin_isFunction p
  rw [disjUnion, CARD_3.def4]
  apply subset_antisymm
  · intro z hz
    obtain ⟨Y, hzY, hYrng⟩ := mem_Union_iff.mp hz
    obtain ⟨i, hidom, rfl⟩ := (FUNCT_1.def3 hdfun.2).mp hYrng
    have hip : i ∈ RELAT_1.dom p := hdomd ▸ hidom
    rw [happd i hip] at hzY
    rw [hdomp] at hip
    rcases mem_upair_iff.mp hip with rfl | rfl
    · rw [hp1] at hzY; exact mem_union_iff.mpr (Or.inl hzY)
    · rw [hp2] at hzY; exact mem_union_iff.mpr (Or.inr hzY)
  · intro z hz
    rcases mem_union_iff.mp hz with hz1 | hz2
    · have h1p : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom p := hdomp.symm ▸ mem_upair_iff.mpr (Or.inl rfl)
      have h1d : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (CARD_3.disjoin p) := hdomd.symm ▸ h1p
      refine mem_Union_iff.mpr ⟨FUNCT_1.apply (CARD_3.disjoin p) FUNCT_3.one, ?_,
        (FUNCT_1.def3 hdfun.2).mpr ⟨FUNCT_3.one, h1d, rfl⟩⟩
      rw [happd FUNCT_3.one h1p, hp1]; exact hz1
    · have h2p : (CARD_1.num2 : TarskiSet.{u}) ∈ RELAT_1.dom p := hdomp.symm ▸ mem_upair_iff.mpr (Or.inr rfl)
      have h2d : (CARD_1.num2 : TarskiSet.{u}) ∈ RELAT_1.dom (CARD_3.disjoin p) := hdomd.symm ▸ h2p
      refine mem_Union_iff.mpr ⟨FUNCT_1.apply (CARD_3.disjoin p) CARD_1.num2, ?_,
        (FUNCT_1.def3 hdfun.2).mpr ⟨CARD_1.num2, h2d, rfl⟩⟩
      rw [happd CARD_1.num2 h2p, hp2]; exact hz2

/-- `COHSP_1:74` — `x U+ {} = [:x, {1}:]` and `{} U+ x = [:x, {2}:]`. -/
theorem th74 (x : TarskiSet.{u}) :
    disjUnion x ∅ = ZFMISC_1.product x (TARSKI.singleton FUNCT_3.one) ∧
    disjUnion ∅ x = ZFMISC_1.product x (TARSKI.singleton CARD_1.num2) := by
  constructor
  · rw [th73]
    apply subset_antisymm
    · intro z hz
      rcases mem_union_iff.mp hz with h1 | h2
      · exact h1
      · obtain ⟨a, _, ha, _, _⟩ := (ZFMISC_1.def2 _ _ z).mp h2
        exact False.elim (mem_empty_false ha)
    · intro z hz; exact mem_union_iff.mpr (Or.inl hz)
  · rw [th73]
    apply subset_antisymm
    · intro z hz
      rcases mem_union_iff.mp hz with h1 | h2
      · obtain ⟨a, _, ha, _, _⟩ := (ZFMISC_1.def2 _ _ z).mp h1
        exact False.elim (mem_empty_false ha)
      · exact h2
    · intro z hz; exact mem_union_iff.mpr (Or.inr hz)

/-- `COHSP_1:75` — `z ∈ x U+ y → z = [z`1, z`2] ∧ ((z`2 = 1 ∧ z`1 ∈ x) ∨ (z`2 = 2 ∧ z`1 ∈ y))`. -/
theorem th75 {x y z : TarskiSet.{u}} (hz : z ∈ disjUnion x y) :
    z = TARSKI.pair (XTUPLE_0.fst z) (XTUPLE_0.snd z) ∧
    ((XTUPLE_0.snd z = FUNCT_3.one ∧ XTUPLE_0.fst z ∈ x) ∨
     (XTUPLE_0.snd z = CARD_1.num2 ∧ XTUPLE_0.fst z ∈ y)) := by
  rw [th73] at hz
  rcases mem_union_iff.mp hz with h1 | h2
  · obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ z).mp h1
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact ⟨rfl, Or.inl ⟨mem_singleton_iff.mp hb, ha⟩⟩
  · obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ z).mp h2
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact ⟨rfl, Or.inr ⟨mem_singleton_iff.mp hb, ha⟩⟩

/-- `COHSP_1:76` — `[z, 1] ∈ x U+ y ↔ z ∈ x`. -/
theorem th76 (x y z : TarskiSet.{u}) :
    TARSKI.pair z FUNCT_3.one ∈ disjUnion x y ↔ z ∈ x := by
  rw [th73, mem_union_iff, ZFMISC_1.th87, ZFMISC_1.th87, mem_singleton_iff, mem_singleton_iff]
  constructor
  · rintro (⟨hzx, _⟩ | ⟨_, h12⟩)
    · exact hzx
    · exact False.elim (one_ne_two h12)
  · intro hzx; exact Or.inl ⟨hzx, rfl⟩

/-- `COHSP_1:77` — `[z, 2] ∈ x U+ y ↔ z ∈ y`. -/
theorem th77 (x y z : TarskiSet.{u}) :
    TARSKI.pair z CARD_1.num2 ∈ disjUnion x y ↔ z ∈ y := by
  rw [th73, mem_union_iff, ZFMISC_1.th87, ZFMISC_1.th87, mem_singleton_iff, mem_singleton_iff]
  constructor
  · rintro (⟨_, h21⟩ | ⟨hzy, _⟩)
    · exact False.elim (one_ne_two h21.symm)
    · exact hzy
  · intro hzy; exact Or.inr ⟨hzy, rfl⟩

/-- `COHSP_1:78` — `x1 U+ y1 ⊆ x2 U+ y2 ↔ x1 ⊆ x2 ∧ y1 ⊆ y2`. -/
theorem th78 (x1 y1 x2 y2 : TarskiSet.{u}) :
    disjUnion x1 y1 ⊆ disjUnion x2 y2 ↔ x1 ⊆ x2 ∧ y1 ⊆ y2 := by
  constructor
  · intro h
    exact ⟨fun a ha => (th76 x2 y2 a).mp (h _ ((th76 x1 y1 a).mpr ha)),
           fun b hb => (th77 x2 y2 b).mp (h _ ((th77 x1 y1 b).mpr hb))⟩
  · rintro ⟨hx, hy⟩ z hz
    obtain ⟨heq, (⟨h2, h1⟩ | ⟨h2, h1⟩)⟩ := th75 hz
    · rw [heq, h2]; exact (th76 x2 y2 _).mpr (hx _ h1)
    · rw [heq, h2]; exact (th77 x2 y2 _).mpr (hy _ h1)

/-- `COHSP_1:79` — if `z ⊆ x U+ y`, then `∃ x1 ⊆ x, y1 ⊆ y, z = x1 U+ y1`. -/
theorem th79 {x y z : TarskiSet.{u}} (hz : z ⊆ disjUnion x y) :
    ∃ x1 y1, z = disjUnion x1 y1 ∧ x1 ⊆ x ∧ y1 ⊆ y := by
  let x1 := AXIOMS.sep x (fun a => TARSKI.pair a FUNCT_3.one ∈ z)
  let y1 := AXIOMS.sep y (fun b => TARSKI.pair b CARD_1.num2 ∈ z)
  refine ⟨x1, y1, ?_, fun a ha => ((AXIOMS.sep_iff _ _ a).mp ha).1, fun b hb => ((AXIOMS.sep_iff _ _ b).mp hb).1⟩
  apply subset_antisymm
  · intro p hp
    obtain ⟨heq, (⟨h2, h1⟩ | ⟨h2, h1⟩)⟩ := th75 (hz p hp)
    · rw [heq, h2]
      exact (th76 x1 y1 _).mpr ((AXIOMS.sep_iff _ _ _).mpr ⟨h1, by rw [← h2, ← heq]; exact hp⟩)
    · rw [heq, h2]
      exact (th77 x1 y1 _).mpr ((AXIOMS.sep_iff _ _ _).mpr ⟨h1, by rw [← h2, ← heq]; exact hp⟩)
  · intro p hp
    obtain ⟨heq, (⟨h2, h1⟩ | ⟨h2, h1⟩)⟩ := th75 hp
    · rw [heq, h2]; exact ((AXIOMS.sep_iff _ _ _).mp h1).2
    · rw [heq, h2]; exact ((AXIOMS.sep_iff _ _ _).mp h1).2

/-- `COHSP_1:80` — `x1 U+ y1 = x2 U+ y2 ↔ x1 = x2 ∧ y1 = y2`. -/
theorem th80 (x1 y1 x2 y2 : TarskiSet.{u}) :
    disjUnion x1 y1 = disjUnion x2 y2 ↔ x1 = x2 ∧ y1 = y2 := by
  constructor
  · intro h
    have h12 := (th78 x1 y1 x2 y2).mp (h ▸ subset_refl _)
    have h21 := (th78 x2 y2 x1 y1).mp (h.symm ▸ subset_refl _)
    exact ⟨subset_antisymm h12.1 h21.1, subset_antisymm h12.2 h21.2⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- `COHSP_1:81` — `(x1 U+ y1) ∪ (x2 U+ y2) = (x1 ∪ x2) U+ (y1 ∪ y2)`. -/
theorem th81 (x1 y1 x2 y2 : TarskiSet.{u}) :
    disjUnion x1 y1 ∪ disjUnion x2 y2 = disjUnion (x1 ∪ x2) (y1 ∪ y2) := by
  apply subset_antisymm
  · intro p hp
    rcases mem_union_iff.mp hp with h1 | h2
    · exact (th78 x1 y1 _ _).mpr ⟨fun _ h => mem_union_iff.mpr (Or.inl h), fun _ h => mem_union_iff.mpr (Or.inl h)⟩ p h1
    · exact (th78 x2 y2 _ _).mpr ⟨fun _ h => mem_union_iff.mpr (Or.inr h), fun _ h => mem_union_iff.mpr (Or.inr h)⟩ p h2
  · intro p hp
    obtain ⟨heq, (⟨h2, h1⟩ | ⟨h2, h1⟩)⟩ := th75 hp
    · rw [heq, h2]
      rcases mem_union_iff.mp h1 with h | h
      · exact mem_union_iff.mpr (Or.inl ((th76 x1 y1 _).mpr h))
      · exact mem_union_iff.mpr (Or.inr ((th76 x2 y2 _).mpr h))
    · rw [heq, h2]
      rcases mem_union_iff.mp h1 with h | h
      · exact mem_union_iff.mpr (Or.inl ((th77 x1 y1 _).mpr h))
      · exact mem_union_iff.mpr (Or.inr ((th77 x2 y2 _).mpr h))

/-- `COHSP_1:82` — `(x1 U+ y1) ∩ (x2 U+ y2) = (x1 ∩ x2) U+ (y1 ∩ y2)`. -/
theorem th82 (x1 y1 x2 y2 : TarskiSet.{u}) :
    disjUnion x1 y1 ∩ disjUnion x2 y2 = disjUnion (x1 ∩ x2) (y1 ∩ y2) := by
  apply subset_antisymm
  · intro p hp
    have ⟨hp1, hp2⟩ := mem_inter_iff.mp hp
    obtain ⟨heq, (⟨h2, h1⟩ | ⟨h2, h1⟩)⟩ := th75 hp1
    · rw [heq, h2] at hp2 ⊢
      exact (th76 _ _ _).mpr (mem_inter_iff.mpr ⟨h1, (th76 x2 y2 _).mp hp2⟩)
    · rw [heq, h2] at hp2 ⊢
      exact (th77 _ _ _).mpr (mem_inter_iff.mpr ⟨h1, (th77 x2 y2 _).mp hp2⟩)
  · intro p hp
    exact mem_inter_iff.mpr
      ⟨(th78 _ _ x1 y1).mpr ⟨fun _ h => (mem_inter_iff.mp h).1, fun _ h => (mem_inter_iff.mp h).1⟩ p hp,
       (th78 _ _ x2 y2).mpr ⟨fun _ h => (mem_inter_iff.mp h).2, fun _ h => (mem_inter_iff.mp h).2⟩ p hp⟩

/-- `COHSP_1:def 23` — `C1 "/\" C2 = {a U+ b : a ∈ C1, b ∈ C2}`. -/
noncomputable def cohMeet (C1 C2 : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool (disjUnion (TARSKI.union C1) (TARSKI.union C2)))
    (fun x => ∃ a b, a ∈ C1 ∧ b ∈ C2 ∧ x = disjUnion a b)

/-- `COHSP_1:def 24` — `C1 "\/" C2 = {a U+ {} : a ∈ C1} ∪ {{} U+ b : b ∈ C2}`. -/
noncomputable def cohJoin (C1 C2 : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool (disjUnion (TARSKI.union C1) (TARSKI.union C2)))
    (fun x => (∃ a, a ∈ C1 ∧ x = disjUnion a ∅) ∨ (∃ b, b ∈ C2 ∧ x = disjUnion ∅ b))

/-- `COHSP_1:83` — `x ∈ C1 "/\" C2 ↔ ∃ a ∈ C1, b ∈ C2, x = a U+ b`. -/
theorem th83 (C1 C2 x : TarskiSet.{u}) :
    x ∈ cohMeet C1 C2 ↔ ∃ a b, a ∈ C1 ∧ b ∈ C2 ∧ x = disjUnion a b := by
  constructor
  · intro hx; exact ((AXIOMS.sep_iff _ _ x).mp hx).2
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr ?_, a, b, ha, hb, rfl⟩
    exact (th78 a b _ _).mpr
      ⟨fun t ht => mem_Union_iff.mpr ⟨a, ht, ha⟩, fun t ht => mem_Union_iff.mpr ⟨b, ht, hb⟩⟩

/-- `COHSP_1:84` — `x U+ y ∈ C1 "/\" C2 ↔ x ∈ C1 ∧ y ∈ C2`. -/
theorem th84 (C1 C2 x y : TarskiSet.{u}) :
    disjUnion x y ∈ cohMeet C1 C2 ↔ x ∈ C1 ∧ y ∈ C2 := by
  rw [th83]
  constructor
  · rintro ⟨a, b, ha, hb, heq⟩
    have ⟨h1, h2⟩ := (th80 x y a b).mp heq
    exact ⟨h1 ▸ ha, h2 ▸ hb⟩
  · rintro ⟨hx, hy⟩; exact ⟨x, y, hx, hy, rfl⟩

/-- `COHSP_1:85` — `union (C1 "/\" C2) = (union C1) U+ (union C2)`. -/
theorem th85 {C1 C2 : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2) :
    TARSKI.union (cohMeet C1 C2) = disjUnion (TARSKI.union C1) (TARSKI.union C2) := by
  apply subset_antisymm
  · intro z hz
    obtain ⟨X, hzX, hXM⟩ := mem_Union_iff.mp hz
    exact ((ZFMISC_1.def1 _ _).mp ((AXIOMS.sep_iff _ _ X).mp hXM).1) z hzX
  · intro z hz
    obtain ⟨heq, (⟨h2, h1⟩ | ⟨h2, h1⟩)⟩ := th75 hz
    · obtain ⟨a, ha1, haC1⟩ := mem_Union_iff.mp h1
      refine mem_Union_iff.mpr ⟨disjUnion a ∅, ?_, (th84 C1 C2 a ∅).mpr ⟨haC1, COH_SP.th1 hC2⟩⟩
      rw [heq, h2]; exact (th76 a ∅ _).mpr ha1
    · obtain ⟨b, hb1, hbC2⟩ := mem_Union_iff.mp h1
      refine mem_Union_iff.mpr ⟨disjUnion ∅ b, ?_, (th84 C1 C2 ∅ b).mpr ⟨COH_SP.th1 hC1, hbC2⟩⟩
      rw [heq, h2]; exact (th77 ∅ b _).mpr hb1

/-- `COHSP_1:86` — `x U+ y ∈ C1 "\/" C2 ↔ (x ∈ C1 ∧ y = {}) ∨ (x = {} ∧ y ∈ C2)`. -/
theorem th86 (C1 C2 x y : TarskiSet.{u}) :
    disjUnion x y ∈ cohJoin C1 C2 ↔ (x ∈ C1 ∧ y = ∅) ∨ (x = ∅ ∧ y ∈ C2) := by
  constructor
  · intro h
    rcases ((AXIOMS.sep_iff _ _ _).mp h).2 with ⟨a, ha, heq⟩ | ⟨b, hb, heq⟩
    · have ⟨h1, h2⟩ := (th80 x y a ∅).mp heq; exact Or.inl ⟨h1 ▸ ha, h2⟩
    · have ⟨h1, h2⟩ := (th80 x y ∅ b).mp heq; exact Or.inr ⟨h1, h2 ▸ hb⟩
  · rintro (⟨hx, rfl⟩ | ⟨rfl, hy⟩)
    · refine (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr ?_, Or.inl ⟨x, hx, rfl⟩⟩
      exact (th78 x ∅ _ _).mpr ⟨fun t ht => mem_Union_iff.mpr ⟨x, ht, hx⟩, empty_sub _⟩
    · refine (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr ?_, Or.inr ⟨y, hy, rfl⟩⟩
      exact (th78 ∅ y _ _).mpr ⟨empty_sub _, fun t ht => mem_Union_iff.mpr ⟨y, ht, hy⟩⟩

/-- `COHSP_1:87` — `x ∈ C1 "\/" C2 → ∃ a ∈ C1, b ∈ C2, x = a U+ b ∧ (a = {} ∨ b = {})`. -/
theorem th87 {C1 C2 x : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (hx : x ∈ cohJoin C1 C2) :
    ∃ a b, a ∈ C1 ∧ b ∈ C2 ∧ x = disjUnion a b ∧ (a = ∅ ∨ b = ∅) := by
  rcases ((AXIOMS.sep_iff _ _ x).mp hx).2 with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · exact ⟨a, ∅, ha, COH_SP.th1 hC2, rfl, Or.inr rfl⟩
  · exact ⟨∅, b, COH_SP.th1 hC1, hb, rfl, Or.inl rfl⟩

/-- `COHSP_1:88` — `union (C1 "\/" C2) = (union C1) U+ (union C2)`. -/
theorem th88 {C1 C2 : TarskiSet.{u}}
    (_hC1 : COH_SP.isCoherenceSpace C1) (_hC2 : COH_SP.isCoherenceSpace C2) :
    TARSKI.union (cohJoin C1 C2) = disjUnion (TARSKI.union C1) (TARSKI.union C2) := by
  apply subset_antisymm
  · intro z hz
    obtain ⟨X, hzX, hXJ⟩ := mem_Union_iff.mp hz
    exact ((ZFMISC_1.def1 _ _).mp ((AXIOMS.sep_iff _ _ X).mp hXJ).1) z hzX
  · intro z hz
    obtain ⟨heq, (⟨h2, h1⟩ | ⟨h2, h1⟩)⟩ := th75 hz
    · obtain ⟨a, ha1, haC1⟩ := mem_Union_iff.mp h1
      refine mem_Union_iff.mpr ⟨disjUnion a ∅, ?_, (th86 C1 C2 a ∅).mpr (Or.inl ⟨haC1, rfl⟩)⟩
      rw [heq, h2]; exact (th76 a ∅ _).mpr ha1
    · obtain ⟨b, hb1, hbC2⟩ := mem_Union_iff.mp h1
      refine mem_Union_iff.mpr ⟨disjUnion ∅ b, ?_, (th86 C1 C2 ∅ b).mpr (Or.inr ⟨rfl, hbC2⟩)⟩
      rw [heq, h2]; exact (th77 ∅ b _).mpr hb1

/-- Registration: `C1 "/\" C2` is a Coherence_Space. -/
theorem cohMeet_isCoherenceSpace {C1 C2 : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2) :
    COH_SP.isCoherenceSpace (cohMeet C1 C2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hyx
    obtain ⟨a, b, haC1, hbC2, rfl⟩ := (th83 C1 C2 x).mp hx
    obtain ⟨a1, b1, rfl, ha1, hb1⟩ := th79 hyx
    exact (th84 C1 C2 a1 b1).mpr ⟨hC1.1 a a1 haC1 ha1, hC2.1 b b1 hbC2 hb1⟩
  · refine (def1 _).mpr fun A hA => ?_
    let A1 := AXIOMS.sep C1 (fun a => ∃ b, b ∈ C2 ∧ disjUnion a b ∈ A)
    let A2 := AXIOMS.sep C2 (fun b => ∃ a, a ∈ C1 ∧ disjUnion a b ∈ A)
    have hUeq : TARSKI.union A = disjUnion (TARSKI.union A1) (TARSKI.union A2) := by
      apply subset_antisymm
      · intro z hz
        obtain ⟨x, hzx, hxA⟩ := mem_Union_iff.mp hz
        have hxM : x ∈ cohMeet C1 C2 := by have h := hA x x hxA hxA; rwa [union_self] at h
        obtain ⟨a, b, haC1, hbC2, rfl⟩ := (th83 C1 C2 x).mp hxM
        have haA1 : a ∈ A1 := (AXIOMS.sep_iff _ _ a).mpr ⟨haC1, b, hbC2, hxA⟩
        have hbA2 : b ∈ A2 := (AXIOMS.sep_iff _ _ b).mpr ⟨hbC2, a, haC1, hxA⟩
        exact (th78 a b _ _).mpr
          ⟨fun t ht => mem_Union_iff.mpr ⟨a, ht, haA1⟩, fun t ht => mem_Union_iff.mpr ⟨b, ht, hbA2⟩⟩ z hzx
      · intro z hz
        obtain ⟨heq, (⟨h2, h1⟩ | ⟨h2, h1⟩)⟩ := th75 hz
        · obtain ⟨a, ha1, haA1⟩ := mem_Union_iff.mp h1
          obtain ⟨_, b, _, habA⟩ := (AXIOMS.sep_iff _ _ a).mp haA1
          exact mem_Union_iff.mpr ⟨disjUnion a b, by rw [heq, h2]; exact (th76 a b _).mpr ha1, habA⟩
        · obtain ⟨b, hb1, hbA2⟩ := mem_Union_iff.mp h1
          obtain ⟨_, a, _, habA⟩ := (AXIOMS.sep_iff _ _ b).mp hbA2
          exact mem_Union_iff.mpr ⟨disjUnion a b, by rw [heq, h2]; exact (th77 a b _).mpr hb1, habA⟩
    rw [hUeq]
    refine (th84 C1 C2 _ _).mpr ⟨(def1 C1).mp hC1.2.1 A1 ?_, (def1 C2).mp hC2.2.1 A2 ?_⟩
    · intro a1 a2 h1 h2
      obtain ⟨_, b1, _, hab1⟩ := (AXIOMS.sep_iff _ _ a1).mp h1
      obtain ⟨_, b2, _, hab2⟩ := (AXIOMS.sep_iff _ _ a2).mp h2
      have hu := hA _ _ hab1 hab2
      rw [th81] at hu
      exact ((th84 C1 C2 _ _).mp hu).1
    · intro b1 b2 h1 h2
      obtain ⟨_, a1, _, hab1⟩ := (AXIOMS.sep_iff _ _ b1).mp h1
      obtain ⟨_, a2, _, hab2⟩ := (AXIOMS.sep_iff _ _ b2).mp h2
      have hu := hA _ _ hab1 hab2
      rw [th81] at hu
      exact ((th84 C1 C2 _ _).mp hu).2
  · exact fun h0 => mem_empty_false (h0 ▸ (th84 C1 C2 ∅ ∅).mpr ⟨COH_SP.th1 hC1, COH_SP.th1 hC2⟩)

/-- Registration: `C1 "\/" C2` is a Coherence_Space. -/
theorem cohJoin_isCoherenceSpace {C1 C2 : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2) :
    COH_SP.isCoherenceSpace (cohJoin C1 C2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hyx
    obtain ⟨a, b, haC1, hbC2, rfl, hab0⟩ := th87 hC1 hC2 hx
    obtain ⟨a1, b1, rfl, ha1, hb1⟩ := th79 hyx
    rcases hab0 with rfl | rfl
    · exact (th86 C1 C2 a1 b1).mpr (Or.inr ⟨subset_antisymm ha1 (empty_sub _), hC2.1 b b1 hbC2 hb1⟩)
    · exact (th86 C1 C2 a1 b1).mpr (Or.inl ⟨hC1.1 a a1 haC1 ha1, subset_antisymm hb1 (empty_sub _)⟩)
  · refine (def1 _).mpr fun A hA => ?_
    let A1 := AXIOMS.sep C1 (fun a => ∃ b, b ∈ C2 ∧ disjUnion a b ∈ A)
    let A2 := AXIOMS.sep C2 (fun b => ∃ a, a ∈ C1 ∧ disjUnion a b ∈ A)
    have hUeq : TARSKI.union A = disjUnion (TARSKI.union A1) (TARSKI.union A2) := by
      apply subset_antisymm
      · intro z hz
        obtain ⟨x, hzx, hxA⟩ := mem_Union_iff.mp hz
        have hxJ : x ∈ cohJoin C1 C2 := by have h := hA x x hxA hxA; rwa [union_self] at h
        obtain ⟨a, b, haC1, hbC2, rfl, _⟩ := th87 hC1 hC2 hxJ
        have haA1 : a ∈ A1 := (AXIOMS.sep_iff _ _ a).mpr ⟨haC1, b, hbC2, hxA⟩
        have hbA2 : b ∈ A2 := (AXIOMS.sep_iff _ _ b).mpr ⟨hbC2, a, haC1, hxA⟩
        exact (th78 a b _ _).mpr
          ⟨fun t ht => mem_Union_iff.mpr ⟨a, ht, haA1⟩, fun t ht => mem_Union_iff.mpr ⟨b, ht, hbA2⟩⟩ z hzx
      · intro z hz
        obtain ⟨heq, (⟨h2, h1⟩ | ⟨h2, h1⟩)⟩ := th75 hz
        · obtain ⟨a, ha1, haA1⟩ := mem_Union_iff.mp h1
          obtain ⟨_, b, _, habA⟩ := (AXIOMS.sep_iff _ _ a).mp haA1
          exact mem_Union_iff.mpr ⟨disjUnion a b, by rw [heq, h2]; exact (th76 a b _).mpr ha1, habA⟩
        · obtain ⟨b, hb1, hbA2⟩ := mem_Union_iff.mp h1
          obtain ⟨_, a, _, habA⟩ := (AXIOMS.sep_iff _ _ b).mp hbA2
          exact mem_Union_iff.mpr ⟨disjUnion a b, by rw [heq, h2]; exact (th77 a b _).mpr hb1, habA⟩
    rw [hUeq]
    have hA1C1 : TARSKI.union A1 ∈ C1 := (def1 C1).mp hC1.2.1 A1 fun a1 a2 h1 h2 => by
      obtain ⟨_, b1, _, hab1⟩ := (AXIOMS.sep_iff _ _ a1).mp h1
      obtain ⟨_, b2, _, hab2⟩ := (AXIOMS.sep_iff _ _ a2).mp h2
      have hu := hA _ _ hab1 hab2
      rw [th81] at hu
      rcases (th86 C1 C2 _ _).mp hu with ⟨h, _⟩ | ⟨h0, _⟩
      · exact h
      · rw [h0]; exact COH_SP.th1 hC1
    have hA2C2 : TARSKI.union A2 ∈ C2 := (def1 C2).mp hC2.2.1 A2 fun b1 b2 h1 h2 => by
      obtain ⟨_, a1, _, hab1⟩ := (AXIOMS.sep_iff _ _ b1).mp h1
      obtain ⟨_, a2, _, hab2⟩ := (AXIOMS.sep_iff _ _ b2).mp h2
      have hu := hA _ _ hab1 hab2
      rw [th81] at hu
      rcases (th86 C1 C2 _ _).mp hu with ⟨_, h0⟩ | ⟨_, h⟩
      · rw [h0]; exact COH_SP.th1 hC2
      · exact h
    by_cases h1 : TARSKI.union A1 = ∅
    · exact (th86 C1 C2 _ _).mpr (Or.inr ⟨h1, hA2C2⟩)
    · by_cases h2 : TARSKI.union A2 = ∅
      · exact (th86 C1 C2 _ _).mpr (Or.inl ⟨hA1C1, h2⟩)
      · exfalso
        obtain ⟨u, hu⟩ := XBOOLE_0.th7 h1
        obtain ⟨a1, hua1, ha1A1⟩ := mem_Union_iff.mp hu
        obtain ⟨_, b1, _, hab1⟩ := (AXIOMS.sep_iff _ _ a1).mp ha1A1
        obtain ⟨v, hv⟩ := XBOOLE_0.th7 h2
        obtain ⟨b2, hvb2, hb2A2⟩ := mem_Union_iff.mp hv
        obtain ⟨_, a2, _, hab2⟩ := (AXIOMS.sep_iff _ _ b2).mp hb2A2
        have huJ := hA _ _ hab1 hab2
        rw [th81] at huJ
        rcases (th86 C1 C2 _ _).mp huJ with ⟨_, hb0⟩ | ⟨ha0, _⟩
        · exact mem_empty_false (hb0 ▸ mem_union_iff.mpr (Or.inr hvb2))
        · exact mem_empty_false (ha0 ▸ mem_union_iff.mpr (Or.inl hua1))
  · exact fun h0 => mem_empty_false (h0 ▸ (th86 C1 C2 ∅ ∅).mpr (Or.inl ⟨COH_SP.th1 hC1, rfl⟩))

/-- `COHSP_1:89` — `[[x, 1], [y, 1]] ∈ Web (C1 "/\" C2) ↔ [x, y] ∈ Web C1`. -/
theorem th89 {C1 C2 : TarskiSet.{u}}
    (_hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2) (x y : TarskiSet.{u}) :
    TARSKI.pair (TARSKI.pair x FUNCT_3.one) (TARSKI.pair y FUNCT_3.one) ∈ COH_SP.Web (cohMeet C1 C2) ↔
      TARSKI.pair x y ∈ COH_SP.Web C1 := by
  rw [COH_SP.def2, COH_SP.def2]
  constructor
  · rintro ⟨X, hXM, hx, hy⟩
    obtain ⟨a, b, haC1, _, rfl⟩ := (th83 C1 C2 X).mp hXM
    exact ⟨a, haC1, (th76 a b x).mp hx, (th76 a b y).mp hy⟩
  · rintro ⟨a, haC1, hxa, hya⟩
    exact ⟨disjUnion a ∅, (th84 C1 C2 a ∅).mpr ⟨haC1, COH_SP.th1 hC2⟩,
      (th76 a ∅ x).mpr hxa, (th76 a ∅ y).mpr hya⟩

/-- `COHSP_1:90` — `[[x, 2], [y, 2]] ∈ Web (C1 "/\" C2) ↔ [x, y] ∈ Web C2`. -/
theorem th90 {C1 C2 : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (_hC2 : COH_SP.isCoherenceSpace C2) (x y : TarskiSet.{u}) :
    TARSKI.pair (TARSKI.pair x CARD_1.num2) (TARSKI.pair y CARD_1.num2) ∈ COH_SP.Web (cohMeet C1 C2) ↔
      TARSKI.pair x y ∈ COH_SP.Web C2 := by
  rw [COH_SP.def2, COH_SP.def2]
  constructor
  · rintro ⟨X, hXM, hx, hy⟩
    obtain ⟨a, b, _, hbC2, rfl⟩ := (th83 C1 C2 X).mp hXM
    exact ⟨b, hbC2, (th77 a b x).mp hx, (th77 a b y).mp hy⟩
  · rintro ⟨b, hbC2, hxb, hyb⟩
    exact ⟨disjUnion ∅ b, (th84 C1 C2 ∅ b).mpr ⟨COH_SP.th1 hC1, hbC2⟩,
      (th77 ∅ b x).mpr hxb, (th77 ∅ b y).mpr hyb⟩

/-- `COHSP_1:91` — `x ∈ union C1 ∧ y ∈ union C2 → [[x, 1], [y, 2]] ∈ Web (C1 "/\" C2) ∧ [[y, 2], [x, 1]] ∈ Web (C1 "/\" C2)`. -/
theorem th91 {C1 C2 x y : TarskiSet.{u}}
    (hx : x ∈ TARSKI.union C1) (hy : y ∈ TARSKI.union C2) :
    TARSKI.pair (TARSKI.pair x FUNCT_3.one) (TARSKI.pair y CARD_1.num2) ∈ COH_SP.Web (cohMeet C1 C2) ∧
    TARSKI.pair (TARSKI.pair y CARD_1.num2) (TARSKI.pair x FUNCT_3.one) ∈ COH_SP.Web (cohMeet C1 C2) := by
  obtain ⟨a, hxa, haC1⟩ := mem_Union_iff.mp hx
  obtain ⟨b, hyb, hbC2⟩ := mem_Union_iff.mp hy
  have hM : disjUnion a b ∈ cohMeet C1 C2 := (th84 C1 C2 a b).mpr ⟨haC1, hbC2⟩
  exact ⟨(COH_SP.def2 _ _ _).mpr ⟨_, hM, (th76 a b x).mpr hxa, (th77 a b y).mpr hyb⟩,
         (COH_SP.def2 _ _ _).mpr ⟨_, hM, (th77 a b y).mpr hyb, (th76 a b x).mpr hxa⟩⟩

/-- `COHSP_1:92` — `[[x, 1], [y, 1]] ∈ Web (C1 "\/" C2) ↔ [x, y] ∈ Web C1`. -/
theorem th92 {C1 C2 : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2) (x y : TarskiSet.{u}) :
    TARSKI.pair (TARSKI.pair x FUNCT_3.one) (TARSKI.pair y FUNCT_3.one) ∈ COH_SP.Web (cohJoin C1 C2) ↔
      TARSKI.pair x y ∈ COH_SP.Web C1 := by
  rw [COH_SP.def2, COH_SP.def2]
  constructor
  · rintro ⟨X, hXJ, hx, hy⟩
    obtain ⟨a, b, haC1, _, rfl, _⟩ := th87 hC1 hC2 hXJ
    exact ⟨a, haC1, (th76 a b x).mp hx, (th76 a b y).mp hy⟩
  · rintro ⟨a, haC1, hxa, hya⟩
    exact ⟨disjUnion a ∅, (th86 C1 C2 a ∅).mpr (Or.inl ⟨haC1, rfl⟩),
      (th76 a ∅ x).mpr hxa, (th76 a ∅ y).mpr hya⟩

/-- `COHSP_1:93` — `[[x, 2], [y, 2]] ∈ Web (C1 "\/" C2) ↔ [x, y] ∈ Web C2`. -/
theorem th93 {C1 C2 : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2) (x y : TarskiSet.{u}) :
    TARSKI.pair (TARSKI.pair x CARD_1.num2) (TARSKI.pair y CARD_1.num2) ∈ COH_SP.Web (cohJoin C1 C2) ↔
      TARSKI.pair x y ∈ COH_SP.Web C2 := by
  rw [COH_SP.def2, COH_SP.def2]
  constructor
  · rintro ⟨X, hXJ, hx, hy⟩
    obtain ⟨a, b, _, hbC2, rfl, _⟩ := th87 hC1 hC2 hXJ
    exact ⟨b, hbC2, (th77 a b x).mp hx, (th77 a b y).mp hy⟩
  · rintro ⟨b, hbC2, hxb, hyb⟩
    exact ⟨disjUnion ∅ b, (th86 C1 C2 ∅ b).mpr (Or.inr ⟨rfl, hbC2⟩),
      (th77 ∅ b x).mpr hxb, (th77 ∅ b y).mpr hyb⟩

/-- `COHSP_1:94` — `[[x, 1], [y, 2]] ∉ Web (C1 "\/" C2) ∧ [[y, 2], [x, 1]] ∉ Web (C1 "\/" C2)`. -/
theorem th94 {C1 C2 : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2) (x y : TarskiSet.{u}) :
    TARSKI.pair (TARSKI.pair x FUNCT_3.one) (TARSKI.pair y CARD_1.num2) ∉ COH_SP.Web (cohJoin C1 C2) ∧
    TARSKI.pair (TARSKI.pair y CARD_1.num2) (TARSKI.pair x FUNCT_3.one) ∉ COH_SP.Web (cohJoin C1 C2) := by
  have key : ∀ X, X ∈ cohJoin C1 C2 →
      TARSKI.pair x FUNCT_3.one ∈ X → TARSKI.pair y CARD_1.num2 ∈ X → False := by
    intro X hXJ hx hy
    obtain ⟨a, b, _, _, rfl, hab0⟩ := th87 hC1 hC2 hXJ
    have hxa := (th76 a b x).mp hx
    have hyb := (th77 a b y).mp hy
    rcases hab0 with rfl | rfl
    · exact mem_empty_false hxa
    · exact mem_empty_false hyb
  exact ⟨fun h => by obtain ⟨X, hXJ, hx, hy⟩ := (COH_SP.def2 _ _ _).mp h; exact key X hXJ hx hy,
         fun h => by obtain ⟨X, hXJ, hy, hx⟩ := (COH_SP.def2 _ _ _).mp h; exact key X hXJ hx hy⟩

/-- `COHSP_1:95` — De Morgan law: `'not' (C1 "/\" C2) = 'not' C1 "\/" 'not' C2`. -/
theorem th95 {C1 C2 : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2) :
    negCoh (cohMeet C1 C2) = cohJoin (negCoh C1) (negCoh C2) := by
  apply subset_antisymm
  · intro x hx
    have ⟨hxU, hxcap⟩ := (th65 _ x).mp hx
    rw [th85 hC1 hC2] at hxU
    obtain ⟨x1, x2, rfl, hx1U, hx2U⟩ := th79 hxU
    have hx1N : x1 ∈ negCoh C1 := (th65 C1 x1).mpr ⟨hx1U, fun a haC1 => by
      obtain ⟨z, hz⟩ := hxcap (disjUnion a ∅) ((th84 C1 C2 a ∅).mpr ⟨haC1, COH_SP.th1 hC2⟩)
      refine ⟨XTUPLE_0.fst z, fun t ht => ?_⟩
      have ⟨htx1, hta⟩ := mem_inter_iff.mp ht
      have hpair : TARSKI.pair t FUNCT_3.one ∈ disjUnion x1 x2 ∩ disjUnion a ∅ :=
        mem_inter_iff.mpr ⟨(th76 x1 x2 t).mpr htx1, (th76 a ∅ t).mpr hta⟩
      have heq : TARSKI.pair t FUNCT_3.one = z := mem_singleton_iff.mp (hz _ hpair)
      rw [← heq, XTUPLE_0.fst_pair]; exact mem_singleton_iff.mpr rfl⟩
    have hx2N : x2 ∈ negCoh C2 := (th65 C2 x2).mpr ⟨hx2U, fun b hbC2 => by
      obtain ⟨z, hz⟩ := hxcap (disjUnion ∅ b) ((th84 C1 C2 ∅ b).mpr ⟨COH_SP.th1 hC1, hbC2⟩)
      refine ⟨XTUPLE_0.fst z, fun t ht => ?_⟩
      have ⟨htx2, htb⟩ := mem_inter_iff.mp ht
      have hpair : TARSKI.pair t CARD_1.num2 ∈ disjUnion x1 x2 ∩ disjUnion ∅ b :=
        mem_inter_iff.mpr ⟨(th77 x1 x2 t).mpr htx2, (th77 ∅ b t).mpr htb⟩
      have heq : TARSKI.pair t CARD_1.num2 = z := mem_singleton_iff.mp (hz _ hpair)
      rw [← heq, XTUPLE_0.fst_pair]; exact mem_singleton_iff.mpr rfl⟩
    by_cases h1 : x1 = ∅
    · exact (th86 _ _ x1 x2).mpr (Or.inr ⟨h1, hx2N⟩)
    · by_cases h2 : x2 = ∅
      · exact (th86 _ _ x1 x2).mpr (Or.inl ⟨hx1N, h2⟩)
      · exfalso
        obtain ⟨u, hux1⟩ := XBOOLE_0.th7 h1
        obtain ⟨v, hvx2⟩ := XBOOLE_0.th7 h2
        obtain ⟨a, hua, haC1⟩ := mem_Union_iff.mp (hx1U u hux1)
        obtain ⟨b, hvb, hbC2⟩ := mem_Union_iff.mp (hx2U v hvx2)
        obtain ⟨z, hz⟩ := hxcap (disjUnion a b) ((th84 C1 C2 a b).mpr ⟨haC1, hbC2⟩)
        have hu : TARSKI.pair u FUNCT_3.one = z :=
          mem_singleton_iff.mp (hz _ (mem_inter_iff.mpr ⟨(th76 x1 x2 u).mpr hux1, (th76 a b u).mpr hua⟩))
        have hv : TARSKI.pair v CARD_1.num2 = z :=
          mem_singleton_iff.mp (hz _ (mem_inter_iff.mpr ⟨(th77 x1 x2 v).mpr hvx2, (th77 a b v).mpr hvb⟩))
        exact one_ne_two (XTUPLE_0.th1 (hu.trans hv.symm)).2
  · intro x hx
    obtain ⟨x1, x2, hx1N, hx2N, rfl, h12⟩ := th87 (negCoh_isCoherenceSpace hC1) (negCoh_isCoherenceSpace hC2) hx
    refine (th65 _ _).mpr ⟨?_, fun y hyM => ?_⟩
    · rw [th85 hC1 hC2]
      exact (th78 x1 x2 _ _).mpr ⟨((th65 C1 x1).mp hx1N).1, ((th65 C2 x2).mp hx2N).1⟩
    · obtain ⟨a, b, haC1, hbC2, rfl⟩ := (th83 C1 C2 y).mp hyM
      rw [th82]
      rcases h12 with rfl | rfl
      · obtain ⟨z, hz⟩ := ((th65 C2 x2).mp hx2N).2 b hbC2
        refine ⟨TARSKI.pair z CARD_1.num2, fun p hp => ?_⟩
        obtain ⟨heq, (⟨_, h1⟩ | ⟨h2, h1⟩)⟩ := th75 hp
        · exact False.elim (mem_empty_false (mem_inter_iff.mp h1).1)
        · rw [heq, h2, mem_singleton_iff.mp (hz _ h1)]; exact mem_singleton_iff.mpr rfl
      · obtain ⟨z, hz⟩ := ((th65 C1 x1).mp hx1N).2 a haC1
        refine ⟨TARSKI.pair z FUNCT_3.one, fun p hp => ?_⟩
        obtain ⟨heq, (⟨h2, h1⟩ | ⟨_, h1⟩)⟩ := th75 hp
        · rw [heq, h2, mem_singleton_iff.mp (hz _ h1)]; exact mem_singleton_iff.mpr rfl
        · exact False.elim (mem_empty_false (mem_inter_iff.mp h1).1)

-- ============================================================================
-- Section 8: Tensor Product of Coherence Spaces (Def25, Th96–Th99)
-- ============================================================================

/-- `COHSP_1:def 25` — `C1 [*] C2 = {x ⊆ [:union C1, union C2:] : ∃ a ∈ C1, b ∈ C2, x ⊆ [:a, b:]}`. -/
noncomputable def cohTensor (C1 C2 : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product (TARSKI.union C1) (TARSKI.union C2)))
    (fun x => ∃ a b, a ∈ C1 ∧ b ∈ C2 ∧ x ⊆ ZFMISC_1.product a b)

/-- `COHSP_1:96` — `x ∈ C1 [*] C2 ↔ ∃ a ∈ C1, b ∈ C2, x ⊆ [:a, b:]`. -/
theorem th96 (C1 C2 x : TarskiSet.{u}) :
    x ∈ cohTensor C1 C2 ↔ ∃ a b, a ∈ C1 ∧ b ∈ C2 ∧ x ⊆ ZFMISC_1.product a b := by
  constructor
  · intro hx; exact ((AXIOMS.sep_iff _ _ x).mp hx).2
  · rintro ⟨a, b, ha, hb, hsub⟩
    refine (AXIOMS.sep_iff _ _ x).mpr ⟨(ZFMISC_1.def1 _ _).mpr fun p hp => ?_, a, b, ha, hb, hsub⟩
    obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 a b p).mp (hsub p hp)
    exact ZFMISC_1.th87.mpr ⟨mem_Union_iff.mpr ⟨a, hu, ha⟩, mem_Union_iff.mpr ⟨b, hv, hb⟩⟩

/-- Registration: `C1 [*] C2` is nonempty. -/
theorem cohTensor_nonempty {C1 C2 : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2) :
    cohTensor C1 C2 ≠ ∅ :=
  fun h0 => mem_empty_false (h0 ▸ (th96 C1 C2 ∅).mpr ⟨∅, ∅, COH_SP.th1 hC1, COH_SP.th1 hC2, empty_sub _⟩)

/-- `COHSP_1:97` — for `a ∈ C1 [*] C2`, `proj1 a ∈ C1 ∧ proj2 a ∈ C2 ∧ a ⊆ [:proj1 a, proj2 a:]`. -/
theorem th97 {C1 C2 a : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2)
    (ha : a ∈ cohTensor C1 C2) :
    XTUPLE_0.proj1 a ∈ C1 ∧ XTUPLE_0.proj2 a ∈ C2 ∧
    a ⊆ ZFMISC_1.product (XTUPLE_0.proj1 a) (XTUPLE_0.proj2 a) := by
  obtain ⟨u, v, huC1, hvC2, hsub⟩ := (th96 C1 C2 a).mp ha
  have hp1 : XTUPLE_0.proj1 a ⊆ u := fun x hx => by
    obtain ⟨y, hy⟩ := (XTUPLE_0.def4 a x).mp hx
    exact (ZFMISC_1.th87.mp (hsub _ hy)).1
  have hp2 : XTUPLE_0.proj2 a ⊆ v := fun y hy => by
    obtain ⟨x, hx⟩ := (XTUPLE_0.def5 a y).mp hy
    exact (ZFMISC_1.th87.mp (hsub _ hx)).2
  refine ⟨hC1.1 u _ huC1 hp1, hC2.1 v _ hvC2 hp2, fun p hp => ?_⟩
  obtain ⟨x, y, _, _, rfl⟩ := (ZFMISC_1.def2 u v p).mp (hsub p hp)
  exact ZFMISC_1.th87.mpr ⟨(XTUPLE_0.def4 a x).mpr ⟨y, hp⟩, (XTUPLE_0.def5 a y).mpr ⟨x, hp⟩⟩

/-- Registration: `C1 [*] C2` is a Coherence_Space. -/
theorem cohTensor_isCoherenceSpace {C1 C2 : TarskiSet.{u}}
    (hC1 : COH_SP.isCoherenceSpace C1) (hC2 : COH_SP.isCoherenceSpace C2) :
    COH_SP.isCoherenceSpace (cohTensor C1 C2) := by
  refine ⟨?_, ?_, cohTensor_nonempty hC1 hC2⟩
  · intro x y hx hyx
    obtain ⟨a, b, haC1, hbC2, hsub⟩ := (th96 C1 C2 x).mp hx
    exact (th96 C1 C2 y).mpr ⟨a, b, haC1, hbC2, subset_trans hyx hsub⟩
  · refine (def1 _).mpr fun A hA => ?_
    let A1 := AXIOMS.sep C1 (fun u => ∃ x, x ∈ A ∧ u = XTUPLE_0.proj1 x)
    let A2 := AXIOMS.sep C2 (fun v => ∃ x, x ∈ A ∧ v = XTUPLE_0.proj2 x)
    have hA1C1 : TARSKI.union A1 ∈ C1 := (def1 C1).mp hC1.2.1 A1 fun u1 u2 h1 h2 => by
      obtain ⟨_, x1, hx1A, rfl⟩ := (AXIOMS.sep_iff _ _ u1).mp h1
      obtain ⟨_, x2, hx2A, rfl⟩ := (AXIOMS.sep_iff _ _ u2).mp h2
      have h12 := th97 hC1 hC2 (hA x1 x2 hx1A hx2A)
      have hsub : XTUPLE_0.proj1 x1 ∪ XTUPLE_0.proj1 x2 ⊆ XTUPLE_0.proj1 (x1 ∪ x2) := fun z hz => by
        rcases mem_union_iff.mp hz with hz1 | hz2
        · obtain ⟨w, hw⟩ := (XTUPLE_0.def4 x1 z).mp hz1
          exact (XTUPLE_0.def4 (x1 ∪ x2) z).mpr ⟨w, mem_union_iff.mpr (Or.inl hw)⟩
        · obtain ⟨w, hw⟩ := (XTUPLE_0.def4 x2 z).mp hz2
          exact (XTUPLE_0.def4 (x1 ∪ x2) z).mpr ⟨w, mem_union_iff.mpr (Or.inr hw)⟩
      exact hC1.1 _ _ h12.1 hsub
    have hA2C2 : TARSKI.union A2 ∈ C2 := (def1 C2).mp hC2.2.1 A2 fun v1 v2 h1 h2 => by
      obtain ⟨_, x1, hx1A, rfl⟩ := (AXIOMS.sep_iff _ _ v1).mp h1
      obtain ⟨_, x2, hx2A, rfl⟩ := (AXIOMS.sep_iff _ _ v2).mp h2
      have h12 := th97 hC1 hC2 (hA x1 x2 hx1A hx2A)
      have hsub : XTUPLE_0.proj2 x1 ∪ XTUPLE_0.proj2 x2 ⊆ XTUPLE_0.proj2 (x1 ∪ x2) := fun z hz => by
        rcases mem_union_iff.mp hz with hz1 | hz2
        · obtain ⟨w, hw⟩ := (XTUPLE_0.def5 x1 z).mp hz1
          exact (XTUPLE_0.def5 (x1 ∪ x2) z).mpr ⟨w, mem_union_iff.mpr (Or.inl hw)⟩
        · obtain ⟨w, hw⟩ := (XTUPLE_0.def5 x2 z).mp hz2
          exact (XTUPLE_0.def5 (x1 ∪ x2) z).mpr ⟨w, mem_union_iff.mpr (Or.inr hw)⟩
      exact hC2.1 _ _ h12.2.1 hsub
    refine (th96 C1 C2 _).mpr ⟨TARSKI.union A1, TARSKI.union A2, hA1C1, hA2C2, fun p hp => ?_⟩
    obtain ⟨x, hpx, hxA⟩ := mem_Union_iff.mp hp
    have hxT : x ∈ cohTensor C1 C2 := by have h := hA x x hxA hxA; rwa [union_self] at h
    have ⟨hp1C1, hp2C2, hxsub⟩ := th97 hC1 hC2 hxT
    obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp (hxsub p hpx)
    exact ZFMISC_1.th87.mpr
      ⟨mem_Union_iff.mpr ⟨XTUPLE_0.proj1 x, hu, (AXIOMS.sep_iff _ _ _).mpr ⟨hp1C1, x, hxA, rfl⟩⟩,
       mem_Union_iff.mpr ⟨XTUPLE_0.proj2 x, hv, (AXIOMS.sep_iff _ _ _).mpr ⟨hp2C2, x, hxA, rfl⟩⟩⟩

/-- `COHSP_1:98` — `union (C1 [*] C2) = [:union C1, union C2:]`. -/
theorem th98 {C1 C2 : TarskiSet.{u}}
    (_hC1 : COH_SP.isCoherenceSpace C1) (_hC2 : COH_SP.isCoherenceSpace C2) :
    TARSKI.union (cohTensor C1 C2) = ZFMISC_1.product (TARSKI.union C1) (TARSKI.union C2) := by
  apply subset_antisymm
  · intro p hp
    obtain ⟨x, hpx, hxT⟩ := mem_Union_iff.mp hp
    exact ((ZFMISC_1.def1 _ _).mp ((AXIOMS.sep_iff _ _ x).mp hxT).1) p hpx
  · intro p hp
    obtain ⟨u, v, huU, hvU, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    obtain ⟨a, hua, haC1⟩ := mem_Union_iff.mp huU
    obtain ⟨b, hvb, hbC2⟩ := mem_Union_iff.mp hvU
    exact mem_Union_iff.mpr ⟨ZFMISC_1.product a b, ZFMISC_1.th87.mpr ⟨hua, hvb⟩,
      (th96 C1 C2 _).mpr ⟨a, b, haC1, hbC2, subset_refl _⟩⟩

/-- `COHSP_1:99` — `[[x1, x2], [y1, y2]] ∈ Web (C1 [*] C2) ↔ [x1, y1] ∈ Web C1 ∧ [x2, y2] ∈ Web C2`. -/
theorem th99 {C1 C2 : TarskiSet.{u}}
    (_hC1 : COH_SP.isCoherenceSpace C1) (_hC2 : COH_SP.isCoherenceSpace C2)
    (x1 y1 x2 y2 : TarskiSet.{u}) :
    TARSKI.pair (TARSKI.pair x1 x2) (TARSKI.pair y1 y2) ∈ COH_SP.Web (cohTensor C1 C2) ↔
      TARSKI.pair x1 y1 ∈ COH_SP.Web C1 ∧ TARSKI.pair x2 y2 ∈ COH_SP.Web C2 := by
  rw [COH_SP.def2, COH_SP.def2, COH_SP.def2]
  constructor
  · rintro ⟨X, hXT, h1, h2⟩
    obtain ⟨a, b, haC1, hbC2, hsub⟩ := (th96 C1 C2 X).mp hXT
    have ⟨hx1, hx2⟩ := ZFMISC_1.th87.mp (hsub _ h1)
    have ⟨hy1, hy2⟩ := ZFMISC_1.th87.mp (hsub _ h2)
    exact ⟨⟨a, haC1, hx1, hy1⟩, ⟨b, hbC2, hx2, hy2⟩⟩
  · rintro ⟨⟨a, haC1, hx1, hy1⟩, ⟨b, hbC2, hx2, hy2⟩⟩
    exact ⟨ZFMISC_1.product a b, (th96 C1 C2 _).mpr ⟨a, b, haC1, hbC2, subset_refl _⟩,
      ZFMISC_1.th87.mpr ⟨hx1, hx2⟩, ZFMISC_1.th87.mpr ⟨hy1, hy2⟩⟩

end COHSP_1
