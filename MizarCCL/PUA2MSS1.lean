module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.FUNCT_3
public import MizarCCL.NAT_1
public import MizarCCL.ORDERS_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_3
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELAT_2
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.PARTFUN1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.EQREL_1
public import MizarCCL.PBOOLE
public import MizarCCL.STRUCT_0
public import MizarCCL.MARGREL1
public import MizarCCL.UNIALG_1
public import MizarCCL.MSUALG_1
public import MizarCCL.AXIOMS

/-
Copyright (c) 1995-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/

/-!
# PUA2MSS1 — Minimal Manysorted Signature for Partial Algebra

Faithful 1–1 Lean 4 translation of Mizar MML article `PUA2MSS1`
("Minimal Manysorted Signature for Partial Algebra" by Grzegorz Bancerek).
Note: Mizar `PUA2MSS1:3` is canceled in the source.
-/

@[expose] public section

namespace PUA2MSS1

open Classical

universe u

-- ============================================================================
-- Small local helpers
-- ============================================================================

private theorem mem_empty_false {x : TarskiSet.{u}} (h : x ∈ (∅ : TarskiSet.{u})) : False :=
  (XBOOLE_0.empty_iff x).mp h

private theorem subset_antisymm {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  TARSKI.th1 fun x => ⟨h1 x, h2 x⟩

private theorem empty_sub (A : TarskiSet.{u}) : (∅ : TarskiSet.{u}) ⊆ A :=
  fun _ h => False.elim (mem_empty_false h)

private theorem mem_singleton_iff {x y : TarskiSet.{u}} : x ∈ TARSKI.singleton y ↔ x = y :=
  TARSKI.def1 y x

private theorem mem_inter_iff {x A B : TarskiSet.{u}} : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B :=
  XBOOLE_0.def4 A B x

private theorem mem_Union_iff {x A : TarskiSet.{u}} : x ∈ TARSKI.union A ↔ ∃ Y, x ∈ Y ∧ Y ∈ A :=
  TARSKI.def4 A x

/-- Helper: `product f` membership characterization (`CARD_3:def 5`). -/
private theorem mem_product_iff {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    g ∈ CARD_3.product f ↔
      FUNCT_1.isFunction g ∧ RELAT_1.dom g = RELAT_1.dom f ∧
      ∀ x, x ∈ RELAT_1.dom f → FUNCT_1.apply g x ∈ FUNCT_1.apply f x := by
  have h := CARD_3.def5 hf g
  constructor
  · intro hg
    obtain ⟨g', hg'fun, rfl, hdom, happ⟩ := h.mp hg
    exact ⟨hg'fun, hdom, happ⟩
  · rintro ⟨hfun, hdom, happ⟩
    exact h.mpr ⟨g, hfun, rfl, hdom, happ⟩

/-- Helper: if `f` is non-empty (i.e. `∅ ∉ rng f`), `product f` is nonempty (by Choice). -/
private theorem product_nonempty_of_nonempty {f : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hne : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng f) :
    ∃ g, g ∈ CARD_3.product f := by
  have hchoice : ∀ x, x ∈ RELAT_1.dom f → ∃ y, y ∈ FUNCT_1.apply f x := fun x hx => by
    have hfx_ne : FUNCT_1.apply f x ≠ ∅ := fun h0 =>
      hne ((FUNCT_1.def3 hf.2).mpr ⟨x, hx, h0.symm⟩)
    exact XBOOLE_0.th7 hfx_ne
  let g := PBOOLE.msLambda (RELAT_1.dom f) (fun x =>
    if hx : x ∈ RELAT_1.dom f then Classical.choose (hchoice x hx) else ∅)
  have hgfun : FUNCT_1.isFunction g := (PBOOLE.msLambda_isManySortedSet _ _).1
  have hgdom : RELAT_1.dom g = RELAT_1.dom f := (PBOOLE.msLambda_isManySortedSet _ _).2
  refine ⟨g, (mem_product_iff hf).mpr ⟨hgfun, hgdom, fun x hx => ?_⟩⟩
  rw [PBOOLE.msLambda_apply _ hx, dite_eq_left hx]
  exact Classical.choose_spec (hchoice x hx)

/-- Helper: modifying a function `g` at a single point `x0 ∈ dom g` to value `v`. -/
private noncomputable def fnUpdate (g x0 v : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (RELAT_1.dom g) (fun x => if x = x0 then v else FUNCT_1.apply g x)

private theorem fnUpdate_isFunction (g x0 v : TarskiSet.{u}) :
    FUNCT_1.isFunction (fnUpdate g x0 v) :=
  (PBOOLE.msLambda_isManySortedSet _ _).1

private theorem fnUpdate_dom (g x0 v : TarskiSet.{u}) :
    RELAT_1.dom (fnUpdate g x0 v) = RELAT_1.dom g :=
  (PBOOLE.msLambda_isManySortedSet _ _).2

private theorem fnUpdate_apply {g x0 v x : TarskiSet.{u}} (hx : x ∈ RELAT_1.dom g) :
    FUNCT_1.apply (fnUpdate g x0 v) x = if x = x0 then v else FUNCT_1.apply g x :=
  PBOOLE.msLambda_apply _ hx

-- ============================================================================
-- Section 1: Preliminary (Lm1, Lm2, Registrations, Th1–Th2, Def1)
-- ============================================================================

/-- `PUA2MSS1:Lm1` — if `dom f = dom p` for a FinSequence `p`, then `f` is a FinSequence. -/
theorem lm1 {p f : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hf : FUNCT_1.isFunction f) (hdom : RELAT_1.dom f = RELAT_1.dom p) :
    FINSEQ_1.isFinSequence f := by
  exact ⟨hf, FINSEQ_1.len p, FINSEQ_1.len_isNatural hp, hdom.trans (FINSEQ_1.def3 hp).symm⟩

/-- `PUA2MSS1:Lm2` — if `p` is a FinSequence of `X` and `f : X → Y` (`Y ≠ ∅`), `f * p` is a FinSequence of `Y`. -/
theorem lm2 {X Y p f : TarskiSet.{u}} (hYne : Y ≠ ∅)
    (hp : FINSEQ_1.isFinSequenceOf X p) (hf : FUNCT_2.isFunctionOf f X Y) :
    FINSEQ_1.isFinSequenceOf Y (RELAT_1.comp p f) := by
  have hdomf : RELAT_1.dom f = X := FUNCT_2.functionOf_dom_eq hf hYne
  have hcomp_fun : FUNCT_1.isFunction (RELAT_1.comp p f) :=
    FUNCT_1.comp_isFunction hp.1.1 hf.1.1
  have hdom_eq : RELAT_1.dom (RELAT_1.comp p f) = RELAT_1.dom p := by
    apply subset_antisymm
    · intro x hx
      exact ((FUNCT_1.th11 hp.1.1.2).mp hx).1
    · intro x hx
      refine (FUNCT_1.th11 hp.1.1.2).mpr ⟨hx, ?_⟩
      rw [hdomf]
      exact hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨x, hx, rfl⟩)
  have hfs : FINSEQ_1.isFinSequence (RELAT_1.comp p f) := lm1 hp.1 hcomp_fun hdom_eq
  refine ⟨hfs, fun y hy => ?_⟩
  obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hcomp_fun.2).mp hy
  have hxp : x ∈ RELAT_1.dom p := hdom_eq ▸ hxd
  rw [FUNCT_1.th12 hp.1.1.2 hf.1.1.2 hxd]
  have hpxX : FUNCT_1.apply p x ∈ X := hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨x, hxp, rfl⟩)
  exact FUNCT_2.th5 hf hYne hpxX

/-- Registration: a FinSequence of a set with non-empty elements is non-empty (`∅ ∉ rng p`). -/
theorem finseq_of_nonEmptyElements_isNonEmpty {X p : TarskiSet.{u}}
    (hX : (∅ : TarskiSet.{u}) ∉ X) (hp : FINSEQ_1.isFinSequenceOf X p) :
    (∅ : TarskiSet.{u}) ∉ RELAT_1.rng p :=
  fun h0 => hX (hp.2 ∅ h0)

/-- Registration: `non-empty UAStr → non empty UAStr` (`A.carrier ≠ ∅`). -/
theorem nonEmptyUAStr_carrier_nonempty {A : UNIALG_1.UAStr.{u}}
    (hA : UNIALG_1.isNonEmptyUAStr A) : A.carrier ≠ (∅ : TarskiSet.{u}) := by
  intro hC0
  obtain ⟨p, hp⟩ := XBOOLE_0.th7 hA.1
  obtain ⟨n, op, rfl⟩ := A.charact_isPFuncFinSequence.1.1.1 p hp
  have hndom : n ∈ RELAT_1.dom A.charact := (RELAT_1.dom_iff A.charact n).mpr ⟨op, hp⟩
  have hop_eq : op = FUNCT_1.apply A.charact n := ((FUNCT_1.th1 A.charact_isPFuncFinSequence.1.1.2).mp hp).2
  have hop_ne : op ≠ ∅ := hop_eq ▸ hA.2 n hndom
  have hop_mem : op ∈ PARTFUN1.PFuncs (FINSEQ_1.finSeqs A.carrier) A.carrier :=
    A.charact_isPFuncFinSequence.2 op ((RELAT_1.rng_iff A.charact op).mpr ⟨n, hp⟩)
  obtain ⟨g, hgfun, hg_eq, _, hgrng⟩ := (PARTFUN1.def3 _ _ op).mp hop_mem
  obtain ⟨pair, hpair⟩ := XBOOLE_0.th7 (hg_eq ▸ hop_ne)
  obtain ⟨a, b, rfl⟩ := hgfun.1 pair hpair
  exact mem_empty_false (hC0 ▸ hgrng b ((RELAT_1.rng_iff g b).mpr ⟨a, hpair⟩))

/-- `PUA2MSS1:1` — if `f, g` are non-empty functions and `product f ⊆ product g`, then `dom f = dom g` and `∀ x ∈ dom f, f.x ⊆ g.x`. -/
theorem th1 {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hfne : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng f) (_hgne : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng g)
    (hsub : CARD_3.product f ⊆ CARD_3.product g) :
    RELAT_1.dom f = RELAT_1.dom g ∧ ∀ x, x ∈ RELAT_1.dom f → FUNCT_1.apply f x ⊆ FUNCT_1.apply g x := by
  obtain ⟨h0, hh0f⟩ := product_nonempty_of_nonempty hf hfne
  have hh0g : h0 ∈ CARD_3.product g := hsub h0 hh0f
  have ⟨_, hdomf, _⟩ := (mem_product_iff hf).mp hh0f
  have ⟨_, hdomg, _⟩ := (mem_product_iff hg).mp hh0g
  have hdom : RELAT_1.dom f = RELAT_1.dom g := hdomf.symm.trans hdomg
  refine ⟨hdom, fun x hx y hy => ?_⟩
  let h1 := fnUpdate h0 x y
  have hh1f : h1 ∈ CARD_3.product f := by
    refine (mem_product_iff hf).mpr ⟨fnUpdate_isFunction h0 x y, (fnUpdate_dom h0 x y).trans hdomf, fun z hz => ?_⟩
    rw [fnUpdate_apply (hdomf.symm ▸ hz)]
    by_cases hzx : z = x
    · rw [ite_eq_left hzx, hzx]; exact hy
    · rw [ite_eq_right hzx]; exact ((mem_product_iff hf).mp hh0f).2.2 z hz
  have hh1g : h1 ∈ CARD_3.product g := hsub h1 hh1f
  have hval := ((mem_product_iff hg).mp hh1g).2.2 x (hdom ▸ hx)
  rw [fnUpdate_apply (hdomf.symm ▸ hx), ite_eq_left rfl] at hval
  exact hval

/-- `PUA2MSS1:2` — if `f, g` are non-empty functions and `product f = product g`, then `f = g`. -/
theorem th2 {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hfne : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng f) (hgne : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng g)
    (heq : CARD_3.product f = CARD_3.product g) : f = g := by
  have ⟨hdom, h1⟩ := th1 hf hg hfne hgne (heq ▸ fun _ h => h)
  have ⟨_, h2⟩ := th1 hg hf hgne hfne (heq.symm ▸ fun _ h => h)
  exact FUNCT_1.th2 hf hg hdom fun x hx => subset_antisymm (h1 x hx) (h2 x (hdom ▸ hx))

/-- `PUA2MSS1:def 1` — `Den(o, A) = (the charact of A).o`. -/
noncomputable def DenUA (o : TarskiSet.{u}) (A : UNIALG_1.UAStr.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply A.charact o

theorem DenUA_mem_rng {A : UNIALG_1.UAStr.{u}} {o : TarskiSet.{u}} (ho : o ∈ RELAT_1.dom A.charact) :
    DenUA o A ∈ RELAT_1.rng A.charact :=
  (FUNCT_1.def3 A.charact_isPFuncFinSequence.1.1.2).mpr ⟨o, ho, rfl⟩

-- ============================================================================
-- Section 2: Partitions (Lm3, Th4–Th15, Def2–Def3)
-- ============================================================================

/-- `PUA2MSS1:Lm3` — if `P` is a partition of `X`, `x ∈ a ∈ P` and `x ∈ b ∈ P`, then `a = b`. -/
theorem lm3 {X P x a b : TarskiSet.{u}} (hP : EQREL_1.isPartition X P)
    (hxa : x ∈ a) (haP : a ∈ P) (hxb : x ∈ b) (hbP : b ∈ P) : a = b := by
  rcases (hP.2.2 a haP).2 b hbP with rfl | hmiss
  · rfl
  · exact False.elim (mem_empty_false (hmiss ▸ mem_inter_iff.mpr ⟨hxa, hxb⟩))

/-- `PUA2MSS1:4` — if `X is_finer_than Y`, every FinSequence `p` of `X` has a FinSequence `q` of `Y` with `product p ⊆ product q`. -/
theorem th4 {X Y p : TarskiSet.{u}} (hfin : SETFAM_1.isFiner X Y)
    (hp : FINSEQ_1.isFinSequenceOf X p) :
    ∃ q, FINSEQ_1.isFinSequenceOf Y q ∧ CARD_3.product p ⊆ CARD_3.product q := by
  have hchoice : ∀ i, i ∈ RELAT_1.dom p → ∃ b, b ∈ Y ∧ FUNCT_1.apply p i ⊆ b := fun i hi =>
    hfin (FUNCT_1.apply p i) (hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨i, hi, rfl⟩))
  let q := PBOOLE.msLambda (RELAT_1.dom p) (fun i =>
    if hi : i ∈ RELAT_1.dom p then Classical.choose (hchoice i hi) else ∅)
  have hqfun : FUNCT_1.isFunction q := (PBOOLE.msLambda_isManySortedSet _ _).1
  have hqdom : RELAT_1.dom q = RELAT_1.dom p := (PBOOLE.msLambda_isManySortedSet _ _).2
  have hqfs : FINSEQ_1.isFinSequence q := lm1 hp.1 hqfun hqdom
  have hqrng : RELAT_1.rng q ⊆ Y := fun y hy => by
    obtain ⟨i, hid, rfl⟩ := (FUNCT_1.def3 hqfun.2).mp hy
    have hip : i ∈ RELAT_1.dom p := hqdom ▸ hid
    rw [PBOOLE.msLambda_apply _ hip, dite_eq_left hip]
    exact (Classical.choose_spec (hchoice i hip)).1
  refine ⟨q, ⟨hqfs, hqrng⟩, fun g hg => ?_⟩
  obtain ⟨hgfun, hgdom, hgapp⟩ := (mem_product_iff hp.1.1).mp hg
  refine (mem_product_iff hqfun).mpr ⟨hgfun, hgdom.trans hqdom.symm, fun i hiq => ?_⟩
  have hip : i ∈ RELAT_1.dom p := hqdom ▸ hiq
  rw [PBOOLE.msLambda_apply _ hip, dite_eq_left hip]
  exact (Classical.choose_spec (hchoice i hip)).2 _ (hgapp i hip)

/-- `PUA2MSS1:5` — for partitions `P, Q` of `X` and `f : P → Q` with `∀ a ∈ P, a ⊆ f.a`, `product p ⊆ product q ↔ f * p = q`. -/
theorem th5 {X P Q f p q : TarskiSet.{u}}
    (hP : EQREL_1.isPartition X P) (hQ : EQREL_1.isPartition X Q)
    (hQne : Q ≠ ∅) (hf : FUNCT_2.isFunctionOf f P Q)
    (hfsub : ∀ a, a ∈ P → a ⊆ FUNCT_1.apply f a)
    (hp : FINSEQ_1.isFinSequenceOf P p) (hq : FINSEQ_1.isFinSequenceOf Q q) :
    CARD_3.product p ⊆ CARD_3.product q ↔ RELAT_1.comp p f = q := by
  have hP0 : (∅ : TarskiSet.{u}) ∉ P := fun h0 => (hP.2.2 ∅ h0).1 rfl
  have hQ0 : (∅ : TarskiSet.{u}) ∉ Q := fun h0 => (hQ.2.2 ∅ h0).1 rfl
  have hpne : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng p := finseq_of_nonEmptyElements_isNonEmpty hP0 hp
  have hqne : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng q := finseq_of_nonEmptyElements_isNonEmpty hQ0 hq
  have hdomf : RELAT_1.dom f = P := FUNCT_2.functionOf_dom_eq hf hQne
  have hcomp_fun : FUNCT_1.isFunction (RELAT_1.comp p f) := FUNCT_1.comp_isFunction hp.1.1 hf.1.1
  have hdom_comp : RELAT_1.dom (RELAT_1.comp p f) = RELAT_1.dom p := by
    apply subset_antisymm
    · intro i hi; exact ((FUNCT_1.th11 hp.1.1.2).mp hi).1
    · intro i hi
      refine (FUNCT_1.th11 hp.1.1.2).mpr ⟨hi, ?_⟩
      rw [hdomf]; exact hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨i, hi, rfl⟩)
  constructor
  · intro hsub
    have ⟨hdompq, hvalsub⟩ := th1 hp.1.1 hq.1.1 hpne hqne hsub
    refine FUNCT_1.th2 hcomp_fun hq.1.1 (hdom_comp.trans hdompq) fun i hi => ?_
    have hip : i ∈ RELAT_1.dom p := hdom_comp ▸ hi
    rw [FUNCT_1.th12 hp.1.1.2 hf.1.1.2 hi]
    have hpiP : FUNCT_1.apply p i ∈ P := hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨i, hip, rfl⟩)
    obtain ⟨x, hxpi⟩ := XBOOLE_0.th7 (hP.2.2 _ hpiP).1
    have hxf : x ∈ FUNCT_1.apply f (FUNCT_1.apply p i) := hfsub _ hpiP x hxpi
    have hxq : x ∈ FUNCT_1.apply q i := hvalsub i hip x hxpi
    have hfQ : FUNCT_1.apply f (FUNCT_1.apply p i) ∈ Q := FUNCT_2.th5 hf hQne hpiP
    have hqQ : FUNCT_1.apply q i ∈ Q := hq.2 _ ((FUNCT_1.def3 hq.1.1.2).mpr ⟨i, hdompq ▸ hip, rfl⟩)
    exact lm3 hQ hxf hfQ hxq hqQ
  · intro heq g hg
    obtain ⟨hgfun, hgdom, hgapp⟩ := (mem_product_iff hp.1.1).mp hg
    rw [← heq]
    refine (mem_product_iff hcomp_fun).mpr ⟨hgfun, hgdom.trans hdom_comp.symm, fun i hi => ?_⟩
    have hip : i ∈ RELAT_1.dom p := hdom_comp ▸ hi
    rw [FUNCT_1.th12 hp.1.1.2 hf.1.1.2 hi]
    have hpiP : FUNCT_1.apply p i ∈ P := hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨i, hip, rfl⟩)
    exact hfsub _ hpiP _ (hgapp i hip)

/-- `PUA2MSS1:6` — if `rng f ⊆ union P`, there exists `p` with `dom p = dom f`, `rng p ⊆ P`, and `f ∈ product p`. -/
theorem th6 {P f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hrng : RELAT_1.rng f ⊆ TARSKI.union P) :
    ∃ p, FUNCT_1.isFunction p ∧ RELAT_1.dom p = RELAT_1.dom f ∧ RELAT_1.rng p ⊆ P ∧ f ∈ CARD_3.product p := by
  have hchoice : ∀ x, x ∈ RELAT_1.dom f → ∃ a, FUNCT_1.apply f x ∈ a ∧ a ∈ P := fun x hx =>
    mem_Union_iff.mp (hrng _ ((FUNCT_1.def3 hf.2).mpr ⟨x, hx, rfl⟩))
  let p := PBOOLE.msLambda (RELAT_1.dom f) (fun x =>
    if hx : x ∈ RELAT_1.dom f then Classical.choose (hchoice x hx) else ∅)
  have hpfun : FUNCT_1.isFunction p := (PBOOLE.msLambda_isManySortedSet _ _).1
  have hpdom : RELAT_1.dom p = RELAT_1.dom f := (PBOOLE.msLambda_isManySortedSet _ _).2
  have hprng : RELAT_1.rng p ⊆ P := fun a ha => by
    obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hpfun.2).mp ha
    have hxf : x ∈ RELAT_1.dom f := hpdom ▸ hxd
    rw [PBOOLE.msLambda_apply _ hxf, dite_eq_left hxf]
    exact (Classical.choose_spec (hchoice x hxf)).2
  refine ⟨p, hpfun, hpdom, hprng, (mem_product_iff hpfun).mpr ⟨hf, hpdom.symm, fun x hxp => ?_⟩⟩
  have hxf : x ∈ RELAT_1.dom f := hpdom ▸ hxp
  rw [PBOOLE.msLambda_apply _ hxf, dite_eq_left hxf]
  exact (Classical.choose_spec (hchoice x hxf)).1

/-- `PUA2MSS1:7` — for a partition `P` of `X` and FinSequence `f` of `X`, there exists FinSequence `p` of `P` with `f ∈ product p`. -/
theorem th7 {X P f : TarskiSet.{u}} (hP : EQREL_1.isPartition X P)
    (hf : FINSEQ_1.isFinSequenceOf X f) :
    ∃ p, FINSEQ_1.isFinSequenceOf P p ∧ f ∈ CARD_3.product p := by
  obtain ⟨p, hpfun, hpdom, hprng, hfp⟩ := th6 hf.1.1 (hP.2.1.symm ▸ hf.2)
  exact ⟨p, ⟨lm1 hf.1 hpfun hpdom, hprng⟩, hfp⟩

/-- `PUA2MSS1:8` — product of partitions `P` of `X` and `Q` of `Y` is a partition of `[:X, Y:]`. -/
theorem th8 {X Y P Q : TarskiSet.{u}} (hP : EQREL_1.isPartition X P) (hQ : EQREL_1.isPartition Y Q) :
    EQREL_1.isPartition (ZFMISC_1.product X Y)
      (AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product X Y))
        (fun A => ∃ p q, p ∈ P ∧ q ∈ Q ∧ A = ZFMISC_1.product p q)) := by
  let PQ := AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product X Y))
    (fun A => ∃ p q, p ∈ P ∧ q ∈ Q ∧ A = ZFMISC_1.product p q)
  refine ⟨fun A hA => ((AXIOMS.sep_iff _ _ A).mp hA).1, ?_, ?_⟩
  · apply subset_antisymm
    · intro z hz
      obtain ⟨A, hzA, hAPQ⟩ := mem_Union_iff.mp hz
      exact (ZFMISC_1.def1 _ A).mp ((AXIOMS.sep_iff _ _ A).mp hAPQ).1 z hzA
    · intro z hz
      obtain ⟨x, y, hxX, hyY, rfl⟩ := (ZFMISC_1.def2 X Y z).mp hz
      obtain ⟨p, hxp, hpP⟩ := mem_Union_iff.mp (hP.2.1.symm ▸ hxX)
      obtain ⟨q, hyq, hqQ⟩ := mem_Union_iff.mp (hQ.2.1.symm ▸ hyY)
      have hsub : ZFMISC_1.product p q ⊆ ZFMISC_1.product X Y := fun w hw => by
        obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 p q w).mp hw
        exact ZFMISC_1.th87.mpr
          ⟨(ZFMISC_1.def1 X p).mp (hP.1 p hpP) u hu, (ZFMISC_1.def1 Y q).mp (hQ.1 q hqQ) v hv⟩
      exact mem_Union_iff.mpr ⟨ZFMISC_1.product p q, ZFMISC_1.th87.mpr ⟨hxp, hyq⟩,
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hsub, p, q, hpP, hqQ, rfl⟩⟩
  · intro A hA
    obtain ⟨_, p, q, hpP, hqQ, rfl⟩ := (AXIOMS.sep_iff _ _ A).mp hA
    obtain ⟨x, hxp⟩ := XBOOLE_0.th7 (hP.2.2 p hpP).1
    obtain ⟨y, hyq⟩ := XBOOLE_0.th7 (hQ.2.2 q hqQ).1
    refine ⟨fun h0 => mem_empty_false (h0 ▸ ZFMISC_1.th87.mpr ⟨hxp, hyq⟩), fun B hB => ?_⟩
    obtain ⟨_, p', q', hp'P, hq'Q, rfl⟩ := (AXIOMS.sep_iff _ _ B).mp hB
    by_cases hmiss : XBOOLE_0.misses (ZFMISC_1.product p q) (ZFMISC_1.product p' q')
    · exact Or.inr hmiss
    · left
      obtain ⟨w, hw⟩ := XBOOLE_0.th7 hmiss
      have ⟨hw1, hw2⟩ := mem_inter_iff.mp hw
      obtain ⟨u, v, hup, hvq, rfl⟩ := (ZFMISC_1.def2 p q w).mp hw1
      have ⟨hup', hvq'⟩ := ZFMISC_1.th87.mp hw2
      rw [lm3 hP hup hpP hup' hp'P, lm3 hQ hvq hqQ hvq' hq'Q]

/-- `PUA2MSS1:9` — `{product p : p ∈ P*}` is a partition of `X*`. -/
theorem th9 {X P : TarskiSet.{u}} (hP : EQREL_1.isPartition X P) :
    EQREL_1.isPartition (FINSEQ_1.finSeqs X)
      (AXIOMS.sep (ZFMISC_1.bool (FINSEQ_1.finSeqs X))
        (fun A => ∃ p, p ∈ FINSEQ_1.finSeqs P ∧ A = CARD_3.product p)) := by
  have hP0 : (∅ : TarskiSet.{u}) ∉ P := fun h0 => (hP.2.2 ∅ h0).1 rfl
  let PS := AXIOMS.sep (ZFMISC_1.bool (FINSEQ_1.finSeqs X))
    (fun A => ∃ p, p ∈ FINSEQ_1.finSeqs P ∧ A = CARD_3.product p)
  have hprod_sub : ∀ p, p ∈ FINSEQ_1.finSeqs P → CARD_3.product p ⊆ FINSEQ_1.finSeqs X := by
    intro p hp g hg
    have hpfs : FINSEQ_1.isFinSequenceOf P p := (FINSEQ_1.def11 P p).mp hp
    obtain ⟨hgfun, hgdom, hgapp⟩ := (mem_product_iff hpfs.1.1).mp hg
    have hgfs : FINSEQ_1.isFinSequence g := lm1 hpfs.1 hgfun hgdom
    have hgrng : RELAT_1.rng g ⊆ X := fun y hy => by
      obtain ⟨i, hid, rfl⟩ := (FUNCT_1.def3 hgfun.2).mp hy
      have hip : i ∈ RELAT_1.dom p := hgdom ▸ hid
      have hpiP : FUNCT_1.apply p i ∈ P := hpfs.2 _ ((FUNCT_1.def3 hpfs.1.1.2).mpr ⟨i, hip, rfl⟩)
      exact (ZFMISC_1.def1 X _).mp (hP.1 _ hpiP) _ (hgapp i hip)
    exact (FINSEQ_1.def11 X g).mpr ⟨hgfs, hgrng⟩
  refine ⟨fun A hA => ((AXIOMS.sep_iff _ _ A).mp hA).1, ?_, ?_⟩
  · apply subset_antisymm
    · intro g hg
      obtain ⟨A, hgA, hAPS⟩ := mem_Union_iff.mp hg
      exact (ZFMISC_1.def1 _ A).mp ((AXIOMS.sep_iff _ _ A).mp hAPS).1 g hgA
    · intro g hg
      have hgfs : FINSEQ_1.isFinSequenceOf X g := (FINSEQ_1.def11 X g).mp hg
      obtain ⟨p, hpfs, hgp⟩ := th7 hP hgfs
      have hpP : p ∈ FINSEQ_1.finSeqs P := (FINSEQ_1.def11 P p).mpr hpfs
      exact mem_Union_iff.mpr ⟨CARD_3.product p, hgp,
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (hprod_sub p hpP), p, hpP, rfl⟩⟩
  · intro A hA
    obtain ⟨_, p, hpP, rfl⟩ := (AXIOMS.sep_iff _ _ A).mp hA
    have hpfs : FINSEQ_1.isFinSequenceOf P p := (FINSEQ_1.def11 P p).mp hpP
    obtain ⟨g0, hg0⟩ := product_nonempty_of_nonempty hpfs.1.1 (finseq_of_nonEmptyElements_isNonEmpty hP0 hpfs)
    refine ⟨fun h0 => mem_empty_false (h0 ▸ hg0), fun B hB => ?_⟩
    obtain ⟨_, q, hqP, rfl⟩ := (AXIOMS.sep_iff _ _ B).mp hB
    have hqfs : FINSEQ_1.isFinSequenceOf P q := (FINSEQ_1.def11 P q).mp hqP
    by_cases hmiss : XBOOLE_0.misses (CARD_3.product p) (CARD_3.product q)
    · exact Or.inr hmiss
    · left
      obtain ⟨g, hg⟩ := XBOOLE_0.th7 hmiss
      have ⟨hgp, hgq⟩ := mem_inter_iff.mp hg
      obtain ⟨_, hdomp, happp⟩ := (mem_product_iff hpfs.1.1).mp hgp
      obtain ⟨_, hdomq, happq⟩ := (mem_product_iff hqfs.1.1).mp hgq
      have hdom : RELAT_1.dom p = RELAT_1.dom q := hdomp.symm.trans hdomq
      have hpq : p = q := FUNCT_1.th2 hpfs.1.1 hqfs.1.1 hdom fun i hi => by
        have hpiP : FUNCT_1.apply p i ∈ P := hpfs.2 _ ((FUNCT_1.def3 hpfs.1.1.2).mpr ⟨i, hi, rfl⟩)
        have hqiP : FUNCT_1.apply q i ∈ P := hqfs.2 _ ((FUNCT_1.def3 hqfs.1.1.2).mpr ⟨i, hdom ▸ hi, rfl⟩)
        exact lm3 hP (happp i hi) hpiP (happq i (hdom ▸ hi)) hqiP
      rw [hpq]

/-- `PUA2MSS1:10` — `{product p : p ∈ n-tuples_on P}` is a partition of `n-tuples_on X`. -/
theorem th10 {X n P : TarskiSet.{u}} (_hn : ORDINAL1.isNatural n) (hP : EQREL_1.isPartition X P) :
    EQREL_1.isPartition (FINSEQ_2.tuplesOn n X)
      (AXIOMS.sep (ZFMISC_1.bool (FINSEQ_2.tuplesOn n X))
        (fun A => ∃ p, p ∈ FINSEQ_2.tuplesOn n P ∧ A = CARD_3.product p)) := by
  have hP0 : (∅ : TarskiSet.{u}) ∉ P := fun h0 => (hP.2.2 ∅ h0).1 rfl
  let PS := AXIOMS.sep (ZFMISC_1.bool (FINSEQ_2.tuplesOn n X))
    (fun A => ∃ p, p ∈ FINSEQ_2.tuplesOn n P ∧ A = CARD_3.product p)
  have hprod_sub : ∀ p, p ∈ FINSEQ_2.tuplesOn n P → CARD_3.product p ⊆ FINSEQ_2.tuplesOn n X := by
    intro p hp g hg
    have ⟨hpfs, hplen⟩ := (FINSEQ_2.mem_tuplesOn_iff n P p).mp hp
    obtain ⟨hgfun, hgdom, hgapp⟩ := (mem_product_iff hpfs.1.1).mp hg
    have hgfs : FINSEQ_1.isFinSequence g := lm1 hpfs.1 hgfun hgdom
    have hglen : FINSEQ_1.len g = n := by
      rw [← hplen]
      exact FINSEQ_1.th6 (FINSEQ_1.len_isNatural hgfs) (FINSEQ_1.len_isNatural hpfs.1)
        ((FINSEQ_1.def3 hgfs).trans (hgdom.trans (FINSEQ_1.def3 hpfs.1).symm))
    have hgrng : RELAT_1.rng g ⊆ X := fun y hy => by
      obtain ⟨i, hid, rfl⟩ := (FUNCT_1.def3 hgfun.2).mp hy
      have hip : i ∈ RELAT_1.dom p := hgdom ▸ hid
      have hpiP : FUNCT_1.apply p i ∈ P := hpfs.2 _ ((FUNCT_1.def3 hpfs.1.1.2).mpr ⟨i, hip, rfl⟩)
      exact (ZFMISC_1.def1 X _).mp (hP.1 _ hpiP) _ (hgapp i hip)
    exact (FINSEQ_2.mem_tuplesOn_iff n X g).mpr ⟨⟨hgfs, hgrng⟩, hglen⟩
  refine ⟨fun A hA => ((AXIOMS.sep_iff _ _ A).mp hA).1, ?_, ?_⟩
  · apply subset_antisymm
    · intro g hg
      obtain ⟨A, hgA, hAPS⟩ := mem_Union_iff.mp hg
      exact (ZFMISC_1.def1 _ A).mp ((AXIOMS.sep_iff _ _ A).mp hAPS).1 g hgA
    · intro g hg
      have ⟨hgfs, hglen⟩ := (FINSEQ_2.mem_tuplesOn_iff n X g).mp hg
      obtain ⟨p, hpfs, hgp⟩ := th7 hP hgfs
      have hdomgp : RELAT_1.dom g = RELAT_1.dom p := ((mem_product_iff hpfs.1.1).mp hgp).2.1
      have hplen : FINSEQ_1.len p = n := by
        rw [← hglen]
        exact FINSEQ_1.th6 (FINSEQ_1.len_isNatural hpfs.1) (FINSEQ_1.len_isNatural hgfs.1)
          ((FINSEQ_1.def3 hpfs.1).trans (hdomgp.symm.trans (FINSEQ_1.def3 hgfs.1).symm))
      have hpT : p ∈ FINSEQ_2.tuplesOn n P := (FINSEQ_2.mem_tuplesOn_iff n P p).mpr ⟨hpfs, hplen⟩
      exact mem_Union_iff.mpr ⟨CARD_3.product p, hgp,
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (hprod_sub p hpT), p, hpT, rfl⟩⟩
  · intro A hA
    obtain ⟨_, p, hpT, rfl⟩ := (AXIOMS.sep_iff _ _ A).mp hA
    have hpfs := ((FINSEQ_2.mem_tuplesOn_iff n P p).mp hpT).1
    obtain ⟨g0, hg0⟩ := product_nonempty_of_nonempty hpfs.1.1 (finseq_of_nonEmptyElements_isNonEmpty hP0 hpfs)
    refine ⟨fun h0 => mem_empty_false (h0 ▸ hg0), fun B hB => ?_⟩
    obtain ⟨_, q, hqT, rfl⟩ := (AXIOMS.sep_iff _ _ B).mp hB
    have hqfs := ((FINSEQ_2.mem_tuplesOn_iff n P q).mp hqT).1
    by_cases hmiss : XBOOLE_0.misses (CARD_3.product p) (CARD_3.product q)
    · exact Or.inr hmiss
    · left
      obtain ⟨g, hg⟩ := XBOOLE_0.th7 hmiss
      have ⟨hgp, hgq⟩ := mem_inter_iff.mp hg
      obtain ⟨_, hdomp, happp⟩ := (mem_product_iff hpfs.1.1).mp hgp
      obtain ⟨_, hdomq, happq⟩ := (mem_product_iff hqfs.1.1).mp hgq
      have hdom : RELAT_1.dom p = RELAT_1.dom q := hdomp.symm.trans hdomq
      have hpq : p = q := FUNCT_1.th2 hpfs.1.1 hqfs.1.1 hdom fun i hi => by
        have hpiP : FUNCT_1.apply p i ∈ P := hpfs.2 _ ((FUNCT_1.def3 hpfs.1.1.2).mpr ⟨i, hi, rfl⟩)
        have hqiP : FUNCT_1.apply q i ∈ P := hqfs.2 _ ((FUNCT_1.def3 hqfs.1.1.2).mpr ⟨i, hdom ▸ hi, rfl⟩)
        exact lm3 hP (happp i hi) hpiP (happq i (hdom ▸ hi)) hqiP
      rw [hpq]

/-- `PUA2MSS1:11` — restriction of a partition `P` of `X` to `Y ⊆ X` is a partition of `Y`. -/
theorem th11 {X Y P : TarskiSet.{u}} (hYX : Y ⊆ X) (hP : EQREL_1.isPartition X P) :
    EQREL_1.isPartition Y
      (AXIOMS.sep (ZFMISC_1.bool Y)
        (fun A => ∃ a, a ∈ P ∧ ¬ XBOOLE_0.misses a Y ∧ A = a ∩ Y)) := by
  let PY := AXIOMS.sep (ZFMISC_1.bool Y)
    (fun A => ∃ a, a ∈ P ∧ ¬ XBOOLE_0.misses a Y ∧ A = a ∩ Y)
  refine ⟨fun A hA => ((AXIOMS.sep_iff _ _ A).mp hA).1, ?_, ?_⟩
  · apply subset_antisymm
    · intro y hy
      obtain ⟨A, hyA, hAPY⟩ := mem_Union_iff.mp hy
      exact (ZFMISC_1.def1 Y A).mp ((AXIOMS.sep_iff _ _ A).mp hAPY).1 y hyA
    · intro y hy
      obtain ⟨a, hya, haP⟩ := mem_Union_iff.mp (hP.2.1.symm ▸ hYX y hy)
      have hmeets : ¬ XBOOLE_0.misses a Y := fun h0 => mem_empty_false (h0 ▸ mem_inter_iff.mpr ⟨hya, hy⟩)
      exact mem_Union_iff.mpr ⟨a ∩ Y, mem_inter_iff.mpr ⟨hya, hy⟩,
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 Y _).mpr (fun _ h => (mem_inter_iff.mp h).2), a, haP, hmeets, rfl⟩⟩
  · intro A hA
    obtain ⟨_, a, haP, hmeets, rfl⟩ := (AXIOMS.sep_iff _ _ A).mp hA
    refine ⟨hmeets, fun B hB => ?_⟩
    obtain ⟨_, b, hbP, _, rfl⟩ := (AXIOMS.sep_iff _ _ B).mp hB
    by_cases hm : XBOOLE_0.misses (a ∩ Y) (b ∩ Y)
    · exact Or.inr hm
    · left
      obtain ⟨y, hy⟩ := XBOOLE_0.th7 hm
      have ⟨hy1, hy2⟩ := mem_inter_iff.mp hy
      rw [lm3 hP (mem_inter_iff.mp hy1).1 haP (mem_inter_iff.mp hy2).1 hbP]

/-- `PUA2MSS1:12` — `{f | a : a ∈ P}` is a partition of `f` for any partition `P` of `dom f`. -/
theorem th12 {f P : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hP : EQREL_1.isPartition (RELAT_1.dom f) P) :
    EQREL_1.isPartition f
      (AXIOMS.sep (ZFMISC_1.bool f) (fun A => ∃ a, a ∈ P ∧ A = RELAT_1.restrict f a)) := by
  let Pf := AXIOMS.sep (ZFMISC_1.bool f) (fun A => ∃ a, a ∈ P ∧ A = RELAT_1.restrict f a)
  refine ⟨fun A hA => ((AXIOMS.sep_iff _ _ A).mp hA).1, ?_, ?_⟩
  · apply subset_antisymm
    · intro p hp
      obtain ⟨A, hpA, hAPf⟩ := mem_Union_iff.mp hp
      exact (ZFMISC_1.def1 f A).mp ((AXIOMS.sep_iff _ _ A).mp hAPf).1 p hpA
    · intro p hp
      obtain ⟨x, y, rfl⟩ := hf.1 p hp
      have hxdom : x ∈ RELAT_1.dom f := (RELAT_1.dom_iff f x).mpr ⟨y, hp⟩
      obtain ⟨a, hxa, haP⟩ := mem_Union_iff.mp (hP.2.1.symm ▸ hxdom)
      have hres_sub : RELAT_1.restrict f a ⊆ f := fun q hq => by
        obtain ⟨u, v, rfl⟩ := RELAT_1.restrict_isRelation f a q hq
        exact ((RELAT_1.def11 f a u v).mp hq).2
      exact mem_Union_iff.mpr ⟨RELAT_1.restrict f a,
        (RELAT_1.def11 f a x y).mpr ⟨hxa, hp⟩,
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 f _).mpr hres_sub, a, haP, rfl⟩⟩
  · intro A hA
    obtain ⟨_, a, haP, rfl⟩ := (AXIOMS.sep_iff _ _ A).mp hA
    obtain ⟨x, hxa⟩ := XBOOLE_0.th7 (hP.2.2 a haP).1
    have hxdom : x ∈ RELAT_1.dom f := (ZFMISC_1.def1 _ a).mp (hP.1 a haP) x hxa
    obtain ⟨y, hxy⟩ := (RELAT_1.dom_iff f x).mp hxdom
    refine ⟨fun h0 => mem_empty_false (h0 ▸ (RELAT_1.def11 f a x y).mpr ⟨hxa, hxy⟩), fun B hB => ?_⟩
    obtain ⟨_, b, hbP, rfl⟩ := (AXIOMS.sep_iff _ _ B).mp hB
    by_cases hm : XBOOLE_0.misses (RELAT_1.restrict f a) (RELAT_1.restrict f b)
    · exact Or.inr hm
    · left
      obtain ⟨p, hp⟩ := XBOOLE_0.th7 hm
      have ⟨hp1, hp2⟩ := mem_inter_iff.mp hp
      obtain ⟨u, v, rfl⟩ := RELAT_1.restrict_isRelation f a p hp1
      have hua : u ∈ a := ((RELAT_1.def11 f a u v).mp hp1).1
      have hub : u ∈ b := ((RELAT_1.def11 f b u v).mp hp2).1
      rw [lm3 hP hua haP hub hbP]

/-- `PUA2MSS1:13` — for any FinSequence `p` of `SmallestPartition X`, `∃ q` FinSequence of `X` with `product p = {q}`. -/
theorem th13 {X p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf (EQREL_1.SmallestPartition X) p) :
    ∃ q, FINSEQ_1.isFinSequenceOf X q ∧ CARD_3.product p = TARSKI.singleton q := by
  have hSP : EQREL_1.isPartition X (EQREL_1.SmallestPartition X) := EQREL_1.th33 (EQREL_1.th3 X)
  have hSP0 : (∅ : TarskiSet.{u}) ∉ EQREL_1.SmallestPartition X := fun h0 => (hSP.2.2 ∅ h0).1 rfl
  obtain ⟨q, hqp⟩ := product_nonempty_of_nonempty hp.1.1 (finseq_of_nonEmptyElements_isNonEmpty hSP0 hp)
  obtain ⟨hqfun, hqdom, hqapp⟩ := (mem_product_iff hp.1.1).mp hqp
  have hqfs : FINSEQ_1.isFinSequence q := lm1 hp.1 hqfun hqdom
  have hqrng : RELAT_1.rng q ⊆ X := fun y hy => by
    obtain ⟨i, hid, rfl⟩ := (FUNCT_1.def3 hqfun.2).mp hy
    have hip : i ∈ RELAT_1.dom p := hqdom ▸ hid
    have hpi : FUNCT_1.apply p i ∈ EQREL_1.SmallestPartition X := hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨i, hip, rfl⟩)
    exact (ZFMISC_1.def1 X _).mp (hSP.1 _ hpi) _ (hqapp i hip)
  refine ⟨q, ⟨hqfs, hqrng⟩, subset_antisymm ?_ (fun g hg => by rw [mem_singleton_iff.mp hg]; exact hqp)⟩
  intro g hg
  obtain ⟨hgfun, hgdom, hgapp⟩ := (mem_product_iff hp.1.1).mp hg
  refine mem_singleton_iff.mpr (FUNCT_1.th2 hgfun hqfun (hgdom.trans hqdom.symm) fun i hi => ?_)
  have hip : i ∈ RELAT_1.dom p := hgdom ▸ hi
  have hpi : FUNCT_1.apply p i ∈ EQREL_1.SmallestPartition X := hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨i, hip, rfl⟩)
  obtain ⟨x, _, hpi_eq⟩ := (EQREL_1.def3 (EQREL_1.th3 X)).mp hpi
  have h1 : FUNCT_1.apply g i ∈ EQREL_1.Class (RELAT_1.id X) x := hpi_eq ▸ hgapp i hip
  have h2 : FUNCT_1.apply q i ∈ EQREL_1.Class (RELAT_1.id X) x := hpi_eq ▸ hqapp i hip
  obtain ⟨a1, ha1p, ha1s⟩ := (RELAT_1.def13 (RELAT_1.id X) (TARSKI.singleton x) _).mp h1
  obtain ⟨a2, ha2p, ha2s⟩ := (RELAT_1.def13 (RELAT_1.id X) (TARSKI.singleton x) _).mp h2
  have heq1 : a1 = FUNCT_1.apply g i := ((RELAT_1.def10 X a1 _).mp ha1p).2
  have heq2 : a2 = FUNCT_1.apply q i := ((RELAT_1.def10 X a2 _).mp ha2p).2
  rw [← heq1, ← heq2, mem_singleton_iff.mp ha1s, mem_singleton_iff.mp ha2s]

/-- `PUA2MSS1:def 2` — Mode `IndexedPartition of X`. -/
def isIndexedPartition (X P : TarskiSet.{u}) : Prop :=
  FUNCT_1.isFunction P ∧ EQREL_1.isPartition X (RELAT_1.rng P) ∧ FUNCT_1.isOneToOne P

/-- Registration: every `IndexedPartition of X` is non-empty (`∅ ∉ rng P`), and if `X ≠ ∅` then `P ≠ ∅`. -/
theorem isIndexedPartition_nonempty_vals {X P : TarskiSet.{u}} (hP : isIndexedPartition X P) :
    (∅ : TarskiSet.{u}) ∉ RELAT_1.rng P :=
  fun h0 => (hP.2.1.2.2 ∅ h0).1 rfl

theorem isIndexedPartition_nonempty {X P : TarskiSet.{u}} (hXne : X ≠ ∅) (hP : isIndexedPartition X P) :
    P ≠ ∅ := by
  intro h0
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hXne
  obtain ⟨a, _, ha⟩ := mem_Union_iff.mp (hP.2.1.2.1.symm ▸ hx)
  obtain ⟨i, hip⟩ := (RELAT_1.rng_iff P a).mp ha
  exact mem_empty_false (h0 ▸ hip)

theorem id_isIndexedPartition {X P : TarskiSet.{u}} (hP : EQREL_1.isPartition X P) :
    isIndexedPartition X (RELAT_1.id P) :=
  ⟨FUNCT_1.id_isFunction P, by rw [RELAT_1.id_rng]; exact hP, FUNCT_1.id_isOneToOne P⟩

/-- `PUA2MSS1:def 3` — `P-index_of x`: the unique `i ∈ dom P` with `x ∈ P.i`. -/
noncomputable def indexOf (P x : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : ∃ i, i ∈ RELAT_1.dom P ∧ x ∈ FUNCT_1.apply P i then Classical.choose h else ∅

theorem def3 {X P x : TarskiSet.{u}} (hP : isIndexedPartition X P) (hx : x ∈ X) :
    indexOf P x ∈ RELAT_1.dom P ∧ x ∈ FUNCT_1.apply P (indexOf P x) := by
  have hex : ∃ i, i ∈ RELAT_1.dom P ∧ x ∈ FUNCT_1.apply P i := by
    obtain ⟨a, hxa, ha⟩ := mem_Union_iff.mp (hP.2.1.2.1.symm ▸ hx)
    obtain ⟨i, hid, rfl⟩ := (FUNCT_1.def3 hP.1.2).mp ha
    exact ⟨i, hid, hxa⟩
  unfold indexOf
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem indexOf_uniq {X P x i : TarskiSet.{u}} (hP : isIndexedPartition X P)
    (hi : i ∈ RELAT_1.dom P) (hxi : x ∈ FUNCT_1.apply P i) :
    i = indexOf P x := by
  have hxX : x ∈ X := by
    have hPi : FUNCT_1.apply P i ∈ RELAT_1.rng P := (FUNCT_1.def3 hP.1.2).mpr ⟨i, hi, rfl⟩
    exact hP.2.1.2.1 ▸ mem_Union_iff.mpr ⟨_, hxi, hPi⟩
  have ⟨hj, hxj⟩ := def3 hP hxX
  have heq : FUNCT_1.apply P i = FUNCT_1.apply P (indexOf P x) :=
    lm3 hP.2.1 hxi ((FUNCT_1.def3 hP.1.2).mpr ⟨i, hi, rfl⟩)
      hxj ((FUNCT_1.def3 hP.1.2).mpr ⟨indexOf P x, hj, rfl⟩)
  exact hP.2.2 i (indexOf P x) hi hj heq

/-- `PUA2MSS1:14` — non-empty function `P` with `Union P = X` and pairwise disjoint values is an `IndexedPartition of X`. -/
theorem th14 {X P : TarskiSet.{u}} (hPfun : FUNCT_1.isFunction P)
    (hPne : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng P)
    (hU : CARD_3.Union P = X)
    (hdisj : ∀ x y, x ∈ RELAT_1.dom P → y ∈ RELAT_1.dom P → x ≠ y →
      XBOOLE_0.misses (FUNCT_1.apply P x) (FUNCT_1.apply P y)) :
    isIndexedPartition X P := by
  refine ⟨hPfun, ⟨?_, hU, ?_⟩, ?_⟩
  · intro A hA
    refine (ZFMISC_1.def1 X A).mpr fun z hz => ?_
    rw [← hU, CARD_3.def4]
    exact mem_Union_iff.mpr ⟨A, hz, hA⟩
  · intro A hA
    refine ⟨fun h0 => hPne (h0 ▸ hA), fun B hB => ?_⟩
    obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hPfun.2).mp hA
    obtain ⟨y, hyd, rfl⟩ := (FUNCT_1.def3 hPfun.2).mp hB
    by_cases hxy : x = y
    · rw [hxy]; exact Or.inl rfl
    · exact Or.inr (hdisj x y hxd hyd hxy)
  · refine  fun x y hxd hyd hval => ?_
    apply Classical.byContradiction; intro hxy
    have hm := hdisj x y hxd hyd hxy
    rw [hval] at hm
    have hyne : FUNCT_1.apply P y ≠ ∅ := fun h0 => hPne ((FUNCT_1.def3 hPfun.2).mpr ⟨y, hyd, h0.symm⟩)
    obtain ⟨z, hz⟩ := XBOOLE_0.th7 hyne
    exact mem_empty_false (hm ▸ mem_inter_iff.mpr ⟨hz, hz⟩)

/-- `PUA2MSS1:15` — one-to-one surjection `f : X → P` onto a partition `P` of `Y` is an `IndexedPartition of Y`. -/
theorem th15 {X Y P f : TarskiSet.{u}} (hP : EQREL_1.isPartition Y P)
    (hf : FUNCT_2.isFunctionOf f X P) (hsurj : P ⊆ RELAT_1.rng f) (hinj : FUNCT_1.isOneToOne f) :
    isIndexedPartition Y f := by
  have hrng_eq : RELAT_1.rng f = P := subset_antisymm
    (fun y hy => by obtain ⟨x, hpair⟩ := (RELAT_1.rng_iff f y).mp hy; exact (ZFMISC_1.th87.mp (hf.1.2 _ hpair)).2)
    hsurj
  exact ⟨hf.1.1, hrng_eq.symm ▸ hP, hinj⟩


-- ============================================================================
-- Relations generated by operations of partial algebra
-- ============================================================================

private theorem isOperation_isPartFunc {A : UNIALG_1.UAStr.{u}} {f : TarskiSet.{u}}
    (hf : f ∈ RELAT_1.rng A.charact) :
    FUNCT_1.isFunction f ∧ RELAT_1.dom f ⊆ FINSEQ_1.finSeqs A.carrier ∧ RELAT_1.rng f ⊆ A.carrier := by
  have hmem : f ∈ PARTFUN1.PFuncs (FINSEQ_1.finSeqs A.carrier) A.carrier :=
    A.charact_isPFuncFinSequence.2 f hf
  obtain ⟨g, hgfun, rfl, hdom, hrng⟩ := (PARTFUN1.def3 (FINSEQ_1.finSeqs A.carrier) A.carrier f).mp hmem
  exact ⟨hgfun, hdom, hrng⟩

private theorem isOperation_rng_sub {A : UNIALG_1.UAStr.{u}} {f : TarskiSet.{u}}
    (hf : f ∈ RELAT_1.rng A.charact) :
    RELAT_1.rng f ⊆ A.carrier :=
  (isOperation_isPartFunc hf).2.2

private theorem isOperation_isFunction {A : UNIALG_1.UAStr.{u}} {f : TarskiSet.{u}}
    (hf : f ∈ RELAT_1.rng A.charact) :
    FUNCT_1.isFunction f :=
  (isOperation_isPartFunc hf).1

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  ORDINAL1.empty_isNatural

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply subset_antisymm
    · intro x hx; rw [ORDINAL1.succ]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx)
    · intro x hx; rw [ORDINAL1.succ] at hx; rcases (XBOOLE_0.def3 _ _ _).mp hx with h0 | h1
      · exact False.elim (mem_empty_false h0)
      · exact h1
  rw [h]
  exact ORDINAL1.succ_isNatural zero_isNatural

private theorem nat_mem_omega {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n ∈ ORDINAL1.omega :=
  (ORDINAL1.def12 n).mp hn

private theorem nat_add_zero {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XCMPLX_0.add n (∅ : TarskiSet.{u}) = n := by
  have hnr : n ∈ NUMBERS.REAL := NUMBERS.NAT_sub_REAL n (nat_mem_omega hn)
  have h0r : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := NUMBERS.NAT_sub_REAL ∅ (nat_mem_omega zero_isNatural)
  rw [XCMPLX_0.add_real hnr h0r]
  exact ARYTM_0.th11 hnr h0r rfl

private theorem nat_zero_add {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XCMPLX_0.add (∅ : TarskiSet.{u}) n = n := by
  have hnr : n ∈ NUMBERS.REAL := NUMBERS.NAT_sub_REAL n (nat_mem_omega hn)
  have h0r : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := NUMBERS.NAT_sub_REAL ∅ (nat_mem_omega zero_isNatural)
  rw [XCMPLX_0.add_comm (NUMBERS.th11 _ h0r) (NUMBERS.th11 _ hnr)]
  exact nat_add_zero hn

private theorem nat_add_assoc {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c) :
    XCMPLX_0.add (XCMPLX_0.add a b) c = XCMPLX_0.add a (XCMPLX_0.add b c) :=
  (XCMPLX_1.th1
    (NUMBERS.th11 _ (NUMBERS.NAT_sub_REAL a (nat_mem_omega ha)))
    (NUMBERS.th11 _ (NUMBERS.NAT_sub_REAL b (nat_mem_omega hb)))
    (NUMBERS.th11 _ (NUMBERS.NAT_sub_REAL c (nat_mem_omega hc)))).symm

/-- `PUA2MSS1:sch IndRelationEx` — existence of an inductively defined sequence of relations. -/
theorem sch_IndRelationEx {A B i R0 : TarskiSet.{u}}
    (hi : i ∈ ORDINAL1.omega)
    (hR0 : RELSET_1.isRelationOf R0 A B)
    (RR : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hRR : ∀ R k, RELSET_1.isRelationOf R A B → k ∈ ORDINAL1.omega →
      RELSET_1.isRelationOf (RR R k) A B) :
    ∃ R F, RELSET_1.isRelationOf R A B ∧ PBOOLE.isManySortedSet ORDINAL1.omega F ∧
      R = FUNCT_1.apply F i ∧ FUNCT_1.apply F (∅ : TarskiSet.{u}) = R0 ∧
      ∀ k Rk, k ∈ ORDINAL1.omega → RELSET_1.isRelationOf Rk A B →
        Rk = FUNCT_1.apply F k →
        FUNCT_1.apply F (XCMPLX_0.add k FUNCT_3.one) = RR Rk k := by
  obtain ⟨F, hFfun, hFdom, hF0, hFstep⟩ := NAT_1.sch_LambdaRecEx R0 (fun n fn => RR fn n)
  have hFms : PBOOLE.isManySortedSet ORDINAL1.omega F := ⟨hFfun, hFdom⟩
  have hFrel : ∀ k, k ∈ ORDINAL1.omega → RELSET_1.isRelationOf (FUNCT_1.apply F k) A B := by
    apply NAT_1.sch_Ind (fun k => RELSET_1.isRelationOf (FUNCT_1.apply F k) A B)
    · rw [hF0]; exact hR0
    · intro k hk ih
      rw [hFstep k hk]
      exact hRR _ k ih (nat_mem_omega hk)
  refine ⟨FUNCT_1.apply F i, F, hFrel i hi, hFms, rfl, hF0, ?_⟩
  intro k Rk hk _ hRk
  rw [hFstep k ((ORDINAL1.def12 k).mpr hk), hRk]

/-- `PUA2MSS1:sch RelationUniq` — uniqueness of a relation characterized by a predicate on `A × B`. -/
theorem sch_RelationUniq {A B : TarskiSet.{u}} (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    {R1 R2 : TarskiSet.{u}}
    (hR1 : RELSET_1.isRelationOf R1 A B) (hR2 : RELSET_1.isRelationOf R2 A B)
    (h1 : ∀ x y, x ∈ A → y ∈ B → (TARSKI.pair x y ∈ R1 ↔ P x y))
    (h2 : ∀ x y, x ∈ A → y ∈ B → (TARSKI.pair x y ∈ R2 ↔ P x y)) :
    R1 = R2 := by
  apply subset_antisymm
  · intro z hz
    have hzAB := hR1 z hz
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 A B z).mp hzAB
    exact (h2 x y hx hy).mpr ((h1 x y hx hy).mp hz)
  · intro z hz
    have hzAB := hR2 z hz
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 A B z).mp hzAB
    exact (h1 x y hx hy).mpr ((h2 x y hx hy).mp hz)

/-- `PUA2MSS1:sch IndRelationUniq` — uniqueness of an inductively defined relation at index `i`. -/
theorem sch_IndRelationUniq {A B i R0 : TarskiSet.{u}}
    (hi : i ∈ ORDINAL1.omega)
    (hR0 : RELSET_1.isRelationOf R0 A B)
    (RR : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hRR : ∀ R k, RELSET_1.isRelationOf R A B → k ∈ ORDINAL1.omega →
      RELSET_1.isRelationOf (RR R k) A B)
    {R1 R2 : TarskiSet.{u}}
    (h1 : ∃ F, PBOOLE.isManySortedSet ORDINAL1.omega F ∧ R1 = FUNCT_1.apply F i ∧
      FUNCT_1.apply F (∅ : TarskiSet.{u}) = R0 ∧
      ∀ k Rk, k ∈ ORDINAL1.omega → RELSET_1.isRelationOf Rk A B →
        Rk = FUNCT_1.apply F k → FUNCT_1.apply F (XCMPLX_0.add k FUNCT_3.one) = RR Rk k)
    (h2 : ∃ F, PBOOLE.isManySortedSet ORDINAL1.omega F ∧ R2 = FUNCT_1.apply F i ∧
      FUNCT_1.apply F (∅ : TarskiSet.{u}) = R0 ∧
      ∀ k Rk, k ∈ ORDINAL1.omega → RELSET_1.isRelationOf Rk A B →
        Rk = FUNCT_1.apply F k → FUNCT_1.apply F (XCMPLX_0.add k FUNCT_3.one) = RR Rk k) :
    R1 = R2 := by
  obtain ⟨F1, _, hR1eq, hF10, hF1step⟩ := h1
  obtain ⟨F2, _, hR2eq, hF20, hF2step⟩ := h2
  have hEq : ∀ k, k ∈ ORDINAL1.omega →
      FUNCT_1.apply F1 k = FUNCT_1.apply F2 k ∧ RELSET_1.isRelationOf (FUNCT_1.apply F1 k) A B := by
    apply NAT_1.sch_Ind (fun k =>
      FUNCT_1.apply F1 k = FUNCT_1.apply F2 k ∧ RELSET_1.isRelationOf (FUNCT_1.apply F1 k) A B)
    · exact ⟨hF10.trans hF20.symm, hF10.symm ▸ hR0⟩
    · intro k hk ⟨heq, hrel⟩
      have hkom : k ∈ ORDINAL1.omega := nat_mem_omega hk
      have hs1 := hF1step k (FUNCT_1.apply F1 k) hkom hrel rfl
      have hs2 := hF2step k (FUNCT_1.apply F1 k) hkom hrel heq
      exact ⟨hs1.trans hs2.symm, hs1 ▸ hRR _ k hrel hkom⟩
  rw [hR1eq, hR2eq]
  exact (hEq i hi).1

/-- `PUA2MSS1:def 4` — `DomRel A`: pairs `[x, y]` in `A × A` interchangeable in every operation's domain. -/
noncomputable def DomRel (A : UNIALG_1.UAStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product A.carrier A.carrier) (fun z =>
    ∃ x y, x ∈ A.carrier ∧ y ∈ A.carrier ∧ z = TARSKI.pair x y ∧
      ∀ f, f ∈ RELAT_1.rng A.charact →
        ∀ p q, FINSEQ_1.isFinSequence p → FINSEQ_1.isFinSequence q →
          (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)) q ∈ RELAT_1.dom f ↔
           FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq y)) q ∈ RELAT_1.dom f))

theorem DomRel_isRelationOf (A : UNIALG_1.UAStr.{u}) :
    RELSET_1.isRelationOf (DomRel A) A.carrier A.carrier :=
  fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).1

/-- `PUA2MSS1:def 4` characterization. -/
theorem def4 (A : UNIALG_1.UAStr.{u}) {x y : TarskiSet.{u}}
    (hx : x ∈ A.carrier) (hy : y ∈ A.carrier) :
    TARSKI.pair x y ∈ DomRel A ↔
      ∀ f, f ∈ RELAT_1.rng A.charact →
        ∀ p q, FINSEQ_1.isFinSequence p → FINSEQ_1.isFinSequence q →
          (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)) q ∈ RELAT_1.dom f ↔
           FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq y)) q ∈ RELAT_1.dom f) := by
  constructor
  · intro h
    obtain ⟨_, x', y', _, _, hpair, hcond⟩ := (AXIOMS.sep_iff _ _ _).mp h
    have ⟨hx', hy'⟩ := XTUPLE_0.th1 hpair
    subst hx'; subst hy'
    exact hcond
  · intro hcond
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hy⟩, x, y, hx, hy, rfl, hcond⟩

/-- Cluster registration: `DomRel A` is total, symmetric, and transitive (an equivalence relation on `A.carrier`). -/
theorem DomRel_isEquivalenceRelation (A : UNIALG_1.UAStr.{u}) :
    EQREL_1.isEquivalenceRelation A.carrier (DomRel A) := by
  have hrel : RELSET_1.isRelationOf (DomRel A) A.carrier A.carrier := DomRel_isRelationOf A
  have hrefl : RELAT_2.isReflexiveIn (DomRel A) A.carrier := by
    intro x hx
    exact (def4 A hx hx).mpr (fun _ _ _ _ _ _ => Iff.rfl)
  have hdom : RELAT_1.dom (DomRel A) = A.carrier := (ORDERS_1.th13 hrel hrefl).1
  have hfld : RELAT_1.field (DomRel A) = A.carrier := (ORDERS_1.th13 hrel hrefl).2
  have hsym : RELAT_2.isSymmetric (DomRel A) := by
    unfold RELAT_2.isSymmetric; rw [hfld]
    intro x y hx hy hxy
    have hc := (def4 A hx hy).mp hxy
    exact (def4 A hy hx).mpr (fun f hf p q hp hq => (hc f hf p q hp hq).symm)
  have htr : RELAT_2.isTransitive (DomRel A) := by
    unfold RELAT_2.isTransitive; rw [hfld]
    intro x y z hx hy hz hxy hyz
    have hc1 := (def4 A hx hy).mp hxy
    have hc2 := (def4 A hy hz).mp hyz
    exact (def4 A hx hz).mpr (fun f hf p q hp hq => (hc1 f hf p q hp hq).trans (hc2 f hf p q hp hq))
  exact ⟨hrel, hdom, hsym, htr⟩

/-- `PUA2MSS1:def 5` — `R|^A`: one-step congruence refinement of relation `R` by operations of `A`. -/
noncomputable def relStep (A : UNIALG_1.UAStr.{u}) (R : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product A.carrier A.carrier) (fun z =>
    ∃ x y, x ∈ A.carrier ∧ y ∈ A.carrier ∧ z = TARSKI.pair x y ∧
      TARSKI.pair x y ∈ R ∧
      ∀ f, f ∈ RELAT_1.rng A.charact →
        ∀ p q, FINSEQ_1.isFinSequence p → FINSEQ_1.isFinSequence q →
          FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)) q ∈ RELAT_1.dom f →
          FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq y)) q ∈ RELAT_1.dom f →
          TARSKI.pair
            (FUNCT_1.apply f (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)) q))
            (FUNCT_1.apply f (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq y)) q)) ∈ R)

theorem relStep_isRelationOf (A : UNIALG_1.UAStr.{u}) (R : TarskiSet.{u}) :
    RELSET_1.isRelationOf (relStep A R) A.carrier A.carrier :=
  fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).1

/-- `PUA2MSS1:def 5` characterization. -/
theorem def5 (A : UNIALG_1.UAStr.{u}) (R : TarskiSet.{u}) {x y : TarskiSet.{u}}
    (hx : x ∈ A.carrier) (hy : y ∈ A.carrier) :
    TARSKI.pair x y ∈ relStep A R ↔
      TARSKI.pair x y ∈ R ∧
      ∀ f, f ∈ RELAT_1.rng A.charact →
        ∀ p q, FINSEQ_1.isFinSequence p → FINSEQ_1.isFinSequence q →
          FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)) q ∈ RELAT_1.dom f →
          FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq y)) q ∈ RELAT_1.dom f →
          TARSKI.pair
            (FUNCT_1.apply f (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)) q))
            (FUNCT_1.apply f (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq y)) q)) ∈ R := by
  constructor
  · intro h
    obtain ⟨_, x', y', _, _, hpair, hR, hcond⟩ := (AXIOMS.sep_iff _ _ _).mp h
    have ⟨hx', hy'⟩ := XTUPLE_0.th1 hpair
    subst hx'; subst hy'
    exact ⟨hR, hcond⟩
  · intro ⟨hR, hcond⟩
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hy⟩, x, y, hx, hy, rfl, hR, hcond⟩

theorem relIter_ex (A : UNIALG_1.UAStr.{u}) {R i : TarskiSet.{u}}
    (hR : RELSET_1.isRelationOf R A.carrier A.carrier) (hi : i ∈ ORDINAL1.omega) :
    ∃ D, RELSET_1.isRelationOf D A.carrier A.carrier ∧
      ∃ F, PBOOLE.isManySortedSet ORDINAL1.omega F ∧ D = FUNCT_1.apply F i ∧
        FUNCT_1.apply F (∅ : TarskiSet.{u}) = R ∧
        ∀ k Rk, k ∈ ORDINAL1.omega → RELSET_1.isRelationOf Rk A.carrier A.carrier →
          Rk = FUNCT_1.apply F k →
          FUNCT_1.apply F (XCMPLX_0.add k FUNCT_3.one) = relStep A Rk := by
  obtain ⟨D, F, hDrel, hFms, hDeq, hF0, hFstep⟩ :=
    sch_IndRelationEx hi hR (fun Rk _ => relStep A Rk) (fun Rk _ _ _ => relStep_isRelationOf A Rk)
  exact ⟨D, hDrel, F, hFms, hDeq, hF0, hFstep⟩

/-- `PUA2MSS1:def 6` — `R|^(A, i)`: `i`-th iterate of `relStep A` starting from `R`. -/
noncomputable def relIter (A : UNIALG_1.UAStr.{u}) (R i : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : RELSET_1.isRelationOf R A.carrier A.carrier ∧ i ∈ ORDINAL1.omega then
    Classical.choose (relIter_ex A h.1 h.2)
  else
    ∅

theorem relIter_isRelationOf (A : UNIALG_1.UAStr.{u}) {R i : TarskiSet.{u}}
    (hR : RELSET_1.isRelationOf R A.carrier A.carrier) (hi : i ∈ ORDINAL1.omega) :
    RELSET_1.isRelationOf (relIter A R i) A.carrier A.carrier := by
  rw [relIter, dite_eq_left ⟨hR, hi⟩]
  exact (Classical.choose_spec (relIter_ex A hR hi)).1

/-- `PUA2MSS1:def 6` characterization. -/
theorem def6 (A : UNIALG_1.UAStr.{u}) {R i : TarskiSet.{u}}
    (hR : RELSET_1.isRelationOf R A.carrier A.carrier) (hi : i ∈ ORDINAL1.omega) :
    ∃ F, PBOOLE.isManySortedSet ORDINAL1.omega F ∧ relIter A R i = FUNCT_1.apply F i ∧
      FUNCT_1.apply F (∅ : TarskiSet.{u}) = R ∧
      ∀ k Rk, k ∈ ORDINAL1.omega → RELSET_1.isRelationOf Rk A.carrier A.carrier →
        Rk = FUNCT_1.apply F k →
        FUNCT_1.apply F (XCMPLX_0.add k FUNCT_3.one) = relStep A Rk := by
  rw [relIter, dite_eq_left ⟨hR, hi⟩]
  exact (Classical.choose_spec (relIter_ex A hR hi)).2

theorem relIter_uniq (A : UNIALG_1.UAStr.{u}) {R i D : TarskiSet.{u}}
    (hR : RELSET_1.isRelationOf R A.carrier A.carrier) (hi : i ∈ ORDINAL1.omega)
    (hD : ∃ F, PBOOLE.isManySortedSet ORDINAL1.omega F ∧ D = FUNCT_1.apply F i ∧
      FUNCT_1.apply F (∅ : TarskiSet.{u}) = R ∧
      ∀ k Rk, k ∈ ORDINAL1.omega → RELSET_1.isRelationOf Rk A.carrier A.carrier →
        Rk = FUNCT_1.apply F k →
        FUNCT_1.apply F (XCMPLX_0.add k FUNCT_3.one) = relStep A Rk) :
    D = relIter A R i :=
  sch_IndRelationUniq hi hR (fun Rk _ => relStep A Rk) (fun Rk _ _ _ => relStep_isRelationOf A Rk)
    hD (def6 A hR hi)

/-- `PUA2MSS1:16` — `R|^(A, 0) = R` and `R|^(A, 1) = R|^A`. -/
theorem th16 (A : UNIALG_1.UAStr.{u}) {R : TarskiSet.{u}}
    (hR : RELSET_1.isRelationOf R A.carrier A.carrier) :
    relIter A R (∅ : TarskiSet.{u}) = R ∧ relIter A R FUNCT_3.one = relStep A R := by
  have h0om : (∅ : TarskiSet.{u}) ∈ ORDINAL1.omega := nat_mem_omega zero_isNatural
  have h1om : FUNCT_3.one ∈ ORDINAL1.omega := nat_mem_omega one_isNatural
  obtain ⟨F, hFms, hR0eq, hF0, hFstep⟩ := def6 A hR h0om
  have h0 : relIter A R (∅ : TarskiSet.{u}) = R := hR0eq.trans hF0
  have hF1 : FUNCT_1.apply F FUNCT_3.one = relStep A R := by
    have hs := hFstep ∅ R h0om hR hF0.symm
    rwa [nat_zero_add one_isNatural] at hs
  have h1 : relIter A R FUNCT_3.one = relStep A R :=
    (relIter_uniq A hR h1om ⟨F, hFms, hF1.symm, hF0, hFstep⟩).symm
  exact ⟨h0, h1⟩

/-- `PUA2MSS1:17` — `R|^(A, i + 1) = R|^(A, i)|^A`. -/
theorem th17 (A : UNIALG_1.UAStr.{u}) {R i : TarskiSet.{u}}
    (hR : RELSET_1.isRelationOf R A.carrier A.carrier) (hi : i ∈ ORDINAL1.omega) :
    relIter A R (XCMPLX_0.add i FUNCT_3.one) = relStep A (relIter A R i) := by
  have hiN : ORDINAL1.isNatural i := (ORDINAL1.def12 i).mpr hi
  have hi1om : XCMPLX_0.add i FUNCT_3.one ∈ ORDINAL1.omega :=
    nat_mem_omega (NAT_1.add_isNatural hiN one_isNatural)
  obtain ⟨F, hFms, hRieq, hF0, hFstep⟩ := def6 A hR hi
  have hFi1 : FUNCT_1.apply F (XCMPLX_0.add i FUNCT_3.one) = relStep A (relIter A R i) :=
    hFstep i (relIter A R i) hi (relIter_isRelationOf A hR hi) hRieq
  exact (relIter_uniq A hR hi1om ⟨F, hFms, hFi1.symm, hF0, hFstep⟩).symm

/-- `PUA2MSS1:18` — `R|^(A, i + j) = (R|^(A, i))|^(A, j)`. -/
theorem th18 (A : UNIALG_1.UAStr.{u}) {R i j : TarskiSet.{u}}
    (hR : RELSET_1.isRelationOf R A.carrier A.carrier)
    (hi : i ∈ ORDINAL1.omega) (hj : j ∈ ORDINAL1.omega) :
    relIter A R (XCMPLX_0.add i j) = relIter A (relIter A R i) j := by
  have hiN : ORDINAL1.isNatural i := (ORDINAL1.def12 i).mpr hi
  have hRi : RELSET_1.isRelationOf (relIter A R i) A.carrier A.carrier := relIter_isRelationOf A hR hi
  revert j
  apply NAT_1.sch_Ind (fun j => relIter A R (XCMPLX_0.add i j) = relIter A (relIter A R i) j)
  · rw [nat_add_zero hiN, (th16 A hRi).1]
  · intro j hjN ih
    have hjom : j ∈ ORDINAL1.omega := nat_mem_omega hjN
    have hijom : XCMPLX_0.add i j ∈ ORDINAL1.omega := nat_mem_omega (NAT_1.add_isNatural hiN hjN)
    rw [← nat_add_assoc hiN hjN one_isNatural, th17 A hR hijom, ih, th17 A hRi hjom]

/-- `PUA2MSS1:19` — if `R` is an equivalence relation on `A` with `R ⊆ DomRel A`,
then `R|^A` is an equivalence relation on `A`. -/
theorem th19 (A : UNIALG_1.UAStr.{u}) {R : TarskiSet.{u}}
    (hR : EQREL_1.isEquivalenceRelation A.carrier R) (hsub : R ⊆ DomRel A) :
    EQREL_1.isEquivalenceRelation A.carrier (relStep A R) := by
  have hrel : RELSET_1.isRelationOf (relStep A R) A.carrier A.carrier := relStep_isRelationOf A R
  have hrefl : RELAT_2.isReflexiveIn (relStep A R) A.carrier := by
    intro x hx
    refine (def5 A R hx hx).mpr ⟨EQREL_1.th5 hR.1 hR.2.1 (EQREL_1.isEquivalenceRelation_isReflexive hR) hx, ?_⟩
    intro f hf p q _ _ hdom _
    have hval : FUNCT_1.apply f (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)) q) ∈ A.carrier :=
      isOperation_rng_sub hf _ ((FUNCT_1.def3 (isOperation_isFunction hf).2).mpr ⟨_, hdom, rfl⟩)
    exact EQREL_1.th5 hR.1 hR.2.1 (EQREL_1.isEquivalenceRelation_isReflexive hR) hval
  have hdom : RELAT_1.dom (relStep A R) = A.carrier := (ORDERS_1.th13 hrel hrefl).1
  have hfld : RELAT_1.field (relStep A R) = A.carrier := (ORDERS_1.th13 hrel hrefl).2
  have hsym : RELAT_2.isSymmetric (relStep A R) := by
    unfold RELAT_2.isSymmetric; rw [hfld]
    intro x y hx hy hxy
    obtain ⟨hRxy, hc⟩ := (def5 A R hx hy).mp hxy
    refine (def5 A R hy hx).mpr ⟨EQREL_1.th6 hR.1 hR.2.1 hR.2.2.1 hRxy, ?_⟩
    intro f hf p q hp hq hdomy hdomx
    exact EQREL_1.th6 hR.1 hR.2.1 hR.2.2.1 (hc f hf p q hp hq hdomx hdomy)
  have htr : RELAT_2.isTransitive (relStep A R) := by
    unfold RELAT_2.isTransitive; rw [hfld]
    intro x y z hx hy hz hxy hyz
    obtain ⟨hRxy, hc1⟩ := (def5 A R hx hy).mp hxy
    obtain ⟨hRyz, hc2⟩ := (def5 A R hy hz).mp hyz
    refine (def5 A R hx hz).mpr ⟨EQREL_1.th7 hR.1 hR.2.1 hR.2.2.2 hRxy hRyz, ?_⟩
    intro f hf p q hp hq hdomx hdomz
    have hdomy : FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq y)) q ∈ RELAT_1.dom f :=
      ((def4 A hx hy).mp (hsub _ hRxy) f hf p q hp hq).mp hdomx
    exact EQREL_1.th7 hR.1 hR.2.1 hR.2.2.2 (hc1 f hf p q hp hq hdomx hdomy) (hc2 f hf p q hp hq hdomy hdomz)
  exact ⟨hrel, hdom, hsym, htr⟩

/-- `PUA2MSS1:20` — `R|^A ⊆ R`. -/
theorem th20 (A : UNIALG_1.UAStr.{u}) (R : TarskiSet.{u}) :
    relStep A R ⊆ R := by
  intro z hz
  obtain ⟨_, x, y, _, _, rfl, hR, _⟩ := (AXIOMS.sep_iff _ _ _).mp hz
  exact hR

/-- `PUA2MSS1:21` — if `R` is an equivalence relation on `A` with `R ⊆ DomRel A`,
then `R|^(A, i)` is an equivalence relation on `A` for every `i ∈ NAT`. -/
theorem th21 (A : UNIALG_1.UAStr.{u}) {R i : TarskiSet.{u}}
    (hR : EQREL_1.isEquivalenceRelation A.carrier R) (hsub : R ⊆ DomRel A)
    (hi : i ∈ ORDINAL1.omega) :
    EQREL_1.isEquivalenceRelation A.carrier (relIter A R i) := by
  have hboth : ∀ k, k ∈ ORDINAL1.omega →
      relIter A R k ⊆ DomRel A ∧ EQREL_1.isEquivalenceRelation A.carrier (relIter A R k) := by
    apply NAT_1.sch_Ind (fun k =>
      relIter A R k ⊆ DomRel A ∧ EQREL_1.isEquivalenceRelation A.carrier (relIter A R k))
    · rw [(th16 A hR.1).1]; exact ⟨hsub, hR⟩
    · intro k hk ⟨hks, hkeq⟩
      have hkom : k ∈ ORDINAL1.omega := nat_mem_omega hk
      rw [th17 A hR.1 hkom]
      exact ⟨fun z hz => hks z (th20 A _ z hz), th19 A hkeq hks⟩
  exact (hboth i hi).2

/-- `PUA2MSS1:def 7` — `LimDomRel A`: intersection over all `i ∈ NAT` of `(DomRel A)|^(A, i)`. -/
noncomputable def LimDomRel (A : UNIALG_1.UAStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product A.carrier A.carrier) (fun z =>
    ∃ x y, x ∈ A.carrier ∧ y ∈ A.carrier ∧ z = TARSKI.pair x y ∧
      ∀ i, i ∈ ORDINAL1.omega → TARSKI.pair x y ∈ relIter A (DomRel A) i)

theorem LimDomRel_isRelationOf (A : UNIALG_1.UAStr.{u}) :
    RELSET_1.isRelationOf (LimDomRel A) A.carrier A.carrier :=
  fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).1

/-- `PUA2MSS1:def 7` characterization. -/
theorem def7 (A : UNIALG_1.UAStr.{u}) {x y : TarskiSet.{u}}
    (hx : x ∈ A.carrier) (hy : y ∈ A.carrier) :
    TARSKI.pair x y ∈ LimDomRel A ↔
      ∀ i, i ∈ ORDINAL1.omega → TARSKI.pair x y ∈ relIter A (DomRel A) i := by
  constructor
  · intro h
    obtain ⟨_, x', y', _, _, hpair, hcond⟩ := (AXIOMS.sep_iff _ _ _).mp h
    have ⟨hx', hy'⟩ := XTUPLE_0.th1 hpair
    subst hx'; subst hy'
    exact hcond
  · intro hcond
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hy⟩, x, y, hx, hy, rfl, hcond⟩

/-- `PUA2MSS1:22` — `LimDomRel A ⊆ DomRel A`. -/
theorem th22 (A : UNIALG_1.UAStr.{u}) : LimDomRel A ⊆ DomRel A := by
  intro z hz
  obtain ⟨_, x, y, _, _, rfl, hcond⟩ := (AXIOMS.sep_iff _ _ _).mp hz
  have h0 := hcond ∅ (nat_mem_omega zero_isNatural)
  rwa [(th16 A (DomRel_isRelationOf A)).1] at h0

/-- Cluster registration: `LimDomRel A` is total, symmetric, and transitive (an equivalence relation on `A.carrier`). -/
theorem LimDomRel_isEquivalenceRelation (A : UNIALG_1.UAStr.{u}) :
    EQREL_1.isEquivalenceRelation A.carrier (LimDomRel A) := by
  have hrel : RELSET_1.isRelationOf (LimDomRel A) A.carrier A.carrier := LimDomRel_isRelationOf A
  have hDR : EQREL_1.isEquivalenceRelation A.carrier (DomRel A) := DomRel_isEquivalenceRelation A
  have hsub : DomRel A ⊆ DomRel A := fun _ h => h
  have hrefl : RELAT_2.isReflexiveIn (LimDomRel A) A.carrier := by
    intro x hx
    refine (def7 A hx hx).mpr (fun i hi => ?_)
    have hiEq := th21 A hDR hsub hi
    exact EQREL_1.th5 hiEq.1 hiEq.2.1 (EQREL_1.isEquivalenceRelation_isReflexive hiEq) hx
  have hdom : RELAT_1.dom (LimDomRel A) = A.carrier := (ORDERS_1.th13 hrel hrefl).1
  have hfld : RELAT_1.field (LimDomRel A) = A.carrier := (ORDERS_1.th13 hrel hrefl).2
  have hsym : RELAT_2.isSymmetric (LimDomRel A) := by
    unfold RELAT_2.isSymmetric; rw [hfld]
    intro x y hx hy hxy
    refine (def7 A hy hx).mpr (fun i hi => ?_)
    have hiEq := th21 A hDR hsub hi
    exact EQREL_1.th6 hiEq.1 hiEq.2.1 hiEq.2.2.1 ((def7 A hx hy).mp hxy i hi)
  have htr : RELAT_2.isTransitive (LimDomRel A) := by
    unfold RELAT_2.isTransitive; rw [hfld]
    intro x y z hx hy hz hxy hyz
    refine (def7 A hx hz).mpr (fun i hi => ?_)
    have hiEq := th21 A hDR hsub hi
    exact EQREL_1.th7 hiEq.1 hiEq.2.1 hiEq.2.2.2 ((def7 A hx hy).mp hxy i hi) ((def7 A hy hz).mp hyz i hi)
  exact ⟨hrel, hdom, hsym, htr⟩


-- ============================================================================
-- Partitability
-- ============================================================================

/-- `PUA2MSS1:def 8` — `f is_partitable_wrt P`. -/
def isPartitableWrt (f P : TarskiSet.{u}) : Prop :=
  ∀ p, FINSEQ_1.isFinSequenceOf P p → ∃ a, a ∈ P ∧ RELAT_1.image f (CARD_3.product p) ⊆ a

/-- `PUA2MSS1:def 9` — `f is_exactly_partitable_wrt P`. -/
def isExactlyPartitableWrt (f P : TarskiSet.{u}) : Prop :=
  isPartitableWrt f P ∧
  ∀ p, FINSEQ_1.isFinSequenceOf P p →
    ¬ XBOOLE_0.misses (CARD_3.product p) (RELAT_1.dom f) →
    CARD_3.product p ⊆ RELAT_1.dom f

/-- `PUA2MSS1:23` — every operation of a partial non-empty `UAStr` is exactly partitable
with respect to `SmallestPartition A.carrier`. -/
theorem th23 {A : UNIALG_1.UAStr.{u}} (hAne : A.carrier ≠ ∅) {f : TarskiSet.{u}}
    (hf : f ∈ RELAT_1.rng A.charact) :
    isExactlyPartitableWrt f (EQREL_1.SmallestPartition A.carrier) := by
  have hffun : FUNCT_1.isFunction f := isOperation_isFunction hf
  have hfrng : RELAT_1.rng f ⊆ A.carrier := isOperation_rng_sub hf
  constructor
  · intro p hp
    obtain ⟨q, _, hprod⟩ := th13 hp
    have hxex : ∃ x, x ∈ A.carrier ∧ (q ∈ RELAT_1.dom f → x = FUNCT_1.apply f q) := by
      by_cases hqd : q ∈ RELAT_1.dom f
      · exact ⟨FUNCT_1.apply f q, hfrng _ ((FUNCT_1.def3 hffun.2).mpr ⟨q, hqd, rfl⟩), fun _ => rfl⟩
      · obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hAne
        exact ⟨x0, hx0, fun h => False.elim (hqd h)⟩
    obtain ⟨x, hxA, hxeq⟩ := hxex
    refine ⟨TARSKI.singleton x, (EQREL_1.th37 A.carrier (TARSKI.singleton x)).mpr ⟨x, hxA, rfl⟩, ?_⟩
    intro z hz
    obtain ⟨y, hyd, hyp, rfl⟩ := (FUNCT_1.def6 hffun.2).mp hz
    have hyq : y = q := mem_singleton_iff.mp (hprod ▸ hyp)
    subst hyq
    exact mem_singleton_iff.mpr (hxeq hyd).symm
  · intro p hp hmeets
    obtain ⟨q, _, hprod⟩ := th13 hp
    have hne : CARD_3.product p ∩ RELAT_1.dom f ≠ ∅ := hmeets
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hne
    have ⟨hxp, hxd⟩ := mem_inter_iff.mp hx
    have hxq : x = q := mem_singleton_iff.mp (hprod ▸ hxp)
    intro z hz
    have hzq : z = q := mem_singleton_iff.mp (hprod ▸ hz)
    rw [hzq, ← hxq]
    exact hxd

/-- `PUA2MSS1:sch FiniteTransitivity` — stepwise replacement along equal-length finite sequences. -/
theorem sch_FiniteTransitivity {x y : TarskiSet.{u}}
    (hx : FINSEQ_1.isFinSequence x) (hy : FINSEQ_1.isFinSequence y)
    (P : TarskiSet.{u} → Prop) (R : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hPx : P x)
    (hlen : FINSEQ_1.len x = FINSEQ_1.len y)
    (hstep : ∀ p q z1 z2, FINSEQ_1.isFinSequence p → FINSEQ_1.isFinSequence q →
      P (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq z1)) q) →
      R z1 z2 →
      P (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq z2)) q))
    (hR : ∀ i, i ∈ RELAT_1.dom x → R (FUNCT_1.apply x i) (FUNCT_1.apply y i)) :
    P y := by
  have hQ : ∀ k, k ∈ ORDINAL1.omega →
      ∀ x1 x2 y1 y2, FINSEQ_1.isFinSequence x1 → FINSEQ_1.isFinSequence x2 →
        FINSEQ_1.isFinSequence y1 → FINSEQ_1.isFinSequence y2 →
        FINSEQ_1.len x1 = k → x = FINSEQ_1.concat x1 x2 →
        FINSEQ_1.len y1 = k → y = FINSEQ_1.concat y1 y2 →
        P (FINSEQ_1.concat y1 x2) := by
    apply NAT_1.sch_Ind (fun k =>
      ∀ x1 x2 y1 y2, FINSEQ_1.isFinSequence x1 → FINSEQ_1.isFinSequence x2 →
        FINSEQ_1.isFinSequence y1 → FINSEQ_1.isFinSequence y2 →
        FINSEQ_1.len x1 = k → x = FINSEQ_1.concat x1 x2 →
        FINSEQ_1.len y1 = k → y = FINSEQ_1.concat y1 y2 →
        P (FINSEQ_1.concat y1 x2))
    · intro x1 x2 y1 y2 hx1 hx2 hy1 _ hx1len hxeq hy1len _
      have hx10 : x1 = ∅ := by
        apply Classical.byContradiction; intro hne
        obtain ⟨x9, xx, hx9, heq⟩ := FINSEQ_1.th46 hx1 hne
        have h1 : FINSEQ_1.len x1 = XCMPLX_0.add (FINSEQ_1.len x9) FUNCT_3.one := by
          rw [heq, FINSEQ_1.th22 hx9 (FINSEQ_1.singletonSeq_isFinSequence xx), FINSEQ_1.len_singletonSeq xx]
        rw [hx1len, ← NAT_1.th38 (FINSEQ_1.len_isNatural hx9)] at h1
        have hmem : FINSEQ_1.len x9 ∈ ORDINAL1.succ (FINSEQ_1.len x9) :=
          (XBOOLE_0.def3 _ _ _).mpr (Or.inr (mem_singleton_iff.mpr rfl))
        exact mem_empty_false (h1 ▸ hmem)
      have hy10 : y1 = ∅ := by
        apply Classical.byContradiction; intro hne
        obtain ⟨y9, yy, hy9, heq⟩ := FINSEQ_1.th46 hy1 hne
        have h1 : FINSEQ_1.len y1 = XCMPLX_0.add (FINSEQ_1.len y9) FUNCT_3.one := by
          rw [heq, FINSEQ_1.th22 hy9 (FINSEQ_1.singletonSeq_isFinSequence yy), FINSEQ_1.len_singletonSeq yy]
        rw [hy1len, ← NAT_1.th38 (FINSEQ_1.len_isNatural hy9)] at h1
        have hmem : FINSEQ_1.len y9 ∈ ORDINAL1.succ (FINSEQ_1.len y9) :=
          (XBOOLE_0.def3 _ _ _).mpr (Or.inr (mem_singleton_iff.mpr rfl))
        exact mem_empty_false (h1 ▸ hmem)
      subst hx10; subst hy10
      rw [(FINSEQ_1.th34 hx2).2] at hxeq ⊢
      exact hxeq ▸ hPx
    · intro i hiN ih x1 x2 y1 y2 hx1 hx2 hy1 hy2 hx1len hxeq hy1len hyeq
      have hi1ne : XCMPLX_0.add i FUNCT_3.one ≠ ∅ := by
        rw [← NAT_1.th38 hiN]
        intro h0
        have hmem : i ∈ ORDINAL1.succ i := (XBOOLE_0.def3 _ _ _).mpr (Or.inr (mem_singleton_iff.mpr rfl))
        exact mem_empty_false (h0 ▸ hmem)
      have hx1ne : x1 ≠ ∅ := fun h0 => hi1ne (hx1len ▸ h0 ▸ FINSEQ_1.len_empty)
      have hy1ne : y1 ≠ ∅ := fun h0 => hi1ne (hy1len ▸ h0 ▸ FINSEQ_1.len_empty)
      obtain ⟨x9, xx, hx9, hx1eq⟩ := FINSEQ_1.th46 hx1 hx1ne
      obtain ⟨y9, yy, hy9, hy1eq⟩ := FINSEQ_1.th46 hy1 hy1ne
      have hx1len' : FINSEQ_1.len x1 = XCMPLX_0.add (FINSEQ_1.len x9) FUNCT_3.one := by
        rw [hx1eq, FINSEQ_1.th22 hx9 (FINSEQ_1.singletonSeq_isFinSequence xx), FINSEQ_1.len_singletonSeq xx]
      have hy1len' : FINSEQ_1.len y1 = XCMPLX_0.add (FINSEQ_1.len y9) FUNCT_3.one := by
        rw [hy1eq, FINSEQ_1.th22 hy9 (FINSEQ_1.singletonSeq_isFinSequence yy), FINSEQ_1.len_singletonSeq yy]
      have hx9len : FINSEQ_1.len x9 = i :=
        XCMPLX_1.th2
          (NUMBERS.th11 _ (NUMBERS.NAT_sub_REAL _ (nat_mem_omega (FINSEQ_1.len_isNatural hx9))))
          (NUMBERS.th11 _ (NUMBERS.NAT_sub_REAL _ (nat_mem_omega hiN)))
          (NUMBERS.th11 _ (NUMBERS.NAT_sub_REAL _ (nat_mem_omega one_isNatural)))
          (hx1len'.symm.trans hx1len)
      have hy9len : FINSEQ_1.len y9 = i :=
        XCMPLX_1.th2
          (NUMBERS.th11 _ (NUMBERS.NAT_sub_REAL _ (nat_mem_omega (FINSEQ_1.len_isNatural hy9))))
          (NUMBERS.th11 _ (NUMBERS.NAT_sub_REAL _ (nat_mem_omega hiN)))
          (NUMBERS.th11 _ (NUMBERS.NAT_sub_REAL _ (nat_mem_omega one_isNatural)))
          (hy1len'.symm.trans hy1len)
      have hxeq' : x = FINSEQ_1.concat x9 (FINSEQ_1.concat (FINSEQ_1.singletonSeq xx) x2) := by
        rw [hxeq, hx1eq, FINSEQ_1.th32 hx9 (FINSEQ_1.singletonSeq_isFinSequence xx) hx2]
      have hyeq' : y = FINSEQ_1.concat y9 (FINSEQ_1.concat (FINSEQ_1.singletonSeq yy) y2) := by
        rw [hyeq, hy1eq, FINSEQ_1.th32 hy9 (FINSEQ_1.singletonSeq_isFinSequence yy) hy2]
      have hPy9 : P (FINSEQ_1.concat y9 (FINSEQ_1.concat (FINSEQ_1.singletonSeq xx) x2)) :=
        ih x9 (FINSEQ_1.concat (FINSEQ_1.singletonSeq xx) x2) y9 (FINSEQ_1.concat (FINSEQ_1.singletonSeq yy) y2)
          hx9 (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence xx) hx2)
          hy9 (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence yy) hy2)
          hx9len hxeq' hy9len hyeq'
      rw [← FINSEQ_1.th32 hy9 (FINSEQ_1.singletonSeq_isFinSequence xx) hx2] at hPy9
      have hi1_in_x1 : XCMPLX_0.add i FUNCT_3.one ∈ RELAT_1.dom x1 := by
        rw [← FINSEQ_1.def3 hx1, hx1len]
        exact FINSEQ_1.th4 hiN
      have hi1_in_y1 : XCMPLX_0.add i FUNCT_3.one ∈ RELAT_1.dom y1 := by
        rw [← FINSEQ_1.def3 hy1, hy1len]
        exact FINSEQ_1.th4 hiN
      have hi1_in_x : XCMPLX_0.add i FUNCT_3.one ∈ RELAT_1.dom x :=
        (hxeq ▸ FINSEQ_1.th26 hx1 hx2) _ hi1_in_x1
      have hx_at : FUNCT_1.apply x (XCMPLX_0.add i FUNCT_3.one) = xx := by
        rw [hxeq, (FINSEQ_1.def7 hx1 hx2).2.1 _ hi1_in_x1, hx1eq, ← hx9len, FINSEQ_1.th42 hx9 xx]
      have hy_at : FUNCT_1.apply y (XCMPLX_0.add i FUNCT_3.one) = yy := by
        rw [hyeq, (FINSEQ_1.def7 hy1 hy2).2.1 _ hi1_in_y1, hy1eq, ← hy9len, FINSEQ_1.th42 hy9 yy]
      have hRxx : R xx yy := by
        rw [← hx_at, ← hy_at]
        exact hR _ hi1_in_x
      rw [hy1eq]
      exact hstep y9 x2 xx yy hy9 hx2 hPy9 hRxx
  have h0fs : FINSEQ_1.isFinSequence (∅ : TarskiSet.{u}) := FINSEQ_1.empty_isFinSequence
  have hres := hQ (FINSEQ_1.len x) (nat_mem_omega (FINSEQ_1.len_isNatural hx))
    x ∅ y ∅ hx h0fs hy h0fs rfl (FINSEQ_1.th34 hx).1.symm hlen.symm (FINSEQ_1.th34 hy).1.symm
  rwa [(FINSEQ_1.th34 hy).1] at hres

/-- `PUA2MSS1:24` — every operation of a partial non-empty `UAStr` is exactly partitable
with respect to `Class (LimDomRel A)`. -/
theorem th24 {A : UNIALG_1.UAStr.{u}} (hAne : A.carrier ≠ ∅) {f : TarskiSet.{u}}
    (hf : f ∈ RELAT_1.rng A.charact) :
    isExactlyPartitableWrt f (EQREL_1.Classes A.carrier (LimDomRel A)) := by
  have hLimEq : EQREL_1.isEquivalenceRelation A.carrier (LimDomRel A) := LimDomRel_isEquivalenceRelation A
  have hLimTol : EQREL_1.isTolerance A.carrier (LimDomRel A) := EQREL_1.isEquivalenceRelation_isTolerance hLimEq
  have hffun : FUNCT_1.isFunction f := isOperation_isFunction hf
  have hfrng : RELAT_1.rng f ⊆ A.carrier := isOperation_rng_sub hf
  have hElemRel : ∀ p x z, FINSEQ_1.isFinSequenceOf (EQREL_1.Classes A.carrier (LimDomRel A)) p →
      x ∈ CARD_3.product p → z ∈ CARD_3.product p →
      FINSEQ_1.isFinSequence x ∧ FINSEQ_1.isFinSequence z ∧
      FINSEQ_1.len x = FINSEQ_1.len z ∧
      ∀ i, i ∈ RELAT_1.dom x → TARSKI.pair (FUNCT_1.apply x i) (FUNCT_1.apply z i) ∈ LimDomRel A := by
    intro p x z hp hxp hzp
    obtain ⟨hxfun, hxdom, hxapp⟩ := (mem_product_iff hp.1.1).mp hxp
    obtain ⟨hzfun, hzdom, hzapp⟩ := (mem_product_iff hp.1.1).mp hzp
    have hxfs : FINSEQ_1.isFinSequence x := lm1 hp.1 hxfun hxdom
    have hzfs : FINSEQ_1.isFinSequence z := lm1 hp.1 hzfun hzdom
    have hlenxz : FINSEQ_1.len x = FINSEQ_1.len z :=
      FINSEQ_1.th6 (FINSEQ_1.len_isNatural hxfs) (FINSEQ_1.len_isNatural hzfs)
        ((FINSEQ_1.def3 hxfs).trans (hxdom.trans (hzdom.symm.trans (FINSEQ_1.def3 hzfs).symm)))
    refine ⟨hxfs, hzfs, hlenxz, fun i hi => ?_⟩
    have hip : i ∈ RELAT_1.dom p := hxdom ▸ hi
    have hpi : FUNCT_1.apply p i ∈ EQREL_1.Classes A.carrier (LimDomRel A) :=
      hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨i, hip, rfl⟩)
    obtain ⟨b, _, hbcls⟩ := (EQREL_1.def3 hLimEq).mp hpi
    have hxi : FUNCT_1.apply x i ∈ EQREL_1.Class (LimDomRel A) b := hbcls ▸ hxapp i hip
    have hzi : FUNCT_1.apply z i ∈ EQREL_1.Class (LimDomRel A) b := hbcls ▸ hzapp i hip
    exact EQREL_1.th22 hLimTol hLimEq.2.2.2 hxi hzi
  constructor
  · intro p hp
    by_cases hmeets : ¬ XBOOLE_0.misses (CARD_3.product p) (RELAT_1.dom f)
    · obtain ⟨x, hx⟩ := XBOOLE_0.th7 hmeets
      have ⟨hxp, hxd⟩ := mem_inter_iff.mp hx
      have hfxA : FUNCT_1.apply f x ∈ A.carrier :=
        hfrng _ ((FUNCT_1.def3 hffun.2).mpr ⟨x, hxd, rfl⟩)
      refine ⟨EQREL_1.Class (LimDomRel A) (FUNCT_1.apply f x),
        (EQREL_1.def3 hLimEq).mpr ⟨FUNCT_1.apply f x, hfxA, rfl⟩, ?_⟩
      intro y hy
      obtain ⟨z, _, hzp, rfl⟩ := (FUNCT_1.def6 hffun.2).mp hy
      obtain ⟨hxfs, hzfs, hlenxz, hR⟩ := hElemRel p x z hp hxp hzp
      have hPz : z ∈ RELAT_1.dom f ∧ FUNCT_1.apply f z ∈ EQREL_1.Class (LimDomRel A) (FUNCT_1.apply f x) := by
        apply sch_FiniteTransitivity hxfs hzfs
          (fun w => w ∈ RELAT_1.dom f ∧ FUNCT_1.apply f w ∈ EQREL_1.Class (LimDomRel A) (FUNCT_1.apply f x))
          (fun z1 z2 => TARSKI.pair z1 z2 ∈ LimDomRel A)
          ⟨hxd, EQREL_1.th20 hLimTol hfxA⟩ hlenxz _ hR
        intro p1 q1 z1 z2 hp1 hq1 ⟨hdom1, hcls1⟩ hz12
        have ⟨hz1A, hz2A⟩ := ZFMISC_1.th87.mp (LimDomRel_isRelationOf A _ hz12)
        have hdom2 : FINSEQ_1.concat (FINSEQ_1.concat p1 (FINSEQ_1.singletonSeq z2)) q1 ∈ RELAT_1.dom f :=
          ((def4 A hz1A hz2A).mp (th22 A _ hz12) f hf p1 q1 hp1 hq1).mp hdom1
        have hf1A : FUNCT_1.apply f (FINSEQ_1.concat (FINSEQ_1.concat p1 (FINSEQ_1.singletonSeq z1)) q1) ∈ A.carrier :=
          hfrng _ ((FUNCT_1.def3 hffun.2).mpr ⟨_, hdom1, rfl⟩)
        have hf2A : FUNCT_1.apply f (FINSEQ_1.concat (FINSEQ_1.concat p1 (FINSEQ_1.singletonSeq z2)) q1) ∈ A.carrier :=
          hfrng _ ((FUNCT_1.def3 hffun.2).mpr ⟨_, hdom2, rfl⟩)
        have hrel21 : TARSKI.pair
            (FUNCT_1.apply f (FINSEQ_1.concat (FINSEQ_1.concat p1 (FINSEQ_1.singletonSeq z2)) q1))
            (FUNCT_1.apply f (FINSEQ_1.concat (FINSEQ_1.concat p1 (FINSEQ_1.singletonSeq z1)) q1)) ∈ LimDomRel A := by
          refine (def7 A hf2A hf1A).mpr fun i hi => ?_
          have hiN : ORDINAL1.isNatural i := (ORDINAL1.def12 i).mpr hi
          have hi1om : XCMPLX_0.add i FUNCT_3.one ∈ ORDINAL1.omega :=
            nat_mem_omega (NAT_1.add_isNatural hiN one_isNatural)
          have hz12i1 := (def7 A hz1A hz2A).mp hz12 _ hi1om
          rw [th17 A (DomRel_isRelationOf A) hi] at hz12i1
          have h12 := ((def5 A _ hz1A hz2A).mp hz12i1).2 f hf p1 q1 hp1 hq1 hdom1 hdom2
          have hiEq := th21 A (DomRel_isEquivalenceRelation A) (fun _ h => h) hi
          exact EQREL_1.th6 hiEq.1 hiEq.2.1 hiEq.2.2.1 h12
        have h1x : TARSKI.pair
            (FUNCT_1.apply f (FINSEQ_1.concat (FINSEQ_1.concat p1 (FINSEQ_1.singletonSeq z1)) q1))
            (FUNCT_1.apply f x) ∈ LimDomRel A :=
          (EQREL_1.th19 hLimEq.1 hLimEq.2.1 hLimEq.2.2.1).mp hcls1
        have h2x : TARSKI.pair
            (FUNCT_1.apply f (FINSEQ_1.concat (FINSEQ_1.concat p1 (FINSEQ_1.singletonSeq z2)) q1))
            (FUNCT_1.apply f x) ∈ LimDomRel A :=
          EQREL_1.th7 hLimEq.1 hLimEq.2.1 hLimEq.2.2.2 hrel21 h1x
        exact ⟨hdom2, (EQREL_1.th19 hLimEq.1 hLimEq.2.1 hLimEq.2.2.1).mpr h2x⟩
      exact hPz.2
    · have hmiss : XBOOLE_0.misses (CARD_3.product p) (RELAT_1.dom f) := Classical.not_not.mp hmeets
      obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hAne
      refine ⟨EQREL_1.Class (LimDomRel A) x0,
        (EQREL_1.def3 hLimEq).mpr ⟨x0, hx0, rfl⟩, ?_⟩
      intro y hy
      obtain ⟨z, hzd, hzp, _⟩ := (FUNCT_1.def6 hffun.2).mp hy
      exact False.elim (mem_empty_false (hmiss ▸ mem_inter_iff.mpr ⟨hzp, hzd⟩))
  · intro p hp hmeets
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hmeets
    have ⟨hxp, hxd⟩ := mem_inter_iff.mp hx
    intro z hzp
    obtain ⟨hxfs, hzfs, hlenxz, hR⟩ := hElemRel p x z hp hxp hzp
    apply sch_FiniteTransitivity hxfs hzfs
      (fun w => w ∈ RELAT_1.dom f)
      (fun z1 z2 => TARSKI.pair z1 z2 ∈ LimDomRel A)
      hxd hlenxz _ hR
    intro p1 q1 z1 z2 hp1 hq1 hdom1 hz12
    have ⟨hz1A, hz2A⟩ := ZFMISC_1.th87.mp (LimDomRel_isRelationOf A _ hz12)
    exact ((def4 A hz1A hz2A).mp (th22 A _ hz12) f hf p1 q1 hp1 hq1).mp hdom1

/-- `PUA2MSS1:def 10` — mode `a_partition of A`: a partition of `A.carrier` wrt which every operation of `A` is exactly partitable. -/
def isAlgebraPartition (A : UNIALG_1.UAStr.{u}) (P : TarskiSet.{u}) : Prop :=
  EQREL_1.isPartition A.carrier P ∧
  ∀ f, f ∈ RELAT_1.rng A.charact → isExactlyPartitableWrt f P

theorem exists_isAlgebraPartition {A : UNIALG_1.UAStr.{u}} (hAne : A.carrier ≠ ∅) :
    ∃ P, isAlgebraPartition A P :=
  ⟨EQREL_1.Classes A.carrier (LimDomRel A),
   EQREL_1.th33 (LimDomRel_isEquivalenceRelation A),
   fun _ hf => th24 hAne hf⟩

/-- `PUA2MSS1:def 11` — mode `IndexedPartition of A`: an `IndexedPartition of A.carrier` whose range is `a_partition of A`. -/
def isAlgebraIndexedPartition (A : UNIALG_1.UAStr.{u}) (P : TarskiSet.{u}) : Prop :=
  isIndexedPartition A.carrier P ∧ isAlgebraPartition A (RELAT_1.rng P)

theorem exists_isAlgebraIndexedPartition {A : UNIALG_1.UAStr.{u}} (hAne : A.carrier ≠ ∅) :
    ∃ P, isAlgebraIndexedPartition A P := by
  obtain ⟨P, hP⟩ := exists_isAlgebraPartition hAne
  refine ⟨RELAT_1.id P, id_isIndexedPartition hP.1, ?_⟩
  rw [(RELAT_1.th45 (X := P)).2]
  exact hP

/-- `PUA2MSS1:25` — `Class (LimDomRel A)` is `a_partition of A`. -/
theorem th25 {A : UNIALG_1.UAStr.{u}} (hAne : A.carrier ≠ ∅) :
    isAlgebraPartition A (EQREL_1.Classes A.carrier (LimDomRel A)) :=
  ⟨EQREL_1.th33 (LimDomRel_isEquivalenceRelation A), fun _ hf => th24 hAne hf⟩

/-- `PUA2MSS1:26` — substituting an element `y` from the same block `a ∈ P` as `x` preserves membership in `product p`. -/
theorem th26 {X P p q1 q2 x y : TarskiSet.{u}}
    (hP : EQREL_1.isPartition X P)
    (hp : FINSEQ_1.isFinSequenceOf P p)
    (hq1 : FINSEQ_1.isFinSequence q1) (hq2 : FINSEQ_1.isFinSequence q2)
    (hmem : FINSEQ_1.concat (FINSEQ_1.concat q1 (FINSEQ_1.singletonSeq x)) q2 ∈ CARD_3.product p)
    (hsame : ∃ a, a ∈ P ∧ x ∈ a ∧ y ∈ a) :
    FINSEQ_1.concat (FINSEQ_1.concat q1 (FINSEQ_1.singletonSeq y)) q2 ∈ CARD_3.product p := by
  obtain ⟨a, haP, hxa, hya⟩ := hsame
  obtain ⟨_, hdomx, happx⟩ := (mem_product_iff hp.1.1).mp hmem
  have hqx : FINSEQ_1.isFinSequence (FINSEQ_1.concat q1 (FINSEQ_1.singletonSeq x)) :=
    FINSEQ_1.concat_isFinSequence hq1 (FINSEQ_1.singletonSeq_isFinSequence x)
  have hqy : FINSEQ_1.isFinSequence (FINSEQ_1.concat q1 (FINSEQ_1.singletonSeq y)) :=
    FINSEQ_1.concat_isFinSequence hq1 (FINSEQ_1.singletonSeq_isFinSequence y)
  have hqyx : FINSEQ_1.isFinSequence (FINSEQ_1.concat (FINSEQ_1.concat q1 (FINSEQ_1.singletonSeq y)) q2) :=
    FINSEQ_1.concat_isFinSequence hqy hq2
  have hlenqx : FINSEQ_1.len (FINSEQ_1.concat q1 (FINSEQ_1.singletonSeq x)) =
      XCMPLX_0.add (FINSEQ_1.len q1) FUNCT_3.one := by
    rw [FINSEQ_1.th22 hq1 (FINSEQ_1.singletonSeq_isFinSequence x), FINSEQ_1.len_singletonSeq x]
  have hlenqy : FINSEQ_1.len (FINSEQ_1.concat q1 (FINSEQ_1.singletonSeq y)) =
      XCMPLX_0.add (FINSEQ_1.len q1) FUNCT_3.one := by
    rw [FINSEQ_1.th22 hq1 (FINSEQ_1.singletonSeq_isFinSequence y), FINSEQ_1.len_singletonSeq y]
  have hdomqx : RELAT_1.dom (FINSEQ_1.concat q1 (FINSEQ_1.singletonSeq x)) =
      RELAT_1.dom (FINSEQ_1.concat q1 (FINSEQ_1.singletonSeq y)) := by
    rw [← FINSEQ_1.def3 hqx, ← FINSEQ_1.def3 hqy, hlenqx, hlenqy]
  have hdomy : RELAT_1.dom (FINSEQ_1.concat (FINSEQ_1.concat q1 (FINSEQ_1.singletonSeq y)) q2) = RELAT_1.dom p := by
    rw [← FINSEQ_1.def3 hqyx, FINSEQ_1.th22 hqy hq2, hlenqy, ← hlenqx,
        ← FINSEQ_1.th22 hqx hq2, FINSEQ_1.def3 (FINSEQ_1.concat_isFinSequence hqx hq2), hdomx]
  refine (mem_product_iff hp.1.1).mpr ⟨hqyx.1, hdomy, fun i hip => ?_⟩
  have hi_domx : i ∈ RELAT_1.dom (FINSEQ_1.concat (FINSEQ_1.concat q1 (FINSEQ_1.singletonSeq x)) q2) := hdomx.symm ▸ hip
  have hiN : ORDINAL1.isNatural i := (ORDINAL1.def12 i).mpr ((FINSEQ_1.def1 (FINSEQ_1.len p) i).mp ((FINSEQ_1.def3 hp.1).symm ▸ hip)).1
  rcases FINSEQ_1.th25 hqx hq2 hiN hi_domx with hi_qx | ⟨n, _, hndom, hni⟩
  · have hi_qy : i ∈ RELAT_1.dom (FINSEQ_1.concat q1 (FINSEQ_1.singletonSeq y)) := hdomqx ▸ hi_qx
    rcases FINSEQ_1.th25 hq1 (FINSEQ_1.singletonSeq_isFinSequence x) hiN hi_qx with hi_q1 | ⟨n, _, hnsing, hni⟩
    · have hvx : FUNCT_1.apply (FINSEQ_1.concat (FINSEQ_1.concat q1 (FINSEQ_1.singletonSeq x)) q2) i = FUNCT_1.apply q1 i := by
        rw [(FINSEQ_1.def7 hqx hq2).2.1 i hi_qx, (FINSEQ_1.def7 hq1 (FINSEQ_1.singletonSeq_isFinSequence x)).2.1 i hi_q1]
      have hvy : FUNCT_1.apply (FINSEQ_1.concat (FINSEQ_1.concat q1 (FINSEQ_1.singletonSeq y)) q2) i = FUNCT_1.apply q1 i := by
        rw [(FINSEQ_1.def7 hqy hq2).2.1 i hi_qy, (FINSEQ_1.def7 hq1 (FINSEQ_1.singletonSeq_isFinSequence y)).2.1 i hi_q1]
      rw [hvy, ← hvx]
      exact happx i hip
    · have hn1 : n = FUNCT_3.one := by
        rw [(FINSEQ_1.def8 x).1, FINSEQ_1.th2.1] at hnsing
        exact mem_singleton_iff.mp hnsing
      subst hn1
      have hvx : FUNCT_1.apply (FINSEQ_1.concat (FINSEQ_1.concat q1 (FINSEQ_1.singletonSeq x)) q2) i = x := by
        rw [(FINSEQ_1.def7 hqx hq2).2.1 i hi_qx, hni, FINSEQ_1.th42 hq1 x]
      have hvy : FUNCT_1.apply (FINSEQ_1.concat (FINSEQ_1.concat q1 (FINSEQ_1.singletonSeq y)) q2) i = y := by
        rw [(FINSEQ_1.def7 hqy hq2).2.1 i hi_qy, hni, FINSEQ_1.th42 hq1 y]
      have hxpi : x ∈ FUNCT_1.apply p i := hvx ▸ happx i hip
      have hpiP : FUNCT_1.apply p i ∈ P := hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨i, hip, rfl⟩)
      have heq : FUNCT_1.apply p i = a := lm3 hP hxpi hpiP hxa haP
      rw [hvy, heq]
      exact hya
  · have hvx : FUNCT_1.apply (FINSEQ_1.concat (FINSEQ_1.concat q1 (FINSEQ_1.singletonSeq x)) q2) i = FUNCT_1.apply q2 n := by
      rw [hni]; exact (FINSEQ_1.def7 hqx hq2).2.2 n hndom
    have hvy : FUNCT_1.apply (FINSEQ_1.concat (FINSEQ_1.concat q1 (FINSEQ_1.singletonSeq y)) q2) i = FUNCT_1.apply q2 n := by
      rw [hni, hlenqx, ← hlenqy]; exact (FINSEQ_1.def7 hqy hq2).2.2 n hndom
    rw [hvy, ← hvx]
    exact happx i hip

/-- `PUA2MSS1:27` — every `a_partition of A` is finer than `Class (LimDomRel A)`. -/
theorem th27 {A : UNIALG_1.UAStr.{u}} {P : TarskiSet.{u}}
    (hP : isAlgebraPartition A P) :
    SETFAM_1.isFiner P (EQREL_1.Classes A.carrier (LimDomRel A)) := by
  obtain ⟨EP, hEPeq, hPeq⟩ := EQREL_1.th34 hP.1
  have hEPTol : EQREL_1.isTolerance A.carrier EP := EQREL_1.isEquivalenceRelation_isTolerance hEPeq
  have hLimEq : EQREL_1.isEquivalenceRelation A.carrier (LimDomRel A) := LimDomRel_isEquivalenceRelation A
  have hEPsub : ∀ k, k ∈ ORDINAL1.omega → EP ⊆ relIter A (DomRel A) k := by
    apply NAT_1.sch_Ind (fun k => EP ⊆ relIter A (DomRel A) k)
    · rw [(th16 A (DomRel_isRelationOf A)).1]
      intro z hz
      obtain ⟨x, y, hxA, hyA, rfl⟩ := (ZFMISC_1.def2 A.carrier A.carrier z).mp (hEPeq.1 z hz)
      have haP : EQREL_1.Class EP y ∈ P := hPeq.symm ▸ (EQREL_1.def3 hEPeq).mpr ⟨y, hyA, rfl⟩
      have hxa : x ∈ EQREL_1.Class EP y := (EQREL_1.th19 hEPeq.1 hEPeq.2.1 hEPeq.2.2.1).mpr hz
      have hya : y ∈ EQREL_1.Class EP y := EQREL_1.th20 hEPTol hyA
      refine (def4 A hxA hyA).mpr fun f hf p q hp hq => ?_
      have hdir : ∀ u v, u ∈ EQREL_1.Class EP y → v ∈ EQREL_1.Class EP y →
          FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq u)) q ∈ RELAT_1.dom f →
          FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq v)) q ∈ RELAT_1.dom f := by
        intro u v hua hva hdomu
        have hfs : FINSEQ_1.isFinSequenceOf A.carrier (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq u)) q) :=
          (FINSEQ_1.def11 A.carrier _).mp ((isOperation_isPartFunc hf).2.1 _ hdomu)
        obtain ⟨pp, hpp, hmem⟩ := th7 hP.1 hfs
        have hmeets : ¬ XBOOLE_0.misses (CARD_3.product pp) (RELAT_1.dom f) := fun hm =>
          mem_empty_false (hm ▸ mem_inter_iff.mpr ⟨hmem, hdomu⟩)
        have hsubdom : CARD_3.product pp ⊆ RELAT_1.dom f := (hP.2 f hf).2 pp hpp hmeets
        exact hsubdom _ (th26 hP.1 hpp hp hq hmem ⟨EQREL_1.Class EP y, haP, hua, hva⟩)
      exact ⟨hdir x y hxa hya, hdir y x hya hxa⟩
    · intro k hkN ih
      have hkom : k ∈ ORDINAL1.omega := nat_mem_omega hkN
      rw [th17 A (DomRel_isRelationOf A) hkom]
      intro z hz
      obtain ⟨x, y, hxA, hyA, rfl⟩ := (ZFMISC_1.def2 A.carrier A.carrier z).mp (hEPeq.1 z hz)
      have haP : EQREL_1.Class EP y ∈ P := hPeq.symm ▸ (EQREL_1.def3 hEPeq).mpr ⟨y, hyA, rfl⟩
      have hxa : x ∈ EQREL_1.Class EP y := (EQREL_1.th19 hEPeq.1 hEPeq.2.1 hEPeq.2.2.1).mpr hz
      have hya : y ∈ EQREL_1.Class EP y := EQREL_1.th20 hEPTol hyA
      refine (def5 A _ hxA hyA).mpr ⟨ih _ hz, fun f hf p q hp hq hdomx hdomy => ?_⟩
      have hffun : FUNCT_1.isFunction f := isOperation_isFunction hf
      have hfs : FINSEQ_1.isFinSequenceOf A.carrier (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)) q) :=
        (FINSEQ_1.def11 A.carrier _).mp ((isOperation_isPartFunc hf).2.1 _ hdomx)
      obtain ⟨pp, hpp, hmemx⟩ := th7 hP.1 hfs
      obtain ⟨c, hcP, hcsub⟩ := (hP.2 f hf).1 pp hpp
      have hmemy := th26 hP.1 hpp hp hq hmemx ⟨EQREL_1.Class EP y, haP, hxa, hya⟩
      have hfx : FUNCT_1.apply f (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)) q) ∈ c :=
        hcsub _ ((FUNCT_1.def6 hffun.2).mpr ⟨_, hdomx, hmemx, rfl⟩)
      have hfy : FUNCT_1.apply f (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq y)) q) ∈ c :=
        hcsub _ ((FUNCT_1.def6 hffun.2).mpr ⟨_, hdomy, hmemy, rfl⟩)
      obtain ⟨b, _, hbcls⟩ := (EQREL_1.def3 hEPeq).mp (hPeq ▸ hcP)
      have hEPpair : TARSKI.pair
          (FUNCT_1.apply f (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)) q))
          (FUNCT_1.apply f (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq y)) q)) ∈ EP :=
        EQREL_1.th22 hEPTol hEPeq.2.2.2 (hbcls ▸ hfx) (hbcls ▸ hfy)
      exact ih _ hEPpair
  intro a haP
  have hane : a ≠ ∅ := (hP.1.2.2 a haP).1
  obtain ⟨x, hxa⟩ := XBOOLE_0.th7 hane
  have hxA : x ∈ A.carrier := (ZFMISC_1.def1 A.carrier a).mp (hP.1.1 a haP) x hxa
  refine ⟨EQREL_1.Class (LimDomRel A) x, (EQREL_1.def3 hLimEq).mpr ⟨x, hxA, rfl⟩, ?_⟩
  intro y hya
  have hyA : y ∈ A.carrier := (ZFMISC_1.def1 A.carrier a).mp (hP.1.1 a haP) y hya
  obtain ⟨b, _, hbcls⟩ := (EQREL_1.def3 hEPeq).mp (hPeq ▸ haP)
  have hxyEP : TARSKI.pair x y ∈ EP := EQREL_1.th22 hEPTol hEPeq.2.2.2 (hbcls ▸ hxa) (hbcls ▸ hya)
  have hxyLim : TARSKI.pair x y ∈ LimDomRel A := (def7 A hxA hyA).mpr fun i hi => hEPsub i hi _ hxyEP
  have hyxLim : TARSKI.pair y x ∈ LimDomRel A := EQREL_1.th6 hLimEq.1 hLimEq.2.1 hLimEq.2.2.1 hxyLim
  exact (EQREL_1.th19 hLimEq.1 hLimEq.2.1 hLimEq.2.2.1).mpr hyxLim

-- ============================================================================
-- Morphisms between manysorted signatures
-- ============================================================================

/-- `PUA2MSS1:def 12` — `f, g form_morphism_between S1, S2`. -/
def formMorphismBetween (f g : TarskiSet.{u}) (S1 S2 : MSUALG_1.ManySortedSign.{u}) : Prop :=
  FUNCT_1.isFunction f ∧ FUNCT_1.isFunction g ∧
  RELAT_1.dom f = S1.carrier ∧ RELAT_1.dom g = S1.carrier' ∧
  RELAT_1.rng f ⊆ S2.carrier ∧ RELAT_1.rng g ⊆ S2.carrier' ∧
  RELAT_1.comp S1.ResultSort f = RELAT_1.comp g S2.ResultSort ∧
  ∀ o p, o ∈ S1.carrier' → FUNCT_1.isFunction p → p = FUNCT_1.apply S1.Arity o →
    RELAT_1.comp p f = FUNCT_1.apply S2.Arity (FUNCT_1.apply g o)

/-- `PUA2MSS1:28` — `id S.carrier, id S.carrier'` form a morphism between `S` and `S`. -/
theorem th28 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ ∅) :
    formMorphismBetween (RELAT_1.id S.carrier) (RELAT_1.id S.carrier') S S := by
  have hRSfun : FUNCT_1.isFunction S.ResultSort := S.resultSort_fn.1.1
  have hRSdom : RELAT_1.dom S.ResultSort = S.carrier' := ((FUNCT_2.def1 _ _ _).mp S.resultSort_fn.2).1 hSne
  have hRSrng : RELAT_1.rng S.ResultSort ⊆ S.carrier := fun y hy => by
    obtain ⟨x, hp⟩ := (RELAT_1.rng_iff S.ResultSort y).mp hy
    exact (ZFMISC_1.th87.mp (S.resultSort_fn.1.2 _ hp)).2
  refine ⟨FUNCT_1.id_isFunction S.carrier, FUNCT_1.id_isFunction S.carrier',
    (RELAT_1.th45 (X := S.carrier)).1, (RELAT_1.th45 (X := S.carrier')).1,
    fun _ h => (RELAT_1.th45 (X := S.carrier)).2 ▸ h,
    fun _ h => (RELAT_1.th45 (X := S.carrier')).2 ▸ h, ?_, ?_⟩
  · rw [RELAT_1.th53 hRSfun.1 hRSrng, ← hRSdom, RELAT_1.th52 hRSfun.1]
  · intro o p ho hp hpeq
    have hgo : FUNCT_1.apply (RELAT_1.id S.carrier') o = o :=
      ((FUNCT_1.th17 (FUNCT_1.id_isFunction S.carrier')).mp rfl).2 o ho
    have hpmem : p ∈ FINSEQ_1.finSeqs S.carrier := hpeq ▸ MSUALG_1.theArityOf_mem ho
    have hpfs : FINSEQ_1.isFinSequenceOf S.carrier p := (FINSEQ_1.def11 S.carrier p).mp hpmem
    rw [hgo, ← hpeq, RELAT_1.th53 hp.1 hpfs.2]

/-- `PUA2MSS1:29` — composition of morphisms between many-sorted signatures. -/
theorem th29 {S1 S2 S3 : MSUALG_1.ManySortedSign.{u}} {f1 f2 g1 g2 : TarskiSet.{u}}
    (h1 : formMorphismBetween f1 g1 S1 S2) (h2 : formMorphismBetween f2 g2 S2 S3) :
    formMorphismBetween (RELAT_1.comp f1 f2) (RELAT_1.comp g1 g2) S1 S3 := by
  obtain ⟨hf1, hg1, hdomf1, hdomg1, hrngf1, hrngg1, hRS1, hAr1⟩ := h1
  obtain ⟨hf2, hg2, hdomf2, hdomg2, hrngf2, hrngg2, hRS2, hAr2⟩ := h2
  have hcompf : FUNCT_1.isFunction (RELAT_1.comp f1 f2) := FUNCT_1.comp_isFunction hf1 hf2
  have hcompg : FUNCT_1.isFunction (RELAT_1.comp g1 g2) := FUNCT_1.comp_isFunction hg1 hg2
  have hdomf : RELAT_1.dom (RELAT_1.comp f1 f2) = S1.carrier := by
    rw [RELAT_1.th27 (hdomf2.symm ▸ hrngf1), hdomf1]
  have hdomg : RELAT_1.dom (RELAT_1.comp g1 g2) = S1.carrier' := by
    rw [RELAT_1.th27 (hdomg2.symm ▸ hrngg1), hdomg1]
  have hrngf : RELAT_1.rng (RELAT_1.comp f1 f2) ⊆ S3.carrier :=
    fun y hy => hrngf2 y (RELAT_1.th26 y hy)
  have hrngg : RELAT_1.rng (RELAT_1.comp g1 g2) ⊆ S3.carrier' :=
    fun y hy => hrngg2 y (RELAT_1.th26 y hy)
  refine ⟨hcompf, hcompg, hdomf, hdomg, hrngf, hrngg, ?_, ?_⟩
  · rw [← RELAT_1.th36, hRS1, RELAT_1.th36, hRS2, ← RELAT_1.th36]
  · intro o p ho hp hpeq
    have hf1p : RELAT_1.comp p f1 = FUNCT_1.apply S2.Arity (FUNCT_1.apply g1 o) :=
      hAr1 o p ho hp hpeq
    have hg1o : FUNCT_1.apply g1 o ∈ S2.carrier' :=
      hrngg1 _ ((FUNCT_1.def3 hg1.2).mpr ⟨o, hdomg1.symm ▸ ho, rfl⟩)
    have hgo : FUNCT_1.apply (RELAT_1.comp g1 g2) o = FUNCT_1.apply g2 (FUNCT_1.apply g1 o) :=
      FUNCT_1.th13 hg1.2 hg2.2 (hdomg1.symm ▸ ho)
    rw [hgo, ← RELAT_1.th36]
    exact hAr2 (FUNCT_1.apply g1 o) (RELAT_1.comp p f1) hg1o (FUNCT_1.comp_isFunction hp hf1) hf1p

/-- `PUA2MSS1:def 13` — `S1 is_rougher_than S2`. -/
def isRougherThan (S1 S2 : MSUALG_1.ManySortedSign.{u}) : Prop :=
  ∃ f g, formMorphismBetween f g S2 S1 ∧
    RELAT_1.rng f = S1.carrier ∧ RELAT_1.rng g = S1.carrier'

/-- Reflexivity of `isRougherThan` for non-empty `ManySortedSign`. -/
theorem isRougherThan_refl {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ ∅) :
    isRougherThan S S :=
  ⟨RELAT_1.id S.carrier, RELAT_1.id S.carrier', th28 hSne,
   (RELAT_1.th45 (X := S.carrier)).2, (RELAT_1.th45 (X := S.carrier')).2⟩

/-- `PUA2MSS1:30` — transitivity of `isRougherThan`. -/
theorem th30 {S1 S2 S3 : MSUALG_1.ManySortedSign.{u}}
    (h12 : isRougherThan S1 S2) (h23 : isRougherThan S2 S3) :
    isRougherThan S1 S3 := by
  obtain ⟨f1, g1, hm1, hrf1, hrg1⟩ := h12
  obtain ⟨f2, g2, hm2, hrf2, hrg2⟩ := h23
  refine ⟨RELAT_1.comp f2 f1, RELAT_1.comp g2 g1, th29 hm2 hm1, ?_, ?_⟩
  · have hd : RELAT_1.dom f1 ⊆ RELAT_1.rng f2 := by rw [hm1.2.2.1, hrf2]
    exact (RELAT_1.th28 hd).trans hrf1
  · have hd : RELAT_1.dom g1 ⊆ RELAT_1.rng g2 := by rw [hm1.2.2.2.1, hrg2]
    exact (RELAT_1.th28 hd).trans hrg1


-- ============================================================================
-- Manysorted signature of partial algebra
-- ============================================================================

/-- Operation symbol set of `MSSign(A, P)`:
`{[o, p] : o ∈ dom A.charact, p ∈ P*, product p meets dom Den(o, A)}`. -/
private theorem finSeqs_nonEmpty (D : TarskiSet.{u}) : FINSEQ_1.finSeqs D ≠ ∅ := by
  intro h0
  have hmem : (∅ : TarskiSet.{u}) ∈ FINSEQ_1.finSeqs D :=
    (FINSEQ_1.def11 D ∅).mpr ⟨FINSEQ_1.empty_isFinSequence, fun _ hy => False.elim (mem_empty_false (RELAT_1.th38.2 ▸ hy))⟩
  exact mem_empty_false (h0 ▸ hmem)

noncomputable def MSSignOps (A : UNIALG_1.UAStr.{u}) (P : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (RELAT_1.dom A.charact) (FINSEQ_1.finSeqs P)) (fun z =>
    ∃ o p, o ∈ RELAT_1.dom A.charact ∧ p ∈ FINSEQ_1.finSeqs P ∧ z = TARSKI.pair o p ∧
      ¬ XBOOLE_0.misses (CARD_3.product p) (RELAT_1.dom (DenUA o A)))

theorem mem_MSSignOps_iff {A : UNIALG_1.UAStr.{u}} {P z : TarskiSet.{u}} :
    z ∈ MSSignOps A P ↔
      ∃ o p, o ∈ RELAT_1.dom A.charact ∧ p ∈ FINSEQ_1.finSeqs P ∧ z = TARSKI.pair o p ∧
        ¬ XBOOLE_0.misses (CARD_3.product p) (RELAT_1.dom (DenUA o A)) := by
  constructor
  · intro h; exact ((AXIOMS.sep_iff _ _ _).mp h).2
  · intro ⟨o, p, ho, hp, hz, hm⟩
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hz ▸ ZFMISC_1.th87.mpr ⟨ho, hp⟩, o, p, ho, hp, hz, hm⟩

theorem MSSign_res_ex {A : UNIALG_1.UAStr.{u}} {P : TarskiSet.{u}}
    (hP : isAlgebraPartition A P) (z : TarskiSet.{u}) :
    ∃ r, z ∈ MSSignOps A P →
      r ∈ P ∧ ∃ o p, o ∈ RELAT_1.dom A.charact ∧ p ∈ FINSEQ_1.finSeqs P ∧
        z = TARSKI.pair o p ∧ RELAT_1.image (DenUA o A) (CARD_3.product p) ⊆ r := by
  by_cases hz : z ∈ MSSignOps A P
  · obtain ⟨o, p, ho, hp, hzeq, _⟩ := mem_MSSignOps_iff.mp hz
    have hDen : DenUA o A ∈ RELAT_1.rng A.charact := DenUA_mem_rng ho
    have hpfs : FINSEQ_1.isFinSequenceOf P p := (FINSEQ_1.def11 P p).mp hp
    obtain ⟨r, hrP, hrsub⟩ := (hP.2 (DenUA o A) hDen).1 p hpfs
    exact ⟨r, fun _ => ⟨hrP, o, p, ho, hp, hzeq, hrsub⟩⟩
  · exact ⟨∅, fun h => False.elim (hz h)⟩

/-- `PUA2MSS1:def 14` — `MSSign(A, P)`: many-sorted signature associated to partial algebra `A` and `a_partition P of A`. -/
noncomputable def MSSign (A : UNIALG_1.UAStr.{u}) (P : TarskiSet.{u})
    (hP : isAlgebraPartition A P) : MSUALG_1.ManySortedSign.{u} :=
  let O := MSSignOps A P
  let Ar := PBOOLE.msLambda O (fun z => XTUPLE_0.snd z)
  let RS := PBOOLE.msLambda O (fun z => Classical.choose (MSSign_res_ex hP z))
  have hAr_ms := PBOOLE.msLambda_isManySortedSet O (fun z => XTUPLE_0.snd z)
  have hRS_ms := PBOOLE.msLambda_isManySortedSet O (fun z => Classical.choose (MSSign_res_ex hP z))
  have hAr_fn : FUNCT_2.isFunctionOf Ar O (FINSEQ_1.finSeqs P) := by
    refine FUNCT_2.functionOf_of hAr_ms.1 hAr_ms.2 fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := (FUNCT_1.def3 hAr_ms.1.2).mp hy
    have hzO : z ∈ O := hAr_ms.2 ▸ hz
    rw [PBOOLE.msLambda_apply _ hzO]
    obtain ⟨o, p, _, hp, rfl, _⟩ := mem_MSSignOps_iff.mp hzO
    rwa [XTUPLE_0.snd_pair]
  have hRS_fn : FUNCT_2.isFunctionOf RS O P := by
    refine FUNCT_2.functionOf_of hRS_ms.1 hRS_ms.2 fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := (FUNCT_1.def3 hRS_ms.1.2).mp hy
    have hzO : z ∈ O := hRS_ms.2 ▸ hz
    rw [PBOOLE.msLambda_apply _ hzO]
    exact (Classical.choose_spec (MSSign_res_ex hP z) hzO).1
  ⟨⟨⟨P⟩, O⟩, Ar, RS, hAr_fn, hRS_fn⟩

/-- `PUA2MSS1:def 14` characterization of `MSSign(A, P)`. -/
theorem def14 {A : UNIALG_1.UAStr.{u}} {P : TarskiSet.{u}} (hP : isAlgebraPartition A P) :
    (MSSign A P hP).carrier = P ∧
    (MSSign A P hP).carrier' = MSSignOps A P ∧
    ∀ o p, o ∈ RELAT_1.dom A.charact → p ∈ FINSEQ_1.finSeqs P →
      ¬ XBOOLE_0.misses (CARD_3.product p) (RELAT_1.dom (DenUA o A)) →
      FUNCT_1.apply (MSSign A P hP).Arity (TARSKI.pair o p) = p ∧
      RELAT_1.image (DenUA o A) (CARD_3.product p) ⊆
        FUNCT_1.apply (MSSign A P hP).ResultSort (TARSKI.pair o p) := by
  refine ⟨rfl, rfl, fun o p ho hp hm => ?_⟩
  have hzO : TARSKI.pair o p ∈ MSSignOps A P := mem_MSSignOps_iff.mpr ⟨o, p, ho, hp, rfl, hm⟩
  constructor
  · change FUNCT_1.apply (PBOOLE.msLambda (MSSignOps A P) (fun z => XTUPLE_0.snd z)) (TARSKI.pair o p) = p
    rw [PBOOLE.msLambda_apply _ hzO, XTUPLE_0.snd_pair]
  · change RELAT_1.image (DenUA o A) (CARD_3.product p) ⊆
      FUNCT_1.apply (PBOOLE.msLambda (MSSignOps A P) (fun z => Classical.choose (MSSign_res_ex hP z))) (TARSKI.pair o p)
    rw [PBOOLE.msLambda_apply _ hzO]
    obtain ⟨_, o', p', _, _, hpair, hsub⟩ := Classical.choose_spec (MSSign_res_ex hP (TARSKI.pair o p)) hzO
    have ⟨ho', hp'⟩ := XTUPLE_0.th1 hpair
    subst ho'; subst hp'
    exact hsub

/-- Uniqueness of `MSSign(A, P)`. -/
theorem MSSign_uniq {A : UNIALG_1.UAStr.{u}} {P : TarskiSet.{u}}
    (hP : isAlgebraPartition A P) (hPne : P ≠ ∅)
    {S1 S2 : MSUALG_1.ManySortedSign.{u}}
    (hS1c : S1.carrier = P) (hS1o : S1.carrier' = MSSignOps A P)
    (hS1p : ∀ o p, o ∈ RELAT_1.dom A.charact → p ∈ FINSEQ_1.finSeqs P →
      ¬ XBOOLE_0.misses (CARD_3.product p) (RELAT_1.dom (DenUA o A)) →
      FUNCT_1.apply S1.Arity (TARSKI.pair o p) = p ∧
      RELAT_1.image (DenUA o A) (CARD_3.product p) ⊆ FUNCT_1.apply S1.ResultSort (TARSKI.pair o p))
    (hS2c : S2.carrier = P) (hS2o : S2.carrier' = MSSignOps A P)
    (hS2p : ∀ o p, o ∈ RELAT_1.dom A.charact → p ∈ FINSEQ_1.finSeqs P →
      ¬ XBOOLE_0.misses (CARD_3.product p) (RELAT_1.dom (DenUA o A)) →
      FUNCT_1.apply S2.Arity (TARSKI.pair o p) = p ∧
      RELAT_1.image (DenUA o A) (CARD_3.product p) ⊆ FUNCT_1.apply S2.ResultSort (TARSKI.pair o p)) :
    S1 = S2 := by
  have hAr_eq : S1.Arity = S2.Arity := by
    have hd1 : RELAT_1.dom S1.Arity = MSSignOps A P := by
      rw [← hS1o]; exact ((FUNCT_2.def1 _ _ _).mp S1.arity_fn.2).1 (finSeqs_nonEmpty S1.carrier)
    have hd2 : RELAT_1.dom S2.Arity = MSSignOps A P := by
      rw [← hS2o]; exact ((FUNCT_2.def1 _ _ _).mp S2.arity_fn.2).1 (finSeqs_nonEmpty S2.carrier)
    refine FUNCT_1.th2 S1.arity_fn.1.1 S2.arity_fn.1.1 (hd1.trans hd2.symm) fun z hz => ?_
    obtain ⟨o, p, ho, hp, rfl, hm⟩ := mem_MSSignOps_iff.mp (hd1 ▸ hz)
    rw [(hS1p o p ho hp hm).1, (hS2p o p ho hp hm).1]
  have hRS_eq : S1.ResultSort = S2.ResultSort := by
    have hd1 : RELAT_1.dom S1.ResultSort = MSSignOps A P := by
      rw [← hS1o]; exact ((FUNCT_2.def1 _ _ _).mp S1.resultSort_fn.2).1 (hS1c.symm ▸ hPne)
    have hd2 : RELAT_1.dom S2.ResultSort = MSSignOps A P := by
      rw [← hS2o]; exact ((FUNCT_2.def1 _ _ _).mp S2.resultSort_fn.2).1 (hS2c.symm ▸ hPne)
    refine FUNCT_1.th2 S1.resultSort_fn.1.1 S2.resultSort_fn.1.1 (hd1.trans hd2.symm) fun z hz => ?_
    have hzO : z ∈ MSSignOps A P := hd1 ▸ hz
    obtain ⟨o, p, ho, hp, rfl, hm⟩ := mem_MSSignOps_iff.mp hzO
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hm
    have ⟨hxp, hxd⟩ := mem_inter_iff.mp hx
    have hffun : FUNCT_1.isFunction (DenUA o A) := isOperation_isFunction (DenUA_mem_rng ho)
    have hfx_im : FUNCT_1.apply (DenUA o A) x ∈ RELAT_1.image (DenUA o A) (CARD_3.product p) :=
      (FUNCT_1.def6 hffun.2).mpr ⟨x, hxd, hxp, rfl⟩
    have h1 : FUNCT_1.apply (DenUA o A) x ∈ FUNCT_1.apply S1.ResultSort (TARSKI.pair o p) :=
      (hS1p o p ho hp hm).2 _ hfx_im
    have h2 : FUNCT_1.apply (DenUA o A) x ∈ FUNCT_1.apply S2.ResultSort (TARSKI.pair o p) :=
      (hS2p o p ho hp hm).2 _ hfx_im
    have hr1 : FUNCT_1.apply S1.ResultSort (TARSKI.pair o p) ∈ P :=
      hS1c ▸ FUNCT_2.th5 S1.resultSort_fn (hS1c.symm ▸ hPne) (hS1o.symm ▸ hzO)
    have hr2 : FUNCT_1.apply S2.ResultSort (TARSKI.pair o p) ∈ P :=
      hS2c ▸ FUNCT_2.th5 S2.resultSort_fn (hS2c.symm ▸ hPne) (hS2o.symm ▸ hzO)
    exact lm3 hP.1 h1 hr1 h2 hr2
  rcases S1 with ⟨⟨⟨c1⟩, o1⟩, a1, r1, _, _⟩
  rcases S2 with ⟨⟨⟨c2⟩, o2⟩, a2, r2, _, _⟩
  dsimp only at hS1c hS1o hS2c hS2o hAr_eq hRS_eq
  have hc : c1 = c2 := hS1c.trans hS2c.symm
  have ho : o1 = o2 := hS1o.trans hS2o.symm
  subst hc; subst ho; subst hAr_eq; subst hRS_eq
  rfl

/-- Cluster registration: `MSSign(A, P)` is non-empty and non-void for non-empty partial `UAStr` `A`. -/
theorem MSSign_nonEmpty_nonVoid {A : UNIALG_1.UAStr.{u}} {P : TarskiSet.{u}}
    (hAne : UNIALG_1.isNonEmptyUAStr A) (hP : isAlgebraPartition A P) :
    (MSSign A P hP).carrier ≠ ∅ ∧ (MSSign A P hP).carrier' ≠ ∅ := by
  have hAcne : A.carrier ≠ ∅ := nonEmptyUAStr_carrier_nonempty hAne
  have hPne : P ≠ ∅ := fun h0 => by
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hAcne
    have hU : TARSKI.union P = A.carrier := hP.1.2.1
    rw [← hU, h0] at hx
    obtain ⟨Y, _, hY⟩ := mem_Union_iff.mp hx
    exact mem_empty_false hY
  refine ⟨hPne, ?_⟩
  have hdomne : RELAT_1.dom A.charact ≠ ∅ := fun h0 =>
    hAne.1 (RELAT_1.th41 A.charact_isPFuncFinSequence.1.1.1 (Or.inl h0))
  obtain ⟨g, hg⟩ := XBOOLE_0.th7 hdomne
  have hDeng_mem : DenUA g A ∈ RELAT_1.rng A.charact := DenUA_mem_rng hg
  have hDeng_ne : DenUA g A ≠ ∅ := hAne.2 g hg
  have hdom_ne : RELAT_1.dom (DenUA g A) ≠ ∅ := fun h0 =>
    hDeng_ne (RELAT_1.th41 (isOperation_isFunction hDeng_mem).1 (Or.inl h0))
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hdom_ne
  have hxfs : FINSEQ_1.isFinSequenceOf A.carrier x :=
    (FINSEQ_1.def11 A.carrier x).mp ((isOperation_isPartFunc hDeng_mem).2.1 x hx)
  obtain ⟨q, hq, hxq⟩ := th7 hP.1 hxfs
  have hm : ¬ XBOOLE_0.misses (CARD_3.product q) (RELAT_1.dom (DenUA g A)) := fun hmiss =>
    mem_empty_false (hmiss ▸ mem_inter_iff.mpr ⟨hxq, hx⟩)
  have hpair : TARSKI.pair g q ∈ (MSSign A P hP).carrier' :=
    mem_MSSignOps_iff.mpr ⟨g, q, hg, (FINSEQ_1.def11 P q).mpr hq, rfl, hm⟩
  intro h0
  exact mem_empty_false (h0 ▸ hpair)

/-- Redefinition coherence: `o`1 ∈ dom A.charact` and `o`2 ∈ P*` for `o ∈ (MSSign(A, P)).carrier'`. -/
theorem MSSign_oper_fst_snd {A : UNIALG_1.UAStr.{u}} {P o : TarskiSet.{u}}
    (hP : isAlgebraPartition A P) (ho : o ∈ (MSSign A P hP).carrier') :
    XTUPLE_0.fst o ∈ RELAT_1.dom A.charact ∧ XTUPLE_0.snd o ∈ FINSEQ_1.finSeqs P := by
  obtain ⟨f, p, hf, hp, rfl, _⟩ := mem_MSSignOps_iff.mp ho
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨hf, hp⟩

/-- `PUA2MSS1:def 15` — `A can_be_characterized_by S, G, P`. -/
def canBeCharacterizedBy3 (A : UNIALG_1.UAStr.{u}) (S : MSUALG_1.ManySortedSign.{u})
    (G : MSUALG_1.MSAlgebra S) (P : TarskiSet.{u}) : Prop :=
  isAlgebraIndexedPartition A G.Sorts ∧
  isIndexedPartition S.carrier' P ∧
  RELAT_1.dom P = RELAT_1.dom A.charact ∧
  ∀ o, o ∈ RELAT_1.dom A.charact →
    isIndexedPartition (DenUA o A) (RELAT_1.restrict G.Charact (FUNCT_1.apply P o))

/-- `PUA2MSS1:def 16` — `A can_be_characterized_by S`. -/
def canBeCharacterizedBy (A : UNIALG_1.UAStr.{u}) (S : MSUALG_1.ManySortedSign.{u}) : Prop :=
  ∃ (G : MSUALG_1.MSAlgebra S) (P : TarskiSet.{u}), canBeCharacterizedBy3 A S G P

/-- `PUA2MSS1:31` — for any non-empty partial `UAStr` `A` and `a_partition P of A`,
`A can_be_characterized_by MSSign(A, P)`. -/
theorem th31 {A : UNIALG_1.UAStr.{u}} {P : TarskiSet.{u}}
    (hAne : UNIALG_1.isNonEmptyUAStr A) (hP : isAlgebraPartition A P) :
    canBeCharacterizedBy A (MSSign A P hP) := by
  let S := MSSign A P hP
  have hZms : PBOOLE.isManySortedSet S.carrier (RELAT_1.id P) :=
    ⟨FUNCT_1.id_isFunction P, (RELAT_1.th45 (X := P)).1⟩
  let D := PBOOLE.msLambda S.carrier' (fun o =>
    RELAT_1.restrict (DenUA (XTUPLE_0.fst o) A) (CARD_3.product (XTUPLE_0.snd o)))
  have hDms := PBOOLE.msLambda_isManySortedSet S.carrier' (fun o =>
    RELAT_1.restrict (DenUA (XTUPLE_0.fst o) A) (CARD_3.product (XTUPLE_0.snd o)))
  have hDmsf : PBOOLE.isManySortedFunctionOf S.carrier'
      (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (RELAT_1.id P)))
      (RELAT_1.comp S.ResultSort (RELAT_1.id P)) D := by
    refine ⟨hDms, fun x hx => ?_⟩
    obtain ⟨o, p, ho, hp, rfl, hm⟩ := mem_MSSignOps_iff.mp hx
    rw [PBOOLE.msLambda_apply _ hx, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    have hpfs : FINSEQ_1.isFinSequenceOf P p := (FINSEQ_1.def11 P p).mp hp
    have hAr : FUNCT_1.apply S.Arity (TARSKI.pair o p) = p := (def14 hP).2.2 o p ho hp hm |>.1
    have hRS_sub : RELAT_1.image (DenUA o A) (CARD_3.product p) ⊆
        FUNCT_1.apply S.ResultSort (TARSKI.pair o p) := (def14 hP).2.2 o p ho hp hm |>.2
    have hDomEq : FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (RELAT_1.id P)))
        (TARSKI.pair o p) = CARD_3.product p := by
      have hM := FINSEQ_2.manySortedProd_isManySortedSet S.carrier (RELAT_1.id P)
      have hdom := (MSUALG_1.comp_isManySortedSet (finSeqs_nonEmpty S.carrier) S.arity_fn hM).2
      rw [FUNCT_1.th12 (FUNCT_2.functionOf_isFunction S.arity_fn).2 hM.1.2 (hdom.symm ▸ hx)]
      rw [hAr]; change FUNCT_1.apply (FINSEQ_2.manySortedProd P (RELAT_1.id P)) p = CARD_3.product p; rw [FINSEQ_2.def5 hp, RELAT_1.th53 hpfs.1.1.1 hpfs.2]
    have hRngEq : FUNCT_1.apply (RELAT_1.comp S.ResultSort (RELAT_1.id P)) (TARSKI.pair o p) =
        FUNCT_1.apply S.ResultSort (TARSKI.pair o p) := by
      have hRSrng : RELAT_1.rng S.ResultSort ⊆ P := fun y hy => by
        obtain ⟨k, hkp⟩ := (RELAT_1.rng_iff S.ResultSort y).mp hy
        exact (ZFMISC_1.th87.mp (S.resultSort_fn.1.2 _ hkp)).2
      rw [RELAT_1.th53 (FUNCT_2.functionOf_isFunction S.resultSort_fn).1 hRSrng]
    rw [hDomEq, hRngEq]
    have hDen_fun : FUNCT_1.isFunction (DenUA o A) := isOperation_isFunction (DenUA_mem_rng ho)
    have hprod_sub : CARD_3.product p ⊆ RELAT_1.dom (DenUA o A) :=
      (hP.2 (DenUA o A) (DenUA_mem_rng ho)).2 p hpfs hm
    have hres_fun : FUNCT_1.isFunction (RELAT_1.restrict (DenUA o A) (CARD_3.product p)) :=
      FUNCT_1.restrict_isFunction hDen_fun
    have hres_dom : RELAT_1.dom (RELAT_1.restrict (DenUA o A) (CARD_3.product p)) = CARD_3.product p :=
      RELAT_1.th62 hprod_sub
    have hres_rng : RELAT_1.rng (RELAT_1.restrict (DenUA o A) (CARD_3.product p)) ⊆
        FUNCT_1.apply S.ResultSort (TARSKI.pair o p) := by
      rw [RELAT_1.th115]
      exact hRS_sub
    exact FUNCT_2.functionOf_of hres_fun hres_dom hres_rng
  let G : MSUALG_1.MSAlgebra S := ⟨⟨RELAT_1.id P, hZms⟩, D, hDmsf⟩
  let Q := PBOOLE.msLambda (RELAT_1.dom A.charact) (fun o =>
    AXIOMS.sep S.carrier' (fun a => XTUPLE_0.fst a = o))
  have hQms := PBOOLE.msLambda_isManySortedSet (RELAT_1.dom A.charact) (fun o =>
    AXIOMS.sep S.carrier' (fun a => XTUPLE_0.fst a = o))
  have hQne : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng Q := by
    intro h0
    obtain ⟨o, ho, heq⟩ := (FUNCT_1.def3 hQms.1.2).mp h0
    have hoD : o ∈ RELAT_1.dom A.charact := hQms.2 ▸ ho
    rw [PBOOLE.msLambda_apply _ hoD] at heq
    have hDeno : DenUA o A ∈ RELAT_1.rng A.charact := DenUA_mem_rng hoD
    have hDeno_ne : DenUA o A ≠ ∅ := hAne.2 o hoD
    have hdom_ne : RELAT_1.dom (DenUA o A) ≠ ∅ := fun h =>
      hDeno_ne (RELAT_1.th41 (isOperation_isFunction hDeno).1 (Or.inl h))
    obtain ⟨y, hy⟩ := XBOOLE_0.th7 hdom_ne
    have hyfs : FINSEQ_1.isFinSequenceOf A.carrier y :=
      (FINSEQ_1.def11 A.carrier y).mp ((isOperation_isPartFunc hDeno).2.1 y hy)
    obtain ⟨f, hf, hyf⟩ := th7 hP.1 hyfs
    have hm : ¬ XBOOLE_0.misses (CARD_3.product f) (RELAT_1.dom (DenUA o A)) := fun hmiss =>
      mem_empty_false (hmiss ▸ mem_inter_iff.mpr ⟨hyf, hy⟩)
    have hpair : TARSKI.pair o f ∈ S.carrier' :=
      mem_MSSignOps_iff.mpr ⟨o, f, hoD, (FINSEQ_1.def11 P f).mpr hf, rfl, hm⟩
    have hmem : TARSKI.pair o f ∈ AXIOMS.sep S.carrier' (fun a => XTUPLE_0.fst a = o) :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨hpair, XTUPLE_0.fst_pair o f⟩
    exact mem_empty_false (heq.symm ▸ hmem)
  have hQU : CARD_3.Union Q = S.carrier' := by
    apply subset_antisymm
    · intro x hx
      rw [CARD_3.def4] at hx
      obtain ⟨Y, hxY, hYr⟩ := mem_Union_iff.mp hx
      obtain ⟨o, ho, rfl⟩ := (FUNCT_1.def3 hQms.1.2).mp hYr
      have hoD : o ∈ RELAT_1.dom A.charact := hQms.2 ▸ ho
      rw [PBOOLE.msLambda_apply _ hoD] at hxY
      exact ((AXIOMS.sep_iff _ _ _).mp hxY).1
    · intro x hx
      have ⟨hfst, _⟩ := MSSign_oper_fst_snd hP hx
      rw [CARD_3.def4]
      refine mem_Union_iff.mpr ⟨FUNCT_1.apply Q (XTUPLE_0.fst x), ?_,
        (FUNCT_1.def3 hQms.1.2).mpr ⟨XTUPLE_0.fst x, hQms.2.symm ▸ hfst, rfl⟩⟩
      rw [PBOOLE.msLambda_apply _ hfst]
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hx, rfl⟩
  have hQdisj : ∀ x y, x ∈ RELAT_1.dom Q → y ∈ RELAT_1.dom Q → x ≠ y →
      XBOOLE_0.misses (FUNCT_1.apply Q x) (FUNCT_1.apply Q y) := by
    intro x y hx hy hxy
    have hxD : x ∈ RELAT_1.dom A.charact := hQms.2 ▸ hx
    have hyD : y ∈ RELAT_1.dom A.charact := hQms.2 ▸ hy
    apply Classical.byContradiction; intro hne
    obtain ⟨z, hz⟩ := XBOOLE_0.th7 hne
    have ⟨hz1, hz2⟩ := mem_inter_iff.mp hz
    rw [PBOOLE.msLambda_apply _ hxD] at hz1
    rw [PBOOLE.msLambda_apply _ hyD] at hz2
    exact hxy (((AXIOMS.sep_iff _ _ _).mp hz1).2.symm.trans ((AXIOMS.sep_iff _ _ _).mp hz2).2)
  have hQidx : isIndexedPartition S.carrier' Q := th14 hQms.1 hQne hQU hQdisj
  refine ⟨G, Q, ⟨id_isIndexedPartition hP.1, ?_⟩, hQidx, hQms.2, fun o ho => ?_⟩
  · change isAlgebraPartition A (RELAT_1.rng (RELAT_1.id P))
    rw [(RELAT_1.th45 (X := P)).2]; exact hP
  · have hDen_fun : FUNCT_1.isFunction (DenUA o A) := isOperation_isFunction (DenUA_mem_rng ho)
    have hPP : EQREL_1.isPartition (FINSEQ_1.finSeqs A.carrier)
        (AXIOMS.sep (ZFMISC_1.bool (FINSEQ_1.finSeqs A.carrier))
          (fun B => ∃ p, p ∈ FINSEQ_1.finSeqs P ∧ B = CARD_3.product p)) := th9 hP.1
    let PP := AXIOMS.sep (ZFMISC_1.bool (FINSEQ_1.finSeqs A.carrier))
      (fun B => ∃ p, p ∈ FINSEQ_1.finSeqs P ∧ B = CARD_3.product p)
    have hdom_sub : RELAT_1.dom (DenUA o A) ⊆ FINSEQ_1.finSeqs A.carrier :=
      (isOperation_isPartFunc (DenUA_mem_rng ho)).2.1
    have hQQ : EQREL_1.isPartition (RELAT_1.dom (DenUA o A))
        (AXIOMS.sep (ZFMISC_1.bool (RELAT_1.dom (DenUA o A)))
          (fun B => ∃ a, a ∈ PP ∧ ¬ XBOOLE_0.misses a (RELAT_1.dom (DenUA o A)) ∧ B = a ∩ RELAT_1.dom (DenUA o A))) :=
      th11 hdom_sub hPP
    let QQ := AXIOMS.sep (ZFMISC_1.bool (RELAT_1.dom (DenUA o A)))
      (fun B => ∃ a, a ∈ PP ∧ ¬ XBOOLE_0.misses a (RELAT_1.dom (DenUA o A)) ∧ B = a ∩ RELAT_1.dom (DenUA o A))
    have hRR : EQREL_1.isPartition (DenUA o A)
        (AXIOMS.sep (ZFMISC_1.bool (DenUA o A))
          (fun B => ∃ a, a ∈ QQ ∧ B = RELAT_1.restrict (DenUA o A) a)) :=
      th12 hDen_fun hQQ
    let RR := AXIOMS.sep (ZFMISC_1.bool (DenUA o A))
      (fun B => ∃ a, a ∈ QQ ∧ B = RELAT_1.restrict (DenUA o A) a)
    let Qo := FUNCT_1.apply Q o
    have hQo_eq : Qo = AXIOMS.sep S.carrier' (fun a => XTUPLE_0.fst a = o) :=
      PBOOLE.msLambda_apply _ ho
    have hQo_sub : Qo ⊆ S.carrier' := fun x hx => ((AXIOMS.sep_iff _ _ _).mp (hQo_eq ▸ hx)).1
    let F := RELAT_1.restrict D Qo
    have hFfun : FUNCT_1.isFunction F := FUNCT_1.restrict_isFunction hDms.1
    have hFdom : RELAT_1.dom F = Qo := RELAT_1.th62 (hDms.2.symm ▸ hQo_sub)
    have hFrng_sub : RELAT_1.rng F ⊆ RR := by
      intro y hy
      obtain ⟨x, hxF, rfl⟩ := (FUNCT_1.def3 hFfun.2).mp hy
      have hxQo : x ∈ Qo := hFdom ▸ hxF
      have ⟨hxS, hxfst⟩ := (AXIOMS.sep_iff _ _ _).mp (hQo_eq ▸ hxQo)
      obtain ⟨o', p, ho', hp, rfl, hm⟩ := mem_MSSignOps_iff.mp hxS
      rw [XTUPLE_0.fst_pair] at hxfst
      subst hxfst
      have hpfs : FINSEQ_1.isFinSequenceOf P p := (FINSEQ_1.def11 P p).mp hp
      have hprod_sub : CARD_3.product p ⊆ RELAT_1.dom (DenUA o' A) :=
        (hP.2 (DenUA o' A) (DenUA_mem_rng ho')).2 p hpfs hm
      have hFx : FUNCT_1.apply F (TARSKI.pair o' p) = RELAT_1.restrict (DenUA o' A) (CARD_3.product p) := by
        rw [FUNCT_1.th47 hDms.1.2 hxF, PBOOLE.msLambda_apply _ hxS, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      rw [hFx]
      have hprod_sub_fin : CARD_3.product p ⊆ FINSEQ_1.finSeqs A.carrier :=
        fun z hz => hdom_sub z (hprod_sub z hz)
      have hprod_PP : CARD_3.product p ∈ PP :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hprod_sub_fin, p, hp, rfl⟩
      have hinter_eq : CARD_3.product p ∩ RELAT_1.dom (DenUA o' A) = CARD_3.product p :=
        XBOOLE_1.th28 hprod_sub
      have hprod_QQ : CARD_3.product p ∈ QQ :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hprod_sub, CARD_3.product p, hprod_PP, hm, hinter_eq.symm⟩
      have hres_sub : RELAT_1.restrict (DenUA o' A) (CARD_3.product p) ⊆ DenUA o' A :=
        RELAT_1.th59
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hres_sub, CARD_3.product p, hprod_QQ, rfl⟩
    have hRR_sub : RR ⊆ RELAT_1.rng F := by
      intro y hy
      obtain ⟨_, a, haQQ, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hy
      obtain ⟨_, b, hbPP, hbm, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp haQQ
      obtain ⟨_, p, hp, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hbPP
      have hpfs : FINSEQ_1.isFinSequenceOf P p := (FINSEQ_1.def11 P p).mp hp
      have hprod_sub : CARD_3.product p ⊆ RELAT_1.dom (DenUA o A) :=
        (hP.2 (DenUA o A) (DenUA_mem_rng ho)).2 p hpfs hbm
      have hinter_eq : CARD_3.product p ∩ RELAT_1.dom (DenUA o A) = CARD_3.product p :=
        XBOOLE_1.th28 hprod_sub
      rw [hinter_eq]
      have hpairS : TARSKI.pair o p ∈ S.carrier' := mem_MSSignOps_iff.mpr ⟨o, p, ho, hp, rfl, hbm⟩
      have hpairQo : TARSKI.pair o p ∈ Qo := by
        rw [hQo_eq]; exact (AXIOMS.sep_iff _ _ _).mpr ⟨hpairS, XTUPLE_0.fst_pair o p⟩
      have hpairF : TARSKI.pair o p ∈ RELAT_1.dom F := hFdom.symm ▸ hpairQo
      refine (FUNCT_1.def3 hFfun.2).mpr ⟨TARSKI.pair o p, hpairF, ?_⟩
      rw [FUNCT_1.th47 hDms.1.2 hpairF, PBOOLE.msLambda_apply _ hpairS, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    have hFinj : FUNCT_1.isOneToOne F := by
      intro x1 x2 hx1 hx2 hval
      have ⟨hx1S, hx1fst⟩ := (AXIOMS.sep_iff _ _ _).mp (hQo_eq ▸ hFdom ▸ hx1)
      have ⟨hx2S, hx2fst⟩ := (AXIOMS.sep_iff _ _ _).mp (hQo_eq ▸ hFdom ▸ hx2)
      obtain ⟨o1, p1, ho1, hp1, rfl, hm1⟩ := mem_MSSignOps_iff.mp hx1S
      obtain ⟨o2, p2, ho2, hp2, rfl, hm2⟩ := mem_MSSignOps_iff.mp hx2S
      rw [XTUPLE_0.fst_pair] at hx1fst hx2fst
      rw [FUNCT_1.th47 hDms.1.2 hx1, FUNCT_1.th47 hDms.1.2 hx2,
          PBOOLE.msLambda_apply _ hx1S, PBOOLE.msLambda_apply _ hx2S,
          XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair,
          hx1fst, hx2fst] at hval
      rw [hx1fst] at hm1
      rw [hx2fst] at hm2
      have hp1fs : FINSEQ_1.isFinSequenceOf P p1 := (FINSEQ_1.def11 P p1).mp hp1
      have hp2fs : FINSEQ_1.isFinSequenceOf P p2 := (FINSEQ_1.def11 P p2).mp hp2
      have hsub1 : CARD_3.product p1 ⊆ RELAT_1.dom (DenUA o A) :=
        (hP.2 (DenUA o A) (DenUA_mem_rng ho)).2 p1 hp1fs hm1
      have hsub2 : CARD_3.product p2 ⊆ RELAT_1.dom (DenUA o A) :=
        (hP.2 (DenUA o A) (DenUA_mem_rng ho)).2 p2 hp2fs hm2
      have hpeq : CARD_3.product p1 = CARD_3.product p2 := by
        rw [← RELAT_1.th62 hsub1, hval, RELAT_1.th62 hsub2]
      have hP0 : (∅ : TarskiSet.{u}) ∉ P := fun h0 => (hP.1.2.2 ∅ h0).1 rfl
      have hp1ne : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng p1 := fun h0 => hP0 (hp1fs.2 ∅ h0)
      have hp2ne : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng p2 := fun h0 => hP0 (hp2fs.2 ∅ h0)
      have hp12 : p1 = p2 := th2 hp1fs.1.1 hp2fs.1.1 hp1ne hp2ne hpeq
      rw [hx1fst, hx2fst, hp12]
    exact th15 hRR (FUNCT_2.functionOf_of hFfun hFdom hFrng_sub) hRR_sub hFinj

/-- `PUA2MSS1:32` — if `A can_be_characterized_by S, G, Q`, then for any `o ∈ dom A.charact` and
`r : FinSequence of rng G.Sorts` with `product r ⊆ dom Den(o, A)`, there exists `s ∈ Q.o`
with `G.Sorts * the_arity_of s = r`. -/
theorem th32 {A : UNIALG_1.UAStr.{u}} {S : MSUALG_1.ManySortedSign.{u}}
    {G : MSUALG_1.MSAlgebra S} {Q : TarskiSet.{u}}
    (hSne : S.carrier ≠ ∅) (hchar : canBeCharacterizedBy3 A S G Q)
    {o r : TarskiSet.{u}} (ho : o ∈ RELAT_1.dom A.charact)
    (hr : FINSEQ_1.isFinSequenceOf (RELAT_1.rng G.Sorts) r)
    (hsub : CARD_3.product r ⊆ RELAT_1.dom (DenUA o A)) :
    ∃ s, s ∈ S.carrier' ∧ RELAT_1.comp (MSUALG_1.theArityOf S s) G.Sorts = r ∧ s ∈ FUNCT_1.apply Q o := by
  obtain ⟨hGS, hQidx, hQdom, hCh⟩ := hchar
  have hP_idx : isIndexedPartition (DenUA o A) (RELAT_1.restrict G.Charact (FUNCT_1.apply Q o)) := hCh o ho
  have hR0 : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng G.Sorts := fun h0 => (hGS.2.1.2.2 ∅ h0).1 rfl
  have hrne : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng r := fun h0 => hR0 (hr.2 ∅ h0)
  obtain ⟨h, hh⟩ := product_nonempty_of_nonempty hr.1.1 hrne
  have hhdom : h ∈ RELAT_1.dom (DenUA o A) := hsub h hh
  have hDen_fun : FUNCT_1.isFunction (DenUA o A) := isOperation_isFunction (DenUA_mem_rng ho)
  have hpair_mem : TARSKI.pair h (FUNCT_1.apply (DenUA o A) h) ∈ DenUA o A :=
    (FUNCT_1.th1 hDen_fun.2).mpr ⟨hhdom, rfl⟩
  let P := RELAT_1.restrict G.Charact (FUNCT_1.apply Q o)
  let s := indexOf P (TARSKI.pair h (FUNCT_1.apply (DenUA o A) h))
  have ⟨hsdom, hsmem⟩ := def3 hP_idx hpair_mem
  have hQo_rng : FUNCT_1.apply Q o ∈ RELAT_1.rng Q :=
    (FUNCT_1.def3 hQidx.1.2).mpr ⟨o, hQdom.symm ▸ ho, rfl⟩
  have hQo_sub : FUNCT_1.apply Q o ⊆ S.carrier' :=
    (ZFMISC_1.def1 S.carrier' _).mp (hQidx.2.1.1 _ hQo_rng)
  have hPdom : RELAT_1.dom P = FUNCT_1.apply Q o :=
    RELAT_1.th62 (G.charact_msf.1.2.symm ▸ hQo_sub)
  have hsQo : s ∈ FUNCT_1.apply Q o := hPdom ▸ hsdom
  have hsS : s ∈ S.carrier' := hQo_sub s hsQo
  have hPs : FUNCT_1.apply P s = MSUALG_1.Den s G := FUNCT_1.th47 G.charact_msf.1.1.2 hsdom
  have hpair_Den : TARSKI.pair h (FUNCT_1.apply (DenUA o A) h) ∈ MSUALG_1.Den s G := hPs ▸ hsmem
  have hh_domDen : h ∈ RELAT_1.dom (MSUALG_1.Den s G) :=
    (RELAT_1.dom_iff (MSUALG_1.Den s G) h).mpr ⟨_, hpair_Den⟩
  have hRes_ne : MSUALG_1.Result s G ≠ ∅ := by
    rw [MSUALG_1.Result_eq hSne hsS]
    have hts : MSUALG_1.theResultSortOf S s ∈ S.carrier := MSUALG_1.theResultSortOf_mem hSne hsS
    have hmem : FUNCT_1.apply G.Sorts (MSUALG_1.theResultSortOf S s) ∈ RELAT_1.rng G.Sorts :=
      (FUNCT_1.def3 G.sorts_ms.1.2).mpr ⟨_, G.sorts_ms.2.symm ▸ hts, rfl⟩
    exact fun h0 => hR0 (h0 ▸ hmem)
  have hdomDen_eq : RELAT_1.dom (MSUALG_1.Den s G) = MSUALG_1.Args s G :=
    ((FUNCT_2.def1 _ _ _).mp (MSUALG_1.Den_isFunctionOf hsS).2).1 hRes_ne
  have hh_Args : h ∈ CARD_3.product (RELAT_1.comp (MSUALG_1.theArityOf S s) G.Sorts) := by
    rw [← MSUALG_1.Args_eq hsS, ← hdomDen_eq]; exact hh_domDen
  let q := RELAT_1.comp (MSUALG_1.theArityOf S s) G.Sorts
  have hSG_fn : FUNCT_2.isFunctionOf G.Sorts S.carrier (RELAT_1.rng G.Sorts) :=
    FUNCT_2.functionOf_of G.sorts_ms.1 G.sorts_ms.2 (fun _ hy => hy)
  have hRne : RELAT_1.rng G.Sorts ≠ ∅ := by
    obtain ⟨c, hc⟩ := XBOOLE_0.th7 hSne
    intro h0
    exact mem_empty_false (h0 ▸ (FUNCT_1.def3 G.sorts_ms.1.2).mpr ⟨c, G.sorts_ms.2.symm ▸ hc, rfl⟩)
  have har_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S s) :=
    (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem hsS)
  have hq_fs : FINSEQ_1.isFinSequenceOf (RELAT_1.rng G.Sorts) q :=
    lm2 hRne har_fs hSG_fn
  have hPart := th9 hGS.2.1
  let Part := AXIOMS.sep (ZFMISC_1.bool (FINSEQ_1.finSeqs A.carrier))
    (fun B => ∃ t, t ∈ FINSEQ_1.finSeqs (RELAT_1.rng G.Sorts) ∧ B = CARD_3.product t)
  have hprod_in : ∀ t, FINSEQ_1.isFinSequenceOf (RELAT_1.rng G.Sorts) t → CARD_3.product t ∈ Part := by
    intro t ht
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr fun g hg => ?_,
      t, (FINSEQ_1.def11 _ t).mpr ht, rfl⟩
    obtain ⟨hgfun, hgdom, hgapp⟩ := (mem_product_iff ht.1.1).mp hg
    refine (FINSEQ_1.def11 A.carrier g).mpr ⟨lm1 ht.1 hgfun hgdom, fun y hy => ?_⟩
    obtain ⟨i, hid, rfl⟩ := (FUNCT_1.def3 hgfun.2).mp hy
    have hit : i ∈ RELAT_1.dom t := hgdom ▸ hid
    have hti : FUNCT_1.apply t i ∈ RELAT_1.rng G.Sorts :=
      ht.2 _ ((FUNCT_1.def3 ht.1.1.2).mpr ⟨i, hit, rfl⟩)
    exact (ZFMISC_1.def1 A.carrier _).mp (hGS.2.1.1 _ hti) _ (hgapp i hit)
  have hprod_eq : CARD_3.product q = CARD_3.product r :=
    lm3 hPart hh_Args (hprod_in q hq_fs) hh (hprod_in r hr)
  have hqne : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng q := fun h0 => hR0 (hq_fs.2 ∅ h0)
  exact ⟨s, hsS, th2 hq_fs.1.1 hr.1.1 hqne hrne hprod_eq, hsQo⟩

/-- `PUA2MSS1:33` — `MSSign(A, Class LimDomRel A)` is rougher than any non-void non-empty `ManySortedSign S`
that characterizes `A`. -/
theorem th33 {A : UNIALG_1.UAStr.{u}} {P : TarskiSet.{u}}
    (hAne : A.carrier ≠ ∅)
    (hP : isAlgebraPartition A P) (hPeq : P = EQREL_1.Classes A.carrier (LimDomRel A))
    {S2 : MSUALG_1.ManySortedSign.{u}} (hS2ne : S2.carrier ≠ ∅)
    (hchar : canBeCharacterizedBy A S2) :
    isRougherThan (MSSign A P hP) S2 := by
  let S1 := MSSign A P hP
  obtain ⟨G, Q, hchar3⟩ := hchar
  obtain ⟨hGS, hQidx, hQdom, hCh⟩ := hchar3
  have hR0 : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng G.Sorts := fun h0 => (hGS.2.1.2.2 ∅ h0).1 rfl
  have hP0 : (∅ : TarskiSet.{u}) ∉ P := fun h0 => (hP.1.2.2 ∅ h0).1 rfl
  have hRne : RELAT_1.rng G.Sorts ≠ ∅ := by
    obtain ⟨c, hc⟩ := XBOOLE_0.th7 hS2ne
    intro h0
    exact mem_empty_false (h0 ▸ (FUNCT_1.def3 G.sorts_ms.1.2).mpr ⟨c, G.sorts_ms.2.symm ▸ hc, rfl⟩)
  have hGne : MSUALG_1.isNonEmpty G.toManySorted := hR0
  have hSG_fn : FUNCT_2.isFunctionOf G.Sorts S2.carrier (RELAT_1.rng G.Sorts) :=
    FUNCT_2.functionOf_of G.sorts_ms.1 G.sorts_ms.2 (fun _ hy => hy)
  have hfiner : SETFAM_1.isFiner (RELAT_1.rng G.Sorts) P := hPeq ▸ th27 hGS.2
  have hem_ex : ∀ r, ∃ p, r ∈ RELAT_1.rng G.Sorts → p ∈ P ∧ r ⊆ p := fun r => by
    by_cases hr : r ∈ RELAT_1.rng G.Sorts
    · obtain ⟨p, hpP, hrp⟩ := hfiner r hr
      exact ⟨p, fun _ => ⟨hpP, hrp⟩⟩
    · exact ⟨∅, fun h => False.elim (hr h)⟩
  let em := PBOOLE.msLambda (RELAT_1.rng G.Sorts) (fun r => Classical.choose (hem_ex r))
  have hem_ms := PBOOLE.msLambda_isManySortedSet (RELAT_1.rng G.Sorts) (fun r => Classical.choose (hem_ex r))
  have hem_prop : ∀ r, r ∈ RELAT_1.rng G.Sorts → FUNCT_1.apply em r ∈ P ∧ r ⊆ FUNCT_1.apply em r := by
    intro r hr
    rw [PBOOLE.msLambda_apply _ hr]
    exact Classical.choose_spec (hem_ex r) hr
  have hem_rng : RELAT_1.rng em ⊆ P := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := (FUNCT_1.def3 hem_ms.1.2).mp hy
    exact (hem_prop r (hem_ms.2 ▸ hr)).1
  let f := RELAT_1.comp G.Sorts em
  have hffun : FUNCT_1.isFunction f := FUNCT_1.comp_isFunction G.sorts_ms.1 hem_ms.1
  have hfdom : RELAT_1.dom f = S2.carrier := by
    rw [RELAT_1.th27 (hem_ms.2.symm ▸ fun _ h => h), G.sorts_ms.2]
  have hfrng : RELAT_1.rng f ⊆ S1.carrier := fun y hy => hem_rng y (RELAT_1.th26 y hy)
  have hg_ex : ∀ s2, ∃ s1, s2 ∈ S2.carrier' →
      s1 ∈ S1.carrier' ∧
      ∃ p, FINSEQ_1.isFinSequenceOf P p ∧
        s1 = TARSKI.pair (indexOf Q s2) p ∧ MSUALG_1.Args s2 G ⊆ CARD_3.product p := fun s2 => by
    by_cases hs2 : s2 ∈ S2.carrier'
    · have har_fs : FINSEQ_1.isFinSequenceOf S2.carrier (MSUALG_1.theArityOf S2 s2) :=
        (FINSEQ_1.def11 S2.carrier _).mp (MSUALG_1.theArityOf_mem hs2)
      have hSG_ar : FINSEQ_1.isFinSequenceOf (RELAT_1.rng G.Sorts) (RELAT_1.comp (MSUALG_1.theArityOf S2 s2) G.Sorts) :=
        lm2 hRne har_fs hSG_fn
      obtain ⟨p, hpfs, hpsub⟩ := th4 hfiner hSG_ar
      have ho_dom : indexOf Q s2 ∈ RELAT_1.dom A.charact := hQdom ▸ (def3 hQidx hs2).1
      have hs2Qo : s2 ∈ FUNCT_1.apply Q (indexOf Q s2) := (def3 hQidx hs2).2
      have hP_idx := hCh (indexOf Q s2) ho_dom
      have hDen_in_rng : MSUALG_1.Den s2 G ∈ RELAT_1.rng (RELAT_1.restrict G.Charact (FUNCT_1.apply Q (indexOf Q s2))) := by
        have hdom_res : s2 ∈ RELAT_1.dom (RELAT_1.restrict G.Charact (FUNCT_1.apply Q (indexOf Q s2))) := by
          rw [RELAT_1.th61]
          exact mem_inter_iff.mpr ⟨G.charact_msf.1.2.symm ▸ hs2, hs2Qo⟩
        refine (FUNCT_1.def3 (FUNCT_1.restrict_isFunction G.charact_msf.1.1).2).mpr ⟨s2, hdom_res, ?_⟩
        exact (FUNCT_1.th47 G.charact_msf.1.1.2 hdom_res).symm
      have hDen_sub : MSUALG_1.Den s2 G ⊆ DenUA (indexOf Q s2) A :=
        (ZFMISC_1.def1 _ _).mp (hP_idx.2.1.1 _ hDen_in_rng)
      have hdomDen_sub : RELAT_1.dom (MSUALG_1.Den s2 G) ⊆ RELAT_1.dom (DenUA (indexOf Q s2) A) :=
        (RELAT_1.th11 hDen_sub).1
      have hRes_ne : MSUALG_1.Result s2 G ≠ ∅ := by
        rw [MSUALG_1.Result_eq hS2ne hs2]
        have hts := MSUALG_1.theResultSortOf_mem hS2ne hs2
        have hmem := (FUNCT_1.def3 G.sorts_ms.1.2).mpr ⟨_, G.sorts_ms.2.symm ▸ hts, rfl⟩
        exact fun h0 => hR0 (h0 ▸ hmem)
      have hdomDen_eq : RELAT_1.dom (MSUALG_1.Den s2 G) = MSUALG_1.Args s2 G :=
        ((FUNCT_2.def1 _ _ _).mp (MSUALG_1.Den_isFunctionOf hs2).2).1 hRes_ne
      have hArgs_ne : MSUALG_1.Args s2 G ≠ ∅ := MSUALG_1.Args_nonEmpty hGne hs2
      obtain ⟨aa, haa⟩ := XBOOLE_0.th7 hArgs_ne
      have hArgs_sub_p : MSUALG_1.Args s2 G ⊆ CARD_3.product p := by
        rw [MSUALG_1.Args_eq hs2]; exact hpsub
      have hm : ¬ XBOOLE_0.misses (CARD_3.product p) (RELAT_1.dom (DenUA (indexOf Q s2) A)) := fun hmiss =>
        mem_empty_false (hmiss ▸ mem_inter_iff.mpr ⟨hArgs_sub_p aa haa, hdomDen_sub aa (hdomDen_eq.symm ▸ haa)⟩)
      have hs1_mem : TARSKI.pair (indexOf Q s2) p ∈ S1.carrier' :=
        mem_MSSignOps_iff.mpr ⟨indexOf Q s2, p, ho_dom, (FINSEQ_1.def11 P p).mpr hpfs, rfl, hm⟩
      exact ⟨TARSKI.pair (indexOf Q s2) p, fun _ => ⟨hs1_mem, p, hpfs, rfl, hArgs_sub_p⟩⟩
    · exact ⟨∅, fun h => False.elim (hs2 h)⟩
  let g := PBOOLE.msLambda S2.carrier' (fun s2 => Classical.choose (hg_ex s2))
  have hg_ms := PBOOLE.msLambda_isManySortedSet S2.carrier' (fun s2 => Classical.choose (hg_ex s2))
  have hg_prop : ∀ s2, s2 ∈ S2.carrier' →
      FUNCT_1.apply g s2 ∈ S1.carrier' ∧
      ∃ p, FINSEQ_1.isFinSequenceOf P p ∧
        FUNCT_1.apply g s2 = TARSKI.pair (indexOf Q s2) p ∧ MSUALG_1.Args s2 G ⊆ CARD_3.product p := by
    intro s2 hs2
    rw [PBOOLE.msLambda_apply _ hs2]
    exact Classical.choose_spec (hg_ex s2) hs2
  have hgrng : RELAT_1.rng g ⊆ S1.carrier' := by
    intro y hy
    obtain ⟨s2, hs2, rfl⟩ := (FUNCT_1.def3 hg_ms.1.2).mp hy
    exact (hg_prop s2 (hg_ms.2 ▸ hs2)).1
  have hPne : P ≠ ∅ := fun h0 => by
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hAne
    rw [← hP.1.2.1, h0] at hx
    obtain ⟨Y, _, hY⟩ := mem_Union_iff.mp hx
    exact mem_empty_false hY
  have hRS_eq : RELAT_1.comp S2.ResultSort f = RELAT_1.comp g S1.ResultSort := by
    have hRS2fun := FUNCT_2.functionOf_isFunction S2.resultSort_fn
    have hRS1fun := FUNCT_2.functionOf_isFunction S1.resultSort_fn
    have hdomL : RELAT_1.dom (RELAT_1.comp S2.ResultSort f) = S2.carrier' := by
      have hRS2rng : RELAT_1.rng S2.ResultSort ⊆ S2.carrier := fun y hy => by
        obtain ⟨k, hkp⟩ := (RELAT_1.rng_iff S2.ResultSort y).mp hy
        exact (ZFMISC_1.th87.mp (S2.resultSort_fn.1.2 _ hkp)).2
      rw [RELAT_1.th27 (hfdom.symm ▸ hRS2rng)]
      exact ((FUNCT_2.def1 _ _ _).mp S2.resultSort_fn.2).1 hS2ne
    have hdomR : RELAT_1.dom (RELAT_1.comp g S1.ResultSort) = S2.carrier' := by
      have hRS1dom : RELAT_1.dom S1.ResultSort = S1.carrier' :=
        ((FUNCT_2.def1 _ _ _).mp S1.resultSort_fn.2).1 hPne
      rw [RELAT_1.th27 (hRS1dom.symm ▸ hgrng), hg_ms.2]
    refine FUNCT_1.th2 (FUNCT_1.comp_isFunction hRS2fun hffun) (FUNCT_1.comp_isFunction hg_ms.1 hRS1fun)
      (hdomL.trans hdomR.symm) fun c hc => ?_
    have hcS2 : c ∈ S2.carrier' := hdomL ▸ hc
    have hRS2dom : c ∈ RELAT_1.dom S2.ResultSort :=
      (((FUNCT_2.def1 _ _ _).mp S2.resultSort_fn.2).1 hS2ne).symm ▸ hcS2
    have hs_mem : FUNCT_1.apply S2.ResultSort c ∈ S2.carrier := MSUALG_1.theResultSortOf_mem hS2ne hcS2
    have hL : FUNCT_1.apply (RELAT_1.comp S2.ResultSort f) c =
        FUNCT_1.apply f (FUNCT_1.apply S2.ResultSort c) :=
      FUNCT_1.th13 hRS2fun.2 hffun.2 hRS2dom
    have hR : FUNCT_1.apply (RELAT_1.comp g S1.ResultSort) c =
        FUNCT_1.apply S1.ResultSort (FUNCT_1.apply g c) :=
      FUNCT_1.th13 hg_ms.1.2 hRS1fun.2 (hg_ms.2.symm ▸ hcS2)
    rw [hL, hR]
    obtain ⟨hgcS1, p, hpfs, hgc_eq, hArgs_sub⟩ := hg_prop c hcS2
    have ho_dom : indexOf Q c ∈ RELAT_1.dom A.charact := hQdom ▸ (def3 hQidx hcS2).1
    have hcQo : c ∈ FUNCT_1.apply Q (indexOf Q c) := (def3 hQidx hcS2).2
    have hP_idx := hCh (indexOf Q c) ho_dom
    have hDen_in_rng : MSUALG_1.Den c G ∈ RELAT_1.rng (RELAT_1.restrict G.Charact (FUNCT_1.apply Q (indexOf Q c))) := by
      have hdom_res : c ∈ RELAT_1.dom (RELAT_1.restrict G.Charact (FUNCT_1.apply Q (indexOf Q c))) := by
        rw [RELAT_1.th61]; exact mem_inter_iff.mpr ⟨G.charact_msf.1.2.symm ▸ hcS2, hcQo⟩
      refine (FUNCT_1.def3 (FUNCT_1.restrict_isFunction G.charact_msf.1.1).2).mpr ⟨c, hdom_res, ?_⟩
      exact (FUNCT_1.th47 G.charact_msf.1.1.2 hdom_res).symm
    have hDen_sub : MSUALG_1.Den c G ⊆ DenUA (indexOf Q c) A :=
      (ZFMISC_1.def1 _ _).mp (hP_idx.2.1.1 _ hDen_in_rng)
    have hRes_ne : MSUALG_1.Result c G ≠ ∅ := by
      rw [MSUALG_1.Result_eq hS2ne hcS2]
      have hmem := (FUNCT_1.def3 G.sorts_ms.1.2).mpr ⟨_, G.sorts_ms.2.symm ▸ hs_mem, rfl⟩
      exact fun h0 => hR0 (h0 ▸ hmem)
    have hdomDen_eq : RELAT_1.dom (MSUALG_1.Den c G) = MSUALG_1.Args c G :=
      ((FUNCT_2.def1 _ _ _).mp (MSUALG_1.Den_isFunctionOf hcS2).2).1 hRes_ne
    have hArgs_ne : MSUALG_1.Args c G ≠ ∅ := MSUALG_1.Args_nonEmpty hGne hcS2
    obtain ⟨aa, haa⟩ := XBOOLE_0.th7 hArgs_ne
    have haa_domG : aa ∈ RELAT_1.dom (MSUALG_1.Den c G) := hdomDen_eq.symm ▸ haa
    have hval_in_Res : FUNCT_1.apply (MSUALG_1.Den c G) aa ∈ MSUALG_1.Result c G :=
      FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf hcS2) hRes_ne haa
    have hRs_in_rng : FUNCT_1.apply G.Sorts (FUNCT_1.apply S2.ResultSort c) ∈ RELAT_1.rng G.Sorts :=
      (FUNCT_1.def3 G.sorts_ms.1.2).mpr ⟨_, G.sorts_ms.2.symm ▸ hs_mem, rfl⟩
    have hRs_sub_fs : FUNCT_1.apply G.Sorts (FUNCT_1.apply S2.ResultSort c) ⊆
        FUNCT_1.apply f (FUNCT_1.apply S2.ResultSort c) := by
      have hfeq : FUNCT_1.apply f (FUNCT_1.apply S2.ResultSort c) =
          FUNCT_1.apply em (FUNCT_1.apply G.Sorts (FUNCT_1.apply S2.ResultSort c)) :=
        FUNCT_1.th13 G.sorts_ms.1.2 hem_ms.1.2 (G.sorts_ms.2.symm ▸ hs_mem)
      rw [hfeq]; exact (hem_prop _ hRs_in_rng).2
    have hval_in_fs : FUNCT_1.apply (MSUALG_1.Den c G) aa ∈ FUNCT_1.apply f (FUNCT_1.apply S2.ResultSort c) := by
      rw [MSUALG_1.Result_eq hS2ne hcS2] at hval_in_Res
      exact hRs_sub_fs _ hval_in_Res
    have hpairG : TARSKI.pair aa (FUNCT_1.apply (MSUALG_1.Den c G) aa) ∈ DenUA (indexOf Q c) A :=
      hDen_sub _ ((FUNCT_1.th1 (FUNCT_2.functionOf_isFunction (MSUALG_1.Den_isFunctionOf hcS2)).2).mpr ⟨haa_domG, rfl⟩)
    have hDenA_fun : FUNCT_1.isFunction (DenUA (indexOf Q c) A) := isOperation_isFunction (DenUA_mem_rng ho_dom)
    have ⟨haa_domA, hval_eq⟩ := (FUNCT_1.th1 hDenA_fun.2).mp hpairG
    have hm : ¬ XBOOLE_0.misses (CARD_3.product p) (RELAT_1.dom (DenUA (indexOf Q c) A)) := fun hmiss =>
      mem_empty_false (hmiss ▸ mem_inter_iff.mpr ⟨hArgs_sub aa haa, haa_domA⟩)
    have hval_in_RS1 : FUNCT_1.apply (MSUALG_1.Den c G) aa ∈ FUNCT_1.apply S1.ResultSort (FUNCT_1.apply g c) := by
      rw [hgc_eq]
      have hsub := ((def14 hP).2.2 (indexOf Q c) p ho_dom ((FINSEQ_1.def11 P p).mpr hpfs) hm).2
      exact hsub _ ((FUNCT_1.def6 hDenA_fun.2).mpr ⟨aa, haa_domA, hArgs_sub aa haa, hval_eq⟩)
    have hfs_P : FUNCT_1.apply f (FUNCT_1.apply S2.ResultSort c) ∈ P :=
      hfrng _ ((FUNCT_1.def3 hffun.2).mpr ⟨_, hfdom.symm ▸ hs_mem, rfl⟩)
    have hRS1_P : FUNCT_1.apply S1.ResultSort (FUNCT_1.apply g c) ∈ P :=
      FUNCT_2.th5 S1.resultSort_fn hPne hgcS1
    exact lm3 hP.1 hval_in_fs hfs_P hval_in_RS1 hRS1_P
  have hAr_cond : ∀ o p, o ∈ S2.carrier' → FUNCT_1.isFunction p → p = FUNCT_1.apply S2.Arity o →
      RELAT_1.comp p f = FUNCT_1.apply S1.Arity (FUNCT_1.apply g o) := by
    intro s p hs _ hpeq
    obtain ⟨hgsS1, p9, hp9fs, hgs_eq, hArgs_sub⟩ := hg_prop s hs
    obtain ⟨o1, p1, ho1, hp1, hgs_eq1, hm1⟩ := mem_MSSignOps_iff.mp hgsS1
    have hp9_eq : p9 = p1 := (XTUPLE_0.th1 (hgs_eq.symm.trans hgs_eq1)).2
    have hArS1 : FUNCT_1.apply S1.Arity (FUNCT_1.apply g s) = p9 := by
      rw [hgs_eq1, ((def14 hP).2.2 o1 p1 ho1 hp1 hm1).1, ← hp9_eq]
    have har_fs : FINSEQ_1.isFinSequenceOf S2.carrier (MSUALG_1.theArityOf S2 s) :=
      (FINSEQ_1.def11 S2.carrier _).mp (MSUALG_1.theArityOf_mem hs)
    let r := RELAT_1.comp (MSUALG_1.theArityOf S2 s) G.Sorts
    have hr_fs : FINSEQ_1.isFinSequenceOf (RELAT_1.rng G.Sorts) r := lm2 hRne har_fs hSG_fn
    have hsub_r : CARD_3.product r ⊆ CARD_3.product p9 := by
      rw [← MSUALG_1.Args_eq hs]; exact hArgs_sub
    have hem_r : RELAT_1.comp r em = p9 :=
      (th5 hGS.2.1 hP.1 hPne (FUNCT_2.functionOf_of hem_ms.1 hem_ms.2 hem_rng)
        (fun x hx => (hem_prop x hx).2) hr_fs hp9fs).mp hsub_r
    rw [hArS1, hpeq, ← hem_r]
    exact RELAT_1.th36.symm
  have hf_surj : RELAT_1.rng f = S1.carrier := by
    refine subset_antisymm hfrng fun s hs => ?_
    have hsne : s ≠ ∅ := (hP.1.2.2 s hs).1
    obtain ⟨a, has⟩ := XBOOLE_0.th7 hsne
    have haA : a ∈ A.carrier := (ZFMISC_1.def1 A.carrier s).mp (hP.1.1 s hs) a has
    have ⟨hidx_dom, ha_idx⟩ := def3 hGS.1 haA
    have hRidx_rng : FUNCT_1.apply G.Sorts (indexOf G.Sorts a) ∈ RELAT_1.rng G.Sorts :=
      (FUNCT_1.def3 G.sorts_ms.1.2).mpr ⟨_, hidx_dom, rfl⟩
    have hf_val : FUNCT_1.apply f (indexOf G.Sorts a) =
        FUNCT_1.apply em (FUNCT_1.apply G.Sorts (indexOf G.Sorts a)) :=
      FUNCT_1.th13 G.sorts_ms.1.2 hem_ms.1.2 hidx_dom
    have ha_f : a ∈ FUNCT_1.apply f (indexOf G.Sorts a) :=
      hf_val.symm ▸ (hem_prop _ hRidx_rng).2 a ha_idx
    have hf_mem : FUNCT_1.apply f (indexOf G.Sorts a) ∈ RELAT_1.rng f :=
      (FUNCT_1.def3 hffun.2).mpr ⟨_, hfdom.symm ▸ G.sorts_ms.2 ▸ hidx_dom, rfl⟩
    have heq : FUNCT_1.apply f (indexOf G.Sorts a) = s :=
      lm3 hP.1 ha_f (hfrng _ hf_mem) has hs
    exact heq ▸ hf_mem
  have hg_surj : RELAT_1.rng g = S1.carrier' := by
    refine subset_antisymm hgrng fun z hz => ?_
    obtain ⟨o, p, ho, hp, rfl, hm⟩ := mem_MSSignOps_iff.mp hz
    have hpfs : FINSEQ_1.isFinSequenceOf P p := (FINSEQ_1.def11 P p).mp hp
    obtain ⟨a, ha⟩ := XBOOLE_0.th7 hm
    have ⟨hap, _⟩ := mem_inter_iff.mp ha
    obtain ⟨hafun, hadom, haapp⟩ := (mem_product_iff hpfs.1.1).mp hap
    have hafs : FINSEQ_1.isFinSequenceOf A.carrier a := by
      refine ⟨lm1 hpfs.1 hafun hadom, fun y hy => ?_⟩
      obtain ⟨i, hid, rfl⟩ := (FUNCT_1.def3 hafun.2).mp hy
      have hip : i ∈ RELAT_1.dom p := hadom ▸ hid
      have hpi : FUNCT_1.apply p i ∈ P := hpfs.2 _ ((FUNCT_1.def3 hpfs.1.1.2).mpr ⟨i, hip, rfl⟩)
      exact (ZFMISC_1.def1 A.carrier _).mp (hP.1.1 _ hpi) _ (haapp i hip)
    obtain ⟨r, hrfs, har⟩ := th7 hGS.2.1 hafs
    obtain ⟨_, hadomr, haappr⟩ := (mem_product_iff hrfs.1.1).mp har
    have hdom_rp : RELAT_1.dom r = RELAT_1.dom p := hadomr.symm.trans hadom
    have hprod_rp : CARD_3.product r ⊆ CARD_3.product p := by
      intro w hw
      obtain ⟨hwfun, hwdom, hwapp⟩ := (mem_product_iff hrfs.1.1).mp hw
      refine (mem_product_iff hpfs.1.1).mpr ⟨hwfun, hwdom.trans hdom_rp, fun i hip => ?_⟩
      have hir : i ∈ RELAT_1.dom r := hdom_rp.symm ▸ hip
      have hri : FUNCT_1.apply r i ∈ RELAT_1.rng G.Sorts :=
        hrfs.2 _ ((FUNCT_1.def3 hrfs.1.1.2).mpr ⟨i, hir, rfl⟩)
      have hpi : FUNCT_1.apply p i ∈ P :=
        hpfs.2 _ ((FUNCT_1.def3 hpfs.1.1.2).mpr ⟨i, hip, rfl⟩)
      obtain ⟨c, hcP, hric⟩ := hfiner _ hri
      have hai_c : FUNCT_1.apply a i ∈ c := hric _ (haappr i hir)
      have hcp : c = FUNCT_1.apply p i := lm3 hP.1 hai_c hcP (haapp i hip) hpi
      exact hcp ▸ hric _ (hwapp i hir)
    have hp_sub_dom : CARD_3.product p ⊆ RELAT_1.dom (DenUA o A) :=
      (hP.2 (DenUA o A) (DenUA_mem_rng ho)).2 p hpfs hm
    have hr_sub_dom : CARD_3.product r ⊆ RELAT_1.dom (DenUA o A) :=
      fun w hw => hp_sub_dom w (hprod_rp w hw)
    obtain ⟨s2, hs2, har_r, hs2Qo⟩ := th32 hS2ne ⟨hGS, hQidx, hQdom, hCh⟩ ho hrfs hr_sub_dom
    obtain ⟨_, p9, hp9fs, hgs2_eq, hArgs_sub⟩ := hg_prop s2 hs2
    have hArgs_eq_r : MSUALG_1.Args s2 G = CARD_3.product r := by
      rw [MSUALG_1.Args_eq hs2, har_r]
    have hp9_eq : p9 = RELAT_1.comp r em :=
      ((th5 hGS.2.1 hP.1 hPne (FUNCT_2.functionOf_of hem_ms.1 hem_ms.2 hem_rng)
        (fun x hx => (hem_prop x hx).2) hrfs hp9fs).mp (hArgs_eq_r ▸ hArgs_sub)).symm
    have hp_eq : p = RELAT_1.comp r em :=
      ((th5 hGS.2.1 hP.1 hPne (FUNCT_2.functionOf_of hem_ms.1 hem_ms.2 hem_rng)
        (fun x hx => (hem_prop x hx).2) hrfs hpfs).mp hprod_rp).symm
    have hidx_eq : indexOf Q s2 = o :=
      (indexOf_uniq hQidx (hQdom.symm ▸ ho) hs2Qo).symm
    have hgs2 : FUNCT_1.apply g s2 = TARSKI.pair o p := by
      rw [hgs2_eq, hidx_eq, hp9_eq, ← hp_eq]
    exact (FUNCT_1.def3 hg_ms.1.2).mpr ⟨s2, hg_ms.2.symm ▸ hs2, hgs2.symm⟩
  exact ⟨f, g, ⟨hffun, hg_ms.1, hfdom, hg_ms.2, hfrng, hgrng, hRS_eq, hAr_cond⟩, hf_surj, hg_surj⟩

end PUA2MSS1
