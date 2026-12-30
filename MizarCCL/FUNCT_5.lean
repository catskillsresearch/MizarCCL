module

public import MizarCCL.CARD_1
public import MizarCCL.FUNCT_4
public import MizarCCL.BINOP_1
public import MizarCCL.DOMAIN_1

/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/funct_5.miz`.
Authors: Grzegorz Bancerek (Mizar), Lars Warren Ericson (Lean 4).
-/

/-!
# Curried and Uncurried Functions

Faithful 1–1 Lean rendering of Mizar article `FUNCT_5` (queue index 37,
`vendor/mml/funct_5.miz`). Absolute theorem slots 2–7 are canceled in
the source; the declarations below cover `th1` and `th8`–`th72` (all
66 noncanceled slots), definitions `curry` (`def1`), `uncurry`
(`def2`), `curry'` (`def3`), `uncurry'` (`def4`), `op0`,
`op1` (`def5`), `op2` (`def6`), the redefinitions, and scheme
`sch_LambdaFS`.
-/

@[expose] public section

universe u

open TarskiSet TARSKI XBOOLE_0

namespace FUNCT_5

private theorem eq_of_mem {A B : TarskiSet.{u}}
    (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  TARSKI.extensionality h

private theorem subset_refl (X : TarskiSet.{u}) : X ⊆ X :=
  fun _ h => h

private theorem eq_empty_of_dom_empty {R : TarskiSet.{u}}
    (hR : RELAT_1.isRelation R) (hd : RELAT_1.dom R = (∅ : TarskiSet.{u})) :
    R = (∅ : TarskiSet.{u}) := by
  apply eq_of_mem; intro p
  constructor
  · intro hp
    obtain ⟨x, y, rfl⟩ := hR p hp
    exact ((XBOOLE_0.empty_iff x).mp (hd ▸ (RELAT_1.dom_iff R x).mpr ⟨y, hp⟩)).elim
  · intro hp; exact ((XBOOLE_0.empty_iff p).mp hp).elim

/-! ## Scheme `LambdaFS` and projection lemmas (`Th1`, `Th8`–`Th18`) -/

/-- `FUNCT_5:sch LambdaFS`. -/
theorem sch_LambdaFS (FS : TarskiSet.{u})
    (F : TarskiSet.{u} → TarskiSet.{u}) :
    ∃ f, FUNCT_1.isFunction f ∧ RELAT_1.dom f = FS ∧
      ∀ g, g ∈ FS → FUNCT_1.apply f g = F g :=
  FUNCT_1.sch_Lambda FS F

/-- `FUNCT_5:1` (`Th1`): `~∅ = ∅`. -/
theorem th1 : FUNCT_4.swapDom (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  have hdom : RELAT_1.dom (FUNCT_4.swapDom (∅ : TarskiSet.{u})) = (∅ : TarskiSet.{u}) := by
    apply eq_of_mem; intro x
    rw [(FUNCT_4.def2 ∅).1 x]
    constructor
    · rintro ⟨y, z, _, hp⟩
      rw [RELAT_1.th38.1] at hp
      exact ((XBOOLE_0.empty_iff _).mp hp).elim
    · intro hx; exact ((XBOOLE_0.empty_iff x).mp hx).elim
  exact eq_empty_of_dom_empty (FUNCT_4.swapDom_isFunction ∅).1 hdom

/-! Slots 2–7 are canceled in `vendor/mml/funct_5.miz`. -/

/-- `FUNCT_5:8` (`Th8`): projections of `∅`. -/
theorem th8 :
    XTUPLE_0.proj1 (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) ∧
      XTUPLE_0.proj2 (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  constructor
  · apply eq_of_mem; intro x; rw [XTUPLE_0.def4]
    exact ⟨fun ⟨_, hp⟩ => ((XBOOLE_0.empty_iff _).mp hp).elim, fun hx => ((XBOOLE_0.empty_iff x).mp hx).elim⟩
  · apply eq_of_mem; intro y; rw [XTUPLE_0.def5]
    exact ⟨fun ⟨_, hp⟩ => ((XBOOLE_0.empty_iff _).mp hp).elim, fun hy => ((XBOOLE_0.empty_iff y).mp hy).elim⟩

/-- `FUNCT_5:9` (`Th9`): projections of a nonempty Cartesian product. -/
theorem th9 {X Y : TarskiSet.{u}}
    (h : Y ≠ (∅ : TarskiSet.{u}) ∨ ZFMISC_1.product X Y ≠ (∅ : TarskiSet.{u}) ∨
      ZFMISC_1.product Y X ≠ (∅ : TarskiSet.{u})) :
    XTUPLE_0.proj1 (ZFMISC_1.product X Y) = X ∧
      XTUPLE_0.proj2 (ZFMISC_1.product Y X) = X := by
  have hYne : Y ≠ (∅ : TarskiSet.{u}) ∨ X = (∅ : TarskiSet.{u}) := by
    rcases h with hY | hXY | hYX
    · exact Or.inl hY
    · by_cases hY : Y = (∅ : TarskiSet.{u})
      · exact (hXY (ZFMISC_1.th90.mpr (Or.inr hY))).elim
      · exact Or.inl hY
    · by_cases hY : Y = (∅ : TarskiSet.{u})
      · exact (hYX (ZFMISC_1.th90.mpr (Or.inl hY))).elim
      · exact Or.inl hY
  rcases hYne with hY | rfl
  · obtain ⟨y0, hy0⟩ := XBOOLE_0.th7 hY
    constructor
    · apply eq_of_mem; intro x; rw [XTUPLE_0.def4]
      exact ⟨fun ⟨y, hp⟩ => (ZFMISC_1.th87.mp hp).1,
        fun hx => ⟨y0, ZFMISC_1.th87.mpr ⟨hx, hy0⟩⟩⟩
    · apply eq_of_mem; intro x; rw [XTUPLE_0.def5]
      exact ⟨fun ⟨y, hp⟩ => (ZFMISC_1.th87.mp hp).2,
        fun hx => ⟨y0, ZFMISC_1.th87.mpr ⟨hy0, hx⟩⟩⟩
  · rw [ZFMISC_1.th90.mpr (Or.inl rfl), ZFMISC_1.th90.mpr (Or.inr rfl)]
    exact th8

/-- `FUNCT_5:10` (`Th10`): `proj1 [:X, Y:] ⊆ X` and `proj2 [:X, Y:] ⊆ Y`. -/
theorem th10 (X Y : TarskiSet.{u}) :
    XTUPLE_0.proj1 (ZFMISC_1.product X Y) ⊆ X ∧
      XTUPLE_0.proj2 (ZFMISC_1.product X Y) ⊆ Y := by
  constructor
  · intro x hx
    obtain ⟨_, hp⟩ := (XTUPLE_0.def4 _ x).mp hx
    exact (ZFMISC_1.th87.mp hp).1
  · intro y hy
    obtain ⟨_, hp⟩ := (XTUPLE_0.def5 _ y).mp hy
    exact (ZFMISC_1.th87.mp hp).2

/-- `FUNCT_5:11` (`Th11`): `Z ⊆ [:X, Y:] → proj1 Z ⊆ X ∧ proj2 Z ⊆ Y`. -/
theorem th11 {X Y Z : TarskiSet.{u}} (h : Z ⊆ ZFMISC_1.product X Y) :
    XTUPLE_0.proj1 Z ⊆ X ∧ XTUPLE_0.proj2 Z ⊆ Y := by
  constructor
  · intro x hx
    obtain ⟨_, hp⟩ := (XTUPLE_0.def4 Z x).mp hx
    exact (ZFMISC_1.th87.mp (h _ hp)).1
  · intro y hy
    obtain ⟨_, hp⟩ := (XTUPLE_0.def5 Z y).mp hy
    exact (ZFMISC_1.th87.mp (h _ hp)).2

/-- `FUNCT_5:12` (`Th12`): projections of a singleton pair. -/
theorem th12 (x y : TarskiSet.{u}) :
    XTUPLE_0.proj1 (TARSKI.singleton (TARSKI.pair x y)) = TARSKI.singleton x ∧
      XTUPLE_0.proj2 (TARSKI.singleton (TARSKI.pair x y)) = TARSKI.singleton y := by
  constructor
  · apply eq_of_mem; intro a; rw [XTUPLE_0.def4, singleton_iff]
    exact ⟨fun ⟨_, hp⟩ => (XTUPLE_0.th1 ((singleton_iff _ _).mp hp)).1,
      fun h => ⟨y, (singleton_iff _ _).mpr (h ▸ rfl)⟩⟩
  · apply eq_of_mem; intro b; rw [XTUPLE_0.def5, singleton_iff]
    exact ⟨fun ⟨_, hp⟩ => (XTUPLE_0.th1 ((singleton_iff _ _).mp hp)).2,
      fun h => ⟨x, (singleton_iff _ _).mpr (h ▸ rfl)⟩⟩

/-- `FUNCT_5:13` (unlabeled): projections of a doubleton of pairs. -/
theorem th13 (x y z t : TarskiSet.{u}) :
    XTUPLE_0.proj1 (TARSKI.upair (TARSKI.pair x y) (TARSKI.pair z t)) = TARSKI.upair x z ∧
      XTUPLE_0.proj2 (TARSKI.upair (TARSKI.pair x y) (TARSKI.pair z t)) = TARSKI.upair y t := by
  constructor
  · apply eq_of_mem; intro a; rw [XTUPLE_0.def4, upair_iff]
    constructor
    · rintro ⟨_, hp⟩
      rcases (upair_iff _ _ _).mp hp with h1 | h2
      · exact Or.inl (XTUPLE_0.th1 h1).1
      · exact Or.inr (XTUPLE_0.th1 h2).1
    · rintro (rfl | rfl)
      · exact ⟨y, (upair_iff _ _ _).mpr (Or.inl rfl)⟩
      · exact ⟨t, (upair_iff _ _ _).mpr (Or.inr rfl)⟩
  · apply eq_of_mem; intro b; rw [XTUPLE_0.def5, upair_iff]
    constructor
    · rintro ⟨_, hp⟩
      rcases (upair_iff _ _ _).mp hp with h1 | h2
      · exact Or.inl (XTUPLE_0.th1 h1).2
      · exact Or.inr (XTUPLE_0.th1 h2).2
    · rintro (rfl | rfl)
      · exact ⟨x, (upair_iff _ _ _).mpr (Or.inl rfl)⟩
      · exact ⟨z, (upair_iff _ _ _).mpr (Or.inr rfl)⟩

/-- `FUNCT_5:14` (`Th14`): if `X` contains no pairs, both projections are empty. -/
theorem th14 {X : TarskiSet.{u}} (h : ¬ ∃ x y, TARSKI.pair x y ∈ X) :
    XTUPLE_0.proj1 X = (∅ : TarskiSet.{u}) ∧ XTUPLE_0.proj2 X = (∅ : TarskiSet.{u}) := by
  constructor
  · apply eq_of_mem; intro x; rw [XTUPLE_0.def4]
    exact ⟨fun ⟨y, hp⟩ => (h ⟨x, y, hp⟩).elim, fun hx => ((XBOOLE_0.empty_iff x).mp hx).elim⟩
  · apply eq_of_mem; intro y; rw [XTUPLE_0.def5]
    exact ⟨fun ⟨x, hp⟩ => (h ⟨x, y, hp⟩).elim, fun hy => ((XBOOLE_0.empty_iff y).mp hy).elim⟩

/-- `FUNCT_5:15` (unlabeled): empty projection implies no pairs in `X`. -/
theorem th15 {X : TarskiSet.{u}}
    (h : XTUPLE_0.proj1 X = (∅ : TarskiSet.{u}) ∨ XTUPLE_0.proj2 X = (∅ : TarskiSet.{u})) :
    ¬ ∃ x y, TARSKI.pair x y ∈ X := by
  rintro ⟨x, y, hp⟩
  rcases h with h1 | h2
  · exact (XBOOLE_0.empty_iff x).mp (h1 ▸ (XTUPLE_0.def4 X x).mpr ⟨y, hp⟩)
  · exact (XBOOLE_0.empty_iff y).mp (h2 ▸ (XTUPLE_0.def5 X y).mpr ⟨x, hp⟩)

/-- `FUNCT_5:16` (unlabeled): `proj1 X = ∅ ↔ proj2 X = ∅`. -/
theorem th16 (X : TarskiSet.{u}) :
    XTUPLE_0.proj1 X = (∅ : TarskiSet.{u}) ↔ XTUPLE_0.proj2 X = (∅ : TarskiSet.{u}) :=
  ⟨fun h => (th14 (th15 (Or.inl h))).2, fun h => (th14 (th15 (Or.inr h))).1⟩

/-- `FUNCT_5:17` (`Th17`): `swapDom` swaps `proj1` and `proj2` of `dom f`. -/
theorem th17 (f : TarskiSet.{u}) :
    XTUPLE_0.proj1 (RELAT_1.dom f) = XTUPLE_0.proj2 (RELAT_1.dom (FUNCT_4.swapDom f)) ∧
      XTUPLE_0.proj2 (RELAT_1.dom f) = XTUPLE_0.proj1 (RELAT_1.dom (FUNCT_4.swapDom f)) := by
  constructor
  · apply eq_of_mem; intro x; rw [XTUPLE_0.def4, XTUPLE_0.def5]
    exact ⟨fun ⟨y, hp⟩ => ⟨y, (FUNCT_4.th42 f x y).mp hp⟩,
      fun ⟨y, hp⟩ => ⟨y, (FUNCT_4.th42 f x y).mpr hp⟩⟩
  · apply eq_of_mem; intro y; rw [XTUPLE_0.def5, XTUPLE_0.def4]
    exact ⟨fun ⟨x, hp⟩ => ⟨x, (FUNCT_4.th42 f x y).mp hp⟩,
      fun ⟨x, hp⟩ => ⟨x, (FUNCT_4.th42 f x y).mpr hp⟩⟩

/-- `FUNCT_5:18` (unlabeled): for any relation `R`, `proj1 R = dom R` and `proj2 R = rng R`. -/
theorem th18 (R : TarskiSet.{u}) :
    XTUPLE_0.proj1 R = RELAT_1.dom R ∧ XTUPLE_0.proj2 R = RELAT_1.rng R :=
  ⟨rfl, rfl⟩

/-! ## `curry`, `uncurry`, `curry'`, `uncurry'` (`Def1`–`Def4`) -/

noncomputable def currySliceDom (f x : TarskiSet.{u}) : TarskiSet.{u} :=
  XTUPLE_0.proj2 (RELAT_1.dom f ∩ ZFMISC_1.product (TARSKI.singleton x) (XTUPLE_0.proj2 (RELAT_1.dom f)))

theorem currySliceDom_iff (f x y : TarskiSet.{u}) :
    y ∈ currySliceDom f x ↔ TARSKI.pair x y ∈ RELAT_1.dom f := by
  unfold currySliceDom
  rw [XTUPLE_0.def5]
  constructor
  · rintro ⟨a, ha⟩
    have ⟨hdom, hprod⟩ := (XBOOLE_0.def4 _ _ _).mp ha
    have hax : a = x := (singleton_iff x a).mp (ZFMISC_1.th87.mp hprod).1
    exact hax ▸ hdom
  · intro hxy
    refine ⟨x, (XBOOLE_0.def4 _ _ _).mpr ⟨hxy, ZFMISC_1.th87.mpr ⟨(singleton_iff x x).mpr rfl, ?_⟩⟩⟩
    exact (XTUPLE_0.def5 _ y).mpr ⟨x, hxy⟩

noncomputable def currySlice (f x : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (currySliceDom f x) (fun y => FUNCT_1.apply f (TARSKI.pair x y)))

theorem currySlice_spec (f x : TarskiSet.{u}) :
    FUNCT_1.isFunction (currySlice f x) ∧
      RELAT_1.dom (currySlice f x) = currySliceDom f x ∧
      ∀ y, y ∈ currySliceDom f x →
        FUNCT_1.apply (currySlice f x) y = FUNCT_1.apply f (TARSKI.pair x y) :=
  Classical.choose_spec (FUNCT_1.sch_Lambda (currySliceDom f x) (fun y => FUNCT_1.apply f (TARSKI.pair x y)))

/-- `FUNCT_5:def 1` — curried function `curry f`. -/
noncomputable def curry (f : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (XTUPLE_0.proj1 (RELAT_1.dom f)) (currySlice f))

theorem curry_isFunction (f : TarskiSet.{u}) : FUNCT_1.isFunction (curry f) :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda (XTUPLE_0.proj1 (RELAT_1.dom f)) (currySlice f))).1

theorem def1 (f : TarskiSet.{u}) :
    RELAT_1.dom (curry f) = XTUPLE_0.proj1 (RELAT_1.dom f) ∧
      ∀ x, x ∈ XTUPLE_0.proj1 (RELAT_1.dom f) →
        ∃ g, FUNCT_1.isFunction g ∧ FUNCT_1.apply (curry f) x = g ∧
          RELAT_1.dom g = currySliceDom f x ∧
          ∀ y, y ∈ RELAT_1.dom g → FUNCT_1.apply g y = FUNCT_1.apply f (TARSKI.pair x y) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (XTUPLE_0.proj1 (RELAT_1.dom f)) (currySlice f))
  refine ⟨hspec.2.1, fun x hx => ?_⟩
  have hs := currySlice_spec f x
  exact ⟨currySlice f x, hs.1, hspec.2.2 x hx, hs.2.1,
    fun y hy => hs.2.2 y (hs.2.1 ▸ hy)⟩

noncomputable def uncurryDom (f : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose
    (XBOOLE_0.sch_separation
      (ZFMISC_1.product (RELAT_1.dom f)
        (TARSKI.union (DOMAIN_1.imageSep (RELAT_1.dom f)
          (fun x => RELAT_1.dom (FUNCT_1.apply f x)) (fun _ => True))))
      (fun t => ∃ x g y, t = TARSKI.pair x y ∧ x ∈ RELAT_1.dom f ∧
        FUNCT_1.isFunction g ∧ g = FUNCT_1.apply f x ∧ y ∈ RELAT_1.dom g))

theorem uncurryDom_iff (f t : TarskiSet.{u}) :
    t ∈ uncurryDom f ↔
      ∃ x g y, t = TARSKI.pair x y ∧ x ∈ RELAT_1.dom f ∧
        FUNCT_1.isFunction g ∧ g = FUNCT_1.apply f x ∧ y ∈ RELAT_1.dom g := by
  have hspec := Classical.choose_spec
    (XBOOLE_0.sch_separation
      (ZFMISC_1.product (RELAT_1.dom f)
        (TARSKI.union (DOMAIN_1.imageSep (RELAT_1.dom f)
          (fun x => RELAT_1.dom (FUNCT_1.apply f x)) (fun _ => True))))
      (fun t => ∃ x g y, t = TARSKI.pair x y ∧ x ∈ RELAT_1.dom f ∧
        FUNCT_1.isFunction g ∧ g = FUNCT_1.apply f x ∧ y ∈ RELAT_1.dom g)) t
  unfold uncurryDom; rw [hspec]
  constructor
  · exact fun h => h.2
  · rintro ⟨x, g, y, rfl, hxd, hg, hgx, hyd⟩
    refine ⟨ZFMISC_1.th87.mpr ⟨hxd, ?_⟩, x, g, y, rfl, hxd, hg, hgx, hyd⟩
    refine (TARSKI.union_iff _ y).mpr ⟨RELAT_1.dom g, hyd, ?_⟩
    exact (DOMAIN_1.imageSep_iff _ _ _ _).mpr ⟨x, hxd, trivial, hgx ▸ rfl⟩

/-- `FUNCT_5:def 2` — uncurried function `uncurry f`. -/
noncomputable def uncurry (f : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (uncurryDom f)
    (fun t => FUNCT_1.apply (FUNCT_1.apply f (XTUPLE_0.fst t)) (XTUPLE_0.snd t)))

theorem uncurry_isFunction (f : TarskiSet.{u}) : FUNCT_1.isFunction (uncurry f) :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda (uncurryDom f)
    (fun t => FUNCT_1.apply (FUNCT_1.apply f (XTUPLE_0.fst t)) (XTUPLE_0.snd t)))).1

theorem def2 (f : TarskiSet.{u}) :
    (∀ t, t ∈ RELAT_1.dom (uncurry f) ↔
      ∃ x g y, t = TARSKI.pair x y ∧ x ∈ RELAT_1.dom f ∧
        FUNCT_1.isFunction g ∧ g = FUNCT_1.apply f x ∧ y ∈ RELAT_1.dom g) ∧
      ∀ t g, t ∈ RELAT_1.dom (uncurry f) → g = FUNCT_1.apply f (XTUPLE_0.fst t) →
        FUNCT_1.apply (uncurry f) t = FUNCT_1.apply g (XTUPLE_0.snd t) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (uncurryDom f)
    (fun t => FUNCT_1.apply (FUNCT_1.apply f (XTUPLE_0.fst t)) (XTUPLE_0.snd t)))
  unfold uncurry
  refine ⟨fun t => by rw [hspec.2.1]; exact uncurryDom_iff f t, fun t g ht hgt => ?_⟩
  rw [hspec.2.2 t (hspec.2.1 ▸ ht), ← hgt]

/-- `FUNCT_5:def 3` — `curry' f := curry (~f)`. -/
noncomputable def curry' (f : TarskiSet.{u}) : TarskiSet.{u} :=
  curry (FUNCT_4.swapDom f)

theorem curry'_isFunction (f : TarskiSet.{u}) : FUNCT_1.isFunction (curry' f) :=
  curry_isFunction (FUNCT_4.swapDom f)

theorem def3 (f : TarskiSet.{u}) : curry' f = curry (FUNCT_4.swapDom f) := rfl

/-- `FUNCT_5:def 4` — `uncurry' f := ~(uncurry f)`. -/
noncomputable def uncurry' (f : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_4.swapDom (uncurry f)

theorem uncurry'_isFunction (f : TarskiSet.{u}) : FUNCT_1.isFunction (uncurry' f) :=
  FUNCT_4.swapDom_isFunction (uncurry f)

theorem def4 (f : TarskiSet.{u}) : uncurry' f = FUNCT_4.swapDom (uncurry f) := rfl

/-! ## Properties of `curry`, `curry'`, `uncurry`, `uncurry'` (`Th19`–`Th55`) -/

/-- `FUNCT_5:19` (`Th19`). -/
theorem th19 {f x y : TarskiSet.{u}} (h : TARSKI.pair x y ∈ RELAT_1.dom f) :
    x ∈ RELAT_1.dom (curry f) ∧ FUNCT_1.isFunction (FUNCT_1.apply (curry f) x) := by
  have hx1 : x ∈ XTUPLE_0.proj1 (RELAT_1.dom f) := (XTUPLE_0.def4 _ x).mpr ⟨y, h⟩
  obtain ⟨g, hg, heq, _, _⟩ := (def1 f).2 x hx1
  exact ⟨(def1 f).1.symm ▸ hx1, heq ▸ hg⟩

/-- `FUNCT_5:20` (`Th20`). -/
theorem th20 {f g x y : TarskiSet.{u}}
    (h : TARSKI.pair x y ∈ RELAT_1.dom f) (hg : g = FUNCT_1.apply (curry f) x) :
    y ∈ RELAT_1.dom g ∧ FUNCT_1.apply g y = FUNCT_1.apply f (TARSKI.pair x y) := by
  have hx1 : x ∈ XTUPLE_0.proj1 (RELAT_1.dom f) := (XTUPLE_0.def4 _ x).mpr ⟨y, h⟩
  obtain ⟨g0, _, heq, hd0, hv0⟩ := (def1 f).2 x hx1
  have hgg0 : g = g0 := hg.trans heq
  subst hgg0
  have hyd : y ∈ RELAT_1.dom g := hd0.symm ▸ (currySliceDom_iff f x y).mpr h
  exact ⟨hyd, hv0 y hyd⟩

/-- `FUNCT_5:21` (unlabeled). -/
theorem th21 {f x y : TarskiSet.{u}} (h : TARSKI.pair x y ∈ RELAT_1.dom f) :
    y ∈ RELAT_1.dom (curry' f) ∧ FUNCT_1.isFunction (FUNCT_1.apply (curry' f) y) :=
  th19 ((FUNCT_4.th42 f x y).mp h)

/-- `FUNCT_5:22` (`Th22`). -/
theorem th22 {f g x y : TarskiSet.{u}}
    (h : TARSKI.pair x y ∈ RELAT_1.dom f) (hg : g = FUNCT_1.apply (curry' f) y) :
    x ∈ RELAT_1.dom g ∧ FUNCT_1.apply g x = FUNCT_1.apply f (TARSKI.pair x y) := by
  have hsw : TARSKI.pair y x ∈ RELAT_1.dom (FUNCT_4.swapDom f) := (FUNCT_4.th42 f x y).mp h
  obtain ⟨hxd, hv⟩ := th20 hsw hg
  exact ⟨hxd, hv.trans (FUNCT_4.th43 hsw)⟩

/-- `FUNCT_5:23` (unlabeled): `dom (curry' f) = proj2 (dom f)`. -/
theorem th23 (f : TarskiSet.{u}) :
    RELAT_1.dom (curry' f) = XTUPLE_0.proj2 (RELAT_1.dom f) :=
  ((def1 (FUNCT_4.swapDom f)).1).trans (th17 f).2.symm

/-- `FUNCT_5:24` (`Th24`). -/
theorem th24 {f X Y : TarskiSet.{u}}
    (hne : ZFMISC_1.product X Y ≠ (∅ : TarskiSet.{u}))
    (hdom : RELAT_1.dom f = ZFMISC_1.product X Y) :
    RELAT_1.dom (curry f) = X ∧ RELAT_1.dom (curry' f) = Y := by
  rw [(def1 f).1, th23, hdom]
  exact ⟨(th9 (Or.inr (Or.inl hne))).1, (th9 (Or.inr (Or.inr hne))).2⟩

/-- `FUNCT_5:25` (`Th25`). -/
theorem th25 {f X Y : TarskiSet.{u}}
    (hdom : RELAT_1.dom f ⊆ ZFMISC_1.product X Y) :
    RELAT_1.dom (curry f) ⊆ X ∧ RELAT_1.dom (curry' f) ⊆ Y := by
  rw [(def1 f).1, th23]
  exact th11 hdom

/-- `FUNCT_5:26` (`Th26`). -/
theorem th26 {f X Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hrng : RELAT_1.rng f ⊆ FUNCT_2.Funcs X Y) :
    RELAT_1.dom (uncurry f) = ZFMISC_1.product (RELAT_1.dom f) X ∧
      RELAT_1.dom (uncurry' f) = ZFMISC_1.product X (RELAT_1.dom f) := by
  have h1 : RELAT_1.dom (uncurry f) = ZFMISC_1.product (RELAT_1.dom f) X := by
    apply eq_of_mem; intro t
    rw [(def2 f).1 t]
    constructor
    · rintro ⟨x, g, y, rfl, hxd, _, hgx, hyd⟩
      have hgrng : g ∈ FUNCT_2.Funcs X Y := hrng _ (hgx ▸ FUNCT_1.th3 hf.2 hxd)
      obtain ⟨_, _, rfl, hdg, _⟩ := (FUNCT_2.def2 X Y g).mp hgrng
      exact ZFMISC_1.th87.mpr ⟨hxd, hdg ▸ hyd⟩
    · intro ht
      obtain ⟨x, y, hxd, hyX, rfl⟩ := (ZFMISC_1.def2 _ _ t).mp ht
      have hfrng : FUNCT_1.apply f x ∈ FUNCT_2.Funcs X Y := hrng _ (FUNCT_1.th3 hf.2 hxd)
      obtain ⟨_, hg, rfl, hdg, _⟩ := (FUNCT_2.def2 X Y (FUNCT_1.apply f x)).mp hfrng
      exact ⟨x, FUNCT_1.apply f x, y, rfl, hxd, hg, rfl, hdg.symm ▸ hyX⟩
  exact ⟨h1, FUNCT_4.th46 h1⟩

/-- `FUNCT_5:27` (unlabeled). -/
theorem th27 {f : TarskiSet.{u}}
    (h : ¬ ∃ x y, TARSKI.pair x y ∈ RELAT_1.dom f) :
    curry f = (∅ : TarskiSet.{u}) ∧ curry' f = (∅ : TarskiSet.{u}) := by
  have ⟨hp1, hp2⟩ := th14 h
  exact ⟨eq_empty_of_dom_empty (curry_isFunction f).1 ((def1 f).1.trans hp1),
    eq_empty_of_dom_empty (curry'_isFunction f).1 ((th23 f).trans hp2)⟩

/-- `FUNCT_5:28` (unlabeled). -/
theorem th28 {f : TarskiSet.{u}}
    (h : ¬ ∃ x, x ∈ RELAT_1.dom f ∧ FUNCT_1.isFunction (FUNCT_1.apply f x)) :
    uncurry f = (∅ : TarskiSet.{u}) ∧ uncurry' f = (∅ : TarskiSet.{u}) := by
  have h1 : uncurry f = (∅ : TarskiSet.{u}) := by
    apply eq_empty_of_dom_empty (uncurry_isFunction f).1
    apply eq_of_mem; intro t
    rw [(def2 f).1 t]
    exact ⟨fun ⟨x, g, _, _, hxd, hg, hgx, _⟩ => (h ⟨x, hxd, hgx ▸ hg⟩).elim,
      fun ht => ((XBOOLE_0.empty_iff t).mp ht).elim⟩
  exact ⟨h1, by unfold uncurry'; rw [h1]; exact th1⟩

/-- `FUNCT_5:29` (`Th29`). -/
theorem th29 {f X Y x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hne : ZFMISC_1.product X Y ≠ (∅ : TarskiSet.{u}))
    (hdom : RELAT_1.dom f = ZFMISC_1.product X Y) (hx : x ∈ X) :
    ∃ g, FUNCT_1.isFunction g ∧ FUNCT_1.apply (curry f) x = g ∧
      RELAT_1.dom g = Y ∧ RELAT_1.rng g ⊆ RELAT_1.rng f ∧
      ∀ y, y ∈ Y → FUNCT_1.apply g y = FUNCT_1.apply f (TARSKI.pair x y) := by
  have hx1 : x ∈ XTUPLE_0.proj1 (RELAT_1.dom f) := by
    rw [hdom, (th9 (Or.inr (Or.inl hne))).1]; exact hx
  obtain ⟨g, hg, heq, hdg, hvg⟩ := (def1 f).2 x hx1
  have hdgY : RELAT_1.dom g = Y := by
    apply eq_of_mem; intro y
    rw [hdg, currySliceDom_iff, hdom, ZFMISC_1.th87]
    exact ⟨fun h => h.2, fun hy => ⟨hx, hy⟩⟩
  refine ⟨g, hg, heq, hdgY, ?_, fun y hy => hvg y (hdgY.symm ▸ hy)⟩
  intro w hw
  obtain ⟨y, hyd, rfl⟩ := (FUNCT_1.def3 hg.2).mp hw
  rw [hvg y hyd]
  exact FUNCT_1.th3 hf.2 (hdom.symm ▸ ZFMISC_1.th87.mpr ⟨hx, hdgY ▸ hyd⟩)

/-- `FUNCT_5:30` (`Th30`). -/
theorem th30 {f x : TarskiSet.{u}} (hx : x ∈ RELAT_1.dom (curry f)) :
    FUNCT_1.isFunction (FUNCT_1.apply (curry f) x) := by
  obtain ⟨g, hg, heq, _, _⟩ := (def1 f).2 x ((def1 f).1 ▸ hx)
  exact heq ▸ hg

/-- `FUNCT_5:31` (`Th31`). -/
theorem th31 {f g x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hx : x ∈ RELAT_1.dom (curry f)) (hg : g = FUNCT_1.apply (curry f) x) :
    RELAT_1.dom g = currySliceDom f x ∧
      RELAT_1.dom g ⊆ XTUPLE_0.proj2 (RELAT_1.dom f) ∧
      RELAT_1.rng g ⊆ RELAT_1.rng f ∧
      ∀ y, y ∈ RELAT_1.dom g →
        FUNCT_1.apply g y = FUNCT_1.apply f (TARSKI.pair x y) ∧
          TARSKI.pair x y ∈ RELAT_1.dom f := by
  obtain ⟨g0, hg0, heq, hd0, hv0⟩ := (def1 f).2 x ((def1 f).1 ▸ hx)
  have hgg0 : g = g0 := hg.trans heq
  subst hgg0
  refine ⟨hd0, ?_, ?_, fun y hy => ⟨hv0 y hy, (currySliceDom_iff f x y).mp (hd0 ▸ hy)⟩⟩
  · intro y hy
    exact (XTUPLE_0.def5 _ y).mpr ⟨x, (currySliceDom_iff f x y).mp (hd0 ▸ hy)⟩
  · intro w hw
    obtain ⟨y, hyd, rfl⟩ := (FUNCT_1.def3 hg0.2).mp hw
    rw [hv0 y hyd]
    exact FUNCT_1.th3 hf.2 ((currySliceDom_iff f x y).mp (hd0 ▸ hyd))

/-- `FUNCT_5:32` (`Th32`). -/
theorem th32 {f X Y y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hne : ZFMISC_1.product X Y ≠ (∅ : TarskiSet.{u}))
    (hdom : RELAT_1.dom f = ZFMISC_1.product X Y) (hy : y ∈ Y) :
    ∃ g, FUNCT_1.isFunction g ∧ FUNCT_1.apply (curry' f) y = g ∧
      RELAT_1.dom g = X ∧ RELAT_1.rng g ⊆ RELAT_1.rng f ∧
      ∀ x, x ∈ X → FUNCT_1.apply g x = FUNCT_1.apply f (TARSKI.pair x y) := by
  have hsw_dom : RELAT_1.dom (FUNCT_4.swapDom f) = ZFMISC_1.product Y X := FUNCT_4.th46 hdom
  have hsw_ne : ZFMISC_1.product Y X ≠ (∅ : TarskiSet.{u}) := by
    intro h0
    rcases ZFMISC_1.th90.mp h0 with rfl | rfl
    · exact hne (ZFMISC_1.th90.mpr (Or.inr rfl))
    · exact hne (ZFMISC_1.th90.mpr (Or.inl rfl))
  obtain ⟨g, hg, heq, hdg, hrng, hvg⟩ :=
    th29 (FUNCT_4.swapDom_isFunction f) hsw_ne hsw_dom hy
  refine ⟨g, hg, heq, hdg, XBOOLE_1.th1 hrng (FUNCT_4.th41 hf), fun x hx => ?_⟩
  rw [hvg x hx]
  exact FUNCT_4.th43 (hsw_dom.symm ▸ ZFMISC_1.th87.mpr ⟨hy, hx⟩)

/-- `FUNCT_5:33` (unlabeled). -/
theorem th33 {f x : TarskiSet.{u}} (hx : x ∈ RELAT_1.dom (curry' f)) :
    FUNCT_1.isFunction (FUNCT_1.apply (curry' f) x) :=
  th30 hx

/-- `FUNCT_5:34` (unlabeled). -/
theorem th34 {f g x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hx : x ∈ RELAT_1.dom (curry' f)) (hg : g = FUNCT_1.apply (curry' f) x) :
    RELAT_1.dom g =
        XTUPLE_0.proj1 (RELAT_1.dom f ∩ ZFMISC_1.product (XTUPLE_0.proj1 (RELAT_1.dom f)) (TARSKI.singleton x)) ∧
      RELAT_1.dom g ⊆ XTUPLE_0.proj1 (RELAT_1.dom f) ∧
      RELAT_1.rng g ⊆ RELAT_1.rng f ∧
      ∀ y, y ∈ RELAT_1.dom g →
        FUNCT_1.apply g y = FUNCT_1.apply f (TARSKI.pair y x) ∧
          TARSKI.pair y x ∈ RELAT_1.dom f := by
  obtain ⟨hd, _, hrng, hv⟩ := th31 (FUNCT_4.swapDom_isFunction f) hx hg
  have hd' : RELAT_1.dom g =
      XTUPLE_0.proj1 (RELAT_1.dom f ∩ ZFMISC_1.product (XTUPLE_0.proj1 (RELAT_1.dom f)) (TARSKI.singleton x)) := by
    apply eq_of_mem; intro y
    rw [hd, currySliceDom_iff, ← FUNCT_4.th42, XTUPLE_0.def4]
    constructor
    · intro hyx
      refine ⟨x, (XBOOLE_0.def4 _ _ _).mpr ⟨hyx, ZFMISC_1.th87.mpr ⟨(XTUPLE_0.def4 _ y).mpr ⟨x, hyx⟩, (singleton_iff x x).mpr rfl⟩⟩⟩
    · rintro ⟨a, ha⟩
      have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp ha
      have hax : a = x := (singleton_iff x a).mp (ZFMISC_1.th87.mp h2).2
      exact hax ▸ h1
  refine ⟨hd', ?_, XBOOLE_1.th1 hrng (FUNCT_4.th41 hf), fun y hy => ?_⟩
  · intro y hy
    have hyx : TARSKI.pair y x ∈ RELAT_1.dom f := (FUNCT_4.th42 f y x).mpr ((currySliceDom_iff _ x y).mp (hd ▸ hy))
    exact (XTUPLE_0.def4 _ y).mpr ⟨x, hyx⟩
  · obtain ⟨h1, h2⟩ := hv y hy
    exact ⟨h1.trans (FUNCT_4.th43 h2), (FUNCT_4.th42 f y x).mpr h2⟩

/-- `FUNCT_5:35` (`Th35`). -/
theorem th35 {f X Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hdom : RELAT_1.dom f = ZFMISC_1.product X Y) :
    RELAT_1.rng (curry f) ⊆ FUNCT_2.Funcs Y (RELAT_1.rng f) ∧
      RELAT_1.rng (curry' f) ⊆ FUNCT_2.Funcs X (RELAT_1.rng f) := by
  by_cases hne : ZFMISC_1.product X Y = (∅ : TarskiSet.{u})
  · have hf0 : f = (∅ : TarskiSet.{u}) := eq_empty_of_dom_empty hf.1 (hdom.trans hne)
    subst hf0
    have ⟨hc0, hc0'⟩ := th27 (f := (∅ : TarskiSet.{u})) (fun ⟨_, _, hp⟩ =>
      (XBOOLE_0.empty_iff _).mp (RELAT_1.th38.1 ▸ hp))
    rw [hc0, hc0', RELAT_1.th38.2]
    exact ⟨XBOOLE_1.th2, XBOOLE_1.th2⟩
  · constructor
    · intro w hw
      obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 (curry_isFunction f).2).mp hw
      have hxX : x ∈ X := (th24 hne hdom).1 ▸ hxd
      obtain ⟨g, hg, heq, hdg, hrng, _⟩ := th29 hf hne hdom hxX
      rw [heq]
      exact (FUNCT_2.def2 Y (RELAT_1.rng f) g).mpr ⟨g, hg, rfl, hdg, hrng⟩
    · intro w hw
      obtain ⟨y, hyd, rfl⟩ := (FUNCT_1.def3 (curry'_isFunction f).2).mp hw
      have hyY : y ∈ Y := (th24 hne hdom).2 ▸ hyd
      obtain ⟨g, hg, heq, hdg, hrng, _⟩ := th32 hf hne hdom hyY
      rw [heq]
      exact (FUNCT_2.def2 X (RELAT_1.rng f) g).mpr ⟨g, hg, rfl, hdg, hrng⟩

/-- `FUNCT_5:36` (unlabeled). -/
theorem th36 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    RELAT_1.rng (curry f) ⊆ PARTFUN1.PFuncs (XTUPLE_0.proj2 (RELAT_1.dom f)) (RELAT_1.rng f) ∧
      RELAT_1.rng (curry' f) ⊆ PARTFUN1.PFuncs (XTUPLE_0.proj1 (RELAT_1.dom f)) (RELAT_1.rng f) := by
  constructor
  · intro w hw
    obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 (curry_isFunction f).2).mp hw
    have hg : FUNCT_1.isFunction (FUNCT_1.apply (curry f) x) := th30 hxd
    obtain ⟨_, hdsub, hrsub, _⟩ := th31 hf hxd rfl
    exact (PARTFUN1.def3 _ _ _).mpr ⟨_, hg, rfl, hdsub, hrsub⟩
  · intro w hw
    obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 (curry'_isFunction f).2).mp hw
    have hg : FUNCT_1.isFunction (FUNCT_1.apply (curry' f) x) := th33 hxd
    obtain ⟨_, hdsub, hrsub, _⟩ := th34 hf hxd rfl
    exact (PARTFUN1.def3 _ _ _).mpr ⟨_, hg, rfl, hdsub, hrsub⟩

/-- `FUNCT_5:37` (`Th37`). -/
theorem th37 {f X Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hrng : RELAT_1.rng f ⊆ PARTFUN1.PFuncs X Y) :
    RELAT_1.dom (uncurry f) ⊆ ZFMISC_1.product (RELAT_1.dom f) X ∧
      RELAT_1.dom (uncurry' f) ⊆ ZFMISC_1.product X (RELAT_1.dom f) := by
  have h1 : RELAT_1.dom (uncurry f) ⊆ ZFMISC_1.product (RELAT_1.dom f) X := by
    intro t ht
    obtain ⟨x, g, y, rfl, hxd, _, hgx, hyd⟩ := ((def2 f).1 t).mp ht
    have hgrng : g ∈ PARTFUN1.PFuncs X Y := hrng _ (hgx ▸ FUNCT_1.th3 hf.2 hxd)
    obtain ⟨_, _, rfl, hdg, _⟩ := (PARTFUN1.def3 X Y g).mp hgrng
    exact ZFMISC_1.th87.mpr ⟨hxd, hdg y hyd⟩
  exact ⟨h1, FUNCT_4.th45 h1⟩

/-- `FUNCT_5:38` (`Th38`). -/
theorem th38 {f g x y : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hx : x ∈ RELAT_1.dom f) (hgx : g = FUNCT_1.apply f x) (hy : y ∈ RELAT_1.dom g) :
    TARSKI.pair x y ∈ RELAT_1.dom (uncurry f) ∧
      FUNCT_1.apply (uncurry f) (TARSKI.pair x y) = FUNCT_1.apply g y ∧
      FUNCT_1.apply g y ∈ RELAT_1.rng (uncurry f) := by
  have hp : TARSKI.pair x y ∈ RELAT_1.dom (uncurry f) :=
    ((def2 f).1 _).mpr ⟨x, g, y, rfl, hx, hg, hgx, hy⟩
  have hv : FUNCT_1.apply (uncurry f) (TARSKI.pair x y) = FUNCT_1.apply g y := by
    have h := (def2 f).2 (TARSKI.pair x y) g hp (by rw [XTUPLE_0.fst_pair]; exact hgx)
    rwa [XTUPLE_0.snd_pair] at h
  exact ⟨hp, hv, hv ▸ FUNCT_1.th3 (uncurry_isFunction f).2 hp⟩

/-- `FUNCT_5:39` (unlabeled). -/
theorem th39 {f g x y : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hx : x ∈ RELAT_1.dom f) (hgx : g = FUNCT_1.apply f x) (hy : y ∈ RELAT_1.dom g) :
    TARSKI.pair y x ∈ RELAT_1.dom (uncurry' f) ∧
      FUNCT_1.apply (uncurry' f) (TARSKI.pair y x) = FUNCT_1.apply g y ∧
      FUNCT_1.apply g y ∈ RELAT_1.rng (uncurry' f) := by
  obtain ⟨hp, hv, _⟩ := th38 hg hx hgx hy
  have hp' : TARSKI.pair y x ∈ RELAT_1.dom (uncurry' f) :=
    (FUNCT_4.th42 (uncurry f) x y).mp hp
  have hv' : FUNCT_1.apply (uncurry' f) (TARSKI.pair y x) = FUNCT_1.apply g y :=
    (FUNCT_4.th43 hp').trans hv
  exact ⟨hp', hv', hv' ▸ FUNCT_1.th3 (uncurry'_isFunction f).2 hp'⟩

/-- `FUNCT_5:40` (`Th40`). -/
theorem th40 {f X Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hrng : RELAT_1.rng f ⊆ PARTFUN1.PFuncs X Y) :
    RELAT_1.rng (uncurry f) ⊆ Y ∧ RELAT_1.rng (uncurry' f) ⊆ Y := by
  have h1 : RELAT_1.rng (uncurry f) ⊆ Y := by
    intro w hw
    obtain ⟨t, htd, rfl⟩ := (FUNCT_1.def3 (uncurry_isFunction f).2).mp hw
    obtain ⟨x, g, y, rfl, hxd, hg, hgx, hyd⟩ := ((def2 f).1 t).mp htd
    have hgrng : g ∈ PARTFUN1.PFuncs X Y := hrng _ (hgx ▸ FUNCT_1.th3 hf.2 hxd)
    obtain ⟨_, _, rfl, _, hrgY⟩ := (PARTFUN1.def3 X Y g).mp hgrng
    rw [(th38 hg hxd hgx hyd).2.1]
    exact hrgY _ (FUNCT_1.th3 hg.2 hyd)
  exact ⟨h1, XBOOLE_1.th1 (FUNCT_4.th41 (uncurry_isFunction f)) h1⟩

/-- `FUNCT_5:41` (`Th41`). -/
theorem th41 {f X Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hrng : RELAT_1.rng f ⊆ FUNCT_2.Funcs X Y) :
    RELAT_1.rng (uncurry f) ⊆ Y ∧ RELAT_1.rng (uncurry' f) ⊆ Y := by
  have hpf : RELAT_1.rng f ⊆ PARTFUN1.PFuncs X Y := by
    intro z hz
    obtain ⟨_, hg, rfl, hdg, hrg⟩ := (FUNCT_2.def2 X Y z).mp (hrng z hz)
    exact (PARTFUN1.def3 X Y z).mpr ⟨z, hg, rfl, hdg ▸ subset_refl X, hrg⟩
  exact th40 hf hpf

/-- `FUNCT_5:42` (`Th42`). -/
theorem th42 :
    curry (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) ∧
      curry' (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  th27 (fun ⟨_, _, hp⟩ => (XBOOLE_0.empty_iff _).mp (RELAT_1.th38.1 ▸ hp))

/-- `FUNCT_5:43` (`Th43`). -/
theorem th43 :
    uncurry (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) ∧
      uncurry' (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  th28 (fun ⟨_, hx, _⟩ => (XBOOLE_0.empty_iff _).mp (RELAT_1.th38.1 ▸ hx))

/-- `FUNCT_5:50` (`Th50`). -/
theorem th50 {f X Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hdom : RELAT_1.dom f ⊆ ZFMISC_1.product X Y) :
    uncurry (curry f) = f ∧ uncurry' (curry' f) = f := by
  have huc : uncurry (curry f) = f := by
    have hdom_eq : RELAT_1.dom (uncurry (curry f)) = RELAT_1.dom f := by
      apply eq_of_mem; intro t
      rw [(def2 (curry f)).1 t]
      constructor
      · rintro ⟨x, g, y, rfl, hxd, _, hgx, hyd⟩
        exact ((th31 hf hxd hgx).2.2.2 y hyd).2
      · intro ht
        obtain ⟨x, y, _, _, rfl⟩ := (ZFMISC_1.def2 X Y t).mp (hdom t ht)
        have ⟨hx1, hg⟩ := th19 ht
        have ⟨hyd, _⟩ := th20 ht rfl
        exact ⟨x, FUNCT_1.apply (curry f) x, y, rfl, hx1, hg, rfl, hyd⟩
    apply FUNCT_1.th2 (uncurry_isFunction (curry f)) hf hdom_eq
    intro t ht
    obtain ⟨x, y, _, _, rfl⟩ := (ZFMISC_1.def2 X Y t).mp (hdom t (hdom_eq ▸ ht))
    have ⟨hx1, hg⟩ := th19 (hdom_eq ▸ ht)
    have ⟨hyd, hgy⟩ := th20 (hdom_eq ▸ ht) rfl
    exact (th38 hg hx1 rfl hyd).2.1.trans hgy
  have huc' : uncurry' (curry' f) = f := by
    have hsw_dom : RELAT_1.dom (FUNCT_4.swapDom f) ⊆ ZFMISC_1.product Y X := FUNCT_4.th45 hdom
    have h1 : uncurry (curry (FUNCT_4.swapDom f)) = FUNCT_4.swapDom f := by
      have hdom_eq : RELAT_1.dom (uncurry (curry (FUNCT_4.swapDom f))) = RELAT_1.dom (FUNCT_4.swapDom f) := by
        apply eq_of_mem; intro t
        rw [(def2 _).1 t]
        constructor
        · rintro ⟨x, g, y, rfl, hxd, _, hgx, hyd⟩
          exact ((th31 (FUNCT_4.swapDom_isFunction f) hxd hgx).2.2.2 y hyd).2
        · intro ht
          obtain ⟨x, y, _, _, rfl⟩ := (ZFMISC_1.def2 Y X t).mp (hsw_dom t ht)
          have ⟨hx1, hg⟩ := th19 ht
          have ⟨hyd, _⟩ := th20 ht rfl
          exact ⟨x, FUNCT_1.apply (curry (FUNCT_4.swapDom f)) x, y, rfl, hx1, hg, rfl, hyd⟩
      apply FUNCT_1.th2 (uncurry_isFunction _) (FUNCT_4.swapDom_isFunction f) hdom_eq
      intro t ht
      obtain ⟨x, y, _, _, rfl⟩ := (ZFMISC_1.def2 Y X t).mp (hsw_dom t (hdom_eq ▸ ht))
      have ⟨hx1, hg⟩ := th19 (hdom_eq ▸ ht)
      have ⟨hyd, hgy⟩ := th20 (hdom_eq ▸ ht) rfl
      exact (th38 hg hx1 rfl hyd).2.1.trans hgy
    unfold uncurry' curry'
    rw [h1]
    exact FUNCT_4.th52 hf hdom
  exact ⟨huc, huc'⟩

/-- `FUNCT_5:49` (unlabeled). -/
theorem th49 {f X Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hdom : RELAT_1.dom f = ZFMISC_1.product X Y) :
    uncurry (curry f) = f ∧ uncurry' (curry' f) = f :=
  th50 hf (by rw [hdom])

/-- `FUNCT_5:52` (unlabeled). -/
theorem th52 {f1 f2 X Y : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hd1 : RELAT_1.dom f1 ⊆ ZFMISC_1.product X Y)
    (hd2 : RELAT_1.dom f2 ⊆ ZFMISC_1.product X Y)
    (heq : curry f1 = curry f2) : f1 = f2 := by
  have h1 := (th50 hf1 hd1).1
  have h2 := (th50 hf2 hd2).1
  rw [← h1, heq, h2]

/-- `FUNCT_5:53` (unlabeled). -/
theorem th53 {f1 f2 X Y : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hd1 : RELAT_1.dom f1 ⊆ ZFMISC_1.product X Y)
    (hd2 : RELAT_1.dom f2 ⊆ ZFMISC_1.product X Y)
    (heq : curry' f1 = curry' f2) : f1 = f2 := by
  have h1 := (th50 hf1 hd1).2
  have h2 := (th50 hf2 hd2).2
  rw [← h1, heq, h2]

/-- `FUNCT_5:44` (`Th44`). -/
theorem th44 {f1 f2 X Y : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hd1 : RELAT_1.dom f1 = ZFMISC_1.product X Y)
    (hd2 : RELAT_1.dom f2 = ZFMISC_1.product X Y)
    (heq : curry f1 = curry f2) : f1 = f2 :=
  th52 hf1 hf2 (by rw [hd1]) (by rw [hd2]) heq

/-- `FUNCT_5:45` (`Th45`). -/
theorem th45 {f1 f2 X Y : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hd1 : RELAT_1.dom f1 = ZFMISC_1.product X Y)
    (hd2 : RELAT_1.dom f2 = ZFMISC_1.product X Y)
    (heq : curry' f1 = curry' f2) : f1 = f2 :=
  th53 hf1 hf2 (by rw [hd1]) (by rw [hd2]) heq

/-- `FUNCT_5:51` (`Th51`). -/
theorem th51 {f X Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hrng : RELAT_1.rng f ⊆ PARTFUN1.PFuncs X Y)
    (hne0 : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng f) :
    curry (uncurry f) = f ∧ curry' (uncurry' f) = f := by
  have hcu : curry (uncurry f) = f := by
    have hdom_eq : RELAT_1.dom (curry (uncurry f)) = RELAT_1.dom f := by
      apply eq_of_mem; intro x
      rw [(def1 (uncurry f)).1, XTUPLE_0.def4]
      constructor
      · rintro ⟨y, hp⟩
        obtain ⟨x', _, _, heq, hxd, _, _, _⟩ := ((def2 f).1 _).mp hp
        exact (XTUPLE_0.th1 heq).1 ▸ hxd
      · intro hxd
        have hfrng : FUNCT_1.apply f x ∈ RELAT_1.rng f := FUNCT_1.th3 hf.2 hxd
        have hne : FUNCT_1.apply f x ≠ (∅ : TarskiSet.{u}) := fun h0 => hne0 (h0 ▸ hfrng)
        obtain ⟨_, hg, rfl, _, _⟩ := (PARTFUN1.def3 X Y (FUNCT_1.apply f x)).mp (hrng _ hfrng)
        have hdne : RELAT_1.dom (FUNCT_1.apply f x) ≠ (∅ : TarskiSet.{u}) :=
          fun h0 => hne (eq_empty_of_dom_empty hg.1 h0)
        obtain ⟨y, hy⟩ := XBOOLE_0.th7 hdne
        exact ⟨y, (th38 hg hxd rfl hy).1⟩
    apply FUNCT_1.th2 (curry_isFunction (uncurry f)) hf hdom_eq
    intro x hx
    have hxd : x ∈ RELAT_1.dom f := hdom_eq ▸ hx
    obtain ⟨_, hg, heq_g, _, _⟩ :=
      (PARTFUN1.def3 X Y (FUNCT_1.apply f x)).mp (hrng _ (FUNCT_1.th3 hf.2 hxd))
    subst heq_g
    have hcg : FUNCT_1.isFunction (FUNCT_1.apply (curry (uncurry f)) x) := th30 hx
    obtain ⟨hd_cg, _, _, hv_cg⟩ := th31 (uncurry_isFunction f) hx rfl
    have hdom_g : RELAT_1.dom (FUNCT_1.apply (curry (uncurry f)) x) =
        RELAT_1.dom (FUNCT_1.apply f x) := by
      apply eq_of_mem; intro y
      rw [hd_cg, currySliceDom_iff, (def2 f).1]
      constructor
      · rintro ⟨x', g', y', heq, _, _, hgx', hy'⟩
        have ⟨hxx', hyy'⟩ := XTUPLE_0.th1 heq
        subst hxx'; subst hyy'; subst hgx'
        exact hy'
      · intro hy
        exact ⟨x, FUNCT_1.apply f x, y, rfl, hxd, hg, rfl, hy⟩
    apply FUNCT_1.th2 hcg hg hdom_g
    intro y hy
    have hy' : y ∈ RELAT_1.dom (FUNCT_1.apply f x) := hdom_g ▸ hy
    exact (hv_cg y hy).1.trans (th38 hg hxd rfl hy').2.1
  have hcu' : curry' (uncurry' f) = f := by
    unfold curry' uncurry'
    rw [FUNCT_4.th52 (uncurry_isFunction f) (th37 hf hrng).1]
    exact hcu
  exact ⟨hcu, hcu'⟩

/-- `FUNCT_5:48` (`Th48`). -/
theorem th48 {f X Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hrng : RELAT_1.rng f ⊆ FUNCT_2.Funcs X Y) (hX : X ≠ (∅ : TarskiSet.{u})) :
    curry (uncurry f) = f ∧ curry' (uncurry' f) = f := by
  have hpf : RELAT_1.rng f ⊆ PARTFUN1.PFuncs X Y := by
    intro z hz
    obtain ⟨_, hg, rfl, hdg, hrg⟩ := (FUNCT_2.def2 X Y z).mp (hrng z hz)
    exact (PARTFUN1.def3 X Y z).mpr ⟨z, hg, rfl, hdg ▸ subset_refl X, hrg⟩
  have hne0 : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng f := by
    intro h0
    obtain ⟨_, _, hEq, hdg, _⟩ := (FUNCT_2.def2 X Y ∅).mp (hrng ∅ h0)
    rw [← hEq, RELAT_1.th38.1] at hdg
    exact hX hdg.symm
  exact th51 hf hpf hne0

/-- `FUNCT_5:54` (unlabeled). -/
theorem th54 {f1 f2 X Y : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hr1 : RELAT_1.rng f1 ⊆ PARTFUN1.PFuncs X Y)
    (hr2 : RELAT_1.rng f2 ⊆ PARTFUN1.PFuncs X Y)
    (hn1 : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng f1)
    (hn2 : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng f2)
    (heq : uncurry f1 = uncurry f2) : f1 = f2 := by
  have h1 := (th51 hf1 hr1 hn1).1
  have h2 := (th51 hf2 hr2 hn2).1
  rw [← h1, heq, h2]

/-- `FUNCT_5:55` (unlabeled). -/
theorem th55 {f1 f2 X Y : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hr1 : RELAT_1.rng f1 ⊆ PARTFUN1.PFuncs X Y)
    (hr2 : RELAT_1.rng f2 ⊆ PARTFUN1.PFuncs X Y)
    (hn1 : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng f1)
    (hn2 : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng f2)
    (heq : uncurry' f1 = uncurry' f2) : f1 = f2 := by
  have h1 := (th51 hf1 hr1 hn1).2
  have h2 := (th51 hf2 hr2 hn2).2
  rw [← h1, heq, h2]

/-- `FUNCT_5:46` (`Th46`). -/
theorem th46 {f1 f2 X Y : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hr1 : RELAT_1.rng f1 ⊆ FUNCT_2.Funcs X Y)
    (hr2 : RELAT_1.rng f2 ⊆ FUNCT_2.Funcs X Y)
    (hX : X ≠ (∅ : TarskiSet.{u}))
    (heq : uncurry f1 = uncurry f2) : f1 = f2 := by
  have h1 := (th48 hf1 hr1 hX).1
  have h2 := (th48 hf2 hr2 hX).1
  rw [← h1, heq, h2]

/-- `FUNCT_5:47` (unlabeled). -/
theorem th47 {f1 f2 X Y : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hr1 : RELAT_1.rng f1 ⊆ FUNCT_2.Funcs X Y)
    (hr2 : RELAT_1.rng f2 ⊆ FUNCT_2.Funcs X Y)
    (hX : X ≠ (∅ : TarskiSet.{u}))
    (heq : uncurry' f1 = uncurry' f2) : f1 = f2 := by
  have h1 := (th48 hf1 hr1 hX).2
  have h2 := (th48 hf2 hr2 hX).2
  rw [← h1, heq, h2]

/-! ## Exponential laws for `Funcs` (`Th56`–`Th66`) -/

/-- `FUNCT_5:56` (`Th56`): `X ⊆ Y → Funcs(Z, X) ⊆ Funcs(Z, Y)`. -/
theorem th56 {X Y Z : TarskiSet.{u}} (h : X ⊆ Y) :
    FUNCT_2.Funcs Z X ⊆ FUNCT_2.Funcs Z Y := by
  intro z hz
  obtain ⟨_, hf, rfl, hdom, hrng⟩ := (FUNCT_2.def2 Z X z).mp hz
  exact (FUNCT_2.def2 Z Y z).mpr ⟨z, hf, rfl, hdom, XBOOLE_1.th1 hrng h⟩

/-- `FUNCT_5:57` (`Th57`): `Funcs(∅, X) = {∅}`. -/
theorem th57 (X : TarskiSet.{u}) :
    FUNCT_2.Funcs (∅ : TarskiSet.{u}) X = TARSKI.singleton (∅ : TarskiSet.{u}) := by
  apply eq_of_mem; intro z
  rw [FUNCT_2.def2, singleton_iff]
  constructor
  · rintro ⟨_, hf, rfl, hdom, _⟩
    exact eq_empty_of_dom_empty hf.1 hdom
  · rintro rfl
    exact ⟨∅, FUNCT_1.empty_isFunction, rfl, RELAT_1.th38.1, by rw [RELAT_1.th38.2]; exact XBOOLE_1.th2⟩

/-- `FUNCT_5:58` (unlabeled): `X` is equipotent to `Funcs({x}, X)`. -/
theorem th58 (X x : TarskiSet.{u}) :
    TARSKI.are_equipotent X (FUNCT_2.Funcs (TARSKI.singleton x) X) ∧
      CARD_1.card X = CARD_1.card (FUNCT_2.Funcs (TARSKI.singleton x) X) := by
  obtain ⟨f, hf, hdf, hvf⟩ :=
    FUNCT_1.sch_Lambda X (fun y => FUNCOP_1.mapsTo (TARSKI.singleton x) y)
  have hf1 : FUNCT_1.isOneToOne f := by
    intro y1 y2 hy1 hy2 heq
    rw [hvf y1 (hdf ▸ hy1), hvf y2 (hdf ▸ hy2)] at heq
    have h1 := FUNCOP_1.th7 (A := TARSKI.singleton x) (z := y1) ((singleton_iff x x).mpr rfl)
    have h2 := FUNCOP_1.th7 (A := TARSKI.singleton x) (z := y2) ((singleton_iff x x).mpr rfl)
    rw [← h1, heq, h2]
  have hrf : RELAT_1.rng f = FUNCT_2.Funcs (TARSKI.singleton x) X := by
    apply eq_of_mem; intro g
    rw [FUNCT_1.def3 hf.2, FUNCT_2.def2]
    constructor
    · rintro ⟨y, hyd, rfl⟩
      rw [hvf y (hdf ▸ hyd)]
      refine ⟨_, FUNCOP_1.mapsTo_isFunction _ y, rfl, FUNCOP_1.mapsTo_dom _ y, ?_⟩
      exact XBOOLE_1.th1 (FUNCOP_1.th13 _ y).2 (ZFMISC_1.th31.mpr (hdf ▸ hyd))
    · rintro ⟨_, hg, rfl, hdg, hrg⟩
      have hxd : x ∈ RELAT_1.dom g := hdg.symm ▸ (singleton_iff x x).mpr rfl
      have hgxX : FUNCT_1.apply g x ∈ X := hrg _ (FUNCT_1.th3 hg.2 hxd)
      refine ⟨FUNCT_1.apply g x, hdf.symm ▸ hgxX, ?_⟩
      rw [hvf _ hgxX]
      apply FUNCT_1.th2 hg (FUNCOP_1.mapsTo_isFunction _ _) (hdg.trans (FUNCOP_1.mapsTo_dom _ _).symm)
      intro a ha
      have hax : a = x := (singleton_iff x a).mp (hdg ▸ ha)
      rw [hax, FUNCOP_1.th7 ((singleton_iff x x).mpr rfl)]
  have heq : TARSKI.are_equipotent X (FUNCT_2.Funcs (TARSKI.singleton x) X) :=
    (WELLORD2.are_equipotent_fun _ _).mpr ⟨f, hf, hf1, hdf, hrf⟩
  exact ⟨heq, (CARD_1.th5 _ _).mp heq⟩

/-- `FUNCT_5:59` (`Th59`): `Funcs(X, {x}) = {X --> x}`. -/
theorem th59 (X x : TarskiSet.{u}) :
    FUNCT_2.Funcs X (TARSKI.singleton x) = TARSKI.singleton (FUNCOP_1.mapsTo X x) := by
  apply eq_of_mem; intro g
  rw [FUNCT_2.def2, singleton_iff]
  constructor
  · rintro ⟨_, hg, rfl, hdg, hrg⟩
    apply FUNCT_1.th2 hg (FUNCOP_1.mapsTo_isFunction X x) (hdg.trans (FUNCOP_1.mapsTo_dom X x).symm)
    intro a ha
    rw [FUNCOP_1.th7 (hdg ▸ ha)]
    exact (singleton_iff x _).mp (hrg _ (FUNCT_1.th3 hg.2 ha))
  · rintro rfl
    exact ⟨_, FUNCOP_1.mapsTo_isFunction X x, rfl, FUNCOP_1.mapsTo_dom X x, (FUNCOP_1.th13 X x).2⟩

/-- `FUNCT_5:60` (`Th60`): equipotence preserves `Funcs`. -/
theorem th60 {X1 Y1 X2 Y2 : TarskiSet.{u}}
    (h1 : TARSKI.are_equipotent X1 Y1) (h2 : TARSKI.are_equipotent X2 Y2) :
    TARSKI.are_equipotent (FUNCT_2.Funcs X1 X2) (FUNCT_2.Funcs Y1 Y2) ∧
      CARD_1.card (FUNCT_2.Funcs X1 X2) = CARD_1.card (FUNCT_2.Funcs Y1 Y2) := by
  obtain ⟨p, hp, hp1, hdp, hrp⟩ :=
    (WELLORD2.are_equipotent_fun Y1 X1).mp (WELLORD2.are_equipotent_symm h1)
  obtain ⟨q, hq, hq1, hdq, hrq⟩ := (WELLORD2.are_equipotent_fun X2 Y2).mp h2
  let pinv := FUNCT_1.inv p
  let qinv := FUNCT_1.inv q
  have hpinv : FUNCT_1.isFunction pinv := FUNCT_1.inv_isFunction hp hp1
  have hqinv : FUNCT_1.isFunction qinv := FUNCT_1.inv_isFunction hq hq1
  have hdpinv : RELAT_1.dom pinv = X1 := (FUNCT_1.th33 hp1).1.symm.trans hrp
  have hrpinv : RELAT_1.rng pinv = Y1 := (FUNCT_1.th33 hp1).2.symm.trans hdp
  have hdqinv : RELAT_1.dom qinv = Y2 := (FUNCT_1.th33 hq1).1.symm.trans hrq
  have hrqinv : RELAT_1.rng qinv = X2 := (FUNCT_1.th33 hq1).2.symm.trans hdq
  obtain ⟨F, hF, hdF, hvF⟩ :=
    sch_LambdaFS (FUNCT_2.Funcs X1 X2) (fun g => RELAT_1.comp (RELAT_1.comp p g) q)
  have hF1 : FUNCT_1.isOneToOne F := by
    intro g1 g2 hg1 hg2 heq
    have hg1m : g1 ∈ FUNCT_2.Funcs X1 X2 := hdF ▸ hg1
    have hg2m : g2 ∈ FUNCT_2.Funcs X1 X2 := hdF ▸ hg2
    rw [hvF g1 hg1m, hvF g2 hg2m] at heq
    obtain ⟨_, hfn1, rfl, hdg1, hrg1⟩ := (FUNCT_2.def2 X1 X2 g1).mp hg1m
    obtain ⟨_, hfn2, rfl, hdg2, hrg2⟩ := (FUNCT_2.def2 X1 X2 g2).mp hg2m
    apply FUNCT_1.th2 hfn1 hfn2 (hdg1.trans hdg2.symm)
    intro x hx
    have hxX1 : x ∈ X1 := hdg1 ▸ hx
    obtain ⟨y, hyd, hpy⟩ := (FUNCT_1.def3 hp.2).mp (hrp.symm ▸ hxX1)
    have hpy1 : FUNCT_1.apply p y ∈ RELAT_1.dom g1 := hdg1.symm ▸ (hpy ▸ hxX1)
    have hpy2 : FUNCT_1.apply p y ∈ RELAT_1.dom g2 := hdg2.symm ▸ (hpy ▸ hxX1)
    have hy_pg1 : y ∈ RELAT_1.dom (RELAT_1.comp p g1) := (FUNCT_1.th11 hp.2).mpr ⟨hyd, hpy1⟩
    have hy_pg2 : y ∈ RELAT_1.dom (RELAT_1.comp p g2) := (FUNCT_1.th11 hp.2).mpr ⟨hyd, hpy2⟩
    have hpg1_val : FUNCT_1.apply (RELAT_1.comp p g1) y = FUNCT_1.apply g1 x := by
      rw [FUNCT_1.th12 hp.2 hfn1.2 hy_pg1, ← hpy]
    have hpg2_val : FUNCT_1.apply (RELAT_1.comp p g2) y = FUNCT_1.apply g2 x := by
      rw [FUNCT_1.th12 hp.2 hfn2.2 hy_pg2, ← hpy]
    have hy_c1 : y ∈ RELAT_1.dom (RELAT_1.comp (RELAT_1.comp p g1) q) :=
      (FUNCT_1.th11 (FUNCT_1.comp_isFunction hp hfn1).2).mpr
        ⟨hy_pg1, hdq.symm ▸ (hpg1_val ▸ hrg1 _ (FUNCT_1.th3 hfn1.2 hx))⟩
    have hy_c2 : y ∈ RELAT_1.dom (RELAT_1.comp (RELAT_1.comp p g2) q) :=
      (FUNCT_1.th11 (FUNCT_1.comp_isFunction hp hfn2).2).mpr
        ⟨hy_pg2, hdq.symm ▸ (hpg2_val ▸ hrg2 _ (FUNCT_1.th3 hfn2.2 (hdg2.symm ▸ hxX1)))⟩
    have hqv : FUNCT_1.apply q (FUNCT_1.apply g1 x) = FUNCT_1.apply q (FUNCT_1.apply g2 x) := by
      rw [← hpg1_val, ← hpg2_val,
        ← FUNCT_1.th12 (FUNCT_1.comp_isFunction hp hfn1).2 hq.2 hy_c1,
        ← FUNCT_1.th12 (FUNCT_1.comp_isFunction hp hfn2).2 hq.2 hy_c2, heq]
    exact hq1 _ _ (hdq.symm ▸ hrg1 _ (FUNCT_1.th3 hfn1.2 hx))
      (hdq.symm ▸ hrg2 _ (FUNCT_1.th3 hfn2.2 (hdg2.symm ▸ hxX1))) hqv
  have hrF : RELAT_1.rng F = FUNCT_2.Funcs Y1 Y2 := by
    apply eq_of_mem; intro k
    rw [FUNCT_1.def3 hF.2, FUNCT_2.def2]
    constructor
    · rintro ⟨g, hgd, rfl⟩
      have hgm : g ∈ FUNCT_2.Funcs X1 X2 := hdF ▸ hgd
      rw [hvF g hgm]
      obtain ⟨_, hg, rfl, hdg, hrg⟩ := (FUNCT_2.def2 X1 X2 g).mp hgm
      have hpg_dom : RELAT_1.dom (RELAT_1.comp p g) = Y1 :=
        (RELAT_1.th27 (hrp ▸ (hdg ▸ subset_refl X1))).trans hdp
      have hpg_rng : RELAT_1.rng (RELAT_1.comp p g) ⊆ RELAT_1.dom q :=
        XBOOLE_1.th1 RELAT_1.th26 (hdq.symm ▸ hrg)
      refine ⟨_, FUNCT_1.comp_isFunction (FUNCT_1.comp_isFunction hp hg) hq, rfl,
        (RELAT_1.th27 hpg_rng).trans hpg_dom, hrq ▸ RELAT_1.th26⟩
    · rintro ⟨_, hk, rfl, hdk, hrk⟩
      let g := RELAT_1.comp (RELAT_1.comp pinv k) qinv
      have hpk_dom : RELAT_1.dom (RELAT_1.comp pinv k) = X1 :=
        (RELAT_1.th27 (hrpinv ▸ (hdk ▸ subset_refl Y1))).trans hdpinv
      have hpk_rng : RELAT_1.rng (RELAT_1.comp pinv k) ⊆ RELAT_1.dom qinv :=
        XBOOLE_1.th1 RELAT_1.th26 (hdqinv.symm ▸ hrk)
      have hgm : g ∈ FUNCT_2.Funcs X1 X2 :=
        (FUNCT_2.def2 X1 X2 g).mpr
          ⟨g, FUNCT_1.comp_isFunction (FUNCT_1.comp_isFunction hpinv hk) hqinv, rfl,
            (RELAT_1.th27 hpk_rng).trans hpk_dom, hrqinv ▸ RELAT_1.th26⟩
      refine ⟨g, hdF.symm ▸ hgm, ?_⟩
      rw [hvF g hgm]
      have hg_fn := FUNCT_1.comp_isFunction (FUNCT_1.comp_isFunction hpinv hk) hqinv
      have hdg : RELAT_1.dom g = X1 := (RELAT_1.th27 hpk_rng).trans hpk_dom
      have hrg : RELAT_1.rng g ⊆ X2 := hrqinv ▸ RELAT_1.th26
      have hpg_dom : RELAT_1.dom (RELAT_1.comp p g) = Y1 :=
        (RELAT_1.th27 (hrp ▸ (hdg ▸ subset_refl X1))).trans hdp
      have hpg_rng : RELAT_1.rng (RELAT_1.comp p g) ⊆ RELAT_1.dom q :=
        XBOOLE_1.th1 RELAT_1.th26 (hdq.symm ▸ hrg)
      have hdom_c : RELAT_1.dom (RELAT_1.comp (RELAT_1.comp p g) q) = Y1 :=
        (RELAT_1.th27 hpg_rng).trans hpg_dom
      apply FUNCT_1.th2 hk (FUNCT_1.comp_isFunction (FUNCT_1.comp_isFunction hp hg_fn) hq)
        (hdk.trans hdom_c.symm)
      intro y hy
      have hyY1 : y ∈ Y1 := hdk ▸ hy
      have hyp : y ∈ RELAT_1.dom p := hdp.symm ▸ hyY1
      have hpyX1 : FUNCT_1.apply p y ∈ X1 := hrp ▸ FUNCT_1.th3 hp.2 hyp
      have hy_pg : y ∈ RELAT_1.dom (RELAT_1.comp p g) := (FUNCT_1.th11 hp.2).mpr ⟨hyp, hdg.symm ▸ hpyX1⟩
      have hy_c : y ∈ RELAT_1.dom (RELAT_1.comp (RELAT_1.comp p g) q) := hdom_c.symm ▸ hyY1
      rw [FUNCT_1.th12 (FUNCT_1.comp_isFunction hp hg_fn).2 hq.2 hy_c,
        FUNCT_1.th12 hp.2 hg_fn.2 hy_pg]
      have hpinv_py : FUNCT_1.apply pinv (FUNCT_1.apply p y) = y := (FUNCT_1.th34 hp hp1 hyp).1
      have hpy_pk : FUNCT_1.apply p y ∈ RELAT_1.dom (RELAT_1.comp pinv k) :=
        hpk_dom.symm ▸ hpyX1
      have hpy_g : FUNCT_1.apply p y ∈ RELAT_1.dom g := hdg.symm ▸ hpyX1
      have hgv : FUNCT_1.apply g (FUNCT_1.apply p y) = FUNCT_1.apply qinv (FUNCT_1.apply k y) := by
        rw [FUNCT_1.th12 (FUNCT_1.comp_isFunction hpinv hk).2 hqinv.2 hpy_g,
          FUNCT_1.th12 hpinv.2 hk.2 hpy_pk, hpinv_py]
      rw [hgv]
      exact ((FUNCT_1.th35 hq hq1 (hrq.symm ▸ hrk _ (FUNCT_1.th3 hk.2 hy))).1).symm
  have heq : TARSKI.are_equipotent (FUNCT_2.Funcs X1 X2) (FUNCT_2.Funcs Y1 Y2) :=
    (WELLORD2.are_equipotent_fun _ _).mpr ⟨F, hF, hF1, hdF, hrF⟩
  exact ⟨heq, (CARD_1.th5 _ _).mp heq⟩

/-- `FUNCT_5:61` (unlabeled). -/
theorem th61 {X1 Y1 X2 Y2 : TarskiSet.{u}}
    (h1 : CARD_1.card X1 = CARD_1.card Y1) (h2 : CARD_1.card X2 = CARD_1.card Y2) :
    CARD_1.card (FUNCT_2.Funcs X1 X2) = CARD_1.card (FUNCT_2.Funcs Y1 Y2) :=
  (th60 ((CARD_1.th5 X1 Y1).mpr h1) ((CARD_1.th5 X2 Y2).mpr h2)).2

/-- `FUNCT_5:62` (unlabeled): `Funcs(X1 ∪ X2, X) ≈ [:Funcs(X1, X), Funcs(X2, X):]` for disjoint `X1, X2`. -/
theorem th62 {X1 X2 X : TarskiSet.{u}} (hmiss : XBOOLE_0.misses X1 X2) :
    TARSKI.are_equipotent (FUNCT_2.Funcs (X1 ∪ X2) X)
      (ZFMISC_1.product (FUNCT_2.Funcs X1 X) (FUNCT_2.Funcs X2 X)) ∧
      CARD_1.card (FUNCT_2.Funcs (X1 ∪ X2) X) =
        CARD_1.card (ZFMISC_1.product (FUNCT_2.Funcs X1 X) (FUNCT_2.Funcs X2 X)) := by
  obtain ⟨F, hF, hdF, hvF⟩ :=
    sch_LambdaFS (FUNCT_2.Funcs (X1 ∪ X2) X)
      (fun g => TARSKI.pair (RELAT_1.restrict g X1) (RELAT_1.restrict g X2))
  have hF1 : FUNCT_1.isOneToOne F := by
    intro g1 g2 hg1 hg2 heq
    rw [hvF g1 (hdF ▸ hg1), hvF g2 (hdF ▸ hg2)] at heq
    have ⟨h1, h2⟩ := XTUPLE_0.th1 heq
    obtain ⟨_, hfn1, rfl, hdg1, _⟩ := (FUNCT_2.def2 (X1 ∪ X2) X g1).mp (hdF ▸ hg1)
    obtain ⟨_, hfn2, rfl, hdg2, _⟩ := (FUNCT_2.def2 (X1 ∪ X2) X g2).mp (hdF ▸ hg2)
    apply FUNCT_1.th2 hfn1 hfn2 (hdg1.trans hdg2.symm)
    intro a ha
    rcases (XBOOLE_0.def3 X1 X2 a).mp (hdg1 ▸ ha) with ha1 | ha2
    · rw [← FUNCT_1.th49 hfn1.2 ha1, h1, FUNCT_1.th49 hfn2.2 ha1]
    · rw [← FUNCT_1.th49 hfn1.2 ha2, h2, FUNCT_1.th49 hfn2.2 ha2]
  have hrF : RELAT_1.rng F = ZFMISC_1.product (FUNCT_2.Funcs X1 X) (FUNCT_2.Funcs X2 X) := by
    apply eq_of_mem; intro p
    rw [FUNCT_1.def3 hF.2]
    constructor
    · rintro ⟨g, hgd, rfl⟩
      rw [hvF g (hdF ▸ hgd)]
      obtain ⟨_, hg, rfl, hdg, hrg⟩ := (FUNCT_2.def2 (X1 ∪ X2) X g).mp (hdF ▸ hgd)
      have hr1 : RELAT_1.restrict g X1 ∈ FUNCT_2.Funcs X1 X :=
        (FUNCT_2.def2 X1 X _).mpr ⟨_, FUNCT_1.restrict_isFunction hg, rfl,
          RELAT_1.th62 (hdg.symm ▸ XBOOLE_1.th7),
          XBOOLE_1.th1 (by rw [RELAT_1.th115]; exact RELAT_1.th111) hrg⟩
      have hr2 : RELAT_1.restrict g X2 ∈ FUNCT_2.Funcs X2 X :=
        (FUNCT_2.def2 X2 X _).mpr ⟨_, FUNCT_1.restrict_isFunction hg, rfl,
          RELAT_1.th62 (hdg.symm ▸ (XBOOLE_0.union_comm _ _ ▸ XBOOLE_1.th7)),
          XBOOLE_1.th1 (by rw [RELAT_1.th115]; exact RELAT_1.th111) hrg⟩
      exact ZFMISC_1.th87.mpr ⟨hr1, hr2⟩
    · intro hp
      obtain ⟨g1, g2, hg1m, hg2m, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
      obtain ⟨_, hg1, rfl, hdg1, hrg1⟩ := (FUNCT_2.def2 X1 X g1).mp hg1m
      obtain ⟨_, hg2, rfl, hdg2, hrg2⟩ := (FUNCT_2.def2 X2 X g2).mp hg2m
      have hdisj : XBOOLE_0.misses (RELAT_1.dom g1) (RELAT_1.dom g2) := by
        rw [hdg1, hdg2]; exact hmiss
      have hu_fn : FUNCT_1.isFunction (g1 ∪ g2) := GRFUNC_1.th13 hg1 hg2 hdisj
      have hdu : RELAT_1.dom (g1 ∪ g2) = X1 ∪ X2 := by
        apply eq_of_mem; intro a
        rw [RELAT_1.dom_iff, XBOOLE_0.def3, ← hdg1, ← hdg2, RELAT_1.dom_iff, RELAT_1.dom_iff]
        exact ⟨fun ⟨b, hab⟩ => Or.elim ((XBOOLE_0.def3 g1 g2 _).mp hab) (fun h => Or.inl ⟨b, h⟩) (fun h => Or.inr ⟨b, h⟩),
          fun h => Or.elim h (fun ⟨b, h1⟩ => ⟨b, (XBOOLE_0.def3 g1 g2 _).mpr (Or.inl h1)⟩)
            (fun ⟨b, h2⟩ => ⟨b, (XBOOLE_0.def3 g1 g2 _).mpr (Or.inr h2)⟩)⟩
      have hru : RELAT_1.rng (g1 ∪ g2) ⊆ X := by
        intro b hb
        obtain ⟨a, hab⟩ := (RELAT_1.rng_iff _ b).mp hb
        rcases (XBOOLE_0.def3 g1 g2 _).mp hab with h1 | h2
        · exact hrg1 b ((RELAT_1.rng_iff g1 b).mpr ⟨a, h1⟩)
        · exact hrg2 b ((RELAT_1.rng_iff g2 b).mpr ⟨a, h2⟩)
      have hum : g1 ∪ g2 ∈ FUNCT_2.Funcs (X1 ∪ X2) X :=
        (FUNCT_2.def2 (X1 ∪ X2) X _).mpr ⟨_, hu_fn, rfl, hdu, hru⟩
      refine ⟨g1 ∪ g2, hdF.symm ▸ hum, ?_⟩
      rw [hvF _ hum]
      have hr1 : RELAT_1.restrict (g1 ∪ g2) X1 = g1 := by
        have hdom1 : RELAT_1.dom (RELAT_1.restrict (g1 ∪ g2) X1) = RELAT_1.dom g1 :=
          (RELAT_1.th62 (hdu.symm ▸ XBOOLE_1.th7)).trans hdg1.symm
        apply FUNCT_1.th2 (FUNCT_1.restrict_isFunction hu_fn) hg1 hdom1
        intro a ha
        have ha1 : a ∈ RELAT_1.dom g1 := hdom1 ▸ ha
        rw [FUNCT_1.th49 hu_fn.2 (hdg1 ▸ ha1)]
        exact (((GRFUNC_1.th2 hg1 hu_fn).mp XBOOLE_1.th7).2 a ha1).symm
      have hr2 : RELAT_1.restrict (g1 ∪ g2) X2 = g2 := by
        have hdom2 : RELAT_1.dom (RELAT_1.restrict (g1 ∪ g2) X2) = RELAT_1.dom g2 :=
          (RELAT_1.th62 (hdu.symm ▸ (XBOOLE_0.union_comm _ _ ▸ XBOOLE_1.th7))).trans hdg2.symm
        apply FUNCT_1.th2 (FUNCT_1.restrict_isFunction hu_fn) hg2 hdom2
        intro a ha
        have ha2 : a ∈ RELAT_1.dom g2 := hdom2 ▸ ha
        rw [FUNCT_1.th49 hu_fn.2 (hdg2 ▸ ha2)]
        exact (((GRFUNC_1.th2 hg2 hu_fn).mp (XBOOLE_0.union_comm _ _ ▸ XBOOLE_1.th7)).2 a ha2).symm
      rw [hr1, hr2]
  have heq : TARSKI.are_equipotent (FUNCT_2.Funcs (X1 ∪ X2) X)
      (ZFMISC_1.product (FUNCT_2.Funcs X1 X) (FUNCT_2.Funcs X2 X)) :=
    (WELLORD2.are_equipotent_fun _ _).mpr ⟨F, hF, hF1, hdF, hrF⟩
  exact ⟨heq, (CARD_1.th5 _ _).mp heq⟩

/-- `FUNCT_5:63` (unlabeled): `Funcs([:X, Y:], Z) ≈ Funcs(X, Funcs(Y, Z))`. -/
theorem th63 (X Y Z : TarskiSet.{u}) :
    TARSKI.are_equipotent (FUNCT_2.Funcs (ZFMISC_1.product X Y) Z)
      (FUNCT_2.Funcs X (FUNCT_2.Funcs Y Z)) ∧
      CARD_1.card (FUNCT_2.Funcs (ZFMISC_1.product X Y) Z) =
        CARD_1.card (FUNCT_2.Funcs X (FUNCT_2.Funcs Y Z)) := by
  by_cases hY : Y = (∅ : TarskiSet.{u})
  · subst hY
    rw [ZFMISC_1.th90.mpr (Or.inr rfl), th57 Z, th59 X ∅]
    have heq : TARSKI.are_equipotent (TARSKI.singleton (∅ : TarskiSet.{u}))
        (TARSKI.singleton (FUNCOP_1.mapsTo X ∅)) :=
      (CARD_1.th28 _ _).mpr ⟨∅, rfl⟩
    exact ⟨heq, (CARD_1.th5 _ _).mp heq⟩
  · by_cases hX : X = (∅ : TarskiSet.{u})
    · subst hX
      rw [ZFMISC_1.th90.mpr (Or.inl rfl), th57 Z, th57]
      exact ⟨WELLORD2.are_equipotent_refl _, rfl⟩
    · have hXYne : ZFMISC_1.product X Y ≠ (∅ : TarskiSet.{u}) := by
        intro h0; rcases ZFMISC_1.th90.mp h0 with h | h
        · exact hX h
        · exact hY h
      obtain ⟨F, hF, hdF, hvF⟩ := sch_LambdaFS (FUNCT_2.Funcs (ZFMISC_1.product X Y) Z) curry
      have hF1 : FUNCT_1.isOneToOne F := by
        intro g1 g2 hg1 hg2 heq
        rw [hvF g1 (hdF ▸ hg1), hvF g2 (hdF ▸ hg2)] at heq
        obtain ⟨_, hfn1, rfl, hdg1, _⟩ := (FUNCT_2.def2 _ Z g1).mp (hdF ▸ hg1)
        obtain ⟨_, hfn2, rfl, hdg2, _⟩ := (FUNCT_2.def2 _ Z g2).mp (hdF ▸ hg2)
        exact th44 hfn1 hfn2 hdg1 hdg2 heq
      have hrF : RELAT_1.rng F = FUNCT_2.Funcs X (FUNCT_2.Funcs Y Z) := by
        apply eq_of_mem; intro h
        rw [FUNCT_1.def3 hF.2, FUNCT_2.def2]
        constructor
        · rintro ⟨g, hgd, rfl⟩
          rw [hvF g (hdF ▸ hgd)]
          obtain ⟨_, hg, rfl, hdg, hrg⟩ := (FUNCT_2.def2 _ Z g).mp (hdF ▸ hgd)
          refine ⟨_, curry_isFunction g, rfl, (th24 hXYne hdg).1, ?_⟩
          exact XBOOLE_1.th1 (th35 hg hdg).1 (th56 hrg)
        · rintro ⟨_, hh, rfl, hdh, hrh⟩
          have hum : uncurry h ∈ FUNCT_2.Funcs (ZFMISC_1.product X Y) Z :=
            (FUNCT_2.def2 _ Z _).mpr ⟨_, uncurry_isFunction h, rfl,
              (th26 hh hrh).1.trans (hdh ▸ rfl), (th41 hh hrh).1⟩
          refine ⟨uncurry h, hdF.symm ▸ hum, ?_⟩
          rw [hvF _ hum, (th48 hh hrh hY).1]
      have heq : TARSKI.are_equipotent (FUNCT_2.Funcs (ZFMISC_1.product X Y) Z)
          (FUNCT_2.Funcs X (FUNCT_2.Funcs Y Z)) :=
        (WELLORD2.are_equipotent_fun _ _).mpr ⟨F, hF, hF1, hdF, hrF⟩
      exact ⟨heq, (CARD_1.th5 _ _).mp heq⟩

/-- `FUNCT_5:64` (unlabeled): `Funcs(Z, [:X, Y:]) ≈ [:Funcs(Z, X), Funcs(Z, Y):]`. -/
theorem th64 (X Y Z : TarskiSet.{u}) :
    TARSKI.are_equipotent (FUNCT_2.Funcs Z (ZFMISC_1.product X Y))
      (ZFMISC_1.product (FUNCT_2.Funcs Z X) (FUNCT_2.Funcs Z Y)) ∧
      CARD_1.card (FUNCT_2.Funcs Z (ZFMISC_1.product X Y)) =
        CARD_1.card (ZFMISC_1.product (FUNCT_2.Funcs Z X) (FUNCT_2.Funcs Z Y)) := by
  let projF : TarskiSet.{u} → TarskiSet.{u} := fun g =>
    TARSKI.pair
      (Classical.choose (FUNCT_1.sch_Lambda Z (fun z => XTUPLE_0.fst (FUNCT_1.apply g z))))
      (Classical.choose (FUNCT_1.sch_Lambda Z (fun z => XTUPLE_0.snd (FUNCT_1.apply g z))))
  obtain ⟨F, hF, hdF, hvF⟩ := sch_LambdaFS (FUNCT_2.Funcs Z (ZFMISC_1.product X Y)) projF
  have hF1 : FUNCT_1.isOneToOne F := by
    intro g1 g2 hg1 hg2 heq
    rw [hvF g1 (hdF ▸ hg1), hvF g2 (hdF ▸ hg2)] at heq
    have ⟨hf1, hf2⟩ := XTUPLE_0.th1 heq
    obtain ⟨_, hfn1, rfl, hdg1, hrg1⟩ := (FUNCT_2.def2 Z _ g1).mp (hdF ▸ hg1)
    obtain ⟨_, hfn2, rfl, hdg2, hrg2⟩ := (FUNCT_2.def2 Z _ g2).mp (hdF ▸ hg2)
    apply FUNCT_1.th2 hfn1 hfn2 (hdg1.trans hdg2.symm)
    intro z hz
    have hzZ : z ∈ Z := hdg1 ▸ hz
    have sp1a := Classical.choose_spec (FUNCT_1.sch_Lambda Z (fun z => XTUPLE_0.fst (FUNCT_1.apply g1 z)))
    have sp1b := Classical.choose_spec (FUNCT_1.sch_Lambda Z (fun z => XTUPLE_0.snd (FUNCT_1.apply g1 z)))
    have sp2a := Classical.choose_spec (FUNCT_1.sch_Lambda Z (fun z => XTUPLE_0.fst (FUNCT_1.apply g2 z)))
    have sp2b := Classical.choose_spec (FUNCT_1.sch_Lambda Z (fun z => XTUPLE_0.snd (FUNCT_1.apply g2 z)))
    have hfst : XTUPLE_0.fst (FUNCT_1.apply g1 z) = XTUPLE_0.fst (FUNCT_1.apply g2 z) := by
      rw [← sp1a.2.2 z hzZ, hf1, sp2a.2.2 z hzZ]
    have hsnd : XTUPLE_0.snd (FUNCT_1.apply g1 z) = XTUPLE_0.snd (FUNCT_1.apply g2 z) := by
      rw [← sp1b.2.2 z hzZ, hf2, sp2b.2.2 z hzZ]
    have hp1 := MCART_1.th21 (RELAT_1.product_isRelation X Y) (hrg1 _ (FUNCT_1.th3 hfn1.2 hz))
    have hp2 := MCART_1.th21 (RELAT_1.product_isRelation X Y) (hrg2 _ (FUNCT_1.th3 hfn2.2 (hdg2.symm ▸ hzZ)))
    rw [hp1, hp2, hfst, hsnd]
  have hrF : RELAT_1.rng F = ZFMISC_1.product (FUNCT_2.Funcs Z X) (FUNCT_2.Funcs Z Y) := by
    apply eq_of_mem; intro p
    rw [FUNCT_1.def3 hF.2]
    constructor
    · rintro ⟨g, hgd, rfl⟩
      rw [hvF g (hdF ▸ hgd)]
      obtain ⟨_, hg, rfl, hdg, hrg⟩ := (FUNCT_2.def2 Z _ g).mp (hdF ▸ hgd)
      have spa := Classical.choose_spec (FUNCT_1.sch_Lambda Z (fun z => XTUPLE_0.fst (FUNCT_1.apply g z)))
      have spb := Classical.choose_spec (FUNCT_1.sch_Lambda Z (fun z => XTUPLE_0.snd (FUNCT_1.apply g z)))
      refine ZFMISC_1.th87.mpr ⟨(FUNCT_2.def2 Z X _).mpr ⟨_, spa.1, rfl, spa.2.1, ?_⟩,
        (FUNCT_2.def2 Z Y _).mpr ⟨_, spb.1, rfl, spb.2.1, ?_⟩⟩
      · intro w hw
        obtain ⟨z, hzd, rfl⟩ := (FUNCT_1.def3 spa.1.2).mp hw
        have hzZ : z ∈ Z := spa.2.1 ▸ hzd
        rw [spa.2.2 z hzZ]
        have hp := hrg _ (FUNCT_1.th3 hg.2 (hdg.symm ▸ hzZ))
        exact (ZFMISC_1.th87.mp (MCART_1.th21 (RELAT_1.product_isRelation X Y) hp ▸ hp)).1
      · intro w hw
        obtain ⟨z, hzd, rfl⟩ := (FUNCT_1.def3 spb.1.2).mp hw
        have hzZ : z ∈ Z := spb.2.1 ▸ hzd
        rw [spb.2.2 z hzZ]
        have hp := hrg _ (FUNCT_1.th3 hg.2 (hdg.symm ▸ hzZ))
        exact (ZFMISC_1.th87.mp (MCART_1.th21 (RELAT_1.product_isRelation X Y) hp ▸ hp)).2
    · intro hp
      obtain ⟨g1, g2, hg1m, hg2m, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
      obtain ⟨_, hg1, rfl, hdg1, hrg1⟩ := (FUNCT_2.def2 Z X g1).mp hg1m
      obtain ⟨_, hg2, rfl, hdg2, hrg2⟩ := (FUNCT_2.def2 Z Y g2).mp hg2m
      obtain ⟨g, hg, hdg, hvg⟩ :=
        FUNCT_1.sch_Lambda Z (fun z => TARSKI.pair (FUNCT_1.apply g1 z) (FUNCT_1.apply g2 z))
      have hgm : g ∈ FUNCT_2.Funcs Z (ZFMISC_1.product X Y) := by
        refine (FUNCT_2.def2 Z _ g).mpr ⟨g, hg, rfl, hdg, ?_⟩
        intro w hw
        obtain ⟨z, hzd, rfl⟩ := (FUNCT_1.def3 hg.2).mp hw
        have hzZ : z ∈ Z := hdg ▸ hzd
        rw [hvg z hzZ]
        exact ZFMISC_1.th87.mpr ⟨hrg1 _ (FUNCT_1.th3 hg1.2 (hdg1.symm ▸ hzZ)),
          hrg2 _ (FUNCT_1.th3 hg2.2 (hdg2.symm ▸ hzZ))⟩
      refine ⟨g, hdF.symm ▸ hgm, ?_⟩
      rw [hvF g hgm]
      have spa := Classical.choose_spec (FUNCT_1.sch_Lambda Z (fun z => XTUPLE_0.fst (FUNCT_1.apply g z)))
      have spb := Classical.choose_spec (FUNCT_1.sch_Lambda Z (fun z => XTUPLE_0.snd (FUNCT_1.apply g z)))
      have ha : Classical.choose (FUNCT_1.sch_Lambda Z (fun z => XTUPLE_0.fst (FUNCT_1.apply g z))) = g1 := by
        apply FUNCT_1.th2 spa.1 hg1 (spa.2.1.trans hdg1.symm)
        intro z hz
        have hzZ : z ∈ Z := spa.2.1 ▸ hz
        rw [spa.2.2 z hzZ, hvg z hzZ, XTUPLE_0.fst_pair]
      have hb : Classical.choose (FUNCT_1.sch_Lambda Z (fun z => XTUPLE_0.snd (FUNCT_1.apply g z))) = g2 := by
        apply FUNCT_1.th2 spb.1 hg2 (spb.2.1.trans hdg2.symm)
        intro z hz
        have hzZ : z ∈ Z := spb.2.1 ▸ hz
        rw [spb.2.2 z hzZ, hvg z hzZ, XTUPLE_0.snd_pair]
      dsimp only [projF]
      rw [ha, hb]
  have heq : TARSKI.are_equipotent (FUNCT_2.Funcs Z (ZFMISC_1.product X Y))
      (ZFMISC_1.product (FUNCT_2.Funcs Z X) (FUNCT_2.Funcs Z Y)) :=
    (WELLORD2.are_equipotent_fun _ _).mpr ⟨F, hF, hF1, hdF, hrF⟩
  exact ⟨heq, (CARD_1.th5 _ _).mp heq⟩

/-- `FUNCT_5:65` (unlabeled): `x ≠ y → Funcs(X, {x, y}) ≈ bool X`. -/
theorem th65 {X x y : TarskiSet.{u}} (hxy : x ≠ y) :
    TARSKI.are_equipotent (FUNCT_2.Funcs X (TARSKI.upair x y)) (ZFMISC_1.bool X) ∧
      CARD_1.card (FUNCT_2.Funcs X (TARSKI.upair x y)) = CARD_1.card (ZFMISC_1.bool X) := by
  obtain ⟨F, hF, hdF, hvF⟩ :=
    sch_LambdaFS (FUNCT_2.Funcs X (TARSKI.upair x y))
      (fun g => RELAT_1.invimage g (TARSKI.singleton x))
  have hF1 : FUNCT_1.isOneToOne F := by
    intro g1 g2 hg1 hg2 heq
    rw [hvF g1 (hdF ▸ hg1), hvF g2 (hdF ▸ hg2)] at heq
    obtain ⟨_, hfn1, rfl, hdg1, hrg1⟩ := (FUNCT_2.def2 X _ g1).mp (hdF ▸ hg1)
    obtain ⟨_, hfn2, rfl, hdg2, hrg2⟩ := (FUNCT_2.def2 X _ g2).mp (hdF ▸ hg2)
    apply FUNCT_1.th2 hfn1 hfn2 (hdg1.trans hdg2.symm)
    intro a ha
    have ha2 : a ∈ RELAT_1.dom g2 := hdg2.symm ▸ (hdg1 ▸ ha)
    have h1 := (upair_iff x y _).mp (hrg1 _ (FUNCT_1.th3 hfn1.2 ha))
    have h2 := (upair_iff x y _).mp (hrg2 _ (FUNCT_1.th3 hfn2.2 ha2))
    rcases h1 with h1x | h1y <;> rcases h2 with h2x | h2y
    · exact h1x.trans h2x.symm
    · have ha_pre : a ∈ RELAT_1.invimage g1 (TARSKI.singleton x) :=
        (FUNCT_1.def7 hfn1.2).mpr ⟨ha, (singleton_iff x _).mpr h1x⟩
      rw [heq] at ha_pre
      have h2x := (singleton_iff x _).mp ((FUNCT_1.def7 hfn2.2).mp ha_pre).2
      exact (hxy (h2x.symm.trans h2y)).elim
    · have ha_pre : a ∈ RELAT_1.invimage g2 (TARSKI.singleton x) :=
        (FUNCT_1.def7 hfn2.2).mpr ⟨ha2, (singleton_iff x _).mpr h2x⟩
      rw [← heq] at ha_pre
      have h1x := (singleton_iff x _).mp ((FUNCT_1.def7 hfn1.2).mp ha_pre).2
      exact (hxy (h1x.symm.trans h1y)).elim
    · exact h1y.trans h2y.symm
  have hrF : RELAT_1.rng F = ZFMISC_1.bool X := by
    apply eq_of_mem; intro A
    rw [FUNCT_1.def3 hF.2, ZFMISC_1.def1]
    constructor
    · rintro ⟨g, hgd, rfl⟩
      rw [hvF g (hdF ▸ hgd)]
      obtain ⟨_, hg, rfl, hdg, _⟩ := (FUNCT_2.def2 X _ g).mp (hdF ▸ hgd)
      intro a ha
      exact hdg ▸ ((FUNCT_1.def7 hg.2).mp ha).1
    · intro hAX
      let chi : TarskiSet.{u} → TarskiSet.{u} := fun a =>
        have := Classical.propDecidable (a ∈ A)
        if a ∈ A then x else y
      obtain ⟨g, hg, hdg, hvg⟩ := FUNCT_1.sch_Lambda X chi
      have hgm : g ∈ FUNCT_2.Funcs X (TARSKI.upair x y) := by
        refine (FUNCT_2.def2 X _ g).mpr ⟨g, hg, rfl, hdg, ?_⟩
        intro w hw
        obtain ⟨a, had, rfl⟩ := (FUNCT_1.def3 hg.2).mp hw
        rw [hvg a (hdg ▸ had)]
        by_cases haA : a ∈ A
        · have := Classical.propDecidable (a ∈ A)
          simp only [chi, ite_eq_left haA]
          exact (upair_iff x y x).mpr (Or.inl rfl)
        · have := Classical.propDecidable (a ∈ A)
          simp only [chi, ite_eq_right haA]
          exact (upair_iff x y y).mpr (Or.inr rfl)
      refine ⟨g, hdF.symm ▸ hgm, ?_⟩
      rw [hvF g hgm]
      apply eq_of_mem; intro a
      rw [FUNCT_1.def7 hg.2, singleton_iff]
      constructor
      · intro haA
        refine ⟨hdg.symm ▸ hAX a haA, ?_⟩
        rw [hvg a (hAX a haA)]
        have := Classical.propDecidable (a ∈ A)
        simp only [chi, ite_eq_left haA]
      · rintro ⟨had, hga⟩
        rw [hvg a (hdg ▸ had)] at hga
        by_cases haA : a ∈ A
        · exact haA
        · have := Classical.propDecidable (a ∈ A)
          simp only [chi, ite_eq_right haA] at hga
          exact (hxy hga.symm).elim
  have heq : TARSKI.are_equipotent (FUNCT_2.Funcs X (TARSKI.upair x y)) (ZFMISC_1.bool X) :=
    (WELLORD2.are_equipotent_fun _ _).mpr ⟨F, hF, hF1, hdF, hrF⟩
  exact ⟨heq, (CARD_1.th5 _ _).mp heq⟩

/-- `FUNCT_5:66` (unlabeled): `x ≠ y → Funcs({x, y}, X) ≈ [:X, X:]`. -/
theorem th66 {X x y : TarskiSet.{u}} (hxy : x ≠ y) :
    TARSKI.are_equipotent (FUNCT_2.Funcs (TARSKI.upair x y) X) (ZFMISC_1.product X X) ∧
      CARD_1.card (FUNCT_2.Funcs (TARSKI.upair x y) X) = CARD_1.card (ZFMISC_1.product X X) := by
  obtain ⟨F, hF, hdF, hvF⟩ :=
    sch_LambdaFS (FUNCT_2.Funcs (TARSKI.upair x y) X)
      (fun g => TARSKI.pair (FUNCT_1.apply g x) (FUNCT_1.apply g y))
  have hF1 : FUNCT_1.isOneToOne F := by
    intro g1 g2 hg1 hg2 heq
    rw [hvF g1 (hdF ▸ hg1), hvF g2 (hdF ▸ hg2)] at heq
    have ⟨hx, hy⟩ := XTUPLE_0.th1 heq
    obtain ⟨_, hfn1, rfl, hdg1, _⟩ := (FUNCT_2.def2 _ X g1).mp (hdF ▸ hg1)
    obtain ⟨_, hfn2, rfl, hdg2, _⟩ := (FUNCT_2.def2 _ X g2).mp (hdF ▸ hg2)
    apply FUNCT_1.th2 hfn1 hfn2 (hdg1.trans hdg2.symm)
    intro a ha
    rcases (upair_iff x y a).mp (hdg1 ▸ ha) with rfl | rfl
    · exact hx
    · exact hy
  have hrF : RELAT_1.rng F = ZFMISC_1.product X X := by
    apply eq_of_mem; intro p
    rw [FUNCT_1.def3 hF.2]
    constructor
    · rintro ⟨g, hgd, rfl⟩
      rw [hvF g (hdF ▸ hgd)]
      obtain ⟨_, hg, rfl, hdg, hrg⟩ := (FUNCT_2.def2 _ X g).mp (hdF ▸ hgd)
      exact ZFMISC_1.th87.mpr
        ⟨hrg _ (FUNCT_1.th3 hg.2 (hdg.symm ▸ (upair_iff x y x).mpr (Or.inl rfl))),
         hrg _ (FUNCT_1.th3 hg.2 (hdg.symm ▸ (upair_iff x y y).mpr (Or.inr rfl)))⟩
    · intro hp
      obtain ⟨a, b, haX, hbX, rfl⟩ := (ZFMISC_1.def2 X X p).mp hp
      let G : TarskiSet.{u} → TarskiSet.{u} := fun t =>
        have := Classical.propDecidable (t = x)
        if t = x then a else b
      obtain ⟨g, hg, hdg, hvg⟩ := FUNCT_1.sch_Lambda (TARSKI.upair x y) G
      have hgm : g ∈ FUNCT_2.Funcs (TARSKI.upair x y) X := by
        refine (FUNCT_2.def2 _ X g).mpr ⟨g, hg, rfl, hdg, ?_⟩
        intro w hw
        obtain ⟨t, htd, rfl⟩ := (FUNCT_1.def3 hg.2).mp hw
        rw [hvg t (hdg ▸ htd)]
        by_cases htx : t = x
        · have := Classical.propDecidable (t = x)
          simp only [G, ite_eq_left htx]; exact haX
        · have := Classical.propDecidable (t = x)
          simp only [G, ite_eq_right htx]; exact hbX
      refine ⟨g, hdF.symm ▸ hgm, ?_⟩
      rw [hvF g hgm]
      have hgx : FUNCT_1.apply g x = a := by
        rw [hvg x ((upair_iff x y x).mpr (Or.inl rfl))]
        have := Classical.propDecidable (x = x)
        simp only [G, ite_eq_left rfl]
      have hgy : FUNCT_1.apply g y = b := by
        rw [hvg y ((upair_iff x y y).mpr (Or.inr rfl))]
        have := Classical.propDecidable (y = x)
        simp only [G, ite_eq_right (Ne.symm hxy)]
      rw [hgx, hgy]
  have heq : TARSKI.are_equipotent (FUNCT_2.Funcs (TARSKI.upair x y) X) (ZFMISC_1.product X X) :=
    (WELLORD2.are_equipotent_fun _ _).mpr ⟨F, hF, hF1, hdF, hrF⟩
  exact ⟨heq, (CARD_1.th5 _ _).mp heq⟩

/-! ## Addenda: `op0`, `op1`, `op2` and typed currying (`Th67`–`Th72`) -/

/-- `FUNCT_5` synonym `op0 := 0`. -/
noncomputable def op0 : TarskiSet.{u} := CARD_1.num0

/-- Redefine: `op0 ∈ 1`. -/
theorem op0_mem_one : op0 ∈ CARD_1.num1 := by
  rw [CARD_1.th49]; exact (singleton_iff _ _).mpr rfl

/-- `FUNCT_5:def 5` — `op1 := 0 .--> 0`. -/
noncomputable def op1 : TarskiSet.{u} :=
  FUNCOP_1.mapsTo (TARSKI.singleton CARD_1.num0) CARD_1.num0

theorem def5 : op1 = FUNCOP_1.mapsTo (TARSKI.singleton CARD_1.num0) CARD_1.num0 := rfl

/-- `FUNCT_5:def 6` — `op2 := (0, 0) :-> 0`. -/
noncomputable def op2 : TarskiSet.{u} :=
  FUNCOP_1.mapsTo2 CARD_1.num0 CARD_1.num0 CARD_1.num0

theorem def6 : op2 = FUNCOP_1.mapsTo2 CARD_1.num0 CARD_1.num0 CARD_1.num0 := rfl

/-- Redefine: `op1` is a `UnOp of 1`. -/
theorem op1_isUnOp : BINOP_1.isUnOp op1 CARD_1.num1 := by
  unfold BINOP_1.isUnOp op1
  rw [CARD_1.th49]
  exact FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction _ _)
    (FUNCOP_1.mapsTo_dom _ _) (FUNCOP_1.th13 _ _).2

/-- Redefine: `op2` is a `BinOp of 1`. -/
theorem op2_isBinOp : BINOP_1.isBinOp op2 CARD_1.num1 := by
  unfold BINOP_1.isBinOp op2 FUNCOP_1.mapsTo2
  rw [CARD_1.th49]
  have hprod : ZFMISC_1.product (TARSKI.singleton CARD_1.num0) (TARSKI.singleton CARD_1.num0) =
      TARSKI.singleton (TARSKI.pair CARD_1.num0 CARD_1.num0) := ZFMISC_1.th29
  rw [hprod]
  exact FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction _ _)
    (FUNCOP_1.mapsTo_dom _ _) (FUNCOP_1.th13 _ _).2

/-- `FUNCT_5:67` (`Th1` in addendum): `curry f` is a `Function of C, Funcs(D, E)`. -/
theorem th67 {C D E f : TarskiSet.{u}}
    (hC : C ≠ (∅ : TarskiSet.{u})) (hD : D ≠ (∅ : TarskiSet.{u}))
    (hE : E ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f (ZFMISC_1.product C D) E) :
    FUNCT_2.isFunctionOf (curry f) C (FUNCT_2.Funcs D E) := by
  have hdom : RELAT_1.dom f = ZFMISC_1.product C D :=
    ((FUNCT_2.def1 f _ E).mp hf.2).1 hE
  have hCDne : ZFMISC_1.product C D ≠ (∅ : TarskiSet.{u}) := by
    intro h0; rcases ZFMISC_1.th90.mp h0 with h | h
    · exact hC h
    · exact hD h
  have hdom_c : RELAT_1.dom (curry f) = C := (th24 hCDne hdom).1
  have hrng_c : RELAT_1.rng (curry f) ⊆ FUNCT_2.Funcs D E :=
    XBOOLE_1.th1 (th35 hf.1.1 hdom).1 (th56 (RELSET_1.relationOf_valued hf.1.2))
  exact FUNCT_2.functionOf_of (curry_isFunction f) hdom_c hrng_c

/-- `FUNCT_5:68` (`Th2` in addendum): `curry' f` is a `Function of D, Funcs(C, E)`. -/
theorem th68 {C D E f : TarskiSet.{u}}
    (hC : C ≠ (∅ : TarskiSet.{u})) (hD : D ≠ (∅ : TarskiSet.{u}))
    (hE : E ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f (ZFMISC_1.product C D) E) :
    FUNCT_2.isFunctionOf (curry' f) D (FUNCT_2.Funcs C E) := by
  have hdom : RELAT_1.dom f = ZFMISC_1.product C D :=
    ((FUNCT_2.def1 f _ E).mp hf.2).1 hE
  have hCDne : ZFMISC_1.product C D ≠ (∅ : TarskiSet.{u}) := by
    intro h0; rcases ZFMISC_1.th90.mp h0 with h | h
    · exact hC h
    · exact hD h
  have hdom_c : RELAT_1.dom (curry' f) = D := (th24 hCDne hdom).2
  have hrng_c : RELAT_1.rng (curry' f) ⊆ FUNCT_2.Funcs C E :=
    XBOOLE_1.th1 (th35 hf.1.1 hdom).2 (th56 (RELSET_1.relationOf_valued hf.1.2))
  exact FUNCT_2.functionOf_of (curry'_isFunction f) hdom_c hrng_c

/-- `FUNCT_5:69` (unlabeled): `f.(c, d) = ((curry f).c).d`. -/
theorem th69 {C D E f c d : TarskiSet.{u}}
    (hE : E ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f (ZFMISC_1.product C D) E)
    (hc : c ∈ C) (hd : d ∈ D) :
    FUNCT_1.apply f (TARSKI.pair c d) =
      FUNCT_1.apply (FUNCT_1.apply (curry f) c) d := by
  have hdom : RELAT_1.dom f = ZFMISC_1.product C D :=
    ((FUNCT_2.def1 f _ E).mp hf.2).1 hE
  have hcd : TARSKI.pair c d ∈ RELAT_1.dom f :=
    hdom.symm ▸ ZFMISC_1.th87.mpr ⟨hc, hd⟩
  exact (th20 hcd rfl).2.symm

/-- `FUNCT_5:70` (unlabeled): `f.(c, d) = ((curry' f).d).c`. -/
theorem th70 {C D E f c d : TarskiSet.{u}}
    (hE : E ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f (ZFMISC_1.product C D) E)
    (hc : c ∈ C) (hd : d ∈ D) :
    FUNCT_1.apply f (TARSKI.pair c d) =
      FUNCT_1.apply (FUNCT_1.apply (curry' f) d) c := by
  have hdom : RELAT_1.dom f = ZFMISC_1.product C D :=
    ((FUNCT_2.def1 f _ E).mp hf.2).1 hE
  have hcd : TARSKI.pair c d ∈ RELAT_1.dom f :=
    hdom.symm ▸ ZFMISC_1.th87.mpr ⟨hc, hd⟩
  exact (th22 hcd rfl).2.symm

/-- Redefine: `uncurry f` is a `Function of [:A, B:], C`. -/
theorem uncurry_isFunctionOf {A B C f : TarskiSet.{u}}
    (hC : C ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f A (FUNCT_2.Funcs B C)) :
    FUNCT_2.isFunctionOf (uncurry f) (ZFMISC_1.product A B) C := by
  have hFne : FUNCT_2.Funcs B C ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨c0, hc0⟩ := XBOOLE_0.th7 hC
    have hmem : FUNCOP_1.mapsTo B c0 ∈ FUNCT_2.Funcs B C :=
      (FUNCT_2.def2 B C _).mpr ⟨_, FUNCOP_1.mapsTo_isFunction B c0, rfl,
        FUNCOP_1.mapsTo_dom B c0, XBOOLE_1.th1 (FUNCOP_1.th13 B c0).2 (ZFMISC_1.th31.mpr hc0)⟩
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ hmem)
  have hdom : RELAT_1.dom f = A := ((FUNCT_2.def1 f A _).mp hf.2).1 hFne
  have hrng : RELAT_1.rng f ⊆ FUNCT_2.Funcs B C := RELSET_1.relationOf_valued hf.1.2
  exact FUNCT_2.functionOf_of (uncurry_isFunction f)
    ((th26 hf.1.1 hrng).1.trans (hdom ▸ rfl)) (th41 hf.1.1 hrng).1

/-- `FUNCT_5:71` (unlabeled): `curry (uncurry f) = f` for typed `f : A → Funcs(B, C)`. -/
theorem th71 {A B C f : TarskiSet.{u}}
    (_hA : A ≠ (∅ : TarskiSet.{u})) (hB : B ≠ (∅ : TarskiSet.{u}))
    (_hC : C ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f A (FUNCT_2.Funcs B C)) :
    curry (uncurry f) = f :=
  (th48 hf.1.1 (RELSET_1.relationOf_valued hf.1.2) hB).1

/-- `FUNCT_5:72` (unlabeled): `(uncurry f).(a, b) = (f.a).b`. -/
theorem th72 {A B C f a b : TarskiSet.{u}}
    (_hA : A ≠ (∅ : TarskiSet.{u})) (_hB : B ≠ (∅ : TarskiSet.{u}))
    (hC : C ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f A (FUNCT_2.Funcs B C))
    (ha : a ∈ A) (hb : b ∈ B) :
    FUNCT_1.apply (uncurry f) (TARSKI.pair a b) =
      FUNCT_1.apply (FUNCT_1.apply f a) b := by
  have hFne : FUNCT_2.Funcs B C ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨c0, hc0⟩ := XBOOLE_0.th7 hC
    have hmem : FUNCOP_1.mapsTo B c0 ∈ FUNCT_2.Funcs B C :=
      (FUNCT_2.def2 B C _).mpr ⟨_, FUNCOP_1.mapsTo_isFunction B c0, rfl,
        FUNCOP_1.mapsTo_dom B c0, XBOOLE_1.th1 (FUNCOP_1.th13 B c0).2 (ZFMISC_1.th31.mpr hc0)⟩
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ hmem)
  have hdom : RELAT_1.dom f = A := ((FUNCT_2.def1 f A _).mp hf.2).1 hFne
  have had : a ∈ RELAT_1.dom f := hdom.symm ▸ ha
  have hfa : FUNCT_1.apply f a ∈ FUNCT_2.Funcs B C :=
    RELSET_1.relationOf_valued hf.1.2 _ (FUNCT_1.th3 hf.1.1.2 had)
  obtain ⟨_, hg, heq, hdg, _⟩ := (FUNCT_2.def2 B C (FUNCT_1.apply f a)).mp hfa
  subst heq
  exact (th38 hg had rfl (hdg.symm ▸ hb)).2.1

end FUNCT_5
