module
public import MizarCCL.WAYBEL26
public import MizarCCL.FUNCT_5
public import MizarCCL.FUNCT_6

@[expose] public section

/-!
# WAYBEL27 — Function Spaces in the Category of Directed Suprema Preserving Maps

Full Lean 4 translation of Mizar MML article WAYBEL27
("Function Spaces in the Category of Directed Suprema Preserving Maps",
by Grzegorz Bancerek and Adam Naumowicz, November 26, 1999).
-/

namespace WAYBEL27

universe u

open WAYBEL26 (lam lam_spec lam_apply lam_isFunctionOf)

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun hx => XBOOLE_0.emptySet_empty ⟨x, hx⟩

private theorem mem_ne {A x : TarskiSet.{u}} (h : x ∈ A) : A ≠ (∅ : TarskiSet.{u}) :=
  fun he => not_mem_empty x (he ▸ h)

private theorem funcs_iff {A B f : TarskiSet.{u}} :
    f ∈ FUNCT_2.Funcs A B ↔
      FUNCT_1.isFunction f ∧ RELAT_1.dom f = A ∧ RELAT_1.rng f ⊆ B := by
  rw [FUNCT_2.def2]
  constructor
  · rintro ⟨g, hg, rfl, hd, hr⟩
    exact ⟨hg, hd, hr⟩
  · rintro ⟨hg, hd, hr⟩
    exact ⟨f, hg, rfl, hd, hr⟩

private theorem apply_rng {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hx : x ∈ RELAT_1.dom f) : FUNCT_1.apply f x ∈ RELAT_1.rng f :=
  (FUNCT_1.def3 hf.2).mpr ⟨x, hx, rfl⟩

/-- WAYBEL27:def 1 — a function applying uncurry to each element of its domain. -/
def isUncurrying (F : TarskiSet.{u}) : Prop :=
  (∀ x, x ∈ RELAT_1.dom F → FUNCT_1.isFunction x ∧ FUNCOP_1.isFunctionYielding x) ∧
    ∀ f, FUNCT_1.isFunction f → f ∈ RELAT_1.dom F →
      FUNCT_1.apply F f = FUNCT_5.uncurry f

/-- WAYBEL27:def 2 — a function applying curry to each element of its domain. -/
def isCurrying (F : TarskiSet.{u}) : Prop :=
  (∀ x, x ∈ RELAT_1.dom F → FUNCT_1.isFunction x ∧ RELAT_1.isRelation (XTUPLE_0.proj1 x)) ∧
    ∀ f, FUNCT_1.isFunction f → f ∈ RELAT_1.dom F →
      FUNCT_1.apply F f = FUNCT_5.curry f

/-- WAYBEL27:def 3 — a function applying commute to each element of its domain. -/
def isCommuting (F : TarskiSet.{u}) : Prop :=
  (∀ x, x ∈ RELAT_1.dom F → FUNCT_1.isFunction x ∧ FUNCOP_1.isFunctionYielding x) ∧
    ∀ f, FUNCT_1.isFunction f → f ∈ RELAT_1.dom F →
      FUNCT_1.apply F f = FUNCT_6.commute f

theorem reg_empty_currying {F : TarskiSet.{u}} (hF : F = (∅ : TarskiSet.{u})) :
    isUncurrying F ∧ isCurrying F ∧ isCommuting F := by
  have hd : ∀ x, x ∉ RELAT_1.dom F := by
    intro x hx
    obtain ⟨y, hy⟩ := (RELAT_1.dom_iff F x).mp hx
    rw [hF] at hy
    exact not_mem_empty _ hy
  exact ⟨⟨fun x hx => False.elim (hd x hx), fun f _ hf => False.elim (hd f hf)⟩,
    ⟨fun x hx => False.elim (hd x hx), fun f _ hf => False.elim (hd f hf)⟩,
    ⟨fun x hx => False.elim (hd x hx), fun f _ hf => False.elim (hd f hf)⟩⟩

theorem reg_exists_currying :
    ∃ F : TarskiSet.{u}, FUNCT_1.isFunction F ∧ isUncurrying F ∧ isCurrying F ∧ isCommuting F :=
  ⟨∅, FUNCT_1.empty_isFunction, reg_empty_currying rfl⟩

theorem reg_restrict_uncurrying {F : TarskiSet.{u}} (hF : FUNCT_1.isFunction F)
    (hu : isUncurrying F) (X : TarskiSet.{u}) :
    isUncurrying (RELAT_1.restrict F X) := by
  refine ⟨fun x hx => hu.1 x (RELAT_1.th57.mp hx).2, ?_⟩
  intro f hf hx
  rw [FUNCT_1.th47 hF.2 hx]
  exact hu.2 f hf (RELAT_1.th57.mp hx).2

theorem reg_restrict_currying {F : TarskiSet.{u}} (hF : FUNCT_1.isFunction F)
    (hc : isCurrying F) (X : TarskiSet.{u}) :
    isCurrying (RELAT_1.restrict F X) := by
  refine ⟨fun x hx => hc.1 x (RELAT_1.th57.mp hx).2, ?_⟩
  intro f hf hx
  rw [FUNCT_1.th47 hF.2 hx]
  exact hc.2 f hf (RELAT_1.th57.mp hx).2

theorem th1 {X Y Z D : TarskiSet.{u}}
    (hD : D ⊆ FUNCT_2.Funcs X (FUNCT_2.Funcs Y Z)) :
    ∃ F, PBOOLE.isManySortedSet D F ∧ isUncurrying F ∧
      RELAT_1.rng F ⊆ FUNCT_2.Funcs (ZFMISC_1.product X Y) Z := by
  have hs := lam_spec D FUNCT_5.uncurry
  refine ⟨lam D FUNCT_5.uncurry, ⟨hs.1, hs.2.1⟩, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    have hx' := funcs_iff.mp (hD x (hs.2.1 ▸ hx))
    refine ⟨hx'.1, ?_⟩
    intro a ha
    exact (funcs_iff.mp (hx'.2.2 _ (apply_rng hx'.1 ha))).1
  · intro f _ hf
    exact hs.2.2 f (hs.2.1 ▸ hf)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hs.1.2).mp hy
    have hxD : x ∈ D := hs.2.1 ▸ hx
    rw [hs.2.2 x hxD]
    exact (FUNCT_6.th11 (hD x hxD)).1

theorem th2 {X Y Z D : TarskiSet.{u}}
    (hD : D ⊆ FUNCT_2.Funcs (ZFMISC_1.product X Y) Z) :
    ∃ F, PBOOLE.isManySortedSet D F ∧ isCurrying F ∧
      ((Y = (∅ : TarskiSet.{u}) → X = (∅ : TarskiSet.{u})) →
        RELAT_1.rng F ⊆ FUNCT_2.Funcs X (FUNCT_2.Funcs Y Z)) := by
  have hs := lam_spec D FUNCT_5.curry
  refine ⟨lam D FUNCT_5.curry, ⟨hs.1, hs.2.1⟩, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    have hx' := funcs_iff.mp (hD x (hs.2.1 ▸ hx))
    refine ⟨hx'.1, ?_⟩
    intro p hp
    obtain ⟨y, hy⟩ := (XTUPLE_0.def4 x p).mp hp
    have hpd : p ∈ RELAT_1.dom x := (RELAT_1.dom_iff x p).mpr ⟨y, hy⟩
    rw [hx'.2.1] at hpd
    obtain ⟨a, b, _, _, he⟩ := (ZFMISC_1.def2 _ _ p).mp hpd
    exact ⟨a, b, he⟩
  · intro f _ hf
    exact hs.2.2 f (hs.2.1 ▸ hf)
  · intro hcond y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hs.1.2).mp hy
    have hxD : x ∈ D := hs.2.1 ▸ hx
    rw [hs.2.2 x hxD]
    by_cases hne : ZFMISC_1.product X Y = (∅ : TarskiSet.{u})
    · have hX : X = (∅ : TarskiSet.{u}) := by
        apply Classical.byContradiction
        intro hX
        have hY : Y ≠ (∅ : TarskiSet.{u}) := fun h => hX (hcond h)
        obtain ⟨a, ha⟩ := XBOOLE_0.th7 hX
        obtain ⟨b, hb⟩ := XBOOLE_0.th7 hY
        have hp := ZFMISC_1.th87.mpr ⟨ha, hb⟩
        rw [hne] at hp
        exact not_mem_empty _ hp
      have hxd := (funcs_iff.mp (hD x hxD)).2.1
      have hcd : RELAT_1.dom (FUNCT_5.curry x) = X := by
        apply TARSKI.th1; intro a
        constructor
        · intro ha
          have := (FUNCT_5.th25 (f := x) (X := X) (Y := Y) (hxd ▸ fun _ h => h)).1 a ha
          exact this
        · intro ha
          rw [hX] at ha
          exact False.elim (not_mem_empty a ha)
      refine funcs_iff.mpr ⟨FUNCT_5.curry_isFunction x, hcd, ?_⟩
      intro z hz
      obtain ⟨a, ha, _⟩ := (FUNCT_1.def3 (FUNCT_5.curry_isFunction x).2).mp hz
      rw [hcd, hX] at ha
      exact False.elim (not_mem_empty a ha)
    · exact (FUNCT_6.th10 hne (hD x hxD)).1

theorem reg_exists_uncurrying_funcs (X Y Z : TarskiSet.{u}) :
    ∃ F, PBOOLE.isManySortedSet (FUNCT_2.Funcs X (FUNCT_2.Funcs Y Z)) F ∧ isUncurrying F := by
  obtain ⟨F, hF, hu, _⟩ := th1 (X := X) (Y := Y) (Z := Z)
    (D := FUNCT_2.Funcs X (FUNCT_2.Funcs Y Z)) (fun _ h => h)
  exact ⟨F, hF, hu⟩

theorem reg_exists_currying_funcs (X Y Z : TarskiSet.{u}) :
    ∃ F, PBOOLE.isManySortedSet (FUNCT_2.Funcs (ZFMISC_1.product X Y) Z) F ∧ isCurrying F := by
  obtain ⟨F, hF, hc, _⟩ := th2 (X := X) (Y := Y) (Z := Z)
    (D := FUNCT_2.Funcs (ZFMISC_1.product X Y) Z) (fun _ h => h)
  exact ⟨F, hF, hc⟩

private theorem comp_eq_id {f g : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hr : RELAT_1.rng f ⊆ RELAT_1.dom g)
    (h : ∀ x, x ∈ RELAT_1.dom f → FUNCT_1.apply g (FUNCT_1.apply f x) = x) :
    RELAT_1.comp f g = RELAT_1.id (RELAT_1.dom f) := by
  have hc := FUNCT_1.comp_isFunction hf hg
  have hd : RELAT_1.dom (RELAT_1.comp f g) = RELAT_1.dom f := by
    apply TARSKI.th1; intro x
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨z, hxz⟩
      obtain ⟨y, hxy, _⟩ := (RELAT_1.def8 f g x z).mp hxz
      exact (RELAT_1.dom_iff f x).mpr ⟨y, hxy⟩
    · intro hx
      have hfx := hr _ (apply_rng hf hx)
      exact ⟨FUNCT_1.apply g (FUNCT_1.apply f x), (RELAT_1.def8 f g x _).mpr
        ⟨FUNCT_1.apply f x, (FUNCT_1.th1 hf.2).mpr ⟨hx, rfl⟩,
          (FUNCT_1.th1 hg.2).mpr ⟨hfx, rfl⟩⟩⟩
  apply FUNCT_1.th2 hc (FUNCT_1.id_isFunction _) (hd.trans (RELAT_1.id_dom _).symm)
  intro x hx
  have hxf : x ∈ RELAT_1.dom f := hd ▸ hx
  rw [FUNCT_1.th13 hf.2 hg.2 hxf, FUNCT_1.id_apply hxf]
  exact h x hxf

theorem th3 {A B C f g : TarskiSet.{u}}
    (hA : A ≠ (∅ : TarskiSet.{u})) (hB : B ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hfc : isCommuting f) (hgc : isCommuting g)
    (hd : RELAT_1.dom f ⊆ FUNCT_2.Funcs A (FUNCT_2.Funcs B C))
    (hr : RELAT_1.rng f ⊆ RELAT_1.dom g) :
    RELAT_1.comp f g = RELAT_1.id (RELAT_1.dom f) := by
  apply comp_eq_id hf hg hr
  intro x hx
  have hfx := hr _ (apply_rng hf hx)
  rw [hgc.2 _ (hgc.1 _ hfx).1 hfx, hfc.2 x (hfc.1 x hx).1 hx]
  exact FUNCT_6.th57 hA hB (hd x hx)

theorem th4 {A B C f g : TarskiSet.{u}}
    (hB : B ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hfu : isUncurrying f) (hgc : isCurrying g)
    (hd : RELAT_1.dom f ⊆ FUNCT_2.Funcs A (FUNCT_2.Funcs B C))
    (hr : RELAT_1.rng f ⊆ RELAT_1.dom g) :
    RELAT_1.comp f g = RELAT_1.id (RELAT_1.dom f) := by
  apply comp_eq_id hf hg hr
  intro x hx
  have hfx := hr _ (apply_rng hf hx)
  rw [hgc.2 _ (hgc.1 _ hfx).1 hfx, hfu.2 x (hfu.1 x hx).1 hx]
  have hx' := funcs_iff.mp (hd x hx)
  exact (FUNCT_5.th48 hx'.1 hx'.2.2 hB).1

theorem th5 {A B C f g : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hfc : isCurrying f) (hgu : isUncurrying g)
    (hd : RELAT_1.dom f ⊆ FUNCT_2.Funcs (ZFMISC_1.product A B) C)
    (hr : RELAT_1.rng f ⊆ RELAT_1.dom g) :
    RELAT_1.comp f g = RELAT_1.id (RELAT_1.dom f) := by
  apply comp_eq_id hf hg hr
  intro x hx
  have hfx := hr _ (apply_rng hf hx)
  rw [hgu.2 _ (hgu.1 _ hfx).1 hfx, hfc.2 x (hfc.1 x hx).1 hx]
  have hx' := funcs_iff.mp (hd x hx)
  exact (FUNCT_5.th49 hx'.1 hx'.2.1).1

private theorem commute_eval {f i y : TarskiSet.{u}}
    (hi : i ∈ RELAT_1.dom (FUNCT_6.commute f))
    (hy : y ∈ RELAT_1.dom (FUNCT_1.apply (FUNCT_6.commute f) i)) :
    y ∈ RELAT_1.dom f ∧ FUNCT_1.isFunction (FUNCT_1.apply f y) ∧
      i ∈ RELAT_1.dom (FUNCT_1.apply f y) ∧
      FUNCT_1.apply (FUNCT_1.apply (FUNCT_6.commute f) i) y =
        FUNCT_1.apply (FUNCT_1.apply f y) i := by
  change i ∈ RELAT_1.dom (FUNCT_5.curry (FUNCT_4.swapDom (FUNCT_5.uncurry f))) at hi
  change y ∈ RELAT_1.dom (FUNCT_1.apply
    (FUNCT_5.curry (FUNCT_4.swapDom (FUNCT_5.uncurry f))) i) at hy
  rw [(FUNCT_5.def1 _).1] at hi
  obtain ⟨g, _, hg, hgd, hgv⟩ := (FUNCT_5.def1 _).2 i hi
  rw [hg, hgd] at hy
  have hp : TARSKI.pair i y ∈ RELAT_1.dom (FUNCT_4.swapDom (FUNCT_5.uncurry f)) :=
    (FUNCT_5.currySliceDom_iff _ _ _).mp hy
  have hp' : TARSKI.pair y i ∈ RELAT_1.dom (FUNCT_5.uncurry f) :=
    (FUNCT_4.th42 _ _ _).mpr hp
  obtain ⟨a, b, c, he, ha, hb, hba, hc⟩ := ((FUNCT_5.def2 f).1 _).mp hp'
  obtain ⟨hya, hic⟩ := XTUPLE_0.th1 he
  subst a
  subst c
  subst b
  refine ⟨ha, hb, hc, ?_⟩
  have hev := (FUNCT_5.th22 hp' (g := FUNCT_1.apply (FUNCT_6.commute f) i) rfl).2
  change FUNCT_1.apply (FUNCT_1.apply (FUNCT_6.commute f) i) y = _ at hev
  rw [hev]
  have := (FUNCT_5.def2 f).2 _ (FUNCT_1.apply f y) hp'
    (by rw [XTUPLE_0.fst_pair])
  rw [XTUPLE_0.snd_pair] at this
  exact this

private theorem commute_eval_of {f i y : TarskiSet.{u}}
    (hy : y ∈ RELAT_1.dom f) (hf : FUNCT_1.isFunction (FUNCT_1.apply f y))
    (hi : i ∈ RELAT_1.dom (FUNCT_1.apply f y)) :
    i ∈ RELAT_1.dom (FUNCT_6.commute f) ∧
      y ∈ RELAT_1.dom (FUNCT_1.apply (FUNCT_6.commute f) i) ∧
      FUNCT_1.apply (FUNCT_1.apply (FUNCT_6.commute f) i) y =
        FUNCT_1.apply (FUNCT_1.apply f y) i := by
  have hp : TARSKI.pair y i ∈ RELAT_1.dom (FUNCT_5.uncurry f) :=
    ((FUNCT_5.def2 f).1 _).mpr ⟨y, FUNCT_1.apply f y, i, rfl, hy, hf, rfl, hi⟩
  have h1 := (FUNCT_5.th21 hp).1
  have h2 := FUNCT_5.th22 hp (g := FUNCT_1.apply (FUNCT_6.commute f) i) rfl
  exact ⟨h1, h2.1, (commute_eval h1 h2.1).2.2.2⟩

private theorem image_apply {f A x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hx : x ∈ RELAT_1.dom f) (hA : x ∈ A) :
    FUNCT_1.apply f x ∈ RELAT_1.image f A :=
  (FUNCT_1.def6 hf.2).mpr ⟨x, hx, hA, rfl⟩

theorem th6 {f i A : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hi : i ∈ RELAT_1.dom (FUNCT_6.commute f)) :
    RELAT_1.image (FUNCT_1.apply (FUNCT_6.commute f) i) A ⊆
      CARD_3.pi (RELAT_1.image f A) i := by
  intro x hx
  obtain ⟨y, hy, hyA, rfl⟩ := (FUNCT_1.def6 (FUNCT_6.th54 hi).2).mp hx
  obtain ⟨hyf, hfy, _, he⟩ := commute_eval hi hy
  exact (CARD_3.def6 _ _ _).mpr ⟨FUNCT_1.apply f y, hfy, image_apply hf hyf hyA, he⟩

theorem th7 {f i A : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (h : ∀ g, FUNCT_1.isFunction g → g ∈ RELAT_1.image f A → i ∈ RELAT_1.dom g) :
    CARD_3.pi (RELAT_1.image f A) i ⊆
      RELAT_1.image (FUNCT_1.apply (FUNCT_6.commute f) i) A := by
  intro x hx
  obtain ⟨g, hg, hgA, rfl⟩ := (CARD_3.def6 _ _ _).mp hx
  have hig := h g hg hgA
  obtain ⟨y, hy, hyA, rfl⟩ := (FUNCT_1.def6 hf.2).mp hgA
  obtain ⟨hi, hyc, he⟩ := commute_eval_of hy hg hig
  rw [← he]
  exact image_apply (FUNCT_6.th54 hi) hyc hyA

theorem th8 {X Y f i A : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hr : RELAT_1.rng f ⊆ FUNCT_2.Funcs X Y) (hi : i ∈ X) :
    RELAT_1.image (FUNCT_1.apply (FUNCT_6.commute f) i) A =
      CARD_3.pi (RELAT_1.image f A) i := by
  have hrev : CARD_3.pi (RELAT_1.image f A) i ⊆
      RELAT_1.image (FUNCT_1.apply (FUNCT_6.commute f) i) A := by
    apply th7 hf
    intro g hg hgA
    obtain ⟨y, hy, _, rfl⟩ := (FUNCT_1.def6 hf.2).mp hgA
    have := (funcs_iff.mp (hr _ (apply_rng hf hy))).2.1
    rw [this]
    exact hi
  apply TARSKI.th1; intro x
  constructor
  · intro hx
    by_cases hic : i ∈ RELAT_1.dom (FUNCT_6.commute f)
    · exact th6 hf hic x hx
    · have he : FUNCT_1.apply (FUNCT_6.commute f) i = (∅ : TarskiSet.{u}) := by
        unfold FUNCT_1.apply
        rw [dite_eq_right hic]
      rw [he] at hx
      obtain ⟨y, hy, _⟩ := (RELAT_1.def13 _ _ _).mp hx
      exact False.elim (not_mem_empty _ hy)
  · exact hrev x

theorem th9 {f i A : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (h : ZFMISC_1.product A (TARSKI.singleton i) ⊆ RELAT_1.dom f) :
    CARD_3.pi (RELAT_1.image (FUNCT_5.curry f) A) i =
      RELAT_1.image f (ZFMISC_1.product A (TARSKI.singleton i)) := by
  apply TARSKI.th1; intro x
  constructor
  · intro hx
    obtain ⟨g, _, hg, rfl⟩ := (CARD_3.def6 _ _ _).mp hx
    obtain ⟨a, _, ha, rfl⟩ := (FUNCT_1.def6 (FUNCT_5.curry_isFunction f).2).mp hg
    have hp := ZFMISC_1.th87.mpr ⟨ha, (TARSKI.def1 i i).mpr rfl⟩
    have he := (FUNCT_5.th20 (h _ hp) rfl).2
    rw [he]
    exact image_apply hf (h _ hp) hp
  · intro hx
    obtain ⟨p, hpd, hp, rfl⟩ := (FUNCT_1.def6 hf.2).mp hx
    obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    have hbi : b = i := (TARSKI.def1 i b).mp hb
    subst b
    obtain ⟨hac, hfun⟩ := FUNCT_5.th19 hpd
    refine (CARD_3.def6 _ _ _).mpr ⟨FUNCT_1.apply (FUNCT_5.curry f) a, hfun,
      image_apply (FUNCT_5.curry_isFunction f) hac ha, ?_⟩
    exact (FUNCT_5.th20 hpd rfl).2.symm

theorem reg_carrier_functional {T : STRUCT_0.OneSorted.{u}}
    (hT : MONOID_0.isConstitutedFunctions T) : FUNCT_1.isFunctional T.carrier := by
  intro x hx
  apply hT x
  exact Or.inr ⟨fun h => h ⟨x, hx⟩, hx⟩

/-- There exists a complete lattice consisting of functions. -/
theorem reg_exists_complete_constituted_functions :
    ∃ L : ORDERS_2.RelStr.{u}, MONOID_0.isConstitutedFunctions L.toOneSorted ∧
      WAYBEL_0.isLATTICE L ∧ LATTICE3.isCompletePoset L := by
  let e : TarskiSet.{u} := ∅
  let L := YELLOW_1.InclPoset (TARSKI.singleton e)
  have he : e ∈ L.carrier := (TARSKI.def1 e e).mpr rfl
  have hall : ∀ x, x ∈ L.carrier → x = e := fun x hx => (TARSKI.def1 e x).mp hx
  have hle : ORDERS_2.le L e e := YELLOW_1.InclPoset_le.mpr ⟨he, he, fun _ h => h⟩
  have hC : LATTICE3.isCompletePoset L := by
    intro X
    refine ⟨e, he, ?_, ?_⟩
    · intro b hb _
      rw [hall b hb]
      exact hle
    · intro b hb _
      rw [hall b hb]
      exact hle
  have hP : ORDERS_2.isPoset L := YELLOW_1.InclPoset_poset _
  refine ⟨L, ?_, WAYBEL26.complete_isLATTICE (mem_ne he) hP hC, hC⟩
  intro a ha
  rcases ha with ⟨hempty, _⟩ | ⟨_, ha⟩
  · exact False.elim (hempty ⟨e, he⟩)
  · have : a = e := hall a ha
    rw [this]
    exact FUNCT_1.empty_isFunction

theorem reg_exists_nonempty_constituted_functions :
    ∃ T : STRUCT_0.OneSorted.{u}, MONOID_0.isConstitutedFunctions T ∧
      T.carrier ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨L, hL, _, hC⟩ := reg_exists_complete_constituted_functions.{u}
  obtain ⟨a, ha, _⟩ := hC (∅ : TarskiSet.{u})
  exact ⟨L.toOneSorted, hL, mem_ne ha⟩

theorem reg_subrelstr_constituted_functions {T S : ORDERS_2.RelStr.{u}}
    (hT : MONOID_0.isConstitutedFunctions T.toOneSorted)
    (hS : YELLOW_0.isSubRelStr T S) (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) :
    MONOID_0.isConstitutedFunctions S.toOneSorted := by
  intro a ha
  rcases ha with ⟨hempty, _⟩ | ⟨_, ha⟩
  · obtain ⟨x, hx⟩ := XBOOLE_0.th7 hSne
    exact False.elim (hempty ⟨x, hx⟩)
  · have haT : a ∈ T.carrier := hS.1 a ha
    exact hT a (Or.inr ⟨fun h => h ⟨a, haT⟩, haT⟩)

theorem th10 {S T : ORDERS_2.RelStr.{u}} {f h : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hIne : (YELLOW_2.Image T f).carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f T.carrier T.carrier)
    (hid : QUANTAL1.isIdempotent f)
    (hh : FUNCT_2.isFunctionOf h S.carrier (YELLOW_2.Image T f).carrier) :
    RELAT_1.comp h f = h := by
  have hhd := FUNCT_2.functionOf_dom_eq hh hIne
  have hfd := FUNCT_2.functionOf_dom_eq hf hTne
  have hvals : ∀ x, x ∈ S.carrier → FUNCT_1.apply f (FUNCT_1.apply h x) = FUNCT_1.apply h x := by
    intro x hx
    have hxr : FUNCT_1.apply h x ∈ RELAT_1.rng f := FUNCT_2.th5 hh hIne hx
    obtain ⟨y, hy, he⟩ := (FUNCT_1.def3 hf.1.1.2).mp hxr
    rw [he]
    have hc := FUNCT_1.th13 hf.1.1.2 hf.1.1.2 hy
    have hid' : RELAT_1.comp f f = f := hid
    rw [hid'] at hc
    exact hc.symm
  have hcomp : FUNCT_2.isFunctionOf (RELAT_1.comp h f) S.carrier T.carrier := by
    apply FUNCT_2.functionOf_of (FUNCT_1.comp_isFunction hh.1.1 hf.1.1)
    · apply TARSKI.th1; intro x
      rw [RELAT_1.dom_iff]
      constructor
      · rintro ⟨z, hz⟩
        obtain ⟨y, hxy, _⟩ := (RELAT_1.def8 h f x z).mp hz
        exact hhd ▸ (RELAT_1.dom_iff h x).mpr ⟨y, hxy⟩
      · intro hx
        have hxr : FUNCT_1.apply h x ∈ RELAT_1.rng f := FUNCT_2.th5 hh hIne hx
        have hxt : FUNCT_1.apply h x ∈ T.carrier := by
          obtain ⟨y, hy⟩ := (RELAT_1.rng_iff _ _).mp hxr
          exact (ZFMISC_1.th87.mp (hf.1.2 _ hy)).2
        exact ⟨_, (RELAT_1.def8 h f x _).mpr
          ⟨FUNCT_1.apply h x, (FUNCT_1.th1 hh.1.1.2).mpr ⟨hhd.symm ▸ hx, rfl⟩,
            (FUNCT_1.th1 hf.1.1.2).mpr ⟨hfd.symm ▸ hxt, rfl⟩⟩⟩
    · intro z hz
      obtain ⟨x, hx⟩ := (RELAT_1.rng_iff _ _).mp hz
      obtain ⟨y, _, hyz⟩ := (RELAT_1.def8 h f x z).mp hx
      exact (ZFMISC_1.th87.mp (hf.1.2 _ hyz)).2
  apply FUNCT_1.th2 hcomp.1.1 hh.1.1
    ((FUNCT_2.functionOf_dom_eq hcomp hTne).trans hhd.symm)
  intro x hx
  have hxS : x ∈ S.carrier := (FUNCT_2.functionOf_dom_eq hcomp hTne) ▸ hx
  rw [FUNCT_1.th13 hh.1.1.2 hf.1.1.2 (hhd.symm ▸ hxS)]
  exact hvals x hxS

/-- WAYBEL27:11 — monotonicity is preserved when enlarging the codomain. -/
theorem th11 {S T T1 : ORDERS_2.RelStr.{u}} {f f1 : TarskiSet.{u}}
    (hsub : YELLOW_0.isSubRelStr T1 T)
    (hm : ORDERS_3.isMonotone S T f) (he : f = f1) :
    ORDERS_3.isMonotone S T1 f1 := by
  subst f1
  intro x y hx hy hxy
  exact YELLOW_0.th59 hsub (hm x y hx hy hxy)

theorem th12 {S T T1 : ORDERS_2.RelStr.{u}} {f f1 : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hfull : YELLOW_0.isFull T1 T)
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hm : ORDERS_3.isMonotone S T1 f1) (he : f = f1) :
    ORDERS_3.isMonotone S T f := by
  subst f1
  intro x y hx hy hxy
  exact YELLOW_0.th60 hfull (hm x y hx hy hxy)
    (FUNCT_2.th5 hf hTne hx) (FUNCT_2.th5 hf hTne hy)

theorem th13 {X V : TarskiSet.{u}} (hV : V ⊆ X) :
    RELAT_1.invimage (FUNCT_3.chi V X) (TARSKI.singleton FUNCT_3.one) = V ∧
    RELAT_1.invimage (FUNCT_3.chi V X) (TARSKI.singleton (∅ : TarskiSet.{u})) = X \ V := by
  have hne : FUNCT_3.one.{u} ≠ (∅ : TarskiSet.{u}) := by
    intro h
    have hm : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one.{u} := (TARSKI.def1 _ _).mpr rfl
    rw [h] at hm
    exact not_mem_empty _ hm
  constructor
  · apply TARSKI.th1; intro x
    rw [FUNCT_1.def7 (FUNCT_3.chi_isFunction V X).2, FUNCT_3.chi_dom, TARSKI.def1]
    constructor
    · rintro ⟨hx, he⟩
      apply Classical.byContradiction
      intro hn
      exact hne (he.symm.trans ((FUNCT_3.def3 hx).2 hn))
    · intro hx
      exact ⟨hV x hx, (FUNCT_3.def3 (hV x hx)).1 hx⟩
  · apply TARSKI.th1; intro x
    rw [FUNCT_1.def7 (FUNCT_3.chi_isFunction V X).2, FUNCT_3.chi_dom, TARSKI.def1,
      XBOOLE_0.def5]
    constructor
    · rintro ⟨hx, he⟩
      refine ⟨hx, fun hv => hne (((FUNCT_3.def3 hx).1 hv).symm.trans he)⟩
    · rintro ⟨hx, hn⟩
      exact ⟨hx, (FUNCT_3.def3 hx).2 hn⟩

private theorem power_mem {X f : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}} :
    f ∈ (YELLOW_1.powerRelStr X T).carrier ↔ f ∈ FUNCT_2.Funcs X T.carrier := by
  rw [YELLOW_1.th28]

private theorem power_le {X f g : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}}
    (hf : f ∈ (YELLOW_1.powerRelStr X T).carrier)
    (hg : g ∈ (YELLOW_1.powerRelStr X T).carrier) :
    ORDERS_2.le (YELLOW_1.powerRelStr X T) f g ↔
      ∀ x, x ∈ X → ORDERS_2.le T (FUNCT_1.apply f x) (FUNCT_1.apply g x) := by
  change ORDERS_2.le (YELLOW_1.product X _) f g ↔ _
  rw [YELLOW_1.def4 hf hg]
  constructor
  · rintro ⟨f', g', _, _, hff, hgg, h⟩ x hx
    obtain ⟨R, hR, _, _, hl⟩ := h x hx
    rw [FUNCOP_1.th7 hx] at hR
    rw [← hff, ← hgg, ORDERS_3.encodeRelStr_inj hR]
    exact hl
  · intro h
    have hf' := funcs_iff.mp (power_mem.mp hf)
    have hg' := funcs_iff.mp (power_mem.mp hg)
    refine ⟨f, g, hf'.1, hg'.1, rfl, rfl, fun x hx => ⟨T, FUNCOP_1.th7 hx, ?_, ?_, h x hx⟩⟩
    · exact hf'.2.2 _ (apply_rng hf'.1 (hf'.2.1.symm ▸ hx))
    · exact hg'.2.2 _ (apply_rng hg'.1 (hg'.2.1.symm ▸ hx))

/-- WAYBEL27: redefinition — evaluating an element of a power gives an element of the factor. -/
theorem def_power_apply_redef {X f x : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}}
    (hf : f ∈ (YELLOW_1.powerRelStr X T).carrier) (hx : x ∈ X) :
    FUNCT_1.apply f x ∈ T.carrier := by
  have hf' := funcs_iff.mp (power_mem.mp hf)
  exact hf'.2.2 _ (apply_rng hf'.1 (hf'.2.1.symm ▸ hx))

theorem th14 {X f g : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}}
    (hf : f ∈ (YELLOW_1.powerRelStr X T).carrier)
    (hg : g ∈ (YELLOW_1.powerRelStr X T).carrier) :
    ORDERS_2.le (YELLOW_1.powerRelStr X T) f g ↔
      ∀ x, x ∈ X → ORDERS_2.le T (FUNCT_1.apply f x) (FUNCT_1.apply g x) :=
  power_le hf hg

theorem th15 {X : TarskiSet.{u}} {L S : WAYBEL_9.TopRelStr.{u}}
    (h : L.toRelStr = S.toRelStr) :
    YELLOW_1.powerRelStr X L.toRelStr = YELLOW_1.powerRelStr X S.toRelStr := by
  rw [h]

/-- WAYBEL27:16 — continuous-map orders depend only on the underlying topological spaces. -/
theorem th16 {S1 S2 T1 T2 : WAYBEL_9.TopRelStr.{u}}
    (hS : S1.toTopStruct = S2.toTopStruct) (hT : T1.toTopStruct = T2.toTopStruct) :
    WAYBEL26.oContMaps S1.toTopStruct T1.toTopStruct =
      WAYBEL26.oContMaps S2.toTopStruct T2.toTopStruct := by
  rw [hS, hT]

private theorem chi_mem_power (X Y : TarskiSet.{u}) :
    FUNCT_3.chi Y X ∈ (YELLOW_1.powerRelStr X (YELLOW_1.BoolePoset WAYBEL18.one1.{u})).carrier := by
  apply power_mem.mpr
  refine funcs_iff.mpr ⟨FUNCT_3.chi_isFunction Y X, FUNCT_3.chi_dom Y X, ?_⟩
  intro z hz
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (FUNCT_3.chi_isFunction Y X).2).mp hz
  have hxX : x ∈ X := (FUNCT_3.chi_dom Y X) ▸ hx
  rw [YELLOW_1.BoolePoset_carrier, ZFMISC_1.def1]
  by_cases hY : x ∈ Y
  · rw [(FUNCT_3.def3 hxX).1 hY]
    exact fun _ h => h
  · rw [(FUNCT_3.def3 hxX).2 hY]
    exact fun z hz => False.elim (not_mem_empty z hz)

theorem th17 (X : TarskiSet.{u}) :
    ∃ f, FUNCT_2.isFunctionOf f (YELLOW_1.BoolePoset X).carrier
        (YELLOW_1.powerRelStr X (YELLOW_1.BoolePoset WAYBEL18.one1.{u})).carrier ∧
      WAYBEL_0.isIsomorphic (YELLOW_1.BoolePoset X)
        (YELLOW_1.powerRelStr X (YELLOW_1.BoolePoset WAYBEL18.one1.{u})) f ∧
      ∀ Y, Y ⊆ X → FUNCT_1.apply f Y = FUNCT_3.chi Y X := by
  let B := YELLOW_1.BoolePoset X
  let P := YELLOW_1.powerRelStr X (YELLOW_1.BoolePoset WAYBEL18.one1.{u})
  let f := lam B.carrier (fun Y => FUNCT_3.chi Y X)
  have hf : FUNCT_2.isFunctionOf f B.carrier P.carrier :=
    lam_isFunctionOf (fun Y _ => chi_mem_power X Y)
  have h0 : (∅ : TarskiSet.{u}) ∈ B.carrier :=
    (ZFMISC_1.def1 X _).mpr (fun z hz => False.elim (not_mem_empty z hz))
  have hBne : B.carrier ≠ (∅ : TarskiSet.{u}) := mem_ne h0
  have hPne : P.carrier ≠ (∅ : TarskiSet.{u}) := mem_ne (chi_mem_power X (∅ : TarskiSet.{u}))
  have hsub : ∀ Y, Y ∈ B.carrier → Y ⊆ X := fun Y hY => (ZFMISC_1.def1 X Y).mp hY
  have hne : FUNCT_3.one.{u} ≠ (∅ : TarskiSet.{u}) := by
    intro h
    have hm : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one.{u} := (TARSKI.def1 _ _).mpr rfl
    rw [h] at hm
    exact not_mem_empty _ hm
  have hinj : FUNCT_1.isOneToOne f := by
    intro Y Z hY hZ he
    have hd := FUNCT_2.functionOf_dom_eq hf hPne
    rw [hd] at hY hZ
    rw [lam_apply hY, lam_apply hZ] at he
    exact FUNCT_3.th38 (hsub Y hY) (hsub Z hZ) he
  have hrng : RELAT_1.rng f = P.carrier := by
    apply TARSKI.th1; intro g
    constructor
    · intro hg
      obtain ⟨x, hx⟩ := (RELAT_1.rng_iff _ _).mp hg
      exact (ZFMISC_1.th87.mp (hf.1.2 _ hx)).2
    · intro hg
      let Y := AXIOMS.sep X (fun x => FUNCT_1.apply g x = FUNCT_3.one)
      have hYX : Y ⊆ X := fun x hx => ((AXIOMS.sep_iff _ _ x).mp hx).1
      have hYB : Y ∈ B.carrier := (ZFMISC_1.def1 X Y).mpr hYX
      have hg' := funcs_iff.mp (power_mem.mp hg)
      have heq : g = FUNCT_3.chi Y X := by
        apply FUNCT_1.th2 hg'.1 (FUNCT_3.chi_isFunction Y X)
          (hg'.2.1.trans (FUNCT_3.chi_dom Y X).symm)
        intro x hx
        have hxX : x ∈ X := hg'.2.1 ▸ hx
        have hv := def_power_apply_redef hg hxX
        rw [YELLOW_1.BoolePoset_carrier, ZFMISC_1.def1] at hv
        by_cases h1 : FUNCT_1.apply g x = FUNCT_3.one
        · rw [h1, (FUNCT_3.def3 hxX).1 ((AXIOMS.sep_iff _ _ x).mpr ⟨hxX, h1⟩)]
        · have hgx : FUNCT_1.apply g x = (∅ : TarskiSet.{u}) := by
            apply TARSKI.th1; intro z
            constructor
            · intro hz
              have hz0 : z = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ z).mp (hv z hz)
              subst z
              apply False.elim
              apply h1
              apply TARSKI.th1; intro w
              constructor
              · exact hv w
              · intro hw
                have : w = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ w).mp hw
                exact this.symm ▸ hz
            · intro hz
              exact False.elim (not_mem_empty z hz)
          have hnY : x ∉ Y := fun hy => h1 ((AXIOMS.sep_iff _ _ x).mp hy).2
          rw [hgx, (FUNCT_3.def3 hxX).2 hnY]
      apply (FUNCT_1.def3 hf.1.1.2).mpr
      refine ⟨Y, (FUNCT_2.functionOf_dom_eq hf hPne).symm ▸ hYB, ?_⟩
      rw [lam_apply hYB, heq]
  have hord : ∀ Y Z, Y ∈ B.carrier → Z ∈ B.carrier →
      (ORDERS_2.le B Y Z ↔ ORDERS_2.le P (FUNCT_1.apply f Y) (FUNCT_1.apply f Z)) := by
    intro Y Z hY hZ
    rw [lam_apply hY, lam_apply hZ, YELLOW_1.th2 hY hZ,
      power_le (chi_mem_power X Y) (chi_mem_power X Z)]
    constructor
    · intro hYZ x hx
      apply (YELLOW_1.th2 (def_power_apply_redef (chi_mem_power X Y) hx)
        (def_power_apply_redef (chi_mem_power X Z) hx)).mpr
      by_cases hxY : x ∈ Y
      · rw [(FUNCT_3.def3 hx).1 hxY, (FUNCT_3.def3 hx).1 (hYZ x hxY)]
      · rw [(FUNCT_3.def3 hx).2 hxY]
        exact fun z hz => False.elim (not_mem_empty z hz)
    · intro h x hxY
      have hxX := hsub Y hY x hxY
      have hl := (YELLOW_1.th2 (def_power_apply_redef (chi_mem_power X Y) hxX)
        (def_power_apply_redef (chi_mem_power X Z) hxX)).mp (h x hxX)
      apply Classical.byContradiction
      intro hxZ
      rw [(FUNCT_3.def3 hxX).1 hxY, (FUNCT_3.def3 hxX).2 hxZ] at hl
      exact not_mem_empty _ (hl _ ((TARSKI.def1 _ _).mpr rfl))
  refine ⟨f, hf, (WAYBEL_0.th66 (S := B) (T := P) hBne hPne hf).mpr ⟨hinj, hrng, hord⟩, ?_⟩
  intro Y hY
  exact lam_apply ((ZFMISC_1.def1 X Y).mpr hY)

theorem th18 (X : TarskiSet.{u}) :
    WAYBEL_1.areIsomorphic (YELLOW_1.BoolePoset X)
      (YELLOW_1.powerRelStr X (YELLOW_1.BoolePoset WAYBEL18.one1.{u})) := by
  obtain ⟨f, hf, hiso, _⟩ := th17 X
  exact ⟨f, hf, hiso⟩

private theorem full_le {L S : ORDERS_2.RelStr.{u}}
    (hS : YELLOW_0.isSubRelStr L S) (hf : YELLOW_0.isFull L S)
    {x y : TarskiSet.{u}} (hx : x ∈ S.carrier) (hy : y ∈ S.carrier) :
    ORDERS_2.le S x y ↔ ORDERS_2.le L x y :=
  ⟨YELLOW_0.th59 hS, fun h => YELLOW_0.th60 hf h hx hy⟩

private theorem uncurry_eval {X Y Z f x y : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs X (FUNCT_2.Funcs Y Z)) (hx : x ∈ X) (hy : y ∈ Y) :
    FUNCT_1.apply (FUNCT_5.uncurry f) (TARSKI.pair x y) =
      FUNCT_1.apply (FUNCT_1.apply f x) y := by
  have hf' := funcs_iff.mp hf
  have hfx := funcs_iff.mp (hf'.2.2 _ (apply_rng hf'.1 (hf'.2.1.symm ▸ hx)))
  have hp : TARSKI.pair x y ∈ RELAT_1.dom (FUNCT_5.uncurry f) :=
    ((FUNCT_5.def2 f).1 _).mpr
      ⟨x, FUNCT_1.apply f x, y, rfl, hf'.2.1.symm ▸ hx, hfx.1, rfl, hfx.2.1.symm ▸ hy⟩
  have he := (FUNCT_5.def2 f).2 _ (FUNCT_1.apply f x) hp (by rw [XTUPLE_0.fst_pair])
  rwa [XTUPLE_0.snd_pair] at he

private theorem power_funcs {X Y : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}} {f : TarskiSet.{u}}
    (hf : f ∈ (YELLOW_1.powerRelStr X (YELLOW_1.powerRelStr Y T)).carrier) :
    f ∈ FUNCT_2.Funcs X (FUNCT_2.Funcs Y T.carrier) := by
  have h := power_mem.mp hf
  rwa [← YELLOW_1.th28 Y T] at h

theorem th19 {X Y F : TarskiSet.{u}} {T S1 S2 : ORDERS_2.RelStr.{u}}
    (hS1 : YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr Y (YELLOW_1.powerRelStr X T)) S1)
    (hS2 : YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr X (YELLOW_1.powerRelStr Y T)) S2)
    (hS2f : YELLOW_0.isFull (YELLOW_1.powerRelStr X (YELLOW_1.powerRelStr Y T)) S2)
    (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u}))
    (hF : FUNCT_2.isFunctionOf F S1.carrier S2.carrier) (hFc : isCommuting F) :
    ORDERS_3.isMonotone S1 S2 F := by
  intro a b ha hb hab
  have hFa := FUNCT_2.th5 hF hS2ne ha
  have hFb := FUNCT_2.th5 hF hS2ne hb
  have hd := FUNCT_2.functionOf_dom_eq hF hS2ne
  have hea : FUNCT_1.apply F a = FUNCT_6.commute a :=
    hFc.2 a (hFc.1 a (hd.symm ▸ ha)).1 (hd.symm ▸ ha)
  have heb : FUNCT_1.apply F b = FUNCT_6.commute b :=
    hFc.2 b (hFc.1 b (hd.symm ▸ hb)).1 (hd.symm ▸ hb)
  apply (full_le hS2 hS2f hFa hFb).mpr
  apply (power_le (hS2.1 _ hFa) (hS2.1 _ hFb)).mpr
  intro x hx
  apply (power_le (def_power_apply_redef (hS2.1 _ hFa) hx)
    (def_power_apply_redef (hS2.1 _ hFb) hx)).mpr
  intro y hy
  have ha' := funcs_iff.mp (power_mem.mp (hS1.1 a ha))
  have hb' := funcs_iff.mp (power_mem.mp (hS1.1 b hb))
  have hay := funcs_iff.mp (power_mem.mp (def_power_apply_redef (hS1.1 a ha) hy))
  have hby := funcs_iff.mp (power_mem.mp (def_power_apply_redef (hS1.1 b hb) hy))
  rw [hea, heb,
    (commute_eval_of (ha'.2.1.symm ▸ hy) hay.1 (hay.2.1.symm ▸ hx)).2.2,
    (commute_eval_of (hb'.2.1.symm ▸ hy) hby.1 (hby.2.1.symm ▸ hx)).2.2]
  have hl := (power_le (hS1.1 a ha) (hS1.1 b hb)).mp (YELLOW_0.th59 hS1 hab) y hy
  exact (power_le (def_power_apply_redef (hS1.1 a ha) hy)
    (def_power_apply_redef (hS1.1 b hb) hy)).mp hl x hx

theorem th20 {X Y F : TarskiSet.{u}} {T S1 S2 : ORDERS_2.RelStr.{u}}
    (hS1 : YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr X (YELLOW_1.powerRelStr Y T)) S1)
    (hS2 : YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr (ZFMISC_1.product X Y) T) S2)
    (hS2f : YELLOW_0.isFull (YELLOW_1.powerRelStr (ZFMISC_1.product X Y) T) S2)
    (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u}))
    (hF : FUNCT_2.isFunctionOf F S1.carrier S2.carrier) (hFu : isUncurrying F) :
    ORDERS_3.isMonotone S1 S2 F := by
  intro a b ha hb hab
  have hFa := FUNCT_2.th5 hF hS2ne ha
  have hFb := FUNCT_2.th5 hF hS2ne hb
  have hd := FUNCT_2.functionOf_dom_eq hF hS2ne
  have hea : FUNCT_1.apply F a = FUNCT_5.uncurry a :=
    hFu.2 a (hFu.1 a (hd.symm ▸ ha)).1 (hd.symm ▸ ha)
  have heb : FUNCT_1.apply F b = FUNCT_5.uncurry b :=
    hFu.2 b (hFu.1 b (hd.symm ▸ hb)).1 (hd.symm ▸ hb)
  apply (full_le hS2 hS2f hFa hFb).mpr
  apply (power_le (hS2.1 _ hFa) (hS2.1 _ hFb)).mpr
  intro p hp
  obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
  rw [hea, heb, uncurry_eval (power_funcs (hS1.1 a ha)) hx hy,
    uncurry_eval (power_funcs (hS1.1 b hb)) hx hy]
  have hl := (power_le (hS1.1 a ha) (hS1.1 b hb)).mp (YELLOW_0.th59 hS1 hab) x hx
  exact (power_le (def_power_apply_redef (hS1.1 a ha) hx)
    (def_power_apply_redef (hS1.1 b hb) hx)).mp hl y hy

theorem th21 {X Y F : TarskiSet.{u}} {T S1 S2 : ORDERS_2.RelStr.{u}}
    (hS1 : YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr X (YELLOW_1.powerRelStr Y T)) S1)
    (hS1f : YELLOW_0.isFull (YELLOW_1.powerRelStr X (YELLOW_1.powerRelStr Y T)) S1)
    (hS2 : YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr (ZFMISC_1.product X Y) T) S2)
    (hS1ne : S1.carrier ≠ (∅ : TarskiSet.{u}))
    (hF : FUNCT_2.isFunctionOf F S2.carrier S1.carrier) (hFc : isCurrying F) :
    ORDERS_3.isMonotone S2 S1 F := by
  intro a b ha hb hab
  have hFa := FUNCT_2.th5 hF hS1ne ha
  have hFb := FUNCT_2.th5 hF hS1ne hb
  have hd := FUNCT_2.functionOf_dom_eq hF hS1ne
  have hea : FUNCT_1.apply F a = FUNCT_5.curry a :=
    hFc.2 a (hFc.1 a (hd.symm ▸ ha)).1 (hd.symm ▸ ha)
  have heb : FUNCT_1.apply F b = FUNCT_5.curry b :=
    hFc.2 b (hFc.1 b (hd.symm ▸ hb)).1 (hd.symm ▸ hb)
  apply (full_le hS1 hS1f hFa hFb).mpr
  apply (power_le (hS1.1 _ hFa) (hS1.1 _ hFb)).mpr
  intro x hx
  apply (power_le (def_power_apply_redef (hS1.1 _ hFa) hx)
    (def_power_apply_redef (hS1.1 _ hFb) hx)).mpr
  intro y hy
  have hp := ZFMISC_1.th87.mpr ⟨hx, hy⟩
  have ha' := (funcs_iff.mp (power_mem.mp (hS2.1 a ha))).2.1
  have hb' := (funcs_iff.mp (power_mem.mp (hS2.1 b hb))).2.1
  rw [hea, heb, (FUNCT_5.th20 (ha'.symm ▸ hp) rfl).2,
    (FUNCT_5.th20 (hb'.symm ▸ hp) rfl).2]
  exact (power_le (hS2.1 a ha) (hS2.1 b hb)).mp (YELLOW_0.th59 hS2 hab) _ hp

/-- WAYBEL27:def 4 — the full subposet of directed-suprema-preserving functions. -/
noncomputable def UPS (S T : ORDERS_2.RelStr.{u}) : ORDERS_2.RelStr.{u} :=
  YELLOW_0.subrelstr (YELLOW_1.powerRelStr S.carrier T)
    (AXIOMS.sep (YELLOW_1.powerRelStr S.carrier T).carrier
      (fun f => WAYBEL_0.isDirectedSupsPreserving S T f))

private theorem power_function_iff {S f : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    f ∈ (YELLOW_1.powerRelStr S T).carrier ↔ FUNCT_2.isFunctionOf f S T.carrier := by
  constructor
  · intro hf
    obtain ⟨hg, hd, hr⟩ := funcs_iff.mp (power_mem.mp hf)
    exact FUNCT_2.functionOf_of hg hd hr
  · intro hf
    apply power_mem.mpr
    refine funcs_iff.mpr ⟨hf.1.1, FUNCT_2.functionOf_dom_eq hf hTne, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp hy
    exact FUNCT_2.th5 hf hTne ((FUNCT_2.functionOf_dom_eq hf hTne) ▸ hx)

theorem def4 {S T : ORDERS_2.RelStr.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr S.carrier T) (UPS S T) ∧
    YELLOW_0.isFull (YELLOW_1.powerRelStr S.carrier T) (UPS S T) ∧
    ∀ x, x ∈ (UPS S T).carrier ↔
      FUNCT_2.isFunctionOf x S.carrier T.carrier ∧ WAYBEL_0.isDirectedSupsPreserving S T x := by
  have hsub : AXIOMS.sep (YELLOW_1.powerRelStr S.carrier T).carrier
      (fun f => WAYBEL_0.isDirectedSupsPreserving S T f) ⊆
      (YELLOW_1.powerRelStr S.carrier T).carrier :=
    fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1
  have hd := YELLOW_0.def15 hsub
  refine ⟨hd.1, hd.2.1, fun x => ?_⟩
  change x ∈ AXIOMS.sep _ _ ↔ _
  rw [AXIOMS.sep_iff, power_function_iff hTne]

private theorem ups_sub (S T : ORDERS_2.RelStr.{u}) :
    YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr S.carrier T) (UPS S T) :=
  (YELLOW_0.th56 (fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1)).1

private theorem ups_full (S T : ORDERS_2.RelStr.{u}) :
    YELLOW_0.isFull (YELLOW_1.powerRelStr S.carrier T) (UPS S T) := rfl

private theorem ups_mem {S T : ORDERS_2.RelStr.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {x : TarskiSet.{u}} :
    x ∈ (UPS S T).carrier ↔
      FUNCT_2.isFunctionOf x S.carrier T.carrier ∧ WAYBEL_0.isDirectedSupsPreserving S T x :=
  (def4 hTne).2.2 x

private theorem power_poset_parts {X : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}} :
    (ORDERS_2.isReflexive T → ORDERS_2.isReflexive (YELLOW_1.powerRelStr X T)) ∧
    (ORDERS_2.isTransitive T → ORDERS_2.isTransitive (YELLOW_1.powerRelStr X T)) ∧
    (ORDERS_2.isAntisymmetric T → ORDERS_2.isAntisymmetric (YELLOW_1.powerRelStr X T)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hr f hf
    exact (power_le hf hf).mpr (fun x hx => hr _ (def_power_apply_redef hf hx))
  · intro ht f g h hf hg hh hfg hgh
    exact (power_le hf hh).mpr (fun x hx =>
      ht _ _ _ (def_power_apply_redef hf hx) (def_power_apply_redef hg hx)
        (def_power_apply_redef hh hx) ((power_le hf hg).mp hfg x hx)
        ((power_le hg hh).mp hgh x hx))
  · intro ha f g hf hg hfg hgf
    have hf' := funcs_iff.mp (power_mem.mp hf)
    have hg' := funcs_iff.mp (power_mem.mp hg)
    apply FUNCT_1.th2 hf'.1 hg'.1 (hf'.2.1.trans hg'.2.1.symm)
    intro x hx
    have hxX : x ∈ X := hf'.2.1 ▸ hx
    exact ha _ _ (def_power_apply_redef hf hxX) (def_power_apply_redef hg hxX)
      ((power_le hf hg).mp hfg x hxX) ((power_le hg hf).mp hgf x hxX)

private theorem power_poset {X : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}}
    (hT : ORDERS_2.isPoset T) : ORDERS_2.isPoset (YELLOW_1.powerRelStr X T) :=
  ⟨power_poset_parts.1 hT.1, power_poset_parts.2.1 hT.2.1, power_poset_parts.2.2 hT.2.2⟩

theorem reg_UPS {S T : ORDERS_2.RelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTr : ORDERS_2.isReflexive T) (hTa : ORDERS_2.isAntisymmetric T) :
    (UPS S T).carrier ≠ (∅ : TarskiSet.{u}) ∧
      ORDERS_2.isReflexive (UPS S T) ∧ ORDERS_2.isAntisymmetric (UPS S T) ∧
      MONOID_0.isConstitutedFunctions (UPS S T).toOneSorted := by
  obtain ⟨a, ha⟩ := XBOOLE_0.th7 hTne
  let f := FUNCOP_1.mapsTo S.carrier a
  have hf := FUNCOP_1.mapsTo_isFunction S.carrier a
  have hfd := (FUNCOP_1.th13 S.carrier a).1
  have hfun : FUNCT_2.isFunctionOf f S.carrier T.carrier := by
    apply FUNCT_2.functionOf_of hf hfd
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    rw [FUNCOP_1.th7 (hfd ▸ hx)]
    exact ha
  have hdsp : WAYBEL_0.isDirectedSupsPreserving S T f := by
    intro X hXS hXne _ hexX
    have himg : RELAT_1.image f X = TARSKI.singleton a := by
      apply TARSKI.th1; intro b
      rw [FUNCT_1.def6 hf.2, TARSKI.def1]
      constructor
      · rintro ⟨x, hx, _, rfl⟩
        exact FUNCOP_1.th7 (hfd ▸ hx)
      · rintro rfl
        obtain ⟨x, hx⟩ := XBOOLE_0.th7 hXne
        exact ⟨x, hfd.symm ▸ hXS x hx, hx, (FUNCOP_1.th7 (hXS x hx)).symm⟩
    refine ⟨himg.symm ▸ (YELLOW_0.th38 hTr hTa ha).1, ?_⟩
    rw [himg, (YELLOW_0.th39 hTr hTa ha).1, FUNCOP_1.th7 (YELLOW_0.def9 hexX).1]
  have hmem : f ∈ (UPS S T).carrier := (ups_mem hTne).mpr ⟨hfun, hdsp⟩
  refine ⟨mem_ne hmem,
    YELLOW_0.full_isReflexive (ups_sub S T) (ups_full S T) (power_poset_parts.1 hTr),
    YELLOW_0.subRelStr_isAntisymmetric (ups_sub S T) (power_poset_parts.2.2 hTa), ?_⟩
  intro g hg
  rcases hg with ⟨hempty, _⟩ | ⟨_, hg⟩
  · exact False.elim (hempty ⟨f, hmem⟩)
  · exact ((ups_mem hTne).mp hg).1.1.1

theorem reg_UPS_transitive {S T : ORDERS_2.RelStr.{u}} (hT : ORDERS_2.isPoset T) :
    ORDERS_2.isTransitive (UPS S T) :=
  YELLOW_0.full_isTransitive (ups_sub S T) (ups_full S T) (power_poset_parts.2.1 hT.2.1)

private theorem ups_poset {S T : ORDERS_2.RelStr.{u}} (hT : ORDERS_2.isPoset T) :
    ORDERS_2.isPoset (UPS S T) :=
  ⟨YELLOW_0.full_isReflexive (ups_sub S T) (ups_full S T) (power_poset_parts.1 hT.1),
   reg_UPS_transitive hT,
   YELLOW_0.subRelStr_isAntisymmetric (ups_sub S T) (power_poset_parts.2.2 hT.2.2)⟩

theorem th22 {S T : ORDERS_2.RelStr.{u}} :
    (UPS S T).carrier ⊆ FUNCT_2.Funcs S.carrier T.carrier :=
  fun _ hx => power_mem.mp ((ups_sub S T).1 _ hx)

/-- WAYBEL27: redefinition — evaluating a directed-suprema-preserving map. -/
theorem def_UPS_apply_redef {S T : ORDERS_2.RelStr.{u}} {f s : TarskiSet.{u}}
    (hf : f ∈ (UPS S T).carrier) (hs : s ∈ S.carrier) :
    FUNCT_1.apply f s ∈ T.carrier :=
  def_power_apply_redef ((ups_sub S T).1 f hf) hs

theorem th23 {S T : ORDERS_2.RelStr.{u}} {f g : TarskiSet.{u}}
    (hf : f ∈ (UPS S T).carrier) (hg : g ∈ (UPS S T).carrier) :
    ORDERS_2.le (UPS S T) f g ↔
      ∀ s, s ∈ S.carrier → ORDERS_2.le T (FUNCT_1.apply f s) (FUNCT_1.apply g s) := by
  rw [full_le (ups_sub S T) (ups_full S T) hf hg]
  exact power_le ((ups_sub S T).1 f hf) ((ups_sub S T).1 g hg)

private theorem complete_nonempty {L : ORDERS_2.RelStr.{u}}
    (hC : LATTICE3.isCompletePoset L) : L.carrier ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨a, ha, _⟩ := hC (∅ : TarskiSet.{u})
  exact mem_ne ha

private theorem complete_up {L : ORDERS_2.RelStr.{u}}
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L) :
    WAYBEL_0.isUpComplete L :=
  (WAYBEL_0.th75 hP.1 hP.2.2).mpr fun D _ _ _ => (YELLOW_0.th17 hC hP.2.2 D).1

theorem th24 {S T : WAYBEL_9.TopRelStr.{u}}
    (hSL : WAYBEL_0.isLATTICE S.toRelStr) (hSC : LATTICE3.isCompletePoset S.toRelStr)
    (hSSc : WAYBEL11.isScott S)
    (hTL : WAYBEL_0.isLATTICE T.toRelStr) (hTC : LATTICE3.isCompletePoset T.toRelStr)
    (hTSc : WAYBEL11.isScott T) :
    UPS S.toRelStr T.toRelStr = WAYBEL17.SCMaps S T := by
  have hSne : S.carrier ≠ (∅ : TarskiSet.{u}) := complete_nonempty hSC
  have hTne : T.carrier ≠ (∅ : TarskiSet.{u}) := complete_nonempty hTC
  have hSu := complete_up hSL.2.2 hSC
  have hTu := complete_up hTL.2.2 hTC
  rw [WAYBEL24.th38 hTne hSL.2.2 hSu hSSc hTL.2.2 hTu hTSc]
  apply YELLOW_0.th57 (ups_full S.toRelStr T.toRelStr) (WAYBEL24.def3 hTne).2.1
  apply TARSKI.th1; intro f
  rw [ups_mem hTne, (WAYBEL24.def3 hTne).2.2 f]
  constructor
  · rintro ⟨hf, hd⟩
    exact ⟨hf, (WAYBEL17.th22 hSne hTne hSL.2.2 hSC hSL.1 hSu hSSc
      hTL.2.2 hTC hTL.1 hTu hTSc hf).mpr hd⟩
  · rintro ⟨hf, hc⟩
    exact ⟨hf, (WAYBEL17.th22 hSne hTne hSL.2.2 hSC hSL.1 hSu hSSc
      hTL.2.2 hTC hTL.1 hTu hTSc hf).mp hc⟩

theorem th25 {S S9 T T9 : WAYBEL_9.TopRelStr.{u}}
    (hS : S.toRelStr = S9.toRelStr) (hT : T.toRelStr = T9.toRelStr) :
    UPS S.toRelStr T.toRelStr = UPS S9.toRelStr T9.toRelStr := by
  rw [hS, hT]

private theorem scottAug_toRelStr (L : ORDERS_2.RelStr.{u}) :
    (WAYBEL26.scottAug L).toRelStr = L := by
  cases L with
  | mk c r hr =>
    cases c
    rfl

private theorem scott_cont_inherit {S T : ORDERS_2.RelStr.{u}}
    {S' T' : WAYBEL_9.TopRelStr.{u}}
    (hS' : S'.toRelStr = S) (hT' : T'.toRelStr = T)
    (hSL : WAYBEL_0.isLATTICE S) (hSC : LATTICE3.isCompletePoset S)
    (hTL : WAYBEL_0.isLATTICE T) (hTC : LATTICE3.isCompletePoset T)
    (hSSc : WAYBEL11.isScott S') (hTSc : WAYBEL11.isScott T') :
    YELLOW_0.isSupsInheriting (YELLOW_1.powerRelStr S.carrier T) (UPS S T) := by
  subst S
  subst T
  have hSne : S'.carrier ≠ (∅ : TarskiSet.{u}) := complete_nonempty hSC
  have hTne : T'.carrier ≠ (∅ : TarskiSet.{u}) := complete_nonempty hTC
  have hSu := complete_up hSL.2.2 hSC
  have hTu := complete_up hTL.2.2 hTC
  have he : UPS S'.toRelStr T'.toRelStr = WAYBEL24.ContMaps S'.toTopStruct T' :=
    (th24 hSL hSC hSSc hTL hTC hTSc).trans
      (WAYBEL24.th38 hTne hSL.2.2 hSu hSSc hTL.2.2 hTu hTSc)
  rw [he]
  exact WAYBEL24.th35 hSne hTne hSL.2.2 hSC hSL.1 hSu hSSc
    hTL.2.2 hTC hTL.1 hTu hTSc

theorem th26 {S T : ORDERS_2.RelStr.{u}}
    (hSL : WAYBEL_0.isLATTICE S) (hSC : LATTICE3.isCompletePoset S)
    (hTL : WAYBEL_0.isLATTICE T) (hTC : LATTICE3.isCompletePoset T) :
    YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr S.carrier T) (UPS S T) ∧
      YELLOW_0.isSupsInheriting (YELLOW_1.powerRelStr S.carrier T) (UPS S T) :=
  ⟨ups_sub S T, scott_cont_inherit (scottAug_toRelStr S) (scottAug_toRelStr T)
    hSL hSC hTL hTC (WAYBEL26.scottAug_isScott S) (WAYBEL26.scottAug_isScott T)⟩

theorem th27 {S T : ORDERS_2.RelStr.{u}} {A : TarskiSet.{u}}
    (hSL : WAYBEL_0.isLATTICE S) (hSC : LATTICE3.isCompletePoset S)
    (hTL : WAYBEL_0.isLATTICE T) (hTC : LATTICE3.isCompletePoset T)
    (hA : A ⊆ (UPS S T).carrier) :
    YELLOW_0.sup A (UPS S T) = YELLOW_0.sup A (YELLOW_1.powerRelStr S.carrier T) := by
  have hPC := WAYBEL17.powerRelStr_complete (complete_nonempty hSC) (complete_nonempty hTC)
    hTL.2.2 hTC (S := S.carrier)
  have hPP : ORDERS_2.isPoset (YELLOW_1.powerRelStr S.carrier T) := power_poset hTL.2.2
  exact YELLOW_0.th68 hPC hPP.2.1 hPP.2.2 (ups_sub S T) (ups_full S T) hA
    ((th26 hSL hSC hTL hTC).2 A hA (YELLOW_0.th17 hPC hPP.2.2 A).1)

theorem reg_UPS_complete {S T : ORDERS_2.RelStr.{u}}
    (hSL : WAYBEL_0.isLATTICE S) (hSC : LATTICE3.isCompletePoset S)
    (hTL : WAYBEL_0.isLATTICE T) (hTC : LATTICE3.isCompletePoset T) :
    LATTICE3.isCompletePoset (UPS S T) := by
  have hPC := WAYBEL17.powerRelStr_complete (complete_nonempty hSC) (complete_nonempty hTC)
    hTL.2.2 hTC (S := S.carrier)
  have hPP : ORDERS_2.isPoset (YELLOW_1.powerRelStr S.carrier T) := power_poset hTL.2.2
  intro X
  let A := X ∩ (UPS S T).carrier
  have hA : A ⊆ (UPS S T).carrier := fun x hx => ((XBOOLE_0.def4 _ _ _).mp hx).2
  have hex := (YELLOW_0.th17 hPC hPP.2.2 A).1
  let s := YELLOW_0.sup A (YELLOW_1.powerRelStr S.carrier T)
  have hs : s ∈ (UPS S T).carrier := (th26 hSL hSC hTL hTC).2 A hA hex
  have hsp := YELLOW_0.def9 hex
  refine ⟨s, hs, ?_, ?_⟩
  · intro b hb hbX
    exact YELLOW_0.th60 (ups_full S T)
      (hsp.2.1 b ((ups_sub S T).1 b hb) ((XBOOLE_0.def4 _ _ _).mpr ⟨hbX, hb⟩)) hb hs
  · intro b hb hAb
    apply YELLOW_0.th60 (ups_full S T) _ hs hb
    apply hsp.2.2.1 b ((ups_sub S T).1 b hb)
    intro a _ haA
    exact YELLOW_0.th59 (ups_sub S T)
      (hAb a (hA a haA) ((XBOOLE_0.def4 _ _ _).mp haA).1)

private theorem comp_isFunctionOf {A B C f g : TarskiSet.{u}}
    (hBne : B ≠ (∅ : TarskiSet.{u})) (hCne : C ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f A B) (hg : FUNCT_2.isFunctionOf g B C) :
    FUNCT_2.isFunctionOf (RELAT_1.comp f g) A C := by
  have hfn := FUNCT_1.comp_isFunction hf.1.1 hg.1.1
  have hdomf : RELAT_1.dom f = A := FUNCT_2.functionOf_dom_eq hf hBne
  have hdomg : RELAT_1.dom g = B := FUNCT_2.functionOf_dom_eq hg hCne
  have hdom : RELAT_1.dom (RELAT_1.comp f g) = A := by
    apply TARSKI.th1; intro x
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨z, hxz⟩
      obtain ⟨y, hxy, _⟩ := (RELAT_1.def8 f g x z).mp hxz
      exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).1
    · intro hx
      have hfx : FUNCT_1.apply f x ∈ B := FUNCT_2.th5 hf hBne hx
      exact ⟨FUNCT_1.apply g (FUNCT_1.apply f x), (RELAT_1.def8 f g x _).mpr
        ⟨FUNCT_1.apply f x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdomf.symm ▸ hx, rfl⟩,
          (FUNCT_1.th1 hg.1.1.2).mpr ⟨hdomg.symm ▸ hfx, rfl⟩⟩⟩
  have hrng : RELAT_1.rng (RELAT_1.comp f g) ⊆ C := fun z hz => by
    obtain ⟨x, hxz⟩ := (RELAT_1.rng_iff _ z).mp hz
    obtain ⟨y, _, hyz⟩ := (RELAT_1.def8 f g x z).mp hxz
    exact (ZFMISC_1.th87.mp (hg.1.2 _ hyz)).2
  exact FUNCT_2.functionOf_of hfn hdom hrng

/-- WAYBEL27:def 5 — UPS(f, g), sending h to g ∘ h ∘ f. -/
noncomputable def UPSMap (_S1 S2 T1 _T2 : ORDERS_2.RelStr.{u}) (f g : TarskiSet.{u}) :
    TarskiSet.{u} :=
  lam (UPS S2 T1).carrier (fun h => RELAT_1.comp (RELAT_1.comp f h) g)

theorem def5 {S1 S2 T1 T2 : ORDERS_2.RelStr.{u}} {f g h : TarskiSet.{u}}
    (hT1ne : T1.carrier ≠ (∅ : TarskiSet.{u}))
    (hh : FUNCT_2.isFunctionOf h S2.carrier T1.carrier)
    (hhd : WAYBEL_0.isDirectedSupsPreserving S2 T1 h) :
    FUNCT_1.apply (UPSMap S1 S2 T1 T2 f g) h = RELAT_1.comp (RELAT_1.comp f h) g :=
  lam_apply ((ups_mem hT1ne).mpr ⟨hh, hhd⟩)

private theorem ups_triple {S1 S2 T1 T2 : ORDERS_2.RelStr.{u}} {f g h : TarskiSet.{u}}
    (hS1r : ORDERS_2.isReflexive S1) (hS1a : ORDERS_2.isAntisymmetric S1)
    (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u}))
    (hT1ne : T1.carrier ≠ (∅ : TarskiSet.{u})) (hT2ne : T2.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S1.carrier S2.carrier)
    (hfd : WAYBEL_0.isDirectedSupsPreserving S1 S2 f)
    (hg : FUNCT_2.isFunctionOf g T1.carrier T2.carrier)
    (hgd : WAYBEL_0.isDirectedSupsPreserving T1 T2 g)
    (hh : h ∈ (UPS S2 T1).carrier) :
    RELAT_1.comp (RELAT_1.comp f h) g ∈ (UPS S1 T2).carrier := by
  obtain ⟨hhf, hhd⟩ := (ups_mem hT1ne).mp hh
  apply (ups_mem hT2ne).mpr
  exact ⟨comp_isFunctionOf hT1ne hT2ne (comp_isFunctionOf hS2ne hT1ne hf hhf) hg,
    WAYBEL20.th28 hT1ne hT2ne hS1r hS1a (comp_isFunctionOf hS2ne hT1ne hf hhf) hg
      (WAYBEL20.th28 hS2ne hT1ne hS1r hS1a hf hhf hfd hhd) hgd⟩

theorem UPSMap_isFunctionOf {S1 S2 T1 T2 : ORDERS_2.RelStr.{u}} {f g : TarskiSet.{u}}
    (hS1r : ORDERS_2.isReflexive S1) (hS1a : ORDERS_2.isAntisymmetric S1)
    (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u}))
    (hT1ne : T1.carrier ≠ (∅ : TarskiSet.{u})) (hT2ne : T2.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S1.carrier S2.carrier)
    (hfd : WAYBEL_0.isDirectedSupsPreserving S1 S2 f)
    (hg : FUNCT_2.isFunctionOf g T1.carrier T2.carrier)
    (hgd : WAYBEL_0.isDirectedSupsPreserving T1 T2 g) :
    FUNCT_2.isFunctionOf (UPSMap S1 S2 T1 T2 f g) (UPS S2 T1).carrier (UPS S1 T2).carrier :=
  lam_isFunctionOf (fun _ hh =>
    ups_triple hS1r hS1a hS2ne hT1ne hT2ne hf hfd hg hgd hh)

theorem th28 {S1 S2 S3 T1 T2 T3 : ORDERS_2.RelStr.{u}} {f1 f2 g1 g2 : TarskiSet.{u}}
    (hS1 : ORDERS_2.isPoset S1) (hS2 : ORDERS_2.isPoset S2)
    (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u})) (hS3ne : S3.carrier ≠ (∅ : TarskiSet.{u}))
    (hT1 : ORDERS_2.isPoset T1) (hT2 : ORDERS_2.isPoset T2) (hT3 : ORDERS_2.isPoset T3)
    (hT1ne : T1.carrier ≠ (∅ : TarskiSet.{u})) (hT2ne : T2.carrier ≠ (∅ : TarskiSet.{u}))
    (hT3ne : T3.carrier ≠ (∅ : TarskiSet.{u}))
    (hf1 : FUNCT_2.isFunctionOf f1 S2.carrier S3.carrier)
    (hf1d : WAYBEL_0.isDirectedSupsPreserving S2 S3 f1)
    (hf2 : FUNCT_2.isFunctionOf f2 S1.carrier S2.carrier)
    (hf2d : WAYBEL_0.isDirectedSupsPreserving S1 S2 f2)
    (hg1 : FUNCT_2.isFunctionOf g1 T1.carrier T2.carrier)
    (hg1d : WAYBEL_0.isDirectedSupsPreserving T1 T2 g1)
    (hg2 : FUNCT_2.isFunctionOf g2 T2.carrier T3.carrier)
    (hg2d : WAYBEL_0.isDirectedSupsPreserving T2 T3 g2) :
    RELAT_1.comp (UPSMap S2 S3 T1 T2 f1 g1) (UPSMap S1 S2 T2 T3 f2 g2) =
      UPSMap S1 S3 T1 T3 (RELAT_1.comp f2 f1) (RELAT_1.comp g1 g2) := by
  have hA := UPSMap_isFunctionOf hS2.1 hS2.2.2 hS3ne hT1ne hT2ne
    hf1 hf1d hg1 hg1d
  have hB := UPSMap_isFunctionOf hS1.1 hS1.2.2 hS2ne hT2ne hT3ne
    hf2 hf2d hg2 hg2d
  have hC := UPSMap_isFunctionOf hS1.1 hS1.2.2 hS3ne hT1ne hT3ne
    (comp_isFunctionOf hS2ne hS3ne hf2 hf1)
    (WAYBEL20.th28 hS2ne hS3ne hS1.1 hS1.2.2 hf2 hf1 hf2d hf1d)
    (comp_isFunctionOf hT2ne hT3ne hg1 hg2)
    (WAYBEL20.th28 hT2ne hT3ne hT1.1 hT1.2.2 hg1 hg2 hg1d hg2d)
  have h2 := (reg_UPS (S := S2) hT2ne hT2.1 hT2.2.2).1
  have h3 := (reg_UPS (S := S1) hT3ne hT3.1 hT3.2.2).1
  apply FUNCT_2.th63 (comp_isFunctionOf h2 h3 hA hB) hC
  intro h hh
  have hh' := ups_triple hS2.1 hS2.2.2 hS3ne hT1ne hT2ne hf1 hf1d hg1 hg1d hh
  rw [FUNCT_1.th13 hA.1.1.2 hB.1.1.2 ((FUNCT_2.functionOf_dom_eq hA h2).symm ▸ hh)]
  unfold UPSMap
  rw [lam_apply hh, lam_apply hh', lam_apply hh]
  simp only [RELAT_1.th36]

private theorem id_function (X : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (RELAT_1.id X) X X :=
  FUNCT_2.functionOf_of (FUNCT_1.id_isFunction X) (RELAT_1.id_dom X)
    (fun _ h => (RELAT_1.id_rng X) ▸ h)

private theorem id_dsp (L : ORDERS_2.RelStr.{u}) :
    WAYBEL_0.isDirectedSupsPreserving L L (RELAT_1.id L.carrier) := by
  intro X hX _ _ hex
  have he : RELAT_1.image (RELAT_1.id L.carrier) X = X := by
    apply TARSKI.th1; intro y
    rw [FUNCT_1.def6 (FUNCT_1.id_isFunction L.carrier).2]
    constructor
    · rintro ⟨x, hx, hxX, rfl⟩
      rw [FUNCT_1.id_apply ((RELAT_1.id_dom L.carrier) ▸ hx)]
      exact hxX
    · intro hy
      exact ⟨y, (RELAT_1.id_dom L.carrier).symm ▸ hX y hy, hy,
        (FUNCT_1.id_apply (hX y hy)).symm⟩
  rw [he]
  exact ⟨hex, (FUNCT_1.id_apply (YELLOW_0.def9 hex).1).symm⟩

theorem th29 {S T : ORDERS_2.RelStr.{u}}
    (hSr : ORDERS_2.isReflexive S) (hSa : ORDERS_2.isAntisymmetric S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hTr : ORDERS_2.isReflexive T) (hTa : ORDERS_2.isAntisymmetric T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    UPSMap S S T T (RELAT_1.id S.carrier) (RELAT_1.id T.carrier) =
      RELAT_1.id (UPS S T).carrier := by
  have hU := UPSMap_isFunctionOf hSr hSa hSne hTne hTne
    (id_function S.carrier) (id_dsp S) (id_function T.carrier) (id_dsp T)
  have hUne := (reg_UPS (S := S) hTne hTr hTa).1
  apply FUNCT_2.th63 hU (id_function _)
  intro h hh
  rw [FUNCT_1.id_apply hh]
  unfold UPSMap
  rw [lam_apply hh]
  have hf := ((ups_mem hTne).mp hh).1
  have hc1 := comp_isFunctionOf hSne hTne (id_function S.carrier) hf
  have hc2 := comp_isFunctionOf hTne hTne hc1 (id_function T.carrier)
  apply FUNCT_2.th63 hc2 hf
  intro x hx
  have hxd := (FUNCT_2.functionOf_dom_eq hf hTne).symm ▸ hx
  have hxi := (RELAT_1.id_dom S.carrier).symm ▸ hx
  rw [FUNCT_1.th13 hc1.1.1.2 (FUNCT_1.id_isFunction T.carrier).2
      ((FUNCT_2.functionOf_dom_eq hc1 hTne).symm ▸ hx),
    FUNCT_1.th13 (FUNCT_1.id_isFunction S.carrier).2 hf.1.1.2 hxi,
    FUNCT_1.id_apply hx, FUNCT_1.id_apply (FUNCT_2.th5 hf hTne hx)]

private theorem ups_sup_pointwise {S T : ORDERS_2.RelStr.{u}} {A s : TarskiSet.{u}}
    (hSL : WAYBEL_0.isLATTICE S) (hSC : LATTICE3.isCompletePoset S)
    (hTL : WAYBEL_0.isLATTICE T) (hTC : LATTICE3.isCompletePoset T)
    (hA : A ⊆ (UPS S T).carrier) (hs : s ∈ S.carrier) :
    FUNCT_1.apply (YELLOW_0.sup A (UPS S T)) s = YELLOW_0.sup (CARD_3.pi A s) T := by
  have hUC := reg_UPS_complete hSL hSC hTL hTC
  have hUP : ORDERS_2.isPoset (UPS S T) := ups_poset hTL.2.2
  have hsup := YELLOW_0.def9 (YELLOW_0.th17 hUC hUP.2.2 A).1
  have hpi := YELLOW_0.def9 (YELLOW_0.th17 hTC hTL.2.2.2.2 (CARD_3.pi A s)).1
  let q := lam S.carrier (fun x => YELLOW_0.sup (CARD_3.pi A x) T)
  have hqP : q ∈ (YELLOW_1.powerRelStr S.carrier T).carrier := by
    apply power_mem.mpr
    have hs' := lam_spec S.carrier (fun x => YELLOW_0.sup (CARD_3.pi A x) T)
    refine funcs_iff.mpr ⟨hs'.1, hs'.2.1, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hs'.1.2).mp hy
    have hxS : x ∈ S.carrier := hs'.2.1 ▸ hx
    rw [hs'.2.2 x hxS]
    exact (YELLOW_0.def9 (YELLOW_0.th17 hTC hTL.2.2.2.2 _).1).1
  have hPC := WAYBEL17.powerRelStr_complete (complete_nonempty hSC) (complete_nonempty hTC)
    hTL.2.2 hTC (S := S.carrier)
  have hPP : ORDERS_2.isPoset (YELLOW_1.powerRelStr S.carrier T) := power_poset hTL.2.2
  have hps := YELLOW_0.def9 (YELLOW_0.th17 hPC hPP.2.2 A).1
  apply hTL.2.2.2.2 _ _
    (def_UPS_apply_redef hsup.1 hs)
    (YELLOW_0.def9 (YELLOW_0.th17 hTC hTL.2.2.2.2 _).1).1
  · have hle : ORDERS_2.le (YELLOW_1.powerRelStr S.carrier T)
        (YELLOW_0.sup A (YELLOW_1.powerRelStr S.carrier T)) q := by
      apply hps.2.2.1 q hqP
      intro f hfP hfA
      apply (power_le hfP hqP).mpr
      intro x hx
      rw [lam_apply hx]
      exact (YELLOW_0.def9 (YELLOW_0.th17 hTC hTL.2.2.2.2 _).1).2.1 _
        (def_power_apply_redef hfP hx)
        ((CARD_3.def6 _ _ _).mpr ⟨f, (funcs_iff.mp (power_mem.mp hfP)).1, hfA, rfl⟩)
    rw [← th27 hSL hSC hTL hTC hA] at hle
    have := (power_le ((ups_sub S T).1 _ hsup.1) hqP).mp hle s hs
    rwa [lam_apply hs] at this
  · apply hpi.2.2.1 _ (def_UPS_apply_redef hsup.1 hs)
    intro y _ hy
    obtain ⟨f, _, hfA, rfl⟩ := (CARD_3.def6 _ _ _).mp hy
    exact (th23 (hA f hfA) hsup.1).mp (hsup.2.1 f (hA f hfA) hfA) s hs

private theorem triple_eval {S1 S2 T1 T2 : ORDERS_2.RelStr.{u}} {f g h x : TarskiSet.{u}}
    (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u}))
    (hT1ne : T1.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S1.carrier S2.carrier)
    (hh : FUNCT_2.isFunctionOf h S2.carrier T1.carrier)
    (hg : FUNCT_2.isFunctionOf g T1.carrier T2.carrier)
    (hx : x ∈ S1.carrier) :
    FUNCT_1.apply (RELAT_1.comp (RELAT_1.comp f h) g) x =
      FUNCT_1.apply g (FUNCT_1.apply h (FUNCT_1.apply f x)) := by
  have hc := comp_isFunctionOf hS2ne hT1ne hf hh
  rw [FUNCT_1.th13 hc.1.1.2 hg.1.1.2 ((FUNCT_2.functionOf_dom_eq hc hT1ne).symm ▸ hx),
    FUNCT_1.th13 hf.1.1.2 hh.1.1.2 ((FUNCT_2.functionOf_dom_eq hf hS2ne).symm ▸ hx)]

theorem th30 {S1 S2 T1 T2 : ORDERS_2.RelStr.{u}} {f g : TarskiSet.{u}}
    (hS1L : WAYBEL_0.isLATTICE S1) (hS1C : LATTICE3.isCompletePoset S1)
    (hS2L : WAYBEL_0.isLATTICE S2) (hS2C : LATTICE3.isCompletePoset S2)
    (hT1L : WAYBEL_0.isLATTICE T1) (hT1C : LATTICE3.isCompletePoset T1)
    (hT2L : WAYBEL_0.isLATTICE T2) (hT2C : LATTICE3.isCompletePoset T2)
    (hf : FUNCT_2.isFunctionOf f S1.carrier S2.carrier)
    (hfd : WAYBEL_0.isDirectedSupsPreserving S1 S2 f)
    (hg : FUNCT_2.isFunctionOf g T1.carrier T2.carrier)
    (hgd : WAYBEL_0.isDirectedSupsPreserving T1 T2 g) :
    WAYBEL_0.isDirectedSupsPreserving (UPS S2 T1) (UPS S1 T2) (UPSMap S1 S2 T1 T2 f g) := by
  intro A hA hAne hAdir _
  have hS2ne := complete_nonempty hS2C
  have hT1ne := complete_nonempty hT1C
  have hT2ne := complete_nonempty hT2C
  let F := UPSMap S1 S2 T1 T2 f g
  have hF : FUNCT_2.isFunctionOf F (UPS S2 T1).carrier (UPS S1 T2).carrier :=
    UPSMap_isFunctionOf hS1L.2.2.1 hS1L.2.2.2.2 hS2ne hT1ne hT2ne hf hfd hg hgd
  have hU2ne := (reg_UPS (S := S1) hT2ne hT2L.2.2.1 hT2L.2.2.2.2).1
  have hFd := FUNCT_2.functionOf_dom_eq hF hU2ne
  let B := RELAT_1.image F A
  have hB : B ⊆ (UPS S1 T2).carrier := by
    intro b hb
    obtain ⟨a, _, ha, rfl⟩ := (FUNCT_1.def6 hF.1.1.2).mp hb
    exact FUNCT_2.th5 hF hU2ne (hA a ha)
  have hC1 := reg_UPS_complete hS2L hS2C hT1L hT1C
  have hC2 := reg_UPS_complete hS1L hS1C hT2L hT2C
  have hP1 : ORDERS_2.isPoset (UPS S2 T1) := ups_poset hT1L.2.2
  have hP2 : ORDERS_2.isPoset (UPS S1 T2) := ups_poset hT2L.2.2
  have hexB := (YELLOW_0.th17 hC2 hP2.2.2 B).1
  refine ⟨hexB, ?_⟩
  let a := YELLOW_0.sup A (UPS S2 T1)
  have ha : a ∈ (UPS S2 T1).carrier := (YELLOW_0.def9 (YELLOW_0.th17 hC1 hP1.2.2 A).1).1
  have hFa : FUNCT_1.apply F a ∈ (UPS S1 T2).carrier := FUNCT_2.th5 hF hU2ne ha
  have hb : YELLOW_0.sup B (UPS S1 T2) ∈ (UPS S1 T2).carrier := (YELLOW_0.def9 hexB).1
  apply FUNCT_2.th63 ((ups_mem hT2ne).mp hb).1 ((ups_mem hT2ne).mp hFa).1
  intro x hx
  have hfx : FUNCT_1.apply f x ∈ S2.carrier := FUNCT_2.th5 hf hS2ne hx
  rw [ups_sup_pointwise hS1L hS1C hT2L hT2C hB hx]
  change YELLOW_0.sup (CARD_3.pi B x) T2 =
    FUNCT_1.apply (FUNCT_1.apply (UPSMap S1 S2 T1 T2 f g) a) x
  unfold UPSMap
  rw [lam_apply ha, triple_eval hS2ne hT1ne hf ((ups_mem hT1ne).mp ha).1 hg hx,
    ups_sup_pointwise hS2L hS2C hT1L hT1C hA hfx]
  let D := CARD_3.pi A (FUNCT_1.apply f x)
  have hD : D ⊆ T1.carrier := by
    intro y hy
    obtain ⟨k, _, hk, rfl⟩ := (CARD_3.def6 _ _ _).mp hy
    exact def_UPS_apply_redef (hA k hk) hfx
  have hDne : D ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨k, hk⟩ := XBOOLE_0.th7 hAne
    exact mem_ne ((CARD_3.def6 _ _ _).mpr
      ⟨k, ((ups_mem hT1ne).mp (hA k hk)).1.1.1, hk, rfl⟩)
  have hDdir : WAYBEL_0.isDirected T1 D := by
    intro y z _ _ hy hz
    obtain ⟨k, _, hk, rfl⟩ := (CARD_3.def6 _ _ _).mp hy
    obtain ⟨l, _, hl, rfl⟩ := (CARD_3.def6 _ _ _).mp hz
    obtain ⟨m, hm, hmA, hkm, hlm⟩ := hAdir k l (hA k hk) (hA l hl) hk hl
    have hmv := def_UPS_apply_redef hm hfx
    exact ⟨FUNCT_1.apply m (FUNCT_1.apply f x), hmv,
      (CARD_3.def6 _ _ _).mpr ⟨m, ((ups_mem hT1ne).mp hm).1.1.1, hmA, rfl⟩,
      (th23 (hA k hk) hm).mp hkm _ hfx, (th23 (hA l hl) hm).mp hlm _ hfx⟩
  have heq : CARD_3.pi B x = RELAT_1.image g D := by
    apply TARSKI.th1; intro y
    constructor
    · intro hy
      obtain ⟨k, _, hk, rfl⟩ := (CARD_3.def6 _ _ _).mp hy
      obtain ⟨m, _, hm, rfl⟩ := (FUNCT_1.def6 hF.1.1.2).mp hk
      have hmf := ((ups_mem hT1ne).mp (hA m hm)).1
      have hv := def_UPS_apply_redef (hA m hm) hfx
      apply (FUNCT_1.def6 hg.1.1.2).mpr
      refine ⟨FUNCT_1.apply m (FUNCT_1.apply f x),
        (FUNCT_2.functionOf_dom_eq hg hT2ne).symm ▸ hv,
        (CARD_3.def6 _ _ _).mpr ⟨m, hmf.1.1, hm, rfl⟩, ?_⟩
      change FUNCT_1.apply (FUNCT_1.apply (lam _ _) m) x = _
      rw [lam_apply (hA m hm)]
      exact triple_eval hS2ne hT1ne hf hmf hg hx
    · intro hy
      obtain ⟨z, _, hz, rfl⟩ := (FUNCT_1.def6 hg.1.1.2).mp hy
      obtain ⟨m, _, hm, rfl⟩ := (CARD_3.def6 _ _ _).mp hz
      have hFm := FUNCT_2.th5 hF hU2ne (hA m hm)
      refine (CARD_3.def6 _ _ _).mpr ⟨FUNCT_1.apply F m, ((ups_mem hT2ne).mp hFm).1.1.1,
        image_apply hF.1.1 (hFd.symm ▸ hA m hm) hm, ?_⟩
      change _ = FUNCT_1.apply (FUNCT_1.apply (lam _ _) m) x
      rw [lam_apply (hA m hm)]
      exact (triple_eval hS2ne hT1ne hf ((ups_mem hT1ne).mp (hA m hm)).1 hg hx).symm
  rw [heq]
  exact (hgd D hD hDne hDdir (YELLOW_0.th17 hT1C hT1L.2.2.2.2 D).1).2

private theorem bool_poset (X : TarskiSet.{u}) : ORDERS_2.isPoset (YELLOW_1.BoolePoset X) :=
  ⟨fun _ ha => (YELLOW_1.th2 ha ha).mpr (fun _ h => h),
   fun _ _ _ ha hb hc hab hbc => (YELLOW_1.th2 ha hc).mpr
     (fun z hz => (YELLOW_1.th2 hb hc).mp hbc z ((YELLOW_1.th2 ha hb).mp hab z hz)),
   fun _ _ ha hb hab hba => TARSKI.th1 fun z =>
     ⟨(YELLOW_1.th2 ha hb).mp hab z, (YELLOW_1.th2 hb ha).mp hba z⟩⟩

private theorem bool_lattice (X : TarskiSet.{u}) : WAYBEL_0.isLATTICE (YELLOW_1.BoolePoset X) :=
  WAYBEL26.complete_isLATTICE
    (mem_ne ((ZFMISC_1.def1 X (∅ : TarskiSet.{u})).mpr
      (fun z hz => False.elim (not_mem_empty z hz))))
    (bool_poset X) (YELLOW_1.BoolePoset_complete X)

private theorem omega_sierpinski_eq :
    WAYBEL25.Omega WAYBEL18.Sierpinski_Space.{u} =
      WAYBEL26.scottAug (YELLOW_1.BoolePoset WAYBEL18.one1.{u}) := by
  let B := YELLOW_1.BoolePoset WAYBEL18.one1.{u}
  let S := WAYBEL26.scottAug B
  have htop : S.topology = WAYBEL18.Sierpinski_Space.{u}.topology :=
    WAYBEL18.th12 (scottAug_toRelStr B) (WAYBEL26.scottAug_isScott B)
  have hcar : S.carrier = WAYBEL18.Sierpinski_Space.{u}.carrier := by
    have h := WAYBEL26.th4.{u}
    exact (congrArg (fun R : ORDERS_2.RelStr.{u} => R.carrier) h).symm
  have he : S.toTopStruct = WAYBEL18.Sierpinski_Space.{u} := by
    cases h1 : S.toTopStruct with | mk a1 at1 af1 =>
    cases h2 : WAYBEL18.Sierpinski_Space.{u} with | mk b1 bt1 bf1 =>
    cases a1; cases b1; rw [h1, h2] at hcar htop
    simp only at hcar htop; subst hcar; subst htop; rfl
  rw [← he]
  exact WAYBEL25.th15 (S := S) ((scottAug_toRelStr B).symm ▸ bool_poset _)
    ((scottAug_toRelStr B).symm ▸ YELLOW_1.BoolePoset_complete _)
    (WAYBEL26.scottAug_isScott B)

theorem th31 : WAYBEL11.isScott (WAYBEL25.Omega WAYBEL18.Sierpinski_Space.{u}) := by
  rw [omega_sierpinski_eq]
  exact WAYBEL26.scottAug_isScott _

/-- WAYBEL27:32 — continuous maps into Sierpinski space are directed-suprema-preserving maps. -/
theorem th32 {S : WAYBEL_9.TopRelStr.{u}}
    (hSL : WAYBEL_0.isLATTICE S.toRelStr) (hSC : LATTICE3.isCompletePoset S.toRelStr)
    (hSSc : WAYBEL11.isScott S) :
    WAYBEL26.oContMaps S.toTopStruct WAYBEL18.Sierpinski_Space.{u} =
      UPS S.toRelStr (YELLOW_1.BoolePoset WAYBEL18.one1.{u}) := by
  let T := WAYBEL25.Omega WAYBEL18.Sierpinski_Space.{u}
  have hT : T.toRelStr = YELLOW_1.BoolePoset WAYBEL18.one1.{u} := WAYBEL26.th4
  have hTne : T.carrier ≠ (∅ : TarskiSet.{u}) := WAYBEL18.Sierpinski_Space_nonempty
  have hTL : WAYBEL_0.isLATTICE T.toRelStr := hT.symm ▸ bool_lattice _
  have hTC : LATTICE3.isCompletePoset T.toRelStr := hT.symm ▸ YELLOW_1.BoolePoset_complete _
  rw [← hT, th24 hSL hSC hSSc hTL hTC th31,
    WAYBEL24.th38 hTne hSL.2.2 (complete_up hSL.2.2 hSC) hSSc
      hTL.2.2 (complete_up hTL.2.2 hTC) th31]
  rfl

private theorem ups_scott_sierpinski {S : ORDERS_2.RelStr.{u}}
    {S' : WAYBEL_9.TopRelStr.{u}} (hS' : S'.toRelStr = S)
    (hSL : WAYBEL_0.isLATTICE S) (hSC : LATTICE3.isCompletePoset S)
    (hSSc : WAYBEL11.isScott S') :
    WAYBEL26.oContMaps S'.toTopStruct WAYBEL18.Sierpinski_Space.{u} =
      UPS S (YELLOW_1.BoolePoset WAYBEL18.one1.{u}) := by
  subst S
  exact th32 hSL hSC hSSc

theorem th33 {S : ORDERS_2.RelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf S.carrier))
    (hSL : WAYBEL_0.isLATTICE S) (hSC : LATTICE3.isCompletePoset S) :
    ∃ F, FUNCT_2.isFunctionOf F
        (UPS S (YELLOW_1.BoolePoset WAYBEL18.one1.{u})).carrier
        (YELLOW_1.InclPoset (WAYBEL11.sigma S)).carrier ∧
      WAYBEL_0.isIsomorphic (UPS S (YELLOW_1.BoolePoset WAYBEL18.one1.{u}))
        (YELLOW_1.InclPoset (WAYBEL11.sigma S)) F ∧
      ∀ f, FUNCT_2.isFunctionOf f S.carrier (YELLOW_1.BoolePoset WAYBEL18.one1.{u}).carrier →
        WAYBEL_0.isDirectedSupsPreserving S (YELLOW_1.BoolePoset WAYBEL18.one1.{u}) f →
        FUNCT_1.apply F f = RELAT_1.invimage f (TARSKI.singleton FUNCT_3.one) := by
  let S' := WAYBEL26.scottAug S
  let B := YELLOW_1.BoolePoset WAYBEL18.one1.{u}
  let U := UPS S B
  let I := YELLOW_1.InclPoset (WAYBEL11.sigma S)
  have hSne := complete_nonempty hSC
  have hBne : B.carrier ≠ (∅ : TarskiSet.{u}) := complete_nonempty (YELLOW_1.BoolePoset_complete _)
  have hsig : S'.topology = WAYBEL11.sigma S :=
    YELLOW_9.th51 hEx hSne hSL.2.2 hSC (scottAug_toRelStr S) (WAYBEL26.scottAug_isScott S)
  have htop : PRE_TOPC.isTopSpace S'.toTopStruct := WAYBEL11.th16 (T := S)
  have hU : WAYBEL26.oContMaps S'.toTopStruct WAYBEL18.Sierpinski_Space.{u} = U :=
    ups_scott_sierpinski (scottAug_toRelStr S) hSL hSC (WAYBEL26.scottAug_isScott S)
  obtain ⟨G, hG, hGiso, hGval⟩ := WAYBEL26.th5 htop
  rw [hU, hsig] at hG
  rw [hU, hsig] at hGiso
  have hIne : I.carrier ≠ (∅ : TarskiSet.{u}) := by
    change WAYBEL11.sigma S ≠ _
    rw [← hsig]
    exact mem_ne htop.1

  have hUne : U.carrier ≠ (∅ : TarskiSet.{u}) :=
    (reg_UPS hBne (bool_poset _).1 (bool_poset _).2.2).1
  obtain ⟨hGinj, hGrng, hGord⟩ := (WAYBEL_0.th66 (S := I) (T := U) hIne hUne hG).mp hGiso
  let F := lam U.carrier (fun f => RELAT_1.invimage f (TARSKI.singleton FUNCT_3.one))
  have hGd := FUNCT_2.functionOf_dom_eq hG hUne
  have hpre : ∀ V, V ∈ I.carrier →
      FUNCT_1.apply F (FUNCT_1.apply G V) = V := by
    intro V hV
    have hVo : V ∈ S'.topology := hsig.symm ▸ hV
    have hVS : V ⊆ S.carrier := (ZFMISC_1.def1 _ _).mp (S'.topology_family V hVo)
    rw [lam_apply (FUNCT_2.th5 hG hUne hV), hGval V hVS hVo]
    exact (th13 hVS).1
  have hsurj : ∀ f, f ∈ U.carrier → ∃ V, V ∈ I.carrier ∧ f = FUNCT_1.apply G V := by
    intro f hf
    have hr : f ∈ RELAT_1.rng G := hGrng.symm ▸ hf
    obtain ⟨V, hV, he⟩ := (FUNCT_1.def3 hG.1.1.2).mp hr
    exact ⟨V, hGd ▸ hV, he⟩
  have hF : FUNCT_2.isFunctionOf F U.carrier I.carrier := by
    apply lam_isFunctionOf
    intro f hf
    obtain ⟨V, hV, rfl⟩ := hsurj f hf
    rw [← lam_apply (A := U.carrier)
      (F := fun f => RELAT_1.invimage f (TARSKI.singleton FUNCT_3.one)) hf, hpre V hV]
    exact hV
  have hFinj : FUNCT_1.isOneToOne F := by
    intro f g hf hg he
    have hd := FUNCT_2.functionOf_dom_eq hF hIne
    rw [hd] at hf hg
    obtain ⟨V, hV, rfl⟩ := hsurj f hf
    obtain ⟨W, hW, rfl⟩ := hsurj g hg
    rw [hpre V hV, hpre W hW] at he
    rw [he]
  have hFrng : RELAT_1.rng F = I.carrier := by
    apply TARSKI.th1; intro V
    constructor
    · intro hV
      obtain ⟨f, hf⟩ := (RELAT_1.rng_iff _ _).mp hV
      exact (ZFMISC_1.th87.mp (hF.1.2 _ hf)).2
    · intro hV
      have hGV := FUNCT_2.th5 hG hUne hV
      apply (FUNCT_1.def3 hF.1.1.2).mpr
      exact ⟨FUNCT_1.apply G V, (FUNCT_2.functionOf_dom_eq hF hIne).symm ▸ hGV,
        (hpre V hV).symm⟩
  have hFord : ∀ f g, f ∈ U.carrier → g ∈ U.carrier →
      (ORDERS_2.le U f g ↔ ORDERS_2.le I (FUNCT_1.apply F f) (FUNCT_1.apply F g)) := by
    intro f g hf hg
    obtain ⟨V, hV, rfl⟩ := hsurj f hf
    obtain ⟨W, hW, rfl⟩ := hsurj g hg
    rw [hpre V hV, hpre W hW]
    exact (hGord V W hV hW).symm
  refine ⟨F, hF, (WAYBEL_0.th66 (S := U) (T := I) hUne hIne hF).mpr
    ⟨hFinj, hFrng, hFord⟩, ?_⟩
  intro f hf hfd
  exact lam_apply ((ups_mem hBne).mpr ⟨hf, hfd⟩)

theorem th34 {S : ORDERS_2.RelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf S.carrier))
    (hSL : WAYBEL_0.isLATTICE S) (hSC : LATTICE3.isCompletePoset S) :
    WAYBEL_1.areIsomorphic (UPS S (YELLOW_1.BoolePoset WAYBEL18.one1.{u}))
      (YELLOW_1.InclPoset (WAYBEL11.sigma S)) := by
  obtain ⟨F, hF, hiso, _⟩ := th33 hEx hSL hSC
  exact ⟨F, hF, hiso⟩


private theorem iso_dsp {S T : ORDERS_2.RelStr.{u}} {f : TarskiSet.{u}}
    (hS : ORDERS_2.isPoset S) (hT : ORDERS_2.isPoset T)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hiso : WAYBEL_0.isIsomorphic S T f) :
    WAYBEL_0.isDirectedSupsPreserving S T f :=
  fun X hX _ _ => (WAYBEL13.th20 hSne hTne hS.2.2 hT.2.2 hf hiso).2 X hX

private theorem iso_inverse {S T : ORDERS_2.RelStr.{u}} {f : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hiso : WAYBEL_0.isIsomorphic S T f) :
    FUNCT_2.isFunctionOf (FUNCT_1.inv f) T.carrier S.carrier ∧
      WAYBEL_0.isIsomorphic T S (FUNCT_1.inv f) ∧
      (∀ x, x ∈ S.carrier → FUNCT_1.apply (FUNCT_1.inv f) (FUNCT_1.apply f x) = x) ∧
      (∀ y, y ∈ T.carrier → FUNCT_1.apply f (FUNCT_1.apply (FUNCT_1.inv f) y) = y) := by
  obtain ⟨hinj, hrng, _⟩ := (WAYBEL_0.th66 hSne hTne hf).mp hiso
  have hi := WAYBEL_0.th68 hSne hTne hf hiso
  have hif : FUNCT_2.isFunctionOf (FUNCT_1.inv f) T.carrier S.carrier := by
    have hinv := FUNCT_1.inv_isFunction hf.1.1 hinj
    apply FUNCT_2.functionOf_of hinv
    · exact (FUNCT_1.th33 hinj).1.symm.trans hrng
    · rw [(FUNCT_1.th33 hinj).2.symm]
      intro z hz
      exact (FUNCT_2.functionOf_dom_eq hf hTne) ▸ hz
  refine ⟨hif, hi, ?_, ?_⟩
  · intro x hx
    exact (FUNCT_1.th34 hf.1.1 hinj ((FUNCT_2.functionOf_dom_eq hf hTne).symm ▸ hx)).1
  · intro y hy
    have hyr : y ∈ RELAT_1.rng f := hrng.symm ▸ hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp hyr
    rw [(FUNCT_1.th34 hf.1.1 hinj hx).1]

theorem th35 {S1 S2 T1 T2 : ORDERS_2.RelStr.{u}} {f g : TarskiSet.{u}}
    (hS1L : WAYBEL_0.isLATTICE S1) (hS1C : LATTICE3.isCompletePoset S1)
    (hS2L : WAYBEL_0.isLATTICE S2) (hS2C : LATTICE3.isCompletePoset S2)
    (hT1L : WAYBEL_0.isLATTICE T1) (hT1C : LATTICE3.isCompletePoset T1)
    (hT2L : WAYBEL_0.isLATTICE T2) (hT2C : LATTICE3.isCompletePoset T2)
    (hf : FUNCT_2.isFunctionOf f S1.carrier S2.carrier)
    (hg : FUNCT_2.isFunctionOf g T1.carrier T2.carrier)
    (hfi : WAYBEL_0.isIsomorphic S1 S2 f) (hgi : WAYBEL_0.isIsomorphic T1 T2 g) :
    WAYBEL_0.isIsomorphic (UPS S2 T1) (UPS S1 T2) (UPSMap S1 S2 T1 T2 f g) := by
  have n1 := complete_nonempty hS1C
  have n2 := complete_nonempty hS2C
  have m1 := complete_nonempty hT1C
  have m2 := complete_nonempty hT2C
  obtain ⟨hfi', hfis, hfl, hfr⟩ := iso_inverse n1 n2 hf hfi
  obtain ⟨hgi', hgis, hgl, hgr⟩ := iso_inverse m1 m2 hg hgi
  have hfd := iso_dsp hS1L.2.2 hS2L.2.2 n1 n2 hf hfi
  have hgd := iso_dsp hT1L.2.2 hT2L.2.2 m1 m2 hg hgi
  have hfid := iso_dsp hS2L.2.2 hS1L.2.2 n2 n1 hfi' hfis
  have hgid := iso_dsp hT2L.2.2 hT1L.2.2 m2 m1 hgi' hgis
  let F := UPSMap S1 S2 T1 T2 f g
  let G := UPSMap S2 S1 T2 T1 (FUNCT_1.inv f) (FUNCT_1.inv g)
  have hF : FUNCT_2.isFunctionOf F (UPS S2 T1).carrier (UPS S1 T2).carrier :=
    UPSMap_isFunctionOf hS1L.2.2.1 hS1L.2.2.2.2 n2 m1 m2 hf hfd hg hgd
  have hG : FUNCT_2.isFunctionOf G (UPS S1 T2).carrier (UPS S2 T1).carrier :=
    UPSMap_isFunctionOf hS2L.2.2.1 hS2L.2.2.2.2 n1 m2 m1 hfi' hfid hgi' hgid
  have u1 := (reg_UPS (S := S2) m1 hT1L.2.2.1 hT1L.2.2.2.2).1
  have u2 := (reg_UPS (S := S1) m2 hT2L.2.2.1 hT2L.2.2.2.2).1
  have hGF : ∀ h, h ∈ (UPS S2 T1).carrier → FUNCT_1.apply G (FUNCT_1.apply F h) = h := by
    intro h hh
    have hFh := FUNCT_2.th5 hF u2 hh
    apply FUNCT_2.th63 ((ups_mem m1).mp (FUNCT_2.th5 hG u1 hFh)).1 ((ups_mem m1).mp hh).1
    intro y hy
    dsimp only [G, F, UPSMap]
    erw [lam_apply hFh]
    rw [show FUNCT_1.apply F h =
        RELAT_1.comp (RELAT_1.comp f h) g from lam_apply hh]
    rw [triple_eval n1 m2 hfi' (comp_isFunctionOf m1 m2
        (comp_isFunctionOf n2 m1 hf ((ups_mem m1).mp hh).1) hg) hgi' hy,
      triple_eval n2 m1 hf ((ups_mem m1).mp hh).1 hg (FUNCT_2.th5 hfi' n1 hy),
      hfr y hy, hgl]
    exact def_UPS_apply_redef hh hy
  have hFG : ∀ k, k ∈ (UPS S1 T2).carrier → FUNCT_1.apply F (FUNCT_1.apply G k) = k := by
    intro k hk
    have hGk := FUNCT_2.th5 hG u1 hk
    apply FUNCT_2.th63 ((ups_mem m2).mp (FUNCT_2.th5 hF u2 hGk)).1 ((ups_mem m2).mp hk).1
    intro x hx
    dsimp only [G, F, UPSMap]
    erw [lam_apply hGk]
    rw [show FUNCT_1.apply G k =
        RELAT_1.comp (RELAT_1.comp (FUNCT_1.inv f) k) (FUNCT_1.inv g) from lam_apply hk]
    rw [triple_eval n2 m1 hf (comp_isFunctionOf m2 m1
        (comp_isFunctionOf n1 m2 hfi' ((ups_mem m2).mp hk).1) hgi') hg hx,
      triple_eval n1 m2 hfi' ((ups_mem m2).mp hk).1 hgi' (FUNCT_2.th5 hf n2 hx),
      hfl x hx, hgr]
    exact def_UPS_apply_redef hk hx
  have hmon : ∀ {A1 A2 B1 B2 : ORDERS_2.RelStr.{u}} {p q : TarskiSet.{u}},
      ORDERS_2.isPoset A1 → A2.carrier ≠ (∅ : TarskiSet.{u}) →
      B1.carrier ≠ (∅ : TarskiSet.{u}) → B2.carrier ≠ (∅ : TarskiSet.{u}) →
      FUNCT_2.isFunctionOf p A1.carrier A2.carrier →
      WAYBEL_0.isDirectedSupsPreserving A1 A2 p →
      FUNCT_2.isFunctionOf q B1.carrier B2.carrier →
      WAYBEL_0.isDirectedSupsPreserving B1 B2 q →
      ORDERS_3.isMonotone B1 B2 q →
      ORDERS_3.isMonotone (UPS A2 B1) (UPS A1 B2) (UPSMap A1 A2 B1 B2 p q) := by
    intro A1 A2 B1 B2 p q hA1 a2 b1 b2 hp hpd hq hqd hqm
    have hM := UPSMap_isFunctionOf hA1.1 hA1.2.2 a2 b1 b2 hp hpd hq hqd
    intro h k hh hk hhk
    have hne : (UPS A1 B2).carrier ≠ (∅ : TarskiSet.{u}) :=
      mem_ne (ups_triple hA1.1 hA1.2.2 a2 b1 b2 hp hpd hq hqd hh)
    apply (th23 (FUNCT_2.th5 hM hne hh) (FUNCT_2.th5 hM hne hk)).mpr
    intro x hx
    unfold UPSMap
    rw [lam_apply hh, lam_apply hk,
      triple_eval a2 b1 hp ((ups_mem b1).mp hh).1 hq hx,
      triple_eval a2 b1 hp ((ups_mem b1).mp hk).1 hq hx]
    have hpx := FUNCT_2.th5 hp a2 hx
    exact hqm _ _ (def_UPS_apply_redef hh hpx) (def_UPS_apply_redef hk hpx)
      ((th23 hh hk).mp hhk _ hpx)
  have hgm : ORDERS_3.isMonotone T1 T2 g := by
    rcases hgi with h | h
    · exact h.2.2.2.1
    · exact False.elim (m1 h.1)
  have hgim : ORDERS_3.isMonotone T2 T1 (FUNCT_1.inv g) := by
    rcases hgis with h | h
    · exact h.2.2.2.1
    · exact False.elim (m2 h.1)
  apply (WAYBEL_0.th66 u1 u2 hF).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro h k hh hk he
    have hd := FUNCT_2.functionOf_dom_eq hF u2
    rw [hd] at hh hk
    have := congrArg (FUNCT_1.apply G) he
    rwa [hGF h hh, hGF k hk] at this
  · apply TARSKI.th1; intro k
    constructor
    · intro hk
      obtain ⟨h, hh⟩ := (RELAT_1.rng_iff _ _).mp hk
      exact (ZFMISC_1.th87.mp (hF.1.2 _ hh)).2
    · intro hk
      apply (FUNCT_1.def3 hF.1.1.2).mpr
      exact ⟨FUNCT_1.apply G k,
        (FUNCT_2.functionOf_dom_eq hF u2).symm ▸ FUNCT_2.th5 hG u1 hk, (hFG k hk).symm⟩
  · intro h k hh hk
    constructor
    · exact hmon hS1L.2.2 n2 m1 m2 hf hfd hg hgd hgm h k hh hk
    · intro he
      have := hmon hS2L.2.2 n1 m2 m1 hfi' hfid hgi' hgid hgim _ _
        (FUNCT_2.th5 hF u2 hh) (FUNCT_2.th5 hF u2 hk) he
      change ORDERS_2.le (UPS S2 T1) (FUNCT_1.apply G (FUNCT_1.apply F h))
        (FUNCT_1.apply G (FUNCT_1.apply F k)) at this
      rwa [hGF h hh, hGF k hk] at this

theorem th36 {S1 S2 T1 T2 : ORDERS_2.RelStr.{u}}
    (hS1L : WAYBEL_0.isLATTICE S1) (hS1C : LATTICE3.isCompletePoset S1)
    (hS2L : WAYBEL_0.isLATTICE S2) (hS2C : LATTICE3.isCompletePoset S2)
    (hT1L : WAYBEL_0.isLATTICE T1) (hT1C : LATTICE3.isCompletePoset T1)
    (hT2L : WAYBEL_0.isLATTICE T2) (hT2C : LATTICE3.isCompletePoset T2)
    (hS : WAYBEL_1.areIsomorphic S1 S2) (hT : WAYBEL_1.areIsomorphic T1 T2) :
    WAYBEL_1.areIsomorphic (UPS S2 T1) (UPS S1 T2) := by
  obtain ⟨f, hf, hfi⟩ := hS
  obtain ⟨g, hg, hgi⟩ := hT
  exact ⟨UPSMap S1 S2 T1 T2 f g,
    UPSMap_isFunctionOf hS1L.2.2.1 hS1L.2.2.2.2 (complete_nonempty hS2C)
      (complete_nonempty hT1C) (complete_nonempty hT2C) hf
      (iso_dsp hS1L.2.2 hS2L.2.2 (complete_nonempty hS1C) (complete_nonempty hS2C) hf hfi)
      hg (iso_dsp hT1L.2.2 hT2L.2.2 (complete_nonempty hT1C) (complete_nonempty hT2C) hg hgi),
    th35 hS1L hS1C hS2L hS2C hT1L hT1C hT2L hT2C hf hg hfi hgi⟩


theorem th37 {S T : ORDERS_2.RelStr.{u}} {f : TarskiSet.{u}}
    (hSL : WAYBEL_0.isLATTICE S) (hSC : LATTICE3.isCompletePoset S)
    (hTL : WAYBEL_0.isLATTICE T) (hTC : LATTICE3.isCompletePoset T)
    (hf : FUNCT_2.isFunctionOf f T.carrier T.carrier)
    (hfp : WAYBEL_1.isProjection T f)
    (hfd : WAYBEL_0.isDirectedSupsPreserving T T f) :
    YELLOW_2.Image (UPS S T) (UPSMap S S T T (RELAT_1.id S.carrier) f) =
      UPS S (YELLOW_2.Image T f) := by
  let I := YELLOW_2.Image T f
  let F := UPSMap S S T T (RELAT_1.id S.carrier) f
  have nS := complete_nonempty hSC
  have nT := complete_nonempty hTC
  obtain ⟨hinh, hIL, hIC⟩ := YELLOW_2.th35 nT hTL.2.2 hTC hf hfp.1 hfd
  have nI : I.carrier ≠ (∅ : TarskiSet.{u}) := complete_nonempty hIC
  have hfdm := FUNCT_2.functionOf_dom_eq hf nT
  have hIT : I.carrier ⊆ T.carrier := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp hy
    exact FUNCT_2.th5 hf nT (hfdm ▸ hx)
  have hIs : YELLOW_0.isSubRelStr T I := (YELLOW_0.th56 hIT).1
  have hIf : YELLOW_0.isFull T I := rfl
  have hF : FUNCT_2.isFunctionOf F (UPS S T).carrier (UPS S T).carrier :=
    UPSMap_isFunctionOf hSL.2.2.1 hSL.2.2.2.2 nS nT nT
      (id_function _) (id_dsp S) hf hfd
  have nU := (reg_UPS (S := S) nT hTL.2.2.1 hTL.2.2.2.2).1
  have hFd := FUNCT_2.functionOf_dom_eq hF nU
  have hP := YELLOW16.th39 S.carrier hIs hIf
  have hIP := WAYBEL15.th1 hP.1 hP.2 (ups_sub S I) (ups_full S I)
  have hFU : RELAT_1.rng F ⊆ (UPS S T).carrier := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hF.1.1.2).mp hy
    exact FUNCT_2.th5 hF nU (hFd ▸ hx)
  have hFP := WAYBEL15.th1 (ups_sub S T) (ups_full S T)
    (YELLOW_0.th56 hFU).1 (YELLOW_0.th56 hFU).2
  have hfix : ∀ y, y ∈ I.carrier → FUNCT_1.apply f y = y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp hy
    have hc := FUNCT_1.th13 hf.1.1.2 hf.1.1.2 hx
    have hid : RELAT_1.comp f f = f := hfp.1
    rw [hid] at hc
    exact hc.symm
  have heval : ∀ h, h ∈ (UPS S T).carrier → ∀ x, x ∈ S.carrier →
      FUNCT_1.apply (FUNCT_1.apply F h) x = FUNCT_1.apply f (FUNCT_1.apply h x) := by
    intro h hh x hx
    change FUNCT_1.apply (FUNCT_1.apply (lam _ _) h) x = _
    rw [lam_apply hh, triple_eval nS nT (id_function _) ((ups_mem nT).mp hh).1 hf hx,
      FUNCT_1.id_apply hx]
  have himg : ∀ {A B : ORDERS_2.RelStr.{u}} {g X : TarskiSet.{u}},
      B.carrier ≠ (∅ : TarskiSet.{u}) → FUNCT_2.isFunctionOf g A.carrier B.carrier →
      X ⊆ A.carrier → X ≠ (∅ : TarskiSet.{u}) →
      RELAT_1.image g X ⊆ B.carrier ∧ RELAT_1.image g X ≠ (∅ : TarskiSet.{u}) := by
    intro A B g X hB hg hX hXn
    constructor
    · intro y hy
      obtain ⟨x, hx, _, rfl⟩ := (FUNCT_1.def6 hg.1.1.2).mp hy
      exact FUNCT_2.th5 hg hB ((FUNCT_2.functionOf_dom_eq hg hB) ▸ hx)
    · obtain ⟨x, hx⟩ := XBOOLE_0.th7 hXn
      exact mem_ne (image_apply hg.1.1
        ((FUNCT_2.functionOf_dom_eq hg hB).symm ▸ hX x hx) hx)
  apply YELLOW_0.th57 hFP.2 hIP.2
  apply TARSKI.th1
  intro h
  constructor
  · intro hh
    obtain ⟨a, ha, rfl⟩ := (FUNCT_1.def3 hF.1.1.2).mp hh
    have haU : a ∈ (UPS S T).carrier := hFd ▸ ha
    have hk := (ups_mem nT).mp (FUNCT_2.th5 hF nU haU)
    let k := FUNCT_1.apply F a
    have hkd := FUNCT_2.functionOf_dom_eq hk.1 nT
    have hkI : FUNCT_2.isFunctionOf k S.carrier I.carrier := by
      apply FUNCT_2.functionOf_of hk.1.1.1 hkd
      intro y hy
      obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hk.1.1.1.2).mp hy
      have hxS : x ∈ S.carrier := hkd ▸ hx
      change FUNCT_1.apply (FUNCT_1.apply F a) x ∈ I.carrier
      rw [heval a haU x hxS]
      exact apply_rng hf.1.1 (hfdm.symm ▸ def_UPS_apply_redef haU hxS)
    apply (ups_mem nI).mpr
    refine ⟨hkI, ?_⟩
    intro X hX hXn hXd hex
    have hkm := WAYBEL17.directedSupsPreserving_isMonotone hSL.2.2.1 hSL.2.2.2.2 nT hk.1 hk.2
    have hmI := th12 nI hIf hkI hkm rfl
    have hdI := YELLOW_2.th15 nI hkI hX hXd hmI
    obtain ⟨hsI, hnI⟩ := himg nI hkI hX hXn
    have heT := (YELLOW_0.th17 hTC hTL.2.2.2.2 (RELAT_1.image k X)).1
    have ht := WAYBEL_0.th7 hTL.2.2.2.1 hIs hIf hinh hsI hdI hnI heT
    exact ⟨ht.1, ht.2.trans (hk.2 X hX hXn hXd hex).2⟩
  · intro hh
    obtain ⟨hhI, hhd⟩ := (ups_mem nI).mp hh
    have hhdm := FUNCT_2.functionOf_dom_eq hhI nI
    have hhT : FUNCT_2.isFunctionOf h S.carrier T.carrier := by
      apply FUNCT_2.functionOf_of hhI.1.1 hhdm
      intro y hy
      obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hhI.1.1.2).mp hy
      exact hIT _ (FUNCT_2.th5 hhI nI (hhdm ▸ hx))
    have hhU : h ∈ (UPS S T).carrier := by
      apply (ups_mem nT).mpr
      refine ⟨hhT, ?_⟩
      intro X hX hXn hXd hex
      have hhm := WAYBEL17.directedSupsPreserving_isMonotone hSL.2.2.1 hSL.2.2.2.2 nI hhI hhd
      have hdI := YELLOW_2.th15 nI hhI hX hXd hhm
      obtain ⟨hsI, hnI⟩ := himg nI hhI hX hXn
      have heT := (YELLOW_0.th17 hTC hTL.2.2.2.2 (RELAT_1.image h X)).1
      have ht := WAYBEL_0.th7 hTL.2.2.2.1 hIs hIf hinh hsI hdI hnI heT
      exact ⟨heT, ht.2.symm.trans (hhd X hX hXn hXd hex).2⟩
    have he : FUNCT_1.apply F h = h := by
      apply FUNCT_2.th63 (FUNCT_2.th5 hF nU hhU |> fun z => ((ups_mem nT).mp z).1) hhT
      intro x hx
      rw [heval h hhU x hx]
      exact hfix _ (FUNCT_2.th5 hhI nI hx)
    change h ∈ RELAT_1.rng F
    exact (FUNCT_1.def3 hF.1.1.2).mpr ⟨h, hFd.symm ▸ hhU, he.symm⟩

private theorem to_funcs {f A B : TarskiSet.{u}} (hB : B ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f A B) : f ∈ FUNCT_2.Funcs A B := by
  refine funcs_iff.mpr ⟨hf.1.1, FUNCT_2.functionOf_dom_eq hf hB, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp hy
  exact FUNCT_2.th5 hf hB ((FUNCT_2.functionOf_dom_eq hf hB) ▸ hx)

private theorem from_funcs {f A B : TarskiSet.{u}} (hf : f ∈ FUNCT_2.Funcs A B) :
    FUNCT_2.isFunctionOf f A B :=
  let h := funcs_iff.mp hf
  FUNCT_2.functionOf_of h.1 h.2.1 h.2.2

private theorem lam_funcs {A B : TarskiSet.{u}} {F : TarskiSet.{u} → TarskiSet.{u}}
    (h : ∀ x, x ∈ A → F x ∈ B) : lam A F ∈ FUNCT_2.Funcs A B := by
  have hs := lam_spec A F
  refine funcs_iff.mpr ⟨hs.1, hs.2.1, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hs.1.2).mp hy
  have hxA : x ∈ A := hs.2.1 ▸ hx
  rw [hs.2.2 x hxA]
  exact h x hxA

private theorem sup_of_lub {L : ORDERS_2.RelStr.{u}} {X a : TarskiSet.{u}}
    (ha : ORDERS_2.isAntisymmetric L) (hA : a ∈ L.carrier)
    (hu : LATTICE3.isSetLEThan L X a)
    (hl : ∀ b, b ∈ L.carrier → LATTICE3.isSetLEThan L X b → ORDERS_2.le L a b) :
    YELLOW_0.exSupOf X L ∧ YELLOW_0.sup X L = a := by
  have hex : YELLOW_0.exSupOf X L :=
    ⟨a, hA, hu, hl, fun c hc hcu hcl => ha c a hc hA (hcl a hA hu) (hl c hc hcu)⟩
  have hs := YELLOW_0.def9 hex
  exact ⟨hex, (hs.2.2.2 a hA hu hl).symm⟩

private theorem power_sup_forward {X A i : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}}
    (hT : ORDERS_2.isPoset T) (hA : A ⊆ (YELLOW_1.powerRelStr X T).carrier)
    (hex : YELLOW_0.exSupOf A (YELLOW_1.powerRelStr X T)) (hi : i ∈ X) :
    YELLOW_0.exSupOf (CARD_3.pi A i) T ∧
      YELLOW_0.sup (CARD_3.pi A i) T =
        FUNCT_1.apply (YELLOW_0.sup A (YELLOW_1.powerRelStr X T)) i := by
  classical
  let s := YELLOW_0.sup A (YELLOW_1.powerRelStr X T)
  have hs := YELLOW_0.def9 hex
  apply sup_of_lub hT.2.2 (def_power_apply_redef hs.1 hi)
  · intro y _ hy
    obtain ⟨f, _, hfA, rfl⟩ := (CARD_3.def6 _ _ _).mp hy
    exact (power_le (hA f hfA) hs.1).mp (hs.2.1 f (hA f hfA) hfA) i hi
  · intro b hb hbu
    let q := lam X (fun j => if j = i then b else FUNCT_1.apply s j)
    have hq : q ∈ (YELLOW_1.powerRelStr X T).carrier := by
      apply power_mem.mpr
      apply lam_funcs
      intro j hj
      by_cases he : j = i
      · simpa only [he, ↓reduceIte] using hb
      · simpa only [he, ↓reduceIte] using def_power_apply_redef hs.1 hj
    have hqu : LATTICE3.isSetLEThan (YELLOW_1.powerRelStr X T) A q := by
      intro f hf hfA
      apply (power_le hf hq).mpr
      intro j hj
      change ORDERS_2.le T _ (FUNCT_1.apply (lam X _) j)
      rw [lam_apply hj]
      by_cases he : j = i
      · subst j
        simp only [↓reduceIte]
        exact hbu _ (def_power_apply_redef hf hi)
          ((CARD_3.def6 _ _ _).mpr ⟨f, (funcs_iff.mp (power_mem.mp hf)).1, hfA, rfl⟩)
      · simp only [he, ↓reduceIte]
        exact (power_le hf hs.1).mp (hs.2.1 f hf hfA) j hj
    have hle := (power_le hs.1 hq).mp (hs.2.2.1 q hq hqu) i hi
    change ORDERS_2.le T _ (FUNCT_1.apply (lam X _) i) at hle
    rw [lam_apply hi] at hle
    simpa only [↓reduceIte] using hle

private theorem power_sup_backward {X A : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}}
    (hT : ORDERS_2.isPoset T) (hA : A ⊆ (YELLOW_1.powerRelStr X T).carrier)
    (h : ∀ i, i ∈ X → YELLOW_0.exSupOf (CARD_3.pi A i) T) :
    YELLOW_0.exSupOf A (YELLOW_1.powerRelStr X T) := by
  let q := lam X (fun i => YELLOW_0.sup (CARD_3.pi A i) T)
  have hq : q ∈ (YELLOW_1.powerRelStr X T).carrier :=
    power_mem.mpr (lam_funcs (fun i hi => (YELLOW_0.def9 (h i hi)).1))
  apply (sup_of_lub (power_poset (X := X) hT).2.2 hq ?_ ?_).1
  · intro f hf hfA
    apply (power_le hf hq).mpr
    intro i hi
    change ORDERS_2.le T _ (FUNCT_1.apply (lam X _) i)
    rw [lam_apply hi]
    exact (YELLOW_0.def9 (h i hi)).2.1 _ (def_power_apply_redef hf hi)
      ((CARD_3.def6 _ _ _).mpr ⟨f, (funcs_iff.mp (power_mem.mp hf)).1, hfA, rfl⟩)
  · intro b hb hbu
    apply (power_le hq hb).mpr
    intro i hi
    change ORDERS_2.le T (FUNCT_1.apply (lam X _) i) _
    rw [lam_apply hi]
    apply (YELLOW_0.def9 (h i hi)).2.2.1 _ (def_power_apply_redef hb hi)
    intro y _ hy
    obtain ⟨f, _, hfA, rfl⟩ := (CARD_3.def6 _ _ _).mp hy
    exact (power_le (hA f hfA) hb).mp (hbu f (hA f hfA) hfA) i hi

private theorem power_nonempty {X : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}}
    (hT : T.carrier ≠ (∅ : TarskiSet.{u})) :
    (YELLOW_1.powerRelStr X T).carrier ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨y, hy⟩ := XBOOLE_0.th7 hT
  exact mem_ne (power_mem.mpr (lam_funcs (A := X) (F := fun _ => y) (fun _ _ => hy)))

private theorem into_power_funcs {M f : TarskiSet.{u}} {X Y : ORDERS_2.RelStr.{u}}
    (hY : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X.carrier (YELLOW_1.powerRelStr M Y).carrier) :
    f ∈ FUNCT_2.Funcs X.carrier (FUNCT_2.Funcs M Y.carrier) := by
  have h := funcs_iff.mp (to_funcs (power_nonempty hY) hf)
  exact funcs_iff.mpr ⟨h.1, h.2.1, fun y hy => power_mem.mp (h.2.2 y hy)⟩

/-- WAYBEL27:Lm1 — commuting a directed-suprema-preserving map into a power. -/
theorem lm1 {M f : TarskiSet.{u}} {X Y : ORDERS_2.RelStr.{u}}
    (hM : M ≠ (∅ : TarskiSet.{u})) (hX : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hY : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X.carrier (YELLOW_1.powerRelStr M Y).carrier)
    (_hfd : WAYBEL_0.isDirectedSupsPreserving X (YELLOW_1.powerRelStr M Y) f) :
    RELAT_1.rng (FUNCT_6.commute f) ⊆ FUNCT_2.Funcs X.carrier Y.carrier ∧
      RELAT_1.dom (FUNCT_6.commute f) = M := by
  have hc := funcs_iff.mp (FUNCT_6.th55 hX hM (into_power_funcs hY hf))
  exact ⟨hc.2.2, hc.2.1⟩

private theorem image_subset_codomain {A B f X : TarskiSet.{u}}
    (hB : B ≠ (∅ : TarskiSet.{u})) (hf : FUNCT_2.isFunctionOf f A B) :
    RELAT_1.image f X ⊆ B := by
  intro y hy
  obtain ⟨x, hx, _, rfl⟩ := (FUNCT_1.def6 hf.1.1.2).mp hy
  exact FUNCT_2.th5 hf hB ((FUNCT_2.functionOf_dom_eq hf hB) ▸ hx)

theorem th38 {X f i : TarskiSet.{u}} {S T : ORDERS_2.RelStr.{u}}
    (hX : X ≠ (∅ : TarskiSet.{u}))
    (hS : S.carrier ≠ (∅ : TarskiSet.{u})) (hT : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T)
    (hf : FUNCT_2.isFunctionOf f S.carrier (YELLOW_1.powerRelStr X T).carrier)
    (hfd : WAYBEL_0.isDirectedSupsPreserving S (YELLOW_1.powerRelStr X T) f)
    (hi : i ∈ X) :
    FUNCT_2.isFunctionOf (FUNCT_1.apply (FUNCT_6.commute f) i) S.carrier T.carrier ∧
      WAYBEL_0.isDirectedSupsPreserving S T (FUNCT_1.apply (FUNCT_6.commute f) i) := by
  have hff := into_power_funcs hT hf
  have hc := funcs_iff.mp (FUNCT_6.th55 hS hX hff)
  have hg : FUNCT_1.apply (FUNCT_6.commute f) i ∈ FUNCT_2.Funcs S.carrier T.carrier :=
    hc.2.2 _ (apply_rng hc.1 (hc.2.1.symm ▸ hi))
  refine ⟨from_funcs hg, ?_⟩
  intro A hA hAn hAd hex
  obtain ⟨he, hs⟩ := hfd A hA hAn hAd hex
  have hp := power_sup_forward hTP (image_subset_codomain (X := A) (power_nonempty hT) hf) he hi
  have him := th8 (A := A) hf.1.1 (funcs_iff.mp hff).2.2 hi
  rw [← him] at hp
  refine ⟨hp.1, hp.2.trans ?_⟩
  rw [hs]
  exact (FUNCT_6.th56 hS hX hff (YELLOW_0.def9 hex).1 hi rfl rfl).1.symm

theorem th39 {X f : TarskiSet.{u}} {S T : ORDERS_2.RelStr.{u}}
    (hX : X ≠ (∅ : TarskiSet.{u}))
    (hS : S.carrier ≠ (∅ : TarskiSet.{u})) (hT : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T)
    (hf : FUNCT_2.isFunctionOf f S.carrier (YELLOW_1.powerRelStr X T).carrier)
    (hfd : WAYBEL_0.isDirectedSupsPreserving S (YELLOW_1.powerRelStr X T) f) :
    FUNCT_2.isFunctionOf (FUNCT_6.commute f) X (UPS S T).carrier := by
  have hc := funcs_iff.mp (FUNCT_6.th55 hS hX (into_power_funcs hT hf))
  apply FUNCT_2.functionOf_of hc.1 hc.2.1
  intro g hg
  obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hc.1.2).mp hg
  exact (ups_mem hT).mpr (th38 hX hS hT hTP hf hfd (hc.2.1 ▸ hi))

private theorem from_commute_funcs {X f : TarskiSet.{u}} {S T : ORDERS_2.RelStr.{u}}
    (hT : T.carrier ≠ (∅ : TarskiSet.{u})) (hTP : ORDERS_2.isPoset T)
    (hf : FUNCT_2.isFunctionOf f X (UPS S T).carrier) :
    f ∈ FUNCT_2.Funcs X (FUNCT_2.Funcs S.carrier T.carrier) := by
  have h := funcs_iff.mp (to_funcs (reg_UPS (S := S) hT hTP.1 hTP.2.2).1 hf)
  exact funcs_iff.mpr ⟨h.1, h.2.1, fun y hy => th22 y (h.2.2 y hy)⟩

theorem th40 {X f : TarskiSet.{u}} {S T : ORDERS_2.RelStr.{u}}
    (hX : X ≠ (∅ : TarskiSet.{u}))
    (hS : S.carrier ≠ (∅ : TarskiSet.{u})) (hT : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T)
    (hf : FUNCT_2.isFunctionOf f X (UPS S T).carrier) :
    FUNCT_2.isFunctionOf (FUNCT_6.commute f) S.carrier (YELLOW_1.powerRelStr X T).carrier ∧
      WAYBEL_0.isDirectedSupsPreserving S (YELLOW_1.powerRelStr X T) (FUNCT_6.commute f) := by
  have hff := from_commute_funcs hT hTP hf
  have hc := FUNCT_6.th55 hX hS hff
  have hg : FUNCT_2.isFunctionOf (FUNCT_6.commute f) S.carrier
      (YELLOW_1.powerRelStr X T).carrier :=
    (power_function_iff (power_nonempty hT)).mp (power_mem.mpr (funcs_iff.mpr
      ⟨(funcs_iff.mp hc).1, (funcs_iff.mp hc).2.1,
        fun y hy => power_mem.mpr ((funcs_iff.mp hc).2.2 y hy)⟩))
  refine ⟨hg, ?_⟩
  intro A hA hAn hAd hex
  have hU := (reg_UPS (S := S) hT hTP.1 hTP.2.2).1
  have hinv := FUNCT_6.th57 hX hS hff
  have hcoord : ∀ i, i ∈ X →
      YELLOW_0.exSupOf (CARD_3.pi (RELAT_1.image (FUNCT_6.commute f) A) i) T ∧
      YELLOW_0.sup (CARD_3.pi (RELAT_1.image (FUNCT_6.commute f) A) i) T =
        FUNCT_1.apply (FUNCT_1.apply (FUNCT_6.commute f) (YELLOW_0.sup A S)) i := by
    intro i hi
    have him := th8 (A := A) (funcs_iff.mp hc).1 (funcs_iff.mp hc).2.2 hi
    rw [hinv] at him
    rw [← him]
    have hfi := (ups_mem hT).mp (FUNCT_2.th5 hf hU hi)
    obtain ⟨he, hs⟩ := hfi.2 A hA hAn hAd hex
    exact ⟨he, hs.trans (FUNCT_6.th56 hX hS hff hi (YELLOW_0.def9 hex).1 rfl rfl).1.symm⟩
  have hsub := image_subset_codomain (X := A) (power_nonempty hT) hg
  have he := power_sup_backward hTP hsub (fun i hi => (hcoord i hi).1)
  refine ⟨he, ?_⟩
  have h1 := funcs_iff.mp (power_mem.mp (YELLOW_0.def9 he).1)
  have h2 := funcs_iff.mp (power_mem.mp (FUNCT_2.th5 hg (power_nonempty hT) (YELLOW_0.def9 hex).1))
  apply FUNCT_1.th2 h1.1 h2.1 (h1.2.1.trans h2.2.1.symm)
  intro i hi
  have hiX : i ∈ X := h1.2.1 ▸ hi
  exact (power_sup_forward hTP hsub he hiX).2.symm.trans (hcoord i hiX).2

private theorem iso_of_inverse {S T : ORDERS_2.RelStr.{u}}
    {F G : TarskiSet.{u} → TarskiSet.{u}}
    (hS : S.carrier ≠ (∅ : TarskiSet.{u})) (hT : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hF : ∀ x, x ∈ S.carrier → F x ∈ T.carrier)
    (hG : ∀ y, y ∈ T.carrier → G y ∈ S.carrier)
    (hGF : ∀ x, x ∈ S.carrier → G (F x) = x)
    (hFG : ∀ y, y ∈ T.carrier → F (G y) = y)
    (hle : ∀ x y, x ∈ S.carrier → y ∈ S.carrier →
      (ORDERS_2.le S x y ↔ ORDERS_2.le T (F x) (F y))) :
    WAYBEL_0.isIsomorphic S T (lam S.carrier F) := by
  have hf := lam_isFunctionOf hF
  apply (WAYBEL_0.th66 hS hT hf).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hy he
    have hd := FUNCT_2.functionOf_dom_eq hf hT
    rw [hd] at hx hy
    rw [lam_apply hx, lam_apply hy] at he
    have := congrArg G he
    rwa [hGF x hx, hGF y hy] at this
  · apply TARSKI.th1; intro y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := (RELAT_1.rng_iff _ _).mp hy
      exact (ZFMISC_1.th87.mp (hf.1.2 _ hx)).2
    · intro hy
      apply (FUNCT_1.def3 hf.1.1.2).mpr
      refine ⟨G y, (FUNCT_2.functionOf_dom_eq hf hT).symm ▸ hG y hy, ?_⟩
      rw [lam_apply (hG y hy), hFG y hy]
  · intro x y hx hy
    rw [lam_apply hx, lam_apply hy]
    exact hle x y hx hy

theorem th41 {X : TarskiSet.{u}} {S T : ORDERS_2.RelStr.{u}}
    (hX : X ≠ (∅ : TarskiSet.{u}))
    (hS : S.carrier ≠ (∅ : TarskiSet.{u})) (hT : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T) :
    ∃ F, FUNCT_2.isFunctionOf F (UPS S (YELLOW_1.powerRelStr X T)).carrier
        (YELLOW_1.powerRelStr X (UPS S T)).carrier ∧
      isCommuting F ∧
      WAYBEL_0.isIsomorphic (UPS S (YELLOW_1.powerRelStr X T))
        (YELLOW_1.powerRelStr X (UPS S T)) F := by
  let A := UPS S (YELLOW_1.powerRelStr X T)
  let B := YELLOW_1.powerRelStr X (UPS S T)
  have hP := power_nonempty (X := X) hT
  have hPP : ORDERS_2.isPoset (YELLOW_1.powerRelStr X T) := power_poset hTP
  have hU := (reg_UPS (S := S) hT hTP.1 hTP.2.2).1
  have hA := (reg_UPS (S := S) hP hPP.1 hPP.2.2).1
  have hB : B.carrier ≠ (∅ : TarskiSet.{u}) := power_nonempty hU
  have hAf : ∀ f, f ∈ A.carrier →
      f ∈ FUNCT_2.Funcs S.carrier (FUNCT_2.Funcs X T.carrier) :=
    fun f hf => into_power_funcs hT ((ups_mem hP).mp hf).1
  have hBf : ∀ g, g ∈ B.carrier → FUNCT_2.isFunctionOf g X (UPS S T).carrier :=
    fun g hg => (power_function_iff hU).mp hg
  have hF : ∀ f, f ∈ A.carrier → FUNCT_6.commute f ∈ B.carrier := by
    intro f hf
    have h := (ups_mem hP).mp hf
    exact power_mem.mpr (to_funcs hU (th39 hX hS hT hTP h.1 h.2))
  have hG : ∀ g, g ∈ B.carrier → FUNCT_6.commute g ∈ A.carrier :=
    fun g hg => (ups_mem hP).mpr (th40 hX hS hT hTP (hBf g hg))
  refine ⟨lam A.carrier FUNCT_6.commute, lam_isFunctionOf hF, ?_, ?_⟩
  · have hd := (lam_spec A.carrier FUNCT_6.commute).2.1
    constructor
    · intro f hf
      rw [hd] at hf
      have h := funcs_iff.mp (hAf f hf)
      exact ⟨h.1, fun x hx => (funcs_iff.mp (h.2.2 _ (apply_rng h.1 hx))).1⟩
    · intro f _ hf
      exact lam_apply (hd ▸ hf)
  · apply iso_of_inverse hA hB hF hG
    · intro f hf
      exact FUNCT_6.th57 hS hX (hAf f hf)
    · intro g hg
      exact FUNCT_6.th57 hX hS (from_commute_funcs hT hTP (hBf g hg))
    · intro f g hf hg
      have hcf := hF f hf
      have hcg := hF g hg
      have heval : ∀ k, k ∈ A.carrier → ∀ s i, s ∈ S.carrier → i ∈ X →
          FUNCT_1.apply (FUNCT_1.apply (FUNCT_6.commute k) i) s =
            FUNCT_1.apply (FUNCT_1.apply k s) i :=
        fun k hk s i hs hi => (FUNCT_6.th56 hS hX (hAf k hk) hs hi rfl rfl).1
      constructor
      · intro h
        apply (power_le hcf hcg).mpr
        intro i hi
        have hfi := def_power_apply_redef hcf hi
        have hgi := def_power_apply_redef hcg hi
        apply (th23 hfi hgi).mpr
        intro s hs
        rw [heval f hf s i hs hi, heval g hg s i hs hi]
        exact (power_le (def_UPS_apply_redef hf hs) (def_UPS_apply_redef hg hs)).mp
          ((th23 hf hg).mp h s hs) i hi
      · intro h
        apply (th23 hf hg).mpr
        intro s hs
        apply (power_le (def_UPS_apply_redef hf hs) (def_UPS_apply_redef hg hs)).mpr
        intro i hi
        rw [← heval f hf s i hs hi, ← heval g hg s i hs hi]
        exact (th23 (def_power_apply_redef hcf hi) (def_power_apply_redef hcg hi)).mp
          ((power_le hcf hcg).mp h i hi) s hs

theorem th42 {X : TarskiSet.{u}} {S T : ORDERS_2.RelStr.{u}}
    (hX : X ≠ (∅ : TarskiSet.{u}))
    (hS : S.carrier ≠ (∅ : TarskiSet.{u})) (hT : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T) :
    WAYBEL_1.areIsomorphic (UPS S (YELLOW_1.powerRelStr X T))
      (YELLOW_1.powerRelStr X (UPS S T)) := by
  obtain ⟨F, hF, _, hi⟩ := th41 hX hS hT hTP
  exact ⟨F, hF, hi⟩

private theorem complete_lower {L : ORDERS_2.RelStr.{u}}
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L) :
    YELLOW_0.isLowerBounded L :=
  let h := YELLOW_0.def10 (YELLOW_0.th17 hC hP.2.2 L.carrier).2
  ⟨_, h.1, h.2.1⟩

private theorem self_iso {L : ORDERS_2.RelStr.{u}}
    (hne : L.carrier ≠ (∅ : TarskiSet.{u})) : WAYBEL_1.areIsomorphic L L :=
  WAYBEL13.th26 hne rfl

private theorem ups_lattice {S T : ORDERS_2.RelStr.{u}}
    (hSL : WAYBEL_0.isLATTICE S) (hSC : LATTICE3.isCompletePoset S)
    (hTL : WAYBEL_0.isLATTICE T) (hTC : LATTICE3.isCompletePoset T) :
    WAYBEL_0.isLATTICE (UPS S T) :=
  let hC := reg_UPS_complete hSL hSC hTL hTC
  WAYBEL26.complete_isLATTICE (complete_nonempty hC) (ups_poset hTL.2.2) hC

private theorem ups_sierpinski_power {S : ORDERS_2.RelStr.{u}} (X : TarskiSet.{u})
    (hX : X ≠ (∅ : TarskiSet.{u}))
    (hSL : WAYBEL_0.isLATTICE S) (hSC : LATTICE3.isCompletePoset S) :
    WAYBEL_1.areIsomorphic (UPS S (YELLOW_1.BoolePoset X))
      (YELLOW_1.powerRelStr X (UPS S (YELLOW_1.BoolePoset WAYBEL18.one1.{u}))) := by
  let B := YELLOW_1.BoolePoset WAYBEL18.one1.{u}
  have hBL : WAYBEL_0.isLATTICE B := bool_lattice _
  have hBC : LATTICE3.isCompletePoset B := YELLOW_1.BoolePoset_complete _
  have hBn := complete_nonempty hBC
  have hPC : LATTICE3.isCompletePoset (YELLOW_1.powerRelStr X B) :=
    WAYBEL17.powerRelStr_complete hX hBn hBL.2.2 hBC
  have hPL := WAYBEL26.complete_isLATTICE (complete_nonempty hPC) (power_poset hBL.2.2) hPC
  exact WAYBEL_1.th7
    (th36 hSL hSC hSL hSC (bool_lattice X) (YELLOW_1.BoolePoset_complete X) hPL hPC
      (self_iso (complete_nonempty hSC)) (th18 X))
    (th42 hX (complete_nonempty hSC) hBn hBL.2.2)

private theorem scott_sigma_aux {S : ORDERS_2.RelStr.{u}}
    {S' : WAYBEL_9.TopRelStr.{u}} (he : S'.toRelStr = S)
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf S.carrier))
    (hSL : WAYBEL_0.isLATTICE S) (hSC : LATTICE3.isCompletePoset S)
    (hSc : WAYBEL11.isScott S') (ht : PRE_TOPC.isTopSpace S'.toTopStruct) :
    (WAYBEL_3.isContinuous S → WAYBEL_3.isContinuous (YELLOW_1.InclPoset (WAYBEL11.sigma S))) ∧
    (WAYBEL_8.isAlgebraic S → WAYBEL_8.isAlgebraic (YELLOW_1.InclPoset (WAYBEL11.sigma S))) := by
  subst S
  exact ⟨fun hc => WAYBEL14.th36 hEx (complete_nonempty hSC) ht hSL hSC hSc hc,
    fun ha => (WAYBEL14.th43 hEx (complete_nonempty hSC) ht hSL.2.2 hSC hSc
      (WAYBEL14.th42 hSL hSC hSc ha)).1⟩

private theorem scott_sigma_properties {S : ORDERS_2.RelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf S.carrier))
    (hSL : WAYBEL_0.isLATTICE S) (hSC : LATTICE3.isCompletePoset S) :
    (WAYBEL_3.isContinuous S → WAYBEL_3.isContinuous (YELLOW_1.InclPoset (WAYBEL11.sigma S))) ∧
    (WAYBEL_8.isAlgebraic S → WAYBEL_8.isAlgebraic (YELLOW_1.InclPoset (WAYBEL11.sigma S))) :=
  scott_sigma_aux (scottAug_toRelStr S) hEx hSL hSC (WAYBEL26.scottAug_isScott S)
    (WAYBEL11.th16 (T := S))

private theorem power_continuous {X : TarskiSet.{u}} {T : ORDERS_2.RelStr.{u}}
    (hTL : WAYBEL_0.isLATTICE T) (hTC : LATTICE3.isCompletePoset T)
    (hcont : WAYBEL_3.isContinuous T) :
    WAYBEL_3.isContinuous (YELLOW_1.powerRelStr X T) := by
  let J := FUNCOP_1.mapsTo X (ORDERS_3.encodeRelStr T)
  have hJ : PBOOLE.isManySortedSet X J :=
    ⟨FUNCOP_1.mapsTo_isFunction X _, (FUNCOP_1.th13 X _).1⟩
  have hvals : ∀ v, v ∈ RELAT_1.rng J → v = ORDERS_3.encodeRelStr T := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hJ.1.2).mp hv
    exact FUNCOP_1.th7 (hJ.2 ▸ hi)
  have hRY : YELLOW_1.isRelStrYielding J := fun v hv => ⟨T, hvals v hv⟩
  have hNE : WAYBEL_3.isNonEmptyYielding J := by
    intro v hv R hR
    rw [← ORDERS_3.encodeRelStr_inj ((hvals v hv).symm.trans hR)]
    exact complete_nonempty hTC
  have hRF : WAYBEL_3.isReflexiveYielding J := by
    intro v hv R hR
    rw [← ORDERS_3.encodeRelStr_inj ((hvals v hv).symm.trans hR)]
    exact hTL.2.2.1
  apply WAYBEL20.th33 hJ hRY hNE hRF
  intro i hi
  classical
  have hex : ∃ R : ORDERS_2.RelStr.{u}, FUNCT_1.apply J i = ORDERS_3.encodeRelStr R :=
    ⟨T, FUNCOP_1.th7 hi⟩
  have he : WAYBEL_3.relAt J i = T := by
    unfold WAYBEL_3.relAt
    rw [dite_eq_left hex]
    exact ORDERS_3.encodeRelStr_inj ((Classical.choose_spec hex).symm.trans (FUNCOP_1.th7 hi))
  rw [he]
  exact ⟨hcont, hTL, hTC⟩

private theorem post_projection {S T : ORDERS_2.RelStr.{u}} {p : TarskiSet.{u}}
    (hSL : WAYBEL_0.isLATTICE S) (hSC : LATTICE3.isCompletePoset S)
    (hTL : WAYBEL_0.isLATTICE T) (hTC : LATTICE3.isCompletePoset T)
    (hp : FUNCT_2.isFunctionOf p T.carrier T.carrier)
    (hpp : WAYBEL_1.isProjection T p)
    (hpd : WAYBEL_0.isDirectedSupsPreserving T T p) :
    FUNCT_2.isFunctionOf (UPSMap S S T T (RELAT_1.id S.carrier) p)
        (UPS S T).carrier (UPS S T).carrier ∧
      WAYBEL_1.isProjection (UPS S T) (UPSMap S S T T (RELAT_1.id S.carrier) p) ∧
      WAYBEL_0.isDirectedSupsPreserving (UPS S T) (UPS S T)
        (UPSMap S S T T (RELAT_1.id S.carrier) p) ∧
      ∀ h, h ∈ (UPS S T).carrier → ∀ x, x ∈ S.carrier →
        FUNCT_1.apply (FUNCT_1.apply (UPSMap S S T T (RELAT_1.id S.carrier) p) h) x =
          FUNCT_1.apply p (FUNCT_1.apply h x) := by
  let F := UPSMap S S T T (RELAT_1.id S.carrier) p
  have nS := complete_nonempty hSC
  have nT := complete_nonempty hTC
  have nU := (reg_UPS (S := S) nT hTL.2.2.1 hTL.2.2.2.2).1
  have hF : FUNCT_2.isFunctionOf F (UPS S T).carrier (UPS S T).carrier :=
    UPSMap_isFunctionOf hSL.2.2.1 hSL.2.2.2.2 nS nT nT (id_function _) (id_dsp S) hp hpd
  have hd := th30 hSL hSC hSL hSC hTL hTC hTL hTC (id_function _) (id_dsp S) hp hpd
  have he : ∀ h, h ∈ (UPS S T).carrier → ∀ x, x ∈ S.carrier →
      FUNCT_1.apply (FUNCT_1.apply F h) x = FUNCT_1.apply p (FUNCT_1.apply h x) := by
    intro h hh x hx
    change FUNCT_1.apply (FUNCT_1.apply (lam _ _) h) x = _
    rw [lam_apply hh, triple_eval nS nT (id_function _) ((ups_mem nT).mp hh).1 hp hx,
      FUNCT_1.id_apply hx]
  refine ⟨hF, ⟨?_, ?_⟩, hd,
    he⟩
  · apply FUNCT_2.th63 (comp_isFunctionOf nU nU hF hF) hF
    intro h hh
    have hFh := FUNCT_2.th5 hF nU hh
    have hFFh := FUNCT_2.th5 hF nU hFh
    rw [FUNCT_1.th13 hF.1.1.2 hF.1.1.2 ((FUNCT_2.functionOf_dom_eq hF nU).symm ▸ hh)]
    apply FUNCT_2.th63 ((ups_mem nT).mp hFFh).1 ((ups_mem nT).mp hFh).1
    intro x hx
    rw [he _ hFh x hx, he h hh x hx]
    have hc := FUNCT_1.th13 hp.1.1.2 hp.1.1.2
      ((FUNCT_2.functionOf_dom_eq hp nT).symm ▸ def_UPS_apply_redef hh hx)
    have hid : RELAT_1.comp p p = p := hpp.1
    rw [hid] at hc
    exact hc.symm
  · exact WAYBEL17.directedSupsPreserving_isMonotone (ups_poset hTL.2.2).1
      (ups_poset hTL.2.2).2.2 nU hF hd


/-- WAYBEL27:43 — the pointwise-ordered space of directed-suprema-preserving maps between
continuous complete lattices is continuous.
Hypothesis `hEx`: some Tarski class contains the transitive closure of the source carrier `S.carrier`. -/
theorem th43 {S T : ORDERS_2.RelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf S.carrier))
    (hSL : WAYBEL_0.isLATTICE S) (hSC : LATTICE3.isCompletePoset S)
    (hScont : WAYBEL_3.isContinuous S)
    (hTL : WAYBEL_0.isLATTICE T) (hTC : LATTICE3.isCompletePoset T)
    (hTcont : WAYBEL_3.isContinuous T) :
    WAYBEL_3.isContinuous (UPS S T) := by
  have nS := complete_nonempty hSC
  obtain ⟨X, p, hX, hp, hpp, hpd, hTi⟩ :=
    (WAYBEL15.th18 (complete_nonempty hTC) hTL (complete_lower hTL.2.2 hTC)).1 hTcont
  let B := YELLOW_1.BoolePoset X
  let B1 := YELLOW_1.BoolePoset WAYBEL18.one1.{u}
  let U := UPS S B1
  let V := UPS S B
  let I := YELLOW_1.InclPoset (WAYBEL11.sigma S)
  have hBL : WAYBEL_0.isLATTICE B := bool_lattice X
  have hBC : LATTICE3.isCompletePoset B := YELLOW_1.BoolePoset_complete X
  have hB1L : WAYBEL_0.isLATTICE B1 := bool_lattice _
  have hB1C : LATTICE3.isCompletePoset B1 := YELLOW_1.BoolePoset_complete _
  have hUL := ups_lattice hSL hSC hB1L hB1C
  have hUC := reg_UPS_complete hSL hSC hB1L hB1C
  have hVL := ups_lattice hSL hSC hBL hBC
  have hVC := reg_UPS_complete hSL hSC hBL hBC
  have hUI : WAYBEL_1.areIsomorphic U I := th34 hEx hSL hSC
  have hIne : I.carrier ≠ (∅ : TarskiSet.{u}) :=
    complete_nonempty (WAYBEL20.th18 (complete_nonempty hUC) (by
      obtain ⟨f, hf, hiso⟩ := hUI
      rcases hiso with h | h
      · exact h.2.1
      · exact False.elim (complete_nonempty hUC h.1)) hUI hUC)
  have hUcont : WAYBEL_3.isContinuous U :=
    WAYBEL15.th9 hIne (complete_nonempty hUC) (YELLOW_1.InclPoset_poset _) hUL.2.2
      (WAYBEL_1.th6 (complete_nonempty hUC) hIne hUI)
      ((scott_sigma_properties hEx hSL hSC).1 hScont)
  let W := YELLOW_1.powerRelStr X U
  have hWcont := power_continuous (X := X) hUL hUC hUcont
  have hVW : WAYBEL_1.areIsomorphic V W := ups_sierpinski_power X hX hSL hSC
  have hVcont : WAYBEL_3.isContinuous V :=
    WAYBEL15.th9 (power_nonempty (complete_nonempty hUC)) (complete_nonempty hVC)
      (power_poset hUL.2.2) hVL.2.2
      (WAYBEL_1.th6 (complete_nonempty hVC) (power_nonempty (complete_nonempty hUC)) hVW)
      hWcont
  obtain ⟨hF, hFp, hFd, _⟩ := post_projection hSL hSC hBL hBC hp hpp hpd
  have hImage := WAYBEL15.th15 (complete_nonempty hVC) hVL hVC hVcont hF hFp hFd
  have he := th37 hSL hSC hBL hBC hp hpp hpd
  rw [he] at hImage
  obtain ⟨_, hPIL, hPIC⟩ := YELLOW_2.th35 (complete_nonempty hBC) hBL.2.2 hBC hp hpp.1 hpd
  have hiso := th36 hSL hSC hSL hSC hTL hTC hPIL hPIC (self_iso nS) hTi
  have hTC' := reg_UPS_complete hSL hSC hTL hTC
  exact WAYBEL15.th9 (complete_nonempty hImage.2.1) (complete_nonempty hTC')
    hImage.1.2.2 (ups_poset hTL.2.2)
    (WAYBEL_1.th6 (complete_nonempty hTC') (complete_nonempty hImage.2.1) hiso)
    hImage.2.2

/-- WAYBEL27:44 — directed-suprema-preserving maps between algebraic complete lattices
form an algebraic lattice. -/
theorem th44 {S T : ORDERS_2.RelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf S.carrier))
    (hSL : WAYBEL_0.isLATTICE S) (hSC : LATTICE3.isCompletePoset S)
    (hSalg : WAYBEL_8.isAlgebraic S)
    (hTL : WAYBEL_0.isLATTICE T) (hTC : LATTICE3.isCompletePoset T)
    (hTalg : WAYBEL_8.isAlgebraic T) :
    WAYBEL_8.isAlgebraic (UPS S T) := by
  have nS := complete_nonempty hSC
  obtain ⟨X, hX, p, hp, hpp, hpd, hTi⟩ :=
    (WAYBEL13.th35 (complete_nonempty hTC) hTL (complete_lower hTL.2.2 hTC)).1 hTalg
  let B := YELLOW_1.BoolePoset X
  let B1 := YELLOW_1.BoolePoset WAYBEL18.one1.{u}
  let U := UPS S B1
  let V := UPS S B
  let I := YELLOW_1.InclPoset (WAYBEL11.sigma S)
  have hBL : WAYBEL_0.isLATTICE B := bool_lattice X
  have hBC : LATTICE3.isCompletePoset B := YELLOW_1.BoolePoset_complete X
  have hB1L : WAYBEL_0.isLATTICE B1 := bool_lattice _
  have hB1C : LATTICE3.isCompletePoset B1 := YELLOW_1.BoolePoset_complete _
  have hUL := ups_lattice hSL hSC hB1L hB1C
  have hUC := reg_UPS_complete hSL hSC hB1L hB1C
  have hVL := ups_lattice hSL hSC hBL hBC
  have hVC := reg_UPS_complete hSL hSC hBL hBC
  have transfer : ∀ {L M : ORDERS_2.RelStr.{u}},
      L.carrier ≠ (∅ : TarskiSet.{u}) → ORDERS_2.isPoset L →
      LATTICE3.isCompletePoset L → M.carrier ≠ (∅ : TarskiSet.{u}) →
      ORDERS_2.isPoset M → LATTICE3.isCompletePoset M →
      WAYBEL_1.areIsomorphic L M → WAYBEL_8.isAlgebraic L → WAYBEL_8.isAlgebraic M := by
    intro L M hLn hLP hLC hMn hMP hMC hi ha
    exact WAYBEL13.th32 hLn hMn hLP hMP
      (WAYBEL26.complete_isLATTICE hLn hLP hLC).2.1
      (WAYBEL26.complete_isLATTICE hMn hMP hMC).2.1
      (complete_lower hLP hLC) hi ha
  have hUI : WAYBEL_1.areIsomorphic U I := th34 hEx hSL hSC
  have hIne : I.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨f, hf, hiso⟩ := hUI
    rcases hiso with h | h
    · exact h.2.1
    · exact False.elim (complete_nonempty hUC h.1)
  have hIC := WAYBEL20.th18 (complete_nonempty hUC) hIne hUI hUC
  have hUalg : WAYBEL_8.isAlgebraic U :=
    transfer hIne (YELLOW_1.InclPoset_poset _) hIC (complete_nonempty hUC) hUL.2.2 hUC
      (WAYBEL_1.th6 (complete_nonempty hUC) hIne hUI)
      ((scott_sigma_properties hEx hSL hSC).2 hSalg)
  let W := YELLOW_1.powerRelStr X U
  have hWalg : WAYBEL_8.isAlgebraic W :=
    WAYBEL18.product_mapsTo_algebraic hX hUL (complete_lower hUL.2.2 hUC) hUalg
  have hVW : WAYBEL_1.areIsomorphic V W := ups_sierpinski_power X hX hSL hSC
  have hWC := WAYBEL17.powerRelStr_complete hX (complete_nonempty hUC) hUL.2.2 hUC
  have hValg : WAYBEL_8.isAlgebraic V :=
    transfer (complete_nonempty hWC) (power_poset hUL.2.2) hWC
      (complete_nonempty hVC) hVL.2.2 hVC
      (WAYBEL_1.th6 (complete_nonempty hVC) (complete_nonempty hWC) hVW) hWalg
  obtain ⟨hF, hFp, hFd, heval⟩ := post_projection hSL hSC hBL hBC hp hpp.1 hpd
  have hcl : WAYBEL_1.isClosure V (UPSMap S S B B (RELAT_1.id S.carrier) p) := by
    refine ⟨hFp, ?_⟩
    intro h hh
    have hFh := FUNCT_2.th5 hF (complete_nonempty hVC) hh
    refine ⟨h, _, hh, hFh, (FUNCT_1.id_apply hh).symm, rfl, ?_⟩
    apply (th23 hh hFh).mpr
    intro x hx
    rw [heval h hh x hx]
    obtain ⟨a, b, _, _, ha, hb, hab⟩ := hpp.2 _ (def_UPS_apply_redef hh hx)
    rw [ha, hb, FUNCT_1.id_apply (def_UPS_apply_redef hh hx)] at hab
    exact hab
  have hImage := WAYBEL_8.th24 hVL hValg (complete_nonempty hVC) hF hcl hFd
  have he := th37 hSL hSC hBL hBC hp hpp.1 hpd
  rw [he] at hImage
  obtain ⟨_, hPIL, hPIC⟩ := YELLOW_2.th35 (complete_nonempty hBC) hBL.2.2 hBC hp hpp.1.1 hpd
  have hiso := th36 hSL hSC hSL hSC hTL hTC hPIL hPIC (self_iso nS) hTi
  have hIC' := reg_UPS_complete hSL hSC hPIL hPIC
  have hTC' := reg_UPS_complete hSL hSC hTL hTC
  exact transfer (complete_nonempty hIC') (ups_poset hPIL.2.2) hIC'
    (complete_nonempty hTC') (ups_poset hTL.2.2) hTC'
    (WAYBEL_1.th6 (complete_nonempty hTC') (complete_nonempty hIC') hiso) hImage.2

theorem th45 {R S T : ORDERS_2.RelStr.{u}} {f : TarskiSet.{u}}
    (hRL : WAYBEL_0.isLATTICE R) (hRC : LATTICE3.isCompletePoset R)
    (hSL : WAYBEL_0.isLATTICE S) (hSC : LATTICE3.isCompletePoset S)
    (hTL : WAYBEL_0.isLATTICE T) (hTC : LATTICE3.isCompletePoset T)
    (hf : FUNCT_2.isFunctionOf f R.carrier (UPS S T).carrier)
    (hfd : WAYBEL_0.isDirectedSupsPreserving R (UPS S T) f) :
    FUNCT_2.isFunctionOf (FUNCT_5.uncurry f) (YELLOW_3.prodRelStr R S).carrier T.carrier ∧
      WAYBEL_0.isDirectedSupsPreserving (YELLOW_3.prodRelStr R S) T (FUNCT_5.uncurry f) := by
  have nR := complete_nonempty hRC
  have nS := complete_nonempty hSC
  have nT := complete_nonempty hTC
  have nU := (reg_UPS (S := S) nT hTL.2.2.1 hTL.2.2.2.2).1
  have hff := from_commute_funcs nT hTL.2.2 hf
  have hg : FUNCT_2.isFunctionOf (FUNCT_5.uncurry f)
      (YELLOW_3.prodRelStr R S).carrier T.carrier := from_funcs (FUNCT_6.th11 hff).1
  refine ⟨hg, ?_⟩
  have hfP : FUNCT_2.isFunctionOf f R.carrier (YELLOW_1.powerRelStr S.carrier T).carrier := by
    apply (power_function_iff (power_nonempty nT)).mp
    exact power_mem.mpr (funcs_iff.mpr ⟨(funcs_iff.mp hff).1, (funcs_iff.mp hff).2.1,
      fun y hy => power_mem.mpr ((funcs_iff.mp hff).2.2 y hy)⟩)
  have hfdP : WAYBEL_0.isDirectedSupsPreserving R (YELLOW_1.powerRelStr S.carrier T) f := by
    intro A hA hAn hAd hex
    obtain ⟨_, hs⟩ := hfd A hA hAn hAd hex
    have hsub := image_subset_codomain (X := A) nU hf
    have hPC := WAYBEL17.powerRelStr_complete nS nT hTL.2.2 hTC (S := S.carrier)
    exact ⟨(YELLOW_0.th17 hPC (power_poset hTL.2.2).2.2 _).1,
      (th27 hSL hSC hTL hTC hsub).symm.trans hs⟩
  apply WAYBEL24.th18 nR nS nT hRL.2.2 hRC hSL.2.2 hSC hTL.2.2 hTC hg
  intro a b ha hb
  constructor
  · change WAYBEL_0.isDirectedSupsPreserving S T
      (FUNCT_1.apply (FUNCT_5.curry (FUNCT_5.uncurry f)) a)
    rw [(FUNCT_5.th48 hf.1.1 (funcs_iff.mp hff).2.2 nS).1]
    exact ((ups_mem nT).mp (FUNCT_2.th5 hf nU ha)).2
  · exact (th38 nS nR nT hTL.2.2 hfP hfdP hb).2

private theorem curry_eval {X Y Z f x y : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs (ZFMISC_1.product X Y) Z) (hx : x ∈ X) (hy : y ∈ Y) :
    FUNCT_1.apply (FUNCT_1.apply (FUNCT_5.curry f) x) y =
      FUNCT_1.apply f (TARSKI.pair x y) :=
  (FUNCT_5.th20 ((funcs_iff.mp hf).2.1.symm ▸ ZFMISC_1.th87.mpr ⟨hx, hy⟩) rfl).2

private theorem product_slice_sup {R S : ORDERS_2.RelStr.{u}} {A s : TarskiSet.{u}}
    (hRP : ORDERS_2.isPoset R) (hSP : ORDERS_2.isPoset S)
    (hA : A ⊆ R.carrier) (hAn : A ≠ (∅ : TarskiSet.{u})) (hs : s ∈ S.carrier) (hex : YELLOW_0.exSupOf A R) :
    YELLOW_0.exSupOf (ZFMISC_1.product A (TARSKI.singleton s)) (YELLOW_3.prodRelStr R S) ∧
      YELLOW_0.sup (ZFMISC_1.product A (TARSKI.singleton s)) (YELLOW_3.prodRelStr R S) =
        TARSKI.pair (YELLOW_0.sup A R) s := by
  have hsup := YELLOW_0.def9 hex
  apply sup_of_lub (YELLOW_3.prodRelStr_antisymmetric hRP.2.2 hSP.2.2)
    (ZFMISC_1.th87.mpr ⟨hsup.1, hs⟩)
  · intro p _ hp
    obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
    have hb' : b = s := (TARSKI.def1 s b).mp hb
    subst b
    exact YELLOW_3.th11.mp ⟨hsup.2.1 a (hA a ha) ha, hSP.1 _ hs⟩
  · intro p hp hpu
    obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
    apply YELLOW_3.th11.mp
    constructor
    · apply hsup.2.2.1 a ha
      intro x _ hx
      have hm : TARSKI.pair x s ∈ ZFMISC_1.product A (TARSKI.singleton s) :=
        ZFMISC_1.th87.mpr ⟨hx, (TARSKI.def1 s s).mpr rfl⟩
      exact (YELLOW_3.th11.mpr (hpu _ (ZFMISC_1.th87.mpr ⟨hA x hx, hs⟩) hm)).1
    · obtain ⟨x, hx⟩ := XBOOLE_0.th7 hAn
      have hm : TARSKI.pair x s ∈ ZFMISC_1.product A (TARSKI.singleton s) :=
        ZFMISC_1.th87.mpr ⟨hx, (TARSKI.def1 s s).mpr rfl⟩
      exact (YELLOW_3.th11.mpr (hpu _ (ZFMISC_1.th87.mpr ⟨hA x hx, hs⟩) hm)).2

theorem th46 {R S T : ORDERS_2.RelStr.{u}} {f : TarskiSet.{u}}
    (hRL : WAYBEL_0.isLATTICE R) (hRC : LATTICE3.isCompletePoset R)
    (hSL : WAYBEL_0.isLATTICE S) (hSC : LATTICE3.isCompletePoset S)
    (hTL : WAYBEL_0.isLATTICE T) (hTC : LATTICE3.isCompletePoset T)
    (hf : FUNCT_2.isFunctionOf f (YELLOW_3.prodRelStr R S).carrier T.carrier)
    (hfd : WAYBEL_0.isDirectedSupsPreserving (YELLOW_3.prodRelStr R S) T f) :
    FUNCT_2.isFunctionOf (FUNCT_5.curry f) R.carrier (UPS S T).carrier ∧
      WAYBEL_0.isDirectedSupsPreserving R (UPS S T) (FUNCT_5.curry f) := by
  have nR := complete_nonempty hRC
  have nS := complete_nonempty hSC
  have nT := complete_nonempty hTC
  have nU := (reg_UPS (S := S) nT hTL.2.2.1 hTL.2.2.2.2).1
  have nRS : ZFMISC_1.product R.carrier S.carrier ≠ (∅ : TarskiSet.{u}) :=
    YELLOW_3.prodRelStr_nonempty nR nS
  have hff := to_funcs nT hf
  have hc := funcs_iff.mp (FUNCT_6.th10 nRS hff).1
  have hg : FUNCT_2.isFunctionOf (FUNCT_5.curry f) R.carrier (UPS S T).carrier := by
    apply FUNCT_2.functionOf_of hc.1 hc.2.1
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hc.1.2).mp hy
    have hxR : x ∈ R.carrier := hc.2.1 ▸ hx
    obtain ⟨s, hs⟩ := XBOOLE_0.th7 nS
    exact (ups_mem nT).mpr ⟨from_funcs (hc.2.2 _ hy),
      (WAYBEL24.th16 nR nS nT hRL.2.2 hSL.2.2 hf hxR hs hfd).1⟩
  refine ⟨hg, ?_⟩
  intro A hA hAn hAd hex
  have hUC := reg_UPS_complete hSL hSC hTL hTC
  have hUP : ORDERS_2.isPoset (UPS S T) := ups_poset hTL.2.2
  have he := (YELLOW_0.th17 hUC hUP.2.2 (RELAT_1.image (FUNCT_5.curry f) A)).1
  refine ⟨he, ?_⟩
  have hleft := (YELLOW_0.def9 he).1
  have hright := FUNCT_2.th5 hg nU (YELLOW_0.def9 hex).1
  apply FUNCT_2.th63 ((ups_mem nT).mp hleft).1 ((ups_mem nT).mp hright).1
  intro s hs
  let D := ZFMISC_1.product A (TARSKI.singleton s)
  have hD : D ⊆ (YELLOW_3.prodRelStr R S).carrier := by
    intro p hp
    obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
    have hb' : b = s := (TARSKI.def1 s b).mp hb
    subst b
    exact ZFMISC_1.th87.mpr ⟨hA a ha, hs⟩
  obtain ⟨a0, ha0⟩ := XBOOLE_0.th7 hAn
  have hDn : D ≠ (∅ : TarskiSet.{u}) :=
    mem_ne (ZFMISC_1.th87.mpr ⟨ha0, (TARSKI.def1 s s).mpr rfl⟩)
  have hDd : WAYBEL_0.isDirected (YELLOW_3.prodRelStr R S) D :=
    YELLOW_3.prod_directed hAd (WAYBEL_0.th5 hSL.2.2.1 hs).1
  have hDs := product_slice_sup hRL.2.2 hSL.2.2 hA hAn hs hex
  have hpres := hfd D hD hDn hDd hDs.1
  have hsub : RELAT_1.image (FUNCT_5.curry f) A ⊆
      (YELLOW_1.powerRelStr S.carrier T).carrier :=
    fun y hy => (ups_sub S T).1 y (image_subset_codomain nU hg y hy)
  have hPC := WAYBEL17.powerRelStr_complete nS nT hTL.2.2 hTC (S := S.carrier)
  have hPex := (YELLOW_0.th17 hPC (power_poset hTL.2.2).2.2
    (RELAT_1.image (FUNCT_5.curry f) A)).1
  have hcoord := (power_sup_forward hTL.2.2 hsub hPex hs).2
  have him := th9 (A := A) (i := s) hf.1.1 (by
    intro p hp
    rw [FUNCT_2.functionOf_dom_eq hf nT]
    exact hD p hp)
  rw [th27 hSL hSC hTL hTC (image_subset_codomain nU hg), ← hcoord, him,
    hpres.2, hDs.2, curry_eval hff (YELLOW_0.def9 hex).1 hs]

/-- WAYBEL27:47 — uncurrying is an order isomorphism between the corresponding function spaces. -/
theorem th47 {R S T : ORDERS_2.RelStr.{u}}
    (hRL : WAYBEL_0.isLATTICE R) (hRC : LATTICE3.isCompletePoset R)
    (hSL : WAYBEL_0.isLATTICE S) (hSC : LATTICE3.isCompletePoset S)
    (hTL : WAYBEL_0.isLATTICE T) (hTC : LATTICE3.isCompletePoset T) :
    ∃ F, FUNCT_2.isFunctionOf F (UPS R (UPS S T)).carrier
        (UPS (YELLOW_3.prodRelStr R S) T).carrier ∧
      isUncurrying F ∧
      WAYBEL_0.isIsomorphic (UPS R (UPS S T)) (UPS (YELLOW_3.prodRelStr R S) T) F := by
  let A := UPS R (UPS S T)
  let B := UPS (YELLOW_3.prodRelStr R S) T
  have nT := complete_nonempty hTC
  have nS := complete_nonempty hSC
  have nU := (reg_UPS (S := S) nT hTL.2.2.1 hTL.2.2.2.2).1
  have hUP : ORDERS_2.isPoset (UPS S T) := ups_poset hTL.2.2
  have nA : A.carrier ≠ (∅ : TarskiSet.{u}) := (reg_UPS nU hUP.1 hUP.2.2).1
  have nB : B.carrier ≠ (∅ : TarskiSet.{u}) :=
    (reg_UPS nT hTL.2.2.1 hTL.2.2.2.2).1
  have hAf : ∀ f, f ∈ A.carrier →
      f ∈ FUNCT_2.Funcs R.carrier (FUNCT_2.Funcs S.carrier T.carrier) :=
    fun f hf => from_commute_funcs nT hTL.2.2 ((ups_mem nU).mp hf).1
  have hBf : ∀ g, g ∈ B.carrier →
      g ∈ FUNCT_2.Funcs (ZFMISC_1.product R.carrier S.carrier) T.carrier :=
    fun g hg => to_funcs nT ((ups_mem nT).mp hg).1
  have hF : ∀ f, f ∈ A.carrier → FUNCT_5.uncurry f ∈ B.carrier := by
    intro f hf
    have h := (ups_mem nU).mp hf
    exact (ups_mem nT).mpr (th45 hRL hRC hSL hSC hTL hTC h.1 h.2)
  have hG : ∀ g, g ∈ B.carrier → FUNCT_5.curry g ∈ A.carrier := by
    intro g hg
    have h := (ups_mem nT).mp hg
    exact (ups_mem nU).mpr (th46 hRL hRC hSL hSC hTL hTC h.1 h.2)
  refine ⟨lam A.carrier FUNCT_5.uncurry, lam_isFunctionOf hF, ?_, ?_⟩
  · have hd := (lam_spec A.carrier FUNCT_5.uncurry).2.1
    constructor
    · intro f hf
      have h := funcs_iff.mp (hAf f (hd ▸ hf))
      exact ⟨h.1, fun x hx => (funcs_iff.mp (h.2.2 _ (apply_rng h.1 hx))).1⟩
    · intro f _ hf
      exact lam_apply (hd ▸ hf)
  · apply iso_of_inverse nA nB hF hG
    · intro f hf
      exact (FUNCT_5.th48 (funcs_iff.mp (hAf f hf)).1 (funcs_iff.mp (hAf f hf)).2.2 nS).1
    · intro g hg
      exact (FUNCT_5.th49 (funcs_iff.mp (hBf g hg)).1 (funcs_iff.mp (hBf g hg)).2.1).1
    · intro f g hf hg
      constructor
      · intro h
        apply (th23 (hF f hf) (hF g hg)).mpr
        intro p hp
        obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
        rw [uncurry_eval (hAf f hf) hx hy, uncurry_eval (hAf g hg) hx hy]
        exact (th23 (def_UPS_apply_redef hf hx) (def_UPS_apply_redef hg hx)).mp
          ((th23 hf hg).mp h x hx) y hy
      · intro h
        apply (th23 hf hg).mpr
        intro x hx
        apply (th23 (def_UPS_apply_redef hf hx) (def_UPS_apply_redef hg hx)).mpr
        intro y hy
        rw [← uncurry_eval (hAf f hf) hx hy, ← uncurry_eval (hAf g hg) hx hy]
        exact (th23 (hF f hf) (hF g hg)).mp h _
          (ZFMISC_1.th87.mpr ⟨hx, hy⟩)

end WAYBEL27
