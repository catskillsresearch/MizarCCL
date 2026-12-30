module
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PBOOLE
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.MCART_1
public import MizarCCL.BINOP_1
public import MizarCCL.MULTOP_1
public import MizarCCL.CARD_3
public import MizarCCL.FUNCT_4
public import MizarCCL.FUNCOP_1
public import MizarCCL.MSUALG_3
public import MizarCCL.FUNCT_3
public import MizarCCL.ALTCAT_1
public import MizarCCL.ALTCAT_2
public import MizarCCL.ALTCAT_3
public import MizarCCL.ALTCAT_4
public import MizarCCL.FUNCTOR0
public import MizarCCL.FUNCTOR1
public import MizarCCL.FUNCTOR2
public import MizarCCL.FUNCTOR3

/-!
# YELLOW18: Concrete Categories

Full 1-to-1 Lean 4 translation of Mizar MML article `YELLOW18`
("Concrete Categories" by Grzegorz Bancerek).
-/

@[expose] public section

namespace YELLOW18

private theorem mem_ne {X x : TarskiSet.{u}} (hx : x ∈ X) : X ≠ (∅ : TarskiSet.{u}) :=
  fun h0 => (XBOOLE_0.empty_iff x).mp (h0 ▸ hx)

private theorem prod_ne {X Y : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u}))
    (hY : Y ≠ (∅ : TarskiSet.{u})) : ZFMISC_1.product X Y ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hX
  obtain ⟨y, hy⟩ := XBOOLE_0.th7 hY
  exact mem_ne (ZFMISC_1.th87.mpr ⟨hx, hy⟩)

private noncomputable def sepSet (X : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) : TarskiSet.{u} :=
  (XBOOLE_0.sch_separation X P).choose

private theorem mem_sepSet {X : TarskiSet.{u}} {P : TarskiSet.{u} → Prop} {x : TarskiSet.{u}} :
    x ∈ sepSet X P ↔ x ∈ X ∧ P x :=
  (XBOOLE_0.sch_separation X P).choose_spec x

private theorem eq_empty_of_forall {X : TarskiSet.{u}} (h : ∀ x, x ∉ X) : X = (∅ : TarskiSet.{u}) :=
  XBOOLE_0.def10.mpr ⟨fun x hx => False.elim (h x hx), fun x hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩

private theorem func_from_rule (X Y : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ x, x ∈ X → F x ∈ Y) :
    ∃ f, FUNCT_2.isFunctionOf f X Y ∧ ∀ x, x ∈ X → FUNCT_1.apply f x = F x := by
  let f := PBOOLE.msLambda X F
  have hms := PBOOLE.msLambda_isManySortedSet X F
  have hfn : FUNCT_1.isFunction f := hms.1
  have hdom : RELAT_1.dom f = X := hms.2
  have hsub : f ⊆ ZFMISC_1.product X Y := by
    intro p hp
    have hpair := hfn.1 p hp
    rcases hpair with ⟨x, y, rfl⟩
    have hx : x ∈ X := hdom ▸ (RELAT_1.dom_iff f x).mpr ⟨y, hp⟩
    have hy : y = FUNCT_1.apply f x := ((FUNCT_1.th1 hfn.2).mp hp).2
    rw [hy, PBOOLE.msLambda_apply F hx]
    exact ZFMISC_1.th87.mpr ⟨hx, hF x hx⟩
  have hq : (Y ≠ (∅ : TarskiSet.{u}) → RELAT_1.dom f = X) ∧ (Y = (∅ : TarskiSet.{u}) → f = (∅ : TarskiSet.{u})) := by
    refine ⟨fun _ => hdom, fun hY => ?_⟩
    apply eq_empty_of_forall
    intro p hp
    have hsubp := hsub p hp
    rw [hY] at hsubp
    rcases (ZFMISC_1.def2 X (∅ : TarskiSet.{u}) p).mp hsubp with ⟨_, y, _, hy, _⟩
    exact (XBOOLE_0.empty_iff y).mp hy
  exact ⟨f, ⟨⟨hfn, hsub⟩, hq⟩, fun x hx => PBOOLE.msLambda_apply F hx⟩

private theorem func_from_rule2 (X Y Z : TarskiSet.{u})
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ x y, x ∈ X → y ∈ Y → F x y ∈ Z) :
    ∃ f, FUNCT_2.isFunctionOf f (ZFMISC_1.product X Y) Z ∧
      ∀ x y, x ∈ X → y ∈ Y → FUNCT_1.apply f (TARSKI.pair x y) = F x y := by
  obtain ⟨f, hf, happ⟩ := func_from_rule (ZFMISC_1.product X Y) Z
    (fun p => F (XTUPLE_0.fst p) (XTUPLE_0.snd p))
    (fun p hp => by
      rcases (ZFMISC_1.def2 X Y p).mp hp with ⟨x, y, hx, hy, rfl⟩
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact hF x y hx hy)
  refine ⟨f, hf, fun x y hx hy => ?_⟩
  rw [happ (TARSKI.pair x y) (ZFMISC_1.th87.mpr ⟨hx, hy⟩), XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-! ## Section 1: Definability of categories and functors -/

/-- `YELLOW18:sch 1` (`AltCatStrLambda`). -/
theorem sch_AltCatStrLambda
    (A : TarskiSet.{u}) (hA : A ≠ (∅ : TarskiSet.{u}))
    (B : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (C : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∀ a b c f g, a ∈ A → b ∈ A → c ∈ A → f ∈ B a b → g ∈ B b c → C a b c f g ∈ B a c) :
    ∃ K : ALTCAT_1.AltCatStr.{u},
      K.carrier ≠ (∅ : TarskiSet.{u}) ∧ ALTCAT_1.isTransitive K.toAltGraph ∧
      K.carrier = A ∧
      (∀ a b, a ∈ K.carrier → b ∈ K.carrier → ALTCAT_1.homSet K.toAltGraph a b = B a b) ∧
      ∀ a b c, a ∈ K.carrier → b ∈ K.carrier → c ∈ K.carrier →
        ALTCAT_1.homSet K.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ALTCAT_1.homSet K.toAltGraph b c ≠ (∅ : TarskiSet.{u}) →
        ∀ f g, f ∈ ALTCAT_1.homSet K.toAltGraph a b → g ∈ ALTCAT_1.homSet K.toAltGraph b c →
          ALTCAT_1.comp K a b c g f = C a b c f g := by
  let arr := PBOOLE.msLambda (ZFMISC_1.product A A) (fun p => B (XTUPLE_0.fst p) (XTUPLE_0.snd p))
  have harr_ms : PBOOLE.isManySortedSet (ZFMISC_1.product A A) arr :=
    PBOOLE.msLambda_isManySortedSet _ _
  have harr_app : ∀ a b, a ∈ A → b ∈ A → FUNCT_1.apply arr (TARSKI.pair a b) = B a b := by
    intro a b ha hb
    rw [PBOOLE.msLambda_apply _ (ZFMISC_1.th87.mpr ⟨ha, hb⟩), XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  have hcomp_ex : ∀ p, ∃ f,
      (p ∈ ZFMISC_1.product3 A A A →
        FUNCT_2.isFunctionOf f
          (ZFMISC_1.product (B (XTUPLE_0.snd3 p) (XTUPLE_0.thd3 p))
            (B (XTUPLE_0.fst3 p) (XTUPLE_0.snd3 p)))
          (B (XTUPLE_0.fst3 p) (XTUPLE_0.thd3 p)) ∧
        ∀ g f0, g ∈ B (XTUPLE_0.snd3 p) (XTUPLE_0.thd3 p) →
          f0 ∈ B (XTUPLE_0.fst3 p) (XTUPLE_0.snd3 p) →
          FUNCT_1.apply f (TARSKI.pair g f0) = C (XTUPLE_0.fst3 p) (XTUPLE_0.snd3 p) (XTUPLE_0.thd3 p) f0 g) := by
    intro p
    by_cases hp : p ∈ ZFMISC_1.product3 A A A
    · rcases (ZFMISC_1.def2 (ZFMISC_1.product A A) A p).mp hp with ⟨ab, c, hab, hc, rfl⟩
      rcases (ZFMISC_1.def2 A A ab).mp hab with ⟨a, b, ha, hb, rfl⟩
      obtain ⟨fn, hfn, hfn_app⟩ := func_from_rule2 (B b c) (B a b) (B a c)
        (fun g f0 => C a b c f0 g) (fun g f0 hg hf0 => h1 a b c f0 g ha hb hc hf0 hg)
      refine ⟨fn, fun _ => ?_⟩
      simp only [XTUPLE_0.fst3, XTUPLE_0.snd3, XTUPLE_0.thd3, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact ⟨hfn, hfn_app⟩
    · exact ⟨∅, fun h => False.elim (hp h)⟩
  let comp := PBOOLE.msLambda (ZFMISC_1.product3 A A A) (fun p => (hcomp_ex p).choose)
  have hcomp_bin : ALTCAT_1.isBinComp A arr comp := by
    refine ⟨PBOOLE.msLambda_isManySortedSet _ _, fun p hp => ?_⟩
    rw [PBOOLE.msLambda_apply _ hp]
    rcases (ZFMISC_1.def2 (ZFMISC_1.product A A) A p).mp hp with ⟨ab, c, hab, hc, rfl⟩
    rcases (ZFMISC_1.def2 A A ab).mp hab with ⟨a, b, ha, hb, rfl⟩
    have hsp := ((hcomp_ex (XTUPLE_0.triple a b c)).choose_spec hp).1
    have hb1 := (@ALTCAT_1.brace1_spec A arr).2 a b c ha hb hc
    have hb2 := (@ALTCAT_1.brace2_spec A arr arr).2 a b c ha hb hc
    change FUNCT_2.isFunctionOf _ (FUNCT_1.apply (ALTCAT_1.brace2 A arr arr) (XTUPLE_0.triple a b c))
      (FUNCT_1.apply (ALTCAT_1.brace1 A arr) (XTUPLE_0.triple a b c))
    rw [hb1, hb2, harr_app a b ha hb, harr_app b c hb hc, harr_app a c ha hc]
    simpa [XTUPLE_0.triple, XTUPLE_0.fst3, XTUPLE_0.snd3, XTUPLE_0.thd3,
      XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using hsp
  let K : ALTCAT_1.AltCatStr.{u} := ⟨⟨A, arr, harr_ms⟩, comp, hcomp_bin⟩
  have hKhom : ∀ a b, a ∈ K.carrier → b ∈ K.carrier → ALTCAT_1.homSet K.toAltGraph a b = B a b :=
    fun a b ha hb => harr_app a b ha hb
  have hKtrans : ALTCAT_1.isTransitive K.toAltGraph := by
    intro a b c ha hb hc hab hbc
    rw [hKhom a b ha hb] at hab
    rw [hKhom b c hb hc] at hbc
    rw [hKhom a c ha hc]
    obtain ⟨f, hf⟩ := XBOOLE_0.th7 hab
    obtain ⟨g, hg⟩ := XBOOLE_0.th7 hbc
    exact mem_ne (h1 a b c f g ha hb hc hf hg)
  refine ⟨K, hA, hKtrans, rfl, hKhom, fun a b c ha hb hc _ _ f g hf hg => ?_⟩
  rw [hKhom a b ha hb] at hf
  rw [hKhom b c hb hc] at hg
  change FUNCT_1.apply (FUNCT_1.apply comp (XTUPLE_0.triple a b c)) (TARSKI.pair g f) = C a b c f g
  have ht : XTUPLE_0.triple a b c ∈ ZFMISC_1.product3 A A A :=
    ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨ha, hb⟩, hc⟩
  rw [PBOOLE.msLambda_apply _ ht]
  have hf1 : XTUPLE_0.fst3 (XTUPLE_0.triple a b c) = a := by simp [XTUPLE_0.triple, XTUPLE_0.fst3, XTUPLE_0.fst_pair]
  have hf2 : XTUPLE_0.snd3 (XTUPLE_0.triple a b c) = b := by simp [XTUPLE_0.triple, XTUPLE_0.snd3, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  have hf3 : XTUPLE_0.thd3 (XTUPLE_0.triple a b c) = c := by simp [XTUPLE_0.triple, XTUPLE_0.thd3, XTUPLE_0.snd_pair]
  have hsp := ((hcomp_ex (XTUPLE_0.triple a b c)).choose_spec ht).2
  have hg' : g ∈ B (XTUPLE_0.snd3 (XTUPLE_0.triple a b c)) (XTUPLE_0.thd3 (XTUPLE_0.triple a b c)) := by
    rw [hf2, hf3]; exact hg
  have hf' : f ∈ B (XTUPLE_0.fst3 (XTUPLE_0.triple a b c)) (XTUPLE_0.snd3 (XTUPLE_0.triple a b c)) := by
    rw [hf1, hf2]; exact hf
  exact (hsp g f hg' hf').trans (by rw [hf1, hf2, hf3])

/-- `YELLOW18:sch 2` (`CatAssocSch`). -/
theorem sch_CatAssocSch
    {K : ALTCAT_1.AltCatStr.{u}} (_hKne : K.carrier ≠ (∅ : TarskiSet.{u}))
    (hKt : ALTCAT_1.isTransitive K.toAltGraph)
    (C : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∀ a b c, a ∈ K.carrier → b ∈ K.carrier → c ∈ K.carrier →
      ALTCAT_1.homSet K.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ALTCAT_1.homSet K.toAltGraph b c ≠ (∅ : TarskiSet.{u}) →
      ∀ f g, f ∈ ALTCAT_1.homSet K.toAltGraph a b → g ∈ ALTCAT_1.homSet K.toAltGraph b c →
        ALTCAT_1.comp K a b c g f = C a b c f g)
    (h2 : ∀ a b c d f g h, a ∈ K.carrier → b ∈ K.carrier → c ∈ K.carrier → d ∈ K.carrier →
      f ∈ ALTCAT_1.homSet K.toAltGraph a b → g ∈ ALTCAT_1.homSet K.toAltGraph b c →
      h ∈ ALTCAT_1.homSet K.toAltGraph c d →
      C a c d (C a b c f g) h = C a b d f (C b c d g h)) :
    ALTCAT_1.isAssociative K := by
  intro a b c d ha hb hc hd f g h hf hg hh
  have hgf : ALTCAT_1.comp K a b c g f ∈ ALTCAT_1.homSet K.toAltGraph a c :=
    ALTCAT_1.comp_mem K ha hb hc hg hf (hKt a b c ha hb hc (mem_ne hf) (mem_ne hg))
  have hhg : ALTCAT_1.comp K b c d h g ∈ ALTCAT_1.homSet K.toAltGraph b d :=
    ALTCAT_1.comp_mem K hb hc hd hh hg (hKt b c d hb hc hd (mem_ne hg) (mem_ne hh))
  change ALTCAT_1.comp K a c d h (ALTCAT_1.comp K a b c g f) =
    ALTCAT_1.comp K a b d (ALTCAT_1.comp K b c d h g) f
  rw [h1 a c d ha hc hd (mem_ne hgf) (mem_ne hh) _ h hgf hh,
      h1 a b c ha hb hc (mem_ne hf) (mem_ne hg) f g hf hg,
      h1 a b d ha hb hd (mem_ne hf) (mem_ne hhg) f _ hf hhg,
      h1 b c d hb hc hd (mem_ne hg) (mem_ne hh) g h hg hh]
  exact h2 a b c d f g h ha hb hc hd hf hg hh

/-- `YELLOW18:sch 3` (`CatUnitsSch`). -/
theorem sch_CatUnitsSch
    {K : ALTCAT_1.AltCatStr.{u}} (_hKne : K.carrier ≠ (∅ : TarskiSet.{u}))
    (_hKt : ALTCAT_1.isTransitive K.toAltGraph)
    (C : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∀ a b c, a ∈ K.carrier → b ∈ K.carrier → c ∈ K.carrier →
      ALTCAT_1.homSet K.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ALTCAT_1.homSet K.toAltGraph b c ≠ (∅ : TarskiSet.{u}) →
      ∀ f g, f ∈ ALTCAT_1.homSet K.toAltGraph a b → g ∈ ALTCAT_1.homSet K.toAltGraph b c →
        ALTCAT_1.comp K a b c g f = C a b c f g)
    (h2 : ∀ a, a ∈ K.carrier → ∃ f, f ∈ ALTCAT_1.homSet K.toAltGraph a a ∧
      ∀ b g, b ∈ K.carrier → g ∈ ALTCAT_1.homSet K.toAltGraph a b → C a a b f g = g)
    (h3 : ∀ a, a ∈ K.carrier → ∃ f, f ∈ ALTCAT_1.homSet K.toAltGraph a a ∧
      ∀ b g, b ∈ K.carrier → g ∈ ALTCAT_1.homSet K.toAltGraph b a → C b a a g f = g) :
    ALTCAT_1.isWithUnits K := by
  refine ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨f, hf, hfb⟩ := h3 a ha
    refine ⟨f, hf, fun b hb g hg => ?_⟩
    change ALTCAT_1.comp K b a a f g = g
    rw [h1 b a a hb ha ha (mem_ne hg) (mem_ne hf) g f hg hf]
    exact hfb b g hb hg
  · intro a ha
    obtain ⟨f, hf, hfb⟩ := h2 a ha
    refine ⟨f, hf, fun b hb g hg => ?_⟩
    change ALTCAT_1.comp K a a b g f = g
    rw [h1 a a b ha ha hb (mem_ne hf) (mem_ne hg) f g hf hg]
    exact hfb b g hb hg

/-- `YELLOW18:sch 4` (`CategoryLambda`). -/
theorem sch_CategoryLambda
    (A : TarskiSet.{u}) (hA : A ≠ (∅ : TarskiSet.{u}))
    (B : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (C : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∀ a b c f g, a ∈ A → b ∈ A → c ∈ A → f ∈ B a b → g ∈ B b c → C a b c f g ∈ B a c)
    (h2 : ∀ a b c d f g h, a ∈ A → b ∈ A → c ∈ A → d ∈ A →
      f ∈ B a b → g ∈ B b c → h ∈ B c d → C a c d (C a b c f g) h = C a b d f (C b c d g h))
    (h3 : ∀ a, a ∈ A → ∃ f, f ∈ B a a ∧ ∀ b g, b ∈ A → g ∈ B a b → C a a b f g = g)
    (h4 : ∀ a, a ∈ A → ∃ f, f ∈ B a a ∧ ∀ b g, b ∈ A → g ∈ B b a → C b a a g f = g) :
    ∃ K : ALTCAT_1.AltCatStr.{u},
      K.carrier ≠ (∅ : TarskiSet.{u}) ∧ ALTCAT_3.isCategory K ∧
      K.carrier = A ∧
      (∀ a b, a ∈ K.carrier → b ∈ K.carrier → ALTCAT_1.homSet K.toAltGraph a b = B a b) ∧
      ∀ a b c, a ∈ K.carrier → b ∈ K.carrier → c ∈ K.carrier →
        ALTCAT_1.homSet K.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ALTCAT_1.homSet K.toAltGraph b c ≠ (∅ : TarskiSet.{u}) →
        ∀ f g, f ∈ ALTCAT_1.homSet K.toAltGraph a b → g ∈ ALTCAT_1.homSet K.toAltGraph b c →
          ALTCAT_1.comp K a b c g f = C a b c f g := by
  obtain ⟨K, hKne, hKt, hKc, hKhom, hKcomp⟩ := sch_AltCatStrLambda A hA B C h1
  have hKassoc : ALTCAT_1.isAssociative K :=
    sch_CatAssocSch hKne hKt C hKcomp (fun a b c d f g h ha hb hc hd hf hg hh => by
      rw [hKhom a b ha hb] at hf; rw [hKhom b c hb hc] at hg; rw [hKhom c d hc hd] at hh
      exact h2 a b c d f g h (hKc ▸ ha) (hKc ▸ hb) (hKc ▸ hc) (hKc ▸ hd) hf hg hh)
  have hKunits : ALTCAT_1.isWithUnits K :=
    sch_CatUnitsSch hKne hKt C hKcomp
      (fun a ha => by
        obtain ⟨f, hf, hfb⟩ := h3 a (hKc ▸ ha)
        refine ⟨f, (hKhom a a ha ha).symm ▸ hf, fun b g hb hg => ?_⟩
        rw [hKhom a b ha hb] at hg
        exact hfb b g (hKc ▸ hb) hg)
      (fun a ha => by
        obtain ⟨f, hf, hfb⟩ := h4 a (hKc ▸ ha)
        refine ⟨f, (hKhom a a ha ha).symm ▸ hf, fun b g hb hg => ?_⟩
        rw [hKhom b a hb ha] at hg
        exact hfb b g (hKc ▸ hb) hg)
  exact ⟨K, hKne, ⟨hKt, hKassoc, hKunits⟩, hKc, hKhom, hKcomp⟩

/-- `YELLOW18:sch 5` (`CategoryLambdaUniq`). -/
theorem sch_CategoryLambdaUniq
    (A : TarskiSet.{u}) (_hA : A ≠ (∅ : TarskiSet.{u}))
    (B : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (C : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    {C1 C2 : ALTCAT_1.AltCatStr.{u}}
    (_hC1ne : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC1t : ALTCAT_1.isTransitive C1.toAltGraph)
    (_hC2ne : C2.carrier ≠ (∅ : TarskiSet.{u})) (hC2t : ALTCAT_1.isTransitive C2.toAltGraph)
    (h1c : C1.carrier = A)
    (h1h : ∀ a b, a ∈ C1.carrier → b ∈ C1.carrier → ALTCAT_1.homSet C1.toAltGraph a b = B a b)
    (h1m : ∀ a b c, a ∈ C1.carrier → b ∈ C1.carrier → c ∈ C1.carrier →
      ALTCAT_1.homSet C1.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ALTCAT_1.homSet C1.toAltGraph b c ≠ (∅ : TarskiSet.{u}) →
      ∀ f g, f ∈ ALTCAT_1.homSet C1.toAltGraph a b → g ∈ ALTCAT_1.homSet C1.toAltGraph b c →
        ALTCAT_1.comp C1 a b c g f = C a b c f g)
    (h2c : C2.carrier = A)
    (h2h : ∀ a b, a ∈ C2.carrier → b ∈ C2.carrier → ALTCAT_1.homSet C2.toAltGraph a b = B a b)
    (h2m : ∀ a b c, a ∈ C2.carrier → b ∈ C2.carrier → c ∈ C2.carrier →
      ALTCAT_1.homSet C2.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ALTCAT_1.homSet C2.toAltGraph b c ≠ (∅ : TarskiSet.{u}) →
      ∀ f g, f ∈ ALTCAT_1.homSet C2.toAltGraph a b → g ∈ ALTCAT_1.homSet C2.toAltGraph b c →
        ALTCAT_1.comp C2 a b c g f = C a b c f g) :
    C1 = C2 := by
  have hcar : C1.carrier = C2.carrier := h1c.trans h2c.symm
  have harr : C1.Arrows = C2.Arrows := by
    apply FUNCT_1.th2 C1.arrows_mss.1 C2.arrows_mss.1
    · rw [C1.arrows_mss.2, C2.arrows_mss.2, hcar]
    · intro p hp
      rw [C1.arrows_mss.2] at hp
      rcases (ZFMISC_1.def2 C1.carrier C1.carrier p).mp hp with ⟨a, b, ha, hb, rfl⟩
      exact (h1h a b ha hb).trans (h2h a b (hcar ▸ ha) (hcar ▸ hb)).symm
  have hcomp : C1.Comp = C2.Comp := by
    apply FUNCT_1.th2 C1.comp_bin.1.1 C2.comp_bin.1.1
    · rw [C1.comp_bin.1.2, C2.comp_bin.1.2, hcar]
    · intro p hp
      rw [C1.comp_bin.1.2] at hp
      rcases (ZFMISC_1.def2 (ZFMISC_1.product C1.carrier C1.carrier) C1.carrier p).mp hp with ⟨ab, c, hab, hc, rfl⟩
      rcases (ZFMISC_1.def2 C1.carrier C1.carrier ab).mp hab with ⟨a, b, ha, hb, rfl⟩
      have ha2 : a ∈ C2.carrier := hcar ▸ ha
      have hb2 : b ∈ C2.carrier := hcar ▸ hb
      have hc2 : c ∈ C2.carrier := hcar ▸ hc
      have hf1 := ALTCAT_1.binComp_component C1.comp_bin ha hb hc
      have hf2 := ALTCAT_1.binComp_component C2.comp_bin ha2 hb2 hc2
      change ALTCAT_1.compAt C1 a b c = ALTCAT_1.compAt C2 a b c
      by_cases hab_ne : ALTCAT_1.homSet C1.toAltGraph a b = (∅ : TarskiSet.{u})
      · have he1 : ALTCAT_1.compAt C1 a b c = (∅ : TarskiSet.{u}) := by
          apply eq_empty_of_forall; intro x hx
          have hsub := hf1.1.2 x hx
          rcases (ZFMISC_1.def2 _ _ x).mp hsub with ⟨q, _, hq, _, _⟩
          rcases (ZFMISC_1.def2 _ _ q).mp hq with ⟨_, f, _, hf, _⟩
          change f ∈ ALTCAT_1.homSet C1.toAltGraph a b at hf
          rw [hab_ne] at hf; exact (XBOOLE_0.empty_iff f).mp hf
        have hab2_eq : ALTCAT_1.homSet C2.toAltGraph a b = (∅ : TarskiSet.{u}) := by
          rw [h2h a b ha2 hb2, ← h1h a b ha hb, hab_ne]
        have he2 : ALTCAT_1.compAt C2 a b c = (∅ : TarskiSet.{u}) := by
          apply eq_empty_of_forall; intro x hx
          have hsub := hf2.1.2 x hx
          rcases (ZFMISC_1.def2 _ _ x).mp hsub with ⟨q, _, hq, _, _⟩
          rcases (ZFMISC_1.def2 _ _ q).mp hq with ⟨_, f, _, hf, _⟩
          change f ∈ ALTCAT_1.homSet C2.toAltGraph a b at hf
          rw [hab2_eq] at hf; exact (XBOOLE_0.empty_iff f).mp hf
        exact he1.trans he2.symm
      · by_cases hbc_ne : ALTCAT_1.homSet C1.toAltGraph b c = (∅ : TarskiSet.{u})
        · have he1 : ALTCAT_1.compAt C1 a b c = (∅ : TarskiSet.{u}) := by
            apply eq_empty_of_forall; intro x hx
            have hsub := hf1.1.2 x hx
            rcases (ZFMISC_1.def2 _ _ x).mp hsub with ⟨q, _, hq, _, _⟩
            rcases (ZFMISC_1.def2 _ _ q).mp hq with ⟨g, _, hg, _, _⟩
            change g ∈ ALTCAT_1.homSet C1.toAltGraph b c at hg
            rw [hbc_ne] at hg; exact (XBOOLE_0.empty_iff g).mp hg
          have hbc2_eq : ALTCAT_1.homSet C2.toAltGraph b c = (∅ : TarskiSet.{u}) := by
            rw [h2h b c hb2 hc2, ← h1h b c hb hc, hbc_ne]
          have he2 : ALTCAT_1.compAt C2 a b c = (∅ : TarskiSet.{u}) := by
            apply eq_empty_of_forall; intro x hx
            have hsub := hf2.1.2 x hx
            rcases (ZFMISC_1.def2 _ _ x).mp hsub with ⟨q, _, hq, _, _⟩
            rcases (ZFMISC_1.def2 _ _ q).mp hq with ⟨g, _, hg, _, _⟩
            change g ∈ ALTCAT_1.homSet C2.toAltGraph b c at hg
            rw [hbc2_eq] at hg; exact (XBOOLE_0.empty_iff g).mp hg
          exact he1.trans he2.symm
        · have hac_ne : ALTCAT_1.homSet C1.toAltGraph a c ≠ (∅ : TarskiSet.{u}) :=
            hC1t a b c ha hb hc hab_ne hbc_ne
          have hab2_ne : ALTCAT_1.homSet C2.toAltGraph a b ≠ (∅ : TarskiSet.{u}) := by
            rw [h2h a b ha2 hb2, ← h1h a b ha hb]; exact hab_ne
          have hbc2_ne : ALTCAT_1.homSet C2.toAltGraph b c ≠ (∅ : TarskiSet.{u}) := by
            rw [h2h b c hb2 hc2, ← h1h b c hb hc]; exact hbc_ne
          have hac2_ne : ALTCAT_1.homSet C2.toAltGraph a c ≠ (∅ : TarskiSet.{u}) :=
            hC2t a b c ha2 hb2 hc2 hab2_ne hbc2_ne
          apply FUNCT_1.th2 hf1.1.1 hf2.1.1
          · rw [hf1.2.1 hac_ne, hf2.2.1 hac2_ne]
            change ZFMISC_1.product (ALTCAT_1.homSet C1.toAltGraph b c) (ALTCAT_1.homSet C1.toAltGraph a b) =
              ZFMISC_1.product (ALTCAT_1.homSet C2.toAltGraph b c) (ALTCAT_1.homSet C2.toAltGraph a b)
            rw [h1h a b ha hb, h1h b c hb hc, h2h a b ha2 hb2, h2h b c hb2 hc2]
          · intro q hq
            rw [hf1.2.1 hac_ne] at hq
            rcases (ZFMISC_1.def2 _ _ q).mp hq with ⟨g, f, hg, hf, rfl⟩
            have hf2m : f ∈ ALTCAT_1.homSet C2.toAltGraph a b := by
              rw [h2h a b ha2 hb2, ← h1h a b ha hb]; exact hf
            have hg2m : g ∈ ALTCAT_1.homSet C2.toAltGraph b c := by
              rw [h2h b c hb2 hc2, ← h1h b c hb hc]; exact hg
            exact (h1m a b c ha hb hc hab_ne hbc_ne f g hf hg).trans
              (h2m a b c ha2 hb2 hc2 hab2_ne hbc2_ne f g hf2m hg2m).symm
  cases C1 with | mk g1 comp1 bin1 =>
    cases C2 with | mk g2 comp2 bin2 =>
      cases g1 with | mk car1 arr1 ams1 =>
        cases g2 with | mk car2 arr2 ams2 =>
          dsimp only at hcar harr hcomp
          subst hcar; subst harr; subst hcomp; rfl

/-- `YELLOW18:sch 6` (`CategoryQuasiLambda`). -/
theorem sch_CategoryQuasiLambda
    (A : TarskiSet.{u}) (hA : A ≠ (∅ : TarskiSet.{u}))
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (B : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (C : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∀ a b c f g, a ∈ A → b ∈ A → c ∈ A →
      f ∈ B a b → P a b f → g ∈ B b c → P b c g → C a b c f g ∈ B a c ∧ P a c (C a b c f g))
    (h2 : ∀ a b c d f g h, a ∈ A → b ∈ A → c ∈ A → d ∈ A →
      f ∈ B a b → P a b f → g ∈ B b c → P b c g → h ∈ B c d → P c d h →
      C a c d (C a b c f g) h = C a b d f (C b c d g h))
    (h3 : ∀ a, a ∈ A → ∃ f, f ∈ B a a ∧ P a a f ∧
      ∀ b g, b ∈ A → g ∈ B a b → P a b g → C a a b f g = g)
    (h4 : ∀ a, a ∈ A → ∃ f, f ∈ B a a ∧ P a a f ∧
      ∀ b g, b ∈ A → g ∈ B b a → P b a g → C b a a g f = g) :
    ∃ K : ALTCAT_1.AltCatStr.{u},
      K.carrier ≠ (∅ : TarskiSet.{u}) ∧ ALTCAT_3.isCategory K ∧
      K.carrier = A ∧
      (∀ a b, a ∈ K.carrier → b ∈ K.carrier →
        ∀ f, f ∈ ALTCAT_1.homSet K.toAltGraph a b ↔ f ∈ B a b ∧ P a b f) ∧
      ∀ a b c, a ∈ K.carrier → b ∈ K.carrier → c ∈ K.carrier →
        ALTCAT_1.homSet K.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ALTCAT_1.homSet K.toAltGraph b c ≠ (∅ : TarskiSet.{u}) →
        ∀ f g, f ∈ ALTCAT_1.homSet K.toAltGraph a b → g ∈ ALTCAT_1.homSet K.toAltGraph b c →
          ALTCAT_1.comp K a b c g f = C a b c f g := by
  let B' := fun a b => sepSet (B a b) (fun f => P a b f)
  have hB' : ∀ a b f, f ∈ B' a b ↔ f ∈ B a b ∧ P a b f :=
    fun a b f => mem_sepSet
  obtain ⟨K, hKne, hKcat, hKc, hKhom, hKcomp⟩ := sch_CategoryLambda A hA B' C
    (fun a b c f g ha hb hc hf hg => (hB' a c _).mpr (h1 a b c f g ha hb hc
      ((hB' a b f).mp hf).1 ((hB' a b f).mp hf).2 ((hB' b c g).mp hg).1 ((hB' b c g).mp hg).2))
    (fun a b c d f g h ha hb hc hd hf hg hh => h2 a b c d f g h ha hb hc hd
      ((hB' a b f).mp hf).1 ((hB' a b f).mp hf).2 ((hB' b c g).mp hg).1 ((hB' b c g).mp hg).2
      ((hB' c d h).mp hh).1 ((hB' c d h).mp hh).2)
    (fun a ha => let ⟨f, hf, hpf, hfb⟩ := h3 a ha;
      ⟨f, (hB' a a f).mpr ⟨hf, hpf⟩, fun b g hb hg =>
        hfb b g hb ((hB' a b g).mp hg).1 ((hB' a b g).mp hg).2⟩)
    (fun a ha => let ⟨f, hf, hpf, hfb⟩ := h4 a ha;
      ⟨f, (hB' a a f).mpr ⟨hf, hpf⟩, fun b g hb hg =>
        hfb b g hb ((hB' b a g).mp hg).1 ((hB' b a g).mp hg).2⟩)
  refine ⟨K, hKne, hKcat, hKc, fun a b ha hb f => ?_, hKcomp⟩
  rw [hKhom a b ha hb]; exact hB' a b f

/-- Cluster registration: for a function-yielding function `f`, `f.(a, b, c)` is a function. -/
theorem reg_funcYielding_triple {f a b c : TarskiSet.{u}}
    (_hf : FUNCT_1.isFunction f) (hfy : FUNCOP_1.isFunctionYielding f) :
    FUNCT_1.isFunction (FUNCT_1.apply f (XTUPLE_0.triple a b c)) := by
  by_cases hdom : XTUPLE_0.triple a b c ∈ RELAT_1.dom f
  · exact hfy _ hdom
  · rw [FUNCT_1.apply_of_not_mem hdom]; exact FUNCT_1.empty_isFunction

/-- `YELLOW18:sch 7` (`SubcategoryEx`). -/
theorem sch_SubcategoryEx
    {A : ALTCAT_1.AltCatStr.{u}} (_hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A)
    (P : TarskiSet.{u} → Prop) (Q : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (h1 : ∃ a, a ∈ A.carrier ∧ P a)
    (h2 : ∀ a b c, a ∈ A.carrier → b ∈ A.carrier → c ∈ A.carrier →
      P a → P b → P c →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ALTCAT_1.homSet A.toAltGraph b c ≠ (∅ : TarskiSet.{u}) →
      ∀ f g, f ∈ ALTCAT_1.homSet A.toAltGraph a b → g ∈ ALTCAT_1.homSet A.toAltGraph b c →
        Q a b f → Q b c g → Q a c (ALTCAT_1.comp A a b c g f))
    (h3 : ∀ a, a ∈ A.carrier → P a → Q a a (ALTCAT_1.idm A a)) :
    ∃ B : ALTCAT_1.AltCatStr.{u},
      B.carrier ≠ (∅ : TarskiSet.{u}) ∧ ALTCAT_2.isSubcategory A B ∧
      (∀ a, a ∈ A.carrier → (a ∈ B.carrier ↔ P a)) ∧
      ∀ a b, a ∈ A.carrier → b ∈ A.carrier → a ∈ B.carrier → b ∈ B.carrier →
        ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b →
          (f ∈ ALTCAT_1.homSet B.toAltGraph a b ↔ Q a b f) := by
  let O := sepSet A.carrier P
  have hO : ∀ a, a ∈ O ↔ a ∈ A.carrier ∧ P a := fun _ => mem_sepSet
  have hOne : O ≠ (∅ : TarskiSet.{u}) := by
    rcases h1 with ⟨a, ha, hpa⟩; exact mem_ne ((hO a).mpr ⟨ha, hpa⟩)
  obtain ⟨B, hBne, hBcat, hBc, hBhom, hBcomp⟩ := sch_CategoryQuasiLambda O hOne Q
    (fun a b => ALTCAT_1.homSet A.toAltGraph a b)
    (fun a b c f g => ALTCAT_1.comp A a b c g f)
    (fun a b c f g ha hb hc hf hqf hg hqg =>
      ⟨ALTCAT_1.comp_mem A ((hO a).mp ha).1 ((hO b).mp hb).1 ((hO c).mp hc).1 hg hf
         (hAcat.1 a b c ((hO a).mp ha).1 ((hO b).mp hb).1 ((hO c).mp hc).1 (mem_ne hf) (mem_ne hg)),
       h2 a b c ((hO a).mp ha).1 ((hO b).mp hb).1 ((hO c).mp hc).1
         ((hO a).mp ha).2 ((hO b).mp hb).2 ((hO c).mp hc).2 (mem_ne hf) (mem_ne hg) f g hf hg hqf hqg⟩)
    (fun a b c d f g h ha hb hc hd hf _ hg _ hh _ =>
      hAcat.2.1 a b c d ((hO a).mp ha).1 ((hO b).mp hb).1 ((hO c).mp hc).1 ((hO d).mp hd).1 f g h hf hg hh)
    (fun a ha => by
      have haA := ((hO a).mp ha).1
      refine ⟨ALTCAT_1.idm A a, ALTCAT_1.th19 hAcat.2.2 haA, h3 a haA ((hO a).mp ha).2, fun b g hb hg _ => ?_⟩
      exact (ALTCAT_1.idm_spec hAcat.2.2 haA).2 b ((hO b).mp hb).1 (mem_ne hg) g hg)
    (fun a ha => by
      have haA := ((hO a).mp ha).1
      refine ⟨ALTCAT_1.idm A a, ALTCAT_1.th19 hAcat.2.2 haA, h3 a haA ((hO a).mp ha).2, fun b g hb hg _ => ?_⟩
      exact ALTCAT_1.idm_left hAcat.2.2 ((hO b).mp hb).1 haA (mem_ne hg) hg)
  have hBcar_sub : B.carrier ⊆ A.carrier := fun a ha => ((hO a).mp (hBc ▸ ha)).1
  have hBarr_sub : ALTCAT_2.ccSub B.Arrows A.Arrows := by
    refine ⟨?_, fun p hp => ?_⟩
    · rw [B.arrows_mss.2, A.arrows_mss.2]
      intro p hp
      rcases (ZFMISC_1.def2 B.carrier B.carrier p).mp hp with ⟨a, b, ha, hb, rfl⟩
      exact ZFMISC_1.th87.mpr ⟨hBcar_sub a ha, hBcar_sub b hb⟩
    · rw [B.arrows_mss.2] at hp
      rcases (ZFMISC_1.def2 B.carrier B.carrier p).mp hp with ⟨a, b, ha, hb, rfl⟩
      intro f hf
      exact ((hBhom a b ha hb f).mp hf).1
  have hBcomp_sub : ALTCAT_2.ccSub B.Comp A.Comp := by
    refine ⟨?_, fun p hp => ?_⟩
    · rw [B.comp_bin.1.2, A.comp_bin.1.2]
      intro p hp
      rcases (ZFMISC_1.def2 (ZFMISC_1.product B.carrier B.carrier) B.carrier p).mp hp with ⟨ab, c, hab, hc, rfl⟩
      rcases (ZFMISC_1.def2 B.carrier B.carrier ab).mp hab with ⟨a, b, ha, hb, rfl⟩
      exact ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hBcar_sub a ha, hBcar_sub b hb⟩, hBcar_sub c hc⟩
    · rw [B.comp_bin.1.2] at hp
      rcases (ZFMISC_1.def2 (ZFMISC_1.product B.carrier B.carrier) B.carrier p).mp hp with ⟨ab, c, hab, hc, rfl⟩
      rcases (ZFMISC_1.def2 B.carrier B.carrier ab).mp hab with ⟨a, b, ha, hb, rfl⟩
      have haA := hBcar_sub a ha
      have hbA := hBcar_sub b hb
      have hcA := hBcar_sub c hc
      have hfnB := ALTCAT_1.binComp_component B.comp_bin ha hb hc
      have hfnA := ALTCAT_1.binComp_component A.comp_bin haA hbA hcA
      intro pair_gf hmem
      rcases hfnB.1.1.1 pair_gf hmem with ⟨q, y, rfl⟩
      have hqdom : q ∈ RELAT_1.dom (ALTCAT_1.compAt B a b c) := (RELAT_1.dom_iff _ q).mpr ⟨y, hmem⟩
      have hqprod : q ∈ ZFMISC_1.product (ALTCAT_1.homSet B.toAltGraph b c) (ALTCAT_1.homSet B.toAltGraph a b) :=
        (ZFMISC_1.th87.mp (hfnB.1.2 _ hmem)).1
      rcases (ZFMISC_1.def2 _ _ q).mp hqprod with ⟨g, f, hg, hf, rfl⟩
      have hy : y = ALTCAT_1.comp B a b c g f := ((FUNCT_1.th1 hfnB.1.1.2).mp hmem).2
      have hfA : f ∈ ALTCAT_1.homSet A.toAltGraph a b := ((hBhom a b ha hb f).mp hf).1
      have hgA : g ∈ ALTCAT_1.homSet A.toAltGraph b c := ((hBhom b c hb hc g).mp hg).1
      have hyA : y = ALTCAT_1.comp A a b c g f := hy.trans (hBcomp a b c ha hb hc (mem_ne hf) (mem_ne hg) f g hf hg)
      have hqdomA : TARSKI.pair g f ∈ RELAT_1.dom (ALTCAT_1.compAt A a b c) := by
        change TARSKI.pair g f ∈ RELAT_1.dom (FUNCT_1.apply A.Comp (XTUPLE_0.triple a b c))
        rw [hfnA.2.1 (hAcat.1 a b c haA hbA hcA (mem_ne hfA) (mem_ne hgA))]
        exact ZFMISC_1.th87.mpr ⟨hgA, hfA⟩
      exact (FUNCT_1.th1 hfnA.1.1.2).mpr ⟨hqdomA, hyA⟩
  have hSubStr : ALTCAT_2.isSubCatStr A B := ⟨hBcar_sub, hBarr_sub, hBcomp_sub⟩
  have hIdInh : ALTCAT_2.isIdInheriting A B := fun a ha => by
    have haO := hBc ▸ ha
    exact (hBhom a a ha ha _).mpr ⟨ALTCAT_1.th19 hAcat.2.2 ((hO a).mp haO).1, h3 a ((hO a).mp haO).1 ((hO a).mp haO).2⟩
  refine ⟨B, hBne, ⟨hSubStr, hIdInh, hBcat.1⟩, fun a ha => ?_, fun a b _ _ haB hbB _ f hfA => ?_⟩
  · rw [hBc, hO a]; exact ⟨fun h => h.2, fun hp => ⟨ha, hp⟩⟩
  · exact ⟨fun h => ((hBhom a b haB hbB f).mp h).2, fun hq => (hBhom a b haB hbB f).mpr ⟨hfA, hq⟩⟩

/-- `YELLOW18:sch 8` (`CovariantFunctorLambda`). -/
theorem sch_CovariantFunctorLambda
    {A B : ALTCAT_1.AltCatStr.{u}}
    (_hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (_hAcat : ALTCAT_3.isCategory A) (_hBcat : ALTCAT_3.isCategory B)
    (O : TarskiSet.{u} → TarskiSet.{u})
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∀ a, a ∈ A.carrier → O a ∈ B.carrier)
    (h2 : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b → F a b f ∈ ALTCAT_1.homSet B.toAltGraph (O a) (O b))
    (h3 : ∀ a b c, a ∈ A.carrier → b ∈ A.carrier → c ∈ A.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ALTCAT_1.homSet A.toAltGraph b c ≠ (∅ : TarskiSet.{u}) →
      ∀ f g, f ∈ ALTCAT_1.homSet A.toAltGraph a b → g ∈ ALTCAT_1.homSet A.toAltGraph b c →
        F a c (ALTCAT_1.comp A a b c g f) = ALTCAT_1.comp B (O a) (O b) (O c) (F b c g) (F a b f))
    (h4 : ∀ a, a ∈ A.carrier → F a a (ALTCAT_1.idm A a) = ALTCAT_1.idm B (O a)) :
    ∃ G : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph,
      FUNCTOR0.isFunctor G ∧ FUNCTOR0.isCovariantFunctor G ∧
      (∀ a, a ∈ A.carrier → FUNCTOR0.objMap G.toBimapStr a = O a) ∧
      ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
        ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b → FUNCTOR0.morphMap G a b f = F a b f := by
  obtain ⟨fo, hfo_fn, hfo_app⟩ := func_from_rule A.carrier B.carrier O h1
  let om := FUNCT_3.productFunc fo fo
  have hom_bif : FUNCTOR0.isBifunction A.carrier B.carrier om :=
    FUNCT_3.th74 hfo_fn hfo_fn
  have hom_cov : FUNCTOR0.isCovariantBif A.carrier B.carrier om := ⟨fo, hfo_fn, rfl⟩
  have hom_app : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      FUNCT_1.apply om (TARSKI.pair a b) = TARSKI.pair (O a) (O b) := by
    intro a b ha hb
    have hdom : RELAT_1.dom fo = A.carrier := hfo_fn.2.1 hBne
    exact (FUNCT_3.def8 (hdom ▸ ha) (hdom ▸ hb)).trans (by rw [hfo_app a ha, hfo_app b hb])
  have hmm_ex : ∀ p, ∃ m,
      (p ∈ ZFMISC_1.product A.carrier A.carrier →
        FUNCT_2.isFunctionOf m (FUNCT_1.apply A.Arrows p)
          (FUNCT_1.apply (RELAT_1.comp om B.Arrows) p) ∧
        ∀ f, f ∈ FUNCT_1.apply A.Arrows p →
          FUNCT_1.apply m f = F (XTUPLE_0.fst p) (XTUPLE_0.snd p) f) := by
    intro p
    by_cases hp : p ∈ ZFMISC_1.product A.carrier A.carrier
    · rcases (ZFMISC_1.def2 A.carrier A.carrier p).mp hp with ⟨a, b, ha, hb, rfl⟩
      have hcomp_app : FUNCT_1.apply (RELAT_1.comp om B.Arrows) (TARSKI.pair a b) =
          ALTCAT_1.homSet B.toAltGraph (O a) (O b) := by
        have hdom_om : TARSKI.pair a b ∈ RELAT_1.dom om := by
          rw [hom_bif.2.1 (prod_ne hBne hBne)]; exact hp
        rw [FUNCT_1.th13 hom_bif.1.1.2 B.arrows_mss.1.2 hdom_om, hom_app a b ha hb]; rfl
      obtain ⟨m, hm_fn, hm_app⟩ := func_from_rule
        (ALTCAT_1.homSet A.toAltGraph a b) (ALTCAT_1.homSet B.toAltGraph (O a) (O b))
        (fun f => F a b f) (fun f hf => h2 a b ha hb (mem_ne hf) f hf)
      refine ⟨m, fun _ => ?_⟩
      rw [hcomp_app]
      refine ⟨hm_fn, fun f hf => ?_⟩; rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]; exact hm_app f hf
    · exact ⟨∅, fun h => False.elim (hp h)⟩
  let mm := PBOOLE.msLambda (ZFMISC_1.product A.carrier A.carrier) (fun p => (hmm_ex p).choose)
  have hmm_ut : FUNCTOR0.isMSUnTrans (ZFMISC_1.product A.carrier A.carrier)
      (ZFMISC_1.product B.carrier B.carrier) om A.Arrows B.Arrows mm := by
    rw [FUNCTOR0.def4 (prod_ne hBne hBne)]
    refine ⟨PBOOLE.msLambda_isManySortedSet _ _, fun p hp => ?_⟩
    rw [PBOOLE.msLambda_apply _ hp]
    exact ((hmm_ex p).choose_spec hp).1
  let G : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph := ⟨⟨om, hom_bif⟩, mm, hmm_ut⟩
  have hGobj : ∀ a, a ∈ A.carrier → FUNCTOR0.objMap G.toBimapStr a = O a := fun a ha => by
    unfold FUNCTOR0.objMap; dsimp only [G]
    rw [hom_app a a ha ha, XTUPLE_0.fst_pair]
  have hGmorph : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b → FUNCTOR0.morphMap G a b f = F a b f := by
    intro a b ha hb _ f hf
    change FUNCT_1.apply (FUNCT_1.apply mm (TARSKI.pair a b)) f = F a b f
    have hp : TARSKI.pair a b ∈ ZFMISC_1.product A.carrier A.carrier := ZFMISC_1.th87.mpr ⟨ha, hb⟩
    rw [PBOOLE.msLambda_apply _ hp]
    simpa [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using ((hmm_ex (TARSKI.pair a b)).choose_spec hp).2 f hf
  have hGfeas : FUNCTOR0.isFeasible G.toBimapStr := by
    intro a b ha hb hab
    obtain ⟨f, hf⟩ := XBOOLE_0.th7 hab
    change FUNCT_1.apply B.Arrows (FUNCT_1.apply om (TARSKI.pair a b)) ≠ (∅ : TarskiSet.{u})
    rw [hom_app a b ha hb]
    exact mem_ne (h2 a b ha hb hab f hf)
  have hGid : FUNCTOR0.isIdPreserving G := fun a ha => by
    have hid := ALTCAT_1.th19 _hAcat.2.2 ha
    rw [hGmorph a a ha ha (mem_ne hid) _ hid, hGobj a ha]
    exact h4 a ha
  have hGcp : FUNCTOR0.isCompPreserving G := by
    intro a b c f g ha hb hc hf hg
    refine ⟨F a b f, F b c g,
      (hGobj a ha).symm ▸ (hGobj b hb).symm ▸ h2 a b ha hb (mem_ne hf) f hf,
      (hGobj b hb).symm ▸ (hGobj c hc).symm ▸ h2 b c hb hc (mem_ne hg) g hg,
      (hGmorph a b ha hb (mem_ne hf) f hf).symm,
      (hGmorph b c hb hc (mem_ne hg) g hg).symm, ?_⟩
    have hgf := ALTCAT_1.comp_mem A ha hb hc hg hf (_hAcat.1 a b c ha hb hc (mem_ne hf) (mem_ne hg))
    rw [hGmorph a c ha hc (mem_ne hgf) _ hgf, hGobj a ha, hGobj b hb, hGobj c hc]
    exact h3 a b c ha hb hc (mem_ne hf) (mem_ne hg) f g hf hg
  exact ⟨G, ⟨hGfeas, hGid, Or.inl ⟨hom_cov, hGcp⟩⟩, ⟨hom_cov, hGcp⟩, hGobj, hGmorph⟩

/-- `YELLOW18:1` (`Th1`) — uniqueness of covariant functors determined by object and morphism maps. -/
theorem th1 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (_hAcat : ALTCAT_3.isCategory A) (_hBcat : ALTCAT_3.isCategory B)
    {F G : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hFcov : FUNCTOR0.isCovariantFunctor F)
    (hG : FUNCTOR0.isFunctor G) (hGcov : FUNCTOR0.isCovariantFunctor G)
    (hobj : ∀ a, a ∈ A.carrier → FUNCTOR0.objMap F.toBimapStr a = FUNCTOR0.objMap G.toBimapStr a)
    (hmorph : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b →
        FUNCTOR0.morphMap F a b f = FUNCTOR0.morphMap G a b f) :
    F = G := by
  have hom : F.ObjectMap = G.ObjectMap := by
    apply FUNCT_1.th2 F.objectMap_bif.1.1 G.objectMap_bif.1.1
    · rw [F.objectMap_bif.2.1 (prod_ne hBne hBne), G.objectMap_bif.2.1 (prod_ne hBne hBne)]
    · intro p hp
      rw [F.objectMap_bif.2.1 (prod_ne hBne hBne)] at hp
      rcases (ZFMISC_1.def2 A.carrier A.carrier p).mp hp with ⟨a, b, ha, hb, rfl⟩
      rw [FUNCTOR0.th22 hAne hBne F.toBimapStr hFcov.1 ha hb,
          FUNCTOR0.th22 hAne hBne G.toBimapStr hGcov.1 ha hb, hobj a ha, hobj b hb]
  have hmm : F.MorphMap = G.MorphMap := by
    have hFm := (FUNCTOR0.def4 (prod_ne hBne hBne)).mp F.morphMap_untrans
    have hGm := (FUNCTOR0.def4 (prod_ne hBne hBne)).mp G.morphMap_untrans
    apply FUNCT_1.th2 hFm.1.1 hGm.1.1
    · rw [hFm.1.2, hGm.1.2]
    · intro p hp
      rw [hFm.1.2] at hp
      rcases (ZFMISC_1.def2 A.carrier A.carrier p).mp hp with ⟨a, b, ha, hb, rfl⟩
      have hFp := hFm.2 (TARSKI.pair a b) hp
      have hGp := hGm.2 (TARSKI.pair a b) hp
      by_cases hab : ALTCAT_1.homSet A.toAltGraph a b = (∅ : TarskiSet.{u})
      · have he1 : FUNCT_1.apply F.MorphMap (TARSKI.pair a b) = (∅ : TarskiSet.{u}) := by
          apply eq_empty_of_forall; intro x hx
          rcases (ZFMISC_1.def2 _ _ x).mp (hFp.1.2 x hx) with ⟨f, _, hf, _, _⟩
          change f ∈ ALTCAT_1.homSet A.toAltGraph a b at hf
          rw [hab] at hf; exact (XBOOLE_0.empty_iff f).mp hf
        have he2 : FUNCT_1.apply G.MorphMap (TARSKI.pair a b) = (∅ : TarskiSet.{u}) := by
          apply eq_empty_of_forall; intro x hx
          rcases (ZFMISC_1.def2 _ _ x).mp (hGp.1.2 x hx) with ⟨f, _, hf, _, _⟩
          change f ∈ ALTCAT_1.homSet A.toAltGraph a b at hf
          rw [hab] at hf; exact (XBOOLE_0.empty_iff f).mp hf
        exact he1.trans he2.symm
      · have hcodF : FUNCT_1.apply (RELAT_1.comp F.ObjectMap B.Arrows) (TARSKI.pair a b) ≠ (∅ : TarskiSet.{u}) := by
          have hdom_om : TARSKI.pair a b ∈ RELAT_1.dom F.ObjectMap := by
            rw [F.objectMap_bif.2.1 (prod_ne hBne hBne)]; exact hp
          rw [FUNCT_1.th13 F.objectMap_bif.1.1.2 B.arrows_mss.1.2 hdom_om]
          exact hF.1 a b ha hb hab
        have hcodG : FUNCT_1.apply (RELAT_1.comp G.ObjectMap B.Arrows) (TARSKI.pair a b) ≠ (∅ : TarskiSet.{u}) := by
          rw [← hom]; exact hcodF
        apply FUNCT_1.th2 hFp.1.1 hGp.1.1
        · rw [hFp.2.1 hcodF, hGp.2.1 hcodG]
        · intro f hf
          rw [hFp.2.1 hcodF] at hf
          exact hmorph a b ha hb hab f hf
  cases F with | mk bf mf umf =>
    cases G with | mk bg mg umg =>
      cases bf with | mk omf hbif =>
        cases bg with | mk omg hbig =>
          dsimp only at hom hmm; subst hom; subst hmm; rfl

/-- `YELLOW18:sch 9` (`ContravariantFunctorLambda`). -/
theorem sch_ContravariantFunctorLambda
    {A B : ALTCAT_1.AltCatStr.{u}}
    (_hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (_hAcat : ALTCAT_3.isCategory A) (_hBcat : ALTCAT_3.isCategory B)
    (O : TarskiSet.{u} → TarskiSet.{u})
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∀ a, a ∈ A.carrier → O a ∈ B.carrier)
    (h2 : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b → F a b f ∈ ALTCAT_1.homSet B.toAltGraph (O b) (O a))
    (h3 : ∀ a b c, a ∈ A.carrier → b ∈ A.carrier → c ∈ A.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ALTCAT_1.homSet A.toAltGraph b c ≠ (∅ : TarskiSet.{u}) →
      ∀ f g, f ∈ ALTCAT_1.homSet A.toAltGraph a b → g ∈ ALTCAT_1.homSet A.toAltGraph b c →
        F a c (ALTCAT_1.comp A a b c g f) = ALTCAT_1.comp B (O c) (O b) (O a) (F a b f) (F b c g))
    (h4 : ∀ a, a ∈ A.carrier → F a a (ALTCAT_1.idm A a) = ALTCAT_1.idm B (O a)) :
    ∃ G : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph,
      FUNCTOR0.isFunctor G ∧ FUNCTOR0.isContravariantFunctor G ∧
      (∀ a, a ∈ A.carrier → FUNCTOR0.objMap G.toBimapStr a = O a) ∧
      ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
        ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b → FUNCTOR0.morphMap G a b f = F a b f := by
  obtain ⟨fo, hfo_fn, hfo_app⟩ := func_from_rule A.carrier B.carrier O h1
  let om := FUNCT_4.swapDom (FUNCT_3.productFunc fo fo)
  have hpm : FUNCT_2.isFunctionOf (FUNCT_3.productFunc fo fo)
      (ZFMISC_1.product A.carrier A.carrier) (ZFMISC_1.product B.carrier B.carrier) :=
    FUNCT_3.th74 hfo_fn hfo_fn
  have hom_bif : FUNCTOR0.isBifunction A.carrier B.carrier om :=
    FUNCT_4.th49 (prod_ne hBne hBne) hpm
  have hom_con : FUNCTOR0.isContravariantBif A.carrier B.carrier om := ⟨fo, hfo_fn, rfl⟩
  have hom_app : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      FUNCT_1.apply om (TARSKI.pair a b) = TARSKI.pair (O b) (O a) := by
    intro a b ha hb
    have hdom_pm : TARSKI.pair b a ∈ RELAT_1.dom (FUNCT_3.productFunc fo fo) := by
      rw [hpm.2.1 (prod_ne hBne hBne)]; exact ZFMISC_1.th87.mpr ⟨hb, ha⟩
    have hdom_fo : RELAT_1.dom fo = A.carrier := hfo_fn.2.1 hBne
    exact ((FUNCT_4.def2 _).2 b a hdom_pm).trans ((FUNCT_3.def8 (hdom_fo ▸ hb) (hdom_fo ▸ ha)).trans (by rw [hfo_app b hb, hfo_app a ha]))
  have hmm_ex : ∀ p, ∃ m,
      (p ∈ ZFMISC_1.product A.carrier A.carrier →
        FUNCT_2.isFunctionOf m (FUNCT_1.apply A.Arrows p)
          (FUNCT_1.apply (RELAT_1.comp om B.Arrows) p) ∧
        ∀ f, f ∈ FUNCT_1.apply A.Arrows p →
          FUNCT_1.apply m f = F (XTUPLE_0.fst p) (XTUPLE_0.snd p) f) := by
    intro p
    by_cases hp : p ∈ ZFMISC_1.product A.carrier A.carrier
    · rcases (ZFMISC_1.def2 A.carrier A.carrier p).mp hp with ⟨a, b, ha, hb, rfl⟩
      have hcomp_app : FUNCT_1.apply (RELAT_1.comp om B.Arrows) (TARSKI.pair a b) =
          ALTCAT_1.homSet B.toAltGraph (O b) (O a) := by
        have hdom_om : TARSKI.pair a b ∈ RELAT_1.dom om := by
          rw [hom_bif.2.1 (prod_ne hBne hBne)]; exact hp
        rw [FUNCT_1.th13 hom_bif.1.1.2 B.arrows_mss.1.2 hdom_om, hom_app a b ha hb]; rfl
      obtain ⟨m, hm_fn, hm_app⟩ := func_from_rule
        (ALTCAT_1.homSet A.toAltGraph a b) (ALTCAT_1.homSet B.toAltGraph (O b) (O a))
        (fun f => F a b f) (fun f hf => h2 a b ha hb (mem_ne hf) f hf)
      refine ⟨m, fun _ => ?_⟩
      rw [hcomp_app]
      refine ⟨hm_fn, fun f hf => ?_⟩; rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]; exact hm_app f hf
    · exact ⟨∅, fun h => False.elim (hp h)⟩
  let mm := PBOOLE.msLambda (ZFMISC_1.product A.carrier A.carrier) (fun p => (hmm_ex p).choose)
  have hmm_ut : FUNCTOR0.isMSUnTrans (ZFMISC_1.product A.carrier A.carrier)
      (ZFMISC_1.product B.carrier B.carrier) om A.Arrows B.Arrows mm := by
    rw [FUNCTOR0.def4 (prod_ne hBne hBne)]
    refine ⟨PBOOLE.msLambda_isManySortedSet _ _, fun p hp => ?_⟩
    rw [PBOOLE.msLambda_apply _ hp]
    exact ((hmm_ex p).choose_spec hp).1
  let G : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph := ⟨⟨om, hom_bif⟩, mm, hmm_ut⟩
  have hGobj : ∀ a, a ∈ A.carrier → FUNCTOR0.objMap G.toBimapStr a = O a := fun a ha => by
    unfold FUNCTOR0.objMap; dsimp only [G]
    rw [hom_app a a ha ha, XTUPLE_0.fst_pair]
  have hGmorph : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b → FUNCTOR0.morphMap G a b f = F a b f := by
    intro a b ha hb _ f hf
    change FUNCT_1.apply (FUNCT_1.apply mm (TARSKI.pair a b)) f = F a b f
    have hp : TARSKI.pair a b ∈ ZFMISC_1.product A.carrier A.carrier := ZFMISC_1.th87.mpr ⟨ha, hb⟩
    rw [PBOOLE.msLambda_apply _ hp]
    simpa [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using ((hmm_ex (TARSKI.pair a b)).choose_spec hp).2 f hf
  have hGfeas : FUNCTOR0.isFeasible G.toBimapStr := by
    intro a b ha hb hab
    obtain ⟨f, hf⟩ := XBOOLE_0.th7 hab
    change FUNCT_1.apply B.Arrows (FUNCT_1.apply om (TARSKI.pair a b)) ≠ (∅ : TarskiSet.{u})
    rw [hom_app a b ha hb]
    exact mem_ne (h2 a b ha hb hab f hf)
  have hGid : FUNCTOR0.isIdPreserving G := fun a ha => by
    have hid := ALTCAT_1.th19 _hAcat.2.2 ha
    rw [hGmorph a a ha ha (mem_ne hid) _ hid, hGobj a ha]
    exact h4 a ha
  have hGcr : FUNCTOR0.isCompReversing G := by
    intro a b c f g ha hb hc hf hg
    refine ⟨F a b f, F b c g,
      (hGobj a ha).symm ▸ (hGobj b hb).symm ▸ h2 a b ha hb (mem_ne hf) f hf,
      (hGobj b hb).symm ▸ (hGobj c hc).symm ▸ h2 b c hb hc (mem_ne hg) g hg,
      (hGmorph a b ha hb (mem_ne hf) f hf).symm,
      (hGmorph b c hb hc (mem_ne hg) g hg).symm, ?_⟩
    have hgf := ALTCAT_1.comp_mem A ha hb hc hg hf (_hAcat.1 a b c ha hb hc (mem_ne hf) (mem_ne hg))
    rw [hGmorph a c ha hc (mem_ne hgf) _ hgf, hGobj a ha, hGobj b hb, hGobj c hc]
    exact h3 a b c ha hb hc (mem_ne hf) (mem_ne hg) f g hf hg
  exact ⟨G, ⟨hGfeas, hGid, Or.inr ⟨hom_con, hGcr⟩⟩, ⟨hom_con, hGcr⟩, hGobj, hGmorph⟩

/-- `YELLOW18:2` (`Th2`) — uniqueness of contravariant functors determined by object and morphism maps. -/
theorem th2 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (_hAcat : ALTCAT_3.isCategory A) (_hBcat : ALTCAT_3.isCategory B)
    {F G : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hFcon : FUNCTOR0.isContravariantFunctor F)
    (hG : FUNCTOR0.isFunctor G) (hGcon : FUNCTOR0.isContravariantFunctor G)
    (hobj : ∀ a, a ∈ A.carrier → FUNCTOR0.objMap F.toBimapStr a = FUNCTOR0.objMap G.toBimapStr a)
    (hmorph : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b →
        FUNCTOR0.morphMap F a b f = FUNCTOR0.morphMap G a b f) :
    F = G := by
  have hom : F.ObjectMap = G.ObjectMap := by
    apply FUNCT_1.th2 F.objectMap_bif.1.1 G.objectMap_bif.1.1
    · rw [F.objectMap_bif.2.1 (prod_ne hBne hBne), G.objectMap_bif.2.1 (prod_ne hBne hBne)]
    · intro p hp
      rw [F.objectMap_bif.2.1 (prod_ne hBne hBne)] at hp
      rcases (ZFMISC_1.def2 A.carrier A.carrier p).mp hp with ⟨a, b, ha, hb, rfl⟩
      rw [FUNCTOR0.th23 hAne hBne F.toBimapStr hFcon.1 ha hb,
          FUNCTOR0.th23 hAne hBne G.toBimapStr hGcon.1 ha hb, hobj a ha, hobj b hb]
  have hmm : F.MorphMap = G.MorphMap := by
    have hFm := (FUNCTOR0.def4 (prod_ne hBne hBne)).mp F.morphMap_untrans
    have hGm := (FUNCTOR0.def4 (prod_ne hBne hBne)).mp G.morphMap_untrans
    apply FUNCT_1.th2 hFm.1.1 hGm.1.1
    · rw [hFm.1.2, hGm.1.2]
    · intro p hp
      rw [hFm.1.2] at hp
      rcases (ZFMISC_1.def2 A.carrier A.carrier p).mp hp with ⟨a, b, ha, hb, rfl⟩
      have hFp := hFm.2 (TARSKI.pair a b) hp
      have hGp := hGm.2 (TARSKI.pair a b) hp
      by_cases hab : ALTCAT_1.homSet A.toAltGraph a b = (∅ : TarskiSet.{u})
      · have he1 : FUNCT_1.apply F.MorphMap (TARSKI.pair a b) = (∅ : TarskiSet.{u}) := by
          apply eq_empty_of_forall; intro x hx
          rcases (ZFMISC_1.def2 _ _ x).mp (hFp.1.2 x hx) with ⟨f, _, hf, _, _⟩
          change f ∈ ALTCAT_1.homSet A.toAltGraph a b at hf
          rw [hab] at hf; exact (XBOOLE_0.empty_iff f).mp hf
        have he2 : FUNCT_1.apply G.MorphMap (TARSKI.pair a b) = (∅ : TarskiSet.{u}) := by
          apply eq_empty_of_forall; intro x hx
          rcases (ZFMISC_1.def2 _ _ x).mp (hGp.1.2 x hx) with ⟨f, _, hf, _, _⟩
          change f ∈ ALTCAT_1.homSet A.toAltGraph a b at hf
          rw [hab] at hf; exact (XBOOLE_0.empty_iff f).mp hf
        exact he1.trans he2.symm
      · have hcodF : FUNCT_1.apply (RELAT_1.comp F.ObjectMap B.Arrows) (TARSKI.pair a b) ≠ (∅ : TarskiSet.{u}) := by
          have hdom_om : TARSKI.pair a b ∈ RELAT_1.dom F.ObjectMap := by
            rw [F.objectMap_bif.2.1 (prod_ne hBne hBne)]; exact hp
          rw [FUNCT_1.th13 F.objectMap_bif.1.1.2 B.arrows_mss.1.2 hdom_om]
          exact hF.1 a b ha hb hab
        have hcodG : FUNCT_1.apply (RELAT_1.comp G.ObjectMap B.Arrows) (TARSKI.pair a b) ≠ (∅ : TarskiSet.{u}) := by
          rw [← hom]; exact hcodF
        apply FUNCT_1.th2 hFp.1.1 hGp.1.1
        · rw [hFp.2.1 hcodF, hGp.2.1 hcodG]
        · intro f hf
          rw [hFp.2.1 hcodF] at hf
          exact hmorph a b ha hb hab f hf
  cases F with | mk bf mf umf =>
    cases G with | mk bg mg umg =>
      cases bf with | mk omf hbif =>
        cases bg with | mk omg hbig =>
          dsimp only at hom hmm; subst hom; subst hmm; rfl

/-! ## Section 2: Isomorphism and equivalence of categories -/

/-- `YELLOW18:def 1` (redefinition of `one-to-one` for binary functions `[:A, B:] → C`). -/
theorem def1 {A B C f : TarskiSet.{u}}
    (_hA : A ≠ (∅ : TarskiSet.{u})) (_hB : B ≠ (∅ : TarskiSet.{u})) (hC : C ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f (ZFMISC_1.product A B) C) :
    FUNCT_1.isOneToOne f ↔
      ∀ a1 a2 b1 b2, a1 ∈ A → a2 ∈ A → b1 ∈ B → b2 ∈ B →
        FUNCT_1.apply f (TARSKI.pair a1 b1) = FUNCT_1.apply f (TARSKI.pair a2 b2) →
        a1 = a2 ∧ b1 = b2 := by
  have hdom : RELAT_1.dom f = ZFMISC_1.product A B := hf.2.1 hC
  constructor
  · intro h11 a1 a2 b1 b2 ha1 ha2 hb1 hb2 heq
    have hp := h11 (TARSKI.pair a1 b1) (TARSKI.pair a2 b2)
      (hdom ▸ ZFMISC_1.th87.mpr ⟨ha1, hb1⟩) (hdom ▸ ZFMISC_1.th87.mpr ⟨ha2, hb2⟩) heq
    exact XTUPLE_0.th1 hp
  · intro h
    intro x1 x2 hx1 hx2 heq
    rw [hdom] at hx1 hx2
    rcases (ZFMISC_1.def2 A B x1).mp hx1 with ⟨a1, b1, ha1, hb1, rfl⟩
    rcases (ZFMISC_1.def2 A B x2).mp hx2 with ⟨a2, b2, ha2, hb2, rfl⟩
    obtain ⟨ha, hb⟩ := h a1 a2 b1 b2 ha1 ha2 hb1 hb2 heq
    rw [ha, hb]

/-- `YELLOW18:sch 10` (`CoBijectiveSch`). -/
theorem sch_CoBijectiveSch
    {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (_hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (_hF : FUNCTOR0.isFunctor F) (hFcov : FUNCTOR0.isCovariantFunctor F)
    (O : TarskiSet.{u} → TarskiSet.{u})
    (M : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∀ a, a ∈ A.carrier → FUNCTOR0.objMap F.toBimapStr a = O a)
    (h2 : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b → FUNCTOR0.morphMap F a b f = M a b f)
    (h3 : ∀ a b, a ∈ A.carrier → b ∈ A.carrier → O a = O b → a = b)
    (h4 : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f g, f ∈ ALTCAT_1.homSet A.toAltGraph a b → g ∈ ALTCAT_1.homSet A.toAltGraph a b →
        M a b f = M a b g → f = g)
    (h5 : ∀ a b, a ∈ B.carrier → b ∈ B.carrier →
      ALTCAT_1.homSet B.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet B.toAltGraph a b →
        ∃ c d g, c ∈ A.carrier ∧ d ∈ A.carrier ∧
          ALTCAT_1.homSet A.toAltGraph c d ≠ (∅ : TarskiSet.{u}) ∧
          g ∈ ALTCAT_1.homSet A.toAltGraph c d ∧ a = O c ∧ b = O d ∧ f = M c d g) :
    FUNCTOR0.isBijective F := by
  have h11 : FUNCTOR0.isOneToOne F.toBimapStr := by
    rw [FUNCTOR0.isOneToOne, def1 hAne hAne (prod_ne hBne hBne) F.objectMap_bif]
    intro a1 a2 b1 b2 ha1 ha2 hb1 hb2 heq
    rw [FUNCTOR0.th22 hAne hBne F.toBimapStr hFcov.1 ha1 hb1,
        FUNCTOR0.th22 hAne hBne F.toBimapStr hFcov.1 ha2 hb2,
        h1 a1 ha1, h1 b1 hb1, h1 a2 ha2, h1 b2 hb2] at heq
    obtain ⟨ho1, ho2⟩ := XTUPLE_0.th1 heq
    exact ⟨h3 a1 a2 ha1 ha2 ho1, h3 b1 b2 hb1 hb2 ho2⟩
  have hFm := (FUNCTOR0.def4 (prod_ne hBne hBne)).mp F.morphMap_untrans
  have hfaith : FUNCTOR0.isFaithful F := by
    intro p hp
    rw [hFm.1.2] at hp
    rcases (ZFMISC_1.def2 A.carrier A.carrier p).mp hp with ⟨a, b, ha, hb, rfl⟩
    have hFp := hFm.2 (TARSKI.pair a b) hp
    intro f g hf hg heq
    have hdom_sub : RELAT_1.dom (FUNCT_1.apply F.MorphMap (TARSKI.pair a b)) ⊆
        ALTCAT_1.homSet A.toAltGraph a b := by
      intro x hx
      rcases (RELAT_1.dom_iff _ x).mp hx with ⟨y, hxy⟩
      exact (ZFMISC_1.th87.mp (hFp.1.2 _ hxy)).1
    have hfA := hdom_sub f hf
    have hgA := hdom_sub g hg
    have hab := mem_ne hfA
    apply h4 a b ha hb hab f g hfA hgA
    rw [← h2 a b ha hb hab f hfA, ← h2 a b ha hb hab g hgA]
    exact heq
  have hO_onto : ∀ b, b ∈ B.carrier → ∃ a, a ∈ A.carrier ∧ b = O a := by
    intro b hb
    have hid := ALTCAT_1.th19 hBcat.2.2 hb
    obtain ⟨c, _, _, hc, _, _, _, hbc, _, _⟩ := h5 b b hb hb (mem_ne hid) _ hid
    exact ⟨c, hc, hbc⟩
  have honto : FUNCTOR0.isOnto F.toBimapStr := by
    apply XBOOLE_0.def10.mpr
    refine ⟨fun y hy => ?_, fun p hp => ?_⟩
    · rcases (RELAT_1.rng_iff _ y).mp hy with ⟨x, hxy⟩
      exact (ZFMISC_1.th87.mp (F.objectMap_bif.1.2 _ hxy)).2
    · rcases (ZFMISC_1.def2 B.carrier B.carrier p).mp hp with ⟨a, b, ha, hb, rfl⟩
      obtain ⟨c, hc, rfl⟩ := hO_onto a ha
      obtain ⟨d, hd, rfl⟩ := hO_onto b hb
      have hdom : TARSKI.pair c d ∈ RELAT_1.dom F.ObjectMap := by
        rw [F.objectMap_bif.2.1 (prod_ne hBne hBne)]; exact ZFMISC_1.th87.mpr ⟨hc, hd⟩
      refine (FUNCT_1.def3 F.objectMap_bif.1.1.2).mpr ⟨TARSKI.pair c d, hdom, ?_⟩
      rw [FUNCTOR0.th22 hAne hBne F.toBimapStr hFcov.1 hc hd, h1 c hc, h1 d hd]
  have hfull : FUNCTOR0.isFull F := by
    intro p hp
    rcases (ZFMISC_1.def2 A.carrier A.carrier p).mp hp with ⟨a, b, ha, hb, rfl⟩
    have hFp := hFm.2 (TARSKI.pair a b) hp
    have hdom_om : TARSKI.pair a b ∈ RELAT_1.dom F.ObjectMap := by
      rw [F.objectMap_bif.2.1 (prod_ne hBne hBne)]; exact hp
    have hcod : FUNCT_1.apply (RELAT_1.comp F.ObjectMap B.Arrows) (TARSKI.pair a b) =
        ALTCAT_1.homSet B.toAltGraph (O a) (O b) := by
      rw [FUNCT_1.th13 F.objectMap_bif.1.1.2 B.arrows_mss.1.2 hdom_om,
          FUNCTOR0.th22 hAne hBne F.toBimapStr hFcov.1 ha hb, h1 a ha, h1 b hb]; rfl
    apply XBOOLE_0.def10.mpr
    refine ⟨fun y hy => ?_, fun f hf => ?_⟩
    · rcases (RELAT_1.rng_iff _ y).mp hy with ⟨x, hxy⟩
      exact (ZFMISC_1.th87.mp (hFp.1.2 _ hxy)).2
    · rw [hcod] at hf
      have hoa : O a ∈ B.carrier := h1 a ha ▸ FUNCTOR0.objMap_mem hBne F.toBimapStr ha
      have hob : O b ∈ B.carrier := h1 b hb ▸ FUNCTOR0.objMap_mem hBne F.toBimapStr hb
      obtain ⟨c, d, g, hc, hd, hcd, hg, hoc, hod, hfg⟩ := h5 (O a) (O b) hoa hob (mem_ne hf) f hf
      have hac : a = c := h3 a c ha hc hoc
      have hbd : b = d := h3 b d hb hd hod
      subst hac; subst hbd
      have hdomM : g ∈ RELAT_1.dom (FUNCT_1.apply F.MorphMap (TARSKI.pair a b)) := by
        rw [hFp.2.1 (hcod.symm ▸ mem_ne hf)]; exact hg
      refine (FUNCT_1.def3 hFp.1.1.2).mpr ⟨g, hdomM, ?_⟩
      exact hfg.trans (h2 a b ha hb hcd g hg).symm
  exact ⟨⟨h11, hfaith⟩, ⟨hfull, honto⟩⟩

/-- `YELLOW18:sch 11` (`CatIsomorphism`). -/
theorem sch_CatIsomorphism
    {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (O : TarskiSet.{u} → TarskiSet.{u})
    (M : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∃ F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph,
      FUNCTOR0.isFunctor F ∧ FUNCTOR0.isCovariantFunctor F ∧
      (∀ a, a ∈ A.carrier → FUNCTOR0.objMap F.toBimapStr a = O a) ∧
      ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
        ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b → FUNCTOR0.morphMap F a b f = M a b f)
    (h2 : ∀ a b, a ∈ A.carrier → b ∈ A.carrier → O a = O b → a = b)
    (h3 : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f g, f ∈ ALTCAT_1.homSet A.toAltGraph a b → g ∈ ALTCAT_1.homSet A.toAltGraph a b →
        M a b f = M a b g → f = g)
    (h4 : ∀ a b, a ∈ B.carrier → b ∈ B.carrier →
      ALTCAT_1.homSet B.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet B.toAltGraph a b →
        ∃ c d g, c ∈ A.carrier ∧ d ∈ A.carrier ∧
          ALTCAT_1.homSet A.toAltGraph c d ≠ (∅ : TarskiSet.{u}) ∧
          g ∈ ALTCAT_1.homSet A.toAltGraph c d ∧ a = O c ∧ b = O d ∧ f = M c d g) :
    FUNCTOR0.areIsomorphic A B := by
  rcases h1 with ⟨F, hF, hFcov, hFo, hFm⟩
  exact ⟨F, hF, sch_CoBijectiveSch hAne hBne hAcat hBcat hF hFcov O M hFo hFm h2 h3 h4, hFcov⟩

/-- `YELLOW18:sch 12` (`ContraBijectiveSch`). -/
theorem sch_ContraBijectiveSch
    {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (_hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (_hF : FUNCTOR0.isFunctor F) (hFcon : FUNCTOR0.isContravariantFunctor F)
    (O : TarskiSet.{u} → TarskiSet.{u})
    (M : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∀ a, a ∈ A.carrier → FUNCTOR0.objMap F.toBimapStr a = O a)
    (h2 : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b → FUNCTOR0.morphMap F a b f = M a b f)
    (h3 : ∀ a b, a ∈ A.carrier → b ∈ A.carrier → O a = O b → a = b)
    (h4 : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f g, f ∈ ALTCAT_1.homSet A.toAltGraph a b → g ∈ ALTCAT_1.homSet A.toAltGraph a b →
        M a b f = M a b g → f = g)
    (h5 : ∀ a b, a ∈ B.carrier → b ∈ B.carrier →
      ALTCAT_1.homSet B.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet B.toAltGraph a b →
        ∃ c d g, c ∈ A.carrier ∧ d ∈ A.carrier ∧
          ALTCAT_1.homSet A.toAltGraph c d ≠ (∅ : TarskiSet.{u}) ∧
          g ∈ ALTCAT_1.homSet A.toAltGraph c d ∧ b = O c ∧ a = O d ∧ f = M c d g) :
    FUNCTOR0.isBijective F := by
  have h11 : FUNCTOR0.isOneToOne F.toBimapStr := by
    rw [FUNCTOR0.isOneToOne, def1 hAne hAne (prod_ne hBne hBne) F.objectMap_bif]
    intro a1 a2 b1 b2 ha1 ha2 hb1 hb2 heq
    rw [FUNCTOR0.th23 hAne hBne F.toBimapStr hFcon.1 ha1 hb1,
        FUNCTOR0.th23 hAne hBne F.toBimapStr hFcon.1 ha2 hb2,
        h1 a1 ha1, h1 b1 hb1, h1 a2 ha2, h1 b2 hb2] at heq
    obtain ⟨ho2, ho1⟩ := XTUPLE_0.th1 heq
    exact ⟨h3 a1 a2 ha1 ha2 ho1, h3 b1 b2 hb1 hb2 ho2⟩
  have hFm := (FUNCTOR0.def4 (prod_ne hBne hBne)).mp F.morphMap_untrans
  have hfaith : FUNCTOR0.isFaithful F := by
    intro p hp
    rw [hFm.1.2] at hp
    rcases (ZFMISC_1.def2 A.carrier A.carrier p).mp hp with ⟨a, b, ha, hb, rfl⟩
    have hFp := hFm.2 (TARSKI.pair a b) hp
    intro f g hf hg heq
    have hdom_sub : RELAT_1.dom (FUNCT_1.apply F.MorphMap (TARSKI.pair a b)) ⊆
        ALTCAT_1.homSet A.toAltGraph a b := by
      intro x hx
      rcases (RELAT_1.dom_iff _ x).mp hx with ⟨y, hxy⟩
      exact (ZFMISC_1.th87.mp (hFp.1.2 _ hxy)).1
    have hfA := hdom_sub f hf
    have hgA := hdom_sub g hg
    have hab := mem_ne hfA
    apply h4 a b ha hb hab f g hfA hgA
    rw [← h2 a b ha hb hab f hfA, ← h2 a b ha hb hab g hgA]
    exact heq
  have hO_onto : ∀ b, b ∈ B.carrier → ∃ a, a ∈ A.carrier ∧ b = O a := by
    intro b hb
    have hid := ALTCAT_1.th19 hBcat.2.2 hb
    obtain ⟨c, _, _, hc, _, _, _, hbc, _, _⟩ := h5 b b hb hb (mem_ne hid) _ hid
    exact ⟨c, hc, hbc⟩
  have honto : FUNCTOR0.isOnto F.toBimapStr := by
    apply XBOOLE_0.def10.mpr
    refine ⟨fun y hy => ?_, fun p hp => ?_⟩
    · rcases (RELAT_1.rng_iff _ y).mp hy with ⟨x, hxy⟩
      exact (ZFMISC_1.th87.mp (F.objectMap_bif.1.2 _ hxy)).2
    · rcases (ZFMISC_1.def2 B.carrier B.carrier p).mp hp with ⟨a, b, ha, hb, rfl⟩
      obtain ⟨d, hd, rfl⟩ := hO_onto a ha
      obtain ⟨c, hc, rfl⟩ := hO_onto b hb
      have hdom : TARSKI.pair c d ∈ RELAT_1.dom F.ObjectMap := by
        rw [F.objectMap_bif.2.1 (prod_ne hBne hBne)]; exact ZFMISC_1.th87.mpr ⟨hc, hd⟩
      refine (FUNCT_1.def3 F.objectMap_bif.1.1.2).mpr ⟨TARSKI.pair c d, hdom, ?_⟩
      rw [FUNCTOR0.th23 hAne hBne F.toBimapStr hFcon.1 hc hd, h1 c hc, h1 d hd]
  have hfull : FUNCTOR0.isFull F := by
    intro p hp
    rcases (ZFMISC_1.def2 A.carrier A.carrier p).mp hp with ⟨a, b, ha, hb, rfl⟩
    have hFp := hFm.2 (TARSKI.pair a b) hp
    have hdom_om : TARSKI.pair a b ∈ RELAT_1.dom F.ObjectMap := by
      rw [F.objectMap_bif.2.1 (prod_ne hBne hBne)]; exact hp
    have hcod : FUNCT_1.apply (RELAT_1.comp F.ObjectMap B.Arrows) (TARSKI.pair a b) =
        ALTCAT_1.homSet B.toAltGraph (O b) (O a) := by
      rw [FUNCT_1.th13 F.objectMap_bif.1.1.2 B.arrows_mss.1.2 hdom_om,
          FUNCTOR0.th23 hAne hBne F.toBimapStr hFcon.1 ha hb, h1 a ha, h1 b hb]; rfl
    apply XBOOLE_0.def10.mpr
    refine ⟨fun y hy => ?_, fun f hf => ?_⟩
    · rcases (RELAT_1.rng_iff _ y).mp hy with ⟨x, hxy⟩
      exact (ZFMISC_1.th87.mp (hFp.1.2 _ hxy)).2
    · rw [hcod] at hf
      have hoa : O a ∈ B.carrier := h1 a ha ▸ FUNCTOR0.objMap_mem hBne F.toBimapStr ha
      have hob : O b ∈ B.carrier := h1 b hb ▸ FUNCTOR0.objMap_mem hBne F.toBimapStr hb
      obtain ⟨c, d, g, hc, hd, hcd, hg, hoc, hod, hfg⟩ := h5 (O b) (O a) hob hoa (mem_ne hf) f hf
      have hac : a = c := h3 a c ha hc hoc
      have hbd : b = d := h3 b d hb hd hod
      subst hac; subst hbd
      have hdomM : g ∈ RELAT_1.dom (FUNCT_1.apply F.MorphMap (TARSKI.pair a b)) := by
        rw [hFp.2.1 (hcod.symm ▸ mem_ne hf)]; exact hg
      refine (FUNCT_1.def3 hFp.1.1.2).mpr ⟨g, hdomM, ?_⟩
      exact hfg.trans (h2 a b ha hb hcd g hg).symm
  exact ⟨⟨h11, hfaith⟩, ⟨hfull, honto⟩⟩

/-- `YELLOW18:sch 13` (`CatAntiIsomorphism`). -/
theorem sch_CatAntiIsomorphism
    {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (O : TarskiSet.{u} → TarskiSet.{u})
    (M : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∃ F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph,
      FUNCTOR0.isFunctor F ∧ FUNCTOR0.isContravariantFunctor F ∧
      (∀ a, a ∈ A.carrier → FUNCTOR0.objMap F.toBimapStr a = O a) ∧
      ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
        ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b → FUNCTOR0.morphMap F a b f = M a b f)
    (h2 : ∀ a b, a ∈ A.carrier → b ∈ A.carrier → O a = O b → a = b)
    (h3 : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f g, f ∈ ALTCAT_1.homSet A.toAltGraph a b → g ∈ ALTCAT_1.homSet A.toAltGraph a b →
        M a b f = M a b g → f = g)
    (h4 : ∀ a b, a ∈ B.carrier → b ∈ B.carrier →
      ALTCAT_1.homSet B.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet B.toAltGraph a b →
        ∃ c d g, c ∈ A.carrier ∧ d ∈ A.carrier ∧
          ALTCAT_1.homSet A.toAltGraph c d ≠ (∅ : TarskiSet.{u}) ∧
          g ∈ ALTCAT_1.homSet A.toAltGraph c d ∧ b = O c ∧ a = O d ∧ f = M c d g) :
    FUNCTOR0.areAntiIsomorphic A B := by
  rcases h1 with ⟨F, hF, hFcon, hFo, hFm⟩
  exact ⟨F, hF, sch_ContraBijectiveSch hAne hBne hAcat hBcat hF hFcon O M hFo hFm h2 h3 h4, hFcon⟩

private theorem morphMap_mem_cov {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hFfeas : FUNCTOR0.isFeasible F.toBimapStr) (hFcov : FUNCTOR0.isCovariant F.toBimapStr)
    {a b f : TarskiSet.{u}} (ha : a ∈ A.carrier) (hb : b ∈ A.carrier)
    (hf : f ∈ ALTCAT_1.homSet A.toAltGraph a b) :
    FUNCTOR0.morphMap F a b f ∈ ALTCAT_1.homSet B.toAltGraph
      (FUNCTOR0.objMap F.toBimapStr a) (FUNCTOR0.objMap F.toBimapStr b) := by
  have hp : TARSKI.pair a b ∈ ZFMISC_1.product A.carrier A.carrier := ZFMISC_1.th87.mpr ⟨ha, hb⟩
  have hFp := ((FUNCTOR0.def4 (prod_ne hBne hBne)).mp F.morphMap_untrans).2 (TARSKI.pair a b) hp
  have hdom_om : TARSKI.pair a b ∈ RELAT_1.dom F.ObjectMap := by
    rw [F.objectMap_bif.2.1 (prod_ne hBne hBne)]; exact hp
  have hcod : FUNCT_1.apply (RELAT_1.comp F.ObjectMap B.Arrows) (TARSKI.pair a b) =
      ALTCAT_1.homSet B.toAltGraph (FUNCTOR0.objMap F.toBimapStr a) (FUNCTOR0.objMap F.toBimapStr b) := by
    rw [FUNCT_1.th13 F.objectMap_bif.1.1.2 B.arrows_mss.1.2 hdom_om,
        FUNCTOR0.th22 hAne hBne F.toBimapStr hFcov ha hb]; rfl
  rw [hcod] at hFp
  have hneB : ALTCAT_1.homSet B.toAltGraph (FUNCTOR0.objMap F.toBimapStr a) (FUNCTOR0.objMap F.toBimapStr b) ≠ (∅ : TarskiSet.{u}) := by
    have := hFfeas a b ha hb (mem_ne hf)
    rw [FUNCTOR0.th22 hAne hBne F.toBimapStr hFcov ha hb] at this; exact this
  exact FUNCT_2.th5 hFp hneB hf

private theorem cov_isReflexive {C1 C2 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.BimapStr C1 C2) (hcov : FUNCTOR0.isCovariant F) :
    FUNCTOR0.isReflexive F :=
  (FUNCTOR0.def10 hC1 hC2 F).mpr (fun _o ho => FUNCTOR0.th22 hC1 hC2 F hcov ho ho)

private theorem compFunctor_cov {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B) (hCcat : ALTCAT_3.isCategory C)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hFcov : FUNCTOR0.isCovariantFunctor F)
    (hG : FUNCTOR0.isFunctor G) (hGcov : FUNCTOR0.isCovariantFunctor G) :
    FUNCTOR0.isFunctor (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) ∧
    FUNCTOR0.isCovariantFunctor (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) := by
  have hFref : FUNCTOR0.isReflexive F.toBimapStr := cov_isReflexive hAne hBne F.toBimapStr hFcov.1
  have hfeas := FUNCTOR0.compFunctor_feasible hAne hBne hCne G F hF.1 hG.1
  have hcov := FUNCTOR0.compFunctor_Cov_Cov hAne hBne hCne G F hF.1 hFcov.1 hGcov.1
  have hid := FUNCTOR0.compFunctor_idPreserving hAne hBne hCne hAcat.2.2 hBcat.2.2 hCcat.2.2 G F hF.1 hFref hF.2.1 hG.2.1
  have hcp : FUNCTOR0.isCompPreserving (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) := by
    intro a b c f g ha hb hc hf hg
    obtain ⟨f', g', hf', hg', hf'eq, hg'eq, hFgf⟩ := hFcov.2 a b c f g ha hb hc hf hg
    have ha' := FUNCTOR0.objMap_mem hBne F.toBimapStr ha
    have hb' := FUNCTOR0.objMap_mem hBne F.toBimapStr hb
    have hc' := FUNCTOR0.objMap_mem hBne F.toBimapStr hc
    obtain ⟨f'', g'', hf'', hg'', hf''eq, hg''eq, hGgf⟩ := hGcov.2 _ _ _ f' g' ha' hb' hc' hf' hg'
    have hGFa := FUNCTOR0.th33 hAne hBne hCne G F hF.1 hFref ha
    have hGFb := FUNCTOR0.th33 hAne hBne hCne G F hF.1 hFref hb
    have hGFc := FUNCTOR0.th33 hAne hBne hCne G F hF.1 hFref hc
    have hGFm : ∀ x y m, x ∈ A.carrier → y ∈ A.carrier → m ∈ ALTCAT_1.homSet A.toAltGraph x y →
        FUNCTOR0.morphMap (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) x y m =
        FUNCTOR0.morphMap G (FUNCTOR0.objMap F.toBimapStr x) (FUNCTOR0.objMap F.toBimapStr y)
          (FUNCTOR0.morphMap F x y m) := by
      intro x y m hx hy hm
      exact FUNCTOR3.th6 hAne hBne hCne hF.1 hFcov.1 hG.1 hx hy hm
    have hgf := ALTCAT_1.comp_mem A ha hb hc hg hf (hAcat.1 a b c ha hb hc (mem_ne hf) (mem_ne hg))
    refine ⟨f'', g'', hGFa.symm ▸ hGFb.symm ▸ hf'', hGFb.symm ▸ hGFc.symm ▸ hg'',
      by rw [hGFm a b f ha hb hf, ← hf'eq, hf''eq],
      by rw [hGFm b c g hb hc hg, ← hg'eq, hg''eq], ?_⟩
    rw [hGFm a c _ ha hc hgf, hFgf, hGgf, hGFa, hGFb, hGFc]
  exact ⟨⟨hfeas, hid, Or.inl ⟨hcov, hcp⟩⟩, ⟨hcov, hcp⟩⟩

private theorem compFunctor_id_right {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (hF : FUNCTOR0.isFunctor F) (hFcov : FUNCTOR0.isCovariantFunctor F) :
    FUNCTOR0.compFunctor hAne hBne hBne (FUNCTOR0.idFunctor B.toAltGraph) F hF.1 = F := by
  have hidB := FUNCTOR0.idFunctor_idPreserving_compPreserving hBne hBcat.1 hBcat.2.2
  have hcomp := compFunctor_cov hAne hBne hBne hAcat hBcat hBcat hF hFcov hidB.2.2.1 hidB.2.2.2
  apply th1 hAne hBne hAcat hBcat hcomp.1 hcomp.2 hF hFcov
  · intro a ha
    rw [FUNCTOR0.th33 hAne hBne hBne _ F hF.1 (cov_isReflexive hAne hBne F.toBimapStr hFcov.1) ha,
        FUNCTOR0.th29 (FUNCTOR0.objMap_mem hBne F.toBimapStr ha)]
  · intro a b ha hb _ f hf
    rw [FUNCTOR3.th6 hAne hBne hBne hF.1 hFcov.1 hidB.2.2.1.1 ha hb hf]
    have hFm : FUNCTOR0.morphMap F a b f ∈ ALTCAT_1.homSet B.toAltGraph
        (FUNCTOR0.objMap F.toBimapStr a) (FUNCTOR0.objMap F.toBimapStr b) :=
      morphMap_mem_cov hAne hBne hF.1 hFcov.1 ha hb hf
    exact FUNCTOR0.th30 (FUNCTOR0.objMap_mem hBne F.toBimapStr ha)
      (FUNCTOR0.objMap_mem hBne F.toBimapStr hb) hFm

/-- `YELLOW18:def 2` — `A, B are_equivalent`. -/
def areEquivalent (A B : ALTCAT_1.AltCatStr.{u})
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u})) : Prop :=
  ∃ (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (G : FUNCTOR0.FunctorStr B.toAltGraph A.toAltGraph)
    (hF : FUNCTOR0.isFunctor F) (_hFcov : FUNCTOR0.isCovariantFunctor F)
    (hG : FUNCTOR0.isFunctor G) (_hGcov : FUNCTOR0.isCovariantFunctor G),
    FUNCTOR3.areNaturallyEquivalent (FUNCTOR0.compFunctor hAne hBne hAne G F hF.1)
      (FUNCTOR0.idFunctor A.toAltGraph) ∧
    FUNCTOR3.areNaturallyEquivalent (FUNCTOR0.compFunctor hBne hAne hBne F G hG.1)
      (FUNCTOR0.idFunctor B.toAltGraph)

/-- Reflexivity of `areEquivalent`. -/
theorem areEquivalent_refl {A : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAcat : ALTCAT_3.isCategory A) :
    areEquivalent A A hAne hAne := by
  have hid := FUNCTOR0.idFunctor_idPreserving_compPreserving hAne hAcat.1 hAcat.2.2
  have hcomp : FUNCTOR0.compFunctor hAne hAne hAne (FUNCTOR0.idFunctor A.toAltGraph)
      (FUNCTOR0.idFunctor A.toAltGraph) hid.2.2.1.1 = FUNCTOR0.idFunctor A.toAltGraph :=
    compFunctor_id_right hAne hAne hAcat hAcat (FUNCTOR0.idFunctor A.toAltGraph) hid.2.2.1 hid.2.2.2
  refine ⟨FUNCTOR0.idFunctor A.toAltGraph, FUNCTOR0.idFunctor A.toAltGraph,
    hid.2.2.1, hid.2.2.2, hid.2.2.1, hid.2.2.2, ?_, ?_⟩
  · rw [hcomp]; exact FUNCTOR3.areNaturallyEquivalent_refl hAne hAne hAcat.2.2 hAcat hid.2.2.1 hid.2.2.2
  · rw [hcomp]; exact FUNCTOR3.areNaturallyEquivalent_refl hAne hAne hAcat.2.2 hAcat hid.2.2.1 hid.2.2.2

/-- Symmetry of `areEquivalent`. -/
theorem areEquivalent_symm {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (h : areEquivalent A B hAne hBne) :
    areEquivalent B A hBne hAne := by
  rcases h with ⟨F, G, hF, hFcov, hG, hGcov, hGF, hFG⟩
  exact ⟨G, F, hG, hGcov, hF, hFcov, hFG, hGF⟩

/-- `YELLOW18:3` (`Th3`) — functor composition respects equality of `FunctorStr`. -/
theorem th3 {A B C : ALTCAT_1.AltGraph.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hC : C.carrier ≠ (∅ : TarskiSet.{u}))
    {F1 F2 : FUNCTOR0.FunctorStr A B} {G1 G2 : FUNCTOR0.FunctorStr B C}
    (hF1 : FUNCTOR0.isFeasible F1.toBimapStr) (hF2 : FUNCTOR0.isFeasible F2.toBimapStr)
    (hF : F1 = F2) (hG : G1 = G2) :
    FUNCTOR0.compFunctor hA hB hC G1 F1 hF1 = FUNCTOR0.compFunctor hA hB hC G2 F2 hF2 := by
  subst hF; subst hG; rfl

/-- `YELLOW18:4` (`Th4`) — transitivity of `areEquivalent`. -/
theorem th4 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B) (hCcat : ALTCAT_3.isCategory C)
    (hAB : areEquivalent A B hAne hBne) (hBC : areEquivalent B C hBne hCne) :
    areEquivalent A C hAne hCne := by
  rcases hAB with ⟨F1, G1, hF1, hF1cov, hG1, hG1cov, hG1F1, hF1G1⟩
  rcases hBC with ⟨F2, G2, hF2, hF2cov, hG2, hG2cov, hG2F2, hF2G2⟩
  let F := FUNCTOR0.compFunctor hAne hBne hCne F2 F1 hF1.1
  let G := FUNCTOR0.compFunctor hCne hBne hAne G1 G2 hG2.1
  have hF_all := compFunctor_cov hAne hBne hCne hAcat hBcat hCcat hF1 hF1cov hF2 hF2cov
  have hG_all := compFunctor_cov hCne hBne hAne hCcat hBcat hAcat hG2 hG2cov hG1 hG1cov
  have hG2F2_all := compFunctor_cov hBne hCne hBne hBcat hCcat hBcat hF2 hF2cov hG2 hG2cov
  have hF1G1_all := compFunctor_cov hBne hAne hBne hBcat hAcat hBcat hG1 hG1cov hF1 hF1cov
  have hidA := FUNCTOR0.idFunctor_idPreserving_compPreserving hAne hAcat.1 hAcat.2.2
  have hidB := FUNCTOR0.idFunctor_idPreserving_compPreserving hBne hBcat.1 hBcat.2.2
  have hidC := FUNCTOR0.idFunctor_idPreserving_compPreserving hCne hCcat.1 hCcat.2.2
  have hG1F1_all := compFunctor_cov hAne hBne hAne hAcat hBcat hAcat hF1 hF1cov hG1 hG1cov
  have hF2G2_all := compFunctor_cov hCne hBne hCne hCcat hBcat hCcat hG2 hG2cov hF2 hF2cov
  have hGF : FUNCTOR3.areNaturallyEquivalent
      (FUNCTOR0.compFunctor hAne hCne hAne G F hF_all.1.1) (FUNCTOR0.idFunctor A.toAltGraph) := by
    rcases hG2F2 with ⟨_, _, e2, he2_nat, he2_iso⟩
    have he2 : FUNCTOR3.isNaturalEquivalence
        (FUNCTOR0.compFunctor hBne hCne hBne G2 F2 hF2.1) (FUNCTOR0.idFunctor B.toAltGraph) e2 :=
      ⟨he2_nat, he2_iso⟩
    have hwhisk1 := FUNCTOR3.th36 hAne hBne hBne hBcat hF1.1 hF1cov.1 hG2F2_all.1.1 hidB.2.2.1.1 he2
    have hmid1_all := compFunctor_cov hAne hBne hBne hAcat hBcat hBcat hF1 hF1cov hG2F2_all.1 hG2F2_all.2
    have hmid2_all := compFunctor_cov hAne hBne hBne hAcat hBcat hBcat hF1 hF1cov hidB.2.2.1 hidB.2.2.2
    have hwhisk2 := FUNCTOR3.th35 hAne hBne hAne hBcat hAcat hmid1_all.1.1 hmid1_all.2.1
      hmid2_all.1.1 hmid2_all.2.1 hG1.1 hG1cov.1 hG1cov.2 hG1.2.1 hwhisk1.2
    have hne1 := hwhisk2.1
    have hIdF1 : FUNCTOR0.compFunctor hAne hBne hBne (FUNCTOR0.idFunctor B.toAltGraph) F1 hF1.1 = F1 :=
      compFunctor_id_right hAne hBne hAcat hBcat F1 hF1 hF1cov
    have hGF_eq : FUNCTOR0.compFunctor hAne hCne hAne G F hF_all.1.1 =
        FUNCTOR0.compFunctor hAne hBne hAne G1
          (FUNCTOR0.compFunctor hAne hBne hBne (FUNCTOR0.compFunctor hBne hCne hBne G2 F2 hF2.1) F1 hF1.1)
          hmid1_all.1.1 := by
      have hL := compFunctor_cov hAne hCne hAne hAcat hCcat hAcat hF_all.1 hF_all.2 hG_all.1 hG_all.2
      have hR := compFunctor_cov hAne hBne hAne hAcat hBcat hAcat hmid1_all.1 hmid1_all.2 hG1 hG1cov
      apply th1 hAne hAne hAcat hAcat hL.1 hL.2 hR.1 hR.2
      · intro a ha
        have hrF1 := cov_isReflexive hAne hBne F1.toBimapStr hF1cov.1
        have hrF2 := cov_isReflexive hBne hCne F2.toBimapStr hF2cov.1
        have hrG2 := cov_isReflexive hCne hBne G2.toBimapStr hG2cov.1
        have hrF := cov_isReflexive hAne hCne F.toBimapStr hF_all.2.1
        have hrM := cov_isReflexive hAne hBne (FUNCTOR0.compFunctor hAne hBne hBne
          (FUNCTOR0.compFunctor hBne hCne hBne G2 F2 hF2.1) F1 hF1.1).toBimapStr hmid1_all.2.1
        rw [FUNCTOR0.th33 hAne hCne hAne G F hF_all.1.1 hrF ha,
            FUNCTOR0.th33 hCne hBne hAne G1 G2 hG2.1 hrG2 (FUNCTOR0.objMap_mem hCne F.toBimapStr ha),
            FUNCTOR0.th33 hAne hBne hCne F2 F1 hF1.1 hrF1 ha,
            FUNCTOR0.th33 hAne hBne hAne G1 _ hmid1_all.1.1 hrM ha,
            FUNCTOR0.th33 hAne hBne hBne _ F1 hF1.1 hrF1 ha,
            FUNCTOR0.th33 hBne hCne hBne G2 F2 hF2.1 hrF2 (FUNCTOR0.objMap_mem hBne F1.toBimapStr ha)]
      · intro a b ha hb _ f hf
        have hf1 := morphMap_mem_cov hAne hBne hF1.1 hF1cov.1 ha hb hf
        have ha1 := FUNCTOR0.objMap_mem hBne F1.toBimapStr ha
        have hb1 := FUNCTOR0.objMap_mem hBne F1.toBimapStr hb
        have hf2 := morphMap_mem_cov hBne hCne hF2.1 hF2cov.1 ha1 hb1 hf1
        have ha2 := FUNCTOR0.objMap_mem hCne F2.toBimapStr ha1
        have hb2 := FUNCTOR0.objMap_mem hCne F2.toBimapStr hb1
        have hrF1 := cov_isReflexive hAne hBne F1.toBimapStr hF1cov.1
        have hFobj_a := FUNCTOR0.th33 hAne hBne hCne F2 F1 hF1.1 hrF1 ha
        have hFobj_b := FUNCTOR0.th33 hAne hBne hCne F2 F1 hF1.1 hrF1 hb
        rw [FUNCTOR3.th6 hAne hCne hAne hF_all.1.1 hF_all.2.1 hG_all.1.1 ha hb hf,
            FUNCTOR3.th6 hAne hBne hCne hF1.1 hF1cov.1 hF2.1 ha hb hf,
            hFobj_a, hFobj_b,
            FUNCTOR3.th6 hCne hBne hAne hG2.1 hG2cov.1 hG1.1 ha2 hb2 hf2,
            FUNCTOR3.th6 hAne hBne hAne hmid1_all.1.1 hmid1_all.2.1 hG1.1 ha hb hf,
            FUNCTOR3.th6 hAne hBne hBne hF1.1 hF1cov.1 hG2F2_all.1.1 ha hb hf,
            FUNCTOR3.th6 hBne hCne hBne hF2.1 hF2cov.1 hG2.1 ha1 hb1 hf1]
        have hMa := FUNCTOR0.th33 hAne hBne hBne (FUNCTOR0.compFunctor hBne hCne hBne G2 F2 hF2.1) F1 hF1.1 hrF1 ha
        have hMb := FUNCTOR0.th33 hAne hBne hBne (FUNCTOR0.compFunctor hBne hCne hBne G2 F2 hF2.1) F1 hF1.1 hrF1 hb
        have hG2a := FUNCTOR0.th33 hBne hCne hBne G2 F2 hF2.1 (cov_isReflexive hBne hCne F2.toBimapStr hF2cov.1) ha1
        have hG2b := FUNCTOR0.th33 hBne hCne hBne G2 F2 hF2.1 (cov_isReflexive hBne hCne F2.toBimapStr hF2cov.1) hb1
        rw [hMa, hMb, hG2a, hG2b]
    have hR_eq : FUNCTOR0.compFunctor hAne hBne hAne G1
        (FUNCTOR0.compFunctor hAne hBne hBne (FUNCTOR0.idFunctor B.toAltGraph) F1 hF1.1)
        hmid2_all.1.1 = FUNCTOR0.compFunctor hAne hBne hAne G1 F1 hF1.1 :=
      th3 hAne hBne hAne hmid2_all.1.1 hF1.1 hIdF1 rfl
    rw [hGF_eq]
    rw [hR_eq] at hne1
    have hL_all := compFunctor_cov hAne hBne hAne hAcat hBcat hAcat hmid1_all.1 hmid1_all.2 hG1 hG1cov
    exact FUNCTOR3.th33 hAne hAne hAcat hL_all.1 hL_all.2 hG1F1_all.1 hG1F1_all.2 hidA.2.2.1 hidA.2.2.2 hne1 hG1F1
  have hFG : FUNCTOR3.areNaturallyEquivalent
      (FUNCTOR0.compFunctor hCne hAne hCne F G hG_all.1.1) (FUNCTOR0.idFunctor C.toAltGraph) := by
    rcases hF1G1 with ⟨_, _, e1, he1_nat, he1_iso⟩
    have he1 : FUNCTOR3.isNaturalEquivalence
        (FUNCTOR0.compFunctor hBne hAne hBne F1 G1 hG1.1) (FUNCTOR0.idFunctor B.toAltGraph) e1 :=
      ⟨he1_nat, he1_iso⟩
    have hwhisk1 := FUNCTOR3.th36 hCne hBne hBne hBcat hG2.1 hG2cov.1 hF1G1_all.1.1 hidB.2.2.1.1 he1
    have hmid1_all := compFunctor_cov hCne hBne hBne hCcat hBcat hBcat hG2 hG2cov hF1G1_all.1 hF1G1_all.2
    have hmid2_all := compFunctor_cov hCne hBne hBne hCcat hBcat hBcat hG2 hG2cov hidB.2.2.1 hidB.2.2.2
    have hwhisk2 := FUNCTOR3.th35 hCne hBne hCne hBcat hCcat hmid1_all.1.1 hmid1_all.2.1
      hmid2_all.1.1 hmid2_all.2.1 hF2.1 hF2cov.1 hF2cov.2 hF2.2.1 hwhisk1.2
    have hne1 := hwhisk2.1
    have hIdG2 : FUNCTOR0.compFunctor hCne hBne hBne (FUNCTOR0.idFunctor B.toAltGraph) G2 hG2.1 = G2 :=
      compFunctor_id_right hCne hBne hCcat hBcat G2 hG2 hG2cov
    have hFG_eq : FUNCTOR0.compFunctor hCne hAne hCne F G hG_all.1.1 =
        FUNCTOR0.compFunctor hCne hBne hCne F2
          (FUNCTOR0.compFunctor hCne hBne hBne (FUNCTOR0.compFunctor hBne hAne hBne F1 G1 hG1.1) G2 hG2.1)
          hmid1_all.1.1 := by
      have hL := compFunctor_cov hCne hAne hCne hCcat hAcat hCcat hG_all.1 hG_all.2 hF_all.1 hF_all.2
      have hR := compFunctor_cov hCne hBne hCne hCcat hBcat hCcat hmid1_all.1 hmid1_all.2 hF2 hF2cov
      apply th1 hCne hCne hCcat hCcat hL.1 hL.2 hR.1 hR.2
      · intro a ha
        have hrG2 := cov_isReflexive hCne hBne G2.toBimapStr hG2cov.1
        have hrG1 := cov_isReflexive hBne hAne G1.toBimapStr hG1cov.1
        have hrF1 := cov_isReflexive hAne hBne F1.toBimapStr hF1cov.1
        have hrG := cov_isReflexive hCne hAne G.toBimapStr hG_all.2.1
        have hrM := cov_isReflexive hCne hBne (FUNCTOR0.compFunctor hCne hBne hBne
          (FUNCTOR0.compFunctor hBne hAne hBne F1 G1 hG1.1) G2 hG2.1).toBimapStr hmid1_all.2.1
        rw [FUNCTOR0.th33 hCne hAne hCne F G hG_all.1.1 hrG ha,
            FUNCTOR0.th33 hAne hBne hCne F2 F1 hF1.1 hrF1 (FUNCTOR0.objMap_mem hAne G.toBimapStr ha),
            FUNCTOR0.th33 hCne hBne hAne G1 G2 hG2.1 hrG2 ha,
            FUNCTOR0.th33 hCne hBne hCne F2 _ hmid1_all.1.1 hrM ha,
            FUNCTOR0.th33 hCne hBne hBne _ G2 hG2.1 hrG2 ha,
            FUNCTOR0.th33 hBne hAne hBne F1 G1 hG1.1 hrG1 (FUNCTOR0.objMap_mem hBne G2.toBimapStr ha)]
      · intro a b ha hb _ f hf
        have hf1 := morphMap_mem_cov hCne hBne hG2.1 hG2cov.1 ha hb hf
        have ha1 := FUNCTOR0.objMap_mem hBne G2.toBimapStr ha
        have hb1 := FUNCTOR0.objMap_mem hBne G2.toBimapStr hb
        have hf2 := morphMap_mem_cov hBne hAne hG1.1 hG1cov.1 ha1 hb1 hf1
        have ha2 := FUNCTOR0.objMap_mem hAne G1.toBimapStr ha1
        have hb2 := FUNCTOR0.objMap_mem hAne G1.toBimapStr hb1
        have hrG2 := cov_isReflexive hCne hBne G2.toBimapStr hG2cov.1
        have hGobj_a := FUNCTOR0.th33 hCne hBne hAne G1 G2 hG2.1 hrG2 ha
        have hGobj_b := FUNCTOR0.th33 hCne hBne hAne G1 G2 hG2.1 hrG2 hb
        rw [FUNCTOR3.th6 hCne hAne hCne hG_all.1.1 hG_all.2.1 hF_all.1.1 ha hb hf,
            FUNCTOR3.th6 hCne hBne hAne hG2.1 hG2cov.1 hG1.1 ha hb hf,
            hGobj_a, hGobj_b,
            FUNCTOR3.th6 hAne hBne hCne hF1.1 hF1cov.1 hF2.1 ha2 hb2 hf2,
            FUNCTOR3.th6 hCne hBne hCne hmid1_all.1.1 hmid1_all.2.1 hF2.1 ha hb hf,
            FUNCTOR3.th6 hCne hBne hBne hG2.1 hG2cov.1 hF1G1_all.1.1 ha hb hf,
            FUNCTOR3.th6 hBne hAne hBne hG1.1 hG1cov.1 hF1.1 ha1 hb1 hf1]
        have hMa := FUNCTOR0.th33 hCne hBne hBne (FUNCTOR0.compFunctor hBne hAne hBne F1 G1 hG1.1) G2 hG2.1 hrG2 ha
        have hMb := FUNCTOR0.th33 hCne hBne hBne (FUNCTOR0.compFunctor hBne hAne hBne F1 G1 hG1.1) G2 hG2.1 hrG2 hb
        have hF1a := FUNCTOR0.th33 hBne hAne hBne F1 G1 hG1.1 (cov_isReflexive hBne hAne G1.toBimapStr hG1cov.1) ha1
        have hF1b := FUNCTOR0.th33 hBne hAne hBne F1 G1 hG1.1 (cov_isReflexive hBne hAne G1.toBimapStr hG1cov.1) hb1
        rw [hMa, hMb, hF1a, hF1b]
    have hR_eq : FUNCTOR0.compFunctor hCne hBne hCne F2
        (FUNCTOR0.compFunctor hCne hBne hBne (FUNCTOR0.idFunctor B.toAltGraph) G2 hG2.1)
        hmid2_all.1.1 = FUNCTOR0.compFunctor hCne hBne hCne F2 G2 hG2.1 :=
      th3 hCne hBne hCne hmid2_all.1.1 hG2.1 hIdG2 rfl
    rw [hFG_eq]
    rw [hR_eq] at hne1
    have hL_all := compFunctor_cov hCne hBne hCne hCcat hBcat hCcat hmid1_all.1 hmid1_all.2 hF2 hF2cov
    exact FUNCTOR3.th33 hCne hCne hCcat hL_all.1 hL_all.2 hF2G2_all.1 hF2G2_all.2 hidC.2.2.1 hidC.2.2.2 hne1 hF2G2
  exact ⟨F, G, hF_all.1, hF_all.2, hG_all.1, hG_all.2, hGF, hFG⟩

/-- `YELLOW18:5` (`Th5`) — isomorphic categories are equivalent. -/
theorem th5 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (hiso : FUNCTOR0.areIsomorphic A B) :
    areEquivalent A B hAne hBne := by
  rcases hiso with ⟨F, hF, hbij, hFcov⟩
  let G := FUNCTOR0.invFunctor hAne hBne F hbij
  have hG := FUNCTOR0.th48 hAne hBne hAcat.1 hBcat.1 hAcat.2.2 hBcat.2.2 F hF hFcov hbij
  have hGF : FUNCTOR0.compFunctor hAne hBne hAne G F hF.1 = FUNCTOR0.idFunctor A.toAltGraph :=
    FUNCTOR1.th19 hAne hBne F hF.1 hbij
  have hFG : FUNCTOR0.compFunctor hBne hAne hBne F G hG.1.1 = FUNCTOR0.idFunctor B.toAltGraph :=
    FUNCTOR1.th18 hAne hBne F hbij G hG.1.1 rfl
  have hidA := FUNCTOR0.idFunctor_idPreserving_compPreserving hAne hAcat.1 hAcat.2.2
  have hidB := FUNCTOR0.idFunctor_idPreserving_compPreserving hBne hBcat.1 hBcat.2.2
  refine ⟨F, G, hF, hFcov, hG.1, hG.2.2, ?_, ?_⟩
  · rw [hGF]; exact FUNCTOR3.areNaturallyEquivalent_refl hAne hAne hAcat.2.2 hAcat hidA.2.2.1 hidA.2.2.2
  · rw [hFG]; exact FUNCTOR3.areNaturallyEquivalent_refl hBne hBne hBcat.2.2 hBcat hidB.2.2.1 hidB.2.2.2

/-- `YELLOW18:sch 14` (`NatTransLambda`). -/
theorem sch_NatTransLambda
    {A B : ALTCAT_1.AltCatStr.{u}}
    (_hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (_hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (_hAcat : ALTCAT_3.isCategory A) (_hBcat : ALTCAT_3.isCategory B)
    {F G : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (_hF : FUNCTOR0.isFunctor F) (_hFcov : FUNCTOR0.isCovariantFunctor F)
    (_hG : FUNCTOR0.isFunctor G) (_hGcov : FUNCTOR0.isCovariantFunctor G)
    (T : TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∀ a, a ∈ A.carrier →
      T a ∈ ALTCAT_1.homSet B.toAltGraph (FUNCTOR0.objMap F.toBimapStr a) (FUNCTOR0.objMap G.toBimapStr a))
    (h2 : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b →
        ALTCAT_1.comp B (FUNCTOR0.objMap F.toBimapStr a) (FUNCTOR0.objMap F.toBimapStr b)
          (FUNCTOR0.objMap G.toBimapStr b) (T b) (FUNCTOR0.morphMap F a b f) =
        ALTCAT_1.comp B (FUNCTOR0.objMap F.toBimapStr a) (FUNCTOR0.objMap G.toBimapStr a)
          (FUNCTOR0.objMap G.toBimapStr b) (FUNCTOR0.morphMap G a b f) (T a)) :
    ∃ t, FUNCTOR2.isNaturalTransformation F G t ∧
      FUNCTOR2.isNaturallyTransformableTo F G ∧
      ∀ a, a ∈ A.carrier → FUNCTOR2.app t a = T a := by
  let t := PBOOLE.msLambda A.carrier T
  have ht_tr : FUNCTOR2.isTransformation F G t :=
    ⟨PBOOLE.msLambda_isManySortedSet _ _, fun a ha => by
      rw [PBOOLE.msLambda_apply _ ha]; exact h1 a ha⟩
  have ht_app : ∀ a, a ∈ A.carrier → FUNCTOR2.app t a = T a :=
    fun a ha => PBOOLE.msLambda_apply T ha
  have ht_nat : FUNCTOR2.isNatural F G t := by
    intro a b ha hb f hf
    rw [ht_app a ha, ht_app b hb]
    exact h2 a b ha hb (mem_ne hf) f hf
  have htr : FUNCTOR2.isTransformableTo F G := fun a ha => mem_ne (h1 a ha)
  have hnt : FUNCTOR2.isNaturallyTransformableTo F G := ⟨htr, t, ht_tr, ht_nat⟩
  exact ⟨t, ⟨ht_tr, ht_nat⟩, hnt, ht_app⟩

/-- `YELLOW18:sch 15` (`NatEquivalenceLambda`). -/
theorem sch_NatEquivalenceLambda
    {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    {F G : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hFcov : FUNCTOR0.isCovariantFunctor F)
    (hG : FUNCTOR0.isFunctor G) (hGcov : FUNCTOR0.isCovariantFunctor G)
    (T : TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∀ a, a ∈ A.carrier →
      T a ∈ ALTCAT_1.homSet B.toAltGraph (FUNCTOR0.objMap F.toBimapStr a) (FUNCTOR0.objMap G.toBimapStr a) ∧
      ALTCAT_1.homSet B.toAltGraph (FUNCTOR0.objMap G.toBimapStr a) (FUNCTOR0.objMap F.toBimapStr a) ≠ (∅ : TarskiSet.{u}) ∧
      ALTCAT_3.isIso B (FUNCTOR0.objMap F.toBimapStr a) (FUNCTOR0.objMap G.toBimapStr a) (T a))
    (h2 : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b →
        ALTCAT_1.comp B (FUNCTOR0.objMap F.toBimapStr a) (FUNCTOR0.objMap F.toBimapStr b)
          (FUNCTOR0.objMap G.toBimapStr b) (T b) (FUNCTOR0.morphMap F a b f) =
        ALTCAT_1.comp B (FUNCTOR0.objMap F.toBimapStr a) (FUNCTOR0.objMap G.toBimapStr a)
          (FUNCTOR0.objMap G.toBimapStr b) (FUNCTOR0.morphMap G a b f) (T a)) :
    ∃ t, FUNCTOR3.isNaturalEquivalence F G t ∧
      FUNCTOR3.areNaturallyEquivalent F G ∧
      ∀ a, a ∈ A.carrier → FUNCTOR2.app t a = T a := by
  obtain ⟨t, ht_nat, hnt, ht_app⟩ := sch_NatTransLambda hAne hBne hAcat hBcat hF hFcov hG hGcov T
    (fun a ha => (h1 a ha).1) h2
  have htr_rev : FUNCTOR2.isTransformableTo G F := fun a ha => (h1 a ha).2.1
  have hiso : ∀ a, a ∈ A.carrier →
      ALTCAT_3.isIso B (FUNCTOR0.objMap F.toBimapStr a) (FUNCTOR0.objMap G.toBimapStr a) (FUNCTOR2.app t a) :=
    fun a ha => ht_app a ha ▸ (h1 a ha).2.2
  have hne : FUNCTOR3.areNaturallyEquivalent F G := ⟨hnt, htr_rev, t, ht_nat, hiso⟩
  exact ⟨t, ⟨ht_nat, hiso⟩, hne, ht_app⟩


/-! ## Section 3: Dual categories -/

private theorem contra_isReflexive {C1 C2 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.BimapStr C1 C2) (hcon : FUNCTOR0.isContravariant F) :
    FUNCTOR0.isReflexive F :=
  (FUNCTOR0.def10 hC1 hC2 F).mpr (fun _o ho => FUNCTOR0.th23 hC1 hC2 F hcon ho ho)

private theorem morphMap_mem_contra {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hFfeas : FUNCTOR0.isFeasible F.toBimapStr) (hFcon : FUNCTOR0.isContravariant F.toBimapStr)
    {a b f : TarskiSet.{u}} (ha : a ∈ A.carrier) (hb : b ∈ A.carrier)
    (hf : f ∈ ALTCAT_1.homSet A.toAltGraph a b) :
    FUNCTOR0.morphMap F a b f ∈ ALTCAT_1.homSet B.toAltGraph
      (FUNCTOR0.objMap F.toBimapStr b) (FUNCTOR0.objMap F.toBimapStr a) := by
  have hp : TARSKI.pair a b ∈ ZFMISC_1.product A.carrier A.carrier := ZFMISC_1.th87.mpr ⟨ha, hb⟩
  have hFp := ((FUNCTOR0.def4 (prod_ne hBne hBne)).mp F.morphMap_untrans).2 (TARSKI.pair a b) hp
  have hdom_om : TARSKI.pair a b ∈ RELAT_1.dom F.ObjectMap := by
    rw [F.objectMap_bif.2.1 (prod_ne hBne hBne)]; exact hp
  have hcod : FUNCT_1.apply (RELAT_1.comp F.ObjectMap B.Arrows) (TARSKI.pair a b) =
      ALTCAT_1.homSet B.toAltGraph (FUNCTOR0.objMap F.toBimapStr b) (FUNCTOR0.objMap F.toBimapStr a) := by
    rw [FUNCT_1.th13 F.objectMap_bif.1.1.2 B.arrows_mss.1.2 hdom_om,
        FUNCTOR0.th23 hAne hBne F.toBimapStr hFcon ha hb]; rfl
  rw [hcod] at hFp
  have hneB : ALTCAT_1.homSet B.toAltGraph (FUNCTOR0.objMap F.toBimapStr b) (FUNCTOR0.objMap F.toBimapStr a) ≠ (∅ : TarskiSet.{u}) := by
    have := hFfeas a b ha hb (mem_ne hf)
    rw [FUNCTOR0.th23 hAne hBne F.toBimapStr hFcon ha hb] at this; exact this
  exact FUNCT_2.th5 hFp hneB hf

private theorem compFunctor_contra_contra {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B) (hCcat : ALTCAT_3.isCategory C)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hFcon : FUNCTOR0.isContravariantFunctor F)
    (hG : FUNCTOR0.isFunctor G) (hGcon : FUNCTOR0.isContravariantFunctor G) :
    FUNCTOR0.isFunctor (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) ∧
    FUNCTOR0.isCovariantFunctor (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) := by
  have hFref := contra_isReflexive hAne hBne F.toBimapStr hFcon.1
  have hfeas := FUNCTOR0.compFunctor_feasible hAne hBne hCne G F hF.1 hG.1
  have hcov := FUNCTOR0.compFunctor_Contra_Contra hAne hBne hCne G F hF.1 hFcon.1 hGcon.1
  have hid := FUNCTOR0.compFunctor_idPreserving hAne hBne hCne hAcat.2.2 hBcat.2.2 hCcat.2.2 G F hF.1 hFref hF.2.1 hG.2.1
  have hcp : FUNCTOR0.isCompPreserving (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) := by
    intro a b c f g ha hb hc hf hg
    obtain ⟨f', g', hf', hg', hf'eq, hg'eq, hFgf⟩ := hFcon.2 a b c f g ha hb hc hf hg
    have ha' := FUNCTOR0.objMap_mem hBne F.toBimapStr ha
    have hb' := FUNCTOR0.objMap_mem hBne F.toBimapStr hb
    have hc' := FUNCTOR0.objMap_mem hBne F.toBimapStr hc
    obtain ⟨g'', f'', hg'', hf'', hg''eq, hf''eq, hGgf⟩ := hGcon.2 _ _ _ g' f' hc' hb' ha' hg' hf'
    have hGFa := FUNCTOR0.th33 hAne hBne hCne G F hF.1 hFref ha
    have hGFb := FUNCTOR0.th33 hAne hBne hCne G F hF.1 hFref hb
    have hGFc := FUNCTOR0.th33 hAne hBne hCne G F hF.1 hFref hc
    have hGFm : ∀ x y m, x ∈ A.carrier → y ∈ A.carrier → m ∈ ALTCAT_1.homSet A.toAltGraph x y →
        FUNCTOR0.morphMap (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) x y m =
        FUNCTOR0.morphMap G (FUNCTOR0.objMap F.toBimapStr y) (FUNCTOR0.objMap F.toBimapStr x)
          (FUNCTOR0.morphMap F x y m) :=
      fun x y m hx hy hm => FUNCTOR3.th7 hAne hBne hCne hF.1 hFcon.1 hG.1 hx hy hm
    have hgf := ALTCAT_1.comp_mem A ha hb hc hg hf (hAcat.1 a b c ha hb hc (mem_ne hf) (mem_ne hg))
    refine ⟨f'', g'', hGFa.symm ▸ hGFb.symm ▸ hf'', hGFb.symm ▸ hGFc.symm ▸ hg'',
      by rw [hGFm a b f ha hb hf, ← hf'eq, hf''eq],
      by rw [hGFm b c g hb hc hg, ← hg'eq, hg''eq], ?_⟩
    rw [hGFm a c _ ha hc hgf, hFgf, hGgf, hGFa, hGFb, hGFc]
  exact ⟨⟨hfeas, hid, Or.inl ⟨hcov, hcp⟩⟩, ⟨hcov, hcp⟩⟩

private theorem compFunctor_contra_cov {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B) (hCcat : ALTCAT_3.isCategory C)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hFcon : FUNCTOR0.isContravariantFunctor F)
    (hG : FUNCTOR0.isFunctor G) (hGcov : FUNCTOR0.isCovariantFunctor G) :
    FUNCTOR0.isFunctor (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) ∧
    FUNCTOR0.isContravariantFunctor (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) := by
  have hFref := contra_isReflexive hAne hBne F.toBimapStr hFcon.1
  have hfeas := FUNCTOR0.compFunctor_feasible hAne hBne hCne G F hF.1 hG.1
  have hcon := FUNCTOR0.compFunctor_Contra_Cov hAne hBne hCne G F hF.1 hFcon.1 hGcov.1
  have hid := FUNCTOR0.compFunctor_idPreserving hAne hBne hCne hAcat.2.2 hBcat.2.2 hCcat.2.2 G F hF.1 hFref hF.2.1 hG.2.1
  have hcr : FUNCTOR0.isCompReversing (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) := by
    intro a b c f g ha hb hc hf hg
    obtain ⟨f', g', hf', hg', hf'eq, hg'eq, hFgf⟩ := hFcon.2 a b c f g ha hb hc hf hg
    have ha' := FUNCTOR0.objMap_mem hBne F.toBimapStr ha
    have hb' := FUNCTOR0.objMap_mem hBne F.toBimapStr hb
    have hc' := FUNCTOR0.objMap_mem hBne F.toBimapStr hc
    obtain ⟨g'', f'', hg'', hf'', hg''eq, hf''eq, hGgf⟩ := hGcov.2 _ _ _ g' f' hc' hb' ha' hg' hf'
    have hGFa := FUNCTOR0.th33 hAne hBne hCne G F hF.1 hFref ha
    have hGFb := FUNCTOR0.th33 hAne hBne hCne G F hF.1 hFref hb
    have hGFc := FUNCTOR0.th33 hAne hBne hCne G F hF.1 hFref hc
    have hGFm : ∀ x y m, x ∈ A.carrier → y ∈ A.carrier → m ∈ ALTCAT_1.homSet A.toAltGraph x y →
        FUNCTOR0.morphMap (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) x y m =
        FUNCTOR0.morphMap G (FUNCTOR0.objMap F.toBimapStr y) (FUNCTOR0.objMap F.toBimapStr x)
          (FUNCTOR0.morphMap F x y m) :=
      fun x y m hx hy hm => FUNCTOR3.th9 hAne hBne hCne hF.1 hFcon.1 hG.1 hx hy hm
    have hgf := ALTCAT_1.comp_mem A ha hb hc hg hf (hAcat.1 a b c ha hb hc (mem_ne hf) (mem_ne hg))
    refine ⟨f'', g'', hGFa.symm ▸ hGFb.symm ▸ hf'', hGFb.symm ▸ hGFc.symm ▸ hg'',
      by rw [hGFm a b f ha hb hf, ← hf'eq, hf''eq],
      by rw [hGFm b c g hb hc hg, ← hg'eq, hg''eq], ?_⟩
    rw [hGFm a c _ ha hc hgf, hFgf, hGgf, hGFa, hGFb, hGFc]
  exact ⟨⟨hfeas, hid, Or.inr ⟨hcon, hcr⟩⟩, ⟨hcon, hcr⟩⟩

private theorem compFunctor_cov_contra {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B) (hCcat : ALTCAT_3.isCategory C)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hFcov : FUNCTOR0.isCovariantFunctor F)
    (hG : FUNCTOR0.isFunctor G) (hGcon : FUNCTOR0.isContravariantFunctor G) :
    FUNCTOR0.isFunctor (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) ∧
    FUNCTOR0.isContravariantFunctor (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) := by
  have hFref := cov_isReflexive hAne hBne F.toBimapStr hFcov.1
  have hfeas := FUNCTOR0.compFunctor_feasible hAne hBne hCne G F hF.1 hG.1
  have hcon := FUNCTOR0.compFunctor_Cov_Contra hAne hBne hCne G F hF.1 hFcov.1 hGcon.1
  have hid := FUNCTOR0.compFunctor_idPreserving hAne hBne hCne hAcat.2.2 hBcat.2.2 hCcat.2.2 G F hF.1 hFref hF.2.1 hG.2.1
  have hcr : FUNCTOR0.isCompReversing (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) := by
    intro a b c f g ha hb hc hf hg
    obtain ⟨f', g', hf', hg', hf'eq, hg'eq, hFgf⟩ := hFcov.2 a b c f g ha hb hc hf hg
    have ha' := FUNCTOR0.objMap_mem hBne F.toBimapStr ha
    have hb' := FUNCTOR0.objMap_mem hBne F.toBimapStr hb
    have hc' := FUNCTOR0.objMap_mem hBne F.toBimapStr hc
    obtain ⟨f'', g'', hf'', hg'', hf''eq, hg''eq, hGgf⟩ := hGcon.2 _ _ _ f' g' ha' hb' hc' hf' hg'
    have hGFa := FUNCTOR0.th33 hAne hBne hCne G F hF.1 hFref ha
    have hGFb := FUNCTOR0.th33 hAne hBne hCne G F hF.1 hFref hb
    have hGFc := FUNCTOR0.th33 hAne hBne hCne G F hF.1 hFref hc
    have hGFm : ∀ x y m, x ∈ A.carrier → y ∈ A.carrier → m ∈ ALTCAT_1.homSet A.toAltGraph x y →
        FUNCTOR0.morphMap (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) x y m =
        FUNCTOR0.morphMap G (FUNCTOR0.objMap F.toBimapStr x) (FUNCTOR0.objMap F.toBimapStr y)
          (FUNCTOR0.morphMap F x y m) :=
      fun x y m hx hy hm => FUNCTOR3.th8 hAne hBne hCne hF.1 hFcov.1 hG.1 hx hy hm
    have hgf := ALTCAT_1.comp_mem A ha hb hc hg hf (hAcat.1 a b c ha hb hc (mem_ne hf) (mem_ne hg))
    refine ⟨f'', g'', hGFa.symm ▸ hGFb.symm ▸ hf'', hGFb.symm ▸ hGFc.symm ▸ hg'',
      by rw [hGFm a b f ha hb hf, ← hf'eq, hf''eq],
      by rw [hGFm b c g hb hc hg, ← hg'eq, hg''eq], ?_⟩
    rw [hGFm a c _ ha hc hgf, hFgf, hGgf, hGFa, hGFb, hGFc]
  exact ⟨⟨hfeas, hid, Or.inr ⟨hcon, hcr⟩⟩, ⟨hcon, hcr⟩⟩

private theorem swapDom_swapDom {f X Y : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hdom : RELAT_1.dom f ⊆ ZFMISC_1.product X Y) :
    FUNCT_4.swapDom (FUNCT_4.swapDom f) = f := by
  apply FUNCT_1.th2 (FUNCT_4.swapDom_isFunction _) hf
  · apply XBOOLE_0.def10.mpr
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rcases ((FUNCT_4.def2 _).1 p).mp hp with ⟨y, x, rfl, hyx⟩
      rcases ((FUNCT_4.def2 f).1 _).mp hyx with ⟨x', y', heq, hx'y'⟩
      obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 heq
      exact hx'y'
    · rcases (ZFMISC_1.def2 X Y p).mp (hdom p hp) with ⟨x, y, _, _, rfl⟩
      have h1 : TARSKI.pair y x ∈ RELAT_1.dom (FUNCT_4.swapDom f) :=
        ((FUNCT_4.def2 f).1 _).mpr ⟨x, y, rfl, hp⟩
      exact ((FUNCT_4.def2 _).1 _).mpr ⟨y, x, rfl, h1⟩
  · intro p hp
    rcases ((FUNCT_4.def2 _).1 p).mp hp with ⟨y, x, rfl, hyx⟩
    rcases ((FUNCT_4.def2 f).1 _).mp hyx with ⟨x', y', heq, hx'y'⟩
    obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 heq
    rw [(FUNCT_4.def2 _).2 y x hyx, (FUNCT_4.def2 f).2 x y hx'y']

/-- `YELLOW18:def 3` — `C1, C2 are_opposite`. -/
def areOpposite (C1 C2 : ALTCAT_1.AltCatStr.{u}) : Prop :=
  C2.carrier = C1.carrier ∧
  C2.Arrows = FUNCT_4.swapDom C1.Arrows ∧
  ∀ a b c, a ∈ C1.carrier → b ∈ C1.carrier → c ∈ C1.carrier →
    ALTCAT_1.compAt C2 a b c = FUNCT_4.swapDom (ALTCAT_1.compAt C1 c b a)

/-- Symmetry of `areOpposite`. -/
theorem areOpposite_symm {C1 C2 : ALTCAT_1.AltCatStr.{u}} (h : areOpposite C1 C2) :
    areOpposite C2 C1 := by
  rcases h with ⟨hcar, harr, hcomp⟩
  refine ⟨hcar.symm, ?_, ?_⟩
  · rw [harr]
    have hdom : RELAT_1.dom C1.Arrows ⊆ ZFMISC_1.product C1.carrier C1.carrier := by
      rw [C1.arrows_mss.2]
    exact (swapDom_swapDom C1.arrows_mss.1 hdom).symm
  · intro a b c ha hb hc
    have ha1 : a ∈ C1.carrier := hcar ▸ ha
    have hb1 : b ∈ C1.carrier := hcar ▸ hb
    have hc1 : c ∈ C1.carrier := hcar ▸ hc
    rw [hcomp c b a hc1 hb1 ha1]
    have hfn := ALTCAT_1.binComp_component C1.comp_bin ha1 hb1 hc1
    have hdom : RELAT_1.dom (ALTCAT_1.compAt C1 a b c) ⊆
        ZFMISC_1.product (ALTCAT_1.homSet C1.toAltGraph b c) (ALTCAT_1.homSet C1.toAltGraph a b) := by
      intro x hx
      rcases (RELAT_1.dom_iff _ x).mp hx with ⟨y, hxy⟩
      exact (ZFMISC_1.th87.mp (hfn.1.2 _ hxy)).1
    exact (swapDom_swapDom hfn.1.1 hdom).symm

/-- `YELLOW18:6` (`Th6`). -/
theorem th6 {A B : ALTCAT_1.AltCatStr.{u}} (h : areOpposite A B) {a : TarskiSet.{u}}
    (ha : a ∈ A.carrier) : a ∈ B.carrier :=
  h.1.symm ▸ ha

/-- `YELLOW18:7` (`Th7`). -/
theorem th7 {A B : ALTCAT_1.AltCatStr.{u}} (h : areOpposite A B) {a b : TarskiSet.{u}}
    (ha : a ∈ A.carrier) (hb : b ∈ A.carrier) :
    ALTCAT_1.homSet A.toAltGraph a b = ALTCAT_1.homSet B.toAltGraph b a := by
  unfold ALTCAT_1.homSet
  rw [h.2.1]
  have hdom : TARSKI.pair a b ∈ RELAT_1.dom A.Arrows := by
    rw [A.arrows_mss.2]; exact ZFMISC_1.th87.mpr ⟨ha, hb⟩
  exact ((FUNCT_4.def2 A.Arrows).2 a b hdom).symm

/-- `YELLOW18:8` (`Th8`). -/
theorem th8 {A B : ALTCAT_1.AltCatStr.{u}} (h : areOpposite A B) {a b f : TarskiSet.{u}}
    (ha : a ∈ A.carrier) (hb : b ∈ A.carrier) (hf : f ∈ ALTCAT_1.homSet A.toAltGraph a b) :
    f ∈ ALTCAT_1.homSet B.toAltGraph b a :=
  th7 h ha hb ▸ hf

/-- `YELLOW18:9` (`Th9`) — characterization of `areOpposite` for transitive `AltCatStr`. -/
theorem th9 {C1 C2 : ALTCAT_1.AltCatStr.{u}}
    (_h1ne : C1.carrier ≠ (∅ : TarskiSet.{u})) (h1t : ALTCAT_1.isTransitive C1.toAltGraph)
    (_h2ne : C2.carrier ≠ (∅ : TarskiSet.{u})) (h2t : ALTCAT_1.isTransitive C2.toAltGraph) :
    areOpposite C1 C2 ↔
      C2.carrier = C1.carrier ∧
      ∀ a b c, a ∈ C1.carrier → b ∈ C1.carrier → c ∈ C1.carrier →
        ALTCAT_1.homSet C1.toAltGraph a b = ALTCAT_1.homSet C2.toAltGraph b a ∧
        (ALTCAT_1.homSet C1.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
         ALTCAT_1.homSet C1.toAltGraph b c ≠ (∅ : TarskiSet.{u}) →
         ∀ f g, f ∈ ALTCAT_1.homSet C1.toAltGraph a b → g ∈ ALTCAT_1.homSet C1.toAltGraph b c →
           ALTCAT_1.comp C2 c b a f g = ALTCAT_1.comp C1 a b c g f) := by
  constructor
  · intro hop
    refine ⟨hop.1, fun a b c ha hb hc => ⟨th7 hop ha hb, fun _ _ f g hf hg => ?_⟩⟩
    unfold ALTCAT_1.comp
    rw [hop.2.2 c b a hc hb ha]
    have hfn := ALTCAT_1.binComp_component C1.comp_bin ha hb hc
    have hdom : TARSKI.pair g f ∈ RELAT_1.dom (ALTCAT_1.compAt C1 a b c) := by
      change TARSKI.pair g f ∈ RELAT_1.dom (FUNCT_1.apply C1.Comp (XTUPLE_0.triple a b c))
      rw [hfn.2.1 (h1t a b c ha hb hc (mem_ne hf) (mem_ne hg))]
      exact ZFMISC_1.th87.mpr ⟨hg, hf⟩
    exact (FUNCT_4.def2 (ALTCAT_1.compAt C1 a b c)).2 g f hdom
  · rintro ⟨hcar, h⟩
    have hdom_arr : RELAT_1.dom (FUNCT_4.swapDom C1.Arrows) = ZFMISC_1.product C1.carrier C1.carrier := by
      apply XBOOLE_0.def10.mpr
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · rcases ((FUNCT_4.def2 C1.Arrows).1 p).mp hp with ⟨x, y, rfl, hxy⟩
        rw [C1.arrows_mss.2] at hxy
        rcases ZFMISC_1.th87.mp hxy with ⟨hx, hy⟩
        exact ZFMISC_1.th87.mpr ⟨hy, hx⟩
      · rcases (ZFMISC_1.def2 C1.carrier C1.carrier p).mp hp with ⟨a, b, ha, hb, rfl⟩
        exact (FUNCT_4.th42 C1.Arrows b a).mp (C1.arrows_mss.2.symm ▸ ZFMISC_1.th87.mpr ⟨hb, ha⟩)
    have harr : C2.Arrows = FUNCT_4.swapDom C1.Arrows := by
      apply FUNCT_1.th2 C2.arrows_mss.1 (FUNCT_4.swapDom_isFunction C1.Arrows)
      · rw [C2.arrows_mss.2, hcar, hdom_arr]
      · intro p hp
        rw [C2.arrows_mss.2, hcar] at hp
        rcases (ZFMISC_1.def2 C1.carrier C1.carrier p).mp hp with ⟨b, a, hb, ha, rfl⟩
        have hdom1 : TARSKI.pair a b ∈ RELAT_1.dom C1.Arrows := by
          rw [C1.arrows_mss.2]; exact ZFMISC_1.th87.mpr ⟨ha, hb⟩
        rw [(FUNCT_4.def2 C1.Arrows).2 a b hdom1]
        exact (h a b a ha hb ha).1.symm
    refine ⟨hcar, harr, fun a b c ha hb hc => ?_⟩
    have ha2 : a ∈ C2.carrier := hcar.symm ▸ ha
    have hb2 : b ∈ C2.carrier := hcar.symm ▸ hb
    have hc2 : c ∈ C2.carrier := hcar.symm ▸ hc
    have hfn2 := ALTCAT_1.binComp_component C2.comp_bin ha2 hb2 hc2
    have hfn1 := ALTCAT_1.binComp_component C1.comp_bin hc hb ha
    have hab : ALTCAT_1.homSet C2.toAltGraph a b = ALTCAT_1.homSet C1.toAltGraph b a :=
      (h b a a hb ha ha).1.symm
    have hbc : ALTCAT_1.homSet C2.toAltGraph b c = ALTCAT_1.homSet C1.toAltGraph c b :=
      (h c b a hc hb ha).1.symm
    by_cases h1 : ALTCAT_1.homSet C1.toAltGraph c b = (∅ : TarskiSet.{u})
    · have he1 : ALTCAT_1.compAt C1 c b a = (∅ : TarskiSet.{u}) := by
        apply eq_empty_of_forall; intro x hx
        rcases (ZFMISC_1.def2 _ _ x).mp (hfn1.1.2 x hx) with ⟨q, _, hq, _, _⟩
        rcases (ZFMISC_1.def2 _ _ q).mp hq with ⟨_, f, _, hf, _⟩
        change f ∈ ALTCAT_1.homSet C1.toAltGraph c b at hf
        rw [h1] at hf; exact (XBOOLE_0.empty_iff f).mp hf
      have he2 : ALTCAT_1.compAt C2 a b c = (∅ : TarskiSet.{u}) := by
        apply eq_empty_of_forall; intro x hx
        rcases (ZFMISC_1.def2 _ _ x).mp (hfn2.1.2 x hx) with ⟨q, _, hq, _, _⟩
        rcases (ZFMISC_1.def2 _ _ q).mp hq with ⟨g, _, hg, _, _⟩
        change g ∈ ALTCAT_1.homSet C2.toAltGraph b c at hg
        rw [hbc, h1] at hg; exact (XBOOLE_0.empty_iff g).mp hg
      rw [he1, he2]
      exact (eq_empty_of_forall fun x hx => by
        rcases (FUNCT_4.swapDom_isFunction (∅ : TarskiSet.{u})).1 x hx with ⟨p, _, rfl⟩
        have hp := (RELAT_1.dom_iff _ p).mpr ⟨_, hx⟩
        rcases ((FUNCT_4.def2 (∅ : TarskiSet.{u})).1 p).mp hp with ⟨_, _, _, h0⟩
        rcases (RELAT_1.dom_iff (∅ : TarskiSet.{u}) _).mp h0 with ⟨_, h0'⟩; exact (XBOOLE_0.empty_iff _).mp h0').symm
    · by_cases h2 : ALTCAT_1.homSet C1.toAltGraph b a = (∅ : TarskiSet.{u})
      · have he1 : ALTCAT_1.compAt C1 c b a = (∅ : TarskiSet.{u}) := by
          apply eq_empty_of_forall; intro x hx
          rcases (ZFMISC_1.def2 _ _ x).mp (hfn1.1.2 x hx) with ⟨q, _, hq, _, _⟩
          rcases (ZFMISC_1.def2 _ _ q).mp hq with ⟨g, _, hg, _, _⟩
          change g ∈ ALTCAT_1.homSet C1.toAltGraph b a at hg
          rw [h2] at hg; exact (XBOOLE_0.empty_iff g).mp hg
        have he2 : ALTCAT_1.compAt C2 a b c = (∅ : TarskiSet.{u}) := by
          apply eq_empty_of_forall; intro x hx
          rcases (ZFMISC_1.def2 _ _ x).mp (hfn2.1.2 x hx) with ⟨q, _, hq, _, _⟩
          rcases (ZFMISC_1.def2 _ _ q).mp hq with ⟨_, f, _, hf, _⟩
          change f ∈ ALTCAT_1.homSet C2.toAltGraph a b at hf
          rw [hab, h2] at hf; exact (XBOOLE_0.empty_iff f).mp hf
        rw [he1, he2]
        exact (eq_empty_of_forall fun x hx => by
          rcases (FUNCT_4.swapDom_isFunction (∅ : TarskiSet.{u})).1 x hx with ⟨p, _, rfl⟩
          have hp := (RELAT_1.dom_iff _ p).mpr ⟨_, hx⟩
          rcases ((FUNCT_4.def2 (∅ : TarskiSet.{u})).1 p).mp hp with ⟨_, _, _, h0⟩
          rcases (RELAT_1.dom_iff (∅ : TarskiSet.{u}) _).mp h0 with ⟨_, h0'⟩; exact (XBOOLE_0.empty_iff _).mp h0').symm
      · have hca1 : ALTCAT_1.homSet C1.toAltGraph c a ≠ (∅ : TarskiSet.{u}) := h1t c b a hc hb ha h1 h2
        have hac2 : ALTCAT_1.homSet C2.toAltGraph a c ≠ (∅ : TarskiSet.{u}) :=
          h2t a b c ha2 hb2 hc2 (hab.symm ▸ h2) (hbc.symm ▸ h1)
        have hdom1 : RELAT_1.dom (ALTCAT_1.compAt C1 c b a) =
            ZFMISC_1.product (ALTCAT_1.homSet C1.toAltGraph b a) (ALTCAT_1.homSet C1.toAltGraph c b) :=
          hfn1.2.1 hca1
        have hdom2 : RELAT_1.dom (ALTCAT_1.compAt C2 a b c) =
            ZFMISC_1.product (ALTCAT_1.homSet C2.toAltGraph b c) (ALTCAT_1.homSet C2.toAltGraph a b) :=
          hfn2.2.1 hac2
        apply FUNCT_1.th2 hfn2.1.1 (FUNCT_4.swapDom_isFunction _)
        · change RELAT_1.dom (ALTCAT_1.compAt C2 a b c) = RELAT_1.dom (FUNCT_4.swapDom (ALTCAT_1.compAt C1 c b a))
          rw [hdom2, hab, hbc]
          apply XBOOLE_0.def10.mpr
          refine ⟨fun p hp => ?_, fun p hp => ?_⟩
          · rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨f, g, hf, hg, rfl⟩
            exact (FUNCT_4.th42 _ g f).mp (hdom1.symm ▸ ZFMISC_1.th87.mpr ⟨hg, hf⟩)
          · rcases ((FUNCT_4.def2 _).1 p).mp hp with ⟨g, f, rfl, hgf⟩
            rw [hdom1] at hgf
            rcases ZFMISC_1.th87.mp hgf with ⟨hg, hf⟩
            exact ZFMISC_1.th87.mpr ⟨hf, hg⟩
        · intro p hp
          change p ∈ RELAT_1.dom (ALTCAT_1.compAt C2 a b c) at hp
          rw [hdom2, hab, hbc] at hp
          rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨f, g, hf, hg, rfl⟩
          rw [(FUNCT_4.def2 _).2 g f (hdom1.symm ▸ ZFMISC_1.th87.mpr ⟨hg, hf⟩)]
          exact (h c b a hc hb ha).2 h1 h2 f g hf hg

/-- `YELLOW18:10` (`Th10`) — opposite categories share identities. -/
theorem th10 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (hop : areOpposite A B) {a : TarskiSet.{u}} (ha : a ∈ A.carrier) :
    ALTCAT_1.idm A a = ALTCAT_1.idm B a := by
  have haB : a ∈ B.carrier := th6 hop ha
  have hidA : ALTCAT_1.idm A a ∈ ALTCAT_1.homSet A.toAltGraph a a := ALTCAT_1.th19 hAcat.2.2 ha
  have hidB : ALTCAT_1.idm B a ∈ ALTCAT_1.homSet B.toAltGraph a a := ALTCAT_1.th19 hBcat.2.2 haB
  have hidBA : ALTCAT_1.idm B a ∈ ALTCAT_1.homSet A.toAltGraph a a := th8 (areOpposite_symm hop) haB haB hidB
  have hidAB : ALTCAT_1.idm A a ∈ ALTCAT_1.homSet B.toAltGraph a a := th8 hop ha ha hidA
  have h1 : ALTCAT_1.comp A a a a (ALTCAT_1.idm B a) (ALTCAT_1.idm A a) = ALTCAT_1.idm B a :=
    (ALTCAT_1.idm_spec hAcat.2.2 ha).2 a ha (mem_ne hidBA) _ hidBA
  have h2 : ALTCAT_1.comp B a a a (ALTCAT_1.idm A a) (ALTCAT_1.idm B a) = ALTCAT_1.idm A a :=
    (ALTCAT_1.idm_spec hBcat.2.2 haB).2 a haB (mem_ne hidAB) _ hidAB
  have h3 : ALTCAT_1.comp B a a a (ALTCAT_1.idm A a) (ALTCAT_1.idm B a) =
      ALTCAT_1.comp A a a a (ALTCAT_1.idm B a) (ALTCAT_1.idm A a) :=
    ((th9 hAne hAcat.1 hBne hBcat.1).mp hop).2 a a a ha ha ha |>.2 (mem_ne hidA) (mem_ne hidBA) _ _ hidA hidBA
  exact h2.symm.trans (h3.trans h1)

/-- `YELLOW18:11` (`Th11`) — opposite of an associative category is associative. -/
theorem th11 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAt : ALTCAT_1.isTransitive A.toAltGraph)
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u})) (hBt : ALTCAT_1.isTransitive B.toAltGraph)
    (hop : areOpposite A B) (hAassoc : ALTCAT_1.isAssociative A) :
    ALTCAT_1.isAssociative B := by
  have h9 := (th9 hAne hAt hBne hBt).mp hop
  intro a b c d ha hb hc hd f g h hf hg hh
  have haA : a ∈ A.carrier := hop.1 ▸ ha
  have hbA : b ∈ A.carrier := hop.1 ▸ hb
  have hcA : c ∈ A.carrier := hop.1 ▸ hc
  have hdA : d ∈ A.carrier := hop.1 ▸ hd
  have hfA : f ∈ ALTCAT_1.homSet A.toAltGraph b a := th8 (areOpposite_symm hop) ha hb hf
  have hgA : g ∈ ALTCAT_1.homSet A.toAltGraph c b := th8 (areOpposite_symm hop) hb hc hg
  have hhA : h ∈ ALTCAT_1.homSet A.toAltGraph d c := th8 (areOpposite_symm hop) hc hd hh
  have hgfB : ALTCAT_1.comp B a b c g f = ALTCAT_1.comp A c b a f g :=
    (h9.2 c b a hcA hbA haA).2 (mem_ne hgA) (mem_ne hfA) g f hgA hfA
  have hhgB : ALTCAT_1.comp B b c d h g = ALTCAT_1.comp A d c b g h :=
    (h9.2 d c b hdA hcA hbA).2 (mem_ne hhA) (mem_ne hgA) h g hhA hgA
  have hgfA : ALTCAT_1.comp A c b a f g ∈ ALTCAT_1.homSet A.toAltGraph c a :=
    ALTCAT_1.comp_mem A hcA hbA haA hfA hgA (hAt c b a hcA hbA haA (mem_ne hgA) (mem_ne hfA))
  have hhgA : ALTCAT_1.comp A d c b g h ∈ ALTCAT_1.homSet A.toAltGraph d b :=
    ALTCAT_1.comp_mem A hdA hcA hbA hgA hhA (hAt d c b hdA hcA hbA (mem_ne hhA) (mem_ne hgA))
  change ALTCAT_1.comp B a c d h (ALTCAT_1.comp B a b c g f) =
    ALTCAT_1.comp B a b d (ALTCAT_1.comp B b c d h g) f
  rw [hgfB, hhgB,
      (h9.2 d c a hdA hcA haA).2 (mem_ne hhA) (mem_ne hgfA) h _ hhA hgfA,
      (h9.2 d b a hdA hbA haA).2 (mem_ne hhgA) (mem_ne hfA) _ f hhgA hfA]
  exact (hAassoc d c b a hdA hcA hbA haA h g f hhA hgA hfA).symm

/-- `YELLOW18:12` (`Th12`) — opposite of a category with units has units. -/
theorem th12 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAt : ALTCAT_1.isTransitive A.toAltGraph)
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u})) (hBt : ALTCAT_1.isTransitive B.toAltGraph)
    (hop : areOpposite A B) (hAu : ALTCAT_1.isWithUnits A) :
    ALTCAT_1.isWithUnits B := by
  have h9 := (th9 hAne hAt hBne hBt).mp hop
  refine ⟨?_, ?_⟩
  · intro a ha
    have haA : a ∈ A.carrier := hop.1 ▸ ha
    have hid := ALTCAT_1.th19 hAu haA
    refine ⟨ALTCAT_1.idm A a, th8 hop haA haA hid, fun b hb g hg => ?_⟩
    have hbA : b ∈ A.carrier := hop.1 ▸ hb
    have hgA : g ∈ ALTCAT_1.homSet A.toAltGraph a b := th8 (areOpposite_symm hop) hb ha hg
    change ALTCAT_1.comp B b a a (ALTCAT_1.idm A a) g = g
    rw [(h9.2 a a b haA haA hbA).2 (mem_ne hid) (mem_ne hgA) _ g hid hgA]
    exact (ALTCAT_1.idm_spec hAu haA).2 b hbA (mem_ne hgA) g hgA
  · intro a ha
    have haA : a ∈ A.carrier := hop.1 ▸ ha
    have hid := ALTCAT_1.th19 hAu haA
    refine ⟨ALTCAT_1.idm A a, th8 hop haA haA hid, fun b hb g hg => ?_⟩
    have hbA : b ∈ A.carrier := hop.1 ▸ hb
    have hgA : g ∈ ALTCAT_1.homSet A.toAltGraph b a := th8 (areOpposite_symm hop) ha hb hg
    change ALTCAT_1.comp B a a b g (ALTCAT_1.idm A a) = g
    rw [(h9.2 b a a hbA haA haA).2 (mem_ne hgA) (mem_ne hid) g _ hgA hid]
    exact ALTCAT_1.idm_left hAu hbA haA (mem_ne hgA) hgA

/-- `YELLOW18:13` (`Th13`) — uniqueness of opposite category. -/
theorem th13 {C C1 C2 : ALTCAT_1.AltCatStr.{u}} (h1 : areOpposite C C1) :
    areOpposite C C2 ↔ C1 = C2 := by
  constructor
  · intro h2
    have hcar : C1.carrier = C2.carrier := h1.1.trans h2.1.symm
    have harr : C1.Arrows = C2.Arrows := h1.2.1.trans h2.2.1.symm
    have hcomp : C1.Comp = C2.Comp := by
      apply FUNCT_1.th2 C1.comp_bin.1.1 C2.comp_bin.1.1
      · rw [C1.comp_bin.1.2, C2.comp_bin.1.2, hcar]
      · intro p hp
        rw [C1.comp_bin.1.2, h1.1] at hp
        rcases (ZFMISC_1.def2 (ZFMISC_1.product C.carrier C.carrier) C.carrier p).mp hp with ⟨ab, c, hab, hc, rfl⟩
        rcases (ZFMISC_1.def2 C.carrier C.carrier ab).mp hab with ⟨a, b, ha, hb, rfl⟩
        exact (h1.2.2 a b c ha hb hc).trans (h2.2.2 a b c ha hb hc).symm
    cases C1 with | mk g1 c1 b1 =>
      cases C2 with | mk g2 c2 b2 =>
        cases g1 with | mk car1 arr1 a1 =>
          cases g2 with | mk car2 arr2 a2 =>
            dsimp only at hcar harr hcomp; subst hcar; subst harr; subst hcomp; rfl
  · intro heq; rw [← heq]; exact h1

theorem opp_exists {C : ALTCAT_1.AltCatStr.{u}}
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u})) (hCt : ALTCAT_1.isTransitive C.toAltGraph) :
    ∃ D : ALTCAT_1.AltCatStr.{u},
      D.carrier ≠ (∅ : TarskiSet.{u}) ∧ ALTCAT_1.isTransitive D.toAltGraph ∧ areOpposite C D := by
  obtain ⟨D, hDne, hDt, hDc, hDhom, hDcomp⟩ := sch_AltCatStrLambda C.carrier hCne
    (fun a b => ALTCAT_1.homSet C.toAltGraph b a)
    (fun a b c f g => ALTCAT_1.comp C c b a f g)
    (fun a b c f g ha hb hc hf hg =>
      ALTCAT_1.comp_mem C hc hb ha hf hg (hCt c b a hc hb ha (mem_ne hg) (mem_ne hf)))
  have hop : areOpposite C D := (th9 hCne hCt hDne hDt).mpr ⟨hDc, fun a b c ha hb hc =>
    ⟨(hDhom b a (hDc.symm ▸ hb) (hDc.symm ▸ ha)).symm, fun hab hbc f g hf hg => by
      have hfD : f ∈ ALTCAT_1.homSet D.toAltGraph b a :=
        (hDhom b a (hDc.symm ▸ hb) (hDc.symm ▸ ha)).symm ▸ hf
      have hgD : g ∈ ALTCAT_1.homSet D.toAltGraph c b :=
        (hDhom c b (hDc.symm ▸ hc) (hDc.symm ▸ hb)).symm ▸ hg
      exact hDcomp c b a (hDc.symm ▸ hc) (hDc.symm ▸ hb) (hDc.symm ▸ ha) (mem_ne hgD) (mem_ne hfD) g f hgD hfD⟩⟩
  exact ⟨D, hDne, hDt, hop⟩

/-- `YELLOW18:def 4` — `C opp`, the opposite `AltCatStr` of a transitive non-empty `AltCatStr`. -/
noncomputable def opp (C : ALTCAT_1.AltCatStr.{u})
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u})) (hCt : ALTCAT_1.isTransitive C.toAltGraph) :
    ALTCAT_1.AltCatStr.{u} :=
  (opp_exists hCne hCt).choose

/-- `YELLOW18:def 4` specification. -/
theorem opp_spec {C : ALTCAT_1.AltCatStr.{u}}
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u})) (hCt : ALTCAT_1.isTransitive C.toAltGraph) :
    (opp C hCne hCt).carrier ≠ (∅ : TarskiSet.{u}) ∧
    ALTCAT_1.isTransitive (opp C hCne hCt).toAltGraph ∧
    areOpposite C (opp C hCne hCt) :=
  (opp_exists hCne hCt).choose_spec

/-- Cluster registration: `C opp` is associative when `C` is associative. -/
theorem reg_opp_associative {C : ALTCAT_1.AltCatStr.{u}}
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u})) (hCt : ALTCAT_1.isTransitive C.toAltGraph)
    (hCa : ALTCAT_1.isAssociative C) :
    ALTCAT_1.isAssociative (opp C hCne hCt) :=
  th11 hCne hCt (opp_spec hCne hCt).1 (opp_spec hCne hCt).2.1 (opp_spec hCne hCt).2.2 hCa

/-- Cluster registration: `C opp` has units when `C` has units. -/
theorem reg_opp_withUnits {C : ALTCAT_1.AltCatStr.{u}}
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u})) (hCt : ALTCAT_1.isTransitive C.toAltGraph)
    (hCu : ALTCAT_1.isWithUnits C) :
    ALTCAT_1.isWithUnits (opp C hCne hCt) :=
  th12 hCne hCt (opp_spec hCne hCt).1 (opp_spec hCne hCt).2.1 (opp_spec hCne hCt).2.2 hCu

theorem opp_isCategory {C : ALTCAT_1.AltCatStr.{u}}
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u})) (hCcat : ALTCAT_3.isCategory C) :
    ALTCAT_3.isCategory (opp C hCne hCcat.1) :=
  ⟨(opp_spec hCne hCcat.1).2.1, reg_opp_associative hCne hCcat.1 hCcat.2.1,
   reg_opp_withUnits hCne hCcat.1 hCcat.2.2⟩

theorem dualizingFunc_exists {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (hop : areOpposite A B) :
    ∃ F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph,
      FUNCTOR0.isFunctor F ∧ FUNCTOR0.isContravariantFunctor F ∧
      (∀ a, a ∈ A.carrier → FUNCTOR0.objMap F.toBimapStr a = a) ∧
      ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
        ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b → FUNCTOR0.morphMap F a b f = f :=
  sch_ContravariantFunctorLambda hAne hBne hAcat hBcat (fun a => a) (fun _ _ f => f)
    (fun _ ha => th6 hop ha)
    (fun _ _ ha hb _ _f hf => th8 hop ha hb hf)
    (fun a b c ha hb hc hab hbc f g hf hg =>
      (((th9 hAne hAcat.1 hBne hBcat.1).mp hop).2 a b c ha hb hc).2 hab hbc f g hf hg |>.symm)
    (fun _ ha => th10 hAne hBne hAcat hBcat hop ha)

/-- `YELLOW18:def 5` — `dualizing-func(A, B)`. -/
noncomputable def dualizingFunc {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (hop : areOpposite A B) : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph :=
  (dualizingFunc_exists hAne hBne hAcat hBcat hop).choose

/-- `YELLOW18:def 5` specification. -/
theorem dualizingFunc_spec {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (hop : areOpposite A B) :
    FUNCTOR0.isFunctor (dualizingFunc hAne hBne hAcat hBcat hop) ∧
    FUNCTOR0.isContravariantFunctor (dualizingFunc hAne hBne hAcat hBcat hop) ∧
    (∀ a, a ∈ A.carrier → FUNCTOR0.objMap (dualizingFunc hAne hBne hAcat hBcat hop).toBimapStr a = a) ∧
    ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b →
        FUNCTOR0.morphMap (dualizingFunc hAne hBne hAcat hBcat hop) a b f = f :=
  (dualizingFunc_exists hAne hBne hAcat hBcat hop).choose_spec

/-- `YELLOW18:14` (`Th14`) — `dualizing-func(A, B) * dualizing-func(B, A) = id B`. -/
theorem th14 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (hop : areOpposite A B) :
    FUNCTOR0.compFunctor hBne hAne hBne
      (dualizingFunc hAne hBne hAcat hBcat hop)
      (dualizingFunc hBne hAne hBcat hAcat (areOpposite_symm hop))
      (dualizingFunc_spec hBne hAne hBcat hAcat (areOpposite_symm hop)).1.1 =
    FUNCTOR0.idFunctor B.toAltGraph := by
  have hAB := dualizingFunc_spec hAne hBne hAcat hBcat hop
  have hBA := dualizingFunc_spec hBne hAne hBcat hAcat (areOpposite_symm hop)
  have hcomp := compFunctor_contra_contra hBne hAne hBne hBcat hAcat hBcat hBA.1 hBA.2.1 hAB.1 hAB.2.1
  have hidB := FUNCTOR0.idFunctor_idPreserving_compPreserving hBne hBcat.1 hBcat.2.2
  apply th1 hBne hBne hBcat hBcat hcomp.1 hcomp.2 hidB.2.2.1 hidB.2.2.2
  · intro b hb
    have hr := contra_isReflexive hBne hAne _ hBA.2.1.1
    rw [FUNCTOR0.th33 hBne hAne hBne _ _ hBA.1.1 hr hb, hBA.2.2.1 b hb,
        hAB.2.2.1 b (th6 (areOpposite_symm hop) hb), FUNCTOR0.th29 hb]
  · intro a b ha hb _ f hf
    have haA := th6 (areOpposite_symm hop) ha
    have hbA := th6 (areOpposite_symm hop) hb
    have hfA := th8 (areOpposite_symm hop) ha hb hf
    rw [FUNCTOR3.th7 hBne hAne hBne hBA.1.1 hBA.2.1.1 hAB.1.1 ha hb hf,
        hBA.2.2.1 a ha, hBA.2.2.1 b hb, hBA.2.2.2 a b ha hb (mem_ne hf) f hf,
        hAB.2.2.2 b a hbA haA (mem_ne hfA) f hfA, FUNCTOR0.th30 ha hb hf]

/-- `YELLOW18:15` (`Th15`) — `dualizing-func(A, B)` is bijective. -/
theorem th15 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (hop : areOpposite A B) :
    FUNCTOR0.isBijective (dualizingFunc hAne hBne hAcat hBcat hop) := by
  have hAB := dualizingFunc_spec hAne hBne hAcat hBcat hop
  exact sch_ContraBijectiveSch hAne hBne hAcat hBcat hAB.1 hAB.2.1 (fun a => a) (fun _ _ f => f)
    hAB.2.2.1 hAB.2.2.2 (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ h => h)
    (fun a b ha hb _ f hf =>
      ⟨b, a, f, th6 (areOpposite_symm hop) hb, th6 (areOpposite_symm hop) ha,
       mem_ne (th8 (areOpposite_symm hop) ha hb hf), th8 (areOpposite_symm hop) ha hb hf, rfl, rfl, rfl⟩)

/-- Cluster registration: `dualizing-func(A, A opp)` is bijective. -/
theorem reg_dualizingFunc_opp_bijective {A : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAcat : ALTCAT_3.isCategory A) :
    FUNCTOR0.isBijective (dualizingFunc hAne (opp_spec hAne hAcat.1).1 hAcat
      (opp_isCategory hAne hAcat) (opp_spec hAne hAcat.1).2.2) :=
  th15 hAne (opp_spec hAne hAcat.1).1 hAcat (opp_isCategory hAne hAcat) (opp_spec hAne hAcat.1).2.2

/-- Cluster registration: `dualizing-func(A opp, A)` is bijective. -/
theorem reg_dualizingFunc_opp_inv_bijective {A : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAcat : ALTCAT_3.isCategory A) :
    FUNCTOR0.isBijective (dualizingFunc (opp_spec hAne hAcat.1).1 hAne
      (opp_isCategory hAne hAcat) hAcat (areOpposite_symm (opp_spec hAne hAcat.1).2.2)) :=
  th15 (opp_spec hAne hAcat.1).1 hAne (opp_isCategory hAne hAcat) hAcat
    (areOpposite_symm (opp_spec hAne hAcat.1).2.2)

/-- `YELLOW18:16` (`Th16`) — opposite categories are anti-isomorphic. -/
theorem th16 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (hop : areOpposite A B) :
    FUNCTOR0.areAntiIsomorphic A B :=
  ⟨dualizingFunc hAne hBne hAcat hBcat hop,
   (dualizingFunc_spec hAne hBne hAcat hBcat hop).1,
   th15 hAne hBne hAcat hBcat hop,
   (dualizingFunc_spec hAne hBne hAcat hBcat hop).2.1⟩

private theorem compFunctor_bijective {A B C : ALTCAT_1.AltGraph.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hC : C.carrier ≠ (∅ : TarskiSet.{u}))
    {F : FUNCTOR0.FunctorStr A B} {G : FUNCTOR0.FunctorStr B C}
    (hFfeas : FUNCTOR0.isFeasible F.toBimapStr)
    (hFbij : FUNCTOR0.isBijective F) (hGbij : FUNCTOR0.isBijective G) :
    FUNCTOR0.isBijective (FUNCTOR0.compFunctor hA hB hC G F hFfeas) :=
  ⟨⟨FUNCTOR1.th6 hA hB hC F G hFfeas hFbij.1.1 hGbij.1.1,
    FUNCTOR1.th7 hA hB hC F G hFfeas hFbij.1.2 hGbij.1.2⟩,
   ⟨FUNCTOR1.th9 hA hB hC F G hFfeas hFbij.2.1 hGbij.2.1,
    FUNCTOR1.th8 hA hB hC F G hFfeas hFbij.2.2 hGbij.2.2⟩⟩

/-- `YELLOW18:17` (`Th17`). -/
theorem th17 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B) (hCcat : ALTCAT_3.isCategory C)
    (hop : areOpposite A B) :
    FUNCTOR0.areIsomorphic A C ↔ FUNCTOR0.areAntiIsomorphic B C := by
  have hBA := dualizingFunc_spec hBne hAne hBcat hAcat (areOpposite_symm hop)
  have hBAbij := th15 hBne hAne hBcat hAcat (areOpposite_symm hop)
  have hAB := dualizingFunc_spec hAne hBne hAcat hBcat hop
  have hABbij := th15 hAne hBne hAcat hBcat hop
  constructor
  · rintro ⟨F, hF, hFbij, hFcov⟩
    have hc := compFunctor_contra_cov hBne hAne hCne hBcat hAcat hCcat hBA.1 hBA.2.1 hF hFcov
    exact ⟨_, hc.1, compFunctor_bijective hBne hAne hCne hBA.1.1 hBAbij hFbij, hc.2⟩
  · rintro ⟨F, hF, hFbij, hFcon⟩
    have hc := compFunctor_contra_contra hAne hBne hCne hAcat hBcat hCcat hAB.1 hAB.2.1 hF hFcon
    exact ⟨_, hc.1, compFunctor_bijective hAne hBne hCne hAB.1.1 hABbij hFbij, hc.2⟩

/-- `YELLOW18:18` (`Th18`). -/
theorem th18 {A B C D : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u})) (hDne : D.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (hCcat : ALTCAT_3.isCategory C) (hDcat : ALTCAT_3.isCategory D)
    (hAB : areOpposite A B) (hCD : areOpposite C D)
    (hAC : FUNCTOR0.areIsomorphic A C) : FUNCTOR0.areIsomorphic B D := by
  have hBC : FUNCTOR0.areAntiIsomorphic B C := (th17 hAne hBne hCne hAcat hBcat hCcat hAB).mp hAC
  have hCB : FUNCTOR0.areAntiIsomorphic C B :=
    FUNCTOR0.areAntiIsomorphic_symm hBne hCne hBcat.1 hCcat.1 hBcat.2.2 hCcat.2.2 hBC
  have hDB : FUNCTOR0.areIsomorphic D B :=
    (th17 hDne hCne hBne hDcat hCcat hBcat (areOpposite_symm hCD)).mpr hCB
  exact FUNCTOR0.areIsomorphic_symm hDne hBne hDcat.1 hBcat.1 hDcat.2.2 hBcat.2.2 hDB

/-- `YELLOW18:19` (`Th19`). -/
theorem th19 {A B C D : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u})) (hDne : D.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (hCcat : ALTCAT_3.isCategory C) (hDcat : ALTCAT_3.isCategory D)
    (hAB : areOpposite A B) (hCD : areOpposite C D)
    (hAC : FUNCTOR0.areAntiIsomorphic A C) : FUNCTOR0.areAntiIsomorphic B D := by
  have hBC : FUNCTOR0.areIsomorphic B C :=
    (th17 hBne hAne hCne hBcat hAcat hCcat (areOpposite_symm hAB)).mpr hAC
  have hCB : FUNCTOR0.areIsomorphic C B :=
    FUNCTOR0.areIsomorphic_symm hBne hCne hBcat.1 hCcat.1 hBcat.2.2 hCcat.2.2 hBC
  have hDB : FUNCTOR0.areAntiIsomorphic D B :=
    (th17 hCne hDne hBne hCcat hDcat hBcat hCD).mp hCB
  exact FUNCTOR0.areAntiIsomorphic_symm hDne hBne hDcat.1 hBcat.1 hDcat.2.2 hBcat.2.2 hDB

/-- `YELLOW18:Lm1`. -/
theorem lm1 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (hop : areOpposite A B) {a b f : TarskiSet.{u}}
    (ha : a ∈ A.carrier) (hb : b ∈ A.carrier)
    (hab : ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}))
    (hba : ALTCAT_1.homSet A.toAltGraph b a ≠ (∅ : TarskiSet.{u}))
    (hf : f ∈ ALTCAT_1.homSet A.toAltGraph a b) :
    (ALTCAT_3.isRetraction A a b f → ALTCAT_3.isCoretraction B b a f) ∧
    (ALTCAT_3.isCoretraction A a b f → ALTCAT_3.isRetraction B b a f) := by
  have h9 := (th9 hAne hAcat.1 hBne hBcat.1).mp hop
  constructor
  · rintro ⟨g, hg, hfg⟩
    refine ⟨g, th8 hop hb ha hg, ?_⟩
    change ALTCAT_1.comp B b a b g f = ALTCAT_1.idm B b
    rw [(h9.2 b a b hb ha hb).2 hba hab g f hg hf, hfg, th10 hAne hBne hAcat hBcat hop hb]
  · rintro ⟨g, hg, hgf⟩
    refine ⟨g, th8 hop hb ha hg, ?_⟩
    change ALTCAT_1.comp B a b a f g = ALTCAT_1.idm B a
    rw [(h9.2 a b a ha hb ha).2 hab hba f g hf hg, hgf, th10 hAne hBne hAcat hBcat hop ha]

/-- `YELLOW18:20` (`Th20`). -/
theorem th20 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (hop : areOpposite A B) {a b f : TarskiSet.{u}}
    (ha : a ∈ A.carrier) (hb : b ∈ A.carrier)
    (hab : ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}))
    (hba : ALTCAT_1.homSet A.toAltGraph b a ≠ (∅ : TarskiSet.{u}))
    (hf : f ∈ ALTCAT_1.homSet A.toAltGraph a b) :
    ALTCAT_3.isRetraction A a b f ↔ ALTCAT_3.isCoretraction B b a f :=
  ⟨(lm1 hAne hBne hAcat hBcat hop ha hb hab hba hf).1,
   (lm1 hBne hAne hBcat hAcat (areOpposite_symm hop) (th6 hop hb) (th6 hop ha)
     (th7 hop ha hb ▸ hab) (th7 hop hb ha ▸ hba) (th8 hop ha hb hf)).2⟩

/-- `YELLOW18:21` (`Th21`). -/
theorem th21 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (hop : areOpposite A B) {a b f : TarskiSet.{u}}
    (ha : a ∈ A.carrier) (hb : b ∈ A.carrier)
    (hab : ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}))
    (hba : ALTCAT_1.homSet A.toAltGraph b a ≠ (∅ : TarskiSet.{u}))
    (hf : f ∈ ALTCAT_1.homSet A.toAltGraph a b) :
    ALTCAT_3.isCoretraction A a b f ↔ ALTCAT_3.isRetraction B b a f :=
  ⟨(lm1 hAne hBne hAcat hBcat hop ha hb hab hba hf).2,
   (lm1 hBne hAne hBcat hAcat (areOpposite_symm hop) (th6 hop hb) (th6 hop ha)
     (th7 hop ha hb ▸ hab) (th7 hop hb ha ▸ hba) (th8 hop ha hb hf)).1⟩

/-- `YELLOW18:22` (`Th22`) — inverses of isomorphisms coincide in opposite categories. -/
theorem th22 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (hop : areOpposite A B) {a b f : TarskiSet.{u}}
    (ha : a ∈ A.carrier) (hb : b ∈ A.carrier)
    (hab : ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}))
    (hba : ALTCAT_1.homSet A.toAltGraph b a ≠ (∅ : TarskiSet.{u}))
    (hf : f ∈ ALTCAT_1.homSet A.toAltGraph a b)
    (hret : ALTCAT_3.isRetraction A a b f) (hcor : ALTCAT_3.isCoretraction A a b f) :
    ALTCAT_3.inv B b a f = ALTCAT_3.inv A a b f := by
  have hisoA : ALTCAT_3.isIso A a b f := (ALTCAT_3.th6 hAcat ha hb hf).mpr ⟨hret, hcor⟩
  have h9 := (th9 hAne hAcat.1 hBne hBcat.1).mp hop
  have hisoB : ALTCAT_3.isIso B b a f :=
    (ALTCAT_3.th6 hBcat (th6 hop hb) (th6 hop ha) (th8 hop ha hb hf)).mpr
      ⟨(th21 hAne hBne hAcat hBcat hop ha hb hab hba hf).mp hcor,
       (th20 hAne hBne hAcat hBcat hop ha hb hab hba hf).mp hret⟩
  have h2 : ALTCAT_1.comp B a b a f (ALTCAT_3.inv A a b f) = ALTCAT_1.idm B a := by
    rw [(h9.2 a b a ha hb ha).2 hab hba f _ hf hisoA.1, hisoA.2.2, th10 hAne hBne hAcat hBcat hop ha]
  have hBmem : ALTCAT_3.inv A a b f ∈ ALTCAT_1.homSet B.toAltGraph a b := th8 hop hb ha hisoA.1
  calc ALTCAT_3.inv B b a f
      = ALTCAT_1.comp B a a b (ALTCAT_3.inv B b a f) (ALTCAT_1.idm B a) :=
        ((ALTCAT_1.idm_spec hBcat.2.2 (th6 hop ha)).2 b (th6 hop hb) (mem_ne hisoB.1) _ hisoB.1).symm
    _ = ALTCAT_1.comp B a a b (ALTCAT_3.inv B b a f) (ALTCAT_1.comp B a b a f (ALTCAT_3.inv A a b f)) := by
        rw [h2]
    _ = ALTCAT_1.comp B a b b (ALTCAT_1.comp B b a b (ALTCAT_3.inv B b a f) f) (ALTCAT_3.inv A a b f) :=
        hBcat.2.1 a b a b (th6 hop ha) (th6 hop hb) (th6 hop ha) (th6 hop hb)
          (ALTCAT_3.inv A a b f) f (ALTCAT_3.inv B b a f) hBmem (th8 hop ha hb hf) hisoB.1
    _ = ALTCAT_1.comp B a b b (ALTCAT_1.idm B b) (ALTCAT_3.inv A a b f) := by
        rw [hisoB.2.2]
    _ = ALTCAT_3.inv A a b f :=
        ALTCAT_1.idm_left hBcat.2.2 (th6 hop ha) (th6 hop hb) (mem_ne hBmem) hBmem

/-- `YELLOW18:23` (`Th23`) — isomorphisms coincide in opposite categories. -/
theorem th23 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (hop : areOpposite A B) {a b f : TarskiSet.{u}}
    (ha : a ∈ A.carrier) (hb : b ∈ A.carrier)
    (hab : ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}))
    (hba : ALTCAT_1.homSet A.toAltGraph b a ≠ (∅ : TarskiSet.{u}))
    (hf : f ∈ ALTCAT_1.homSet A.toAltGraph a b) :
    ALTCAT_3.isIso A a b f ↔ ALTCAT_3.isIso B b a f := by
  rw [ALTCAT_3.th6 hAcat ha hb hf, ALTCAT_3.th6 hBcat (th6 hop hb) (th6 hop ha) (th8 hop ha hb hf)]
  constructor
  · intro ⟨hret, hcor⟩
    exact ⟨(th21 hAne hBne hAcat hBcat hop ha hb hab hba hf).mp hcor,
           (th20 hAne hBne hAcat hBcat hop ha hb hab hba hf).mp hret⟩
  · intro ⟨hret, hcor⟩
    exact ⟨(th20 hAne hBne hAcat hBcat hop ha hb hab hba hf).mpr hcor,
           (th21 hAne hBne hAcat hBcat hop ha hb hab hba hf).mpr hret⟩

/-- `YELLOW18:24` (`Th24`) — conjugating naturally equivalent functors by dualizing functors reverses and preserves natural equivalence. -/
theorem th24 {A B C D : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u})) (hDne : D.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (hCcat : ALTCAT_3.isCategory C) (hDcat : ALTCAT_3.isCategory D)
    (hAB : areOpposite A B) (hCD : areOpposite C D)
    {F G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hFcov : FUNCTOR0.isCovariantFunctor F)
    (hG : FUNCTOR0.isFunctor G) (hGcov : FUNCTOR0.isCovariantFunctor G)
    (heq : FUNCTOR3.areNaturallyEquivalent F G) :
    FUNCTOR3.areNaturallyEquivalent
      (FUNCTOR0.compFunctor hAne hBne hDne
        (FUNCTOR0.compFunctor hBne hCne hDne (dualizingFunc hCne hDne hCcat hDcat hCD) G hG.1)
        (dualizingFunc hAne hBne hAcat hBcat hAB)
        (dualizingFunc_spec hAne hBne hAcat hBcat hAB).1.1)
      (FUNCTOR0.compFunctor hAne hBne hDne
        (FUNCTOR0.compFunctor hBne hCne hDne (dualizingFunc hCne hDne hCcat hDcat hCD) F hF.1)
        (dualizingFunc hAne hBne hAcat hBcat hAB)
        (dualizingFunc_spec hAne hBne hAcat hBcat hAB).1.1) := by
  have hdAB := dualizingFunc_spec hAne hBne hAcat hBcat hAB
  have hdCD := dualizingFunc_spec hCne hDne hCcat hDcat hCD
  have hDF := compFunctor_cov_contra hBne hCne hDne hBcat hCcat hDcat hF hFcov hdCD.1 hdCD.2.1
  have hDG := compFunctor_cov_contra hBne hCne hDne hBcat hCcat hDcat hG hGcov hdCD.1 hdCD.2.1
  have hF' := compFunctor_contra_contra hAne hBne hDne hAcat hBcat hDcat hdAB.1 hdAB.2.1 hDF.1 hDF.2
  have hG' := compFunctor_contra_contra hAne hBne hDne hAcat hBcat hDcat hdAB.1 hdAB.2.1 hDG.1 hDG.2
  rcases heq with ⟨_, htrGF, t, ht_nat, ht_iso⟩
  let F' := FUNCTOR0.compFunctor hAne hBne hDne
    (FUNCTOR0.compFunctor hBne hCne hDne (dualizingFunc hCne hDne hCcat hDcat hCD) F hF.1)
    (dualizingFunc hAne hBne hAcat hBcat hAB) hdAB.1.1
  let G' := FUNCTOR0.compFunctor hAne hBne hDne
    (FUNCTOR0.compFunctor hBne hCne hDne (dualizingFunc hCne hDne hCcat hDcat hCD) G hG.1)
    (dualizingFunc hAne hBne hAcat hBcat hAB) hdAB.1.1
  have hobjF' : ∀ a, a ∈ A.carrier → FUNCTOR0.objMap F'.toBimapStr a = FUNCTOR0.objMap F.toBimapStr a := by
    intro a ha
    have haB := th6 hAB ha
    have hFa := FUNCTOR0.objMap_mem hCne F.toBimapStr haB
    rw [FUNCTOR0.th33 hAne hBne hDne _ _ hdAB.1.1 (contra_isReflexive hAne hBne _ hdAB.2.1.1) ha,
        hdAB.2.2.1 a ha,
        FUNCTOR0.th33 hBne hCne hDne _ F hF.1 (cov_isReflexive hBne hCne _ hFcov.1) haB,
        hdCD.2.2.1 _ hFa]
  have hobjG' : ∀ a, a ∈ A.carrier → FUNCTOR0.objMap G'.toBimapStr a = FUNCTOR0.objMap G.toBimapStr a := by
    intro a ha
    have haB := th6 hAB ha
    have hGa := FUNCTOR0.objMap_mem hCne G.toBimapStr haB
    rw [FUNCTOR0.th33 hAne hBne hDne _ _ hdAB.1.1 (contra_isReflexive hAne hBne _ hdAB.2.1.1) ha,
        hdAB.2.2.1 a ha,
        FUNCTOR0.th33 hBne hCne hDne _ G hG.1 (cov_isReflexive hBne hCne _ hGcov.1) haB,
        hdCD.2.2.1 _ hGa]
  have hmorphF' : ∀ a b f, a ∈ A.carrier → b ∈ A.carrier → f ∈ ALTCAT_1.homSet A.toAltGraph a b →
      FUNCTOR0.morphMap F' a b f = FUNCTOR0.morphMap F b a f := by
    intro a b f ha hb hf
    have haB := th6 hAB ha; have hbB := th6 hAB hb; have hfB := th8 hAB ha hb hf
    have hFf := morphMap_mem_cov hBne hCne hF.1 hFcov.1 hbB haB hfB
    rw [FUNCTOR3.th7 hAne hBne hDne hdAB.1.1 hdAB.2.1.1 hDF.1.1 ha hb hf,
        hdAB.2.2.1 a ha, hdAB.2.2.1 b hb, hdAB.2.2.2 a b ha hb (mem_ne hf) f hf,
        FUNCTOR3.th8 hBne hCne hDne hF.1 hFcov.1 hdCD.1.1 hbB haB hfB,
        hdCD.2.2.2 _ _ (FUNCTOR0.objMap_mem hCne F.toBimapStr hbB) (FUNCTOR0.objMap_mem hCne F.toBimapStr haB) (mem_ne hFf) _ hFf]
  have hmorphG' : ∀ a b f, a ∈ A.carrier → b ∈ A.carrier → f ∈ ALTCAT_1.homSet A.toAltGraph a b →
      FUNCTOR0.morphMap G' a b f = FUNCTOR0.morphMap G b a f := by
    intro a b f ha hb hf
    have haB := th6 hAB ha; have hbB := th6 hAB hb; have hfB := th8 hAB ha hb hf
    have hGf := morphMap_mem_cov hBne hCne hG.1 hGcov.1 hbB haB hfB
    rw [FUNCTOR3.th7 hAne hBne hDne hdAB.1.1 hdAB.2.1.1 hDG.1.1 ha hb hf,
        hdAB.2.2.1 a ha, hdAB.2.2.1 b hb, hdAB.2.2.2 a b ha hb (mem_ne hf) f hf,
        FUNCTOR3.th8 hBne hCne hDne hG.1 hGcov.1 hdCD.1.1 hbB haB hfB,
        hdCD.2.2.2 _ _ (FUNCTOR0.objMap_mem hCne G.toBimapStr hbB) (FUNCTOR0.objMap_mem hCne G.toBimapStr haB) (mem_ne hGf) _ hGf]
  obtain ⟨_, _, hne, _⟩ := sch_NatEquivalenceLambda hAne hDne hAcat hDcat hG'.1 hG'.2 hF'.1 hF'.2
    (fun a => FUNCTOR2.app t a)
    (fun a ha => by
      have haB := th6 hAB ha
      have hFa := FUNCTOR0.objMap_mem hCne F.toBimapStr haB
      have hGa := FUNCTOR0.objMap_mem hCne G.toBimapStr haB
      have hta : FUNCTOR2.app t a ∈ ALTCAT_1.homSet C.toAltGraph (FUNCTOR0.objMap F.toBimapStr a) (FUNCTOR0.objMap G.toBimapStr a) :=
        ht_nat.1.2 a haB
      rw [hobjG' a ha, hobjF' a ha]
      refine ⟨th8 hCD hFa hGa hta, th7 hCD hGa hFa ▸ htrGF a haB,
        (th23 hCne hDne hCcat hDcat hCD hFa hGa (mem_ne hta) (htrGF a haB) hta).mp (ht_iso a haB)⟩)
    (fun a b ha hb _ f hf => by
      have haB := th6 hAB ha; have hbB := th6 hAB hb; have hfB := th8 hAB ha hb hf
      have hFa := FUNCTOR0.objMap_mem hCne F.toBimapStr haB
      have hFb := FUNCTOR0.objMap_mem hCne F.toBimapStr hbB
      have hGa := FUNCTOR0.objMap_mem hCne G.toBimapStr haB
      have hGb := FUNCTOR0.objMap_mem hCne G.toBimapStr hbB
      have hta := ht_nat.1.2 a haB
      have htb := ht_nat.1.2 b hbB
      have hFf := morphMap_mem_cov hBne hCne hF.1 hFcov.1 hbB haB hfB
      have hGf := morphMap_mem_cov hBne hCne hG.1 hGcov.1 hbB haB hfB
      rw [hobjG' a ha, hobjG' b hb, hobjF' a ha, hobjF' b hb,
          hmorphG' a b f ha hb hf, hmorphF' a b f ha hb hf]
      have h9 := (th9 hCne hCcat.1 hDne hDcat.1).mp hCD
      simp only [FUNCTOR2.def4]
      rw [(h9.2 (FUNCTOR0.objMap F.toBimapStr b) (FUNCTOR0.objMap G.toBimapStr b) (FUNCTOR0.objMap G.toBimapStr a) hFb hGb hGa).2 (mem_ne htb) (mem_ne hGf) _ _ htb hGf,
          (h9.2 (FUNCTOR0.objMap F.toBimapStr b) (FUNCTOR0.objMap F.toBimapStr a) (FUNCTOR0.objMap G.toBimapStr a) hFb hFa hGa).2 (mem_ne hFf) (mem_ne hta) _ _ hFf hta]
      exact (ht_nat.2 b a hbB haB f hfB).symm)
  exact hne

/-- `YELLOW18:25` (`Th25`) — opposite categories of equivalent categories are equivalent. -/
theorem th25 {A B C D : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u})) (hDne : D.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (hCcat : ALTCAT_3.isCategory C) (hDcat : ALTCAT_3.isCategory D)
    (hAB : areOpposite A B) (hCD : areOpposite C D)
    (hAC : areEquivalent A C hAne hCne) : areEquivalent B D hBne hDne := by
  rcases hAC with ⟨F, G, hF, hFcov, hG, hGcov, hGF, hFG⟩
  have hdBA := dualizingFunc_spec hBne hAne hBcat hAcat (areOpposite_symm hAB)
  have hdAB := dualizingFunc_spec hAne hBne hAcat hBcat hAB
  have hdCD := dualizingFunc_spec hCne hDne hCcat hDcat hCD
  have hdDC := dualizingFunc_spec hDne hCne hDcat hCcat (areOpposite_symm hCD)
  have hDF := compFunctor_cov_contra hAne hCne hDne hAcat hCcat hDcat hF hFcov hdCD.1 hdCD.2.1
  have hF' := compFunctor_contra_contra hBne hAne hDne hBcat hAcat hDcat hdBA.1 hdBA.2.1 hDF.1 hDF.2
  have hBG := compFunctor_cov_contra hCne hAne hBne hCcat hAcat hBcat hG hGcov hdAB.1 hdAB.2.1
  have hG' := compFunctor_contra_contra hDne hCne hBne hDcat hCcat hBcat hdDC.1 hdDC.2.1 hBG.1 hBG.2
  let F' := FUNCTOR0.compFunctor hBne hAne hDne
    (FUNCTOR0.compFunctor hAne hCne hDne (dualizingFunc hCne hDne hCcat hDcat hCD) F hF.1)
    (dualizingFunc hBne hAne hBcat hAcat (areOpposite_symm hAB)) hdBA.1.1
  let G' := FUNCTOR0.compFunctor hDne hCne hBne
    (FUNCTOR0.compFunctor hCne hAne hBne (dualizingFunc hAne hBne hAcat hBcat hAB) G hG.1)
    (dualizingFunc hDne hCne hDcat hCcat (areOpposite_symm hCD)) hdDC.1.1
  have hidA := FUNCTOR0.idFunctor_idPreserving_compPreserving hAne hAcat.1 hAcat.2.2
  have hidC := FUNCTOR0.idFunctor_idPreserving_compPreserving hCne hCcat.1 hCcat.2.2
  have hGF_all := compFunctor_cov hAne hCne hAne hAcat hCcat hAcat hF hFcov hG hGcov
  have hFG_all := compFunctor_cov hCne hAne hCne hCcat hAcat hCcat hG hGcov hF hFcov
  -- Show G' * F' = dAB * (G * F) * dBA, and dAB * idA * dBA = idB
  have hGF'_eq : FUNCTOR0.compFunctor hBne hDne hBne G' F' hF'.1.1 =
      FUNCTOR0.compFunctor hBne hAne hBne
        (FUNCTOR0.compFunctor hAne hAne hBne (dualizingFunc hAne hBne hAcat hBcat hAB)
          (FUNCTOR0.compFunctor hAne hCne hAne G F hF.1) hGF_all.1.1)
        (dualizingFunc hBne hAne hBcat hAcat (areOpposite_symm hAB)) hdBA.1.1 := by
    have hL := compFunctor_cov hBne hDne hBne hBcat hDcat hBcat hF'.1 hF'.2 hG'.1 hG'.2
    have hR1 := compFunctor_cov_contra hAne hAne hBne hAcat hAcat hBcat hGF_all.1 hGF_all.2 hdAB.1 hdAB.2.1
    have hR := compFunctor_contra_contra hBne hAne hBne hBcat hAcat hBcat hdBA.1 hdBA.2.1 hR1.1 hR1.2
    apply th1 hBne hBne hBcat hBcat hL.1 hL.2 hR.1 hR.2
    · intro b hb
      have hbA := th6 (areOpposite_symm hAB) hb
      have hFb := FUNCTOR0.objMap_mem hCne F.toBimapStr hbA
      have hGFb := FUNCTOR0.objMap_mem hAne G.toBimapStr hFb
      rw [FUNCTOR0.th33 hBne hDne hBne G' F' hF'.1.1 (cov_isReflexive hBne hDne _ hF'.2.1) hb,
          FUNCTOR0.th33 hBne hAne hDne _ _ hdBA.1.1 (contra_isReflexive hBne hAne _ hdBA.2.1.1) hb,
          hdBA.2.2.1 b hb,
          FUNCTOR0.th33 hAne hCne hDne _ F hF.1 (cov_isReflexive hAne hCne _ hFcov.1) hbA,
          hdCD.2.2.1 _ hFb,
          FUNCTOR0.th33 hDne hCne hBne _ _ hdDC.1.1 (contra_isReflexive hDne hCne _ hdDC.2.1.1) (th6 hCD hFb),
          hdDC.2.2.1 _ (th6 hCD hFb),
          FUNCTOR0.th33 hCne hAne hBne _ G hG.1 (cov_isReflexive hCne hAne _ hGcov.1) hFb,
          hdAB.2.2.1 _ hGFb,
          FUNCTOR0.th33 hBne hAne hBne _ _ hdBA.1.1 (contra_isReflexive hBne hAne _ hdBA.2.1.1) hb,
          hdBA.2.2.1 b hb,
          FUNCTOR0.th33 hAne hAne hBne _ _ hGF_all.1.1 (cov_isReflexive hAne hAne _ hGF_all.2.1) hbA,
          FUNCTOR0.th33 hAne hCne hAne G F hF.1 (cov_isReflexive hAne hCne _ hFcov.1) hbA,
          hdAB.2.2.1 _ hGFb]
    · intro a b ha hb _ f hf
      have haA := th6 (areOpposite_symm hAB) ha; have hbA := th6 (areOpposite_symm hAB) hb
      have hfA := th8 (areOpposite_symm hAB) ha hb hf
      have hFa := FUNCTOR0.objMap_mem hCne F.toBimapStr haA
      have hFb := FUNCTOR0.objMap_mem hCne F.toBimapStr hbA
      have hFf := morphMap_mem_cov hAne hCne hF.1 hFcov.1 hbA haA hfA
      have hGFf := morphMap_mem_cov hCne hAne hG.1 hGcov.1 hFb hFa hFf
      have hGFa := FUNCTOR0.objMap_mem hAne G.toBimapStr hFa
      have hGFb := FUNCTOR0.objMap_mem hAne G.toBimapStr hFb
      have hF'a : FUNCTOR0.objMap F'.toBimapStr a = FUNCTOR0.objMap F.toBimapStr a := by
        rw [FUNCTOR0.th33 hBne hAne hDne _ _ hdBA.1.1 (contra_isReflexive hBne hAne _ hdBA.2.1.1) ha,
            hdBA.2.2.1 a ha,
            FUNCTOR0.th33 hAne hCne hDne _ F hF.1 (cov_isReflexive hAne hCne _ hFcov.1) haA,
            hdCD.2.2.1 _ hFa]
      have hF'b : FUNCTOR0.objMap F'.toBimapStr b = FUNCTOR0.objMap F.toBimapStr b := by
        rw [FUNCTOR0.th33 hBne hAne hDne _ _ hdBA.1.1 (contra_isReflexive hBne hAne _ hdBA.2.1.1) hb,
            hdBA.2.2.1 b hb,
            FUNCTOR0.th33 hAne hCne hDne _ F hF.1 (cov_isReflexive hAne hCne _ hFcov.1) hbA,
            hdCD.2.2.1 _ hFb]
      rw [FUNCTOR3.th6 hBne hDne hBne hF'.1.1 hF'.2.1 hG'.1.1 ha hb hf,
          hF'a, hF'b,
          FUNCTOR3.th7 hBne hAne hDne hdBA.1.1 hdBA.2.1.1 hDF.1.1 ha hb hf,
          hdBA.2.2.1 a ha, hdBA.2.2.1 b hb, hdBA.2.2.2 a b ha hb (mem_ne hf) f hf,
          FUNCTOR3.th8 hAne hCne hDne hF.1 hFcov.1 hdCD.1.1 hbA haA hfA,
          hdCD.2.2.2 _ _ hFb hFa (mem_ne hFf) _ hFf,
          FUNCTOR3.th7 hDne hCne hBne hdDC.1.1 hdDC.2.1.1 hBG.1.1 (th6 hCD hFa) (th6 hCD hFb) (th8 hCD hFb hFa hFf),
          hdDC.2.2.1 _ (th6 hCD hFa), hdDC.2.2.1 _ (th6 hCD hFb),
          hdDC.2.2.2 _ _ (th6 hCD hFa) (th6 hCD hFb) (mem_ne (th8 hCD hFb hFa hFf)) _ (th8 hCD hFb hFa hFf),
          FUNCTOR3.th8 hCne hAne hBne hG.1 hGcov.1 hdAB.1.1 hFb hFa hFf,
          hdAB.2.2.2 _ _ hGFb hGFa (mem_ne hGFf) _ hGFf,
          FUNCTOR3.th7 hBne hAne hBne hdBA.1.1 hdBA.2.1.1 hR1.1.1 ha hb hf,
          hdBA.2.2.1 a ha, hdBA.2.2.1 b hb, hdBA.2.2.2 a b ha hb (mem_ne hf) f hf,
          FUNCTOR3.th8 hAne hAne hBne hGF_all.1.1 hGF_all.2.1 hdAB.1.1 hbA haA hfA,
          FUNCTOR3.th6 hAne hCne hAne hF.1 hFcov.1 hG.1 hbA haA hfA,
          FUNCTOR0.th33 hAne hCne hAne G F hF.1 (cov_isReflexive hAne hCne _ hFcov.1) hbA,
          FUNCTOR0.th33 hAne hCne hAne G F hF.1 (cov_isReflexive hAne hCne _ hFcov.1) haA,
          hdAB.2.2.2 _ _ hGFb hGFa (mem_ne hGFf) _ hGFf]
  have hidB_eq : FUNCTOR0.compFunctor hBne hAne hBne
      (FUNCTOR0.compFunctor hAne hAne hBne (dualizingFunc hAne hBne hAcat hBcat hAB)
        (FUNCTOR0.idFunctor A.toAltGraph) hidA.2.2.1.1)
      (dualizingFunc hBne hAne hBcat hAcat (areOpposite_symm hAB)) hdBA.1.1 =
      FUNCTOR0.idFunctor B.toAltGraph := by
    have hR1 := compFunctor_cov_contra hAne hAne hBne hAcat hAcat hBcat hidA.2.2.1 hidA.2.2.2 hdAB.1 hdAB.2.1
    have hR := compFunctor_contra_contra hBne hAne hBne hBcat hAcat hBcat hdBA.1 hdBA.2.1 hR1.1 hR1.2
    have hidB := FUNCTOR0.idFunctor_idPreserving_compPreserving hBne hBcat.1 hBcat.2.2
    apply th1 hBne hBne hBcat hBcat hR.1 hR.2 hidB.2.2.1 hidB.2.2.2
    · intro b hb
      have hbA := th6 (areOpposite_symm hAB) hb
      rw [FUNCTOR0.th33 hBne hAne hBne _ _ hdBA.1.1 (contra_isReflexive hBne hAne _ hdBA.2.1.1) hb,
          hdBA.2.2.1 b hb,
          FUNCTOR0.th33 hAne hAne hBne _ _ hidA.2.2.1.1 (cov_isReflexive hAne hAne _ hidA.2.2.2.1) hbA,
          FUNCTOR0.th29 hbA, hdAB.2.2.1 b hbA, FUNCTOR0.th29 hb]
    · intro a b ha hb _ f hf
      have haA := th6 (areOpposite_symm hAB) ha; have hbA := th6 (areOpposite_symm hAB) hb
      have hfA := th8 (areOpposite_symm hAB) ha hb hf
      rw [FUNCTOR3.th7 hBne hAne hBne hdBA.1.1 hdBA.2.1.1 hR1.1.1 ha hb hf,
          hdBA.2.2.1 a ha, hdBA.2.2.1 b hb, hdBA.2.2.2 a b ha hb (mem_ne hf) f hf,
          FUNCTOR3.th8 hAne hAne hBne hidA.2.2.1.1 hidA.2.2.2.1 hdAB.1.1 hbA haA hfA,
          FUNCTOR0.th29 hbA, FUNCTOR0.th29 haA, FUNCTOR0.th30 hbA haA hfA,
          hdAB.2.2.2 b a hbA haA (mem_ne hfA) f hfA, FUNCTOR0.th30 ha hb hf]
  have hGF' : FUNCTOR3.areNaturallyEquivalent
      (FUNCTOR0.compFunctor hBne hDne hBne G' F' hF'.1.1) (FUNCTOR0.idFunctor B.toAltGraph) := by
    rw [hGF'_eq, ← hidB_eq]
    have hGF_sym := FUNCTOR3.areNaturallyEquivalent_symm hAne hAne hAcat hGF_all.1.1 hGF_all.2.1 hidA.2.2.1.1 hidA.2.2.2.1 hGF
    exact th24 hBne hAne hAne hBne hBcat hAcat hAcat hBcat (areOpposite_symm hAB) hAB
      hidA.2.2.1 hidA.2.2.2 hGF_all.1 hGF_all.2 hGF_sym
  -- Symmetrically for F' * G' ~ id D
  have hFG'_eq : FUNCTOR0.compFunctor hDne hBne hDne F' G' hG'.1.1 =
      FUNCTOR0.compFunctor hDne hCne hDne
        (FUNCTOR0.compFunctor hCne hCne hDne (dualizingFunc hCne hDne hCcat hDcat hCD)
          (FUNCTOR0.compFunctor hCne hAne hCne F G hG.1) hFG_all.1.1)
        (dualizingFunc hDne hCne hDcat hCcat (areOpposite_symm hCD)) hdDC.1.1 := by
    have hL := compFunctor_cov hDne hBne hDne hDcat hBcat hDcat hG'.1 hG'.2 hF'.1 hF'.2
    have hR1 := compFunctor_cov_contra hCne hCne hDne hCcat hCcat hDcat hFG_all.1 hFG_all.2 hdCD.1 hdCD.2.1
    have hR := compFunctor_contra_contra hDne hCne hDne hDcat hCcat hDcat hdDC.1 hdDC.2.1 hR1.1 hR1.2
    apply th1 hDne hDne hDcat hDcat hL.1 hL.2 hR.1 hR.2
    · intro d hd
      have hdC := th6 (areOpposite_symm hCD) hd
      have hGd := FUNCTOR0.objMap_mem hAne G.toBimapStr hdC
      have hFGd := FUNCTOR0.objMap_mem hCne F.toBimapStr hGd
      rw [FUNCTOR0.th33 hDne hBne hDne F' G' hG'.1.1 (cov_isReflexive hDne hBne _ hG'.2.1) hd,
          FUNCTOR0.th33 hDne hCne hBne _ _ hdDC.1.1 (contra_isReflexive hDne hCne _ hdDC.2.1.1) hd,
          hdDC.2.2.1 d hd,
          FUNCTOR0.th33 hCne hAne hBne _ G hG.1 (cov_isReflexive hCne hAne _ hGcov.1) hdC,
          hdAB.2.2.1 _ hGd,
          FUNCTOR0.th33 hBne hAne hDne _ _ hdBA.1.1 (contra_isReflexive hBne hAne _ hdBA.2.1.1) (th6 hAB hGd),
          hdBA.2.2.1 _ (th6 hAB hGd),
          FUNCTOR0.th33 hAne hCne hDne _ F hF.1 (cov_isReflexive hAne hCne _ hFcov.1) hGd,
          hdCD.2.2.1 _ hFGd,
          FUNCTOR0.th33 hDne hCne hDne _ _ hdDC.1.1 (contra_isReflexive hDne hCne _ hdDC.2.1.1) hd,
          hdDC.2.2.1 d hd,
          FUNCTOR0.th33 hCne hCne hDne _ _ hFG_all.1.1 (cov_isReflexive hCne hCne _ hFG_all.2.1) hdC,
          FUNCTOR0.th33 hCne hAne hCne F G hG.1 (cov_isReflexive hCne hAne _ hGcov.1) hdC,
          hdCD.2.2.1 _ hFGd]
    · intro a b ha hb _ f hf
      have haC := th6 (areOpposite_symm hCD) ha; have hbC := th6 (areOpposite_symm hCD) hb
      have hfC := th8 (areOpposite_symm hCD) ha hb hf
      have hGa := FUNCTOR0.objMap_mem hAne G.toBimapStr haC
      have hGb := FUNCTOR0.objMap_mem hAne G.toBimapStr hbC
      have hGf := morphMap_mem_cov hCne hAne hG.1 hGcov.1 hbC haC hfC
      have hFGf := morphMap_mem_cov hAne hCne hF.1 hFcov.1 hGb hGa hGf
      have hFGa := FUNCTOR0.objMap_mem hCne F.toBimapStr hGa
      have hFGb := FUNCTOR0.objMap_mem hCne F.toBimapStr hGb
      have hG'a : FUNCTOR0.objMap G'.toBimapStr a = FUNCTOR0.objMap G.toBimapStr a := by
        rw [FUNCTOR0.th33 hDne hCne hBne _ _ hdDC.1.1 (contra_isReflexive hDne hCne _ hdDC.2.1.1) ha,
            hdDC.2.2.1 a ha,
            FUNCTOR0.th33 hCne hAne hBne _ G hG.1 (cov_isReflexive hCne hAne _ hGcov.1) haC,
            hdAB.2.2.1 _ hGa]
      have hG'b : FUNCTOR0.objMap G'.toBimapStr b = FUNCTOR0.objMap G.toBimapStr b := by
        rw [FUNCTOR0.th33 hDne hCne hBne _ _ hdDC.1.1 (contra_isReflexive hDne hCne _ hdDC.2.1.1) hb,
            hdDC.2.2.1 b hb,
            FUNCTOR0.th33 hCne hAne hBne _ G hG.1 (cov_isReflexive hCne hAne _ hGcov.1) hbC,
            hdAB.2.2.1 _ hGb]
      rw [FUNCTOR3.th6 hDne hBne hDne hG'.1.1 hG'.2.1 hF'.1.1 ha hb hf,
          hG'a, hG'b,
          FUNCTOR3.th7 hDne hCne hBne hdDC.1.1 hdDC.2.1.1 hBG.1.1 ha hb hf,
          hdDC.2.2.1 a ha, hdDC.2.2.1 b hb, hdDC.2.2.2 a b ha hb (mem_ne hf) f hf,
          FUNCTOR3.th8 hCne hAne hBne hG.1 hGcov.1 hdAB.1.1 hbC haC hfC,
          hdAB.2.2.2 _ _ hGb hGa (mem_ne hGf) _ hGf,
          FUNCTOR3.th7 hBne hAne hDne hdBA.1.1 hdBA.2.1.1 hDF.1.1 (th6 hAB hGa) (th6 hAB hGb) (th8 hAB hGb hGa hGf),
          hdBA.2.2.1 _ (th6 hAB hGa), hdBA.2.2.1 _ (th6 hAB hGb),
          hdBA.2.2.2 _ _ (th6 hAB hGa) (th6 hAB hGb) (mem_ne (th8 hAB hGb hGa hGf)) _ (th8 hAB hGb hGa hGf),
          FUNCTOR3.th8 hAne hCne hDne hF.1 hFcov.1 hdCD.1.1 hGb hGa hGf,
          hdCD.2.2.2 _ _ hFGb hFGa (mem_ne hFGf) _ hFGf,
          FUNCTOR3.th7 hDne hCne hDne hdDC.1.1 hdDC.2.1.1 hR1.1.1 ha hb hf,
          hdDC.2.2.1 a ha, hdDC.2.2.1 b hb, hdDC.2.2.2 a b ha hb (mem_ne hf) f hf,
          FUNCTOR3.th8 hCne hCne hDne hFG_all.1.1 hFG_all.2.1 hdCD.1.1 hbC haC hfC,
          FUNCTOR3.th6 hCne hAne hCne hG.1 hGcov.1 hF.1 hbC haC hfC,
          FUNCTOR0.th33 hCne hAne hCne F G hG.1 (cov_isReflexive hCne hAne _ hGcov.1) hbC,
          FUNCTOR0.th33 hCne hAne hCne F G hG.1 (cov_isReflexive hCne hAne _ hGcov.1) haC,
          hdCD.2.2.2 _ _ hFGb hFGa (mem_ne hFGf) _ hFGf]
  have hidD_eq : FUNCTOR0.compFunctor hDne hCne hDne
      (FUNCTOR0.compFunctor hCne hCne hDne (dualizingFunc hCne hDne hCcat hDcat hCD)
        (FUNCTOR0.idFunctor C.toAltGraph) hidC.2.2.1.1)
      (dualizingFunc hDne hCne hDcat hCcat (areOpposite_symm hCD)) hdDC.1.1 =
      FUNCTOR0.idFunctor D.toAltGraph := by
    have hR1 := compFunctor_cov_contra hCne hCne hDne hCcat hCcat hDcat hidC.2.2.1 hidC.2.2.2 hdCD.1 hdCD.2.1
    have hR := compFunctor_contra_contra hDne hCne hDne hDcat hCcat hDcat hdDC.1 hdDC.2.1 hR1.1 hR1.2
    have hidD := FUNCTOR0.idFunctor_idPreserving_compPreserving hDne hDcat.1 hDcat.2.2
    apply th1 hDne hDne hDcat hDcat hR.1 hR.2 hidD.2.2.1 hidD.2.2.2
    · intro d hd
      have hdC := th6 (areOpposite_symm hCD) hd
      rw [FUNCTOR0.th33 hDne hCne hDne _ _ hdDC.1.1 (contra_isReflexive hDne hCne _ hdDC.2.1.1) hd,
          hdDC.2.2.1 d hd,
          FUNCTOR0.th33 hCne hCne hDne _ _ hidC.2.2.1.1 (cov_isReflexive hCne hCne _ hidC.2.2.2.1) hdC,
          FUNCTOR0.th29 hdC, hdCD.2.2.1 d hdC, FUNCTOR0.th29 hd]
    · intro a b ha hb _ f hf
      have haC := th6 (areOpposite_symm hCD) ha; have hbC := th6 (areOpposite_symm hCD) hb
      have hfC := th8 (areOpposite_symm hCD) ha hb hf
      rw [FUNCTOR3.th7 hDne hCne hDne hdDC.1.1 hdDC.2.1.1 hR1.1.1 ha hb hf,
          hdDC.2.2.1 a ha, hdDC.2.2.1 b hb, hdDC.2.2.2 a b ha hb (mem_ne hf) f hf,
          FUNCTOR3.th8 hCne hCne hDne hidC.2.2.1.1 hidC.2.2.2.1 hdCD.1.1 hbC haC hfC,
          FUNCTOR0.th29 hbC, FUNCTOR0.th29 haC, FUNCTOR0.th30 hbC haC hfC,
          hdCD.2.2.2 b a hbC haC (mem_ne hfC) f hfC, FUNCTOR0.th30 ha hb hf]
  have hFG' : FUNCTOR3.areNaturallyEquivalent
      (FUNCTOR0.compFunctor hDne hBne hDne F' G' hG'.1.1) (FUNCTOR0.idFunctor D.toAltGraph) := by
    rw [hFG'_eq, ← hidD_eq]
    have hFG_sym := FUNCTOR3.areNaturallyEquivalent_symm hCne hCne hCcat hFG_all.1.1 hFG_all.2.1 hidC.2.2.1.1 hidC.2.2.2.1 hFG
    exact th24 hDne hCne hCne hDne hDcat hCcat hCcat hDcat (areOpposite_symm hCD) hCD
      hidC.2.2.1 hidC.2.2.2 hFG_all.1 hFG_all.2 hFG_sym
  exact ⟨F', G', hF'.1, hF'.2, hG'.1, hG'.2, hGF', hFG'⟩

/-- `YELLOW18:def 6` — `A, B are_dual`. -/
def areDual (A B : ALTCAT_1.AltCatStr.{u})
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hBt : ALTCAT_1.isTransitive B.toAltGraph) : Prop :=
  areEquivalent A (opp B hBne hBt) hAne (opp_spec hBne hBt).1

/-- Symmetry of `areDual`. -/
theorem areDual_symm {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (h : areDual A B hAne hBne hBcat.1) : areDual B A hBne hAne hAcat.1 := by
  have hopA := (opp_spec hAne hAcat.1).2.2
  have hopB := (opp_spec hBne hBcat.1).2.2
  have h1 := th25 hAne (opp_spec hAne hAcat.1).1 (opp_spec hBne hBcat.1).1 hBne
    hAcat (opp_isCategory hAne hAcat) (opp_isCategory hBne hBcat) hBcat
    hopA (areOpposite_symm hopB) h
  exact areEquivalent_symm (opp_spec hAne hAcat.1).1 hBne h1

/-- `YELLOW18:26` (`Th26`) — anti-isomorphic categories are dual. -/
theorem th26 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (h : FUNCTOR0.areAntiIsomorphic A B) : areDual A B hAne hBne hBcat.1 := by
  have hBA := FUNCTOR0.areAntiIsomorphic_symm hAne hBne hAcat.1 hBcat.1 hAcat.2.2 hBcat.2.2 h
  have hIso := (th17 (opp_spec hBne hBcat.1).1 hBne hAne (opp_isCategory hBne hBcat) hBcat hAcat
    (areOpposite_symm (opp_spec hBne hBcat.1).2.2)).mpr hBA
  have hIso' := FUNCTOR0.areIsomorphic_symm (opp_spec hBne hBcat.1).1 hAne
    (opp_spec hBne hBcat.1).2.1 hAcat.1 (reg_opp_withUnits hBne hBcat.1 hBcat.2.2) hAcat.2.2 hIso
  exact th5 hAne (opp_spec hBne hBcat.1).1 hAcat (opp_isCategory hBne hBcat) hIso'

/-- `YELLOW18:27` (`Th27`). -/
theorem th27 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B) (hCcat : ALTCAT_3.isCategory C)
    (hAB : areOpposite A B) :
    areEquivalent A C hAne hCne ↔ areDual B C hBne hCne hCcat.1 :=
  ⟨fun hAC => th25 hAne hBne hCne (opp_spec hCne hCcat.1).1 hAcat hBcat hCcat (opp_isCategory hCne hCcat)
     hAB (opp_spec hCne hCcat.1).2.2 hAC,
   fun hBC => th25 hBne hAne (opp_spec hCne hCcat.1).1 hCne hBcat hAcat (opp_isCategory hCne hCcat) hCcat
     (areOpposite_symm hAB) (areOpposite_symm (opp_spec hCne hCcat.1).2.2) hBC⟩

/-- `YELLOW18:28` (`Th28`). -/
theorem th28 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B) (hCcat : ALTCAT_3.isCategory C)
    (hAB : areDual A B hAne hBne hBcat.1) (hBC : areEquivalent B C hBne hCne) :
    areDual A C hAne hCne hCcat.1 := by
  have h1 := th25 hBne (opp_spec hBne hBcat.1).1 hCne (opp_spec hCne hCcat.1).1
    hBcat (opp_isCategory hBne hBcat) hCcat (opp_isCategory hCne hCcat)
    (opp_spec hBne hBcat.1).2.2 (opp_spec hCne hCcat.1).2.2 hBC
  exact th4 hAne (opp_spec hBne hBcat.1).1 (opp_spec hCne hCcat.1).1
    hAcat (opp_isCategory hBne hBcat) (opp_isCategory hCne hCcat) hAB h1

/-- `YELLOW18:29` (`Th29`). -/
theorem th29 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B) (hCcat : ALTCAT_3.isCategory C)
    (hAB : areDual A B hAne hBne hBcat.1) (hBC : areDual B C hBne hCne hCcat.1) :
    areEquivalent A C hAne hCne := by
  have h1 := th25 hBne (opp_spec hBne hBcat.1).1 (opp_spec hCne hCcat.1).1 hCne
    hBcat (opp_isCategory hBne hBcat) (opp_isCategory hCne hCcat) hCcat
    (opp_spec hBne hBcat.1).2.2 (areOpposite_symm (opp_spec hCne hCcat.1).2.2) hBC
  exact th4 hAne (opp_spec hBne hBcat.1).1 hCne hAcat (opp_isCategory hBne hBcat) hCcat hAB h1


/-! ## Section 4: Concrete categories -/

private theorem dom_id_eq (X : TarskiSet.{u}) : RELAT_1.dom (RELAT_1.id X) = X := by
  apply XBOOLE_0.def10.mpr
  refine ⟨fun x hx => ?_, fun x hx => (RELAT_1.dom_iff _ x).mpr ⟨x, (RELAT_1.def10 X x x).mpr ⟨hx, rfl⟩⟩⟩
  rcases (RELAT_1.dom_iff _ x).mp hx with ⟨y, hxy⟩
  exact ((RELAT_1.def10 X x y).mp hxy).1

private theorem comp_id_right {f Y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hrng : RELAT_1.rng f ⊆ Y) : RELAT_1.comp f (RELAT_1.id Y) = f := by
  apply XBOOLE_0.def10.mpr
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rcases (FUNCT_1.comp_isFunction hf (FUNCT_1.id_isFunction Y)).1 p hp with ⟨x, z, rfl⟩
    rcases (RELAT_1.def8 f (RELAT_1.id Y) x z).mp hp with ⟨y, hxy, hyz⟩
    rcases (RELAT_1.def10 Y y z).mp hyz with ⟨_, rfl⟩
    exact hxy
  · rcases hf.1 p hp with ⟨x, y, rfl⟩
    have hyY : y ∈ Y := hrng y ((RELAT_1.rng_iff f y).mpr ⟨x, hp⟩)
    exact (RELAT_1.def8 f (RELAT_1.id Y) x y).mpr ⟨y, hp, (RELAT_1.def10 Y y y).mpr ⟨hyY, rfl⟩⟩

private theorem id_comp_left {f X : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hdom : RELAT_1.dom f ⊆ X) : RELAT_1.comp (RELAT_1.id X) f = f := by
  apply XBOOLE_0.def10.mpr
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rcases (FUNCT_1.comp_isFunction (FUNCT_1.id_isFunction X) hf).1 p hp with ⟨x, z, rfl⟩
    rcases (RELAT_1.def8 (RELAT_1.id X) f x z).mp hp with ⟨y, hxy, hyz⟩
    rcases (RELAT_1.def10 X x y).mp hxy with ⟨_, rfl⟩
    exact hyz
  · rcases hf.1 p hp with ⟨x, y, rfl⟩
    have hxX : x ∈ X := hdom x ((RELAT_1.dom_iff f x).mpr ⟨y, hp⟩)
    exact (RELAT_1.def8 (RELAT_1.id X) f x y).mpr ⟨x, (RELAT_1.def10 X x x).mpr ⟨hxX, rfl⟩, hp⟩

private theorem comp_assoc_fn {f g h : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h) :
    RELAT_1.comp (RELAT_1.comp f g) h = RELAT_1.comp f (RELAT_1.comp g h) := by
  apply XBOOLE_0.def10.mpr
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rcases (FUNCT_1.comp_isFunction (FUNCT_1.comp_isFunction hf hg) hh).1 p hp with ⟨x, w, rfl⟩
    rcases (RELAT_1.def8 (RELAT_1.comp f g) h x w).mp hp with ⟨z, hxz, hzw⟩
    rcases (RELAT_1.def8 f g x z).mp hxz with ⟨y, hxy, hyz⟩
    exact (RELAT_1.def8 f (RELAT_1.comp g h) x w).mpr ⟨y, hxy, (RELAT_1.def8 g h y w).mpr ⟨z, hyz, hzw⟩⟩
  · rcases (FUNCT_1.comp_isFunction hf (FUNCT_1.comp_isFunction hg hh)).1 p hp with ⟨x, w, rfl⟩
    rcases (RELAT_1.def8 f (RELAT_1.comp g h) x w).mp hp with ⟨y, hxy, hyw⟩
    rcases (RELAT_1.def8 g h y w).mp hyw with ⟨z, hyz, hzw⟩
    exact (RELAT_1.def8 (RELAT_1.comp f g) h x w).mpr ⟨z, (RELAT_1.def8 f g x z).mpr ⟨y, hxy, hyz⟩, hzw⟩

/-- `YELLOW18:30` (`Th30`) — characterization of `Funcs(X, Y)`. -/
theorem th30 (X Y x : TarskiSet.{u}) :
    x ∈ FUNCT_2.Funcs X Y ↔ FUNCT_1.isFunction x ∧ RELAT_1.dom x = X ∧ RELAT_1.rng x ⊆ Y := by
  constructor
  · intro hx
    rcases (FUNCT_2.def2 X Y x).mp hx with ⟨f, hf, rfl, hdom, hrng⟩
    exact ⟨hf, hdom, hrng⟩
  · rintro ⟨hf, hdom, hrng⟩
    exact (FUNCT_2.def2 X Y x).mpr ⟨x, hf, rfl, hdom, hrng⟩

/-- `YELLOW18:def 7` — `C is para-functional`. -/
def isParaFunctional (C : ALTCAT_1.AltCatStr.{u}) : Prop :=
  ∃ F, PBOOLE.isManySortedSet C.carrier F ∧
    ∀ a1 a2, a1 ∈ C.carrier → a2 ∈ C.carrier →
      ALTCAT_1.homSet C.toAltGraph a1 a2 ⊆ FUNCT_2.Funcs (FUNCT_1.apply F a1) (FUNCT_1.apply F a2)

/-- Cluster registration: `quasi-functional -> para-functional`. -/
theorem reg_quasiFunctional_paraFunctional {C : ALTCAT_1.AltCatStr.{u}}
    (hQF : ALTCAT_1.isQuasiFunctional C) : isParaFunctional C := by
  refine ⟨RELAT_1.id C.carrier, ⟨FUNCT_1.id_isFunction C.carrier, dom_id_eq C.carrier⟩, fun a1 a2 h1 h2 => ?_⟩
  rw [FUNCT_1.th18 h1, FUNCT_1.th18 h2]
  exact hQF a1 a2 h1 h2

/-- `YELLOW18:def 8` & `def 9` — `C-carrier_of a` (`the_carrier_of a`). -/
noncomputable def carrierOf (C : ALTCAT_1.AltCatStr.{u}) (a : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable
  if a ∈ C.carrier then RELAT_1.dom (ALTCAT_1.idm C a) else (∅ : TarskiSet.{u})

/-- `YELLOW18:def 9` — for an object `a` of `C`, `the_carrier_of a = proj1 (idm a)`. -/
theorem carrierOf_obj {C : ALTCAT_1.AltCatStr.{u}} {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    carrierOf C a = RELAT_1.dom (ALTCAT_1.idm C a) := by
  unfold carrierOf; exact ite_eq_left ha

/-- `YELLOW18:def 8` — otherwise branch. -/
theorem carrierOf_otherwise {C : ALTCAT_1.AltCatStr.{u}} {a : TarskiSet.{u}} (ha : a ∉ C.carrier) :
    carrierOf C a = (∅ : TarskiSet.{u}) := by
  unfold carrierOf; exact ite_eq_right ha

/-- `YELLOW18:31` (`Th31`) — in `EnsCat A`, `idm a = id a`. -/
theorem th31 {A a : TarskiSet.{u}} (hA : A ≠ (∅ : TarskiSet.{u})) (ha : a ∈ A) :
    ALTCAT_1.idm (ALTCAT_1.EnsCat A) a = RELAT_1.id a := by
  have hU : ALTCAT_1.isWithUnits (ALTCAT_1.EnsCat A) := (ALTCAT_1.lm1 hA).2.2
  have hidA : ALTCAT_1.idm (ALTCAT_1.EnsCat A) a ∈ ALTCAT_1.homSet (ALTCAT_1.EnsCat A).toAltGraph a a :=
    ALTCAT_1.th19 hU ha
  have hid_mem : RELAT_1.id a ∈ ALTCAT_1.homSet (ALTCAT_1.EnsCat A).toAltGraph a a := by
    rw [ALTCAT_1.EnsCat_hom ha ha]; exact ALTCAT_1.th1 a
  have h1 : ALTCAT_1.comp (ALTCAT_1.EnsCat A) a a a (RELAT_1.id a) (ALTCAT_1.idm (ALTCAT_1.EnsCat A) a) =
      RELAT_1.id a :=
    (ALTCAT_1.idm_spec hU ha).2 a ha (mem_ne hid_mem) _ hid_mem
  have h2 : ALTCAT_1.comp (ALTCAT_1.EnsCat A) a a a (RELAT_1.id a) (ALTCAT_1.idm (ALTCAT_1.EnsCat A) a) =
      ALTCAT_1.idm (ALTCAT_1.EnsCat A) a := by
    rw [ALTCAT_1.EnsCat_comp ha ha ha hid_mem hidA (mem_ne hid_mem)]
    have hfn := (th30 a a _).mp (ALTCAT_1.EnsCat_hom ha ha ▸ hidA)
    exact comp_id_right hfn.1 hfn.2.2
  exact h2.symm.trans h1

/-- `YELLOW18:32` (`Th32`) — in `EnsCat A`, `the_carrier_of a = a`. -/
theorem th32 {A a : TarskiSet.{u}} (hA : A ≠ (∅ : TarskiSet.{u})) (ha : a ∈ A) :
    carrierOf (ALTCAT_1.EnsCat A) a = a := by
  rw [carrierOf_obj (C := ALTCAT_1.EnsCat A) ha, th31 hA ha, dom_id_eq]

/-- `YELLOW18:def 10` — `C is set-id-inheriting`. -/
def isSetIdInheriting (C : ALTCAT_1.AltCatStr.{u}) : Prop :=
  ∀ a, a ∈ C.carrier → ALTCAT_1.idm C a = RELAT_1.id (carrierOf C a)

/-- Cluster registration: `EnsCat A` is `set-id-inheriting`. -/
theorem reg_EnsCat_setIdInheriting {A : TarskiSet.{u}} (hA : A ≠ (∅ : TarskiSet.{u})) :
    isSetIdInheriting (ALTCAT_1.EnsCat A) := fun a ha => by
  rw [th31 hA ha, th32 hA ha]

/-- `YELLOW18:def 11` — `C is concrete`. -/
def isConcrete (C : ALTCAT_1.AltCatStr.{u}) : Prop :=
  isParaFunctional C ∧ ALTCAT_1.isSemiFunctional C ∧ isSetIdInheriting C

/-- Cluster registration: existence of a concrete quasi-functional strict category. -/
theorem reg_exists_concrete_quasiFunctional_category :
    ∃ C : ALTCAT_1.AltCatStr.{u},
      C.carrier ≠ (∅ : TarskiSet.{u}) ∧ ALTCAT_3.isCategory C ∧
      isConcrete C ∧ ALTCAT_1.isQuasiFunctional C := by
  let A := TARSKI.singleton (∅ : TarskiSet.{u})
  have hA : A ≠ (∅ : TarskiSet.{u}) := mem_ne ((TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl)
  have hQF : ALTCAT_1.isQuasiFunctional (ALTCAT_1.EnsCat A) := fun a1 a2 h1 h2 => by
    rw [ALTCAT_1.EnsCat_hom (A := A) h1 h2]
  have hSF : ALTCAT_1.isSemiFunctional (ALTCAT_1.EnsCat A) :=
    fun a1 a2 a3 h1 h2 h3 _ _ h13 f g _ _ hf hg _ _ heqf heqg => by
      rw [ALTCAT_1.EnsCat_comp (A := A) h1 h2 h3 hg hf h13, heqf, heqg]
  exact ⟨ALTCAT_1.EnsCat A, hA, ALTCAT_1.lm1 hA,
    ⟨reg_quasiFunctional_paraFunctional hQF, hSF, reg_EnsCat_setIdInheriting hA⟩, hQF⟩

/-- `YELLOW18:33` (`Th33`) — `C is para-functional ↔ ∀ a1 a2, <^a1, a2^> ⊆ Funcs(carrierOf C a1, carrierOf C a2)`. -/
theorem th33 {C : ALTCAT_1.AltCatStr.{u}} (hCcat : ALTCAT_3.isCategory C) :
    isParaFunctional C ↔
      ∀ a1 a2, a1 ∈ C.carrier → a2 ∈ C.carrier →
        ALTCAT_1.homSet C.toAltGraph a1 a2 ⊆ FUNCT_2.Funcs (carrierOf C a1) (carrierOf C a2) := by
  constructor
  · rintro ⟨F, _, hF⟩ a1 a2 h1 h2
    have hid1 := hF a1 a1 h1 h1 _ (ALTCAT_1.th19 hCcat.2.2 h1)
    have hid2 := hF a2 a2 h2 h2 _ (ALTCAT_1.th19 hCcat.2.2 h2)
    have hc1 : carrierOf C a1 = FUNCT_1.apply F a1 := by
      rw [carrierOf_obj h1]; exact ((th30 _ _ _).mp hid1).2.1
    have hc2 : carrierOf C a2 = FUNCT_1.apply F a2 := by
      rw [carrierOf_obj h2]; exact ((th30 _ _ _).mp hid2).2.1
    rw [hc1, hc2]; exact hF a1 a2 h1 h2
  · intro h
    let F := PBOOLE.msLambda C.carrier (fun a => carrierOf C a)
    refine ⟨F, PBOOLE.msLambda_isManySortedSet _ _, fun a1 a2 h1 h2 => ?_⟩
    rw [PBOOLE.msLambda_apply _ h1, PBOOLE.msLambda_apply _ h2]
    exact h a1 a2 h1 h2

/-- `YELLOW18:34` (`Th34`) — morphisms in a para-functional category are functions between carriers. -/
theorem th34 {C : ALTCAT_1.AltCatStr.{u}} (hCcat : ALTCAT_3.isCategory C)
    (hPF : isParaFunctional C) {a b f : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (hf : f ∈ ALTCAT_1.homSet C.toAltGraph a b) :
    FUNCT_2.isFunctionOf f (carrierOf C a) (carrierOf C b) := by
  have hmem := ((th33 hCcat).mp hPF a b ha hb) f hf
  exact FUNCT_2.th66 hmem

/-- Cluster registration: morphisms in a para-functional category are functions. -/
theorem reg_paraFunctional_morphism_isFunction {C : ALTCAT_1.AltCatStr.{u}}
    (hCcat : ALTCAT_3.isCategory C) (hPF : isParaFunctional C) {a b f : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (hf : f ∈ ALTCAT_1.homSet C.toAltGraph a b) :
    FUNCT_1.isFunction f :=
  (th34 hCcat hPF ha hb hf).1.1

/-- `YELLOW18:35` (`Th35`) — domain and range of a morphism in a para-functional category. -/
theorem th35 {C : ALTCAT_1.AltCatStr.{u}} (hCcat : ALTCAT_3.isCategory C)
    (hPF : isParaFunctional C) {a b f : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (hf : f ∈ ALTCAT_1.homSet C.toAltGraph a b) :
    RELAT_1.dom f = carrierOf C a ∧ RELAT_1.rng f ⊆ carrierOf C b :=
  let h := (th30 _ _ _).mp (((th33 hCcat).mp hPF a b ha hb) f hf)
  ⟨h.2.1, h.2.2⟩

/-- `YELLOW18:36` (`Th36`) — composition in a para-functional semi-functional category is function composition. -/
theorem th36 {C : ALTCAT_1.AltCatStr.{u}} (hCcat : ALTCAT_3.isCategory C)
    (hPF : isParaFunctional C) (hSF : ALTCAT_1.isSemiFunctional C)
    {a b c f g : TarskiSet.{u}} (ha : a ∈ C.carrier) (hb : b ∈ C.carrier) (hc : c ∈ C.carrier)
    (hf : f ∈ ALTCAT_1.homSet C.toAltGraph a b) (hg : g ∈ ALTCAT_1.homSet C.toAltGraph b c) :
    ALTCAT_1.comp C a b c g f = RELAT_1.comp f g :=
  hSF a b c ha hb hc (mem_ne hf) (mem_ne hg) (hCcat.1 a b c ha hb hc (mem_ne hf) (mem_ne hg))
    f g f g hf hg (reg_paraFunctional_morphism_isFunction hCcat hPF ha hb hf)
    (reg_paraFunctional_morphism_isFunction hCcat hPF hb hc hg) rfl rfl

/-- `YELLOW18:37` (`Th37`). -/
theorem th37 {C : ALTCAT_1.AltCatStr.{u}} (hCcat : ALTCAT_3.isCategory C)
    (hPF : isParaFunctional C) (hSF : ALTCAT_1.isSemiFunctional C)
    {a : TarskiSet.{u}} (ha : a ∈ C.carrier)
    (hid : RELAT_1.id (carrierOf C a) ∈ ALTCAT_1.homSet C.toAltGraph a a) :
    ALTCAT_1.idm C a = RELAT_1.id (carrierOf C a) := by
  have hidm := ALTCAT_1.th19 hCcat.2.2 ha
  have h1 : ALTCAT_1.comp C a a a (RELAT_1.id (carrierOf C a)) (ALTCAT_1.idm C a) =
      RELAT_1.id (carrierOf C a) :=
    (ALTCAT_1.idm_spec hCcat.2.2 ha).2 a ha (mem_ne hid) _ hid
  have h2 : ALTCAT_1.comp C a a a (RELAT_1.id (carrierOf C a)) (ALTCAT_1.idm C a) =
      ALTCAT_1.idm C a := by
    rw [th36 hCcat hPF hSF ha ha ha hidm hid]
    have hfn := reg_paraFunctional_morphism_isFunction hCcat hPF ha ha hidm
    have hrng := (th35 hCcat hPF ha ha hidm).2
    exact comp_id_right hfn hrng
  exact h2.symm.trans h1

/-- `YELLOW18:sch 16` (`ConcreteCategoryLambda`). -/
theorem sch_ConcreteCategoryLambda
    (A : TarskiSet.{u}) (hA : A ≠ (∅ : TarskiSet.{u}))
    (B : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (D : TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∀ a b c f g, a ∈ A → b ∈ A → c ∈ A →
      FUNCT_1.isFunction f → FUNCT_1.isFunction g → f ∈ B a b → g ∈ B b c → RELAT_1.comp f g ∈ B a c)
    (h2 : ∀ a b, a ∈ A → b ∈ A → B a b ⊆ FUNCT_2.Funcs (D a) (D b))
    (h3 : ∀ a, a ∈ A → RELAT_1.id (D a) ∈ B a a) :
    ∃ C : ALTCAT_1.AltCatStr.{u},
      C.carrier ≠ (∅ : TarskiSet.{u}) ∧ ALTCAT_3.isCategory C ∧ isConcrete C ∧
      C.carrier = A ∧
      (∀ a, a ∈ C.carrier → carrierOf C a = D a) ∧
      ∀ a b, a ∈ C.carrier → b ∈ C.carrier → ALTCAT_1.homSet C.toAltGraph a b = B a b := by
  have hfn_of : ∀ a b f, a ∈ A → b ∈ A → f ∈ B a b →
      FUNCT_1.isFunction f ∧ RELAT_1.dom f = D a ∧ RELAT_1.rng f ⊆ D b :=
    fun a b f ha hb hf => (th30 (D a) (D b) f).mp (h2 a b ha hb f hf)
  obtain ⟨C, hCne, hCcat, hCc, hChom, hCcomp⟩ := sch_CategoryLambda A hA B
    (fun _ _ _ f g => RELAT_1.comp f g)
    (fun a b c f g ha hb hc hf hg =>
      h1 a b c f g ha hb hc (hfn_of a b f ha hb hf).1 (hfn_of b c g hb hc hg).1 hf hg)
    (fun a b c d f g h ha hb hc hd hf hg hh =>
      comp_assoc_fn (hfn_of a b f ha hb hf).1 (hfn_of b c g hb hc hg).1 (hfn_of c d h hc hd hh).1)
    (fun a ha => ⟨RELAT_1.id (D a), h3 a ha, fun b g hb hg => by
      have hg' := hfn_of a b g ha hb hg
      exact id_comp_left hg'.1 (hg'.2.1 ▸ fun _ hx => hx)⟩)
    (fun a ha => ⟨RELAT_1.id (D a), h3 a ha, fun b g hb hg => by
      have hg' := hfn_of b a g hb ha hg
      exact comp_id_right hg'.1 hg'.2.2⟩)
  have hPF : isParaFunctional C := by
    refine ⟨PBOOLE.msLambda C.carrier D, PBOOLE.msLambda_isManySortedSet _ _, fun a1 a2 h1c h2c => ?_⟩
    rw [PBOOLE.msLambda_apply _ h1c, PBOOLE.msLambda_apply _ h2c, hChom a1 a2 h1c h2c]
    exact h2 a1 a2 (hCc ▸ h1c) (hCc ▸ h2c)
  have hSF : ALTCAT_1.isSemiFunctional C := by
    intro a1 a2 a3 h1c h2c h3c h12 h23 _ f g f9 g9 hf hg _ _ heqf heqg
    rw [hCcomp a1 a2 a3 h1c h2c h3c h12 h23 f g hf hg, heqf, heqg]
  have hcar : ∀ a, a ∈ C.carrier → carrierOf C a = D a := by
    intro a ha
    rw [carrierOf_obj ha]
    have hid := ALTCAT_1.th19 hCcat.2.2 ha
    rw [hChom a a ha ha] at hid
    exact (hfn_of a a _ (hCc ▸ ha) (hCc ▸ ha) hid).2.1
  have hSId : isSetIdInheriting C := fun a ha => by
    apply th37 hCcat hPF hSF ha
    rw [hcar a ha, hChom a a ha ha]
    exact h3 a (hCc ▸ ha)
  exact ⟨C, hCne, hCcat, ⟨hPF, hSF, hSId⟩, hCc, hcar, hChom⟩

/-- `YELLOW18:sch 17` (`ConcreteCategoryQuasiLambda`). -/
theorem sch_ConcreteCategoryQuasiLambda
    (A : TarskiSet.{u}) (hA : A ≠ (∅ : TarskiSet.{u}))
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (D : TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∀ a b c f g, a ∈ A → b ∈ A → c ∈ A →
      FUNCT_1.isFunction f → FUNCT_1.isFunction g → P a b f → P b c g → P a c (RELAT_1.comp f g))
    (h2 : ∀ a, a ∈ A → P a a (RELAT_1.id (D a))) :
    ∃ C : ALTCAT_1.AltCatStr.{u},
      C.carrier ≠ (∅ : TarskiSet.{u}) ∧ ALTCAT_3.isCategory C ∧ isConcrete C ∧
      C.carrier = A ∧
      (∀ a, a ∈ C.carrier → carrierOf C a = D a) ∧
      ∀ a b f, a ∈ A → b ∈ A → FUNCT_1.isFunction f →
        (f ∈ ALTCAT_1.homSet C.toAltGraph a b ↔ f ∈ FUNCT_2.Funcs (D a) (D b) ∧ P a b f) := by
  let B := fun a b => sepSet (FUNCT_2.Funcs (D a) (D b)) (fun f => P a b f)
  have hB : ∀ a b f, f ∈ B a b ↔ f ∈ FUNCT_2.Funcs (D a) (D b) ∧ P a b f :=
    fun _ _ _ => mem_sepSet
  obtain ⟨C, hCne, hCcat, hCcon, hCc, hCcar, hChom⟩ := sch_ConcreteCategoryLambda A hA B D
    (fun a b c f g ha hb hc hf hg hfab hgbc => by
      have hf' := (hB a b f).mp hfab
      have hg' := (hB b c g).mp hgbc
      have hcomp_mem : RELAT_1.comp f g ∈ FUNCT_2.Funcs (D a) (D c) := by
        have h1' := (th30 (D a) (D b) f).mp hf'.1
        have h2' := (th30 (D b) (D c) g).mp hg'.1
        refine (th30 (D a) (D c) _).mpr ⟨FUNCT_1.comp_isFunction hf hg, ?_, ?_⟩
        · apply XBOOLE_0.def10.mpr
          refine ⟨fun x hx => ?_, fun x hx => ?_⟩
          · rcases (RELAT_1.dom_iff _ x).mp hx with ⟨z, hxz⟩
            rcases (RELAT_1.def8 f g x z).mp hxz with ⟨y, hxy, _⟩
            exact h1'.2.1 ▸ (RELAT_1.dom_iff f x).mpr ⟨y, hxy⟩
          · have hxf : x ∈ RELAT_1.dom f := h1'.2.1.symm ▸ hx
            have hfx : FUNCT_1.apply f x ∈ RELAT_1.dom g :=
              h2'.2.1.symm ▸ h1'.2.2 _ ((FUNCT_1.def3 hf.2).mpr ⟨x, hxf, rfl⟩)
            exact (RELAT_1.dom_iff _ x).mpr ⟨FUNCT_1.apply g (FUNCT_1.apply f x),
              (RELAT_1.def8 f g x _).mpr ⟨FUNCT_1.apply f x,
                (FUNCT_1.th1 hf.2).mpr ⟨hxf, rfl⟩, (FUNCT_1.th1 hg.2).mpr ⟨hfx, rfl⟩⟩⟩
        · intro z hz
          rcases (RELAT_1.rng_iff _ z).mp hz with ⟨x, hxz⟩
          rcases (RELAT_1.def8 f g x z).mp hxz with ⟨y, _, hyz⟩
          exact h2'.2.2 z ((RELAT_1.rng_iff g z).mpr ⟨y, hyz⟩)
      exact (hB a c _).mpr ⟨hcomp_mem, h1 a b c f g ha hb hc hf hg hf'.2 hg'.2⟩)
    (fun a b _ _ _ hf => ((hB a b _).mp hf).1)
    (fun a ha => (hB a a _).mpr ⟨ALTCAT_1.th1 (D a), h2 a ha⟩)
  refine ⟨C, hCne, hCcat, hCcon, hCc, hCcar, fun a b f ha hb _ => ?_⟩
  rw [hChom a b (hCc.symm ▸ ha) (hCc.symm ▸ hb)]
  exact hB a b f

/-- `YELLOW18:sch 18` (`ConcreteCategoryEx`). -/
theorem sch_ConcreteCategoryEx
    (A : TarskiSet.{u}) (hA : A ≠ (∅ : TarskiSet.{u}))
    (B : TarskiSet.{u} → TarskiSet.{u})
    (D : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (h1 : ∀ a b c f g, a ∈ A → b ∈ A → c ∈ A →
      FUNCT_1.isFunction f → FUNCT_1.isFunction g → P a b f → P b c g → P a c (RELAT_1.comp f g))
    (h2 : ∀ a X, a ∈ A → (∀ x, x ∈ X ↔ x ∈ B a ∧ D a x) → P a a (RELAT_1.id X)) :
    ∃ C : ALTCAT_1.AltCatStr.{u},
      C.carrier ≠ (∅ : TarskiSet.{u}) ∧ ALTCAT_3.isCategory C ∧ isConcrete C ∧
      C.carrier = A ∧
      (∀ a, a ∈ C.carrier → ∀ x, x ∈ carrierOf C a ↔ x ∈ B a ∧ D a x) ∧
      ∀ a b f, a ∈ A → b ∈ A → FUNCT_1.isFunction f →
        (f ∈ ALTCAT_1.homSet C.toAltGraph a b ↔
          f ∈ FUNCT_2.Funcs (carrierOf C a) (carrierOf C b) ∧ P a b f) := by
  let DD := fun a => sepSet (B a) (fun x => D a x)
  obtain ⟨C, hCne, hCcat, hCcon, hCc, hCcar, hChom⟩ := sch_ConcreteCategoryQuasiLambda A hA P DD
    h1 (fun a ha => h2 a (DD a) ha (fun _ => mem_sepSet))
  refine ⟨C, hCne, hCcat, hCcon, hCc,
    fun a ha x => by rw [hCcar a ha]; exact mem_sepSet,
    fun a b f ha hb hf => by
      rw [hCcar a (hCc.symm ▸ ha), hCcar b (hCc.symm ▸ hb)]
      exact hChom a b f ha hb hf⟩

/-- `YELLOW18:sch 19` (`ConcreteCategoryUniq1`). -/
theorem sch_ConcreteCategoryUniq1
    (A : TarskiSet.{u}) (hA : A ≠ (∅ : TarskiSet.{u}))
    (B : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    {C1 C2 : ALTCAT_1.AltCatStr.{u}}
    (h1ne : C1.carrier ≠ (∅ : TarskiSet.{u})) (h1cat : ALTCAT_3.isCategory C1)
    (h1PF : isParaFunctional C1) (h1SF : ALTCAT_1.isSemiFunctional C1)
    (h2ne : C2.carrier ≠ (∅ : TarskiSet.{u})) (h2cat : ALTCAT_3.isCategory C2)
    (h2PF : isParaFunctional C2) (h2SF : ALTCAT_1.isSemiFunctional C2)
    (h1c : C1.carrier = A)
    (h1h : ∀ a b, a ∈ C1.carrier → b ∈ C1.carrier → ALTCAT_1.homSet C1.toAltGraph a b = B a b)
    (h2c : C2.carrier = A)
    (h2h : ∀ a b, a ∈ C2.carrier → b ∈ C2.carrier → ALTCAT_1.homSet C2.toAltGraph a b = B a b) :
    C1 = C2 :=
  sch_CategoryLambdaUniq A hA B (fun _ _ _ f g => RELAT_1.comp f g)
    h1ne h1cat.1 h2ne h2cat.1 h1c h1h
    (fun _ _ _ ha hb hc _ _ _ _ hf hg => th36 h1cat h1PF h1SF ha hb hc hf hg)
    h2c h2h
    (fun _ _ _ ha hb hc _ _ _ _ hf hg => th36 h2cat h2PF h2SF ha hb hc hf hg)

/-- `YELLOW18:sch 20` (`ConcreteCategoryUniq2`). -/
theorem sch_ConcreteCategoryUniq2
    (A : TarskiSet.{u}) (hA : A ≠ (∅ : TarskiSet.{u}))
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (D : TarskiSet.{u} → TarskiSet.{u})
    {C1 C2 : ALTCAT_1.AltCatStr.{u}}
    (h1ne : C1.carrier ≠ (∅ : TarskiSet.{u})) (h1cat : ALTCAT_3.isCategory C1)
    (h1PF : isParaFunctional C1) (h1SF : ALTCAT_1.isSemiFunctional C1)
    (h2ne : C2.carrier ≠ (∅ : TarskiSet.{u})) (h2cat : ALTCAT_3.isCategory C2)
    (h2PF : isParaFunctional C2) (h2SF : ALTCAT_1.isSemiFunctional C2)
    (h1c : C1.carrier = A)
    (h1h : ∀ a b f, a ∈ A → b ∈ A → FUNCT_1.isFunction f →
      (f ∈ ALTCAT_1.homSet C1.toAltGraph a b ↔ f ∈ FUNCT_2.Funcs (D a) (D b) ∧ P a b f))
    (h2c : C2.carrier = A)
    (h2h : ∀ a b f, a ∈ A → b ∈ A → FUNCT_1.isFunction f →
      (f ∈ ALTCAT_1.homSet C2.toAltGraph a b ↔ f ∈ FUNCT_2.Funcs (D a) (D b) ∧ P a b f)) :
    C1 = C2 := by
  let B := fun a b => sepSet (FUNCT_2.Funcs (D a) (D b)) (fun f => P a b f)
  apply sch_ConcreteCategoryUniq1 A hA B h1ne h1cat h1PF h1SF h2ne h2cat h2PF h2SF h1c _ h2c _
  · intro a b ha hb
    apply XBOOLE_0.def10.mpr
    refine ⟨fun f hf => ?_, fun f hf => ?_⟩
    · have hfn := reg_paraFunctional_morphism_isFunction h1cat h1PF ha hb hf
      exact mem_sepSet.mpr ((h1h a b f (h1c ▸ ha) (h1c ▸ hb) hfn).mp hf)
    · have hsep := mem_sepSet.mp hf
      have hfn := ((th30 (D a) (D b) f).mp hsep.1).1
      exact (h1h a b f (h1c ▸ ha) (h1c ▸ hb) hfn).mpr hsep
  · intro a b ha hb
    apply XBOOLE_0.def10.mpr
    refine ⟨fun f hf => ?_, fun f hf => ?_⟩
    · have hfn := reg_paraFunctional_morphism_isFunction h2cat h2PF ha hb hf
      exact mem_sepSet.mpr ((h2h a b f (h2c ▸ ha) (h2c ▸ hb) hfn).mp hf)
    · have hsep := mem_sepSet.mp hf
      have hfn := ((th30 (D a) (D b) f).mp hsep.1).1
      exact (h2h a b f (h2c ▸ ha) (h2c ▸ hb) hfn).mpr hsep

/-- `YELLOW18:sch 21` (`ConcreteCategoryUniq3`). -/
theorem sch_ConcreteCategoryUniq3
    (A : TarskiSet.{u}) (hA : A ≠ (∅ : TarskiSet.{u}))
    (B : TarskiSet.{u} → TarskiSet.{u})
    (D : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    {C1 C2 : ALTCAT_1.AltCatStr.{u}}
    (h1ne : C1.carrier ≠ (∅ : TarskiSet.{u})) (h1cat : ALTCAT_3.isCategory C1)
    (h1PF : isParaFunctional C1) (h1SF : ALTCAT_1.isSemiFunctional C1)
    (h2ne : C2.carrier ≠ (∅ : TarskiSet.{u})) (h2cat : ALTCAT_3.isCategory C2)
    (h2PF : isParaFunctional C2) (h2SF : ALTCAT_1.isSemiFunctional C2)
    (h1c : C1.carrier = A)
    (h1d : ∀ a, a ∈ C1.carrier → ∀ x, x ∈ carrierOf C1 a ↔ x ∈ B a ∧ D a x)
    (h1h : ∀ a b f, a ∈ A → b ∈ A → FUNCT_1.isFunction f →
      (f ∈ ALTCAT_1.homSet C1.toAltGraph a b ↔ f ∈ FUNCT_2.Funcs (carrierOf C1 a) (carrierOf C1 b) ∧ P a b f))
    (h2c : C2.carrier = A)
    (h2d : ∀ a, a ∈ C2.carrier → ∀ x, x ∈ carrierOf C2 a ↔ x ∈ B a ∧ D a x)
    (h2h : ∀ a b f, a ∈ A → b ∈ A → FUNCT_1.isFunction f →
      (f ∈ ALTCAT_1.homSet C2.toAltGraph a b ↔ f ∈ FUNCT_2.Funcs (carrierOf C2 a) (carrierOf C2 b) ∧ P a b f)) :
    C1 = C2 := by
  let DD := fun a => sepSet (B a) (fun x => D a x)
  have heq1 : ∀ a, a ∈ A → carrierOf C1 a = DD a := fun a ha =>
    XBOOLE_0.def10.mpr ⟨fun x hx => mem_sepSet.mpr ((h1d a (h1c.symm ▸ ha) x).mp hx),
      fun x hx => (h1d a (h1c.symm ▸ ha) x).mpr (mem_sepSet.mp hx)⟩
  have heq2 : ∀ a, a ∈ A → carrierOf C2 a = DD a := fun a ha =>
    XBOOLE_0.def10.mpr ⟨fun x hx => mem_sepSet.mpr ((h2d a (h2c.symm ▸ ha) x).mp hx),
      fun x hx => (h2d a (h2c.symm ▸ ha) x).mpr (mem_sepSet.mp hx)⟩
  exact sch_ConcreteCategoryUniq2 A hA P DD h1ne h1cat h1PF h1SF h2ne h2cat h2PF h2SF
    h1c (fun a b f ha hb hf => by rw [← heq1 a ha, ← heq1 b hb]; exact h1h a b f ha hb hf)
    h2c (fun a b f ha hb hf => by rw [← heq2 a ha, ← heq2 b hb]; exact h2h a b f ha hb hf)

/-! ## Section 5: Equivalence between concrete categories -/

/-- `YELLOW18:38` (`Th38`) — retractions in concrete categories are surjective onto the target carrier. -/
theorem th38 {C : ALTCAT_1.AltCatStr.{u}} (hCcat : ALTCAT_3.isCategory C)
    (hCcon : isConcrete C) {a b f : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (_hab : ALTCAT_1.homSet C.toAltGraph a b ≠ (∅ : TarskiSet.{u}))
    (_hba : ALTCAT_1.homSet C.toAltGraph b a ≠ (∅ : TarskiSet.{u}))
    (hf : f ∈ ALTCAT_1.homSet C.toAltGraph a b)
    (hret : ALTCAT_3.isRetraction C a b f) :
    RELAT_1.rng f = carrierOf C b := by
  rcases hret with ⟨g, hg, hfg⟩
  have hcomp : RELAT_1.comp g f = RELAT_1.id (carrierOf C b) := by
    rw [← th36 hCcat hCcon.1 hCcon.2.1 hb ha hb hg hf, hfg, hCcon.2.2 b hb]
  apply XBOOLE_0.def10.mpr
  refine ⟨(th35 hCcat hCcon.1 ha hb hf).2, fun y hy => ?_⟩
  have hmem : TARSKI.pair y y ∈ RELAT_1.comp g f := by
    rw [hcomp]; exact (RELAT_1.def10 (carrierOf C b) y y).mpr ⟨hy, rfl⟩
  rcases (RELAT_1.def8 g f y y).mp hmem with ⟨x, _, hxy⟩
  exact (RELAT_1.rng_iff f y).mpr ⟨x, hxy⟩

/-- `YELLOW18:39` (`Th39`) — coretractions in concrete categories are one-to-one. -/
theorem th39 {C : ALTCAT_1.AltCatStr.{u}} (hCcat : ALTCAT_3.isCategory C)
    (hCcon : isConcrete C) {a b f : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (_hab : ALTCAT_1.homSet C.toAltGraph a b ≠ (∅ : TarskiSet.{u}))
    (_hba : ALTCAT_1.homSet C.toAltGraph b a ≠ (∅ : TarskiSet.{u}))
    (hf : f ∈ ALTCAT_1.homSet C.toAltGraph a b)
    (hcor : ALTCAT_3.isCoretraction C a b f) :
    FUNCT_1.isOneToOne f := by
  rcases hcor with ⟨g, hg, hgf⟩
  have hcomp : RELAT_1.comp f g = RELAT_1.id (carrierOf C a) := by
    rw [← th36 hCcat hCcon.1 hCcon.2.1 ha hb ha hf hg, hgf, hCcon.2.2 a ha]
  have hffn := reg_paraFunctional_morphism_isFunction hCcat hCcon.1 ha hb hf
  have hgfn := reg_paraFunctional_morphism_isFunction hCcat hCcon.1 hb ha hg
  have hdomf := (th35 hCcat hCcon.1 ha hb hf).1
  intro x1 x2 hx1 hx2 heq
  have h1 : FUNCT_1.apply (RELAT_1.comp f g) x1 = x1 := by
    rw [hcomp]; exact FUNCT_1.th18 (hdomf ▸ hx1)
  have h2 : FUNCT_1.apply (RELAT_1.comp f g) x2 = x2 := by
    rw [hcomp]; exact FUNCT_1.th18 (hdomf ▸ hx2)
  rw [FUNCT_1.th13 hffn.2 hgfn.2 hx1] at h1
  rw [FUNCT_1.th13 hffn.2 hgfn.2 hx2] at h2
  rw [← h1, ← h2, heq]

/-- `YELLOW18:40` (`Th40`) — isomorphisms in concrete categories are bijections between carriers. -/
theorem th40 {C : ALTCAT_1.AltCatStr.{u}} (hCcat : ALTCAT_3.isCategory C)
    (hCcon : isConcrete C) {a b f : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (hab : ALTCAT_1.homSet C.toAltGraph a b ≠ (∅ : TarskiSet.{u}))
    (hba : ALTCAT_1.homSet C.toAltGraph b a ≠ (∅ : TarskiSet.{u}))
    (hf : f ∈ ALTCAT_1.homSet C.toAltGraph a b)
    (hiso : ALTCAT_3.isIso C a b f) :
    FUNCT_1.isOneToOne f ∧ RELAT_1.rng f = carrierOf C b :=
  let ⟨hret, hcor⟩ := ALTCAT_3.th5 hiso
  ⟨th39 hCcat hCcon ha hb hab hba hf hcor, th38 hCcat hCcon ha hb hab hba hf hret⟩

/-- `YELLOW18:41` (`Th41`) — a one-to-one morphism whose function inverse is a morphism is an iso. -/
theorem th41 {C : ALTCAT_1.AltCatStr.{u}} (hCcat : ALTCAT_3.isCategory C)
    (hPF : isParaFunctional C) (hSF : ALTCAT_1.isSemiFunctional C)
    {a b f : TarskiSet.{u}} (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (hf : f ∈ ALTCAT_1.homSet C.toAltGraph a b)
    (hf11 : FUNCT_1.isOneToOne f)
    (hinv : FUNCT_1.inv f ∈ ALTCAT_1.homSet C.toAltGraph b a) :
    ALTCAT_3.isIso C a b f := by
  have hffn := reg_paraFunctional_morphism_isFunction hCcat hPF ha hb hf
  have hdomf := (th35 hCcat hPF ha hb hf).1
  have hdom_inv := (th35 hCcat hPF hb ha hinv).1
  have hrngf : RELAT_1.rng f = carrierOf C b := by
    rw [(FUNCT_1.th33 hf11).1]; exact hdom_inv
  have hid_a : RELAT_1.id (carrierOf C a) ∈ ALTCAT_1.homSet C.toAltGraph a a := by
    rw [← hdomf, ← (FUNCT_1.th39 hffn hf11).1, ← th36 hCcat hPF hSF ha hb ha hf hinv]
    exact ALTCAT_1.comp_mem C ha hb ha hinv hf (hCcat.1 a b a ha hb ha (mem_ne hf) (mem_ne hinv))
  have hid_b : RELAT_1.id (carrierOf C b) ∈ ALTCAT_1.homSet C.toAltGraph b b := by
    rw [← hrngf, ← (FUNCT_1.th39 hffn hf11).2, ← th36 hCcat hPF hSF hb ha hb hinv hf]
    exact ALTCAT_1.comp_mem C hb ha hb hf hinv (hCcat.1 b a b hb ha hb (mem_ne hinv) (mem_ne hf))
  rw [ALTCAT_3.th6 hCcat ha hb hf]
  refine ⟨⟨FUNCT_1.inv f, hinv, ?_⟩, ⟨FUNCT_1.inv f, hinv, ?_⟩⟩
  · change ALTCAT_1.comp C b a b f (FUNCT_1.inv f) = ALTCAT_1.idm C b
    rw [th36 hCcat hPF hSF hb ha hb hinv hf, (FUNCT_1.th39 hffn hf11).2, hrngf, th37 hCcat hPF hSF hb hid_b]
  · change ALTCAT_1.comp C a b a (FUNCT_1.inv f) f = ALTCAT_1.idm C a
    rw [th36 hCcat hPF hSF ha hb ha hf hinv, (FUNCT_1.th39 hffn hf11).1, hdomf, th37 hCcat hPF hSF ha hid_a]

/-- `YELLOW18:42` (`Th42`) — categorical inverse of an iso in a concrete category equals its function inverse. -/
theorem th42 {C : ALTCAT_1.AltCatStr.{u}} (hCcat : ALTCAT_3.isCategory C)
    (hCcon : isConcrete C) {a b f : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (hab : ALTCAT_1.homSet C.toAltGraph a b ≠ (∅ : TarskiSet.{u}))
    (hba : ALTCAT_1.homSet C.toAltGraph b a ≠ (∅ : TarskiSet.{u}))
    (hf : f ∈ ALTCAT_1.homSet C.toAltGraph a b)
    (hiso : ALTCAT_3.isIso C a b f) :
    ALTCAT_3.inv C a b f = FUNCT_1.inv f := by
  have hffn := reg_paraFunctional_morphism_isFunction hCcat hCcon.1 ha hb hf
  have hinv_fn := reg_paraFunctional_morphism_isFunction hCcat hCcon.1 hb ha hiso.1
  have ⟨hf11, hrngf⟩ := th40 hCcat hCcon ha hb hab hba hf hiso
  have hdom_inv := (th35 hCcat hCcon.1 hb ha hiso.1).1
  have hcomp : RELAT_1.comp f (ALTCAT_3.inv C a b f) = RELAT_1.id (carrierOf C a) := by
    rw [← th36 hCcat hCcon.1 hCcon.2.1 ha hb ha hf hiso.1, hiso.2.2, hCcon.2.2 a ha]
  have hdomf := (th35 hCcat hCcon.1 ha hb hf).1
  apply FUNCT_1.th2 hinv_fn (FUNCT_1.inv_isFunction hffn hf11)
  · rw [hdom_inv, ← hrngf, (FUNCT_1.th33 hf11).1]
  · intro y hy
    rw [hdom_inv, ← hrngf] at hy
    rcases (FUNCT_1.def3 hffn.2).mp hy with ⟨x, hxf, rfl⟩
    have h1 : FUNCT_1.apply (RELAT_1.comp f (ALTCAT_3.inv C a b f)) x = x := by
      rw [hcomp]; exact FUNCT_1.th18 (hdomf ▸ hxf)
    rw [FUNCT_1.th13 hffn.2 hinv_fn.2 hxf] at h1
    have h2 : FUNCT_1.apply (RELAT_1.comp f (FUNCT_1.inv f)) x = x := by
      rw [(FUNCT_1.th39 hffn hf11).1]; exact FUNCT_1.th18 hxf
    rw [FUNCT_1.th13 hffn.2 (FUNCT_1.inv_isFunction hffn hf11).2 hxf] at h2
    exact h1.trans h2.symm

/-- `YELLOW18:sch 22` (`ConcreteCatEquivalence`). -/
theorem sch_ConcreteCatEquivalence
    {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (hAPF : isParaFunctional A) (hASF : ALTCAT_1.isSemiFunctional A)
    (hBPF : isParaFunctional B) (hBSF : ALTCAT_1.isSemiFunctional B)
    (O1 O2 : TarskiSet.{u} → TarskiSet.{u})
    (F1 F2 : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (AA BB : TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∃ F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph,
      FUNCTOR0.isFunctor F ∧ FUNCTOR0.isCovariantFunctor F ∧
      (∀ a, a ∈ A.carrier → FUNCTOR0.objMap F.toBimapStr a = O1 a) ∧
      ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
        ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b → FUNCTOR0.morphMap F a b f = F1 a b f)
    (h2 : ∃ G : FUNCTOR0.FunctorStr B.toAltGraph A.toAltGraph,
      FUNCTOR0.isFunctor G ∧ FUNCTOR0.isCovariantFunctor G ∧
      (∀ a, a ∈ B.carrier → FUNCTOR0.objMap G.toBimapStr a = O2 a) ∧
      ∀ a b, a ∈ B.carrier → b ∈ B.carrier →
        ALTCAT_1.homSet B.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ∀ f, f ∈ ALTCAT_1.homSet B.toAltGraph a b → FUNCTOR0.morphMap G a b f = F2 a b f)
    (h3 : ∀ a b, a ∈ A.carrier → b ∈ A.carrier → a = O2 (O1 b) →
      AA b ∈ ALTCAT_1.homSet A.toAltGraph a b ∧
      FUNCT_1.inv (AA b) ∈ ALTCAT_1.homSet A.toAltGraph b a ∧
      FUNCT_1.isOneToOne (AA b))
    (h4 : ∀ a b, a ∈ B.carrier → b ∈ B.carrier → b = O1 (O2 a) →
      BB a ∈ ALTCAT_1.homSet B.toAltGraph a b ∧
      FUNCT_1.inv (BB a) ∈ ALTCAT_1.homSet B.toAltGraph b a ∧
      FUNCT_1.isOneToOne (BB a))
    (h5 : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b →
        RELAT_1.comp (F2 (O1 a) (O1 b) (F1 a b f)) (AA b) = RELAT_1.comp (AA a) f)
    (h6 : ∀ a b, a ∈ B.carrier → b ∈ B.carrier →
      ALTCAT_1.homSet B.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet B.toAltGraph a b →
        RELAT_1.comp (BB a) (F1 (O2 a) (O2 b) (F2 a b f)) = RELAT_1.comp f (BB b)) :
    areEquivalent A B hAne hBne := by
  rcases h1 with ⟨F, hF, hFcov, hFo, hFm⟩
  rcases h2 with ⟨G, hG, hGcov, hGo, hGm⟩
  have hGF_all := compFunctor_cov hAne hBne hAne hAcat hBcat hAcat hF hFcov hG hGcov
  have hFG_all := compFunctor_cov hBne hAne hBne hBcat hAcat hBcat hG hGcov hF hFcov
  have hidA := FUNCTOR0.idFunctor_idPreserving_compPreserving hAne hAcat.1 hAcat.2.2
  have hidB := FUNCTOR0.idFunctor_idPreserving_compPreserving hBne hBcat.1 hBcat.2.2
  have hGFobj : ∀ a, a ∈ A.carrier →
      FUNCTOR0.objMap (FUNCTOR0.compFunctor hAne hBne hAne G F hF.1).toBimapStr a = O2 (O1 a) := by
    intro a ha
    rw [FUNCTOR0.th33 hAne hBne hAne G F hF.1 (cov_isReflexive hAne hBne _ hFcov.1) ha,
        hFo a ha, hGo (O1 a) (hFo a ha ▸ FUNCTOR0.objMap_mem hBne F.toBimapStr ha)]
  have hFGobj : ∀ b, b ∈ B.carrier →
      FUNCTOR0.objMap (FUNCTOR0.compFunctor hBne hAne hBne F G hG.1).toBimapStr b = O1 (O2 b) := by
    intro b hb
    rw [FUNCTOR0.th33 hBne hAne hBne F G hG.1 (cov_isReflexive hBne hAne _ hGcov.1) hb,
        hGo b hb, hFo (O2 b) (hGo b hb ▸ FUNCTOR0.objMap_mem hAne G.toBimapStr hb)]
  obtain ⟨_, _, hneGF, _⟩ := sch_NatEquivalenceLambda hAne hAne hAcat hAcat
    hGF_all.1 hGF_all.2 hidA.2.2.1 hidA.2.2.2 AA
    (fun a ha => by
      have ha' : O2 (O1 a) ∈ A.carrier := hGFobj a ha ▸ FUNCTOR0.objMap_mem hAne _ ha
      obtain ⟨hm, hinv, h11⟩ := h3 (O2 (O1 a)) a ha' ha rfl
      rw [hGFobj a ha, FUNCTOR0.th29 ha]
      exact ⟨hm, mem_ne hinv, th41 hAcat hAPF hASF ha' ha hm h11 hinv⟩)
    (fun a b ha hb hab f hf => by
      have ha' : O2 (O1 a) ∈ A.carrier := hGFobj a ha ▸ FUNCTOR0.objMap_mem hAne _ ha
      have hb' : O2 (O1 b) ∈ A.carrier := hGFobj b hb ▸ FUNCTOR0.objMap_mem hAne _ hb
      have hO1a : O1 a ∈ B.carrier := hFo a ha ▸ FUNCTOR0.objMap_mem hBne F.toBimapStr ha
      have hO1b : O1 b ∈ B.carrier := hFo b hb ▸ FUNCTOR0.objMap_mem hBne F.toBimapStr hb
      have hFf : F1 a b f ∈ ALTCAT_1.homSet B.toAltGraph (O1 a) (O1 b) := by
        rw [← hFm a b ha hb hab f hf, ← hFo a ha, ← hFo b hb]
        exact morphMap_mem_cov hAne hBne hF.1 hFcov.1 ha hb hf
      have hGFf : FUNCTOR0.morphMap (FUNCTOR0.compFunctor hAne hBne hAne G F hF.1) a b f =
          F2 (O1 a) (O1 b) (F1 a b f) := by
        rw [FUNCTOR3.th6 hAne hBne hAne hF.1 hFcov.1 hG.1 ha hb hf, hFo a ha, hFo b hb,
            hFm a b ha hb hab f hf, hGm (O1 a) (O1 b) hO1a hO1b (mem_ne hFf) _ hFf]
      have hGFfm : F2 (O1 a) (O1 b) (F1 a b f) ∈ ALTCAT_1.homSet A.toAltGraph (O2 (O1 a)) (O2 (O1 b)) := by
        rw [← hGFf, ← hGFobj a ha, ← hGFobj b hb]
        exact morphMap_mem_cov hAne hAne hGF_all.1.1 hGF_all.2.1 ha hb hf
      rw [hGFobj a ha, hGFobj b hb, FUNCTOR0.th29 ha, FUNCTOR0.th29 hb, hGFf, FUNCTOR0.th30 ha hb hf,
          th36 hAcat hAPF hASF ha' hb' hb hGFfm (h3 (O2 (O1 b)) b hb' hb rfl).1,
          th36 hAcat hAPF hASF ha' ha hb (h3 (O2 (O1 a)) a ha' ha rfl).1 hf]
      exact h5 a b ha hb hab f hf)
  obtain ⟨_, _, hneIdFG, _⟩ := sch_NatEquivalenceLambda hBne hBne hBcat hBcat
    hidB.2.2.1 hidB.2.2.2 hFG_all.1 hFG_all.2 BB
    (fun a ha => by
      have ha' : O1 (O2 a) ∈ B.carrier := hFGobj a ha ▸ FUNCTOR0.objMap_mem hBne _ ha
      obtain ⟨hm, hinv, h11⟩ := h4 a (O1 (O2 a)) ha ha' rfl
      rw [hFGobj a ha, FUNCTOR0.th29 ha]
      exact ⟨hm, mem_ne hinv, th41 hBcat hBPF hBSF ha ha' hm h11 hinv⟩)
    (fun a b ha hb hab f hf => by
      have ha' : O1 (O2 a) ∈ B.carrier := hFGobj a ha ▸ FUNCTOR0.objMap_mem hBne _ ha
      have hb' : O1 (O2 b) ∈ B.carrier := hFGobj b hb ▸ FUNCTOR0.objMap_mem hBne _ hb
      have hO2a : O2 a ∈ A.carrier := hGo a ha ▸ FUNCTOR0.objMap_mem hAne G.toBimapStr ha
      have hO2b : O2 b ∈ A.carrier := hGo b hb ▸ FUNCTOR0.objMap_mem hAne G.toBimapStr hb
      have hGf : F2 a b f ∈ ALTCAT_1.homSet A.toAltGraph (O2 a) (O2 b) := by
        rw [← hGm a b ha hb hab f hf, ← hGo a ha, ← hGo b hb]
        exact morphMap_mem_cov hBne hAne hG.1 hGcov.1 ha hb hf
      have hFGf : FUNCTOR0.morphMap (FUNCTOR0.compFunctor hBne hAne hBne F G hG.1) a b f =
          F1 (O2 a) (O2 b) (F2 a b f) := by
        rw [FUNCTOR3.th6 hBne hAne hBne hG.1 hGcov.1 hF.1 ha hb hf, hGo a ha, hGo b hb,
            hGm a b ha hb hab f hf, hFm (O2 a) (O2 b) hO2a hO2b (mem_ne hGf) _ hGf]
      have hFGfm : F1 (O2 a) (O2 b) (F2 a b f) ∈ ALTCAT_1.homSet B.toAltGraph (O1 (O2 a)) (O1 (O2 b)) := by
        rw [← hFGf, ← hFGobj a ha, ← hFGobj b hb]
        exact morphMap_mem_cov hBne hBne hFG_all.1.1 hFG_all.2.1 ha hb hf
      rw [hFGobj a ha, hFGobj b hb, FUNCTOR0.th29 ha, FUNCTOR0.th29 hb, hFGf, FUNCTOR0.th30 ha hb hf,
          th36 hBcat hBPF hBSF ha hb hb' hf (h4 b (O1 (O2 b)) hb hb' rfl).1,
          th36 hBcat hBPF hBSF ha ha' hb' (h4 a (O1 (O2 a)) ha ha' rfl).1 hFGfm]
      exact (h6 a b ha hb hab f hf).symm)
  have hneFG := FUNCTOR3.areNaturallyEquivalent_symm hBne hBne hBcat
    hidB.2.2.1.1 hidB.2.2.2.1 hFG_all.1.1 hFG_all.2.1 hneIdFG
  exact ⟨F, G, hF, hFcov, hG, hGcov, hneGF, hneFG⟩

/-! ## Section 6: Concretization of categories -/

/-- Helper predicate for morphisms of `Concretized C`. -/
def concretizedMorphPred (C : ALTCAT_1.AltCatStr.{u}) (a b f : TarskiSet.{u}) : Prop :=
  ∃ g, a ∈ C.carrier ∧ b ∈ C.carrier ∧
    ALTCAT_1.homSet C.toAltGraph a b ≠ (∅ : TarskiSet.{u}) ∧
    g ∈ ALTCAT_1.homSet C.toAltGraph a b ∧
    ∀ o, o ∈ C.carrier → ALTCAT_1.homSet C.toAltGraph o a ≠ (∅ : TarskiSet.{u}) →
      ∀ h, h ∈ ALTCAT_1.homSet C.toAltGraph o a →
        FUNCT_1.apply f (TARSKI.pair h (TARSKI.pair o a)) =
          TARSKI.pair (ALTCAT_1.comp C o a b g h) (TARSKI.pair o b)

theorem concretized_exists {C : ALTCAT_1.AltCatStr.{u}}
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u})) (hCcat : ALTCAT_3.isCategory C) :
    ∃ K : ALTCAT_1.AltCatStr.{u},
      K.carrier ≠ (∅ : TarskiSet.{u}) ∧ ALTCAT_3.isCategory K ∧ isConcrete K ∧
      K.carrier = C.carrier ∧
      (∀ a, a ∈ K.carrier → ∀ x, x ∈ carrierOf K a ↔
        x ∈ CARD_3.Union (CARD_3.disjoin C.Arrows) ∧ a = XTUPLE_0.snd (XTUPLE_0.snd x)) ∧
      ∀ a b f, a ∈ C.carrier → b ∈ C.carrier → FUNCT_1.isFunction f →
        (f ∈ ALTCAT_1.homSet K.toAltGraph a b ↔
          f ∈ FUNCT_2.Funcs (carrierOf K a) (carrierOf K b) ∧ concretizedMorphPred C a b f) := by
  refine sch_ConcreteCategoryEx C.carrier hCne
    (fun _ => CARD_3.Union (CARD_3.disjoin C.Arrows))
    (fun a x => a = XTUPLE_0.snd (XTUPLE_0.snd x))
    (concretizedMorphPred C) ?_ ?_
  · intro a b c f g ha hb hc hf hg hPf hPg
    rcases hPf with ⟨g1, _, _, _, hg1, hfg1⟩
    rcases hPg with ⟨g2, _, _, _, hg2, hfg2⟩
    have hg21 : ALTCAT_1.comp C a b c g2 g1 ∈ ALTCAT_1.homSet C.toAltGraph a c :=
      ALTCAT_1.comp_mem C ha hb hc hg2 hg1 (hCcat.1 a b c ha hb hc (mem_ne hg1) (mem_ne hg2))
    refine ⟨ALTCAT_1.comp C a b c g2 g1, ha, hc, mem_ne hg21, hg21, fun o ho hoa h hh => ?_⟩
    have hcomp_gh : ALTCAT_1.comp C o a b g1 h ∈ ALTCAT_1.homSet C.toAltGraph o b :=
      ALTCAT_1.comp_mem C ho ha hb hg1 hh (hCcat.1 o a b ho ha hb hoa (mem_ne hg1))
    -- Wait: in sch_ConcreteCategoryEx, h1 only gives P a b f & P b c g (not f ∈ Funcs),
    -- so we need x ∈ dom f! Wait: in Mizar Yellow18 L3725-3754, let's check: f may not have
    -- TARSKI.pair h (TARSKI.pair o a) ∈ dom f unless we check!
    -- Wait: if TARSKI.pair h (TARSKI.pair o a) ∉ dom f, FUNCT_1.apply f ... = ∅ ≠ pair _ _!
    -- Because pair x y is NEVER ∅! So hfg1 ALREADY implies TARSKI.pair h (TARSKI.pair o a) ∈ dom f!
    have hxdom : TARSKI.pair h (TARSKI.pair o a) ∈ RELAT_1.dom f := by
      apply Classical.byContradiction
      intro hnd
      have h0 := hfg1 o ho hoa h hh
      rw [FUNCT_1.apply_of_not_mem hnd] at h0
      exact (XBOOLE_0.empty_iff (TARSKI.singleton (ALTCAT_1.comp C o a b g1 h))).mp
        (h0.symm ▸ (TARSKI.def2 _ _ _).mpr (Or.inr rfl))
    rw [FUNCT_1.th13 hf.2 hg.2 hxdom, hfg1 o ho hoa h hh,
        hfg2 o ho (mem_ne hcomp_gh) _ hcomp_gh]
    exact congrArg (fun u => TARSKI.pair u (TARSKI.pair o c))
      (hCcat.2.1 o a b c ho ha hb hc h g1 g2 hh hg1 hg2)
  · intro a X ha hX
    have hid := ALTCAT_1.th19 hCcat.2.2 ha
    refine ⟨ALTCAT_1.idm C a, ha, ha, mem_ne hid, hid, fun o ho hoa h hh => ?_⟩
    have hxX : TARSKI.pair h (TARSKI.pair o a) ∈ X := by
      refine (hX _).mpr ⟨CARD_3.th22.mpr ?_, by rw [XTUPLE_0.snd_pair, XTUPLE_0.snd_pair]⟩
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, C.arrows_mss.2]
      exact ⟨hh, ZFMISC_1.th87.mpr ⟨ho, ha⟩, rfl⟩
    rw [FUNCT_1.th18 hxX, ALTCAT_1.idm_left hCcat.2.2 ho ha hoa hh]

/-- `YELLOW18:def 12` — `Concretized C`. -/
noncomputable def Concretized (C : ALTCAT_1.AltCatStr.{u})
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u})) (hCcat : ALTCAT_3.isCategory C) :
    ALTCAT_1.AltCatStr.{u} :=
  (concretized_exists hCne hCcat).choose

/-- `YELLOW18:def 12` specification. -/
theorem Concretized_spec {C : ALTCAT_1.AltCatStr.{u}}
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u})) (hCcat : ALTCAT_3.isCategory C) :
    (Concretized C hCne hCcat).carrier ≠ (∅ : TarskiSet.{u}) ∧
    ALTCAT_3.isCategory (Concretized C hCne hCcat) ∧
    isConcrete (Concretized C hCne hCcat) ∧
    (Concretized C hCne hCcat).carrier = C.carrier ∧
    (∀ a, a ∈ (Concretized C hCne hCcat).carrier → ∀ x, x ∈ carrierOf (Concretized C hCne hCcat) a ↔
      x ∈ CARD_3.Union (CARD_3.disjoin C.Arrows) ∧ a = XTUPLE_0.snd (XTUPLE_0.snd x)) ∧
    ∀ a b f, a ∈ C.carrier → b ∈ C.carrier → FUNCT_1.isFunction f →
      (f ∈ ALTCAT_1.homSet (Concretized C hCne hCcat).toAltGraph a b ↔
        f ∈ FUNCT_2.Funcs (carrierOf (Concretized C hCne hCcat) a)
          (carrierOf (Concretized C hCne hCcat) b) ∧ concretizedMorphPred C a b f) :=
  (concretized_exists hCne hCcat).choose_spec

/-- `YELLOW18:43` (`Th43`) — elements of `(Concretized A)-carrier_of a`. -/
theorem th43 {A : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAcat : ALTCAT_3.isCategory A)
    {a x : TarskiSet.{u}} (ha : a ∈ A.carrier) :
    x ∈ carrierOf (Concretized A hAne hAcat) a ↔
      ∃ b f, b ∈ A.carrier ∧ ALTCAT_1.homSet A.toAltGraph b a ≠ (∅ : TarskiSet.{u}) ∧
        f ∈ ALTCAT_1.homSet A.toAltGraph b a ∧ x = TARSKI.pair f (TARSKI.pair b a) := by
  have hsp := Concretized_spec hAne hAcat
  rw [hsp.2.2.2.2.1 a (hsp.2.2.2.1.symm ▸ ha) x]
  constructor
  · rintro ⟨hu, ha_eq⟩
    rcases CARD_3.th22.mp hu with ⟨hfst, hsnd, hx_eq⟩
    rw [A.arrows_mss.2] at hsnd
    rcases (ZFMISC_1.def2 A.carrier A.carrier _).mp hsnd with ⟨b, a', hb, _, hsnd_eq⟩
    have haa' : a = a' := by rw [ha_eq, hsnd_eq, XTUPLE_0.snd_pair]
    subst haa'
    rw [hsnd_eq] at hfst
    exact ⟨b, XTUPLE_0.fst x, hb, mem_ne hfst, hfst, hx_eq.trans (by rw [hsnd_eq])⟩
  · rintro ⟨b, f, hb, _, hf, rfl⟩
    refine ⟨CARD_3.th22.mpr ?_, by rw [XTUPLE_0.snd_pair, XTUPLE_0.snd_pair]⟩
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, A.arrows_mss.2]
    exact ⟨hf, ZFMISC_1.th87.mpr ⟨hb, ha⟩, rfl⟩

/-- Cluster registration: `(Concretized A)-carrier_of a` is non-empty. -/
theorem reg_Concretized_carrier_nonempty {A : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAcat : ALTCAT_3.isCategory A)
    {a : TarskiSet.{u}} (ha : a ∈ A.carrier) :
    carrierOf (Concretized A hAne hAcat) a ≠ (∅ : TarskiSet.{u}) := by
  have hid := ALTCAT_1.th19 hAcat.2.2 ha
  exact mem_ne ((th43 hAne hAcat ha).mpr ⟨a, ALTCAT_1.idm A a, ha, mem_ne hid, hid, rfl⟩)

/-- `YELLOW18:44` (`Th44`) — every morphism `f : a → b` in `A` induces a morphism in `Concretized A`. -/
theorem th44 {A : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAcat : ALTCAT_3.isCategory A)
    {a b f : TarskiSet.{u}} (ha : a ∈ A.carrier) (hb : b ∈ A.carrier)
    (hf : f ∈ ALTCAT_1.homSet A.toAltGraph a b) :
    ∃ F, FUNCT_2.isFunctionOf F
        (carrierOf (Concretized A hAne hAcat) a) (carrierOf (Concretized A hAne hAcat) b) ∧
      F ∈ ALTCAT_1.homSet (Concretized A hAne hAcat).toAltGraph a b ∧
      ∀ c, c ∈ A.carrier → ALTCAT_1.homSet A.toAltGraph c a ≠ (∅ : TarskiSet.{u}) →
        ∀ g, g ∈ ALTCAT_1.homSet A.toAltGraph c a →
          FUNCT_1.apply F (TARSKI.pair g (TARSKI.pair c a)) =
            TARSKI.pair (ALTCAT_1.comp A c a b f g) (TARSKI.pair c b) := by
  let rule := fun x => TARSKI.pair
    (ALTCAT_1.comp A (XTUPLE_0.fst (XTUPLE_0.snd x)) a b f (XTUPLE_0.fst x))
    (TARSKI.pair (XTUPLE_0.fst (XTUPLE_0.snd x)) b)
  obtain ⟨F, hFfn, hFapp⟩ := func_from_rule
    (carrierOf (Concretized A hAne hAcat) a) (carrierOf (Concretized A hAne hAcat) b) rule
    (fun x hx => by
      rcases (th43 hAne hAcat ha).mp hx with ⟨c, g, hc, hca, hg, rfl⟩
      have hfg := ALTCAT_1.comp_mem A hc ha hb hf hg
        (hAcat.1 c a b hc ha hb hca (mem_ne hf))
      refine (th43 hAne hAcat hb).mpr ⟨c, ALTCAT_1.comp A c a b f g, hc, mem_ne hfg, hfg, ?_⟩
      simp only [rule, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair])
  have hFapp' : ∀ c, c ∈ A.carrier → ALTCAT_1.homSet A.toAltGraph c a ≠ (∅ : TarskiSet.{u}) →
      ∀ g, g ∈ ALTCAT_1.homSet A.toAltGraph c a →
        FUNCT_1.apply F (TARSKI.pair g (TARSKI.pair c a)) =
          TARSKI.pair (ALTCAT_1.comp A c a b f g) (TARSKI.pair c b) := by
    intro c hc hca g hg
    have hx : TARSKI.pair g (TARSKI.pair c a) ∈ carrierOf (Concretized A hAne hAcat) a :=
      (th43 hAne hAcat ha).mpr ⟨c, g, hc, hca, hg, rfl⟩
    rw [hFapp _ hx]
    simp only [rule, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  have hFmem : F ∈ ALTCAT_1.homSet (Concretized A hAne hAcat).toAltGraph a b := by
    refine ((Concretized_spec hAne hAcat).2.2.2.2.2 a b F ha hb hFfn.1.1).mpr ⟨?_, ?_⟩
    · exact FUNCT_2.th8 hFfn (fun h0 => False.elim (reg_Concretized_carrier_nonempty hAne hAcat hb h0))
    · exact ⟨f, ha, hb, mem_ne hf, hf, hFapp'⟩
  exact ⟨F, hFfn, hFmem, hFapp'⟩

/-- `YELLOW18:45` (`Th45`) — morphisms in `Concretized A` are uniquely determined by their value on `[idm a, [a, a]]`. -/
theorem th45 {A : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAcat : ALTCAT_3.isCategory A)
    {a b F1 F2 : TarskiSet.{u}} (ha : a ∈ A.carrier) (hb : b ∈ A.carrier)
    (hF1fn : FUNCT_1.isFunction F1) (hF2fn : FUNCT_1.isFunction F2)
    (hF1 : F1 ∈ ALTCAT_1.homSet (Concretized A hAne hAcat).toAltGraph a b)
    (hF2 : F2 ∈ ALTCAT_1.homSet (Concretized A hAne hAcat).toAltGraph a b)
    (heq : FUNCT_1.apply F1 (TARSKI.pair (ALTCAT_1.idm A a) (TARSKI.pair a a)) =
           FUNCT_1.apply F2 (TARSKI.pair (ALTCAT_1.idm A a) (TARSKI.pair a a))) :
    F1 = F2 := by
  have hsp := Concretized_spec hAne hAcat
  obtain ⟨hF1funcs, g1, _, _, _, hg1, hF1g1⟩ := (hsp.2.2.2.2.2 a b F1 ha hb hF1fn).mp hF1
  obtain ⟨hF2funcs, g2, _, _, _, hg2, hF2g2⟩ := (hsp.2.2.2.2.2 a b F2 ha hb hF2fn).mp hF2
  have hid := ALTCAT_1.th19 hAcat.2.2 ha
  have h1 := hF1g1 a ha (mem_ne hid) (ALTCAT_1.idm A a) hid
  have h2 := hF2g2 a ha (mem_ne hid) (ALTCAT_1.idm A a) hid
  rw [(ALTCAT_1.idm_spec hAcat.2.2 ha).2 b hb (mem_ne hg1) g1 hg1] at h1
  rw [(ALTCAT_1.idm_spec hAcat.2.2 ha).2 b hb (mem_ne hg2) g2 hg2] at h2
  have hg12 : g1 = g2 := (XTUPLE_0.th1 (h1.symm.trans (heq.trans h2))).1
  subst hg12
  have hdom1 := ((th30 _ _ _).mp hF1funcs).2.1
  have hdom2 := ((th30 _ _ _).mp hF2funcs).2.1
  apply FUNCT_1.th2 hF1fn hF2fn (hdom1.trans hdom2.symm)
  intro x hx
  rw [hdom1] at hx
  rcases (th43 hAne hAcat ha).mp hx with ⟨c, h, hc, hca, hh, rfl⟩
  rw [hF1g1 c hc hca h hh, hF2g2 c hc hca h hh]

/-- `YELLOW18:sch 23` (`NonUniqMSFunctionEx`). -/
theorem sch_NonUniqMSFunctionEx
    (I A B : TarskiSet.{u})
    (_hA : PBOOLE.isManySortedSet I A) (_hB : PBOOLE.isManySortedSet I B)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (h : ∀ i x, i ∈ I → x ∈ FUNCT_1.apply A i → ∃ y, y ∈ FUNCT_1.apply B i ∧ P i x y) :
    ∃ F, PBOOLE.isManySortedFunctionOf I A B F ∧
      ∀ i x, i ∈ I → x ∈ FUNCT_1.apply A i →
        FUNCT_1.apply (FUNCT_1.apply F i) x ∈ FUNCT_1.apply B i ∧
        P i x (FUNCT_1.apply (FUNCT_1.apply F i) x) := by
  have hex : ∀ i, ∃ fi,
      (i ∈ I → FUNCT_2.isFunctionOf fi (FUNCT_1.apply A i) (FUNCT_1.apply B i) ∧
        ∀ x, x ∈ FUNCT_1.apply A i → FUNCT_1.apply fi x ∈ FUNCT_1.apply B i ∧ P i x (FUNCT_1.apply fi x)) := by
    intro i
    by_cases hi : i ∈ I
    · letI := Classical.propDecidable
      let rule := fun x => if hx : x ∈ FUNCT_1.apply A i then (h i x hi hx).choose else (∅ : TarskiSet.{u})
      obtain ⟨fi, hfi, hfi_app⟩ := func_from_rule (FUNCT_1.apply A i) (FUNCT_1.apply B i) rule
        (fun x hx => by simp only [rule, dite_eq_left hx]; exact (h i x hi hx).choose_spec.1)
      refine ⟨fi, fun _ => ⟨hfi, fun x hx => ?_⟩⟩
      rw [hfi_app x hx]; simp only [rule, dite_eq_left hx]; exact (h i x hi hx).choose_spec
    · exact ⟨∅, fun h0 => False.elim (hi h0)⟩
  let F := PBOOLE.msLambda I (fun i => (hex i).choose)
  refine ⟨F, ⟨PBOOLE.msLambda_isManySortedSet _ _, fun i hi => ?_⟩, fun i x hi hx => ?_⟩
  · rw [PBOOLE.msLambda_apply _ hi]; exact ((hex i).choose_spec hi).1
  · rw [PBOOLE.msLambda_apply _ hi]; exact ((hex i).choose_spec hi).2 x hx

theorem concretization_exists {A : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAcat : ALTCAT_3.isCategory A) :
    ∃ G : FUNCTOR0.FunctorStr A.toAltGraph (Concretized A hAne hAcat).toAltGraph,
      FUNCTOR0.isFunctor G ∧ FUNCTOR0.isCovariantFunctor G ∧
      (∀ a, a ∈ A.carrier → FUNCTOR0.objMap G.toBimapStr a = a) ∧
      ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
        ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b →
          FUNCT_1.apply (FUNCTOR0.morphMap G a b f)
            (TARSKI.pair (ALTCAT_1.idm A a) (TARSKI.pair a a)) =
          TARSKI.pair f (TARSKI.pair a b) := by
  let B := Concretized A hAne hAcat
  have hBsp := Concretized_spec hAne hAcat
  letI := Classical.propDecidable
  let M : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun a b f =>
    if h : a ∈ A.carrier ∧ b ∈ A.carrier ∧ f ∈ ALTCAT_1.homSet A.toAltGraph a b then
      (th44 hAne hAcat h.1 h.2.1 h.2.2).choose
    else (∅ : TarskiSet.{u})
  have hM_spec : ∀ a b f, a ∈ A.carrier → b ∈ A.carrier → f ∈ ALTCAT_1.homSet A.toAltGraph a b →
      FUNCT_2.isFunctionOf (M a b f) (carrierOf B a) (carrierOf B b) ∧
      M a b f ∈ ALTCAT_1.homSet B.toAltGraph a b ∧
      ∀ c, c ∈ A.carrier → ALTCAT_1.homSet A.toAltGraph c a ≠ (∅ : TarskiSet.{u}) →
        ∀ g, g ∈ ALTCAT_1.homSet A.toAltGraph c a →
          FUNCT_1.apply (M a b f) (TARSKI.pair g (TARSKI.pair c a)) =
            TARSKI.pair (ALTCAT_1.comp A c a b f g) (TARSKI.pair c b) := by
    intro a b f ha hb hf
    have hcond : a ∈ A.carrier ∧ b ∈ A.carrier ∧ f ∈ ALTCAT_1.homSet A.toAltGraph a b := ⟨ha, hb, hf⟩
    simp only [M, dite_eq_left hcond]
    exact (th44 hAne hAcat ha hb hf).choose_spec
  obtain ⟨G, hG, hGcov, hGo, hGm⟩ := sch_CovariantFunctorLambda hAne hBsp.1 hAcat hBsp.2.1
    (fun a => a) M
    (fun _ ha => hBsp.2.2.2.1.symm ▸ ha)
    (fun a b ha hb _ f hf => (hM_spec a b f ha hb hf).2.1)
    (fun a b c ha hb hc hab hbc f g hf hg => by
      have hgf := ALTCAT_1.comp_mem A ha hb hc hg hf (hAcat.1 a b c ha hb hc hab hbc)
      have hMf := hM_spec a b f ha hb hf
      have hMg := hM_spec b c g hb hc hg
      have hMgf := hM_spec a c _ ha hc hgf
      have hcomp_mem : ALTCAT_1.comp B a b c (M b c g) (M a b f) ∈ ALTCAT_1.homSet B.toAltGraph a c :=
        ALTCAT_1.comp_mem B (hBsp.2.2.2.1.symm ▸ ha) (hBsp.2.2.2.1.symm ▸ hb) (hBsp.2.2.2.1.symm ▸ hc)
          hMg.2.1 hMf.2.1 (hBsp.2.1.1 a b c (hBsp.2.2.2.1.symm ▸ ha) (hBsp.2.2.2.1.symm ▸ hb)
            (hBsp.2.2.2.1.symm ▸ hc) (mem_ne hMf.2.1) (mem_ne hMg.2.1))
      have hcomp_fn := reg_paraFunctional_morphism_isFunction hBsp.2.1 hBsp.2.2.1.1
        (hBsp.2.2.2.1.symm ▸ ha) (hBsp.2.2.2.1.symm ▸ hc) hcomp_mem
      apply th45 hAne hAcat ha hc hMgf.1.1.1 hcomp_fn hMgf.2.1 hcomp_mem
      have hid := ALTCAT_1.th19 hAcat.2.2 ha
      rw [th36 hBsp.2.1 hBsp.2.2.1.1 hBsp.2.2.1.2.1
            (hBsp.2.2.2.1.symm ▸ ha) (hBsp.2.2.2.1.symm ▸ hb) (hBsp.2.2.2.1.symm ▸ hc) hMf.2.1 hMg.2.1]
      have hxdom : TARSKI.pair (ALTCAT_1.idm A a) (TARSKI.pair a a) ∈ RELAT_1.dom (M a b f) := by
        rw [hMf.1.2.1 (reg_Concretized_carrier_nonempty hAne hAcat hb)]
        exact (th43 hAne hAcat ha).mpr ⟨a, ALTCAT_1.idm A a, ha, mem_ne hid, hid, rfl⟩
      rw [FUNCT_1.th13 hMf.1.1.1.2 hMg.1.1.1.2 hxdom,
          hMgf.2.2 a ha (mem_ne hid) _ hid,
          hMf.2.2 a ha (mem_ne hid) _ hid,
          (ALTCAT_1.idm_spec hAcat.2.2 ha).2 c hc (mem_ne hgf) _ hgf,
          (ALTCAT_1.idm_spec hAcat.2.2 ha).2 b hb hab f hf,
          hMg.2.2 a ha hab f hf])
    (fun a ha => by
      have hid := ALTCAT_1.th19 hAcat.2.2 ha
      have hMid := hM_spec a a _ ha ha hid
      have hidB := ALTCAT_1.th19 hBsp.2.1.2.2 (hBsp.2.2.2.1.symm ▸ ha)
      have hidB_fn := reg_paraFunctional_morphism_isFunction hBsp.2.1 hBsp.2.2.1.1
        (hBsp.2.2.2.1.symm ▸ ha) (hBsp.2.2.2.1.symm ▸ ha) hidB
      apply th45 hAne hAcat ha ha hMid.1.1.1 hidB_fn hMid.2.1 hidB
      rw [hMid.2.2 a ha (mem_ne hid) _ hid,
          (ALTCAT_1.idm_spec hAcat.2.2 ha).2 a ha (mem_ne hid) _ hid,
          hBsp.2.2.1.2.2 a (hBsp.2.2.2.1.symm ▸ ha),
          FUNCT_1.th18 ((th43 hAne hAcat ha).mpr ⟨a, ALTCAT_1.idm A a, ha, mem_ne hid, hid, rfl⟩)])
  refine ⟨G, hG, hGcov, hGo, fun a b ha hb hab f hf => ?_⟩
  rw [hGm a b ha hb hab f hf]
  have hid := ALTCAT_1.th19 hAcat.2.2 ha
  rw [(hM_spec a b f ha hb hf).2.2 a ha (mem_ne hid) _ hid,
      (ALTCAT_1.idm_spec hAcat.2.2 ha).2 b hb hab f hf]

/-- `YELLOW18:def 13` — `Concretization A`. -/
noncomputable def Concretization (A : ALTCAT_1.AltCatStr.{u})
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAcat : ALTCAT_3.isCategory A) :
    FUNCTOR0.FunctorStr A.toAltGraph (Concretized A hAne hAcat).toAltGraph :=
  (concretization_exists hAne hAcat).choose

/-- `YELLOW18:def 13` specification. -/
theorem Concretization_spec {A : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAcat : ALTCAT_3.isCategory A) :
    FUNCTOR0.isFunctor (Concretization A hAne hAcat) ∧
    FUNCTOR0.isCovariantFunctor (Concretization A hAne hAcat) ∧
    (∀ a, a ∈ A.carrier → FUNCTOR0.objMap (Concretization A hAne hAcat).toBimapStr a = a) ∧
    ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b →
        FUNCT_1.apply (FUNCTOR0.morphMap (Concretization A hAne hAcat) a b f)
          (TARSKI.pair (ALTCAT_1.idm A a) (TARSKI.pair a a)) =
        TARSKI.pair f (TARSKI.pair a b) :=
  (concretization_exists hAne hAcat).choose_spec

/-- `YELLOW18:def 13` uniqueness. -/
theorem Concretization_uniq {A : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAcat : ALTCAT_3.isCategory A)
    {F : FUNCTOR0.FunctorStr A.toAltGraph (Concretized A hAne hAcat).toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hFcov : FUNCTOR0.isCovariantFunctor F)
    (hFo : ∀ a, a ∈ A.carrier → FUNCTOR0.objMap F.toBimapStr a = a)
    (hFm : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b →
        FUNCT_1.apply (FUNCTOR0.morphMap F a b f)
          (TARSKI.pair (ALTCAT_1.idm A a) (TARSKI.pair a a)) =
        TARSKI.pair f (TARSKI.pair a b)) :
    F = Concretization A hAne hAcat := by
  have hBsp := Concretized_spec hAne hAcat
  have hCsp := Concretization_spec hAne hAcat
  apply th1 hAne hBsp.1 hAcat hBsp.2.1 hF hFcov hCsp.1 hCsp.2.1
  · intro a ha; rw [hFo a ha, hCsp.2.2.1 a ha]
  · intro a b ha hb hab f hf
    have haB : a ∈ (Concretized A hAne hAcat).carrier := by rw [hBsp.2.2.2.1]; exact ha
    have hbB : b ∈ (Concretized A hAne hAcat).carrier := by rw [hBsp.2.2.2.1]; exact hb
    have hFf : FUNCTOR0.morphMap F a b f ∈ ALTCAT_1.homSet (Concretized A hAne hAcat).toAltGraph a b := by
      have hm := morphMap_mem_cov hAne hBsp.1 hF.1 hFcov.1 ha hb hf
      rwa [hFo a ha, hFo b hb] at hm
    have hCf : FUNCTOR0.morphMap (Concretization A hAne hAcat) a b f ∈
        ALTCAT_1.homSet (Concretized A hAne hAcat).toAltGraph a b := by
      have hm := morphMap_mem_cov hAne hBsp.1 hCsp.1.1 hCsp.2.1.1 ha hb hf
      rwa [hCsp.2.2.1 a ha, hCsp.2.2.1 b hb] at hm
    have hFfn := reg_paraFunctional_morphism_isFunction hBsp.2.1 hBsp.2.2.1.1 haB hbB hFf
    have hCfn := reg_paraFunctional_morphism_isFunction hBsp.2.1 hBsp.2.2.1.1 haB hbB hCf
    exact th45 hAne hAcat ha hb hFfn hCfn hFf hCf ((hFm a b ha hb hab f hf).trans (hCsp.2.2.2 a b ha hb hab f hf).symm)

/-- Cluster registration: `Concretization A` is bijective. -/
theorem reg_Concretization_bijective {A : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAcat : ALTCAT_3.isCategory A) :
    FUNCTOR0.isBijective (Concretization A hAne hAcat) := by
  have hBsp := Concretized_spec hAne hAcat
  have hCsp := Concretization_spec hAne hAcat
  exact sch_CoBijectiveSch hAne hBsp.1 hAcat hBsp.2.1 hCsp.1 hCsp.2.1
    (fun a => a) (fun a b f => FUNCTOR0.morphMap (Concretization A hAne hAcat) a b f)
    hCsp.2.2.1 (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ h => h)
    (fun a b ha hb hab f g hf hg heq => by
      have h1 := hCsp.2.2.2 a b ha hb hab f hf
      have h2 := hCsp.2.2.2 a b ha hb hab g hg
      rw [heq] at h1
      exact (XTUPLE_0.th1 (h1.symm.trans h2)).1)
    (fun a b ha hb _ F hF => by
      have haA : a ∈ A.carrier := hBsp.2.2.2.1 ▸ ha
      have hbA : b ∈ A.carrier := hBsp.2.2.2.1 ▸ hb
      have hFfn := reg_paraFunctional_morphism_isFunction hBsp.2.1 hBsp.2.2.1.1 ha hb hF
      obtain ⟨_, g, _, _, hgab, hg, hFg⟩ := (hBsp.2.2.2.2.2 a b F haA hbA hFfn).mp hF
      have hCg : FUNCTOR0.morphMap (Concretization A hAne hAcat) a b g ∈
          ALTCAT_1.homSet (Concretized A hAne hAcat).toAltGraph a b := by
        have hm := morphMap_mem_cov hAne hBsp.1 hCsp.1.1 hCsp.2.1.1 haA hbA hg
        rwa [hCsp.2.2.1 a haA, hCsp.2.2.1 b hbA] at hm
      have hCg_fn := reg_paraFunctional_morphism_isFunction hBsp.2.1 hBsp.2.2.1.1 ha hb hCg
      have hid := ALTCAT_1.th19 hAcat.2.2 haA
      have heq_id : FUNCT_1.apply F (TARSKI.pair (ALTCAT_1.idm A a) (TARSKI.pair a a)) =
          FUNCT_1.apply (FUNCTOR0.morphMap (Concretization A hAne hAcat) a b g)
            (TARSKI.pair (ALTCAT_1.idm A a) (TARSKI.pair a a)) := by
        rw [hFg a haA (mem_ne hid) _ hid, (ALTCAT_1.idm_spec hAcat.2.2 haA).2 b hbA hgab g hg,
            hCsp.2.2.2 a b haA hbA hgab g hg]
      exact ⟨a, b, g, haA, hbA, hgab, hg, rfl, rfl, th45 hAne hAcat haA hbA hFfn hCg_fn hF hCg heq_id⟩)

/-- `YELLOW18:46` (`Th46`, Representation theorem for categories as concrete categories):
every category `A` is isomorphic to `Concretized A`. -/
theorem th46 {A : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAcat : ALTCAT_3.isCategory A) :
    FUNCTOR0.areIsomorphic A (Concretized A hAne hAcat) :=
  ⟨Concretization A hAne hAcat,
   (Concretization_spec hAne hAcat).1,
   reg_Concretization_bijective hAne hAcat,
   (Concretization_spec hAne hAcat).2.1⟩

end YELLOW18
