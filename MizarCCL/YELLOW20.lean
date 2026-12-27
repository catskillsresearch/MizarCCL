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
public import MizarCCL.YELLOW18

/-!
# YELLOW20: Miscellaneous Facts about Functors

Full 1-to-1 Lean 4 translation of Mizar MML article `YELLOW20`
("Miscellaneous Facts about Functors" by Grzegorz Bancerek).
-/

@[expose] public section

namespace YELLOW20

private theorem mem_ne {X x : TarskiSet.{u}} (hx : x ∈ X) : X ≠ (∅ : TarskiSet.{u}) :=
  fun h0 => (XBOOLE_0.empty_iff x).mp (h0 ▸ hx)

private theorem AltCatStr_ext {A B : ALTCAT_1.AltCatStr.{u}}
    (hc : A.carrier = B.carrier) (ha : A.Arrows = B.Arrows) (hcomp : A.Comp = B.Comp) :
    A = B := by
  cases A with | mk gA cA =>
  cases B with | mk gB cB =>
  cases gA; cases gB
  dsimp only at hc ha hcomp
  subst hc; subst ha; subst hcomp; rfl

private theorem prod_ne {X Y : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u}))
    (hY : Y ≠ (∅ : TarskiSet.{u})) : ZFMISC_1.product X Y ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hX
  obtain ⟨y, hy⟩ := XBOOLE_0.th7 hY
  exact mem_ne (ZFMISC_1.th87.mpr ⟨hx, hy⟩)

private theorem covariant_FunctorStr_ext {A B : ALTCAT_1.AltGraph.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    {F G : FUNCTOR0.FunctorStr A B}
    (hFcov : FUNCTOR0.isCovariant F.toBimapStr) (hGcov : FUNCTOR0.isCovariant G.toBimapStr)
    (hobj : ∀ a, a ∈ A.carrier → FUNCTOR0.objMap F.toBimapStr a = FUNCTOR0.objMap G.toBimapStr a)
    (hmor : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      ALTCAT_1.homSet A a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet A a b → FUNCTOR0.morphMap F a b f = FUNCTOR0.morphMap G a b f) :
    F = G := by
  have hom : F.ObjectMap = G.ObjectMap := by
    refine FUNCT_1.th2 F.objectMap_bif.1.1 G.objectMap_bif.1.1
      (by rw [F.objectMap_bif.2.1 (prod_ne hBne hBne), G.objectMap_bif.2.1 (prod_ne hBne hBne)])
      (fun p hp => ?_)
    rw [F.objectMap_bif.2.1 (prod_ne hBne hBne)] at hp
    obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
    rw [FUNCTOR0.th22 hAne hBne F.toBimapStr hFcov ha hb,
        FUNCTOR0.th22 hAne hBne G.toBimapStr hGcov ha hb, hobj a ha, hobj b hb]
  have hFms := (FUNCTOR0.def4 (prod_ne hBne hBne)).mp F.morphMap_untrans
  have hGms := (FUNCTOR0.def4 (prod_ne hBne hBne)).mp G.morphMap_untrans
  have hmm : F.MorphMap = G.MorphMap := by
    refine FUNCT_1.th2 hFms.1.1 hGms.1.1 (by rw [hFms.1.2, hGms.1.2]) (fun p hp => ?_)
    rw [hFms.1.2] at hp
    obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
    have hFm := hFms.2 (TARSKI.pair a b) hp
    have hGm := hGms.2 (TARSKI.pair a b) hp
    have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
    have hG_fun := FUNCT_2.functionOf_isFunction G.objectMap_bif
    have hp_domF : TARSKI.pair a b ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap B.Arrows) :=
      (FUNCTOR0.msComp_isManySortedSet (prod_ne hBne hBne) F.objectMap_bif B.arrows_mss).2.symm ▸ hp
    have hp_domG : TARSKI.pair a b ∈ RELAT_1.dom (RELAT_1.comp G.ObjectMap B.Arrows) :=
      (FUNCTOR0.msComp_isManySortedSet (prod_ne hBne hBne) G.objectMap_bif B.arrows_mss).2.symm ▸ hp
    rw [FUNCT_1.th12 hF_fun.2 B.arrows_mss.1.2 hp_domF,
        FUNCTOR0.th22 hAne hBne F.toBimapStr hFcov ha hb] at hFm
    rw [FUNCT_1.th12 hG_fun.2 B.arrows_mss.1.2 hp_domG,
        FUNCTOR0.th22 hAne hBne G.toBimapStr hGcov ha hb, ← hobj a ha, ← hobj b hb] at hGm
    change FUNCTOR0.MorphMap F a b = FUNCTOR0.MorphMap G a b
    by_cases hB0 : ALTCAT_1.homSet B (FUNCTOR0.objMap F.toBimapStr a) (FUNCTOR0.objMap F.toBimapStr b) = (∅ : TarskiSet.{u})
    · by_cases hA0 : ALTCAT_1.homSet A a b = (∅ : TarskiSet.{u})
      · unfold FUNCTOR0.MorphMap; rw [hFm.2.2 hB0, hGm.2.2 hB0]
      · have hF0 : FUNCTOR0.MorphMap F a b = (∅ : TarskiSet.{u}) :=
          XBOOLE_0.def10.mpr ⟨fun q hq => by
            have ⟨_, v, _, hv, _⟩ := (ZFMISC_1.def2 _ _ _).mp (hFm.1.2 q hq)
            exact False.elim ((XBOOLE_0.empty_iff v).mp (hB0 ▸ hv)), XBOOLE_1.th2⟩
        have hG0 : FUNCTOR0.MorphMap G a b = (∅ : TarskiSet.{u}) :=
          XBOOLE_0.def10.mpr ⟨fun q hq => by
            have ⟨_, v, _, hv, _⟩ := (ZFMISC_1.def2 _ _ _).mp (hGm.1.2 q hq)
            exact False.elim ((XBOOLE_0.empty_iff v).mp (hB0 ▸ hv)), XBOOLE_1.th2⟩
        rw [hF0, hG0]
    · have hdomF : RELAT_1.dom (FUNCTOR0.MorphMap F a b) = ALTCAT_1.homSet A a b := hFm.2.1 hB0
      have hdomG : RELAT_1.dom (FUNCTOR0.MorphMap G a b) = ALTCAT_1.homSet A a b := hGm.2.1 hB0
      refine FUNCT_1.th2 hFm.1.1 hGm.1.1 (by rw [hdomF, hdomG]) (fun f hf => ?_)
      have hfA : f ∈ ALTCAT_1.homSet A a b := hdomF ▸ hf
      exact hmor a b ha hb (mem_ne hfA) f hfA
  cases F with | mk bF mF _ =>
  cases G with | mk bG mG _ =>
  cases bF; cases bG
  dsimp only at hom hmm
  subst hom; subst hmm; rfl

/-! ## Section 1: Reverse Functors (`Th1`–`Th9`) -/

/-- `YELLOW20:1` (`Th1`) — for a feasible reflexive coreflexive bijective `F : A → B`,
`F.a = b ↔ F".b = a`. -/
theorem th1 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (_hAt : ALTCAT_1.isTransitive A.toAltGraph) (_hAu : ALTCAT_1.isWithUnits A)
    (_hBt : ALTCAT_1.isTransitive B.toAltGraph) (_hBu : ALTCAT_1.isWithUnits B)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (hFfeas : FUNCTOR0.isFeasible F.toBimapStr)
    (hFref : FUNCTOR0.isReflexive F.toBimapStr)
    (hFcoref : FUNCTOR0.isCoreflexive F.toBimapStr)
    (hFbij : FUNCTOR0.isBijective F)
    {a b : TarskiSet.{u}} (ha : a ∈ A.carrier) (hb : b ∈ B.carrier) :
    FUNCTOR0.objMap F.toBimapStr a = b ↔
      FUNCTOR0.objMap (FUNCTOR0.invFunctor hAne hBne F hFbij).toBimapStr b = a := by
  have hGfeas : FUNCTOR0.isFeasible (FUNCTOR0.invFunctor hAne hBne F hFbij).toBimapStr :=
    (FUNCTOR0.th35 hAne hBne F hFfeas hFbij).2
  have hGref : FUNCTOR0.isReflexive (FUNCTOR0.invFunctor hAne hBne F hFbij).toBimapStr :=
    FUNCTOR0.th36 hAne hBne F hFref hFcoref hFbij
  constructor
  · intro hab
    have hcomp := FUNCTOR1.th19 hAne hBne F hFfeas hFbij
    have h1 : a = FUNCTOR0.objMap (FUNCTOR0.compFunctor hAne hBne hAne
        (FUNCTOR0.invFunctor hAne hBne F hFbij) F hFfeas).toBimapStr a := by
      rw [hcomp]; exact (FUNCTOR0.th29 ha).symm
    rw [FUNCTOR0.th33 hAne hBne hAne (FUNCTOR0.invFunctor hAne hBne F hFbij) F hFfeas hFref ha, hab] at h1
    exact h1.symm
  · intro hba
    have hcomp := FUNCTOR1.th18 hAne hBne F hFbij (FUNCTOR0.invFunctor hAne hBne F hFbij) hGfeas rfl
    have h1 : b = FUNCTOR0.objMap (FUNCTOR0.compFunctor hBne hAne hBne
        F (FUNCTOR0.invFunctor hAne hBne F hFbij) hGfeas).toBimapStr b := by
      rw [hcomp]; exact (FUNCTOR0.th29 hb).symm
    rw [FUNCTOR0.th33 hBne hAne hBne F (FUNCTOR0.invFunctor hAne hBne F hFbij) hGfeas hGref hb, hba] at h1
    exact h1.symm

/-- `YELLOW20:2` (`Th2`) — for bijective Covariant feasible `F : A → B` and `G = F"`,
`F.f = g ↔ G.g = f`. -/
theorem th2 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAt : ALTCAT_1.isTransitive A.toAltGraph) (hAu : ALTCAT_1.isWithUnits A)
    (hBt : ALTCAT_1.isTransitive B.toAltGraph) (hBu : ALTCAT_1.isWithUnits B)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (hFcov : FUNCTOR0.isCovariant F.toBimapStr) (hFfeas : FUNCTOR0.isFeasible F.toBimapStr)
    (G : FUNCTOR0.FunctorStr B.toAltGraph A.toAltGraph)
    (hGcov : FUNCTOR0.isCovariant G.toBimapStr) (hGfeas : FUNCTOR0.isFeasible G.toBimapStr)
    (hFbij : FUNCTOR0.isBijective F) (hGeq : G = FUNCTOR0.invFunctor hAne hBne F hFbij)
    {a1 a2 f g : TarskiSet.{u}} (ha1 : a1 ∈ A.carrier) (ha2 : a2 ∈ A.carrier)
    (_h12 : ALTCAT_1.homSet A.toAltGraph a1 a2 ≠ (∅ : TarskiSet.{u}))
    (hf : f ∈ ALTCAT_1.homSet A.toAltGraph a1 a2)
    (hg : g ∈ ALTCAT_1.homSet B.toAltGraph
      (FUNCTOR0.objMap F.toBimapStr a1) (FUNCTOR0.objMap F.toBimapStr a2)) :
    FUNCTOR0.morphMap F a1 a2 f = g ↔
      FUNCTOR0.morphMap G (FUNCTOR0.objMap F.toBimapStr a1) (FUNCTOR0.objMap F.toBimapStr a2) g = f := by
  have hFref := FUNCTOR0.Covariant_isReflexive hBne F.toBimapStr hFcov
  have hFcoref := FUNCTOR0.th44 F.toBimapStr hFcov hFbij.2.2
  have hFa1 : FUNCTOR0.objMap F.toBimapStr a1 ∈ B.carrier := FUNCTOR0.objMap_mem hBne F.toBimapStr ha1
  have hFa2 : FUNCTOR0.objMap F.toBimapStr a2 ∈ B.carrier := FUNCTOR0.objMap_mem hBne F.toBimapStr ha2
  have hF12 : ALTCAT_1.homSet B.toAltGraph (FUNCTOR0.objMap F.toBimapStr a1) (FUNCTOR0.objMap F.toBimapStr a2) ≠
      (∅ : TarskiSet.{u}) := mem_ne hg
  have hGa1 : FUNCTOR0.objMap G.toBimapStr (FUNCTOR0.objMap F.toBimapStr a1) = a1 := by
    rw [hGeq]; exact (th1 hAne hBne hAt hAu hBt hBu F hFfeas hFref hFcoref hFbij ha1 hFa1).mp rfl
  have hGa2 : FUNCTOR0.objMap G.toBimapStr (FUNCTOR0.objMap F.toBimapStr a2) = a2 := by
    rw [hGeq]; exact (th1 hAne hBne hAt hAu hBt hBu F hFfeas hFref hFcoref hFbij ha2 hFa2).mp rfl
  constructor
  · intro hfg
    have hGF : FUNCTOR0.compFunctor hAne hBne hAne G F hFfeas = FUNCTOR0.idFunctor A.toAltGraph := by
      rw [hGeq]; exact FUNCTOR1.th19 hAne hBne F hFfeas hFbij
    have h1 : f = FUNCTOR0.morphMap (FUNCTOR0.compFunctor hAne hBne hAne G F hFfeas) a1 a2 f :=
      (FUNCTOR0.th31 _ hGF ha1 ha2 hf).symm
    rw [FUNCTOR3.th6 hAne hBne hAne hFfeas hFcov hGfeas ha1 ha2 hf, hfg] at h1
    exact h1.symm
  · intro hgf
    have hFG : FUNCTOR0.compFunctor hBne hAne hBne F G hGfeas = FUNCTOR0.idFunctor B.toAltGraph :=
      FUNCTOR1.th18 hAne hBne F hFbij G hGfeas hGeq
    have h1 : g = FUNCTOR0.morphMap (FUNCTOR0.compFunctor hBne hAne hBne F G hGfeas)
        (FUNCTOR0.objMap F.toBimapStr a1) (FUNCTOR0.objMap F.toBimapStr a2) g :=
      (FUNCTOR0.th31 _ hFG hFa1 hFa2 hg).symm
    rw [FUNCTOR3.th6 hBne hAne hBne hGfeas hGcov hFfeas hFa1 hFa2 hg,
        hGa1, hGa2, hgf] at h1
    exact h1.symm

/-- `YELLOW20:3` (`Th3`) — for bijective Contravariant feasible `F : A → B` and `G = F"`,
`F.f = g ↔ G.g = f`. -/
theorem th3 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAt : ALTCAT_1.isTransitive A.toAltGraph) (hAu : ALTCAT_1.isWithUnits A)
    (hBt : ALTCAT_1.isTransitive B.toAltGraph) (hBu : ALTCAT_1.isWithUnits B)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (hFcon : FUNCTOR0.isContravariant F.toBimapStr) (hFfeas : FUNCTOR0.isFeasible F.toBimapStr)
    (G : FUNCTOR0.FunctorStr B.toAltGraph A.toAltGraph)
    (hGcon : FUNCTOR0.isContravariant G.toBimapStr) (hGfeas : FUNCTOR0.isFeasible G.toBimapStr)
    (hFbij : FUNCTOR0.isBijective F) (hGeq : G = FUNCTOR0.invFunctor hAne hBne F hFbij)
    {a1 a2 f g : TarskiSet.{u}} (ha1 : a1 ∈ A.carrier) (ha2 : a2 ∈ A.carrier)
    (_h12 : ALTCAT_1.homSet A.toAltGraph a1 a2 ≠ (∅ : TarskiSet.{u}))
    (hf : f ∈ ALTCAT_1.homSet A.toAltGraph a1 a2)
    (hg : g ∈ ALTCAT_1.homSet B.toAltGraph
      (FUNCTOR0.objMap F.toBimapStr a2) (FUNCTOR0.objMap F.toBimapStr a1)) :
    FUNCTOR0.morphMap F a1 a2 f = g ↔
      FUNCTOR0.morphMap G (FUNCTOR0.objMap F.toBimapStr a2) (FUNCTOR0.objMap F.toBimapStr a1) g = f := by
  have hFref := FUNCTOR0.Contravariant_isReflexive hBne F.toBimapStr hFcon
  have hFcoref := FUNCTOR0.th45 F.toBimapStr hFcon hFbij.2.2
  have hFa1 : FUNCTOR0.objMap F.toBimapStr a1 ∈ B.carrier := FUNCTOR0.objMap_mem hBne F.toBimapStr ha1
  have hFa2 : FUNCTOR0.objMap F.toBimapStr a2 ∈ B.carrier := FUNCTOR0.objMap_mem hBne F.toBimapStr ha2
  have hF21 : ALTCAT_1.homSet B.toAltGraph (FUNCTOR0.objMap F.toBimapStr a2) (FUNCTOR0.objMap F.toBimapStr a1) ≠
      (∅ : TarskiSet.{u}) := mem_ne hg
  have hGa1 : FUNCTOR0.objMap G.toBimapStr (FUNCTOR0.objMap F.toBimapStr a1) = a1 := by
    rw [hGeq]; exact (th1 hAne hBne hAt hAu hBt hBu F hFfeas hFref hFcoref hFbij ha1 hFa1).mp rfl
  have hGa2 : FUNCTOR0.objMap G.toBimapStr (FUNCTOR0.objMap F.toBimapStr a2) = a2 := by
    rw [hGeq]; exact (th1 hAne hBne hAt hAu hBt hBu F hFfeas hFref hFcoref hFbij ha2 hFa2).mp rfl
  constructor
  · intro hfg
    have hGF : FUNCTOR0.compFunctor hAne hBne hAne G F hFfeas = FUNCTOR0.idFunctor A.toAltGraph := by
      rw [hGeq]; exact FUNCTOR1.th19 hAne hBne F hFfeas hFbij
    have h1 : f = FUNCTOR0.morphMap (FUNCTOR0.compFunctor hAne hBne hAne G F hFfeas) a1 a2 f :=
      (FUNCTOR0.th31 _ hGF ha1 ha2 hf).symm
    rw [FUNCTOR3.th7 hAne hBne hAne hFfeas hFcon hGfeas ha1 ha2 hf, hfg] at h1
    exact h1.symm
  · intro hgf
    have hFG : FUNCTOR0.compFunctor hBne hAne hBne F G hGfeas = FUNCTOR0.idFunctor B.toAltGraph :=
      FUNCTOR1.th18 hAne hBne F hFbij G hGfeas hGeq
    have h1 : g = FUNCTOR0.morphMap (FUNCTOR0.compFunctor hBne hAne hBne F G hGfeas)
        (FUNCTOR0.objMap F.toBimapStr a2) (FUNCTOR0.objMap F.toBimapStr a1) g :=
      (FUNCTOR0.th31 _ hFG hFa2 hFa1 hg).symm
    rw [FUNCTOR3.th7 hBne hAne hBne hGfeas hGcon hFfeas hFa2 hFa1 hg,
        hGa1, hGa2, hgf] at h1
    exact h1.symm

/-- `YELLOW20:4` (`Th4`) — if `F` is bijective and `F * G = id B`, then `G = F"`. -/
theorem th4 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (_hAcat : ALTCAT_3.isCategory A) (_hBcat : ALTCAT_3.isCategory B)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (hFfun : FUNCTOR0.isFunctor F) (hFbij : FUNCTOR0.isBijective F)
    (G : FUNCTOR0.FunctorStr B.toAltGraph A.toAltGraph)
    (hGfun : FUNCTOR0.isFunctor G)
    (hFG : FUNCTOR0.compFunctor hBne hAne hBne F G hGfun.1 = FUNCTOR0.idFunctor B.toAltGraph) :
    G = FUNCTOR0.invFunctor hAne hBne F hFbij := by
  let FF := FUNCTOR0.invFunctor hAne hBne F hFbij
  have hFFfeas : FUNCTOR0.isFeasible FF.toBimapStr := (FUNCTOR0.th35 hAne hBne F hFfun.1 hFbij).2
  have hFFF : FUNCTOR0.compFunctor hAne hBne hAne FF F hFfun.1 = FUNCTOR0.idFunctor A.toAltGraph :=
    FUNCTOR1.th19 hAne hBne F hFfun.1 hFbij
  have h1 : FUNCTOR0.compFunctor hBne hAne hAne (FUNCTOR0.idFunctor A.toAltGraph) G hGfun.1 =
      FUNCTOR0.compFunctor hBne hBne hAne FF (FUNCTOR0.idFunctor B.toAltGraph)
        (FUNCTOR0.idFunctor_feasible_Covariant B.toAltGraph).1 := by
    calc FUNCTOR0.compFunctor hBne hAne hAne (FUNCTOR0.idFunctor A.toAltGraph) G hGfun.1
        = FUNCTOR0.compFunctor hBne hAne hAne
            (FUNCTOR0.compFunctor hAne hBne hAne FF F hFfun.1) G hGfun.1 := by rw [hFFF]
      _ = FUNCTOR0.compFunctor hBne hBne hAne FF
            (FUNCTOR0.compFunctor hBne hAne hBne F G hGfun.1)
            (FUNCTOR0.compFunctor_feasible hBne hAne hBne F G hGfun.1 hFfun.1) := by
          exact FUNCTOR0.th32 hBne hAne hBne hAne FF F G hGfun.1 hFfun.1
      _ = FUNCTOR0.compFunctor hBne hBne hAne FF (FUNCTOR0.idFunctor B.toAltGraph)
            (FUNCTOR0.idFunctor_feasible_Covariant B.toAltGraph).1 := by
          congr 1
  rw [FUNCTOR3.th4 hBne hAne G hGfun.1, FUNCTOR3.th5 hBne hAne FF] at h1
  exact h1

/-- `YELLOW20:5` (`Th5`) — if `F` is bijective and `G * F = id A`, then `G = F"`. -/
theorem th5 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (_hAcat : ALTCAT_3.isCategory A) (_hBcat : ALTCAT_3.isCategory B)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (hFfun : FUNCTOR0.isFunctor F) (hFbij : FUNCTOR0.isBijective F)
    (G : FUNCTOR0.FunctorStr B.toAltGraph A.toAltGraph)
    (_hGfun : FUNCTOR0.isFunctor G)
    (hGF : FUNCTOR0.compFunctor hAne hBne hAne G F hFfun.1 = FUNCTOR0.idFunctor A.toAltGraph) :
    G = FUNCTOR0.invFunctor hAne hBne F hFbij := by
  let FF := FUNCTOR0.invFunctor hAne hBne F hFbij
  have hFFfeas : FUNCTOR0.isFeasible FF.toBimapStr := (FUNCTOR0.th35 hAne hBne F hFfun.1 hFbij).2
  have hFFF : FUNCTOR0.compFunctor hBne hAne hBne F FF hFFfeas = FUNCTOR0.idFunctor B.toAltGraph :=
    FUNCTOR1.th18 hAne hBne F hFbij FF hFFfeas rfl
  have h1 : FUNCTOR0.compFunctor hBne hAne hAne (FUNCTOR0.idFunctor A.toAltGraph) FF hFFfeas =
      FUNCTOR0.compFunctor hBne hBne hAne G (FUNCTOR0.idFunctor B.toAltGraph)
        (FUNCTOR0.idFunctor_feasible_Covariant B.toAltGraph).1 := by
    calc FUNCTOR0.compFunctor hBne hAne hAne (FUNCTOR0.idFunctor A.toAltGraph) FF hFFfeas
        = FUNCTOR0.compFunctor hBne hAne hAne
            (FUNCTOR0.compFunctor hAne hBne hAne G F hFfun.1) FF hFFfeas := by rw [hGF]
      _ = FUNCTOR0.compFunctor hBne hBne hAne G
            (FUNCTOR0.compFunctor hBne hAne hBne F FF hFFfeas)
            (FUNCTOR0.compFunctor_feasible hBne hAne hBne F FF hFFfeas hFfun.1) := by
          exact FUNCTOR0.th32 hBne hAne hBne hAne G F FF hFFfeas hFfun.1
      _ = FUNCTOR0.compFunctor hBne hBne hAne G (FUNCTOR0.idFunctor B.toAltGraph)
            (FUNCTOR0.idFunctor_feasible_Covariant B.toAltGraph).1 := by
          congr 1
  rw [FUNCTOR3.th4 hBne hAne FF hFFfeas, FUNCTOR3.th5 hBne hAne G] at h1
  exact h1.symm

/-- `YELLOW20:6` (`Th6`) — covariant right-inverse pointwise implies `G = F"`. -/
theorem th6 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (hFfun : FUNCTOR0.isFunctor F) (hFcov : FUNCTOR0.isCovariantFunctor F)
    (hFbij : FUNCTOR0.isBijective F)
    (G : FUNCTOR0.FunctorStr B.toAltGraph A.toAltGraph)
    (hGfun : FUNCTOR0.isFunctor G) (hGcov : FUNCTOR0.isCovariantFunctor G)
    (hobj : ∀ b, b ∈ B.carrier → FUNCTOR0.objMap F.toBimapStr (FUNCTOR0.objMap G.toBimapStr b) = b)
    (hmor : ∀ a b, a ∈ B.carrier → b ∈ B.carrier →
      ALTCAT_1.homSet B.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet B.toAltGraph a b →
        FUNCTOR0.morphMap F (FUNCTOR0.objMap G.toBimapStr a) (FUNCTOR0.objMap G.toBimapStr b)
          (FUNCTOR0.morphMap G a b f) = f) :
    G = FUNCTOR0.invFunctor hAne hBne F hFbij := by
  have hFG : FUNCTOR0.compFunctor hBne hAne hBne F G hGfun.1 = FUNCTOR0.idFunctor B.toAltGraph := by
    have hGref : FUNCTOR0.isReflexive G.toBimapStr := FUNCTOR0.Covariant_isReflexive hAne G.toBimapStr hGcov.1
    exact covariant_FunctorStr_ext hBne hBne
      (FUNCTOR0.compFunctor_Cov_Cov hBne hAne hBne F G hGfun.1 hGcov.1 hFcov.1)
      (FUNCTOR0.idFunctor_feasible_Covariant B.toAltGraph).2
      (fun b hb => by
        rw [FUNCTOR0.th33 hBne hAne hBne F G hGfun.1 hGref hb, hobj b hb, FUNCTOR0.th29 hb])
      (fun a b ha hb hab f hf => by
        rw [FUNCTOR3.th6 hBne hAne hBne hGfun.1 hGcov.1 hFfun.1 ha hb hf,
            hmor a b ha hb hab f hf, FUNCTOR0.th30 ha hb hf])
  exact th4 hAne hBne hAcat hBcat F hFfun hFbij G hGfun hFG

/-- `YELLOW20:7` (`Th7`) — contravariant right-inverse pointwise implies `G = F"`. -/
theorem th7 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (hFfun : FUNCTOR0.isFunctor F) (hFcon : FUNCTOR0.isContravariantFunctor F)
    (hFbij : FUNCTOR0.isBijective F)
    (G : FUNCTOR0.FunctorStr B.toAltGraph A.toAltGraph)
    (hGfun : FUNCTOR0.isFunctor G) (hGcon : FUNCTOR0.isContravariantFunctor G)
    (hobj : ∀ b, b ∈ B.carrier → FUNCTOR0.objMap F.toBimapStr (FUNCTOR0.objMap G.toBimapStr b) = b)
    (hmor : ∀ a b, a ∈ B.carrier → b ∈ B.carrier →
      ALTCAT_1.homSet B.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet B.toAltGraph a b →
        FUNCTOR0.morphMap F (FUNCTOR0.objMap G.toBimapStr b) (FUNCTOR0.objMap G.toBimapStr a)
          (FUNCTOR0.morphMap G a b f) = f) :
    G = FUNCTOR0.invFunctor hAne hBne F hFbij := by
  have hFG : FUNCTOR0.compFunctor hBne hAne hBne F G hGfun.1 = FUNCTOR0.idFunctor B.toAltGraph := by
    have hGref : FUNCTOR0.isReflexive G.toBimapStr := FUNCTOR0.Contravariant_isReflexive hAne G.toBimapStr hGcon.1
    exact covariant_FunctorStr_ext hBne hBne
      (FUNCTOR0.compFunctor_Contra_Contra hBne hAne hBne F G hGfun.1 hGcon.1 hFcon.1)
      (FUNCTOR0.idFunctor_feasible_Covariant B.toAltGraph).2
      (fun b hb => by
        rw [FUNCTOR0.th33 hBne hAne hBne F G hGfun.1 hGref hb, hobj b hb, FUNCTOR0.th29 hb])
      (fun a b ha hb hab f hf => by
        rw [FUNCTOR3.th7 hBne hAne hBne hGfun.1 hGcon.1 hFfun.1 ha hb hf,
            hmor a b ha hb hab f hf, FUNCTOR0.th30 ha hb hf])
  exact th4 hAne hBne hAcat hBcat F hFfun hFbij G hGfun hFG

/-- `YELLOW20:8` (`Th8`) — covariant left-inverse pointwise implies `G = F"`. -/
theorem th8 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (hFfun : FUNCTOR0.isFunctor F) (hFcov : FUNCTOR0.isCovariantFunctor F)
    (hFbij : FUNCTOR0.isBijective F)
    (G : FUNCTOR0.FunctorStr B.toAltGraph A.toAltGraph)
    (hGfun : FUNCTOR0.isFunctor G) (hGcov : FUNCTOR0.isCovariantFunctor G)
    (hobj : ∀ a, a ∈ A.carrier → FUNCTOR0.objMap G.toBimapStr (FUNCTOR0.objMap F.toBimapStr a) = a)
    (hmor : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b →
        FUNCTOR0.morphMap G (FUNCTOR0.objMap F.toBimapStr a) (FUNCTOR0.objMap F.toBimapStr b)
          (FUNCTOR0.morphMap F a b f) = f) :
    G = FUNCTOR0.invFunctor hAne hBne F hFbij := by
  have hGF : FUNCTOR0.compFunctor hAne hBne hAne G F hFfun.1 = FUNCTOR0.idFunctor A.toAltGraph := by
    have hFref : FUNCTOR0.isReflexive F.toBimapStr := FUNCTOR0.Covariant_isReflexive hBne F.toBimapStr hFcov.1
    exact covariant_FunctorStr_ext hAne hAne
      (FUNCTOR0.compFunctor_Cov_Cov hAne hBne hAne G F hFfun.1 hFcov.1 hGcov.1)
      (FUNCTOR0.idFunctor_feasible_Covariant A.toAltGraph).2
      (fun a ha => by
        rw [FUNCTOR0.th33 hAne hBne hAne G F hFfun.1 hFref ha, hobj a ha, FUNCTOR0.th29 ha])
      (fun a b ha hb hab f hf => by
        rw [FUNCTOR3.th6 hAne hBne hAne hFfun.1 hFcov.1 hGfun.1 ha hb hf,
            hmor a b ha hb hab f hf, FUNCTOR0.th30 ha hb hf])
  exact th5 hAne hBne hAcat hBcat F hFfun hFbij G hGfun hGF

/-- `YELLOW20:9` (`Th9`) — contravariant left-inverse pointwise implies `G = F"`. -/
theorem th9 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (hFfun : FUNCTOR0.isFunctor F) (hFcon : FUNCTOR0.isContravariantFunctor F)
    (hFbij : FUNCTOR0.isBijective F)
    (G : FUNCTOR0.FunctorStr B.toAltGraph A.toAltGraph)
    (hGfun : FUNCTOR0.isFunctor G) (hGcon : FUNCTOR0.isContravariantFunctor G)
    (hobj : ∀ a, a ∈ A.carrier → FUNCTOR0.objMap G.toBimapStr (FUNCTOR0.objMap F.toBimapStr a) = a)
    (hmor : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b →
        FUNCTOR0.morphMap G (FUNCTOR0.objMap F.toBimapStr b) (FUNCTOR0.objMap F.toBimapStr a)
          (FUNCTOR0.morphMap F a b f) = f) :
    G = FUNCTOR0.invFunctor hAne hBne F hFbij := by
  have hGF : FUNCTOR0.compFunctor hAne hBne hAne G F hFfun.1 = FUNCTOR0.idFunctor A.toAltGraph := by
    have hFref : FUNCTOR0.isReflexive F.toBimapStr := FUNCTOR0.Contravariant_isReflexive hBne F.toBimapStr hFcon.1
    exact covariant_FunctorStr_ext hAne hAne
      (FUNCTOR0.compFunctor_Contra_Contra hAne hBne hAne G F hFfun.1 hFcon.1 hGcon.1)
      (FUNCTOR0.idFunctor_feasible_Covariant A.toAltGraph).2
      (fun a ha => by
        rw [FUNCTOR0.th33 hAne hBne hAne G F hFfun.1 hFref ha, hobj a ha, FUNCTOR0.th29 ha])
      (fun a b ha hb hab f hf => by
        rw [FUNCTOR3.th7 hAne hBne hAne hFfun.1 hFcon.1 hGfun.1 ha hb hf,
            hmor a b ha hb hab f hf, FUNCTOR0.th30 ha hb hf])
  exact th5 hAne hBne hAcat hBcat F hFfun hFbij G hGfun hGF

/-! ## Section 2: Intersection of Categories (`Def1`–`Def3`, `Th10`–`Th25`) -/

/-- `YELLOW20:def 1` — `A, B have_the_same_composition`. -/
def haveTheSameComposition (A B : ALTCAT_1.AltCatStr.{u}) : Prop :=
  ∀ a1 a2 a3 : TarskiSet.{u},
    PARTFUN1.tolerates
      (FUNCT_1.apply A.Comp (XTUPLE_0.triple a1 a2 a3))
      (FUNCT_1.apply B.Comp (XTUPLE_0.triple a1 a2 a3))

/-- Symmetry of `haveTheSameComposition`. -/
theorem haveTheSameComposition_symm {A B : ALTCAT_1.AltCatStr.{u}}
    (h : haveTheSameComposition A B) : haveTheSameComposition B A :=
  fun a1 a2 a3 => PARTFUN1.tolerates_symm (h a1 a2 a3)

/-- `YELLOW20:10` (`Th10`) — characterization of `have_the_same_composition` on domains. -/
theorem th10 (A B : ALTCAT_1.AltCatStr.{u}) :
    haveTheSameComposition A B ↔
      ∀ a1 a2 a3 x : TarskiSet.{u},
        x ∈ RELAT_1.dom (FUNCT_1.apply A.Comp (XTUPLE_0.triple a1 a2 a3)) →
        x ∈ RELAT_1.dom (FUNCT_1.apply B.Comp (XTUPLE_0.triple a1 a2 a3)) →
        FUNCT_1.apply (FUNCT_1.apply A.Comp (XTUPLE_0.triple a1 a2 a3)) x =
          FUNCT_1.apply (FUNCT_1.apply B.Comp (XTUPLE_0.triple a1 a2 a3)) x := by
  constructor
  · intro h a1 a2 a3 x hxA hxB
    exact h a1 a2 a3 x ((XBOOLE_0.def4 _ _ _).mpr ⟨hxA, hxB⟩)
  · intro h a1 a2 a3 x hx
    have ⟨hxA, hxB⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    exact h a1 a2 a3 x hxA hxB

/-- `YELLOW20:11` (`Th11`) — characterization of `have_the_same_composition` for transitive
non-empty `AltCatStr`s via morphism composition. -/
theorem th11 {A B : ALTCAT_1.AltCatStr.{u}}
    (_hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAt : ALTCAT_1.isTransitive A.toAltGraph)
    (_hBne : B.carrier ≠ (∅ : TarskiSet.{u})) (hBt : ALTCAT_1.isTransitive B.toAltGraph) :
    haveTheSameComposition A B ↔
      ∀ a1 a2 a3 : TarskiSet.{u}, a1 ∈ A.carrier → a2 ∈ A.carrier → a3 ∈ A.carrier →
        ALTCAT_1.homSet A.toAltGraph a1 a2 ≠ (∅ : TarskiSet.{u}) →
        ALTCAT_1.homSet A.toAltGraph a2 a3 ≠ (∅ : TarskiSet.{u}) →
        a1 ∈ B.carrier → a2 ∈ B.carrier → a3 ∈ B.carrier →
        ALTCAT_1.homSet B.toAltGraph a1 a2 ≠ (∅ : TarskiSet.{u}) →
        ALTCAT_1.homSet B.toAltGraph a2 a3 ≠ (∅ : TarskiSet.{u}) →
        ∀ f1 f2 : TarskiSet.{u},
          f1 ∈ ALTCAT_1.homSet A.toAltGraph a1 a2 → f1 ∈ ALTCAT_1.homSet B.toAltGraph a1 a2 →
          f2 ∈ ALTCAT_1.homSet A.toAltGraph a2 a3 → f2 ∈ ALTCAT_1.homSet B.toAltGraph a2 a3 →
          ALTCAT_1.comp A a1 a2 a3 f2 f1 = ALTCAT_1.comp B a1 a2 a3 f2 f1 := by
  rw [th10]
  constructor
  · intro h a1 a2 a3 ha1 ha2 ha3 hA12 hA23 hb1 hb2 hb3 hB12 hB23 f1 f2 hf1A hf1B hf2A hf2B
    have hA13 : ALTCAT_1.homSet A.toAltGraph a1 a3 ≠ (∅ : TarskiSet.{u}) :=
      hAt a1 a2 a3 ha1 ha2 ha3 hA12 hA23
    have hB13 : ALTCAT_1.homSet B.toAltGraph a1 a3 ≠ (∅ : TarskiSet.{u}) :=
      hBt a1 a2 a3 hb1 hb2 hb3 hB12 hB23
    have htA : XTUPLE_0.triple a1 a2 a3 ∈ ZFMISC_1.product3 A.carrier A.carrier A.carrier :=
      ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨ha1, ha2⟩, ha3⟩
    have htB : XTUPLE_0.triple a1 a2 a3 ∈ ZFMISC_1.product3 B.carrier B.carrier B.carrier :=
      ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hb1, hb2⟩, hb3⟩
    have hfnA := A.comp_bin.2 _ htA
    have hfnB := B.comp_bin.2 _ htB
    have hdomA : RELAT_1.dom (FUNCT_1.apply A.Comp (XTUPLE_0.triple a1 a2 a3)) =
        ZFMISC_1.product (ALTCAT_1.homSet A.toAltGraph a2 a3) (ALTCAT_1.homSet A.toAltGraph a1 a2) := by
      have hbr1 := (ALTCAT_1.brace1_spec (I := A.carrier) (G := A.Arrows)).2 a1 a2 a3 ha1 ha2 ha3
      have hbr2 := (ALTCAT_1.brace2_spec (I := A.carrier) (G := A.Arrows) (H := A.Arrows)).2 a1 a2 a3 ha1 ha2 ha3
      rw [hbr1, hbr2] at hfnA
      exact hfnA.2.1 hA13
    have hdomB : RELAT_1.dom (FUNCT_1.apply B.Comp (XTUPLE_0.triple a1 a2 a3)) =
        ZFMISC_1.product (ALTCAT_1.homSet B.toAltGraph a2 a3) (ALTCAT_1.homSet B.toAltGraph a1 a2) := by
      have hbr1 := (ALTCAT_1.brace1_spec (I := B.carrier) (G := B.Arrows)).2 a1 a2 a3 hb1 hb2 hb3
      have hbr2 := (ALTCAT_1.brace2_spec (I := B.carrier) (G := B.Arrows) (H := B.Arrows)).2 a1 a2 a3 hb1 hb2 hb3
      rw [hbr1, hbr2] at hfnB
      exact hfnB.2.1 hB13
    have hxA : TARSKI.pair f2 f1 ∈ RELAT_1.dom (FUNCT_1.apply A.Comp (XTUPLE_0.triple a1 a2 a3)) :=
      hdomA.symm ▸ ZFMISC_1.th87.mpr ⟨hf2A, hf1A⟩
    have hxB : TARSKI.pair f2 f1 ∈ RELAT_1.dom (FUNCT_1.apply B.Comp (XTUPLE_0.triple a1 a2 a3)) :=
      hdomB.symm ▸ ZFMISC_1.th87.mpr ⟨hf2B, hf1B⟩
    exact h a1 a2 a3 (TARSKI.pair f2 f1) hxA hxB
  · intro h a1 a2 a3 x hxA hxB
    have hmemA : XTUPLE_0.triple a1 a2 a3 ∈ RELAT_1.dom A.Comp :=
      Classical.byContradiction fun hnot => by
        rw [FUNCT_1.apply_of_not_mem hnot, RELAT_1.th38.1] at hxA
        exact (XBOOLE_0.empty_iff x).mp hxA
    have hmemB : XTUPLE_0.triple a1 a2 a3 ∈ RELAT_1.dom B.Comp :=
      Classical.byContradiction fun hnot => by
        rw [FUNCT_1.apply_of_not_mem hnot, RELAT_1.th38.1] at hxB
        exact (XBOOLE_0.empty_iff x).mp hxB
    have htA : XTUPLE_0.triple a1 a2 a3 ∈ ZFMISC_1.product3 A.carrier A.carrier A.carrier :=
      A.comp_bin.1.2 ▸ hmemA
    have htB : XTUPLE_0.triple a1 a2 a3 ∈ ZFMISC_1.product3 B.carrier B.carrier B.carrier :=
      B.comp_bin.1.2 ▸ hmemB
    have ⟨hA12p, ha3⟩ := ZFMISC_1.th87.mp htA
    have ⟨ha1, ha2⟩ := ZFMISC_1.th87.mp hA12p
    have ⟨hB12p, hb3⟩ := ZFMISC_1.th87.mp htB
    have ⟨hb1, hb2⟩ := ZFMISC_1.th87.mp hB12p
    have hfnA := A.comp_bin.2 _ htA
    have hfnB := B.comp_bin.2 _ htB
    have hbr2A := (ALTCAT_1.brace2_spec (I := A.carrier) (G := A.Arrows) (H := A.Arrows)).2 a1 a2 a3 ha1 ha2 ha3
    have hbr2B := (ALTCAT_1.brace2_spec (I := B.carrier) (G := B.Arrows) (H := B.Arrows)).2 a1 a2 a3 hb1 hb2 hb3
    have hsubA : RELAT_1.dom (FUNCT_1.apply A.Comp (XTUPLE_0.triple a1 a2 a3)) ⊆
        ZFMISC_1.product (ALTCAT_1.homSet A.toAltGraph a2 a3) (ALTCAT_1.homSet A.toAltGraph a1 a2) := by
      unfold ALTCAT_1.homSet; rw [← hbr2A]; exact FUNCT_2.functionOf_dom_sub hfnA
    have hsubB : RELAT_1.dom (FUNCT_1.apply B.Comp (XTUPLE_0.triple a1 a2 a3)) ⊆
        ZFMISC_1.product (ALTCAT_1.homSet B.toAltGraph a2 a3) (ALTCAT_1.homSet B.toAltGraph a1 a2) := by
      unfold ALTCAT_1.homSet; rw [← hbr2B]; exact FUNCT_2.functionOf_dom_sub hfnB
    have hxAp := hsubA x hxA
    have hxBp := hsubB x hxB
    obtain ⟨f2, f1, hf2A, hf1A, hxeq⟩ := (ZFMISC_1.def2 _ _ _).mp hxAp
    subst hxeq
    have ⟨hf2B, hf1B⟩ := ZFMISC_1.th87.mp hxBp
    exact h a1 a2 a3 ha1 ha2 ha3 (mem_ne hf1A) (mem_ne hf2A) hb1 hb2 hb3 (mem_ne hf1B) (mem_ne hf2B)
      f1 f2 hf1A hf1B hf2A hf2B

/-- `YELLOW20:12` (`Th12`) — any two para-functional semi-functional categories have the same
composition. -/
theorem th12 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAcat : ALTCAT_3.isCategory A)
    (hApf : YELLOW18.isParaFunctional A) (hAsf : ALTCAT_1.isSemiFunctional A)
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u})) (hBcat : ALTCAT_3.isCategory B)
    (hBpf : YELLOW18.isParaFunctional B) (hBsf : ALTCAT_1.isSemiFunctional B) :
    haveTheSameComposition A B := by
  rw [th11 hAne hAcat.1 hBne hBcat.1]
  intro a1 a2 a3 ha1 ha2 ha3 hA12 hA23 hb1 hb2 hb3 hB12 hB23 f1 f2 hf1A hf1B hf2A hf2B
  have h1 := hAsf a1 a2 a3 ha1 ha2 ha3 hA12 hA23 (hAcat.1 a1 a2 a3 ha1 ha2 ha3 hA12 hA23)
    f1 f2 f1 f2 hf1A hf2A
    (YELLOW18.reg_paraFunctional_morphism_isFunction hAcat hApf ha1 ha2 hf1A)
    (YELLOW18.reg_paraFunctional_morphism_isFunction hAcat hApf ha2 ha3 hf2A) rfl rfl
  have h2 := hBsf a1 a2 a3 hb1 hb2 hb3 hB12 hB23 (hBcat.1 a1 a2 a3 hb1 hb2 hb3 hB12 hB23)
    f1 f2 f1 f2 hf1B hf2B
    (YELLOW18.reg_paraFunctional_morphism_isFunction hBcat hBpf hb1 hb2 hf1B)
    (YELLOW18.reg_paraFunctional_morphism_isFunction hBcat hBpf hb2 hb3 hf2B) rfl rfl
  exact h1.trans h2.symm

/-- `YELLOW20:def 2` — pointwise intersection `Intersect(f, g)` of two functions. -/
noncomputable def IntersectFunc (f g : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (RELAT_1.dom f ∩ RELAT_1.dom g)
    (fun x => FUNCT_1.apply f x ∩ FUNCT_1.apply g x)

/-- `YELLOW20:def 2` specification. -/
theorem IntersectFunc_spec (f g : TarskiSet.{u}) :
    FUNCT_1.isFunction (IntersectFunc f g) ∧
    RELAT_1.dom (IntersectFunc f g) = RELAT_1.dom f ∩ RELAT_1.dom g ∧
    ∀ x, x ∈ RELAT_1.dom f ∩ RELAT_1.dom g →
      FUNCT_1.apply (IntersectFunc f g) x = FUNCT_1.apply f x ∩ FUNCT_1.apply g x := by
  have hm := PBOOLE.msLambda_isManySortedSet (RELAT_1.dom f ∩ RELAT_1.dom g)
    (fun x => FUNCT_1.apply f x ∩ FUNCT_1.apply g x)
  exact ⟨hm.1, hm.2, fun x hx => PBOOLE.msLambda_apply _ hx⟩

/-- `YELLOW20:13` (`Th13`) — for many-sorted sets `A, B` of `I`,
`Intersect(A, B) = A /\ B`. -/
theorem th13 {I A B : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet I B) :
    IntersectFunc A B = PBOOLE.msInter I A B := by
  have hsp := IntersectFunc_spec A B
  have hI : PBOOLE.isManySortedSet I (PBOOLE.msInter I A B) := PBOOLE.msInter_isManySortedSet I A B
  have hdom : RELAT_1.dom (IntersectFunc A B) = RELAT_1.dom (PBOOLE.msInter I A B) := by
    rw [hsp.2.1, hA.2, hB.2, XBOOLE_0.inter_idem, hI.2]
  refine FUNCT_1.th2 hsp.1 hI.1 hdom (fun x hx => ?_)
  have hxI : x ∈ I := by rw [hsp.2.1, hA.2, hB.2, XBOOLE_0.inter_idem] at hx; exact hx
  rw [hsp.2.2 x (hsp.2.1 ▸ hx), PBOOLE.def5 hxI]

/-- `YELLOW20:14` (`Th14`) — `Intersect(A, B)` is a many-sorted set of `I /\ J`. -/
theorem th14 {I J A B : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet J B) :
    PBOOLE.isManySortedSet (I ∩ J) (IntersectFunc A B) := by
  have hsp := IntersectFunc_spec A B
  exact ⟨hsp.1, by rw [hsp.2.1, hA.2, hB.2]⟩

/-- `YELLOW20:15` (`Th15`) — if `C = Intersect(A, B)`, then `C cc= A`. -/
theorem th15 {I J A B C : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (_hB : FUNCT_1.isFunction B)
    (hC : PBOOLE.isManySortedSet J C) (hCeq : C = IntersectFunc A B) :
    ALTCAT_2.ccSub C A := by
  have hsp := IntersectFunc_spec A B
  refine (ALTCAT_2.def2 hC hA).mpr ⟨?_, ?_⟩
  · intro x hx
    have hx' : x ∈ RELAT_1.dom (IntersectFunc A B) := hCeq ▸ (hC.2.symm ▸ hx)
    rw [hsp.2.1, hA.2] at hx'
    exact ((XBOOLE_0.def4 _ _ _).mp hx').1
  · intro x hx
    have hx' : x ∈ RELAT_1.dom A ∩ RELAT_1.dom B := by
      rw [← hsp.2.1, ← hCeq, hC.2]; exact hx
    rw [hCeq, hsp.2.2 x hx']
    exact XBOOLE_1.th17

/-- `YELLOW20:16` (`Th16`) — pointwise intersection of tolerating many-sorted functions is a
many-sorted function between the pointwise intersections. -/
theorem th16 {I1 I2 A1 B1 A2 B2 A B F G : TarskiSet.{u}}
    (hA1 : PBOOLE.isManySortedSet I1 A1) (hB1 : PBOOLE.isManySortedSet I1 B1)
    (hA2 : PBOOLE.isManySortedSet I2 A2) (hB2 : PBOOLE.isManySortedSet I2 B2)
    (_hA : PBOOLE.isManySortedSet (I1 ∩ I2) A) (_hB : PBOOLE.isManySortedSet (I1 ∩ I2) B)
    (hAeq : A = IntersectFunc A1 A2) (hBeq : B = IntersectFunc B1 B2)
    (hF : PBOOLE.isManySortedFunctionOf I1 A1 B1 F)
    (hG : PBOOLE.isManySortedFunctionOf I2 A2 B2 G)
    (htol : ∀ x, x ∈ RELAT_1.dom F → x ∈ RELAT_1.dom G →
      PARTFUN1.tolerates (FUNCT_1.apply F x) (FUNCT_1.apply G x)) :
    PBOOLE.isManySortedFunctionOf (I1 ∩ I2) A B (IntersectFunc F G) := by
  have hsp := IntersectFunc_spec F G
  have hA_sp := IntersectFunc_spec A1 A2
  have hB_sp := IntersectFunc_spec B1 B2
  refine ⟨⟨hsp.1, by rw [hsp.2.1, hF.1.2, hG.1.2]⟩, ?_⟩
  intro x hx
  have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
  have hxFG : x ∈ RELAT_1.dom F ∩ RELAT_1.dom G :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨hF.1.2.symm ▸ hx1, hG.1.2.symm ▸ hx2⟩
  have hFx := hF.2 x hx1
  have hGx := hG.2 x hx2
  have hAx : FUNCT_1.apply A x = FUNCT_1.apply A1 x ∩ FUNCT_1.apply A2 x := by
    rw [hAeq, hA_sp.2.2 x ((XBOOLE_0.def4 _ _ _).mpr ⟨hA1.2.symm ▸ hx1, hA2.2.symm ▸ hx2⟩)]
  have hBx : FUNCT_1.apply B x = FUNCT_1.apply B1 x ∩ FUNCT_1.apply B2 x := by
    rw [hBeq, hB_sp.2.2 x ((XBOOLE_0.def4 _ _ _).mpr ⟨hB1.2.symm ▸ hx1, hB2.2.symm ▸ hx2⟩)]
  rw [hsp.2.2 x hxFG, hAx, hBx]
  have hf := hFx.1.1
  have hg := hGx.1.1
  have hfg_fun : FUNCT_1.isFunction (FUNCT_1.apply F x ∩ FUNCT_1.apply G x) :=
    ⟨fun p hp => hf.1 p ((XBOOLE_0.def4 _ _ _).mp hp).1, fun a b c hab hac =>
      hf.2 a b c ((XBOOLE_0.def4 _ _ _).mp hab).1 ((XBOOLE_0.def4 _ _ _).mp hac).1⟩
  have hrel : RELSET_1.isRelationOf (FUNCT_1.apply F x ∩ FUNCT_1.apply G x)
      (FUNCT_1.apply A1 x ∩ FUNCT_1.apply A2 x) (FUNCT_1.apply B1 x ∩ FUNCT_1.apply B2 x) := by
    intro p hp
    have ⟨hp1, hp2⟩ := (XBOOLE_0.def4 _ _ _).mp hp
    have ⟨u, v, hu1, hv1, hpq⟩ := (ZFMISC_1.def2 _ _ _).mp (hFx.1.2 p hp1)
    subst hpq
    have ⟨hu2, hv2⟩ := ZFMISC_1.th87.mp (hGx.1.2 _ hp2)
    exact ZFMISC_1.th87.mpr ⟨(XBOOLE_0.def4 _ _ _).mpr ⟨hu1, hu2⟩, (XBOOLE_0.def4 _ _ _).mpr ⟨hv1, hv2⟩⟩
  refine ⟨⟨hfg_fun, hrel⟩, ?_, ?_⟩
  · intro hBne
    have hB1ne : FUNCT_1.apply B1 x ≠ (∅ : TarskiSet.{u}) := fun h0 =>
      hBne (XBOOLE_0.def10.mpr ⟨fun z hz => h0 ▸ ((XBOOLE_0.def4 _ _ _).mp hz).1, XBOOLE_1.th2⟩)
    have hB2ne : FUNCT_1.apply B2 x ≠ (∅ : TarskiSet.{u}) := fun h0 =>
      hBne (XBOOLE_0.def10.mpr ⟨fun z hz => h0 ▸ ((XBOOLE_0.def4 _ _ _).mp hz).2, XBOOLE_1.th2⟩)
    have hdomF : RELAT_1.dom (FUNCT_1.apply F x) = FUNCT_1.apply A1 x := hFx.2.1 hB1ne
    have hdomG : RELAT_1.dom (FUNCT_1.apply G x) = FUNCT_1.apply A2 x := hGx.2.1 hB2ne
    refine XBOOLE_0.def10.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨b, hab⟩ := (RELAT_1.dom_iff _ a).mp ha
      have ⟨hab1, hab2⟩ := (XBOOLE_0.def4 _ _ _).mp hab
      exact (XBOOLE_0.def4 _ _ _).mpr
        ⟨hdomF ▸ (RELAT_1.dom_iff _ a).mpr ⟨b, hab1⟩, hdomG ▸ (RELAT_1.dom_iff _ a).mpr ⟨b, hab2⟩⟩
    · have ⟨ha1, ha2⟩ := (XBOOLE_0.def4 _ _ _).mp ha
      have haF : a ∈ RELAT_1.dom (FUNCT_1.apply F x) := hdomF.symm ▸ ha1
      have haG : a ∈ RELAT_1.dom (FUNCT_1.apply G x) := hdomG.symm ▸ ha2
      have heq := htol x (hF.1.2.symm ▸ hx1) (hG.1.2.symm ▸ hx2) a
        ((XBOOLE_0.def4 _ _ _).mpr ⟨haF, haG⟩)
      have h1 := (FUNCT_1.th1 hf.2).mpr ⟨haF, rfl⟩
      have h2 := (FUNCT_1.th1 hg.2).mpr ⟨haG, heq⟩
      exact (RELAT_1.dom_iff _ a).mpr ⟨FUNCT_1.apply (FUNCT_1.apply F x) a, (XBOOLE_0.def4 _ _ _).mpr ⟨h1, h2⟩⟩
  · intro hB0
    refine XBOOLE_0.def10.mpr ⟨fun p hp => ?_, XBOOLE_1.th2⟩
    have ⟨_, v, _, hv, _⟩ := (ZFMISC_1.def2 _ _ _).mp (hrel p hp)
    exact False.elim ((XBOOLE_0.empty_iff v).mp (hB0 ▸ hv))

/-- `YELLOW20:17` (`Th17`) — `Intersect({|F|}, {|G|}) = {|Intersect(F, G)|}`. -/
theorem th17 {I J F G : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedSet (ZFMISC_1.product I I) F)
    (hG : PBOOLE.isManySortedSet (ZFMISC_1.product J J) G) :
    ∃ H : TarskiSet.{u},
      PBOOLE.isManySortedSet (ZFMISC_1.product (I ∩ J) (I ∩ J)) H ∧
      H = IntersectFunc F G ∧
      IntersectFunc (ALTCAT_1.brace1 I F) (ALTCAT_1.brace1 J G) = ALTCAT_1.brace1 (I ∩ J) H := by
  have hIJ : ZFMISC_1.product I I ∩ ZFMISC_1.product J J = ZFMISC_1.product (I ∩ J) (I ∩ J) :=
    ZFMISC_1.th100.symm
  have hH : PBOOLE.isManySortedSet (ZFMISC_1.product (I ∩ J) (I ∩ J)) (IntersectFunc F G) :=
    hIJ ▸ th14 hF hG
  refine ⟨IntersectFunc F G, hH, rfl, ?_⟩
  have hsp := IntersectFunc_spec (ALTCAT_1.brace1 I F) (ALTCAT_1.brace1 J G)
  have hFsp := IntersectFunc_spec F G
  have hbI := ALTCAT_1.brace1_spec (I := I) (G := F)
  have hbJ := ALTCAT_1.brace1_spec (I := J) (G := G)
  have hbIJ := ALTCAT_1.brace1_spec (I := I ∩ J) (G := IntersectFunc F G)
  have hdom_eq : RELAT_1.dom (IntersectFunc (ALTCAT_1.brace1 I F) (ALTCAT_1.brace1 J G)) =
      RELAT_1.dom (ALTCAT_1.brace1 (I ∩ J) (IntersectFunc F G)) := by
    rw [hsp.2.1, hbI.1.2, hbJ.1.2, hbIJ.1.2]
    unfold ZFMISC_1.product3
    rw [← ZFMISC_1.th100, ← ZFMISC_1.th100]
  refine FUNCT_1.th2 hsp.1 hbIJ.1.1 hdom_eq (fun p hp => ?_)
  have hp3 : p ∈ ZFMISC_1.product3 (I ∩ J) (I ∩ J) (I ∩ J) := hbIJ.1.2 ▸ (hdom_eq ▸ hp)
  obtain ⟨q, c, hq, hc, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp3
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hq
  have ⟨haI, haJ⟩ := (XBOOLE_0.def4 _ _ _).mp ha
  have ⟨hbI', hbJ'⟩ := (XBOOLE_0.def4 _ _ _).mp hb
  have ⟨hcI, hcJ⟩ := (XBOOLE_0.def4 _ _ _).mp hc
  rw [hsp.2.2 _ (hsp.2.1 ▸ hp)]
  change FUNCT_1.apply (ALTCAT_1.brace1 I F) (XTUPLE_0.triple a b c) ∩
      FUNCT_1.apply (ALTCAT_1.brace1 J G) (XTUPLE_0.triple a b c) =
    FUNCT_1.apply (ALTCAT_1.brace1 (I ∩ J) (IntersectFunc F G)) (XTUPLE_0.triple a b c)
  rw [hbI.2 a b c haI hbI' hcI, hbJ.2 a b c haJ hbJ' hcJ, hbIJ.2 a b c ha hb hc,
      hFsp.2.2 (TARSKI.pair a c) ((XBOOLE_0.def4 _ _ _).mpr
        ⟨hF.2.symm ▸ ZFMISC_1.th87.mpr ⟨haI, hcI⟩, hG.2.symm ▸ ZFMISC_1.th87.mpr ⟨haJ, hcJ⟩⟩)]

/-- `YELLOW20:18` (`Th18`) — `Intersect({|F1, F2|}, {|G1, G2|}) = {|Intersect(F1, G1), Intersect(F2, G2)|}`. -/
theorem th18 {I J F1 F2 G1 G2 : TarskiSet.{u}}
    (hF1 : PBOOLE.isManySortedSet (ZFMISC_1.product I I) F1)
    (hF2 : PBOOLE.isManySortedSet (ZFMISC_1.product I I) F2)
    (hG1 : PBOOLE.isManySortedSet (ZFMISC_1.product J J) G1)
    (hG2 : PBOOLE.isManySortedSet (ZFMISC_1.product J J) G2) :
    ∃ H1 H2 : TarskiSet.{u},
      PBOOLE.isManySortedSet (ZFMISC_1.product (I ∩ J) (I ∩ J)) H1 ∧
      PBOOLE.isManySortedSet (ZFMISC_1.product (I ∩ J) (I ∩ J)) H2 ∧
      H1 = IntersectFunc F1 G1 ∧ H2 = IntersectFunc F2 G2 ∧
      IntersectFunc (ALTCAT_1.brace2 I F1 F2) (ALTCAT_1.brace2 J G1 G2) =
        ALTCAT_1.brace2 (I ∩ J) H1 H2 := by
  have hIJ : ZFMISC_1.product I I ∩ ZFMISC_1.product J J = ZFMISC_1.product (I ∩ J) (I ∩ J) :=
    ZFMISC_1.th100.symm
  have hH1 : PBOOLE.isManySortedSet (ZFMISC_1.product (I ∩ J) (I ∩ J)) (IntersectFunc F1 G1) :=
    hIJ ▸ th14 hF1 hG1
  have hH2 : PBOOLE.isManySortedSet (ZFMISC_1.product (I ∩ J) (I ∩ J)) (IntersectFunc F2 G2) :=
    hIJ ▸ th14 hF2 hG2
  refine ⟨IntersectFunc F1 G1, IntersectFunc F2 G2, hH1, hH2, rfl, rfl, ?_⟩
  have hsp := IntersectFunc_spec (ALTCAT_1.brace2 I F1 F2) (ALTCAT_1.brace2 J G1 G2)
  have h1sp := IntersectFunc_spec F1 G1
  have h2sp := IntersectFunc_spec F2 G2
  have hbI := ALTCAT_1.brace2_spec (I := I) (G := F1) (H := F2)
  have hbJ := ALTCAT_1.brace2_spec (I := J) (G := G1) (H := G2)
  have hbIJ := ALTCAT_1.brace2_spec (I := I ∩ J) (G := IntersectFunc F1 G1) (H := IntersectFunc F2 G2)
  have hdom_eq : RELAT_1.dom (IntersectFunc (ALTCAT_1.brace2 I F1 F2) (ALTCAT_1.brace2 J G1 G2)) =
      RELAT_1.dom (ALTCAT_1.brace2 (I ∩ J) (IntersectFunc F1 G1) (IntersectFunc F2 G2)) := by
    rw [hsp.2.1, hbI.1.2, hbJ.1.2, hbIJ.1.2]
    unfold ZFMISC_1.product3
    rw [← ZFMISC_1.th100, ← ZFMISC_1.th100]
  refine FUNCT_1.th2 hsp.1 hbIJ.1.1 hdom_eq (fun p hp => ?_)
  have hp3 : p ∈ ZFMISC_1.product3 (I ∩ J) (I ∩ J) (I ∩ J) := hbIJ.1.2 ▸ (hdom_eq ▸ hp)
  obtain ⟨q, c, hq, hc, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp3
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hq
  have ⟨haI, haJ⟩ := (XBOOLE_0.def4 _ _ _).mp ha
  have ⟨hbI', hbJ'⟩ := (XBOOLE_0.def4 _ _ _).mp hb
  have ⟨hcI, hcJ⟩ := (XBOOLE_0.def4 _ _ _).mp hc
  rw [hsp.2.2 _ (hsp.2.1 ▸ hp)]
  change FUNCT_1.apply (ALTCAT_1.brace2 I F1 F2) (XTUPLE_0.triple a b c) ∩
      FUNCT_1.apply (ALTCAT_1.brace2 J G1 G2) (XTUPLE_0.triple a b c) =
    FUNCT_1.apply (ALTCAT_1.brace2 (I ∩ J) (IntersectFunc F1 G1) (IntersectFunc F2 G2))
      (XTUPLE_0.triple a b c)
  rw [hbI.2 a b c haI hbI' hcI, hbJ.2 a b c haJ hbJ' hcJ, hbIJ.2 a b c ha hb hc,
      h1sp.2.2 (TARSKI.pair a b) ((XBOOLE_0.def4 _ _ _).mpr
        ⟨hF1.2.symm ▸ ZFMISC_1.th87.mpr ⟨haI, hbI'⟩, hG1.2.symm ▸ ZFMISC_1.th87.mpr ⟨haJ, hbJ'⟩⟩),
      h2sp.2.2 (TARSKI.pair b c) ((XBOOLE_0.def4 _ _ _).mpr
        ⟨hF2.2.symm ▸ ZFMISC_1.th87.mpr ⟨hbI', hcI⟩, hG2.2.symm ▸ ZFMISC_1.th87.mpr ⟨hbJ', hcJ⟩⟩),
      ZFMISC_1.th100.symm]

/-- `YELLOW20:def 3` — `Intersect(A, B)`, the intersection of two `AltCatStr`s having the same
composition. -/
noncomputable def IntersectCat (A B : ALTCAT_1.AltCatStr.{u})
    (h : haveTheSameComposition A B) : ALTCAT_1.AltCatStr.{u} where
  carrier := A.carrier ∩ B.carrier
  Arrows := IntersectFunc A.Arrows B.Arrows
  arrows_mss := by
    have hIJ : ZFMISC_1.product A.carrier A.carrier ∩ ZFMISC_1.product B.carrier B.carrier =
        ZFMISC_1.product (A.carrier ∩ B.carrier) (A.carrier ∩ B.carrier) :=
      ZFMISC_1.th100.symm
    exact hIJ ▸ th14 A.arrows_mss B.arrows_mss
  Comp := IntersectFunc A.Comp B.Comp
  comp_bin := by
    obtain ⟨H1, hH1, hH1eq, hbr1⟩ := th17 A.arrows_mss B.arrows_mss
    obtain ⟨H2, H3, hH2, _hH3, hH2eq, hH3eq, hbr2⟩ :=
      th18 A.arrows_mss A.arrows_mss B.arrows_mss B.arrows_mss
    have hI3 : ZFMISC_1.product3 A.carrier A.carrier A.carrier ∩
        ZFMISC_1.product3 B.carrier B.carrier B.carrier =
        ZFMISC_1.product3 (A.carrier ∩ B.carrier) (A.carrier ∩ B.carrier) (A.carrier ∩ B.carrier) := by
      unfold ZFMISC_1.product3; rw [← ZFMISC_1.th100, ← ZFMISC_1.th100]
    have htol : ∀ x, x ∈ RELAT_1.dom A.Comp → x ∈ RELAT_1.dom B.Comp →
        PARTFUN1.tolerates (FUNCT_1.apply A.Comp x) (FUNCT_1.apply B.Comp x) := by
      intro x hxA _
      have hx3 : x ∈ ZFMISC_1.product3 A.carrier A.carrier A.carrier := A.comp_bin.1.2 ▸ hxA
      obtain ⟨q, c, hq, _, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hx3
      obtain ⟨a, b, _, _, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hq
      exact h a b c
    have hmsf := th16
      (ALTCAT_1.brace2_spec (I := A.carrier) (G := A.Arrows) (H := A.Arrows)).1
      (ALTCAT_1.brace1_spec (I := A.carrier) (G := A.Arrows)).1
      (ALTCAT_1.brace2_spec (I := B.carrier) (G := B.Arrows) (H := B.Arrows)).1
      (ALTCAT_1.brace1_spec (I := B.carrier) (G := B.Arrows)).1
      (hI3.symm ▸ (ALTCAT_1.brace2_spec (I := A.carrier ∩ B.carrier)
        (G := IntersectFunc A.Arrows B.Arrows) (H := IntersectFunc A.Arrows B.Arrows)).1)
      (hI3.symm ▸ (ALTCAT_1.brace1_spec (I := A.carrier ∩ B.carrier)
        (G := IntersectFunc A.Arrows B.Arrows)).1)
      (by rw [hbr2, hH2eq, hH3eq])
      (by rw [hbr1, hH1eq])
      A.comp_bin B.comp_bin htol
    unfold ALTCAT_1.isBinComp; rwa [← hI3]

/-- `YELLOW20:19` (`Th19`) — `Intersect(A, B) = Intersect(B, A)`. -/
theorem th19 {A B : ALTCAT_1.AltCatStr.{u}} (h : haveTheSameComposition A B) :
    IntersectCat A B h = IntersectCat B A (haveTheSameComposition_symm h) := by
  refine AltCatStr_ext (XBOOLE_0.inter_comm A.carrier B.carrier) ?_ ?_
  · dsimp only [IntersectCat]
    have h1 := IntersectFunc_spec A.Arrows B.Arrows
    have h2 := IntersectFunc_spec B.Arrows A.Arrows
    refine FUNCT_1.th2 h1.1 h2.1 (by rw [h1.2.1, h2.2.1, XBOOLE_0.inter_comm]) (fun x hx => ?_)
    have hx1 : x ∈ RELAT_1.dom A.Arrows ∩ RELAT_1.dom B.Arrows := h1.2.1 ▸ hx
    have hx2 : x ∈ RELAT_1.dom B.Arrows ∩ RELAT_1.dom A.Arrows := XBOOLE_0.inter_comm _ _ ▸ hx1
    rw [h1.2.2 x hx1, h2.2.2 x hx2, XBOOLE_0.inter_comm]
  · dsimp only [IntersectCat]
    have h1 := IntersectFunc_spec A.Comp B.Comp
    have h2 := IntersectFunc_spec B.Comp A.Comp
    refine FUNCT_1.th2 h1.1 h2.1 (by rw [h1.2.1, h2.2.1, XBOOLE_0.inter_comm]) (fun x hx => ?_)
    have hx1 : x ∈ RELAT_1.dom A.Comp ∩ RELAT_1.dom B.Comp := h1.2.1 ▸ hx
    have hx2 : x ∈ RELAT_1.dom B.Comp ∩ RELAT_1.dom A.Comp := XBOOLE_0.inter_comm _ _ ▸ hx1
    rw [h1.2.2 x hx1, h2.2.2 x hx2, XBOOLE_0.inter_comm]

/-- `YELLOW20:20` (`Th20`) — `Intersect(A, B)` is a `SubCatStr` of `A`. -/
theorem th20 {A B : ALTCAT_1.AltCatStr.{u}} (h : haveTheSameComposition A B) :
    ALTCAT_2.isSubCatStr A (IntersectCat A B h) :=
  ⟨XBOOLE_1.th17,
   th15 A.arrows_mss B.arrows_mss.1 (IntersectCat A B h).arrows_mss rfl,
   th15 A.comp_bin.1 B.comp_bin.1.1 (IntersectCat A B h).comp_bin.1 rfl⟩

/-- `YELLOW20:21` (`Th21`) — hom-sets of `Intersect(A, B)` are intersections of hom-sets. -/
theorem th21 {A B : ALTCAT_1.AltCatStr.{u}} (h : haveTheSameComposition A B)
    {o1 o2 : TarskiSet.{u}}
    (ho1 : o1 ∈ (IntersectCat A B h).carrier) (ho2 : o2 ∈ (IntersectCat A B h).carrier) :
    ALTCAT_1.homSet (IntersectCat A B h).toAltGraph o1 o2 =
      ALTCAT_1.homSet A.toAltGraph o1 o2 ∩ ALTCAT_1.homSet B.toAltGraph o1 o2 := by
  have ⟨ha1, hb1⟩ := (XBOOLE_0.def4 _ _ _).mp ho1
  have ⟨ha2, hb2⟩ := (XBOOLE_0.def4 _ _ _).mp ho2
  unfold ALTCAT_1.homSet; dsimp only [IntersectCat]
  exact (IntersectFunc_spec A.Arrows B.Arrows).2.2 (TARSKI.pair o1 o2)
    ((XBOOLE_0.def4 _ _ _).mpr ⟨A.arrows_mss.2.symm ▸ ZFMISC_1.th87.mpr ⟨ha1, ha2⟩,
                        B.arrows_mss.2.symm ▸ ZFMISC_1.th87.mpr ⟨hb1, hb2⟩⟩)

/-- `YELLOW20:22` (`Th22`) — if `A, B` are transitive and have the same composition,
`Intersect(A, B)` is transitive. -/
theorem th22 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAt : ALTCAT_1.isTransitive A.toAltGraph) (hBt : ALTCAT_1.isTransitive B.toAltGraph)
    (h : haveTheSameComposition A B) :
    ALTCAT_1.isTransitive (IntersectCat A B h).toAltGraph := by
  intro o1 o2 o3 ho1 ho2 ho3 h12 h23
  have ⟨ha1, hb1⟩ := (XBOOLE_0.def4 _ _ _).mp ho1
  have ⟨ha2, hb2⟩ := (XBOOLE_0.def4 _ _ _).mp ho2
  have ⟨ha3, hb3⟩ := (XBOOLE_0.def4 _ _ _).mp ho3
  obtain ⟨f, hf⟩ := XBOOLE_0.th7 h12
  obtain ⟨g, hg⟩ := XBOOLE_0.th7 h23
  rw [th21 h ho1 ho2] at hf
  rw [th21 h ho2 ho3] at hg
  have ⟨hfA, hfB⟩ := (XBOOLE_0.def4 _ _ _).mp hf
  have ⟨hgA, hgB⟩ := (XBOOLE_0.def4 _ _ _).mp hg
  have hA13 := hAt o1 o2 o3 ha1 ha2 ha3 (mem_ne hfA) (mem_ne hgA)
  have hB13 := hBt o1 o2 o3 hb1 hb2 hb3 (mem_ne hfB) (mem_ne hgB)
  have hcompA : ALTCAT_1.comp A o1 o2 o3 g f ∈ ALTCAT_1.homSet A.toAltGraph o1 o3 :=
    ALTCAT_1.comp_mem A ha1 ha2 ha3 hgA hfA hA13
  have hcompB : ALTCAT_1.comp B o1 o2 o3 g f ∈ ALTCAT_1.homSet B.toAltGraph o1 o3 :=
    ALTCAT_1.comp_mem B hb1 hb2 hb3 hgB hfB hB13
  have heq : ALTCAT_1.comp A o1 o2 o3 g f = ALTCAT_1.comp B o1 o2 o3 g f :=
    (th11 (mem_ne ha1) hAt (mem_ne hb1) hBt).mp h o1 o2 o3 ha1 ha2 ha3 (mem_ne hfA) (mem_ne hgA)
      hb1 hb2 hb3 (mem_ne hfB) (mem_ne hgB) f g hfA hfB hgA hgB
  rw [th21 h ho1 ho3]
  exact mem_ne ((XBOOLE_0.def4 _ _ _).mpr ⟨hcompA, heq ▸ hcompB⟩)

/-- `YELLOW20:23` (`Th23`) — a common morphism of `A` and `B` lies in the hom-set of
`Intersect(A, B)`. -/
theorem th23 {A B : ALTCAT_1.AltCatStr.{u}} (h : haveTheSameComposition A B)
    {o1 o2 f : TarskiSet.{u}}
    (ho1 : o1 ∈ (IntersectCat A B h).carrier) (ho2 : o2 ∈ (IntersectCat A B h).carrier)
    (hfA : f ∈ ALTCAT_1.homSet A.toAltGraph o1 o2)
    (hfB : f ∈ ALTCAT_1.homSet B.toAltGraph o1 o2) :
    f ∈ ALTCAT_1.homSet (IntersectCat A B h).toAltGraph o1 o2 := by
  rw [th21 h ho1 ho2]
  exact (XBOOLE_0.def4 _ _ _).mpr ⟨hfA, hfB⟩

/-- `YELLOW20:24` (`Th24`) — if `idm_A o = idm_B o`, then `idm_A o` lies in `<^o, o^>`
of `Intersect(A, B)`. -/
theorem th24 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAu : ALTCAT_1.isWithUnits A) (hBu : ALTCAT_1.isWithUnits B)
    (h : haveTheSameComposition A B)
    {o : TarskiSet.{u}} (ho : o ∈ (IntersectCat A B h).carrier)
    (hidm : ALTCAT_1.idm A o = ALTCAT_1.idm B o) :
    ALTCAT_1.idm A o ∈ ALTCAT_1.homSet (IntersectCat A B h).toAltGraph o o := by
  have ⟨ha, hb⟩ := (XBOOLE_0.def4 _ _ _).mp ho
  exact th23 h ho ho (ALTCAT_1.th19 hAu ha) (hidm ▸ ALTCAT_1.th19 hBu hb)

/-- `YELLOW20:25` (`Th25`) — if `A, B` are categories with the same composition, non-empty
intersection, and agreeing identities on common objects, then `Intersect(A, B)` is a subcategory
of `A`. -/
theorem th25 {A B : ALTCAT_1.AltCatStr.{u}}
    (_hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAcat : ALTCAT_3.isCategory A)
    (_hBne : B.carrier ≠ (∅ : TarskiSet.{u})) (hBcat : ALTCAT_3.isCategory B)
    (h : haveTheSameComposition A B)
    (_hIne : (IntersectCat A B h).carrier ≠ (∅ : TarskiSet.{u}))
    (hidm : ∀ o, o ∈ A.carrier → o ∈ B.carrier → ALTCAT_1.idm A o = ALTCAT_1.idm B o) :
    ALTCAT_2.isSubcategory A (IntersectCat A B h) := by
  refine ⟨th20 h, ?_, th22 hAcat.1 hBcat.1 h⟩
  intro o ho
  have ⟨ha, hb⟩ := (XBOOLE_0.def4 _ _ _).mp ho
  exact th24 hAcat.2.2 hBcat.2.2 h ho (hidm o ha hb)

/-! ## Section 3: Subcategories (`SubcategoryUniq`, `Th26`, `FullSubcategoryEx`, `FullSubcategoryUniq`) -/

/-- `YELLOW20:sch 1` (`SubcategoryUniq`) — uniqueness of a subcategory with given objects and
morphisms. -/
theorem sch_SubcategoryUniq {A B1 B2 : ALTCAT_1.AltCatStr.{u}}
    (_hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (_hAcat : ALTCAT_3.isCategory A)
    (_hB1ne : B1.carrier ≠ (∅ : TarskiSet.{u})) (hB1sub : ALTCAT_2.isSubcategory A B1)
    (_hB2ne : B2.carrier ≠ (∅ : TarskiSet.{u})) (hB2sub : ALTCAT_2.isSubcategory A B2)
    (P : TarskiSet.{u} → Prop) (Q : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (h1 : ∀ a, a ∈ A.carrier → (a ∈ B1.carrier ↔ P a))
    (h2 : ∀ a b, a ∈ A.carrier → b ∈ A.carrier → a ∈ B1.carrier → b ∈ B1.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b →
        (f ∈ ALTCAT_1.homSet B1.toAltGraph a b ↔ Q a b f))
    (h3 : ∀ a, a ∈ A.carrier → (a ∈ B2.carrier ↔ P a))
    (h4 : ∀ a b, a ∈ A.carrier → b ∈ A.carrier → a ∈ B2.carrier → b ∈ B2.carrier →
      ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b →
        (f ∈ ALTCAT_1.homSet B2.toAltGraph a b ↔ Q a b f)) :
    B1 = B2 := by
  have hB1subA := hB1sub.1
  have hB2subA := hB2sub.1
  have hcar : B1.carrier = B2.carrier :=
    XBOOLE_0.def10.mpr ⟨fun a ha => (h3 a (hB1subA.1 a ha)).mpr ((h1 a (hB1subA.1 a ha)).mp ha),
                        fun a ha => (h1 a (hB2subA.1 a ha)).mpr ((h3 a (hB2subA.1 a ha)).mp ha)⟩
  have harr : B1.Arrows = B2.Arrows := by
    refine FUNCT_1.th2 B1.arrows_mss.1 B2.arrows_mss.1
      (by rw [B1.arrows_mss.2, B2.arrows_mss.2, hcar]) (fun p hp => ?_)
    have hp' : p ∈ ZFMISC_1.product B1.carrier B1.carrier := B1.arrows_mss.2 ▸ hp
    obtain ⟨a, b, ha1, hb1, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp'
    have haA := hB1subA.1 a ha1
    have hbA := hB1subA.1 b hb1
    have ha2 : a ∈ B2.carrier := hcar ▸ ha1
    have hb2 : b ∈ B2.carrier := hcar ▸ hb1
    have hsub1 := ALTCAT_2.th31 hB1subA ha1 hb1
    have hsub2 := ALTCAT_2.th31 hB2subA ha2 hb2
    refine XBOOLE_0.def10.mpr ⟨fun f hf => ?_, fun f hf => ?_⟩
    · have hfA := hsub1 f hf
      exact (h4 a b haA hbA ha2 hb2 (mem_ne hfA) f hfA).mpr
        ((h2 a b haA hbA ha1 hb1 (mem_ne hfA) f hfA).mp hf)
    · have hfA := hsub2 f hf
      exact (h2 a b haA hbA ha1 hb1 (mem_ne hfA) f hfA).mpr
        ((h4 a b haA hbA ha2 hb2 (mem_ne hfA) f hfA).mp hf)
  have hcomp : B1.Comp = B2.Comp := by
    refine FUNCT_1.th2 B1.comp_bin.1.1 B2.comp_bin.1.1
      (by rw [B1.comp_bin.1.2, B2.comp_bin.1.2, hcar]) (fun p hp => ?_)
    have hp3 : p ∈ ZFMISC_1.product3 B1.carrier B1.carrier B1.carrier := B1.comp_bin.1.2 ▸ hp
    obtain ⟨q, c, hq, hc1, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp3
    obtain ⟨a, b, ha1, hb1, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hq
    have ha2 : a ∈ B2.carrier := hcar ▸ ha1
    have hb2 : b ∈ B2.carrier := hcar ▸ hb1
    have hc2 : c ∈ B2.carrier := hcar ▸ hc1
    have hfn1 := B1.comp_bin.2 _ hp3
    have hfn2 := B2.comp_bin.2 _ (hcar ▸ hp3)
    have hbr1_1 := (ALTCAT_1.brace1_spec (I := B1.carrier) (G := B1.Arrows)).2 a b c ha1 hb1 hc1
    have hbr2_1 := (ALTCAT_1.brace2_spec (I := B1.carrier) (G := B1.Arrows) (H := B1.Arrows)).2 a b c ha1 hb1 hc1
    have hbr1_2 := (ALTCAT_1.brace1_spec (I := B2.carrier) (G := B2.Arrows)).2 a b c ha2 hb2 hc2
    have hbr2_2 := (ALTCAT_1.brace2_spec (I := B2.carrier) (G := B2.Arrows) (H := B2.Arrows)).2 a b c ha2 hb2 hc2
    change FUNCT_1.apply B1.Comp (XTUPLE_0.triple a b c) = FUNCT_1.apply B2.Comp (XTUPLE_0.triple a b c)
    change FUNCT_2.isFunctionOf (FUNCT_1.apply B1.Comp (XTUPLE_0.triple a b c))
      (FUNCT_1.apply (ALTCAT_1.brace2 B1.carrier B1.Arrows B1.Arrows) (XTUPLE_0.triple a b c))
      (FUNCT_1.apply (ALTCAT_1.brace1 B1.carrier B1.Arrows) (XTUPLE_0.triple a b c)) at hfn1
    change FUNCT_2.isFunctionOf (FUNCT_1.apply B2.Comp (XTUPLE_0.triple a b c))
      (FUNCT_1.apply (ALTCAT_1.brace2 B2.carrier B2.Arrows B2.Arrows) (XTUPLE_0.triple a b c))
      (FUNCT_1.apply (ALTCAT_1.brace1 B2.carrier B2.Arrows) (XTUPLE_0.triple a b c)) at hfn2
    rw [hbr1_1, hbr2_1] at hfn1
    rw [hbr1_2, hbr2_2] at hfn2
    by_cases h13 : ALTCAT_1.homSet B1.toAltGraph a c = (∅ : TarskiSet.{u})
    · have h13' : ALTCAT_1.homSet B2.toAltGraph a c = (∅ : TarskiSet.{u}) := by
        unfold ALTCAT_1.homSet at h13 ⊢; rw [← harr]; exact h13
      rw [hfn1.2.2 h13, hfn2.2.2 h13']
    · have h13' : ALTCAT_1.homSet B2.toAltGraph a c ≠ (∅ : TarskiSet.{u}) := by
        unfold ALTCAT_1.homSet at h13 ⊢; rw [← harr]; exact h13
      have hdom1 : RELAT_1.dom (FUNCT_1.apply B1.Comp (XTUPLE_0.triple a b c)) =
          ZFMISC_1.product (ALTCAT_1.homSet B1.toAltGraph b c) (ALTCAT_1.homSet B1.toAltGraph a b) :=
        hfn1.2.1 h13
      have hdom2 : RELAT_1.dom (FUNCT_1.apply B2.Comp (XTUPLE_0.triple a b c)) =
          ZFMISC_1.product (ALTCAT_1.homSet B2.toAltGraph b c) (ALTCAT_1.homSet B2.toAltGraph a b) :=
        hfn2.2.1 h13'
      have hdom_eq : RELAT_1.dom (FUNCT_1.apply B1.Comp (XTUPLE_0.triple a b c)) =
          RELAT_1.dom (FUNCT_1.apply B2.Comp (XTUPLE_0.triple a b c)) := by
        rw [hdom1, hdom2]; unfold ALTCAT_1.homSet; rw [harr]
      refine FUNCT_1.th2 hfn1.1.1 hfn2.1.1 hdom_eq (fun x hx => ?_)
      obtain ⟨g, f, hg1, hf1, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp (hdom1 ▸ hx)
      have hf2 : f ∈ ALTCAT_1.homSet B2.toAltGraph a b := by
        unfold ALTCAT_1.homSet at hf1 ⊢; rw [← harr]; exact hf1
      have hg2 : g ∈ ALTCAT_1.homSet B2.toAltGraph b c := by
        unfold ALTCAT_1.homSet at hg1 ⊢; rw [← harr]; exact hg1
      change ALTCAT_1.comp B1 a b c g f = ALTCAT_1.comp B2 a b c g f
      rw [← ALTCAT_2.th32 hB1subA hB1sub.2.2 ha1 hb1 hc1 hf1 hg1,
          ← ALTCAT_2.th32 hB2subA hB2sub.2.2 ha2 hb2 hc2 hf2 hg2]
  exact AltCatStr_ext hcar harr hcomp

/-- `YELLOW20:26` (`Th26`) — characterization of a full non-empty `SubCatStr`. -/
theorem th26 {A B : ALTCAT_1.AltCatStr.{u}}
    (_hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (_hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hSub : ALTCAT_2.isSubCatStr A B) :
    ALTCAT_2.isFull A B ↔
      ∀ b1 b2 : TarskiSet.{u}, b1 ∈ B.carrier → b2 ∈ B.carrier →
        ALTCAT_1.homSet B.toAltGraph b1 b2 = ALTCAT_1.homSet A.toAltGraph b1 b2 := by
  constructor
  · intro hfull b1 b2 hb1 hb2
    unfold ALTCAT_1.homSet
    have hmem : TARSKI.pair b1 b2 ∈ ZFMISC_1.product B.carrier B.carrier :=
      ZFMISC_1.th87.mpr ⟨hb1, hb2⟩
    have h1 := FUNCT_1.th49 A.arrows_mss.1.2 hmem
    unfold ALTCAT_2.isFull at hfull
    rw [hfull]
    exact h1
  · intro h
    unfold ALTCAT_2.isFull
    refine FUNCT_1.th2 B.arrows_mss.1 (FUNCT_1.restrict_isFunction A.arrows_mss.1) ?_ (fun p hp => ?_)
    · rw [B.arrows_mss.2, RELAT_1.th61, A.arrows_mss.2, XBOOLE_0.inter_comm]
      refine (XBOOLE_1.th28 ?_).symm
      intro p hp
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      exact ZFMISC_1.th87.mpr ⟨hSub.1 x hx, hSub.1 y hy⟩
    · have hp' : p ∈ ZFMISC_1.product B.carrier B.carrier := B.arrows_mss.2 ▸ hp
      obtain ⟨b1, b2, hb1, hb2, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp'
      rw [FUNCT_1.th49 A.arrows_mss.1.2 hp']
      exact h b1 b2 hb1 hb2

/-- `YELLOW20:sch 2` (`FullSubcategoryEx`) — existence of a full non-empty subcategory with
given object predicate. -/
theorem sch_FullSubcategoryEx {A : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAcat : ALTCAT_3.isCategory A)
    (P : TarskiSet.{u} → Prop) (hEx : ∃ a, a ∈ A.carrier ∧ P a) :
    ∃ B : ALTCAT_1.AltCatStr.{u},
      B.carrier ≠ (∅ : TarskiSet.{u}) ∧ ALTCAT_2.isSubcategory A B ∧ ALTCAT_2.isFull A B ∧
      ∀ a, a ∈ A.carrier → (a ∈ B.carrier ↔ P a) := by
  obtain ⟨B, hBne, hBsub, hBobj, hBhom⟩ := YELLOW18.sch_SubcategoryEx hAne hAcat P
    (fun _ _ _ => True) hEx
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ => trivial)
  refine ⟨B, hBne, hBsub, ?_, hBobj⟩
  refine (th26 hAne hBne hBsub.1).mpr (fun b1 b2 hb1 hb2 => ?_)
  refine XBOOLE_0.def10.mpr ⟨ALTCAT_2.th31 hBsub.1 hb1 hb2, fun f hf => ?_⟩
  exact (hBhom b1 b2 (hBsub.1.1 b1 hb1) (hBsub.1.1 b2 hb2) hb1 hb2 (mem_ne hf) f hf).mpr trivial

/-- `YELLOW20:sch 3` (`FullSubcategoryUniq`) — uniqueness of a full non-empty subcategory with
given object predicate. -/
theorem sch_FullSubcategoryUniq {A B1 B2 : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAcat : ALTCAT_3.isCategory A)
    (hB1ne : B1.carrier ≠ (∅ : TarskiSet.{u})) (hB1sub : ALTCAT_2.isSubcategory A B1)
    (hB1full : ALTCAT_2.isFull A B1)
    (hB2ne : B2.carrier ≠ (∅ : TarskiSet.{u})) (hB2sub : ALTCAT_2.isSubcategory A B2)
    (hB2full : ALTCAT_2.isFull A B2)
    (P : TarskiSet.{u} → Prop)
    (h1 : ∀ a, a ∈ A.carrier → (a ∈ B1.carrier ↔ P a))
    (h2 : ∀ a, a ∈ A.carrier → (a ∈ B2.carrier ↔ P a)) :
    B1 = B2 :=
  sch_SubcategoryUniq hAne hAcat hB1ne hB1sub hB2ne hB2sub P (fun _ _ _ => True)
    h1 (fun a b _ _ ha hb _ f hf => by
      rw [(th26 hAne hB1ne hB1sub.1).mp hB1full a b ha hb]; exact ⟨fun _ => trivial, fun _ => hf⟩)
    h2 (fun a b _ _ ha hb _ f hf => by
      rw [(th26 hAne hB2ne hB2sub.1).mp hB2full a b ha hb]; exact ⟨fun _ => trivial, fun _ => hf⟩)



private theorem subcategory_isCategory {A B : ALTCAT_1.AltCatStr.{u}}
    (hAcat : ALTCAT_3.isCategory A) (hBsub : ALTCAT_2.isSubcategory A B) :
    ALTCAT_3.isCategory B := by
  refine ⟨hBsub.2.2, ?_, ALTCAT_2.idInheriting_transitive_withUnits hAcat.2.2 hBsub.1 hBsub.2.1 hBsub.2.2⟩
  intro o1 o2 o3 o4 ho1 ho2 ho3 ho4 f g h hf hg hh
  have h13 := hBsub.2.2 o1 o2 o3 ho1 ho2 ho3 (mem_ne hf) (mem_ne hg)
  have h24 := hBsub.2.2 o2 o3 o4 ho2 ho3 ho4 (mem_ne hg) (mem_ne hh)
  have hgf := ALTCAT_1.comp_mem B ho1 ho2 ho3 hg hf h13
  have hhg := ALTCAT_1.comp_mem B ho2 ho3 ho4 hh hg h24
  change ALTCAT_1.comp B o1 o3 o4 h (ALTCAT_1.comp B o1 o2 o3 g f) =
    ALTCAT_1.comp B o1 o2 o4 (ALTCAT_1.comp B o2 o3 o4 h g) f
  rw [← ALTCAT_2.th32 hBsub.1 hBsub.2.2 ho1 ho3 ho4 hgf hh,
      ← ALTCAT_2.th32 hBsub.1 hBsub.2.2 ho1 ho2 ho3 hf hg,
      ← ALTCAT_2.th32 hBsub.1 hBsub.2.2 ho1 ho2 ho4 hf hhg,
      ← ALTCAT_2.th32 hBsub.1 hBsub.2.2 ho2 ho3 ho4 hg hh]
  exact hAcat.2.1 o1 o2 o3 o4 (hBsub.1.1 o1 ho1) (hBsub.1.1 o2 ho2) (hBsub.1.1 o3 ho3) (hBsub.1.1 o4 ho4)
    f g h (ALTCAT_2.th31 hBsub.1 ho1 ho2 f hf) (ALTCAT_2.th31 hBsub.1 ho2 ho3 g hg) (ALTCAT_2.th31 hBsub.1 ho3 ho4 h hh)

private theorem morphMap_cov_mem_feas {C1 C2 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.FunctorStr C1 C2) (hcov : FUNCTOR0.isCovariant F.toBimapStr)
    (hfeas : FUNCTOR0.isFeasible F.toBimapStr)
    {o1 o2 m : TarskiSet.{u}} (ho1 : o1 ∈ C1.carrier) (ho2 : o2 ∈ C1.carrier)
    (hm : m ∈ ALTCAT_1.homSet C1 o1 o2) :
    FUNCTOR0.morphMap F o1 o2 m ∈ ALTCAT_1.homSet C2 (FUNCTOR0.objMap F.toBimapStr o1) (FUNCTOR0.objMap F.toBimapStr o2) := by
  have h2ne : ALTCAT_1.homSet C2 (FUNCTOR0.objMap F.toBimapStr o1) (FUNCTOR0.objMap F.toBimapStr o2) ≠ (∅ : TarskiSet.{u}) := by
    have h := hfeas o1 o2 ho1 ho2 (mem_ne hm)
    rwa [FUNCTOR0.th22 hC1 hC2 F.toBimapStr hcov ho1 ho2] at h
  exact FUNCTOR0.morphMap_cov_mem hC1 hC2 F hcov ho1 ho2 h2ne hm

private theorem morphMap_contra_mem_feas {C1 C2 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.FunctorStr C1 C2) (hcon : FUNCTOR0.isContravariant F.toBimapStr)
    (hfeas : FUNCTOR0.isFeasible F.toBimapStr)
    {o1 o2 m : TarskiSet.{u}} (ho1 : o1 ∈ C1.carrier) (ho2 : o2 ∈ C1.carrier)
    (hm : m ∈ ALTCAT_1.homSet C1 o1 o2) :
    FUNCTOR0.morphMap F o1 o2 m ∈ ALTCAT_1.homSet C2 (FUNCTOR0.objMap F.toBimapStr o2) (FUNCTOR0.objMap F.toBimapStr o1) := by
  have h2ne : ALTCAT_1.homSet C2 (FUNCTOR0.objMap F.toBimapStr o2) (FUNCTOR0.objMap F.toBimapStr o1) ≠ (∅ : TarskiSet.{u}) := by
    have h := hfeas o1 o2 ho1 ho2 (mem_ne hm)
    rwa [FUNCTOR0.th23 hC1 hC2 F.toBimapStr hcon ho1 ho2] at h
  exact FUNCTOR0.morphMap_contra_mem hC1 hC2 F hcon ho1 ho2 h2ne hm

/-! ## Section 4: Inclusion Functors and Functor Restrictions (`Reg1`–`Reg3`, `Def4`–`Def6`, `Th27`–`Th36`) -/

/-- Cluster registration: for a function-yielding function `f`, `f.(x, y)` is a function. -/
theorem reg_apply2_isFunction {f x y : TarskiSet.{u}}
    (_hf : FUNCT_1.isFunction f)
    (hfy : ∀ z, z ∈ RELAT_1.dom f → FUNCT_1.isFunction (FUNCT_1.apply f z)) :
    FUNCT_1.isFunction (FUNCT_1.apply f (TARSKI.pair x y)) := by
  by_cases h : TARSKI.pair x y ∈ RELAT_1.dom f
  · exact hfy _ h
  · rw [FUNCT_1.apply_of_not_mem h]
    exact FUNCT_1.empty_isFunction

/-- `YELLOW20:27` (`Th27`) — `(incl C).f = f`. -/
theorem th27 {A C : ALTCAT_1.AltCatStr.{u}}
    (_hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (_hAcat : ALTCAT_3.isCategory A)
    (_hCne : C.carrier ≠ (∅ : TarskiSet.{u})) (hCsub : ALTCAT_2.isSubcategory A C)
    {a b f : TarskiSet.{u}} (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (_hab : ALTCAT_1.homSet C.toAltGraph a b ≠ (∅ : TarskiSet.{u}))
    (hf : f ∈ ALTCAT_1.homSet C.toAltGraph a b) :
    FUNCTOR0.morphMap (FUNCTOR0.inclFunctor hCsub.1) a b f = f := by
  unfold FUNCTOR0.morphMap FUNCTOR0.MorphMap FUNCTOR0.inclFunctor
  dsimp only
  rw [MSUALG_3.def1 (ZFMISC_1.th87.mpr ⟨ha, hb⟩)]
  exact FUNCT_1.th18 hf

/-- Cluster registration: `incl C` is id-preserving and comp-preserving. -/
theorem reg_incl_idPreserving_compPreserving {A C : ALTCAT_1.AltCatStr.{u}}
    (_hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAcat : ALTCAT_3.isCategory A)
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u})) (hCsub : ALTCAT_2.isSubcategory A C) :
    FUNCTOR0.isIdPreserving (FUNCTOR0.inclFunctor hCsub.1) ∧
    FUNCTOR0.isCompPreserving (FUNCTOR0.inclFunctor hCsub.1) := by
  have hAne : A.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨c, hc⟩ := XBOOLE_0.th7 hCne
    exact mem_ne (hCsub.1.1 c hc)
  have hCu : ALTCAT_1.isWithUnits C :=
    ALTCAT_2.idInheriting_transitive_withUnits hAcat.2.2 hCsub.1 hCsub.2.1 hCsub.2.2
  refine ⟨?_, ?_⟩
  · intro o ho
    rw [th27 hAne hAcat hCne hCsub ho ho (mem_ne (ALTCAT_1.th19 hCu ho)) (ALTCAT_1.th19 hCu ho),
        FUNCTOR0.th27 hCsub.1 ho, ALTCAT_2.th34 hAcat.2.2 hCsub ho]
  · intro o1 o2 o3 f g ho1 ho2 ho3 hf hg
    have h13 : ALTCAT_1.homSet C.toAltGraph o1 o3 ≠ (∅ : TarskiSet.{u}) :=
      hCsub.2.2 o1 o2 o3 ho1 ho2 ho3 (mem_ne hf) (mem_ne hg)
    have hgf : ALTCAT_1.comp C o1 o2 o3 g f ∈ ALTCAT_1.homSet C.toAltGraph o1 o3 :=
      ALTCAT_1.comp_mem C ho1 ho2 ho3 hg hf h13
    rw [th27 hAne hAcat hCne hCsub ho1 ho2 (mem_ne hf) hf,
        th27 hAne hAcat hCne hCsub ho2 ho3 (mem_ne hg) hg,
        th27 hAne hAcat hCne hCsub ho1 ho3 h13 hgf,
        FUNCTOR0.th27 hCsub.1 ho1, FUNCTOR0.th27 hCsub.1 ho2, FUNCTOR0.th27 hCsub.1 ho3]
    exact ⟨f, g, ALTCAT_2.th31 hCsub.1 ho1 ho2 f hf, ALTCAT_2.th31 hCsub.1 ho2 ho3 g hg,
      rfl, rfl, (ALTCAT_2.th32 hCsub.1 hCsub.2.2 ho1 ho2 ho3 hf hg).symm⟩

/-- Cluster registration: `incl C` is Covariant. -/
theorem reg_incl_Covariant {A C : ALTCAT_1.AltCatStr.{u}} (hCsub : ALTCAT_2.isSubcategory A C) :
    FUNCTOR0.isCovariant (FUNCTOR0.inclFunctor hCsub.1).toBimapStr :=
  FUNCTOR0.inclFunctor_isCovariant hCsub.1

/-- `YELLOW20:def 4` — `incl C` is a covariant `Functor of C, A`. -/
theorem def4_incl_functor {A C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAcat : ALTCAT_3.isCategory A)
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u})) (hCsub : ALTCAT_2.isSubcategory A C) :
    FUNCTOR0.isFunctor (FUNCTOR0.inclFunctor hCsub.1) ∧
    FUNCTOR0.isCovariantFunctor (FUNCTOR0.inclFunctor hCsub.1) := by
  have h1 := reg_incl_idPreserving_compPreserving hAne hAcat hCne hCsub
  have h2 := reg_incl_Covariant hCsub
  exact ⟨⟨FUNCTOR0.inclFunctor_isFeasible hCsub.1, h1.1, Or.inl ⟨h2, h1.2⟩⟩, ⟨h2, h1.2⟩⟩

private theorem compFunctor_compPreserving_cov {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hAt : ALTCAT_1.isTransitive A.toAltGraph)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph)
    (hFfeas : FUNCTOR0.isFeasible F.toBimapStr) (hFcov : FUNCTOR0.isCovariantFunctor F)
    (hGfeas : FUNCTOR0.isFeasible G.toBimapStr) (hGcov : FUNCTOR0.isCovariantFunctor G) :
    FUNCTOR0.isCompPreserving (FUNCTOR0.compFunctor hAne hBne hCne G F hFfeas) := by
  have hFref := FUNCTOR0.Covariant_isReflexive hBne F.toBimapStr hFcov.1
  intro o1 o2 o3 f g ho1 ho2 ho3 hf hg
  have h13 := hAt o1 o2 o3 ho1 ho2 ho3 (mem_ne hf) (mem_ne hg)
  have hgf := ALTCAT_1.comp_mem A ho1 ho2 ho3 hg hf h13
  have hFf := morphMap_cov_mem_feas hAne hBne F hFcov.1 hFfeas ho1 ho2 hf
  have hFg := morphMap_cov_mem_feas hAne hBne F hFcov.1 hFfeas ho2 ho3 hg
  obtain ⟨_, _, _, _, rfl, rfl, hFeq⟩ := hFcov.2 o1 o2 o3 f g ho1 ho2 ho3 hf hg
  obtain ⟨_, _, hGFf, hGFg, rfl, rfl, hGeq⟩ := hGcov.2 _ _ _ _ _
    (FUNCTOR0.objMap_mem hBne F.toBimapStr ho1) (FUNCTOR0.objMap_mem hBne F.toBimapStr ho2)
    (FUNCTOR0.objMap_mem hBne F.toBimapStr ho3) hFf hFg
  rw [FUNCTOR3.th6 hAne hBne hCne hFfeas hFcov.1 hGfeas ho1 ho2 hf,
      FUNCTOR3.th6 hAne hBne hCne hFfeas hFcov.1 hGfeas ho2 ho3 hg,
      FUNCTOR3.th6 hAne hBne hCne hFfeas hFcov.1 hGfeas ho1 ho3 hgf,
      FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho1,
      FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho2,
      FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho3, hFeq]
  exact ⟨_, _, hGFf, hGFg, rfl, rfl, hGeq⟩

private theorem compFunctor_compReversing_cov_contra {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hAt : ALTCAT_1.isTransitive A.toAltGraph)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph)
    (hFfeas : FUNCTOR0.isFeasible F.toBimapStr) (hFcov : FUNCTOR0.isCovariantFunctor F)
    (hGfeas : FUNCTOR0.isFeasible G.toBimapStr) (hGcon : FUNCTOR0.isContravariantFunctor G) :
    FUNCTOR0.isCompReversing (FUNCTOR0.compFunctor hAne hBne hCne G F hFfeas) := by
  have hFref := FUNCTOR0.Covariant_isReflexive hBne F.toBimapStr hFcov.1
  intro o1 o2 o3 f g ho1 ho2 ho3 hf hg
  have h13 := hAt o1 o2 o3 ho1 ho2 ho3 (mem_ne hf) (mem_ne hg)
  have hgf := ALTCAT_1.comp_mem A ho1 ho2 ho3 hg hf h13
  have hFf := morphMap_cov_mem_feas hAne hBne F hFcov.1 hFfeas ho1 ho2 hf
  have hFg := morphMap_cov_mem_feas hAne hBne F hFcov.1 hFfeas ho2 ho3 hg
  obtain ⟨_, _, _, _, rfl, rfl, hFeq⟩ := hFcov.2 o1 o2 o3 f g ho1 ho2 ho3 hf hg
  obtain ⟨_, _, hGFf, hGFg, rfl, rfl, hGeq⟩ := hGcon.2 _ _ _ _ _
    (FUNCTOR0.objMap_mem hBne F.toBimapStr ho1) (FUNCTOR0.objMap_mem hBne F.toBimapStr ho2)
    (FUNCTOR0.objMap_mem hBne F.toBimapStr ho3) hFf hFg
  rw [FUNCTOR3.th6 hAne hBne hCne hFfeas hFcov.1 hGfeas ho1 ho2 hf,
      FUNCTOR3.th6 hAne hBne hCne hFfeas hFcov.1 hGfeas ho2 ho3 hg,
      FUNCTOR3.th6 hAne hBne hCne hFfeas hFcov.1 hGfeas ho1 ho3 hgf,
      FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho1,
      FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho2,
      FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho3, hFeq]
  exact ⟨_, _, hGFf, hGFg, rfl, rfl, hGeq⟩

/-- `YELLOW20:def 5` — `F | C` is a covariant `Functor of C, B` for covariant `F : A → B`. -/
theorem def5_restrict_covariant {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u})) (hCsub : ALTCAT_2.isSubcategory A C)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (hFfun : FUNCTOR0.isFunctor F) (hFcov : FUNCTOR0.isCovariantFunctor F) :
    FUNCTOR0.isFunctor (FUNCTOR0.restrictFunctor hCsub.1 hCne hAne hBne F) ∧
    FUNCTOR0.isCovariantFunctor (FUNCTOR0.restrictFunctor hCsub.1 hCne hAne hBne F) := by
  have hCu := ALTCAT_2.idInheriting_transitive_withUnits hAcat.2.2 hCsub.1 hCsub.2.1 hCsub.2.2
  have hincl := def4_incl_functor hAne hAcat hCne hCsub
  have href := FUNCTOR0.Covariant_isReflexive hAne (FUNCTOR0.inclFunctor hCsub.1).toBimapStr hincl.2.1
  have hcov : FUNCTOR0.isCovariantFunctor (FUNCTOR0.restrictFunctor hCsub.1 hCne hAne hBne F) :=
    ⟨FUNCTOR0.compFunctor_Cov_Cov hCne hAne hBne F (FUNCTOR0.inclFunctor hCsub.1)
      hincl.1.1 hincl.2.1 hFcov.1,
     compFunctor_compPreserving_cov hCne hAne hBne hCsub.2.2 (FUNCTOR0.inclFunctor hCsub.1) F
      hincl.1.1 hincl.2 hFfun.1 hFcov⟩
  exact ⟨⟨FUNCTOR0.compFunctor_feasible hCne hAne hBne F (FUNCTOR0.inclFunctor hCsub.1) hincl.1.1 hFfun.1,
          FUNCTOR0.compFunctor_idPreserving hCne hAne hBne hCu hAcat.2.2 hBcat.2.2 F
            (FUNCTOR0.inclFunctor hCsub.1) hincl.1.1 href hincl.1.2.1 hFfun.2.1,
          Or.inl hcov⟩, hcov⟩

/-- `YELLOW20:def 6` — `F | C` is a contravariant `Functor of C, B` for contravariant `F : A → B`. -/
theorem def6_restrict_contravariant {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u})) (hCsub : ALTCAT_2.isSubcategory A C)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (hFfun : FUNCTOR0.isFunctor F) (hFcon : FUNCTOR0.isContravariantFunctor F) :
    FUNCTOR0.isFunctor (FUNCTOR0.restrictFunctor hCsub.1 hCne hAne hBne F) ∧
    FUNCTOR0.isContravariantFunctor (FUNCTOR0.restrictFunctor hCsub.1 hCne hAne hBne F) := by
  have hCu := ALTCAT_2.idInheriting_transitive_withUnits hAcat.2.2 hCsub.1 hCsub.2.1 hCsub.2.2
  have hincl := def4_incl_functor hAne hAcat hCne hCsub
  have href := FUNCTOR0.Covariant_isReflexive hAne (FUNCTOR0.inclFunctor hCsub.1).toBimapStr hincl.2.1
  have hcon : FUNCTOR0.isContravariantFunctor (FUNCTOR0.restrictFunctor hCsub.1 hCne hAne hBne F) :=
    ⟨FUNCTOR0.compFunctor_Cov_Contra hCne hAne hBne F (FUNCTOR0.inclFunctor hCsub.1)
      hincl.1.1 hincl.2.1 hFcon.1,
     compFunctor_compReversing_cov_contra hCne hAne hBne hCsub.2.2 (FUNCTOR0.inclFunctor hCsub.1) F
      hincl.1.1 hincl.2 hFfun.1 hFcon⟩
  exact ⟨⟨FUNCTOR0.compFunctor_feasible hCne hAne hBne F (FUNCTOR0.inclFunctor hCsub.1) hincl.1.1 hFfun.1,
          FUNCTOR0.compFunctor_idPreserving hCne hAne hBne hCu hAcat.2.2 hBcat.2.2 F
            (FUNCTOR0.inclFunctor hCsub.1) hincl.1.1 href hincl.1.2.1 hFfun.2.1,
          Or.inr hcon⟩, hcon⟩

/-- `YELLOW20:28` (`Th28`) — `(F | C).c = F.a` for `c = a`. -/
theorem th28 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (_hAcat : ALTCAT_3.isCategory A) (_hBcat : ALTCAT_3.isCategory B)
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u})) (hCsub : ALTCAT_2.isSubcategory A C)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    {c : TarskiSet.{u}} (hc : c ∈ C.carrier) :
    FUNCTOR0.objMap (FUNCTOR0.restrictFunctor hCsub.1 hCne hAne hBne F).toBimapStr c =
      FUNCTOR0.objMap F.toBimapStr c := by
  have href := FUNCTOR0.Covariant_isReflexive hAne (FUNCTOR0.inclFunctor hCsub.1).toBimapStr
    (FUNCTOR0.inclFunctor_isCovariant hCsub.1)
  unfold FUNCTOR0.restrictFunctor
  rw [FUNCTOR0.th33 hCne hAne hBne F (FUNCTOR0.inclFunctor hCsub.1)
        (FUNCTOR0.inclFunctor_isFeasible hCsub.1) href hc,
      FUNCTOR0.th27 hCsub.1 hc]

/-- `YELLOW20:29` (`Th29`) — `(F | C).g = F.f` for covariant `F`. -/
theorem th29 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (_hBcat : ALTCAT_3.isCategory B)
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u})) (hCsub : ALTCAT_2.isSubcategory A C)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (hFfun : FUNCTOR0.isFunctor F) (_hFcov : FUNCTOR0.isCovariantFunctor F)
    {c d f : TarskiSet.{u}} (hc : c ∈ C.carrier) (hd : d ∈ C.carrier)
    (hcd : ALTCAT_1.homSet C.toAltGraph c d ≠ (∅ : TarskiSet.{u}))
    (hf : f ∈ ALTCAT_1.homSet C.toAltGraph c d) :
    FUNCTOR0.morphMap (FUNCTOR0.restrictFunctor hCsub.1 hCne hAne hBne F) c d f =
      FUNCTOR0.morphMap F c d f := by
  unfold FUNCTOR0.restrictFunctor
  rw [FUNCTOR3.th6 hCne hAne hBne (FUNCTOR0.inclFunctor_isFeasible hCsub.1)
        (FUNCTOR0.inclFunctor_isCovariant hCsub.1) hFfun.1 hc hd hf,
      FUNCTOR0.th27 hCsub.1 hc, FUNCTOR0.th27 hCsub.1 hd,
      th27 hAne hAcat hCne hCsub hc hd hcd hf]

/-- `YELLOW20:30` (`Th30`) — `(F | C).g = F.f` for contravariant `F`. -/
theorem th30 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (_hBcat : ALTCAT_3.isCategory B)
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u})) (hCsub : ALTCAT_2.isSubcategory A C)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (hFfun : FUNCTOR0.isFunctor F) (_hFcon : FUNCTOR0.isContravariantFunctor F)
    {c d f : TarskiSet.{u}} (hc : c ∈ C.carrier) (hd : d ∈ C.carrier)
    (hcd : ALTCAT_1.homSet C.toAltGraph c d ≠ (∅ : TarskiSet.{u}))
    (hf : f ∈ ALTCAT_1.homSet C.toAltGraph c d) :
    FUNCTOR0.morphMap (FUNCTOR0.restrictFunctor hCsub.1 hCne hAne hBne F) c d f =
      FUNCTOR0.morphMap F c d f := by
  unfold FUNCTOR0.restrictFunctor
  rw [FUNCTOR3.th6 hCne hAne hBne (FUNCTOR0.inclFunctor_isFeasible hCsub.1)
        (FUNCTOR0.inclFunctor_isCovariant hCsub.1) hFfun.1 hc hd hf,
      FUNCTOR0.th27 hCsub.1 hc, FUNCTOR0.th27 hCsub.1 hd,
      th27 hAne hAcat hCne hCsub hc hd hcd hf]

/-- `YELLOW20:31` (`Th31`) — a Covariant one-to-one `BimapStr` is injective on objects. -/
theorem th31 {A B : ALTCAT_1.AltGraph.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.BimapStr A B)
    (hFcov : FUNCTOR0.isCovariant F) (hF11 : FUNCTOR0.isOneToOne F)
    {a b : TarskiSet.{u}} (ha : a ∈ A.carrier) (hb : b ∈ A.carrier)
    (heq : FUNCTOR0.objMap F a = FUNCTOR0.objMap F b) :
    a = b := by
  have hdom : RELAT_1.dom F.ObjectMap = ZFMISC_1.product A.carrier A.carrier :=
    F.objectMap_bif.2.1 (prod_ne hBne hBne)
  have h1 : FUNCT_1.apply F.ObjectMap (TARSKI.pair a a) = FUNCT_1.apply F.ObjectMap (TARSKI.pair b b) := by
    rw [FUNCTOR0.th22 hAne hBne F hFcov ha ha, FUNCTOR0.th22 hAne hBne F hFcov hb hb, heq]
  have hp := hF11 (TARSKI.pair a a) (TARSKI.pair b b)
    (hdom.symm ▸ ZFMISC_1.th87.mpr ⟨ha, ha⟩) (hdom.symm ▸ ZFMISC_1.th87.mpr ⟨hb, hb⟩) h1
  exact (XTUPLE_0.th1 hp).1

/-- `YELLOW20:32` (`Th32`) — a feasible Covariant faithful `FunctorStr` is injective on morphisms. -/
theorem th32 {A B : ALTCAT_1.AltGraph.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.FunctorStr A B)
    (hFcov : FUNCTOR0.isCovariant F.toBimapStr) (hFfeas : FUNCTOR0.isFeasible F.toBimapStr)
    (hFfaith : FUNCTOR0.isFaithful F)
    {a b f g : TarskiSet.{u}} (ha : a ∈ A.carrier) (hb : b ∈ A.carrier)
    (hf : f ∈ ALTCAT_1.homSet A a b) (hg : g ∈ ALTCAT_1.homSet A a b)
    (heq : FUNCTOR0.morphMap F a b f = FUNCTOR0.morphMap F a b g) :
    f = g := by
  have hp : TARSKI.pair a b ∈ ZFMISC_1.product A.carrier A.carrier := ZFMISC_1.th87.mpr ⟨ha, hb⟩
  have hms := (FUNCTOR0.def4 (prod_ne hBne hBne)).mp F.morphMap_untrans
  have h11 : FUNCT_1.isOneToOne (FUNCTOR0.MorphMap F a b) := hFfaith (TARSKI.pair a b) (hms.1.2.symm ▸ hp)
  have hFm := hms.2 (TARSKI.pair a b) hp
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hp_comp : TARSKI.pair a b ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap B.Arrows) :=
    (FUNCTOR0.msComp_isManySortedSet (prod_ne hBne hBne) F.objectMap_bif B.arrows_mss).2.symm ▸ hp
  rw [FUNCT_1.th12 hF_fun.2 B.arrows_mss.1.2 hp_comp,
      FUNCTOR0.th22 hAne hBne F.toBimapStr hFcov ha hb] at hFm
  have hBne_hom : ALTCAT_1.homSet B (FUNCTOR0.objMap F.toBimapStr a) (FUNCTOR0.objMap F.toBimapStr b) ≠
      (∅ : TarskiSet.{u}) :=
    mem_ne (morphMap_cov_mem_feas hAne hBne F hFcov hFfeas ha hb hf)
  have hdom : RELAT_1.dom (FUNCTOR0.MorphMap F a b) = ALTCAT_1.homSet A a b := hFm.2.1 hBne_hom
  exact h11 f g (hdom.symm ▸ hf) (hdom.symm ▸ hg) heq

/-- `YELLOW20:33` (`Th33`) — a Covariant surjective `FunctorStr` is surjective on morphisms. -/
theorem th33 {A B : ALTCAT_1.AltGraph.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.FunctorStr A B)
    (hFcov : FUNCTOR0.isCovariant F.toBimapStr) (hFsurj : FUNCTOR0.isSurjective F)
    {a b f : TarskiSet.{u}} (ha : a ∈ B.carrier) (hb : b ∈ B.carrier)
    (hf : f ∈ ALTCAT_1.homSet B a b) :
    ∃ c d g : TarskiSet.{u},
      c ∈ A.carrier ∧ d ∈ A.carrier ∧
      a = FUNCTOR0.objMap F.toBimapStr c ∧ b = FUNCTOR0.objMap F.toBimapStr d ∧
      ALTCAT_1.homSet A c d ≠ (∅ : TarskiSet.{u}) ∧
      g ∈ ALTCAT_1.homSet A c d ∧ f = FUNCTOR0.morphMap F c d g := by
  have hdom : RELAT_1.dom F.ObjectMap = ZFMISC_1.product A.carrier A.carrier :=
    F.objectMap_bif.2.1 (prod_ne hBne hBne)
  have hab_rng : TARSKI.pair a b ∈ RELAT_1.rng F.ObjectMap :=
    hFsurj.2.symm ▸ ZFMISC_1.th87.mpr ⟨ha, hb⟩
  obtain ⟨p, hp_dom, hp_eq⟩ := (FUNCT_1.def3 F.objectMap_bif.1.1.2).mp hab_rng
  obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp (hdom ▸ hp_dom)
  rw [FUNCTOR0.th22 hAne hBne F.toBimapStr hFcov hc hd] at hp_eq
  have ⟨hca, hdb⟩ := XTUPLE_0.th1 hp_eq
  have hms := (FUNCTOR0.def4 (prod_ne hBne hBne)).mp F.morphMap_untrans
  have hcd : TARSKI.pair c d ∈ ZFMISC_1.product A.carrier A.carrier := ZFMISC_1.th87.mpr ⟨hc, hd⟩
  have hfull := hFsurj.1 (TARSKI.pair c d) hcd
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hp_comp : TARSKI.pair c d ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap B.Arrows) :=
    (FUNCTOR0.msComp_isManySortedSet (prod_ne hBne hBne) F.objectMap_bif B.arrows_mss).2.symm ▸ hcd
  rw [FUNCT_1.th12 hF_fun.2 B.arrows_mss.1.2 hp_comp,
      FUNCTOR0.th22 hAne hBne F.toBimapStr hFcov hc hd, ← hca, ← hdb] at hfull
  have hFm := hms.2 (TARSKI.pair c d) hcd
  rw [FUNCT_1.th12 hF_fun.2 B.arrows_mss.1.2 hp_comp,
      FUNCTOR0.th22 hAne hBne F.toBimapStr hFcov hc hd, ← hca, ← hdb] at hFm
  have hf' : f ∈ RELAT_1.rng (FUNCT_1.apply F.MorphMap (TARSKI.pair c d)) := by
    rw [hfull]; exact hf
  obtain ⟨g, hg_dom, hg_eq⟩ := (FUNCT_1.def3 hFm.1.1.2).mp hf'
  have hgA : g ∈ ALTCAT_1.homSet A c d := by
    have hdom_eq := hFm.2.1 (mem_ne hf); rwa [hdom_eq] at hg_dom
  exact ⟨c, d, g, hc, hd, hca, hdb, mem_ne hgA, hgA, hg_eq⟩

/-- `YELLOW20:34` (`Th34`) — a Contravariant one-to-one `BimapStr` is injective on objects. -/
theorem th34 {A B : ALTCAT_1.AltGraph.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.BimapStr A B)
    (hFcon : FUNCTOR0.isContravariant F) (hF11 : FUNCTOR0.isOneToOne F)
    {a b : TarskiSet.{u}} (ha : a ∈ A.carrier) (hb : b ∈ A.carrier)
    (heq : FUNCTOR0.objMap F a = FUNCTOR0.objMap F b) :
    a = b := by
  have hdom : RELAT_1.dom F.ObjectMap = ZFMISC_1.product A.carrier A.carrier :=
    F.objectMap_bif.2.1 (prod_ne hBne hBne)
  have h1 : FUNCT_1.apply F.ObjectMap (TARSKI.pair a a) = FUNCT_1.apply F.ObjectMap (TARSKI.pair b b) := by
    rw [FUNCTOR0.th23 hAne hBne F hFcon ha ha, FUNCTOR0.th23 hAne hBne F hFcon hb hb, heq]
  have hp := hF11 (TARSKI.pair a a) (TARSKI.pair b b)
    (hdom.symm ▸ ZFMISC_1.th87.mpr ⟨ha, ha⟩) (hdom.symm ▸ ZFMISC_1.th87.mpr ⟨hb, hb⟩) h1
  exact (XTUPLE_0.th1 hp).1

/-- `YELLOW20:35` (`Th35`) — a feasible Contravariant faithful `FunctorStr` is injective on
morphisms. -/
theorem th35 {A B : ALTCAT_1.AltGraph.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.FunctorStr A B)
    (hFcon : FUNCTOR0.isContravariant F.toBimapStr) (hFfeas : FUNCTOR0.isFeasible F.toBimapStr)
    (hFfaith : FUNCTOR0.isFaithful F)
    {a b f g : TarskiSet.{u}} (ha : a ∈ A.carrier) (hb : b ∈ A.carrier)
    (hf : f ∈ ALTCAT_1.homSet A a b) (hg : g ∈ ALTCAT_1.homSet A a b)
    (heq : FUNCTOR0.morphMap F a b f = FUNCTOR0.morphMap F a b g) :
    f = g := by
  have hp : TARSKI.pair a b ∈ ZFMISC_1.product A.carrier A.carrier := ZFMISC_1.th87.mpr ⟨ha, hb⟩
  have hms := (FUNCTOR0.def4 (prod_ne hBne hBne)).mp F.morphMap_untrans
  have h11 : FUNCT_1.isOneToOne (FUNCTOR0.MorphMap F a b) := hFfaith (TARSKI.pair a b) (hms.1.2.symm ▸ hp)
  have hFm := hms.2 (TARSKI.pair a b) hp
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hp_comp : TARSKI.pair a b ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap B.Arrows) :=
    (FUNCTOR0.msComp_isManySortedSet (prod_ne hBne hBne) F.objectMap_bif B.arrows_mss).2.symm ▸ hp
  rw [FUNCT_1.th12 hF_fun.2 B.arrows_mss.1.2 hp_comp,
      FUNCTOR0.th23 hAne hBne F.toBimapStr hFcon ha hb] at hFm
  have hBne_hom : ALTCAT_1.homSet B (FUNCTOR0.objMap F.toBimapStr b) (FUNCTOR0.objMap F.toBimapStr a) ≠
      (∅ : TarskiSet.{u}) :=
    mem_ne (morphMap_contra_mem_feas hAne hBne F hFcon hFfeas ha hb hf)
  have hdom : RELAT_1.dom (FUNCTOR0.MorphMap F a b) = ALTCAT_1.homSet A a b := hFm.2.1 hBne_hom
  exact h11 f g (hdom.symm ▸ hf) (hdom.symm ▸ hg) heq

/-- `YELLOW20:36` (`Th36`) — a Contravariant surjective `FunctorStr` is surjective on morphisms. -/
theorem th36 {A B : ALTCAT_1.AltGraph.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.FunctorStr A B)
    (hFcon : FUNCTOR0.isContravariant F.toBimapStr) (hFsurj : FUNCTOR0.isSurjective F)
    {a b f : TarskiSet.{u}} (ha : a ∈ B.carrier) (hb : b ∈ B.carrier)
    (hf : f ∈ ALTCAT_1.homSet B a b) :
    ∃ c d g : TarskiSet.{u},
      c ∈ A.carrier ∧ d ∈ A.carrier ∧
      b = FUNCTOR0.objMap F.toBimapStr c ∧ a = FUNCTOR0.objMap F.toBimapStr d ∧
      ALTCAT_1.homSet A c d ≠ (∅ : TarskiSet.{u}) ∧
      g ∈ ALTCAT_1.homSet A c d ∧ f = FUNCTOR0.morphMap F c d g := by
  have hdom : RELAT_1.dom F.ObjectMap = ZFMISC_1.product A.carrier A.carrier :=
    F.objectMap_bif.2.1 (prod_ne hBne hBne)
  have hab_rng : TARSKI.pair a b ∈ RELAT_1.rng F.ObjectMap :=
    hFsurj.2.symm ▸ ZFMISC_1.th87.mpr ⟨ha, hb⟩
  obtain ⟨p, hp_dom, hp_eq⟩ := (FUNCT_1.def3 F.objectMap_bif.1.1.2).mp hab_rng
  obtain ⟨c, d, hc, hd, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp (hdom ▸ hp_dom)
  rw [FUNCTOR0.th23 hAne hBne F.toBimapStr hFcon hc hd] at hp_eq
  have ⟨hda, hcb⟩ := XTUPLE_0.th1 hp_eq
  have hms := (FUNCTOR0.def4 (prod_ne hBne hBne)).mp F.morphMap_untrans
  have hcd : TARSKI.pair c d ∈ ZFMISC_1.product A.carrier A.carrier := ZFMISC_1.th87.mpr ⟨hc, hd⟩
  have hfull := hFsurj.1 (TARSKI.pair c d) hcd
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hp_comp : TARSKI.pair c d ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap B.Arrows) :=
    (FUNCTOR0.msComp_isManySortedSet (prod_ne hBne hBne) F.objectMap_bif B.arrows_mss).2.symm ▸ hcd
  rw [FUNCT_1.th12 hF_fun.2 B.arrows_mss.1.2 hp_comp,
      FUNCTOR0.th23 hAne hBne F.toBimapStr hFcon hc hd, ← hda, ← hcb] at hfull
  have hFm := hms.2 (TARSKI.pair c d) hcd
  rw [FUNCT_1.th12 hF_fun.2 B.arrows_mss.1.2 hp_comp,
      FUNCTOR0.th23 hAne hBne F.toBimapStr hFcon hc hd, ← hda, ← hcb] at hFm
  have hf' : f ∈ RELAT_1.rng (FUNCT_1.apply F.MorphMap (TARSKI.pair c d)) := by
    rw [hfull]; exact hf
  obtain ⟨g, hg_dom, hg_eq⟩ := (FUNCT_1.def3 hFm.1.1.2).mp hf'
  have hgA : g ∈ ALTCAT_1.homSet A c d := by
    have hdom_eq := hFm.2.1 (mem_ne hf); rwa [hdom_eq] at hg_dom
  exact ⟨c, d, g, hc, hd, hcb, hda, mem_ne hgA, hgA, hg_eq⟩

/-! ## Section 5: Isomorphisms under Arbitrary Functor (`Def7`–`Def8`, `Th37`–`Th57`) -/

/-- `YELLOW20:def 7` — `A', B' are_isomorphic_under F`. -/
def areIsomorphicUnder {A B : ALTCAT_1.AltCatStr.{u}}
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (A' B' : ALTCAT_1.AltCatStr.{u}) : Prop :=
  ALTCAT_2.isSubcategory A A' ∧ ALTCAT_2.isSubcategory B B' ∧
  ∃ G : FUNCTOR0.FunctorStr A'.toAltGraph B'.toAltGraph,
    FUNCTOR0.isFunctor G ∧ FUNCTOR0.isCovariantFunctor G ∧ FUNCTOR0.isBijective G ∧
    (∀ a, a ∈ A'.carrier → FUNCTOR0.objMap G.toBimapStr a = FUNCTOR0.objMap F.toBimapStr a) ∧
    ∀ b c, b ∈ A'.carrier → c ∈ A'.carrier →
      ALTCAT_1.homSet A'.toAltGraph b c ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet A'.toAltGraph b c →
        FUNCTOR0.morphMap G b c f = FUNCTOR0.morphMap F b c f

/-- `YELLOW20:def 8` — `A', B' are_anti-isomorphic_under F`. -/
def areAntiIsomorphicUnder {A B : ALTCAT_1.AltCatStr.{u}}
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (A' B' : ALTCAT_1.AltCatStr.{u}) : Prop :=
  ALTCAT_2.isSubcategory A A' ∧ ALTCAT_2.isSubcategory B B' ∧
  ∃ G : FUNCTOR0.FunctorStr A'.toAltGraph B'.toAltGraph,
    FUNCTOR0.isFunctor G ∧ FUNCTOR0.isContravariantFunctor G ∧ FUNCTOR0.isBijective G ∧
    (∀ a, a ∈ A'.carrier → FUNCTOR0.objMap G.toBimapStr a = FUNCTOR0.objMap F.toBimapStr a) ∧
    ∀ b c, b ∈ A'.carrier → c ∈ A'.carrier →
      ALTCAT_1.homSet A'.toAltGraph b c ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ ALTCAT_1.homSet A'.toAltGraph b c →
        FUNCTOR0.morphMap G b c f = FUNCTOR0.morphMap F b c f

/-- `YELLOW20:37` (`Th37`) — `A1, B1 are_isomorphic_under F → A1, B1 are_isomorphic`. -/
theorem th37 {A B A1 B1 : ALTCAT_1.AltCatStr.{u}}
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (h : areIsomorphicUnder F A1 B1) :
    FUNCTOR0.areIsomorphic A1 B1 := by
  obtain ⟨_, _, G, hGfun, hGcov, hGbij, _, _⟩ := h
  exact ⟨G, hGfun, hGbij, hGcov⟩

/-- `YELLOW20:38` (`Th38`) — `A1, B1 are_anti-isomorphic_under F → A1, B1 are_anti-isomorphic`. -/
theorem th38 {A B A1 B1 : ALTCAT_1.AltCatStr.{u}}
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (h : areAntiIsomorphicUnder F A1 B1) :
    FUNCTOR0.areAntiIsomorphic A1 B1 := by
  obtain ⟨_, _, G, hGfun, hGcon, hGbij, _, _⟩ := h
  exact ⟨G, hGfun, hGbij, hGcon⟩

/-- `YELLOW20:39` (`Th39`) — if `A, B are_isomorphic_under F` for covariant `F`, then `F` is
bijective. -/
theorem th39 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (hFfun : FUNCTOR0.isFunctor F) (hFcov : FUNCTOR0.isCovariantFunctor F)
    (h : areIsomorphicUnder F A B) :
    FUNCTOR0.isBijective F := by
  obtain ⟨_, _, G, hGfun, hGcov, hGbij, hobj, hmor⟩ := h
  have hFG : F = G := YELLOW18.th1 hAne hBne hAcat hBcat hFfun hFcov hGfun hGcov
    (fun a ha => (hobj a ha).symm) (fun a b ha hb hab f hf => (hmor a b ha hb hab f hf).symm)
  exact hFG ▸ hGbij

/-- `YELLOW20:40` (`Th40`) — if `A, B are_anti-isomorphic_under F` for contravariant `F`,
then `F` is bijective. -/
theorem th40 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (hFfun : FUNCTOR0.isFunctor F) (hFcon : FUNCTOR0.isContravariantFunctor F)
    (h : areAntiIsomorphicUnder F A B) :
    FUNCTOR0.isBijective F := by
  obtain ⟨_, _, G, hGfun, hGcon, hGbij, hobj, hmor⟩ := h
  have hFG : F = G := YELLOW18.th2 hAne hBne hAcat hBcat hFfun hFcon hGfun hGcon
    (fun a ha => (hobj a ha).symm) (fun a b ha hb hab f hf => (hmor a b ha hb hab f hf).symm)
  exact hFG ▸ hGbij

/-- `YELLOW20:41` (`Th41`) — a bijective covariant functor `F : A → B` gives
`A, B are_isomorphic_under F`. -/
theorem th41 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (hFfun : FUNCTOR0.isFunctor F) (hFcov : FUNCTOR0.isCovariantFunctor F)
    (hFbij : FUNCTOR0.isBijective F) :
    areIsomorphicUnder F A B :=
  ⟨⟨ALTCAT_2.th20 A, fun _ ho => ALTCAT_1.th19 hAcat.2.2 ho, hAcat.1⟩,
   ⟨ALTCAT_2.th20 B, fun _ ho => ALTCAT_1.th19 hBcat.2.2 ho, hBcat.1⟩,
   F, hFfun, hFcov, hFbij, fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

/-- `YELLOW20:42` (`Th42`) — a bijective contravariant functor `F : A → B` gives
`A, B are_anti-isomorphic_under F`. -/
theorem th42 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (hFfun : FUNCTOR0.isFunctor F) (hFcon : FUNCTOR0.isContravariantFunctor F)
    (hFbij : FUNCTOR0.isBijective F) :
    areAntiIsomorphicUnder F A B :=
  ⟨⟨ALTCAT_2.th20 A, fun _ ho => ALTCAT_1.th19 hAcat.2.2 ho, hAcat.1⟩,
   ⟨ALTCAT_2.th20 B, fun _ ho => ALTCAT_1.th19 hBcat.2.2 ho, hBcat.1⟩,
   F, hFfun, hFcon, hFbij, fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

/-- `YELLOW20:43` (`Th43`) — for any non-empty subcategory `B` of `A`,
`B, B are_isomorphic_under id A`. -/
theorem th43 {A B : ALTCAT_1.AltCatStr.{u}}
    (_hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAcat : ALTCAT_3.isCategory A)
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u})) (hBsub : ALTCAT_2.isSubcategory A B) :
    areIsomorphicUnder (FUNCTOR0.idFunctor A.toAltGraph) B B := by
  have hBu := ALTCAT_2.idInheriting_transitive_withUnits hAcat.2.2 hBsub.1 hBsub.2.1 hBsub.2.2
  have hid := FUNCTOR0.idFunctor_idPreserving_compPreserving hBne hBsub.2.2 hBu
  refine ⟨hBsub, hBsub, FUNCTOR0.idFunctor B.toAltGraph, hid.2.2.1, hid.2.2.2,
    FUNCTOR0.idFunctor_isBijective B.toAltGraph, ?_, ?_⟩
  · intro a ha
    rw [FUNCTOR0.th29 ha, FUNCTOR0.th29 (hBsub.1.1 a ha)]
  · intro b c hb hc _ f hf
    rw [FUNCTOR0.th30 hb hc hf,
        FUNCTOR0.th30 (hBsub.1.1 b hb) (hBsub.1.1 c hc) (ALTCAT_2.th31 hBsub.1 hb hc f hf)]

/-- `YELLOW20:44` (`Th44`) — `f ⊆ g → ~f ⊆ ~g`. -/
theorem th44 {f g : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) (hsub : f ⊆ g) :
    FUNCT_4.swapDom f ⊆ FUNCT_4.swapDom g := by
  have hsf := FUNCT_4.swapDom_isFunction f
  have hsg := FUNCT_4.swapDom_isFunction g
  intro z hz
  obtain ⟨p, v, rfl⟩ := hsf.1 z hz
  have ⟨hp, hv⟩ := (FUNCT_1.th1 hsf.2).mp hz
  obtain ⟨y, x, rfl, hxy⟩ := ((FUNCT_4.def2 f).1 p).mp hp
  have hxy_f : TARSKI.pair (TARSKI.pair y x) (FUNCT_1.apply f (TARSKI.pair y x)) ∈ f :=
    (FUNCT_1.th1 hf.2).mpr ⟨hxy, rfl⟩
  have hxy_g : TARSKI.pair (TARSKI.pair y x) (FUNCT_1.apply f (TARSKI.pair y x)) ∈ g :=
    hsub _ hxy_f
  have ⟨hxy_domg, heq_fg⟩ := (FUNCT_1.th1 hg.2).mp hxy_g
  have hpg : TARSKI.pair x y ∈ RELAT_1.dom (FUNCT_4.swapDom g) :=
    ((FUNCT_4.def2 g).1 _).mpr ⟨y, x, rfl, hxy_domg⟩
  refine (FUNCT_1.th1 hsg.2).mpr ⟨hpg, ?_⟩
  rw [hv, FUNCT_4.th43 hp, FUNCT_4.th43 hpg, heq_fg]

/-- `YELLOW20:45` (`Th45`) — if `dom f` is a relation and `~f ⊆ ~g`, then `f ⊆ g`. -/
theorem th45 {f g : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hrel : RELAT_1.isRelation (RELAT_1.dom f))
    (hsub : FUNCT_4.swapDom f ⊆ FUNCT_4.swapDom g) :
    f ⊆ g := by
  have hsf := FUNCT_4.swapDom_isFunction f
  have hsg := FUNCT_4.swapDom_isFunction g
  intro z hz
  obtain ⟨p, v, rfl⟩ := hf.1 z hz
  have ⟨hp, hv⟩ := (FUNCT_1.th1 hf.2).mp hz
  obtain ⟨x, y, rfl⟩ := hrel p hp
  have hpf : TARSKI.pair y x ∈ RELAT_1.dom (FUNCT_4.swapDom f) :=
    ((FUNCT_4.def2 f).1 _).mpr ⟨x, y, rfl, hp⟩
  have hsf_mem : TARSKI.pair (TARSKI.pair y x) v ∈ FUNCT_4.swapDom f :=
    (FUNCT_1.th1 hsf.2).mpr ⟨hpf, by rw [FUNCT_4.th43 hpf, hv]⟩
  have hsg_mem := hsub _ hsf_mem
  have ⟨hpg, hvg⟩ := (FUNCT_1.th1 hsg.2).mp hsg_mem
  obtain ⟨y', x', heq, hxy_g⟩ := ((FUNCT_4.def2 g).1 _).mp hpg
  have ⟨hy, hx⟩ := XTUPLE_0.th1 heq
  subst hy; subst hx
  refine (FUNCT_1.th1 hg.2).mpr ⟨hxy_g, ?_⟩
  rw [hvg, FUNCT_4.th43 hpg]

/-- `YELLOW20:46` (`Th46`) — for many-sorted sets `A` on `[:I, I:]` and `B` on `[:J, J:]`,
`A cc= B → ~A cc= ~B`. -/
theorem th46 {I J A B : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet (ZFMISC_1.product I I) A)
    (hB : PBOOLE.isManySortedSet (ZFMISC_1.product J J) B)
    (hcc : ALTCAT_2.ccSub A B) :
    ALTCAT_2.ccSub (FUNCT_4.swapDom A) (FUNCT_4.swapDom B) := by
  have hA' : PBOOLE.isManySortedSet (ZFMISC_1.product I I) (FUNCT_4.swapDom A) :=
    ⟨FUNCT_4.swapDom_isFunction A, FUNCT_4.th46 hA.2⟩
  have hB' : PBOOLE.isManySortedSet (ZFMISC_1.product J J) (FUNCT_4.swapDom B) :=
    ⟨FUNCT_4.swapDom_isFunction B, FUNCT_4.th46 hB.2⟩
  have ⟨hdom_sub, hval_sub⟩ := (ALTCAT_2.def2 hA hB).mp hcc
  refine (ALTCAT_2.def2 hA' hB').mpr ⟨hdom_sub, fun p hp => ?_⟩
  obtain ⟨y, x, hy, hx, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
  have hxy : TARSKI.pair x y ∈ ZFMISC_1.product I I := ZFMISC_1.th87.mpr ⟨hx, hy⟩
  have hpxA : TARSKI.pair y x ∈ RELAT_1.dom (FUNCT_4.swapDom A) := hA'.2.symm ▸ hp
  have hpxB : TARSKI.pair y x ∈ RELAT_1.dom (FUNCT_4.swapDom B) := hB'.2.symm ▸ hdom_sub _ hp
  rw [FUNCT_4.th43 hpxA, FUNCT_4.th43 hpxB]
  exact hval_sub (TARSKI.pair x y) hxy

/-- `YELLOW20:47` (`Th47`) — if `B` is a transitive non-empty `SubCatStr` of `A`, then
`B opp` is a `SubCatStr` of `A opp`. -/
theorem th47 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAt : ALTCAT_1.isTransitive A.toAltGraph)
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u})) (hBt : ALTCAT_1.isTransitive B.toAltGraph)
    (hSub : ALTCAT_2.isSubCatStr A B) :
    ALTCAT_2.isSubCatStr (YELLOW18.opp A hAne hAt) (YELLOW18.opp B hBne hBt) := by
  have hAop := YELLOW18.opp_spec hAne hAt
  have hBop := YELLOW18.opp_spec hBne hBt
  have hA9 := (YELLOW18.th9 hAne hAt hAop.1 hAop.2.1).mp hAop.2.2
  have hB9 := (YELLOW18.th9 hBne hBt hBop.1 hBop.2.1).mp hBop.2.2
  have hcar : (YELLOW18.opp B hBne hBt).carrier ⊆ (YELLOW18.opp A hAne hAt).carrier := by
    rw [hB9.1, hA9.1]; exact hSub.1
  have harr : ALTCAT_2.ccSub (YELLOW18.opp B hBne hBt).Arrows (YELLOW18.opp A hAne hAt).Arrows := by
    refine (ALTCAT_2.def2 (YELLOW18.opp B hBne hBt).arrows_mss (YELLOW18.opp A hAne hAt).arrows_mss).mpr ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      exact ZFMISC_1.th87.mpr ⟨hcar x hx, hcar y hy⟩
    · intro p hp
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      have hxB : x ∈ B.carrier := hB9.1 ▸ hx
      have hyB : y ∈ B.carrier := hB9.1 ▸ hy
      have hxA : x ∈ A.carrier := hSub.1 x hxB
      have hyA : y ∈ A.carrier := hSub.1 y hyB
      change ALTCAT_1.homSet (YELLOW18.opp B hBne hBt).toAltGraph x y ⊆
        ALTCAT_1.homSet (YELLOW18.opp A hAne hAt).toAltGraph x y
      rw [← (hB9.2 y x x hyB hxB hxB).1, ← (hA9.2 y x x hyA hxA hxA).1]
      exact ALTCAT_2.th31 hSub hyB hxB
  have hcomp : ALTCAT_2.ccSub (YELLOW18.opp B hBne hBt).Comp (YELLOW18.opp A hAne hAt).Comp := by
    refine (ALTCAT_2.def2 (YELLOW18.opp B hBne hBt).comp_bin.1 (YELLOW18.opp A hAne hAt).comp_bin.1).mpr ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨q, c, hq, hc, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hq
      exact ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hcar a ha, hcar b hb⟩, hcar c hc⟩
    · intro p hp
      obtain ⟨q, c, hq, hc, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hq
      have haB : a ∈ B.carrier := hB9.1 ▸ ha
      have hbB : b ∈ B.carrier := hB9.1 ▸ hb
      have hcB : c ∈ B.carrier := hB9.1 ▸ hc
      have haA : a ∈ A.carrier := hSub.1 a haB
      have hbA : b ∈ A.carrier := hSub.1 b hbB
      have hcA : c ∈ A.carrier := hSub.1 c hcB
      have hfnB := (YELLOW18.opp B hBne hBt).comp_bin.2 _ hp
      have hfnA := (YELLOW18.opp A hAne hAt).comp_bin.2 _
        (ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hcar a ha, hcar b hb⟩, hcar c hc⟩)
      intro z hz
      obtain ⟨u, v, hu, _hv, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp (hfnB.1.2 z hz)
      have hbr2B := (ALTCAT_1.brace2_spec (I := (YELLOW18.opp B hBne hBt).carrier)
        (G := (YELLOW18.opp B hBne hBt).Arrows) (H := (YELLOW18.opp B hBne hBt).Arrows)).2 a b c ha hb hc
      have hbr1B := (ALTCAT_1.brace1_spec (I := (YELLOW18.opp B hBne hBt).carrier)
        (G := (YELLOW18.opp B hBne hBt).Arrows)).2 a b c ha hb hc
      change u ∈ FUNCT_1.apply (ALTCAT_1.brace2 _ _ _) (XTUPLE_0.triple a b c) at hu
      rw [hbr2B] at hu
      obtain ⟨g, f, hgBop, hfBop, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hu
      have hgB : g ∈ ALTCAT_1.homSet B.toAltGraph c b := ((hB9.2 c b a hcB hbB haB).1).symm ▸ hgBop
      have hfB : f ∈ ALTCAT_1.homSet B.toAltGraph b a := ((hB9.2 b a c hbB haB hcB).1).symm ▸ hfBop
      have hgA : g ∈ ALTCAT_1.homSet A.toAltGraph c b := ALTCAT_2.th31 hSub hcB hbB g hgB
      have hfA : f ∈ ALTCAT_1.homSet A.toAltGraph b a := ALTCAT_2.th31 hSub hbB haB f hfB
      have hgAop : g ∈ ALTCAT_1.homSet (YELLOW18.opp A hAne hAt).toAltGraph b c :=
        ((hA9.2 c b a hcA hbA haA).1) ▸ hgA
      have hfAop : f ∈ ALTCAT_1.homSet (YELLOW18.opp A hAne hAt).toAltGraph a b :=
        ((hA9.2 b a c hbA haA hcA).1) ▸ hfA
      have hv_eq : v = ALTCAT_1.comp (YELLOW18.opp B hBne hBt) a b c g f :=
        ((FUNCT_1.th1 hfnB.1.1.2).mp hz).2
      have hcomp_eq : ALTCAT_1.comp (YELLOW18.opp B hBne hBt) a b c g f =
          ALTCAT_1.comp (YELLOW18.opp A hAne hAt) a b c g f := by
        rw [(hB9.2 c b a hcB hbB haB).2 (mem_ne hgB) (mem_ne hfB) g f hgB hfB,
            (hA9.2 c b a hcA hbA haA).2 (mem_ne hgA) (mem_ne hfA) g f hgA hfA]
        exact (ALTCAT_2.th32 hSub hBt hcB hbB haB hgB hfB).symm
      have hdomA : RELAT_1.dom (ALTCAT_1.compAt (YELLOW18.opp A hAne hAt) a b c) =
          ZFMISC_1.product (ALTCAT_1.homSet (YELLOW18.opp A hAne hAt).toAltGraph b c)
            (ALTCAT_1.homSet (YELLOW18.opp A hAne hAt).toAltGraph a b) :=
        (ALTCAT_1.compAt_dom_rng hAop.2.1 (hcar a ha) (hcar b hb) (hcar c hc)).1
      have hgf_dom : TARSKI.pair g f ∈ RELAT_1.dom (ALTCAT_1.compAt (YELLOW18.opp A hAne hAt) a b c) :=
        hdomA.symm ▸ ZFMISC_1.th87.mpr ⟨hgAop, hfAop⟩
      exact (FUNCT_1.th1 hfnA.1.1.2).mpr ⟨hgf_dom, hv_eq.trans hcomp_eq⟩
  exact ⟨hcar, harr, hcomp⟩

/-- `YELLOW20:48` (`Th48`) — if `B` is a non-empty subcategory of category `A`, then
`B opp` is a subcategory of `A opp`. -/
theorem th48 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAcat : ALTCAT_3.isCategory A)
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u})) (hBsub : ALTCAT_2.isSubcategory A B) :
    ALTCAT_2.isSubcategory (YELLOW18.opp A hAne hAcat.1) (YELLOW18.opp B hBne hBsub.2.2) := by
  have hAop := YELLOW18.opp_spec hAne hAcat.1
  have hBop := YELLOW18.opp_spec hBne hBsub.2.2
  have hAop_cat := YELLOW18.opp_isCategory hAne hAcat
  have hBcat : ALTCAT_3.isCategory B := subcategory_isCategory hAcat hBsub
  have hBop_cat := YELLOW18.opp_isCategory hBne hBcat
  refine ⟨th47 hAne hAcat.1 hBne hBsub.2.2 hBsub.1, ?_, hBop.2.1⟩
  intro o ho
  have hoB : o ∈ B.carrier := ((YELLOW18.th9 hBne hBsub.2.2 hBop.1 hBop.2.1).mp hBop.2.2).1 ▸ ho
  have hoA : o ∈ A.carrier := hBsub.1.1 o hoB
  rw [← YELLOW18.th10 hAne hAop.1 hAcat hAop_cat hAop.2.2 hoA,
      ← ALTCAT_2.th34 hAcat.2.2 hBsub hoB,
      YELLOW18.th10 hBne hBop.1 hBcat hBop_cat hBop.2.2 hoB]
  exact ALTCAT_1.th19 hBop_cat.2.2 ho

/-- `YELLOW20:49` (`Th49`) — for any non-empty subcategory `B` of `A`,
`B, B opp are_anti-isomorphic_under dualizing-func(A, A opp)`. -/
theorem th49 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hAcat : ALTCAT_3.isCategory A)
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u})) (hBsub : ALTCAT_2.isSubcategory A B) :
    areAntiIsomorphicUnder
      (YELLOW18.dualizingFunc hAne (YELLOW18.opp_spec hAne hAcat.1).1
        hAcat (YELLOW18.opp_isCategory hAne hAcat) (YELLOW18.opp_spec hAne hAcat.1).2.2)
      B (YELLOW18.opp B hBne hBsub.2.2) := by
  have hAop := YELLOW18.opp_spec hAne hAcat.1
  have hBop := YELLOW18.opp_spec hBne hBsub.2.2
  have hBcat : ALTCAT_3.isCategory B := subcategory_isCategory hAcat hBsub
  have hBop_cat := YELLOW18.opp_isCategory hBne hBcat
  let G := YELLOW18.dualizingFunc hBne hBop.1 hBcat hBop_cat hBop.2.2
  have hGsp := YELLOW18.dualizingFunc_spec hBne hBop.1 hBcat hBop_cat hBop.2.2
  have hFsp := YELLOW18.dualizingFunc_spec hAne hAop.1 hAcat (YELLOW18.opp_isCategory hAne hAcat) hAop.2.2
  have hGbij : FUNCTOR0.isBijective G :=
    YELLOW18.reg_dualizingFunc_opp_bijective hBne hBcat
  refine ⟨hBsub, th48 hAne hAcat hBne hBsub, G, hGsp.1, hGsp.2.1, hGbij, ?_, ?_⟩
  · intro a ha
    rw [hGsp.2.2.1 a ha, hFsp.2.2.1 a (hBsub.1.1 a ha)]
  · intro b c hb hc hbc f hf
    have hfA := ALTCAT_2.th31 hBsub.1 hb hc f hf
    rw [hGsp.2.2.2 b c hb hc hbc f hf,
        hFsp.2.2.2 b c (hBsub.1.1 b hb) (hBsub.1.1 c hc) (mem_ne hfA) f hfA]

/-- `YELLOW20:50` (`Th50`) — symmetry of `are_isomorphic_under` with `F"` (covariant). -/
theorem th50 {A1 A2 B1 B2 : ALTCAT_1.AltCatStr.{u}}
    (hA1ne : A1.carrier ≠ (∅ : TarskiSet.{u})) (hA2ne : A2.carrier ≠ (∅ : TarskiSet.{u}))
    (hA1cat : ALTCAT_3.isCategory A1) (hA2cat : ALTCAT_3.isCategory A2)
    (F : FUNCTOR0.FunctorStr A1.toAltGraph A2.toAltGraph)
    (hFfun : FUNCTOR0.isFunctor F) (hFcov : FUNCTOR0.isCovariantFunctor F)
    (hFbij : FUNCTOR0.isBijective F)
    (hB1ne : B1.carrier ≠ (∅ : TarskiSet.{u})) (_hB1sub : ALTCAT_2.isSubcategory A1 B1)
    (hB2ne : B2.carrier ≠ (∅ : TarskiSet.{u})) (_hB2sub : ALTCAT_2.isSubcategory A2 B2)
    (hiso : areIsomorphicUnder F B1 B2) :
    areIsomorphicUnder (FUNCTOR0.invFunctor hA1ne hA2ne F hFbij) B2 B1 := by
  obtain ⟨hB1s, hB2s, G, hGfun, hGcov, hGbij, hGobj, hGmor⟩ := hiso
  have hB1cat : ALTCAT_3.isCategory B1 := subcategory_isCategory hA1cat hB1s
  have hB2cat : ALTCAT_3.isCategory B2 := subcategory_isCategory hA2cat hB2s
  let Gi := FUNCTOR0.invFunctor hB1ne hB2ne G hGbij
  have hGi_bf := FUNCTOR0.th35 hB1ne hB2ne G hGfun.1 hGbij
  have hGi_cov : FUNCTOR0.isCovariant Gi.toBimapStr :=
    FUNCTOR0.th38 hB1ne hB2ne G hGbij hGcov.1
  have hGi_all := FUNCTOR0.th48 hB1ne hB2ne hB1cat.1 hB2cat.1 hB1cat.2.2 hB2cat.2.2 G hGfun hGcov hGbij
  have hFi_bf := FUNCTOR0.th35 hA1ne hA2ne F hFfun.1 hFbij
  have hFi_cov : FUNCTOR0.isCovariant (FUNCTOR0.invFunctor hA1ne hA2ne F hFbij).toBimapStr :=
    FUNCTOR0.th38 hA1ne hA2ne F hFbij hFcov.1
  have hFref := FUNCTOR0.Covariant_isReflexive hA2ne F.toBimapStr hFcov.1
  have hFcoref := FUNCTOR0.th44 F.toBimapStr hFcov.1 hFbij.2.2
  have hGref := FUNCTOR0.Covariant_isReflexive hB2ne G.toBimapStr hGcov.1
  have hGcoref := FUNCTOR0.th44 G.toBimapStr hGcov.1 hGbij.2.2
  refine ⟨hB2s, hB1s, Gi, hGi_all.1, hGi_all.2.2, hGi_all.2.1, ?_, ?_⟩
  · intro b hb
    have hGb : FUNCTOR0.objMap Gi.toBimapStr b ∈ B1.carrier := FUNCTOR0.objMap_mem hB1ne Gi.toBimapStr hb
    have h1 : FUNCTOR0.objMap G.toBimapStr (FUNCTOR0.objMap Gi.toBimapStr b) = b :=
      (th1 hB1ne hB2ne hB1cat.1 hB1cat.2.2 hB2cat.1 hB2cat.2.2 G hGfun.1 hGref hGcoref hGbij hGb hb).mpr rfl
    rw [hGobj _ hGb] at h1
    exact ((th1 hA1ne hA2ne hA1cat.1 hA1cat.2.2 hA2cat.1 hA2cat.2.2 F hFfun.1 hFref hFcoref hFbij
      (hB1s.1.1 _ hGb) (hB2s.1.1 b hb)).mp h1).symm
  · intro b c hb hc hbc f hf
    have hGb : FUNCTOR0.objMap Gi.toBimapStr b ∈ B1.carrier := FUNCTOR0.objMap_mem hB1ne Gi.toBimapStr hb
    have hGc : FUNCTOR0.objMap Gi.toBimapStr c ∈ B1.carrier := FUNCTOR0.objMap_mem hB1ne Gi.toBimapStr hc
    have h1 : FUNCTOR0.objMap G.toBimapStr (FUNCTOR0.objMap Gi.toBimapStr b) = b :=
      (th1 hB1ne hB2ne hB1cat.1 hB1cat.2.2 hB2cat.1 hB2cat.2.2 G hGfun.1 hGref hGcoref hGbij hGb hb).mpr rfl
    have h2 : FUNCTOR0.objMap G.toBimapStr (FUNCTOR0.objMap Gi.toBimapStr c) = c :=
      (th1 hB1ne hB2ne hB1cat.1 hB1cat.2.2 hB2cat.1 hB2cat.2.2 G hGfun.1 hGref hGcoref hGbij hGc hc).mpr rfl
    have hGif : FUNCTOR0.morphMap Gi b c f ∈ ALTCAT_1.homSet B1.toAltGraph
        (FUNCTOR0.objMap Gi.toBimapStr b) (FUNCTOR0.objMap Gi.toBimapStr c) :=
      morphMap_cov_mem_feas hB2ne hB1ne Gi hGi_cov hGi_bf.2 hb hc hf
    have hGf : FUNCTOR0.morphMap G (FUNCTOR0.objMap Gi.toBimapStr b) (FUNCTOR0.objMap Gi.toBimapStr c)
        (FUNCTOR0.morphMap Gi b c f) = f := by
      have hf' : f ∈ ALTCAT_1.homSet B2.toAltGraph
          (FUNCTOR0.objMap G.toBimapStr (FUNCTOR0.objMap Gi.toBimapStr b))
          (FUNCTOR0.objMap G.toBimapStr (FUNCTOR0.objMap Gi.toBimapStr c)) := by
        rw [h1, h2]; exact hf
      exact (th2 hB1ne hB2ne hB1cat.1 hB1cat.2.2 hB2cat.1 hB2cat.2.2 G hGcov.1 hGfun.1 Gi hGi_cov hGi_bf.2
        hGbij rfl hGb hGc (mem_ne hGif) hGif hf').mpr (by rw [h1, h2])
    rw [hGmor _ _ hGb hGc (mem_ne hGif) _ hGif] at hGf
    have hGifA := ALTCAT_2.th31 hB1s.1 hGb hGc _ hGif
    have hfA := ALTCAT_2.th31 hB2s.1 hb hc f hf
    have h1F : FUNCTOR0.objMap F.toBimapStr (FUNCTOR0.objMap Gi.toBimapStr b) = b := by
      rw [← hGobj _ hGb]; exact h1
    have h2F : FUNCTOR0.objMap F.toBimapStr (FUNCTOR0.objMap Gi.toBimapStr c) = c := by
      rw [← hGobj _ hGc]; exact h2
    have hfA' : f ∈ ALTCAT_1.homSet A2.toAltGraph
        (FUNCTOR0.objMap F.toBimapStr (FUNCTOR0.objMap Gi.toBimapStr b))
        (FUNCTOR0.objMap F.toBimapStr (FUNCTOR0.objMap Gi.toBimapStr c)) := by
      rw [h1F, h2F]; exact hfA
    have hres := (th2 hA1ne hA2ne hA1cat.1 hA1cat.2.2 hA2cat.1 hA2cat.2.2 F hFcov.1 hFfun.1
      (FUNCTOR0.invFunctor hA1ne hA2ne F hFbij) hFi_cov hFi_bf.2 hFbij rfl
      (hB1s.1.1 _ hGb) (hB1s.1.1 _ hGc) (mem_ne hGifA) hGifA hfA').mp hGf
    rw [h1F, h2F] at hres
    exact hres.symm

/-- `YELLOW20:51` (`Th51`) — symmetry of `are_anti-isomorphic_under` with `F"` (contravariant). -/
theorem th51 {A1 A2 B1 B2 : ALTCAT_1.AltCatStr.{u}}
    (hA1ne : A1.carrier ≠ (∅ : TarskiSet.{u})) (hA2ne : A2.carrier ≠ (∅ : TarskiSet.{u}))
    (hA1cat : ALTCAT_3.isCategory A1) (hA2cat : ALTCAT_3.isCategory A2)
    (F : FUNCTOR0.FunctorStr A1.toAltGraph A2.toAltGraph)
    (hFfun : FUNCTOR0.isFunctor F) (hFcon : FUNCTOR0.isContravariantFunctor F)
    (hFbij : FUNCTOR0.isBijective F)
    (hB1ne : B1.carrier ≠ (∅ : TarskiSet.{u})) (_hB1sub : ALTCAT_2.isSubcategory A1 B1)
    (hB2ne : B2.carrier ≠ (∅ : TarskiSet.{u})) (_hB2sub : ALTCAT_2.isSubcategory A2 B2)
    (hiso : areAntiIsomorphicUnder F B1 B2) :
    areAntiIsomorphicUnder (FUNCTOR0.invFunctor hA1ne hA2ne F hFbij) B2 B1 := by
  obtain ⟨hB1s, hB2s, G, hGfun, hGcon, hGbij, hGobj, hGmor⟩ := hiso
  have hB1cat : ALTCAT_3.isCategory B1 := subcategory_isCategory hA1cat hB1s
  have hB2cat : ALTCAT_3.isCategory B2 := subcategory_isCategory hA2cat hB2s
  let Gi := FUNCTOR0.invFunctor hB1ne hB2ne G hGbij
  have hGi_bf := FUNCTOR0.th35 hB1ne hB2ne G hGfun.1 hGbij
  have hGi_con : FUNCTOR0.isContravariant Gi.toBimapStr :=
    FUNCTOR0.th39 hB1ne hB2ne G hGbij hGcon.1
  have hGi_all := FUNCTOR0.th49 hB1ne hB2ne hB1cat.1 hB2cat.1 hB1cat.2.2 hB2cat.2.2 G hGfun hGcon hGbij
  have hFi_bf := FUNCTOR0.th35 hA1ne hA2ne F hFfun.1 hFbij
  have hFi_con : FUNCTOR0.isContravariant (FUNCTOR0.invFunctor hA1ne hA2ne F hFbij).toBimapStr :=
    FUNCTOR0.th39 hA1ne hA2ne F hFbij hFcon.1
  have hFref := FUNCTOR0.Contravariant_isReflexive hA2ne F.toBimapStr hFcon.1
  have hFcoref := FUNCTOR0.th45 F.toBimapStr hFcon.1 hFbij.2.2
  have hGref := FUNCTOR0.Contravariant_isReflexive hB2ne G.toBimapStr hGcon.1
  have hGcoref := FUNCTOR0.th45 G.toBimapStr hGcon.1 hGbij.2.2
  refine ⟨hB2s, hB1s, Gi, hGi_all.1, hGi_all.2.2, hGi_all.2.1, ?_, ?_⟩
  · intro b hb
    have hGb : FUNCTOR0.objMap Gi.toBimapStr b ∈ B1.carrier := FUNCTOR0.objMap_mem hB1ne Gi.toBimapStr hb
    have h1 : FUNCTOR0.objMap G.toBimapStr (FUNCTOR0.objMap Gi.toBimapStr b) = b :=
      (th1 hB1ne hB2ne hB1cat.1 hB1cat.2.2 hB2cat.1 hB2cat.2.2 G hGfun.1 hGref hGcoref hGbij hGb hb).mpr rfl
    rw [hGobj _ hGb] at h1
    exact ((th1 hA1ne hA2ne hA1cat.1 hA1cat.2.2 hA2cat.1 hA2cat.2.2 F hFfun.1 hFref hFcoref hFbij
      (hB1s.1.1 _ hGb) (hB2s.1.1 b hb)).mp h1).symm
  · intro b c hb hc hbc f hf
    have hGb : FUNCTOR0.objMap Gi.toBimapStr b ∈ B1.carrier := FUNCTOR0.objMap_mem hB1ne Gi.toBimapStr hb
    have hGc : FUNCTOR0.objMap Gi.toBimapStr c ∈ B1.carrier := FUNCTOR0.objMap_mem hB1ne Gi.toBimapStr hc
    have h1 : FUNCTOR0.objMap G.toBimapStr (FUNCTOR0.objMap Gi.toBimapStr b) = b :=
      (th1 hB1ne hB2ne hB1cat.1 hB1cat.2.2 hB2cat.1 hB2cat.2.2 G hGfun.1 hGref hGcoref hGbij hGb hb).mpr rfl
    have h2 : FUNCTOR0.objMap G.toBimapStr (FUNCTOR0.objMap Gi.toBimapStr c) = c :=
      (th1 hB1ne hB2ne hB1cat.1 hB1cat.2.2 hB2cat.1 hB2cat.2.2 G hGfun.1 hGref hGcoref hGbij hGc hc).mpr rfl
    have hGif : FUNCTOR0.morphMap Gi b c f ∈ ALTCAT_1.homSet B1.toAltGraph
        (FUNCTOR0.objMap Gi.toBimapStr c) (FUNCTOR0.objMap Gi.toBimapStr b) :=
      morphMap_contra_mem_feas hB2ne hB1ne Gi hGi_con hGi_bf.2 hb hc hf
    have hGf : FUNCTOR0.morphMap G (FUNCTOR0.objMap Gi.toBimapStr c) (FUNCTOR0.objMap Gi.toBimapStr b)
        (FUNCTOR0.morphMap Gi b c f) = f := by
      have hf' : f ∈ ALTCAT_1.homSet B2.toAltGraph
          (FUNCTOR0.objMap G.toBimapStr (FUNCTOR0.objMap Gi.toBimapStr b))
          (FUNCTOR0.objMap G.toBimapStr (FUNCTOR0.objMap Gi.toBimapStr c)) := by
        rw [h1, h2]; exact hf
      exact (th3 hB1ne hB2ne hB1cat.1 hB1cat.2.2 hB2cat.1 hB2cat.2.2 G hGcon.1 hGfun.1 Gi hGi_con hGi_bf.2
        hGbij rfl hGc hGb (mem_ne hGif) hGif hf').mpr (by rw [h1, h2])
    rw [hGmor _ _ hGc hGb (mem_ne hGif) _ hGif] at hGf
    have hGifA := ALTCAT_2.th31 hB1s.1 hGc hGb _ hGif
    have hfA := ALTCAT_2.th31 hB2s.1 hb hc f hf
    have h1F : FUNCTOR0.objMap F.toBimapStr (FUNCTOR0.objMap Gi.toBimapStr b) = b := by
      rw [← hGobj _ hGb]; exact h1
    have h2F : FUNCTOR0.objMap F.toBimapStr (FUNCTOR0.objMap Gi.toBimapStr c) = c := by
      rw [← hGobj _ hGc]; exact h2
    have hfA' : f ∈ ALTCAT_1.homSet A2.toAltGraph
        (FUNCTOR0.objMap F.toBimapStr (FUNCTOR0.objMap Gi.toBimapStr b))
        (FUNCTOR0.objMap F.toBimapStr (FUNCTOR0.objMap Gi.toBimapStr c)) := by
      rw [h1F, h2F]; exact hfA
    have hres := (th3 hA1ne hA2ne hA1cat.1 hA1cat.2.2 hA2cat.1 hA2cat.2.2 F hFcon.1 hFfun.1
      (FUNCTOR0.invFunctor hA1ne hA2ne F hFbij) hFi_con hFi_bf.2 hFbij rfl
      (hB1s.1.1 _ hGc) (hB1s.1.1 _ hGb) (mem_ne hGifA) hGifA hfA').mp hGf
    rw [h1F, h2F] at hres
    exact hres.symm

private theorem compFunctor_compReversing_contra_cov {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hAt : ALTCAT_1.isTransitive A.toAltGraph)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph)
    (hFfeas : FUNCTOR0.isFeasible F.toBimapStr) (hFcon : FUNCTOR0.isContravariantFunctor F)
    (hGfeas : FUNCTOR0.isFeasible G.toBimapStr) (hGcov : FUNCTOR0.isCovariantFunctor G) :
    FUNCTOR0.isCompReversing (FUNCTOR0.compFunctor hAne hBne hCne G F hFfeas) := by
  have hFref := FUNCTOR0.Contravariant_isReflexive hBne F.toBimapStr hFcon.1
  intro o1 o2 o3 f g ho1 ho2 ho3 hf hg
  have h13 := hAt o1 o2 o3 ho1 ho2 ho3 (mem_ne hf) (mem_ne hg)
  have hgf := ALTCAT_1.comp_mem A ho1 ho2 ho3 hg hf h13
  have hFf := morphMap_contra_mem_feas hAne hBne F hFcon.1 hFfeas ho1 ho2 hf
  have hFg := morphMap_contra_mem_feas hAne hBne F hFcon.1 hFfeas ho2 ho3 hg
  obtain ⟨_, _, _, _, rfl, rfl, hFeq⟩ := hFcon.2 o1 o2 o3 f g ho1 ho2 ho3 hf hg
  obtain ⟨_, _, hGFg, hGFf, rfl, rfl, hGeq⟩ := hGcov.2 _ _ _ _ _
    (FUNCTOR0.objMap_mem hBne F.toBimapStr ho3) (FUNCTOR0.objMap_mem hBne F.toBimapStr ho2)
    (FUNCTOR0.objMap_mem hBne F.toBimapStr ho1) hFg hFf
  rw [FUNCTOR3.th7 hAne hBne hCne hFfeas hFcon.1 hGfeas ho1 ho2 hf,
      FUNCTOR3.th7 hAne hBne hCne hFfeas hFcon.1 hGfeas ho2 ho3 hg,
      FUNCTOR3.th7 hAne hBne hCne hFfeas hFcon.1 hGfeas ho1 ho3 hgf,
      FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho1,
      FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho2,
      FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho3, hFeq]
  exact ⟨_, _, hGFf, hGFg, rfl, rfl, hGeq⟩

private theorem compFunctor_compPreserving_contra_contra {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hAt : ALTCAT_1.isTransitive A.toAltGraph)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph)
    (hFfeas : FUNCTOR0.isFeasible F.toBimapStr) (hFcon : FUNCTOR0.isContravariantFunctor F)
    (hGfeas : FUNCTOR0.isFeasible G.toBimapStr) (hGcon : FUNCTOR0.isContravariantFunctor G) :
    FUNCTOR0.isCompPreserving (FUNCTOR0.compFunctor hAne hBne hCne G F hFfeas) := by
  have hFref := FUNCTOR0.Contravariant_isReflexive hBne F.toBimapStr hFcon.1
  intro o1 o2 o3 f g ho1 ho2 ho3 hf hg
  have h13 := hAt o1 o2 o3 ho1 ho2 ho3 (mem_ne hf) (mem_ne hg)
  have hgf := ALTCAT_1.comp_mem A ho1 ho2 ho3 hg hf h13
  have hFf := morphMap_contra_mem_feas hAne hBne F hFcon.1 hFfeas ho1 ho2 hf
  have hFg := morphMap_contra_mem_feas hAne hBne F hFcon.1 hFfeas ho2 ho3 hg
  obtain ⟨_, _, _, _, rfl, rfl, hFeq⟩ := hFcon.2 o1 o2 o3 f g ho1 ho2 ho3 hf hg
  obtain ⟨_, _, hGFg, hGFf, rfl, rfl, hGeq⟩ := hGcon.2 _ _ _ _ _
    (FUNCTOR0.objMap_mem hBne F.toBimapStr ho3) (FUNCTOR0.objMap_mem hBne F.toBimapStr ho2)
    (FUNCTOR0.objMap_mem hBne F.toBimapStr ho1) hFg hFf
  rw [FUNCTOR3.th7 hAne hBne hCne hFfeas hFcon.1 hGfeas ho1 ho2 hf,
      FUNCTOR3.th7 hAne hBne hCne hFfeas hFcon.1 hGfeas ho2 ho3 hg,
      FUNCTOR3.th7 hAne hBne hCne hFfeas hFcon.1 hGfeas ho1 ho3 hgf,
      FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho1,
      FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho2,
      FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho3, hFeq]
  exact ⟨_, _, hGFf, hGFg, rfl, rfl, hGeq⟩

/-- `YELLOW20:52` (`Th52`) — transitivity of `are_isomorphic_under` (covariant * covariant). -/
theorem th52 {A1 A2 A3 B1 B2 B3 : ALTCAT_1.AltCatStr.{u}}
    (hA1ne : A1.carrier ≠ (∅ : TarskiSet.{u})) (hA2ne : A2.carrier ≠ (∅ : TarskiSet.{u}))
    (hA3ne : A3.carrier ≠ (∅ : TarskiSet.{u}))
    (hA1cat : ALTCAT_3.isCategory A1) (hA2cat : ALTCAT_3.isCategory A2) (hA3cat : ALTCAT_3.isCategory A3)
    (F : FUNCTOR0.FunctorStr A1.toAltGraph A2.toAltGraph)
    (hFfun : FUNCTOR0.isFunctor F) (hFcov : FUNCTOR0.isCovariantFunctor F)
    (G : FUNCTOR0.FunctorStr A2.toAltGraph A3.toAltGraph)
    (hGfun : FUNCTOR0.isFunctor G) (_hGcov : FUNCTOR0.isCovariantFunctor G)
    (hB1ne : B1.carrier ≠ (∅ : TarskiSet.{u})) (_hB1sub : ALTCAT_2.isSubcategory A1 B1)
    (hB2ne : B2.carrier ≠ (∅ : TarskiSet.{u})) (_hB2sub : ALTCAT_2.isSubcategory A2 B2)
    (hB3ne : B3.carrier ≠ (∅ : TarskiSet.{u})) (_hB3sub : ALTCAT_2.isSubcategory A3 B3)
    (h12 : areIsomorphicUnder F B1 B2) (h23 : areIsomorphicUnder G B2 B3) :
    areIsomorphicUnder (FUNCTOR0.compFunctor hA1ne hA2ne hA3ne G F hFfun.1) B1 B3 := by
  obtain ⟨hB1s, hB2s, F1, hF1fun, hF1cov, hF1bij, hF1obj, hF1mor⟩ := h12
  obtain ⟨_, hB3s, G1, hG1fun, hG1cov, hG1bij, hG1obj, hG1mor⟩ := h23
  have hB1u := ALTCAT_2.idInheriting_transitive_withUnits hA1cat.2.2 hB1s.1 hB1s.2.1 hB1s.2.2
  have hB2u := ALTCAT_2.idInheriting_transitive_withUnits hA2cat.2.2 hB2s.1 hB2s.2.1 hB2s.2.2
  have hB3u := ALTCAT_2.idInheriting_transitive_withUnits hA3cat.2.2 hB3s.1 hB3s.2.1 hB3s.2.2
  let H := FUNCTOR0.compFunctor hB1ne hB2ne hB3ne G1 F1 hF1fun.1
  have hHcov : FUNCTOR0.isCovariantFunctor H :=
    ⟨FUNCTOR0.compFunctor_Cov_Cov hB1ne hB2ne hB3ne G1 F1 hF1fun.1 hF1cov.1 hG1cov.1,
     compFunctor_compPreserving_cov hB1ne hB2ne hB3ne hB1s.2.2 F1 G1 hF1fun.1 hF1cov hG1fun.1 hG1cov⟩
  have hF1ref := FUNCTOR0.Covariant_isReflexive hB2ne F1.toBimapStr hF1cov.1
  have hFref := FUNCTOR0.Covariant_isReflexive hA2ne F.toBimapStr hFcov.1
  have hHfun : FUNCTOR0.isFunctor H :=
    ⟨FUNCTOR0.compFunctor_feasible hB1ne hB2ne hB3ne G1 F1 hF1fun.1 hG1fun.1,
     FUNCTOR0.compFunctor_idPreserving hB1ne hB2ne hB3ne hB1u hB2u hB3u G1 F1 hF1fun.1 hF1ref hF1fun.2.1 hG1fun.2.1,
     Or.inl hHcov⟩
  have hHbij : FUNCTOR0.isBijective H :=
    FUNCTOR1.th12 hB1ne hB2ne hB3ne F1 G1 hF1fun.1 hF1bij hG1bij
  refine ⟨hB1s, hB3s, H, hHfun, hHcov, hHbij, ?_, ?_⟩
  · intro a ha
    rw [FUNCTOR0.th33 hB1ne hB2ne hB3ne G1 F1 hF1fun.1 hF1ref ha,
        hG1obj _ (FUNCTOR0.objMap_mem hB2ne F1.toBimapStr ha),
        hF1obj a ha, FUNCTOR0.th33 hA1ne hA2ne hA3ne G F hFfun.1 hFref (hB1s.1.1 a ha)]
  · intro b c hb hc hbc f hf
    have hF1f := morphMap_cov_mem_feas hB1ne hB2ne F1 hF1cov.1 hF1fun.1 hb hc hf
    rw [FUNCTOR3.th6 hB1ne hB2ne hB3ne hF1fun.1 hF1cov.1 hG1fun.1 hb hc hf,
        hG1mor _ _ (FUNCTOR0.objMap_mem hB2ne F1.toBimapStr hb)
          (FUNCTOR0.objMap_mem hB2ne F1.toBimapStr hc) (mem_ne hF1f) _ hF1f,
        hF1obj b hb, hF1obj c hc, hF1mor b c hb hc hbc f hf,
        FUNCTOR3.th6 hA1ne hA2ne hA3ne hFfun.1 hFcov.1 hGfun.1
          (hB1s.1.1 b hb) (hB1s.1.1 c hc) (ALTCAT_2.th31 hB1s.1 hb hc f hf)]

/-- `YELLOW20:53` (`Th53`) — transitivity of `are_anti-isomorphic_under` (covariant * contravariant). -/
theorem th53 {A1 A2 A3 B1 B2 B3 : ALTCAT_1.AltCatStr.{u}}
    (hA1ne : A1.carrier ≠ (∅ : TarskiSet.{u})) (hA2ne : A2.carrier ≠ (∅ : TarskiSet.{u}))
    (hA3ne : A3.carrier ≠ (∅ : TarskiSet.{u}))
    (hA1cat : ALTCAT_3.isCategory A1) (hA2cat : ALTCAT_3.isCategory A2) (hA3cat : ALTCAT_3.isCategory A3)
    (F : FUNCTOR0.FunctorStr A1.toAltGraph A2.toAltGraph)
    (hFfun : FUNCTOR0.isFunctor F) (hFcon : FUNCTOR0.isContravariantFunctor F)
    (G : FUNCTOR0.FunctorStr A2.toAltGraph A3.toAltGraph)
    (hGfun : FUNCTOR0.isFunctor G) (_hGcov : FUNCTOR0.isCovariantFunctor G)
    (hB1ne : B1.carrier ≠ (∅ : TarskiSet.{u})) (_hB1sub : ALTCAT_2.isSubcategory A1 B1)
    (hB2ne : B2.carrier ≠ (∅ : TarskiSet.{u})) (_hB2sub : ALTCAT_2.isSubcategory A2 B2)
    (hB3ne : B3.carrier ≠ (∅ : TarskiSet.{u})) (_hB3sub : ALTCAT_2.isSubcategory A3 B3)
    (h12 : areAntiIsomorphicUnder F B1 B2) (h23 : areIsomorphicUnder G B2 B3) :
    areAntiIsomorphicUnder (FUNCTOR0.compFunctor hA1ne hA2ne hA3ne G F hFfun.1) B1 B3 := by
  obtain ⟨hB1s, hB2s, F1, hF1fun, hF1con, hF1bij, hF1obj, hF1mor⟩ := h12
  obtain ⟨_, hB3s, G1, hG1fun, hG1cov, hG1bij, hG1obj, hG1mor⟩ := h23
  have hB1u := ALTCAT_2.idInheriting_transitive_withUnits hA1cat.2.2 hB1s.1 hB1s.2.1 hB1s.2.2
  have hB2u := ALTCAT_2.idInheriting_transitive_withUnits hA2cat.2.2 hB2s.1 hB2s.2.1 hB2s.2.2
  have hB3u := ALTCAT_2.idInheriting_transitive_withUnits hA3cat.2.2 hB3s.1 hB3s.2.1 hB3s.2.2
  let H := FUNCTOR0.compFunctor hB1ne hB2ne hB3ne G1 F1 hF1fun.1
  have hHcon : FUNCTOR0.isContravariantFunctor H :=
    ⟨FUNCTOR0.compFunctor_Contra_Cov hB1ne hB2ne hB3ne G1 F1 hF1fun.1 hF1con.1 hG1cov.1,
     compFunctor_compReversing_contra_cov hB1ne hB2ne hB3ne hB1s.2.2 F1 G1 hF1fun.1 hF1con hG1fun.1 hG1cov⟩
  have hF1ref := FUNCTOR0.Contravariant_isReflexive hB2ne F1.toBimapStr hF1con.1
  have hFref := FUNCTOR0.Contravariant_isReflexive hA2ne F.toBimapStr hFcon.1
  have hHfun : FUNCTOR0.isFunctor H :=
    ⟨FUNCTOR0.compFunctor_feasible hB1ne hB2ne hB3ne G1 F1 hF1fun.1 hG1fun.1,
     FUNCTOR0.compFunctor_idPreserving hB1ne hB2ne hB3ne hB1u hB2u hB3u G1 F1 hF1fun.1 hF1ref hF1fun.2.1 hG1fun.2.1,
     Or.inr hHcon⟩
  have hHbij : FUNCTOR0.isBijective H :=
    FUNCTOR1.th12 hB1ne hB2ne hB3ne F1 G1 hF1fun.1 hF1bij hG1bij
  refine ⟨hB1s, hB3s, H, hHfun, hHcon, hHbij, ?_, ?_⟩
  · intro a ha
    rw [FUNCTOR0.th33 hB1ne hB2ne hB3ne G1 F1 hF1fun.1 hF1ref ha,
        hG1obj _ (FUNCTOR0.objMap_mem hB2ne F1.toBimapStr ha),
        hF1obj a ha, FUNCTOR0.th33 hA1ne hA2ne hA3ne G F hFfun.1 hFref (hB1s.1.1 a ha)]
  · intro b c hb hc hbc f hf
    have hF1f := morphMap_contra_mem_feas hB1ne hB2ne F1 hF1con.1 hF1fun.1 hb hc hf
    rw [FUNCTOR3.th7 hB1ne hB2ne hB3ne hF1fun.1 hF1con.1 hG1fun.1 hb hc hf,
        hG1mor _ _ (FUNCTOR0.objMap_mem hB2ne F1.toBimapStr hc)
          (FUNCTOR0.objMap_mem hB2ne F1.toBimapStr hb) (mem_ne hF1f) _ hF1f,
        hF1obj b hb, hF1obj c hc, hF1mor b c hb hc hbc f hf,
        FUNCTOR3.th7 hA1ne hA2ne hA3ne hFfun.1 hFcon.1 hGfun.1
          (hB1s.1.1 b hb) (hB1s.1.1 c hc) (ALTCAT_2.th31 hB1s.1 hb hc f hf)]

/-- `YELLOW20:54` (`Th54`) — transitivity of `are_anti-isomorphic_under` (contravariant * covariant). -/
theorem th54 {A1 A2 A3 B1 B2 B3 : ALTCAT_1.AltCatStr.{u}}
    (hA1ne : A1.carrier ≠ (∅ : TarskiSet.{u})) (hA2ne : A2.carrier ≠ (∅ : TarskiSet.{u}))
    (hA3ne : A3.carrier ≠ (∅ : TarskiSet.{u}))
    (hA1cat : ALTCAT_3.isCategory A1) (hA2cat : ALTCAT_3.isCategory A2) (hA3cat : ALTCAT_3.isCategory A3)
    (F : FUNCTOR0.FunctorStr A1.toAltGraph A2.toAltGraph)
    (hFfun : FUNCTOR0.isFunctor F) (hFcov : FUNCTOR0.isCovariantFunctor F)
    (G : FUNCTOR0.FunctorStr A2.toAltGraph A3.toAltGraph)
    (hGfun : FUNCTOR0.isFunctor G) (_hGcon : FUNCTOR0.isContravariantFunctor G)
    (hB1ne : B1.carrier ≠ (∅ : TarskiSet.{u})) (_hB1sub : ALTCAT_2.isSubcategory A1 B1)
    (hB2ne : B2.carrier ≠ (∅ : TarskiSet.{u})) (_hB2sub : ALTCAT_2.isSubcategory A2 B2)
    (hB3ne : B3.carrier ≠ (∅ : TarskiSet.{u})) (_hB3sub : ALTCAT_2.isSubcategory A3 B3)
    (h12 : areIsomorphicUnder F B1 B2) (h23 : areAntiIsomorphicUnder G B2 B3) :
    areAntiIsomorphicUnder (FUNCTOR0.compFunctor hA1ne hA2ne hA3ne G F hFfun.1) B1 B3 := by
  obtain ⟨hB1s, hB2s, F1, hF1fun, hF1cov, hF1bij, hF1obj, hF1mor⟩ := h12
  obtain ⟨_, hB3s, G1, hG1fun, hG1con, hG1bij, hG1obj, hG1mor⟩ := h23
  have hB1u := ALTCAT_2.idInheriting_transitive_withUnits hA1cat.2.2 hB1s.1 hB1s.2.1 hB1s.2.2
  have hB2u := ALTCAT_2.idInheriting_transitive_withUnits hA2cat.2.2 hB2s.1 hB2s.2.1 hB2s.2.2
  have hB3u := ALTCAT_2.idInheriting_transitive_withUnits hA3cat.2.2 hB3s.1 hB3s.2.1 hB3s.2.2
  let H := FUNCTOR0.compFunctor hB1ne hB2ne hB3ne G1 F1 hF1fun.1
  have hHcon : FUNCTOR0.isContravariantFunctor H :=
    ⟨FUNCTOR0.compFunctor_Cov_Contra hB1ne hB2ne hB3ne G1 F1 hF1fun.1 hF1cov.1 hG1con.1,
     compFunctor_compReversing_cov_contra hB1ne hB2ne hB3ne hB1s.2.2 F1 G1 hF1fun.1 hF1cov hG1fun.1 hG1con⟩
  have hF1ref := FUNCTOR0.Covariant_isReflexive hB2ne F1.toBimapStr hF1cov.1
  have hFref := FUNCTOR0.Covariant_isReflexive hA2ne F.toBimapStr hFcov.1
  have hHfun : FUNCTOR0.isFunctor H :=
    ⟨FUNCTOR0.compFunctor_feasible hB1ne hB2ne hB3ne G1 F1 hF1fun.1 hG1fun.1,
     FUNCTOR0.compFunctor_idPreserving hB1ne hB2ne hB3ne hB1u hB2u hB3u G1 F1 hF1fun.1 hF1ref hF1fun.2.1 hG1fun.2.1,
     Or.inr hHcon⟩
  have hHbij : FUNCTOR0.isBijective H :=
    FUNCTOR1.th12 hB1ne hB2ne hB3ne F1 G1 hF1fun.1 hF1bij hG1bij
  refine ⟨hB1s, hB3s, H, hHfun, hHcon, hHbij, ?_, ?_⟩
  · intro a ha
    rw [FUNCTOR0.th33 hB1ne hB2ne hB3ne G1 F1 hF1fun.1 hF1ref ha,
        hG1obj _ (FUNCTOR0.objMap_mem hB2ne F1.toBimapStr ha),
        hF1obj a ha, FUNCTOR0.th33 hA1ne hA2ne hA3ne G F hFfun.1 hFref (hB1s.1.1 a ha)]
  · intro b c hb hc hbc f hf
    have hF1f := morphMap_cov_mem_feas hB1ne hB2ne F1 hF1cov.1 hF1fun.1 hb hc hf
    rw [FUNCTOR3.th6 hB1ne hB2ne hB3ne hF1fun.1 hF1cov.1 hG1fun.1 hb hc hf,
        hG1mor _ _ (FUNCTOR0.objMap_mem hB2ne F1.toBimapStr hb)
          (FUNCTOR0.objMap_mem hB2ne F1.toBimapStr hc) (mem_ne hF1f) _ hF1f,
        hF1obj b hb, hF1obj c hc, hF1mor b c hb hc hbc f hf,
        FUNCTOR3.th6 hA1ne hA2ne hA3ne hFfun.1 hFcov.1 hGfun.1
          (hB1s.1.1 b hb) (hB1s.1.1 c hc) (ALTCAT_2.th31 hB1s.1 hb hc f hf)]

/-- `YELLOW20:55` (`Th55`) — transitivity of `are_anti-isomorphic_under` (contravariant * contravariant). -/
theorem th55 {A1 A2 A3 B1 B2 B3 : ALTCAT_1.AltCatStr.{u}}
    (hA1ne : A1.carrier ≠ (∅ : TarskiSet.{u})) (hA2ne : A2.carrier ≠ (∅ : TarskiSet.{u}))
    (hA3ne : A3.carrier ≠ (∅ : TarskiSet.{u}))
    (hA1cat : ALTCAT_3.isCategory A1) (hA2cat : ALTCAT_3.isCategory A2) (hA3cat : ALTCAT_3.isCategory A3)
    (F : FUNCTOR0.FunctorStr A1.toAltGraph A2.toAltGraph)
    (hFfun : FUNCTOR0.isFunctor F) (hFcon : FUNCTOR0.isContravariantFunctor F)
    (G : FUNCTOR0.FunctorStr A2.toAltGraph A3.toAltGraph)
    (hGfun : FUNCTOR0.isFunctor G) (_hGcon : FUNCTOR0.isContravariantFunctor G)
    (hB1ne : B1.carrier ≠ (∅ : TarskiSet.{u})) (_hB1sub : ALTCAT_2.isSubcategory A1 B1)
    (hB2ne : B2.carrier ≠ (∅ : TarskiSet.{u})) (_hB2sub : ALTCAT_2.isSubcategory A2 B2)
    (hB3ne : B3.carrier ≠ (∅ : TarskiSet.{u})) (_hB3sub : ALTCAT_2.isSubcategory A3 B3)
    (h12 : areAntiIsomorphicUnder F B1 B2) (h23 : areAntiIsomorphicUnder G B2 B3) :
    areIsomorphicUnder (FUNCTOR0.compFunctor hA1ne hA2ne hA3ne G F hFfun.1) B1 B3 := by
  obtain ⟨hB1s, hB2s, F1, hF1fun, hF1con, hF1bij, hF1obj, hF1mor⟩ := h12
  obtain ⟨_, hB3s, G1, hG1fun, hG1con, hG1bij, hG1obj, hG1mor⟩ := h23
  have hB1u := ALTCAT_2.idInheriting_transitive_withUnits hA1cat.2.2 hB1s.1 hB1s.2.1 hB1s.2.2
  have hB2u := ALTCAT_2.idInheriting_transitive_withUnits hA2cat.2.2 hB2s.1 hB2s.2.1 hB2s.2.2
  have hB3u := ALTCAT_2.idInheriting_transitive_withUnits hA3cat.2.2 hB3s.1 hB3s.2.1 hB3s.2.2
  let H := FUNCTOR0.compFunctor hB1ne hB2ne hB3ne G1 F1 hF1fun.1
  have hHcov : FUNCTOR0.isCovariantFunctor H :=
    ⟨FUNCTOR0.compFunctor_Contra_Contra hB1ne hB2ne hB3ne G1 F1 hF1fun.1 hF1con.1 hG1con.1,
     compFunctor_compPreserving_contra_contra hB1ne hB2ne hB3ne hB1s.2.2 F1 G1 hF1fun.1 hF1con hG1fun.1 hG1con⟩
  have hF1ref := FUNCTOR0.Contravariant_isReflexive hB2ne F1.toBimapStr hF1con.1
  have hFref := FUNCTOR0.Contravariant_isReflexive hA2ne F.toBimapStr hFcon.1
  have hHfun : FUNCTOR0.isFunctor H :=
    ⟨FUNCTOR0.compFunctor_feasible hB1ne hB2ne hB3ne G1 F1 hF1fun.1 hG1fun.1,
     FUNCTOR0.compFunctor_idPreserving hB1ne hB2ne hB3ne hB1u hB2u hB3u G1 F1 hF1fun.1 hF1ref hF1fun.2.1 hG1fun.2.1,
     Or.inl hHcov⟩
  have hHbij : FUNCTOR0.isBijective H :=
    FUNCTOR1.th12 hB1ne hB2ne hB3ne F1 G1 hF1fun.1 hF1bij hG1bij
  refine ⟨hB1s, hB3s, H, hHfun, hHcov, hHbij, ?_, ?_⟩
  · intro a ha
    rw [FUNCTOR0.th33 hB1ne hB2ne hB3ne G1 F1 hF1fun.1 hF1ref ha,
        hG1obj _ (FUNCTOR0.objMap_mem hB2ne F1.toBimapStr ha),
        hF1obj a ha, FUNCTOR0.th33 hA1ne hA2ne hA3ne G F hFfun.1 hFref (hB1s.1.1 a ha)]
  · intro b c hb hc hbc f hf
    have hF1f := morphMap_contra_mem_feas hB1ne hB2ne F1 hF1con.1 hF1fun.1 hb hc hf
    rw [FUNCTOR3.th7 hB1ne hB2ne hB3ne hF1fun.1 hF1con.1 hG1fun.1 hb hc hf,
        hG1mor _ _ (FUNCTOR0.objMap_mem hB2ne F1.toBimapStr hc)
          (FUNCTOR0.objMap_mem hB2ne F1.toBimapStr hb) (mem_ne hF1f) _ hF1f,
        hF1obj b hb, hF1obj c hc, hF1mor b c hb hc hbc f hf,
        FUNCTOR3.th7 hA1ne hA2ne hA3ne hFfun.1 hFcon.1 hGfun.1
          (hB1s.1.1 b hb) (hB1s.1.1 c hc) (ALTCAT_2.th31 hB1s.1 hb hc f hf)]

/-- `YELLOW20:56` (`Th56`) — criterion for `B1, B2 are_isomorphic_under F` (covariant). -/
theorem th56 {A1 A2 B1 B2 : ALTCAT_1.AltCatStr.{u}}
    (hA1ne : A1.carrier ≠ (∅ : TarskiSet.{u})) (hA2ne : A2.carrier ≠ (∅ : TarskiSet.{u}))
    (hA1cat : ALTCAT_3.isCategory A1) (hA2cat : ALTCAT_3.isCategory A2)
    (F : FUNCTOR0.FunctorStr A1.toAltGraph A2.toAltGraph)
    (hFfun : FUNCTOR0.isFunctor F) (hFcov : FUNCTOR0.isCovariantFunctor F)
    (hFbij : FUNCTOR0.isBijective F)
    (hB1ne : B1.carrier ≠ (∅ : TarskiSet.{u})) (hB1sub : ALTCAT_2.isSubcategory A1 B1)
    (hB2ne : B2.carrier ≠ (∅ : TarskiSet.{u})) (hB2sub : ALTCAT_2.isSubcategory A2 B2)
    (hobj : ∀ a, a ∈ A1.carrier → (a ∈ B1.carrier ↔ FUNCTOR0.objMap F.toBimapStr a ∈ B2.carrier))
    (hmor : ∀ a b, a ∈ A1.carrier → b ∈ A1.carrier →
      ALTCAT_1.homSet A1.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      a ∈ B1.carrier → b ∈ B1.carrier →
      FUNCTOR0.objMap F.toBimapStr a ∈ B2.carrier →
      FUNCTOR0.objMap F.toBimapStr b ∈ B2.carrier →
      ∀ f, f ∈ ALTCAT_1.homSet A1.toAltGraph a b →
        (f ∈ ALTCAT_1.homSet B1.toAltGraph a b ↔
          FUNCTOR0.morphMap F a b f ∈ ALTCAT_1.homSet B2.toAltGraph
            (FUNCTOR0.objMap F.toBimapStr a) (FUNCTOR0.objMap F.toBimapStr b))) :
    areIsomorphicUnder F B1 B2 := by
  have hB1cat : ALTCAT_3.isCategory B1 := subcategory_isCategory hA1cat hB1sub
  have hB2cat : ALTCAT_3.isCategory B2 := subcategory_isCategory hA2cat hB2sub
  obtain ⟨G, hGfun, hGcov, hGobj, hGmor⟩ := YELLOW18.sch_CovariantFunctorLambda hB1ne hB2ne hB1cat hB2cat
    (fun a => FUNCTOR0.objMap F.toBimapStr a)
    (fun a b f => FUNCTOR0.morphMap F a b f)
    (fun a ha => (hobj a (hB1sub.1.1 a ha)).mp ha)
    (fun a b ha hb _ f hf => by
      have haA := hB1sub.1.1 a ha
      have hbA := hB1sub.1.1 b hb
      have hfA := ALTCAT_2.th31 hB1sub.1 ha hb f hf
      exact (hmor a b haA hbA (mem_ne hfA) ha hb
        ((hobj a haA).mp ha) ((hobj b hbA).mp hb) f hfA).mp hf)
    (fun a b c ha hb hc _ _ f g hf hg => by
      have haA := hB1sub.1.1 a ha; have hbA := hB1sub.1.1 b hb; have hcA := hB1sub.1.1 c hc
      have hfA := ALTCAT_2.th31 hB1sub.1 ha hb f hf
      have hgA := ALTCAT_2.th31 hB1sub.1 hb hc g hg
      have hFf := (hmor a b haA hbA (mem_ne hfA) ha hb ((hobj a haA).mp ha) ((hobj b hbA).mp hb) f hfA).mp hf
      have hFg := (hmor b c hbA hcA (mem_ne hgA) hb hc ((hobj b hbA).mp hb) ((hobj c hcA).mp hc) g hgA).mp hg
      obtain ⟨_, _, _, _, rfl, rfl, hFeq⟩ := hFcov.2 a b c f g haA hbA hcA hfA hgA
      rw [← ALTCAT_2.th32 hB1sub.1 hB1sub.2.2 ha hb hc hf hg, hFeq,
          ALTCAT_2.th32 hB2sub.1 hB2sub.2.2 ((hobj a haA).mp ha) ((hobj b hbA).mp hb) ((hobj c hcA).mp hc) hFf hFg])
    (fun a ha => by
      have haA := hB1sub.1.1 a ha
      rw [ALTCAT_2.th34 hA1cat.2.2 hB1sub ha, hFfun.2.1 a haA,
          ALTCAT_2.th34 hA2cat.2.2 hB2sub ((hobj a haA).mp ha)])
  have hGbij : FUNCTOR0.isBijective G :=
    YELLOW18.sch_CoBijectiveSch hB1ne hB2ne hB1cat hB2cat hGfun hGcov
      (fun a => FUNCTOR0.objMap F.toBimapStr a)
      (fun a b f => FUNCTOR0.morphMap F a b f)
      hGobj hGmor
      (fun a b ha hb heq => th31 hA1ne hA2ne F.toBimapStr hFcov.1 hFbij.1.1 (hB1sub.1.1 a ha) (hB1sub.1.1 b hb) heq)
      (fun a b ha hb _ f g hf hg heq =>
        th32 hA1ne hA2ne F hFcov.1 hFfun.1 hFbij.1.2 (hB1sub.1.1 a ha) (hB1sub.1.1 b hb)
          (ALTCAT_2.th31 hB1sub.1 ha hb f hf) (ALTCAT_2.th31 hB1sub.1 ha hb g hg) heq)
      (fun a b ha hb _ f hf => by
        have haA := hB2sub.1.1 a ha; have hbA := hB2sub.1.1 b hb
        have hfA := ALTCAT_2.th31 hB2sub.1 ha hb f hf
        obtain ⟨c, d, g, hcA, hdA, hca, hdb, hcd, hgA, hfg⟩ :=
          th33 hA1ne hA2ne F hFcov.1 hFbij.2 haA hbA hfA
        have hcB1 : c ∈ B1.carrier := (hobj c hcA).mpr (hca ▸ ha)
        have hdB1 : d ∈ B1.carrier := (hobj d hdA).mpr (hdb ▸ hb)
        have hgB1 : g ∈ ALTCAT_1.homSet B1.toAltGraph c d :=
          (hmor c d hcA hdA hcd hcB1 hdB1 (hca ▸ ha) (hdb ▸ hb) g hgA).mpr
            (by rw [← hca, ← hdb, ← hfg]; exact hf)
        exact ⟨c, d, g, hcB1, hdB1, mem_ne hgB1, hgB1, hca, hdb, hfg⟩)
  exact ⟨hB1sub, hB2sub, G, hGfun, hGcov, hGbij, hGobj, hGmor⟩

/-- `YELLOW20:57` (`Th57`) — criterion for `B1, B2 are_anti-isomorphic_under F` (contravariant). -/
theorem th57 {A1 A2 B1 B2 : ALTCAT_1.AltCatStr.{u}}
    (hA1ne : A1.carrier ≠ (∅ : TarskiSet.{u})) (hA2ne : A2.carrier ≠ (∅ : TarskiSet.{u}))
    (hA1cat : ALTCAT_3.isCategory A1) (hA2cat : ALTCAT_3.isCategory A2)
    (F : FUNCTOR0.FunctorStr A1.toAltGraph A2.toAltGraph)
    (hFfun : FUNCTOR0.isFunctor F) (hFcon : FUNCTOR0.isContravariantFunctor F)
    (hFbij : FUNCTOR0.isBijective F)
    (hB1ne : B1.carrier ≠ (∅ : TarskiSet.{u})) (hB1sub : ALTCAT_2.isSubcategory A1 B1)
    (hB2ne : B2.carrier ≠ (∅ : TarskiSet.{u})) (hB2sub : ALTCAT_2.isSubcategory A2 B2)
    (hobj : ∀ a, a ∈ A1.carrier → (a ∈ B1.carrier ↔ FUNCTOR0.objMap F.toBimapStr a ∈ B2.carrier))
    (hmor : ∀ a b, a ∈ A1.carrier → b ∈ A1.carrier →
      ALTCAT_1.homSet A1.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      a ∈ B1.carrier → b ∈ B1.carrier →
      FUNCTOR0.objMap F.toBimapStr a ∈ B2.carrier →
      FUNCTOR0.objMap F.toBimapStr b ∈ B2.carrier →
      ∀ f, f ∈ ALTCAT_1.homSet A1.toAltGraph a b →
        (f ∈ ALTCAT_1.homSet B1.toAltGraph a b ↔
          FUNCTOR0.morphMap F a b f ∈ ALTCAT_1.homSet B2.toAltGraph
            (FUNCTOR0.objMap F.toBimapStr b) (FUNCTOR0.objMap F.toBimapStr a))) :
    areAntiIsomorphicUnder F B1 B2 := by
  have hB1cat : ALTCAT_3.isCategory B1 := subcategory_isCategory hA1cat hB1sub
  have hB2cat : ALTCAT_3.isCategory B2 := subcategory_isCategory hA2cat hB2sub
  obtain ⟨G, hGfun, hGcon, hGobj, hGmor⟩ := YELLOW18.sch_ContravariantFunctorLambda hB1ne hB2ne hB1cat hB2cat
    (fun a => FUNCTOR0.objMap F.toBimapStr a)
    (fun a b f => FUNCTOR0.morphMap F a b f)
    (fun a ha => (hobj a (hB1sub.1.1 a ha)).mp ha)
    (fun a b ha hb _ f hf => by
      have haA := hB1sub.1.1 a ha
      have hbA := hB1sub.1.1 b hb
      have hfA := ALTCAT_2.th31 hB1sub.1 ha hb f hf
      exact (hmor a b haA hbA (mem_ne hfA) ha hb
        ((hobj a haA).mp ha) ((hobj b hbA).mp hb) f hfA).mp hf)
    (fun a b c ha hb hc _ _ f g hf hg => by
      have haA := hB1sub.1.1 a ha; have hbA := hB1sub.1.1 b hb; have hcA := hB1sub.1.1 c hc
      have hfA := ALTCAT_2.th31 hB1sub.1 ha hb f hf
      have hgA := ALTCAT_2.th31 hB1sub.1 hb hc g hg
      have hFf := (hmor a b haA hbA (mem_ne hfA) ha hb ((hobj a haA).mp ha) ((hobj b hbA).mp hb) f hfA).mp hf
      have hFg := (hmor b c hbA hcA (mem_ne hgA) hb hc ((hobj b hbA).mp hb) ((hobj c hcA).mp hc) g hgA).mp hg
      obtain ⟨_, _, _, _, rfl, rfl, hFeq⟩ := hFcon.2 a b c f g haA hbA hcA hfA hgA
      rw [← ALTCAT_2.th32 hB1sub.1 hB1sub.2.2 ha hb hc hf hg, hFeq,
          ALTCAT_2.th32 hB2sub.1 hB2sub.2.2 ((hobj c hcA).mp hc) ((hobj b hbA).mp hb) ((hobj a haA).mp ha) hFg hFf])
    (fun a ha => by
      have haA := hB1sub.1.1 a ha
      rw [ALTCAT_2.th34 hA1cat.2.2 hB1sub ha, hFfun.2.1 a haA,
          ALTCAT_2.th34 hA2cat.2.2 hB2sub ((hobj a haA).mp ha)])
  have hGbij : FUNCTOR0.isBijective G :=
    YELLOW18.sch_ContraBijectiveSch hB1ne hB2ne hB1cat hB2cat hGfun hGcon
      (fun a => FUNCTOR0.objMap F.toBimapStr a)
      (fun a b f => FUNCTOR0.morphMap F a b f)
      hGobj hGmor
      (fun a b ha hb heq => th34 hA1ne hA2ne F.toBimapStr hFcon.1 hFbij.1.1 (hB1sub.1.1 a ha) (hB1sub.1.1 b hb) heq)
      (fun a b ha hb _ f g hf hg heq =>
        th35 hA1ne hA2ne F hFcon.1 hFfun.1 hFbij.1.2 (hB1sub.1.1 a ha) (hB1sub.1.1 b hb)
          (ALTCAT_2.th31 hB1sub.1 ha hb f hf) (ALTCAT_2.th31 hB1sub.1 ha hb g hg) heq)
      (fun a b ha hb _ f hf => by
        have haA := hB2sub.1.1 a ha; have hbA := hB2sub.1.1 b hb
        have hfA := ALTCAT_2.th31 hB2sub.1 ha hb f hf
        obtain ⟨c, d, g, hcA, hdA, hcb, hda, hcd, hgA, hfg⟩ :=
          th36 hA1ne hA2ne F hFcon.1 hFbij.2 haA hbA hfA
        have hcB1 : c ∈ B1.carrier := (hobj c hcA).mpr (hcb ▸ hb)
        have hdB1 : d ∈ B1.carrier := (hobj d hdA).mpr (hda ▸ ha)
        have hgB1 : g ∈ ALTCAT_1.homSet B1.toAltGraph c d :=
          (hmor c d hcA hdA hcd hcB1 hdB1 (hcb ▸ hb) (hda ▸ ha) g hgA).mpr
            (by rw [← hcb, ← hda, ← hfg]; exact hf)
        exact ⟨c, d, g, hcB1, hdB1, mem_ne hgB1, hgB1, hcb, hda, hfg⟩)
  exact ⟨hB1sub, hB2sub, G, hGfun, hGcon, hGbij, hGobj, hGmor⟩

end YELLOW20
