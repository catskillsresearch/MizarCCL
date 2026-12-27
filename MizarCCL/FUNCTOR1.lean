module

public import MizarCCL.FUNCTOR0
public import MizarCCL.ALTCAT_2
public import MizarCCL.ALTCAT_1
public import MizarCCL.MSUALG_3
public import MizarCCL.PZFMISC1
public import MizarCCL.PBOOLE
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_1
public import MizarCCL.RELAT_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.TARSKI

/-!
# FUNCTOR1: Basic Properties of Functor Structures

Translation of Mizar Mathematical Library article `FUNCTOR1`
(by Claus Zinn and Wolfgang Jaksch, April 24, 1996).

Covers cluster registrations for reflexive categories and restrictions,
set-level inclusion and bijection lemmas (`th1`–`th3`), composition of
one-to-one/faithful/onto/full/injective/surjective/bijective functors
(`th4`–`th12`), restriction and inclusion functor properties (`th13`–`th14`),
pointwise characterizations of full and faithful covariant functors
(`th15`–`th16`), and algebraic properties of inverse functors
(`lm1`, `th17`–`th21`).
-/

@[expose] public section

namespace FUNCTOR1

universe u

private theorem FunctorStr_ext {C1 C2 : ALTCAT_1.AltGraph.{u}} {F G : FUNCTOR0.FunctorStr C1 C2}
    (hOm : F.ObjectMap = G.ObjectMap) (hMm : F.MorphMap = G.MorphMap) : F = G := by
  cases F with | mk b1 m1 hm1 =>
  cases G with | mk b2 m2 hm2 =>
  cases b1 with | mk o1 ho1 =>
  cases b2 with | mk o2 ho2 =>
  dsimp only at hOm hMm
  subst hOm; subst hMm; rfl

private theorem prod_ne_empty {X Y : TarskiSet.{u}}
    (hX : X ≠ (∅ : TarskiSet.{u})) (hY : Y ≠ (∅ : TarskiSet.{u})) :
    ZFMISC_1.product X Y ≠ (∅ : TarskiSet.{u}) := by
  intro h0
  rcases ZFMISC_1.th90.mp h0 with h | h
  · exact hX h
  · exact hY h

private theorem inter_self (X : TarskiSet.{u}) : X ∩ X = X :=
  TARSKI.extensionality fun x =>
    ⟨fun h => ((XBOOLE_0.def4 X X x).mp h).1, fun h => (XBOOLE_0.def4 X X x).mpr ⟨h, h⟩⟩

private theorem msId_isMSS (I A : TarskiSet.{u}) :
    PBOOLE.isManySortedSet I (MSUALG_3.msId I A) :=
  PBOOLE.msLambda_isManySortedSet I _

private theorem msInv_isMSS (I F : TarskiSet.{u}) :
    PBOOLE.isManySortedSet I (MSUALG_3.msInv I F) :=
  PBOOLE.msLambda_isManySortedSet I _

private theorem id_comp_id_of_sub {D B : TarskiSet.{u}} (hD : D ⊆ B) :
    RELAT_1.id D = RELAT_1.comp (RELAT_1.id D) (RELAT_1.id B) := by
  have hfunD : FUNCT_1.isFunction (RELAT_1.id D) := FUNCT_1.id_isFunction D
  have hfunB : FUNCT_1.isFunction (RELAT_1.id B) := FUNCT_1.id_isFunction B
  have hfunC : FUNCT_1.isFunction (RELAT_1.comp (RELAT_1.id D) (RELAT_1.id B)) :=
    FUNCT_1.comp_isFunction hfunD hfunB
  have hdomD : RELAT_1.dom (RELAT_1.id D) = D := (@RELAT_1.th45 D).1
  have hrngD : RELAT_1.rng (RELAT_1.id D) = D := (@RELAT_1.th45 D).2
  have hdomB : RELAT_1.dom (RELAT_1.id B) = B := (@RELAT_1.th45 B).1
  have hdomC : RELAT_1.dom (RELAT_1.comp (RELAT_1.id D) (RELAT_1.id B)) = D := by
    rw [RELAT_1.th27 (by rw [hrngD, hdomB]; exact hD), hdomD]
  refine FUNCT_1.th2 hfunD hfunC (hdomD.trans hdomC.symm) fun x hx => ?_
  have hxD : x ∈ D := hdomD ▸ hx
  rw [FUNCT_1.th12 hfunD.2 hfunB.2 (hdomC.symm ▸ hxD), FUNCT_1.th18 hxD, FUNCT_1.th18 (hD x hxD)]

private theorem inv_id (X : TarskiSet.{u}) :
    FUNCT_1.inv (RELAT_1.id X) = RELAT_1.id X := by
  have hfun := FUNCT_1.id_isFunction X
  have h11 : FUNCT_1.isOneToOne (RELAT_1.id X) := by
    intro x1 x2 hx1 hx2 heq
    have hx1' : x1 ∈ X := (@RELAT_1.th45 X).1 ▸ hx1
    have hx2' : x2 ∈ X := (@RELAT_1.th45 X).1 ▸ hx2
    rwa [FUNCT_1.th18 hx1', FUNCT_1.th18 hx2'] at heq
  have hinv_fun := FUNCT_1.inv_isFunction hfun h11
  have hdom : RELAT_1.dom (FUNCT_1.inv (RELAT_1.id X)) = X := by
    rw [← (FUNCT_1.th33 h11).1, (@RELAT_1.th45 X).2]
  refine FUNCT_1.th2 hinv_fun hfun (hdom.trans (@RELAT_1.th45 X).1.symm) fun x hx => ?_
  have hxX : x ∈ X := hdom ▸ hx
  rw [FUNCT_1.th18 hxX]
  have h1 := (FUNCT_1.th35 hfun h11 ((@RELAT_1.th45 X).2.symm ▸ hxX)).1
  have h2 : FUNCT_1.apply (FUNCT_1.inv (RELAT_1.id X)) x ∈ X := by
    have hmem : FUNCT_1.apply (FUNCT_1.inv (RELAT_1.id X)) x ∈ RELAT_1.rng (FUNCT_1.inv (RELAT_1.id X)) :=
      FUNCT_1.th3 hinv_fun.2 hx
    rwa [← (FUNCT_1.th33 h11).2, (@RELAT_1.th45 X).1] at hmem
  rwa [FUNCT_1.th18 h2] at h1

private theorem inv_comp {f g : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hf11 : FUNCT_1.isOneToOne f) (hg11 : FUNCT_1.isOneToOne g) :
    FUNCT_1.inv (RELAT_1.comp f g) = RELAT_1.comp (FUNCT_1.inv g) (FUNCT_1.inv f) := by
  have hfg_fun := FUNCT_1.comp_isFunction hf hg
  have hfg_11 := FUNCT_1.th24 hf.2 hg.2 hf11 hg11
  have hL_fun := FUNCT_1.inv_isFunction hfg_fun hfg_11
  have hf_inv := FUNCT_1.inv_isFunction hf hf11
  have hg_inv := FUNCT_1.inv_isFunction hg hg11
  have hR_fun := FUNCT_1.comp_isFunction hg_inv hf_inv
  have hdom : RELAT_1.dom (FUNCT_1.inv (RELAT_1.comp f g)) =
      RELAT_1.dom (RELAT_1.comp (FUNCT_1.inv g) (FUNCT_1.inv f)) := by
    apply TARSKI.extensionality; intro y
    rw [← (FUNCT_1.th33 hfg_11).1]
    constructor
    · intro hy
      rcases (FUNCT_1.def3 hfg_fun.2).mp hy with ⟨x, hx_dom, hfg_x⟩
      rcases (FUNCT_1.th11 hf.2).mp hx_dom with ⟨hx_dom_f, hfx_dom_g⟩
      have hfg_eq : FUNCT_1.apply g (FUNCT_1.apply f x) = y := by
        rw [← FUNCT_1.th12 hf.2 hg.2 hx_dom, hfg_x]
      have hy_rng_g : y ∈ RELAT_1.rng g :=
        hfg_eq ▸ FUNCT_1.th3 hg.2 hfx_dom_g
      have hz_rng_f : FUNCT_1.apply f x ∈ RELAT_1.rng f :=
        FUNCT_1.th3 hf.2 hx_dom_f
      have hy_dom_ginv : y ∈ RELAT_1.dom (FUNCT_1.inv g) := (FUNCT_1.th33 hg11).1.symm ▸ hy_rng_g
      have hginv_y : FUNCT_1.apply (FUNCT_1.inv g) y = FUNCT_1.apply f x := by
        rw [← hfg_eq, (FUNCT_1.th34 hg hg11 hfx_dom_g).1]
      refine (FUNCT_1.th11 hg_inv.2).mpr ⟨hy_dom_ginv, ?_⟩
      rw [hginv_y, ← (FUNCT_1.th33 hf11).1]
      exact hz_rng_f
    · intro hy
      rcases (FUNCT_1.th11 hg_inv.2).mp hy with ⟨hy_dom_ginv, hginv_dom_finv⟩
      have hy_rng_g : y ∈ RELAT_1.rng g := (FUNCT_1.th33 hg11).1 ▸ hy_dom_ginv
      let z := FUNCT_1.apply (FUNCT_1.inv g) y
      have hz_rng_f : z ∈ RELAT_1.rng f := (FUNCT_1.th33 hf11).1 ▸ hginv_dom_finv
      let x := FUNCT_1.apply (FUNCT_1.inv f) z
      have hx_dom_f : x ∈ RELAT_1.dom f := by
        have := FUNCT_1.th3 hf_inv.2 hginv_dom_finv
        rwa [← (FUNCT_1.th33 hf11).2] at this
      have hz_dom_g : z ∈ RELAT_1.dom g := by
        have := FUNCT_1.th3 hg_inv.2 hy_dom_ginv
        rwa [← (FUNCT_1.th33 hg11).2] at this
      have hfx : FUNCT_1.apply f x = z := (FUNCT_1.th35 hf hf11 hz_rng_f).1
      have hgz : FUNCT_1.apply g z = y := (FUNCT_1.th35 hg hg11 hy_rng_g).1
      have hx_dom_fg : x ∈ RELAT_1.dom (RELAT_1.comp f g) :=
        (FUNCT_1.th11 hf.2).mpr ⟨hx_dom_f, hfx.symm ▸ hz_dom_g⟩
      have hfg_x : FUNCT_1.apply (RELAT_1.comp f g) x = y := by
        rw [FUNCT_1.th12 hf.2 hg.2 hx_dom_fg, hfx, hgz]
      exact hfg_x ▸ FUNCT_1.th3 hfg_fun.2 hx_dom_fg
  refine FUNCT_1.th2 hL_fun hR_fun hdom fun y hy => ?_
  have hy_R : y ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_1.inv g) (FUNCT_1.inv f)) := hdom ▸ hy
  rw [FUNCT_1.th12 hg_inv.2 hf_inv.2 hy_R]
  rcases (FUNCT_1.th11 hg_inv.2).mp hy_R with ⟨hy_dom_ginv, hginv_dom_finv⟩
  have hy_rng_g : y ∈ RELAT_1.rng g := (FUNCT_1.th33 hg11).1 ▸ hy_dom_ginv
  let z := FUNCT_1.apply (FUNCT_1.inv g) y
  have hz_rng_f : z ∈ RELAT_1.rng f := (FUNCT_1.th33 hf11).1 ▸ hginv_dom_finv
  let x := FUNCT_1.apply (FUNCT_1.inv f) z
  have hx_dom_f : x ∈ RELAT_1.dom f := by
    have := FUNCT_1.th3 hf_inv.2 hginv_dom_finv
    rwa [← (FUNCT_1.th33 hf11).2] at this
  have hz_dom_g : z ∈ RELAT_1.dom g := by
    have := FUNCT_1.th3 hg_inv.2 hy_dom_ginv
    rwa [← (FUNCT_1.th33 hg11).2] at this
  have hfx : FUNCT_1.apply f x = z := (FUNCT_1.th35 hf hf11 hz_rng_f).1
  have hgz : FUNCT_1.apply g z = y := (FUNCT_1.th35 hg hg11 hy_rng_g).1
  have hx_dom_fg : x ∈ RELAT_1.dom (RELAT_1.comp f g) :=
    (FUNCT_1.th11 hf.2).mpr ⟨hx_dom_f, hfx.symm ▸ hz_dom_g⟩
  have hfg_x : FUNCT_1.apply (RELAT_1.comp f g) x = y := by
    rw [FUNCT_1.th12 hf.2 hg.2 hx_dom_fg, hfx, hgz]
  calc FUNCT_1.apply (FUNCT_1.inv (RELAT_1.comp f g)) y
      = FUNCT_1.apply (FUNCT_1.inv (RELAT_1.comp f g)) (FUNCT_1.apply (RELAT_1.comp f g) x) := by rw [hfg_x]
    _ = x := (FUNCT_1.th34 hfg_fun hfg_11 hx_dom_fg).1

/-! ## Cluster registrations -/

/-- Cluster registration: there exists a non-empty transitive, with-units, reflexive `AltCatStr`. -/
theorem exists_transitive_withUnits_reflexive_AltCatStr :
    ∃ A : ALTCAT_1.AltCatStr.{u},
      A.carrier ≠ (∅ : TarskiSet.{u}) ∧
      ALTCAT_1.isTransitive A.toAltGraph ∧
      ALTCAT_1.isWithUnits A ∧
      ALTCAT_2.isReflexive A.toAltGraph := by
  refine ⟨ALTCAT_1.DiscrCat (TARSKI.singleton (∅ : TarskiSet.{u})), ?_, ?_, ?_, ?_⟩
  · intro h0
    have hmem : (∅ : TarskiSet.{u}) ∈ (ALTCAT_1.DiscrCat (TARSKI.singleton (∅ : TarskiSet.{u}))).carrier :=
      (TARSKI.singleton_iff (∅ : TarskiSet.{u}) ∅).mpr rfl
    exact (XBOOLE_0.empty_iff _).mp (h0 ▸ hmem)
  · intro o1 o2 o3 h1 h2 h3 h12 h23
    have hq := ALTCAT_1.DiscrCat_quasiDiscrete (TARSKI.singleton (∅ : TarskiSet.{u}))
    have e12 : o1 = o2 := hq o1 o2 h1 h2 h12
    have e23 : o2 = o3 := hq o2 o3 h2 h3 h23
    subst e12; subst e23; exact h12
  · exact ALTCAT_1.DiscrCat_withUnits _
  · intro o ho
    have hu := ALTCAT_1.DiscrCat_withUnits (TARSKI.singleton (∅ : TarskiSet.{u}))
    intro h0
    exact (XBOOLE_0.empty_iff _).mp (h0 ▸ (ALTCAT_1.idm_spec hu ho).1)

/-- Cluster registration: every non-empty reflexive `AltCatStr` has a non-empty reflexive `SubCatStr`. -/
theorem exists_nonEmpty_reflexive_SubCatStr {A : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hR : ALTCAT_2.isReflexive A.toAltGraph) :
    ∃ B : ALTCAT_1.AltCatStr.{u},
      ALTCAT_2.isSubCatStr A B ∧
      B.carrier ≠ (∅ : TarskiSet.{u}) ∧
      ALTCAT_2.isReflexive B.toAltGraph :=
  ⟨A, ALTCAT_2.th20 A, hA, hR⟩

/-- Cluster registration: if `F : C1 → C2` is feasible and `A` is a non-empty reflexive `SubCatStr`
of `C1`, then `F | A` is feasible. -/
theorem restrictFunctor_feasible {C1 C2 A : ALTCAT_1.AltCatStr.{u}}
    (hSub : ALTCAT_2.isSubCatStr C1 A)
    (hA : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u}))
    (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.FunctorStr C1.toAltGraph C2.toAltGraph)
    (hfeas : FUNCTOR0.isFeasible F.toBimapStr) :
    FUNCTOR0.isFeasible (FUNCTOR0.restrictFunctor hSub hA hC1 hC2 F).toBimapStr :=
  FUNCTOR0.compFunctor_feasible hA hC1 hC2 F (FUNCTOR0.inclFunctor hSub)
    (FUNCTOR0.inclFunctor_isFeasible hSub) hfeas

/-- Cluster registration: `id X` is onto `X`. -/
theorem id_isOnto (X : TarskiSet.{u}) : FUNCT_2.isOnto (RELAT_1.id X) X :=
  (@RELAT_1.th45 X).2

/-! ## Set-level inclusion and bijection lemmas (`Th1`–`Th3`) -/

/-- `FUNCTOR1:1` (`Th1`) — for `B, C ⊆ A` and `D ⊆ B` with `C = D`, `incl C = incl B * incl D`. -/
theorem th1 {A B C D : TarskiSet.{u}}
    (_hB : B ⊆ A) (_hC : C ⊆ A) (hD : D ⊆ B) (hCD : C = D) :
    FUNCT_3.incl C = RELAT_1.comp (FUNCT_3.incl D) (FUNCT_3.incl B) := by
  unfold FUNCT_3.incl
  rw [hCD]
  exact id_comp_id_of_sub hD

/-- `FUNCTOR1:2` (`Th2`) — if `f : X → Y` is bijective, then `f"` is a function from `Y` to `X`. -/
theorem th2 {X Y f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) (hbij : FUNCT_2.isBijective f Y) :
    FUNCT_2.isFunctionOf (FUNCT_1.inv f) Y X := by
  have hfun := FUNCT_2.functionOf_isFunction hf
  have h11 : FUNCT_1.isOneToOne f := hbij.1
  have honto : RELAT_1.rng f = Y := hbij.2
  have hinv_fun := FUNCT_1.inv_isFunction hfun h11
  have hdom : RELAT_1.dom (FUNCT_1.inv f) = Y := by
    rw [← (FUNCT_1.th33 h11).1, honto]
  have hrng : RELAT_1.rng (FUNCT_1.inv f) ⊆ X := by
    rw [← (FUNCT_1.th33 h11).2]
    exact FUNCT_2.functionOf_dom_sub hf
  exact FUNCT_2.functionOf_of hinv_fun hdom hrng

/-- `FUNCTOR1:3` (`Th3`) — composition of bijective functions `f : X → Y` and `g : Y → Z` is bijective. -/
theorem th3 {X Y Z f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) (hg : FUNCT_2.isFunctionOf g Y Z)
    (hfbij : FUNCT_2.isBijective f Y) (hgbij : FUNCT_2.isBijective g Z) :
    ∃ h, FUNCT_2.isFunctionOf h X Z ∧ h = RELAT_1.comp f g ∧ FUNCT_2.isBijective h Z := by
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hgfun := FUNCT_2.functionOf_isFunction hg
  have hcomp_fun := FUNCT_1.comp_isFunction hffun hgfun
  have h11 : FUNCT_1.isOneToOne (RELAT_1.comp f g) :=
    FUNCT_1.th24 hffun.2 hgfun.2 hfbij.1 hgbij.1
  have honto : RELAT_1.rng (RELAT_1.comp f g) = Z := by
    have hdom_g : RELAT_1.dom g ⊆ RELAT_1.rng f := by
      rw [hfbij.2]; exact FUNCT_2.functionOf_dom_sub hg
    rw [RELAT_1.th28 hdom_g, hgbij.2]
  have hrng_sub : RELAT_1.rng (RELAT_1.comp f g) ⊆ Z := honto ▸ TARSKI.subset_refl Z
  have hfo : FUNCT_2.isFunctionOf (RELAT_1.comp f g) X Z := by
    have := Classical.propDecidable (Z = (∅ : TarskiSet.{u}))
    by_cases hZ : Z = (∅ : TarskiSet.{u})
    · have hcomp0 : RELAT_1.comp f g = (∅ : TarskiSet.{u}) :=
        RELAT_1.th41 hcomp_fun.1 (Or.inr (honto.trans hZ))
      rw [hZ, hcomp0]
      exact FUNCT_2.empty_isFunctionOf X
    · have hYne : Y ≠ (∅ : TarskiSet.{u}) := by
        intro hY0
        have hdg0 : RELAT_1.dom g = (∅ : TarskiSet.{u}) :=
          TARSKI.extensionality fun x =>
            ⟨fun hx => hY0 ▸ FUNCT_2.functionOf_dom_sub hg x hx,
             fun hx => False.elim ((XBOOLE_0.empty_iff _).mp hx)⟩
        have hg0 : g = (∅ : TarskiSet.{u}) := RELAT_1.th41 hgfun.1 (Or.inl hdg0)
        exact hZ (hgbij.2.symm.trans (hg0 ▸ RELAT_1.th38.2))
      have hdom_f : RELAT_1.dom f = X := FUNCT_2.functionOf_dom_eq hf hYne
      have hdom_g : RELAT_1.dom g = Y := FUNCT_2.functionOf_dom_eq hg hZ
      have hdom_comp : RELAT_1.dom (RELAT_1.comp f g) = X := by
        rw [RELAT_1.th27 (by rw [hfbij.2, hdom_g]), hdom_f]
      exact FUNCT_2.functionOf_of hcomp_fun hdom_comp hrng_sub
  exact ⟨RELAT_1.comp f g, hfo, rfl, ⟨h11, honto⟩⟩

/-! ## Inclusion composition and functor preservation (`Th4`–`Th12`) -/

/-- `FUNCTOR1:4` (`Th4`) — if `B` is a `SubCatStr` of `A`, `C` of `A`, `D` of `B`, and `C = D`,
then `incl C = incl B * incl D`. -/
theorem th4 {A B C D : ALTCAT_1.AltCatStr.{u}}
    (hSubB : ALTCAT_2.isSubCatStr A B)
    (hSubC : ALTCAT_2.isSubCatStr A C)
    (hSubD : ALTCAT_2.isSubCatStr B D)
    (hA : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hC : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hCD : C = D) :
    FUNCTOR0.inclFunctor hSubC =
      FUNCTOR0.compFunctor hC hB hA (FUNCTOR0.inclFunctor hSubB)
        (hCD ▸ FUNCTOR0.inclFunctor hSubD)
        (by subst hCD; exact FUNCTOR0.inclFunctor_isFeasible hSubD) := by
  subst hCD
  refine FunctorStr_ext ?_ ?_
  · dsimp only [FUNCTOR0.inclFunctor, FUNCTOR0.compFunctor]
    have hsub : ZFMISC_1.product C.carrier C.carrier ⊆ ZFMISC_1.product B.carrier B.carrier :=
      ZFMISC_1.th96 hSubD.1 hSubD.1
    exact id_comp_id_of_sub hsub
  · dsimp only [FUNCTOR0.inclFunctor, FUNCTOR0.compFunctor]
    let I := ZFMISC_1.product C.carrier C.carrier
    let J := ZFMISC_1.product B.carrier B.carrier
    have hsub : I ⊆ J := ZFMISC_1.th96 hSubD.1 hSubD.1
    have hL_mss : PBOOLE.isManySortedSet I (MSUALG_3.msId I C.Arrows) := msId_isMSS I C.Arrows
    have hR1_mss : PBOOLE.isManySortedSet I (RELAT_1.comp (RELAT_1.id I) (MSUALG_3.msId J B.Arrows)) := by
      have hJ : PBOOLE.isManySortedSet J (MSUALG_3.msId J B.Arrows) := msId_isMSS J B.Arrows
      refine ⟨FUNCT_1.comp_isFunction (FUNCT_1.id_isFunction I) hJ.1, ?_⟩
      apply TARSKI.extensionality; intro x; constructor
      · intro hx
        have h1 := ((FUNCT_1.th11 (FUNCT_1.id_isFunction I).2).mp hx).1
        rwa [(@RELAT_1.th45 I).1] at h1
      · intro hx
        have hxdom : x ∈ RELAT_1.dom (RELAT_1.id I) := (@RELAT_1.th45 I).1.symm ▸ hx
        refine (FUNCT_1.th11 (FUNCT_1.id_isFunction I).2).mpr ⟨hxdom, ?_⟩
        rw [FUNCT_1.th18 hx, hJ.2]
        exact hsub x hx
    have hR_mss : PBOOLE.isManySortedSet I
        (PBOOLE.msComp (RELAT_1.comp (RELAT_1.id I) (MSUALG_3.msId J B.Arrows)) (MSUALG_3.msId I C.Arrows)) := by
      have h19 := PBOOLE.def19 (RELAT_1.comp (RELAT_1.id I) (MSUALG_3.msId J B.Arrows)) (MSUALG_3.msId I C.Arrows)
      refine ⟨PBOOLE.msComp_isFunction _ _, ?_⟩
      rw [h19.1, hL_mss.2, hR1_mss.2, inter_self]
    apply FUNCT_1.th2 hL_mss.1 hR_mss.1 (hL_mss.2.trans hR_mss.2.symm)
    intro i hi
    have hiI : i ∈ I := hL_mss.2 ▸ hi
    have hiJ : i ∈ J := hsub i hiI
    have h19 := PBOOLE.def19 (RELAT_1.comp (RELAT_1.id I) (MSUALG_3.msId J B.Arrows)) (MSUALG_3.msId I C.Arrows)
    have hi_dom : i ∈ RELAT_1.dom (PBOOLE.msComp (RELAT_1.comp (RELAT_1.id I) (MSUALG_3.msId J B.Arrows)) (MSUALG_3.msId I C.Arrows)) :=
      hR_mss.2.symm ▸ hiI
    rw [h19.2 i hi_dom]
    have hi_r1 : i ∈ RELAT_1.dom (RELAT_1.comp (RELAT_1.id I) (MSUALG_3.msId J B.Arrows)) := hR1_mss.2.symm ▸ hiI
    rw [FUNCT_1.th12 (FUNCT_1.id_isFunction I).2 (msId_isMSS J B.Arrows).1.2 hi_r1,
        FUNCT_1.th18 hiI, MSUALG_3.def1 hiI, MSUALG_3.def1 hiJ]
    exact id_comp_id_of_sub (hSubD.2.1.2 i (C.arrows_mss.2.symm ▸ hiI))

/-- `FUNCTOR1:5` (`Th5`) — if `F` is bijective, then `F.ObjectMap` is bijective and `F.MorphMap` is `"1-1"`. -/
theorem th5 {A B : ALTCAT_1.AltGraph.{u}}
    (F : FUNCTOR0.FunctorStr A B) (hbij : FUNCTOR0.isBijective F) :
    FUNCT_2.isBijective F.ObjectMap (ZFMISC_1.product B.carrier B.carrier) ∧
    MSUALG_3.isMSOneToOne F.MorphMap :=
  ⟨⟨hbij.1.1, hbij.2.2⟩, hbij.1.2⟩

/-- `FUNCTOR1:6` (`Th6`) — composition of one-to-one functors is one-to-one. -/
theorem th6 {C1 C2 C3 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u}))
    (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (hC3 : C3.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.FunctorStr C1 C2) (G : FUNCTOR0.FunctorStr C2 C3)
    (hfeas : FUNCTOR0.isFeasible F.toBimapStr)
    (hF11 : FUNCTOR0.isOneToOne F.toBimapStr)
    (hG11 : FUNCTOR0.isOneToOne G.toBimapStr) :
    FUNCTOR0.isOneToOne (FUNCTOR0.compFunctor hC1 hC2 hC3 G F hfeas).toBimapStr :=
  FUNCT_1.th24 (FUNCT_2.functionOf_isFunction F.objectMap_bif).2
    (FUNCT_2.functionOf_isFunction G.objectMap_bif).2 hF11 hG11

/-- `FUNCTOR1:7` (`Th7`) — composition of faithful functors is faithful. -/
theorem th7 {C1 C2 C3 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u}))
    (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (hC3 : C3.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.FunctorStr C1 C2) (G : FUNCTOR0.FunctorStr C2 C3)
    (hfeas : FUNCTOR0.isFeasible F.toBimapStr)
    (hFf : FUNCTOR0.isFaithful F) (hGf : FUNCTOR0.isFaithful G) :
    FUNCTOR0.isFaithful (FUNCTOR0.compFunctor hC1 hC2 hC3 G F hfeas) := by
  have hC2p := prod_ne_empty hC2 hC2
  have hC3p := prod_ne_empty hC3 hC3
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hF_ms := (FUNCTOR0.def4 hC2p).mp F.morphMap_untrans
  have hG_ms := (FUNCTOR0.def4 hC3p).mp G.morphMap_untrans
  have hGF_dom : RELAT_1.dom (RELAT_1.comp F.ObjectMap G.MorphMap) = ZFMISC_1.product C1.carrier C1.carrier := by
    have hdom_F : RELAT_1.dom F.ObjectMap = ZFMISC_1.product C1.carrier C1.carrier := F.objectMap_bif.2.1 hC2p
    have hrng_F : RELAT_1.rng F.ObjectMap ⊆ RELAT_1.dom G.MorphMap := by
      rw [hG_ms.1.2]; exact FUNCT_2.functionOf_rng_sub F.objectMap_bif
    rw [RELAT_1.th27 hrng_F, hdom_F]
  intro i hi
  have h19 := PBOOLE.def19 (RELAT_1.comp F.ObjectMap G.MorphMap) F.MorphMap
  have hi_dom : i ∈ RELAT_1.dom F.MorphMap := by
    have := h19.1 ▸ hi
    exact ((XBOOLE_0.def4 _ _ _).mp this).1
  have hi_GF : i ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap G.MorphMap) := by
    have := h19.1 ▸ hi
    exact ((XBOOLE_0.def4 _ _ _).mp this).2
  dsimp only [FUNCTOR0.compFunctor] at hi ⊢
  rw [h19.2 i hi]
  have hfi := FUNCT_2.functionOf_isFunction (hF_ms.2 i (hF_ms.1.2 ▸ hi_dom))
  have hgi_val : FUNCT_1.apply (RELAT_1.comp F.ObjectMap G.MorphMap) i =
      FUNCT_1.apply G.MorphMap (FUNCT_1.apply F.ObjectMap i) :=
    FUNCT_1.th12 hF_fun.2 hG_ms.1.1.2 hi_GF
  have hFi2 : FUNCT_1.apply F.ObjectMap i ∈ ZFMISC_1.product C2.carrier C2.carrier :=
    FUNCT_2.functionOf_rng_sub F.objectMap_bif _ (FUNCT_1.th3 hF_fun.2 (F.objectMap_bif.2.1 hC2p ▸ (hGF_dom ▸ hi_GF)))
  have hgi := FUNCT_2.functionOf_isFunction (hG_ms.2 _ hFi2)
  rw [hgi_val]
  exact FUNCT_1.th24 hfi.2 hgi.2 (hFf i hi_dom) (hGf _ (hG_ms.1.2.symm ▸ hFi2))

/-- `FUNCTOR1:8` (`Th8`) — composition of onto functors is onto. -/
theorem th8 {C1 C2 C3 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u}))
    (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (hC3 : C3.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.FunctorStr C1 C2) (G : FUNCTOR0.FunctorStr C2 C3)
    (hfeas : FUNCTOR0.isFeasible F.toBimapStr)
    (hFonto : FUNCTOR0.isOnto F.toBimapStr)
    (hGonto : FUNCTOR0.isOnto G.toBimapStr) :
    FUNCTOR0.isOnto (FUNCTOR0.compFunctor hC1 hC2 hC3 G F hfeas).toBimapStr := by
  dsimp only [FUNCTOR0.isOnto, FUNCT_2.isOnto, FUNCTOR0.compFunctor] at hFonto hGonto ⊢
  have hdom_G : RELAT_1.dom G.ObjectMap ⊆ RELAT_1.rng F.ObjectMap := by
    rw [hFonto]; exact FUNCT_2.functionOf_dom_sub G.objectMap_bif
  rw [RELAT_1.th28 hdom_G, hGonto]

/-- `FUNCTOR1:9` (`Th9`) — composition of full functors is full. -/
theorem th9 {C1 C2 C3 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u}))
    (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (hC3 : C3.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.FunctorStr C1 C2) (G : FUNCTOR0.FunctorStr C2 C3)
    (hfeas : FUNCTOR0.isFeasible F.toBimapStr)
    (hFfull : FUNCTOR0.isFull F) (hGfull : FUNCTOR0.isFull G) :
    FUNCTOR0.isFull (FUNCTOR0.compFunctor hC1 hC2 hC3 G F hfeas) := by
  have hC2p := prod_ne_empty hC2 hC2
  have hC3p := prod_ne_empty hC3 hC3
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hG_fun := FUNCT_2.functionOf_isFunction G.objectMap_bif
  have hF_ms := (FUNCTOR0.def4 hC2p).mp F.morphMap_untrans
  have hG_ms := (FUNCTOR0.def4 hC3p).mp G.morphMap_untrans
  have hGF_dom : RELAT_1.dom (RELAT_1.comp F.ObjectMap G.MorphMap) = ZFMISC_1.product C1.carrier C1.carrier := by
    have hdom_F : RELAT_1.dom F.ObjectMap = ZFMISC_1.product C1.carrier C1.carrier := F.objectMap_bif.2.1 hC2p
    have hrng_F : RELAT_1.rng F.ObjectMap ⊆ RELAT_1.dom G.MorphMap := by
      rw [hG_ms.1.2]; exact FUNCT_2.functionOf_rng_sub F.objectMap_bif
    rw [RELAT_1.th27 hrng_F, hdom_F]
  intro i hi
  have hi_F : i ∈ RELAT_1.dom F.ObjectMap := F.objectMap_bif.2.1 hC2p ▸ hi
  have hFi2 : FUNCT_1.apply F.ObjectMap i ∈ ZFMISC_1.product C2.carrier C2.carrier :=
    FUNCT_2.functionOf_rng_sub F.objectMap_bif _ (FUNCT_1.th3 hF_fun.2 hi_F)
  have h19 := PBOOLE.def19 (RELAT_1.comp F.ObjectMap G.MorphMap) F.MorphMap
  have hi_mm : i ∈ RELAT_1.dom (PBOOLE.msComp (RELAT_1.comp F.ObjectMap G.MorphMap) F.MorphMap) := by
    rw [h19.1, hF_ms.1.2, hGF_dom, inter_self]; exact hi
  dsimp only [FUNCTOR0.compFunctor]
  rw [h19.2 i hi_mm, FUNCT_1.th12 hF_fun.2 hG_ms.1.1.2 (hGF_dom.symm ▸ hi)]
  have hFi_rng : RELAT_1.rng (FUNCT_1.apply F.MorphMap i) =
      FUNCT_1.apply (RELAT_1.comp F.ObjectMap C2.Arrows) i := hFfull i hi
  have hGi_rng : RELAT_1.rng (FUNCT_1.apply G.MorphMap (FUNCT_1.apply F.ObjectMap i)) =
      FUNCT_1.apply (RELAT_1.comp G.ObjectMap C3.Arrows) (FUNCT_1.apply F.ObjectMap i) :=
    hGfull _ hFi2
  have hGi_fo := hG_ms.2 _ hFi2
  have hdom_Gi : RELAT_1.dom (FUNCT_1.apply G.MorphMap (FUNCT_1.apply F.ObjectMap i)) ⊆
      RELAT_1.rng (FUNCT_1.apply F.MorphMap i) := by
    rw [hFi_rng]
    have hi_c2 : i ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap C2.Arrows) :=
      (FUNCTOR0.msComp_isManySortedSet hC2p F.objectMap_bif C2.arrows_mss).2.symm ▸ hi
    rw [FUNCT_1.th12 hF_fun.2 C2.arrows_mss.1.2 hi_c2]
    exact FUNCT_2.functionOf_dom_sub hGi_fo
  rw [RELAT_1.th28 hdom_Gi, hGi_rng]
  have hi_comp : i ∈ RELAT_1.dom (RELAT_1.comp (RELAT_1.comp F.ObjectMap G.ObjectMap) C3.Arrows) := by
    have hFG_bif : FUNCT_2.isFunctionOf (RELAT_1.comp F.ObjectMap G.ObjectMap)
        (ZFMISC_1.product C1.carrier C1.carrier) (ZFMISC_1.product C3.carrier C3.carrier) :=
      (FUNCTOR0.compFunctor hC1 hC2 hC3 G F hfeas).objectMap_bif
    exact (FUNCTOR0.msComp_isManySortedSet hC3p hFG_bif C3.arrows_mss).2.symm ▸ hi
  have hFi_comp : FUNCT_1.apply F.ObjectMap i ∈ RELAT_1.dom (RELAT_1.comp G.ObjectMap C3.Arrows) :=
    (FUNCTOR0.msComp_isManySortedSet hC3p G.objectMap_bif C3.arrows_mss).2.symm ▸ hFi2
  have hi_FG : i ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap G.ObjectMap) :=
    (FUNCT_1.th11 hF_fun.2).mpr ⟨hi_F, G.objectMap_bif.2.1 hC3p ▸ hFi2⟩
  rw [FUNCT_1.th12 (FUNCT_1.comp_isFunction hF_fun hG_fun).2 C3.arrows_mss.1.2 hi_comp,
      FUNCT_1.th12 hF_fun.2 hG_fun.2 hi_FG,
      FUNCT_1.th12 hG_fun.2 C3.arrows_mss.1.2 hFi_comp]

/-- `FUNCTOR1:10` (`Th10`) — composition of injective functors is injective. -/
theorem th10 {C1 C2 C3 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u}))
    (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (hC3 : C3.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.FunctorStr C1 C2) (G : FUNCTOR0.FunctorStr C2 C3)
    (hfeas : FUNCTOR0.isFeasible F.toBimapStr)
    (hFinj : FUNCTOR0.isInjective F) (hGinj : FUNCTOR0.isInjective G) :
    FUNCTOR0.isInjective (FUNCTOR0.compFunctor hC1 hC2 hC3 G F hfeas) :=
  ⟨th6 hC1 hC2 hC3 F G hfeas hFinj.1 hGinj.1, th7 hC1 hC2 hC3 F G hfeas hFinj.2 hGinj.2⟩

/-- `FUNCTOR1:11` (`Th11`) — composition of surjective functors is surjective. -/
theorem th11 {C1 C2 C3 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u}))
    (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (hC3 : C3.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.FunctorStr C1 C2) (G : FUNCTOR0.FunctorStr C2 C3)
    (hfeas : FUNCTOR0.isFeasible F.toBimapStr)
    (hFsurj : FUNCTOR0.isSurjective F) (hGsurj : FUNCTOR0.isSurjective G) :
    FUNCTOR0.isSurjective (FUNCTOR0.compFunctor hC1 hC2 hC3 G F hfeas) :=
  ⟨th9 hC1 hC2 hC3 F G hfeas hFsurj.1 hGsurj.1, th8 hC1 hC2 hC3 F G hfeas hFsurj.2 hGsurj.2⟩

/-- `FUNCTOR1:12` (`Th12`) — composition of bijective functors is bijective. -/
theorem th12 {C1 C2 C3 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u}))
    (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (hC3 : C3.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.FunctorStr C1 C2) (G : FUNCTOR0.FunctorStr C2 C3)
    (hfeas : FUNCTOR0.isFeasible F.toBimapStr)
    (hFbij : FUNCTOR0.isBijective F) (hGbij : FUNCTOR0.isBijective G) :
    FUNCTOR0.isBijective (FUNCTOR0.compFunctor hC1 hC2 hC3 G F hfeas) :=
  ⟨th10 hC1 hC2 hC3 F G hfeas hFbij.1 hGbij.1, th11 hC1 hC2 hC3 F G hfeas hFbij.2 hGbij.2⟩

/-! ## Restriction and inclusion operator (`Th13`–`Th14`) -/

/-- `FUNCTOR1:13` (`Th13`) — transitivity of restriction: if `C = D`, then `F | C = (F | B) | D`. -/
theorem th13 {A I B C D : ALTCAT_1.AltCatStr.{u}}
    (hSubB : ALTCAT_2.isSubCatStr A B)
    (hSubC : ALTCAT_2.isSubCatStr A C)
    (hSubD : ALTCAT_2.isSubCatStr B D)
    (hA : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hI : I.carrier ≠ (∅ : TarskiSet.{u}))
    (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hC : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hCD : C = D)
    (F : FUNCTOR0.FunctorStr A.toAltGraph I.toAltGraph) :
    FUNCTOR0.restrictFunctor hSubC hC hA hI F =
      hCD ▸ FUNCTOR0.restrictFunctor hSubD (hCD ▸ hC) hB hI
        (FUNCTOR0.restrictFunctor hSubB hB hA hI F) := by
  subst hCD
  unfold FUNCTOR0.restrictFunctor
  have h4 := th4 hSubB hSubC hSubD hA hB hC rfl
  have hcomp_eq : FUNCTOR0.compFunctor hC hA hI F (FUNCTOR0.inclFunctor hSubC)
      (FUNCTOR0.inclFunctor_isFeasible hSubC) =
      FUNCTOR0.compFunctor hC hA hI F
        (FUNCTOR0.compFunctor hC hB hA (FUNCTOR0.inclFunctor hSubB) (FUNCTOR0.inclFunctor hSubD)
          (FUNCTOR0.inclFunctor_isFeasible hSubD))
        (FUNCTOR0.compFunctor_feasible hC hB hA (FUNCTOR0.inclFunctor hSubB) (FUNCTOR0.inclFunctor hSubD)
          (FUNCTOR0.inclFunctor_isFeasible hSubD) (FUNCTOR0.inclFunctor_isFeasible hSubB)) := by
    refine FunctorStr_ext ?_ ?_ <;> dsimp only [FUNCTOR0.compFunctor] <;> rw [h4] <;> rfl
  exact hcomp_eq.trans (FUNCTOR0.th32 hC hB hA hI F (FUNCTOR0.inclFunctor hSubB) (FUNCTOR0.inclFunctor hSubD)
    (FUNCTOR0.inclFunctor_isFeasible hSubD)
    (FUNCTOR0.inclFunctor_isFeasible hSubB)).symm

/-- `FUNCTOR1:14` (`Th14`) — a `SubCatStr` `B` of `A` is full iff `incl B` is full. -/
theorem th14 {A B : ALTCAT_1.AltCatStr.{u}}
    (hSub : ALTCAT_2.isSubCatStr A B) :
    ALTCAT_2.isFull A B ↔ FUNCTOR0.isFull (FUNCTOR0.inclFunctor hSub) := by
  let I := ZFMISC_1.product B.carrier B.carrier
  have hcomp_eq : RELAT_1.comp (RELAT_1.id I) A.Arrows = RELAT_1.restrict A.Arrows I := by
    have hdom_sub : I ⊆ RELAT_1.dom A.Arrows := by
      rw [A.arrows_mss.2]; exact ZFMISC_1.th96 hSub.1 hSub.1
    have hcomp_fun := FUNCT_1.comp_isFunction (FUNCT_1.id_isFunction I) A.arrows_mss.1
    have hrest_fun := FUNCT_1.restrict_isFunction (X := I) A.arrows_mss.1
    have hdom_c : RELAT_1.dom (RELAT_1.comp (RELAT_1.id I) A.Arrows) = I := by
      have hrng_sub : RELAT_1.rng (RELAT_1.id I) ⊆ RELAT_1.dom A.Arrows := by
        rw [(@RELAT_1.th45 I).2]; exact hdom_sub
      rw [RELAT_1.th27 hrng_sub, (@RELAT_1.th45 I).1]
    have hdom_r : RELAT_1.dom (RELAT_1.restrict A.Arrows I) = I := by
      rw [RELAT_1.th61]
      exact TARSKI.extensionality fun x => ⟨fun hx => ((XBOOLE_0.def4 _ _ _).mp hx).2, fun hx => (XBOOLE_0.def4 _ _ _).mpr ⟨hdom_sub x hx, hx⟩⟩
    apply FUNCT_1.th2 hcomp_fun hrest_fun (hdom_c.trans hdom_r.symm)
    intro i hi
    have hiI : i ∈ I := hdom_c ▸ hi
    rw [FUNCT_1.th12 (FUNCT_1.id_isFunction I).2 A.arrows_mss.1.2 hi,
        FUNCT_1.th18 hiI, FUNCT_1.th49 A.arrows_mss.1.2 hiI]
  constructor
  · intro hfull i hi
    dsimp only [FUNCTOR0.inclFunctor]
    rw [MSUALG_3.def1 hi, (@RELAT_1.th45 _).2, hcomp_eq, ← hfull]
  · intro hfull
    unfold ALTCAT_2.isFull
    have hrest_fun := FUNCT_1.restrict_isFunction (X := I) A.arrows_mss.1
    have hdom_sub : I ⊆ RELAT_1.dom A.Arrows := by
      rw [A.arrows_mss.2]; exact ZFMISC_1.th96 hSub.1 hSub.1
    have hdom_r : RELAT_1.dom (RELAT_1.restrict A.Arrows I) = I := by
      rw [RELAT_1.th61]
      exact TARSKI.extensionality fun x => ⟨fun hx => ((XBOOLE_0.def4 _ _ _).mp hx).2, fun hx => (XBOOLE_0.def4 _ _ _).mpr ⟨hdom_sub x hx, hx⟩⟩
    apply FUNCT_1.th2 B.arrows_mss.1 hrest_fun (B.arrows_mss.2.trans hdom_r.symm)
    intro i hi
    have hiI : i ∈ I := by rw [B.arrows_mss.2] at hi; exact hi
    have hfi := hfull i hiI
    dsimp only [FUNCTOR0.inclFunctor] at hfi
    rw [MSUALG_3.def1 hiI, (@RELAT_1.th45 _).2, hcomp_eq] at hfi
    exact hfi

/-! ## Pointwise characterizations of full and faithful (`Th15`–`Th16`) -/

/-- `FUNCTOR1:15` (`Th15`) — a Covariant functor `F : C1 → C2` is full iff every `MorphMap F o1 o2` is onto. -/
theorem th15 {C1 C2 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u}))
    (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.FunctorStr C1 C2) (hCov : FUNCTOR0.isCovariant F.toBimapStr) :
    FUNCTOR0.isFull F ↔
      ∀ o1 o2, o1 ∈ C1.carrier → o2 ∈ C1.carrier →
        FUNCT_2.isOnto (FUNCTOR0.MorphMap F o1 o2)
          (ALTCAT_1.homSet C2 (FUNCTOR0.objMap F.toBimapStr o1) (FUNCTOR0.objMap F.toBimapStr o2)) := by
  have hC2p := prod_ne_empty hC2 hC2
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hpair : ∀ o1 o2, o1 ∈ C1.carrier → o2 ∈ C1.carrier →
      FUNCT_1.apply F.ObjectMap (TARSKI.pair o1 o2) =
        TARSKI.pair (FUNCTOR0.objMap F.toBimapStr o1) (FUNCTOR0.objMap F.toBimapStr o2) := by
    intro o1 o2 h1 h2
    exact FUNCTOR0.th22 hC1 hC2 F.toBimapStr hCov h1 h2
  constructor
  · intro hfull o1 o2 h1 h2
    unfold FUNCT_2.isOnto FUNCTOR0.MorphMap
    have hp : TARSKI.pair o1 o2 ∈ ZFMISC_1.product C1.carrier C1.carrier := ZFMISC_1.th87.mpr ⟨h1, h2⟩
    have hfi := hfull _ hp
    have hp_comp : TARSKI.pair o1 o2 ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap C2.Arrows) :=
      (FUNCTOR0.msComp_isManySortedSet hC2p F.objectMap_bif C2.arrows_mss).2.symm ▸ hp
    rw [hfi, FUNCT_1.th12 hF_fun.2 C2.arrows_mss.1.2 hp_comp, hpair o1 o2 h1 h2]
    rfl
  · intro honto i hi
    rcases (ZFMISC_1.def2 C1.carrier C1.carrier i).mp hi with ⟨o1, o2, h1, h2, rfl⟩
    have hp_comp : TARSKI.pair o1 o2 ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap C2.Arrows) :=
      (FUNCTOR0.msComp_isManySortedSet hC2p F.objectMap_bif C2.arrows_mss).2.symm ▸ hi
    rw [FUNCT_1.th12 hF_fun.2 C2.arrows_mss.1.2 hp_comp, hpair o1 o2 h1 h2]
    exact honto o1 o2 h1 h2

/-- `FUNCTOR1:16` (`Th16`) — a Covariant functor `F : C1 → C2` is faithful iff every `MorphMap F o1 o2` is one-to-one. -/
theorem th16 {C1 C2 : ALTCAT_1.AltGraph.{u}}
    (F : FUNCTOR0.FunctorStr C1 C2) :
    FUNCTOR0.isFaithful F ↔
      ∀ o1 o2, o1 ∈ C1.carrier → o2 ∈ C1.carrier →
        FUNCT_1.isOneToOne (FUNCTOR0.MorphMap F o1 o2) := by
  have hdom : RELAT_1.dom F.MorphMap = ZFMISC_1.product C1.carrier C1.carrier := F.morphMap_untrans.1.2
  constructor
  · intro hfaith o1 o2 h1 h2
    exact hfaith (TARSKI.pair o1 o2) (hdom.symm ▸ ZFMISC_1.th87.mpr ⟨h1, h2⟩)
  · intro h11 i hi
    have hiP : i ∈ ZFMISC_1.product C1.carrier C1.carrier := hdom ▸ hi
    rcases (ZFMISC_1.def2 C1.carrier C1.carrier i).mp hiP with ⟨o1, o2, h1, h2, rfl⟩
    exact h11 o1 o2 h1 h2

/-! ## Inversion of Functor Structures (`Lm1`, `Th17`–`Th21`) -/

/-- `FUNCTOR1:Lm1` — if `H : A → B` is a `"1-1"`, `"onto"` ManySortedFunction with `A` transformable
to `B` and `H1 = H""`, then `H ** H1 = id B` and `H1 ** H = id A`. -/
theorem lm1 {I A B H H1 : TarskiSet.{u}}
    (htr : PZFMISC1.is_transformable_to I A B)
    (hH : PBOOLE.isManySortedFunctionOf I A B H)
    (h11 : MSUALG_3.isMSOneToOne H) (honto : MSUALG_3.isMSOnto I B H)
    (hH1 : H1 = MSUALG_3.msInv I H) :
    PBOOLE.msComp H H1 = MSUALG_3.msId I B ∧ PBOOLE.msComp H1 H = MSUALG_3.msId I A := by
  subst hH1
  have hinv_ms : PBOOLE.isManySortedFunctionOf I B A (MSUALG_3.msInv I H) :=
    MSUALG_3.msInv_isMSFunOf hH h11 honto
  have h19_L := PBOOLE.def19 H (MSUALG_3.msInv I H)
  have h19_R := PBOOLE.def19 (MSUALG_3.msInv I H) H
  have hdom_L : RELAT_1.dom (PBOOLE.msComp H (MSUALG_3.msInv I H)) = I := by
    rw [h19_L.1, hinv_ms.1.2, hH.1.2, inter_self]
  have hdom_R : RELAT_1.dom (PBOOLE.msComp (MSUALG_3.msInv I H) H) = I := by
    rw [h19_R.1, hH.1.2, hinv_ms.1.2, inter_self]
  have hidB := msId_isMSS I B
  have hidA := msId_isMSS I A
  constructor
  · refine FUNCT_1.th2 (PBOOLE.msComp_isFunction _ _) hidB.1 (hdom_L.trans hidB.2.symm) fun i hi => ?_
    have hiI : i ∈ I := hdom_L ▸ hi
    rw [h19_L.2 i hi, MSUALG_3.def4 hiI, MSUALG_3.def1 hiI]
    have hfi := FUNCT_2.functionOf_isFunction (hH.2 i hiI)
    have hfi11 : FUNCT_1.isOneToOne (FUNCT_1.apply H i) := h11 i (hH.1.2.symm ▸ hiI)
    have hfi_rng : RELAT_1.rng (FUNCT_1.apply H i) = FUNCT_1.apply B i := honto i hiI
    rw [(FUNCT_1.th39 hfi hfi11).2, hfi_rng]
  · refine FUNCT_1.th2 (PBOOLE.msComp_isFunction _ _) hidA.1 (hdom_R.trans hidA.2.symm) fun i hi => ?_
    have hiI : i ∈ I := hdom_R ▸ hi
    rw [h19_R.2 i hi, MSUALG_3.def4 hiI, MSUALG_3.def1 hiI]
    have hfi := FUNCT_2.functionOf_isFunction (hH.2 i hiI)
    have hfi11 : FUNCT_1.isOneToOne (FUNCT_1.apply H i) := h11 i (hH.1.2.symm ▸ hiI)
    have hfi_dom : RELAT_1.dom (FUNCT_1.apply H i) = FUNCT_1.apply A i := by
      have := Classical.propDecidable (FUNCT_1.apply B i = (∅ : TarskiSet.{u}))
      by_cases hBi : FUNCT_1.apply B i = (∅ : TarskiSet.{u})
      · have hAi : FUNCT_1.apply A i = (∅ : TarskiSet.{u}) := htr i hiI hBi
        rw [hAi]
        exact TARSKI.extensionality fun x =>
          ⟨fun hx => hAi ▸ FUNCT_2.functionOf_dom_sub (hH.2 i hiI) x hx,
           fun hx => False.elim ((XBOOLE_0.empty_iff _).mp hx)⟩
      · exact FUNCT_2.functionOf_dom_eq (hH.2 i hiI) hBi
    rw [(FUNCT_1.th39 hfi hfi11).1, hfi_dom]

/-- `FUNCTOR1:17` (`Th17`) — the inverse of the identity functor is the identity functor: `(id A)" = id A`. -/
theorem th17 {A : ALTCAT_1.AltGraph.{u}} (hA : A.carrier ≠ (∅ : TarskiSet.{u})) :
    FUNCTOR0.invFunctor hA hA (FUNCTOR0.idFunctor A) (FUNCTOR0.idFunctor_isBijective A) =
      FUNCTOR0.idFunctor A := by
  let I := ZFMISC_1.product A.carrier A.carrier
  refine FunctorStr_ext ?_ ?_
  · dsimp only [FUNCTOR0.invFunctor, FUNCTOR0.idFunctor]
    exact inv_id I
  · dsimp only [FUNCTOR0.invFunctor, FUNCTOR0.idFunctor]
    rw [inv_id I]
    have hL_mss : PBOOLE.isManySortedSet I (RELAT_1.comp (RELAT_1.id I) (MSUALG_3.msInv I (MSUALG_3.msId I A.Arrows))) := by
      have hinv := msInv_isMSS I (MSUALG_3.msId I A.Arrows)
      refine ⟨FUNCT_1.comp_isFunction (FUNCT_1.id_isFunction I) hinv.1, ?_⟩
      rw [RELAT_1.th27 (by rw [(@RELAT_1.th45 I).2, hinv.2]), (@RELAT_1.th45 I).1]
    have hR_mss := msId_isMSS I A.Arrows
    refine FUNCT_1.th2 hL_mss.1 hR_mss.1 (hL_mss.2.trans hR_mss.2.symm) fun i hi => ?_
    have hiI : i ∈ I := hL_mss.2 ▸ hi
    rw [FUNCT_1.th12 (FUNCT_1.id_isFunction I).2 (msInv_isMSS I _).1.2 hi,
        FUNCT_1.th18 hiI, MSUALG_3.def4 hiI, MSUALG_3.def1 hiI]
    exact inv_id (FUNCT_1.apply A.Arrows i)

/-- `FUNCTOR1:18` (`Th18`) — for bijective feasible `F : A → B` and feasible `G = F"`, `F * G = id B`. -/
theorem th18 {A B : ALTCAT_1.AltGraph.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.FunctorStr A B) (hbij : FUNCTOR0.isBijective F)
    (G : FUNCTOR0.FunctorStr B A) (hGfeas : FUNCTOR0.isFeasible G.toBimapStr)
    (hGeq : G = FUNCTOR0.invFunctor hA hB F hbij) :
    FUNCTOR0.compFunctor hB hA hB F G hGfeas = FUNCTOR0.idFunctor B := by
  subst hGeq
  let I := ZFMISC_1.product A.carrier A.carrier
  let J := ZFMISC_1.product B.carrier B.carrier
  have hBp := prod_ne_empty hB hB
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hF_ms := (FUNCTOR0.def4 hBp).mp F.morphMap_untrans
  have hF_11 := hbij.1.1
  have hF_onto := hbij.2.2
  have hinv_fun := FUNCT_1.inv_isFunction hF_fun hF_11
  have hdom_inv : RELAT_1.dom (FUNCT_1.inv F.ObjectMap) = J := by
    rw [← (FUNCT_1.th33 hF_11).1, hF_onto]
  have hF_dom : RELAT_1.dom F.ObjectMap = I := F.objectMap_bif.2.1 hBp
  refine FunctorStr_ext ?_ ?_
  · dsimp only [FUNCTOR0.compFunctor, FUNCTOR0.invFunctor, FUNCTOR0.idFunctor]
    rw [(FUNCT_1.th39 hF_fun hF_11).2, hF_onto]
  · dsimp only [FUNCTOR0.compFunctor, FUNCTOR0.invFunctor, FUNCTOR0.idFunctor]
    have hL_mss : PBOOLE.isManySortedSet J
        (PBOOLE.msComp (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) F.MorphMap)
          (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (MSUALG_3.msInv I F.MorphMap))) := by
      have h19 := PBOOLE.def19 (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) F.MorphMap)
        (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (MSUALG_3.msInv I F.MorphMap))
      refine ⟨PBOOLE.msComp_isFunction _ _, ?_⟩
      have hd1 : RELAT_1.dom (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) F.MorphMap) = J := by
        rw [RELAT_1.th27 (by rw [← (FUNCT_1.th33 hF_11).2, hF_dom, hF_ms.1.2]), hdom_inv]
      have hd2 : RELAT_1.dom (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (MSUALG_3.msInv I F.MorphMap)) = J := by
        rw [RELAT_1.th27 (by rw [← (FUNCT_1.th33 hF_11).2, hF_dom, (msInv_isMSS I _).2]), hdom_inv]
      rw [h19.1, hd1, hd2, inter_self]
    have hR_mss := msId_isMSS J B.Arrows
    refine FUNCT_1.th2 hL_mss.1 hR_mss.1 (hL_mss.2.trans hR_mss.2.symm) fun j hj => ?_
    have hjJ : j ∈ J := hL_mss.2 ▸ hj
    have h19 := PBOOLE.def19 (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) F.MorphMap)
      (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (MSUALG_3.msInv I F.MorphMap))
    rw [h19.2 j hj, MSUALG_3.def1 hjJ]
    have hj_dom1 : j ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (MSUALG_3.msInv I F.MorphMap)) := by
      have := h19.1 ▸ hj; exact ((XBOOLE_0.def4 _ _ _).mp this).1
    have hj_dom2 : j ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) F.MorphMap) := by
      have := h19.1 ▸ hj; exact ((XBOOLE_0.def4 _ _ _).mp this).2
    rw [FUNCT_1.th12 hinv_fun.2 (msInv_isMSS I _).1.2 hj_dom1,
        FUNCT_1.th12 hinv_fun.2 hF_ms.1.1.2 hj_dom2]
    let a := FUNCT_1.apply (FUNCT_1.inv F.ObjectMap) j
    have haI : a ∈ I := by
      have := FUNCT_1.th3 hinv_fun.2 (hdom_inv.symm ▸ hjJ)
      rwa [← (FUNCT_1.th33 hF_11).2, hF_dom] at this
    rw [MSUALG_3.def4 haI]
    have hfa := FUNCT_2.functionOf_isFunction (hF_ms.2 a haI)
    have hfa11 : FUNCT_1.isOneToOne (FUNCT_1.apply F.MorphMap a) :=
      hbij.1.2 a (hF_ms.1.2.symm ▸ haI)
    have hfa_rng : RELAT_1.rng (FUNCT_1.apply F.MorphMap a) = FUNCT_1.apply B.Arrows j := by
      have h1 := hbij.2.1 a haI
      have ha_comp : a ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap B.Arrows) :=
        (FUNCTOR0.msComp_isManySortedSet hBp F.objectMap_bif B.arrows_mss).2.symm ▸ haI
      rw [FUNCT_1.th12 hF_fun.2 B.arrows_mss.1.2 ha_comp,
          (FUNCT_1.th35 hF_fun hF_11 (hF_onto.symm ▸ hjJ)).1] at h1
      exact h1
    rw [(FUNCT_1.th39 hfa hfa11).2, hfa_rng]

/-- `FUNCTOR1:19` (`Th19`) — for bijective feasible `F : A → B`, `(F") * F = id A`. -/
theorem th19 {A B : ALTCAT_1.AltGraph.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.FunctorStr A B) (hFfeas : FUNCTOR0.isFeasible F.toBimapStr)
    (hbij : FUNCTOR0.isBijective F) :
    FUNCTOR0.compFunctor hA hB hA (FUNCTOR0.invFunctor hA hB F hbij) F hFfeas =
      FUNCTOR0.idFunctor A := by
  let I := ZFMISC_1.product A.carrier A.carrier
  let J := ZFMISC_1.product B.carrier B.carrier
  have hBp := prod_ne_empty hB hB
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hF_11 := hbij.1.1
  have hF_dom : RELAT_1.dom F.ObjectMap = I := F.objectMap_bif.2.1 hBp
  refine FunctorStr_ext ?_ ?_
  · dsimp only [FUNCTOR0.compFunctor, FUNCTOR0.invFunctor, FUNCTOR0.idFunctor]
    rw [(FUNCT_1.th39 hF_fun hF_11).1, hF_dom]
  · dsimp only [FUNCTOR0.compFunctor, FUNCTOR0.invFunctor, FUNCTOR0.idFunctor]
    have hcomp_eq : RELAT_1.comp F.ObjectMap (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (MSUALG_3.msInv I F.MorphMap)) =
        MSUALG_3.msInv I F.MorphMap := by
      rw [← RELAT_1.th36, (FUNCT_1.th39 hF_fun hF_11).1, hF_dom]
      exact FUNCTOR0.th2 (msInv_isMSS I F.MorphMap)
    rw [hcomp_eq]
    have htr : PZFMISC1.is_transformable_to I A.Arrows (RELAT_1.comp F.ObjectMap B.Arrows) := by
      intro i hi h0
      rcases (ZFMISC_1.def2 A.carrier A.carrier i).mp hi with ⟨o1, o2, ho1, ho2, rfl⟩
      have hi_comp : TARSKI.pair o1 o2 ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap B.Arrows) :=
        (FUNCTOR0.msComp_isManySortedSet hBp F.objectMap_bif B.arrows_mss).2.symm ▸ hi
      rw [FUNCT_1.th12 hF_fun.2 B.arrows_mss.1.2 hi_comp] at h0
      have := Classical.propDecidable (ALTCAT_1.homSet A o1 o2 = (∅ : TarskiSet.{u}))
      by_cases hne : ALTCAT_1.homSet A o1 o2 = (∅ : TarskiSet.{u})
      · exact hne
      · exact False.elim (hFfeas o1 o2 ho1 ho2 hne h0)
    have hFms := (FUNCTOR0.def4 hBp).mp F.morphMap_untrans
    exact (lm1 htr hFms hbij.1.2 hbij.2.1 rfl).2

/-- `FUNCTOR1:20` (`Th20`) — involution of inverse functor: `(F")" = F`. -/
theorem th20 {A B : ALTCAT_1.AltGraph.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.FunctorStr A B) (hFfeas : FUNCTOR0.isFeasible F.toBimapStr)
    (hbij : FUNCTOR0.isBijective F) :
    FUNCTOR0.invFunctor hB hA (FUNCTOR0.invFunctor hA hB F hbij)
        (FUNCTOR0.th35 hA hB F hFfeas hbij).1 = F := by
  let I := ZFMISC_1.product A.carrier A.carrier
  let J := ZFMISC_1.product B.carrier B.carrier
  have hBp := prod_ne_empty hB hB
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hF_ms := (FUNCTOR0.def4 hBp).mp F.morphMap_untrans
  have hF_11 := hbij.1.1
  have hF_onto := hbij.2.2
  have hF_dom : RELAT_1.dom F.ObjectMap = I := F.objectMap_bif.2.1 hBp
  have hinv_fun := FUNCT_1.inv_isFunction hF_fun hF_11
  have hdom_inv : RELAT_1.dom (FUNCT_1.inv F.ObjectMap) = J := by
    rw [← (FUNCT_1.th33 hF_11).1, hF_onto]
  have hinv_inv : FUNCT_1.inv (FUNCT_1.inv F.ObjectMap) = F.ObjectMap :=
    FUNCT_1.th43 hF_fun hF_11
  refine FunctorStr_ext ?_ ?_
  · dsimp only [FUNCTOR0.invFunctor]
    exact hinv_inv
  · dsimp only [FUNCTOR0.invFunctor]
    rw [hinv_inv]
    have hL_mss : PBOOLE.isManySortedSet I
        (RELAT_1.comp F.ObjectMap (MSUALG_3.msInv J (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (MSUALG_3.msInv I F.MorphMap)))) := by
      have hms := msInv_isMSS J (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (MSUALG_3.msInv I F.MorphMap))
      refine ⟨FUNCT_1.comp_isFunction hF_fun hms.1, ?_⟩
      rw [RELAT_1.th27 (by rw [hms.2]; exact FUNCT_2.functionOf_rng_sub F.objectMap_bif), hF_dom]
    refine FUNCT_1.th2 hL_mss.1 hF_ms.1.1 (hL_mss.2.trans hF_ms.1.2.symm) fun i hi => ?_
    have hiI : i ∈ I := hL_mss.2 ▸ hi
    have hiF : i ∈ RELAT_1.dom F.ObjectMap := hF_dom.symm ▸ hiI
    have hFiJ : FUNCT_1.apply F.ObjectMap i ∈ J :=
      FUNCT_2.functionOf_rng_sub F.objectMap_bif _ (FUNCT_1.th3 hF_fun.2 hiF)
    rw [FUNCT_1.th12 hF_fun.2 (msInv_isMSS J _).1.2 hi, MSUALG_3.def4 hFiJ]
    have hFi_dom : FUNCT_1.apply F.ObjectMap i ∈
        RELAT_1.dom (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (MSUALG_3.msInv I F.MorphMap)) := by
      refine (FUNCT_1.th11 hinv_fun.2).mpr ⟨hdom_inv.symm ▸ hFiJ, ?_⟩
      rw [(FUNCT_1.th34 hF_fun hF_11 hiF).1, (msInv_isMSS I _).2]
      exact hiI
    rw [FUNCT_1.th12 hinv_fun.2 (msInv_isMSS I _).1.2 hFi_dom,
        (FUNCT_1.th34 hF_fun hF_11 hiF).1, MSUALG_3.def4 hiI]
    have hfi := FUNCT_2.functionOf_isFunction (hF_ms.2 i hiI)
    have hfi11 : FUNCT_1.isOneToOne (FUNCT_1.apply F.MorphMap i) :=
      hbij.1.2 i (hF_ms.1.2.symm ▸ hiI)
    exact FUNCT_1.th43 hfi hfi11

/-- `FUNCTOR1:21` (`Th21`) — inverse of a composition: for bijective feasible `G : A → B`, `F : B → C`,
and `GI = G"`, `FI = F"`, we have `(F * G)" = GI * FI`. -/
theorem th21 {A B C : ALTCAT_1.AltGraph.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hC : C.carrier ≠ (∅ : TarskiSet.{u}))
    (G : FUNCTOR0.FunctorStr A B) (hGfeas : FUNCTOR0.isFeasible G.toBimapStr)
    (F : FUNCTOR0.FunctorStr B C) (_hFfeas : FUNCTOR0.isFeasible F.toBimapStr)
    (hFbij : FUNCTOR0.isBijective F) (hGbij : FUNCTOR0.isBijective G)
    (GI : FUNCTOR0.FunctorStr B A)
    (FI : FUNCTOR0.FunctorStr C B) (hFIfeas : FUNCTOR0.isFeasible FI.toBimapStr)
    (hGIeq : GI = FUNCTOR0.invFunctor hA hB G hGbij)
    (hFIeq : FI = FUNCTOR0.invFunctor hB hC F hFbij) :
    FUNCTOR0.invFunctor hA hC (FUNCTOR0.compFunctor hA hB hC F G hGfeas)
        (th12 hA hB hC G F hGfeas hGbij hFbij) =
      FUNCTOR0.compFunctor hC hB hA GI FI hFIfeas := by
  subst hGIeq; subst hFIeq
  let I := ZFMISC_1.product A.carrier A.carrier
  let J := ZFMISC_1.product B.carrier B.carrier
  let K := ZFMISC_1.product C.carrier C.carrier
  have hBp := prod_ne_empty hB hB
  have hCp := prod_ne_empty hC hC
  have hG_fun := FUNCT_2.functionOf_isFunction G.objectMap_bif
  have hF_fun := FUNCT_2.functionOf_isFunction F.objectMap_bif
  have hG_ms := (FUNCTOR0.def4 hBp).mp G.morphMap_untrans
  have hF_ms := (FUNCTOR0.def4 hCp).mp F.morphMap_untrans
  have hG_11 := hGbij.1.1
  have hF_11 := hFbij.1.1
  have hG_onto := hGbij.2.2
  have hF_onto := hFbij.2.2
  have hG_dom : RELAT_1.dom G.ObjectMap = I := G.objectMap_bif.2.1 hBp
  have hF_dom : RELAT_1.dom F.ObjectMap = J := F.objectMap_bif.2.1 hCp
  have hGinv_fun := FUNCT_1.inv_isFunction hG_fun hG_11
  have hFinv_fun := FUNCT_1.inv_isFunction hF_fun hF_11
  have hdom_Ginv : RELAT_1.dom (FUNCT_1.inv G.ObjectMap) = J := by
    rw [← (FUNCT_1.th33 hG_11).1, hG_onto]
  have hdom_Finv : RELAT_1.dom (FUNCT_1.inv F.ObjectMap) = K := by
    rw [← (FUNCT_1.th33 hF_11).1, hF_onto]
  have hinv_om : FUNCT_1.inv (RELAT_1.comp G.ObjectMap F.ObjectMap) =
      RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (FUNCT_1.inv G.ObjectMap) :=
    inv_comp hG_fun hF_fun hG_11 hF_11
  refine FunctorStr_ext ?_ ?_
  · dsimp only [FUNCTOR0.invFunctor, FUNCTOR0.compFunctor]
    exact hinv_om
  · dsimp only [FUNCTOR0.invFunctor, FUNCTOR0.compFunctor]
    rw [hinv_om]
    have hL_mss : PBOOLE.isManySortedSet K
        (RELAT_1.comp (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (FUNCT_1.inv G.ObjectMap))
          (MSUALG_3.msInv I (PBOOLE.msComp (RELAT_1.comp G.ObjectMap F.MorphMap) G.MorphMap))) := by
      have hcomp_inv := FUNCT_1.comp_isFunction hFinv_fun hGinv_fun
      have hdom_ci : RELAT_1.dom (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (FUNCT_1.inv G.ObjectMap)) = K := by
        rw [RELAT_1.th27 (by rw [← (FUNCT_1.th33 hF_11).2, hF_dom, hdom_Ginv]), hdom_Finv]
      have hrng_ci : RELAT_1.rng (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (FUNCT_1.inv G.ObjectMap)) ⊆ I := by
        rw [← hinv_om, ← (FUNCT_1.th33 (FUNCT_1.th24 hG_fun.2 hF_fun.2 hG_11 hF_11)).2]
        exact XBOOLE_1.th1 (@RELAT_1.th25 G.ObjectMap F.ObjectMap) (FUNCT_2.functionOf_dom_sub G.objectMap_bif)
      have hms := msInv_isMSS I (PBOOLE.msComp (RELAT_1.comp G.ObjectMap F.MorphMap) G.MorphMap)
      refine ⟨FUNCT_1.comp_isFunction hcomp_inv hms.1, ?_⟩
      rw [RELAT_1.th27 (by rw [hms.2]; exact hrng_ci), hdom_ci]
    have hR_mss : PBOOLE.isManySortedSet K
        (PBOOLE.msComp (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (RELAT_1.comp (FUNCT_1.inv G.ObjectMap) (MSUALG_3.msInv I G.MorphMap)))
          (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (MSUALG_3.msInv J F.MorphMap))) := by
      have h19 := PBOOLE.def19
        (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (RELAT_1.comp (FUNCT_1.inv G.ObjectMap) (MSUALG_3.msInv I G.MorphMap)))
        (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (MSUALG_3.msInv J F.MorphMap))
      refine ⟨PBOOLE.msComp_isFunction _ _, ?_⟩
      have hd1 : RELAT_1.dom (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (MSUALG_3.msInv J F.MorphMap)) = K := by
        rw [RELAT_1.th27 (by rw [← (FUNCT_1.th33 hF_11).2, hF_dom, (msInv_isMSS J _).2]), hdom_Finv]
      have hd2 : RELAT_1.dom (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (RELAT_1.comp (FUNCT_1.inv G.ObjectMap) (MSUALG_3.msInv I G.MorphMap))) = K := by
        have hdG : RELAT_1.dom (RELAT_1.comp (FUNCT_1.inv G.ObjectMap) (MSUALG_3.msInv I G.MorphMap)) = J := by
          rw [RELAT_1.th27 (by rw [← (FUNCT_1.th33 hG_11).2, hG_dom, (msInv_isMSS I _).2]), hdom_Ginv]
        rw [RELAT_1.th27 (by rw [← (FUNCT_1.th33 hF_11).2, hF_dom, hdG]), hdom_Finv]
      rw [h19.1, hd1, hd2, inter_self]
    refine FUNCT_1.th2 hL_mss.1 hR_mss.1 (hL_mss.2.trans hR_mss.2.symm) fun k hk => ?_
    have hkK : k ∈ K := hL_mss.2 ▸ hk
    have h19R := PBOOLE.def19
      (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (RELAT_1.comp (FUNCT_1.inv G.ObjectMap) (MSUALG_3.msInv I G.MorphMap)))
      (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (MSUALG_3.msInv J F.MorphMap))
    have hkR : k ∈ RELAT_1.dom (PBOOLE.msComp
        (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (RELAT_1.comp (FUNCT_1.inv G.ObjectMap) (MSUALG_3.msInv I G.MorphMap)))
        (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (MSUALG_3.msInv J F.MorphMap))) := hR_mss.2.symm ▸ hkK
    rw [h19R.2 k hkR]
    let b := FUNCT_1.apply (FUNCT_1.inv F.ObjectMap) k
    have hbJ : b ∈ J := by
      have := FUNCT_1.th3 hFinv_fun.2 (hdom_Finv.symm ▸ hkK)
      rwa [← (FUNCT_1.th33 hF_11).2, hF_dom] at this
    let a := FUNCT_1.apply (FUNCT_1.inv G.ObjectMap) b
    have haI : a ∈ I := by
      have := FUNCT_1.th3 hGinv_fun.2 (hdom_Ginv.symm ▸ hbJ)
      rwa [← (FUNCT_1.th33 hG_11).2, hG_dom] at this
    have hk_ci : k ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (FUNCT_1.inv G.ObjectMap)) :=
      (FUNCT_1.th11 hFinv_fun.2).mpr ⟨hdom_Finv.symm ▸ hkK, hdom_Ginv.symm ▸ hbJ⟩
    have hci_k : FUNCT_1.apply (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (FUNCT_1.inv G.ObjectMap)) k = a :=
      FUNCT_1.th12 hFinv_fun.2 hGinv_fun.2 hk_ci
    rw [FUNCT_1.th12 (FUNCT_1.comp_isFunction hFinv_fun hGinv_fun).2 (msInv_isMSS I _).1.2 hk,
        hci_k, MSUALG_3.def4 haI]
    have hk_R1 : k ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (MSUALG_3.msInv J F.MorphMap)) :=
      ((XBOOLE_0.def4 _ _ _).mp (h19R.1 ▸ hkR)).1
    have hk_R2 : k ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_1.inv F.ObjectMap) (RELAT_1.comp (FUNCT_1.inv G.ObjectMap) (MSUALG_3.msInv I G.MorphMap))) :=
      ((XBOOLE_0.def4 _ _ _).mp (h19R.1 ▸ hkR)).2
    have hb_Ginv : b ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_1.inv G.ObjectMap) (MSUALG_3.msInv I G.MorphMap)) :=
      (FUNCT_1.th11 hGinv_fun.2).mpr ⟨hdom_Ginv.symm ▸ hbJ, (msInv_isMSS I _).2.symm ▸ haI⟩
    rw [FUNCT_1.th12 hFinv_fun.2 (msInv_isMSS J _).1.2 hk_R1,
        FUNCT_1.th12 hFinv_fun.2 (FUNCT_1.comp_isFunction hGinv_fun (msInv_isMSS I _).1).2 hk_R2,
        FUNCT_1.th12 hGinv_fun.2 (msInv_isMSS I _).1.2 hb_Ginv,
        MSUALG_3.def4 hbJ, MSUALG_3.def4 haI]
    have h19FG := PBOOLE.def19 (RELAT_1.comp G.ObjectMap F.MorphMap) G.MorphMap
    have ha_GF : a ∈ RELAT_1.dom (RELAT_1.comp G.ObjectMap F.MorphMap) := by
      refine (FUNCT_1.th11 hG_fun.2).mpr ⟨hG_dom.symm ▸ haI, ?_⟩
      rw [hF_ms.1.2, (FUNCT_1.th35 hG_fun hG_11 (hG_onto.symm ▸ hbJ)).1]
      exact hbJ
    have ha_comp : a ∈ RELAT_1.dom (PBOOLE.msComp (RELAT_1.comp G.ObjectMap F.MorphMap) G.MorphMap) := by
      rw [h19FG.1]
      exact (XBOOLE_0.def4 _ _ _).mpr ⟨hG_ms.1.2.symm ▸ haI, ha_GF⟩
    rw [h19FG.2 a ha_comp, FUNCT_1.th12 hG_fun.2 hF_ms.1.1.2 ha_GF,
        (FUNCT_1.th35 hG_fun hG_11 (hG_onto.symm ▸ hbJ)).1]
    have hga := FUNCT_2.functionOf_isFunction (hG_ms.2 a haI)
    have hfb := FUNCT_2.functionOf_isFunction (hF_ms.2 b hbJ)
    have hga11 : FUNCT_1.isOneToOne (FUNCT_1.apply G.MorphMap a) :=
      hGbij.1.2 a (hG_ms.1.2.symm ▸ haI)
    have hfb11 : FUNCT_1.isOneToOne (FUNCT_1.apply F.MorphMap b) :=
      hFbij.1.2 b (hF_ms.1.2.symm ▸ hbJ)
    exact inv_comp hga hfb hga11 hfb11

end FUNCTOR1
