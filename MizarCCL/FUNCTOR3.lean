module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.PBOOLE
public import MizarCCL.MSUALG_3
public import MizarCCL.ALTCAT_1
public import MizarCCL.ALTCAT_2
public import MizarCCL.ALTCAT_3
public import MizarCCL.ALTCAT_4
public import MizarCCL.FUNCTOR0
public import MizarCCL.FUNCTOR2

/-!
# FUNCTOR3: The Composition of Functors and Transformations in Alternative Categories

Faithful Lean 4 translation of Mizar's `FUNCTOR3` (`vendor/mml/functor3.miz`,
by Artur Korniłowicz, 1998).
-/

@[expose] public section

namespace FUNCTOR3

open ALTCAT_1 FUNCTOR0 FUNCTOR2

private theorem comp_mem_tr {C : ALTCAT_1.AltCatStr.{u}} (htr : ALTCAT_1.isTransitive C.toAltGraph)
    {o1 o2 o3 f g : TarskiSet.{u}}
    (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier) (h3 : o3 ∈ C.carrier)
    (hg : g ∈ ALTCAT_1.homSet C.toAltGraph o2 o3) (hf : f ∈ ALTCAT_1.homSet C.toAltGraph o1 o2) :
    ALTCAT_1.comp C o1 o2 o3 g f ∈ ALTCAT_1.homSet C.toAltGraph o1 o3 :=
  ALTCAT_1.comp_mem C h1 h2 h3 hg hf (htr o1 o2 o3 h1 h2 h3 (ALTCAT_1.mem_nonempty hf) (ALTCAT_1.mem_nonempty hg))

private theorem prod_ne {X Y : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u})) (hY : Y ≠ (∅ : TarskiSet.{u})) :
    ZFMISC_1.product X Y ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hX
  obtain ⟨y, hy⟩ := XBOOLE_0.th7 hY
  exact ALTCAT_1.mem_nonempty (ZFMISC_1.th87.mpr ⟨hx, hy⟩)

private theorem hom_cov_ne {C1 C2 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.BimapStr C1 C2) (hfeas : FUNCTOR0.isFeasible F) (hcov : FUNCTOR0.isCovariant F)
    {o1 o2 : TarskiSet.{u}} (ho1 : o1 ∈ C1.carrier) (ho2 : o2 ∈ C1.carrier)
    (hne : ALTCAT_1.homSet C1 o1 o2 ≠ (∅ : TarskiSet.{u})) :
    ALTCAT_1.homSet C2 (FUNCTOR0.objMap F o1) (FUNCTOR0.objMap F o2) ≠ (∅ : TarskiSet.{u}) := by
  have h1 := hfeas o1 o2 ho1 ho2 hne
  rwa [FUNCTOR0.th22 hC1 hC2 F hcov ho1 ho2] at h1

private theorem hom_contra_ne {C1 C2 : ALTCAT_1.AltGraph.{u}}
    (hC1 : C1.carrier ≠ (∅ : TarskiSet.{u})) (hC2 : C2.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.BimapStr C1 C2) (hfeas : FUNCTOR0.isFeasible F) (hcon : FUNCTOR0.isContravariant F)
    {o1 o2 : TarskiSet.{u}} (ho1 : o1 ∈ C1.carrier) (ho2 : o2 ∈ C1.carrier)
    (hne : ALTCAT_1.homSet C1 o1 o2 ≠ (∅ : TarskiSet.{u})) :
    ALTCAT_1.homSet C2 (FUNCTOR0.objMap F o2) (FUNCTOR0.objMap F o1) ≠ (∅ : TarskiSet.{u}) := by
  have h1 := hfeas o1 o2 ho1 ho2 hne
  rwa [FUNCTOR0.th23 hC1 hC2 F hcon ho1 ho2] at h1

-- =========================================================================
-- Section 1: Preliminaries (Registrations, Th1–Th10, Lm1)
-- =========================================================================

/-- Cluster registration: there exists a non-empty transitive associative with_units `AltCatStr`. -/
theorem exists_category :
    ∃ A : ALTCAT_1.AltCatStr.{u},
      A.carrier ≠ (∅ : TarskiSet.{u}) ∧ ALTCAT_3.isCategory A := by
  have hne : TARSKI.singleton (∅ : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
    intro h
    have h0 : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
    rw [h] at h0; exact (XBOOLE_0.empty_iff _).mp h0
  exact ⟨ALTCAT_1.EnsCat (TARSKI.singleton (∅ : TarskiSet.{u})), hne, ALTCAT_1.lm1 hne⟩

/-- Cluster registration: existence of a feasible Covariant Contravariant comp-preserving
comp-reversing `FunctorStr` over `A, B`. -/
theorem exists_functorStr_comp {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAtr : ALTCAT_1.isTransitive A.toAltGraph) (hBu : ALTCAT_1.isWithUnits B) :
    ∃ F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph,
      FUNCTOR0.isFeasible F.toBimapStr ∧
      FUNCTOR0.isCovariant F.toBimapStr ∧
      FUNCTOR0.isContravariant F.toBimapStr ∧
      FUNCTOR0.isCompPreserving F ∧
      FUNCTOR0.isCompReversing F := by
  obtain ⟨o, ho⟩ := XBOOLE_0.th7 hBne
  let F := FUNCTOR0.constFunctor A.toAltGraph B.toAltGraph hAne hBne ho (ALTCAT_1.idm_spec hBu ho).1
  have h1 := FUNCTOR0.constFunctor_attrs hAne hBne ho (ALTCAT_1.idm_spec hBu ho).1
  have h3 := FUNCTOR0.constFunctor_compPreserving_compReversing hAne hBne hAtr hBu ho
  exact ⟨F, h1.2.2.1, h1.1, h1.2.1, h3.1, h3.2⟩

/-- Cluster registration: existence of an id-preserving feasible Covariant Contravariant
comp-preserving comp-reversing `FunctorStr` over `A, B`. -/
theorem exists_functorStr_id_comp {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAu : ALTCAT_1.isWithUnits A) (hAtr : ALTCAT_1.isTransitive A.toAltGraph)
    (hBu : ALTCAT_1.isWithUnits B) :
    ∃ F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph,
      FUNCTOR0.isFeasible F.toBimapStr ∧
      FUNCTOR0.isCovariant F.toBimapStr ∧
      FUNCTOR0.isContravariant F.toBimapStr ∧
      FUNCTOR0.isCompPreserving F ∧
      FUNCTOR0.isCompReversing F ∧
      FUNCTOR0.isIdPreserving F := by
  obtain ⟨o, ho⟩ := XBOOLE_0.th7 hBne
  let F := FUNCTOR0.constFunctor A.toAltGraph B.toAltGraph hAne hBne ho (ALTCAT_1.idm_spec hBu ho).1
  have h1 := FUNCTOR0.constFunctor_attrs hAne hBne ho (ALTCAT_1.idm_spec hBu ho).1
  have h2 := FUNCTOR0.constFunctor_idPreserving hAne hBne hAu hBu ho
  have h3 := FUNCTOR0.constFunctor_compPreserving_compReversing hAne hBne hAtr hBu ho
  exact ⟨F, h1.2.2.1, h1.1, h1.2.1, h3.1, h3.2, h2⟩

/-- Cluster registration: existence of a feasible covariant and contravariant `Functor` of `A, B`. -/
theorem exists_cov_contra_functor {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAu : ALTCAT_1.isWithUnits A) (hAtr : ALTCAT_1.isTransitive A.toAltGraph)
    (hBu : ALTCAT_1.isWithUnits B) :
    ∃ F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph,
      FUNCTOR0.isFunctor F ∧
      FUNCTOR0.isFeasible F.toBimapStr ∧
      FUNCTOR0.isCovariantFunctor F ∧
      FUNCTOR0.isContravariantFunctor F :=
  let ⟨F, hF, hcov, hcon⟩ := FUNCTOR0.exists_covariant_contravariant_Functor hAne hBne hAtr hAu hBu
  ⟨F, hF, hF.1, hcov, hcon⟩

/-- `FUNCTOR3:1` (`Th1`) — in a category, if `b * a = d * c`, `a * a" = idm o2`, and `d" * d = idm o4`,
then `c * a" = d" * b`. -/
theorem th1 {C : ALTCAT_1.AltCatStr.{u}} (hCat : ALTCAT_3.isCategory C)
    {o1 o2 o3 o4 a b c d : TarskiSet.{u}}
    (ho1 : o1 ∈ C.carrier) (ho2 : o2 ∈ C.carrier) (ho3 : o3 ∈ C.carrier) (ho4 : o4 ∈ C.carrier)
    (ha : a ∈ ALTCAT_1.homSet C.toAltGraph o1 o2)
    (hb : b ∈ ALTCAT_1.homSet C.toAltGraph o2 o3)
    (hc : c ∈ ALTCAT_1.homSet C.toAltGraph o1 o4)
    (hd : d ∈ ALTCAT_1.homSet C.toAltGraph o4 o3)
    (ha_inv : ALTCAT_3.inv C o1 o2 a ∈ ALTCAT_1.homSet C.toAltGraph o2 o1)
    (hd_inv : ALTCAT_3.inv C o4 o3 d ∈ ALTCAT_1.homSet C.toAltGraph o3 o4)
    (hba_dc : ALTCAT_1.comp C o1 o2 o3 b a = ALTCAT_1.comp C o1 o4 o3 d c)
    (haa' : ALTCAT_1.comp C o2 o1 o2 a (ALTCAT_3.inv C o1 o2 a) = ALTCAT_1.idm C o2)
    (hd'd : ALTCAT_1.comp C o4 o3 o4 (ALTCAT_3.inv C o4 o3 d) d = ALTCAT_1.idm C o4) :
    ALTCAT_1.comp C o2 o1 o4 c (ALTCAT_3.inv C o1 o2 a) =
      ALTCAT_1.comp C o2 o3 o4 (ALTCAT_3.inv C o4 o3 d) b := by
  have hb_eq : b = ALTCAT_1.comp C o2 o1 o3 (ALTCAT_1.comp C o1 o2 o3 b a) (ALTCAT_3.inv C o1 o2 a) := by
    calc b = ALTCAT_1.comp C o2 o2 o3 b (ALTCAT_1.idm C o2) :=
          ((ALTCAT_1.idm_spec hCat.2.2 ho2).2 o3 ho3 (ALTCAT_1.mem_nonempty hb) b hb).symm
      _ = ALTCAT_1.comp C o2 o2 o3 b (ALTCAT_1.comp C o2 o1 o2 a (ALTCAT_3.inv C o1 o2 a)) := by
          rw [haa']
      _ = ALTCAT_1.comp C o2 o1 o3 (ALTCAT_1.comp C o1 o2 o3 b a) (ALTCAT_3.inv C o1 o2 a) :=
          ALTCAT_1.comp_assoc hCat.2.1 hCat.1 ho2 ho1 ho2 ho3 ha_inv ha hb
  have hca'_mem : ALTCAT_1.comp C o2 o1 o4 c (ALTCAT_3.inv C o1 o2 a) ∈ ALTCAT_1.homSet C.toAltGraph o2 o4 :=
    comp_mem_tr hCat.1 ho2 ho1 ho4 hc ha_inv
  symm
  calc ALTCAT_1.comp C o2 o3 o4 (ALTCAT_3.inv C o4 o3 d) b
      = ALTCAT_1.comp C o2 o3 o4 (ALTCAT_3.inv C o4 o3 d)
          (ALTCAT_1.comp C o2 o1 o3 (ALTCAT_1.comp C o1 o4 o3 d c) (ALTCAT_3.inv C o1 o2 a)) := by
        rw [← hba_dc, ← hb_eq]
    _ = ALTCAT_1.comp C o2 o3 o4 (ALTCAT_3.inv C o4 o3 d)
          (ALTCAT_1.comp C o2 o4 o3 d (ALTCAT_1.comp C o2 o1 o4 c (ALTCAT_3.inv C o1 o2 a))) := by
        rw [← ALTCAT_1.comp_assoc hCat.2.1 hCat.1 ho2 ho1 ho4 ho3 ha_inv hc hd]
    _ = ALTCAT_1.comp C o2 o4 o4 (ALTCAT_1.comp C o4 o3 o4 (ALTCAT_3.inv C o4 o3 d) d)
          (ALTCAT_1.comp C o2 o1 o4 c (ALTCAT_3.inv C o1 o2 a)) := by
        rw [ALTCAT_1.comp_assoc hCat.2.1 hCat.1 ho2 ho4 ho3 ho4 hca'_mem hd hd_inv]
    _ = ALTCAT_1.comp C o2 o4 o4 (ALTCAT_1.idm C o4) (ALTCAT_1.comp C o2 o1 o4 c (ALTCAT_3.inv C o1 o2 a)) := by
        rw [hd'd]
    _ = ALTCAT_1.comp C o2 o1 o4 c (ALTCAT_3.inv C o1 o2 a) :=
        ALTCAT_1.idm_left hCat.2.2 ho2 ho4 (ALTCAT_1.mem_nonempty hca'_mem) hca'_mem

/-- `FUNCTOR3:2` (`Th2`) — `MorphMap (G * F) o o1 = MorphMap F o o1 ; MorphMap G (F.o) (F.o1)`
for covariant `F`. -/
theorem th2 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hfeas : FUNCTOR0.isFeasible F.toBimapStr)
    (hcov : FUNCTOR0.isCovariant F.toBimapStr)
    {o o1 : TarskiSet.{u}} (ho : o ∈ A.carrier) (ho1 : o1 ∈ A.carrier) :
    FUNCTOR0.MorphMap (FUNCTOR0.compFunctor hAne hBne hCne G F hfeas) o o1 =
      RELAT_1.comp (FUNCTOR0.MorphMap F o o1)
        (FUNCTOR0.MorphMap G (FUNCTOR0.objMap F.toBimapStr o) (FUNCTOR0.objMap F.toBimapStr o1)) := by
  have hp : TARSKI.pair o o1 ∈ ZFMISC_1.product A.carrier A.carrier := ZFMISC_1.th87.mpr ⟨ho, ho1⟩
  have hdomF : RELAT_1.dom F.ObjectMap = ZFMISC_1.product A.carrier A.carrier :=
    FUNCT_2.functionOf_dom_eq F.objectMap_bif (prod_ne hBne hBne)
  have hdomMG : RELAT_1.dom G.MorphMap = ZFMISC_1.product B.carrier B.carrier := G.morphMap_untrans.1.2
  have hdomMF : RELAT_1.dom F.MorphMap = ZFMISC_1.product A.carrier A.carrier := F.morphMap_untrans.1.2
  have hrngF : RELAT_1.rng F.ObjectMap ⊆ RELAT_1.dom G.MorphMap :=
    hdomMG.symm ▸ FUNCT_2.functionOf_rng_sub F.objectMap_bif
  have hdomComp : RELAT_1.dom (RELAT_1.comp F.ObjectMap G.MorphMap) = ZFMISC_1.product A.carrier A.carrier :=
    (RELAT_1.th27 hrngF).trans hdomF
  have hp_inter : TARSKI.pair o o1 ∈ RELAT_1.dom F.MorphMap ∩ RELAT_1.dom (RELAT_1.comp F.ObjectMap G.MorphMap) :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨hdomMF.symm ▸ hp, hdomComp.symm ▸ hp⟩
  have hp_ms : TARSKI.pair o o1 ∈ RELAT_1.dom (PBOOLE.msComp (RELAT_1.comp F.ObjectMap G.MorphMap) F.MorphMap) :=
    ((PBOOLE.def19 _ _).1).symm ▸ hp_inter
  unfold FUNCTOR0.MorphMap FUNCTOR0.compFunctor
  dsimp only
  rw [(PBOOLE.def19 _ _).2 _ hp_ms,
      FUNCT_1.th13 F.objectMap_bif.1.1.2 G.morphMap_untrans.1.1.2 (hdomF.symm ▸ hp),
      FUNCTOR0.th22 hAne hBne F.toBimapStr hcov ho ho1]

/-- `FUNCTOR3:3` (`Th3`) — `MorphMap (G * F) o o1 = MorphMap F o o1 ; MorphMap G (F.o1) (F.o)`
for contravariant `F`. -/
theorem th3 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hfeas : FUNCTOR0.isFeasible F.toBimapStr)
    (hcon : FUNCTOR0.isContravariant F.toBimapStr)
    {o o1 : TarskiSet.{u}} (ho : o ∈ A.carrier) (ho1 : o1 ∈ A.carrier) :
    FUNCTOR0.MorphMap (FUNCTOR0.compFunctor hAne hBne hCne G F hfeas) o o1 =
      RELAT_1.comp (FUNCTOR0.MorphMap F o o1)
        (FUNCTOR0.MorphMap G (FUNCTOR0.objMap F.toBimapStr o1) (FUNCTOR0.objMap F.toBimapStr o)) := by
  have hp : TARSKI.pair o o1 ∈ ZFMISC_1.product A.carrier A.carrier := ZFMISC_1.th87.mpr ⟨ho, ho1⟩
  have hdomF : RELAT_1.dom F.ObjectMap = ZFMISC_1.product A.carrier A.carrier :=
    FUNCT_2.functionOf_dom_eq F.objectMap_bif (prod_ne hBne hBne)
  have hdomMG : RELAT_1.dom G.MorphMap = ZFMISC_1.product B.carrier B.carrier := G.morphMap_untrans.1.2
  have hdomMF : RELAT_1.dom F.MorphMap = ZFMISC_1.product A.carrier A.carrier := F.morphMap_untrans.1.2
  have hrngF : RELAT_1.rng F.ObjectMap ⊆ RELAT_1.dom G.MorphMap :=
    hdomMG.symm ▸ FUNCT_2.functionOf_rng_sub F.objectMap_bif
  have hdomComp : RELAT_1.dom (RELAT_1.comp F.ObjectMap G.MorphMap) = ZFMISC_1.product A.carrier A.carrier :=
    (RELAT_1.th27 hrngF).trans hdomF
  have hp_inter : TARSKI.pair o o1 ∈ RELAT_1.dom F.MorphMap ∩ RELAT_1.dom (RELAT_1.comp F.ObjectMap G.MorphMap) :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨hdomMF.symm ▸ hp, hdomComp.symm ▸ hp⟩
  have hp_ms : TARSKI.pair o o1 ∈ RELAT_1.dom (PBOOLE.msComp (RELAT_1.comp F.ObjectMap G.MorphMap) F.MorphMap) :=
    ((PBOOLE.def19 _ _).1).symm ▸ hp_inter
  unfold FUNCTOR0.MorphMap FUNCTOR0.compFunctor
  dsimp only
  rw [(PBOOLE.def19 _ _).2 _ hp_ms,
      FUNCT_1.th13 F.objectMap_bif.1.1.2 G.morphMap_untrans.1.1.2 (hdomF.symm ▸ hp),
      FUNCTOR0.th23 hAne hBne F.toBimapStr hcon ho ho1]

/-- `FUNCTOR3:Lm1` — `((id B) * f) ** M = M` for a many-sorted function `M : A → B * f`. -/
theorem lm1 {I1 I2 f A B M : TarskiSet.{u}}
    (hI2 : I2 ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f I1 I2)
    (_hA : PBOOLE.isManySortedSet I1 A)
    (hB : PBOOLE.isManySortedSet I2 B)
    (hM : PBOOLE.isManySortedFunctionOf I1 A (RELAT_1.comp f B) M) :
    PBOOLE.msComp (RELAT_1.comp f (MSUALG_3.msId I2 B)) M = M := by
  have hdomf : RELAT_1.dom f = I1 := FUNCT_2.functionOf_dom_eq hf hI2
  have hidB : PBOOLE.isManySortedSet I2 (MSUALG_3.msId I2 B) := (MSUALG_3.msId_isMSFunOf I2 hB).1
  have hdom_comp : RELAT_1.dom (RELAT_1.comp f (MSUALG_3.msId I2 B)) = I1 :=
    (RELAT_1.th27 (hidB.2.symm ▸ FUNCT_2.functionOf_rng_sub hf)).trans hdomf
  have hdom_lhs : RELAT_1.dom (PBOOLE.msComp (RELAT_1.comp f (MSUALG_3.msId I2 B)) M) = I1 := by
    rw [(PBOOLE.def19 _ _).1, hM.1.2, hdom_comp]
    exact XBOOLE_0.def10.mpr ⟨fun _ h => ((XBOOLE_0.def4 _ _ _).mp h).1, fun _ h => (XBOOLE_0.def4 _ _ _).mpr ⟨h, h⟩⟩
  have hlhs_ms : PBOOLE.isManySortedSet I1 (PBOOLE.msComp (RELAT_1.comp f (MSUALG_3.msId I2 B)) M) :=
    ⟨PBOOLE.msComp_isFunction _ _, hdom_lhs⟩
  apply PBOOLE.th3 hlhs_ms hM.1
  intro i hi
  have hi_lhs : i ∈ RELAT_1.dom (PBOOLE.msComp (RELAT_1.comp f (MSUALG_3.msId I2 B)) M) :=
    hdom_lhs.symm ▸ hi
  rw [(PBOOLE.def19 _ _).2 _ hi_lhs,
      FUNCT_1.th13 hf.1.1.2 hidB.1.2 (hdomf.symm ▸ hi),
      MSUALG_3.def1 (FUNCT_2.th5 hf hI2 hi)]
  have hMi_fn : FUNCT_2.isFunctionOf (FUNCT_1.apply M i) (FUNCT_1.apply A i)
      (FUNCT_1.apply (RELAT_1.comp f B) i) := hM.2 i hi
  rw [FUNCT_1.th13 hf.1.1.2 hB.1.2 (hdomf.symm ▸ hi)] at hMi_fn
  exact RELAT_1.th53 hMi_fn.1.1.1 (FUNCT_2.functionOf_rng_sub hMi_fn)

/-- `FUNCTOR3:4` (`Th4`) — `(id B) * F = F` for a feasible `FunctorStr` `F : A → B`. -/
theorem th4 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (hfeas : FUNCTOR0.isFeasible F.toBimapStr) :
    FUNCTOR0.compFunctor hAne hBne hBne (FUNCTOR0.idFunctor B.toAltGraph) F hfeas = F := by
  cases F with
  | mk BM MM hMM =>
    cases BM with
    | mk OM hOM =>
      have hOM_eq : RELAT_1.comp OM (RELAT_1.id (ZFMISC_1.product B.carrier B.carrier)) = OM :=
        RELAT_1.th53 hOM.1.1.1 (FUNCT_2.functionOf_rng_sub hOM)
      have hMM_msf : PBOOLE.isManySortedFunctionOf (ZFMISC_1.product A.carrier A.carrier)
          A.Arrows (RELAT_1.comp OM B.Arrows) MM := by
        have h := hMM.2; rw [ite_eq_left (prod_ne hBne hBne)] at h; exact h
      have hMM_eq : PBOOLE.msComp (RELAT_1.comp OM (MSUALG_3.msId (ZFMISC_1.product B.carrier B.carrier) B.Arrows)) MM = MM :=
        lm1 (prod_ne hBne hBne) hOM A.arrows_mss B.arrows_mss hMM_msf
      unfold FUNCTOR0.compFunctor FUNCTOR0.idFunctor
      dsimp only
      congr 1
      · congr 1

/-- `FUNCTOR3:5` (`Th5`) — `F * (id A) = F` for a feasible `FunctorStr` `F : A → B`. -/
theorem th5 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph) :
    FUNCTOR0.compFunctor hAne hAne hBne F (FUNCTOR0.idFunctor A.toAltGraph)
      (FUNCTOR0.idFunctor_feasible_Covariant A.toAltGraph).1 = F := by
  cases F with
  | mk BM MM hMM =>
    cases BM with
    | mk OM hOM =>
      have hdomOM : RELAT_1.dom OM = ZFMISC_1.product A.carrier A.carrier :=
        FUNCT_2.functionOf_dom_eq hOM (prod_ne hBne hBne)
      have hOM_eq : RELAT_1.comp (RELAT_1.id (ZFMISC_1.product A.carrier A.carrier)) OM = OM :=
        RELAT_1.th51 hOM.1.1.1 (hdomOM ▸ fun _ h => h)
      have hMM_msf : PBOOLE.isManySortedFunctionOf (ZFMISC_1.product A.carrier A.carrier)
          A.Arrows (RELAT_1.comp OM B.Arrows) MM := by
        have h := hMM.2; rw [ite_eq_left (prod_ne hBne hBne)] at h; exact h
      have hcomp_MM : RELAT_1.comp (RELAT_1.id (ZFMISC_1.product A.carrier A.carrier)) MM = MM :=
        RELAT_1.th51 hMM.1.1.1 (hMM.1.2 ▸ fun _ h => h)
      have hMM_eq : PBOOLE.msComp (RELAT_1.comp (RELAT_1.id (ZFMISC_1.product A.carrier A.carrier)) MM)
          (MSUALG_3.msId (ZFMISC_1.product A.carrier A.carrier) A.Arrows) = MM := by
        rw [hcomp_MM]
        have hidA := (MSUALG_3.msId_isMSFunOf (ZFMISC_1.product A.carrier A.carrier) A.arrows_mss).1
        have hdom_lhs : RELAT_1.dom (PBOOLE.msComp MM (MSUALG_3.msId (ZFMISC_1.product A.carrier A.carrier) A.Arrows)) =
            ZFMISC_1.product A.carrier A.carrier := by
          rw [(PBOOLE.def19 _ _).1, hidA.2, hMM.1.2]
          exact XBOOLE_0.def10.mpr ⟨fun _ h => ((XBOOLE_0.def4 _ _ _).mp h).1, fun _ h => (XBOOLE_0.def4 _ _ _).mpr ⟨h, h⟩⟩
        apply PBOOLE.th3 ⟨PBOOLE.msComp_isFunction _ _, hdom_lhs⟩ hMM.1
        intro i hi
        rw [(PBOOLE.def19 _ _).2 _ (hdom_lhs.symm ▸ hi), MSUALG_3.def1 hi]
        have hMi := hMM_msf.2 i hi
        exact RELAT_1.th51 hMi.1.1.1 (FUNCT_2.functionOf_dom_sub hMi)
      unfold FUNCTOR0.compFunctor FUNCTOR0.idFunctor
      dsimp only
      congr 1
      · congr 1

/-- `FUNCTOR3:6` (`Th6`) — `(G * F).m = G.(F.m)` for feasible Covariant `F` and `G`. -/
theorem th6 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hFfeas : FUNCTOR0.isFeasible F.toBimapStr)
    (hFcov : FUNCTOR0.isCovariant F.toBimapStr)
    (_hGfeas : FUNCTOR0.isFeasible G.toBimapStr)
    {o1 o2 m : TarskiSet.{u}}
    (ho1 : o1 ∈ A.carrier) (ho2 : o2 ∈ A.carrier)
    (hm : m ∈ ALTCAT_1.homSet A.toAltGraph o1 o2) :
    FUNCTOR0.morphMap (FUNCTOR0.compFunctor hAne hBne hCne G F hFfeas) o1 o2 m =
      FUNCTOR0.morphMap G (FUNCTOR0.objMap F.toBimapStr o1) (FUNCTOR0.objMap F.toBimapStr o2)
        (FUNCTOR0.morphMap F o1 o2 m) := by
  unfold FUNCTOR0.morphMap
  rw [th2 hAne hBne hCne hFfeas hFcov ho1 ho2]
  have hp : TARSKI.pair o1 o2 ∈ ZFMISC_1.product A.carrier A.carrier := ZFMISC_1.th87.mpr ⟨ho1, ho2⟩
  have hFfn : FUNCT_2.isFunctionOf (FUNCTOR0.MorphMap F o1 o2)
      (ALTCAT_1.homSet A.toAltGraph o1 o2)
      (ALTCAT_1.homSet B.toAltGraph (FUNCTOR0.objMap F.toBimapStr o1) (FUNCTOR0.objMap F.toBimapStr o2)) := by
    have hFmsf := F.morphMap_untrans.2; rw [ite_eq_left (prod_ne hBne hBne)] at hFmsf
    have h1 := hFmsf.2 _ hp
    have hdomF : RELAT_1.dom F.ObjectMap = ZFMISC_1.product A.carrier A.carrier :=
      FUNCT_2.functionOf_dom_eq F.objectMap_bif (prod_ne hBne hBne)
    rw [FUNCT_1.th13 F.objectMap_bif.1.1.2 B.arrows_mss.1.2 (hdomF.symm ▸ hp),
        FUNCTOR0.th22 hAne hBne F.toBimapStr hFcov ho1 ho2] at h1
    exact h1
  have hGfn_fl : FUNCT_1.isFunctionLike
      (FUNCTOR0.MorphMap G (FUNCTOR0.objMap F.toBimapStr o1) (FUNCTOR0.objMap F.toBimapStr o2)) :=
    (by have hGmsf := G.morphMap_untrans.2; rw [ite_eq_left (prod_ne hCne hCne)] at hGmsf; exact (hGmsf.2 _ (ZFMISC_1.th87.mpr ⟨FUNCTOR0.objMap_mem hBne F.toBimapStr ho1, FUNCTOR0.objMap_mem hBne F.toBimapStr ho2⟩)).1.1.2)
  have hBne_hom := hom_cov_ne hAne hBne F.toBimapStr hFfeas hFcov ho1 ho2 (ALTCAT_1.mem_nonempty hm)
  have hmdom : m ∈ RELAT_1.dom (FUNCTOR0.MorphMap F o1 o2) :=
    (FUNCT_2.functionOf_dom_eq hFfn hBne_hom).symm ▸ hm
  exact FUNCT_1.th13 hFfn.1.1.2 hGfn_fl hmdom

/-- `FUNCTOR3:7` (`Th7`) — `(N * M).m = N.(M.m)` for feasible Contravariant `M` and `N`. -/
theorem th7 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    {M : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {N : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hMfeas : FUNCTOR0.isFeasible M.toBimapStr)
    (hMcon : FUNCTOR0.isContravariant M.toBimapStr)
    (_hNfeas : FUNCTOR0.isFeasible N.toBimapStr)
    {o1 o2 m : TarskiSet.{u}}
    (ho1 : o1 ∈ A.carrier) (ho2 : o2 ∈ A.carrier)
    (hm : m ∈ ALTCAT_1.homSet A.toAltGraph o1 o2) :
    FUNCTOR0.morphMap (FUNCTOR0.compFunctor hAne hBne hCne N M hMfeas) o1 o2 m =
      FUNCTOR0.morphMap N (FUNCTOR0.objMap M.toBimapStr o2) (FUNCTOR0.objMap M.toBimapStr o1)
        (FUNCTOR0.morphMap M o1 o2 m) := by
  unfold FUNCTOR0.morphMap
  rw [th3 hAne hBne hCne hMfeas hMcon ho1 ho2]
  have hp : TARSKI.pair o1 o2 ∈ ZFMISC_1.product A.carrier A.carrier := ZFMISC_1.th87.mpr ⟨ho1, ho2⟩
  have hMfn : FUNCT_2.isFunctionOf (FUNCTOR0.MorphMap M o1 o2)
      (ALTCAT_1.homSet A.toAltGraph o1 o2)
      (ALTCAT_1.homSet B.toAltGraph (FUNCTOR0.objMap M.toBimapStr o2) (FUNCTOR0.objMap M.toBimapStr o1)) := by
    have hMmsf := M.morphMap_untrans.2; rw [ite_eq_left (prod_ne hBne hBne)] at hMmsf
    have h1 := hMmsf.2 _ hp
    have hdomM : RELAT_1.dom M.ObjectMap = ZFMISC_1.product A.carrier A.carrier :=
      FUNCT_2.functionOf_dom_eq M.objectMap_bif (prod_ne hBne hBne)
    rw [FUNCT_1.th13 M.objectMap_bif.1.1.2 B.arrows_mss.1.2 (hdomM.symm ▸ hp),
        FUNCTOR0.th23 hAne hBne M.toBimapStr hMcon ho1 ho2] at h1
    exact h1
  have hNfn_fl : FUNCT_1.isFunctionLike
      (FUNCTOR0.MorphMap N (FUNCTOR0.objMap M.toBimapStr o2) (FUNCTOR0.objMap M.toBimapStr o1)) :=
    (by have hNmsf := N.morphMap_untrans.2; rw [ite_eq_left (prod_ne hCne hCne)] at hNmsf; exact (hNmsf.2 _ (ZFMISC_1.th87.mpr ⟨FUNCTOR0.objMap_mem hBne M.toBimapStr ho2, FUNCTOR0.objMap_mem hBne M.toBimapStr ho1⟩)).1.1.2)
  have hBne_hom := hom_contra_ne hAne hBne M.toBimapStr hMfeas hMcon ho1 ho2 (ALTCAT_1.mem_nonempty hm)
  have hmdom : m ∈ RELAT_1.dom (FUNCTOR0.MorphMap M o1 o2) :=
    (FUNCT_2.functionOf_dom_eq hMfn hBne_hom).symm ▸ hm
  exact FUNCT_1.th13 hMfn.1.1.2 hNfn_fl hmdom

/-- `FUNCTOR3:8` (`Th8`) — `(N * F).m = N.(F.m)` for feasible Covariant `F` and Contravariant `N`. -/
theorem th8 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {N : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hFfeas : FUNCTOR0.isFeasible F.toBimapStr)
    (hFcov : FUNCTOR0.isCovariant F.toBimapStr)
    (hNfeas : FUNCTOR0.isFeasible N.toBimapStr)
    {o1 o2 m : TarskiSet.{u}}
    (ho1 : o1 ∈ A.carrier) (ho2 : o2 ∈ A.carrier)
    (hm : m ∈ ALTCAT_1.homSet A.toAltGraph o1 o2) :
    FUNCTOR0.morphMap (FUNCTOR0.compFunctor hAne hBne hCne N F hFfeas) o1 o2 m =
      FUNCTOR0.morphMap N (FUNCTOR0.objMap F.toBimapStr o1) (FUNCTOR0.objMap F.toBimapStr o2)
        (FUNCTOR0.morphMap F o1 o2 m) :=
  th6 hAne hBne hCne hFfeas hFcov hNfeas ho1 ho2 hm

/-- `FUNCTOR3:9` (`Th9`) — `(G * M).m = G.(M.m)` for feasible Contravariant `M` and Covariant `G`. -/
theorem th9 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    {M : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hMfeas : FUNCTOR0.isFeasible M.toBimapStr)
    (hMcon : FUNCTOR0.isContravariant M.toBimapStr)
    (hGfeas : FUNCTOR0.isFeasible G.toBimapStr)
    {o1 o2 m : TarskiSet.{u}}
    (ho1 : o1 ∈ A.carrier) (ho2 : o2 ∈ A.carrier)
    (hm : m ∈ ALTCAT_1.homSet A.toAltGraph o1 o2) :
    FUNCTOR0.morphMap (FUNCTOR0.compFunctor hAne hBne hCne G M hMfeas) o1 o2 m =
      FUNCTOR0.morphMap G (FUNCTOR0.objMap M.toBimapStr o2) (FUNCTOR0.objMap M.toBimapStr o1)
        (FUNCTOR0.morphMap M o1 o2 m) :=
  th7 hAne hBne hCne hMfeas hMcon hGfeas ho1 ho2 hm

/-- Cluster registration: `G * F` is comp-preserving for feasible Covariant comp-preserving `F, G`. -/
theorem compFunctor_compPreserving_cov_cov {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hAtr : ALTCAT_1.isTransitive A.toAltGraph)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hFfeas : FUNCTOR0.isFeasible F.toBimapStr) (hFcov : FUNCTOR0.isCovariant F.toBimapStr)
    (hFcp : FUNCTOR0.isCompPreserving F)
    (hGfeas : FUNCTOR0.isFeasible G.toBimapStr) (_hGcov : FUNCTOR0.isCovariant G.toBimapStr)
    (hGcp : FUNCTOR0.isCompPreserving G) :
    FUNCTOR0.isCompPreserving (FUNCTOR0.compFunctor hAne hBne hCne G F hFfeas) := by
  intro o1 o2 o3 f g ho1 ho2 ho3 hf hg
  have hFo1 := FUNCTOR0.objMap_mem hBne F.toBimapStr ho1
  have hFo2 := FUNCTOR0.objMap_mem hBne F.toBimapStr ho2
  have hFo3 := FUNCTOR0.objMap_mem hBne F.toBimapStr ho3
  have hgf_mem : ALTCAT_1.comp A o1 o2 o3 g f ∈ ALTCAT_1.homSet A.toAltGraph o1 o3 :=
    comp_mem_tr hAtr ho1 ho2 ho3 hg hf
  obtain ⟨f', g', hf', hg', rfl, rfl, hFcomp⟩ := hFcp o1 o2 o3 f g ho1 ho2 ho3 hf hg
  obtain ⟨f'', g'', hf'', hg'', rfl, rfl, hGcomp⟩ := hGcp _ _ _ _ _ hFo1 hFo2 hFo3 hf' hg'
  have hFref : FUNCTOR0.isReflexive F.toBimapStr := FUNCTOR0.Covariant_isReflexive hBne F.toBimapStr hFcov
  let hGF := FUNCTOR0.compFunctor hAne hBne hCne G F hFfeas
  have h1 := FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho1
  have h2 := FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho2
  have h3 := FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho3
  refine ⟨FUNCTOR0.morphMap hGF o1 o2 f, FUNCTOR0.morphMap hGF o2 o3 g, ?_, ?_, rfl, rfl, ?_⟩
  · rw [th6 hAne hBne hCne hFfeas hFcov hGfeas ho1 ho2 hf, h1, h2]; exact hf''
  · rw [th6 hAne hBne hCne hFfeas hFcov hGfeas ho2 ho3 hg, h2, h3]; exact hg''
  · rw [th6 hAne hBne hCne hFfeas hFcov hGfeas ho1 ho3 hgf_mem,
        th6 hAne hBne hCne hFfeas hFcov hGfeas ho1 ho2 hf,
        th6 hAne hBne hCne hFfeas hFcov hGfeas ho2 ho3 hg,
        hFcomp, hGcomp, h1, h2, h3]

/-- Cluster registration: `G * F` is comp-preserving for feasible Contravariant comp-reversing `F, G`. -/
theorem compFunctor_compPreserving_contra_contra {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hAtr : ALTCAT_1.isTransitive A.toAltGraph)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hFfeas : FUNCTOR0.isFeasible F.toBimapStr) (hFcon : FUNCTOR0.isContravariant F.toBimapStr)
    (hFcr : FUNCTOR0.isCompReversing F)
    (hGfeas : FUNCTOR0.isFeasible G.toBimapStr) (_hGcon : FUNCTOR0.isContravariant G.toBimapStr)
    (hGcr : FUNCTOR0.isCompReversing G) :
    FUNCTOR0.isCompPreserving (FUNCTOR0.compFunctor hAne hBne hCne G F hFfeas) := by
  intro o1 o2 o3 f g ho1 ho2 ho3 hf hg
  have hFo1 := FUNCTOR0.objMap_mem hBne F.toBimapStr ho1
  have hFo2 := FUNCTOR0.objMap_mem hBne F.toBimapStr ho2
  have hFo3 := FUNCTOR0.objMap_mem hBne F.toBimapStr ho3
  have hgf_mem : ALTCAT_1.comp A o1 o2 o3 g f ∈ ALTCAT_1.homSet A.toAltGraph o1 o3 :=
    comp_mem_tr hAtr ho1 ho2 ho3 hg hf
  obtain ⟨f', g', hf', hg', rfl, rfl, hFcomp⟩ := hFcr o1 o2 o3 f g ho1 ho2 ho3 hf hg
  obtain ⟨g'', f'', hg'', hf'', rfl, rfl, hGcomp⟩ := hGcr _ _ _ _ _ hFo3 hFo2 hFo1 hg' hf'
  have hFref : FUNCTOR0.isReflexive F.toBimapStr := FUNCTOR0.Contravariant_isReflexive hBne F.toBimapStr hFcon
  let hGF := FUNCTOR0.compFunctor hAne hBne hCne G F hFfeas
  have h1 := FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho1
  have h2 := FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho2
  have h3 := FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho3
  refine ⟨FUNCTOR0.morphMap hGF o1 o2 f, FUNCTOR0.morphMap hGF o2 o3 g, ?_, ?_, rfl, rfl, ?_⟩
  · rw [th7 hAne hBne hCne hFfeas hFcon hGfeas ho1 ho2 hf, h1, h2]; exact hf''
  · rw [th7 hAne hBne hCne hFfeas hFcon hGfeas ho2 ho3 hg, h2, h3]; exact hg''
  · rw [th7 hAne hBne hCne hFfeas hFcon hGfeas ho1 ho3 hgf_mem,
        th7 hAne hBne hCne hFfeas hFcon hGfeas ho1 ho2 hf,
        th7 hAne hBne hCne hFfeas hFcon hGfeas ho2 ho3 hg,
        hFcomp, hGcomp, h1, h2, h3]

/-- Cluster registration: `G * F` is comp-reversing for feasible Covariant comp-preserving `F`
and Contravariant comp-reversing `G`. -/
theorem compFunctor_compReversing_cov_contra {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hAtr : ALTCAT_1.isTransitive A.toAltGraph)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hFfeas : FUNCTOR0.isFeasible F.toBimapStr) (hFcov : FUNCTOR0.isCovariant F.toBimapStr)
    (hFcp : FUNCTOR0.isCompPreserving F)
    (hGfeas : FUNCTOR0.isFeasible G.toBimapStr) (_hGcon : FUNCTOR0.isContravariant G.toBimapStr)
    (hGcr : FUNCTOR0.isCompReversing G) :
    FUNCTOR0.isCompReversing (FUNCTOR0.compFunctor hAne hBne hCne G F hFfeas) := by
  intro o1 o2 o3 f g ho1 ho2 ho3 hf hg
  have hFo1 := FUNCTOR0.objMap_mem hBne F.toBimapStr ho1
  have hFo2 := FUNCTOR0.objMap_mem hBne F.toBimapStr ho2
  have hFo3 := FUNCTOR0.objMap_mem hBne F.toBimapStr ho3
  have hgf_mem : ALTCAT_1.comp A o1 o2 o3 g f ∈ ALTCAT_1.homSet A.toAltGraph o1 o3 :=
    comp_mem_tr hAtr ho1 ho2 ho3 hg hf
  obtain ⟨f', g', hf', hg', rfl, rfl, hFcomp⟩ := hFcp o1 o2 o3 f g ho1 ho2 ho3 hf hg
  obtain ⟨f'', g'', hf'', hg'', rfl, rfl, hGcomp⟩ := hGcr _ _ _ _ _ hFo1 hFo2 hFo3 hf' hg'
  have hFref : FUNCTOR0.isReflexive F.toBimapStr := FUNCTOR0.Covariant_isReflexive hBne F.toBimapStr hFcov
  let hGF := FUNCTOR0.compFunctor hAne hBne hCne G F hFfeas
  have h1 := FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho1
  have h2 := FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho2
  have h3 := FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho3
  refine ⟨FUNCTOR0.morphMap hGF o1 o2 f, FUNCTOR0.morphMap hGF o2 o3 g, ?_, ?_, rfl, rfl, ?_⟩
  · rw [th8 hAne hBne hCne hFfeas hFcov hGfeas ho1 ho2 hf, h1, h2]; exact hf''
  · rw [th8 hAne hBne hCne hFfeas hFcov hGfeas ho2 ho3 hg, h2, h3]; exact hg''
  · rw [th8 hAne hBne hCne hFfeas hFcov hGfeas ho1 ho3 hgf_mem,
        th8 hAne hBne hCne hFfeas hFcov hGfeas ho1 ho2 hf,
        th8 hAne hBne hCne hFfeas hFcov hGfeas ho2 ho3 hg,
        hFcomp, hGcomp, h1, h2, h3]

/-- Cluster registration: `G * F` is comp-reversing for feasible Contravariant comp-reversing `F`
and Covariant comp-preserving `G`. -/
theorem compFunctor_compReversing_contra_cov {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hAtr : ALTCAT_1.isTransitive A.toAltGraph)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hFfeas : FUNCTOR0.isFeasible F.toBimapStr) (hFcon : FUNCTOR0.isContravariant F.toBimapStr)
    (hFcr : FUNCTOR0.isCompReversing F)
    (hGfeas : FUNCTOR0.isFeasible G.toBimapStr) (_hGcov : FUNCTOR0.isCovariant G.toBimapStr)
    (hGcp : FUNCTOR0.isCompPreserving G) :
    FUNCTOR0.isCompReversing (FUNCTOR0.compFunctor hAne hBne hCne G F hFfeas) := by
  intro o1 o2 o3 f g ho1 ho2 ho3 hf hg
  have hFo1 := FUNCTOR0.objMap_mem hBne F.toBimapStr ho1
  have hFo2 := FUNCTOR0.objMap_mem hBne F.toBimapStr ho2
  have hFo3 := FUNCTOR0.objMap_mem hBne F.toBimapStr ho3
  have hgf_mem : ALTCAT_1.comp A o1 o2 o3 g f ∈ ALTCAT_1.homSet A.toAltGraph o1 o3 :=
    comp_mem_tr hAtr ho1 ho2 ho3 hg hf
  obtain ⟨f', g', hf', hg', rfl, rfl, hFcomp⟩ := hFcr o1 o2 o3 f g ho1 ho2 ho3 hf hg
  obtain ⟨g'', f'', hg'', hf'', rfl, rfl, hGcomp⟩ := hGcp _ _ _ _ _ hFo3 hFo2 hFo1 hg' hf'
  have hFref : FUNCTOR0.isReflexive F.toBimapStr := FUNCTOR0.Contravariant_isReflexive hBne F.toBimapStr hFcon
  let hGF := FUNCTOR0.compFunctor hAne hBne hCne G F hFfeas
  have h1 := FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho1
  have h2 := FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho2
  have h3 := FUNCTOR0.th33 hAne hBne hCne G F hFfeas hFref ho3
  refine ⟨FUNCTOR0.morphMap hGF o1 o2 f, FUNCTOR0.morphMap hGF o2 o3 g, ?_, ?_, rfl, rfl, ?_⟩
  · rw [th9 hAne hBne hCne hFfeas hFcon hGfeas ho1 ho2 hf, h1, h2]; exact hf''
  · rw [th9 hAne hBne hCne hFfeas hFcon hGfeas ho2 ho3 hg, h2, h3]; exact hg''
  · rw [th9 hAne hBne hCne hFfeas hFcon hGfeas ho1 ho3 hgf_mem,
        th9 hAne hBne hCne hFfeas hFcon hGfeas ho1 ho2 hf,
        th9 hAne hBne hCne hFfeas hFcon hGfeas ho2 ho3 hg,
        hFcomp, hGcomp, h1, h2, h3]

/-- Redefine coherence: composition of covariant functors is a covariant functor. -/
theorem compFunctor_isCovariantFunctor_cov_cov {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hAtr : ALTCAT_1.isTransitive A.toAltGraph) (hAu : ALTCAT_1.isWithUnits A)
    (hBu : ALTCAT_1.isWithUnits B) (hCu : ALTCAT_1.isWithUnits C)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hFcov : FUNCTOR0.isCovariantFunctor F)
    (hG : FUNCTOR0.isFunctor G) (hGcov : FUNCTOR0.isCovariantFunctor G) :
    FUNCTOR0.isFunctor (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) ∧
    FUNCTOR0.isCovariantFunctor (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) := by
  have hGF_feas := FUNCTOR0.compFunctor_feasible hAne hBne hCne G F hF.1 hG.1
  have hGF_cov := FUNCTOR0.compFunctor_Cov_Cov hAne hBne hCne G F hF.1 hFcov.1 hGcov.1
  have hGF_cp := compFunctor_compPreserving_cov_cov hAne hBne hCne hAtr hF.1 hFcov.1 hFcov.2 hG.1 hGcov.1 hGcov.2
  have hGF_id := FUNCTOR0.compFunctor_idPreserving hAne hBne hCne hAu hBu hCu G F hF.1
    (FUNCTOR0.Covariant_isReflexive hBne F.toBimapStr hFcov.1) hF.2.1 hG.2.1
  exact ⟨⟨hGF_feas, hGF_id, Or.inl ⟨hGF_cov, hGF_cp⟩⟩, ⟨hGF_cov, hGF_cp⟩⟩

/-- Redefine coherence: composition of contravariant functors is a covariant functor. -/
theorem compFunctor_isCovariantFunctor_contra_contra {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hAtr : ALTCAT_1.isTransitive A.toAltGraph) (hAu : ALTCAT_1.isWithUnits A)
    (hBu : ALTCAT_1.isWithUnits B) (hCu : ALTCAT_1.isWithUnits C)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hFcon : FUNCTOR0.isContravariantFunctor F)
    (hG : FUNCTOR0.isFunctor G) (hGcon : FUNCTOR0.isContravariantFunctor G) :
    FUNCTOR0.isFunctor (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) ∧
    FUNCTOR0.isCovariantFunctor (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) := by
  have hGF_feas := FUNCTOR0.compFunctor_feasible hAne hBne hCne G F hF.1 hG.1
  have hGF_cov := FUNCTOR0.compFunctor_Contra_Contra hAne hBne hCne G F hF.1 hFcon.1 hGcon.1
  have hGF_cp := compFunctor_compPreserving_contra_contra hAne hBne hCne hAtr hF.1 hFcon.1 hFcon.2 hG.1 hGcon.1 hGcon.2
  have hGF_id := FUNCTOR0.compFunctor_idPreserving hAne hBne hCne hAu hBu hCu G F hF.1
    (FUNCTOR0.Contravariant_isReflexive hBne F.toBimapStr hFcon.1) hF.2.1 hG.2.1
  exact ⟨⟨hGF_feas, hGF_id, Or.inl ⟨hGF_cov, hGF_cp⟩⟩, ⟨hGF_cov, hGF_cp⟩⟩

/-- Redefine coherence: composition of covariant `F` and contravariant `G` is a contravariant functor. -/
theorem compFunctor_isContravariantFunctor_cov_contra {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hAtr : ALTCAT_1.isTransitive A.toAltGraph) (hAu : ALTCAT_1.isWithUnits A)
    (hBu : ALTCAT_1.isWithUnits B) (hCu : ALTCAT_1.isWithUnits C)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hFcov : FUNCTOR0.isCovariantFunctor F)
    (hG : FUNCTOR0.isFunctor G) (hGcon : FUNCTOR0.isContravariantFunctor G) :
    FUNCTOR0.isFunctor (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) ∧
    FUNCTOR0.isContravariantFunctor (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) := by
  have hGF_feas := FUNCTOR0.compFunctor_feasible hAne hBne hCne G F hF.1 hG.1
  have hGF_con := FUNCTOR0.compFunctor_Cov_Contra hAne hBne hCne G F hF.1 hFcov.1 hGcon.1
  have hGF_cr := compFunctor_compReversing_cov_contra hAne hBne hCne hAtr hF.1 hFcov.1 hFcov.2 hG.1 hGcon.1 hGcon.2
  have hGF_id := FUNCTOR0.compFunctor_idPreserving hAne hBne hCne hAu hBu hCu G F hF.1
    (FUNCTOR0.Covariant_isReflexive hBne F.toBimapStr hFcov.1) hF.2.1 hG.2.1
  exact ⟨⟨hGF_feas, hGF_id, Or.inr ⟨hGF_con, hGF_cr⟩⟩, ⟨hGF_con, hGF_cr⟩⟩

/-- Redefine coherence: composition of contravariant `F` and covariant `G` is a contravariant functor. -/
theorem compFunctor_isContravariantFunctor_contra_cov {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hAtr : ALTCAT_1.isTransitive A.toAltGraph) (hAu : ALTCAT_1.isWithUnits A)
    (hBu : ALTCAT_1.isWithUnits B) (hCu : ALTCAT_1.isWithUnits C)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hFcon : FUNCTOR0.isContravariantFunctor F)
    (hG : FUNCTOR0.isFunctor G) (hGcov : FUNCTOR0.isCovariantFunctor G) :
    FUNCTOR0.isFunctor (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) ∧
    FUNCTOR0.isContravariantFunctor (FUNCTOR0.compFunctor hAne hBne hCne G F hF.1) := by
  have hGF_feas := FUNCTOR0.compFunctor_feasible hAne hBne hCne G F hF.1 hG.1
  have hGF_con := FUNCTOR0.compFunctor_Contra_Cov hAne hBne hCne G F hF.1 hFcon.1 hGcov.1
  have hGF_cr := compFunctor_compReversing_contra_cov hAne hBne hCne hAtr hF.1 hFcon.1 hFcon.2 hG.1 hGcov.1 hGcov.2
  have hGF_id := FUNCTOR0.compFunctor_idPreserving hAne hBne hCne hAu hBu hCu G F hF.1
    (FUNCTOR0.Contravariant_isReflexive hBne F.toBimapStr hFcon.1) hF.2.1 hG.2.1
  exact ⟨⟨hGF_feas, hGF_id, Or.inr ⟨hGF_con, hGF_cr⟩⟩, ⟨hGF_con, hGF_cr⟩⟩

/-- `FUNCTOR3:10` (`Th10`) — if `F1` is transformable to `F2` and `G1` is transformable to `G2`,
then `G1 * F1` is transformable to `G2 * F2`. -/
theorem th10 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hCtr : ALTCAT_1.isTransitive C.toAltGraph)
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G1 G2 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hF2feas : FUNCTOR0.isFeasible F2.toBimapStr) (hF2cov : FUNCTOR0.isCovariant F2.toBimapStr)
    (hG1feas : FUNCTOR0.isFeasible G1.toBimapStr) (hG1cov : FUNCTOR0.isCovariant G1.toBimapStr)
    (hFtr : FUNCTOR2.isTransformableTo F1 F2)
    (hGtr : FUNCTOR2.isTransformableTo G1 G2) :
    FUNCTOR2.isTransformableTo
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G2 F2 hF2feas) := by
  intro a ha
  have hF1a := FUNCTOR0.objMap_mem hBne F1.toBimapStr ha
  have hF2a := FUNCTOR0.objMap_mem hBne F2.toBimapStr ha
  have h1 := hFtr a ha
  have h2 := hom_cov_ne hBne hCne G1.toBimapStr hG1feas hG1cov hF1a hF2a h1
  have h3 := hGtr _ hF2a
  have hF1ref := FUNCTOR0.Covariant_isReflexive hBne F1.toBimapStr hF1cov
  have hF2ref := FUNCTOR0.Covariant_isReflexive hBne F2.toBimapStr hF2cov
  rw [FUNCTOR0.th33 hAne hBne hCne G1 F1 hF1feas hF1ref ha,
      FUNCTOR0.th33 hAne hBne hCne G2 F2 hF2feas hF2ref ha]
  exact hCtr _ _ _ (FUNCTOR0.objMap_mem hCne G1.toBimapStr hF1a)
    (FUNCTOR0.objMap_mem hCne G1.toBimapStr hF2a)
    (FUNCTOR0.objMap_mem hCne G2.toBimapStr hF2a) h2 h3

-- =========================================================================
-- Section 2: Whiskering & Horizontal Composition (Def1–Def3, Th11–Th31, Lm2)
-- =========================================================================

/-- `FUNCTOR3:def 1` (`Def1`) — left whiskering `G * t` of a transformation `t : F1 => F2`
by a covariant functor `G : B → C`. -/
noncomputable def whiskerLeft {A B C : ALTCAT_1.AltCatStr.{u}}
    (F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph)
    (t : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda A.carrier (fun o =>
    FUNCTOR0.morphMap G (FUNCTOR0.objMap F1.toBimapStr o) (FUNCTOR0.objMap F2.toBimapStr o)
      (FUNCTOR2.app t o))

theorem def1 {A B C : ALTCAT_1.AltCatStr.{u}}
    (F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph)
    (t : TarskiSet.{u}) {o : TarskiSet.{u}} (ho : o ∈ A.carrier) :
    FUNCT_1.apply (whiskerLeft F1 F2 G t) o =
      FUNCTOR0.morphMap G (FUNCTOR0.objMap F1.toBimapStr o) (FUNCTOR0.objMap F2.toBimapStr o)
        (FUNCTOR2.app t o) :=
  PBOOLE.msLambda_apply _ ho

theorem whiskerLeft_isTransformation {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hF2feas : FUNCTOR0.isFeasible F2.toBimapStr) (hF2cov : FUNCTOR0.isCovariant F2.toBimapStr)
    (hGfeas : FUNCTOR0.isFeasible G.toBimapStr) (hGcov : FUNCTOR0.isCovariant G.toBimapStr)
    {t : TarskiSet.{u}} (ht : FUNCTOR2.isTransformation F1 F2 t) :
    FUNCTOR2.isTransformation
      (FUNCTOR0.compFunctor hAne hBne hCne G F1 hF1feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G F2 hF2feas)
      (whiskerLeft F1 F2 G t) := by
  refine ⟨PBOOLE.msLambda_isManySortedSet _ _, fun o ho => ?_⟩
  rw [def1 F1 F2 G t ho,
      FUNCTOR0.th33 hAne hBne hCne G F1 hF1feas (FUNCTOR0.Covariant_isReflexive hBne F1.toBimapStr hF1cov) ho,
      FUNCTOR0.th33 hAne hBne hCne G F2 hF2feas (FUNCTOR0.Covariant_isReflexive hBne F2.toBimapStr hF2cov) ho]
  have h1 := FUNCTOR0.objMap_mem hBne F1.toBimapStr ho
  have h2 := FUNCTOR0.objMap_mem hBne F2.toBimapStr ho
  have hto := ht.2 o ho
  exact FUNCTOR0.morphMap_cov_mem hBne hCne G hGcov h1 h2
    (hom_cov_ne hBne hCne G.toBimapStr hGfeas hGcov h1 h2 (ALTCAT_1.mem_nonempty hto)) hto

/-- `FUNCTOR3:11` (`Th11`) — `(G1 * p)!o = G1.(p!o)`. -/
theorem th11 {A B C : ALTCAT_1.AltCatStr.{u}}
    (F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (G1 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph)
    (p : TarskiSet.{u}) {o : TarskiSet.{u}} (ho : o ∈ A.carrier) :
    FUNCTOR2.app (whiskerLeft F1 F2 G1 p) o =
      FUNCTOR0.morphMap G1 (FUNCTOR0.objMap F1.toBimapStr o) (FUNCTOR0.objMap F2.toBimapStr o)
        (FUNCTOR2.app p o) :=
  def1 F1 F2 G1 p ho

/-- `FUNCTOR3:def 2` (`Def2`) — right whiskering `s * F` of a transformation `s : G1 => G2`
by a covariant functor `F : A → B`. -/
noncomputable def whiskerRight {A B : ALTCAT_1.AltCatStr.{u}}
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (s : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda A.carrier (fun o => FUNCTOR2.app s (FUNCTOR0.objMap F.toBimapStr o))

theorem def2 {A B : ALTCAT_1.AltCatStr.{u}}
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (s : TarskiSet.{u}) {o : TarskiSet.{u}} (ho : o ∈ A.carrier) :
    FUNCT_1.apply (whiskerRight F s) o = FUNCTOR2.app s (FUNCTOR0.objMap F.toBimapStr o) :=
  PBOOLE.msLambda_apply _ ho

theorem whiskerRight_isTransformation {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G1 G2 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hFfeas : FUNCTOR0.isFeasible F.toBimapStr) (hFcov : FUNCTOR0.isCovariant F.toBimapStr)
    {s : TarskiSet.{u}} (hs : FUNCTOR2.isTransformation G1 G2 s) :
    FUNCTOR2.isTransformation
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F hFfeas)
      (FUNCTOR0.compFunctor hAne hBne hCne G2 F hFfeas)
      (whiskerRight F s) := by
  refine ⟨PBOOLE.msLambda_isManySortedSet _ _, fun o ho => ?_⟩
  have hFref := FUNCTOR0.Covariant_isReflexive hBne F.toBimapStr hFcov
  rw [def2 F s ho,
      FUNCTOR0.th33 hAne hBne hCne G1 F hFfeas hFref ho,
      FUNCTOR0.th33 hAne hBne hCne G2 F hFfeas hFref ho]
  exact hs.2 _ (FUNCTOR0.objMap_mem hBne F.toBimapStr ho)

/-- `FUNCTOR3:12` (`Th12`) — `(q * F1)!o = q!(F1.o)`. -/
theorem th12 {A B : ALTCAT_1.AltCatStr.{u}}
    (F1 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (q : TarskiSet.{u}) {o : TarskiSet.{u}} (ho : o ∈ A.carrier) :
    FUNCTOR2.app (whiskerRight F1 q) o = FUNCTOR2.app q (FUNCTOR0.objMap F1.toBimapStr o) :=
  def2 F1 q ho

/-- `FUNCTOR3:13` (`Th13`) — `G1 * (p1 `*` p) = (G1 * p1) `*` (G1 * p)`. -/
theorem th13 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hBtr : ALTCAT_1.isTransitive B.toAltGraph)
    (hCtr : ALTCAT_1.isTransitive C.toAltGraph)
    {F1 F2 F3 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G1 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hF2feas : FUNCTOR0.isFeasible F2.toBimapStr) (hF2cov : FUNCTOR0.isCovariant F2.toBimapStr)
    (hF3feas : FUNCTOR0.isFeasible F3.toBimapStr) (hF3cov : FUNCTOR0.isCovariant F3.toBimapStr)
    (hG1feas : FUNCTOR0.isFeasible G1.toBimapStr) (hG1cov : FUNCTOR0.isCovariant G1.toBimapStr)
    (hG1cp : FUNCTOR0.isCompPreserving G1)
    {p p1 : TarskiSet.{u}}
    (hp : FUNCTOR2.isTransformation F1 F2 p) (hp1 : FUNCTOR2.isTransformation F2 F3 p1) :
    whiskerLeft F1 F3 G1 (FUNCTOR2.transComp F1 F2 F3 p1 p) =
      FUNCTOR2.transComp
        (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas)
        (FUNCTOR0.compFunctor hAne hBne hCne G1 F2 hF2feas)
        (FUNCTOR0.compFunctor hAne hBne hCne G1 F3 hF3feas)
        (whiskerLeft F2 F3 G1 p1) (whiskerLeft F1 F2 G1 p) := by
  have h1 := whiskerLeft_isTransformation hAne hBne hCne hF1feas hF1cov hF3feas hF3cov hG1feas hG1cov
    (FUNCTOR2.transComp_isTransformation hBne hBtr hp hp1)
  have h2 := FUNCTOR2.transComp_isTransformation hCne hCtr
    (whiskerLeft_isTransformation hAne hBne hCne hF1feas hF1cov hF2feas hF2cov hG1feas hG1cov hp)
    (whiskerLeft_isTransformation hAne hBne hCne hF2feas hF2cov hF3feas hF3cov hG1feas hG1cov hp1)
  refine FUNCTOR2.th3 h1 h2 fun a ha => ?_
  rw [th11 F1 F3 G1 _ ha, FUNCTOR2.def5 F1 F2 F3 p1 p ha,
      FUNCTOR2.def5 _ _ _ _ _ ha, th11 F2 F3 G1 p1 ha, th11 F1 F2 G1 p ha,
      FUNCTOR0.th33 hAne hBne hCne G1 F1 hF1feas (FUNCTOR0.Covariant_isReflexive hBne F1.toBimapStr hF1cov) ha,
      FUNCTOR0.th33 hAne hBne hCne G1 F2 hF2feas (FUNCTOR0.Covariant_isReflexive hBne F2.toBimapStr hF2cov) ha,
      FUNCTOR0.th33 hAne hBne hCne G1 F3 hF3feas (FUNCTOR0.Covariant_isReflexive hBne F3.toBimapStr hF3cov) ha]
  exact (FUNCTOR0.def23 hBne hCne G1 hG1cov hG1feas).mp hG1cp _ _ _ _ _
    (FUNCTOR0.objMap_mem hBne F1.toBimapStr ha)
    (FUNCTOR0.objMap_mem hBne F2.toBimapStr ha)
    (FUNCTOR0.objMap_mem hBne F3.toBimapStr ha)
    (hp.2 a ha) (hp1.2 a ha)

/-- `FUNCTOR3:14` (`Th14`) — `(q1 `*` q) * F1 = (q1 * F1) `*` (q * F1)`. -/
theorem th14 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hCtr : ALTCAT_1.isTransitive C.toAltGraph)
    {F1 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G1 G2 G3 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    {q q1 : TarskiSet.{u}}
    (hq : FUNCTOR2.isTransformation G1 G2 q) (hq1 : FUNCTOR2.isTransformation G2 G3 q1) :
    whiskerRight F1 (FUNCTOR2.transComp G1 G2 G3 q1 q) =
      FUNCTOR2.transComp
        (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas)
        (FUNCTOR0.compFunctor hAne hBne hCne G2 F1 hF1feas)
        (FUNCTOR0.compFunctor hAne hBne hCne G3 F1 hF1feas)
        (whiskerRight F1 q1) (whiskerRight F1 q) := by
  have h1 := whiskerRight_isTransformation hAne hBne hCne hF1feas hF1cov
    (FUNCTOR2.transComp_isTransformation hCne hCtr hq hq1)
  have h2 := FUNCTOR2.transComp_isTransformation hCne hCtr
    (whiskerRight_isTransformation hAne hBne hCne hF1feas hF1cov hq)
    (whiskerRight_isTransformation hAne hBne hCne hF1feas hF1cov hq1)
  refine FUNCTOR2.th3 h1 h2 fun a ha => ?_
  have hF1ref := FUNCTOR0.Covariant_isReflexive hBne F1.toBimapStr hF1cov
  rw [th12 F1 _ ha, FUNCTOR2.def5 G1 G2 G3 q1 q (FUNCTOR0.objMap_mem hBne F1.toBimapStr ha),
      FUNCTOR2.def5 _ _ _ _ _ ha, th12 F1 q1 ha, th12 F1 q ha,
      FUNCTOR0.th33 hAne hBne hCne G1 F1 hF1feas hF1ref ha,
      FUNCTOR0.th33 hAne hBne hCne G2 F1 hF1feas hF1ref ha,
      FUNCTOR0.th33 hAne hBne hCne G3 F1 hF1feas hF1ref ha]

/-- `FUNCTOR3:15` (`Th15`) — `(r * G1) * F1 = r * (G1 * F1)`. -/
theorem th15 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    {F1 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G1 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (r : TarskiSet.{u}) :
    whiskerRight F1 (whiskerRight G1 r) =
      whiskerRight (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas) r := by
  refine PBOOLE.th3 (PBOOLE.msLambda_isManySortedSet _ _) (PBOOLE.msLambda_isManySortedSet _ _)
    fun a ha => ?_
  rw [def2 F1 _ ha, FUNCTOR2.def4, def2 G1 r (FUNCTOR0.objMap_mem hBne F1.toBimapStr ha),
      def2 _ r ha,
      FUNCTOR0.th33 hAne hBne hCne G1 F1 hF1feas (FUNCTOR0.Covariant_isReflexive hBne F1.toBimapStr hF1cov) ha]

/-- `FUNCTOR3:16` (`Th16`) — `(H1 * q) * F1 = H1 * (q * F1)`. -/
theorem th16 {A B C D : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    {F1 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G1 G2 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (H1 : FUNCTOR0.FunctorStr C.toAltGraph D.toAltGraph)
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (q : TarskiSet.{u}) :
    whiskerRight F1 (whiskerLeft G1 G2 H1 q) =
      whiskerLeft
        (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas)
        (FUNCTOR0.compFunctor hAne hBne hCne G2 F1 hF1feas)
        H1 (whiskerRight F1 q) := by
  refine PBOOLE.th3 (PBOOLE.msLambda_isManySortedSet _ _) (PBOOLE.msLambda_isManySortedSet _ _)
    fun a ha => ?_
  have hF1ref := FUNCTOR0.Covariant_isReflexive hBne F1.toBimapStr hF1cov
  rw [def2 F1 _ ha, FUNCTOR2.def4,
      def1 G1 G2 H1 q (FUNCTOR0.objMap_mem hBne F1.toBimapStr ha),
      def1 _ _ H1 _ ha, th12 F1 q ha,
      FUNCTOR0.th33 hAne hBne hCne G1 F1 hF1feas hF1ref ha,
      FUNCTOR0.th33 hAne hBne hCne G2 F1 hF1feas hF1ref ha]

/-- `FUNCTOR3:17` (`Th17`) — `(H1 * G1) * p = H1 * (G1 * p)`. -/
theorem th17 {A B C D : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hDne : D.carrier ≠ (∅ : TarskiSet.{u}))
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G1 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    {H1 : FUNCTOR0.FunctorStr C.toAltGraph D.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hF2feas : FUNCTOR0.isFeasible F2.toBimapStr) (hF2cov : FUNCTOR0.isCovariant F2.toBimapStr)
    (hG1feas : FUNCTOR0.isFeasible G1.toBimapStr) (hG1cov : FUNCTOR0.isCovariant G1.toBimapStr)
    (hH1feas : FUNCTOR0.isFeasible H1.toBimapStr)
    {p : TarskiSet.{u}} (hp : FUNCTOR2.isTransformation F1 F2 p) :
    whiskerLeft F1 F2 (FUNCTOR0.compFunctor hBne hCne hDne H1 G1 hG1feas) p =
      whiskerLeft
        (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas)
        (FUNCTOR0.compFunctor hAne hBne hCne G1 F2 hF2feas)
        H1 (whiskerLeft F1 F2 G1 p) := by
  refine PBOOLE.th3 (PBOOLE.msLambda_isManySortedSet _ _) (PBOOLE.msLambda_isManySortedSet _ _)
    fun a ha => ?_
  rw [def1 F1 F2 _ p ha, def1 _ _ H1 _ ha, th11 F1 F2 G1 p ha,
      FUNCTOR0.th33 hAne hBne hCne G1 F1 hF1feas (FUNCTOR0.Covariant_isReflexive hBne F1.toBimapStr hF1cov) ha,
      FUNCTOR0.th33 hAne hBne hCne G1 F2 hF2feas (FUNCTOR0.Covariant_isReflexive hBne F2.toBimapStr hF2cov) ha]
  exact th6 hBne hCne hDne hG1feas hG1cov hH1feas
    (FUNCTOR0.objMap_mem hBne F1.toBimapStr ha)
    (FUNCTOR0.objMap_mem hBne F2.toBimapStr ha)
    (hp.2 a ha)

/-- `FUNCTOR3:18` (`Th18`) — `(idt G1) * F1 = idt (G1 * F1)`. -/
theorem th18 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    {F1 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (G1 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph)
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr) :
    whiskerRight F1 (FUNCTOR2.idt G1) =
      FUNCTOR2.idt (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas) := by
  refine PBOOLE.th3 (PBOOLE.msLambda_isManySortedSet _ _) (PBOOLE.msLambda_isManySortedSet _ _)
    fun a ha => ?_
  rw [def2 F1 _ ha, FUNCTOR2.def4, FUNCTOR2.def3 G1 (FUNCTOR0.objMap_mem hBne F1.toBimapStr ha),
      FUNCTOR2.def3 _ ha,
      FUNCTOR0.th33 hAne hBne hCne G1 F1 hF1feas (FUNCTOR0.Covariant_isReflexive hBne F1.toBimapStr hF1cov) ha]

/-- `FUNCTOR3:19` (`Th19`) — `G1 * idt F1 = idt (G1 * F1)`. -/
theorem th19 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    {F1 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G1 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hG1id : FUNCTOR0.isIdPreserving G1) :
    whiskerLeft F1 F1 G1 (FUNCTOR2.idt F1) =
      FUNCTOR2.idt (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas) := by
  refine PBOOLE.th3 (PBOOLE.msLambda_isManySortedSet _ _) (PBOOLE.msLambda_isManySortedSet _ _)
    fun a ha => ?_
  rw [def1 F1 F1 G1 _ ha, FUNCTOR2.def4, FUNCTOR2.def3 F1 ha,
      hG1id _ (FUNCTOR0.objMap_mem hBne F1.toBimapStr ha),
      FUNCTOR2.def3 _ ha,
      FUNCTOR0.th33 hAne hBne hCne G1 F1 hF1feas (FUNCTOR0.Covariant_isReflexive hBne F1.toBimapStr hF1cov) ha]

/-- `FUNCTOR3:20` (`Th20`) — `(id B) * p = p`. -/
theorem th20 {A B : ALTCAT_1.AltCatStr.{u}}
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {p : TarskiSet.{u}} (hp : FUNCTOR2.isTransformation F1 F2 p)
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u})) :
    whiskerLeft F1 F2 (FUNCTOR0.idFunctor B.toAltGraph) p = p := by
  refine PBOOLE.th3 (PBOOLE.msLambda_isManySortedSet _ _) hp.1 fun a ha => ?_
  rw [def1 F1 F2 _ p ha]
  exact FUNCTOR0.th30 (FUNCTOR0.objMap_mem hBne F1.toBimapStr ha)
    (FUNCTOR0.objMap_mem hBne F2.toBimapStr ha) (hp.2 a ha)

/-- `FUNCTOR3:21` (`Th21`) — `q * id B = q`. -/
theorem th21 {B C : ALTCAT_1.AltCatStr.{u}}
    {G1 G2 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    {q : TarskiSet.{u}} (hq : FUNCTOR2.isTransformation G1 G2 q) :
    whiskerRight (FUNCTOR0.idFunctor B.toAltGraph) q = q := by
  refine PBOOLE.th3 (PBOOLE.msLambda_isManySortedSet _ _) hq.1 fun b hb => ?_
  rw [def2 _ q hb, FUNCTOR2.def4, FUNCTOR0.th29 hb]

/-- `FUNCTOR3:def 3` (`Def3`) — horizontal composition `s (#) t = (s * F2) `*` (G1 * t)`. -/
noncomputable def horizComp {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (G1 G2 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph)
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr)
    (hF2feas : FUNCTOR0.isFeasible F2.toBimapStr)
    (s t : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCTOR2.transComp
    (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas)
    (FUNCTOR0.compFunctor hAne hBne hCne G1 F2 hF2feas)
    (FUNCTOR0.compFunctor hAne hBne hCne G2 F2 hF2feas)
    (whiskerRight F2 s) (whiskerLeft F1 F2 G1 t)

theorem horizComp_isTransformation {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hCtr : ALTCAT_1.isTransitive C.toAltGraph)
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G1 G2 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hF2feas : FUNCTOR0.isFeasible F2.toBimapStr) (hF2cov : FUNCTOR0.isCovariant F2.toBimapStr)
    (hG1feas : FUNCTOR0.isFeasible G1.toBimapStr) (hG1cov : FUNCTOR0.isCovariant G1.toBimapStr)
    {s t : TarskiSet.{u}}
    (hs : FUNCTOR2.isTransformation G1 G2 s) (ht : FUNCTOR2.isTransformation F1 F2 t) :
    FUNCTOR2.isTransformation
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G2 F2 hF2feas)
      (horizComp hAne hBne hCne F1 F2 G1 G2 hF1feas hF2feas s t) :=
  FUNCTOR2.transComp_isTransformation hCne hCtr
    (whiskerLeft_isTransformation hAne hBne hCne hF1feas hF1cov hF2feas hF2cov hG1feas hG1cov ht)
    (whiskerRight_isTransformation hAne hBne hCne hF2feas hF2cov hs)

/-- `FUNCTOR3:22` (`Th22`) — for a natural transformation `q : G1 => G2`,
`q (#) p = (G2 * p) `*` (q * F1)`. -/
theorem th22 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hCtr : ALTCAT_1.isTransitive C.toAltGraph)
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G1 G2 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hF2feas : FUNCTOR0.isFeasible F2.toBimapStr) (hF2cov : FUNCTOR0.isCovariant F2.toBimapStr)
    (hG1feas : FUNCTOR0.isFeasible G1.toBimapStr) (hG1cov : FUNCTOR0.isCovariant G1.toBimapStr)
    (hG2feas : FUNCTOR0.isFeasible G2.toBimapStr) (hG2cov : FUNCTOR0.isCovariant G2.toBimapStr)
    {p q : TarskiSet.{u}}
    (hp : FUNCTOR2.isTransformation F1 F2 p)
    (hq : FUNCTOR2.isNaturalTransformation G1 G2 q) :
    horizComp hAne hBne hCne F1 F2 G1 G2 hF1feas hF2feas q p =
      FUNCTOR2.transComp
        (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas)
        (FUNCTOR0.compFunctor hAne hBne hCne G2 F1 hF1feas)
        (FUNCTOR0.compFunctor hAne hBne hCne G2 F2 hF2feas)
        (whiskerLeft F1 F2 G2 p) (whiskerRight F1 q) := by
  have h1 := horizComp_isTransformation hAne hBne hCne hCtr hF1feas hF1cov hF2feas hF2cov hG1feas hG1cov hq.1 hp
  have h2 := FUNCTOR2.transComp_isTransformation hCne hCtr
    (whiskerRight_isTransformation hAne hBne hCne hF1feas hF1cov hq.1)
    (whiskerLeft_isTransformation hAne hBne hCne hF1feas hF1cov hF2feas hF2cov hG2feas hG2cov hp)
  refine FUNCTOR2.th3 h1 h2 fun a ha => ?_
  have hF1ref := FUNCTOR0.Covariant_isReflexive hBne F1.toBimapStr hF1cov
  have hF2ref := FUNCTOR0.Covariant_isReflexive hBne F2.toBimapStr hF2cov
  unfold horizComp
  rw [FUNCTOR2.def5 _ _ _ _ _ ha, FUNCTOR2.def5 _ _ _ _ _ ha,
      th12 F2 q ha, th11 F1 F2 G1 p ha, th11 F1 F2 G2 p ha, th12 F1 q ha,
      FUNCTOR0.th33 hAne hBne hCne G1 F1 hF1feas hF1ref ha,
      FUNCTOR0.th33 hAne hBne hCne G1 F2 hF2feas hF2ref ha,
      FUNCTOR0.th33 hAne hBne hCne G2 F1 hF1feas hF1ref ha,
      FUNCTOR0.th33 hAne hBne hCne G2 F2 hF2feas hF2ref ha]
  exact hq.2 _ _ (FUNCTOR0.objMap_mem hBne F1.toBimapStr ha)
    (FUNCTOR0.objMap_mem hBne F2.toBimapStr ha) _ (hp.2 a ha)

/-- `FUNCTOR3:23` (unlabeled `Th23`) — `(idt id B) (#) p = p`. -/
theorem th23 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hBtr : ALTCAT_1.isTransitive B.toAltGraph) (hBu : ALTCAT_1.isWithUnits B)
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hF2feas : FUNCTOR0.isFeasible F2.toBimapStr) (hF2cov : FUNCTOR0.isCovariant F2.toBimapStr)
    {p : TarskiSet.{u}} (hp : FUNCTOR2.isTransformation F1 F2 p) :
    horizComp hAne hBne hBne F1 F2 (FUNCTOR0.idFunctor B.toAltGraph) (FUNCTOR0.idFunctor B.toAltGraph)
      hF1feas hF2feas (FUNCTOR2.idt (FUNCTOR0.idFunctor B.toAltGraph)) p = p := by
  unfold horizComp
  rw [th18 hAne hBne hBne (FUNCTOR0.idFunctor B.toAltGraph) hF2feas hF2cov,
      th20 hp hBne]
  have hp' : FUNCTOR2.isTransformation
      (FUNCTOR0.compFunctor hAne hBne hBne (FUNCTOR0.idFunctor B.toAltGraph) F1 hF1feas)
      (FUNCTOR0.compFunctor hAne hBne hBne (FUNCTOR0.idFunctor B.toAltGraph) F2 hF2feas) p := by
    have h1 := th20 hp hBne
    have h2 := whiskerLeft_isTransformation hAne hBne hBne hF1feas hF1cov hF2feas hF2cov
      (FUNCTOR0.idFunctor_feasible_Covariant B.toAltGraph).1
      (FUNCTOR0.idFunctor_feasible_Covariant B.toAltGraph).2 hp
    rwa [h1] at h2
  exact (FUNCTOR2.th5 hBne hBtr hBu hp').1

/-- `FUNCTOR3:24` (unlabeled `Th24`) — `q (#) (idt id B) = q`. -/
theorem th24 {B C : ALTCAT_1.AltCatStr.{u}}
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hCtr : ALTCAT_1.isTransitive C.toAltGraph) (hCu : ALTCAT_1.isWithUnits C)
    {G1 G2 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hG1id : FUNCTOR0.isIdPreserving G1)
    {q : TarskiSet.{u}} (hq : FUNCTOR2.isTransformation G1 G2 q) :
    horizComp hBne hBne hCne (FUNCTOR0.idFunctor B.toAltGraph) (FUNCTOR0.idFunctor B.toAltGraph)
      G1 G2
      (FUNCTOR0.idFunctor_feasible_Covariant B.toAltGraph).1
      (FUNCTOR0.idFunctor_feasible_Covariant B.toAltGraph).1
      q (FUNCTOR2.idt (FUNCTOR0.idFunctor B.toAltGraph)) = q := by
  have hid := FUNCTOR0.idFunctor_feasible_Covariant B.toAltGraph
  unfold horizComp
  rw [th19 hBne hBne hCne hid.1 hid.2 hG1id, th21 hq]
  have hq' : FUNCTOR2.isTransformation
      (FUNCTOR0.compFunctor hBne hBne hCne G1 (FUNCTOR0.idFunctor B.toAltGraph) hid.1)
      (FUNCTOR0.compFunctor hBne hBne hCne G2 (FUNCTOR0.idFunctor B.toAltGraph) hid.1) q := by
    have h1 := th21 hq
    have h2 := whiskerRight_isTransformation hBne hBne hCne hid.1 hid.2 hq
    rwa [h1] at h2
  exact (FUNCTOR2.th5 hCne hCtr hCu hq').2

/-- `FUNCTOR3:25` (unlabeled `Th25`) — `G1 * p = (idt G1) (#) p`. -/
theorem th25 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hCtr : ALTCAT_1.isTransitive C.toAltGraph) (hCu : ALTCAT_1.isWithUnits C)
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G1 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hF2feas : FUNCTOR0.isFeasible F2.toBimapStr) (hF2cov : FUNCTOR0.isCovariant F2.toBimapStr)
    (hG1feas : FUNCTOR0.isFeasible G1.toBimapStr) (hG1cov : FUNCTOR0.isCovariant G1.toBimapStr)
    {p : TarskiSet.{u}} (hp : FUNCTOR2.isTransformation F1 F2 p) :
    whiskerLeft F1 F2 G1 p =
      horizComp hAne hBne hCne F1 F2 G1 G1 hF1feas hF2feas (FUNCTOR2.idt G1) p := by
  unfold horizComp
  rw [th18 hAne hBne hCne G1 hF2feas hF2cov]
  exact ((FUNCTOR2.th5 hCne hCtr hCu
    (whiskerLeft_isTransformation hAne hBne hCne hF1feas hF1cov hF2feas hF2cov hG1feas hG1cov hp)).1).symm

/-- `FUNCTOR3:26` (unlabeled `Th26`) — `q * F1 = q (#) idt F1`. -/
theorem th26 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hCtr : ALTCAT_1.isTransitive C.toAltGraph) (hCu : ALTCAT_1.isWithUnits C)
    {F1 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G1 G2 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hG1id : FUNCTOR0.isIdPreserving G1)
    {q : TarskiSet.{u}} (hq : FUNCTOR2.isTransformation G1 G2 q) :
    whiskerRight F1 q =
      horizComp hAne hBne hCne F1 F1 G1 G2 hF1feas hF1feas q (FUNCTOR2.idt F1) := by
  unfold horizComp
  rw [th19 hAne hBne hCne hF1feas hF1cov hG1id]
  exact ((FUNCTOR2.th5 hCne hCtr hCu
    (whiskerRight_isTransformation hAne hBne hCne hF1feas hF1cov hq)).2).symm

/-- `FUNCTOR3:27` (unlabeled `Th27`) — associativity of horizontal composition:
`(u (#) s) (#) t = u (#) (s (#) t)`. -/
theorem th27 {A B C D : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hDne : D.carrier ≠ (∅ : TarskiSet.{u}))
    (hCtr : ALTCAT_1.isTransitive C.toAltGraph)
    (hDcat : ALTCAT_3.isCategory D)
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G1 G2 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    {H1 H2 : FUNCTOR0.FunctorStr C.toAltGraph D.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hF2feas : FUNCTOR0.isFeasible F2.toBimapStr) (hF2cov : FUNCTOR0.isCovariant F2.toBimapStr)
    (hG1feas : FUNCTOR0.isFeasible G1.toBimapStr) (hG1cov : FUNCTOR0.isCovariant G1.toBimapStr)
    (hG2feas : FUNCTOR0.isFeasible G2.toBimapStr) (hG2cov : FUNCTOR0.isCovariant G2.toBimapStr)
    (hH1feas : FUNCTOR0.isFeasible H1.toBimapStr) (hH1cov : FUNCTOR0.isCovariant H1.toBimapStr)
    (hH1cp : FUNCTOR0.isCompPreserving H1)
    {t s u : TarskiSet.{u}}
    (ht : FUNCTOR2.isTransformation F1 F2 t)
    (hs : FUNCTOR2.isTransformation G1 G2 s)
    (hu : FUNCTOR2.isTransformation H1 H2 u) :
    horizComp hAne hBne hDne F1 F2
      (FUNCTOR0.compFunctor hBne hCne hDne H1 G1 hG1feas)
      (FUNCTOR0.compFunctor hBne hCne hDne H2 G2 hG2feas)
      hF1feas hF2feas
      (horizComp hBne hCne hDne G1 G2 H1 H2 hG1feas hG2feas u s) t =
    horizComp hAne hCne hDne
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G2 F2 hF2feas)
      H1 H2
      (FUNCTOR0.compFunctor_feasible hAne hBne hCne G1 F1 hF1feas hG1feas)
      (FUNCTOR0.compFunctor_feasible hAne hBne hCne G2 F2 hF2feas hG2feas)
      u (horizComp hAne hBne hCne F1 F2 G1 G2 hF1feas hF2feas s t) := by
  have h1 := horizComp_isTransformation hAne hBne hDne hDcat.1
    hF1feas hF1cov hF2feas hF2cov
    (FUNCTOR0.compFunctor_feasible hBne hCne hDne H1 G1 hG1feas hH1feas)
    (FUNCTOR0.compFunctor_Cov_Cov hBne hCne hDne H1 G1 hG1feas hG1cov hH1cov)
    (horizComp_isTransformation hBne hCne hDne hDcat.1 hG1feas hG1cov hG2feas hG2cov hH1feas hH1cov hu hs) ht
  have h2 := horizComp_isTransformation hAne hCne hDne hDcat.1
    (FUNCTOR0.compFunctor_feasible hAne hBne hCne G1 F1 hF1feas hG1feas)
    (FUNCTOR0.compFunctor_Cov_Cov hAne hBne hCne G1 F1 hF1feas hF1cov hG1cov)
    (FUNCTOR0.compFunctor_feasible hAne hBne hCne G2 F2 hF2feas hG2feas)
    (FUNCTOR0.compFunctor_Cov_Cov hAne hBne hCne G2 F2 hF2feas hF2cov hG2cov)
    hH1feas hH1cov hu
    (horizComp_isTransformation hAne hBne hCne hCtr hF1feas hF1cov hF2feas hF2cov hG1feas hG1cov hs ht)
  refine PBOOLE.th3 h1.1 h2.1 fun a ha => ?_
  have hF1ref := FUNCTOR0.Covariant_isReflexive hBne F1.toBimapStr hF1cov
  have hF2ref := FUNCTOR0.Covariant_isReflexive hBne F2.toBimapStr hF2cov
  have hG1ref := FUNCTOR0.Covariant_isReflexive hCne G1.toBimapStr hG1cov
  have hG2ref := FUNCTOR0.Covariant_isReflexive hCne G2.toBimapStr hG2cov
  have hGF1ref := FUNCTOR0.Covariant_isReflexive hCne (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas).toBimapStr
    (FUNCTOR0.compFunctor_Cov_Cov hAne hBne hCne G1 F1 hF1feas hF1cov hG1cov)
  have hGF2ref := FUNCTOR0.Covariant_isReflexive hCne (FUNCTOR0.compFunctor hAne hBne hCne G2 F2 hF2feas).toBimapStr
    (FUNCTOR0.compFunctor_Cov_Cov hAne hBne hCne G2 F2 hF2feas hF2cov hG2cov)
  have hF1a := FUNCTOR0.objMap_mem hBne F1.toBimapStr ha
  have hF2a := FUNCTOR0.objMap_mem hBne F2.toBimapStr ha
  have hG1F1a := FUNCTOR0.objMap_mem hCne G1.toBimapStr hF1a
  have hG1F2a := FUNCTOR0.objMap_mem hCne G1.toBimapStr hF2a
  have hG2F2a := FUNCTOR0.objMap_mem hCne G2.toBimapStr hF2a
  have hH1G1F1a := FUNCTOR0.objMap_mem hDne H1.toBimapStr hG1F1a
  have hH1G1F2a := FUNCTOR0.objMap_mem hDne H1.toBimapStr hG1F2a
  have hH1G2F2a := FUNCTOR0.objMap_mem hDne H1.toBimapStr hG2F2a
  have hH2G2F2a := FUNCTOR0.objMap_mem hDne H2.toBimapStr hG2F2a
  change FUNCTOR2.app _ a = FUNCTOR2.app _ a
  unfold horizComp
  rw [FUNCTOR2.def5 _ _ _ _ _ ha, FUNCTOR2.def5 _ _ _ _ _ ha,
      th12 F2 _ ha, FUNCTOR2.def5 _ _ _ _ _ hF2a,
      th12 G2 u hF2a, th11 G1 G2 H1 s hF2a, th11 F1 F2 _ t ha,
      th12 _ u ha, th11 _ _ H1 _ ha, FUNCTOR2.def5 _ _ _ _ _ ha,
      th12 F2 s ha, th11 F1 F2 G1 t ha]
  rw [FUNCTOR0.th33 hAne hBne hDne _ F1 hF1feas hF1ref ha,
      FUNCTOR0.th33 hAne hBne hDne _ F2 hF2feas hF2ref ha,
      FUNCTOR0.th33 hAne hBne hDne _ F2 hF2feas hF2ref ha,
      FUNCTOR0.th33 hBne hCne hDne H1 G1 hG1feas hG1ref hF1a,
      FUNCTOR0.th33 hBne hCne hDne H1 G1 hG1feas hG1ref hF2a,
      FUNCTOR0.th33 hBne hCne hDne H1 G2 hG2feas hG2ref hF2a,
      FUNCTOR0.th33 hBne hCne hDne H2 G2 hG2feas hG2ref hF2a,
      FUNCTOR0.th33 hAne hCne hDne H1 _ _ hGF1ref ha,
      FUNCTOR0.th33 hAne hCne hDne H1 _ _ hGF2ref ha,
      FUNCTOR0.th33 hAne hCne hDne H2 _ _ hGF2ref ha,
      FUNCTOR0.th33 hAne hBne hCne G1 F1 hF1feas hF1ref ha,
      FUNCTOR0.th33 hAne hBne hCne G1 F2 hF2feas hF2ref ha,
      FUNCTOR0.th33 hAne hBne hCne G2 F2 hF2feas hF2ref ha]
  rw [th6 hBne hCne hDne hG1feas hG1cov hH1feas hF1a hF2a (FUNCTOR2.app_mem ht ha)]
  have hG1ta : FUNCTOR0.morphMap G1 (FUNCTOR0.objMap F1.toBimapStr a) (FUNCTOR0.objMap F2.toBimapStr a)
      (FUNCTOR2.app t a) ∈ ALTCAT_1.homSet C.toAltGraph _ _ :=
    FUNCTOR0.morphMap_cov_mem hBne hCne G1 hG1cov hF1a hF2a
      (hom_cov_ne hBne hCne G1.toBimapStr hG1feas hG1cov hF1a hF2a (ALTCAT_1.mem_nonempty (ht.2 a ha)))
      (ht.2 a ha)
  have hsF2a : FUNCTOR2.app s (FUNCTOR0.objMap F2.toBimapStr a) ∈ ALTCAT_1.homSet C.toAltGraph _ _ :=
    hs.2 _ hF2a
  rw [(FUNCTOR0.def23 hCne hDne H1 hH1cov hH1feas).mp hH1cp _ _ _ _ _ hG1F1a hG1F2a hG2F2a hG1ta hsF2a]
  have hH1G1ta : FUNCTOR0.morphMap H1 _ _ (FUNCTOR0.morphMap G1 _ _ (FUNCTOR2.app t a)) ∈
      ALTCAT_1.homSet D.toAltGraph _ _ :=
    FUNCTOR0.morphMap_cov_mem hCne hDne H1 hH1cov hG1F1a hG1F2a
      (hom_cov_ne hCne hDne H1.toBimapStr hH1feas hH1cov hG1F1a hG1F2a (ALTCAT_1.mem_nonempty hG1ta)) hG1ta
  have hH1sF2a : FUNCTOR0.morphMap H1 _ _ (FUNCTOR2.app s (FUNCTOR0.objMap F2.toBimapStr a)) ∈
      ALTCAT_1.homSet D.toAltGraph _ _ :=
    FUNCTOR0.morphMap_cov_mem hCne hDne H1 hH1cov hG1F2a hG2F2a
      (hom_cov_ne hCne hDne H1.toBimapStr hH1feas hH1cov hG1F2a hG2F2a (ALTCAT_1.mem_nonempty hsF2a)) hsF2a
  have huG2F2a : FUNCTOR2.app u (FUNCTOR0.objMap G2.toBimapStr (FUNCTOR0.objMap F2.toBimapStr a)) ∈
      ALTCAT_1.homSet D.toAltGraph _ _ :=
    hu.2 _ hG2F2a
  exact (ALTCAT_1.comp_assoc hDcat.2.1 hDcat.1 hH1G1F1a hH1G1F2a hH1G2F2a hH2G2F2a
    hH1G1ta hH1sF2a huG2F2a).symm

/-- `FUNCTOR3:Lm2` — horizontal composition of natural transformations is a natural
transformation, and `G1 * F1 is_naturally_transformable_to G2 * F2`. -/
theorem lm2 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hBtr : ALTCAT_1.isTransitive B.toAltGraph)
    (hCcat : ALTCAT_3.isCategory C)
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G1 G2 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hF2feas : FUNCTOR0.isFeasible F2.toBimapStr) (hF2cov : FUNCTOR0.isCovariant F2.toBimapStr)
    (hG1feas : FUNCTOR0.isFeasible G1.toBimapStr) (hG1cov : FUNCTOR0.isCovariant G1.toBimapStr)
    (hG1cp : FUNCTOR0.isCompPreserving G1)
    (hG2feas : FUNCTOR0.isFeasible G2.toBimapStr) (hG2cov : FUNCTOR0.isCovariant G2.toBimapStr)
    (hG2cp : FUNCTOR0.isCompPreserving G2)
    {t s : TarskiSet.{u}}
    (ht : FUNCTOR2.isNaturalTransformation F1 F2 t)
    (hs : FUNCTOR2.isNaturalTransformation G1 G2 s) :
    FUNCTOR2.isNaturallyTransformableTo
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G2 F2 hF2feas) ∧
    FUNCTOR2.isNaturalTransformation
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G2 F2 hF2feas)
      (horizComp hAne hBne hCne F1 F2 G1 G2 hF1feas hF2feas s t) := by
  have hk_tr := horizComp_isTransformation hAne hBne hCne hCcat.1
    hF1feas hF1cov hF2feas hF2cov hG1feas hG1cov hs.1 ht.1
  have hk_nat : FUNCTOR2.isNatural
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G2 F2 hF2feas)
      (horizComp hAne hBne hCne F1 F2 G1 G2 hF1feas hF2feas s t) := by
    intro a b ha hb f hf
    have hF1ref := FUNCTOR0.Covariant_isReflexive hBne F1.toBimapStr hF1cov
    have hF2ref := FUNCTOR0.Covariant_isReflexive hBne F2.toBimapStr hF2cov
    have hF1a := FUNCTOR0.objMap_mem hBne F1.toBimapStr ha
    have hF1b := FUNCTOR0.objMap_mem hBne F1.toBimapStr hb
    have hF2a := FUNCTOR0.objMap_mem hBne F2.toBimapStr ha
    have hF2b := FUNCTOR0.objMap_mem hBne F2.toBimapStr hb
    have hG1F1a := FUNCTOR0.objMap_mem hCne G1.toBimapStr hF1a
    have hG1F1b := FUNCTOR0.objMap_mem hCne G1.toBimapStr hF1b
    have hG1F2b := FUNCTOR0.objMap_mem hCne G1.toBimapStr hF2b
    have hG2F1a := FUNCTOR0.objMap_mem hCne G2.toBimapStr hF1a
    have hG2F2a := FUNCTOR0.objMap_mem hCne G2.toBimapStr hF2a
    have hG2F2b := FUNCTOR0.objMap_mem hCne G2.toBimapStr hF2b
    have hF1f : FUNCTOR0.morphMap F1 a b f ∈ ALTCAT_1.homSet B.toAltGraph _ _ :=
      FUNCTOR0.morphMap_cov_mem hAne hBne F1 hF1cov ha hb
        (hom_cov_ne hAne hBne F1.toBimapStr hF1feas hF1cov ha hb (ALTCAT_1.mem_nonempty hf)) hf
    have hF2f : FUNCTOR0.morphMap F2 a b f ∈ ALTCAT_1.homSet B.toAltGraph _ _ :=
      FUNCTOR0.morphMap_cov_mem hAne hBne F2 hF2cov ha hb
        (hom_cov_ne hAne hBne F2.toBimapStr hF2feas hF2cov ha hb (ALTCAT_1.mem_nonempty hf)) hf
    have hta := FUNCTOR2.app_mem ht.1 ha
    have htb := FUNCTOR2.app_mem ht.1 hb
    have hG1F1f : FUNCTOR0.morphMap G1 _ _ (FUNCTOR0.morphMap F1 a b f) ∈ ALTCAT_1.homSet C.toAltGraph _ _ :=
      FUNCTOR0.morphMap_cov_mem hBne hCne G1 hG1cov hF1a hF1b
        (hom_cov_ne hBne hCne G1.toBimapStr hG1feas hG1cov hF1a hF1b (ALTCAT_1.mem_nonempty hF1f)) hF1f
    have hG1tb : FUNCTOR0.morphMap G1 _ _ (FUNCTOR2.app t b) ∈ ALTCAT_1.homSet C.toAltGraph _ _ :=
      FUNCTOR0.morphMap_cov_mem hBne hCne G1 hG1cov hF1b hF2b
        (hom_cov_ne hBne hCne G1.toBimapStr hG1feas hG1cov hF1b hF2b (ALTCAT_1.mem_nonempty htb)) htb
    have hG2F2f : FUNCTOR0.morphMap G2 _ _ (FUNCTOR0.morphMap F2 a b f) ∈ ALTCAT_1.homSet C.toAltGraph _ _ :=
      FUNCTOR0.morphMap_cov_mem hBne hCne G2 hG2cov hF2a hF2b
        (hom_cov_ne hBne hCne G2.toBimapStr hG2feas hG2cov hF2a hF2b (ALTCAT_1.mem_nonempty hF2f)) hF2f
    have hG2ta : FUNCTOR0.morphMap G2 _ _ (FUNCTOR2.app t a) ∈ ALTCAT_1.homSet C.toAltGraph _ _ :=
      FUNCTOR0.morphMap_cov_mem hBne hCne G2 hG2cov hF1a hF2a
        (hom_cov_ne hBne hCne G2.toBimapStr hG2feas hG2cov hF1a hF2a (ALTCAT_1.mem_nonempty hta)) hta
    have hsF1a := hs.1.2 _ hF1a
    have hsF2b := hs.1.2 _ hF2b
    unfold horizComp
    rw [FUNCTOR2.def5 _ _ _ _ _ hb, FUNCTOR2.def5 _ _ _ _ _ ha,
        th12 F2 s hb, th11 F1 F2 G1 t hb, th12 F2 s ha, th11 F1 F2 G1 t ha,
        th6 hAne hBne hCne hF1feas hF1cov hG1feas ha hb hf,
        th6 hAne hBne hCne hF2feas hF2cov hG2feas ha hb hf,
        FUNCTOR0.th33 hAne hBne hCne G1 F1 hF1feas hF1ref ha,
        FUNCTOR0.th33 hAne hBne hCne G1 F1 hF1feas hF1ref hb,
        FUNCTOR0.th33 hAne hBne hCne G1 F2 hF2feas hF2ref ha,
        FUNCTOR0.th33 hAne hBne hCne G1 F2 hF2feas hF2ref hb,
        FUNCTOR0.th33 hAne hBne hCne G2 F2 hF2feas hF2ref ha,
        FUNCTOR0.th33 hAne hBne hCne G2 F2 hF2feas hF2ref hb]
    calc
      ALTCAT_1.comp C _ _ _
          (ALTCAT_1.comp C _ _ _ (FUNCTOR2.app s (FUNCTOR0.objMap F2.toBimapStr b))
            (FUNCTOR0.morphMap G1 _ _ (FUNCTOR2.app t b)))
          (FUNCTOR0.morphMap G1 _ _ (FUNCTOR0.morphMap F1 a b f))
        = ALTCAT_1.comp C _ _ _ (FUNCTOR2.app s (FUNCTOR0.objMap F2.toBimapStr b))
            (ALTCAT_1.comp C _ _ _ (FUNCTOR0.morphMap G1 _ _ (FUNCTOR2.app t b))
              (FUNCTOR0.morphMap G1 _ _ (FUNCTOR0.morphMap F1 a b f))) :=
          (ALTCAT_1.comp_assoc hCcat.2.1 hCcat.1 hG1F1a hG1F1b hG1F2b hG2F2b hG1F1f hG1tb hsF2b).symm
      _ = ALTCAT_1.comp C _ _ _ (FUNCTOR2.app s (FUNCTOR0.objMap F2.toBimapStr b))
            (FUNCTOR0.morphMap G1 _ _ (ALTCAT_1.comp B _ _ _ (FUNCTOR2.app t b) (FUNCTOR0.morphMap F1 a b f))) := by
          rw [← (FUNCTOR0.def23 hBne hCne G1 hG1cov hG1feas).mp hG1cp _ _ _ _ _ hF1a hF1b hF2b hF1f htb]
      _ = ALTCAT_1.comp C _ _ _
            (FUNCTOR0.morphMap G2 _ _ (ALTCAT_1.comp B _ _ _ (FUNCTOR2.app t b) (FUNCTOR0.morphMap F1 a b f)))
            (FUNCTOR2.app s (FUNCTOR0.objMap F1.toBimapStr a)) :=
          hs.2 _ _ hF1a hF2b _ (comp_mem_tr hBtr hF1a hF1b hF2b htb hF1f)
      _ = ALTCAT_1.comp C _ _ _
            (FUNCTOR0.morphMap G2 _ _ (ALTCAT_1.comp B _ _ _ (FUNCTOR0.morphMap F2 a b f) (FUNCTOR2.app t a)))
            (FUNCTOR2.app s (FUNCTOR0.objMap F1.toBimapStr a)) := by
          rw [ht.2 a b ha hb f hf]
      _ = ALTCAT_1.comp C _ _ _
            (ALTCAT_1.comp C _ _ _ (FUNCTOR0.morphMap G2 _ _ (FUNCTOR0.morphMap F2 a b f))
              (FUNCTOR0.morphMap G2 _ _ (FUNCTOR2.app t a)))
            (FUNCTOR2.app s (FUNCTOR0.objMap F1.toBimapStr a)) := by
          rw [(FUNCTOR0.def23 hBne hCne G2 hG2cov hG2feas).mp hG2cp _ _ _ _ _ hF1a hF2a hF2b hta hF2f]
      _ = ALTCAT_1.comp C _ _ _
            (FUNCTOR0.morphMap G2 _ _ (FUNCTOR0.morphMap F2 a b f))
            (ALTCAT_1.comp C _ _ _ (FUNCTOR0.morphMap G2 _ _ (FUNCTOR2.app t a))
              (FUNCTOR2.app s (FUNCTOR0.objMap F1.toBimapStr a))) :=
          (ALTCAT_1.comp_assoc hCcat.2.1 hCcat.1 hG1F1a hG2F1a hG2F2a hG2F2b hsF1a hG2ta hG2F2f).symm
      _ = ALTCAT_1.comp C _ _ _
            (FUNCTOR0.morphMap G2 _ _ (FUNCTOR0.morphMap F2 a b f))
            (ALTCAT_1.comp C _ _ _ (FUNCTOR2.app s (FUNCTOR0.objMap F2.toBimapStr a))
              (FUNCTOR0.morphMap G1 _ _ (FUNCTOR2.app t a))) := by
          rw [← hs.2 _ _ hF1a hF2a _ hta]
  have htr : FUNCTOR2.isTransformableTo
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G2 F2 hF2feas) :=
    fun a ha => ALTCAT_1.mem_nonempty (hk_tr.2 a ha)
  exact ⟨⟨htr, _, hk_tr, hk_nat⟩, hk_tr, hk_nat⟩

/-- `FUNCTOR3:28` (`Th28`) — `G1 * t` is a natural transformation of `G1 * F1, G1 * F2`. -/
theorem th28 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G1 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hF2feas : FUNCTOR0.isFeasible F2.toBimapStr) (hF2cov : FUNCTOR0.isCovariant F2.toBimapStr)
    (hG1feas : FUNCTOR0.isFeasible G1.toBimapStr) (hG1cov : FUNCTOR0.isCovariant G1.toBimapStr)
    (hG1cp : FUNCTOR0.isCompPreserving G1)
    {t : TarskiSet.{u}} (ht : FUNCTOR2.isNaturalTransformation F1 F2 t) :
    FUNCTOR2.isNaturalTransformation
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F2 hF2feas)
      (whiskerLeft F1 F2 G1 t) := by
  refine ⟨whiskerLeft_isTransformation hAne hBne hCne hF1feas hF1cov hF2feas hF2cov hG1feas hG1cov ht.1,
    fun a b ha hb f hf => ?_⟩
  have hF1ref := FUNCTOR0.Covariant_isReflexive hBne F1.toBimapStr hF1cov
  have hF2ref := FUNCTOR0.Covariant_isReflexive hBne F2.toBimapStr hF2cov
  have hF1a := FUNCTOR0.objMap_mem hBne F1.toBimapStr ha
  have hF1b := FUNCTOR0.objMap_mem hBne F1.toBimapStr hb
  have hF2a := FUNCTOR0.objMap_mem hBne F2.toBimapStr ha
  have hF2b := FUNCTOR0.objMap_mem hBne F2.toBimapStr hb
  have hF1f : FUNCTOR0.morphMap F1 a b f ∈ ALTCAT_1.homSet B.toAltGraph _ _ :=
    FUNCTOR0.morphMap_cov_mem hAne hBne F1 hF1cov ha hb
      (hom_cov_ne hAne hBne F1.toBimapStr hF1feas hF1cov ha hb (ALTCAT_1.mem_nonempty hf)) hf
  have hF2f : FUNCTOR0.morphMap F2 a b f ∈ ALTCAT_1.homSet B.toAltGraph _ _ :=
    FUNCTOR0.morphMap_cov_mem hAne hBne F2 hF2cov ha hb
      (hom_cov_ne hAne hBne F2.toBimapStr hF2feas hF2cov ha hb (ALTCAT_1.mem_nonempty hf)) hf
  rw [th11 F1 F2 G1 t hb, th11 F1 F2 G1 t ha,
      th6 hAne hBne hCne hF1feas hF1cov hG1feas ha hb hf,
      th6 hAne hBne hCne hF2feas hF2cov hG1feas ha hb hf,
      FUNCTOR0.th33 hAne hBne hCne G1 F1 hF1feas hF1ref ha,
      FUNCTOR0.th33 hAne hBne hCne G1 F1 hF1feas hF1ref hb,
      FUNCTOR0.th33 hAne hBne hCne G1 F2 hF2feas hF2ref ha,
      FUNCTOR0.th33 hAne hBne hCne G1 F2 hF2feas hF2ref hb,
      ← (FUNCTOR0.def23 hBne hCne G1 hG1cov hG1feas).mp hG1cp _ _ _ _ _ hF1a hF1b hF2b hF1f (FUNCTOR2.app_mem ht.1 hb),
      ht.2 a b ha hb f hf,
      (FUNCTOR0.def23 hBne hCne G1 hG1cov hG1feas).mp hG1cp _ _ _ _ _ hF1a hF2a hF2b (FUNCTOR2.app_mem ht.1 ha) hF2f]

/-- `FUNCTOR3:29` (`Th29`) — `s * F1` is a natural transformation of `G1 * F1, G2 * F1`. -/
theorem th29 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    {F1 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G1 G2 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hG1feas : FUNCTOR0.isFeasible G1.toBimapStr)
    (hG2feas : FUNCTOR0.isFeasible G2.toBimapStr)
    {s : TarskiSet.{u}} (hs : FUNCTOR2.isNaturalTransformation G1 G2 s) :
    FUNCTOR2.isNaturalTransformation
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G2 F1 hF1feas)
      (whiskerRight F1 s) := by
  refine ⟨whiskerRight_isTransformation hAne hBne hCne hF1feas hF1cov hs.1,
    fun a b ha hb f hf => ?_⟩
  have hF1ref := FUNCTOR0.Covariant_isReflexive hBne F1.toBimapStr hF1cov
  have hF1a := FUNCTOR0.objMap_mem hBne F1.toBimapStr ha
  have hF1b := FUNCTOR0.objMap_mem hBne F1.toBimapStr hb
  have hF1f : FUNCTOR0.morphMap F1 a b f ∈ ALTCAT_1.homSet B.toAltGraph _ _ :=
    FUNCTOR0.morphMap_cov_mem hAne hBne F1 hF1cov ha hb
      (hom_cov_ne hAne hBne F1.toBimapStr hF1feas hF1cov ha hb (ALTCAT_1.mem_nonempty hf)) hf
  rw [th12 F1 s hb, th12 F1 s ha,
      th6 hAne hBne hCne hF1feas hF1cov hG1feas ha hb hf,
      th6 hAne hBne hCne hF1feas hF1cov hG2feas ha hb hf,
      FUNCTOR0.th33 hAne hBne hCne G1 F1 hF1feas hF1ref ha,
      FUNCTOR0.th33 hAne hBne hCne G1 F1 hF1feas hF1ref hb,
      FUNCTOR0.th33 hAne hBne hCne G2 F1 hF1feas hF1ref ha,
      FUNCTOR0.th33 hAne hBne hCne G2 F1 hF1feas hF1ref hb]
  exact hs.2 _ _ hF1a hF1b _ hF1f

/-- `FUNCTOR3:30` (unlabeled `Th30`) — horizontal composition of natural transformations is
a natural transformation. -/
theorem th30 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hBtr : ALTCAT_1.isTransitive B.toAltGraph)
    (hCcat : ALTCAT_3.isCategory C)
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G1 G2 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hF2feas : FUNCTOR0.isFeasible F2.toBimapStr) (hF2cov : FUNCTOR0.isCovariant F2.toBimapStr)
    (hG1feas : FUNCTOR0.isFeasible G1.toBimapStr) (hG1cov : FUNCTOR0.isCovariant G1.toBimapStr)
    (hG1cp : FUNCTOR0.isCompPreserving G1)
    (hG2feas : FUNCTOR0.isFeasible G2.toBimapStr) (hG2cov : FUNCTOR0.isCovariant G2.toBimapStr)
    (hG2cp : FUNCTOR0.isCompPreserving G2)
    {t s : TarskiSet.{u}}
    (ht : FUNCTOR2.isNaturalTransformation F1 F2 t)
    (hs : FUNCTOR2.isNaturalTransformation G1 G2 s) :
    FUNCTOR2.isNaturallyTransformableTo
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G2 F2 hF2feas) ∧
    FUNCTOR2.isNaturalTransformation
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G2 F2 hF2feas)
      (horizComp hAne hBne hCne F1 F2 G1 G2 hF1feas hF2feas s t) :=
  lm2 hAne hBne hCne hBtr hCcat hF1feas hF1cov hF2feas hF2cov hG1feas hG1cov hG1cp hG2feas hG2cov hG2cp ht hs

/-- `FUNCTOR3:31` (unlabeled `Th31`) — interchange law:
`(s1 `*` s) (#) (t1 `*` t) = (s1 (#) t1) `*` (s (#) t)`. -/
theorem th31 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hBtr : ALTCAT_1.isTransitive B.toAltGraph)
    (hCcat : ALTCAT_3.isCategory C)
    {F1 F2 F3 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G1 G2 G3 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hF2feas : FUNCTOR0.isFeasible F2.toBimapStr) (hF2cov : FUNCTOR0.isCovariant F2.toBimapStr)
    (hF3feas : FUNCTOR0.isFeasible F3.toBimapStr) (hF3cov : FUNCTOR0.isCovariant F3.toBimapStr)
    (hG1feas : FUNCTOR0.isFeasible G1.toBimapStr) (hG1cov : FUNCTOR0.isCovariant G1.toBimapStr)
    (hG1cp : FUNCTOR0.isCompPreserving G1)
    (hG2feas : FUNCTOR0.isFeasible G2.toBimapStr) (hG2cov : FUNCTOR0.isCovariant G2.toBimapStr)
    {t t1 s s1 : TarskiSet.{u}}
    (ht : FUNCTOR2.isTransformation F1 F2 t) (ht1 : FUNCTOR2.isTransformation F2 F3 t1)
    (hs : FUNCTOR2.isNaturalTransformation G1 G2 s)
    (hs1 : FUNCTOR2.isNaturalTransformation G2 G3 s1) :
    horizComp hAne hBne hCne F1 F3 G1 G3 hF1feas hF3feas
      (FUNCTOR2.transComp G1 G2 G3 s1 s) (FUNCTOR2.transComp F1 F2 F3 t1 t) =
    FUNCTOR2.transComp
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G2 F2 hF2feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G3 F3 hF3feas)
      (horizComp hAne hBne hCne F2 F3 G2 G3 hF2feas hF3feas s1 t1)
      (horizComp hAne hBne hCne F1 F2 G1 G2 hF1feas hF2feas s t) := by
  have hCalt : ALTCAT_1.isAltCategory C := ⟨hCne, hCcat.1, hCcat.2.1, hCcat.2.2⟩
  have h_s1F3 := whiskerRight_isTransformation hAne hBne hCne hF3feas hF3cov hs1.1
  have h_sF3 := whiskerRight_isTransformation hAne hBne hCne hF3feas hF3cov hs.1
  have h_sF2 := whiskerRight_isTransformation hAne hBne hCne hF2feas hF2cov hs.1
  have h_G1t1 := whiskerLeft_isTransformation hAne hBne hCne hF2feas hF2cov hF3feas hF3cov hG1feas hG1cov ht1
  have h_G1t := whiskerLeft_isTransformation hAne hBne hCne hF1feas hF1cov hF2feas hF2cov hG1feas hG1cov ht
  have h_G2t1 := whiskerLeft_isTransformation hAne hBne hCne hF2feas hF2cov hF3feas hF3cov hG2feas hG2cov ht1
  unfold horizComp
  rw [th14 hAne hBne hCne hCcat.1 hF3feas hF3cov hs.1 hs1.1,
      th13 hAne hBne hCne hBtr hCcat.1 hF1feas hF1cov hF2feas hF2cov hF3feas hF3cov hG1feas hG1cov hG1cp ht ht1,
      FUNCTOR2.th6 hCalt (FUNCTOR2.transComp_isTransformation hCne hCcat.1 h_G1t h_G1t1) h_sF3 h_s1F3,
      ← FUNCTOR2.th6 hCalt h_G1t h_G1t1 h_sF3]
  have h22 : FUNCTOR2.transComp
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F2 hF2feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F3 hF3feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G2 F3 hF3feas)
      (whiskerRight F3 s) (whiskerLeft F2 F3 G1 t1) =
    FUNCTOR2.transComp
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F2 hF2feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G2 F2 hF2feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G2 F3 hF3feas)
      (whiskerLeft F2 F3 G2 t1) (whiskerRight F2 s) :=
    th22 hAne hBne hCne hCcat.1 hF2feas hF2cov hF3feas hF3cov hG1feas hG1cov hG2feas hG2cov ht1 hs
  rw [h22,
      FUNCTOR2.th6 hCalt h_G1t h_sF2 h_G2t1,
      ← FUNCTOR2.th6 hCalt (FUNCTOR2.transComp_isTransformation hCne hCcat.1 h_G1t h_sF2) h_G2t1 h_s1F3]

-- =========================================================================
-- Section 3: Natural Equivalences (Th32, Def4–Def6, Th33–Th43)
-- =========================================================================

/-- Helper: a covariant functor preserves isomorphisms. -/
private theorem functor_preserves_iso {B C : ALTCAT_1.AltCatStr.{u}}
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u})) (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hBcat : ALTCAT_3.isCategory B) (hCcat : ALTCAT_3.isCategory C)
    {G : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hGfeas : FUNCTOR0.isFeasible G.toBimapStr) (hGcov : FUNCTOR0.isCovariant G.toBimapStr)
    (hGcp : FUNCTOR0.isCompPreserving G) (hGid : FUNCTOR0.isIdPreserving G)
    {o1 o2 m : TarskiSet.{u}} (ho1 : o1 ∈ B.carrier) (ho2 : o2 ∈ B.carrier)
    (hm : m ∈ ALTCAT_1.homSet B.toAltGraph o1 o2) (hiso : ALTCAT_3.isIso B o1 o2 m) :
    ALTCAT_3.isIso C (FUNCTOR0.objMap G.toBimapStr o1) (FUNCTOR0.objMap G.toBimapStr o2)
      (FUNCTOR0.morphMap G o1 o2 m) := by
  have ⟨hret, hcor⟩ := ALTCAT_3.th5 hiso
  have hinv_mem : ALTCAT_3.inv B o1 o2 m ∈ ALTCAT_1.homSet B.toAltGraph o2 o1 :=
    (ALTCAT_3.def4 hBcat ho1 ho2 hm hret hcor).1
  have h2 := ALTCAT_3.th2 hBcat ho1 ho2 hm hret hcor
  have hGo1 := FUNCTOR0.objMap_mem hCne G.toBimapStr ho1
  have hGo2 := FUNCTOR0.objMap_mem hCne G.toBimapStr ho2
  have hGm : FUNCTOR0.morphMap G o1 o2 m ∈ ALTCAT_1.homSet C.toAltGraph _ _ :=
    FUNCTOR0.morphMap_cov_mem hBne hCne G hGcov ho1 ho2
      (hom_cov_ne hBne hCne G.toBimapStr hGfeas hGcov ho1 ho2 (ALTCAT_1.mem_nonempty hm)) hm
  have hGinv : FUNCTOR0.morphMap G o2 o1 (ALTCAT_3.inv B o1 o2 m) ∈ ALTCAT_1.homSet C.toAltGraph _ _ :=
    FUNCTOR0.morphMap_cov_mem hBne hCne G hGcov ho2 ho1
      (hom_cov_ne hBne hCne G.toBimapStr hGfeas hGcov ho2 ho1 (ALTCAT_1.mem_nonempty hinv_mem)) hinv_mem
  have hcp := (FUNCTOR0.def23 hBne hCne G hGcov hGfeas).mp hGcp
  have hL : ALTCAT_1.comp C (FUNCTOR0.objMap G.toBimapStr o1) (FUNCTOR0.objMap G.toBimapStr o2)
      (FUNCTOR0.objMap G.toBimapStr o1) (FUNCTOR0.morphMap G o2 o1 (ALTCAT_3.inv B o1 o2 m))
      (FUNCTOR0.morphMap G o1 o2 m) = ALTCAT_1.idm C (FUNCTOR0.objMap G.toBimapStr o1) := by
    rw [← hcp o1 o2 o1 m (ALTCAT_3.inv B o1 o2 m) ho1 ho2 ho1 hm hinv_mem, h2.1, hGid o1 ho1]
  have hR : ALTCAT_1.comp C (FUNCTOR0.objMap G.toBimapStr o2) (FUNCTOR0.objMap G.toBimapStr o1)
      (FUNCTOR0.objMap G.toBimapStr o2) (FUNCTOR0.morphMap G o1 o2 m)
      (FUNCTOR0.morphMap G o2 o1 (ALTCAT_3.inv B o1 o2 m)) = ALTCAT_1.idm C (FUNCTOR0.objMap G.toBimapStr o2) := by
    rw [← hcp o2 o1 o2 (ALTCAT_3.inv B o1 o2 m) m ho2 ho1 ho2 hinv_mem hm, h2.2, hGid o2 ho2]
  exact (ALTCAT_3.th6 hCcat hGo1 hGo2 hGm).mpr ⟨⟨_, hGinv, hR⟩, ⟨_, hGinv, hL⟩⟩

/-- `FUNCTOR3:32` (`Th32`) — if `t : F1 => F2` is a natural transformation whose components
`t!a` are all isomorphisms, then `F2` is naturally transformable to `F1` via the pointwise
inverse `a ↦ (t!a)"`, whose components are all isomorphisms. -/
theorem th32 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hBcat : ALTCAT_3.isCategory B)
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hF2feas : FUNCTOR0.isFeasible F2.toBimapStr) (hF2cov : FUNCTOR0.isCovariant F2.toBimapStr)
    {t : TarskiSet.{u}} (ht : FUNCTOR2.isNaturalTransformation F1 F2 t)
    (hiso : ∀ a, a ∈ A.carrier →
      ALTCAT_3.isIso B (FUNCTOR0.objMap F1.toBimapStr a) (FUNCTOR0.objMap F2.toBimapStr a)
        (FUNCTOR2.app t a)) :
    FUNCTOR2.isNaturallyTransformableTo F2 F1 ∧
    ∃ f, FUNCTOR2.isNaturalTransformation F2 F1 f ∧
      ∀ a, a ∈ A.carrier →
        FUNCT_1.apply f a = ALTCAT_3.inv B (FUNCTOR0.objMap F1.toBimapStr a)
          (FUNCTOR0.objMap F2.toBimapStr a) (FUNCTOR2.app t a) ∧
        ALTCAT_3.isIso B (FUNCTOR0.objMap F2.toBimapStr a) (FUNCTOR0.objMap F1.toBimapStr a)
          (FUNCTOR2.app f a) := by
  let f := PBOOLE.msLambda A.carrier (fun a =>
    ALTCAT_3.inv B (FUNCTOR0.objMap F1.toBimapStr a) (FUNCTOR0.objMap F2.toBimapStr a)
      (FUNCTOR2.app t a))
  have hf_tr : FUNCTOR2.isTransformation F2 F1 f := by
    refine ⟨PBOOLE.msLambda_isManySortedSet _ _, fun a ha => ?_⟩
    rw [PBOOLE.msLambda_apply _ ha]
    have ⟨hret, hcor⟩ := ALTCAT_3.th5 (hiso a ha)
    exact (ALTCAT_3.def4 hBcat (FUNCTOR0.objMap_mem hBne F1.toBimapStr ha)
      (FUNCTOR0.objMap_mem hBne F2.toBimapStr ha) (ht.1.2 a ha) hret hcor).1
  have hf_nat : FUNCTOR2.isNatural F2 F1 f := by
    intro a b ha hb m hm
    have hF1a := FUNCTOR0.objMap_mem hBne F1.toBimapStr ha
    have hF1b := FUNCTOR0.objMap_mem hBne F1.toBimapStr hb
    have hF2a := FUNCTOR0.objMap_mem hBne F2.toBimapStr ha
    have hF2b := FUNCTOR0.objMap_mem hBne F2.toBimapStr hb
    have hta := FUNCTOR2.app_mem ht.1 ha
    have htb := FUNCTOR2.app_mem ht.1 hb
    have ⟨hret_a, hcor_a⟩ := ALTCAT_3.th5 (hiso a ha)
    have ⟨hret_b, hcor_b⟩ := ALTCAT_3.th5 (hiso b hb)
    have hinv_a := ALTCAT_3.def4 hBcat hF1a hF2a hta hret_a hcor_a
    have hinv_b := ALTCAT_3.def4 hBcat hF1b hF2b htb hret_b hcor_b
    have h2a := ALTCAT_3.th2 hBcat hF1a hF2a hta hret_a hcor_a
    have h2b := ALTCAT_3.th2 hBcat hF1b hF2b htb hret_b hcor_b
    have hF1m : FUNCTOR0.morphMap F1 a b m ∈ ALTCAT_1.homSet B.toAltGraph _ _ :=
      FUNCTOR0.morphMap_cov_mem hAne hBne F1 hF1cov ha hb
        (hom_cov_ne hAne hBne F1.toBimapStr hF1feas hF1cov ha hb (ALTCAT_1.mem_nonempty hm)) hm
    have hF2m : FUNCTOR0.morphMap F2 a b m ∈ ALTCAT_1.homSet B.toAltGraph _ _ :=
      FUNCTOR0.morphMap_cov_mem hAne hBne F2 hF2cov ha hb
        (hom_cov_ne hAne hBne F2.toBimapStr hF2feas hF2cov ha hb (ALTCAT_1.mem_nonempty hm)) hm
    have h_fa : FUNCTOR2.app f a = ALTCAT_3.inv B _ _ (FUNCTOR2.app t a) := PBOOLE.msLambda_apply _ ha
    have h_fb : FUNCTOR2.app f b = ALTCAT_3.inv B _ _ (FUNCTOR2.app t b) := PBOOLE.msLambda_apply _ hb
    rw [h_fa, h_fb]
    have hnat_m := ht.2 a b ha hb m hm
    calc
      ALTCAT_1.comp B _ _ _ (ALTCAT_3.inv B _ _ (FUNCTOR2.app t b)) (FUNCTOR0.morphMap F2 a b m)
        = ALTCAT_1.comp B _ _ _
            (ALTCAT_1.comp B _ _ _ (ALTCAT_3.inv B _ _ (FUNCTOR2.app t b)) (FUNCTOR0.morphMap F2 a b m))
            (ALTCAT_1.idm B (FUNCTOR0.objMap F2.toBimapStr a)) :=
          ((ALTCAT_1.idm_spec hBcat.2.2 hF2a).2 _ hF1b
            (ALTCAT_1.mem_nonempty (comp_mem_tr hBcat.1 hF2a hF2b hF1b hinv_b.1 hF2m)) _
            (comp_mem_tr hBcat.1 hF2a hF2b hF1b hinv_b.1 hF2m)).symm
      _ = ALTCAT_1.comp B _ _ _
            (ALTCAT_1.comp B _ _ _ (ALTCAT_3.inv B _ _ (FUNCTOR2.app t b)) (FUNCTOR0.morphMap F2 a b m))
            (ALTCAT_1.comp B _ _ _ (FUNCTOR2.app t a) (ALTCAT_3.inv B _ _ (FUNCTOR2.app t a))) := by
          rw [h2a.2]
      _ = ALTCAT_1.comp B _ _ _
            (ALTCAT_1.comp B _ _ _
              (ALTCAT_1.comp B _ _ _ (ALTCAT_3.inv B _ _ (FUNCTOR2.app t b)) (FUNCTOR0.morphMap F2 a b m))
              (FUNCTOR2.app t a))
            (ALTCAT_3.inv B _ _ (FUNCTOR2.app t a)) :=
          ALTCAT_1.comp_assoc hBcat.2.1 hBcat.1 hF2a hF1a hF2a hF1b
            hinv_a.1 hta (comp_mem_tr hBcat.1 hF2a hF2b hF1b hinv_b.1 hF2m)
      _ = ALTCAT_1.comp B _ _ _
            (ALTCAT_1.comp B _ _ _ (ALTCAT_3.inv B _ _ (FUNCTOR2.app t b))
              (ALTCAT_1.comp B _ _ _ (FUNCTOR0.morphMap F2 a b m) (FUNCTOR2.app t a)))
            (ALTCAT_3.inv B _ _ (FUNCTOR2.app t a)) := by
          rw [← ALTCAT_1.comp_assoc hBcat.2.1 hBcat.1 hF1a hF2a hF2b hF1b hta hF2m hinv_b.1]
      _ = ALTCAT_1.comp B _ _ _
            (ALTCAT_1.comp B _ _ _ (ALTCAT_3.inv B _ _ (FUNCTOR2.app t b))
              (ALTCAT_1.comp B _ _ _ (FUNCTOR2.app t b) (FUNCTOR0.morphMap F1 a b m)))
            (ALTCAT_3.inv B _ _ (FUNCTOR2.app t a)) := by
          rw [← hnat_m]
      _ = ALTCAT_1.comp B _ _ _
            (ALTCAT_1.comp B _ _ _
              (ALTCAT_1.comp B _ _ _ (ALTCAT_3.inv B _ _ (FUNCTOR2.app t b)) (FUNCTOR2.app t b))
              (FUNCTOR0.morphMap F1 a b m))
            (ALTCAT_3.inv B _ _ (FUNCTOR2.app t a)) := by
          rw [ALTCAT_1.comp_assoc hBcat.2.1 hBcat.1 hF1a hF1b hF2b hF1b hF1m htb hinv_b.1]
      _ = ALTCAT_1.comp B _ _ _
            (ALTCAT_1.comp B _ _ _ (ALTCAT_1.idm B (FUNCTOR0.objMap F1.toBimapStr b))
              (FUNCTOR0.morphMap F1 a b m))
            (ALTCAT_3.inv B _ _ (FUNCTOR2.app t a)) := by
          rw [h2b.1]
      _ = ALTCAT_1.comp B _ _ _ (FUNCTOR0.morphMap F1 a b m) (ALTCAT_3.inv B _ _ (FUNCTOR2.app t a)) := by
          rw [ALTCAT_1.idm_left hBcat.2.2 hF1a hF1b (ALTCAT_1.mem_nonempty hF1m) hF1m]
  have hf_tr2 : FUNCTOR2.isTransformableTo F2 F1 := fun a ha => ALTCAT_1.mem_nonempty (hf_tr.2 a ha)
  refine ⟨⟨hf_tr2, f, hf_tr, hf_nat⟩, f, ⟨hf_tr, hf_nat⟩, fun a ha => ?_⟩
  have hfa : FUNCT_1.apply f a = ALTCAT_3.inv B _ _ (FUNCTOR2.app t a) := PBOOLE.msLambda_apply _ ha
  refine ⟨hfa, ?_⟩
  rw [FUNCTOR2.def4, hfa]
  exact ALTCAT_4.th3 hBcat (FUNCTOR0.objMap_mem hBne F1.toBimapStr ha)
    (FUNCTOR0.objMap_mem hBne F2.toBimapStr ha) (ht.1.2 a ha) (hiso a ha)

/-- `FUNCTOR3:def 4` (`Def4`) — predicate `F1, F2 are_naturally_equivalent`. -/
def areNaturallyEquivalent {A B : ALTCAT_1.AltCatStr.{u}}
    (F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph) : Prop :=
  FUNCTOR2.isNaturallyTransformableTo F1 F2 ∧
  FUNCTOR2.isTransformableTo F2 F1 ∧
  ∃ t, FUNCTOR2.isNaturalTransformation F1 F2 t ∧
    ∀ a, a ∈ A.carrier →
      ALTCAT_3.isIso B (FUNCTOR0.objMap F1.toBimapStr a) (FUNCTOR0.objMap F2.toBimapStr a)
        (FUNCTOR2.app t a)

/-- Reflexivity of `are_naturally_equivalent`. -/
theorem areNaturallyEquivalent_refl {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAu : ALTCAT_1.isWithUnits A) (hBcat : ALTCAT_3.isCategory B)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hFcov : FUNCTOR0.isCovariantFunctor F) :
    areNaturallyEquivalent F F := by
  refine ⟨FUNCTOR2.th7 hAne hBne hAu hBcat.2.2 hF hFcov,
    FUNCTOR2.isTransformableTo_refl hBne hBcat.2.2 F,
    FUNCTOR2.idt F, FUNCTOR2.idt_isNaturalTransformation hAne hBne hAu hBcat.2.2 hF hFcov,
    fun a ha => ?_⟩
  rw [FUNCTOR2.def4, FUNCTOR2.def3 F ha]
  exact ALTCAT_4.idm_iso hBcat (FUNCTOR0.objMap_mem hBne F.toBimapStr ha)

/-- Symmetry of `are_naturally_equivalent`. -/
theorem areNaturallyEquivalent_symm {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hBcat : ALTCAT_3.isCategory B)
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hF2feas : FUNCTOR0.isFeasible F2.toBimapStr) (hF2cov : FUNCTOR0.isCovariant F2.toBimapStr)
    (heq : areNaturallyEquivalent F1 F2) :
    areNaturallyEquivalent F2 F1 := by
  obtain ⟨hnt, _, t, ht, hiso⟩ := heq
  obtain ⟨hnt2, f, hf, hf_spec⟩ := th32 hAne hBne hBcat hF1feas hF1cov hF2feas hF2cov ht hiso
  exact ⟨hnt2, hnt.1, f, hf, fun a ha => (hf_spec a ha).2⟩

/-- `FUNCTOR3:def 5` (`Def5`) — mode `natural_equivalence of F1, F2`. -/
def isNaturalEquivalence {A B : ALTCAT_1.AltCatStr.{u}}
    (F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph) (e : TarskiSet.{u}) : Prop :=
  FUNCTOR2.isNaturalTransformation F1 F2 e ∧
  ∀ a, a ∈ A.carrier →
    ALTCAT_3.isIso B (FUNCTOR0.objMap F1.toBimapStr a) (FUNCTOR0.objMap F2.toBimapStr a)
      (FUNCTOR2.app e a)

/-- `FUNCTOR3:33` (`Th33`) — transitivity of `are_naturally_equivalent`. -/
theorem th33 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hBcat : ALTCAT_3.isCategory B)
    {F1 F2 F3 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF1 : FUNCTOR0.isFunctor F1) (hF1cov : FUNCTOR0.isCovariantFunctor F1)
    (hF2 : FUNCTOR0.isFunctor F2) (hF2cov : FUNCTOR0.isCovariantFunctor F2)
    (hF3 : FUNCTOR0.isFunctor F3) (hF3cov : FUNCTOR0.isCovariantFunctor F3)
    (h12 : areNaturallyEquivalent F1 F2) (h23 : areNaturallyEquivalent F2 F3) :
    areNaturallyEquivalent F1 F3 := by
  have hBalt : ALTCAT_1.isAltCategory B := ⟨hBne, hBcat.1, hBcat.2.1, hBcat.2.2⟩
  obtain ⟨_, h21, t1, ht1, hiso1⟩ := h12
  obtain ⟨_, h32, t2, ht2, hiso2⟩ := h23
  have hcomp := FUNCTOR2.def8 hAne hBalt hF1 hF1cov hF2 hF2cov hF3 hF3cov ht1 ht2
  have hiso : ∀ a, a ∈ A.carrier →
      ALTCAT_3.isIso B (FUNCTOR0.objMap F1.toBimapStr a) (FUNCTOR0.objMap F3.toBimapStr a)
        (FUNCTOR2.app (FUNCTOR2.transComp F1 F2 F3 t2 t1) a) := fun a ha => by
    rw [FUNCTOR2.def5 F1 F2 F3 t2 t1 ha]
    exact (ALTCAT_3.th7 hBcat
      (FUNCTOR0.objMap_mem hBne F1.toBimapStr ha)
      (FUNCTOR0.objMap_mem hBne F2.toBimapStr ha)
      (FUNCTOR0.objMap_mem hBne F3.toBimapStr ha)
      (ht1.1.2 a ha) (ht2.1.2 a ha) (hiso1 a ha) (hiso2 a ha)).1
  exact ⟨⟨fun a ha => ALTCAT_1.mem_nonempty (hcomp.1.2 a ha), _, hcomp.1, hcomp.2⟩,
    FUNCTOR2.th2 hBne hBcat.1 h32 h21, _, hcomp, hiso⟩

/-- `FUNCTOR3:34` (`Th34`) — vertical composition of natural equivalences is a natural equivalence. -/
theorem th34 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hBcat : ALTCAT_3.isCategory B)
    {F1 F2 F3 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF1 : FUNCTOR0.isFunctor F1) (hF1cov : FUNCTOR0.isCovariantFunctor F1)
    (hF2 : FUNCTOR0.isFunctor F2) (hF2cov : FUNCTOR0.isCovariantFunctor F2)
    (hF3 : FUNCTOR0.isFunctor F3) (hF3cov : FUNCTOR0.isCovariantFunctor F3)
    {e e1 : TarskiSet.{u}}
    (he : isNaturalEquivalence F1 F2 e) (he1 : isNaturalEquivalence F2 F3 e1) :
    isNaturalEquivalence F1 F3 (FUNCTOR2.transComp F1 F2 F3 e1 e) := by
  have hBalt : ALTCAT_1.isAltCategory B := ⟨hBne, hBcat.1, hBcat.2.1, hBcat.2.2⟩
  refine ⟨FUNCTOR2.def8 hAne hBalt hF1 hF1cov hF2 hF2cov hF3 hF3cov he.1 he1.1, fun a ha => ?_⟩
  rw [FUNCTOR2.def5 F1 F2 F3 e1 e ha]
  exact (ALTCAT_3.th7 hBcat
    (FUNCTOR0.objMap_mem hBne F1.toBimapStr ha)
    (FUNCTOR0.objMap_mem hBne F2.toBimapStr ha)
    (FUNCTOR0.objMap_mem hBne F3.toBimapStr ha)
    (he.1.1.2 a ha) (he1.1.1.2 a ha) (he.2 a ha) (he1.2 a ha)).1

/-- `FUNCTOR3:35` (`Th35`) — left whiskering preserves natural equivalence. -/
theorem th35 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hBcat : ALTCAT_3.isCategory B) (hCcat : ALTCAT_3.isCategory C)
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G1 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hF2feas : FUNCTOR0.isFeasible F2.toBimapStr) (hF2cov : FUNCTOR0.isCovariant F2.toBimapStr)
    (hG1feas : FUNCTOR0.isFeasible G1.toBimapStr) (hG1cov : FUNCTOR0.isCovariant G1.toBimapStr)
    (hG1cp : FUNCTOR0.isCompPreserving G1) (hG1id : FUNCTOR0.isIdPreserving G1)
    {e : TarskiSet.{u}} (he : isNaturalEquivalence F1 F2 e) :
    areNaturallyEquivalent
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F2 hF2feas) ∧
    isNaturalEquivalence
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F2 hF2feas)
      (whiskerLeft F1 F2 G1 e) := by
  have hnt := th28 hAne hBne hCne hF1feas hF1cov hF2feas hF2cov hG1feas hG1cov hG1cp he.1
  have hiso : ∀ a, a ∈ A.carrier →
      ALTCAT_3.isIso C
        (FUNCTOR0.objMap (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas).toBimapStr a)
        (FUNCTOR0.objMap (FUNCTOR0.compFunctor hAne hBne hCne G1 F2 hF2feas).toBimapStr a)
        (FUNCTOR2.app (whiskerLeft F1 F2 G1 e) a) := fun a ha => by
    rw [th11 F1 F2 G1 e ha,
        FUNCTOR0.th33 hAne hBne hCne G1 F1 hF1feas (FUNCTOR0.Covariant_isReflexive hBne F1.toBimapStr hF1cov) ha,
        FUNCTOR0.th33 hAne hBne hCne G1 F2 hF2feas (FUNCTOR0.Covariant_isReflexive hBne F2.toBimapStr hF2cov) ha]
    exact functor_preserves_iso hBne hCne hBcat hCcat hG1feas hG1cov hG1cp hG1id
      (FUNCTOR0.objMap_mem hBne F1.toBimapStr ha)
      (FUNCTOR0.objMap_mem hBne F2.toBimapStr ha)
      (he.1.1.2 a ha) (he.2 a ha)
  have htr21 : FUNCTOR2.isTransformableTo
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F2 hF2feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas) := fun a ha => by
    have ⟨hret, hcor⟩ := ALTCAT_3.th5 (hiso a ha)
    exact ALTCAT_1.mem_nonempty (ALTCAT_3.def4 hCcat
      (FUNCTOR0.objMap_mem hCne _ ha) (FUNCTOR0.objMap_mem hCne _ ha) (hnt.1.2 a ha) hret hcor).1
  exact ⟨⟨⟨fun a ha => ALTCAT_1.mem_nonempty (hnt.1.2 a ha), _, hnt.1, hnt.2⟩, htr21, _, hnt, hiso⟩,
    hnt, hiso⟩

/-- `FUNCTOR3:36` (`Th36`) — right whiskering preserves natural equivalence. -/
theorem th36 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hCcat : ALTCAT_3.isCategory C)
    {F1 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G1 G2 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hG1feas : FUNCTOR0.isFeasible G1.toBimapStr)
    (hG2feas : FUNCTOR0.isFeasible G2.toBimapStr)
    {f : TarskiSet.{u}} (hf : isNaturalEquivalence G1 G2 f) :
    areNaturallyEquivalent
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G2 F1 hF1feas) ∧
    isNaturalEquivalence
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G2 F1 hF1feas)
      (whiskerRight F1 f) := by
  have hnt := th29 hAne hBne hCne hF1feas hF1cov hG1feas hG2feas hf.1
  have hiso : ∀ a, a ∈ A.carrier →
      ALTCAT_3.isIso C
        (FUNCTOR0.objMap (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas).toBimapStr a)
        (FUNCTOR0.objMap (FUNCTOR0.compFunctor hAne hBne hCne G2 F1 hF1feas).toBimapStr a)
        (FUNCTOR2.app (whiskerRight F1 f) a) := fun a ha => by
    have hF1ref := FUNCTOR0.Covariant_isReflexive hBne F1.toBimapStr hF1cov
    rw [th12 F1 f ha,
        FUNCTOR0.th33 hAne hBne hCne G1 F1 hF1feas hF1ref ha,
        FUNCTOR0.th33 hAne hBne hCne G2 F1 hF1feas hF1ref ha]
    exact hf.2 _ (FUNCTOR0.objMap_mem hBne F1.toBimapStr ha)
  have htr21 : FUNCTOR2.isTransformableTo
      (FUNCTOR0.compFunctor hAne hBne hCne G2 F1 hF1feas)
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1feas) := fun a ha => by
    have ⟨hret, hcor⟩ := ALTCAT_3.th5 (hiso a ha)
    exact ALTCAT_1.mem_nonempty (ALTCAT_3.def4 hCcat
      (FUNCTOR0.objMap_mem hCne _ ha) (FUNCTOR0.objMap_mem hCne _ ha) (hnt.1.2 a ha) hret hcor).1
  exact ⟨⟨⟨fun a ha => ALTCAT_1.mem_nonempty (hnt.1.2 a ha), _, hnt.1, hnt.2⟩, htr21, _, hnt, hiso⟩,
    hnt, hiso⟩

/-- `FUNCTOR3:37` (unlabeled `Th37`) — horizontal composition preserves natural equivalence. -/
theorem th37 {A B C : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u}))
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hCne : C.carrier ≠ (∅ : TarskiSet.{u}))
    (hAcat : ALTCAT_3.isCategory A) (hBcat : ALTCAT_3.isCategory B) (hCcat : ALTCAT_3.isCategory C)
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {G1 G2 : FUNCTOR0.FunctorStr B.toAltGraph C.toAltGraph}
    (hF1 : FUNCTOR0.isFunctor F1) (hF1cov : FUNCTOR0.isCovariantFunctor F1)
    (hF2 : FUNCTOR0.isFunctor F2) (hF2cov : FUNCTOR0.isCovariantFunctor F2)
    (hG1 : FUNCTOR0.isFunctor G1) (hG1cov : FUNCTOR0.isCovariantFunctor G1)
    (hG2 : FUNCTOR0.isFunctor G2) (hG2cov : FUNCTOR0.isCovariantFunctor G2)
    {e f : TarskiSet.{u}}
    (he : isNaturalEquivalence F1 F2 e) (hf : isNaturalEquivalence G1 G2 f) :
    areNaturallyEquivalent
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1.1)
      (FUNCTOR0.compFunctor hAne hBne hCne G2 F2 hF2.1) ∧
    isNaturalEquivalence
      (FUNCTOR0.compFunctor hAne hBne hCne G1 F1 hF1.1)
      (FUNCTOR0.compFunctor hAne hBne hCne G2 F2 hF2.1)
      (horizComp hAne hBne hCne F1 F2 G1 G2 hF1.1 hF2.1 f e) := by
  have h1 := th35 hAne hBne hCne hBcat hCcat hF1.1 hF1cov.1 hF2.1 hF2cov.1 hG1.1 hG1cov.1 hG1cov.2 hG1.2.1 he
  have h2 := th36 hAne hBne hCne hCcat hF2.1 hF2cov.1 hG1.1 hG2.1 hf
  have hG1F1 := compFunctor_isCovariantFunctor_cov_cov hAne hBne hCne hAcat.1 hAcat.2.2 hBcat.2.2 hCcat.2.2 hF1 hF1cov hG1 hG1cov
  have hG1F2 := compFunctor_isCovariantFunctor_cov_cov hAne hBne hCne hAcat.1 hAcat.2.2 hBcat.2.2 hCcat.2.2 hF2 hF2cov hG1 hG1cov
  have hG2F2 := compFunctor_isCovariantFunctor_cov_cov hAne hBne hCne hAcat.1 hAcat.2.2 hBcat.2.2 hCcat.2.2 hF2 hF2cov hG2 hG2cov
  exact ⟨th33 hAne hCne hCcat hG1F1.1 hG1F1.2 hG1F2.1 hG1F2.2 hG2F2.1 hG2F2.2 h1.1 h2.1,
    th34 hAne hCne hCcat hG1F1.1 hG1F1.2 hG1F2.1 hG1F2.2 hG2F2.1 hG2F2.2 h1.2 h2.2⟩

/-- `FUNCTOR3:def 6` (`Def6`) — inverse natural equivalence `e"`. -/
noncomputable def invNatEquiv {A B : ALTCAT_1.AltCatStr.{u}}
    (F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (e : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda A.carrier (fun a =>
    ALTCAT_3.inv B (FUNCTOR0.objMap F1.toBimapStr a) (FUNCTOR0.objMap F2.toBimapStr a)
      (FUNCTOR2.app e a))

theorem def6 {A B : ALTCAT_1.AltCatStr.{u}}
    (F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (e : TarskiSet.{u}) {a : TarskiSet.{u}} (ha : a ∈ A.carrier) :
    FUNCT_1.apply (invNatEquiv F1 F2 e) a =
      ALTCAT_3.inv B (FUNCTOR0.objMap F1.toBimapStr a) (FUNCTOR0.objMap F2.toBimapStr a)
        (FUNCTOR2.app e a) :=
  PBOOLE.msLambda_apply _ ha

theorem invNatEquiv_isNaturalEquivalence {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hBcat : ALTCAT_3.isCategory B)
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hF2feas : FUNCTOR0.isFeasible F2.toBimapStr) (hF2cov : FUNCTOR0.isCovariant F2.toBimapStr)
    {e : TarskiSet.{u}} (he : isNaturalEquivalence F1 F2 e) :
    isNaturalEquivalence F2 F1 (invNatEquiv F1 F2 e) := by
  obtain ⟨_, f, hf, hf_spec⟩ := th32 hAne hBne hBcat hF1feas hF1cov hF2feas hF2cov he.1 he.2
  have heq : invNatEquiv F1 F2 e = f :=
    PBOOLE.th3 (PBOOLE.msLambda_isManySortedSet _ _) hf.1.1 fun a ha => by
      rw [def6 F1 F2 e ha, (hf_spec a ha).1]
  rw [heq]
  exact ⟨hf, fun a ha => (hf_spec a ha).2⟩

/-- `FUNCTOR3:38` (`Th38`) — `(e")!o = (e!o)"`. -/
theorem th38 {A B : ALTCAT_1.AltCatStr.{u}}
    (F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (e : TarskiSet.{u}) {o : TarskiSet.{u}} (ho : o ∈ A.carrier) :
    FUNCTOR2.app (invNatEquiv F1 F2 e) o =
      ALTCAT_3.inv B (FUNCTOR0.objMap F1.toBimapStr o) (FUNCTOR0.objMap F2.toBimapStr o)
        (FUNCTOR2.app e o) :=
  def6 F1 F2 e ho

/-- `FUNCTOR3:39` (`Th39`) — `e `*` e" = idt F2`. -/
theorem th39 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hBcat : ALTCAT_3.isCategory B)
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hF2feas : FUNCTOR0.isFeasible F2.toBimapStr) (hF2cov : FUNCTOR0.isCovariant F2.toBimapStr)
    {e : TarskiSet.{u}} (he : isNaturalEquivalence F1 F2 e) :
    FUNCTOR2.transComp F2 F1 F2 e (invNatEquiv F1 F2 e) = FUNCTOR2.idt F2 := by
  have hinv := invNatEquiv_isNaturalEquivalence hAne hBne hBcat hF1feas hF1cov hF2feas hF2cov he
  refine FUNCTOR2.th3
    (FUNCTOR2.transComp_isTransformation hBne hBcat.1 hinv.1.1 he.1.1)
    (FUNCTOR2.idt_isTransformation hBne hBcat.2.2 F2) fun a ha => ?_
  rw [FUNCTOR2.def5 F2 F1 F2 e _ ha, th38 F1 F2 e ha, FUNCTOR2.th4 F2 ha]
  have ⟨hret, hcor⟩ := ALTCAT_3.th5 (he.2 a ha)
  exact (ALTCAT_3.th2 hBcat (FUNCTOR0.objMap_mem hBne F1.toBimapStr ha)
    (FUNCTOR0.objMap_mem hBne F2.toBimapStr ha) (he.1.1.2 a ha) hret hcor).2

/-- `FUNCTOR3:40` (unlabeled `Th40`) — `e" `*` e = idt F1`. -/
theorem th40 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hBcat : ALTCAT_3.isCategory B)
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hF2feas : FUNCTOR0.isFeasible F2.toBimapStr) (hF2cov : FUNCTOR0.isCovariant F2.toBimapStr)
    {e : TarskiSet.{u}} (he : isNaturalEquivalence F1 F2 e) :
    FUNCTOR2.transComp F1 F2 F1 (invNatEquiv F1 F2 e) e = FUNCTOR2.idt F1 := by
  have hinv := invNatEquiv_isNaturalEquivalence hAne hBne hBcat hF1feas hF1cov hF2feas hF2cov he
  refine FUNCTOR2.th3
    (FUNCTOR2.transComp_isTransformation hBne hBcat.1 he.1.1 hinv.1.1)
    (FUNCTOR2.idt_isTransformation hBne hBcat.2.2 F1) fun a ha => ?_
  rw [FUNCTOR2.def5 F1 F2 F1 _ e ha, th38 F1 F2 e ha, FUNCTOR2.th4 F1 ha]
  have ⟨hret, hcor⟩ := ALTCAT_3.th5 (he.2 a ha)
  exact (ALTCAT_3.th2 hBcat (FUNCTOR0.objMap_mem hBne F1.toBimapStr ha)
    (FUNCTOR0.objMap_mem hBne F2.toBimapStr ha) (he.1.1.2 a ha) hret hcor).1

/-- Redefine coherence: `idt F` is a natural equivalence of `F, F`. -/
theorem idt_isNaturalEquivalence {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAu : ALTCAT_1.isWithUnits A) (hBcat : ALTCAT_3.isCategory B)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hFcov : FUNCTOR0.isCovariantFunctor F) :
    isNaturalEquivalence F F (FUNCTOR2.idt F) :=
  ⟨FUNCTOR2.idt_isNaturalTransformation hAne hBne hAu hBcat.2.2 hF hFcov, fun a ha => by
    rw [FUNCTOR2.def4, FUNCTOR2.def3 F ha]
    exact ALTCAT_4.idm_iso hBcat (FUNCTOR0.objMap_mem hBne F.toBimapStr ha)⟩

/-- `FUNCTOR3:41` (unlabeled `Th41`) — `(e")" = e`. -/
theorem th41 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hBcat : ALTCAT_3.isCategory B)
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF1feas : FUNCTOR0.isFeasible F1.toBimapStr) (hF1cov : FUNCTOR0.isCovariant F1.toBimapStr)
    (hF2feas : FUNCTOR0.isFeasible F2.toBimapStr) (hF2cov : FUNCTOR0.isCovariant F2.toBimapStr)
    {e : TarskiSet.{u}} (he : isNaturalEquivalence F1 F2 e) :
    invNatEquiv F2 F1 (invNatEquiv F1 F2 e) = e := by
  have hinv := invNatEquiv_isNaturalEquivalence hAne hBne hBcat hF1feas hF1cov hF2feas hF2cov he
  have hinv2 := invNatEquiv_isNaturalEquivalence hAne hBne hBcat hF2feas hF2cov hF1feas hF1cov hinv
  refine FUNCTOR2.th3 hinv2.1.1 he.1.1 fun a ha => ?_
  rw [th38 F2 F1 _ ha, th38 F1 F2 e ha]
  have ⟨hret, hcor⟩ := ALTCAT_3.th5 (he.2 a ha)
  exact ALTCAT_3.th3 hBcat (FUNCTOR0.objMap_mem hBne F1.toBimapStr ha)
    (FUNCTOR0.objMap_mem hBne F2.toBimapStr ha) (he.1.1.2 a ha) hret hcor

/-- `FUNCTOR3:42` (unlabeled `Th42`) — `(e1 `*` e)" = e" `*` e1"`. -/
theorem th42 {A B : ALTCAT_1.AltCatStr.{u}}
    (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) (hBne : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hBcat : ALTCAT_3.isCategory B)
    {F1 F2 F3 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF1 : FUNCTOR0.isFunctor F1) (hF1cov : FUNCTOR0.isCovariantFunctor F1)
    (hF2 : FUNCTOR0.isFunctor F2) (hF2cov : FUNCTOR0.isCovariantFunctor F2)
    (hF3 : FUNCTOR0.isFunctor F3) (hF3cov : FUNCTOR0.isCovariantFunctor F3)
    {e e1 : TarskiSet.{u}}
    (he : isNaturalEquivalence F1 F2 e) (he1 : isNaturalEquivalence F2 F3 e1) :
    invNatEquiv F1 F3 (FUNCTOR2.transComp F1 F2 F3 e1 e) =
      FUNCTOR2.transComp F3 F2 F1 (invNatEquiv F1 F2 e) (invNatEquiv F2 F3 e1) := by
  have hk := th34 hAne hBne hBcat hF1 hF1cov hF2 hF2cov hF3 hF3cov he he1
  have hkinv := invNatEquiv_isNaturalEquivalence hAne hBne hBcat hF1.1 hF1cov.1 hF3.1 hF3cov.1 hk
  have heinv := invNatEquiv_isNaturalEquivalence hAne hBne hBcat hF1.1 hF1cov.1 hF2.1 hF2cov.1 he
  have he1inv := invNatEquiv_isNaturalEquivalence hAne hBne hBcat hF2.1 hF2cov.1 hF3.1 hF3cov.1 he1
  refine FUNCTOR2.th3 hkinv.1.1
    (FUNCTOR2.transComp_isTransformation hBne hBcat.1 he1inv.1.1 heinv.1.1) fun a ha => ?_
  rw [th38 F1 F3 _ ha, FUNCTOR2.def5 F1 F2 F3 e1 e ha,
      FUNCTOR2.def5 F3 F2 F1 _ _ ha, th38 F1 F2 e ha, th38 F2 F3 e1 ha]
  exact (ALTCAT_3.th7 hBcat
    (FUNCTOR0.objMap_mem hBne F1.toBimapStr ha)
    (FUNCTOR0.objMap_mem hBne F2.toBimapStr ha)
    (FUNCTOR0.objMap_mem hBne F3.toBimapStr ha)
    (he.1.1.2 a ha) (he1.1.1.2 a ha) (he.2 a ha) (he1.2 a ha)).2

/-- `FUNCTOR3:43` (unlabeled `Th43`) — `(idt F1)" = idt F1`. -/
theorem th43 {A B : ALTCAT_1.AltCatStr.{u}}
    (hBne : B.carrier ≠ (∅ : TarskiSet.{u})) (hBcat : ALTCAT_3.isCategory B)
    (F1 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph) :
    invNatEquiv F1 F1 (FUNCTOR2.idt F1) = FUNCTOR2.idt F1 := by
  refine PBOOLE.th3 (PBOOLE.msLambda_isManySortedSet _ _) (PBOOLE.msLambda_isManySortedSet _ _)
    fun a ha => ?_
  rw [def6 F1 F1 _ ha, FUNCTOR2.def4, FUNCTOR2.def3 F1 ha]
  exact ALTCAT_3.th4 hBcat (FUNCTOR0.objMap_mem hBne F1.toBimapStr ha)

end FUNCTOR3
