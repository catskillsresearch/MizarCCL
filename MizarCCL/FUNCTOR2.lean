module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.CARD_3
public import MizarCCL.PBOOLE
public import MizarCCL.ALTCAT_1
public import MizarCCL.ALTCAT_2
public import MizarCCL.FUNCTOR0

/-
Copyright (c) 1996-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under GPL-3.0.
See `doc/COPYING.*`.
-/

/-!
# FUNCTOR2 — Categories of Functors

Lean 4 translation of Mizar `FUNCTOR2` (Artur Kornilowicz, 1996).

Covers:
- Cluster registrations for `Functor of A, B` (feasible, id-preserving, covariant/contravariant);
- `Th1`: covariant functors preserve identities `F.idm a = idm (F.a)`;
- Transformations (`Def1`–`Def5`, `Th2`–`Th6`): `is_transformable_to`, `transformation`,
  `idt F`, `t!a`, vertical composition `t2 `*` t1`, extensionality, unit laws, associativity;
- Natural transformations (`Lm1`, `Def6`, `Th7`, `Lm2`, `Th8`, `Def7`, `Def8`, `Th9`–`Th11`):
  `is_naturally_transformable_to`, `natural_transformation`, identity and composition;
- Category of functors (`Def9`–`Def11`): `Funcs(A, B)` for many-sorted sets, `Funct(A, B)`,
  and `Functors(A, B)` as a non-empty transitive `AltCatStr`.
-/

@[expose] public section

namespace FUNCTOR2

/-! ## Cluster Registrations & Th1 -/

/-- Cluster registration: every `Functor of A, B` is feasible and id-preserving. -/
theorem functor_feasible_idPreserving {A B : ALTCAT_1.AltCatStr.{u}}
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) :
    FUNCTOR0.isFeasible F.toBimapStr ∧ FUNCTOR0.isIdPreserving F :=
  ⟨hF.1, hF.2.1⟩

/-- Cluster registration: `covariant ↔ Covariant ∧ comp-preserving` for `Functor of A, B`. -/
theorem functor_covariant_iff {A B : ALTCAT_1.AltCatStr.{u}}
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph} :
    FUNCTOR0.isCovariantFunctor F ↔
      FUNCTOR0.isCovariant F.toBimapStr ∧ FUNCTOR0.isCompPreserving F :=
  Iff.rfl

/-- Cluster registration: `contravariant ↔ Contravariant ∧ comp-reversing` for `Functor of A, B`. -/
theorem functor_contravariant_iff {A B : ALTCAT_1.AltCatStr.{u}}
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph} :
    FUNCTOR0.isContravariantFunctor F ↔
      FUNCTOR0.isContravariant F.toBimapStr ∧ FUNCTOR0.isCompReversing F :=
  Iff.rfl

/-- `FUNCTOR2:1` (`Th1`) — for a covariant functor `F : A → B` and `a ∈ A.carrier`,
`F.idm a = idm (F.a)`. -/
theorem th1 {A B : ALTCAT_1.AltCatStr.{u}}
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (_hcov : FUNCTOR0.isCovariantFunctor F)
    {a : TarskiSet.{u}} (ha : a ∈ A.carrier) :
    FUNCTOR0.morphMap F a a (ALTCAT_1.idm A a) =
      ALTCAT_1.idm B (FUNCTOR0.objMap F.toBimapStr a) :=
  hF.2.1 a ha

/-! ## Transformations (`Def1`–`Def5`, `Th2`–`Th6`) -/

/-- `FUNCTOR2:def 1` (`Def1`) — `F1 is_transformable_to F2`. -/
def isTransformableTo {A B : ALTCAT_1.AltCatStr.{u}}
    (F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph) : Prop :=
  ∀ a, a ∈ A.carrier →
    ALTCAT_1.homSet B.toAltGraph (FUNCTOR0.objMap F1.toBimapStr a)
      (FUNCTOR0.objMap F2.toBimapStr a) ≠ (∅ : TarskiSet.{u})

/-- Reflexivity of `is_transformable_to`. -/
theorem isTransformableTo_refl {A B : ALTCAT_1.AltCatStr.{u}}
    (hB : B.carrier ≠ (∅ : TarskiSet.{u})) (hUB : ALTCAT_1.isWithUnits B)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph) :
    isTransformableTo F F := fun _a ha =>
  ALTCAT_1.th18 hUB (FUNCTOR0.objMap_mem hB F.toBimapStr ha)

/-- `FUNCTOR2:2` (`Th2`) — transitivity of `is_transformable_to`. -/
theorem th2 {A B : ALTCAT_1.AltCatStr.{u}}
    (hB : B.carrier ≠ (∅ : TarskiSet.{u})) (hTB : ALTCAT_1.isTransitive B.toAltGraph)
    {F F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (h1 : isTransformableTo F F1) (h2 : isTransformableTo F1 F2) :
    isTransformableTo F F2 := fun a ha =>
  hTB _ _ _
    (FUNCTOR0.objMap_mem hB F.toBimapStr ha)
    (FUNCTOR0.objMap_mem hB F1.toBimapStr ha)
    (FUNCTOR0.objMap_mem hB F2.toBimapStr ha)
    (h1 a ha) (h2 a ha)

/-- `FUNCTOR2:def 2` (`Def2`) — mode `transformation of F1, F2`. -/
def isTransformation {A B : ALTCAT_1.AltCatStr.{u}}
    (F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph) (t : TarskiSet.{u}) : Prop :=
  PBOOLE.isManySortedSet A.carrier t ∧
  ∀ a, a ∈ A.carrier →
    FUNCT_1.apply t a ∈
      ALTCAT_1.homSet B.toAltGraph (FUNCTOR0.objMap F1.toBimapStr a)
        (FUNCTOR0.objMap F2.toBimapStr a)

/-- Existence of a transformation when `F1 is_transformable_to F2`. -/
theorem exists_transformation {A B : ALTCAT_1.AltCatStr.{u}}
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (htr : isTransformableTo F1 F2) :
    ∃ t, isTransformation F1 F2 t := by
  letI := Classical.propDecidable
  let t := PBOOLE.msLambda A.carrier (fun a =>
    if ha : a ∈ A.carrier then (XBOOLE_0.th7 (htr a ha)).choose else (∅ : TarskiSet.{u}))
  refine ⟨t, PBOOLE.msLambda_isManySortedSet _ _, fun a ha => ?_⟩
  rw [PBOOLE.msLambda_apply _ ha, dite_eq_left ha]
  exact (XBOOLE_0.th7 (htr a ha)).choose_spec

/-- `FUNCTOR2:def 3` (`Def3`) — identity transformation `idt F`. -/
noncomputable def idt {A B : ALTCAT_1.AltCatStr.{u}}
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph) : TarskiSet.{u} :=
  PBOOLE.msLambda A.carrier (fun a => ALTCAT_1.idm B (FUNCTOR0.objMap F.toBimapStr a))

theorem def3 {A B : ALTCAT_1.AltCatStr.{u}}
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    {a : TarskiSet.{u}} (ha : a ∈ A.carrier) :
    FUNCT_1.apply (idt F) a = ALTCAT_1.idm B (FUNCTOR0.objMap F.toBimapStr a) :=
  PBOOLE.msLambda_apply _ ha

theorem idt_isTransformation {A B : ALTCAT_1.AltCatStr.{u}}
    (hB : B.carrier ≠ (∅ : TarskiSet.{u})) (hUB : ALTCAT_1.isWithUnits B)
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph) :
    isTransformation F F (idt F) :=
  ⟨PBOOLE.msLambda_isManySortedSet _ _, fun a ha => by
    rw [def3 F ha]
    exact ALTCAT_1.th19 hUB (FUNCTOR0.objMap_mem hB F.toBimapStr ha)⟩

/-- `FUNCTOR2:def 4` (`Def4`) — component `t!a = t.a`. -/
noncomputable def app (t a : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply t a

theorem def4 (t a : TarskiSet.{u}) : app t a = FUNCT_1.apply t a := rfl

theorem app_mem {A B : ALTCAT_1.AltCatStr.{u}}
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph} {t a : TarskiSet.{u}}
    (ht : isTransformation F1 F2 t) (ha : a ∈ A.carrier) :
    app t a ∈ ALTCAT_1.homSet B.toAltGraph (FUNCTOR0.objMap F1.toBimapStr a)
      (FUNCTOR0.objMap F2.toBimapStr a) :=
  ht.2 a ha

/-- `FUNCTOR2:def 5` (`Def5`) — vertical composition `t2 `*` t1` of transformations. -/
noncomputable def transComp {A B : ALTCAT_1.AltCatStr.{u}}
    (F F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (t2 t1 : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda A.carrier (fun a =>
    ALTCAT_1.comp B (FUNCTOR0.objMap F.toBimapStr a)
      (FUNCTOR0.objMap F1.toBimapStr a) (FUNCTOR0.objMap F2.toBimapStr a)
      (app t2 a) (app t1 a))

theorem def5 {A B : ALTCAT_1.AltCatStr.{u}}
    (F F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    (t2 t1 : TarskiSet.{u}) {a : TarskiSet.{u}} (ha : a ∈ A.carrier) :
    app (transComp F F1 F2 t2 t1) a =
      ALTCAT_1.comp B (FUNCTOR0.objMap F.toBimapStr a)
        (FUNCTOR0.objMap F1.toBimapStr a) (FUNCTOR0.objMap F2.toBimapStr a)
        (app t2 a) (app t1 a) :=
  PBOOLE.msLambda_apply _ ha

theorem transComp_isTransformation {A B : ALTCAT_1.AltCatStr.{u}}
    (hB : B.carrier ≠ (∅ : TarskiSet.{u})) (hTB : ALTCAT_1.isTransitive B.toAltGraph)
    {F F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph} {t1 t2 : TarskiSet.{u}}
    (ht1 : isTransformation F F1 t1) (ht2 : isTransformation F1 F2 t2) :
    isTransformation F F2 (transComp F F1 F2 t2 t1) := by
  refine ⟨PBOOLE.msLambda_isManySortedSet _ _, fun a ha => ?_⟩
  rw [show FUNCT_1.apply (transComp F F1 F2 t2 t1) a = app (transComp F F1 F2 t2 t1) a from rfl,
      def5 F F1 F2 t2 t1 ha]
  have ho := FUNCTOR0.objMap_mem hB F.toBimapStr ha
  have ho1 := FUNCTOR0.objMap_mem hB F1.toBimapStr ha
  have ho2 := FUNCTOR0.objMap_mem hB F2.toBimapStr ha
  have hm1 := ht1.2 a ha
  have hm2 := ht2.2 a ha
  have hne1 : ALTCAT_1.homSet B.toAltGraph (FUNCTOR0.objMap F.toBimapStr a)
      (FUNCTOR0.objMap F1.toBimapStr a) ≠ (∅ : TarskiSet.{u}) :=
    fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hm1)
  have hne2 : ALTCAT_1.homSet B.toAltGraph (FUNCTOR0.objMap F1.toBimapStr a)
      (FUNCTOR0.objMap F2.toBimapStr a) ≠ (∅ : TarskiSet.{u}) :=
    fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hm2)
  exact ALTCAT_1.comp_mem B ho ho1 ho2 hm2 hm1 (hTB _ _ _ ho ho1 ho2 hne1 hne2)

/-- `FUNCTOR2:3` (`Th3`) — extensionality of transformations. -/
theorem th3 {A B : ALTCAT_1.AltCatStr.{u}}
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph} {t1 t2 : TarskiSet.{u}}
    (ht1 : isTransformation F1 F2 t1) (ht2 : isTransformation F1 F2 t2)
    (heq : ∀ a, a ∈ A.carrier → app t1 a = app t2 a) :
    t1 = t2 :=
  PBOOLE.th3 ht1.1 ht2.1 heq

/-- `FUNCTOR2:4` (`Th4`) — `(idt F)!a = idm (F.a)`. -/
theorem th4 {A B : ALTCAT_1.AltCatStr.{u}}
    (F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph)
    {a : TarskiSet.{u}} (ha : a ∈ A.carrier) :
    app (idt F) a = ALTCAT_1.idm B (FUNCTOR0.objMap F.toBimapStr a) :=
  def3 F ha

/-- `FUNCTOR2:5` (`Th5`) — left and right unit laws for transformation composition. -/
theorem th5 {A B : ALTCAT_1.AltCatStr.{u}}
    (hB : B.carrier ≠ (∅ : TarskiSet.{u})) (hTB : ALTCAT_1.isTransitive B.toAltGraph)
    (hUB : ALTCAT_1.isWithUnits B)
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph} {t : TarskiSet.{u}}
    (ht : isTransformation F1 F2 t) :
    transComp F1 F2 F2 (idt F2) t = t ∧ transComp F1 F1 F2 t (idt F1) = t := by
  constructor
  · refine th3 (transComp_isTransformation hB hTB ht (idt_isTransformation hB hUB F2)) ht fun a ha => ?_
    rw [def5 F1 F2 F2 (idt F2) t ha, th4 F2 ha]
    have hm := ht.2 a ha
    have hne : ALTCAT_1.homSet B.toAltGraph (FUNCTOR0.objMap F1.toBimapStr a)
        (FUNCTOR0.objMap F2.toBimapStr a) ≠ (∅ : TarskiSet.{u}) :=
      fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hm)
    exact ALTCAT_1.idm_left hUB
      (FUNCTOR0.objMap_mem hB F1.toBimapStr ha) (FUNCTOR0.objMap_mem hB F2.toBimapStr ha) hne hm
  · refine th3 (transComp_isTransformation hB hTB (idt_isTransformation hB hUB F1) ht) ht fun a ha => ?_
    rw [def5 F1 F1 F2 t (idt F1) ha, th4 F1 ha]
    have hm := ht.2 a ha
    have hne : ALTCAT_1.homSet B.toAltGraph (FUNCTOR0.objMap F1.toBimapStr a)
        (FUNCTOR0.objMap F2.toBimapStr a) ≠ (∅ : TarskiSet.{u}) :=
      fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hm)
    exact (ALTCAT_1.idm_spec hUB (FUNCTOR0.objMap_mem hB F1.toBimapStr ha)).2 _
      (FUNCTOR0.objMap_mem hB F2.toBimapStr ha) hne _ hm

/-- `FUNCTOR2:6` (`Th6`) — associativity of transformation composition. -/
theorem th6 {A B : ALTCAT_1.AltCatStr.{u}}
    (hB : ALTCAT_1.isAltCategory B)
    {F F1 F2 F3 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph} {t1 t2 t3 : TarskiSet.{u}}
    (ht1 : isTransformation F F1 t1) (ht2 : isTransformation F1 F2 t2)
    (ht3 : isTransformation F2 F3 t3) :
    transComp F F1 F3 (transComp F1 F2 F3 t3 t2) t1 =
      transComp F F2 F3 t3 (transComp F F1 F2 t2 t1) := by
  refine th3
    (transComp_isTransformation hB.1 hB.2.1 ht1 (transComp_isTransformation hB.1 hB.2.1 ht2 ht3))
    (transComp_isTransformation hB.1 hB.2.1 (transComp_isTransformation hB.1 hB.2.1 ht1 ht2) ht3)
    fun a ha => ?_
  rw [def5 F F1 F3 _ t1 ha, def5 F1 F2 F3 t3 t2 ha, def5 F F2 F3 t3 _ ha, def5 F F1 F2 t2 t1 ha]
  exact (ALTCAT_1.comp_assoc hB.2.2.1 hB.2.1
    (FUNCTOR0.objMap_mem hB.1 F.toBimapStr ha)
    (FUNCTOR0.objMap_mem hB.1 F1.toBimapStr ha)
    (FUNCTOR0.objMap_mem hB.1 F2.toBimapStr ha)
    (FUNCTOR0.objMap_mem hB.1 F3.toBimapStr ha)
    (ht1.2 a ha) (ht2.2 a ha) (ht3.2 a ha)).symm

/-! ## Natural Transformations (`Lm1`, `Def6`, `Th7`, `Lm2`, `Th8`, `Def7`, `Def8`, `Th9`–`Th11`) -/

/-- Naturality condition for a transformation `t` from `F1` to `F2`. -/
def isNatural {A B : ALTCAT_1.AltCatStr.{u}}
    (F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph) (t : TarskiSet.{u}) : Prop :=
  ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
    ∀ f, f ∈ ALTCAT_1.homSet A.toAltGraph a b →
      ALTCAT_1.comp B (FUNCTOR0.objMap F1.toBimapStr a)
        (FUNCTOR0.objMap F1.toBimapStr b) (FUNCTOR0.objMap F2.toBimapStr b)
        (app t b) (FUNCTOR0.morphMap F1 a b f) =
      ALTCAT_1.comp B (FUNCTOR0.objMap F1.toBimapStr a)
        (FUNCTOR0.objMap F2.toBimapStr a) (FUNCTOR0.objMap F2.toBimapStr b)
        (FUNCTOR0.morphMap F2 a b f) (app t a)

/-- `FUNCTOR2:Lm1` — `idt F` satisfies naturality. -/
theorem lm1 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hUA : ALTCAT_1.isWithUnits A)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hcov : FUNCTOR0.isCovariantFunctor F) :
    isNatural F F (idt F) := by
  intro a b ha hb f hf
  have hne : ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) :=
    fun h0 => (XBOOLE_0.empty_iff f).mp (h0 ▸ hf)
  have h23 := (FUNCTOR0.def23 hA hB F hcov.1 hF.1).mp hcov.2
  rw [th4 F hb, th4 F ha, ← th1 hF hcov hb, ← th1 hF hcov ha,
      ← h23 a b b f (ALTCAT_1.idm A b) ha hb hb hf (ALTCAT_1.th19 hUA hb),
      ← h23 a a b (ALTCAT_1.idm A a) f ha ha hb (ALTCAT_1.th19 hUA ha) hf,
      ALTCAT_1.idm_left hUA ha hb hne hf,
      (ALTCAT_1.idm_spec hUA ha).2 b hb hne f hf]

/-- `FUNCTOR2:def 6` (`Def6`) — `F1 is_naturally_transformable_to F2`. -/
def isNaturallyTransformableTo {A B : ALTCAT_1.AltCatStr.{u}}
    (F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph) : Prop :=
  isTransformableTo F1 F2 ∧ ∃ t, isTransformation F1 F2 t ∧ isNatural F1 F2 t

/-- Reflexivity of `is_naturally_transformable_to` (`FUNCTOR2:7`, unlabeled `Th7`). -/
theorem th7 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hUA : ALTCAT_1.isWithUnits A) (hUB : ALTCAT_1.isWithUnits B)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hcov : FUNCTOR0.isCovariantFunctor F) :
    isNaturallyTransformableTo F F :=
  ⟨isTransformableTo_refl hB hUB F, idt F, idt_isTransformation hB hUB F, lm1 hA hB hUA hF hcov⟩

/-- `FUNCTOR2:Lm2` — vertical composition of natural transformations is natural. -/
theorem lm2 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : ALTCAT_1.isAltCategory B)
    {F F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hcovF : FUNCTOR0.isCovariantFunctor F)
    (hF1 : FUNCTOR0.isFunctor F1) (hcovF1 : FUNCTOR0.isCovariantFunctor F1)
    (hF2 : FUNCTOR0.isFunctor F2) (hcovF2 : FUNCTOR0.isCovariantFunctor F2)
    {t1 t2 : TarskiSet.{u}}
    (ht1 : isTransformation F F1 t1) (hn1 : isNatural F F1 t1)
    (ht2 : isTransformation F1 F2 t2) (hn2 : isNatural F1 F2 t2) :
    isNatural F F2 (transComp F F1 F2 t2 t1) := by
  intro a b ha hb f hf
  rw [def5 F F1 F2 t2 t1 hb, def5 F F1 F2 t2 t1 ha]
  have hFa := FUNCTOR0.objMap_mem hB.1 F.toBimapStr ha
  have hFb := FUNCTOR0.objMap_mem hB.1 F.toBimapStr hb
  have hF1a := FUNCTOR0.objMap_mem hB.1 F1.toBimapStr ha
  have hF1b := FUNCTOR0.objMap_mem hB.1 F1.toBimapStr hb
  have hF2a := FUNCTOR0.objMap_mem hB.1 F2.toBimapStr ha
  have hF2b := FUNCTOR0.objMap_mem hB.1 F2.toBimapStr hb
  have hab_ne : ALTCAT_1.homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) :=
    fun h0 => (XBOOLE_0.empty_iff f).mp (h0 ▸ hf)
  have hFf : FUNCTOR0.morphMap F a b f ∈ ALTCAT_1.homSet B.toAltGraph _ _ :=
    FUNCTOR0.morphMap_cov_mem hA hB.1 F hcovF.1 ha hb
      ((FUNCTOR0.def18 hA hB.1 F.toBimapStr hcovF.1).mp hF.1 a b ha hb hab_ne) hf
  have hF1f : FUNCTOR0.morphMap F1 a b f ∈ ALTCAT_1.homSet B.toAltGraph _ _ :=
    FUNCTOR0.morphMap_cov_mem hA hB.1 F1 hcovF1.1 ha hb
      ((FUNCTOR0.def18 hA hB.1 F1.toBimapStr hcovF1.1).mp hF1.1 a b ha hb hab_ne) hf
  have hF2f : FUNCTOR0.morphMap F2 a b f ∈ ALTCAT_1.homSet B.toAltGraph _ _ :=
    FUNCTOR0.morphMap_cov_mem hA hB.1 F2 hcovF2.1 ha hb
      ((FUNCTOR0.def18 hA hB.1 F2.toBimapStr hcovF2.1).mp hF2.1 a b ha hb hab_ne) hf
  have ht1a : app t1 a ∈ ALTCAT_1.homSet B.toAltGraph _ _ := ht1.2 a ha
  have ht1b : app t1 b ∈ ALTCAT_1.homSet B.toAltGraph _ _ := ht1.2 b hb
  have ht2a : app t2 a ∈ ALTCAT_1.homSet B.toAltGraph _ _ := ht2.2 a ha
  have ht2b : app t2 b ∈ ALTCAT_1.homSet B.toAltGraph _ _ := ht2.2 b hb
  rw [← ALTCAT_1.comp_assoc hB.2.2.1 hB.2.1 hFa hFb hF1b hF2b hFf ht1b ht2b,
      hn1 a b ha hb f hf,
      ALTCAT_1.comp_assoc hB.2.2.1 hB.2.1 hFa hF1a hF1b hF2b ht1a hF1f ht2b,
      hn2 a b ha hb f hf,
      ← ALTCAT_1.comp_assoc hB.2.2.1 hB.2.1 hFa hF1a hF2a hF2b ht1a ht2a hF2f]

/-- `FUNCTOR2:8` (`Th8`) — transitivity of `is_naturally_transformable_to`. -/
theorem th8 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : ALTCAT_1.isAltCategory B)
    {F F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hcovF : FUNCTOR0.isCovariantFunctor F)
    (hF1 : FUNCTOR0.isFunctor F1) (hcovF1 : FUNCTOR0.isCovariantFunctor F1)
    (hF2 : FUNCTOR0.isFunctor F2) (hcovF2 : FUNCTOR0.isCovariantFunctor F2)
    (h1 : isNaturallyTransformableTo F F1) (h2 : isNaturallyTransformableTo F1 F2) :
    isNaturallyTransformableTo F F2 := by
  obtain ⟨htr1, t1, ht1, hn1⟩ := h1
  obtain ⟨htr2, t2, ht2, hn2⟩ := h2
  exact ⟨th2 hB.1 hB.2.1 htr1 htr2, transComp F F1 F2 t2 t1,
    transComp_isTransformation hB.1 hB.2.1 ht1 ht2,
    lm2 hA hB hF hcovF hF1 hcovF1 hF2 hcovF2 ht1 hn1 ht2 hn2⟩

/-- `FUNCTOR2:def 7` (`Def7`) — mode `natural_transformation of F1, F2`. -/
def isNaturalTransformation {A B : ALTCAT_1.AltCatStr.{u}}
    (F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph) (t : TarskiSet.{u}) : Prop :=
  isTransformation F1 F2 t ∧ isNatural F1 F2 t

/-- Redefinition: `idt F` is a `natural_transformation of F, F`. -/
theorem idt_isNaturalTransformation {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hUA : ALTCAT_1.isWithUnits A) (hUB : ALTCAT_1.isWithUnits B)
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hcov : FUNCTOR0.isCovariantFunctor F) :
    isNaturalTransformation F F (idt F) :=
  ⟨idt_isTransformation hB hUB F, lm1 hA hB hUA hF hcov⟩

/-- `FUNCTOR2:def 8` (`Def8`) — vertical composition of natural transformations is a natural transformation. -/
theorem def8 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : ALTCAT_1.isAltCategory B)
    {F F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hF : FUNCTOR0.isFunctor F) (hcovF : FUNCTOR0.isCovariantFunctor F)
    (hF1 : FUNCTOR0.isFunctor F1) (hcovF1 : FUNCTOR0.isCovariantFunctor F1)
    (hF2 : FUNCTOR0.isFunctor F2) (hcovF2 : FUNCTOR0.isCovariantFunctor F2)
    {t1 t2 : TarskiSet.{u}}
    (ht1 : isNaturalTransformation F F1 t1) (ht2 : isNaturalTransformation F1 F2 t2) :
    isNaturalTransformation F F2 (transComp F F1 F2 t2 t1) :=
  ⟨transComp_isTransformation hB.1 hB.2.1 ht1.1 ht2.1,
   lm2 hA hB hF hcovF hF1 hcovF1 hF2 hcovF2 ht1.1 ht1.2 ht2.1 ht2.2⟩

/-- `FUNCTOR2:9` (unlabeled `Th9`) — unit laws for natural transformations. -/
theorem th9 {A B : ALTCAT_1.AltCatStr.{u}}
    (hB : B.carrier ≠ (∅ : TarskiSet.{u})) (hTB : ALTCAT_1.isTransitive B.toAltGraph)
    (hUB : ALTCAT_1.isWithUnits B)
    {F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph} {t : TarskiSet.{u}}
    (ht : isNaturalTransformation F1 F2 t) :
    transComp F1 F2 F2 (idt F2) t = t ∧ transComp F1 F1 F2 t (idt F1) = t :=
  th5 hB hTB hUB ht.1

/-- `FUNCTOR2:10` (unlabeled `Th10`) — componentwise formula for natural transformation composition. -/
theorem th10 {A B : ALTCAT_1.AltCatStr.{u}}
    {F F1 F2 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    {t1 t2 a : TarskiSet.{u}} (ha : a ∈ A.carrier) :
    app (transComp F F1 F2 t2 t1) a =
      ALTCAT_1.comp B (FUNCTOR0.objMap F.toBimapStr a)
        (FUNCTOR0.objMap F1.toBimapStr a) (FUNCTOR0.objMap F2.toBimapStr a)
        (app t2 a) (app t1 a) :=
  def5 F F1 F2 t2 t1 ha

/-- `FUNCTOR2:11` (unlabeled `Th11`) — associativity of natural transformation composition. -/
theorem th11 {A B : ALTCAT_1.AltCatStr.{u}}
    (hB : ALTCAT_1.isAltCategory B)
    {F F1 F2 F3 : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph} {t1 t2 t3 : TarskiSet.{u}}
    (ht1 : isNaturalTransformation F F1 t1) (ht2 : isNaturalTransformation F1 F2 t2)
    (ht3 : isNaturalTransformation F2 F3 t3) :
    transComp F F1 F3 (transComp F1 F2 F3 t3 t2) t1 =
      transComp F F2 F3 t3 (transComp F F1 F2 t2 t1) :=
  th6 hB ht1.1 ht2.1 ht3.1

/-! ## Category of Functors (`Def9`–`Def11`) -/

/-- `FUNCTOR2:def 9` (`Def9`) — `Funcs(A, B)`, the set of all `ManySortedFunction of A, B`. -/
noncomputable def msFuncsSet (I A B : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable
  if ∀ i, i ∈ I → FUNCT_1.apply B i = (∅ : TarskiSet.{u}) → FUNCT_1.apply A i = (∅ : TarskiSet.{u}) then
    CARD_3.product (PBOOLE.msLambda I (fun i => FUNCT_2.Funcs (FUNCT_1.apply A i) (FUNCT_1.apply B i)))
  else
    (∅ : TarskiSet.{u})

theorem def9 {I A B : TarskiSet.{u}}
    (hcond : ∀ i, i ∈ I → FUNCT_1.apply B i = (∅ : TarskiSet.{u}) → FUNCT_1.apply A i = (∅ : TarskiSet.{u}))
    (x : TarskiSet.{u}) :
    x ∈ msFuncsSet I A B ↔ PBOOLE.isManySortedFunctionOf I A B x := by
  unfold msFuncsSet
  rw [ite_eq_left hcond]
  let F := PBOOLE.msLambda I (fun i => FUNCT_2.Funcs (FUNCT_1.apply A i) (FUNCT_1.apply B i))
  have hFms := PBOOLE.msLambda_isManySortedSet I (fun i => FUNCT_2.Funcs (FUNCT_1.apply A i) (FUNCT_1.apply B i))
  rw [CARD_3.def5 hFms.1]
  constructor
  · rintro ⟨g, hgf, rfl, hdom, hval⟩
    refine ⟨⟨hgf, hdom.trans hFms.2⟩, fun i hi => ?_⟩
    have hv := hval i (hFms.2.symm ▸ hi)
    rw [PBOOLE.msLambda_apply _ hi] at hv
    rcases (FUNCT_2.def2 (FUNCT_1.apply A i) (FUNCT_1.apply B i) _).mp hv with ⟨f, hf, heq, hfd, hfr⟩
    rw [heq]
    exact FUNCT_2.functionOf_of hf hfd hfr
  · intro hx
    refine ⟨x, hx.1.1, rfl, hx.1.2.trans hFms.2.symm, fun i hi => ?_⟩
    have hiI : i ∈ I := hFms.2 ▸ hi
    rw [PBOOLE.msLambda_apply _ hiI]
    exact FUNCT_2.th8 (hx.2 i hiI) (hcond i hiI)

theorem def9_otherwise {I A B : TarskiSet.{u}}
    (hcond : ¬ ∀ i, i ∈ I → FUNCT_1.apply B i = (∅ : TarskiSet.{u}) → FUNCT_1.apply A i = (∅ : TarskiSet.{u})) :
    msFuncsSet I A B = (∅ : TarskiSet.{u}) := by
  unfold msFuncsSet
  exact ite_eq_right hcond

/-- Canonical encoding of a `FunctorStr` as a `TarskiSet`. -/
def encodeFunctorStr {C1 C2 : ALTCAT_1.AltGraph.{u}} (F : FUNCTOR0.FunctorStr C1 C2) : TarskiSet.{u} :=
  TARSKI.pair F.ObjectMap F.MorphMap

theorem encodeFunctorStr_inj {C1 C2 : ALTCAT_1.AltGraph.{u}}
    {F1 F2 : FUNCTOR0.FunctorStr C1 C2}
    (h : encodeFunctorStr F1 = encodeFunctorStr F2) : F1 = F2 := by
  rcases XTUPLE_0.th1 h with ⟨hO, hM⟩
  rcases F1 with ⟨⟨o1, _⟩, m1, _⟩
  rcases F2 with ⟨⟨o2, _⟩, m2, _⟩
  simp only at hO hM; subst hO; subst hM; rfl

/-- Ambient bounding set containing all encoded `FunctorStr A B`. -/
noncomputable def functorAmbient (A B : ALTCAT_1.AltGraph.{u}) : TarskiSet.{u} :=
  ZFMISC_1.product
    (FUNCT_2.Funcs (ZFMISC_1.product A.carrier A.carrier) (ZFMISC_1.product B.carrier B.carrier))
    (ZFMISC_1.bool
      (ZFMISC_1.product (ZFMISC_1.product A.carrier A.carrier)
        (ZFMISC_1.bool
          (ZFMISC_1.product
            (TARSKI.union (RELAT_1.rng A.Arrows))
            (TARSKI.union (RELAT_1.rng B.Arrows))))))

private theorem encodeFunctorStr_mem_ambient {A B : ALTCAT_1.AltGraph.{u}}
    (hB : B.carrier ≠ (∅ : TarskiSet.{u})) (F : FUNCTOR0.FunctorStr A B) :
    encodeFunctorStr F ∈ functorAmbient A B := by
  unfold encodeFunctorStr functorAmbient
  rw [ZFMISC_1.th87]
  have hB2ne : ZFMISC_1.product B.carrier B.carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨b, hb⟩ := XBOOLE_0.th7 hB
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb, hb⟩)
  constructor
  · exact FUNCT_2.th8 F.objectMap_bif (fun h0 => False.elim (hB2ne h0))
  · rw [ZFMISC_1.def1]
    have hM := (FUNCTOR0.def4 hB2ne).mp F.morphMap_untrans
    intro z hz
    have hrel := hM.1.1.1 z hz
    rcases hrel with ⟨p, g, rfl⟩
    have hp : p ∈ ZFMISC_1.product A.carrier A.carrier :=
      hM.1.2 ▸ (RELAT_1.dom_iff _ p).mpr ⟨g, hz⟩
    have hg_eq : g = FUNCT_1.apply F.MorphMap p := ((FUNCT_1.th1 hM.1.1.2).mp hz).2
    rw [ZFMISC_1.th87]
    refine ⟨hp, (ZFMISC_1.def1 _ _).mpr ?_⟩
    have hgp := hM.2 p hp
    rw [← hg_eq] at hgp
    have hO_fn := FUNCT_2.functionOf_isFunction F.objectMap_bif
    have hp_domO : p ∈ RELAT_1.dom F.ObjectMap :=
      (FUNCT_2.functionOf_dom_eq F.objectMap_bif hB2ne).symm ▸ hp
    have hOp_mem : FUNCT_1.apply F.ObjectMap p ∈ ZFMISC_1.product B.carrier B.carrier :=
      FUNCT_2.th5 F.objectMap_bif hB2ne hp
    have hp_comp : p ∈ RELAT_1.dom (RELAT_1.comp F.ObjectMap B.Arrows) :=
      (FUNCT_1.th11 hO_fn.2).mpr ⟨hp_domO, B.arrows_mss.2.symm ▸ hOp_mem⟩
    have hB_eq : FUNCT_1.apply (RELAT_1.comp F.ObjectMap B.Arrows) p =
        FUNCT_1.apply B.Arrows (FUNCT_1.apply F.ObjectMap p) :=
      FUNCT_1.th12 hO_fn.2 B.arrows_mss.1.2 hp_comp
    intro w hw
    have hw_prod := hgp.1.2 w hw
    rcases (ZFMISC_1.def2 _ _ _).mp hw_prod with ⟨u, v, hu, hv, rfl⟩
    rw [ZFMISC_1.th87]
    constructor
    · exact (TARSKI.def4 _ u).mpr ⟨FUNCT_1.apply A.Arrows p, hu,
        (FUNCT_1.def3 A.arrows_mss.1.2).mpr ⟨p, A.arrows_mss.2.symm ▸ hp, rfl⟩⟩
    · rw [hB_eq] at hv
      exact (TARSKI.def4 _ v).mpr ⟨FUNCT_1.apply B.Arrows (FUNCT_1.apply F.ObjectMap p), hv,
        (FUNCT_1.def3 B.arrows_mss.1.2).mpr ⟨FUNCT_1.apply F.ObjectMap p, B.arrows_mss.2.symm ▸ hOp_mem, rfl⟩⟩

/-- `FUNCTOR2:def 10` (`Def10`) — `Funct(A, B)`, the set of all (encoded) covariant functors `A → B`. -/
noncomputable def Funct (A B : ALTCAT_1.AltCatStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (functorAmbient A.toAltGraph B.toAltGraph) (fun x =>
    ∃ F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph,
      FUNCTOR0.isFunctor F ∧ FUNCTOR0.isCovariantFunctor F ∧ x = encodeFunctorStr F)

theorem def10 {A B : ALTCAT_1.AltCatStr.{u}}
    (hB : B.carrier ≠ (∅ : TarskiSet.{u})) (x : TarskiSet.{u}) :
    x ∈ Funct A B ↔
      ∃ F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph,
        FUNCTOR0.isFunctor F ∧ FUNCTOR0.isCovariantFunctor F ∧ x = encodeFunctorStr F := by
  unfold Funct
  rw [AXIOMS.sep_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨F, hF, hcov, rfl⟩
    exact ⟨encodeFunctorStr_mem_ambient hB F, F, hF, hcov, rfl⟩

theorem Funct_nonEmpty {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : A.carrier ≠ (∅ : TarskiSet.{u})) (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hTA : ALTCAT_1.isTransitive A.toAltGraph) (hUA : ALTCAT_1.isWithUnits A)
    (hUB : ALTCAT_1.isWithUnits B) :
    Funct A B ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨F, hF, hcov, _⟩ := FUNCTOR0.exists_covariant_contravariant_Functor hA hB hTA hUA hUB
  intro h0
  exact (XBOOLE_0.empty_iff _).mp (h0 ▸ (def10 hB _).mpr ⟨F, hF, hcov, rfl⟩)

/-- Helper: decode an element of `Funct A B` back to its `FunctorStr`. -/
noncomputable def decodeFunctor {A B : ALTCAT_1.AltCatStr.{u}}
    (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    {x : TarskiSet.{u}} (hx : x ∈ Funct A B) :
    FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph :=
  ((def10 hB x).mp hx).choose

theorem decodeFunctor_spec {A B : ALTCAT_1.AltCatStr.{u}}
    (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    {x : TarskiSet.{u}} (hx : x ∈ Funct A B) :
    FUNCTOR0.isFunctor (decodeFunctor hB hx) ∧
      FUNCTOR0.isCovariantFunctor (decodeFunctor hB hx) ∧
      x = encodeFunctorStr (decodeFunctor hB hx) :=
  ((def10 hB x).mp hx).choose_spec

theorem decodeFunctor_encode {A B : ALTCAT_1.AltCatStr.{u}}
    (hB : B.carrier ≠ (∅ : TarskiSet.{u}))
    {F : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph}
    (hx : encodeFunctorStr F ∈ Funct A B) :
    decodeFunctor hB hx = F :=
  encodeFunctorStr_inj (decodeFunctor_spec hB hx).2.2.symm

/-- Natural transformation set between two functors `F, G : A → B`. -/
noncomputable def natTransSet {A B : ALTCAT_1.AltCatStr.{u}}
    (F G : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph) : TarskiSet.{u} :=
  AXIOMS.sep
    (CARD_3.product (PBOOLE.msLambda A.carrier (fun a =>
      ALTCAT_1.homSet B.toAltGraph (FUNCTOR0.objMap F.toBimapStr a) (FUNCTOR0.objMap G.toBimapStr a))))
    (fun t => isNaturallyTransformableTo F G ∧ isNaturalTransformation F G t)

theorem mem_natTransSet_iff {A B : ALTCAT_1.AltCatStr.{u}}
    {F G : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph} (t : TarskiSet.{u}) :
    t ∈ natTransSet F G ↔ isNaturallyTransformableTo F G ∧ isNaturalTransformation F G t := by
  unfold natTransSet
  rw [AXIOMS.sep_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨hntr, hnt⟩
    refine ⟨?_, hntr, hnt⟩
    let N := PBOOLE.msLambda A.carrier (fun a =>
      ALTCAT_1.homSet B.toAltGraph (FUNCTOR0.objMap F.toBimapStr a) (FUNCTOR0.objMap G.toBimapStr a))
    have hNms := PBOOLE.msLambda_isManySortedSet A.carrier (fun a =>
      ALTCAT_1.homSet B.toAltGraph (FUNCTOR0.objMap F.toBimapStr a) (FUNCTOR0.objMap G.toBimapStr a))
    rw [CARD_3.def5 hNms.1]
    refine ⟨t, hnt.1.1.1, rfl, hnt.1.1.2.trans hNms.2.symm, fun a ha => ?_⟩
    have haA : a ∈ A.carrier := hNms.2 ▸ ha
    rw [PBOOLE.msLambda_apply _ haA]
    exact hnt.1.2 a haA

/-- `FUNCTOR2:def 11` (`Def11`) — `Functors(A, B)`, the category of covariant functors `A → B`
and natural transformations between them. -/
noncomputable def Functors (A B : ALTCAT_1.AltCatStr.{u})
    (hA : ALTCAT_1.isAltCategory A) (hB : ALTCAT_1.isAltCategory B) :
    ALTCAT_1.AltCatStr.{u} :=
  letI := Classical.propDecidable
  let Ob := Funct A B
  let Arr := PBOOLE.msLambda (ZFMISC_1.product Ob Ob) (fun p =>
    if h1 : XTUPLE_0.fst p ∈ Ob then
      if h2 : XTUPLE_0.snd p ∈ Ob then
        natTransSet (decodeFunctor hB.1 h1) (decodeFunctor hB.1 h2)
      else (∅ : TarskiSet.{u})
    else (∅ : TarskiSet.{u}))
  let Cmp := PBOOLE.msLambda (ZFMISC_1.product3 Ob Ob Ob) (fun q =>
    if h1 : XTUPLE_0.fst3 q ∈ Ob then
      if h2 : XTUPLE_0.snd3 q ∈ Ob then
        if h3 : XTUPLE_0.thd3 q ∈ Ob then
          let F := decodeFunctor hB.1 h1
          let G := decodeFunctor hB.1 h2
          let H := decodeFunctor hB.1 h3
          PBOOLE.msLambda (ZFMISC_1.product (natTransSet G H) (natTransSet F G))
            (fun pr => transComp F G H (XTUPLE_0.fst pr) (XTUPLE_0.snd pr))
        else (∅ : TarskiSet.{u})
      else (∅ : TarskiSet.{u})
    else (∅ : TarskiSet.{u}))
  have hArr_ms : PBOOLE.isManySortedSet (ZFMISC_1.product Ob Ob) Arr :=
    PBOOLE.msLambda_isManySortedSet _ _
  have hArr_at : ∀ {x y : TarskiSet.{u}} (hx : x ∈ Ob) (hy : y ∈ Ob),
      FUNCT_1.apply Arr (TARSKI.pair x y) =
        natTransSet (decodeFunctor hB.1 hx) (decodeFunctor hB.1 hy) := by
    intro x y hx hy
    dsimp only [Arr]
    rw [PBOOLE.msLambda_apply _ (ZFMISC_1.th87.mpr ⟨hx, hy⟩),
        XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, dite_eq_left hx, dite_eq_left hy]
  have hCmp_bin : ALTCAT_1.isBinComp Ob Arr Cmp := by
    refine ⟨PBOOLE.msLambda_isManySortedSet _ _, fun q hq => ?_⟩
    rcases (ZFMISC_1.def2 _ _ _).mp hq with ⟨ab, c, hab, hc, rfl⟩
    rcases (ZFMISC_1.def2 _ _ _).mp hab with ⟨a, b, ha, hb, rfl⟩
    have hq_eq : TARSKI.pair (TARSKI.pair a b) c = XTUPLE_0.triple a b c := rfl
    rw [hq_eq, ALTCAT_1.brace2_spec.2 a b c ha hb hc, ALTCAT_1.brace1_spec.2 a b c ha hb hc,
        hArr_at hb hc, hArr_at ha hb, hArr_at ha hc]
    dsimp only [Cmp]
    rw [PBOOLE.msLambda_apply _ (hq_eq ▸ hq)]
    have h1 : XTUPLE_0.fst3 (XTUPLE_0.triple a b c) = a := by
      simp [XTUPLE_0.fst3, XTUPLE_0.triple, XTUPLE_0.fst_pair]
    have h2 : XTUPLE_0.snd3 (XTUPLE_0.triple a b c) = b := by
      simp [XTUPLE_0.snd3, XTUPLE_0.triple, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    have h3 : XTUPLE_0.thd3 (XTUPLE_0.triple a b c) = c := by
      simp [XTUPLE_0.thd3, XTUPLE_0.triple, XTUPLE_0.snd_pair]
    rw [dite_eq_left (h1.symm ▸ ha), dite_eq_left (h2.symm ▸ hb), dite_eq_left (h3.symm ▸ hc)]
    have hF : decodeFunctor hB.1 (h1.symm ▸ ha) = decodeFunctor hB.1 ha := by congr 1
    have hG : decodeFunctor hB.1 (h2.symm ▸ hb) = decodeFunctor hB.1 hb := by congr 1
    have hH : decodeFunctor hB.1 (h3.symm ▸ hc) = decodeFunctor hB.1 hc := by congr 1
    rw [hF, hG, hH]
    refine FUNCT_2.functionOf_of (PBOOLE.msLambda_isManySortedSet _ _).1
      (PBOOLE.msLambda_isManySortedSet _ _).2 fun y hy => ?_
    rcases (FUNCT_1.def3 (PBOOLE.msLambda_isManySortedSet _ _).1.2).mp hy with ⟨pr, hpr, rfl⟩
    have hpr' : pr ∈ ZFMISC_1.product
        (natTransSet (decodeFunctor hB.1 hb) (decodeFunctor hB.1 hc))
        (natTransSet (decodeFunctor hB.1 ha) (decodeFunctor hB.1 hb)) :=
      (PBOOLE.msLambda_isManySortedSet (ZFMISC_1.product
        (natTransSet (decodeFunctor hB.1 hb) (decodeFunctor hB.1 hc))
        (natTransSet (decodeFunctor hB.1 ha) (decodeFunctor hB.1 hb))) _).2 ▸ hpr
    rw [PBOOLE.msLambda_apply _ hpr']
    rcases (ZFMISC_1.def2 _ _ _).mp hpr' with ⟨t2, t1, ht2, ht1, rfl⟩
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, mem_natTransSet_iff]
    obtain ⟨hntr1, hnt1⟩ := (mem_natTransSet_iff t1).mp ht1
    obtain ⟨hntr2, hnt2⟩ := (mem_natTransSet_iff t2).mp ht2
    have hsA := decodeFunctor_spec hB.1 ha
    have hsB := decodeFunctor_spec hB.1 hb
    have hsC := decodeFunctor_spec hB.1 hc
    exact ⟨th8 hA.1 hB hsA.1 hsA.2.1 hsB.1 hsB.2.1 hsC.1 hsC.2.1 hntr1 hntr2,
      def8 hA.1 hB hsA.1 hsA.2.1 hsB.1 hsB.2.1 hsC.1 hsC.2.1 hnt1 hnt2⟩
  { carrier := Ob
    Arrows := Arr
    arrows_mss := hArr_ms
    Comp := Cmp
    comp_bin := hCmp_bin }

/-- Defining properties of `Functors(A, B)` (`FUNCTOR2:def 11`): carrier, non-emptiness,
transitivity, hom-sets, and composition. -/
theorem def11 {A B : ALTCAT_1.AltCatStr.{u}}
    (hA : ALTCAT_1.isAltCategory A) (hB : ALTCAT_1.isAltCategory B) :
    (Functors A B hA hB).carrier = Funct A B ∧
    (Functors A B hA hB).carrier ≠ (∅ : TarskiSet.{u}) ∧
    ALTCAT_1.isTransitive (Functors A B hA hB).toAltGraph ∧
    (∀ (F G : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph),
      FUNCTOR0.isFunctor F → FUNCTOR0.isCovariantFunctor F →
      FUNCTOR0.isFunctor G → FUNCTOR0.isCovariantFunctor G →
      ∀ x, x ∈ ALTCAT_1.homSet (Functors A B hA hB).toAltGraph
        (encodeFunctorStr F) (encodeFunctorStr G) ↔
        isNaturallyTransformableTo F G ∧ isNaturalTransformation F G x) ∧
    (∀ (F G H : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph),
      FUNCTOR0.isFunctor F → FUNCTOR0.isCovariantFunctor F →
      FUNCTOR0.isFunctor G → FUNCTOR0.isCovariantFunctor G →
      FUNCTOR0.isFunctor H → FUNCTOR0.isCovariantFunctor H →
      isNaturallyTransformableTo F G → isNaturallyTransformableTo G H →
      ∀ t1 t2, isNaturalTransformation F G t1 → isNaturalTransformation G H t2 →
        ALTCAT_1.comp (Functors A B hA hB)
          (encodeFunctorStr F) (encodeFunctorStr G) (encodeFunctorStr H) t2 t1 =
          transComp F G H t2 t1) := by
  have hhom : ∀ (F G : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph),
      FUNCTOR0.isFunctor F → FUNCTOR0.isCovariantFunctor F →
      FUNCTOR0.isFunctor G → FUNCTOR0.isCovariantFunctor G →
      ALTCAT_1.homSet (Functors A B hA hB).toAltGraph
        (encodeFunctorStr F) (encodeFunctorStr G) = natTransSet F G := by
    intro F G hF hcovF hG hcovG
    have hFm : encodeFunctorStr F ∈ Funct A B := (def10 hB.1 _).mpr ⟨F, hF, hcovF, rfl⟩
    have hGm : encodeFunctorStr G ∈ Funct A B := (def10 hB.1 _).mpr ⟨G, hG, hcovG, rfl⟩
    unfold ALTCAT_1.homSet Functors; dsimp only
    rw [PBOOLE.msLambda_apply _ (ZFMISC_1.th87.mpr ⟨hFm, hGm⟩),
        XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, dite_eq_left hFm, dite_eq_left hGm,
        decodeFunctor_encode hB.1 hFm, decodeFunctor_encode hB.1 hGm]
  refine ⟨rfl, Funct_nonEmpty hA.1 hB.1 hA.2.1 hA.2.2.2 hB.2.2.2, ?_, ?_, ?_⟩
  · intro x y z hx hy hz hxy hyz
    obtain ⟨t1, ht1⟩ := XBOOLE_0.th7 hxy
    obtain ⟨t2, ht2⟩ := XBOOLE_0.th7 hyz
    obtain ⟨F, hF, hcovF, rfl⟩ := (def10 hB.1 x).mp hx
    obtain ⟨G, hG, hcovG, rfl⟩ := (def10 hB.1 y).mp hy
    obtain ⟨H, hH, hcovH, rfl⟩ := (def10 hB.1 z).mp hz
    rw [hhom F G hF hcovF hG hcovG, mem_natTransSet_iff] at ht1
    rw [hhom G H hG hcovG hH hcovH, mem_natTransSet_iff] at ht2
    rw [hhom F H hF hcovF hH hcovH]
    intro h0
    exact (XBOOLE_0.empty_iff (transComp F G H t2 t1)).mp
      (h0 ▸ (mem_natTransSet_iff _).mpr
        ⟨th8 hA.1 hB hF hcovF hG hcovG hH hcovH ht1.1 ht2.1,
         def8 hA.1 hB hF hcovF hG hcovG hH hcovH ht1.2 ht2.2⟩)
  · intro F G hF hcovF hG hcovG x
    rw [hhom F G hF hcovF hG hcovG, mem_natTransSet_iff]
  · intro F G H hF hcovF hG hcovG hH hcovH hFG hGH t1 t2 ht1 ht2
    have hFm : encodeFunctorStr F ∈ Funct A B := (def10 hB.1 _).mpr ⟨F, hF, hcovF, rfl⟩
    have hGm : encodeFunctorStr G ∈ Funct A B := (def10 hB.1 _).mpr ⟨G, hG, hcovG, rfl⟩
    have hHm : encodeFunctorStr H ∈ Funct A B := (def10 hB.1 _).mpr ⟨H, hH, hcovH, rfl⟩
    have ht1' : t1 ∈ natTransSet F G := (mem_natTransSet_iff t1).mpr ⟨hFG, ht1⟩
    have ht2' : t2 ∈ natTransSet G H := (mem_natTransSet_iff t2).mpr ⟨hGH, ht2⟩
    unfold ALTCAT_1.comp ALTCAT_1.compAt Functors; dsimp only
    have htr : XTUPLE_0.triple (encodeFunctorStr F) (encodeFunctorStr G) (encodeFunctorStr H) ∈
        ZFMISC_1.product3 (Funct A B) (Funct A B) (Funct A B) :=
      ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hFm, hGm⟩, hHm⟩
    rw [PBOOLE.msLambda_apply _ htr]
    have h1 : XTUPLE_0.fst3 (XTUPLE_0.triple (encodeFunctorStr F) (encodeFunctorStr G) (encodeFunctorStr H)) =
        encodeFunctorStr F := by simp [XTUPLE_0.fst3, XTUPLE_0.triple, XTUPLE_0.fst_pair]
    have h2 : XTUPLE_0.snd3 (XTUPLE_0.triple (encodeFunctorStr F) (encodeFunctorStr G) (encodeFunctorStr H)) =
        encodeFunctorStr G := by simp [XTUPLE_0.snd3, XTUPLE_0.triple, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    have h3 : XTUPLE_0.thd3 (XTUPLE_0.triple (encodeFunctorStr F) (encodeFunctorStr G) (encodeFunctorStr H)) =
        encodeFunctorStr H := by simp [XTUPLE_0.thd3, XTUPLE_0.triple, XTUPLE_0.snd_pair]
    rw [dite_eq_left (h1.symm ▸ hFm), dite_eq_left (h2.symm ▸ hGm), dite_eq_left (h3.symm ▸ hHm)]
    have hF' : decodeFunctor hB.1 (h1.symm ▸ hFm) = F := by
      have : decodeFunctor hB.1 (h1.symm ▸ hFm) = decodeFunctor hB.1 hFm := by congr 1
      exact this.trans (decodeFunctor_encode hB.1 hFm)
    have hG' : decodeFunctor hB.1 (h2.symm ▸ hGm) = G := by
      have : decodeFunctor hB.1 (h2.symm ▸ hGm) = decodeFunctor hB.1 hGm := by congr 1
      exact this.trans (decodeFunctor_encode hB.1 hGm)
    have hH' : decodeFunctor hB.1 (h3.symm ▸ hHm) = H := by
      have : decodeFunctor hB.1 (h3.symm ▸ hHm) = decodeFunctor hB.1 hHm := by congr 1
      exact this.trans (decodeFunctor_encode hB.1 hHm)
    rw [hF', hG', hH', PBOOLE.msLambda_apply _ (ZFMISC_1.th87.mpr ⟨ht2', ht1'⟩),
        XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

end FUNCTOR2
