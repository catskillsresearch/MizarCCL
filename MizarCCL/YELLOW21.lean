module
public import MizarCCL.WAYBEL33
public import MizarCCL.YELLOW18
public import MizarCCL.YELLOW20
public import MizarCCL.ORDERS_3

public import MizarCCL.WAYBEL22
@[expose] public section

/-!
# YELLOW21 — Categorial Background for Duality Theory

Full 1-to-1 Lean 4 translation of Mizar MML article YELLOW21
("Categorial Background for Duality Theory").
-/

namespace YELLOW21

universe u

open ORDERS_2 (RelStr)
open ALTCAT_1 (AltCatStr homSet)

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem mem_ne {A x : TarskiSet.{u}} (h : x ∈ A) : A ≠ (∅ : TarskiSet.{u}) :=
  fun he => not_mem_empty x (he ▸ h)

/-- An encoded relational structure. -/
def isEncodedRel (a : TarskiSet.{u}) : Prop :=
  ∃ P : RelStr.{u}, ORDERS_3.encodeRelStr P = a

/-- An encoded lattice. -/
def isEncodedLattice (a : TarskiSet.{u}) : Prop :=
  isEncodedRel a ∧ WAYBEL_0.isLATTICE (ORDERS_3.decodeRelStr a)

private theorem encoded_encode (P : RelStr.{u}) :
    isEncodedRel (ORDERS_3.encodeRelStr P) := ⟨P, rfl⟩

private theorem encode_decode {a : TarskiSet.{u}} (h : isEncodedRel a) :
    ORDERS_3.encodeRelStr (ORDERS_3.decodeRelStr a) = a := by
  obtain ⟨P, rfl⟩ := h
  rw [ORDERS_3.decode_encode]

private theorem lattice_encode (P : RelStr.{u}) :
    isEncodedLattice (ORDERS_3.encodeRelStr P) ↔ WAYBEL_0.isLATTICE P := by
  unfold isEncodedLattice
  rw [ORDERS_3.decode_encode]
  exact ⟨fun h => h.2, fun h => ⟨⟨P, rfl⟩, h⟩⟩

/-- YELLOW21:def 1 — interpret a set as a one-sorted structure. -/
noncomputable def asOneSorted (a : TarskiSet.{u}) : STRUCT_0.OneSorted.{u} :=
  have := Classical.propDecidable (isEncodedRel a)
  if isEncodedRel a then ⟨ORDERS_3.carrierOf a⟩ else ⟨a⟩

private theorem asOneSorted_encode (P : RelStr.{u}) :
    asOneSorted (ORDERS_3.encodeRelStr P) = P.toOneSorted := by
  unfold asOneSorted
  rw [ite_eq_left (encoded_encode P), ORDERS_3.carrierOf_encode]

private theorem asOneSorted_decoded {a : TarskiSet.{u}} (h : isEncodedRel a) :
    asOneSorted a = (ORDERS_3.decodeRelStr a).toOneSorted := by
  obtain ⟨P, rfl⟩ := h
  rw [ORDERS_3.decode_encode, asOneSorted_encode]

noncomputable def posetBound (W : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.union (RELAT_1.rng (PBOOLE.msLambda W
    (fun X => ZFMISC_1.product (TARSKI.singleton X)
      (ZFMISC_1.bool (ZFMISC_1.product X X)))))

private theorem encode_mem_bound {W : TarskiSet.{u}} (P : RelStr.{u})
    (h : P.carrier ∈ W) : ORDERS_3.encodeRelStr P ∈ posetBound W := by
  apply (TARSKI.def4 _ _).mpr
  let F := PBOOLE.msLambda W
    (fun X => ZFMISC_1.product (TARSKI.singleton X)
      (ZFMISC_1.bool (ZFMISC_1.product X X)))
  have hF := PBOOLE.msLambda_isManySortedSet W
    (fun X => ZFMISC_1.product (TARSKI.singleton X)
      (ZFMISC_1.bool (ZFMISC_1.product X X)))
  refine ⟨FUNCT_1.apply F P.carrier, ?_, ?_⟩
  · change ORDERS_3.encodeRelStr P ∈ FUNCT_1.apply F P.carrier
    rw [PBOOLE.msLambda_apply _ h]
    exact ZFMISC_1.th87.mpr ⟨(TARSKI.singleton_iff _ _).mpr rfl,
      (ZFMISC_1.def1 _ _).mpr P.internalRel_rel⟩
  · exact (FUNCT_1.def3 hF.1.2).mpr ⟨P.carrier, hF.2.symm ▸ h, rfl⟩

/-- YELLOW21:def 2 — the set of posets whose carriers belong to W. -/
noncomputable def POSETS (W : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (posetBound W) (fun x =>
    isEncodedRel x ∧ ORDERS_2.isPoset (ORDERS_3.decodeRelStr x) ∧
      (asOneSorted x).carrier ∈ W)

theorem def2 (W x : TarskiSet.{u}) :
    x ∈ POSETS W ↔
      isEncodedRel x ∧ ORDERS_2.isPoset (ORDERS_3.decodeRelStr x) ∧
        (asOneSorted x).carrier ∈ W := by
  unfold POSETS
  rw [AXIOMS.sep_iff]
  refine ⟨fun h => h.2, ?_⟩
  intro h
  refine ⟨?_, h⟩
  obtain ⟨P, rfl⟩ := h.1
  apply encode_mem_bound
  have := h.2.2
  rwa [asOneSorted_encode] at this

/-- Cluster registration: a nonempty set determines a nonempty set of posets. -/
theorem reg_POSETS_nonempty {W : TarskiSet.{u}} (hW : W ≠ (∅ : TarskiSet.{u})) :
    POSETS W ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨X, hX⟩ := XBOOLE_0.th7 hW
  let R := AXIOMS.sep (ZFMISC_1.product X X) (fun p => XTUPLE_0.fst p = XTUPLE_0.snd p)
  let P : RelStr.{u} :=
    { carrier := X
      InternalRel := R
      internalRel_rel := fun _ hp => ((AXIOMS.sep_iff _ _ _).mp hp).1 }
  have hR : ∀ x y, ORDERS_2.le P x y ↔ x ∈ X ∧ y ∈ X ∧ x = y := by
    intro x y
    change TARSKI.pair x y ∈ AXIOMS.sep _ _ ↔ _
    rw [AXIOMS.sep_iff, ZFMISC_1.th87, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  have hP : ORDERS_2.isPoset P := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact (hR x x).mpr ⟨hx, hx, rfl⟩
    · intro x y z _ _ _ hxy hyz
      obtain ⟨hx, _, e1⟩ := (hR x y).mp hxy
      obtain ⟨_, hz, e2⟩ := (hR y z).mp hyz
      exact (hR x z).mpr ⟨hx, hz, e1.trans e2⟩
    · intro x y _ _ hxy _
      exact ((hR x y).mp hxy).2.2
  apply mem_ne (x := ORDERS_3.encodeRelStr P)
  apply (def2 _ _).mpr
  rw [ORDERS_3.decode_encode, asOneSorted_encode]
  exact ⟨encoded_encode P, hP, hX⟩

/-- Cluster registration: posets over nonempty carriers form a set of nonempty posets. -/
theorem reg_POSETS_POSetSetLike {W : TarskiSet.{u}}
    (hW : ∀ X, X ∈ W → X ≠ (∅ : TarskiSet.{u})) :
    ORDERS_3.isPOSetSetLike (POSETS W) := by
  intro a ha
  obtain ⟨he, hp, hc⟩ := (def2 W a).mp ha
  refine ⟨ORDERS_3.decodeRelStr a, (encode_decode he).symm, ?_, hp⟩
  rw [asOneSorted_decoded he] at hc
  exact hW _ hc

/-- YELLOW21:def 3 — every object is a one-sorted structure with the same carrier. -/
def isCarrierUnderlaid (C : AltCatStr.{u}) : Prop :=
  ∀ a, a ∈ C.carrier → ∃ P : RelStr.{u},
    a = ORDERS_3.encodeRelStr P ∧ YELLOW18.carrierOf C a = P.carrier

/-- YELLOW21:def 4 — a category of lattices whose morphisms are monotone functions. -/
def isLatticeWise (C : AltCatStr.{u}) : Prop :=
  ALTCAT_1.isSemiFunctional C ∧ YELLOW18.isSetIdInheriting C ∧
    (∀ a, a ∈ C.carrier → isEncodedLattice a) ∧
    ∀ a b, a ∈ C.carrier → b ∈ C.carrier →
      homSet C.toAltGraph a b ⊆
        ORDERS_3.MonFuncs (ORDERS_3.decodeRelStr a) (ORDERS_3.decodeRelStr b)

/-- YELLOW21:def 5 — a lattice-wise category whose objects are complete lattices. -/
def isWithCompleteLattices (C : AltCatStr.{u}) : Prop :=
  isLatticeWise C ∧
    ∀ a, a ∈ C.carrier → LATTICE3.isCompletePoset (ORDERS_3.decodeRelStr a)

/-- Cluster registration: a category of complete lattices is lattice-wise. -/
theorem reg_withCompleteLattices_latticeWise {C : AltCatStr.{u}}
    (h : isWithCompleteLattices C) : isLatticeWise C := h.1

/-- Cluster registration: a lattice-wise category is concrete and carrier-underlaid. -/
theorem reg_latticeWise_concrete {C : AltCatStr.{u}}
    (hC : ALTCAT_3.isCategory C) (h : isLatticeWise C) :
    YELLOW18.isConcrete C ∧ isCarrierUnderlaid C := by
  constructor
  · refine ⟨⟨PBOOLE.msLambda C.carrier (fun a => (ORDERS_3.decodeRelStr a).carrier),
      PBOOLE.msLambda_isManySortedSet _ _, ?_⟩, h.1, h.2.1⟩
    intro a b ha hb f hf
    rw [PBOOLE.msLambda_apply _ ha, PBOOLE.msLambda_apply _ hb]
    exact ((ORDERS_3.MonFuncs_mem _ _ _).mp (h.2.2.2 a b ha hb f hf)).1
  · intro a ha
    have he := (h.2.2.1 a ha).1
    refine ⟨ORDERS_3.decodeRelStr a, (encode_decode he).symm, ?_⟩
    have hid := ALTCAT_1.th19 hC.2.2 ha
    have hf := ((ORDERS_3.MonFuncs_mem _ _ _).mp (h.2.2.2 a a ha ha _ hid)).1
    rw [YELLOW18.carrierOf_obj ha]
    exact ORDERS_3.funcs_dom hf

theorem sch_localCLCatEx (A : TarskiSet.{u}) (hA : A ≠ (∅ : TarskiSet.{u}))
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (h1 : ∀ a, a ∈ A → isEncodedLattice a)
    (h2 : ∀ a b c f g, a ∈ A → b ∈ A → c ∈ A →
      f ∈ FUNCT_2.Funcs (ORDERS_3.decodeRelStr a).carrier (ORDERS_3.decodeRelStr b).carrier →
      g ∈ FUNCT_2.Funcs (ORDERS_3.decodeRelStr b).carrier (ORDERS_3.decodeRelStr c).carrier →
      P a b f → P b c g → P a c (RELAT_1.comp f g))
    (h3 : ∀ a, a ∈ A → P a a (RELAT_1.id (ORDERS_3.decodeRelStr a).carrier)) :
    ∃ C : AltCatStr.{u}, ALTCAT_3.isCategory C ∧ isLatticeWise C ∧ C.carrier = A ∧
      ∀ a b f, a ∈ A → b ∈ A →
        (f ∈ homSet C.toAltGraph a b ↔
          f ∈ ORDERS_3.MonFuncs (ORDERS_3.decodeRelStr a) (ORDERS_3.decodeRelStr b) ∧
            P a b f) := by
  let B := fun a b => AXIOMS.sep
    (ORDERS_3.MonFuncs (ORDERS_3.decodeRelStr a) (ORDERS_3.decodeRelStr b)) (P a b)
  obtain ⟨C, _, hC, hcon, hCA, _, hhom⟩ :=
    YELLOW18.sch_ConcreteCategoryLambda A hA B (fun a => (ORDERS_3.decodeRelStr a).carrier)
      (fun a b c f g ha hb hc _ _ hf hg => by
        obtain ⟨hf1, hf2⟩ := (AXIOMS.sep_iff _ _ _).mp hf
        obtain ⟨hg1, hg2⟩ := (AXIOMS.sep_iff _ _ _).mp hg
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨ORDERS_3.th6 hf1 hg1,
          h2 a b c f g ha hb hc ((ORDERS_3.MonFuncs_mem _ _ _).mp hf1).1
            ((ORDERS_3.MonFuncs_mem _ _ _).mp hg1).1 hf2 hg2⟩)
      (fun a b _ _ f hf =>
        ((ORDERS_3.MonFuncs_mem _ _ _).mp ((AXIOMS.sep_iff _ _ _).mp hf).1).1)
      (fun a ha => (AXIOMS.sep_iff _ _ _).mpr ⟨ORDERS_3.th7 _, h3 a ha⟩)
  have hh : ∀ a b f, a ∈ A → b ∈ A →
      (f ∈ homSet C.toAltGraph a b ↔
        f ∈ ORDERS_3.MonFuncs (ORDERS_3.decodeRelStr a) (ORDERS_3.decodeRelStr b) ∧
          P a b f) := by
    intro a b f ha hb
    rw [hhom a b (hCA.symm ▸ ha) (hCA.symm ▸ hb)]
    exact AXIOMS.sep_iff _ _ _
  refine ⟨C, hC, ⟨hcon.2.1, hcon.2.2, fun a ha => h1 a (hCA ▸ ha), ?_⟩, hCA, hh⟩
  intro a b ha hb f hf
  exact ((hh a b f (hCA ▸ ha) (hCA ▸ hb)).mp hf).1

/-- Cluster registration: there exists a category of complete lattices. -/
theorem reg_exists_withCompleteLattices :
    ∃ C : AltCatStr.{u}, ALTCAT_3.isCategory C ∧ isWithCompleteLattices C := by
  obtain ⟨L, hne, h1, hL⟩ := WAYBEL_2.reg_strict_1element_LATTICE.{u}
  obtain ⟨e, heL⟩ := XBOOLE_0.th7 hne
  have hc : LATTICE3.isCompletePoset L := by
    apply YELLOW_2.th28 hne
    intro A _
    exact ⟨e, heL, fun c hc _ => (h1 c e hc heL) ▸ hL.2.2.1 e heL,
      fun b hb _ => (h1 e b heL hb) ▸ hL.2.2.1 b hb, fun u hu _ _ => h1 u e hu heL⟩
  let A := TARSKI.singleton (ORDERS_3.encodeRelStr L)
  have hA : ∀ a, a ∈ A → a = ORDERS_3.encodeRelStr L :=
    fun a ha => (TARSKI.singleton_iff _ _).mp ha
  obtain ⟨C, hC, hCL, hCA, _⟩ := sch_localCLCatEx A
    (mem_ne ((TARSKI.singleton_iff _ _).mpr rfl)) (fun _ _ _ => True)
    (fun a ha => by rw [hA a ha]; exact (lattice_encode L).mpr hL)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => True.intro)
    (fun _ _ => True.intro)
  refine ⟨C, hC, hCL, ?_⟩
  intro a ha
  rw [hA a (hCA ▸ ha), ORDERS_3.decode_encode]
  exact hc

theorem th1 {C : AltCatStr.{u}} {a : TarskiSet.{u}}
    (_hC : ALTCAT_3.isCategory C) (h : isCarrierUnderlaid C) (ha : a ∈ C.carrier) :
    YELLOW18.carrierOf C a = (asOneSorted a).carrier := by
  obtain ⟨P, rfl, hp⟩ := h a ha
  rw [asOneSorted_encode]
  exact hp

theorem th2 {C : AltCatStr.{u}} {a : TarskiSet.{u}}
    (hC : ALTCAT_3.isCategory C) (hid : YELLOW18.isSetIdInheriting C)
    (h : isCarrierUnderlaid C) (ha : a ∈ C.carrier) :
    ALTCAT_1.idm C a = RELAT_1.id (asOneSorted a).carrier := by
  rw [hid a ha, th1 hC h ha]

/-- YELLOW21 — the lattice associated with an object of a lattice-wise category. -/
noncomputable def latt (a : TarskiSet.{u}) : RelStr.{u} :=
  ORDERS_3.decodeRelStr a

/-- Redefinition: an object of a lattice-wise category is a lattice. -/
theorem latt_redef {C : AltCatStr.{u}} {a : TarskiSet.{u}}
    (h : isLatticeWise C) (ha : a ∈ C.carrier) :
    WAYBEL_0.isLATTICE (latt a) ∧ ORDERS_3.encodeRelStr (latt a) = a ∧
      asOneSorted a = (latt a).toOneSorted :=
  ⟨(h.2.2.1 a ha).2, encode_decode (h.2.2.1 a ha).1,
    asOneSorted_decoded (h.2.2.1 a ha).1⟩

/-- Redefinition: an object of a category of complete lattices is a complete lattice. -/
theorem latt_complete_redef {C : AltCatStr.{u}} {a : TarskiSet.{u}}
    (h : isWithCompleteLattices C) (ha : a ∈ C.carrier) :
    WAYBEL_0.isLATTICE (latt a) ∧ LATTICE3.isCompletePoset (latt a) :=
  ⟨(h.1.2.2.1 a ha).2, h.2 a ha⟩

/-- YELLOW21:def 7 — the monotone function underlying a morphism. -/
def underlyingMorphism (f : TarskiSet.{u}) : TarskiSet.{u} := f

theorem def7 {C : AltCatStr.{u}} {a b f : TarskiSet.{u}}
    (h : isLatticeWise C) (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (hf : f ∈ homSet C.toAltGraph a b) :
    underlyingMorphism f = f ∧
      underlyingMorphism f ∈ ORDERS_3.MonFuncs (latt a) (latt b) :=
  ⟨rfl, h.2.2.2 a b ha hb f hf⟩

theorem th3 {C : AltCatStr.{u}} {a b c f g : TarskiSet.{u}}
    (hC : ALTCAT_3.isCategory C) (h : isLatticeWise C)
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier) (hc : c ∈ C.carrier)
    (hf : f ∈ homSet C.toAltGraph a b) (hg : g ∈ homSet C.toAltGraph b c) :
    ALTCAT_1.comp C a b c g f =
      RELAT_1.comp (underlyingMorphism f) (underlyingMorphism g) :=
  YELLOW18.th36 hC (reg_latticeWise_concrete hC h).1.1 h.1 ha hb hc hf hg

theorem sch_CLCatEx1 (A : TarskiSet.{u}) (hA : A ≠ (∅ : TarskiSet.{u}))
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (h1 : ∀ a, a ∈ A → isEncodedLattice a)
    (h2 : ∀ a b c f g, a ∈ A → b ∈ A → c ∈ A →
      f ∈ FUNCT_2.Funcs (latt a).carrier (latt b).carrier →
      g ∈ FUNCT_2.Funcs (latt b).carrier (latt c).carrier →
      P a b f → P b c g → P a c (RELAT_1.comp f g))
    (h3 : ∀ a, a ∈ A → P a a (RELAT_1.id (latt a).carrier)) :
    ∃ C : AltCatStr.{u}, ALTCAT_3.isCategory C ∧ isLatticeWise C ∧ C.carrier = A ∧
      ∀ a b f, a ∈ C.carrier → b ∈ C.carrier →
        f ∈ ORDERS_3.MonFuncs (latt a) (latt b) →
        (f ∈ homSet C.toAltGraph a b ↔ P a b f) := by
  obtain ⟨C, hC, hL, hCA, hh⟩ := sch_localCLCatEx A hA P h1 h2 h3
  refine ⟨C, hC, hL, hCA, ?_⟩
  intro a b f ha hb hf
  rw [hh a b f (hCA ▸ ha) (hCA ▸ hb)]
  exact ⟨fun h => h.2, fun h => ⟨hf, h⟩⟩

theorem sch_CLCatEx2 (A : TarskiSet.{u})
    (L : TarskiSet.{u} → Prop)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (h1 : ∃ x, isEncodedLattice x ∧ L x ∧ (latt x).carrier ∈ A)
    (h2 : ∀ a b c f g, isEncodedLattice a → isEncodedLattice b → isEncodedLattice c →
      L a → L b → L c →
      f ∈ FUNCT_2.Funcs (latt a).carrier (latt b).carrier →
      g ∈ FUNCT_2.Funcs (latt b).carrier (latt c).carrier →
      P a b f → P b c g → P a c (RELAT_1.comp f g))
    (h3 : ∀ a, isEncodedLattice a → L a → P a a (RELAT_1.id (latt a).carrier)) :
    ∃ C : AltCatStr.{u}, ALTCAT_3.isCategory C ∧ isLatticeWise C ∧
      (∀ x, x ∈ C.carrier ↔ isEncodedLattice x ∧ L x ∧ (latt x).carrier ∈ A) ∧
      ∀ a b f, a ∈ C.carrier → b ∈ C.carrier →
        f ∈ ORDERS_3.MonFuncs (latt a) (latt b) →
        (f ∈ homSet C.toAltGraph a b ↔ P a b f) := by
  let S := AXIOMS.sep (POSETS A) (fun x => isEncodedLattice x ∧ L x)
  have hS : ∀ x, x ∈ S ↔ isEncodedLattice x ∧ L x ∧ (latt x).carrier ∈ A := by
    intro x
    change x ∈ AXIOMS.sep _ _ ↔ _
    rw [AXIOMS.sep_iff, def2]
    constructor
    · rintro ⟨⟨_, _, hc⟩, hl, hL⟩
      rw [asOneSorted_decoded hl.1] at hc
      exact ⟨hl, hL, hc⟩
    · rintro ⟨hl, hL, hc⟩
      refine ⟨⟨hl.1, hl.2.2.2, ?_⟩, hl, hL⟩
      rw [asOneSorted_decoded hl.1]
      exact hc
  obtain ⟨x, hx⟩ := h1
  obtain ⟨C, hC, hCL, hCS, hh⟩ := sch_CLCatEx1 S (mem_ne ((hS x).mpr hx)) P
    (fun a ha => ((hS a).mp ha).1)
    (fun a b c f g ha hb hc hf hg => by
      obtain ⟨la, La, _⟩ := (hS a).mp ha
      obtain ⟨lb, Lb, _⟩ := (hS b).mp hb
      obtain ⟨lc, Lc, _⟩ := (hS c).mp hc
      exact h2 a b c f g la lb lc La Lb Lc hf hg)
    (fun a ha => h3 a ((hS a).mp ha).1 ((hS a).mp ha).2.1)
  exact ⟨C, hC, hCL, fun y => hCS.symm ▸ hS y, hh⟩

private theorem latticeWise_unique {C1 C2 : AltCatStr.{u}}
    (hC1 : ALTCAT_3.isCategory C1) (hC2 : ALTCAT_3.isCategory C2)
    (h1 : isLatticeWise C1) (h2 : isLatticeWise C2)
    (hA : C1.carrier ≠ (∅ : TarskiSet.{u})) (hc : C1.carrier = C2.carrier)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hp1 : ∀ a b f, a ∈ C1.carrier → b ∈ C1.carrier →
      f ∈ ORDERS_3.MonFuncs (latt a) (latt b) → (f ∈ homSet C1.toAltGraph a b ↔ P a b f))
    (hp2 : ∀ a b f, a ∈ C2.carrier → b ∈ C2.carrier →
      f ∈ ORDERS_3.MonFuncs (latt a) (latt b) → (f ∈ homSet C2.toAltGraph a b ↔ P a b f)) :
    C1 = C2 := by
  let B := fun a b => AXIOMS.sep (ORDERS_3.MonFuncs (latt a) (latt b)) (P a b)
  have hcon1 := (reg_latticeWise_concrete hC1 h1).1
  have hcon2 := (reg_latticeWise_concrete hC2 h2).1
  have hb1 : ∀ a b, a ∈ C1.carrier → b ∈ C1.carrier →
      homSet C1.toAltGraph a b = B a b := by
    intro a b ha hb
    apply TARSKI.th1
    intro f
    change f ∈ homSet C1.toAltGraph a b ↔ f ∈ AXIOMS.sep _ _
    rw [AXIOMS.sep_iff]
    constructor
    · intro hf
      have hm := h1.2.2.2 a b ha hb f hf
      exact ⟨hm, (hp1 a b f ha hb hm).mp hf⟩
    · rintro ⟨hm, hp⟩
      exact (hp1 a b f ha hb hm).mpr hp
  have hb2 : ∀ a b, a ∈ C2.carrier → b ∈ C2.carrier →
      homSet C2.toAltGraph a b = B a b := by
    intro a b ha hb
    apply TARSKI.th1
    intro f
    change f ∈ homSet C2.toAltGraph a b ↔ f ∈ AXIOMS.sep _ _
    rw [AXIOMS.sep_iff]
    constructor
    · intro hf
      have hm := h2.2.2.2 a b ha hb f hf
      exact ⟨hm, (hp2 a b f ha hb hm).mp hf⟩
    · rintro ⟨hm, hp⟩
      exact (hp2 a b f ha hb hm).mpr hp
  exact YELLOW18.sch_ConcreteCategoryUniq1 C1.carrier hA B hA hC1 hcon1.1 h1.1
    (hc ▸ hA) hC2 hcon2.1 h2.1 rfl hb1 hc.symm hb2

theorem sch_CLCatUniq1 (A : TarskiSet.{u}) (hA : A ≠ (∅ : TarskiSet.{u}))
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    {C1 C2 : AltCatStr.{u}}
    (hC1 : ALTCAT_3.isCategory C1) (hC2 : ALTCAT_3.isCategory C2)
    (h1 : isLatticeWise C1) (h2 : isLatticeWise C2)
    (hc1 : C1.carrier = A) (hc2 : C2.carrier = A)
    (hp1 : ∀ a b f, a ∈ C1.carrier → b ∈ C1.carrier →
      f ∈ ORDERS_3.MonFuncs (latt a) (latt b) → (f ∈ homSet C1.toAltGraph a b ↔ P a b f))
    (hp2 : ∀ a b f, a ∈ C2.carrier → b ∈ C2.carrier →
      f ∈ ORDERS_3.MonFuncs (latt a) (latt b) → (f ∈ homSet C2.toAltGraph a b ↔ P a b f)) :
    C1 = C2 :=
  latticeWise_unique hC1 hC2 h1 h2 (hc1.symm ▸ hA) (hc1.trans hc2.symm) P hp1 hp2

theorem sch_CLCatUniq2 (A : TarskiSet.{u})
    (L : TarskiSet.{u} → Prop)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    {C1 C2 : AltCatStr.{u}}
    (hC1 : ALTCAT_3.isCategory C1) (hC2 : ALTCAT_3.isCategory C2)
    (h1 : isLatticeWise C1) (h2 : isLatticeWise C2)
    (hn : C1.carrier ≠ (∅ : TarskiSet.{u}))
    (hc1 : ∀ x, x ∈ C1.carrier ↔ isEncodedLattice x ∧ L x ∧ (latt x).carrier ∈ A)
    (hc2 : ∀ x, x ∈ C2.carrier ↔ isEncodedLattice x ∧ L x ∧ (latt x).carrier ∈ A)
    (hp1 : ∀ a b f, a ∈ C1.carrier → b ∈ C1.carrier →
      f ∈ ORDERS_3.MonFuncs (latt a) (latt b) → (f ∈ homSet C1.toAltGraph a b ↔ P a b f))
    (hp2 : ∀ a b f, a ∈ C2.carrier → b ∈ C2.carrier →
      f ∈ ORDERS_3.MonFuncs (latt a) (latt b) → (f ∈ homSet C2.toAltGraph a b ↔ P a b f)) :
    C1 = C2 :=
  latticeWise_unique hC1 hC2 h1 h2 hn
    (TARSKI.th1 (fun x => (hc1 x).trans (hc2 x).symm)) P hp1 hp2


theorem sch_CLCovariantFunctorEx {A B : AltCatStr.{u}}
    (hAC : ALTCAT_3.isCategory A) (hBC : ALTCAT_3.isCategory B)
    (hA : isLatticeWise A) (hB : isLatticeWise B)
    (hAn : A.carrier ≠ (∅ : TarskiSet.{u}))
    (P Q : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (O : TarskiSet.{u} → TarskiSet.{u})
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∀ a b f, a ∈ A.carrier → b ∈ A.carrier →
      (f ∈ homSet A.toAltGraph a b ↔ f ∈ ORDERS_3.MonFuncs (latt a) (latt b) ∧ P a b f))
    (h2 : ∀ a b f, a ∈ B.carrier → b ∈ B.carrier →
      f ∈ FUNCT_2.Funcs (latt a).carrier (latt b).carrier → Q a b f →
      f ∈ homSet B.toAltGraph a b)
    (h3 : ∀ a, a ∈ A.carrier → O a ∈ B.carrier)
    (h4 : ∀ a b f, a ∈ A.carrier → b ∈ A.carrier →
      f ∈ FUNCT_2.Funcs (latt a).carrier (latt b).carrier → P a b f →
      F a b f ∈ FUNCT_2.Funcs (latt (O a)).carrier (latt (O b)).carrier ∧ Q (O a) (O b) (F a b f))
    (h5 : ∀ a, a ∈ A.carrier →
      F a a (RELAT_1.id (latt a).carrier) = RELAT_1.id (latt (O a)).carrier)
    (h6 : ∀ a b c f g, a ∈ A.carrier → b ∈ A.carrier → c ∈ A.carrier →
      f ∈ FUNCT_2.Funcs (latt a).carrier (latt b).carrier →
      g ∈ FUNCT_2.Funcs (latt b).carrier (latt c).carrier →
      P a b f → P b c g → F a c (RELAT_1.comp f g) = RELAT_1.comp (F a b f) (F b c g)) :
    ∃ G : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph,
      FUNCTOR0.isFunctor G ∧ FUNCTOR0.isCovariantFunctor G ∧
      (∀ a, a ∈ A.carrier → FUNCTOR0.objMap G.toBimapStr a = O a) ∧
      ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
        homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ∀ f, f ∈ homSet A.toAltGraph a b → FUNCTOR0.morphMap G a b f = F a b f := by
  have hmap : ∀ a b f, a ∈ A.carrier → b ∈ A.carrier →
      f ∈ homSet A.toAltGraph a b → F a b f ∈ homSet B.toAltGraph (O a) (O b) := by
    intro a b f ha hb hf
    obtain ⟨hm, hp⟩ := (h1 a b f ha hb).mp hf
    obtain ⟨hfun, hq⟩ := h4 a b f ha hb ((ORDERS_3.MonFuncs_mem _ _ _).mp hm).1 hp
    exact h2 _ _ _ (h3 a ha) (h3 b hb) hfun hq
  obtain ⟨a0, ha0⟩ := XBOOLE_0.th7 hAn
  apply YELLOW18.sch_CovariantFunctorLambda
    hAn (mem_ne (h3 a0 ha0)) hAC hBC O F h3
  · intro a b ha hb _ f hf
    exact hmap a b f ha hb hf
  · intro a b c ha hb hc _ _ f g hf hg
    obtain ⟨hfm, hfp⟩ := (h1 a b f ha hb).mp hf
    obtain ⟨hgm, hgp⟩ := (h1 b c g hb hc).mp hg
    have hf' := hmap a b f ha hb hf
    have hg' := hmap b c g hb hc hg
    rw [th3 hAC hA ha hb hc hf hg]
    change F a c (RELAT_1.comp f g) = ALTCAT_1.comp B (O a) (O b) (O c) (F b c g) (F a b f)
    rw [th3 hBC hB (h3 a ha) (h3 b hb) (h3 c hc) hf' hg']
    exact h6 a b c f g ha hb hc ((ORDERS_3.MonFuncs_mem _ _ _).mp hfm).1
      ((ORDERS_3.MonFuncs_mem _ _ _).mp hgm).1 hfp hgp
  · intro a ha
    have hia := th2 hAC hA.2.1 (reg_latticeWise_concrete hAC hA).2 ha
    have hib := th2 hBC hB.2.1 (reg_latticeWise_concrete hBC hB).2 (h3 a ha)
    rw [asOneSorted_decoded (hA.2.2.1 a ha).1] at hia
    rw [asOneSorted_decoded (hB.2.2.1 _ (h3 a ha)).1] at hib
    rw [hia, hib]
    exact h5 a ha

theorem sch_CLContravariantFunctorEx {A B : AltCatStr.{u}}
    (hAC : ALTCAT_3.isCategory A) (hBC : ALTCAT_3.isCategory B)
    (hA : isLatticeWise A) (hB : isLatticeWise B)
    (hAn : A.carrier ≠ (∅ : TarskiSet.{u}))
    (P Q : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (O : TarskiSet.{u} → TarskiSet.{u})
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∀ a b f, a ∈ A.carrier → b ∈ A.carrier →
      (f ∈ homSet A.toAltGraph a b ↔ f ∈ ORDERS_3.MonFuncs (latt a) (latt b) ∧ P a b f))
    (h2 : ∀ a b f, a ∈ B.carrier → b ∈ B.carrier →
      f ∈ FUNCT_2.Funcs (latt a).carrier (latt b).carrier → Q a b f →
      f ∈ homSet B.toAltGraph a b)
    (h3 : ∀ a, a ∈ A.carrier → O a ∈ B.carrier)
    (h4 : ∀ a b f, a ∈ A.carrier → b ∈ A.carrier →
      f ∈ FUNCT_2.Funcs (latt a).carrier (latt b).carrier → P a b f →
      F a b f ∈ FUNCT_2.Funcs (latt (O b)).carrier (latt (O a)).carrier ∧ Q (O b) (O a) (F a b f))
    (h5 : ∀ a, a ∈ A.carrier →
      F a a (RELAT_1.id (latt a).carrier) = RELAT_1.id (latt (O a)).carrier)
    (h6 : ∀ a b c f g, a ∈ A.carrier → b ∈ A.carrier → c ∈ A.carrier →
      f ∈ FUNCT_2.Funcs (latt a).carrier (latt b).carrier →
      g ∈ FUNCT_2.Funcs (latt b).carrier (latt c).carrier →
      P a b f → P b c g → F a c (RELAT_1.comp f g) = RELAT_1.comp (F b c g) (F a b f)) :
    ∃ G : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph,
      FUNCTOR0.isFunctor G ∧ FUNCTOR0.isContravariantFunctor G ∧
      (∀ a, a ∈ A.carrier → FUNCTOR0.objMap G.toBimapStr a = O a) ∧
      ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
        homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ∀ f, f ∈ homSet A.toAltGraph a b → FUNCTOR0.morphMap G a b f = F a b f := by
  have hmap : ∀ a b f, a ∈ A.carrier → b ∈ A.carrier →
      f ∈ homSet A.toAltGraph a b → F a b f ∈ homSet B.toAltGraph (O b) (O a) := by
    intro a b f ha hb hf
    obtain ⟨hm, hp⟩ := (h1 a b f ha hb).mp hf
    obtain ⟨hfun, hq⟩ := h4 a b f ha hb ((ORDERS_3.MonFuncs_mem _ _ _).mp hm).1 hp
    exact h2 _ _ _ (h3 b hb) (h3 a ha) hfun hq
  obtain ⟨a0, ha0⟩ := XBOOLE_0.th7 hAn
  apply YELLOW18.sch_ContravariantFunctorLambda
    hAn (mem_ne (h3 a0 ha0)) hAC hBC O F h3
  · intro a b ha hb _ f hf
    exact hmap a b f ha hb hf
  · intro a b c ha hb hc _ _ f g hf hg
    obtain ⟨hfm, hfp⟩ := (h1 a b f ha hb).mp hf
    obtain ⟨hgm, hgp⟩ := (h1 b c g hb hc).mp hg
    have hf' := hmap a b f ha hb hf
    have hg' := hmap b c g hb hc hg
    rw [th3 hAC hA ha hb hc hf hg]
    change F a c (RELAT_1.comp f g) = ALTCAT_1.comp B (O c) (O b) (O a) (F a b f) (F b c g)
    rw [th3 hBC hB (h3 c hc) (h3 b hb) (h3 a ha) hg' hf']
    exact h6 a b c f g ha hb hc ((ORDERS_3.MonFuncs_mem _ _ _).mp hfm).1
      ((ORDERS_3.MonFuncs_mem _ _ _).mp hgm).1 hfp hgp
  · intro a ha
    have hia := th2 hAC hA.2.1 (reg_latticeWise_concrete hAC hA).2 ha
    have hib := th2 hBC hB.2.1 (reg_latticeWise_concrete hBC hB).2 (h3 a ha)
    rw [asOneSorted_decoded (hA.2.2.1 a ha).1] at hia
    rw [asOneSorted_decoded (hB.2.2.1 _ (h3 a ha)).1] at hib
    rw [hia, hib]
    exact h5 a ha


theorem sch_CLCatIsomorphism {A B : AltCatStr.{u}}
    (hAn : A.carrier ≠ (∅ : TarskiSet.{u})) (hBn : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAC : ALTCAT_3.isCategory A) (hBC : ALTCAT_3.isCategory B)
    (hA : isLatticeWise A) (hB : isLatticeWise B)
    (P Q : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (O : TarskiSet.{u} → TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∀ a b f, a ∈ A.carrier → b ∈ A.carrier →
      (f ∈ homSet A.toAltGraph a b ↔ f ∈ ORDERS_3.MonFuncs (latt a) (latt b) ∧ P a b f))
    (h2 : ∀ a b f, a ∈ B.carrier → b ∈ B.carrier →
      f ∈ homSet B.toAltGraph a b → Q a b f)
    (h3 : ∃ G : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph,
      FUNCTOR0.isFunctor G ∧ FUNCTOR0.isCovariantFunctor G ∧
      (∀ a, a ∈ A.carrier → FUNCTOR0.objMap G.toBimapStr a = O a) ∧
      ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
        homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ∀ f, f ∈ homSet A.toAltGraph a b → FUNCTOR0.morphMap G a b f = F a b f)
    (h4 : ∀ a b, a ∈ A.carrier → b ∈ A.carrier → O a = O b → a = b)
    (h5 : ∀ a b f g, isEncodedLattice a → isEncodedLattice b →
      f ∈ FUNCT_2.Funcs (latt a).carrier (latt b).carrier →
      g ∈ FUNCT_2.Funcs (latt a).carrier (latt b).carrier →
      P a b f → P a b g → F a b f = F a b g → f = g)
    (h6 : ∀ a b f, a ∈ B.carrier → b ∈ B.carrier →
      f ∈ FUNCT_2.Funcs (latt a).carrier (latt b).carrier → Q a b f →
      ∃ c d g, c ∈ A.carrier ∧ d ∈ A.carrier ∧
        g ∈ ORDERS_3.MonFuncs (latt c) (latt d) ∧ P c d g ∧
        a = O c ∧ b = O d ∧ f = F c d g) :
    FUNCTOR0.areIsomorphic A B := by
  apply YELLOW18.sch_CatIsomorphism hAn hBn hAC hBC O F h3 h4
  · intro a b ha hb _ f g hf hg he
    obtain ⟨hf1, hf2⟩ := (h1 a b f ha hb).mp hf
    obtain ⟨hg1, hg2⟩ := (h1 a b g ha hb).mp hg
    exact h5 a b f g (hA.2.2.1 a ha) (hA.2.2.1 b hb)
      ((ORDERS_3.MonFuncs_mem _ _ _).mp hf1).1 ((ORDERS_3.MonFuncs_mem _ _ _).mp hg1).1
      hf2 hg2 he
  · intro a b ha hb _ f hf
    obtain ⟨c, d, g, hc, hd, hg, hp, e1, e2, e3⟩ :=
      h6 a b f ha hb ((ORDERS_3.MonFuncs_mem _ _ _).mp (hB.2.2.2 a b ha hb f hf)).1
        (h2 a b f ha hb hf)
    have hgm := (h1 c d g hc hd).mpr ⟨hg, hp⟩
    exact ⟨c, d, g, hc, hd, mem_ne hgm, hgm, e1, e2, e3⟩

theorem sch_CLCatAntiIsomorphism {A B : AltCatStr.{u}}
    (hAn : A.carrier ≠ (∅ : TarskiSet.{u})) (hBn : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAC : ALTCAT_3.isCategory A) (hBC : ALTCAT_3.isCategory B)
    (hA : isLatticeWise A) (hB : isLatticeWise B)
    (P Q : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (O : TarskiSet.{u} → TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∀ a b f, a ∈ A.carrier → b ∈ A.carrier →
      (f ∈ homSet A.toAltGraph a b ↔ f ∈ ORDERS_3.MonFuncs (latt a) (latt b) ∧ P a b f))
    (h2 : ∀ a b f, a ∈ B.carrier → b ∈ B.carrier →
      f ∈ homSet B.toAltGraph a b → Q a b f)
    (h3 : ∃ G : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph,
      FUNCTOR0.isFunctor G ∧ FUNCTOR0.isContravariantFunctor G ∧
      (∀ a, a ∈ A.carrier → FUNCTOR0.objMap G.toBimapStr a = O a) ∧
      ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
        homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ∀ f, f ∈ homSet A.toAltGraph a b → FUNCTOR0.morphMap G a b f = F a b f)
    (h4 : ∀ a b, a ∈ A.carrier → b ∈ A.carrier → O a = O b → a = b)
    (h5 : ∀ a b f g, isEncodedLattice a → isEncodedLattice b →
      f ∈ FUNCT_2.Funcs (latt a).carrier (latt b).carrier →
      g ∈ FUNCT_2.Funcs (latt a).carrier (latt b).carrier →
      F a b f = F a b g → f = g)
    (h6 : ∀ a b f, a ∈ B.carrier → b ∈ B.carrier →
      f ∈ FUNCT_2.Funcs (latt a).carrier (latt b).carrier → Q a b f →
      ∃ c d g, c ∈ A.carrier ∧ d ∈ A.carrier ∧
        g ∈ ORDERS_3.MonFuncs (latt c) (latt d) ∧ P c d g ∧
        b = O c ∧ a = O d ∧ f = F c d g) :
    FUNCTOR0.areAntiIsomorphic A B := by
  apply YELLOW18.sch_CatAntiIsomorphism hAn hBn hAC hBC O F h3 h4
  · intro a b ha hb _ f g hf hg he
    obtain ⟨hf1, hf2⟩ := (h1 a b f ha hb).mp hf
    obtain ⟨hg1, hg2⟩ := (h1 a b g ha hb).mp hg
    exact h5 a b f g (hA.2.2.1 a ha) (hA.2.2.1 b hb)
      ((ORDERS_3.MonFuncs_mem _ _ _).mp hf1).1 ((ORDERS_3.MonFuncs_mem _ _ _).mp hg1).1
      he
  · intro a b ha hb _ f hf
    obtain ⟨c, d, g, hc, hd, hg, hp, e1, e2, e3⟩ :=
      h6 a b f ha hb ((ORDERS_3.MonFuncs_mem _ _ _).mp (hB.2.2.2 a b ha hb f hf)).1
        (h2 a b f ha hb hf)
    have hgm := (h1 c d g hc hd).mpr ⟨hg, hp⟩
    exact ⟨c, d, g, hc, hd, mem_ne hgm, hgm, e1, e2, e3⟩


private theorem funcs_functionOf {f X Y : TarskiSet.{u}} (h : f ∈ FUNCT_2.Funcs X Y) :
    FUNCT_2.isFunctionOf f X Y := by
  obtain ⟨g, hg, rfl, hd, hr⟩ := (FUNCT_2.def2 _ _ _).mp h
  exact FUNCT_2.functionOf_of hg hd hr

private theorem lattice_ne {C : AltCatStr.{u}} (h : isLatticeWise C)
    {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    (latt a).carrier ≠ (∅ : TarskiSet.{u}) :=
  (h.2.2.1 a ha).2.1.1

private theorem lattice_id {C : AltCatStr.{u}} (hC : ALTCAT_3.isCategory C)
    (h : isLatticeWise C) {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    ALTCAT_1.idm C a = RELAT_1.id (latt a).carrier := by
  have e := th2 hC h.2.1 (reg_latticeWise_concrete hC h).2 ha
  rwa [asOneSorted_decoded (h.2.2.1 a ha).1] at e

/-- YELLOW21:def 8 — every order isomorphism is a morphism of the category. -/
def isWithAllIsomorphisms (C : AltCatStr.{u}) : Prop :=
  ∀ a b, a ∈ C.carrier → b ∈ C.carrier →
    ∀ f, f ∈ FUNCT_2.Funcs (latt a).carrier (latt b).carrier →
      WAYBEL_0.isIsomorphic (latt a) (latt b) f → f ∈ homSet C.toAltGraph a b

/-- Cluster registration: there exists a lattice-wise category containing all isomorphisms. -/
theorem reg_exists_withAllIsomorphisms :
    ∃ C : AltCatStr.{u}, ALTCAT_3.isCategory C ∧ isLatticeWise C ∧
      isWithAllIsomorphisms C := by
  obtain ⟨L, _, _, hL⟩ := WAYBEL_2.reg_strict_1element_LATTICE.{u}
  let A := TARSKI.singleton (ORDERS_3.encodeRelStr L)
  obtain ⟨C, hC, hCL, hCA, hh⟩ := sch_localCLCatEx A
    (mem_ne ((TARSKI.singleton_iff _ _).mpr rfl)) (fun _ _ _ => True)
    (fun a ha => by rw [(TARSKI.singleton_iff _ _).mp ha]; exact (lattice_encode L).mpr hL)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => True.intro)
    (fun _ _ => True.intro)
  refine ⟨C, hC, hCL, ?_⟩
  intro a b ha hb f hf hi
  apply (hh a b f (hCA ▸ ha) (hCA ▸ hb)).mpr
  refine ⟨(ORDERS_3.MonFuncs_mem _ _ _).mpr ⟨hf, ?_⟩, True.intro⟩
  rcases hi with ⟨_, _, _, hm, _, _⟩ | ⟨he, _⟩
  · exact hm
  · exact False.elim (lattice_ne hCL ha he)

theorem th4 {C : AltCatStr.{u}} (hC : ALTCAT_3.isCategory C)
    (h : isLatticeWise C) (hall : isWithAllIsomorphisms C)
    {a b f : TarskiSet.{u}} (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (hf : f ∈ homSet C.toAltGraph a b)
    (hi : WAYBEL_0.isIsomorphic (latt a) (latt b) (underlyingMorphism f)) :
    ALTCAT_3.isIso C a b f := by
  have hff := ((ORDERS_3.MonFuncs_mem _ _ _).mp (h.2.2.2 a b ha hb f hf)).1
  obtain ⟨_, g, hg, hgm, hgf, hfg⟩ :=
    (YELLOW16.th15 (lattice_ne h ha) (lattice_ne h hb) (funcs_functionOf hff)).mp hi
  have hgF : g ∈ FUNCT_2.Funcs (latt b).carrier (latt a).carrier :=
    FUNCT_2.th8 hg (fun e => False.elim (lattice_ne h ha e))
  have hgi : WAYBEL_0.isIsomorphic (latt b) (latt a) g :=
    (YELLOW16.th15 (lattice_ne h hb) (lattice_ne h ha) hg).mpr
      ⟨hgm, f, funcs_functionOf hff,
        ((ORDERS_3.MonFuncs_mem _ _ _).mp (h.2.2.2 a b ha hb f hf)).2, hfg, hgf⟩
  have hgc := hall b a hb ha g hgF hgi
  have hL : ALTCAT_3.isLeftInverseOf C b a g f := by
    change ALTCAT_1.comp C a b a g f = _
    rw [th3 hC h ha hb ha hf hgc, lattice_id hC h ha]
    exact hfg
  have hR : ALTCAT_3.isRightInverseOf C a b g f := by
    change ALTCAT_1.comp C b a b f g = _
    rw [th3 hC h hb ha hb hgc hf, lattice_id hC h hb]
    exact hgf
  unfold ALTCAT_3.isIso
  rw [ALTCAT_3.inv_eq hC ha hb hf hgc hL hR]
  exact ⟨hgc, hR, hL⟩

theorem th5 {C : AltCatStr.{u}} (hC : ALTCAT_3.isCategory C)
    (h : isLatticeWise C) {a b f : TarskiSet.{u}}
    (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (hf : f ∈ homSet C.toAltGraph a b) (hi : ALTCAT_3.isIso C a b f) :
    WAYBEL_0.isIsomorphic (latt a) (latt b) (underlyingMorphism f) := by
  obtain ⟨hg, hfg, hgf⟩ := hi
  have hfm := (ORDERS_3.MonFuncs_mem _ _ _).mp (h.2.2.2 a b ha hb f hf)
  have hgm := (ORDERS_3.MonFuncs_mem _ _ _).mp (h.2.2.2 b a hb ha _ hg)
  rw [th3 hC h hb ha hb hg hf, lattice_id hC h hb] at hfg
  rw [th3 hC h ha hb ha hf hg, lattice_id hC h ha] at hgf
  exact (YELLOW16.th15 (lattice_ne h ha) (lattice_ne h hb) (funcs_functionOf hfm.1)).mpr
    ⟨hfm.2, _, funcs_functionOf hgm.1, hgm.2, hfg, hgf⟩

theorem sch_CLCatEquivalence {A B : AltCatStr.{u}}
    (hAn : A.carrier ≠ (∅ : TarskiSet.{u})) (hBn : B.carrier ≠ (∅ : TarskiSet.{u}))
    (hAC : ALTCAT_3.isCategory A) (hBC : ALTCAT_3.isCategory B)
    (hA : isLatticeWise A) (hB : isLatticeWise B)
    (P Q : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (O1 O2 AA BB : TarskiSet.{u} → TarskiSet.{u})
    (F1 F2 : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (h1 : ∀ a b f, a ∈ A.carrier → b ∈ A.carrier →
      f ∈ ORDERS_3.MonFuncs (latt a) (latt b) → (f ∈ homSet A.toAltGraph a b ↔ P a b f))
    (h2 : ∀ a b f, a ∈ B.carrier → b ∈ B.carrier →
      f ∈ ORDERS_3.MonFuncs (latt a) (latt b) → (f ∈ homSet B.toAltGraph a b ↔ Q a b f))
    (h3 : ∃ G : FUNCTOR0.FunctorStr A.toAltGraph B.toAltGraph,
      FUNCTOR0.isFunctor G ∧ FUNCTOR0.isCovariantFunctor G ∧
      (∀ a, a ∈ A.carrier → FUNCTOR0.objMap G.toBimapStr a = O1 a) ∧
      ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
        homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ∀ f, f ∈ homSet A.toAltGraph a b → FUNCTOR0.morphMap G a b f = F1 a b f)
    (h4 : ∃ G : FUNCTOR0.FunctorStr B.toAltGraph A.toAltGraph,
      FUNCTOR0.isFunctor G ∧ FUNCTOR0.isCovariantFunctor G ∧
      (∀ a, a ∈ B.carrier → FUNCTOR0.objMap G.toBimapStr a = O2 a) ∧
      ∀ a b, a ∈ B.carrier → b ∈ B.carrier →
        homSet B.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
        ∀ f, f ∈ homSet B.toAltGraph a b → FUNCTOR0.morphMap G a b f = F2 a b f)
    (h5 : ∀ a, a ∈ A.carrier →
      AA a ∈ ORDERS_3.MonFuncs (latt (O2 (O1 a))) (latt a) ∧
      WAYBEL_0.isIsomorphic (latt (O2 (O1 a))) (latt a) (AA a) ∧
      P (O2 (O1 a)) a (AA a) ∧ P a (O2 (O1 a)) (FUNCT_1.inv (AA a)))
    (h6 : ∀ a, a ∈ B.carrier →
      BB a ∈ ORDERS_3.MonFuncs (latt a) (latt (O1 (O2 a))) ∧
      WAYBEL_0.isIsomorphic (latt a) (latt (O1 (O2 a))) (BB a) ∧
      Q a (O1 (O2 a)) (BB a) ∧ Q (O1 (O2 a)) a (FUNCT_1.inv (BB a)))
    (h7 : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      homSet A.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ homSet A.toAltGraph a b →
        RELAT_1.comp (F2 (O1 a) (O1 b) (F1 a b f)) (AA b) = RELAT_1.comp (AA a) f)
    (h8 : ∀ a b, a ∈ B.carrier → b ∈ B.carrier →
      homSet B.toAltGraph a b ≠ (∅ : TarskiSet.{u}) →
      ∀ f, f ∈ homSet B.toAltGraph a b →
        RELAT_1.comp (BB a) (F1 (O2 a) (O2 b) (F2 a b f)) = RELAT_1.comp f (BB b)) :
    YELLOW18.areEquivalent A B hAn hBn := by
  have hinv : ∀ (C : AltCatStr.{u}) (R : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop),
      isLatticeWise C →
      (∀ a b f, a ∈ C.carrier → b ∈ C.carrier →
        f ∈ ORDERS_3.MonFuncs (latt a) (latt b) → (f ∈ homSet C.toAltGraph a b ↔ R a b f)) →
      ∀ a b f, a ∈ C.carrier → b ∈ C.carrier →
        f ∈ ORDERS_3.MonFuncs (latt a) (latt b) →
        WAYBEL_0.isIsomorphic (latt a) (latt b) f →
        R a b f → R b a (FUNCT_1.inv f) →
        f ∈ homSet C.toAltGraph a b ∧
          FUNCT_1.inv f ∈ homSet C.toAltGraph b a ∧ FUNCT_1.isOneToOne f := by
    intro C R hC hR a b f ha hb hf hi hp hq
    rcases hi with ⟨_, _, h11, _, hif, him⟩ | ⟨he, _⟩
    · have hm : FUNCT_1.inv f ∈ ORDERS_3.MonFuncs (latt b) (latt a) :=
        (ORDERS_3.MonFuncs_mem _ _ _).mpr
          ⟨FUNCT_2.th8 hif (fun e => False.elim (lattice_ne hC ha e)), him⟩
      exact ⟨(hR a b f ha hb hf).mpr hp, (hR b a _ hb ha hm).mpr hq, h11⟩
    · exact False.elim (lattice_ne hC ha he)
  apply YELLOW18.sch_ConcreteCatEquivalence hAn hBn hAC hBC
    (reg_latticeWise_concrete hAC hA).1.1 hA.1
    (reg_latticeWise_concrete hBC hB).1.1 hB.1
    O1 O2 F1 F2 AA BB h3 h4
  · intro a b ha hb e
    subst a
    obtain ⟨hf, hi, hp, hq⟩ := h5 b hb
    exact hinv A P hA h1 _ _ _ ha hb hf hi hp hq
  · intro a b ha hb e
    subst b
    obtain ⟨hf, hi, hp, hq⟩ := h6 a ha
    exact hinv B Q hB h2 _ _ _ ha hb hf hi hp hq
  · exact h7
  · exact h8


/-- YELLOW21:def 9 — a relation has an upper bound for its whole field. -/
def isUpperBoundedRel (R : TarskiSet.{u}) : Prop :=
  ∃ x, ∀ y, y ∈ RELAT_1.field R → TARSKI.pair y x ∈ R

theorem lm1 (X x : TarskiSet.{u}) :
    x ∈ X ↔ X = (X \ TARSKI.singleton x) ∪ TARSKI.singleton x := by
  constructor
  · intro hx
    apply TARSKI.th1
    intro y
    rw [XBOOLE_0.def3, XBOOLE_0.def5, TARSKI.singleton_iff]
    constructor
    · intro hy
      by_cases e : y = x
      · exact Or.inr e
      · exact Or.inl ⟨hy, e⟩
    · rintro (⟨hy, _⟩ | rfl)
      · exact hy
      · exact hx
  · intro e
    have hx : x ∈ (X \ TARSKI.singleton x) ∪ TARSKI.singleton x :=
      (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.singleton_iff _ _).mpr rfl))
    rwa [← e] at hx

/-- Cluster registration: well-orderings are reflexive, transitive, antisymmetric,
connected, and well-founded. -/
theorem reg_wellOrdering_properties {R : TarskiSet.{u}} (h : WELLORD1.isWellOrdering R) :
    RELAT_2.isReflexive R ∧ RELAT_2.isTransitive R ∧ RELAT_2.isAntisymmetric R ∧
      RELAT_2.isConnected R ∧ WELLORD1.isWellFounded R := h

/-- Cluster registration: there exists a well-ordering relation. -/
theorem reg_exists_wellOrdering :
    ∃ R : TarskiSet.{u}, RELAT_1.isRelation R ∧ WELLORD1.isWellOrdering R := by
  refine ⟨∅, ?_, ?_⟩
  · intro x hx
    exact False.elim (not_mem_empty x hx)
  · have hf : ∀ x : TarskiSet.{u}, x ∈ RELAT_1.field (∅ : TarskiSet.{u}) → False := by
      intro x hx
      rcases (XBOOLE_0.def3 _ _ _).mp hx with h | h
      · obtain ⟨y, hy⟩ := (RELAT_1.dom_iff _ _).mp h
        exact not_mem_empty _ hy
      · obtain ⟨y, hy⟩ := (RELAT_1.rng_iff _ _).mp h
        exact not_mem_empty _ hy
    refine ⟨fun x hx => False.elim (hf x hx),
      fun x _ _ hx => False.elim (hf x hx),
      fun x _ hx => False.elim (hf x hx),
      fun x _ hx => False.elim (hf x hx), ?_⟩
    intro Y hY hne
    obtain ⟨a, ha⟩ := XBOOLE_0.th7 hne
    exact False.elim (hf a (hY a ha))

/-- The relation induced by pulling R back along an injective function f. -/
noncomputable def pullbackRel (f R : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.comp (RELAT_1.comp f R) (FUNCT_1.inv f)

theorem th6 {f R : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (_h11 : FUNCT_1.isOneToOne f) (_hR : RELAT_1.isRelation R) (x y : TarskiSet.{u}) :
    TARSKI.pair x y ∈ pullbackRel f R ↔
      x ∈ RELAT_1.dom f ∧ y ∈ RELAT_1.dom f ∧
        TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply f y) ∈ R := by
  unfold pullbackRel
  rw [RELAT_1.def8]
  constructor
  · rintro ⟨a, ha, hay⟩
    obtain ⟨b, hxb, hba⟩ := (RELAT_1.def8 _ _ _ _).mp ha
    obtain ⟨hx, rfl⟩ := (FUNCT_1.th1 hf.2).mp hxb
    have hya : TARSKI.pair y a ∈ f := (RELAT_1.def7 _ _ _).mp hay
    obtain ⟨hy, rfl⟩ := (FUNCT_1.th1 hf.2).mp hya
    exact ⟨hx, hy, hba⟩
  · rintro ⟨hx, hy, h⟩
    refine ⟨FUNCT_1.apply f y, (RELAT_1.def8 _ _ _ _).mpr
      ⟨FUNCT_1.apply f x, (FUNCT_1.th1 hf.2).mpr ⟨hx, rfl⟩, h⟩, ?_⟩
    exact (RELAT_1.def7 _ _ _).mpr ((FUNCT_1.th1 hf.2).mpr ⟨hy, rfl⟩)

private theorem pullback_field {f R x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (h11 : FUNCT_1.isOneToOne f) (hR : RELAT_1.isRelation R)
    (hx : x ∈ RELAT_1.field (pullbackRel f R)) :
    x ∈ RELAT_1.dom f ∧ FUNCT_1.apply f x ∈ RELAT_1.field R := by
  rcases (XBOOLE_0.def3 _ _ _).mp hx with h | h
  · obtain ⟨y, hy⟩ := (RELAT_1.dom_iff _ _).mp h
    obtain ⟨h1, _, h3⟩ := (th6 hf h11 hR x y).mp hy
    exact ⟨h1, (RELAT_1.th15 h3).1⟩
  · obtain ⟨y, hy⟩ := (RELAT_1.rng_iff _ _).mp h
    obtain ⟨_, h2, h3⟩ := (th6 hf h11 hR y x).mp hy
    exact ⟨h2, (RELAT_1.th15 h3).2⟩

/-- Cluster registration: pulling back a reflexive relation along an injection. -/
theorem reg_pullback_reflexive {f R : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (h11 : FUNCT_1.isOneToOne f) (hR : RELAT_1.isRelation R)
    (hr : RELAT_2.isReflexive R) : RELAT_2.isReflexive (pullbackRel f R) := by
  intro x hx
  obtain ⟨h1, h2⟩ := pullback_field hf h11 hR hx
  exact (th6 hf h11 hR x x).mpr ⟨h1, h1, hr _ h2⟩

/-- Cluster registration: pulling back an antisymmetric relation along an injection. -/
theorem reg_pullback_antisymmetric {f R : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (h11 : FUNCT_1.isOneToOne f) (hR : RELAT_1.isRelation R)
    (hr : RELAT_2.isAntisymmetric R) : RELAT_2.isAntisymmetric (pullbackRel f R) := by
  intro x y _ _ hxy hyx
  obtain ⟨hx, hy, h1⟩ := (th6 hf h11 hR x y).mp hxy
  obtain ⟨_, _, h2⟩ := (th6 hf h11 hR y x).mp hyx
  exact h11 x y hx hy (hr _ _ (RELAT_1.th15 h1).1 (RELAT_1.th15 h1).2 h1 h2)

/-- Cluster registration: pulling back a transitive relation along an injection. -/
theorem reg_pullback_transitive {f R : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (h11 : FUNCT_1.isOneToOne f) (hR : RELAT_1.isRelation R)
    (hr : RELAT_2.isTransitive R) : RELAT_2.isTransitive (pullbackRel f R) := by
  intro x y z _ _ _ hxy hyz
  obtain ⟨hx, _, h1⟩ := (th6 hf h11 hR x y).mp hxy
  obtain ⟨_, hz, h2⟩ := (th6 hf h11 hR y z).mp hyz
  exact (th6 hf h11 hR x z).mpr ⟨hx, hz,
    hr _ _ _ (RELAT_1.th15 h1).1 (RELAT_1.th15 h1).2 (RELAT_1.th15 h2).2 h1 h2⟩


theorem th7 {X A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A)
    (he : TARSKI.are_equipotent X A) :
    ∃ R, ∃ hR : WELLORD1.isWellOrdering R,
      ORDERS_1.isOrderOf R X ∧ WELLORD1.wellOrders R X ∧
        WELLORD2.order_type_of hR = A := by
  obtain ⟨f, hf, h11, hd, hr⟩ := (WELLORD2.are_equipotent_fun X A).mp he
  let R := pullbackRel f (WELLORD2.RelIncl A)
  have hI := WELLORD2.RelIncl_isRelation A
  have hchar : ∀ x y, TARSKI.pair x y ∈ R ↔
      x ∈ X ∧ y ∈ X ∧ FUNCT_1.apply f x ⊆ FUNCT_1.apply f y := by
    intro x y
    change TARSKI.pair x y ∈ pullbackRel _ _ ↔ _
    rw [th6 hf h11 hI, WELLORD2.RelIncl_char, hd]
    constructor
    · rintro ⟨hx, hy, _, _, hs⟩
      exact ⟨hx, hy, hs⟩
    · rintro ⟨hx, hy, hs⟩
      exact ⟨hx, hy, hr ▸ FUNCT_1.th3 hf.2 (hd.symm ▸ hx),
        hr ▸ FUNCT_1.th3 hf.2 (hd.symm ▸ hy), hs⟩
  have hrefl : ∀ x, x ∈ X → TARSKI.pair x x ∈ R :=
    fun x hx => (hchar x x).mpr ⟨hx, hx, fun _ h => h⟩
  have hfield : RELAT_1.field R = X := by
    apply TARSKI.th1
    intro x
    constructor
    · intro hx
      have := (pullback_field hf h11 hI hx).1
      rwa [hd] at this
    · intro hx
      exact (RELAT_1.th15 (hrefl x hx)).1
  have hdom : RELAT_1.dom R = X := by
    apply TARSKI.th1
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (RELAT_1.dom_iff _ _).mp hx
      exact ((hchar x y).mp hy).1
    · intro hx
      exact RELAT_1.pair_mem_dom (hrefl x hx)
  have hrng : RELAT_1.rng R ⊆ X := by
    intro x hx
    obtain ⟨y, hy⟩ := (RELAT_1.rng_iff _ _).mp hx
    exact ((hchar y x).mp hy).2.1
  have hIso : WELLORD1.isIsomorphismOf f R (WELLORD2.RelIncl A) := by
    refine ⟨hf, hd.trans hfield.symm, hr.trans (WELLORD2.RelIncl_field A).symm, h11, ?_⟩
    intro a b
    exact th6 hf h11 hI a b |>.trans (by rw [hd, hfield])
  have hW := WELLORD1.th43 (WELLORD1.th39 hIso)
  have hWI := WELLORD2.RelIncl_wellOrdering hA
  have hRW : WELLORD1.isWellOrdering R :=
    ⟨hW.1 hWI.1, hW.2.1 hWI.2.1, hW.2.2.2.1 hWI.2.2.1,
      hW.2.2.1 hWI.2.2.2.1, hW.2.2.2.2 hWI.2.2.2.2⟩
  have hsub : R ⊆ ZFMISC_1.product X X := by
    have hrel : RELAT_1.isRelation R := RELAT_1.comp_isRelation _ _
    intro z hz
    obtain ⟨a, b, rfl⟩ := hrel z hz
    obtain ⟨ha, hb, _⟩ := (hchar a b).mp hz
    exact ZFMISC_1.th87.mpr ⟨ha, hb⟩
  refine ⟨R, hRW, ⟨hsub, hdom, hRW.1, hRW.2.2.1, hRW.2.1⟩, ?_, ?_⟩
  · rw [← hfield]
    exact (WELLORD1.th4 R).mpr hRW
  · exact WELLORD2.order_type_unique hRW hA ⟨f, hIso⟩


/-- Cluster registration: every nonempty set has an upper-bounded well-ordering. -/
theorem reg_exists_upperBounded_wellOrdering {X : TarskiSet.{u}}
    (hX : X ≠ (∅ : TarskiSet.{u})) :
    ∃ R, ORDERS_1.isOrderOf R X ∧ WELLORD1.isWellOrdering R ∧ isUpperBoundedRel R := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hX
  let C := CARD_1.card (X \ TARSKI.singleton x)
  have hC : ORDINAL1.isOrdinal C := by
    obtain ⟨B, hB, e, _⟩ := CARD_1.card_isCardinal (X \ TARSKI.singleton x)
    change ORDINAL1.isOrdinal (CARD_1.card _)
    rw [e]
    exact hB
  have hA : ORDINAL1.isOrdinal (ORDINAL1.succ C) := ORDINAL1.th17 hC
  have hempty : ∀ Y : TarskiSet.{u}, (∀ z, z ∉ Y) → Y = (∅ : TarskiSet.{u}) := by
    intro Y h
    apply TARSKI.th1
    intro z
    exact ⟨fun hz => False.elim (h z hz), fun hz => False.elim (not_mem_empty z hz)⟩
  have hd1 : XBOOLE_0.misses (X \ TARSKI.singleton x) (TARSKI.singleton x) := by
    apply hempty
    intro z hz
    obtain ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp hz
    exact ((XBOOLE_0.def5 _ _ _).mp h1).2 h2
  have hd2 : XBOOLE_0.misses C (TARSKI.singleton C) := by
    apply hempty
    intro z hz
    obtain ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp hz
    have e := (TARSKI.singleton_iff _ _).mp h2
    exact ORDINAL1.not_mem_self C (e ▸ h1)
  have hs : TARSKI.are_equipotent (TARSKI.singleton x) (TARSKI.singleton C) := by
    refine ⟨TARSKI.singleton (TARSKI.pair x C), ?_, ?_, ?_⟩
    · intro a ha
      have e := (TARSKI.singleton_iff _ _).mp ha
      subst a
      exact ⟨C, (TARSKI.singleton_iff _ _).mpr rfl, (TARSKI.singleton_iff _ _).mpr rfl⟩
    · intro b hb
      have e := (TARSKI.singleton_iff _ _).mp hb
      subst b
      exact ⟨x, (TARSKI.singleton_iff _ _).mpr rfl, (TARSKI.singleton_iff _ _).mpr rfl⟩
    · intro a b c d h1 h2
      have e1 := TARSKI.pair_inj.mp ((TARSKI.singleton_iff _ _).mp h1)
      have e2 := TARSKI.pair_inj.mp ((TARSKI.singleton_iff _ _).mp h2)
      exact ⟨fun _ => e1.2.trans e2.2.symm, fun _ => e1.1.trans e2.1.symm⟩
  have he := CARD_1.th31 hd1 hd2 (CARD_1.def2 (X \ TARSKI.singleton x)) hs
  rw [← (lm1 X x).mp hx, ← ORDINAL1.succ_def] at he
  obtain ⟨R, hR, hO, _, ht⟩ := th7 hA he
  refine ⟨R, hO, hR, ?_⟩
  obtain ⟨f, hf⟩ := WELLORD2.def2 hR
  have hf' := hf
  obtain ⟨hff, hfd, hfr, _, hfc⟩ := hf'
  rw [WELLORD2.RelIncl_field, ht] at hfr
  obtain ⟨a, ha, hea⟩ := (FUNCT_1.def3 hff.2).mp (hfr.symm ▸ ORDINAL1.th6 C)
  refine ⟨a, ?_⟩
  intro y hy
  apply (hfc y a).mpr
  refine ⟨hy, hfd ▸ ha, (WELLORD2.RelIncl_char _ _ _).mpr ?_⟩
  have hyf : FUNCT_1.apply f y ∈ ORDINAL1.succ C := hfr ▸ FUNCT_1.th3 hff.2 (hfd.symm ▸ hy)
  rw [ht, ← hea]
  refine ⟨hyf, ORDINAL1.th6 C, ?_⟩
  exact (ORDINAL1.th22 (ORDINAL1.th13 hA hyf) hC).mp hyf


private theorem reflexive_field {P : RelStr.{u}} (h : ORDERS_2.isReflexive P) :
    RELAT_1.field P.InternalRel = P.carrier := by
  apply TARSKI.th1
  intro x
  constructor
  · intro hx
    rcases (XBOOLE_0.def3 _ _ _).mp hx with hd | hr
    · obtain ⟨y, hy⟩ := (RELAT_1.dom_iff _ _).mp hd
      exact (ZFMISC_1.th87.mp (P.internalRel_rel _ hy)).1
    · obtain ⟨y, hy⟩ := (RELAT_1.rng_iff _ _).mp hr
      exact (ZFMISC_1.th87.mp (P.internalRel_rel _ hy)).2
  · intro hx
    exact (RELAT_1.th15 (h x hx)).1

theorem th8 {P : RelStr.{u}} (hP : ORDERS_2.isReflexive P)
    (hne : P.carrier ≠ (∅ : TarskiSet.{u})) :
    YELLOW_0.isUpperBounded P ↔ isUpperBoundedRel P.InternalRel := by
  have hf := reflexive_field hP
  constructor
  · rintro ⟨x, _, hx⟩
    refine ⟨x, ?_⟩
    intro y hy
    have hy' : y ∈ P.carrier := hf ▸ hy
    exact hx y hy' hy'
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := XBOOLE_0.th7 hne
    have hyx := hx y (hf.symm ▸ hy)
    refine ⟨x, (ZFMISC_1.th87.mp (P.internalRel_rel _ hyx)).2, ?_⟩
    intro z hz _
    exact hx z (hf.symm ▸ hz)

theorem th9 {P : RelStr.{u}} (hP : ORDERS_2.isPoset P)
    (hne : P.carrier ≠ (∅ : TarskiSet.{u}))
    (hb : YELLOW_0.isUpperBounded P) (hw : WELLORD1.isWellOrdering P.InternalRel) :
    WAYBEL_0.isConnected P ∧ LATTICE3.isCompletePoset P ∧ WAYBEL_3.isContinuous P := by
  have hf := reflexive_field hP.1
  have hc : WAYBEL_0.isConnected P := by
    intro x y hx hy
    by_cases e : x = y
    · subst y
      exact Or.inl (hP.1 x hx)
    · exact hw.2.2.2.1 x y (hf.symm ▸ hx) (hf.symm ▸ hy) e
  have hcomp : LATTICE3.isCompletePoset P := by
    intro X
    let Y := AXIOMS.sep P.carrier (fun a => LATTICE3.isSetLEThan P X a)
    obtain ⟨b, hbP, hbx⟩ := hb
    have hbY : b ∈ Y := (AXIOMS.sep_iff _ _ _).mpr ⟨hbP, fun c hc _ => hbx c hc hc⟩
    have hY : Y ⊆ RELAT_1.field P.InternalRel := by
      intro a ha
      rw [hf]
      exact ((AXIOMS.sep_iff _ _ _).mp ha).1
    obtain ⟨a, ha, hmin⟩ := WELLORD1.th6 hw hY (mem_ne hbY)
    obtain ⟨haP, haX⟩ := (AXIOMS.sep_iff _ _ _).mp ha
    exact ⟨a, haP, haX, fun c hc hcx => hmin c ((AXIOMS.sep_iff _ _ _).mpr ⟨hc, hcx⟩)⟩
  refine ⟨hc, hcomp, ?_⟩
  have hchain : WAYBEL_0.isChain P := ⟨hc, hne, hP⟩
  obtain ⟨m, hm, hmin⟩ := WELLORD1.th6 hw (Y := P.carrier)
    (fun _ h => hf.symm ▸ h) hne
  have hlb : YELLOW_0.isLowerBounded P := ⟨m, hm, fun c hcP _ => hmin c hcP⟩
  exact WAYBEL_3.reg_continuous_of_approx ⟨(LATTICE3.th12 hcomp).1, hP⟩ hlb
    (fun X _ _ _ => hcomp X) (WAYBEL_3.reg_complete_chain_approx hchain hcomp)


theorem th10 {P : RelStr.{u}} (hP : ORDERS_2.isPoset P)
    (hne : P.carrier ≠ (∅ : TarskiSet.{u}))
    (hb : YELLOW_0.isUpperBounded P) (hw : WELLORD1.isWellOrdering P.InternalRel)
    {x y : TarskiSet.{u}} (hx : x ∈ P.carrier) (hy : y ∈ P.carrier)
    (hyx : ORDERS_2.lt P y x) :
    ∃ z, z ∈ P.carrier ∧ WAYBEL_3.isCompact P z ∧
      ORDERS_2.le P y z ∧ ORDERS_2.le P z x := by
  obtain ⟨hconn, hcomp, _⟩ := th9 hP hne hb hw
  have hf := reflexive_field hP.1
  let A := WELLORD2.order_type_of hw
  have hA : ORDINAL1.isOrdinal A := WELLORD2.order_type_of_ordinal hw
  obtain ⟨f, hff, hfd, hfr, h11, hfc⟩ := WELLORD2.def2 hw
  rw [hf] at hfd hfc
  rw [WELLORD2.RelIncl_field] at hfr
  have hfrA : RELAT_1.rng f = A := hfr
  have hmap : ∀ a, a ∈ P.carrier → FUNCT_1.apply f a ∈ A :=
    fun a ha => hfrA ▸ FUNCT_1.th3 hff.2 (hfd.symm ▸ ha)
  have hord : ∀ a b, a ∈ P.carrier → b ∈ P.carrier →
      (ORDERS_2.le P a b ↔ FUNCT_1.apply f a ⊆ FUNCT_1.apply f b) := by
    intro a b ha hb
    change TARSKI.pair a b ∈ P.InternalRel ↔ _
    rw [hfc a b, WELLORD2.RelIncl_char]
    exact ⟨fun h => h.2.2.2.2, fun h => ⟨ha, hb, hmap a ha, hmap b hb, h⟩⟩
  have hyO := ORDINAL1.th13 hA (hmap y hy)
  have hxO := ORDINAL1.th13 hA (hmap x hx)
  have hsub := (hord y x hy hx).mp hyx.1
  have hneq : FUNCT_1.apply f y ≠ FUNCT_1.apply f x :=
    fun e => hyx.2 (h11 y x (hfd.symm ▸ hy) (hfd.symm ▸ hx) e)
  have hmem : FUNCT_1.apply f y ∈ FUNCT_1.apply f x :=
    ORDINAL1.th11 hyO.1 hxO ((XBOOLE_0.def8 _ _).mpr ⟨hsub, hneq⟩)
  have hsx : ORDINAL1.succ (FUNCT_1.apply f y) ⊆ FUNCT_1.apply f x :=
    (ORDINAL1.th21 hyO hxO).mp hmem
  have hsA : ORDINAL1.succ (FUNCT_1.apply f y) ∈ A :=
    ORDINAL1.th12 (ORDINAL1.th17 hyO).1 hxO hA hsx (hmap x hx)
  obtain ⟨z, hz0, hez⟩ := (FUNCT_1.def3 hff.2).mp (hfrA.symm ▸ hsA)
  have hz : z ∈ P.carrier := hfd ▸ hz0
  have hys : FUNCT_1.apply f y ⊆ ORDINAL1.succ (FUNCT_1.apply f y) := by
    intro v hv
    exact (ORDINAL1.th8 _ _).mpr (Or.inl hv)
  refine ⟨z, hz, ?_, ?_, ?_⟩
  · intro D hD hDn _ hzD
    apply Classical.byContradiction
    intro hno
    have hDy : LATTICE3.isSetLEThan P D y := by
      intro d hd hdD
      have hnd : ¬ ORDERS_2.le P z d := fun h => hno ⟨d, hd, hdD, h⟩
      have hdz : ORDERS_2.le P d z := (hconn z d hz hd).resolve_left hnd
      have hds := (hord d z hd hz).mp hdz
      rw [← hez] at hds
      have hdne : FUNCT_1.apply f d ≠ ORDINAL1.succ (FUNCT_1.apply f y) := by
        intro e
        have : d = z := h11 d z (hfd.symm ▸ hd) hz0 (e.trans hez)
        exact hnd (this ▸ hP.1 z hz)
      have hdO := ORDINAL1.th13 hA (hmap d hd)
      have hdm : FUNCT_1.apply f d ∈ ORDINAL1.succ (FUNCT_1.apply f y) :=
        ORDINAL1.th11 hdO.1 (ORDINAL1.th17 hyO) ((XBOOLE_0.def8 _ _).mpr ⟨hds, hdne⟩)
      exact (hord d y hd hy).mpr ((ORDINAL1.th22 hdO hyO).mp hdm)
    have hs := YELLOW_0.def9 (YELLOW_0.th17 hcomp hP.2.2 D).1
    have hzy : ORDERS_2.le P z y := hP.2.1 z _ y hz hs.1 hy hzD (hs.2.2.1 y hy hDy)
    have hsy := (hord z y hz hy).mp hzy
    rw [← hez] at hsy
    exact ORDINAL1.not_mem_self _ (hsy _ (ORDINAL1.th6 _))
  · apply (hord y z hy hz).mpr
    rw [← hez]
    exact hys
  · apply (hord z x hz hx).mpr
    rw [← hez]
    exact hsx

theorem th11 {P : RelStr.{u}} (hP : ORDERS_2.isPoset P)
    (hne : P.carrier ≠ (∅ : TarskiSet.{u}))
    (hb : YELLOW_0.isUpperBounded P) (hw : WELLORD1.isWellOrdering P.InternalRel) :
    WAYBEL_8.isAlgebraic P := by
  obtain ⟨_, hc, hcont⟩ := th9 hP hne hb hw
  have hL : WAYBEL_0.isLATTICE P := ⟨(LATTICE3.th12 hc).2, (LATTICE3.th12 hc).1, hP⟩
  apply (WAYBEL_8.th7 hL).mpr
  refine ⟨hcont, ?_⟩
  intro x y hx hy hxy
  by_cases hk : WAYBEL_3.isCompact P x
  · exact ⟨x, WAYBEL_8.mem_CompactSublatt.mpr ⟨hx, hk⟩, hP.1 x hx,
      WAYBEL_3.th1 hP.1 hP.2.2 hy hxy⟩
  · obtain ⟨z, hz, hzk, hxz, hzy⟩ :=
      th10 hP hne hb hw hy hx (WAYBEL_3.th14 hP.1 hP.2.2 hy hk hxy)
    exact ⟨z, WAYBEL_8.mem_CompactSublatt.mpr ⟨hz, hzk⟩, hxz, hzy⟩

/-- Cluster registration: an upper-bounded well-ordering gives a complete connected
continuous algebraic poset. -/
theorem reg_wellOrdered_RelStr {X R : TarskiSet.{u}}
    (hX : X ≠ (∅ : TarskiSet.{u})) (hO : ORDERS_1.isOrderOf R X)
    (hb : isUpperBoundedRel R) (hw : WELLORD1.isWellOrdering R) :
    let P : RelStr.{u} := ⟨⟨X⟩, R, hO.1⟩
    LATTICE3.isCompletePoset P ∧ WAYBEL_0.isConnected P ∧
      WAYBEL_3.isContinuous P ∧ WAYBEL_8.isAlgebraic P := by
  intro P
  have hf := ORDERS_1.th15 hO
  have hP : ORDERS_2.isPoset P := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact hO.2.2.1 x (hf.symm ▸ hx)
    · intro x y z hx hy hz
      exact hO.2.2.2.2 x y z (hf.symm ▸ hx) (hf.symm ▸ hy) (hf.symm ▸ hz)
    · intro x y hx hy
      exact hO.2.2.2.1 x y (hf.symm ▸ hx) (hf.symm ▸ hy)
  have hB := (th8 hP.1 hX).mpr hb
  obtain ⟨h1, h2, h3⟩ := th9 hP hX hB hw
  exact ⟨h2, h1, h3, th11 hP hX hB hw⟩


/-- W contains a nonempty element. -/
def hasNonemptyElement (W : TarskiSet.{u}) : Prop :=
  ∃ w, w ∈ W ∧ w ≠ (∅ : TarskiSet.{u})

private theorem complete_lattice {P : RelStr.{u}} (hP : ORDERS_2.isPoset P)
    (hc : LATTICE3.isCompletePoset P) : WAYBEL_0.isLATTICE P :=
  ⟨(LATTICE3.th12 hc).2, (LATTICE3.th12 hc).1, hP⟩

private theorem exists_algebraic_object {W : TarskiSet.{u}} (hW : hasNonemptyElement W) :
    ∃ P : RelStr.{u}, P.carrier ∈ W ∧ WAYBEL_0.isLATTICE P ∧
      LATTICE3.isCompletePoset P ∧ WAYBEL_3.isContinuous P ∧ WAYBEL_8.isAlgebraic P := by
  obtain ⟨w, hw, hne⟩ := hW
  obtain ⟨R, hO, hR, hb⟩ := reg_exists_upperBounded_wellOrdering hne
  obtain ⟨h1, _, h3, h4⟩ := reg_wellOrdered_RelStr hne hO hb hR
  let P : RelStr.{u} := ⟨⟨w⟩, R, hO.1⟩
  have hf := ORDERS_1.th15 hO
  have hP : ORDERS_2.isPoset P := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact hO.2.2.1 x (hf.symm ▸ hx)
    · intro x y z hx hy hz
      exact hO.2.2.2.2 x y z (hf.symm ▸ hx) (hf.symm ▸ hy) (hf.symm ▸ hz)
    · intro x y hx hy
      exact hO.2.2.2.1 x y (hf.symm ▸ hx) (hf.symm ▸ hy)
  exact ⟨P, hw, complete_lattice hP h1, h1, h3, h4⟩

theorem UPS_exists {W : TarskiSet.{u}} (hW : hasNonemptyElement W) :
    ∃ C : AltCatStr.{u}, ALTCAT_3.isCategory C ∧ isLatticeWise C ∧
      (∀ x, x ∈ C.carrier ↔ isEncodedLattice x ∧
        LATTICE3.isCompletePoset (latt x) ∧ (latt x).carrier ∈ W) ∧
      ∀ a b f, a ∈ C.carrier → b ∈ C.carrier →
        f ∈ ORDERS_3.MonFuncs (latt a) (latt b) →
        (f ∈ homSet C.toAltGraph a b ↔
          WAYBEL_0.isDirectedSupsPreserving (latt a) (latt b) f) := by
  apply sch_CLCatEx2 W (fun x => LATTICE3.isCompletePoset (latt x))
    (fun a b f => WAYBEL_0.isDirectedSupsPreserving (latt a) (latt b) f)
  · obtain ⟨P, hw, hL, hc, _, _⟩ := exists_algebraic_object hW
    refine ⟨ORDERS_3.encodeRelStr P, (lattice_encode P).mpr hL, ?_, ?_⟩
    · change LATTICE3.isCompletePoset (ORDERS_3.decodeRelStr _)
      rwa [ORDERS_3.decode_encode]
    · change (ORDERS_3.decodeRelStr _).carrier ∈ W
      rwa [ORDERS_3.decode_encode]
  · intro a b c f g ha hb hc _ _ _ hf hg hfp hgp
    exact WAYBEL20.th28 hb.2.1.1 hc.2.1.1 ha.2.2.2.1 ha.2.2.2.2.2
      (funcs_functionOf hf) (funcs_functionOf hg) hfp hgp
  · intro a _ _
    exact WAYBEL22.th4

/-- YELLOW21:def 10 — complete lattices and directed-supremum-preserving maps. -/
noncomputable def UPS_category (W : TarskiSet.{u}) (hW : hasNonemptyElement W) :
    AltCatStr.{u} :=
  Classical.choose (UPS_exists hW)

theorem def10 {W : TarskiSet.{u}} (hW : hasNonemptyElement W) :
    ALTCAT_3.isCategory (UPS_category W hW) ∧ isLatticeWise (UPS_category W hW) ∧
      (∀ x, x ∈ (UPS_category W hW).carrier ↔ isEncodedLattice x ∧
        LATTICE3.isCompletePoset (latt x) ∧ (latt x).carrier ∈ W) ∧
      ∀ a b f, a ∈ (UPS_category W hW).carrier → b ∈ (UPS_category W hW).carrier →
        f ∈ ORDERS_3.MonFuncs (latt a) (latt b) →
        (f ∈ homSet (UPS_category W hW).toAltGraph a b ↔
          WAYBEL_0.isDirectedSupsPreserving (latt a) (latt b) f) :=
  Classical.choose_spec (UPS_exists hW)

/-- Cluster registration: the UPS category consists of complete lattices and contains
all order isomorphisms. -/
theorem reg_UPS {W : TarskiSet.{u}} (hW : hasNonemptyElement W) :
    isWithCompleteLattices (UPS_category W hW) ∧
      isWithAllIsomorphisms (UPS_category W hW) := by
  obtain ⟨_, hL, hc, hh⟩ := def10 hW
  refine ⟨⟨hL, fun a ha => ((hc a).mp ha).2.1⟩, ?_⟩
  intro a b ha hb f hf hi
  have hA := hL.2.2.1 a ha
  have hB := hL.2.2.1 b hb
  have hs := (WAYBEL13.th20 hA.2.1.1 hB.2.1.1 hA.2.2.2.2.2 hB.2.2.2.2.2
    (funcs_functionOf hf) hi).2
  have hd : WAYBEL_0.isDirectedSupsPreserving (latt a) (latt b) f :=
    fun X hX _ _ => hs X hX
  have hm := WAYBEL17.directedSupsPreserving_isMonotone hA.2.2.2.1 hA.2.2.2.2.2
    hB.2.1.1 (funcs_functionOf hf) hd
  exact (hh a b f ha hb ((ORDERS_3.MonFuncs_mem _ _ _).mpr ⟨hf, hm⟩)).mpr hd

theorem th12 {W : TarskiSet.{u}} (hW : hasNonemptyElement W) :
    (UPS_category W hW).carrier ⊆ POSETS W := by
  intro x hx
  obtain ⟨he, _, hw⟩ := ((def10 hW).2.2.1 x).mp hx
  apply (def2 W x).mpr
  rw [asOneSorted_decoded he.1]
  exact ⟨he.1, he.2.2.2, hw⟩

theorem th13 {W : TarskiSet.{u}} (hW : hasNonemptyElement W) (x : TarskiSet.{u}) :
    x ∈ (UPS_category W hW).carrier ↔
      isEncodedLattice x ∧ LATTICE3.isCompletePoset (latt x) ∧ x ∈ POSETS W := by
  constructor
  · intro hx
    obtain ⟨he, hc, _⟩ := ((def10 hW).2.2.1 x).mp hx
    exact ⟨he, hc, th12 hW x hx⟩
  · rintro ⟨he, hc, hp⟩
    apply ((def10 hW).2.2.1 x).mpr
    have hw := ((def2 W x).mp hp).2.2
    rw [asOneSorted_decoded he.1] at hw
    exact ⟨he, hc, hw⟩

theorem th14 {W : TarskiSet.{u}} (hW : hasNonemptyElement W) (L : RelStr.{u})
    (hL : WAYBEL_0.isLATTICE L) (hc : L.carrier ∈ W) :
    ORDERS_3.encodeRelStr L ∈ (UPS_category W hW).carrier ↔
      LATTICE3.isCompletePoset L := by
  rw [(def10 hW).2.2.1, lattice_encode]
  change (_ ∧ LATTICE3.isCompletePoset (ORDERS_3.decodeRelStr _) ∧
    (ORDERS_3.decodeRelStr _).carrier ∈ W) ↔ _
  rw [ORDERS_3.decode_encode]
  exact ⟨fun h => h.2.1, fun h => ⟨hL, h, hc⟩⟩

theorem th15 {W : TarskiSet.{u}} (hW : hasNonemptyElement W) {a b : TarskiSet.{u}}
    (ha : a ∈ (UPS_category W hW).carrier) (hb : b ∈ (UPS_category W hW).carrier)
    (f : TarskiSet.{u}) :
    f ∈ homSet (UPS_category W hW).toAltGraph a b ↔
      f ∈ FUNCT_2.Funcs (latt a).carrier (latt b).carrier ∧
        WAYBEL_0.isDirectedSupsPreserving (latt a) (latt b) f := by
  obtain ⟨_, hL, _, hh⟩ := def10 hW
  constructor
  · intro hf
    have hm := hL.2.2.2 a b ha hb f hf
    exact ⟨((ORDERS_3.MonFuncs_mem _ _ _).mp hm).1, (hh a b f ha hb hm).mp hf⟩
  · rintro ⟨hf, hd⟩
    have hA := hL.2.2.1 a ha
    have hB := hL.2.2.1 b hb
    have hm := WAYBEL17.directedSupsPreserving_isMonotone hA.2.2.2.1 hA.2.2.2.2.2
      hB.2.1.1 (funcs_functionOf hf) hd
    have hmf := (ORDERS_3.MonFuncs_mem _ _ _).mpr ⟨hf, hm⟩
    exact (hh a b f ha hb hmf).mpr hd


/-- Cluster registration: every pair of objects of the UPS category has a morphism. -/
theorem reg_UPS_hom_nonempty {W : TarskiSet.{u}} (hW : hasNonemptyElement W)
    {a b : TarskiSet.{u}} (ha : a ∈ (UPS_category W hW).carrier)
    (hb : b ∈ (UPS_category W hW).carrier) :
    homSet (UPS_category W hW).toAltGraph a b ≠ (∅ : TarskiSet.{u}) := by
  have hB := (def10 hW).2.1.2.2.1 b hb
  obtain ⟨f, hf, hd, _⟩ := YELLOW16.reg_exists_dsp_monotone (S := latt a)
    hB.2.1.1 hB.2.2.2.1 hB.2.2.2.2.2
  apply mem_ne (x := f)
  exact (th15 hW ha hb f).mpr
    ⟨FUNCT_2.th8 hf (fun e => False.elim (hB.2.1.1 e)), hd⟩

private theorem sub_carrierOf {A B : AltCatStr.{u}} (hA : ALTCAT_3.isCategory A)
    (hB : ALTCAT_2.isSubcategory A B) {b : TarskiSet.{u}} (hb : b ∈ B.carrier) :
    YELLOW18.carrierOf B b = YELLOW18.carrierOf A b := by
  unfold YELLOW18.carrierOf
  rw [ite_eq_left hb, ite_eq_left (hB.1.1 b hb), ALTCAT_2.th34 hA.2.2 hB hb]

/-- Cluster registration: subcategories inherit set identities. -/
theorem reg_subcategory_setIdInheriting {A B : AltCatStr.{u}}
    (hA : ALTCAT_3.isCategory A) (hB : ALTCAT_2.isSubcategory A B)
    (h : YELLOW18.isSetIdInheriting A) : YELLOW18.isSetIdInheriting B := by
  intro b hb
  rw [ALTCAT_2.th34 hA.2.2 hB hb, sub_carrierOf hA hB hb]
  exact h b (hB.1.1 b hb)

/-- Cluster registration: subcategories inherit para-functionality. -/
theorem reg_subcategory_paraFunctional {A B : AltCatStr.{u}}
    (hB : ALTCAT_2.isSubcategory A B)
    (h : YELLOW18.isParaFunctional A) : YELLOW18.isParaFunctional B := by
  obtain ⟨F, _, hF⟩ := h
  refine ⟨PBOOLE.msLambda B.carrier (FUNCT_1.apply F),
    PBOOLE.msLambda_isManySortedSet _ _, ?_⟩
  intro a b ha hb f hf
  rw [PBOOLE.msLambda_apply _ ha, PBOOLE.msLambda_apply _ hb]
  exact hF a b (hB.1.1 a ha) (hB.1.1 b hb) f (ALTCAT_2.th31 hB.1 ha hb f hf)

/-- Cluster registration: transitive substructures inherit semi-functionality. -/
theorem reg_subcategory_semiFunctional {A B : AltCatStr.{u}}
    (hB : ALTCAT_2.isSubCatStr A B) (htr : ALTCAT_1.isTransitive B.toAltGraph)
    (h : ALTCAT_1.isSemiFunctional A) : ALTCAT_1.isSemiFunctional B := by
  intro a b c ha hb hc _ _ _ f g f9 g9 hf hg hf9 hg9 e1 e2
  have hfA := ALTCAT_2.th31 hB ha hb f hf
  have hgA := ALTCAT_2.th31 hB hb hc g hg
  have hfg := htr a b c ha hb hc (mem_ne hf) (mem_ne hg)
  have hcomp := ALTCAT_2.th31 hB ha hc _ (ALTCAT_1.comp_mem B ha hb hc hg hf hfg)
  rw [← ALTCAT_2.th32 hB htr ha hb hc hf hg]
  exact h a b c (hB.1 a ha) (hB.1 b hb) (hB.1 c hc)
    (mem_ne hfA) (mem_ne hgA) (mem_ne hcomp) f g f9 g9 hfA hgA hf9 hg9 e1 e2

/-- Cluster registration: subcategories inherit carrier underlays. -/
theorem reg_subcategory_carrierUnderlaid {A B : AltCatStr.{u}}
    (hA : ALTCAT_3.isCategory A) (hB : ALTCAT_2.isSubcategory A B)
    (h : isCarrierUnderlaid A) : isCarrierUnderlaid B := by
  intro b hb
  rw [sub_carrierOf hA hB hb]
  exact h b (hB.1.1 b hb)

/-- Cluster registration: subcategories of lattice-wise categories are lattice-wise. -/
theorem reg_subcategory_latticeWise {A B : AltCatStr.{u}}
    (hA : ALTCAT_3.isCategory A) (hB : ALTCAT_2.isSubcategory A B)
    (h : isLatticeWise A) : isLatticeWise B := by
  refine ⟨reg_subcategory_semiFunctional hB.1 hB.2.2 h.1,
    reg_subcategory_setIdInheriting hA hB h.2.1,
    fun b hb => h.2.2.1 b (hB.1.1 b hb), ?_⟩
  intro a b ha hb f hf
  exact h.2.2.2 a b (hB.1.1 a ha) (hB.1.1 b hb) f (ALTCAT_2.th31 hB.1 ha hb f hf)

/-- Cluster registration: full subcategories inherit all isomorphisms. -/
theorem reg_fullSubcategory_withAllIsomorphisms {A B : AltCatStr.{u}}
    (hB : ALTCAT_2.isSubcategory A B) (hfull : ALTCAT_2.isFull A B)
    (h : isWithAllIsomorphisms A) : isWithAllIsomorphisms B := by
  intro a b ha hb f hf hi
  rw [← ALTCAT_2.th28 hB.1 hfull ha hb]
  exact h a b (hB.1.1 a ha) (hB.1.1 b hb) f hf hi

/-- Cluster registration: subcategories inherit completeness of their lattices. -/
theorem reg_subcategory_withCompleteLattices {A B : AltCatStr.{u}}
    (hA : ALTCAT_3.isCategory A) (hB : ALTCAT_2.isSubcategory A B)
    (h : isWithCompleteLattices A) : isWithCompleteLattices B :=
  ⟨reg_subcategory_latticeWise hA hB h.1, fun b hb => h.2 b (hB.1.1 b hb)⟩

private theorem algebraic_encoded {W : TarskiSet.{u}} (hW : hasNonemptyElement W) :
    ∃ x, x ∈ (UPS_category W hW).carrier ∧
      WAYBEL_3.isContinuous (latt x) ∧ WAYBEL_8.isAlgebraic (latt x) := by
  obtain ⟨P, hw, hL, hc, hcont, halg⟩ := exists_algebraic_object hW
  refine ⟨ORDERS_3.encodeRelStr P, (th14 hW P hL hw).mpr hc, ?_⟩
  change WAYBEL_3.isContinuous (ORDERS_3.decodeRelStr _) ∧
    WAYBEL_8.isAlgebraic (ORDERS_3.decodeRelStr _)
  rw [ORDERS_3.decode_encode]
  exact ⟨hcont, halg⟩

theorem CONT_exists {W : TarskiSet.{u}} (hW : hasNonemptyElement W) :
    ∃ B : AltCatStr.{u}, B.carrier ≠ (∅ : TarskiSet.{u}) ∧
      ALTCAT_2.isSubcategory (UPS_category W hW) B ∧
      ALTCAT_2.isFull (UPS_category W hW) B ∧
      ∀ a, a ∈ (UPS_category W hW).carrier →
        (a ∈ B.carrier ↔ WAYBEL_3.isContinuous (latt a)) := by
  obtain ⟨x, hx, hc, _⟩ := algebraic_encoded hW
  exact YELLOW20.sch_FullSubcategoryEx (mem_ne hx) (def10 hW).1
    (fun a => WAYBEL_3.isContinuous (latt a)) ⟨x, hx, hc⟩

/-- YELLOW21:def 11 — the full subcategory of continuous complete lattices. -/
noncomputable def CONT_category (W : TarskiSet.{u}) (hW : hasNonemptyElement W) :
    AltCatStr.{u} :=
  Classical.choose (CONT_exists hW)

theorem def11 {W : TarskiSet.{u}} (hW : hasNonemptyElement W) :
    (CONT_category W hW).carrier ≠ (∅ : TarskiSet.{u}) ∧
      ALTCAT_2.isSubcategory (UPS_category W hW) (CONT_category W hW) ∧
      ALTCAT_2.isFull (UPS_category W hW) (CONT_category W hW) ∧
      ∀ a, a ∈ (UPS_category W hW).carrier →
        (a ∈ (CONT_category W hW).carrier ↔ WAYBEL_3.isContinuous (latt a)) :=
  Classical.choose_spec (CONT_exists hW)

/-- A subcategory of a category is a category. -/
theorem subcategory_isCategory {A B : AltCatStr.{u}}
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

theorem CONT_isCategory {W : TarskiSet.{u}} (hW : hasNonemptyElement W) :
    ALTCAT_3.isCategory (CONT_category W hW) :=
  subcategory_isCategory (def10 hW).1 (def11 hW).2.1

theorem ALG_exists {W : TarskiSet.{u}} (hW : hasNonemptyElement W) :
    ∃ B : AltCatStr.{u}, B.carrier ≠ (∅ : TarskiSet.{u}) ∧
      ALTCAT_2.isSubcategory (CONT_category W hW) B ∧
      ALTCAT_2.isFull (CONT_category W hW) B ∧
      ∀ a, a ∈ (CONT_category W hW).carrier →
        (a ∈ B.carrier ↔ WAYBEL_8.isAlgebraic (latt a)) := by
  obtain ⟨x, hx, hc, ha⟩ := algebraic_encoded hW
  exact YELLOW20.sch_FullSubcategoryEx (def11 hW).1 (CONT_isCategory hW)
    (fun a => WAYBEL_8.isAlgebraic (latt a))
    ⟨x, ((def11 hW).2.2.2 x hx).mpr hc, ha⟩

/-- YELLOW21:def 12 — the full subcategory of algebraic complete lattices. -/
noncomputable def ALG_category (W : TarskiSet.{u}) (hW : hasNonemptyElement W) :
    AltCatStr.{u} :=
  Classical.choose (ALG_exists hW)

theorem def12 {W : TarskiSet.{u}} (hW : hasNonemptyElement W) :
    (ALG_category W hW).carrier ≠ (∅ : TarskiSet.{u}) ∧
      ALTCAT_2.isSubcategory (CONT_category W hW) (ALG_category W hW) ∧
      ALTCAT_2.isFull (CONT_category W hW) (ALG_category W hW) ∧
      ∀ a, a ∈ (CONT_category W hW).carrier →
        (a ∈ (ALG_category W hW).carrier ↔ WAYBEL_8.isAlgebraic (latt a)) :=
  Classical.choose_spec (ALG_exists hW)

theorem th16 {W : TarskiSet.{u}} (hW : hasNonemptyElement W) (L : RelStr.{u})
    (hL : WAYBEL_0.isLATTICE L) (hc : L.carrier ∈ W) :
    ORDERS_3.encodeRelStr L ∈ (CONT_category W hW).carrier ↔
      LATTICE3.isCompletePoset L ∧ WAYBEL_3.isContinuous L := by
  have e : latt (ORDERS_3.encodeRelStr L) = L := ORDERS_3.decode_encode L
  constructor
  · intro h
    have hu := (def11 hW).2.1.1.1 _ h
    have ht := ((def11 hW).2.2.2 _ hu).mp h
    rw [e] at ht
    exact ⟨(th14 hW L hL hc).mp hu, ht⟩
  · rintro ⟨h1, h2⟩
    apply ((def11 hW).2.2.2 _ ((th14 hW L hL hc).mpr h1)).mpr
    rwa [e]

theorem th17 {W : TarskiSet.{u}} (hW : hasNonemptyElement W) (L : RelStr.{u})
    (hL : WAYBEL_0.isLATTICE L) (hc : L.carrier ∈ W) :
    ORDERS_3.encodeRelStr L ∈ (ALG_category W hW).carrier ↔
      LATTICE3.isCompletePoset L ∧ WAYBEL_8.isAlgebraic L := by
  have e : latt (ORDERS_3.encodeRelStr L) = L := ORDERS_3.decode_encode L
  constructor
  · intro h
    have hu := (def12 hW).2.1.1.1 _ h
    have ht := ((def12 hW).2.2.2 _ hu).mp h
    rw [e] at ht
    exact ⟨((th16 hW L hL hc).mp hu).1, ht⟩
  · rintro ⟨h1, h2⟩
    have hcont := ((WAYBEL_8.th7 hL).mp h2).1
    apply ((def12 hW).2.2.2 _ ((th16 hW L hL hc).mpr ⟨h1, hcont⟩)).mpr
    rwa [e]

theorem th18 {W : TarskiSet.{u}} (hW : hasNonemptyElement W) {a b : TarskiSet.{u}}
    (ha : a ∈ (CONT_category W hW).carrier) (hb : b ∈ (CONT_category W hW).carrier)
    (f : TarskiSet.{u}) :
    f ∈ homSet (CONT_category W hW).toAltGraph a b ↔
      f ∈ FUNCT_2.Funcs (latt a).carrier (latt b).carrier ∧
        WAYBEL_0.isDirectedSupsPreserving (latt a) (latt b) f := by
  rw [← ALTCAT_2.th28 (def11 hW).2.1.1 (def11 hW).2.2.1 ha hb]
  exact th15 hW ((def11 hW).2.1.1.1 a ha) ((def11 hW).2.1.1.1 b hb) f

theorem th19 {W : TarskiSet.{u}} (hW : hasNonemptyElement W) {a b : TarskiSet.{u}}
    (ha : a ∈ (ALG_category W hW).carrier) (hb : b ∈ (ALG_category W hW).carrier)
    (f : TarskiSet.{u}) :
    f ∈ homSet (ALG_category W hW).toAltGraph a b ↔
      f ∈ FUNCT_2.Funcs (latt a).carrier (latt b).carrier ∧
        WAYBEL_0.isDirectedSupsPreserving (latt a) (latt b) f := by
  rw [← ALTCAT_2.th28 (def12 hW).2.1.1 (def12 hW).2.2.1 ha hb]
  exact th18 hW ((def12 hW).2.1.1.1 a ha) ((def12 hW).2.1.1.1 b hb) f

/-- Cluster registration: every pair of objects of the continuous category has a morphism. -/
theorem reg_CONT_hom_nonempty {W : TarskiSet.{u}} (hW : hasNonemptyElement W)
    {a b : TarskiSet.{u}} (ha : a ∈ (CONT_category W hW).carrier)
    (hb : b ∈ (CONT_category W hW).carrier) :
    homSet (CONT_category W hW).toAltGraph a b ≠ (∅ : TarskiSet.{u}) := by
  rw [← ALTCAT_2.th28 (def11 hW).2.1.1 (def11 hW).2.2.1 ha hb]
  exact reg_UPS_hom_nonempty hW ((def11 hW).2.1.1.1 a ha) ((def11 hW).2.1.1.1 b hb)

/-- Cluster registration: every pair of objects of the algebraic category has a morphism. -/
theorem reg_ALG_hom_nonempty {W : TarskiSet.{u}} (hW : hasNonemptyElement W)
    {a b : TarskiSet.{u}} (ha : a ∈ (ALG_category W hW).carrier)
    (hb : b ∈ (ALG_category W hW).carrier) :
    homSet (ALG_category W hW).toAltGraph a b ≠ (∅ : TarskiSet.{u}) := by
  rw [← ALTCAT_2.th28 (def12 hW).2.1.1 (def12 hW).2.2.1 ha hb]
  exact reg_CONT_hom_nonempty hW ((def12 hW).2.1.1.1 a ha) ((def12 hW).2.1.1.1 b hb)

end YELLOW21
