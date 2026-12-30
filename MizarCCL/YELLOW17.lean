module
public import MizarCCL.WAYBEL18
public import MizarCCL.COMPTS_1
public import MizarCCL.WAYBEL_7

@[expose] public section

/-!
# YELLOW17 — The Tichonov Theorem

Full 1-to-1 Lean 4 translation of Mizar MML article YELLOW17
("The Tichonov Theorem").
-/

namespace YELLOW17

universe u

open PRE_TOPC (TopStruct)
open WAYBEL18 (isTopStructYielding isNonEmptyTopYielding topAt productTop projTop productPrebasis)

private noncomputable abbrev pre (F i A : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.invimage (CARD_3.proj F i) A

private theorem pre_iff {F i A f : TarskiSet.{u}} :
    f ∈ pre F i A ↔ f ∈ CARD_3.product F ∧ FUNCT_1.apply f i ∈ A := by
  rw [FUNCT_1.def7 (CARD_3.proj_isFunction F i).2]
  constructor
  · rintro ⟨hd, ha⟩
    rw [(CARD_3.def16 F i).2 f hd] at ha
    exact ⟨(CARD_3.def16 F i).1 ▸ hd, ha⟩
  · rintro ⟨hd, ha⟩
    have hd' : f ∈ RELAT_1.dom (CARD_3.proj F i) := (CARD_3.def16 F i).1.symm ▸ hd
    exact ⟨hd', ((CARD_3.def16 F i).2 f hd').symm ▸ ha⟩

private theorem ext {A B : TarskiSet.{u}} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  XBOOLE_0.def10.mpr ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

private theorem mem_ne {A x : TarskiSet.{u}} (h : x ∈ A) : A ≠ (∅ : TarskiSet.{u}) :=
  fun he => (XBOOLE_0.empty_iff x).mp (he ▸ h)

theorem th1 {F i xi Ai : TarskiSet.{u}} (_hF : FUNCT_1.isFunction F)
    (_hAi : Ai ⊆ FUNCT_1.apply F i)
    (h : XBOOLE_0.meets (RELAT_1.invimage (CARD_3.proj F i) (TARSKI.singleton xi))
      (RELAT_1.invimage (CARD_3.proj F i) Ai)) : xi ∈ Ai := by
  apply Classical.byContradiction
  intro hn
  apply h
  apply ext
  intro f
  constructor
  · intro hf
    obtain ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp hf
    have e := (TARSKI.def1 _ _).mp (pre_iff.mp h1).2
    exact False.elim (hn (e ▸ (pre_iff.mp h2).2))
  · intro hf
    exact False.elim ((XBOOLE_0.empty_iff f).mp hf)

theorem th2 {F f i xi : TarskiSet.{u}} (hF : FUNCT_1.isFunction F)
    (hf : FUNCT_1.isFunction f) (hxi : xi ∈ FUNCT_1.apply F i)
    (hfp : f ∈ CARD_3.product F) :
    FUNCT_7.update f i xi ∈ CARD_3.product F := by
  obtain ⟨hd, hv⟩ := (CARD_3.th9 hF hf).mp hfp
  apply (CARD_3.th9 hF (FUNCT_7.update_isFunction hf)).mpr
  refine ⟨(FUNCT_7.th30 hf).trans hd, ?_⟩
  intro x hx
  by_cases he : i = x
  · subst x
    by_cases hi : i ∈ RELAT_1.dom f
    · rw [FUNCT_7.th31 hf hi]
      exact hxi
    · have e : FUNCT_7.update f i xi = f := by
        unfold FUNCT_7.update
        rw [ite_eq_right hi]
      rw [e]
      exact hv i hx
  · rw [FUNCT_7.th32 hf he]
    exact hv x hx

theorem th3 {F i : TarskiSet.{u}} (hF : FUNCT_1.isFunction F)
    (hi : i ∈ RELAT_1.dom F) :
    RELAT_1.rng (CARD_3.proj F i) ⊆ FUNCT_1.apply F i ∧
      (CARD_3.product F ≠ (∅ : TarskiSet.{u}) →
        RELAT_1.rng (CARD_3.proj F i) = FUNCT_1.apply F i) := by
  have hsub : RELAT_1.rng (CARD_3.proj F i) ⊆ FUNCT_1.apply F i := by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := (FUNCT_1.def3 (CARD_3.proj_isFunction F i).2).mp hx
    rw [(CARD_3.def16 F i).2 f hf]
    have hp : f ∈ CARD_3.product F := (CARD_3.def16 F i).1 ▸ hf
    obtain ⟨g, _, rfl, _, hv⟩ := (CARD_3.def5 hF f).mp hp
    exact hv i hi
  refine ⟨hsub, ?_⟩
  intro hne
  apply XBOOLE_0.def10.mpr
  refine ⟨hsub, ?_⟩
  intro x hx
  obtain ⟨f, hf⟩ := XBOOLE_0.th7 hne
  obtain ⟨_, hg, rfl, hd, _⟩ := (CARD_3.def5 hF f).mp hf
  have hu := th2 hF hg hx hf
  apply (FUNCT_1.def3 (CARD_3.proj_isFunction F i).2).mpr
  have hdom : FUNCT_7.update f i x ∈ RELAT_1.dom (CARD_3.proj F i) :=
    (CARD_3.def16 F i).1.symm ▸ hu
  refine ⟨_, hdom, ?_⟩
  rw [(CARD_3.def16 F i).2 _ hdom, FUNCT_7.th31 hg (hd.symm ▸ hi)]

theorem th4 {F i : TarskiSet.{u}} (hF : FUNCT_1.isFunction F)
    (hi : i ∈ RELAT_1.dom F) :
    RELAT_1.invimage (CARD_3.proj F i) (FUNCT_1.apply F i) = CARD_3.product F := by
  apply ext
  intro f
  constructor
  · intro hf
    exact (pre_iff.mp hf).1
  · intro hf
    obtain ⟨g, _, rfl, _, hv⟩ := (CARD_3.def5 hF f).mp hf
    exact pre_iff.mpr ⟨hf, hv i hi⟩

theorem th5 {F f i xi : TarskiSet.{u}} (hF : FUNCT_1.isFunction F)
    (hf : FUNCT_1.isFunction f) (hxi : xi ∈ FUNCT_1.apply F i)
    (hi : i ∈ RELAT_1.dom F) (hfp : f ∈ CARD_3.product F) :
    FUNCT_7.update f i xi ∈ RELAT_1.invimage (CARD_3.proj F i) (TARSKI.singleton xi) := by
  have hd := ((CARD_3.th9 hF hf).mp hfp).1
  apply pre_iff.mpr
  refine ⟨th2 hF hf hxi hfp, ?_⟩
  rw [FUNCT_7.th31 hf (hd.symm ▸ hi)]
  exact (TARSKI.def1 _ _).mpr rfl

/-- YELLOW17:Lm1 — restoring a different coordinate preserves membership in a cylinder. -/
theorem lm1 {F g i1 i2 xi1 Ai2 : TarskiSet.{u}} (_hF : FUNCT_1.isFunction F)
    (hg : FUNCT_1.isFunction g) (_hAi2 : Ai2 ⊆ FUNCT_1.apply F i2)
    (hne : i1 ≠ i2) (hgp : g ∈ CARD_3.product F)
    (hu : FUNCT_7.update g i1 xi1 ∈ RELAT_1.invimage (CARD_3.proj F i2) Ai2) :
    g ∈ RELAT_1.invimage (CARD_3.proj F i2) Ai2 := by
  have h := (pre_iff.mp hu).2
  rw [FUNCT_7.th32 hg hne] at h
  exact pre_iff.mpr ⟨hgp, h⟩

theorem th6 {F f i1 i2 xi1 Ai2 : TarskiSet.{u}} (hF : FUNCT_1.isFunction F)
    (hf : FUNCT_1.isFunction f) (hAi2 : Ai2 ⊆ FUNCT_1.apply F i2)
    (hxi1 : xi1 ∈ FUNCT_1.apply F i1) (hfp : f ∈ CARD_3.product F)
    (hne : i1 ≠ i2) :
    f ∈ RELAT_1.invimage (CARD_3.proj F i2) Ai2 ↔
      FUNCT_7.update f i1 xi1 ∈ RELAT_1.invimage (CARD_3.proj F i2) Ai2 := by
  constructor
  · intro h
    apply pre_iff.mpr
    refine ⟨th2 hF hf hxi1 hfp, ?_⟩
    rw [FUNCT_7.th32 hf hne]
    exact (pre_iff.mp h).2
  · exact lm1 hF hf hAi2 hne hfp

theorem th7 {F i1 i2 xi1 Ai2 : TarskiSet.{u}} (hF : FUNCT_1.isFunction F)
    (hAi2 : Ai2 ⊆ FUNCT_1.apply F i2)
    (hprod : CARD_3.product F ≠ (∅ : TarskiSet.{u}))
    (hxi1 : xi1 ∈ FUNCT_1.apply F i1)
    (hi1 : i1 ∈ RELAT_1.dom F) (hi2 : i2 ∈ RELAT_1.dom F)
    (hproper : Ai2 ≠ FUNCT_1.apply F i2) :
    RELAT_1.invimage (CARD_3.proj F i1) (TARSKI.singleton xi1) ⊆
        RELAT_1.invimage (CARD_3.proj F i2) Ai2 ↔
      i1 = i2 ∧ xi1 ∈ Ai2 := by
  obtain ⟨f0, hf0⟩ := XBOOLE_0.th7 hprod
  obtain ⟨f, hf, rfl, hd, _⟩ := (CARD_3.def5 hF f0).mp hf0
  constructor
  · intro hsub
    have he : i1 = i2 := by
      apply Classical.byContradiction
      intro hne
      have hex : ∃ x, x ∈ FUNCT_1.apply F i2 ∧ x ∉ Ai2 := by
        apply Classical.byContradiction
        intro hn
        apply hproper
        apply XBOOLE_0.def10.mpr
        refine ⟨hAi2, ?_⟩
        intro x hx
        exact Classical.byContradiction (fun hnx => hn ⟨x, hx, hnx⟩)
      obtain ⟨x, hx, hnx⟩ := hex
      have h1 := th2 hF hf hx hf0
      have h2 := th5 hF (FUNCT_7.update_isFunction (i := i2) (x := x) hf) hxi1 hi1 h1
      have h3 := (lm1 hF (FUNCT_7.update_isFunction hf) hAi2 hne h1 (hsub _ h2))
      have h4 := (pre_iff.mp h3).2
      rw [FUNCT_7.th31 hf (hd.symm ▸ hi2)] at h4
      exact hnx h4
    refine ⟨he, ?_⟩
    subst i2
    have h := (pre_iff.mp (hsub _ (th5 hF hf hxi1 hi1 hf0))).2
    rwa [FUNCT_7.th31 hf (hd.symm ▸ hi1)] at h
  · rintro ⟨rfl, hx⟩ f' hf'
    obtain ⟨hp, hs⟩ := pre_iff.mp hf'
    apply pre_iff.mpr
    exact ⟨hp, ((TARSKI.def1 _ _).mp hs).symm ▸ hx⟩

private noncomputable abbrev tpre (I J i A : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.invimage (projTop I J i) A

private theorem cfun {I J : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hT : isTopStructYielding J) :
    FUNCT_1.isFunction (PRALG_1.Carrier I J) :=
  (WAYBEL18.Carrier_isManySortedSet hJ hT).1

private theorem cdom {I J i : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hT : isTopStructYielding J) (hi : i ∈ I) :
    i ∈ RELAT_1.dom (PRALG_1.Carrier I J) :=
  (WAYBEL18.Carrier_isManySortedSet hJ hT).2.symm ▸ hi

private theorem cmem {I J i x : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hT : isTopStructYielding J) (hi : i ∈ I)
    (hx : x ∈ (topAt J i).carrier) :
    x ∈ FUNCT_1.apply (PRALG_1.Carrier I J) i :=
  (WAYBEL18.Carrier_apply_topAt hJ hT hi).symm ▸ hx

private theorem csub {I J i A : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hT : isTopStructYielding J) (hi : i ∈ I)
    (hA : A ⊆ (topAt J i).carrier) :
    A ⊆ FUNCT_1.apply (PRALG_1.Carrier I J) i :=
  fun _ hx => cmem hJ hT hi (hA _ hx)

/-- YELLOW17:sch 1 — choice of a point in a product satisfying coordinatewise conditions. -/
theorem sch_ElProductEx {I J : TarskiSet.{u}} (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (_hI : I ≠ (∅ : TarskiSet.{u}))
    (hJ : PBOOLE.isManySortedSet I J) (hT : isTopStructYielding J)
    (_hN : isNonEmptyTopYielding J)
    (h : ∀ i, i ∈ I → ∃ x, x ∈ (topAt J i).carrier ∧ P x i) :
    ∃ f, f ∈ (productTop I J).carrier ∧ ∀ i, i ∈ I → P (FUNCT_1.apply f i) i := by
  classical
  let F : TarskiSet.{u} → TarskiSet.{u} := fun i =>
    if hi : i ∈ I then Classical.choose (h i hi) else ∅
  have hF : ∀ i, i ∈ I → F i ∈ (topAt J i).carrier ∧ P (F i) i := by
    intro i hi
    simpa only [F, dite_eq_left hi] using Classical.choose_spec (h i hi)
  let f := PBOOLE.msLambda I F
  have hf := PBOOLE.msLambda_isManySortedSet I F
  have hc := WAYBEL18.Carrier_isManySortedSet hJ hT
  refine ⟨f, (CARD_3.th9 hc.1 hf.1).mpr ⟨hf.2.trans hc.2.symm, ?_⟩, ?_⟩
  · intro i hi
    have hiI : i ∈ I := hc.2 ▸ hi
    change FUNCT_1.apply (PBOOLE.msLambda I F) i ∈ _
    rw [PBOOLE.msLambda_apply F hiI]
    exact cmem hJ hT hiI (hF i hiI).1
  · intro i hi
    change P (FUNCT_1.apply (PBOOLE.msLambda I F) i) i
    rw [PBOOLE.msLambda_apply F hi]
    exact (hF i hi).2

theorem th8 {I J i f : TarskiSet.{u}} (_hI : I ≠ (∅ : TarskiSet.{u}))
    (_hJ : PBOOLE.isManySortedSet I J) (_hT : isTopStructYielding J)
    (_hN : isNonEmptyTopYielding J) (_hi : i ∈ I)
    (hf : f ∈ (productTop I J).carrier) :
    FUNCT_1.apply (projTop I J i) f = FUNCT_1.apply f i :=
  (CARD_3.def16 _ _).2 f ((CARD_3.def16 (PRALG_1.Carrier I J) i).1.symm ▸ hf)

theorem th9 {I J i xi Ai : TarskiSet.{u}} (_hI : I ≠ (∅ : TarskiSet.{u}))
    (hJ : PBOOLE.isManySortedSet I J) (hT : isTopStructYielding J)
    (_hN : isNonEmptyTopYielding J) (hi : i ∈ I)
    (_hxi : xi ∈ (topAt J i).carrier) (hAi : Ai ⊆ (topAt J i).carrier)
    (h : XBOOLE_0.meets (RELAT_1.invimage (projTop I J i) (TARSKI.singleton xi))
      (RELAT_1.invimage (projTop I J i) Ai)) : xi ∈ Ai :=
  th1 (cfun hJ hT) (csub hJ hT hi hAi) h

theorem th10 {I J i : TarskiSet.{u}} (_hI : I ≠ (∅ : TarskiSet.{u}))
    (hJ : PBOOLE.isManySortedSet I J) (hT : isTopStructYielding J)
    (_hN : isNonEmptyTopYielding J) (hi : i ∈ I) :
    RELAT_1.invimage (projTop I J i) (topAt J i).carrier = (productTop I J).carrier := by
  change RELAT_1.invimage (CARD_3.proj (PRALG_1.Carrier I J) i) _ = _
  rw [← WAYBEL18.Carrier_apply_topAt hJ hT hi]
  exact th4 (cfun hJ hT) (cdom hJ hT hi)

theorem th11 {I J i xi f : TarskiSet.{u}} (_hI : I ≠ (∅ : TarskiSet.{u}))
    (hJ : PBOOLE.isManySortedSet I J) (hT : isTopStructYielding J)
    (_hN : isNonEmptyTopYielding J) (hi : i ∈ I)
    (hxi : xi ∈ (topAt J i).carrier) (hf : f ∈ (productTop I J).carrier) :
    FUNCT_7.update f i xi ∈ RELAT_1.invimage (projTop I J i) (TARSKI.singleton xi) :=
  th5 (cfun hJ hT) (WAYBEL18.productTop_constitutedFunctions hJ hT hf).1
    (cmem hJ hT hi hxi) (cdom hJ hT hi) hf

theorem th12 {I J i1 i2 xi1 Ai2 : TarskiSet.{u}} (_hI : I ≠ (∅ : TarskiSet.{u}))
    (hJ : PBOOLE.isManySortedSet I J) (hT : isTopStructYielding J)
    (hN : isNonEmptyTopYielding J) (hi1 : i1 ∈ I) (hi2 : i2 ∈ I)
    (hxi1 : xi1 ∈ (topAt J i1).carrier) (hAi2 : Ai2 ⊆ (topAt J i2).carrier)
    (hproper : Ai2 ≠ (topAt J i2).carrier) :
    RELAT_1.invimage (projTop I J i1) (TARSKI.singleton xi1) ⊆
        RELAT_1.invimage (projTop I J i2) Ai2 ↔
      i1 = i2 ∧ xi1 ∈ Ai2 := by
  apply th7 (cfun hJ hT) (csub hJ hT hi2 hAi2)
    (WAYBEL18.productTop_nonempty hJ hT hN) (cmem hJ hT hi1 hxi1)
    (cdom hJ hT hi1) (cdom hJ hT hi2)
  rwa [WAYBEL18.Carrier_apply_topAt hJ hT hi2]

theorem th13 {I J i1 i2 xi1 Ai2 f : TarskiSet.{u}} (_hI : I ≠ (∅ : TarskiSet.{u}))
    (hJ : PBOOLE.isManySortedSet I J) (hT : isTopStructYielding J)
    (_hN : isNonEmptyTopYielding J) (hi1 : i1 ∈ I) (hi2 : i2 ∈ I)
    (hxi1 : xi1 ∈ (topAt J i1).carrier) (hAi2 : Ai2 ⊆ (topAt J i2).carrier)
    (hf : f ∈ (productTop I J).carrier) (hne : i1 ≠ i2) :
    f ∈ RELAT_1.invimage (projTop I J i2) Ai2 ↔
      FUNCT_7.update f i1 xi1 ∈ RELAT_1.invimage (projTop I J i2) Ai2 :=
  th6 (cfun hJ hT) (WAYBEL18.productTop_constitutedFunctions hJ hT hf).1
    (csub hJ hT hi2 hAi2) (cmem hJ hT hi1 hxi1) hf hne

theorem th14 {T : TopStruct.{u}} (_hT : T.carrier ≠ (∅ : TarskiSet.{u})) :
    COMPTS_1.isCompact T ↔
      ∀ F, SETFAM_1.isSubsetFamily F T.carrier → TOPS_2.isOpenFamily T F →
        T.carrier ⊆ TARSKI.union F →
        ∃ G, SETFAM_1.isSubsetFamily G T.carrier ∧ G ⊆ F ∧
          T.carrier ⊆ TARSKI.union G ∧ FINSET_1.isFinite G := by
  constructor
  · intro h F hF ho hc
    obtain ⟨G, hG, hGF, hcov, hfin⟩ := h F hF hc ho
    exact ⟨G, hG, hGF, hcov, hfin⟩
  · intro h F hF hc ho
    obtain ⟨G, hG, hGF, hcov, hfin⟩ := h F hF ho hc
    exact ⟨G, hG, hGF, hcov, hfin⟩

/-- YELLOW17:15 — Alexander's subbase theorem. -/
theorem th15 {T : TopStruct.{u}} {B : TarskiSet.{u}}
    (hT : PRE_TOPC.isTopSpace T) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hB : CANTOR_1.isPrebasis T B) :
    COMPTS_1.isCompact T ↔
      ∀ F, F ⊆ B → T.carrier ⊆ TARSKI.union F →
        ∃ G, FINSET_1.isFinite G ∧ G ⊆ F ∧ T.carrier ⊆ TARSKI.union G :=
  (WAYBEL_3.th37 hT).symm.trans
    (WAYBEL_7.th31 hT hTne hB hT.1 hT.1 (fun _ hx => hx))

theorem th16 {I J A : TarskiSet.{u}} (_hI : I ≠ (∅ : TarskiSet.{u}))
    (hJ : PBOOLE.isManySortedSet I J) (hT : isTopStructYielding J)
    (_hN : isNonEmptyTopYielding J) (hA : A ∈ productPrebasis I J) :
    ∃ i, i ∈ I ∧ ∃ Ai, Ai ⊆ (topAt J i).carrier ∧
      PRE_TOPC.isOpen (topAt J i) Ai ∧ RELAT_1.invimage (projTop I J i) Ai = A := by
  obtain ⟨_, i, hi, V, hV, ho, he⟩ := (AXIOMS.sep_iff _ _ _).mp hA
  exact ⟨i, hi, V, hV, ho, (WAYBEL18.th4 hJ hT hi hV).trans he.symm⟩

theorem th17 {I J i xi A : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u}))
    (hJ : PBOOLE.isManySortedSet I J) (hT : isTopStructYielding J)
    (hN : isNonEmptyTopYielding J) (hi : i ∈ I)
    (hxi : xi ∈ (topAt J i).carrier) (hA : A ∈ productPrebasis I J)
    (hsub : RELAT_1.invimage (projTop I J i) (TARSKI.singleton xi) ⊆ A) :
    A = (productTop I J).carrier ∨
      ∃ Ai, Ai ⊆ (topAt J i).carrier ∧ Ai ≠ (topAt J i).carrier ∧ xi ∈ Ai ∧
        PRE_TOPC.isOpen (topAt J i) Ai ∧ A = RELAT_1.invimage (projTop I J i) Ai := by
  obtain ⟨i1, hi1, Ai, hAi, ho, he⟩ := th16 hI hJ hT hN hA
  by_cases hfull : Ai = (topAt J i1).carrier
  · left
    rw [← he, hfull]
    exact th10 hI hJ hT hN hi1
  · right
    rw [← he] at hsub
    obtain ⟨rfl, hx⟩ := (th12 hI hJ hT hN hi hi1 hxi hAi hfull).mp hsub
    exact ⟨Ai, hAi, hfull, hx, ho, he.symm⟩

/-- The family of inverse images of members of a family under a coordinate projection. -/
noncomputable def preimageFamily (I J i Fi : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.rng (PBOOLE.msLambda Fi (fun Ai => RELAT_1.invimage (projTop I J i) Ai))

private theorem mem_preimageFamily {I J i Fi X : TarskiSet.{u}} :
    X ∈ preimageFamily I J i Fi ↔
      ∃ Ai, Ai ∈ Fi ∧ X = RELAT_1.invimage (projTop I J i) Ai := by
  have hf := PBOOLE.msLambda_isManySortedSet Fi
    (fun Ai => RELAT_1.invimage (projTop I J i) Ai)
  rw [preimageFamily, FUNCT_1.def3 hf.1.2]
  constructor
  · rintro ⟨Ai, hAi, rfl⟩
    have h : Ai ∈ Fi := hf.2 ▸ hAi
    exact ⟨Ai, h, PBOOLE.msLambda_apply _ h⟩
  · rintro ⟨Ai, hAi, rfl⟩
    exact ⟨Ai, hf.2.symm ▸ hAi, (PBOOLE.msLambda_apply _ hAi).symm⟩

theorem th18 {I J i Fi : TarskiSet.{u}} (_hI : I ≠ (∅ : TarskiSet.{u}))
    (hJ : PBOOLE.isManySortedSet I J) (hT : isTopStructYielding J)
    (_hN : isNonEmptyTopYielding J) (hi : i ∈ I)
    (_hFi : SETFAM_1.isSubsetFamily Fi (topAt J i).carrier)
    (_hFine : Fi ≠ (∅ : TarskiSet.{u}))
    (hcov : (topAt J i).carrier ⊆ TARSKI.union Fi) :
    (productTop I J).carrier ⊆ TARSKI.union (preimageFamily I J i Fi) := by
  intro f hf
  obtain ⟨Ai, hAi, hmem⟩ :=
    (TARSKI.def4 _ _).mp (hcov _ (WAYBEL18.elem_apply_mem hJ hT hf hi))
  exact (TARSKI.def4 _ _).mpr
    ⟨_, pre_iff.mpr ⟨hf, hAi⟩, mem_preimageFamily.mpr ⟨Ai, hmem, rfl⟩⟩

theorem th19 {I J i xi G : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u}))
    (hJ : PBOOLE.isManySortedSet I J) (hT : isTopStructYielding J)
    (hN : isNonEmptyTopYielding J) (hi : i ∈ I)
    (hxi : xi ∈ (topAt J i).carrier) (hG : G ⊆ productPrebasis I J)
    (hcov : RELAT_1.invimage (projTop I J i) (TARSKI.singleton xi) ⊆ TARSKI.union G)
    (hno : ∀ A, A ∈ productPrebasis I J → A ∈ G →
      ¬ RELAT_1.invimage (projTop I J i) (TARSKI.singleton xi) ⊆ A) :
    (productTop I J).carrier ⊆ TARSKI.union G := by
  intro f hf
  let g := FUNCT_7.update f i xi
  have hg : g ∈ tpre I J i (TARSKI.singleton xi) := th11 hI hJ hT hN hi hxi hf
  obtain ⟨A, hgA, hAG⟩ := (TARSKI.def4 _ _).mp (hcov _ hg)
  obtain ⟨i2, hi2, Ai2, hAi2, _, he⟩ := th16 hI hJ hT hN (hG A hAG)
  have hproper : Ai2 ≠ (topAt J i2).carrier := by
    intro hfull
    apply hno A (hG A hAG) hAG
    rw [← he, hfull, th10 hI hJ hT hN hi2]
    exact fun _ hx => (pre_iff.mp hx).1
  have hne : i ≠ i2 := by
    intro e
    subst i2
    have hxiA : xi ∈ Ai2 := by
      have h := (pre_iff.mp hg).2
      have h' : g ∈ tpre I J i Ai2 := by
        change g ∈ RELAT_1.invimage (projTop I J i) Ai2
        rw [he]
        exact hgA
      have h'' := (pre_iff.mp h').2
      rwa [(TARSKI.def1 _ _).mp h] at h''
    apply hno A (hG A hAG) hAG
    rw [← he]
    exact (th12 hI hJ hT hN hi hi hxi hAi2 hproper).mpr ⟨rfl, hxiA⟩
  have hfA : f ∈ tpre I J i2 Ai2 :=
    (th13 hI hJ hT hN hi hi2 hxi hAi2 hf hne).mpr (he.symm ▸ hgA)
  exact (TARSKI.def4 _ _).mpr ⟨A, he ▸ hfA, hAG⟩

theorem th20 {I J i F : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u}))
    (hJ : PBOOLE.isManySortedSet I J) (hT : isTopStructYielding J)
    (hN : isNonEmptyTopYielding J) (hi : i ∈ I) (hF : F ⊆ productPrebasis I J)
    (hno : ∀ G, FINSET_1.isFinite G → G ⊆ F →
      ¬ (productTop I J).carrier ⊆ TARSKI.union G) :
    ∀ xi, xi ∈ (topAt J i).carrier → ∀ G, FINSET_1.isFinite G → G ⊆ F →
      RELAT_1.invimage (projTop I J i) (TARSKI.singleton xi) ⊆ TARSKI.union G →
      ∃ A, A ∈ productPrebasis I J ∧ A ∈ G ∧
        RELAT_1.invimage (projTop I J i) (TARSKI.singleton xi) ⊆ A := by
  intro xi hxi G hfin hGF hcov
  apply Classical.byContradiction
  intro hn
  apply hno G hfin hGF
  exact th19 hI hJ hT hN hi hxi (fun A hA => hF A (hGF A hA)) hcov
    (fun A hA hAG hsub => hn ⟨A, hA, hAG, hsub⟩)

theorem th21 {I J i F : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u}))
    (hJ : PBOOLE.isManySortedSet I J) (hT : isTopStructYielding J)
    (hN : isNonEmptyTopYielding J) (hi : i ∈ I) (hF : F ⊆ productPrebasis I J)
    (hno : ∀ G, FINSET_1.isFinite G → G ⊆ F →
      ¬ (productTop I J).carrier ⊆ TARSKI.union G) :
    ∀ xi, xi ∈ (topAt J i).carrier → ∀ G, FINSET_1.isFinite G → G ⊆ F →
      RELAT_1.invimage (projTop I J i) (TARSKI.singleton xi) ⊆ TARSKI.union G →
      ∃ Ai, Ai ⊆ (topAt J i).carrier ∧ Ai ≠ (topAt J i).carrier ∧ xi ∈ Ai ∧
        RELAT_1.invimage (projTop I J i) Ai ∈ G ∧ PRE_TOPC.isOpen (topAt J i) Ai := by
  intro xi hxi G hfin hGF hcov
  obtain ⟨A, hA, hAG, hsub⟩ := th20 hI hJ hT hN hi hF hno xi hxi G hfin hGF hcov
  rcases th17 hI hJ hT hN hi hxi hA hsub with he | ⟨Ai, hAi, hp, hx, ho, he⟩
  · exfalso
    apply hno (TARSKI.singleton A) (FINSET_1.singleton_isFinite A)
    · intro B hB
      rw [(TARSKI.def1 _ _).mp hB]
      exact hGF A hAG
    · intro x hx
      exact (TARSKI.def4 _ _).mpr ⟨A, he.symm ▸ hx, (TARSKI.def1 _ _).mpr rfl⟩
  · exact ⟨Ai, hAi, hp, hx, he ▸ hAG, ho⟩

theorem th22 {I J i F : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u}))
    (hJ : PBOOLE.isManySortedSet I J) (hT : isTopStructYielding J)
    (hN : isNonEmptyTopYielding J) (hi : i ∈ I) (hF : F ⊆ productPrebasis I J)
    (hcomp : ∀ k, k ∈ I → COMPTS_1.isCompact (topAt J k))
    (hno : ∀ G, FINSET_1.isFinite G → G ⊆ F →
      ¬ (productTop I J).carrier ⊆ TARSKI.union G) :
    ∃ xi, xi ∈ (topAt J i).carrier ∧ ∀ G, FINSET_1.isFinite G → G ⊆ F →
      ¬ RELAT_1.invimage (projTop I J i) (TARSKI.singleton xi) ⊆ TARSKI.union G := by
  classical
  apply Classical.byContradiction
  intro hn
  let B := AXIOMS.sep (ZFMISC_1.bool (topAt J i).carrier) (fun Ai =>
    RELAT_1.invimage (projTop I J i) Ai ∈ F ∧ PRE_TOPC.isOpen (topAt J i) Ai)
  have hB : SETFAM_1.isSubsetFamily B (topAt J i).carrier :=
    fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1
  have hBo : TOPS_2.isOpenFamily (topAt J i) B :=
    fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).2.2
  have hBc : (topAt J i).carrier ⊆ TARSKI.union B := by
    intro x hx
    have hex : ∃ G, FINSET_1.isFinite G ∧ G ⊆ F ∧
        RELAT_1.invimage (projTop I J i) (TARSKI.singleton x) ⊆ TARSKI.union G := by
      apply Classical.byContradiction
      intro hnone
      apply hn
      refine ⟨x, hx, ?_⟩
      intro G hfin hGF hc
      exact hnone ⟨G, hfin, hGF, hc⟩
    obtain ⟨G, hfin, hGF, hc⟩ := hex
    obtain ⟨Ai, hAi, _, hxA, hAG, ho⟩ := th21 hI hJ hT hN hi hF hno x hx G hfin hGF hc
    exact (TARSKI.def4 _ _).mpr ⟨Ai, hxA,
      (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hAi, hGF _ hAG, ho⟩⟩
  obtain ⟨G, _, hGB, hGc, hGf⟩ :=
    (th14 (WAYBEL18.topAt_nonempty hJ hT hN hi)).mp (hcomp i hi) B hB hBo hBc
  have hGne : G ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 (WAYBEL18.topAt_nonempty hJ hT hN hi)
    obtain ⟨A, _, hA⟩ := (TARSKI.def4 _ _).mp (hGc x hx)
    exact mem_ne hA
  have hGfam : SETFAM_1.isSubsetFamily G (topAt J i).carrier :=
    fun A hA => hB A (hGB A hA)
  let H := preimageFamily I J i G
  have hH : FINSET_1.isFinite H := by
    have hl := PBOOLE.msLambda_isManySortedSet G
      (fun Ai => RELAT_1.invimage (projTop I J i) Ai)
    exact FINSET_1.th8 hl.1 (hl.2.symm ▸ hGf)
  apply hno H hH
  · intro X hX
    obtain ⟨Ai, hAi, rfl⟩ := mem_preimageFamily.mp hX
    exact ((AXIOMS.sep_iff _ _ _).mp (hGB Ai hAi)).2.1
  · exact th18 hI hJ hT hN hi hGfam hGne hGc

/-- YELLOW17:23 — the Tichonov theorem: a product of compact spaces is compact. -/
theorem th23 {I J : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u}))
    (hJ : PBOOLE.isManySortedSet I J) (hT : isTopStructYielding J)
    (hN : isNonEmptyTopYielding J)
    (hcomp : ∀ i, i ∈ I → COMPTS_1.isCompact (topAt J i)) :
    COMPTS_1.isCompact (productTop I J) := by
  apply (th15 (WAYBEL18.productTop_isTopSpace I J)
    (WAYBEL18.productTop_nonempty hJ hT hN) (WAYBEL18.def3 I J).2).mpr
  intro F hF hcov
  apply Classical.byContradiction
  intro hn
  have hno : ∀ G, FINSET_1.isFinite G → G ⊆ F →
      ¬ (productTop I J).carrier ⊆ TARSKI.union G :=
    fun G hfin hGF hc => hn ⟨G, hfin, hGF, hc⟩
  obtain ⟨f, hf, hP⟩ := sch_ElProductEx
    (fun x i => ∀ G, FINSET_1.isFinite G → G ⊆ F →
      ¬ RELAT_1.invimage (projTop I J i) (TARSKI.singleton x) ⊆ TARSKI.union G)
    hI hJ hT hN (fun i hi => th22 hI hJ hT hN hi hF hcomp hno)
  obtain ⟨A, hfA, hAF⟩ := (TARSKI.def4 _ _).mp (hcov f hf)
  obtain ⟨i, hi, Ai, _, _, he⟩ := th16 hI hJ hT hN (hF A hAF)
  have hfi : FUNCT_1.apply f i ∈ Ai := by
    rw [← he] at hfA
    exact (pre_iff.mp hfA).2
  apply hP i hi (TARSKI.singleton A) (FINSET_1.singleton_isFinite A)
  · intro B hB
    rw [(TARSKI.def1 _ _).mp hB]
    exact hAF
  · intro g hg
    obtain ⟨hgp, hgi⟩ := pre_iff.mp hg
    have hgi' : FUNCT_1.apply g i ∈ Ai := ((TARSKI.def1 _ _).mp hgi).symm ▸ hfi
    have hgA : g ∈ A := he ▸ (pre_iff.mpr ⟨hgp, hgi'⟩)
    exact (TARSKI.def4 _ _).mpr ⟨A, hgA, (TARSKI.def1 _ _).mpr rfl⟩

end YELLOW17
