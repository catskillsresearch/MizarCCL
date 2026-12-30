module

public import MizarCCL.MSUALG_3
public import MizarCCL.WAYBEL_3
public import MizarCCL.YELLOW_6

/-!
# Mizar WAYBEL_5 — The Equational Characterization of Continuous Lattices

Translation of Mizar MML article WAYBEL_5 (Mariusz Żynel).
-/

@[expose] public section

namespace WAYBEL_5

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

/-- In a continuous semilattice, waybelow x is an ideal. -/
theorem waybelow_isIdeal {L : ORDERS_2.RelStr.{u}} (hP0 : ORDERS_2.isPoset L)
    (hc : WAYBEL_3.isContinuous L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    WAYBEL_0.isIdeal L (WAYBEL_3.waybelow L x) := by
  have hP : ORDERS_2.isPoset L := hP0
  refine ⟨WAYBEL_3.waybelow_sub L x, (hc.1 x hx).1, ?_, (hc.1 x hx).2⟩
  exact (WAYBEL_3.reg_waybelow_lower_wayabove_upper hP.1 hP.2.1 hx).1

/-- WAYBEL_5:Lm1. -/
theorem lm1 {L : ORDERS_2.RelStr.{u}} (hP0 : ORDERS_2.isPoset L)
    (hc : WAYBEL_3.isContinuous L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    WAYBEL_0.isIdeal L (WAYBEL_3.waybelow L x) ∧
      ORDERS_2.le L x (YELLOW_0.sup (WAYBEL_3.waybelow L x) L) ∧
      ∀ I, WAYBEL_0.isIdeal L I → ORDERS_2.le L x (YELLOW_0.sup I L) →
        WAYBEL_3.waybelow L x ⊆ I := by
  have happ := hc.2.2 x hx
  refine ⟨waybelow_isIdeal hP0 hc hx, ?_, ?_⟩
  · rw [← happ]; exact hP0.1 x hx
  · intro I hI hle y hy
    exact WAYBEL_3.th20 (WAYBEL_3.waybelow_sub L x y hy) ((WAYBEL_3.th7 (WAYBEL_3.waybelow_sub L x y hy)).mp hy) hI hle

/-! ## The Continuity of Lattices (Lm1–Lm4, Theorem 2.1) -/

/-- WAYBEL_5:Lm2. The reserved L is an up-complete semilattice. -/
theorem lm2 {L : ORDERS_2.RelStr.{u}} (hP0 : ORDERS_2.isPoset L)
    (hup : WAYBEL_0.isUpComplete L)
    (h : ∀ x, x ∈ L.carrier →
      WAYBEL_0.isIdeal L (WAYBEL_3.waybelow L x) ∧
      ORDERS_2.le L x (YELLOW_0.sup (WAYBEL_3.waybelow L x) L) ∧
      ∀ I, WAYBEL_0.isIdeal L I → ORDERS_2.le L x (YELLOW_0.sup I L) →
        WAYBEL_3.waybelow L x ⊆ I) :
    WAYBEL_3.isContinuous L := by
  have hP := hP0
  have happ : WAYBEL_3.isSatisfyingAxiomOfApproximation L := by
    intro x hx
    obtain ⟨hI, hle, _⟩ := h x hx
    have hex : YELLOW_0.exSupOf (WAYBEL_3.waybelow L x) L :=
      (WAYBEL_0.th75 hP.1 hP.2.2).mp hup _ hI.1 hI.2.1 hI.2.2.2
    have hs := YELLOW_0.def9 hex
    have hbelow : ORDERS_2.le L (YELLOW_0.sup (WAYBEL_3.waybelow L x) L) x :=
      hs.2.2.1 x hx (WAYBEL_3.th9 hP.1 hP.2.2 hx)
    exact (YELLOW_0.def3 L).mp hP.2.2 x _ hx hs.1 hle hbelow
  refine ⟨fun x hx => ⟨(h x hx).1.2.1, (h x hx).1.2.2.2⟩, hup, happ⟩

/-- WAYBEL_5, Theorem 2.1 (1) iff (2). -/
theorem thm21_1_iff_2 {L : ORDERS_2.RelStr.{u}} (hP0 : ORDERS_2.isPoset L)
    (hup : WAYBEL_0.isUpComplete L) :
    WAYBEL_3.isContinuous L ↔ ∀ x, x ∈ L.carrier →
      WAYBEL_0.isIdeal L (WAYBEL_3.waybelow L x) ∧
      ORDERS_2.le L x (YELLOW_0.sup (WAYBEL_3.waybelow L x) L) ∧
      ∀ I, WAYBEL_0.isIdeal L I → ORDERS_2.le L x (YELLOW_0.sup I L) →
        WAYBEL_3.waybelow L x ⊆ I :=
  ⟨fun hc _ hx => lm1 hP0 hc hx, lm2 hP0 hup⟩

/-- WAYBEL_5:Lm3. -/
theorem lm3 {L : ORDERS_2.RelStr.{u}} (hP0 : ORDERS_2.isPoset L)
    (hc : WAYBEL_3.isContinuous L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    ∃ I, WAYBEL_0.isIdeal L I ∧ ORDERS_2.le L x (YELLOW_0.sup I L) ∧
      ∀ J, WAYBEL_0.isIdeal L J → ORDERS_2.le L x (YELLOW_0.sup J L) → I ⊆ J :=
  ⟨WAYBEL_3.waybelow L x, (lm1 hP0 hc hx).1, (lm1 hP0 hc hx).2.1, (lm1 hP0 hc hx).2.2⟩

/-- WAYBEL_5:Lm4. -/
theorem lm4 {L : ORDERS_2.RelStr.{u}} (hP0 : ORDERS_2.isPoset L)
    (hup : WAYBEL_0.isUpComplete L)
    (h : ∀ x, x ∈ L.carrier → ∃ I, WAYBEL_0.isIdeal L I ∧
      ORDERS_2.le L x (YELLOW_0.sup I L) ∧
      ∀ J, WAYBEL_0.isIdeal L J → ORDERS_2.le L x (YELLOW_0.sup J L) → I ⊆ J) :
    WAYBEL_3.isContinuous L := by
  have hP := hP0
  apply lm2 hP0 hup
  intro x hx
  obtain ⟨I, hI, hxI, hleast⟩ := h x hx
  have hsub1 : I ⊆ WAYBEL_3.waybelow L x := by
    intro y hy
    have hyL := hI.1 y hy
    have hwb : WAYBEL_3.isWayBelow L y x := by
      apply WAYBEL_3.th21 hP hup
      intro J hJ hxJ
      exact hleast J hJ hxJ y hy
    exact (WAYBEL_3.th7 hyL).mpr hwb
  have hsub2 : WAYBEL_3.waybelow L x ⊆ I := by
    intro y hy
    exact WAYBEL_3.th20 (WAYBEL_3.waybelow_sub L x y hy)
      ((WAYBEL_3.th7 (WAYBEL_3.waybelow_sub L x y hy)).mp hy) hI hxI
  have heq : WAYBEL_3.waybelow L x = I :=
    TARSKI.extensionality (fun z => ⟨fun hz => hsub2 z hz, fun hz => hsub1 z hz⟩)
  rw [heq]
  exact ⟨hI, hxI, hleast⟩

/-- WAYBEL_5, Theorem 2.1 (1) iff (3). -/
theorem thm21_1_iff_3 {L : ORDERS_2.RelStr.{u}} (hP0 : ORDERS_2.isPoset L)
    (hup : WAYBEL_0.isUpComplete L) :
    WAYBEL_3.isContinuous L ↔ ∀ x, x ∈ L.carrier → ∃ I, WAYBEL_0.isIdeal L I ∧
      ORDERS_2.le L x (YELLOW_0.sup I L) ∧
      ∀ J, WAYBEL_0.isIdeal L J → ORDERS_2.le L x (YELLOW_0.sup J L) → I ⊆ J :=
  ⟨fun hc _ hx => lm3 hP0 hc hx, lm4 hP0 hup⟩

/-! ## SupMap as an upper adjoint (Theorem 2.1 (1) implies (4), (4) implies (1), (5) implies (4)) -/

/-- The lower adjoint candidate t maps to inf (SupMap L)"(uparrow {t}) in InclPoset (Ids L). -/
noncomputable def lowerAdj (L : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product L.carrier (WAYBEL_0.Ids L))
    (fun p => ∃ t, t ∈ L.carrier ∧
      p = TARSKI.pair t (YELLOW_0.inf
        (RELAT_1.invimage (YELLOW_2.SupMap L) (WAYBEL_0.uparrowPt L t))
        (YELLOW_1.InclPoset (WAYBEL_0.Ids L))))

theorem lowerAdj_isFunctionOf {L : ORDERS_2.RelStr.{u}}
    (hval : ∀ t, t ∈ L.carrier →
      YELLOW_0.inf (RELAT_1.invimage (YELLOW_2.SupMap L) (WAYBEL_0.uparrowPt L t))
        (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) ∈ WAYBEL_0.Ids L) :
    FUNCT_2.isFunctionOf (lowerAdj L) L.carrier (WAYBEL_0.Ids L) := by
  have hrel : RELAT_1.isRelation (lowerAdj L) := fun p hp => by
    obtain ⟨t, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
    exact ⟨t, _, rfl⟩
  have hfun : FUNCT_1.isFunctionLike (lowerAdj L) := by
    intro x y1 y2 h1 h2
    obtain ⟨_, t1, _, e1⟩ := (AXIOMS.sep_iff _ _ _).mp h1
    obtain ⟨_, t2, _, e2⟩ := (AXIOMS.sep_iff _ _ _).mp h2
    have p1 := TARSKI.pair_inj.mp e1
    have p2 := TARSKI.pair_inj.mp e2
    exact p1.2.trans ((congrArg (fun t => YELLOW_0.inf
      (RELAT_1.invimage (YELLOW_2.SupMap L) (WAYBEL_0.uparrowPt L t))
      (YELLOW_1.InclPoset (WAYBEL_0.Ids L))) (p1.1.symm.trans p2.1)).trans p2.2.symm)
  have hsub : lowerAdj L ⊆ ZFMISC_1.product L.carrier (WAYBEL_0.Ids L) :=
    fun p hp => ((AXIOMS.sep_iff _ _ _).mp hp).1
  have hdom : RELAT_1.dom (lowerAdj L) = L.carrier := by
    apply TARSKI.extensionality
    intro t
    constructor
    · intro ht
      obtain ⟨y, hp⟩ := (RELAT_1.dom_iff _ _).mp ht
      exact ((ZFMISC_1.th87).mp (hsub _ hp)).1
    · intro ht
      refine (RELAT_1.dom_iff _ _).mpr ⟨_, (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.th87).mpr ⟨ht, hval t ht⟩, t, ht, rfl⟩⟩
  refine ⟨⟨⟨hrel, hfun⟩, hsub⟩, ⟨fun _ => hdom, fun hIds => ?_⟩⟩
  apply TARSKI.extensionality
  intro p
  constructor
  · intro hp
    obtain ⟨t, ht, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
    exact absurd (hval t ht) (fun hm => not_mem_empty _ (hIds ▸ hm))
  · intro hp; exact absurd hp (not_mem_empty p)

theorem lowerAdj_apply {L : ORDERS_2.RelStr.{u}}
    (hf : FUNCT_2.isFunctionOf (lowerAdj L) L.carrier (WAYBEL_0.Ids L))
    {t : TarskiSet.{u}} (ht : t ∈ L.carrier)
    (hval : YELLOW_0.inf (RELAT_1.invimage (YELLOW_2.SupMap L) (WAYBEL_0.uparrowPt L t))
        (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) ∈ WAYBEL_0.Ids L) :
    FUNCT_1.apply (lowerAdj L) t =
      YELLOW_0.inf (RELAT_1.invimage (YELLOW_2.SupMap L) (WAYBEL_0.uparrowPt L t))
        (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) := by
  have hp : TARSKI.pair t (YELLOW_0.inf
      (RELAT_1.invimage (YELLOW_2.SupMap L) (WAYBEL_0.uparrowPt L t))
      (YELLOW_1.InclPoset (WAYBEL_0.Ids L))) ∈ lowerAdj L :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.th87).mpr ⟨ht, hval⟩, t, ht, rfl⟩
  exact ((FUNCT_1.th1 hf.1.1.2).mp hp).2.symm

/-- The preimage of an upper set under SupMap consists of ideals. -/
theorem preimage_sub_Ids {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hup : WAYBEL_0.isUpComplete L) (t : TarskiSet.{u}) :
    RELAT_1.invimage (YELLOW_2.SupMap L) (WAYBEL_0.uparrowPt L t) ⊆ WAYBEL_0.Ids L := by
  intro K hK
  have hd := ((FUNCT_1.def7 (YELLOW_2.SupMap_isFunctionOf hLne hP hup).1.1.2).mp hK).1
  exact YELLOW_2.th41.mpr ((YELLOW_2.th50 hLne hP hup).mp hd)

/-- Infima in the ideal lattice are ideals. -/
theorem inf_Ids_mem {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hlb : YELLOW_0.isLowerBounded L) (hss : WAYBEL_0.isSupSemilattice L)
    (A : TarskiSet.{u}) :
    YELLOW_0.inf A (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) ∈ WAYBEL_0.Ids L ∧
      YELLOW_0.exInfOf A (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) := by
  have hc := YELLOW_2.th48 hLne hlb hss
  have hPa := (YELLOW_1.InclPoset_poset (WAYBEL_0.Ids L)).2.2
  have hex := (YELLOW_0.th17 hc hPa A).2
  exact ⟨YELLOW_2.th41.mp (YELLOW_0.def10 hex).1 |> fun h => YELLOW_2.th41.mpr h, hex⟩

theorem sup_mem_carrier {L : ORDERS_2.RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hup : WAYBEL_0.isUpComplete L) {I : TarskiSet.{u}} (hI : WAYBEL_0.isIdeal L I) :
    YELLOW_0.sup I L ∈ L.carrier :=
  (YELLOW_0.def9 ((WAYBEL_0.th75 hP.1 hP.2.2).mp hup I hI.1 hI.2.1 hI.2.2.2)).1

/-- The least ideal whose supremum is at least t is the minimum of the preimage of uparrow {t}. -/
theorem least_ideal_isMinimum {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hss : WAYBEL_0.isSupSemilattice L)
    (hup : WAYBEL_0.isUpComplete L)
    {t J : TarskiSet.{u}} (ht : t ∈ L.carrier)
    (hJ : WAYBEL_0.isIdeal L J) (htJ : ORDERS_2.le L t (YELLOW_0.sup J L))
    (hleast : ∀ K, WAYBEL_0.isIdeal L K → ORDERS_2.le L t (YELLOW_0.sup K L) → J ⊆ K) :
    WAYBEL_1.isMinimumOf (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) J
      (RELAT_1.invimage (YELLOW_2.SupMap L) (WAYBEL_0.uparrowPt L t)) := by
  have hP := hss.2
  let P := YELLOW_1.InclPoset (WAYBEL_0.Ids L)
  let r := YELLOW_2.SupMap L
  let A := RELAT_1.invimage r (WAYBEL_0.uparrowPt L t)
  have hr : FUNCT_2.isFunctionOf r (WAYBEL_0.Ids L) L.carrier :=
    YELLOW_2.SupMap_isFunctionOf hLne hP hup
  have hmemA : ∀ K, WAYBEL_0.isIdeal L K → (K ∈ A ↔ ORDERS_2.le L t (YELLOW_0.sup K L)) := by
    intro K hK
    constructor
    · intro hKA
      have h := ((FUNCT_1.def7 hr.1.1.2).mp hKA).2
      rw [YELLOW_2.SupMap_apply hLne hP hup hK] at h
      exact (WAYBEL_0.th18 ht (sup_mem_carrier hP hup hK)).mp h
    · intro hle
      refine (FUNCT_1.def7 hr.1.1.2).mpr ⟨(YELLOW_2.th50 hLne hP hup).mpr hK, ?_⟩
      rw [YELLOW_2.SupMap_apply hLne hP hup hK]
      exact (WAYBEL_0.th18 ht (sup_mem_carrier hP hup hK)).mpr hle
  have hJA : J ∈ A := (hmemA J hJ).mpr htJ
  have hJP : J ∈ P.carrier := YELLOW_2.th41.mpr hJ
  have hlbA : LATTICE3.isLEThan P J A := by
    intro K hK hKA
    have hKid : WAYBEL_0.isIdeal L K := YELLOW_2.th41.mp hK
    have hsub := hleast K hKid ((hmemA K hKid).mp hKA)
    exact YELLOW_1.InclPoset_le.mpr ⟨hJP, hK, hsub⟩
  have hgreat : ∀ B, B ∈ P.carrier → LATTICE3.isLEThan P B A → ORDERS_2.le P B J :=
    fun B _ hB => hB J hJP hJA
  have hchar := (YELLOW_0.th31 (YELLOW_1.InclPoset_poset (WAYBEL_0.Ids L)).2.2 hJP A).mpr ⟨hlbA, hgreat⟩
  exact ⟨hchar.2, hchar.1, hchar.1 ▸ hJA⟩

/-- WAYBEL_5, Theorem 2.1 (1) implies (4). -/
theorem thm21_1_imp_4 {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hc : WAYBEL_3.isContinuous L) (hlb : YELLOW_0.isLowerBounded L)
    (hss : WAYBEL_0.isSupSemilattice L) :
    WAYBEL_1.isUpperAdjoint (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) L (YELLOW_2.SupMap L) := by
  have hP := hss.2
  have hup := hc.2.1
  let P := YELLOW_1.InclPoset (WAYBEL_0.Ids L)
  have hval : ∀ t, t ∈ L.carrier →
      YELLOW_0.inf (RELAT_1.invimage (YELLOW_2.SupMap L) (WAYBEL_0.uparrowPt L t)) P ∈ WAYBEL_0.Ids L :=
    fun t _ => (inf_Ids_mem hLne hlb hss _).1
  have hd := lowerAdj_isFunctionOf (L := L) hval
  have hr : FUNCT_2.isFunctionOf (YELLOW_2.SupMap L) P.carrier L.carrier :=
    YELLOW_2.SupMap_isFunctionOf hLne hP hup
  have hPne : ¬ STRUCT_0.isEmpty P.toOneSorted :=
    fun h => YELLOW_2.Ids_nonempty hLne hP.1 hP.2.1 h
  refine ⟨lowerAdj L, hd, (WAYBEL_1.th10 hPne hLne (YELLOW_1.InclPoset_poset _) hP hr hd).mpr ⟨?_, ?_⟩⟩
  · exact YELLOW_2.th51 hLne hP hup
  · intro t ht
    obtain ⟨J, hJ, htJ, hleast⟩ := lm3 hP hc ht
    have hmin := least_ideal_isMinimum hLne hss hup ht hJ htJ hleast
    have happ : FUNCT_1.apply (lowerAdj L) t =
        YELLOW_0.inf (RELAT_1.invimage (YELLOW_2.SupMap L) (WAYBEL_0.uparrowPt L t)) P :=
      lowerAdj_apply hd ht (hval t ht)
    rw [happ, ← hmin.2.1]
    exact hmin

/-- WAYBEL_5, Theorem 2.1 (4) implies (1). -/
theorem thm21_4_imp_1 {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hup : WAYBEL_0.isUpComplete L) (hlb : YELLOW_0.isLowerBounded L)
    (hLat : WAYBEL_0.isLATTICE L)
    (hadj : WAYBEL_1.isUpperAdjoint (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) L (YELLOW_2.SupMap L)) :
    WAYBEL_3.isContinuous L := by
  have hP := hLat.2.2
  have hss : WAYBEL_0.isSupSemilattice L := ⟨hLat.2.1, hP⟩
  let P := YELLOW_1.InclPoset (WAYBEL_0.Ids L)
  let r := YELLOW_2.SupMap L
  have hr : FUNCT_2.isFunctionOf r P.carrier L.carrier :=
    YELLOW_2.SupMap_isFunctionOf hLne hP hup
  have hPne : ¬ STRUCT_0.isEmpty P.toOneSorted :=
    fun h => YELLOW_2.Ids_nonempty hLne hP.1 hP.2.1 h
  obtain ⟨d, hdf, hgal⟩ := hadj
  apply lm4 hP hup
  intro x hx
  let A := RELAT_1.invimage r (WAYBEL_0.uparrowPt L x)
  let I := YELLOW_0.inf A P
  have hIids : I ∈ WAYBEL_0.Ids L := (inf_Ids_mem hLne hlb hss A).1
  have hIid : WAYBEL_0.isIdeal L I := YELLOW_2.th41.mp hIids
  have hleast : ∀ J, WAYBEL_0.isIdeal L J → ORDERS_2.le L x (YELLOW_0.sup J L) → I ⊆ J := by
    intro J hJ hxJ
    have hJA : J ∈ A := by
      refine (FUNCT_1.def7 hr.1.1.2).mpr ⟨(YELLOW_2.th50 hLne hP hup).mpr hJ, ?_⟩
      rw [YELLOW_2.SupMap_apply hLne hP hup hJ]
      exact (WAYBEL_0.th18 hx (sup_mem_carrier hP hup hJ)).mpr hxJ
    have hex := (inf_Ids_mem hLne hlb hss A).2
    have hle := (YELLOW_0.def10 hex).2.1 J (YELLOW_2.th41.mpr hJ) hJA
    exact (YELLOW_1.InclPoset_le.mp hle).2.2
  have hmin := ((WAYBEL_1.th10 hPne hLne (YELLOW_1.InclPoset_poset _) hP hr hdf).mp hgal).2 x hx
  have hIA : I ∈ A := by
    have h := hmin.2.2
    have heq : FUNCT_1.apply d x = I := hmin.2.1
    exact hmin.2.2
  have hxI : ORDERS_2.le L x (YELLOW_0.sup I L) := by
    have h := ((FUNCT_1.def7 hr.1.1.2).mp hIA).2
    rw [YELLOW_2.SupMap_apply hLne hP hup hIid] at h
    exact (WAYBEL_0.th18 hx (sup_mem_carrier hP hup hIid)).mp h
  exact ⟨I, hIid, hxI, hleast⟩

/-- WAYBEL_5, Theorem 2.1 (5) implies (4). -/
theorem thm21_5_imp_4 {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hcL : LATTICE3.isCompletePoset L) (hS : WAYBEL_0.isSemilattice L)
    (hip : WAYBEL_0.isInfsPreserving (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) L (YELLOW_2.SupMap L))
    (_hsp : WAYBEL_0.isSupsPreserving (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) L (YELLOW_2.SupMap L)) :
    WAYBEL_1.isUpperAdjoint (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) L (YELLOW_2.SupMap L) := by
  have hP := hS.2
  have hup : WAYBEL_0.isUpComplete L :=
    (WAYBEL_0.th75 hP.1 hP.2.2).mpr fun X _ _ _ => (YELLOW_0.th17 hcL hP.2.2 X).1
  let P := YELLOW_1.InclPoset (WAYBEL_0.Ids L)
  have hr : FUNCT_2.isFunctionOf (YELLOW_2.SupMap L) P.carrier L.carrier :=
    YELLOW_2.SupMap_isFunctionOf hLne hP hup
  have hPne : ¬ STRUCT_0.isEmpty P.toOneSorted :=
    fun h => YELLOW_2.Ids_nonempty hLne hP.1 hP.2.1 h
  have hlb : YELLOW_0.isLowerBounded L := by
    obtain ⟨b, hb, _, hlub⟩ := hcL (∅ : TarskiSet.{u})
    exact ⟨b, hb, fun c hc _ => hlub c hc (fun z _ hz => False.elim (not_mem_empty z hz))⟩
  have hws : LATTICE3.withSuprema L := by
    refine ⟨hLne, fun x y hx hy => ?_⟩
    obtain ⟨z, hz, hub, hlub⟩ := hcL (TARSKI.upair x y)
    have hxy : ∀ w, w ∈ TARSKI.upair x y → w ∈ L.carrier :=
      fun w hw => ((TARSKI.def2 x y w).mp hw).elim (· ▸ hx) (· ▸ hy)
    refine ⟨z, hz, hub x (hxy x ((TARSKI.def2 x y x).mpr (Or.inl rfl))) ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
      hub y (hxy y ((TARSKI.def2 x y y).mpr (Or.inr rfl))) ((TARSKI.def2 x y y).mpr (Or.inr rfl)), ?_⟩
    intro z' hz' hxz' hyz'
    exact hlub z' hz' (fun w hw hwU => ((TARSKI.def2 x y w).mp hwU).elim (fun e => e ▸ hxz') (fun e => e ▸ hyz'))
  have hss : WAYBEL_0.isSupSemilattice L := ⟨hws, hP⟩
  have hcP : LATTICE3.isCompletePoset P := YELLOW_2.th48 hLne hlb hss
  obtain ⟨d, hdf, hgal, _⟩ :=
    WAYBEL_1.th14 hPne hLne (YELLOW_1.InclPoset_poset _) hP hcP hr hip
  exact ⟨d, hdf, hgal⟩

/-! ## Double-indexed sets and the Frege operator (Th6–Th10, Lm5, Lm6) -/

/-- WAYBEL_5 mode: DoubleIndexedSet of K, D is ManySortedFunction of K, (J --> D). -/
def isDoubleIndexedSet (J D K F : TarskiSet.{u}) : Prop :=
  PBOOLE.isManySortedFunctionOf J K (FUNCOP_1.mapsTo J D) F

theorem doubleIndexed_dom {J D K F : TarskiSet.{u}} (h : isDoubleIndexedSet J D K F) :
    FUNCT_1.isFunction F ∧ RELAT_1.dom F = J := h.1

theorem doubleIndexed_fy {J D K F : TarskiSet.{u}} (h : isDoubleIndexedSet J D K F) :
    FUNCOP_1.isFunctionYielding F := by
  intro x hx
  have hxJ : x ∈ J := h.1.2 ▸ hx
  exact (h.2 x hxJ).1.1

/-- WAYBEL_5:Th6. -/
theorem th6 {J D K F j : TarskiSet.{u}} (h : isDoubleIndexedSet J D K F) (hj : j ∈ J) :
    FUNCT_2.isFunctionOf (FUNCT_1.apply F j) (FUNCT_1.apply K j) D := by
  have h1 := h.2 j hj
  rwa [FUNCOP_1.th7 hj] at h1

/-- Unlabeled: elements of dom (Frege F) are functions. -/
theorem frege_dom_isFunction {F f : TarskiSet.{u}} (_hF : FUNCT_1.isFunction F)
    (hf : f ∈ RELAT_1.dom (FUNCT_6.Frege F)) : FUNCT_1.isFunction f := by
  rw [(FUNCT_6.def7 F).1] at hf
  exact CARD_3.th48 (FUNCT_6.doms_isFunction F) hf

theorem doms_apply_dom {F x : TarskiSet.{u}} (hF : FUNCT_1.isFunction F)
    (hfy : FUNCOP_1.isFunctionYielding F) (hx : x ∈ RELAT_1.dom F) :
    FUNCT_1.apply (FUNCT_6.doms F) x = RELAT_1.dom (FUNCT_1.apply F x) := by
  have hx' : x ∈ RELAT_1.dom (FUNCT_6.doms F) := (FUNCT_6.th59 hF hfy) ▸ hx
  have h := FUNCT_6.th22 hF (hfy x hx) hx rfl
  exact h.2.1

/-- WAYBEL_5:Th8. -/
theorem th8 {F f : TarskiSet.{u}} (hF : FUNCT_1.isFunction F)
    (hfy : FUNCOP_1.isFunctionYielding F) (hf : FUNCT_1.isFunction f)
    (hfd : f ∈ RELAT_1.dom (FUNCT_6.Frege F)) :
    RELAT_1.dom f = RELAT_1.dom F ∧
      RELAT_1.dom F = RELAT_1.dom (FUNCT_1.apply (FUNCT_6.Frege F) f) := by
  have hfp : f ∈ CARD_3.product (FUNCT_6.doms F) := (FUNCT_6.def7 F).1 ▸ hfd
  have hprod := (CARD_3.th9 (FUNCT_6.doms_isFunction F) hf).mp hfp
  have hdoms := FUNCT_6.th59 hF hfy
  constructor
  · rw [hprod.1, hdoms]
  · rw [PRALG_2.def2 hF hfy hf hfp, (PRALG_1.def17 F f).2.1]

/-- WAYBEL_5:Th9. -/
theorem th9 {F f i : TarskiSet.{u}} (hF : FUNCT_1.isFunction F)
    (hfy : FUNCOP_1.isFunctionYielding F) (hf : FUNCT_1.isFunction f)
    (hfd : f ∈ RELAT_1.dom (FUNCT_6.Frege F)) (hi : i ∈ RELAT_1.dom F) :
    FUNCT_1.apply f i ∈ RELAT_1.dom (FUNCT_1.apply F i) ∧
      FUNCT_1.apply (FUNCT_1.apply (FUNCT_6.Frege F) f) i =
        FUNCT_1.apply (FUNCT_1.apply F i) (FUNCT_1.apply f i) ∧
      FUNCT_1.apply (FUNCT_1.apply F i) (FUNCT_1.apply f i) ∈
        RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege F) f) := by
  have hfp : f ∈ CARD_3.product (FUNCT_6.doms F) := (FUNCT_6.def7 F).1 ▸ hfd
  have hprod := (CARD_3.th9 (FUNCT_6.doms_isFunction F) hf).mp hfp
  have hidoms : i ∈ RELAT_1.dom (FUNCT_6.doms F) := (FUNCT_6.th59 hF hfy) ▸ hi
  have hmem : FUNCT_1.apply f i ∈ FUNCT_1.apply (FUNCT_6.doms F) i := hprod.2 i hidoms
  rw [doms_apply_dom hF hfy hi] at hmem
  have hG : FUNCT_1.apply (FUNCT_6.Frege F) f = PRALG_1.applyFamily F f :=
    PRALG_2.def2 hF hfy hf hfp
  have hval : FUNCT_1.apply (FUNCT_1.apply (FUNCT_6.Frege F) f) i =
      FUNCT_1.apply (FUNCT_1.apply F i) (FUNCT_1.apply f i) := by
    rw [hG]; exact (PRALG_1.def17 F f).2.2 i hi
  have hdomG : RELAT_1.dom (FUNCT_1.apply (FUNCT_6.Frege F) f) = RELAT_1.dom F :=
    (th8 hF hfy hf hfd).2.symm
  refine ⟨hmem, hval, ?_⟩
  have hiG : i ∈ RELAT_1.dom (FUNCT_1.apply (FUNCT_6.Frege F) f) := hdomG ▸ hi
  have hGf : FUNCT_1.isFunction (FUNCT_1.apply (FUNCT_6.Frege F) f) := by
    rw [hG]; exact (PRALG_1.def17 F f).1
  exact (FUNCT_1.def3 hGf.2).mpr ⟨i, hiG, hval.symm⟩

/-- WAYBEL_5:Th10. -/
theorem th10 {J D K F f : TarskiSet.{u}} (h : isDoubleIndexedSet J D K F)
    (hf : FUNCT_1.isFunction f) (hfd : f ∈ RELAT_1.dom (FUNCT_6.Frege F)) :
    FUNCT_2.isFunctionOf (FUNCT_1.apply (FUNCT_6.Frege F) f) J D := by
  have hF := h.1.1
  have hfy := doubleIndexed_fy h
  have hdomF : RELAT_1.dom F = J := h.1.2
  have hdomG : RELAT_1.dom (FUNCT_1.apply (FUNCT_6.Frege F) f) = J :=
    ((th8 hF hfy hf hfd).2).symm.trans hdomF
  have hfp : f ∈ CARD_3.product (FUNCT_6.doms F) := (FUNCT_6.def7 F).1 ▸ hfd
  have hG : FUNCT_1.apply (FUNCT_6.Frege F) f = PRALG_1.applyFamily F f :=
    PRALG_2.def2 hF hfy hf hfp
  have hGf : FUNCT_1.isFunction (FUNCT_1.apply (FUNCT_6.Frege F) f) := by
    rw [hG]; exact (PRALG_1.def17 F f).1
  have hrng : RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege F) f) ⊆ D := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := (FUNCT_1.def3 hGf.2).mp hy
    have hxJ : x ∈ J := hdomG ▸ hx
    have hxF : x ∈ RELAT_1.dom F := hdomF.symm ▸ hxJ
    have hFx := th6 h hxJ
    have h9 := th9 hF hfy hf hfd hxF
    have hyFx : y ∈ RELAT_1.rng (FUNCT_1.apply F x) :=
      (FUNCT_1.def3 hFx.1.1.2).mpr ⟨FUNCT_1.apply f x, h9.1, hyx.trans h9.2.1⟩
    obtain ⟨z, hz⟩ := (RELAT_1.rng_iff _ y).mp hyFx
    exact ((ZFMISC_1.th87).mp (hFx.1.2 _ hz)).2
  have := FUNCT_2.th2 hGf hrng
  rwa [hdomG] at this

/-- WAYBEL_5:Lm5. -/
theorem lm5 {J D K F f j : TarskiSet.{u}} (h : isDoubleIndexedSet J D K F)
    (hf : FUNCT_1.isFunction f) (hfd : f ∈ RELAT_1.dom (FUNCT_6.Frege F)) (hj : j ∈ J) :
    FUNCT_1.apply (FUNCT_1.apply (FUNCT_6.Frege F) f) j =
        FUNCT_1.apply (FUNCT_1.apply F j) (FUNCT_1.apply f j) ∧
      FUNCT_1.apply (FUNCT_1.apply F j) (FUNCT_1.apply f j) ∈
        RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege F) f) := by
  have hjF : j ∈ RELAT_1.dom F := h.1.2 ▸ hj
  exact (th9 h.1.1 (doubleIndexed_fy h) hf hfd hjF).2

/-- WAYBEL_5:Lm6. -/
theorem lm6 {J D K F f j : TarskiSet.{u}} (_hD : D ≠ (∅ : TarskiSet.{u}))
    (h : isDoubleIndexedSet J D K F)
    (hf : FUNCT_1.isFunction f) (hfd : f ∈ RELAT_1.dom (FUNCT_6.Frege F)) (hj : j ∈ J) :
    FUNCT_1.apply f j ∈ FUNCT_1.apply K j := by
  have hjF : j ∈ RELAT_1.dom F := h.1.2 ▸ hj
  have h9 := (th9 h.1.1 (doubleIndexed_fy h) hf hfd hjF).1
  have hFj := th6 h hj
  rwa [FUNCT_2.functionOf_dom_eq hFj _hD] at h9

/-! ## Componentwise suprema and infima (Def1, Def2, Th11–Th14, Lm7) -/

/-- Graph of the function on dom F sending x to v (F.x). -/
noncomputable def compWise (F : TarskiSet.{u}) (v : TarskiSet.{u} → TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (RELAT_1.dom F) (fun x => v (FUNCT_1.apply F x)))

theorem compWise_spec (F : TarskiSet.{u}) (v : TarskiSet.{u} → TarskiSet.{u}) :
    FUNCT_1.isFunction (compWise F v) ∧ RELAT_1.dom (compWise F v) = RELAT_1.dom F ∧
      ∀ x, x ∈ RELAT_1.dom F → FUNCT_1.apply (compWise F v) x = v (FUNCT_1.apply F x) :=
  Classical.choose_spec (FUNCT_1.sch_Lambda (RELAT_1.dom F) (fun x => v (FUNCT_1.apply F x)))

/-- WAYBEL_5:Def1, the componentwise supremum. -/
noncomputable def Sups (F : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  compWise F (fun X => YELLOW_0.sup (RELAT_1.rng X) L)

/-- WAYBEL_5:Def2, the componentwise infimum. -/
noncomputable def Infs (F : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  compWise F (fun X => YELLOW_0.inf (RELAT_1.rng X) L)

theorem sup_rng_mem {L : ORDERS_2.RelStr.{u}} (_hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hc : LATTICE3.isCompletePoset L) (ha : ORDERS_2.isAntisymmetric L) (X : TarskiSet.{u}) :
    YELLOW_0.sup (RELAT_1.rng X) L ∈ L.carrier :=
  (YELLOW_0.def9 (YELLOW_0.th17 hc ha _).1).1

theorem inf_rng_mem {L : ORDERS_2.RelStr.{u}}
    (hc : LATTICE3.isCompletePoset L) (ha : ORDERS_2.isAntisymmetric L) (X : TarskiSet.{u}) :
    YELLOW_0.inf (RELAT_1.rng X) L ∈ L.carrier :=
  (YELLOW_0.def10 (YELLOW_0.th17 hc ha _).2).1

theorem compWise_isFunctionOf {F : TarskiSet.{u}} {v : TarskiSet.{u} → TarskiSet.{u}}
    {Y : TarskiSet.{u}} (hv : ∀ X, v X ∈ Y) :
    FUNCT_2.isFunctionOf (compWise F v) (RELAT_1.dom F) Y := by
  obtain ⟨hf, hdom, hval⟩ := compWise_spec F v
  have hrng : RELAT_1.rng (compWise F v) ⊆ Y := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := (FUNCT_1.def3 hf.2).mp hy
    rw [hyx, hval x (hdom ▸ hx)]
    exact hv _
  have := FUNCT_2.th2 hf hrng
  rwa [hdom] at this

theorem def1 {F : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hc : LATTICE3.isCompletePoset L) (ha : ORDERS_2.isAntisymmetric L) :
    FUNCT_2.isFunctionOf (Sups F L) (RELAT_1.dom F) L.carrier ∧
      ∀ x, x ∈ RELAT_1.dom F →
        FUNCT_1.apply (Sups F L) x = YELLOW_0.sup (RELAT_1.rng (FUNCT_1.apply F x)) L :=
  ⟨compWise_isFunctionOf (sup_rng_mem hLne hc ha), (compWise_spec F _).2.2⟩

theorem def2 {F : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}}
    (hc : LATTICE3.isCompletePoset L) (ha : ORDERS_2.isAntisymmetric L) :
    FUNCT_2.isFunctionOf (Infs F L) (RELAT_1.dom F) L.carrier ∧
      ∀ x, x ∈ RELAT_1.dom F →
        FUNCT_1.apply (Infs F L) x = YELLOW_0.inf (RELAT_1.rng (FUNCT_1.apply F x)) L :=
  ⟨compWise_isFunctionOf (inf_rng_mem hc ha), (compWise_spec F _).2.2⟩

theorem compWise_eq {F G : TarskiSet.{u}} {v : TarskiSet.{u} → TarskiSet.{u}}
    (hd : RELAT_1.dom F = RELAT_1.dom G)
    (hv : ∀ x, x ∈ RELAT_1.dom F → v (FUNCT_1.apply F x) = v (FUNCT_1.apply G x)) :
    compWise F v = compWise G v := by
  obtain ⟨hf, hdomF, hvF⟩ := compWise_spec F v
  obtain ⟨hg, hdomG, hvG⟩ := compWise_spec G v
  apply FUNCT_1.th2 hf hg (hdomF.trans (hd.trans hdomG.symm))
  intro x hx
  have hxF : x ∈ RELAT_1.dom F := hdomF ▸ hx
  rw [hvF x hxF, hvG x (hd ▸ hxF), hv x hxF]

/-- WAYBEL_5:Th11. -/
theorem th11 {L : ORDERS_2.RelStr.{u}} {F G : TarskiSet.{u}}
    (hd : RELAT_1.dom F = RELAT_1.dom G)
    (hv : ∀ x, x ∈ RELAT_1.dom F →
      YELLOW_0.sup (RELAT_1.rng (FUNCT_1.apply F x)) L = YELLOW_0.sup (RELAT_1.rng (FUNCT_1.apply G x)) L) :
    Sups F L = Sups G L :=
  compWise_eq hd hv

/-- WAYBEL_5:Th12. -/
theorem th12 {L : ORDERS_2.RelStr.{u}} {F G : TarskiSet.{u}}
    (hd : RELAT_1.dom F = RELAT_1.dom G)
    (hv : ∀ x, x ∈ RELAT_1.dom F →
      YELLOW_0.inf (RELAT_1.rng (FUNCT_1.apply F x)) L = YELLOW_0.inf (RELAT_1.rng (FUNCT_1.apply G x)) L) :
    Infs F L = Infs G L :=
  compWise_eq hd hv

theorem compWise_rng {F : TarskiSet.{u}} {v : TarskiSet.{u} → TarskiSet.{u}} {y : TarskiSet.{u}} :
    y ∈ RELAT_1.rng (compWise F v) ↔ ∃ x, x ∈ RELAT_1.dom F ∧ y = v (FUNCT_1.apply F x) := by
  obtain ⟨hf, hdom, hval⟩ := compWise_spec F v
  constructor
  · intro hy
    obtain ⟨x, hx, hyx⟩ := (FUNCT_1.def3 hf.2).mp hy
    exact ⟨x, hdom ▸ hx, hyx.trans (hval x (hdom ▸ hx))⟩
  · rintro ⟨x, hx, hyx⟩
    exact (FUNCT_1.def3 hf.2).mpr ⟨x, hdom.symm ▸ hx, hyx.trans (hval x hx).symm⟩

/-- WAYBEL_5:Th13. -/
theorem th13 {L : ORDERS_2.RelStr.{u}} {F y : TarskiSet.{u}} :
    (y ∈ RELAT_1.rng (Sups F L) ↔
      ∃ x, x ∈ RELAT_1.dom F ∧ y = YELLOW_0.sup (RELAT_1.rng (FUNCT_1.apply F x)) L) ∧
    (y ∈ RELAT_1.rng (Infs F L) ↔
      ∃ x, x ∈ RELAT_1.dom F ∧ y = YELLOW_0.inf (RELAT_1.rng (FUNCT_1.apply F x)) L) :=
  ⟨compWise_rng, compWise_rng⟩

/-- WAYBEL_5:Th14. -/
theorem th14 {J K F : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}}
    (h : isDoubleIndexedSet J L.carrier K F) (x : TarskiSet.{u}) :
    (x ∈ RELAT_1.rng (Sups F L) ↔
      ∃ j, j ∈ J ∧ x = YELLOW_0.sup (RELAT_1.rng (FUNCT_1.apply F j)) L) ∧
    (x ∈ RELAT_1.rng (Infs F L) ↔
      ∃ j, j ∈ J ∧ x = YELLOW_0.inf (RELAT_1.rng (FUNCT_1.apply F j)) L) := by
  have hd : RELAT_1.dom F = J := h.1.2
  constructor
  · rw [th13.1]; simp only [hd]
  · rw [th13.2]; simp only [hd]

/-- WAYBEL_5:Lm7. -/
theorem lm7 {J K F f : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}}
    (_h : isDoubleIndexedSet J L.carrier K F) :
    f ∈ CARD_3.product (FUNCT_6.doms F) ↔ f ∈ RELAT_1.dom (FUNCT_6.Frege F) := by
  rw [(FUNCT_6.def7 F).1]

/-! ## Distributivity for directed double-indexed sets (Th15–Th17, Lm8) -/

/-- WAYBEL_5:Th15. -/
theorem th15 {L : ORDERS_2.RelStr.{u}} (hc : LATTICE3.isCompletePoset L)
    (ha : ORDERS_2.isAntisymmetric L) {F a : TarskiSet.{u}}
    (hF : FUNCT_1.isFunction F) (haL : a ∈ L.carrier)
    (h : ∀ f, FUNCT_1.isFunction f → f ∈ RELAT_1.dom (FUNCT_6.Frege F) →
      ORDERS_2.le L (YELLOW_0.inf (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege F) f)) L) a) :
    ORDERS_2.le L (YELLOW_0.sup (RELAT_1.rng (Infs (FUNCT_6.Frege F) L)) L) a := by
  have hbelow : LATTICE3.isSetLEThan L (RELAT_1.rng (Infs (FUNCT_6.Frege F) L)) a := by
    intro c _ hcR
    obtain ⟨f, hf, rfl⟩ := th13.2.mp hcR
    exact h f (frege_dom_isFunction hF hf) hf
  have hsupL := (YELLOW_0.def9 (YELLOW_0.th17 hc ha (RELAT_1.rng (Infs (FUNCT_6.Frege F) L))).1).1
  exact ((YELLOW_0.th32 hc ha hsupL _).mp rfl).2 a haL hbelow

theorem apply_mem_of_functionOf {f X Y x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) (hY : Y ≠ (∅ : TarskiSet.{u})) (hx : x ∈ X) :
    FUNCT_1.apply f x ∈ Y := by
  have hxd : x ∈ RELAT_1.dom f := (FUNCT_2.functionOf_dom_eq hf hY).symm ▸ hx
  have hp : TARSKI.pair x (FUNCT_1.apply f x) ∈ f := (FUNCT_1.th1 hf.1.1.2).mpr ⟨hxd, rfl⟩
  exact ((ZFMISC_1.th87).mp (hf.1.2 _ hp)).2

/-- WAYBEL_5:Th16. -/
theorem th16 {J K F : TarskiSet.{u}} {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hc : LATTICE3.isCompletePoset L) (hP : ORDERS_2.isPoset L)
    (h : isDoubleIndexedSet J L.carrier K F) :
    ORDERS_2.le L (YELLOW_0.sup (RELAT_1.rng (Infs (FUNCT_6.Frege F) L)) L)
      (YELLOW_0.inf (RELAT_1.rng (Sups F L)) L) := by
  have ha := hP.2.2
  have hF := h.1.1
  have hfy := doubleIndexed_fy h
  have hdomF : RELAT_1.dom F = J := h.1.2
  have hinfL : YELLOW_0.inf (RELAT_1.rng (Sups F L)) L ∈ L.carrier :=
    (YELLOW_0.def10 (YELLOW_0.th17 hc ha _).2).1
  have hlb : LATTICE3.isLEThan L
      (YELLOW_0.sup (RELAT_1.rng (Infs (FUNCT_6.Frege F) L)) L) (RELAT_1.rng (Sups F L)) := by
    intro c _ hcR
    obtain ⟨j, hj, rfl⟩ := (th14 h c).1.mp hcR
    apply th15 hc ha hF (sup_rng_mem hLne hc ha _)
    intro f hf hfd
    have hjF : j ∈ RELAT_1.dom F := hdomF.symm ▸ hj
    have h9 := th9 hF hfy hf hfd hjF
    have hFj := th6 h hj
    have hkj : FUNCT_1.apply f j ∈ FUNCT_1.apply K j := by
      have := h9.1
      rwa [FUNCT_2.functionOf_dom_eq hFj hLne] at this
    have hG := th10 h hf hfd
    have h1 := (YELLOW_2.th53 hLne hc ha hG hj).2
    have h2 := (YELLOW_2.th53 hLne hc ha hFj hkj).1
    rw [h9.2.1] at h1
    have hkjL := apply_mem_of_functionOf hFj hLne hkj
    exact hP.2.1 _ _ _ (inf_rng_mem hc ha _) hkjL (sup_rng_mem hLne hc ha _) h1 h2
  exact ((YELLOW_0.th33 hc ha hinfL _).mp rfl).2 _
    (YELLOW_0.def9 (YELLOW_0.th17 hc ha _).1).1 hlb

/-- WAYBEL_5:Th17. -/
theorem th17 {L : ORDERS_2.RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hcont : WAYBEL_3.isContinuous L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier)
    (h : ∀ c, c ∈ L.carrier → WAYBEL_3.isWayBelow L c a → ORDERS_2.le L c b) :
    ORDERS_2.le L a b := by
  have hbelow : LATTICE3.isSetLEThan L (WAYBEL_3.waybelow L a) b := by
    intro c _ hcW
    exact h c (WAYBEL_3.waybelow_sub L a c hcW) ((WAYBEL_3.th7 (WAYBEL_3.waybelow_sub L a c hcW)).mp hcW)
  have hex : YELLOW_0.exSupOf (WAYBEL_3.waybelow L a) L :=
    (WAYBEL_0.th75 hP.1 hP.2.2).mp hcont.2.1 _ (WAYBEL_3.waybelow_sub L a)
      (hcont.1 a ha).1 (hcont.1 a ha).2
  have hsupb : ORDERS_2.le L (YELLOW_0.sup (WAYBEL_3.waybelow L a) L) b :=
    (YELLOW_0.def9 hex).2.2.1 b hb hbelow
  rw [← hcont.2.2 a ha] at hsupb
  exact hsupb

/-- WAYBEL_5:Lm8. -/
theorem lm8 {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hc : LATTICE3.isCompletePoset L) (hP : ORDERS_2.isPoset L)
    (hcont : WAYBEL_3.isContinuous L)
    {J K F : TarskiSet.{u}}
    (h : isDoubleIndexedSet J L.carrier K F)
    (hKne : ∀ j, j ∈ J → FUNCT_1.apply K j ≠ (∅ : TarskiSet.{u}))
    (hdir : ∀ j, j ∈ J → WAYBEL_0.isDirected L (RELAT_1.rng (FUNCT_1.apply F j))) :
    YELLOW_0.inf (RELAT_1.rng (Sups F L)) L =
      YELLOW_0.sup (RELAT_1.rng (Infs (FUNCT_6.Frege F) L)) L := by
  have ha := hP.2.2
  have hF := h.1.1
  have hfy := doubleIndexed_fy h
  have hdomF : RELAT_1.dom F = J := h.1.2
  have hinfS : YELLOW_0.inf (RELAT_1.rng (Sups F L)) L ∈ L.carrier :=
    (YELLOW_0.def10 (YELLOW_0.th17 hc ha _).2).1
  have hsupI : YELLOW_0.sup (RELAT_1.rng (Infs (FUNCT_6.Frege F) L)) L ∈ L.carrier :=
    (YELLOW_0.def9 (YELLOW_0.th17 hc ha _).1).1
  have hle : ORDERS_2.le L (YELLOW_0.inf (RELAT_1.rng (Sups F L)) L)
      (YELLOW_0.sup (RELAT_1.rng (Infs (FUNCT_6.Frege F) L)) L) := by
    apply th17 hP hcont hinfS hsupI
    intro c hcL hcw
    -- for each j, c << Sup (F.j)
    have hcwj : ∀ j, j ∈ J → WAYBEL_3.isWayBelow L c
        (YELLOW_0.sup (RELAT_1.rng (FUNCT_1.apply F j)) L) := by
      intro j hj
      have hmem : YELLOW_0.sup (RELAT_1.rng (FUNCT_1.apply F j)) L ∈ RELAT_1.rng (Sups F L) :=
        (th14 h _).1.mpr ⟨j, hj, rfl⟩
      have hinf_le := (YELLOW_2.th22 hc ha (sup_rng_mem hLne hc ha _) hmem).2
      exact WAYBEL_3.th2 hP.2.1 hcL hcL hinfS (sup_rng_mem hLne hc ha _)
        (hP.1 c hcL) hcw hinf_le
    -- choose f with c ≤ (F.j).(f.j)
    have hchoose : ∀ j, j ∈ J → ∃ k, k ∈ FUNCT_1.apply K j ∧
        ORDERS_2.le L c (FUNCT_1.apply (FUNCT_1.apply F j) k) := by
      intro j hj
      have hFj := th6 h hj
      have hrne : RELAT_1.rng (FUNCT_1.apply F j) ≠ (∅ : TarskiSet.{u}) := by
        intro he
        have hne : ∃ k, k ∈ FUNCT_1.apply K j := Classical.byContradiction fun hn =>
          hKne j hj (TARSKI.extensionality fun z =>
            ⟨fun hz => False.elim (hn ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
        obtain ⟨k, hk⟩ := hne
        have hkL := apply_mem_of_functionOf hFj hLne hk
        have hkd : k ∈ RELAT_1.dom (FUNCT_1.apply F j) :=
          (FUNCT_2.functionOf_dom_eq hFj hLne).symm ▸ hk
        have : FUNCT_1.apply (FUNCT_1.apply F j) k ∈ RELAT_1.rng (FUNCT_1.apply F j) :=
          (FUNCT_1.def3 hFj.1.1.2).mpr ⟨k, hkd, rfl⟩
        exact not_mem_empty _ (he ▸ this)
      obtain ⟨d, hdL, hdR, hcd⟩ := hcwj j hj _ (fun z hz => by
          obtain ⟨w, hw⟩ := (RELAT_1.rng_iff _ z).mp hz
          exact ((ZFMISC_1.th87).mp (hFj.1.2 _ hw)).2) hrne (hdir j hj) (hP.1 _ (sup_rng_mem hLne hc ha _))
      obtain ⟨k, hk, hdk⟩ := (FUNCT_1.def3 hFj.1.1.2).mp hdR
      have hkK : k ∈ FUNCT_1.apply K j := (FUNCT_2.functionOf_dom_eq hFj hLne) ▸ hk
      exact ⟨k, hkK, hdk ▸ hcd⟩
    letI := Classical.propDecidable
    obtain ⟨f, hf, hfdom, hfval⟩ := FUNCT_1.sch_Lambda J (fun j =>
      if hj : ∃ k, k ∈ FUNCT_1.apply K j ∧
          ORDERS_2.le L c (FUNCT_1.apply (FUNCT_1.apply F j) k)
      then Classical.choose hj else ∅)
    have hfP : ∀ j, j ∈ J → FUNCT_1.apply f j ∈ FUNCT_1.apply K j ∧
        ORDERS_2.le L c (FUNCT_1.apply (FUNCT_1.apply F j) (FUNCT_1.apply f j)) := by
      intro j hj
      have hex := hchoose j hj
      rw [hfval j hj, dite_eq_left hex]
      exact Classical.choose_spec hex
    have hfp : f ∈ CARD_3.product (FUNCT_6.doms F) := by
      refine (CARD_3.th9 (FUNCT_6.doms_isFunction F) hf).mpr ⟨?_, ?_⟩
      · rw [hfdom, FUNCT_6.th59 hF hfy, hdomF]
      · intro x hx
        have hxF : x ∈ RELAT_1.dom F := ((FUNCT_6.th59 hF hfy) ▸ hx)
        have hxJ : x ∈ J := hdomF ▸ hxF
        rw [doms_apply_dom hF hfy hxF, FUNCT_2.functionOf_dom_eq (th6 h hxJ) hLne]
        exact (hfP x hxJ).1
    have hfd : f ∈ RELAT_1.dom (FUNCT_6.Frege F) := (FUNCT_6.def7 F).1.symm ▸ hfp
    have hG := th10 h hf hfd
    have hcle : ORDERS_2.le L c
        (YELLOW_0.inf (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege F) f)) L) := by
      apply YELLOW_2.th55 hLne hc ha hG hcL
      intro j hj
      have h9 := lm5 h hf hfd hj
      rw [h9.1]
      exact (hfP j hj).2
    have hmem : YELLOW_0.inf (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege F) f)) L ∈
        RELAT_1.rng (Infs (FUNCT_6.Frege F) L) :=
      th13.2.mpr ⟨f, hfd, rfl⟩
    have hle' := (YELLOW_2.th22 hc ha (inf_rng_mem hc ha _) hmem).1
    exact hP.2.1 c _ _ hcL (inf_rng_mem hc ha _) hsupI hcle hle'
  have hge := th16 hLne hc hP h
  exact (YELLOW_0.def3 L).mp ha _ _ hinfS hsupI hle hge

/-! ## Theorem 2.3, first equivalence (Th18, Lm9) -/

/-- Directed nonempty subsets of L whose supremum is at least x. -/
noncomputable def dirSupra (L : ORDERS_2.RelStr.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool L.carrier) (fun D =>
    D ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_0.isDirected L D ∧ ORDERS_2.le L x (YELLOW_0.sup D L))

theorem dirSupra_iff {L : ORDERS_2.RelStr.{u}} {x D : TarskiSet.{u}} :
    D ∈ dirSupra L x ↔ D ⊆ L.carrier ∧ D ≠ (∅ : TarskiSet.{u}) ∧
      WAYBEL_0.isDirected L D ∧ ORDERS_2.le L x (YELLOW_0.sup D L) := by
  unfold dirSupra
  rw [AXIOMS.sep_iff, ZFMISC_1.def1]

/-- The double-indexed set whose components are identities on the members of dirSupra. -/
noncomputable def idFamily (L : ORDERS_2.RelStr.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  compWise (RELAT_1.id (dirSupra L x)) (fun D => RELAT_1.id D)

theorem id_dom (X : TarskiSet.{u}) : RELAT_1.dom (RELAT_1.id X) = X := RELAT_1.id_dom X

theorem idFamily_spec (L : ORDERS_2.RelStr.{u}) (x : TarskiSet.{u}) :
    FUNCT_1.isFunction (idFamily L x) ∧ RELAT_1.dom (idFamily L x) = dirSupra L x ∧
      ∀ j, j ∈ dirSupra L x → FUNCT_1.apply (idFamily L x) j = RELAT_1.id j := by
  obtain ⟨hf, hd, hv⟩ := compWise_spec (RELAT_1.id (dirSupra L x)) (fun D => RELAT_1.id D)
  rw [id_dom] at hd
  refine ⟨hf, hd, fun j hj => ?_⟩
  show FUNCT_1.apply (compWise (RELAT_1.id (dirSupra L x)) fun D => RELAT_1.id D) j = RELAT_1.id j
  rw [hv j ((RELAT_1.id_dom _).symm ▸ hj), FUNCT_1.th18 hj]

theorem idFamily_isDoubleIndexed (L : ORDERS_2.RelStr.{u}) (x : TarskiSet.{u}) :
    isDoubleIndexedSet (dirSupra L x) L.carrier (RELAT_1.id (dirSupra L x)) (idFamily L x) := by
  obtain ⟨hf, hd, hv⟩ := idFamily_spec L x
  refine ⟨⟨hf, hd⟩, fun j hj => ?_⟩
  rw [hv j hj, FUNCT_1.th18 hj, FUNCOP_1.th7 hj]
  have hsub : j ⊆ L.carrier := (dirSupra_iff.mp hj).1
  have hrng : RELAT_1.rng (RELAT_1.id j) ⊆ L.carrier := by
    intro y hy
    obtain ⟨z, hz⟩ := (RELAT_1.rng_iff _ y).mp hy
    have := (RELAT_1.def10 j z y).mp hz
    exact hsub y (this.2 ▸ this.1)
  have h2 := FUNCT_2.th2 (FUNCT_1.id_isFunction j) hrng
  rwa [id_dom] at h2

theorem idFamily_rng {L : ORDERS_2.RelStr.{u}} {x j : TarskiSet.{u}} (hj : j ∈ dirSupra L x) :
    RELAT_1.rng (FUNCT_1.apply (idFamily L x) j) = j := by
  rw [(idFamily_spec L x).2.2 j hj]
  exact RELAT_1.id_rng j

/-- The construction behind WAYBEL_5:Th18: the identity family satisfies the approximation equation. -/
theorem idFamily_approx {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hc : LATTICE3.isCompletePoset L) (hP : ORDERS_2.isPoset L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier)
    (heq : YELLOW_0.inf (RELAT_1.rng (Sups (idFamily L x) L)) L =
      YELLOW_0.sup (RELAT_1.rng (Infs (FUNCT_6.Frege (idFamily L x)) L)) L) :
    x = YELLOW_0.sup (WAYBEL_3.waybelow L x) L := by
  have ha := hP.2.2
  let F := idFamily L x
  let J := dirSupra L x
  have h := idFamily_isDoubleIndexed L x
  have hF := h.1.1
  have hfy := doubleIndexed_fy h
  have hsing : TARSKI.singleton x ∈ J := by
    refine dirSupra_iff.mpr ⟨fun z hz => ((TARSKI.singleton_iff x z).mp hz) ▸ hx,
      fun he => not_mem_empty x (he ▸ (TARSKI.singleton_iff x x).mpr rfl),
      (WAYBEL_0.th5 hP.1 hx).1, ?_⟩
    rw [(YELLOW_0.th39 hP.1 ha hx).1]
    exact hP.1 x hx
  have hxle : ORDERS_2.le L x (YELLOW_0.inf (RELAT_1.rng (Sups F L)) L) := by
    have hinfL : YELLOW_0.inf (RELAT_1.rng (Sups F L)) L ∈ L.carrier :=
      (YELLOW_0.def10 (YELLOW_0.th17 hc ha _).2).1
    apply ((YELLOW_0.th33 hc ha hinfL _).mp rfl).2 x hx
    intro b _ hb
    obtain ⟨j, hj, rfl⟩ := (th14 h b).1.mp hb
    rw [idFamily_rng hj]
    exact (dirSupra_iff.mp hj).2.2.2
  have hlex : ORDERS_2.le L (YELLOW_0.inf (RELAT_1.rng (Sups F L)) L) x := by
    have hmem : YELLOW_0.sup (RELAT_1.rng (FUNCT_1.apply F (TARSKI.singleton x))) L ∈
        RELAT_1.rng (Sups F L) := (th14 h _).1.mpr ⟨_, hsing, rfl⟩
    have h2 := (YELLOW_2.th22 hc ha (sup_rng_mem hLne hc ha _) hmem).2
    rw [idFamily_rng hsing, (YELLOW_0.th39 hP.1 ha hx).1] at h2
    exact h2
  have hxeq : x = YELLOW_0.inf (RELAT_1.rng (Sups F L)) L :=
    (YELLOW_0.def3 L).mp ha _ _ hx ((YELLOW_0.def10 (YELLOW_0.th17 hc ha _).2).1) hxle hlex
  have hwbL : YELLOW_0.sup (WAYBEL_3.waybelow L x) L ∈ L.carrier :=
    (YELLOW_0.def9 (YELLOW_0.th17 hc ha _).1).1
  have hsupwb : ORDERS_2.le L
      (YELLOW_0.sup (RELAT_1.rng (Infs (FUNCT_6.Frege F) L)) L)
      (YELLOW_0.sup (WAYBEL_3.waybelow L x) L) := by
    apply th15 hc ha hF hwbL
    intro f hf hfd
    let a := YELLOW_0.inf (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege F) f)) L
    have haL : a ∈ L.carrier := inf_rng_mem hc ha _
    have hwb : WAYBEL_3.isWayBelow L a x := by
      intro D hDsub hDne hDdir hxD
      have hDJ : D ∈ J := dirSupra_iff.mpr ⟨hDsub, hDne, hDdir, hxD⟩
      have hfj : FUNCT_1.apply f D ∈ D := by
        have hDJF : D ∈ RELAT_1.dom F := (h.1.2).symm ▸ hDJ
        have h9 := (th9 hF hfy hf hfd hDJF).1
        have hFD := th6 h hDJ
        have hk : FUNCT_1.apply f D ∈ FUNCT_1.apply (RELAT_1.id J) D := by
          rwa [FUNCT_2.functionOf_dom_eq hFD hLne] at h9
        rwa [FUNCT_1.th18 hDJ] at hk
      have hG := th10 h hf hfd
      have hinf_le : ORDERS_2.le L a (FUNCT_1.apply (FUNCT_1.apply (FUNCT_6.Frege F) f) D) :=
        (YELLOW_2.th53 hLne hc ha hG hDJ).2
      have hval : FUNCT_1.apply (FUNCT_1.apply (FUNCT_6.Frege F) f) D = FUNCT_1.apply f D := by
        have hDJF : D ∈ RELAT_1.dom F := (h.1.2).symm ▸ hDJ
        have h9 := (th9 hF hfy hf hfd hDJF).2.1
        rw [h9, (idFamily_spec L x).2.2 D hDJ, FUNCT_1.th18 hfj]
      rw [hval] at hinf_le
      exact ⟨FUNCT_1.apply f D, hDsub _ hfj, hfj, hinf_le⟩
    have hmem : a ∈ WAYBEL_3.waybelow L x := (WAYBEL_3.th7 haL).mpr hwb
    exact (YELLOW_2.th22 hc ha haL hmem).1
  have hwb_le : ORDERS_2.le L (YELLOW_0.sup (WAYBEL_3.waybelow L x) L) x :=
    (YELLOW_0.def9 (YELLOW_0.th17 hc ha _).1).2.2.1 x hx (WAYBEL_3.th9 hP.1 ha hx)
  have h1 : ORDERS_2.le L x (YELLOW_0.sup (WAYBEL_3.waybelow L x) L) := by
    have hchain : ORDERS_2.le L (YELLOW_0.inf (RELAT_1.rng (Sups F L)) L)
        (YELLOW_0.sup (WAYBEL_3.waybelow L x) L) := heq.symm ▸ hsupwb
    exact hxeq ▸ hchain
  exact (YELLOW_0.def3 L).mp ha _ _ hx hwbL h1 hwb_le

/-- A complete lattice is lower-bounded. -/
theorem complete_lowerBounded {L : ORDERS_2.RelStr.{u}} (hc : LATTICE3.isCompletePoset L) :
    YELLOW_0.isLowerBounded L := by
  obtain ⟨b, hb, _, hlub⟩ := hc (∅ : TarskiSet.{u})
  exact ⟨b, hb, fun c hcL _ => hlub c hcL (fun z _ hz => False.elim (not_mem_empty z hz))⟩

/-- Approximation implies continuity for a complete lattice. -/
theorem continuous_of_approx {L : ORDERS_2.RelStr.{u}}
    (hLat : WAYBEL_0.isLATTICE L) (hc : LATTICE3.isCompletePoset L)
    (happ : WAYBEL_3.isSatisfyingAxiomOfApproximation L) :
    WAYBEL_3.isContinuous L := by
  have hP := hLat.2.2
  have hup : WAYBEL_0.isUpComplete L :=
    (WAYBEL_0.th75 hP.1 hP.2.2).mpr fun X _ _ _ => (YELLOW_0.th17 hc hP.2.2 X).1
  have hlb := complete_lowerBounded hc
  have hws : LATTICE3.withSuprema L := by
    refine ⟨hLat.2.1.1, fun x y hx hy => ?_⟩
    obtain ⟨z, hz, hub, hlub⟩ := hc (TARSKI.upair x y)
    have hxy : ∀ w, w ∈ TARSKI.upair x y → w ∈ L.carrier :=
      fun w hw => ((TARSKI.def2 x y w).mp hw).elim (· ▸ hx) (· ▸ hy)
    refine ⟨z, hz, hub x (hxy x ((TARSKI.def2 x y x).mpr (Or.inl rfl))) ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
      hub y (hxy y ((TARSKI.def2 x y y).mpr (Or.inr rfl))) ((TARSKI.def2 x y y).mpr (Or.inr rfl)), ?_⟩
    intro z' hz' hxz' hyz'
    exact hlub z' hz' (fun w hw hwU => ((TARSKI.def2 x y w).mp hwU).elim (fun e => e ▸ hxz') (fun e => e ▸ hyz'))
  refine ⟨fun x hx => ⟨WAYBEL_3.reg_waybelow_nonempty hP.2.2 hlb x,
    WAYBEL_3.reg_waybelow_directed hP (Or.inl hws) hx⟩, hup, happ⟩


/-- WAYBEL_5:Lm9, and hence Th18. -/
theorem lm9 {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLat : WAYBEL_0.isLATTICE L) (hc : LATTICE3.isCompletePoset L)
    (hdist : ∀ J K F, J ≠ (∅ : TarskiSet.{u}) →
      isDoubleIndexedSet J L.carrier K F →
      (∀ j, j ∈ J → FUNCT_1.apply K j ≠ (∅ : TarskiSet.{u})) →
      (∀ j, j ∈ J → WAYBEL_0.isDirected L (RELAT_1.rng (FUNCT_1.apply F j))) →
      YELLOW_0.inf (RELAT_1.rng (Sups F L)) L =
        YELLOW_0.sup (RELAT_1.rng (Infs (FUNCT_6.Frege F) L)) L) :
    WAYBEL_3.isContinuous L := by
  apply continuous_of_approx hLat hc
  intro x hx
  have hsing_ne : dirSupra L x ≠ (∅ : TarskiSet.{u}) := by
    intro he
    have hsing : TARSKI.singleton x ∈ dirSupra L x := by
      refine dirSupra_iff.mpr ⟨fun z hz => ((TARSKI.singleton_iff x z).mp hz) ▸ hx,
        fun he' => not_mem_empty x (he' ▸ (TARSKI.singleton_iff x x).mpr rfl),
        (WAYBEL_0.th5 hLat.2.2.1 hx).1, ?_⟩
      rw [(YELLOW_0.th39 hLat.2.2.1 hLat.2.2.2.2 hx).1]
      exact hLat.2.2.1 x hx
    exact not_mem_empty _ (he ▸ hsing)
  apply idFamily_approx hLne hc hLat.2.2 hx
  apply hdist _ _ _ hsing_ne (idFamily_isDoubleIndexed L x)
  · intro j hj he
    rw [FUNCT_1.th18 hj] at he
    exact (dirSupra_iff.mp hj).2.1 he
  · intro j hj
    rw [idFamily_rng hj]
    exact (dirSupra_iff.mp hj).2.2.1

/-- WAYBEL_5:Th18, Theorem 2.3 (2) implies (1). The universe restrictions only narrow the hypothesis. -/
theorem th18 {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLat : WAYBEL_0.isLATTICE L) (hc : LATTICE3.isCompletePoset L)
    (hdist : ∀ J K F, J ≠ (∅ : TarskiSet.{u}) →
      isDoubleIndexedSet J L.carrier K F →
      (∀ j, j ∈ J → FUNCT_1.apply K j ≠ (∅ : TarskiSet.{u})) →
      (∀ j, j ∈ J → WAYBEL_0.isDirected L (RELAT_1.rng (FUNCT_1.apply F j))) →
      YELLOW_0.inf (RELAT_1.rng (Sups F L)) L =
        YELLOW_0.sup (RELAT_1.rng (Infs (FUNCT_6.Frege F) L)) L) :
    WAYBEL_3.isContinuous L :=
  lm9 hLne hLat hc hdist


/-- WAYBEL_5, Theorem 2.3 (1) iff (2). -/
theorem thm23_1_iff_2 {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLat : WAYBEL_0.isLATTICE L) (hc : LATTICE3.isCompletePoset L) :
    WAYBEL_3.isContinuous L ↔
      ∀ J K F, J ≠ (∅ : TarskiSet.{u}) →
        isDoubleIndexedSet J L.carrier K F →
        (∀ j, j ∈ J → FUNCT_1.apply K j ≠ (∅ : TarskiSet.{u})) →
        (∀ j, j ∈ J → WAYBEL_0.isDirected L (RELAT_1.rng (FUNCT_1.apply F j))) →
        YELLOW_0.inf (RELAT_1.rng (Sups F L)) L =
          YELLOW_0.sup (RELAT_1.rng (Infs (FUNCT_6.Frege F) L)) L := by
  constructor
  · intro hcont J K F _ h hKne hdir
    exact lm8 hLne hc hLat.2.2 hcont h hKne hdir
  · intro hdist
    exact lm9 hLne hLat hc hdist

/-! ## Currying (Th20, Lm10) -/

theorem product_nonempty {J K : TarskiSet.{u}} (hJ : J ≠ (∅ : TarskiSet.{u}))
    (hK : K ≠ (∅ : TarskiSet.{u})) : ZFMISC_1.product J K ≠ (∅ : TarskiSet.{u}) := by
  intro he
  have hj' : ∃ j, j ∈ J := Classical.byContradiction fun hn =>
    hJ (TARSKI.extensionality fun z => ⟨fun hz => False.elim (hn ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
  have hk' : ∃ k, k ∈ K := Classical.byContradiction fun hn =>
    hK (TARSKI.extensionality fun z => ⟨fun hz => False.elim (hn ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
  obtain ⟨j, hj⟩ := hj'
  obtain ⟨k, hk⟩ := hk'
  exact not_mem_empty _ (he ▸ (ZFMISC_1.th87).mpr ⟨hj, hk⟩)

/-- The curried function is a double-indexed set. -/
theorem curry_isDoubleIndexed {J K D F : TarskiSet.{u}}
    (hJ : J ≠ (∅ : TarskiSet.{u})) (hK : K ≠ (∅ : TarskiSet.{u}))
    (hD : D ≠ (∅ : TarskiSet.{u}))
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product J K) D) :
    isDoubleIndexedSet J D (FUNCOP_1.mapsTo J K) (FUNCT_5.curry F) := by
  have hdom : RELAT_1.dom F = ZFMISC_1.product J K := FUNCT_2.functionOf_dom_eq hF hD
  have hpne := product_nonempty hJ hK
  have hdomc : RELAT_1.dom (FUNCT_5.curry F) = J := (FUNCT_5.th24 hpne hdom).1
  refine ⟨⟨FUNCT_5.curry_isFunction F, hdomc⟩, fun j hj => ?_⟩
  rw [FUNCOP_1.th7 hj, FUNCOP_1.th7 hj]
  obtain ⟨g, hg, heq, hgdom, hgrng, _⟩ := FUNCT_5.th29 hF.1.1 hpne hdom hj
  rw [heq]
  have hrngD : RELAT_1.rng g ⊆ D := fun y hy => by
    obtain ⟨z, hz⟩ := (RELAT_1.rng_iff _ y).mp (hgrng y hy)
    exact ((ZFMISC_1.th87).mp (hF.1.2 _ hz)).2
  have := FUNCT_2.th2 hg hrngD
  rwa [hgdom] at this

/-- WAYBEL_5:Th20. -/
theorem th20 {J K D F j k : TarskiSet.{u}}
    (hJ : J ≠ (∅ : TarskiSet.{u})) (hK : K ≠ (∅ : TarskiSet.{u}))
    (hD : D ≠ (∅ : TarskiSet.{u}))
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product J K) D)
    (hj : j ∈ J) (hk : k ∈ K) :
    RELAT_1.dom (FUNCT_5.curry F) = J ∧
      RELAT_1.dom (FUNCT_1.apply (FUNCT_5.curry F) j) = K ∧
      FUNCT_1.apply F (TARSKI.pair j k) =
        FUNCT_1.apply (FUNCT_1.apply (FUNCT_5.curry F) j) k := by
  have hdom : RELAT_1.dom F = ZFMISC_1.product J K := FUNCT_2.functionOf_dom_eq hF hD
  have hpne := product_nonempty hJ hK
  obtain ⟨g, hg, heq, hgdom, _, hval⟩ := FUNCT_5.th29 hF.1.1 hpne hdom hj
  refine ⟨(FUNCT_5.th24 hpne hdom).1, ?_, ?_⟩
  · rw [heq]; exact hgdom
  · rw [heq]; exact (hval k hk).symm

/-! ## Complete distributivity (Def3, Th24) -/

/-- WAYBEL_5:Def3. -/
def isCompletelyDistributive (L : ORDERS_2.RelStr.{u}) : Prop :=
  LATTICE3.isCompletePoset L ∧
    ∀ J K F, J ≠ (∅ : TarskiSet.{u}) →
      isDoubleIndexedSet J L.carrier K F →
      (∀ j, j ∈ J → FUNCT_1.apply K j ≠ (∅ : TarskiSet.{u})) →
      YELLOW_0.inf (RELAT_1.rng (Sups F L)) L =
        YELLOW_0.sup (RELAT_1.rng (Infs (FUNCT_6.Frege F) L)) L

/-- WAYBEL_5:Th24, Corollary 2.5. -/
theorem th24 {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLat : WAYBEL_0.isLATTICE L) (hcd : isCompletelyDistributive L) :
    WAYBEL_3.isContinuous L :=
  lm9 hLne hLat hcd.1 fun J K F hJ h hKne _ => hcd.2 J K F hJ h hKne

/-- The set of meets x ∧ y for y in X. -/
noncomputable def meetSet (L : ORDERS_2.RelStr.{u}) (x X : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun z => ∃ y, y ∈ X ∧ z = LATTICE3.posetMeet L x y)

/-- WAYBEL_5:Th25. -/
theorem th25 {L : ORDERS_2.RelStr.{u}}
    (_ha : ORDERS_2.isAntisymmetric L) (ht : ORDERS_2.isTransitive L)
    (hI : LATTICE3.withInfima L)
    {x X Y : TarskiSet.{u}} (hx : x ∈ L.carrier)
    (hX : X ⊆ L.carrier) (_hY : Y ⊆ L.carrier)
    (hsX : YELLOW_0.exSupOf X L) (hsY : YELLOW_0.exSupOf Y L)
    (hYeq : Y = meetSet L x X) :
    ORDERS_2.le L (YELLOW_0.sup Y L) (LATTICE3.posetMeet L x (YELLOW_0.sup X L)) := by
  have hsupY := (YELLOW_0.def9 hsY).1
  apply (YELLOW_0.def9 hsY).2.2.1 _ (WAYBEL_0.posetMeet_spec hI hx (YELLOW_0.def9 hsX).1).1
  intro y hyL hyY
  have hyY' : y ∈ meetSet L x X := hYeq ▸ hyY
  obtain ⟨_, z, hzX, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hyY'
  have hzL := hX z hzX
  have hm := WAYBEL_0.posetMeet_spec hI hx hzL
  have hzsup : ORDERS_2.le L z (YELLOW_0.sup X L) := (YELLOW_0.def9 hsX).2.1 z hzL hzX
  have h1 : ORDERS_2.le L (LATTICE3.posetMeet L x z) (YELLOW_0.sup X L) :=
    ht _ _ _ hm.1 hzL (YELLOW_0.def9 hsX).1 hm.2.2.1 hzsup
  have hmeet := WAYBEL_0.posetMeet_spec hI hx (YELLOW_0.def9 hsX).1
  have _ := _ha
  exact hmeet.2.2.2 _ hm.1 hm.2.1 h1


/-! ## Theorem 2.3 (1) iff (2') and (1) iff (3) (Lm10–Lm14, Th22) -/

private noncomputable def mkFun (D : TarskiSet.{u}) (v : TarskiSet.{u} → TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda D v)

private theorem mkFun_spec (D : TarskiSet.{u}) (v : TarskiSet.{u} → TarskiSet.{u}) :
    FUNCT_1.isFunction (mkFun D v) ∧ RELAT_1.dom (mkFun D v) = D ∧
      ∀ x, x ∈ D → FUNCT_1.apply (mkFun D v) x = v x :=
  Classical.choose_spec (FUNCT_1.sch_Lambda D v)

private theorem mkFun_isFunctionOf {D Y : TarskiSet.{u}} {v : TarskiSet.{u} → TarskiSet.{u}}
    (hv : ∀ x, x ∈ D → v x ∈ Y) :
    FUNCT_2.isFunctionOf (mkFun D v) D Y := by
  obtain ⟨hf, hdom, happ⟩ := mkFun_spec D v
  have hrng : RELAT_1.rng (mkFun D v) ⊆ Y := by
    intro y hy
    obtain ⟨x, hxdom, hyx⟩ := (FUNCT_1.def3 hf.2).mp hy
    have hxD : x ∈ D := hdom ▸ hxdom
    rw [hyx, happ x hxD]
    exact hv x hxD
  have := FUNCT_2.th2 hf hrng
  rwa [hdom] at this

private theorem rng_sub_codomain {f X Y : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X Y) :
    RELAT_1.rng f ⊆ Y := fun y hy => by
  obtain ⟨x, hx⟩ := (RELAT_1.rng_iff f y).mp hy
  exact ((ZFMISC_1.th87).mp (hf.1.2 _ hx)).2

/-- WAYBEL_5:Lm10. -/
theorem lm10 {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLat : WAYBEL_0.isLATTICE L) (hc : LATTICE3.isCompletePoset L)
    (h : ∀ J K F, J ≠ (∅ : TarskiSet.{u}) → K ≠ (∅ : TarskiSet.{u}) →
      FUNCT_2.isFunctionOf F (ZFMISC_1.product J K) L.carrier →
      (∀ j, j ∈ J → WAYBEL_0.isDirected L (RELAT_1.rng (FUNCT_1.apply (FUNCT_5.curry F) j))) →
      YELLOW_0.inf (RELAT_1.rng (Sups (FUNCT_5.curry F) L)) L =
        YELLOW_0.sup (RELAT_1.rng (Infs (FUNCT_6.Frege (FUNCT_5.curry F)) L)) L) :
    WAYBEL_3.isContinuous L := by
  have hP : ORDERS_2.isPoset L := hLat.2.2
  have hLne' : L.carrier ≠ (∅ : TarskiSet.{u}) := hLne
  have hlb := complete_lowerBounded hc
  have hbotM : YELLOW_0.Bottom L ∈ L.carrier :=
    (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 (∅ : TarskiSet.{u})).1).1
  have hbotLE : ∀ z, z ∈ L.carrier → ORDERS_2.le L (YELLOW_0.Bottom L) z :=
    fun z hz => YELLOW_0.th44 hlb hP.2.2 hz
  apply lm9 hLne hLat hc
  intro J K F hJ hF hKne hdir
  have hdomsF_dom : RELAT_1.dom (FUNCT_6.doms F) = J := by
    rw [FUNCT_6.th59 (doubleIndexed_dom hF).1 (doubleIndexed_fy hF), (doubleIndexed_dom hF).2]
  have hdomsF_val : ∀ j, j ∈ J → FUNCT_1.apply (FUNCT_6.doms F) j = FUNCT_1.apply K j := by
    intro j hj
    have hjdom : j ∈ RELAT_1.dom F := (doubleIndexed_dom hF).2 ▸ hj
    rw [doms_apply_dom (doubleIndexed_dom hF).1 (doubleIndexed_fy hF) hjdom]
    exact FUNCT_2.functionOf_dom_eq (th6 hF hj) hLne'
  let K' := TARSKI.union (RELAT_1.rng (FUNCT_6.doms F))
  have hKsubK' : ∀ j, j ∈ J → FUNCT_1.apply K j ⊆ K' := by
    intro j hj k hk
    apply (TARSKI.def4 _ k).mpr
    refine ⟨FUNCT_1.apply K j, hk, ?_⟩
    rw [← hdomsF_val j hj]
    exact (FUNCT_1.def3 (FUNCT_6.doms_isFunction F).2).mpr ⟨j, hdomsF_dom ▸ hj, rfl⟩
  have hK'ne : K' ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨j0, hj0⟩ := XBOOLE_0.th7 hJ
    obtain ⟨k0, hk0⟩ := XBOOLE_0.th7 (hKne j0 hj0)
    intro he
    exact not_mem_empty k0 (he ▸ hKsubK' j0 hj0 k0 hk0)
  let G := mkFun (ZFMISC_1.product J K') (fun p =>
    open Classical in
    if hjk : XTUPLE_0.fst p ∈ J ∧ XTUPLE_0.snd p ∈ FUNCT_1.apply K (XTUPLE_0.fst p) then
      FUNCT_1.apply (FUNCT_1.apply F (XTUPLE_0.fst p)) (XTUPLE_0.snd p)
    else YELLOW_0.Bottom L)
  have hGfun : FUNCT_2.isFunctionOf G (ZFMISC_1.product J K') L.carrier := by
    apply mkFun_isFunctionOf
    intro p _
    split
    · rename_i hjk
      exact apply_mem_of_functionOf (th6 hF hjk.1) hLne' hjk.2
    · exact hbotM
  have hGval : ∀ j k, j ∈ J → k ∈ K' →
      FUNCT_1.apply (FUNCT_1.apply (FUNCT_5.curry G) j) k =
        open Classical in
        if k ∈ FUNCT_1.apply K j then FUNCT_1.apply (FUNCT_1.apply F j) k else YELLOW_0.Bottom L := by
    intro j k hj hk
    rw [← (th20 hJ hK'ne hLne' hGfun hj hk).2.2]
    have hp : TARSKI.pair j k ∈ ZFMISC_1.product J K' := (ZFMISC_1.th87).mpr ⟨hj, hk⟩
    rw [(mkFun_spec _ _).2.2 _ hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    by_cases hkj : k ∈ FUNCT_1.apply K j
    · rw [dite_eq_left ⟨hj, hkj⟩, ite_eq_left hkj]
    · rw [dite_eq_right (fun hc => hkj hc.2), ite_eq_right hkj]
  have hcG_di := curry_isDoubleIndexed hJ hK'ne hLne' hGfun
  have hrng_sub : ∀ j, j ∈ J →
      RELAT_1.rng (FUNCT_1.apply F j) ⊆ RELAT_1.rng (FUNCT_1.apply (FUNCT_5.curry G) j) := by
    intro j hj y hy
    have hFj := th6 hF hj
    obtain ⟨k, hkdom, rfl⟩ := (FUNCT_1.def3 hFj.1.1.2).mp hy
    have hkKj : k ∈ FUNCT_1.apply K j := (FUNCT_2.functionOf_dom_eq hFj hLne') ▸ hkdom
    have hkK' := hKsubK' j hj k hkKj
    have hcGj := th6 hcG_di hj
    apply (FUNCT_1.def3 hcGj.1.1.2).mpr
    refine ⟨k, (th20 hJ hK'ne hLne' hGfun hj hkK').2.1 ▸ hkK', ?_⟩
    rw [hGval j k hj hkK', ite_eq_left hkKj]
  have hrng_cases : ∀ j, j ∈ J → ∀ y,
      y ∈ RELAT_1.rng (FUNCT_1.apply (FUNCT_5.curry G) j) →
        y ∈ RELAT_1.rng (FUNCT_1.apply F j) ∨ y = YELLOW_0.Bottom L := by
    intro j hj y hy
    have hcGj := th6 hcG_di hj
    obtain ⟨k, hkdom, rfl⟩ := (FUNCT_1.def3 hcGj.1.1.2).mp hy
    have hkK' : k ∈ K' := by
      have hdom := FUNCT_2.functionOf_dom_eq hcGj hLne'
      rw [FUNCOP_1.th7 hj] at hdom
      exact hdom ▸ hkdom
    rw [hGval j k hj hkK']
    by_cases hkj : k ∈ FUNCT_1.apply K j
    · rw [ite_eq_left hkj]
      left
      have hFj := th6 hF hj
      exact (FUNCT_1.def3 hFj.1.1.2).mpr ⟨k, (FUNCT_2.functionOf_dom_eq hFj hLne') ▸ hkj, rfl⟩
    · rw [ite_eq_right hkj]
      exact Or.inr rfl
  have hcG_dir : ∀ j, j ∈ J → WAYBEL_0.isDirected L (RELAT_1.rng (FUNCT_1.apply (FUNCT_5.curry G) j)) := by
    intro j hj x y hxL hyL hxR hyR
    have hFj := th6 hF hj
    have hFne : ∃ z, z ∈ RELAT_1.rng (FUNCT_1.apply F j) := by
      obtain ⟨k0, hk0⟩ := XBOOLE_0.th7 (hKne j hj)
      exact ⟨FUNCT_1.apply (FUNCT_1.apply F j) k0,
        (FUNCT_1.def3 hFj.1.1.2).mpr ⟨k0, (FUNCT_2.functionOf_dom_eq hFj hLne') ▸ hk0, rfl⟩⟩
    rcases hrng_cases j hj x hxR with hxF | rfl
    · rcases hrng_cases j hj y hyR with hyF | rfl
      · obtain ⟨z, hzL, hzF, hxz, hyz⟩ := hdir j hj x y hxL hyL hxF hyF
        exact ⟨z, hzL, hrng_sub j hj z hzF, hxz, hyz⟩
      · exact ⟨x, hxL, hxR, hP.1 x hxL, hbotLE x hxL⟩
    · rcases hrng_cases j hj y hyR with hyF | rfl
      · exact ⟨y, hyL, hyR, hbotLE y hyL, hP.1 y hyL⟩
      · obtain ⟨z, hzF⟩ := hFne
        have hzL : z ∈ L.carrier := rng_sub_codomain hFj z hzF
        exact ⟨z, hzL, hrng_sub j hj z hzF, hbotLE z hzL, hbotLE z hzL⟩
  have hSups_eq : Sups (FUNCT_5.curry G) L = Sups F L := by
    apply th11 ((doubleIndexed_dom hcG_di).2.trans (doubleIndexed_dom hF).2.symm)
    intro j hj
    have hjJ : j ∈ J := (doubleIndexed_dom hcG_di).2 ▸ hj
    have hsub1 := hrng_sub j hjJ
    have hex1 := (YELLOW_0.th17 hc hP.2.2 (RELAT_1.rng (FUNCT_1.apply F j))).1
    have hex2 := (YELLOW_0.th17 hc hP.2.2 (RELAT_1.rng (FUNCT_1.apply (FUNCT_5.curry G) j))).1
    have hs1 := YELLOW_0.def9 hex1
    have hs2 := YELLOW_0.def9 hex2
    apply hP.2.2 _ _ hs2.1 hs1.1
    · apply hs2.2.2.1 _ hs1.1
      intro y hyL hyR
      rcases hrng_cases j hjJ y hyR with hyF | rfl
      · exact hs1.2.1 y hyL hyF
      · exact hbotLE _ hs1.1
    · exact YELLOW_0.th34 hsub1 hex1 hex2
  have hmain := h J K' G hJ hK'ne hGfun hcG_dir
  rw [hSups_eq] at hmain
  rw [hmain]
  have hInf_sub : RELAT_1.rng (Infs (FUNCT_6.Frege F) L) ⊆
      RELAT_1.rng (Infs (FUNCT_6.Frege (FUNCT_5.curry G)) L) := by
    intro y hy
    obtain ⟨f, hfdom, rfl⟩ := th13.2.mp hy
    have hfp : f ∈ CARD_3.product (FUNCT_6.doms F) := (FUNCT_6.def7 F).1 ▸ hfdom
    obtain ⟨g0, hff0, hfg0, hfdom_eq0, _⟩ := (CARD_3.def5 (FUNCT_6.doms_isFunction _) f).mp hfp
    have hff : FUNCT_1.isFunction f := hfg0 ▸ hff0
    have hfdom_eq : RELAT_1.dom f = RELAT_1.dom (FUNCT_6.doms _) := hfg0 ▸ hfdom_eq0
    have hfdomcG : f ∈ RELAT_1.dom (FUNCT_6.Frege (FUNCT_5.curry G)) := by
      rw [(FUNCT_6.def7 _).1]
      apply (CARD_3.def5 (FUNCT_6.doms_isFunction _) _).mpr
      refine ⟨_, hff, rfl, ?_, ?_⟩
      · rw [FUNCT_6.th59 (doubleIndexed_dom hcG_di).1 (doubleIndexed_fy hcG_di),
            (doubleIndexed_dom hcG_di).2, hfdom_eq,
            FUNCT_6.th59 (doubleIndexed_dom hF).1 (doubleIndexed_fy hF),
            (doubleIndexed_dom hF).2]
      · intro j hj
        have hjJ : j ∈ J := by
          rwa [FUNCT_6.th59 (doubleIndexed_dom hcG_di).1 (doubleIndexed_fy hcG_di),
               (doubleIndexed_dom hcG_di).2] at hj
        have hdom_cGj : FUNCT_1.apply (FUNCT_6.doms (FUNCT_5.curry G)) j = K' := by
          rw [doms_apply_dom (doubleIndexed_dom hcG_di).1 (doubleIndexed_fy hcG_di)
            ((doubleIndexed_dom hcG_di).2 ▸ hjJ)]
          have hcGj := th6 hcG_di hjJ
          have hd := FUNCT_2.functionOf_dom_eq hcGj hLne'
          rwa [FUNCOP_1.th7 hjJ] at hd
        rw [hdom_cGj]
        exact hKsubK' j hjJ _ (lm6 hLne' hF hff hfdom hjJ)
    have hfeq : FUNCT_1.apply (FUNCT_6.Frege (FUNCT_5.curry G)) f =
        FUNCT_1.apply (FUNCT_6.Frege F) f := by
      have h1 := th10 hcG_di hff hfdomcG
      have h2 := th10 hF hff hfdom
      apply FUNCT_1.th2 h1.1.1 h2.1.1
      · rw [FUNCT_2.functionOf_dom_eq h1 hLne', FUNCT_2.functionOf_dom_eq h2 hLne']
      · intro j hj
        have hjJ : j ∈ J := (FUNCT_2.functionOf_dom_eq h1 hLne') ▸ hj
        rw [(lm5 hcG_di hff hfdomcG hjJ).1, (lm5 hF hff hfdom hjJ).1]
        have hfjK := lm6 hLne' hF hff hfdom hjJ
        rw [hGval j _ hjJ (hKsubK' j hjJ _ hfjK), ite_eq_left hfjK]
    exact th13.2.mpr ⟨f, hfdomcG, by rw [hfeq]⟩
  have hexF := (YELLOW_0.th17 hc hP.2.2 (RELAT_1.rng (Infs (FUNCT_6.Frege F) L))).1
  have hexG := (YELLOW_0.th17 hc hP.2.2 (RELAT_1.rng (Infs (FUNCT_6.Frege (FUNCT_5.curry G)) L))).1
  have hsF := YELLOW_0.def9 hexF
  have hsG := YELLOW_0.def9 hexG
  apply hP.2.2 _ _ hsG.1 hsF.1
  · apply hsG.2.2.1 _ hsF.1
    intro y hyL hyR
    obtain ⟨f, hfdom, rfl⟩ := th13.2.mp hyR
    have hfp : f ∈ CARD_3.product (FUNCT_6.doms (FUNCT_5.curry G)) := (FUNCT_6.def7 _).1 ▸ hfdom
    obtain ⟨g0, hff0, hfg0, hfdom_eq0, _⟩ := (CARD_3.def5 (FUNCT_6.doms_isFunction _) f).mp hfp
    have hff : FUNCT_1.isFunction f := hfg0 ▸ hff0
    have hfdom_eq : RELAT_1.dom f = RELAT_1.dom (FUNCT_6.doms _) := hfg0 ▸ hfdom_eq0
    by_cases hall : ∀ j, j ∈ J → FUNCT_1.apply f j ∈ FUNCT_1.apply K j
    · have hfdomF : f ∈ RELAT_1.dom (FUNCT_6.Frege F) := by
        rw [(FUNCT_6.def7 _).1]
        apply (CARD_3.def5 (FUNCT_6.doms_isFunction _) _).mpr
        refine ⟨_, hff, rfl, ?_, ?_⟩
        · rw [FUNCT_6.th59 (doubleIndexed_dom hF).1 (doubleIndexed_fy hF),
              (doubleIndexed_dom hF).2, hfdom_eq,
              FUNCT_6.th59 (doubleIndexed_dom hcG_di).1 (doubleIndexed_fy hcG_di),
              (doubleIndexed_dom hcG_di).2]
        · intro j hj
          have hjJ : j ∈ J := by
            rwa [FUNCT_6.th59 (doubleIndexed_dom hF).1 (doubleIndexed_fy hF),
                 (doubleIndexed_dom hF).2] at hj
          rw [hdomsF_val j hjJ]
          exact hall j hjJ
      have hfeq : FUNCT_1.apply (FUNCT_6.Frege (FUNCT_5.curry G)) f =
          FUNCT_1.apply (FUNCT_6.Frege F) f := by
        have h1 := th10 hcG_di hff hfdom
        have h2 := th10 hF hff hfdomF
        apply FUNCT_1.th2 h1.1.1 h2.1.1
        · rw [FUNCT_2.functionOf_dom_eq h1 hLne', FUNCT_2.functionOf_dom_eq h2 hLne']
        · intro j hj
          have hjJ : j ∈ J := (FUNCT_2.functionOf_dom_eq h1 hLne') ▸ hj
          rw [(lm5 hcG_di hff hfdom hjJ).1, (lm5 hF hff hfdomF hjJ).1]
          have hfjK := hall j hjJ
          rw [hGval j _ hjJ (hKsubK' j hjJ _ hfjK), ite_eq_left hfjK]
      rw [hfeq]
      exact hsF.2.1 _ (hfeq ▸ hyL) (th13.2.mpr ⟨f, hfdomF, rfl⟩)
    · have hexj : ∃ j, j ∈ J ∧ FUNCT_1.apply f j ∉ FUNCT_1.apply K j :=
        Classical.byContradiction fun hne => hall fun j hj =>
          Classical.byContradiction fun hnk => hne ⟨j, hj, hnk⟩
      obtain ⟨j, hjJ, hnj⟩ := hexj
      have hfjK' : FUNCT_1.apply f j ∈ K' := by
        have := lm6 hLne' hcG_di hff hfdom hjJ
        rwa [FUNCOP_1.th7 hjJ] at this
      have hbot_in : YELLOW_0.Bottom L ∈ RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege (FUNCT_5.curry G)) f) := by
        have h1 := th10 hcG_di hff hfdom
        apply (FUNCT_1.def3 h1.1.1.2).mpr
        refine ⟨j, (FUNCT_2.functionOf_dom_eq h1 hLne') ▸ hjJ, ?_⟩
        rw [(lm5 hcG_di hff hfdom hjJ).1, hGval j _ hjJ hfjK', ite_eq_right hnj]
      have hinf_le_bot : ORDERS_2.le L
          (YELLOW_0.inf (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege (FUNCT_5.curry G)) f)) L)
          (YELLOW_0.Bottom L) :=
        (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 _).2).2.1 _ hbotM hbot_in
      exact hP.2.1 _ _ _ hyL hbotM hsF.1 hinf_le_bot (hbotLE _ hsF.1)
  · exact YELLOW_0.th34 hInf_sub hexF hexG

/-- WAYBEL_5 Theorem 2.3 (1) iff (2'). -/
theorem thm23_1_iff_2' {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLat : WAYBEL_0.isLATTICE L) (hc : LATTICE3.isCompletePoset L) :
    WAYBEL_3.isContinuous L ↔
      ∀ J K F, J ≠ (∅ : TarskiSet.{u}) → K ≠ (∅ : TarskiSet.{u}) →
        FUNCT_2.isFunctionOf F (ZFMISC_1.product J K) L.carrier →
        (∀ j, j ∈ J → WAYBEL_0.isDirected L (RELAT_1.rng (FUNCT_1.apply (FUNCT_5.curry F) j))) →
        YELLOW_0.inf (RELAT_1.rng (Sups (FUNCT_5.curry F) L)) L =
          YELLOW_0.sup (RELAT_1.rng (Infs (FUNCT_6.Frege (FUNCT_5.curry F)) L)) L := by
  have hLne' : L.carrier ≠ (∅ : TarskiSet.{u}) := hLne
  constructor
  · intro hcont J K F hJ hK hF hdir
    exact lm8 hLne hc hLat.2.2 hcont (curry_isDoubleIndexed hJ hK hLne' hF)
      (fun j hj => by rw [FUNCOP_1.th7 hj]; exact hK) hdir
  · exact lm10 hLne hLat hc

/-- WAYBEL_5:Lm11. -/
theorem lm11 {J K f j : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs J (FINSUB_1.Fin K)) (hj : j ∈ J) :
    FUNCT_1.apply f j ⊆ K ∧ FINSET_1.isFinite (FUNCT_1.apply f j) := by
  obtain ⟨g, hgf, rfl, hgdom, hgrng⟩ := (FUNCT_2.def2 J (FINSUB_1.Fin K) f).mp hf
  have hmem : FUNCT_1.apply f j ∈ FINSUB_1.Fin K :=
    hgrng _ ((FUNCT_1.def3 hgf.2).mpr ⟨j, hgdom ▸ hj, rfl⟩)
  exact (FINSUB_1.def5 K _).mp hmem

/-- WAYBEL_5:Lm12. -/
theorem lm12 {J K D F f G j : TarskiSet.{u}}
    (hJ : J ≠ (∅ : TarskiSet.{u})) (hK : K ≠ (∅ : TarskiSet.{u}))
    (hD : D ≠ (∅ : TarskiSet.{u}))
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product J K) D)
    (hf : f ∈ FUNCT_2.Funcs J (FINSUB_1.Fin K))
    (hG : isDoubleIndexedSet J D f G)
    (hGF : ∀ j' x, j' ∈ J → x ∈ FUNCT_1.apply f j' →
      FUNCT_1.apply (FUNCT_1.apply G j') x = FUNCT_1.apply F (TARSKI.pair j' x))
    (hj : j ∈ J) :
    RELAT_1.rng (FUNCT_1.apply G j) ⊆ RELAT_1.rng (FUNCT_1.apply (FUNCT_5.curry F) j) ∧
      FINSET_1.isFinite (RELAT_1.rng (FUNCT_1.apply G j)) := by
  have hfj := lm11 hf hj
  have hGj := th6 hG hj
  have hcF := curry_isDoubleIndexed hJ hK hD hF
  have hcFj := th6 hcF hj
  constructor
  · intro y hy
    obtain ⟨k, hkdom, rfl⟩ := (FUNCT_1.def3 hGj.1.1.2).mp hy
    have hkfj : k ∈ FUNCT_1.apply f j := (FUNCT_2.functionOf_dom_eq hGj hD) ▸ hkdom
    have hkK : k ∈ K := hfj.1 k hkfj
    apply (FUNCT_1.def3 hcFj.1.1.2).mpr
    refine ⟨k, (th20 hJ hK hD hF hj hkK).2.1 ▸ hkK, ?_⟩
    rw [← (th20 hJ hK hD hF hj hkK).2.2, hGF j k hj hkfj]
  · have hdom : RELAT_1.dom (FUNCT_1.apply G j) = FUNCT_1.apply f j :=
      FUNCT_2.functionOf_dom_eq hGj hD
    exact FINSET_1.th8 hGj.1.1 (hdom ▸ hfj.2)

/-- The set X in Theorem 2.3 (3) and Th22 / Lm13 / Lm14. -/
noncomputable def finSupSet (L : ORDERS_2.RelStr.{u}) (J K F : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun a =>
    ∃ f, (∀ j, j ∈ J → FUNCT_1.apply f j ≠ (∅ : TarskiSet.{u})) ∧
      f ∈ FUNCT_2.Funcs J (FINSUB_1.Fin K) ∧
      ∃ G, isDoubleIndexedSet J L.carrier f G ∧
        (∀ j x, j ∈ J → x ∈ FUNCT_1.apply f j →
          FUNCT_1.apply (FUNCT_1.apply G j) x = FUNCT_1.apply F (TARSKI.pair j x)) ∧
        a = YELLOW_0.inf (RELAT_1.rng (Sups G L)) L)

/-- WAYBEL_5:Th22. -/
theorem th22 {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hc : LATTICE3.isCompletePoset L)
    {J K F : TarskiSet.{u}}
    (hJ : J ≠ (∅ : TarskiSet.{u})) (hK : K ≠ (∅ : TarskiSet.{u}))
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product J K) L.carrier) :
    ORDERS_2.le L (YELLOW_0.sup (finSupSet L J K F) L)
      (YELLOW_0.inf (RELAT_1.rng (Sups (FUNCT_5.curry F) L)) L) := by
  have hLne' : L.carrier ≠ (∅ : TarskiSet.{u}) := hLne
  have hcF := curry_isDoubleIndexed hJ hK hLne' hF
  have hexX := (YELLOW_0.th17 hc hP.2.2 (finSupSet L J K F)).1
  have hexI := (YELLOW_0.th17 hc hP.2.2 (RELAT_1.rng (Sups (FUNCT_5.curry F) L))).2
  have hinfM := (YELLOW_0.def10 hexI).1
  apply (YELLOW_0.def9 hexX).2.2.1 _ hinfM
  intro a haL haX
  obtain ⟨_, f, _, hf, G, hG, hGF, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp haX
  apply (YELLOW_0.def10 hexI).2.2.1 _ haL
  intro b hbL hbR
  obtain ⟨j, hjdom, rfl⟩ := th13.1.mp hbR
  have hjJ : j ∈ J := (doubleIndexed_dom hcF).2 ▸ hjdom
  have hlm := lm12 hJ hK hLne' hF hf hG hGF hjJ
  have h1 : ORDERS_2.le L (YELLOW_0.inf (RELAT_1.rng (Sups G L)) L)
      (YELLOW_0.sup (RELAT_1.rng (FUNCT_1.apply G j)) L) :=
    (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 _).2).2.1 _
      (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 _).1).1
      (th13.1.mpr ⟨j, (doubleIndexed_dom hG).2 ▸ hjJ, rfl⟩)
  have h2 : ORDERS_2.le L (YELLOW_0.sup (RELAT_1.rng (FUNCT_1.apply G j)) L)
      (YELLOW_0.sup (RELAT_1.rng (FUNCT_1.apply (FUNCT_5.curry F) j)) L) :=
    YELLOW_0.th34 hlm.1 (YELLOW_0.th17 hc hP.2.2 _).1 (YELLOW_0.th17 hc hP.2.2 _).1
  exact hP.2.1 _ _ _ haL (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 _).1).1 hbL h1 h2

private theorem singleton_isFinite (x : TarskiSet.{u}) : FINSET_1.isFinite (TARSKI.singleton x) :=
  FINSET_1.singleton_isFinite x

private theorem image_mono {R A B : TarskiSet.{u}} (hAB : A ⊆ B) :
    RELAT_1.image R A ⊆ RELAT_1.image R B := by
  intro y hy
  obtain ⟨x, hxR, hxA⟩ := (RELAT_1.def13 R A y).mp hy
  exact (RELAT_1.def13 R B y).mpr ⟨x, hxR, hAB x hxA⟩

private theorem image_sub_rng (R A : TarskiSet.{u}) : RELAT_1.image R A ⊆ RELAT_1.rng R := by
  intro y hy
  obtain ⟨x, hxR, _⟩ := (RELAT_1.def13 R A y).mp hy
  exact (RELAT_1.rng_iff R y).mpr ⟨x, hxR⟩

/-- WAYBEL_5:Lm13. -/
theorem lm13 {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLat : WAYBEL_0.isLATTICE L) (hc : LATTICE3.isCompletePoset L)
    (hcont : WAYBEL_3.isContinuous L)
    {J K F : TarskiSet.{u}}
    (hJ : J ≠ (∅ : TarskiSet.{u})) (hK : K ≠ (∅ : TarskiSet.{u}))
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product J K) L.carrier) :
    YELLOW_0.inf (RELAT_1.rng (Sups (FUNCT_5.curry F) L)) L =
      YELLOW_0.sup (finSupSet L J K F) L := by
  have hP : ORDERS_2.isPoset L := hLat.2.2
  have hLne' : L.carrier ≠ (∅ : TarskiSet.{u}) := hLne
  have hcF := curry_isDoubleIndexed hJ hK hLne' hF
  have hge := th22 hLne hP hc hJ hK hF
  let FIK := AXIOMS.sep (FINSUB_1.Fin K) (fun A => A ≠ (∅ : TarskiSet.{u}))
  have hFIKne : FIK ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨k0, hk0⟩ := XBOOLE_0.th7 hK
    intro he
    have hmem : TARSKI.singleton k0 ∈ FIK := by
      apply (AXIOMS.sep_iff _ _ _).mpr
      refine ⟨(FINSUB_1.def5 K _).mpr ⟨fun z hz => ((TARSKI.def1 k0 z).mp hz) ▸ hk0,
        singleton_isFinite k0⟩, ?_⟩
      intro hs
      exact not_mem_empty k0 (hs ▸ (TARSKI.def1 k0 k0).mpr rfl)
    exact not_mem_empty _ (he ▸ hmem)
  let H := mkFun (ZFMISC_1.product J FIK) (fun p =>
    YELLOW_0.sup (RELAT_1.image (FUNCT_1.apply (FUNCT_5.curry F) (XTUPLE_0.fst p))
      (XTUPLE_0.snd p)) L)
  have hHfun : FUNCT_2.isFunctionOf H (ZFMISC_1.product J FIK) L.carrier := by
    apply mkFun_isFunctionOf
    intro p _
    exact (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 _).1).1
  have hHval : ∀ j A, j ∈ J → A ∈ FIK →
      FUNCT_1.apply (FUNCT_1.apply (FUNCT_5.curry H) j) A =
        YELLOW_0.sup (RELAT_1.image (FUNCT_1.apply (FUNCT_5.curry F) j) A) L := by
    intro j A hj hA
    rw [← (th20 hJ hFIKne hLne' hHfun hj hA).2.2]
    rw [(mkFun_spec _ _).2.2 _ ((ZFMISC_1.th87).mpr ⟨hj, hA⟩), XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  have hcH := curry_isDoubleIndexed hJ hFIKne hLne' hHfun
  have hcH_dir : ∀ j, j ∈ J → WAYBEL_0.isDirected L (RELAT_1.rng (FUNCT_1.apply (FUNCT_5.curry H) j)) := by
    intro j hj x y _ _ hxR hyR
    have hcHj := th6 hcH hj
    have hdomH : RELAT_1.dom (FUNCT_1.apply (FUNCT_5.curry H) j) = FIK := by
      have hd := FUNCT_2.functionOf_dom_eq hcHj hLne'
      rwa [FUNCOP_1.th7 hj] at hd
    obtain ⟨A, hAdom, rfl⟩ := (FUNCT_1.def3 hcHj.1.1.2).mp hxR
    obtain ⟨B, hBdom, rfl⟩ := (FUNCT_1.def3 hcHj.1.1.2).mp hyR
    have hA : A ∈ FIK := hdomH ▸ hAdom
    have hB : B ∈ FIK := hdomH ▸ hBdom
    have hAfin := (FINSUB_1.def5 K A).mp ((AXIOMS.sep_iff _ _ _).mp hA).1
    have hBfin := (FINSUB_1.def5 K B).mp ((AXIOMS.sep_iff _ _ _).mp hB).1
    have hAB : A ∪ B ∈ FIK := by
      apply (AXIOMS.sep_iff _ _ _).mpr
      refine ⟨(FINSUB_1.def5 K _).mpr ⟨fun z hz => ((XBOOLE_0.def3 A B z).mp hz).elim (hAfin.1 z) (hBfin.1 z),
        FINSET_1.th2 hAfin.2 hBfin.2⟩, ?_⟩
      intro he
      obtain ⟨a0, ha0⟩ := XBOOLE_0.th7 ((AXIOMS.sep_iff _ _ _).mp hA).2
      exact not_mem_empty a0 (he ▸ (XBOOLE_0.def3 A B a0).mpr (Or.inl ha0))
    refine ⟨FUNCT_1.apply (FUNCT_1.apply (FUNCT_5.curry H) j) (A ∪ B),
      apply_mem_of_functionOf hcHj hLne' (by rw [FUNCOP_1.th7 hj]; exact hAB),
      (FUNCT_1.def3 hcHj.1.1.2).mpr ⟨A ∪ B, hdomH ▸ hAB, rfl⟩, ?_, ?_⟩
    · rw [hHval j A hj hA, hHval j (A ∪ B) hj hAB]
      exact YELLOW_0.th34 (image_mono (fun z hz => (XBOOLE_0.def3 A B z).mpr (Or.inl hz))) (YELLOW_0.th17 hc hP.2.2 _).1 (YELLOW_0.th17 hc hP.2.2 _).1
    · rw [hHval j B hj hB, hHval j (A ∪ B) hj hAB]
      exact YELLOW_0.th34 (image_mono (fun z hz => (XBOOLE_0.def3 A B z).mpr (Or.inr hz))) (YELLOW_0.th17 hc hP.2.2 _).1 (YELLOW_0.th17 hc hP.2.2 _).1
  have hSups_eq : Sups (FUNCT_5.curry F) L = Sups (FUNCT_5.curry H) L := by
    apply th11 ((doubleIndexed_dom hcF).2.trans (doubleIndexed_dom hcH).2.symm)
    intro j hj
    have hjJ : j ∈ J := (doubleIndexed_dom hcF).2 ▸ hj
    have hex1 := (YELLOW_0.th17 hc hP.2.2 (RELAT_1.rng (FUNCT_1.apply (FUNCT_5.curry F) j))).1
    have hex2 := (YELLOW_0.th17 hc hP.2.2 (RELAT_1.rng (FUNCT_1.apply (FUNCT_5.curry H) j))).1
    have hs1 := YELLOW_0.def9 hex1
    have hs2 := YELLOW_0.def9 hex2
    have hcFj := th6 hcF hjJ
    have hcHj := th6 hcH hjJ
    have hdomF : RELAT_1.dom (FUNCT_1.apply (FUNCT_5.curry F) j) = K := by
      have hd := FUNCT_2.functionOf_dom_eq hcFj hLne'; rwa [FUNCOP_1.th7 hjJ] at hd
    have hdomH : RELAT_1.dom (FUNCT_1.apply (FUNCT_5.curry H) j) = FIK := by
      have hd := FUNCT_2.functionOf_dom_eq hcHj hLne'; rwa [FUNCOP_1.th7 hjJ] at hd
    apply hP.2.2 _ _ hs1.1 hs2.1
    · apply hs1.2.2.1 _ hs2.1
      intro y hyL hyR
      obtain ⟨k, hkdom, rfl⟩ := (FUNCT_1.def3 hcFj.1.1.2).mp hyR
      have hkK : k ∈ K := hdomF ▸ hkdom
      have hsing : TARSKI.singleton k ∈ FIK := by
        apply (AXIOMS.sep_iff _ _ _).mpr
        refine ⟨(FINSUB_1.def5 K _).mpr ⟨fun z hz => ((TARSKI.def1 k z).mp hz) ▸ hkK,
          singleton_isFinite k⟩, ?_⟩
        intro hs; exact not_mem_empty k (hs ▸ (TARSKI.def1 k k).mpr rfl)
      have hval : FUNCT_1.apply (FUNCT_1.apply (FUNCT_5.curry H) j) (TARSKI.singleton k) =
          FUNCT_1.apply (FUNCT_1.apply (FUNCT_5.curry F) j) k := by
        rw [hHval j _ hjJ hsing]
        have himg : RELAT_1.image (FUNCT_1.apply (FUNCT_5.curry F) j) (TARSKI.singleton k) =
            TARSKI.singleton (FUNCT_1.apply (FUNCT_1.apply (FUNCT_5.curry F) j) k) := by
          apply TARSKI.extensionality; intro z; constructor
          · intro hz
            obtain ⟨w, hw1, hw2⟩ := (RELAT_1.def13 _ _ z).mp hz
            have hwk : w = k := (TARSKI.def1 k w).mp hw2
            subst hwk
            have hzeq := ((FUNCT_1.th1 hcFj.1.1.2).mp hw1).2
            exact (TARSKI.def1 _ z).mpr hzeq
          · intro hz
            have hzeq := (TARSKI.def1 _ z).mp hz
            subst hzeq
            exact (RELAT_1.def13 _ _ _).mpr
              ⟨k, (FUNCT_1.th1 hcFj.1.1.2).mpr ⟨hkdom, rfl⟩, (TARSKI.def1 k k).mpr rfl⟩
        rw [himg]
        exact (YELLOW_0.th39 hP.1 hP.2.2 hyL).1
      have hmemH : FUNCT_1.apply (FUNCT_1.apply (FUNCT_5.curry F) j) k ∈
          RELAT_1.rng (FUNCT_1.apply (FUNCT_5.curry H) j) := by
        rw [← hval]
        exact (FUNCT_1.def3 hcHj.1.1.2).mpr ⟨TARSKI.singleton k, hdomH ▸ hsing, rfl⟩
      exact hs2.2.1 _ hyL hmemH
    · apply hs2.2.2.1 _ hs1.1
      intro y _ hyR
      obtain ⟨A, hAdom, rfl⟩ := (FUNCT_1.def3 hcHj.1.1.2).mp hyR
      have hA : A ∈ FIK := hdomH ▸ hAdom
      rw [hHval j A hjJ hA]
      exact YELLOW_0.th34 (image_sub_rng _ A) (YELLOW_0.th17 hc hP.2.2 _).1 hex1
  have heqH := lm8 hLne hc hP hcont hcH
    (fun j hj => by rw [FUNCOP_1.th7 hj]; exact hFIKne) hcH_dir
  have hsubX : RELAT_1.rng (Infs (FUNCT_6.Frege (FUNCT_5.curry H)) L) ⊆ finSupSet L J K F := by
    intro a haR
    obtain ⟨f, hfdom, rfl⟩ := th13.2.mp haR
    have hfp : f ∈ CARD_3.product (FUNCT_6.doms (FUNCT_5.curry H)) := (FUNCT_6.def7 _).1 ▸ hfdom
    obtain ⟨g0, hff0, hfg0, hfdom_eq0, _⟩ := (CARD_3.def5 (FUNCT_6.doms_isFunction _) f).mp hfp
    have hff : FUNCT_1.isFunction f := hfg0 ▸ hff0
    have hfdom_eq : RELAT_1.dom f = RELAT_1.dom (FUNCT_6.doms _) := hfg0 ▸ hfdom_eq0
    have hdomf : RELAT_1.dom f = J := by
      rw [hfdom_eq, FUNCT_6.th59 (doubleIndexed_dom hcH).1 (doubleIndexed_fy hcH),
          (doubleIndexed_dom hcH).2]
    have hfjFIK : ∀ j, j ∈ J → FUNCT_1.apply f j ∈ FIK := by
      intro j hj
      have := lm6 hLne' hcH hff hfdom hj
      rwa [FUNCOP_1.th7 hj] at this
    have hfFuncs : f ∈ FUNCT_2.Funcs J (FINSUB_1.Fin K) := by
      apply (FUNCT_2.def2 J (FINSUB_1.Fin K) f).mpr
      refine ⟨f, hff, rfl, hdomf, fun y hy => ?_⟩
      obtain ⟨j, hjdom, rfl⟩ := (FUNCT_1.def3 hff.2).mp hy
      exact ((AXIOMS.sep_iff _ _ _).mp (hfjFIK j (hdomf ▸ hjdom))).1
    let G := mkFun J (fun j => mkFun (FUNCT_1.apply f j) (fun x =>
      FUNCT_1.apply (FUNCT_1.apply (FUNCT_5.curry F) j) x))
    have hGdi : isDoubleIndexedSet J L.carrier f G := by
      refine ⟨⟨(mkFun_spec _ _).1, (mkFun_spec _ _).2.1⟩, fun j hj => ?_⟩
      rw [(mkFun_spec _ _).2.2 j hj, FUNCOP_1.th7 hj]
      have hcFj := th6 hcF hj
      have hfjK : FUNCT_1.apply f j ⊆ K :=
        ((FINSUB_1.def5 K _).mp ((AXIOMS.sep_iff _ _ _).mp (hfjFIK j hj)).1).1
      apply mkFun_isFunctionOf
      intro x hx
      exact apply_mem_of_functionOf hcFj hLne' (by rw [FUNCOP_1.th7 hj]; exact hfjK x hx)
    have hGF : ∀ j x, j ∈ J → x ∈ FUNCT_1.apply f j →
        FUNCT_1.apply (FUNCT_1.apply G j) x = FUNCT_1.apply F (TARSKI.pair j x) := by
      intro j x hj hx
      rw [(mkFun_spec _ _).2.2 j hj, (mkFun_spec _ _).2.2 x hx]
      have hxK : x ∈ K := ((FINSUB_1.def5 K _).mp ((AXIOMS.sep_iff _ _ _).mp (hfjFIK j hj)).1).1 x hx
      exact (th20 hJ hK hLne' hF hj hxK).2.2.symm
    have hGj_rng : ∀ j, j ∈ J →
        RELAT_1.rng (FUNCT_1.apply G j) =
          RELAT_1.image (FUNCT_1.apply (FUNCT_5.curry F) j) (FUNCT_1.apply f j) := by
      intro j hj
      have hcFj := th6 hcF hj
      have hdomFj : RELAT_1.dom (FUNCT_1.apply (FUNCT_5.curry F) j) = K := by
        have hd := FUNCT_2.functionOf_dom_eq hcFj hLne'; rwa [FUNCOP_1.th7 hj] at hd
      have hfjK : FUNCT_1.apply f j ⊆ K :=
        ((FINSUB_1.def5 K _).mp ((AXIOMS.sep_iff _ _ _).mp (hfjFIK j hj)).1).1
      rw [(mkFun_spec _ _).2.2 j hj]
      apply TARSKI.extensionality; intro z; constructor
      · intro hz
        obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 (mkFun_spec _ _).1.2).mp hz
        have hxfj : x ∈ FUNCT_1.apply f j := by rwa [(mkFun_spec _ _).2.1] at hxdom
        rw [(mkFun_spec _ _).2.2 x hxfj]
        exact (RELAT_1.def13 _ _ _).mpr
          ⟨x, (FUNCT_1.th1 hcFj.1.1.2).mpr ⟨hdomFj ▸ hfjK x hxfj, rfl⟩, hxfj⟩
      · intro hz
        obtain ⟨x, hxrel, hxfj⟩ := (RELAT_1.def13 _ _ z).mp hz
        have hzeq := ((FUNCT_1.th1 hcFj.1.1.2).mp hxrel).2
        subst hzeq
        apply (FUNCT_1.def3 (mkFun_spec _ _).1.2).mpr
        exact ⟨x, (mkFun_spec _ _).2.1 ▸ hxfj, ((mkFun_spec _ _).2.2 x hxfj).symm⟩
    have hSupsG_eq : RELAT_1.rng (Sups G L) =
        RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege (FUNCT_5.curry H)) f) := by
      have h1 := th10 hcH hff hfdom
      apply TARSKI.extensionality; intro z; constructor
      · intro hz
        obtain ⟨j, hjdom, rfl⟩ := th13.1.mp hz
        have hjJ : j ∈ J := (doubleIndexed_dom hGdi).2 ▸ hjdom
        apply (FUNCT_1.def3 h1.1.1.2).mpr
        refine ⟨j, (FUNCT_2.functionOf_dom_eq h1 hLne') ▸ hjJ, ?_⟩
        rw [(lm5 hcH hff hfdom hjJ).1, hHval j _ hjJ (hfjFIK j hjJ), hGj_rng j hjJ]
      · intro hz
        obtain ⟨j, hjdom, rfl⟩ := (FUNCT_1.def3 h1.1.1.2).mp hz
        have hjJ : j ∈ J := (FUNCT_2.functionOf_dom_eq h1 hLne') ▸ hjdom
        apply th13.1.mpr
        refine ⟨j, (doubleIndexed_dom hGdi).2 ▸ hjJ, ?_⟩
        rw [(lm5 hcH hff hfdom hjJ).1, hHval j _ hjJ (hfjFIK j hjJ), hGj_rng j hjJ]
    apply (AXIOMS.sep_iff _ _ _).mpr
    refine ⟨(YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 _).2).1,
      f, fun j hj => ((AXIOMS.sep_iff _ _ _).mp (hfjFIK j hj)).2, hfFuncs,
      G, hGdi, hGF, by rw [hSupsG_eq]⟩
  have hle : ORDERS_2.le L (YELLOW_0.inf (RELAT_1.rng (Sups (FUNCT_5.curry F) L)) L)
      (YELLOW_0.sup (finSupSet L J K F) L) := by
    rw [hSups_eq, heqH]
    exact YELLOW_0.th34 hsubX (YELLOW_0.th17 hc hP.2.2 _).1 (YELLOW_0.th17 hc hP.2.2 _).1
  exact hP.2.2 _ _ (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 _).2).1
    (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 _).1).1 hle hge

/-- WAYBEL_5:Lm14. -/
theorem lm14 {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLat : WAYBEL_0.isLATTICE L) (hc : LATTICE3.isCompletePoset L)
    (h : ∀ J K F, J ≠ (∅ : TarskiSet.{u}) → K ≠ (∅ : TarskiSet.{u}) →
      FUNCT_2.isFunctionOf F (ZFMISC_1.product J K) L.carrier →
      YELLOW_0.inf (RELAT_1.rng (Sups (FUNCT_5.curry F) L)) L =
        YELLOW_0.sup (finSupSet L J K F) L) :
    WAYBEL_3.isContinuous L := by
  have hP : ORDERS_2.isPoset L := hLat.2.2
  have hLne' : L.carrier ≠ (∅ : TarskiSet.{u}) := hLne
  apply lm10 hLne hLat hc
  intro J K F hJ hK hF hdir
  have hcF := curry_isDoubleIndexed hJ hK hLne' hF
  have hge := th16 hLne hc hP hcF
  have hle : ORDERS_2.le L (YELLOW_0.inf (RELAT_1.rng (Sups (FUNCT_5.curry F) L)) L)
      (YELLOW_0.sup (RELAT_1.rng (Infs (FUNCT_6.Frege (FUNCT_5.curry F)) L)) L) := by
    rw [h J K F hJ hK hF]
    have hexX := (YELLOW_0.th17 hc hP.2.2 (finSupSet L J K F)).1
    have hexS := (YELLOW_0.th17 hc hP.2.2 (RELAT_1.rng (Infs (FUNCT_6.Frege (FUNCT_5.curry F)) L))).1
    apply (YELLOW_0.def9 hexX).2.2.1 _ (YELLOW_0.def9 hexS).1
    intro a haL haX
    obtain ⟨_, f, _, hf, G, hG, hGF, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp haX
    have hpick : ∀ j, j ∈ J → ∃ k, k ∈ K ∧
        ORDERS_2.le L (YELLOW_0.sup (RELAT_1.rng (FUNCT_1.apply G j)) L)
          (FUNCT_1.apply (FUNCT_1.apply (FUNCT_5.curry F) j) k) := by
      intro j hj
      have hcFj := th6 hcF hj
      have hdomFj : RELAT_1.dom (FUNCT_1.apply (FUNCT_5.curry F) j) = K := by
        have hd := FUNCT_2.functionOf_dom_eq hcFj hLne'; rwa [FUNCOP_1.th7 hj] at hd
      have hrng_ne : RELAT_1.rng (FUNCT_1.apply (FUNCT_5.curry F) j) ≠ (∅ : TarskiSet.{u}) := by
        obtain ⟨k0, hk0⟩ := XBOOLE_0.th7 hK
        intro he
        exact not_mem_empty _ (he ▸ (FUNCT_1.def3 hcFj.1.1.2).mpr ⟨k0, hdomFj ▸ hk0, rfl⟩)
      have hlm := lm12 hJ hK hLne' hF hf hG hGF hj
      obtain ⟨u, huL, huR, hub⟩ :=
        ((WAYBEL_0.th1 hLne hP.2.1 (rng_sub_codomain hcFj)).mp ⟨hrng_ne, hdir j hj⟩) _ hlm.2 hlm.1
      obtain ⟨k, hkdom, hku⟩ := (FUNCT_1.def3 hcFj.1.1.2).mp huR
      refine ⟨k, hdomFj ▸ hkdom, ?_⟩
      rw [← hku]
      exact (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 _).1).2.2.1 u huL hub
    let g := mkFun J (fun j =>
      open Classical in
      if hj : j ∈ J then Classical.choose (hpick j hj) else (∅ : TarskiSet.{u}))
    have hg_dom : g ∈ RELAT_1.dom (FUNCT_6.Frege (FUNCT_5.curry F)) := by
      rw [(FUNCT_6.def7 _).1]
      apply (CARD_3.def5 (FUNCT_6.doms_isFunction _) g).mpr
      refine ⟨g, (mkFun_spec _ _).1, rfl, ?_, ?_⟩
      · rw [FUNCT_6.th59 (doubleIndexed_dom hcF).1 (doubleIndexed_fy hcF),
            (doubleIndexed_dom hcF).2, (mkFun_spec _ _).2.1]
      · intro j hj
        have hjJ : j ∈ J := by
          rwa [FUNCT_6.th59 (doubleIndexed_dom hcF).1 (doubleIndexed_fy hcF),
               (doubleIndexed_dom hcF).2] at hj
        rw [doms_apply_dom (doubleIndexed_dom hcF).1 (doubleIndexed_fy hcF)
              ((doubleIndexed_dom hcF).2 ▸ hjJ)]
        have hcFj := th6 hcF hjJ
        have hdomFj : RELAT_1.dom (FUNCT_1.apply (FUNCT_5.curry F) j) = K := by
          have hd := FUNCT_2.functionOf_dom_eq hcFj hLne'; rwa [FUNCOP_1.th7 hjJ] at hd
        rw [hdomFj, (mkFun_spec _ _).2.2 j hjJ, dite_eq_left hjJ]
        exact (Classical.choose_spec (hpick j hjJ)).1
    have hinf_le : ORDERS_2.le L (YELLOW_0.inf (RELAT_1.rng (Sups G L)) L)
        (YELLOW_0.inf (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege (FUNCT_5.curry F)) g)) L) := by
      have hexInf := (YELLOW_0.th17 hc hP.2.2
        (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege (FUNCT_5.curry F)) g))).2
      apply (YELLOW_0.def10 hexInf).2.2.1 _ haL
      intro y _ hyR
      have h1 := th10 hcF (mkFun_spec _ _).1 hg_dom
      obtain ⟨j, hjdom, rfl⟩ := (FUNCT_1.def3 h1.1.1.2).mp hyR
      have hjJ : j ∈ J := (FUNCT_2.functionOf_dom_eq h1 hLne') ▸ hjdom
      rw [(lm5 hcF (mkFun_spec _ _).1 hg_dom hjJ).1,
          (mkFun_spec _ _).2.2 j hjJ, dite_eq_left hjJ]
      have hsupG_le : ORDERS_2.le L (YELLOW_0.inf (RELAT_1.rng (Sups G L)) L)
          (YELLOW_0.sup (RELAT_1.rng (FUNCT_1.apply G j)) L) :=
        (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 _).2).2.1 _
          (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 _).1).1
          (th13.1.mpr ⟨j, (doubleIndexed_dom hG).2 ▸ hjJ, rfl⟩)
      exact hP.2.1 _ _ _ haL (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 _).1).1
        (apply_mem_of_functionOf (th6 hcF hjJ) hLne'
          (by rw [FUNCOP_1.th7 hjJ]; exact (Classical.choose_spec (hpick j hjJ)).1))
        hsupG_le (Classical.choose_spec (hpick j hjJ)).2
    have hmemS : YELLOW_0.inf (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege (FUNCT_5.curry F)) g)) L ∈
        RELAT_1.rng (Infs (FUNCT_6.Frege (FUNCT_5.curry F)) L) :=
      th13.2.mpr ⟨g, hg_dom, rfl⟩
    have hinfM : YELLOW_0.inf (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege (FUNCT_5.curry F)) g)) L ∈ L.carrier :=
      (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 _).2).1
    exact hP.2.1 _ _ _ haL hinfM (YELLOW_0.def9 hexS).1 hinf_le
      ((YELLOW_0.def9 hexS).2.1 _ hinfM hmemS)
  exact hP.2.2 _ _ (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 _).2).1
    (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 _).1).1 hle hge

/-- WAYBEL_5 Theorem 2.3 (1) iff (3). -/
theorem thm23_1_iff_3 {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLat : WAYBEL_0.isLATTICE L) (hc : LATTICE3.isCompletePoset L) :
    WAYBEL_3.isContinuous L ↔
      ∀ J K F, J ≠ (∅ : TarskiSet.{u}) → K ≠ (∅ : TarskiSet.{u}) →
        FUNCT_2.isFunctionOf F (ZFMISC_1.product J K) L.carrier →
        YELLOW_0.inf (RELAT_1.rng (Sups (FUNCT_5.curry F) L)) L =
          YELLOW_0.sup (finSupSet L J K F) L :=
  ⟨fun hcont _ _ _ hJ hK hF => lm13 hLne hLat hc hcont hJ hK hF,
   lm14 hLne hLat hc⟩


/-! ## Completely-Distributive Lattices (Registrations, Lm15, Th26) -/
private theorem id_apply {X x : TarskiSet.{u}} (hx : x ∈ X) :
    FUNCT_1.apply (RELAT_1.id X) x = x := by
  have hf := (MSUALG_3.id_isFunctionOf X).1.1
  have hp : TARSKI.pair x x ∈ RELAT_1.id X := (RELAT_1.def10 X x x).mpr ⟨hx, rfl⟩
  exact (((FUNCT_1.th1 hf.2).mp hp).2).symm

private theorem comp_apply {f g X Y Z x : TarskiSet.{u}}
    (hY : Y ≠ (∅ : TarskiSet.{u})) (hZ : Z ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X Y) (hg : FUNCT_2.isFunctionOf g Y Z) (hx : x ∈ X) :
    FUNCT_1.apply (RELAT_1.comp f g) x = FUNCT_1.apply g (FUNCT_1.apply f x) := by
  have hfc := FUNCT_1.comp_isFunction hf.1.1 hg.1.1
  have hfx : FUNCT_1.apply f x ∈ Y := apply_mem_of_functionOf hf hY hx
  have hp1 : TARSKI.pair x (FUNCT_1.apply f x) ∈ f :=
    (FUNCT_1.th1 hf.1.1.2).mpr ⟨(FUNCT_2.functionOf_dom_eq hf hY) ▸ hx, rfl⟩
  have hp2 : TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply g (FUNCT_1.apply f x)) ∈ g :=
    (FUNCT_1.th1 hg.1.1.2).mpr ⟨(FUNCT_2.functionOf_dom_eq hg hZ) ▸ hfx, rfl⟩
  have hp : TARSKI.pair x (FUNCT_1.apply g (FUNCT_1.apply f x)) ∈ RELAT_1.comp f g :=
    (RELAT_1.def8 f g x _).mpr ⟨FUNCT_1.apply f x, hp1, hp2⟩
  exact (((FUNCT_1.th1 hfc.2).mp hp).2).symm

private theorem complete_isLATTICE {S : ORDERS_2.RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted)
    (hSP : ORDERS_2.isPoset S) (hSc : LATTICE3.isCompletePoset S) :
    WAYBEL_0.isLATTICE S := by
  refine ⟨⟨hSne, fun a b ha hb => ?_⟩, ⟨hSne, fun a b ha hb => ?_⟩, hSP⟩
  · obtain ⟨m, hm, hle, hgr, _⟩ := (YELLOW_0.th17 hSc hSP.2.2 (TARSKI.upair a b)).2
    exact ⟨m, hm, hle a ha ((TARSKI.def2 a b a).mpr (Or.inl rfl)),
      hle b hb ((TARSKI.def2 a b b).mpr (Or.inr rfl)),
      fun c hc hca hcb => hgr c hc fun z _ hz => ((TARSKI.def2 a b z).mp hz).elim (· ▸ hca) (· ▸ hcb)⟩
  · obtain ⟨j, hj, hge, hle, _⟩ := (YELLOW_0.th17 hSc hSP.2.2 (TARSKI.upair a b)).1
    exact ⟨j, hj, hge a ha ((TARSKI.def2 a b a).mpr (Or.inl rfl)),
      hge b hb ((TARSKI.def2 a b b).mpr (Or.inr rfl)),
      fun c hc hac hbc => hle c hc fun z _ hz => ((TARSKI.def2 a b z).mp hz).elim (· ▸ hac) (· ▸ hbc)⟩


/-- Registration: every 1-element Poset is completely distributive. -/
theorem reg_1elem_completelyDistributive {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L)
    (h1 : ∀ x y, x ∈ L.carrier → y ∈ L.carrier → x = y) :
    isCompletelyDistributive L := by
  have hLne' : L.carrier ≠ (∅ : TarskiSet.{u}) := hLne
  obtain ⟨c, hcL⟩ := XBOOLE_0.th7 hLne'
  have hcomp : LATTICE3.isCompletePoset L := by
    apply YELLOW_2.th28 hLne
    intro A _
    refine ⟨c, hcL, fun b hb _ => (h1 b c hb hcL) ▸ hP.1 c hcL,
      fun b hb _ => (h1 b c hb hcL) ▸ hP.1 c hcL, fun d hd _ _ => h1 d c hd hcL⟩
  refine ⟨hcomp, fun J K F _ _ _ => ?_⟩
  exact h1 _ _ (YELLOW_0.def10 (YELLOW_0.th17 hcomp hP.2.2 _).2).1
    (YELLOW_0.def9 (YELLOW_0.th17 hcomp hP.2.2 _).1).1

/-- WAYBEL_5:Lm15. -/
theorem lm15 {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLat : WAYBEL_0.isLATTICE L) (hcd : isCompletelyDistributive L)
    {X x : TarskiSet.{u}} (hX : X ⊆ L.carrier) (hXne : X ≠ (∅ : TarskiSet.{u}))
    (hx : x ∈ L.carrier) :
    LATTICE3.posetMeet L x (YELLOW_0.sup X L) = YELLOW_0.sup (meetSet L x X) L := by
  have hP : ORDERS_2.isPoset L := hLat.2.2
  have hc : LATTICE3.isCompletePoset L := hcd.1
  have hLne' : L.carrier ≠ (∅ : TarskiSet.{u}) := hLne
  let i0 : TarskiSet.{u} := (∅ : TarskiSet.{u})
  let i1 : TarskiSet.{u} := TARSKI.singleton (∅ : TarskiSet.{u})
  have h01 : i0 ≠ i1 := fun he => by
    have h : i0 ∈ i1 := (TARSKI.def1 i0 i0).mpr rfl
    rw [← he] at h; exact not_mem_empty i0 h
  let J := TARSKI.upair i0 i1
  have h0J : i0 ∈ J := (TARSKI.def2 i0 i1 i0).mpr (Or.inl rfl)
  have h1J : i1 ∈ J := (TARSKI.def2 i0 i1 i1).mpr (Or.inr rfl)
  have hJne : J ≠ (∅ : TarskiSet.{u}) := fun he => not_mem_empty i0 (he ▸ h0J)
  let K := mkFun J (fun j => open Classical in if j = i0 then i1 else X)
  have hK0 : FUNCT_1.apply K i0 = i1 := by rw [(mkFun_spec _ _).2.2 i0 h0J, ite_eq_left rfl]
  have hK1 : FUNCT_1.apply K i1 = X := by rw [(mkFun_spec _ _).2.2 i1 h1J, ite_eq_right h01.symm]
  have hKne : ∀ j, j ∈ J → FUNCT_1.apply K j ≠ (∅ : TarskiSet.{u}) := by
    intro j hj
    rcases (TARSKI.def2 i0 i1 j).mp hj with rfl | rfl
    · rw [hK0]; exact h01.symm
    · rw [hK1]; exact hXne
  let f0 := mkFun i1 (fun _ => x)
  let f1 := RELAT_1.id X
  let F := mkFun J (fun j => open Classical in if j = i0 then f0 else f1)
  have hF0 : FUNCT_1.apply F i0 = f0 := by rw [(mkFun_spec _ _).2.2 i0 h0J, ite_eq_left rfl]
  have hF1 : FUNCT_1.apply F i1 = f1 := by rw [(mkFun_spec _ _).2.2 i1 h1J, ite_eq_right h01.symm]
  have hFdi : isDoubleIndexedSet J L.carrier K F := by
    refine ⟨⟨(mkFun_spec _ _).1, (mkFun_spec _ _).2.1⟩, fun j hj => ?_⟩
    rw [FUNCOP_1.th7 hj]
    rcases (TARSKI.def2 i0 i1 j).mp hj with rfl | rfl
    · rw [hF0, hK0]
      exact mkFun_isFunctionOf (fun _ _ => hx)
    · rw [hF1, hK1]
      have hid := MSUALG_3.id_isFunctionOf X
      have hrng : RELAT_1.rng f1 ⊆ L.carrier := fun y hy => by
        rw [RELAT_1.id_rng] at hy; exact hX y hy
      have := FUNCT_2.th2 hid.1.1 hrng
      rwa [RELAT_1.id_dom] at this
  have hdist := hcd.2 J K F hJne hFdi hKne
  have hrng_f0 : RELAT_1.rng f0 = TARSKI.singleton x := by
    apply TARSKI.extensionality; intro z; constructor
    · intro hz
      obtain ⟨w, hwdom, rfl⟩ := (FUNCT_1.def3 (mkFun_spec _ _).1.2).mp hz
      have hwi1 : w ∈ i1 := by rwa [(mkFun_spec _ _).2.1] at hwdom
      rw [(mkFun_spec _ _).2.2 w hwi1]
      exact (TARSKI.def1 x x).mpr rfl
    · intro hz
      have hzx := (TARSKI.def1 x z).mp hz
      subst hzx
      apply (FUNCT_1.def3 (mkFun_spec _ _).1.2).mpr
      have hi0 : i0 ∈ i1 := (TARSKI.def1 i0 i0).mpr rfl
      refine ⟨i0, by rw [(mkFun_spec i1 (fun _ => z)).2.1]; exact hi0,
        ((mkFun_spec i1 (fun _ => z)).2.2 i0 hi0).symm⟩
  have hSups_rng : RELAT_1.rng (Sups F L) = TARSKI.upair x (YELLOW_0.sup X L) := by
    apply TARSKI.extensionality; intro z; constructor
    · intro hz
      obtain ⟨j, hjdom, rfl⟩ := th13.1.mp hz
      have hjJ : j ∈ J := (doubleIndexed_dom hFdi).2 ▸ hjdom
      rcases (TARSKI.def2 i0 i1 j).mp hjJ with rfl | rfl
      · rw [hF0, hrng_f0, (YELLOW_0.th39 hP.1 hP.2.2 hx).1]
        exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
      · rw [hF1, RELAT_1.id_rng]
        exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
    · intro hz
      rcases (TARSKI.def2 _ _ z).mp hz with rfl | rfl
      · apply th13.1.mpr
        refine ⟨i0, (doubleIndexed_dom hFdi).2 ▸ h0J, ?_⟩
        rw [hF0, hrng_f0, (YELLOW_0.th39 hP.1 hP.2.2 hx).1]
      · apply th13.1.mpr
        refine ⟨i1, (doubleIndexed_dom hFdi).2 ▸ h1J, ?_⟩
        rw [hF1, RELAT_1.id_rng]
  have hsupXM : YELLOW_0.sup X L ∈ L.carrier := (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 X).1).1
  have hLHS : YELLOW_0.inf (RELAT_1.rng (Sups F L)) L = LATTICE3.posetMeet L x (YELLOW_0.sup X L) := by
    rw [hSups_rng]
    have hm := WAYBEL_0.posetMeet_spec hLat.1 hx hsupXM
    have hinf := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 (TARSKI.upair x (YELLOW_0.sup X L))).2
    apply hP.2.2 _ _ hinf.1 hm.1
    · exact hm.2.2.2 _ hinf.1
        (hinf.2.1 x hx ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
        (hinf.2.1 _ hsupXM ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)))
    · apply hinf.2.2.1 _ hm.1
      intro y _ hy
      rcases (TARSKI.def2 _ _ y).mp hy with rfl | rfl
      · exact hm.2.1
      · exact hm.2.2.1
  have hInfs_rng : RELAT_1.rng (Infs (FUNCT_6.Frege F) L) = meetSet L x X := by
    apply TARSKI.extensionality; intro z; constructor
    · intro hz
      obtain ⟨f, hfdom, rfl⟩ := th13.2.mp hz
      have hff := frege_dom_isFunction (doubleIndexed_dom hFdi).1 hfdom
      have h1 := th10 hFdi hff hfdom
      have hfi0 : FUNCT_1.apply f i0 ∈ i1 := hK0 ▸ lm6 hLne' hFdi hff hfdom h0J
      have hfi1 : FUNCT_1.apply f i1 ∈ X := hK1 ▸ lm6 hLne' hFdi hff hfdom h1J
      have hyL : FUNCT_1.apply f i1 ∈ L.carrier := hX _ hfi1
      have hFr_rng : RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege F) f) =
          TARSKI.upair x (FUNCT_1.apply f i1) := by
        apply TARSKI.extensionality; intro w; constructor
        · intro hw
          obtain ⟨j, hjdom, rfl⟩ := (FUNCT_1.def3 h1.1.1.2).mp hw
          have hjJ : j ∈ J := (FUNCT_2.functionOf_dom_eq h1 hLne') ▸ hjdom
          rw [(lm5 hFdi hff hfdom hjJ).1]
          rcases (TARSKI.def2 i0 i1 j).mp hjJ with rfl | rfl
          · rw [hF0, (mkFun_spec _ _).2.2 _ hfi0]
            exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
          · rw [hF1, id_apply hfi1]
            exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
        · intro hw
          rcases (TARSKI.def2 _ _ w).mp hw with rfl | rfl
          · apply (FUNCT_1.def3 h1.1.1.2).mpr
            refine ⟨i0, (FUNCT_2.functionOf_dom_eq h1 hLne') ▸ h0J, ?_⟩
            rw [(lm5 hFdi hff hfdom h0J).1, hF0, (mkFun_spec _ _).2.2 _ hfi0]
          · apply (FUNCT_1.def3 h1.1.1.2).mpr
            refine ⟨i1, (FUNCT_2.functionOf_dom_eq h1 hLne') ▸ h1J, ?_⟩
            rw [(lm5 hFdi hff hfdom h1J).1, hF1, id_apply hfi1]
      have hmeq : YELLOW_0.inf (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege F) f)) L =
          LATTICE3.posetMeet L x (FUNCT_1.apply f i1) := by
        rw [hFr_rng]
        have hm := WAYBEL_0.posetMeet_spec hLat.1 hx hyL
        have hinf := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 (TARSKI.upair x (FUNCT_1.apply f i1))).2
        apply hP.2.2 _ _ hinf.1 hm.1
        · exact hm.2.2.2 _ hinf.1
            (hinf.2.1 x hx ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
            (hinf.2.1 _ hyL ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)))
        · apply hinf.2.2.1 _ hm.1
          intro w _ hw
          rcases (TARSKI.def2 _ _ w).mp hw with rfl | rfl
          · exact hm.2.1
          · exact hm.2.2.1
      rw [hmeq]
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨(WAYBEL_0.posetMeet_spec hLat.1 hx hyL).1, _, hfi1, rfl⟩
    · intro hz
      obtain ⟨_, y, hyX, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hz
      have hyL : y ∈ L.carrier := hX y hyX
      let f := mkFun J (fun j => open Classical in if j = i0 then i0 else y)
      have hfdom : f ∈ RELAT_1.dom (FUNCT_6.Frege F) := by
        rw [(FUNCT_6.def7 F).1]
        apply (CARD_3.def5 (FUNCT_6.doms_isFunction F) f).mpr
        refine ⟨f, (mkFun_spec _ _).1, rfl, ?_, ?_⟩
        · rw [FUNCT_6.th59 (doubleIndexed_dom hFdi).1 (doubleIndexed_fy hFdi),
              (doubleIndexed_dom hFdi).2, (mkFun_spec _ _).2.1]
        · intro j hj
          have hjJ : j ∈ J := by
            rwa [FUNCT_6.th59 (doubleIndexed_dom hFdi).1 (doubleIndexed_fy hFdi),
                 (doubleIndexed_dom hFdi).2] at hj
          rw [doms_apply_dom (doubleIndexed_dom hFdi).1 (doubleIndexed_fy hFdi)
                ((doubleIndexed_dom hFdi).2 ▸ hjJ),
              FUNCT_2.functionOf_dom_eq (th6 hFdi hjJ) hLne']
          have hfj : FUNCT_1.apply f j = (open Classical in if j = i0 then i0 else y) :=
            (mkFun_spec J _).2.2 j hjJ
          rw [hfj]
          rcases (TARSKI.def2 i0 i1 j).mp hjJ with rfl | rfl
          · rw [ite_eq_left rfl, hK0]; exact (TARSKI.def1 i0 i0).mpr rfl
          · rw [ite_eq_right h01.symm, hK1]; exact hyX
      have hff := (mkFun_spec J (fun j => open Classical in if j = i0 then i0 else y)).1
      have h1 := th10 hFdi hff hfdom
      have hFr_rng : RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege F) f) = TARSKI.upair x y := by
        apply TARSKI.extensionality; intro w; constructor
        · intro hw
          obtain ⟨j, hjdom, rfl⟩ := (FUNCT_1.def3 h1.1.1.2).mp hw
          have hjJ : j ∈ J := (FUNCT_2.functionOf_dom_eq h1 hLne') ▸ hjdom
          have hfj : FUNCT_1.apply f j = (open Classical in if j = i0 then i0 else y) :=
            (mkFun_spec J _).2.2 j hjJ
          rw [(lm5 hFdi hff hfdom hjJ).1, hfj]
          rcases (TARSKI.def2 i0 i1 j).mp hjJ with rfl | rfl
          · rw [ite_eq_left rfl, hF0, (mkFun_spec i1 (fun _ => x)).2.2 i0 ((TARSKI.def1 i0 i0).mpr rfl)]
            exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
          · rw [ite_eq_right h01.symm, hF1, id_apply hyX]
            exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
        · intro hw
          have hfi0 : FUNCT_1.apply f i0 = i0 := by rw [(mkFun_spec J _).2.2 i0 h0J, ite_eq_left rfl]
          have hfi1 : FUNCT_1.apply f i1 = y := by rw [(mkFun_spec J _).2.2 i1 h1J, ite_eq_right h01.symm]
          rcases (TARSKI.def2 _ _ w).mp hw with hwx | hwy
          · subst hwx
            apply (FUNCT_1.def3 h1.1.1.2).mpr
            refine ⟨i0, by rw [FUNCT_2.functionOf_dom_eq h1 hLne']; exact h0J, ?_⟩
            rw [(lm5 hFdi hff hfdom h0J).1, hfi0, hF0, (mkFun_spec i1 (fun _ => w)).2.2 i0 ((TARSKI.def1 i0 i0).mpr rfl)]
          · subst hwy
            apply (FUNCT_1.def3 h1.1.1.2).mpr
            refine ⟨i1, by rw [FUNCT_2.functionOf_dom_eq h1 hLne']; exact h1J, ?_⟩
            rw [(lm5 hFdi hff hfdom h1J).1, hfi1, hF1, id_apply hyX]
      apply th13.2.mpr
      refine ⟨f, hfdom, ?_⟩
      rw [hFr_rng]
      have hm := WAYBEL_0.posetMeet_spec hLat.1 hx hyL
      have hinf := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 (TARSKI.upair x y)).2
      apply hP.2.2 _ _ hm.1 hinf.1
      · apply hinf.2.2.1 _ hm.1
        intro w _ hw
        rcases (TARSKI.def2 _ _ w).mp hw with rfl | rfl
        · exact hm.2.1
        · exact hm.2.2.1
      · exact hm.2.2.2 _ hinf.1
          (hinf.2.1 x hx ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
          (hinf.2.1 y hyL ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)))
  rw [← hLHS, hdist, hInfs_rng]

/-- WAYBEL_5:Th26. -/
theorem th26 {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLat : WAYBEL_0.isLATTICE L) (hcd : isCompletelyDistributive L)
    {X x : TarskiSet.{u}} (hX : X ⊆ L.carrier) (hx : x ∈ L.carrier) :
    LATTICE3.posetMeet L x (YELLOW_0.sup X L) = YELLOW_0.sup (meetSet L x X) L := by
  by_cases hXe : X = (∅ : TarskiSet.{u})
  · subst hXe
    have hP : ORDERS_2.isPoset L := hLat.2.2
    have hlb := complete_lowerBounded hcd.1
    have hbotM : YELLOW_0.Bottom L ∈ L.carrier :=
      (YELLOW_0.def9 (YELLOW_0.th17 hcd.1 hP.2.2 (∅ : TarskiSet.{u})).1).1
    have hme : meetSet L x (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
      apply TARSKI.extensionality; intro z; constructor
      · intro hz
        obtain ⟨_, _, hy, _⟩ := (AXIOMS.sep_iff _ _ _).mp hz
        exact (not_mem_empty _ hy).elim
      · intro hz; exact (not_mem_empty z hz).elim
    rw [hme]
    have hm := WAYBEL_0.posetMeet_spec hLat.1 hx hbotM
    exact hP.2.2 _ _ hm.1 hbotM hm.2.2.1 (YELLOW_0.th44 hlb hP.2.2 hm.1)
  · exact lm15 hLne hLat hcd hX hXe hx

/-- Registration: every completely-distributive LATTICE is Heyting. -/
theorem reg_completelyDistributive_Heyting {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLat : WAYBEL_0.isLATTICE L) (hcd : isCompletelyDistributive L) :
    WAYBEL_1.isHeyting L := by
  refine ⟨hLat, (WAYBEL_1.th64 hLne hLat.2.2 hcd.1).mpr fun X x hX hx => ?_⟩
  have hset : AXIOMS.sep L.carrier (fun z => ∃ y, y ∈ L.carrier ∧ y ∈ X ∧ z = LATTICE3.posetMeet L x y) =
      meetSet L x X := by
    apply TARSKI.extensionality; intro z; constructor
    · intro hz
      obtain ⟨hzL, y, _, hyX, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hz
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hzL, y, hyX, rfl⟩
    · intro hz
      obtain ⟨hzL, y, hyX, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hz
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hzL, y, hX y hyX, hyX, rfl⟩
  rw [hset]
  exact th26 hLne hLat hcd hX hx

/-! ## SubFrames of Continuous Lattices (CLSubFrame, Th27, Theorem 2.7 (ii), Th29–Th32, Theorem 2.7 (iii)) -/

/-- WAYBEL_5 mode: CLSubFrame of L. -/
def isCLSubFrame (L S : ORDERS_2.RelStr.{u}) : Prop :=
  YELLOW_0.isSubRelStr L S ∧ YELLOW_0.isFull L S ∧ ¬ STRUCT_0.isEmpty S.toOneSorted ∧
    YELLOW_0.isInfsInheriting L S ∧ WAYBEL_0.isDirectedSupsInheriting L S

/-- WAYBEL_5:Th27. -/
theorem th27 {L : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hc : LATTICE3.isCompletePoset L)
    {J K F : TarskiSet.{u}}
    (hF : isDoubleIndexedSet J L.carrier K F)
    (hdir : ∀ j, j ∈ J → WAYBEL_0.isDirected L (RELAT_1.rng (FUNCT_1.apply F j))) :
    WAYBEL_0.isDirected L (RELAT_1.rng (Infs (FUNCT_6.Frege F) L)) := by
  have hLne' : L.carrier ≠ (∅ : TarskiSet.{u}) := hLne
  intro x y hxL hyL hxR hyR
  obtain ⟨g, hgdom, rfl⟩ := th13.2.mp hxR
  obtain ⟨h, hhdom, rfl⟩ := th13.2.mp hyR
  have hgf := frege_dom_isFunction (doubleIndexed_dom hF).1 hgdom
  have hhf := frege_dom_isFunction (doubleIndexed_dom hF).1 hhdom
  have hpick : ∀ j, j ∈ J → ∃ k, k ∈ FUNCT_1.apply K j ∧
      ORDERS_2.le L (FUNCT_1.apply (FUNCT_1.apply F j) (FUNCT_1.apply g j))
        (FUNCT_1.apply (FUNCT_1.apply F j) k) ∧
      ORDERS_2.le L (FUNCT_1.apply (FUNCT_1.apply F j) (FUNCT_1.apply h j))
        (FUNCT_1.apply (FUNCT_1.apply F j) k) := by
    intro j hj
    have hFj := th6 hF hj
    have hgjK := lm6 hLne' hF hgf hgdom hj
    have hhjK := lm6 hLne' hF hhf hhdom hj
    have haL := apply_mem_of_functionOf hFj hLne' hgjK
    have hbL := apply_mem_of_functionOf hFj hLne' hhjK
    have haR : FUNCT_1.apply (FUNCT_1.apply F j) (FUNCT_1.apply g j) ∈ RELAT_1.rng (FUNCT_1.apply F j) :=
      (FUNCT_1.def3 hFj.1.1.2).mpr ⟨FUNCT_1.apply g j, (FUNCT_2.functionOf_dom_eq hFj hLne') ▸ hgjK, rfl⟩
    have hbR : FUNCT_1.apply (FUNCT_1.apply F j) (FUNCT_1.apply h j) ∈ RELAT_1.rng (FUNCT_1.apply F j) :=
      (FUNCT_1.def3 hFj.1.1.2).mpr ⟨FUNCT_1.apply h j, (FUNCT_2.functionOf_dom_eq hFj hLne') ▸ hhjK, rfl⟩
    obtain ⟨u, _, huR, hau, hbu⟩ := hdir j hj _ _ haL hbL haR hbR
    obtain ⟨k, hkdom, hku⟩ := (FUNCT_1.def3 hFj.1.1.2).mp huR
    exact ⟨k, (FUNCT_2.functionOf_dom_eq hFj hLne') ▸ hkdom, hku ▸ hau, hku ▸ hbu⟩
  let p := mkFun J (fun j => open Classical in if hj : j ∈ J then Classical.choose (hpick j hj) else (∅ : TarskiSet.{u}))
  have hpdom : p ∈ RELAT_1.dom (FUNCT_6.Frege F) := by
    rw [(FUNCT_6.def7 F).1]
    apply (CARD_3.def5 (FUNCT_6.doms_isFunction F) p).mpr
    refine ⟨p, (mkFun_spec _ _).1, rfl, ?_, ?_⟩
    · rw [FUNCT_6.th59 (doubleIndexed_dom hF).1 (doubleIndexed_fy hF),
          (doubleIndexed_dom hF).2, (mkFun_spec _ _).2.1]
    · intro j hj
      have hjJ : j ∈ J := by
        rwa [FUNCT_6.th59 (doubleIndexed_dom hF).1 (doubleIndexed_fy hF),
             (doubleIndexed_dom hF).2] at hj
      rw [doms_apply_dom (doubleIndexed_dom hF).1 (doubleIndexed_fy hF)
            ((doubleIndexed_dom hF).2 ▸ hjJ),
          FUNCT_2.functionOf_dom_eq (th6 hF hjJ) hLne',
          (mkFun_spec _ _).2.2 j hjJ, dite_eq_left hjJ]
      exact (Classical.choose_spec (hpick j hjJ)).1
  have hpf := (mkFun_spec J (fun j => open Classical in if hj : j ∈ J then Classical.choose (hpick j hj) else (∅ : TarskiSet.{u}))).1
  have hexP := (YELLOW_0.th17 hc hP.2.2 (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege F) p))).2
  refine ⟨YELLOW_0.inf (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege F) p)) L,
    (YELLOW_0.def10 hexP).1, th13.2.mpr ⟨p, hpdom, rfl⟩, ?_, ?_⟩
  · apply (YELLOW_0.def10 hexP).2.2.1 _ hxL
    intro u _ huR
    have h1 := th10 hF hpf hpdom
    obtain ⟨j, hjdom, rfl⟩ := (FUNCT_1.def3 h1.1.1.2).mp huR
    have hjJ : j ∈ J := (FUNCT_2.functionOf_dom_eq h1 hLne') ▸ hjdom
    rw [(lm5 hF hpf hpdom hjJ).1, (mkFun_spec _ _).2.2 j hjJ, dite_eq_left hjJ]
    have hgjL := apply_mem_of_functionOf (th6 hF hjJ) hLne' (lm6 hLne' hF hgf hgdom hjJ)
    have hle1 : ORDERS_2.le L (YELLOW_0.inf (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege F) g)) L)
        (FUNCT_1.apply (FUNCT_1.apply F j) (FUNCT_1.apply g j)) :=
      (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 _).2).2.1 _ hgjL (lm5 hF hgf hgdom hjJ).2
    exact hP.2.1 _ _ _ hxL hgjL
      (apply_mem_of_functionOf (th6 hF hjJ) hLne' (Classical.choose_spec (hpick j hjJ)).1)
      hle1 (Classical.choose_spec (hpick j hjJ)).2.1
  · apply (YELLOW_0.def10 hexP).2.2.1 _ hyL
    intro u _ huR
    have h1 := th10 hF hpf hpdom
    obtain ⟨j, hjdom, rfl⟩ := (FUNCT_1.def3 h1.1.1.2).mp huR
    have hjJ : j ∈ J := (FUNCT_2.functionOf_dom_eq h1 hLne') ▸ hjdom
    rw [(lm5 hF hpf hpdom hjJ).1, (mkFun_spec _ _).2.2 j hjJ, dite_eq_left hjJ]
    have hhjL := apply_mem_of_functionOf (th6 hF hjJ) hLne' (lm6 hLne' hF hhf hhdom hjJ)
    have hle1 : ORDERS_2.le L (YELLOW_0.inf (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege F) h)) L)
        (FUNCT_1.apply (FUNCT_1.apply F j) (FUNCT_1.apply h j)) :=
      (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 _).2).2.1 _ hhjL (lm5 hF hhf hhdom hjJ).2
    exact hP.2.1 _ _ _ hyL hhjL
      (apply_mem_of_functionOf (th6 hF hjJ) hLne' (Classical.choose_spec (hpick j hjJ)).1)
      hle1 (Classical.choose_spec (hpick j hjJ)).2.2

/-- WAYBEL_5 Theorem 2.7 (ii). -/
theorem thm27_ii {L S : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLat : WAYBEL_0.isLATTICE L) (hc : LATTICE3.isCompletePoset L)
    (hcont : WAYBEL_3.isContinuous L)
    (hCL : isCLSubFrame L S) :
    WAYBEL_0.isLATTICE S ∧ LATTICE3.isCompletePoset S ∧ WAYBEL_3.isContinuous S := by
  have hP : ORDERS_2.isPoset L := hLat.2.2
  obtain ⟨hSub, hFull, hSne, hii, hdsi⟩ := hCL
  obtain ⟨hSLat, hSc⟩ := YELLOW_2.th30 hP hc hSne hSub hFull hii
  refine ⟨hSLat, hSc, ?_⟩
  have hSP : ORDERS_2.isPoset S := hSLat.2.2
  have hSne' : S.carrier ≠ (∅ : TarskiSet.{u}) := hSne
  have hSL : S.carrier ⊆ L.carrier := hSub.1
  apply lm9 hSne hSLat hSc
  intro J K F hJ hFS hKne hdirS
  have hFL : isDoubleIndexedSet J L.carrier K F := by
    refine ⟨hFS.1, fun j hj => ?_⟩
    rw [FUNCOP_1.th7 hj]
    have hFj := th6 hFS hj
    have hrng : RELAT_1.rng (FUNCT_1.apply F j) ⊆ L.carrier := fun y hy =>
      hSL y (rng_sub_codomain hFj y hy)
    have := FUNCT_2.th2 hFj.1.1 hrng
    rwa [FUNCT_2.functionOf_dom_eq hFj hSne'] at this
  have hdirL : ∀ j, j ∈ J → WAYBEL_0.isDirected L (RELAT_1.rng (FUNCT_1.apply F j)) := by
    intro j hj x y _ _ hxR hyR
    have hFj := th6 hFS hj
    have hxS := rng_sub_codomain hFj x hxR
    have hyS := rng_sub_codomain hFj y hyR
    obtain ⟨z, hzS, hzR, hxz, hyz⟩ := hdirS j hj x y hxS hyS hxR hyR
    exact ⟨z, hSL z hzS, hzR, YELLOW_0.th59 hSub hxz, YELLOW_0.th59 hSub hyz⟩
  have hSups_eq : Sups F S = Sups F L := by
    have h1 := compWise_spec F (fun X => YELLOW_0.sup (RELAT_1.rng X) S)
    have h2 := compWise_spec F (fun X => YELLOW_0.sup (RELAT_1.rng X) L)
    apply FUNCT_1.th2 h1.1 h2.1 (h1.2.1.trans h2.2.1.symm)
    intro j hj
    have hjF : j ∈ RELAT_1.dom F := h1.2.1 ▸ hj
    have hjJ : j ∈ J := (doubleIndexed_dom hFS).2 ▸ hjF
    rw [h1.2.2 j hjF, h2.2.2 j hjF]
    have hFj := th6 hFS hjJ
    have hrng_ne : RELAT_1.rng (FUNCT_1.apply F j) ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨k0, hk0⟩ := XBOOLE_0.th7 (hKne j hjJ)
      intro he
      exact not_mem_empty _ (he ▸ (FUNCT_1.def3 hFj.1.1.2).mpr
        ⟨k0, (FUNCT_2.functionOf_dom_eq hFj hSne') ▸ hk0, rfl⟩)
    exact (WAYBEL_0.th7 hP.2.1 hSub hFull hdsi (rng_sub_codomain hFj) (hdirS j hjJ) hrng_ne
      (YELLOW_0.th17 hc hP.2.2 _).1).2
  have hInfs_eq : Infs (FUNCT_6.Frege F) S = Infs (FUNCT_6.Frege F) L := by
    have h1 := compWise_spec (FUNCT_6.Frege F) (fun X => YELLOW_0.inf (RELAT_1.rng X) S)
    have h2 := compWise_spec (FUNCT_6.Frege F) (fun X => YELLOW_0.inf (RELAT_1.rng X) L)
    apply FUNCT_1.th2 h1.1 h2.1 (h1.2.1.trans h2.2.1.symm)
    intro f hf
    have hfdom : f ∈ RELAT_1.dom (FUNCT_6.Frege F) := h1.2.1 ▸ hf
    rw [h1.2.2 f hfdom, h2.2.2 f hfdom]
    have hff := frege_dom_isFunction (doubleIndexed_dom hFS).1 hfdom
    have h10 := th10 hFS hff hfdom
    have hexL := (YELLOW_0.th17 hc hP.2.2 (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege F) f))).2
    exact (YELLOW_0.th63 hP.2.1 hSub hFull (rng_sub_codomain h10) hexL
      (hii _ (rng_sub_codomain h10) hexL)).2
  have hSups_subS : RELAT_1.rng (Sups F S) ⊆ S.carrier :=
    rng_sub_codomain (def1 hSne hSc hSP.2.2).1
  have hLHS : YELLOW_0.inf (RELAT_1.rng (Sups F S)) S = YELLOW_0.inf (RELAT_1.rng (Sups F L)) L := by
    have hexL := (YELLOW_0.th17 hc hP.2.2 (RELAT_1.rng (Sups F S))).2
    rw [(YELLOW_0.th63 hP.2.1 hSub hFull hSups_subS hexL (hii _ hSups_subS hexL)).2, hSups_eq]
  have hInfs_subS : RELAT_1.rng (Infs (FUNCT_6.Frege F) S) ⊆ S.carrier :=
    rng_sub_codomain (def2 hSc hSP.2.2).1
  have hInfs_ne : RELAT_1.rng (Infs (FUNCT_6.Frege F) S) ≠ (∅ : TarskiSet.{u}) := by
    let g := mkFun J (fun j => open Classical in if hj : j ∈ J then Classical.choose (XBOOLE_0.th7 (hKne j hj)) else (∅ : TarskiSet.{u}))
    have hgdom : g ∈ RELAT_1.dom (FUNCT_6.Frege F) := by
      rw [(FUNCT_6.def7 F).1]
      apply (CARD_3.def5 (FUNCT_6.doms_isFunction F) g).mpr
      refine ⟨g, (mkFun_spec _ _).1, rfl, ?_, ?_⟩
      · rw [FUNCT_6.th59 (doubleIndexed_dom hFS).1 (doubleIndexed_fy hFS),
            (doubleIndexed_dom hFS).2, (mkFun_spec _ _).2.1]
      · intro j hj
        have hjJ : j ∈ J := by
          rwa [FUNCT_6.th59 (doubleIndexed_dom hFS).1 (doubleIndexed_fy hFS),
               (doubleIndexed_dom hFS).2] at hj
        rw [doms_apply_dom (doubleIndexed_dom hFS).1 (doubleIndexed_fy hFS)
              ((doubleIndexed_dom hFS).2 ▸ hjJ),
            FUNCT_2.functionOf_dom_eq (th6 hFS hjJ) hSne',
            (mkFun_spec _ _).2.2 j hjJ, dite_eq_left hjJ]
        exact Classical.choose_spec (XBOOLE_0.th7 (hKne j hjJ))
    intro he
    exact not_mem_empty _ (he ▸ th13.2.mpr ⟨g, hgdom, rfl⟩)
  have hInfs_dirS : WAYBEL_0.isDirected S (RELAT_1.rng (Infs (FUNCT_6.Frege F) S)) :=
    th27 hSne hSP hSc hFS hdirS
  have hRHS : YELLOW_0.sup (RELAT_1.rng (Infs (FUNCT_6.Frege F) S)) S =
      YELLOW_0.sup (RELAT_1.rng (Infs (FUNCT_6.Frege F) L)) L := by
    rw [(WAYBEL_0.th7 hP.2.1 hSub hFull hdsi hInfs_subS hInfs_dirS hInfs_ne
      (YELLOW_0.th17 hc hP.2.2 _).1).2, hInfs_eq]
  rw [hLHS, hRHS]
  exact lm8 hLne hc hP hcont hFL hKne hdirL

/-- WAYBEL_5:Th29. -/
theorem th29 {L S : ORDERS_2.RelStr.{u}}
    (hP : ORDERS_2.isPoset L) (hc : LATTICE3.isCompletePoset L)
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hSP : ORDERS_2.isPoset S)
    {g : TarskiSet.{u}}
    (hg : FUNCT_2.isFunctionOf g L.carrier S.carrier)
    (hip : WAYBEL_0.isInfsPreserving L S g)
    (honto : FUNCT_2.isOnto g S.carrier) :
    WAYBEL_0.isLATTICE S ∧ LATTICE3.isCompletePoset S := by
  have hSc : LATTICE3.isCompletePoset S := by
    apply YELLOW_2.th28 hSne
    intro A hA
    let Y := RELAT_1.invimage g A
    have hYsub : Y ⊆ L.carrier := by
      intro x hx
      obtain ⟨y, hxy, _⟩ := (RELAT_1.def14 g A x).mp hx
      exact ((ZFMISC_1.th87).mp (hg.1.2 _ hxy)).1
    have hAeq : A = RELAT_1.image g Y := by
      apply TARSKI.extensionality; intro y; constructor
      · intro hy
        have hyrng : y ∈ RELAT_1.rng g := honto.symm ▸ hA y hy
        obtain ⟨x, hxdom, hxy⟩ := (FUNCT_1.def3 hg.1.1.2).mp hyrng
        have hpair : TARSKI.pair x y ∈ g := (FUNCT_1.th1 hg.1.1.2).mpr ⟨hxdom, hxy⟩
        exact (RELAT_1.def13 g Y y).mpr ⟨x, hpair, (RELAT_1.def14 g A x).mpr ⟨y, hpair, hy⟩⟩
      · intro hy
        obtain ⟨x, hxy, hxY⟩ := (RELAT_1.def13 g Y y).mp hy
        obtain ⟨y', hxy', hy'A⟩ := (RELAT_1.def14 g A x).mp hxY
        have hyeq : y = y' := hg.1.1.2 x y y' hxy hxy'
        exact hyeq ▸ hy'A
    have hpres := hip Y hYsub (YELLOW_0.th17 hc hP.2.2 Y).2
    rw [hAeq]
    exact hpres.1
  exact ⟨complete_isLATTICE hSne hSP hSc, hSc⟩

/-- WAYBEL_5 notation J => y (synonym for J --> y). -/
noncomputable def constMSFun (J y : TarskiSet.{u}) : TarskiSet.{u} := FUNCOP_1.mapsTo J y

/-- WAYBEL_5: redefinition of J => f as ManySortedFunction of (J --> A), (J --> B). -/
theorem reg_constMSFun {A B J f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) :
    PBOOLE.isManySortedFunctionOf J (FUNCOP_1.mapsTo J A) (FUNCOP_1.mapsTo J B) (constMSFun J f) := by
  refine ⟨⟨FUNCOP_1.mapsTo_isFunction J f, (FUNCOP_1.th13 J f).1⟩, fun j hj => ?_⟩
  rw [FUNCOP_1.th7 hj, FUNCOP_1.th7 hj, constMSFun, FUNCOP_1.th7 hj]
  exact hf

/-- WAYBEL_5:Th30. -/
theorem th30 {J A f g : TarskiSet.{u}}
    (hcomp : RELAT_1.comp f g = RELAT_1.id A) :
    PBOOLE.msComp (constMSFun J g) (constMSFun J f) = MSUALG_3.msId J (FUNCOP_1.mapsTo J A) := by
  have h1 : PBOOLE.isManySortedSet J (constMSFun J f) :=
    ⟨FUNCOP_1.mapsTo_isFunction J f, (FUNCOP_1.th13 J f).1⟩
  have h2 : PBOOLE.isManySortedSet J (constMSFun J g) :=
    ⟨FUNCOP_1.mapsTo_isFunction J g, (FUNCOP_1.th13 J g).1⟩
  have hth2 := MSUALG_3.th2 h1 h2
  have hmsId : PBOOLE.isManySortedSet J (MSUALG_3.msId J (FUNCOP_1.mapsTo J A)) :=
    (MSUALG_3.msId_isMSFunOf J ⟨FUNCOP_1.mapsTo_isFunction J A, (FUNCOP_1.th13 J A).1⟩).1
  apply FUNCT_1.th2 (PBOOLE.msComp_isFunction _ _) hmsId.1
  · rw [hth2.1, hmsId.2]
  · intro j hj
    have hjJ : j ∈ J := hth2.1 ▸ hj
    rw [hth2.2 j hjJ, constMSFun, constMSFun, FUNCOP_1.th7 hjJ, FUNCOP_1.th7 hjJ, hcomp,
        MSUALG_3.def1 hjJ, FUNCOP_1.th7 hjJ]

/-- WAYBEL_5:Th31. -/
theorem th31 {J A B K F f : TarskiSet.{u}}
    (hA : A ≠ (∅ : TarskiSet.{u})) (hB : B ≠ (∅ : TarskiSet.{u}))
    (hF : isDoubleIndexedSet J A K F)
    (hf : FUNCT_2.isFunctionOf f A B) :
    isDoubleIndexedSet J B K (PBOOLE.msComp (constMSFun J f) F) := by
  have h1 := reg_constMSFun (J := J) hf
  exact MSUALG_3.msComp_isMSFunOf hF h1
    (fun j hj => by rw [FUNCOP_1.th7 hj]; exact hA)
    (fun j hj => by rw [FUNCOP_1.th7 hj]; exact hB)

/-- WAYBEL_5:Th32. -/
theorem th32 {J A B K F f : TarskiSet.{u}}
    (hA : A ≠ (∅ : TarskiSet.{u})) (hB : B ≠ (∅ : TarskiSet.{u}))
    (hF : isDoubleIndexedSet J A K F)
    (hf : FUNCT_2.isFunctionOf f A B) :
    FUNCT_6.doms (PBOOLE.msComp (constMSFun J f) F) = FUNCT_6.doms F := by
  have hG := th31 hA hB hF hf
  have h1 : PBOOLE.isManySortedSet J F := hF.1
  have h2 : PBOOLE.isManySortedSet J (constMSFun J f) :=
    ⟨FUNCOP_1.mapsTo_isFunction J f, (FUNCOP_1.th13 J f).1⟩
  have hth2 := MSUALG_3.th2 h1 h2
  apply FUNCT_1.th2 (FUNCT_6.doms_isFunction _) (FUNCT_6.doms_isFunction _)
  · rw [FUNCT_6.th59 (doubleIndexed_dom hG).1 (doubleIndexed_fy hG),
        FUNCT_6.th59 (doubleIndexed_dom hF).1 (doubleIndexed_fy hF),
        (doubleIndexed_dom hG).2, (doubleIndexed_dom hF).2]
  · intro j hj
    have hjJ : j ∈ J := by
      rwa [FUNCT_6.th59 (doubleIndexed_dom hG).1 (doubleIndexed_fy hG),
           (doubleIndexed_dom hG).2] at hj
    have hjG : j ∈ RELAT_1.dom (PBOOLE.msComp (constMSFun J f) F) := by rw [(doubleIndexed_dom hG).2]; exact hjJ
    have hjF : j ∈ RELAT_1.dom F := (doubleIndexed_dom hF).2 ▸ hjJ
    rw [doms_apply_dom (doubleIndexed_dom hG).1 (doubleIndexed_fy hG) hjG,
        doms_apply_dom (doubleIndexed_dom hF).1 (doubleIndexed_fy hF) hjF,
        FUNCT_2.functionOf_dom_eq (th6 hG hjJ) hB,
        FUNCT_2.functionOf_dom_eq (th6 hF hjJ) hA]

/-- WAYBEL_5 Theorem 2.7 (iii). -/
theorem thm27_iii {L S : ORDERS_2.RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLat : WAYBEL_0.isLATTICE L) (hc : LATTICE3.isCompletePoset L)
    (hcont : WAYBEL_3.isContinuous L)
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hSP : ORDERS_2.isPoset S)
    {g : TarskiSet.{u}}
    (hg : FUNCT_2.isFunctionOf g L.carrier S.carrier)
    (hip : WAYBEL_0.isInfsPreserving L S g)
    (hdsp : WAYBEL_0.isDirectedSupsPreserving L S g)
    (honto : FUNCT_2.isOnto g S.carrier) :
    WAYBEL_0.isLATTICE S ∧ LATTICE3.isCompletePoset S ∧ WAYBEL_3.isContinuous S := by
  have hP : ORDERS_2.isPoset L := hLat.2.2
  obtain ⟨hSLat, hSc⟩ := th29 hP hc hSne hSP hg hip honto
  refine ⟨hSLat, hSc, ?_⟩
  have hLne' : L.carrier ≠ (∅ : TarskiSet.{u}) := hLne
  have hSne' : S.carrier ≠ (∅ : TarskiSet.{u}) := hSne
  obtain ⟨d, hd, hgal, _⟩ := WAYBEL_1.th14 hLne hSne hP hSP hc hg hip
  have hd_mono : ORDERS_3.isMonotone S L d := ((WAYBEL_1.th8 hg hd).mp hgal).2.1
  have hgd : ∀ t, t ∈ S.carrier → FUNCT_1.apply g (FUNCT_1.apply d t) = t := by
    intro t ht
    have hmin := WAYBEL_1.th22 hLne hSne hP hSP hg hd hgal honto ht
    have hmem : FUNCT_1.apply d t ∈ RELAT_1.invimage g (TARSKI.singleton t) := hmin.2.1 ▸ hmin.2.2
    obtain ⟨y, hpair, hy⟩ := (RELAT_1.def14 g (TARSKI.singleton t) _).mp hmem
    have hyt : y = t := (TARSKI.def1 t y).mp hy
    have hgy := ((FUNCT_1.th1 hg.1.1.2).mp hpair).2
    exact hgy.symm.trans hyt
  apply lm9 hSne hSLat hSc
  intro J K F hJ hFS hKne hdirS
  let dF := PBOOLE.msComp (constMSFun J d) F
  have hdF : isDoubleIndexedSet J L.carrier K dF := th31 hSne' hLne' hFS hd
  have h1 : PBOOLE.isManySortedSet J F := hFS.1
  have h2 : PBOOLE.isManySortedSet J (constMSFun J d) :=
    ⟨FUNCOP_1.mapsTo_isFunction J d, (FUNCOP_1.th13 J d).1⟩
  have hth2 := MSUALG_3.th2 h1 h2
  have hdF_j : ∀ j, j ∈ J → FUNCT_1.apply dF j = RELAT_1.comp (FUNCT_1.apply F j) d := by
    intro j hj
    rw [hth2.2 j hj, constMSFun, FUNCOP_1.th7 hj]
  have hdF_apply : ∀ j k, j ∈ J → k ∈ FUNCT_1.apply K j →
      FUNCT_1.apply (FUNCT_1.apply dF j) k =
        FUNCT_1.apply d (FUNCT_1.apply (FUNCT_1.apply F j) k) := by
    intro j k hj hk
    rw [hdF_j j hj]
    have hFj := th6 hFS hj
    exact comp_apply hSne' hLne' hFj hd hk
  have hdF_rng : ∀ j, j ∈ J →
      RELAT_1.rng (FUNCT_1.apply dF j) = RELAT_1.image d (RELAT_1.rng (FUNCT_1.apply F j)) := by
    intro j hj
    have hFj := th6 hFS hj
    have hdFj := th6 hdF hj
    apply TARSKI.extensionality; intro y; constructor
    · intro hy
      obtain ⟨k, hkdom, rfl⟩ := (FUNCT_1.def3 hdFj.1.1.2).mp hy
      have hkK : k ∈ FUNCT_1.apply K j := (FUNCT_2.functionOf_dom_eq hdFj hLne') ▸ hkdom
      rw [hdF_apply j k hj hkK]
      have hfkS : FUNCT_1.apply (FUNCT_1.apply F j) k ∈ S.carrier :=
        apply_mem_of_functionOf hFj hSne' hkK
      exact (RELAT_1.def13 d _ _).mpr
        ⟨FUNCT_1.apply (FUNCT_1.apply F j) k,
         (FUNCT_1.th1 hd.1.1.2).mpr ⟨(FUNCT_2.functionOf_dom_eq hd hLne') ▸ hfkS, rfl⟩,
         (FUNCT_1.def3 hFj.1.1.2).mpr ⟨k, (FUNCT_2.functionOf_dom_eq hFj hSne') ▸ hkK, rfl⟩⟩
    · intro hy
      obtain ⟨s, hsdpair, hsR⟩ := (RELAT_1.def13 d _ y).mp hy
      obtain ⟨k, hkdom, rfl⟩ := (FUNCT_1.def3 hFj.1.1.2).mp hsR
      have hkK : k ∈ FUNCT_1.apply K j := (FUNCT_2.functionOf_dom_eq hFj hSne') ▸ hkdom
      have hyeq : y = FUNCT_1.apply d (FUNCT_1.apply (FUNCT_1.apply F j) k) :=
        ((FUNCT_1.th1 hd.1.1.2).mp hsdpair).2
      rw [hyeq, ← hdF_apply j k hj hkK]
      exact (FUNCT_1.def3 hdFj.1.1.2).mpr ⟨k, (FUNCT_2.functionOf_dom_eq hdFj hLne') ▸ hkK, rfl⟩
  have hdF_dir : ∀ j, j ∈ J → WAYBEL_0.isDirected L (RELAT_1.rng (FUNCT_1.apply dF j)) := by
    intro j hj x y _ _ hxR hyR
    rw [hdF_rng j hj] at hxR hyR ⊢
    obtain ⟨sx, hsxP, hsxR⟩ := (RELAT_1.def13 d _ x).mp hxR
    obtain ⟨sy, hsyP, hsyR⟩ := (RELAT_1.def13 d _ y).mp hyR
    have hFj := th6 hFS hj
    have hsxS := rng_sub_codomain hFj sx hsxR
    have hsyS := rng_sub_codomain hFj sy hsyR
    have hxeq : x = FUNCT_1.apply d sx := ((FUNCT_1.th1 hd.1.1.2).mp hsxP).2
    have hyeq : y = FUNCT_1.apply d sy := ((FUNCT_1.th1 hd.1.1.2).mp hsyP).2
    obtain ⟨sz, hszS, hszR, hxz, hyz⟩ := hdirS j hj sx sy hsxS hsyS hsxR hsyR
    refine ⟨FUNCT_1.apply d sz, apply_mem_of_functionOf hd hLne' hszS,
      (RELAT_1.def13 d _ _).mpr ⟨sz, (FUNCT_1.th1 hd.1.1.2).mpr ⟨(FUNCT_2.functionOf_dom_eq hd hLne') ▸ hszS, rfl⟩, hszR⟩,
      hxeq ▸ hd_mono sx sz hsxS hszS hxz, hyeq ▸ hd_mono sy sz hsyS hszS hyz⟩
  have hmainL := lm8 hLne hc hP hcont hdF hKne hdF_dir
  have hg_img_d : ∀ A, A ⊆ S.carrier → RELAT_1.image g (RELAT_1.image d A) = A := by
    intro A hA
    apply TARSKI.extensionality; intro s; constructor
    · intro hs
      obtain ⟨l, hlg, hlD⟩ := (RELAT_1.def13 g _ s).mp hs
      obtain ⟨t, htd, htA⟩ := (RELAT_1.def13 d A l).mp hlD
      have hl_eq : l = FUNCT_1.apply d t := ((FUNCT_1.th1 hd.1.1.2).mp htd).2
      have hs_eq : s = FUNCT_1.apply g l := ((FUNCT_1.th1 hg.1.1.2).mp hlg).2
      rw [hs_eq, hl_eq, hgd t (hA t htA)]
      exact htA
    · intro hs
      have hsS := hA s hs
      have hdsL := apply_mem_of_functionOf hd hLne' hsS
      exact (RELAT_1.def13 g _ s).mpr
        ⟨FUNCT_1.apply d s,
         (FUNCT_1.th1 hg.1.1.2).mpr ⟨(FUNCT_2.functionOf_dom_eq hg hSne') ▸ hdsL, (hgd s hsS).symm⟩,
         (RELAT_1.def13 d A _).mpr ⟨s, (FUNCT_1.th1 hd.1.1.2).mpr ⟨(FUNCT_2.functionOf_dom_eq hd hLne') ▸ hsS, rfl⟩, hs⟩⟩
  have hSups_subL : RELAT_1.rng (Sups dF L) ⊆ L.carrier := rng_sub_codomain (def1 hLne hc hP.2.2).1
  have hpres_inf_Sups := hip _ hSups_subL (YELLOW_0.th17 hc hP.2.2 _).2
  have hg_Sups_img : RELAT_1.image g (RELAT_1.rng (Sups dF L)) = RELAT_1.rng (Sups F S) := by
    apply TARSKI.extensionality; intro s; constructor
    · intro hs
      obtain ⟨l, hlg, hlR⟩ := (RELAT_1.def13 g _ s).mp hs
      have hs_eq : s = FUNCT_1.apply g l := ((FUNCT_1.th1 hg.1.1.2).mp hlg).2
      obtain ⟨j, hjdom, rfl⟩ := th13.1.mp hlR
      have hjJ : j ∈ J := (doubleIndexed_dom hdF).2 ▸ hjdom
      have hFj := th6 hFS hjJ
      have hdFj := th6 hdF hjJ
      have hrng_ne : RELAT_1.rng (FUNCT_1.apply dF j) ≠ (∅ : TarskiSet.{u}) := by
        obtain ⟨k0, hk0⟩ := XBOOLE_0.th7 (hKne j hjJ)
        intro he
        exact not_mem_empty _ (he ▸ (FUNCT_1.def3 hdFj.1.1.2).mpr
          ⟨k0, (FUNCT_2.functionOf_dom_eq hdFj hLne') ▸ hk0, rfl⟩)
      have hpres := hdsp _ (rng_sub_codomain hdFj) hrng_ne (hdF_dir j hjJ) (YELLOW_0.th17 hc hP.2.2 _).1
      have hseq : s = YELLOW_0.sup (RELAT_1.rng (FUNCT_1.apply F j)) S := by
        rw [hs_eq, ← hpres.2, hdF_rng j hjJ, hg_img_d _ (rng_sub_codomain hFj)]
      exact th13.1.mpr ⟨j, (doubleIndexed_dom hFS).2 ▸ hjJ, hseq⟩
    · intro hs
      obtain ⟨j, hjdom, rfl⟩ := th13.1.mp hs
      have hjJ : j ∈ J := (doubleIndexed_dom hFS).2 ▸ hjdom
      have hFj := th6 hFS hjJ
      have hdFj := th6 hdF hjJ
      have hrng_ne : RELAT_1.rng (FUNCT_1.apply dF j) ≠ (∅ : TarskiSet.{u}) := by
        obtain ⟨k0, hk0⟩ := XBOOLE_0.th7 (hKne j hjJ)
        intro he
        exact not_mem_empty _ (he ▸ (FUNCT_1.def3 hdFj.1.1.2).mpr
          ⟨k0, (FUNCT_2.functionOf_dom_eq hdFj hLne') ▸ hk0, rfl⟩)
      have hpres := hdsp _ (rng_sub_codomain hdFj) hrng_ne (hdF_dir j hjJ) (YELLOW_0.th17 hc hP.2.2 _).1
      have hsupL_mem : YELLOW_0.sup (RELAT_1.rng (FUNCT_1.apply dF j)) L ∈ L.carrier :=
        (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 _).1).1
      have hval : FUNCT_1.apply g (YELLOW_0.sup (RELAT_1.rng (FUNCT_1.apply dF j)) L) =
          YELLOW_0.sup (RELAT_1.rng (FUNCT_1.apply F j)) S := by
        rw [← hpres.2, hdF_rng j hjJ, hg_img_d _ (rng_sub_codomain hFj)]
      exact (RELAT_1.def13 g _ _).mpr
        ⟨YELLOW_0.sup (RELAT_1.rng (FUNCT_1.apply dF j)) L,
         (FUNCT_1.th1 hg.1.1.2).mpr ⟨(FUNCT_2.functionOf_dom_eq hg hSne') ▸ hsupL_mem, hval.symm⟩,
         th13.1.mpr ⟨j, (doubleIndexed_dom hdF).2 ▸ hjJ, rfl⟩⟩
  have hLHS : YELLOW_0.inf (RELAT_1.rng (Sups F S)) S =
      FUNCT_1.apply g (YELLOW_0.inf (RELAT_1.rng (Sups dF L)) L) := by
    rw [← hg_Sups_img, hpres_inf_Sups.2]
  have hInfs_subL : RELAT_1.rng (Infs (FUNCT_6.Frege dF) L) ⊆ L.carrier :=
    rng_sub_codomain (def2 hc hP.2.2).1
  have hdom_Fr_eq : RELAT_1.dom (FUNCT_6.Frege dF) = RELAT_1.dom (FUNCT_6.Frege F) := by
    rw [(FUNCT_6.def7 dF).1, (FUNCT_6.def7 F).1, th32 hSne' hLne' hFS hd]
  have hInfs_neL : RELAT_1.rng (Infs (FUNCT_6.Frege dF) L) ≠ (∅ : TarskiSet.{u}) := by
    let f0 := mkFun J (fun j => open Classical in if hj : j ∈ J then Classical.choose (XBOOLE_0.th7 (hKne j hj)) else (∅ : TarskiSet.{u}))
    have hf0dom : f0 ∈ RELAT_1.dom (FUNCT_6.Frege dF) := by
      rw [(FUNCT_6.def7 dF).1]
      apply (CARD_3.def5 (FUNCT_6.doms_isFunction dF) f0).mpr
      refine ⟨f0, (mkFun_spec _ _).1, rfl, ?_, ?_⟩
      · rw [FUNCT_6.th59 (doubleIndexed_dom hdF).1 (doubleIndexed_fy hdF),
            (doubleIndexed_dom hdF).2, (mkFun_spec _ _).2.1]
      · intro j hj
        have hjJ : j ∈ J := by
          rwa [FUNCT_6.th59 (doubleIndexed_dom hdF).1 (doubleIndexed_fy hdF),
               (doubleIndexed_dom hdF).2] at hj
        rw [doms_apply_dom (doubleIndexed_dom hdF).1 (doubleIndexed_fy hdF)
              ((doubleIndexed_dom hdF).2 ▸ hjJ),
            FUNCT_2.functionOf_dom_eq (th6 hdF hjJ) hLne',
            (mkFun_spec _ _).2.2 j hjJ, dite_eq_left hjJ]
        exact Classical.choose_spec (XBOOLE_0.th7 (hKne j hjJ))
    intro he
    exact not_mem_empty _ (he ▸ th13.2.mpr ⟨f0, hf0dom, rfl⟩)
  have hInfs_dirL : WAYBEL_0.isDirected L (RELAT_1.rng (Infs (FUNCT_6.Frege dF) L)) :=
    th27 hLne hP hc hdF hdF_dir
  have hpres_sup_Infs := hdsp _ hInfs_subL hInfs_neL hInfs_dirL (YELLOW_0.th17 hc hP.2.2 _).1
  have hFr_rng : ∀ f, f ∈ RELAT_1.dom (FUNCT_6.Frege F) →
      RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege dF) f) =
        RELAT_1.image d (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege F) f)) := by
    intro f hfdom
    have hfdom' : f ∈ RELAT_1.dom (FUNCT_6.Frege dF) := hdom_Fr_eq.symm ▸ hfdom
    have hff := frege_dom_isFunction (doubleIndexed_dom hFS).1 hfdom
    have h1F := th10 hFS hff hfdom
    have h1dF := th10 hdF hff hfdom'
    apply TARSKI.extensionality; intro y; constructor
    · intro hy
      obtain ⟨j, hjdom, rfl⟩ := (FUNCT_1.def3 h1dF.1.1.2).mp hy
      have hjJ : j ∈ J := (FUNCT_2.functionOf_dom_eq h1dF hLne') ▸ hjdom
      have hfjK := lm6 hSne' hFS hff hfdom hjJ
      rw [(lm5 hdF hff hfdom' hjJ).1, hdF_apply j _ hjJ hfjK, ← (lm5 hFS hff hfdom hjJ).1]
      have hvalS : FUNCT_1.apply (FUNCT_1.apply (FUNCT_6.Frege F) f) j ∈ S.carrier :=
        apply_mem_of_functionOf h1F hSne' hjJ
      exact (RELAT_1.def13 d _ _).mpr
        ⟨FUNCT_1.apply (FUNCT_1.apply (FUNCT_6.Frege F) f) j,
         (FUNCT_1.th1 hd.1.1.2).mpr ⟨(FUNCT_2.functionOf_dom_eq hd hLne') ▸ hvalS, rfl⟩,
         (FUNCT_1.def3 h1F.1.1.2).mpr ⟨j, (FUNCT_2.functionOf_dom_eq h1F hSne') ▸ hjJ, rfl⟩⟩
    · intro hy
      obtain ⟨s, hsdpair, hsR⟩ := (RELAT_1.def13 d _ y).mp hy
      obtain ⟨j, hjdom, rfl⟩ := (FUNCT_1.def3 h1F.1.1.2).mp hsR
      have hjJ : j ∈ J := (FUNCT_2.functionOf_dom_eq h1F hSne') ▸ hjdom
      have hfjK := lm6 hSne' hFS hff hfdom hjJ
      have hyeq : y = FUNCT_1.apply d (FUNCT_1.apply (FUNCT_1.apply (FUNCT_6.Frege F) f) j) :=
        ((FUNCT_1.th1 hd.1.1.2).mp hsdpair).2
      rw [hyeq, (lm5 hFS hff hfdom hjJ).1, ← hdF_apply j _ hjJ hfjK, ← (lm5 hdF hff hfdom' hjJ).1]
      exact (FUNCT_1.def3 h1dF.1.1.2).mpr ⟨j, (FUNCT_2.functionOf_dom_eq h1dF hLne') ▸ hjJ, rfl⟩
  have hg_Infs_img : RELAT_1.image g (RELAT_1.rng (Infs (FUNCT_6.Frege dF) L)) =
      RELAT_1.rng (Infs (FUNCT_6.Frege F) S) := by
    apply TARSKI.extensionality; intro s; constructor
    · intro hs
      obtain ⟨l, hlg, hlR⟩ := (RELAT_1.def13 g _ s).mp hs
      have hs_eq : s = FUNCT_1.apply g l := ((FUNCT_1.th1 hg.1.1.2).mp hlg).2
      obtain ⟨f, hfdom', rfl⟩ := th13.2.mp hlR
      have hfdom : f ∈ RELAT_1.dom (FUNCT_6.Frege F) := hdom_Fr_eq ▸ hfdom'
      have hff := frege_dom_isFunction (doubleIndexed_dom hFS).1 hfdom
      have h1F := th10 hFS hff hfdom
      have h1dF := th10 hdF hff hfdom'
      have hpres := hip _ (rng_sub_codomain h1dF) (YELLOW_0.th17 hc hP.2.2 _).2
      have hseq : s = YELLOW_0.inf (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege F) f)) S := by
        rw [hs_eq, ← hpres.2, hFr_rng f hfdom, hg_img_d _ (rng_sub_codomain h1F)]
      exact th13.2.mpr ⟨f, hfdom, hseq⟩
    · intro hs
      obtain ⟨f, hfdom, rfl⟩ := th13.2.mp hs
      have hfdom' : f ∈ RELAT_1.dom (FUNCT_6.Frege dF) := hdom_Fr_eq.symm ▸ hfdom
      have hff := frege_dom_isFunction (doubleIndexed_dom hFS).1 hfdom
      have h1F := th10 hFS hff hfdom
      have h1dF := th10 hdF hff hfdom'
      have hpres := hip _ (rng_sub_codomain h1dF) (YELLOW_0.th17 hc hP.2.2 _).2
      have hinfL_mem : YELLOW_0.inf (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege dF) f)) L ∈ L.carrier :=
        (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 _).2).1
      have hval : FUNCT_1.apply g (YELLOW_0.inf (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege dF) f)) L) =
          YELLOW_0.inf (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege F) f)) S := by
        rw [← hpres.2, hFr_rng f hfdom, hg_img_d _ (rng_sub_codomain h1F)]
      exact (RELAT_1.def13 g _ _).mpr
        ⟨YELLOW_0.inf (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege dF) f)) L,
         (FUNCT_1.th1 hg.1.1.2).mpr ⟨(FUNCT_2.functionOf_dom_eq hg hSne') ▸ hinfL_mem, hval.symm⟩,
         th13.2.mpr ⟨f, hfdom', rfl⟩⟩
  have hRHS : YELLOW_0.sup (RELAT_1.rng (Infs (FUNCT_6.Frege F) S)) S =
      FUNCT_1.apply g (YELLOW_0.sup (RELAT_1.rng (Infs (FUNCT_6.Frege dF) L)) L) := by
    rw [← hg_Infs_img, hpres_sup_Infs.2]
  rw [hLHS, hRHS, hmainL]

end WAYBEL_5
