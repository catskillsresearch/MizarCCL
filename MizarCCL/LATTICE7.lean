module
public import MizarCCL.WAYBEL31
public import MizarCCL.COHSP_1

@[expose] public section

/-!
# LATTICE7 — Representation Theorem For Finite Distributive Lattices

Full 1-to-1 Lean 4 translation of Mizar MML article LATTICE7
("Representation Theorem For Finite Distributive Lattices").
-/

namespace LATTICE7

universe u

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem mem_ne {A x : TarskiSet.{u}} (h : x ∈ A) : A ≠ (∅ : TarskiSet.{u}) :=
  fun he => not_mem_empty x (he ▸ h)

/-- LATTICE7:def 1 — inclusion between subsets expressed using elements of the structure. -/
theorem def1 {L : STRUCT_0.OneSorted.{u}} {A B : TarskiSet.{u}} (hA : A ⊆ L.carrier) :
    A ⊆ B ↔ ∀ x, x ∈ L.carrier → x ∈ A → x ∈ B :=
  ⟨fun h x _ hx => h x hx, fun h x hx => h x (hA x hx) hx⟩

private theorem elem {L : ORDERS_2.RelStr.{u}} {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    STRUCT_0.isElement x L.toOneSorted :=
  Or.inr ⟨fun h => h ⟨x, hx⟩, hx⟩

private theorem lattice_nonempty {L : ORDERS_2.RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) :
    L.carrier ≠ (∅ : TarskiSet.{u}) := hL.1.1

/-- Cluster registration: every lattice has a non-empty chain. -/
theorem reg_exists_nonempty_chain {L : ORDERS_2.RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) :
    ∃ C, ORDERS_2.isChain L C ∧ C ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 (lattice_nonempty hL)
  exact ⟨TARSKI.singleton x,
    ORDERS_2.th8 hL.2.2.1 (lattice_nonempty hL) (elem hx),
    mem_ne ((TARSKI.def1 x x).mpr rfl)⟩

/-- LATTICE7:def 2 — a chain from x to y. -/
def isChainBetween (L : ORDERS_2.RelStr.{u}) (x y C : TarskiSet.{u}) : Prop :=
  ORDERS_2.isChain L C ∧ x ∈ C ∧ y ∈ C ∧
    ∀ z, z ∈ L.carrier → z ∈ C → ORDERS_2.le L x z ∧ ORDERS_2.le L z y

theorem th1 {L : ORDERS_2.RelStr.{u}} {x y : TarskiSet.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hxy : ORDERS_2.le L x y) : isChainBetween L x y (TARSKI.upair x y) := by
  have hP := hL.2.2
  refine ⟨(ORDERS_2.th9 hP.1 (lattice_nonempty hL) (elem hx) (elem hy)).mpr (Or.inl hxy),
    (TARSKI.def2 _ _ _).mpr (Or.inl rfl), (TARSKI.def2 _ _ _).mpr (Or.inr rfl), ?_⟩
  intro z _ hz
  rcases (TARSKI.def2 _ _ _).mp hz with rfl | rfl
  · exact ⟨hP.1 _ hx, hxy⟩
  · exact ⟨hxy, hP.1 _ hy⟩

private theorem finite_lower {L : ORDERS_2.RelStr.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier) :
    YELLOW_0.isLowerBounded L :=
  YELLOW11.finite_semilattice_isLowerBounded hL.1.1 ⟨hL.1, hL.2.2⟩ hf

private theorem bottom_mem {L : ORDERS_2.RelStr.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier) :
    YELLOW_0.Bottom L ∈ L.carrier :=
  (YELLOW_0.def9 (YELLOW_0.th42 (finite_lower hL hf) hL.2.2.2.2).1).1

private theorem bottom_le {L : ORDERS_2.RelStr.{u}} {x : TarskiSet.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier) (hx : x ∈ L.carrier) :
    ORDERS_2.le L (YELLOW_0.Bottom L) x :=
  YELLOW_0.th44 (finite_lower hL hf) hL.2.2.2.2 hx

private theorem card_total (X Y : TarskiSet.{u}) :
    CARD_1.card X ⊆ CARD_1.card Y ∨ CARD_1.card Y ⊆ CARD_1.card X := by
  have hx := CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X)
  have hy := CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal Y)
  rcases ORDINAL1.th14 hx hy with h | h | h
  · exact Or.inl (hy.1 _ h)
  · exact Or.inl (h ▸ fun _ hz => hz)
  · exact Or.inr (hx.1 _ h)

private theorem finite_max_by {A : TarskiSet.{u}} (hA : FINSET_1.isFinite A)
    (hne : A ≠ (∅ : TarskiSet.{u})) (F : TarskiSet.{u} → TarskiSet.{u}) :
    ∃ m, m ∈ A ∧ ∀ x, x ∈ A → CARD_1.card (F x) ⊆ CARD_1.card (F m) := by
  have hind : A ⊆ A →
      A = (∅ : TarskiSet.{u}) ∨
        ∃ m, m ∈ A ∧ ∀ x, x ∈ A → CARD_1.card (F x) ⊆ CARD_1.card (F m) := by
    apply FINSET_1.sch_Finite (A := A) (fun B => B ⊆ A →
      B = (∅ : TarskiSet.{u}) ∨
        ∃ m, m ∈ B ∧ ∀ x, x ∈ B → CARD_1.card (F x) ⊆ CARD_1.card (F m)) hA
    · intro _
      exact Or.inl rfl
    · intro a B _ _ ih hsub
      right
      have hBA : B ⊆ A := fun z hz => hsub z ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hz))
      have haU : a ∈ B ∪ TARSKI.singleton a :=
        (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
      rcases ih hBA with hB | ⟨m, hm, hmax⟩
      · refine ⟨a, haU, ?_⟩
        intro x hx
        rcases (XBOOLE_0.def3 _ _ _).mp hx with hxB | hxa
        · exact False.elim (not_mem_empty x (hB ▸ hxB))
        · rw [(TARSKI.def1 _ _).mp hxa]
      · rcases card_total (F a) (F m) with h | h
        · refine ⟨m, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hm), ?_⟩
          intro x hx
          rcases (XBOOLE_0.def3 _ _ _).mp hx with hxB | hxa
          · exact hmax x hxB
          · rw [(TARSKI.def1 _ _).mp hxa]
            exact h
        · refine ⟨a, haU, ?_⟩
          intro x hx
          rcases (XBOOLE_0.def3 _ _ _).mp hx with hxB | hxa
          · exact fun z hz => h z (hmax x hxB z hz)
          · rw [(TARSKI.def1 _ _).mp hxa]
  exact (hind (fun _ h => h)).resolve_left hne

private theorem exists_height {L : ORDERS_2.RelStr.{u}} {x : TarskiSet.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier) (hx : x ∈ L.carrier) :
    ∃ h, (∃ A, isChainBetween L (YELLOW_0.Bottom L) x A ∧ h = CARD_1.card A) ∧
      ∀ A, isChainBetween L (YELLOW_0.Bottom L) x A → CARD_1.card A ⊆ h := by
  let S := AXIOMS.sep (ZFMISC_1.bool L.carrier) (isChainBetween L (YELLOW_0.Bottom L) x)
  have hpair := th1 hL (bottom_mem hL hf) hx (bottom_le hL hf hx)
  have hSn : S ≠ (∅ : TarskiSet.{u}) :=
    mem_ne ((AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hpair.1.1, hpair⟩)
  have hSf : FINSET_1.isFinite S :=
    FINSET_1.subset_isFinite (fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1)
      (FINSET_1.bool_isFinite hf)
  obtain ⟨m, hm, hmax⟩ := finite_max_by hSf hSn (fun A => A)
  refine ⟨CARD_1.card m, ⟨m, ((AXIOMS.sep_iff _ _ _).mp hm).2, rfl⟩, ?_⟩
  intro A hA
  exact hmax A ((AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hA.1.1, hA⟩)

/-- LATTICE7:def 3 — the cardinality of a longest chain from the bottom to x. -/
noncomputable def height (L : ORDERS_2.RelStr.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  @dite TarskiSet.{u}
    (∃ h, (∃ A, isChainBetween L (YELLOW_0.Bottom L) x A ∧ h = CARD_1.card A) ∧
      ∀ A, isChainBetween L (YELLOW_0.Bottom L) x A → CARD_1.card A ⊆ h)
    (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => ∅)

theorem def3 {L : ORDERS_2.RelStr.{u}} {x : TarskiSet.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier) (hx : x ∈ L.carrier) :
    (∃ A, isChainBetween L (YELLOW_0.Bottom L) x A ∧ height L x = CARD_1.card A) ∧
      ∀ A, isChainBetween L (YELLOW_0.Bottom L) x A → CARD_1.card A ⊆ height L x := by
  unfold height
  rw [dite_eq_left (exists_height hL hf hx)]
  exact Classical.choose_spec (exists_height hL hf hx)

private theorem height_cardinal {L : ORDERS_2.RelStr.{u}} {x : TarskiSet.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier) (hx : x ∈ L.carrier) :
    CARD_1.isCardinal (height L x) := by
  obtain ⟨⟨A, _, hA⟩, _⟩ := def3 hL hf hx
  rw [hA]
  exact CARD_1.card_isCardinal A

theorem th2 {L : ORDERS_2.RelStr.{u}} {a b : TarskiSet.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier)
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hab : ORDERS_2.lt L a b) :
    height L a ∈ height L b := by
  have hP := hL.2.2
  obtain ⟨⟨A, hA, hAh⟩, _⟩ := def3 hL hf ha
  let C := A ∪ TARSKI.singleton b
  have hAC : A ⊆ C := fun _ hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inl hz)
  have hbC : b ∈ C := (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
  have hbA : b ∉ A := by
    intro h
    exact hab.2 (hP.2.2 a b ha hb hab.1 (hA.2.2.2 b hb h).2)
  have hAL : A ⊆ L.carrier := hA.1.1
  have hCL : C ⊆ L.carrier := by
    intro z hz
    rcases (XBOOLE_0.def3 _ _ _).mp hz with h | h
    · exact hAL z h
    · exact ((TARSKI.def1 _ _).mp h).symm ▸ hb
  have hzb : ∀ z, z ∈ A → ORDERS_2.le L z b :=
    fun z hz => hP.2.1 z a b (hAL z hz) ha hb (hA.2.2.2 z (hAL z hz) hz).2 hab.1
  have hC : isChainBetween L (YELLOW_0.Bottom L) b C := by
    refine ⟨⟨hCL, ?_⟩, hAC _ hA.2.1, hbC, ?_⟩
    · intro x y hx hy
      rcases (XBOOLE_0.def3 _ _ _).mp hx with hxA | hxb
      · rcases (XBOOLE_0.def3 _ _ _).mp hy with hyA | hyb
        · exact hA.1.2 x y hxA hyA
        · rw [(TARSKI.def1 _ _).mp hyb]
          exact Or.inl (hzb x hxA)
      · have ex := (TARSKI.def1 _ _).mp hxb
        subst x
        rcases (XBOOLE_0.def3 _ _ _).mp hy with hyA | hyb
        · exact Or.inr (hzb y hyA)
        · rw [(TARSKI.def1 _ _).mp hyb]
          exact Or.inl (hP.1 _ hb)
    · intro z hz hzC
      refine ⟨bottom_le hL hf hz, ?_⟩
      rcases (XBOOLE_0.def3 _ _ _).mp hzC with h | h
      · exact hzb z h
      · rw [(TARSKI.def1 _ _).mp h]
        exact hP.1 _ hb
  have hne : A ≠ C := fun he => hbA (he.symm ▸ hbC)
  have hlt := (CARD_2.th48 (FINSET_1.subset_isFinite hAL hf)
    (FINSET_1.subset_isFinite hCL hf) ⟨hAC, hne⟩).2
  have hCb := (def3 hL hf hb).2 C hC
  rw [hAh]
  exact hCb _ hlt

private theorem height_irrefl {L : ORDERS_2.RelStr.{u}} {x : TarskiSet.{u}} :
    height L x ∉ height L x := ORDINAL1.not_mem_self _

theorem th3 {L : ORDERS_2.RelStr.{u}} {C x y : TarskiSet.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier)
    (hC : ORDERS_2.isChain L C) (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hxC : x ∈ C) (hyC : y ∈ C) :
    ORDERS_2.lt L x y ↔ height L x ∈ height L y := by
  refine ⟨th2 hL hf hx hy, ?_⟩
  intro h
  by_cases he : x = y
  · subst y
    exact False.elim (height_irrefl h)
  · rcases hC.2 x y hxC hyC with hxy | hyx
    · exact ⟨hxy, he⟩
    · have h' := th2 hL hf hy hx ⟨hyx, Ne.symm he⟩
      have hsub := ((CARD_1.th3 (height_cardinal hL hf hx) (height_cardinal hL hf hy)).mp h).1
      exact False.elim (ORDINAL1.not_mem_self _ (hsub _ h'))

theorem th4 {L : ORDERS_2.RelStr.{u}} {C x y : TarskiSet.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier)
    (hC : ORDERS_2.isChain L C) (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hxC : x ∈ C) (hyC : y ∈ C) :
    x = y ↔ height L x = height L y := by
  refine ⟨fun h => h ▸ rfl, ?_⟩
  intro h
  rcases hC.2 x y hxC hyC with hxy | hyx
  · apply Classical.byContradiction
    intro he
    have := th2 hL hf hx hy ⟨hxy, he⟩
    rw [h] at this
    exact height_irrefl this
  · apply Classical.byContradiction
    intro he
    have := th2 hL hf hy hx ⟨hyx, Ne.symm he⟩
    rw [h] at this
    exact height_irrefl this

theorem th5 {L : ORDERS_2.RelStr.{u}} {C x y : TarskiSet.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier)
    (hC : ORDERS_2.isChain L C) (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hxC : x ∈ C) (hyC : y ∈ C) :
    ORDERS_2.le L x y ↔ height L x ⊆ height L y := by
  by_cases he : x = y
  · subst y
    exact ⟨fun _ _ hz => hz, fun _ => hL.2.2.1 _ hx⟩
  · constructor
    · intro h
      exact ((CARD_1.th3 (height_cardinal hL hf hx) (height_cardinal hL hf hy)).mp
        (th2 hL hf hx hy ⟨h, he⟩)).1
    · intro h
      have hne : height L x ≠ height L y :=
        fun heq => he ((th4 hL hf hC hx hy hxC hyC).mpr heq)
      exact ((th3 hL hf hC hx hy hxC hyC).mpr
        ((CARD_1.th3 (height_cardinal hL hf hx) (height_cardinal hL hf hy)).mpr ⟨h, hne⟩)).1

private theorem height_bottom {L : ORDERS_2.RelStr.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier) :
    height L (YELLOW_0.Bottom L) = CARD_1.num1 := by
  have hb := bottom_mem hL hf
  obtain ⟨⟨A, hA, he⟩, _⟩ := def3 hL hf hb
  have hAs : A = TARSKI.singleton (YELLOW_0.Bottom L) := by
    apply TARSKI.th1
    intro z
    rw [TARSKI.def1]
    constructor
    · intro hz
      have hzL := hA.1.1 z hz
      obtain ⟨h1, h2⟩ := hA.2.2.2 z hzL hz
      exact hL.2.2.2.2 z _ hzL hb h2 h1
    · intro hz
      exact hz ▸ hA.2.1
  rw [he, hAs, CARD_1.th30]

theorem th6 {L : ORDERS_2.RelStr.{u}} {x : TarskiSet.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier) (hx : x ∈ L.carrier) :
    height L x = CARD_1.num1 ↔ x = YELLOW_0.Bottom L := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    have hlt := th2 hL hf (bottom_mem hL hf) hx ⟨bottom_le hL hf hx, Ne.symm hne⟩
    rw [height_bottom hL hf, h] at hlt
    exact ORDINAL1.not_mem_self _ hlt
  · intro h
    rw [h]
    exact height_bottom hL hf

theorem th7 {L : ORDERS_2.RelStr.{u}} {x : TarskiSet.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier) (hx : x ∈ L.carrier) :
    CARD_1.num1 ⊆ height L x := by
  by_cases he : x = YELLOW_0.Bottom L
  · rw [he, height_bottom hL hf]
  · have hlt := th2 hL hf (bottom_mem hL hf) hx ⟨bottom_le hL hf hx, Ne.symm he⟩
    rw [height_bottom hL hf] at hlt
    exact (CARD_1.cardinal_isOrdinal (height_cardinal hL hf hx)).1 _ hlt

/-- LATTICE7 scheme LattInd — induction on a finite lattice. -/
theorem LattInd {L : ORDERS_2.RelStr.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier)
    (P : TarskiSet.{u} → Prop)
    (hstep : ∀ x, x ∈ L.carrier → (∀ b, b ∈ L.carrier → ORDERS_2.lt L b x → P b) → P x) :
    ∀ x, x ∈ L.carrier → P x := by
  intro x hx
  apply Classical.byContradiction
  intro hnot
  obtain ⟨m, _, ⟨y, hy, hym, hny⟩, hmin⟩ :=
    ORDINAL1.sch_OrdinalMin
      (fun c => ∃ y, y ∈ L.carrier ∧ height L y = c ∧ ¬ P y)
      ⟨height L x, CARD_1.cardinal_isOrdinal (height_cardinal hL hf hx), x, hx, rfl, hnot⟩
  apply hny
  apply hstep y hy
  intro b hb hby
  apply Classical.byContradiction
  intro hnb
  have hlt := th2 hL hf hb hy hby
  have hle := hmin (height L b) (CARD_1.cardinal_isOrdinal (height_cardinal hL hf hb))
    ⟨b, hb, rfl, hnb⟩
  rw [← hym] at hle
  exact ORDINAL1.not_mem_self _ (hle _ hlt)

private theorem finite_max_height {L : ORDERS_2.RelStr.{u}} {X : TarskiSet.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier)
    (hX : X ⊆ L.carrier) (hne : X ≠ (∅ : TarskiSet.{u})) :
    ∃ m, m ∈ X ∧ ∀ y, y ∈ X → height L y ⊆ height L m := by
  let F := fun x : TarskiSet.{u} => height L x
  obtain ⟨m, hm, hmax⟩ := finite_max_by (FINSET_1.subset_isFinite hX hf) hne F
  have hcard : ∀ x, x ∈ L.carrier → CARD_1.card (F x) = height L x := by
    intro x hx
    exact CARD_1.card_of_cardinal (height_cardinal hL hf hx)
  refine ⟨m, hm, ?_⟩
  intro y hy
  have h := hmax y hy
  rwa [hcard y (hX y hy), hcard m (hX m hm)] at h

theorem th8 {L : ORDERS_2.RelStr.{u}} {X : TarskiSet.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier)
    (hX : X ⊆ L.carrier) (hne : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ L.carrier ∧ x ∈ X ∧ ∀ y, y ∈ L.carrier → y ∈ X → ¬ ORDERS_2.lt L x y := by
  obtain ⟨m, hm, hmax⟩ := finite_max_height hL hf hX hne
  refine ⟨m, hX m hm, hm, ?_⟩
  intro y hy hyX hlt
  exact ORDINAL1.not_mem_self _ (hmax y hyX _ (th2 hL hf (hX m hm) hy hlt))

/-- LATTICE7:def 4 — x is covered by y. -/
def isCoveredBy (L : ORDERS_2.RelStr.{u}) (x y : TarskiSet.{u}) : Prop :=
  ORDERS_2.lt L x y ∧
    ¬ ∃ z, z ∈ L.carrier ∧ ORDERS_2.lt L x z ∧ ORDERS_2.lt L z y

private theorem exists_chainMax {L : ORDERS_2.RelStr.{u}} {A : TarskiSet.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier)
    (hA : ORDERS_2.isChain L A) (hne : A ≠ (∅ : TarskiSet.{u})) :
    ∃ m, m ∈ L.carrier ∧ (∀ x, x ∈ L.carrier → x ∈ A → ORDERS_2.le L x m) ∧ m ∈ A := by
  obtain ⟨m, hm, hmax⟩ := finite_max_height hL hf hA.1 hne
  refine ⟨m, hA.1 m hm, ?_, hm⟩
  intro x hx hxA
  exact (th5 hL hf hA hx (hA.1 m hm) hxA hm).mpr (hmax x hxA)

/-- LATTICE7:def 5 — the greatest element of a non-empty chain in a finite lattice. -/
noncomputable def chainMax (L : ORDERS_2.RelStr.{u}) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  @dite TarskiSet.{u}
    (∃ m, m ∈ L.carrier ∧ (∀ x, x ∈ L.carrier → x ∈ A → ORDERS_2.le L x m) ∧ m ∈ A)
    (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => ∅)

theorem def5 {L : ORDERS_2.RelStr.{u}} {A : TarskiSet.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier)
    (hA : ORDERS_2.isChain L A) (hne : A ≠ (∅ : TarskiSet.{u})) :
    chainMax L A ∈ L.carrier ∧
      (∀ x, x ∈ L.carrier → x ∈ A → ORDERS_2.le L x (chainMax L A)) ∧ chainMax L A ∈ A := by
  unfold chainMax
  rw [dite_eq_left (exists_chainMax hL hf hA hne)]
  exact Classical.choose_spec (exists_chainMax hL hf hA hne)

theorem th9 {L : ORDERS_2.RelStr.{u}} {y : TarskiSet.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier)
    (hy : y ∈ L.carrier) (hne : y ≠ YELLOW_0.Bottom L) :
    ∃ x, x ∈ L.carrier ∧ isCoveredBy L x y := by
  have hP := hL.2.2
  obtain ⟨⟨A, hA, hAh⟩, hmax⟩ := def3 hL hf hy
  let B := AXIOMS.sep A (fun z => z ≠ y)
  have hBA : B ⊆ A := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  have hAL : A ⊆ L.carrier := hA.1.1
  have hB : ORDERS_2.isChain L B :=
    ⟨fun z hz => hAL z (hBA z hz), fun a b ha hb => hA.1.2 a b (hBA a ha) (hBA b hb)⟩
  have hBn : B ≠ (∅ : TarskiSet.{u}) :=
    mem_ne ((AXIOMS.sep_iff _ _ _).mpr ⟨hA.2.1, Ne.symm hne⟩)
  obtain ⟨hx, hxmax, hxB⟩ := def5 hL hf hB hBn
  let x := chainMax L B
  have hxA : x ∈ A := hBA x hxB
  have hxy : x ≠ y := ((AXIOMS.sep_iff _ _ _).mp hxB).2
  refine ⟨x, hx, ⟨(hA.2.2.2 x hx hxA).2, hxy⟩, ?_⟩
  rintro ⟨z, hz, hxz, hzy⟩
  let C := A ∪ TARSKI.singleton z
  have hAC : A ⊆ C := fun _ h => (XBOOLE_0.def3 _ _ _).mpr (Or.inl h)
  have hzC : z ∈ C := (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
  have hcomp : ∀ a, a ∈ A → ORDERS_2.le L a z ∨ ORDERS_2.le L z a := by
    intro a ha
    by_cases hay : a = y
    · subst a
      exact Or.inr hzy.1
    · have haB : a ∈ B := (AXIOMS.sep_iff _ _ _).mpr ⟨ha, hay⟩
      exact Or.inl (hP.2.1 a x z (hAL a ha) hx hz (hxmax a (hAL a ha) haB) hxz.1)
  have hCL : C ⊆ L.carrier := by
    intro a ha
    rcases (XBOOLE_0.def3 _ _ _).mp ha with h | h
    · exact hAL a h
    · exact ((TARSKI.def1 _ _).mp h).symm ▸ hz
  have hC : isChainBetween L (YELLOW_0.Bottom L) y C := by
    refine ⟨⟨hCL, ?_⟩, hAC _ hA.2.1, hAC _ hA.2.2.1, ?_⟩
    · intro a b ha hb
      rcases (XBOOLE_0.def3 _ _ _).mp ha with haA | haz
      · rcases (XBOOLE_0.def3 _ _ _).mp hb with hbA | hbz
        · exact hA.1.2 a b haA hbA
        · rw [(TARSKI.def1 _ _).mp hbz]
          exact hcomp a haA
      · have ea := (TARSKI.def1 _ _).mp haz
        subst a
        rcases (XBOOLE_0.def3 _ _ _).mp hb with hbA | hbz
        · exact (hcomp b hbA).symm
        · rw [(TARSKI.def1 _ _).mp hbz]
          exact Or.inl (hP.1 _ hz)
    · intro a ha haC
      refine ⟨bottom_le hL hf ha, ?_⟩
      rcases (XBOOLE_0.def3 _ _ _).mp haC with h | h
      · exact (hA.2.2.2 a ha h).2
      · rw [(TARSKI.def1 _ _).mp h]
        exact hzy.1
  have hzA : z ∉ A := by
    intro h
    have hzB : z ∈ B := (AXIOMS.sep_iff _ _ _).mpr ⟨h, hzy.2⟩
    exact hxz.2 (hP.2.2 x z hx hz hxz.1 (hxmax z hz hzB))
  have hlt := (CARD_2.th48 (FINSET_1.subset_isFinite hAL hf)
    (FINSET_1.subset_isFinite hCL hf) ⟨hAC, fun he => hzA (he.symm ▸ hzC)⟩).2
  have hle := hmax C hC
  rw [hAh] at hle
  exact ORDINAL1.not_mem_self _ (hle _ hlt)

/-- LATTICE7:def 6 — join-irreducible elements other than the bottom. -/
noncomputable def JoinIRR (L : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun a => a ≠ YELLOW_0.Bottom L ∧
    ∀ b c, b ∈ L.carrier → c ∈ L.carrier →
      a = LATTICE3.posetJoin L b c → a = b ∨ a = c)

theorem def6 (L : ORDERS_2.RelStr.{u}) :
    JoinIRR L = AXIOMS.sep L.carrier (fun a => a ≠ YELLOW_0.Bottom L ∧
      ∀ b c, b ∈ L.carrier → c ∈ L.carrier →
        a = LATTICE3.posetJoin L b c → a = b ∨ a = c) := rfl

theorem th10 {L : ORDERS_2.RelStr.{u}} {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    x ∈ JoinIRR L ↔ x ≠ YELLOW_0.Bottom L ∧
      ∀ b c, b ∈ L.carrier → c ∈ L.carrier →
        x = LATTICE3.posetJoin L b c → x = b ∨ x = c := by
  rw [def6, AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

theorem th11 {L : ORDERS_2.RelStr.{u}} {x : TarskiSet.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier)
    (hx : x ∈ L.carrier) (hirr : x ∈ JoinIRR L) :
    ∃ z, z ∈ L.carrier ∧ ORDERS_2.lt L z x ∧
      ∀ y, y ∈ L.carrier → ORDERS_2.lt L y x → ORDERS_2.le L y z := by
  have hP := hL.2.2
  have hi := (th10 hx).mp hirr
  obtain ⟨z, hz, hcov⟩ := th9 hL hf hx hi.1
  refine ⟨z, hz, hcov.1, ?_⟩
  intro y hy hyx
  apply Classical.byContradiction
  intro hnot
  let Y := AXIOMS.sep L.carrier (fun g => ORDERS_2.lt L g x ∧ ¬ ORDERS_2.le L g z)
  have hYL : Y ⊆ L.carrier := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  have hyY : y ∈ Y := (AXIOMS.sep_iff _ _ _).mpr ⟨hy, hyx, hnot⟩
  obtain ⟨a, ha, haY, hmax⟩ := th8 hL hf hYL (mem_ne hyY)
  obtain ⟨hax, haz⟩ := ((AXIOMS.sep_iff _ _ _).mp haY).2
  let j := LATTICE3.posetJoin L a z
  have hj := LATTICE3.posetJoin_spec hL.2.1 ha hz
  have hjx : ORDERS_2.le L j x := hj.2.2.2 x hx hax.1 hcov.1.1
  have hjne : j ≠ x := by
    intro he
    rcases hi.2 a z ha hz he.symm with h | h
    · exact hax.2 h.symm
    · exact hcov.1.2 h.symm
  have hja : a ≠ j := by
    intro he
    have hzj : ORDERS_2.le L z j := hj.2.2.1
    have hzj' : z ≠ j := by
      intro h
      apply haz
      rw [he, ← h]
      exact hP.1 z hz
    exact hcov.2 ⟨j, hj.1, ⟨hzj, hzj'⟩, hjx, hjne⟩
  have hjz : ¬ ORDERS_2.le L j z :=
    fun h => haz (hP.2.1 a j z ha hj.1 hz hj.2.1 h)
  have hjY : j ∈ Y := (AXIOMS.sep_iff _ _ _).mpr ⟨hj.1, ⟨hjx, hjne⟩, hjz⟩
  exact hmax j hj.1 hjY ⟨hj.2.1, hja⟩

/-- The join-irreducible elements below a. -/
noncomputable def irrBelow (L : ORDERS_2.RelStr.{u}) (a : TarskiSet.{u}) : TarskiSet.{u} :=
  WAYBEL_0.downarrowPt L a ∩ JoinIRR L

private theorem irr_sub (L : ORDERS_2.RelStr.{u}) : JoinIRR L ⊆ L.carrier :=
  fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1

private theorem mem_irrBelow {L : ORDERS_2.RelStr.{u}} {a x : TarskiSet.{u}}
    (ha : a ∈ L.carrier) :
    x ∈ irrBelow L a ↔ x ∈ JoinIRR L ∧ ORDERS_2.le L x a := by
  rw [irrBelow, XBOOLE_0.def4]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, (WAYBEL_0.th17 ha (irr_sub L x h2)).mp h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(WAYBEL_0.th17 ha (irr_sub L x h1)).mpr h2, h1⟩

private theorem irrBelow_sub (L : ORDERS_2.RelStr.{u}) (a : TarskiSet.{u}) :
    irrBelow L a ⊆ L.carrier :=
  fun x hx => irr_sub L x ((XBOOLE_0.def4 _ _ _).mp hx).2

private theorem finite_complete {L : ORDERS_2.RelStr.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier) :
    LATTICE3.isCompletePoset L :=
  YELLOW11.finite_LATTICE_isComplete hL.1.1 hL hf

private theorem irrBelow_sup_le {L : ORDERS_2.RelStr.{u}} {a : TarskiSet.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier) (ha : a ∈ L.carrier) :
    ORDERS_2.le L (YELLOW_0.sup (irrBelow L a) L) a :=
  (YELLOW_0.def9 (YELLOW_0.th17 (finite_complete hL hf) hL.2.2.2.2 _).1).2.2.1 a ha
    (fun _ _ hx => ((mem_irrBelow ha).mp hx).2)

theorem lm1 {L : ORDERS_2.RelStr.{u}} {a : TarskiSet.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier)
    (hd : WAYBEL_1.isDistributive L) (ha : a ∈ L.carrier)
    (hind : ∀ b, b ∈ L.carrier → ORDERS_2.lt L b a → YELLOW_0.sup (irrBelow L b) L = b) :
    YELLOW_0.sup (irrBelow L a) L = a := by
  have hP := hL.2.2
  have hex := fun X => (YELLOW_0.th17 (finite_complete hL hf) hP.2.2 X).1
  have hs := YELLOW_0.def9 (hex (irrBelow L a))
  have hupper := irrBelow_sup_le hL hf ha
  by_cases hbot : a = YELLOW_0.Bottom L
  · have he : irrBelow L a = (∅ : TarskiSet.{u}) := by
      apply TARSKI.th1
      intro x
      rw [XBOOLE_0.empty_iff]
      constructor
      · intro hx
        obtain ⟨hxi, hxa⟩ := (mem_irrBelow ha).mp hx
        have hxL := irr_sub L x hxi
        have hb := bottom_le hL hf hxL
        rw [hbot] at hxa
        have heq := hP.2.2 x _ hxL (bottom_mem hL hf) hxa hb
        exact ((AXIOMS.sep_iff _ _ _).mp hxi).2.1 heq
      · exact False.elim
    rw [he, hbot]
    rfl
  · by_cases hirr : a ∈ JoinIRR L
    · have haI : a ∈ irrBelow L a := (mem_irrBelow ha).mpr ⟨hirr, hP.1 a ha⟩
      exact hP.2.2 _ _ hs.1 ha hupper (hs.2.1 a ha haI)
    · have hsplit : ∃ y z, y ∈ L.carrier ∧ z ∈ L.carrier ∧
          a = LATTICE3.posetJoin L y z ∧ a ≠ y ∧ a ≠ z := by
        apply Classical.byContradiction
        intro hnone
        apply hirr
        apply (th10 ha).mpr
        refine ⟨hbot, ?_⟩
        intro y z hy hz he
        apply Classical.byContradiction
        intro h
        exact hnone ⟨y, z, hy, hz, he, fun e => h (Or.inl e), fun e => h (Or.inr e)⟩
      obtain ⟨y, z, hy, hz, he, hay, haz⟩ := hsplit
      have hj := LATTICE3.posetJoin_spec hL.2.1 hy hz
      have hya : ORDERS_2.le L y a := he.symm ▸ hj.2.1
      have hza : ORDERS_2.le L z a := he.symm ▸ hj.2.2.1
      have hyI : irrBelow L y ⊆ irrBelow L a := by
        intro x hx
        obtain ⟨hxi, hxy⟩ := (mem_irrBelow hy).mp hx
        exact (mem_irrBelow ha).mpr
          ⟨hxi, hP.2.1 x y a (irr_sub L x hxi) hy ha hxy hya⟩
      have hzI : irrBelow L z ⊆ irrBelow L a := by
        intro x hx
        obtain ⟨hxi, hxz⟩ := (mem_irrBelow hz).mp hx
        exact (mem_irrBelow ha).mpr
          ⟨hxi, hP.2.1 x z a (irr_sub L x hxi) hz ha hxz hza⟩
      have hunion : irrBelow L a = irrBelow L y ∪ irrBelow L z := by
        apply TARSKI.th1
        intro x
        rw [XBOOLE_0.def3]
        constructor
        · intro hx
          obtain ⟨hxi, hxa⟩ := (mem_irrBelow ha).mp hx
          have hxL := irr_sub L x hxi
          let m := LATTICE3.posetMeet L x y
          let n := LATTICE3.posetMeet L x z
          have hm := LATTICE3.posetMeet_spec hL.1 hxL hy
          have hn := LATTICE3.posetMeet_spec hL.1 hxL hz
          have hmx := LATTICE3.posetMeet_spec hL.1 hxL ha
          have hmeq : LATTICE3.posetMeet L x a = x :=
            hP.2.2 _ _ hmx.1 hxL hmx.2.1 (hmx.2.2.2 x hxL (hP.1 x hxL) hxa)
          have hdist := hd x y z hxL hy hz
          rw [← he, hmeq] at hdist
          rcases ((th10 hxL).mp hxi).2 m n hm.1 hn.1 hdist with h | h
          · left
            apply (mem_irrBelow hy).mpr
            refine ⟨hxi, ?_⟩
            rw [h]
            exact hm.2.2.1
          · right
            apply (mem_irrBelow hz).mpr
            refine ⟨hxi, ?_⟩
            rw [h]
            exact hn.2.2.1
        · exact fun h => h.elim (hyI x) (hzI x)
      have hu : YELLOW_0.exSupOf (irrBelow L y ∪ irrBelow L z) L := hex _
      rw [hunion, YELLOW_0.th36 hP.2.2 hP.2.1 (hex _) (hex _) hu,
        hind y hy ⟨hya, Ne.symm hay⟩, hind z hz ⟨hza, Ne.symm haz⟩]
      exact he.symm

theorem th12 {L : ORDERS_2.RelStr.{u}} {x : TarskiSet.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier)
    (hd : WAYBEL_1.isDistributive L) (hx : x ∈ L.carrier) :
    YELLOW_0.sup (irrBelow L x) L = x :=
  LattInd hL hf (fun a => YELLOW_0.sup (irrBelow L a) L = a)
    (fun _ ha hind => lm1 hL hf hd ha hind) x hx

/-- LATTICE7:def 7 — the lower subsets of a relational structure. -/
noncomputable def LOWER (P : ORDERS_2.RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool P.carrier) (WAYBEL_0.isLower P)

theorem def7 (P : ORDERS_2.RelStr.{u}) (X : TarskiSet.{u}) :
    X ∈ LOWER P ↔ X ⊆ P.carrier ∧ WAYBEL_0.isLower P X := by
  rw [LOWER, AXIOMS.sep_iff, ZFMISC_1.def1]

private theorem sub_le {L : ORDERS_2.RelStr.{u}} {S x y : TarskiSet.{u}}
    (hx : x ∈ S) (hy : y ∈ S) :
    ORDERS_2.le (YELLOW_0.subrelstr L S) x y ↔ ORDERS_2.le L x y := by
  change TARSKI.pair x y ∈ WELLORD1.restrict2 L.InternalRel S ↔ TARSKI.pair x y ∈ L.InternalRel
  unfold WELLORD1.restrict2
  rw [XBOOLE_0.def4]
  exact ⟨fun h => h.1, fun h => ⟨h, ZFMISC_1.th87.mpr ⟨hx, hy⟩⟩⟩

private theorem empty_lower (P : ORDERS_2.RelStr.{u}) : (∅ : TarskiSet.{u}) ∈ LOWER P :=
  (def7 P _).mpr ⟨fun z hz => False.elim (not_mem_empty z hz),
    fun x _ _ _ hx _ => False.elim (not_mem_empty x hx)⟩

theorem th13 {L : ORDERS_2.RelStr.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier)
    (hd : WAYBEL_1.isDistributive L) :
    ∃ r, FUNCT_2.isFunctionOf r L.carrier
        (YELLOW_1.InclPoset (LOWER (YELLOW_0.subrelstr L (JoinIRR L)))).carrier ∧
      WAYBEL_0.isIsomorphic L
        (YELLOW_1.InclPoset (LOWER (YELLOW_0.subrelstr L (JoinIRR L)))) r ∧
      ∀ a, a ∈ L.carrier → FUNCT_1.apply r a = irrBelow L a := by
  let P := YELLOW_0.subrelstr L (JoinIRR L)
  let I := YELLOW_1.InclPoset (LOWER P)
  have hP := hL.2.2
  have hc := finite_complete hL hf
  have hex := fun X => (YELLOW_0.th17 hc hP.2.2 X).1
  have hmap : ∀ a, a ∈ L.carrier → irrBelow L a ∈ LOWER P := by
    intro a ha
    apply (def7 P _).mpr
    refine ⟨fun x hx => ((mem_irrBelow ha).mp hx).1, ?_⟩
    intro x y hx hy hxa hyx
    change x ∈ JoinIRR L at hx
    change y ∈ JoinIRR L at hy
    have hle := (sub_le hy hx).mp hyx
    exact (mem_irrBelow ha).mpr ⟨hy,
      hP.2.1 y x a (irr_sub L y hy) (irr_sub L x hx) ha hle ((mem_irrBelow ha).mp hxa).2⟩
  have horder : ∀ a b, a ∈ L.carrier → b ∈ L.carrier →
      (ORDERS_2.le L a b ↔ ORDERS_2.le I (irrBelow L a) (irrBelow L b)) := by
    intro a b ha hb
    rw [YELLOW_1.InclPoset_le]
    constructor
    · intro hab
      refine ⟨hmap a ha, hmap b hb, ?_⟩
      intro x hx
      obtain ⟨hxi, hxa⟩ := (mem_irrBelow ha).mp hx
      exact (mem_irrBelow hb).mpr
        ⟨hxi, hP.2.1 x a b (irr_sub L x hxi) ha hb hxa hab⟩
    · rintro ⟨_, _, hsub⟩
      have h := YELLOW_0.th34 hsub (hex (irrBelow L a)) (hex (irrBelow L b))
      rwa [th12 hL hf hd ha, th12 hL hf hd hb] at h
  have hsurj : ∀ X, X ∈ LOWER P → irrBelow L (YELLOW_0.sup X L) = X := by
    intro X hX
    obtain ⟨hXI, hXl⟩ := (def7 P X).mp hX
    have hXL : X ⊆ L.carrier := fun x hx => irr_sub L x (hXI x hx)
    have hs := YELLOW_0.def9 (hex X)
    apply TARSKI.th1
    intro r
    constructor
    · intro hr
      obtain ⟨hri, hrs⟩ := (mem_irrBelow hs.1).mp hr
      apply Classical.byContradiction
      intro hrX
      have hrL := irr_sub L r hri
      obtain ⟨z, hz, hzr, hzall⟩ := th11 hL hf hrL hri
      let M := YELLOW_4.subsetMeet L (TARSKI.singleton r) X
      have hMz : LATTICE3.isSetLEThan L M z := by
        intro m hmL hmM
        obtain ⟨u, v, _, hv, hu, hvX, hmeq⟩ := ((AXIOMS.sep_iff _ _ _).mp hmM).2
        have hur : u = r := (TARSKI.def1 _ _).mp hu
        subst u
        have hm := LATTICE3.posetMeet_spec hL.1 hrL hv
        rw [← hmeq] at hm
        apply hzall m hmL
        refine ⟨hm.2.1, ?_⟩
        intro hmr
        have hrv : ORDERS_2.le L r v := hmr ▸ hm.2.2.1
        exact hrX (hXl v r (hXI v hvX) hri hvX ((sub_le hri (hXI v hvX)).mpr hrv))
      have hm := LATTICE3.posetMeet_spec hL.1 hrL hs.1
      have heq : LATTICE3.posetMeet L r (YELLOW_0.sup X L) = r :=
        hP.2.2 _ _ hm.1 hrL hm.2.1 (hm.2.2.2 r hrL (hP.1 r hrL) hrs)
      have hdist := WAYBEL_2.th15 hL hc hd hrL hXL (FINSET_1.subset_isFinite hXL hf)
      rw [heq] at hdist
      have hrz : ORDERS_2.le L r z := by
        rw [← hdist]
        exact (YELLOW_0.def9 (hex M)).2.2.1 z hz hMz
      exact hzr.2 (hP.2.2 z r hz hrL hzr.1 hrz)
    · intro hr
      exact (mem_irrBelow hs.1).mpr ⟨hXI r hr, hs.2.1 r (hXL r hr) hr⟩
  obtain ⟨f, hfF, hdom, hval⟩ := FUNCT_1.sch_Lambda L.carrier (irrBelow L)
  have hrng : RELAT_1.rng f = I.carrier := by
    apply TARSKI.th1
    intro X
    rw [FUNCT_1.def3 hfF.2, hdom]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [hval a ha]
      exact hmap a ha
    · intro hX
      have hs := (YELLOW_0.def9 (hex X)).1
      refine ⟨YELLOW_0.sup X L, hs, ?_⟩
      rw [hval _ hs]
      exact (hsurj X hX).symm
  have hfo : FUNCT_2.isFunctionOf f L.carrier I.carrier :=
    FUNCT_2.functionOf_of hfF hdom (fun x hx => hrng ▸ hx)
  have hIn : I.carrier ≠ (∅ : TarskiSet.{u}) := mem_ne (empty_lower P)
  refine ⟨f, hfo, (WAYBEL_0.th66 (lattice_nonempty hL) hIn hfo).mpr ⟨?_, hrng, ?_⟩, hval⟩
  · intro a b ha hb he
    rw [hdom] at ha hb
    rw [hval a ha, hval b hb] at he
    rw [← th12 hL hf hd ha, ← th12 hL hf hd hb, he]
  · intro a b ha hb
    rw [hval a ha, hval b hb]
    exact horder a b ha hb

theorem th14 {L : ORDERS_2.RelStr.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier)
    (hd : WAYBEL_1.isDistributive L) :
    WAYBEL_1.areIsomorphic L
      (YELLOW_1.InclPoset (LOWER (YELLOW_0.subrelstr L (JoinIRR L)))) := by
  obtain ⟨r, hr, hi, _⟩ := th13 hL hf hd
  exact ⟨r, hr, hi⟩

/-- LATTICE7:def 8 — a family of sets closed under binary intersections and unions. -/
def isRingOfSets (X : TarskiSet.{u}) : Prop :=
  ∀ a b, a ∈ X → b ∈ X → a ∩ b ∈ X ∧ a ∪ b ∈ X

theorem def8 (X : TarskiSet.{u}) : isRingOfSets X ↔ COHSP_1.includesLatticeOf X X :=
  Iff.rfl

/-- Cluster registration: there exists a non-empty ring of sets. -/
theorem reg_exists_nonempty_ringOfSets :
    ∃ X : TarskiSet.{u}, isRingOfSets X ∧ X ≠ (∅ : TarskiSet.{u}) := by
  let X : TarskiSet.{u} := TARSKI.singleton ∅
  refine ⟨X, ?_, mem_ne ((TARSKI.def1 _ _).mpr rfl)⟩
  intro a b ha hb
  have ea := (TARSKI.def1 _ _).mp ha
  have eb := (TARSKI.def1 _ _).mp hb
  subst a
  subst b
  constructor
  · apply (TARSKI.def1 _ _).mpr
    apply TARSKI.th1
    intro z
    exact ⟨fun h => ((XBOOLE_0.def4 _ _ _).mp h).1,
      fun h => False.elim (not_mem_empty z h)⟩
  · apply (TARSKI.def1 _ _).mpr
    apply TARSKI.th1
    intro z
    exact ⟨fun h => ((XBOOLE_0.def3 _ _ _).mp h).elim id id,
      fun h => False.elim (not_mem_empty z h)⟩

theorem lm2 {L1 L2 : ORDERS_2.RelStr.{u}} {f : TarskiSet.{u}}
    (h : WAYBEL_0.isInfsPreserving L1 L2 f) : WAYBEL_0.isMeetPreserving L1 L2 f := by
  intro x y hx hy
  apply h
  intro z hz
  exact ((TARSKI.def2 _ _ _).mp hz).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)

theorem lm3 {L1 L2 : ORDERS_2.RelStr.{u}} {f : TarskiSet.{u}}
    (h : WAYBEL_0.isSupsPreserving L1 L2 f) : WAYBEL_0.isJoinPreserving L1 L2 f := by
  intro x y hx hy
  apply h
  intro z hz
  exact ((TARSKI.def2 _ _ _).mp hz).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)

/-- Cluster registration: a non-empty ring of sets, ordered by inclusion, is a distributive lattice. -/
theorem reg_ringOfSets_distributive {X : TarskiSet.{u}}
    (hX : isRingOfSets X) (hne : X ≠ (∅ : TarskiSet.{u})) :
    LATTICE3.withSuprema (YELLOW_1.InclPoset X) ∧
      LATTICE3.withInfima (YELLOW_1.InclPoset X) ∧
      WAYBEL_1.isDistributive (YELLOW_1.InclPoset X) := by
  refine ⟨YELLOW_1.th11 hne (fun x y hx hy => (hX x y hx hy).2),
    YELLOW_1.th12 hne (fun x y hx hy => (hX x y hx hy).1), ?_⟩
  intro x y z hx hy hz
  have hyz := (hX y z hy hz).2
  have hxy := (hX x y hx hy).1
  have hxz := (hX x z hx hz).1
  rw [YELLOW_1.th8 hne hy hz hyz, YELLOW_1.th9 hne hx hyz (hX x _ hx hyz).1,
    YELLOW_1.th9 hne hx hy hxy, YELLOW_1.th9 hne hx hz hxz,
    YELLOW_1.th8 hne hxy hxz (hX _ _ hxy hxz).2]
  apply TARSKI.th1
  intro w
  simp only [XBOOLE_0.def3, XBOOLE_0.def4]
  constructor
  · rintro ⟨hwx, hwy | hwz⟩
    · exact Or.inl ⟨hwx, hwy⟩
    · exact Or.inr ⟨hwx, hwz⟩
  · rintro (⟨hwx, hwy⟩ | ⟨hwx, hwz⟩)
    · exact ⟨hwx, Or.inl hwy⟩
    · exact ⟨hwx, Or.inr hwz⟩

theorem th15 (L : ORDERS_2.RelStr.{u}) :
    isRingOfSets (LOWER (YELLOW_0.subrelstr L (JoinIRR L))) := by
  intro a b ha hb
  obtain ⟨haP, hal⟩ := (def7 _ _).mp ha
  obtain ⟨hbP, hbl⟩ := (def7 _ _).mp hb
  constructor
  · apply (def7 _ _).mpr
    refine ⟨fun z hz => haP z ((XBOOLE_0.def4 _ _ _).mp hz).1, ?_⟩
    intro x y hx hy hxa hyx
    obtain ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp hxa
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨hal x y hx hy h1 hyx, hbl x y hx hy h2 hyx⟩
  · apply (def7 _ _).mpr
    refine ⟨fun z hz => ((XBOOLE_0.def3 _ _ _).mp hz).elim (haP z) (hbP z), ?_⟩
    intro x y hx hy hxa hyx
    apply (XBOOLE_0.def3 _ _ _).mpr
    exact ((XBOOLE_0.def3 _ _ _).mp hxa).elim
      (fun h => Or.inl (hal x y hx hy h hyx))
      (fun h => Or.inr (hbl x y hx hy h hyx))

theorem th16 {L : ORDERS_2.RelStr.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hf : FINSET_1.isFinite L.carrier) :
    WAYBEL_1.isDistributive L ↔
      ∃ X, isRingOfSets X ∧ X ≠ (∅ : TarskiSet.{u}) ∧
        WAYBEL_1.areIsomorphic L (YELLOW_1.InclPoset X) := by
  constructor
  · intro hd
    exact ⟨_, th15 L, mem_ne (empty_lower _), th14 hL hf hd⟩
  · rintro ⟨X, hX, hne, f, hfF, hiso⟩
    have hR := reg_ringOfSets_distributive hX hne
    have hI : WAYBEL_0.isLATTICE (YELLOW_1.InclPoset X) :=
      ⟨hR.2.1, hR.1, YELLOW_1.InclPoset_poset X⟩
    have hp := WAYBEL13.th20 (L2 := YELLOW_1.InclPoset X) (lattice_nonempty hL) hne hL.2.2.2.2 hI.2.2.2.2 hfF hiso
    have hinj := ((WAYBEL_0.th66 (T := YELLOW_1.InclPoset X) (lattice_nonempty hL) hne hfF).mp hiso).1
    exact WAYBEL_6.th3 hL hI hne hR.2.2 hfF (lm2 hp.1) (lm3 hp.2) hinj

/-- Cluster registration: there exists a finite distributive lattice. -/
theorem reg_exists_finite_distributive_lattice :
    ∃ L : ORDERS_2.RelStr.{u}, WAYBEL_0.isLATTICE L ∧
      FINSET_1.isFinite L.carrier ∧ WAYBEL_1.isDistributive L := by
  let Y : TarskiSet.{u} := ZFMISC_1.bool ∅
  have hY : isRingOfSets Y := by
    intro a b ha hb
    constructor
    · apply (ZFMISC_1.def1 _ _).mpr
      intro z hz
      exact (ZFMISC_1.def1 _ _).mp ha z ((XBOOLE_0.def4 _ _ _).mp hz).1
    · apply (ZFMISC_1.def1 _ _).mpr
      intro z hz
      exact ((XBOOLE_0.def3 _ _ _).mp hz).elim
        ((ZFMISC_1.def1 _ _).mp ha z) ((ZFMISC_1.def1 _ _).mp hb z)
  have hYn : Y ≠ (∅ : TarskiSet.{u}) :=
    mem_ne ((ZFMISC_1.def1 _ _).mpr (fun z hz => hz) : (∅ : TarskiSet.{u}) ∈ Y)
  have hR := reg_ringOfSets_distributive hY hYn
  exact ⟨YELLOW_1.InclPoset Y, ⟨hR.2.1, hR.1, YELLOW_1.InclPoset_poset Y⟩,
    FINSET_1.bool_isFinite FINSET_1.empty_isFinite, hR.2.2⟩

end LATTICE7
