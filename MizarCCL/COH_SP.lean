module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ENUMSET1
public import MizarCCL.XTUPLE_0
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.MCART_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.CLASSES1
public import MizarCCL.FUNCT_2
public import MizarCCL.BINOP_1
public import MizarCCL.EQREL_1
public import MizarCCL.TOLER_1
public import MizarCCL.STRUCT_0
public import MizarCCL.GRAPH_1
public import MizarCCL.CAT_1

@[expose] public section

/-!
# COH_SP — Coherent Space

Translation of `vendor/mml/coh_sp.miz` (Jarosław Kotowicz and Konrad Raczkowski, 1992).

- Coherent spaces, webs, and tolerance spaces (`isBinaryComplete` `Def1`, `isCoherenceSpace`,
  `Web` `Def2`, `CohSp` `Def3`, `th1`–`th15`).
- Category of coherent spaces `CohCat(X)` (`CSp` `Def4`, `FuncsC` `Def5`, `MapsC` `Def6`,
  `domC` `Def7`, `codC` `Def8`, `idC` `Def9`, `compC` `Def10`, `CDom` `Def11`,
  `CCod` `Def12`, `CComp` `Def13`, `CohCat` `Def15`, `th16`–`th25`, `lm1`,
  and category cluster registrations). (`Def14` and `Th26` are canceled in Mizar.)
- Category of tolerance spaces `TolCat(X)` (`Toler` `Def16`, `Toler_on_subsets` `Def17`,
  `TOL` `Def18`, `FuncsT` `Def19`, `MapsT` `Def20`, `domT` `Def21`, `codT` `Def22`,
  `idT` `Def23`, `compT` `Def24`, `fDom` `Def25`, `fCod` `Def26`, `fComp` `Def27`,
  `TolCat` `Def29`, `th27`–`th47`, `lmX`, and category cluster registrations).
  (`Def28` is canceled in Mizar.)
-/

namespace COH_SP

universe u

private theorem eq_of_mem {X Y : TarskiSet.{u}} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  TARSKI.th1 h

private theorem eq_of_sub {X Y : TarskiSet.{u}} (h1 : X ⊆ Y) (h2 : Y ⊆ X) : X = Y :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X :=
  Classical.byContradiction fun hall => h (XBOOLE_0.empty_eq hall)

private theorem id_isFunctionOf (X : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (RELAT_1.id X) X X := by
  refine ⟨⟨FUNCT_1.id_isFunction X, ?_⟩, ⟨fun _ => RELAT_1.th45.1, fun hX => ?_⟩⟩
  · intro z hz
    obtain ⟨x, y, rfl⟩ := (FUNCT_1.id_isFunction X).1 z hz
    have ⟨hx, hxy⟩ := (RELAT_1.def10 X x y).mp hz
    exact ZFMISC_1.th87.mpr ⟨hx, hxy ▸ hx⟩
  · apply eq_of_mem; intro z
    refine ⟨fun hz => ?_, fun hz => (not_mem_empty z hz).elim⟩
    obtain ⟨x, y, rfl⟩ := (FUNCT_1.id_isFunction X).1 z hz
    have ⟨hx, _⟩ := (RELAT_1.def10 X x y).mp hz
    rw [hX] at hx; exact (not_mem_empty x hx).elim

private theorem isFunctionOf_comp_clean {f g X Y Z : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) (hg : FUNCT_2.isFunctionOf g Y Z)
    (hY : Y = (∅ : TarskiSet.{u}) → X = (∅ : TarskiSet.{u}))
    (_hZ : Z = (∅ : TarskiSet.{u}) → Y = (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (RELAT_1.comp f g) X Z := by
  refine ⟨⟨FUNCT_1.comp_isFunction hf.1.1 hg.1.1, RELSET_1.comp_isRelationOf hf.1.2 hg.1.2⟩,
    ⟨fun hZne => ?_, fun hZe => ?_⟩⟩
  · by_cases hYe : Y = ∅
    · have hXe : X = ∅ := hY hYe
      rw [hXe]
      apply eq_of_mem; intro x
      refine ⟨fun hx => ?_, fun hx => (not_mem_empty x hx).elim⟩
      have hxf : x ∈ X := RELSET_1.relationOf_defined hf.1.2 x (RELAT_1.th25 x hx)
      rw [hXe] at hxf; exact hxf
    · exact (FUNCT_2.th13 hf.1.2 hf.2 hg.1.2 hg.2 (fun h => absurd h hYe)).1 hZne
  · have hge : g = ∅ := hg.2.2 hZe
    rw [hge, RELAT_1.th39.2]

/-! ## Coherent Space and Web of Coherent Space (`Def1`–`Def3`, `Th1`–`Th15`) -/

/-- `COH_SP:def 1` — `IT is binary_complete`. -/
def isBinaryComplete (IT : TarskiSet.{u}) : Prop :=
  ∀ A, A ⊆ IT → (∀ a b, a ∈ A → b ∈ A → a ∪ b ∈ IT) → TARSKI.union A ∈ IT

/-- `COH_SP` — `Coherence_Space` mode: subset-closed, binary-complete, non-empty set. -/
def isCoherenceSpace (C : TarskiSet.{u}) : Prop :=
  CLASSES1.isSubsetClosed C ∧ isBinaryComplete C ∧ C ≠ (∅ : TarskiSet.{u})

/-- Cluster registration: `∃ C, isCoherenceSpace C` (witnessed by `{{}}`). -/
theorem exists_isCoherenceSpace : ∃ C : TarskiSet.{u}, isCoherenceSpace C := by
  refine ⟨TARSKI.singleton (∅ : TarskiSet.{u}), ?_, ?_, ?_⟩
  · intro X Y hX hYX
    have hXe : X = ∅ := (TARSKI.def1 ∅ X).mp hX
    rw [hXe] at hYX
    exact (TARSKI.def1 ∅ Y).mpr (XBOOLE_1.th3 hYX)
  · intro A hA _
    apply (TARSKI.def1 ∅ (TARSKI.union A)).mpr
    apply eq_of_mem; intro x
    refine ⟨fun hx => ?_, fun hx => (not_mem_empty x hx).elim⟩
    obtain ⟨Y, hxY, hYA⟩ := (TARSKI.def4 A x).mp hx
    have hYe : Y = ∅ := (TARSKI.def1 ∅ Y).mp (hA Y hYA)
    rw [hYe] at hxY; exact hxY
  · intro h
    have h0 : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) :=
      (TARSKI.def1 ∅ ∅).mpr rfl
    rw [h] at h0; exact not_mem_empty ∅ h0

/-- `COH_SP:1` (`Th1`) — `{} ∈ C`. -/
theorem th1 {C : TarskiSet.{u}} (hC : isCoherenceSpace C) : (∅ : TarskiSet.{u}) ∈ C := by
  obtain ⟨x, hx⟩ := exists_mem_of_ne_empty hC.2.2
  exact hC.1 x ∅ hx XBOOLE_1.th2

/-- `COH_SP:2` (`Th2`) — `bool X is Coherence_Space`. -/
theorem th2 (X : TarskiSet.{u}) : isCoherenceSpace (ZFMISC_1.bool X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B hA hBA
    exact (ZFMISC_1.def1 X B).mpr (XBOOLE_1.th1 hBA ((ZFMISC_1.def1 X A).mp hA))
  · intro A hA _
    apply (ZFMISC_1.def1 X (TARSKI.union A)).mpr
    intro x hx
    obtain ⟨Y, hxY, hYA⟩ := (TARSKI.def4 A x).mp hx
    exact (ZFMISC_1.def1 X Y).mp (hA Y hYA) x hxY
  · intro h
    have h0 : (∅ : TarskiSet.{u}) ∈ ZFMISC_1.bool X := (ZFMISC_1.def1 X ∅).mpr XBOOLE_1.th2
    rw [h] at h0; exact not_mem_empty ∅ h0

/-- `COH_SP:3` (`Th3`) — `{{}} is Coherence_Space`. -/
theorem th3 : isCoherenceSpace (TARSKI.singleton (∅ : TarskiSet.{u})) := by
  rw [← ZFMISC_1.th1]; exact th2 ∅

/-- `COH_SP:4` (`Th4`) — `x ∈ union C → {x} ∈ C`. -/
theorem th4 {C x : TarskiSet.{u}} (hC : isCoherenceSpace C) (hx : x ∈ TARSKI.union C) :
    TARSKI.singleton x ∈ C := by
  obtain ⟨X, hxX, hXC⟩ := (TARSKI.def4 C x).mp hx
  exact hC.1 X (TARSKI.singleton x) hXC (ZFMISC_1.th31.mpr hxX)

theorem web_exists (C : TarskiSet.{u}) :
    ∃ T : TarskiSet.{u}, EQREL_1.isTolerance (TARSKI.union C) T ∧
      ∀ x y, TARSKI.pair x y ∈ T ↔ ∃ X, X ∈ C ∧ x ∈ X ∧ y ∈ X := by
  obtain ⟨T, hT, hP⟩ := TOLER_1.sch_ToleranceEx (TARSKI.union C)
    (fun x y => ∃ X, X ∈ C ∧ x ∈ X ∧ y ∈ X)
    (fun x hx => by obtain ⟨X, hxX, hXC⟩ := (TARSKI.def4 C x).mp hx; exact ⟨X, hXC, hxX, hxX⟩)
    (fun _ _ _ _ ⟨X, hXC, hxX, hyX⟩ => ⟨X, hXC, hyX, hxX⟩)
  refine ⟨T, hT, fun x y => ?_⟩
  constructor
  · intro hxy
    have hxp : x ∈ TARSKI.union C := (ZFMISC_1.th87.mp (hT.1 (TARSKI.pair x y) hxy)).1
    have hyp : y ∈ TARSKI.union C := (ZFMISC_1.th87.mp (hT.1 (TARSKI.pair x y) hxy)).2
    exact (hP x y hxp hyp).mp hxy
  · rintro ⟨X, hXC, hxX, hyX⟩
    have hxp : x ∈ TARSKI.union C := (TARSKI.def4 C x).mpr ⟨X, hxX, hXC⟩
    have hyp : y ∈ TARSKI.union C := (TARSKI.def4 C y).mpr ⟨X, hyX, hXC⟩
    exact (hP x y hxp hyp).mpr ⟨X, hXC, hxX, hyX⟩

/-- `COH_SP:def 2` — `Web(C)`, the web tolerance on `union C`. -/
noncomputable def Web (C : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (web_exists C)

theorem Web_isTolerance (C : TarskiSet.{u}) : EQREL_1.isTolerance (TARSKI.union C) (Web C) :=
  (Classical.choose_spec (web_exists C)).1

theorem def2 (C x y : TarskiSet.{u}) :
    TARSKI.pair x y ∈ Web C ↔ ∃ X, X ∈ C ∧ x ∈ X ∧ y ∈ X :=
  (Classical.choose_spec (web_exists C)).2 x y

theorem Web_unique {C T : TarskiSet.{u}}
    (hT : EQREL_1.isTolerance (TARSKI.union C) T)
    (hspec : ∀ x y, TARSKI.pair x y ∈ T ↔ ∃ X, X ∈ C ∧ x ∈ X ∧ y ∈ X) :
    T = Web C :=
  TOLER_1.th25 hT (Web_isTolerance C) hspec (def2 C)

/-- `COH_SP:5` (`Th5`) — `T = Web(C) ↔ ∀ x y, [x, y] ∈ T ↔ {x, y} ∈ C`. -/
theorem th5 {C T : TarskiSet.{u}} (hC : isCoherenceSpace C)
    (hT : EQREL_1.isTolerance (TARSKI.union C) T) :
    T = Web C ↔ ∀ x y, TARSKI.pair x y ∈ T ↔ TARSKI.upair x y ∈ C := by
  have hWeb_iff : ∀ x y, TARSKI.pair x y ∈ Web C ↔ TARSKI.upair x y ∈ C := by
    intro x y
    rw [def2]
    constructor
    · rintro ⟨X, hXC, hxX, hyX⟩
      exact hC.1 X (TARSKI.upair x y) hXC (ZFMISC_1.th32.mpr ⟨hxX, hyX⟩)
    · intro hxy
      exact ⟨TARSKI.upair x y, hxy,
        (TARSKI.def2 x y x).mpr (Or.inl rfl), (TARSKI.def2 x y y).mpr (Or.inr rfl)⟩
  constructor
  · intro heq; subst heq; exact hWeb_iff
  · intro h
    apply Web_unique hT
    intro x y; rw [h x y, ← hWeb_iff x y, def2]

/-- `COH_SP:6` (`Th6`) — `a ∈ C ↔ ∀ x y, x ∈ a → y ∈ a → {x, y} ∈ C`. -/
theorem th6 {C a : TarskiSet.{u}} (hC : isCoherenceSpace C) :
    a ∈ C ↔ ∀ x y, x ∈ a → y ∈ a → TARSKI.upair x y ∈ C := by
  constructor
  · intro ha x y hx hy
    exact hC.1 a (TARSKI.upair x y) ha (ZFMISC_1.th32.mpr ⟨hx, hy⟩)
  · intro h
    obtain ⟨A, hA⟩ := XBOOLE_0.sch_separation (ZFMISC_1.bool a)
      (fun z => ∃ x, x ∈ a ∧ z = TARSKI.singleton x)
    have hAsub : A ⊆ C := by
      intro z hz
      obtain ⟨_, x, hxa, rfl⟩ := (hA z).mp hz
      have hxx : TARSKI.upair x x ∈ C := h x x hxa hxa
      rwa [ENUMSET1.th29] at hxx
    have hAb : ∀ u v, u ∈ A → v ∈ A → u ∪ v ∈ C := by
      intro u v hu hv
      obtain ⟨_, x, hxa, rfl⟩ := (hA u).mp hu
      obtain ⟨_, y, hya, rfl⟩ := (hA v).mp hv
      rw [← ENUMSET1.th1]
      exact h x y hxa hya
    have hunion : TARSKI.union A = a := by
      apply eq_of_mem; intro x
      rw [TARSKI.def4]
      constructor
      · rintro ⟨Y, hxY, hYA⟩
        obtain ⟨hYa, _⟩ := (hA Y).mp hYA
        exact (ZFMISC_1.def1 a Y).mp hYa x hxY
      · intro hxa
        refine ⟨TARSKI.singleton x, (TARSKI.def1 x x).mpr rfl, (hA _).mpr ?_⟩
        exact ⟨(ZFMISC_1.def1 a _).mpr (ZFMISC_1.th31.mpr hxa), x, hxa, rfl⟩
    rw [← hunion]
    exact hC.2.1 A hAsub hAb

/-- `COH_SP:7` (`Th7`) — `a ∈ C ↔ ∀ x y, x ∈ a → y ∈ a → [x, y] ∈ Web(C)`. -/
theorem th7 {C a : TarskiSet.{u}} (hC : isCoherenceSpace C) :
    a ∈ C ↔ ∀ x y, x ∈ a → y ∈ a → TARSKI.pair x y ∈ Web C := by
  rw [th6 hC]
  have h5 := (th5 hC (Web_isTolerance C)).mp rfl
  constructor
  · intro h x y hx hy; exact (h5 x y).mpr (h x y hx hy)
  · intro h x y hx hy; exact (h5 x y).mp (h x y hx hy)

/-- `COH_SP:8` (`Th8`) — `(∀ x y, x ∈ a → y ∈ a → {x, y} ∈ C) → a ⊆ union C`. -/
theorem th8 {C a : TarskiSet.{u}} (hC : isCoherenceSpace C)
    (h : ∀ x y, x ∈ a → y ∈ a → TARSKI.upair x y ∈ C) :
    a ⊆ TARSKI.union C := by
  have ha : a ∈ C := (th6 hC).mpr h
  intro x hx
  exact (TARSKI.def4 C x).mpr ⟨a, hx, ha⟩

/-- `COH_SP:9` (`Th9`) — `Web(C) = Web(D) → C = D`. -/
theorem th9 {C D : TarskiSet.{u}} (hC : isCoherenceSpace C) (hD : isCoherenceSpace D)
    (heq : Web C = Web D) : C = D := by
  apply eq_of_mem; intro a
  rw [th7 hC, th7 hD, heq]

/-- `COH_SP:10` (`Th10`) — `union C ∈ C → C = bool (union C)`. -/
theorem th10 {C : TarskiSet.{u}} (hC : isCoherenceSpace C) (h : TARSKI.union C ∈ C) :
    C = ZFMISC_1.bool (TARSKI.union C) := by
  apply eq_of_mem; intro a
  rw [ZFMISC_1.def1]
  constructor
  · intro ha x hx; exact (TARSKI.def4 C x).mpr ⟨a, hx, ha⟩
  · intro hsub; exact hC.1 (TARSKI.union C) a h hsub

/-- `COH_SP:11` (`Th11`) — `C = bool (union C) → Web(C) = Total (union C)`. -/
theorem th11 {C : TarskiSet.{u}} (hC : isCoherenceSpace C)
    (h : C = ZFMISC_1.bool (TARSKI.union C)) :
    Web C = EQREL_1.nabla (TARSKI.union C) := by
  apply Eq.symm
  apply (th5 hC (EQREL_1.isEquivalenceRelation_isTolerance (EQREL_1.th4 (TARSKI.union C)))).mpr
  intro x y
  constructor
  · intro hxy
    have ⟨hx, hy⟩ := ZFMISC_1.th87.mp hxy
    rw [h, ZFMISC_1.def1]
    exact ZFMISC_1.th32.mpr ⟨hx, hy⟩
  · intro hxy
    rw [h, ZFMISC_1.def1] at hxy
    exact ZFMISC_1.th87.mpr (ZFMISC_1.th32.mp hxy)

/-- `COH_SP:def 3` — `CohSp(E)`, the coherent space induced by a tolerance `E` on `X`. -/
noncomputable def CohSp (X E : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool X)
    (fun a => ∀ x y, x ∈ a → y ∈ a → TARSKI.pair x y ∈ E))

theorem def3 {X E : TarskiSet.{u}} (hE : EQREL_1.isTolerance X E) (a : TarskiSet.{u}) :
    a ∈ CohSp X E ↔ ∀ x y, x ∈ a → y ∈ a → TARSKI.pair x y ∈ E := by
  have hspec := Classical.choose_spec
    (XBOOLE_0.sch_separation (ZFMISC_1.bool X)
      (fun a => ∀ x y, x ∈ a → y ∈ a → TARSKI.pair x y ∈ E)) a
  rw [CohSp, hspec, ZFMISC_1.def1]
  refine ⟨fun h => h.2, fun h => ⟨fun x hx => ?_, h⟩⟩
  exact (ZFMISC_1.th87.mp (hE.1 _ (h x x hx hx))).1

theorem CohSp_isCoherenceSpace {X E : TarskiSet.{u}} (hE : EQREL_1.isTolerance X E) :
    isCoherenceSpace (CohSp X E) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B hA hBA
    exact (def3 hE B).mpr (fun x y hx hy => (def3 hE A).mp hA x y (hBA x hx) (hBA y hy))
  · intro A hA hAb
    apply (def3 hE _).mpr; intro x y hx hy
    obtain ⟨a, hxa, haA⟩ := (TARSKI.def4 A x).mp hx
    obtain ⟨b, hyb, hbA⟩ := (TARSKI.def4 A y).mp hy
    exact (def3 hE (a ∪ b)).mp (hAb a b haA hbA) x y
      ((XBOOLE_0.def3 a b x).mpr (Or.inl hxa))
      ((XBOOLE_0.def3 a b y).mpr (Or.inr hyb))
  · intro hCe
    have h0 : (∅ : TarskiSet.{u}) ∈ CohSp X E :=
      (def3 hE ∅).mpr (fun x _ hx => (not_mem_empty x hx).elim)
    rw [hCe] at h0; exact not_mem_empty ∅ h0

theorem CohSp_unique {X E C : TarskiSet.{u}} (hE : EQREL_1.isTolerance X E)
    (hspec : ∀ a, a ∈ C ↔ ∀ x y, x ∈ a → y ∈ a → TARSKI.pair x y ∈ E) :
    C = CohSp X E :=
  eq_of_mem (fun a => (hspec a).trans (def3 hE a).symm)

private theorem tol_refl {X E x : TarskiSet.{u}} (hE : EQREL_1.isTolerance X E) (hx : x ∈ X) :
    TARSKI.pair x x ∈ E := by
  have hxf : x ∈ RELAT_1.field E := by
    rw [RELAT_1.field, XBOOLE_0.def3]
    exact Or.inl (hE.2.1.symm ▸ hx)
  exact hE.2.2.1 x hxf

/-- `COH_SP:12` (`Th12`) — `Web(CohSp(E)) = E`. -/
theorem th12 {X E : TarskiSet.{u}} (hE : EQREL_1.isTolerance X E) :
    Web (CohSp X E) = E := by
  have hunion : TARSKI.union (CohSp X E) = X := by
    apply eq_of_mem; intro x
    rw [TARSKI.def4]
    constructor
    · rintro ⟨a, hxa, ha⟩
      exact (ZFMISC_1.th87.mp (hE.1 _ ((def3 hE a).mp ha x x hxa hxa))).1
    · intro hx
      refine ⟨TARSKI.singleton x, (TARSKI.def1 x x).mpr rfl, (def3 hE _).mpr ?_⟩
      intro u v hu hv
      rw [(TARSKI.def1 x u).mp hu, (TARSKI.def1 x v).mp hv]
      exact tol_refl hE hx
  apply Eq.symm
  apply (th5 (CohSp_isCoherenceSpace hE) (hunion.symm ▸ hE)).mpr
  intro x y
  rw [def3 hE]
  constructor
  · intro hxy u v hu hv
    rcases (TARSKI.def2 x y u).mp hu with h1 | h1 <;>
    rcases (TARSKI.def2 x y v).mp hv with h2 | h2
    · rw [h1, h2]; exact tol_refl hE (ZFMISC_1.th87.mp (hE.1 _ hxy)).1
    · rw [h1, h2]; exact hxy
    · rw [h1, h2]; exact hE.2.2.2 x y ((XBOOLE_0.def3 _ _ _).mpr (Or.inl (hE.2.1.symm ▸ (ZFMISC_1.th87.mp (hE.1 _ hxy)).1))) ((XBOOLE_0.def3 _ _ _).mpr (Or.inl (hE.2.1.symm ▸ (ZFMISC_1.th87.mp (hE.1 _ hxy)).2))) hxy
    · rw [h1, h2]; exact tol_refl hE (ZFMISC_1.th87.mp (hE.1 _ hxy)).2
  · intro h
    exact h x y ((TARSKI.def2 x y x).mpr (Or.inl rfl)) ((TARSKI.def2 x y y).mpr (Or.inr rfl))

/-- `COH_SP:13` (`Th13`) — `CohSp(Web(C)) = C`. -/
theorem th13 {C : TarskiSet.{u}} (hC : isCoherenceSpace C) :
    CohSp (TARSKI.union C) (Web C) = C := by
  apply eq_of_mem; intro a
  rw [def3 (Web_isTolerance C), ← th7 hC]

/-- `COH_SP:14` (`Th14`) — `a ∈ CohSp(E) ↔ a is TolSet of E`. -/
theorem th14 {X E a : TarskiSet.{u}} (hE : EQREL_1.isTolerance X E) :
    a ∈ CohSp X E ↔ TOLER_1.isTolSet E a :=
  def3 hE a

/-- `COH_SP:15` (`Th15`) — `CohSp(E) = TolSets E`. -/
theorem th15 {X E : TarskiSet.{u}} (hE : EQREL_1.isTolerance X E) :
    CohSp X E = TOLER_1.TolSets X E := by
  apply eq_of_mem; intro a
  rw [th14 hE, TOLER_1.def3 hE]

/-! ## Category of Coherent Spaces `CohCat(X)` (`Def4`–`Def15`, `Th16`–`Th25`) -/

/-- `COH_SP:def 4` — `CSp(X) = { x ⊆ bool X | x is Coherence_Space }`. -/
noncomputable def CSp (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool (ZFMISC_1.bool X))
    (fun C => isCoherenceSpace C))

theorem mem_CSp {X C : TarskiSet.{u}} :
    C ∈ CSp X ↔ C ⊆ ZFMISC_1.bool X ∧ isCoherenceSpace C := by
  have hspec := Classical.choose_spec
    (XBOOLE_0.sch_separation (ZFMISC_1.bool (ZFMISC_1.bool X)) (fun C => isCoherenceSpace C)) C
  rw [CSp, hspec, ZFMISC_1.def1]

/-- Cluster registration: `CSp(X) is non empty`. -/
theorem CSp_nonempty (X : TarskiSet.{u}) : CSp X ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have h0 : TARSKI.singleton (∅ : TarskiSet.{u}) ∈ CSp X := by
    apply mem_CSp.mpr
    refine ⟨fun a ha => ?_, th3⟩
    rw [(TARSKI.def1 ∅ a).mp ha]
    exact (ZFMISC_1.def1 X ∅).mpr XBOOLE_1.th2
  rw [h] at h0; exact not_mem_empty _ h0

/-- Cluster registration: every `C ∈ CSp(X)` is a `Coherence_Space`. -/
theorem mem_CSp_isCoherenceSpace {X C : TarskiSet.{u}} (hC : C ∈ CSp X) :
    isCoherenceSpace C :=
  (mem_CSp.mp hC).2

/-- `COH_SP:16` (`Th16`) — `{x, y} ∈ C → x ∈ union C ∧ y ∈ union C`. -/
theorem th16 {X C x y : TarskiSet.{u}} (_hC : C ∈ CSp X) (hxy : TARSKI.upair x y ∈ C) :
    x ∈ TARSKI.union C ∧ y ∈ TARSKI.union C :=
  ⟨(TARSKI.def4 C x).mpr ⟨TARSKI.upair x y, (TARSKI.def2 x y x).mpr (Or.inl rfl), hxy⟩,
   (TARSKI.def4 C y).mpr ⟨TARSKI.upair x y, (TARSKI.def2 x y y).mpr (Or.inr rfl), hxy⟩⟩

private theorem union_CSp_sub {X C : TarskiSet.{u}} (hC : C ∈ CSp X) :
    TARSKI.union C ⊆ X := by
  intro x hx
  obtain ⟨Y, hxY, hYC⟩ := (TARSKI.def4 C x).mp hx
  exact (ZFMISC_1.def1 X Y).mp ((mem_CSp.mp hC).1 Y hYC) x hxY

/-- `COH_SP:def 5` — `FuncsC(X)`, union of `Funcs(union C1, union C2)` over `C1, C2 ∈ CSp(X)`. -/
noncomputable def FuncsC (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool (ZFMISC_1.product X X))
    (fun f => ∃ C1 C2, C1 ∈ CSp X ∧ C2 ∈ CSp X ∧
      (TARSKI.union C2 = ∅ → TARSKI.union C1 = ∅) ∧
      FUNCT_2.isFunctionOf f (TARSKI.union C1) (TARSKI.union C2)))

/-- `COH_SP:17` (`Th17`) — characterization of `x ∈ FuncsC(X)`. -/
theorem th17 {X x : TarskiSet.{u}} :
    x ∈ FuncsC X ↔ ∃ C1 C2, C1 ∈ CSp X ∧ C2 ∈ CSp X ∧
      (TARSKI.union C2 = ∅ → TARSKI.union C1 = ∅) ∧
      FUNCT_2.isFunctionOf x (TARSKI.union C1) (TARSKI.union C2) := by
  have hspec := Classical.choose_spec
    (XBOOLE_0.sch_separation (ZFMISC_1.bool (ZFMISC_1.product X X))
      (fun f => ∃ C1 C2, C1 ∈ CSp X ∧ C2 ∈ CSp X ∧
        (TARSKI.union C2 = ∅ → TARSKI.union C1 = ∅) ∧
        FUNCT_2.isFunctionOf f (TARSKI.union C1) (TARSKI.union C2))) x
  rw [FuncsC, hspec, ZFMISC_1.def1]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨C1, C2, hC1, hC2, _, hf⟩
  exact XBOOLE_1.th1 hf.1.2 (ZFMISC_1.th96 (union_CSp_sub hC1) (union_CSp_sub hC2))

/-- Cluster registration: `FuncsC(X) is non empty`. -/
theorem FuncsC_nonempty (X : TarskiSet.{u}) : FuncsC X ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨C, hC⟩ := exists_mem_of_ne_empty (CSp_nonempty X)
  have hid : RELAT_1.id (TARSKI.union C) ∈ FuncsC X :=
    th17.mpr ⟨C, C, hC, hC, id, id_isFunctionOf (TARSKI.union C)⟩
  intro h; rw [h] at hid; exact not_mem_empty _ hid

/-- Cluster registration: `FuncsC(X) is functional`. -/
theorem FuncsC_functional (X : TarskiSet.{u}) :
    ∀ f, f ∈ FuncsC X → FUNCT_1.isFunction f := by
  intro f hf
  obtain ⟨_, _, _, _, _, hf'⟩ := th17.mp hf
  exact hf'.1.1

/-- `COH_SP:def 6` — `MapsC(X)`, morphisms of coherent spaces on subsets of `X`. -/
noncomputable def MapsC (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation
    (ZFMISC_1.product (ZFMISC_1.product (CSp X) (CSp X)) (FuncsC X))
    (fun m => ∃ C1 C2 f, C1 ∈ CSp X ∧ C2 ∈ CSp X ∧ f ∈ FuncsC X ∧
      m = TARSKI.pair (TARSKI.pair C1 C2) f ∧
      (TARSKI.union C2 = ∅ → TARSKI.union C1 = ∅) ∧
      FUNCT_2.isFunctionOf f (TARSKI.union C1) (TARSKI.union C2) ∧
      ∀ x y, TARSKI.upair x y ∈ C1 →
        TARSKI.upair (FUNCT_1.apply f x) (FUNCT_1.apply f y) ∈ C2))

theorem mem_MapsC {X m : TarskiSet.{u}} :
    m ∈ MapsC X ↔ ∃ C1 C2 f, C1 ∈ CSp X ∧ C2 ∈ CSp X ∧ f ∈ FuncsC X ∧
      m = TARSKI.pair (TARSKI.pair C1 C2) f ∧
      (TARSKI.union C2 = ∅ → TARSKI.union C1 = ∅) ∧
      FUNCT_2.isFunctionOf f (TARSKI.union C1) (TARSKI.union C2) ∧
      ∀ x y, TARSKI.upair x y ∈ C1 →
        TARSKI.upair (FUNCT_1.apply f x) (FUNCT_1.apply f y) ∈ C2 := by
  have hspec := Classical.choose_spec
    (XBOOLE_0.sch_separation
      (ZFMISC_1.product (ZFMISC_1.product (CSp X) (CSp X)) (FuncsC X))
      (fun m => ∃ C1 C2 f, C1 ∈ CSp X ∧ C2 ∈ CSp X ∧ f ∈ FuncsC X ∧
        m = TARSKI.pair (TARSKI.pair C1 C2) f ∧
        (TARSKI.union C2 = ∅ → TARSKI.union C1 = ∅) ∧
        FUNCT_2.isFunctionOf f (TARSKI.union C1) (TARSKI.union C2) ∧
        ∀ x y, TARSKI.upair x y ∈ C1 →
          TARSKI.upair (FUNCT_1.apply f x) (FUNCT_1.apply f y) ∈ C2)) m
  rw [MapsC, hspec]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨C1, C2, f, hC1, hC2, hf, rfl, _, _, _⟩
  exact ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hC1, hC2⟩, hf⟩

/-- Cluster registration: `MapsC(X) is non empty`. -/
theorem MapsC_nonempty (X : TarskiSet.{u}) : MapsC X ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨C, hC⟩ := exists_mem_of_ne_empty (CSp_nonempty X)
  have hid_mem : RELAT_1.id (TARSKI.union C) ∈ FuncsC X :=
    th17.mpr ⟨C, C, hC, hC, id, id_isFunctionOf (TARSKI.union C)⟩
  have hm : TARSKI.pair (TARSKI.pair C C) (RELAT_1.id (TARSKI.union C)) ∈ MapsC X := by
    apply mem_MapsC.mpr
    refine ⟨C, C, RELAT_1.id (TARSKI.union C), hC, hC, hid_mem, rfl, id,
      id_isFunctionOf (TARSKI.union C), ?_⟩
    intro x y hxy
    have ⟨hx, hy⟩ := th16 hC hxy
    rw [FUNCT_1.th18 hx, FUNCT_1.th18 hy]
    exact hxy
  intro h; rw [h] at hm; exact not_mem_empty _ hm

/-- `COH_SP:18` (`Th18`) — decomposition of `l ∈ MapsC(X)`. -/
theorem th18 {X l : TarskiSet.{u}} (hl : l ∈ MapsC X) :
    ∃ g C1 C2, g ∈ FuncsC X ∧ C1 ∈ CSp X ∧ C2 ∈ CSp X ∧
      l = TARSKI.pair (TARSKI.pair C1 C2) g ∧
      (TARSKI.union C2 = ∅ → TARSKI.union C1 = ∅) ∧
      FUNCT_2.isFunctionOf g (TARSKI.union C1) (TARSKI.union C2) ∧
      ∀ x y, TARSKI.upair x y ∈ C1 →
        TARSKI.upair (FUNCT_1.apply g x) (FUNCT_1.apply g y) ∈ C2 := by
  obtain ⟨C1, C2, g, hC1, hC2, hg, rfl, hne, hfun, hpres⟩ := mem_MapsC.mp hl
  exact ⟨g, C1, C2, hg, hC1, hC2, rfl, hne, hfun, hpres⟩

/-- `COH_SP:19` (`Th19`) — constructor for `[[C1, C2], f] ∈ MapsC(X)`. -/
theorem th19 {X C1 C2 f : TarskiSet.{u}} (hC1 : C1 ∈ CSp X) (hC2 : C2 ∈ CSp X)
    (hf : FUNCT_2.isFunctionOf f (TARSKI.union C1) (TARSKI.union C2))
    (hne : TARSKI.union C2 = ∅ → TARSKI.union C1 = ∅)
    (hpres : ∀ x y, TARSKI.upair x y ∈ C1 →
      TARSKI.upair (FUNCT_1.apply f x) (FUNCT_1.apply f y) ∈ C2) :
    TARSKI.pair (TARSKI.pair C1 C2) f ∈ MapsC X := by
  have hfM : f ∈ FuncsC X := th17.mpr ⟨C1, C2, hC1, hC2, hne, hf⟩
  exact mem_MapsC.mpr ⟨C1, C2, f, hC1, hC2, hfM, rfl, hne, hf, hpres⟩

/-- Cluster registration: `l`2 is Function-like Relation-like`. -/
theorem MapsC_snd_isFunction {X l : TarskiSet.{u}} (hl : l ∈ MapsC X) :
    FUNCT_1.isFunction (XTUPLE_0.snd l) := by
  obtain ⟨g, C1, C2, _, _, _, rfl, _, hfun, _⟩ := th18 hl
  rw [XTUPLE_0.snd_pair]
  exact hfun.1.1

/-- `COH_SP:def 7` — `dom l = l`1`1` for `l ∈ MapsC(X)`. -/
noncomputable def domC (l : TarskiSet.{u}) : TarskiSet.{u} :=
  XTUPLE_0.fst (XTUPLE_0.fst l)

/-- `COH_SP:def 8` — `cod l = l`1`2` for `l ∈ MapsC(X)`. -/
noncomputable def codC (l : TarskiSet.{u}) : TarskiSet.{u} :=
  XTUPLE_0.snd (XTUPLE_0.fst l)

theorem domC_mem {X l : TarskiSet.{u}} (hl : l ∈ MapsC X) : domC l ∈ CSp X := by
  obtain ⟨g, C1, C2, _, hC1, _, rfl, _, _, _⟩ := th18 hl
  rw [domC, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair]; exact hC1

theorem codC_mem {X l : TarskiSet.{u}} (hl : l ∈ MapsC X) : codC l ∈ CSp X := by
  obtain ⟨g, C1, C2, _, _, hC2, rfl, _, _, _⟩ := th18 hl
  rw [codC, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]; exact hC2

/-- `COH_SP:20` (`Th20`) — `l = [[dom l, cod l], l`2]`. -/
theorem th20 {X l : TarskiSet.{u}} (hl : l ∈ MapsC X) :
    l = TARSKI.pair (TARSKI.pair (domC l) (codC l)) (XTUPLE_0.snd l) := by
  obtain ⟨g, C1, C2, _, _, _, rfl, _, _, _⟩ := th18 hl
  rw [domC, codC, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.snd_pair]

/-- `COH_SP:Lm1` — extensionality of `MapsC(X)` morphisms. -/
theorem lm1 {X l1 l2 : TarskiSet.{u}} (hl1 : l1 ∈ MapsC X) (hl2 : l2 ∈ MapsC X)
    (h1 : XTUPLE_0.snd l1 = XTUPLE_0.snd l2) (h2 : domC l1 = domC l2) (h3 : codC l1 = codC l2) :
    l1 = l2 := by
  rw [th20 hl1, th20 hl2, h1, h2, h3]

/-- `COH_SP:def 9` — `id$ C = [[C, C], id (union C)]`. -/
noncomputable def idC (C : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.pair (TARSKI.pair C C) (RELAT_1.id (TARSKI.union C))

theorem idC_mem {X C : TarskiSet.{u}} (hC : C ∈ CSp X) : idC C ∈ MapsC X := by
  apply th19 hC hC (id_isFunctionOf (TARSKI.union C)) id
  intro x y hxy
  have ⟨hx, hy⟩ := th16 hC hxy
  rw [FUNCT_1.th18 hx, FUNCT_1.th18 hy]
  exact hxy

/-- `COH_SP:21` (`Th21`) — properties of `l`2` for `l ∈ MapsC(X)`. -/
theorem th21 {X l : TarskiSet.{u}} (hl : l ∈ MapsC X) :
    (TARSKI.union (codC l) ≠ ∅ ∨ TARSKI.union (domC l) = ∅) ∧
    FUNCT_2.isFunctionOf (XTUPLE_0.snd l) (TARSKI.union (domC l)) (TARSKI.union (codC l)) ∧
    ∀ x y, TARSKI.upair x y ∈ domC l →
      TARSKI.upair (FUNCT_1.apply (XTUPLE_0.snd l) x) (FUNCT_1.apply (XTUPLE_0.snd l) y) ∈ codC l := by
  obtain ⟨g, C1, C2, _, _, _, rfl, hne, hfun, hpres⟩ := th18 hl
  rw [domC, codC, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.snd_pair]
  refine ⟨?_, hfun, hpres⟩
  by_cases h : TARSKI.union C2 = ∅
  · exact Or.inr (hne h)
  · exact Or.inl h

/-- `COH_SP:def 10` — `l2 * l1 = [[dom l1, cod l2], l2`2 * l1`2]`. -/
noncomputable def compC (l2 l1 : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.pair (TARSKI.pair (domC l1) (codC l2)) (RELAT_1.comp (XTUPLE_0.snd l1) (XTUPLE_0.snd l2))

theorem compC_mem {X l1 l2 : TarskiSet.{u}} (hl1 : l1 ∈ MapsC X) (hl2 : l2 ∈ MapsC X)
    (hdom : codC l1 = domC l2) : compC l2 l1 ∈ MapsC X := by
  have ⟨hne1, hf1, hp1⟩ := th21 hl1
  have ⟨hne2, hf2, hp2⟩ := th21 hl2
  have hne1' : TARSKI.union (codC l1) = ∅ → TARSKI.union (domC l1) = ∅ :=
    fun h => hne1.elim (fun hne => absurd h hne) id
  have hne2' : TARSKI.union (codC l2) = ∅ → TARSKI.union (domC l2) = ∅ :=
    fun h => hne2.elim (fun hne => absurd h hne) id
  have hf2' : FUNCT_2.isFunctionOf (XTUPLE_0.snd l2) (TARSKI.union (codC l1)) (TARSKI.union (codC l2)) :=
    hdom ▸ hf2
  have hne2'' : TARSKI.union (codC l2) = ∅ → TARSKI.union (codC l1) = ∅ :=
    fun h => hdom ▸ hne2' h
  have hcomp_fun : FUNCT_2.isFunctionOf (RELAT_1.comp (XTUPLE_0.snd l1) (XTUPLE_0.snd l2))
      (TARSKI.union (domC l1)) (TARSKI.union (codC l2)) :=
    isFunctionOf_comp_clean hf1 hf2' hne1' hne2''
  apply th19 (domC_mem hl1) (codC_mem hl2) hcomp_fun (fun h => hne1' (hne2'' h))
  intro x y hxy
  have ⟨hx, hy⟩ := th16 (domC_mem hl1) hxy
  have hcod_ne : TARSKI.union (codC l1) ≠ ∅ := by
    intro h0; have h1 := hne1' h0; rw [h1] at hx; exact not_mem_empty x hx
  have hdomf1 : RELAT_1.dom (XTUPLE_0.snd l1) = TARSKI.union (domC l1) :=
    hf1.2.1 hcod_ne
  have hfx : FUNCT_1.apply (RELAT_1.comp (XTUPLE_0.snd l1) (XTUPLE_0.snd l2)) x =
      FUNCT_1.apply (XTUPLE_0.snd l2) (FUNCT_1.apply (XTUPLE_0.snd l1) x) :=
    FUNCT_1.th13 hf1.1.1.2 hf2.1.1.2 (hdomf1.symm ▸ hx)
  have hfy : FUNCT_1.apply (RELAT_1.comp (XTUPLE_0.snd l1) (XTUPLE_0.snd l2)) y =
      FUNCT_1.apply (XTUPLE_0.snd l2) (FUNCT_1.apply (XTUPLE_0.snd l1) y) :=
    FUNCT_1.th13 hf1.1.1.2 hf2.1.1.2 (hdomf1.symm ▸ hy)
  rw [hfx, hfy]
  exact hp2 _ _ (hdom ▸ hp1 x y hxy)

/-- `COH_SP:22` (`Th22`) — `dom l2 = cod l1 → (l2*l1)`2 = l2`2*l1`2 ∧ dom(l2*l1) = dom l1 ∧ cod(l2*l1) = cod l2`. -/
theorem th22 {l1 l2 : TarskiSet.{u}} (_h : domC l2 = codC l1) :
    XTUPLE_0.snd (compC l2 l1) = RELAT_1.comp (XTUPLE_0.snd l1) (XTUPLE_0.snd l2) ∧
    domC (compC l2 l1) = domC l1 ∧ codC (compC l2 l1) = codC l2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact XTUPLE_0.snd_pair _ _
  · simp only [compC, domC, XTUPLE_0.fst_pair]
  · simp only [compC, codC, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- `COH_SP:23` (`Th23`) — associativity of `compC`. -/
theorem th23 {X l1 l2 l3 : TarskiSet.{u}}
    (hl1 : l1 ∈ MapsC X) (hl2 : l2 ∈ MapsC X) (hl3 : l3 ∈ MapsC X)
    (h12 : domC l2 = codC l1) (h23 : domC l3 = codC l2) :
    compC l3 (compC l2 l1) = compC (compC l3 l2) l1 := by
  have hl21 : compC l2 l1 ∈ MapsC X := compC_mem hl1 hl2 h12.symm
  have hl32 : compC l3 l2 ∈ MapsC X := compC_mem hl2 hl3 h23.symm
  have ⟨hs21, hd21, hc21⟩ := th22 h12
  have ⟨hs32, hd32, hc32⟩ := th22 h23
  have hl3_21 : compC l3 (compC l2 l1) ∈ MapsC X := compC_mem hl21 hl3 (hc21.trans h23.symm)
  have hl32_1 : compC (compC l3 l2) l1 ∈ MapsC X := compC_mem hl1 hl32 (h12.symm.trans hd32.symm)
  have ⟨hsL, hdL, hcL⟩ := th22 (h23.trans hc21.symm)
  have ⟨hsR, hdR, hcR⟩ := th22 (hd32.trans h12)
  apply lm1 hl3_21 hl32_1
  · rw [hsL, hsR, hs21, hs32]
    exact RELAT_1.th36
  · rw [hdL, hd21, hdR]
  · rw [hcL, hcR, hc32]

/-- `COH_SP:24` (`Th24`) — `(id$ C)`2 = id (union C) ∧ dom (id$ C) = C ∧ cod (id$ C) = C`. -/
theorem th24 (C : TarskiSet.{u}) :
    XTUPLE_0.snd (idC C) = RELAT_1.id (TARSKI.union C) ∧
    domC (idC C) = C ∧ codC (idC C) = C := by
  refine ⟨XTUPLE_0.snd_pair _ _, ?_, ?_⟩
  · simp only [idC, domC, XTUPLE_0.fst_pair]
  · simp only [idC, codC, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- `COH_SP:25` (`Th25`) — `l * id$(dom l) = l ∧ id$(cod l) * l = l`. -/
theorem th25 {X l : TarskiSet.{u}} (hl : l ∈ MapsC X) :
    compC l (idC (domC l)) = l ∧ compC (idC (codC l)) l = l := by
  have ⟨_, hfun, _⟩ := th21 hl
  have hrel : RELAT_1.isRelation (XTUPLE_0.snd l) := hfun.1.1.1
  have hdom_sub : RELAT_1.dom (XTUPLE_0.snd l) ⊆ TARSKI.union (domC l) :=
    fun x hx => RELSET_1.relationOf_defined hfun.1.2 x hx
  have hrng_sub : RELAT_1.rng (XTUPLE_0.snd l) ⊆ TARSKI.union (codC l) :=
    fun y hy => RELSET_1.relationOf_valued hfun.1.2 y hy
  constructor
  · have hid : idC (domC l) ∈ MapsC X := idC_mem (domC_mem hl)
    have ⟨hs_id, hd_id, hc_id⟩ := th24 (domC l)
    have hcomp : compC l (idC (domC l)) ∈ MapsC X := compC_mem hid hl hc_id
    have ⟨hs, hd, hc⟩ := th22 hc_id.symm
    apply lm1 hcomp hl
    · rw [hs, hs_id]
      exact RELAT_1.th51 hrel hdom_sub
    · rw [hd, hd_id]
    · rw [hc]
  · have hid : idC (codC l) ∈ MapsC X := idC_mem (codC_mem hl)
    have ⟨hs_id, hd_id, hc_id⟩ := th24 (codC l)
    have hcomp : compC (idC (codC l)) l ∈ MapsC X := compC_mem hl hid hd_id.symm
    have ⟨hs, hd, hc⟩ := th22 hd_id
    apply lm1 hcomp hl
    · rw [hs, hs_id]
      exact RELAT_1.th53 hrel hrng_sub
    · rw [hd]
    · rw [hc, hc_id]

theorem CDom_exists (X : TarskiSet.{u}) :
    ∃ f : TarskiSet.{u}, FUNCT_2.isFunctionOf f (MapsC X) (CSp X) ∧
      ∀ l, l ∈ MapsC X → FUNCT_1.apply f l = domC l := by
  obtain ⟨f, hfun, hdom, happ⟩ := FUNCT_1.sch_Lambda (MapsC X) domC
  refine ⟨f, ⟨⟨hfun, ?_⟩, ⟨fun _ => hdom, fun h => absurd h (CSp_nonempty X)⟩⟩,
    fun l hl => happ l hl⟩
  intro z hz
  obtain ⟨x, y, rfl⟩ := hfun.1 z hz
  have hxd : x ∈ MapsC X := hdom ▸ (RELAT_1.dom_iff f x).mpr ⟨y, hz⟩
  have hy : y = domC x := by
    have h1 := ((FUNCT_1.th1 hfun.2).mp hz).2
    exact h1.trans (happ x hxd)
  rw [hy]
  exact ZFMISC_1.th87.mpr ⟨hxd, domC_mem hxd⟩

/-- `COH_SP:def 11` — `CDom X : MapsC(X) → CSp(X)`. -/
noncomputable def CDom (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (CDom_exists X)

theorem CDom_isFunctionOf (X : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (CDom X) (MapsC X) (CSp X) :=
  (Classical.choose_spec (CDom_exists X)).1

theorem def11 {X l : TarskiSet.{u}} (hl : l ∈ MapsC X) :
    FUNCT_1.apply (CDom X) l = domC l :=
  (Classical.choose_spec (CDom_exists X)).2 l hl

theorem CCod_exists (X : TarskiSet.{u}) :
    ∃ f : TarskiSet.{u}, FUNCT_2.isFunctionOf f (MapsC X) (CSp X) ∧
      ∀ l, l ∈ MapsC X → FUNCT_1.apply f l = codC l := by
  obtain ⟨f, hfun, hdom, happ⟩ := FUNCT_1.sch_Lambda (MapsC X) codC
  refine ⟨f, ⟨⟨hfun, ?_⟩, ⟨fun _ => hdom, fun h => absurd h (CSp_nonempty X)⟩⟩,
    fun l hl => happ l hl⟩
  intro z hz
  obtain ⟨x, y, rfl⟩ := hfun.1 z hz
  have hxd : x ∈ MapsC X := hdom ▸ (RELAT_1.dom_iff f x).mpr ⟨y, hz⟩
  have hy : y = codC x := by
    have h1 := ((FUNCT_1.th1 hfun.2).mp hz).2
    exact h1.trans (happ x hxd)
  rw [hy]
  exact ZFMISC_1.th87.mpr ⟨hxd, codC_mem hxd⟩

/-- `COH_SP:def 12` — `CCod X : MapsC(X) → CSp(X)`. -/
noncomputable def CCod (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (CCod_exists X)

theorem CCod_isFunctionOf (X : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (CCod X) (MapsC X) (CSp X) :=
  (Classical.choose_spec (CCod_exists X)).1

theorem def12 {X l : TarskiSet.{u}} (hl : l ∈ MapsC X) :
    FUNCT_1.apply (CCod X) l = codC l :=
  (Classical.choose_spec (CCod_exists X)).2 l hl

theorem CComp_exists (X : TarskiSet.{u}) :
    ∃ h : TarskiSet.{u},
      PARTFUN1.isPartFunc h (ZFMISC_1.product (MapsC X) (MapsC X)) (MapsC X) ∧
      (∀ l2 l1, l2 ∈ MapsC X → l1 ∈ MapsC X →
        (TARSKI.pair l2 l1 ∈ RELAT_1.dom h ↔ domC l2 = codC l1)) ∧
      (∀ l2 l1, l2 ∈ MapsC X → l1 ∈ MapsC X → domC l2 = codC l1 →
        FUNCT_1.apply h (TARSKI.pair l2 l1) = compC l2 l1) := by
  obtain ⟨D, hD⟩ := XBOOLE_0.sch_separation (ZFMISC_1.product (MapsC X) (MapsC X))
    (fun p => domC (XTUPLE_0.fst p) = codC (XTUPLE_0.snd p))
  obtain ⟨h, hfun, hdom, happ⟩ := FUNCT_1.sch_Lambda D
    (fun p => compC (XTUPLE_0.fst p) (XTUPLE_0.snd p))
  have hpart : PARTFUN1.isPartFunc h (ZFMISC_1.product (MapsC X) (MapsC X)) (MapsC X) := by
    refine PARTFUN1.partFunc_of hfun ?_ ?_
    · intro p hp; rw [hdom] at hp; exact ((hD p).mp hp).1
    · intro y hy
      rcases (FUNCT_1.def3 hfun.2).mp hy with ⟨p, hp, rfl⟩
      rw [hdom] at hp
      have ⟨hpM, hpeq⟩ := (hD p).mp hp
      obtain ⟨l2, l1, hl2, hl1, rfl⟩ := (ZFMISC_1.def2 (MapsC X) (MapsC X) p).mp hpM
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hpeq
      rw [happ _ hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact compC_mem hl1 hl2 hpeq.symm
  refine ⟨h, hpart, ?_, ?_⟩
  · intro l2 l1 hl2 hl1
    rw [hdom, hD, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact ⟨fun hp => hp.2, fun heq => ⟨ZFMISC_1.th87.mpr ⟨hl2, hl1⟩, heq⟩⟩
  · intro l2 l1 hl2 hl1 heq
    have hp : TARSKI.pair l2 l1 ∈ D :=
      (hD _).mpr ⟨ZFMISC_1.th87.mpr ⟨hl2, hl1⟩, by rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]; exact heq⟩
    rw [happ _ hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- `COH_SP:def 13` — `CComp X`, partial composition on `MapsC(X)`. -/
noncomputable def CComp (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (CComp_exists X)

theorem CComp_isPartFunc (X : TarskiSet.{u}) :
    PARTFUN1.isPartFunc (CComp X) (ZFMISC_1.product (MapsC X) (MapsC X)) (MapsC X) :=
  (Classical.choose_spec (CComp_exists X)).1

theorem def13_dom {X l2 l1 : TarskiSet.{u}} (hl2 : l2 ∈ MapsC X) (hl1 : l1 ∈ MapsC X) :
    TARSKI.pair l2 l1 ∈ RELAT_1.dom (CComp X) ↔ domC l2 = codC l1 :=
  (Classical.choose_spec (CComp_exists X)).2.1 l2 l1 hl2 hl1

theorem def13_apply {X l2 l1 : TarskiSet.{u}} (hl2 : l2 ∈ MapsC X) (hl1 : l1 ∈ MapsC X)
    (heq : domC l2 = codC l1) :
    FUNCT_1.apply (CComp X) (TARSKI.pair l2 l1) = compC l2 l1 :=
  (Classical.choose_spec (CComp_exists X)).2.2 l2 l1 hl2 hl1 heq

/-- `COH_SP:def 15` — `CohCat(X)`, the category of coherent spaces over subsets of `X`.
    (`Def14` and `Th26` are canceled in Mizar.) -/
noncomputable def CohCat (X : TarskiSet.{u}) : CAT_1.CatStr.{u} where
  carrier := CSp X
  carrier' := MapsC X
  Source := CDom X
  Target := CCod X
  source_fun := CDom_isFunctionOf X
  target_fun := CCod_isFunctionOf X
  Comp := CComp X
  hComp := CComp_isPartFunc X

theorem CohCat_nonempty (X : TarskiSet.{u}) :
    ¬ STRUCT_0.isEmpty (CohCat X).toOneSorted :=
  CSp_nonempty X

theorem CohCat_nonvoid (X : TarskiSet.{u}) :
    ¬ STRUCT_0.isVoid (CohCat X).toTwoSorted :=
  MapsC_nonempty X

private theorem CohCat_dom {X f : TarskiSet.{u}} (hf : f ∈ MapsC X) :
    CAT_1.dom (CohCat X) f = domC f := by
  rw [CAT_1.dom, GRAPH_1.def1 (CohCat_nonvoid X) (CohCat_nonempty X)]
  exact def11 hf

private theorem CohCat_cod {X f : TarskiSet.{u}} (hf : f ∈ MapsC X) :
    CAT_1.cod (CohCat X) f = codC f := by
  rw [CAT_1.cod, GRAPH_1.def2 (CohCat_nonvoid X) (CohCat_nonempty X)]
  exact def12 hf

/-- Cluster registration: `CohCat(X)` is `Category-like`. -/
theorem CohCat_isCategoryLike (X : TarskiSet.{u}) : CAT_1.isCategoryLike (CohCat X) := by
  intro f g hf hg
  show TARSKI.pair g f ∈ RELAT_1.dom (CComp X) ↔ CAT_1.dom (CohCat X) g = CAT_1.cod (CohCat X) f
  rw [CohCat_dom hg, CohCat_cod hf]
  exact def13_dom hg hf

/-- Cluster registration: `CohCat(X)` is `transitive`. -/
theorem CohCat_isTransitive (X : TarskiSet.{u}) : CAT_1.isTransitive (CohCat X) := by
  intro f g hf hg hdom
  rw [CohCat_dom hg, CohCat_cod hf] at hdom
  have hcomp : CAT_1.comp (CohCat X) g f = compC g f := def13_apply hg hf hdom
  have hmem : compC g f ∈ MapsC X := compC_mem hf hg hdom.symm
  rw [hcomp, CohCat_dom hmem, CohCat_cod hmem, CohCat_dom hf, CohCat_cod hg]
  have ⟨_, hd, hc⟩ := th22 hdom
  exact ⟨hd, hc⟩

/-- Cluster registration: `CohCat(X)` is `associative`. -/
theorem CohCat_isAssociative (X : TarskiSet.{u}) : CAT_1.isAssociative (CohCat X) := by
  intro f g h hf hg hh hhg hgf
  rw [CohCat_dom hh, CohCat_cod hg] at hhg
  rw [CohCat_dom hg, CohCat_cod hf] at hgf
  have hgf_eq : CAT_1.comp (CohCat X) g f = compC g f := def13_apply hg hf hgf
  have hhg_eq : CAT_1.comp (CohCat X) h g = compC h g := def13_apply hh hg hhg
  have hgf_mem : compC g f ∈ MapsC X := compC_mem hf hg hgf.symm
  have hhg_mem : compC h g ∈ MapsC X := compC_mem hg hh hhg.symm
  have ⟨_, _, hc_gf⟩ := th22 hgf
  have ⟨_, hd_hg, _⟩ := th22 hhg
  rw [hgf_eq, hhg_eq]
  have hL : CAT_1.comp (CohCat X) h (compC g f) = compC h (compC g f) :=
    def13_apply hh hgf_mem (hhg.trans hc_gf.symm)
  have hR : CAT_1.comp (CohCat X) (compC h g) f = compC (compC h g) f :=
    def13_apply hhg_mem hf (hd_hg.trans hgf)
  rw [hL, hR]
  exact th23 hf hg hh hgf hhg

/-- Cluster registration: `CohCat(X)` is `reflexive`. -/
theorem CohCat_isReflexive (X : TarskiSet.{u}) : CAT_1.isReflexive (CohCat X) := by
  intro a ha
  have hid : idC a ∈ MapsC X := idC_mem ha
  have ⟨_, hd, hc⟩ := th24 a
  have hmem : idC a ∈ CAT_1.Hom (CohCat X) a a := by
    rw [CAT_1.mem_Hom]
    exact ⟨hid, (CohCat_dom hid).trans hd, (CohCat_cod hid).trans hc⟩
  intro he; rw [he] at hmem; exact not_mem_empty _ hmem

/-- Cluster registration: `CohCat(X)` is `with_identities`. -/
theorem CohCat_withIdentities (X : TarskiSet.{u}) : CAT_1.withIdentities (CohCat X) := by
  intro a ha
  have hid : idC a ∈ MapsC X := idC_mem ha
  have ⟨_, hd, hc⟩ := th24 a
  have hid_hom : CAT_1.isMorphismOf (CohCat X) a a (idC a) :=
    CAT_1.mem_Hom.mpr ⟨hid, (CohCat_dom hid).trans hd, (CohCat_cod hid).trans hc⟩
  refine ⟨idC a, hid_hom, fun b _ => ⟨?_, ?_⟩⟩
  · intro g hg
    have ⟨hgM, hg_dom, _⟩ := CAT_1.mem_Hom.mp hg
    rw [CohCat_dom hgM] at hg_dom
    have hcomp : CAT_1.comp (CohCat X) g (idC a) = compC g (idC a) :=
      def13_apply hgM hid (hg_dom.trans hc.symm)
    rw [hcomp, ← hg_dom]
    exact (th25 hgM).1
  · intro f hf
    have ⟨hfM, _, hf_cod⟩ := CAT_1.mem_Hom.mp hf
    rw [CohCat_cod hfM] at hf_cod
    have hcomp : CAT_1.comp (CohCat X) (idC a) f = compC (idC a) f :=
      def13_apply hid hfM (hd.trans hf_cod.symm)
    rw [hcomp, ← hf_cod]
    exact (th25 hfM).2

/-- Combined registration: `CohCat(X)` is a `Category`. -/
theorem CohCat_isCategory (X : TarskiSet.{u}) : CAT_1.isCategory (CohCat X) :=
  ⟨CohCat_nonempty X, CohCat_nonvoid X, CohCat_isCategoryLike X,
   CohCat_isTransitive X, CohCat_isAssociative X, CohCat_isReflexive X,
   CohCat_withIdentities X⟩

/-! ## Category of Tolerance Spaces `TolCat(X)` (`Def16`–`Def29`, `Th27`–`Th47`, `LmX`) -/

/-- `COH_SP:def 16` — `Toler(X)`, the set of all tolerances on `X`. -/
noncomputable def Toler (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool (ZFMISC_1.product X X))
    (fun R => EQREL_1.isTolerance X R))

theorem def16 (X x : TarskiSet.{u}) :
    x ∈ Toler X ↔ EQREL_1.isTolerance X x := by
  have hspec := Classical.choose_spec
    (XBOOLE_0.sch_separation (ZFMISC_1.bool (ZFMISC_1.product X X))
      (fun R => EQREL_1.isTolerance X R)) x
  rw [Toler, hspec, ZFMISC_1.def1]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- Cluster registration: `Toler(X) is non empty`. -/
theorem Toler_nonempty (X : TarskiSet.{u}) : Toler X ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have h0 : EQREL_1.nabla X ∈ Toler X :=
    (def16 X _).mpr (EQREL_1.isEquivalenceRelation_isTolerance (EQREL_1.th4 X))
  rw [h] at h0; exact not_mem_empty _ h0

/-- `COH_SP:def 17` — `Toler_on_subsets(X)`, tolerances on subsets of `X`. -/
noncomputable def Toler_on_subsets (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool (ZFMISC_1.product X X))
    (fun R => ∃ A, A ⊆ X ∧ EQREL_1.isTolerance A R))

/-- `COH_SP:27` (`Th27`) — `x ∈ Toler_on_subsets(X) ↔ ∃ A ⊆ X, x is Tolerance of A`. -/
theorem th27 {X x : TarskiSet.{u}} :
    x ∈ Toler_on_subsets X ↔ ∃ A, A ⊆ X ∧ EQREL_1.isTolerance A x := by
  have hspec := Classical.choose_spec
    (XBOOLE_0.sch_separation (ZFMISC_1.bool (ZFMISC_1.product X X))
      (fun R => ∃ A, A ⊆ X ∧ EQREL_1.isTolerance A R)) x
  rw [Toler_on_subsets, hspec, ZFMISC_1.def1]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨A, hAX, hT⟩
  exact XBOOLE_1.th1 hT.1 (ZFMISC_1.th96 hAX hAX)

/-- Cluster registration: `Toler_on_subsets(X) is non empty`. -/
theorem Toler_on_subsets_nonempty (X : TarskiSet.{u}) :
    Toler_on_subsets X ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have h0 : EQREL_1.nabla X ∈ Toler_on_subsets X :=
    th27.mpr ⟨X, fun _ hx => hx, EQREL_1.isEquivalenceRelation_isTolerance (EQREL_1.th4 X)⟩
  rw [h] at h0; exact not_mem_empty _ h0

/-- `COH_SP:28` (`Th28`) — `Total a ∈ Toler(a)`. -/
theorem th28 (a : TarskiSet.{u}) : EQREL_1.nabla a ∈ Toler a :=
  (def16 a _).mpr (EQREL_1.isEquivalenceRelation_isTolerance (EQREL_1.th4 a))

/-- `COH_SP:29` (`Th29`) — `{} ∈ Toler_on_subsets(X)`. -/
theorem th29 (X : TarskiSet.{u}) : (∅ : TarskiSet.{u}) ∈ Toler_on_subsets X := by
  apply th27.mpr
  refine ⟨∅, XBOOLE_1.th2, ?_⟩
  have h0 : EQREL_1.nabla (∅ : TarskiSet.{u}) = ∅ := by
    apply eq_of_mem; intro z
    refine ⟨fun hz => ?_, fun hz => (not_mem_empty z hz).elim⟩
    obtain ⟨x, _, hx, _, _⟩ := (ZFMISC_1.def2 ∅ ∅ z).mp hz
    exact (not_mem_empty x hx).elim
  have htol0 := EQREL_1.isEquivalenceRelation_isTolerance (EQREL_1.th4 (∅ : TarskiSet.{u}))
  rw [h0] at htol0; exact htol0

/-- `COH_SP:30` (`Th30`) — `a ⊆ X → Total a ∈ Toler_on_subsets(X)`. -/
theorem th30 {X a : TarskiSet.{u}} (ha : a ⊆ X) :
    EQREL_1.nabla a ∈ Toler_on_subsets X :=
  th27.mpr ⟨a, ha, EQREL_1.isEquivalenceRelation_isTolerance (EQREL_1.th4 a)⟩

/-- `COH_SP:31` (`Th31`) — `a ⊆ X → id a ∈ Toler_on_subsets(X)`. -/
theorem th31 {X a : TarskiSet.{u}} (ha : a ⊆ X) :
    RELAT_1.id a ∈ Toler_on_subsets X :=
  th27.mpr ⟨a, ha, EQREL_1.isEquivalenceRelation_isTolerance (EQREL_1.th3 a)⟩

/-- `COH_SP:32` (`Th32`) — `Total X ∈ Toler_on_subsets(X)`. -/
theorem th32 (X : TarskiSet.{u}) : EQREL_1.nabla X ∈ Toler_on_subsets X :=
  th30 (fun _ h => h)

/-- `COH_SP:33` (`Th33`) — `id X ∈ Toler_on_subsets(X)`. -/
theorem th33 (X : TarskiSet.{u}) : RELAT_1.id X ∈ Toler_on_subsets X :=
  th31 (fun _ h => h)

/-- `COH_SP:def 18` — `TOL(X) = { [t, Y] | t ∈ Toler_on_subsets(X) ∧ Y ⊆ X ∧ t is Tolerance of Y }`. -/
noncomputable def TOL (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation
    (ZFMISC_1.product (Toler_on_subsets X) (ZFMISC_1.bool X))
    (fun p => ∃ t Y, t ∈ Toler_on_subsets X ∧ Y ⊆ X ∧ p = TARSKI.pair t Y ∧
      EQREL_1.isTolerance Y t))

theorem mem_TOL {X p : TarskiSet.{u}} :
    p ∈ TOL X ↔ ∃ t Y, t ∈ Toler_on_subsets X ∧ Y ⊆ X ∧ p = TARSKI.pair t Y ∧
      EQREL_1.isTolerance Y t := by
  have hspec := Classical.choose_spec
    (XBOOLE_0.sch_separation
      (ZFMISC_1.product (Toler_on_subsets X) (ZFMISC_1.bool X))
      (fun p => ∃ t Y, t ∈ Toler_on_subsets X ∧ Y ⊆ X ∧ p = TARSKI.pair t Y ∧
        EQREL_1.isTolerance Y t)) p
  rw [TOL, hspec]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨t, Y, ht, hY, rfl, _⟩
  exact ZFMISC_1.th87.mpr ⟨ht, (ZFMISC_1.def1 X Y).mpr hY⟩

/-- `COH_SP:34` (`Th34`) — `[{}, {}] ∈ TOL(X)`. -/
theorem th34 (X : TarskiSet.{u}) :
    TARSKI.pair (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}) ∈ TOL X := by
  apply mem_TOL.mpr
  refine ⟨∅, ∅, th29 X, XBOOLE_1.th2, rfl, ?_⟩
  have h0 : EQREL_1.nabla (∅ : TarskiSet.{u}) = ∅ := by
    apply eq_of_mem; intro z
    refine ⟨fun hz => ?_, fun hz => (not_mem_empty z hz).elim⟩
    obtain ⟨x, _, hx, _, _⟩ := (ZFMISC_1.def2 ∅ ∅ z).mp hz
    exact (not_mem_empty x hx).elim
  have htol0 := EQREL_1.isEquivalenceRelation_isTolerance (EQREL_1.th4 (∅ : TarskiSet.{u}))
  rw [h0] at htol0; exact htol0

/-- Cluster registration: `TOL(X) is non empty`. -/
theorem TOL_nonempty (X : TarskiSet.{u}) : TOL X ≠ (∅ : TarskiSet.{u}) := by
  intro h; have h0 := th34 X; rw [h] at h0; exact not_mem_empty _ h0

/-- `COH_SP:35` (`Th35`) — `a ⊆ X → [id a, a] ∈ TOL(X)`. -/
theorem th35 {X a : TarskiSet.{u}} (ha : a ⊆ X) :
    TARSKI.pair (RELAT_1.id a) a ∈ TOL X :=
  mem_TOL.mpr ⟨RELAT_1.id a, a, th31 ha, ha, rfl,
    EQREL_1.isEquivalenceRelation_isTolerance (EQREL_1.th3 a)⟩

/-- `COH_SP:36` (`Th36`) — `a ⊆ X → [Total a, a] ∈ TOL(X)`. -/
theorem th36 {X a : TarskiSet.{u}} (ha : a ⊆ X) :
    TARSKI.pair (EQREL_1.nabla a) a ∈ TOL X :=
  mem_TOL.mpr ⟨EQREL_1.nabla a, a, th30 ha, ha, rfl,
    EQREL_1.isEquivalenceRelation_isTolerance (EQREL_1.th4 a)⟩

/-- `COH_SP:37` (`Th37`) — `[id X, X] ∈ TOL(X)`. -/
theorem th37 (X : TarskiSet.{u}) : TARSKI.pair (RELAT_1.id X) X ∈ TOL X :=
  th35 (fun _ h => h)

/-- `COH_SP:38` (`Th38`) — `[Total X, X] ∈ TOL(X)`. -/
theorem th38 (X : TarskiSet.{u}) : TARSKI.pair (EQREL_1.nabla X) X ∈ TOL X :=
  th36 (fun _ h => h)

/-- Redefinition: for `T ∈ TOL(X)`, `T`2 ⊆ X`. -/
theorem TOL_snd_subset {X T : TarskiSet.{u}} (hT : T ∈ TOL X) :
    XTUPLE_0.snd T ⊆ X := by
  obtain ⟨t, Y, _, hY, rfl, _⟩ := mem_TOL.mp hT
  rw [XTUPLE_0.snd_pair]; exact hY

/-- Redefinition: for `T ∈ TOL(X)`, `T`1` is a `Tolerance of T`2`. -/
theorem TOL_fst_isTolerance {X T : TarskiSet.{u}} (hT : T ∈ TOL X) :
    EQREL_1.isTolerance (XTUPLE_0.snd T) (XTUPLE_0.fst T) := by
  obtain ⟨t, Y, _, _, rfl, htol⟩ := mem_TOL.mp hT
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]; exact htol

/-- `COH_SP:def 19` — `FuncsT(X)`, union of `Funcs(T`2, TT`2)` over `T, TT ∈ TOL(X)`. -/
noncomputable def FuncsT (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool (ZFMISC_1.product X X))
    (fun f => ∃ T1 T2, T1 ∈ TOL X ∧ T2 ∈ TOL X ∧
      (XTUPLE_0.snd T2 = ∅ → XTUPLE_0.snd T1 = ∅) ∧
      FUNCT_2.isFunctionOf f (XTUPLE_0.snd T1) (XTUPLE_0.snd T2)))

/-- `COH_SP:39` (`Th39`) — characterization of `x ∈ FuncsT(X)`. -/
theorem th39 {X x : TarskiSet.{u}} :
    x ∈ FuncsT X ↔ ∃ T1 T2, T1 ∈ TOL X ∧ T2 ∈ TOL X ∧
      (XTUPLE_0.snd T2 = ∅ → XTUPLE_0.snd T1 = ∅) ∧
      FUNCT_2.isFunctionOf x (XTUPLE_0.snd T1) (XTUPLE_0.snd T2) := by
  have hspec := Classical.choose_spec
    (XBOOLE_0.sch_separation (ZFMISC_1.bool (ZFMISC_1.product X X))
      (fun f => ∃ T1 T2, T1 ∈ TOL X ∧ T2 ∈ TOL X ∧
        (XTUPLE_0.snd T2 = ∅ → XTUPLE_0.snd T1 = ∅) ∧
        FUNCT_2.isFunctionOf f (XTUPLE_0.snd T1) (XTUPLE_0.snd T2))) x
  rw [FuncsT, hspec, ZFMISC_1.def1]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨T1, T2, hT1, hT2, _, hf⟩
  exact XBOOLE_1.th1 hf.1.2 (ZFMISC_1.th96 (TOL_snd_subset hT1) (TOL_snd_subset hT2))

/-- Cluster registration: `FuncsT(X) is non empty`. -/
theorem FuncsT_nonempty (X : TarskiSet.{u}) : FuncsT X ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨T, hT⟩ := exists_mem_of_ne_empty (TOL_nonempty X)
  have hid : RELAT_1.id (XTUPLE_0.snd T) ∈ FuncsT X :=
    th39.mpr ⟨T, T, hT, hT, id, id_isFunctionOf (XTUPLE_0.snd T)⟩
  intro h; rw [h] at hid; exact not_mem_empty _ hid

/-- Cluster registration: `FuncsT(X) is functional`. -/
theorem FuncsT_functional (X : TarskiSet.{u}) :
    ∀ f, f ∈ FuncsT X → FUNCT_1.isFunction f := by
  intro f hf
  obtain ⟨_, _, _, _, _, hf'⟩ := th39.mp hf
  exact hf'.1.1

/-- `COH_SP:def 20` — `MapsT(X)`, tolerance-preserving maps between elements of `TOL(X)`. -/
noncomputable def MapsT (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation
    (ZFMISC_1.product (ZFMISC_1.product (TOL X) (TOL X)) (FuncsT X))
    (fun m => ∃ T1 T2 f, T1 ∈ TOL X ∧ T2 ∈ TOL X ∧ f ∈ FuncsT X ∧
      m = TARSKI.pair (TARSKI.pair T1 T2) f ∧
      (XTUPLE_0.snd T2 = ∅ → XTUPLE_0.snd T1 = ∅) ∧
      FUNCT_2.isFunctionOf f (XTUPLE_0.snd T1) (XTUPLE_0.snd T2) ∧
      ∀ x y, TARSKI.pair x y ∈ XTUPLE_0.fst T1 →
        TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply f y) ∈ XTUPLE_0.fst T2))

theorem mem_MapsT {X m : TarskiSet.{u}} :
    m ∈ MapsT X ↔ ∃ T1 T2 f, T1 ∈ TOL X ∧ T2 ∈ TOL X ∧ f ∈ FuncsT X ∧
      m = TARSKI.pair (TARSKI.pair T1 T2) f ∧
      (XTUPLE_0.snd T2 = ∅ → XTUPLE_0.snd T1 = ∅) ∧
      FUNCT_2.isFunctionOf f (XTUPLE_0.snd T1) (XTUPLE_0.snd T2) ∧
      ∀ x y, TARSKI.pair x y ∈ XTUPLE_0.fst T1 →
        TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply f y) ∈ XTUPLE_0.fst T2 := by
  have hspec := Classical.choose_spec
    (XBOOLE_0.sch_separation
      (ZFMISC_1.product (ZFMISC_1.product (TOL X) (TOL X)) (FuncsT X))
      (fun m => ∃ T1 T2 f, T1 ∈ TOL X ∧ T2 ∈ TOL X ∧ f ∈ FuncsT X ∧
        m = TARSKI.pair (TARSKI.pair T1 T2) f ∧
        (XTUPLE_0.snd T2 = ∅ → XTUPLE_0.snd T1 = ∅) ∧
        FUNCT_2.isFunctionOf f (XTUPLE_0.snd T1) (XTUPLE_0.snd T2) ∧
        ∀ x y, TARSKI.pair x y ∈ XTUPLE_0.fst T1 →
          TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply f y) ∈ XTUPLE_0.fst T2)) m
  rw [MapsT, hspec]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨T1, T2, f, hT1, hT2, hf, rfl, _, _, _⟩
  exact ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hT1, hT2⟩, hf⟩

/-- Cluster registration: `MapsT(X) is non empty`. -/
theorem MapsT_nonempty (X : TarskiSet.{u}) : MapsT X ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨T, hT⟩ := exists_mem_of_ne_empty (TOL_nonempty X)
  have hid_mem : RELAT_1.id (XTUPLE_0.snd T) ∈ FuncsT X :=
    th39.mpr ⟨T, T, hT, hT, id, id_isFunctionOf (XTUPLE_0.snd T)⟩
  have hm : TARSKI.pair (TARSKI.pair T T) (RELAT_1.id (XTUPLE_0.snd T)) ∈ MapsT X := by
    apply mem_MapsT.mpr
    refine ⟨T, T, RELAT_1.id (XTUPLE_0.snd T), hT, hT, hid_mem, rfl, id,
      id_isFunctionOf (XTUPLE_0.snd T), ?_⟩
    intro x y hxy
    have htol := TOL_fst_isTolerance hT
    have ⟨hx, hy⟩ := ZFMISC_1.th87.mp (htol.1 _ hxy)
    rw [FUNCT_1.th18 hx, FUNCT_1.th18 hy]
    exact hxy
  intro h; rw [h] at hm; exact not_mem_empty _ hm

/-- `COH_SP:40` (`Th40`) — decomposition of `m ∈ MapsT(X)`. -/
theorem th40 {X m : TarskiSet.{u}} (hm : m ∈ MapsT X) :
    ∃ f T1 T2, f ∈ FuncsT X ∧ T1 ∈ TOL X ∧ T2 ∈ TOL X ∧
      m = TARSKI.pair (TARSKI.pair T1 T2) f ∧
      (XTUPLE_0.snd T2 = ∅ → XTUPLE_0.snd T1 = ∅) ∧
      FUNCT_2.isFunctionOf f (XTUPLE_0.snd T1) (XTUPLE_0.snd T2) ∧
      ∀ x y, TARSKI.pair x y ∈ XTUPLE_0.fst T1 →
        TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply f y) ∈ XTUPLE_0.fst T2 := by
  obtain ⟨T1, T2, f, hT1, hT2, hf, rfl, hne, hfun, hpres⟩ := mem_MapsT.mp hm
  exact ⟨f, T1, T2, hf, hT1, hT2, rfl, hne, hfun, hpres⟩

/-- `COH_SP:41` (`Th41`) — constructor for `[[T1, T2], f] ∈ MapsT(X)`. -/
theorem th41 {X T1 T2 f : TarskiSet.{u}} (hT1 : T1 ∈ TOL X) (hT2 : T2 ∈ TOL X)
    (hf : FUNCT_2.isFunctionOf f (XTUPLE_0.snd T1) (XTUPLE_0.snd T2))
    (hne : XTUPLE_0.snd T2 = ∅ → XTUPLE_0.snd T1 = ∅)
    (hpres : ∀ x y, TARSKI.pair x y ∈ XTUPLE_0.fst T1 →
      TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply f y) ∈ XTUPLE_0.fst T2) :
    TARSKI.pair (TARSKI.pair T1 T2) f ∈ MapsT X := by
  have hfM : f ∈ FuncsT X := th39.mpr ⟨T1, T2, hT1, hT2, hne, hf⟩
  exact mem_MapsT.mpr ⟨T1, T2, f, hT1, hT2, hfM, rfl, hne, hf, hpres⟩

/-- Cluster registration: `m`2 is Function-like Relation-like`. -/
theorem MapsT_snd_isFunction {X m : TarskiSet.{u}} (hm : m ∈ MapsT X) :
    FUNCT_1.isFunction (XTUPLE_0.snd m) := by
  obtain ⟨f, T1, T2, _, _, _, rfl, _, hfun, _⟩ := th40 hm
  rw [XTUPLE_0.snd_pair]
  exact hfun.1.1

/-- `COH_SP:def 21` — `dom m = m`1`1` for `m ∈ MapsT(X)`. -/
noncomputable def domT (m : TarskiSet.{u}) : TarskiSet.{u} :=
  XTUPLE_0.fst (XTUPLE_0.fst m)

/-- `COH_SP:def 22` — `cod m = m`1`2` for `m ∈ MapsT(X)`. -/
noncomputable def codT (m : TarskiSet.{u}) : TarskiSet.{u} :=
  XTUPLE_0.snd (XTUPLE_0.fst m)

theorem domT_mem {X m : TarskiSet.{u}} (hm : m ∈ MapsT X) : domT m ∈ TOL X := by
  obtain ⟨_, T1, _, _, hT1, _, rfl, _, _, _⟩ := th40 hm
  rw [domT, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair]; exact hT1

theorem codT_mem {X m : TarskiSet.{u}} (hm : m ∈ MapsT X) : codT m ∈ TOL X := by
  obtain ⟨_, _, T2, _, _, hT2, rfl, _, _, _⟩ := th40 hm
  rw [codT, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]; exact hT2

/-- `COH_SP:42` (`Th42`) — `m = [[dom m, cod m], m`2]`. -/
theorem th42 {X m : TarskiSet.{u}} (hm : m ∈ MapsT X) :
    m = TARSKI.pair (TARSKI.pair (domT m) (codT m)) (XTUPLE_0.snd m) := by
  obtain ⟨_, _, _, _, _, _, rfl, _, _, _⟩ := th40 hm
  rw [domT, codT, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.snd_pair]

private theorem lmT_ext {X m1 m2 : TarskiSet.{u}} (hm1 : m1 ∈ MapsT X) (hm2 : m2 ∈ MapsT X)
    (h1 : XTUPLE_0.snd m1 = XTUPLE_0.snd m2) (h2 : domT m1 = domT m2) (h3 : codT m1 = codT m2) :
    m1 = m2 := by
  rw [th42 hm1, th42 hm2, h1, h2, h3]

/-- `COH_SP:def 23` — `id$ T = [[T, T], id T`2]`. -/
noncomputable def idT (T : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.pair (TARSKI.pair T T) (RELAT_1.id (XTUPLE_0.snd T))

theorem idT_mem {X T : TarskiSet.{u}} (hT : T ∈ TOL X) : idT T ∈ MapsT X := by
  apply th41 hT hT (id_isFunctionOf (XTUPLE_0.snd T)) id
  intro x y hxy
  have ⟨hx, hy⟩ := ZFMISC_1.th87.mp ((TOL_fst_isTolerance hT).1 _ hxy)
  rw [FUNCT_1.th18 hx, FUNCT_1.th18 hy]
  exact hxy

/-- `COH_SP:43` (`Th43`) — properties of `m`2` for `m ∈ MapsT(X)`. -/
theorem th43 {X m : TarskiSet.{u}} (hm : m ∈ MapsT X) :
    (XTUPLE_0.snd (codT m) ≠ ∅ ∨ XTUPLE_0.snd (domT m) = ∅) ∧
    FUNCT_2.isFunctionOf (XTUPLE_0.snd m) (XTUPLE_0.snd (domT m)) (XTUPLE_0.snd (codT m)) ∧
    ∀ x y, TARSKI.pair x y ∈ XTUPLE_0.fst (domT m) →
      TARSKI.pair (FUNCT_1.apply (XTUPLE_0.snd m) x) (FUNCT_1.apply (XTUPLE_0.snd m) y) ∈
        XTUPLE_0.fst (codT m) := by
  obtain ⟨_, T1, T2, _, _, _, rfl, hne, hfun, hpres⟩ := th40 hm
  rw [domT, codT, XTUPLE_0.fst_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.snd_pair]
  refine ⟨?_, hfun, hpres⟩
  by_cases h : XTUPLE_0.snd T2 = ∅
  · exact Or.inr (hne h)
  · exact Or.inl h

/-- `COH_SP:def 24` — `m2 * m1 = [[dom m1, cod m2], m2`2 * m1`2]`. -/
noncomputable def compT (m2 m1 : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.pair (TARSKI.pair (domT m1) (codT m2)) (RELAT_1.comp (XTUPLE_0.snd m1) (XTUPLE_0.snd m2))

theorem compT_mem {X m1 m2 : TarskiSet.{u}} (hm1 : m1 ∈ MapsT X) (hm2 : m2 ∈ MapsT X)
    (hdom : codT m1 = domT m2) : compT m2 m1 ∈ MapsT X := by
  have ⟨hne1, hf1, hp1⟩ := th43 hm1
  have ⟨hne2, hf2, hp2⟩ := th43 hm2
  have hne1' : XTUPLE_0.snd (codT m1) = ∅ → XTUPLE_0.snd (domT m1) = ∅ :=
    fun h => hne1.elim (fun hne => absurd h hne) id
  have hne2' : XTUPLE_0.snd (codT m2) = ∅ → XTUPLE_0.snd (domT m2) = ∅ :=
    fun h => hne2.elim (fun hne => absurd h hne) id
  have hf2' : FUNCT_2.isFunctionOf (XTUPLE_0.snd m2) (XTUPLE_0.snd (codT m1)) (XTUPLE_0.snd (codT m2)) :=
    hdom ▸ hf2
  have hne2'' : XTUPLE_0.snd (codT m2) = ∅ → XTUPLE_0.snd (codT m1) = ∅ :=
    fun h => hdom ▸ hne2' h
  have hcomp_fun : FUNCT_2.isFunctionOf (RELAT_1.comp (XTUPLE_0.snd m1) (XTUPLE_0.snd m2))
      (XTUPLE_0.snd (domT m1)) (XTUPLE_0.snd (codT m2)) :=
    isFunctionOf_comp_clean hf1 hf2' hne1' hne2''
  apply th41 (domT_mem hm1) (codT_mem hm2) hcomp_fun (fun h => hne1' (hne2'' h))
  intro x y hxy
  have ⟨hx, hy⟩ := ZFMISC_1.th87.mp ((TOL_fst_isTolerance (domT_mem hm1)).1 _ hxy)
  have hcod_ne : XTUPLE_0.snd (codT m1) ≠ ∅ := by
    intro h0; have h1 := hne1' h0; rw [h1] at hx; exact not_mem_empty x hx
  have hdomf1 : RELAT_1.dom (XTUPLE_0.snd m1) = XTUPLE_0.snd (domT m1) :=
    hf1.2.1 hcod_ne
  have hfx : FUNCT_1.apply (RELAT_1.comp (XTUPLE_0.snd m1) (XTUPLE_0.snd m2)) x =
      FUNCT_1.apply (XTUPLE_0.snd m2) (FUNCT_1.apply (XTUPLE_0.snd m1) x) :=
    FUNCT_1.th13 hf1.1.1.2 hf2.1.1.2 (hdomf1.symm ▸ hx)
  have hfy : FUNCT_1.apply (RELAT_1.comp (XTUPLE_0.snd m1) (XTUPLE_0.snd m2)) y =
      FUNCT_1.apply (XTUPLE_0.snd m2) (FUNCT_1.apply (XTUPLE_0.snd m1) y) :=
    FUNCT_1.th13 hf1.1.1.2 hf2.1.1.2 (hdomf1.symm ▸ hy)
  rw [hfx, hfy]
  exact hp2 _ _ (hdom ▸ hp1 x y hxy)

/-- `COH_SP:44` (`Th44`) — `dom m2 = cod m1 → (m2*m1)`2 = m2`2*m1`2 ∧ dom(m2*m1) = dom m1 ∧ cod(m2*m1) = cod m2`. -/
theorem th44 {m1 m2 : TarskiSet.{u}} (_h : domT m2 = codT m1) :
    XTUPLE_0.snd (compT m2 m1) = RELAT_1.comp (XTUPLE_0.snd m1) (XTUPLE_0.snd m2) ∧
    domT (compT m2 m1) = domT m1 ∧ codT (compT m2 m1) = codT m2 := by
  refine ⟨XTUPLE_0.snd_pair _ _, ?_, ?_⟩
  · simp only [compT, domT, XTUPLE_0.fst_pair]
  · simp only [compT, codT, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- `COH_SP:45` (`Th45`) — associativity of `compT`. -/
theorem th45 {X m1 m2 m3 : TarskiSet.{u}}
    (hm1 : m1 ∈ MapsT X) (hm2 : m2 ∈ MapsT X) (hm3 : m3 ∈ MapsT X)
    (h12 : domT m2 = codT m1) (h23 : domT m3 = codT m2) :
    compT m3 (compT m2 m1) = compT (compT m3 m2) m1 := by
  have hm21 : compT m2 m1 ∈ MapsT X := compT_mem hm1 hm2 h12.symm
  have hm32 : compT m3 m2 ∈ MapsT X := compT_mem hm2 hm3 h23.symm
  have ⟨hs21, hd21, hc21⟩ := th44 h12
  have ⟨hs32, hd32, hc32⟩ := th44 h23
  have hm3_21 : compT m3 (compT m2 m1) ∈ MapsT X := compT_mem hm21 hm3 (hc21.trans h23.symm)
  have hm32_1 : compT (compT m3 m2) m1 ∈ MapsT X := compT_mem hm1 hm32 (h12.symm.trans hd32.symm)
  have ⟨hsL, hdL, hcL⟩ := th44 (h23.trans hc21.symm)
  have ⟨hsR, hdR, hcR⟩ := th44 (hd32.trans h12)
  apply lmT_ext hm3_21 hm32_1
  · rw [hsL, hsR, hs21, hs32]
    exact RELAT_1.th36
  · rw [hdL, hd21, hdR]
  · rw [hcL, hcR, hc32]

/-- `COH_SP:46` (`Th46`) — `(id$ T)`2 = id T`2 ∧ dom (id$ T) = T ∧ cod (id$ T) = T`. -/
theorem th46 (T : TarskiSet.{u}) :
    XTUPLE_0.snd (idT T) = RELAT_1.id (XTUPLE_0.snd T) ∧
    domT (idT T) = T ∧ codT (idT T) = T := by
  refine ⟨XTUPLE_0.snd_pair _ _, ?_, ?_⟩
  · simp only [idT, domT, XTUPLE_0.fst_pair]
  · simp only [idT, codT, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- `COH_SP:47` (`Th47`) — `m * id$(dom m) = m ∧ id$(cod m) * m = m`. -/
theorem th47 {X m : TarskiSet.{u}} (hm : m ∈ MapsT X) :
    compT m (idT (domT m)) = m ∧ compT (idT (codT m)) m = m := by
  have ⟨_, hfun, _⟩ := th43 hm
  have hrel : RELAT_1.isRelation (XTUPLE_0.snd m) := hfun.1.1.1
  have hdom_sub : RELAT_1.dom (XTUPLE_0.snd m) ⊆ XTUPLE_0.snd (domT m) :=
    fun x hx => RELSET_1.relationOf_defined hfun.1.2 x hx
  have hrng_sub : RELAT_1.rng (XTUPLE_0.snd m) ⊆ XTUPLE_0.snd (codT m) :=
    fun y hy => RELSET_1.relationOf_valued hfun.1.2 y hy
  constructor
  · have hid : idT (domT m) ∈ MapsT X := idT_mem (domT_mem hm)
    have ⟨hs_id, hd_id, hc_id⟩ := th46 (domT m)
    have hcomp : compT m (idT (domT m)) ∈ MapsT X := compT_mem hid hm hc_id
    have ⟨hs, hd, hc⟩ := th44 hc_id.symm
    apply lmT_ext hcomp hm
    · rw [hs, hs_id]
      exact RELAT_1.th51 hrel hdom_sub
    · rw [hd, hd_id]
    · rw [hc]
  · have hid : idT (codT m) ∈ MapsT X := idT_mem (codT_mem hm)
    have ⟨hs_id, hd_id, hc_id⟩ := th46 (codT m)
    have hcomp : compT (idT (codT m)) m ∈ MapsT X := compT_mem hm hid hd_id.symm
    have ⟨hs, hd, hc⟩ := th44 hd_id
    apply lmT_ext hcomp hm
    · rw [hs, hs_id]
      exact RELAT_1.th53 hrel hrng_sub
    · rw [hd]
    · rw [hc, hc_id]

theorem fDom_exists (X : TarskiSet.{u}) :
    ∃ f : TarskiSet.{u}, FUNCT_2.isFunctionOf f (MapsT X) (TOL X) ∧
      ∀ m, m ∈ MapsT X → FUNCT_1.apply f m = domT m := by
  obtain ⟨f, hfun, hdom, happ⟩ := FUNCT_1.sch_Lambda (MapsT X) domT
  refine ⟨f, ⟨⟨hfun, ?_⟩, ⟨fun _ => hdom, fun h => absurd h (TOL_nonempty X)⟩⟩,
    fun m hm => happ m hm⟩
  intro z hz
  obtain ⟨x, y, rfl⟩ := hfun.1 z hz
  have hxd : x ∈ MapsT X := hdom ▸ (RELAT_1.dom_iff f x).mpr ⟨y, hz⟩
  have hy : y = domT x := by
    have h1 := ((FUNCT_1.th1 hfun.2).mp hz).2
    exact h1.trans (happ x hxd)
  rw [hy]
  exact ZFMISC_1.th87.mpr ⟨hxd, domT_mem hxd⟩

/-- `COH_SP:def 25` — `fDom X : MapsT(X) → TOL(X)`. -/
noncomputable def fDom (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (fDom_exists X)

theorem fDom_isFunctionOf (X : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (fDom X) (MapsT X) (TOL X) :=
  (Classical.choose_spec (fDom_exists X)).1

theorem def25 {X m : TarskiSet.{u}} (hm : m ∈ MapsT X) :
    FUNCT_1.apply (fDom X) m = domT m :=
  (Classical.choose_spec (fDom_exists X)).2 m hm

theorem fCod_exists (X : TarskiSet.{u}) :
    ∃ f : TarskiSet.{u}, FUNCT_2.isFunctionOf f (MapsT X) (TOL X) ∧
      ∀ m, m ∈ MapsT X → FUNCT_1.apply f m = codT m := by
  obtain ⟨f, hfun, hdom, happ⟩ := FUNCT_1.sch_Lambda (MapsT X) codT
  refine ⟨f, ⟨⟨hfun, ?_⟩, ⟨fun _ => hdom, fun h => absurd h (TOL_nonempty X)⟩⟩,
    fun m hm => happ m hm⟩
  intro z hz
  obtain ⟨x, y, rfl⟩ := hfun.1 z hz
  have hxd : x ∈ MapsT X := hdom ▸ (RELAT_1.dom_iff f x).mpr ⟨y, hz⟩
  have hy : y = codT x := by
    have h1 := ((FUNCT_1.th1 hfun.2).mp hz).2
    exact h1.trans (happ x hxd)
  rw [hy]
  exact ZFMISC_1.th87.mpr ⟨hxd, codT_mem hxd⟩

/-- `COH_SP:def 26` — `fCod X : MapsT(X) → TOL(X)`. -/
noncomputable def fCod (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (fCod_exists X)

theorem fCod_isFunctionOf (X : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (fCod X) (MapsT X) (TOL X) :=
  (Classical.choose_spec (fCod_exists X)).1

theorem def26 {X m : TarskiSet.{u}} (hm : m ∈ MapsT X) :
    FUNCT_1.apply (fCod X) m = codT m :=
  (Classical.choose_spec (fCod_exists X)).2 m hm

theorem fComp_exists (X : TarskiSet.{u}) :
    ∃ h : TarskiSet.{u},
      PARTFUN1.isPartFunc h (ZFMISC_1.product (MapsT X) (MapsT X)) (MapsT X) ∧
      (∀ m2 m1, m2 ∈ MapsT X → m1 ∈ MapsT X →
        (TARSKI.pair m2 m1 ∈ RELAT_1.dom h ↔ domT m2 = codT m1)) ∧
      (∀ m2 m1, m2 ∈ MapsT X → m1 ∈ MapsT X → domT m2 = codT m1 →
        FUNCT_1.apply h (TARSKI.pair m2 m1) = compT m2 m1) := by
  obtain ⟨D, hD⟩ := XBOOLE_0.sch_separation (ZFMISC_1.product (MapsT X) (MapsT X))
    (fun p => domT (XTUPLE_0.fst p) = codT (XTUPLE_0.snd p))
  obtain ⟨h, hfun, hdom, happ⟩ := FUNCT_1.sch_Lambda D
    (fun p => compT (XTUPLE_0.fst p) (XTUPLE_0.snd p))
  have hpart : PARTFUN1.isPartFunc h (ZFMISC_1.product (MapsT X) (MapsT X)) (MapsT X) := by
    refine PARTFUN1.partFunc_of hfun ?_ ?_
    · intro p hp; rw [hdom] at hp; exact ((hD p).mp hp).1
    · intro y hy
      rcases (FUNCT_1.def3 hfun.2).mp hy with ⟨p, hp, rfl⟩
      rw [hdom] at hp
      have ⟨hpM, hpeq⟩ := (hD p).mp hp
      obtain ⟨m2, m1, hm2, hm1, rfl⟩ := (ZFMISC_1.def2 (MapsT X) (MapsT X) p).mp hpM
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hpeq
      rw [happ _ hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact compT_mem hm1 hm2 hpeq.symm
  refine ⟨h, hpart, ?_, ?_⟩
  · intro m2 m1 hm2 hm1
    rw [hdom, hD, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact ⟨fun hp => hp.2, fun heq => ⟨ZFMISC_1.th87.mpr ⟨hm2, hm1⟩, heq⟩⟩
  · intro m2 m1 hm2 hm1 heq
    have hp : TARSKI.pair m2 m1 ∈ D :=
      (hD _).mpr ⟨ZFMISC_1.th87.mpr ⟨hm2, hm1⟩, by rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]; exact heq⟩
    rw [happ _ hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- `COH_SP:def 27` — `fComp X`, partial composition on `MapsT(X)`. -/
noncomputable def fComp (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (fComp_exists X)

theorem fComp_isPartFunc (X : TarskiSet.{u}) :
    PARTFUN1.isPartFunc (fComp X) (ZFMISC_1.product (MapsT X) (MapsT X)) (MapsT X) :=
  (Classical.choose_spec (fComp_exists X)).1

theorem def27_dom {X m2 m1 : TarskiSet.{u}} (hm2 : m2 ∈ MapsT X) (hm1 : m1 ∈ MapsT X) :
    TARSKI.pair m2 m1 ∈ RELAT_1.dom (fComp X) ↔ domT m2 = codT m1 :=
  (Classical.choose_spec (fComp_exists X)).2.1 m2 m1 hm2 hm1

theorem def27_apply {X m2 m1 : TarskiSet.{u}} (hm2 : m2 ∈ MapsT X) (hm1 : m1 ∈ MapsT X)
    (heq : domT m2 = codT m1) :
    FUNCT_1.apply (fComp X) (TARSKI.pair m2 m1) = compT m2 m1 :=
  (Classical.choose_spec (fComp_exists X)).2.2 m2 m1 hm2 hm1 heq

/-- `COH_SP:def 29` — `TolCat(X)`, the category of tolerance spaces over subsets of `X`.
    (`Def28` is canceled in Mizar.) -/
noncomputable def TolCat (X : TarskiSet.{u}) : CAT_1.CatStr.{u} where
  carrier := TOL X
  carrier' := MapsT X
  Source := fDom X
  Target := fCod X
  source_fun := fDom_isFunctionOf X
  target_fun := fCod_isFunctionOf X
  Comp := fComp X
  hComp := fComp_isPartFunc X

theorem TolCat_nonempty (X : TarskiSet.{u}) :
    ¬ STRUCT_0.isEmpty (TolCat X).toOneSorted :=
  TOL_nonempty X

theorem TolCat_nonvoid (X : TarskiSet.{u}) :
    ¬ STRUCT_0.isVoid (TolCat X).toTwoSorted :=
  MapsT_nonempty X

private theorem TolCat_dom {X f : TarskiSet.{u}} (hf : f ∈ MapsT X) :
    CAT_1.dom (TolCat X) f = domT f := by
  rw [CAT_1.dom, GRAPH_1.def1 (TolCat_nonvoid X) (TolCat_nonempty X)]
  exact def25 hf

private theorem TolCat_cod {X f : TarskiSet.{u}} (hf : f ∈ MapsT X) :
    CAT_1.cod (TolCat X) f = codT f := by
  rw [CAT_1.cod, GRAPH_1.def2 (TolCat_nonvoid X) (TolCat_nonempty X)]
  exact def26 hf

/-- Cluster registration: `TolCat(X)` is `Category-like`. -/
theorem TolCat_isCategoryLike (X : TarskiSet.{u}) : CAT_1.isCategoryLike (TolCat X) := by
  intro f g hf hg
  show TARSKI.pair g f ∈ RELAT_1.dom (fComp X) ↔ CAT_1.dom (TolCat X) g = CAT_1.cod (TolCat X) f
  rw [TolCat_dom hg, TolCat_cod hf]
  exact def27_dom hg hf

/-- Cluster registration: `TolCat(X)` is `transitive`. -/
theorem TolCat_isTransitive (X : TarskiSet.{u}) : CAT_1.isTransitive (TolCat X) := by
  intro f g hf hg hdom
  rw [TolCat_dom hg, TolCat_cod hf] at hdom
  have hcomp : CAT_1.comp (TolCat X) g f = compT g f := def27_apply hg hf hdom
  have hmem : compT g f ∈ MapsT X := compT_mem hf hg hdom.symm
  rw [hcomp, TolCat_dom hmem, TolCat_cod hmem, TolCat_dom hf, TolCat_cod hg]
  have ⟨_, hd, hc⟩ := th44 hdom
  exact ⟨hd, hc⟩

/-- Cluster registration: `TolCat(X)` is `associative`. -/
theorem TolCat_isAssociative (X : TarskiSet.{u}) : CAT_1.isAssociative (TolCat X) := by
  intro f g h hf hg hh hhg hgf
  rw [TolCat_dom hh, TolCat_cod hg] at hhg
  rw [TolCat_dom hg, TolCat_cod hf] at hgf
  have hgf_eq : CAT_1.comp (TolCat X) g f = compT g f := def27_apply hg hf hgf
  have hhg_eq : CAT_1.comp (TolCat X) h g = compT h g := def27_apply hh hg hhg
  have hgf_mem : compT g f ∈ MapsT X := compT_mem hf hg hgf.symm
  have hhg_mem : compT h g ∈ MapsT X := compT_mem hg hh hhg.symm
  have ⟨_, _, hc_gf⟩ := th44 hgf
  have ⟨_, hd_hg, _⟩ := th44 hhg
  rw [hgf_eq, hhg_eq]
  have hL : CAT_1.comp (TolCat X) h (compT g f) = compT h (compT g f) :=
    def27_apply hh hgf_mem (hhg.trans hc_gf.symm)
  have hR : CAT_1.comp (TolCat X) (compT h g) f = compT (compT h g) f :=
    def27_apply hhg_mem hf (hd_hg.trans hgf)
  rw [hL, hR]
  exact th45 hf hg hh hgf hhg

/-- Cluster registration: `TolCat(X)` is `reflexive`. -/
theorem TolCat_isReflexive (X : TarskiSet.{u}) : CAT_1.isReflexive (TolCat X) := by
  intro a ha
  have hid : idT a ∈ MapsT X := idT_mem ha
  have ⟨_, hd, hc⟩ := th46 a
  have hmem : idT a ∈ CAT_1.Hom (TolCat X) a a := by
    rw [CAT_1.mem_Hom]
    exact ⟨hid, (TolCat_dom hid).trans hd, (TolCat_cod hid).trans hc⟩
  intro he; rw [he] at hmem; exact not_mem_empty _ hmem

/-- `COH_SP:LmX` — `id$ aa` acts as identity in `TolCat(X)`. -/
theorem lmX {X a b : TarskiSet.{u}} (ha : a ∈ TOL X) (_hb : b ∈ TOL X) :
    (∀ g, CAT_1.isMorphismOf (TolCat X) a b g → CAT_1.comp (TolCat X) g (idT a) = g) ∧
    (∀ f, CAT_1.isMorphismOf (TolCat X) b a f → CAT_1.comp (TolCat X) (idT a) f = f) := by
  have hid : idT a ∈ MapsT X := idT_mem ha
  have ⟨_, hd, hc⟩ := th46 a
  constructor
  · intro g hg
    have ⟨hgM, hg_dom, _⟩ := CAT_1.mem_Hom.mp hg
    rw [TolCat_dom hgM] at hg_dom
    have hcomp : CAT_1.comp (TolCat X) g (idT a) = compT g (idT a) :=
      def27_apply hgM hid (hg_dom.trans hc.symm)
    rw [hcomp, ← hg_dom]
    exact (th47 hgM).1
  · intro f hf
    have ⟨hfM, _, hf_cod⟩ := CAT_1.mem_Hom.mp hf
    rw [TolCat_cod hfM] at hf_cod
    have hcomp : CAT_1.comp (TolCat X) (idT a) f = compT (idT a) f :=
      def27_apply hid hfM (hd.trans hf_cod.symm)
    rw [hcomp, ← hf_cod]
    exact (th47 hfM).2

/-- Cluster registration: `TolCat(X)` is `with_identities`. -/
theorem TolCat_withIdentities (X : TarskiSet.{u}) : CAT_1.withIdentities (TolCat X) := by
  intro a ha
  have hid : idT a ∈ MapsT X := idT_mem ha
  have ⟨_, hd, hc⟩ := th46 a
  have hid_hom : CAT_1.isMorphismOf (TolCat X) a a (idT a) :=
    CAT_1.mem_Hom.mpr ⟨hid, (TolCat_dom hid).trans hd, (TolCat_cod hid).trans hc⟩
  exact ⟨idT a, hid_hom, fun b hb => lmX ha hb⟩

/-- Combined registration: `TolCat(X)` is a `Category`. -/
theorem TolCat_isCategory (X : TarskiSet.{u}) : CAT_1.isCategory (TolCat X) :=
  ⟨TolCat_nonempty X, TolCat_nonvoid X, TolCat_isCategoryLike X,
   TolCat_isTransitive X, TolCat_isAssociative X, TolCat_isReflexive X,
   TolCat_withIdentities X⟩

end COH_SP
