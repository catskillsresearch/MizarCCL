module
public import MizarCCL.AXIOMS
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.BORSUK_1
public import MizarCCL.TSEP_1
public import MizarCCL.TDLAT_3
public import MizarCCL.TOPS_3
public import MizarCCL.TEX_1
public import MizarCCL.WAYBEL_2

/-!
# Mizar TEX_2 — Maximal Discrete Subspaces of Almost Discrete Topological Spaces

Translation of Mizar MML article TEX_2 (*Maximal Discrete Subspaces of Almost Discrete
Topological Spaces* by Zbigniew Karno, 1993).

Covers:
- isProperSubSpace (Def1), Sspace (Def2), isDiscreteSubset (Def3/Def4),
  isMaximalDiscreteSubset (Def5), isMaximalDiscreteSubSpace (Def6)
- Scheme sch_ExChoiceFCol
- All 73 theorems (th1–th73, 0 canceled) and cluster registrations.
-/

@[expose] public section

namespace TEX_2

open PRE_TOPC (TopStruct)

private theorem subset_antisymm {A B : TarskiSet.{u}} (hAB : A ⊆ B) (hBA : B ⊆ A) : A = B :=
  TARSKI.extensionality fun x => ⟨hAB x, hBA x⟩

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem mem_singleton_iff {x y : TarskiSet.{u}} : x ∈ TARSKI.singleton y ↔ x = y :=
  TARSKI.def1 y x

private theorem singleton_sub_iff {x A : TarskiSet.{u}} : TARSKI.singleton x ⊆ A ↔ x ∈ A :=
  ⟨fun h => h x (mem_singleton_iff.mpr rfl), fun hx _ hz => (mem_singleton_iff.mp hz) ▸ hx⟩

private theorem empty_isOpen {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    PRE_TOPC.isOpen X (∅ : TarskiSet.{u}) := by
  have hu : TARSKI.union (∅ : TarskiSet.{u}) = ∅ := by
    apply TARSKI.extensionality; intro x
    simp only [TARSKI.def4]
    exact ⟨fun ⟨_, _, h⟩ => False.elim (not_mem_empty _ h), fun h => False.elim (not_mem_empty x h)⟩
  rw [← hu]
  exact hX.2.1 ∅ (fun z hz => False.elim (not_mem_empty z hz)) (fun z hz => False.elim (not_mem_empty z hz))

private theorem open_union {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {P Q : TarskiSet.{u}}
    (hP : P ⊆ X.carrier) (hQ : Q ⊆ X.carrier)
    (hPop : PRE_TOPC.isOpen X P) (hQop : PRE_TOPC.isOpen X Q) :
    PRE_TOPC.isOpen X (P ∪ Q) := by
  have hF : TARSKI.upair P Q ⊆ ZFMISC_1.bool X.carrier := fun S hS => by
    rcases (TARSKI.def2 P Q S).mp hS with h | h
    · rw [h]; exact (ZFMISC_1.def1 X.carrier P).mpr hP
    · rw [h]; exact (ZFMISC_1.def1 X.carrier Q).mpr hQ
  have hFt : TARSKI.upair P Q ⊆ X.topology := fun S hS => by
    rcases (TARSKI.def2 P Q S).mp hS with rfl | rfl <;> assumption
  have hu : TARSKI.union (TARSKI.upair P Q) = P ∪ Q := by
    apply TARSKI.extensionality; intro x
    simp only [TARSKI.def4, TARSKI.def2, XBOOLE_0.def3]
    exact ⟨fun ⟨S, hxS, hS⟩ => hS.elim (fun h => Or.inl (h ▸ hxS)) (fun h => Or.inr (h ▸ hxS)),
      fun h => h.elim (fun hx => ⟨P, hx, Or.inl rfl⟩) (fun hx => ⟨Q, hx, Or.inr rfl⟩)⟩
  rw [← hu]
  exact hX.2.1 _ hF hFt

private theorem closed_inter {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {P Q : TarskiSet.{u}}
    (_hP : P ⊆ X.carrier) (_hQ : Q ⊆ X.carrier)
    (hPcl : PRE_TOPC.isClosed X P) (hQcl : PRE_TOPC.isClosed X Q) :
    PRE_TOPC.isClosed X (P ∩ Q) := by
  have hPc : X.carrier \ P ⊆ X.carrier := fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1
  have hQc : X.carrier \ Q ⊆ X.carrier := fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1
  have hdm : X.carrier \ (P ∩ Q) = (X.carrier \ P) ∪ (X.carrier \ Q) := by
    apply TARSKI.extensionality; intro x
    simp only [XBOOLE_0.def5, XBOOLE_0.def4, XBOOLE_0.def3]
    exact ⟨fun ⟨hxX, hno⟩ => Classical.byCases
      (fun hxP => Or.inr ⟨hxX, fun hxQ => hno ⟨hxP, hxQ⟩⟩)
      (fun hnxP => Or.inl ⟨hxX, hnxP⟩),
      fun h => h.elim (fun ⟨hxX, hnxP⟩ => ⟨hxX, fun h => hnxP h.1⟩)
        (fun ⟨hxX, hnxQ⟩ => ⟨hxX, fun h => hnxQ h.2⟩)⟩
  unfold PRE_TOPC.isClosed PRE_TOPC.compl STRUCT_0.wholeSubset
  change PRE_TOPC.isOpen X (X.carrier \ (P ∩ Q))
  rw [hdm]
  exact open_union hX hPc hQc hPcl hQcl

private theorem closed_union {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {P Q : TarskiSet.{u}}
    (_hP : P ⊆ X.carrier) (_hQ : Q ⊆ X.carrier)
    (hPcl : PRE_TOPC.isClosed X P) (hQcl : PRE_TOPC.isClosed X Q) :
    PRE_TOPC.isClosed X (P ∪ Q) := by
  have hPc : X.carrier \ P ⊆ X.carrier := fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1
  have hQc : X.carrier \ Q ⊆ X.carrier := fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1
  have hdm : X.carrier \ (P ∪ Q) = (X.carrier \ P) ∩ (X.carrier \ Q) := by
    apply TARSKI.extensionality; intro x
    simp only [XBOOLE_0.def5, XBOOLE_0.def4, XBOOLE_0.def3]
    exact ⟨fun ⟨hxX, hno⟩ => ⟨⟨hxX, fun hxP => hno (Or.inl hxP)⟩, ⟨hxX, fun hxQ => hno (Or.inr hxQ)⟩⟩,
      fun ⟨⟨hxX, hnxP⟩, ⟨_, hnxQ⟩⟩ => ⟨hxX, fun h => h.elim hnxP hnxQ⟩⟩
  unfold PRE_TOPC.isClosed PRE_TOPC.compl STRUCT_0.wholeSubset
  change PRE_TOPC.isOpen X (X.carrier \ (P ∪ Q))
  rw [hdm]
  exact hX.2.2 _ _ hPc hQc hPcl hQcl

private theorem dom_sub_of_funcOf {f X Y : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) : RELAT_1.dom f ⊆ X := by
  intro x hx
  rcases (RELAT_1.dom_iff f x).mp hx with ⟨y, hpair⟩
  exact (ZFMISC_1.th87.mp (hf.1.2 (TARSKI.pair x y) hpair)).1

private theorem rng_sub_of_funcOf {f X Y : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) : RELAT_1.rng f ⊆ Y := by
  intro y hy
  rcases (RELAT_1.rng_iff f y).mp hy with ⟨x, hpair⟩
  exact (ZFMISC_1.th87.mp (hf.1.2 (TARSKI.pair x y) hpair)).2

private theorem invimage_iff {R Y x : TarskiSet.{u}} :
    x ∈ RELAT_1.invimage R Y ↔ ∃ y, TARSKI.pair x y ∈ R ∧ y ∈ Y := by
  rw [RELAT_1.th131]
  exact ⟨fun ⟨y, _, hp, hy⟩ => ⟨y, hp, hy⟩, fun ⟨y, hp, hy⟩ => ⟨y, RELAT_1.pair_mem_rng hp, hp, hy⟩⟩

private theorem apply_of_pair {f x y : TarskiSet.{u}} (hf : FUNCT_1.isFunctionLike f)
    (hpair : TARSKI.pair x y ∈ f) : y = FUNCT_1.apply f x :=
  ((FUNCT_1.th1 hf).mp hpair).2

private theorem pair_of_dom {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunctionLike f)
    (hdom : x ∈ RELAT_1.dom f) : TARSKI.pair x (FUNCT_1.apply f x) ∈ f :=
  (FUNCT_1.th1 hf).mpr ⟨hdom, rfl⟩

private theorem Cl_sub {X : TopStruct.{u}} {A : TarskiSet.{u}} : PRE_TOPC.Cl X A ⊆ X.carrier :=
  fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1

private theorem singleton_nonempty (x : TarskiSet.{u}) :
    ¬ XBOOLE_0.isEmpty (TARSKI.singleton x) :=
  fun h => h ⟨x, mem_singleton_iff.mpr rfl⟩

/-- Helper: X is a 1-element set iff ∃ x, X = {x}. -/
def isOneElementSet (X : TarskiSet.{u}) : Prop :=
  ¬ XBOOLE_0.isEmpty X ∧ ZFMISC_1.isTrivial X

theorem isOneElementSet_iff_exists_singleton {X : TarskiSet.{u}} :
    isOneElementSet X ↔ ∃ x, X = TARSKI.singleton x := by
  constructor
  · rintro ⟨hne, htr⟩
    exact ZFMISC_1.th131 hne htr
  · rintro ⟨x, rfl⟩
    exact ⟨singleton_nonempty x, ZFMISC_1.singleton_trivial x⟩

/-! ## Section 1: Proper subsets, triviality, and proper subspaces (Th1–Th18) -/

/-- Mizar TEX_2:1 (Th1): a non-empty subset of a 1-element set equals it. -/
theorem th1 {A B : TarskiSet.{u}} (hAne : ¬ XBOOLE_0.isEmpty A)
    (hB : isOneElementSet B) (hAB : A ⊆ B) : A = B := by
  rcases isOneElementSet_iff_exists_singleton.mp hB with ⟨b, rfl⟩
  have hex : ∃ a, a ∈ A := Classical.byContradiction hAne
  rcases hex with ⟨a, haA⟩
  have hab : a = b := mem_singleton_iff.mp (hAB a haA)
  apply subset_antisymm hAB
  intro z hz
  rw [mem_singleton_iff.mp hz, ← hab]
  exact haA

/-- Mizar TEX_2:2: if a 1-element set meets B, it is contained in B. -/
theorem th2 {A B : TarskiSet.{u}} (hA : isOneElementSet A)
    (hmeet : ¬ XBOOLE_0.isEmpty (A ∩ B)) : A ⊆ B := by
  rcases isOneElementSet_iff_exists_singleton.mp hA with ⟨a, rfl⟩
  have hex : ∃ x, x ∈ TARSKI.singleton a ∩ B := Classical.byContradiction hmeet
  rcases hex with ⟨x, hx⟩
  rcases (XBOOLE_0.def4 _ _ x).mp hx with ⟨hxa, hxB⟩
  rw [mem_singleton_iff.mp hxa] at hxB
  exact singleton_sub_iff.mpr hxB

/-- Registration: proper subset of a trivial set is empty. -/
theorem proper_subset_of_trivial_isEmpty {S A : TarskiSet.{u}}
    (hS : ZFMISC_1.isTrivial S) (hAS : A ⊆ S) (hpr : SUBSET_1.isProper A S) :
    XBOOLE_0.isEmpty A := by
  intro ⟨a, haA⟩
  apply hpr
  have hSa : S = TARSKI.singleton a := ZFMISC_1.th132 hS (hAS a haA)
  rw [hSa]
  apply subset_antisymm (hSa ▸ hAS)
  exact singleton_sub_iff.mpr haA

/-- Registration: non-empty subset of a trivial set is non-proper. -/
theorem nonempty_subset_of_trivial_not_proper {S A : TarskiSet.{u}}
    (hS : ZFMISC_1.isTrivial S) (hAS : A ⊆ S) (hne : ¬ XBOOLE_0.isEmpty A) :
    ¬ SUBSET_1.isProper A S :=
  fun hpr => hne (proper_subset_of_trivial_isEmpty hS hAS hpr)

/-- Mizar TEX_2:3: if {y} is a proper subset of S, then S is non-trivial. -/
theorem th3 {S y : TarskiSet.{u}} (hy : y ∈ S)
    (hpr : SUBSET_1.isProper (TARSKI.singleton y) S) : ¬ ZFMISC_1.isTrivial S :=
  fun htr => hpr (ZFMISC_1.th132 htr hy).symm

/-- Mizar TEX_2:4: in a non-trivial set S, every singleton {y} is proper. -/
theorem th4 {S y : TarskiSet.{u}} (hntr : ¬ ZFMISC_1.isTrivial S) :
    SUBSET_1.isProper (TARSKI.singleton y) S :=
  fun heq => hntr (heq ▸ ZFMISC_1.singleton_trivial y)

/-- Mizar TEX_2:5: for a non-empty 1-sorted Y, {y} proper -> Y non-trivial. -/
theorem th5 {Y : STRUCT_0.OneSorted.{u}} {y : TarskiSet.{u}} (hy : y ∈ Y.carrier)
    (hpr : SUBSET_1.isProper (TARSKI.singleton y) Y.carrier) : ¬ STRUCT_0.isTrivial Y :=
  th3 hy hpr

/-- Mizar TEX_2:6: for a non-trivial 1-sorted Y, every {y} is proper. -/
theorem th6 {Y : STRUCT_0.OneSorted.{u}} {y : TarskiSet.{u}} (hntr : ¬ STRUCT_0.isTrivial Y) :
    SUBSET_1.isProper (TARSKI.singleton y) Y.carrier :=
  th4 hntr

/-- Mizar TEX_2:7: isTopSpace depends only on the underlying TopStruct. -/
theorem th7 {Y0 Y1 : TopStruct.{u}} (heq : Y0 = Y1) :
    PRE_TOPC.isTopSpace Y0 → PRE_TOPC.isTopSpace Y1 := by
  rw [heq]; exact id

/-- Mizar TEX_2:def 1: IT is a proper subspace of Y iff its carrier is a proper subset of Y. -/
def isProperSubSpace (Y IT : TopStruct.{u}) : Prop :=
  ∀ A, A ⊆ Y.carrier → A = IT.carrier → SUBSET_1.isProper A Y.carrier

/-- Mizar TEX_2:8 (Th8): for a subspace Y0 of Y with carrier A, A is proper iff Y0 is proper. -/
theorem th8 {Y Y0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace Y0 Y) {A : TarskiSet.{u}}
    (hA : A = Y0.carrier) : SUBSET_1.isProper A Y.carrier ↔ isProperSubSpace Y Y0 := by
  constructor
  · intro hpr B _ hB
    rw [hB, ← hA]; exact hpr
  · intro hpr
    exact hpr A (hA ▸ hsub.1) hA

/-- Mizar TEX_2:9: properness of a subspace depends only on the underlying TopStruct. -/
theorem th9 {Y Y0 Y1 : TopStruct.{u}} (heq : Y0 = Y1) :
    isProperSubSpace Y Y0 → isProperSubSpace Y Y1 := by
  rw [heq]; exact id

/-- Mizar TEX_2:10 (Th10): if Y0.carrier = Y.carrier, then Y0 is not proper. -/
theorem th10 {Y Y0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace Y0 Y)
    (heq : Y0.carrier = Y.carrier) : ¬ isProperSubSpace Y Y0 :=
  fun hpr => (th8 hsub heq.symm).mpr hpr rfl

/-- Registration: every non-empty subspace of a trivial TopStruct is non-proper. -/
theorem nonempty_subSpace_of_trivial_not_proper {Y Y0 : TopStruct.{u}}
    (htr : TEX_1.isTrivial Y) (hsub : PRE_TOPC.isSubSpace Y0 Y)
    (hne : ¬ XBOOLE_0.isEmpty Y0.carrier) : ¬ isProperSubSpace Y Y0 := by
  intro hpr
  have hApr : SUBSET_1.isProper Y0.carrier Y.carrier := (th8 hsub rfl).mpr hpr
  exact nonempty_subset_of_trivial_not_proper htr hsub.1 hne hApr

/-- Registration: every trivial subspace of a non-trivial TopStruct is proper. -/
theorem trivial_subSpace_of_nontrivial_proper {Y Y0 : TopStruct.{u}}
    (hntr : ¬ TEX_1.isTrivial Y) (hsub : PRE_TOPC.isSubSpace Y0 Y)
    (htr0 : TEX_1.isTrivial Y0) : isProperSubSpace Y Y0 := by
  rw [← th8 hsub rfl]
  intro heq
  unfold TEX_1.isTrivial at hntr htr0; exact hntr (by rw [← heq]; exact htr0)

/-- Mizar TEX_2:11: a non-proper subspace of Y equals Y as a TopStruct. -/
theorem th11 {Y Y0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace Y0 Y)
    (hnpr : ¬ isProperSubSpace Y Y0) : Y0 = Y := by
  have hcar : Y0.carrier = Y.carrier :=
    Classical.byContradiction fun hne => hnpr ((th8 hsub rfl).mp hne)
  have htop : Y0.topology = Y.topology := by
    apply TARSKI.extensionality; intro P
    constructor
    · intro hP
      have hPsub : P ⊆ Y0.carrier := (ZFMISC_1.def1 Y0.carrier P).mp (Y0.topology_family P hP)
      rcases (hsub.2 P hPsub).mp hP with ⟨Q, hQsub, hQop, rfl⟩
      rw [hcar, XBOOLE_1.th28 hQsub]
      exact hQop
    · intro hP
      have hPsub : P ⊆ Y.carrier := (ZFMISC_1.def1 Y.carrier P).mp (Y.topology_family P hP)
      have hPsub0 : P ⊆ Y0.carrier := hcar ▸ hPsub
      exact (hsub.2 P hPsub0).mpr ⟨P, hPsub, hP, (XBOOLE_1.th28 (hcar ▸ hPsub)).symm⟩
  rcases Y with ⟨⟨cY⟩, tY, tfY⟩; rcases Y0 with ⟨⟨c0⟩, t0, tf0⟩; simp only at hcar htop; subst hcar; subst htop; rfl

/-- Mizar TEX_2:12 (Th12): isDiscrete depends only on the underlying TopStruct. -/
theorem th12 {Y0 Y1 : TopStruct.{u}} (heq : Y0 = Y1) :
    TDLAT_3.isDiscrete Y0 → TDLAT_3.isDiscrete Y1 := by
  rw [heq]; exact id

/-- Mizar TEX_2:13: isAntiDiscrete depends only on the underlying TopStruct. -/
theorem th13 {Y0 Y1 : TopStruct.{u}} (heq : Y0 = Y1) :
    TDLAT_3.isAntiDiscrete Y0 → TDLAT_3.isAntiDiscrete Y1 := by
  rw [heq]; exact id

/-- Mizar TEX_2:14: isAlmostDiscrete depends only on the underlying TopStruct. -/
theorem th14 {Y0 Y1 : TopStruct.{u}} (heq : Y0 = Y1) :
    TDLAT_3.isAlmostDiscrete Y0 → TDLAT_3.isAlmostDiscrete Y1 := by
  rw [heq]; exact id

/-- Mizar TEX_2:def 2: singleton subspace Sspace(y) of Y with carrier {y}. -/
noncomputable def Sspace (Y : TopStruct.{u}) (y : TarskiSet.{u}) : TopStruct.{u} :=
  PRE_TOPC.restrictTop Y (TARSKI.singleton y)

theorem Sspace_carrier (Y : TopStruct.{u}) (y : TarskiSet.{u}) :
    (Sspace Y y).carrier = TARSKI.singleton y :=
  PRE_TOPC.restrictTop_carrier Y (TARSKI.singleton y)

theorem Sspace_isSubSpace {Y : TopStruct.{u}} {y : TarskiSet.{u}} (hy : y ∈ Y.carrier) :
    PRE_TOPC.isSubSpace (Sspace Y y) Y :=
  PRE_TOPC.restrictTop_isSubSpace (singleton_sub_iff.mpr hy)

theorem Sspace_isOneElement (Y : TopStruct.{u}) (y : TarskiSet.{u}) :
    TEX_1.isOneElement (Sspace Y y) :=
  ⟨y, Sspace_carrier Y y⟩

theorem Sspace_nonempty (Y : TopStruct.{u}) (y : TarskiSet.{u}) :
    ¬ XBOOLE_0.isEmpty (Sspace Y y).carrier := by
  rw [Sspace_carrier]; exact singleton_nonempty y

/-- Mizar TEX_2:15: Sspace(y) is proper iff {y} is proper. -/
theorem th15 {Y : TopStruct.{u}} {y : TarskiSet.{u}} (hy : y ∈ Y.carrier) :
    isProperSubSpace Y (Sspace Y y) ↔ SUBSET_1.isProper (TARSKI.singleton y) Y.carrier :=
  (th8 (Sspace_isSubSpace hy) (Sspace_carrier Y y).symm).symm

/-- Mizar TEX_2:16: if Sspace(y) is proper, then Y is non-trivial. -/
theorem th16 {Y : TopStruct.{u}} {y : TarskiSet.{u}} (hy : y ∈ Y.carrier)
    (hpr : isProperSubSpace Y (Sspace Y y)) : ¬ TEX_1.isTrivial Y :=
  th3 hy ((th15 hy).mp hpr)

/-- Mizar TEX_2:17: every 1-element subspace Y0 of Y equals Sspace(y) for some y ∈ Y. -/
theorem th17 {Y Y0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace Y0 Y)
    (h1 : TEX_1.isOneElement Y0) : ∃ y, y ∈ Y.carrier ∧ Y0 = Sspace Y y := by
  rcases h1 with ⟨y, hcar⟩
  have hyY : y ∈ Y.carrier := hsub.1 y (hcar ▸ mem_singleton_iff.mpr rfl)
  refine ⟨y, hyY, ?_⟩
  exact PRE_TOPC.restrictTop_unique hsub hcar

/-- Mizar TEX_2:18: if Sspace(y) is TopSpace-like, it is discrete and anti-discrete. -/
theorem th18 {Y : TopStruct.{u}} {y : TarskiSet.{u}}
    (hT : PRE_TOPC.isTopSpace (Sspace Y y)) :
    TDLAT_3.isDiscrete (Sspace Y y) ∧ TDLAT_3.isAntiDiscrete (Sspace Y y) :=
  let ⟨had, hd⟩ := TEX_1.oneElement_antiDiscrete_discrete hT (Sspace_isOneElement Y y)
  ⟨hd, had⟩

/-- Registration: a non-proper subspace of a TopSpace is open and closed. -/
theorem nonproper_subSpace_open_closed {X X0 : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hsub : PRE_TOPC.isSubSpace X0 X)
    (hnpr : ¬ isProperSubSpace X X0) :
    TSEP_1.isOpenSubSpace X X0 ∧ PRE_TOPC.isClosed X X0.carrier := by
  have heq : X0 = X := th11 hsub hnpr
  subst heq
  exact ⟨TSEP_1.self_isOpenSubSpace hX, PRE_TOPC.wholeSubset_isClosed hX⟩

/-- Registration: a proper non-empty subspace of an anti-discrete TopSpace is neither open nor closed. -/
theorem proper_nonempty_subSpace_of_antiDiscrete {X X0 : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (had : TDLAT_3.isAntiDiscrete X)
    (hsub : PRE_TOPC.isSubSpace X0 X) (hne : ¬ XBOOLE_0.isEmpty X0.carrier)
    (hpr : isProperSubSpace X X0) :
    ¬ PRE_TOPC.isOpen X X0.carrier ∧ ¬ PRE_TOPC.isClosed X X0.carrier := by
  have hneCar : X0.carrier ≠ X.carrier := (th8 hsub rfl).mpr hpr
  have hneEmp : X0.carrier ≠ (∅ : TarskiSet.{u}) :=
    fun he => hne (fun ⟨x, hx⟩ => not_mem_empty x (he ▸ hx))
  constructor
  · intro hop
    rcases (TDLAT_3.th18 hX).mp had X0.carrier hsub.1 hop with h | h
    · exact hneEmp h
    · exact hneCar h
  · intro hcl
    rcases (TDLAT_3.th19 hX).mp had X0.carrier hsub.1 hcl with h | h
    · exact hneEmp h
    · exact hneCar h

/-! ## Section 2: Discrete subsets (Def3–Def4) -/

/-- Mizar TEX_2:def 3: IT is a discrete subset of Y iff every D ⊆ IT is IT ∩ G
    for some open G ⊆ Y. -/
def isDiscreteSubset (Y : TopStruct.{u}) (IT : TarskiSet.{u}) : Prop :=
  ∀ D, D ⊆ IT → ∃ G, G ⊆ Y.carrier ∧ PRE_TOPC.isOpen Y G ∧ IT ∩ G = D

/-- Mizar TEX_2:def 4 (redefine/compatibility): A ⊆ Y is discrete iff every D ⊆ A
    is A ∩ F for some closed F ⊆ Y. -/
theorem isDiscreteSubset_iff_closed {Y : TopStruct.{u}} {A : TarskiSet.{u}}
    (hA : A ⊆ Y.carrier) :
    isDiscreteSubset Y A ↔
      ∀ D, D ⊆ A → ∃ F, F ⊆ Y.carrier ∧ PRE_TOPC.isClosed Y F ∧ A ∩ F = D := by
  constructor
  · intro hdisc D hDA
    have hsub : A \ D ⊆ A := fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1
    rcases hdisc (A \ D) hsub with ⟨G, hGY, hGop, hAG⟩
    refine ⟨Y.carrier \ G, fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1, ?_, ?_⟩
    · unfold PRE_TOPC.isClosed PRE_TOPC.compl STRUCT_0.wholeSubset
      have hcc : Y.carrier \ (Y.carrier \ G) = G := by
        apply TARSKI.extensionality; intro x
        simp only [XBOOLE_0.def5]
        constructor
        · rintro ⟨hxY, hno⟩; exact Classical.byContradiction fun hxG => hno ⟨hxY, hxG⟩
        · intro hxG; exact ⟨hGY x hxG, fun h => h.2 hxG⟩
      change PRE_TOPC.isOpen Y (Y.carrier \ (Y.carrier \ G)); rw [hcc]; exact hGop
    · apply TARSKI.extensionality; intro x
      simp only [XBOOLE_0.def4, XBOOLE_0.def5]
      constructor
      · rintro ⟨hxA, _, hnxG⟩
        exact Classical.byContradiction fun hnxD => by
          have h1 : x ∈ A \ D := (XBOOLE_0.def5 _ _ x).mpr ⟨hxA, hnxD⟩
          rw [← hAG] at h1
          exact hnxG ((XBOOLE_0.def4 _ _ x).mp h1).2
      · intro hxD
        refine ⟨hDA x hxD, hA x (hDA x hxD), fun hxG => ?_⟩
        have h1 : x ∈ A ∩ G := (XBOOLE_0.def4 _ _ x).mpr ⟨hDA x hxD, hxG⟩
        rw [hAG] at h1
        exact ((XBOOLE_0.def5 _ _ x).mp h1).2 hxD
  · intro hcl D hDA
    have hsub : A \ D ⊆ A := fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1
    rcases hcl (A \ D) hsub with ⟨F, hFY, hFcl, hAF⟩
    refine ⟨Y.carrier \ F, fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1, hFcl, ?_⟩
    apply TARSKI.extensionality; intro x
    simp only [XBOOLE_0.def4, XBOOLE_0.def5]
    constructor
    · rintro ⟨hxA, _, hnxF⟩
      exact Classical.byContradiction fun hnxD => by
        have h1 : x ∈ A \ D := (XBOOLE_0.def5 _ _ x).mpr ⟨hxA, hnxD⟩
        rw [← hAF] at h1
        exact hnxF ((XBOOLE_0.def4 _ _ x).mp h1).2
    · intro hxD
      refine ⟨hDA x hxD, hA x (hDA x hxD), fun hxF => ?_⟩
      have h1 : x ∈ A ∩ F := (XBOOLE_0.def4 _ _ x).mpr ⟨hDA x hxD, hxF⟩
      rw [hAF] at h1
      exact ((XBOOLE_0.def5 _ _ x).mp h1).2 hxD

/-! ## Section 3: Properties of discrete subsets (Th19–Th38) -/

/-- Mizar TEX_2:19 (Th19): isDiscreteSubset depends only on the underlying TopStruct. -/
theorem th19 {Y0 Y1 : TopStruct.{u}} {D0 D1 : TarskiSet.{u}}
    (heq : Y0 = Y1) (hD : D0 = D1) : isDiscreteSubset Y0 D0 → isDiscreteSubset Y1 D1 := by
  rw [heq, hD]; exact id

/-- Mizar TEX_2:20 (Th20): for a subspace Y0 of Y with carrier A, A is discrete iff Y0 is discrete. -/
theorem th20 {Y Y0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace Y0 Y) {A : TarskiSet.{u}}
    (hA : A = Y0.carrier) : isDiscreteSubset Y A ↔ TDLAT_3.isDiscrete Y0 := by
  subst hA
  rw [TDLAT_3.th15]
  constructor
  · intro hdisc D hD
    rcases hdisc D hD with ⟨G, hGY, hGop, hAG⟩
    exact (hsub.2 D hD).mpr ⟨G, hGY, hGop, by rw [XBOOLE_0.inter_comm]; exact hAG.symm⟩
  · intro hopen D hD
    rcases (hsub.2 D hD).mp (hopen D hD) with ⟨G, hGY, hGop, hGD⟩
    exact ⟨G, hGY, hGop, by rw [XBOOLE_0.inter_comm]; exact hGD.symm⟩

/-- Mizar TEX_2:21 (Th21): Y.carrier is a discrete subset of Y iff Y is discrete. -/
theorem th21 {Y : TopStruct.{u}} {A : TarskiSet.{u}} (hA : A = Y.carrier) :
    isDiscreteSubset Y A ↔ TDLAT_3.isDiscrete Y :=
  th20 (PRE_TOPC.self_isSubSpace Y) hA

/-- Mizar TEX_2:22 (Th22): every subset of a discrete subset is discrete. -/
theorem th22 {Y : TopStruct.{u}} {A B : TarskiSet.{u}} (hBA : B ⊆ A)
    (hA : isDiscreteSubset Y A) : isDiscreteSubset Y B := by
  intro D hDB
  have hDA : D ⊆ A := fun x hx => hBA x (hDB x hx)
  rcases hA D hDA with ⟨G, hGY, hGop, hAG⟩
  refine ⟨G, hGY, hGop, ?_⟩
  apply TARSKI.extensionality; intro x
  simp only [XBOOLE_0.def4]
  constructor
  · rintro ⟨hxB, hxG⟩
    have hxAG : x ∈ A ∩ G := (XBOOLE_0.def4 _ _ x).mpr ⟨hBA x hxB, hxG⟩
    exact hAG ▸ hxAG
  · intro hxD
    have hxAG : x ∈ A ∩ G := hAG.symm ▸ hxD
    exact ⟨hDB x hxD, ((XBOOLE_0.def4 _ _ x).mp hxAG).2⟩

/-- Mizar TEX_2:23: if A or B is discrete, then A ∩ B is discrete. -/
theorem th23 {Y : TopStruct.{u}} {A B : TarskiSet.{u}}
    (h : isDiscreteSubset Y A ∨ isDiscreteSubset Y B) : isDiscreteSubset Y (A ∩ B) := by
  rcases h with hA | hB
  · exact th22 (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).1) hA
  · exact th22 (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2) hB

/-- Mizar TEX_2:24 (Th24): if open sets are closed under binary intersection and union,
    the union of two open discrete subsets is discrete. -/
theorem th24 {Y : TopStruct.{u}}
    (hopen : ∀ P Q, P ⊆ Y.carrier → Q ⊆ Y.carrier →
      PRE_TOPC.isOpen Y P → PRE_TOPC.isOpen Y Q →
      PRE_TOPC.isOpen Y (P ∩ Q) ∧ PRE_TOPC.isOpen Y (P ∪ Q))
    {A B : TarskiSet.{u}} (hAY : A ⊆ Y.carrier) (hBY : B ⊆ Y.carrier)
    (hAop : PRE_TOPC.isOpen Y A) (hBop : PRE_TOPC.isOpen Y B)
    (hAd : isDiscreteSubset Y A) (hBd : isDiscreteSubset Y B) :
    isDiscreteSubset Y (A ∪ B) := by
  intro D hDAB
  rcases hAd (D ∩ A) (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2) with ⟨GA, hGAY, hGAop, hAGA⟩
  rcases hBd (D ∩ B) (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2) with ⟨GB, hGBY, hGBop, hBGB⟩
  have h1 := hopen A GA hAY hGAY hAop hGAop
  have h2 := hopen B GB hBY hGBY hBop hGBop
  have h1sub : A ∩ GA ⊆ Y.carrier := fun x hx => hAY x ((XBOOLE_0.def4 _ _ x).mp hx).1
  have h2sub : B ∩ GB ⊆ Y.carrier := fun x hx => hBY x ((XBOOLE_0.def4 _ _ x).mp hx).1
  have h3 := (hopen (A ∩ GA) (B ∩ GB) h1sub h2sub h1.1 h2.1).2
  refine ⟨(A ∩ GA) ∪ (B ∩ GB), fun x hx => ?_, h3, ?_⟩
  · rcases (XBOOLE_0.def3 _ _ x).mp hx with hx1 | hx2
    · exact h1sub x hx1
    · exact h2sub x hx2
  · rw [hAGA, hBGB]
    apply TARSKI.extensionality; intro x
    simp only [XBOOLE_0.def3, XBOOLE_0.def4]
    constructor
    · rintro ⟨_, ⟨hxD, _⟩ | ⟨hxD, _⟩⟩ <;> exact hxD
    · intro hxD
      have hxAB := (XBOOLE_0.def3 _ _ x).mp (hDAB x hxD)
      refine ⟨hxAB, ?_⟩
      rcases hxAB with hxA | hxB
      · exact Or.inl ⟨hxD, hxA⟩
      · exact Or.inr ⟨hxD, hxB⟩

/-- Mizar TEX_2:25 (Th25): if closed sets are closed under binary intersection and union,
    the union of two closed discrete subsets is discrete. -/
theorem th25 {Y : TopStruct.{u}}
    (hclosed : ∀ P Q, P ⊆ Y.carrier → Q ⊆ Y.carrier →
      PRE_TOPC.isClosed Y P → PRE_TOPC.isClosed Y Q →
      PRE_TOPC.isClosed Y (P ∩ Q) ∧ PRE_TOPC.isClosed Y (P ∪ Q))
    {A B : TarskiSet.{u}} (hAY : A ⊆ Y.carrier) (hBY : B ⊆ Y.carrier)
    (hAcl : PRE_TOPC.isClosed Y A) (hBcl : PRE_TOPC.isClosed Y B)
    (hAd : isDiscreteSubset Y A) (hBd : isDiscreteSubset Y B) :
    isDiscreteSubset Y (A ∪ B) := by
  have hABY : A ∪ B ⊆ Y.carrier := fun x hx => by
    rcases (XBOOLE_0.def3 _ _ x).mp hx with h | h
    · exact hAY x h
    · exact hBY x h
  rw [isDiscreteSubset_iff_closed hABY]
  intro D hDAB
  rcases (isDiscreteSubset_iff_closed hAY).mp hAd (D ∩ A)
    (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2) with ⟨FA, hFAY, hFAcl, hAFA⟩
  rcases (isDiscreteSubset_iff_closed hBY).mp hBd (D ∩ B)
    (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2) with ⟨FB, hFBY, hFBcl, hBFB⟩
  have h1 := hclosed A FA hAY hFAY hAcl hFAcl
  have h2 := hclosed B FB hBY hFBY hBcl hFBcl
  have h1sub : A ∩ FA ⊆ Y.carrier := fun x hx => hAY x ((XBOOLE_0.def4 _ _ x).mp hx).1
  have h2sub : B ∩ FB ⊆ Y.carrier := fun x hx => hBY x ((XBOOLE_0.def4 _ _ x).mp hx).1
  have h3 := (hclosed (A ∩ FA) (B ∩ FB) h1sub h2sub h1.1 h2.1).2
  refine ⟨(A ∩ FA) ∪ (B ∩ FB), fun x hx => ?_, h3, ?_⟩
  · rcases (XBOOLE_0.def3 _ _ x).mp hx with hx1 | hx2
    · exact h1sub x hx1
    · exact h2sub x hx2
  · rw [hAFA, hBFB]
    apply TARSKI.extensionality; intro x
    simp only [XBOOLE_0.def3, XBOOLE_0.def4]
    constructor
    · rintro ⟨_, ⟨hxD, _⟩ | ⟨hxD, _⟩⟩ <;> exact hxD
    · intro hxD
      have hxAB := (XBOOLE_0.def3 _ _ x).mp (hDAB x hxD)
      refine ⟨hxAB, ?_⟩
      rcases hxAB with hxA | hxB
      · exact Or.inl ⟨hxD, hxA⟩
      · exact Or.inr ⟨hxD, hxB⟩

/-- Mizar TEX_2:26 (Th26): if A is discrete and x ∈ A, there is an open G with A ∩ G = {x}. -/
theorem th26 {Y : TopStruct.{u}} {A : TarskiSet.{u}}
    (hA : isDiscreteSubset Y A) {x : TarskiSet.{u}} (hx : x ∈ A) :
    ∃ G, G ⊆ Y.carrier ∧ PRE_TOPC.isOpen Y G ∧ A ∩ G = TARSKI.singleton x :=
  hA (TARSKI.singleton x) (singleton_sub_iff.mpr hx)

/-- Mizar TEX_2:27: if A ⊆ Y is discrete and x ∈ A, there is a closed F with A ∩ F = {x}. -/
theorem th27 {Y : TopStruct.{u}} {A : TarskiSet.{u}} (hAY : A ⊆ Y.carrier)
    (hA : isDiscreteSubset Y A) {x : TarskiSet.{u}} (hx : x ∈ A) :
    ∃ F, F ⊆ Y.carrier ∧ PRE_TOPC.isClosed Y F ∧ A ∩ F = TARSKI.singleton x :=
  (isDiscreteSubset_iff_closed hAY).mp hA (TARSKI.singleton x) (singleton_sub_iff.mpr hx)

/-- Mizar TEX_2:28 (Th28): every non-empty discrete subset A0 of X is the carrier of a
    discrete strict non-empty subspace X0 of X. -/
theorem th28 {X : TopStruct.{u}} {A0 : TarskiSet.{u}} (hA0X : A0 ⊆ X.carrier)
    (hne : ¬ XBOOLE_0.isEmpty A0) (hd : isDiscreteSubset X A0) :
    ∃ X0 : TopStruct.{u}, PRE_TOPC.isSubSpace X0 X ∧ ¬ XBOOLE_0.isEmpty X0.carrier ∧
      TDLAT_3.isDiscrete X0 ∧ A0 = X0.carrier := by
  refine ⟨PRE_TOPC.restrictTop X A0, PRE_TOPC.restrictTop_isSubSpace hA0X, ?_, ?_, ?_⟩
  · rw [PRE_TOPC.restrictTop_carrier]; exact hne
  · exact (th20 (PRE_TOPC.restrictTop_isSubSpace hA0X) (PRE_TOPC.restrictTop_carrier X A0).symm).mp hd
  · exact (PRE_TOPC.restrictTop_carrier X A0).symm

/-- Mizar TEX_2:29 (Th29): the empty subset of a TopSpace is discrete. -/
theorem th29 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) :
    isDiscreteSubset X (∅ : TarskiSet.{u}) := by
  intro D hD
  have hDe : D = (∅ : TarskiSet.{u}) := subset_antisymm hD (fun x hx => False.elim (not_mem_empty x hx))
  subst hDe
  refine ⟨∅, fun x hx => False.elim (not_mem_empty x hx), empty_isOpen hX, ?_⟩
  apply TARSKI.extensionality; intro x
  simp only [XBOOLE_0.def4]
  exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

/-- Mizar TEX_2:30 (Th30): every singleton {x} in a TopSpace X is discrete. -/
theorem th30 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {x : TarskiSet.{u}}
    (hx : x ∈ X.carrier) : isDiscreteSubset X (TARSKI.singleton x) := by
  have hT : PRE_TOPC.isTopSpace (Sspace X x) :=
    PRE_TOPC.subSpace_isTopSpace hX (Sspace_isSubSpace hx)
  exact (th20 (Sspace_isSubSpace hx) (Sspace_carrier X x).symm).mpr (th18 hT).1

/-- Mizar TEX_2:31 (Th31): in a TopSpace X, if each x ∈ A is isolated in A by an open set,
    then A is discrete. -/
theorem th31 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hiso : ∀ x, x ∈ A → ∃ G, G ⊆ X.carrier ∧ PRE_TOPC.isOpen X G ∧ A ∩ G = TARSKI.singleton x) :
    isDiscreteSubset X A := by
  intro D hDA
  let F := AXIOMS.sep (ZFMISC_1.bool X.carrier)
    (fun G => PRE_TOPC.isOpen X G ∧ ∃ x, x ∈ D ∧ A ∩ G = TARSKI.singleton x)
  have hFbool : F ⊆ ZFMISC_1.bool X.carrier := fun G hG => ((AXIOMS.sep_iff _ _ G).mp hG).1
  have hFopen : F ⊆ X.topology := fun G hG => ((AXIOMS.sep_iff _ _ G).mp hG).2.1
  have hunOpen : PRE_TOPC.isOpen X (TARSKI.union F) := hX.2.1 F hFbool hFopen
  have hunSub : TARSKI.union F ⊆ X.carrier :=
    (ZFMISC_1.def1 X.carrier _).mp (X.topology_family _ hunOpen)
  refine ⟨TARSKI.union F, hunSub, hunOpen, ?_⟩
  apply TARSKI.extensionality; intro y
  simp only [XBOOLE_0.def4, TARSKI.def4]
  constructor
  · rintro ⟨hyA, G, hyG, hGF⟩
    rcases ((AXIOMS.sep_iff _ _ G).mp hGF).2.2 with ⟨x, hxD, hAG⟩
    have hyAG : y ∈ A ∩ G := (XBOOLE_0.def4 _ _ y).mpr ⟨hyA, hyG⟩
    rw [hAG, mem_singleton_iff] at hyAG
    exact hyAG ▸ hxD
  · intro hyD
    rcases hiso y (hDA y hyD) with ⟨G, hGX, hGop, hAG⟩
    refine ⟨hDA y hyD, G, ?_, ?_⟩
    · have hyAG : y ∈ A ∩ G := hAG.symm ▸ mem_singleton_iff.mpr rfl
      exact ((XBOOLE_0.def4 _ _ y).mp hyAG).2
    · exact (AXIOMS.sep_iff _ _ G).mpr ⟨(ZFMISC_1.def1 X.carrier G).mpr hGX, hGop, y, hyD, hAG⟩

/-- Mizar TEX_2:32: in a TopSpace, the union of two open discrete subsets is discrete. -/
theorem th32 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A B : TarskiSet.{u}}
    (hAX : A ⊆ X.carrier) (hBX : B ⊆ X.carrier)
    (hAop : PRE_TOPC.isOpen X A) (hBop : PRE_TOPC.isOpen X B)
    (hAd : isDiscreteSubset X A) (hBd : isDiscreteSubset X B) :
    isDiscreteSubset X (A ∪ B) := by
  apply th24 _ hAX hBX hAop hBop hAd hBd
  intro P Q hP hQ hPop hQop
  exact ⟨hX.2.2 P Q hP hQ hPop hQop, open_union hX hP hQ hPop hQop⟩

/-- Mizar TEX_2:33: in a TopSpace, the union of two closed discrete subsets is discrete. -/
theorem th33 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A B : TarskiSet.{u}}
    (hAX : A ⊆ X.carrier) (hBX : B ⊆ X.carrier)
    (hAcl : PRE_TOPC.isClosed X A) (hBcl : PRE_TOPC.isClosed X B)
    (hAd : isDiscreteSubset X A) (hBd : isDiscreteSubset X B) :
    isDiscreteSubset X (A ∪ B) := by
  apply th25 _ hAX hBX hAcl hBcl hAd hBd
  intro P Q hP hQ hPcl hQcl
  exact ⟨closed_inter hX hP hQ hPcl hQcl, closed_union hX hP hQ hPcl hQcl⟩

/-- Mizar TEX_2:34: an everywhere_dense discrete subset of a TopSpace is open. -/
theorem th34 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hAX : A ⊆ X.carrier) (hed : TOPS_3.isEverywhereDense X A) (hd : isDiscreteSubset X A) :
    PRE_TOPC.isOpen X A := by
  have hIntSub : TOPS_1.Int X A ⊆ A := TOPS_1.th16 hAX
  have hDiffSub : A \ TOPS_1.Int X A ⊆ A := fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1
  rcases hd (A \ TOPS_1.Int X A) hDiffSub with ⟨G, hGX, hGop, hAG⟩
  have hGIntDisj : G ∩ TOPS_1.Int X A = (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro x
    simp only [XBOOLE_0.def4]
    constructor
    · rintro ⟨hxG, hxI⟩
      have hxAG : x ∈ A ∩ G := (XBOOLE_0.def4 _ _ x).mpr ⟨hIntSub x hxI, hxG⟩
      rw [hAG] at hxAG
      exact False.elim (((XBOOLE_0.def5 _ _ x).mp hxAG).2 hxI)
    · intro hx; exact False.elim (not_mem_empty x hx)
  -- G is open and disjoint from Int A, whose closure is X.carrier, so G = ∅
  have hGempty : G = (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro x
    constructor
    · intro hxG
      have hxX : x ∈ X.carrier := hGX x hxG
      have hClSub : PRE_TOPC.Cl X (TOPS_1.Int X A) ⊆ X.carrier \ G := by
        have hIntSubCG : TOPS_1.Int X A ⊆ X.carrier \ G := fun y hy =>
          (XBOOLE_0.def5 _ _ y).mpr ⟨hAX y (hIntSub y hy), fun hyG =>
            not_mem_empty y (hGIntDisj ▸ (XBOOLE_0.def4 _ _ y).mpr ⟨hyG, hy⟩)⟩
        have hCGsub : X.carrier \ G ⊆ X.carrier := fun y hy => ((XBOOLE_0.def5 _ _ y).mp hy).1
        have hCGcl : PRE_TOPC.isClosed X (X.carrier \ G) := by
          unfold PRE_TOPC.isClosed PRE_TOPC.compl STRUCT_0.wholeSubset
          have hcc : X.carrier \ (X.carrier \ G) = G := by
            apply TARSKI.extensionality; intro z
            simp only [XBOOLE_0.def5]
            exact ⟨fun ⟨hzX, hno⟩ => Classical.byContradiction fun h => hno ⟨hzX, h⟩,
              fun hzG => ⟨hGX z hzG, fun h => h.2 hzG⟩⟩
          change PRE_TOPC.isOpen X (X.carrier \ (X.carrier \ G))
          rw [hcc]; exact hGop
        have hmono := PRE_TOPC.th19 (T := X) hIntSubCG
        rw [(PRE_TOPC.th22 hCGsub).1 hCGcl] at hmono
        exact hmono
      have hxCl : x ∈ PRE_TOPC.Cl X (TOPS_1.Int X A) := hed.symm ▸ hxX
      exact False.elim (((XBOOLE_0.def5 _ _ x).mp (hClSub x hxCl)).2 hxG)
    · intro hx; exact False.elim (not_mem_empty x hx)
  have hAeqInt : A = TOPS_1.Int X A := by
    apply subset_antisymm _ hIntSub
    intro x hxA
    exact Classical.byContradiction fun hnxI => by
      have hxD : x ∈ A \ TOPS_1.Int X A := (XBOOLE_0.def5 _ _ x).mpr ⟨hxA, hnxI⟩
      rw [← hAG, hGempty] at hxD
      exact not_mem_empty x ((XBOOLE_0.def4 _ _ x).mp hxD).2
  rw [hAeqInt]
  exact TOPS_1.Int_isOpen hX A

/-- Mizar TEX_2:35 (Th35): in a TopSpace X, A ⊆ X is discrete iff ∀ D ⊆ A, A ∩ Cl D = D. -/
theorem th35 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hAX : A ⊆ X.carrier) :
    isDiscreteSubset X A ↔ ∀ D, D ⊆ A → A ∩ PRE_TOPC.Cl X D = D := by
  rw [isDiscreteSubset_iff_closed hAX]
  constructor
  · intro hcl D hDA
    rcases hcl D hDA with ⟨F, hFX, hFcl, hAF⟩
    have hDF : D ⊆ F := fun x hx => ((XBOOLE_0.def4 _ _ x).mp (hAF.symm ▸ hx)).2
    have hClDF : PRE_TOPC.Cl X D ⊆ F := by
      have hm := PRE_TOPC.th19 (T := X) hDF
      rw [(PRE_TOPC.th22 hFX).1 hFcl] at hm
      exact hm
    apply subset_antisymm
    · intro x hx
      rcases (XBOOLE_0.def4 _ _ x).mp hx with ⟨hxA, hxCl⟩
      exact hAF ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxA, hClDF x hxCl⟩
    · intro x hxD
      have hDX : D ⊆ X.carrier := fun z hz => hAX z (hDA z hz)
      exact (XBOOLE_0.def4 _ _ x).mpr ⟨hDA x hxD, PRE_TOPC.th18 hDX x hxD⟩
  · intro h D hDA
    have hClSub : PRE_TOPC.Cl X D ⊆ X.carrier := Cl_sub
    have hClClosed : PRE_TOPC.isClosed X (PRE_TOPC.Cl X D) :=
      (PRE_TOPC.th22 hClSub).2 hX PRE_TOPC.Cl_idempotent
    exact ⟨PRE_TOPC.Cl X D, hClSub, hClClosed, h D hDA⟩

/-- Mizar TEX_2:36 (Th36): if A ⊆ X is discrete and x ∈ A, then A ∩ Cl {x} = {x}. -/
theorem th36 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hAX : A ⊆ X.carrier) (hd : isDiscreteSubset X A) {x : TarskiSet.{u}} (hx : x ∈ A) :
    A ∩ PRE_TOPC.Cl X (TARSKI.singleton x) = TARSKI.singleton x :=
  (th35 hX hAX).mp hd (TARSKI.singleton x) (singleton_sub_iff.mpr hx)

/-- Mizar TEX_2:37: in a discrete TopSpace X, every subset A ⊆ X is discrete. -/
theorem th37 {X : TopStruct.{u}} (hd : TDLAT_3.isDiscrete X) {A : TarskiSet.{u}}
    (hAX : A ⊆ X.carrier) : isDiscreteSubset X A :=
  th22 hAX ((th21 rfl).mpr hd)

/-- Mizar TEX_2:38 (Th38): in an anti-discrete TopSpace X, a non-empty subset A ⊆ X
    is discrete iff A is trivial. -/
theorem th38 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (had : TDLAT_3.isAntiDiscrete X)
    {A : TarskiSet.{u}} (hAX : A ⊆ X.carrier) (hne : ¬ XBOOLE_0.isEmpty A) :
    isDiscreteSubset X A ↔ ZFMISC_1.isTrivial A := by
  constructor
  · intro hd
    rcases th28 hAX hne hd with ⟨X0, hsub, hne0, hd0, hAeq⟩
    have had0 : TDLAT_3.isAntiDiscrete X0 := TDLAT_3.subSpace_of_antiDiscrete hX had hsub
    have htr0 : TEX_1.isTrivial X0 := TEX_1.discrete_antiDiscrete_trivial hd0 had0
    rw [hAeq]; exact htr0
  · intro htr
    rcases ZFMISC_1.th131 hne htr with ⟨x, rfl⟩
    exact th30 hX (hAX x (mem_singleton_iff.mpr rfl))

/-! ## Section 4: Maximal discrete subsets and subspaces (Def5–Def6, Th39–Th47, Scheme) -/

/-- Mizar TEX_2:def 5: IT is a maximal discrete subset of Y. -/
def isMaximalDiscreteSubset (Y : TopStruct.{u}) (IT : TarskiSet.{u}) : Prop :=
  isDiscreteSubset Y IT ∧ ∀ D, D ⊆ Y.carrier → isDiscreteSubset Y D → IT ⊆ D → IT = D

/-- Mizar TEX_2:39: isMaximalDiscreteSubset depends only on the underlying TopStruct. -/
theorem th39 {Y0 Y1 : TopStruct.{u}} {D0 D1 : TarskiSet.{u}}
    (heq : Y0 = Y1) (hD : D0 = D1) :
    isMaximalDiscreteSubset Y0 D0 → isMaximalDiscreteSubset Y1 D1 := by
  rw [heq, hD]; exact id

/-- Mizar TEX_2:40 (Th40): in a non-empty TopSpace X, ∅ is not maximal_discrete. -/
theorem th40 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (hne : ¬ XBOOLE_0.isEmpty X.carrier) :
    ¬ isMaximalDiscreteSubset X (∅ : TarskiSet.{u}) := by
  intro hmax
  have hex : ∃ x, x ∈ X.carrier := Classical.byContradiction hne
  rcases hex with ⟨x, hxX⟩
  have heq := hmax.2 (TARSKI.singleton x) (singleton_sub_iff.mpr hxX) (th30 hX hxX)
    (fun z hz => False.elim (not_mem_empty z hz))
  exact not_mem_empty x (heq.symm ▸ mem_singleton_iff.mpr rfl)

/-- Mizar TEX_2:41 (Th41): in a TopSpace X, an open maximal_discrete subset A ⊆ X is dense. -/
theorem th41 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) {A : TarskiSet.{u}}
    (hAX : A ⊆ X.carrier) (hAop : PRE_TOPC.isOpen X A) (hmax : isMaximalDiscreteSubset X A) :
    TOPS_1.isDense X A := by
  unfold TOPS_1.isDense
  apply subset_antisymm Cl_sub
  intro x hxX
  exact Classical.byContradiction fun hnxCl => by
    have hGsub : X.carrier \ PRE_TOPC.Cl X A ⊆ X.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
    have hClSub : PRE_TOPC.Cl X A ⊆ X.carrier := Cl_sub
    have hClClosed : PRE_TOPC.isClosed X (PRE_TOPC.Cl X A) :=
      (PRE_TOPC.th22 hClSub).2 hX PRE_TOPC.Cl_idempotent
    have hGop : PRE_TOPC.isOpen X (X.carrier \ PRE_TOPC.Cl X A) := hClClosed
    have hDsub : A ∪ TARSKI.singleton x ⊆ X.carrier := fun z hz => by
      rcases (XBOOLE_0.def3 _ _ z).mp hz with h | h
      · exact hAX z h
      · exact (mem_singleton_iff.mp h) ▸ hxX
    have hDdisc : isDiscreteSubset X (A ∪ TARSKI.singleton x) := by
      apply th31 hX
      intro y hy
      rcases (XBOOLE_0.def3 _ _ y).mp hy with hyA | hyx
      · rcases th26 hmax.1 hyA with ⟨G, hGX, hGop', hAG⟩
        have hAGsub : A ∩ G ⊆ X.carrier := fun z hz => hAX z ((XBOOLE_0.def4 _ _ z).mp hz).1
        have hAGop : PRE_TOPC.isOpen X (A ∩ G) := hX.2.2 A G hAX hGX hAop hGop'
        refine ⟨A ∩ G, hAGsub, hAGop, ?_⟩
        rw [hAG]
        apply TARSKI.extensionality; intro z
        simp only [XBOOLE_0.def4, XBOOLE_0.def3, mem_singleton_iff]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro rfl; exact ⟨Or.inl hyA, rfl⟩
      · rw [mem_singleton_iff.mp hyx]
        refine ⟨X.carrier \ PRE_TOPC.Cl X A, hGsub, hGop, ?_⟩
        apply TARSKI.extensionality; intro z
        simp only [XBOOLE_0.def4, XBOOLE_0.def3, XBOOLE_0.def5, mem_singleton_iff]
        constructor
        · rintro ⟨hzA | rfl, _, hnzCl⟩
          · exact False.elim (hnzCl (PRE_TOPC.th18 hAX z hzA))
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, hxX, hnxCl⟩
    have heq := hmax.2 (A ∪ TARSKI.singleton x) hDsub hDdisc
      (fun z hz => (XBOOLE_0.def3 _ _ z).mpr (Or.inl hz))
    have hxA : x ∈ A := heq.symm ▸ (XBOOLE_0.def3 _ _ x).mpr (Or.inr (mem_singleton_iff.mpr rfl))
    exact hnxCl (PRE_TOPC.th18 hAX x hxA)

/-- Mizar TEX_2:42: in a TopSpace X, a dense discrete subset A ⊆ X is maximal_discrete. -/
theorem th42 {X : TopStruct.{u}} {A : TarskiSet.{u}}
    (hAX : A ⊆ X.carrier) (hdense : TOPS_1.isDense X A) (hd : isDiscreteSubset X A) :
    isMaximalDiscreteSubset X A := by
  refine ⟨hd, fun D hDX hDd hAD => ?_⟩
  apply subset_antisymm hAD
  intro x hxD
  exact Classical.byContradiction fun hnxA => by
    rcases th26 hDd hxD with ⟨G, hGX, hGop, hDG⟩
    have hGAdisj : G ∩ A = (∅ : TarskiSet.{u}) := by
      apply TARSKI.extensionality; intro y
      simp only [XBOOLE_0.def4]
      constructor
      · rintro ⟨hyG, hyA⟩
        have hyDG : y ∈ D ∩ G := (XBOOLE_0.def4 _ _ y).mpr ⟨hAD y hyA, hyG⟩
        rw [hDG, mem_singleton_iff] at hyDG
        exact False.elim (hnxA (hyDG ▸ hyA))
      · intro hy; exact False.elim (not_mem_empty y hy)
    have hAsubCG : A ⊆ X.carrier \ G := fun y hyA =>
      (XBOOLE_0.def5 _ _ y).mpr ⟨hAX y hyA, fun hyG =>
        not_mem_empty y (hGAdisj ▸ (XBOOLE_0.def4 _ _ y).mpr ⟨hyG, hyA⟩)⟩
    have hCGsub : X.carrier \ G ⊆ X.carrier := fun y hy => ((XBOOLE_0.def5 _ _ y).mp hy).1
    have hCGcl : PRE_TOPC.isClosed X (X.carrier \ G) := by
      unfold PRE_TOPC.isClosed PRE_TOPC.compl STRUCT_0.wholeSubset
      have hcc : X.carrier \ (X.carrier \ G) = G := by
        apply TARSKI.extensionality; intro z
        simp only [XBOOLE_0.def5]
        exact ⟨fun ⟨hzX, hno⟩ => Classical.byContradiction fun h => hno ⟨hzX, h⟩,
          fun hzG => ⟨hGX z hzG, fun h => h.2 hzG⟩⟩
      change PRE_TOPC.isOpen X (X.carrier \ (X.carrier \ G))
      rw [hcc]; exact hGop
    have hClSub := PRE_TOPC.th19 (T := X) hAsubCG
    rw [(PRE_TOPC.th22 hCGsub).1 hCGcl, hdense] at hClSub
    have hxG : x ∈ G := ((XBOOLE_0.def4 _ _ x).mp (hDG.symm ▸ mem_singleton_iff.mpr rfl)).2
    exact ((XBOOLE_0.def5 _ _ x).mp (hClSub x (hDX x hxD))).2 hxG

/-- Mizar TEX_2:43 (Th43): in a discrete TopSpace X, A ⊆ X is maximal_discrete iff A is non-proper. -/
theorem th43 {X : TopStruct.{u}} (hd : TDLAT_3.isDiscrete X) {A : TarskiSet.{u}}
    (hAX : A ⊆ X.carrier) :
    isMaximalDiscreteSubset X A ↔ ¬ SUBSET_1.isProper A X.carrier := by
  constructor
  · intro hmax hpr
    exact hpr (hmax.2 X.carrier (fun _ hx => hx) (th37 hd (fun _ hx => hx)) hAX)
  · intro hnpr
    have hAeq : A = X.carrier := Classical.byContradiction hnpr
    subst hAeq
    exact ⟨th37 hd (fun _ hx => hx), fun D hDX _ hXD => subset_antisymm hXD hDX⟩

/-- Mizar TEX_2:44 (Th44): in an anti-discrete TopSpace X, a non-empty A ⊆ X is
    maximal_discrete iff A is trivial. -/
theorem th44 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (had : TDLAT_3.isAntiDiscrete X)
    {A : TarskiSet.{u}} (hAX : A ⊆ X.carrier) (hne : ¬ XBOOLE_0.isEmpty A) :
    isMaximalDiscreteSubset X A ↔ ZFMISC_1.isTrivial A := by
  constructor
  · intro hmax
    exact (th38 hX had hAX hne).mp hmax.1
  · intro htr
    refine ⟨(th38 hX had hAX hne).mpr htr, fun D hDX hDd hAD => ?_⟩
    have hDne : ¬ XBOOLE_0.isEmpty D := fun he => hne fun ⟨a, ha⟩ => he ⟨a, hAD a ha⟩
    have hDtr : ZFMISC_1.isTrivial D := (th38 hX had hDX hDne).mp hDd
    exact th1 hne ⟨hDne, hDtr⟩ hAD

/-- Mizar TEX_2:def 6: IT is a maximal_discrete subspace of Y. -/
def isMaximalDiscreteSubSpace (Y IT : TopStruct.{u}) : Prop :=
  ∀ A, A ⊆ Y.carrier → A = IT.carrier → isMaximalDiscreteSubset Y A

/-- Mizar TEX_2:45 (Th45): for a subspace Y0 of Y with carrier A, A is maximal_discrete
    iff Y0 is maximal_discrete. -/
theorem th45 {Y Y0 : TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace Y0 Y) {A : TarskiSet.{u}}
    (hA : A = Y0.carrier) :
    isMaximalDiscreteSubset Y A ↔ isMaximalDiscreteSubSpace Y Y0 := by
  constructor
  · intro hmax B _ hB
    rw [hB, ← hA]; exact hmax
  · intro hmax
    exact hmax A (hA ▸ hsub.1) hA

/-- Registration: maximal_discrete subspace of Y is discrete. -/
theorem maximalDiscrete_subSpace_isDiscrete {Y Y0 : TopStruct.{u}}
    (hsub : PRE_TOPC.isSubSpace Y0 Y) (hmax : isMaximalDiscreteSubSpace Y Y0) :
    TDLAT_3.isDiscrete Y0 :=
  (th20 hsub rfl).mp ((th45 hsub rfl).mpr hmax).1

/-- Mizar TEX_2:46: characterization of maximal_discrete non-empty subspace X0 of X. -/
theorem th46 {X X0 : TopStruct.{u}} (hsub0 : PRE_TOPC.isSubSpace X0 X)
    (hne0 : ¬ XBOOLE_0.isEmpty X0.carrier) :
    isMaximalDiscreteSubSpace X X0 ↔
      TDLAT_3.isDiscrete X0 ∧
      ∀ Y0 : TopStruct.{u}, PRE_TOPC.isSubSpace Y0 X → ¬ XBOOLE_0.isEmpty Y0.carrier →
        TDLAT_3.isDiscrete Y0 → PRE_TOPC.isSubSpace X0 Y0 → X0 = Y0 := by
  constructor
  · intro hmax
    have hAmax : isMaximalDiscreteSubset X X0.carrier := (th45 hsub0 rfl).mpr hmax
    refine ⟨(th20 hsub0 rfl).mp hAmax.1, fun Y0 hsubY _ hdY hX0Y0 => ?_⟩
    have hYd : isDiscreteSubset X Y0.carrier := (th20 hsubY rfl).mpr hdY
    have hcar : X0.carrier = Y0.carrier := hAmax.2 Y0.carrier hsubY.1 hYd hX0Y0.1
    exact th11 hX0Y0 (th10 hX0Y0 hcar)
  · rintro ⟨hd0, hmaxSub⟩
    rw [← th45 hsub0 rfl]
    refine ⟨(th20 hsub0 rfl).mpr hd0, fun D hDX hDd hX0D => ?_⟩
    have hDne : ¬ XBOOLE_0.isEmpty D := fun he => hne0 fun ⟨x, hx⟩ => he ⟨x, hX0D x hx⟩
    rcases th28 hDX hDne hDd with ⟨Y0, hsubY, hneY, hdY, hDeq⟩
    have hX0Y0 : PRE_TOPC.isSubSpace X0 Y0 := (TSEP_1.th4 hsub0 hsubY).mp (hDeq ▸ hX0D)
    have heq := hmaxSub Y0 hsubY hneY hdY hX0Y0
    rw [hDeq, ← heq]

/-- Mizar TEX_2:47 (Th47): every non-empty maximal_discrete subset A0 of X is the carrier
    of a strict non-empty maximal_discrete subspace X0 of X. -/
theorem th47 {X : TopStruct.{u}} {A0 : TarskiSet.{u}} (hA0X : A0 ⊆ X.carrier)
    (hne : ¬ XBOOLE_0.isEmpty A0) (hmax : isMaximalDiscreteSubset X A0) :
    ∃ X0 : TopStruct.{u}, PRE_TOPC.isSubSpace X0 X ∧ ¬ XBOOLE_0.isEmpty X0.carrier ∧
      isMaximalDiscreteSubSpace X X0 ∧ A0 = X0.carrier := by
  refine ⟨PRE_TOPC.restrictTop X A0, PRE_TOPC.restrictTop_isSubSpace hA0X, ?_, ?_, ?_⟩
  · rw [PRE_TOPC.restrictTop_carrier]; exact hne
  · exact (th45 (PRE_TOPC.restrictTop_isSubSpace hA0X) (PRE_TOPC.restrictTop_carrier X A0).symm).mp hmax
  · exact (PRE_TOPC.restrictTop_carrier X A0).symm

/-- Registration: in a discrete TopSpace X, a subspace X0 is maximal_discrete iff non-proper. -/
theorem discrete_maximalDiscrete_iff_nonproper {X X0 : TopStruct.{u}}
    (hd : TDLAT_3.isDiscrete X) (hsub : PRE_TOPC.isSubSpace X0 X) :
    isMaximalDiscreteSubSpace X X0 ↔ ¬ isProperSubSpace X X0 := by
  rw [← th45 hsub rfl, th43 hd hsub.1, th8 hsub rfl]

/-- Registration: in an anti-discrete TopSpace X, a non-empty subspace X0 is
    maximal_discrete iff trivial. -/
theorem antiDiscrete_maximalDiscrete_iff_trivial {X X0 : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (had : TDLAT_3.isAntiDiscrete X)
    (hsub : PRE_TOPC.isSubSpace X0 X) (hne : ¬ XBOOLE_0.isEmpty X0.carrier) :
    isMaximalDiscreteSubSpace X X0 ↔ TEX_1.isTrivial X0 := by
  rw [← th45 hsub rfl, th44 hX had hsub.1 hne]; rfl

/-- Mizar TEX_2 scheme ExChoiceFCol: choice function on a subset family F of X. -/
theorem sch_ExChoiceFCol {X : TopStruct.{u}} {F : TarskiSet.{u}}
    {P : TarskiSet.{u} → TarskiSet.{u} → Prop}
    (_hF : F ⊆ ZFMISC_1.bool X.carrier)
    (hEx : ∀ S, S ∈ F → ∃ x, x ∈ X.carrier ∧ P S x) :
    ∃ f, FUNCT_2.isFunctionOf f F X.carrier ∧ ∀ S, S ∈ F → P S (FUNCT_1.apply f S) := by
  classical
  let choose : TarskiSet.{u} → TarskiSet.{u} := fun S =>
    if h : S ∈ F then Classical.choose (hEx S h) else ∅
  have hval : ∀ S, S ∈ F → choose S ∈ X.carrier := by
    intro S hS
    change (if h : S ∈ F then Classical.choose (hEx S h) else ∅) ∈ X.carrier
    rw [dite_eq_left hS]
    exact (Classical.choose_spec (hEx S hS)).1
  let f := WAYBEL_2.mkFunc F X.carrier choose
  have hf : FUNCT_2.isFunctionOf f F X.carrier := WAYBEL_2.mkFunc_isFunctionOf hval
  refine ⟨f, hf, fun S hS => ?_⟩
  rw [WAYBEL_2.mkFunc_apply hval hS]
  change P S (if h : S ∈ F then Classical.choose (hEx S h) else ∅)
  rw [dite_eq_left hS]
  exact (Classical.choose_spec (hEx S hS)).2

/-! ## Section 5: Maximal discrete subspaces of almost discrete spaces (Th48–Th61) -/

/-- Helper: the family `{ Cl {a} | a ∈ A }` in `X`. -/
noncomputable def clSingletonsFamily (X : TopStruct.{u}) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool X.carrier)
    (fun S => ∃ a, a ∈ A ∧ S = PRE_TOPC.Cl X (TARSKI.singleton a))

/-- Mizar TEX_2:48 (Th48): in an almost_discrete TopSpace X,
    Cl A = union { Cl {a} | a ∈ A }. -/
theorem th48 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (had : TDLAT_3.isAlmostDiscrete X) {A : TarskiSet.{u}} (hAX : A ⊆ X.carrier) :
    PRE_TOPC.Cl X A = TARSKI.union (clSingletonsFamily X A) := by
  have hFbool : clSingletonsFamily X A ⊆ ZFMISC_1.bool X.carrier :=
    fun S hS => ((AXIOMS.sep_iff _ _ S).mp hS).1
  have hFopen : clSingletonsFamily X A ⊆ X.topology := by
    intro S hS
    rcases ((AXIOMS.sep_iff _ _ S).mp hS).2 with ⟨a, _, rfl⟩
    have hClCl : PRE_TOPC.isClosed X (PRE_TOPC.Cl X (TARSKI.singleton a)) :=
      (PRE_TOPC.th22 Cl_sub).2 hX PRE_TOPC.Cl_idempotent
    exact TDLAT_3.th22.mp had _ Cl_sub hClCl
  have hunOpen : PRE_TOPC.isOpen X (TARSKI.union (clSingletonsFamily X A)) :=
    hX.2.1 _ hFbool hFopen
  have hunSub : TARSKI.union (clSingletonsFamily X A) ⊆ X.carrier :=
    (ZFMISC_1.def1 X.carrier _).mp (X.topology_family _ hunOpen)
  have hunClosed : PRE_TOPC.isClosed X (TARSKI.union (clSingletonsFamily X A)) :=
    TDLAT_3.th21.mp had _ hunSub hunOpen
  apply subset_antisymm
  · have hAsub : A ⊆ TARSKI.union (clSingletonsFamily X A) := by
      intro a haA
      rw [TARSKI.def4]
      refine ⟨PRE_TOPC.Cl X (TARSKI.singleton a),
        PRE_TOPC.th18 (singleton_sub_iff.mpr (hAX a haA)) a (mem_singleton_iff.mpr rfl), ?_⟩
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 X.carrier _).mpr Cl_sub, a, haA, rfl⟩
    have hmono := PRE_TOPC.th19 (T := X) hAsub
    rw [(PRE_TOPC.th22 hunSub).1 hunClosed] at hmono
    exact hmono
  · intro x hx
    rcases (TARSKI.def4 _ x).mp hx with ⟨S, hxS, hSF⟩
    rcases ((AXIOMS.sep_iff _ _ S).mp hSF).2 with ⟨a, haA, rfl⟩
    exact PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr haA) x hxS

/-- Mizar TEX_2:49 (Th49): in an almost_discrete TopSpace X,
    a ∈ Cl {b} → Cl {a} = Cl {b}. -/
theorem th49 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (had : TDLAT_3.isAlmostDiscrete X) {a b : TarskiSet.{u}}
    (ha : a ∈ X.carrier) (hb : b ∈ X.carrier)
    (hab : a ∈ PRE_TOPC.Cl X (TARSKI.singleton b)) :
    PRE_TOPC.Cl X (TARSKI.singleton a) = PRE_TOPC.Cl X (TARSKI.singleton b) := by
  have hsub1 : PRE_TOPC.Cl X (TARSKI.singleton a) ⊆ PRE_TOPC.Cl X (TARSKI.singleton b) := by
    have h1 := PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr hab)
    rw [PRE_TOPC.Cl_idempotent] at h1
    exact h1
  have hba : b ∈ PRE_TOPC.Cl X (TARSKI.singleton a) := by
    exact Classical.byContradiction fun hnb => by
      have hClaClosed : PRE_TOPC.isClosed X (PRE_TOPC.Cl X (TARSKI.singleton a)) :=
        (PRE_TOPC.th22 Cl_sub).2 hX PRE_TOPC.Cl_idempotent
      have hClaOpen : PRE_TOPC.isOpen X (PRE_TOPC.Cl X (TARSKI.singleton a)) :=
        TDLAT_3.th22.mp had _ Cl_sub hClaClosed
      have hCompSub : X.carrier \ PRE_TOPC.Cl X (TARSKI.singleton a) ⊆ X.carrier :=
        fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
      have hCompClosed : PRE_TOPC.isClosed X (X.carrier \ PRE_TOPC.Cl X (TARSKI.singleton a)) := by
        unfold PRE_TOPC.isClosed PRE_TOPC.compl STRUCT_0.wholeSubset
        have hcc : X.carrier \ (X.carrier \ PRE_TOPC.Cl X (TARSKI.singleton a)) =
            PRE_TOPC.Cl X (TARSKI.singleton a) := by
          apply TARSKI.extensionality; intro z
          simp only [XBOOLE_0.def5]
          exact ⟨fun ⟨hzX, hno⟩ => Classical.byContradiction fun h => hno ⟨hzX, h⟩,
            fun hz => ⟨Cl_sub z hz, fun h => h.2 hz⟩⟩
        change PRE_TOPC.isOpen X (X.carrier \ (X.carrier \ PRE_TOPC.Cl X (TARSKI.singleton a)))
        rw [hcc]; exact hClaOpen
      have hbComp : TARSKI.singleton b ⊆ X.carrier \ PRE_TOPC.Cl X (TARSKI.singleton a) :=
        singleton_sub_iff.mpr ((XBOOLE_0.def5 _ _ b).mpr ⟨hb, hnb⟩)
      have hClbSub := PRE_TOPC.th19 (T := X) hbComp
      rw [(PRE_TOPC.th22 hCompSub).1 hCompClosed] at hClbSub
      have haInCla : a ∈ PRE_TOPC.Cl X (TARSKI.singleton a) :=
        PRE_TOPC.th18 (singleton_sub_iff.mpr ha) a (mem_singleton_iff.mpr rfl)
      exact ((XBOOLE_0.def5 _ _ a).mp (hClbSub a hab)).2 haInCla
  have hsub2 : PRE_TOPC.Cl X (TARSKI.singleton b) ⊆ PRE_TOPC.Cl X (TARSKI.singleton a) := by
    have h2 := PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr hba)
    rw [PRE_TOPC.Cl_idempotent] at h2
    exact h2
  exact subset_antisymm hsub1 hsub2

/-- Mizar TEX_2:50 (Th50): in an almost_discrete TopSpace X,
    Cl {a} misses Cl {b} or Cl {a} = Cl {b}. -/
theorem th50 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (had : TDLAT_3.isAlmostDiscrete X) {a b : TarskiSet.{u}}
    (ha : a ∈ X.carrier) (hb : b ∈ X.carrier) :
    XBOOLE_0.misses (PRE_TOPC.Cl X (TARSKI.singleton a)) (PRE_TOPC.Cl X (TARSKI.singleton b)) ∨
    PRE_TOPC.Cl X (TARSKI.singleton a) = PRE_TOPC.Cl X (TARSKI.singleton b) := by
  by_cases h : XBOOLE_0.misses (PRE_TOPC.Cl X (TARSKI.singleton a)) (PRE_TOPC.Cl X (TARSKI.singleton b))
  · exact Or.inl h
  · right
    have hne : ∃ c, c ∈ PRE_TOPC.Cl X (TARSKI.singleton a) ∩ PRE_TOPC.Cl X (TARSKI.singleton b) := by
      exact Classical.byContradiction fun hno => h (TARSKI.extensionality fun z =>
        ⟨fun hz => False.elim (hno ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
    rcases hne with ⟨c, hc⟩
    rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨hca, hcb⟩
    have hcX : c ∈ X.carrier := Cl_sub c hca
    rw [← th49 hX had hcX ha hca, th49 hX had hcX hb hcb]

/-- Mizar TEX_2:51 (Th51): in an almost_discrete TopSpace X, if every x ∈ A is isolated in A
    by a closed set, then A is discrete. -/
theorem th51 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (had : TDLAT_3.isAlmostDiscrete X) {A : TarskiSet.{u}}
    (hiso : ∀ x, x ∈ A → ∃ F, F ⊆ X.carrier ∧ PRE_TOPC.isClosed X F ∧ A ∩ F = TARSKI.singleton x) :
    isDiscreteSubset X A := by
  apply th31 hX
  intro x hxA
  rcases hiso x hxA with ⟨F, hFX, hFcl, hAF⟩
  exact ⟨F, hFX, TDLAT_3.th22.mp had F hFX hFcl, hAF⟩

/-- Mizar TEX_2:52 (Th52): in an almost_discrete TopSpace X, if A ∩ Cl {x} = {x} for all x ∈ A,
    then A is discrete. -/
theorem th52 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (had : TDLAT_3.isAlmostDiscrete X) {A : TarskiSet.{u}}
    (h : ∀ x, x ∈ A → A ∩ PRE_TOPC.Cl X (TARSKI.singleton x) = TARSKI.singleton x) :
    isDiscreteSubset X A := by
  apply th51 hX had
  intro x hxA
  exact ⟨PRE_TOPC.Cl X (TARSKI.singleton x), Cl_sub,
    (PRE_TOPC.th22 Cl_sub).2 hX PRE_TOPC.Cl_idempotent, h x hxA⟩

/-- Mizar TEX_2:53: in an almost_discrete TopSpace X, A ⊆ X is discrete iff distinct points
    of A have disjoint singleton closures. -/
theorem th53 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (had : TDLAT_3.isAlmostDiscrete X) {A : TarskiSet.{u}} (hAX : A ⊆ X.carrier) :
    isDiscreteSubset X A ↔
      ∀ a b, a ∈ A → b ∈ A → a ≠ b →
        XBOOLE_0.misses (PRE_TOPC.Cl X (TARSKI.singleton a)) (PRE_TOPC.Cl X (TARSKI.singleton b)) := by
  constructor
  · intro hd a b haA hbA hab
    rcases th50 hX had (hAX a haA) (hAX b hbA) with hmiss | heq
    · exact hmiss
    · exfalso
      have hbCla : b ∈ PRE_TOPC.Cl X (TARSKI.singleton a) :=
        heq.symm ▸ PRE_TOPC.th18 (singleton_sub_iff.mpr (hAX b hbA)) b (mem_singleton_iff.mpr rfl)
      have hbIn : b ∈ A ∩ PRE_TOPC.Cl X (TARSKI.singleton a) :=
        (XBOOLE_0.def4 _ _ b).mpr ⟨hbA, hbCla⟩
      rw [th36 hX hAX hd haA, mem_singleton_iff] at hbIn
      exact hab hbIn.symm
  · intro hdisj
    apply th52 hX had
    intro x hxA
    apply TARSKI.extensionality; intro y
    simp only [XBOOLE_0.def4, mem_singleton_iff]
    constructor
    · rintro ⟨hyA, hyClx⟩
      exact Classical.byContradiction fun hyx => by
        have hmiss := hdisj y x hyA hxA hyx
        have hyCly : y ∈ PRE_TOPC.Cl X (TARSKI.singleton y) :=
          PRE_TOPC.th18 (singleton_sub_iff.mpr (hAX y hyA)) y (mem_singleton_iff.mpr rfl)
        have hboth : y ∈ PRE_TOPC.Cl X (TARSKI.singleton y) ∩ PRE_TOPC.Cl X (TARSKI.singleton x) :=
          (XBOOLE_0.def4 _ _ y).mpr ⟨hyCly, hyClx⟩
        exact not_mem_empty y (hmiss ▸ hboth)
    · intro hyx; rw [hyx]
      exact ⟨hxA, PRE_TOPC.th18 (singleton_sub_iff.mpr (hAX x hxA)) x (mem_singleton_iff.mpr rfl)⟩

/-- Mizar TEX_2:54 (Th54): in an almost_discrete TopSpace X, A ⊆ X is discrete iff
    ∀ x ∈ Cl A, ∃ a ∈ A, A ∩ Cl {x} = {a}. -/
theorem th54 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (had : TDLAT_3.isAlmostDiscrete X) {A : TarskiSet.{u}} (hAX : A ⊆ X.carrier) :
    isDiscreteSubset X A ↔
      ∀ x, x ∈ PRE_TOPC.Cl X A → ∃ a, a ∈ A ∧ A ∩ PRE_TOPC.Cl X (TARSKI.singleton x) = TARSKI.singleton a := by
  constructor
  · intro hd x hxClA
    rw [th48 hX had hAX, TARSKI.def4] at hxClA
    rcases hxClA with ⟨S, hxS, hSF⟩
    rcases ((AXIOMS.sep_iff _ _ S).mp hSF).2 with ⟨a, haA, rfl⟩
    have hxX : x ∈ X.carrier := Cl_sub x hxS
    refine ⟨a, haA, ?_⟩
    rw [th49 hX had hxX (hAX a haA) hxS]
    exact th36 hX hAX hd haA
  · intro h
    apply th52 hX had
    intro x hxA
    have hxClA : x ∈ PRE_TOPC.Cl X A := PRE_TOPC.th18 hAX x hxA
    rcases h x hxClA with ⟨a, _, haEq⟩
    have hxIn : x ∈ A ∩ PRE_TOPC.Cl X (TARSKI.singleton x) :=
      (XBOOLE_0.def4 _ _ x).mpr ⟨hxA,
        PRE_TOPC.th18 (singleton_sub_iff.mpr (hAX x hxA)) x (mem_singleton_iff.mpr rfl)⟩
    rw [haEq, mem_singleton_iff] at hxIn
    rw [haEq, hxIn]

/-- Mizar TEX_2:55: in an almost_discrete TopSpace X, an open or closed maximal_discrete
    subset A ⊆ X is not proper (i.e. A = X.carrier). -/
theorem th55 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (had : TDLAT_3.isAlmostDiscrete X) {A : TarskiSet.{u}} (hAX : A ⊆ X.carrier)
    (hocl : PRE_TOPC.isOpen X A ∨ PRE_TOPC.isClosed X A)
    (hmax : isMaximalDiscreteSubset X A) : ¬ SUBSET_1.isProper A X.carrier := by
  have hAop : PRE_TOPC.isOpen X A := hocl.elim id (TDLAT_3.th22.mp had A hAX)
  have hAcl : PRE_TOPC.isClosed X A := TDLAT_3.th21.mp had A hAX hAop
  have hdense : TOPS_1.isDense X A := th41 hX hAX hAop hmax
  intro hpr
  apply hpr
  rw [← (PRE_TOPC.th22 hAX).1 hAcl, hdense]

/-- Mizar TEX_2:56 (Th56): in an almost_discrete TopSpace X, every maximal_discrete
    subset A ⊆ X is dense. -/
theorem th56 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (had : TDLAT_3.isAlmostDiscrete X) {A : TarskiSet.{u}} (hAX : A ⊆ X.carrier)
    (hmax : isMaximalDiscreteSubset X A) : TOPS_1.isDense X A := by
  unfold TOPS_1.isDense
  apply subset_antisymm Cl_sub
  intro x hxX
  exact Classical.byContradiction fun hnxCl => by
    have hDsub : A ∪ TARSKI.singleton x ⊆ X.carrier := fun z hz => by
      rcases (XBOOLE_0.def3 _ _ z).mp hz with h | h
      · exact hAX z h
      · exact (mem_singleton_iff.mp h) ▸ hxX
    have hDdisc : isDiscreteSubset X (A ∪ TARSKI.singleton x) := by
      rw [th53 hX had hDsub]
      intro a b ha hb hab
      rcases (XBOOLE_0.def3 _ _ a).mp ha with haA | hax
      · rcases (XBOOLE_0.def3 _ _ b).mp hb with hbA | hbx
        · exact (th53 hX had hAX).mp hmax.1 a b haA hbA hab
        · rw [mem_singleton_iff.mp hbx]
          rcases th50 hX had (hAX a haA) hxX with hmiss | heq
          · exact hmiss
          · exfalso
            have hxCla : x ∈ PRE_TOPC.Cl X (TARSKI.singleton a) :=
              heq ▸ PRE_TOPC.th18 (singleton_sub_iff.mpr hxX) x (mem_singleton_iff.mpr rfl)
            exact hnxCl (PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr haA) x hxCla)
      · have haeq : a = x := mem_singleton_iff.mp hax
        rcases (XBOOLE_0.def3 _ _ b).mp hb with hbA | hbx
        · rw [haeq]
          rcases th50 hX had hxX (hAX b hbA) with hmiss | heq
          · exact hmiss
          · exfalso
            have hxClb : x ∈ PRE_TOPC.Cl X (TARSKI.singleton b) :=
              heq.symm ▸ PRE_TOPC.th18 (singleton_sub_iff.mpr hxX) x (mem_singleton_iff.mpr rfl)
            exact hnxCl (PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr hbA) x hxClb)
        · exact False.elim (hab (by rw [haeq, mem_singleton_iff.mp hbx]))
    have heq := hmax.2 (A ∪ TARSKI.singleton x) hDsub hDdisc
      (fun z hz => (XBOOLE_0.def3 _ _ z).mpr (Or.inl hz))
    have hxA : x ∈ A := heq.symm ▸ (XBOOLE_0.def3 _ _ x).mpr (Or.inr (mem_singleton_iff.mpr rfl))
    exact hnxCl (PRE_TOPC.th18 hAX x hxA)

/-- Mizar TEX_2:57 (Th57): in an almost_discrete TopSpace X, if A is maximal_discrete,
    then union { Cl {a} | a ∈ A } = X.carrier. -/
theorem th57 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (had : TDLAT_3.isAlmostDiscrete X) {A : TarskiSet.{u}} (hAX : A ⊆ X.carrier)
    (hmax : isMaximalDiscreteSubset X A) :
    TARSKI.union (clSingletonsFamily X A) = X.carrier := by
  rw [← th48 hX had hAX]
  exact th56 hX had hAX hmax

/-- Mizar TEX_2:58 (Th58): in an almost_discrete TopSpace X, A ⊆ X is maximal_discrete iff
    ∀ x ∈ X, ∃ a ∈ A, A ∩ Cl {x} = {a}. -/
theorem th58 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (had : TDLAT_3.isAlmostDiscrete X) {A : TarskiSet.{u}} (hAX : A ⊆ X.carrier) :
    isMaximalDiscreteSubset X A ↔
      ∀ x, x ∈ X.carrier → ∃ a, a ∈ A ∧ A ∩ PRE_TOPC.Cl X (TARSKI.singleton x) = TARSKI.singleton a := by
  constructor
  · intro hmax x hxX
    have hdense : PRE_TOPC.Cl X A = X.carrier := th56 hX had hAX hmax
    exact (th54 hX had hAX).mp hmax.1 x (hdense.symm ▸ hxX)
  · intro h
    have hdense : TOPS_1.isDense X A := by
      unfold TOPS_1.isDense
      apply subset_antisymm Cl_sub
      intro x hxX
      rcases h x hxX with ⟨a, haA, haEq⟩
      have haClx : a ∈ PRE_TOPC.Cl X (TARSKI.singleton x) :=
        ((XBOOLE_0.def4 _ _ a).mp (haEq.symm ▸ mem_singleton_iff.mpr rfl)).2
      have heq := th49 hX had (hAX a haA) hxX haClx
      have hxCla : x ∈ PRE_TOPC.Cl X (TARSKI.singleton a) :=
        heq.symm ▸ PRE_TOPC.th18 (singleton_sub_iff.mpr hxX) x (mem_singleton_iff.mpr rfl)
      exact PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr haA) x hxCla
    have hd : isDiscreteSubset X A :=
      (th54 hX had hAX).mpr fun x hxClA => h x (Cl_sub x hxClA)
    exact th42 hAX hdense hd

/-- Mizar TEX_2:59 (Th59): in an almost_discrete TopSpace X, every discrete subset A ⊆ X
    extends to a maximal_discrete subset M ⊆ X. -/
theorem th59 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (had : TDLAT_3.isAlmostDiscrete X) {A : TarskiSet.{u}} (hAX : A ⊆ X.carrier)
    (hd : isDiscreteSubset X A) :
    ∃ M, M ⊆ X.carrier ∧ A ⊆ M ∧ isMaximalDiscreteSubset X M := by
  -- Let F be the family of Cl {x} for x ∈ X  Cl A, and choose one representative per block
  let F := AXIOMS.sep (ZFMISC_1.bool X.carrier)
    (fun S => ∃ x, x ∈ X.carrier \ PRE_TOPC.Cl X A ∧ S = PRE_TOPC.Cl X (TARSKI.singleton x))
  have hFbool : F ⊆ ZFMISC_1.bool X.carrier := fun S hS => ((AXIOMS.sep_iff _ _ S).mp hS).1
  have hEx : ∀ S, S ∈ F → ∃ y, y ∈ X.carrier ∧ y ∈ S := by
    intro S hS
    rcases ((AXIOMS.sep_iff _ _ S).mp hS).2 with ⟨x, hxDiff, rfl⟩
    have hxX : x ∈ X.carrier := ((XBOOLE_0.def5 _ _ x).mp hxDiff).1
    exact ⟨x, hxX, PRE_TOPC.th18 (singleton_sub_iff.mpr hxX) x (mem_singleton_iff.mpr rfl)⟩
  rcases sch_ExChoiceFCol hFbool hEx with ⟨f, hf, hchoice⟩
  let B := RELAT_1.rng f
  have hBX : B ⊆ X.carrier := (rng_sub_of_funcOf hf)
  let M := A ∪ B
  have hMX : M ⊆ X.carrier := fun z hz => by
    rcases (XBOOLE_0.def3 _ _ z).mp hz with h | h
    · exact hAX z h
    · exact hBX z h
  -- Helper: every b ∈ B has b ∉ Cl A, and if b = f(S) then Cl {b} = S
  have hBprop : ∀ b, b ∈ B → ∃ S, S ∈ F ∧ b = FUNCT_1.apply f S ∧ PRE_TOPC.Cl X (TARSKI.singleton b) = S := by
    intro b hbB
    rcases (RELAT_1.rng_iff f b).mp hbB with ⟨S, hpair⟩
    have hSdom : S ∈ RELAT_1.dom f := (RELAT_1.dom_iff f S).mpr ⟨b, hpair⟩
    have hSF : S ∈ F := by
      have hdomsub : RELAT_1.dom f ⊆ F := (dom_sub_of_funcOf hf)
      exact hdomsub S hSdom
    have hbEq : b = FUNCT_1.apply f S := apply_of_pair hf.1.1.2 hpair
    have hbS : b ∈ S := hbEq ▸ hchoice S hSF
    rcases ((AXIOMS.sep_iff _ _ S).mp hSF).2 with ⟨x, hxDiff, hSeq⟩
    have hxX : x ∈ X.carrier := ((XBOOLE_0.def5 _ _ x).mp hxDiff).1
    have hClb : PRE_TOPC.Cl X (TARSKI.singleton b) = S := by
      rw [hSeq]; exact th49 hX had (hBX b hbB) hxX (hSeq ▸ hbS)
    exact ⟨S, hSF, hbEq, hClb⟩
  have hBnotClA : ∀ b, b ∈ B → b ∉ PRE_TOPC.Cl X A := by
    intro b hbB hbClA
    rcases hBprop b hbB with ⟨S, hSF, _, hClb⟩
    rcases ((AXIOMS.sep_iff _ _ S).mp hSF).2 with ⟨x, hxDiff, hSeq⟩
    have hxX : x ∈ X.carrier := ((XBOOLE_0.def5 _ _ x).mp hxDiff).1
    have hnxClA : x ∉ PRE_TOPC.Cl X A := ((XBOOLE_0.def5 _ _ x).mp hxDiff).2
    have hClxSub : PRE_TOPC.Cl X (TARSKI.singleton b) ⊆ PRE_TOPC.Cl X A := by
      have h1 := PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr hbClA)
      rw [PRE_TOPC.Cl_idempotent] at h1; exact h1
    have hxInS : x ∈ S := hSeq.symm ▸ PRE_TOPC.th18 (singleton_sub_iff.mpr hxX) x (mem_singleton_iff.mpr rfl)
    exact hnxClA (hClxSub x (hClb.symm ▸ hxInS))
  have hMdisc : isDiscreteSubset X M := by
    rw [th53 hX had hMX]
    intro a b haM hbM hab
    rcases (XBOOLE_0.def3 _ _ a).mp haM with haA | haB
    · rcases (XBOOLE_0.def3 _ _ b).mp hbM with hbA | hbB
      · exact (th53 hX had hAX).mp hd a b haA hbA hab
      · rcases th50 hX had (hAX a haA) (hBX b hbB) with hmiss | heq
        · exact hmiss
        · exfalso
          have hbCla : b ∈ PRE_TOPC.Cl X (TARSKI.singleton a) :=
            heq.symm ▸ PRE_TOPC.th18 (singleton_sub_iff.mpr (hBX b hbB)) b (mem_singleton_iff.mpr rfl)
          exact hBnotClA b hbB (PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr haA) b hbCla)
    · rcases (XBOOLE_0.def3 _ _ b).mp hbM with hbA | hbB
      · rcases th50 hX had (hBX a haB) (hAX b hbA) with hmiss | heq
        · exact hmiss
        · exfalso
          have haClb : a ∈ PRE_TOPC.Cl X (TARSKI.singleton b) :=
            heq ▸ PRE_TOPC.th18 (singleton_sub_iff.mpr (hBX a haB)) a (mem_singleton_iff.mpr rfl)
          exact hBnotClA a haB (PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr hbA) a haClb)
      · rcases th50 hX had (hBX a haB) (hBX b hbB) with hmiss | heq
        · exact hmiss
        · exfalso
          rcases hBprop a haB with ⟨Sa, _, haEq, hCla⟩
          rcases hBprop b hbB with ⟨Sb, _, hbEq, hClb⟩
          have hSeq : Sa = Sb := by rw [← hCla, heq, hClb]
          exact hab (by rw [haEq, hbEq, hSeq])
  have hMdense : TOPS_1.isDense X M := by
    unfold TOPS_1.isDense
    apply subset_antisymm Cl_sub
    intro x hxX
    by_cases hxClA : x ∈ PRE_TOPC.Cl X A
    · exact PRE_TOPC.th19 (T := X) (fun z hz => (XBOOLE_0.def3 _ _ z).mpr (Or.inl hz)) x hxClA
    · have hSF : PRE_TOPC.Cl X (TARSKI.singleton x) ∈ F :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 X.carrier _).mpr Cl_sub,
          x, (XBOOLE_0.def5 _ _ x).mpr ⟨hxX, hxClA⟩, rfl⟩
      have hdomF : RELAT_1.dom f = F := by
        have hXne : X.carrier ≠ (∅ : TarskiSet.{u}) :=
          fun he => not_mem_empty x (he ▸ hxX)
        exact hf.2.1 hXne
      have hSdom : PRE_TOPC.Cl X (TARSKI.singleton x) ∈ RELAT_1.dom f := hdomF.symm ▸ hSF
      let b := FUNCT_1.apply f (PRE_TOPC.Cl X (TARSKI.singleton x))
      have hbB : b ∈ B :=
        (RELAT_1.rng_iff f b).mpr ⟨PRE_TOPC.Cl X (TARSKI.singleton x), pair_of_dom hf.1.1.2 hSdom⟩
      have hbM : b ∈ M := (XBOOLE_0.def3 _ _ b).mpr (Or.inr hbB)
      have hbClx : b ∈ PRE_TOPC.Cl X (TARSKI.singleton x) := hchoice _ hSF
      have heq := th49 hX had (hBX b hbB) hxX hbClx
      have hxClb : x ∈ PRE_TOPC.Cl X (TARSKI.singleton b) :=
        heq.symm ▸ PRE_TOPC.th18 (singleton_sub_iff.mpr hxX) x (mem_singleton_iff.mpr rfl)
      exact PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr hbM) x hxClb
  exact ⟨M, hMX, fun z hz => (XBOOLE_0.def3 _ _ z).mpr (Or.inl hz), th42 hMX hMdense hMdisc⟩

/-- Mizar TEX_2:60 (Th60): every almost_discrete TopSpace X has a maximal_discrete subset. -/
theorem th60 {X : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (had : TDLAT_3.isAlmostDiscrete X) :
    ∃ M, M ⊆ X.carrier ∧ isMaximalDiscreteSubset X M := by
  rcases th59 hX had (fun z hz => False.elim (not_mem_empty z hz)) (th29 hX) with ⟨M, hMX, _, hmax⟩
  exact ⟨M, hMX, hmax⟩

/-- Mizar TEX_2:61 (Th61): in an almost_discrete TopSpace X, every discrete non-empty
    subspace Y0 extends to a maximal_discrete strict non-empty subspace X0. -/
theorem th61 {X Y0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (had : TDLAT_3.isAlmostDiscrete X) (hsubY : PRE_TOPC.isSubSpace Y0 X)
    (hneY : ¬ XBOOLE_0.isEmpty Y0.carrier) (hdY : TDLAT_3.isDiscrete Y0) :
    ∃ X0 : TopStruct.{u}, PRE_TOPC.isSubSpace X0 X ∧ ¬ XBOOLE_0.isEmpty X0.carrier ∧
      PRE_TOPC.isSubSpace Y0 X0 ∧ isMaximalDiscreteSubSpace X X0 := by
  have hYd : isDiscreteSubset X Y0.carrier := (th20 hsubY rfl).mpr hdY
  rcases th59 hX had hsubY.1 hYd with ⟨M, hMX, hYM, hmax⟩
  have hMne : ¬ XBOOLE_0.isEmpty M := fun he => hneY fun ⟨y, hy⟩ => he ⟨y, hYM y hy⟩
  rcases th47 hMX hMne hmax with ⟨X0, hsub0, hne0, hmax0, hMeq⟩
  have hY0X0 : PRE_TOPC.isSubSpace Y0 X0 := (TSEP_1.th4 hsubY hsub0).mp (hMeq ▸ hYM)
  exact ⟨X0, hsub0, hne0, hY0X0, hmax0⟩

/-- Registration: in a non-discrete almost_discrete TopSpace X, every maximal_discrete
    subspace is proper. -/
theorem maximalDiscrete_proper_of_nonDiscrete {X X0 : TopStruct.{u}}
    (hnd : ¬ TDLAT_3.isDiscrete X) (hsub : PRE_TOPC.isSubSpace X0 X)
    (hmax : isMaximalDiscreteSubSpace X X0) : isProperSubSpace X X0 := by
  exact Classical.byContradiction fun hnpr => by
    have heq : X0 = X := th11 hsub hnpr
    have hd0 : TDLAT_3.isDiscrete X0 := maximalDiscrete_subSpace_isDiscrete hsub hmax
    exact hnd (heq ▸ hd0)

/-- Registration: in a non-anti-discrete almost_discrete TopSpace X, every maximal_discrete
    non-empty subspace is non-trivial. -/
theorem maximalDiscrete_nontrivial_of_nonAntiDiscrete {X X0 : TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (had : TDLAT_3.isAlmostDiscrete X)
    (hnad : ¬ TDLAT_3.isAntiDiscrete X) (hsub : PRE_TOPC.isSubSpace X0 X)
    (hne : ¬ XBOOLE_0.isEmpty X0.carrier) (hmax : isMaximalDiscreteSubSpace X X0) :
    ¬ TEX_1.isTrivial X0 := by
  intro htr0
  rcases ZFMISC_1.th131 hne htr0 with ⟨a, hcar⟩
  have haX : a ∈ X.carrier := hsub.1 a (hcar ▸ mem_singleton_iff.mpr rfl)
  have hdense : PRE_TOPC.Cl X (TARSKI.singleton a) = X.carrier := by
    have h := th56 hX had hsub.1 ((th45 hsub rfl).mpr hmax)
    rw [hcar] at h; exact h
  apply hnad
  rw [TDLAT_3.th18 hX]
  intro A hAX hAop
  by_cases hAe : A = (∅ : TarskiSet.{u})
  · exact Or.inl hAe
  · right
    have hAne : ∃ x, x ∈ A := Classical.byContradiction fun hno =>
      hAe (TARSKI.extensionality fun z =>
        ⟨fun hz => False.elim (hno ⟨z, hz⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
    rcases hAne with ⟨x, hxA⟩
    have hxCla : x ∈ PRE_TOPC.Cl X (TARSKI.singleton a) := hdense.symm ▸ hAX x hxA
    have hClxEq : PRE_TOPC.Cl X (TARSKI.singleton x) = X.carrier := by
      rw [th49 hX had (hAX x hxA) haX hxCla, hdense]
    have hAcl : PRE_TOPC.isClosed X A := TDLAT_3.th21.mp had A hAX hAop
    have hsubA := PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr hxA)
    rw [hClxEq, (PRE_TOPC.th22 hAX).1 hAcl] at hsubA
    exact subset_antisymm hAX hsubA

/-! ## Section 6: Continuous functions and retractions onto maximal discrete subspaces (Th62–Th73) -/

/-- Helper: preimage of any set under a function f : X → Y is a subset of X. -/
private theorem invimage_sub_dom {f X Y S : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) : RELAT_1.invimage f S ⊆ X := by
  intro x hx
  rcases invimage_iff.mp hx with ⟨y, hpair, _⟩
  exact (dom_sub_of_funcOf hf) x ((RELAT_1.dom_iff f x).mpr ⟨y, hpair⟩)

/-- Mizar TEX_2:62 (Th62): every function from a discrete TopSpace X to Y is continuous. -/
theorem th62 {X Y : TopStruct.{u}} (hd : TDLAT_3.isDiscrete X) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier) : PRE_TOPC.isContinuous X Y f := by
  intro P _ _
  exact TDLAT_3.th16.mp hd (RELAT_1.invimage f P) (invimage_sub_dom hf)

/-- Mizar TEX_2:63: if every function from X to every non-empty TopSpace Y is continuous,
    then X is discrete. -/
theorem th63 {X : TopStruct.{u}} (_hX : PRE_TOPC.isTopSpace X)
    (hXne : ¬ XBOOLE_0.isEmpty X.carrier)
    (hcont : ∀ Y : TopStruct.{u}, PRE_TOPC.isTopSpace Y → ¬ XBOOLE_0.isEmpty Y.carrier →
      ∀ f, FUNCT_2.isFunctionOf f X.carrier Y.carrier → PRE_TOPC.isContinuous X Y f) :
    TDLAT_3.isDiscrete X := by
  -- Use the discrete space Y = oneTopSp(X.carrier) and the identity function on X.carrier
  let Y : TopStruct.{u} := ⟨X.toOneSorted, ZFMISC_1.bool X.carrier, fun _ h => h⟩
  have hYd : TDLAT_3.isDiscrete Y := rfl
  have hYtop : PRE_TOPC.isTopSpace Y := TDLAT_3.discrete_isTopSpace hYd
  have hYne : ¬ XBOOLE_0.isEmpty Y.carrier := hXne
  let f := WAYBEL_2.mkFunc X.carrier Y.carrier (fun x => x)
  have hval : ∀ x, x ∈ X.carrier → x ∈ Y.carrier := fun _ hx => hx
  have hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier := WAYBEL_2.mkFunc_isFunctionOf hval
  have hfcont : PRE_TOPC.isContinuous X Y f := hcont Y hYtop hYne f hf
  rw [TDLAT_3.th16]
  intro A hAX
  have hAclY : PRE_TOPC.isClosed Y A := TDLAT_3.th16.mp hYd A hAX
  have hpre : RELAT_1.invimage f A = A := by
    apply TARSKI.extensionality; intro x
    rw [invimage_iff]
    constructor
    · rintro ⟨y, hpair, hyA⟩
      have hxdom : x ∈ RELAT_1.dom f := (RELAT_1.dom_iff f x).mpr ⟨y, hpair⟩
      have hxX : x ∈ X.carrier := (dom_sub_of_funcOf hf) x hxdom
      have hyEq : y = FUNCT_1.apply f x := apply_of_pair hf.1.1.2 hpair
      rw [WAYBEL_2.mkFunc_apply hval hxX] at hyEq
      exact hyEq ▸ hyA
    · intro hxA
      have hxX : x ∈ X.carrier := hAX x hxA
      have hdom : RELAT_1.dom f = X.carrier := hf.2.1 (fun he => not_mem_empty x (he ▸ hxX))
      have hxdom : x ∈ RELAT_1.dom f := hdom.symm ▸ hxX
      have hpair : TARSKI.pair x x ∈ f := by
        have hp := pair_of_dom hf.1.1.2 hxdom
        rwa [WAYBEL_2.mkFunc_apply hval hxX] at hp
      exact ⟨x, hpair, hxA⟩
  rw [← hpre]
  exact hfcont A hAX hAclY

/-- Mizar TEX_2:64: every function into an anti-discrete TopSpace Y is continuous. -/
theorem th64 {X Y : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (had : TDLAT_3.isAntiDiscrete Y) (hYne : ¬ XBOOLE_0.isEmpty Y.carrier)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier) :
    PRE_TOPC.isContinuous X Y f := by
  intro P hPY hPcl
  rcases (TDLAT_3.th19 hY).mp had P hPY hPcl with rfl | rfl
  · have hemp : RELAT_1.invimage f (∅ : TarskiSet.{u}) = ∅ := by
      apply TARSKI.extensionality; intro x
      rw [invimage_iff]
      exact ⟨fun ⟨_, _, hy⟩ => False.elim (not_mem_empty _ hy), fun hx => False.elim (not_mem_empty x hx)⟩
    rw [hemp]
    exact PRE_TOPC.emptySubset_isClosed hX
  · have hwhole : RELAT_1.invimage f Y.carrier = X.carrier := by
      have hYne' : Y.carrier ≠ (∅ : TarskiSet.{u}) :=
        fun he => hYne fun ⟨y, hy⟩ => not_mem_empty y (he ▸ hy)
      have hdom : RELAT_1.dom f = X.carrier := hf.2.1 hYne'
      apply TARSKI.extensionality; intro x
      rw [invimage_iff]
      constructor
      · rintro ⟨y, hpair, _⟩
        exact (dom_sub_of_funcOf hf) x ((RELAT_1.dom_iff f x).mpr ⟨y, hpair⟩)
      · intro hxX
        have hxdom : x ∈ RELAT_1.dom f := hdom.symm ▸ hxX
        rcases (RELAT_1.dom_iff f x).mp hxdom with ⟨y, hpair⟩
        exact ⟨y, hpair, (rng_sub_of_funcOf hf) y ((RELAT_1.rng_iff f y).mpr ⟨x, hpair⟩)⟩
    rw [hwhole]
    exact PRE_TOPC.wholeSubset_isClosed hX

/-- Mizar TEX_2:65: if every function from every non-empty TopSpace X to Y is continuous,
    then Y is anti-discrete. -/
theorem th65 {Y : TopStruct.{u}} (hY : PRE_TOPC.isTopSpace Y)
    (hYne : ¬ XBOOLE_0.isEmpty Y.carrier)
    (hcont : ∀ X : TopStruct.{u}, PRE_TOPC.isTopSpace X → ¬ XBOOLE_0.isEmpty X.carrier →
      ∀ f, FUNCT_2.isFunctionOf f X.carrier Y.carrier → PRE_TOPC.isContinuous X Y f) :
    TDLAT_3.isAntiDiscrete Y := by
  -- Use the anti-discrete space X = ADTS(Y.carrier) and the identity function
  let X : TopStruct.{u} := TEX_1.ADTS Y.carrier
  have hXad : TDLAT_3.isAntiDiscrete X := TEX_1.ADTS_antiDiscrete Y.carrier
  have hXtop : PRE_TOPC.isTopSpace X := TEX_1.ADTS_isTopSpace Y.carrier
  have hXne : ¬ XBOOLE_0.isEmpty X.carrier := hYne
  let f := WAYBEL_2.mkFunc X.carrier Y.carrier (fun y => y)
  have hval : ∀ y, y ∈ X.carrier → y ∈ Y.carrier := fun _ hy => hy
  have hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier := WAYBEL_2.mkFunc_isFunctionOf hval
  have hfcont : PRE_TOPC.isContinuous X Y f := hcont X hXtop hXne f hf
  rw [TDLAT_3.th19 hY]
  intro P hPY hPcl
  have hpre : RELAT_1.invimage f P = P := by
    apply TARSKI.extensionality; intro y
    rw [invimage_iff]
    constructor
    · rintro ⟨z, hpair, hzP⟩
      have hydom : y ∈ RELAT_1.dom f := (RELAT_1.dom_iff f y).mpr ⟨z, hpair⟩
      have hyX : y ∈ X.carrier := (dom_sub_of_funcOf hf) y hydom
      have hzEq : z = FUNCT_1.apply f y := apply_of_pair hf.1.1.2 hpair
      rw [WAYBEL_2.mkFunc_apply hval hyX] at hzEq
      exact hzEq ▸ hzP
    · intro hyP
      have hyX : y ∈ X.carrier := hPY y hyP
      have hdom : RELAT_1.dom f = X.carrier := hf.2.1 (fun he => not_mem_empty y (he ▸ hyX))
      have hydom : y ∈ RELAT_1.dom f := hdom.symm ▸ hyX
      have hpair : TARSKI.pair y y ∈ f := by
        have hp := pair_of_dom hf.1.1.2 hydom
        rwa [WAYBEL_2.mkFunc_apply hval hyX] at hp
      exact ⟨y, hpair, hyP⟩
  have hPclX : PRE_TOPC.isClosed X P := by
    rw [← hpre]; exact hfcont P hPY hPcl
  exact (TDLAT_3.th19 hXtop).mp hXad P hPY hPclX

/-- Mizar TEX_2:66 (Th66): for a discrete non-empty TopSpace X and non-empty subspace X0,
    there is a continuous retraction r : X → X0. -/
theorem th66 {X X0 : TopStruct.{u}} (hd : TDLAT_3.isDiscrete X)
    (_hsub : PRE_TOPC.isSubSpace X0 X) (hne0 : ¬ XBOOLE_0.isEmpty X0.carrier) :
    ∃ r, FUNCT_2.isFunctionOf r X.carrier X0.carrier ∧
      PRE_TOPC.isContinuous X X0 r ∧ BORSUK_1.isRetraction X0 r := by
  classical
  have hex0 : ∃ x0, x0 ∈ X0.carrier := Classical.byContradiction hne0
  rcases hex0 with ⟨x0, hx0⟩
  let fn : TarskiSet.{u} → TarskiSet.{u} := fun x => if x ∈ X0.carrier then x else x0
  have hval : ∀ x, x ∈ X.carrier → fn x ∈ X0.carrier := by
    intro x _
    change (if x ∈ X0.carrier then x else x0) ∈ X0.carrier
    by_cases h : x ∈ X0.carrier
    · rw [ite_eq_left h]; exact h
    · rw [ite_eq_right h]; exact hx0
  let r := WAYBEL_2.mkFunc X.carrier X0.carrier fn
  have hr : FUNCT_2.isFunctionOf r X.carrier X0.carrier := WAYBEL_2.mkFunc_isFunctionOf hval
  refine ⟨r, hr, th62 hd hr, fun w hw => ?_⟩
  rw [WAYBEL_2.mkFunc_apply hval (_hsub.1 w hw)]
  change (if w ∈ X0.carrier then w else x0) = w
  rw [ite_eq_left hw]

/-- Mizar TEX_2:67: every non-empty subspace X0 of a discrete TopSpace X is a retract of X. -/
theorem th67 {X X0 : TopStruct.{u}} (hd : TDLAT_3.isDiscrete X)
    (hsub : PRE_TOPC.isSubSpace X0 X) (hne0 : ¬ XBOOLE_0.isEmpty X0.carrier) :
    BORSUK_1.isRetractOf X0 X :=
  th66 hd hsub hne0

/-- Mizar TEX_2:68 (Th68): for an almost_discrete non-empty TopSpace X and maximal_discrete
    non-empty subspace X0, there is a continuous retraction r : X → X0. -/
theorem th68 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (had : TDLAT_3.isAlmostDiscrete X) (hsub : PRE_TOPC.isSubSpace X0 X)
    (hmax : isMaximalDiscreteSubSpace X X0) :
    ∃ r, FUNCT_2.isFunctionOf r X.carrier X0.carrier ∧
      PRE_TOPC.isContinuous X X0 r ∧ BORSUK_1.isRetraction X0 r := by
  classical
  have hAmax : isMaximalDiscreteSubset X X0.carrier := (th45 hsub rfl).mpr hmax
  have hchar := (th58 hX had hsub.1).mp hAmax
  let fn : TarskiSet.{u} → TarskiSet.{u} := fun x =>
    if h : x ∈ X.carrier then Classical.choose (hchar x h) else ∅
  have hval : ∀ x, x ∈ X.carrier → fn x ∈ X0.carrier := by
    intro x hx
    change (if h : x ∈ X.carrier then Classical.choose (hchar x h) else ∅) ∈ X0.carrier
    rw [dite_eq_left hx]
    exact (Classical.choose_spec (hchar x hx)).1
  have hspec : ∀ x (hx : x ∈ X.carrier),
      X0.carrier ∩ PRE_TOPC.Cl X (TARSKI.singleton x) = TARSKI.singleton (fn x) := by
    intro x hx
    change X0.carrier ∩ PRE_TOPC.Cl X (TARSKI.singleton x) =
      TARSKI.singleton (if h : x ∈ X.carrier then Classical.choose (hchar x h) else ∅)
    rw [dite_eq_left hx]
    exact (Classical.choose_spec (hchar x hx)).2
  let r := WAYBEL_2.mkFunc X.carrier X0.carrier fn
  have hr : FUNCT_2.isFunctionOf r X.carrier X0.carrier := WAYBEL_2.mkFunc_isFunctionOf hval
  have hcont : PRE_TOPC.isContinuous X X0 r := by
    intro P hPX0 _
    have hPX : P ⊆ X.carrier := fun z hz => hsub.1 z (hPX0 z hz)
    have hpreEq : RELAT_1.invimage r P = PRE_TOPC.Cl X P := by
      apply TARSKI.extensionality; intro x
      rw [invimage_iff, th48 hX had hPX, TARSKI.def4]
      constructor
      · rintro ⟨a, hpair, haP⟩
        have hxdom : x ∈ RELAT_1.dom r := (RELAT_1.dom_iff r x).mpr ⟨a, hpair⟩
        have hxX : x ∈ X.carrier := (dom_sub_of_funcOf hr) x hxdom
        have haEq : a = fn x := by
          rw [← WAYBEL_2.mkFunc_apply hval hxX]
          exact apply_of_pair hr.1.1.2 hpair
        have haIn : a ∈ X0.carrier ∩ PRE_TOPC.Cl X (TARSKI.singleton x) := by
          rw [hspec x hxX, haEq, mem_singleton_iff]
        have haClx : a ∈ PRE_TOPC.Cl X (TARSKI.singleton x) := ((XBOOLE_0.def4 _ _ a).mp haIn).2
        have heq := th49 hX had (hPX a haP) hxX haClx
        have hxCla : x ∈ PRE_TOPC.Cl X (TARSKI.singleton a) :=
          heq.symm ▸ PRE_TOPC.th18 (singleton_sub_iff.mpr hxX) x (mem_singleton_iff.mpr rfl)
        exact ⟨PRE_TOPC.Cl X (TARSKI.singleton a), hxCla,
          (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 X.carrier _).mpr Cl_sub, a, haP, rfl⟩⟩
      · rintro ⟨S, hxS, hSF⟩
        rcases ((AXIOMS.sep_iff _ _ S).mp hSF).2 with ⟨a, haP, rfl⟩
        have hxX : x ∈ X.carrier := Cl_sub x hxS
        have heq := th49 hX had hxX (hPX a haP) hxS
        have haIn : a ∈ X0.carrier ∩ PRE_TOPC.Cl X (TARSKI.singleton x) := by
          rw [heq]
          exact (XBOOLE_0.def4 _ _ a).mpr ⟨hPX0 a haP,
            PRE_TOPC.th18 (singleton_sub_iff.mpr (hPX a haP)) a (mem_singleton_iff.mpr rfl)⟩
        rw [hspec x hxX, mem_singleton_iff] at haIn
        have hX0ne : X0.carrier ≠ (∅ : TarskiSet.{u}) :=
          fun he => not_mem_empty a (he ▸ hPX0 a haP)
        have hxdom : x ∈ RELAT_1.dom r := (hr.2.1 hX0ne).symm ▸ hxX
        have hpair : TARSKI.pair x a ∈ r := by
          rw [haIn, ← WAYBEL_2.mkFunc_apply hval hxX]
          exact pair_of_dom hr.1.1.2 hxdom
        exact ⟨a, hpair, haP⟩
    rw [hpreEq]
    exact (PRE_TOPC.th22 Cl_sub).2 hX PRE_TOPC.Cl_idempotent
  have hret : BORSUK_1.isRetraction X0 r := by
    intro w hw
    have hwX : w ∈ X.carrier := hsub.1 w hw
    rw [WAYBEL_2.mkFunc_apply hval hwX]
    have hwIn : w ∈ X0.carrier ∩ PRE_TOPC.Cl X (TARSKI.singleton w) :=
      (XBOOLE_0.def4 _ _ w).mpr ⟨hw, PRE_TOPC.th18 (singleton_sub_iff.mpr hwX) w (mem_singleton_iff.mpr rfl)⟩
    rw [hspec w hwX, mem_singleton_iff] at hwIn
    exact hwIn.symm
  exact ⟨r, hr, hcont, hret⟩

/-- Mizar TEX_2:69: every maximal_discrete non-empty subspace X0 of an almost_discrete
    TopSpace X is a retract of X. -/
theorem th69 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (had : TDLAT_3.isAlmostDiscrete X) (hsub : PRE_TOPC.isSubSpace X0 X)
    (hmax : isMaximalDiscreteSubSpace X X0) : BORSUK_1.isRetractOf X0 X :=
  th68 hX had hsub hmax

/-- Mizar TEX_2:70 (Th70): for a continuous retraction r : X → X0 onto a maximal_discrete
    subspace X0 of an almost_discrete TopSpace X, r⁻¹(F) = Cl E whenever F = E ⊆ X0. -/
theorem th70 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (had : TDLAT_3.isAlmostDiscrete X) (hsub : PRE_TOPC.isSubSpace X0 X)
    (hmax : isMaximalDiscreteSubSpace X X0)
    {r : TarskiSet.{u}} (hr : FUNCT_2.isFunctionOf r X.carrier X0.carrier)
    (hcont : PRE_TOPC.isContinuous X X0 r) (hret : BORSUK_1.isRetraction X0 r)
    {F E : TarskiSet.{u}} (hFX0 : F ⊆ X0.carrier) (hFE : F = E) :
    RELAT_1.invimage r F = PRE_TOPC.Cl X E := by
  subst hFE
  have hd0 : TDLAT_3.isDiscrete X0 := maximalDiscrete_subSpace_isDiscrete hsub hmax
  have hFX : F ⊆ X.carrier := fun z hz => hsub.1 z (hFX0 z hz)
  -- 1) Cl F ⊆ r⁻¹(F) because F ⊆ r⁻¹(F) and r⁻¹(F) is closed in X
  have hFcl0 : PRE_TOPC.isClosed X0 F := TDLAT_3.th16.mp hd0 F hFX0
  have hpreCl : PRE_TOPC.isClosed X (RELAT_1.invimage r F) := hcont F hFX0 hFcl0
  have hpreSub : RELAT_1.invimage r F ⊆ X.carrier := invimage_sub_dom hr
  have hFsubPre : F ⊆ RELAT_1.invimage r F := by
    intro y hyF
    have hyX0 : y ∈ X0.carrier := hFX0 y hyF
    have hX0ne : X0.carrier ≠ (∅ : TarskiSet.{u}) := fun he => not_mem_empty y (he ▸ hyX0)
    have hydom : y ∈ RELAT_1.dom r := (hr.2.1 hX0ne).symm ▸ hsub.1 y hyX0
    have hpair : TARSKI.pair y y ∈ r := by
      have hp := pair_of_dom hr.1.1.2 hydom
      rwa [hret y hyX0] at hp
    exact invimage_iff.mpr ⟨y, hpair, hyF⟩
  have hClSubPre : PRE_TOPC.Cl X F ⊆ RELAT_1.invimage r F := by
    have h1 := PRE_TOPC.th19 (T := X) hFsubPre
    rw [(PRE_TOPC.th22 hpreSub).1 hpreCl] at h1
    exact h1
  -- 2) r⁻¹(F) ⊆ Cl F: for x ∈ r⁻¹(F), apply the same argument to X0  F
  apply subset_antisymm _ hClSubPre
  intro x hxPre
  have hxX : x ∈ X.carrier := hpreSub x hxPre
  have hAmax : isMaximalDiscreteSubset X X0.carrier := (th45 hsub rfl).mpr hmax
  rcases (th58 hX had hsub.1).mp hAmax x hxX with ⟨a, haX0, haEq⟩
  have haClx : a ∈ PRE_TOPC.Cl X (TARSKI.singleton x) :=
    ((XBOOLE_0.def4 _ _ a).mp (haEq.symm ▸ mem_singleton_iff.mpr rfl)).2
  have heq := th49 hX had (hsub.1 a haX0) hxX haClx
  have hxCla : x ∈ PRE_TOPC.Cl X (TARSKI.singleton a) :=
    heq.symm ▸ PRE_TOPC.th18 (singleton_sub_iff.mpr hxX) x (mem_singleton_iff.mpr rfl)
  -- Show a ∈ F (if a ∉ F, then a ∈ X0  F, so x ∈ Cl {a} ⊆ Cl (X0  F) ⊆ r⁻¹(X0  F), contradiction)
  have haF : a ∈ F := Classical.byContradiction fun hnaF => by
    let G := X0.carrier \ F
    have hGX0 : G ⊆ X0.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
    have hGcl0 : PRE_TOPC.isClosed X0 G := TDLAT_3.th16.mp hd0 G hGX0
    have hpreGcl : PRE_TOPC.isClosed X (RELAT_1.invimage r G) := hcont G hGX0 hGcl0
    have hpreGsub : RELAT_1.invimage r G ⊆ X.carrier := invimage_sub_dom hr
    have haG : a ∈ G := (XBOOLE_0.def5 _ _ a).mpr ⟨haX0, hnaF⟩
    have hX0ne : X0.carrier ≠ (∅ : TarskiSet.{u}) := fun he => not_mem_empty a (he ▸ haX0)
    have hadom : a ∈ RELAT_1.dom r := (hr.2.1 hX0ne).symm ▸ hsub.1 a haX0
    have haPair : TARSKI.pair a a ∈ r := by
      have hp := pair_of_dom hr.1.1.2 hadom
      rwa [hret a haX0] at hp
    have haPreG : a ∈ RELAT_1.invimage r G :=
      invimage_iff.mpr ⟨a, haPair, haG⟩
    have hClaSub : PRE_TOPC.Cl X (TARSKI.singleton a) ⊆ RELAT_1.invimage r G := by
      have h1 := PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr haPreG)
      rw [(PRE_TOPC.th22 hpreGsub).1 hpreGcl] at h1
      exact h1
    have hxPreG : x ∈ RELAT_1.invimage r G := hClaSub x hxCla
    rcases invimage_iff.mp hxPre with ⟨y1, hp1, hy1F⟩
    rcases invimage_iff.mp hxPreG with ⟨y2, hp2, hy2G⟩
    have hxdom : x ∈ RELAT_1.dom r := (RELAT_1.dom_iff r x).mpr ⟨y1, hp1⟩
    have hy12 : y1 = y2 := by
      rw [apply_of_pair hr.1.1.2 hp1, ← apply_of_pair hr.1.1.2 hp2]
    exact ((XBOOLE_0.def5 _ _ y2).mp hy2G).2 (hy12 ▸ hy1F)
  exact PRE_TOPC.th19 (T := X) (singleton_sub_iff.mpr haF) x hxCla

/-- Mizar TEX_2:71: for a continuous retraction r : X → X0 onto a maximal_discrete subspace
    of an almost_discrete TopSpace X, r⁻¹({a}) = Cl {b} whenever a = b ∈ X0. -/
theorem th71 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (had : TDLAT_3.isAlmostDiscrete X) (hsub : PRE_TOPC.isSubSpace X0 X)
    (hmax : isMaximalDiscreteSubSpace X X0)
    {r : TarskiSet.{u}} (hr : FUNCT_2.isFunctionOf r X.carrier X0.carrier)
    (hcont : PRE_TOPC.isContinuous X X0 r) (hret : BORSUK_1.isRetraction X0 r)
    {a b : TarskiSet.{u}} (ha : a ∈ X0.carrier) (hab : a = b) :
    RELAT_1.invimage r (TARSKI.singleton a) = PRE_TOPC.Cl X (TARSKI.singleton b) :=
  th70 hX had hsub hmax hr hcont hret (singleton_sub_iff.mpr ha) (by rw [hab])

/-- Mizar TEX_2:72 (Th72): for an almost_discrete TopSpace X and any discrete non-empty
    subspace X0 of X, there is a continuous retraction r : X → X0. -/
theorem th72 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (had : TDLAT_3.isAlmostDiscrete X) (hsub0 : PRE_TOPC.isSubSpace X0 X)
    (hne0 : ¬ XBOOLE_0.isEmpty X0.carrier) (hd0 : TDLAT_3.isDiscrete X0) :
    ∃ r, FUNCT_2.isFunctionOf r X.carrier X0.carrier ∧
      PRE_TOPC.isContinuous X X0 r ∧ BORSUK_1.isRetraction X0 r := by
  -- Extend X0 to a maximal discrete subspace M0 of X, compose r1 : X → M0 with r2 : M0 → X0
  rcases th61 hX had hsub0 hne0 hd0 with ⟨M0, hsubM, _, hX0M0, hmaxM⟩
  have hdM : TDLAT_3.isDiscrete M0 := maximalDiscrete_subSpace_isDiscrete hsubM hmaxM
  rcases th68 hX had hsubM hmaxM with ⟨r1, hr1, hr1cont, hr1ret⟩
  rcases th66 hdM hX0M0 hne0 with ⟨r2, hr2, hr2cont, hr2ret⟩
  let fn : TarskiSet.{u} → TarskiSet.{u} := fun x => FUNCT_1.apply r2 (FUNCT_1.apply r1 x)
  have hM0ne : M0.carrier ≠ (∅ : TarskiSet.{u}) := by
    intro he; exact hne0 fun ⟨x, hx⟩ => not_mem_empty x (he ▸ hX0M0.1 x hx)
  have hX0ne : X0.carrier ≠ (∅ : TarskiSet.{u}) := by
    intro he; exact hne0 fun ⟨x, hx⟩ => not_mem_empty x (he ▸ hx)
  have hdom1 : RELAT_1.dom r1 = X.carrier := hr1.2.1 hM0ne
  have hdom2 : RELAT_1.dom r2 = M0.carrier := hr2.2.1 hX0ne
  have hr1mem : ∀ x, x ∈ X.carrier → FUNCT_1.apply r1 x ∈ M0.carrier := by
    intro x hx
    have hpair := pair_of_dom hr1.1.1.2 (hdom1.symm ▸ hx)
    exact (rng_sub_of_funcOf hr1) _ ((RELAT_1.rng_iff r1 _).mpr ⟨x, hpair⟩)
  have hval : ∀ x, x ∈ X.carrier → fn x ∈ X0.carrier := by
    intro x hx
    have hm := hr1mem x hx
    have hpair := pair_of_dom hr2.1.1.2 (hdom2.symm ▸ hm)
    exact (rng_sub_of_funcOf hr2) _ ((RELAT_1.rng_iff r2 _).mpr ⟨_, hpair⟩)
  let r := WAYBEL_2.mkFunc X.carrier X0.carrier fn
  have hr : FUNCT_2.isFunctionOf r X.carrier X0.carrier := WAYBEL_2.mkFunc_isFunctionOf hval
  have hcont : PRE_TOPC.isContinuous X X0 r := by
    intro P hPX0 hPcl
    have hQcl : PRE_TOPC.isClosed M0 (RELAT_1.invimage r2 P) := hr2cont P hPX0 hPcl
    have hQsub : RELAT_1.invimage r2 P ⊆ M0.carrier := invimage_sub_dom hr2
    have hpreEq : RELAT_1.invimage r P = RELAT_1.invimage r1 (RELAT_1.invimage r2 P) := by
      apply TARSKI.extensionality; intro x
      simp only [invimage_iff]
      constructor
      · rintro ⟨z, hpair, hzP⟩
        have hxdom : x ∈ RELAT_1.dom r := (RELAT_1.dom_iff r x).mpr ⟨z, hpair⟩
        have hxX : x ∈ X.carrier := (dom_sub_of_funcOf hr) x hxdom
        have hzEq : z = fn x := by
          rw [← WAYBEL_2.mkFunc_apply hval hxX]
          exact apply_of_pair hr.1.1.2 hpair
        refine ⟨FUNCT_1.apply r1 x, pair_of_dom hr1.1.1.2 (hdom1.symm ▸ hxX), ?_⟩
        have hm := hr1mem x hxX
        exact ⟨z, hzEq ▸ pair_of_dom hr2.1.1.2 (hdom2.symm ▸ hm), hzP⟩
      · rintro ⟨m, hp1, z, hp2, hzP⟩
        have hxdom1 : x ∈ RELAT_1.dom r1 := (RELAT_1.dom_iff r1 x).mpr ⟨m, hp1⟩
        have hxX : x ∈ X.carrier := (dom_sub_of_funcOf hr1) x hxdom1
        have hmEq : m = FUNCT_1.apply r1 x := apply_of_pair hr1.1.1.2 hp1
        have hzEq : z = fn x := by
          change z = FUNCT_1.apply r2 (FUNCT_1.apply r1 x)
          rw [← hmEq]; exact apply_of_pair hr2.1.1.2 hp2
        have hxdom : x ∈ RELAT_1.dom r := (hr.2.1 hX0ne).symm ▸ hxX
        have hpair : TARSKI.pair x z ∈ r := by
          have hp := pair_of_dom hr.1.1.2 hxdom
          rwa [WAYBEL_2.mkFunc_apply hval hxX, ← hzEq] at hp
        exact ⟨z, hpair, hzP⟩
    rw [hpreEq]
    exact hr1cont _ hQsub hQcl
  have hret : BORSUK_1.isRetraction X0 r := by
    intro w hw
    have hwX : w ∈ X.carrier := hsub0.1 w hw
    rw [WAYBEL_2.mkFunc_apply hval hwX]
    change FUNCT_1.apply r2 (FUNCT_1.apply r1 w) = w
    rw [hr1ret w (hX0M0.1 w hw), hr2ret w hw]
  exact ⟨r, hr, hcont, hret⟩

/-- Mizar TEX_2:73: every discrete non-empty subspace X0 of an almost_discrete TopSpace X
    is a retract of X. -/
theorem th73 {X X0 : TopStruct.{u}} (hX : PRE_TOPC.isTopSpace X)
    (had : TDLAT_3.isAlmostDiscrete X) (hsub0 : PRE_TOPC.isSubSpace X0 X)
    (hne0 : ¬ XBOOLE_0.isEmpty X0.carrier) (hd0 : TDLAT_3.isDiscrete X0) :
    BORSUK_1.isRetractOf X0 X :=
  th72 hX had hsub0 hne0 hd0

end TEX_2
