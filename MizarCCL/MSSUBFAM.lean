module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.ORDINAL1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.FINSET_1
public import MizarCCL.FUNCT_4
public import MizarCCL.FUNCT_6
public import MizarCCL.PBOOLE
public import MizarCCL.MBOOLEAN
public import MizarCCL.PZFMISC1

/-!
# MML Article: MSSUBFAM
"Certain Facts about Families of Subsets of Many Sorted Sets"
by Artur Kornilowicz (1995)

Complete pure-TarskiSet translation of vendor/mml/mssubfam.miz:
- 1 scheme (sch_MSFExFunc)
- 53 theorems (th1-th53)
- 7 definitions (isMSSubsetFamily, msMeet = Def1, and attributes
  isAdditive, isAbsolutelyAdditive, isMultiplicative,
  isAbsolutelyMultiplicative, isProperlyUpperBound, isProperlyLowerBound)
- 23 cluster / existential registrations
-/

@[expose] public section

namespace MSSUBFAM

open TARSKI XBOOLE_0

attribute [local instance] Classical.propDecidable

private theorem ne_empty_exists {X : TarskiSet.{u}} (hne : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X :=
  Classical.byContradiction fun h => hne (XBOOLE_0.empty_eq fun ⟨x, hx⟩ => h ⟨x, hx⟩)

/-! ## Private helpers -/

private theorem intersect_empty (M : TarskiSet.{u}) :
    SETFAM_1.Intersect M (∅ : TarskiSet.{u}) = M := by
  have hspec := Classical.choose_spec (show ∃ Z : TarskiSet.{u},
    ((∅ : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) → Z = SETFAM_1.meet (∅ : TarskiSet.{u})) ∧
    ((∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) → Z = M) from
      ⟨M, fun h => (h rfl).elim, fun _ => rfl⟩)
  exact hspec.2 rfl

private theorem intersect_sub {I sf : TarskiSet.{u}}
    (hsf : SETFAM_1.isSubsetFamily sf I) :
    SETFAM_1.Intersect I sf ⊆ I := by
  by_cases hne : sf = (∅ : TarskiSet.{u})
  · subst hne; rw [intersect_empty]
  · rw [SETFAM_1.def9 hne]
    obtain ⟨G, hG⟩ := ne_empty_exists hne
    exact XBOOLE_1.th1 (SETFAM_1.th3 hG) ((ZFMISC_1.def1 I G).mp (hsf G hG))

private theorem ms_nonempty_at {I B i : TarskiSet.{u}}
    (hB : PBOOLE.isManySortedSet I B) (hBne : RELAT_1.isEmptyYielding B)
    (hi : i ∈ I) : FUNCT_1.apply B i ≠ (∅ : TarskiSet.{u}) := by
  intro h0
  apply hBne
  rw [← h0]
  exact (FUNCT_1.def3 hB.1.2).mpr ⟨i, hB.2.symm ▸ hi, rfl⟩

private theorem ms_finite_at {I A i : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hAfin : FINSET_1.isFiniteYielding A)
    (hi : i ∈ I) : FINSET_1.isFinite (FUNCT_1.apply A i) :=
  hAfin (FUNCT_1.apply A i) ((FUNCT_1.def3 hA.1.2).mpr ⟨i, hA.2.symm ▸ hi, rfl⟩)

private theorem ms_isFiniteYielding_of {I A : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A)
    (h : ∀ i, i ∈ I → FINSET_1.isFinite (FUNCT_1.apply A i)) :
    FINSET_1.isFiniteYielding A := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hA.1.2).mp hx
  exact h i (hA.2 ▸ hi)

private theorem ms_exists_mem {I M : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hMne : RELAT_1.isEmptyYielding M) :
    ∃ A, PBOOLE.isManySortedSet I A ∧ PBOOLE.msMem I A M := by
  let F : TarskiSet.{u} → TarskiSet.{u} := fun i =>
    if hi : i ∈ I then
      Classical.choose (ne_empty_exists (ms_nonempty_at hM hMne hi))
    else ∅
  refine ⟨PBOOLE.msLambda I F, PBOOLE.msLambda_isManySortedSet I F, fun i hi => ?_⟩
  rw [PBOOLE.msLambda_apply F hi]
  simp only [F, dite_eq_left hi]
  exact Classical.choose_spec (ne_empty_exists (ms_nonempty_at hM hMne hi))

private theorem ms_override_mem {I M A i a : TarskiSet.{u}}
    (_hA : PBOOLE.isManySortedSet I A) (hAM : PBOOLE.msMem I A M)
    (hi : i ∈ I) (ha : a ∈ FUNCT_1.apply M i) :
    ∃ B, PBOOLE.isManySortedSet I B ∧ PBOOLE.msMem I B M ∧
      FUNCT_1.apply B i = a ∧ ∀ j, j ∈ I → j ≠ i → FUNCT_1.apply B j = FUNCT_1.apply A j := by
  let F : TarskiSet.{u} → TarskiSet.{u} := fun j => if j = i then a else FUNCT_1.apply A j
  refine ⟨PBOOLE.msLambda I F, PBOOLE.msLambda_isManySortedSet I F, ?_, ?_, ?_⟩
  · intro j hj
    rw [PBOOLE.msLambda_apply F hj]
    dsimp [F]
    by_cases hji : j = i
    · rw [ite_eq_left hji]; subst hji; exact ha
    · rw [ite_eq_right hji]; exact hAM j hj
  · rw [PBOOLE.msLambda_apply F hi]; dsimp [F]; rw [ite_eq_left rfl]
  · intro j hj hji
    rw [PBOOLE.msLambda_apply F hj]; dsimp [F]; rw [ite_eq_right hji]

/-! ## Preliminaries: doms registrations and MSFExFunc scheme -/

/-- Registration: for ManySortedFunction of I, doms F is a ManySortedSet of I. -/
theorem doms_isManySortedSet {I F : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunction I F) :
    PBOOLE.isManySortedSet I (FUNCT_6.doms F) :=
  ⟨FUNCT_6.doms_isFunction F, (FUNCT_6.th59 hF.1.1 hF.2).trans hF.1.2⟩

/-- Registration: for ManySortedFunction of I, rngs F is a ManySortedSet of I. -/
theorem rngs_isManySortedSet {I F : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunction I F) :
    PBOOLE.isManySortedSet I (FUNCT_6.rngs F) :=
  ⟨FUNCT_6.rngs_isFunction F, (FUNCT_6.th60 hF.1.1 hF.2).trans hF.1.2⟩

/-- MSSUBFAM:sch MSFExFunc — existence of a ManySortedFunction of A, B satisfying P. -/
theorem sch_MSFExFunc {I A B : TarskiSet.{u}}
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (h : ∀ i, i ∈ I → ∀ x, x ∈ FUNCT_1.apply A i →
      ∃ y, y ∈ FUNCT_1.apply B i ∧ P y x i) :
    ∃ F, PBOOLE.isManySortedFunctionOf I A B F ∧
      ∀ i, i ∈ I → ∃ f, FUNCT_2.isFunctionOf f (FUNCT_1.apply A i) (FUNCT_1.apply B i) ∧
        f = FUNCT_1.apply F i ∧ ∀ x, x ∈ FUNCT_1.apply A i → P (FUNCT_1.apply f x) x i := by
  have hfi : ∀ i, i ∈ I →
      ∃ f, FUNCT_2.isFunctionOf f (FUNCT_1.apply A i) (FUNCT_1.apply B i) ∧
        ∀ x, x ∈ FUNCT_1.apply A i → P (FUNCT_1.apply f x) x i := by
    intro i hi
    let g : TarskiSet.{u} → TarskiSet.{u} := fun x =>
      if hx : x ∈ FUNCT_1.apply A i then Classical.choose (h i hi x hx) else ∅
    obtain ⟨f, hff, hfdom, hfapp⟩ := FUNCT_1.sch_Lambda (FUNCT_1.apply A i) g
    have hfrng : RELAT_1.rng f ⊆ FUNCT_1.apply B i := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hff.2).mp hy
      have hxA : x ∈ FUNCT_1.apply A i := hfdom ▸ hx
      rw [hfapp x hxA]; simp only [g, dite_eq_left hxA]
      exact (Classical.choose_spec (h i hi x hxA)).1
    have hrel : f ⊆ ZFMISC_1.product (FUNCT_1.apply A i) (FUNCT_1.apply B i) := by
      intro z hz
      obtain ⟨a, b, rfl⟩ := hff.1 z hz
      obtain ⟨ha, hb⟩ := (FUNCT_1.th1 hff.2).mp hz
      exact ZFMISC_1.th87.mpr ⟨hfdom ▸ ha, hfrng b ((FUNCT_1.def3 hff.2).mpr ⟨a, ha, hb⟩)⟩
    have hfof : FUNCT_2.isFunctionOf f (FUNCT_1.apply A i) (FUNCT_1.apply B i) := by
      refine ⟨⟨hff, hrel⟩, fun _ => hfdom, fun hB0 => ?_⟩
      by_cases hA0 : FUNCT_1.apply A i = (∅ : TarskiSet.{u})
      · rw [hA0] at hfdom
        exact XBOOLE_0.empty_eq fun ⟨z, hz⟩ => by
          obtain ⟨a, b, rfl⟩ := hff.1 z hz
          exact (XBOOLE_0.empty_iff a).mp (hfdom ▸ ((FUNCT_1.th1 hff.2).mp hz).1)
      · obtain ⟨x, hx⟩ := ne_empty_exists hA0
        obtain ⟨y, hy, _⟩ := h i hi x hx
        rw [hB0] at hy
        exact ((XBOOLE_0.empty_iff y).mp hy).elim
    refine ⟨f, hfof, fun x hx => ?_⟩
    rw [hfapp x hx]; simp only [g, dite_eq_left hx]
    exact (Classical.choose_spec (h i hi x hx)).2
  let G : TarskiSet.{u} → TarskiSet.{u} := fun i =>
    if hi : i ∈ I then Classical.choose (hfi i hi) else ∅
  refine ⟨PBOOLE.msLambda I G, ⟨PBOOLE.msLambda_isManySortedSet I G, fun i hi => ?_⟩, fun i hi => ?_⟩
  · rw [PBOOLE.msLambda_apply G hi]; simp only [G, dite_eq_left hi]
    exact (Classical.choose_spec (hfi i hi)).1
  · refine ⟨FUNCT_1.apply (PBOOLE.msLambda I G) i, ?_, rfl, ?_⟩
    · rw [PBOOLE.msLambda_apply G hi]; simp only [G, dite_eq_left hi]
      exact (Classical.choose_spec (hfi i hi)).1
    · intro x hx
      rw [PBOOLE.msLambda_apply G hi]; simp only [G, dite_eq_left hi]
      exact (Classical.choose_spec (hfi i hi)).2 x hx

/-! ## Intersect for ordinary Subset-Family of I (Th1-Th10) -/

/-- MSSUBFAM:1 (cf. SETFAM_1:3): sf ≠ ∅ → Intersect sf ⊆ union sf. -/
theorem th1 {I sf : TarskiSet.{u}} (hne : sf ≠ (∅ : TarskiSet.{u})) :
    SETFAM_1.Intersect I sf ⊆ TARSKI.union sf := by
  rw [SETFAM_1.def9 hne]; exact SETFAM_1.th2

/-- MSSUBFAM:2 (cf. SETFAM_1:4): G ∈ sf → Intersect sf ⊆ G. -/
theorem th2 {I sf G : TarskiSet.{u}} (hG : G ∈ sf) :
    SETFAM_1.Intersect I sf ⊆ G := by
  have hne : sf ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff G).mp (h ▸ hG)
  rw [SETFAM_1.def9 hne]; exact SETFAM_1.th3 hG

/-- MSSUBFAM:3 (cf. SETFAM_1:5): ∅ ∈ sf → Intersect sf = ∅. -/
theorem th3 {I sf : TarskiSet.{u}} (h0 : (∅ : TarskiSet.{u}) ∈ sf) :
    SETFAM_1.Intersect I sf = (∅ : TarskiSet.{u}) := by
  have hne : sf ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ h0)
  rw [SETFAM_1.def9 hne]; exact SETFAM_1.th4 h0

/-- MSSUBFAM:4 (cf. SETFAM_1:6): for Z ⊆ I, (∀ Z1 ∈ sf, Z ⊆ Z1) → Z ⊆ Intersect sf. -/
theorem th4 {I sf Z : TarskiSet.{u}} (hZ : Z ⊆ I)
    (h : ∀ Z1, Z1 ∈ sf → Z ⊆ Z1) : Z ⊆ SETFAM_1.Intersect I sf := by
  by_cases hne : sf = (∅ : TarskiSet.{u})
  · subst hne; rw [intersect_empty]; exact hZ
  · rw [SETFAM_1.def9 hne]; exact SETFAM_1.th5 hne h

/-- MSSUBFAM:5 (cf. SETFAM_1:6): sf ≠ ∅ ∧ (∀ Z1 ∈ sf, G ⊆ Z1) → G ⊆ Intersect sf. -/
theorem th5 {I sf G : TarskiSet.{u}} (hne : sf ≠ (∅ : TarskiSet.{u}))
    (h : ∀ Z1, Z1 ∈ sf → G ⊆ Z1) : G ⊆ SETFAM_1.Intersect I sf := by
  rw [SETFAM_1.def9 hne]; exact SETFAM_1.th5 hne h

/-- MSSUBFAM:6 (cf. SETFAM_1:8): G ∈ sf ∧ G ⊆ H → Intersect sf ⊆ H. -/
theorem th6 {I sf G H : TarskiSet.{u}} (hG : G ∈ sf) (hGH : G ⊆ H) :
    SETFAM_1.Intersect I sf ⊆ H :=
  XBOOLE_1.th1 (th2 hG) hGH

/-- MSSUBFAM:7 (cf. SETFAM_1:9): G ∈ sf ∧ G misses H → Intersect sf misses H. -/
theorem th7 {I sf G H : TarskiSet.{u}} (hG : G ∈ sf) (hmiss : XBOOLE_0.misses G H) :
    XBOOLE_0.misses (SETFAM_1.Intersect I sf) H :=
  XBOOLE_1.th63 (th2 hG) hmiss

/-- MSSUBFAM:8 (cf. SETFAM_1:10): sh = sf ∪ sg → Intersect sh = Intersect sf ∩ Intersect sg. -/
theorem th8 {I sf sg sh : TarskiSet.{u}}
    (hsf : SETFAM_1.isSubsetFamily sf I) (hsg : SETFAM_1.isSubsetFamily sg I)
    (hsh : sh = sf ∪ sg) :
    SETFAM_1.Intersect I sh = SETFAM_1.Intersect I sf ∩ SETFAM_1.Intersect I sg := by
  subst hsh
  by_cases hf : sf = (∅ : TarskiSet.{u})
  · subst hf
    rw [XBOOLE_1.th12 XBOOLE_1.th2, intersect_empty, XBOOLE_0.inter_comm]
    exact (XBOOLE_1.th28 (intersect_sub hsg)).symm
  · by_cases hg : sg = (∅ : TarskiSet.{u})
    · subst hg
      rw [XBOOLE_0.union_comm, XBOOLE_1.th12 XBOOLE_1.th2, intersect_empty]
      exact (XBOOLE_1.th28 (intersect_sub hsf)).symm
    · have hfg : sf ∪ sg ≠ (∅ : TarskiSet.{u}) := fun h => by
        obtain ⟨x, hx⟩ := ne_empty_exists hf
        exact (XBOOLE_0.empty_iff x).mp (h ▸ (XBOOLE_0.def3 sf sg x).mpr (Or.inl hx))
      rw [SETFAM_1.def9 hfg, SETFAM_1.def9 hf, SETFAM_1.def9 hg]
      exact SETFAM_1.th9 hf hg

/-- MSSUBFAM:9 (cf. SETFAM_1:11): sf = {v} → Intersect sf = v. -/
theorem th9 {I sf v : TarskiSet.{u}} (h : sf = TARSKI.singleton v) :
    SETFAM_1.Intersect I sf = v := by
  subst h
  have hne : TARSKI.singleton v ≠ (∅ : TarskiSet.{u}) :=
    fun h0 => XBOOLE_0.singleton_nonempty v (h0 ▸ XBOOLE_0.emptySet_isEmpty)
  rw [SETFAM_1.def9 hne]; exact SETFAM_1.th10

/-- MSSUBFAM:10 (cf. SETFAM_1:12): sf = {v, w} → Intersect sf = v ∩ w. -/
theorem th10 {I sf v w : TarskiSet.{u}} (h : sf = TARSKI.upair v w) :
    SETFAM_1.Intersect I sf = v ∩ w := by
  subst h
  have hne : TARSKI.upair v w ≠ (∅ : TarskiSet.{u}) :=
    fun h0 => XBOOLE_0.upair_nonempty v w (h0 ▸ XBOOLE_0.emptySet_isEmpty)
  rw [SETFAM_1.def9 hne]; exact SETFAM_1.th11

/-! ## Elements and ManySortedFunction properties (Th11-Th17) -/

/-- MSSUBFAM:11: A in B → A is Element of B. -/
theorem th11 {I A B : TarskiSet.{u}} (hA : PBOOLE.isManySortedSet I A)
    (hAB : PBOOLE.msMem I A B) : PBOOLE.isElementOf I B A :=
  ⟨hA, fun i hi => SUBSET_1.isElement_of (hAB i hi)⟩

/-- MSSUBFAM:12: for non-empty B, A is Element of B → A in B. -/
theorem th12 {I A B : TarskiSet.{u}} (hB : PBOOLE.isManySortedSet I B)
    (hBne : RELAT_1.isEmptyYielding B) (hAB : PBOOLE.isElementOf I B A) :
    PBOOLE.msMem I A B :=
  fun i hi => SUBSET_1.isElement_mem (fun he => ms_nonempty_at hB hBne hi (XBOOLE_0.empty_eq he)) (hAB.2 i hi)

/-- MSSUBFAM:13 (Th13): i ∈ I ∧ f = F.i → (rngs F).i = rng f. -/
theorem th13 {I F i f : TarskiSet.{u}} (hF : PBOOLE.isManySortedFunction I F)
    (hf : FUNCT_1.isFunction f) (hi : i ∈ I) (hfi : f = FUNCT_1.apply F i) :
    FUNCT_1.apply (FUNCT_6.rngs F) i = RELAT_1.rng f :=
  (FUNCT_6.th22 hF.1.1 hf (hF.1.2.symm ▸ hi) hfi).2.2.2

/-- MSSUBFAM:14 (Th14): i ∈ I ∧ f = F.i → (doms F).i = dom f. -/
theorem th14 {I F i f : TarskiSet.{u}} (hF : PBOOLE.isManySortedFunction I F)
    (hf : FUNCT_1.isFunction f) (hi : i ∈ I) (hfi : f = FUNCT_1.apply F i) :
    FUNCT_1.apply (FUNCT_6.doms F) i = RELAT_1.dom f :=
  (FUNCT_6.th22 hF.1.1 hf (hF.1.2.symm ▸ hi) hfi).2.1

/-- MSSUBFAM:15: G ** F is a ManySortedFunction of I. -/
theorem th15 {I F G : TarskiSet.{u}} (hF : PBOOLE.isManySortedFunction I F)
    (hG : PBOOLE.isManySortedFunction I G) :
    PBOOLE.isManySortedFunction I (PBOOLE.msComp G F) := by
  refine ⟨⟨(PBOOLE.msLambda_isManySortedSet _ _).1, ?_⟩, ?_⟩
  · unfold PBOOLE.msComp
    rw [(PBOOLE.msLambda_isManySortedSet _ _).2, hF.1.2, hG.1.2, XBOOLE_0.inter_idem]
  · intro i hi
    have hiI : i ∈ I := by
      unfold PBOOLE.msComp at hi
      rw [(PBOOLE.msLambda_isManySortedSet _ _).2, hF.1.2, hG.1.2, XBOOLE_0.inter_idem] at hi
      exact hi
    have hdom : i ∈ RELAT_1.dom F ∩ RELAT_1.dom G :=
      (XBOOLE_0.def4 _ _ _).mpr ⟨hF.1.2.symm ▸ hiI, hG.1.2.symm ▸ hiI⟩
    rw [PBOOLE.msComp, PBOOLE.msLambda_apply _ hdom]
    exact FUNCT_1.comp_isFunction (hF.2 i (hF.1.2.symm ▸ hiI)) (hG.2 i (hG.1.2.symm ▸ hiI))

/-- MSSUBFAM:16: for non-empty A, any ManySortedFunction of A, [[0]]I equals [[0]]I. -/
theorem th16 {I A F : TarskiSet.{u}} (_hA : PBOOLE.isManySortedSet I A)
    (_hAne : RELAT_1.isEmptyYielding A)
    (hF : PBOOLE.isManySortedFunctionOf I A (PBOOLE.msEmpty I) F) :
    F = PBOOLE.msEmpty I := by
  refine PBOOLE.th3 hF.1 (PBOOLE.msEmpty_isManySortedSet I) fun i hi => ?_
  rw [PBOOLE.th5]
  have hFi := hF.2 i hi
  rw [PBOOLE.th5] at hFi
  have hsub : FUNCT_1.apply F i ⊆ ZFMISC_1.product (FUNCT_1.apply A i) (∅ : TarskiSet.{u}) := hFi.1.2
  rw [ZFMISC_1.th90.mpr (Or.inr rfl)] at hsub
  exact XBOOLE_1.th3 hsub

/-- MSSUBFAM:17: A is_transformable_to B ∧ F is ManySortedFunction of A, B → doms F = A ∧ rngs F c= B. -/
theorem th17 {I A B F : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A)
    (htr : PZFMISC1.is_transformable_to I A B)
    (hF : PBOOLE.isManySortedFunctionOf I A B F) :
    FUNCT_6.doms F = A ∧ PBOOLE.msSub I (FUNCT_6.rngs F) B := by
  have hFmsf : PBOOLE.isManySortedFunction I F :=
    ⟨hF.1, fun i hi => FUNCT_2.functionOf_isFunction (hF.2 i (hF.1.2 ▸ hi))⟩
  constructor
  · refine PBOOLE.th3 (doms_isManySortedSet hFmsf) hA fun i hi => ?_
    have hFi := hF.2 i hi
    have hff := FUNCT_2.functionOf_isFunction hFi
    rw [th14 hFmsf hff hi rfl]
    by_cases hB0 : FUNCT_1.apply B i = (∅ : TarskiSet.{u})
    · have hA0 : FUNCT_1.apply A i = (∅ : TarskiSet.{u}) := htr i hi hB0
      rw [hA0]
      have hsub : FUNCT_1.apply F i ⊆ (∅ : TarskiSet.{u}) := fun z hz => by
        obtain ⟨a, b, rfl⟩ := hff.1 z hz
        exact ((XBOOLE_0.empty_iff a).mp (hA0 ▸ (ZFMISC_1.th87.mp (hFi.1.2 _ hz)).1)).elim
      rw [XBOOLE_1.th3 hsub, RELAT_1.th38.1]
    · exact hFi.2.1 hB0
  · intro i hi
    have hFi := hF.2 i hi
    have hff := FUNCT_2.functionOf_isFunction hFi
    rw [th13 hFmsf hff hi rfl]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hff.2).mp hy
    exact (ZFMISC_1.th87.mp (hFi.1.2 _ ((FUNCT_1.th1 hff.2).mpr ⟨hx, rfl⟩))).2

/-! ## Finite-yielding Many-Sorted Sets (Th18-Th30 and registrations) -/

/-- Registration: empty-yielding ManySortedSet is finite-yielding. -/
theorem emptyYielding_isFiniteYielding {I A : TarskiSet.{u}}
    (_hA : PBOOLE.isManySortedSet I A) (he : RELAT_1.isEmptyYieldingSet A) :
    FINSET_1.isFiniteYielding A := by
  intro x hx
  have hx0 : x = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mp (he x hx)
  rw [hx0]; exact FINSET_1.empty_isFinite

/-- Registration: [[0]]I is empty-yielding and finite-yielding. -/
theorem msEmpty_isEmptyYielding_finiteYielding (I : TarskiSet.{u}) :
    RELAT_1.isEmptyYieldingSet (PBOOLE.msEmpty I) ∧
      FINSET_1.isFiniteYielding (PBOOLE.msEmpty I) := by
  have he : RELAT_1.isEmptyYieldingSet (PBOOLE.msEmpty I) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (PBOOLE.msEmpty_isManySortedSet I).1.2).mp hx
    rw [(PBOOLE.msEmpty_isManySortedSet I).2] at hi
    rw [PBOOLE.th5]; exact (TARSKI.def1 _ _).mpr rfl
  exact ⟨he, emptyYielding_isFiniteYielding (PBOOLE.msEmpty_isManySortedSet I) he⟩

/-- Registration: there exists an empty-yielding finite-yielding ManySortedSubset of A. -/
theorem exists_empty_finite_msSubset (I A : TarskiSet.{u}) :
    ∃ X, PBOOLE.isManySortedSubset I A X ∧
      RELAT_1.isEmptyYieldingSet X ∧ FINSET_1.isFiniteYielding X :=
  ⟨PBOOLE.msEmpty I, ⟨PBOOLE.msEmpty_isManySortedSet I, MBOOLEAN.th5 I A⟩,
    msEmpty_isEmptyYielding_finiteYielding I⟩

/-- MSSUBFAM:18 (Th18): A c= B ∧ B is finite-yielding → A is finite-yielding. -/
theorem th18 {I A B : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet I B)
    (hAB : PBOOLE.msSub I A B) (hBfin : FINSET_1.isFiniteYielding B) :
    FINSET_1.isFiniteYielding A :=
  ms_isFiniteYielding_of hA fun i hi =>
    FINSET_1.th1 (hAB i hi) (ms_finite_at hB hBfin hi)

/-- Registration: every ManySortedSubset of a finite-yielding ManySortedSet is finite-yielding. -/
theorem msSubset_isFiniteYielding {I A X : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hAfin : FINSET_1.isFiniteYielding A)
    (hX : PBOOLE.isManySortedSubset I A X) :
    FINSET_1.isFiniteYielding X :=
  th18 hX.1 hA hX.2 hAfin

/-- Registration: A \/ B is finite-yielding when A, B are. -/
theorem msUnion_isFiniteYielding {I A B : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet I B)
    (hAfin : FINSET_1.isFiniteYielding A) (hBfin : FINSET_1.isFiniteYielding B) :
    FINSET_1.isFiniteYielding (PBOOLE.msUnion I A B) :=
  ms_isFiniteYielding_of (PBOOLE.msUnion_isManySortedSet I A B) fun i hi => by
    rw [PBOOLE.def4 hi]
    exact FINSET_1.th2 (ms_finite_at hA hAfin hi) (ms_finite_at hB hBfin hi)

/-- Registration: A /\ B is finite-yielding when B is. -/
theorem msInter_right_isFiniteYielding {I A B : TarskiSet.{u}}
    (hB : PBOOLE.isManySortedSet I B) (hBfin : FINSET_1.isFiniteYielding B) :
    FINSET_1.isFiniteYielding (PBOOLE.msInter I A B) :=
  ms_isFiniteYielding_of (PBOOLE.msInter_isManySortedSet I A B) fun i hi => by
    rw [PBOOLE.def5 hi]
    exact FINSET_1.inter_right_isFinite (ms_finite_at hB hBfin hi)

/-- Registration: A /\ B is finite-yielding when A is. -/
theorem msInter_left_isFiniteYielding {I A B : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hAfin : FINSET_1.isFiniteYielding A) :
    FINSET_1.isFiniteYielding (PBOOLE.msInter I A B) :=
  ms_isFiniteYielding_of (PBOOLE.msInter_isManySortedSet I A B) fun i hi => by
    rw [PBOOLE.def5 hi]
    exact FINSET_1.th3 (ms_finite_at hA hAfin hi)

/-- Registration: A \ B is finite-yielding when A is. -/
theorem msDiff_isFiniteYielding {I A B : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hAfin : FINSET_1.isFiniteYielding A) :
    FINSET_1.isFiniteYielding (PBOOLE.msDiff I A B) :=
  ms_isFiniteYielding_of (PBOOLE.msDiff_isManySortedSet I A B) fun i hi => by
    rw [PBOOLE.def6 hi]
    exact FINSET_1.th4 (ms_finite_at hA hAfin hi)

/-- Registration: F.:.:A is finite-yielding when A is. -/
theorem msImage_isFiniteYielding {I F A : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunction I F)
    (hA : PBOOLE.isManySortedSet I A) (hAfin : FINSET_1.isFiniteYielding A) :
    FINSET_1.isFiniteYielding (PBOOLE.msImage I F A) :=
  ms_isFiniteYielding_of (PBOOLE.msImage_isManySortedSet I F A) fun i hi => by
    rw [PBOOLE.msImage, PBOOLE.msLambda_apply _ hi]
    exact FINSET_1.th5 (hF.2 i (hF.1.2.symm ▸ hi)) (ms_finite_at hA hAfin hi)

/-- Registration: [|A, B|] is finite-yielding when A, B are. -/
theorem msProd_isFiniteYielding {I A B : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet I B)
    (hAfin : FINSET_1.isFiniteYielding A) (hBfin : FINSET_1.isFiniteYielding B) :
    FINSET_1.isFiniteYielding (PBOOLE.msProd I A B) :=
  ms_isFiniteYielding_of (PBOOLE.msProd_isManySortedSet I A B) fun i hi => by
    rw [PBOOLE.msProd, PBOOLE.msLambda_apply _ hi]
    exact FINSET_1.product_isFinite (ms_finite_at hA hAfin hi) (ms_finite_at hB hBfin hi)

/-- MSSUBFAM:19 (cf. FINSET_1:22): B is non-empty ∧ [|A, B|] is finite-yielding → A is finite-yielding. -/
theorem th19 {I A B : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet I B)
    (hBne : RELAT_1.isEmptyYielding B)
    (hPfin : FINSET_1.isFiniteYielding (PBOOLE.msProd I A B)) :
    FINSET_1.isFiniteYielding A :=
  ms_isFiniteYielding_of hA fun i hi => by
    have hpi : FINSET_1.isFinite (ZFMISC_1.product (FUNCT_1.apply A i) (FUNCT_1.apply B i)) := by
      have := ms_finite_at (PBOOLE.msProd_isManySortedSet I A B) hPfin hi
      rwa [PBOOLE.msProd, PBOOLE.msLambda_apply _ hi] at this
    obtain ⟨b, hb⟩ := ne_empty_exists (ms_nonempty_at hB hBne hi)
    obtain ⟨p, hpf, hpdom, hpapp⟩ :=
      FUNCT_1.sch_Lambda (ZFMISC_1.product (FUNCT_1.apply A i) (FUNCT_1.apply B i))
        (fun z => XTUPLE_0.fst z)
    have hsub : FUNCT_1.apply A i ⊆ RELAT_1.rng p := by
      intro a ha
      have hmem : TARSKI.pair a b ∈ RELAT_1.dom p := hpdom.symm ▸ ZFMISC_1.th87.mpr ⟨ha, hb⟩
      refine (FUNCT_1.def3 hpf.2).mpr ⟨TARSKI.pair a b, hmem, ?_⟩
      rw [hpapp _ (hpdom ▸ hmem)]
      exact (XTUPLE_0.fst_pair a b).symm
    exact FINSET_1.th1 hsub (FINSET_1.th8 hpf (hpdom.symm ▸ hpi))

/-- MSSUBFAM:20 (cf. FINSET_1:23): A is non-empty ∧ [|A, B|] is finite-yielding → B is finite-yielding. -/
theorem th20 {I A B : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet I B)
    (hAne : RELAT_1.isEmptyYielding A)
    (hPfin : FINSET_1.isFiniteYielding (PBOOLE.msProd I A B)) :
    FINSET_1.isFiniteYielding B :=
  ms_isFiniteYielding_of hB fun i hi => by
    have hpi : FINSET_1.isFinite (ZFMISC_1.product (FUNCT_1.apply A i) (FUNCT_1.apply B i)) := by
      have := ms_finite_at (PBOOLE.msProd_isManySortedSet I A B) hPfin hi
      rwa [PBOOLE.msProd, PBOOLE.msLambda_apply _ hi] at this
    obtain ⟨a, ha⟩ := ne_empty_exists (ms_nonempty_at hA hAne hi)
    obtain ⟨p, hpf, hpdom, hpapp⟩ :=
      FUNCT_1.sch_Lambda (ZFMISC_1.product (FUNCT_1.apply A i) (FUNCT_1.apply B i))
        (fun z => XTUPLE_0.snd z)
    have hsub : FUNCT_1.apply B i ⊆ RELAT_1.rng p := by
      intro b hb
      have hmem : TARSKI.pair a b ∈ RELAT_1.dom p := hpdom.symm ▸ ZFMISC_1.th87.mpr ⟨ha, hb⟩
      refine (FUNCT_1.def3 hpf.2).mpr ⟨TARSKI.pair a b, hmem, ?_⟩
      rw [hpapp _ (hpdom ▸ hmem)]
      exact (XTUPLE_0.snd_pair a b).symm
    exact FINSET_1.th1 hsub (FINSET_1.th8 hpf (hpdom.symm ▸ hpi))

/-- MSSUBFAM:21 (Th21): A is finite-yielding ↔ bool A is finite-yielding. -/
theorem th21 {I A : TarskiSet.{u}} (hA : PBOOLE.isManySortedSet I A) :
    FINSET_1.isFiniteYielding A ↔ FINSET_1.isFiniteYielding (MBOOLEAN.msBool I A) := by
  constructor
  · intro hAfin
    exact ms_isFiniteYielding_of (MBOOLEAN.msBool_isManySortedSet I A) fun i hi => by
      rw [MBOOLEAN.def1 hi]
      exact FINSET_1.bool_isFinite (ms_finite_at hA hAfin hi)
  · intro hBfin
    exact ms_isFiniteYielding_of hA fun i hi => by
      have hbi : FINSET_1.isFinite (ZFMISC_1.bool (FUNCT_1.apply A i)) := by
        have := ms_finite_at (MBOOLEAN.msBool_isManySortedSet I A) hBfin hi
        rwa [MBOOLEAN.def1 hi] at this
      obtain ⟨p, hpf, hpdom, hpapp⟩ :=
        FUNCT_1.sch_Lambda (ZFMISC_1.bool (FUNCT_1.apply A i)) (fun s => TARSKI.union s)
      have hsub : FUNCT_1.apply A i ⊆ RELAT_1.rng p := by
        intro x hx
        have hs : TARSKI.singleton x ∈ ZFMISC_1.bool (FUNCT_1.apply A i) :=
          (ZFMISC_1.def1 _ _).mpr ((ZFMISC_1.th31).mpr hx)
        refine (FUNCT_1.def3 hpf.2).mpr ⟨TARSKI.singleton x, hpdom.symm ▸ hs, ?_⟩
        rw [hpapp _ hs, ZFMISC_1.th25]
      exact FINSET_1.th1 hsub (FINSET_1.th8 hpf (hpdom.symm ▸ hbi))

/-- Registration: bool M is finite-yielding when M is. -/
theorem msBool_isFiniteYielding {I M : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hMfin : FINSET_1.isFiniteYielding M) :
    FINSET_1.isFiniteYielding (MBOOLEAN.msBool I M) :=
  (th21 hM).mp hMfin

/-- MSSUBFAM:22: for non-empty A, if A is finite-yielding and every M in A is
finite-yielding, then union A is finite-yielding. -/
theorem th22 {I A : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hAne : RELAT_1.isEmptyYielding A)
    (hAfin : FINSET_1.isFiniteYielding A)
    (hmem : ∀ M, PBOOLE.isManySortedSet I M → PBOOLE.msMem I M A → FINSET_1.isFiniteYielding M) :
    FINSET_1.isFiniteYielding (MBOOLEAN.msUnion I A) :=
  ms_isFiniteYielding_of (MBOOLEAN.msUnion_isManySortedSet I A) fun i hi => by
    rw [MBOOLEAN.def2 hi]
    refine FINSET_1.th7.mp ⟨ms_finite_at hA hAfin hi, fun X hX => ?_⟩
    obtain ⟨B0, hB0, hB0A⟩ := ms_exists_mem hA hAne
    obtain ⟨M, hM, hMA, hMi, _⟩ := ms_override_mem hB0 hB0A hi hX
    rw [← hMi]
    exact ms_finite_at hM (hmem M hM hMA) hi

/-- MSSUBFAM:23: if union A is finite-yielding, then A is finite-yielding and every M in A is finite-yielding. -/
theorem th23 {I A : TarskiSet.{u}} (hA : PBOOLE.isManySortedSet I A)
    (hUfin : FINSET_1.isFiniteYielding (MBOOLEAN.msUnion I A)) :
    FINSET_1.isFiniteYielding A ∧
      ∀ M, PBOOLE.isManySortedSet I M → PBOOLE.msMem I M A → FINSET_1.isFiniteYielding M := by
  have hAt : ∀ i, i ∈ I →
      FINSET_1.isFinite (FUNCT_1.apply A i) ∧ ∀ X, X ∈ FUNCT_1.apply A i → FINSET_1.isFinite X := by
    intro i hi
    have hUi : FINSET_1.isFinite (TARSKI.union (FUNCT_1.apply A i)) := by
      have := ms_finite_at (MBOOLEAN.msUnion_isManySortedSet I A) hUfin hi
      rwa [MBOOLEAN.def2 hi] at this
    exact FINSET_1.th7.mpr hUi
  exact ⟨ms_isFiniteYielding_of hA fun i hi => (hAt i hi).1,
    fun M hM hMA => ms_isFiniteYielding_of hM fun i hi => (hAt i hi).2 _ (hMA i hi)⟩

/-- MSSUBFAM:24 (cf. FINSET_1:26): doms F is finite-yielding → rngs F is finite-yielding. -/
theorem th24 {I F : TarskiSet.{u}} (hF : PBOOLE.isManySortedFunction I F)
    (hd : FINSET_1.isFiniteYielding (FUNCT_6.doms F)) :
    FINSET_1.isFiniteYielding (FUNCT_6.rngs F) :=
  ms_isFiniteYielding_of (rngs_isManySortedSet hF) fun i hi => by
    have hfi : FUNCT_1.isFunction (FUNCT_1.apply F i) := hF.2 i (hF.1.2.symm ▸ hi)
    rw [th13 hF hfi hi rfl]
    have hdi : FINSET_1.isFinite (RELAT_1.dom (FUNCT_1.apply F i)) := by
      have := ms_finite_at (doms_isManySortedSet hF) hd hi
      rwa [th14 hF hfi hi rfl] at this
    exact FINSET_1.th8 hfi hdi

/-- MSSUBFAM:25 (cf. FINSET_1:27): if A c= rngs F and (F.i)"(A.i) is finite for every i ∈ I,
then A is finite-yielding. -/
theorem th25 {I F A : TarskiSet.{u}} (hF : PBOOLE.isManySortedFunction I F)
    (hA : PBOOLE.isManySortedSet I A)
    (hsub : PBOOLE.msSub I A (FUNCT_6.rngs F))
    (hpre : ∀ i f, i ∈ I → FUNCT_1.isFunction f → f = FUNCT_1.apply F i →
      FINSET_1.isFinite (RELAT_1.invimage f (FUNCT_1.apply A i))) :
    FINSET_1.isFiniteYielding A :=
  ms_isFiniteYielding_of hA fun i hi => by
    have hfi : FUNCT_1.isFunction (FUNCT_1.apply F i) := hF.2 i (hF.1.2.symm ▸ hi)
    have hsi : FUNCT_1.apply A i ⊆ RELAT_1.rng (FUNCT_1.apply F i) := by
      have := hsub i hi; rwa [th13 hF hfi hi rfl] at this
    exact FINSET_1.th9 hfi hsi (hpre i _ hi hfi rfl)

/-- Registration: (Funcs)(A, B) is finite-yielding when A, B are. -/
theorem msFuncs_isFiniteYielding {I A B : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet I B)
    (hAfin : FINSET_1.isFiniteYielding A) (hBfin : FINSET_1.isFiniteYielding B) :
    FINSET_1.isFiniteYielding (PBOOLE.msFuncs I A B) :=
  ms_isFiniteYielding_of (PBOOLE.msFuncs_isManySortedSet I A B) fun i hi => by
    rw [PBOOLE.msFuncs, PBOOLE.msLambda_apply _ hi]
    have hsub : FUNCT_2.Funcs (FUNCT_1.apply A i) (FUNCT_1.apply B i) ⊆
        ZFMISC_1.bool (ZFMISC_1.product (FUNCT_1.apply A i) (FUNCT_1.apply B i)) := by
      intro f hf
      obtain ⟨g, hg, rfl, hdom, hrng⟩ := (FUNCT_2.def2 (FUNCT_1.apply A i) (FUNCT_1.apply B i) f).mp hf
      refine (ZFMISC_1.def1 _ _).mpr fun z hz => ?_
      obtain ⟨a, b, rfl⟩ := hg.1 z hz
      obtain ⟨ha, hb⟩ := (FUNCT_1.th1 hg.2).mp hz
      exact ZFMISC_1.th87.mpr ⟨hdom ▸ ha, hrng b ((FUNCT_1.def3 hg.2).mpr ⟨a, ha, hb⟩)⟩
    exact FINSET_1.th1 hsub
      (FINSET_1.bool_isFinite (FINSET_1.product_isFinite (ms_finite_at hA hAfin hi) (ms_finite_at hB hBfin hi)))

/-- Registration: A \+\ B is finite-yielding when A, B are. -/
theorem msSymDiff_isFiniteYielding {I A B : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet I B)
    (hAfin : FINSET_1.isFiniteYielding A) (hBfin : FINSET_1.isFiniteYielding B) :
    FINSET_1.isFiniteYielding (PBOOLE.msSymDiff I A B) :=
  msUnion_isFiniteYielding (PBOOLE.msDiff_isManySortedSet I A B) (PBOOLE.msDiff_isManySortedSet I B A)
    (msDiff_isFiniteYielding hA hAfin) (msDiff_isFiniteYielding hB hBfin)

/-- MSSUBFAM:26 (cf. CQC_THE1:13): finite-yielding X c= [|Y, Z|] is contained in [|A, B|]
for finite-yielding A c= Y, B c= Z. -/
theorem th26 {I X Y Z : TarskiSet.{u}}
    (hX : PBOOLE.isManySortedSet I X)
    (hXfin : FINSET_1.isFiniteYielding X) (hsub : PBOOLE.msSub I X (PBOOLE.msProd I Y Z)) :
    ∃ A B, PBOOLE.isManySortedSet I A ∧ PBOOLE.isManySortedSet I B ∧
      FINSET_1.isFiniteYielding A ∧ PBOOLE.msSub I A Y ∧
      FINSET_1.isFiniteYielding B ∧ PBOOLE.msSub I B Z ∧
      PBOOLE.msSub I X (PBOOLE.msProd I A B) := by
  have h13 : ∀ i, i ∈ I → ∃ a b,
      FINSET_1.isFinite a ∧ a ⊆ FUNCT_1.apply Y i ∧
      FINSET_1.isFinite b ∧ b ⊆ FUNCT_1.apply Z i ∧
      FUNCT_1.apply X i ⊆ ZFMISC_1.product a b := by
    intro i hi
    have hsi := hsub i hi
    rw [PBOOLE.msProd, PBOOLE.msLambda_apply _ hi] at hsi
    exact FINSET_1.th13 (ms_finite_at hX hXfin hi) hsi
  let FA : TarskiSet.{u} → TarskiSet.{u} := fun i =>
    if hi : i ∈ I then Classical.choose (h13 i hi) else ∅
  let FB : TarskiSet.{u} → TarskiSet.{u} := fun i =>
    if hi : i ∈ I then Classical.choose (Classical.choose_spec (h13 i hi)) else ∅
  refine ⟨PBOOLE.msLambda I FA, PBOOLE.msLambda I FB,
    PBOOLE.msLambda_isManySortedSet I FA, PBOOLE.msLambda_isManySortedSet I FB, ?_, ?_, ?_, ?_, ?_⟩
  · exact ms_isFiniteYielding_of (PBOOLE.msLambda_isManySortedSet I FA) fun i hi => by
      rw [PBOOLE.msLambda_apply FA hi]; simp only [FA, dite_eq_left hi]
      exact (Classical.choose_spec (Classical.choose_spec (h13 i hi))).1
  · intro i hi
    rw [PBOOLE.msLambda_apply FA hi]; simp only [FA, dite_eq_left hi]
    exact (Classical.choose_spec (Classical.choose_spec (h13 i hi))).2.1
  · exact ms_isFiniteYielding_of (PBOOLE.msLambda_isManySortedSet I FB) fun i hi => by
      rw [PBOOLE.msLambda_apply FB hi]; simp only [FB, dite_eq_left hi]
      exact (Classical.choose_spec (Classical.choose_spec (h13 i hi))).2.2.1
  · intro i hi
    rw [PBOOLE.msLambda_apply FB hi]; simp only [FB, dite_eq_left hi]
    exact (Classical.choose_spec (Classical.choose_spec (h13 i hi))).2.2.2.1
  · intro i hi
    rw [PBOOLE.msProd, PBOOLE.msLambda_apply _ hi]
    rw [PBOOLE.msLambda_apply FA hi, PBOOLE.msLambda_apply FB hi]
    simp only [FA, FB, dite_eq_left hi]
    exact (Classical.choose_spec (Classical.choose_spec (h13 i hi))).2.2.2.2

/-- MSSUBFAM:27 (cf. CQC_THE1:14): finite-yielding X c= [|Y, Z|] is contained in [|A, Z|]
for some finite-yielding A c= Y. -/
theorem th27 {I X Y Z : TarskiSet.{u}}
    (hX : PBOOLE.isManySortedSet I X)
    (hXfin : FINSET_1.isFiniteYielding X) (hsub : PBOOLE.msSub I X (PBOOLE.msProd I Y Z)) :
    ∃ A, PBOOLE.isManySortedSet I A ∧
      FINSET_1.isFiniteYielding A ∧ PBOOLE.msSub I A Y ∧
      PBOOLE.msSub I X (PBOOLE.msProd I A Z) := by
  have h14 : ∀ i, i ∈ I → ∃ a,
      FINSET_1.isFinite a ∧ a ⊆ FUNCT_1.apply Y i ∧
      FUNCT_1.apply X i ⊆ ZFMISC_1.product a (FUNCT_1.apply Z i) := by
    intro i hi
    have hsi := hsub i hi
    rw [PBOOLE.msProd, PBOOLE.msLambda_apply _ hi] at hsi
    exact FINSET_1.th14 (ms_finite_at hX hXfin hi) hsi
  let FA : TarskiSet.{u} → TarskiSet.{u} := fun i =>
    if hi : i ∈ I then Classical.choose (h14 i hi) else ∅
  refine ⟨PBOOLE.msLambda I FA, PBOOLE.msLambda_isManySortedSet I FA, ?_, ?_, ?_⟩
  · exact ms_isFiniteYielding_of (PBOOLE.msLambda_isManySortedSet I FA) fun i hi => by
      rw [PBOOLE.msLambda_apply FA hi]; simp only [FA, dite_eq_left hi]
      exact (Classical.choose_spec (h14 i hi)).1
  · intro i hi
    rw [PBOOLE.msLambda_apply FA hi]; simp only [FA, dite_eq_left hi]
    exact (Classical.choose_spec (h14 i hi)).2.1
  · intro i hi
    rw [PBOOLE.msProd, PBOOLE.msLambda_apply _ hi, PBOOLE.msLambda_apply FA hi]
    simp only [FA, dite_eq_left hi]
    exact (Classical.choose_spec (h14 i hi)).2.2

/-- MSSUBFAM:28: a non-empty finite-yielding inclusion-chain M has a least element m in M. -/
theorem th28 {I M : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hMne : RELAT_1.isEmptyYielding M)
    (hMfin : FINSET_1.isFiniteYielding M)
    (hlin : ∀ A B, PBOOLE.isManySortedSet I A → PBOOLE.isManySortedSet I B →
      PBOOLE.msMem I A M → PBOOLE.msMem I B M → PBOOLE.msSub I A B ∨ PBOOLE.msSub I B A) :
    ∃ m, PBOOLE.isManySortedSet I m ∧ PBOOLE.msMem I m M ∧
      ∀ K, PBOOLE.isManySortedSet I K → PBOOLE.msMem I K M → PBOOLE.msSub I m K := by
  have hmin : ∀ i, i ∈ I → ∃ a, a ∈ FUNCT_1.apply M i ∧ ∀ b, b ∈ FUNCT_1.apply M i → a ⊆ b := by
    intro i hi
    refine FINSET_1.th11 (ms_finite_at hM hMfin hi) (ms_nonempty_at hM hMne hi) fun a ha b hb => ?_
    obtain ⟨C, hC, hCM⟩ := ms_exists_mem hM hMne
    obtain ⟨A, hA, hAM, hAi, _⟩ := ms_override_mem hC hCM hi ha
    obtain ⟨B, hB, hBM, hBi, _⟩ := ms_override_mem hC hCM hi hb
    rcases hlin A B hA hB hAM hBM with hAB | hBA
    · left; rw [← hAi, ← hBi]; exact hAB i hi
    · right; rw [← hAi, ← hBi]; exact hBA i hi
  let Fm : TarskiSet.{u} → TarskiSet.{u} := fun i =>
    if hi : i ∈ I then Classical.choose (hmin i hi) else ∅
  refine ⟨PBOOLE.msLambda I Fm, PBOOLE.msLambda_isManySortedSet I Fm, ?_, ?_⟩
  · intro i hi
    rw [PBOOLE.msLambda_apply Fm hi]; simp only [Fm, dite_eq_left hi]
    exact (Classical.choose_spec (hmin i hi)).1
  · intro K _ hKM i hi
    rw [PBOOLE.msLambda_apply Fm hi]; simp only [Fm, dite_eq_left hi]
    exact (Classical.choose_spec (hmin i hi)).2 _ (hKM i hi)

/-- MSSUBFAM:29 (cf. FIN_TOPO:3): a non-empty finite-yielding inclusion-chain M has a
greatest element m in M. -/
theorem th29 {I M : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hMne : RELAT_1.isEmptyYielding M)
    (hMfin : FINSET_1.isFiniteYielding M)
    (hlin : ∀ A B, PBOOLE.isManySortedSet I A → PBOOLE.isManySortedSet I B →
      PBOOLE.msMem I A M → PBOOLE.msMem I B M → PBOOLE.msSub I A B ∨ PBOOLE.msSub I B A) :
    ∃ m, PBOOLE.isManySortedSet I m ∧ PBOOLE.msMem I m M ∧
      ∀ K, PBOOLE.isManySortedSet I K → PBOOLE.msMem I K M → PBOOLE.msSub I K m := by
  have hmax : ∀ i, i ∈ I → ∃ a, a ∈ FUNCT_1.apply M i ∧ ∀ b, b ∈ FUNCT_1.apply M i → b ⊆ a := by
    intro i hi
    refine FINSET_1.th12 (ms_finite_at hM hMfin hi) (ms_nonempty_at hM hMne hi) fun a ha b hb => ?_
    obtain ⟨C, hC, hCM⟩ := ms_exists_mem hM hMne
    obtain ⟨A, hA, hAM, hAi, _⟩ := ms_override_mem hC hCM hi ha
    obtain ⟨B, hB, hBM, hBi, _⟩ := ms_override_mem hC hCM hi hb
    rcases hlin A B hA hB hAM hBM with hAB | hBA
    · left; rw [← hAi, ← hBi]; exact hAB i hi
    · right; rw [← hAi, ← hBi]; exact hBA i hi
  let Fm : TarskiSet.{u} → TarskiSet.{u} := fun i =>
    if hi : i ∈ I then Classical.choose (hmax i hi) else ∅
  refine ⟨PBOOLE.msLambda I Fm, PBOOLE.msLambda_isManySortedSet I Fm, ?_, ?_⟩
  · intro i hi
    rw [PBOOLE.msLambda_apply Fm hi]; simp only [Fm, dite_eq_left hi]
    exact (Classical.choose_spec (hmax i hi)).1
  · intro K _ hKM i hi
    rw [PBOOLE.msLambda_apply Fm hi]; simp only [Fm, dite_eq_left hi]
    exact (Classical.choose_spec (hmax i hi)).2 _ (hKM i hi)

/-- MSSUBFAM:30 (cf. COMPTS_1:1): if Z is finite-yielding and Z c= rngs F, then there is
a finite-yielding Y c= doms F with F.:.:Y = Z. -/
theorem th30 {I F Z : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunction I F) (hZ : PBOOLE.isManySortedSet I Z)
    (hZfin : FINSET_1.isFiniteYielding Z) (hsub : PBOOLE.msSub I Z (FUNCT_6.rngs F)) :
    ∃ Y, PBOOLE.isManySortedSet I Y ∧
      PBOOLE.msSub I Y (FUNCT_6.doms F) ∧ FINSET_1.isFiniteYielding Y ∧
      PBOOLE.msImage I F Y = Z := by
  have hAt : ∀ i, i ∈ I → ∃ y,
      y ⊆ RELAT_1.dom (FUNCT_1.apply F i) ∧ FINSET_1.isFinite y ∧
      RELAT_1.image (FUNCT_1.apply F i) y = FUNCT_1.apply Z i := by
    intro i hi
    have hfi : FUNCT_1.isFunction (FUNCT_1.apply F i) := hF.2 i (hF.1.2.symm ▸ hi)
    have hsi : FUNCT_1.apply Z i ⊆ RELAT_1.rng (FUNCT_1.apply F i) := by
      have := hsub i hi; rwa [th13 hF hfi hi rfl] at this
    have hex : ∀ z, z ∈ FUNCT_1.apply Z i →
        ∃ x, x ∈ RELAT_1.dom (FUNCT_1.apply F i) ∧ FUNCT_1.apply (FUNCT_1.apply F i) x = z := by
      intro z hz
      obtain ⟨x, hx, hxz⟩ := (FUNCT_1.def3 hfi.2).mp (hsi z hz)
      exact ⟨x, hx, hxz.symm⟩
    let g : TarskiSet.{u} → TarskiSet.{u} := fun z =>
      if hz : z ∈ FUNCT_1.apply Z i then Classical.choose (hex z hz) else ∅
    obtain ⟨p, hpf, hpdom, hpapp⟩ := FUNCT_1.sch_Lambda (FUNCT_1.apply Z i) g
    refine ⟨RELAT_1.rng p, ?_, FINSET_1.th8 hpf (hpdom.symm ▸ ms_finite_at hZ hZfin hi), ?_⟩
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := (FUNCT_1.def3 hpf.2).mp hx
      have hzZ : z ∈ FUNCT_1.apply Z i := hpdom ▸ hz
      rw [hpapp z hzZ]; simp only [g, dite_eq_left hzZ]
      exact (Classical.choose_spec (hex z hzZ)).1
    · refine XBOOLE_0.eq_iff_subset.mpr ⟨?_, ?_⟩
      · intro w hw
        obtain ⟨x, hx, hxp⟩ := (RELAT_1.def13 _ _ _).mp hw
        obtain ⟨z, hz, hzx⟩ := (FUNCT_1.def3 hpf.2).mp hxp
        have hzZ : z ∈ FUNCT_1.apply Z i := hpdom ▸ hz
        rw [hpapp z hzZ] at hzx; simp only [g, dite_eq_left hzZ] at hzx
        have hspec := Classical.choose_spec (hex z hzZ)
        have hwf : w = FUNCT_1.apply (FUNCT_1.apply F i) x := ((FUNCT_1.th1 hfi.2).mp hx).2
        rw [hwf, hzx, hspec.2]; exact hzZ
      · intro z hz
        have hspec := Classical.choose_spec (hex z hz)
        have hxmem : Classical.choose (hex z hz) ∈ RELAT_1.rng p := by
          refine (FUNCT_1.def3 hpf.2).mpr ⟨z, hpdom.symm ▸ hz, ?_⟩
          rw [hpapp z hz]; simp only [g, dite_eq_left hz]
        exact (RELAT_1.def13 _ _ _).mpr ⟨Classical.choose (hex z hz),
          (FUNCT_1.th1 hfi.2).mpr ⟨hspec.1, hspec.2.symm⟩, hxmem⟩
  let FY : TarskiSet.{u} → TarskiSet.{u} := fun i =>
    if hi : i ∈ I then Classical.choose (hAt i hi) else ∅
  refine ⟨PBOOLE.msLambda I FY, PBOOLE.msLambda_isManySortedSet I FY, ?_, ?_, ?_⟩
  · intro i hi
    have hfi : FUNCT_1.isFunction (FUNCT_1.apply F i) := hF.2 i (hF.1.2.symm ▸ hi)
    rw [th14 hF hfi hi rfl, PBOOLE.msLambda_apply FY hi]; simp only [FY, dite_eq_left hi]
    exact (Classical.choose_spec (hAt i hi)).1
  · exact ms_isFiniteYielding_of (PBOOLE.msLambda_isManySortedSet I FY) fun i hi => by
      rw [PBOOLE.msLambda_apply FY hi]; simp only [FY, dite_eq_left hi]
      exact (Classical.choose_spec (hAt i hi)).2.1
  · refine PBOOLE.th3 (PBOOLE.msImage_isManySortedSet I F _) hZ fun i hi => ?_
    rw [PBOOLE.msImage, PBOOLE.msLambda_apply _ hi, PBOOLE.msLambda_apply FY hi]
    simp only [FY, dite_eq_left hi]
    exact (Classical.choose_spec (hAt i hi)).2.2

/-! ## Mode MSSubsetFamily of M (Th31-Th40 and registrations) -/

/-- Mode MSSubsetFamily of M: a ManySortedSubset of bool M. -/
def isMSSubsetFamily (I M SF : TarskiSet.{u}) : Prop :=
  PBOOLE.isManySortedSubset I (MBOOLEAN.msBool I M) SF

/-- Registration: bool M is a non-empty MSSubsetFamily of M. -/
theorem msBool_isMSSubsetFamily (I M : TarskiSet.{u}) :
    isMSSubsetFamily I M (MBOOLEAN.msBool I M) ∧
      RELAT_1.isEmptyYielding (MBOOLEAN.msBool I M) := by
  refine ⟨⟨MBOOLEAN.msBool_isManySortedSet I M, fun _ _ => TARSKI.subset_refl _⟩, ?_⟩
  intro h0
  obtain ⟨i, hi, heq⟩ := (FUNCT_1.def3 (MBOOLEAN.msBool_isManySortedSet I M).1.2).mp h0
  rw [(MBOOLEAN.msBool_isManySortedSet I M).2] at hi
  rw [MBOOLEAN.def1 hi] at heq
  have h0mem : (∅ : TarskiSet.{u}) ∈ ZFMISC_1.bool (FUNCT_1.apply M i) :=
    (ZFMISC_1.def1 (FUNCT_1.apply M i) (∅ : TarskiSet.{u})).mpr XBOOLE_1.th2
  exact (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (heq.symm ▸ h0mem)

/-- Registration: there exists a non-empty MSSubsetFamily of M. -/
theorem exists_nonempty_msSubsetFamily (I M : TarskiSet.{u}) :
    ∃ SF, isMSSubsetFamily I M SF ∧ RELAT_1.isEmptyYielding SF :=
  ⟨MBOOLEAN.msBool I M, msBool_isMSSubsetFamily I M⟩

/-- Registration: there exists an empty-yielding finite-yielding MSSubsetFamily of M. -/
theorem exists_empty_finite_msSubsetFamily (I M : TarskiSet.{u}) :
    ∃ SF, isMSSubsetFamily I M SF ∧
      RELAT_1.isEmptyYieldingSet SF ∧ FINSET_1.isFiniteYielding SF :=
  exists_empty_finite_msSubset I (MBOOLEAN.msBool I M)

/-- MSSUBFAM:31: [[0]]I is an empty-yielding finite-yielding MSSubsetFamily of M. -/
theorem th31 (I M : TarskiSet.{u}) :
    isMSSubsetFamily I M (PBOOLE.msEmpty I) ∧
      RELAT_1.isEmptyYieldingSet (PBOOLE.msEmpty I) ∧
      FINSET_1.isFiniteYielding (PBOOLE.msEmpty I) :=
  ⟨⟨PBOOLE.msEmpty_isManySortedSet I, MBOOLEAN.th5 I (MBOOLEAN.msBool I M)⟩,
    msEmpty_isEmptyYielding_finiteYielding I⟩

/-- Registration: for finite-yielding M, there exists a non-empty finite-yielding MSSubsetFamily of M. -/
theorem exists_nonempty_finite_msSubsetFamily {I M : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hMfin : FINSET_1.isFiniteYielding M) :
    ∃ SF, isMSSubsetFamily I M SF ∧
      RELAT_1.isEmptyYielding SF ∧ FINSET_1.isFiniteYielding SF :=
  ⟨MBOOLEAN.msBool I M, (msBool_isMSSubsetFamily I M).1,
    (msBool_isMSSubsetFamily I M).2, msBool_isFiniteYielding hM hMfin⟩

/-- MSSUBFAM:32 (Th32): i ∈ I → SF.i is Subset-Family of (M.i). -/
theorem th32 {I M SF i : TarskiSet.{u}} (hSF : isMSSubsetFamily I M SF) (hi : i ∈ I) :
    SETFAM_1.isSubsetFamily (FUNCT_1.apply SF i) (FUNCT_1.apply M i) := by
  have h := hSF.2 i hi
  rwa [MBOOLEAN.def1 hi] at h

/-- MSSUBFAM:33 (Th33): A in SF → A is ManySortedSubset of M. -/
theorem th33 {I M SF A : TarskiSet.{u}} (hSF : isMSSubsetFamily I M SF)
    (hA : PBOOLE.isManySortedSet I A) (hASF : PBOOLE.msMem I A SF) :
    PBOOLE.isManySortedSubset I M A :=
  ⟨hA, fun i hi => (ZFMISC_1.def1 _ _).mp (th32 hSF hi _ (hASF i hi))⟩

/-- MSSUBFAM:34 (Th34): SF \/ SG is an MSSubsetFamily of M. -/
theorem th34 {I M SF SG : TarskiSet.{u}}
    (hSF : isMSSubsetFamily I M SF) (hSG : isMSSubsetFamily I M SG) :
    isMSSubsetFamily I M (PBOOLE.msUnion I SF SG) :=
  ⟨PBOOLE.msUnion_isManySortedSet I SF SG, fun i hi => by
    rw [PBOOLE.def4 hi]
    exact XBOOLE_1.th8 (hSF.2 i hi) (hSG.2 i hi)⟩

/-- MSSUBFAM:35: SF /\ SG is an MSSubsetFamily of M. -/
theorem th35 {I M SF SG : TarskiSet.{u}}
    (hSF : isMSSubsetFamily I M SF) :
    isMSSubsetFamily I M (PBOOLE.msInter I SF SG) :=
  ⟨PBOOLE.msInter_isManySortedSet I SF SG, fun i hi => by
    rw [PBOOLE.def5 hi]
    exact XBOOLE_1.th1 XBOOLE_1.th17 (hSF.2 i hi)⟩

/-- MSSUBFAM:36 (Th36): SF \ A is an MSSubsetFamily of M. -/
theorem th36 {I M SF A : TarskiSet.{u}}
    (hSF : isMSSubsetFamily I M SF) :
    isMSSubsetFamily I M (PBOOLE.msDiff I SF A) :=
  ⟨PBOOLE.msDiff_isManySortedSet I SF A, fun i hi => by
    rw [PBOOLE.def6 hi]
    exact XBOOLE_1.th1 XBOOLE_1.th36 (hSF.2 i hi)⟩

/-- MSSUBFAM:37: SF \+\ SG is an MSSubsetFamily of M. -/
theorem th37 {I M SF SG : TarskiSet.{u}}
    (hSF : isMSSubsetFamily I M SF) (hSG : isMSSubsetFamily I M SG) :
    isMSSubsetFamily I M (PBOOLE.msSymDiff I SF SG) :=
  th34 (th36 hSF) (th36 hSG)

/-- MSSUBFAM:38 (Th38): A c= M → {A} is an MSSubsetFamily of M. -/
theorem th38 {I M A : TarskiSet.{u}} (hAM : PBOOLE.msSub I A M) :
    isMSSubsetFamily I M (PZFMISC1.msSingleton I A) :=
  ⟨PZFMISC1.msSingleton_isManySortedSet I A, fun i hi => by
    rw [PZFMISC1.def1 hi, MBOOLEAN.def1 hi]
    exact ZFMISC_1.th31.mpr ((ZFMISC_1.def1 _ _).mpr (hAM i hi))⟩

/-- MSSUBFAM:39 (Th39): A c= M ∧ B c= M → {A, B} is an MSSubsetFamily of M. -/
theorem th39 {I M A B : TarskiSet.{u}}
    (hAM : PBOOLE.msSub I A M) (hBM : PBOOLE.msSub I B M) :
    isMSSubsetFamily I M (PZFMISC1.msPair I A B) := by
  rw [← PZFMISC1.th10 I A B]
  exact th34 (th38 hAM) (th38 hBM)

/-- MSSUBFAM:40 (Th40): union SF c= M. -/
theorem th40 {I M SF : TarskiSet.{u}} (hSF : isMSSubsetFamily I M SF) :
    PBOOLE.msSub I (MBOOLEAN.msUnion I SF) M := by
  intro i hi x hx
  rw [MBOOLEAN.def2 hi] at hx
  obtain ⟨Y, hxY, hYSF⟩ := (TARSKI.def4 _ _).mp hx
  exact (ZFMISC_1.def1 _ _).mp (th32 hSF hi Y hYSF) x hxY

/-! ## meet SF (Def1, Th41-Th53) -/

/-- MSSUBFAM:def 1 (Def1): meet SF, the componentwise Intersect (M.i) (SF.i). -/
noncomputable def msMeet (I M SF : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda I (fun i => SETFAM_1.Intersect (FUNCT_1.apply M i) (FUNCT_1.apply SF i))

theorem msMeet_isManySortedSet (I M SF : TarskiSet.{u}) :
    PBOOLE.isManySortedSet I (msMeet I M SF) :=
  PBOOLE.msLambda_isManySortedSet I _

/-- MSSUBFAM:def 1 characterization. -/
theorem def1 {I M SF i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (msMeet I M SF) i = SETFAM_1.Intersect (FUNCT_1.apply M i) (FUNCT_1.apply SF i) :=
  PBOOLE.msLambda_apply _ hi

/-- Redefinition: meet SF is a ManySortedSubset of M. -/
theorem msMeet_isManySortedSubset {I M SF : TarskiSet.{u}} (hSF : isMSSubsetFamily I M SF) :
    PBOOLE.isManySortedSubset I M (msMeet I M SF) :=
  ⟨msMeet_isManySortedSet I M SF, fun i hi => by
    rw [def1 hi]; exact intersect_sub (th32 hSF hi)⟩

/-- MSSUBFAM:41 (Th41): SF = [[0]]I → meet SF = M. -/
theorem th41 {I M SF : TarskiSet.{u}} (hM : PBOOLE.isManySortedSet I M)
    (h : SF = PBOOLE.msEmpty I) : msMeet I M SF = M := by
  subst h
  refine PBOOLE.th3 (msMeet_isManySortedSet I M _) hM fun i hi => ?_
  rw [def1 hi, PBOOLE.th5, intersect_empty]

/-- MSSUBFAM:42 (cf. SETFAM_1:3): for non-empty SFe, meet SFe c= union SFe. -/
theorem th42 {I M SFe : TarskiSet.{u}}
    (hSFe : isMSSubsetFamily I M SFe) (hne : RELAT_1.isEmptyYielding SFe) :
    PBOOLE.msSub I (msMeet I M SFe) (MBOOLEAN.msUnion I SFe) := fun i hi => by
  rw [def1 hi, MBOOLEAN.def2 hi]
  exact th1 (ms_nonempty_at hSFe.1 hne hi)

/-- MSSUBFAM:43 (cf. SETFAM_1:4): A in SF → meet SF c= A. -/
theorem th43 {I M SF A : TarskiSet.{u}} (hASF : PBOOLE.msMem I A SF) :
    PBOOLE.msSub I (msMeet I M SF) A := fun i hi => by
  rw [def1 hi]; exact th2 (hASF i hi)

/-- MSSUBFAM:44 (cf. SETFAM_1:5): [[0]]I in SF → meet SF = [[0]]I. -/
theorem th44 {I M SF : TarskiSet.{u}}
    (h0 : PBOOLE.msMem I (PBOOLE.msEmpty I) SF) :
    msMeet I M SF = PBOOLE.msEmpty I :=
  PBOOLE.th3 (msMeet_isManySortedSet I M SF) (PBOOLE.msEmpty_isManySortedSet I) fun i hi => by
    rw [def1 hi, PBOOLE.th5]
    have h0i := h0 i hi
    rw [PBOOLE.th5] at h0i
    exact th3 h0i

/-- MSSUBFAM:45 (cf. SETFAM_1:6): for non-empty SF, if ∀ Z1 in SF, Z c= Z1, then Z c= meet SF. -/
theorem th45 {I Z M SF : TarskiSet.{u}}
    (hSF : isMSSubsetFamily I M SF) (hne : RELAT_1.isEmptyYielding SF)
    (h : ∀ Z1, PBOOLE.isManySortedSet I Z1 → PBOOLE.msMem I Z1 SF → PBOOLE.msSub I Z Z1) :
    PBOOLE.msSub I Z (msMeet I M SF) := fun i hi => by
  rw [def1 hi]
  refine th5 (ms_nonempty_at hSF.1 hne hi) fun Z1 hZ1 => ?_
  obtain ⟨B0, hB0, hB0SF⟩ := ms_exists_mem hSF.1 hne
  obtain ⟨W, hW, hWSF, hWi, _⟩ := ms_override_mem hB0 hB0SF hi hZ1
  rw [← hWi]
  exact h W hW hWSF i hi

/-- MSSUBFAM:46 (cf. SETFAM_1:7): SF c= SG → meet SG c= meet SF. -/
theorem th46 {I M SF SG : TarskiSet.{u}}
    (hSF : isMSSubsetFamily I M SF) (hSG : isMSSubsetFamily I M SG)
    (h : PBOOLE.msSub I SF SG) :
    PBOOLE.msSub I (msMeet I M SG) (msMeet I M SF) := fun i hi => by
  rw [def1 hi, def1 hi]
  exact SETFAM_1.th44 (th32 hSF hi) (th32 hSG hi) (h i hi)

/-- MSSUBFAM:47 (cf. SETFAM_1:8): A in SF ∧ A c= B → meet SF c= B. -/
theorem th47 {I M SF A B : TarskiSet.{u}}
    (hASF : PBOOLE.msMem I A SF) (hAB : PBOOLE.msSub I A B) :
    PBOOLE.msSub I (msMeet I M SF) B := fun i hi =>
  XBOOLE_1.th1 (th43 hASF i hi) (hAB i hi)

/-- MSSUBFAM:48 (cf. SETFAM_1:9): A in SF ∧ A /\ B = [[0]]I → meet SF /\ B = [[0]]I. -/
theorem th48 {I M SF A B : TarskiSet.{u}}
    (hASF : PBOOLE.msMem I A SF) (hAB : PBOOLE.msInter I A B = PBOOLE.msEmpty I) :
    PBOOLE.msInter I (msMeet I M SF) B = PBOOLE.msEmpty I :=
  PBOOLE.th3 (PBOOLE.msInter_isManySortedSet I _ B) (PBOOLE.msEmpty_isManySortedSet I) fun i hi => by
    rw [PBOOLE.def5 hi, PBOOLE.th5, def1 hi]
    have hmiss : XBOOLE_0.misses (FUNCT_1.apply A i) (FUNCT_1.apply B i) := by
      have := congrArg (fun f => FUNCT_1.apply f i) hAB
      rwa [PBOOLE.def5 hi, PBOOLE.th5] at this
    exact th7 (hASF i hi) hmiss

/-- MSSUBFAM:49 (cf. SETFAM_1:10): SH = SF \/ SG → meet SH = meet SF /\ meet SG. -/
theorem th49 {I M SF SG SH : TarskiSet.{u}}
    (hSF : isMSSubsetFamily I M SF) (hSG : isMSSubsetFamily I M SG)
    (hSH : SH = PBOOLE.msUnion I SF SG) :
    msMeet I M SH = PBOOLE.msInter I (msMeet I M SF) (msMeet I M SG) :=
  PBOOLE.th3 (msMeet_isManySortedSet I M SH) (PBOOLE.msInter_isManySortedSet I _ _) fun i hi => by
    rw [def1 hi, PBOOLE.def5 hi, def1 hi, def1 hi, hSH, PBOOLE.def4 hi]
    exact th8 (th32 hSF hi) (th32 hSG hi) rfl

/-- MSSUBFAM:50 (cf. SETFAM_1:11): SF = {V} → meet SF = V. -/
theorem th50 {I M SF V : TarskiSet.{u}}
    (hV : PBOOLE.isManySortedSet I V) (h : SF = PZFMISC1.msSingleton I V) :
    msMeet I M SF = V :=
  PBOOLE.th3 (msMeet_isManySortedSet I M SF) hV fun i hi => by
    rw [def1 hi, h, PZFMISC1.def1 hi]
    exact th9 rfl

/-- MSSUBFAM:51 (Th51, cf. SETFAM_1:12): SF = {V, W} → meet SF = V /\ W. -/
theorem th51 {I M SF V W : TarskiSet.{u}}
    (h : SF = PZFMISC1.msPair I V W) :
    msMeet I M SF = PBOOLE.msInter I V W :=
  PBOOLE.th3 (msMeet_isManySortedSet I M SF) (PBOOLE.msInter_isManySortedSet I V W) fun i hi => by
    rw [def1 hi, PBOOLE.def5 hi, h, PZFMISC1.def2 hi]
    exact th10 rfl

/-- MSSUBFAM:52: A in meet SF → ∀ B in SF, A in B. -/
theorem th52 {I M SF A : TarskiSet.{u}} (hA : PBOOLE.msMem I A (msMeet I M SF)) :
    ∀ B, PBOOLE.msMem I B SF → PBOOLE.msMem I A B := fun _B hBSF i hi =>
  th43 hBSF i hi _ (hA i hi)

/-- MSSUBFAM:53: for non-empty SF, if A in M and ∀ B in SF, A in B, then A in meet SF. -/
theorem th53 {I M SF A : TarskiSet.{u}}
    (hSF : isMSSubsetFamily I M SF) (hne : RELAT_1.isEmptyYielding SF)
    (hAM : PBOOLE.msMem I A M)
    (h : ∀ B, PBOOLE.isManySortedSet I B → PBOOLE.msMem I B SF → PBOOLE.msMem I A B) :
    PBOOLE.msMem I A (msMeet I M SF) := fun i hi => by
  rw [def1 hi]
  refine (SETFAM_1.th43 (th32 hSF hi) (hAM i hi)).mpr fun Y hY => ?_
  obtain ⟨B0, hB0, hB0SF⟩ := ms_exists_mem hSF.1 hne
  obtain ⟨B, hB, hBSF, hBi, _⟩ := ms_override_mem hB0 hB0SF hi hY
  rw [← hBi]
  exact h B hB hBSF i hi

/-! ## Attributes of MSSubsetFamily (Def2-Def7 and registrations) -/

/-- MSSUBFAM:def 2: IT is additive. -/
def isAdditive (I IT : TarskiSet.{u}) : Prop :=
  ∀ A B, PBOOLE.isManySortedSet I A → PBOOLE.isManySortedSet I B →
    PBOOLE.msMem I A IT → PBOOLE.msMem I B IT →
    PBOOLE.msMem I (PBOOLE.msUnion I A B) IT

/-- MSSUBFAM:def 3 (Def3): IT is absolutely-additive. -/
def isAbsolutelyAdditive (I M IT : TarskiSet.{u}) : Prop :=
  ∀ F, isMSSubsetFamily I M F → PBOOLE.msSub I F IT →
    PBOOLE.msMem I (MBOOLEAN.msUnion I F) IT

/-- MSSUBFAM:def 4: IT is multiplicative. -/
def isMultiplicative (I IT : TarskiSet.{u}) : Prop :=
  ∀ A B, PBOOLE.isManySortedSet I A → PBOOLE.isManySortedSet I B →
    PBOOLE.msMem I A IT → PBOOLE.msMem I B IT →
    PBOOLE.msMem I (PBOOLE.msInter I A B) IT

/-- MSSUBFAM:def 5 (Def5): IT is absolutely-multiplicative. -/
def isAbsolutelyMultiplicative (I M IT : TarskiSet.{u}) : Prop :=
  ∀ F, isMSSubsetFamily I M F → PBOOLE.msSub I F IT →
    PBOOLE.msMem I (msMeet I M F) IT

/-- MSSUBFAM:def 6 (Def6): IT is properly-upper-bound. -/
def isProperlyUpperBound (I M IT : TarskiSet.{u}) : Prop :=
  PBOOLE.msMem I M IT

/-- MSSUBFAM:def 7 (Def7): IT is properly-lower-bound. -/
def isProperlyLowerBound (I IT : TarskiSet.{u}) : Prop :=
  PBOOLE.msMem I (PBOOLE.msEmpty I) IT

/-- Lm1 / Registration: bool M has all 6 attributes and is non-empty. -/
theorem msBool_all_attrs (I M : TarskiSet.{u}) :
    RELAT_1.isEmptyYielding (MBOOLEAN.msBool I M) ∧
    isAdditive I (MBOOLEAN.msBool I M) ∧
    isAbsolutelyAdditive I M (MBOOLEAN.msBool I M) ∧
    isMultiplicative I (MBOOLEAN.msBool I M) ∧
    isAbsolutelyMultiplicative I M (MBOOLEAN.msBool I M) ∧
    isProperlyUpperBound I M (MBOOLEAN.msBool I M) ∧
    isProperlyLowerBound I (MBOOLEAN.msBool I M) := by
  refine ⟨(msBool_isMSSubsetFamily I M).2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B _ _ hA hB
    have hAM : PBOOLE.msSub I A M := (MBOOLEAN.th18 I A M).mpr hA
    have hBM : PBOOLE.msSub I B M := (MBOOLEAN.th18 I B M).mpr hB
    exact (MBOOLEAN.th18 I _ M).mp fun i hi => by
      rw [PBOOLE.def4 hi]; exact XBOOLE_1.th8 (hAM i hi) (hBM i hi)
  · intro F hF _
    exact (MBOOLEAN.th18 I _ M).mp (th40 hF)
  · intro A B _ _ hA _
    have hAM : PBOOLE.msSub I A M := (MBOOLEAN.th18 I A M).mpr hA
    exact (MBOOLEAN.th18 I _ M).mp fun i hi => by
      rw [PBOOLE.def5 hi]; exact XBOOLE_1.th1 XBOOLE_1.th17 (hAM i hi)
  · intro F hF _
    exact (MBOOLEAN.th18 I _ M).mp (msMeet_isManySortedSubset hF).2
  · exact (MBOOLEAN.th18 I M M).mp fun _ _ => TARSKI.subset_refl _
  · exact (MBOOLEAN.th18 I _ M).mp (MBOOLEAN.th5 I M)

/-- Registration: absolutely-additive → additive. -/
theorem absolutelyAdditive_isAdditive {I M IT : TarskiSet.{u}}
    (hIT : isMSSubsetFamily I M IT) (h : isAbsolutelyAdditive I M IT) :
    isAdditive I IT := by
  intro A B hA hB hAIT hBIT
  have hAM := (th33 hIT hA hAIT).2
  have hBM := (th33 hIT hB hBIT).2
  have hP : isMSSubsetFamily I M (PZFMISC1.msPair I A B) := th39 hAM hBM
  have hsub : PBOOLE.msSub I (PZFMISC1.msPair I A B) IT := fun i hi x hx => by
    rw [PZFMISC1.def2 hi] at hx
    rcases (TARSKI.def2 _ _ _).mp hx with rfl | rfl
    · exact hAIT i hi
    · exact hBIT i hi
  have hu : MBOOLEAN.msUnion I (PZFMISC1.msPair I A B) = PBOOLE.msUnion I A B :=
    PBOOLE.th3 (MBOOLEAN.msUnion_isManySortedSet I _) (PBOOLE.msUnion_isManySortedSet I A B) fun i hi => by
      rw [MBOOLEAN.def2 hi, PZFMISC1.def2 hi, PBOOLE.def4 hi, ZFMISC_1.th75]
  rw [← hu]
  exact h (PZFMISC1.msPair I A B) hP hsub

/-- Registration: absolutely-multiplicative → multiplicative. -/
theorem absolutelyMultiplicative_isMultiplicative {I M IT : TarskiSet.{u}}
    (hIT : isMSSubsetFamily I M IT) (h : isAbsolutelyMultiplicative I M IT) :
    isMultiplicative I IT := by
  intro A B hA hB hAIT hBIT
  have hAM := (th33 hIT hA hAIT).2
  have hBM := (th33 hIT hB hBIT).2
  have hP : isMSSubsetFamily I M (PZFMISC1.msPair I A B) := th39 hAM hBM
  have hsub : PBOOLE.msSub I (PZFMISC1.msPair I A B) IT := fun i hi x hx => by
    rw [PZFMISC1.def2 hi] at hx
    rcases (TARSKI.def2 _ _ _).mp hx with rfl | rfl
    · exact hAIT i hi
    · exact hBIT i hi
  have hm : msMeet I M (PZFMISC1.msPair I A B) = PBOOLE.msInter I A B := th51 rfl
  rw [← hm]
  exact h (PZFMISC1.msPair I A B) hP hsub

/-- Registration: absolutely-multiplicative → properly-upper-bound. -/
theorem absolutelyMultiplicative_isProperlyUpperBound {I M IT : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (h : isAbsolutelyMultiplicative I M IT) :
    isProperlyUpperBound I M IT := by
  have h0 : isMSSubsetFamily I M (PBOOLE.msEmpty I) := (th31 I M).1
  have hm : msMeet I M (PBOOLE.msEmpty I) = M := th41 hM rfl
  rw [isProperlyUpperBound, ← hm]
  exact h (PBOOLE.msEmpty I) h0 (MBOOLEAN.th5 I IT)

/-- Registration: properly-upper-bound → non-empty. -/
theorem properlyUpperBound_isNonEmpty {I M IT : TarskiSet.{u}}
    (hIT : isMSSubsetFamily I M IT) (h : isProperlyUpperBound I M IT) :
    RELAT_1.isEmptyYielding IT := by
  intro h0
  obtain ⟨i, hi, heq⟩ := (FUNCT_1.def3 hIT.1.1.2).mp h0
  rw [hIT.1.2] at hi
  exact (XBOOLE_0.empty_iff (FUNCT_1.apply M i)).mp (heq ▸ h i hi)

/-- Registration: absolutely-additive → properly-lower-bound. -/
theorem absolutelyAdditive_isProperlyLowerBound {I M IT : TarskiSet.{u}}
    (h : isAbsolutelyAdditive I M IT) :
    isProperlyLowerBound I IT := by
  have h0 : isMSSubsetFamily I M (PBOOLE.msEmpty I) := (th31 I M).1
  have hu : MBOOLEAN.msUnion I (PBOOLE.msEmpty I) = PBOOLE.msEmpty I :=
    PBOOLE.th3 (MBOOLEAN.msUnion_isManySortedSet I _) (PBOOLE.msEmpty_isManySortedSet I) fun i hi => by
      rw [MBOOLEAN.def2 hi, PBOOLE.th5, ZFMISC_1.th2]
  rw [isProperlyLowerBound, ← hu]
  exact h (PBOOLE.msEmpty I) h0 (MBOOLEAN.th5 I IT)

/-- Registration: properly-lower-bound → non-empty. -/
theorem properlyLowerBound_isNonEmpty {I M IT : TarskiSet.{u}}
    (hIT : isMSSubsetFamily I M IT) (h : isProperlyLowerBound I IT) :
    RELAT_1.isEmptyYielding IT := by
  intro h0
  obtain ⟨i, hi, heq⟩ := (FUNCT_1.def3 hIT.1.1.2).mp h0
  rw [hIT.1.2] at hi
  exact (XBOOLE_0.empty_iff (FUNCT_1.apply (PBOOLE.msEmpty I) i)).mp (heq ▸ h i hi)

end MSSUBFAM
