module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.ENUMSET1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.CARD_3
public import MizarCCL.FINSET_1
public import MizarCCL.PBOOLE
public import MizarCCL.MBOOLEAN
public import MizarCCL.MSSUBFAM
public import MizarCCL.MSUALG_1

@[expose] public section

/-!
# CLOSURE2 — On the Closure Operator and the Closure System of Many Sorted Sets

Standalone Lean 4 translation of vendor/mml/closure2.miz (Artur Korniłowicz, 1996).

Translates all 42 theorems (th1–th42), all 23 definitions (Bool, isSubsetFamily,
absSet |.S.|, absMS |:S:|, subset-family attributes, isSetOp, set-operator
attributes, ClosureStr, Full, isClosureSystem, isClosureOperator,
ClOpToClSys, Cl, ClSysToClOp), and all cluster registrations.
-/

namespace CLOSURE2

open TARSKI XBOOLE_0 XBOOLE_1

/-! ## Internal Helpers -/

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem singleton_iff {x y : TarskiSet.{u}} : x ∈ TARSKI.singleton y ↔ x = y :=
  TARSKI.def1 y x

private theorem upair_iff {x a b : TarskiSet.{u}} : x ∈ TARSKI.upair a b ↔ x = a ∨ x = b :=
  TARSKI.def2 a b x

private theorem ms_eq {I A B : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet I B)
    (h : ∀ i, i ∈ I → FUNCT_1.apply A i = FUNCT_1.apply B i) : A = B :=
  PBOOLE.th3 hA hB h

private theorem msSub_trans {I A B C : TarskiSet.{u}}
    (h1 : PBOOLE.msSub I A B) (h2 : PBOOLE.msSub I B C) : PBOOLE.msSub I A C :=
  fun i hi => XBOOLE_1.th1 (h1 i hi) (h2 i hi)

private theorem msSub_antisymm {I A B : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet I B)
    (h1 : PBOOLE.msSub I A B) (h2 : PBOOLE.msSub I B A) : A = B :=
  ms_eq hA hB fun i hi => XBOOLE_0.def10.mpr ⟨h1 i hi, h2 i hi⟩

private theorem set_eq {A B : TarskiSet.{u}} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  XBOOLE_0.def10.mpr ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

noncomputable def sep (X : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation X P)

theorem mem_sep_iff {X : TarskiSet.{u}} {P : TarskiSet.{u} → Prop} {x : TarskiSet.{u}} :
    x ∈ sep X P ↔ x ∈ X ∧ P x :=
  Classical.choose_spec (XBOOLE_0.sch_separation X P) x

noncomputable def replace (f : TarskiSet.{u} → TarskiSet.{u}) (X : TarskiSet.{u}) :
    TarskiSet.{u} :=
  Classical.choose (TARSKI.sch1 X (fun x y => f x = y) fun _ _ _ h1 h2 => h1.symm.trans h2)

theorem mem_replace {f : TarskiSet.{u} → TarskiSet.{u}} {X y : TarskiSet.{u}} :
    y ∈ replace f X ↔ ∃ x, x ∈ X ∧ f x = y :=
  Classical.choose_spec (TARSKI.sch1 X (fun x y => f x = y) fun _ _ _ h1 h2 => h1.symm.trans h2) y

/-! ## Preliminaries (Th1–Th2, Def1, SubsetFamily, Th3–Th12) -/

/-- CLOSURE2:1 (unlabeled): For nonempty M and X, Y ∈ M, X ⊆ Y → (id M).X ⊆ (id M).Y. -/
theorem th1 {M X Y : TarskiSet.{u}} (hX : X ∈ M) (hY : Y ∈ M) (hXY : X ⊆ Y) :
    FUNCT_1.apply (RELAT_1.id M) X ⊆ FUNCT_1.apply (RELAT_1.id M) Y := by
  rw [FUNCT_1.id_apply hX, FUNCT_1.id_apply hY]
  exact hXY

/-- CLOSURE2:2 (Th2): For nonempty I, A : ManySortedSet I, and
    B : ManySortedSubset A, rng B ⊆ ⋃ rng (bool A). -/
theorem th2 {I A B : TarskiSet.{u}}
    (_hne : I ≠ (∅ : TarskiSet.{u}))
    (_hA : PBOOLE.isManySortedSet I A)
    (hB : PBOOLE.isManySortedSubset I A B) :
    RELAT_1.rng B ⊆ TARSKI.union (RELAT_1.rng (MBOOLEAN.msBool I A)) := by
  intro y hy
  have hBfun : FUNCT_1.isFunction B := hB.1.1
  obtain ⟨i, hiDom, rfl⟩ := (FUNCT_1.def3 hBfun.2).mp hy
  have hiI : i ∈ I := hB.1.2 ▸ hiDom
  refine (TARSKI.def4 _ _).mpr ⟨ZFMISC_1.bool (FUNCT_1.apply A i), ?_, ?_⟩
  · exact (ZFMISC_1.def1 _ _).mpr (hB.2 i hiI)
  · have hBoolMS := MBOOLEAN.msBool_isManySortedSet I A
    rw [← MBOOLEAN.def1 (I := I) (A := A) hiI]
    exact (FUNCT_1.def3 hBoolMS.1.2).mpr ⟨i, hBoolMS.2.symm ▸ hiI, rfl⟩

/-- CLOSURE2:def 1 (Def1): Bool M, the set of all many-sorted subsets of M. -/
noncomputable def Bool (I M : TarskiSet.{u}) : TarskiSet.{u} :=
  sep (ZFMISC_1.bool (ZFMISC_1.product I (TARSKI.union (RELAT_1.rng (MBOOLEAN.msBool I M)))))
    (fun x => PBOOLE.isManySortedSubset I M x)

/-- CLOSURE2:def 1 characterization: x ∈ Bool I M ↔ isManySortedSubset I M x. -/
theorem def1 {I M x : TarskiSet.{u}} (hM : PBOOLE.isManySortedSet I M) :
    x ∈ Bool I M ↔ PBOOLE.isManySortedSubset I M x := by
  refine ⟨fun h => (mem_sep_iff.mp h).2, fun hx => mem_sep_iff.mpr ⟨?_, hx⟩⟩
  refine (ZFMISC_1.def1 _ _).mpr fun p hp => ?_
  have hrel : RELAT_1.isRelation x := hx.1.1.1
  obtain ⟨a, b, rfl⟩ := hrel p hp
  have haDom : a ∈ RELAT_1.dom x := (RELAT_1.dom_iff x a).mpr ⟨b, hp⟩
  have haI : a ∈ I := hx.1.2 ▸ haDom
  have hbMem : b ∈ TARSKI.union (RELAT_1.rng (MBOOLEAN.msBool I M)) := by
    have hne : I ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty a (h ▸ haI)
    have hbRng : b ∈ RELAT_1.rng x := (RELAT_1.rng_iff x b).mpr ⟨a, hp⟩
    exact th2 hne hM hx b hbRng
  exact ZFMISC_1.th87.mpr ⟨haI, hbMem⟩

theorem def1_uniq {I M B : TarskiSet.{u}} (hM : PBOOLE.isManySortedSet I M)
    (hB : ∀ x, x ∈ B ↔ PBOOLE.isManySortedSubset I M x) : B = Bool I M :=
  set_eq fun x => (hB x).trans (def1 hM).symm

/-- Cluster registration: Bool M is non-empty, functional, and with_common_domain. -/
theorem Bool_isNonEmpty {I M : TarskiSet.{u}} (hM : PBOOLE.isManySortedSet I M) :
    Bool I M ≠ (∅ : TarskiSet.{u}) := fun h => by
  have hMsub : PBOOLE.isManySortedSubset I M M := ⟨hM, PBOOLE.msSub_refl I M⟩
  exact not_mem_empty M (h ▸ (def1 hM).mpr hMsub)

theorem Bool_isFunctional {I M : TarskiSet.{u}} (hM : PBOOLE.isManySortedSet I M) :
    FUNCT_1.isFunctional (Bool I M) :=
  fun _ hx => ((def1 hM).mp hx).1.1

theorem Bool_withCommonDomain {I M : TarskiSet.{u}} (hM : PBOOLE.isManySortedSet I M) :
    CARD_3.withCommonDomain (Bool I M) :=
  (CARD_3.def10 _).mpr fun _f _g _ _ hf hg => by
    have hfM := (def1 hM).mp hf
    have hgM := (def1 hM).mp hg
    exact hfM.1.2.trans hgM.1.2.symm

/-- CLOSURE2:mode SubsetFamily of M — a subset of Bool M. -/
def isSubsetFamily (I M SF : TarskiSet.{u}) : Prop :=
  SF ⊆ Bool I M

theorem Bool_isSubsetFamily (I M : TarskiSet.{u}) : isSubsetFamily I M (Bool I M) :=
  fun _ h => h

theorem exists_nonEmpty_functional_wcd_SubsetFamily {I M : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) :
    ∃ SF, isSubsetFamily I M SF ∧ SF ≠ (∅ : TarskiSet.{u}) ∧
      FUNCT_1.isFunctional SF ∧ CARD_3.withCommonDomain SF :=
  ⟨Bool I M, Bool_isSubsetFamily I M, Bool_isNonEmpty hM,
    Bool_isFunctional hM, Bool_withCommonDomain hM⟩

theorem exists_empty_finite_SubsetFamily (I M : TarskiSet.{u}) :
    ∃ SF, isSubsetFamily I M SF ∧ SF = (∅ : TarskiSet.{u}) ∧ FINSET_1.isFinite SF :=
  ⟨∅, XBOOLE_1.th2, rfl, FINSET_1.empty_isFinite⟩

theorem subsetFamily_mem_isManySortedSubset {I M SF x : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hSF : isSubsetFamily I M SF) (hx : x ∈ SF) :
    PBOOLE.isManySortedSubset I M x :=
  (def1 hM).mp (hSF x hx)

theorem subsetFamily_isFunctional {I M SF : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hSF : isSubsetFamily I M SF) :
    FUNCT_1.isFunctional SF :=
  fun _ hx => (subsetFamily_mem_isManySortedSubset hM hSF hx).1.1

theorem subsetFamily_withCommonDomain {I M SF : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hSF : isSubsetFamily I M SF) :
    CARD_3.withCommonDomain SF :=
  (CARD_3.def10 _).mpr fun _f _g _ _ hf hg =>
    (subsetFamily_mem_isManySortedSubset hM hSF hf).1.2.trans
      (subsetFamily_mem_isManySortedSubset hM hSF hg).1.2.symm

/-- CLOSURE2:3 (Th3, cf. MSSUBFAM:34): SF ∪ SG is a SubsetFamily of M. -/
theorem th3 {I M SF SG : TarskiSet.{u}}
    (hSF : isSubsetFamily I M SF) (hSG : isSubsetFamily I M SG) :
    isSubsetFamily I M (SF ∪ SG) :=
  XBOOLE_1.th8 hSF hSG

/-- CLOSURE2:4 (unlabeled, cf. MSSUBFAM:35): SF ∩ SG is a SubsetFamily of M. -/
theorem th4 {I M SF SG : TarskiSet.{u}}
    (hSF : isSubsetFamily I M SF) (_hSG : isSubsetFamily I M SG) :
    isSubsetFamily I M (SF ∩ SG) :=
  XBOOLE_1.th1 XBOOLE_1.th17 hSF

/-- CLOSURE2:5 (unlabeled, cf. MSSUBFAM:36): SF \ x is a SubsetFamily of M. -/
theorem th5 {I M SF x : TarskiSet.{u}}
    (hSF : isSubsetFamily I M SF) :
    isSubsetFamily I M (SF \ x) :=
  XBOOLE_1.th1 XBOOLE_1.th36 hSF

/-- CLOSURE2:6 (unlabeled, cf. MSSUBFAM:37): SF ⊕ SG is a SubsetFamily of M. -/
theorem th6 {I M SF SG : TarskiSet.{u}}
    (hSF : isSubsetFamily I M SF) (hSG : isSubsetFamily I M SG) :
    isSubsetFamily I M (((SF \ SG) ∪ (SG \ SF))) :=
  th3 (th5 hSF) (th5 hSG)

/-- CLOSURE2:7 (Th7, cf. MSSUBFAM:38): A ⊆' M → {A} is a SubsetFamily of M. -/
theorem th7 {I M A : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hA : PBOOLE.isManySortedSet I A)
    (hAM : PBOOLE.msSub I A M) :
    isSubsetFamily I M (TARSKI.singleton A) := fun x hx => by
  rw [singleton_iff.mp hx]
  exact (def1 hM).mpr ⟨hA, hAM⟩

/-- CLOSURE2:8 (Th8, cf. MSSUBFAM:39): A ⊆' M ∧ B ⊆' M → {A, B} is a SubsetFamily of M. -/
theorem th8 {I M A B : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M)
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet I B)
    (hAM : PBOOLE.msSub I A M) (hBM : PBOOLE.msSub I B M) :
    isSubsetFamily I M (TARSKI.upair A B) := fun x hx => by
  rcases upair_iff.mp hx with rfl | rfl
  · exact (def1 hM).mpr ⟨hA, hAM⟩
  · exact (def1 hM).mpr ⟨hB, hBM⟩

/-- CLOSURE2:9 (Th9): For E, T ∈ Bool M, E ∩' T ∈ Bool M. -/
theorem th9 {I M E T : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hE : E ∈ Bool I M) (_hT : T ∈ Bool I M) :
    PBOOLE.msInter I E T ∈ Bool I M := by
  have hEM := (def1 hM).mp hE
  refine (def1 hM).mpr ⟨PBOOLE.msInter_isManySortedSet I E T, fun i hi => ?_⟩
  rw [PBOOLE.def5 hi]
  exact XBOOLE_1.th1 XBOOLE_1.th17 (hEM.2 i hi)

/-- CLOSURE2:10 (Th10): For E, T ∈ Bool M, E ∪' T ∈ Bool M. -/
theorem th10 {I M E T : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hE : E ∈ Bool I M) (hT : T ∈ Bool I M) :
    PBOOLE.msUnion I E T ∈ Bool I M := by
  have hEM := (def1 hM).mp hE
  have hTM := (def1 hM).mp hT
  refine (def1 hM).mpr ⟨PBOOLE.msUnion_isManySortedSet I E T, fun i hi => ?_⟩
  rw [PBOOLE.def4 hi]
  exact XBOOLE_1.th8 (hEM.2 i hi) (hTM.2 i hi)

/-- CLOSURE2:11 (unlabeled): For E ∈ Bool M and A : ManySortedSet I, E \' A ∈ Bool M. -/
theorem th11 {I M E A : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hE : E ∈ Bool I M) :
    PBOOLE.msDiff I E A ∈ Bool I M := by
  have hEM := (def1 hM).mp hE
  refine (def1 hM).mpr ⟨PBOOLE.msDiff_isManySortedSet I E A, fun i hi => ?_⟩
  rw [PBOOLE.def6 hi]
  exact XBOOLE_1.th1 XBOOLE_1.th36 (hEM.2 i hi)

/-- CLOSURE2:12 (unlabeled): For E, T ∈ Bool M, E ⊕' T ∈ Bool M. -/
theorem th12 {I M E T : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hE : E ∈ Bool I M) (hT : T ∈ Bool I M) :
    PBOOLE.msSymDiff I E T ∈ Bool I M := by
  have hEM := (def1 hM).mp hE
  have hTM := (def1 hM).mp hT
  refine (def1 hM).mpr ⟨PBOOLE.msSymDiff_isManySortedSet I E T, fun i hi => ?_⟩
  change FUNCT_1.apply (PBOOLE.msUnion I (PBOOLE.msDiff I E T) (PBOOLE.msDiff I T E)) i ⊆ FUNCT_1.apply M i
  rw [PBOOLE.def4 hi, PBOOLE.def6 hi, PBOOLE.def6 hi]
  exact XBOOLE_1.th8
    (XBOOLE_1.th1 XBOOLE_1.th36 (hEM.2 i hi))
    (XBOOLE_1.th1 XBOOLE_1.th36 (hTM.2 i hi))

/-! ## |.S.| and |:S:| (Def2–Def3, Th13–Th25) -/

noncomputable def domSet (S : TarskiSet.{u}) : TarskiSet.{u} :=
  replace (fun x => RELAT_1.dom x) S

theorem mem_domSet {S d : TarskiSet.{u}} :
    d ∈ domSet S ↔ ∃ x, x ∈ S ∧ RELAT_1.dom x = d := by
  simpa [domSet] using mem_replace (f := fun x => RELAT_1.dom x) (X := S) (y := d)

noncomputable def evalSet (S i : TarskiSet.{u}) : TarskiSet.{u} :=
  replace (fun x => FUNCT_1.apply x i) S

theorem mem_evalSet {S i y : TarskiSet.{u}} :
    y ∈ evalSet S i ↔ ∃ x, x ∈ S ∧ FUNCT_1.apply x i = y := by
  simpa [evalSet] using mem_replace (f := fun x => FUNCT_1.apply x i) (X := S) (y := y)

/-- CLOSURE2:def 2 (Def2): |. S .|, for a functional set S. -/
noncomputable def absSet (S : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable
  if S = (∅ : TarskiSet.{u}) then ∅
  else PBOOLE.msLambda (SETFAM_1.meet (domSet S)) (fun i => evalSet S i)

theorem absSet_isFunction (S : TarskiSet.{u}) : FUNCT_1.isFunction (absSet S) := by
  unfold absSet
  by_cases h : S = (∅ : TarskiSet.{u})
  · simp [h]
    exact ⟨fun p hp => False.elim (not_mem_empty p hp),
           fun _ _ _ hp _ => False.elim (not_mem_empty _ hp)⟩
  · simp [h]; exact (PBOOLE.msLambda_isManySortedSet _ _).1

theorem absSet_empty : absSet (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  unfold absSet; simp

theorem absSet_dom {S : TarskiSet.{u}} (hne : S ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.dom (absSet S) = SETFAM_1.meet (domSet S) := by
  unfold absSet; simp [hne, (PBOOLE.msLambda_isManySortedSet _ _).2]

theorem absSet_apply {S i : TarskiSet.{u}} (hne : S ≠ (∅ : TarskiSet.{u}))
    (hi : i ∈ RELAT_1.dom (absSet S)) :
    FUNCT_1.apply (absSet S) i = evalSet S i := by
  rw [absSet_dom hne] at hi
  unfold absSet; simp [hne, PBOOLE.msLambda_apply _ hi]

/-- CLOSURE2:def 2 characterization. -/
theorem def2 {S : TarskiSet.{u}} (hne : S ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.dom (absSet S) = SETFAM_1.meet (domSet S) ∧
      ∀ i, i ∈ RELAT_1.dom (absSet S) → FUNCT_1.apply (absSet S) i = evalSet S i :=
  ⟨absSet_dom hne, fun _ hi => absSet_apply hne hi⟩

theorem def2_uniq {S f : TarskiSet.{u}} (hne : S ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_1.isFunction f)
    (hdom : RELAT_1.dom f = SETFAM_1.meet (domSet S))
    (happ : ∀ i, i ∈ RELAT_1.dom f → FUNCT_1.apply f i = evalSet S i) :
    f = absSet S :=
  FUNCT_1.th2 hf (absSet_isFunction S) (hdom.trans (absSet_dom hne).symm) fun i hi => by
    rw [happ i hi, absSet_apply hne (absSet_dom hne ▸ hdom ▸ hi)]

/-- CLOSURE2:13 (Th13): For nonempty SF : SubsetFamily M, dom |.SF.| = I. -/
theorem th13 {I M SF : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hSF : isSubsetFamily I M SF)
    (hne : SF ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.dom (absSet SF) = I := by
  rw [absSet_dom hne]
  have hEq : domSet SF = TARSKI.singleton I := by
    refine set_eq fun d => ?_
    rw [mem_domSet, singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (subsetFamily_mem_isManySortedSubset hM hSF hx).1.2
    · rintro rfl
      obtain ⟨x, hx⟩ := XBOOLE_0.th7 hne
      exact ⟨x, hx, (subsetFamily_mem_isManySortedSubset hM hSF hx).1.2⟩
  rw [hEq, SETFAM_1.th10]

/-- CLOSURE2:def 3 (Def3): |: S :| for a SubsetFamily S of M. -/
noncomputable def absMS (I S : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable
  if S = (∅ : TarskiSet.{u}) then PBOOLE.msEmpty I
  else absSet S

theorem absMS_empty (I : TarskiSet.{u}) : absMS I (∅ : TarskiSet.{u}) = PBOOLE.msEmpty I := by
  unfold absMS; simp

theorem absMS_nonempty {I S : TarskiSet.{u}} (hne : S ≠ (∅ : TarskiSet.{u})) :
    absMS I S = absSet S := by
  unfold absMS; simp [hne]

theorem absMS_isManySortedSet {I M SF : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hSF : isSubsetFamily I M SF) :
    PBOOLE.isManySortedSet I (absMS I SF) := by
  by_cases h : SF = (∅ : TarskiSet.{u})
  · rw [h, absMS_empty]; exact PBOOLE.msEmpty_isManySortedSet I
  · rw [absMS_nonempty h]; exact ⟨absSet_isFunction SF, th13 hM hSF h⟩

/-- Cluster registration: for empty S, |:S:| is empty-yielding. -/
theorem absMS_empty_isEmptyYieldingSet (I : TarskiSet.{u}) :
    RELAT_1.isEmptyYieldingSet (absMS I (∅ : TarskiSet.{u})) := by
  rw [absMS_empty]; exact PBOOLE.msEmpty_isEmptyYieldingSet I

/-- CLOSURE2:14 (Th14): For nonempty SF : SubsetFamily M and i ∈ I,
    |:SF:|.i = { x.i | x ∈ SF }. -/
theorem th14 {I M SF i : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hSF : isSubsetFamily I M SF)
    (hne : SF ≠ (∅ : TarskiSet.{u})) (hi : i ∈ I) :
    FUNCT_1.apply (absMS I SF) i = evalSet SF i := by
  rw [absMS_nonempty hne]
  exact absSet_apply hne ((th13 hM hSF hne).symm ▸ hi)

theorem mem_absMS_apply {I M SF i y : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hSF : isSubsetFamily I M SF)
    (hne : SF ≠ (∅ : TarskiSet.{u})) (hi : i ∈ I) :
    y ∈ FUNCT_1.apply (absMS I SF) i ↔ ∃ x, x ∈ SF ∧ FUNCT_1.apply x i = y := by
  rw [th14 hM hSF hne hi, mem_evalSet]

/-- Cluster registration: for nonempty SF : SubsetFamily M, |:SF:| is non-empty (no empty fiber). -/
theorem absMS_isNonEmpty {I M SF : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hSF : isSubsetFamily I M SF)
    (hne : SF ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.isEmptyYielding (absMS I SF) := by
  have hMS := absMS_isManySortedSet hM hSF
  intro h0
  obtain ⟨i, hiDom, hiEq⟩ := (FUNCT_1.def3 hMS.1.2).mp h0
  have hiI : i ∈ I := hMS.2 ▸ hiDom
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hne
  have hMem : FUNCT_1.apply x i ∈ FUNCT_1.apply (absMS I SF) i :=
    (mem_absMS_apply hM hSF hne hiI).mpr ⟨x, hx, rfl⟩
  exact not_mem_empty _ (hiEq ▸ hMem)

/-- CLOSURE2:15 (Th15): dom |.{f}.| = dom f. -/
theorem th15 (f : TarskiSet.{u}) :
    RELAT_1.dom (absSet (TARSKI.singleton f)) = RELAT_1.dom f := by
  have hne : TARSKI.singleton f ≠ (∅ : TarskiSet.{u}) :=
    fun h => not_mem_empty f (h ▸ singleton_iff.mpr rfl)
  rw [absSet_dom hne]
  have hEq : domSet (TARSKI.singleton f) = TARSKI.singleton (RELAT_1.dom f) := by
    refine set_eq fun d => ?_
    rw [mem_domSet, singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [singleton_iff.mp hx]
    · rintro rfl; exact ⟨f, singleton_iff.mpr rfl, rfl⟩
  rw [hEq, SETFAM_1.th10]

/-- CLOSURE2:16 (unlabeled): dom |.{f, f1}.| = dom f ∩ dom f1. -/
theorem th16 (f f1 : TarskiSet.{u}) :
    RELAT_1.dom (absSet (TARSKI.upair f f1)) = RELAT_1.dom f ∩ RELAT_1.dom f1 := by
  have hne : TARSKI.upair f f1 ≠ (∅ : TarskiSet.{u}) :=
    fun h => not_mem_empty f (h ▸ upair_iff.mpr (Or.inl rfl))
  rw [absSet_dom hne]
  have hEq : domSet (TARSKI.upair f f1) = TARSKI.upair (RELAT_1.dom f) (RELAT_1.dom f1) := by
    refine set_eq fun d => ?_
    rw [mem_domSet, upair_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases upair_iff.mp hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨f, upair_iff.mpr (Or.inl rfl), rfl⟩
      · exact ⟨f1, upair_iff.mpr (Or.inr rfl), rfl⟩
  rw [hEq, SETFAM_1.th11]

/-- CLOSURE2:17 (Th17): i ∈ dom f → |.{f}.|.i = {f.i}. -/
theorem th17 {f i : TarskiSet.{u}} (hi : i ∈ RELAT_1.dom f) :
    FUNCT_1.apply (absSet (TARSKI.singleton f)) i = TARSKI.singleton (FUNCT_1.apply f i) := by
  have hne : TARSKI.singleton f ≠ (∅ : TarskiSet.{u}) :=
    fun h => not_mem_empty f (h ▸ singleton_iff.mpr rfl)
  rw [absSet_apply hne ((th15 f).symm ▸ hi)]
  refine set_eq fun y => ?_
  rw [mem_evalSet, singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩; rw [singleton_iff.mp hx]
  · rintro rfl; exact ⟨f, singleton_iff.mpr rfl, rfl⟩

/-- CLOSURE2:18 (unlabeled): i ∈ I ∧ SF = {f} → |:SF:|.i = {f.i}. -/
theorem th18 {I M SF f i : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hSF : isSubsetFamily I M SF)
    (hi : i ∈ I) (hEq : SF = TARSKI.singleton f) :
    FUNCT_1.apply (absMS I SF) i = TARSKI.singleton (FUNCT_1.apply f i) := by
  subst hEq
  have hne : TARSKI.singleton f ≠ (∅ : TarskiSet.{u}) :=
    fun h => not_mem_empty f (h ▸ singleton_iff.mpr rfl)
  rw [absMS_nonempty hne]
  have hfM := subsetFamily_mem_isManySortedSubset hM hSF (singleton_iff.mpr rfl)
  exact th17 (hfM.1.2.symm ▸ hi)

/-- CLOSURE2:19 (Th19): i ∈ dom |.{f, f1}.| → |.{f, f1}.|.i = {f.i, f1.i}. -/
theorem th19 {f f1 i : TarskiSet.{u}} (hi : i ∈ RELAT_1.dom (absSet (TARSKI.upair f f1))) :
    FUNCT_1.apply (absSet (TARSKI.upair f f1)) i =
      TARSKI.upair (FUNCT_1.apply f i) (FUNCT_1.apply f1 i) := by
  have hne : TARSKI.upair f f1 ≠ (∅ : TarskiSet.{u}) :=
    fun h => not_mem_empty f (h ▸ upair_iff.mpr (Or.inl rfl))
  rw [absSet_apply hne hi]
  refine set_eq fun y => ?_
  rw [mem_evalSet, upair_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases upair_iff.mp hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨f, upair_iff.mpr (Or.inl rfl), rfl⟩
    · exact ⟨f1, upair_iff.mpr (Or.inr rfl), rfl⟩

/-- CLOSURE2:20 (Th20): i ∈ I ∧ SF = {f, f1} → |:SF:|.i = {f.i, f1.i}. -/
theorem th20 {I M SF f f1 i : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hSF : isSubsetFamily I M SF)
    (hi : i ∈ I) (hEq : SF = TARSKI.upair f f1) :
    FUNCT_1.apply (absMS I SF) i = TARSKI.upair (FUNCT_1.apply f i) (FUNCT_1.apply f1 i) := by
  subst hEq
  have hne : TARSKI.upair f f1 ≠ (∅ : TarskiSet.{u}) :=
    fun h => not_mem_empty f (h ▸ upair_iff.mpr (Or.inl rfl))
  rw [absMS_nonempty hne]
  exact th19 ((th13 hM hSF hne).symm ▸ hi)

/-- Redefinition: |:SF:| is an MSSubsetFamily of M. -/
theorem absMS_isMSSubsetFamily {I M SF : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hSF : isSubsetFamily I M SF) :
    MSSUBFAM.isMSSubsetFamily I M (absMS I SF) := by
  refine ⟨absMS_isManySortedSet hM hSF, fun i hi => ?_⟩
  rw [MBOOLEAN.def1 hi]
  by_cases h : SF = (∅ : TarskiSet.{u})
  · rw [h, absMS_empty, PBOOLE.th5]; exact XBOOLE_1.th2
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (mem_absMS_apply hM hSF h hi).mp hy
    exact (ZFMISC_1.def1 _ _).mpr ((subsetFamily_mem_isManySortedSubset hM hSF hx).2 i hi)

/-- CLOSURE2:21 (Th21): A ∈ SF → A ∈' |:SF:|. -/
theorem th21 {I M SF A : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hSF : isSubsetFamily I M SF) (hA : A ∈ SF) :
    PBOOLE.msMem I A (absMS I SF) := fun i hi => by
  have hne : SF ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty A (h ▸ hA)
  exact (mem_absMS_apply hM hSF hne hi).mpr ⟨A, hA, rfl⟩

/-- CLOSURE2:22 (Th22): SF = {A, B} → union |:SF:| = A ∪' B. -/
theorem th22 {I M SF A B : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hSF : isSubsetFamily I M SF)
    (hEq : SF = TARSKI.upair A B) :
    MBOOLEAN.msUnion I (absMS I SF) = PBOOLE.msUnion I A B := by
  refine ms_eq (MBOOLEAN.msUnion_isManySortedSet I _) (PBOOLE.msUnion_isManySortedSet I A B) fun i hi => ?_
  rw [MBOOLEAN.def2 hi, PBOOLE.def4 hi, th20 hM hSF hi hEq, ZFMISC_1.th75]

/-- CLOSURE2:23 (Th23, cf. SETFAM_1:12): SF = {E, T} → meet |:SF:| = E ∩' T. -/
theorem th23 {I M SF E T : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hSF : isSubsetFamily I M SF)
    (hEq : SF = TARSKI.upair E T) :
    MSSUBFAM.msMeet I M (absMS I SF) = PBOOLE.msInter I E T := by
  refine ms_eq (MSSUBFAM.msMeet_isManySortedSet I M _) (PBOOLE.msInter_isManySortedSet I E T) fun i hi => ?_
  rw [MSSUBFAM.def1 hi, PBOOLE.def5 hi, th20 hM hSF hi hEq]
  have hne : TARSKI.upair (FUNCT_1.apply E i) (FUNCT_1.apply T i) ≠ (∅ : TarskiSet.{u}) :=
    fun h => not_mem_empty _ (h ▸ upair_iff.mpr (Or.inl rfl))
  rw [SETFAM_1.def9 hne, SETFAM_1.th11]

/-- CLOSURE2:24 (Th24, cf. MSSUBFAM:4): If Z ⊆' M and ∀ Z1 ∈ SF, Z ⊆' Z1,
    then Z ⊆' meet |:SF:|. -/
theorem th24 {I M SF Z : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hSF : isSubsetFamily I M SF)
    (hZ : PBOOLE.isManySortedSubset I M Z)
    (hall : ∀ Z1, Z1 ∈ SF → PBOOLE.msSub I Z Z1) :
    PBOOLE.msSub I Z (MSSUBFAM.msMeet I M (absMS I SF)) := fun i hi => by
  rw [MSSUBFAM.def1 hi]
  by_cases h : SF = (∅ : TarskiSet.{u})
  · rw [h, absMS_empty, PBOOLE.th5, SETFAM_1.def9_empty]
    exact hZ.2 i hi
  · have hne : FUNCT_1.apply (absMS I SF) i ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨x, hx⟩ := XBOOLE_0.th7 h
      exact fun he => not_mem_empty _ (he ▸ (mem_absMS_apply hM hSF h hi).mpr ⟨x, hx, rfl⟩)
    rw [SETFAM_1.def9 hne]
    refine SETFAM_1.th5 hne fun y hy => ?_
    obtain ⟨Z1, hZ1, rfl⟩ := (mem_absMS_apply hM hSF h hi).mp hy
    exact hall Z1 hZ1 i hi

/-- CLOSURE2:25 (unlabeled): |: Bool M :| = bool M. -/
theorem th25 {I M : TarskiSet.{u}} (hM : PBOOLE.isManySortedSet I M) :
    absMS I (Bool I M) = MBOOLEAN.msBool I M := by
  have hSF := Bool_isSubsetFamily I M
  have hne := Bool_isNonEmpty hM
  refine ms_eq (absMS_isManySortedSet hM hSF) (MBOOLEAN.msBool_isManySortedSet I M) fun i hi => ?_
  rw [MBOOLEAN.def1 hi]
  refine set_eq fun y => ?_
  rw [mem_absMS_apply hM hSF hne hi, ZFMISC_1.def1]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ((def1 hM).mp hx).2 i hi
  · intro hyM
    let f := PBOOLE.msLambda I (fun j => letI := Classical.propDecidable; if j = i then y else ∅)
    have hfMS : PBOOLE.isManySortedSet I f := PBOOLE.msLambda_isManySortedSet I _
    have hfSub : PBOOLE.isManySortedSubset I M f := by
      refine ⟨hfMS, fun j hj => ?_⟩
      change FUNCT_1.apply (PBOOLE.msLambda I _) j ⊆ FUNCT_1.apply M j
      rw [PBOOLE.msLambda_apply _ hj]
      by_cases hji : j = i
      · subst hji; simp [hyM]
      · simp [hji]; exact XBOOLE_1.th2
    refine ⟨f, (def1 hM).mpr hfSub, ?_⟩
    change FUNCT_1.apply (PBOOLE.msLambda I _) i = y
    rw [PBOOLE.msLambda_apply _ hi]; simp

/-! ## SubsetFamily Attributes (Def4–Def9, Cluster Registrations) -/

/-- CLOSURE2:def 4 (unlabeled): IT is additive. -/
def isAdditive (I IT : TarskiSet.{u}) : Prop :=
  ∀ A B, A ∈ IT → B ∈ IT → PBOOLE.msUnion I A B ∈ IT

/-- CLOSURE2:def 5 (Def5): IT is absolutely-additive. -/
def isAbsolutelyAdditive (I M IT : TarskiSet.{u}) : Prop :=
  ∀ F, isSubsetFamily I M F → F ⊆ IT → MBOOLEAN.msUnion I (absMS I F) ∈ IT

/-- CLOSURE2:def 6 (unlabeled): IT is multiplicative. -/
def isMultiplicative (I IT : TarskiSet.{u}) : Prop :=
  ∀ A B, A ∈ IT → B ∈ IT → PBOOLE.msInter I A B ∈ IT

/-- CLOSURE2:def 7 (Def7): IT is absolutely-multiplicative. -/
def isAbsolutelyMultiplicative (I M IT : TarskiSet.{u}) : Prop :=
  ∀ F, isSubsetFamily I M F → F ⊆ IT → MSSUBFAM.msMeet I M (absMS I F) ∈ IT

/-- CLOSURE2:def 8 (Def8): IT is properly-upper-bound. -/
def isProperlyUpperBound (M IT : TarskiSet.{u}) : Prop :=
  M ∈ IT

/-- CLOSURE2:def 9 (Def9): IT is properly-lower-bound. -/
def isProperlyLowerBound (I IT : TarskiSet.{u}) : Prop :=
  PBOOLE.msEmpty I ∈ IT

/-- Cluster registration: Bool M has all 6 subset-family attributes. -/
theorem Bool_all_attrs {I M : TarskiSet.{u}} (hM : PBOOLE.isManySortedSet I M) :
    isAdditive I (Bool I M) ∧
    isAbsolutelyAdditive I M (Bool I M) ∧
    isMultiplicative I (Bool I M) ∧
    isAbsolutelyMultiplicative I M (Bool I M) ∧
    isProperlyUpperBound M (Bool I M) ∧
    isProperlyLowerBound I (Bool I M) := by
  refine ⟨fun _ _ hA hB => th10 hM hA hB, ?_, fun _ _ hA hB => th9 hM hA hB, ?_, ?_, ?_⟩
  · intro F hF _
    refine (def1 hM).mpr ⟨MBOOLEAN.msUnion_isManySortedSet I _, fun i hi => ?_⟩
    exact MSSUBFAM.th40 (absMS_isMSSubsetFamily hM hF) i hi
  · intro F hF _
    exact (def1 hM).mpr (MSSUBFAM.msMeet_isManySortedSubset (absMS_isMSSubsetFamily hM hF))
  · exact (def1 hM).mpr ⟨hM, PBOOLE.msSub_refl I M⟩
  · exact (def1 hM).mpr ⟨PBOOLE.msEmpty_isManySortedSet I, fun i hi => by rw [PBOOLE.th5]; exact XBOOLE_1.th2⟩

/-- Cluster registration: absolutely-additive → additive. -/
theorem absolutelyAdditive_isAdditive {I M IT : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hIT : isSubsetFamily I M IT)
    (h : isAbsolutelyAdditive I M IT) : isAdditive I IT := by
  intro A B hA hB
  have hF : isSubsetFamily I M (TARSKI.upair A B) := fun x hx => by
    rcases upair_iff.mp hx with rfl | rfl
    · exact hIT _ hA
    · exact hIT _ hB
  have hFsub : TARSKI.upair A B ⊆ IT := fun x hx => by
    rcases upair_iff.mp hx with rfl | rfl
    · exact hA
    · exact hB
  have hU := h (TARSKI.upair A B) hF hFsub
  rwa [th22 hM hF rfl] at hU

/-- Cluster registration: absolutely-multiplicative → multiplicative. -/
theorem absolutelyMultiplicative_isMultiplicative {I M IT : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hIT : isSubsetFamily I M IT)
    (h : isAbsolutelyMultiplicative I M IT) : isMultiplicative I IT := by
  intro A B hA hB
  have hF : isSubsetFamily I M (TARSKI.upair A B) := fun x hx => by
    rcases upair_iff.mp hx with rfl | rfl
    · exact hIT _ hA
    · exact hIT _ hB
  have hFsub : TARSKI.upair A B ⊆ IT := fun x hx => by
    rcases upair_iff.mp hx with rfl | rfl
    · exact hA
    · exact hB
  have hI := h (TARSKI.upair A B) hF hFsub
  rwa [th23 hM hF rfl] at hI

/-- Cluster registration: absolutely-multiplicative → properly-upper-bound. -/
theorem absolutelyMultiplicative_isProperlyUpperBound {I M IT : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M)
    (h : isAbsolutelyMultiplicative I M IT) : isProperlyUpperBound M IT := by
  have hEmpty : isSubsetFamily I M (∅ : TarskiSet.{u}) := XBOOLE_1.th2
  have hMem := h ∅ hEmpty XBOOLE_1.th2
  rwa [absMS_empty, MSSUBFAM.th41 hM rfl] at hMem

/-- Cluster registration: properly-upper-bound → non empty. -/
theorem properlyUpperBound_isNonEmpty {M IT : TarskiSet.{u}}
    (h : isProperlyUpperBound M IT) : IT ≠ (∅ : TarskiSet.{u}) :=
  fun he => not_mem_empty M (he ▸ h)

/-- Cluster registration: absolutely-additive → properly-lower-bound. -/
theorem absolutelyAdditive_isProperlyLowerBound {I M IT : TarskiSet.{u}}
    (h : isAbsolutelyAdditive I M IT) : isProperlyLowerBound I IT := by
  have hEmpty : isSubsetFamily I M (∅ : TarskiSet.{u}) := XBOOLE_1.th2
  have hMem := h ∅ hEmpty XBOOLE_1.th2
  have hEq : MBOOLEAN.msUnion I (absMS I (∅ : TarskiSet.{u})) = PBOOLE.msEmpty I := by
    refine ms_eq (MBOOLEAN.msUnion_isManySortedSet I _) (PBOOLE.msEmpty_isManySortedSet I) fun i hi => ?_
    rw [MBOOLEAN.def2 hi, absMS_empty, PBOOLE.th5, ZFMISC_1.th2]
  rwa [hEq] at hMem

/-- Cluster registration: properly-lower-bound → non empty. -/
theorem properlyLowerBound_isNonEmpty {I IT : TarskiSet.{u}}
    (h : isProperlyLowerBound I IT) : IT ≠ (∅ : TarskiSet.{u}) :=
  fun he => not_mem_empty _ (he ▸ h)

/-! ## SetOp and Attributes (Def10–Def13, Th26–Th37) -/

/-- CLOSURE2:mode SetOp of M — a function from Bool M to Bool M. -/
def isSetOp (I M f : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf f (Bool I M) (Bool I M)

theorem setOp_apply_mem {I M f x : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hf : isSetOp I M f) (hx : x ∈ Bool I M) :
    FUNCT_1.apply f x ∈ Bool I M :=
  FUNCT_2.th5 hf (Bool_isNonEmpty hM) hx

/-- CLOSURE2:def 10 (Def10): IT is reflexive. -/
def isReflexive (I M IT : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ Bool I M → PBOOLE.msSub I x (FUNCT_1.apply IT x)

/-- CLOSURE2:def 11 (Def11): IT is monotonic. -/
def isMonotonic (I M IT : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ Bool I M → y ∈ Bool I M → PBOOLE.msSub I x y →
    PBOOLE.msSub I (FUNCT_1.apply IT x) (FUNCT_1.apply IT y)

/-- CLOSURE2:def 12 (Def12): IT is idempotent. -/
def isIdempotent (I M IT : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ Bool I M → FUNCT_1.apply IT x = FUNCT_1.apply IT (FUNCT_1.apply IT x)

/-- CLOSURE2:def 13 (Def13): IT is topological. -/
def isTopological (I M IT : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ Bool I M → y ∈ Bool I M →
    FUNCT_1.apply IT (PBOOLE.msUnion I x y) =
      PBOOLE.msUnion I (FUNCT_1.apply IT x) (FUNCT_1.apply IT y)

private theorem id_isSetOp (I M : TarskiSet.{u}) : isSetOp I M (RELAT_1.id (Bool I M)) := by
  have hidSub : RELAT_1.id (Bool I M) ⊆ ZFMISC_1.product (Bool I M) (Bool I M) := by
    intro p hp
    obtain ⟨a, b, rfl⟩ := (RELAT_1.id_isRelation (Bool I M)) p hp
    have hab := (RELAT_1.def10 (Bool I M) a b).mp hp
    exact ZFMISC_1.th87.mpr ⟨hab.1, hab.2 ▸ hab.1⟩
  have hidFun : FUNCT_1.isFunction (RELAT_1.id (Bool I M)) :=
    ⟨RELAT_1.id_isRelation _, fun _ _ _ h1 h2 =>
      ((RELAT_1.def10 _ _ _).mp h1).2.symm.trans ((RELAT_1.def10 _ _ _).mp h2).2⟩
  refine ⟨⟨hidFun, hidSub⟩, fun _ => RELAT_1.th45.1, fun h0 => ?_⟩
  rw [h0]; exact set_eq fun p => ⟨fun hp => by
    obtain ⟨a, b, rfl⟩ := (RELAT_1.id_isRelation ∅) p hp
    exact False.elim (not_mem_empty a ((RELAT_1.def10 ∅ a b).mp hp).1),
    fun hp => False.elim (not_mem_empty p hp)⟩

/-- CLOSURE2:26 (cf. CLOSURE:11): id (Bool A) is a reflexive SetOp of A. -/
theorem th26 (I A : TarskiSet.{u}) :
    isSetOp I A (RELAT_1.id (Bool I A)) ∧ isReflexive I A (RELAT_1.id (Bool I A)) :=
  ⟨id_isSetOp I A, fun x hx => by rw [FUNCT_1.id_apply hx]; exact PBOOLE.msSub_refl I x⟩

/-- CLOSURE2:27 (cf. CLOSURE:12): id (Bool A) is a monotonic SetOp of A. -/
theorem th27 (I A : TarskiSet.{u}) :
    isSetOp I A (RELAT_1.id (Bool I A)) ∧ isMonotonic I A (RELAT_1.id (Bool I A)) :=
  ⟨id_isSetOp I A, fun x y hx hy hxy => by rw [FUNCT_1.id_apply hx, FUNCT_1.id_apply hy]; exact hxy⟩

/-- CLOSURE2:28 (cf. CLOSURE:13): id (Bool A) is an idempotent SetOp of A. -/
theorem th28 (I A : TarskiSet.{u}) :
    isSetOp I A (RELAT_1.id (Bool I A)) ∧ isIdempotent I A (RELAT_1.id (Bool I A)) :=
  ⟨id_isSetOp I A, fun x hx => by rw [FUNCT_1.id_apply hx, FUNCT_1.id_apply hx]⟩

/-- CLOSURE2:29 (cf. CLOSURE:15): id (Bool A) is a topological SetOp of A. -/
theorem th29 {I A : TarskiSet.{u}} (hA : PBOOLE.isManySortedSet I A) :
    isSetOp I A (RELAT_1.id (Bool I A)) ∧ isTopological I A (RELAT_1.id (Bool I A)) :=
  ⟨id_isSetOp I A, fun x y hx hy => by
    rw [FUNCT_1.id_apply (th10 hA hx hy), FUNCT_1.id_apply hx, FUNCT_1.id_apply hy]⟩

/-- Cluster registration: existence of a reflexive, monotonic, idempotent, topological SetOp. -/
theorem exists_all_attrs_SetOp {I M : TarskiSet.{u}} (hM : PBOOLE.isManySortedSet I M) :
    ∃ f, isSetOp I M f ∧ isReflexive I M f ∧ isMonotonic I M f ∧
      isIdempotent I M f ∧ isTopological I M f :=
  ⟨RELAT_1.id (Bool I M), id_isSetOp I M, (th26 I M).2, (th27 I M).2, (th28 I M).2, (th29 hM).2⟩

/-- CLOSURE2:30 (cf. CLOSURE:16): E = M ∧ g is reflexive → E = g.E. -/
theorem th30 {I M E g : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hg : isSetOp I M g)
    (hE : E = M) (hrefl : isReflexive I M g) :
    E = FUNCT_1.apply g E := by
  rw [hE]
  have hMM : M ∈ Bool I M := (Bool_all_attrs hM).2.2.2.2.1
  have hgM : FUNCT_1.apply g M ∈ Bool I M := setOp_apply_mem hM hg hMM
  exact msSub_antisymm hM ((def1 hM).mp hgM).1 (hrefl M hMM) ((def1 hM).mp hgM).2

/-- CLOSURE2:31 (cf. CLOSURE:17): If g is reflexive and ∀ X ∈ Bool M, g.X ⊆' X,
    then g is idempotent. -/
theorem th31 {I M g : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hg : isSetOp I M g)
    (hrefl : isReflexive I M g)
    (hsub : ∀ X, X ∈ Bool I M → PBOOLE.msSub I (FUNCT_1.apply g X) X) :
    isIdempotent I M g := by
  intro x hx
  have hgx : FUNCT_1.apply g x ∈ Bool I M := setOp_apply_mem hM hg hx
  have hggx : FUNCT_1.apply g (FUNCT_1.apply g x) ∈ Bool I M := setOp_apply_mem hM hg hgx
  exact msSub_antisymm ((def1 hM).mp hgx).1 ((def1 hM).mp hggx).1
    (hrefl (FUNCT_1.apply g x) hgx) (hsub (FUNCT_1.apply g x) hgx)

/-- CLOSURE2:32 (cf. CLOSURE:18): For A = E ∩' T and monotonic g,
    g.A ⊆' g.E ∩' g.T. -/
theorem th32 {I M A E T g : TarskiSet.{u}}
    (hE : E ∈ Bool I M) (hT : T ∈ Bool I M) (hA : A ∈ Bool I M)
    (hEq : A = PBOOLE.msInter I E T) (hmono : isMonotonic I M g) :
    PBOOLE.msSub I (FUNCT_1.apply g A) (PBOOLE.msInter I (FUNCT_1.apply g E) (FUNCT_1.apply g T)) := by
  have hAE : PBOOLE.msSub I A E := fun i hi => by
    rw [hEq, PBOOLE.def5 hi]; exact XBOOLE_1.th17
  have hAT : PBOOLE.msSub I A T := fun i hi => by
    rw [hEq, PBOOLE.def5 hi]; exact fun z hz => ((XBOOLE_0.def4 _ _ _).mp hz).2
  have h1 := hmono A E hA hE hAE
  have h2 := hmono A T hA hT hAT
  intro i hi
  rw [PBOOLE.def5 hi]
  exact XBOOLE_1.th19 (h1 i hi) (h2 i hi)

/-- Cluster registration: topological → monotonic for SetOp of M. -/
theorem topological_isMonotonic {I M g : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (_hg : isSetOp I M g)
    (htop : isTopological I M g) : isMonotonic I M g := by
  intro x y hx hy hxy
  have hxyEq : PBOOLE.msUnion I x y = y :=
    ms_eq (PBOOLE.msUnion_isManySortedSet I x y) ((def1 hM).mp hy).1 fun i hi => by
      rw [PBOOLE.def4 hi]; exact XBOOLE_1.th12 (hxy i hi)
  have hU := htop x y hx hy
  rw [hxyEq] at hU
  intro i hi
  rw [hU, PBOOLE.def4 hi]
  exact XBOOLE_1.th7

/-- CLOSURE2:33 (cf. CLOSURE:19): For A = E \' T and topological g,
    g.E \' g.T ⊆' g.A. -/
theorem th33 {I M A E T g : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hg : isSetOp I M g)
    (hE : E ∈ Bool I M) (hT : T ∈ Bool I M) (hA : A ∈ Bool I M)
    (hEq : A = PBOOLE.msDiff I E T) (htop : isTopological I M g) :
    PBOOLE.msSub I (PBOOLE.msDiff I (FUNCT_1.apply g E) (FUNCT_1.apply g T)) (FUNCT_1.apply g A) := by
  have hmono := topological_isMonotonic hM hg htop
  have hAT : PBOOLE.msUnion I A T ∈ Bool I M := th10 hM hA hT
  have hEAT : PBOOLE.msSub I E (PBOOLE.msUnion I A T) := fun i hi z hz => by
    rw [PBOOLE.def4 hi, hEq, PBOOLE.def6 hi]
    by_cases hT : z ∈ FUNCT_1.apply T i
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hT)
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def5 _ _ _).mpr ⟨hz, hT⟩))
  have h1 := hmono E (PBOOLE.msUnion I A T) hE hAT hEAT
  rw [htop A T hA hT] at h1
  intro i hi z hz
  rw [PBOOLE.def6 hi] at hz
  obtain ⟨hzE, hzNotT⟩ := (XBOOLE_0.def5 _ _ _).mp hz
  have h1i := h1 i hi z hzE
  rw [PBOOLE.def4 hi] at h1i
  exact ((XBOOLE_0.def3 _ _ _).mp h1i).resolve_right hzNotT

/-- Redefinition: composition of two SetOps is a SetOp (Mizar g * h = RELAT_1.comp h g). -/
noncomputable def setOpComp (h g : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.comp h g

private theorem setOp_isFunction {I M f : TarskiSet.{u}} (hf : isSetOp I M f) :
    FUNCT_1.isFunction f := hf.1.1

theorem setOpComp_isSetOp {I M h g : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hh : isSetOp I M h) (hg : isSetOp I M g) :
    isSetOp I M (setOpComp h g) := by
  have hne := Bool_isNonEmpty hM
  have hhFun := setOp_isFunction hh
  have hgFun := setOp_isFunction hg
  have hSub : setOpComp h g ⊆ ZFMISC_1.product (Bool I M) (Bool I M) := by
    intro p hp
    obtain ⟨a, c, rfl⟩ := (RELAT_1.comp_isRelation h g) p hp
    obtain ⟨b, hab, hbc⟩ := (RELAT_1.def8 h g a c).mp hp
    exact ZFMISC_1.th87.mpr ⟨(ZFMISC_1.th87.mp (hh.1.2 _ hab)).1, (ZFMISC_1.th87.mp (hg.1.2 _ hbc)).2⟩
  have hFun : FUNCT_1.isFunction (setOpComp h g) := FUNCT_1.comp_isFunction hhFun hgFun
  refine ⟨⟨hFun, hSub⟩, fun _ => ?_, fun h0 => False.elim (hne h0)⟩
  refine set_eq fun x => ?_
  constructor
  · intro hx
    obtain ⟨c, hxc⟩ := (RELAT_1.dom_iff _ x).mp hx
    exact (ZFMISC_1.th87.mp (hSub _ hxc)).1
  · intro hx
    have hxh : x ∈ RELAT_1.dom h := (hh.2.1 hne).symm ▸ hx
    have hhxB : FUNCT_1.apply h x ∈ Bool I M := setOp_apply_mem hM hh hx
    have hhxg : FUNCT_1.apply h x ∈ RELAT_1.dom g := (hg.2.1 hne).symm ▸ hhxB
    exact (RELAT_1.dom_iff _ x).mpr ⟨FUNCT_1.apply g (FUNCT_1.apply h x),
      (RELAT_1.def8 h g _ _).mpr ⟨FUNCT_1.apply h x,
        (FUNCT_1.th1 hhFun.2).mpr ⟨hxh, rfl⟩, (FUNCT_1.th1 hgFun.2).mpr ⟨hhxg, rfl⟩⟩⟩

theorem setOpComp_apply {I M h g x : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hh : isSetOp I M h) (hg : isSetOp I M g)
    (hx : x ∈ Bool I M) :
    FUNCT_1.apply (setOpComp h g) x = FUNCT_1.apply g (FUNCT_1.apply h x) :=
  FUNCT_1.th13 hh.1.1.2 hg.1.1.2 ((hh.2.1 (Bool_isNonEmpty hM)).symm ▸ hx)

/-- CLOSURE2:34 (cf. CLOSURE:21): Composition of reflexive SetOps is reflexive. -/
theorem th34 {I M h g : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hh : isSetOp I M h) (hg : isSetOp I M g)
    (hgr : isReflexive I M g) (hhr : isReflexive I M h) :
    isReflexive I M (setOpComp h g) := by
  intro x hx
  rw [setOpComp_apply hM hh hg hx]
  exact msSub_trans (hhr x hx) (hgr (FUNCT_1.apply h x) (setOp_apply_mem hM hh hx))

/-- CLOSURE2:35 (cf. CLOSURE:22): Composition of monotonic SetOps is monotonic. -/
theorem th35 {I M h g : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hh : isSetOp I M h) (hg : isSetOp I M g)
    (hgm : isMonotonic I M g) (hhm : isMonotonic I M h) :
    isMonotonic I M (setOpComp h g) := by
  intro x y hx hy hxy
  rw [setOpComp_apply hM hh hg hx, setOpComp_apply hM hh hg hy]
  exact hgm _ _ (setOp_apply_mem hM hh hx) (setOp_apply_mem hM hh hy) (hhm x y hx hy hxy)

/-- CLOSURE2:36 (cf. CLOSURE:23): If g, h are idempotent and commute, g * h is idempotent. -/
theorem th36 {I M h g : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hh : isSetOp I M h) (hg : isSetOp I M g)
    (hgi : isIdempotent I M g) (hhi : isIdempotent I M h)
    (hcomm : setOpComp h g = setOpComp g h) :
    isIdempotent I M (setOpComp h g) := by
  intro x hx
  have hhx : FUNCT_1.apply h x ∈ Bool I M := setOp_apply_mem hM hh hx
  have hghx : FUNCT_1.apply g (FUNCT_1.apply h x) ∈ Bool I M := setOp_apply_mem hM hg hhx
  have hcommAt : ∀ z, z ∈ Bool I M →
      FUNCT_1.apply g (FUNCT_1.apply h z) = FUNCT_1.apply h (FUNCT_1.apply g z) := fun z hz => by
    rw [← setOpComp_apply hM hh hg hz, hcomm, setOpComp_apply hM hg hh hz]
  rw [setOpComp_apply hM hh hg hx, setOpComp_apply hM hh hg hghx]
  have hstep : FUNCT_1.apply h (FUNCT_1.apply g (FUNCT_1.apply h x)) =
      FUNCT_1.apply g (FUNCT_1.apply h x) := by
    rw [← hcommAt (FUNCT_1.apply h x) hhx, ← hhi x hx]
  rw [hstep, ← hgi (FUNCT_1.apply h x) hhx]

/-- CLOSURE2:37 (cf. CLOSURE:25): Composition of topological SetOps is topological. -/
theorem th37 {I M h g : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hh : isSetOp I M h) (hg : isSetOp I M g)
    (hgt : isTopological I M g) (hht : isTopological I M h) :
    isTopological I M (setOpComp h g) := by
  intro x y hx hy
  rw [setOpComp_apply hM hh hg (th10 hM hx hy), setOpComp_apply hM hh hg hx,
      setOpComp_apply hM hh hg hy, hht x y hx hy,
      hgt _ _ (setOp_apply_mem hM hh hx) (setOp_apply_mem hM hh hy)]

/-! ## ClosureStr, ClosureSystem, ClosureOperator (Def14–Def23, Th38–Th42) -/

/-- CLOSURE2:struct ClosureStr over S — extends MSUALG_1.ManySorted S with a
    Family field (SubsetFamily of the Sorts). -/
structure ClosureStr (S : STRUCT_0.OneSorted.{u}) extends MSUALG_1.ManySorted S where
  Family : TarskiSet.{u}
  Family_isSubsetFamily : isSubsetFamily S.carrier Sorts Family

/-- CLOSURE2:def 14 (Def14): IT is additive. -/
def isCSAdditive {S : STRUCT_0.OneSorted.{u}} (IT : ClosureStr S) : Prop :=
  isAdditive S.carrier IT.Family

/-- CLOSURE2:def 15 (Def15): IT is absolutely-additive. -/
def isCSAbsolutelyAdditive {S : STRUCT_0.OneSorted.{u}} (IT : ClosureStr S) : Prop :=
  isAbsolutelyAdditive S.carrier IT.Sorts IT.Family

/-- CLOSURE2:def 16 (Def16): IT is multiplicative. -/
def isCSMultiplicative {S : STRUCT_0.OneSorted.{u}} (IT : ClosureStr S) : Prop :=
  isMultiplicative S.carrier IT.Family

/-- CLOSURE2:def 17 (Def17): IT is absolutely-multiplicative. -/
def isCSAbsolutelyMultiplicative {S : STRUCT_0.OneSorted.{u}} (IT : ClosureStr S) : Prop :=
  isAbsolutelyMultiplicative S.carrier IT.Sorts IT.Family

/-- CLOSURE2:def 18 (Def18): IT is properly-upper-bound. -/
def isCSProperlyUpperBound {S : STRUCT_0.OneSorted.{u}} (IT : ClosureStr S) : Prop :=
  isProperlyUpperBound IT.Sorts IT.Family

/-- CLOSURE2:def 19 (Def19): IT is properly-lower-bound. -/
def isCSProperlyLowerBound {S : STRUCT_0.OneSorted.{u}} (IT : ClosureStr S) : Prop :=
  isProperlyLowerBound S.carrier IT.Family

/-- CLOSURE2:def 20 (unlabeled): Full MS := ClosureStr (# the Sorts of MS, Bool (the Sorts of MS) #). -/
noncomputable def Full {S : STRUCT_0.OneSorted.{u}} (MS : MSUALG_1.ManySorted S) : ClosureStr S where
  toManySorted := MS
  Family := Bool S.carrier MS.Sorts
  Family_isSubsetFamily := Bool_isSubsetFamily S.carrier MS.Sorts

/-- Cluster registrations for Full MS. -/
theorem Full_all_attrs {S : STRUCT_0.OneSorted.{u}} (MS : MSUALG_1.ManySorted S) :
    isCSAdditive (Full MS) ∧
    isCSAbsolutelyAdditive (Full MS) ∧
    isCSMultiplicative (Full MS) ∧
    isCSAbsolutelyMultiplicative (Full MS) ∧
    isCSProperlyUpperBound (Full MS) ∧
    isCSProperlyLowerBound (Full MS) :=
  Bool_all_attrs MS.sorts_ms

theorem Full_isNonEmpty {S : STRUCT_0.OneSorted.{u}} {MS : MSUALG_1.ManySorted S}
    (h : MSUALG_1.isNonEmpty MS) : MSUALG_1.isNonEmpty (Full MS).toManySorted :=
  h

/-- Cluster implications for ClosureStr. -/
theorem cs_absolutelyAdditive_isAdditive {S : STRUCT_0.OneSorted.{u}} (CS : ClosureStr S)
    (h : isCSAbsolutelyAdditive CS) : isCSAdditive CS :=
  absolutelyAdditive_isAdditive CS.sorts_ms CS.Family_isSubsetFamily h

theorem cs_absolutelyMultiplicative_isMultiplicative {S : STRUCT_0.OneSorted.{u}} (CS : ClosureStr S)
    (h : isCSAbsolutelyMultiplicative CS) : isCSMultiplicative CS :=
  absolutelyMultiplicative_isMultiplicative CS.sorts_ms CS.Family_isSubsetFamily h

theorem cs_absolutelyMultiplicative_isProperlyUpperBound {S : STRUCT_0.OneSorted.{u}} (CS : ClosureStr S)
    (h : isCSAbsolutelyMultiplicative CS) : isCSProperlyUpperBound CS :=
  absolutelyMultiplicative_isProperlyUpperBound CS.sorts_ms h

theorem cs_absolutelyAdditive_isProperlyLowerBound {S : STRUCT_0.OneSorted.{u}} (CS : ClosureStr S)
    (h : isCSAbsolutelyAdditive CS) : isCSProperlyLowerBound CS :=
  absolutelyAdditive_isProperlyLowerBound h

/-- CLOSURE2:mode ClosureSystem of S — an absolutely-multiplicative ClosureStr over S. -/
def isClosureSystem {S : STRUCT_0.OneSorted.{u}} (CS : ClosureStr S) : Prop :=
  isCSAbsolutelyMultiplicative CS

/-- CLOSURE2:mode ClosureOperator of M — a reflexive, monotonic, idempotent SetOp of M. -/
def isClosureOperator (I M g : TarskiSet.{u}) : Prop :=
  isSetOp I M g ∧ isReflexive I M g ∧ isMonotonic I M g ∧ isIdempotent I M g

/-- CLOSURE2:def 21 (Def21): ClOp->ClSys g, the closure system of fixed points of g. -/
noncomputable def ClOpToClSys (S : STRUCT_0.OneSorted.{u})
    {A g : TarskiSet.{u}} (hA : PBOOLE.isManySortedSet S.carrier A) : ClosureStr S where
  Sorts := A
  sorts_ms := hA
  Family := sep (Bool S.carrier A) (fun x => FUNCT_1.apply g x = x)
  Family_isSubsetFamily := fun _ hx => (mem_sep_iff.mp hx).1

theorem mem_ClOpToClSys_Family {S : STRUCT_0.OneSorted.{u}}
    {A g x : TarskiSet.{u}} (hA : PBOOLE.isManySortedSet S.carrier A) :
    x ∈ (ClOpToClSys S (g := g) hA).Family ↔ x ∈ Bool S.carrier A ∧ FUNCT_1.apply g x = x :=
  mem_sep_iff

/-- Cluster registration: ClOp->ClSys g is absolutely-multiplicative (a ClosureSystem). -/
theorem ClOpToClSys_isClosureSystem {S : STRUCT_0.OneSorted.{u}}
    {A g : TarskiSet.{u}} (hA : PBOOLE.isManySortedSet S.carrier A)
    (hg : isClosureOperator S.carrier A g) :
    isClosureSystem (ClOpToClSys S (g := g) hA) := by
  intro F hF hFsub
  have hMeetMem : MSSUBFAM.msMeet S.carrier A (absMS S.carrier F) ∈ Bool S.carrier A :=
    (def1 hA).mpr (MSSUBFAM.msMeet_isManySortedSubset (absMS_isMSSubsetFamily hA hF))
  refine (mem_ClOpToClSys_Family hA).mpr ⟨hMeetMem, ?_⟩
  have hMeetSub := (def1 hA).mp hMeetMem
  have hgMeetMem : FUNCT_1.apply g (MSSUBFAM.msMeet S.carrier A (absMS S.carrier F)) ∈ Bool S.carrier A :=
    setOp_apply_mem hA hg.1 hMeetMem
  have hgMeetSub := (def1 hA).mp hgMeetMem
  refine msSub_antisymm hgMeetSub.1 hMeetSub.1 ?_ (hg.2.1 _ hMeetMem)
  refine th24 hA hF hgMeetSub fun Z1 hZ1 => ?_
  have hZ1Fix := (mem_ClOpToClSys_Family hA).mp (hFsub Z1 hZ1)
  have hMeetLeZ1 : PBOOLE.msSub S.carrier (MSSUBFAM.msMeet S.carrier A (absMS S.carrier F)) Z1 :=
    MSSUBFAM.th43 (th21 hA hF hZ1)
  have hMono := hg.2.2.1 _ _ hMeetMem hZ1Fix.1 hMeetLeZ1
  rwa [hZ1Fix.2] at hMono

/-- CLOSURE2:def 22 (Def22): Cl C, the closure of C in a closure system D. -/
noncomputable def clFam {S : STRUCT_0.OneSorted.{u}} (D : ClosureStr S) (C : TarskiSet.{u}) : TarskiSet.{u} :=
  sep (Bool S.carrier D.Sorts) (fun X => PBOOLE.msSub S.carrier C X ∧ X ∈ D.Family)

noncomputable def Cl {S : STRUCT_0.OneSorted.{u}} (D : ClosureStr S) (C : TarskiSet.{u}) : TarskiSet.{u} :=
  MSSUBFAM.msMeet S.carrier D.Sorts (absMS S.carrier (clFam D C))

private theorem clFam_isSubsetFamily {S : STRUCT_0.OneSorted.{u}} (D : ClosureStr S) (C : TarskiSet.{u}) :
    isSubsetFamily S.carrier D.Sorts (clFam D C) :=
  fun _ hx => (mem_sep_iff.mp hx).1

private theorem clFam_sub_Family {S : STRUCT_0.OneSorted.{u}} (D : ClosureStr S) (C : TarskiSet.{u}) :
    clFam D C ⊆ D.Family :=
  fun _ hx => (mem_sep_iff.mp hx).2.2

theorem Cl_mem_Bool {S : STRUCT_0.OneSorted.{u}} (D : ClosureStr S) (C : TarskiSet.{u}) :
    Cl D C ∈ Bool S.carrier D.Sorts :=
  (def1 D.sorts_ms).mpr
    (MSSUBFAM.msMeet_isManySortedSubset
      (absMS_isMSSubsetFamily D.sorts_ms (clFam_isSubsetFamily D C)))

theorem Cl_mem_Family {S : STRUCT_0.OneSorted.{u}} {D : ClosureStr S}
    (hD : isClosureSystem D) (C : TarskiSet.{u}) :
    Cl D C ∈ D.Family :=
  hD (clFam D C) (clFam_isSubsetFamily D C) (clFam_sub_Family D C)

/-- CLOSURE2:38 (Th38): If a ∈ D.Family and ∀ x ∈ Bool D.Sorts, f.x = Cl D x,
    then f.a = a. -/
theorem th38 {S : STRUCT_0.OneSorted.{u}} {D : ClosureStr S}
    (_hD : isClosureSystem D) {a f : TarskiSet.{u}}
    (haBool : a ∈ Bool S.carrier D.Sorts) (haFam : a ∈ D.Family)
    (hfCl : ∀ x, x ∈ Bool S.carrier D.Sorts → FUNCT_1.apply f x = Cl D x) :
    FUNCT_1.apply f a = a := by
  rw [hfCl a haBool]
  have haSub := (def1 D.sorts_ms).mp haBool
  have hClSub := (def1 D.sorts_ms).mp (Cl_mem_Bool D a)
  refine msSub_antisymm hClSub.1 haSub.1 ?_ ?_
  · have haIn : a ∈ clFam D a :=
      mem_sep_iff.mpr ⟨haBool, PBOOLE.msSub_refl S.carrier a, haFam⟩
    exact MSSUBFAM.th43 (th21 D.sorts_ms (clFam_isSubsetFamily D a) haIn)
  · exact th24 D.sorts_ms (clFam_isSubsetFamily D a) haSub fun Z1 hZ1 =>
      (mem_sep_iff.mp hZ1).2.1

/-- CLOSURE2:39 (unlabeled): If f.a = a and ∀ x ∈ Bool D.Sorts, f.x = Cl D x,
    then a ∈ D.Family. -/
theorem th39 {S : STRUCT_0.OneSorted.{u}} {D : ClosureStr S}
    (hD : isClosureSystem D) {a f : TarskiSet.{u}}
    (haBool : a ∈ Bool S.carrier D.Sorts) (hfa : FUNCT_1.apply f a = a)
    (hfCl : ∀ x, x ∈ Bool S.carrier D.Sorts → FUNCT_1.apply f x = Cl D x) :
    a ∈ D.Family := by
  rw [← hfa, hfCl a haBool]
  exact Cl_mem_Family hD a

/-- CLOSURE2:40 (Th40): If ∀ x ∈ Bool D.Sorts, f.x = Cl D x,
    then f is reflexive, monotonic, and idempotent. -/
theorem th40 {S : STRUCT_0.OneSorted.{u}} {D : ClosureStr S}
    (hD : isClosureSystem D) {f : TarskiSet.{u}}
    (hfCl : ∀ x, x ∈ Bool S.carrier D.Sorts → FUNCT_1.apply f x = Cl D x) :
    isReflexive S.carrier D.Sorts f ∧
    isMonotonic S.carrier D.Sorts f ∧
    isIdempotent S.carrier D.Sorts f := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [hfCl x hx]
    exact th24 D.sorts_ms (clFam_isSubsetFamily D x)
      ((def1 D.sorts_ms).mp hx) fun Z1 hZ1 => (mem_sep_iff.mp hZ1).2.1
  · intro x y hx hy hxy
    rw [hfCl x hx, hfCl y hy]
    have hSub : clFam D y ⊆ clFam D x := fun Z hZ => by
      obtain ⟨hZB, hyZ, hZF⟩ := mem_sep_iff.mp hZ
      exact mem_sep_iff.mpr ⟨hZB, msSub_trans hxy hyZ, hZF⟩
    have hClxSub := (def1 D.sorts_ms).mp (Cl_mem_Bool D x)
    exact th24 D.sorts_ms (clFam_isSubsetFamily D y) hClxSub fun Z1 hZ1 =>
      MSSUBFAM.th43 (th21 D.sorts_ms (clFam_isSubsetFamily D x) (hSub Z1 hZ1))
  · intro x hx
    have hfxBool : FUNCT_1.apply f x ∈ Bool S.carrier D.Sorts := by
      rw [hfCl x hx]; exact Cl_mem_Bool D x
    have hfxFam : FUNCT_1.apply f x ∈ D.Family := by
      rw [hfCl x hx]; exact Cl_mem_Family hD x
    exact (th38 hD hfxBool hfxFam hfCl).symm

/-- CLOSURE2:def 23 (Def23): ClSys->ClOp D, the closure operator induced by D. -/
noncomputable def ClSysToClOp {S : STRUCT_0.OneSorted.{u}} (D : ClosureStr S) : TarskiSet.{u} :=
  PBOOLE.msLambda (Bool S.carrier D.Sorts) (fun x => Cl D x)

theorem def23 {S : STRUCT_0.OneSorted.{u}} (D : ClosureStr S) {x : TarskiSet.{u}}
    (hx : x ∈ Bool S.carrier D.Sorts) :
    FUNCT_1.apply (ClSysToClOp D) x = Cl D x :=
  PBOOLE.msLambda_apply _ hx

theorem ClSysToClOp_isSetOp {S : STRUCT_0.OneSorted.{u}} (D : ClosureStr S) :
    isSetOp S.carrier D.Sorts (ClSysToClOp D) := by
  have hMS := PBOOLE.msLambda_isManySortedSet (Bool S.carrier D.Sorts) (fun x => Cl D x)
  have hSub : ClSysToClOp D ⊆ ZFMISC_1.product (Bool S.carrier D.Sorts) (Bool S.carrier D.Sorts) := by
    intro p hp
    obtain ⟨a, b, rfl⟩ := hMS.1.1 p hp
    have haDom : a ∈ Bool S.carrier D.Sorts := hMS.2 ▸ (RELAT_1.dom_iff _ a).mpr ⟨b, hp⟩
    have hbEq : b = Cl D a := by
      rw [← def23 D haDom]
      exact ((FUNCT_1.th1 hMS.1.2).mp hp).2
    exact ZFMISC_1.th87.mpr ⟨haDom, hbEq ▸ Cl_mem_Bool D a⟩
  exact ⟨⟨hMS.1, hSub⟩, fun _ => hMS.2, fun h0 => False.elim (Bool_isNonEmpty D.sorts_ms h0)⟩

theorem ClSysToClOp_isClosureOperator {S : STRUCT_0.OneSorted.{u}} {D : ClosureStr S}
    (hD : isClosureSystem D) :
    isClosureOperator S.carrier D.Sorts (ClSysToClOp D) :=
  ⟨ClSysToClOp_isSetOp D, th40 hD (fun _ hx => def23 D hx)⟩

/-- CLOSURE2:41 (unlabeled): ClSys->ClOp (ClOp->ClSys f) = f. -/
theorem th41 {S : STRUCT_0.OneSorted.{u}} {A f : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet S.carrier A) (hf : isClosureOperator S.carrier A f) :
    ClSysToClOp (ClOpToClSys S (g := f) hA) = f := by
  let D := ClOpToClSys S (g := f) hA
  have hOp := ClSysToClOp_isSetOp D
  have hDomOp : RELAT_1.dom (ClSysToClOp D) = Bool S.carrier A :=
    hOp.2.1 (Bool_isNonEmpty hA)
  have hDomF : RELAT_1.dom f = Bool S.carrier A :=
    hf.1.2.1 (Bool_isNonEmpty hA)
  refine FUNCT_1.th2 (setOp_isFunction hOp) (setOp_isFunction hf.1) (hDomOp.trans hDomF.symm) fun x hx => ?_
  have hxBool : x ∈ Bool S.carrier A := hDomOp ▸ hx
  rw [def23 D hxBool]
  have hfxBool : FUNCT_1.apply f x ∈ Bool S.carrier A := setOp_apply_mem hA hf.1 hxBool
  have hfxFix : FUNCT_1.apply f (FUNCT_1.apply f x) = FUNCT_1.apply f x := (hf.2.2.2 x hxBool).symm
  have hfxFam : FUNCT_1.apply f x ∈ D.Family := (mem_ClOpToClSys_Family hA).mpr ⟨hfxBool, hfxFix⟩
  have hClSub := (def1 hA).mp (Cl_mem_Bool D x)
  have hfxSub := (def1 hA).mp hfxBool
  refine msSub_antisymm hClSub.1 hfxSub.1 ?_ ?_
  · have hIn : FUNCT_1.apply f x ∈ clFam D x :=
      mem_sep_iff.mpr ⟨hfxBool, hf.2.1 x hxBool, hfxFam⟩
    exact MSSUBFAM.th43 (th21 hA (clFam_isSubsetFamily D x) hIn)
  · refine th24 hA (clFam_isSubsetFamily D x) hfxSub fun Z1 hZ1 => ?_
    obtain ⟨hZ1B, hxZ1, hZ1Fam⟩ := mem_sep_iff.mp hZ1
    have hZ1Fix := ((mem_ClOpToClSys_Family hA).mp hZ1Fam).2
    have hMono := hf.2.2.1 x Z1 hxBool hZ1B hxZ1
    rwa [hZ1Fix] at hMono

/-- CLOSURE2:42 (unlabeled): ClOp->ClSys (ClSys->ClOp D) = the ClosureStr of D. -/
theorem th42 {S : STRUCT_0.OneSorted.{u}} {D : ClosureStr S} (hD : isClosureSystem D) :
    ClOpToClSys S (g := ClSysToClOp D) D.sorts_ms = D := by
  have hFamEq : (ClOpToClSys S (g := ClSysToClOp D) D.sorts_ms).Family = D.Family := by
    refine set_eq fun x => ?_
    rw [mem_ClOpToClSys_Family D.sorts_ms]
    constructor
    · rintro ⟨hxBool, hfix⟩
      exact th39 hD hxBool hfix (fun _ hz => def23 D hz)
    · intro hxFam
      have hxBool : x ∈ Bool S.carrier D.Sorts := D.Family_isSubsetFamily x hxFam
      exact ⟨hxBool, th38 hD hxBool hxFam (fun _ hz => def23 D hz)⟩
  cases D with
  | mk toMS Fam hFam =>
    cases toMS with
    | mk Sorts hSorts =>
      simp only [ClOpToClSys] at hFamEq ⊢
      congr

end CLOSURE2
