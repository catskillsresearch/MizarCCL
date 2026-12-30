module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FINSET_1
public import MizarCCL.FUNCT_4
public import MizarCCL.FUNCOP_1
public import MizarCCL.PBOOLE
public import MizarCCL.CARD_2

/-!
# MBOOLEAN — Definitions and Basic Properties of Boolean & Union of Many Sorted Sets

Lean 4 translation of Mizar MML article `MBOOLEAN` (Artur Korniłowicz, 1995),
index 124 in the Compendium of Continuous Lattices translation order.

## Inventory
- **Definitions**: `msBool` (`Def1`), `msUnion` (`Def2`).
- **Cluster registrations**: `msBool_isNonEmpty`, `msUnion_msEmpty_isEmptyYielding`.
- **Theorems**: `th1`–`th36` (36/36, 0 canceled).
- **Schemes**: none.
-/

@[expose] public section

namespace MBOOLEAN

open TARSKI XBOOLE_0

universe u

/-! ## Private helpers -/

private theorem mapsTo_isManySortedSet (I x : TarskiSet.{u}) :
    PBOOLE.isManySortedSet I (FUNCOP_1.mapsTo I x) :=
  ⟨FUNCOP_1.mapsTo_isFunction I x, (FUNCOP_1.th13 I x).1⟩

private theorem dotArrow_dom (i x : TarskiSet.{u}) :
    RELAT_1.dom (FUNCOP_1.dotArrow i x) = TARSKI.singleton i :=
  (FUNCOP_1.th13 (TARSKI.singleton i) x).1

/-- `MBOOLEAN:Lm1`: `dom (M +* (i .--> X)) = I` when `i ∈ I` and `M` is a ManySortedSet of `I`. -/
private theorem lm1 {i I X M : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hi : i ∈ I) :
    PBOOLE.isManySortedSet I (FUNCT_4.override M (FUNCOP_1.dotArrow i X)) := by
  have hd := FUNCT_4.def1 M (FUNCOP_1.dotArrow i X)
  refine ⟨hd.1, ?_⟩
  rw [hd.2.1, hM.2, dotArrow_dom]
  exact TARSKI.extensionality fun z => ⟨fun hz => by
    rcases (XBOOLE_0.def3 I (TARSKI.singleton i) z).mp hz with h | h
    · exact h
    · rw [(TARSKI.singleton_iff i z).mp h]; exact hi,
    fun hz => (XBOOLE_0.def3 I (TARSKI.singleton i) z).mpr (Or.inl hz)⟩

private theorem override_dotArrow_at {M i X : TarskiSet.{u}} :
    FUNCT_1.apply (FUNCT_4.override M (FUNCOP_1.dotArrow i X)) i = X := by
  have hi : i ∈ RELAT_1.dom (FUNCOP_1.dotArrow i X) := by
    rw [dotArrow_dom]; exact (TARSKI.singleton_iff i i).mpr rfl
  rw [FUNCT_4.th13 hi, FUNCOP_1.th72]

private theorem override_dotArrow_ne {M i j X : TarskiSet.{u}} (hne : j ≠ i) :
    FUNCT_1.apply (FUNCT_4.override M (FUNCOP_1.dotArrow i X)) j = FUNCT_1.apply M j := by
  have hnot : j ∉ RELAT_1.dom (FUNCOP_1.dotArrow i X) := by
    rw [dotArrow_dom, TARSKI.singleton_iff]; exact hne
  exact FUNCT_4.th11 hnot

/-! ## Section 1: Boolean of Many Sorted Sets -/

/-- `MBOOLEAN:def 1` (`Def1`): pointwise power set `bool A` of a ManySortedSet `A` of `I`. -/
noncomputable def msBool (I A : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda I (fun i => ZFMISC_1.bool (FUNCT_1.apply A i))

theorem msBool_isManySortedSet (I A : TarskiSet.{u}) :
    PBOOLE.isManySortedSet I (msBool I A) :=
  PBOOLE.msLambda_isManySortedSet I _

/-- `MBOOLEAN:def 1` characterization. -/
theorem def1 {I A i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (msBool I A) i = ZFMISC_1.bool (FUNCT_1.apply A i) :=
  PBOOLE.msLambda_apply _ hi

theorem def1_uniq {I A X : TarskiSet.{u}}
    (hX : PBOOLE.isManySortedSet I X)
    (hspec : ∀ i, i ∈ I → FUNCT_1.apply X i = ZFMISC_1.bool (FUNCT_1.apply A i)) :
    X = msBool I A :=
  PBOOLE.th3 hX (msBool_isManySortedSet I A) fun i hi => (hspec i hi).trans (def1 hi).symm

/-- Registration: `bool A` is non-empty (`∀ i ∈ I, (bool A).i ≠ ∅`). -/
theorem msBool_isNonEmpty (I A : TarskiSet.{u}) :
    RELAT_1.isEmptyYielding (msBool I A) :=
  (PBOOLE.def13_redef (msBool_isManySortedSet I A)).mpr fun i hi h0 => by
    rw [def1 hi] at h0
    have hmem : (∅ : TarskiSet.{u}) ∈ ZFMISC_1.bool (FUNCT_1.apply A i) :=
      (ZFMISC_1.def1 _ _).mpr fun z hz => ((XBOOLE_0.empty_iff z).mp hz).elim
    exact (XBOOLE_0.empty_iff ∅).mp (h0 ▸ hmem)

/-- `MBOOLEAN:1` (`Th1`, cf. `TARSKI:6`): `X = bool Y ↔ ∀ A, A in X ↔ A c= Y`. -/
theorem th1 {I X Y : TarskiSet.{u}}
    (hX : PBOOLE.isManySortedSet I X) :
    X = msBool I Y ↔
      ∀ A, PBOOLE.isManySortedSet I A → (PBOOLE.msMem I A X ↔ PBOOLE.msSub I A Y) := by
  constructor
  · rintro rfl A _
    constructor
    · intro h i hi
      have hm := h i hi; rw [def1 hi, ZFMISC_1.def1] at hm; exact hm
    · intro h i hi
      rw [def1 hi, ZFMISC_1.def1]; exact h i hi
  · intro h
    refine PBOOLE.th3 hX (msBool_isManySortedSet I Y) fun i hi => ?_
    rw [def1 hi]
    refine TARSKI.extensionality fun z => ?_
    constructor
    · intro hz
      have hXne : RELAT_1.isEmptyYielding X :=
        (PBOOLE.def13_redef hX).mpr fun j hj h0 => by
          have hm := (h (PBOOLE.msEmpty I) (PBOOLE.msEmpty_isManySortedSet I)).mpr (fun k _ a ha => by
            rw [PBOOLE.th5] at ha; exact ((XBOOLE_0.empty_iff a).mp ha).elim) j hj
          rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm
      obtain ⟨M, hM, hMX⟩ := PBOOLE.th134 hX hXne
      let K := FUNCT_4.override M (FUNCOP_1.dotArrow i z)
      have hK : PBOOLE.isManySortedSet I K := lm1 hM hi
      have hKX : PBOOLE.msMem I K X := fun j hj => by
        by_cases hji : j = i
        · subst hji; rw [override_dotArrow_at]; exact hz
        · rw [override_dotArrow_ne hji]; exact hMX j hj
      have hKY : PBOOLE.msSub I K Y := (h K hK).mp hKX
      have hsub := hKY i hi; rw [override_dotArrow_at] at hsub
      exact (ZFMISC_1.def1 _ _).mpr hsub
    · intro hz
      have hsub : z ⊆ FUNCT_1.apply Y i := (ZFMISC_1.def1 _ _).mp hz
      let K := FUNCT_4.override (PBOOLE.msEmpty I) (FUNCOP_1.dotArrow i z)
      have hK : PBOOLE.isManySortedSet I K := lm1 (PBOOLE.msEmpty_isManySortedSet I) hi
      have hKY : PBOOLE.msSub I K Y := fun j _ => by
        by_cases hji : j = i
        · subst hji; rw [override_dotArrow_at]; exact hsub
        · rw [override_dotArrow_ne hji, PBOOLE.th5]
          intro a ha; exact ((XBOOLE_0.empty_iff a).mp ha).elim
      have hKX : PBOOLE.msMem I K X := (h K hK).mpr hKY
      have hm := hKX i hi; rw [override_dotArrow_at] at hm; exact hm

/-- `MBOOLEAN:2` (cf. `ZFMISC_1:1`): `bool [[0]]I = I --> {{}}`. -/
theorem th2 (I : TarskiSet.{u}) :
    msBool I (PBOOLE.msEmpty I) = FUNCOP_1.mapsTo I (TARSKI.singleton (∅ : TarskiSet.{u})) :=
  PBOOLE.th3 (msBool_isManySortedSet I _) (mapsTo_isManySortedSet I _) fun i hi => by
    rw [def1 hi, PBOOLE.th5, ZFMISC_1.th1, FUNCOP_1.th7 hi]

/-- `MBOOLEAN:3`: `bool (I --> x) = I --> bool x`. -/
theorem th3 (I x : TarskiSet.{u}) :
    msBool I (FUNCOP_1.mapsTo I x) = FUNCOP_1.mapsTo I (ZFMISC_1.bool x) :=
  PBOOLE.th3 (msBool_isManySortedSet I _) (mapsTo_isManySortedSet I _) fun i hi => by
    rw [def1 hi, FUNCOP_1.th7 hi, FUNCOP_1.th7 hi]

/-- `MBOOLEAN:4` (cf. `ZFMISC_1:30`): `bool (I --> {x}) = I --> {{}, {x}}`. -/
theorem th4 (I x : TarskiSet.{u}) :
    msBool I (FUNCOP_1.mapsTo I (TARSKI.singleton x)) =
      FUNCOP_1.mapsTo I (TARSKI.upair (∅ : TarskiSet.{u}) (TARSKI.singleton x)) :=
  PBOOLE.th3 (msBool_isManySortedSet I _) (mapsTo_isManySortedSet I _) fun i hi => by
    rw [def1 hi, FUNCOP_1.th7 hi, FUNCOP_1.th7 hi]
    exact TARSKI.extensionality fun z => by
      rw [ZFMISC_1.def1, TARSKI.upair_iff]
      constructor
      · intro hsub
        by_cases hx : x ∈ z
        · exact Or.inr (TARSKI.extensionality fun a => ⟨fun ha => hsub a ha, fun ha => (TARSKI.singleton_iff x a).mp ha ▸ hx⟩)
        · exact Or.inl (TARSKI.extensionality fun a => ⟨fun ha => (hx ((TARSKI.singleton_iff x a).mp (hsub a ha) ▸ ha)).elim, fun ha => ((XBOOLE_0.empty_iff a).mp ha).elim⟩)
      · rintro (rfl | rfl) a ha
        · exact ((XBOOLE_0.empty_iff a).mp ha).elim
        · exact ha

/-- `MBOOLEAN:5` (cf. `ZFMISC_1:76`): `[[0]]I c= A`. -/
theorem th5 (I A : TarskiSet.{u}) :
    PBOOLE.msSub I (PBOOLE.msEmpty I) A := fun _ _ a ha => by
  rw [PBOOLE.th5] at ha; exact ((XBOOLE_0.empty_iff a).mp ha).elim

/-- `MBOOLEAN:6` (cf. `ZFMISC_1:79`): `A c= B → bool A c= bool B`. -/
theorem th6 {I A B : TarskiSet.{u}} (h : PBOOLE.msSub I A B) :
    PBOOLE.msSub I (msBool I A) (msBool I B) := fun i hi z hz => by
  rw [def1 hi, ZFMISC_1.def1] at hz ⊢
  exact fun a ha => h i hi a (hz a ha)

/-- `MBOOLEAN:7` (cf. `ZFMISC_1:81`): `bool A \/ bool B c= bool (A \/ B)`. -/
theorem th7 (I A B : TarskiSet.{u}) :
    PBOOLE.msSub I (PBOOLE.msUnion I (msBool I A) (msBool I B))
      (msBool I (PBOOLE.msUnion I A B)) := fun i hi z hz => by
  rw [PBOOLE.def4 hi, XBOOLE_0.def3, def1 hi, def1 hi, ZFMISC_1.def1, ZFMISC_1.def1] at hz
  rw [def1 hi, PBOOLE.def4 hi, ZFMISC_1.def1]
  intro a ha
  rw [XBOOLE_0.def3]
  rcases hz with hA | hB
  · exact Or.inl (hA a ha)
  · exact Or.inr (hB a ha)

/-- `MBOOLEAN:8` (cf. `ZFMISC_1:82`): `bool A \/ bool B = bool (A \/ B) → ∀ i ∈ I, A.i, B.i are_c=-comparable`. -/
theorem th8 {I A B : TarskiSet.{u}}
    (h : PBOOLE.msUnion I (msBool I A) (msBool I B) = msBool I (PBOOLE.msUnion I A B)) :
    ∀ i, i ∈ I → XBOOLE_0.are_ccomparable (FUNCT_1.apply A i) (FUNCT_1.apply B i) := by
  intro i hi
  have hmem : (FUNCT_1.apply A i ∪ FUNCT_1.apply B i) ∈
      FUNCT_1.apply (msBool I (PBOOLE.msUnion I A B)) i := by
    rw [def1 hi, PBOOLE.def4 hi, ZFMISC_1.def1]
  rw [← h, PBOOLE.def4 hi, XBOOLE_0.def3, def1 hi, def1 hi, ZFMISC_1.def1, ZFMISC_1.def1] at hmem
  rcases hmem with hA | hB
  · exact Or.inr fun a ha => hA a ((XBOOLE_0.def3 _ _ a).mpr (Or.inr ha))
  · exact Or.inl fun a ha => hB a ((XBOOLE_0.def3 _ _ a).mpr (Or.inl ha))

/-- `MBOOLEAN:9` (cf. `ZFMISC_1:83`): `bool (A /\ B) = bool A /\ bool B`. -/
theorem th9 (I A B : TarskiSet.{u}) :
    msBool I (PBOOLE.msInter I A B) = PBOOLE.msInter I (msBool I A) (msBool I B) :=
  PBOOLE.th3 (msBool_isManySortedSet I _) (PBOOLE.msInter_isManySortedSet I _ _) fun i hi => by
    rw [def1 hi, PBOOLE.def5 hi, PBOOLE.def5 hi, def1 hi, def1 hi]
    exact TARSKI.extensionality fun z => by
      rw [ZFMISC_1.def1, XBOOLE_0.def4, ZFMISC_1.def1, ZFMISC_1.def1]
      exact ⟨fun h => ⟨fun a ha => ((XBOOLE_0.def4 _ _ a).mp (h a ha)).1,
                       fun a ha => ((XBOOLE_0.def4 _ _ a).mp (h a ha)).2⟩,
             fun ⟨h1, h2⟩ a ha => (XBOOLE_0.def4 _ _ a).mpr ⟨h1 a ha, h2 a ha⟩⟩

/-- `MBOOLEAN:10` (cf. `ZFMISC_1:84`): `bool (A \ B) c= (I --> {{}}) \/ (bool A \ bool B)`. -/
theorem th10 (I A B : TarskiSet.{u}) :
    PBOOLE.msSub I (msBool I (PBOOLE.msDiff I A B))
      (PBOOLE.msUnion I (FUNCOP_1.mapsTo I (TARSKI.singleton (∅ : TarskiSet.{u})))
        (PBOOLE.msDiff I (msBool I A) (msBool I B))) := fun i hi z hz => by
  rw [def1 hi, PBOOLE.def6 hi, ZFMISC_1.def1] at hz
  rw [PBOOLE.def4 hi, XBOOLE_0.def3, FUNCOP_1.th7 hi, TARSKI.singleton_iff,
      PBOOLE.def6 hi, XBOOLE_0.def5, def1 hi, def1 hi, ZFMISC_1.def1, ZFMISC_1.def1]
  by_cases h0 : z = ∅
  · exact Or.inl h0
  · refine Or.inr ⟨fun a ha => ((XBOOLE_0.def5 _ _ a).mp (hz a ha)).1, fun hsub => h0 ?_⟩
    exact TARSKI.extensionality fun a => ⟨fun ha => (((XBOOLE_0.def5 _ _ a).mp (hz a ha)).2 (hsub a ha)).elim,
      fun ha => ((XBOOLE_0.empty_iff a).mp ha).elim⟩

/-- `MBOOLEAN:11`: `X c= A \ B ↔ X c= A ∧ X misses B`. -/
theorem th11 {I X A B : TarskiSet.{u}} :
    PBOOLE.msSub I X (PBOOLE.msDiff I A B) ↔ PBOOLE.msSub I X A ∧ PBOOLE.msMisses I X B := by
  constructor
  · intro h
    refine ⟨fun i hi a ha => ?_, fun i hi => ?_⟩
    · have hm := h i hi a ha; rw [PBOOLE.def6 hi, XBOOLE_0.def5] at hm; exact hm.1
    · rw [XBOOLE_0.def7]
      exact TARSKI.extensionality fun a => ⟨fun ha => by
        obtain ⟨hX, hB⟩ := (XBOOLE_0.def4 _ _ a).mp ha
        have hm := h i hi a hX; rw [PBOOLE.def6 hi, XBOOLE_0.def5] at hm
        exact (hm.2 hB).elim, fun ha => ((XBOOLE_0.empty_iff a).mp ha).elim⟩
  · rintro ⟨hXA, hXB⟩ i hi a ha
    rw [PBOOLE.def6 hi, XBOOLE_0.def5]
    refine ⟨hXA i hi a ha, fun hB => ?_⟩
    have hm : a ∈ FUNCT_1.apply X i ∩ FUNCT_1.apply B i := (XBOOLE_0.def4 _ _ a).mpr ⟨ha, hB⟩
    rw [(XBOOLE_0.def7 _ _).mp (hXB i hi)] at hm
    exact (XBOOLE_0.empty_iff a).mp hm

/-- `MBOOLEAN:12` (cf. `ZFMISC_1:86`): `bool (A \ B) \/ bool (B \ A) c= bool (A \+\ B)`. -/
theorem th12 (I A B : TarskiSet.{u}) :
    PBOOLE.msSub I (PBOOLE.msUnion I (msBool I (PBOOLE.msDiff I A B)) (msBool I (PBOOLE.msDiff I B A)))
      (msBool I (PBOOLE.msSymDiff I A B)) := fun i hi z hz => by
  rw [PBOOLE.def4 hi, XBOOLE_0.def3, def1 hi, def1 hi, PBOOLE.def6 hi, PBOOLE.def6 hi,
      ZFMISC_1.def1, ZFMISC_1.def1] at hz
  rw [def1 hi, PBOOLE.th4 hi, ZFMISC_1.def1]
  intro a ha
  rw [XBOOLE_0.def6, XBOOLE_0.def3]
  rcases hz with h1 | h2
  · exact Or.inl (h1 a ha)
  · exact Or.inr (h2 a ha)

/-- `MBOOLEAN:13` (cf. `ZFMISC_1:87`): `X c= A \+\ B ↔ X c= A \/ B ∧ X misses A /\ B`. -/
theorem th13 {I X A B : TarskiSet.{u}} :
    PBOOLE.msSub I X (PBOOLE.msSymDiff I A B) ↔
      PBOOLE.msSub I X (PBOOLE.msUnion I A B) ∧ PBOOLE.msMisses I X (PBOOLE.msInter I A B) := by
  constructor
  · intro h
    refine ⟨fun i hi a ha => ?_, fun i hi => ?_⟩
    · have hm := h i hi a ha; rw [PBOOLE.th4 hi, XBOOLE_0.def6, XBOOLE_0.def3] at hm
      rw [PBOOLE.def4 hi, XBOOLE_0.def3]
      rcases hm with h1 | h2
      · exact Or.inl ((XBOOLE_0.def5 _ _ a).mp h1).1
      · exact Or.inr ((XBOOLE_0.def5 _ _ a).mp h2).1
    · rw [XBOOLE_0.def7]
      exact TARSKI.extensionality fun a => ⟨fun ha => by
        obtain ⟨hX, hAB⟩ := (XBOOLE_0.def4 _ _ a).mp ha
        rw [PBOOLE.def5 hi, XBOOLE_0.def4] at hAB
        have hm := h i hi a hX; rw [PBOOLE.th4 hi, XBOOLE_0.def6, XBOOLE_0.def3] at hm
        rcases hm with h1 | h2
        · exact (((XBOOLE_0.def5 _ _ a).mp h1).2 hAB.2).elim
        · exact (((XBOOLE_0.def5 _ _ a).mp h2).2 hAB.1).elim,
        fun ha => ((XBOOLE_0.empty_iff a).mp ha).elim⟩
  · rintro ⟨hU, hM⟩ i hi a ha
    have hu := hU i hi a ha; rw [PBOOLE.def4 hi, XBOOLE_0.def3] at hu
    have hnot : ¬ (a ∈ FUNCT_1.apply A i ∧ a ∈ FUNCT_1.apply B i) := fun ⟨hA, hB⟩ => by
      have hm : a ∈ FUNCT_1.apply X i ∩ FUNCT_1.apply (PBOOLE.msInter I A B) i := by
        rw [XBOOLE_0.def4, PBOOLE.def5 hi, XBOOLE_0.def4]; exact ⟨ha, hA, hB⟩
      rw [(XBOOLE_0.def7 _ _).mp (hM i hi)] at hm
      exact (XBOOLE_0.empty_iff a).mp hm
    rw [PBOOLE.th4 hi, XBOOLE_0.def6, XBOOLE_0.def3]
    rcases hu with hA | hB
    · exact Or.inl ((XBOOLE_0.def5 _ _ a).mpr ⟨hA, fun hB => hnot ⟨hA, hB⟩⟩)
    · exact Or.inr ((XBOOLE_0.def5 _ _ a).mpr ⟨hB, fun hA => hnot ⟨hA, hB⟩⟩)

/-- `MBOOLEAN:14` (cf. `ZFMISC_1:89`): `X c= A ∨ Y c= A → X /\ Y c= A`. -/
theorem th14 {I X Y A : TarskiSet.{u}}
    (h : PBOOLE.msSub I X A ∨ PBOOLE.msSub I Y A) :
    PBOOLE.msSub I (PBOOLE.msInter I X Y) A := fun i hi a ha => by
  rw [PBOOLE.def5 hi, XBOOLE_0.def4] at ha
  rcases h with hX | hY
  · exact hX i hi a ha.1
  · exact hY i hi a ha.2

/-- `MBOOLEAN:15` (cf. `ZFMISC_1:90`): `X c= A → X \ Y c= A`. -/
theorem th15 {I X Y A : TarskiSet.{u}} (h : PBOOLE.msSub I X A) :
    PBOOLE.msSub I (PBOOLE.msDiff I X Y) A := fun i hi a ha => by
  rw [PBOOLE.def6 hi, XBOOLE_0.def5] at ha
  exact h i hi a ha.1

/-- `MBOOLEAN:16` (cf. `ZFMISC_1:91`): `X c= A ∧ Y c= A → X \+\ Y c= A`. -/
theorem th16 {I X Y A : TarskiSet.{u}}
    (hX : PBOOLE.msSub I X A) (hY : PBOOLE.msSub I Y A) :
    PBOOLE.msSub I (PBOOLE.msSymDiff I X Y) A := fun i hi a ha => by
  rw [PBOOLE.th4 hi, XBOOLE_0.def6, XBOOLE_0.def3] at ha
  rcases ha with h1 | h2
  · exact hX i hi a ((XBOOLE_0.def5 _ _ a).mp h1).1
  · exact hY i hi a ((XBOOLE_0.def5 _ _ a).mp h2).1

/-- `MBOOLEAN:17` (cf. `ZFMISC_1:105`): `[|X, Y|] c= bool bool (X \/ Y)`. -/
theorem th17 (I X Y : TarskiSet.{u}) :
    PBOOLE.msSub I (PBOOLE.msProd I X Y) (msBool I (msBool I (PBOOLE.msUnion I X Y))) := fun i hi z hz => by
  rw [PBOOLE.def16 hi] at hz
  rw [def1 hi, def1 hi, PBOOLE.def4 hi]
  exact ZFMISC_1.th86 z hz

/-- `MBOOLEAN:18` (cf. `FIN_TOPO:4`): `X c= A ↔ X in bool A`. -/
theorem th18 (I X A : TarskiSet.{u}) :
    PBOOLE.msSub I X A ↔ PBOOLE.msMem I X (msBool I A) :=
  ⟨fun h i hi => (def1 hi).symm ▸ (ZFMISC_1.def1 _ _).mpr (h i hi),
   fun h i hi => (ZFMISC_1.def1 _ _).mp ((def1 hi) ▸ h i hi)⟩

/-- `MBOOLEAN:19` (cf. `FRAENKEL:5`): `(Funcs)(A, B) c= bool [|A, B|]`. -/
theorem th19 (I A B : TarskiSet.{u}) :
    PBOOLE.msSub I (PBOOLE.msFuncs I A B) (msBool I (PBOOLE.msProd I A B)) := fun i hi f hf => by
  rw [PBOOLE.def17 hi] at hf
  rw [def1 hi, PBOOLE.def16 hi, ZFMISC_1.def1]
  obtain ⟨_, hg, rfl, hdom, hrng⟩ := (FUNCT_2.def2 (FUNCT_1.apply A i) (FUNCT_1.apply B i) f).mp hf
  intro z hz
  obtain ⟨a, b, rfl⟩ := hg.1 z hz
  have h1 := (FUNCT_1.th1 hg.2).mp hz
  have ha : a ∈ FUNCT_1.apply A i := hdom ▸ h1.1
  have hb : b ∈ FUNCT_1.apply B i := hrng b ((FUNCT_1.def3 hg.2).mpr ⟨a, h1.1, h1.2⟩)
  exact (ZFMISC_1.def2 _ _ _).mpr ⟨a, b, ha, hb, rfl⟩

/-! ## Section 2: Union of Many Sorted Sets -/

/-- `MBOOLEAN:def 2` (`Def2`): pointwise union `union A` of a ManySortedSet `A` of `I`. -/
noncomputable def msUnion (I A : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda I (fun i => TARSKI.union (FUNCT_1.apply A i))

theorem msUnion_isManySortedSet (I A : TarskiSet.{u}) :
    PBOOLE.isManySortedSet I (msUnion I A) :=
  PBOOLE.msLambda_isManySortedSet I _

/-- `MBOOLEAN:def 2` characterization. -/
theorem def2 {I A i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (msUnion I A) i = TARSKI.union (FUNCT_1.apply A i) :=
  PBOOLE.msLambda_apply _ hi

theorem def2_uniq {I A X : TarskiSet.{u}}
    (hX : PBOOLE.isManySortedSet I X)
    (hspec : ∀ i, i ∈ I → FUNCT_1.apply X i = TARSKI.union (FUNCT_1.apply A i)) :
    X = msUnion I A :=
  PBOOLE.th3 hX (msUnion_isManySortedSet I A) fun i hi => (hspec i hi).trans (def2 hi).symm

/-- Registration: `union [[0]]I` is empty-yielding. -/
theorem msUnion_msEmpty_isEmptyYielding (I : TarskiSet.{u}) :
    RELAT_1.isEmptyYieldingSet (msUnion I (PBOOLE.msEmpty I)) :=
  (PBOOLE.def12_redef (msUnion_isManySortedSet I _)).mpr fun i hi => by
    rw [def2 hi, PBOOLE.th5, ZFMISC_1.th2]

/-- `MBOOLEAN:20` (cf. `TARSKI:def 4`): `A in union X ↔ ∃ Y, A in Y ∧ Y in X`. -/
theorem th20 {I A X : TarskiSet.{u}} :
    PBOOLE.msMem I A (msUnion I X) ↔
      ∃ Y, PBOOLE.isManySortedSet I Y ∧ PBOOLE.msMem I A Y ∧ PBOOLE.msMem I Y X := by
  constructor
  · intro h
    have hex : ∀ i, i ∈ I → ∃ y, FUNCT_1.apply A i ∈ y ∧ y ∈ FUNCT_1.apply X i := fun i hi => by
      have hm := h i hi; rw [def2 hi, TARSKI.union_iff] at hm; exact hm
    letI := Classical.propDecidable
    let Y := PBOOLE.msLambda I (fun i =>
      if hi : i ∈ I then Classical.choose (hex i hi) else (∅ : TarskiSet.{u}))
    refine ⟨Y, PBOOLE.msLambda_isManySortedSet I _, fun i hi => ?_, fun i hi => ?_⟩
    · rw [PBOOLE.msLambda_apply _ hi, dite_eq_left hi]; exact (Classical.choose_spec (hex i hi)).1
    · rw [PBOOLE.msLambda_apply _ hi, dite_eq_left hi]; exact (Classical.choose_spec (hex i hi)).2
  · rintro ⟨Y, _, hAY, hYX⟩ i hi
    rw [def2 hi, TARSKI.union_iff]
    exact ⟨FUNCT_1.apply Y i, hAY i hi, hYX i hi⟩

/-- `MBOOLEAN:21` (cf. `ZFMISC_1:2`): `union [[0]]I = [[0]]I`. -/
theorem th21 (I : TarskiSet.{u}) :
    msUnion I (PBOOLE.msEmpty I) = PBOOLE.msEmpty I :=
  PBOOLE.th3 (msUnion_isManySortedSet I _) (PBOOLE.msEmpty_isManySortedSet I) fun i hi => by
    rw [def2 hi, PBOOLE.th5, ZFMISC_1.th2]

/-- `MBOOLEAN:22`: `union (I --> x) = I --> union x`. -/
theorem th22 (I x : TarskiSet.{u}) :
    msUnion I (FUNCOP_1.mapsTo I x) = FUNCOP_1.mapsTo I (TARSKI.union x) :=
  PBOOLE.th3 (msUnion_isManySortedSet I _) (mapsTo_isManySortedSet I _) fun i hi => by
    rw [def2 hi, FUNCOP_1.th7 hi, FUNCOP_1.th7 hi]

/-- `MBOOLEAN:23` (cf. `ZFMISC_1:31`): `union (I --> {x}) = I --> x`. -/
theorem th23 (I x : TarskiSet.{u}) :
    msUnion I (FUNCOP_1.mapsTo I (TARSKI.singleton x)) = FUNCOP_1.mapsTo I x :=
  PBOOLE.th3 (msUnion_isManySortedSet I _) (mapsTo_isManySortedSet I _) fun i hi => by
    rw [def2 hi, FUNCOP_1.th7 hi, FUNCOP_1.th7 hi]
    exact TARSKI.extensionality fun z => by
      rw [TARSKI.union_iff]
      exact ⟨fun ⟨y, hzy, hy⟩ => (TARSKI.singleton_iff x y).mp hy ▸ hzy,
             fun hz => ⟨x, hz, (TARSKI.singleton_iff x x).mpr rfl⟩⟩

/-- `MBOOLEAN:24` (cf. `ZFMISC_1:32`): `union (I --> {{x}, {y}}) = I --> {x, y}`. -/
theorem th24 (I x y : TarskiSet.{u}) :
    msUnion I (FUNCOP_1.mapsTo I (TARSKI.upair (TARSKI.singleton x) (TARSKI.singleton y))) =
      FUNCOP_1.mapsTo I (TARSKI.upair x y) :=
  PBOOLE.th3 (msUnion_isManySortedSet I _) (mapsTo_isManySortedSet I _) fun i hi => by
    rw [def2 hi, FUNCOP_1.th7 hi, FUNCOP_1.th7 hi]
    exact TARSKI.extensionality fun z => by
      rw [TARSKI.union_iff, TARSKI.upair_iff]
      constructor
      · rintro ⟨w, hzw, hw⟩
        rcases (TARSKI.upair_iff _ _ w).mp hw with rfl | rfl
        · exact Or.inl ((TARSKI.singleton_iff x z).mp hzw)
        · exact Or.inr ((TARSKI.singleton_iff y z).mp hzw)
      · rintro (rfl | rfl)
        · exact ⟨TARSKI.singleton z, (TARSKI.singleton_iff z z).mpr rfl, (TARSKI.upair_iff _ _ _).mpr (Or.inl rfl)⟩
        · exact ⟨TARSKI.singleton z, (TARSKI.singleton_iff z z).mpr rfl, (TARSKI.upair_iff _ _ _).mpr (Or.inr rfl)⟩

/-- `MBOOLEAN:25` (cf. `ZFMISC_1:92`): `X in A → X c= union A`. -/
theorem th25 {I X A : TarskiSet.{u}} (h : PBOOLE.msMem I X A) :
    PBOOLE.msSub I X (msUnion I A) := fun i hi z hz => by
  rw [def2 hi, TARSKI.union_iff]; exact ⟨FUNCT_1.apply X i, hz, h i hi⟩

/-- `MBOOLEAN:26` (cf. `ZFMISC_1:95`): `A c= B → union A c= union B`. -/
theorem th26 {I A B : TarskiSet.{u}} (h : PBOOLE.msSub I A B) :
    PBOOLE.msSub I (msUnion I A) (msUnion I B) := fun i hi z hz => by
  rw [def2 hi, TARSKI.union_iff] at hz ⊢
  obtain ⟨y, hzy, hy⟩ := hz
  exact ⟨y, hzy, h i hi y hy⟩

/-- `MBOOLEAN:27` (cf. `ZFMISC_1:96`): `union (A \/ B) = union A \/ union B`. -/
theorem th27 (I A B : TarskiSet.{u}) :
    msUnion I (PBOOLE.msUnion I A B) = PBOOLE.msUnion I (msUnion I A) (msUnion I B) :=
  PBOOLE.th3 (msUnion_isManySortedSet I _) (PBOOLE.msUnion_isManySortedSet I _ _) fun i hi => by
    rw [def2 hi, PBOOLE.def4 hi, PBOOLE.def4 hi, def2 hi, def2 hi]
    exact TARSKI.extensionality fun z => by
      rw [TARSKI.union_iff, XBOOLE_0.def3, TARSKI.union_iff, TARSKI.union_iff]
      constructor
      · rintro ⟨y, hzy, hy⟩
        rcases (XBOOLE_0.def3 _ _ y).mp hy with hA | hB
        · exact Or.inl ⟨y, hzy, hA⟩
        · exact Or.inr ⟨y, hzy, hB⟩
      · rintro (⟨y, hzy, hA⟩ | ⟨y, hzy, hB⟩)
        · exact ⟨y, hzy, (XBOOLE_0.def3 _ _ y).mpr (Or.inl hA)⟩
        · exact ⟨y, hzy, (XBOOLE_0.def3 _ _ y).mpr (Or.inr hB)⟩

/-- `MBOOLEAN:28` (cf. `ZFMISC_1:97`): `union (A /\ B) c= union A /\ union B`. -/
theorem th28 (I A B : TarskiSet.{u}) :
    PBOOLE.msSub I (msUnion I (PBOOLE.msInter I A B))
      (PBOOLE.msInter I (msUnion I A) (msUnion I B)) := fun i hi z hz => by
  rw [def2 hi, PBOOLE.def5 hi, TARSKI.union_iff] at hz
  rw [PBOOLE.def5 hi, XBOOLE_0.def4, def2 hi, def2 hi, TARSKI.union_iff, TARSKI.union_iff]
  obtain ⟨y, hzy, hy⟩ := hz
  obtain ⟨hA, hB⟩ := (XBOOLE_0.def4 _ _ y).mp hy
  exact ⟨⟨y, hzy, hA⟩, ⟨y, hzy, hB⟩⟩

/-- `MBOOLEAN:29` (cf. `ZFMISC_1:99`): `union (bool A) = A`. -/
theorem th29 {I A : TarskiSet.{u}} (hA : PBOOLE.isManySortedSet I A) :
    msUnion I (msBool I A) = A :=
  PBOOLE.th3 (msUnion_isManySortedSet I _) hA fun i hi => by
    rw [def2 hi, def1 hi, ZFMISC_1.th81]

/-- `MBOOLEAN:30` (cf. `ZFMISC_1:100`): `A c= bool (union A)`. -/
theorem th30 (I A : TarskiSet.{u}) :
    PBOOLE.msSub I A (msBool I (msUnion I A)) := fun i hi z hz => by
  rw [def1 hi, def2 hi]
  exact ZFMISC_1.th82 z hz

/-- `MBOOLEAN:31` (cf. `LATTICE4:1`): `union Y c= A ∧ X in Y → X c= A`. -/
theorem th31 {I X Y A : TarskiSet.{u}}
    (h1 : PBOOLE.msSub I (msUnion I Y) A) (h2 : PBOOLE.msMem I X Y) :
    PBOOLE.msSub I X A := fun i hi z hz =>
  h1 i hi z (th25 h2 i hi z hz)

/-- `MBOOLEAN:32` (cf. `ZFMISC_1:94`): for non-empty `A`, `(∀ X in A, X c= Z) → union A c= Z`. -/
theorem th32 {I Z A : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hAne : RELAT_1.isEmptyYielding A)
    (h : ∀ X, PBOOLE.isManySortedSet I X → PBOOLE.msMem I X A → PBOOLE.msSub I X Z) :
    PBOOLE.msSub I (msUnion I A) Z := fun i hi z hz => by
  rw [def2 hi, TARSKI.union_iff] at hz
  obtain ⟨y, hzy, hy⟩ := hz
  obtain ⟨M, hM, hMA⟩ := PBOOLE.th134 hA hAne
  let K := FUNCT_4.override M (FUNCOP_1.dotArrow i y)
  have hK : PBOOLE.isManySortedSet I K := lm1 hM hi
  have hKA : PBOOLE.msMem I K A := fun j hj => by
    by_cases hji : j = i
    · subst hji; rw [override_dotArrow_at]; exact hy
    · rw [override_dotArrow_ne hji]; exact hMA j hj
  have hKZ := h K hK hKA i hi
  rw [override_dotArrow_at] at hKZ
  exact hKZ z hzy

/-- `MBOOLEAN:33` (cf. `ZFMISC_1:98`): for non-empty `A`, `(∀ X in A, X /\ B = [[0]]I) → union A /\ B = [[0]]I`. -/
theorem th33 {I B A : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hAne : RELAT_1.isEmptyYielding A)
    (h : ∀ X, PBOOLE.isManySortedSet I X → PBOOLE.msMem I X A →
      PBOOLE.msInter I X B = PBOOLE.msEmpty I) :
    PBOOLE.msInter I (msUnion I A) B = PBOOLE.msEmpty I :=
  PBOOLE.th3 (PBOOLE.msInter_isManySortedSet I _ _) (PBOOLE.msEmpty_isManySortedSet I) fun i hi => by
    rw [PBOOLE.def5 hi, def2 hi, PBOOLE.th5]
    exact TARSKI.extensionality fun z => ⟨fun hz => by
      obtain ⟨hU, hB⟩ := (XBOOLE_0.def4 _ _ z).mp hz
      obtain ⟨y, hzy, hy⟩ := (TARSKI.union_iff _ z).mp hU
      obtain ⟨M, hM, hMA⟩ := PBOOLE.th134 hA hAne
      let K := FUNCT_4.override M (FUNCOP_1.dotArrow i y)
      have hK : PBOOLE.isManySortedSet I K := lm1 hM hi
      have hKA : PBOOLE.msMem I K A := fun j hj => by
        by_cases hji : j = i
        · subst hji; rw [override_dotArrow_at]; exact hy
        · rw [override_dotArrow_ne hji]; exact hMA j hj
      have h0 := congrArg (fun f => FUNCT_1.apply f i) (h K hK hKA)
      rw [PBOOLE.def5 hi, override_dotArrow_at, PBOOLE.th5] at h0
      exact h0 ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hzy, hB⟩,
      fun hz => ((XBOOLE_0.empty_iff z).mp hz).elim⟩

/-- `MBOOLEAN:34` (cf. `ZFMISC_1:101`): if `A \/ B` is non-empty and pairwise disjoint, `union (A /\ B) = union A /\ union B`. -/
theorem th34 {I A B : TarskiSet.{u}}
    (hABne : RELAT_1.isEmptyYielding (PBOOLE.msUnion I A B))
    (hdisj : ∀ X Y, PBOOLE.isManySortedSet I X → PBOOLE.isManySortedSet I Y →
      X ≠ Y → PBOOLE.msMem I X (PBOOLE.msUnion I A B) →
      PBOOLE.msMem I Y (PBOOLE.msUnion I A B) →
      PBOOLE.msInter I X Y = PBOOLE.msEmpty I) :
    msUnion I (PBOOLE.msInter I A B) = PBOOLE.msInter I (msUnion I A) (msUnion I B) :=
  PBOOLE.th3 (msUnion_isManySortedSet I _) (PBOOLE.msInter_isManySortedSet I _ _) fun i hi => by
    refine TARSKI.extensionality fun z => ⟨fun hz => th28 I A B i hi z hz, fun hz => ?_⟩
    rw [PBOOLE.def5 hi, XBOOLE_0.def4, def2 hi, def2 hi, TARSKI.union_iff, TARSKI.union_iff] at hz
    obtain ⟨⟨y1, hzy1, hy1⟩, ⟨y2, hzy2, hy2⟩⟩ := hz
    have hAB := PBOOLE.msUnion_isManySortedSet I A B
    obtain ⟨M, hM, hMAB⟩ := PBOOLE.th134 hAB hABne
    let K1 := FUNCT_4.override M (FUNCOP_1.dotArrow i y1)
    let K2 := FUNCT_4.override M (FUNCOP_1.dotArrow i y2)
    have hK1 : PBOOLE.isManySortedSet I K1 := lm1 hM hi
    have hK2 : PBOOLE.isManySortedSet I K2 := lm1 hM hi
    have hK1_mem : PBOOLE.msMem I K1 (PBOOLE.msUnion I A B) := fun j hj => by
      by_cases hji : j = i
      · subst hji; rw [override_dotArrow_at, PBOOLE.def4 hi, XBOOLE_0.def3]; exact Or.inl hy1
      · rw [override_dotArrow_ne hji]; exact hMAB j hj
    have hK2_mem : PBOOLE.msMem I K2 (PBOOLE.msUnion I A B) := fun j hj => by
      by_cases hji : j = i
      · subst hji; rw [override_dotArrow_at, PBOOLE.def4 hi, XBOOLE_0.def3]; exact Or.inr hy2
      · rw [override_dotArrow_ne hji]; exact hMAB j hj
    have hy_eq : y1 = y2 := Classical.byContradiction fun hne => by
      have hKne : K1 ≠ K2 := fun heq => hne (by
        have h := congrArg (fun f => FUNCT_1.apply f i) heq
        rw [override_dotArrow_at, override_dotArrow_at] at h; exact h)
      have h0 := congrArg (fun f => FUNCT_1.apply f i) (hdisj K1 K2 hK1 hK2 hKne hK1_mem hK2_mem)
      rw [PBOOLE.def5 hi, override_dotArrow_at, override_dotArrow_at, PBOOLE.th5] at h0
      exact (XBOOLE_0.empty_iff z).mp (h0 ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hzy1, hzy2⟩)
    rw [def2 hi, PBOOLE.def5 hi, TARSKI.union_iff]
    exact ⟨y1, hzy1, (XBOOLE_0.def4 _ _ y1).mpr ⟨hy1, hy_eq ▸ hy2⟩⟩

/-- `MBOOLEAN:35` (cf. `LOPCLSET:31`): for non-empty `B`, if `X c= union (A \/ B)` and every `Y in B` is disjoint from `X`, then `X c= union A`. -/
theorem th35 {I A X B : TarskiSet.{u}}
    (hB : PBOOLE.isManySortedSet I B) (hBne : RELAT_1.isEmptyYielding B)
    (hsub : PBOOLE.msSub I X (msUnion I (PBOOLE.msUnion I A B)))
    (hdisj : ∀ Y, PBOOLE.isManySortedSet I Y → PBOOLE.msMem I Y B →
      PBOOLE.msInter I Y X = PBOOLE.msEmpty I) :
    PBOOLE.msSub I X (msUnion I A) := fun i hi z hz => by
  have hu := hsub i hi z hz
  rw [def2 hi, PBOOLE.def4 hi, TARSKI.union_iff] at hu
  obtain ⟨y, hzy, hy⟩ := hu
  rcases (XBOOLE_0.def3 _ _ y).mp hy with hA | hBy
  · rw [def2 hi, TARSKI.union_iff]; exact ⟨y, hzy, hA⟩
  · obtain ⟨M, hM, hMB⟩ := PBOOLE.th134 hB hBne
    let K := FUNCT_4.override M (FUNCOP_1.dotArrow i y)
    have hK : PBOOLE.isManySortedSet I K := lm1 hM hi
    have hKB : PBOOLE.msMem I K B := fun j hj => by
      by_cases hji : j = i
      · subst hji; rw [override_dotArrow_at]; exact hBy
      · rw [override_dotArrow_ne hji]; exact hMB j hj
    have h0 := congrArg (fun f => FUNCT_1.apply f i) (hdisj K hK hKB)
    rw [PBOOLE.def5 hi, override_dotArrow_at, PBOOLE.th5] at h0
    exact ((XBOOLE_0.empty_iff z).mp (h0 ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hzy, hz⟩)).elim

/-- `MBOOLEAN:36` (cf. `RLVECT_3:34`): a finite-yielding non-empty chain `A` of ManySortedSets contains `union A`. -/
theorem th36 {I A : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hAfin : FINSET_1.isFiniteYielding A)
    (hAne : RELAT_1.isEmptyYielding A)
    (hchain : ∀ X Y, PBOOLE.isManySortedSet I X → PBOOLE.isManySortedSet I Y →
      PBOOLE.msMem I X A → PBOOLE.msMem I Y A →
      PBOOLE.msSub I X Y ∨ PBOOLE.msSub I Y X) :
    PBOOLE.msMem I (msUnion I A) A := fun i hi => by
  rw [def2 hi]
  have hi_dom : i ∈ RELAT_1.dom A := hA.2.symm ▸ hi
  have hAi_fin : FINSET_1.isFinite (FUNCT_1.apply A i) :=
    hAfin (FUNCT_1.apply A i) ((FUNCT_1.def3 hA.1.2).mpr ⟨i, hi_dom, rfl⟩)
  have hAi_ne : FUNCT_1.apply A i ≠ ∅ := (PBOOLE.def13_redef hA).mp hAne i hi
  have hAi_chain : ∀ X9 Y9, X9 ∈ FUNCT_1.apply A i → Y9 ∈ FUNCT_1.apply A i → X9 ⊆ Y9 ∨ Y9 ⊆ X9 := by
    intro X9 Y9 hX9 hY9
    obtain ⟨M, hM, hMA⟩ := PBOOLE.th134 hA hAne
    let K1 := FUNCT_4.override M (FUNCOP_1.dotArrow i X9)
    let K2 := FUNCT_4.override M (FUNCOP_1.dotArrow i Y9)
    have hK1 : PBOOLE.isManySortedSet I K1 := lm1 hM hi
    have hK2 : PBOOLE.isManySortedSet I K2 := lm1 hM hi
    have hK1A : PBOOLE.msMem I K1 A := fun j hj => by
      by_cases hji : j = i
      · subst hji; rw [override_dotArrow_at]; exact hX9
      · rw [override_dotArrow_ne hji]; exact hMA j hj
    have hK2A : PBOOLE.msMem I K2 A := fun j hj => by
      by_cases hji : j = i
      · subst hji; rw [override_dotArrow_at]; exact hY9
      · rw [override_dotArrow_ne hji]; exact hMA j hj
    rcases hchain K1 K2 hK1 hK2 hK1A hK2A with h12 | h21
    · left; have h := h12 i hi; rw [override_dotArrow_at, override_dotArrow_at] at h; exact h
    · right; have h := h21 i hi; rw [override_dotArrow_at, override_dotArrow_at] at h; exact h
  exact CARD_2.th62 hAi_ne hAi_fin hAi_chain

end MBOOLEAN
