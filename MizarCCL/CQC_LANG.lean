module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.ORDINAL1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_4
public import MizarCCL.NUMBERS
public import MizarCCL.XREAL_0
public import MizarCCL.XXREAL_0
public import MizarCCL.FINSEQ_1
public import MizarCCL.QC_LANG1
public import MizarCCL.QC_LANG2
public import MizarCCL.QC_LANG3

@[expose] public section

namespace CQC_LANG

open TARSKI Classical

universe u

local infix:50 " ≤ᵉ " => XXREAL_0.le

-- ============================================================================
-- Section 1: QC-variables partition, Substitutions, Subst(l, f) (Th1-Th3)
-- ============================================================================

/-- `CQC_LANG:1` (`Th1`): `x ∈ QC-variables(A) ↔ x ∈ fixed ∨ x ∈ free ∨ x ∈ bound`. -/
theorem th1 {A x : TarskiSet.{u}} :
    x ∈ QC_LANG1.QCVariables A ↔
      x ∈ QC_LANG1.fixedQCVariables A ∨ x ∈ QC_LANG1.freeQCVariables A ∨ x ∈ QC_LANG1.boundQCVariables A := by
  unfold QC_LANG1.QCVariables QC_LANG1.fixedQCVariables QC_LANG1.freeQCVariables QC_LANG1.boundQCVariables
  rw [XBOOLE_0.unionSet_iff]
  constructor
  · rintro (hfree | hbf)
    · exact Or.inr (Or.inl hfree)
    · obtain ⟨i, y, hi, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hbf
      rcases (TARSKI.def2 _ _ _).mp hi with rfl | rfl
      · exact Or.inr (Or.inr ((ZFMISC_1.def2 _ _ _).mpr ⟨QC_LANG1.num4, y, (TARSKI.def1 _ _).mpr rfl, hy, rfl⟩))
      · exact Or.inl ((ZFMISC_1.def2 _ _ _).mpr ⟨QC_LANG1.num5, y, (TARSKI.def1 _ _).mpr rfl, hy, rfl⟩)
  · rintro (hfix | hfree | hbd)
    · obtain ⟨i, y, hi, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hfix
      rw [(TARSKI.def1 _ _).mp hi]
      exact Or.inr ((ZFMISC_1.def2 _ _ _).mpr ⟨QC_LANG1.num5, y, (TARSKI.def2 _ _ _).mpr (Or.inr rfl), hy, rfl⟩)
    · exact Or.inl hfree
    · obtain ⟨i, y, hi, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hbd
      rw [(TARSKI.def1 _ _).mp hi]
      exact Or.inr ((ZFMISC_1.def2 _ _ _).mpr ⟨QC_LANG1.num4, y, (TARSKI.def2 _ _ _).mpr (Or.inl rfl), hy, rfl⟩)

/-- `CQC_LANG:mode 1`: `Substitution of A` = `PartFunc of free_QC-variables(A), QC-variables(A)`. -/
def isSubstitution (A f : TarskiSet.{u}) : Prop :=
  PARTFUN1.isPartFunc f (QC_LANG1.freeQCVariables A) (QC_LANG1.QCVariables A)

theorem subst_exists {A l f : TarskiSet.{u}}
    (hl : FINSEQ_1.isFinSequenceOf (QC_LANG1.QCVariables A) l)
    (hf : isSubstitution A f) :
    ∃ s, FINSEQ_1.isFinSequenceOf (QC_LANG1.QCVariables A) s ∧
      FINSEQ_1.len s = FINSEQ_1.len l ∧
      ∀ k, ORDINAL1.isNatural k → QC_LANG1.num1 ≤ᵉ k → k ≤ᵉ FINSEQ_1.len l →
        (FUNCT_1.apply l k ∈ RELAT_1.dom f → FUNCT_1.apply s k = FUNCT_1.apply f (FUNCT_1.apply l k)) ∧
        (FUNCT_1.apply l k ∉ RELAT_1.dom f → FUNCT_1.apply s k = FUNCT_1.apply l k) := by
  have hln := FINSEQ_1.len_isNatural hl.1
  let val : TarskiSet.{u} → TarskiSet.{u} := fun k =>
    if FUNCT_1.apply l k ∈ RELAT_1.dom f then FUNCT_1.apply f (FUNCT_1.apply l k) else FUNCT_1.apply l k
  obtain ⟨s, hsfun, hsdom, hsapp⟩ := FUNCT_1.sch_Lambda (FINSEQ_1.Seg (FINSEQ_1.len l)) val
  have hsfs : FINSEQ_1.isFinSequence s := ⟨hsfun, FINSEQ_1.len l, hln, hsdom⟩
  have hslen : FINSEQ_1.len s = FINSEQ_1.len l := FINSEQ_1.th6 (FINSEQ_1.len_isNatural hsfs) hln ((FINSEQ_1.def3 hsfs).trans hsdom)
  have hsrng : RELAT_1.rng s ⊆ QC_LANG1.QCVariables A := by
    intro y hy
    obtain ⟨k, hkdom, rfl⟩ := (FUNCT_1.def3 hsfun.2).mp hy
    have hkseg : k ∈ FINSEQ_1.Seg (FINSEQ_1.len l) := hsdom ▸ hkdom
    rw [hsapp k hkseg]; dsimp only [val]
    by_cases hdom : FUNCT_1.apply l k ∈ RELAT_1.dom f
    · rw [ite_eq_left hdom]
      have hpair : TARSKI.pair (FUNCT_1.apply l k) (FUNCT_1.apply f (FUNCT_1.apply l k)) ∈ f :=
        (FUNCT_1.def2 (f := f) (x := FUNCT_1.apply l k)).1 hdom
      obtain ⟨a, b, _, hb, hab⟩ := (ZFMISC_1.def2 _ _ _).mp (hf.2 _ hpair)
      exact (XTUPLE_0.th1 hab).2 ▸ hb
    · rw [ite_eq_right hdom]
      have hkdom_l : k ∈ RELAT_1.dom l := (FINSEQ_1.def3 hl.1) ▸ hkseg
      exact hl.2 _ ((FUNCT_1.def3 hl.1.1.2).mpr ⟨_, hkdom_l, rfl⟩)
  refine ⟨s, ⟨hsfs, hsrng⟩, hslen, fun k hk h1 h2 => ?_⟩
  have hkseg : k ∈ FINSEQ_1.Seg (FINSEQ_1.len l) := (FINSEQ_1.th1 hk).mpr ⟨h1, h2⟩
  rw [hsapp k hkseg]; dsimp only [val]
  exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

/-- `CQC_LANG:def 1` (`Def1`): `Subst(l, f)` on a `FinSequence of QC-variables(A)`. -/
noncomputable def Subst (A l f : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : FINSEQ_1.isFinSequenceOf (QC_LANG1.QCVariables A) l ∧ isSubstitution A f
        then Classical.choose (subst_exists h.1 h.2)
        else ∅

theorem def1 {A l f : TarskiSet.{u}}
    (hl : FINSEQ_1.isFinSequenceOf (QC_LANG1.QCVariables A) l)
    (hf : isSubstitution A f) :
    FINSEQ_1.isFinSequenceOf (QC_LANG1.QCVariables A) (Subst A l f) ∧
    FINSEQ_1.len (Subst A l f) = FINSEQ_1.len l ∧
    ∀ k, ORDINAL1.isNatural k → QC_LANG1.num1 ≤ᵉ k → k ≤ᵉ FINSEQ_1.len l →
      (FUNCT_1.apply l k ∈ RELAT_1.dom f → FUNCT_1.apply (Subst A l f) k = FUNCT_1.apply f (FUNCT_1.apply l k)) ∧
      (FUNCT_1.apply l k ∉ RELAT_1.dom f → FUNCT_1.apply (Subst A l f) k = FUNCT_1.apply l k) := by
  classical
  unfold Subst; rw [dite_eq_left ⟨hl, hf⟩]
  exact Classical.choose_spec (subst_exists hl hf)

theorem Subst_isQCVariableList {A k l f : TarskiSet.{u}}
    (hl : QC_LANG1.isQCVariableList k A l) (hf : isSubstitution A f) :
    QC_LANG1.isQCVariableList k A (Subst A l f) :=
  ⟨(def1 hl.1 hf).1, (def1 hl.1 hf).2.1.trans hl.2⟩

/-- `CQC_LANG:2` (`Th2`): `a .--> x` is a `Substitution of A`. -/
theorem th2 {A x a : TarskiSet.{u}}
    (hx : x ∈ QC_LANG1.boundQCVariables A) (ha : a ∈ QC_LANG1.freeQCVariables A) :
    isSubstitution A (FUNCOP_1.dotArrow a x) := by
  refine ⟨FUNCOP_1.dotArrow_isFunction a x, fun p hp => ?_⟩
  obtain ⟨u, v, rfl⟩ := (FUNCOP_1.dotArrow_isFunction a x).1 p hp
  have hudom : u ∈ RELAT_1.dom (FUNCOP_1.dotArrow a x) := RELAT_1.pair_mem_dom hp
  have hus : u ∈ TARSKI.singleton a := by rw [FUNCOP_1.dotArrow_eq, FUNCOP_1.mapsTo_dom] at hudom; exact hudom
  have hu : u = a := (TARSKI.def1 a u).mp hus
  have hv : v = x := by
    have hpair := (FUNCT_1.def2 (f := FUNCOP_1.dotArrow a x) (x := u)).1 hudom
    have hv1 : v = FUNCT_1.apply (FUNCOP_1.dotArrow a x) u := (FUNCOP_1.dotArrow_isFunction a x).2 u v _ hp hpair
    rw [hv1, FUNCOP_1.dotArrow_eq, FUNCOP_1.th7 hus]
  exact (ZFMISC_1.def2 _ _ _).mpr ⟨u, v, hu ▸ ha, hv ▸ QC_LANG1.boundQCVariables_subset A _ hx, rfl⟩

/-- `CQC_LANG:3` (`Th3`): pointwise action of `Subst(l, a .--> x)`. -/
theorem th3 {A x a l k : TarskiSet.{u}}
    (hx : x ∈ QC_LANG1.boundQCVariables A) (ha : a ∈ QC_LANG1.freeQCVariables A)
    (hl : FINSEQ_1.isFinSequenceOf (QC_LANG1.QCVariables A) l)
    (hk : ORDINAL1.isNatural k) (h1 : QC_LANG1.num1 ≤ᵉ k) (h2 : k ≤ᵉ FINSEQ_1.len l) :
    (FUNCT_1.apply l k = a → FUNCT_1.apply (Subst A l (FUNCOP_1.dotArrow a x)) k = x) ∧
    (FUNCT_1.apply l k ≠ a → FUNCT_1.apply (Subst A l (FUNCOP_1.dotArrow a x)) k = FUNCT_1.apply l k) := by
  have hf := th2 hx ha
  have hdom : RELAT_1.dom (FUNCOP_1.dotArrow a x) = TARSKI.singleton a := FUNCOP_1.mapsTo_dom _ _
  have hspec := (def1 hl hf).2.2 k hk h1 h2
  constructor
  · intro heq
    have hin : FUNCT_1.apply l k ∈ RELAT_1.dom (FUNCOP_1.dotArrow a x) := by rw [hdom, TARSKI.def1]; exact heq
    rw [hspec.1 hin, heq, FUNCOP_1.dotArrow_eq, FUNCOP_1.th7 ((TARSKI.def1 a a).mpr rfl)]
  · intro hne
    have hnin : FUNCT_1.apply l k ∉ RELAT_1.dom (FUNCOP_1.dotArrow a x) := by rw [hdom, TARSKI.def1]; exact hne
    exact hspec.2 hnin

-- ============================================================================
-- Section 2: CQC-WFF(A), CQC-variable_list, Closure Properties (Def2, Th4-Th14)
-- ============================================================================

/-- `CQC_LANG:def 2` (`Def2`): `CQC-WFF(A) = { s ∈ QC-WFF(A) | Fixed s = ∅ ∧ Free s = ∅ }`. -/
noncomputable def CQCWFF (A : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (QC_LANG1.QCWFF A)
    (fun s => QC_LANG3.Fixed A s = ∅ ∧ QC_LANG3.Free A s = ∅))

theorem mem_CQCWFF {A p : TarskiSet.{u}} :
    p ∈ CQCWFF A ↔ p ∈ QC_LANG1.QCWFF A ∧ QC_LANG3.Fixed A p = ∅ ∧ QC_LANG3.Free A p = ∅ := by
  unfold CQCWFF
  exact Classical.choose_spec (XBOOLE_0.sch_separation (QC_LANG1.QCWFF A)
    (fun s => QC_LANG3.Fixed A s = ∅ ∧ QC_LANG3.Free A s = ∅)) p

theorem CQCWFF_subset (A : TarskiSet.{u}) : CQCWFF A ⊆ QC_LANG1.QCWFF A :=
  fun _ hp => (mem_CQCWFF.mp hp).1

/-- `CQC_LANG:4` (`Th4`): `p ∈ QC-WFF(A) → (p ∈ CQC-WFF(A) ↔ Fixed p = ∅ ∧ Free p = ∅)`. -/
theorem th4 {A p : TarskiSet.{u}} (hp : p ∈ QC_LANG1.QCWFF A) :
    p ∈ CQCWFF A ↔ QC_LANG3.Fixed A p = ∅ ∧ QC_LANG3.Free A p = ∅ :=
  ⟨fun h => (mem_CQCWFF.mp h).2, fun h => mem_CQCWFF.mpr ⟨hp, h⟩⟩

/-- `CQC_LANG:6` (`Th6`): `VERUM(A) ∈ CQC-WFF(A)`. -/
theorem th6 {A : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    QC_LANG1.VERUM A ∈ CQCWFF A :=
  (th4 (QC_LANG1.VERUM_mem hA)).mpr ⟨QC_LANG3.th63 hA, QC_LANG3.th53 hA⟩

/-- Registration: `CQC-WFF(A)` is non-empty. -/
theorem CQCWFF_nonempty {A : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) : CQCWFF A ≠ ∅ :=
  fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ th6 hA)

/-- `CQC_LANG:mode 2`: `CQC-variable_list of k, A` = `bound_QC-variables(A)`-valued `QC-variable_list of k, A`. -/
def isCQCVariableList (k A l : TarskiSet.{u}) : Prop :=
  QC_LANG1.isQCVariableList k A l ∧ RELAT_1.rng l ⊆ QC_LANG1.boundQCVariables A

/-- Registration: existence of a `CQC-variable_list of k, A`. -/
theorem exists_CQCVariableList {k A : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hk : ORDINAL1.isNatural k) : ∃ l, isCQCVariableList k A l := by
  obtain ⟨l, hlfs, hlen⟩ := FINSEQ_1.th19 (QC_LANG1.boundQCVariables_nonempty hA) hk
  exact ⟨l, ⟨⟨hlfs.1, fun z hz => QC_LANG1.boundQCVariables_subset A z (hlfs.2 z hz)⟩, hlen⟩, hlfs.2⟩

/-- `CQC_LANG:5` (`Th5`): characterization of `CQC-variable_list of k, A`. -/
theorem th5 {k A l : TarskiSet.{u}} (hl : QC_LANG1.isQCVariableList k A l) :
    isCQCVariableList k A l ↔
      QC_LANG3.variablesIn l (QC_LANG1.freeQCVariables A) = ∅ ∧
      QC_LANG3.variablesIn l (QC_LANG1.fixedQCVariables A) = ∅ := by
  constructor
  · intro ⟨_, hrng⟩
    constructor
    · exact TARSKI.th1 fun z =>
        ⟨fun hz => by
          obtain ⟨hzFr, j, hj, h1, h2, rfl⟩ := QC_LANG3.mem_variablesIn.mp hz
          have hjdom : j ∈ RELAT_1.dom l := (FINSEQ_1.def3 hl.1.1) ▸ (FINSEQ_1.th1 hj).mpr ⟨h1, h2⟩
          have hbd := hrng _ ((FUNCT_1.def3 hl.1.1.1.2).mpr ⟨j, hjdom, rfl⟩)
          exact False.elim (QC_LANG3.th34 hzFr hbd rfl),
         False.elim ∘ (XBOOLE_0.empty_iff z).mp⟩
    · exact TARSKI.th1 fun z =>
        ⟨fun hz => by
          obtain ⟨hzFi, j, hj, h1, h2, rfl⟩ := QC_LANG3.mem_variablesIn.mp hz
          have hjdom : j ∈ RELAT_1.dom l := (FINSEQ_1.def3 hl.1.1) ▸ (FINSEQ_1.th1 hj).mpr ⟨h1, h2⟩
          have hbd := hrng _ ((FUNCT_1.def3 hl.1.1.1.2).mpr ⟨j, hjdom, rfl⟩)
          exact False.elim (QC_LANG3.th33 hzFi hbd rfl),
         False.elim ∘ (XBOOLE_0.empty_iff z).mp⟩
  · intro ⟨hFr, hFi⟩
    refine ⟨hl, fun y hy => ?_⟩
    obtain ⟨j, hjdom, rfl⟩ := (FUNCT_1.def3 hl.1.1.1.2).mp hy
    have hjseg : j ∈ FINSEQ_1.Seg (FINSEQ_1.len l) := (FINSEQ_1.def3 hl.1.1).symm ▸ hjdom
    obtain ⟨hjN, h1, h2⟩ := (FINSEQ_1.def1 (FINSEQ_1.len l) j).mp hjseg
    have hvar : FUNCT_1.apply l j ∈ QC_LANG1.QCVariables A := hl.1.2 _ hy
    rcases th1.mp hvar with hfix | hfree | hbd
    · exact False.elim ((XBOOLE_0.empty_iff _).mp (hFi ▸ QC_LANG3.mem_variablesIn.mpr ⟨hfix, j, hjN, h1, h2, rfl⟩))
    · exact False.elim ((XBOOLE_0.empty_iff _).mp (hFr ▸ QC_LANG3.mem_variablesIn.mpr ⟨hfree, j, hjN, h1, h2, rfl⟩))
    · exact hbd

/-- `CQC_LANG:7` (`Th7`): `P!l ∈ CQC-WFF(A) ↔ variablesIn l free = ∅ ∧ variablesIn l fixed = ∅`. -/
theorem th7 {k A P l : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hk : ORDINAL1.isNatural k) (hP : P ∈ QC_LANG1.karyQCPredSymbols k A)
    (hl : QC_LANG1.isQCVariableList k A l) :
    QC_LANG1.predApp P l ∈ CQCWFF A ↔
      QC_LANG3.variablesIn l (QC_LANG1.freeQCVariables A) = ∅ ∧
      QC_LANG3.variablesIn l (QC_LANG1.fixedQCVariables A) = ∅ := by
  have hW : QC_LANG1.predApp P l ∈ QC_LANG1.QCWFF A := (QC_LANG1.th7 hA).2.1 k P l hk hP hl
  rw [th4 hW, QC_LANG3.th64 hA hk hP hl, QC_LANG3.th54 hA hk hP hl]
  exact ⟨And.symm, And.symm⟩

/-- Redefinition: for a `CQC-variable_list l`, `P!l ∈ CQC-WFF(A)`. -/
theorem predApp_CQCWFF {k A P l : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hk : ORDINAL1.isNatural k) (hP : P ∈ QC_LANG1.karyQCPredSymbols k A)
    (hl : isCQCVariableList k A l) :
    QC_LANG1.predApp P l ∈ CQCWFF A :=
  (th7 hA hk hP hl.1).mpr ((th5 hl.1).mp hl)

/-- `CQC_LANG:8` (`Th8`): `'not' p ∈ CQC-WFF(A) ↔ p ∈ CQC-WFF(A)`. -/
theorem th8 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ QC_LANG1.QCWFF A) :
    QC_LANG1.negForm p ∈ CQCWFF A ↔ p ∈ CQCWFF A := by
  rw [th4 (QC_LANG1.negForm_mem hA hp), th4 hp, QC_LANG3.th65 hA hp, QC_LANG3.th55 hA hp]

private theorem union_eq_empty_iff (X Y : TarskiSet.{u}) :
    XBOOLE_0.unionSet X Y = ∅ ↔ (X = ∅ ∧ Y = ∅) := by
  constructor
  · intro h
    exact ⟨TARSKI.th1 fun z => ⟨fun hz => h ▸ (XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inl hz), False.elim ∘ (XBOOLE_0.empty_iff z).mp⟩,
           TARSKI.th1 fun z => ⟨fun hz => h ▸ (XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inr hz), False.elim ∘ (XBOOLE_0.empty_iff z).mp⟩⟩
  · rintro ⟨rfl, rfl⟩; exact TARSKI.th1 fun z => by rw [XBOOLE_0.unionSet_iff]; exact ⟨fun h => h.elim id id, Or.inl⟩

/-- `CQC_LANG:9` (`Th9`): `p '&' q ∈ CQC-WFF(A) ↔ p ∈ CQC-WFF(A) ∧ q ∈ CQC-WFF(A)`. -/
theorem th9 {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    QC_LANG1.conjForm p q ∈ CQCWFF A ↔ (p ∈ CQCWFF A ∧ q ∈ CQCWFF A) := by
  rw [th4 (QC_LANG1.conjForm_mem hA hp hq), th4 hp, th4 hq, QC_LANG3.th67 hA hp hq, QC_LANG3.th57 hA hp hq,
      union_eq_empty_iff, union_eq_empty_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩, fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩

/-- `CQC_LANG:10` (`Th10`): `r, s ∈ CQC-WFF(A) → r => s ∈ CQC-WFF(A)`. -/
theorem th10 {A r s : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hr : r ∈ CQCWFF A) (hs : s ∈ CQCWFF A) : QC_LANG2.impForm r s ∈ CQCWFF A :=
  (th8 hA (QC_LANG1.conjForm_mem hA (CQCWFF_subset A _ hr) (QC_LANG1.negForm_mem hA (CQCWFF_subset A _ hs)))).mpr
    ((th9 hA (CQCWFF_subset A _ hr) (QC_LANG1.negForm_mem hA (CQCWFF_subset A _ hs))).mpr
      ⟨hr, (th8 hA (CQCWFF_subset A _ hs)).mpr hs⟩)

/-- `CQC_LANG:11` (`Th11`): `r, s ∈ CQC-WFF(A) → r 'or' s ∈ CQC-WFF(A)`. -/
theorem th11 {A r s : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hr : r ∈ CQCWFF A) (hs : s ∈ CQCWFF A) : QC_LANG2.orForm r s ∈ CQCWFF A :=
  th10 hA ((th8 hA (CQCWFF_subset A _ hr)).mpr hr) hs

/-- `CQC_LANG:12` (`Th12`): `r, s ∈ CQC-WFF(A) → r <=> s ∈ CQC-WFF(A)`. -/
theorem th12 {A r s : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hr : r ∈ CQCWFF A) (hs : s ∈ CQCWFF A) : QC_LANG2.iffForm r s ∈ CQCWFF A :=
  (th9 hA (QC_LANG2.impForm_mem hA (CQCWFF_subset A _ hr) (CQCWFF_subset A _ hs))
          (QC_LANG2.impForm_mem hA (CQCWFF_subset A _ hs) (CQCWFF_subset A _ hr))).mpr
    ⟨th10 hA hr hs, th10 hA hs hr⟩

/-- `CQC_LANG:13` (`Th13`): `All(x, p) ∈ CQC-WFF(A) ↔ p ∈ CQC-WFF(A)`. -/
theorem th13 {A x p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) :
    QC_LANG1.allForm x p ∈ CQCWFF A ↔ p ∈ CQCWFF A := by
  rw [th4 (QC_LANG1.allForm_mem hA hx hp), th4 hp, QC_LANG3.th68 hA hx hp, QC_LANG3.th58 hA hx hp]

/-- `CQC_LANG:14` (`Th14`): `r ∈ CQC-WFF(A) → Ex(x, r) ∈ CQC-WFF(A)`. -/
theorem th14 {A x r : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hr : r ∈ CQCWFF A) : QC_LANG2.exForm x r ∈ CQCWFF A :=
  (th8 hA (QC_LANG1.allForm_mem hA hx (QC_LANG1.negForm_mem hA (CQCWFF_subset A _ hr)))).mpr
    ((th13 hA hx (QC_LANG1.negForm_mem hA (CQCWFF_subset A _ hr))).mpr ((th8 hA (CQCWFF_subset A _ hr)).mpr hr))

-- ============================================================================
-- Section 3: CQC Induction & Recursion Schemes (9 schemes)
-- ============================================================================

/-- `CQC_LANG:sch 1` (`CQCInd`): structural induction on `CQC-WFF(A)`. -/
theorem sch_CQCInd {A : TarskiSet.{u}} {P : TarskiSet.{u} → Prop} (hA : QC_LANG1.isQCAlphabet A)
    (hVerum : P (QC_LANG1.VERUM A))
    (hAtom : ∀ k Q l, ORDINAL1.isNatural k → Q ∈ QC_LANG1.karyQCPredSymbols k A →
      isCQCVariableList k A l → P (QC_LANG1.predApp Q l))
    (hNeg : ∀ r, r ∈ CQCWFF A → P r → P (QC_LANG1.negForm r))
    (hConj : ∀ r s, r ∈ CQCWFF A → s ∈ CQCWFF A → P r → P s → P (QC_LANG1.conjForm r s))
    (hUniv : ∀ x r, x ∈ QC_LANG1.boundQCVariables A → r ∈ CQCWFF A → P r → P (QC_LANG1.allForm x r)) :
    ∀ r, r ∈ CQCWFF A → P r := by
  have hQ : ∀ q, q ∈ QC_LANG1.QCWFF A → (q ∈ CQCWFF A → P q) := by
    refine QC_LANG1.sch_QCInd hA (P := fun q => q ∈ CQCWFF A → P q) ?_ ?_ ?_ ?_ ?_
    · intro k Q l hk hQ hl hCQC
      exact hAtom k Q l hk hQ ((th5 hl).mpr ((th7 hA hk hQ hl).mp hCQC))
    · intro _; exact hVerum
    · intro q hq ih hCQC
      have hqC : q ∈ CQCWFF A := (th8 hA hq).mp hCQC
      exact hNeg q hqC (ih hqC)
    · intro q r hq hr ihq ihr hCQC
      have ⟨hqC, hrC⟩ := (th9 hA hq hr).mp hCQC
      exact hConj q r hqC hrC (ihq hqC) (ihr hrC)
    · intro x q hx hq ih hCQC
      have hqC : q ∈ CQCWFF A := (th13 hA hx hq).mp hCQC
      exact hUniv x q hx hqC (ih hqC)
  exact fun r hr => hQ r (CQCWFF_subset A r hr) hr

/-- Specification predicate for a structurally recursive function `F : CQC-WFF(Al) → D`. -/
def isCQCRecFunc (Al D V : TarskiSet.{u})
    (At : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (Neg : TarskiSet.{u} → TarskiSet.{u})
    (Conj Quant : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (F : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf F (CQCWFF Al) D ∧
  FUNCT_1.apply F (QC_LANG1.VERUM Al) = V ∧
  (∀ k P l, ORDINAL1.isNatural k → P ∈ QC_LANG1.karyQCPredSymbols k Al → isCQCVariableList k Al l →
    FUNCT_1.apply F (QC_LANG1.predApp P l) = At k P l) ∧
  (∀ r, r ∈ CQCWFF Al → FUNCT_1.apply F (QC_LANG1.negForm r) = Neg (FUNCT_1.apply F r)) ∧
  (∀ r s, r ∈ CQCWFF Al → s ∈ CQCWFF Al →
    FUNCT_1.apply F (QC_LANG1.conjForm r s) = Conj (FUNCT_1.apply F r) (FUNCT_1.apply F s)) ∧
  (∀ x r, x ∈ QC_LANG1.boundQCVariables Al → r ∈ CQCWFF Al →
    FUNCT_1.apply F (QC_LANG1.allForm x r) = Quant x (FUNCT_1.apply F r))

/-- `CQC_LANG:sch 2` (`CQCFuncEx`): existence of a structurally recursive function on `CQC-WFF(Al)`. -/
theorem sch_CQCFuncEx {Al D V : TarskiSet.{u}}
    {At : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {Neg : TarskiSet.{u} → TarskiSet.{u}}
    {Conj Quant : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hA : QC_LANG1.isQCAlphabet Al) (hD : D ≠ ∅) (hV : V ∈ D)
    (hAt : ∀ k P l, ORDINAL1.isNatural k → P ∈ QC_LANG1.karyQCPredSymbols k Al → isCQCVariableList k Al l → At k P l ∈ D)
    (hNeg : ∀ y, y ∈ D → Neg y ∈ D)
    (hConj : ∀ y1 y2, y1 ∈ D → y2 ∈ D → Conj y1 y2 ∈ D)
    (hQuant : ∀ x y, x ∈ QC_LANG1.boundQCVariables Al → y ∈ D → Quant x y ∈ D) :
    ∃ F, isCQCRecFunc Al D V At Neg Conj Quant F := by
  let At' : TarskiSet.{u} → TarskiSet.{u} := fun q =>
    if h : q ∈ CQCWFF Al ∧ QC_LANG1.isAtomic Al q then
      At (QC_LANG1.theArityOf (QC_LANG1.thePredSymbolOf q)) (QC_LANG1.thePredSymbolOf q) (QC_LANG1.theArgumentsOf Al q)
    else V
  let Quant' : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun q y =>
    if QC_LANG1.isUniversal Al q then Quant (QC_LANG1.boundIn Al q) y else V
  have hAt' : ∀ q, q ∈ QC_LANG1.QCWFF Al → At' q ∈ D := fun q _ => by
    dsimp only [At']
    by_cases h : q ∈ CQCWFF Al ∧ QC_LANG1.isAtomic Al q
    · rw [dite_eq_left h]
      obtain ⟨k, ll, P, hk, hP, hll, hPS, rfl⟩ := QC_LANG1.def22 h.2
      rw [hPS, QC_LANG1.th11 hP, QC_LANG1.def23_uniq hk hP hll]
      exact hAt k P ll hk hP ((th5 hll).mpr ((th7 hA hk hP hll).mp h.1))
    · rw [dite_eq_right h]; exact hV
  have hQuant' : ∀ q y, q ∈ QC_LANG1.QCWFF Al → y ∈ D → Quant' q y ∈ D := fun q y _ hy => by
    dsimp only [Quant']
    by_cases h : QC_LANG1.isUniversal Al q
    · rw [ite_eq_left h]; exact hQuant _ y (QC_LANG1.def27_28 h).1 hy
    · rw [ite_eq_right h]; exact hV
  obtain ⟨G, hGof, hGV, hGreq⟩ := QC_LANG1.sch_QCFuncEx hA hD hV At' Neg Conj Quant' hAt' hNeg hConj hQuant'
  have hGmem := FUNCT_2.th8 hGof (fun h => False.elim (hD h))
  obtain ⟨_, hGfun, rfl, hGdom, hGrng⟩ := (FUNCT_2.def2 _ _ _).mp hGmem
  let F := RELAT_1.restrict G (CQCWFF Al)
  have hFfun : FUNCT_1.isFunction F :=
    ⟨RELAT_1.restrict_isRelation G (CQCWFF Al),
     fun u v1 v2 h1 h2 => hGfun.2 u v1 v2 (RELAT_1.th59 _ h1) (RELAT_1.th59 _ h2)⟩
  have hFdom : RELAT_1.dom F = CQCWFF Al := TARSKI.th1 fun z => by
    rw [RELAT_1.th57, hGdom]; exact ⟨And.left, fun hz => ⟨hz, CQCWFF_subset Al z hz⟩⟩
  have hFrng : RELAT_1.rng F ⊆ D := fun y hy => by
    obtain ⟨u, hu⟩ := (RELAT_1.rng_iff F y).mp hy
    exact hGrng y (RELAT_1.pair_mem_rng (RELAT_1.th59 _ hu))
  have hFof : FUNCT_2.isFunctionOf F (CQCWFF Al) D := by
    refine ⟨⟨hFfun, fun p hp => ?_⟩, ⟨fun _ => hFdom, fun h0 => False.elim (hD h0)⟩⟩
    obtain ⟨u, v, rfl⟩ := hFfun.1 p hp
    have hudom : u ∈ RELAT_1.dom F := RELAT_1.pair_mem_dom hp
    have hvrng : v ∈ RELAT_1.rng F := RELAT_1.pair_mem_rng hp
    exact (ZFMISC_1.def2 _ _ _).mpr ⟨u, v, hFdom ▸ hudom, hFrng v hvrng, rfl⟩
  have hFapp : ∀ r, r ∈ CQCWFF Al → FUNCT_1.apply F r = FUNCT_1.apply G r := fun r hr =>
    FUNCT_1.th49 hGfun.2 (hFdom.symm ▸ hr)
  refine ⟨F, hFof, (hFapp _ (th6 hA)).trans hGV, ?_, ?_, ?_, ?_⟩
  · intro k P l hk hP hl
    have hCQC := predApp_CQCWFF hA hk hP hl
    have hAtq : QC_LANG1.isAtomic Al (QC_LANG1.predApp P l) := ⟨k, P, l, hk, hP, hl.1, rfl⟩
    rw [hFapp _ hCQC, (hGreq _ (CQCWFF_subset Al _ hCQC)).1 hAtq]
    dsimp only [At']; rw [dite_eq_left ⟨hCQC, hAtq⟩]
    have hPS : QC_LANG1.thePredSymbolOf (QC_LANG1.predApp P l) = P := by
      unfold QC_LANG1.thePredSymbolOf QC_LANG1.predApp
      rw [(FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence P) hl.1.1.1).2.1 QC_LANG1.num1
        (by rw [← FINSEQ_1.def3 (FINSEQ_1.singletonSeq_isFinSequence P), FINSEQ_1.len_singletonSeq]; exact (FINSEQ_1.th1 ZF_LANG.num1_isNat).mpr ⟨XXREAL_0.le_refl (XXREAL_0.real_isExtReal (NUMBERS.th15 _ (NUMBERS.th17 _ ((ORDINAL1.def12 _).mp ZF_LANG.num1_isNat)))), XXREAL_0.le_refl (XXREAL_0.real_isExtReal (NUMBERS.th15 _ (NUMBERS.th17 _ ((ORDINAL1.def12 _).mp ZF_LANG.num1_isNat))))⟩),
        (FINSEQ_1.def8 P).2]
    rw [hPS, QC_LANG1.th11 hP, QC_LANG1.def23_uniq hk hP hl.1]
  · intro r hr
    have hrW := CQCWFF_subset Al r hr
    have hnCQC := (th8 hA hrW).mpr hr
    rw [hFapp _ hnCQC, (hGreq _ (CQCWFF_subset Al _ hnCQC)).2.1 ⟨r, hrW, rfl⟩, QC_LANG2.th1 hA hrW, hFapp r hr]
  · intro r s hr hs
    have hrW := CQCWFF_subset Al r hr; have hsW := CQCWFF_subset Al s hs
    have hcCQC := (th9 hA hrW hsW).mpr ⟨hr, hs⟩
    have ⟨hl, hrt⟩ := QC_LANG2.th4 hA hrW hsW
    rw [hFapp _ hcCQC, (hGreq _ (CQCWFF_subset Al _ hcCQC)).2.2.1 ⟨r, s, hrW, hsW, rfl⟩, hl, hrt, hFapp r hr, hFapp s hs]
  · intro x r hx hr
    have hrW := CQCWFF_subset Al r hr
    have huCQC := (th13 hA hx hrW).mpr hr
    have ⟨hb, hsc⟩ := QC_LANG2.th7 hA hx hrW
    rw [hFapp _ huCQC, (hGreq _ (CQCWFF_subset Al _ huCQC)).2.2.2 ⟨x, r, hx, hrW, rfl⟩]
    dsimp only [Quant']; rw [ite_eq_left ⟨x, r, hx, hrW, rfl⟩, hb, hsc, hFapp r hr]

/-- `CQC_LANG:sch 3` (`CQCFuncUniq`): uniqueness of a structurally recursive function on `CQC-WFF(Al)`. -/
theorem sch_CQCFuncUniq {Al D V F1 F2 : TarskiSet.{u}}
    {At : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {Neg : TarskiSet.{u} → TarskiSet.{u}}
    {Conj Quant : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hA : QC_LANG1.isQCAlphabet Al) (hD : D ≠ ∅)
    (h1 : isCQCRecFunc Al D V At Neg Conj Quant F1)
    (h2 : isCQCRecFunc Al D V At Neg Conj Quant F2) : F1 = F2 := by
  have h1m := FUNCT_2.th8 h1.1 (fun h => False.elim (hD h))
  have h2m := FUNCT_2.th8 h2.1 (fun h => False.elim (hD h))
  obtain ⟨_, hf1, rfl, hdom1, _⟩ := (FUNCT_2.def2 _ _ _).mp h1m
  obtain ⟨_, hf2, rfl, hdom2, _⟩ := (FUNCT_2.def2 _ _ _).mp h2m
  apply FUNCT_1.th2 hf1 hf2 (hdom1.trans hdom2.symm)
  intro r hr
  refine sch_CQCInd hA (P := fun r => FUNCT_1.apply F1 r = FUNCT_1.apply F2 r) ?_ ?_ ?_ ?_ ?_ r (hdom1 ▸ hr)
  · exact h1.2.1.trans h2.2.1.symm
  · intro k Q l hk hQ hl; exact (h1.2.2.1 k Q l hk hQ hl).trans (h2.2.2.1 k Q l hk hQ hl).symm
  · intro q hq ih; rw [h1.2.2.2.1 q hq, h2.2.2.2.1 q hq, ih]
  · intro q s hq hs ihq ihs; rw [h1.2.2.2.2.1 q s hq hs, h2.2.2.2.2.1 q s hq hs, ihq, ihs]
  · intro x q hx hq ih; rw [h1.2.2.2.2.2 x q hx hq, h2.2.2.2.2.2 x q hx hq, ih]

/-- `CQC_LANG:sch 4` (`CQCDefcorrectness`): existence and uniqueness of a recursively defined value at `p ∈ CQC-WFF(Al)`. -/
theorem sch_CQCDefcorrectness {Al D V p : TarskiSet.{u}}
    {At : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {Neg : TarskiSet.{u} → TarskiSet.{u}}
    {Conj Quant : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hA : QC_LANG1.isQCAlphabet Al) (hD : D ≠ ∅) (hp : p ∈ CQCWFF Al) (hV : V ∈ D)
    (hAt : ∀ k P l, ORDINAL1.isNatural k → P ∈ QC_LANG1.karyQCPredSymbols k Al → isCQCVariableList k Al l → At k P l ∈ D)
    (hNeg : ∀ y, y ∈ D → Neg y ∈ D)
    (hConj : ∀ y1 y2, y1 ∈ D → y2 ∈ D → Conj y1 y2 ∈ D)
    (hQuant : ∀ x y, x ∈ QC_LANG1.boundQCVariables Al → y ∈ D → Quant x y ∈ D) :
    (∃ d F, d ∈ D ∧ isCQCRecFunc Al D V At Neg Conj Quant F ∧ d = FUNCT_1.apply F p) ∧
    (∀ d1 d2,
      (∃ F1, isCQCRecFunc Al D V At Neg Conj Quant F1 ∧ d1 = FUNCT_1.apply F1 p) →
      (∃ F2, isCQCRecFunc Al D V At Neg Conj Quant F2 ∧ d2 = FUNCT_1.apply F2 p) → d1 = d2) := by
  constructor
  · obtain ⟨F, hF⟩ := sch_CQCFuncEx hA hD hV hAt hNeg hConj hQuant
    have hmem := FUNCT_2.th8 hF.1 (fun h => False.elim (hD h))
    obtain ⟨_, hFfun, rfl, hFdom, hFrng⟩ := (FUNCT_2.def2 _ _ _).mp hmem
    exact ⟨FUNCT_1.apply F p, F, hFrng _ ((FUNCT_1.def3 hFfun.2).mpr ⟨p, hFdom.symm ▸ hp, rfl⟩), hF, rfl⟩
  · intro d1 d2 ⟨F1, h1, hd1⟩ ⟨F2, h2, hd2⟩
    rw [hd1, hd2, sch_CQCFuncUniq hA hD h1 h2]

/-- `CQC_LANG:sch 5` (`CQCDefVERUM`): evaluation at `VERUM(Al)`. -/
theorem sch_CQCDefVERUM {Al D V : TarskiSet.{u}}
    {G : TarskiSet.{u} → TarskiSet.{u}}
    {At : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {Neg : TarskiSet.{u} → TarskiSet.{u}}
    {Conj Quant : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hA : QC_LANG1.isQCAlphabet Al) (hD : D ≠ ∅) (hV : V ∈ D)
    (hAt : ∀ k P l, ORDINAL1.isNatural k → P ∈ QC_LANG1.karyQCPredSymbols k Al → isCQCVariableList k Al l → At k P l ∈ D)
    (hNeg : ∀ y, y ∈ D → Neg y ∈ D)
    (hConj : ∀ y1 y2, y1 ∈ D → y2 ∈ D → Conj y1 y2 ∈ D)
    (hQuant : ∀ x y, x ∈ QC_LANG1.boundQCVariables Al → y ∈ D → Quant x y ∈ D)
    (hG : ∀ p d, p ∈ CQCWFF Al → d ∈ D →
      (d = G p ↔ ∃ F, isCQCRecFunc Al D V At Neg Conj Quant F ∧ d = FUNCT_1.apply F p)) :
    G (QC_LANG1.VERUM Al) = V := by
  obtain ⟨⟨d, F, hd, hF, hEq⟩, _⟩ := sch_CQCDefcorrectness hA hD (th6 hA) hV hAt hNeg hConj hQuant
  rw [← (hG _ d (th6 hA) hd).mpr ⟨F, hF, hEq⟩, hEq, hF.2.1]

/-- `CQC_LANG:sch 6` (`CQCDefatomic`): evaluation at `P!l`. -/
theorem sch_CQCDefatomic {Al D V k P l : TarskiSet.{u}}
    {G : TarskiSet.{u} → TarskiSet.{u}}
    {At : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {Neg : TarskiSet.{u} → TarskiSet.{u}}
    {Conj Quant : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hA : QC_LANG1.isQCAlphabet Al) (hD : D ≠ ∅) (hV : V ∈ D)
    (hk : ORDINAL1.isNatural k) (hP : P ∈ QC_LANG1.karyQCPredSymbols k Al) (hl : isCQCVariableList k Al l)
    (hAt : ∀ k P l, ORDINAL1.isNatural k → P ∈ QC_LANG1.karyQCPredSymbols k Al → isCQCVariableList k Al l → At k P l ∈ D)
    (hNeg : ∀ y, y ∈ D → Neg y ∈ D)
    (hConj : ∀ y1 y2, y1 ∈ D → y2 ∈ D → Conj y1 y2 ∈ D)
    (hQuant : ∀ x y, x ∈ QC_LANG1.boundQCVariables Al → y ∈ D → Quant x y ∈ D)
    (hG : ∀ p d, p ∈ CQCWFF Al → d ∈ D →
      (d = G p ↔ ∃ F, isCQCRecFunc Al D V At Neg Conj Quant F ∧ d = FUNCT_1.apply F p)) :
    G (QC_LANG1.predApp P l) = At k P l := by
  have hCQC := predApp_CQCWFF hA hk hP hl
  obtain ⟨⟨d, F, hd, hF, hEq⟩, _⟩ := sch_CQCDefcorrectness hA hD hCQC hV hAt hNeg hConj hQuant
  rw [← (hG _ d hCQC hd).mpr ⟨F, hF, hEq⟩, hEq, hF.2.2.1 k P l hk hP hl]

/-- `CQC_LANG:sch 7` (`CQCDefnegative`): evaluation at `'not' r`. -/
theorem sch_CQCDefnegative {Al D V r : TarskiSet.{u}}
    {G : TarskiSet.{u} → TarskiSet.{u}}
    {At : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {Neg : TarskiSet.{u} → TarskiSet.{u}}
    {Conj Quant : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hA : QC_LANG1.isQCAlphabet Al) (hD : D ≠ ∅) (hV : V ∈ D) (hr : r ∈ CQCWFF Al)
    (hAt : ∀ k P l, ORDINAL1.isNatural k → P ∈ QC_LANG1.karyQCPredSymbols k Al → isCQCVariableList k Al l → At k P l ∈ D)
    (hNeg : ∀ y, y ∈ D → Neg y ∈ D)
    (hConj : ∀ y1 y2, y1 ∈ D → y2 ∈ D → Conj y1 y2 ∈ D)
    (hQuant : ∀ x y, x ∈ QC_LANG1.boundQCVariables Al → y ∈ D → Quant x y ∈ D)
    (hG : ∀ p d, p ∈ CQCWFF Al → d ∈ D →
      (d = G p ↔ ∃ F, isCQCRecFunc Al D V At Neg Conj Quant F ∧ d = FUNCT_1.apply F p)) :
    G (QC_LANG1.negForm r) = Neg (G r) := by
  have hnr := (th8 hA (CQCWFF_subset Al r hr)).mpr hr
  obtain ⟨⟨d, F, hd, hF, hEq⟩, _⟩ := sch_CQCDefcorrectness hA hD hnr hV hAt hNeg hConj hQuant
  have hmem := FUNCT_2.th8 hF.1 (fun h => False.elim (hD h))
  obtain ⟨_, hFfun, rfl, hFdom, hFrng⟩ := (FUNCT_2.def2 _ _ _).mp hmem
  have hrD : FUNCT_1.apply F r ∈ D := hFrng _ ((FUNCT_1.def3 hFfun.2).mpr ⟨r, hFdom.symm ▸ hr, rfl⟩)
  rw [← (hG _ d hnr hd).mpr ⟨F, hF, hEq⟩, hEq, hF.2.2.2.1 r hr, (hG r _ hr hrD).mpr ⟨F, hF, rfl⟩]

/-- `CQC_LANG:sch 8` (`QCDefconjunctive`): evaluation at `r '&' s`. -/
theorem sch_QCDefconjunctive {Al D V r s : TarskiSet.{u}}
    {G : TarskiSet.{u} → TarskiSet.{u}}
    {At : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {Neg : TarskiSet.{u} → TarskiSet.{u}}
    {Conj Quant : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hA : QC_LANG1.isQCAlphabet Al) (hD : D ≠ ∅) (hV : V ∈ D) (hr : r ∈ CQCWFF Al) (hs : s ∈ CQCWFF Al)
    (hAt : ∀ k P l, ORDINAL1.isNatural k → P ∈ QC_LANG1.karyQCPredSymbols k Al → isCQCVariableList k Al l → At k P l ∈ D)
    (hNeg : ∀ y, y ∈ D → Neg y ∈ D)
    (hConj : ∀ y1 y2, y1 ∈ D → y2 ∈ D → Conj y1 y2 ∈ D)
    (hQuant : ∀ x y, x ∈ QC_LANG1.boundQCVariables Al → y ∈ D → Quant x y ∈ D)
    (hG : ∀ p d, p ∈ CQCWFF Al → d ∈ D →
      (d = G p ↔ ∃ F, isCQCRecFunc Al D V At Neg Conj Quant F ∧ d = FUNCT_1.apply F p)) :
    G (QC_LANG1.conjForm r s) = Conj (G r) (G s) := by
  have hrs := (th9 hA (CQCWFF_subset Al r hr) (CQCWFF_subset Al s hs)).mpr ⟨hr, hs⟩
  obtain ⟨⟨d, F, hd, hF, hEq⟩, _⟩ := sch_CQCDefcorrectness hA hD hrs hV hAt hNeg hConj hQuant
  have hmem := FUNCT_2.th8 hF.1 (fun h => False.elim (hD h))
  obtain ⟨_, hFfun, rfl, hFdom, hFrng⟩ := (FUNCT_2.def2 _ _ _).mp hmem
  have hrD : FUNCT_1.apply F r ∈ D := hFrng _ ((FUNCT_1.def3 hFfun.2).mpr ⟨r, hFdom.symm ▸ hr, rfl⟩)
  have hsD : FUNCT_1.apply F s ∈ D := hFrng _ ((FUNCT_1.def3 hFfun.2).mpr ⟨s, hFdom.symm ▸ hs, rfl⟩)
  rw [← (hG _ d hrs hd).mpr ⟨F, hF, hEq⟩, hEq, hF.2.2.2.2.1 r s hr hs,
      (hG r _ hr hrD).mpr ⟨F, hF, rfl⟩, (hG s _ hs hsD).mpr ⟨F, hF, rfl⟩]

/-- `CQC_LANG:sch 9` (`QCDefuniversal`): evaluation at `All(x, r)`. -/
theorem sch_QCDefuniversal {Al D V x r : TarskiSet.{u}}
    {G : TarskiSet.{u} → TarskiSet.{u}}
    {At : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {Neg : TarskiSet.{u} → TarskiSet.{u}}
    {Conj Quant : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hA : QC_LANG1.isQCAlphabet Al) (hD : D ≠ ∅) (hV : V ∈ D)
    (hx : x ∈ QC_LANG1.boundQCVariables Al) (hr : r ∈ CQCWFF Al)
    (hAt : ∀ k P l, ORDINAL1.isNatural k → P ∈ QC_LANG1.karyQCPredSymbols k Al → isCQCVariableList k Al l → At k P l ∈ D)
    (hNeg : ∀ y, y ∈ D → Neg y ∈ D)
    (hConj : ∀ y1 y2, y1 ∈ D → y2 ∈ D → Conj y1 y2 ∈ D)
    (hQuant : ∀ x y, x ∈ QC_LANG1.boundQCVariables Al → y ∈ D → Quant x y ∈ D)
    (hG : ∀ p d, p ∈ CQCWFF Al → d ∈ D →
      (d = G p ↔ ∃ F, isCQCRecFunc Al D V At Neg Conj Quant F ∧ d = FUNCT_1.apply F p)) :
    G (QC_LANG1.allForm x r) = Quant x (G r) := by
  have hur := (th13 hA hx (CQCWFF_subset Al r hr)).mpr hr
  obtain ⟨⟨d, F, hd, hF, hEq⟩, _⟩ := sch_CQCDefcorrectness hA hD hur hV hAt hNeg hConj hQuant
  have hmem := FUNCT_2.th8 hF.1 (fun h => False.elim (hD h))
  obtain ⟨_, hFfun, rfl, hFdom, hFrng⟩ := (FUNCT_2.def2 _ _ _).mp hmem
  have hrD : FUNCT_1.apply F r ∈ D := hFrng _ ((FUNCT_1.def3 hFfun.2).mpr ⟨r, hFdom.symm ▸ hr, rfl⟩)
  rw [← (hG _ d hur hd).mpr ⟨F, hF, hEq⟩, hEq, hF.2.2.2.2.2 x r hx hr, (hG r _ hr hrD).mpr ⟨F, hF, rfl⟩]

-- ============================================================================
-- Section 4: Substitution `p.x` (Def3, Th15-Th28)
-- ============================================================================

theorem subst0_func_exists {A x : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) :
    ∃ F, QC_LANG3.isQCRecFunc A (QC_LANG1.QCWFF A) (QC_LANG1.VERUM A)
      (fun q => QC_LANG1.predApp (QC_LANG1.thePredSymbolOf q)
        (Subst A (QC_LANG1.theArgumentsOf A q) (FUNCOP_1.dotArrow (QC_LANG3.freeVarOfNat QC_LANG1.num0) x)))
      (fun d => QC_LANG1.negForm d)
      (fun d1 d2 => QC_LANG1.conjForm d1 d2)
      (fun q d => if QC_LANG1.boundIn A q = x then q else QC_LANG1.allForm (QC_LANG1.boundIn A q) d) F := by
  have hDne : QC_LANG1.QCWFF A ≠ ∅ :=
    fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ QC_LANG1.VERUM_mem hA)
  have hf : isSubstitution A (FUNCOP_1.dotArrow (QC_LANG3.freeVarOfNat QC_LANG1.num0) x) :=
    th2 hx (QC_LANG3.freeVarOfNat_mem ZF_LANG.num0_isNat)
  -- Build with guarded At/Quant so hAt and hQuant hold for all q ∈ QCWFF A:
  let AtG : TarskiSet.{u} → TarskiSet.{u} := fun q =>
    if QC_LANG1.isAtomic A q then
      QC_LANG1.predApp (QC_LANG1.thePredSymbolOf q)
        (Subst A (QC_LANG1.theArgumentsOf A q) (FUNCOP_1.dotArrow (QC_LANG3.freeVarOfNat QC_LANG1.num0) x))
    else QC_LANG1.VERUM A
  let QuantG : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun q d =>
    if QC_LANG1.isUniversal A q then
      (if QC_LANG1.boundIn A q = x then q else QC_LANG1.allForm (QC_LANG1.boundIn A q) d)
    else QC_LANG1.VERUM A
  obtain ⟨F, hFof, hFV, hFreq⟩ := QC_LANG1.sch_QCFuncEx hA hDne (QC_LANG1.VERUM_mem hA)
    AtG QC_LANG1.negForm QC_LANG1.conjForm QuantG
    (fun q _ => by
      dsimp only [AtG]
      by_cases hAtq : QC_LANG1.isAtomic A q
      · rw [ite_eq_left hAtq]
        obtain ⟨k, ll, P, hk, hP, hll, hPS, rfl⟩ := QC_LANG1.def22 hAtq
        rw [hPS, QC_LANG1.def23_uniq hk hP hll]
        exact (QC_LANG1.th7 hA).2.1 k P _ hk hP (Subst_isQCVariableList hll hf)
      · rw [ite_eq_right hAtq]; exact QC_LANG1.VERUM_mem hA)
    (fun _ hd => QC_LANG1.negForm_mem hA hd)
    (fun _ _ h1 h2 => QC_LANG1.conjForm_mem hA h1 h2)
    (fun q d hq hd => by
      dsimp only [QuantG]
      by_cases hUq : QC_LANG1.isUniversal A q
      · rw [ite_eq_left hUq]
        by_cases hbx : QC_LANG1.boundIn A q = x
        · rw [ite_eq_left hbx]; exact hq
        · rw [ite_eq_right hbx]; exact QC_LANG1.allForm_mem hA (QC_LANG1.def27_28 hUq).1 hd
      · rw [ite_eq_right hUq]; exact QC_LANG1.VERUM_mem hA)
  refine ⟨F, hFof, fun q hq => ⟨fun heq => heq ▸ hFV, ?_, (hFreq q hq).2.1, (hFreq q hq).2.2.1, ?_⟩⟩
  · intro hAtq; have h := (hFreq q hq).1 hAtq; dsimp only [AtG] at h; rwa [ite_eq_left hAtq] at h
  · intro hUq; have h := (hFreq q hq).2.2.2 hUq; dsimp only [QuantG] at h; rwa [ite_eq_left hUq] at h

/-- `CQC_LANG:def 3` (`Def3`): `p.x`, substitution of bound variable `x` for free variable `a.0` in `p`. -/
noncomputable def subst0 (A p x : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : QC_LANG1.isQCAlphabet A ∧ x ∈ QC_LANG1.boundQCVariables A
        then FUNCT_1.apply (Classical.choose (subst0_func_exists h.1 h.2)) p
        else QC_LANG1.VERUM A

theorem subst0_mem {A p x : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) :
    subst0 A p x ∈ QC_LANG1.QCWFF A := by
  classical
  unfold subst0; rw [dite_eq_left ⟨hA, hx⟩]
  have hspec := Classical.choose_spec (subst0_func_exists hA hx)
  have hDne : QC_LANG1.QCWFF A ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ QC_LANG1.VERUM_mem hA)
  have hmem := FUNCT_2.th8 hspec.1 (fun h => False.elim (hDne h))
  obtain ⟨_, hFfun, rfl, hFdom, hFrng⟩ := (FUNCT_2.def2 _ _ _).mp hmem
  exact hFrng _ ((FUNCT_1.def3 hFfun.2).mpr ⟨p, hFdom.symm ▸ hp, rfl⟩)

/-- `CQC_LANG:15` (`Th15`): `VERUM(A).x = VERUM(A)`. -/
theorem th15 {A x : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) :
    subst0 A (QC_LANG1.VERUM A) x = QC_LANG1.VERUM A := by
  classical
  unfold subst0; rw [dite_eq_left ⟨hA, hx⟩]
  exact ((Classical.choose_spec (subst0_func_exists hA hx)).2 _ (QC_LANG1.VERUM_mem hA)).1 rfl

/-- `CQC_LANG:16` (`Th16`): `p is atomic → p.x = (the_pred_symbol_of p)!Subst(the_arguments_of p, (A)a.0 .--> x)`. -/
theorem th16 {A p x : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) (hAt : QC_LANG1.isAtomic A p) :
    subst0 A p x = QC_LANG1.predApp (QC_LANG1.thePredSymbolOf p)
      (Subst A (QC_LANG1.theArgumentsOf A p) (FUNCOP_1.dotArrow (QC_LANG3.freeVarOfNat QC_LANG1.num0) x)) := by
  classical
  unfold subst0; rw [dite_eq_left ⟨hA, hx⟩]
  exact ((Classical.choose_spec (subst0_func_exists hA hx)).2 p hp).2.1 hAt

/-- `CQC_LANG:17` (`Th17`): `(P!l).x = P!Subst(l, (A)a.0 .--> x)`. -/
theorem th17 {A k P l x : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hk : ORDINAL1.isNatural k)
    (hP : P ∈ QC_LANG1.karyQCPredSymbols k A) (hl : QC_LANG1.isQCVariableList k A l) :
    subst0 A (QC_LANG1.predApp P l) x =
      QC_LANG1.predApp P (Subst A l (FUNCOP_1.dotArrow (QC_LANG3.freeVarOfNat QC_LANG1.num0) x)) := by
  have hW : QC_LANG1.predApp P l ∈ QC_LANG1.QCWFF A := (QC_LANG1.th7 hA).2.1 k P l hk hP hl
  have hPS : QC_LANG1.thePredSymbolOf (QC_LANG1.predApp P l) = P := by
    unfold QC_LANG1.thePredSymbolOf QC_LANG1.predApp
    rw [(FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence P) hl.1.1).2.1 QC_LANG1.num1
      (by rw [← FINSEQ_1.def3 (FINSEQ_1.singletonSeq_isFinSequence P), FINSEQ_1.len_singletonSeq]; exact (FINSEQ_1.th1 ZF_LANG.num1_isNat).mpr ⟨XXREAL_0.le_refl (XXREAL_0.real_isExtReal (NUMBERS.th15 _ (NUMBERS.th17 _ ((ORDINAL1.def12 _).mp ZF_LANG.num1_isNat)))), XXREAL_0.le_refl (XXREAL_0.real_isExtReal (NUMBERS.th15 _ (NUMBERS.th17 _ ((ORDINAL1.def12 _).mp ZF_LANG.num1_isNat))))⟩),
      (FINSEQ_1.def8 P).2]
  rw [th16 hA hx hW ⟨k, P, l, hk, hP, hl, rfl⟩, hPS, QC_LANG1.def23_uniq hk hP hl]

/-- `CQC_LANG:18` (`Th18`): `p is negative → p.x = 'not' ((the_argument_of p).x)`. -/
theorem th18 {A p x : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) (hN : QC_LANG1.isNegative A p) :
    subst0 A p x = QC_LANG1.negForm (subst0 A (QC_LANG1.theArgumentOf A p) x) := by
  classical
  have hAx : QC_LANG1.isQCAlphabet A ∧ x ∈ QC_LANG1.boundQCVariables A := ⟨hA, hx⟩; unfold subst0; simp only [dite_eq_left hAx]
  exact ((Classical.choose_spec (subst0_func_exists hA hx)).2 p hp).2.2.1 hN

/-- `CQC_LANG:19` (`Th19`): `('not' p).x = 'not' (p.x)`. -/
theorem th19 {A p x : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) :
    subst0 A (QC_LANG1.negForm p) x = QC_LANG1.negForm (subst0 A p x) := by
  rw [th18 hA hx (QC_LANG1.negForm_mem hA hp) ⟨p, hp, rfl⟩, QC_LANG2.th1 hA hp]

/-- `CQC_LANG:20` (`Th20`): `p is conjunctive → p.x = (left(p).x) '&' (right(p).x)`. -/
theorem th20 {A p x : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) (hC : QC_LANG1.isConjunctive A p) :
    subst0 A p x = QC_LANG1.conjForm (subst0 A (QC_LANG1.theLeftArgumentOf A p) x)
                                     (subst0 A (QC_LANG1.theRightArgumentOf A p) x) := by
  classical
  have hAx : QC_LANG1.isQCAlphabet A ∧ x ∈ QC_LANG1.boundQCVariables A := ⟨hA, hx⟩; unfold subst0; simp only [dite_eq_left hAx]
  exact ((Classical.choose_spec (subst0_func_exists hA hx)).2 p hp).2.2.2.1 hC

/-- `CQC_LANG:21` (`Th21`): `(p '&' q).x = (p.x) '&' (q.x)`. -/
theorem th21 {A p q x : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    subst0 A (QC_LANG1.conjForm p q) x = QC_LANG1.conjForm (subst0 A p x) (subst0 A q x) := by
  have ⟨hl, hr⟩ := QC_LANG2.th4 hA hp hq
  rw [th20 hA hx (QC_LANG1.conjForm_mem hA hp hq) ⟨p, q, hp, hq, rfl⟩, hl, hr]

/-- `CQC_LANG:22` (`Th22`): `p is universal ∧ bound_in p = x → p.x = p`. -/
theorem th22 {A p x : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A)
    (hU : QC_LANG1.isUniversal A p) (hb : QC_LANG1.boundIn A p = x) :
    subst0 A p x = p := by
  classical
  have hAx : QC_LANG1.isQCAlphabet A ∧ x ∈ QC_LANG1.boundQCVariables A := ⟨hA, hx⟩; unfold subst0; simp only [dite_eq_left hAx]
  have h := ((Classical.choose_spec (subst0_func_exists hA hx)).2 p hp).2.2.2.2 hU
  dsimp only at h; rwa [ite_eq_left hb] at h

/-- `CQC_LANG:23` (`Th23`): `p is universal ∧ bound_in p ≠ x → p.x = All(bound_in p, (the_scope_of p).x)`. -/
theorem th23 {A p x : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A)
    (hU : QC_LANG1.isUniversal A p) (hb : QC_LANG1.boundIn A p ≠ x) :
    subst0 A p x = QC_LANG1.allForm (QC_LANG1.boundIn A p) (subst0 A (QC_LANG1.theScopeOf A p) x) := by
  classical
  have hAx : QC_LANG1.isQCAlphabet A ∧ x ∈ QC_LANG1.boundQCVariables A := ⟨hA, hx⟩; unfold subst0; simp only [dite_eq_left hAx]
  have h := ((Classical.choose_spec (subst0_func_exists hA hx)).2 p hp).2.2.2.2 hU
  dsimp only at h; rwa [ite_eq_right hb] at h

/-- `CQC_LANG:24` (`Th24`): `(All(x, p)).x = All(x, p)`. -/
theorem th24 {A x p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) :
    subst0 A (QC_LANG1.allForm x p) x = QC_LANG1.allForm x p :=
  th22 hA hx (QC_LANG1.allForm_mem hA hx hp) ⟨x, p, hx, hp, rfl⟩ (QC_LANG2.th7 hA hx hp).1

/-- `CQC_LANG:25` (`Th25`): `x ≠ y → (All(x, p)).y = All(x, p.y)`. -/
theorem th25 {A x y p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hy : y ∈ QC_LANG1.boundQCVariables A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hne : x ≠ y) :
    subst0 A (QC_LANG1.allForm x p) y = QC_LANG1.allForm x (subst0 A p y) := by
  have ⟨hb, hsc⟩ := QC_LANG2.th7 hA hx hp
  rw [th23 hA hy (QC_LANG1.allForm_mem hA hx hp) ⟨x, p, hx, hp, rfl⟩ (hb.symm ▸ hne), hb, hsc]

/-- `CQC_LANG:26` (`Th26`): `Free p = ∅ → p.x = p`. -/
theorem th26 {A p x : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A)
    (hFr : QC_LANG3.Free A p = ∅) : subst0 A p x = p := by
  revert hFr
  refine QC_LANG1.sch_QCInd hA (P := fun q => QC_LANG3.Free A q = ∅ → subst0 A q x = q) ?_ ?_ ?_ ?_ ?_ p hp
  · intro k P l hk hP hl hFr
    rw [th17 hA hx hk hP hl]
    have hFrl : QC_LANG3.variablesIn l (QC_LANG1.freeQCVariables A) = ∅ := by rwa [QC_LANG3.th54 hA hk hP hl] at hFr
    have hf := th2 hx (QC_LANG3.freeVarOfNat_mem (A := A) ZF_LANG.num0_isNat)
    have hEq : Subst A l (FUNCOP_1.dotArrow (QC_LANG3.freeVarOfNat QC_LANG1.num0) x) = l := by
      apply FINSEQ_1.th14 (def1 hl.1 hf).1.1 hl.1.1 (def1 hl.1 hf).2.1
      intro j hj h1 h2
      have h2' : j ≤ᵉ FINSEQ_1.len l := (def1 hl.1 hf).2.1 ▸ h2
      have hne : FUNCT_1.apply l j ≠ QC_LANG3.freeVarOfNat QC_LANG1.num0 := fun heq =>
        (XBOOLE_0.empty_iff _).mp (hFrl ▸ QC_LANG3.mem_variablesIn.mpr
          ⟨heq ▸ QC_LANG3.freeVarOfNat_mem ZF_LANG.num0_isNat, j, hj, h1, h2', rfl⟩)
      exact (th3 hx (QC_LANG3.freeVarOfNat_mem ZF_LANG.num0_isNat) hl.1 hj h1 h2').2 hne
    rw [hEq]
  · intro _; exact th15 hA hx
  · intro q hq ih hFr
    rw [QC_LANG3.th55 hA hq] at hFr
    rw [th19 hA hx hq, ih hFr]
  · intro q r hq hr ihq ihr hFr
    rw [QC_LANG3.th57 hA hq hr, union_eq_empty_iff] at hFr
    rw [th21 hA hx hq hr, ihq hFr.1, ihr hFr.2]
  · intro y q hy hq ih hFr
    rw [QC_LANG3.th58 hA hy hq] at hFr
    by_cases hyx : y = x
    · subst hyx; exact th24 hA hy hq
    · rw [th25 hA hy hx hq hyx, ih hFr]

/-- `CQC_LANG:27` (unlabeled): `r ∈ CQC-WFF(A) → r.x = r`. -/
theorem th27 {A r x : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hr : r ∈ CQCWFF A) : subst0 A r x = r :=
  th26 hA hx (CQCWFF_subset A r hr) (mem_CQCWFF.mp hr).2.2

/-- `CQC_LANG:28` (unlabeled): `Fixed (p.x) = Fixed p`. -/
theorem th28 {A p x : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) :
    QC_LANG3.Fixed A (subst0 A p x) = QC_LANG3.Fixed A p := by
  refine QC_LANG1.sch_QCInd hA (P := fun q => QC_LANG3.Fixed A (subst0 A q x) = QC_LANG3.Fixed A q) ?_ ?_ ?_ ?_ ?_ p hp
  · intro k P l hk hP hl
    have hf := th2 hx (QC_LANG3.freeVarOfNat_mem (A := A) ZF_LANG.num0_isNat)
    have hsl := Subst_isQCVariableList hl hf
    rw [th17 hA hx hk hP hl, QC_LANG3.th64 hA hk hP hsl, QC_LANG3.th64 hA hk hP hl]
    apply TARSKI.th1; intro z
    rw [QC_LANG3.mem_variablesIn, QC_LANG3.mem_variablesIn, (def1 hl.1 hf).2.1]
    constructor
    · rintro ⟨hzFi, j, hj, h1, h2, rfl⟩
      have hact := th3 hx (QC_LANG3.freeVarOfNat_mem ZF_LANG.num0_isNat) hl.1 hj h1 h2
      by_cases heq : FUNCT_1.apply l j = QC_LANG3.freeVarOfNat QC_LANG1.num0
      · rw [hact.1 heq] at hzFi; exact False.elim (QC_LANG3.th33 hzFi hx rfl)
      · rw [hact.2 heq] at hzFi ⊢; exact ⟨hzFi, j, hj, h1, h2, rfl⟩
    · rintro ⟨hzFi, j, hj, h1, h2, rfl⟩
      have hact := th3 hx (QC_LANG3.freeVarOfNat_mem ZF_LANG.num0_isNat) hl.1 hj h1 h2
      have hne : FUNCT_1.apply l j ≠ QC_LANG3.freeVarOfNat QC_LANG1.num0 := fun heq =>
        QC_LANG3.th32 hzFi (heq ▸ QC_LANG3.freeVarOfNat_mem ZF_LANG.num0_isNat) rfl
      exact ⟨hzFi, j, hj, h1, h2, (hact.2 hne).symm⟩
  · rw [th15 hA hx]
  · intro q hq ih
    rw [th19 hA hx hq, QC_LANG3.th65 hA (subst0_mem hA hx hq), QC_LANG3.th65 hA hq, ih]
  · intro q r hq hr ihq ihr
    rw [th21 hA hx hq hr, QC_LANG3.th67 hA (subst0_mem hA hx hq) (subst0_mem hA hx hr),
        QC_LANG3.th67 hA hq hr, ihq, ihr]
  · intro y q hy hq ih
    by_cases hyx : y = x
    · subst hyx; rw [th24 hA hy hq]
    · rw [th25 hA hy hx hq hyx, QC_LANG3.th68 hA hy (subst0_mem hA hx hq), QC_LANG3.th68 hA hy hq, ih]

-- ============================================================================
-- Section 5: Addendum — FUNCT_4 / FUNCOP_1 helper theorems (Th29-Th33)
-- ============================================================================

/-- `CQC_LANG:29` (unlabeled): `(i, j) :-> k = [i, j] .--> k`. -/
theorem th29 (i j k : TarskiSet.{u}) :
    FUNCOP_1.mapsTo2 i j k = FUNCOP_1.dotArrow (TARSKI.pair i j) k := rfl

/-- `CQC_LANG:30` (unlabeled): `((i, j) :-> k).(i, j) = k`. -/
theorem th30 (i j k : TarskiSet.{u}) :
    FUNCT_1.apply (FUNCOP_1.mapsTo2 i j k) (TARSKI.pair i j) = k :=
  FUNCOP_1.th7 ((TARSKI.def1 _ _).mpr rfl)

/-- `CQC_LANG:31` (unlabeled): `(a, a) --> (b, c) = a .--> c`. -/
theorem th31 (a b c : TarskiSet.{u}) :
    FUNCT_4.pairMapsTo a a b c = FUNCOP_1.dotArrow a c :=
  FUNCT_4.th81 a b c

/-- `CQC_LANG:32` (unlabeled): `a ≠ c → (f +* (a .--> b)).c = f.c`. -/
theorem th32 {f a b c : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hne : a ≠ c) :
    FUNCT_1.apply (FUNCT_4.override f (FUNCOP_1.dotArrow a b)) c = FUNCT_1.apply f c :=
  FUNCT_4.th83 hf hne

/-- `CQC_LANG:33` (unlabeled): `a ≠ b → (f +* ((a, b) --> (c, d))).a = c ∧ (f +* ((a, b) --> (c, d))).b = d`. -/
theorem th33 {f a b c d : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hne : a ≠ b) :
    FUNCT_1.apply (FUNCT_4.override f (FUNCT_4.pairMapsTo a b c d)) a = c ∧
    FUNCT_1.apply (FUNCT_4.override f (FUNCT_4.pairMapsTo a b c d)) b = d :=
  FUNCT_4.th84 hf hne

end CQC_LANG
