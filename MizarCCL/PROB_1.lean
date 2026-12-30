module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.FINSUB_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_7
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_3
public import MizarCCL.NUMBERS
public import MizarCCL.VALUED_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.COMPLEX1
public import MizarCCL.NAT_1
public import MizarCCL.SEQ_1
public import MizarCCL.COMSEQ_2
public import MizarCCL.SEQ_2
public import MizarCCL.SETFAM_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XXREAL_1

/-!
# MML Article: PROB_1
"sigma-Fields and Probability"
by Andrzej Nedzusiak (1989)

Complete pure-TarskiSet translation of vendor/mml/prob_1.miz:
- 41 theorems (th1-th41)
- All definitions (isComplClosed, isFieldSubset, isSetSequence, Complement,
  Intersection, isNonAscending, isNonDescending, isSigmaMultiplicative,
  isSigmaField, isSetSequenceOf, isEvent, topEvent, isProbability,
  sigmaFieldGen, halfline, Family_of_halflines, Borel_Sets)
- All 10 cluster / existential registrations
-/

@[expose] public section

namespace PROB_1

open TARSKI XBOOLE_0

attribute [local instance] Classical.propDecidable

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Private arithmetic and set helpers -/

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.1

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.2

private theorem zero_isComplex : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) :=
  XREAL_0.real_isComplex zero_isReal

private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.real_isComplex one_isReal

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
  refine XBOOLE_0.eq_iff_subset.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx)
  · rcases (XBOOLE_0.def3 _ _ _).mp hx with h0 | h1
    · exact ((XBOOLE_0.empty_iff x).mp h0).elim
    · exact h1

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_succ_zero]
  exact ORDINAL1.succ_isNatural ((ORDINAL1.def12 (∅ : TarskiSet.{u})).mp NUMBERS.zero_mem_NAT)

private theorem zero_le_one : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one : TarskiSet.{u}) :=
  NAT_1.th2 one_isNatural

private theorem real_sub_self {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r -ᶜ r = (∅ : TarskiSet.{u}) :=
  XCMPLX_1.th14 (XREAL_0.real_isComplex hr)

private theorem real_zero_add {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    (∅ : TarskiSet.{u}) +ᶜ r = r := by
  have hc := XREAL_0.real_isComplex hr
  have h := XCMPLX_1.th27 hc hc
  rw [XCMPLX_1.th14 hc] at h
  exact h.symm

private theorem real_add_zero {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r +ᶜ (∅ : TarskiSet.{u}) = r := by
  rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex hr) zero_isComplex, real_zero_add hr]

private theorem real_eq_sub_of_add_eq {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (_hc : XREAL_0.isReal c)
    (h : a +ᶜ b = c) : a = c -ᶜ b := by
  rw [← h]
  exact XCMPLX_1.th26 (XREAL_0.real_isComplex ha) (XREAL_0.real_isComplex hb)

private theorem real_sub_le_self {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) : a -ᶜ b ≤ᵉ a := by
  refine (XREAL_1.th6 (XREAL_0.sub_isReal ha hb) ha hb).mpr ?_
  rw [← XCMPLX_1.th27 (XREAL_0.real_isComplex ha) (XREAL_0.real_isComplex hb)]
  have h1 := (XREAL_1.th6 zero_isReal hb ha).mp hb0
  rwa [real_zero_add ha, XCMPLX_0.add_comm (XREAL_0.real_isComplex hb) (XREAL_0.real_isComplex ha)] at h1

private theorem diff_empty (X : TarskiSet.{u}) : X \ (∅ : TarskiSet.{u}) = X :=
  XBOOLE_0.eq_iff_subset.mpr ⟨XBOOLE_1.th36, fun x hx =>
    (XBOOLE_0.def5 _ _ _).mpr ⟨hx, (XBOOLE_0.empty_iff x).mp⟩⟩

private theorem diff_self (X : TarskiSet.{u}) : X \ X = (∅ : TarskiSet.{u}) :=
  XBOOLE_0.empty_eq fun ⟨_x, hx⟩ =>
    let ⟨h1, h2⟩ := (XBOOLE_0.def5 _ _ _).mp hx; h2 h1

private theorem inter_empty (X : TarskiSet.{u}) : X ∩ (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  XBOOLE_0.empty_eq fun ⟨x, hx⟩ => (XBOOLE_0.empty_iff x).mp ((XBOOLE_0.def4 _ _ _).mp hx).2

private theorem ne_empty_exists {X : TarskiSet.{u}} (hne : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X :=
  Classical.byContradiction fun h => hne (XBOOLE_0.empty_eq fun ⟨x, hx⟩ => h ⟨x, hx⟩)

private theorem nat_mem_iff {n : TarskiSet.{u}} :
    n ∈ NUMBERS.NAT ↔ ORDINAL1.isNatural n :=
  ORDINAL1.def12 n

private theorem REAL_nonempty : (NUMBERS.REAL : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ zero_isReal)

private theorem bool_nonempty (X : TarskiSet.{u}) :
    ZFMISC_1.bool X ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp
    (h ▸ (ZFMISC_1.def1 X (∅ : TarskiSet.{u})).mpr XBOOLE_1.th2)

/-! ## Eventually constant real sequences (Th1) -/

/-- PROB_1:1 (Th1): an eventually constant Real_Sequence is convergent with limit r. -/
theorem th1 {r seq : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (hs : SEQ_1.isRealSequence seq)
    (hevc : ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m → FUNCT_1.apply seq m = r) :
    COMSEQ_2.isConvergent seq ∧ SEQ_2.lim seq = r := by
  obtain ⟨n, hn, hconst⟩ := hevc
  have hspec : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ n0, n0 ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n0 ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ r) <ᵉ p := by
    intro p _ hp
    refine ⟨n, hn, fun m hm hnm => ?_⟩
    rw [hconst m hm hnm, real_sub_self hr, COMPLEX1.th44]
    exact hp
  have hc : COMSEQ_2.isConvergent seq := (SEQ_2.def6 hs).mpr ⟨r, hr, hspec⟩
  exact ⟨hc, ((SEQ_2.def7 hs hc hr).mpr hspec).symm⟩

/-! ## Complement-closed families and Field_Subset of X (Def1, Th2-Th10) -/

/-- PROB_1:def 1 (Def1): a Subset-Family of X is compl-closed. -/
def isComplClosed (X IT : TarskiSet.{u}) : Prop :=
  ∀ A, A ⊆ X → A ∈ IT → (X \ A) ∈ IT

/-- Registration: bool X is cap-closed. -/
theorem bool_isCapClosed (X : TarskiSet.{u}) : FINSUB_1.isCapClosed (ZFMISC_1.bool X) := by
  intro A B hA _
  exact (ZFMISC_1.def1 X _).mpr (XBOOLE_1.th1 XBOOLE_1.th17 ((ZFMISC_1.def1 X A).mp hA))

/-- Registration: bool X is compl-closed. -/
theorem bool_isComplClosed (X : TarskiSet.{u}) : isComplClosed X (ZFMISC_1.bool X) := by
  intro A _ _
  exact (ZFMISC_1.def1 X _).mpr XBOOLE_1.th36

/-- Mode Field_Subset of X: non empty compl-closed cap-closed Subset-Family of X. -/
def isFieldSubset (X F : TarskiSet.{u}) : Prop :=
  SETFAM_1.isSubsetFamily F X ∧ F ≠ (∅ : TarskiSet.{u}) ∧
    isComplClosed X F ∧ FINSUB_1.isCapClosed F

/-- Registration & PROB_1:9: bool X is a Field_Subset of X. -/
theorem th9 (X : TarskiSet.{u}) : isFieldSubset X (ZFMISC_1.bool X) :=
  ⟨TARSKI.subset_refl _, bool_nonempty X, bool_isComplClosed X, bool_isCapClosed X⟩

/-- PROB_1:2 (Th2): {A, B} is a Subset-Family of X when A, B ⊆ X. -/
theorem th2 {X A B : TarskiSet.{u}} (hA : A ⊆ X) (hB : B ⊆ X) :
    SETFAM_1.isSubsetFamily (TARSKI.upair A B) X := by
  intro Y hY
  rcases (TARSKI.def2 A B Y).mp hY with h | h
  · rw [h]; exact (ZFMISC_1.def1 X A).mpr hA
  · rw [h]; exact (ZFMISC_1.def1 X B).mpr hB

/-- PROB_1:3 (Th3): a Field_Subset of X is closed under binary union. -/
theorem th3 {X F A B : TarskiSet.{u}} (hF : isFieldSubset X F)
    (hA : A ∈ F) (hB : B ∈ F) : (A ∪ B) ∈ F := by
  have hAX : A ⊆ X := (ZFMISC_1.def1 X A).mp (hF.1 A hA)
  have hBX : B ⊆ X := (ZFMISC_1.def1 X B).mp (hF.1 B hB)
  have hAc : (X \ A) ∈ F := hF.2.2.1 A hAX hA
  have hBc : (X \ B) ∈ F := hF.2.2.1 B hBX hB
  have hint : ((X \ A) ∩ (X \ B)) ∈ F := hF.2.2.2 _ _ hAc hBc
  have heq : X \ ((X \ A) ∩ (X \ B)) = A ∪ B := by
    refine XBOOLE_0.eq_iff_subset.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨hxX, hnot⟩ := (XBOOLE_0.def5 _ _ _).mp hx
      exact Classical.byContradiction fun hnu =>
        hnot ((XBOOLE_0.def4 _ _ _).mpr
          ⟨(XBOOLE_0.def5 _ _ _).mpr ⟨hxX, fun ha => hnu ((XBOOLE_0.def3 A B x).mpr (Or.inl ha))⟩,
           (XBOOLE_0.def5 _ _ _).mpr ⟨hxX, fun hb => hnu ((XBOOLE_0.def3 A B x).mpr (Or.inr hb))⟩⟩)
    · rcases (XBOOLE_0.def3 A B x).mp hx with ha | hb
      · exact (XBOOLE_0.def5 _ _ _).mpr ⟨hAX x ha, fun hi => ((XBOOLE_0.def5 _ _ _).mp ((XBOOLE_0.def4 _ _ _).mp hi).1).2 ha⟩
      · exact (XBOOLE_0.def5 _ _ _).mpr ⟨hBX x hb, fun hi => ((XBOOLE_0.def5 _ _ _).mp ((XBOOLE_0.def4 _ _ _).mp hi).2).2 hb⟩
  rw [← heq]
  exact hF.2.2.1 _ (XBOOLE_1.th1 XBOOLE_1.th17 XBOOLE_1.th36) hint

/-- PROB_1:4 (Th4): ∅ ∈ F for any Field_Subset F of X. -/
theorem th4 {X F : TarskiSet.{u}} (hF : isFieldSubset X F) : (∅ : TarskiSet.{u}) ∈ F := by
  obtain ⟨A, hA⟩ := ne_empty_exists hF.2.1
  have hAX : A ⊆ X := (ZFMISC_1.def1 X A).mp (hF.1 A hA)
  have hAc : (X \ A) ∈ F := hF.2.2.1 A hAX hA
  have heq : A ∩ (X \ A) = (∅ : TarskiSet.{u}) := XBOOLE_0.empty_eq fun ⟨x, hx⟩ => by
    obtain ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    exact ((XBOOLE_0.def5 _ _ _).mp h2).2 h1
  rw [← heq]
  exact hF.2.2.2 A (X \ A) hA hAc

/-- PROB_1:5 (Th5): X ∈ F for any Field_Subset F of X. -/
theorem th5 {X F : TarskiSet.{u}} (hF : isFieldSubset X F) : X ∈ F := by
  have h0 : (∅ : TarskiSet.{u}) ∈ F := th4 hF
  rw [← diff_empty X]
  exact hF.2.2.1 ∅ XBOOLE_1.th2 h0

/-- PROB_1:6 (Th6): A ∈ F ∧ B ∈ F → A \ B ∈ F. -/
theorem th6 {X F A B : TarskiSet.{u}} (hF : isFieldSubset X F)
    (hA : A ∈ F) (hB : B ∈ F) : (A \ B) ∈ F := by
  have hAX : A ⊆ X := (ZFMISC_1.def1 X A).mp (hF.1 A hA)
  have hBX : B ⊆ X := (ZFMISC_1.def1 X B).mp (hF.1 B hB)
  have heq : A \ B = A ∩ (X \ B) := XBOOLE_0.eq_iff_subset.mpr ⟨
    fun x hx => by
      obtain ⟨ha, hnb⟩ := (XBOOLE_0.def5 _ _ _).mp hx
      exact (XBOOLE_0.def4 _ _ _).mpr ⟨ha, (XBOOLE_0.def5 _ _ _).mpr ⟨hAX x ha, hnb⟩⟩,
    fun x hx => by
      obtain ⟨ha, hxb⟩ := (XBOOLE_0.def4 _ _ _).mp hx
      exact (XBOOLE_0.def5 _ _ _).mpr ⟨ha, ((XBOOLE_0.def5 _ _ _).mp hxb).2⟩⟩
  rw [heq]
  exact hF.2.2.2 A (X \ B) hA (hF.2.2.1 B hBX hB)

/-- PROB_1:7: A ∈ F ∧ B ∈ F → (A \ B) ∪ B ∈ F. -/
theorem th7 {X F A B : TarskiSet.{u}} (hF : isFieldSubset X F)
    (hA : A ∈ F) (hB : B ∈ F) : ((A \ B) ∪ B) ∈ F :=
  th3 hF (th6 hF hA hB) hB

/-- Registration & PROB_1:8: {∅, X} is cap-closed and a Field_Subset of X. -/
theorem th8 (X : TarskiSet.{u}) : isFieldSubset X (TARSKI.upair (∅ : TarskiSet.{u}) X) := by
  refine ⟨th2 XBOOLE_1.th2 (TARSKI.subset_refl X),
    fun h => by
      have h0 : (∅ : TarskiSet.{u}) ∈ TARSKI.upair (∅ : TarskiSet.{u}) X :=
        (TARSKI.def2 (∅ : TarskiSet.{u}) X ∅).mpr (Or.inl rfl)
      rw [h] at h0
      exact (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp h0, ?_, ?_⟩
  · intro A _ hA
    rcases (TARSKI.def2 (∅ : TarskiSet.{u}) X A).mp hA with h | h
    · rw [h, diff_empty]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
    · rw [h, diff_self]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  · intro A B hA hB
    rcases (TARSKI.def2 (∅ : TarskiSet.{u}) X A).mp hA with h1 | h1
    · rw [h1, XBOOLE_0.inter_comm, inter_empty]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
    · rcases (TARSKI.def2 (∅ : TarskiSet.{u}) X B).mp hB with h2 | h2
      · rw [h1, h2, inter_empty]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
      · rw [h1, h2, XBOOLE_0.inter_idem]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)

/-- PROB_1:10: {∅, X} ⊆ F ∧ F ⊆ bool X for any Field_Subset F of X. -/
theorem th10 {X F : TarskiSet.{u}} (hF : isFieldSubset X F) :
    TARSKI.upair (∅ : TarskiSet.{u}) X ⊆ F ∧ F ⊆ ZFMISC_1.bool X :=
  ⟨fun _Y hY => (TARSKI.def2 _ _ _).mp hY |>.elim (fun h => h ▸ th4 hF) (fun h => h ▸ th5 hF), hF.1⟩

/-! ## Set Sequences, Union, Complement, Intersection (Def2-Def5, Th11-Th14, Th41) -/

/-- Mode SetSequence of X: sequence of bool X (function NAT → bool X). -/
def isSetSequence (X A1 : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf A1 NUMBERS.NAT (ZFMISC_1.bool X)

private theorem setSeq_dom {X A1 : TarskiSet.{u}} (hA : isSetSequence X A1) :
    RELAT_1.dom A1 = NUMBERS.NAT :=
  hA.2.1 (bool_nonempty X)

private theorem setSeq_apply_sub {X A1 n : TarskiSet.{u}}
    (hA : isSetSequence X A1) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply A1 n ⊆ X := by
  have hff := FUNCT_2.functionOf_isFunction hA
  have hn_dom : n ∈ RELAT_1.dom A1 := (setSeq_dom hA).symm ▸ hn
  exact (ZFMISC_1.def1 X _).mp (ZFMISC_1.th87.mp (hA.1.2 _ ((FUNCT_1.th1 hff.2).mpr ⟨hn_dom, rfl⟩))).2

/-- PROB_1:11 (Th11): union (rng A1) ⊆ X (i.e. Union A1 is a Subset of X). -/
theorem th11 {X A1 : TarskiSet.{u}} (hA : isSetSequence X A1) :
    CARD_3.Union A1 ⊆ X := by
  intro x hx
  rw [CARD_3.def4] at hx
  obtain ⟨Y, hxY, hYr⟩ := (TARSKI.def4 _ _).mp hx
  have hff := FUNCT_2.functionOf_isFunction hA
  obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hff.2).mp hYr
  exact setSeq_apply_sub hA ((setSeq_dom hA) ▸ hn) x hxY

/-- PROB_1:12 (Th12): x ∈ Union A1 ↔ ∃ n ∈ NAT, x ∈ A1.n. -/
theorem th12 {X A1 x : TarskiSet.{u}} (hA : isSetSequence X A1) :
    x ∈ CARD_3.Union A1 ↔ ∃ n, n ∈ NUMBERS.NAT ∧ x ∈ FUNCT_1.apply A1 n := by
  have hff := FUNCT_2.functionOf_isFunction hA
  rw [CARD_3.def4]
  constructor
  · intro hx
    obtain ⟨Y, hxY, hYr⟩ := (TARSKI.def4 _ _).mp hx
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hff.2).mp hYr
    exact ⟨n, (setSeq_dom hA) ▸ hn, hxY⟩
  · rintro ⟨n, hn, hxn⟩
    refine (TARSKI.def4 _ _).mpr ⟨FUNCT_1.apply A1 n, hxn, ?_⟩
    exact (FUNCT_1.def3 hff.2).mpr ⟨n, (setSeq_dom hA).symm ▸ hn, rfl⟩

/-- PROB_1:def 2 (Def2): Complement A1, the pointwise complement sequence n ↦ X \ A1.n. -/
noncomputable def Complement (X A1 : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda NUMBERS.NAT (fun n => X \ FUNCT_1.apply A1 n))

theorem Complement_isSetSequence (X A1 : TarskiSet.{u}) :
    isSetSequence X (Complement X A1) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda NUMBERS.NAT (fun n => X \ FUNCT_1.apply A1 n))
  refine ⟨⟨hspec.1, fun z hz => ?_⟩, fun _ => hspec.2.1, fun h0 => (bool_nonempty X h0).elim⟩
  obtain ⟨a, b, rfl⟩ := hspec.1.1 z hz
  obtain ⟨ha, hb⟩ := (FUNCT_1.th1 hspec.1.2).mp hz
  have haN : a ∈ NUMBERS.NAT := hspec.2.1 ▸ ha
  have hba : b = X \ FUNCT_1.apply A1 a := hb.trans (hspec.2.2 a haN)
  exact ZFMISC_1.th87.mpr ⟨haN, hba ▸ (ZFMISC_1.def1 X _).mpr XBOOLE_1.th36⟩

/-- PROB_1:def 2 characterization. -/
theorem def2 {X A1 n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (Complement X A1) n = X \ FUNCT_1.apply A1 n :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda NUMBERS.NAT (fun n => X \ FUNCT_1.apply A1 n))).2.2 n hn

/-- PROB_1:def 3: Intersection A1 = X \ Union (Complement A1). -/
noncomputable def Intersection (X A1 : TarskiSet.{u}) : TarskiSet.{u} :=
  X \ CARD_3.Union (Complement X A1)

theorem Intersection_sub (X A1 : TarskiSet.{u}) : Intersection X A1 ⊆ X :=
  XBOOLE_1.th36

/-- PROB_1:13 (Th13): x ∈ Intersection A1 ↔ ∀ n ∈ NAT, x ∈ A1.n. -/
theorem th13 {X A1 x : TarskiSet.{u}} (hA : isSetSequence X A1) :
    x ∈ Intersection X A1 ↔ ∀ n, n ∈ NUMBERS.NAT → x ∈ FUNCT_1.apply A1 n := by
  constructor
  · intro hx n hn
    obtain ⟨hxX, hnu⟩ := (XBOOLE_0.def5 _ _ _).mp hx
    exact Classical.byContradiction fun hna =>
      hnu ((th12 (Complement_isSetSequence X A1)).mpr
        ⟨n, hn, (def2 hn).symm ▸ (XBOOLE_0.def5 _ _ _).mpr ⟨hxX, hna⟩⟩)
  · intro hall
    have hx0 : x ∈ FUNCT_1.apply A1 (∅ : TarskiSet.{u}) := hall ∅ NUMBERS.zero_mem_NAT
    have hxX : x ∈ X := setSeq_apply_sub hA NUMBERS.zero_mem_NAT x hx0
    refine (XBOOLE_0.def5 _ _ _).mpr ⟨hxX, fun hu => ?_⟩
    obtain ⟨n, hn, hxc⟩ := (th12 (Complement_isSetSequence X A1)).mp hu
    rw [def2 hn] at hxc
    exact ((XBOOLE_0.def5 _ _ _).mp hxc).2 (hall n hn)

/-- Helper: followedBy A B is a SetSequence of X when A, B ⊆ X. -/
theorem followedBy_isSetSequence {X A B : TarskiSet.{u}} (hA : A ⊆ X) (hB : B ⊆ X) :
    isSetSequence X (FUNCT_7.followedBy A B) := by
  have hff := FUNCT_7.followedBy_isFunction A B
  have hdom := FUNCT_7.th118 A B
  refine ⟨⟨hff, fun z hz => ?_⟩, fun _ => hdom, fun h0 => (bool_nonempty X h0).elim⟩
  obtain ⟨n, y, rfl⟩ := hff.1 z hz
  obtain ⟨hn, hy⟩ := (FUNCT_1.th1 hff.2).mp hz
  have hnN : n ∈ NUMBERS.NAT := hdom ▸ hn
  have hnat : ORDINAL1.isNatural n := nat_mem_iff.mp hnN
  refine ZFMISC_1.th87.mpr ⟨hnN, ?_⟩
  by_cases h0 : n = (∅ : TarskiSet.{u})
  · subst h0; rw [hy, FUNCT_7.th119]; exact (ZFMISC_1.def1 X A).mpr hA
  · have hgt : (∅ : TarskiSet.{u}) <ᵉ n := ⟨NAT_1.th2 hnat, fun he => h0 he.symm⟩
    rw [hy, FUNCT_7.th120 A B hnat hgt]; exact (ZFMISC_1.def1 X B).mpr hB

/-- PROB_1:14 (Th14): for A, B ⊆ X, Intersection (A followed_by B) = A ∩ B. -/
theorem th14 {X A B : TarskiSet.{u}} (hA : A ⊆ X) (hB : B ⊆ X) :
    Intersection X (FUNCT_7.followedBy A B) = A ∩ B := by
  have hseq := followedBy_isSetSequence hA hB
  refine XBOOLE_0.eq_iff_subset.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hall := (th13 hseq).mp hx
    have hxA : x ∈ A := by
      have h0 := hall ∅ NUMBERS.zero_mem_NAT
      rwa [FUNCT_7.th119] at h0
    have hxB : x ∈ B := by
      have h1 := hall FUNCT_3.one (nat_mem_iff.mpr one_isNatural)
      have hgt : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one : TarskiSet.{u}) :=
        ⟨zero_le_one, fun h => by
          have h01 : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) :=
            (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
          exact (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ h01)⟩
      rwa [FUNCT_7.th120 A B one_isNatural hgt] at h1
    exact (XBOOLE_0.def4 A B x).mpr ⟨hxA, hxB⟩
  · obtain ⟨hxA, hxB⟩ := (XBOOLE_0.def4 A B x).mp hx
    refine (th13 hseq).mpr fun n hn => ?_
    have hnat : ORDINAL1.isNatural n := nat_mem_iff.mp hn
    by_cases h0 : n = (∅ : TarskiSet.{u})
    · subst h0; rw [FUNCT_7.th119]; exact hxA
    · have hgt : (∅ : TarskiSet.{u}) <ᵉ n := ⟨NAT_1.th2 hnat, fun he => h0 he.symm⟩
      rw [FUNCT_7.th120 A B hnat hgt]; exact hxB

/-- PROB_1:41: Complement (A followed_by B) = (X \ A) followed_by (X \ B). -/
theorem th41 {X A B : TarskiSet.{u}} (_hA : A ⊆ X) (_hB : B ⊆ X) :
    Complement X (FUNCT_7.followedBy A B) = FUNCT_7.followedBy (X \ A) (X \ B) := by
  have h1 := Complement_isSetSequence X (FUNCT_7.followedBy A B)
  have h2 := followedBy_isSetSequence (X := X) (A := X \ A) (B := X \ B) XBOOLE_1.th36 XBOOLE_1.th36
  refine FUNCT_1.th2 (FUNCT_2.functionOf_isFunction h1) (FUNCT_2.functionOf_isFunction h2)
    ((setSeq_dom h1).trans (setSeq_dom h2).symm) fun n hn => ?_
  have hnN : n ∈ NUMBERS.NAT := (setSeq_dom h1) ▸ hn
  have hnat : ORDINAL1.isNatural n := nat_mem_iff.mp hnN
  rw [def2 hnN]
  by_cases h0 : n = (∅ : TarskiSet.{u})
  · subst h0; rw [FUNCT_7.th119, FUNCT_7.th119]
  · have hgt : (∅ : TarskiSet.{u}) <ᵉ n := ⟨NAT_1.th2 hnat, fun he => h0 he.symm⟩
    rw [FUNCT_7.th120 A B hnat hgt, FUNCT_7.th120 (X \ A) (X \ B) hnat hgt]

/-- PROB_1:def 4 (Def4): non-ascending function on NAT. -/
def isNonAscending (f : TarskiSet.{u}) : Prop :=
  ∀ n m, n ∈ NUMBERS.NAT → m ∈ NUMBERS.NAT → n ≤ᵉ m →
    FUNCT_1.apply f m ⊆ FUNCT_1.apply f n

/-- PROB_1:def 5: non-descending function on NAT. -/
def isNonDescending (f : TarskiSet.{u}) : Prop :=
  ∀ n m, n ∈ NUMBERS.NAT → m ∈ NUMBERS.NAT → n ≤ᵉ m →
    FUNCT_1.apply f n ⊆ FUNCT_1.apply f m

/-! ## Sigma-Fields, Events, and Set Sequences of Events (Def6-Def7, Th15-Th26) -/

/-- PROB_1:def 6 (Def6): F is sigma-multiplicative. -/
def isSigmaMultiplicative (X F : TarskiSet.{u}) : Prop :=
  ∀ A1, isSetSequence X A1 → RELAT_1.rng A1 ⊆ F → Intersection X A1 ∈ F

/-- Registration: bool X is sigma-multiplicative. -/
theorem bool_isSigmaMultiplicative (X : TarskiSet.{u}) :
    isSigmaMultiplicative X (ZFMISC_1.bool X) :=
  fun A1 _ _ => (ZFMISC_1.def1 X _).mpr (Intersection_sub X A1)

/-- Mode SigmaField of X: compl-closed sigma-multiplicative non-empty Subset-Family of X. -/
def isSigmaField (X S : TarskiSet.{u}) : Prop :=
  SETFAM_1.isSubsetFamily S X ∧ S ≠ (∅ : TarskiSet.{u}) ∧
    isComplClosed X S ∧ isSigmaMultiplicative X S

/-- PROB_1:40 / Registration: bool X is a SigmaField of X. -/
theorem th40 (X : TarskiSet.{u}) : isSigmaField X (ZFMISC_1.bool X) :=
  ⟨TARSKI.subset_refl _, bool_nonempty X, bool_isComplClosed X, bool_isSigmaMultiplicative X⟩

/-- PROB_1:15: characterization of SigmaField of X. -/
theorem th15 {X S : TarskiSet.{u}} (hne : S ≠ (∅ : TarskiSet.{u})) :
    isSigmaField X S ↔ S ⊆ ZFMISC_1.bool X ∧
      (∀ A1, isSetSequence X A1 → RELAT_1.rng A1 ⊆ S → Intersection X A1 ∈ S) ∧
      (∀ A, A ⊆ X → A ∈ S → (X \ A) ∈ S) :=
  ⟨fun h => ⟨h.1, h.2.2.2, h.2.2.1⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, hne, h3, h2⟩⟩

/-- PROB_1:16 (Th16) & Registration: every SigmaField of X is a Field_Subset of X. -/
theorem th16 {X Y : TarskiSet.{u}} (hY : isSigmaField X Y) : isFieldSubset X Y := by
  refine ⟨hY.1, hY.2.1, hY.2.2.1, fun A B hA hB => ?_⟩
  have hAX : A ⊆ X := (ZFMISC_1.def1 X A).mp (hY.1 A hA)
  have hBX : B ⊆ X := (ZFMISC_1.def1 X B).mp (hY.1 B hB)
  have hseq := followedBy_isSetSequence hAX hBX
  have hrng : RELAT_1.rng (FUNCT_7.followedBy A B) ⊆ Y := by
    intro Z hZ
    have hff := FUNCT_7.followedBy_isFunction A B
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hff.2).mp hZ
    have hnN : n ∈ NUMBERS.NAT := FUNCT_7.th118 A B ▸ hn
    have hnat : ORDINAL1.isNatural n := nat_mem_iff.mp hnN
    by_cases h0 : n = (∅ : TarskiSet.{u})
    · subst h0; rw [FUNCT_7.th119]; exact hA
    · have hgt : (∅ : TarskiSet.{u}) <ᵉ n := ⟨NAT_1.th2 hnat, fun he => h0 he.symm⟩
      rw [FUNCT_7.th120 A B hnat hgt]; exact hB
  rw [← th14 hAX hBX]
  exact hY.2.2.2 _ hseq hrng

/-- Mode SetSequence of F: F-valued SetSequence of X. -/
def isSetSequenceOf (X F ASeq : TarskiSet.{u}) : Prop :=
  isSetSequence X ASeq ∧ RELAT_1.rng ASeq ⊆ F

/-- Registration: for non-empty Subset-Family F of X, there exists a SetSequence of F. -/
theorem exists_setSequenceOf {X F : TarskiSet.{u}}
    (hF : SETFAM_1.isSubsetFamily F X) (hne : F ≠ (∅ : TarskiSet.{u})) :
    ∃ ASeq, isSetSequenceOf X F ASeq := by
  obtain ⟨A, hA⟩ := ne_empty_exists hne
  have hAX : A ⊆ X := (ZFMISC_1.def1 X A).mp (hF A hA)
  refine ⟨FUNCT_7.followedBy A A, followedBy_isSetSequence hAX hAX, fun Z hZ => ?_⟩
  have hff := FUNCT_7.followedBy_isFunction A A
  obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hff.2).mp hZ
  have hnN : n ∈ NUMBERS.NAT := FUNCT_7.th118 A A ▸ hn
  have hnat : ORDINAL1.isNatural n := nat_mem_iff.mp hnN
  by_cases h0 : n = (∅ : TarskiSet.{u})
  · subst h0; rw [FUNCT_7.th119]; exact hA
  · have hgt : (∅ : TarskiSet.{u}) <ᵉ n := ⟨NAT_1.th2 hnat, fun he => h0 he.symm⟩
    rw [FUNCT_7.th120 A A hnat hgt]; exact hA

/-- PROB_1:17 (Th17): for any SetSequence ASeq of a SigmaField Si, Union ASeq ∈ Si. -/
theorem th17 {X Si ASeq : TarskiSet.{u}}
    (hSi : isSigmaField X Si) (hAS : isSetSequenceOf X Si ASeq) :
    CARD_3.Union ASeq ∈ Si := by
  have hcrng : RELAT_1.rng (Complement X ASeq) ⊆ Si := by
    intro Z hZ
    have hcf := FUNCT_2.functionOf_isFunction (Complement_isSetSequence X ASeq)
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hcf.2).mp hZ
    have hnN : n ∈ NUMBERS.NAT := (setSeq_dom (Complement_isSetSequence X ASeq)) ▸ hn
    rw [def2 hnN]
    have hff := FUNCT_2.functionOf_isFunction hAS.1
    have hAn : FUNCT_1.apply ASeq n ∈ Si :=
      hAS.2 _ ((FUNCT_1.def3 hff.2).mpr ⟨n, (setSeq_dom hAS.1).symm ▸ hnN, rfl⟩)
    exact hSi.2.2.1 _ (setSeq_apply_sub hAS.1 hnN) hAn
  have hint : Intersection X (Complement X ASeq) ∈ Si :=
    hSi.2.2.2 _ (Complement_isSetSequence X ASeq) hcrng
  have heq : X \ Intersection X (Complement X ASeq) = CARD_3.Union ASeq := by
    refine XBOOLE_0.eq_iff_subset.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨hxX, hni⟩ := (XBOOLE_0.def5 _ _ _).mp hx
      exact Classical.byContradiction fun hnu =>
        hni ((th13 (Complement_isSetSequence X ASeq)).mpr fun n hn => by
          rw [def2 hn]
          exact (XBOOLE_0.def5 _ _ _).mpr ⟨hxX, fun hxn => hnu ((th12 hAS.1).mpr ⟨n, hn, hxn⟩)⟩)
    · obtain ⟨n, hn, hxn⟩ := (th12 hAS.1).mp hx
      refine (XBOOLE_0.def5 _ _ _).mpr ⟨setSeq_apply_sub hAS.1 hn x hxn, fun hi => ?_⟩
      have hxc := (th13 (Complement_isSetSequence X ASeq)).mp hi n hn
      rw [def2 hn] at hxc
      exact ((XBOOLE_0.def5 _ _ _).mp hxc).2 hxn
  rw [← heq]
  exact hSi.2.2.1 _ (Intersection_sub X _) hint

/-- Mode Event of Si: element of SigmaField Si. -/
def isEvent (Si A : TarskiSet.{u}) : Prop := A ∈ Si

/-- PROB_1:18: x ∈ Si → x is Event of Si. -/
theorem th18 {Si x : TarskiSet.{u}} (h : x ∈ Si) : isEvent Si x := h

/-- PROB_1:19: A, B Event of Si → A ∩ B is Event of Si. -/
theorem th19 {X Si A B : TarskiSet.{u}} (hSi : isSigmaField X Si)
    (hA : isEvent Si A) (hB : isEvent Si B) : isEvent Si (A ∩ B) :=
  (th16 hSi).2.2.2 A B hA hB

/-- PROB_1:20: A Event of Si → X \ A is Event of Si. -/
theorem th20 {X Si A : TarskiSet.{u}} (hSi : isSigmaField X Si)
    (hA : isEvent Si A) : isEvent Si (X \ A) :=
  hSi.2.2.1 A ((ZFMISC_1.def1 X A).mp (hSi.1 A hA)) hA

/-- PROB_1:21: A, B Event of Si → A ∪ B is Event of Si. -/
theorem th21 {X Si A B : TarskiSet.{u}} (hSi : isSigmaField X Si)
    (hA : isEvent Si A) (hB : isEvent Si B) : isEvent Si (A ∪ B) :=
  th3 (th16 hSi) hA hB

/-- PROB_1:22 & Registration: ∅ is an (empty) Event of Si. -/
theorem th22 {X Si : TarskiSet.{u}} (hSi : isSigmaField X Si) :
    isEvent Si (∅ : TarskiSet.{u}) :=
  th4 (th16 hSi)

/-- PROB_1:23: X is an Event of Si. -/
theorem th23 {X Si : TarskiSet.{u}} (hSi : isSigmaField X Si) : isEvent Si X :=
  th5 (th16 hSi)

/-- PROB_1:24: A, B Event of Si → A \ B is Event of Si. -/
theorem th24 {X Si A B : TarskiSet.{u}} (hSi : isSigmaField X Si)
    (hA : isEvent Si A) (hB : isEvent Si B) : isEvent Si (A \ B) :=
  th6 (th16 hSi) hA hB

/-- [#] Si = X (top event of SigmaField Si). -/
def topEvent (X _Si : TarskiSet.{u}) : TarskiSet.{u} := X

/-- PROB_1:25: A1 is SetSequence of Si ↔ ∀ n ∈ NAT, A1.n is Event of Si. -/
theorem th25 {X Si A1 : TarskiSet.{u}} (hA : isSetSequence X A1) :
    isSetSequenceOf X Si A1 ↔ ∀ n, n ∈ NUMBERS.NAT → isEvent Si (FUNCT_1.apply A1 n) := by
  have hff := FUNCT_2.functionOf_isFunction hA
  constructor
  · intro hAS n hn
    exact hAS.2 _ ((FUNCT_1.def3 hff.2).mpr ⟨n, (setSeq_dom hA).symm ▸ hn, rfl⟩)
  · intro hall
    refine ⟨hA, fun Z hZ => ?_⟩
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hff.2).mp hZ
    exact hall n ((setSeq_dom hA) ▸ hn)

/-- PROB_1:26: ASeq is SetSequence of Sigma → Union ASeq is Event of Sigma. -/
theorem th26 {X Si ASeq : TarskiSet.{u}}
    (hSi : isSigmaField X Si) (hAS : isSetSequenceOf X Si ASeq) :
    isEvent Si (CARD_3.Union ASeq) :=
  th17 hSi hAS

/-! ## Definition of sigma-Additive Probability (Def8, Th27-Th39) -/

/-- PROB_1:27 (Th27): existence of the Dirac indicator function on Sigma for a point p. -/
theorem th27 (Sigma p : TarskiSet.{u}) :
    ∃ f, FUNCT_1.isFunction f ∧ RELAT_1.dom f = Sigma ∧
      ∀ D, D ∈ Sigma → (p ∈ D → FUNCT_1.apply f D = FUNCT_3.one) ∧
        (p ∉ D → FUNCT_1.apply f D = (∅ : TarskiSet.{u})) := by
  let g : TarskiSet.{u} → TarskiSet.{u} := fun D => if p ∈ D then FUNCT_3.one else ∅
  obtain ⟨f, hff, hfdom, hfapp⟩ := FUNCT_1.sch_Lambda Sigma g
  refine ⟨f, hff, hfdom, fun D hD => ?_⟩
  rw [hfapp D hD]; dsimp [g]
  exact ⟨fun hp => ite_eq_left hp, fun hnp => ite_eq_right hnp⟩

/-- PROB_1:28 (Th28): existence of the Dirac function P : Sigma → REAL for a point p. -/
theorem th28 (Sigma p : TarskiSet.{u}) :
    ∃ P, FUNCT_2.isFunctionOf P Sigma NUMBERS.REAL ∧
      ∀ D, D ∈ Sigma → (p ∈ D → FUNCT_1.apply P D = FUNCT_3.one) ∧
        (p ∉ D → FUNCT_1.apply P D = (∅ : TarskiSet.{u})) := by
  obtain ⟨f, hff, hfdom, hspec⟩ := th27 Sigma p
  have hrel : f ⊆ ZFMISC_1.product Sigma NUMBERS.REAL := by
    intro z hz
    obtain ⟨D, y, rfl⟩ := hff.1 z hz
    obtain ⟨hD, hy⟩ := (FUNCT_1.th1 hff.2).mp hz
    have hDS : D ∈ Sigma := hfdom ▸ hD
    refine ZFMISC_1.th87.mpr ⟨hDS, ?_⟩
    by_cases hp : p ∈ D
    · rw [hy, (hspec D hDS).1 hp]; exact one_isReal
    · rw [hy, (hspec D hDS).2 hp]; exact zero_isReal
  exact ⟨f, ⟨⟨hff, hrel⟩, fun _ => hfdom, fun h0 => (REAL_nonempty h0).elim⟩, hspec⟩

/-- PROB_1:29 (Th29): for P : Sigma → REAL and SetSequence ASeq of Sigma, P * ASeq is a Real_Sequence. -/
theorem th29 {Omega Sigma ASeq P : TarskiSet.{u}}
    (hAS : isSetSequenceOf Omega Sigma ASeq)
    (hP : FUNCT_2.isFunctionOf P Sigma NUMBERS.REAL) :
    SEQ_1.isRealSequence (RELAT_1.comp ASeq P) := by
  have hAf := FUNCT_2.functionOf_isFunction hAS.1
  have hPf := FUNCT_2.functionOf_isFunction hP
  have hcf := FUNCT_1.comp_isFunction hAf hPf
  have hPdom : RELAT_1.dom P = Sigma := hP.2.1 REAL_nonempty
  have hcdom : RELAT_1.dom (RELAT_1.comp ASeq P) = NUMBERS.NAT := by
    refine XBOOLE_0.eq_iff_subset.mpr ⟨fun n hn => ?_, fun n hn => ?_⟩
    · obtain ⟨y, hy⟩ := (RELAT_1.dom_iff _ _).mp hn
      obtain ⟨z, hz1, _⟩ := (RELAT_1.def8 _ _ _ _).mp hy
      exact (setSeq_dom hAS.1) ▸ (RELAT_1.dom_iff _ _).mpr ⟨z, hz1⟩
    · have hnA : n ∈ RELAT_1.dom ASeq := (setSeq_dom hAS.1).symm ▸ hn
      have hAnS : FUNCT_1.apply ASeq n ∈ Sigma :=
        hAS.2 _ ((FUNCT_1.def3 hAf.2).mpr ⟨n, hnA, rfl⟩)
      have hAnP : FUNCT_1.apply ASeq n ∈ RELAT_1.dom P := hPdom.symm ▸ hAnS
      exact (RELAT_1.dom_iff _ _).mpr ⟨FUNCT_1.apply P (FUNCT_1.apply ASeq n),
        (RELAT_1.def8 _ _ _ _).mpr ⟨FUNCT_1.apply ASeq n,
          (FUNCT_1.th1 hAf.2).mpr ⟨hnA, rfl⟩, (FUNCT_1.th1 hPf.2).mpr ⟨hAnP, rfl⟩⟩⟩
  have hrel : RELAT_1.comp ASeq P ⊆ ZFMISC_1.product NUMBERS.NAT NUMBERS.REAL := by
    intro z hz
    obtain ⟨n, y, rfl⟩ := hcf.1 z hz
    obtain ⟨D, h1, h2⟩ := (RELAT_1.def8 _ _ _ _).mp hz
    have hnN : n ∈ NUMBERS.NAT := (setSeq_dom hAS.1) ▸ (RELAT_1.dom_iff _ _).mpr ⟨D, h1⟩
    have hyR : y ∈ NUMBERS.REAL := (ZFMISC_1.th87.mp (hP.1.2 _ h2)).2
    exact ZFMISC_1.th87.mpr ⟨hnN, hyR⟩
  exact ⟨⟨hcf, hrel⟩, fun _ => hcdom, fun h0 => (REAL_nonempty h0).elim⟩

/-- PROB_1:def 8 (Def8): mode Probability of Sigma. -/
def isProbability (Omega Sigma P : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf P Sigma NUMBERS.REAL ∧
  (∀ A, isEvent Sigma A → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply P A) ∧
  FUNCT_1.apply P Omega = FUNCT_3.one ∧
  (∀ A B, isEvent Sigma A → isEvent Sigma B → XBOOLE_0.misses A B →
    FUNCT_1.apply P (A ∪ B) = FUNCT_1.apply P A +ᶜ FUNCT_1.apply P B) ∧
  (∀ ASeq, isSetSequenceOf Omega Sigma ASeq → isNonAscending ASeq →
    COMSEQ_2.isConvergent (RELAT_1.comp ASeq P) ∧
    SEQ_2.lim (RELAT_1.comp ASeq P) = FUNCT_1.apply P (Intersection Omega ASeq))

/-- Existence of a Probability of Sigma for nonempty Omega (via Dirac measure, Th28 + Th1). -/
theorem exists_probability {Omega Sigma : TarskiSet.{u}}
    (hne : Omega ≠ (∅ : TarskiSet.{u})) (hSi : isSigmaField Omega Sigma) :
    ∃ P, isProbability Omega Sigma P := by
  obtain ⟨p, hp⟩ := ne_empty_exists hne
  obtain ⟨P, hP, hspec⟩ := th28 Sigma p
  have hPf := FUNCT_2.functionOf_isFunction hP
  refine ⟨P, hP, ?_, ?_, ?_, ?_⟩
  · intro A hA
    by_cases hpA : p ∈ A
    · rw [(hspec A hA).1 hpA]; exact zero_le_one
    · rw [(hspec A hA).2 hpA]; exact XXREAL_0.le_refl (XREAL_0.real_isExtReal zero_isReal)
  · exact (hspec Omega (th23 hSi)).1 hp
  · intro A B hA hB hmiss
    have hAB : isEvent Sigma (A ∪ B) := th21 hSi hA hB
    by_cases hpA : p ∈ A
    · have hnpB : p ∉ B := fun hpB =>
        (XBOOLE_0.empty_iff p).mp (hmiss ▸ (XBOOLE_0.def4 A B p).mpr ⟨hpA, hpB⟩)
      rw [(hspec (A ∪ B) hAB).1 ((XBOOLE_0.def3 A B p).mpr (Or.inl hpA)),
          (hspec A hA).1 hpA, (hspec B hB).2 hnpB, real_add_zero one_isReal]
    · by_cases hpB : p ∈ B
      · rw [(hspec (A ∪ B) hAB).1 ((XBOOLE_0.def3 A B p).mpr (Or.inr hpB)),
            (hspec A hA).2 hpA, (hspec B hB).1 hpB, real_zero_add one_isReal]
      · have hnpAB : p ∉ A ∪ B := fun h => ((XBOOLE_0.def3 A B p).mp h).elim hpA hpB
        rw [(hspec (A ∪ B) hAB).2 hnpAB, (hspec A hA).2 hpA, (hspec B hB).2 hpB,
            real_add_zero zero_isReal]
  · intro ASeq hAS hna
    have hAf := FUNCT_2.functionOf_isFunction hAS.1
    have hrseq := th29 hAS hP
    have hIntS : Intersection Omega ASeq ∈ Sigma := hSi.2.2.2 ASeq hAS.1 hAS.2
    have hcomp_app : ∀ m, m ∈ NUMBERS.NAT →
        FUNCT_1.apply (RELAT_1.comp ASeq P) m = FUNCT_1.apply P (FUNCT_1.apply ASeq m) :=
      fun m hm => FUNCT_1.th13 hAf.2 hPf.2 ((setSeq_dom hAS.1).symm ▸ hm)
    by_cases hpI : p ∈ Intersection Omega ASeq
    · rw [(hspec _ hIntS).1 hpI]
      refine th1 one_isReal hrseq ⟨∅, NUMBERS.zero_mem_NAT, fun m hm _ => ?_⟩
      rw [hcomp_app m hm]
      have hAmS : FUNCT_1.apply ASeq m ∈ Sigma := (th25 hAS.1).mp hAS m hm
      exact (hspec _ hAmS).1 ((th13 hAS.1).mp hpI m hm)
    · rw [(hspec _ hIntS).2 hpI]
      have hex : ∃ n, n ∈ NUMBERS.NAT ∧ p ∉ FUNCT_1.apply ASeq n :=
        Classical.byContradiction fun h => hpI ((th13 hAS.1).mpr fun n hn =>
          Classical.byContradiction fun hnp => h ⟨n, hn, hnp⟩)
      obtain ⟨n, hn, hnpn⟩ := hex
      refine th1 zero_isReal hrseq ⟨n, hn, fun m hm hnm => ?_⟩
      rw [hcomp_app m hm]
      have hAmS : FUNCT_1.apply ASeq m ∈ Sigma := (th25 hAS.1).mp hAS m hm
      exact (hspec _ hAmS).2 (fun hpm => hnpn (hna n m hn hm hnm p hpm))

private theorem prob_isReal {Omega Sigma P A : TarskiSet.{u}}
    (hP : isProbability Omega Sigma P) (hA : isEvent Sigma A) :
    XREAL_0.isReal (FUNCT_1.apply P A) := by
  have hPf := FUNCT_2.functionOf_isFunction hP.1
  have hPdom : RELAT_1.dom P = Sigma := hP.1.2.1 REAL_nonempty
  have hAD : A ∈ RELAT_1.dom P := hPdom.symm ▸ hA
  exact (ZFMISC_1.th87.mp (hP.1.1.2 _ ((FUNCT_1.th1 hPf.2).mpr ⟨hAD, rfl⟩))).2

/-- Registration: every Probability of Sigma is zeroed (P.∅ = 0). -/
theorem probability_isZeroed {Omega Sigma P : TarskiSet.{u}}
    (hSi : isSigmaField Omega Sigma) (hP : isProbability Omega Sigma P) :
    VALUED_0.isZeroed P := by
  have h0S : isEvent Sigma (∅ : TarskiSet.{u}) := th22 hSi
  have h0R := prob_isReal hP h0S
  have hmiss : XBOOLE_0.misses (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}) := XBOOLE_0.inter_idem _
  have hadd := hP.2.2.2.1 ∅ ∅ h0S h0S hmiss
  rw [XBOOLE_0.union_idem] at hadd
  have hsub := real_eq_sub_of_add_eq h0R h0R h0R hadd.symm
  rw [real_sub_self h0R] at hsub
  exact hsub

/-- PROB_1:30: P.([#] Sigma) = 1. -/
theorem th30 {Omega Sigma P : TarskiSet.{u}} (hP : isProbability Omega Sigma P) :
    FUNCT_1.apply P (topEvent Omega Sigma) = FUNCT_3.one :=
  hP.2.2.1

/-- PROB_1:31 (Th31): P.(([#] Sigma) \ A) + P.A = 1. -/
theorem th31 {Omega Sigma P A : TarskiSet.{u}}
    (hSi : isSigmaField Omega Sigma) (hP : isProbability Omega Sigma P)
    (hA : isEvent Sigma A) :
    FUNCT_1.apply P (topEvent Omega Sigma \ A) +ᶜ FUNCT_1.apply P A = FUNCT_3.one := by
  have hAO : A ⊆ Omega := (ZFMISC_1.def1 Omega A).mp (hSi.1 A hA)
  have hAc : isEvent Sigma (Omega \ A) := th20 hSi hA
  have hmiss : XBOOLE_0.misses (Omega \ A) A := XBOOLE_0.empty_eq fun ⟨x, hx⟩ => by
    obtain ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    exact ((XBOOLE_0.def5 _ _ _).mp h1).2 h2
  have hun : (Omega \ A) ∪ A = Omega := XBOOLE_0.eq_iff_subset.mpr ⟨
    XBOOLE_1.th8 XBOOLE_1.th36 hAO,
    fun x hx => by
      by_cases ha : x ∈ A
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ha)
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def5 _ _ _).mpr ⟨hx, ha⟩))⟩
  rw [topEvent, ← hP.2.2.2.1 _ _ hAc hA hmiss, hun, hP.2.2.1]

/-- PROB_1:32: P.(([#] Sigma) \ A) = 1 - P.A. -/
theorem th32 {Omega Sigma P A : TarskiSet.{u}}
    (hSi : isSigmaField Omega Sigma) (hP : isProbability Omega Sigma P)
    (hA : isEvent Sigma A) :
    FUNCT_1.apply P (topEvent Omega Sigma \ A) = FUNCT_3.one -ᶜ FUNCT_1.apply P A :=
  real_eq_sub_of_add_eq (prob_isReal hP (th20 hSi hA)) (prob_isReal hP hA) one_isReal (th31 hSi hP hA)

/-- PROB_1:33 (Th33): A ⊆ B → P.(B \ A) = P.B - P.A. -/
theorem th33 {Omega Sigma P A B : TarskiSet.{u}}
    (hSi : isSigmaField Omega Sigma) (hP : isProbability Omega Sigma P)
    (hA : isEvent Sigma A) (hB : isEvent Sigma B) (hAB : A ⊆ B) :
    FUNCT_1.apply P (B \ A) = FUNCT_1.apply P B -ᶜ FUNCT_1.apply P A := by
  have hBA : isEvent Sigma (B \ A) := th24 hSi hB hA
  have hmiss : XBOOLE_0.misses (B \ A) A := XBOOLE_0.empty_eq fun ⟨x, hx⟩ => by
    obtain ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    exact ((XBOOLE_0.def5 _ _ _).mp h1).2 h2
  have hun : (B \ A) ∪ A = B := XBOOLE_0.eq_iff_subset.mpr ⟨
    XBOOLE_1.th8 XBOOLE_1.th36 hAB,
    fun x hx => by
      by_cases ha : x ∈ A
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ha)
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def5 _ _ _).mpr ⟨hx, ha⟩))⟩
  have hadd : FUNCT_1.apply P (B \ A) +ᶜ FUNCT_1.apply P A = FUNCT_1.apply P B := by
    rw [← hP.2.2.2.1 _ _ hBA hA hmiss, hun]
  exact real_eq_sub_of_add_eq (prob_isReal hP hBA) (prob_isReal hP hA) (prob_isReal hP hB) hadd

/-- PROB_1:34 (Th34): A ⊆ B → P.A ≤ P.B. -/
theorem th34 {Omega Sigma P A B : TarskiSet.{u}}
    (hSi : isSigmaField Omega Sigma) (hP : isProbability Omega Sigma P)
    (hA : isEvent Sigma A) (hB : isEvent Sigma B) (hAB : A ⊆ B) :
    FUNCT_1.apply P A ≤ᵉ FUNCT_1.apply P B := by
  have hBA : isEvent Sigma (B \ A) := th24 hSi hB hA
  have hPA := prob_isReal hP hA
  have hPB := prob_isReal hP hB
  have hPBA := prob_isReal hP hBA
  have hge0 : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply P (B \ A) := hP.2.1 _ hBA
  have h1 := (XREAL_1.th6 zero_isReal hPBA hPA).mp hge0
  rw [real_zero_add hPA, th33 hSi hP hA hB hAB,
      ← XCMPLX_1.th27 (XREAL_0.real_isComplex hPB) (XREAL_0.real_isComplex hPA)] at h1
  exact h1

/-- PROB_1:35: P.A ≤ 1. -/
theorem th35 {Omega Sigma P A : TarskiSet.{u}}
    (hSi : isSigmaField Omega Sigma) (hP : isProbability Omega Sigma P)
    (hA : isEvent Sigma A) :
    FUNCT_1.apply P A ≤ᵉ FUNCT_3.one := by
  rw [← hP.2.2.1]
  exact th34 hSi hP hA (th23 hSi) ((ZFMISC_1.def1 Omega A).mp (hSi.1 A hA))

/-- PROB_1:36 (Th36): P.(A ∪ B) = P.A + P.(B \ A). -/
theorem th36 {Omega Sigma P A B : TarskiSet.{u}}
    (hSi : isSigmaField Omega Sigma) (hP : isProbability Omega Sigma P)
    (hA : isEvent Sigma A) (hB : isEvent Sigma B) :
    FUNCT_1.apply P (A ∪ B) = FUNCT_1.apply P A +ᶜ FUNCT_1.apply P (B \ A) := by
  have hBA : isEvent Sigma (B \ A) := th24 hSi hB hA
  have hmiss : XBOOLE_0.misses A (B \ A) := XBOOLE_0.empty_eq fun ⟨x, hx⟩ => by
    obtain ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    exact ((XBOOLE_0.def5 _ _ _).mp h2).2 h1
  have hBsub : B ⊆ A ∪ B := fun x hx => (XBOOLE_0.def3 A B x).mpr (Or.inr hx)
  have hun : A ∪ (B \ A) = A ∪ B := XBOOLE_0.eq_iff_subset.mpr ⟨
    XBOOLE_1.th8 XBOOLE_1.th7 (XBOOLE_1.th1 XBOOLE_1.th36 hBsub),
    fun x hx => by
      rcases (XBOOLE_0.def3 A B x).mp hx with ha | hb
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ha)
      · by_cases ha : x ∈ A
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ha)
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XBOOLE_0.def5 _ _ _).mpr ⟨hb, ha⟩))⟩
  rw [← hun, hP.2.2.2.1 _ _ hA hBA hmiss]

/-- PROB_1:37 (Th37): P.(A ∪ B) = P.A + P.(B \ (A ∩ B)). -/
theorem th37 {Omega Sigma P A B : TarskiSet.{u}}
    (hSi : isSigmaField Omega Sigma) (hP : isProbability Omega Sigma P)
    (hA : isEvent Sigma A) (hB : isEvent Sigma B) :
    FUNCT_1.apply P (A ∪ B) = FUNCT_1.apply P A +ᶜ FUNCT_1.apply P (B \ (A ∩ B)) := by
  have heq : B \ (A ∩ B) = B \ A := XBOOLE_0.eq_iff_subset.mpr ⟨
    fun x hx => by
      obtain ⟨hb, hni⟩ := (XBOOLE_0.def5 _ _ _).mp hx
      exact (XBOOLE_0.def5 _ _ _).mpr ⟨hb, fun ha => hni ((XBOOLE_0.def4 A B x).mpr ⟨ha, hb⟩)⟩,
    fun x hx => by
      obtain ⟨hb, hna⟩ := (XBOOLE_0.def5 _ _ _).mp hx
      exact (XBOOLE_0.def5 _ _ _).mpr ⟨hb, fun hi => hna ((XBOOLE_0.def4 A B x).mp hi).1⟩⟩
  rw [heq, th36 hSi hP hA hB]

/-- PROB_1:38 (Th38): P.(A ∪ B) = P.A + P.B - P.(A ∩ B). -/
theorem th38 {Omega Sigma P A B : TarskiSet.{u}}
    (hSi : isSigmaField Omega Sigma) (hP : isProbability Omega Sigma P)
    (hA : isEvent Sigma A) (hB : isEvent Sigma B) :
    FUNCT_1.apply P (A ∪ B) = FUNCT_1.apply P A +ᶜ FUNCT_1.apply P B -ᶜ FUNCT_1.apply P (A ∩ B) := by
  have hAB : isEvent Sigma (A ∩ B) := th19 hSi hA hB
  have hsub : A ∩ B ⊆ B := XBOOLE_0.inter_comm A B ▸ XBOOLE_1.th17
  have hcA := XREAL_0.real_isComplex (prob_isReal hP hA)
  have hcB := XREAL_0.real_isComplex (prob_isReal hP hB)
  have hcAB := XREAL_0.real_isComplex (prob_isReal hP hAB)
  rw [th37 hSi hP hA hB, th33 hSi hP hAB hB hsub,
      XCMPLX_0.add_comm hcA (XREAL_0.real_isComplex (XREAL_0.sub_isReal (prob_isReal hP hB) (prob_isReal hP hAB))),
      ← XCMPLX_1.th29 hcB hcA hcAB, XCMPLX_0.add_comm hcB hcA]

/-- PROB_1:39: P.(A ∪ B) ≤ P.A + P.B. -/
theorem th39 {Omega Sigma P A B : TarskiSet.{u}}
    (hSi : isSigmaField Omega Sigma) (hP : isProbability Omega Sigma P)
    (hA : isEvent Sigma A) (hB : isEvent Sigma B) :
    FUNCT_1.apply P (A ∪ B) ≤ᵉ FUNCT_1.apply P A +ᶜ FUNCT_1.apply P B := by
  rw [th38 hSi hP hA hB]
  have hAB : isEvent Sigma (A ∩ B) := th19 hSi hA hB
  exact real_sub_le_self (XREAL_0.add_isReal (prob_isReal hP hA) (prob_isReal hP hB))
    (prob_isReal hP hAB) (hP.2.1 _ hAB)

/-! ## Generated Sigma-Field sigma(X) and Borel Sets (Def9-Def12) -/

/-- PROB_1:def 9: sigma(X), the smallest SigmaField of Omega containing X. -/
noncomputable def sigmaFieldGen (Omega X : TarskiSet.{u}) : TarskiSet.{u} :=
  SETFAM_1.meet (XXREAL_1.sepSet (ZFMISC_1.bool (ZFMISC_1.bool Omega))
    (fun Z => X ⊆ Z ∧ isSigmaField Omega Z))

/-- PROB_1:def 9 specification: sigma(X) is the smallest SigmaField of Omega containing X. -/
theorem sigmaFieldGen_spec {Omega X : TarskiSet.{u}} (hX : SETFAM_1.isSubsetFamily X Omega) :
    isSigmaField Omega (sigmaFieldGen Omega X) ∧ X ⊆ sigmaFieldGen Omega X ∧
      ∀ Z, X ⊆ Z → isSigmaField Omega Z → sigmaFieldGen Omega X ⊆ Z := by
  let Fam := XXREAL_1.sepSet (ZFMISC_1.bool (ZFMISC_1.bool Omega))
    (fun Z => X ⊆ Z ∧ isSigmaField Omega Z)
  have hbool_mem : ZFMISC_1.bool Omega ∈ Fam :=
    (XXREAL_1.sepSet_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (TARSKI.subset_refl _), hX, th40 Omega⟩
  have hFam_ne : Fam ≠ (∅ : TarskiSet.{u}) :=
    fun h => (XBOOLE_0.empty_iff _).mp (h ▸ hbool_mem)
  have hmem_iff : ∀ A, A ∈ sigmaFieldGen Omega X ↔ ∀ Z, Z ∈ Fam → A ∈ Z :=
    fun A => SETFAM_1.def1 hFam_ne
  have hXsub : X ⊆ sigmaFieldGen Omega X := fun A hA =>
    (hmem_iff A).mpr fun Z hZ => ((XXREAL_1.sepSet_iff _ _ _).mp hZ).2.1 A hA
  have hmin : ∀ Z, X ⊆ Z → isSigmaField Omega Z → sigmaFieldGen Omega X ⊆ Z := by
    intro Z hXZ hZ
    have hZF : Z ∈ Fam := (XXREAL_1.sepSet_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hZ.1, hXZ, hZ⟩
    exact SETFAM_1.th3 hZF
  have hsf : isSigmaField Omega (sigmaFieldGen Omega X) := by
    refine ⟨SETFAM_1.th3 hbool_mem, ?_, ?_, ?_⟩
    · have h0 : (∅ : TarskiSet.{u}) ∈ sigmaFieldGen Omega X :=
        (hmem_iff ∅).mpr fun Z hZ => th22 ((XXREAL_1.sepSet_iff _ _ _).mp hZ).2.2
      exact fun h => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ h0)
    · intro A hAO hA
      refine (hmem_iff (Omega \ A)).mpr fun Z hZ => ?_
      have hZsf := ((XXREAL_1.sepSet_iff _ _ _).mp hZ).2.2
      exact hZsf.2.2.1 A hAO ((hmem_iff A).mp hA Z hZ)
    · intro A1 hA1 hA1rng
      refine (hmem_iff (Intersection Omega A1)).mpr fun Z hZ => ?_
      have hZsf := ((XXREAL_1.sepSet_iff _ _ _).mp hZ).2.2
      exact hZsf.2.2.2 A1 hA1 (XBOOLE_1.th1 hA1rng (SETFAM_1.th3 hZ))
  exact ⟨hsf, hXsub, hmin⟩

/-- PROB_1:def 10: halfline r = ].-infty, r.[. -/
noncomputable def halfline (r : TarskiSet.{u}) : TarskiSet.{u} :=
  XXREAL_1.openInt XXREAL_0.negInfty r

theorem halfline_sub_REAL {r : TarskiSet.{u}} (hr : XXREAL_0.isExtReal r) :
    halfline r ⊆ NUMBERS.REAL := by
  intro x hx
  rw [halfline, XXREAL_1.def4] at hx
  obtain ⟨hxE, hlt1, hlt2⟩ := (XXREAL_1.sepSet_iff _ _ _).mp hx
  rcases XXREAL_0.th14 hxE with hxR | rfl | rfl
  · exact hxR
  · exact (hlt2.2 (XXREAL_0.th1 XXREAL_0.posInfty_isExtReal hr hlt2.1 (XXREAL_0.th3 r))).elim
  · exact (hlt1.2 rfl).elim

/-- PROB_1:def 11: Family_of_halflines = { halfline r | r ∈ REAL }. -/
noncomputable def Family_of_halflines : TarskiSet.{u} :=
  XXREAL_1.sepSet (ZFMISC_1.bool NUMBERS.REAL) (fun A => ∃ r, r ∈ NUMBERS.REAL ∧ A = halfline r)

theorem Family_of_halflines_isSubsetFamily :
    SETFAM_1.isSubsetFamily Family_of_halflines NUMBERS.REAL :=
  fun _A hA => ((XXREAL_1.sepSet_iff _ _ _).mp hA).1

/-- PROB_1:def 12: Borel_Sets = sigma(Family_of_halflines). -/
noncomputable def Borel_Sets : TarskiSet.{u} :=
  sigmaFieldGen NUMBERS.REAL Family_of_halflines

theorem Borel_Sets_isSigmaField : isSigmaField NUMBERS.REAL Borel_Sets :=
  (sigmaFieldGen_spec Family_of_halflines_isSubsetFamily).1

end PROB_1
