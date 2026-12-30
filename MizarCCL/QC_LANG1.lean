module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ENUMSET1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.MCART_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.CARD_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.WELLORD1
public import MizarCCL.WELLORD2
public import MizarCCL.RELAT_2
public import MizarCCL.ORDERS_1
public import MizarCCL.ZF_LANG

/-!
# QC_LANG1 — A First Order Language

Translation of Mizar MML article `QC_LANG1` (`vendor/mml/qc_lang1.miz`,
index 144) by Piotr Rudnicki and Andrzej Trybulec into pure `TarskiSet`.

## Coverage
- 31 theorems: `th1`–`th31`.
- 41 definitions (`Def1`–`Def41`): `isQCAlphabet`, `QCSymbols`, `QCVariables`,
  `boundQCVariables`, `fixedQCVariables`, `freeQCVariables`, `QCPredSymbols`,
  `theArityOf`, `karyQCPredSymbols`, `isAClosed`, `QCWFF`, `predApp`, `toFinSeq`,
  `VERUM`, `negForm`, `conjForm`, `allForm`, `isAtomic`, `isNegative`,
  `isConjunctive`, `isUniversal`, `thePredSymbolOf`, `theArgumentsOf`,
  `theArgumentOf`, `theLeftArgumentOf`, `theRightArgumentOf`, `boundIn`,
  `theScopeOf`, `stillNotBoundInList`, `stillNotBoundIn`, `isClosed`,
  `symbolOrderRel`, `symLE`, `symLT`, `symMin`, `symZero`, `symSeg`,
  `symSucc`, `symCast`, `symAdd`, `oneIn`.
- 3 schemes: `sch_QCInd`, `sch_QCInd2`, `sch_QCFuncEx`.
- Registrations for non-emptiness of alphabets, symbols, variables, predicates,
  variable lists, and `A`-closed sets.
-/

@[expose] public section

namespace QC_LANG1

universe u

local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:65 " ^ᶠ " => FINSEQ_1.concat

-- ============================================================================
-- Numerals 0..7 and Small Helpers
-- ============================================================================

noncomputable abbrev num0 : TarskiSet.{u} := ZF_LANG.num0
noncomputable abbrev num1 : TarskiSet.{u} := ZF_LANG.num1
noncomputable abbrev num2 : TarskiSet.{u} := ZF_LANG.num2
noncomputable abbrev num3 : TarskiSet.{u} := ZF_LANG.num3
noncomputable abbrev num4 : TarskiSet.{u} := ZF_LANG.num4
noncomputable abbrev num5 : TarskiSet.{u} := ZF_LANG.num5
noncomputable def num6 : TarskiSet.{u} := ORDINAL1.succ num5
noncomputable def num7 : TarskiSet.{u} := ORDINAL1.succ num6

theorem num6_isNat : ORDINAL1.isNatural (num6 : TarskiSet.{u}) :=
  (ORDINAL1.def12 _).mpr ((ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 _ ((ORDINAL1.def12 _).mp ZF_LANG.num5_isNat))

theorem num7_isNat : ORDINAL1.isNatural (num7 : TarskiSet.{u}) :=
  (ORDINAL1.def12 _).mpr ((ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 _ ((ORDINAL1.def12 _).mp num6_isNat))

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  NUMBERS.th15 _ (NUMBERS.th17 _ ((ORDINAL1.def12 _).mp hn))

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XCMPLX_0.isComplex n :=
  NUMBERS.th11 _ (nat_isReal hn)

private theorem ord_trans {A B C : TarskiSet.{u}}
    (hC : ORDINAL1.isOrdinal C) (hAB : A ∈ B) (hBC : B ∈ C) : A ∈ C :=
  hC.1 B hBC A hAB

private theorem num0_in_1 : (num0 : TarskiSet.{u}) ∈ num1 := by unfold num0 num1 ZF_LANG.num0 ZF_LANG.num1 FUNCT_3.one; exact (TARSKI.def1 ∅ ∅).mpr rfl
private theorem num1_in_2 : (num1 : TarskiSet.{u}) ∈ num2 := by unfold num1 num2 ZF_LANG.num1 ZF_LANG.num2; exact ORDINAL1.th6 _
private theorem num2_in_3 : (num2 : TarskiSet.{u}) ∈ num3 := by unfold num2 num3 ZF_LANG.num2 ZF_LANG.num3; exact ORDINAL1.th6 _
private theorem num3_in_4 : (num3 : TarskiSet.{u}) ∈ num4 := by unfold num3 num4 ZF_LANG.num3 ZF_LANG.num4; exact ORDINAL1.th6 _
private theorem num4_in_5 : (num4 : TarskiSet.{u}) ∈ num5 := by unfold num4 num5 ZF_LANG.num4 ZF_LANG.num5; exact ORDINAL1.th6 _
private theorem num5_in_6 : (num5 : TarskiSet.{u}) ∈ num6 := by unfold num6; exact ORDINAL1.th6 _
private theorem num6_in_7 : (num6 : TarskiSet.{u}) ∈ num7 := by unfold num7; exact ORDINAL1.th6 _

private theorem ne_of_mem {a b : TarskiSet.{u}} (h : a ∈ b) : a ≠ b :=
  fun heq => ORDINAL1.not_mem_self a (heq ▸ h)

private theorem pair_fst (a b : TarskiSet.{u}) : XTUPLE_0.fst (TARSKI.pair a b) = a :=
  XTUPLE_0.fst_pair a b

private theorem pair_snd (a b : TarskiSet.{u}) : XTUPLE_0.snd (TARSKI.pair a b) = b :=
  XTUPLE_0.snd_pair a b

-- ============================================================================
-- Preliminaries & QC-Alphabet (Th1-Th6, Def1-Def9)
-- ============================================================================

/-- `QC_LANG1:1` (unlabeled): `[: {k}, D2 :] ⊆ [: D1, D2 :]`. -/
theorem th1 {D1 D2 k : TarskiSet.{u}} (hk : k ∈ D1) :
    ZFMISC_1.product (TARSKI.singleton k) D2 ⊆ ZFMISC_1.product D1 D2 :=
  (ZFMISC_1.th95 (Z := D2) (fun x hx => ((TARSKI.def1 k x).mp hx).symm ▸ hk)).1

/-- `QC_LANG1:2` (unlabeled): `[: {k1, k2, k3}, D2 :] ⊆ [: D1, D2 :]`. -/
theorem th2 {D1 D2 k1 k2 k3 : TarskiSet.{u}} (hk1 : k1 ∈ D1) (hk2 : k2 ∈ D1) (hk3 : k3 ∈ D1) :
    ZFMISC_1.product (ENUMSET1.enumset3 k1 k2 k3) D2 ⊆ ZFMISC_1.product D1 D2 :=
  (ZFMISC_1.th95 (Z := D2) (fun _ hx => by
    rcases (ENUMSET1.def1 _ _ _ _).mp hx with rfl | rfl | rfl <;> assumption)).1

/-- `QC_LANG1:def 1` (`Def1`): `QC-alphabet`. -/
def isQCAlphabet (A : TarskiSet.{u}) : Prop :=
  A ≠ ∅ ∧ ∃ X, (ORDINAL1.omega : TarskiSet.{u}) ⊆ X ∧ A = ZFMISC_1.product ORDINAL1.omega X

theorem exists_QCAlphabet : ∃ A : TarskiSet.{u}, isQCAlphabet A := by
  refine ⟨ZFMISC_1.product ORDINAL1.omega ORDINAL1.omega, ?_, ORDINAL1.omega, fun _ h => h, rfl⟩
  intro h0
  exact (XBOOLE_0.empty_iff (TARSKI.pair ∅ ∅)).mp
    (h0 ▸ (ZFMISC_1.def2 ORDINAL1.omega ORDINAL1.omega (TARSKI.pair ∅ ∅)).mpr ⟨∅, ∅, ORDINAL1.def11.2.1, ORDINAL1.def11.2.1, rfl⟩)

/-- `QC_LANG1:def 2` (`Def2`): `QC-symbols(A) = rng A`. -/
noncomputable def QCSymbols (A : TarskiSet.{u}) : TarskiSet.{u} := RELAT_1.rng A

/-- `QC_LANG1:3` (`Th3`): `NAT ⊆ QC-symbols(A) ∧ 0 ∈ QC-symbols(A)`. -/
theorem th3 {A : TarskiSet.{u}} (hA : isQCAlphabet A) :
    (ORDINAL1.omega : TarskiSet.{u}) ⊆ QCSymbols A ∧ num0 ∈ QCSymbols A := by
  obtain ⟨X, hNX, rfl⟩ := hA.2
  have hsub : (ORDINAL1.omega : TarskiSet.{u}) ⊆ QCSymbols (ZFMISC_1.product ORDINAL1.omega X) := fun x hx =>
    (RELAT_1.rng_iff _ x).mpr ⟨num0, (ZFMISC_1.def2 _ _ _).mpr ⟨num0, x, ORDINAL1.def11.2.1, hNX x hx, rfl⟩⟩
  exact ⟨hsub, hsub num0 ORDINAL1.def11.2.1⟩

theorem QCSymbols_nonempty {A : TarskiSet.{u}} (hA : isQCAlphabet A) : QCSymbols A ≠ ∅ :=
  fun h0 => (XBOOLE_0.empty_iff num0).mp (h0 ▸ (th3 hA).2)

/-- `QC_LANG1:def 3` (`Def3`): `QC-variables(A) = [:{6}, NAT:] ∪ [:{4, 5}, QC-symbols(A):]`. -/
noncomputable def QCVariables (A : TarskiSet.{u}) : TarskiSet.{u} :=
  XBOOLE_0.unionSet (ZFMISC_1.product (TARSKI.singleton num6) ORDINAL1.omega)
    (ZFMISC_1.product (TARSKI.upair num4 num5) (QCSymbols A))

theorem QCVariables_nonempty {A : TarskiSet.{u}} : QCVariables A ≠ ∅ := fun h0 =>
  (XBOOLE_0.empty_iff (TARSKI.pair num6 num0)).mp (h0 ▸ (XBOOLE_0.unionSet_iff _ _ _).mpr
    (Or.inl ((ZFMISC_1.def2 _ _ _).mpr ⟨num6, num0, (TARSKI.def1 _ _).mpr rfl, ORDINAL1.def11.2.1, rfl⟩)))

/-- `QC_LANG1:4` (`Th4`): `QC-variables(A) ⊆ [: NAT, QC-symbols(A) :]`. -/
theorem th4 {A : TarskiSet.{u}} (hA : isQCAlphabet A) :
    QCVariables A ⊆ ZFMISC_1.product ORDINAL1.omega (QCSymbols A) := by
  intro z hz
  rcases (XBOOLE_0.unionSet_iff _ _ _).mp hz with h | h
  · obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp h
    rw [(TARSKI.def1 _ _).mp ha]
    exact (ZFMISC_1.def2 _ _ _).mpr ⟨num6, b, (ORDINAL1.def12 _).mp num6_isNat, (th3 hA).1 b hb, rfl⟩
  · obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp h
    rcases (TARSKI.def2 _ _ _).mp ha with rfl | rfl
    · exact (ZFMISC_1.def2 _ _ _).mpr ⟨num4, b, (ORDINAL1.def12 _).mp ZF_LANG.num4_isNat, hb, rfl⟩
    · exact (ZFMISC_1.def2 _ _ _).mpr ⟨num5, b, (ORDINAL1.def12 _).mp ZF_LANG.num5_isNat, hb, rfl⟩

/-- `QC_LANG1:def 4` (`Def4`): `bound_QC-variables(A) = [:{4}, QC-symbols(A):]`. -/
noncomputable def boundQCVariables (A : TarskiSet.{u}) : TarskiSet.{u} :=
  ZFMISC_1.product (TARSKI.singleton num4) (QCSymbols A)

/-- `QC_LANG1:def 5` (`Def5`): `fixed_QC-variables(A) = [:{5}, QC-symbols(A):]`. -/
noncomputable def fixedQCVariables (A : TarskiSet.{u}) : TarskiSet.{u} :=
  ZFMISC_1.product (TARSKI.singleton num5) (QCSymbols A)

/-- `QC_LANG1:def 6` (`Def6`): `free_QC-variables(A) = [:{6}, NAT:]`. -/
noncomputable def freeQCVariables (_A : TarskiSet.{u}) : TarskiSet.{u} :=
  ZFMISC_1.product (TARSKI.singleton num6) ORDINAL1.omega

theorem boundQCVariables_subset (A : TarskiSet.{u}) : boundQCVariables A ⊆ QCVariables A :=
  fun z hz => (XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inr ((ZFMISC_1.th95 (Z := QCSymbols A)
    (fun _ hx => (TARSKI.def2 _ _ _).mpr (Or.inl ((TARSKI.def1 _ _).mp hx)))).1 z hz))

theorem fixedQCVariables_subset (A : TarskiSet.{u}) : fixedQCVariables A ⊆ QCVariables A :=
  fun z hz => (XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inr ((ZFMISC_1.th95 (Z := QCSymbols A)
    (fun _ hx => (TARSKI.def2 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mp hx)))).1 z hz))

theorem freeQCVariables_subset (A : TarskiSet.{u}) : freeQCVariables A ⊆ QCVariables A :=
  fun _ hz => (XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inl hz)

theorem boundQCVariables_nonempty {A : TarskiSet.{u}} (hA : isQCAlphabet A) : boundQCVariables A ≠ ∅ :=
  fun h0 => (XBOOLE_0.empty_iff (TARSKI.pair num4 num0)).mp
    (h0 ▸ (ZFMISC_1.def2 _ _ _).mpr ⟨num4, num0, (TARSKI.def1 _ _).mpr rfl, (th3 hA).2, rfl⟩)

theorem fixedQCVariables_nonempty {A : TarskiSet.{u}} (hA : isQCAlphabet A) : fixedQCVariables A ≠ ∅ :=
  fun h0 => (XBOOLE_0.empty_iff (TARSKI.pair num5 num0)).mp
    (h0 ▸ (ZFMISC_1.def2 _ _ _).mpr ⟨num5, num0, (TARSKI.def1 _ _).mpr rfl, (th3 hA).2, rfl⟩)

theorem freeQCVariables_nonempty (A : TarskiSet.{u}) : freeQCVariables A ≠ ∅ :=
  fun h0 => (XBOOLE_0.empty_iff (TARSKI.pair num6 num0)).mp
    (h0 ▸ (ZFMISC_1.def2 _ _ _).mpr ⟨num6, num0, (TARSKI.def1 _ _).mpr rfl, ORDINAL1.def11.2.1, rfl⟩)

/-- `QC_LANG1:def 7` (`Def7`): `QC-pred_symbols(A) = { [n, x] | n ∈ NAT, x ∈ QC-symbols(A), 7 ≤ n }`. -/
noncomputable def QCPredSymbols (A : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.product ORDINAL1.omega (QCSymbols A))
    (fun p => ∃ n x, n ∈ ORDINAL1.omega ∧ x ∈ QCSymbols A ∧ num7 ≤ᵉ n ∧ p = TARSKI.pair n x))

theorem mem_QCPredSymbols {A p : TarskiSet.{u}} :
    p ∈ QCPredSymbols A ↔ ∃ n x, n ∈ ORDINAL1.omega ∧ x ∈ QCSymbols A ∧ num7 ≤ᵉ n ∧ p = TARSKI.pair n x := by
  unfold QCPredSymbols
  rw [Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.product ORDINAL1.omega (QCSymbols A))
    (fun p => ∃ n x, n ∈ ORDINAL1.omega ∧ x ∈ QCSymbols A ∧ num7 ≤ᵉ n ∧ p = TARSKI.pair n x))]
  exact ⟨And.right, fun h => ⟨by obtain ⟨n, x, hn, hx, _, rfl⟩ := h; exact (ZFMISC_1.def2 _ _ _).mpr ⟨n, x, hn, hx, rfl⟩, h⟩⟩

theorem QCPredSymbols_nonempty {A : TarskiSet.{u}} (hA : isQCAlphabet A) : QCPredSymbols A ≠ ∅ :=
  fun h0 => (XBOOLE_0.empty_iff (TARSKI.pair num7 num0)).mp
    (h0 ▸ mem_QCPredSymbols.mpr ⟨num7, num0, (ORDINAL1.def12 _).mp num7_isNat, (th3 hA).2,
      XXREAL_0.le_refl (XXREAL_0.real_isExtReal (nat_isReal num7_isNat)), rfl⟩)

/-- `QC_LANG1:5` (unlabeled): `A = [: NAT, QC-symbols(A) :]`. -/
theorem th5 {A : TarskiSet.{u}} (hA : isQCAlphabet A) :
    A = ZFMISC_1.product ORDINAL1.omega (QCSymbols A) := by
  obtain ⟨X, hNX, rfl⟩ := hA.2
  have hrng : QCSymbols (ZFMISC_1.product ORDINAL1.omega X) = X := by
    apply TARSKI.th1; intro y
    rw [QCSymbols, RELAT_1.rng_iff]
    constructor
    · rintro ⟨a, ha⟩; exact ((ZFMISC_1.th87).mp ha).2
    · intro hy; exact ⟨num0, ZFMISC_1.th87.mpr ⟨ORDINAL1.def11.2.1, hy⟩⟩
  rw [hrng]

/-- `QC_LANG1:6` (`Th6`): `QC-pred_symbols(A) ⊆ [: NAT, QC-symbols(A) :]`. -/
theorem th6 (A : TarskiSet.{u}) : QCPredSymbols A ⊆ ZFMISC_1.product ORDINAL1.omega (QCSymbols A) := by
  intro p hp
  obtain ⟨n, x, hn, hx, _, rfl⟩ := mem_QCPredSymbols.mp hp
  exact ZFMISC_1.th87.mpr ⟨hn, hx⟩

theorem theArityOf_exists {A P : TarskiSet.{u}} (hP : P ∈ QCPredSymbols A) :
    ∃ k, ORDINAL1.isNatural k ∧ XTUPLE_0.fst P = num7 +ᶜ k := by
  obtain ⟨n, x, hn, _, h7n, rfl⟩ := mem_QCPredSymbols.mp hP
  obtain ⟨k, hkN, hkeq⟩ := NAT_1.th10 num7_isNat ((ORDINAL1.def12 n).mpr hn) h7n
  exact ⟨k, hkN, by rw [pair_fst, hkeq]⟩

/-- `QC_LANG1:def 8` (`Def8`): `the_arity_of P` satisfies `P`1 = 7 + the_arity_of P`. -/
noncomputable def theArityOf (P : TarskiSet.{u}) : TarskiSet.{u} :=
  XTUPLE_0.fst P -ᶜ num7

theorem def8 {A P : TarskiSet.{u}} (hP : P ∈ QCPredSymbols A) :
    ORDINAL1.isNatural (theArityOf P) ∧ XTUPLE_0.fst P = num7 +ᶜ theArityOf P := by
  obtain ⟨k, hkN, hkeq⟩ := theArityOf_exists hP
  have hsub : theArityOf P = k := by
    unfold theArityOf
    rw [hkeq, XCMPLX_0.add_comm (nat_isComplex num7_isNat) (nat_isComplex hkN)]
    exact (XCMPLX_1.th26 (nat_isComplex hkN) (nat_isComplex num7_isNat)).symm
  rw [hsub]; exact ⟨hkN, hkeq⟩

theorem def8_uniq {A P k : TarskiSet.{u}} (hP : P ∈ QCPredSymbols A)
    (hk : ORDINAL1.isNatural k) (heq : XTUPLE_0.fst P = num7 +ᶜ k) :
    k = theArityOf P := by
  have ⟨haN, haeq⟩ := def8 hP
  have h := heq.symm.trans haeq
  rw [XCMPLX_0.add_comm (nat_isComplex num7_isNat) (nat_isComplex hk),
      XCMPLX_0.add_comm (nat_isComplex num7_isNat) (nat_isComplex haN)] at h
  exact XCMPLX_1.th2 (nat_isComplex hk) (nat_isComplex haN) (nat_isComplex num7_isNat) h

/-- `QC_LANG1:def 9` (`Def9`): `k-ary_QC-pred_symbols(A) = { P ∈ QC-pred_symbols(A) | the_arity_of P = k }`. -/
noncomputable def karyQCPredSymbols (k A : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (QCPredSymbols A) (fun P => theArityOf P = k))

theorem mem_karyQCPredSymbols {k A P : TarskiSet.{u}} :
    P ∈ karyQCPredSymbols k A ↔ P ∈ QCPredSymbols A ∧ theArityOf P = k := by
  unfold karyQCPredSymbols
  exact Classical.choose_spec (XBOOLE_0.sch_separation (QCPredSymbols A) (fun P => theArityOf P = k)) P

theorem karyQCPredSymbols_nonempty {k A : TarskiSet.{u}} (hA : isQCAlphabet A) (hk : ORDINAL1.isNatural k) :
    karyQCPredSymbols k A ≠ ∅ := by
  intro h0
  have h7kN : ORDINAL1.isNatural (num7 +ᶜ k) := NAT_1.add_isNatural num7_isNat hk
  have hP : TARSKI.pair (num7 +ᶜ k) num0 ∈ QCPredSymbols A :=
    mem_QCPredSymbols.mpr ⟨num7 +ᶜ k, num0, (ORDINAL1.def12 _).mp h7kN, (th3 hA).2,
      NAT_1.th11 num7_isNat hk, rfl⟩
  have har : theArityOf (TARSKI.pair (num7 +ᶜ k) num0) = k :=
    (def8_uniq hP hk (pair_fst _ _)).symm
  exact (XBOOLE_0.empty_iff _).mp (h0 ▸ mem_karyQCPredSymbols.mpr ⟨hP, har⟩)

/-- `QC-variable_list of k, A`: `k`-element FinSequence of `QC-variables(A)`. -/
def isQCVariableList (k A ll : TarskiSet.{u}) : Prop :=
  FINSEQ_1.isFinSequenceOf (QCVariables A) ll ∧ FINSEQ_1.len ll = k

theorem exists_QCVariableList {k A : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    ∃ ll, isQCVariableList k A ll := by
  obtain ⟨ll, hll, hlen⟩ := FINSEQ_1.th19 QCVariables_nonempty hk
  exact ⟨ll, hll, hlen⟩

-- ============================================================================
-- A-closed Sets, QC-WFF(A), and Formula Constructors (Def10-Def17, Th7-Th8, QCInd)
-- ============================================================================

/-- `QC_LANG1:def 10` (`Def10`): `D is A-closed`. -/
def isAClosed (A D : TarskiSet.{u}) : Prop :=
  D ⊆ FINSEQ_1.finSeqs (ZFMISC_1.product ORDINAL1.omega (QCSymbols A)) ∧
  (∀ k P ll, ORDINAL1.isNatural k → P ∈ karyQCPredSymbols k A → isQCVariableList k A ll →
    (FINSEQ_1.singletonSeq P ^ᶠ ll) ∈ D) ∧
  FINSEQ_1.singletonSeq (TARSKI.pair num0 num0) ∈ D ∧
  (∀ p, FINSEQ_1.isFinSequenceOf (ZFMISC_1.product ORDINAL1.omega (QCSymbols A)) p → p ∈ D →
    (FINSEQ_1.singletonSeq (TARSKI.pair num1 num0) ^ᶠ p) ∈ D) ∧
  (∀ p q, FINSEQ_1.isFinSequenceOf (ZFMISC_1.product ORDINAL1.omega (QCSymbols A)) p →
    FINSEQ_1.isFinSequenceOf (ZFMISC_1.product ORDINAL1.omega (QCSymbols A)) q → p ∈ D → q ∈ D →
    ((FINSEQ_1.singletonSeq (TARSKI.pair num2 num0) ^ᶠ p) ^ᶠ q) ∈ D) ∧
  (∀ x p, x ∈ boundQCVariables A →
    FINSEQ_1.isFinSequenceOf (ZFMISC_1.product ORDINAL1.omega (QCSymbols A)) p → p ∈ D →
    ((FINSEQ_1.singletonSeq (TARSKI.pair num3 num0) ^ᶠ FINSEQ_1.singletonSeq x) ^ᶠ p) ∈ D)

private theorem pair_in_A {A n s : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hs : s ∈ QCSymbols A) :
    TARSKI.pair n s ∈ ZFMISC_1.product ORDINAL1.omega (QCSymbols A) :=
  ZFMISC_1.th87.mpr ⟨(ORDINAL1.def12 _).mp hn, hs⟩

private theorem singleton_in_finSeqs {D x : TarskiSet.{u}} (hx : x ∈ D) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq x) := by
  refine ⟨FINSEQ_1.singletonSeq_isFinSequence x, fun y hy => ?_⟩
  obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 (FINSEQ_1.singletonSeq_isFinSequence x).1.2).mp hy
  have hkN : ORDINAL1.isNatural k := (ORDINAL1.def12 k).mpr (FINSEQ_1.dom_subset_NAT (FINSEQ_1.singletonSeq_isFinSequence x) k hk)
  rw [(FINSEQ_1.def8 x).1] at hk
  have ⟨h1, h2⟩ := (FINSEQ_1.th1 hkN).mp hk
  have hk1 : k = FUNCT_3.one := XXREAL_0.th1 (XXREAL_0.real_isExtReal (nat_isReal hkN))
    (XXREAL_0.real_isExtReal (nat_isReal ZF_LANG.num1_isNat)) h2 h1
  subst hk1; rw [(FINSEQ_1.def8 x).2]; exact hx

private theorem concat_in_finSeqs {D p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D q) :
    FINSEQ_1.isFinSequenceOf D (p ^ᶠ q) := by
  refine ⟨FINSEQ_1.concat_isFinSequence hp.1 hq.1, fun y hy => ?_⟩
  rw [FINSEQ_1.th31 hp.1 hq.1] at hy
  rcases (XBOOLE_0.def3 _ _ _).mp hy with h | h
  · exact hp.2 y h
  · exact hq.2 y h

private theorem finSeqs_isAClosed {A : TarskiSet.{u}} (hA : isQCAlphabet A) :
    isAClosed A (FINSEQ_1.finSeqs (ZFMISC_1.product ORDINAL1.omega (QCSymbols A))) := by
  have h0s : num0 ∈ QCSymbols A := (th3 hA).2
  refine ⟨fun _ h => h, ?_, ?_, ?_, ?_, ?_⟩
  · intro k P ll _ hP hll
    have hPA : P ∈ ZFMISC_1.product ORDINAL1.omega (QCSymbols A) := th6 A P (mem_karyQCPredSymbols.mp hP).1
    have hllA : FINSEQ_1.isFinSequenceOf (ZFMISC_1.product ORDINAL1.omega (QCSymbols A)) ll :=
      ⟨hll.1.1, fun y hy => th4 hA y (hll.1.2 y hy)⟩
    exact (FINSEQ_1.def11 _ _).mpr (concat_in_finSeqs (singleton_in_finSeqs hPA) hllA)
  · exact (FINSEQ_1.def11 _ _).mpr (singleton_in_finSeqs (pair_in_A ZF_LANG.num0_isNat h0s))
  · intro p hp _
    exact (FINSEQ_1.def11 _ _).mpr (concat_in_finSeqs (singleton_in_finSeqs (pair_in_A ZF_LANG.num1_isNat h0s)) hp)
  · intro p q hp hq _ _
    exact (FINSEQ_1.def11 _ _).mpr (concat_in_finSeqs (concat_in_finSeqs (singleton_in_finSeqs (pair_in_A ZF_LANG.num2_isNat h0s)) hp) hq)
  · intro x p hx hp _
    have hxA : x ∈ ZFMISC_1.product ORDINAL1.omega (QCSymbols A) := th4 hA x (boundQCVariables_subset A x hx)
    exact (FINSEQ_1.def11 _ _).mpr (concat_in_finSeqs (concat_in_finSeqs (singleton_in_finSeqs (pair_in_A ZF_LANG.num3_isNat h0s)) (singleton_in_finSeqs hxA)) hp)

/-- `QC_LANG1:def 11` (`Def11`): `QC-WFF(A)` — the least `A`-closed set. -/
noncomputable def QCWFF (A : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (FINSEQ_1.finSeqs (ZFMISC_1.product ORDINAL1.omega (QCSymbols A)))
    (fun x => ∀ D, D ≠ ∅ → isAClosed A D → x ∈ D))

theorem mem_QCWFF {A x : TarskiSet.{u}} (hA : isQCAlphabet A) :
    x ∈ QCWFF A ↔ ∀ D, D ≠ ∅ → isAClosed A D → x ∈ D := by
  unfold QCWFF
  rw [Classical.choose_spec (XBOOLE_0.sch_separation (FINSEQ_1.finSeqs (ZFMISC_1.product ORDINAL1.omega (QCSymbols A)))
    (fun x => ∀ D, D ≠ ∅ → isAClosed A D → x ∈ D))]
  have hne : FINSEQ_1.finSeqs (ZFMISC_1.product ORDINAL1.omega (QCSymbols A)) ≠ ∅ :=
    fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ (finSeqs_isAClosed hA).2.2.1)
  exact ⟨And.right, fun h => ⟨h _ hne (finSeqs_isAClosed hA), h⟩⟩

theorem def11 {A : TarskiSet.{u}} (hA : isQCAlphabet A) :
    QCWFF A ≠ ∅ ∧ isAClosed A (QCWFF A) ∧ ∀ D, D ≠ ∅ → isAClosed A D → QCWFF A ⊆ D := by
  have hcl : isAClosed A (QCWFF A) := by
    refine ⟨fun x hx => ((Classical.choose_spec (XBOOLE_0.sch_separation (FINSEQ_1.finSeqs (ZFMISC_1.product ORDINAL1.omega (QCSymbols A)))
      (fun x => ∀ D, D ≠ ∅ → isAClosed A D → x ∈ D)) x).mp hx).1, ?_, ?_, ?_, ?_, ?_⟩
    · intro k P ll hk hP hll
      exact (mem_QCWFF hA).mpr fun D _ hD => hD.2.1 k P ll hk hP hll
    · exact (mem_QCWFF hA).mpr fun D _ hD => hD.2.2.1
    · intro p hp hpW
      exact (mem_QCWFF hA).mpr fun D hDne hD => hD.2.2.2.1 p hp ((mem_QCWFF hA).mp hpW D hDne hD)
    · intro p q hp hq hpW hqW
      exact (mem_QCWFF hA).mpr fun D hDne hD => hD.2.2.2.2.1 p q hp hq ((mem_QCWFF hA).mp hpW D hDne hD) ((mem_QCWFF hA).mp hqW D hDne hD)
    · intro x p hx hp hpW
      exact (mem_QCWFF hA).mpr fun D hDne hD => hD.2.2.2.2.2 x p hx hp ((mem_QCWFF hA).mp hpW D hDne hD)
  refine ⟨fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hcl.2.2.1), hcl, fun D hDne hD x hx => (mem_QCWFF hA).mp hx D hDne hD⟩

/-- `QC_LANG1:7` (unlabeled): `QC-WFF(A) is A-closed`. -/
theorem th7 {A : TarskiSet.{u}} (hA : isQCAlphabet A) : isAClosed A (QCWFF A) :=
  (def11 hA).2.1

theorem QCWFF_isFinSeq {A p : TarskiSet.{u}} (hA : isQCAlphabet A) (hp : p ∈ QCWFF A) :
    FINSEQ_1.isFinSequenceOf (ZFMISC_1.product ORDINAL1.omega (QCSymbols A)) p :=
  (FINSEQ_1.def11 _ _).mp ((th7 hA).1 p hp)

/-- `QC_LANG1:def 12` (`Def12`): atomic formula `P!l = <*P*> ^ l`. -/
noncomputable def predApp (P l : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSEQ_1.singletonSeq P ^ᶠ l

theorem def12_mem {A P l : TarskiSet.{u}} (hA : isQCAlphabet A) (hP : P ∈ QCPredSymbols A)
    (hl : FINSEQ_1.isFinSequenceOf (QCVariables A) l) (har : theArityOf P = FINSEQ_1.len l) :
    predApp P l ∈ QCWFF A :=
  (th7 hA).2.1 (FINSEQ_1.len l) P l (FINSEQ_1.len_isNatural hl.1)
    (mem_karyQCPredSymbols.mpr ⟨hP, har⟩) ⟨hl, rfl⟩

/-- `QC_LANG1:8` (`Th8`): `p!ll = <*p*> ^ ll`. -/
theorem th8 (p ll : TarskiSet.{u}) : predApp p ll = FINSEQ_1.singletonSeq p ^ᶠ ll := rfl

/-- `QC_LANG1:def 13` (`Def13`): `@p = p` viewed as a FinSequence of `[: NAT, QC-symbols(A) :]`. -/
def toFinSeq (p : TarskiSet.{u}) : TarskiSet.{u} := p

/-- `QC_LANG1:def 14` (`Def14`): `VERUM(A) = <*[0, 0]*>`. -/
noncomputable def VERUM (_A : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSEQ_1.singletonSeq (TARSKI.pair num0 num0)

theorem VERUM_mem {A : TarskiSet.{u}} (hA : isQCAlphabet A) : VERUM A ∈ QCWFF A :=
  (th7 hA).2.2.1

/-- `QC_LANG1:def 15` (`Def15`): `'not' p = <*[1, 0]*> ^ p`. -/
noncomputable def negForm (p : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSEQ_1.singletonSeq (TARSKI.pair num1 num0) ^ᶠ p

theorem negForm_mem {A p : TarskiSet.{u}} (hA : isQCAlphabet A) (hp : p ∈ QCWFF A) :
    negForm p ∈ QCWFF A :=
  (th7 hA).2.2.2.1 p (QCWFF_isFinSeq hA hp) hp

/-- `QC_LANG1:def 16` (`Def16`): `p '&' q = <*[2, 0]*> ^ p ^ q`. -/
noncomputable def conjForm (p q : TarskiSet.{u}) : TarskiSet.{u} :=
  (FINSEQ_1.singletonSeq (TARSKI.pair num2 num0) ^ᶠ p) ^ᶠ q

theorem conjForm_mem {A p q : TarskiSet.{u}} (hA : isQCAlphabet A) (hp : p ∈ QCWFF A) (hq : q ∈ QCWFF A) :
    conjForm p q ∈ QCWFF A :=
  (th7 hA).2.2.2.2.1 p q (QCWFF_isFinSeq hA hp) (QCWFF_isFinSeq hA hq) hp hq

/-- `QC_LANG1:def 17` (`Def17`): `All(x, p) = <*[3, 0]*> ^ <*x*> ^ p`. -/
noncomputable def allForm (x p : TarskiSet.{u}) : TarskiSet.{u} :=
  (FINSEQ_1.singletonSeq (TARSKI.pair num3 num0) ^ᶠ FINSEQ_1.singletonSeq x) ^ᶠ p

theorem allForm_mem {A x p : TarskiSet.{u}} (hA : isQCAlphabet A) (hx : x ∈ boundQCVariables A) (hp : p ∈ QCWFF A) :
    allForm x p ∈ QCWFF A :=
  (th7 hA).2.2.2.2.2 x p hx (QCWFF_isFinSeq hA hp) hp

/-- `QC_LANG1:sch 1` (`QCInd`): structural induction on `QC-WFF(A)`. -/
theorem sch_QCInd {A : TarskiSet.{u}} (hA : isQCAlphabet A) (P : TarskiSet.{u} → Prop)
    (hAtom : ∀ k Q ll, ORDINAL1.isNatural k → Q ∈ karyQCPredSymbols k A → isQCVariableList k A ll → P (predApp Q ll))
    (hVerum : P (VERUM A))
    (hNeg : ∀ p, p ∈ QCWFF A → P p → P (negForm p))
    (hConj : ∀ p q, p ∈ QCWFF A → q ∈ QCWFF A → P p → P q → P (conjForm p q))
    (hAll : ∀ x p, x ∈ boundQCVariables A → p ∈ QCWFF A → P p → P (allForm x p)) :
    ∀ F, F ∈ QCWFF A → P F := by
  obtain ⟨D, hD⟩ := XBOOLE_0.sch_separation (QCWFF A) P
  have hDcl : isAClosed A D := by
    refine ⟨fun x hx => (th7 hA).1 x ((hD x).mp hx).1, ?_, ?_, ?_, ?_, ?_⟩
    · intro k Q ll hk hQ hll
      exact (hD _).mpr ⟨(th7 hA).2.1 k Q ll hk hQ hll, hAtom k Q ll hk hQ hll⟩
    · exact (hD _).mpr ⟨VERUM_mem hA, hVerum⟩
    · intro p hp hpD
      have ⟨hpW, hPp⟩ := (hD p).mp hpD
      exact (hD _).mpr ⟨negForm_mem hA hpW, hNeg p hpW hPp⟩
    · intro p q hp hq hpD hqD
      have ⟨hpW, hPp⟩ := (hD p).mp hpD
      have ⟨hqW, hPq⟩ := (hD q).mp hqD
      exact (hD _).mpr ⟨conjForm_mem hA hpW hqW, hConj p q hpW hqW hPp hPq⟩
    · intro x p hx hp hpD
      have ⟨hpW, hPp⟩ := (hD p).mp hpD
      exact (hD _).mpr ⟨allForm_mem hA hx hpW, hAll x p hx hpW hPp⟩
  have hDne : D ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hDcl.2.2.1)
  have hsub := (def11 hA).2.2 D hDne hDcl
  exact fun F hF => ((hD F).mp (hsub F hF)).2

-- ============================================================================
-- Formula Classification, Prefix-Free Property, and Destructors (Def18-Def28, Th9-Th20, QCInd2)
-- ============================================================================

/-- `QC_LANG1:def 18` (`Def18`): `F is atomic`. -/
def isAtomic (A F : TarskiSet.{u}) : Prop :=
  ∃ k P ll, ORDINAL1.isNatural k ∧ P ∈ karyQCPredSymbols k A ∧ isQCVariableList k A ll ∧ F = predApp P ll

/-- `QC_LANG1:def 19` (`Def19`): `F is negative`. -/
def isNegative (A F : TarskiSet.{u}) : Prop := ∃ p, p ∈ QCWFF A ∧ F = negForm p

/-- `QC_LANG1:def 20` (`Def20`): `F is conjunctive`. -/
def isConjunctive (A F : TarskiSet.{u}) : Prop := ∃ p q, p ∈ QCWFF A ∧ q ∈ QCWFF A ∧ F = conjForm p q

/-- `QC_LANG1:def 21` (`Def21`): `F is universal`. -/
def isUniversal (A F : TarskiSet.{u}) : Prop :=
  ∃ x p, x ∈ boundQCVariables A ∧ p ∈ QCWFF A ∧ F = allForm x p

/-- `QC_LANG1:9` (`Th9`): every `F ∈ QC-WFF(A)` is `VERUM`, atomic, negative, conjunctive, or universal. -/
theorem th9 {A F : TarskiSet.{u}} (hA : isQCAlphabet A) (hF : F ∈ QCWFF A) :
    F = VERUM A ∨ isAtomic A F ∨ isNegative A F ∨ isConjunctive A F ∨ isUniversal A F :=
  sch_QCInd hA (fun G => G = VERUM A ∨ isAtomic A G ∨ isNegative A G ∨ isConjunctive A G ∨ isUniversal A G)
    (fun k Q ll hk hQ hll => Or.inr (Or.inl ⟨k, Q, ll, hk, hQ, hll, rfl⟩))
    (Or.inl rfl)
    (fun p hp _ => Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩)))
    (fun p q hp hq _ _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q, hp, hq, rfl⟩))))
    (fun x p hx hp _ => Or.inr (Or.inr (Or.inr (Or.inr ⟨x, p, hx, hp, rfl⟩))))
    F hF

private theorem concat_apply_one {a q : TarskiSet.{u}} (hq : FINSEQ_1.isFinSequence q) :
    FUNCT_1.apply (FINSEQ_1.singletonSeq a ^ᶠ q) FUNCT_3.one = a := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence a
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq a) := by
    rw [(FINSEQ_1.def8 a).1]
    exact (FINSEQ_1.th1 ZF_LANG.num1_isNat).mpr ⟨XXREAL_0.le_refl (XXREAL_0.real_isExtReal (nat_isReal ZF_LANG.num1_isNat)),
      XXREAL_0.le_refl (XXREAL_0.real_isExtReal (nat_isReal ZF_LANG.num1_isNat))⟩
  have h := FUNCT_1.th49 (FINSEQ_1.concat_isFinSequence hs hq).1.2 h1d
  rw [← FINSEQ_1.th21 hs hq] at h
  exact h.symm.trans (FINSEQ_1.def8 a).2

private theorem len_singleton_concat {a q : TarskiSet.{u}} (hq : FINSEQ_1.isFinSequence q) :
    FINSEQ_1.len (FINSEQ_1.singletonSeq a ^ᶠ q) = num1 +ᶜ FINSEQ_1.len q := by
  rw [FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence a) hq, FINSEQ_1.len_singletonSeq]

/-- `QC_LANG1:10` (`Th10`): `1 ≤ len @F`. -/
theorem th10 {A F : TarskiSet.{u}} (hA : isQCAlphabet A) (hF : F ∈ QCWFF A) :
    num1 ≤ᵉ FINSEQ_1.len F := by
  rcases th9 hA hF with rfl | ⟨k, P, ll, _, _, hll, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, q, hp, hq, rfl⟩ | ⟨x, p, _, hp, rfl⟩
  · rw [VERUM, FINSEQ_1.len_singletonSeq]; exact XXREAL_0.le_refl (XXREAL_0.real_isExtReal (nat_isReal ZF_LANG.num1_isNat))
  · rw [predApp, len_singleton_concat hll.1.1]; exact NAT_1.th11 ZF_LANG.num1_isNat (FINSEQ_1.len_isNatural hll.1.1)
  · rw [negForm, len_singleton_concat (QCWFF_isFinSeq hA hp).1]; exact NAT_1.th11 ZF_LANG.num1_isNat (FINSEQ_1.len_isNatural (QCWFF_isFinSeq hA hp).1)
  · rw [conjForm, FINSEQ_1.th22 (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _) (QCWFF_isFinSeq hA hp).1) (QCWFF_isFinSeq hA hq).1,
        len_singleton_concat (QCWFF_isFinSeq hA hp).1]
    exact XXREAL_0.th2 (XXREAL_0.real_isExtReal (nat_isReal ZF_LANG.num1_isNat))
      (XXREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural ZF_LANG.num1_isNat (FINSEQ_1.len_isNatural (QCWFF_isFinSeq hA hp).1))))
      (XXREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural (NAT_1.add_isNatural ZF_LANG.num1_isNat (FINSEQ_1.len_isNatural (QCWFF_isFinSeq hA hp).1)) (FINSEQ_1.len_isNatural (QCWFF_isFinSeq hA hq).1))))
      (NAT_1.th11 ZF_LANG.num1_isNat (FINSEQ_1.len_isNatural (QCWFF_isFinSeq hA hp).1))
      (NAT_1.th11 (NAT_1.add_isNatural ZF_LANG.num1_isNat (FINSEQ_1.len_isNatural (QCWFF_isFinSeq hA hp).1)) (FINSEQ_1.len_isNatural (QCWFF_isFinSeq hA hq).1))
  · rw [allForm, FINSEQ_1.th22 (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _)) (QCWFF_isFinSeq hA hp).1,
        len_singleton_concat (FINSEQ_1.singletonSeq_isFinSequence _), FINSEQ_1.len_singletonSeq]
    exact XXREAL_0.th2 (XXREAL_0.real_isExtReal (nat_isReal ZF_LANG.num1_isNat))
      (XXREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural ZF_LANG.num1_isNat ZF_LANG.num1_isNat)))
      (XXREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural (NAT_1.add_isNatural ZF_LANG.num1_isNat ZF_LANG.num1_isNat) (FINSEQ_1.len_isNatural (QCWFF_isFinSeq hA hp).1))))
      (NAT_1.th11 ZF_LANG.num1_isNat ZF_LANG.num1_isNat)
      (NAT_1.th11 (NAT_1.add_isNatural ZF_LANG.num1_isNat ZF_LANG.num1_isNat) (FINSEQ_1.len_isNatural (QCWFF_isFinSeq hA hp).1))

/-- `QC_LANG1:11` (`Th11`): `P ∈ k-ary_QC-pred_symbols(A) → the_arity_of P = k`. -/
theorem th11 {k A P : TarskiSet.{u}} (hP : P ∈ karyQCPredSymbols k A) : theArityOf P = k :=
  (mem_karyQCPredSymbols.mp hP).2

/-- `QC_LANG1:17` (`Th17`): `P`1 ≠ 0 ∧ P`1 ≠ 1 ∧ P`1 ≠ 2 ∧ P`1 ≠ 3`. -/
theorem th17 {k A P : TarskiSet.{u}} (hP : P ∈ karyQCPredSymbols k A) :
    XTUPLE_0.fst P ≠ num0 ∧ XTUPLE_0.fst P ≠ num1 ∧ XTUPLE_0.fst P ≠ num2 ∧ XTUPLE_0.fst P ≠ num3 := by
  obtain ⟨n, x, hn, _, h7n, rfl⟩ := mem_QCPredSymbols.mp (mem_karyQCPredSymbols.mp hP).1
  rw [pair_fst]
  have hnO : ORDINAL1.isOrdinal n := ORDINAL1.natural_isOrdinal ((ORDINAL1.def12 n).mpr hn)
  have hsub : (num7 : TarskiSet.{u}) ⊆ n := (NAT_1.th39 num7_isNat ((ORDINAL1.def12 n).mpr hn)).mp h7n
  have h7O := ORDINAL1.natural_isOrdinal num7_isNat
  have h37 : num3 ∈ num7 := ord_trans h7O num3_in_4 (ord_trans h7O num4_in_5 (ord_trans h7O num5_in_6 num6_in_7))
  have h27 : num2 ∈ num7 := ord_trans h7O num2_in_3 h37
  have h17 : num1 ∈ num7 := ord_trans h7O num1_in_2 h27
  have h07 : num0 ∈ num7 := ord_trans h7O num0_in_1 h17
  exact ⟨(ne_of_mem (hsub _ h07)).symm, (ne_of_mem (hsub _ h17)).symm,
         (ne_of_mem (hsub _ h27)).symm, (ne_of_mem (hsub _ h37)).symm⟩

/-- `QC_LANG1:18` (`Th18`): head symbol characterization for all 5 formula kinds. -/
theorem th18 {A F : TarskiSet.{u}} (hA : isQCAlphabet A) :
    XTUPLE_0.fst (FUNCT_1.apply (VERUM A) num1) = num0 ∧
    (isAtomic A F → ∃ k, ORDINAL1.isNatural k ∧ FUNCT_1.apply F num1 ∈ karyQCPredSymbols k A) ∧
    (isNegative A F → XTUPLE_0.fst (FUNCT_1.apply F num1) = num1) ∧
    (isConjunctive A F → XTUPLE_0.fst (FUNCT_1.apply F num1) = num2) ∧
    (isUniversal A F → XTUPLE_0.fst (FUNCT_1.apply F num1) = num3) := by
  refine ⟨by rw [VERUM, (FINSEQ_1.def8 _).2, pair_fst], ?_, ?_, ?_, ?_⟩
  · rintro ⟨k, P, ll, hk, hP, hll, rfl⟩
    rw [predApp, concat_apply_one hll.1.1]; exact ⟨k, hk, hP⟩
  · rintro ⟨p, hp, rfl⟩
    rw [negForm, concat_apply_one (QCWFF_isFinSeq hA hp).1, pair_fst]
  · rintro ⟨p, q, hp, hq, rfl⟩
    rw [conjForm, FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence _) (QCWFF_isFinSeq hA hp).1 (QCWFF_isFinSeq hA hq).1,
        concat_apply_one (FINSEQ_1.concat_isFinSequence (QCWFF_isFinSeq hA hp).1 (QCWFF_isFinSeq hA hq).1), pair_fst]
  · rintro ⟨x, p, _, hp, rfl⟩
    rw [allForm, FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _) (QCWFF_isFinSeq hA hp).1,
        concat_apply_one (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _) (QCWFF_isFinSeq hA hp).1), pair_fst]

/-- `QC_LANG1:19` (`Th19`): `F is atomic → (@F.1)`1 ≠ 0, 1, 2, 3`. -/
theorem th19 {A F : TarskiSet.{u}} (hA : isQCAlphabet A) (hAt : isAtomic A F) :
    XTUPLE_0.fst (FUNCT_1.apply F num1) ≠ num0 ∧ XTUPLE_0.fst (FUNCT_1.apply F num1) ≠ num1 ∧
    XTUPLE_0.fst (FUNCT_1.apply F num1) ≠ num2 ∧ XTUPLE_0.fst (FUNCT_1.apply F num1) ≠ num3 := by
  obtain ⟨k, _, hP⟩ := (th18 hA).2.1 hAt
  exact th17 hP

private theorem nums03_distinct :
    (num0 : TarskiSet.{u}) ≠ num1 ∧ (num0 : TarskiSet.{u}) ≠ num2 ∧ (num0 : TarskiSet.{u}) ≠ num3 ∧
    (num1 : TarskiSet.{u}) ≠ num2 ∧ (num1 : TarskiSet.{u}) ≠ num3 ∧ (num2 : TarskiSet.{u}) ≠ num3 := by
  have h3O : ORDINAL1.isOrdinal (num3 : TarskiSet.{u}) := ORDINAL1.natural_isOrdinal ZF_LANG.num3_isNat
  have h2O : ORDINAL1.isOrdinal (num2 : TarskiSet.{u}) := ORDINAL1.natural_isOrdinal ZF_LANG.num2_isNat
  exact ⟨ne_of_mem num0_in_1.{u}, ne_of_mem (ord_trans h2O num0_in_1.{u} num1_in_2.{u}),
         ne_of_mem (ord_trans h3O num0_in_1.{u} (ord_trans h3O num1_in_2.{u} num2_in_3.{u})),
         ne_of_mem num1_in_2.{u}, ne_of_mem (ord_trans h3O num1_in_2.{u} num2_in_3.{u}), ne_of_mem num2_in_3.{u}⟩

/-- `QC_LANG1:12` (`Th12`): converse head-symbol classification of `F ∈ QC-WFF(A)`. -/
theorem th12 {A F : TarskiSet.{u}} (hA : isQCAlphabet A) (hF : F ∈ QCWFF A) :
    (XTUPLE_0.fst (FUNCT_1.apply F num1) = num0 → F = VERUM A) ∧
    (XTUPLE_0.fst (FUNCT_1.apply F num1) = num1 → isNegative A F) ∧
    (XTUPLE_0.fst (FUNCT_1.apply F num1) = num2 → isConjunctive A F) ∧
    (XTUPLE_0.fst (FUNCT_1.apply F num1) = num3 → isUniversal A F) ∧
    ((∃ k, ORDINAL1.isNatural k ∧ FUNCT_1.apply F num1 ∈ karyQCPredSymbols k A) → isAtomic A F) := by
  have ⟨h01, h02, h03, h12, h13, h23⟩ := nums03_distinct
  have h18 := th18 hA (F := F)
  rcases th9 hA hF with rfl | hAt | hNeg | hConj | hUniv
  · refine ⟨fun _ => rfl, fun h => False.elim (h01 (h18.1.symm.trans h)),
      fun h => False.elim (h02 (h18.1.symm.trans h)), fun h => False.elim (h03 (h18.1.symm.trans h)),
      fun ⟨_, _, hP⟩ => False.elim ((th17 hP).1 h18.1)⟩
  · have ⟨hn0, hn1, hn2, hn3⟩ := th19 hA hAt
    exact ⟨fun h => False.elim (hn0 h), fun h => False.elim (hn1 h),
           fun h => False.elim (hn2 h), fun h => False.elim (hn3 h), fun _ => hAt⟩
  · have h1 := h18.2.2.1 hNeg
    exact ⟨fun h => False.elim (h01 (h.symm.trans h1)), fun _ => hNeg,
           fun h => False.elim (h12 (h1.symm.trans h)), fun h => False.elim (h13 (h1.symm.trans h)),
           fun ⟨_, _, hP⟩ => False.elim ((th17 hP).2.1 h1)⟩
  · have h2 := h18.2.2.2.1 hConj
    exact ⟨fun h => False.elim (h02 (h.symm.trans h2)), fun h => False.elim (h12 (h.symm.trans h2)),
           fun _ => hConj, fun h => False.elim (h23 (h2.symm.trans h)),
           fun ⟨_, _, hP⟩ => False.elim ((th17 hP).2.2.1 h2)⟩
  · have h3 := h18.2.2.2.2 hUniv
    exact ⟨fun h => False.elim (h03 (h.symm.trans h3)), fun h => False.elim (h13 (h.symm.trans h3)),
           fun h => False.elim (h23 (h.symm.trans h3)), fun _ => hUniv,
           fun ⟨_, _, hP⟩ => False.elim ((th17 hP).2.2.2 h3)⟩

/-- `QC_LANG1:20` (`Th20`): pairwise disjointness of the 5 formula kinds. -/
theorem th20 {A : TarskiSet.{u}} (hA : isQCAlphabet A) :
    ¬ (isAtomic A (VERUM A) ∨ isNegative A (VERUM A) ∨ isConjunctive A (VERUM A) ∨ isUniversal A (VERUM A)) ∧
    ¬ ∃ p, p ∈ QCWFF A ∧
      ((isAtomic A p ∧ isNegative A p) ∨ (isAtomic A p ∧ isConjunctive A p) ∨ (isAtomic A p ∧ isUniversal A p) ∨
       (isNegative A p ∧ isConjunctive A p) ∨ (isNegative A p ∧ isUniversal A p) ∨ (isConjunctive A p ∧ isUniversal A p)) := by
  have ⟨h01, h02, h03, h12, h13, h23⟩ := nums03_distinct
  constructor
  · rintro (h | h | h | h)
    · exact (th19 hA h).1 (th18 hA (F := VERUM A)).1
    · exact h01 ((th18 hA (F := VERUM A)).1.symm.trans ((th18 hA).2.2.1 h))
    · exact h02 ((th18 hA (F := VERUM A)).1.symm.trans ((th18 hA).2.2.2.1 h))
    · exact h03 ((th18 hA (F := VERUM A)).1.symm.trans ((th18 hA).2.2.2.2 h))
  · rintro ⟨p, _, (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · exact (th19 hA h1).2.1 ((th18 hA).2.2.1 h2)
    · exact (th19 hA h1).2.2.1 ((th18 hA).2.2.2.1 h2)
    · exact (th19 hA h1).2.2.2 ((th18 hA).2.2.2.2 h2)
    · exact h12 (((th18 hA).2.2.1 h1).symm.trans ((th18 hA).2.2.2.1 h2))
    · exact h13 (((th18 hA).2.2.1 h1).symm.trans ((th18 hA).2.2.2.2 h2))
    · exact h23 (((th18 hA).2.2.2.1 h1).symm.trans ((th18 hA).2.2.2.2 h2))

private theorem nat_lt_of_add_pos {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hb1 : num1 ≤ᵉ b) :
    a <ᵉ (a +ᶜ b) := by
  refine ⟨NAT_1.th11 ha hb, fun heq => ?_⟩
  have hb0 : b = num0 := by
    have h1 : a +ᶜ b = a +ᶜ num0 := by rw [← heq, XCMPLX_0.add_real (nat_isReal ha) (nat_isReal ZF_LANG.num0_isNat), ARYTM_0.th11 (nat_isReal ha) (nat_isReal ZF_LANG.num0_isNat) rfl]
    rw [XCMPLX_0.add_comm (nat_isComplex ha) (nat_isComplex hb), XCMPLX_0.add_comm (nat_isComplex ha) (nat_isComplex ZF_LANG.num0_isNat)] at h1
    exact XCMPLX_1.th2 (nat_isComplex hb) (nat_isComplex ZF_LANG.num0_isNat) (nat_isComplex ha) h1
  rw [hb0] at hb1
  exact (XBOOLE_0.empty_iff num0).mp ((NAT_1.th39 ZF_LANG.num1_isNat ZF_LANG.num0_isNat).mp hb1 num0 num0_in_1)


private theorem finseq_concat_prefix {p1 q1 p2 q2 : TarskiSet.{u}}
    (hp1 : FINSEQ_1.isFinSequence p1) (hq1 : FINSEQ_1.isFinSequence q1)
    (hp2 : FINSEQ_1.isFinSequence p2) (hq2 : FINSEQ_1.isFinSequence q2)
    (heq : p1 ^ᶠ q1 = p2 ^ᶠ q2) :
    (∃ r, FINSEQ_1.isFinSequence r ∧ p1 ^ᶠ r = p2) ∨ (∃ r, FINSEQ_1.isFinSequence r ∧ p2 ^ᶠ r = p1) := by
  have hl1 := FINSEQ_1.len_isNatural hp1; have hl2 := FINSEQ_1.len_isNatural hp2
  have hle_or : FINSEQ_1.len p1 ≤ᵉ FINSEQ_1.len p2 ∨ FINSEQ_1.len p2 ≤ᵉ FINSEQ_1.len p1 :=
    XXREAL_0.le_connected (XXREAL_0.real_isExtReal (nat_isReal hl1)) (XXREAL_0.real_isExtReal (nat_isReal hl2))
  have mk_suffix : ∀ (a b c d : TarskiSet.{u}),
      FINSEQ_1.isFinSequence a → FINSEQ_1.isFinSequence b → FINSEQ_1.isFinSequence c → FINSEQ_1.isFinSequence d →
      a ^ᶠ b = c ^ᶠ d → FINSEQ_1.len a ≤ᵉ FINSEQ_1.len c →
      ∃ r, FINSEQ_1.isFinSequence r ∧ a ^ᶠ r = c := by
    intro a b c d ha hb hc hd hab hle
    have hla := FINSEQ_1.len_isNatural ha; have hlc := FINSEQ_1.len_isNatural hc
    obtain ⟨m, hm, hlen_c⟩ := NAT_1.th10 hla hlc hle
    obtain ⟨r, hrfun, hrdom, hrapp⟩ := FUNCT_1.sch_Lambda (FINSEQ_1.Seg m)
      (fun k => FUNCT_1.apply c (FINSEQ_1.len a +ᶜ k))
    have hrfs : FINSEQ_1.isFinSequence r := ⟨hrfun, m, hm, hrdom⟩
    have hrlen : FINSEQ_1.len r = m := FINSEQ_1.th6 (FINSEQ_1.len_isNatural hrfs) hm ((FINSEQ_1.def3 hrfs).trans hrdom)
    have hlen_ar : FINSEQ_1.len (a ^ᶠ r) = FINSEQ_1.len c := by
      rw [FINSEQ_1.th22 ha hrfs, hrlen, ← hlen_c]
    refine ⟨r, hrfs, FINSEQ_1.th14 (FINSEQ_1.concat_isFinSequence ha hrfs) hc hlen_ar fun k hk h1 h2 => ?_⟩
    have h2c : k ≤ᵉ FINSEQ_1.len c := hlen_ar ▸ h2
    have hkd_c : k ∈ RELAT_1.dom c := by rw [← FINSEQ_1.def3 hc]; exact (FINSEQ_1.th1 hk).mpr ⟨h1, h2c⟩
    by_cases hka : k ≤ᵉ FINSEQ_1.len a
    · have hkda : k ∈ RELAT_1.dom a := by rw [← FINSEQ_1.def3 ha]; exact (FINSEQ_1.th1 hk).mpr ⟨h1, hka⟩
      rw [(FINSEQ_1.def7 ha hrfs).2.1 k hkda]
      have h1' := (FINSEQ_1.def7 ha hb).2.1 k hkda
      have h2' := (FINSEQ_1.def7 hc hd).2.1 k hkd_c
      rw [← h1', hab, h2']
    · have hgt : FINSEQ_1.len a <ᵉ k :=
        ⟨(XXREAL_0.le_connected (XXREAL_0.real_isExtReal (nat_isReal hla)) (XXREAL_0.real_isExtReal (nat_isReal hk))).resolve_right hka,
         fun heq_ak => hka (heq_ak ▸ XXREAL_0.le_refl (XXREAL_0.real_isExtReal (nat_isReal hla)))⟩
      rw [FINSEQ_1.th24 ha hrfs hk hgt h2]
      obtain ⟨j, hj, hkj⟩ := NAT_1.th10 hla hk hgt.1
      have hsub_eq : k -ᶜ FINSEQ_1.len a = j := by
        rw [hkj, XCMPLX_0.add_comm (nat_isComplex hla) (nat_isComplex hj)]
        exact (XCMPLX_1.th26 (nat_isComplex hj) (nat_isComplex hla)).symm
      have hsub_seg : (k -ᶜ FINSEQ_1.len a) ∈ FINSEQ_1.Seg m := by
        rw [hsub_eq]; apply (FINSEQ_1.th1 hj).mpr; constructor
        · exact Classical.byContradiction fun hj0 => by
            rcases NAT_1.th6 hj with rfl | ⟨j', hj', hj1⟩
            · rw [XCMPLX_0.add_real (nat_isReal hla) (nat_isReal ZF_LANG.num0_isNat),
                  ARYTM_0.th11 (nat_isReal hla) (nat_isReal ZF_LANG.num0_isNat) rfl] at hkj
              exact hka (hkj ▸ XXREAL_0.le_refl (XXREAL_0.real_isExtReal (nat_isReal hk)))
            · exact hj0 (hj1 ▸ (XCMPLX_0.add_comm (nat_isComplex hj') (nat_isComplex ZF_LANG.num1_isNat) ▸
                NAT_1.th11 ZF_LANG.num1_isNat hj'))
        · have hle' : j +ᶜ FINSEQ_1.len a ≤ᵉ m +ᶜ FINSEQ_1.len a := by
            rw [XCMPLX_0.add_comm (nat_isComplex hj) (nat_isComplex hla),
                XCMPLX_0.add_comm (nat_isComplex hm) (nat_isComplex hla), ← hkj, ← hlen_c]
            exact h2c
          exact (XREAL_1.th6 (nat_isReal hj) (nat_isReal hm) (nat_isReal hla)).mpr hle'
      rw [hrapp _ hsub_seg, hsub_eq, ← hkj]
  rcases hle_or with hle | hle
  · exact Or.inl (mk_suffix p1 q1 p2 q2 hp1 hq1 hp2 hq2 heq hle)
  · exact Or.inr (mk_suffix p2 q2 p1 q1 hp2 hq2 hp1 hq1 heq.symm hle)

/-- `QC_LANG1:13` (`Th13`): prefix-free property of Polish notation: `@F = @G ^ s → @F = @G`. -/
theorem th13 {A F G s : TarskiSet.{u}} (hA : isQCAlphabet A)
    (hF : F ∈ QCWFF A) (hG : G ∈ QCWFF A) (hs : FINSEQ_1.isFinSequence s) (heq : F = G ^ᶠ s) :
    F = G := by
  -- Strong induction on len G
  suffices hmain : ∀ n, ORDINAL1.isNatural n →
      ∀ G F s, G ∈ QCWFF A → F ∈ QCWFF A → FINSEQ_1.isFinSequence s → FINSEQ_1.len G = n → F = G ^ᶠ s → F = G by
    exact hmain (FINSEQ_1.len G) (FINSEQ_1.len_isNatural (QCWFF_isFinSeq hA hG).1) G F s hG hF hs rfl heq
  refine NAT_1.sch_CompInd (fun n => ∀ G F s, G ∈ QCWFF A → F ∈ QCWFF A → FINSEQ_1.isFinSequence s →
      FINSEQ_1.len G = n → F = G ^ᶠ s → F = G) fun n hn hIH G F s hG hF hs hlenG heq => ?_
  have hGfs := (QCWFF_isFinSeq hA hG).1
  have hFfs := (QCWFF_isFinSeq hA hF).1
  have hhead : FUNCT_1.apply F num1 = FUNCT_1.apply G num1 := by
    have h1G : num1 ∈ RELAT_1.dom G := by
      rw [← FINSEQ_1.def3 hGfs]
      exact (FINSEQ_1.th1 ZF_LANG.num1_isNat).mpr ⟨XXREAL_0.le_refl (XXREAL_0.real_isExtReal (nat_isReal ZF_LANG.num1_isNat)), th10 hA hG⟩
    have h := FUNCT_1.th49 (FINSEQ_1.concat_isFinSequence hGfs hs).1.2 h1G
    rw [← FINSEQ_1.th21 hGfs hs, ← heq] at h
    exact h.symm
  rcases th9 hA hG with rfl | ⟨k, P, ll, hk, hP, hll, rfl⟩ | ⟨G1, hG1, rfl⟩ | ⟨G1, G2, hG1, hG2, rfl⟩ | ⟨x, G1, hx, hG1, rfl⟩
  · -- G = VERUM A
    have hF0 : XTUPLE_0.fst (FUNCT_1.apply F num1) = num0 := by rw [hhead]; exact (@th18 A F hA).1
    exact (th12 hA hF).1 hF0
  · -- G = P!ll
    have hFAt : isAtomic A F := (th12 hA hF).2.2.2.2 ⟨k, hk, by rw [hhead, predApp, concat_apply_one hll.1.1]; exact hP⟩
    obtain ⟨k', P', ll', hk', hP', hll', rfl⟩ := hFAt
    have hPP' : P' = P := by
      rw [predApp, predApp, concat_apply_one hll'.1.1, concat_apply_one hll.1.1] at hhead; exact hhead
    have hPP's : P = P' := hPP'.symm; subst hPP's
    have hkk' : k' = k := (th11 hP').symm.trans (th11 hP)
    have hkk's : k = k' := hkk'.symm; subst hkk's
    have hlen_eq : FINSEQ_1.len (predApp P ll') = FINSEQ_1.len (predApp P ll) := by
      rw [predApp, predApp, len_singleton_concat hll'.1.1, len_singleton_concat hll.1.1, hll'.2, hll.2]
    rw [heq, FINSEQ_1.th22 hGfs hs] at hlen_eq
    have hs0 : FINSEQ_1.len s = num0 := by
      have h1 : FINSEQ_1.len (predApp P ll) +ᶜ FINSEQ_1.len s = FINSEQ_1.len (predApp P ll) +ᶜ num0 := by
        rw [hlen_eq, XCMPLX_0.add_real (nat_isReal (FINSEQ_1.len_isNatural hGfs)) (nat_isReal ZF_LANG.num0_isNat),
            ARYTM_0.th11 (nat_isReal (FINSEQ_1.len_isNatural hGfs)) (nat_isReal ZF_LANG.num0_isNat) rfl]
      rw [XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hGfs)) (nat_isComplex (FINSEQ_1.len_isNatural hs)),
          XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hGfs)) (nat_isComplex ZF_LANG.num0_isNat)] at h1
      exact XCMPLX_1.th2 (nat_isComplex (FINSEQ_1.len_isNatural hs)) (nat_isComplex ZF_LANG.num0_isNat)
        (nat_isComplex (FINSEQ_1.len_isNatural hGfs)) h1
    have hse : s = ∅ := Classical.byContradiction fun hne => by
      have h1le := (FINSEQ_1.th20 hs).mp hne
      rw [hs0] at h1le
      exact nums03_distinct.{u}.1 (XXREAL_0.th1
        (XXREAL_0.real_isExtReal (nat_isReal ZF_LANG.num0_isNat))
        (XXREAL_0.real_isExtReal (nat_isReal ZF_LANG.num1_isNat))
        (NAT_1.th2 ZF_LANG.num1_isNat) h1le)
    rw [heq, hse, (FINSEQ_1.th34 hGfs).1]
  · -- G = negForm G1
    have hFNeg : isNegative A F := (th12 hA hF).2.1 (by rw [hhead]; exact (th18 hA).2.2.1 ⟨G1, hG1, rfl⟩)
    obtain ⟨F1, hF1, rfl⟩ := hFNeg
    have h1 : F1 = G1 ^ᶠ s := by
      rw [negForm, negForm, FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence _) (QCWFF_isFinSeq hA hG1).1 hs] at heq
      exact FINSEQ_1.th33 (QCWFF_isFinSeq hA hF1).1 (FINSEQ_1.concat_isFinSequence (QCWFF_isFinSeq hA hG1).1 hs)
        (FINSEQ_1.singletonSeq_isFinSequence _) (Or.inr heq)
    have hlt : FINSEQ_1.len G1 <ᵉ n := by
      rw [← hlenG, negForm, len_singleton_concat (QCWFF_isFinSeq hA hG1).1,
          XCMPLX_0.add_comm (nat_isComplex ZF_LANG.num1_isNat) (nat_isComplex (FINSEQ_1.len_isNatural (QCWFF_isFinSeq hA hG1).1))]
      exact nat_lt_of_add_pos (FINSEQ_1.len_isNatural (QCWFF_isFinSeq hA hG1).1) ZF_LANG.num1_isNat
        (XXREAL_0.le_refl (XXREAL_0.real_isExtReal (nat_isReal ZF_LANG.num1_isNat)))
    rw [hIH (FINSEQ_1.len G1) (FINSEQ_1.len_isNatural (QCWFF_isFinSeq hA hG1).1) hlt G1 F1 s hG1 hF1 hs rfl h1]
  · -- G = conjForm G1 G2
    have hFConj : isConjunctive A F := (th12 hA hF).2.2.1 (by rw [hhead]; exact (th18 hA).2.2.2.1 ⟨G1, G2, hG1, hG2, rfl⟩)
    obtain ⟨F1, F2, hF1, hF2, rfl⟩ := hFConj
    have hG1fs := (QCWFF_isFinSeq hA hG1).1; have hG2fs := (QCWFF_isFinSeq hA hG2).1
    have hF1fs := (QCWFF_isFinSeq hA hF1).1; have hF2fs := (QCWFF_isFinSeq hA hF2).1
    have hconcat : F1 ^ᶠ F2 = G1 ^ᶠ (G2 ^ᶠ s) := by
      rw [conjForm, conjForm, FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence _) hF1fs hF2fs,
          FINSEQ_1.th32 (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _) hG1fs) hG2fs hs,
          FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence _) hG1fs (FINSEQ_1.concat_isFinSequence hG2fs hs)] at heq
      exact FINSEQ_1.th33 (FINSEQ_1.concat_isFinSequence hF1fs hF2fs)
        (FINSEQ_1.concat_isFinSequence hG1fs (FINSEQ_1.concat_isFinSequence hG2fs hs))
        (FINSEQ_1.singletonSeq_isFinSequence _) (Or.inr heq)
    have hG1_lt : FINSEQ_1.len G1 <ᵉ n := by
      rw [← hlenG, conjForm, FINSEQ_1.th22 (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _) hG1fs) hG2fs,
          len_singleton_concat hG1fs, XCMPLX_0.add_comm (nat_isComplex ZF_LANG.num1_isNat) (nat_isComplex (FINSEQ_1.len_isNatural hG1fs)),
          (XCMPLX_1.th1 (nat_isComplex (FINSEQ_1.len_isNatural hG1fs)) (nat_isComplex ZF_LANG.num1_isNat) (nat_isComplex (FINSEQ_1.len_isNatural hG2fs))).symm]
      exact nat_lt_of_add_pos (FINSEQ_1.len_isNatural hG1fs)
        (NAT_1.add_isNatural ZF_LANG.num1_isNat (FINSEQ_1.len_isNatural hG2fs))
        (NAT_1.th11 ZF_LANG.num1_isNat (FINSEQ_1.len_isNatural hG2fs))
    have hG2_lt : FINSEQ_1.len G2 <ᵉ n := by
      rw [← hlenG, conjForm, FINSEQ_1.th22 (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _) hG1fs) hG2fs,
          len_singleton_concat hG1fs,
          XCMPLX_0.add_comm (nat_isComplex (NAT_1.add_isNatural ZF_LANG.num1_isNat (FINSEQ_1.len_isNatural hG1fs))) (nat_isComplex (FINSEQ_1.len_isNatural hG2fs))]
      exact nat_lt_of_add_pos (FINSEQ_1.len_isNatural hG2fs)
        (NAT_1.add_isNatural ZF_LANG.num1_isNat (FINSEQ_1.len_isNatural hG1fs))
        (NAT_1.th11 ZF_LANG.num1_isNat (FINSEQ_1.len_isNatural hG1fs))
    have hF1G1 : F1 = G1 := by
      rcases finseq_concat_prefix hF1fs hF2fs hG1fs (FINSEQ_1.concat_isFinSequence hG2fs hs) hconcat with ⟨t, ht, hEq⟩ | ⟨t, ht, hEq⟩
      · have hF1_le_G1 : FINSEQ_1.len F1 ≤ᵉ FINSEQ_1.len G1 := by
          rw [← hEq, FINSEQ_1.th22 hF1fs ht]; exact NAT_1.th11 (FINSEQ_1.len_isNatural hF1fs) (FINSEQ_1.len_isNatural ht)
        have hF1_lt : FINSEQ_1.len F1 <ᵉ n :=
          ⟨XXREAL_0.th2 (XXREAL_0.real_isExtReal (nat_isReal (FINSEQ_1.len_isNatural hF1fs)))
            (XXREAL_0.real_isExtReal (nat_isReal (FINSEQ_1.len_isNatural hG1fs)))
            (XXREAL_0.real_isExtReal (nat_isReal hn)) hF1_le_G1 hG1_lt.1,
           fun heq_n => hG1_lt.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal (nat_isReal (FINSEQ_1.len_isNatural hG1fs)))
            (XXREAL_0.real_isExtReal (nat_isReal hn)) hG1_lt.1 (heq_n ▸ hF1_le_G1))⟩
        exact (hIH (FINSEQ_1.len F1) (FINSEQ_1.len_isNatural hF1fs) hF1_lt F1 G1 t hF1 hG1 ht rfl hEq.symm).symm
      · exact hIH (FINSEQ_1.len G1) (FINSEQ_1.len_isNatural hG1fs) hG1_lt G1 F1 t hG1 hF1 ht rfl hEq.symm
    subst hF1G1
    have h2 : F2 = G2 ^ᶠ s := FINSEQ_1.th33 hF2fs (FINSEQ_1.concat_isFinSequence hG2fs hs) hF1fs (Or.inr hconcat)
    rw [hIH (FINSEQ_1.len G2) (FINSEQ_1.len_isNatural hG2fs) hG2_lt G2 F2 s hG2 hF2 hs rfl h2]
  · -- G = allForm x G1
    have hFUniv : isUniversal A F := (th12 hA hF).2.2.2.1 (by rw [hhead]; exact (th18 hA).2.2.2.2 ⟨x, G1, hx, hG1, rfl⟩)
    obtain ⟨y, F1, hy, hF1, rfl⟩ := hFUniv
    have hG1fs := (QCWFF_isFinSeq hA hG1).1; have hF1fs := (QCWFF_isFinSeq hA hF1).1
    have htail : FINSEQ_1.singletonSeq y ^ᶠ F1 = FINSEQ_1.singletonSeq x ^ᶠ (G1 ^ᶠ s) := by
      rw [allForm, allForm, FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _) hF1fs,
          FINSEQ_1.th32 (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _)) hG1fs hs,
          FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.concat_isFinSequence hG1fs hs)] at heq
      exact FINSEQ_1.th33 (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _) hF1fs)
        (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.concat_isFinSequence hG1fs hs))
        (FINSEQ_1.singletonSeq_isFinSequence _) (Or.inr heq)
    have hxy : y = x := by
      have h := congrArg (fun q => FUNCT_1.apply q FUNCT_3.one) htail
      rw [concat_apply_one hF1fs, concat_apply_one (FINSEQ_1.concat_isFinSequence hG1fs hs)] at h
      exact h
    subst hxy
    have h1 : F1 = G1 ^ᶠ s := FINSEQ_1.th33 hF1fs (FINSEQ_1.concat_isFinSequence hG1fs hs) (FINSEQ_1.singletonSeq_isFinSequence _) (Or.inr htail)
    have hlt : FINSEQ_1.len G1 <ᵉ n := by
      rw [← hlenG, allForm, FINSEQ_1.th22 (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _)) hG1fs,
          len_singleton_concat (FINSEQ_1.singletonSeq_isFinSequence _), FINSEQ_1.len_singletonSeq,
          XCMPLX_0.add_comm (nat_isComplex (NAT_1.add_isNatural ZF_LANG.num1_isNat ZF_LANG.num1_isNat)) (nat_isComplex (FINSEQ_1.len_isNatural hG1fs))]
      exact nat_lt_of_add_pos (FINSEQ_1.len_isNatural hG1fs) (NAT_1.add_isNatural ZF_LANG.num1_isNat ZF_LANG.num1_isNat)
        (NAT_1.th11 ZF_LANG.num1_isNat ZF_LANG.num1_isNat)
    rw [hIH (FINSEQ_1.len G1) (FINSEQ_1.len_isNatural hG1fs) hlt G1 F1 s hG1 hF1 hs rfl h1]

-- Destructors (Def22-Def28)

/-- `QC_LANG1:def 22` (`Def22`): `the_pred_symbol_of F` for atomic `F`. -/
noncomputable def thePredSymbolOf (F : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply F FUNCT_3.one

theorem def22 {A F : TarskiSet.{u}} (hAt : isAtomic A F) :
    ∃ k ll P, ORDINAL1.isNatural k ∧ P ∈ karyQCPredSymbols k A ∧ isQCVariableList k A ll ∧
      thePredSymbolOf F = P ∧ F = predApp P ll := by
  obtain ⟨k, P, ll, hk, hP, hll, rfl⟩ := hAt
  exact ⟨k, ll, P, hk, hP, hll, concat_apply_one hll.1.1, rfl⟩

/-- `QC_LANG1:def 23` (`Def23`): `the_arguments_of F` for atomic `F`. -/
noncomputable def theArgumentsOf (A F : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : isAtomic A F then Classical.choose (Classical.choose_spec (Classical.choose_spec h)) else ∅

theorem def23 {A F : TarskiSet.{u}} (hAt : isAtomic A F) :
    ∃ k P ll, ORDINAL1.isNatural k ∧ P ∈ karyQCPredSymbols k A ∧ isQCVariableList k A ll ∧
      theArgumentsOf A F = ll ∧ F = predApp P ll := by
  classical
  unfold theArgumentsOf; rw [dite_eq_left hAt]
  let k := Classical.choose hAt
  let P := Classical.choose (Classical.choose_spec hAt)
  let ll := Classical.choose (Classical.choose_spec (Classical.choose_spec hAt))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hAt))
  exact ⟨k, P, ll, hspec.1, hspec.2.1, hspec.2.2.1, rfl, hspec.2.2.2⟩

theorem def23_uniq {A k P ll : TarskiSet.{u}} (hk : ORDINAL1.isNatural k)
    (hP : P ∈ karyQCPredSymbols k A) (hll : isQCVariableList k A ll) :
    theArgumentsOf A (predApp P ll) = ll := by
  obtain ⟨k', P', ll', _, _, hll', heq, hF⟩ := def23 ⟨k, P, ll, hk, hP, hll, rfl⟩
  rw [heq]
  have hPP' : P = P' := by
    have h := congrArg (fun q => FUNCT_1.apply q FUNCT_3.one) hF
    rw [predApp, predApp, concat_apply_one hll.1.1, concat_apply_one hll'.1.1] at h; exact h
  subst hPP'
  exact (FINSEQ_1.th33 hll.1.1 hll'.1.1 (FINSEQ_1.singletonSeq_isFinSequence P) (Or.inr hF)).symm

/-- `QC_LANG1:def 24` (`Def24`): `the_argument_of F` for negative `F`. -/
noncomputable def theArgumentOf (A F : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : isNegative A F then Classical.choose h else ∅

theorem def24 {A F : TarskiSet.{u}} (hNeg : isNegative A F) :
    theArgumentOf A F ∈ QCWFF A ∧ F = negForm (theArgumentOf A F) := by
  classical
  unfold theArgumentOf; rw [dite_eq_left hNeg]
  exact Classical.choose_spec hNeg

theorem def24_uniq {A p : TarskiSet.{u}} (hA : isQCAlphabet A) (hp : p ∈ QCWFF A) :
    theArgumentOf A (negForm p) = p := by
  have ⟨hW, hEq⟩ := def24 ⟨p, hp, rfl⟩
  exact (FINSEQ_1.th33 (QCWFF_isFinSeq hA hp).1 (QCWFF_isFinSeq hA hW).1
    (FINSEQ_1.singletonSeq_isFinSequence _) (Or.inr hEq)).symm

/-- `QC_LANG1:def 25` (`Def25`): `the_left_argument_of F` for conjunctive `F`. -/
noncomputable def theLeftArgumentOf (A F : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : isConjunctive A F then Classical.choose h else ∅

/-- `QC_LANG1:def 26` (`Def26`): `the_right_argument_of F` for conjunctive `F`. -/
noncomputable def theRightArgumentOf (A F : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : isConjunctive A F then Classical.choose (Classical.choose_spec h) else ∅

theorem def25_26 {A F : TarskiSet.{u}} (hConj : isConjunctive A F) :
    theLeftArgumentOf A F ∈ QCWFF A ∧ theRightArgumentOf A F ∈ QCWFF A ∧
    F = conjForm (theLeftArgumentOf A F) (theRightArgumentOf A F) := by
  classical
  unfold theLeftArgumentOf theRightArgumentOf; rw [dite_eq_left hConj, dite_eq_left hConj]
  exact Classical.choose_spec (Classical.choose_spec hConj)

theorem conjForm_inj {A p1 q1 p2 q2 : TarskiSet.{u}} (hA : isQCAlphabet A)
    (hp1 : p1 ∈ QCWFF A) (hq1 : q1 ∈ QCWFF A) (hp2 : p2 ∈ QCWFF A) (hq2 : q2 ∈ QCWFF A)
    (heq : conjForm p1 q1 = conjForm p2 q2) : p1 = p2 ∧ q1 = q2 := by
  have hp1f := (QCWFF_isFinSeq hA hp1).1; have hq1f := (QCWFF_isFinSeq hA hq1).1
  have hp2f := (QCWFF_isFinSeq hA hp2).1; have hq2f := (QCWFF_isFinSeq hA hq2).1
  rw [conjForm, conjForm, FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence _) hp1f hq1f,
      FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence _) hp2f hq2f] at heq
  have hc := FINSEQ_1.th33 (FINSEQ_1.concat_isFinSequence hp1f hq1f)
    (FINSEQ_1.concat_isFinSequence hp2f hq2f) (FINSEQ_1.singletonSeq_isFinSequence _) (Or.inr heq)
  have hp : p1 = p2 := by
    rcases finseq_concat_prefix hp1f hq1f hp2f hq2f hc with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
    · exact (th13 hA hp2 hp1 ht h.symm).symm
    · exact th13 hA hp1 hp2 ht h.symm
  subst hp
  exact ⟨rfl, FINSEQ_1.th33 hq1f hq2f hp1f (Or.inr hc)⟩

theorem def25_26_uniq {A p q : TarskiSet.{u}} (hA : isQCAlphabet A) (hp : p ∈ QCWFF A) (hq : q ∈ QCWFF A) :
    theLeftArgumentOf A (conjForm p q) = p ∧ theRightArgumentOf A (conjForm p q) = q := by
  have ⟨hlW, hrW, hEq⟩ := def25_26 ⟨p, q, hp, hq, rfl⟩
  have ⟨h1, h2⟩ := conjForm_inj hA hp hq hlW hrW hEq
  exact ⟨h1.symm, h2.symm⟩

/-- `QC_LANG1:def 27` (`Def27`): `bound_in F` for universal `F`. -/
noncomputable def boundIn (A F : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : isUniversal A F then Classical.choose h else ∅

/-- `QC_LANG1:def 28` (`Def28`): `the_scope_of F` for universal `F`. -/
noncomputable def theScopeOf (A F : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : isUniversal A F then Classical.choose (Classical.choose_spec h) else ∅

theorem def27_28 {A F : TarskiSet.{u}} (hUniv : isUniversal A F) :
    boundIn A F ∈ boundQCVariables A ∧ theScopeOf A F ∈ QCWFF A ∧
    F = allForm (boundIn A F) (theScopeOf A F) := by
  classical
  unfold boundIn theScopeOf; rw [dite_eq_left hUniv, dite_eq_left hUniv]
  exact Classical.choose_spec (Classical.choose_spec hUniv)

theorem allForm_inj {A x1 p1 x2 p2 : TarskiSet.{u}} (hA : isQCAlphabet A)
    (hp1 : p1 ∈ QCWFF A) (hp2 : p2 ∈ QCWFF A) (heq : allForm x1 p1 = allForm x2 p2) :
    x1 = x2 ∧ p1 = p2 := by
  have hp1f := (QCWFF_isFinSeq hA hp1).1; have hp2f := (QCWFF_isFinSeq hA hp2).1
  rw [allForm, allForm, FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _) hp1f,
      FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _) hp2f] at heq
  have hc := FINSEQ_1.th33 (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _) hp1f)
    (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _) hp2f)
    (FINSEQ_1.singletonSeq_isFinSequence _) (Or.inr heq)
  have hx : x1 = x2 := by
    have h := congrArg (fun q => FUNCT_1.apply q FUNCT_3.one) hc
    rw [concat_apply_one hp1f, concat_apply_one hp2f] at h; exact h
  subst hx
  exact ⟨rfl, FINSEQ_1.th33 hp1f hp2f (FINSEQ_1.singletonSeq_isFinSequence _) (Or.inr hc)⟩

theorem def27_28_uniq {A x p : TarskiSet.{u}} (hA : isQCAlphabet A) (hx : x ∈ boundQCVariables A) (hp : p ∈ QCWFF A) :
    boundIn A (allForm x p) = x ∧ theScopeOf A (allForm x p) = p := by
  have ⟨_, hpW, hEq⟩ := def27_28 ⟨x, p, hx, hp, rfl⟩
  have ⟨h1, h2⟩ := allForm_inj hA hp hpW hEq
  exact ⟨h1.symm, h2.symm⟩

/-- `QC_LANG1:14` (`Th14`): `p is negative → len @the_argument_of p < len @p`. -/
theorem th14 {A p : TarskiSet.{u}} (hA : isQCAlphabet A) (hNeg : isNegative A p) :
    FINSEQ_1.len (theArgumentOf A p) <ᵉ FINSEQ_1.len p := by
  have ⟨hW, hEq⟩ := def24 hNeg
  have hlen : FINSEQ_1.len p = FINSEQ_1.len (theArgumentOf A p) +ᶜ num1 := by
    have h := congrArg FINSEQ_1.len hEq
    rw [negForm, len_singleton_concat (QCWFF_isFinSeq hA hW).1,
        XCMPLX_0.add_comm (nat_isComplex ZF_LANG.num1_isNat) (nat_isComplex (FINSEQ_1.len_isNatural (QCWFF_isFinSeq hA hW).1))] at h
    exact h
  rw [hlen]
  exact nat_lt_of_add_pos (FINSEQ_1.len_isNatural (QCWFF_isFinSeq hA hW).1) ZF_LANG.num1_isNat
    (XXREAL_0.le_refl (XXREAL_0.real_isExtReal (nat_isReal ZF_LANG.num1_isNat)))

/-- `QC_LANG1:15` (`Th15`): `p is conjunctive → len @left < len @p ∧ len @right < len @p`. -/
theorem th15 {A p : TarskiSet.{u}} (hA : isQCAlphabet A) (hConj : isConjunctive A p) :
    FINSEQ_1.len (theLeftArgumentOf A p) <ᵉ FINSEQ_1.len p ∧
    FINSEQ_1.len (theRightArgumentOf A p) <ᵉ FINSEQ_1.len p := by
  have ⟨hlW, hrW, hEq⟩ := def25_26 hConj
  have hlf := (QCWFF_isFinSeq hA hlW).1; have hrf := (QCWFF_isFinSeq hA hrW).1
  have hlN := FINSEQ_1.len_isNatural hlf; have hrN := FINSEQ_1.len_isNatural hrf
  have hlen1 : FINSEQ_1.len p = FINSEQ_1.len (theLeftArgumentOf A p) +ᶜ (num1 +ᶜ FINSEQ_1.len (theRightArgumentOf A p)) := by
    have h := congrArg FINSEQ_1.len hEq
    rw [conjForm, FINSEQ_1.th22 (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _) hlf) hrf,
        len_singleton_concat hlf, XCMPLX_0.add_comm (nat_isComplex ZF_LANG.num1_isNat) (nat_isComplex hlN),
        ← XCMPLX_1.th1 (nat_isComplex hlN) (nat_isComplex ZF_LANG.num1_isNat) (nat_isComplex hrN)] at h
    exact h
  have hlen2 : FINSEQ_1.len p = FINSEQ_1.len (theRightArgumentOf A p) +ᶜ (num1 +ᶜ FINSEQ_1.len (theLeftArgumentOf A p)) := by
    have h := congrArg FINSEQ_1.len hEq
    rw [conjForm, FINSEQ_1.th22 (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _) hlf) hrf,
        len_singleton_concat hlf,
        XCMPLX_0.add_comm (nat_isComplex (NAT_1.add_isNatural ZF_LANG.num1_isNat hlN)) (nat_isComplex hrN)] at h
    exact h
  exact ⟨hlen1 ▸ nat_lt_of_add_pos hlN (NAT_1.add_isNatural ZF_LANG.num1_isNat hrN) (NAT_1.th11 ZF_LANG.num1_isNat hrN),
         hlen2 ▸ nat_lt_of_add_pos hrN (NAT_1.add_isNatural ZF_LANG.num1_isNat hlN) (NAT_1.th11 ZF_LANG.num1_isNat hlN)⟩

/-- `QC_LANG1:16` (`Th16`): `p is universal → len @the_scope_of p < len @p`. -/
theorem th16 {A p : TarskiSet.{u}} (hA : isQCAlphabet A) (hUniv : isUniversal A p) :
    FINSEQ_1.len (theScopeOf A p) <ᵉ FINSEQ_1.len p := by
  have ⟨_, hsW, hEq⟩ := def27_28 hUniv
  have hsf := (QCWFF_isFinSeq hA hsW).1; have hsN := FINSEQ_1.len_isNatural hsf
  have hlen : FINSEQ_1.len p = FINSEQ_1.len (theScopeOf A p) +ᶜ (num1 +ᶜ num1) := by
    have h := congrArg FINSEQ_1.len hEq
    rw [allForm, FINSEQ_1.th22 (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence _) (FINSEQ_1.singletonSeq_isFinSequence _)) hsf,
        len_singleton_concat (FINSEQ_1.singletonSeq_isFinSequence _), FINSEQ_1.len_singletonSeq,
        XCMPLX_0.add_comm (nat_isComplex (NAT_1.add_isNatural ZF_LANG.num1_isNat ZF_LANG.num1_isNat)) (nat_isComplex hsN)] at h
    exact h
  rw [hlen]
  exact nat_lt_of_add_pos hsN (NAT_1.add_isNatural ZF_LANG.num1_isNat ZF_LANG.num1_isNat)
    (NAT_1.th11 ZF_LANG.num1_isNat ZF_LANG.num1_isNat)

/-- `QC_LANG1:sch 2` (`QCInd2`): destructor-form structural induction on `QC-WFF(A)`. -/
theorem sch_QCInd2 {A : TarskiSet.{u}} (hA : isQCAlphabet A) (P : TarskiSet.{u} → Prop)
    (hStep : ∀ p, p ∈ QCWFF A →
      (isAtomic A p → P p) ∧ P (VERUM A) ∧
      (isNegative A p → P (theArgumentOf A p) → P p) ∧
      (isConjunctive A p → P (theLeftArgumentOf A p) → P (theRightArgumentOf A p) → P p) ∧
      (isUniversal A p → P (theScopeOf A p) → P p)) :
    ∀ p, p ∈ QCWFF A → P p := by
  refine sch_QCInd hA P ?_ ?_ ?_ ?_ ?_
  · intro k Q ll hk hQ hll
    have hmem := (th7 hA).2.1 k Q ll hk hQ hll
    exact (hStep _ hmem).1 ⟨k, Q, ll, hk, hQ, hll, rfl⟩
  · exact (hStep (VERUM A) (VERUM_mem hA)).2.1
  · intro p hp hPp
    have hmem := negForm_mem hA hp
    exact (hStep _ hmem).2.2.1 ⟨p, hp, rfl⟩ ((def24_uniq hA hp).symm ▸ hPp)
  · intro p q hp hq hPp hPq
    have hmem := conjForm_mem hA hp hq
    have ⟨hl, hr⟩ := def25_26_uniq hA hp hq
    exact (hStep _ hmem).2.2.2.1 ⟨p, q, hp, hq, rfl⟩ (hl.symm ▸ hPp) (hr.symm ▸ hPq)
  · intro x p hx hp hPp
    have hmem := allForm_mem hA hx hp
    have ⟨_, hs⟩ := def27_28_uniq hA hx hp
    exact (hStep _ hmem).2.2.2.2 ⟨x, p, hx, hp, rfl⟩ (hs.symm ▸ hPp)

-- ============================================================================
-- Structural Recursion Scheme (QCFuncEx), Free/Unbound Variables (Def29-Def31)
-- ============================================================================

/-- `QC_LANG1:sch 3` (`QCFuncEx`): structural recursion on `QC-WFF(A)` into any non-empty `D`. -/
theorem sch_QCFuncEx {A D V : TarskiSet.{u}} (hA : isQCAlphabet A) (_hD : D ≠ ∅) (hV : V ∈ D)
    (At : TarskiSet.{u} → TarskiSet.{u})
    (Neg : TarskiSet.{u} → TarskiSet.{u})
    (Conj : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (Quant : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hAt : ∀ p, p ∈ QCWFF A → At p ∈ D)
    (hNeg : ∀ x, x ∈ D → Neg x ∈ D)
    (hConj : ∀ x y, x ∈ D → y ∈ D → Conj x y ∈ D)
    (hQuant : ∀ p x, p ∈ QCWFF A → x ∈ D → Quant p x ∈ D) :
    ∃ F, FUNCT_2.isFunctionOf F (QCWFF A) D ∧
      FUNCT_1.apply F (VERUM A) = V ∧
      ∀ p, p ∈ QCWFF A →
        (isAtomic A p → FUNCT_1.apply F p = At p) ∧
        (isNegative A p → FUNCT_1.apply F p = Neg (FUNCT_1.apply F (theArgumentOf A p))) ∧
        (isConjunctive A p → FUNCT_1.apply F p = Conj (FUNCT_1.apply F (theLeftArgumentOf A p)) (FUNCT_1.apply F (theRightArgumentOf A p))) ∧
        (isUniversal A p → FUNCT_1.apply F p = Quant p (FUNCT_1.apply F (theScopeOf A p))) := by
  classical
  -- Build unique value for every p ∈ QCWFF A by strong induction on len p
  let isVal : TarskiSet.{u} → TarskiSet.{u} → Prop := fun p y =>
    ∃ g, FUNCT_1.isFunction g ∧ p ∈ RELAT_1.dom g ∧ FUNCT_1.apply g p = y ∧
      ∀ q, q ∈ RELAT_1.dom g → q ∈ QCWFF A ∧ FUNCT_1.apply g q ∈ D ∧
        (q = VERUM A → FUNCT_1.apply g q = V) ∧
        (isAtomic A q → FUNCT_1.apply g q = At q) ∧
        (isNegative A q → theArgumentOf A q ∈ RELAT_1.dom g ∧ FUNCT_1.apply g q = Neg (FUNCT_1.apply g (theArgumentOf A q))) ∧
        (isConjunctive A q → theLeftArgumentOf A q ∈ RELAT_1.dom g ∧ theRightArgumentOf A q ∈ RELAT_1.dom g ∧
          FUNCT_1.apply g q = Conj (FUNCT_1.apply g (theLeftArgumentOf A q)) (FUNCT_1.apply g (theRightArgumentOf A q))) ∧
        (isUniversal A q → theScopeOf A q ∈ RELAT_1.dom g ∧ FUNCT_1.apply g q = Quant q (FUNCT_1.apply g (theScopeOf A q)))
  -- Uniqueness of valid partial functions on their common domain
  have huniq_g : ∀ g1 g2, FUNCT_1.isFunction g1 → FUNCT_1.isFunction g2 →
      (∀ q, q ∈ RELAT_1.dom g1 → q ∈ QCWFF A ∧ FUNCT_1.apply g1 q ∈ D ∧
        (q = VERUM A → FUNCT_1.apply g1 q = V) ∧
        (isAtomic A q → FUNCT_1.apply g1 q = At q) ∧
        (isNegative A q → theArgumentOf A q ∈ RELAT_1.dom g1 ∧ FUNCT_1.apply g1 q = Neg (FUNCT_1.apply g1 (theArgumentOf A q))) ∧
        (isConjunctive A q → theLeftArgumentOf A q ∈ RELAT_1.dom g1 ∧ theRightArgumentOf A q ∈ RELAT_1.dom g1 ∧
          FUNCT_1.apply g1 q = Conj (FUNCT_1.apply g1 (theLeftArgumentOf A q)) (FUNCT_1.apply g1 (theRightArgumentOf A q))) ∧
        (isUniversal A q → theScopeOf A q ∈ RELAT_1.dom g1 ∧ FUNCT_1.apply g1 q = Quant q (FUNCT_1.apply g1 (theScopeOf A q)))) →
      (∀ q, q ∈ RELAT_1.dom g2 → q ∈ QCWFF A ∧ FUNCT_1.apply g2 q ∈ D ∧
        (q = VERUM A → FUNCT_1.apply g2 q = V) ∧
        (isAtomic A q → FUNCT_1.apply g2 q = At q) ∧
        (isNegative A q → theArgumentOf A q ∈ RELAT_1.dom g2 ∧ FUNCT_1.apply g2 q = Neg (FUNCT_1.apply g2 (theArgumentOf A q))) ∧
        (isConjunctive A q → theLeftArgumentOf A q ∈ RELAT_1.dom g2 ∧ theRightArgumentOf A q ∈ RELAT_1.dom g2 ∧
          FUNCT_1.apply g2 q = Conj (FUNCT_1.apply g2 (theLeftArgumentOf A q)) (FUNCT_1.apply g2 (theRightArgumentOf A q))) ∧
        (isUniversal A q → theScopeOf A q ∈ RELAT_1.dom g2 ∧ FUNCT_1.apply g2 q = Quant q (FUNCT_1.apply g2 (theScopeOf A q)))) →
      ∀ q, q ∈ RELAT_1.dom g1 → q ∈ RELAT_1.dom g2 → FUNCT_1.apply g1 q = FUNCT_1.apply g2 q := by
    intro g1 g2 _ _ hg1 hg2
    suffices h : ∀ q, q ∈ QCWFF A → q ∈ RELAT_1.dom g1 → q ∈ RELAT_1.dom g2 → FUNCT_1.apply g1 q = FUNCT_1.apply g2 q from
      fun q h1 h2 => h q (hg1 q h1).1 h1 h2
    refine sch_QCInd2 hA (fun q => q ∈ RELAT_1.dom g1 → q ∈ RELAT_1.dom g2 → FUNCT_1.apply g1 q = FUNCT_1.apply g2 q) fun q _ => ?_
    refine ⟨fun hAt' h1 h2 => ((hg1 q h1).2.2.2.1 hAt').trans ((hg2 q h2).2.2.2.1 hAt').symm,
            fun h1 h2 => ((hg1 _ h1).2.2.1 rfl).trans ((hg2 _ h2).2.2.1 rfl).symm,
            fun hNeg' hIH h1 h2 => ?_, fun hConj' hIH1 hIH2 h1 h2 => ?_, fun hUniv' hIH h1 h2 => ?_⟩
    · have ⟨hd1, he1⟩ := (hg1 q h1).2.2.2.2.1 hNeg'; have ⟨hd2, he2⟩ := (hg2 q h2).2.2.2.2.1 hNeg'
      rw [he1, he2, hIH hd1 hd2]
    · have ⟨hl1, hr1, he1⟩ := (hg1 q h1).2.2.2.2.2.1 hConj'; have ⟨hl2, hr2, he2⟩ := (hg2 q h2).2.2.2.2.2.1 hConj'
      rw [he1, he2, hIH1 hl1 hl2, hIH2 hr1 hr2]
    · have ⟨hd1, he1⟩ := (hg1 q h1).2.2.2.2.2.2 hUniv'; have ⟨hd2, he2⟩ := (hg2 q h2).2.2.2.2.2.2 hUniv'
      rw [he1, he2, hIH hd1 hd2]
  -- Existence for every p ∈ QCWFF A by sch_QCInd2
  have hex_val : ∀ p, p ∈ QCWFF A → ∃ y, y ∈ D ∧ isVal p y := by
    refine sch_QCInd2 hA (fun p => ∃ y, y ∈ D ∧ isVal p y) fun p hp => ?_
    have hdisj := th20 hA
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hAt'
      obtain ⟨g, hgfun, hgdom, hgapp⟩ := FUNCT_1.sch_Lambda (TARSKI.singleton p) (fun _ => At p)
      refine ⟨At p, hAt p hp, g, hgfun, hgdom.symm ▸ (TARSKI.def1 _ _).mpr rfl,
        hgapp p ((TARSKI.def1 _ _).mpr rfl), fun q hq => ?_⟩
      have hqp : q = p := (TARSKI.def1 _ _).mp (hgdom ▸ hq)
      subst hqp; rw [hgapp q ((TARSKI.def1 _ _).mpr rfl)]
      exact ⟨hp, hAt q hp, fun heq => False.elim (hdisj.1 (Or.inl (heq ▸ hAt'))), fun _ => rfl,
        fun h => False.elim (hdisj.2 ⟨q, hp, Or.inl ⟨hAt', h⟩⟩),
        fun h => False.elim (hdisj.2 ⟨q, hp, Or.inr (Or.inl ⟨hAt', h⟩)⟩),
        fun h => False.elim (hdisj.2 ⟨q, hp, Or.inr (Or.inr (Or.inl ⟨hAt', h⟩))⟩)⟩
    · obtain ⟨g, hgfun, hgdom, hgapp⟩ := FUNCT_1.sch_Lambda (TARSKI.singleton (VERUM A)) (fun _ => V)
      refine ⟨V, hV, g, hgfun, hgdom.symm ▸ (TARSKI.def1 _ _).mpr rfl,
        hgapp _ ((TARSKI.def1 _ _).mpr rfl), fun q hq => ?_⟩
      have hqv : q = VERUM A := (TARSKI.def1 _ _).mp (hgdom ▸ hq)
      subst hqv; rw [hgapp _ ((TARSKI.def1 _ _).mpr rfl)]
      exact ⟨VERUM_mem hA, hV, fun _ => rfl,
        fun h => False.elim (hdisj.1 (Or.inl h)), fun h => False.elim (hdisj.1 (Or.inr (Or.inl h))),
        fun h => False.elim (hdisj.1 (Or.inr (Or.inr (Or.inl h)))), fun h => False.elim (hdisj.1 (Or.inr (Or.inr (Or.inr h))))⟩
    · intro hNeg' ⟨y1, hy1D, g1, hg1fun, hg1in, hg1val, hg1ok⟩
      let dom' := XBOOLE_0.unionSet (RELAT_1.dom g1) (TARSKI.singleton p)
      let fval : TarskiSet.{u} → TarskiSet.{u} := fun q => if q ∈ RELAT_1.dom g1 then FUNCT_1.apply g1 q else Neg y1
      obtain ⟨g, hgfun, hgdom, hgapp⟩ := FUNCT_1.sch_Lambda dom' fval
      -- Split on p ∈ dom g1:
      by_cases hpin : p ∈ RELAT_1.dom g1
      · exact ⟨FUNCT_1.apply g1 p, (hg1ok p hpin).2.1, g1, hg1fun, hpin, rfl, hg1ok⟩
      · refine ⟨Neg y1, hNeg y1 hy1D, g, hgfun, hgdom.symm ▸ (XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)),
          by rw [hgapp p ((XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))]; dsimp only [fval]; rw [ite_eq_right hpin], fun q hq => ?_⟩
        have hqdom : q ∈ dom' := hgdom ▸ hq
        rw [hgapp q hqdom]
        by_cases hq1 : q ∈ RELAT_1.dom g1
        · dsimp only [fval]; rw [ite_eq_left hq1]
          have hok := hg1ok q hq1
          have hlift : ∀ r, r ∈ RELAT_1.dom g1 → r ∈ RELAT_1.dom g ∧ FUNCT_1.apply g r = FUNCT_1.apply g1 r := fun r hr =>
            ⟨hgdom.symm ▸ (XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inl hr),
             by rw [hgapp r ((XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inl hr))]; dsimp only [fval]; rw [ite_eq_left hr]⟩
          refine ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1,
            fun h => let ⟨hd, he⟩ := hok.2.2.2.2.1 h; ⟨(hlift _ hd).1, he.trans (congrArg Neg (hlift _ hd).2.symm)⟩,
            fun h => let ⟨hl, hr, he⟩ := hok.2.2.2.2.2.1 h; ⟨(hlift _ hl).1, (hlift _ hr).1, he.trans (by rw [(hlift _ hl).2, (hlift _ hr).2])⟩,
            fun h => let ⟨hd, he⟩ := hok.2.2.2.2.2.2 h; ⟨(hlift _ hd).1, he.trans (congrArg (Quant q) (hlift _ hd).2.symm)⟩⟩
        · have hqp : q = p := (TARSKI.def1 _ _).mp ((XBOOLE_0.unionSet_iff _ _ _).mp hqdom |>.resolve_left hq1)
          subst hqp; dsimp only [fval]; rw [ite_eq_right hpin]
          have harg_in : theArgumentOf A q ∈ RELAT_1.dom g := hgdom.symm ▸ (XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inl hg1in)
          have harg_val : FUNCT_1.apply g (theArgumentOf A q) = y1 := by
            rw [hgapp _ ((XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inl hg1in))]; dsimp only [fval]; rw [ite_eq_left hg1in, hg1val]
          exact ⟨hp, hNeg y1 hy1D, fun h => False.elim (hdisj.1 (Or.inr (Or.inl (h ▸ hNeg')))),
            fun h => False.elim (hdisj.2 ⟨q, hp, Or.inl ⟨h, hNeg'⟩⟩),
            fun _ => ⟨harg_in, by rw [harg_val]⟩,
            fun h => False.elim (hdisj.2 ⟨q, hp, Or.inr (Or.inr (Or.inr (Or.inl ⟨hNeg', h⟩)))⟩),
            fun h => False.elim (hdisj.2 ⟨q, hp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hNeg', h⟩))))⟩)⟩
    · intro hConj' ⟨y1, hy1D, g1, hg1fun, hg1in, hg1val, hg1ok⟩ ⟨y2, hy2D, g2, hg2fun, hg2in, hg2val, hg2ok⟩
      let dom12 := XBOOLE_0.unionSet (RELAT_1.dom g1) (RELAT_1.dom g2)
      let dom' := XBOOLE_0.unionSet dom12 (TARSKI.singleton p)
      let fval : TarskiSet.{u} → TarskiSet.{u} := fun q =>
        if q ∈ RELAT_1.dom g1 then FUNCT_1.apply g1 q
        else if q ∈ RELAT_1.dom g2 then FUNCT_1.apply g2 q
        else Conj y1 y2
      obtain ⟨g, hgfun, hgdom, hgapp⟩ := FUNCT_1.sch_Lambda dom' fval
      have hlift1 : ∀ r, r ∈ RELAT_1.dom g1 → r ∈ RELAT_1.dom g ∧ FUNCT_1.apply g r = FUNCT_1.apply g1 r := fun r hr =>
        ⟨hgdom.symm ▸ (XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inl ((XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inl hr))),
         by rw [hgapp r ((XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inl ((XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inl hr))))]; dsimp only [fval]; rw [ite_eq_left hr]⟩
      have hlift2 : ∀ r, r ∈ RELAT_1.dom g2 → r ∈ RELAT_1.dom g ∧ FUNCT_1.apply g r = FUNCT_1.apply g2 r := fun r hr =>
        ⟨hgdom.symm ▸ (XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inl ((XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inr hr))),
         by rw [hgapp r ((XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inl ((XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inr hr))))]; dsimp only [fval]
            by_cases hr1 : r ∈ RELAT_1.dom g1
            · rw [ite_eq_left hr1]; exact huniq_g g1 g2 hg1fun hg2fun hg1ok hg2ok r hr1 hr
            · rw [ite_eq_right hr1, ite_eq_left hr]⟩
      by_cases hpin1 : p ∈ RELAT_1.dom g1
      · exact ⟨FUNCT_1.apply g1 p, (hg1ok p hpin1).2.1, g1, hg1fun, hpin1, rfl, hg1ok⟩
      · by_cases hpin2 : p ∈ RELAT_1.dom g2
        · exact ⟨FUNCT_1.apply g2 p, (hg2ok p hpin2).2.1, g2, hg2fun, hpin2, rfl, hg2ok⟩
        · refine ⟨Conj y1 y2, hConj y1 y2 hy1D hy2D, g, hgfun,
            hgdom.symm ▸ (XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)),
            by rw [hgapp p ((XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))]; dsimp only [fval]; rw [ite_eq_right hpin1, ite_eq_right hpin2], fun q hq => ?_⟩
          have hqdom : q ∈ dom' := hgdom ▸ hq
          by_cases hq1 : q ∈ RELAT_1.dom g1
          · have hok := hg1ok q hq1; rw [(hlift1 q hq1).2]
            refine ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1,
              fun h => let ⟨hd, he⟩ := hok.2.2.2.2.1 h; ⟨(hlift1 _ hd).1, he.trans (congrArg Neg (hlift1 _ hd).2.symm)⟩,
              fun h => let ⟨hl, hr, he⟩ := hok.2.2.2.2.2.1 h; ⟨(hlift1 _ hl).1, (hlift1 _ hr).1, he.trans (by rw [(hlift1 _ hl).2, (hlift1 _ hr).2])⟩,
              fun h => let ⟨hd, he⟩ := hok.2.2.2.2.2.2 h; ⟨(hlift1 _ hd).1, he.trans (congrArg (Quant q) (hlift1 _ hd).2.symm)⟩⟩
          · by_cases hq2 : q ∈ RELAT_1.dom g2
            · have hok := hg2ok q hq2; rw [(hlift2 q hq2).2]
              refine ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1,
                fun h => let ⟨hd, he⟩ := hok.2.2.2.2.1 h; ⟨(hlift2 _ hd).1, he.trans (congrArg Neg (hlift2 _ hd).2.symm)⟩,
                fun h => let ⟨hl, hr, he⟩ := hok.2.2.2.2.2.1 h; ⟨(hlift2 _ hl).1, (hlift2 _ hr).1, he.trans (by rw [(hlift2 _ hl).2, (hlift2 _ hr).2])⟩,
                fun h => let ⟨hd, he⟩ := hok.2.2.2.2.2.2 h; ⟨(hlift2 _ hd).1, he.trans (congrArg (Quant q) (hlift2 _ hd).2.symm)⟩⟩
            · have hqp : q = p := (TARSKI.def1 _ _).mp ((XBOOLE_0.unionSet_iff _ _ _).mp hqdom |>.resolve_left
                (fun h12 => ((XBOOLE_0.unionSet_iff _ _ _).mp h12).elim hq1 hq2))
              subst hqp
              rw [hgapp q hqdom]; dsimp only [fval]; rw [ite_eq_right hpin1, ite_eq_right hpin2]
              exact ⟨hp, hConj y1 y2 hy1D hy2D, fun h => False.elim (hdisj.1 (Or.inr (Or.inr (Or.inl (h ▸ hConj'))))),
                fun h => False.elim (hdisj.2 ⟨q, hp, Or.inr (Or.inl ⟨h, hConj'⟩)⟩),
                fun h => False.elim (hdisj.2 ⟨q, hp, Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hConj'⟩)))⟩),
                fun _ => ⟨(hlift1 _ hg1in).1, (hlift2 _ hg2in).1, by rw [(hlift1 _ hg1in).2, (hlift2 _ hg2in).2, hg1val, hg2val]⟩,
                fun h => False.elim (hdisj.2 ⟨q, hp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hConj', h⟩))))⟩)⟩
    · intro hUniv' ⟨y1, hy1D, g1, hg1fun, hg1in, hg1val, hg1ok⟩
      by_cases hpin : p ∈ RELAT_1.dom g1
      · exact ⟨FUNCT_1.apply g1 p, (hg1ok p hpin).2.1, g1, hg1fun, hpin, rfl, hg1ok⟩
      · let dom' := XBOOLE_0.unionSet (RELAT_1.dom g1) (TARSKI.singleton p)
        let fval : TarskiSet.{u} → TarskiSet.{u} := fun q => if q ∈ RELAT_1.dom g1 then FUNCT_1.apply g1 q else Quant p y1
        obtain ⟨g, hgfun, hgdom, hgapp⟩ := FUNCT_1.sch_Lambda dom' fval
        have hlift : ∀ r, r ∈ RELAT_1.dom g1 → r ∈ RELAT_1.dom g ∧ FUNCT_1.apply g r = FUNCT_1.apply g1 r := fun r hr =>
          ⟨hgdom.symm ▸ (XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inl hr),
           by rw [hgapp r ((XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inl hr))]; dsimp only [fval]; rw [ite_eq_left hr]⟩
        refine ⟨Quant p y1, hQuant p y1 hp hy1D, g, hgfun,
          hgdom.symm ▸ (XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)),
          by rw [hgapp p ((XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))]; dsimp only [fval]; rw [ite_eq_right hpin], fun q hq => ?_⟩
        have hqdom : q ∈ dom' := hgdom ▸ hq
        by_cases hq1 : q ∈ RELAT_1.dom g1
        · have hok := hg1ok q hq1; rw [(hlift q hq1).2]
          refine ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1,
            fun h => let ⟨hd, he⟩ := hok.2.2.2.2.1 h; ⟨(hlift _ hd).1, he.trans (congrArg Neg (hlift _ hd).2.symm)⟩,
            fun h => let ⟨hl, hr, he⟩ := hok.2.2.2.2.2.1 h; ⟨(hlift _ hl).1, (hlift _ hr).1, he.trans (by rw [(hlift _ hl).2, (hlift _ hr).2])⟩,
            fun h => let ⟨hd, he⟩ := hok.2.2.2.2.2.2 h; ⟨(hlift _ hd).1, he.trans (congrArg (Quant q) (hlift _ hd).2.symm)⟩⟩
        · have hqp : q = p := (TARSKI.def1 _ _).mp ((XBOOLE_0.unionSet_iff _ _ _).mp hqdom |>.resolve_left hq1)
          subst hqp; rw [hgapp q hqdom]; dsimp only [fval]; rw [ite_eq_right hpin]
          exact ⟨hp, hQuant q y1 hp hy1D, fun h => False.elim (hdisj.1 (Or.inr (Or.inr (Or.inr (h ▸ hUniv'))))),
            fun h => False.elim (hdisj.2 ⟨q, hp, Or.inr (Or.inr (Or.inl ⟨h, hUniv'⟩))⟩),
            fun h => False.elim (hdisj.2 ⟨q, hp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hUniv'⟩))))⟩),
            fun h => False.elim (hdisj.2 ⟨q, hp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hUniv'⟩))))⟩),
            fun _ => ⟨(hlift _ hg1in).1, by rw [(hlift _ hg1in).2, hg1val]⟩⟩
  -- Build global function F on QCWFF A
  let Fval : TarskiSet.{u} → TarskiSet.{u} := fun p => if hp : p ∈ QCWFF A then Classical.choose (hex_val p hp) else V
  obtain ⟨F, hFfun, hFdom, hFapp⟩ := FUNCT_1.sch_Lambda (QCWFF A) Fval
  have hFrng : RELAT_1.rng F ⊆ D := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := (FUNCT_1.def3 hFfun.2).mp hy
    have hpW : p ∈ QCWFF A := hFdom ▸ hp
    rw [hFapp p hpW]; dsimp only [Fval]; rw [dite_eq_left hpW]
    exact (Classical.choose_spec (hex_val p hpW)).1
  have hFof : FUNCT_2.isFunctionOf F (QCWFF A) D :=
    FUNCT_2.th66 ((FUNCT_2.def2 _ _ _).mpr ⟨F, hFfun, rfl, hFdom, hFrng⟩)
  have hFspec : ∀ p, (hp : p ∈ QCWFF A) → isVal p (FUNCT_1.apply F p) := fun p hp => by
    rw [hFapp p hp]; dsimp only [Fval]; rw [dite_eq_left hp]
    exact (Classical.choose_spec (hex_val p hp)).2
  have hval_uniq : ∀ p y1 y2, isVal p y1 → isVal p y2 → y1 = y2 := fun p y1 y2 ⟨g1, hf1, hd1, hv1, hk1⟩ ⟨g2, hf2, hd2, hv2, hk2⟩ =>
    hv1.symm.trans ((huniq_g g1 g2 hf1 hf2 hk1 hk2 p hd1 hd2).trans hv2)
  refine ⟨F, hFof, ?_, fun p hp => ?_⟩
  · obtain ⟨g, _, hdg, hvg, hkg⟩ := hFspec (VERUM A) (VERUM_mem hA)
    exact hvg.symm.trans ((hkg _ hdg).2.2.1 rfl)
  · obtain ⟨g, hfg, hdg, hvg, hkg⟩ := hFspec p hp
    refine ⟨fun hAt' => hvg.symm.trans ((hkg p hdg).2.2.2.1 hAt'), fun hNeg' => ?_, fun hConj' => ?_, fun hUniv' => ?_⟩
    · have ⟨hd1, he1⟩ := (hkg p hdg).2.2.2.2.1 hNeg'
      have hargW := (def24 hNeg').1
      have heq1 : FUNCT_1.apply g (theArgumentOf A p) = FUNCT_1.apply F (theArgumentOf A p) :=
        hval_uniq _ _ _ ⟨g, hfg, hd1, rfl, hkg⟩ (hFspec _ hargW)
      exact hvg.symm.trans (he1.trans (congrArg Neg heq1))
    · have ⟨hl1, hr1, he1⟩ := (hkg p hdg).2.2.2.2.2.1 hConj'
      have ⟨hlW, hrW, _⟩ := def25_26 hConj'
      have heql := hval_uniq _ _ _ ⟨g, hfg, hl1, rfl, hkg⟩ (hFspec _ hlW)
      have heqr := hval_uniq _ _ _ ⟨g, hfg, hr1, rfl, hkg⟩ (hFspec _ hrW)
      exact hvg.symm.trans (he1.trans (by rw [heql, heqr]))
    · have ⟨hs1, he1⟩ := (hkg p hdg).2.2.2.2.2.2 hUniv'
      have hsW := (def27_28 hUniv').2.1
      have heqs := hval_uniq _ _ _ ⟨g, hfg, hs1, rfl, hkg⟩ (hFspec _ hsW)
      exact hvg.symm.trans (he1.trans (congrArg (Quant p) heqs))

/-- `QC_LANG1:def 29` (`Def29`): `still_not-bound_in ll` for a variable list `ll`. -/
noncomputable def stillNotBoundInList (A ll : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (boundQCVariables A)
    (fun x => ∃ k, ORDINAL1.isNatural k ∧ num1 ≤ᵉ k ∧ k ≤ᵉ FINSEQ_1.len ll ∧ x = FUNCT_1.apply ll k))

theorem mem_stillNotBoundInList {A ll x : TarskiSet.{u}} :
    x ∈ stillNotBoundInList A ll ↔
      x ∈ boundQCVariables A ∧ ∃ k, ORDINAL1.isNatural k ∧ num1 ≤ᵉ k ∧ k ≤ᵉ FINSEQ_1.len ll ∧ x = FUNCT_1.apply ll k := by
  unfold stillNotBoundInList
  exact Classical.choose_spec (XBOOLE_0.sch_separation (boundQCVariables A)
    (fun x => ∃ k, ORDINAL1.isNatural k ∧ num1 ≤ᵉ k ∧ k ≤ᵉ FINSEQ_1.len ll ∧ x = FUNCT_1.apply ll k)) x

theorem stillNotBoundInList_subset (A ll : TarskiSet.{u}) : stillNotBoundInList A ll ⊆ boundQCVariables A :=
  fun _ hx => (mem_stillNotBoundInList.mp hx).1

theorem stillNotBoundIn_func_exists {A : TarskiSet.{u}} (hA : isQCAlphabet A) :
    ∃ F, FUNCT_2.isFunctionOf F (QCWFF A) (ZFMISC_1.bool (boundQCVariables A)) ∧
      FUNCT_1.apply F (VERUM A) = ∅ ∧
      ∀ p, p ∈ QCWFF A →
        (isAtomic A p → FUNCT_1.apply F p = stillNotBoundInList A (theArgumentsOf A p)) ∧
        (isNegative A p → FUNCT_1.apply F p = FUNCT_1.apply F (theArgumentOf A p)) ∧
        (isConjunctive A p → FUNCT_1.apply F p = XBOOLE_0.unionSet (FUNCT_1.apply F (theLeftArgumentOf A p)) (FUNCT_1.apply F (theRightArgumentOf A p))) ∧
        (isUniversal A p → FUNCT_1.apply F p = XBOOLE_0.sdiffSet (FUNCT_1.apply F (theScopeOf A p)) (TARSKI.singleton (boundIn A p))) := by
  have hDne : ZFMISC_1.bool (boundQCVariables A) ≠ ∅ :=
    fun h0 => (XBOOLE_0.empty_iff ∅).mp (h0 ▸ (ZFMISC_1.def1 (boundQCVariables A) ∅).mpr XBOOLE_1.th2)
  refine sch_QCFuncEx hA hDne ((ZFMISC_1.def1 _ _).mpr XBOOLE_1.th2)
    (fun p => stillNotBoundInList A (theArgumentsOf A p))
    (fun x => x)
    (fun x y => XBOOLE_0.unionSet x y)
    (fun p x => XBOOLE_0.sdiffSet x (TARSKI.singleton (boundIn A p)))
    (fun p _ => (ZFMISC_1.def1 _ _).mpr (stillNotBoundInList_subset A _))
    (fun _ hx => hx)
    (fun x y hx hy => (ZFMISC_1.def1 _ _).mpr fun z hz =>
      ((XBOOLE_0.unionSet_iff _ _ _).mp hz).elim ((ZFMISC_1.def1 _ _).mp hx z) ((ZFMISC_1.def1 _ _).mp hy z))
    (fun p x _ hx => (ZFMISC_1.def1 _ _).mpr fun z hz => (ZFMISC_1.def1 _ _).mp hx z ((XBOOLE_0.sdiffSet_iff _ _ _).mp hz).1)

/-- `QC_LANG1:def 30` (`Def30`): `still_not-bound_in p` for a `QC-formula of A`. -/
noncomputable def stillNotBoundIn (A p : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : isQCAlphabet A then FUNCT_1.apply (Classical.choose (stillNotBoundIn_func_exists h)) p else ∅

theorem def30 {A : TarskiSet.{u}} (hA : isQCAlphabet A) :
    stillNotBoundIn A (VERUM A) = ∅ ∧
    ∀ p, p ∈ QCWFF A →
      stillNotBoundIn A p ⊆ boundQCVariables A ∧
      (isAtomic A p → stillNotBoundIn A p = stillNotBoundInList A (theArgumentsOf A p)) ∧
      (isNegative A p → stillNotBoundIn A p = stillNotBoundIn A (theArgumentOf A p)) ∧
      (isConjunctive A p → stillNotBoundIn A p = XBOOLE_0.unionSet (stillNotBoundIn A (theLeftArgumentOf A p)) (stillNotBoundIn A (theRightArgumentOf A p))) ∧
      (isUniversal A p → stillNotBoundIn A p = XBOOLE_0.sdiffSet (stillNotBoundIn A (theScopeOf A p)) (TARSKI.singleton (boundIn A p))) := by
  classical
  have hspec := Classical.choose_spec (stillNotBoundIn_func_exists hA)
  have hDne : ZFMISC_1.bool (boundQCVariables A) ≠ ∅ :=
    fun h0 => (XBOOLE_0.empty_iff ∅).mp (h0 ▸ (ZFMISC_1.def1 (boundQCVariables A) ∅).mpr XBOOLE_1.th2)
  have hmem := FUNCT_2.th8 hspec.1 (fun h => False.elim (hDne h))
  obtain ⟨_, hFfun, rfl, hFdom, hFrng⟩ := (FUNCT_2.def2 _ _ _).mp hmem
  have hEq : ∀ q, stillNotBoundIn A q = FUNCT_1.apply (Classical.choose (stillNotBoundIn_func_exists hA)) q := fun q => by
    unfold stillNotBoundIn; exact dite_eq_left hA
  refine ⟨(hEq _).trans hspec.2.1, fun p hp => ?_⟩
  have hsub : stillNotBoundIn A p ⊆ boundQCVariables A := by
    rw [hEq p]
    exact (ZFMISC_1.def1 _ _).mp (hFrng _ (FUNCT_1.th3 hFfun.2 (hFdom.symm ▸ hp)))
  have hpS := hspec.2.2 p hp
  exact ⟨hsub, fun h => (hEq _).trans (hpS.1 h), fun h => (hEq _).trans ((hpS.2.1 h).trans (hEq _).symm),
    fun h => (hEq _).trans ((hpS.2.2.1 h).trans (by rw [← hEq _, ← hEq _])),
    fun h => (hEq _).trans ((hpS.2.2.2 h).trans (by rw [← hEq _]))⟩

/-- `QC_LANG1:def 31` (`Def31`): `p is closed` iff `still_not-bound_in p = ∅`. -/
def isClosed (A p : TarskiSet.{u}) : Prop := stillNotBoundIn A p = ∅

-- ============================================================================
-- Well-Ordering of QC-symbols(A) (Def32-Def41, Th21-Th31)
-- ============================================================================

/-- `QC_LANG1:def 32` (`Def32`): canonical well-ordering `the Relation of A` on `QC-symbols(A) \ NAT`. -/
noncomputable def symbolOrderRel (A : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (WELLORD2.th17 (XBOOLE_0.sdiffSet (QCSymbols A) ORDINAL1.omega))

theorem def32 (A : TarskiSet.{u}) :
    WELLORD1.wellOrders (symbolOrderRel A) (XBOOLE_0.sdiffSet (QCSymbols A) ORDINAL1.omega) :=
  Classical.choose_spec (WELLORD2.th17 (XBOOLE_0.sdiffSet (QCSymbols A) ORDINAL1.omega))

/-- `QC_LANG1:def 33` (`Def33`): `s <= t` on `QC-symbols(A)`
(`QC-symbols(A) \ NAT` ordered by `symbolOrderRel A` below `NAT` with usual `≤`). -/
def symLE (A s t : TarskiSet.{u}) : Prop :=
  (s ∈ ORDINAL1.omega ∧ t ∈ ORDINAL1.omega ∧ s ≤ᵉ t) ∨
  (s ∉ ORDINAL1.omega ∧ t ∉ ORDINAL1.omega ∧ TARSKI.pair s t ∈ symbolOrderRel A) ∨
  (s ∉ ORDINAL1.omega ∧ t ∈ ORDINAL1.omega)

/-- `QC_LANG1:def 34` (`Def34`): `s < t ↔ s <= t ∧ s ≠ t`. -/
def symLT (A s t : TarskiSet.{u}) : Prop := symLE A s t ∧ s ≠ t

/-- `QC_LANG1:21` (`Th21`): transitivity of `<=` on `QC-symbols(A)`. -/
theorem th21 {A s t u : TarskiSet.{u}} (hs : s ∈ QCSymbols A) (ht : t ∈ QCSymbols A) (hu : u ∈ QCSymbols A)
    (hst : symLE A s t) (htu : symLE A t u) : symLE A s u := by
  have hwo := def32 A
  rcases hst with ⟨hsN, htN, hle1⟩ | ⟨hsN, htN, hp1⟩ | ⟨hsN, htN⟩
  · rcases htu with ⟨_, huN, hle2⟩ | ⟨htN', _, _⟩ | ⟨htN', _⟩
    · exact Or.inl ⟨hsN, huN, XXREAL_0.th2 (XXREAL_0.real_isExtReal (nat_isReal ((ORDINAL1.def12 _).mpr hsN)))
        (XXREAL_0.real_isExtReal (nat_isReal ((ORDINAL1.def12 _).mpr htN)))
        (XXREAL_0.real_isExtReal (nat_isReal ((ORDINAL1.def12 _).mpr huN))) hle1 hle2⟩
    · exact False.elim (htN' htN)
    · exact False.elim (htN' htN)
  · rcases htu with ⟨htN', _, _⟩ | ⟨_, huN, hp2⟩ | ⟨_, huN⟩
    · exact False.elim (htN htN')
    · exact Or.inr (Or.inl ⟨hsN, huN, hwo.2.1 s t u
        ((XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨hs, hsN⟩)
        ((XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨ht, htN⟩)
        ((XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨hu, huN⟩) hp1 hp2⟩)
    · exact Or.inr (Or.inr ⟨hsN, huN⟩)
  · rcases htu with ⟨_, huN, _⟩ | ⟨htN', _, _⟩ | ⟨htN', _⟩
    · exact Or.inr (Or.inr ⟨hsN, huN⟩)
    · exact False.elim (htN' htN)
    · exact False.elim (htN' htN)

/-- `QC_LANG1:22` (`Th22`): reflexivity of `<=` on `QC-symbols(A)`. -/
theorem th22 {A t : TarskiSet.{u}} (ht : t ∈ QCSymbols A) : symLE A t t := by
  by_cases htN : t ∈ ORDINAL1.omega
  · exact Or.inl ⟨htN, htN, XXREAL_0.le_refl (XXREAL_0.real_isExtReal (nat_isReal ((ORDINAL1.def12 _).mpr htN)))⟩
  · exact Or.inr (Or.inl ⟨htN, htN, (def32 A).1 t ((XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨ht, htN⟩)⟩)

/-- `QC_LANG1:23` (`Th23`): antisymmetry of `<=` on `QC-symbols(A)`. -/
theorem th23 {A t u : TarskiSet.{u}} (ht : t ∈ QCSymbols A) (hu : u ∈ QCSymbols A)
    (htu : symLE A t u) (hut : symLE A u t) : u = t := by
  rcases htu with ⟨htN, huN, hle1⟩ | ⟨htN, huN, hp1⟩ | ⟨htN, huN⟩
  · rcases hut with ⟨_, _, hle2⟩ | ⟨huN', _, _⟩ | ⟨huN', _⟩
    · exact XXREAL_0.th1 (XXREAL_0.real_isExtReal (nat_isReal ((ORDINAL1.def12 _).mpr huN)))
        (XXREAL_0.real_isExtReal (nat_isReal ((ORDINAL1.def12 _).mpr htN))) hle2 hle1
    · exact False.elim (huN' huN)
    · exact False.elim (huN' huN)
  · rcases hut with ⟨huN', _, _⟩ | ⟨_, _, hp2⟩ | ⟨_, htN'⟩
    · exact False.elim (huN huN')
    · exact ((def32 A).2.2.1 t u ((XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨ht, htN⟩)
        ((XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨hu, huN⟩) hp1 hp2).symm
    · exact False.elim (htN htN')
  · rcases hut with ⟨_, htN', _⟩ | ⟨huN', _, _⟩ | ⟨huN', _⟩
    · exact False.elim (htN htN')
    · exact False.elim (huN' huN)
    · exact False.elim (huN' huN)

/-- `QC_LANG1:24` (`Th24`): totality of `<=` on `QC-symbols(A)`. -/
theorem th24 {A t u : TarskiSet.{u}} (ht : t ∈ QCSymbols A) (hu : u ∈ QCSymbols A) :
    symLE A t u ∨ symLE A u t := by
  by_cases htN : t ∈ ORDINAL1.omega <;> by_cases huN : u ∈ ORDINAL1.omega
  · rcases XXREAL_0.le_connected (XXREAL_0.real_isExtReal (nat_isReal ((ORDINAL1.def12 _).mpr htN)))
      (XXREAL_0.real_isExtReal (nat_isReal ((ORDINAL1.def12 _).mpr huN))) with h | h
    · exact Or.inl (Or.inl ⟨htN, huN, h⟩)
    · exact Or.inr (Or.inl ⟨huN, htN, h⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨huN, htN⟩))
  · exact Or.inl (Or.inr (Or.inr ⟨htN, huN⟩))
  · by_cases heq : t = u
    · subst heq; exact Or.inl (th22 ht)
    · rcases (def32 A).2.2.2.1 t u ((XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨ht, htN⟩)
        ((XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨hu, huN⟩) heq with h | h
      · exact Or.inl (Or.inr (Or.inl ⟨htN, huN, h⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨huN, htN, h⟩))

/-- `QC_LANG1:25` (`Th25`): `s < t ↔ ¬ t <= s`. -/
theorem th25 {A s t : TarskiSet.{u}} (hs : s ∈ QCSymbols A) (ht : t ∈ QCSymbols A) :
    symLT A s t ↔ ¬ symLE A t s :=
  ⟨fun ⟨hst, hne⟩ hts => hne (th23 hs ht hst hts).symm,
   fun hnt => ⟨(th24 hs ht).resolve_right hnt, fun heq => hnt (heq ▸ th22 hs)⟩⟩

/-- `QC_LANG1:26` (unlabeled): trichotomy `s < t ∨ s = t ∨ t < s`. -/
theorem th26 {A s t : TarskiSet.{u}} (hs : s ∈ QCSymbols A) (ht : t ∈ QCSymbols A) :
    symLT A s t ∨ s = t ∨ symLT A t s := by
  by_cases heq : s = t
  · exact Or.inr (Or.inl heq)
  · rcases th24 hs ht with h | h
    · exact Or.inl ⟨h, heq⟩
    · exact Or.inr (Or.inr ⟨h, fun h' => heq h'.symm⟩)

theorem symMin_exists {A Y : TarskiSet.{u}} (hYne : Y ≠ ∅) (hYsub : Y ⊆ QCSymbols A) :
    ∃ m, m ∈ Y ∧ ∀ t, t ∈ Y → symLE A m t := by
  by_cases hN : Y ⊆ ORDINAL1.omega
  · obtain ⟨y0, hy0⟩ := XBOOLE_0.th7 hYne
    obtain ⟨m, hmN, hmY, hmin⟩ := NAT_1.sch_Min (fun n => n ∈ Y) ⟨y0, (ORDINAL1.def12 _).mpr (hN y0 hy0), hy0⟩
    refine ⟨m, hmY, fun t ht => Or.inl ⟨(ORDINAL1.def12 _).mp hmN, hN t ht, hmin t ((ORDINAL1.def12 _).mpr (hN t ht)) ht⟩⟩
  · -- Y  NAT is non-empty subset of QCSymbols A  NAT
    let Z := XBOOLE_0.sdiffSet Y ORDINAL1.omega
    have hZsub : Z ⊆ XBOOLE_0.sdiffSet (QCSymbols A) ORDINAL1.omega := fun z hz =>
      let ⟨h1, h2⟩ := (XBOOLE_0.sdiffSet_iff _ _ _).mp hz
      (XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨hYsub z h1, h2⟩
    have hZne : Z ≠ ∅ := fun h0 => hN fun y hy => Classical.byContradiction fun hyN =>
      (XBOOLE_0.empty_iff y).mp (h0 ▸ (XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨hy, hyN⟩)
    obtain ⟨m, hmZ, hmMin⟩ := (def32 A).2.2.2.2 Z hZsub hZne
    have ⟨hmY, hmN⟩ := (XBOOLE_0.sdiffSet_iff _ _ _).mp hmZ
    refine ⟨m, hmY, fun t ht => ?_⟩
    by_cases htN : t ∈ ORDINAL1.omega
    · exact Or.inr (Or.inr ⟨hmN, htN⟩)
    · have htZ : t ∈ Z := (XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨ht, htN⟩
      have hwo := def32 A
      have htm_not : t ∉ WELLORD1.seg (symbolOrderRel A) m := fun htSeg =>
        (XBOOLE_0.empty_iff t).mp (hmMin ▸ (XBOOLE_0.interSet_iff _ _ _).mpr ⟨htSeg, htZ⟩)
      have hmt : TARSKI.pair m t ∈ symbolOrderRel A := by
        by_cases heq : m = t
        · subst heq; exact hwo.1 m ((XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨hYsub m hmY, hmN⟩)
        · rcases hwo.2.2.2.1 m t ((XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨hYsub m hmY, hmN⟩) ((XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨hYsub t ht, htN⟩) heq with h1 | h2
          · exact h1
          · exact False.elim (htm_not ((WELLORD1.th1 (symbolOrderRel A) m t).mpr ⟨fun h => heq h.symm, h2⟩))
      exact Or.inr (Or.inl ⟨hmN, htN, hmt⟩)

/-- `QC_LANG1:def 35` (`Def35`): `min Y` for non-empty `Y ⊆ QC-symbols(A)`. -/
noncomputable def symMin (A Y : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : Y ≠ ∅ ∧ Y ⊆ QCSymbols A then Classical.choose (symMin_exists h.1 h.2) else num0

theorem def35 {A Y : TarskiSet.{u}} (hYne : Y ≠ ∅) (hYsub : Y ⊆ QCSymbols A) :
    symMin A Y ∈ Y ∧ ∀ t, t ∈ Y → symLE A (symMin A Y) t := by
  classical
  unfold symMin; rw [dite_eq_left ⟨hYne, hYsub⟩]
  exact Classical.choose_spec (symMin_exists hYne hYsub)

theorem def35_uniq {A Y m : TarskiSet.{u}} (hYne : Y ≠ ∅) (hYsub : Y ⊆ QCSymbols A)
    (hmY : m ∈ Y) (hmin : ∀ t, t ∈ Y → symLE A m t) : m = symMin A Y := by
  have ⟨h1, h2⟩ := def35 hYne hYsub
  exact th23 (hYsub _ h1) (hYsub _ hmY) (h2 m hmY) (hmin _ h1)

/-- `QC_LANG1:def 36` (`Def36`): `0(A) = min (QC-symbols(A))`. -/
noncomputable def symZero (A : TarskiSet.{u}) : TarskiSet.{u} := symMin A (QCSymbols A)

theorem def36 {A : TarskiSet.{u}} (hA : isQCAlphabet A) :
    symZero A ∈ QCSymbols A ∧ ∀ t, t ∈ QCSymbols A → symLE A (symZero A) t :=
  def35 (QCSymbols_nonempty hA) (fun _ h => h)

/-- `QC_LANG1:def 37` (`Def37`): `Seg s = { t ∈ QC-symbols(A) | s < t }`. -/
noncomputable def symSeg (A s : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (QCSymbols A) (fun t => symLT A s t))

theorem mem_symSeg {A s t : TarskiSet.{u}} :
    t ∈ symSeg A s ↔ t ∈ QCSymbols A ∧ symLT A s t := by
  unfold symSeg
  exact Classical.choose_spec (XBOOLE_0.sch_separation (QCSymbols A) (fun t => symLT A s t)) t

theorem symSeg_nonempty {A s : TarskiSet.{u}} (hA : isQCAlphabet A) : symSeg A s ≠ ∅ := by
  intro h0
  by_cases hsN : s ∈ ORDINAL1.omega
  · have hs1 : ORDINAL1.succ s ∈ ORDINAL1.omega :=
      (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 s hsN
    have hlt : symLT A s (ORDINAL1.succ s) :=
      ⟨Or.inl ⟨hsN, hs1, (NAT_1.th39 ((ORDINAL1.def12 _).mpr hsN) ((ORDINAL1.def12 _).mpr hs1)).mpr
        (fun z hz => (XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inl hz))⟩,
       ne_of_mem (ORDINAL1.th6 s)⟩
    exact (XBOOLE_0.empty_iff _).mp (h0 ▸ mem_symSeg.mpr ⟨(th3 hA).1 _ hs1, hlt⟩)
  · have hlt : symLT A s num0 := ⟨Or.inr (Or.inr ⟨hsN, ORDINAL1.def11.2.1⟩), fun h => hsN (h ▸ ORDINAL1.def11.2.1)⟩
    exact (XBOOLE_0.empty_iff _).mp (h0 ▸ mem_symSeg.mpr ⟨(th3 hA).2, hlt⟩)

/-- `QC_LANG1:def 38` (`Def38`): `s++ = min (Seg s)`. -/
noncomputable def symSucc (A s : TarskiSet.{u}) : TarskiSet.{u} := symMin A (symSeg A s)

/-- `QC_LANG1:27` (`Th27`): `s < s++`. -/
theorem th27 {A s : TarskiSet.{u}} (hA : isQCAlphabet A) :
    symSucc A s ∈ QCSymbols A ∧ symLT A s (symSucc A s) := by
  have hmem := (def35 (symSeg_nonempty hA (s := s)) (fun _ h => (mem_symSeg.mp h).1)).1
  exact mem_symSeg.mp hmem

/-- `QC_LANG1:28` (unlabeled): `Y1 ⊆ Y2 → min Y2 <= min Y1`. -/
theorem th28 {A Y1 Y2 : TarskiSet.{u}} (h1ne : Y1 ≠ ∅) (h2sub : Y2 ⊆ QCSymbols A) (h12 : Y1 ⊆ Y2) :
    symLE A (symMin A Y2) (symMin A Y1) := by
  have h2ne : Y2 ≠ ∅ := fun h0 => h1ne (TARSKI.th1 fun z =>
    ⟨fun hz => False.elim ((XBOOLE_0.empty_iff z).mp (h0 ▸ h12 z hz)), False.elim ∘ (XBOOLE_0.empty_iff z).mp⟩)
  have h1mem := (def35 h1ne (fun z hz => h2sub z (h12 z hz))).1
  exact (def35 h2ne h2sub).2 _ (h12 _ h1mem)

/-- `QC_LANG1:29` (`Th29`): `s <= t ∧ t < v → s < v`. -/
theorem th29 {A s t v : TarskiSet.{u}} (hs : s ∈ QCSymbols A) (ht : t ∈ QCSymbols A) (hv : v ∈ QCSymbols A)
    (hst : symLE A s t) (htv : symLT A t v) : symLT A s v :=
  ⟨th21 hs ht hv hst htv.1, fun heq => by
    have hts : symLE A t s := heq ▸ htv.1
    have hts' : t = s := th23 hs ht hst hts
    exact htv.2 (hts'.trans heq)⟩

/-- `QC_LANG1:30` (unlabeled): `s < t ∧ t <= v → s < v`. -/
theorem th30 {A s t v : TarskiSet.{u}} (hs : s ∈ QCSymbols A) (ht : t ∈ QCSymbols A) (hv : v ∈ QCSymbols A)
    (hst : symLT A s t) (htv : symLE A t v) : symLT A s v :=
  ⟨th21 hs ht hv hst.1 htv, fun heq => hst.2 (th23 ht hs (heq ▸ htv) hst.1)⟩

/-- `QC_LANG1:def 39` (`Def39`): `s@A = s` if `s ∈ QC-symbols(A)` else `0`. -/
noncomputable def symCast (A s : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if s ∈ QCSymbols A then s else num0

theorem symAdd_func_exists {A t : TarskiSet.{u}} (hA : isQCAlphabet A) (ht : t ∈ QCSymbols A) :
    ∃ f, FUNCT_2.isFunctionOf f ORDINAL1.omega (QCSymbols A) ∧
      FUNCT_1.apply f num0 = t ∧
      ∀ k, ORDINAL1.isNatural k → FUNCT_1.apply f (k +ᶜ num1) = symSucc A (FUNCT_1.apply f k) := by
  obtain ⟨f, hfun, h0, hstep⟩ := NAT_1.sch_LambdaRecExD (QCSymbols_nonempty hA) ht
    (fun _ y => symSucc A (symCast A y))
    (fun _ y _ _ => (th27 hA).1)
  refine ⟨f, hfun, h0, fun k hk => ?_⟩
  rw [hstep k hk]
  have hmem := FUNCT_2.th8 hfun (fun h => False.elim (QCSymbols_nonempty hA h))
  obtain ⟨_, hff, rfl, hfdom, hfrng⟩ := (FUNCT_2.def2 _ _ _).mp hmem
  have hfk : FUNCT_1.apply f k ∈ QCSymbols A := hfrng _ (FUNCT_1.th3 hff.2 (hfdom.symm ▸ (ORDINAL1.def12 k).mp hk))
  unfold symCast; rw [ite_eq_left hfk]

/-- `QC_LANG1:def 40` (`Def40`): `t + n` on `QC-symbols(A)`. -/
noncomputable def symAdd (A t n : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : isQCAlphabet A ∧ t ∈ QCSymbols A then FUNCT_1.apply (Classical.choose (symAdd_func_exists h.1 h.2)) n else num0

theorem def40 {A t : TarskiSet.{u}} (hA : isQCAlphabet A) (ht : t ∈ QCSymbols A) :
    symAdd A t num0 = t ∧
    ∀ k, ORDINAL1.isNatural k →
      symAdd A t k ∈ QCSymbols A ∧ symAdd A t (k +ᶜ num1) = symSucc A (symAdd A t k) := by
  classical
  have hspec := Classical.choose_spec (symAdd_func_exists hA ht)
  have hmem := FUNCT_2.th8 hspec.1 (fun h => False.elim (QCSymbols_nonempty hA h))
  obtain ⟨_, hff, rfl, hfdom, hfrng⟩ := (FUNCT_2.def2 _ _ _).mp hmem
  have hEq : ∀ n, symAdd A t n = FUNCT_1.apply (Classical.choose (symAdd_func_exists hA ht)) n := fun n => by
    unfold symAdd; exact dite_eq_left ⟨hA, ht⟩
  refine ⟨(hEq num0).trans hspec.2.1, fun k hk => ⟨?_, ?_⟩⟩
  · rw [hEq k]; exact hfrng _ (FUNCT_1.th3 hff.2 (hfdom.symm ▸ (ORDINAL1.def12 k).mp hk))
  · rw [hEq (k +ᶜ num1), hEq k]; exact hspec.2.2 k hk

/-- `QC_LANG1:31` (unlabeled): `t <= t + n`. -/
theorem th31 {A t n : TarskiSet.{u}} (hA : isQCAlphabet A) (ht : t ∈ QCSymbols A) (hn : ORDINAL1.isNatural n) :
    symLE A t (symAdd A t n) := by
  have ⟨h0, hstep⟩ := def40 hA ht
  refine NAT_1.sch_NatInd (fun k => symLE A t (symAdd A t k)) ?_ ?_ n hn
  · rw [h0]; exact th22 ht
  · intro k hk hIH
    rw [(hstep k hk).2]
    exact th21 ht (hstep k hk).1 (th27 hA).1 hIH (th27 hA).2.1

/-- `QC_LANG1:def 41` (`Def41`): `A-one_in Y` — chosen element of `Y` if non-empty subset of `QC-symbols(A)`, else `0(A)`. -/
noncomputable def oneIn (A Y : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : Y ≠ ∅ ∧ Y ⊆ QCSymbols A then Classical.choose (XBOOLE_0.th7 h.1) else symZero A

theorem def41 {A Y : TarskiSet.{u}} (hA : isQCAlphabet A) :
    oneIn A Y ∈ QCSymbols A ∧ (Y ≠ ∅ → Y ⊆ QCSymbols A → oneIn A Y ∈ Y) := by
  classical
  unfold oneIn
  by_cases h : Y ≠ ∅ ∧ Y ⊆ QCSymbols A
  · rw [dite_eq_left h]
    have hmem := Classical.choose_spec (XBOOLE_0.th7 h.1)
    exact ⟨h.2 _ hmem, fun _ _ => hmem⟩
  · rw [dite_eq_right h]
    exact ⟨(def36 hA).1, fun h1 h2 => False.elim (h ⟨h1, h2⟩)⟩

end QC_LANG1
