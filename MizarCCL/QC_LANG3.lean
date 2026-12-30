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
public import MizarCCL.XXREAL_0
public import MizarCCL.FINSEQ_1
public import MizarCCL.QC_LANG1
public import MizarCCL.QC_LANG2

@[expose] public section

namespace QC_LANG3

open TARSKI Classical

universe u

local infix:50 " ≤ᵉ " => XXREAL_0.le

-- ============================================================================
-- Section 1: Structural-recursion uniqueness & evaluation schemes (7 schemes)
-- ============================================================================

/-- Specification predicate for a structurally recursive function `F : QC-WFF(Al) → D`. -/
def isQCRecFunc (Al D V : TarskiSet.{u})
    (At Neg : TarskiSet.{u} → TarskiSet.{u})
    (Conj Quant : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (F : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf F (QC_LANG1.QCWFF Al) D ∧
  ∀ p, p ∈ QC_LANG1.QCWFF Al →
    (p = QC_LANG1.VERUM Al → FUNCT_1.apply F p = V) ∧
    (QC_LANG1.isAtomic Al p → FUNCT_1.apply F p = At p) ∧
    (QC_LANG1.isNegative Al p → FUNCT_1.apply F p = Neg (FUNCT_1.apply F (QC_LANG1.theArgumentOf Al p))) ∧
    (QC_LANG1.isConjunctive Al p →
      FUNCT_1.apply F p = Conj (FUNCT_1.apply F (QC_LANG1.theLeftArgumentOf Al p))
                               (FUNCT_1.apply F (QC_LANG1.theRightArgumentOf Al p))) ∧
    (QC_LANG1.isUniversal Al p →
      FUNCT_1.apply F p = Quant p (FUNCT_1.apply F (QC_LANG1.theScopeOf Al p)))

/-- `QC_LANG3:sch 1` (`QCFuncUniq`): uniqueness of structurally recursive functions on `QC-WFF(Al)`. -/
theorem sch_QCFuncUniq {Al D V F1 F2 : TarskiSet.{u}}
    {At Neg : TarskiSet.{u} → TarskiSet.{u}}
    {Conj Quant : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hA : QC_LANG1.isQCAlphabet Al) (hD : D ≠ ∅)
    (h1 : isQCRecFunc Al D V At Neg Conj Quant F1)
    (h2 : isQCRecFunc Al D V At Neg Conj Quant F2) :
    F1 = F2 := by
  have h1m := FUNCT_2.th8 h1.1 (fun h => False.elim (hD h))
  have h2m := FUNCT_2.th8 h2.1 (fun h => False.elim (hD h))
  obtain ⟨_, hf1, rfl, hdom1, _⟩ := (FUNCT_2.def2 _ _ _).mp h1m
  obtain ⟨_, hf2, rfl, hdom2, _⟩ := (FUNCT_2.def2 _ _ _).mp h2m
  apply FUNCT_1.th2 hf1 hf2 (hdom1.trans hdom2.symm)
  intro p hp
  have hpW : p ∈ QC_LANG1.QCWFF Al := hdom1 ▸ hp
  revert hpW
  refine QC_LANG1.sch_QCInd hA (P := fun p => FUNCT_1.apply F1 p = FUNCT_1.apply F2 p) ?_ ?_ ?_ ?_ ?_ p
  · intro k Q ll hk hQ hll
    have hW : QC_LANG1.predApp Q ll ∈ QC_LANG1.QCWFF Al := (QC_LANG1.th7 hA).2.1 k Q ll hk hQ hll
    have hAt : QC_LANG1.isAtomic Al (QC_LANG1.predApp Q ll) := ⟨k, Q, ll, hk, hQ, hll, rfl⟩
    exact ((h1.2 _ hW).2.1 hAt).trans ((h2.2 _ hW).2.1 hAt).symm
  · exact ((h1.2 _ (QC_LANG1.VERUM_mem hA)).1 rfl).trans ((h2.2 _ (QC_LANG1.VERUM_mem hA)).1 rfl).symm
  · intro q hq ih
    have hW := QC_LANG1.negForm_mem hA hq
    have hN : QC_LANG1.isNegative Al (QC_LANG1.negForm q) := ⟨q, hq, rfl⟩
    rw [(h1.2 _ hW).2.2.1 hN, (h2.2 _ hW).2.2.1 hN, QC_LANG2.th1 hA hq, ih]
  · intro q r hq hr ihq ihr
    have hW := QC_LANG1.conjForm_mem hA hq hr
    have hC : QC_LANG1.isConjunctive Al (QC_LANG1.conjForm q r) := ⟨q, r, hq, hr, rfl⟩
    have ⟨hl, hrt⟩ := QC_LANG2.th4 hA hq hr
    rw [(h1.2 _ hW).2.2.2.1 hC, (h2.2 _ hW).2.2.2.1 hC, hl, hrt, ihq, ihr]
  · intro x q hx hq ih
    have hW := QC_LANG1.allForm_mem hA hx hq
    have hU : QC_LANG1.isUniversal Al (QC_LANG1.allForm x q) := ⟨x, q, hx, hq, rfl⟩
    have ⟨_, hsc⟩ := QC_LANG2.th7 hA hx hq
    rw [(h1.2 _ hW).2.2.2.2 hU, (h2.2 _ hW).2.2.2.2 hU, hsc, ih]

/-- `QC_LANG3:sch 2` (`QCDefD`): existence and uniqueness of a structurally recursive value at `p`. -/
theorem sch_QCDefD {Al D V p : TarskiSet.{u}}
    {At Neg : TarskiSet.{u} → TarskiSet.{u}}
    {Conj Quant : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hA : QC_LANG1.isQCAlphabet Al) (hD : D ≠ ∅) (hp : p ∈ QC_LANG1.QCWFF Al)
    (hV : V ∈ D)
    (hAt : ∀ q, q ∈ QC_LANG1.QCWFF Al → At q ∈ D)
    (hNeg : ∀ y, y ∈ D → Neg y ∈ D)
    (hConj : ∀ y1 y2, y1 ∈ D → y2 ∈ D → Conj y1 y2 ∈ D)
    (hQuant : ∀ q y, q ∈ QC_LANG1.QCWFF Al → y ∈ D → Quant q y ∈ D) :
    (∃ d F, d ∈ D ∧ isQCRecFunc Al D V At Neg Conj Quant F ∧ d = FUNCT_1.apply F p) ∧
    (∀ x1 x2,
      (∃ F1, isQCRecFunc Al D V At Neg Conj Quant F1 ∧ x1 = FUNCT_1.apply F1 p) →
      (∃ F2, isQCRecFunc Al D V At Neg Conj Quant F2 ∧ x2 = FUNCT_1.apply F2 p) →
      x1 = x2) := by
  constructor
  · obtain ⟨F, hFof, hFV, hFreq⟩ := QC_LANG1.sch_QCFuncEx hA hD hV At Neg Conj Quant hAt hNeg hConj hQuant
    have hRec : isQCRecFunc Al D V At Neg Conj Quant F :=
      ⟨hFof, fun q hq => ⟨fun heq => heq ▸ hFV, (hFreq q hq).1, (hFreq q hq).2.1, (hFreq q hq).2.2.1, (hFreq q hq).2.2.2⟩⟩
    have hmem := FUNCT_2.th8 hFof (fun h => False.elim (hD h))
    obtain ⟨_, hFfun, rfl, hFdom, hFrng⟩ := (FUNCT_2.def2 _ _ _).mp hmem
    exact ⟨FUNCT_1.apply F p, F, hFrng _ (FUNCT_1.def3 hFfun.2 |>.mpr ⟨p, hFdom.symm ▸ hp, rfl⟩), hRec, rfl⟩
  · intro x1 x2 ⟨F1, h1, hx1⟩ ⟨F2, h2, hx2⟩
    have hEq := sch_QCFuncUniq hA hD h1 h2
    rw [hx1, hx2, hEq]

/-- `QC_LANG3:sch 3` (`QCDResult9VERUM`): evaluation at `VERUM(Al)`. -/
theorem sch_QCDResult9VERUM {Al D V : TarskiSet.{u}}
    {G At Neg : TarskiSet.{u} → TarskiSet.{u}}
    {Conj Quant : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hA : QC_LANG1.isQCAlphabet Al) (hD : D ≠ ∅)
    (hV : V ∈ D)
    (hAt : ∀ q, q ∈ QC_LANG1.QCWFF Al → At q ∈ D)
    (hNeg : ∀ y, y ∈ D → Neg y ∈ D)
    (hConj : ∀ y1 y2, y1 ∈ D → y2 ∈ D → Conj y1 y2 ∈ D)
    (hQuant : ∀ q y, q ∈ QC_LANG1.QCWFF Al → y ∈ D → Quant q y ∈ D)
    (hG : ∀ q d, q ∈ QC_LANG1.QCWFF Al → d ∈ D →
      (d = G q ↔ ∃ F, isQCRecFunc Al D V At Neg Conj Quant F ∧ d = FUNCT_1.apply F q)) :
    G (QC_LANG1.VERUM Al) = V := by
  obtain ⟨⟨d, F, hd, hRec, hEq⟩, _⟩ := sch_QCDefD hA hD (QC_LANG1.VERUM_mem hA) hV hAt hNeg hConj hQuant
  have hdG : d = G (QC_LANG1.VERUM Al) := (hG _ d (QC_LANG1.VERUM_mem hA) hd).mpr ⟨F, hRec, hEq⟩
  rw [← hdG, hEq, (hRec.2 _ (QC_LANG1.VERUM_mem hA)).1 rfl]

/-- `QC_LANG3:sch 4` (`QCDResult9atomic`): evaluation at an atomic formula. -/
theorem sch_QCDResult9atomic {Al D V p : TarskiSet.{u}}
    {G At Neg : TarskiSet.{u} → TarskiSet.{u}}
    {Conj Quant : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hA : QC_LANG1.isQCAlphabet Al) (hD : D ≠ ∅) (hp : p ∈ QC_LANG1.QCWFF Al)
    (hV : V ∈ D)
    (hAt : ∀ q, q ∈ QC_LANG1.QCWFF Al → At q ∈ D)
    (hNeg : ∀ y, y ∈ D → Neg y ∈ D)
    (hConj : ∀ y1 y2, y1 ∈ D → y2 ∈ D → Conj y1 y2 ∈ D)
    (hQuant : ∀ q y, q ∈ QC_LANG1.QCWFF Al → y ∈ D → Quant q y ∈ D)
    (hG : ∀ q d, q ∈ QC_LANG1.QCWFF Al → d ∈ D →
      (d = G q ↔ ∃ F, isQCRecFunc Al D V At Neg Conj Quant F ∧ d = FUNCT_1.apply F q))
    (hpAt : QC_LANG1.isAtomic Al p) :
    G p = At p := by
  obtain ⟨⟨d, F, hd, hRec, hEq⟩, _⟩ := sch_QCDefD hA hD hp hV hAt hNeg hConj hQuant
  have hdG : d = G p := (hG p d hp hd).mpr ⟨F, hRec, hEq⟩
  rw [← hdG, hEq, (hRec.2 p hp).2.1 hpAt]

/-- `QC_LANG3:sch 5` (`QCDResult9negative`): evaluation at a negative formula. -/
theorem sch_QCDResult9negative {Al D V p : TarskiSet.{u}}
    {G At Neg : TarskiSet.{u} → TarskiSet.{u}}
    {Conj Quant : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hA : QC_LANG1.isQCAlphabet Al) (hD : D ≠ ∅) (hp : p ∈ QC_LANG1.QCWFF Al)
    (hV : V ∈ D)
    (hAt : ∀ q, q ∈ QC_LANG1.QCWFF Al → At q ∈ D)
    (hNeg : ∀ y, y ∈ D → Neg y ∈ D)
    (hConj : ∀ y1 y2, y1 ∈ D → y2 ∈ D → Conj y1 y2 ∈ D)
    (hQuant : ∀ q y, q ∈ QC_LANG1.QCWFF Al → y ∈ D → Quant q y ∈ D)
    (hG : ∀ q d, q ∈ QC_LANG1.QCWFF Al → d ∈ D →
      (d = G q ↔ ∃ F, isQCRecFunc Al D V At Neg Conj Quant F ∧ d = FUNCT_1.apply F q))
    (hpN : QC_LANG1.isNegative Al p) :
    G p = Neg (G (QC_LANG1.theArgumentOf Al p)) := by
  have hargW := (QC_LANG1.def24 hpN).1
  obtain ⟨⟨d, F, hd, hRec, hEq⟩, _⟩ := sch_QCDefD hA hD hp hV hAt hNeg hConj hQuant
  have hmem := FUNCT_2.th8 hRec.1 (fun h => False.elim (hD h))
  obtain ⟨_, hFfun, rfl, hFdom, hFrng⟩ := (FUNCT_2.def2 _ _ _).mp hmem
  have hd1D : FUNCT_1.apply F (QC_LANG1.theArgumentOf Al p) ∈ D :=
    hFrng _ (FUNCT_1.def3 hFfun.2 |>.mpr ⟨_, hFdom.symm ▸ hargW, rfl⟩)
  have hdG : d = G p := (hG p d hp hd).mpr ⟨F, hRec, hEq⟩
  have hd1G : FUNCT_1.apply F (QC_LANG1.theArgumentOf Al p) = G (QC_LANG1.theArgumentOf Al p) :=
    (hG _ _ hargW hd1D).mpr ⟨F, hRec, rfl⟩
  rw [← hdG, hEq, (hRec.2 p hp).2.2.1 hpN, hd1G]

/-- `QC_LANG3:sch 6` (`QCDResult9conjunctive`): evaluation at a conjunctive formula. -/
theorem sch_QCDResult9conjunctive {Al D V p : TarskiSet.{u}}
    {G At Neg : TarskiSet.{u} → TarskiSet.{u}}
    {Conj Quant : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hA : QC_LANG1.isQCAlphabet Al) (hD : D ≠ ∅) (hp : p ∈ QC_LANG1.QCWFF Al)
    (hV : V ∈ D)
    (hAt : ∀ q, q ∈ QC_LANG1.QCWFF Al → At q ∈ D)
    (hNeg : ∀ y, y ∈ D → Neg y ∈ D)
    (hConj : ∀ y1 y2, y1 ∈ D → y2 ∈ D → Conj y1 y2 ∈ D)
    (hQuant : ∀ q y, q ∈ QC_LANG1.QCWFF Al → y ∈ D → Quant q y ∈ D)
    (hG : ∀ q d, q ∈ QC_LANG1.QCWFF Al → d ∈ D →
      (d = G q ↔ ∃ F, isQCRecFunc Al D V At Neg Conj Quant F ∧ d = FUNCT_1.apply F q))
    (hpC : QC_LANG1.isConjunctive Al p) :
    G p = Conj (G (QC_LANG1.theLeftArgumentOf Al p)) (G (QC_LANG1.theRightArgumentOf Al p)) := by
  have ⟨hlW, hrW, _⟩ := QC_LANG1.def25_26 hpC
  obtain ⟨⟨d, F, hd, hRec, hEq⟩, _⟩ := sch_QCDefD hA hD hp hV hAt hNeg hConj hQuant
  have hmem := FUNCT_2.th8 hRec.1 (fun h => False.elim (hD h))
  obtain ⟨_, hFfun, rfl, hFdom, hFrng⟩ := (FUNCT_2.def2 _ _ _).mp hmem
  have hlD : FUNCT_1.apply F (QC_LANG1.theLeftArgumentOf Al p) ∈ D :=
    hFrng _ (FUNCT_1.def3 hFfun.2 |>.mpr ⟨_, hFdom.symm ▸ hlW, rfl⟩)
  have hrD : FUNCT_1.apply F (QC_LANG1.theRightArgumentOf Al p) ∈ D :=
    hFrng _ (FUNCT_1.def3 hFfun.2 |>.mpr ⟨_, hFdom.symm ▸ hrW, rfl⟩)
  have hdG : d = G p := (hG p d hp hd).mpr ⟨F, hRec, hEq⟩
  have hlG : FUNCT_1.apply F (QC_LANG1.theLeftArgumentOf Al p) = G (QC_LANG1.theLeftArgumentOf Al p) :=
    (hG _ _ hlW hlD).mpr ⟨F, hRec, rfl⟩
  have hrG : FUNCT_1.apply F (QC_LANG1.theRightArgumentOf Al p) = G (QC_LANG1.theRightArgumentOf Al p) :=
    (hG _ _ hrW hrD).mpr ⟨F, hRec, rfl⟩
  rw [← hdG, hEq, (hRec.2 p hp).2.2.2.1 hpC, hlG, hrG]

/-- `QC_LANG3:sch 7` (`QCDResult9universal`): evaluation at a universal formula. -/
theorem sch_QCDResult9universal {Al D V p : TarskiSet.{u}}
    {G At Neg : TarskiSet.{u} → TarskiSet.{u}}
    {Conj Quant : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hA : QC_LANG1.isQCAlphabet Al) (hD : D ≠ ∅) (hp : p ∈ QC_LANG1.QCWFF Al)
    (hV : V ∈ D)
    (hAt : ∀ q, q ∈ QC_LANG1.QCWFF Al → At q ∈ D)
    (hNeg : ∀ y, y ∈ D → Neg y ∈ D)
    (hConj : ∀ y1 y2, y1 ∈ D → y2 ∈ D → Conj y1 y2 ∈ D)
    (hQuant : ∀ q y, q ∈ QC_LANG1.QCWFF Al → y ∈ D → Quant q y ∈ D)
    (hG : ∀ q d, q ∈ QC_LANG1.QCWFF Al → d ∈ D →
      (d = G q ↔ ∃ F, isQCRecFunc Al D V At Neg Conj Quant F ∧ d = FUNCT_1.apply F q))
    (hpU : QC_LANG1.isUniversal Al p) :
    G p = Quant p (G (QC_LANG1.theScopeOf Al p)) := by
  have ⟨_, hsW, _⟩ := QC_LANG1.def27_28 hpU
  obtain ⟨⟨d, F, hd, hRec, hEq⟩, _⟩ := sch_QCDefD hA hD hp hV hAt hNeg hConj hQuant
  have hmem := FUNCT_2.th8 hRec.1 (fun h => False.elim (hD h))
  obtain ⟨_, hFfun, rfl, hFdom, hFrng⟩ := (FUNCT_2.def2 _ _ _).mp hmem
  have hsD : FUNCT_1.apply F (QC_LANG1.theScopeOf Al p) ∈ D :=
    hFrng _ (FUNCT_1.def3 hFfun.2 |>.mpr ⟨_, hFdom.symm ▸ hsW, rfl⟩)
  have hdG : d = G p := (hG p d hp hd).mpr ⟨F, hRec, hEq⟩
  have hsG : FUNCT_1.apply F (QC_LANG1.theScopeOf Al p) = G (QC_LANG1.theScopeOf Al p) :=
    (hG _ _ hsW hsD).mpr ⟨F, hRec, rfl⟩
  rw [← hdG, hEq, (hRec.2 p hp).2.2.2.2 hpU, hsG]

-- ============================================================================
-- Section 2: variables_in, still_not-bound_in, and closed formulas (Def1, Th1-Th29)
-- ============================================================================

/-- `QC_LANG3:1` (unlabeled): `P ∈ QC-pred_symbols(A) → P ∈ (the_arity_of P)-ary_QC-pred_symbols(A)`. -/
theorem th1 {A P : TarskiSet.{u}} (hP : P ∈ QC_LANG1.QCPredSymbols A) :
    P ∈ QC_LANG1.karyQCPredSymbols (QC_LANG1.theArityOf P) A :=
  QC_LANG1.mem_karyQCPredSymbols.mpr ⟨hP, rfl⟩

/-- `QC_LANG3:def 1` (`Def1`): `variables_in(l, V) = { l.k | 1 ≤ k ≤ len l ∧ l.k ∈ V }`. -/
noncomputable def variablesIn (l V : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation V
    (fun x => ∃ k, ORDINAL1.isNatural k ∧ QC_LANG1.num1 ≤ᵉ k ∧ k ≤ᵉ FINSEQ_1.len l ∧ x = FUNCT_1.apply l k))

theorem mem_variablesIn {l V x : TarskiSet.{u}} :
    x ∈ variablesIn l V ↔
      x ∈ V ∧ ∃ k, ORDINAL1.isNatural k ∧ QC_LANG1.num1 ≤ᵉ k ∧ k ≤ᵉ FINSEQ_1.len l ∧ x = FUNCT_1.apply l k := by
  unfold variablesIn
  exact Classical.choose_spec (XBOOLE_0.sch_separation V
    (fun x => ∃ k, ORDINAL1.isNatural k ∧ QC_LANG1.num1 ≤ᵉ k ∧ k ≤ᵉ FINSEQ_1.len l ∧ x = FUNCT_1.apply l k)) x

theorem variablesIn_subset (l V : TarskiSet.{u}) : variablesIn l V ⊆ V :=
  fun _ hx => (mem_variablesIn.mp hx).1

/-- `QC_LANG3:2` (unlabeled): `still_not-bound_in l = variables_in(l, bound_QC-variables(A))`. -/
theorem th2 (A l : TarskiSet.{u}) :
    QC_LANG1.stillNotBoundInList A l = variablesIn l (QC_LANG1.boundQCVariables A) :=
  TARSKI.th1 fun x => by
    rw [QC_LANG1.mem_stillNotBoundInList, mem_variablesIn]

/-- `QC_LANG3:3` (`Th3`): `still_not-bound_in VERUM(A) = ∅`. -/
theorem th3 {A : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    QC_LANG1.stillNotBoundIn A (QC_LANG1.VERUM A) = ∅ :=
  (QC_LANG1.def30 hA).1

/-- `QC_LANG3:4` (`Th4`): `p is atomic → still_not-bound_in p = still_not-bound_in (the_arguments_of p)`. -/
theorem th4 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hAt : QC_LANG1.isAtomic A p) :
    QC_LANG1.stillNotBoundIn A p = QC_LANG1.stillNotBoundInList A (QC_LANG1.theArgumentsOf A p) :=
  ((QC_LANG1.def30 hA).2 p hp).2.1 hAt

/-- `QC_LANG3:5` (unlabeled): `still_not-bound_in (P!l) = still_not-bound_in l`. -/
theorem th5 {A k P l : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hk : ORDINAL1.isNatural k) (hP : P ∈ QC_LANG1.karyQCPredSymbols k A)
    (hl : QC_LANG1.isQCVariableList k A l) :
    QC_LANG1.stillNotBoundIn A (QC_LANG1.predApp P l) = QC_LANG1.stillNotBoundInList A l := by
  have hW : QC_LANG1.predApp P l ∈ QC_LANG1.QCWFF A := (QC_LANG1.th7 hA).2.1 k P l hk hP hl
  have hAt : QC_LANG1.isAtomic A (QC_LANG1.predApp P l) := ⟨k, P, l, hk, hP, hl, rfl⟩
  rw [th4 hA hW hAt, QC_LANG1.def23_uniq hk hP hl]

/-- `QC_LANG3:6` (`Th6`): `p is negative → still_not-bound_in p = still_not-bound_in (the_argument_of p)`. -/
theorem th6 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hNeg : QC_LANG1.isNegative A p) :
    QC_LANG1.stillNotBoundIn A p = QC_LANG1.stillNotBoundIn A (QC_LANG1.theArgumentOf A p) :=
  ((QC_LANG1.def30 hA).2 p hp).2.2.1 hNeg

/-- `QC_LANG3:7` (`Th7`): `still_not-bound_in ('not' p) = still_not-bound_in p`. -/
theorem th7 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ QC_LANG1.QCWFF A) :
    QC_LANG1.stillNotBoundIn A (QC_LANG1.negForm p) = QC_LANG1.stillNotBoundIn A p := by
  rw [th6 hA (QC_LANG1.negForm_mem hA hp) ⟨p, hp, rfl⟩, QC_LANG2.th1 hA hp]

/-- `QC_LANG3:8` (`Th8`): `still_not-bound_in FALSUM(A) = ∅`. -/
theorem th8 {A : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    QC_LANG1.stillNotBoundIn A (QC_LANG2.FALSUM A) = ∅ := by
  rw [QC_LANG2.FALSUM, th7 hA (QC_LANG1.VERUM_mem hA), th3 hA]

/-- `QC_LANG3:9` (`Th9`): `p is conjunctive → still_not-bound_in p = still_not-bound_in left(p) ∪ still_not-bound_in right(p)`. -/
theorem th9 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hConj : QC_LANG1.isConjunctive A p) :
    QC_LANG1.stillNotBoundIn A p =
      XBOOLE_0.unionSet (QC_LANG1.stillNotBoundIn A (QC_LANG1.theLeftArgumentOf A p))
                        (QC_LANG1.stillNotBoundIn A (QC_LANG1.theRightArgumentOf A p)) :=
  ((QC_LANG1.def30 hA).2 p hp).2.2.2.1 hConj

/-- `QC_LANG3:10` (`Th10`): `still_not-bound_in (p '&' q) = still_not-bound_in p ∪ still_not-bound_in q`. -/
theorem th10 {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    QC_LANG1.stillNotBoundIn A (QC_LANG1.conjForm p q) =
      XBOOLE_0.unionSet (QC_LANG1.stillNotBoundIn A p) (QC_LANG1.stillNotBoundIn A q) := by
  have ⟨hl, hr⟩ := QC_LANG2.th4 hA hp hq
  rw [th9 hA (QC_LANG1.conjForm_mem hA hp hq) ⟨p, q, hp, hq, rfl⟩, hl, hr]

/-- `QC_LANG3:11` (`Th11`): `p is universal → still_not-bound_in p = still_not-bound_in (scope p) \ {bound_in p}`. -/
theorem th11 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hUniv : QC_LANG1.isUniversal A p) :
    QC_LANG1.stillNotBoundIn A p =
      XBOOLE_0.sdiffSet (QC_LANG1.stillNotBoundIn A (QC_LANG1.theScopeOf A p))
                        (TARSKI.singleton (QC_LANG1.boundIn A p)) :=
  ((QC_LANG1.def30 hA).2 p hp).2.2.2.2 hUniv

/-- `QC_LANG3:12` (`Th12`): `still_not-bound_in All(x, p) = still_not-bound_in p \ {x}`. -/
theorem th12 {A x p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) :
    QC_LANG1.stillNotBoundIn A (QC_LANG1.allForm x p) =
      XBOOLE_0.sdiffSet (QC_LANG1.stillNotBoundIn A p) (TARSKI.singleton x) := by
  have ⟨hb, hsc⟩ := QC_LANG2.th7 hA hx hp
  rw [th11 hA (QC_LANG1.allForm_mem hA hx hp) ⟨x, p, hx, hp, rfl⟩, hb, hsc]

/-- `QC_LANG3:13` (`Th13`): `p is disjunctive → still_not-bound_in p = left_disjunct ∪ right_disjunct`. -/
theorem th13 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hd : QC_LANG2.isDisjunctive A p) :
    QC_LANG1.stillNotBoundIn A p =
      XBOOLE_0.unionSet (QC_LANG1.stillNotBoundIn A (QC_LANG2.theLeftDisjunctOf A p))
                        (QC_LANG1.stillNotBoundIn A (QC_LANG2.theRightDisjunctOf A p)) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := hd
  have ⟨hl, hr, _⟩ := QC_LANG2.th29 hA hF hG
  rw [hl, hr, QC_LANG2.orForm, th7 hA (QC_LANG1.conjForm_mem hA (QC_LANG1.negForm_mem hA hF) (QC_LANG1.negForm_mem hA hG)),
      th10 hA (QC_LANG1.negForm_mem hA hF) (QC_LANG1.negForm_mem hA hG), th7 hA hF, th7 hA hG]

/-- `QC_LANG3:14` (unlabeled): `still_not-bound_in (p 'or' q) = still_not-bound_in p ∪ still_not-bound_in q`. -/
theorem th14 {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    QC_LANG1.stillNotBoundIn A (QC_LANG2.orForm p q) =
      XBOOLE_0.unionSet (QC_LANG1.stillNotBoundIn A p) (QC_LANG1.stillNotBoundIn A q) := by
  have ⟨hl, hr, _⟩ := QC_LANG2.th29 hA hp hq
  have := th13 hA ⟨p, q, hp, hq, rfl⟩; rwa [hl, hr] at this

/-- `QC_LANG3:15` (`Th15`): `p is conditional → still_not-bound_in p = antecedent ∪ consequent`. -/
theorem th15 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hc : QC_LANG2.isConditional A p) :
    QC_LANG1.stillNotBoundIn A p =
      XBOOLE_0.unionSet (QC_LANG1.stillNotBoundIn A (QC_LANG2.theAntecedentOf A p))
                        (QC_LANG1.stillNotBoundIn A (QC_LANG2.theConsequentOf A p)) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := hc
  have ⟨ha, hco, _⟩ := QC_LANG2.th30 hA hF hG
  rw [ha, hco, QC_LANG2.impForm, th7 hA (QC_LANG1.conjForm_mem hA hF (QC_LANG1.negForm_mem hA hG)),
      th10 hA hF (QC_LANG1.negForm_mem hA hG), th7 hA hG]

/-- `QC_LANG3:16` (`Th16`): `still_not-bound_in (p => q) = still_not-bound_in p ∪ still_not-bound_in q`. -/
theorem th16 {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    QC_LANG1.stillNotBoundIn A (QC_LANG2.impForm p q) =
      XBOOLE_0.unionSet (QC_LANG1.stillNotBoundIn A p) (QC_LANG1.stillNotBoundIn A q) := by
  have ⟨ha, hco, _⟩ := QC_LANG2.th30 hA hp hq
  have := th15 hA ⟨p, q, hp, hq, rfl⟩; rwa [ha, hco] at this

/-- `QC_LANG3:17` (`Th17`): `p is biconditional → still_not-bound_in p = left_side ∪ right_side`. -/
theorem th17 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hb : QC_LANG2.isBiconditional A p) :
    QC_LANG1.stillNotBoundIn A p =
      XBOOLE_0.unionSet (QC_LANG1.stillNotBoundIn A (QC_LANG2.theLeftSideOf A p))
                        (QC_LANG1.stillNotBoundIn A (QC_LANG2.theRightSideOf A p)) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := hb
  have ⟨hl, hr, _, _⟩ := QC_LANG2.th31 hA hF hG
  rw [hl, hr, QC_LANG2.iffForm, th10 hA (QC_LANG2.impForm_mem hA hF hG) (QC_LANG2.impForm_mem hA hG hF),
      th16 hA hF hG, th16 hA hG hF]
  exact TARSKI.th1 fun x => by
    simp only [XBOOLE_0.unionSet_iff]
    constructor
    · rintro ((h | h) | (h | h))
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr h
      · exact Or.inl h
    · exact Or.inl

/-- `QC_LANG3:18` (unlabeled): `still_not-bound_in (p <=> q) = still_not-bound_in p ∪ still_not-bound_in q`. -/
theorem th18 {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    QC_LANG1.stillNotBoundIn A (QC_LANG2.iffForm p q) =
      XBOOLE_0.unionSet (QC_LANG1.stillNotBoundIn A p) (QC_LANG1.stillNotBoundIn A q) := by
  have ⟨hl, hr, _, _⟩ := QC_LANG2.th31 hA hp hq
  have := th17 hA ⟨p, q, hp, hq, rfl⟩; rwa [hl, hr] at this

/-- `QC_LANG3:19` (`Th19`): `still_not-bound_in Ex(x, p) = still_not-bound_in p \ {x}`. -/
theorem th19 {A x p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) :
    QC_LANG1.stillNotBoundIn A (QC_LANG2.exForm x p) =
      XBOOLE_0.sdiffSet (QC_LANG1.stillNotBoundIn A p) (TARSKI.singleton x) := by
  rw [QC_LANG2.exForm, th7 hA (QC_LANG1.allForm_mem hA hx (QC_LANG1.negForm_mem hA hp)),
      th12 hA hx (QC_LANG1.negForm_mem hA hp), th7 hA hp]


private theorem union_eq_empty_iff (X Y : TarskiSet.{u}) :
    (X = ∅ ∧ Y = ∅) ↔ XBOOLE_0.unionSet X Y = ∅ := by
  constructor
  · rintro ⟨rfl, rfl⟩; exact TARSKI.th1 fun z => by rw [XBOOLE_0.unionSet_iff]; exact ⟨fun h => h.elim id id, Or.inl⟩
  · intro h
    exact ⟨TARSKI.th1 fun z => ⟨fun hz => h ▸ (XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inl hz), False.elim ∘ (XBOOLE_0.empty_iff z).mp⟩,
           TARSKI.th1 fun z => ⟨fun hz => h ▸ (XBOOLE_0.unionSet_iff _ _ _).mpr (Or.inr hz), False.elim ∘ (XBOOLE_0.empty_iff z).mp⟩⟩

private theorem sdiff_eq_empty_iff (X Y : TarskiSet.{u}) :
    XBOOLE_0.sdiffSet X Y = ∅ ↔ X ⊆ Y := by
  constructor
  · intro h z hz
    exact Classical.byContradiction fun hzY =>
      (XBOOLE_0.empty_iff z).mp (h ▸ (XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨hz, hzY⟩)
  · intro h
    exact TARSKI.th1 fun z =>
      ⟨fun hz => by have ⟨hzX, hzY⟩ := (XBOOLE_0.sdiffSet_iff _ _ _).mp hz; exact False.elim (hzY (h z hzX)),
       False.elim ∘ (XBOOLE_0.empty_iff z).mp⟩

/-- `QC_LANG3:20` (unlabeled): `VERUM(A) is closed ∧ FALSUM(A) is closed`. -/
theorem th20 {A : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    QC_LANG1.isClosed A (QC_LANG1.VERUM A) ∧ QC_LANG1.isClosed A (QC_LANG2.FALSUM A) :=
  ⟨th3 hA, th8 hA⟩

/-- `QC_LANG3:21` (`Th21`): `p is closed ↔ 'not' p is closed`. -/
theorem th21 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ QC_LANG1.QCWFF A) :
    QC_LANG1.isClosed A p ↔ QC_LANG1.isClosed A (QC_LANG1.negForm p) := by
  unfold QC_LANG1.isClosed; rw [th7 hA hp]

/-- `QC_LANG3:22` (`Th22`): `p is closed ∧ q is closed ↔ p '&' q is closed`. -/
theorem th22 {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    (QC_LANG1.isClosed A p ∧ QC_LANG1.isClosed A q) ↔ QC_LANG1.isClosed A (QC_LANG1.conjForm p q) := by
  unfold QC_LANG1.isClosed; rw [th10 hA hp hq, union_eq_empty_iff]

/-- `QC_LANG3:23` (`Th23`): `All(x, p) is closed ↔ still_not-bound_in p ⊆ {x}`. -/
theorem th23 {A x p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) :
    QC_LANG1.isClosed A (QC_LANG1.allForm x p) ↔
      QC_LANG1.stillNotBoundIn A p ⊆ TARSKI.singleton x := by
  unfold QC_LANG1.isClosed; rw [th12 hA hx hp, sdiff_eq_empty_iff]

/-- `QC_LANG3:24` (unlabeled): `p is closed → All(x, p) is closed`. -/
theorem th24 {A x p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A)
    (hc : QC_LANG1.isClosed A p) : QC_LANG1.isClosed A (QC_LANG1.allForm x p) :=
  (th23 hA hx hp).mpr (hc ▸ XBOOLE_1.th2)

/-- `QC_LANG3:25` (unlabeled): `p is closed ∧ q is closed ↔ p 'or' q is closed`. -/
theorem th25 {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    (QC_LANG1.isClosed A p ∧ QC_LANG1.isClosed A q) ↔ QC_LANG1.isClosed A (QC_LANG2.orForm p q) := by
  unfold QC_LANG1.isClosed; rw [th14 hA hp hq, union_eq_empty_iff]

/-- `QC_LANG3:26` (`Th26`): `p is closed ∧ q is closed ↔ p => q is closed`. -/
theorem th26 {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    (QC_LANG1.isClosed A p ∧ QC_LANG1.isClosed A q) ↔ QC_LANG1.isClosed A (QC_LANG2.impForm p q) := by
  unfold QC_LANG1.isClosed; rw [th16 hA hp hq, union_eq_empty_iff]

/-- `QC_LANG3:27` (unlabeled): `p is closed ∧ q is closed ↔ p <=> q is closed`. -/
theorem th27 {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    (QC_LANG1.isClosed A p ∧ QC_LANG1.isClosed A q) ↔ QC_LANG1.isClosed A (QC_LANG2.iffForm p q) := by
  unfold QC_LANG1.isClosed; rw [th18 hA hp hq, union_eq_empty_iff]

/-- `QC_LANG3:28` (unlabeled): `Ex(x, p) is closed ↔ still_not-bound_in p ⊆ {x}`. -/
theorem th28 {A x p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) :
    QC_LANG1.isClosed A (QC_LANG2.exForm x p) ↔
      QC_LANG1.stillNotBoundIn A p ⊆ TARSKI.singleton x := by
  unfold QC_LANG1.isClosed; rw [th19 hA hx hp, sdiff_eq_empty_iff]

/-- `QC_LANG3:29` (unlabeled): `p is closed → Ex(x, p) is closed`. -/
theorem th29 {A x p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A)
    (hc : QC_LANG1.isClosed A p) : QC_LANG1.isClosed A (QC_LANG2.exForm x p) :=
  (th28 hA hx hp).mpr (hc ▸ XBOOLE_1.th2)

-- ============================================================================
-- Section 3: Variable constructors & disjointness (Def2-Def3, Th30-Th34)
-- ============================================================================

/-- `QC_LANG3:def 2` (`Def2`): `x.s = [4, s]` for `s ∈ QC-symbols(A)`. -/
noncomputable def boundVarOfSym (s : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.pair QC_LANG1.num4 s

theorem boundVarOfSym_mem {A s : TarskiSet.{u}} (hs : s ∈ QC_LANG1.QCSymbols A) :
    boundVarOfSym s ∈ QC_LANG1.boundQCVariables A :=
  (ZFMISC_1.def2 _ _ _).mpr ⟨QC_LANG1.num4, s, (TARSKI.def1 _ _).mpr rfl, hs, rfl⟩

/-- `QC_LANG3:30` (unlabeled): `x ∈ bound_QC-variables(A) → ∃ t ∈ QC-symbols(A), x.t = x`. -/
theorem th30 {A x : TarskiSet.{u}} (hx : x ∈ QC_LANG1.boundQCVariables A) :
    ∃ t, t ∈ QC_LANG1.QCSymbols A ∧ boundVarOfSym t = x := by
  obtain ⟨i, t, hi, ht, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hx
  rw [(TARSKI.def1 _ _).mp hi]; exact ⟨t, ht, rfl⟩

/-- `QC_LANG3:def 3` (`Def3`): `(A)a.k = [6, k]` for `k ∈ NAT`. -/
noncomputable def freeVarOfNat (k : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.pair QC_LANG1.num6 k

theorem freeVarOfNat_mem {A k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    freeVarOfNat k ∈ QC_LANG1.freeQCVariables A :=
  (ZFMISC_1.def2 _ _ _).mpr ⟨QC_LANG1.num6, k, (TARSKI.def1 _ _).mpr rfl, (ORDINAL1.def12 _).mp hk, rfl⟩

/-- `QC_LANG3:31` (unlabeled): `a ∈ free_QC-variables(A) → ∃ i ∈ NAT, (A)a.i = a`. -/
theorem th31 {A a : TarskiSet.{u}} (ha : a ∈ QC_LANG1.freeQCVariables A) :
    ∃ i, ORDINAL1.isNatural i ∧ freeVarOfNat i = a := by
  obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp ha
  rw [(TARSKI.def1 _ _).mp hx]; exact ⟨y, (ORDINAL1.def12 _).mpr hy, rfl⟩

private theorem num4_ne_num5 : (QC_LANG1.num4 : TarskiSet.{u}) ≠ QC_LANG1.num5 := fun h => by
  have hm : (QC_LANG1.num4 : TarskiSet.{u}) ∈ QC_LANG1.num5 := by unfold QC_LANG1.num4 QC_LANG1.num5 ZF_LANG.num4 ZF_LANG.num5; exact ORDINAL1.th6 _
  rw [h] at hm; exact ORDINAL1.th5 hm (fun _ h => h)

private theorem num5_ne_num6 : (QC_LANG1.num5 : TarskiSet.{u}) ≠ QC_LANG1.num6 := fun h => by
  have hm : (QC_LANG1.num5 : TarskiSet.{u}) ∈ QC_LANG1.num6 := by unfold QC_LANG1.num6; exact ORDINAL1.th6 _
  rw [h] at hm; exact ORDINAL1.th5 hm (fun _ h => h)

private theorem num4_ne_num6 : (QC_LANG1.num4 : TarskiSet.{u}) ≠ QC_LANG1.num6 := fun h => by
  have h45 : (QC_LANG1.num4 : TarskiSet.{u}) ∈ QC_LANG1.num5 := by unfold QC_LANG1.num4 QC_LANG1.num5 ZF_LANG.num4 ZF_LANG.num5; exact ORDINAL1.th6 _
  have h56 : (QC_LANG1.num5 : TarskiSet.{u}) ∈ QC_LANG1.num6 := by unfold QC_LANG1.num6; exact ORDINAL1.th6 _
  have h6O : ORDINAL1.isOrdinal (QC_LANG1.num6 : TarskiSet.{u}) := ORDINAL1.natural_isOrdinal QC_LANG1.num6_isNat
  have h46 : (QC_LANG1.num4 : TarskiSet.{u}) ∈ QC_LANG1.num6 := h6O.1 _ h56 _ h45
  rw [h] at h46; exact ORDINAL1.th5 h46 (fun _ h => h)

/-- `QC_LANG3:32` (unlabeled): fixed and free QC-variables are disjoint. -/
theorem th32 {A c a : TarskiSet.{u}}
    (hc : c ∈ QC_LANG1.fixedQCVariables A) (ha : a ∈ QC_LANG1.freeQCVariables A) : c ≠ a := by
  obtain ⟨i1, y1, hi1, _, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hc
  obtain ⟨i2, y2, hi2, _, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp ha
  rw [(TARSKI.def1 _ _).mp hi1, (TARSKI.def1 _ _).mp hi2]
  intro heq; exact num5_ne_num6 (XTUPLE_0.th1 heq).1

/-- `QC_LANG3:33` (unlabeled): fixed and bound QC-variables are disjoint. -/
theorem th33 {A c x : TarskiSet.{u}}
    (hc : c ∈ QC_LANG1.fixedQCVariables A) (hx : x ∈ QC_LANG1.boundQCVariables A) : c ≠ x := by
  obtain ⟨i1, y1, hi1, _, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hc
  obtain ⟨i2, y2, hi2, _, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hx
  rw [(TARSKI.def1 _ _).mp hi1, (TARSKI.def1 _ _).mp hi2]
  intro heq; exact num4_ne_num5 (XTUPLE_0.th1 heq).1.symm

/-- `QC_LANG3:34` (unlabeled): free and bound QC-variables are disjoint. -/
theorem th34 {A a x : TarskiSet.{u}}
    (ha : a ∈ QC_LANG1.freeQCVariables A) (hx : x ∈ QC_LANG1.boundQCVariables A) : a ≠ x := by
  obtain ⟨i1, y1, hi1, _, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp ha
  obtain ⟨i2, y2, hi2, _, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hx
  rw [(TARSKI.def1 _ _).mp hi1, (TARSKI.def1 _ _).mp hi2]
  intro heq; exact num4_ne_num6 (XTUPLE_0.th1 heq).1.symm

-- ============================================================================
-- Section 4: Vars(p, V), Free p, Fixed p (Def4-Def6, Th35-Th72)
-- ============================================================================

theorem vars_func_exists {A V : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    ∃ F, isQCRecFunc A (ZFMISC_1.bool V) ∅
      (fun q => variablesIn (QC_LANG1.theArgumentsOf A q) V)
      (fun d => d)
      (fun d1 d2 => XBOOLE_0.unionSet d1 d2)
      (fun _ d => d) F := by
  have hDne : ZFMISC_1.bool V ≠ ∅ :=
    fun h0 => (XBOOLE_0.empty_iff ∅).mp (h0 ▸ (ZFMISC_1.def1 V ∅).mpr XBOOLE_1.th2)
  obtain ⟨F, hFof, hFV, hFreq⟩ := QC_LANG1.sch_QCFuncEx hA hDne
    ((ZFMISC_1.def1 V ∅).mpr XBOOLE_1.th2)
    (fun q => variablesIn (QC_LANG1.theArgumentsOf A q) V)
    (fun d => d)
    (fun d1 d2 => XBOOLE_0.unionSet d1 d2)
    (fun _ d => d)
    (fun q _ => (ZFMISC_1.def1 V _).mpr (variablesIn_subset _ V))
    (fun _ hd => hd)
    (fun d1 d2 h1 h2 => (ZFMISC_1.def1 V _).mpr (XBOOLE_1.th8 ((ZFMISC_1.def1 V d1).mp h1) ((ZFMISC_1.def1 V d2).mp h2)))
    (fun _ _ _ hd => hd)
  exact ⟨F, hFof, fun q hq => ⟨fun heq => heq ▸ hFV, (hFreq q hq).1, (hFreq q hq).2.1, (hFreq q hq).2.2.1, (hFreq q hq).2.2.2⟩⟩

/-- `QC_LANG3:def 4` (`Def4`): `Vars(p, V)`, the subset of variables in `V` occurring in `p`. -/
noncomputable def Vars (A p V : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : QC_LANG1.isQCAlphabet A then FUNCT_1.apply (Classical.choose (vars_func_exists (V := V) h)) p else ∅

theorem def4 {A V : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    Vars A (QC_LANG1.VERUM A) V = ∅ ∧
    ∀ p, p ∈ QC_LANG1.QCWFF A →
      Vars A p V ⊆ V ∧
      (QC_LANG1.isAtomic A p → Vars A p V = variablesIn (QC_LANG1.theArgumentsOf A p) V) ∧
      (QC_LANG1.isNegative A p → Vars A p V = Vars A (QC_LANG1.theArgumentOf A p) V) ∧
      (QC_LANG1.isConjunctive A p →
        Vars A p V = XBOOLE_0.unionSet (Vars A (QC_LANG1.theLeftArgumentOf A p) V)
                                       (Vars A (QC_LANG1.theRightArgumentOf A p) V)) ∧
      (QC_LANG1.isUniversal A p → Vars A p V = Vars A (QC_LANG1.theScopeOf A p) V) := by
  classical
  have hspec := Classical.choose_spec (vars_func_exists (V := V) hA)
  have hDne : ZFMISC_1.bool V ≠ ∅ :=
    fun h0 => (XBOOLE_0.empty_iff ∅).mp (h0 ▸ (ZFMISC_1.def1 V ∅).mpr XBOOLE_1.th2)
  have hmem := FUNCT_2.th8 hspec.1 (fun h => False.elim (hDne h))
  obtain ⟨_, hFfun, rfl, hFdom, hFrng⟩ := (FUNCT_2.def2 _ _ _).mp hmem
  have hEq : ∀ q, Vars A q V = FUNCT_1.apply (Classical.choose (vars_func_exists (V := V) hA)) q := fun q => by
    unfold Vars; exact dite_eq_left hA
  refine ⟨(hEq _).trans ((hspec.2 _ (QC_LANG1.VERUM_mem hA)).1 rfl), fun p hp => ?_⟩
  have hsub : Vars A p V ⊆ V := by
    rw [hEq p]
    exact (ZFMISC_1.def1 V _).mp (hFrng _ (FUNCT_1.def3 hFfun.2 |>.mpr ⟨p, hFdom.symm ▸ hp, rfl⟩))
  exact ⟨hsub,
    fun hAt => (hEq p).trans ((hspec.2 p hp).2.1 hAt),
    fun hN => (hEq p).trans (((hspec.2 p hp).2.2.1 hN).trans (hEq _).symm),
    fun hC => (hEq p).trans (((hspec.2 p hp).2.2.2.1 hC).trans (by rw [hEq, hEq])),
    fun hU => (hEq p).trans (((hspec.2 p hp).2.2.2.2 hU).trans (hEq _).symm)⟩

/-- `QC_LANG3:35` (unlabeled): `Vars(VERUM(A), V) = ∅`. -/
theorem th35 {A V : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    Vars A (QC_LANG1.VERUM A) V = ∅ := (def4 hA).1

/-- `QC_LANG3:36` (`Th36`): `p is atomic → Vars(p, V) = variables_in(the_arguments_of p, V)`. -/
theorem th36 {A p V : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hAt : QC_LANG1.isAtomic A p) :
    Vars A p V = variablesIn (QC_LANG1.theArgumentsOf A p) V :=
  ((def4 hA).2 p hp).2.1 hAt

/-- `QC_LANG3:37` (`Th37`): `Vars(P!l, V) = variables_in(l, V)`. -/
theorem th37 {A k P l V : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hk : ORDINAL1.isNatural k) (hP : P ∈ QC_LANG1.karyQCPredSymbols k A)
    (hl : QC_LANG1.isQCVariableList k A l) :
    Vars A (QC_LANG1.predApp P l) V = variablesIn l V := by
  have hW : QC_LANG1.predApp P l ∈ QC_LANG1.QCWFF A := (QC_LANG1.th7 hA).2.1 k P l hk hP hl
  rw [th36 hA hW ⟨k, P, l, hk, hP, hl, rfl⟩, QC_LANG1.def23_uniq hk hP hl]

/-- `QC_LANG3:38` (unlabeled): `p is negative → Vars(p, V) = Vars(the_argument_of p, V)`. -/
theorem th38 {A p V : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hN : QC_LANG1.isNegative A p) :
    Vars A p V = Vars A (QC_LANG1.theArgumentOf A p) V :=
  ((def4 hA).2 p hp).2.2.1 hN

/-- `QC_LANG3:39` (`Th39`): `Vars('not' p, V) = Vars(p, V)`. -/
theorem th39 {A p V : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ QC_LANG1.QCWFF A) :
    Vars A (QC_LANG1.negForm p) V = Vars A p V := by
  rw [th38 hA (QC_LANG1.negForm_mem hA hp) ⟨p, hp, rfl⟩, QC_LANG2.th1 hA hp]

/-- `QC_LANG3:40` (`Th40`): `Vars(FALSUM(A), V) = ∅`. -/
theorem th40 {A V : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    Vars A (QC_LANG2.FALSUM A) V = ∅ := by
  rw [QC_LANG2.FALSUM, th39 hA (QC_LANG1.VERUM_mem hA), th35 hA]

/-- `QC_LANG3:41` (unlabeled): `p is conjunctive → Vars(p, V) = Vars(left(p), V) ∪ Vars(right(p), V)`. -/
theorem th41 {A p V : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hC : QC_LANG1.isConjunctive A p) :
    Vars A p V = XBOOLE_0.unionSet (Vars A (QC_LANG1.theLeftArgumentOf A p) V)
                                   (Vars A (QC_LANG1.theRightArgumentOf A p) V) :=
  ((def4 hA).2 p hp).2.2.2.1 hC

/-- `QC_LANG3:42` (`Th42`): `Vars(p '&' q, V) = Vars(p, V) ∪ Vars(q, V)`. -/
theorem th42 {A p q V : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    Vars A (QC_LANG1.conjForm p q) V = XBOOLE_0.unionSet (Vars A p V) (Vars A q V) := by
  have ⟨hl, hr⟩ := QC_LANG2.th4 hA hp hq
  rw [th41 hA (QC_LANG1.conjForm_mem hA hp hq) ⟨p, q, hp, hq, rfl⟩, hl, hr]

/-- `QC_LANG3:43` (unlabeled): `p is universal → Vars(p, V) = Vars(the_scope_of p, V)`. -/
theorem th43 {A p V : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hU : QC_LANG1.isUniversal A p) :
    Vars A p V = Vars A (QC_LANG1.theScopeOf A p) V :=
  ((def4 hA).2 p hp).2.2.2.2 hU

/-- `QC_LANG3:44` (`Th44`): `Vars(All(x, p), V) = Vars(p, V)`. -/
theorem th44 {A x p V : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) :
    Vars A (QC_LANG1.allForm x p) V = Vars A p V := by
  have ⟨_, hsc⟩ := QC_LANG2.th7 hA hx hp
  rw [th43 hA (QC_LANG1.allForm_mem hA hx hp) ⟨x, p, hx, hp, rfl⟩, hsc]

/-- `QC_LANG3:45` (`Th45`): `p is disjunctive → Vars(p, V) = Vars(left_disjunct, V) ∪ Vars(right_disjunct, V)`. -/
theorem th45 {A p V : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hd : QC_LANG2.isDisjunctive A p) :
    Vars A p V = XBOOLE_0.unionSet (Vars A (QC_LANG2.theLeftDisjunctOf A p) V)
                                   (Vars A (QC_LANG2.theRightDisjunctOf A p) V) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := hd
  have ⟨hl, hr, _⟩ := QC_LANG2.th29 hA hF hG
  rw [hl, hr, QC_LANG2.orForm, th39 hA (QC_LANG1.conjForm_mem hA (QC_LANG1.negForm_mem hA hF) (QC_LANG1.negForm_mem hA hG)),
      th42 hA (QC_LANG1.negForm_mem hA hF) (QC_LANG1.negForm_mem hA hG), th39 hA hF, th39 hA hG]

/-- `QC_LANG3:46` (unlabeled): `Vars(p 'or' q, V) = Vars(p, V) ∪ Vars(q, V)`. -/
theorem th46 {A p q V : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    Vars A (QC_LANG2.orForm p q) V = XBOOLE_0.unionSet (Vars A p V) (Vars A q V) := by
  have ⟨hl, hr, _⟩ := QC_LANG2.th29 hA hp hq
  have := th45 (V := V) hA ⟨p, q, hp, hq, rfl⟩; rwa [hl, hr] at this

/-- `QC_LANG3:47` (`Th47`): `p is conditional → Vars(p, V) = Vars(antecedent, V) ∪ Vars(consequent, V)`. -/
theorem th47 {A p V : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hc : QC_LANG2.isConditional A p) :
    Vars A p V = XBOOLE_0.unionSet (Vars A (QC_LANG2.theAntecedentOf A p) V)
                                   (Vars A (QC_LANG2.theConsequentOf A p) V) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := hc
  have ⟨ha, hco, _⟩ := QC_LANG2.th30 hA hF hG
  rw [ha, hco, QC_LANG2.impForm, th39 hA (QC_LANG1.conjForm_mem hA hF (QC_LANG1.negForm_mem hA hG)),
      th42 hA hF (QC_LANG1.negForm_mem hA hG), th39 hA hG]

/-- `QC_LANG3:48` (`Th48`): `Vars(p => q, V) = Vars(p, V) ∪ Vars(q, V)`. -/
theorem th48 {A p q V : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    Vars A (QC_LANG2.impForm p q) V = XBOOLE_0.unionSet (Vars A p V) (Vars A q V) := by
  have ⟨ha, hco, _⟩ := QC_LANG2.th30 hA hp hq
  have := th47 (V := V) hA ⟨p, q, hp, hq, rfl⟩; rwa [ha, hco] at this

/-- `QC_LANG3:49` (`Th49`): `p is biconditional → Vars(p, V) = Vars(left_side, V) ∪ Vars(right_side, V)`. -/
theorem th49 {A p V : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hb : QC_LANG2.isBiconditional A p) :
    Vars A p V = XBOOLE_0.unionSet (Vars A (QC_LANG2.theLeftSideOf A p) V)
                                   (Vars A (QC_LANG2.theRightSideOf A p) V) := by
  obtain ⟨F, G, hF, hG, rfl⟩ := hb
  have ⟨hl, hr, _, _⟩ := QC_LANG2.th31 hA hF hG
  rw [hl, hr, QC_LANG2.iffForm, th42 hA (QC_LANG2.impForm_mem hA hF hG) (QC_LANG2.impForm_mem hA hG hF),
      th48 hA hF hG, th48 hA hG hF]
  exact TARSKI.th1 fun x => by
    simp only [XBOOLE_0.unionSet_iff]
    constructor
    · rintro ((h | h) | (h | h))
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr h
      · exact Or.inl h
    · exact Or.inl

/-- `QC_LANG3:50` (unlabeled): `Vars(p <=> q, V) = Vars(p, V) ∪ Vars(q, V)`. -/
theorem th50 {A p q V : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    Vars A (QC_LANG2.iffForm p q) V = XBOOLE_0.unionSet (Vars A p V) (Vars A q V) := by
  have ⟨hl, hr, _, _⟩ := QC_LANG2.th31 hA hp hq
  have := th49 (V := V) hA ⟨p, q, hp, hq, rfl⟩; rwa [hl, hr] at this

/-- `QC_LANG3:51` (unlabeled): `p is existential → Vars(p, V) = Vars(arg(scope(arg(p))), V)`. -/
theorem th51 {A p V : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (he : QC_LANG2.isExistential A p) :
    Vars A p V = Vars A (QC_LANG1.theArgumentOf A (QC_LANG1.theScopeOf A (QC_LANG1.theArgumentOf A p))) V := by
  obtain ⟨x, F, hx, hF, rfl⟩ := he
  have harg := QC_LANG2.th32 hA hx hF
  have ⟨_, hsc⟩ := QC_LANG2.th7 hA hx (QC_LANG1.negForm_mem hA hF)
  rw [harg, hsc, QC_LANG2.th1 hA hF, QC_LANG2.exForm,
      th39 hA (QC_LANG1.allForm_mem hA hx (QC_LANG1.negForm_mem hA hF)),
      th44 hA hx (QC_LANG1.negForm_mem hA hF), th39 hA hF]

/-- `QC_LANG3:52` (unlabeled): `Vars(Ex(x, p), V) = Vars(p, V)`. -/
theorem th52 {A x p V : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) :
    Vars A (QC_LANG2.exForm x p) V = Vars A p V := by
  rw [QC_LANG2.exForm, th39 hA (QC_LANG1.allForm_mem hA hx (QC_LANG1.negForm_mem hA hp)),
      th44 hA hx (QC_LANG1.negForm_mem hA hp), th39 hA hp]

/-- `QC_LANG3:def 5` (`Def5`): `Free p = Vars(p, free_QC-variables(A))`. -/
noncomputable def Free (A p : TarskiSet.{u}) : TarskiSet.{u} :=
  Vars A p (QC_LANG1.freeQCVariables A)

theorem Free_subset {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ QC_LANG1.QCWFF A) :
    Free A p ⊆ QC_LANG1.freeQCVariables A := ((def4 hA).2 p hp).1

/-- `QC_LANG3:53` (unlabeled): `Free VERUM(A) = ∅`. -/
theorem th53 {A : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) : Free A (QC_LANG1.VERUM A) = ∅ := th35 hA

/-- `QC_LANG3:54` (unlabeled): `Free (P!l) = variables_in(l, free_QC-variables(A))`. -/
theorem th54 {A k P l : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hk : ORDINAL1.isNatural k) (hP : P ∈ QC_LANG1.karyQCPredSymbols k A)
    (hl : QC_LANG1.isQCVariableList k A l) :
    Free A (QC_LANG1.predApp P l) = variablesIn l (QC_LANG1.freeQCVariables A) := th37 hA hk hP hl

/-- `QC_LANG3:55` (unlabeled): `Free ('not' p) = Free p`. -/
theorem th55 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ QC_LANG1.QCWFF A) :
    Free A (QC_LANG1.negForm p) = Free A p := th39 hA hp

/-- `QC_LANG3:56` (unlabeled): `Free FALSUM(A) = ∅`. -/
theorem th56 {A : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) : Free A (QC_LANG2.FALSUM A) = ∅ := th40 hA

/-- `QC_LANG3:57` (unlabeled): `Free (p '&' q) = Free p ∪ Free q`. -/
theorem th57 {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    Free A (QC_LANG1.conjForm p q) = XBOOLE_0.unionSet (Free A p) (Free A q) := th42 hA hp hq

/-- `QC_LANG3:58` (unlabeled): `Free All(x, p) = Free p`. -/
theorem th58 {A x p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) :
    Free A (QC_LANG1.allForm x p) = Free A p := th44 hA hx hp

/-- `QC_LANG3:59` (unlabeled): `Free (p 'or' q) = Free p ∪ Free q`. -/
theorem th59 {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    Free A (QC_LANG2.orForm p q) = XBOOLE_0.unionSet (Free A p) (Free A q) := th46 hA hp hq

/-- `QC_LANG3:60` (`Th60`): `Free (p => q) = Free p ∪ Free q`. -/
theorem th60 {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    Free A (QC_LANG2.impForm p q) = XBOOLE_0.unionSet (Free A p) (Free A q) := th48 hA hp hq

/-- `QC_LANG3:61` (unlabeled): `Free (p <=> q) = Free p ∪ Free q`. -/
theorem th61 {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    Free A (QC_LANG2.iffForm p q) = XBOOLE_0.unionSet (Free A p) (Free A q) := th50 hA hp hq

/-- `QC_LANG3:62` (unlabeled): `Free Ex(x, p) = Free p`. -/
theorem th62 {A x p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) :
    Free A (QC_LANG2.exForm x p) = Free A p := th52 hA hx hp

/-- `QC_LANG3:def 6` (`Def6`): `Fixed p = Vars(p, fixed_QC-variables(A))`. -/
noncomputable def Fixed (A p : TarskiSet.{u}) : TarskiSet.{u} :=
  Vars A p (QC_LANG1.fixedQCVariables A)

theorem Fixed_subset {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ QC_LANG1.QCWFF A) :
    Fixed A p ⊆ QC_LANG1.fixedQCVariables A := ((def4 hA).2 p hp).1

/-- `QC_LANG3:63` (unlabeled): `Fixed VERUM(A) = ∅`. -/
theorem th63 {A : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) : Fixed A (QC_LANG1.VERUM A) = ∅ := th35 hA

/-- `QC_LANG3:64` (unlabeled): `Fixed (P!l) = variables_in(l, fixed_QC-variables(A))`. -/
theorem th64 {A k P l : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hk : ORDINAL1.isNatural k) (hP : P ∈ QC_LANG1.karyQCPredSymbols k A)
    (hl : QC_LANG1.isQCVariableList k A l) :
    Fixed A (QC_LANG1.predApp P l) = variablesIn l (QC_LANG1.fixedQCVariables A) := th37 hA hk hP hl

/-- `QC_LANG3:65` (unlabeled): `Fixed ('not' p) = Fixed p`. -/
theorem th65 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ QC_LANG1.QCWFF A) :
    Fixed A (QC_LANG1.negForm p) = Fixed A p := th39 hA hp

/-- `QC_LANG3:66` (unlabeled): `Fixed FALSUM(A) = ∅`. -/
theorem th66 {A : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) : Fixed A (QC_LANG2.FALSUM A) = ∅ := th40 hA

/-- `QC_LANG3:67` (unlabeled): `Fixed (p '&' q) = Fixed p ∪ Fixed q`. -/
theorem th67 {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    Fixed A (QC_LANG1.conjForm p q) = XBOOLE_0.unionSet (Fixed A p) (Fixed A q) := th42 hA hp hq

/-- `QC_LANG3:68` (unlabeled): `Fixed All(x, p) = Fixed p`. -/
theorem th68 {A x p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) :
    Fixed A (QC_LANG1.allForm x p) = Fixed A p := th44 hA hx hp

/-- `QC_LANG3:69` (unlabeled): `Fixed (p 'or' q) = Fixed p ∪ Fixed q`. -/
theorem th69 {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    Fixed A (QC_LANG2.orForm p q) = XBOOLE_0.unionSet (Fixed A p) (Fixed A q) := th46 hA hp hq

/-- `QC_LANG3:70` (`Th70`): `Fixed (p => q) = Fixed p ∪ Fixed q`. -/
theorem th70 {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    Fixed A (QC_LANG2.impForm p q) = XBOOLE_0.unionSet (Fixed A p) (Fixed A q) := th48 hA hp hq

/-- `QC_LANG3:71` (unlabeled): `Fixed (p <=> q) = Fixed p ∪ Fixed q`. -/
theorem th71 {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ QC_LANG1.QCWFF A) (hq : q ∈ QC_LANG1.QCWFF A) :
    Fixed A (QC_LANG2.iffForm p q) = XBOOLE_0.unionSet (Fixed A p) (Fixed A q) := th50 hA hp hq

/-- `QC_LANG3:72` (unlabeled): `Fixed Ex(x, p) = Fixed p`. -/
theorem th72 {A x p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ QC_LANG1.QCWFF A) :
    Fixed A (QC_LANG2.exForm x p) = Fixed A p := th52 hA hx hp

end QC_LANG3
