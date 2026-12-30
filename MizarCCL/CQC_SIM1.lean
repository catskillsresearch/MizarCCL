module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_4
public import MizarCCL.ORDINAL1
public import MizarCCL.FINSET_1
public import MizarCCL.FINSUB_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.ARYTM_3
public import MizarCCL.NAT_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.QC_LANG1
public import MizarCCL.QC_LANG2
public import MizarCCL.QC_LANG3
public import MizarCCL.CQC_LANG

@[expose] public section

namespace CQC_SIM1

universe u

local infix:50 " ≤ᵉ " => XXREAL_0.le
local infixl:65 " +ᶜ " => XCMPLX_0.add

-- ============================================================
-- Section 1: Symbol of a bound variable (Def1) & Image Lemmas (Th1-Th4)
-- ============================================================

/-- `CQC_SIM1:def 1` (`Def1`): `x. b` — the `QC-symbol of A` underlying bound variable `b`. -/
noncomputable def symOfBoundVar (b : TarskiSet.{u}) : TarskiSet.{u} :=
  XTUPLE_0.snd b

theorem def1 {A b : TarskiSet.{u}} (hb : b ∈ QC_LANG1.boundQCVariables A) :
    symOfBoundVar b ∈ QC_LANG1.QCSymbols A ∧ QC_LANG3.boundVarOfSym (symOfBoundVar b) = b := by
  obtain ⟨t, ht, rfl⟩ := QC_LANG3.th30 hb
  have h1 : symOfBoundVar (QC_LANG3.boundVarOfSym t) = t := XTUPLE_0.snd_pair QC_LANG1.num4 t
  rw [h1]; exact ⟨ht, rfl⟩

theorem def1_uniq {A b t : TarskiSet.{u}} (hb : b ∈ QC_LANG1.boundQCVariables A)
    (ht : QC_LANG3.boundVarOfSym t = b) :
    t = symOfBoundVar b := by
  have h1 := (def1 hb).2
  exact (XTUPLE_0.th1 (ht.trans h1.symm)).2

theorem symOfBoundVar_boundVarOfSym (t : TarskiSet.{u}) :
    symOfBoundVar (QC_LANG3.boundVarOfSym t) = t :=
  XTUPLE_0.snd_pair QC_LANG1.num4 t

/-- `CQC_SIM1:1` (`Th1`) — `Im(f +* (x .--> y), x) = {y}`. -/
theorem th1 {x y f : TarskiSet.{u}} (_hf : FUNCT_1.isFunction f) :
    RELAT_1.image (FUNCT_4.override f (FUNCOP_1.dotArrow x y)) (TARSKI.singleton x) =
      TARSKI.singleton y := by
  let g := FUNCT_4.override f (FUNCOP_1.dotArrow x y)
  have hgfun : FUNCT_1.isFunction g := FUNCT_4.override_isFunction _ _
  have hxd : x ∈ RELAT_1.dom (FUNCOP_1.dotArrow x y) := by
    rw [FUNCOP_1.dotArrow_eq, (FUNCOP_1.th13 (TARSKI.singleton x) y).1]
    exact (TARSKI.def1 x x).mpr rfl
  have hgx : FUNCT_1.apply g x = y := by
    rw [FUNCT_4.th13 hxd, FUNCOP_1.th72 _ _]
  apply TARSKI.th1; intro z
  rw [FUNCT_1.def6 hgfun.2, TARSKI.def1]; constructor
  · rintro ⟨u, _, hux, rfl⟩
    rw [(TARSKI.def1 x u).mp hux, hgx]
  · rintro rfl
    refine ⟨x, ?_, (TARSKI.def1 x x).mpr rfl, hgx.symm⟩
    rw [FUNCT_4.override_dom]
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hxd)

/-- `CQC_SIM1:2` (`Th2`) — `(f +* (L --> y)).:K ⊆ f.:K ∪ {y}`. -/
theorem th2 {K L y f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    RELAT_1.image (FUNCT_4.override f (FUNCOP_1.mapsTo L y)) K ⊆
      RELAT_1.image f K ∪ TARSKI.singleton y := by
  let g := FUNCT_4.override f (FUNCOP_1.mapsTo L y)
  have hgfun : FUNCT_1.isFunction g := FUNCT_4.override_isFunction _ _
  intro z hz
  obtain ⟨u, hud, huK, rfl⟩ := (FUNCT_1.def6 hgfun.2).mp hz
  rw [XBOOLE_0.def3, TARSKI.def1]
  by_cases huL : u ∈ RELAT_1.dom (FUNCOP_1.mapsTo L y)
  · right
    rw [FUNCT_4.th13 huL]
    rw [(FUNCOP_1.th13 L y).1] at huL
    exact FUNCOP_1.th7 huL
  · left
    rw [FUNCT_4.th11 huL]
    have huf : u ∈ RELAT_1.dom f := by
      rw [FUNCT_4.override_dom] at hud
      exact ((XBOOLE_0.def3 _ _ _).mp hud).elim id (fun h => False.elim (huL h))
    exact (FUNCT_1.def6 hf.2).mpr ⟨u, huf, huK, rfl⟩

/-- `CQC_SIM1:3` (`Th3`) — `(g +* (x .--> y)).:(A \ {x}) = g.:(A \ {x})`. -/
theorem th3 {x y g A : TarskiSet.{u}} (hg : FUNCT_1.isFunction g) :
    RELAT_1.image (FUNCT_4.override g (FUNCOP_1.dotArrow x y)) (A \ TARSKI.singleton x) =
      RELAT_1.image g (A \ TARSKI.singleton x) := by
  let h := FUNCT_4.override g (FUNCOP_1.dotArrow x y)
  have hhfun : FUNCT_1.isFunction h := FUNCT_4.override_isFunction _ _
  have hddom : RELAT_1.dom (FUNCOP_1.dotArrow x y) = TARSKI.singleton x := by
    rw [FUNCOP_1.dotArrow_eq, (FUNCOP_1.th13 _ _).1]
  apply TARSKI.th1; intro z
  rw [FUNCT_1.def6 hhfun.2, FUNCT_1.def6 hg.2]; constructor
  · rintro ⟨u, hud, huAx, rfl⟩
    have hunx : u ∉ RELAT_1.dom (FUNCOP_1.dotArrow x y) := by
      rw [hddom]; exact ((XBOOLE_0.def5 _ _ _).mp huAx).2
    have hug : u ∈ RELAT_1.dom g := by
      rw [FUNCT_4.override_dom] at hud
      exact ((XBOOLE_0.def3 _ _ _).mp hud).elim id (fun h1 => False.elim (hunx h1))
    rw [FUNCT_4.th11 hunx]
    exact ⟨u, hug, huAx, rfl⟩
  · rintro ⟨u, hug, huAx, rfl⟩
    have hunx : u ∉ RELAT_1.dom (FUNCOP_1.dotArrow x y) := by
      rw [hddom]; exact ((XBOOLE_0.def5 _ _ _).mp huAx).2
    have hud : u ∈ RELAT_1.dom h := by
      rw [FUNCT_4.override_dom]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hug)
    exact ⟨u, hud, huAx, (FUNCT_4.th11 hunx).symm⟩

/-- `CQC_SIM1:4` (`Th4`) — `y ∉ g.:(A \ {x}) → (g +* (x .--> y)).:(A \ {x}) = (g +* (x .--> y)).:A \ {y}`. -/
theorem th4 {x y g A : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hny : y ∉ RELAT_1.image g (A \ TARSKI.singleton x)) :
    RELAT_1.image (FUNCT_4.override g (FUNCOP_1.dotArrow x y)) (A \ TARSKI.singleton x) =
      RELAT_1.image (FUNCT_4.override g (FUNCOP_1.dotArrow x y)) A \ TARSKI.singleton y := by
  let h := FUNCT_4.override g (FUNCOP_1.dotArrow x y)
  have hhfun : FUNCT_1.isFunction h := FUNCT_4.override_isFunction _ _
  have hddom : RELAT_1.dom (FUNCOP_1.dotArrow x y) = TARSKI.singleton x := by
    rw [FUNCOP_1.dotArrow_eq, (FUNCOP_1.th13 _ _).1]
  apply TARSKI.th1; intro z
  rw [XBOOLE_0.def5, TARSKI.def1]; constructor
  · intro hz
    have hzg : z ∈ RELAT_1.image g (A \ TARSKI.singleton x) := by rwa [← th3 hg]
    have hzA : z ∈ RELAT_1.image h A := by
      obtain ⟨u, hud, huAx, rfl⟩ := (FUNCT_1.def6 hhfun.2).mp hz
      exact (FUNCT_1.def6 hhfun.2).mpr ⟨u, hud, ((XBOOLE_0.def5 _ _ _).mp huAx).1, rfl⟩
    exact ⟨hzA, fun hzy => hny (hzy ▸ hzg)⟩
  · rintro ⟨hzA, hzny⟩
    obtain ⟨u, hud, huA, rfl⟩ := (FUNCT_1.def6 hhfun.2).mp hzA
    have hux : u ≠ x := fun hux => by
      subst hux
      have hxd : u ∈ RELAT_1.dom (FUNCOP_1.dotArrow u y) := by
        rw [hddom]; exact (TARSKI.def1 u u).mpr rfl
      exact hzny ((FUNCT_4.th13 hxd).trans (FUNCOP_1.th72 _ _))
    exact (FUNCT_1.def6 hhfun.2).mpr
      ⟨u, hud, (XBOOLE_0.def5 _ _ _).mpr ⟨huA, fun hm => hux ((TARSKI.def1 x u).mp hm)⟩, rfl⟩

-- ============================================================
-- Section 2: CQC Formula Destructors (Th5-Th8) & FinSequence Range (Th9)
-- ============================================================

/-- `CQC_SIM1:5` (`Th5`) — `p is atomic → ∃ k P ll, p = P!ll`. -/
theorem th5 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ CQC_LANG.CQCWFF A) (hAt : QC_LANG1.isAtomic A p) :
    ∃ k P ll, ORDINAL1.isNatural k ∧ P ∈ QC_LANG1.karyQCPredSymbols k A ∧
      CQC_LANG.isCQCVariableList k A ll ∧ p = QC_LANG1.predApp P ll := by
  obtain ⟨k, P, ll, hk, hP, hll, rfl⟩ := hAt
  exact ⟨k, P, ll, hk, hP, (CQC_LANG.th5 hll).mpr ((CQC_LANG.th7 hA hk hP hll).mp hp), rfl⟩

/-- `CQC_SIM1:6` (unlabeled) — `p is negative → ∃ q ∈ CQC-WFF(A), p = 'not' q`. -/
theorem th6 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ CQC_LANG.CQCWFF A) (hNeg : QC_LANG1.isNegative A p) :
    ∃ q, q ∈ CQC_LANG.CQCWFF A ∧ p = QC_LANG1.negForm q := by
  obtain ⟨q, hq, rfl⟩ := hNeg
  exact ⟨q, (CQC_LANG.th8 hA hq).mp hp, rfl⟩

/-- `CQC_SIM1:7` (unlabeled) — `p is conjunctive → ∃ q r ∈ CQC-WFF(A), p = q '&' r`. -/
theorem th7 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ CQC_LANG.CQCWFF A) (hConj : QC_LANG1.isConjunctive A p) :
    ∃ q r, q ∈ CQC_LANG.CQCWFF A ∧ r ∈ CQC_LANG.CQCWFF A ∧ p = QC_LANG1.conjForm q r := by
  obtain ⟨q, r, hq, hr, rfl⟩ := hConj
  have ⟨hq', hr'⟩ := (CQC_LANG.th9 hA hq hr).mp hp
  exact ⟨q, r, hq', hr', rfl⟩

/-- `CQC_SIM1:8` (unlabeled) — `p is universal → ∃ x q, p = All(x, q)`. -/
theorem th8 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ CQC_LANG.CQCWFF A) (hUniv : QC_LANG1.isUniversal A p) :
    ∃ x q, x ∈ QC_LANG1.boundQCVariables A ∧ q ∈ CQC_LANG.CQCWFF A ∧ p = QC_LANG1.allForm x q := by
  obtain ⟨x, q, hx, hq, rfl⟩ := hUniv
  exact ⟨x, q, hx, (CQC_LANG.th13 hA hx hq).mp hp, rfl⟩

/-- `CQC_SIM1:9` (`Th9`) — `rng l = {l.i : 1 ≤ i ∧ i ≤ len l}`. -/
theorem th9 {l : TarskiSet.{u}} (hl : FINSEQ_1.isFinSequence l) :
    ∀ y, y ∈ RELAT_1.rng l ↔
      ∃ i, ORDINAL1.isNatural i ∧ FUNCT_3.one ≤ᵉ i ∧ i ≤ᵉ FINSEQ_1.len l ∧ y = FUNCT_1.apply l i := by
  intro y
  rw [FUNCT_1.def3 hl.1.2, ← FINSEQ_1.def3 hl]; constructor
  · rintro ⟨i, hi, rfl⟩
    have hi_nat : ORDINAL1.isNatural i := (ORDINAL1.def12 i).mpr ((FINSEQ_1.def1 (FINSEQ_1.len l) i).mp hi).1
    have ⟨h1, h2⟩ := (FINSEQ_1.th1 hi_nat).mp hi
    exact ⟨i, hi_nat, h1, h2, rfl⟩
  · rintro ⟨i, hi_nat, h1, h2, rfl⟩
    exact ⟨i, (FINSEQ_1.th1 hi_nat).mpr ⟨h1, h2⟩, rfl⟩

-- ============================================================
-- Section 3: Recursion Schemes (QCFuncExN, CQCF2FuncEx, CQCF2FUniq)
-- ============================================================

/-- `CQC_SIM1` Scheme 1 (`QCFuncExN`): structural recursion on `QC-WFF(Al)` where `N, C, Q` also receive `p`. -/
theorem sch_QCFuncExN {Al D V : TarskiSet.{u}}
    {At : TarskiSet.{u} → TarskiSet.{u}}
    {Neg Quant : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {Conj : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hA : QC_LANG1.isQCAlphabet Al) (_hD : D ≠ ∅) (hV : V ∈ D)
    (hAt : ∀ p, p ∈ QC_LANG1.QCWFF Al → At p ∈ D)
    (hNeg : ∀ x p, x ∈ D → p ∈ QC_LANG1.QCWFF Al → Neg x p ∈ D)
    (hConj : ∀ x y p, x ∈ D → y ∈ D → p ∈ QC_LANG1.QCWFF Al → Conj x y p ∈ D)
    (hQuant : ∀ x p, x ∈ D → p ∈ QC_LANG1.QCWFF Al → Quant x p ∈ D) :
    ∃ F, FUNCT_2.isFunctionOf F (QC_LANG1.QCWFF Al) D ∧
      FUNCT_1.apply F (QC_LANG1.VERUM Al) = V ∧
      ∀ p, p ∈ QC_LANG1.QCWFF Al →
        (QC_LANG1.isAtomic Al p → FUNCT_1.apply F p = At p) ∧
        (QC_LANG1.isNegative Al p → FUNCT_1.apply F p = Neg (FUNCT_1.apply F (QC_LANG1.theArgumentOf Al p)) p) ∧
        (QC_LANG1.isConjunctive Al p → FUNCT_1.apply F p =
          Conj (FUNCT_1.apply F (QC_LANG1.theLeftArgumentOf Al p))
               (FUNCT_1.apply F (QC_LANG1.theRightArgumentOf Al p)) p) ∧
        (QC_LANG1.isUniversal Al p → FUNCT_1.apply F p = Quant (FUNCT_1.apply F (QC_LANG1.theScopeOf Al p)) p) := by
  let P := ZFMISC_1.product D (QC_LANG1.QCWFF Al)
  have hVP : TARSKI.pair V (QC_LANG1.VERUM Al) ∈ P :=
    (ZFMISC_1.def2 _ _ _).mpr ⟨V, QC_LANG1.VERUM Al, hV, QC_LANG1.VERUM_mem hA, rfl⟩
  have hPne : P ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hVP)
  let AtP : TarskiSet.{u} → TarskiSet.{u} := fun p => TARSKI.pair (At p) p
  let NegP : TarskiSet.{u} → TarskiSet.{u} := fun x =>
    let q := XTUPLE_0.snd x; let v := XTUPLE_0.fst x
    TARSKI.pair (Neg v (QC_LANG1.negForm q)) (QC_LANG1.negForm q)
  let ConjP : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun x y =>
    let q1 := XTUPLE_0.snd x; let v1 := XTUPLE_0.fst x
    let q2 := XTUPLE_0.snd y; let v2 := XTUPLE_0.fst y
    TARSKI.pair (Conj v1 v2 (QC_LANG1.conjForm q1 q2)) (QC_LANG1.conjForm q1 q2)
  let QuantP : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun p x =>
    TARSKI.pair (Quant (XTUPLE_0.fst x) p) p
  obtain ⟨G, hG, hGV, hGeq⟩ := QC_LANG1.sch_QCFuncEx hA hPne hVP AtP NegP ConjP QuantP
    (fun p hp => (ZFMISC_1.def2 _ _ _).mpr ⟨At p, p, hAt p hp, hp, rfl⟩)
    (fun x hx => by
      obtain ⟨v, q, hv, hq, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hx
      dsimp only [NegP]; rw [XTUPLE_0.fst_pair v q, XTUPLE_0.snd_pair v q]
      exact (ZFMISC_1.def2 _ _ _).mpr ⟨Neg v (QC_LANG1.negForm q), QC_LANG1.negForm q,
        hNeg v _ hv (QC_LANG1.negForm_mem hA hq), QC_LANG1.negForm_mem hA hq, rfl⟩)
    (fun x y hx hy => by
      obtain ⟨v1, q1, hv1, hq1, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hx
      obtain ⟨v2, q2, hv2, hq2, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hy
      dsimp only [ConjP]; rw [XTUPLE_0.fst_pair v1 q1, XTUPLE_0.snd_pair v1 q1, XTUPLE_0.fst_pair v2 q2, XTUPLE_0.snd_pair v2 q2]
      exact (ZFMISC_1.def2 _ _ _).mpr ⟨Conj v1 v2 (QC_LANG1.conjForm q1 q2), QC_LANG1.conjForm q1 q2,
        hConj v1 v2 _ hv1 hv2 (QC_LANG1.conjForm_mem hA hq1 hq2), QC_LANG1.conjForm_mem hA hq1 hq2, rfl⟩)
    (fun p x hp hx => by
      obtain ⟨v, q, hv, _, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hx
      dsimp only [QuantP]; rw [XTUPLE_0.fst_pair v q]
      exact (ZFMISC_1.def2 _ _ _).mpr ⟨Quant v p, p, hQuant v p hv hp, hp, rfl⟩)
  have hGsnd : ∀ p, p ∈ QC_LANG1.QCWFF Al → XTUPLE_0.snd (FUNCT_1.apply G p) = p := by
    refine QC_LANG1.sch_QCInd hA (fun p => XTUPLE_0.snd (FUNCT_1.apply G p) = p) ?_ ?_ ?_ ?_ ?_
    · intro k Q ll hk hQ hll
      have hmem : QC_LANG1.predApp Q ll ∈ QC_LANG1.QCWFF Al := (QC_LANG1.th7 hA).2.1 k Q ll hk hQ hll
      rw [(hGeq _ hmem).1 ⟨k, Q, ll, hk, hQ, hll, rfl⟩]
      exact XTUPLE_0.snd_pair _ _
    · rw [hGV]; exact XTUPLE_0.snd_pair _ _
    · intro p hp ih
      have hmem := QC_LANG1.negForm_mem hA hp
      rw [(hGeq _ hmem).2.1 ⟨p, hp, rfl⟩, QC_LANG2.th1 hA hp]
      dsimp only [NegP]; rw [ih]; exact XTUPLE_0.snd_pair _ _
    · intro p q hp hq ihp ihq
      have hmem := QC_LANG1.conjForm_mem hA hp hq
      have hlr := QC_LANG2.th4 hA hp hq
      rw [(hGeq _ hmem).2.2.1 ⟨p, q, hp, hq, rfl⟩, hlr.1, hlr.2]
      dsimp only [ConjP]; rw [ihp, ihq]; exact XTUPLE_0.snd_pair _ _
    · intro x p hx hp _
      have hmem := QC_LANG1.allForm_mem hA hx hp
      rw [(hGeq _ hmem).2.2.2 ⟨x, p, hx, hp, rfl⟩]
      exact XTUPLE_0.snd_pair _ _
  obtain ⟨F, hFfun, hFdom, hFapp⟩ := FUNCT_1.sch_Lambda (QC_LANG1.QCWFF Al) (fun p => XTUPLE_0.fst (FUNCT_1.apply G p))
  have hFrng : RELAT_1.rng F ⊆ D := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := (FUNCT_1.def3 hFfun.2).mp hy
    rw [hFdom] at hp; rw [hFapp p hp]
    obtain ⟨v, q, hv, _, heq⟩ := (ZFMISC_1.def2 _ _ _).mp (FUNCT_2.th5 hG hPne hp)
    rw [heq, XTUPLE_0.fst_pair v q]; exact hv
  have hFof : FUNCT_2.isFunctionOf F (QC_LANG1.QCWFF Al) D :=
    FUNCT_2.functionOf_of hFfun hFdom hFrng
  refine ⟨F, hFof, ?_, fun p hp => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hFapp _ (QC_LANG1.VERUM_mem hA), hGV, XTUPLE_0.fst_pair V _]
  · intro hAtp
    rw [hFapp p hp, (hGeq p hp).1 hAtp, XTUPLE_0.fst_pair _ _]
  · intro hNegp
    have ⟨harg_mem, harg_eq⟩ := QC_LANG1.def24 hNegp
    rw [hFapp p hp, (hGeq p hp).2.1 hNegp, hFapp _ harg_mem]
    dsimp only [NegP]; rw [hGsnd _ harg_mem, ← harg_eq, XTUPLE_0.fst_pair _ _]
  · intro hConjp
    have ⟨hL_mem, hR_mem, hLR_eq⟩ := QC_LANG1.def25_26 hConjp
    rw [hFapp p hp, (hGeq p hp).2.2.1 hConjp, hFapp _ hL_mem, hFapp _ hR_mem]
    dsimp only [ConjP]; rw [hGsnd _ hL_mem, hGsnd _ hR_mem, ← hLR_eq, XTUPLE_0.fst_pair _ _]
  · intro hUnivp
    have ⟨_, hS_mem, _⟩ := QC_LANG1.def27_28 hUnivp
    rw [hFapp p hp, (hGeq p hp).2.2.2 hUnivp, hFapp _ hS_mem]
    dsimp only [QuantP]; rw [XTUPLE_0.fst_pair _ _]

private theorem thePredSymbolOf_predApp {A k P ll : TarskiSet.{u}} (hll : QC_LANG1.isQCVariableList k A ll) :
    QC_LANG1.thePredSymbolOf (QC_LANG1.predApp P ll) = P :=
  FINSEQ_1.th41 hll.1.1 P

/-- `CQC_SIM1` Scheme 2 (`CQCF2FuncEx`): structural recursion on `CQC-WFF(Al)` into `Funcs(D, E)` with formula arguments. -/
theorem sch_CQCF2FuncEx {Al D E V : TarskiSet.{u}}
    {At : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {Neg : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {Conj : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {Quant : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hA : QC_LANG1.isQCAlphabet Al) (_hD : D ≠ ∅) (_hE : E ≠ ∅)
    (hV : V ∈ FUNCT_2.Funcs D E)
    (hAt : ∀ k P l, ORDINAL1.isNatural k → P ∈ QC_LANG1.karyQCPredSymbols k Al →
      CQC_LANG.isCQCVariableList k Al l → At k P l ∈ FUNCT_2.Funcs D E)
    (hNeg : ∀ x r, x ∈ FUNCT_2.Funcs D E → r ∈ CQC_LANG.CQCWFF Al → Neg x r ∈ FUNCT_2.Funcs D E)
    (hConj : ∀ x y r s, x ∈ FUNCT_2.Funcs D E → y ∈ FUNCT_2.Funcs D E →
      r ∈ CQC_LANG.CQCWFF Al → s ∈ CQC_LANG.CQCWFF Al → Conj x y r s ∈ FUNCT_2.Funcs D E)
    (hQuant : ∀ x y r, x ∈ QC_LANG1.boundQCVariables Al → y ∈ FUNCT_2.Funcs D E →
      r ∈ CQC_LANG.CQCWFF Al → Quant x y r ∈ FUNCT_2.Funcs D E) :
    ∃ F, FUNCT_2.isFunctionOf F (CQC_LANG.CQCWFF Al) (FUNCT_2.Funcs D E) ∧
      FUNCT_1.apply F (QC_LANG1.VERUM Al) = V ∧
      (∀ k l P, ORDINAL1.isNatural k → CQC_LANG.isCQCVariableList k Al l →
        P ∈ QC_LANG1.karyQCPredSymbols k Al → FUNCT_1.apply F (QC_LANG1.predApp P l) = At k P l) ∧
      ∀ r s x, r ∈ CQC_LANG.CQCWFF Al → s ∈ CQC_LANG.CQCWFF Al → x ∈ QC_LANG1.boundQCVariables Al →
        FUNCT_1.apply F (QC_LANG1.negForm r) = Neg (FUNCT_1.apply F r) r ∧
        FUNCT_1.apply F (QC_LANG1.conjForm r s) = Conj (FUNCT_1.apply F r) (FUNCT_1.apply F s) r s ∧
        FUNCT_1.apply F (QC_LANG1.allForm x r) = Quant x (FUNCT_1.apply F r) r := by
  classical
  have hFne : FUNCT_2.Funcs D E ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff V).mp (h0 ▸ hV)
  let At' : TarskiSet.{u} → TarskiSet.{u} := fun p =>
    if _ : p ∈ CQC_LANG.CQCWFF Al ∧ QC_LANG1.isAtomic Al p then
      At (QC_LANG1.theArityOf (QC_LANG1.thePredSymbolOf p))
         (QC_LANG1.thePredSymbolOf p) (QC_LANG1.theArgumentsOf Al p)
    else V
  let Neg' : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun y p =>
    if _ : p ∈ CQC_LANG.CQCWFF Al ∧ QC_LANG1.isNegative Al p then
      Neg y (QC_LANG1.theArgumentOf Al p)
    else V
  let Conj' : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun y1 y2 p =>
    if _ : p ∈ CQC_LANG.CQCWFF Al ∧ QC_LANG1.isConjunctive Al p then
      Conj y1 y2 (QC_LANG1.theLeftArgumentOf Al p) (QC_LANG1.theRightArgumentOf Al p)
    else V
  let Quant' : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun y p =>
    if _ : p ∈ CQC_LANG.CQCWFF Al ∧ QC_LANG1.isUniversal Al p then
      Quant (QC_LANG1.boundIn Al p) y (QC_LANG1.theScopeOf Al p)
    else V
  obtain ⟨G, hG, hGV, hGeq⟩ := sch_QCFuncExN (D := FUNCT_2.Funcs D E) (V := V)
    (At := At') (Neg := Neg') (Conj := Conj') (Quant := Quant')
    hA hFne hV
    (fun p _ => by
      dsimp only [At']; by_cases h : p ∈ CQC_LANG.CQCWFF Al ∧ QC_LANG1.isAtomic Al p
      · rw [dite_eq_left h]
        obtain ⟨k, P, l, hk, hP, hl, rfl⟩ := th5 hA h.1 h.2
        rw [thePredSymbolOf_predApp hl.1, QC_LANG1.def23_uniq hk hP hl.1, QC_LANG1.th11 hP]
        exact hAt k P l hk hP hl
      · rw [dite_eq_right h]; exact hV)
    (fun y p hy _ => by
      dsimp only [Neg']; by_cases h : p ∈ CQC_LANG.CQCWFF Al ∧ QC_LANG1.isNegative Al p
      · rw [dite_eq_left h]
        obtain ⟨r, hr, rfl⟩ := th6 hA h.1 h.2
        rw [QC_LANG2.th1 hA (CQC_LANG.CQCWFF_subset Al _ hr)]
        exact hNeg y r hy hr
      · rw [dite_eq_right h]; exact hV)
    (fun y1 y2 p hy1 hy2 _ => by
      dsimp only [Conj']; by_cases h : p ∈ CQC_LANG.CQCWFF Al ∧ QC_LANG1.isConjunctive Al p
      · rw [dite_eq_left h]
        obtain ⟨r, s, hr, hs, rfl⟩ := th7 hA h.1 h.2
        have h1 := QC_LANG2.th4 hA (CQC_LANG.CQCWFF_subset Al _ hr) (CQC_LANG.CQCWFF_subset Al _ hs)
        rw [h1.1, h1.2]
        exact hConj y1 y2 r s hy1 hy2 hr hs
      · rw [dite_eq_right h]; exact hV)
    (fun y p hy _ => by
      dsimp only [Quant']; by_cases h : p ∈ CQC_LANG.CQCWFF Al ∧ QC_LANG1.isUniversal Al p
      · rw [dite_eq_left h]
        obtain ⟨x, r, hx, hr, rfl⟩ := th8 hA h.1 h.2
        have h1 := QC_LANG2.th7 hA hx (CQC_LANG.CQCWFF_subset Al _ hr)
        rw [h1.1, h1.2]
        exact hQuant x y r hx hy hr
      · rw [dite_eq_right h]; exact hV)
  let F := RELAT_1.restrict G (CQC_LANG.CQCWFF Al)
  have hFfun : FUNCT_1.isFunction F :=
    ⟨RELAT_1.restrict_isRelation _ _, fun u v1 v2 h1 h2 => hG.1.1.2 u v1 v2 (RELAT_1.th59 _ h1) (RELAT_1.th59 _ h2)⟩
  have hGdom : RELAT_1.dom G = QC_LANG1.QCWFF Al :=
    ((FUNCT_2.def1 _ _ _).mp hG.2).1 hFne
  have hFdom : RELAT_1.dom F = CQC_LANG.CQCWFF Al := TARSKI.th1 fun u => by
    rw [RELAT_1.th57, hGdom]; exact ⟨And.left, fun hu => ⟨hu, CQC_LANG.CQCWFF_subset Al u hu⟩⟩
  have hFrng : RELAT_1.rng F ⊆ FUNCT_2.Funcs D E := fun v hv => by
    obtain ⟨u, hu⟩ := (RELAT_1.rng_iff _ v).mp hv
    have hu' := RELAT_1.th59 _ hu
    have hveq := hG.1.1.2 u v _ hu' ((FUNCT_1.def2 (f := G) (x := u)).1 (RELAT_1.pair_mem_dom hu'))
    exact hveq ▸ FUNCT_2.th5 hG hFne (hGdom ▸ RELAT_1.pair_mem_dom hu')
  have hFof : FUNCT_2.isFunctionOf F (CQC_LANG.CQCWFF Al) (FUNCT_2.Funcs D E) :=
    FUNCT_2.functionOf_of hFfun hFdom hFrng
  have hFapp : ∀ p, p ∈ CQC_LANG.CQCWFF Al → FUNCT_1.apply F p = FUNCT_1.apply G p :=
    fun p hp => FUNCT_1.th49 hG.1.1.2 hp
  refine ⟨F, hFof, ?_, ?_, ?_⟩
  · rw [hFapp _ (CQC_LANG.th6 hA), hGV]
  · intro k l P hk hl hP
    have hmem := CQC_LANG.predApp_CQCWFF hA hk hP hl
    have hqc := CQC_LANG.CQCWFF_subset Al _ hmem
    have hAtp : QC_LANG1.isAtomic Al (QC_LANG1.predApp P l) := ⟨k, P, l, hk, hP, hl.1, rfl⟩
    rw [hFapp _ hmem, (hGeq _ hqc).1 hAtp]
    dsimp only [At']; rw [dite_eq_left ⟨hmem, hAtp⟩,
      thePredSymbolOf_predApp hl.1, QC_LANG1.def23_uniq hk hP hl.1, QC_LANG1.th11 hP]
  · intro r s x hr hs hx
    have hnr := (CQC_LANG.th8 hA (CQC_LANG.CQCWFF_subset Al _ hr)).mpr hr
    have hcs := (CQC_LANG.th9 hA (CQC_LANG.CQCWFF_subset Al _ hr) (CQC_LANG.CQCWFF_subset Al _ hs)).mpr ⟨hr, hs⟩
    have har := (CQC_LANG.th13 hA hx (CQC_LANG.CQCWFF_subset Al _ hr)).mpr hr
    refine ⟨?_, ?_, ?_⟩
    · have hNegp : QC_LANG1.isNegative Al (QC_LANG1.negForm r) := ⟨r, CQC_LANG.CQCWFF_subset Al _ hr, rfl⟩
      rw [hFapp _ hnr, (hGeq _ (CQC_LANG.CQCWFF_subset Al _ hnr)).2.1 hNegp, hFapp _ hr]
      dsimp only [Neg']; rw [dite_eq_left ⟨hnr, hNegp⟩, QC_LANG2.th1 hA (CQC_LANG.CQCWFF_subset Al _ hr)]
    · have hConjp : QC_LANG1.isConjunctive Al (QC_LANG1.conjForm r s) :=
        ⟨r, s, CQC_LANG.CQCWFF_subset Al _ hr, CQC_LANG.CQCWFF_subset Al _ hs, rfl⟩
      have h1 := QC_LANG2.th4 hA (CQC_LANG.CQCWFF_subset Al _ hr) (CQC_LANG.CQCWFF_subset Al _ hs)
      rw [hFapp _ hcs, (hGeq _ (CQC_LANG.CQCWFF_subset Al _ hcs)).2.2.1 hConjp, hFapp _ hr, hFapp _ hs]
      dsimp only [Conj']; rw [dite_eq_left ⟨hcs, hConjp⟩, h1.1, h1.2]
    · have hUnivp : QC_LANG1.isUniversal Al (QC_LANG1.allForm x r) :=
        ⟨x, r, hx, CQC_LANG.CQCWFF_subset Al _ hr, rfl⟩
      have h1 := QC_LANG2.th7 hA hx (CQC_LANG.CQCWFF_subset Al _ hr)
      rw [hFapp _ har, (hGeq _ (CQC_LANG.CQCWFF_subset Al _ har)).2.2.2 hUnivp, hFapp _ hr]
      dsimp only [Quant']; rw [dite_eq_left ⟨har, hUnivp⟩, h1.1, h1.2]

/-- `CQC_SIM1` Scheme 3 (`CQCF2FUniq`): uniqueness for `CQCF2FuncEx`. -/
theorem sch_CQCF2FUniq {Al D E F1 F2 V : TarskiSet.{u}}
    {At : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {Neg : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {Conj : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    {Quant : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hA : QC_LANG1.isQCAlphabet Al) (_hD : D ≠ ∅) (hE : E ≠ ∅)
    (hF1 : FUNCT_2.isFunctionOf F1 (CQC_LANG.CQCWFF Al) (FUNCT_2.Funcs D E))
    (hF2 : FUNCT_2.isFunctionOf F2 (CQC_LANG.CQCWFF Al) (FUNCT_2.Funcs D E))
    (hV1 : FUNCT_1.apply F1 (QC_LANG1.VERUM Al) = V)
    (hAt1 : ∀ k ll P, ORDINAL1.isNatural k → CQC_LANG.isCQCVariableList k Al ll →
      P ∈ QC_LANG1.karyQCPredSymbols k Al → FUNCT_1.apply F1 (QC_LANG1.predApp P ll) = At k P ll)
    (hRec1 : ∀ r s x, r ∈ CQC_LANG.CQCWFF Al → s ∈ CQC_LANG.CQCWFF Al → x ∈ QC_LANG1.boundQCVariables Al →
      FUNCT_1.apply F1 (QC_LANG1.negForm r) = Neg (FUNCT_1.apply F1 r) r ∧
      FUNCT_1.apply F1 (QC_LANG1.conjForm r s) = Conj (FUNCT_1.apply F1 r) (FUNCT_1.apply F1 s) r s ∧
      FUNCT_1.apply F1 (QC_LANG1.allForm x r) = Quant x (FUNCT_1.apply F1 r) r)
    (hV2 : FUNCT_1.apply F2 (QC_LANG1.VERUM Al) = V)
    (hAt2 : ∀ k ll P, ORDINAL1.isNatural k → CQC_LANG.isCQCVariableList k Al ll →
      P ∈ QC_LANG1.karyQCPredSymbols k Al → FUNCT_1.apply F2 (QC_LANG1.predApp P ll) = At k P ll)
    (hRec2 : ∀ r s x, r ∈ CQC_LANG.CQCWFF Al → s ∈ CQC_LANG.CQCWFF Al → x ∈ QC_LANG1.boundQCVariables Al →
      FUNCT_1.apply F2 (QC_LANG1.negForm r) = Neg (FUNCT_1.apply F2 r) r ∧
      FUNCT_1.apply F2 (QC_LANG1.conjForm r s) = Conj (FUNCT_1.apply F2 r) (FUNCT_1.apply F2 s) r s ∧
      FUNCT_1.apply F2 (QC_LANG1.allForm x r) = Quant x (FUNCT_1.apply F2 r) r) :
    F1 = F2 := by
  have hFne : FUNCT_2.Funcs D E ≠ ∅ := by
    obtain ⟨e, he⟩ := XBOOLE_0.th7 hE
    exact fun h0 => (XBOOLE_0.empty_iff (FUNCOP_1.mapsTo D e)).mp (h0 ▸
      (FUNCT_2.def2 D E _).mpr ⟨FUNCOP_1.mapsTo D e, FUNCOP_1.mapsTo_isFunction D e, rfl,
        (FUNCOP_1.th13 D e).1, fun y hy => by
          obtain ⟨u, hu, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction D e).2).mp hy
          rw [(FUNCOP_1.th13 D e).1] at hu; rw [FUNCOP_1.th7 hu]; exact he⟩)
  have hdom1 : RELAT_1.dom F1 = CQC_LANG.CQCWFF Al :=
    ((FUNCT_2.def1 _ _ _).mp hF1.2).1 hFne
  have hdom2 : RELAT_1.dom F2 = CQC_LANG.CQCWFF Al :=
    ((FUNCT_2.def1 _ _ _).mp hF2.2).1 hFne
  apply FUNCT_1.th2 hF1.1.1 hF2.1.1 (hdom1.trans hdom2.symm)
  intro p hp; rw [hdom1] at hp
  refine CQC_LANG.sch_CQCInd hA (P := fun q => FUNCT_1.apply F1 q = FUNCT_1.apply F2 q)
    (hV1.trans hV2.symm)
    (fun k P ll hk hP hll => (hAt1 k ll P hk hll hP).trans (hAt2 k ll P hk hll hP).symm)
    (fun r hr ih => by
      obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 (QC_LANG1.boundQCVariables_nonempty hA)
      rw [(hRec1 r r x0 hr hr hx0).1, (hRec2 r r x0 hr hr hx0).1, ih])
    (fun r s hr hs ihr ihs => by
      obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 (QC_LANG1.boundQCVariables_nonempty hA)
      rw [(hRec1 r s x0 hr hs hx0).2.1, (hRec2 r s x0 hr hs hx0).2.1, ihr, ihs])
    (fun x r hx hr ih => by
      rw [(hRec1 r r x hr hr hx).2.2, (hRec2 r r x hr hr hx).2.2, ih])
    p hp

-- ============================================================
-- Section 4: Subformula & CQC Variable List Lemmas (Th10-Th13)
-- ============================================================

/-- `CQC_SIM1:10` (`Th10`) — `p is_subformula_of 'not' p`. -/
theorem th10 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ CQC_LANG.CQCWFF A) :
    QC_LANG2.isSubformulaOf A p (QC_LANG1.negForm p) :=
  ((QC_LANG2.th66 hA (CQC_LANG.CQCWFF_subset A p hp)).mp (QC_LANG2.isSubformulaOf.refl p)).1

/-- `CQC_SIM1:11` (`Th11`) — `p is_subformula_of p '&' q ∧ q is_subformula_of p '&' q`. -/
theorem th11 {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ CQC_LANG.CQCWFF A) (hq : q ∈ CQC_LANG.CQCWFF A) :
    QC_LANG2.isSubformulaOf A p (QC_LANG1.conjForm p q) ∧
      QC_LANG2.isSubformulaOf A q (QC_LANG1.conjForm p q) :=
  ⟨((QC_LANG2.th69 hA (CQC_LANG.CQCWFF_subset A p hp) (CQC_LANG.CQCWFF_subset A q hq)).mp
      (Or.inl (QC_LANG2.isSubformulaOf.refl p))).1,
   ((QC_LANG2.th69 hA (CQC_LANG.CQCWFF_subset A p hp) (CQC_LANG.CQCWFF_subset A q hq)).mp
      (Or.inr (QC_LANG2.isSubformulaOf.refl q))).1⟩

/-- `CQC_SIM1:12` (`Th12`) — `p is_subformula_of All(x, p)`. -/
theorem th12 {A x p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ CQC_LANG.CQCWFF A) :
    QC_LANG2.isSubformulaOf A p (QC_LANG1.allForm x p) :=
  ((QC_LANG2.th71 hA hx (CQC_LANG.CQCWFF_subset A p hp)).mp (QC_LANG2.isSubformulaOf.refl p)).1

/-- `CQC_SIM1:13` (`Th13`) — `l` is a `CQC-variable_list of k, A`, `1 ≤ i ≤ len l → l.i ∈ bound_QC-variables(A)`. -/
theorem th13 {A k l i : TarskiSet.{u}} (hl : CQC_LANG.isCQCVariableList k A l)
    (hi : ORDINAL1.isNatural i) (h1 : FUNCT_3.one ≤ᵉ i) (h2 : i ≤ᵉ FINSEQ_1.len l) :
    FUNCT_1.apply l i ∈ QC_LANG1.boundQCVariables A := by
  have hfin : FINSEQ_1.isFinSequence l := hl.1.1.1
  have hrng : FUNCT_1.apply l i ∈ RELAT_1.rng l := (th9 hfin _).mpr ⟨i, hi, h1, h2, rfl⟩
  exact hl.2 _ hrng
-- ============================================================
-- Section 5: SepFunc Building Blocks (Def2-Def8) & QuantNbr (Th14-Th18)
-- ============================================================

/-- Domain `[:QC-symbols(A), Funcs(bound_QC-variables(A), bound_QC-variables(A)):]`. -/
noncomputable def SepDom (A : TarskiSet.{u}) : TarskiSet.{u} :=
  ZFMISC_1.product (QC_LANG1.QCSymbols A)
    (FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A))

/-- `CQC_SIM1` redefinition: `id X ∈ Funcs(X, X)`. -/
theorem id_mem_Funcs (X : TarskiSet.{u}) :
    RELAT_1.id X ∈ FUNCT_2.Funcs X X :=
  (FUNCT_2.def2 X X _).mpr ⟨RELAT_1.id X, FUNCT_1.id_isFunction X, rfl, RELAT_1.id_dom X, fun _ hy => RELAT_1.id_rng X ▸ hy⟩

theorem SepDom_nonempty {A : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    SepDom A ≠ ∅ := by
  obtain ⟨t0, ht0⟩ := XBOOLE_0.th7 (QC_LANG1.QCSymbols_nonempty hA)
  exact fun h0 => (XBOOLE_0.empty_iff (TARSKI.pair t0 (RELAT_1.id (QC_LANG1.boundQCVariables A)))).mp
    (h0 ▸ (ZFMISC_1.def2 _ _ _).mpr ⟨t0, RELAT_1.id _, ht0, id_mem_Funcs _, rfl⟩)

/-- `CQC_SIM1:def 2` (`Def2`): `NEGATIVE f` on `Funcs(D, CQC-WFF(A))`. -/
noncomputable def NEGATIVE (D f : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda D (fun a => QC_LANG1.negForm (FUNCT_1.apply f a)))

theorem def2 {A D f : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hf : f ∈ FUNCT_2.Funcs D (CQC_LANG.CQCWFF A)) :
    NEGATIVE D f ∈ FUNCT_2.Funcs D (CQC_LANG.CQCWFF A) ∧
      ∀ a, a ∈ D → FUNCT_1.apply (NEGATIVE D f) a = QC_LANG1.negForm (FUNCT_1.apply f a) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda D (fun a => QC_LANG1.negForm (FUNCT_1.apply f a)))
  obtain ⟨f', hff, hfeq, hfdom, hfrng⟩ := (FUNCT_2.def2 D (CQC_LANG.CQCWFF A) f).mp hf
  have hmem : NEGATIVE D f ∈ FUNCT_2.Funcs D (CQC_LANG.CQCWFF A) := by
    refine (FUNCT_2.def2 D (CQC_LANG.CQCWFF A) _).mpr ⟨NEGATIVE D f, hspec.1, rfl, hspec.2.1, ?_⟩
    intro y hy
    obtain ⟨a, ha, rfl⟩ := (FUNCT_1.def3 hspec.1.2).mp hy
    rw [hspec.2.1] at ha; rw [hspec.2.2 a ha]
    have hfa : FUNCT_1.apply f a ∈ CQC_LANG.CQCWFF A := by
      rw [hfeq]; exact hfrng _ (FUNCT_1.th3 hff.2 (hfdom.symm ▸ ha))
    exact (CQC_LANG.th8 hA (CQC_LANG.CQCWFF_subset A _ hfa)).mpr hfa
  exact ⟨hmem, hspec.2.2⟩

/-- `CQC_SIM1:def 3` (`Def3`): `CON(f, g, n)` on `Funcs(SepDom A, CQC-WFF(A))`. -/
noncomputable def CON (A f g n : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (SepDom A) (fun p =>
    QC_LANG1.conjForm (FUNCT_1.apply f p)
      (FUNCT_1.apply g (TARSKI.pair (QC_LANG1.symAdd A (XTUPLE_0.fst p) n) (XTUPLE_0.snd p)))))

theorem def3 {A f g n : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hf : f ∈ FUNCT_2.Funcs (SepDom A) (CQC_LANG.CQCWFF A))
    (hg : g ∈ FUNCT_2.Funcs (SepDom A) (CQC_LANG.CQCWFF A))
    (hn : ORDINAL1.isNatural n) :
    CON A f g n ∈ FUNCT_2.Funcs (SepDom A) (CQC_LANG.CQCWFF A) ∧
      ∀ t h, t ∈ QC_LANG1.QCSymbols A →
        h ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A) →
        FUNCT_1.apply (CON A f g n) (TARSKI.pair t h) =
          QC_LANG1.conjForm (FUNCT_1.apply f (TARSKI.pair t h))
            (FUNCT_1.apply g (TARSKI.pair (QC_LANG1.symAdd A t n) h)) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (SepDom A) (fun p =>
    QC_LANG1.conjForm (FUNCT_1.apply f p)
      (FUNCT_1.apply g (TARSKI.pair (QC_LANG1.symAdd A (XTUPLE_0.fst p) n) (XTUPLE_0.snd p)))))
  obtain ⟨f', hff, hfeq, hfdom, hfrng⟩ := (FUNCT_2.def2 _ _ f).mp hf
  obtain ⟨g', hgf, hgeq, hgdom, hgrng⟩ := (FUNCT_2.def2 _ _ g).mp hg
  have hmem : CON A f g n ∈ FUNCT_2.Funcs (SepDom A) (CQC_LANG.CQCWFF A) := by
    refine (FUNCT_2.def2 _ _ _).mpr ⟨CON A f g n, hspec.1, rfl, hspec.2.1, ?_⟩
    intro y hy
    obtain ⟨p, hp, rfl⟩ := (FUNCT_1.def3 hspec.1.2).mp hy
    rw [hspec.2.1] at hp; rw [hspec.2.2 p hp]
    obtain ⟨t, h, ht, hh, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
    have hfp : FUNCT_1.apply f (TARSKI.pair t h) ∈ CQC_LANG.CQCWFF A := by
      rw [hfeq]; exact hfrng _ (FUNCT_1.th3 hff.2 (hfdom.symm ▸ (ZFMISC_1.def2 _ _ _).mpr ⟨t, h, ht, hh, rfl⟩))
    have htn : QC_LANG1.symAdd A t n ∈ QC_LANG1.QCSymbols A := ((QC_LANG1.def40 hA ht).2 n hn).1
    have hgp : FUNCT_1.apply g (TARSKI.pair (QC_LANG1.symAdd A (XTUPLE_0.fst (TARSKI.pair t h)) n) (XTUPLE_0.snd (TARSKI.pair t h))) ∈ CQC_LANG.CQCWFF A := by
      rw [XTUPLE_0.fst_pair t h, XTUPLE_0.snd_pair t h, hgeq]
      exact hgrng _ (FUNCT_1.th3 hgf.2 (hgdom.symm ▸ (ZFMISC_1.def2 _ _ _).mpr ⟨_, h, htn, hh, rfl⟩))
    exact (CQC_LANG.th9 hA (CQC_LANG.CQCWFF_subset A _ hfp) (CQC_LANG.CQCWFF_subset A _ hgp)).mpr ⟨hfp, hgp⟩
  refine ⟨hmem, fun t h ht hh => ?_⟩
  unfold CON; rw [hspec.2.2 _ ((ZFMISC_1.def2 _ _ _).mpr ⟨t, h, ht, hh, rfl⟩),
    XTUPLE_0.fst_pair t h, XTUPLE_0.snd_pair t h]

/-- `CQC_SIM1` Lemma 1 (`Lm1`): `h +* (x .--> x.t) ∈ Funcs(bound_QC-variables(A), bound_QC-variables(A))`. -/
theorem override_bound_mem {A h x t : TarskiSet.{u}}
    (hh : h ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A))
    (hx : x ∈ QC_LANG1.boundQCVariables A) (ht : t ∈ QC_LANG1.QCSymbols A) :
    FUNCT_4.override h (FUNCOP_1.dotArrow x (QC_LANG3.boundVarOfSym t)) ∈
      FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A) := by
  obtain ⟨h', hhf, hheq, hhdom, hhrng⟩ := (FUNCT_2.def2 _ _ h).mp hh
  rw [hheq]
  let g := FUNCT_4.override h' (FUNCOP_1.dotArrow x (QC_LANG3.boundVarOfSym t))
  have hgfun : FUNCT_1.isFunction g := FUNCT_4.override_isFunction _ _
  have hddom : RELAT_1.dom (FUNCOP_1.dotArrow x (QC_LANG3.boundVarOfSym t)) = TARSKI.singleton x := by
    rw [FUNCOP_1.dotArrow_eq, (FUNCOP_1.th13 _ _).1]
  have hgdom : RELAT_1.dom g = QC_LANG1.boundQCVariables A := by
    apply TARSKI.th1; intro u
    rw [FUNCT_4.override_dom, XBOOLE_0.def3, hhdom, hddom, TARSKI.def1]
    exact ⟨fun hu => hu.elim id (fun hux => hux ▸ hx), Or.inl⟩
  have hgrng : RELAT_1.rng g ⊆ QC_LANG1.boundQCVariables A := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := (FUNCT_1.def3 hgfun.2).mp hv
    by_cases hux : u ∈ RELAT_1.dom (FUNCOP_1.dotArrow x (QC_LANG3.boundVarOfSym t))
    · rw [FUNCT_4.th13 hux]
      have heq : u = x := (TARSKI.def1 x u).mp (hddom ▸ hux)
      rw [heq, FUNCOP_1.th72 _ _]; exact QC_LANG3.boundVarOfSym_mem ht
    · rw [FUNCT_4.th11 hux]
      rw [hgdom] at hu
      exact hhrng _ (FUNCT_1.th3 hhf.2 (hhdom.symm ▸ hu))
  exact (FUNCT_2.def2 _ _ _).mpr ⟨g, hgfun, rfl, hgdom, hgrng⟩

/-- `CQC_SIM1:def 4` (`Def4`): `UNIVERSAL(x, f)`. -/
noncomputable def UNIVERSAL (A x f : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (SepDom A) (fun p =>
    let t := XTUPLE_0.fst p; let h := XTUPLE_0.snd p
    QC_LANG1.allForm (QC_LANG3.boundVarOfSym t)
      (FUNCT_1.apply f (TARSKI.pair (QC_LANG1.symSucc A t)
        (FUNCT_4.override h (FUNCOP_1.dotArrow x (QC_LANG3.boundVarOfSym t)))))))

theorem def4 {A x f : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A)
    (hf : f ∈ FUNCT_2.Funcs (SepDom A) (CQC_LANG.CQCWFF A)) :
    UNIVERSAL A x f ∈ FUNCT_2.Funcs (SepDom A) (CQC_LANG.CQCWFF A) ∧
      ∀ t h, t ∈ QC_LANG1.QCSymbols A →
        h ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A) →
        FUNCT_1.apply (UNIVERSAL A x f) (TARSKI.pair t h) =
          QC_LANG1.allForm (QC_LANG3.boundVarOfSym t)
            (FUNCT_1.apply f (TARSKI.pair (QC_LANG1.symSucc A t)
              (FUNCT_4.override h (FUNCOP_1.dotArrow x (QC_LANG3.boundVarOfSym t))))) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (SepDom A) (fun p =>
    let t := XTUPLE_0.fst p; let h := XTUPLE_0.snd p
    QC_LANG1.allForm (QC_LANG3.boundVarOfSym t)
      (FUNCT_1.apply f (TARSKI.pair (QC_LANG1.symSucc A t)
        (FUNCT_4.override h (FUNCOP_1.dotArrow x (QC_LANG3.boundVarOfSym t)))))))
  obtain ⟨f', hff, hfeq, hfdom, hfrng⟩ := (FUNCT_2.def2 _ _ f).mp hf
  have hmem : UNIVERSAL A x f ∈ FUNCT_2.Funcs (SepDom A) (CQC_LANG.CQCWFF A) := by
    refine (FUNCT_2.def2 _ _ _).mpr ⟨UNIVERSAL A x f, hspec.1, rfl, hspec.2.1, ?_⟩
    intro y hy
    obtain ⟨p, hp, rfl⟩ := (FUNCT_1.def3 hspec.1.2).mp hy
    rw [hspec.2.1] at hp; rw [hspec.2.2 p hp]
    obtain ⟨t, h, ht, hh, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
    dsimp only; rw [XTUPLE_0.fst_pair t h, XTUPLE_0.snd_pair t h]
    have hfp : FUNCT_1.apply f (TARSKI.pair (QC_LANG1.symSucc A t)
        (FUNCT_4.override h (FUNCOP_1.dotArrow x (QC_LANG3.boundVarOfSym t)))) ∈ CQC_LANG.CQCWFF A := by
      rw [hfeq]
      exact hfrng _ (FUNCT_1.th3 hff.2 (hfdom.symm ▸ (ZFMISC_1.def2 _ _ _).mpr
        ⟨_, _, (QC_LANG1.th27 hA).1, override_bound_mem hh hx ht, rfl⟩))
    exact (CQC_LANG.th13 hA (QC_LANG3.boundVarOfSym_mem ht) (CQC_LANG.CQCWFF_subset A _ hfp)).mpr hfp
  refine ⟨hmem, fun t h ht hh => ?_⟩
  unfold UNIVERSAL; rw [hspec.2.2 _ ((ZFMISC_1.def2 _ _ _).mpr ⟨t, h, ht, hh, rfl⟩)]
  dsimp only; rw [XTUPLE_0.fst_pair t h, XTUPLE_0.snd_pair t h]

/-- `CQC_SIM1` redefinition: `f * l` (`RELAT_1.comp l f`) is a `CQC-variable_list of k, A`. -/
theorem comp_CQCVariableList {A k l f : TarskiSet.{u}}
    (hl : CQC_LANG.isCQCVariableList k A l)
    (hf : f ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A)) :
    CQC_LANG.isCQCVariableList k A (RELAT_1.comp l f) := by
  obtain ⟨f', hff, hfeq, hfdom, hfrng⟩ := (FUNCT_2.def2 _ _ f).mp hf
  rw [hfeq]
  have hlfin : FINSEQ_1.isFinSequence l := hl.1.1.1
  have hlrng : RELAT_1.rng l ⊆ QC_LANG1.boundQCVariables A := hl.2
  have hcfun : FUNCT_1.isFunction (RELAT_1.comp l f') := FUNCT_1.comp_isFunction hlfin.1 hff
  have hcdom : RELAT_1.dom (RELAT_1.comp l f') = RELAT_1.dom l := by
    apply TARSKI.th1; intro u; rw [FUNCT_1.th11 hlfin.1.2]
    exact ⟨And.left, fun hu => ⟨hu, hfdom.symm ▸ hlrng _ (FUNCT_1.th3 hlfin.1.2 hu)⟩⟩
  have hcrng : RELAT_1.rng (RELAT_1.comp l f') ⊆ QC_LANG1.boundQCVariables A :=
    fun v hv => hfrng v (RELAT_1.th26 _ hv)
  have hcfin : FINSEQ_1.isFinSequence (RELAT_1.comp l f') := by
    have hndom := FINSEQ_1.def3 hlfin
    exact ⟨hcfun, FINSEQ_1.len l, FINSEQ_1.len_isNatural hlfin, hcdom.trans hndom.symm⟩
  have hclen : FINSEQ_1.len (RELAT_1.comp l f') = k := by
    rw [← hl.1.2]
    exact FINSEQ_1.len_eq_of_dom hcfin (FINSEQ_1.len_isNatural hlfin) (hcdom.trans (FINSEQ_1.def3 hlfin).symm)
  have hcqc : QC_LANG1.isQCVariableList k A (RELAT_1.comp l f') :=
    ⟨⟨hcfin, fun v hv => QC_LANG1.boundQCVariables_subset A v (hcrng v hv)⟩, hclen⟩
  exact ⟨hcqc, hcrng⟩

/-- `CQC_SIM1:def 5` (`Def5`): `ATOMIC(P, l)`. -/
noncomputable def ATOMIC (A P l : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (SepDom A) (fun p =>
    QC_LANG1.predApp P (RELAT_1.comp l (XTUPLE_0.snd p))))

theorem def5 {A k P l : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hk : ORDINAL1.isNatural k) (hP : P ∈ QC_LANG1.karyQCPredSymbols k A)
    (hl : CQC_LANG.isCQCVariableList k A l) :
    ATOMIC A P l ∈ FUNCT_2.Funcs (SepDom A) (CQC_LANG.CQCWFF A) ∧
      ∀ t h, t ∈ QC_LANG1.QCSymbols A →
        h ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A) →
        FUNCT_1.apply (ATOMIC A P l) (TARSKI.pair t h) = QC_LANG1.predApp P (RELAT_1.comp l h) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (SepDom A) (fun p =>
    QC_LANG1.predApp P (RELAT_1.comp l (XTUPLE_0.snd p))))
  have hmem : ATOMIC A P l ∈ FUNCT_2.Funcs (SepDom A) (CQC_LANG.CQCWFF A) := by
    refine (FUNCT_2.def2 _ _ _).mpr ⟨ATOMIC A P l, hspec.1, rfl, hspec.2.1, ?_⟩
    intro y hy
    obtain ⟨p, hp, rfl⟩ := (FUNCT_1.def3 hspec.1.2).mp hy
    rw [hspec.2.1] at hp; rw [hspec.2.2 p hp]
    obtain ⟨t, h, _, hh, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
    rw [XTUPLE_0.snd_pair t h]
    exact CQC_LANG.predApp_CQCWFF hA hk hP (comp_CQCVariableList hl hh)
  refine ⟨hmem, fun t h ht hh => ?_⟩
  unfold ATOMIC; rw [hspec.2.2 _ ((ZFMISC_1.def2 _ _ _).mpr ⟨t, h, ht, hh, rfl⟩), XTUPLE_0.snd_pair t h]

theorem quantNbrFunc_exists {A : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    ∃ F, CQC_LANG.isCQCRecFunc A ORDINAL1.omega (∅ : TarskiSet.{u})
      (fun _ _ _ => (∅ : TarskiSet.{u}))
      (fun y => y)
      (fun y1 y2 => y1 +ᶜ y2)
      (fun _ y => y +ᶜ FUNCT_3.one) F :=
  CQC_LANG.sch_CQCFuncEx hA
    (fun h0 => (XBOOLE_0.empty_iff ∅).mp (h0 ▸ (ORDINAL1.def12 ∅).mp ORDINAL1.empty_isNatural))
    ((ORDINAL1.def12 ∅).mp ORDINAL1.empty_isNatural)
    (fun _ _ _ _ _ _ => (ORDINAL1.def12 ∅).mp ORDINAL1.empty_isNatural)
    (fun _ hy => hy)
    (fun _ _ hy1 hy2 => AXIOMS.th2 hy1 hy2)
    (fun _ _ _ hy => AXIOMS.th2 hy ((ORDINAL1.def12 FUNCT_3.one).mp ARYTM_3.lm2))

/-- `CQC_SIM1:def 6` (`Def6`): `QuantNbr(p)` — number of quantifiers in `p ∈ CQC-WFF(A)`. -/
noncomputable def QuantNbr (A p : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : QC_LANG1.isQCAlphabet A then FUNCT_1.apply (Classical.choose (quantNbrFunc_exists h)) p else ∅

theorem QuantNbr_isNatural {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ CQC_LANG.CQCWFF A) :
    ORDINAL1.isNatural (QuantNbr A p) := by
  classical
  unfold QuantNbr; rw [dite_eq_left hA]
  have hspec := Classical.choose_spec (quantNbrFunc_exists hA)
  have hne : (ORDINAL1.omega : TarskiSet.{u}) ≠ ∅ :=
    fun h0 => (XBOOLE_0.empty_iff ∅).mp (h0 ▸ (ORDINAL1.def12 ∅).mp ORDINAL1.empty_isNatural)
  exact (ORDINAL1.def12 _).mpr (FUNCT_2.th5 hspec.1 hne hp)

theorem def6 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    ∃ F, FUNCT_2.isFunctionOf F (CQC_LANG.CQCWFF A) ORDINAL1.omega ∧
      QuantNbr A p = FUNCT_1.apply F p ∧
      FUNCT_1.apply F (QC_LANG1.VERUM A) = ∅ ∧
      (∀ k l P, ORDINAL1.isNatural k → CQC_LANG.isCQCVariableList k A l →
        P ∈ QC_LANG1.karyQCPredSymbols k A → FUNCT_1.apply F (QC_LANG1.predApp P l) = ∅) ∧
      ∀ r s x, r ∈ CQC_LANG.CQCWFF A → s ∈ CQC_LANG.CQCWFF A → x ∈ QC_LANG1.boundQCVariables A →
        FUNCT_1.apply F (QC_LANG1.negForm r) = FUNCT_1.apply F r ∧
        FUNCT_1.apply F (QC_LANG1.conjForm r s) = FUNCT_1.apply F r +ᶜ FUNCT_1.apply F s ∧
        FUNCT_1.apply F (QC_LANG1.allForm x r) = FUNCT_1.apply F r +ᶜ FUNCT_3.one := by
  classical
  have hspec := Classical.choose_spec (quantNbrFunc_exists hA)
  refine ⟨Classical.choose (quantNbrFunc_exists hA), hspec.1, by unfold QuantNbr; rw [dite_eq_left hA],
    hspec.2.1, fun k l P hk hl hP => hspec.2.2.1 k P l hk hP hl,
    fun r s x hr hs hx => ⟨hspec.2.2.2.1 r hr, hspec.2.2.2.2.1 r s hr hs, hspec.2.2.2.2.2 x r hx hr⟩⟩

/-- `CQC_SIM1:14` (unlabeled) — `QuantNbr(VERUM(A)) = 0`. -/
theorem th14 {A : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    QuantNbr A (QC_LANG1.VERUM A) = ∅ := by
  classical
  unfold QuantNbr; rw [dite_eq_left hA]
  exact (Classical.choose_spec (quantNbrFunc_exists hA)).2.1

/-- `CQC_SIM1:15` (unlabeled) — `QuantNbr(P!ll) = 0`. -/
theorem th15 {A k P ll : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hk : ORDINAL1.isNatural k) (hP : P ∈ QC_LANG1.karyQCPredSymbols k A)
    (hll : CQC_LANG.isCQCVariableList k A ll) :
    QuantNbr A (QC_LANG1.predApp P ll) = ∅ := by
  classical
  unfold QuantNbr; rw [dite_eq_left hA]
  exact (Classical.choose_spec (quantNbrFunc_exists hA)).2.2.1 k P ll hk hP hll

/-- `CQC_SIM1:16` (unlabeled) — `QuantNbr('not' p) = QuantNbr(p)`. -/
theorem th16 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ CQC_LANG.CQCWFF A) :
    QuantNbr A (QC_LANG1.negForm p) = QuantNbr A p := by
  classical
  simp only [QuantNbr, dite_eq_left hA]
  exact (Classical.choose_spec (quantNbrFunc_exists hA)).2.2.2.1 p hp

/-- `CQC_SIM1:17` (unlabeled) — `QuantNbr(p '&' q) = QuantNbr(p) + QuantNbr(q)`. -/
theorem th17 {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ CQC_LANG.CQCWFF A) (hq : q ∈ CQC_LANG.CQCWFF A) :
    QuantNbr A (QC_LANG1.conjForm p q) = QuantNbr A p +ᶜ QuantNbr A q := by
  classical
  simp only [QuantNbr, dite_eq_left hA]
  exact (Classical.choose_spec (quantNbrFunc_exists hA)).2.2.2.2.1 p q hp hq

/-- `CQC_SIM1:18` (unlabeled) — `QuantNbr(All(x, p)) = QuantNbr(p) + 1`. -/
theorem th18 {A x p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hx : x ∈ QC_LANG1.boundQCVariables A) (hp : p ∈ CQC_LANG.CQCWFF A) :
    QuantNbr A (QC_LANG1.allForm x p) = QuantNbr A p +ᶜ FUNCT_3.one := by
  classical
  simp only [QuantNbr, dite_eq_left hA]
  exact (Classical.choose_spec (quantNbrFunc_exists hA)).2.2.2.2.2 x p hx hp

/-- `CQC_SIM1` redefinition: `f.x ∈ Funcs(SepDom A, CQC-WFF(A))`. -/
theorem apply_mem_SepFuncs {A f x : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hf : FUNCT_2.isFunctionOf f (CQC_LANG.CQCWFF A) (FUNCT_2.Funcs (SepDom A) (CQC_LANG.CQCWFF A)))
    (hx : x ∈ CQC_LANG.CQCWFF A) :
    FUNCT_1.apply f x ∈ FUNCT_2.Funcs (SepDom A) (CQC_LANG.CQCWFF A) := by
  have hne : FUNCT_2.Funcs (SepDom A) (CQC_LANG.CQCWFF A) ≠ ∅ := by
    let c := FUNCOP_1.mapsTo (SepDom A) (QC_LANG1.VERUM A)
    exact fun h0 => (XBOOLE_0.empty_iff c).mp (h0 ▸ (FUNCT_2.def2 _ _ _).mpr
      ⟨c, FUNCOP_1.mapsTo_isFunction _ _, rfl, (FUNCOP_1.th13 _ _).1, fun y hy => by
        obtain ⟨u, hu, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction _ _).2).mp hy
        rw [(FUNCOP_1.th13 _ _).1] at hu; rw [FUNCOP_1.th7 hu]; exact CQC_LANG.th6 hA⟩)
  exact FUNCT_2.th5 hf hne hx

theorem sepFunc_exists {A : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    ∃ F, FUNCT_2.isFunctionOf F (CQC_LANG.CQCWFF A) (FUNCT_2.Funcs (SepDom A) (CQC_LANG.CQCWFF A)) ∧
      FUNCT_1.apply F (QC_LANG1.VERUM A) = FUNCOP_1.mapsTo (SepDom A) (QC_LANG1.VERUM A) ∧
      (∀ k l P, ORDINAL1.isNatural k → CQC_LANG.isCQCVariableList k A l →
        P ∈ QC_LANG1.karyQCPredSymbols k A → FUNCT_1.apply F (QC_LANG1.predApp P l) = ATOMIC A P l) ∧
      ∀ r s x, r ∈ CQC_LANG.CQCWFF A → s ∈ CQC_LANG.CQCWFF A → x ∈ QC_LANG1.boundQCVariables A →
        FUNCT_1.apply F (QC_LANG1.negForm r) = NEGATIVE (SepDom A) (FUNCT_1.apply F r) ∧
        FUNCT_1.apply F (QC_LANG1.conjForm r s) = CON A (FUNCT_1.apply F r) (FUNCT_1.apply F s) (QuantNbr A r) ∧
        FUNCT_1.apply F (QC_LANG1.allForm x r) = UNIVERSAL A x (FUNCT_1.apply F r) := by
  have hV : FUNCOP_1.mapsTo (SepDom A) (QC_LANG1.VERUM A) ∈ FUNCT_2.Funcs (SepDom A) (CQC_LANG.CQCWFF A) :=
    (FUNCT_2.def2 _ _ _).mpr ⟨_, FUNCOP_1.mapsTo_isFunction _ _, rfl, (FUNCOP_1.th13 _ _).1, fun y hy => by
      obtain ⟨u, hu, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction _ _).2).mp hy
      rw [(FUNCOP_1.th13 _ _).1] at hu; rw [FUNCOP_1.th7 hu]; exact CQC_LANG.th6 hA⟩
  exact sch_CQCF2FuncEx (D := SepDom A) (E := CQC_LANG.CQCWFF A)
    (At := fun _ P l => ATOMIC A P l)
    (Neg := fun y _ => NEGATIVE (SepDom A) y)
    (Conj := fun y1 y2 r _ => CON A y1 y2 (QuantNbr A r))
    (Quant := fun x y _ => UNIVERSAL A x y)
    hA (SepDom_nonempty hA) (CQC_LANG.CQCWFF_nonempty hA) hV
    (fun k P l hk hP hl => (def5 hA hk hP hl).1)
    (fun y _ hy _ => (def2 hA hy).1)
    (fun y1 y2 r _ hy1 hy2 hr _ => (def3 hA hy1 hy2 (QuantNbr_isNatural hA hr)).1)
    (fun x y _ hx hy _ => (def4 hA hx hy).1)

/-- `CQC_SIM1:def 7` (`Def7`): `SepFunc(A)`. -/
noncomputable def SepFunc (A : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : QC_LANG1.isQCAlphabet A then Classical.choose (sepFunc_exists h) else ∅

theorem def7 {A : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    FUNCT_2.isFunctionOf (SepFunc A) (CQC_LANG.CQCWFF A) (FUNCT_2.Funcs (SepDom A) (CQC_LANG.CQCWFF A)) ∧
      FUNCT_1.apply (SepFunc A) (QC_LANG1.VERUM A) = FUNCOP_1.mapsTo (SepDom A) (QC_LANG1.VERUM A) ∧
      (∀ k l P, ORDINAL1.isNatural k → CQC_LANG.isCQCVariableList k A l →
        P ∈ QC_LANG1.karyQCPredSymbols k A → FUNCT_1.apply (SepFunc A) (QC_LANG1.predApp P l) = ATOMIC A P l) ∧
      ∀ r s x, r ∈ CQC_LANG.CQCWFF A → s ∈ CQC_LANG.CQCWFF A → x ∈ QC_LANG1.boundQCVariables A →
        FUNCT_1.apply (SepFunc A) (QC_LANG1.negForm r) = NEGATIVE (SepDom A) (FUNCT_1.apply (SepFunc A) r) ∧
        FUNCT_1.apply (SepFunc A) (QC_LANG1.conjForm r s) = CON A (FUNCT_1.apply (SepFunc A) r) (FUNCT_1.apply (SepFunc A) s) (QuantNbr A r) ∧
        FUNCT_1.apply (SepFunc A) (QC_LANG1.allForm x r) = UNIVERSAL A x (FUNCT_1.apply (SepFunc A) r) := by
  classical
  unfold SepFunc; rw [dite_eq_left hA]
  exact Classical.choose_spec (sepFunc_exists hA)

/-- `CQC_SIM1:def 8` (`Def8`): `SepFunc(p, t, f) = ((SepFunc(A)).p).[t, f]`. -/
noncomputable def SepFuncAt (A p t f : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (FUNCT_1.apply (SepFunc A) p) (TARSKI.pair t f)

theorem SepFuncAt_mem {A p t f : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ CQC_LANG.CQCWFF A) (ht : t ∈ QC_LANG1.QCSymbols A)
    (hf : f ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A)) :
    SepFuncAt A p t f ∈ CQC_LANG.CQCWFF A := by
  have hFp := apply_mem_SepFuncs hA (def7 hA).1 hp
  obtain ⟨g, hgf, hgeq, hgdom, hgrng⟩ := (FUNCT_2.def2 _ _ _).mp hFp
  unfold SepFuncAt; rw [hgeq]
  exact hgrng _ (FUNCT_1.th3 hgf.2 (hgdom.symm ▸ (ZFMISC_1.def2 _ _ _).mpr ⟨t, f, ht, hf, rfl⟩))

-- ============================================================
-- Section 6: Finiteness (Th19), MaxFinDomElem, NBI, index (Th20-Th24), SepVar (Th25-Th29)
-- ============================================================

/-- `CQC_SIM1:19` (`Th19`) — `still_not-bound_in p` is finite for every `p ∈ QC-WFF(A)`. -/
theorem th19 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ QC_LANG1.QCWFF A) :
    FINSET_1.isFinite (QC_LANG1.stillNotBoundIn A p) := by
  refine QC_LANG1.sch_QCInd hA (fun q => FINSET_1.isFinite (QC_LANG1.stillNotBoundIn A q)) ?_ ?_ ?_ ?_ ?_ p hp
  · intro k Q ll hk hQ hll
    rw [QC_LANG3.th5 hA hk hQ hll]
    have hfin : FINSEQ_1.isFinSequence ll := hll.1.1
    have hdom_fin : FINSET_1.isFinite (RELAT_1.dom ll) := by
      rw [← FINSEQ_1.def3 hfin]; exact FINSEQ_1.seg_isFinite (FINSEQ_1.len_isNatural hfin)
    have hrng_fin : FINSET_1.isFinite (RELAT_1.rng ll) := by
      have h1 : RELAT_1.rng ll = RELAT_1.image ll (RELAT_1.dom ll) := by
        apply TARSKI.th1; intro y; rw [FUNCT_1.def3 hfin.1.2, FUNCT_1.def6 hfin.1.2]
        exact ⟨fun ⟨x, hx, heq⟩ => ⟨x, hx, hx, heq⟩, fun ⟨x, hx, _, heq⟩ => ⟨x, hx, heq⟩⟩
      rw [h1]; exact FINSET_1.image_isFinite hfin.1 hdom_fin
    have hsub : QC_LANG1.stillNotBoundInList A ll ⊆ RELAT_1.rng ll := by
      intro v hv
      obtain ⟨_, i, hi_nat, h1, h2, heq⟩ := QC_LANG1.mem_stillNotBoundInList.mp hv
      exact (th9 hfin v).mpr ⟨i, hi_nat, h1, h2, heq⟩
    exact FINSET_1.subset_isFinite hsub hrng_fin
  · rw [QC_LANG3.th3 hA]; exact FINSET_1.empty_isFinite
  · intro q hq ih; rw [QC_LANG3.th7 hA hq]; exact ih
  · intro q r hq hr ihq ihr
    rw [QC_LANG3.th10 hA hq hr]
    exact FINSET_1.union_isFinite ihq ihr
  · intro x q hx hq ih
    rw [QC_LANG3.th12 hA hx hq]
    exact FINSET_1.subset_isFinite (fun _ hz => ((XBOOLE_0.def5 _ _ _).mp hz).1) ih

/-- `CQC_SIM1` Scheme 4 (`MaxFinDomElem`): maximum element in a nonempty finite subset under a total transitive relation. -/
theorem sch_MaxFinDomElem {D X : TarskiSet.{u}} {P : TarskiSet.{u} → TarskiSet.{u} → Prop}
    (hXfin : FINSET_1.isFinite X) (hXne : X ≠ ∅) (hXsub : X ⊆ D)
    (hTot : ∀ x y, x ∈ D → y ∈ D → P x y ∨ P y x)
    (hTrans : ∀ x y z, x ∈ D → y ∈ D → z ∈ D → P x y → P y z → P x z) :
    ∃ x, x ∈ D ∧ x ∈ X ∧ ∀ y, y ∈ X → P x y := by
  refine FINSET_1.sch_Finite (fun C => C ≠ ∅ → ∃ x, x ∈ D ∧ x ∈ C ∧ ∀ y, y ∈ C → P x y)
    hXfin (fun h0 => False.elim (h0 rfl)) (fun a C haX hCX ih _ => ?_) hXne
  by_cases hC0 : C = ∅
  · subst hC0
    have haD : a ∈ D := hXsub a haX
    refine ⟨a, haD, (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 a a).mpr rfl)), fun y hy => ?_⟩
    rcases (XBOOLE_0.def3 _ _ _).mp hy with h1 | h2
    · exact False.elim ((XBOOLE_0.empty_iff y).mp h1)
    · rw [(TARSKI.def1 a y).mp h2]; exact (hTot a a haD haD).elim id id
  · obtain ⟨m, hmD, hmC, hmax⟩ := ih hC0
    have haD : a ∈ D := hXsub a haX
    rcases hTot m a hmD haD with hma | ham
    · refine ⟨m, hmD, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hmC), fun y hy => ?_⟩
      rcases (XBOOLE_0.def3 _ _ _).mp hy with hyC | hya
      · exact hmax y hyC
      · rw [(TARSKI.def1 a y).mp hya]; exact hma
    · refine ⟨a, haD, (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 a a).mpr rfl)), fun y hy => ?_⟩
      rcases (XBOOLE_0.def3 _ _ _).mp hy with hyC | hya
      · exact hTrans a m y haD hmD (hXsub y (hCX y hyC)) ham (hmax y hyC)
      · rw [(TARSKI.def1 a y).mp hya]; exact (hTot a a haD haD).elim id id

/-- `CQC_SIM1:def 9` (`Def9`): `NBI p = {t ∈ QC-symbols(A) : ∀ u, t ≤ u → x.u ∉ still_not-bound_in p}`. -/
noncomputable def NBI (A p : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (QC_LANG1.QCSymbols A) (fun t =>
    ∀ u, u ∈ QC_LANG1.QCSymbols A → QC_LANG1.symLE A t u →
      QC_LANG3.boundVarOfSym u ∉ QC_LANG1.stillNotBoundIn A p)

theorem NBI_subset (A p : TarskiSet.{u}) : NBI A p ⊆ QC_LANG1.QCSymbols A :=
  fun _ ht => ((AXIOMS.sep_iff _ _ _).mp ht).1

/-- `CQC_SIM1` registration: `NBI p` is nonempty for `p ∈ CQC-WFF(A)` (and in fact any `p ∈ QC-WFF(A)`). -/
theorem NBI_nonempty {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ QC_LANG1.QCWFF A) :
    NBI A p ≠ ∅ := by
  by_cases h0 : QC_LANG1.stillNotBoundIn A p = ∅
  · have hmem : QC_LANG1.symZero A ∈ NBI A p :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨(QC_LANG1.def36 hA).1, fun u _ _ hm => (XBOOLE_0.empty_iff _).mp (h0 ▸ hm)⟩
    exact fun hem => (XBOOLE_0.empty_iff _).mp (hem ▸ hmem)
  · have hSfin : FINSET_1.isFinite (QC_LANG1.stillNotBoundIn A p) := th19 hA hp
    have hSsub : QC_LANG1.stillNotBoundIn A p ⊆ QC_LANG1.boundQCVariables A := ((QC_LANG1.def30 hA).2 p hp).1
    obtain ⟨g, hgfun, hgdom, hgapp⟩ := FUNCT_1.sch_Lambda (QC_LANG1.stillNotBoundIn A p) symOfBoundVar
    let Y := RELAT_1.image g (QC_LANG1.stillNotBoundIn A p)
    have hYfin : FINSET_1.isFinite Y := FINSET_1.image_isFinite hgfun hSfin
    have hYne : Y ≠ ∅ := by
      obtain ⟨b, hb⟩ := XBOOLE_0.th7 h0
      exact fun hY0 => (XBOOLE_0.empty_iff (symOfBoundVar b)).mp (hY0 ▸
        (FUNCT_1.def6 hgfun.2).mpr ⟨b, hgdom.symm ▸ hb, hb, (hgapp b hb).symm⟩)
    have hYsub : Y ⊆ QC_LANG1.QCSymbols A := by
      intro t ht
      obtain ⟨b, _, hb, rfl⟩ := (FUNCT_1.def6 hgfun.2).mp ht
      rw [hgapp b hb]; exact (def1 (hSsub b hb)).1
    obtain ⟨m, hmQ, _, hmax⟩ := sch_MaxFinDomElem (P := fun x y => QC_LANG1.symLE A y x) hYfin hYne hYsub
      (fun x y hx hy => (QC_LANG1.th24 hx hy).elim Or.inr Or.inl)
      (fun x y z hx hy hz hxy hyz => QC_LANG1.th21 hz hy hx hyz hxy)
    have hmem : QC_LANG1.symSucc A m ∈ NBI A p := by
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨(QC_LANG1.th27 hA).1, fun u hu hle hbin => ?_⟩
      have huY : u ∈ Y := (FUNCT_1.def6 hgfun.2).mpr ⟨QC_LANG3.boundVarOfSym u, hgdom.symm ▸ hbin, hbin,
        by rw [hgapp _ hbin, symOfBoundVar_boundVarOfSym]⟩
      have hum : QC_LANG1.symLE A u m := hmax u huY
      have hlt : QC_LANG1.symLT A m u := QC_LANG1.th30 hmQ (QC_LANG1.th27 hA (s := m)).1 hu (QC_LANG1.th27 hA (s := m)).2 hle
      exact hlt.2 (QC_LANG1.th23 hmQ hu hlt.1 hum).symm
    exact fun hem => (XBOOLE_0.empty_iff _).mp (hem ▸ hmem)

/-- `CQC_SIM1:def 10` (`Def10`): `index p = min (NBI p)`. -/
noncomputable def index (A p : TarskiSet.{u}) : TarskiSet.{u} :=
  QC_LANG1.symMin A (NBI A p)

theorem index_mem_NBI {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ QC_LANG1.QCWFF A) :
    index A p ∈ NBI A p ∧ ∀ t, t ∈ NBI A p → QC_LANG1.symLE A (index A p) t :=
  QC_LANG1.def35 (NBI_nonempty hA hp) (NBI_subset A p)

theorem index_mem_QCSymbols {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ QC_LANG1.QCWFF A) :
    index A p ∈ QC_LANG1.QCSymbols A :=
  NBI_subset A p _ (index_mem_NBI hA hp).1

/-- `CQC_SIM1:20` (`Th20`) — `index p = 0(A) ↔ p is closed`. -/
theorem th20 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ CQC_LANG.CQCWFF A) :
    index A p = QC_LANG1.symZero A ↔ QC_LANG1.isClosed A p := by
  have hqc := CQC_LANG.CQCWFF_subset A p hp
  constructor
  · intro hidx
    apply TARSKI.th1; intro b
    rw [XBOOLE_0.empty_iff]; refine ⟨fun hb => ?_, False.elim⟩
    have hbB : b ∈ QC_LANG1.boundQCVariables A := ((QC_LANG1.def30 hA).2 p hqc).1 b hb
    have ht : symOfBoundVar b ∈ QC_LANG1.QCSymbols A := (def1 hbB).1
    have h0le : QC_LANG1.symLE A (QC_LANG1.symZero A) (symOfBoundVar b) := (QC_LANG1.def36 hA).2 _ ht
    have h0mem : QC_LANG1.symZero A ∈ NBI A p := hidx ▸ (index_mem_NBI hA hqc).1
    rw [NBI] at h0mem
    have hnbi := ((AXIOMS.sep_iff _ _ _).mp h0mem).2 (symOfBoundVar b) ht h0le
    rw [(def1 hbB).2] at hnbi; exact hnbi hb
  · intro hcl
    have h0in : QC_LANG1.symZero A ∈ NBI A p :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨(QC_LANG1.def36 hA).1, fun u _ _ hm => (XBOOLE_0.empty_iff _).mp (hcl ▸ hm)⟩
    exact (QC_LANG1.th23 (index_mem_QCSymbols hA hqc) (QC_LANG1.def36 hA).1
      ((index_mem_NBI hA hqc).2 _ h0in) ((QC_LANG1.def36 hA).2 _ (index_mem_QCSymbols hA hqc))).symm

/-- `CQC_SIM1:21` (`Th21`) — `x.t ∈ still_not-bound_in p → t < index p`. -/
theorem th21 {A p t : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ CQC_LANG.CQCWFF A)
    (ht : t ∈ QC_LANG1.QCSymbols A) (hin : QC_LANG3.boundVarOfSym t ∈ QC_LANG1.stillNotBoundIn A p) :
    QC_LANG1.symLT A t (index A p) := by
  have hqc := CQC_LANG.CQCWFF_subset A p hp
  have hidxQ := index_mem_QCSymbols hA hqc
  have hnotle : ¬ QC_LANG1.symLE A (index A p) t := fun hle =>
    ((AXIOMS.sep_iff _ _ _).mp (index_mem_NBI hA hqc).1).2 t ht hle hin
  rcases QC_LANG1.th24 ht hidxQ with h1 | h2
  · exact ⟨h1, fun heq => hnotle (heq ▸ QC_LANG1.th22 ht)⟩
  · exact False.elim (hnotle h2)

/-- `CQC_SIM1:22` (`Th22`) — `index VERUM(A) = 0(A)`. -/
theorem th22 {A : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    index A (QC_LANG1.VERUM A) = QC_LANG1.symZero A :=
  (th20 hA (CQC_LANG.th6 hA)).mpr (QC_LANG3.th3 hA)

/-- `CQC_SIM1:23` (`Th23`) — `index ('not' p) = index p`. -/
theorem th23 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ CQC_LANG.CQCWFF A) :
    index A (QC_LANG1.negForm p) = index A p := by
  unfold index NBI; rw [QC_LANG3.th7 hA (CQC_LANG.CQCWFF_subset A p hp)]

/-- `CQC_SIM1:24` (unlabeled) — `index p ≤ index(p '&' q) ∧ index q ≤ index(p '&' q)`. -/
theorem th24 {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ CQC_LANG.CQCWFF A) (hq : q ∈ CQC_LANG.CQCWFF A) :
    QC_LANG1.symLE A (index A p) (index A (QC_LANG1.conjForm p q)) ∧
      QC_LANG1.symLE A (index A q) (index A (QC_LANG1.conjForm p q)) := by
  have hpq : QC_LANG1.conjForm p q ∈ QC_LANG1.QCWFF A :=
    QC_LANG1.conjForm_mem hA (CQC_LANG.CQCWFF_subset A p hp) (CQC_LANG.CQCWFF_subset A q hq)
  have hsub1 : NBI A (QC_LANG1.conjForm p q) ⊆ NBI A p := by
    intro t ht; have ⟨htQ, hfor⟩ := (AXIOMS.sep_iff _ _ _).mp ht
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨htQ, fun u hu hle hin => hfor u hu hle ?_⟩
    rw [QC_LANG3.th10 hA (CQC_LANG.CQCWFF_subset A p hp) (CQC_LANG.CQCWFF_subset A q hq)]
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hin)
  have hsub2 : NBI A (QC_LANG1.conjForm p q) ⊆ NBI A q := by
    intro t ht; have ⟨htQ, hfor⟩ := (AXIOMS.sep_iff _ _ _).mp ht
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨htQ, fun u hu hle hin => hfor u hu hle ?_⟩
    rw [QC_LANG3.th10 hA (CQC_LANG.CQCWFF_subset A p hp) (CQC_LANG.CQCWFF_subset A q hq)]
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hin)
  exact ⟨QC_LANG1.th28 (NBI_nonempty hA hpq) (NBI_subset A p) hsub1,
         QC_LANG1.th28 (NBI_nonempty hA hpq) (NBI_subset A q) hsub2⟩

/-- `CQC_SIM1:def 11` (`Def11`): `SepVar(p) = SepFunc(p, index p, id(bound_QC-variables(A)))`. -/
noncomputable def SepVar (A p : TarskiSet.{u}) : TarskiSet.{u} :=
  SepFuncAt A p (index A p) (RELAT_1.id (QC_LANG1.boundQCVariables A))

theorem SepVar_mem {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ CQC_LANG.CQCWFF A) :
    SepVar A p ∈ CQC_LANG.CQCWFF A :=
  SepFuncAt_mem hA hp (index_mem_QCSymbols hA (CQC_LANG.CQCWFF_subset A p hp)) (id_mem_Funcs _)

/-- `CQC_SIM1:25` (unlabeled) — `SepVar(VERUM(A)) = VERUM(A)`. -/
theorem th25 {A : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    SepVar A (QC_LANG1.VERUM A) = QC_LANG1.VERUM A := by
  unfold SepVar SepFuncAt
  rw [(def7 hA).2.1]
  exact FUNCOP_1.th7 ((ZFMISC_1.def2 _ _ _).mpr
    ⟨index A (QC_LANG1.VERUM A), RELAT_1.id _, index_mem_QCSymbols hA (QC_LANG1.VERUM_mem hA), id_mem_Funcs _, rfl⟩)

/-- `CQC_SIM1` Scheme 5 (`CQCInd`): structural induction on `CQC-WFF(A)`. -/
theorem sch_CQCInd {A : TarskiSet.{u}} {P : TarskiSet.{u} → Prop} (hA : QC_LANG1.isQCAlphabet A)
    (hV : P (QC_LANG1.VERUM A))
    (hAt : ∀ k P_sym l, ORDINAL1.isNatural k → P_sym ∈ QC_LANG1.karyQCPredSymbols k A →
      CQC_LANG.isCQCVariableList k A l → P (QC_LANG1.predApp P_sym l))
    (hNeg : ∀ r, r ∈ CQC_LANG.CQCWFF A → P r → P (QC_LANG1.negForm r))
    (hConj : ∀ r s, r ∈ CQC_LANG.CQCWFF A → s ∈ CQC_LANG.CQCWFF A → P r → P s → P (QC_LANG1.conjForm r s))
    (hAll : ∀ x r, x ∈ QC_LANG1.boundQCVariables A → r ∈ CQC_LANG.CQCWFF A → P r → P (QC_LANG1.allForm x r)) :
    ∀ r, r ∈ CQC_LANG.CQCWFF A → P r :=
  CQC_LANG.sch_CQCInd hA hV hAt hNeg hConj hAll

/-- `CQC_SIM1:26` (`Th26`) — `SepVar(P!ll) = P!ll`. -/
theorem th26 {A k P ll : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hk : ORDINAL1.isNatural k) (hP : P ∈ QC_LANG1.karyQCPredSymbols k A)
    (hll : CQC_LANG.isCQCVariableList k A ll) :
    SepVar A (QC_LANG1.predApp P ll) = QC_LANG1.predApp P ll := by
  have hmem := CQC_LANG.predApp_CQCWFF hA hk hP hll
  unfold SepVar SepFuncAt
  rw [(def7 hA).2.2.1 k ll P hk hll hP,
      (def5 hA hk hP hll).2 _ _ (index_mem_QCSymbols hA (CQC_LANG.CQCWFF_subset A _ hmem)) (id_mem_Funcs _)]
  have hlrng : RELAT_1.rng ll ⊆ QC_LANG1.boundQCVariables A := hll.2
  have hcomp : RELAT_1.comp ll (RELAT_1.id (QC_LANG1.boundQCVariables A)) = ll :=
    RELAT_1.th53 hll.1.1.1.1.1 hlrng
  rw [hcomp]

/-- `CQC_SIM1:27` (unlabeled) — `p is atomic → SepVar p = p`. -/
theorem th27 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ CQC_LANG.CQCWFF A) (hAt : QC_LANG1.isAtomic A p) :
    SepVar A p = p := by
  obtain ⟨k, P, ll, hk, hP, hll, rfl⟩ := th5 hA hp hAt
  exact th26 hA hk hP hll

/-- `CQC_SIM1:28` (`Th28`) — `SepVar ('not' p) = 'not' (SepVar p)`. -/
theorem th28 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ CQC_LANG.CQCWFF A) :
    SepVar A (QC_LANG1.negForm p) = QC_LANG1.negForm (SepVar A p) := by
  obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 (QC_LANG1.boundQCVariables_nonempty hA)
  have hFp := apply_mem_SepFuncs hA (def7 hA).1 hp
  unfold SepVar SepFuncAt
  rw [((def7 hA).2.2.2 p p x0 hp hp hx0).1, th23 hA hp,
      (def2 hA hFp).2 _ ((ZFMISC_1.def2 _ _ _).mpr ⟨index A p, RELAT_1.id _, index_mem_QCSymbols hA (CQC_LANG.CQCWFF_subset A p hp), id_mem_Funcs _, rfl⟩)]

/-- `CQC_SIM1:29` (unlabeled) — `p is negative ∧ q = the_argument_of p → SepVar p = 'not' (SepVar q)`. -/
theorem th29 {A p q : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ CQC_LANG.CQCWFF A) (hNeg : QC_LANG1.isNegative A p)
    (hq : q = QC_LANG1.theArgumentOf A p) :
    SepVar A p = QC_LANG1.negForm (SepVar A q) := by
  obtain ⟨r, hr, rfl⟩ := th6 hA hp hNeg
  rw [QC_LANG2.th1 hA (CQC_LANG.CQCWFF_subset A r hr)] at hq
  rw [hq]; exact th28 hA hr

-- ============================================================
-- Section 7: SepQuadruples (Def12-Def13, Th30-Th43), SepVar Preservation (Th44-Th45), Similarity (Def14, Th46)
-- ============================================================

/-- Product space `[:CQC-WFF(A), QC-symbols(A), Fin bound_QC-variables(A), Funcs(bound_QC-variables(A), bound_QC-variables(A)):]`. -/
noncomputable def QuadSpace (A : TarskiSet.{u}) : TarskiSet.{u} :=
  ZFMISC_1.product4 (CQC_LANG.CQCWFF A) (QC_LANG1.QCSymbols A)
    (FINSUB_1.Fin (QC_LANG1.boundQCVariables A))
    (FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A))

private theorem mem_QuadSpace {A q t K f : TarskiSet.{u}} :
    XTUPLE_0.quadruple q t K f ∈ QuadSpace A ↔
      q ∈ CQC_LANG.CQCWFF A ∧ t ∈ QC_LANG1.QCSymbols A ∧
      K ∈ FINSUB_1.Fin (QC_LANG1.boundQCVariables A) ∧
      f ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A) := by
  unfold QuadSpace ZFMISC_1.product4 XTUPLE_0.quadruple
  rw [ZFMISC_1.def2]; constructor
  · rintro ⟨a, b, ha, hb, heq⟩
    have ⟨h1, h2⟩ := XTUPLE_0.th1 heq
    rw [← h1] at ha; rw [← h2] at hb
    obtain ⟨a1, b1, ha1, hb1, heq1⟩ := (ZFMISC_1.def2 _ _ _).mp ha
    have ⟨h3, h4⟩ := XTUPLE_0.th1 heq1
    rw [← h3] at ha1; rw [← h4] at hb1
    obtain ⟨a2, b2, ha2, hb2, heq2⟩ := (ZFMISC_1.def2 _ _ _).mp ha1
    have ⟨h5, h6⟩ := XTUPLE_0.th1 heq2
    exact ⟨h5 ▸ ha2, h6 ▸ hb2, hb1, hb⟩
  · rintro ⟨hq, ht, hK, hf⟩
    exact ⟨TARSKI.pair (TARSKI.pair q t) K, f,
      (ZFMISC_1.def2 _ _ _).mpr ⟨TARSKI.pair q t, K, (ZFMISC_1.def2 _ _ _).mpr ⟨q, t, hq, ht, rfl⟩, hK, rfl⟩, hf, rfl⟩

private theorem quadruple_inj {a1 b1 c1 d1 a2 b2 c2 d2 : TarskiSet.{u}}
    (h : XTUPLE_0.quadruple a1 b1 c1 d1 = XTUPLE_0.quadruple a2 b2 c2 d2) :
    a1 = a2 ∧ b1 = b2 ∧ c1 = c2 ∧ d1 = d2 := by
  unfold XTUPLE_0.quadruple at h
  have ⟨h1, hd⟩ := XTUPLE_0.th1 h
  have ⟨h2, hc⟩ := XTUPLE_0.th1 h1
  have ⟨ha, hb⟩ := XTUPLE_0.th1 h2
  exact ⟨ha, hb, hc, hd⟩

private theorem empty_mem_Fin (X : TarskiSet.{u}) : (∅ : TarskiSet.{u}) ∈ FINSUB_1.Fin X :=
  (FINSUB_1.def5 X ∅).mpr ⟨fun _ h => False.elim ((XBOOLE_0.empty_iff _).mp h), FINSET_1.empty_isFinite⟩

private theorem union_sing_mem_Fin {X K x : TarskiSet.{u}}
    (hK : K ∈ FINSUB_1.Fin X) (hx : x ∈ X) :
    K ∪ TARSKI.singleton x ∈ FINSUB_1.Fin X := by
  have ⟨hKsub, hKfin⟩ := (FINSUB_1.def5 X K).mp hK
  refine (FINSUB_1.def5 X _).mpr ⟨fun z hz => ((XBOOLE_0.def3 _ _ _).mp hz).elim (hKsub z) (fun h => (TARSKI.def1 x z).mp h ▸ hx),
    FINSET_1.union_isFinite hKfin (FINSET_1.singleton_isFinite x)⟩

/-- `CQC_SIM1:def 12` (`Def12`): `X is_Sep-closed_on p`. -/
def isSepClosedOn (A p X : TarskiSet.{u}) : Prop :=
  XTUPLE_0.quadruple p (index A p) ∅ (RELAT_1.id (QC_LANG1.boundQCVariables A)) ∈ X ∧
  (∀ q t K f, q ∈ CQC_LANG.CQCWFF A → t ∈ QC_LANG1.QCSymbols A →
    K ∈ FINSUB_1.Fin (QC_LANG1.boundQCVariables A) →
    f ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A) →
    XTUPLE_0.quadruple (QC_LANG1.negForm q) t K f ∈ X → XTUPLE_0.quadruple q t K f ∈ X) ∧
  (∀ q r t K f, q ∈ CQC_LANG.CQCWFF A → r ∈ CQC_LANG.CQCWFF A → t ∈ QC_LANG1.QCSymbols A →
    K ∈ FINSUB_1.Fin (QC_LANG1.boundQCVariables A) →
    f ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A) →
    XTUPLE_0.quadruple (QC_LANG1.conjForm q r) t K f ∈ X →
    XTUPLE_0.quadruple q t K f ∈ X ∧ XTUPLE_0.quadruple r (QC_LANG1.symAdd A t (QuantNbr A q)) K f ∈ X) ∧
  (∀ q x t K f, q ∈ CQC_LANG.CQCWFF A → x ∈ QC_LANG1.boundQCVariables A → t ∈ QC_LANG1.QCSymbols A →
    K ∈ FINSUB_1.Fin (QC_LANG1.boundQCVariables A) →
    f ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A) →
    XTUPLE_0.quadruple (QC_LANG1.allForm x q) t K f ∈ X →
    XTUPLE_0.quadruple q (QC_LANG1.symSucc A t) (K ∪ TARSKI.singleton x)
      (FUNCT_4.override f (FUNCOP_1.dotArrow x (QC_LANG3.boundVarOfSym t))) ∈ X)

/-- `CQC_SIM1:def 13` (`Def13`): `SepQuadruples p` — smallest `Sep-closed_on p` subset of `QuadSpace A`. -/
noncomputable def SepQuadruples (A p : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (QuadSpace A) (fun z => ∀ D, D ⊆ QuadSpace A → isSepClosedOn A p D → z ∈ D)

theorem QuadSpace_isSepClosedOn {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hp : p ∈ CQC_LANG.CQCWFF A) :
    isSepClosedOn A p (QuadSpace A) := by
  refine ⟨mem_QuadSpace.mpr ⟨hp, index_mem_QCSymbols hA (CQC_LANG.CQCWFF_subset A p hp), empty_mem_Fin _, id_mem_Funcs _⟩,
    fun q t K f hq ht hK hf _ => mem_QuadSpace.mpr ⟨hq, ht, hK, hf⟩,
    fun q r t K f hq hr ht hK hf _ => ⟨mem_QuadSpace.mpr ⟨hq, ht, hK, hf⟩,
      mem_QuadSpace.mpr ⟨hr, ((QC_LANG1.def40 hA ht).2 _ (QuantNbr_isNatural hA hq)).1, hK, hf⟩⟩,
    fun q x t K f hq hx ht hK hf _ => mem_QuadSpace.mpr
      ⟨hq, (QC_LANG1.th27 hA).1, union_sing_mem_Fin hK hx, override_bound_mem hf hx ht⟩⟩

theorem def13 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ CQC_LANG.CQCWFF A) :
    SepQuadruples A p ⊆ QuadSpace A ∧ isSepClosedOn A p (SepQuadruples A p) ∧
      ∀ D, D ⊆ QuadSpace A → isSepClosedOn A p D → SepQuadruples A p ⊆ D := by
  refine ⟨fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).1, ?_, fun D hD hcl z hz => ((AXIOMS.sep_iff _ _ _).mp hz).2 D hD hcl⟩
  have hQ := QuadSpace_isSepClosedOn hA hp
  refine ⟨(AXIOMS.sep_iff _ _ _).mpr ⟨hQ.1, fun D _ hcl => hcl.1⟩,
    fun q t K f hq ht hK hf hin => (AXIOMS.sep_iff _ _ _).mpr ⟨hQ.2.1 q t K f hq ht hK hf (mem_QuadSpace.mpr ⟨(CQC_LANG.th8 hA (CQC_LANG.CQCWFF_subset A q hq)).mpr hq, ht, hK, hf⟩),
      fun D hD hcl => hcl.2.1 q t K f hq ht hK hf (((AXIOMS.sep_iff _ _ _).mp hin).2 D hD hcl)⟩,
    fun q r t K f hq hr ht hK hf hin =>
      ⟨(AXIOMS.sep_iff _ _ _).mpr ⟨(hQ.2.2.1 q r t K f hq hr ht hK hf (mem_QuadSpace.mpr ⟨(CQC_LANG.th9 hA (CQC_LANG.CQCWFF_subset A q hq) (CQC_LANG.CQCWFF_subset A r hr)).mpr ⟨hq, hr⟩, ht, hK, hf⟩)).1,
        fun D hD hcl => (hcl.2.2.1 q r t K f hq hr ht hK hf (((AXIOMS.sep_iff _ _ _).mp hin).2 D hD hcl)).1⟩,
       (AXIOMS.sep_iff _ _ _).mpr ⟨(hQ.2.2.1 q r t K f hq hr ht hK hf (mem_QuadSpace.mpr ⟨(CQC_LANG.th9 hA (CQC_LANG.CQCWFF_subset A q hq) (CQC_LANG.CQCWFF_subset A r hr)).mpr ⟨hq, hr⟩, ht, hK, hf⟩)).2,
        fun D hD hcl => (hcl.2.2.1 q r t K f hq hr ht hK hf (((AXIOMS.sep_iff _ _ _).mp hin).2 D hD hcl)).2⟩⟩,
    fun q x t K f hq hx ht hK hf hin => (AXIOMS.sep_iff _ _ _).mpr
      ⟨hQ.2.2.2 q x t K f hq hx ht hK hf (mem_QuadSpace.mpr ⟨(CQC_LANG.th13 hA hx (CQC_LANG.CQCWFF_subset A q hq)).mpr hq, ht, hK, hf⟩),
       fun D hD hcl => hcl.2.2.2 q x t K f hq hx ht hK hf (((AXIOMS.sep_iff _ _ _).mp hin).2 D hD hcl)⟩⟩

/-- `CQC_SIM1:30` (`Th30`) — `[p, index p, ∅, id] ∈ SepQuadruples p`. -/
theorem th30 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ CQC_LANG.CQCWFF A) :
    XTUPLE_0.quadruple p (index A p) ∅ (RELAT_1.id (QC_LANG1.boundQCVariables A)) ∈ SepQuadruples A p :=
  (def13 hA hp).2.1.1

/-- `CQC_SIM1:31` (`Th31`) — `['not' q, t, K, f] ∈ SepQuadruples p → [q, t, K, f] ∈ SepQuadruples p`. -/
theorem th31 {A p q t K f : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ CQC_LANG.CQCWFF A)
    (hq : q ∈ CQC_LANG.CQCWFF A) (ht : t ∈ QC_LANG1.QCSymbols A)
    (hK : K ∈ FINSUB_1.Fin (QC_LANG1.boundQCVariables A))
    (hf : f ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A))
    (hin : XTUPLE_0.quadruple (QC_LANG1.negForm q) t K f ∈ SepQuadruples A p) :
    XTUPLE_0.quadruple q t K f ∈ SepQuadruples A p :=
  (def13 hA hp).2.1.2.1 q t K f hq ht hK hf hin

/-- `CQC_SIM1:32` (`Th32`) — `[q '&' r, t, K, f] ∈ SepQuadruples p → [q, t, K, f] ∈ SepQuadruples p ∧ [r, t + QuantNbr q, K, f] ∈ SepQuadruples p`. -/
theorem th32 {A p q r t K f : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ CQC_LANG.CQCWFF A)
    (hq : q ∈ CQC_LANG.CQCWFF A) (hr : r ∈ CQC_LANG.CQCWFF A) (ht : t ∈ QC_LANG1.QCSymbols A)
    (hK : K ∈ FINSUB_1.Fin (QC_LANG1.boundQCVariables A))
    (hf : f ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A))
    (hin : XTUPLE_0.quadruple (QC_LANG1.conjForm q r) t K f ∈ SepQuadruples A p) :
    XTUPLE_0.quadruple q t K f ∈ SepQuadruples A p ∧
      XTUPLE_0.quadruple r (QC_LANG1.symAdd A t (QuantNbr A q)) K f ∈ SepQuadruples A p :=
  (def13 hA hp).2.1.2.2.1 q r t K f hq hr ht hK hf hin

/-- `CQC_SIM1:33` (`Th33`) — `[All(x, q), t, K, f] ∈ SepQuadruples p → [q, t++, K ∪ {x}, f +* (x .--> x.t)] ∈ SepQuadruples p`. -/
theorem th33 {A p q x t K f : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ CQC_LANG.CQCWFF A)
    (hq : q ∈ CQC_LANG.CQCWFF A) (hx : x ∈ QC_LANG1.boundQCVariables A) (ht : t ∈ QC_LANG1.QCSymbols A)
    (hK : K ∈ FINSUB_1.Fin (QC_LANG1.boundQCVariables A))
    (hf : f ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A))
    (hin : XTUPLE_0.quadruple (QC_LANG1.allForm x q) t K f ∈ SepQuadruples A p) :
    XTUPLE_0.quadruple q (QC_LANG1.symSucc A t) (K ∪ TARSKI.singleton x)
      (FUNCT_4.override f (FUNCOP_1.dotArrow x (QC_LANG3.boundVarOfSym t))) ∈ SepQuadruples A p :=
  (def13 hA hp).2.1.2.2.2 q x t K f hq hx ht hK hf hin

/-- `CQC_SIM1:34` (`Th34`) — inversion lemma for `SepQuadruples p`. -/
theorem th34 {A p q t K f : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ CQC_LANG.CQCWFF A)
    (_hq : q ∈ CQC_LANG.CQCWFF A) (_ht : t ∈ QC_LANG1.QCSymbols A)
    (_hK : K ∈ FINSUB_1.Fin (QC_LANG1.boundQCVariables A))
    (_hf : f ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A))
    (hin : XTUPLE_0.quadruple q t K f ∈ SepQuadruples A p) :
    XTUPLE_0.quadruple q t K f = XTUPLE_0.quadruple p (index A p) ∅ (RELAT_1.id (QC_LANG1.boundQCVariables A)) ∨
    XTUPLE_0.quadruple (QC_LANG1.negForm q) t K f ∈ SepQuadruples A p ∨
    (∃ r, r ∈ CQC_LANG.CQCWFF A ∧ XTUPLE_0.quadruple (QC_LANG1.conjForm q r) t K f ∈ SepQuadruples A p) ∨
    (∃ r u, r ∈ CQC_LANG.CQCWFF A ∧ u ∈ QC_LANG1.QCSymbols A ∧
      t = QC_LANG1.symAdd A u (QuantNbr A r) ∧ XTUPLE_0.quadruple (QC_LANG1.conjForm r q) u K f ∈ SepQuadruples A p) ∨
    (∃ x u h, x ∈ QC_LANG1.boundQCVariables A ∧ u ∈ QC_LANG1.QCSymbols A ∧
      h ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A) ∧
      QC_LANG1.symSucc A u = t ∧ FUNCT_4.override h (FUNCOP_1.dotArrow x (QC_LANG3.boundVarOfSym u)) = f ∧
      (XTUPLE_0.quadruple (QC_LANG1.allForm x q) u K h ∈ SepQuadruples A p ∨
       XTUPLE_0.quadruple (QC_LANG1.allForm x q) u (K \ TARSKI.singleton x) h ∈ SepQuadruples A p)) := by
  let P : TarskiSet.{u} → Prop := fun z =>
    ∃ q' t' K' f', z = XTUPLE_0.quadruple q' t' K' f' ∧
      (XTUPLE_0.quadruple q' t' K' f' = XTUPLE_0.quadruple p (index A p) ∅ (RELAT_1.id (QC_LANG1.boundQCVariables A)) ∨
       XTUPLE_0.quadruple (QC_LANG1.negForm q') t' K' f' ∈ SepQuadruples A p ∨
       (∃ r, r ∈ CQC_LANG.CQCWFF A ∧ XTUPLE_0.quadruple (QC_LANG1.conjForm q' r) t' K' f' ∈ SepQuadruples A p) ∨
       (∃ r u, r ∈ CQC_LANG.CQCWFF A ∧ u ∈ QC_LANG1.QCSymbols A ∧
         t' = QC_LANG1.symAdd A u (QuantNbr A r) ∧ XTUPLE_0.quadruple (QC_LANG1.conjForm r q') u K' f' ∈ SepQuadruples A p) ∨
       (∃ x u h, x ∈ QC_LANG1.boundQCVariables A ∧ u ∈ QC_LANG1.QCSymbols A ∧
         h ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A) ∧
         QC_LANG1.symSucc A u = t' ∧ FUNCT_4.override h (FUNCOP_1.dotArrow x (QC_LANG3.boundVarOfSym u)) = f' ∧
         (XTUPLE_0.quadruple (QC_LANG1.allForm x q') u K' h ∈ SepQuadruples A p ∨
          XTUPLE_0.quadruple (QC_LANG1.allForm x q') u (K' \ TARSKI.singleton x) h ∈ SepQuadruples A p)))
  let D := AXIOMS.sep (SepQuadruples A p) P
  have hDsub : D ⊆ QuadSpace A := fun z hz => (def13 hA hp).1 z ((AXIOMS.sep_iff _ _ _).mp hz).1
  have hDcl : isSepClosedOn A p D := by
    refine ⟨(AXIOMS.sep_iff _ _ _).mpr ⟨th30 hA hp, p, index A p, ∅, RELAT_1.id _, rfl, Or.inl rfl⟩,
      fun q' t' K' f' hq' ht' hK' hf' h1 => (AXIOMS.sep_iff _ _ _).mpr
        ⟨th31 hA hp hq' ht' hK' hf' ((AXIOMS.sep_iff _ _ _).mp h1).1,
         q', t', K', f', rfl, Or.inr (Or.inl ((AXIOMS.sep_iff _ _ _).mp h1).1)⟩,
      fun q' r' t' K' f' hq' hr' ht' hK' hf' h1 =>
        have h1' := ((AXIOMS.sep_iff _ _ _).mp h1).1
        ⟨(AXIOMS.sep_iff _ _ _).mpr ⟨(th32 hA hp hq' hr' ht' hK' hf' h1').1,
          q', t', K', f', rfl, Or.inr (Or.inr (Or.inl ⟨r', hr', h1'⟩))⟩,
         (AXIOMS.sep_iff _ _ _).mpr ⟨(th32 hA hp hq' hr' ht' hK' hf' h1').2,
          r', QC_LANG1.symAdd A t' (QuantNbr A q'), K', f', rfl,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨q', t', hq', ht', rfl, h1'⟩)))⟩⟩,
      fun q' x' t' K' f' hq' hx' ht' hK' hf' h1 => by
        have h1' := ((AXIOMS.sep_iff _ _ _).mp h1).1
        refine (AXIOMS.sep_iff _ _ _).mpr ⟨th33 hA hp hq' hx' ht' hK' hf' h1',
          q', QC_LANG1.symSucc A t', K' ∪ TARSKI.singleton x', FUNCT_4.override f' (FUNCOP_1.dotArrow x' (QC_LANG3.boundVarOfSym t')),
          rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨x', t', f', hx', ht', hf', rfl, rfl, ?_⟩)))⟩
        by_cases hxK : x' ∈ K'
        · left
          have heq : K' ∪ TARSKI.singleton x' = K' := TARSKI.th1 fun z => by
            rw [XBOOLE_0.def3, TARSKI.def1]; exact ⟨fun h => h.elim id (fun hz => hz ▸ hxK), Or.inl⟩
          rwa [heq]
        · right
          have heq : (K' ∪ TARSKI.singleton x') \ TARSKI.singleton x' = K' := TARSKI.th1 fun z => by
            rw [XBOOLE_0.def5, XBOOLE_0.def3, TARSKI.def1]
            exact ⟨fun ⟨h, hne⟩ => h.elim id (fun hz => False.elim (hne hz)), fun hz => ⟨Or.inl hz, fun h => hxK (h ▸ hz)⟩⟩
          rwa [heq]⟩
  have hmem := ((AXIOMS.sep_iff _ _ _).mp ((def13 hA hp).2.2 D hDsub hDcl _ hin)).2
  obtain ⟨q', t', K', f', heq, hdisj⟩ := hmem
  have ⟨hq', ht', hK', hf'⟩ := quadruple_inj heq
  subst hq'; subst ht'; subst hK'; subst hf'
  exact hdisj

/-- `CQC_SIM1` Scheme 6 (`Sepregression`): induction over `SepQuadruples p`. -/
theorem sch_Sepregression {A p : TarskiSet.{u}} {P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop}
    (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ CQC_LANG.CQCWFF A)
    (hBase : P p (index A p) ∅ (RELAT_1.id (QC_LANG1.boundQCVariables A)))
    (hNeg : ∀ q t K f, q ∈ CQC_LANG.CQCWFF A → t ∈ QC_LANG1.QCSymbols A →
      K ∈ FINSUB_1.Fin (QC_LANG1.boundQCVariables A) →
      f ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A) →
      XTUPLE_0.quadruple (QC_LANG1.negForm q) t K f ∈ SepQuadruples A p →
      P (QC_LANG1.negForm q) t K f → P q t K f)
    (hConj : ∀ q r t K f, q ∈ CQC_LANG.CQCWFF A → r ∈ CQC_LANG.CQCWFF A → t ∈ QC_LANG1.QCSymbols A →
      K ∈ FINSUB_1.Fin (QC_LANG1.boundQCVariables A) →
      f ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A) →
      XTUPLE_0.quadruple (QC_LANG1.conjForm q r) t K f ∈ SepQuadruples A p →
      P (QC_LANG1.conjForm q r) t K f → P q t K f ∧ P r (QC_LANG1.symAdd A t (QuantNbr A q)) K f)
    (hAll : ∀ q x t K f, q ∈ CQC_LANG.CQCWFF A → x ∈ QC_LANG1.boundQCVariables A → t ∈ QC_LANG1.QCSymbols A →
      K ∈ FINSUB_1.Fin (QC_LANG1.boundQCVariables A) →
      f ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A) →
      XTUPLE_0.quadruple (QC_LANG1.allForm x q) t K f ∈ SepQuadruples A p →
      P (QC_LANG1.allForm x q) t K f →
      P q (QC_LANG1.symSucc A t) (K ∪ TARSKI.singleton x)
        (FUNCT_4.override f (FUNCOP_1.dotArrow x (QC_LANG3.boundVarOfSym t)))) :
    ∀ q t K f, q ∈ CQC_LANG.CQCWFF A → t ∈ QC_LANG1.QCSymbols A →
      K ∈ FINSUB_1.Fin (QC_LANG1.boundQCVariables A) →
      f ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A) →
      XTUPLE_0.quadruple q t K f ∈ SepQuadruples A p → P q t K f := by
  let D := AXIOMS.sep (SepQuadruples A p) (fun z => ∃ q t K f, z = XTUPLE_0.quadruple q t K f ∧ P q t K f)
  have hDsub : D ⊆ QuadSpace A := fun z hz => (def13 hA hp).1 z ((AXIOMS.sep_iff _ _ _).mp hz).1
  have hDcl : isSepClosedOn A p D := by
    refine ⟨(AXIOMS.sep_iff _ _ _).mpr ⟨th30 hA hp, p, index A p, ∅, RELAT_1.id _, rfl, hBase⟩,
      fun q t K f hq ht hK hf hin => by
        obtain ⟨hS, q', t', K', f', heq, hP⟩ := (AXIOMS.sep_iff _ _ _).mp hin
        have ⟨h1, h2, h3, h4⟩ := quadruple_inj heq; subst h1; subst h2; subst h3; subst h4
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨th31 hA hp hq ht hK hf hS, q, t, K, f, rfl, hNeg q t K f hq ht hK hf hS hP⟩,
      fun q r t K f hq hr ht hK hf hin => by
        obtain ⟨hS, q', t', K', f', heq, hP⟩ := (AXIOMS.sep_iff _ _ _).mp hin
        have ⟨h1, h2, h3, h4⟩ := quadruple_inj heq; subst h1; subst h2; subst h3; subst h4
        have hres := hConj q r t K f hq hr ht hK hf hS hP
        exact ⟨(AXIOMS.sep_iff _ _ _).mpr ⟨(th32 hA hp hq hr ht hK hf hS).1, q, t, K, f, rfl, hres.1⟩,
               (AXIOMS.sep_iff _ _ _).mpr ⟨(th32 hA hp hq hr ht hK hf hS).2, r, QC_LANG1.symAdd A t (QuantNbr A q), K, f, rfl, hres.2⟩⟩,
      fun q x t K f hq hx ht hK hf hin => by
        obtain ⟨hS, q', t', K', f', heq, hP⟩ := (AXIOMS.sep_iff _ _ _).mp hin
        have ⟨h1, h2, h3, h4⟩ := quadruple_inj heq; subst h1; subst h2; subst h3; subst h4
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨th33 hA hp hq hx ht hK hf hS, _, _, _, _, rfl, hAll q x t K f hq hx ht hK hf hS hP⟩⟩
  intro q t K f _ _ _ _ hin
  obtain ⟨_, q', t', K', f', heq, hP⟩ := (AXIOMS.sep_iff _ _ _).mp ((def13 hA hp).2.2 D hDsub hDcl _ hin)
  have ⟨h1, h2, h3, h4⟩ := quadruple_inj heq; subst h1; subst h2; subst h3; subst h4
  exact hP

/-- `CQC_SIM1:35` (`Th35`) — `[q, t, K, f] ∈ SepQuadruples p → q is_subformula_of p`. -/
theorem th35 {A p q t K f : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ CQC_LANG.CQCWFF A)
    (hq : q ∈ CQC_LANG.CQCWFF A) (ht : t ∈ QC_LANG1.QCSymbols A)
    (hK : K ∈ FINSUB_1.Fin (QC_LANG1.boundQCVariables A))
    (hf : f ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A))
    (hin : XTUPLE_0.quadruple q t K f ∈ SepQuadruples A p) :
    QC_LANG2.isSubformulaOf A q p :=
  sch_Sepregression (P := fun q _ _ _ => QC_LANG2.isSubformulaOf A q p) hA hp
    (QC_LANG2.isSubformulaOf.refl p)
    (fun _ _ _ _ hq _ _ _ _ ih => QC_LANG2.th57 (th10 hA hq) ih)
    (fun _ _ _ _ _ hq hr _ _ _ _ ih => ⟨QC_LANG2.th57 (th11 hA hq hr).1 ih, QC_LANG2.th57 (th11 hA hq hr).2 ih⟩)
    (fun _ _ _ _ _ hq hx _ _ _ _ ih => QC_LANG2.th57 (th12 hA hx hq) ih)
    q t K f hq ht hK hf hin

/-- `CQC_SIM1:36` (unlabeled) — `SepQuadruples VERUM(A) = {[VERUM(A), 0(A), ∅, id]}`. -/
theorem th36 {A : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) :
    SepQuadruples A (QC_LANG1.VERUM A) =
      TARSKI.singleton (XTUPLE_0.quadruple (QC_LANG1.VERUM A) (QC_LANG1.symZero A) ∅ (RELAT_1.id (QC_LANG1.boundQCVariables A))) := by
  let S := TARSKI.singleton (XTUPLE_0.quadruple (QC_LANG1.VERUM A) (QC_LANG1.symZero A) ∅ (RELAT_1.id (QC_LANG1.boundQCVariables A)))
  have hSsub : S ⊆ QuadSpace A := fun z hz => by
    rw [(TARSKI.def1 _ z).mp hz]
    exact mem_QuadSpace.mpr ⟨CQC_LANG.th6 hA, (QC_LANG1.def36 hA).1, empty_mem_Fin _, id_mem_Funcs _⟩
  have hScl : isSepClosedOn A (QC_LANG1.VERUM A) S := by
    refine ⟨by rw [th22 hA]; exact (TARSKI.def1 _ _).mpr rfl,
      fun q _ _ _ hq _ _ _ h1 => False.elim ((QC_LANG1.th20 hA).1 (Or.inr (Or.inl ((quadruple_inj ((TARSKI.def1 _ _).mp h1)).1 ▸ ⟨q, CQC_LANG.CQCWFF_subset A q hq, rfl⟩)))),
      fun q r _ _ _ hq hr _ _ _ h1 => False.elim ((QC_LANG1.th20 hA).1 (Or.inr (Or.inr (Or.inl ((quadruple_inj ((TARSKI.def1 _ _).mp h1)).1 ▸ ⟨q, r, CQC_LANG.CQCWFF_subset A q hq, CQC_LANG.CQCWFF_subset A r hr, rfl⟩))))),
      fun q x _ _ _ hq hx _ _ _ h1 => False.elim ((QC_LANG1.th20 hA).1 (Or.inr (Or.inr (Or.inr ((quadruple_inj ((TARSKI.def1 _ _).mp h1)).1 ▸ ⟨x, q, hx, CQC_LANG.CQCWFF_subset A q hq, rfl⟩)))))⟩
  apply TARSKI.th1; intro z; constructor
  · exact (def13 hA (CQC_LANG.th6 hA)).2.2 S hSsub hScl z
  · intro hz; rw [(TARSKI.def1 _ z).mp hz, ← th22 hA]; exact th30 hA (CQC_LANG.th6 hA)

/-- `CQC_SIM1:37` (unlabeled) — `SepQuadruples (P!l) = {[P!l, index(P!l), ∅, id]}`. -/
theorem th37 {A k P l : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A)
    (hk : ORDINAL1.isNatural k) (hP : P ∈ QC_LANG1.karyQCPredSymbols k A)
    (hl : CQC_LANG.isCQCVariableList k A l) :
    SepQuadruples A (QC_LANG1.predApp P l) =
      TARSKI.singleton (XTUPLE_0.quadruple (QC_LANG1.predApp P l) (index A (QC_LANG1.predApp P l)) ∅ (RELAT_1.id (QC_LANG1.boundQCVariables A))) := by
  have hp := CQC_LANG.predApp_CQCWFF hA hk hP hl
  let S := TARSKI.singleton (XTUPLE_0.quadruple (QC_LANG1.predApp P l) (index A (QC_LANG1.predApp P l)) ∅ (RELAT_1.id (QC_LANG1.boundQCVariables A)))
  have hSsub : S ⊆ QuadSpace A := fun z hz => by
    rw [(TARSKI.def1 _ z).mp hz]
    exact mem_QuadSpace.mpr ⟨hp, index_mem_QCSymbols hA (CQC_LANG.CQCWFF_subset A _ hp), empty_mem_Fin _, id_mem_Funcs _⟩
  have hAt : QC_LANG1.isAtomic A (QC_LANG1.predApp P l) := ⟨k, P, l, hk, hP, hl.1, rfl⟩
  have hScl : isSepClosedOn A (QC_LANG1.predApp P l) S := by
    refine ⟨(TARSKI.def1 _ _).mpr rfl,
      fun q _ _ _ hq _ _ _ h1 => False.elim ((QC_LANG1.th20 hA).2 ⟨_, CQC_LANG.CQCWFF_subset A _ hp, Or.inl ⟨hAt, (quadruple_inj ((TARSKI.def1 _ _).mp h1)).1 ▸ ⟨q, CQC_LANG.CQCWFF_subset A q hq, rfl⟩⟩⟩),
      fun q r _ _ _ hq hr _ _ _ h1 => False.elim ((QC_LANG1.th20 hA).2 ⟨_, CQC_LANG.CQCWFF_subset A _ hp, Or.inr (Or.inl ⟨hAt, (quadruple_inj ((TARSKI.def1 _ _).mp h1)).1 ▸ ⟨q, r, CQC_LANG.CQCWFF_subset A q hq, CQC_LANG.CQCWFF_subset A r hr, rfl⟩⟩)⟩),
      fun q x _ _ _ hq hx _ _ _ h1 => False.elim ((QC_LANG1.th20 hA).2 ⟨_, CQC_LANG.CQCWFF_subset A _ hp, Or.inr (Or.inr (Or.inl ⟨hAt, (quadruple_inj ((TARSKI.def1 _ _).mp h1)).1 ▸ ⟨x, q, hx, CQC_LANG.CQCWFF_subset A q hq, rfl⟩⟩))⟩)⟩
  apply TARSKI.th1; intro z; constructor
  · exact (def13 hA hp).2.2 S hSsub hScl z
  · intro hz; rw [(TARSKI.def1 _ z).mp hz]; exact th30 hA hp

/-- `CQC_SIM1:38` (`Th38`) — `[q, t, K, f] ∈ SepQuadruples p → still_not-bound_in q ⊆ still_not-bound_in p ∪ K`. -/
theorem th38 {A p q t K f : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ CQC_LANG.CQCWFF A)
    (hq : q ∈ CQC_LANG.CQCWFF A) (ht : t ∈ QC_LANG1.QCSymbols A)
    (hK : K ∈ FINSUB_1.Fin (QC_LANG1.boundQCVariables A))
    (hf : f ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A))
    (hin : XTUPLE_0.quadruple q t K f ∈ SepQuadruples A p) :
    QC_LANG1.stillNotBoundIn A q ⊆ QC_LANG1.stillNotBoundIn A p ∪ K := by
  refine sch_Sepregression (P := fun q _ K _ => QC_LANG1.stillNotBoundIn A q ⊆ QC_LANG1.stillNotBoundIn A p ∪ K) hA hp
    (fun z hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inl hz))
    (fun q _ _ _ hq _ _ _ _ ih z hz => ih z (by rwa [QC_LANG3.th7 hA (CQC_LANG.CQCWFF_subset A q hq)]))
    (fun q r _ _ _ hq hr _ _ _ _ ih =>
      ⟨fun z hz => ih z (by rw [QC_LANG3.th10 hA (CQC_LANG.CQCWFF_subset A q hq) (CQC_LANG.CQCWFF_subset A r hr)]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hz)),
       fun z hz => ih z (by rw [QC_LANG3.th10 hA (CQC_LANG.CQCWFF_subset A q hq) (CQC_LANG.CQCWFF_subset A r hr)]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hz))⟩)
    (fun q x _ K _ hq hx _ _ _ _ ih z hz => by
      by_cases hzx : z = x
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 x z).mpr hzx))))
      · have h1 : z ∈ QC_LANG1.stillNotBoundIn A (QC_LANG1.allForm x q) := by
          rw [QC_LANG3.th12 hA hx (CQC_LANG.CQCWFF_subset A q hq)]
          exact (XBOOLE_0.def5 _ _ _).mpr ⟨hz, fun h => hzx ((TARSKI.def1 x z).mp h)⟩
        rcases (XBOOLE_0.def3 _ _ _).mp (ih z h1) with hp1 | hK1
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hp1)
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hK1))))
    q t K f hq ht hK hf hin

/-- `CQC_SIM1:39` (`Th39`) — `[q, t, K, f] ∈ SepQuadruples p ∧ x.u ∈ f.:K → u < t`. -/
theorem th39 {A p q t K f u : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ CQC_LANG.CQCWFF A)
    (hq : q ∈ CQC_LANG.CQCWFF A) (ht : t ∈ QC_LANG1.QCSymbols A)
    (hK : K ∈ FINSUB_1.Fin (QC_LANG1.boundQCVariables A))
    (hf : f ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A))
    (hin : XTUPLE_0.quadruple q t K f ∈ SepQuadruples A p)
    (hu : u ∈ QC_LANG1.QCSymbols A)
    (hmem : QC_LANG3.boundVarOfSym u ∈ RELAT_1.image f K) :
    QC_LANG1.symLT A u t := by
  refine sch_Sepregression (P := fun _ t K f => ∀ u, u ∈ QC_LANG1.QCSymbols A → QC_LANG3.boundVarOfSym u ∈ RELAT_1.image f K → QC_LANG1.symLT A u t) hA hp
    (fun _ _ h => by
      obtain ⟨v, _, hv⟩ := (RELAT_1.def13 _ _ _).mp h
      exact False.elim ((XBOOLE_0.empty_iff v).mp hv))
    (fun _ _ _ _ _ _ _ _ _ ih => ih)
    (fun q _ t _ _ hq _ ht _ _ _ ih => ⟨ih, fun u hu hmem =>
      QC_LANG1.th30 hu ht ((QC_LANG1.def40 hA ht).2 _ (QuantNbr_isNatural hA hq)).1 (ih u hu hmem)
        (QC_LANG1.th31 hA ht (QuantNbr_isNatural hA hq))⟩)
    (fun _ x t K f _ _ ht _ hf _ ih u hu hmem => by
      obtain ⟨f', hff, hfeq, _, _⟩ := (FUNCT_2.def2 _ _ f).mp hf
      rw [hfeq] at ih hmem
      let g := FUNCT_4.override f' (FUNCOP_1.dotArrow x (QC_LANG3.boundVarOfSym t))
      have hgfun : FUNCT_1.isFunction g := FUNCT_4.override_isFunction _ _
      have hddom : RELAT_1.dom (FUNCOP_1.dotArrow x (QC_LANG3.boundVarOfSym t)) = TARSKI.singleton x := by
        rw [FUNCOP_1.dotArrow_eq, (FUNCOP_1.th13 _ _).1]
      obtain ⟨v, hvd, hvKx, hvapp⟩ := (FUNCT_1.def6 hgfun.2).mp hmem
      by_cases hvx : v = x
      · subst hvx
        have hxd : v ∈ RELAT_1.dom (FUNCOP_1.dotArrow v (QC_LANG3.boundVarOfSym t)) := by
          rw [hddom]; exact (TARSKI.def1 v v).mpr rfl
        have hgx : FUNCT_1.apply g v = QC_LANG3.boundVarOfSym t := (FUNCT_4.th13 hxd).trans (FUNCOP_1.th72 _ _)
        have hut : u = t := (XTUPLE_0.th1 (hvapp.trans hgx)).2
        rw [hut]; exact (QC_LANG1.th27 hA).2
      · have hvK : v ∈ K := ((XBOOLE_0.def3 _ _ _).mp hvKx).elim id (fun h => False.elim (hvx ((TARSKI.def1 x v).mp h)))
        have hvnx : v ∉ RELAT_1.dom (FUNCOP_1.dotArrow x (QC_LANG3.boundVarOfSym t)) := by
          rw [hddom]; exact fun h => hvx ((TARSKI.def1 x v).mp h)
        have hvf : v ∈ RELAT_1.dom f' := by
          rw [FUNCT_4.override_dom] at hvd
          exact ((XBOOLE_0.def3 _ _ _).mp hvd).elim id (fun h => False.elim (hvnx h))
        have hfv : QC_LANG3.boundVarOfSym u = FUNCT_1.apply f' v := hvapp.trans (FUNCT_4.th11 hvnx)
        exact QC_LANG1.th29 hu ht (QC_LANG1.th27 hA).1
          (ih u hu ((FUNCT_1.def6 hff.2).mpr ⟨v, hvf, hvK, hfv⟩)).1 (QC_LANG1.th27 hA).2)
    q t K f hq ht hK hf hin u hu hmem

/-- `CQC_SIM1:40` (unlabeled) — `[q, t, K, f] ∈ SepQuadruples p → x.t ∉ f.:K`. -/
theorem th40 {A p q t K f : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ CQC_LANG.CQCWFF A)
    (hq : q ∈ CQC_LANG.CQCWFF A) (ht : t ∈ QC_LANG1.QCSymbols A)
    (hK : K ∈ FINSUB_1.Fin (QC_LANG1.boundQCVariables A))
    (hf : f ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A))
    (hin : XTUPLE_0.quadruple q t K f ∈ SepQuadruples A p) :
    QC_LANG3.boundVarOfSym t ∉ RELAT_1.image f K :=
  fun hmem => (th39 hA hp hq ht hK hf hin ht hmem).2 rfl

/-- `CQC_SIM1:41` (`Th41`) — `[q, t, K, f] ∈ SepQuadruples p ∧ x.u ∈ f.:still_not-bound_in p → u < t`. -/
theorem th41 {A p q t K f u : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ CQC_LANG.CQCWFF A)
    (hq : q ∈ CQC_LANG.CQCWFF A) (ht : t ∈ QC_LANG1.QCSymbols A)
    (hK : K ∈ FINSUB_1.Fin (QC_LANG1.boundQCVariables A))
    (hf : f ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A))
    (hin : XTUPLE_0.quadruple q t K f ∈ SepQuadruples A p)
    (hu : u ∈ QC_LANG1.QCSymbols A)
    (hmem : QC_LANG3.boundVarOfSym u ∈ RELAT_1.image f (QC_LANG1.stillNotBoundIn A p)) :
    QC_LANG1.symLT A u t := by
  refine sch_Sepregression (P := fun _ t _ f => ∀ u, u ∈ QC_LANG1.QCSymbols A → QC_LANG3.boundVarOfSym u ∈ RELAT_1.image f (QC_LANG1.stillNotBoundIn A p) → QC_LANG1.symLT A u t) hA hp
    (fun u hu hmem => by
      obtain ⟨v, hvd, hvp, hvapp⟩ := (FUNCT_1.def6 (FUNCT_1.id_isFunction _).2).mp hmem
      rw [RELAT_1.id_dom] at hvd
      rw [FUNCT_1.id_apply hvd] at hvapp
      exact th21 hA hp hu (hvapp.symm ▸ hvp))
    (fun _ _ _ _ _ _ _ _ _ ih => ih)
    (fun q _ t _ _ hq _ ht _ _ _ ih => ⟨ih, fun u hu hmem =>
      QC_LANG1.th30 hu ht ((QC_LANG1.def40 hA ht).2 _ (QuantNbr_isNatural hA hq)).1 (ih u hu hmem)
        (QC_LANG1.th31 hA ht (QuantNbr_isNatural hA hq))⟩)
    (fun _ x t _ f _ _ ht _ hf _ ih u hu hmem => by
      obtain ⟨f', hff, hfeq, _, _⟩ := (FUNCT_2.def2 _ _ f).mp hf
      rw [hfeq] at ih hmem
      have hsub := th2 (K := QC_LANG1.stillNotBoundIn A p) (L := TARSKI.singleton x) (y := QC_LANG3.boundVarOfSym t) hff
      rw [← FUNCOP_1.dotArrow_eq] at hsub
      rcases (XBOOLE_0.def3 _ _ _).mp (hsub _ hmem) with h1 | h2
      · exact QC_LANG1.th29 hu ht (QC_LANG1.th27 hA).1 (ih u hu h1).1 (QC_LANG1.th27 hA).2
      · have hut : u = t := (XTUPLE_0.th1 ((TARSKI.def1 _ _).mp h2)).2
        rw [hut]; exact (QC_LANG1.th27 hA).2)
    q t K f hq ht hK hf hin u hu hmem

/-- `CQC_SIM1:42` (`Th42`) — `[q, t, K, f] ∈ SepQuadruples p ∧ x.u ∈ f.:still_not-bound_in q → u < t`. -/
theorem th42 {A p q t K f u : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ CQC_LANG.CQCWFF A)
    (hq : q ∈ CQC_LANG.CQCWFF A) (ht : t ∈ QC_LANG1.QCSymbols A)
    (hK : K ∈ FINSUB_1.Fin (QC_LANG1.boundQCVariables A))
    (hf : f ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A))
    (hin : XTUPLE_0.quadruple q t K f ∈ SepQuadruples A p)
    (hu : u ∈ QC_LANG1.QCSymbols A)
    (hmem : QC_LANG3.boundVarOfSym u ∈ RELAT_1.image f (QC_LANG1.stillNotBoundIn A q)) :
    QC_LANG1.symLT A u t := by
  obtain ⟨f', hff, hfeq, _, _⟩ := (FUNCT_2.def2 _ _ f).mp hf
  rw [hfeq] at hmem
  obtain ⟨v, hvd, hvq, hvapp⟩ := (FUNCT_1.def6 hff.2).mp hmem
  rcases (XBOOLE_0.def3 _ _ _).mp (th38 hA hp hq ht hK hf hin v hvq) with hvp | hvK
  · exact th41 hA hp hq ht hK hf hin hu (by rw [hfeq]; exact (FUNCT_1.def6 hff.2).mpr ⟨v, hvd, hvp, hvapp⟩)
  · exact th39 hA hp hq ht hK hf hin hu (by rw [hfeq]; exact (FUNCT_1.def6 hff.2).mpr ⟨v, hvd, hvK, hvapp⟩)

/-- `CQC_SIM1:43` (`Th43`) — `[q, t, K, f] ∈ SepQuadruples p → x.t ∉ f.:still_not-bound_in q`. -/
theorem th43 {A p q t K f : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ CQC_LANG.CQCWFF A)
    (hq : q ∈ CQC_LANG.CQCWFF A) (ht : t ∈ QC_LANG1.QCSymbols A)
    (hK : K ∈ FINSUB_1.Fin (QC_LANG1.boundQCVariables A))
    (hf : f ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A))
    (hin : XTUPLE_0.quadruple q t K f ∈ SepQuadruples A p) :
    QC_LANG3.boundVarOfSym t ∉ RELAT_1.image f (QC_LANG1.stillNotBoundIn A q) :=
  fun hmem => (th42 hA hp hq ht hK hf hin ht hmem).2 rfl

/-- `CQC_SIM1:44` (`Th44`) — `still_not-bound_in p = still_not-bound_in (SepVar p)`. -/
theorem th44 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ CQC_LANG.CQCWFF A) :
    QC_LANG1.stillNotBoundIn A p = QC_LANG1.stillNotBoundIn A (SepVar A p) := by
  have hMain : ∀ q, q ∈ CQC_LANG.CQCWFF A →
      ∀ t K f, t ∈ QC_LANG1.QCSymbols A → K ∈ FINSUB_1.Fin (QC_LANG1.boundQCVariables A) →
        f ∈ FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A) →
        XTUPLE_0.quadruple q t K f ∈ SepQuadruples A p →
        QC_LANG1.stillNotBoundIn A (SepFuncAt A q t f) = RELAT_1.image f (QC_LANG1.stillNotBoundIn A q) := by
    refine CQC_LANG.sch_CQCInd hA ?_ ?_ ?_ ?_ ?_
    · intro t _ f ht _ hf _
      unfold SepFuncAt; rw [(def7 hA).2.1]
      have htf : TARSKI.pair t f ∈ SepDom A := (ZFMISC_1.def2 _ _ _).mpr ⟨t, f, ht, hf, rfl⟩
      rw [FUNCOP_1.th7 htf, QC_LANG3.th3 hA]
      exact TARSKI.th1 fun z => by rw [XBOOLE_0.empty_iff, RELAT_1.def13]; exact ⟨False.elim, fun ⟨u, _, hu⟩ => (XBOOLE_0.empty_iff u).mp hu⟩
    · intro k P ll hk hP hll t _ f ht _ hf _
      unfold SepFuncAt
      rw [(def7 hA).2.2.1 k ll P hk hll hP, (def5 hA hk hP hll).2 t f ht hf,
          QC_LANG3.th5 hA hk hP (comp_CQCVariableList hll hf).1, QC_LANG3.th5 hA hk hP hll.1]
      obtain ⟨f', hff, hfeq, _, hfrng⟩ := (FUNCT_2.def2 _ _ f).mp hf
      rw [hfeq]
      have hlfin : FINSEQ_1.isFinSequence ll := hll.1.1.1
      have hlrng : RELAT_1.rng ll ⊆ QC_LANG1.boundQCVariables A := hll.2
      have hcomp := comp_CQCVariableList hll (hfeq ▸ hf)
      have hcfin : FINSEQ_1.isFinSequence (RELAT_1.comp ll f') := hcomp.1.1.1
      have hlen_eq : FINSEQ_1.len (RELAT_1.comp ll f') = FINSEQ_1.len ll := hcomp.1.2.trans hll.1.2.symm
      apply TARSKI.th1; intro v
      rw [QC_LANG1.mem_stillNotBoundInList, FUNCT_1.def6 hff.2]; constructor
      · rintro ⟨_, i, hi_nat, h1, h2, rfl⟩
        have hi_c : i ∈ RELAT_1.dom (RELAT_1.comp ll f') := by
          rw [← FINSEQ_1.def3 hcfin]; exact (FINSEQ_1.th1 hi_nat).mpr ⟨h1, h2⟩
        have ⟨hi_l, hli_f⟩ := (FUNCT_1.th11 hlfin.1.2).mp hi_c
        have hliB : FUNCT_1.apply ll i ∈ QC_LANG1.boundQCVariables A := hlrng _ (FUNCT_1.th3 hlfin.1.2 hi_l)
        refine ⟨FUNCT_1.apply ll i, hli_f, QC_LANG1.mem_stillNotBoundInList.mpr ⟨hliB, i, hi_nat, h1, hlen_eq ▸ h2, rfl⟩, ?_⟩
        exact FUNCT_1.th12 hlfin.1.2 hff.2 hi_c
      · rintro ⟨u, hud, huS, rfl⟩
        obtain ⟨_, i, hi_nat, h1, h2, rfl⟩ := QC_LANG1.mem_stillNotBoundInList.mp huS
        have hi_l : i ∈ RELAT_1.dom ll := by
          rw [← FINSEQ_1.def3 hlfin]; exact (FINSEQ_1.th1 hi_nat).mpr ⟨h1, h2⟩
        have hi_c : i ∈ RELAT_1.dom (RELAT_1.comp ll f') := (FUNCT_1.th11 hlfin.1.2).mpr ⟨hi_l, hud⟩
        refine ⟨hfrng _ (FUNCT_1.th3 hff.2 hud), i, hi_nat, h1, hlen_eq.symm ▸ h2, (FUNCT_1.th12 hlfin.1.2 hff.2 hi_c).symm⟩
    · intro r hr ihr t K f ht hK hf hin
      obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 (QC_LANG1.boundQCVariables_nonempty hA)
      have hFr := apply_mem_SepFuncs hA (def7 hA).1 hr
      have heq : SepFuncAt A (QC_LANG1.negForm r) t f = QC_LANG1.negForm (SepFuncAt A r t f) := by
        unfold SepFuncAt
        rw [((def7 hA).2.2.2 r r x0 hr hr hx0).1, (def2 hA hFr).2 _ ((ZFMISC_1.def2 _ _ _).mpr ⟨t, f, ht, hf, rfl⟩)]
      rw [heq, QC_LANG3.th7 hA (CQC_LANG.CQCWFF_subset A _ (SepFuncAt_mem hA hr ht hf)),
          QC_LANG3.th7 hA (CQC_LANG.CQCWFF_subset A r hr)]
      exact ihr t K f ht hK hf (th31 hA hp hr ht hK hf hin)
    · intro r s hr hs ihr ihs t K f ht hK hf hin
      obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 (QC_LANG1.boundQCVariables_nonempty hA)
      have hFr := apply_mem_SepFuncs hA (def7 hA).1 hr
      have hFs := apply_mem_SepFuncs hA (def7 hA).1 hs
      have heq : SepFuncAt A (QC_LANG1.conjForm r s) t f =
          QC_LANG1.conjForm (SepFuncAt A r t f) (SepFuncAt A s (QC_LANG1.symAdd A t (QuantNbr A r)) f) := by
        unfold SepFuncAt
        rw [((def7 hA).2.2.2 r s x0 hr hs hx0).2.1, (def3 hA hFr hFs (QuantNbr_isNatural hA hr)).2 t f ht hf]
      have htn : QC_LANG1.symAdd A t (QuantNbr A r) ∈ QC_LANG1.QCSymbols A :=
        ((QC_LANG1.def40 hA ht).2 _ (QuantNbr_isNatural hA hr)).1
      have ⟨hin1, hin2⟩ := th32 hA hp hr hs ht hK hf hin
      rw [heq, QC_LANG3.th10 hA (CQC_LANG.CQCWFF_subset A _ (SepFuncAt_mem hA hr ht hf))
            (CQC_LANG.CQCWFF_subset A _ (SepFuncAt_mem hA hs htn hf)),
          QC_LANG3.th10 hA (CQC_LANG.CQCWFF_subset A r hr) (CQC_LANG.CQCWFF_subset A s hs),
          ihr t K f ht hK hf hin1, ihs _ K f htn hK hf hin2]
      exact (RELAT_1.th120 (R := f) (X := QC_LANG1.stillNotBoundIn A r) (Y := QC_LANG1.stillNotBoundIn A s)).symm
    · intro x r hx hr ihr t K f ht hK hf hin
      have hFr := apply_mem_SepFuncs hA (def7 hA).1 hr
      have hts : QC_LANG1.symSucc A t ∈ QC_LANG1.QCSymbols A := (QC_LANG1.th27 hA).1
      have hf' : FUNCT_4.override f (FUNCOP_1.dotArrow x (QC_LANG3.boundVarOfSym t)) ∈
          FUNCT_2.Funcs (QC_LANG1.boundQCVariables A) (QC_LANG1.boundQCVariables A) := override_bound_mem hf hx ht
      have heq : SepFuncAt A (QC_LANG1.allForm x r) t f =
          QC_LANG1.allForm (QC_LANG3.boundVarOfSym t)
            (SepFuncAt A r (QC_LANG1.symSucc A t) (FUNCT_4.override f (FUNCOP_1.dotArrow x (QC_LANG3.boundVarOfSym t)))) := by
        unfold SepFuncAt
        rw [((def7 hA).2.2.2 r r x hr hr hx).2.2, (def4 hA hx hFr).2 t f ht hf]
      have hin' := th33 hA hp hr hx ht hK hf hin
      rw [heq, QC_LANG3.th12 hA (QC_LANG3.boundVarOfSym_mem ht) (CQC_LANG.CQCWFF_subset A _ (SepFuncAt_mem hA hr hts hf')),
          QC_LANG3.th12 hA hx (CQC_LANG.CQCWFF_subset A r hr),
          ihr _ _ _ hts (union_sing_mem_Fin hK hx) hf' hin']
      obtain ⟨g, hgf, hgeq, _, _⟩ := (FUNCT_2.def2 _ _ f).mp hf
      have hnotmem : QC_LANG3.boundVarOfSym t ∉ RELAT_1.image f (QC_LANG1.stillNotBoundIn A r \ TARSKI.singleton x) := by
        have h1 := th43 hA hp ((CQC_LANG.th13 hA hx (CQC_LANG.CQCWFF_subset A r hr)).mpr hr) ht hK hf hin
        rwa [QC_LANG3.th12 hA hx (CQC_LANG.CQCWFF_subset A r hr)] at h1
      rw [hgeq] at hnotmem ⊢
      change RELAT_1.image (FUNCT_4.override g (FUNCOP_1.dotArrow x (QC_LANG3.boundVarOfSym t))) (QC_LANG1.stillNotBoundIn A r) \ TARSKI.singleton (QC_LANG3.boundVarOfSym t) =
        RELAT_1.image g (QC_LANG1.stillNotBoundIn A r \ TARSKI.singleton x)
      rw [← th4 hgf hnotmem, th3 hgf]
  have h1 := hMain p hp (index A p) ∅ (RELAT_1.id (QC_LANG1.boundQCVariables A))
    (index_mem_QCSymbols hA (CQC_LANG.CQCWFF_subset A p hp)) (empty_mem_Fin _) (id_mem_Funcs _) (th30 hA hp)
  change QC_LANG1.stillNotBoundIn A (SepVar A p) = RELAT_1.image (RELAT_1.id (QC_LANG1.boundQCVariables A)) (QC_LANG1.stillNotBoundIn A p) at h1
  rw [h1]
  apply TARSKI.th1; intro v; rw [FUNCT_1.def6 (FUNCT_1.id_isFunction _).2, RELAT_1.id_dom]; constructor
  · intro hv
    have hvB := ((QC_LANG1.def30 hA).2 p (CQC_LANG.CQCWFF_subset A p hp)).1 v hv
    exact ⟨v, hvB, hv, (FUNCT_1.id_apply hvB).symm⟩
  · rintro ⟨u, huB, hu, rfl⟩; rwa [FUNCT_1.id_apply huB]

/-- `CQC_SIM1:45` (unlabeled) — `index p = index (SepVar p)`. -/
theorem th45 {A p : TarskiSet.{u}} (hA : QC_LANG1.isQCAlphabet A) (hp : p ∈ CQC_LANG.CQCWFF A) :
    index A p = index A (SepVar A p) := by
  unfold index NBI; rw [th44 hA hp]

/-- `CQC_SIM1:def 14` (`Def14`): `p, q are_similar ↔ SepVar p = SepVar q`. -/
def areSimilar (A p q : TarskiSet.{u}) : Prop :=
  SepVar A p = SepVar A q

theorem areSimilar_refl (A p : TarskiSet.{u}) : areSimilar A p p := rfl

theorem areSimilar_symm {A p q : TarskiSet.{u}} (h : areSimilar A p q) : areSimilar A q p := h.symm

/-- `CQC_SIM1:46` (unlabeled) — transitivity of `are_similar`. -/
theorem th46 {A p q r : TarskiSet.{u}} (h1 : areSimilar A p q) (h2 : areSimilar A q r) :
    areSimilar A p r :=
  h1.trans h2

end CQC_SIM1
