module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.MCART_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_3
public import MizarCCL.ORDINAL1
public import MizarCCL.FINSET_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.ARYTM_0
public import MizarCCL.ARYTM_2
public import MizarCCL.ARYTM_3
public import MizarCCL.NUMBERS
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.XXREAL_0
public import MizarCCL.NAT_1
public import MizarCCL.QC_LANG1
public import MizarCCL.QC_LANG2
public import MizarCCL.CQC_LANG

@[expose] public section

namespace CQC_THE1


local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " ^ᶠ " => FINSEQ_1.concat

-- ============================================================
-- Auxiliary numerals 0..9 in TarskiSet
-- ============================================================

noncomputable abbrev n0 : TarskiSet.{u} := ∅
noncomputable abbrev n1 : TarskiSet.{u} := FUNCT_3.one
noncomputable abbrev n2 : TarskiSet.{u} := n1 +ᶜ n1
noncomputable abbrev n3 : TarskiSet.{u} := n2 +ᶜ n1
noncomputable abbrev n4 : TarskiSet.{u} := n3 +ᶜ n1
noncomputable abbrev n5 : TarskiSet.{u} := n4 +ᶜ n1
noncomputable abbrev n6 : TarskiSet.{u} := n5 +ᶜ n1
noncomputable abbrev n7 : TarskiSet.{u} := n6 +ᶜ n1
noncomputable abbrev n8 : TarskiSet.{u} := n7 +ᶜ n1
noncomputable abbrev n9 : TarskiSet.{u} := n8 +ᶜ n1

private theorem nat_mem_omega {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n ∈ ORDINAL1.omega :=
  (ORDINAL1.def12 _).mp hn

private theorem mem_omega_isNatural {n : TarskiSet.{u}} (hn : n ∈ ORDINAL1.omega) : ORDINAL1.isNatural n :=
  (ORDINAL1.def12 _).mpr hn

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  (XREAL_0.def1 n).mpr (NUMBERS.NAT_sub_REAL _ (nat_mem_omega hn))

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XXREAL_0.isExtReal n :=
  XXREAL_0.real_isExtReal (nat_isReal hn)

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XCMPLX_0.isComplex n :=
  XREAL_0.real_isComplex (nat_isReal hn)

theorem n0_isNat : ORDINAL1.isNatural (n0 : TarskiSet.{u}) := ORDINAL1.empty_isNatural
theorem n1_isNat : ORDINAL1.isNatural (n1 : TarskiSet.{u}) := ARYTM_3.lm2
theorem n2_isNat : ORDINAL1.isNatural (n2 : TarskiSet.{u}) := NAT_1.add_isNatural n1_isNat n1_isNat
theorem n3_isNat : ORDINAL1.isNatural (n3 : TarskiSet.{u}) := NAT_1.add_isNatural n2_isNat n1_isNat
theorem n4_isNat : ORDINAL1.isNatural (n4 : TarskiSet.{u}) := NAT_1.add_isNatural n3_isNat n1_isNat
theorem n5_isNat : ORDINAL1.isNatural (n5 : TarskiSet.{u}) := NAT_1.add_isNatural n4_isNat n1_isNat
theorem n6_isNat : ORDINAL1.isNatural (n6 : TarskiSet.{u}) := NAT_1.add_isNatural n5_isNat n1_isNat
theorem n7_isNat : ORDINAL1.isNatural (n7 : TarskiSet.{u}) := NAT_1.add_isNatural n6_isNat n1_isNat
theorem n8_isNat : ORDINAL1.isNatural (n8 : TarskiSet.{u}) := NAT_1.add_isNatural n7_isNat n1_isNat
theorem n9_isNat : ORDINAL1.isNatural (n9 : TarskiSet.{u}) := NAT_1.add_isNatural n8_isNat n1_isNat

private theorem add_zero_nat {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) : a +ᶜ n0 = a := by
  rw [XCMPLX_0.add_real (nat_isReal ha) (nat_isReal n0_isNat),
    ARYTM_0.th11 (nat_isReal ha) (nat_isReal n0_isNat) rfl]

private theorem zero_add_nat {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) : n0 +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (nat_isComplex n0_isNat) (nat_isComplex ha), add_zero_nat ha]

private theorem le_refl_nat {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) : k ≤ᵉ k :=
  XXREAL_0.le_refl (nat_isExtReal hk)

private theorem le_antisymm_nat {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (nat_isExtReal ha) (nat_isExtReal hb) h1 h2

private theorem le_trans_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (nat_isExtReal ha) (nat_isExtReal hb) (nat_isExtReal hc) h1 h2

private theorem lt_trans_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h1 : a <ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans_nat ha hb hc h1.1 h2.1, fun heq => h1.2 (le_antisymm_nat ha hb h1.1 (heq ▸ h2.1))⟩

private theorem not_le_nat {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (h : ¬(a ≤ᵉ b)) : b <ᵉ a := by
  rcases XXREAL_0.le_connected (nat_isExtReal ha) (nat_isExtReal hb) with h1 | h2
  · exact False.elim (h h1)
  · exact ⟨h2, fun heq => h (heq ▸ le_refl_nat hb)⟩

private theorem nat_lt_succ {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    k <ᵉ (k +ᶜ n1) :=
  (NAT_1.th13 hk hk).mpr (le_refl_nat hk)

private theorem nat_le_succ {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    k ≤ᵉ (k +ᶜ n1) :=
  (nat_lt_succ hk).1

private theorem n0_lt_n1 : (n0 : TarskiSet.{u}) <ᵉ n1 := by
  have h := nat_lt_succ n0_isNat
  rwa [zero_add_nat n1_isNat] at h
private theorem n1_lt_n2 : (n1 : TarskiSet.{u}) <ᵉ n2 := nat_lt_succ n1_isNat
private theorem n2_lt_n3 : (n2 : TarskiSet.{u}) <ᵉ n3 := nat_lt_succ n2_isNat
private theorem n3_lt_n4 : (n3 : TarskiSet.{u}) <ᵉ n4 := nat_lt_succ n3_isNat
private theorem n4_lt_n5 : (n4 : TarskiSet.{u}) <ᵉ n5 := nat_lt_succ n4_isNat
private theorem n5_lt_n6 : (n5 : TarskiSet.{u}) <ᵉ n6 := nat_lt_succ n5_isNat
private theorem n6_lt_n7 : (n6 : TarskiSet.{u}) <ᵉ n7 := nat_lt_succ n6_isNat
private theorem n7_lt_n8 : (n7 : TarskiSet.{u}) <ᵉ n8 := nat_lt_succ n7_isNat
private theorem n8_lt_n9 : (n8 : TarskiSet.{u}) <ᵉ n9 := nat_lt_succ n8_isNat

private theorem le_zero_eq {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k)
    (h : k ≤ᵉ n0) : k = n0 :=
  le_antisymm_nat hk n0_isNat h (NAT_1.th2 hk)

private theorem le_n9_cases {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k)
    (h : k ≤ᵉ n9) :
    k = n0 ∨ k = n1 ∨ k = n2 ∨ k = n3 ∨ k = n4 ∨
    k = n5 ∨ k = n6 ∨ k = n7 ∨ k = n8 ∨ k = n9 := by
  rcases NAT_1.th8 hk n8_isNat h with h8 | rfl
  · rcases NAT_1.th8 hk n7_isNat h8 with h7 | rfl
    · rcases NAT_1.th8 hk n6_isNat h7 with h6 | rfl
      · rcases NAT_1.th8 hk n5_isNat h6 with h5 | rfl
        · rcases NAT_1.th8 hk n4_isNat h5 with h4 | rfl
          · rcases NAT_1.th8 hk n3_isNat h4 with h3 | rfl
            · rcases NAT_1.th8 hk n2_isNat h3 with h2 | rfl
              · rcases NAT_1.th8 hk n1_isNat h2 with h1 | rfl
                · have h1' : k ≤ᵉ (n0 +ᶜ n1) := by
                    rw [zero_add_nat n1_isNat]; exact h1
                  rcases NAT_1.th8 hk n0_isNat h1' with h0 | h1eq
                  · exact Or.inl (le_zero_eq hk h0)
                  · rw [zero_add_nat n1_isNat] at h1eq
                    exact Or.inr (Or.inl h1eq)
                · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))

-- ============================================================
-- Auxiliary theorems (Th1 - Th4)
-- ============================================================

/-- Set `{k ∈ NAT : k ≤ n}`. -/
noncomputable def natLeSet (n : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep ORDINAL1.omega (fun k => k ≤ᵉ n)

/-- `CQC_THE1:1` (`Th1`) — `{k : k ≤ n + 1} = {i : i ≤ n} ∪ {n + 1}`. -/
theorem th1 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    natLeSet (n +ᶜ n1) = natLeSet n ∪ TARSKI.singleton (n +ᶜ n1) := by
  apply TARSKI.th1
  intro k
  rw [XBOOLE_0.def3, TARSKI.def1, natLeSet, natLeSet, AXIOMS.sep_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨hkω, hle⟩
    have hk : ORDINAL1.isNatural k := mem_omega_isNatural hkω
    rcases NAT_1.th8 hk hn hle with h | h
    · exact Or.inl ⟨hkω, h⟩
    · exact Or.inr h
  · rintro (⟨hkω, hle⟩ | rfl)
    · have hk : ORDINAL1.isNatural k := mem_omega_isNatural hkω
      exact ⟨hkω, le_trans_nat hk hn (NAT_1.add_isNatural hn n1_isNat) hle (nat_le_succ hn)⟩
    · exact ⟨nat_mem_omega (NAT_1.add_isNatural hn n1_isNat), le_refl_nat (NAT_1.add_isNatural hn n1_isNat)⟩

/-- `CQC_THE1:2` (`Th2`) — `{k : k ≤ n}` is finite. -/
theorem th2 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSET_1.isFinite (natLeSet n) := by
  refine NAT_1.sch_Ind (fun m => FINSET_1.isFinite (natLeSet m)) ?_ ?_ n (nat_mem_omega hn)
  · have h0 : natLeSet n0 = TARSKI.singleton n0 := by
      apply TARSKI.th1
      intro k
      rw [natLeSet, AXIOMS.sep_iff, TARSKI.def1]
      constructor
      · rintro ⟨hkω, hle⟩
        exact le_zero_eq (mem_omega_isNatural hkω) hle
      · rintro rfl
        exact ⟨nat_mem_omega n0_isNat, le_refl_nat n0_isNat⟩
    rw [h0]
    exact FINSET_1.singleton_isFinite n0
  · intro k hk ih
    rw [th1 hk]
    exact FINSET_1.union_isFinite ih (FINSET_1.singleton_isFinite (k +ᶜ n1))

/-- `CQC_THE1:3` (`Th3`) — Finite subset of `Y × Z` lies in `A × B` with `A, B` finite. -/
theorem th3 {X Y Z : TarskiSet.{u}} (hX : FINSET_1.isFinite X)
    (hsub : X ⊆ ZFMISC_1.product Y Z) :
    ∃ A B, FINSET_1.isFinite A ∧ A ⊆ Y ∧ FINSET_1.isFinite B ∧ B ⊆ Z ∧
      X ⊆ ZFMISC_1.product A B :=
  FINSET_1.th13 hX hsub

/-- `CQC_THE1:4` (`Th4`) — Finite subset of `Y × Z` (with `Z` finite) lies in `A × Z` with `A` finite. -/
theorem th4 {X Y Z : TarskiSet.{u}} (hX : FINSET_1.isFinite X)
    (_hZ : FINSET_1.isFinite Z) (hsub : X ⊆ ZFMISC_1.product Y Z) :
    ∃ A, FINSET_1.isFinite A ∧ A ⊆ Y ∧ X ⊆ ZFMISC_1.product A Z :=
  FINSET_1.th14 hX hsub

-- ============================================================
-- Axiomatics of a first-order calculus (Def1 - Def2, Th5 - Th20)
-- ============================================================

noncomputable abbrev imp (p q : TarskiSet.{u}) : TarskiSet.{u} := QC_LANG2.impForm p q
noncomputable abbrev conj (p q : TarskiSet.{u}) : TarskiSet.{u} := QC_LANG1.conjForm p q
noncomputable abbrev neg (p : TarskiSet.{u}) : TarskiSet.{u} := QC_LANG1.negForm p
noncomputable abbrev univ (x p : TarskiSet.{u}) : TarskiSet.{u} := QC_LANG1.allForm x p

private theorem neg_cqc {Al p : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) : neg p ∈ CQC_LANG.CQCWFF Al :=
  (CQC_LANG.th8 hAl (CQC_LANG.CQCWFF_subset Al p hp)).mpr hp

private theorem conj_cqc {Al p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al) :
    conj p q ∈ CQC_LANG.CQCWFF Al :=
  (CQC_LANG.th9 hAl (CQC_LANG.CQCWFF_subset Al p hp) (CQC_LANG.CQCWFF_subset Al q hq)).mpr ⟨hp, hq⟩

private theorem imp_cqc {Al p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al) :
    imp p q ∈ CQC_LANG.CQCWFF Al :=
  CQC_LANG.th10 hAl hp hq

private theorem univ_cqc {Al x p : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hx : x ∈ QC_LANG1.boundQCVariables Al) (hp : p ∈ CQC_LANG.CQCWFF Al) :
    univ x p ∈ CQC_LANG.CQCWFF Al :=
  (CQC_LANG.th13 hAl hx (CQC_LANG.CQCWFF_subset Al p hp)).mpr hp


/-- `CQC_THE1:def 1` — `T is being_a_theory`. -/
def isBeingATheory (Al T : TarskiSet.{u}) : Prop :=
  QC_LANG1.VERUM Al ∈ T ∧
  (∀ p q r s x y : TarskiSet.{u},
    p ∈ CQC_LANG.CQCWFF Al → q ∈ CQC_LANG.CQCWFF Al → r ∈ CQC_LANG.CQCWFF Al →
    s ∈ QC_LANG1.QCWFF Al →
    x ∈ QC_LANG1.boundQCVariables Al → y ∈ QC_LANG1.boundQCVariables Al →
    imp (imp (neg p) p) p ∈ T ∧
    imp p (imp (neg p) q) ∈ T ∧
    imp (imp p q) (imp (neg (conj q r)) (neg (conj p r))) ∈ T ∧
    imp (conj p q) (conj q p) ∈ T ∧
    (p ∈ T → imp p q ∈ T → q ∈ T) ∧
    imp (univ x p) p ∈ T ∧
    (imp p q ∈ T → x ∉ QC_LANG1.stillNotBoundIn Al p → imp p (univ x q) ∈ T) ∧
    (CQC_LANG.subst0 Al s x ∈ CQC_LANG.CQCWFF Al →
      CQC_LANG.subst0 Al s y ∈ CQC_LANG.CQCWFF Al →
      x ∉ QC_LANG1.stillNotBoundIn Al s →
      CQC_LANG.subst0 Al s x ∈ T → CQC_LANG.subst0 Al s y ∈ T))

/-- `CQC_THE1:5` (`Th5`) — Intersection of two theories is a theory. -/
theorem th5 {Al T S : TarskiSet.{u}}
    (hT : isBeingATheory Al T) (hS : isBeingATheory Al S) :
    isBeingATheory Al (T ∩ S) := by
  refine ⟨(XBOOLE_0.def4 _ _ _).mpr ⟨hT.1, hS.1⟩, ?_⟩
  intro p q r s x y hp hq hr hs hx hy
  have t := hT.2 p q r s x y hp hq hr hs hx hy
  have u := hS.2 p q r s x y hp hq hr hs hx hy
  refine ⟨(XBOOLE_0.def4 _ _ _).mpr ⟨t.1, u.1⟩,
    (XBOOLE_0.def4 _ _ _).mpr ⟨t.2.1, u.2.1⟩,
    (XBOOLE_0.def4 _ _ _).mpr ⟨t.2.2.1, u.2.2.1⟩,
    (XBOOLE_0.def4 _ _ _).mpr ⟨t.2.2.2.1, u.2.2.2.1⟩,
    fun h1 h2 => (XBOOLE_0.def4 _ _ _).mpr
      ⟨t.2.2.2.2.1 ((XBOOLE_0.def4 _ _ _).mp h1).1 ((XBOOLE_0.def4 _ _ _).mp h2).1,
       u.2.2.2.2.1 ((XBOOLE_0.def4 _ _ _).mp h1).2 ((XBOOLE_0.def4 _ _ _).mp h2).2⟩,
    (XBOOLE_0.def4 _ _ _).mpr ⟨t.2.2.2.2.2.1, u.2.2.2.2.2.1⟩,
    fun h1 h2 => (XBOOLE_0.def4 _ _ _).mpr
      ⟨t.2.2.2.2.2.2.1 ((XBOOLE_0.def4 _ _ _).mp h1).1 h2,
       u.2.2.2.2.2.2.1 ((XBOOLE_0.def4 _ _ _).mp h1).2 h2⟩,
    fun h1 h2 h3 h4 => (XBOOLE_0.def4 _ _ _).mpr
      ⟨t.2.2.2.2.2.2.2 h1 h2 h3 ((XBOOLE_0.def4 _ _ _).mp h4).1,
       u.2.2.2.2.2.2.2 h1 h2 h3 ((XBOOLE_0.def4 _ _ _).mp h4).2⟩⟩

/-- `CQCWFF(Al)` is itself a theory. -/
theorem CQCWFF_isBeingATheory {Al : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al) :
    isBeingATheory Al (CQC_LANG.CQCWFF Al) := by
  refine ⟨CQC_LANG.th6 hAl, ?_⟩
  intro p q r _s x _y hp hq hr _hs hx _hy
  have hnp : neg p ∈ CQC_LANG.CQCWFF Al := neg_cqc hAl hp
  refine ⟨imp_cqc hAl (imp_cqc hAl hnp hp) hp,
    imp_cqc hAl hp (imp_cqc hAl hnp hq),
    imp_cqc hAl (imp_cqc hAl hp hq)
      (imp_cqc hAl (neg_cqc hAl (conj_cqc hAl hq hr))
        (neg_cqc hAl (conj_cqc hAl hp hr))),
    imp_cqc hAl (conj_cqc hAl hp hq) (conj_cqc hAl hq hp),
    fun _ _ => hq,
    imp_cqc hAl (univ_cqc hAl hx hp) hp,
    fun _ _ => imp_cqc hAl hp (univ_cqc hAl hx hq),
    fun _ hsy _ _ => hsy⟩

/-- `CQC_THE1:def 2` — Consequence operation `Cn(X)`. -/
noncomputable def Cn (Al X : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (CQC_LANG.CQCWFF Al)
    (fun t => ∀ T, T ⊆ CQC_LANG.CQCWFF Al → isBeingATheory Al T → X ⊆ T → t ∈ T)

theorem Cn_subset (Al X : TarskiSet.{u}) : Cn Al X ⊆ CQC_LANG.CQCWFF Al :=
  fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).1

/-- `CQC_THE1:def 2` characterization. -/
theorem def2 {Al X t : TarskiSet.{u}} (ht : t ∈ CQC_LANG.CQCWFF Al) :
    t ∈ Cn Al X ↔ ∀ T, T ⊆ CQC_LANG.CQCWFF Al → isBeingATheory Al T → X ⊆ T → t ∈ T := by
  rw [Cn, AXIOMS.sep_iff]
  exact ⟨And.right, fun h => ⟨ht, h⟩⟩

/-- `CQC_THE1:6` (`Th6`) — `VERUM(Al) ∈ Cn(X)`. -/
theorem th6 {Al X : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al) :
    QC_LANG1.VERUM Al ∈ Cn Al X :=
  (def2 (CQC_LANG.th6 hAl)).mpr fun _ _ hT _ => hT.1

/-- `CQC_THE1:7` (`Th7`) — `('not' p => p) => p ∈ Cn(X)`. -/
theorem th7 {Al X p : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) :
    imp (imp (neg p) p) p ∈ Cn Al X := by
  have hmem : imp (imp (neg p) p) p ∈ CQC_LANG.CQCWFF Al :=
    imp_cqc hAl (imp_cqc hAl (neg_cqc hAl hp) hp) hp
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 (QC_LANG1.boundQCVariables_nonempty hAl)
  exact (def2 hmem).mpr fun _ _ hT _ =>
    (hT.2 p p p (QC_LANG1.VERUM Al) x x hp hp hp (CQC_LANG.CQCWFF_subset Al _ (CQC_LANG.th6 hAl)) hx hx).1

/-- `CQC_THE1:8` (`Th8`) — `p => ('not' p => q) ∈ Cn(X)`. -/
theorem th8 {Al X p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al) :
    imp p (imp (neg p) q) ∈ Cn Al X := by
  have hmem : imp p (imp (neg p) q) ∈ CQC_LANG.CQCWFF Al :=
    imp_cqc hAl hp (imp_cqc hAl (neg_cqc hAl hp) hq)
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 (QC_LANG1.boundQCVariables_nonempty hAl)
  exact (def2 hmem).mpr fun _ _ hT _ =>
    (hT.2 p q p (QC_LANG1.VERUM Al) x x hp hq hp (CQC_LANG.CQCWFF_subset Al _ (CQC_LANG.th6 hAl)) hx hx).2.1

/-- `CQC_THE1:9` (`Th9`) — `(p => q) => ('not'(q '&' r) => 'not'(p '&' r)) ∈ Cn(X)`. -/
theorem th9 {Al X p q r : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al) (hr : r ∈ CQC_LANG.CQCWFF Al) :
    imp (imp p q) (imp (neg (conj q r)) (neg (conj p r))) ∈ Cn Al X := by
  have hmem :=
    imp_cqc hAl (imp_cqc hAl hp hq)
      (imp_cqc hAl (neg_cqc hAl (conj_cqc hAl hq hr))
        (neg_cqc hAl (conj_cqc hAl hp hr)))
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 (QC_LANG1.boundQCVariables_nonempty hAl)
  exact (def2 hmem).mpr fun _ _ hT _ =>
    (hT.2 p q r (QC_LANG1.VERUM Al) x x hp hq hr (CQC_LANG.CQCWFF_subset Al _ (CQC_LANG.th6 hAl)) hx hx).2.2.1

/-- `CQC_THE1:10` (`Th10`) — `p '&' q => q '&' p ∈ Cn(X)`. -/
theorem th10 {Al X p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al) :
    imp (conj p q) (conj q p) ∈ Cn Al X := by
  have hmem := imp_cqc hAl (conj_cqc hAl hp hq) (conj_cqc hAl hq hp)
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 (QC_LANG1.boundQCVariables_nonempty hAl)
  exact (def2 hmem).mpr fun _ _ hT _ =>
    (hT.2 p q p (QC_LANG1.VERUM Al) x x hp hq hp (CQC_LANG.CQCWFF_subset Al _ (CQC_LANG.th6 hAl)) hx hx).2.2.2.1

/-- `CQC_THE1:11` (`Th11`) — Modus ponens in `Cn(X)`. -/
theorem th11 {Al X p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al)
    (h1 : p ∈ Cn Al X) (h2 : imp p q ∈ Cn Al X) :
    q ∈ Cn Al X := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 (QC_LANG1.boundQCVariables_nonempty hAl)
  exact (def2 hq).mpr fun T hTsub hT hXT =>
    (hT.2 p q p (QC_LANG1.VERUM Al) x x hp hq hp (CQC_LANG.CQCWFF_subset Al _ (CQC_LANG.th6 hAl)) hx hx).2.2.2.2.1
      ((def2 hp).mp h1 T hTsub hT hXT)
      ((def2 (imp_cqc hAl hp hq)).mp h2 T hTsub hT hXT)

/-- `CQC_THE1:12` (`Th12`) — `All(x, p) => p ∈ Cn(X)`. -/
theorem th12 {Al X p x : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hx : x ∈ QC_LANG1.boundQCVariables Al) :
    imp (univ x p) p ∈ Cn Al X := by
  have hmem := imp_cqc hAl (univ_cqc hAl hx hp) hp
  exact (def2 hmem).mpr fun _ _ hT _ =>
    (hT.2 p p p (QC_LANG1.VERUM Al) x x hp hp hp (CQC_LANG.CQCWFF_subset Al _ (CQC_LANG.th6 hAl)) hx hx).2.2.2.2.2.1

/-- `CQC_THE1:13` (`Th13`) — Universal generalization in `Cn(X)`. -/
theorem th13 {Al X p q x : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al)
    (hx : x ∈ QC_LANG1.boundQCVariables Al)
    (h1 : imp p q ∈ Cn Al X) (h2 : x ∉ QC_LANG1.stillNotBoundIn Al p) :
    imp p (univ x q) ∈ Cn Al X := by
  have hmem := imp_cqc hAl hp (univ_cqc hAl hx hq)
  exact (def2 hmem).mpr fun T hTsub hT hXT =>
    (hT.2 p q p (QC_LANG1.VERUM Al) x x hp hq hp (CQC_LANG.CQCWFF_subset Al _ (CQC_LANG.th6 hAl)) hx hx).2.2.2.2.2.2.1
      ((def2 (imp_cqc hAl hp hq)).mp h1 T hTsub hT hXT) h2

/-- `CQC_THE1:14` (`Th14`) — Variable renaming in `Cn(X)`. -/
theorem th14 {Al X s x y : TarskiSet.{u}}
    (hs : s ∈ QC_LANG1.QCWFF Al)
    (hx : x ∈ QC_LANG1.boundQCVariables Al) (hy : y ∈ QC_LANG1.boundQCVariables Al)
    (hsx : CQC_LANG.subst0 Al s x ∈ CQC_LANG.CQCWFF Al)
    (hsy : CQC_LANG.subst0 Al s y ∈ CQC_LANG.CQCWFF Al)
    (hnb : x ∉ QC_LANG1.stillNotBoundIn Al s)
    (h1 : CQC_LANG.subst0 Al s x ∈ Cn Al X) :
    CQC_LANG.subst0 Al s y ∈ Cn Al X :=
  (def2 hsy).mpr fun T hTsub hT hXT =>
    (hT.2 (CQC_LANG.subst0 Al s x) (CQC_LANG.subst0 Al s x) (CQC_LANG.subst0 Al s x) s x y
      hsx hsx hsx hs hx hy).2.2.2.2.2.2.2
      hsx hsy hnb ((def2 hsx).mp h1 T hTsub hT hXT)

/-- `CQC_THE1:15` (`Th15`) — `Cn(X)` is a theory. -/
theorem th15 {Al X : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al) :
    isBeingATheory Al (Cn Al X) :=
  ⟨th6 hAl, fun _ _ _ _ _ _ hp hq hr hs hx hy =>
    ⟨th7 hAl hp, th8 hAl hp hq, th9 hAl hp hq hr, th10 hAl hp hq,
     th11 hAl hp hq, th12 hAl hp hx, th13 hAl hp hq hx,
     fun hsx hsy hnb h1 => th14 hs hx hy hsx hsy hnb h1⟩⟩

/-- `CQC_THE1:16` (`Th16`) — `T is being_a_theory ∧ X ⊆ T → Cn(X) ⊆ T`. -/
theorem th16 {Al T X : TarskiSet.{u}}
    (hTsub : T ⊆ CQC_LANG.CQCWFF Al) (hT : isBeingATheory Al T) (hXT : X ⊆ T) :
    Cn Al X ⊆ T :=
  fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).2 T hTsub hT hXT

/-- `CQC_THE1:17` (`Th17`) — `X ⊆ Cn(X)`. -/
theorem th17 {Al X : TarskiSet.{u}} (hX : X ⊆ CQC_LANG.CQCWFF Al) :
    X ⊆ Cn Al X :=
  fun t ht => (def2 (hX t ht)).mpr fun _ _ _ hXT => hXT t ht

/-- `CQC_THE1:18` (`Th18`) — `X ⊆ Y → Cn(X) ⊆ Cn(Y)`. -/
theorem th18 {Al X Y : TarskiSet.{u}} (hXY : X ⊆ Y) :
    Cn Al X ⊆ Cn Al Y :=
  fun _ hz =>
    let ⟨ht, h⟩ := (AXIOMS.sep_iff _ _ _).mp hz
    (AXIOMS.sep_iff _ _ _).mpr ⟨ht, fun T hTsub hT hYT => h T hTsub hT (XBOOLE_1.th1 hXY hYT)⟩

/-- `CQC_THE1:19` (`Th19`) — `Cn(Cn(X)) = Cn(X)`. -/
theorem th19 {Al X : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al) :
    Cn Al (Cn Al X) = Cn Al X :=
  TARSKI.th1 fun z => ⟨fun hz => th16 (Cn_subset Al X) (th15 hAl) (fun _ h => h) z hz,
    fun hz => th17 (Cn_subset Al X) z hz⟩

/-- `CQC_THE1:20` (`Th20`) — `T is being_a_theory ↔ Cn(T) = T`. -/
theorem th20 {Al T : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hTsub : T ⊆ CQC_LANG.CQCWFF Al) :
    isBeingATheory Al T ↔ Cn Al T = T :=
  ⟨fun hT => TARSKI.th1 fun z => ⟨fun hz => th16 hTsub hT (fun _ h => h) z hz, fun hz => th17 hTsub z hz⟩,
   fun h => h ▸ th15 hAl⟩

-- ============================================================
-- Proof step kinds and concept of proof (Def3 - Def6, Th21 - Th37)
-- ============================================================

/-- `CQC_THE1:def 3` — `Proof_Step_Kinds = {k : k ≤ 9}`. -/
noncomputable def ProofStepKinds : TarskiSet.{u} := natLeSet n9

theorem ProofStepKinds_nonempty : (ProofStepKinds : TarskiSet.{u}) ≠ ∅ := by
  intro h
  have h0 : n0 ∈ (ProofStepKinds : TarskiSet.{u}) :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨nat_mem_omega n0_isNat, NAT_1.th2 n9_isNat⟩
  rw [h] at h0
  exact (XBOOLE_0.empty_iff n0).mp h0

/-- `CQC_THE1:21` (`Th21`) — `0..9 ∈ Proof_Step_Kinds`. -/
theorem th21 :
    n0 ∈ (ProofStepKinds.{u}) ∧ n1 ∈ (ProofStepKinds.{u}) ∧
    n2 ∈ (ProofStepKinds.{u}) ∧ n3 ∈ (ProofStepKinds.{u}) ∧
    n4 ∈ (ProofStepKinds.{u}) ∧ n5 ∈ (ProofStepKinds.{u}) ∧
    n6 ∈ (ProofStepKinds.{u}) ∧ n7 ∈ (ProofStepKinds.{u}) ∧
    n8 ∈ (ProofStepKinds.{u}) ∧ n9 ∈ (ProofStepKinds.{u}) := by
  have h89 : (n8 : TarskiSet.{u}) ≤ᵉ n9 := n8_lt_n9.1
  have h79 : (n7 : TarskiSet.{u}) ≤ᵉ n9 := le_trans_nat n7_isNat n8_isNat n9_isNat n7_lt_n8.1 h89
  have h69 : (n6 : TarskiSet.{u}) ≤ᵉ n9 := le_trans_nat n6_isNat n7_isNat n9_isNat n6_lt_n7.1 h79
  have h59 : (n5 : TarskiSet.{u}) ≤ᵉ n9 := le_trans_nat n5_isNat n6_isNat n9_isNat n5_lt_n6.1 h69
  have h49 : (n4 : TarskiSet.{u}) ≤ᵉ n9 := le_trans_nat n4_isNat n5_isNat n9_isNat n4_lt_n5.1 h59
  have h39 : (n3 : TarskiSet.{u}) ≤ᵉ n9 := le_trans_nat n3_isNat n4_isNat n9_isNat n3_lt_n4.1 h49
  have h29 : (n2 : TarskiSet.{u}) ≤ᵉ n9 := le_trans_nat n2_isNat n3_isNat n9_isNat n2_lt_n3.1 h39
  have h19 : (n1 : TarskiSet.{u}) ≤ᵉ n9 := le_trans_nat n1_isNat n2_isNat n9_isNat n1_lt_n2.1 h29
  have h09 : (n0 : TarskiSet.{u}) ≤ᵉ n9 := NAT_1.th2 n9_isNat
  exact ⟨(AXIOMS.sep_iff _ _ _).mpr ⟨nat_mem_omega n0_isNat, h09⟩,
    (AXIOMS.sep_iff _ _ _).mpr ⟨nat_mem_omega n1_isNat, h19⟩,
    (AXIOMS.sep_iff _ _ _).mpr ⟨nat_mem_omega n2_isNat, h29⟩,
    (AXIOMS.sep_iff _ _ _).mpr ⟨nat_mem_omega n3_isNat, h39⟩,
    (AXIOMS.sep_iff _ _ _).mpr ⟨nat_mem_omega n4_isNat, h49⟩,
    (AXIOMS.sep_iff _ _ _).mpr ⟨nat_mem_omega n5_isNat, h59⟩,
    (AXIOMS.sep_iff _ _ _).mpr ⟨nat_mem_omega n6_isNat, h69⟩,
    (AXIOMS.sep_iff _ _ _).mpr ⟨nat_mem_omega n7_isNat, h79⟩,
    (AXIOMS.sep_iff _ _ _).mpr ⟨nat_mem_omega n8_isNat, h89⟩,
    (AXIOMS.sep_iff _ _ _).mpr ⟨nat_mem_omega n9_isNat, le_refl_nat n9_isNat⟩⟩

/-- `CQC_THE1:22` (`Th22`) — `Proof_Step_Kinds` is finite. -/
theorem th22 : FINSET_1.isFinite (ProofStepKinds : TarskiSet.{u}) := th2 n9_isNat

/-- Domain type for proof sequences: `CQC-WFF(Al) × Proof_Step_Kinds`. -/
noncomputable def ProofStepDom (Al : TarskiSet.{u}) : TarskiSet.{u} :=
  ZFMISC_1.product (CQC_LANG.CQCWFF Al) ProofStepKinds

private theorem apply_mem_dom_step {Al f n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) f)
    (hn : ORDINAL1.isNatural n) (h1 : n1 ≤ᵉ n) (h2 : n ≤ᵉ FINSEQ_1.len f) :
    FUNCT_1.apply f n ∈ ProofStepDom Al := by
  have hdom : n ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf.1]
    exact (FINSEQ_1.th1 hn).mpr ⟨h1, h2⟩
  exact hf.2 _ (FUNCT_1.th3 hf.1.1.2 hdom)

private theorem apply_fst_mem_CQCWFF {Al f n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) f)
    (hn : ORDINAL1.isNatural n) (h1 : n1 ≤ᵉ n) (h2 : n ≤ᵉ FINSEQ_1.len f) :
    XTUPLE_0.fst (FUNCT_1.apply f n) ∈ CQC_LANG.CQCWFF Al := by
  obtain ⟨a, b, ha, _hb, heq⟩ :=
    (ZFMISC_1.def2 _ _ _).mp (apply_mem_dom_step hf hn h1 h2)
  rw [heq, XTUPLE_0.fst_pair]
  exact ha

private theorem apply_snd_mem_PSK {Al f n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) f)
    (hn : ORDINAL1.isNatural n) (h1 : n1 ≤ᵉ n) (h2 : n ≤ᵉ FINSEQ_1.len f) :
    XTUPLE_0.snd (FUNCT_1.apply f n) ∈ ProofStepKinds := by
  obtain ⟨a, b, _ha, hb, heq⟩ :=
    (ZFMISC_1.def2 _ _ _).mp (apply_mem_dom_step hf hn h1 h2)
  rw [heq, XTUPLE_0.snd_pair]
  exact hb

/-- `CQC_THE1:23` (`Th23`) — For `1 ≤ n ≤ len f`, `(f.n).snd ∈ {0..9}`. -/
theorem th23 {Al f n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) f)
    (hn : ORDINAL1.isNatural n) (h1 : n1 ≤ᵉ n) (h2 : n ≤ᵉ FINSEQ_1.len f) :
    let k := XTUPLE_0.snd (FUNCT_1.apply f n)
    k = n0 ∨ k = n1 ∨ k = n2 ∨ k = n3 ∨ k = n4 ∨
    k = n5 ∨ k = n6 ∨ k = n7 ∨ k = n8 ∨ k = n9 := by
  have hk := (AXIOMS.sep_iff _ _ _).mp (apply_snd_mem_PSK hf hn h1 h2)
  exact le_n9_cases (mem_omega_isNatural hk.1) hk.2

/-- `CQC_THE1:def 4` — `PR, n is_a_correct_step_wrt X`. -/
def isCorrectStepWrt (Al PR n X : TarskiSet.{u}) : Prop :=
  let a := XTUPLE_0.fst (FUNCT_1.apply PR n)
  let k := XTUPLE_0.snd (FUNCT_1.apply PR n)
  (k = n0 → a ∈ X) ∧
  (k = n1 → a = QC_LANG1.VERUM Al) ∧
  (k = n2 → ∃ p, p ∈ CQC_LANG.CQCWFF Al ∧ a = imp (imp (neg p) p) p) ∧
  (k = n3 → ∃ p q, p ∈ CQC_LANG.CQCWFF Al ∧ q ∈ CQC_LANG.CQCWFF Al ∧
    a = imp p (imp (neg p) q)) ∧
  (k = n4 → ∃ p q r, p ∈ CQC_LANG.CQCWFF Al ∧ q ∈ CQC_LANG.CQCWFF Al ∧ r ∈ CQC_LANG.CQCWFF Al ∧
    a = imp (imp p q) (imp (neg (conj q r)) (neg (conj p r)))) ∧
  (k = n5 → ∃ p q, p ∈ CQC_LANG.CQCWFF Al ∧ q ∈ CQC_LANG.CQCWFF Al ∧
    a = imp (conj p q) (conj q p)) ∧
  (k = n6 → ∃ p x, p ∈ CQC_LANG.CQCWFF Al ∧ x ∈ QC_LANG1.boundQCVariables Al ∧
    a = imp (univ x p) p) ∧
  (k = n7 → ∃ i j p q, ORDINAL1.isNatural i ∧ ORDINAL1.isNatural j ∧
    p ∈ CQC_LANG.CQCWFF Al ∧ q ∈ CQC_LANG.CQCWFF Al ∧
    n1 ≤ᵉ i ∧ i <ᵉ n ∧ n1 ≤ᵉ j ∧ j <ᵉ i ∧
    p = XTUPLE_0.fst (FUNCT_1.apply PR j) ∧ q = a ∧
    XTUPLE_0.fst (FUNCT_1.apply PR i) = imp p q) ∧
  (k = n8 → ∃ i p q x, ORDINAL1.isNatural i ∧
    p ∈ CQC_LANG.CQCWFF Al ∧ q ∈ CQC_LANG.CQCWFF Al ∧ x ∈ QC_LANG1.boundQCVariables Al ∧
    n1 ≤ᵉ i ∧ i <ᵉ n ∧
    XTUPLE_0.fst (FUNCT_1.apply PR i) = imp p q ∧
    x ∉ QC_LANG1.stillNotBoundIn Al p ∧ a = imp p (univ x q)) ∧
  (k = n9 → ∃ i x y s, ORDINAL1.isNatural i ∧
    x ∈ QC_LANG1.boundQCVariables Al ∧ y ∈ QC_LANG1.boundQCVariables Al ∧
    s ∈ QC_LANG1.QCWFF Al ∧
    n1 ≤ᵉ i ∧ i <ᵉ n ∧
    CQC_LANG.subst0 Al s x ∈ CQC_LANG.CQCWFF Al ∧
    CQC_LANG.subst0 Al s y ∈ CQC_LANG.CQCWFF Al ∧
    x ∉ QC_LANG1.stillNotBoundIn Al s ∧
    CQC_LANG.subst0 Al s x = XTUPLE_0.fst (FUNCT_1.apply PR i) ∧
    CQC_LANG.subst0 Al s y = a)

/-- `CQC_THE1:def 5` — `f is_a_proof_wrt X`. -/
def isProofWrt (Al X f : TarskiSet.{u}) : Prop :=
  f ≠ ∅ ∧ ∀ n, ORDINAL1.isNatural n → n1 ≤ᵉ n → n ≤ᵉ FINSEQ_1.len f →
    isCorrectStepWrt Al f n X

/-- `CQC_THE1:24` (`Th24`) — `f is_a_proof_wrt X → rng f ≠ ∅`. -/
theorem th24 {Al X f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) f)
    (hpr : isProofWrt Al X f) :
    RELAT_1.rng f ≠ ∅ := by
  intro hrng
  apply hpr.1
  exact RELAT_1.th41 hf.1.1.1 (Or.inr hrng)


private theorem seg_zero : FINSEQ_1.Seg (∅ : TarskiSet.{u}) = ∅ := by
  apply TARSKI.th1; intro z; constructor
  · intro hz
    have h := (FINSEQ_1.def1 ∅ z).mp hz
    have hz_nat := mem_omega_isNatural h.1
    exact False.elim (n0_lt_n1.2 (le_antisymm_nat n0_isNat n1_isNat n0_lt_n1.1
      (le_trans_nat n1_isNat hz_nat n0_isNat h.2.1 h.2.2)))
  · intro hz; exact False.elim ((XBOOLE_0.empty_iff z).mp hz)

/-- `CQC_THE1:25` (`Th25`) — `f is_a_proof_wrt X → 1 ≤ len f`. -/
theorem th25 {Al X f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) f)
    (hpr : isProofWrt Al X f) :
    n1 ≤ᵉ FINSEQ_1.len f := by
  have hne : FINSEQ_1.len f ≠ ∅ := by
    intro h0
    have hdom : RELAT_1.dom f = ∅ := by rw [← FINSEQ_1.def3 hf.1, h0, seg_zero]
    exact hpr.1 (RELAT_1.th41 hf.1.1.1 (Or.inl hdom))
  have hlt : n0 <ᵉ FINSEQ_1.len f := NAT_1.th3 (FINSEQ_1.len_isNatural hf.1) hne.symm
  have hlt' : (n0 : TarskiSet.{u}) <ᵉ FINSEQ_1.len f := hlt
  have hle0 : (∅ : TarskiSet.{u}) +ᶜ n1 ≤ᵉ FINSEQ_1.len f := by
    have hNat := FINSEQ_1.len_isNatural hf.1
    rcases NAT_1.th6 hNat with h0 | ⟨k, hk, heq⟩
    · exact False.elim (hne h0)
    · rw [zero_add_nat n1_isNat, heq]
      have hk0 := NAT_1.th2 hk
      have := XREAL_1.th7 (nat_isReal n0_isNat) (nat_isReal hk)
        (nat_isReal n1_isNat) (nat_isReal n1_isNat) hk0 (le_refl_nat n1_isNat)
      rwa [zero_add_nat n1_isNat] at this
  rwa [zero_add_nat n1_isNat] at hle0

/-- `CQC_THE1:26` (`Th26`) — First step of a proof has kind in `{0..6}`. -/
theorem th26 {Al X f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) f)
    (hpr : isProofWrt Al X f) :
    let k := XTUPLE_0.snd (FUNCT_1.apply f n1)
    k = n0 ∨ k = n1 ∨ k = n2 ∨ k = n3 ∨ k = n4 ∨ k = n5 ∨ k = n6 := by
  have hlen := th25 hf hpr
  have hst := hpr.2 n1 n1_isNat (le_refl_nat n1_isNat) hlen
  have not_lt1 : ∀ i, ORDINAL1.isNatural i → n1 ≤ᵉ i → ¬(i <ᵉ n1) := by
    intro i hi h1i hi1
    exact hi1.2 (le_antisymm_nat (hi) n1_isNat hi1.1 h1i)
  rcases th23 hf n1_isNat (le_refl_nat n1_isNat) hlen with
    h | h | h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · obtain ⟨i, _, _, _, hi, _, _, _, h1i, hi1, _⟩ := hst.2.2.2.2.2.2.2.1 h
    exact False.elim (not_lt1 i hi h1i hi1)
  · obtain ⟨i, _, _, _, hi, _, _, _, h1i, hi1, _⟩ := hst.2.2.2.2.2.2.2.2.1 h
    exact False.elim (not_lt1 i hi h1i hi1)
  · obtain ⟨i, _, _, _, hi, _, _, _, h1i, hi1, _⟩ := hst.2.2.2.2.2.2.2.2.2 h
    exact False.elim (not_lt1 i hi h1i hi1)

/-- `CQC_THE1:27` (`Th27`) — Prefix preservation of `is_a_correct_step_wrt`. -/
theorem th27 {Al X f g n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) f)
    (hg : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) g)
    (hn : ORDINAL1.isNatural n) (h1 : n1 ≤ᵉ n) (h2 : n ≤ᵉ FINSEQ_1.len f) :
    isCorrectStepWrt Al f n X ↔ isCorrectStepWrt Al (f ^ᶠ g) n X := by
  have heqn : FUNCT_1.apply (f ^ᶠ g) n = FUNCT_1.apply f n :=
    FINSEQ_1.th64 hf.1 hg.1 hn h1 h2
  have heqi : ∀ i, ORDINAL1.isNatural i → n1 ≤ᵉ i → i <ᵉ n →
      FUNCT_1.apply (f ^ᶠ g) i = FUNCT_1.apply f i := by
    intro i hi h1i hin
    exact FINSEQ_1.th64 hf.1 hg.1 hi h1i
      (le_trans_nat hi hn (FINSEQ_1.len_isNatural hf.1) hin.1 h2)
  unfold isCorrectStepWrt
  rw [heqn]
  constructor
  · intro h
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
    · intro hk
      obtain ⟨i, j, p, q, hi, hj, hp, hq, h1i, hin, h1j, hji, hpj, hqa, himp⟩ := h.2.2.2.2.2.2.2.1 hk
      have hjn : j <ᵉ n := lt_trans_nat hj hi hn hji hin
      exact ⟨i, j, p, q, hi, hj, hp, hq, h1i, hin, h1j, hji,
        by rw [heqi j hj h1j hjn]; exact hpj, hqa,
        by rw [heqi i hi h1i hin]; exact himp⟩
    · intro hk
      obtain ⟨i, p, q, x, hi, hp, hq, hx, h1i, hin, himp, hnb, ha⟩ := h.2.2.2.2.2.2.2.2.1 hk
      exact ⟨i, p, q, x, hi, hp, hq, hx, h1i, hin,
        by rw [heqi i hi h1i hin]; exact himp, hnb, ha⟩
    · intro hk
      obtain ⟨i, x, y, s, hi, hx, hy, hs, h1i, hin, hsx, hsy, hnb, h1s, h2s⟩ := h.2.2.2.2.2.2.2.2.2 hk
      exact ⟨i, x, y, s, hi, hx, hy, hs, h1i, hin, hsx, hsy, hnb,
        by rw [heqi i hi h1i hin]; exact h1s, h2s⟩
  · intro h
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
    · intro hk
      obtain ⟨i, j, p, q, hi, hj, hp, hq, h1i, hin, h1j, hji, hpj, hqa, himp⟩ := h.2.2.2.2.2.2.2.1 hk
      have hjn : j <ᵉ n := lt_trans_nat hj hi hn hji hin
      exact ⟨i, j, p, q, hi, hj, hp, hq, h1i, hin, h1j, hji,
        by rw [← heqi j hj h1j hjn]; exact hpj, hqa,
        by rw [← heqi i hi h1i hin]; exact himp⟩
    · intro hk
      obtain ⟨i, p, q, x, hi, hp, hq, hx, h1i, hin, himp, hnb, ha⟩ := h.2.2.2.2.2.2.2.2.1 hk
      exact ⟨i, p, q, x, hi, hp, hq, hx, h1i, hin,
        by rw [← heqi i hi h1i hin]; exact himp, hnb, ha⟩
    · intro hk
      obtain ⟨i, x, y, s, hi, hx, hy, hs, h1i, hin, hsx, hsy, hnb, h1s, h2s⟩ := h.2.2.2.2.2.2.2.2.2 hk
      exact ⟨i, x, y, s, hi, hx, hy, hs, h1i, hin, hsx, hsy, hnb,
        by rw [← heqi i hi h1i hin]; exact h1s, h2s⟩

/-- `CQC_THE1:28` (`Th28`) — Suffix shift of `is_a_correct_step_wrt`. -/
theorem th28 {Al X f g n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) f)
    (hg : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) g)
    (hn : ORDINAL1.isNatural n) (h1 : n1 ≤ᵉ n) (h2 : n ≤ᵉ FINSEQ_1.len g)
    (hstep : isCorrectStepWrt Al g n X) :
    isCorrectStepWrt Al (f ^ᶠ g) (n +ᶜ FINSEQ_1.len f) X := by
  have hlf := FINSEQ_1.len_isNatural hf.1
  have hlg := FINSEQ_1.len_isNatural hg.1
  have hcomm : n +ᶜ FINSEQ_1.len f = FINSEQ_1.len f +ᶜ n := XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex hlf)
  have heqn : FUNCT_1.apply (f ^ᶠ g) (n +ᶜ FINSEQ_1.len f) = FUNCT_1.apply g n := by
    rw [hcomm]; exact FINSEQ_1.th65 hf.1 hg.1 hn h1 h2
  have shift_le1 : ∀ i, ORDINAL1.isNatural i → n1 ≤ᵉ i → n1 ≤ᵉ (FINSEQ_1.len f +ᶜ i) := by
    intro i hi h1i
    have h0 := NAT_1.th2 hlf
    have := XREAL_1.th7 (nat_isReal n0_isNat) (nat_isReal hlf)
      (nat_isReal n1_isNat) (nat_isReal hi) h0 h1i
    rwa [zero_add_nat n1_isNat] at this
  have shift_lt : ∀ i k, ORDINAL1.isNatural i → ORDINAL1.isNatural k → i <ᵉ k →
      (FINSEQ_1.len f +ᶜ i) <ᵉ (FINSEQ_1.len f +ᶜ k) := by
    intro i k hi hk hik
    rw [XCMPLX_0.add_comm (nat_isComplex hlf) (nat_isComplex hi), XCMPLX_0.add_comm (nat_isComplex hlf) (nat_isComplex hk)]
    exact XREAL_1.th8 (nat_isReal hi) (nat_isReal hk) (nat_isReal hlf) (nat_isReal hlf) hik (le_refl_nat hlf)
  unfold isCorrectStepWrt at hstep ⊢
  rw [heqn]
  refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1,
    hstep.2.2.2.2.2.1, hstep.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · intro hk
    obtain ⟨i, j, p, q, hi, hj, hp, hq, h1i, hin, h1j, hji, hpj, hqa, himp⟩ := hstep.2.2.2.2.2.2.2.1 hk
    have hjn : j <ᵉ n := lt_trans_nat hj hi hn hji hin
    have hi_le : i ≤ᵉ FINSEQ_1.len g := le_trans_nat hi hn hlg hin.1 h2
    have hj_le : j ≤ᵉ FINSEQ_1.len g := le_trans_nat hj hn hlg hjn.1 h2
    refine ⟨FINSEQ_1.len f +ᶜ i, FINSEQ_1.len f +ᶜ j, p, q,
      NAT_1.add_isNatural hlf hi, NAT_1.add_isNatural hlf hj, hp, hq,
      shift_le1 i hi h1i, hcomm ▸ shift_lt i n hi hn hin,
      shift_le1 j hj h1j, shift_lt j i hj hi hji, ?_, hqa, ?_⟩
    · rw [FINSEQ_1.th65 hf.1 hg.1 hj h1j hj_le]; exact hpj
    · rw [FINSEQ_1.th65 hf.1 hg.1 hi h1i hi_le]; exact himp
  · intro hk
    obtain ⟨i, p, q, x, hi, hp, hq, hx, h1i, hin, himp, hnb, ha⟩ := hstep.2.2.2.2.2.2.2.2.1 hk
    have hi_le : i ≤ᵉ FINSEQ_1.len g := le_trans_nat hi hn hlg hin.1 h2
    refine ⟨FINSEQ_1.len f +ᶜ i, p, q, x, NAT_1.add_isNatural hlf hi, hp, hq, hx,
      shift_le1 i hi h1i, hcomm ▸ shift_lt i n hi hn hin, ?_, hnb, ha⟩
    rw [FINSEQ_1.th65 hf.1 hg.1 hi h1i hi_le]; exact himp
  · intro hk
    obtain ⟨i, x, y, s, hi, hx, hy, hs, h1i, hin, hsx, hsy, hnb, h1s, h2s⟩ := hstep.2.2.2.2.2.2.2.2.2 hk
    have hi_le : i ≤ᵉ FINSEQ_1.len g := le_trans_nat hi hn hlg hin.1 h2
    refine ⟨FINSEQ_1.len f +ᶜ i, x, y, s, NAT_1.add_isNatural hlf hi, hx, hy, hs,
      shift_le1 i hi h1i, hcomm ▸ shift_lt i n hi hn hin, hsx, hsy, hnb, ?_, h2s⟩
    rw [FINSEQ_1.th65 hf.1 hg.1 hi h1i hi_le]; exact h1s

/-- Concatenation of two `ProofStepDom Al` finite sequences is again a `ProofStepDom Al` finite sequence. -/
theorem concat_isFinSequenceOf {D f g : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf D f) (hg : FINSEQ_1.isFinSequenceOf D g) :
    FINSEQ_1.isFinSequenceOf D (f ^ᶠ g) := by
  refine ⟨FINSEQ_1.concat_isFinSequence hf.1 hg.1, ?_⟩
  rw [FINSEQ_1.th31 hf.1 hg.1]
  exact XBOOLE_1.th8 hf.2 hg.2

/-- `CQC_THE1:29` (`Th29`) — Concatenation of two proofs is a proof. -/
theorem th29 {Al X f g : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) f)
    (hg : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) g)
    (hpf : isProofWrt Al X f) (hpg : isProofWrt Al X g) :
    isProofWrt Al X (f ^ᶠ g) := by
  refine ⟨FINSEQ_1.concat_nonempty_left hf.1 hg.1 hpf.1, ?_⟩
  intro n hn h1 hle
  rw [FINSEQ_1.th22 hf.1 hg.1] at hle
  have hlf := FINSEQ_1.len_isNatural hf.1
  have hlg := FINSEQ_1.len_isNatural hg.1
  by_cases hnf : n ≤ᵉ FINSEQ_1.len f
  · exact (th27 hf hg hn h1 hnf).mp (hpf.2 n hn h1 hnf)
  · have hlt : FINSEQ_1.len f <ᵉ n := not_le_nat hn hlf hnf
    obtain ⟨k, hk, hnk⟩ := NAT_1.th10 hlf hn hlt.1
    have hk0 : k ≠ ∅ := by
      intro h0; rw [h0, show (∅ : TarskiSet.{u}) = n0 from rfl, add_zero_nat hlf] at hnk; exact hlt.2 hnk.symm
    have h1k : n1 ≤ᵉ k := by
      rcases NAT_1.th6 hk with h0 | ⟨m, hm, rfl⟩
      · exact False.elim (hk0 h0)
      · have := XREAL_1.th7 (nat_isReal n0_isNat) (nat_isReal hm)
          (nat_isReal n1_isNat) (nat_isReal n1_isNat) (NAT_1.th2 hm) (le_refl_nat n1_isNat)
        rwa [zero_add_nat n1_isNat] at this
    have hkg : k ≤ᵉ FINSEQ_1.len g := by
      rw [hnk, XCMPLX_0.add_comm (nat_isComplex hlf) (nat_isComplex hk),
        XCMPLX_0.add_comm (nat_isComplex hlf) (nat_isComplex hlg)] at hle
      exact (XREAL_1.th6 (nat_isReal hk) (nat_isReal hlg) (nat_isReal hlf)).mpr hle
    have hstep := th28 hf hg hk h1k hkg (hpg.2 k hk h1k hkg)
    rwa [XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex hlf), ← hnk] at hstep

/-- `CQC_THE1:30` (`Th30`) — Monotonicity of proofs in the premise set. -/
theorem th30 {Al X Y f : TarskiSet.{u}}
    (hpr : isProofWrt Al X f) (hXY : X ⊆ Y) :
    isProofWrt Al Y f := by
  refine ⟨hpr.1, fun n hn h1 h2 => ?_⟩
  have h := hpr.2 n hn h1 h2
  exact ⟨fun hk => hXY _ (h.1 hk), h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2⟩

/-- `CQC_THE1:31` (`Th31`) — Every step of a proof belongs to `Cn(X)`. -/
theorem th31 {Al X f l : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hX : X ⊆ CQC_LANG.CQCWFF Al)
    (hf : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) f)
    (hpr : isProofWrt Al X f)
    (hl : ORDINAL1.isNatural l) (h1 : n1 ≤ᵉ l) (h2 : l ≤ᵉ FINSEQ_1.len f) :
    XTUPLE_0.fst (FUNCT_1.apply f l) ∈ Cn Al X := by
  have strong : ∀ m, m ∈ ORDINAL1.omega →
      ∀ n, ORDINAL1.isNatural n → n1 ≤ᵉ n → n ≤ᵉ m → n ≤ᵉ FINSEQ_1.len f →
        XTUPLE_0.fst (FUNCT_1.apply f n) ∈ Cn Al X := by
    refine NAT_1.sch_Ind
      (fun m => ∀ n, ORDINAL1.isNatural n → n1 ≤ᵉ n → n ≤ᵉ m → n ≤ᵉ FINSEQ_1.len f →
        XTUPLE_0.fst (FUNCT_1.apply f n) ∈ Cn Al X) ?_ ?_
    · intro n hn h1n hn0 _
      have := le_trans_nat n1_isNat hn n0_isNat h1n hn0
      exact False.elim (n0_lt_n1.2 (le_antisymm_nat (n0_isNat) n1_isNat n0_lt_n1.1 this))
    · intro m hm ih n hn h1n hnm1 hnf
      rcases NAT_1.th8 hn hm hnm1 with hnm | rfl
      · exact ih n hn h1n hnm hnf
      · have hst := hpr.2 (m +ᶜ n1) hn h1n hnf
        rcases th23 hf hn h1n hnf with
          hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
        · exact th17 hX _ (hst.1 hk)
        · rw [hst.2.1 hk]; exact th6 hAl
        · obtain ⟨p, hp, heq⟩ := hst.2.2.1 hk; rw [heq]; exact th7 hAl hp
        · obtain ⟨p, q, hp, hq, heq⟩ := hst.2.2.2.1 hk; rw [heq]; exact th8 hAl hp hq
        · obtain ⟨p, q, r, hp, hq, hr, heq⟩ := hst.2.2.2.2.1 hk; rw [heq]; exact th9 hAl hp hq hr
        · obtain ⟨p, q, hp, hq, heq⟩ := hst.2.2.2.2.2.1 hk; rw [heq]; exact th10 hAl hp hq
        · obtain ⟨p, x, hp, hx, heq⟩ := hst.2.2.2.2.2.2.1 hk; rw [heq]; exact th12 hAl hp hx
        · obtain ⟨i, j, p, q, hi, hj, hp, hq, h1i, hin, h1j, hji, hpj, hqa, himp⟩ :=
            hst.2.2.2.2.2.2.2.1 hk
          have him : i ≤ᵉ m := (NAT_1.th13 hi hm).mp hin
          have hjm : j ≤ᵉ m := le_trans_nat hj hi hm hji.1 him
          have hif : i ≤ᵉ FINSEQ_1.len f := le_trans_nat hi hn (FINSEQ_1.len_isNatural hf.1) hin.1 hnf
          have hjf : j ≤ᵉ FINSEQ_1.len f := le_trans_nat hj hi (FINSEQ_1.len_isNatural hf.1) hji.1 hif
          have hpCn : p ∈ Cn Al X := hpj ▸ ih j hj h1j hjm hjf
          have himpCn : imp p q ∈ Cn Al X := himp ▸ ih i hi h1i him hif
          rw [← hqa]; exact th11 hAl hp hq hpCn himpCn
        · obtain ⟨i, p, q, x, hi, hp, hq, hx, h1i, hin, himp, hnb, ha⟩ :=
            hst.2.2.2.2.2.2.2.2.1 hk
          have him : i ≤ᵉ m := (NAT_1.th13 hi hm).mp hin
          have hif : i ≤ᵉ FINSEQ_1.len f := le_trans_nat hi hn (FINSEQ_1.len_isNatural hf.1) hin.1 hnf
          have himpCn : imp p q ∈ Cn Al X := himp ▸ ih i hi h1i him hif
          rw [ha]; exact th13 hAl hp hq hx himpCn hnb
        · obtain ⟨i, x, y, s, hi, hx, hy, hs, h1i, hin, hsx, hsy, hnb, h1s, h2s⟩ :=
            hst.2.2.2.2.2.2.2.2.2 hk
          have him : i ≤ᵉ m := (NAT_1.th13 hi hm).mp hin
          have hif : i ≤ᵉ FINSEQ_1.len f := le_trans_nat hi hn (FINSEQ_1.len_isNatural hf.1) hin.1 hnf
          have hsxCn : CQC_LANG.subst0 Al s x ∈ Cn Al X := h1s ▸ ih i hi h1i him hif
          rw [← h2s]; exact th14 hs hx hy hsx hsy hnb hsxCn
  exact strong l (nat_mem_omega hl) l hl h1 (le_refl_nat hl) h2

/-- `CQC_THE1:def 6` — `Effect(f) = (f.(len f)).fst`. -/
noncomputable def Effect (f : TarskiSet.{u}) : TarskiSet.{u} :=
  XTUPLE_0.fst (FUNCT_1.apply f (FINSEQ_1.len f))

theorem Effect_mem_CQCWFF {Al f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) f)
    (hne : f ≠ ∅) :
    Effect f ∈ CQC_LANG.CQCWFF Al := by
  have h1 : n1 ≤ᵉ FINSEQ_1.len f := by
    have h0 : FINSEQ_1.len f ≠ ∅ := by
      intro h0
      have hdom : RELAT_1.dom f = ∅ := by rw [← FINSEQ_1.def3 hf.1, h0, seg_zero]
      exact hne (RELAT_1.th41 hf.1.1.1 (Or.inl hdom))
    rcases NAT_1.th6 (FINSEQ_1.len_isNatural hf.1) with hz | ⟨k, hk, heq⟩
    · exact False.elim (h0 hz)
    · rw [heq]
      have := XREAL_1.th7 (nat_isReal n0_isNat) (nat_isReal hk)
        (nat_isReal n1_isNat) (nat_isReal n1_isNat) (NAT_1.th2 hk) (le_refl_nat n1_isNat)
      rwa [zero_add_nat n1_isNat] at this
  exact apply_fst_mem_CQCWFF hf (FINSEQ_1.len_isNatural hf.1) h1 (le_refl_nat (FINSEQ_1.len_isNatural hf.1))

/-- `CQC_THE1:32` (`Th32`) — `f is_a_proof_wrt X → Effect(f) ∈ Cn(X)`. -/
theorem th32 {Al X f : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hX : X ⊆ CQC_LANG.CQCWFF Al)
    (hf : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) f)
    (hpr : isProofWrt Al X f) :
    Effect f ∈ Cn Al X :=
  th31 hAl hX hf hpr (FINSEQ_1.len_isNatural hf.1) (th25 hf hpr) (le_refl_nat (FINSEQ_1.len_isNatural hf.1))

-- Helper: singleton proof sequence `<* [a, k] *>`
private theorem singletonSeq_isFinSequenceOf {D x : TarskiSet.{u}} (hx : x ∈ D) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq x) := by
  refine ⟨FINSEQ_1.singletonSeq_isFinSequence x, ?_⟩
  intro z hz
  rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2] at hz
  rw [(TARSKI.def1 x z).mp hz]
  exact hx

private theorem apply_singletonSeq_one (x : TarskiSet.{u}) :
    FUNCT_1.apply (FINSEQ_1.singletonSeq x) n1 = x := by
  have hf := (FINSEQ_1.singletonSeq_isFinSequence x).1
  have hmem : TARSKI.pair n1 x ∈ FINSEQ_1.singletonSeq x := by
    rw [FINSEQ_1.th37]; exact (TARSKI.def1 _ _).mpr rfl
  have hdom : n1 ∈ RELAT_1.dom (FINSEQ_1.singletonSeq x) := RELAT_1.pair_mem_dom hmem
  have hp := (FUNCT_1.def2 (f := FINSEQ_1.singletonSeq x) (x := n1)).1 hdom
  exact hf.2 n1 _ x hp hmem

private theorem mk_single_proof {Al X a k : TarskiSet.{u}}
    (ha : a ∈ CQC_LANG.CQCWFF Al) (hk : k ∈ ProofStepKinds)
    (hstep : isCorrectStepWrt Al (FINSEQ_1.singletonSeq (TARSKI.pair a k)) n1 X) :
    ∃ f, FINSEQ_1.isFinSequenceOf (ProofStepDom Al) f ∧
      isProofWrt Al X f ∧ Effect f = a := by
  let f := FINSEQ_1.singletonSeq (TARSKI.pair a k)
  have hf : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) f :=
    singletonSeq_isFinSequenceOf ((ZFMISC_1.def2 _ _ _).mpr ⟨a, k, ha, hk, rfl⟩)
  have hpr : isProofWrt Al X f := by
    refine ⟨FINSEQ_1.singletonSeq_nonempty _, ?_⟩
    intro n hn h1 h2
    rw [FINSEQ_1.len_singletonSeq] at h2
    have hneq : n = n1 := le_antisymm_nat (hn) n1_isNat h2 h1
    rw [hneq]; exact hstep
  have heff : Effect f = a := by
    unfold Effect
    rw [FINSEQ_1.len_singletonSeq, apply_singletonSeq_one, XTUPLE_0.fst_pair]
  exact ⟨f, hf, hpr, heff⟩

private theorem ne_of_lt_nat {a b : TarskiSet.{u}} (h : a <ᵉ b) : a ≠ b := h.2
private theorem ne_of_gt_nat {a b : TarskiSet.{u}} (h : b <ᵉ a) : a ≠ b := h.2.symm

/-- Set of formulas provable from `X`. -/
noncomputable def Provable (Al X : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (CQC_LANG.CQCWFF Al)
    (fun F => ∃ f, FINSEQ_1.isFinSequenceOf (ProofStepDom Al) f ∧
      isProofWrt Al X f ∧ Effect f = F)

/-- `CQC_THE1:33` (`Th33`) — `X ⊆ {F : ∃ f, f is_a_proof_wrt X ∧ Effect(f) = F}`. -/
theorem th33 {Al X : TarskiSet.{u}} (hX : X ⊆ CQC_LANG.CQCWFF Al) :
    X ⊆ Provable Al X := by
  intro F hF
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hX F hF, mk_single_proof (hX F hF) th21.1 ?_⟩
  unfold isCorrectStepWrt
  rw [apply_singletonSeq_one, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  have h01 : (n0 : TarskiSet.{u}) ≠ n1 := n0_lt_n1.2
  have h02 : (n0 : TarskiSet.{u}) ≠ n2 := (lt_trans_nat n0_isNat n1_isNat n2_isNat n0_lt_n1 n1_lt_n2).2
  have h03 : (n0 : TarskiSet.{u}) ≠ n3 := (lt_trans_nat n0_isNat n2_isNat n3_isNat (lt_trans_nat n0_isNat n1_isNat n2_isNat n0_lt_n1 n1_lt_n2) n2_lt_n3).2
  have h04 : (n0 : TarskiSet.{u}) ≠ n4 := (lt_trans_nat n0_isNat n3_isNat n4_isNat (lt_trans_nat n0_isNat n2_isNat n3_isNat (lt_trans_nat n0_isNat n1_isNat n2_isNat n0_lt_n1 n1_lt_n2) n2_lt_n3) n3_lt_n4).2
  have h05 : (n0 : TarskiSet.{u}) ≠ n5 := (lt_trans_nat n0_isNat n4_isNat n5_isNat (lt_trans_nat n0_isNat n3_isNat n4_isNat (lt_trans_nat n0_isNat n2_isNat n3_isNat (lt_trans_nat n0_isNat n1_isNat n2_isNat n0_lt_n1 n1_lt_n2) n2_lt_n3) n3_lt_n4) n4_lt_n5).2
  have h06 : (n0 : TarskiSet.{u}) ≠ n6 := (lt_trans_nat n0_isNat n5_isNat n6_isNat (lt_trans_nat n0_isNat n4_isNat n5_isNat (lt_trans_nat n0_isNat n3_isNat n4_isNat (lt_trans_nat n0_isNat n2_isNat n3_isNat (lt_trans_nat n0_isNat n1_isNat n2_isNat n0_lt_n1 n1_lt_n2) n2_lt_n3) n3_lt_n4) n4_lt_n5) n5_lt_n6).2
  have h07 : (n0 : TarskiSet.{u}) ≠ n7 := (lt_trans_nat n0_isNat n6_isNat n7_isNat (lt_trans_nat n0_isNat n5_isNat n6_isNat (lt_trans_nat n0_isNat n4_isNat n5_isNat (lt_trans_nat n0_isNat n3_isNat n4_isNat (lt_trans_nat n0_isNat n2_isNat n3_isNat (lt_trans_nat n0_isNat n1_isNat n2_isNat n0_lt_n1 n1_lt_n2) n2_lt_n3) n3_lt_n4) n4_lt_n5) n5_lt_n6) n6_lt_n7).2
  have h08 : (n0 : TarskiSet.{u}) ≠ n8 := (lt_trans_nat n0_isNat n7_isNat n8_isNat (lt_trans_nat n0_isNat n6_isNat n7_isNat (lt_trans_nat n0_isNat n5_isNat n6_isNat (lt_trans_nat n0_isNat n4_isNat n5_isNat (lt_trans_nat n0_isNat n3_isNat n4_isNat (lt_trans_nat n0_isNat n2_isNat n3_isNat (lt_trans_nat n0_isNat n1_isNat n2_isNat n0_lt_n1 n1_lt_n2) n2_lt_n3) n3_lt_n4) n4_lt_n5) n5_lt_n6) n6_lt_n7) n7_lt_n8).2
  have h09 : (n0 : TarskiSet.{u}) ≠ n9 := (lt_trans_nat n0_isNat n8_isNat n9_isNat (lt_trans_nat n0_isNat n7_isNat n8_isNat (lt_trans_nat n0_isNat n6_isNat n7_isNat (lt_trans_nat n0_isNat n5_isNat n6_isNat (lt_trans_nat n0_isNat n4_isNat n5_isNat (lt_trans_nat n0_isNat n3_isNat n4_isNat (lt_trans_nat n0_isNat n2_isNat n3_isNat (lt_trans_nat n0_isNat n1_isNat n2_isNat n0_lt_n1 n1_lt_n2) n2_lt_n3) n3_lt_n4) n4_lt_n5) n5_lt_n6) n6_lt_n7) n7_lt_n8) n8_lt_n9).2
  exact ⟨fun _ => hF, fun h => False.elim (h01 h), fun h => False.elim (h02 h),
    fun h => False.elim (h03 h), fun h => False.elim (h04 h), fun h => False.elim (h05 h),
    fun h => False.elim (h06 h), fun h => False.elim (h07 h), fun h => False.elim (h08 h),
    fun h => False.elim (h09 h)⟩

-- Pairwise inequality helper for numerals 0..9 via rank function
private noncomputable def numRank (i : Nat) : TarskiSet.{u} :=
  match i with
  | 0 => n0 | 1 => n1 | 2 => n2 | 3 => n3 | 4 => n4
  | 5 => n5 | 6 => n6 | 7 => n7 | 8 => n8 | _ => n9

private theorem numRank_isNat (i : Nat) : ORDINAL1.isNatural (numRank.{u} i) := by
  match i with
  | 0 => exact n0_isNat | 1 => exact n1_isNat | 2 => exact n2_isNat
  | 3 => exact n3_isNat | 4 => exact n4_isNat | 5 => exact n5_isNat
  | 6 => exact n6_isNat | 7 => exact n7_isNat | 8 => exact n8_isNat
  | _ + 9 => exact n9_isNat

private theorem numRank_step (i : Nat) (hi : i < 9) :
    numRank.{u} i <ᵉ numRank.{u} (i + 1) := by
  match i with
  | 0 => exact n0_lt_n1 | 1 => exact n1_lt_n2 | 2 => exact n2_lt_n3
  | 3 => exact n3_lt_n4 | 4 => exact n4_lt_n5 | 5 => exact n5_lt_n6
  | 6 => exact n6_lt_n7 | 7 => exact n7_lt_n8 | 8 => exact n8_lt_n9

private theorem numRank_lt {i j : Nat} (hij : i < j) (hj : j ≤ 9) :
    numRank.{u} i <ᵉ numRank.{u} j := by
  induction j with
  | zero => cases hij
  | succ k ih =>
    by_cases h : i = k
    · subst h; exact numRank_step i (Nat.lt_of_succ_le hj)
    · have hik : i < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hij) h
      exact lt_trans_nat (numRank_isNat i) (numRank_isNat k) (numRank_isNat (k + 1))
        (ih hik (Nat.le_of_succ_le hj)) (numRank_step k (Nat.lt_of_succ_le hj))

private theorem numRank_ne {i j : Nat} (hi : i ≤ 9) (hj : j ≤ 9) (hne : i ≠ j) :
    numRank.{u} i ≠ numRank.{u} j := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact (numRank_lt h hj).2
  · exact (numRank_lt h hi).2.symm

-- Helper: append one step `[a, k]` to a proof `f`
private theorem append_step_proof {Al X f a k : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) f)
    (hpf : isProofWrt Al X f)
    (ha : a ∈ CQC_LANG.CQCWFF Al) (hk : k ∈ ProofStepKinds)
    (hlast : isCorrectStepWrt Al (f ^ᶠ FINSEQ_1.singletonSeq (TARSKI.pair a k))
      (FINSEQ_1.len f +ᶜ n1) X) :
    ∃ h, FINSEQ_1.isFinSequenceOf (ProofStepDom Al) h ∧
      isProofWrt Al X h ∧ Effect h = a := by
  let g := FINSEQ_1.singletonSeq (TARSKI.pair a k)
  have hg : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) g :=
    singletonSeq_isFinSequenceOf ((ZFMISC_1.def2 _ _ _).mpr ⟨a, k, ha, hk, rfl⟩)
  let h := f ^ᶠ g
  have hh : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) h := concat_isFinSequenceOf hf hg
  have hlen : FINSEQ_1.len h = FINSEQ_1.len f +ᶜ n1 := by
    rw [FINSEQ_1.th22 hf.1 hg.1, FINSEQ_1.len_singletonSeq]
  have hpr : isProofWrt Al X h := by
    refine ⟨FINSEQ_1.concat_nonempty_left hf.1 hg.1 hpf.1, ?_⟩
    intro n hn h1 hle
    rw [hlen] at hle
    rcases NAT_1.th8 hn (FINSEQ_1.len_isNatural hf.1) hle with hnf | rfl
    · exact (th27 hf hg hn h1 hnf).mp (hpf.2 n hn h1 hnf)
    · exact hlast
  have heff : Effect h = a := by
    unfold Effect
    rw [hlen, FINSEQ_1.th65 hf.1 hg.1 n1_isNat (le_refl_nat n1_isNat)
      (by rw [FINSEQ_1.len_singletonSeq]; exact le_refl_nat n1_isNat),
      apply_singletonSeq_one, XTUPLE_0.fst_pair]
  exact ⟨h, hh, hpr, heff⟩

/-- `CQC_THE1:34` (`Th34`) — The set of provable formulas from `X` is a theory. -/
theorem th34 {Al X Y : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hY : Y = Provable Al X) :
    isBeingATheory Al Y := by
  subst hY
  have neq : ∀ (i j : Nat), i ≤ 9 → j ≤ 9 → i ≠ j → numRank.{u} i = numRank.{u} j → False :=
    fun i j hi hj hne h => numRank_ne hi hj hne h
  refine ⟨?_, ?_⟩
  · -- VERUM (step 1)
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨CQC_LANG.th6 hAl, mk_single_proof (CQC_LANG.th6 hAl) th21.2.1 ?_⟩
    unfold isCorrectStepWrt
    rw [apply_singletonSeq_one, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact ⟨fun h => False.elim (neq 1 0 (by decide) (by decide) (by decide) h),
      fun _ => rfl,
      fun h => False.elim (neq 1 2 (by decide) (by decide) (by decide) h),
      fun h => False.elim (neq 1 3 (by decide) (by decide) (by decide) h),
      fun h => False.elim (neq 1 4 (by decide) (by decide) (by decide) h),
      fun h => False.elim (neq 1 5 (by decide) (by decide) (by decide) h),
      fun h => False.elim (neq 1 6 (by decide) (by decide) (by decide) h),
      fun h => False.elim (neq 1 7 (by decide) (by decide) (by decide) h),
      fun h => False.elim (neq 1 8 (by decide) (by decide) (by decide) h),
      fun h => False.elim (neq 1 9 (by decide) (by decide) (by decide) h)⟩
  · intro p q r s x y hp hq hr hs hx hy
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- step 2
      have ha := imp_cqc hAl (imp_cqc hAl (neg_cqc hAl hp) hp) hp
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨ha, mk_single_proof ha th21.2.2.1 ?_⟩
      unfold isCorrectStepWrt
      rw [apply_singletonSeq_one, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact ⟨fun h => False.elim (neq 2 0 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 2 1 (by decide) (by decide) (by decide) h),
        fun _ => ⟨p, hp, rfl⟩,
        fun h => False.elim (neq 2 3 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 2 4 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 2 5 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 2 6 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 2 7 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 2 8 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 2 9 (by decide) (by decide) (by decide) h)⟩
    · -- step 3
      have ha := imp_cqc hAl hp (imp_cqc hAl (neg_cqc hAl hp) hq)
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨ha, mk_single_proof ha th21.2.2.2.1 ?_⟩
      unfold isCorrectStepWrt
      rw [apply_singletonSeq_one, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact ⟨fun h => False.elim (neq 3 0 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 3 1 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 3 2 (by decide) (by decide) (by decide) h),
        fun _ => ⟨p, q, hp, hq, rfl⟩,
        fun h => False.elim (neq 3 4 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 3 5 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 3 6 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 3 7 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 3 8 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 3 9 (by decide) (by decide) (by decide) h)⟩
    · -- step 4
      have ha := imp_cqc hAl (imp_cqc hAl hp hq)
        (imp_cqc hAl (neg_cqc hAl (conj_cqc hAl hq hr))
          (neg_cqc hAl (conj_cqc hAl hp hr)))
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨ha, mk_single_proof ha th21.2.2.2.2.1 ?_⟩
      unfold isCorrectStepWrt
      rw [apply_singletonSeq_one, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact ⟨fun h => False.elim (neq 4 0 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 4 1 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 4 2 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 4 3 (by decide) (by decide) (by decide) h),
        fun _ => ⟨p, q, r, hp, hq, hr, rfl⟩,
        fun h => False.elim (neq 4 5 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 4 6 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 4 7 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 4 8 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 4 9 (by decide) (by decide) (by decide) h)⟩
    · -- step 5
      have ha := imp_cqc hAl (conj_cqc hAl hp hq) (conj_cqc hAl hq hp)
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨ha, mk_single_proof ha th21.2.2.2.2.2.1 ?_⟩
      unfold isCorrectStepWrt
      rw [apply_singletonSeq_one, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact ⟨fun h => False.elim (neq 5 0 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 5 1 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 5 2 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 5 3 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 5 4 (by decide) (by decide) (by decide) h),
        fun _ => ⟨p, q, hp, hq, rfl⟩,
        fun h => False.elim (neq 5 6 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 5 7 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 5 8 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 5 9 (by decide) (by decide) (by decide) h)⟩
    · -- step 7 (modus ponens)
      intro hpPr himpPr
      obtain ⟨f, hf, hpf, heff_f⟩ := ((AXIOMS.sep_iff _ _ _).mp hpPr).2
      obtain ⟨g, hg, hpg, heff_g⟩ := ((AXIOMS.sep_iff _ _ _).mp himpPr).2
      let fg := f ^ᶠ g
      have hfg : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) fg := concat_isFinSequenceOf hf hg
      have hpfg : isProofWrt Al X fg := th29 hf hg hpf hpg
      have hlf := FINSEQ_1.len_isNatural hf.1
      have hlg := FINSEQ_1.len_isNatural hg.1
      have hlfg := FINSEQ_1.len_isNatural hfg.1
      have h1f : n1 ≤ᵉ FINSEQ_1.len f := th25 hf hpf
      have h1g : n1 ≤ᵉ FINSEQ_1.len g := th25 hg hpg
      have hlen_fg : FINSEQ_1.len fg = FINSEQ_1.len f +ᶜ FINSEQ_1.len g := FINSEQ_1.th22 hf.1 hg.1
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨hq, append_step_proof hfg hpfg hq th21.2.2.2.2.2.2.2.1 ?_⟩
      let s1 := FINSEQ_1.singletonSeq (TARSKI.pair q n7)
      have hs1 : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) s1 :=
        singletonSeq_isFinSequenceOf ((ZFMISC_1.def2 _ _ _).mpr ⟨q, n7, hq, th21.2.2.2.2.2.2.2.1, rfl⟩)
      have happ_last : FUNCT_1.apply (fg ^ᶠ s1) (FINSEQ_1.len fg +ᶜ n1) = TARSKI.pair q n7 := by
        rw [FINSEQ_1.th65 hfg.1 hs1.1 n1_isNat (le_refl_nat n1_isNat)
          (by rw [FINSEQ_1.len_singletonSeq]; exact le_refl_nat n1_isNat),
          apply_singletonSeq_one]
      unfold isCorrectStepWrt
      rw [happ_last, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      refine ⟨fun h => False.elim (neq 7 0 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 7 1 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 7 2 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 7 3 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 7 4 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 7 5 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 7 6 (by decide) (by decide) (by decide) h),
        ?_,
        fun h => False.elim (neq 7 8 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 7 9 (by decide) (by decide) (by decide) h)⟩
      intro _
      have hf_lt_fg : FINSEQ_1.len f <ᵉ FINSEQ_1.len fg := by
        rw [hlen_fg]
        have h0g : n0 <ᵉ FINSEQ_1.len g := ⟨NAT_1.th2 hlg,
          fun heq => n0_lt_n1.2 (le_antisymm_nat n0_isNat n1_isNat n0_lt_n1.1 (heq ▸ h1g))⟩
        have := XREAL_1.th8 (nat_isReal n0_isNat) (nat_isReal hlg)
          (nat_isReal hlf) (nat_isReal hlf) h0g (le_refl_nat hlf)
        rw [zero_add_nat hlf, XCMPLX_0.add_comm (nat_isComplex hlg) (nat_isComplex hlf)] at this
        exact this
      have h1fg : n1 ≤ᵉ FINSEQ_1.len fg :=
        le_trans_nat n1_isNat hlf hlfg h1f hf_lt_fg.1
      refine ⟨FINSEQ_1.len fg, FINSEQ_1.len f, p, q, hlfg, hlf, hp, hq,
        h1fg, nat_lt_succ hlfg, h1f, hf_lt_fg, ?_, rfl, ?_⟩
      · rw [FINSEQ_1.th64 hfg.1 hs1.1 hlf h1f hf_lt_fg.1,
            FINSEQ_1.th64 hf.1 hg.1 hlf h1f (le_refl_nat (FINSEQ_1.len_isNatural hf.1))]
        exact heff_f.symm
      · rw [FINSEQ_1.th64 hfg.1 hs1.1 hlfg h1fg (le_refl_nat hlfg),
            hlen_fg, FINSEQ_1.th65 hf.1 hg.1 hlg h1g (le_refl_nat hlg)]
        exact heff_g
    · -- step 6
      have ha := imp_cqc hAl (univ_cqc hAl hx hp) hp
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨ha, mk_single_proof ha th21.2.2.2.2.2.2.1 ?_⟩
      unfold isCorrectStepWrt
      rw [apply_singletonSeq_one, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact ⟨fun h => False.elim (neq 6 0 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 6 1 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 6 2 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 6 3 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 6 4 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 6 5 (by decide) (by decide) (by decide) h),
        fun _ => ⟨p, x, hp, hx, rfl⟩,
        fun h => False.elim (neq 6 7 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 6 8 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 6 9 (by decide) (by decide) (by decide) h)⟩
    · -- step 8 (universal generalization)
      intro himpPr hnb
      obtain ⟨f, hf, hpf, heff_f⟩ := ((AXIOMS.sep_iff _ _ _).mp himpPr).2
      have ha := imp_cqc hAl hp (univ_cqc hAl hx hq)
      have hlf := FINSEQ_1.len_isNatural hf.1
      have h1f := th25 hf hpf
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨ha, append_step_proof hf hpf ha th21.2.2.2.2.2.2.2.2.1 ?_⟩
      let s1 := FINSEQ_1.singletonSeq (TARSKI.pair (imp p (univ x q)) n8)
      have hs1 : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) s1 :=
        singletonSeq_isFinSequenceOf ((ZFMISC_1.def2 _ _ _).mpr ⟨imp p (univ x q), n8, ha, th21.2.2.2.2.2.2.2.2.1, rfl⟩)
      have happ_last : FUNCT_1.apply (f ^ᶠ s1) (FINSEQ_1.len f +ᶜ n1) = TARSKI.pair (imp p (univ x q)) n8 := by
        rw [FINSEQ_1.th65 hf.1 hs1.1 n1_isNat (le_refl_nat n1_isNat)
          (by rw [FINSEQ_1.len_singletonSeq]; exact le_refl_nat n1_isNat),
          apply_singletonSeq_one]
      unfold isCorrectStepWrt
      rw [happ_last, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      refine ⟨fun h => False.elim (neq 8 0 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 8 1 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 8 2 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 8 3 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 8 4 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 8 5 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 8 6 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 8 7 (by decide) (by decide) (by decide) h),
        ?_,
        fun h => False.elim (neq 8 9 (by decide) (by decide) (by decide) h)⟩
      intro _
      refine ⟨FINSEQ_1.len f, p, q, x, hlf, hp, hq, hx, h1f, nat_lt_succ hlf, ?_, hnb, rfl⟩
      rw [FINSEQ_1.th64 hf.1 hs1.1 hlf h1f (le_refl_nat (FINSEQ_1.len_isNatural hf.1))]
      exact heff_f
    · -- step 9 (variable renaming)
      intro hsx hsy hnb hsxPr
      obtain ⟨f, hf, hpf, heff_f⟩ := ((AXIOMS.sep_iff _ _ _).mp hsxPr).2
      have hlf := FINSEQ_1.len_isNatural hf.1
      have h1f := th25 hf hpf
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨hsy, append_step_proof hf hpf hsy th21.2.2.2.2.2.2.2.2.2 ?_⟩
      let s1 := FINSEQ_1.singletonSeq (TARSKI.pair (CQC_LANG.subst0 Al s y) n9)
      have hs1 : FINSEQ_1.isFinSequenceOf (ProofStepDom Al) s1 :=
        singletonSeq_isFinSequenceOf ((ZFMISC_1.def2 _ _ _).mpr ⟨_, n9, hsy, th21.2.2.2.2.2.2.2.2.2, rfl⟩)
      have happ_last : FUNCT_1.apply (f ^ᶠ s1) (FINSEQ_1.len f +ᶜ n1) =
          TARSKI.pair (CQC_LANG.subst0 Al s y) n9 := by
        rw [FINSEQ_1.th65 hf.1 hs1.1 n1_isNat (le_refl_nat n1_isNat)
          (by rw [FINSEQ_1.len_singletonSeq]; exact le_refl_nat n1_isNat),
          apply_singletonSeq_one]
      unfold isCorrectStepWrt
      rw [happ_last, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      refine ⟨fun h => False.elim (neq 9 0 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 9 1 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 9 2 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 9 3 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 9 4 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 9 5 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 9 6 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 9 7 (by decide) (by decide) (by decide) h),
        fun h => False.elim (neq 9 8 (by decide) (by decide) (by decide) h),
        ?_⟩
      intro _
      refine ⟨FINSEQ_1.len f, x, y, s, hlf, hx, hy, hs, h1f, nat_lt_succ hlf,
        hsx, hsy, hnb, ?_, rfl⟩
      rw [FINSEQ_1.th64 hf.1 hs1.1 hlf h1f (le_refl_nat (FINSEQ_1.len_isNatural hf.1))]
      exact heff_f.symm

/-- `CQC_THE1:35` (`Th35`) — `{p : ∃ f, f is_a_proof_wrt X ∧ Effect(f) = p} = Cn(X)`. -/
theorem th35 {Al X : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hX : X ⊆ CQC_LANG.CQCWFF Al) :
    Provable Al X = Cn Al X := by
  apply TARSKI.th1; intro p; constructor
  · intro hp
    obtain ⟨_, f, hf, hpr, heff⟩ := (AXIOMS.sep_iff _ _ _).mp hp
    rw [← heff]
    exact th32 hAl hX hf hpr
  · exact fun hp => th16 (fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).1) (th34 hAl rfl) (th33 hX) p hp

/-- `CQC_THE1:36` (`Th36`) — Completeness of finite proofs: `p ∈ Cn(X) ↔ ∃ f, ...`. -/
theorem th36 {Al X p : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hX : X ⊆ CQC_LANG.CQCWFF Al) (hp : p ∈ CQC_LANG.CQCWFF Al) :
    p ∈ Cn Al X ↔
      ∃ f, FINSEQ_1.isFinSequenceOf (ProofStepDom Al) f ∧
        isProofWrt Al X f ∧ Effect f = p := by
  rw [← th35 hAl hX, Provable, AXIOMS.sep_iff]
  exact ⟨And.right, fun h => ⟨hp, h⟩⟩

/-- `CQC_THE1:37` (`Th37`) — Compactness of `Cn`. -/
theorem th37 {Al X p : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hX : X ⊆ CQC_LANG.CQCWFF Al) (hp : p ∈ CQC_LANG.CQCWFF Al)
    (h : p ∈ Cn Al X) :
    ∃ Y, Y ⊆ X ∧ FINSET_1.isFinite Y ∧ p ∈ Cn Al Y := by
  obtain ⟨f, hf, hpr, heff⟩ := (th36 hAl hX hp).mp h
  have hdom_sub : RELAT_1.dom f ⊆ natLeSet (FINSEQ_1.len f) := by
    intro k hk
    rw [← FINSEQ_1.def3 hf.1] at hk
    have hk_nat := mem_omega_isNatural ((FINSEQ_1.def1 _ _).mp hk).1
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨nat_mem_omega hk_nat, ((FINSEQ_1.th1 hk_nat).mp hk).2⟩
  have hdom_fin : FINSET_1.isFinite (RELAT_1.dom f) :=
    FINSET_1.subset_isFinite hdom_sub (th2 (FINSEQ_1.len_isNatural hf.1))
  have hrng_fin : FINSET_1.isFinite (RELAT_1.rng f) :=
    FINSET_1.th8 hf.1.1 hdom_fin
  obtain ⟨A, hAfin, hACQC, hrng_sub⟩ := th4 hrng_fin th22 hf.2
  let Y := X ∩ A
  have hYX : Y ⊆ X := fun _ hz => ((XBOOLE_0.def4 _ _ _).mp hz).1
  have hYfin : FINSET_1.isFinite Y := FINSET_1.subset_isFinite (fun _ hz => ((XBOOLE_0.def4 _ _ _).mp hz).2) hAfin
  have hprY : isProofWrt Al Y f := by
    refine ⟨hpr.1, fun n hn h1 h2 => ?_⟩
    have hst := hpr.2 n hn h1 h2
    refine ⟨fun hk => ?_, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1,
      hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.1,
      hst.2.2.2.2.2.2.2.2.2⟩
    have hmemX : XTUPLE_0.fst (FUNCT_1.apply f n) ∈ X := hst.1 hk
    have hdom : n ∈ RELAT_1.dom f := by
      rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hn).mpr ⟨h1, h2⟩
    have hmem_rng : FUNCT_1.apply f n ∈ RELAT_1.rng f := FUNCT_1.th3 hf.1.1.2 hdom
    obtain ⟨u, v, hu, _hv, heq⟩ := (ZFMISC_1.def2 _ _ _).mp (hrng_sub _ hmem_rng)
    have hmemA : XTUPLE_0.fst (FUNCT_1.apply f n) ∈ A := by
      rw [heq, XTUPLE_0.fst_pair]; exact hu
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨hmemX, hmemA⟩
  exact ⟨Y, hYX, hYfin, (th36 hAl (XBOOLE_1.th1 hYX hX) hp).mpr ⟨f, hf, hprY, heff⟩⟩

-- ============================================================
-- Tautologies TAUT(Al) (Def7, Th38 - Th49)
-- ============================================================

/-- `CQC_THE1:def 7` — `TAUT(Al) = Cn(∅)`. -/
noncomputable def TAUT (Al : TarskiSet.{u}) : TarskiSet.{u} := Cn Al ∅

theorem TAUT_subset (Al : TarskiSet.{u}) : TAUT Al ⊆ CQC_LANG.CQCWFF Al :=
  Cn_subset Al ∅

/-- `CQC_THE1:38` (`Th38`) — `T is being_a_theory → TAUT(Al) ⊆ T`. -/
theorem th38 {Al T : TarskiSet.{u}}
    (hTsub : T ⊆ CQC_LANG.CQCWFF Al) (hT : isBeingATheory Al T) :
    TAUT Al ⊆ T :=
  th16 hTsub hT XBOOLE_1.th2

/-- `CQC_THE1:39` (`Th39`) — `TAUT(Al) ⊆ Cn(X)`. -/
theorem th39 {Al X : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al) :
    TAUT Al ⊆ Cn Al X :=
  th38 (Cn_subset Al X) (th15 hAl)

/-- `CQC_THE1:40` (`Th40`) — `TAUT(Al)` is a theory. -/
theorem th40 {Al : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al) :
    isBeingATheory Al (TAUT Al) :=
  th15 hAl

/-- `CQC_THE1:41` (`Th41`) — `VERUM(Al) ∈ TAUT(Al)`. -/
theorem th41 {Al : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al) :
    QC_LANG1.VERUM Al ∈ TAUT Al := th6 hAl

/-- `CQC_THE1:42` (`Th42`) -/
theorem th42 {Al p : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) :
    imp (imp (neg p) p) p ∈ TAUT Al := th7 hAl hp

/-- `CQC_THE1:43` (`Th43`) -/
theorem th43 {Al p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al) :
    imp p (imp (neg p) q) ∈ TAUT Al := th8 hAl hp hq

/-- `CQC_THE1:44` (`Th44`) -/
theorem th44 {Al p q r : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al) (hr : r ∈ CQC_LANG.CQCWFF Al) :
    imp (imp p q) (imp (neg (conj q r)) (neg (conj p r))) ∈ TAUT Al := th9 hAl hp hq hr

/-- `CQC_THE1:45` (`Th45`) -/
theorem th45 {Al p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al) :
    imp (conj p q) (conj q p) ∈ TAUT Al := th10 hAl hp hq

/-- `CQC_THE1:46` (`Th46`) -/
theorem th46 {Al p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al)
    (h1 : p ∈ TAUT Al) (h2 : imp p q ∈ TAUT Al) :
    q ∈ TAUT Al := th11 hAl hp hq h1 h2

/-- `CQC_THE1:47` (`Th47`) -/
theorem th47 {Al p x : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hx : x ∈ QC_LANG1.boundQCVariables Al) :
    imp (univ x p) p ∈ TAUT Al := th12 hAl hp hx

/-- `CQC_THE1:48` (`Th48`) -/
theorem th48 {Al p q x : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al)
    (hx : x ∈ QC_LANG1.boundQCVariables Al)
    (h1 : imp p q ∈ TAUT Al) (h2 : x ∉ QC_LANG1.stillNotBoundIn Al p) :
    imp p (univ x q) ∈ TAUT Al := th13 hAl hp hq hx h1 h2

/-- `CQC_THE1:49` (`Th49`) -/
theorem th49 {Al s x y : TarskiSet.{u}}
    (hs : s ∈ QC_LANG1.QCWFF Al)
    (hx : x ∈ QC_LANG1.boundQCVariables Al) (hy : y ∈ QC_LANG1.boundQCVariables Al)
    (hsx : CQC_LANG.subst0 Al s x ∈ CQC_LANG.CQCWFF Al)
    (hsy : CQC_LANG.subst0 Al s y ∈ CQC_LANG.CQCWFF Al)
    (hnb : x ∉ QC_LANG1.stillNotBoundIn Al s)
    (h1 : CQC_LANG.subst0 Al s x ∈ TAUT Al) :
    CQC_LANG.subst0 Al s y ∈ TAUT Al := th14 hs hx hy hsx hsy hnb h1

-- ============================================================
-- Consequence relation `X |- s` and validity (Def8 - Def9, Th50 - Th68)
-- ============================================================

/-- `CQC_THE1:def 8` — `X |- s` means `s ∈ Cn(X)`. -/
def entails (Al X s : TarskiSet.{u}) : Prop := s ∈ Cn Al X

/-- `CQC_THE1:50` (`Th50`) -/
theorem th50 {Al X : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al) :
    entails Al X (QC_LANG1.VERUM Al) := th6 hAl

/-- `CQC_THE1:51` (`Th51`) -/
theorem th51 {Al X p : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) :
    entails Al X (imp (imp (neg p) p) p) := th7 hAl hp

/-- `CQC_THE1:52` (`Th52`) -/
theorem th52 {Al X p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al) :
    entails Al X (imp p (imp (neg p) q)) := th8 hAl hp hq

/-- `CQC_THE1:53` (`Th53`) -/
theorem th53 {Al X p q r : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al) (hr : r ∈ CQC_LANG.CQCWFF Al) :
    entails Al X (imp (imp p q) (imp (neg (conj q r)) (neg (conj p r)))) := th9 hAl hp hq hr

/-- `CQC_THE1:54` (`Th54`) -/
theorem th54 {Al X p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al) :
    entails Al X (imp (conj p q) (conj q p)) := th10 hAl hp hq

/-- `CQC_THE1:55` (`Th55`) -/
theorem th55 {Al X p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al)
    (h1 : entails Al X p) (h2 : entails Al X (imp p q)) :
    entails Al X q := th11 hAl hp hq h1 h2

/-- `CQC_THE1:56` (`Th56`) -/
theorem th56 {Al X p x : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hx : x ∈ QC_LANG1.boundQCVariables Al) :
    entails Al X (imp (univ x p) p) := th12 hAl hp hx

/-- `CQC_THE1:57` (`Th57`) -/
theorem th57 {Al X p q x : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al)
    (hx : x ∈ QC_LANG1.boundQCVariables Al)
    (h1 : entails Al X (imp p q)) (h2 : x ∉ QC_LANG1.stillNotBoundIn Al p) :
    entails Al X (imp p (univ x q)) := th13 hAl hp hq hx h1 h2

/-- `CQC_THE1:58` (`Th58`) -/
theorem th58 {Al X s x y : TarskiSet.{u}}
    (hs : s ∈ QC_LANG1.QCWFF Al)
    (hx : x ∈ QC_LANG1.boundQCVariables Al) (hy : y ∈ QC_LANG1.boundQCVariables Al)
    (hsy : CQC_LANG.subst0 Al s y ∈ CQC_LANG.CQCWFF Al)
    (hnb : x ∉ QC_LANG1.stillNotBoundIn Al s)
    (h1 : entails Al X (CQC_LANG.subst0 Al s x)) :
    entails Al X (CQC_LANG.subst0 Al s y) :=
  th14 hs hx hy (Cn_subset Al X _ h1) hsy hnb h1

/-- `CQC_THE1:def 9` — `s is valid` means `∅ |- s` (equivalently `s ∈ TAUT(Al)`). -/
def isValid (Al s : TarskiSet.{u}) : Prop := entails Al ∅ s

theorem isValid_iff_mem_TAUT (Al s : TarskiSet.{u}) :
    isValid Al s ↔ s ∈ TAUT Al := Iff.rfl

/-- `CQC_THE1:59` (`Th59`) — `p is valid → X |- p`. -/
theorem th59 {Al X p : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : isValid Al p) :
    entails Al X p :=
  th39 hAl p hp

/-- `CQC_THE1:60` (`Th60`) -/
theorem th60 {Al : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al) :
    isValid Al (QC_LANG1.VERUM Al) := th41 hAl

/-- `CQC_THE1:61` (`Th61`) -/
theorem th61 {Al p : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) :
    isValid Al (imp (imp (neg p) p) p) := th42 hAl hp

/-- `CQC_THE1:62` (`Th62`) -/
theorem th62 {Al p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al) :
    isValid Al (imp p (imp (neg p) q)) := th43 hAl hp hq

/-- `CQC_THE1:63` (`Th63`) -/
theorem th63 {Al p q r : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al) (hr : r ∈ CQC_LANG.CQCWFF Al) :
    isValid Al (imp (imp p q) (imp (neg (conj q r)) (neg (conj p r)))) := th44 hAl hp hq hr

/-- `CQC_THE1:64` (`Th64`) -/
theorem th64 {Al p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al) :
    isValid Al (imp (conj p q) (conj q p)) := th45 hAl hp hq

/-- `CQC_THE1:65` (`Th65`) -/
theorem th65 {Al p q : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al)
    (h1 : isValid Al p) (h2 : isValid Al (imp p q)) :
    isValid Al q := th46 hAl hp hq h1 h2

/-- `CQC_THE1:66` (`Th66`) -/
theorem th66 {Al p x : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hx : x ∈ QC_LANG1.boundQCVariables Al) :
    isValid Al (imp (univ x p) p) := th47 hAl hp hx

/-- `CQC_THE1:67` (`Th67`) -/
theorem th67 {Al p q x : TarskiSet.{u}} (hAl : QC_LANG1.isQCAlphabet Al)
    (hp : p ∈ CQC_LANG.CQCWFF Al) (hq : q ∈ CQC_LANG.CQCWFF Al)
    (hx : x ∈ QC_LANG1.boundQCVariables Al)
    (h1 : isValid Al (imp p q)) (h2 : x ∉ QC_LANG1.stillNotBoundIn Al p) :
    isValid Al (imp p (univ x q)) := th48 hAl hp hq hx h1 h2

/-- `CQC_THE1:68` (`Th68`) -/
theorem th68 {Al s x y : TarskiSet.{u}}
    (hs : s ∈ QC_LANG1.QCWFF Al)
    (hx : x ∈ QC_LANG1.boundQCVariables Al) (hy : y ∈ QC_LANG1.boundQCVariables Al)
    (hsy : CQC_LANG.subst0 Al s y ∈ CQC_LANG.CQCWFF Al)
    (hnb : x ∉ QC_LANG1.stillNotBoundIn Al s)
    (h1 : isValid Al (CQC_LANG.subst0 Al s x)) :
    isValid Al (CQC_LANG.subst0 Al s y) := th58 hs hx hy hsy hnb h1

end CQC_THE1
