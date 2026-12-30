module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_3
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XXREAL_0
public import MizarCCL.NAT_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.TREES_1
public import MizarCCL.TREES_2

/-!
# MML Article `TREES_A` (index 116)

Translation of MML article `TREES_A` ("Replacing of Subtrees in a Tree of Trees",
by Grzegorz Bancerek).

Contents:
- Definitions `Def1`–`Def3`: `tree(T, P, T1)` for trees (`tree`), for decorated trees
  (`decTree`), and for `D`-valued decorated trees (`decTreeOf`);
- Registration: existence of a non-empty `AntiChain_of_Prefixes of T`;
- Redefinition: `{t}` is an `AntiChain_of_Prefixes of T`;
- Theorems `th1`–`th16` (0 canceled).
-/

@[expose] public section

namespace TREES_A

open TARSKI (pair upair)

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

-- ============================================================================
-- Local helpers
-- ============================================================================

private theorem concat_isFinSeqOf_nat {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequenceOf ORDINAL1.omega p) (hq : FINSEQ_1.isFinSequenceOf ORDINAL1.omega q) :
    FINSEQ_1.isFinSequenceOf ORDINAL1.omega (FINSEQ_1.concat p q) :=
  ⟨FINSEQ_1.concat_isFinSequence hp.1 hq.1,
   by rw [FINSEQ_1.th31 hp.1 hq.1]; exact XBOOLE_1.th8 hp.2 hq.2⟩

private theorem concat_mem_finSeqs_nat {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequenceOf ORDINAL1.omega p) (hq : FINSEQ_1.isFinSequenceOf ORDINAL1.omega q) :
    FINSEQ_1.concat p q ∈ FINSEQ_1.finSeqs ORDINAL1.omega :=
  (FINSEQ_1.def11 ORDINAL1.omega _).mpr (concat_isFinSeqOf_nat hp hq)

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (hX : X ≠ ∅) : ∃ x, x ∈ X :=
  Classical.byContradiction fun h => hX (TARSKI.extensionality fun x =>
    ⟨fun hx => (h ⟨x, hx⟩).elim, fun hx => ((XBOOLE_0.empty_iff x).mp hx).elim⟩)

private theorem ssubset_iff {A B : TarskiSet.{u}} : XBOOLE_0.ssubset A B ↔ A ⊆ B ∧ A ≠ B :=
  XBOOLE_0.def8 A B

private theorem prefix_of_concat {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) :
    p ⊆ FINSEQ_1.concat p q :=
  (TREES_1.th1 hp (FINSEQ_1.concat_isFinSequence hp hq)).mpr ⟨q, hq, rfl⟩

private theorem prefixes_comparable {p q r : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) (hr : FINSEQ_1.isFinSequence r)
    (hqp : q ⊆ p) (hrp : r ⊆ p) : XBOOLE_0.are_ccomparable q r := by
  by_cases h1 : q = p
  · exact Or.inr (h1 ▸ hrp)
  · by_cases h2 : r = p
    · exact Or.inl (h2 ▸ hqp)
    · exact TREES_1.th18 hp hq hr ((TREES_1.th12 hq).mpr ⟨hqp, h1⟩) ((TREES_1.th12 hr).mpr ⟨hrp, h2⟩)

private theorem len_singleton (x : TarskiSet.{u}) :
    FINSEQ_1.len (FINSEQ_1.singletonSeq x) = FUNCT_3.one :=
  ((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).1

private theorem concat_singleton_inj {p q x y : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (heq : FINSEQ_1.concat p (FINSEQ_1.singletonSeq x) = FINSEQ_1.concat q (FINSEQ_1.singletonSeq y)) :
    p = q ∧ x = y := by
  have hx := FINSEQ_1.singletonSeq_isFinSequence x
  have hy := FINSEQ_1.singletonSeq_isFinSequence y
  have hlen : FINSEQ_1.len p = FINSEQ_1.len q := by
    have h1 := congrArg FINSEQ_1.len heq
    rw [FINSEQ_1.th22 hp hx, FINSEQ_1.th22 hq hy, len_singleton, len_singleton] at h1
    have hpC := XCMPLX_0.real_isComplex ((XREAL_0.def1 _).mpr (NUMBERS.th19 _ ((ORDINAL1.def12 _).mp (FINSEQ_1.len_isNatural hp))))
    have hqC := XCMPLX_0.real_isComplex ((XREAL_0.def1 _).mpr (NUMBERS.th19 _ ((ORDINAL1.def12 _).mp (FINSEQ_1.len_isNatural hq))))
    have h1C := XCMPLX_0.real_isComplex ((XREAL_0.def1 _).mpr (NUMBERS.th19 _ ((ORDINAL1.def12 _).mp (FINSEQ_1.len_isNatural hx))))
    rw [len_singleton] at h1C
    exact XCMPLX_1.th2 hpC hqC h1C h1
  have hcmp := prefixes_comparable (FINSEQ_1.concat_isFinSequence hp hx) hp hq
    (prefix_of_concat hp hx) (heq ▸ prefix_of_concat hq hy)
  have hdom_eq : RELAT_1.dom p = RELAT_1.dom q := by
    rw [← FINSEQ_1.def3 hp, ← FINSEQ_1.def3 hq, hlen]
  have hpq : p = q := by
    rcases hcmp with hsub | hsub
    · refine FUNCT_1.th2 hp.1 hq.1 hdom_eq fun k hk => ?_
      have hkp : TARSKI.pair k (FUNCT_1.apply p k) ∈ q := hsub _ ((FUNCT_1.th1 hp.1.2).mpr ⟨hk, rfl⟩)
      exact ((FUNCT_1.th1 hq.1.2).mp hkp).2
    · refine FUNCT_1.th2 hp.1 hq.1 hdom_eq fun k hk => ?_
      have hkq : TARSKI.pair k (FUNCT_1.apply q k) ∈ p := hsub _ ((FUNCT_1.th1 hq.1.2).mpr ⟨hdom_eq ▸ hk, rfl⟩)
      exact ((FUNCT_1.th1 hp.1.2).mp hkq).2.symm
  subst hpq
  have hxy : FINSEQ_1.singletonSeq x = FINSEQ_1.singletonSeq y :=
    FINSEQ_1.th33 hx hy hp (Or.inr heq)
  have hrng := congrArg RELAT_1.rng hxy
  rw [((FINSEQ_1.th39 hx).mp rfl).2, ((FINSEQ_1.th39 hy).mp rfl).2] at hrng
  have hx_in : x ∈ TARSKI.singleton y := hrng ▸ (TARSKI.def1 x x).mpr rfl
  exact ⟨rfl, (TARSKI.def1 y x).mp hx_in⟩

-- ============================================================================
-- Theorem 1
-- ============================================================================

/-- `TREES_A:1` (`Th1`): If `p ^ q = s ^ r` for FinSequences, then `p, s` are `⊆`-comparable. -/
theorem th1 {p q r s : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hr : FINSEQ_1.isFinSequence r) (hs : FINSEQ_1.isFinSequence s)
    (heq : FINSEQ_1.concat p q = FINSEQ_1.concat s r) :
    XBOOLE_0.are_ccomparable p s := by
  have hp_sub : p ⊆ FINSEQ_1.concat p q := prefix_of_concat hp hq
  have hs_sub : s ⊆ FINSEQ_1.concat p q := heq ▸ prefix_of_concat hs hr
  exact prefixes_comparable (FINSEQ_1.concat_isFinSequence hp hq) hp hs hp_sub hs_sub

-- ============================================================================
-- Definition 1: tree(T, P, T1) for Trees
-- ============================================================================

/-- `TREES_A:def 1` (`Def1`): Replacing all subtrees rooted at an antichain `P` of `T` by `T1`. -/
noncomputable def tree (T P T1 : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (FINSEQ_1.finSeqs ORDINAL1.omega) (fun q =>
    (q ∈ T ∧ ∀ p, p ∈ P → ¬ XBOOLE_0.ssubset p q) ∨
    ∃ p r, p ∈ P ∧ r ∈ T1 ∧ q = FINSEQ_1.concat p r))

theorem def1 {T P T1 q : TarskiSet.{u}}
    (hT : TREES_1.isTree T) (hP : TREES_1.isAntiChainOfPrefixesOf T P) (hT1 : TREES_1.isTree T1) :
    q ∈ tree T P T1 ↔
      (q ∈ T ∧ ∀ p, p ∈ P → ¬ XBOOLE_0.ssubset p q) ∨
      ∃ p r, p ∈ P ∧ r ∈ T1 ∧ q = FINSEQ_1.concat p r := by
  have hspec := Classical.choose_spec
    (XBOOLE_0.sch_separation (FINSEQ_1.finSeqs ORDINAL1.omega) (fun q =>
      (q ∈ T ∧ ∀ p, p ∈ P → ¬ XBOOLE_0.ssubset p q) ∨
      ∃ p r, p ∈ P ∧ r ∈ T1 ∧ q = FINSEQ_1.concat p r)) q
  show q ∈ Classical.choose _ ↔ _
  rw [hspec]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨hqT, _⟩ | ⟨p, r, hpP, hrT1, rfl⟩
  · exact hT.1.1 q hqT
  · exact concat_mem_finSeqs_nat (TREES_1.th19 hT (hP.2 p hpP)) (TREES_1.th19 hT1 hrT1)

/-- Coherence of `Def1`: `tree(T, P, T1)` is a `Tree` when `P ≠ ∅`. -/
theorem tree_isTree {T P T1 : TarskiSet.{u}}
    (hT : TREES_1.isTree T) (hP : TREES_1.isAntiChainOfPrefixesOf T P) (hPne : P ≠ ∅)
    (hT1 : TREES_1.isTree T1) :
    TREES_1.isTree (tree T P T1) := by
  have hsub_fs : tree T P T1 ⊆ FINSEQ_1.finSeqs ORDINAL1.omega := fun q hq =>
    ((Classical.choose_spec
      (XBOOLE_0.sch_separation (FINSEQ_1.finSeqs ORDINAL1.omega) (fun q =>
        (q ∈ T ∧ ∀ p, p ∈ P → ¬ XBOOLE_0.ssubset p q) ∨
        ∃ p r, p ∈ P ∧ r ∈ T1 ∧ q = FINSEQ_1.concat p r)) q).mp hq).1
  have hne : tree T P T1 ≠ ∅ := by
    obtain ⟨p0, hp0⟩ := exists_mem_of_ne_empty hPne
    have h0 : FINSEQ_1.concat p0 ∅ ∈ tree T P T1 :=
      (def1 hT hP hT1).mpr (Or.inr ⟨p0, ∅, hp0, TREES_1.th22 hT1, rfl⟩)
    exact fun h => (XBOOLE_0.empty_iff _).mp (h ▸ h0)
  refine ⟨⟨hsub_fs, ?_, ?_⟩, hne⟩
  · -- ProperPrefixes closed
    intro q hq hq_mem s hs
    have hs_fs : FINSEQ_1.isFinSequence s := TREES_1.th11 hs
    have hsq : XBOOLE_0.ssubset s q := (TREES_1.th12 hs_fs).mp hs
    have hsq_sub : s ⊆ q := (ssubset_iff.mp hsq).1
    rw [def1 hT hP hT1] at hq_mem ⊢
    rcases hq_mem with ⟨hqT, hnot⟩ | ⟨p, r, hpP, hrT1, rfl⟩
    · left
      refine ⟨TREES_1.th20 hT hs_fs hqT hsq_sub, fun p hpP hps => hnot p hpP ?_⟩
      exact XBOOLE_1.th58 hps hsq_sub
    · have hpT := hP.2 p hpP
      have hpSeq := TREES_1.th19 hT hpT
      have hrSeq := TREES_1.th19 hT1 hrT1
      have hcmp := prefixes_comparable (FINSEQ_1.concat_isFinSequence hpSeq.1 hrSeq.1) hpSeq.1 hs_fs
        (prefix_of_concat hpSeq.1 hrSeq.1) hsq_sub
      rcases hcmp with hps | hsp
      · -- p ⊆ s ⊆ p ^ r
        obtain ⟨r1, hr1, hsr1⟩ := (TREES_1.th1 hpSeq.1 hs_fs).mp hps
        obtain ⟨r2, hr2, hqr2⟩ := (TREES_1.th1 hs_fs (FINSEQ_1.concat_isFinSequence hpSeq.1 hrSeq.1)).mp hsq_sub
        have hcat : FINSEQ_1.concat p (FINSEQ_1.concat r1 r2) = FINSEQ_1.concat p r := by
          rw [← FINSEQ_1.th32 hpSeq.1 hr1 hr2, ← hsr1, ← hqr2]
        have hr12 : FINSEQ_1.concat r1 r2 = r :=
          FINSEQ_1.th33 (FINSEQ_1.concat_isFinSequence hr1 hr2) hrSeq.1 hpSeq.1 (Or.inr hcat)
        have hr1_sub : r1 ⊆ r := hr12 ▸ prefix_of_concat hr1 hr2
        have hr1T1 : r1 ∈ T1 := TREES_1.th20 hT1 hr1 hrT1 hr1_sub
        exact Or.inr ⟨p, r1, hpP, hr1T1, hsr1⟩
      · -- s ⊆ p ∈ T
        left
        refine ⟨TREES_1.th20 hT hs_fs hpT hsp, fun p' hp'P hp's => ?_⟩
        have hp'p : XBOOLE_0.ssubset p' p := XBOOLE_1.th58 hp's hsp
        have hne_pp : p' ≠ p := (ssubset_iff.mp hp'p).2
        exact hP.1.2 p' p hp'P hpP hne_pp (Or.inl (ssubset_iff.mp hp'p).1)
  · -- Sibling-index monotonicity: p ^ <k> ∈ tree ∧ n ≤ k → p ^ <n> ∈ tree
    intro q k n hq hk hn hqk hnk
    have hk_fs : FINSEQ_1.isFinSequence (FINSEQ_1.singletonSeq k) := FINSEQ_1.singletonSeq_isFinSequence k
    have hn_fs : FINSEQ_1.isFinSequence (FINSEQ_1.singletonSeq n) := FINSEQ_1.singletonSeq_isFinSequence n
    rw [def1 hT hP hT1] at hqk ⊢
    rcases hqk with ⟨hqkT, hnot⟩ | ⟨p, r, hpP, hrT1, heq⟩
    · left
      have hqnT : FINSEQ_1.concat q (FINSEQ_1.singletonSeq n) ∈ T := hT.1.2.2 q k n hq hk hn hqkT hnk
      refine ⟨hqnT, fun p hpP hpqn => ?_⟩
      have hpSeq := (TREES_1.th19 hT (hP.2 p hpP)).1
      have hpq : p ⊆ q := TREES_1.th9 hpSeq hq.1 (x := n) hpqn
      exact hnot p hpP (TREES_1.th8 hpSeq hq.1 (x := k) hpq)
    · have hpSeq := TREES_1.th19 hT (hP.2 p hpP)
      have hrSeq := TREES_1.th19 hT1 hrT1
      by_cases hr0 : r = ∅
      · -- p = q ^ <k>, so p ^ ∅ = q ^ <k>, hence q ⊂ p ∈ T, and q ^ <n> ∈ T
        rw [hr0, (FINSEQ_1.th34 hpSeq.1).1] at heq
        have hqkT : FINSEQ_1.concat q (FINSEQ_1.singletonSeq k) ∈ T := heq ▸ hP.2 p hpP
        have hqnT : FINSEQ_1.concat q (FINSEQ_1.singletonSeq n) ∈ T := hT.1.2.2 q k n hq hk hn hqkT hnk
        left
        refine ⟨hqnT, fun p' hp'P hp'qn => ?_⟩
        have hp'Seq := (TREES_1.th19 hT (hP.2 p' hp'P)).1
        have hp'q : p' ⊆ q := TREES_1.th9 hp'Seq hq.1 (x := n) hp'qn
        have hp'p : XBOOLE_0.ssubset p' p := heq.symm ▸ TREES_1.th8 hp'Seq hq.1 (x := k) hp'q
        exact hP.1.2 p' p hp'P hpP (ssubset_iff.mp hp'p).2 (Or.inl (ssubset_iff.mp hp'p).1)
      · -- r ≠ ∅: write r = r' ^ <k> and q = p ^ r'
        obtain ⟨r', x, hr'_fs, hr_eq⟩ := FINSEQ_1.th46 hrSeq.1 hr0
        have hr'_nat : FINSEQ_1.isFinSequenceOf ORDINAL1.omega r' := by
          have hr'_sub : r' ⊆ r := hr_eq ▸ prefix_of_concat hr'_fs (FINSEQ_1.singletonSeq_isFinSequence x)
          exact TREES_1.th19 hT1 (TREES_1.th20 hT1 hr'_fs hrT1 hr'_sub)
        rw [hr_eq, ← FINSEQ_1.th32 hpSeq.1 hr'_fs (FINSEQ_1.singletonSeq_isFinSequence x)] at heq
        have ⟨hq_eq, hkx⟩ := concat_singleton_inj hq.1 (FINSEQ_1.concat_isFinSequence hpSeq.1 hr'_fs) heq
        subst hkx
        have hr'n : FINSEQ_1.concat r' (FINSEQ_1.singletonSeq n) ∈ T1 :=
          hT1.1.2.2 r' k n hr'_nat hk hn (hr_eq ▸ hrT1) hnk
        right
        refine ⟨p, FINSEQ_1.concat r' (FINSEQ_1.singletonSeq n), hpP, hr'n, ?_⟩
        rw [hq_eq, FINSEQ_1.th32 hpSeq.1 hr'_fs hn_fs]

-- ============================================================================
-- Theorems 2–8: Set-theoretic decompositions and subtrees of tree(T, P, T1)
-- ============================================================================

/-- Helper set `{t1 ∈ T : ∀ p ∈ P, ¬ p ⊂ t1}`. -/
noncomputable def notProperExt (T P : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation T (fun t1 => ∀ p, p ∈ P → ¬ XBOOLE_0.ssubset p t1))

theorem mem_notProperExt {T P q : TarskiSet.{u}} :
    q ∈ notProperExt T P ↔ q ∈ T ∧ ∀ p, p ∈ P → ¬ XBOOLE_0.ssubset p q :=
  Classical.choose_spec (XBOOLE_0.sch_separation T (fun t1 => ∀ p, p ∈ P → ¬ XBOOLE_0.ssubset p t1)) q

/-- Helper set `{t1 ∈ T : ∀ p ∈ P, ¬ p ⊆ t1}`. -/
noncomputable def notPrefixExt (T P : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation T (fun t1 => ∀ p, p ∈ P → ¬ p ⊆ t1))

theorem mem_notPrefixExt {T P q : TarskiSet.{u}} :
    q ∈ notPrefixExt T P ↔ q ∈ T ∧ ∀ p, p ∈ P → ¬ p ⊆ q :=
  Classical.choose_spec (XBOOLE_0.sch_separation T (fun t1 => ∀ p, p ∈ P → ¬ p ⊆ t1)) q

/-- Helper set `{p ^ s : p ∈ P, s ∈ T1}`. -/
noncomputable def pastedPart (P T1 : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (FINSEQ_1.finSeqs ORDINAL1.omega)
    (fun q => ∃ p s, p ∈ P ∧ s ∈ T1 ∧ q = FINSEQ_1.concat p s))

theorem mem_pastedPart {T P T1 q : TarskiSet.{u}}
    (hT : TREES_1.isTree T) (hP : TREES_1.isAntiChainOfPrefixesOf T P) (hT1 : TREES_1.isTree T1) :
    q ∈ pastedPart P T1 ↔ ∃ p s, p ∈ P ∧ s ∈ T1 ∧ q = FINSEQ_1.concat p s := by
  have hspec := Classical.choose_spec
    (XBOOLE_0.sch_separation (FINSEQ_1.finSeqs ORDINAL1.omega)
      (fun q => ∃ p s, p ∈ P ∧ s ∈ T1 ∧ q = FINSEQ_1.concat p s)) q
  show q ∈ Classical.choose _ ↔ _
  rw [hspec]
  exact ⟨fun h => h.2, fun ⟨p, s, hp, hs, hq⟩ =>
    ⟨hq ▸ concat_mem_finSeqs_nat (TREES_1.th19 hT (hP.2 p hp)) (TREES_1.th19 hT1 hs), p, s, hp, hs, hq⟩⟩

/-- `TREES_A:2` (`Th2`): `tree(T, P, T1) = {t1 ∈ T : ∀ p ∈ P, ¬ p ⊂ t1} ∪ {p ^ s : p ∈ P, s ∈ T1}`. -/
theorem th2 {T P T1 : TarskiSet.{u}}
    (hT : TREES_1.isTree T) (hP : TREES_1.isAntiChainOfPrefixesOf T P) (_hPne : P ≠ ∅)
    (hT1 : TREES_1.isTree T1) :
    tree T P T1 = notProperExt T P ∪ pastedPart P T1 := by
  apply TARSKI.extensionality; intro q
  rw [def1 hT hP hT1, XBOOLE_0.def3, mem_notProperExt, mem_pastedPart hT hP hT1]

/-- `TREES_A:3` (`Th3`): `{t1 ∈ T : ∀ p ∈ P, ¬ p ⊆ t1} ⊆ {t1 ∈ T : ∀ p ∈ P, ¬ p ⊂ t1}`. -/
theorem th3 (T P : TarskiSet.{u}) : notPrefixExt T P ⊆ notProperExt T P := by
  intro q hq
  rw [mem_notPrefixExt] at hq
  rw [mem_notProperExt]
  exact ⟨hq.1, fun p hp hss => hq.2 p hp (ssubset_iff.mp hss).1⟩

/-- `TREES_A:4` (`Th4`): `P ⊆ {t1 ∈ T : ∀ p ∈ P, ¬ p ⊂ t1}`. -/
theorem th4 {T P : TarskiSet.{u}} (hP : TREES_1.isAntiChainOfPrefixesOf T P) :
    P ⊆ notProperExt T P := by
  intro q hq
  rw [mem_notProperExt]
  refine ⟨hP.2 q hq, fun p hp hss => ?_⟩
  exact hP.1.2 p q hp hq (ssubset_iff.mp hss).2 (Or.inl (ssubset_iff.mp hss).1)

/-- `TREES_A:5` (`Th5`): `{t1 ∈ T : ∀ p ∈ P, ¬ p ⊂ t1} \ {t1 ∈ T : ∀ p ∈ P, ¬ p ⊆ t1} = P`. -/
theorem th5 {T P : TarskiSet.{u}} (hP : TREES_1.isAntiChainOfPrefixesOf T P) :
    (notProperExt T P) \ (notPrefixExt T P) = P := by
  apply TARSKI.extensionality; intro q
  rw [XBOOLE_0.def5, mem_notProperExt, mem_notPrefixExt]
  constructor
  · rintro ⟨⟨hqT, hnot_ss⟩, hnot_pref⟩
    have hex : ∃ p, p ∈ P ∧ p ⊆ q := Classical.byContradiction fun h =>
      hnot_pref ⟨hqT, fun p hp hpq => h ⟨p, hp, hpq⟩⟩
    obtain ⟨p, hpP, hpq⟩ := hex
    have hpeqq : p = q := Classical.byContradiction fun hne => hnot_ss p hpP (ssubset_iff.mpr ⟨hpq, hne⟩)
    exact hpeqq ▸ hpP
  · intro hqP
    refine ⟨(mem_notProperExt).mp (th4 hP q hqP), fun h => h.2 q hqP (fun _ hx => hx)⟩

/-- `TREES_A:6` (`Th6`): `P ⊆ {p ^ s : p ∈ P, s ∈ T1}`. -/
theorem th6 {T P T1 : TarskiSet.{u}}
    (hT : TREES_1.isTree T) (hP : TREES_1.isAntiChainOfPrefixesOf T P) (hT1 : TREES_1.isTree T1) :
    P ⊆ pastedPart P T1 := by
  intro p hp
  rw [mem_pastedPart hT hP hT1]
  exact ⟨p, ∅, hp, TREES_1.th22 hT1, (FINSEQ_1.th34 (TREES_1.th19 hT (hP.2 p hp)).1).1.symm⟩

/-- `TREES_A:7` (`Th7`): `tree(T, P, T1) = {t1 ∈ T : ∀ p ∈ P, ¬ p ⊆ t1} ∪ {p ^ s : p ∈ P, s ∈ T1}`. -/
theorem th7 {T P T1 : TarskiSet.{u}}
    (hT : TREES_1.isTree T) (hP : TREES_1.isAntiChainOfPrefixesOf T P) (hPne : P ≠ ∅)
    (hT1 : TREES_1.isTree T1) :
    tree T P T1 = notPrefixExt T P ∪ pastedPart P T1 := by
  rw [th2 hT hP hPne hT1]
  apply TARSKI.extensionality; intro q
  rw [XBOOLE_0.def3, XBOOLE_0.def3]
  constructor
  · rintro (hq | hq)
    · by_cases hpre : q ∈ notPrefixExt T P
      · exact Or.inl hpre
      · right
        have hqP : q ∈ P := by
          rw [← th5 hP, XBOOLE_0.def5]; exact ⟨hq, hpre⟩
        exact th6 hT hP hT1 q hqP
    · exact Or.inr hq
  · rintro (hq | hq)
    · exact Or.inl (th3 T P q hq)
    · exact Or.inr hq

/-- `TREES_A:8` (`Th8`): If `p ∈ P`, then `T1 = tree(T, P, T1) | p`. -/
theorem th8 {T P T1 p : TarskiSet.{u}}
    (hT : TREES_1.isTree T) (hP : TREES_1.isAntiChainOfPrefixesOf T P) (hPne : P ≠ ∅)
    (hT1 : TREES_1.isTree T1) (hp : p ∈ P) :
    T1 = TREES_1.subtree (tree T P T1) p := by
  have hpSeq := TREES_1.th19 hT (hP.2 p hp)
  have htree := tree_isTree hT hP hPne hT1
  have hp_in : p ∈ tree T P T1 := by
    rw [th2 hT hP hPne hT1, XBOOLE_0.def3]; exact Or.inl (th4 hP p hp)
  apply TARSKI.extensionality; intro r
  constructor
  · intro hrT1
    have hrSeq := TREES_1.th19 hT1 hrT1
    rw [TREES_1.def6 hrSeq, def1 hT hP hT1]
    exact Or.inr ⟨p, r, hp, hrT1, rfl⟩
  · intro hr
    have hsubTree := TREES_1.subtree_isTree htree hp_in
    have hrSeq := TREES_1.th19 hsubTree hr
    have hcat := (TREES_1.def6 hrSeq).mp hr
    rw [def1 hT hP hT1] at hcat
    rcases hcat with ⟨_, hnot⟩ | ⟨p', r', hp'P, hr'T1, heq⟩
    · by_cases hr0 : r = ∅
      · exact hr0 ▸ TREES_1.th22 hT1
      · exfalso
        refine hnot p hp (ssubset_iff.mpr ⟨prefix_of_concat hpSeq.1 hrSeq.1, fun hpeq => ?_⟩)
        have h0r : FINSEQ_1.concat p ∅ = FINSEQ_1.concat p r :=
          ((FINSEQ_1.th34 hpSeq.1).1).trans hpeq
        exact hr0 (FINSEQ_1.th33 FINSEQ_1.empty_isFinSequence hrSeq.1 hpSeq.1 (Or.inr h0r)).symm
    · have hp'Seq := (TREES_1.th19 hT (hP.2 p' hp'P)).1
      have hr'Seq := (TREES_1.th19 hT1 hr'T1).1
      have hcmp := th1 hpSeq.1 hrSeq.1 hr'Seq hp'Seq heq
      have hpeq : p = p' := Classical.byContradiction fun hne => hP.1.2 p p' hp hp'P hne hcmp
      subst hpeq
      have hreq : r = r' := FINSEQ_1.th33 hrSeq.1 hr'Seq hpSeq.1 (Or.inr heq)
      exact hreq ▸ hr'T1

-- ============================================================================
-- Registration, Redefinition, and Theorem 9
-- ============================================================================

/-- Registration (`TREES_A`): Existence of a non-empty `AntiChain_of_Prefixes of T`. -/
theorem exists_nonempty_AntiChainOfPrefixes {T : TarskiSet.{u}} (hT : TREES_1.isTree T) :
    ∃ P, TREES_1.isAntiChainOfPrefixesOf T P ∧ P ≠ ∅ :=
  ⟨TARSKI.singleton ∅, (TREES_1.th38 hT).2,
   fun h => by
     have h0 : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton ∅ := (TARSKI.def1 ∅ ∅).mpr rfl
     rw [h] at h0; exact (XBOOLE_0.empty_iff _).mp h0⟩

/-- Redefinition (`TREES_A`): `{t}` is an `AntiChain_of_Prefixes of T` for `t ∈ T`. -/
theorem singleton_isAntiChainOfPrefixes {T t : TarskiSet.{u}} (hT : TREES_1.isTree T) (ht : t ∈ T) :
    TREES_1.isAntiChainOfPrefixesOf T (TARSKI.singleton t) :=
  TREES_1.th39 hT ht

/-- `TREES_A:9` (`Th9`): `tree(T, {t}, T1) = T with-replacement (t, T1)`. -/
theorem th9 {T T1 t : TarskiSet.{u}}
    (hT : TREES_1.isTree T) (ht : t ∈ T) (hT1 : TREES_1.isTree T1) :
    tree T (TARSKI.singleton t) T1 = TREES_1.withReplacement T t T1 := by
  have hP := singleton_isAntiChainOfPrefixes hT ht
  apply TARSKI.extensionality; intro q
  rw [def1 hT hP hT1, TREES_1.def9 hT ht hT1]
  constructor
  · rintro (⟨hqT, hnot⟩ | ⟨p, r, hp, hr, hq⟩)
    · exact Or.inl ⟨hqT, hnot t ((TARSKI.def1 t t).mpr rfl)⟩
    · rw [(TARSKI.def1 t p).mp hp] at hq
      exact Or.inr ⟨r, hr, hq⟩
  · rintro (⟨hqT, hnot⟩ | ⟨r, hr, hq⟩)
    · exact Or.inl ⟨hqT, fun p hp => (TARSKI.def1 t p).mp hp ▸ hnot⟩
    · exact Or.inr ⟨t, r, (TARSKI.def1 t t).mpr rfl, hr, hq⟩

-- ============================================================================
-- Definition 2, Theorems 10–16, Definition 3: Decorated tree replacement
-- ============================================================================

open Classical in
/-- `TREES_A:def 2` (`Def2`): `tree(T, P, T1)` for decorated trees `T, T1` and antichain `P` of `dom T`. -/
noncomputable def decTree (T P T1 : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (tree (RELAT_1.dom T) P (RELAT_1.dom T1))
    (fun q =>
      if h : ∃ p r, p ∈ P ∧ r ∈ RELAT_1.dom T1 ∧ q = FINSEQ_1.concat p r
      then FUNCT_1.apply T1 (Classical.choose (Classical.choose_spec h))
      else FUNCT_1.apply T q))

theorem def2 {T P T1 : TarskiSet.{u}}
    (hT : TREES_2.isDecoratedTree T) (hT1 : TREES_2.isDecoratedTree T1)
    (hP : TREES_1.isAntiChainOfPrefixesOf (RELAT_1.dom T) P) (hPne : P ≠ ∅) :
    TREES_2.isDecoratedTree (decTree T P T1) ∧
    RELAT_1.dom (decTree T P T1) = tree (RELAT_1.dom T) P (RELAT_1.dom T1) ∧
    ∀ q, q ∈ tree (RELAT_1.dom T) P (RELAT_1.dom T1) →
      (∀ p, p ∈ P → ¬ p ⊆ q ∧ FUNCT_1.apply (decTree T P T1) q = FUNCT_1.apply T q) ∨
      ∃ p r, p ∈ P ∧ r ∈ RELAT_1.dom T1 ∧ q = FINSEQ_1.concat p r ∧
        FUNCT_1.apply (decTree T P T1) q = FUNCT_1.apply T1 r := by
  classical
  unfold decTree
  have ⟨hfun, hdom, happ⟩ := Classical.choose_spec
    (FUNCT_1.sch_Lambda (tree (RELAT_1.dom T) P (RELAT_1.dom T1))
      (fun q =>
        if h : ∃ p r, p ∈ P ∧ r ∈ RELAT_1.dom T1 ∧ q = FINSEQ_1.concat p r
        then FUNCT_1.apply T1 (Classical.choose (Classical.choose_spec h))
        else FUNCT_1.apply T q))
  have htree := tree_isTree hT.2 hP hPne hT1.2
  refine ⟨⟨hfun, by unfold TREES_2.isDecoratedTreeLike; rw [hdom]; exact htree⟩, hdom, fun q hq => ?_⟩
  by_cases hex : ∃ p r, p ∈ P ∧ r ∈ RELAT_1.dom T1 ∧ q = FINSEQ_1.concat p r
  · right
    have ⟨p, r, hpP, hrT1, hqr⟩ := hex
    let p0 := Classical.choose hex
    have hp0_ex := Classical.choose_spec hex
    let r0 := Classical.choose hp0_ex
    have ⟨hp0P, hr0T1, hqr0⟩ := Classical.choose_spec hp0_ex
    have hpSeq := (TREES_1.th19 hT.2 (hP.2 p hpP)).1
    have hp0Seq := (TREES_1.th19 hT.2 (hP.2 p0 hp0P)).1
    have hrSeq := (TREES_1.th19 hT1.2 hrT1).1
    have hr0Seq := (TREES_1.th19 hT1.2 hr0T1).1
    have hcmp := th1 hp0Seq hr0Seq hrSeq hpSeq (hqr0.symm.trans hqr)
    have hp_eq : p0 = p := Classical.byContradiction fun hne => hP.1.2 p0 p hp0P hpP hne hcmp
    have hqr0' : q = FINSEQ_1.concat p r0 := hqr0.trans (congrArg (fun a => FINSEQ_1.concat a r0) hp_eq)
    have hr_eq : r0 = r := FINSEQ_1.th33 hr0Seq hrSeq hpSeq (Or.inr (hqr0'.symm.trans hqr))
    refine ⟨p, r, hpP, hrT1, hqr, ?_⟩
    rw [happ q hq, dite_eq_left hex]
    exact congrArg (FUNCT_1.apply T1) hr_eq
  · left
    have hq_un : q ∈ notPrefixExt (RELAT_1.dom T) P ∪ pastedPart P (RELAT_1.dom T1) :=
      th7 hT.2 hP hPne hT1.2 ▸ hq
    rw [XBOOLE_0.def3, mem_notPrefixExt, mem_pastedPart hT.2 hP hT1.2] at hq_un
    rcases hq_un with ⟨_, hnot⟩ | hpast
    · intro p hpP
      exact ⟨hnot p hpP, by rw [happ q hq, dite_eq_right hex]⟩
    · exact (hex hpast).elim

-- Let's make def2's left branch super clean without nested rw!
/-- `TREES_A:10` (`Th10`): Pointwise characterization of `tree(T, P, T1)` for decorated trees. -/
theorem th10 {T P T1 q : TarskiSet.{u}}
    (hT : TREES_2.isDecoratedTree T) (hT1 : TREES_2.isDecoratedTree T1)
    (hP : TREES_1.isAntiChainOfPrefixesOf (RELAT_1.dom T) P) (hPne : P ≠ ∅)
    (hq : q ∈ RELAT_1.dom (decTree T P T1)) :
    (∀ p, p ∈ P → ¬ p ⊆ q ∧ FUNCT_1.apply (decTree T P T1) q = FUNCT_1.apply T q) ∨
    ∃ p r, p ∈ P ∧ r ∈ RELAT_1.dom T1 ∧ q = FINSEQ_1.concat p r ∧
      FUNCT_1.apply (decTree T P T1) q = FUNCT_1.apply T1 r := by
  have ⟨_, hdom, hchar⟩ := def2 hT hT1 hP hPne
  exact hchar q (hdom ▸ hq)

/-- `TREES_A:11` (`Th11`): Pointwise characterization of `T with-replacement (p, T1)`. -/
theorem th11 {T T1 p q : TarskiSet.{u}}
    (hT : TREES_2.isDecoratedTree T) (hT1 : TREES_2.isDecoratedTree T1)
    (hp : p ∈ RELAT_1.dom T) (hq : q ∈ RELAT_1.dom (TREES_2.withReplacement T p T1)) :
    (¬ p ⊆ q ∧ FUNCT_1.apply (TREES_2.withReplacement T p T1) q = FUNCT_1.apply T q) ∨
    ∃ r, r ∈ RELAT_1.dom T1 ∧ q = FINSEQ_1.concat p r ∧
      FUNCT_1.apply (TREES_2.withReplacement T p T1) q = FUNCT_1.apply T1 r := by
  have ⟨_, hdom, hchar⟩ := TREES_2.def11 hT hT1 hp
  exact hchar q (hdom ▸ hq)

/-- `TREES_A:12` (`Th12`): On the unreplaced part `notPrefixExt (dom T) P`, `tree(T, P, T1).q = T.q`. -/
theorem th12 {T P T1 q : TarskiSet.{u}}
    (hT : TREES_2.isDecoratedTree T) (hT1 : TREES_2.isDecoratedTree T1)
    (hP : TREES_1.isAntiChainOfPrefixesOf (RELAT_1.dom T) P) (hPne : P ≠ ∅)
    (hq : q ∈ RELAT_1.dom (decTree T P T1)) (hnp : q ∈ notPrefixExt (RELAT_1.dom T) P) :
    FUNCT_1.apply (decTree T P T1) q = FUNCT_1.apply T q := by
  rcases th10 hT hT1 hP hPne hq with h1 | ⟨p, r, hpP, hrT1, hqr, _⟩
  · obtain ⟨p0, hp0⟩ := exists_mem_of_ne_empty hPne
    exact (h1 p0 hp0).2
  · exfalso
    have hpSeq := (TREES_1.th19 hT.2 (hP.2 p hpP)).1
    have hrSeq := (TREES_1.th19 hT1.2 hrT1).1
    exact (mem_notPrefixExt.mp hnp).2 p hpP (hqr ▸ prefix_of_concat hpSeq hrSeq)

/-- `TREES_A:13` (`Th13`): On `{t1 ∈ dom T : ¬ p ⊆ t1}`, `(T with-replacement (p, T1)).q = T.q`. -/
theorem th13 {T T1 p q : TarskiSet.{u}}
    (hT : TREES_2.isDecoratedTree T) (hT1 : TREES_2.isDecoratedTree T1)
    (hp : p ∈ RELAT_1.dom T) (hq : q ∈ RELAT_1.dom (TREES_2.withReplacement T p T1))
    (hnp : q ∈ notPrefixExt (RELAT_1.dom T) (TARSKI.singleton p)) :
    FUNCT_1.apply (TREES_2.withReplacement T p T1) q = FUNCT_1.apply T q := by
  rcases th11 hT hT1 hp hq with ⟨_, heq⟩ | ⟨r, hrT1, hqr, _⟩
  · exact heq
  · exfalso
    have hpSeq := (TREES_1.th19 hT.2 hp).1
    have hrSeq := (TREES_1.th19 hT1.2 hrT1).1
    exact (mem_notPrefixExt.mp hnp).2 p ((TARSKI.def1 p p).mpr rfl) (hqr ▸ prefix_of_concat hpSeq hrSeq)

/-- `TREES_A:14` (`Th14`): On the pasted part `{p ^ s : p ∈ P, s ∈ dom T1}`, `tree(T, P, T1).q = T1.r`. -/
theorem th14 {T P T1 q : TarskiSet.{u}}
    (hT : TREES_2.isDecoratedTree T) (hT1 : TREES_2.isDecoratedTree T1)
    (hP : TREES_1.isAntiChainOfPrefixesOf (RELAT_1.dom T) P) (hPne : P ≠ ∅)
    (hq : q ∈ RELAT_1.dom (decTree T P T1)) (hpast : q ∈ pastedPart P (RELAT_1.dom T1)) :
    ∃ p' r, p' ∈ RELAT_1.dom T ∧ r ∈ RELAT_1.dom T1 ∧
      q = FINSEQ_1.concat p' r ∧ p' ∈ P ∧ FUNCT_1.apply (decTree T P T1) q = FUNCT_1.apply T1 r := by
  obtain ⟨p, s, hpP, hsT1, hqs⟩ := (mem_pastedPart hT.2 hP hT1.2).mp hpast
  rcases th10 hT hT1 hP hPne hq with h1 | ⟨p', r, hp'P, hrT1, hqr, heq⟩
  · exfalso
    have hpSeq := (TREES_1.th19 hT.2 (hP.2 p hpP)).1
    have hsSeq := (TREES_1.th19 hT1.2 hsT1).1
    exact (h1 p hpP).1 (hqs ▸ prefix_of_concat hpSeq hsSeq)
  · exact ⟨p', r, hP.2 p' hp'P, hrT1, hqr, hp'P, heq⟩

/-- `TREES_A:15` (`Th15`): On `{p ^ s : s ∈ dom T1}`, `(T with-replacement (p, T1)).q = T1.r`. -/
theorem th15 {T T1 p q : TarskiSet.{u}}
    (hT : TREES_2.isDecoratedTree T) (hT1 : TREES_2.isDecoratedTree T1)
    (hp : p ∈ RELAT_1.dom T) (hq : q ∈ RELAT_1.dom (TREES_2.withReplacement T p T1))
    (hpast : q ∈ pastedPart (TARSKI.singleton p) (RELAT_1.dom T1)) :
    ∃ r, r ∈ RELAT_1.dom T1 ∧ q = FINSEQ_1.concat p r ∧
      FUNCT_1.apply (TREES_2.withReplacement T p T1) q = FUNCT_1.apply T1 r := by
  obtain ⟨p0, s, hp0, hsT1, hqs⟩ :=
    (mem_pastedPart hT.2 (singleton_isAntiChainOfPrefixes hT.2 hp) hT1.2).mp hpast
  rw [(TARSKI.def1 p p0).mp hp0] at hqs
  rcases th11 hT hT1 hp hq with ⟨hnot, _⟩ | ⟨r, hrT1, hqr, heq⟩
  · exfalso
    have hpSeq := (TREES_1.th19 hT.2 hp).1
    have hsSeq := (TREES_1.th19 hT1.2 hsT1).1
    exact hnot (hqs ▸ prefix_of_concat hpSeq hsSeq)
  · exact ⟨r, hrT1, hqr, heq⟩

/-- `TREES_A:16` (`Th16`): `decTree T {t} T1 = T with-replacement (t, T1)`. -/
theorem th16 {T T1 t : TarskiSet.{u}}
    (hT : TREES_2.isDecoratedTree T) (hT1 : TREES_2.isDecoratedTree T1) (ht : t ∈ RELAT_1.dom T) :
    decTree T (TARSKI.singleton t) T1 = TREES_2.withReplacement T t T1 := by
  have hP := singleton_isAntiChainOfPrefixes hT.2 ht
  have hPne : TARSKI.singleton t ≠ ∅ :=
    fun h => (XBOOLE_0.empty_iff t).mp (h ▸ (TARSKI.def1 t t).mpr rfl)
  have ⟨hL, hdomL, _⟩ := def2 hT hT1 hP hPne
  have ⟨hR, hdomR, _⟩ := TREES_2.def11 hT hT1 ht
  have hdom_eq : RELAT_1.dom (decTree T (TARSKI.singleton t) T1) =
      RELAT_1.dom (TREES_2.withReplacement T t T1) := by
    rw [hdomL, hdomR, th9 hT.2 ht hT1.2]
  refine FUNCT_1.th2 hL.1 hR.1 hdom_eq fun q hq => ?_
  have hqR : q ∈ RELAT_1.dom (TREES_2.withReplacement T t T1) := hdom_eq ▸ hq
  rcases th10 hT hT1 hP hPne hq with h1 | ⟨p, r, hp, hrT1, hqr, heq1⟩
  · have ⟨hnot, heqL⟩ := h1 t ((TARSKI.def1 t t).mpr rfl)
    rcases th11 hT hT1 ht hqR with ⟨_, heqR⟩ | ⟨r, hrT1, hqr, _⟩
    · exact heqL.trans heqR.symm
    · exact (hnot (hqr ▸ prefix_of_concat (TREES_1.th19 hT.2 ht).1 (TREES_1.th19 hT1.2 hrT1).1)).elim
  · rw [(TARSKI.def1 t p).mp hp] at hqr
    rcases th11 hT hT1 ht hqR with ⟨hnot, _⟩ | ⟨r', hr'T1, hqr', heqR⟩
    · exact (hnot (hqr ▸ prefix_of_concat (TREES_1.th19 hT.2 ht).1 (TREES_1.th19 hT1.2 hrT1).1)).elim
    · have hreq : r = r' := FINSEQ_1.th33 (TREES_1.th19 hT1.2 hrT1).1 (TREES_1.th19 hT1.2 hr'T1).1
        (TREES_1.th19 hT.2 ht).1 (Or.inr (hqr.symm.trans hqr'))
      rw [heq1, heqR, hreq]

/-- `TREES_A:def 3` (`Def3`): `decTree T P T1` is a `DecoratedTree of D` when `T, T1` are `DecoratedTree of D`. -/
theorem def3 {D T P T1 : TarskiSet.{u}}
    (hT : TREES_2.isDecoratedTreeOf D T) (hT1 : TREES_2.isDecoratedTreeOf D T1)
    (hP : TREES_1.isAntiChainOfPrefixesOf (RELAT_1.dom T) P) (hPne : P ≠ ∅) :
    TREES_2.isDecoratedTreeOf D (decTree T P T1) := by
  have ⟨hDT, hdom, _⟩ := def2 hT.1 hT1.1 hP hPne
  refine ⟨hDT, fun y hy => ?_⟩
  obtain ⟨q, hq, rfl⟩ := (FUNCT_1.def3 hDT.1.2).mp hy
  rcases th10 hT.1 hT1.1 hP hPne hq with h1 | ⟨p, r, _, hrT1, _, heq⟩
  · obtain ⟨p0, hp0⟩ := exists_mem_of_ne_empty hPne
    rw [(h1 p0 hp0).2]
    have hqT : q ∈ RELAT_1.dom T := by
      have hq' := (def1 hT.1.2 hP hT1.1.2).mp (hdom ▸ hq)
      rcases hq' with ⟨hqT, _⟩ | ⟨p, r, hpP, hrT1, hqr⟩
      · exact hqT
      · exact ((h1 p hpP).1 (hqr ▸ prefix_of_concat (TREES_1.th19 hT.1.2 (hP.2 p hpP)).1 (TREES_1.th19 hT1.1.2 hrT1).1)).elim
    exact hT.2 _ ((FUNCT_1.def3 hT.1.1.2).mpr ⟨q, hqT, rfl⟩)
  · rw [heq]
    exact hT1.2 _ ((FUNCT_1.def3 hT1.1.1.2).mpr ⟨r, hrT1, rfl⟩)

end TREES_A
end
