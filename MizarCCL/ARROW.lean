module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.RELAT_2
public import MizarCCL.RELSET_1
public import MizarCCL.WELLORD1
public import MizarCCL.WELLORD2
public import MizarCCL.ORDERS_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.PARTFUN1
public import MizarCCL.ORDINAL1
public import MizarCCL.ORDINAL2
public import MizarCCL.ORDINAL3
public import MizarCCL.FINSET_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NUMBERS
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_3
public import MizarCCL.FINSEQ_4
public import MizarCCL.AXIOMS

/-!
# ARROW — Arrow's Impossibility Theorem

Complete Lean 4 translation of Mizar MML article `ARROW` (index 136, by Freek Wiedijk).

Contains:
- 4 definitions / redefinitions: `LinPreorders` (`Def1`), `LinOrders` (`Def2`, redef `Def3`),
  `leRel` (`Def4`), plus `geRel` (synonym), `ltRel`/`gtRel` (antonyms), and `redef_apply_subset`
- 4 cluster/existential registrations: `reg_LinPreorders_nonEmpty`, `reg_connected_order`,
  `reg_LinOrders_nonEmpty`, `reg_LinPreorders_relLike` / `reg_LinOrders_relLike`
- 15 theorems: `th1`–`th15`, culminating in Arrow's Impossibility Theorem for linear preorders
  (`th14`) and linear orders (`th15`)
-/

@[expose] public section

namespace ARROW

open TarskiSet
open XCMPLX_0 (add mul sub)
open XXREAL_0 (le lt)
open ORDINAL1 (isNatural)

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Local helpers -/

private theorem natR {n : TarskiSet.{u}} (hn : isNatural n) : XREAL_0.isReal n :=
  INT_1.integer_isReal (INT_1.natural_isInteger hn)

private theorem natC {n : TarskiSet.{u}} (hn : isNatural n) : XCMPLX_0.isComplex n :=
  XREAL_0.real_isComplex (natR hn)

private theorem natE {n : TarskiSet.{u}} (hn : isNatural n) : XXREAL_0.isExtReal n :=
  XREAL_0.real_isExtReal (natR hn)

private theorem zero_isNat : isNatural (∅ : TarskiSet.{u}) := ORDINAL1.empty_isNatural
private theorem one_isNat : isNatural (FUNCT_3.one : TarskiSet.{u}) := ARYTM_3.lm2
private theorem two_isNat : isNatural (XCMPLX_1.two : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural one_isNat
private theorem three_isNat : isNatural (XCMPLX_1.two +ᶜ FUNCT_3.one : TarskiSet.{u}) :=
  NAT_1.add_isNatural two_isNat one_isNat

private theorem one_ne_zero : (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := by
  intro h
  have h1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
    rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
  rw [h] at h1; exact (XBOOLE_0.empty_iff _).mp h1

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨NAT_1.th2 one_isNat, fun h => one_ne_zero h.symm⟩

private theorem two_eq_one_add_one : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
  have h1w : (FUNCT_3.one : TarskiSet.{u}) ∈ ORDINAL1.omega := (ORDINAL1.def12 _).mp one_isNat
  have h1p : (FUNCT_3.one : TarskiSet.{u}) ∈ ARYTM_2.REALplus := ARYTM_2.th20.{u, u}.2
  rw [XCMPLX_0.add_real (natR one_isNat) (natR one_isNat), ARYTM_0.add_pos_pos h1p h1p,
      ARYTM_2.lm47 (ARYTM_2.lm5 _ h1w) (ARYTM_2.lm5 _ h1w), ← ARYTM_2.lm45 h1w h1w]
  have h1s : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ := NUMBERS.lm2
  have hstep := ORDINAL2.th28 (ORDINAL1.natural_isOrdinal one_isNat)
                              (ORDINAL1.natural_isOrdinal zero_isNat)
  rw [ORDINAL2.th27 (ORDINAL1.natural_isOrdinal one_isNat), ← h1s] at hstep
  exact hstep.symm

private theorem one_lt_two : (FUNCT_3.one : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
  rw [two_eq_one_add_one]
  exact (NAT_1.th13 one_isNat one_isNat).mpr (XXREAL_0.le_refl (natE one_isNat))

private theorem two_lt_three : (XCMPLX_1.two : TarskiSet.{u}) <ᵉ (XCMPLX_1.two +ᶜ FUNCT_3.one) :=
  (NAT_1.th13 two_isNat two_isNat).mpr (XXREAL_0.le_refl (natE two_isNat))

private theorem lt_trans_n {a b c : TarskiSet.{u}}
    (ha : isNatural a) (hb : isNatural b) (hc : isNatural c)
    (hab : a <ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 (natE ha) (natE hb) (natE hc) hab.1 hbc.1, fun heq => by
    subst heq; exact hab.2 (XXREAL_0.th1 (natE ha) (natE hb) hab.1 hbc.1)⟩

private theorem lt_of_lt_of_le_n {a b c : TarskiSet.{u}}
    (ha : isNatural a) (hb : isNatural b) (hc : isNatural c)
    (hab : a <ᵉ b) (hbc : b ≤ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 (natE ha) (natE hb) (natE hc) hab.1 hbc, fun heq => by
    subst heq; exact hab.2 (XXREAL_0.th1 (natE ha) (natE hb) hab.1 hbc)⟩

private theorem nat_succ_le_of_lt {i j : TarskiSet.{u}} (hi : isNatural i) (hj : isNatural j) (hlt : i <ᵉ j) :
    (i +ᶜ FUNCT_3.one) ≤ᵉ j := by
  rcases XXREAL_0.le_connected (natE (NAT_1.add_isNatural hi one_isNat)) (natE hj) with hle | hle
  · exact hle
  · by_cases heq : j = i +ᶜ FUNCT_3.one
    · rw [heq]; exact XXREAL_0.le_refl (natE (NAT_1.add_isNatural hi one_isNat))
    · exact absurd (XXREAL_0.th1 (natE hi) (natE hj) hlt.1 ((NAT_1.th13 hj hi).mp ⟨hle, heq⟩)) hlt.2

private theorem card_isNat {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X) :
    isNatural (CARD_1.card X) := CARD_1.card_finite_mem_omega hX

private theorem add_zero_c {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x) : x +ᶜ ∅ = x := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 hx
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs (natR zero_isNat) (natR zero_isNat),
      ARYTM_0.th11 hr (natR zero_isNat) rfl, ARYTM_0.th11 hs (natR zero_isNat) rfl]

private theorem mkRel (A : TarskiSet.{u}) (P : TarskiSet.{u} → TarskiSet.{u} → Prop) :
    ∃ R : TarskiSet.{u}, RELSET_1.isRelationOf R A A ∧
      ∀ a b, a ∈ A → b ∈ A → (TARSKI.pair a b ∈ R ↔ P a b) := by
  refine ⟨AXIOMS.sep (ZFMISC_1.product A A) (fun z => P (XTUPLE_0.fst z) (XTUPLE_0.snd z)), ?_, ?_⟩
  · intro z hz
    exact ((AXIOMS.sep_iff _ _ _).mp hz).1
  · intro a b ha hb
    rw [AXIOMS.sep_iff, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact ⟨fun h => h.2, fun h => ⟨ZFMISC_1.th87.mpr ⟨ha, hb⟩, h⟩⟩

private theorem funcs_mem_apply {N Y p i : TarskiSet.{u}}
    (hp : p ∈ FUNCT_2.Funcs N Y) (hi : i ∈ N) : FUNCT_1.apply p i ∈ Y := by
  obtain ⟨f, hfun, rfl, hdom, hrng⟩ := (FUNCT_2.def2 N Y p).mp hp
  exact hrng _ ((FUNCT_1.def3 hfun.2).mpr ⟨i, hdom.symm ▸ hi, rfl⟩)

private theorem mkFuncs {N Y : TarskiSet.{u}} (hY : Y ≠ ∅)
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hP : ∀ i, i ∈ N → ∃ y, y ∈ Y ∧ P i y) :
    ∃ p : TarskiSet.{u}, p ∈ FUNCT_2.Funcs N Y ∧ ∀ i, i ∈ N → P i (FUNCT_1.apply p i) := by
  obtain ⟨f, hf, hspec⟩ := FUNCT_2.sch_FuncEx1 N Y P hP
  exact ⟨f, FUNCT_2.th8 hf (fun h => absurd h hY), hspec⟩

private theorem nat_min (Q : TarskiSet.{u} → Prop)
    (hex : ∃ k, isNatural k ∧ Q k) :
    ∃ m, isNatural m ∧ Q m ∧ ∀ k, isNatural k → Q k → m ≤ᵉ k := by
  apply Classical.byContradiction; intro hnone
  have hnot : ∀ k, isNatural k → ¬ Q k := by
    refine NAT_1.sch_CompInd (fun k => ¬ Q k) ?_
    intro k hk ih hQk
    apply hnone
    refine ⟨k, hk, hQk, fun n hn hQn => ?_⟩
    rcases XXREAL_0.le_connected (natE hk) (natE hn) with hle | hle
    · exact hle
    · by_cases heq : n = k
      · rw [heq]; exact XXREAL_0.le_refl (natE hk)
      · exact absurd hQn (ih n hn ⟨hle, heq⟩)
  obtain ⟨k, hk, hQk⟩ := hex
  exact hnot k hk hQk

/-! ## Preliminaries (`redef_apply_subset`, `Th1`–`Th2`) -/

/-- Redefinition: for `f : A → B` with `B ⊆ B'`, `f.x ∈ B`. -/
theorem redef_apply_subset {A B B' f x : TarskiSet.{u}}
    (hB : B ≠ ∅) (_hBB' : B ⊆ B') (hf : FUNCT_2.isFunctionOf f A B) (hx : x ∈ A) :
    FUNCT_1.apply f x ∈ B :=
  FUNCT_2.th5 hf hB hx

/-- `ARROW:1` — finite `A` with `card A ≥ 2` has a distinct element `b ≠ a` for every `a ∈ A`. -/
theorem th1 {A a : TarskiSet.{u}} (hA : FINSET_1.isFinite A)
    (hcard : XCMPLX_1.two ≤ᵉ CARD_1.card A) (ha : a ∈ A) :
    ∃ b, b ∈ A ∧ b ≠ a := by
  have hsub : TARSKI.singleton a ⊆ A := fun x hx => (TARSKI.def1 a x).mp hx ▸ ha
  have hfin1 : FINSET_1.isFinite (TARSKI.singleton a) := FINSET_1.singleton_isFinite a
  have hdiff : CARD_1.card (A \ TARSKI.singleton a) = CARD_1.card A -ᶜ FUNCT_3.one := by
    have h1eq : (CARD_1.num1 : TarskiSet.{u}) = FUNCT_3.one := NUMBERS.lm2.symm
    rw [CARD_2.th44 hA hfin1 hsub, CARD_1.th30 a, h1eq]
  have hne0 : CARD_1.card (A \ TARSKI.singleton a) ≠ ∅ := by
    intro h0
    rw [h0] at hdiff
    have h1 : CARD_1.card A = FUNCT_3.one := by
      have h := congrArg (fun z => z +ᶜ FUNCT_3.one) hdiff.symm
      rw [XCMPLX_0.add_comm (natC zero_isNat) (natC one_isNat), add_zero_c (natC one_isNat),
          ← XCMPLX_1.th27 (natC (card_isNat hA)) (natC one_isNat)] at h
      exact h
    rw [h1] at hcard
    exact one_lt_two.2 (XXREAL_0.th1 (natE one_isNat) (natE two_isNat) one_lt_two.1 hcard)
  have hne : A \ TARSKI.singleton a ≠ ∅ := fun h => hne0 (h ▸ CARD_1.th27)
  obtain ⟨b, hb⟩ := XBOOLE_0.th7 hne
  have ⟨hbA, hbnot⟩ := (XBOOLE_0.def5 _ _ _).mp hb
  exact ⟨b, hbA, fun heq => hbnot ((TARSKI.def1 a b).mpr heq)⟩

/-- `ARROW:2` — finite `A` with `card A ≥ 3` has an element `c ≠ a, b` for every `a, b ∈ A`. -/
theorem th2 {A a b : TarskiSet.{u}} (hA : FINSET_1.isFinite A)
    (hcard : (XCMPLX_1.two +ᶜ FUNCT_3.one) ≤ᵉ CARD_1.card A) (ha : a ∈ A) (hb : b ∈ A) :
    ∃ c, c ∈ A ∧ c ≠ a ∧ c ≠ b := by
  have hsub : TARSKI.upair a b ⊆ A := fun x hx => by
    rcases (TARSKI.def2 a b x).mp hx with rfl | rfl <;> assumption
  have hfin2 : FINSET_1.isFinite (TARSKI.upair a b) := FINSET_1.upair_isFinite a b
  have hdiff : CARD_1.card (A \ TARSKI.upair a b) = CARD_1.card A -ᶜ CARD_1.card (TARSKI.upair a b) :=
    CARD_2.th44 hA hfin2 hsub
  have h2eq : (CARD_1.num2 : TarskiSet.{u}) = XCMPLX_1.two := congrArg ORDINAL1.succ NUMBERS.lm2.symm
  have hle2 : CARD_1.card (TARSKI.upair a b) ≤ᵉ XCMPLX_1.two := h2eq ▸ CARD_2.th50 a b
  have hge1 : FUNCT_3.one ≤ᵉ CARD_1.card (A \ TARSKI.upair a b) := by
    rw [hdiff]
    have h := XREAL_1.th13 (natR three_isNat) (natR (card_isNat hA))
      (natR (card_isNat hfin2)) (natR two_isNat) hcard hle2
    rwa [XCMPLX_0.add_comm (natC two_isNat) (natC one_isNat),
         ← XCMPLX_1.th26 (natC one_isNat) (natC two_isNat)] at h
  have hne0 : CARD_1.card (A \ TARSKI.upair a b) ≠ ∅ := by
    intro h0; rw [h0] at hge1
    exact zero_lt_one.2 (XXREAL_0.th1 (natE zero_isNat) (natE one_isNat) zero_lt_one.1 hge1)
  have hne : A \ TARSKI.upair a b ≠ ∅ := fun h => hne0 (h ▸ CARD_1.th27)
  obtain ⟨c, hc⟩ := XBOOLE_0.th7 hne
  have ⟨hcA, hcnot⟩ := (XBOOLE_0.def5 _ _ _).mp hc
  exact ⟨c, hcA, fun h => hcnot ((TARSKI.def2 a b c).mpr (Or.inl h)),
    fun h => hcnot ((TARSKI.def2 a b c).mpr (Or.inr h))⟩

/-! ## Linear Preorders and Linear Orders (`Def1`–`Def4`, registrations, `Th3`–`Th13`) -/

/-- `ARROW:def 1` — the set `LinPreorders A` of total transitive relations on `A`. -/
noncomputable def LinPreorders (A : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product A A)) fun R =>
    (∀ a b, a ∈ A → b ∈ A → TARSKI.pair a b ∈ R ∨ TARSKI.pair b a ∈ R) ∧
    (∀ a b c, a ∈ A → b ∈ A → c ∈ A → TARSKI.pair a b ∈ R → TARSKI.pair b c ∈ R → TARSKI.pair a c ∈ R)

theorem def1 {A R : TarskiSet.{u}} :
    R ∈ LinPreorders A ↔
      RELSET_1.isRelationOf R A A ∧
      (∀ a b, a ∈ A → b ∈ A → TARSKI.pair a b ∈ R ∨ TARSKI.pair b a ∈ R) ∧
      (∀ a b c, a ∈ A → b ∈ A → c ∈ A → TARSKI.pair a b ∈ R → TARSKI.pair b c ∈ R → TARSKI.pair a c ∈ R) := by
  unfold LinPreorders
  rw [AXIOMS.sep_iff, ZFMISC_1.def1]
  rfl

/-- Cluster registration: `LinPreorders A` is non-empty. -/
theorem reg_LinPreorders_nonEmpty (A : TarskiSet.{u}) : LinPreorders A ≠ ∅ := by
  intro h0
  have hmem : ZFMISC_1.product A A ∈ LinPreorders A :=
    def1.mpr ⟨fun _ hz => hz,
      fun a b ha hb => Or.inl (ZFMISC_1.th87.mpr ⟨ha, hb⟩),
      fun a _ c ha _ hc _ _ => ZFMISC_1.th87.mpr ⟨ha, hc⟩⟩
  rw [h0] at hmem
  exact (XBOOLE_0.empty_iff _).mp hmem

/-- `ARROW:def 2` — the subset `LinOrders A ⊆ LinPreorders A` of antisymmetric linear preorders. -/
noncomputable def LinOrders (A : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (LinPreorders A) fun R =>
    ∀ a b, a ∈ A → b ∈ A → TARSKI.pair a b ∈ R → TARSKI.pair b a ∈ R → a = b

theorem LinOrders_subset (A : TarskiSet.{u}) : LinOrders A ⊆ LinPreorders A :=
  fun _ hR => ((AXIOMS.sep_iff _ _ _).mp hR).1

theorem def2 {A R : TarskiSet.{u}} (hR : R ∈ LinPreorders A) :
    R ∈ LinOrders A ↔
      ∀ a b, a ∈ A → b ∈ A → TARSKI.pair a b ∈ R → TARSKI.pair b a ∈ R → a = b := by
  unfold LinOrders
  rw [AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun h => ⟨hR, h⟩⟩

/-- Existential registration: `connected for Order of A`. -/
theorem reg_connected_order (A : TarskiSet.{u}) :
    ∃ R : TarskiSet.{u}, ORDERS_1.isOrderOf R A ∧ RELAT_2.isConnected R := by
  obtain ⟨R', hwo⟩ := WELLORD2.th17 A
  let R := WELLORD1.restrict2 R' A
  have ⟨hfield, hRwo⟩ := WELLORD2.th16 hwo
  have hRel : RELSET_1.isRelationOf R A A := fun z hz => ((XBOOLE_0.def4 _ _ _).mp hz).2
  have hdom : RELAT_1.dom R = A := by
    apply TARSKI.th1; intro a
    constructor
    · intro ha
      obtain ⟨y, hy⟩ := (RELAT_1.dom_iff R a).mp ha
      exact (ZFMISC_1.th87.mp (hRel _ hy)).1
    · intro ha
      have hrf : RELAT_2.isReflexiveIn R' A := hwo.1
      have haa : TARSKI.pair a a ∈ R' := hrf a ha
      have haaR : TARSKI.pair a a ∈ R :=
        (XBOOLE_0.def4 _ _ _).mpr ⟨haa, ZFMISC_1.th87.mpr ⟨ha, ha⟩⟩
      exact (RELAT_1.dom_iff R a).mpr ⟨a, haaR⟩
  have htot : PARTFUN1.isTotal R A := hdom
  exact ⟨R, ⟨hRel, htot, hRwo.1, hRwo.2.2.1, hRwo.2.1⟩, hRwo.2.2.2.1⟩

/-- `ARROW:def 3` — redefinition: `R ∈ LinOrders A ↔ R is connected Order of A`. -/
theorem def3 {A R : TarskiSet.{u}} :
    R ∈ LinOrders A ↔ ORDERS_1.isOrderOf R A ∧ RELAT_2.isConnected R := by
  constructor
  · intro hR
    have hLp : R ∈ LinPreorders A := LinOrders_subset A _ hR
    have ⟨hRel, htotP, htransP⟩ := def1.mp hLp
    have hantiP := (def2 hLp).mp hR
    have hdom : RELAT_1.dom R = A := by
      apply TARSKI.th1; intro a; constructor
      · intro ha; obtain ⟨y, hy⟩ := (RELAT_1.dom_iff R a).mp ha
        exact (ZFMISC_1.th87.mp (hRel _ hy)).1
      · intro ha
        have haa : TARSKI.pair a a ∈ R := by rcases htotP a a ha ha with h | h <;> exact h
        exact (RELAT_1.dom_iff R a).mpr ⟨a, haa⟩
    have hrng : RELAT_1.rng R = A := by
      apply TARSKI.th1; intro a; constructor
      · intro ha; obtain ⟨x, hx⟩ := (RELAT_1.rng_iff R a).mp ha
        exact (ZFMISC_1.th87.mp (hRel _ hx)).2
      · intro ha
        have haa : TARSKI.pair a a ∈ R := by rcases htotP a a ha ha with h | h <;> exact h
        exact (RELAT_1.rng_iff R a).mpr ⟨a, haa⟩
    have hfield : RELAT_1.field R = A := by
      change RELAT_1.dom R ∪ RELAT_1.rng R = A
      rw [hdom, hrng]
      apply TARSKI.th1; intro x; rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim id id, Or.inl⟩
    have hrefl : RELAT_2.isReflexive R := by
      rw [RELAT_2.def9, hfield]
      intro a ha; rcases htotP a a ha ha with h | h <;> exact h
    have htrans : RELAT_2.isTransitive R := by
      rw [RELAT_2.def16, hfield]
      intro a b c ha hb hc hab hbc; exact htransP a b c ha hb hc hab hbc
    have hanti : RELAT_2.isAntisymmetric R := by
      rw [RELAT_2.def12, hfield]
      intro a b ha hb hab hba; exact hantiP a b ha hb hab hba
    have hconn : RELAT_2.isConnected R := by
      rw [RELAT_2.def14, hfield]
      intro a b ha hb _; exact htotP a b ha hb
    exact ⟨⟨hRel, hdom, hrefl, hanti, htrans⟩, hconn⟩
  · rintro ⟨hOrd, hconn⟩
    have hRel : RELSET_1.isRelationOf R A A := hOrd.1
    have hdom : RELAT_1.dom R = A := hOrd.2.1
    have hfield : RELAT_1.field R = A := by
      apply TARSKI.th1; intro x; constructor
      · intro hx
        rcases (XBOOLE_0.def3 _ _ _).mp hx with hd | hr
        · exact hdom ▸ hd
        · obtain ⟨a, ha⟩ := (RELAT_1.rng_iff R x).mp hr
          exact (ZFMISC_1.th87.mp (hRel _ ha)).2
      · intro hx; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (hdom.symm ▸ hx))
    have hreflIn : RELAT_2.isReflexiveIn R A := hfield ▸ (RELAT_2.def9 R).mp hOrd.2.2.1
    have hconnIn : RELAT_2.isConnectedIn R A := hfield ▸ (RELAT_2.def14 R).mp hconn
    have hLp : R ∈ LinPreorders A := def1.mpr ⟨hRel,
      fun a b ha hb => by
        by_cases heq : a = b
        · subst heq; exact Or.inl (hreflIn a ha)
        · exact hconnIn a b ha hb heq,
      fun a b c ha hb hc hab hbc => ORDERS_1.th5 hOrd ha hb hc hab hbc⟩
    exact (def2 hLp).mpr fun a b ha hb hab hba => ORDERS_1.th4 hOrd ha hb hab hba

/-- Cluster registration: `LinOrders A` is non-empty. -/
theorem reg_LinOrders_nonEmpty (A : TarskiSet.{u}) : LinOrders A ≠ ∅ := by
  intro h0
  obtain ⟨R, hOrd, hconn⟩ := reg_connected_order A
  have hmem : R ∈ LinOrders A := def3.mpr ⟨hOrd, hconn⟩
  rw [h0] at hmem
  exact (XBOOLE_0.empty_iff _).mp hmem

/-- Cluster registrations: elements of `LinPreorders A` and `LinOrders A` are relations. -/
theorem reg_LinPreorders_relLike {A R : TarskiSet.{u}} (hR : R ∈ LinPreorders A) :
    RELAT_1.isRelation R :=
  fun z hz => by
    obtain ⟨a, b, _, _, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp ((def1.mp hR).1 z hz)
    exact ⟨a, b, rfl⟩

theorem reg_LinOrders_relLike {A R : TarskiSet.{u}} (hR : R ∈ LinOrders A) :
    RELAT_1.isRelation R :=
  reg_LinPreorders_relLike (LinOrders_subset A _ hR)

/-- `ARROW:def 4` — `a <=_o, b` means `[a, b] ∈ o`. -/
def leRel (o a b : TarskiSet.{u}) : Prop := TARSKI.pair a b ∈ o

/-- Synonym `b >=_o, a` for `a <=_o, b`. -/
def geRel (o b a : TarskiSet.{u}) : Prop := leRel o a b

/-- Antonym `a <_o, b` for `b <=_o, a` (i.e. `¬ (b <=_o, a)`). -/
def ltRel (o a b : TarskiSet.{u}) : Prop := ¬ leRel o b a

/-- Antonym `a >_o, b` for `a <=_o, b` (i.e. `¬ (a <=_o, b)`). -/
def gtRel (o a b : TarskiSet.{u}) : Prop := ¬ leRel o a b

theorem def4 (o a b : TarskiSet.{u}) : leRel o a b ↔ TARSKI.pair a b ∈ o := Iff.rfl

/-- `ARROW:3` — `a <=_o, a`. -/
theorem th3 {A o a : TarskiSet.{u}} (ho : o ∈ LinPreorders A) (ha : a ∈ A) :
    leRel o a a := by
  rcases (def1.mp ho).2.1 a a ha ha with h | h <;> exact h

/-- `ARROW:4` — `a <=_o, b ∨ b <=_o, a`. -/
theorem th4 {A o a b : TarskiSet.{u}} (ho : o ∈ LinPreorders A) (ha : a ∈ A) (hb : b ∈ A) :
    leRel o a b ∨ leRel o b a :=
  (def1.mp ho).2.1 a b ha hb

/-- `ARROW:5` — `(a <=_o, b ∨ a <_o, b) ∧ (b <=_o, c ∨ b <_o, c) → a <=_o, c`. -/
theorem th5 {A o a b c : TarskiSet.{u}} (ho : o ∈ LinPreorders A)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (h1 : leRel o a b ∨ ltRel o a b) (h2 : leRel o b c ∨ ltRel o b c) :
    leRel o a c := by
  have hab : leRel o a b := h1.elim id (fun hlt => (th4 ho ha hb).resolve_right hlt)
  have hbc : leRel o b c := h2.elim id (fun hlt => (th4 ho hb hc).resolve_right hlt)
  exact (def1.mp ho).2.2 a b c ha hb hc hab hbc

private theorem lt_trans_o {A o a b c : TarskiSet.{u}} (ho : o ∈ LinPreorders A)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : ltRel o a b) (hbc : ltRel o b c) : ltRel o a c := by
  intro hca
  have hba : leRel o b a := th5 ho hb hc ha (Or.inr hbc) (Or.inl hca)
  exact hab hba

private theorem le_of_lt_o {A o a b : TarskiSet.{u}} (ho : o ∈ LinPreorders A)
    (ha : a ∈ A) (hb : b ∈ A) (hab : ltRel o a b) : leRel o a b :=
  (th4 ho ha hb).resolve_right hab

private theorem not_lt_of_lt_o {A o a b : TarskiSet.{u}} (ho : o ∈ LinPreorders A)
    (ha : a ∈ A) (hb : b ∈ A) (hab : ltRel o a b) : ¬ ltRel o b a :=
  fun hba => hba (le_of_lt_o ho ha hb hab)

/-- `ARROW:6` — for linear orders, `a <=_o, b ∧ b <=_o, a → a = b`. -/
theorem th6 {A o a b : TarskiSet.{u}} (ho : o ∈ LinOrders A)
    (ha : a ∈ A) (hb : b ∈ A) (hab : leRel o a b) (hba : leRel o b a) : a = b :=
  (def2 (LinOrders_subset A _ ho)).mp ho a b ha hb hab hba

/-- `ARROW:7` — for pairwise distinct `a, b, c ∈ A`, `∃ o ∈ LinPreorders A, a <_o, b ∧ b <_o, c`. -/
theorem th7 {A a b c : TarskiSet.{u}} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ o, o ∈ LinPreorders A ∧ ltRel o a b ∧ ltRel o b c := by
  obtain ⟨R, hRel, hR⟩ := mkRel A fun x y => x = a ∨ y = c ∨ (x ≠ c ∧ y ≠ a)
  have hLp : R ∈ LinPreorders A := def1.mpr ⟨hRel,
    fun x y hx hy => by
      rw [hR x y hx hy, hR y x hy hx]
      by_cases hxa : x = a; · exact Or.inl (Or.inl hxa)
      by_cases hxc : x = c; · exact Or.inr (Or.inr (Or.inl hxc))
      by_cases hya : y = a; · exact Or.inr (Or.inl hya)
      exact Or.inl (Or.inr (Or.inr ⟨hxc, hya⟩)),
    fun x y z hx hy hz hxy hyz => by
      rw [hR x y hx hy] at hxy
      rw [hR y z hy hz] at hyz
      rw [hR x z hx hz]
      by_cases hxa : x = a; · exact Or.inl hxa
      by_cases hzc : z = c; · exact Or.inr (Or.inl hzc)
      by_cases hxc : x = c
      · rcases hxy with h | h | ⟨h, _⟩
        · exact absurd (hxc.symm.trans h) hac.symm
        · subst h; rcases hyz with h | h | ⟨h, _⟩
          · exact absurd h hac.symm
          · exact Or.inr (Or.inl h)
          · exact absurd rfl h
        · exact absurd hxc h
      · by_cases hza : z = a
        · subst hza
          rcases hyz with h | h | ⟨_, h⟩
          · subst h; rcases hxy with h | h | ⟨_, h⟩
            · exact Or.inl h
            · exact absurd h hac
            · exact absurd rfl h
          · exact absurd h hac
          · exact absurd rfl h
        · exact Or.inr (Or.inr ⟨hxc, hza⟩)⟩
  refine ⟨R, hLp, ?_, ?_⟩
  · intro hba
    rcases (hR b a hb ha).mp hba with h | h | ⟨_, h⟩
    · exact hab h.symm
    · exact hac h
    · exact h rfl
  · intro hcb
    rcases (hR c b hc hb).mp hcb with h | h | ⟨h, _⟩
    · exact hac h.symm
    · exact hbc h
    · exact h rfl

/-- `ARROW:8` — `∃ o ∈ LinPreorders A, ∀ a ≠ b, b <_o, a` (place `b` strictly at the bottom). -/
theorem th8 {A b : TarskiSet.{u}} (hb : b ∈ A) :
    ∃ o, o ∈ LinPreorders A ∧ ∀ a, a ∈ A → a ≠ b → ltRel o b a := by
  obtain ⟨R, hRel, hR⟩ := mkRel A fun x y => x = b ∨ y ≠ b
  have hLp : R ∈ LinPreorders A := def1.mpr ⟨hRel,
    fun x y hx hy => by
      rw [hR x y hx hy, hR y x hy hx]
      by_cases h : y = b; · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h),
    fun x y z hx hy hz hxy hyz => by
      rw [hR x y hx hy] at hxy; rw [hR y z hy hz] at hyz; rw [hR x z hx hz]
      rcases hxy with rfl | h1
      · exact Or.inl rfl
      · rcases hyz with rfl | h2
        · exact absurd rfl h1
        · exact Or.inr h2⟩
  refine ⟨R, hLp, fun a ha hab h => ?_⟩
  rcases (hR a b ha hb).mp h with h1 | h2
  · exact hab h1
  · exact h2 rfl

/-- `ARROW:9` — `∃ o ∈ LinPreorders A, ∀ a ≠ b, a <_o, b` (place `b` strictly at the top). -/
theorem th9 {A b : TarskiSet.{u}} (hb : b ∈ A) :
    ∃ o, o ∈ LinPreorders A ∧ ∀ a, a ∈ A → a ≠ b → ltRel o a b := by
  obtain ⟨R, hRel, hR⟩ := mkRel A fun x y => x ≠ b ∨ y = b
  have hLp : R ∈ LinPreorders A := def1.mpr ⟨hRel,
    fun x y hx hy => by
      rw [hR x y hx hy, hR y x hy hx]
      by_cases h : x = b; · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inl h),
    fun x y z hx hy hz hxy hyz => by
      rw [hR x y hx hy] at hxy; rw [hR y z hy hz] at hyz; rw [hR x z hx hz]
      rcases hyz with h1 | rfl
      · rcases hxy with h2 | rfl
        · exact Or.inl h2
        · exact absurd rfl h1
      · exact Or.inr rfl⟩
  refine ⟨R, hLp, fun a ha hab h => ?_⟩
  rcases (hR b a hb ha).mp h with h1 | h2
  · exact h1 rfl
  · exact hab h2

/-- `ARROW:10` — move `a` strictly to the bottom while preserving the relative order of `b, c`. -/
theorem th10 {A o' a b c : TarskiSet.{u}} (ho' : o' ∈ LinPreorders A)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hab : a ≠ b) (hac : a ≠ c) :
    ∃ o, o ∈ LinPreorders A ∧ ltRel o a b ∧ ltRel o a c ∧
      (ltRel o b c ↔ ltRel o' b c) ∧ (ltRel o c b ↔ ltRel o' c b) := by
  obtain ⟨R, hRel, hR⟩ := mkRel A fun x y => x = a ∨ (y ≠ a ∧ leRel o' x y)
  have hLp : R ∈ LinPreorders A := def1.mpr ⟨hRel,
    fun x y hx hy => by
      rw [hR x y hx hy, hR y x hy hx]
      by_cases hxa : x = a; · exact Or.inl (Or.inl hxa)
      by_cases hya : y = a; · exact Or.inr (Or.inl hya)
      rcases th4 ho' hx hy with h | h
      · exact Or.inl (Or.inr ⟨hya, h⟩)
      · exact Or.inr (Or.inr ⟨hxa, h⟩),
    fun x y z hx hy hz hxy hyz => by
      rw [hR x y hx hy] at hxy; rw [hR y z hy hz] at hyz; rw [hR x z hx hz]
      rcases hxy with rfl | ⟨hya, hle1⟩
      · exact Or.inl rfl
      · rcases hyz with rfl | ⟨hza, hle2⟩
        · exact absurd rfl hya
        · exact Or.inr ⟨hza, th5 ho' hx hy hz (Or.inl hle1) (Or.inl hle2)⟩⟩
  refine ⟨R, hLp, ?_, ?_, ?_, ?_⟩
  · intro h; rcases (hR b a hb ha).mp h with h1 | ⟨h2, _⟩
    · exact hab h1.symm
    · exact h2 rfl
  · intro h; rcases (hR c a hc ha).mp h with h1 | ⟨h2, _⟩
    · exact hac h1.symm
    · exact h2 rfl
  · constructor <;> intro h h'
    · exact h ((hR c b hc hb).mpr (Or.inr ⟨hab.symm, h'⟩))
    · rcases (hR c b hc hb).mp h' with h1 | ⟨_, h2⟩
      · exact hac h1.symm
      · exact h h2
  · constructor <;> intro h h'
    · exact h ((hR b c hb hc).mpr (Or.inr ⟨hac.symm, h'⟩))
    · rcases (hR b c hb hc).mp h' with h1 | ⟨_, h2⟩
      · exact hab h1.symm
      · exact h h2

/-- `ARROW:11` — move `a` strictly to the top while preserving the relative order of `b, c`. -/
theorem th11 {A o' a b c : TarskiSet.{u}} (ho' : o' ∈ LinPreorders A)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hab : a ≠ b) (hac : a ≠ c) :
    ∃ o, o ∈ LinPreorders A ∧ ltRel o b a ∧ ltRel o c a ∧
      (ltRel o b c ↔ ltRel o' b c) ∧ (ltRel o c b ↔ ltRel o' c b) := by
  obtain ⟨R, hRel, hR⟩ := mkRel A fun x y => y = a ∨ (x ≠ a ∧ leRel o' x y)
  have hLp : R ∈ LinPreorders A := def1.mpr ⟨hRel,
    fun x y hx hy => by
      rw [hR x y hx hy, hR y x hy hx]
      by_cases hxa : x = a; · exact Or.inr (Or.inl hxa)
      by_cases hya : y = a; · exact Or.inl (Or.inl hya)
      rcases th4 ho' hx hy with h | h
      · exact Or.inl (Or.inr ⟨hxa, h⟩)
      · exact Or.inr (Or.inr ⟨hya, h⟩),
    fun x y z hx hy hz hxy hyz => by
      rw [hR x y hx hy] at hxy; rw [hR y z hy hz] at hyz; rw [hR x z hx hz]
      rcases hyz with rfl | ⟨hya, hle2⟩
      · exact Or.inl rfl
      · rcases hxy with rfl | ⟨hxa, hle1⟩
        · exact absurd rfl hya
        · exact Or.inr ⟨hxa, th5 ho' hx hy hz (Or.inl hle1) (Or.inl hle2)⟩⟩
  refine ⟨R, hLp, ?_, ?_, ?_, ?_⟩
  · intro h; rcases (hR a b ha hb).mp h with h1 | ⟨h2, _⟩
    · exact hab h1.symm
    · exact h2 rfl
  · intro h; rcases (hR a c ha hc).mp h with h1 | ⟨h2, _⟩
    · exact hac h1.symm
    · exact h2 rfl
  · constructor <;> intro h h'
    · exact h ((hR c b hc hb).mpr (Or.inr ⟨hac.symm, h'⟩))
    · rcases (hR c b hc hb).mp h' with h1 | ⟨_, h2⟩
      · exact hab h1.symm
      · exact h h2
  · constructor <;> intro h h'
    · exact h ((hR b c hb hc).mpr (Or.inr ⟨hab.symm, h'⟩))
    · rcases (hR b c hb hc).mp h' with h1 | ⟨_, h2⟩
      · exact hac h1.symm
      · exact h h2

/-- `ARROW:12` — for linear orders, `(a <_o b ↔ a <_o' b) ∧ (b <_o a ↔ b <_o' a) ↔ (a <_o b ↔ a <_o' b)`. -/
theorem th12 {A o o' a b : TarskiSet.{u}}
    (ho : o ∈ LinOrders A) (ho' : o' ∈ LinOrders A) (ha : a ∈ A) (hb : b ∈ A) :
    ((ltRel o a b ↔ ltRel o' a b) ∧ (ltRel o b a ↔ ltRel o' b a)) ↔
      (ltRel o a b ↔ ltRel o' a b) := by
  have hoP := LinOrders_subset A _ ho
  have ho'P := LinOrders_subset A _ ho'
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  by_cases hab : a = b
  · subst hab
    exact ⟨fun h1 => absurd (th3 hoP ha) h1, fun h1 => absurd (th3 ho'P ha) h1⟩
  · constructor <;> intro hlt
    · have hnot : ¬ ltRel o a b := not_lt_of_lt_o hoP hb ha hlt
      have hnot' : ¬ ltRel o' a b := fun h1 => hnot (h.mpr h1)
      -- ¬ ltRel o' a b means leRel o' b a; since a ≠ b and o' is linear order, ¬ leRel o' a b
      intro hle'
      exact hab (th6 ho' ha hb hle' (Classical.byContradiction hnot'))
    · have hnot' : ¬ ltRel o' a b := not_lt_of_lt_o ho'P hb ha hlt
      have hnot : ¬ ltRel o a b := fun h1 => hnot' (h.mp h1)
      intro hle
      exact hab (th6 ho ha hb hle (Classical.byContradiction hnot))

/-- `ARROW:13` — if `o` is a linear order and `o'` is a linear preorder, then
    `(∀ a b, a <_o b → a <_o' b) ↔ (∀ a b, a <_o b ↔ a <_o' b)`. -/
theorem th13 {A o o' : TarskiSet.{u}} (ho : o ∈ LinOrders A) (ho' : o' ∈ LinPreorders A) :
    (∀ a b, a ∈ A → b ∈ A → ltRel o a b → ltRel o' a b) ↔
      (∀ a b, a ∈ A → b ∈ A → (ltRel o a b ↔ ltRel o' a b)) := by
  have hoP := LinOrders_subset A _ ho
  refine ⟨fun h a b ha hb => ?_, fun h a b ha hb hlt => (h a b ha hb).mp hlt⟩
  by_cases hab : ltRel o a b
  · exact ⟨fun _ => h a b ha hb hab, fun _ => hab⟩
  · by_cases heq : a = b
    · subst heq
      exact ⟨fun h1 => absurd (th3 hoP ha) h1, fun h1 => absurd (th3 ho' ha) h1⟩
    · have hba : ltRel o b a := fun hle => heq (th6 ho ha hb hle (Classical.byContradiction hab))
      have hba' : ltRel o' b a := h b a hb ha hba
      exact ⟨fun h1 => absurd h1 hab, fun h1 => absurd h1 (not_lt_of_lt_o ho' hb ha hba')⟩

/-! ## Arrow's Impossibility Theorem (`Th14`–`Th15`) -/

/-- `ARROW:14` — Arrow's Impossibility Theorem for linear preorders (weak orders). -/
theorem th14 {A N f : TarskiSet.{u}}
    (hAfin : FINSET_1.isFinite A) (hAne : A ≠ ∅)
    (hNfin : FINSET_1.isFinite N) (_hNne : N ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f (FUNCT_2.Funcs N (LinPreorders A)) (LinPreorders A))
    (hUnan : ∀ p a b, p ∈ FUNCT_2.Funcs N (LinPreorders A) → a ∈ A → b ∈ A →
      (∀ i, i ∈ N → ltRel (FUNCT_1.apply p i) a b) → ltRel (FUNCT_1.apply f p) a b)
    (hIIA : ∀ p p' a b, p ∈ FUNCT_2.Funcs N (LinPreorders A) → p' ∈ FUNCT_2.Funcs N (LinPreorders A) →
      a ∈ A → b ∈ A →
      (∀ i, i ∈ N → (ltRel (FUNCT_1.apply p i) a b ↔ ltRel (FUNCT_1.apply p' i) a b) ∧
                     (ltRel (FUNCT_1.apply p i) b a ↔ ltRel (FUNCT_1.apply p' i) b a)) →
      (ltRel (FUNCT_1.apply f p) a b ↔ ltRel (FUNCT_1.apply f p') a b))
    (hcard : (XCMPLX_1.two +ᶜ FUNCT_3.one) ≤ᵉ CARD_1.card A) :
    ∃ n, n ∈ N ∧ ∀ p a b, p ∈ FUNCT_2.Funcs N (LinPreorders A) → a ∈ A → b ∈ A →
      ltRel (FUNCT_1.apply p n) a b → ltRel (FUNCT_1.apply f p) a b := by
  have hLpNe : LinPreorders A ≠ ∅ := reg_LinPreorders_nonEmpty A
  have hfMem : ∀ p, p ∈ FUNCT_2.Funcs N (LinPreorders A) → FUNCT_1.apply f p ∈ LinPreorders A :=
    fun p hp => FUNCT_2.th5 hf hLpNe hp
  let extreme (o b : TarskiSet.{u}) : Prop :=
    (∀ a, a ∈ A → a ≠ b → ltRel o b a) ∨ (∀ a, a ∈ A → a ≠ b → ltRel o a b)
  -- Step A4: Extremal Lemma
  have hA4 : ∀ p b, p ∈ FUNCT_2.Funcs N (LinPreorders A) → b ∈ A →
      (∀ i, i ∈ N → extreme (FUNCT_1.apply p i) b) → extreme (FUNCT_1.apply f p) b := by
    intro p b hp hb hext
    apply Classical.byContradiction; intro hnot
    have hnot1 : ¬ (∀ a, a ∈ A → a ≠ b → ltRel (FUNCT_1.apply f p) b a) := fun h => hnot (Or.inl h)
    have hnot2 : ¬ (∀ c, c ∈ A → c ≠ b → ltRel (FUNCT_1.apply f p) c b) := fun h => hnot (Or.inr h)
    have hEx1 : ∃ a', a' ∈ A ∧ a' ≠ b ∧ leRel (FUNCT_1.apply f p) a' b := by
      apply Classical.byContradiction; intro h; apply hnot1; intro a ha hab hle; exact h ⟨a, ha, hab, hle⟩
    have hEx2 : ∃ c', c' ∈ A ∧ b ≠ c' ∧ leRel (FUNCT_1.apply f p) b c' := by
      apply Classical.byContradiction; intro h; apply hnot2; intro c hc hcb hle; exact h ⟨c, hc, hcb.symm, hle⟩
    obtain ⟨a', ha', ha'b, ha'le⟩ := hEx1
    obtain ⟨c', hc', hbc', hc'le⟩ := hEx2
    have hExAC : ∃ a c, a ∈ A ∧ c ∈ A ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        leRel (FUNCT_1.apply f p) a b ∧ leRel (FUNCT_1.apply f p) b c := by
      by_cases hac : a' ≠ c'
      · exact ⟨a', c', ha', hc', ha'b, hbc', hac, ha'le, hc'le⟩
      · have hEq : a' = c' := Classical.not_not.mp hac
        obtain ⟨d, hd, hdb, hda'⟩ := th2 hAfin hcard hb ha'
        rcases th4 (hfMem p hp) hd hb with hdle | hble
        · exact ⟨d, c', hd, hc', hdb, hbc', hEq ▸ hda', hdle, hc'le⟩
        · exact ⟨a', d, ha', hd, ha'b, hdb.symm, hda'.symm, ha'le, hble⟩
    obtain ⟨a, c, ha, hc, hab, hbc, hac, hable, hbcle⟩ := hExAC
    obtain ⟨p', hp', hp'spec⟩ := mkFuncs hLpNe
      (fun i o => (ltRel (FUNCT_1.apply p i) a b ↔ ltRel o a b) ∧
                  (ltRel (FUNCT_1.apply p i) b a ↔ ltRel o b a) ∧
                  (ltRel (FUNCT_1.apply p i) b c ↔ ltRel o b c) ∧
                  (ltRel (FUNCT_1.apply p i) c b ↔ ltRel o c b) ∧
                  ltRel o c a)
      (fun i hi => by
        have hpi := funcs_mem_apply hp hi
        rcases hext i hi with hbot | htop
        · have hba := hbot a ha hab
          have hbc' := hbot c hc hbc.symm
          obtain ⟨o, ho, hobc, hoca⟩ := th7 hb hc ha hbc hac.symm hab.symm
          have hoba := lt_trans_o ho hb hc ha hobc hoca
          exact ⟨o, ho,
            ⟨fun h => absurd h (not_lt_of_lt_o hpi hb ha hba), fun h => absurd h (not_lt_of_lt_o ho hb ha hoba)⟩,
            ⟨fun _ => hoba, fun _ => hba⟩,
            ⟨fun _ => hobc, fun _ => hbc'⟩,
            ⟨fun h => absurd h (not_lt_of_lt_o hpi hb hc hbc'), fun h => absurd h (not_lt_of_lt_o ho hb hc hobc)⟩,
            hoca⟩
        · have hab' := htop a ha hab
          have hcb := htop c hc hbc.symm
          obtain ⟨o, ho, hoca, hoab⟩ := th7 hc ha hb hac.symm hab hbc.symm
          have hocb := lt_trans_o ho hc ha hb hoca hoab
          exact ⟨o, ho,
            ⟨fun _ => hoab, fun _ => hab'⟩,
            ⟨fun h => absurd h (not_lt_of_lt_o hpi ha hb hab'), fun h => absurd h (not_lt_of_lt_o ho ha hb hoab)⟩,
            ⟨fun h => absurd h (not_lt_of_lt_o hpi hc hb hcb), fun h => absurd h (not_lt_of_lt_o ho hc hb hocb)⟩,
            ⟨fun _ => hocb, fun _ => hcb⟩,
            hoca⟩)
    have hfp'ab : leRel (FUNCT_1.apply f p') a b := by
      have hiff := hIIA p p' b a hp hp' hb ha fun i hi => ⟨(hp'spec i hi).2.1, (hp'spec i hi).1⟩
      exact Classical.byContradiction fun h => hiff.mpr h hable
    have hfp'bc : leRel (FUNCT_1.apply f p') b c := by
      have hiff := hIIA p p' c b hp hp' hc hb fun i hi => ⟨(hp'spec i hi).2.2.2.1, (hp'spec i hi).2.2.1⟩
      exact Classical.byContradiction fun h => hiff.mpr h hbcle
    have hfp'ac : leRel (FUNCT_1.apply f p') a c :=
      th5 (hfMem p' hp') ha hb hc (Or.inl hfp'ab) (Or.inl hfp'bc)
    have hfp'ca : ltRel (FUNCT_1.apply f p') c a := hUnan p' c a hp' hc ha fun i hi => (hp'spec i hi).2.2.2.2
    exact hfp'ca hfp'ac
  -- Step A24: Pivotal voter for each b ∈ A
  have hA24 : ∀ b, b ∈ A → ∃ nb pI pII, nb ∈ N ∧
      pI ∈ FUNCT_2.Funcs N (LinPreorders A) ∧ pII ∈ FUNCT_2.Funcs N (LinPreorders A) ∧
      (∀ i, i ∈ N → i ≠ nb → FUNCT_1.apply pI i = FUNCT_1.apply pII i) ∧
      (∀ i, i ∈ N → extreme (FUNCT_1.apply pI i) b) ∧
      (∀ i, i ∈ N → extreme (FUNCT_1.apply pII i) b) ∧
      (∀ a, a ∈ A → a ≠ b → ltRel (FUNCT_1.apply pI nb) b a) ∧
      (∀ a, a ∈ A → a ≠ b → ltRel (FUNCT_1.apply pII nb) a b) ∧
      (∀ a, a ∈ A → a ≠ b → ltRel (FUNCT_1.apply f pI) b a) ∧
      (∀ a, a ∈ A → a ≠ b → ltRel (FUNCT_1.apply f pII) a b) := by
    obtain ⟨t, ht, htrng, ht11⟩ := FINSEQ_4.th58 hNfin
    have htLenNat : isNatural (FINSEQ_1.len t) := FINSEQ_1.len_isNatural ht
    have hdomt : RELAT_1.dom t = FINSEQ_1.Seg (FINSEQ_1.len t) := (FINSEQ_1.def3 ht).symm
    intro b hb
    obtain ⟨oI, hoI, hoIspec⟩ := th8 hb
    obtain ⟨oII, hoII, hoIIspec⟩ := th9 hb
    have hA29 : ∀ k0, isNatural k0 → ∃ p, p ∈ FUNCT_2.Funcs N (LinPreorders A) ∧
        (∀ k, k ∈ RELAT_1.dom t → k <ᵉ k0 → FUNCT_1.apply p (FUNCT_1.apply t k) = oII) ∧
        (∀ k, k ∈ RELAT_1.dom t → k0 ≤ᵉ k → FUNCT_1.apply p (FUNCT_1.apply t k) = oI) := by
      intro k0 hk0
      obtain ⟨p, hp, hpspec⟩ := mkFuncs hLpNe
        (fun i o => ∃ k, k ∈ RELAT_1.dom t ∧ i = FUNCT_1.apply t k ∧
          (k <ᵉ k0 → o = oII) ∧ (k0 ≤ᵉ k → o = oI))
        (fun i hi => by
          obtain ⟨k, hk, hik⟩ := (FUNCT_1.def3 ht.1.2).mp (by rwa [htrng])
          have hkNat : isNatural k := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT ht k hk)
          rcases XXREAL_0.le_connected (natE hk0) (natE hkNat) with hle | hle
          · exact ⟨oI, hoI, k, hk, hik,
              fun hlt => absurd (XXREAL_0.th1 (natE hkNat) (natE hk0) hlt.1 hle) hlt.2,
              fun _ => rfl⟩
          · by_cases heq : k = k0
            · exact ⟨oI, hoI, k, hk, hik,
                fun hlt => absurd heq hlt.2, fun _ => rfl⟩
            · exact ⟨oII, hoII, k, hk, hik,
                fun _ => rfl, fun hge => absurd (XXREAL_0.th1 (natE hkNat) (natE hk0) hle hge) heq⟩)
      refine ⟨p, hp, ?_, ?_⟩
      · intro k hk hlt
        have htk : FUNCT_1.apply t k ∈ N := htrng ▸ (FUNCT_1.def3 ht.1.2).mpr ⟨k, hk, rfl⟩
        obtain ⟨k', hk', heq, h1, _⟩ := hpspec (FUNCT_1.apply t k) htk
        have hkk' : k = k' := ht11 k k' hk hk' heq
        exact h1 (hkk' ▸ hlt)
      · intro k hk hge
        have htk : FUNCT_1.apply t k ∈ N := htrng ▸ (FUNCT_1.def3 ht.1.2).mpr ⟨k, hk, rfl⟩
        obtain ⟨k', hk', heq, _, h2⟩ := hpspec (FUNCT_1.apply t k) htk
        have hkk' : k = k' := ht11 k k' hk hk' heq
        exact h2 (hkk' ▸ hge)
    let Q (k0 : TarskiSet.{u}) : Prop :=
      ∀ p, p ∈ FUNCT_2.Funcs N (LinPreorders A) →
        (∀ k, k ∈ RELAT_1.dom t → k <ᵉ k0 → FUNCT_1.apply p (FUNCT_1.apply t k) = oII) →
        (∀ k, k ∈ RELAT_1.dom t → k0 ≤ᵉ k → FUNCT_1.apply p (FUNCT_1.apply t k) = oI) →
        ∀ a, a ∈ A → a ≠ b → ltRel (FUNCT_1.apply f p) a b
    let kII' := FINSEQ_1.len t +ᶜ FUNCT_3.one
    have hkII'Nat : isNatural kII' := NAT_1.add_isNatural htLenNat one_isNat
    have hA40 : Q kII' := by
      intro p hp hlt _ a ha hab
      refine hUnan p a b hp ha hb fun i hi => ?_
      obtain ⟨k, hk, hik⟩ := (FUNCT_1.def3 ht.1.2).mp (by rwa [htrng])
      have hkNat : isNatural k := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT ht k hk)
      have hkLen : k ≤ᵉ FINSEQ_1.len t := ((FINSEQ_1.th1 hkNat).mp (hdomt ▸ hk)).2
      have hkLt : k <ᵉ kII' := (NAT_1.th13 hkNat htLenNat).mpr hkLen
      rw [hik, hlt k hk hkLt]
      exact hoIIspec a ha hab
    obtain ⟨kII, hkIINat, hQkII, hkIImin⟩ := nat_min Q ⟨kII', hkII'Nat, hA40⟩
    obtain ⟨pII, hpII, hpIIlt, hpIIge⟩ := hA29 kII hkIINat
    have hA49 : FUNCT_3.one <ᵉ kII := by
      apply Classical.byContradiction; intro hnot
      have hle1 : kII ≤ᵉ FUNCT_3.one := by
        rcases XXREAL_0.le_connected (natE hkIINat) (natE one_isNat) with h | h
        · exact h
        · by_cases heq : FUNCT_3.one = kII
          · rw [← heq]; exact XXREAL_0.le_refl (natE one_isNat)
          · exact absurd ⟨h, heq⟩ hnot
      have hcard2 : XCMPLX_1.two ≤ᵉ CARD_1.card A :=
        XXREAL_0.th2 (natE two_isNat) (natE three_isNat) (natE (card_isNat hAfin)) two_lt_three.1 hcard
      obtain ⟨a, ha, hab⟩ := th1 hAfin hcard2 hb
      have hUn : ∀ i, i ∈ N → ltRel (FUNCT_1.apply pII i) b a := by
        intro i hi
        obtain ⟨k, hk, hik⟩ := (FUNCT_1.def3 ht.1.2).mp (by rwa [htrng])
        have hkNat : isNatural k := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT ht k hk)
        have h1k : FUNCT_3.one ≤ᵉ k := ((FINSEQ_1.th1 hkNat).mp (hdomt ▸ hk)).1
        rw [hik, hpIIge k hk (XXREAL_0.th2 (natE hkIINat) (natE one_isNat) (natE hkNat) hle1 h1k)]
        exact hoIspec a ha hab
      have h1 : ltRel (FUNCT_1.apply f pII) a b := hQkII pII hpII hpIIlt hpIIge a ha hab
      have h2 : ltRel (FUNCT_1.apply f pII) b a := hUnan pII b a hpII hb ha hUn
      exact not_lt_of_lt_o (hfMem pII hpII) ha hb h1 h2
    let kI := kII -ᶜ FUNCT_3.one
    have hkINat : isNatural kI := by
      have hge0 : (∅ : TarskiSet.{u}) ≤ᵉ (kII -ᶜ FUNCT_3.one) := by
        have h := (XREAL_1.th9 (natR one_isNat) (natR hkIINat) (natR one_isNat)).mp hA49.1
        rwa [XCMPLX_1.th14 (natC one_isNat)] at h
      exact (ORDINAL1.def12 _).mpr (INT_1.th3 (INT_1.sub_isInteger (INT_1.natural_isInteger hkIINat) (INT_1.natural_isInteger one_isNat)) hge0)
    have hA56 : kII = kI +ᶜ FUNCT_3.one := XCMPLX_1.th27 (natC hkIINat) (natC one_isNat)
    have hkIlt : kI <ᵉ kII := by
      rw [hA56]; exact (NAT_1.th13 hkINat hkINat).mpr (XXREAL_0.le_refl (natE hkINat))
    have hA57 : FUNCT_3.one ≤ᵉ kI := by
      have hkIpos : (∅ : TarskiSet.{u}) <ᵉ kI := by
        have h := (XREAL_1.th9 (natR one_isNat) (natR hkIINat) (natR one_isNat)).mp hA49.1
        rw [XCMPLX_1.th14 (natC one_isNat)] at h
        refine ⟨h, fun h0 => hA49.2 ?_⟩
        rw [hA56, ← h0, XCMPLX_0.add_comm (natC zero_isNat) (natC one_isNat), add_zero_c (natC one_isNat)]
      have h := nat_succ_le_of_lt zero_isNat hkINat hkIpos
      rwa [XCMPLX_0.add_comm (natC zero_isNat) (natC one_isNat), add_zero_c (natC one_isNat)] at h
    have hkIleLen : kI ≤ᵉ FINSEQ_1.len t := by
      have hkIIle : kII ≤ᵉ kII' := hkIImin kII' hkII'Nat hA40
      have h := (XREAL_1.th9 (natR hkIINat) (natR hkII'Nat) (natR one_isNat)).mp hkIIle
      rwa [← XCMPLX_1.th26 (natC htLenNat) (natC one_isNat)] at h
    have hA58 : kI ∈ RELAT_1.dom t := hdomt.symm ▸ (FINSEQ_1.th1 hkINat).mpr ⟨hA57, hkIleLen⟩
    let nb := FUNCT_1.apply t kI
    have hnb : nb ∈ N := htrng ▸ (FUNCT_1.def3 ht.1.2).mpr ⟨kI, hA58, rfl⟩
    have hnotQkI : ¬ Q kI := fun h => hkIlt.2 (XXREAL_0.th1 (natE hkINat) (natE hkIINat) hkIlt.1 (hkIImin kI hkINat h))
    have hExPI : ∃ pI, pI ∈ FUNCT_2.Funcs N (LinPreorders A) ∧
        (∀ k, k ∈ RELAT_1.dom t → k <ᵉ kI → FUNCT_1.apply pI (FUNCT_1.apply t k) = oII) ∧
        (∀ k, k ∈ RELAT_1.dom t → kI ≤ᵉ k → FUNCT_1.apply pI (FUNCT_1.apply t k) = oI) ∧
        ¬ (∀ a, a ∈ A → a ≠ b → ltRel (FUNCT_1.apply f pI) a b) := by
      apply Classical.byContradiction; intro h; apply hnotQkI
      intro pI hpI h1 h2
      apply Classical.byContradiction; intro h3; exact h ⟨pI, hpI, h1, h2, h3⟩
    obtain ⟨pI, hpI, hpIlt, hpIge, hpInot⟩ := hExPI
    have hpIext : ∀ i, i ∈ N → extreme (FUNCT_1.apply pI i) b := by
      intro i hi
      obtain ⟨k, hk, hik⟩ := (FUNCT_1.def3 ht.1.2).mp (by rwa [htrng])
      have hkNat : isNatural k := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT ht k hk)
      rcases XXREAL_0.le_connected (natE hkINat) (natE hkNat) with hle | hle
      · rw [hik, hpIge k hk hle]; exact Or.inl hoIspec
      · by_cases heq : k = kI
        · rw [hik, hpIge k hk (by rw [heq]; exact XXREAL_0.le_refl (natE hkINat))]; exact Or.inl hoIspec
        · rw [hik, hpIlt k hk ⟨hle, heq⟩]; exact Or.inr hoIIspec
    have hpIIext : ∀ i, i ∈ N → extreme (FUNCT_1.apply pII i) b := by
      intro i hi
      obtain ⟨k, hk, hik⟩ := (FUNCT_1.def3 ht.1.2).mp (by rwa [htrng])
      have hkNat : isNatural k := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT ht k hk)
      rcases XXREAL_0.le_connected (natE hkIINat) (natE hkNat) with hle | hle
      · rw [hik, hpIIge k hk hle]; exact Or.inl hoIspec
      · by_cases heq : k = kII
        · rw [hik, hpIIge k hk (by rw [heq]; exact XXREAL_0.le_refl (natE hkIINat))]; exact Or.inl hoIspec
        · rw [hik, hpIIlt k hk ⟨hle, heq⟩]; exact Or.inr hoIIspec
    refine ⟨nb, pI, pII, hnb, hpI, hpII, ?_, hpIext, hpIIext, ?_, ?_, ?_, hQkII pII hpII hpIIlt hpIIge⟩
    · intro i hi hinb
      obtain ⟨k, hk, hik⟩ := (FUNCT_1.def3 ht.1.2).mp (by rwa [htrng])
      have hkNat : isNatural k := (ORDINAL1.def12 _).mpr (FINSEQ_1.dom_subset_NAT ht k hk)
      have hkne : k ≠ kI := fun heq => hinb (hik.trans (congrArg (FUNCT_1.apply t) heq))
      rcases XXREAL_0.le_connected (natE hkNat) (natE hkINat) with hle | hle
      · have hlt : k <ᵉ kI := ⟨hle, hkne⟩
        rw [hik, hpIlt k hk hlt, hpIIlt k hk (lt_trans_n hkNat hkINat hkIINat hlt hkIlt)]
      · have hgt : kI <ᵉ k := ⟨hle, hkne.symm⟩
        have hgeII : kII ≤ᵉ k := hA56.symm ▸ nat_succ_le_of_lt hkINat hkNat hgt
        rw [hik, hpIge k hk hle, hpIIge k hk hgeII]
    · rw [hpIge kI hA58 (XXREAL_0.le_refl (natE hkINat))]; exact hoIspec
    · rw [hpIIlt kI hA58 hkIlt]; exact hoIIspec
    · exact (hA4 pI b hpI hb hpIext).resolve_right hpInot
  -- Step A67: nb is a dictator on all pairs not involving b
  have hA67 : ∀ b, b ∈ A → ∃ nb pI pII, nb ∈ N ∧
      pI ∈ FUNCT_2.Funcs N (LinPreorders A) ∧ pII ∈ FUNCT_2.Funcs N (LinPreorders A) ∧
      (∀ i, i ∈ N → i ≠ nb → FUNCT_1.apply pI i = FUNCT_1.apply pII i) ∧
      (∀ i, i ∈ N → extreme (FUNCT_1.apply pI i) b) ∧
      (∀ a, a ∈ A → a ≠ b → ltRel (FUNCT_1.apply f pI) b a) ∧
      (∀ a, a ∈ A → a ≠ b → ltRel (FUNCT_1.apply f pII) a b) ∧
      (∀ p a c, p ∈ FUNCT_2.Funcs N (LinPreorders A) → a ∈ A → c ∈ A →
        a ≠ b → c ≠ b → ltRel (FUNCT_1.apply p nb) a c → ltRel (FUNCT_1.apply f p) a c) := by
    intro b hb
    obtain ⟨nb, pI, pII, hnb, hpI, hpII, hagree, hpIext, hpIIext, hpInb, hpIInb, hfpI, hfpII⟩ := hA24 b hb
    refine ⟨nb, pI, pII, hnb, hpI, hpII, hagree, hpIext, hfpI, hfpII, ?_⟩
    intro p a c hp ha hc hab hcb hpac
    have hac : a ≠ c := fun heq => hpac (heq ▸ th3 (funcs_mem_apply hp hnb) ha)
    obtain ⟨pIII, hpIII, hpIIIspec⟩ := mkFuncs hLpNe
      (fun i o => (ltRel (FUNCT_1.apply p i) a c ↔ ltRel o a c) ∧
                  (ltRel (FUNCT_1.apply p i) c a ↔ ltRel o c a) ∧
                  (i = nb → ltRel o a b ∧ ltRel o b c) ∧
                  (i ≠ nb →
                    ((∀ d, d ∈ A → d ≠ b → ltRel (FUNCT_1.apply pII i) b d) → ltRel o b a ∧ ltRel o b c) ∧
                    ((∀ d, d ∈ A → d ≠ b → ltRel (FUNCT_1.apply pII i) d b) → ltRel o a b ∧ ltRel o c b)))
      (fun i hi => by
        by_cases hinb : i = nb
        · subst hinb
          obtain ⟨o, ho, hoab, hobc⟩ := th7 ha hb hc hab hcb.symm hac
          have hoac := lt_trans_o ho ha hb hc hoab hobc
          have hpi := funcs_mem_apply hp hi
          exact ⟨o, ho,
            ⟨fun _ => hoac, fun _ => hpac⟩,
            ⟨fun h => absurd h (not_lt_of_lt_o hpi ha hc hpac), fun h => absurd h (not_lt_of_lt_o ho ha hc hoac)⟩,
            fun _ => ⟨hoab, hobc⟩, fun h => absurd rfl h⟩
        · have hpi := funcs_mem_apply hp hi
          have hpIIi := funcs_mem_apply hpII hi
          rcases hpIIext i hi with hbot | htop
          · have hba := hbot a ha hab
            obtain ⟨o, ho, hoba, hobc, h1, h2⟩ := th10 hpi hb ha hc hab.symm hcb.symm
            exact ⟨o, ho, h1.symm, h2.symm, fun h => absurd h hinb, fun _ =>
              ⟨fun _ => ⟨hoba, hobc⟩, fun htop' => absurd (htop' a ha hab) (not_lt_of_lt_o hpIIi hb ha hba)⟩⟩
          · have hab' := htop a ha hab
            obtain ⟨o, ho, hoab, hocb, h1, h2⟩ := th11 hpi hb ha hc hab.symm hcb.symm
            exact ⟨o, ho, h1.symm, h2.symm, fun h => absurd h hinb, fun _ =>
              ⟨fun hbot' => absurd (hbot' a ha hab) (not_lt_of_lt_o hpIIi ha hb hab'), fun _ => ⟨hoab, hocb⟩⟩⟩)
    have hIIA_ab : ltRel (FUNCT_1.apply f pII) a b ↔ ltRel (FUNCT_1.apply f pIII) a b :=
      hIIA pII pIII a b hpII hpIII ha hb fun i hi => by
        have hpIIi := funcs_mem_apply hpII hi
        have hpIIIi := funcs_mem_apply hpIII hi
        by_cases hinb : i = nb
        · subst hinb
          have h1 := hpIInb a ha hab
          have h2 := ((hpIIIspec i hi).2.2.1 rfl).1
          exact ⟨⟨fun _ => h2, fun _ => h1⟩,
            ⟨fun h => absurd h (not_lt_of_lt_o hpIIi ha hb h1), fun h => absurd h (not_lt_of_lt_o hpIIIi ha hb h2)⟩⟩
        · rcases hpIIext i hi with hbot | htop
          · have h1 := hbot a ha hab
            have h2 := (((hpIIIspec i hi).2.2.2 hinb).1 hbot).1
            exact ⟨⟨fun h => absurd h (not_lt_of_lt_o hpIIi hb ha h1), fun h => absurd h (not_lt_of_lt_o hpIIIi hb ha h2)⟩,
              ⟨fun _ => h2, fun _ => h1⟩⟩
          · have h1 := htop a ha hab
            have h2 := (((hpIIIspec i hi).2.2.2 hinb).2 htop).1
            exact ⟨⟨fun _ => h2, fun _ => h1⟩,
              ⟨fun h => absurd h (not_lt_of_lt_o hpIIi ha hb h1), fun h => absurd h (not_lt_of_lt_o hpIIIi ha hb h2)⟩⟩
    have hIIA_bc : ltRel (FUNCT_1.apply f pI) b c ↔ ltRel (FUNCT_1.apply f pIII) b c :=
      hIIA pI pIII b c hpI hpIII hb hc fun i hi => by
        have hpIi := funcs_mem_apply hpI hi
        have hpIIIi := funcs_mem_apply hpIII hi
        by_cases hinb : i = nb
        · subst hinb
          have h1 := hpInb c hc hcb
          have h2 := ((hpIIIspec i hi).2.2.1 rfl).2
          exact ⟨⟨fun _ => h2, fun _ => h1⟩,
            ⟨fun h => absurd h (not_lt_of_lt_o hpIi hb hc h1), fun h => absurd h (not_lt_of_lt_o hpIIIi hb hc h2)⟩⟩
        · rcases hpIIext i hi with hbot | htop
          · have h1 : ltRel (FUNCT_1.apply pI i) b c := hagree i hi hinb ▸ hbot c hc hcb
            have h2 := (((hpIIIspec i hi).2.2.2 hinb).1 hbot).2
            exact ⟨⟨fun _ => h2, fun _ => h1⟩,
              ⟨fun h => absurd h (not_lt_of_lt_o hpIi hb hc h1), fun h => absurd h (not_lt_of_lt_o hpIIIi hb hc h2)⟩⟩
          · have h1 : ltRel (FUNCT_1.apply pI i) c b := hagree i hi hinb ▸ htop c hc hcb
            have h2 := (((hpIIIspec i hi).2.2.2 hinb).2 htop).2
            exact ⟨⟨fun h => absurd h (not_lt_of_lt_o hpIi hc hb h1), fun h => absurd h (not_lt_of_lt_o hpIIIi hc hb h2)⟩,
              ⟨fun _ => h2, fun _ => h1⟩⟩
    have hfpIIIac : ltRel (FUNCT_1.apply f pIII) a c :=
      lt_trans_o (hfMem pIII hpIII) ha hb hc (hIIA_ab.mp (hfpII a ha hab)) (hIIA_bc.mp (hfpI c hc hcb))
    exact (hIIA p pIII a c hp hpIII ha hc fun i hi => ⟨(hpIIIspec i hi).1, (hpIIIspec i hi).2.1⟩).mpr hfpIIIac
  -- Final step: pick any b ∈ A; its nb is a universal dictator
  obtain ⟨b, hb⟩ := XBOOLE_0.th7 hAne
  obtain ⟨nb, pI, pII, hnb, hpI, hpII, hagree, hpIext, hfpI, hfpII, hdictB⟩ := hA67 b hb
  refine ⟨nb, hnb, fun p a a' hp ha ha' hpaa' => ?_⟩
  have haa' : a ≠ a' := fun heq => hpaa' (heq ▸ th3 (funcs_mem_apply hp hnb) ha)
  by_cases hboth : a ≠ b ∧ a' ≠ b
  · exact hdictB p a a' hp ha ha' hboth.1 hboth.2 hpaa'
  · obtain ⟨c, hc, hca, hca'⟩ := th2 hAfin hcard ha ha'
    obtain ⟨nc, _, _, hnc, _, _, _, _, _, _, hdictC⟩ := hA67 c hc
    have hncEq : nc = nb := by
      apply Classical.byContradiction; intro hne
      by_cases hab : a = b
      · subst hab
        rcases hpIext nc hnc with hbot | htop
        · have h1 : ltRel (FUNCT_1.apply pII nc) a a' := (hagree nc hnc hne) ▸ hbot a' ha' haa'.symm
          have h2 : ltRel (FUNCT_1.apply f pII) a' a := hfpII a' ha' haa'.symm
          have h3 : ltRel (FUNCT_1.apply f pII) a a' := hdictC pII a a' hpII ha ha' hca.symm hca'.symm h1
          exact not_lt_of_lt_o (hfMem pII hpII) ha ha' h3 h2
        · have h1 : ltRel (FUNCT_1.apply pI nc) a' a := htop a' ha' haa'.symm
          have h2 : ltRel (FUNCT_1.apply f pI) a a' := hfpI a' ha' haa'.symm
          have h3 : ltRel (FUNCT_1.apply f pI) a' a := hdictC pI a' a hpI ha' ha hca'.symm hca.symm h1
          exact not_lt_of_lt_o (hfMem pI hpI) ha ha' h2 h3
      · have ha'b : a' = b := Classical.byContradiction fun h => hboth ⟨hab, h⟩
        subst ha'b
        rcases hpIext nc hnc with hbot | htop
        · have h1 : ltRel (FUNCT_1.apply pII nc) a' a := (hagree nc hnc hne) ▸ hbot a ha haa'
          have h2 : ltRel (FUNCT_1.apply f pII) a a' := hfpII a ha haa'
          have h3 : ltRel (FUNCT_1.apply f pII) a' a := hdictC pII a' a hpII ha' ha hca'.symm hca.symm h1
          exact not_lt_of_lt_o (hfMem pII hpII) ha ha' h2 h3
        · have h1 : ltRel (FUNCT_1.apply pI nc) a a' := htop a ha haa'
          have h2 : ltRel (FUNCT_1.apply f pI) a' a := hfpI a ha haa'
          have h3 : ltRel (FUNCT_1.apply f pI) a a' := hdictC pI a a' hpI ha ha' hca.symm hca'.symm h1
          exact not_lt_of_lt_o (hfMem pI hpI) ha ha' h3 h2
    exact hdictC p a a' hp ha ha' hca.symm hca'.symm (hncEq ▸ hpaa')

/-- `ARROW:15` — Arrow's Impossibility Theorem for strict linear orders. -/
theorem th15 {A N f : TarskiSet.{u}}
    (hAfin : FINSET_1.isFinite A) (hAne : A ≠ ∅)
    (hNfin : FINSET_1.isFinite N) (hNne : N ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f (FUNCT_2.Funcs N (LinOrders A)) (LinPreorders A))
    (hUnan : ∀ p a b, p ∈ FUNCT_2.Funcs N (LinOrders A) → a ∈ A → b ∈ A →
      (∀ i, i ∈ N → ltRel (FUNCT_1.apply p i) a b) → ltRel (FUNCT_1.apply f p) a b)
    (hIIA : ∀ p p' a b, p ∈ FUNCT_2.Funcs N (LinOrders A) → p' ∈ FUNCT_2.Funcs N (LinOrders A) →
      a ∈ A → b ∈ A →
      (∀ i, i ∈ N → (ltRel (FUNCT_1.apply p i) a b ↔ ltRel (FUNCT_1.apply p' i) a b)) →
      (ltRel (FUNCT_1.apply f p) a b ↔ ltRel (FUNCT_1.apply f p') a b))
    (hcard : (XCMPLX_1.two +ᶜ FUNCT_3.one) ≤ᵉ CARD_1.card A) :
    ∃ n, n ∈ N ∧ ∀ p a b, p ∈ FUNCT_2.Funcs N (LinOrders A) → a ∈ A → b ∈ A →
      (ltRel (FUNCT_1.apply p n) a b ↔ ltRel (FUNCT_1.apply f p) a b) := by
  have hLoNe : LinOrders A ≠ ∅ := reg_LinOrders_nonEmpty A
  have hLpNe : LinPreorders A ≠ ∅ := reg_LinPreorders_nonEmpty A
  obtain ⟨o0, ho0⟩ := XBOOLE_0.th7 hLoNe
  have ho0P := LinOrders_subset A _ ho0
  let O (o' a b : TarskiSet.{u}) : Prop := leRel o' a b ∧ (ltRel o' a b ∨ leRel o0 a b)
  let P (o' o1 : TarskiSet.{u}) : Prop := ∀ a b, a ∈ A → b ∈ A → (O o' a b ↔ leRel o1 a b)
  have hA4 : ∀ o', o' ∈ LinPreorders A → ∃ o1, o1 ∈ LinOrders A ∧ P o' o1 := by
    intro o' ho'
    obtain ⟨o1, hRel, ho1⟩ := mkRel A fun a b => O o' a b
    have ho1Lp : o1 ∈ LinPreorders A := def1.mpr ⟨hRel,
      fun a b ha hb => by
        rw [ho1 a b ha hb, ho1 b a hb ha]
        rcases th4 ho' ha hb with hab | hba
        · by_cases hba' : leRel o' b a
          · rcases th4 ho0P ha hb with h0 | h0
            · exact Or.inl ⟨hab, Or.inr h0⟩
            · exact Or.inr ⟨hba', Or.inr h0⟩
          · exact Or.inl ⟨hab, Or.inl hba'⟩
        · by_cases hab' : leRel o' a b
          · rcases th4 ho0P ha hb with h0 | h0
            · exact Or.inl ⟨hab', Or.inr h0⟩
            · exact Or.inr ⟨hba, Or.inr h0⟩
          · exact Or.inr ⟨hba, Or.inl hab'⟩,
      fun a b c ha hb hc hab hbc => by
        rw [ho1 a b ha hb] at hab; rw [ho1 b c hb hc] at hbc; rw [ho1 a c ha hc]
        refine ⟨th5 ho' ha hb hc (Or.inl hab.1) (Or.inl hbc.1), ?_⟩
        rcases hab.2 with h1 | h1
        · left; intro hca; exact h1 (th5 ho' hb hc ha (Or.inl hbc.1) (Or.inl hca))
        · rcases hbc.2 with h2 | h2
          · left; intro hca; exact h2 (th5 ho' hc ha hb (Or.inl hca) (Or.inl hab.1))
          · exact Or.inr (th5 ho0P ha hb hc (Or.inl h1) (Or.inl h2))⟩
    have ho1Lo : o1 ∈ LinOrders A := (def2 ho1Lp).mpr fun a b ha hb hab hba => by
      have h1 := (ho1 a b ha hb).mp hab
      have h2 := (ho1 b a hb ha).mp hba
      rcases h1.2 with hlt | hle1
      · exact absurd h2.1 hlt
      · rcases h2.2 with hlt | hle2
        · exact absurd h1.1 hlt
        · exact th6 ho0 ha hb hle1 hle2
    exact ⟨o1, ho1Lo, fun a b ha hb => (ho1 a b ha hb).symm⟩
  let R (q p : TarskiSet.{u}) : Prop := ∀ i, i ∈ N → P (FUNCT_1.apply q i) (FUNCT_1.apply p i)
  have hA7 : ∀ q p p', p ∈ FUNCT_2.Funcs N (LinOrders A) → p' ∈ FUNCT_2.Funcs N (LinOrders A) →
      R q p → R q p' → p = p' := by
    intro q p p' hp hp' hR1 hR2
    obtain ⟨fp, hfp, rfl, hdomp, _⟩ := (FUNCT_2.def2 N (LinOrders A) p).mp hp
    obtain ⟨fp', hfp', rfl, hdomp', _⟩ := (FUNCT_2.def2 N (LinOrders A) p').mp hp'
    refine FUNCT_1.th2 hfp hfp' (hdomp.trans hdomp'.symm) fun i hi => ?_
    have hiN : i ∈ N := hdomp ▸ hi
    have hpi : FUNCT_1.apply p i ∈ LinPreorders A := LinOrders_subset A _ (funcs_mem_apply hp hiN)
    have hpi' : FUNCT_1.apply p' i ∈ LinPreorders A := LinOrders_subset A _ (funcs_mem_apply hp' hiN)
    apply TARSKI.th1; intro z; constructor <;> intro hz
    · have hzA := (def1.mp hpi).1 z hz
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hzA
      exact (hR2 i hiN a b ha hb).mp ((hR1 i hiN a b ha hb).mpr hz)
    · have hzA := (def1.mp hpi').1 z hz
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hzA
      exact (hR1 i hiN a b ha hb).mp ((hR2 i hiN a b ha hb).mpr hz)
  have hA11 : ∀ q, q ∈ FUNCT_2.Funcs N (LinPreorders A) → ∃ p, p ∈ FUNCT_2.Funcs N (LinOrders A) ∧ R q p := by
    intro q hq
    exact mkFuncs hLoNe (fun i o1 => P (FUNCT_1.apply q i) o1) fun i hi => hA4 (FUNCT_1.apply q i) (funcs_mem_apply hq hi)
  obtain ⟨f', hf', hf'spec⟩ := FUNCT_2.sch_FuncEx1 (FUNCT_2.Funcs N (LinPreorders A)) (LinPreorders A)
    (fun q o' => ∃ p, p ∈ FUNCT_2.Funcs N (LinOrders A) ∧ R q p ∧ FUNCT_1.apply f p = o')
    (fun q hq => by
      obtain ⟨p, hp, hRqp⟩ := hA11 q hq
      exact ⟨FUNCT_1.apply f p, FUNCT_2.th5 hf hLpNe hp, p, hp, hRqp, rfl⟩)
  have hA17 : ∀ q a b, q ∈ FUNCT_2.Funcs N (LinPreorders A) → a ∈ A → b ∈ A →
      (∀ i, i ∈ N → ltRel (FUNCT_1.apply q i) a b) → ltRel (FUNCT_1.apply f' q) a b := by
    intro q a b hq ha hb hall
    obtain ⟨p, hp, hRqp, hfeq⟩ := hf'spec q hq
    rw [← hfeq]
    refine hUnan p a b hp ha hb fun i hi hle => ?_
    exact hall i hi ((hRqp i hi b a hb ha).mpr hle).1
  have hIIA' : ∀ q q' a b, q ∈ FUNCT_2.Funcs N (LinPreorders A) → q' ∈ FUNCT_2.Funcs N (LinPreorders A) →
      a ∈ A → b ∈ A →
      (∀ i, i ∈ N → (ltRel (FUNCT_1.apply q i) a b ↔ ltRel (FUNCT_1.apply q' i) a b) ∧
                     (ltRel (FUNCT_1.apply q i) b a ↔ ltRel (FUNCT_1.apply q' i) b a)) →
      (ltRel (FUNCT_1.apply f' q) a b ↔ ltRel (FUNCT_1.apply f' q') a b) := by
    intro q q' a b hq hq' ha hb hiff
    obtain ⟨p, hp, hRqp, hfeq⟩ := hf'spec q hq
    obtain ⟨p', hp', hRq'p', hfeq'⟩ := hf'spec q' hq'
    rw [← hfeq, ← hfeq']
    refine hIIA p p' a b hp hp' ha hb fun i hi => ?_
    have hO : O (FUNCT_1.apply q i) b a ↔ O (FUNCT_1.apply q' i) b a := by
      have ⟨h1, h2⟩ := hiff i hi
      exact ⟨fun ⟨hle, hd⟩ => ⟨Classical.byContradiction fun h => h1.mpr h hle, hd.elim (fun h => Or.inl (h2.mp h)) Or.inr⟩,
             fun ⟨hle, hd⟩ => ⟨Classical.byContradiction fun h => h1.mp h hle, hd.elim (fun h => Or.inl (h2.mpr h)) Or.inr⟩⟩
    exact not_congr ((hRqp i hi b a hb ha).symm.trans (hO.trans (hRq'p' i hi b a hb ha)))
  obtain ⟨n, hn, hdict⟩ := th14 hAfin hAne hNfin hNne hf' hA17 hIIA' hcard
  refine ⟨n, hn, fun p a b hp ha hb => ?_⟩
  have hPtoQ : p ∈ FUNCT_2.Funcs N (LinPreorders A) := by
    obtain ⟨fp, hfp, rfl, hdom, hrng⟩ := (FUNCT_2.def2 N (LinOrders A) p).mp hp
    exact (FUNCT_2.def2 N (LinPreorders A) p).mpr ⟨p, hfp, rfl, hdom, fun y hy => LinOrders_subset A _ (hrng y hy)⟩
  have hRpp : R p p := by
    intro i hi x y hx hy
    have hpi := funcs_mem_apply hp hi
    constructor
    · exact fun h => h.1
    · intro hle
      refine ⟨hle, ?_⟩
      by_cases hlt : ltRel (FUNCT_1.apply p i) x y
      · exact Or.inl hlt
      · have hEq : x = y := th6 hpi hx hy hle (Classical.byContradiction hlt)
        exact Or.inr (hEq ▸ th3 ho0P hx)
  obtain ⟨p', hp', hRpp', hfeq⟩ := hf'spec p hPtoQ
  have hp'eq : p = p' := hA7 p p p' hp hp' hRpp hRpp'
  have hfeq' : FUNCT_1.apply f p = FUNCT_1.apply f' p := hp'eq ▸ hfeq
  have hImp : ∀ x y, x ∈ A → y ∈ A → ltRel (FUNCT_1.apply p n) x y → ltRel (FUNCT_1.apply f p) x y := by
    intro x y hx hy hlt
    rw [hfeq']
    exact hdict p x y hPtoQ hx hy hlt
  exact (th13 (funcs_mem_apply hp hn) (FUNCT_2.th5 hf hLpNe hp)).mp hImp a b ha hb

end ARROW
