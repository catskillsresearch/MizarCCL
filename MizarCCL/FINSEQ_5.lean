module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.NUMBERS
public import MizarCCL.ORDINAL1
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.NAT_D
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_3
public import MizarCCL.PARTFUN1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3
public import MizarCCL.FINSEQ_4
public import MizarCCL.RFINSEQ

/-!
# FINSEQ_5 — Some Properties of Restrictions of Finite Sequences

Translation of `vendor/mml/finseq_5.miz` (84 theorems, 4 definitions, 1 redefinition,
11 registrations, 0 schemes, 0 canceled items).
-/

@[expose] public section

namespace FINSEQ_5

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:65 " -' " => XREAL_0.subPlus
local prefix:75 "-ᶜ" => XCMPLX_0.neg
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

-- ============================================================================
-- Internal helpers
-- ============================================================================

private theorem rc {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  XREAL_0.real_isComplex hx

private theorem re {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  XXREAL_0.real_isExtReal hx

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  NUMBERS.zero_mem_NAT

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ := by
  apply TARSKI.th1; intro x; constructor
  · intro hx; exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx)
  · intro hx; rcases (XBOOLE_0.def3 _ _ x).mp hx with h0 | h1
    · exact ((XBOOLE_0.empty_iff x).mp h0).elim
    · exact h1

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  show (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.NAT
  rw [one_eq_succ_zero]
  exact (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1

private theorem two_eq_one_add_one : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one :=
  NAT_1.th38 one_isNatural

private theorem two_isNatural : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) :=
  two_eq_one_add_one ▸ NAT_1.add_isNatural one_isNatural one_isNatural

private theorem nat_mem_NAT {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n ∈ NUMBERS.NAT :=
  (ORDINAL1.def12 n).mp hn

private theorem mem_NAT_nat {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : ORDINAL1.isNatural n :=
  (ORDINAL1.def12 n).mpr hn

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  NUMBERS.NAT_sub_REAL n (nat_mem_NAT hn)

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := nat_isReal zero_isNatural
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := nat_isReal one_isNatural
private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) := nat_isReal two_isNatural

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨NAT_1.th2 one_isNatural, fun h => by
    have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 _ _).mpr rfl
    rw [← h] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem⟩

private theorem le_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hbc : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (re ha) (re hb) (re hc) hab hbc

private theorem le_antisymm_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hab : a ≤ᵉ b) (hba : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (re ha) (re hb) hab hba

private theorem lt_of_le_of_lt_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc hab hbc.1, fun h => hbc.2 (le_antisymm_r hb hc hbc.1 (h ▸ hab))⟩

private theorem neg_zero_c : (-ᶜ (∅ : TarskiSet.{u})) = ∅ := by
  have h0 := rc zero_isReal
  have h1 := XCMPLX_0.def6 h0
  rw [XCMPLX_0.add_comm h0 (XCMPLX_0.neg_isComplex h0)] at h1
  have h3 : (∅ : TarskiSet.{u}) +ᶜ (∅ : TarskiSet.{u}) = ∅ := by
    have := XCMPLX_1.th27 h0 h0; rw [XCMPLX_0.def8, XCMPLX_0.def6 h0] at this; exact this.symm
  exact XCMPLX_1.th2 (XCMPLX_0.neg_isComplex h0) h0 h0 (h1.trans h3.symm)

private theorem add_zero_r {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : x +ᶜ ∅ = x := by
  have h := XCMPLX_1.th17 (rc hx) (rc hx)
  rw [XCMPLX_1.th14 (rc hx), XCMPLX_0.def8, neg_zero_c] at h; exact h.symm

private theorem zero_add_r {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : ∅ +ᶜ x = x := by
  rw [XCMPLX_0.add_comm (rc zero_isReal) (rc hx)]; exact add_zero_r hx

private theorem sub_zero_r {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : x -ᶜ ∅ = x := by
  rw [XCMPLX_0.def8, neg_zero_c, add_zero_r hx]

private theorem add_sub_c {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a +ᶜ b) -ᶜ b = a := (XCMPLX_1.th26 (rc ha) (rc hb)).symm

private theorem add_sub_left_c {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a +ᶜ b) -ᶜ a = b := by rw [XCMPLX_0.add_comm (rc ha) (rc hb)]; exact add_sub_c hb ha

private theorem sub_add_c {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a -ᶜ b) +ᶜ b = a := (XCMPLX_1.th27 (rc ha) (rc hb)).symm

private theorem dom_eq_seg {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    RELAT_1.dom f = FINSEQ_1.Seg (FINSEQ_1.len f) := (FINSEQ_1.def3 hf).symm

private theorem mem_dom_iff {f i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    i ∈ RELAT_1.dom f ↔ ORDINAL1.isNatural i ∧ FUNCT_3.one ≤ᵉ i ∧ i ≤ᵉ FINSEQ_1.len f := by
  rw [dom_eq_seg hf, FINSEQ_1.def1]; exact ⟨fun ⟨h1, h2⟩ => ⟨mem_NAT_nat h1, h2⟩, fun ⟨h1, h2⟩ => ⟨nat_mem_NAT h1, h2⟩⟩

private theorem finseq_ext {f g : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hg : FINSEQ_1.isFinSequence g)
    (hlen : FINSEQ_1.len f = FINSEQ_1.len g)
    (happ : ∀ k, k ∈ RELAT_1.dom f → FUNCT_1.apply f k = FUNCT_1.apply g k) : f = g :=
  FUNCT_1.th2 hf.1 hg.1 (by rw [dom_eq_seg hf, dom_eq_seg hg, hlen]) happ

private theorem nat_ge_one_of_ne_zero {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅) :
    FUNCT_3.one ≤ᵉ n := by
  rcases NAT_1.th6 hn with h0 | ⟨k, hk, rfl⟩
  · exact (hn0 h0).elim
  · rw [XCMPLX_0.add_comm (rc (nat_isReal hk)) (rc one_isReal)]; exact NAT_1.th11 one_isNatural hk


private theorem dom_empty_eq : RELAT_1.dom (∅ : TarskiSet.{u}) = ∅ := by
  rw [dom_eq_seg FINSEQ_1.empty_isFinSequence, FINSEQ_1.len_empty, FINSEQ_1.seg_zero]

private theorem restrict_empty_eq (X : TarskiSet.{u}) : RELAT_1.restrict (∅ : TarskiSet.{u}) X = ∅ := by
  apply TARSKI.th1; intro z; constructor
  · intro hz; exact RELAT_1.th59 z hz
  · intro hz; exact ((XBOOLE_0.empty_iff z).mp hz).elim

private theorem rng_singletonSeq (x : TarskiSet.{u}) :
    RELAT_1.rng (FINSEQ_1.singletonSeq x) = TARSKI.singleton x :=
  ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2

private theorem num2_eq_two : (CARD_1.num2 : TarskiSet.{u}) = XCMPLX_1.two := by
  have h1 : (CARD_1.num1 : TarskiSet.{u}) = FUNCT_3.one := by
    apply TARSKI.th1; intro x
    show x ∈ ORDINAL1.succ (∅ : TarskiSet.{u}) ↔ x ∈ TARSKI.singleton (∅ : TarskiSet.{u})
    rw [ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    exact ⟨fun h => h.elim (fun h0 => ((XBOOLE_0.empty_iff x).mp h0).elim) id, Or.inr⟩
  show ORDINAL1.succ CARD_1.num1 = ORDINAL1.succ (FUNCT_3.one : TarskiSet.{u})
  rw [h1]

private theorem pairSeq_len (x y : TarskiSet.{u}) :
    FINSEQ_1.len (FINSEQ_1.pairSeq x y) = XCMPLX_1.two :=
  ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x y)).mp rfl).1.trans num2_eq_two

private theorem pairSeq_fst (x y : TarskiSet.{u}) :
    FUNCT_1.apply (FINSEQ_1.pairSeq x y) FUNCT_3.one = x :=
  ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x y)).mp rfl).2.1

private theorem pairSeq_snd (x y : TarskiSet.{u}) :
    FUNCT_1.apply (FINSEQ_1.pairSeq x y) XCMPLX_1.two = y :=
  num2_eq_two ▸ ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x y)).mp rfl).2.2

private theorem subPlus_eq_zero_of_le {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hle : a ≤ᵉ b) : a -' b = ∅ := by
  unfold XREAL_0.subPlus
  by_cases h : (∅ : TarskiSet.{u}) ≤ᵉ a -ᶜ b
  · rw [ite_eq_left h]
    exact le_antisymm_r (XREAL_0.sub_isReal ha hb) zero_isReal (XREAL_1.th47 ha hb hle) h
  · rw [ite_eq_right h]

private theorem concat_isOneToOne_aux {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hp11 : FUNCT_1.isOneToOne p) (hq11 : FUNCT_1.isOneToOne q)
    (hmiss : XBOOLE_0.misses (RELAT_1.rng p) (RELAT_1.rng q)) :
    FUNCT_1.isOneToOne (FINSEQ_1.concat p q) := by
  have hpq := FINSEQ_1.concat_isFinSequence hp hq
  have hmem_split : ∀ k, k ∈ RELAT_1.dom (FINSEQ_1.concat p q) →
      k ∈ RELAT_1.dom p ∨ ∃ m, m ∈ RELAT_1.dom q ∧ k = FINSEQ_1.len p +ᶜ m := by
    intro k hk
    obtain ⟨hkN, h1k, hkl⟩ := (mem_dom_iff hpq).mp hk
    rw [FINSEQ_1.th22 hp hq] at hkl
    rcases XXREAL_0.le_connected (re (nat_isReal hkN)) (re (nat_isReal (FINSEQ_1.len_isNatural hp))) with hle | hle
    · exact Or.inl ((mem_dom_iff hp).mpr ⟨hkN, h1k, hle⟩)
    · by_cases heq : k = FINSEQ_1.len p
      · exact Or.inl ((mem_dom_iff hp).mpr ⟨hkN, h1k, heq.symm ▸ XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hp)))⟩)
      · obtain ⟨m, hmN, hm_eq⟩ := NAT_1.th10 (FINSEQ_1.len_isNatural hp) hkN hle
        have hm_ne0 : m ≠ ∅ := fun h0 => heq (by rw [hm_eq, h0, add_zero_r (nat_isReal (FINSEQ_1.len_isNatural hp))])
        have h1m := nat_ge_one_of_ne_zero hmN hm_ne0
        have hm_le : m ≤ᵉ FINSEQ_1.len q := by
          have h := (XREAL_1.th9 (nat_isReal hkN) (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp) (FINSEQ_1.len_isNatural hq))) (nat_isReal (FINSEQ_1.len_isNatural hp))).mp hkl
          rwa [hm_eq, add_sub_left_c (nat_isReal (FINSEQ_1.len_isNatural hp)) (nat_isReal hmN),
            add_sub_left_c (nat_isReal (FINSEQ_1.len_isNatural hp)) (nat_isReal (FINSEQ_1.len_isNatural hq))] at h
        exact Or.inr ⟨m, (mem_dom_iff hq).mpr ⟨hmN, h1m, hm_le⟩, hm_eq⟩
  intro x1 x2 hx1 hx2 heq
  rcases hmem_split x1 hx1 with h1 | ⟨m1, hm1, rfl⟩
  · rcases hmem_split x2 hx2 with h2 | ⟨m2, hm2, rfl⟩
    · rw [(FINSEQ_1.def7 hp hq).2.1 x1 h1, (FINSEQ_1.def7 hp hq).2.1 x2 h2] at heq
      exact hp11 x1 x2 h1 h2 heq
    · rw [(FINSEQ_1.def7 hp hq).2.1 x1 h1, (FINSEQ_1.def7 hp hq).2.2 m2 hm2] at heq
      exact ((XBOOLE_0.empty_iff (FUNCT_1.apply p x1)).mp (hmiss ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨(FUNCT_1.def3 hp.1.2).mpr ⟨x1, h1, rfl⟩, heq ▸ (FUNCT_1.def3 hq.1.2).mpr ⟨m2, hm2, rfl⟩⟩)).elim
  · rcases hmem_split x2 hx2 with h2 | ⟨m2, hm2, rfl⟩
    · rw [(FINSEQ_1.def7 hp hq).2.2 m1 hm1, (FINSEQ_1.def7 hp hq).2.1 x2 h2] at heq
      exact ((XBOOLE_0.empty_iff (FUNCT_1.apply p x2)).mp (hmiss ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨(FUNCT_1.def3 hp.1.2).mpr ⟨x2, h2, rfl⟩, heq.symm ▸ (FUNCT_1.def3 hq.1.2).mpr ⟨m1, hm1, rfl⟩⟩)).elim
    · rw [(FINSEQ_1.def7 hp hq).2.2 m1 hm1, (FINSEQ_1.def7 hp hq).2.2 m2 hm2] at heq
      rw [hq11 m1 m2 hm1 hm2 heq]

private theorem len_ne_zero_of_nonempty {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hne : f ≠ ∅) :
    FINSEQ_1.len f ≠ ∅ := fun h0 => zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (h0 ▸ (FINSEQ_1.th20 hf).mp hne))

-- ============================================================================
-- Preliminary theorems and registrations (Th1–Th21)
-- ============================================================================

/-- `FINSEQ_5:1` (`Th1`): `i ≤ n → n - i + 1 ∈ NAT`. -/
theorem th1 {i n : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hn : ORDINAL1.isNatural n)
    (hle : i ≤ᵉ n) : (n -ᶜ i) +ᶜ FUNCT_3.one ∈ NUMBERS.NAT := by
  obtain ⟨k, hk, hnk⟩ := NAT_1.th10 hi hn hle
  rw [hnk, add_sub_left_c (nat_isReal hi) (nat_isReal hk)]
  exact nat_mem_NAT (NAT_1.add_isNatural hk one_isNatural)

/-- `FINSEQ_5:2` (`Th2`): `i ∈ Seg n → n - i + 1 ∈ Seg n`. -/
theorem th2 {i n : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hn : ORDINAL1.isNatural n)
    (hseg : i ∈ FINSEQ_1.Seg n) : (n -ᶜ i) +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg n := by
  obtain ⟨h1i, hin⟩ := (FINSEQ_1.th1 hi).mp hseg
  obtain ⟨k, hk, hnk⟩ := NAT_1.th10 hi hn hin
  have hval : (n -ᶜ i) +ᶜ FUNCT_3.one = k +ᶜ FUNCT_3.one := by
    rw [hnk, add_sub_left_c (nat_isReal hi) (nat_isReal hk)]
  rw [hval]
  refine (FINSEQ_1.th1 (NAT_1.add_isNatural hk one_isNatural)).mpr ⟨?_, ?_⟩
  · rw [XCMPLX_0.add_comm (rc (nat_isReal hk)) (rc one_isReal)]; exact NAT_1.th11 one_isNatural hk
  · rw [hnk, XCMPLX_0.add_comm (rc (nat_isReal hi)) (rc (nat_isReal hk))]
    exact XREAL_1.th7 (nat_isReal hk) (nat_isReal hk) one_isReal (nat_isReal hi) (XXREAL_0.le_refl (re (nat_isReal hk))) h1i

/-- `FINSEQ_5:3` (`Th3`): `f"{y} = {x} → x ∈ dom f ∧ y ∈ rng f ∧ f.x = y`. -/
theorem th3 {f x y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hpre : RELAT_1.invimage f (TARSKI.singleton y) = TARSKI.singleton x) :
    x ∈ RELAT_1.dom f ∧ y ∈ RELAT_1.rng f ∧ FUNCT_1.apply f x = y := by
  have hx_in : x ∈ RELAT_1.invimage f (TARSKI.singleton y) := by rw [hpre]; exact (TARSKI.def1 _ _).mpr rfl
  obtain ⟨hxd, hfy⟩ := (FUNCT_1.def7 hf.2).mp hx_in
  have hfx : FUNCT_1.apply f x = y := (TARSKI.def1 _ _).mp hfy
  exact ⟨hxd, hfx ▸ (FUNCT_1.def3 hf.2).mpr ⟨x, hxd, rfl⟩, hfx⟩

/-- `FINSEQ_5:4`: `f` is one-to-one iff `∀ x ∈ dom f, f"{f.x} = {x}`. -/
theorem th4 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    FUNCT_1.isOneToOne f ↔ ∀ x, x ∈ RELAT_1.dom f → RELAT_1.invimage f (TARSKI.singleton (FUNCT_1.apply f x)) = TARSKI.singleton x := by
  constructor
  · intro h11 x hx
    apply TARSKI.th1; intro z; constructor
    · intro hz
      obtain ⟨hzd, hfz⟩ := (FUNCT_1.def7 hf.2).mp hz
      exact (TARSKI.def1 _ _).mpr (h11 z x hzd hx ((TARSKI.def1 _ _).mp hfz))
    · intro hz
      have hzx : z = x := (TARSKI.def1 _ _).mp hz
      rw [hzx]; exact (FUNCT_1.def7 hf.2).mpr ⟨hx, (TARSKI.def1 _ _).mpr rfl⟩
  · intro h x1 x2 hx1 hx2 heq
    have hx1_in : x1 ∈ RELAT_1.invimage f (TARSKI.singleton (FUNCT_1.apply f x2)) :=
      (FUNCT_1.def7 hf.2).mpr ⟨hx1, (TARSKI.def1 _ _).mpr heq⟩
    rw [h x2 hx2] at hx1_in
    exact (TARSKI.def1 _ _).mp hx1_in

/-- `FINSEQ_5:5`: `f` one-to-one, `y1 ∈ rng f`, `f"{y1} = f"{y2}` implies `y1 = y2`. -/
theorem th5 {f y1 y2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (_h11 : FUNCT_1.isOneToOne f) (hy1 : y1 ∈ RELAT_1.rng f)
    (heq : RELAT_1.invimage f (TARSKI.singleton y1) = RELAT_1.invimage f (TARSKI.singleton y2)) :
    y1 = y2 := by
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy1
  have hx_in : x ∈ RELAT_1.invimage f (TARSKI.singleton (FUNCT_1.apply f x)) :=
    (FUNCT_1.def7 hf.2).mpr ⟨hx, (TARSKI.def1 _ _).mpr rfl⟩
  rw [heq] at hx_in
  exact (TARSKI.def1 _ _).mp ((FUNCT_1.def7 hf.2).mp hx_in).2

/-- Registration (`FINSEQ_5` line 123): `<*x*>` is trivial. -/
theorem singletonSeq_isTrivial (x : TarskiSet.{u}) :
    ZFMISC_1.isTrivial (FINSEQ_1.singletonSeq x) := by
  rw [FINSEQ_1.th37]; intro a b ha hb
  rw [(TARSKI.def1 _ _).mp ha, (TARSKI.def1 _ _).mp hb]

/-- Registration (`FINSEQ_5` line 136): existence of a one-to-one non-empty FinSequence. -/
theorem exists_oneToOne_nonempty_finSeq :
    ∃ f : TarskiSet.{u}, FINSEQ_1.isFinSequence f ∧ FUNCT_1.isOneToOne f ∧ f ≠ ∅ :=
  ⟨FINSEQ_1.singletonSeq ∅, FINSEQ_1.singletonSeq_isFinSequence ∅, FINSEQ_3.th93 ∅, FINSEQ_1.singletonSeq_nonempty ∅⟩

/-- `FINSEQ_5:6` (`Th6`): for non-empty FinSequence `f`, `1 ∈ dom f ∧ len f ∈ dom f`. -/
theorem th6 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hne : f ≠ ∅) :
    FUNCT_3.one ∈ RELAT_1.dom f ∧ FINSEQ_1.len f ∈ RELAT_1.dom f := by
  have h1len : FUNCT_3.one ≤ᵉ FINSEQ_1.len f := nat_ge_one_of_ne_zero (FINSEQ_1.len_isNatural hf) (len_ne_zero_of_nonempty hf hne)
  exact ⟨(mem_dom_iff hf).mpr ⟨one_isNatural, XXREAL_0.le_refl (re one_isReal), h1len⟩,
    (mem_dom_iff hf).mpr ⟨FINSEQ_1.len_isNatural hf, h1len, XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hf)))⟩⟩

/-- `FINSEQ_5:7`: for non-empty FinSequence `f`, `∃ i : Nat, i + 1 = len f`. -/
theorem th7 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hne : f ≠ ∅) :
    ∃ i, ORDINAL1.isNatural i ∧ i +ᶜ FUNCT_3.one = FINSEQ_1.len f := by
  obtain ⟨i, hi, heq⟩ := (NAT_1.th6 (FINSEQ_1.len_isNatural hf)).resolve_left (len_ne_zero_of_nonempty hf hne)
  exact ⟨i, hi, heq.symm⟩

/-- `FINSEQ_5:8` (`Th8`): `len (<*x*> ^ f) = 1 + len f`. -/
theorem th8 {x f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.singletonSeq x) f) = FUNCT_3.one +ᶜ FINSEQ_1.len f := by
  rw [FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence x) hf, FINSEQ_1.len_singletonSeq]

/-- `FINSEQ_5:9`: `p ∈ rng f ∧ q ∈ rng f ∧ p..f = q..f → p = q`. -/
theorem th9 {f p q : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hp : p ∈ RELAT_1.rng f) (hq : q ∈ RELAT_1.rng f)
    (heq : FINSEQ_4.indexOf p f = FINSEQ_4.indexOf q f) : p = q := by
  rw [← FINSEQ_4.th19 hf hp, heq, FINSEQ_4.th19 hf hq]

/-- `FINSEQ_5:10` (`Th10`): `n + 1 ∈ dom f ∧ g = f | Seg n → f | Seg (n+1) = g ^ <*f.(n+1)*>`. -/
theorem th10 {f g n : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hg : FINSEQ_1.isFinSequence g)
    (hn : ORDINAL1.isNatural n) (hn1 : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom f)
    (hgeq : g = RELAT_1.restrict f (FINSEQ_1.Seg n)) :
    RELAT_1.restrict f (FINSEQ_1.Seg (n +ᶜ FUNCT_3.one)) =
      FINSEQ_1.concat g (FINSEQ_1.singletonSeq (FUNCT_1.apply f (n +ᶜ FUNCT_3.one))) := by
  have hn1N := NAT_1.add_isNatural hn one_isNatural
  have hle1 : n +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := ((mem_dom_iff hf).mp hn1).2.2
  have hle : n ≤ᵉ FINSEQ_1.len f := le_trans_r (nat_isReal hn) (nat_isReal hn1N) (nat_isReal (FINSEQ_1.len_isNatural hf)) (NAT_1.th11 hn one_isNatural) hle1
  have hfs1 := FINSEQ_1.cut_isFinSequence hf hn1N
  have hfs2 := FINSEQ_1.concat_isFinSequence hg (FINSEQ_1.singletonSeq_isFinSequence (FUNCT_1.apply f (n +ᶜ FUNCT_3.one)))
  have hgl : FINSEQ_1.len g = n := by rw [hgeq]; exact FINSEQ_1.th59 hf hn hle
  have hlen : FINSEQ_1.len (FINSEQ_1.cut f (n +ᶜ FUNCT_3.one)) =
      FINSEQ_1.len (FINSEQ_1.concat g (FINSEQ_1.singletonSeq (FUNCT_1.apply f (n +ᶜ FUNCT_3.one)))) := by
    rw [FINSEQ_1.th59 hf hn1N hle1, FINSEQ_1.th22 hg (FINSEQ_1.singletonSeq_isFinSequence _), hgl, FINSEQ_1.len_singletonSeq]
  refine finseq_ext hfs1 hfs2 hlen fun k hk => ?_
  obtain ⟨hkN, h1k, hkn1⟩ := (mem_dom_iff hfs1).mp hk
  rw [FINSEQ_1.th59 hf hn1N hle1] at hkn1
  have hk_seg1 : k ∈ FINSEQ_1.Seg (n +ᶜ FUNCT_3.one) := (FINSEQ_1.th1 hkN).mpr ⟨h1k, hkn1⟩
  show FUNCT_1.apply (RELAT_1.restrict f (FINSEQ_1.Seg (n +ᶜ FUNCT_3.one))) k = _
  rw [FUNCT_1.th49 hf.1.2 hk_seg1]
  by_cases hkn : k ≤ᵉ n
  · have hkd : k ∈ RELAT_1.dom g := (mem_dom_iff hg).mpr ⟨hkN, h1k, hgl ▸ hkn⟩
    rw [(FINSEQ_1.def7 hg (FINSEQ_1.singletonSeq_isFinSequence _)).2.1 k hkd, hgeq,
      FUNCT_1.th49 hf.1.2 ((FINSEQ_1.th1 hkN).mpr ⟨h1k, hkn⟩)]
  · have hk_eq : k = n +ᶜ FUNCT_3.one := by
      have hlt : n <ᵉ k := by
        rcases XXREAL_0.le_connected (re (nat_isReal hn)) (re (nat_isReal hkN)) with h | h
        · exact ⟨h, fun heq => hkn (heq ▸ XXREAL_0.le_refl (re (nat_isReal hn)))⟩
        · exact (hkn h).elim
      obtain ⟨j, hjN, hj_eq⟩ := (NAT_1.th6 hkN).resolve_left (fun h0 => zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (h0 ▸ h1k)))
      have hnj : n ≤ᵉ j := (NAT_1.th13 hn hjN).mp (hj_eq ▸ hlt)
      have hn1_le : n +ᶜ FUNCT_3.one ≤ᵉ k := by
        rw [hj_eq]; exact XREAL_1.th7 (nat_isReal hn) (nat_isReal hjN) one_isReal one_isReal hnj (XXREAL_0.le_refl (re one_isReal))
      exact le_antisymm_r (nat_isReal hkN) (nat_isReal hn1N) hkn1 hn1_le
    have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq (FUNCT_1.apply f (n +ᶜ FUNCT_3.one))) :=
      (mem_dom_iff (FINSEQ_1.singletonSeq_isFinSequence _)).mpr ⟨one_isNatural, XXREAL_0.le_refl (re one_isReal), by rw [FINSEQ_1.len_singletonSeq]; exact XXREAL_0.le_refl (re one_isReal)⟩
    have hright := (FINSEQ_1.def7 hg (FINSEQ_1.singletonSeq_isFinSequence (FUNCT_1.apply f (n +ᶜ FUNCT_3.one)))).2.2 FUNCT_3.one h1d
    rw [hgl, ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence _)).mp rfl).2] at hright
    rw [hk_eq, hright]

/-- `FINSEQ_5:11` (`Th11`): for one-to-one FinSequence `f` and `i ∈ dom f`, `(f.i)..f = i`. -/
theorem th11 {f i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (h11 : FUNCT_1.isOneToOne f)
    (hi : i ∈ RELAT_1.dom f) : FINSEQ_4.indexOf (FUNCT_1.apply f i) f = i := by
  have hfi : FUNCT_1.apply f i ∈ RELAT_1.rng f := (FUNCT_1.def3 hf.1.2).mpr ⟨i, hi, rfl⟩
  have hdom := FINSEQ_4.th20 hf hfi
  exact h11 _ _ hdom hi (FINSEQ_4.th19 hf hfi)

/-- Registration (`FINSEQ_5` line 212): for non-empty `D`, existence of a one-to-one non-empty FinSequence of `D`. -/
theorem exists_oneToOne_nonempty_finSeqOf {D : TarskiSet.{u}} (hD : D ≠ ∅) :
    ∃ f : TarskiSet.{u}, FINSEQ_1.isFinSequenceOf D f ∧ FUNCT_1.isOneToOne f ∧ f ≠ ∅ := by
  obtain ⟨d, hd⟩ := XBOOLE_0.th7 hD
  exact ⟨FINSEQ_1.singletonSeq d, FINSEQ_1.th74 hd, FINSEQ_3.th93 d, FINSEQ_1.singletonSeq_nonempty d⟩

/-- `FINSEQ_5:12`: `dom f = dom g ∧ (∀ i ∈ dom f, f/.i = g/.i) → f = g`. -/
theorem th12 {f g : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hg : FINSEQ_1.isFinSequence g)
    (hdom : RELAT_1.dom f = RELAT_1.dom g)
    (happ : ∀ i, i ∈ RELAT_1.dom f → PARTFUN1.apply_at f i = PARTFUN1.apply_at g i) : f = g :=
  FUNCT_1.th2 hf.1 hg.1 hdom happ

/-- `FINSEQ_5:13` (`Th13`): `len f = len g ∧ (∀ k, 1 ≤ k ≤ len f → f/.k = g/.k) → f = g`. -/
theorem th13 {f g : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hg : FINSEQ_1.isFinSequence g)
    (hlen : FINSEQ_1.len f = FINSEQ_1.len g)
    (happ : ∀ k, ORDINAL1.isNatural k → FUNCT_3.one ≤ᵉ k → k ≤ᵉ FINSEQ_1.len f → PARTFUN1.apply_at f k = PARTFUN1.apply_at g k) :
    f = g :=
  finseq_ext hf hg hlen fun k hk => by
    obtain ⟨hkN, h1k, hkl⟩ := (mem_dom_iff hf).mp hk
    exact happ k hkN h1k hkl

/-- `FINSEQ_5:14` (`Th14`): `len f = 1 → f = <*f/.1*>`. -/
theorem th14 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hlen : FINSEQ_1.len f = FUNCT_3.one) :
    f = FINSEQ_1.singletonSeq (PARTFUN1.apply_at f FUNCT_3.one) :=
  (FINSEQ_1.th40 hf).mpr ⟨hlen, rfl⟩

/-- `FINSEQ_5:15` (`Th15`): `(<*p*> ^ f)/.1 = p`. -/
theorem th15 {p f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    PARTFUN1.apply_at (FINSEQ_1.concat (FINSEQ_1.singletonSeq p) f) FUNCT_3.one = p := by
  show FUNCT_1.apply (FINSEQ_1.concat (FINSEQ_1.singletonSeq p) f) FUNCT_3.one = p
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq p) :=
    (mem_dom_iff (FINSEQ_1.singletonSeq_isFinSequence p)).mpr ⟨one_isNatural, XXREAL_0.le_refl (re one_isReal), by rw [FINSEQ_1.len_singletonSeq]; exact XXREAL_0.le_refl (re one_isReal)⟩
  rw [(FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence p) hf).2.1 FUNCT_3.one h1d,
    ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence p)).mp rfl).2]

/-- `FINSEQ_5:16` (`Th16`): `len (f | i) ≤ len f`. -/
theorem th16 {f i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hi : ORDINAL1.isNatural i) :
    FINSEQ_1.len (FINSEQ_1.cut f i) ≤ᵉ FINSEQ_1.len f := by
  rcases XXREAL_0.le_connected (re (nat_isReal hi)) (re (nat_isReal (FINSEQ_1.len_isNatural hf))) with hle | hle
  · rw [FINSEQ_1.th59 hf hi hle]; exact hle
  · rw [FINSEQ_1.th58 hf hi hle]; exact XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hf)))

/-- `FINSEQ_5:17` (`Th17`): `len (f | i) ≤ i`. -/
theorem th17 {f i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hi : ORDINAL1.isNatural i) :
    FINSEQ_1.len (FINSEQ_1.cut f i) ≤ᵉ i := by
  rcases XXREAL_0.le_connected (re (nat_isReal hi)) (re (nat_isReal (FINSEQ_1.len_isNatural hf))) with hle | hle
  · rw [FINSEQ_1.th59 hf hi hle]; exact XXREAL_0.le_refl (re (nat_isReal hi))
  · rw [FINSEQ_1.th58 hf hi hle]; exact hle

/-- `FINSEQ_5:18` (`Th18`): `dom (f | i) ⊆ dom f`. -/
theorem th18 {f i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hi : ORDINAL1.isNatural i) :
    RELAT_1.dom (FINSEQ_1.cut f i) ⊆ RELAT_1.dom f := by
  rw [dom_eq_seg (FINSEQ_1.cut_isFinSequence hf hi), dom_eq_seg hf]
  exact (FINSEQ_1.th5 (FINSEQ_1.len_isNatural (FINSEQ_1.cut_isFinSequence hf hi)) (FINSEQ_1.len_isNatural hf)).mp (th16 hf hi)

/-- `FINSEQ_5:19` (`Th19`): `rng (f | i) ⊆ rng f`. -/
theorem th19 {f i : TarskiSet.{u}} (_hf : FINSEQ_1.isFinSequence f) (_hi : ORDINAL1.isNatural i) :
    RELAT_1.rng (FINSEQ_1.cut f i) ⊆ RELAT_1.rng f :=
  RELAT_1.th70

/-- `FINSEQ_5:20` (`Th20`): for non-empty `f`, `f | 1 = <*f/.1*>`. -/
theorem th20 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hne : f ≠ ∅) :
    FINSEQ_1.cut f FUNCT_3.one = FINSEQ_1.singletonSeq (PARTFUN1.apply_at f FUNCT_3.one) := by
  have h1len := nat_ge_one_of_ne_zero (FINSEQ_1.len_isNatural hf) (len_ne_zero_of_nonempty hf hne)
  have hcut := FINSEQ_1.cut_isFinSequence hf one_isNatural
  have hlen : FINSEQ_1.len (FINSEQ_1.cut f FUNCT_3.one) = FUNCT_3.one := FINSEQ_1.th59 hf one_isNatural h1len
  rw [th14 hcut hlen]
  have h1s : FUNCT_3.one ∈ FINSEQ_1.Seg FUNCT_3.one := (FINSEQ_1.th1 one_isNatural).mpr ⟨XXREAL_0.le_refl (re one_isReal), XXREAL_0.le_refl (re one_isReal)⟩
  show FINSEQ_1.singletonSeq (FUNCT_1.apply (RELAT_1.restrict f (FINSEQ_1.Seg FUNCT_3.one)) FUNCT_3.one) = _
  rw [FUNCT_1.th49 hf.1.2 h1s]; rfl

/-- `FINSEQ_5:21`: `i + 1 = len f → f = (f | i) ^ <*f/.len f*>`. -/
theorem th21 {f i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hi : ORDINAL1.isNatural i)
    (heq : i +ᶜ FUNCT_3.one = FINSEQ_1.len f) :
    f = FINSEQ_1.concat (FINSEQ_1.cut f i) (FINSEQ_1.singletonSeq (PARTFUN1.apply_at f (FINSEQ_1.len f))) := by
  have hdom : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
    rw [heq]; exact (th6 hf (fun h0 => by rw [h0, FINSEQ_1.len_empty] at heq; exact zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (by rw [← heq, XCMPLX_0.add_comm (rc (nat_isReal hi)) (rc one_isReal)]; exact NAT_1.th11 one_isNatural hi)))).2
  have h := th10 hf (FINSEQ_1.cut_isFinSequence hf hi) hi hdom rfl
  rw [heq, ← dom_eq_seg hf, RELAT_1.th68 hf.1.1 (fun _ x => x)] at h
  exact h

/-- Registration (`FINSEQ_5` line 374): `f | i` is one-to-one when `f` is one-to-one. -/
theorem cut_isOneToOne {f i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (h11 : FUNCT_1.isOneToOne f) :
    FUNCT_1.isOneToOne (FINSEQ_1.cut f i) :=
  FUNCT_1.th52 hf.1.2 h11

-- ============================================================================
-- Restrictions, drops, and `f -: p` (Th22–Th48, Def1)
-- ============================================================================

/-- `FINSEQ_5:22` (`Th22`): `i ≤ len f → (f ^ g) | i = f | i`. -/
theorem th22 {f g i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hg : FINSEQ_1.isFinSequence g)
    (hi : ORDINAL1.isNatural i) (hle : i ≤ᵉ FINSEQ_1.len f) :
    FINSEQ_1.cut (FINSEQ_1.concat f g) i = FINSEQ_1.cut f i := by
  have hfg := FINSEQ_1.concat_isFinSequence hf hg
  have hle_fg : i ≤ᵉ FINSEQ_1.len (FINSEQ_1.concat f g) := by
    rw [FINSEQ_1.th22 hf hg]
    exact le_trans_r (nat_isReal hi) (nat_isReal (FINSEQ_1.len_isNatural hf)) (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hf) (FINSEQ_1.len_isNatural hg))) hle (NAT_1.th11 (FINSEQ_1.len_isNatural hf) (FINSEQ_1.len_isNatural hg))
  have h1 := FINSEQ_1.cut_isFinSequence hfg hi; have h2 := FINSEQ_1.cut_isFinSequence hf hi
  refine finseq_ext h1 h2 (by rw [FINSEQ_1.th59 hfg hi hle_fg, FINSEQ_1.th59 hf hi hle]) fun k hk => ?_
  obtain ⟨hkN, h1k, hki⟩ := (mem_dom_iff h1).mp hk
  rw [FINSEQ_1.th59 hfg hi hle_fg] at hki
  have hk_seg : k ∈ FINSEQ_1.Seg i := (FINSEQ_1.th1 hkN).mpr ⟨h1k, hki⟩
  have hk_f : k ∈ RELAT_1.dom f := (mem_dom_iff hf).mpr ⟨hkN, h1k, le_trans_r (nat_isReal hkN) (nat_isReal hi) (nat_isReal (FINSEQ_1.len_isNatural hf)) hki hle⟩
  show FUNCT_1.apply (RELAT_1.restrict (FINSEQ_1.concat f g) (FINSEQ_1.Seg i)) k = FUNCT_1.apply (RELAT_1.restrict f (FINSEQ_1.Seg i)) k
  rw [FUNCT_1.th49 hfg.1.2 hk_seg, FUNCT_1.th49 hf.1.2 hk_seg, (FINSEQ_1.def7 hf hg).2.1 k hk_f]

/-- `FINSEQ_5:23`: `(f ^ g) | (len f) = f`. -/
theorem th23 {f g : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hg : FINSEQ_1.isFinSequence g) :
    FINSEQ_1.cut (FINSEQ_1.concat f g) (FINSEQ_1.len f) = f := by
  rw [th22 hf hg (FINSEQ_1.len_isNatural hf) (XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hf)))),
    FINSEQ_1.th58 hf (FINSEQ_1.len_isNatural hf) (XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hf))))]

/-- `FINSEQ_5:24`: `p ∈ rng f → (f -| p) ^ <*p*> = f | (p..f)`. -/
theorem th24 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hp : p ∈ RELAT_1.rng f) :
    FINSEQ_1.concat (FINSEQ_4.prefixBefore f p) (FINSEQ_1.singletonSeq p) = FINSEQ_1.cut f (FINSEQ_4.indexOf p f) := by
  have hidN := FINSEQ_4.def4_isNatural hf (x := p)
  have hdom := FINSEQ_4.th20 hf hp
  obtain ⟨_, h1id, hid_le⟩ := (mem_dom_iff hf).mp hdom
  obtain ⟨k, hkN, hk_eq⟩ := (NAT_1.th6 hidN).resolve_left (fun h0 => zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (h0 ▸ h1id)))
  have hsub : k = FINSEQ_4.indexOf p f -ᶜ FUNCT_3.one := by rw [hk_eq, add_sub_c (nat_isReal hkN) one_isReal]
  have hpref : FINSEQ_4.prefixBefore f p = RELAT_1.restrict f (FINSEQ_1.Seg k) := (FINSEQ_4.th33 hp hsub).symm
  have h10 := th10 hf (FINSEQ_4.prefixBefore_isFinSequence hf hp) hkN (hk_eq ▸ hdom) hpref
  rw [← hk_eq, FINSEQ_4.th19 hf hp] at h10
  exact h10.symm

/-- `FINSEQ_5:25`: `len (f /^ i) ≤ len f`. -/
theorem th25 {f i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hi : ORDINAL1.isNatural i) :
    FINSEQ_1.len (RFINSEQ.drop f i) ≤ᵉ FINSEQ_1.len f := by
  rcases XXREAL_0.le_connected (re (nat_isReal hi)) (re (nat_isReal (FINSEQ_1.len_isNatural hf))) with hle | hle
  · rw [(RFINSEQ.def1_pos hf hi hle).1]
    obtain ⟨k, hk, hfk⟩ := NAT_1.th10 hi (FINSEQ_1.len_isNatural hf) hle
    rw [hfk, add_sub_left_c (nat_isReal hi) (nat_isReal hk), XCMPLX_0.add_comm (rc (nat_isReal hi)) (rc (nat_isReal hk))]
    exact NAT_1.th11 hk hi
  · by_cases heq : i = FINSEQ_1.len f
    · rw [heq, (RFINSEQ.def1_pos hf (FINSEQ_1.len_isNatural hf) (XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hf))))).1,
        XCMPLX_1.th14 (rc (nat_isReal (FINSEQ_1.len_isNatural hf)))]
      exact NAT_1.th2 (FINSEQ_1.len_isNatural hf)
    · rw [RFINSEQ.drop_eq_empty_of_lt hf hi ⟨hle, Ne.symm heq⟩, FINSEQ_1.len_empty]
      exact NAT_1.th2 (FINSEQ_1.len_isNatural hf)

/-- `FINSEQ_5:26` (`Th26`): `i ∈ dom (f /^ n) → n + i ∈ dom f`. -/
theorem th26 {f n i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hn : ORDINAL1.isNatural n)
    (hi : i ∈ RELAT_1.dom (RFINSEQ.drop f n)) : n +ᶜ i ∈ RELAT_1.dom f := by
  have hle : n ≤ᵉ FINSEQ_1.len f := Classical.byContradiction fun hnot => by
    rw [RFINSEQ.def1_neg (fun h => hnot h.1), dom_empty_eq] at hi
    exact (XBOOLE_0.empty_iff i).mp hi
  obtain ⟨hlen, _⟩ := RFINSEQ.def1_pos hf hn hle
  obtain ⟨hiN, h1i, hilen⟩ := (mem_dom_iff (RFINSEQ.drop_isFinSequence f n)).mp hi
  rw [hlen] at hilen
  refine (mem_dom_iff hf).mpr ⟨NAT_1.add_isNatural hn hiN, ?_, ?_⟩
  · exact le_trans_r one_isReal (nat_isReal hiN) (nat_isReal (NAT_1.add_isNatural hn hiN)) h1i
      (by rw [XCMPLX_0.add_comm (rc (nat_isReal hn)) (rc (nat_isReal hiN))]; exact NAT_1.th11 hiN hn)
  · have h := XREAL_1.th7 (nat_isReal hiN) (XREAL_0.sub_isReal (nat_isReal (FINSEQ_1.len_isNatural hf)) (nat_isReal hn)) (nat_isReal hn) (nat_isReal hn) hilen (XXREAL_0.le_refl (re (nat_isReal hn)))
    rwa [XCMPLX_0.add_comm (rc (nat_isReal hiN)) (rc (nat_isReal hn)), sub_add_c (nat_isReal (FINSEQ_1.len_isNatural hf)) (nat_isReal hn)] at h

/-- `FINSEQ_5:27` (`Th27`): `i ∈ dom (f /^ n) → (f /^ n)/.i = f/.(n + i)`. -/
theorem th27 {f n i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hn : ORDINAL1.isNatural n)
    (hi : i ∈ RELAT_1.dom (RFINSEQ.drop f n)) :
    PARTFUN1.apply_at (RFINSEQ.drop f n) i = PARTFUN1.apply_at f (n +ᶜ i) := by
  have hle : n ≤ᵉ FINSEQ_1.len f := Classical.byContradiction fun hnot => by
    rw [RFINSEQ.def1_neg (fun h => hnot h.1), dom_empty_eq] at hi
    exact (XBOOLE_0.empty_iff i).mp hi
  have hiN := ((mem_dom_iff (RFINSEQ.drop_isFinSequence f n)).mp hi).1
  show FUNCT_1.apply (RFINSEQ.drop f n) i = FUNCT_1.apply f (n +ᶜ i)
  rw [(RFINSEQ.def1_pos hf hn hle).2 i hi, XCMPLX_0.add_comm (rc (nat_isReal hiN)) (rc (nat_isReal hn))]

/-- `FINSEQ_5:28` (`Th28`): `f /^ 0 = f`. -/
theorem th28 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) : RFINSEQ.drop f ∅ = f := by
  obtain ⟨hlen, happ⟩ := RFINSEQ.def1_pos hf zero_isNatural (NAT_1.th2 (FINSEQ_1.len_isNatural hf))
  rw [sub_zero_r (nat_isReal (FINSEQ_1.len_isNatural hf))] at hlen
  refine finseq_ext (RFINSEQ.drop_isFinSequence f ∅) hf hlen fun k hk => ?_
  have hkN := ((mem_dom_iff (RFINSEQ.drop_isFinSequence f ∅)).mp hk).1
  rw [happ k hk, add_zero_r (nat_isReal hkN)]

/-- `FINSEQ_5:29`: for non-empty `f`, `f = <*f/.1*> ^ (f /^ 1)`. -/
theorem th29 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hne : f ≠ ∅) :
    f = FINSEQ_1.concat (FINSEQ_1.singletonSeq (PARTFUN1.apply_at f FUNCT_3.one)) (RFINSEQ.drop f FUNCT_3.one) := by
  rw [← th20 hf hne, RFINSEQ.th8 hf one_isNatural]

/-- `FINSEQ_5:30`: `i + 1 = len f → f /^ i = <*f/.len f*>`. -/
theorem th30 {f i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hi : ORDINAL1.isNatural i)
    (heq : i +ᶜ FUNCT_3.one = FINSEQ_1.len f) :
    RFINSEQ.drop f i = FINSEQ_1.singletonSeq (PARTFUN1.apply_at f (FINSEQ_1.len f)) := by
  have hle : i ≤ᵉ FINSEQ_1.len f := heq ▸ NAT_1.th11 hi one_isNatural
  obtain ⟨hlen, happ⟩ := RFINSEQ.def1_pos hf hi hle
  have hlen1 : FINSEQ_1.len (RFINSEQ.drop f i) = FUNCT_3.one := by
    rw [hlen, ← heq, add_sub_left_c (nat_isReal hi) one_isReal]
  rw [th14 (RFINSEQ.drop_isFinSequence f i) hlen1]
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (RFINSEQ.drop f i) :=
    (mem_dom_iff (RFINSEQ.drop_isFinSequence f i)).mpr ⟨one_isNatural, XXREAL_0.le_refl (re one_isReal), hlen1.symm ▸ XXREAL_0.le_refl (re one_isReal)⟩
  show FINSEQ_1.singletonSeq (FUNCT_1.apply (RFINSEQ.drop f i) FUNCT_3.one) = _
  rw [happ FUNCT_3.one h1d, XCMPLX_0.add_comm (rc one_isReal) (rc (nat_isReal hi)), heq]; rfl

/-- `FINSEQ_5:31` (`Th31`): `j + 1 = i ∧ i ∈ dom f → <*f/.i*> ^ (f /^ i) = f /^ j`. -/
theorem th31 {f i j : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (heq : j +ᶜ FUNCT_3.one = i) (hdom : i ∈ RELAT_1.dom f) :
    FINSEQ_1.concat (FINSEQ_1.singletonSeq (PARTFUN1.apply_at f i)) (RFINSEQ.drop f i) = RFINSEQ.drop f j := by
  have hile : i ≤ᵉ FINSEQ_1.len f := ((mem_dom_iff hf).mp hdom).2.2
  have hjle : j ≤ᵉ FINSEQ_1.len f := le_trans_r (nat_isReal hj) (nat_isReal hi) (nat_isReal (FINSEQ_1.len_isNatural hf)) (heq ▸ NAT_1.th11 hj one_isNatural) hile
  obtain ⟨hlen_i, happ_i⟩ := RFINSEQ.def1_pos hf hi hile
  obtain ⟨hlen_j, happ_j⟩ := RFINSEQ.def1_pos hf hj hjle
  have hcat := FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence (PARTFUN1.apply_at f i)) (RFINSEQ.drop_isFinSequence f i)
  have hlen : FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.singletonSeq (PARTFUN1.apply_at f i)) (RFINSEQ.drop f i)) = FINSEQ_1.len (RFINSEQ.drop f j) := by
    rw [th8 (RFINSEQ.drop_isFinSequence f i), hlen_i, hlen_j, ← heq,
      XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_1.th160 (rc (nat_isReal hj)) (rc one_isReal), XCMPLX_0.def8,
      XCMPLX_0.add_comm (rc (XREAL_0.neg_isReal one_isReal)) (rc (XREAL_0.neg_isReal (nat_isReal hj))),
      XCMPLX_0.add_comm (rc one_isReal) (rc (XREAL_0.add_isReal (nat_isReal (FINSEQ_1.len_isNatural hf)) (XREAL_0.add_isReal (XREAL_0.neg_isReal (nat_isReal hj)) (XREAL_0.neg_isReal one_isReal)))),
      ← XCMPLX_1.th1 (rc (nat_isReal (FINSEQ_1.len_isNatural hf))) (rc (XREAL_0.add_isReal (XREAL_0.neg_isReal (nat_isReal hj)) (XREAL_0.neg_isReal one_isReal))) (rc one_isReal),
      ← XCMPLX_1.th1 (rc (XREAL_0.neg_isReal (nat_isReal hj))) (rc (XREAL_0.neg_isReal one_isReal)) (rc one_isReal),
      XCMPLX_0.add_comm (rc (XREAL_0.neg_isReal one_isReal)) (rc one_isReal), XCMPLX_0.def6 (rc one_isReal), add_zero_r (XREAL_0.neg_isReal (nat_isReal hj))]
  refine finseq_ext hcat (RFINSEQ.drop_isFinSequence f j) hlen fun k hk => ?_
  have hkj : k ∈ RELAT_1.dom (RFINSEQ.drop f j) := by rwa [dom_eq_seg hcat, hlen, ← dom_eq_seg (RFINSEQ.drop_isFinSequence f j)] at hk
  obtain ⟨hkN, h1k, _⟩ := (mem_dom_iff hcat).mp hk
  by_cases hk1 : k = FUNCT_3.one
  · rw [hk1, happ_j FUNCT_3.one (hk1 ▸ hkj), XCMPLX_0.add_comm (rc one_isReal) (rc (nat_isReal hj)), heq]
    exact th15 (RFINSEQ.drop_isFinSequence f i)
  · obtain ⟨m, hmN, hm_eq⟩ := (NAT_1.th6 hkN).resolve_left (fun h0 => zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (h0 ▸ h1k)))
    have hm_ne0 : m ≠ ∅ := fun h0 => hk1 (by rw [hm_eq, h0, zero_add_r one_isReal])
    have h1m := nat_ge_one_of_ne_zero hmN hm_ne0
    have hm_dom : m ∈ RELAT_1.dom (RFINSEQ.drop f i) := by
      refine (mem_dom_iff (RFINSEQ.drop_isFinSequence f i)).mpr ⟨hmN, h1m, ?_⟩
      have hkl := ((mem_dom_iff hcat).mp hk).2.2
      rw [th8 (RFINSEQ.drop_isFinSequence f i), hm_eq, XCMPLX_0.add_comm (rc (nat_isReal hmN)) (rc one_isReal)] at hkl
      exact (XREAL_1.th6 (nat_isReal hmN) (nat_isReal (FINSEQ_1.len_isNatural (RFINSEQ.drop_isFinSequence f i))) one_isReal).mpr (by rwa [XCMPLX_0.add_comm (rc one_isReal) (rc (nat_isReal hmN)), XCMPLX_0.add_comm (rc one_isReal) (rc (nat_isReal (FINSEQ_1.len_isNatural (RFINSEQ.drop_isFinSequence f i))))] at hkl)
    have hright := (FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence (PARTFUN1.apply_at f i)) (RFINSEQ.drop_isFinSequence f i)).2.2 m hm_dom
    rw [FINSEQ_1.len_singletonSeq] at hright
    rw [hm_eq, XCMPLX_0.add_comm (rc (nat_isReal hmN)) (rc one_isReal), hright,
      happ_i m hm_dom, happ_j (FUNCT_3.one +ᶜ m) (by rw [XCMPLX_0.add_comm (rc one_isReal) (rc (nat_isReal hmN)), ← hm_eq]; exact hkj),
      ← heq, XCMPLX_1.th1 (rc (nat_isReal hmN)) (rc (nat_isReal hj)) (rc one_isReal),
      XCMPLX_0.add_comm (rc (nat_isReal hmN)) (rc (nat_isReal hj)),
      ← XCMPLX_1.th1 (rc (nat_isReal hj)) (rc (nat_isReal hmN)) (rc one_isReal),
      XCMPLX_0.add_comm (rc (nat_isReal hmN)) (rc one_isReal),
      XCMPLX_0.add_comm (rc (nat_isReal hj)) (rc (XREAL_0.add_isReal one_isReal (nat_isReal hmN)))]

/-- `FINSEQ_5:32` (`Th32`): `len f ≤ i → f /^ i = ∅`. -/
theorem th32 {f i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hi : ORDINAL1.isNatural i)
    (hle : FINSEQ_1.len f ≤ᵉ i) : RFINSEQ.drop f i = ∅ := by
  by_cases heq : i = FINSEQ_1.len f
  · have hlen0 : FINSEQ_1.len (RFINSEQ.drop f i) = ∅ := by
      rw [heq, (RFINSEQ.def1_pos hf (FINSEQ_1.len_isNatural hf) (XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hf))))).1,
        XCMPLX_1.th14 (rc (nat_isReal (FINSEQ_1.len_isNatural hf)))]
    exact Classical.byContradiction fun hne => len_ne_zero_of_nonempty (RFINSEQ.drop_isFinSequence f i) hne hlen0
  · exact RFINSEQ.drop_eq_empty_of_lt hf hi ⟨hle, Ne.symm heq⟩

/-- `FINSEQ_5:33` (`Th33`): `rng (f /^ n) ⊆ rng f`. -/
theorem th33 {f n : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hn : ORDINAL1.isNatural n) :
    RELAT_1.rng (RFINSEQ.drop f n) ⊆ RELAT_1.rng f := by
  intro y hy
  obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (RFINSEQ.drop_isFinSequence f n).1.2).mp hy
  rw [show FUNCT_1.apply (RFINSEQ.drop f n) i = FUNCT_1.apply f (n +ᶜ i) from th27 hf hn hi]
  exact (FUNCT_1.def3 hf.1.2).mpr ⟨n +ᶜ i, th26 hf hn hi, rfl⟩

/-- Registration (`FINSEQ_5` line 642): `f /^ i` is one-to-one when `f` is one-to-one. -/
theorem drop_isOneToOne {f i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hi : ORDINAL1.isNatural i) (h11 : FUNCT_1.isOneToOne f) :
    FUNCT_1.isOneToOne (RFINSEQ.drop f i) := by
  intro x1 x2 hx1 hx2 heq
  have hx1N := ((mem_dom_iff (RFINSEQ.drop_isFinSequence f i)).mp hx1).1
  have hx2N := ((mem_dom_iff (RFINSEQ.drop_isFinSequence f i)).mp hx2).1
  rw [show FUNCT_1.apply (RFINSEQ.drop f i) x1 = FUNCT_1.apply f (i +ᶜ x1) from th27 hf hi hx1,
    show FUNCT_1.apply (RFINSEQ.drop f i) x2 = FUNCT_1.apply f (i +ᶜ x2) from th27 hf hi hx2] at heq
  have hsum := h11 _ _ (th26 hf hi hx1) (th26 hf hi hx2) heq
  rw [XCMPLX_0.add_comm (rc (nat_isReal hi)) (rc (nat_isReal hx1N)),
    XCMPLX_0.add_comm (rc (nat_isReal hi)) (rc (nat_isReal hx2N))] at hsum
  exact XCMPLX_1.th2 (rc (nat_isReal hx1N)) (rc (nat_isReal hx2N)) (rc (nat_isReal hi)) hsum

/-- `FINSEQ_5:34` (`Th34`): for one-to-one `f`, `rng (f | n)` misses `rng (f /^ n)`. -/
theorem th34 {f n : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hn : ORDINAL1.isNatural n)
    (h11 : FUNCT_1.isOneToOne f) :
    XBOOLE_0.misses (RELAT_1.rng (FINSEQ_1.cut f n)) (RELAT_1.rng (RFINSEQ.drop f n)) := by
  refine Classical.byContradiction fun hmeet => ?_
  obtain ⟨y, hy1, hy2⟩ := (XBOOLE_0.th3 _ _).mp hmeet
  obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (FINSEQ_1.cut_isFinSequence hf hn).1.2).mp hy1
  obtain ⟨j, hj, hj_eq⟩ := (FUNCT_1.def3 (RFINSEQ.drop_isFinSequence f n).1.2).mp hy2
  obtain ⟨hiN, h1i, hil⟩ := (mem_dom_iff (FINSEQ_1.cut_isFinSequence hf hn)).mp hi
  have hin : i ≤ᵉ n := le_trans_r (nat_isReal hiN) (nat_isReal (FINSEQ_1.len_isNatural (FINSEQ_1.cut_isFinSequence hf hn))) (nat_isReal hn) hil (th17 hf hn)
  have hi_seg : i ∈ FINSEQ_1.Seg n := (FINSEQ_1.th1 hiN).mpr ⟨h1i, hin⟩
  have hi_f : i ∈ RELAT_1.dom f := th18 hf hn i hi
  have hj_f : n +ᶜ j ∈ RELAT_1.dom f := th26 hf hn hj
  obtain ⟨hjN, h1j, _⟩ := (mem_dom_iff (RFINSEQ.drop_isFinSequence f n)).mp hj
  have heq_f : FUNCT_1.apply f i = FUNCT_1.apply f (n +ᶜ j) := by
    rw [← FUNCT_1.th49 hf.1.2 hi_seg, ← show FUNCT_1.apply (RFINSEQ.drop f n) j = FUNCT_1.apply f (n +ᶜ j) from th27 hf hn hj]
    exact hj_eq
  have hij := h11 i (n +ᶜ j) hi_f hj_f heq_f
  have hlt : n <ᵉ n +ᶜ j := XREAL_1.th29 (nat_isReal hjN) (nat_isReal hn) (lt_of_le_of_lt_r zero_isReal zero_isReal (nat_isReal hjN) (XXREAL_0.le_refl (re zero_isReal)) (⟨NAT_1.th2 hjN, fun h0 => zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (h0 ▸ h1j))⟩))
  rw [← hij] at hlt
  exact hlt.2 (le_antisymm_r (nat_isReal hn) (nat_isReal hiN) hlt.1 hin)

/-- `FINSEQ_5:35`: `p ∈ rng f → f |-- p = f /^ (p..f)`. -/
theorem th35 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hp : p ∈ RELAT_1.rng f) :
    FINSEQ_4.suffixAfter f p = RFINSEQ.drop f (FINSEQ_4.indexOf p f) := by
  have hidN := FINSEQ_4.def4_isNatural hf (x := p)
  have hle : FINSEQ_4.indexOf p f ≤ᵉ FINSEQ_1.len f := ((mem_dom_iff hf).mp (FINSEQ_4.th20 hf hp)).2.2
  obtain ⟨hlen_s, happ_s⟩ := FINSEQ_4.def6 hf hp
  obtain ⟨hlen_d, happ_d⟩ := RFINSEQ.def1_pos hf hidN hle
  refine finseq_ext (FINSEQ_4.suffixAfter_isFinSequence hf hp) (RFINSEQ.drop_isFinSequence f (FINSEQ_4.indexOf p f)) (hlen_s.trans hlen_d.symm) fun k hk => ?_
  have hkd : k ∈ RELAT_1.dom (RFINSEQ.drop f (FINSEQ_4.indexOf p f)) := by
    rwa [dom_eq_seg (FINSEQ_4.suffixAfter_isFinSequence hf hp), hlen_s, ← hlen_d, ← dom_eq_seg (RFINSEQ.drop_isFinSequence f (FINSEQ_4.indexOf p f))] at hk
  rw [happ_s k hk, happ_d k hkd]

/-- `FINSEQ_5:36` (`Th36`): `(f ^ g) /^ (len f + i) = g /^ i`. -/
theorem th36 {f g i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hg : FINSEQ_1.isFinSequence g)
    (hi : ORDINAL1.isNatural i) :
    RFINSEQ.drop (FINSEQ_1.concat f g) (FINSEQ_1.len f +ᶜ i) = RFINSEQ.drop g i := by
  have hfg := FINSEQ_1.concat_isFinSequence hf hg
  have hfiN := NAT_1.add_isNatural (FINSEQ_1.len_isNatural hf) hi
  rcases XXREAL_0.le_connected (re (nat_isReal hi)) (re (nat_isReal (FINSEQ_1.len_isNatural hg))) with hle | hle
  · have hle_fg : FINSEQ_1.len f +ᶜ i ≤ᵉ FINSEQ_1.len (FINSEQ_1.concat f g) := by
      rw [FINSEQ_1.th22 hf hg]
      exact XREAL_1.th7 (nat_isReal (FINSEQ_1.len_isNatural hf)) (nat_isReal (FINSEQ_1.len_isNatural hf)) (nat_isReal hi) (nat_isReal (FINSEQ_1.len_isNatural hg)) (XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hf)))) hle
    obtain ⟨hlen1, happ1⟩ := RFINSEQ.def1_pos hfg hfiN hle_fg
    obtain ⟨hlen2, happ2⟩ := RFINSEQ.def1_pos hg hi hle
    have hlen : FINSEQ_1.len (RFINSEQ.drop (FINSEQ_1.concat f g) (FINSEQ_1.len f +ᶜ i)) = FINSEQ_1.len (RFINSEQ.drop g i) := by
      rw [hlen1, hlen2, FINSEQ_1.th22 hf hg, XCMPLX_0.def8, XCMPLX_1.th160 (rc (nat_isReal (FINSEQ_1.len_isNatural hf))) (rc (nat_isReal hi)), XCMPLX_0.def8,
        XCMPLX_0.add_comm (rc (XREAL_0.neg_isReal (nat_isReal hi))) (rc (XREAL_0.neg_isReal (nat_isReal (FINSEQ_1.len_isNatural hf)))),
        XCMPLX_0.add_comm (rc (nat_isReal (FINSEQ_1.len_isNatural hf))) (rc (nat_isReal (FINSEQ_1.len_isNatural hg))),
        ← XCMPLX_1.th1 (rc (nat_isReal (FINSEQ_1.len_isNatural hg))) (rc (nat_isReal (FINSEQ_1.len_isNatural hf))) (rc (XREAL_0.add_isReal (XREAL_0.neg_isReal (nat_isReal (FINSEQ_1.len_isNatural hf))) (XREAL_0.neg_isReal (nat_isReal hi)))),
        XCMPLX_1.th1 (rc (nat_isReal (FINSEQ_1.len_isNatural hf))) (rc (XREAL_0.neg_isReal (nat_isReal (FINSEQ_1.len_isNatural hf)))) (rc (XREAL_0.neg_isReal (nat_isReal hi))),
        XCMPLX_0.def6 (rc (nat_isReal (FINSEQ_1.len_isNatural hf))), zero_add_r (XREAL_0.neg_isReal (nat_isReal hi)), ← XCMPLX_0.def8]
    refine finseq_ext (RFINSEQ.drop_isFinSequence _ _) (RFINSEQ.drop_isFinSequence g i) hlen fun k hk => ?_
    have hkg : k ∈ RELAT_1.dom (RFINSEQ.drop g i) := by
      rwa [dom_eq_seg (RFINSEQ.drop_isFinSequence _ _), hlen, ← dom_eq_seg (RFINSEQ.drop_isFinSequence g i)] at hk
    have hkN := ((mem_dom_iff (RFINSEQ.drop_isFinSequence g i)).mp hkg).1
    have hki_dom : i +ᶜ k ∈ RELAT_1.dom g := th26 hg hi hkg
    rw [happ1 k hk, happ2 k hkg, XCMPLX_0.add_comm (rc (nat_isReal hkN)) (rc (nat_isReal hfiN)),
      ← XCMPLX_1.th1 (rc (nat_isReal (FINSEQ_1.len_isNatural hf))) (rc (nat_isReal hi)) (rc (nat_isReal hkN)),
      (FINSEQ_1.def7 hf hg).2.2 (i +ᶜ k) hki_dom, XCMPLX_0.add_comm (rc (nat_isReal hi)) (rc (nat_isReal hkN))]
  · have hle_fg : FINSEQ_1.len (FINSEQ_1.concat f g) ≤ᵉ FINSEQ_1.len f +ᶜ i := by
      rw [FINSEQ_1.th22 hf hg]
      exact XREAL_1.th7 (nat_isReal (FINSEQ_1.len_isNatural hf)) (nat_isReal (FINSEQ_1.len_isNatural hf)) (nat_isReal (FINSEQ_1.len_isNatural hg)) (nat_isReal hi) (XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hf)))) hle
    rw [th32 hfg hfiN hle_fg, th32 hg hi hle]

/-- `FINSEQ_5:37`: `(f ^ g) /^ (len f) = g`. -/
theorem th37 {f g : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hg : FINSEQ_1.isFinSequence g) :
    RFINSEQ.drop (FINSEQ_1.concat f g) (FINSEQ_1.len f) = g := by
  have h := th36 hf hg zero_isNatural
  rwa [add_zero_r (nat_isReal (FINSEQ_1.len_isNatural hf)), th28 hg] at h

/-- `FINSEQ_5:38` (`Th38`): `p ∈ rng f → f/.(p..f) = p`. -/
theorem th38 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hp : p ∈ RELAT_1.rng f) :
    PARTFUN1.apply_at f (FINSEQ_4.indexOf p f) = p :=
  FINSEQ_4.th19 hf hp

/-- `FINSEQ_5:39` (`Th39`): `i ∈ dom f → (f/.i)..f ≤ i`. -/
theorem th39 {f i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hi : i ∈ RELAT_1.dom f) :
    FINSEQ_4.indexOf (PARTFUN1.apply_at f i) f ≤ᵉ i := by
  have hiN := ((mem_dom_iff hf).mp hi).1
  have hidN := FINSEQ_4.def4_isNatural hf (x := PARTFUN1.apply_at f i)
  rcases XXREAL_0.le_connected (re (nat_isReal hidN)) (re (nat_isReal hiN)) with hle | hle
  · exact hle
  · by_cases heq : i = FINSEQ_4.indexOf (PARTFUN1.apply_at f i) f
    · exact heq ▸ XXREAL_0.le_refl (re (nat_isReal hiN))
    · exact (FINSEQ_4.th24 hf hiN hi ⟨hle, heq⟩ rfl).elim

/-- `FINSEQ_5:40`: `p ∈ rng (f | i) → p..(f | i) = p..f`. -/
theorem th40 {f i p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hi : ORDINAL1.isNatural i)
    (hp : p ∈ RELAT_1.rng (FINSEQ_1.cut f i)) :
    FINSEQ_4.indexOf p (FINSEQ_1.cut f i) = FINSEQ_4.indexOf p f := by
  have hcut := FINSEQ_1.cut_isFinSequence hf hi
  have hpf : p ∈ RELAT_1.rng f := th19 hf hi p hp
  have h1 := FINSEQ_4.th20 hcut hp
  have h1N := FINSEQ_4.def4_isNatural hcut (x := p)
  have h2N := FINSEQ_4.def4_isNatural hf (x := p)
  have hle1 : FINSEQ_4.indexOf p f ≤ᵉ FINSEQ_4.indexOf p (FINSEQ_1.cut f i) := by
    have hdom_f : FINSEQ_4.indexOf p (FINSEQ_1.cut f i) ∈ RELAT_1.dom f := th18 hf hi _ h1
    have hseg : FINSEQ_4.indexOf p (FINSEQ_1.cut f i) ∈ FINSEQ_1.Seg i := by
      obtain ⟨hN, h1k, hkl⟩ := (mem_dom_iff hcut).mp h1
      exact (FINSEQ_1.th1 hN).mpr ⟨h1k, le_trans_r (nat_isReal hN) (nat_isReal (FINSEQ_1.len_isNatural hcut)) (nat_isReal hi) hkl (th17 hf hi)⟩
    have happ : FUNCT_1.apply f (FINSEQ_4.indexOf p (FINSEQ_1.cut f i)) = p := by
      rw [← FUNCT_1.th49 hf.1.2 hseg]; exact FINSEQ_4.th19 hcut hp
    have h39 := th39 hf hdom_f
    show FINSEQ_4.indexOf p f ≤ᵉ FINSEQ_4.indexOf p (FINSEQ_1.cut f i)
    rwa [show PARTFUN1.apply_at f (FINSEQ_4.indexOf p (FINSEQ_1.cut f i)) = p from happ] at h39
  have hle2 : FINSEQ_4.indexOf p (FINSEQ_1.cut f i) ≤ᵉ FINSEQ_4.indexOf p f := by
    have h2_dom_cut : FINSEQ_4.indexOf p f ∈ RELAT_1.dom (FINSEQ_1.cut f i) := by
      obtain ⟨_, h1k, _⟩ := (mem_dom_iff hf).mp (FINSEQ_4.th20 hf hpf)
      exact (mem_dom_iff hcut).mpr ⟨h2N, h1k, le_trans_r (nat_isReal h2N) (nat_isReal h1N) (nat_isReal (FINSEQ_1.len_isNatural hcut)) hle1 ((mem_dom_iff hcut).mp h1).2.2⟩
    have hseg : FINSEQ_4.indexOf p f ∈ FINSEQ_1.Seg i := by
      obtain ⟨hN, h1k, hkl⟩ := (mem_dom_iff hcut).mp h2_dom_cut
      exact (FINSEQ_1.th1 hN).mpr ⟨h1k, le_trans_r (nat_isReal hN) (nat_isReal (FINSEQ_1.len_isNatural hcut)) (nat_isReal hi) hkl (th17 hf hi)⟩
    have happ : FUNCT_1.apply (FINSEQ_1.cut f i) (FINSEQ_4.indexOf p f) = p := by
      show FUNCT_1.apply (RELAT_1.restrict f (FINSEQ_1.Seg i)) (FINSEQ_4.indexOf p f) = p
      rw [FUNCT_1.th49 hf.1.2 hseg, FINSEQ_4.th19 hf hpf]
    have h39 := th39 hcut h2_dom_cut
    rwa [show PARTFUN1.apply_at (FINSEQ_1.cut f i) (FINSEQ_4.indexOf p f) = p from happ] at h39
  exact le_antisymm_r (nat_isReal h1N) (nat_isReal h2N) hle2 hle1

/-- `FINSEQ_5:41`: `i ∈ dom f ∧ f` one-to-one `→ (f/.i)..f = i`. -/
theorem th41 {f i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (h11 : FUNCT_1.isOneToOne f)
    (hi : i ∈ RELAT_1.dom f) : FINSEQ_4.indexOf (PARTFUN1.apply_at f i) f = i :=
  th11 hf h11 hi

/-- `FINSEQ_5:def 1` (`Def1`): `f -: p = f | (p..f)`. -/
noncomputable def cutBefore (f p : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSEQ_1.cut f (FINSEQ_4.indexOf p f)

theorem cutBefore_isFinSequence {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSEQ_1.isFinSequence (cutBefore f p) :=
  FINSEQ_1.cut_isFinSequence hf (FINSEQ_4.def4_isNatural hf)

theorem cutBefore_isFinSequenceOf {D f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequenceOf D f) :
    FINSEQ_1.isFinSequenceOf D (cutBefore f p) :=
  FINSEQ_1.cut_isFinSequenceOf hf (FINSEQ_4.def4_isNatural hf.1)

/-- `FINSEQ_5:42` (`Th42`): `p ∈ rng f → len (f -: p) = p..f`. -/
theorem th42 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hp : p ∈ RELAT_1.rng f) :
    FINSEQ_1.len (cutBefore f p) = FINSEQ_4.indexOf p f :=
  FINSEQ_1.th59 hf (FINSEQ_4.def4_isNatural hf) ((mem_dom_iff hf).mp (FINSEQ_4.th20 hf hp)).2.2

/-- `FINSEQ_5:43` (`Th43`): `p ∈ rng f ∧ i ∈ Seg (p..f) → (f -: p)/.i = f/.i`. -/
theorem th43 {f p i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (_hp : p ∈ RELAT_1.rng f)
    (hi : i ∈ FINSEQ_1.Seg (FINSEQ_4.indexOf p f)) :
    PARTFUN1.apply_at (cutBefore f p) i = PARTFUN1.apply_at f i :=
  FUNCT_1.th49 hf.1.2 hi

/-- `FINSEQ_5:44`: `p ∈ rng f → (f -: p)/.1 = f/.1`. -/
theorem th44 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hp : p ∈ RELAT_1.rng f) :
    PARTFUN1.apply_at (cutBefore f p) FUNCT_3.one = PARTFUN1.apply_at f FUNCT_3.one := by
  have h1id := ((mem_dom_iff hf).mp (FINSEQ_4.th20 hf hp)).2.1
  exact th43 hf hp ((FINSEQ_1.th1 one_isNatural).mpr ⟨XXREAL_0.le_refl (re one_isReal), h1id⟩)

/-- `FINSEQ_5:45`: `p ∈ rng f → (f -: p)/.(p..f) = p`. -/
theorem th45 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hp : p ∈ RELAT_1.rng f) :
    PARTFUN1.apply_at (cutBefore f p) (FINSEQ_4.indexOf p f) = p := by
  have hidN := FINSEQ_4.def4_isNatural hf (x := p)
  have h1id := ((mem_dom_iff hf).mp (FINSEQ_4.th20 hf hp)).2.1
  rw [th43 hf hp ((FINSEQ_1.th1 hidN).mpr ⟨h1id, XXREAL_0.le_refl (re (nat_isReal hidN))⟩), th38 hf hp]

/-- `FINSEQ_5:46`: `x ∈ rng f ∧ p ∈ rng f ∧ x..f ≤ p..f → x ∈ rng (f -: p)`. -/
theorem th46 {f p x : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hx : x ∈ RELAT_1.rng f) (hp : p ∈ RELAT_1.rng f)
    (hle : FINSEQ_4.indexOf x f ≤ᵉ FINSEQ_4.indexOf p f) :
    x ∈ RELAT_1.rng (cutBefore f p) := by
  have hxN := FINSEQ_4.def4_isNatural hf (x := x)
  have hpN := FINSEQ_4.def4_isNatural hf (x := p)
  have h1x := ((mem_dom_iff hf).mp (FINSEQ_4.th20 hf hx)).2.1
  have hx_seg : FINSEQ_4.indexOf x f ∈ FINSEQ_1.Seg (FINSEQ_4.indexOf p f) := (FINSEQ_1.th1 hxN).mpr ⟨h1x, hle⟩
  have hx_dom : FINSEQ_4.indexOf x f ∈ RELAT_1.dom (cutBefore f p) := by
    rw [dom_eq_seg (cutBefore_isFinSequence hf), th42 hf hp]; exact hx_seg
  have happ : FUNCT_1.apply (cutBefore f p) (FINSEQ_4.indexOf x f) = x := by
    rw [show FUNCT_1.apply (cutBefore f p) (FINSEQ_4.indexOf x f) = PARTFUN1.apply_at (cutBefore f p) (FINSEQ_4.indexOf x f) from rfl,
      th43 hf hp hx_seg, th38 hf hx]
  exact (FUNCT_1.def3 (cutBefore_isFinSequence hf).1.2).mpr ⟨FINSEQ_4.indexOf x f, hx_dom, happ.symm⟩

/-- `FINSEQ_5:47`: `p ∈ rng f → f -: p ≠ ∅`. -/
theorem th47 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hp : p ∈ RELAT_1.rng f) :
    cutBefore f p ≠ ∅ := fun h0 => by
  have h1id := ((mem_dom_iff hf).mp (FINSEQ_4.th20 hf hp)).2.1
  have hlen := th42 hf hp
  rw [h0, FINSEQ_1.len_empty] at hlen
  exact zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (hlen ▸ h1id))

/-- `FINSEQ_5:48`: `rng (f -: p) ⊆ rng f`. -/
theorem th48 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    RELAT_1.rng (cutBefore f p) ⊆ RELAT_1.rng f :=
  th19 hf (FINSEQ_4.def4_isNatural hf)

/-- Registration (`FINSEQ_5` line 901): `f -: p` is one-to-one when `f` is one-to-one. -/
theorem cutBefore_isOneToOne {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (h11 : FUNCT_1.isOneToOne f) : FUNCT_1.isOneToOne (cutBefore f p) :=
  cut_isOneToOne hf h11


-- ============================================================================
-- `f :- p` (Def2, Th49–Th56)
-- ============================================================================

/-- `FINSEQ_5:def 2` (`Def2`): `f :- p = <*p*> ^ (f /^ (p..f))`. -/
noncomputable def cutAfter (f p : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSEQ_1.concat (FINSEQ_1.singletonSeq p) (RFINSEQ.drop f (FINSEQ_4.indexOf p f))

theorem cutAfter_isFinSequence (f p : TarskiSet.{u}) : FINSEQ_1.isFinSequence (cutAfter f p) :=
  FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence p) (RFINSEQ.drop_isFinSequence f (FINSEQ_4.indexOf p f))

theorem cutAfter_isFinSequenceOf {D f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequenceOf D f) (hp : p ∈ D) :
    FINSEQ_1.isFinSequenceOf D (cutAfter f p) :=
  FINSEQ_1.th75 (FINSEQ_1.th74 hp) (RFINSEQ.drop_isFinSequenceOf hf (FINSEQ_4.def4_isNatural hf.1))

/-- `FINSEQ_5:49` (`Th49`): `p ∈ rng f → ∃ i ∈ NAT, i + 1 = p..f ∧ f :- p = f /^ i`. -/
theorem th49 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hp : p ∈ RELAT_1.rng f) :
    ∃ i, i ∈ NUMBERS.NAT ∧ i +ᶜ FUNCT_3.one = FINSEQ_4.indexOf p f ∧ cutAfter f p = RFINSEQ.drop f i := by
  have hidN := FINSEQ_4.def4_isNatural hf (x := p)
  have hdom := FINSEQ_4.th20 hf hp
  have h1id := ((mem_dom_iff hf).mp hdom).2.1
  obtain ⟨i, hiN, hi_eq⟩ := (NAT_1.th6 hidN).resolve_left (fun h0 => zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (h0 ▸ h1id)))
  refine ⟨i, nat_mem_NAT hiN, hi_eq.symm, ?_⟩
  unfold cutAfter
  have h31 := th31 hf hidN hiN hi_eq.symm hdom
  rwa [th38 hf hp] at h31

/-- `FINSEQ_5:50` (`Th50`): `p ∈ rng f → len (f :- p) = len f - p..f + 1`. -/
theorem th50 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hp : p ∈ RELAT_1.rng f) :
    FINSEQ_1.len (cutAfter f p) = (FINSEQ_1.len f -ᶜ FINSEQ_4.indexOf p f) +ᶜ FUNCT_3.one := by
  have hidN := FINSEQ_4.def4_isNatural hf (x := p)
  have hle := ((mem_dom_iff hf).mp (FINSEQ_4.th20 hf hp)).2.2
  unfold cutAfter
  rw [th8 (RFINSEQ.drop_isFinSequence f (FINSEQ_4.indexOf p f)), (RFINSEQ.def1_pos hf hidN hle).1,
    XCMPLX_0.add_comm (rc one_isReal) (rc (XREAL_0.sub_isReal (nat_isReal (FINSEQ_1.len_isNatural hf)) (nat_isReal hidN)))]

/-- `FINSEQ_5:51` (`Th51`): `p ∈ rng f ∧ j + 1 ∈ dom (f :- p) → j + p..f ∈ dom f`. -/
theorem th51 {f p j : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hj : ORDINAL1.isNatural j)
    (hp : p ∈ RELAT_1.rng f) (hj1 : j +ᶜ FUNCT_3.one ∈ RELAT_1.dom (cutAfter f p)) :
    j +ᶜ FINSEQ_4.indexOf p f ∈ RELAT_1.dom f := by
  obtain ⟨i, hi_mem, hi_eq, hca⟩ := th49 hf hp
  have hiN := mem_NAT_nat hi_mem
  rw [hca] at hj1
  have h := th26 hf hiN hj1
  have heq : i +ᶜ (j +ᶜ FUNCT_3.one) = j +ᶜ FINSEQ_4.indexOf p f := by
    rw [← hi_eq, XCMPLX_1.th1 (rc (nat_isReal hiN)) (rc (nat_isReal hj)) (rc one_isReal),
      XCMPLX_0.add_comm (rc (nat_isReal hiN)) (rc (nat_isReal hj)),
      ← XCMPLX_1.th1 (rc (nat_isReal hj)) (rc (nat_isReal hiN)) (rc one_isReal)]
  rwa [heq] at h

/-- Registration (`FINSEQ_5` line 962): `f :- p` is non-empty. -/
theorem cutAfter_nonempty (f p : TarskiSet.{u}) : cutAfter f p ≠ ∅ := by
  refine (FINSEQ_1.th20 (cutAfter_isFinSequence f p)).mpr ?_
  unfold cutAfter; rw [th8 (RFINSEQ.drop_isFinSequence f (FINSEQ_4.indexOf p f))]
  exact NAT_1.th11 one_isNatural (FINSEQ_1.len_isNatural (RFINSEQ.drop_isFinSequence f (FINSEQ_4.indexOf p f)))

/-- `FINSEQ_5:52` (`Th52`): `p ∈ rng f ∧ j + 1 ∈ dom (f :- p) → (f :- p)/.(j + 1) = f/.(j + p..f)`. -/
theorem th52 {f p j : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hj : ORDINAL1.isNatural j)
    (hp : p ∈ RELAT_1.rng f) (hj1 : j +ᶜ FUNCT_3.one ∈ RELAT_1.dom (cutAfter f p)) :
    PARTFUN1.apply_at (cutAfter f p) (j +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f (j +ᶜ FINSEQ_4.indexOf p f) := by
  obtain ⟨i, hi_mem, hi_eq, hca⟩ := th49 hf hp
  have hiN := mem_NAT_nat hi_mem
  rw [hca] at hj1 ⊢
  rw [th27 hf hiN hj1]
  have heq : i +ᶜ (j +ᶜ FUNCT_3.one) = j +ᶜ FINSEQ_4.indexOf p f := by
    rw [← hi_eq, XCMPLX_1.th1 (rc (nat_isReal hiN)) (rc (nat_isReal hj)) (rc one_isReal),
      XCMPLX_0.add_comm (rc (nat_isReal hiN)) (rc (nat_isReal hj)),
      ← XCMPLX_1.th1 (rc (nat_isReal hj)) (rc (nat_isReal hiN)) (rc one_isReal)]
  rw [heq]

/-- `FINSEQ_5:53`: `(f :- p)/.1 = p`. -/
theorem th53 (f p : TarskiSet.{u}) : PARTFUN1.apply_at (cutAfter f p) FUNCT_3.one = p :=
  th15 (RFINSEQ.drop_isFinSequence f (FINSEQ_4.indexOf p f))

/-- `FINSEQ_5:54`: `p ∈ rng f → (f :- p)/.(len (f :- p)) = f/.(len f)`. -/
theorem th54 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hp : p ∈ RELAT_1.rng f) :
    PARTFUN1.apply_at (cutAfter f p) (FINSEQ_1.len (cutAfter f p)) = PARTFUN1.apply_at f (FINSEQ_1.len f) := by
  have hidN := FINSEQ_4.def4_isNatural hf (x := p)
  have hle := ((mem_dom_iff hf).mp (FINSEQ_4.th20 hf hp)).2.2
  obtain ⟨j, hjN, hj_eq⟩ := NAT_1.th10 hidN (FINSEQ_1.len_isNatural hf) hle
  have hlen : FINSEQ_1.len (cutAfter f p) = j +ᶜ FUNCT_3.one := by
    rw [th50 hf hp, hj_eq, add_sub_left_c (nat_isReal hidN) (nat_isReal hjN)]
  have hdom : j +ᶜ FUNCT_3.one ∈ RELAT_1.dom (cutAfter f p) := hlen ▸ (th6 (cutAfter_isFinSequence f p) (cutAfter_nonempty f p)).2
  rw [hlen, th52 hf hjN hp hdom, XCMPLX_0.add_comm (rc (nat_isReal hjN)) (rc (nat_isReal hidN)), ← hj_eq]

/-- `FINSEQ_5:55`: `p ∈ rng f → rng (f :- p) ⊆ rng f`. -/
theorem th55 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hp : p ∈ RELAT_1.rng f) :
    RELAT_1.rng (cutAfter f p) ⊆ RELAT_1.rng f := by
  obtain ⟨i, hi_mem, _, hca⟩ := th49 hf hp
  rw [hca]; exact th33 hf (mem_NAT_nat hi_mem)

/-- `FINSEQ_5:56`: `p ∈ rng f ∧ f` one-to-one `→ f :- p` one-to-one. -/
theorem th56 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hp : p ∈ RELAT_1.rng f)
    (h11 : FUNCT_1.isOneToOne f) : FUNCT_1.isOneToOne (cutAfter f p) := by
  obtain ⟨i, hi_mem, _, hca⟩ := th49 hf hp
  rw [hca]; exact drop_isOneToOne hf (mem_NAT_nat hi_mem) h11

-- ============================================================================
-- Reversal `Rev f` (Def3, Th57–Th66)
-- ============================================================================

/-- Existence of `Rev f` for any FinSequence `f`. -/
theorem rev_exists {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    ∃ g, FINSEQ_1.isFinSequence g ∧ FINSEQ_1.len g = FINSEQ_1.len f ∧
      ∀ i, i ∈ RELAT_1.dom g → FUNCT_1.apply g i = FUNCT_1.apply f ((FINSEQ_1.len f -ᶜ i) +ᶜ FUNCT_3.one) := by
  obtain ⟨g, hgf, hdom, happ⟩ := FUNCT_1.sch_Lambda (FINSEQ_1.Seg (FINSEQ_1.len f))
    (fun i => FUNCT_1.apply f ((FINSEQ_1.len f -ᶜ i) +ᶜ FUNCT_3.one))
  have hfs : FINSEQ_1.isFinSequence g := ⟨hgf, FINSEQ_1.len f, FINSEQ_1.len_isNatural hf, hdom⟩
  have hlen : FINSEQ_1.len g = FINSEQ_1.len f := FINSEQ_1.len_eq_of_dom hfs (FINSEQ_1.len_isNatural hf) hdom
  exact ⟨g, hfs, hlen, fun i hi => happ i (hdom ▸ hi)⟩

/-- `FINSEQ_5:def 3` (`Def3`): `Rev f`, the reversal of a finite sequence `f`. -/
noncomputable def Rev (f : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable (FINSEQ_1.isFinSequence f)
  if hf : FINSEQ_1.isFinSequence f then Classical.choose (rev_exists hf) else ∅

/-- Specification of `Rev f` (`FINSEQ_5:def 3`). -/
theorem def3 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSEQ_1.isFinSequence (Rev f) ∧ FINSEQ_1.len (Rev f) = FINSEQ_1.len f ∧
    ∀ i, i ∈ RELAT_1.dom (Rev f) → FUNCT_1.apply (Rev f) i = FUNCT_1.apply f ((FINSEQ_1.len f -ᶜ i) +ᶜ FUNCT_3.one) := by
  unfold Rev; rw [dite_eq_left hf]; exact Classical.choose_spec (rev_exists hf)

theorem rev_isFinSequence {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) : FINSEQ_1.isFinSequence (Rev f) :=
  (def3 hf).1

/-- `FINSEQ_5:57` (`Th57`): `dom f = dom (Rev f) ∧ rng f = rng (Rev f)`. -/
theorem th57 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    RELAT_1.dom f = RELAT_1.dom (Rev f) ∧ RELAT_1.rng f = RELAT_1.rng (Rev f) := by
  obtain ⟨hrf, hlen, happ⟩ := def3 hf
  have hdom : RELAT_1.dom f = RELAT_1.dom (Rev f) := by rw [dom_eq_seg hf, dom_eq_seg hrf, hlen]
  refine ⟨hdom, ?_⟩
  apply TARSKI.th1; intro y; constructor
  · intro hy
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hf.1.2).mp hy
    have hiN := ((mem_dom_iff hf).mp hi).1
    let j := (FINSEQ_1.len f -ᶜ i) +ᶜ FUNCT_3.one
    have hj_dom : j ∈ RELAT_1.dom (Rev f) := by
      rw [dom_eq_seg hrf, hlen]; exact th2 hiN (FINSEQ_1.len_isNatural hf) (dom_eq_seg hf ▸ hi)
    have hrev_j : (FINSEQ_1.len f -ᶜ j) +ᶜ FUNCT_3.one = i := by
      show (FINSEQ_1.len f -ᶜ ((FINSEQ_1.len f -ᶜ i) +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one = i
      have hL := nat_isReal (FINSEQ_1.len_isNatural hf); have hiR := nat_isReal hiN
      rw [XCMPLX_0.def8, XCMPLX_1.th160 (rc (XREAL_0.sub_isReal hL hiR)) (rc one_isReal), XCMPLX_0.def8,
        XCMPLX_1.th142 (rc hL) (rc hiR), XCMPLX_0.def8,
        XCMPLX_0.add_comm (rc (XREAL_0.neg_isReal one_isReal)) (rc (XREAL_0.add_isReal hiR (XREAL_0.neg_isReal hL))),
        ← XCMPLX_1.th1 (rc hL) (rc (XREAL_0.add_isReal (XREAL_0.add_isReal hiR (XREAL_0.neg_isReal hL)) (XREAL_0.neg_isReal one_isReal))) (rc one_isReal),
        ← XCMPLX_1.th1 (rc (XREAL_0.add_isReal hiR (XREAL_0.neg_isReal hL))) (rc (XREAL_0.neg_isReal one_isReal)) (rc one_isReal),
        XCMPLX_0.add_comm (rc (XREAL_0.neg_isReal one_isReal)) (rc one_isReal), XCMPLX_0.def6 (rc one_isReal),
        add_zero_r (XREAL_0.add_isReal hiR (XREAL_0.neg_isReal hL)),
        XCMPLX_0.add_comm (rc hiR) (rc (XREAL_0.neg_isReal hL)),
        XCMPLX_1.th1 (rc hL) (rc (XREAL_0.neg_isReal hL)) (rc hiR), XCMPLX_0.def6 (rc hL), zero_add_r hiR]
    exact (FUNCT_1.def3 hrf.1.2).mpr ⟨j, hj_dom, by rw [happ j hj_dom, hrev_j]⟩
  · intro hy
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hrf.1.2).mp hy
    have hiN := ((mem_dom_iff hrf).mp hi).1
    have hj_dom : (FINSEQ_1.len f -ᶜ i) +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
      rw [dom_eq_seg hf]; exact th2 hiN (FINSEQ_1.len_isNatural hf) (hlen ▸ dom_eq_seg hrf ▸ hi)
    exact (FUNCT_1.def3 hf.1.2).mpr ⟨_, hj_dom, happ i hi⟩

/-- `FINSEQ_5:58` (`Th58`): `i ∈ dom f → (Rev f).i = f.(len f - i + 1)`. -/
theorem th58 {f i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hi : i ∈ RELAT_1.dom f) :
    FUNCT_1.apply (Rev f) i = FUNCT_1.apply f ((FINSEQ_1.len f -ᶜ i) +ᶜ FUNCT_3.one) :=
  (def3 hf).2.2 i ((th57 hf).1 ▸ hi)

/-- `FINSEQ_5:59` (`Th59`): `i ∈ dom f ∧ i + j = len f + 1 → j ∈ dom (Rev f)`. -/
theorem th59 {f i j : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hdom : i ∈ RELAT_1.dom f) (hsum : i +ᶜ j = FINSEQ_1.len f +ᶜ FUNCT_3.one) :
    j ∈ RELAT_1.dom (Rev f) := by
  have hjeq : j = (FINSEQ_1.len f -ᶜ i) +ᶜ FUNCT_3.one := by
    have hL := nat_isReal (FINSEQ_1.len_isNatural hf); have hiR := nat_isReal hi; have hjR := nat_isReal hj
    have := congrArg (fun t => t -ᶜ i) hsum
    rw [add_sub_left_c hiR hjR] at this
    rw [this, XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_0.add_comm (rc hL) (rc one_isReal),
      ← XCMPLX_1.th1 (rc one_isReal) (rc hL) (rc (XREAL_0.neg_isReal hiR)),
      XCMPLX_0.add_comm (rc one_isReal) (rc (XREAL_0.add_isReal hL (XREAL_0.neg_isReal hiR)))]
  rw [hjeq, ← (th57 hf).1, dom_eq_seg hf]
  exact th2 hi (FINSEQ_1.len_isNatural hf) (dom_eq_seg hf ▸ hdom)

/-- Registration (`FINSEQ_5` line 1138): `Rev ∅ = ∅`. -/
theorem rev_empty : Rev (∅ : TarskiSet.{u}) = ∅ := by
  have h0 : FINSEQ_1.isFinSequence (∅ : TarskiSet.{u}) := FINSEQ_1.empty_isFinSequence
  have hlen : FINSEQ_1.len (Rev (∅ : TarskiSet.{u})) = ∅ := by rw [(def3 h0).2.1, FINSEQ_1.len_empty]
  exact Classical.byContradiction fun hne => len_ne_zero_of_nonempty (rev_isFinSequence h0) hne hlen

/-- `FINSEQ_5:60`: `Rev <*x*> = <*x*>`. -/
theorem th60 (x : TarskiSet.{u}) : Rev (FINSEQ_1.singletonSeq x) = FINSEQ_1.singletonSeq x := by
  have hx := FINSEQ_1.singletonSeq_isFinSequence x
  refine finseq_ext (rev_isFinSequence hx) hx (def3 hx).2.1 fun k hk => ?_
  have hk1 : k = FUNCT_3.one := FINSEQ_1.th90 ((th57 hx).1.symm ▸ hk)
  rw [hk1, (def3 hx).2.2 FUNCT_3.one (hk1 ▸ hk), FINSEQ_1.len_singletonSeq, XCMPLX_1.th14 (rc one_isReal), zero_add_r one_isReal]

/-- `FINSEQ_5:61`: `Rev <*x1, x2*> = <*x2, x1*>`. -/
theorem th61 (x1 x2 : TarskiSet.{u}) :
    Rev (FINSEQ_1.pairSeq x1 x2) = FINSEQ_1.pairSeq x2 x1 := by
  have h12 := FINSEQ_1.pairSeq_isFinSequence x1 x2
  have h21 := FINSEQ_1.pairSeq_isFinSequence x2 x1
  have hlen : FINSEQ_1.len (Rev (FINSEQ_1.pairSeq x1 x2)) = FINSEQ_1.len (FINSEQ_1.pairSeq x2 x1) := by
    rw [(def3 h12).2.1, pairSeq_len, pairSeq_len]
  refine finseq_ext (rev_isFinSequence h12) h21 hlen fun k hk => ?_
  obtain ⟨hkN, h1k, hk2⟩ := (mem_dom_iff (rev_isFinSequence h12)).mp hk
  rw [(def3 h12).2.1, pairSeq_len] at hk2
  rw [(def3 h12).2.2 k hk, pairSeq_len]
  by_cases hkeq1 : k = FUNCT_3.one
  · rw [hkeq1, two_eq_one_add_one, add_sub_c one_isReal one_isReal, ← two_eq_one_add_one,
      pairSeq_snd, pairSeq_fst]
  · have hkeq2 : k = XCMPLX_1.two := by
      obtain ⟨j, hjN, hj_eq⟩ := (NAT_1.th6 hkN).resolve_left (fun h0 => zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (h0 ▸ h1k)))
      have h1j := nat_ge_one_of_ne_zero hjN (fun h0 => hkeq1 (by rw [hj_eq, h0, zero_add_r one_isReal]))
      have h2le : XCMPLX_1.two ≤ᵉ k := by
        rw [hj_eq, two_eq_one_add_one]; exact XREAL_1.th7 one_isReal (nat_isReal hjN) one_isReal one_isReal h1j (XXREAL_0.le_refl (re one_isReal))
      exact le_antisymm_r (nat_isReal hkN) two_isReal hk2 h2le
    rw [hkeq2, XCMPLX_1.th14 (rc two_isReal), zero_add_r one_isReal, pairSeq_fst, pairSeq_snd]

/-- `FINSEQ_5:62` (`Th62`): `f.1 = (Rev f).(len f) ∧ f.(len f) = (Rev f).1`. -/
theorem th62 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FUNCT_1.apply f FUNCT_3.one = FUNCT_1.apply (Rev f) (FINSEQ_1.len f) ∧
    FUNCT_1.apply f (FINSEQ_1.len f) = FUNCT_1.apply (Rev f) FUNCT_3.one := by
  by_cases h0 : f = ∅
  · rw [h0, rev_empty, FINSEQ_1.len_empty]
    have hnot1 : FUNCT_3.one ∉ RELAT_1.dom (∅ : TarskiSet.{u}) := by rw [dom_empty_eq]; exact (XBOOLE_0.empty_iff _).mp
    have hnot0 : (∅ : TarskiSet.{u}) ∉ RELAT_1.dom (∅ : TarskiSet.{u}) := by rw [dom_empty_eq]; exact (XBOOLE_0.empty_iff _).mp
    exact ⟨by rw [FUNCT_1.apply_of_not_mem hnot1, FUNCT_1.apply_of_not_mem hnot0],
           by rw [FUNCT_1.apply_of_not_mem hnot0, FUNCT_1.apply_of_not_mem hnot1]⟩
  · obtain ⟨h1d, hld⟩ := th6 hf h0
    have hL := nat_isReal (FINSEQ_1.len_isNatural hf)
    refine ⟨?_, ?_⟩
    · rw [th58 hf hld, XCMPLX_1.th14 (rc hL), zero_add_r one_isReal]
    · rw [th58 hf h1d, sub_add_c hL one_isReal]

/-- Registration (`FINSEQ_5` line 1219): `Rev f` is one-to-one when `f` is one-to-one. -/
theorem rev_isOneToOne {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (h11 : FUNCT_1.isOneToOne f) :
    FUNCT_1.isOneToOne (Rev f) := by
  intro x1 x2 hx1 hx2 heq
  have hx1f : x1 ∈ RELAT_1.dom f := (th57 hf).1.symm ▸ hx1
  have hx2f : x2 ∈ RELAT_1.dom f := (th57 hf).1.symm ▸ hx2
  have hx1N := ((mem_dom_iff hf).mp hx1f).1; have hx2N := ((mem_dom_iff hf).mp hx2f).1
  have hL := nat_isReal (FINSEQ_1.len_isNatural hf)
  rw [th58 hf hx1f, th58 hf hx2f] at heq
  have h1d : (FINSEQ_1.len f -ᶜ x1) +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
    rw [dom_eq_seg hf]; exact th2 hx1N (FINSEQ_1.len_isNatural hf) (dom_eq_seg hf ▸ hx1f)
  have h2d : (FINSEQ_1.len f -ᶜ x2) +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
    rw [dom_eq_seg hf]; exact th2 hx2N (FINSEQ_1.len_isNatural hf) (dom_eq_seg hf ▸ hx2f)
  have hsum := h11 _ _ h1d h2d heq
  have hsub := XCMPLX_1.th2 (rc (XREAL_0.sub_isReal hL (nat_isReal hx1N))) (rc (XREAL_0.sub_isReal hL (nat_isReal hx2N))) (rc one_isReal) hsum
  have hneg : -ᶜ x1 = -ᶜ x2 := by
    rw [XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_0.add_comm (rc hL) (rc (XREAL_0.neg_isReal (nat_isReal hx1N))),
      XCMPLX_0.add_comm (rc hL) (rc (XREAL_0.neg_isReal (nat_isReal hx2N)))] at hsub
    exact XCMPLX_1.th2 (rc (XREAL_0.neg_isReal (nat_isReal hx1N))) (rc (XREAL_0.neg_isReal (nat_isReal hx2N))) (rc hL) hsub
  have := congrArg XCMPLX_0.neg hneg
  rwa [XCMPLX_0.neg_involutive (rc (nat_isReal hx1N)), XCMPLX_0.neg_involutive (rc (nat_isReal hx2N))] at this

/-- `FINSEQ_5:63` (`Th63`): `Rev (f ^ <*x*>) = <*x*> ^ Rev f`. -/
theorem th63 {f x : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    Rev (FINSEQ_1.concat f (FINSEQ_1.singletonSeq x)) = FINSEQ_1.concat (FINSEQ_1.singletonSeq x) (Rev f) := by
  have hfx := FINSEQ_1.concat_isFinSequence hf (FINSEQ_1.singletonSeq_isFinSequence x)
  have hxf := FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence x) (rev_isFinSequence hf)
  have hL := nat_isReal (FINSEQ_1.len_isNatural hf)
  have hlen : FINSEQ_1.len (Rev (FINSEQ_1.concat f (FINSEQ_1.singletonSeq x))) =
      FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.singletonSeq x) (Rev f)) := by
    rw [(def3 hfx).2.1, FINSEQ_1.th22 hf (FINSEQ_1.singletonSeq_isFinSequence x), FINSEQ_1.len_singletonSeq,
      th8 (rev_isFinSequence hf), (def3 hf).2.1, XCMPLX_0.add_comm (rc hL) (rc one_isReal)]
  refine finseq_ext (rev_isFinSequence hfx) hxf hlen fun k hk => ?_
  obtain ⟨hkN, h1k, hkl⟩ := (mem_dom_iff (rev_isFinSequence hfx)).mp hk
  rw [(def3 hfx).2.1, FINSEQ_1.th22 hf (FINSEQ_1.singletonSeq_isFinSequence x), FINSEQ_1.len_singletonSeq] at hkl
  rw [(def3 hfx).2.2 k hk, FINSEQ_1.th22 hf (FINSEQ_1.singletonSeq_isFinSequence x), FINSEQ_1.len_singletonSeq]
  by_cases hk1 : k = FUNCT_3.one
  · rw [hk1, add_sub_c hL one_isReal]
    have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq x) :=
      (mem_dom_iff (FINSEQ_1.singletonSeq_isFinSequence x)).mpr ⟨one_isNatural, XXREAL_0.le_refl (re one_isReal), by rw [FINSEQ_1.len_singletonSeq]; exact XXREAL_0.le_refl (re one_isReal)⟩
    rw [(FINSEQ_1.def7 hf (FINSEQ_1.singletonSeq_isFinSequence x)).2.2 FUNCT_3.one h1d,
      ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2]
    exact (th15 (rev_isFinSequence hf)).symm
  · obtain ⟨m, hmN, hm_eq⟩ := (NAT_1.th6 hkN).resolve_left (fun h0 => zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (h0 ▸ h1k)))
    have h1m := nat_ge_one_of_ne_zero hmN (fun h0 => hk1 (by rw [hm_eq, h0, zero_add_r one_isReal]))
    have hm_le : m ≤ᵉ FINSEQ_1.len f := (XREAL_1.th6 (nat_isReal hmN) hL one_isReal).mpr (hm_eq ▸ hkl)
    have hm_dom_rev : m ∈ RELAT_1.dom (Rev f) := (mem_dom_iff (rev_isFinSequence hf)).mpr ⟨hmN, h1m, (def3 hf).2.1.symm ▸ hm_le⟩
    have hright := (FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence x) (rev_isFinSequence hf)).2.2 m hm_dom_rev
    rw [FINSEQ_1.len_singletonSeq, XCMPLX_0.add_comm (rc one_isReal) (rc (nat_isReal hmN)), ← hm_eq] at hright
    rw [hright, (def3 hf).2.2 m hm_dom_rev]
    have hsub : (FINSEQ_1.len f +ᶜ FUNCT_3.one) -ᶜ k = FINSEQ_1.len f -ᶜ m := by
      rw [hm_eq, XCMPLX_0.def8, XCMPLX_1.th160 (rc (nat_isReal hmN)) (rc one_isReal), XCMPLX_0.def8,
        XCMPLX_0.add_comm (rc (XREAL_0.neg_isReal one_isReal)) (rc (XREAL_0.neg_isReal (nat_isReal hmN))),
        ← XCMPLX_1.th1 (rc hL) (rc one_isReal) (rc (XREAL_0.add_isReal (XREAL_0.neg_isReal (nat_isReal hmN)) (XREAL_0.neg_isReal one_isReal))),
        XCMPLX_0.add_comm (rc (XREAL_0.neg_isReal (nat_isReal hmN))) (rc (XREAL_0.neg_isReal one_isReal)),
        XCMPLX_1.th1 (rc one_isReal) (rc (XREAL_0.neg_isReal one_isReal)) (rc (XREAL_0.neg_isReal (nat_isReal hmN))),
        XCMPLX_0.def6 (rc one_isReal), zero_add_r (XREAL_0.neg_isReal (nat_isReal hmN)), ← XCMPLX_0.def8]
    rw [hsub]
    have hdom_f : (FINSEQ_1.len f -ᶜ m) +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
      rw [dom_eq_seg hf]; exact th2 hmN (FINSEQ_1.len_isNatural hf) ((FINSEQ_1.th1 hmN).mpr ⟨h1m, hm_le⟩)
    rw [(FINSEQ_1.def7 hf (FINSEQ_1.singletonSeq_isFinSequence x)).2.1 _ hdom_f]

/-- `FINSEQ_5:64`: `Rev (f ^ g) = (Rev g) ^ (Rev f)`. -/
theorem th64 {f g : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hg : FINSEQ_1.isFinSequence g) :
    Rev (FINSEQ_1.concat f g) = FINSEQ_1.concat (Rev g) (Rev f) := by
  -- Induction on len g!
  have hall : ∀ n, ORDINAL1.isNatural n → ∀ q, FINSEQ_1.isFinSequence q → FINSEQ_1.len q = n →
      Rev (FINSEQ_1.concat f q) = FINSEQ_1.concat (Rev q) (Rev f) := by
    intro n hn
    refine NAT_1.sch_NatInd (P := fun k => ∀ q, FINSEQ_1.isFinSequence q → FINSEQ_1.len q = k →
      Rev (FINSEQ_1.concat f q) = FINSEQ_1.concat (Rev q) (Rev f)) ?_ ?_ n hn
    · intro q hq hq0
      have hqe : q = ∅ := Classical.byContradiction fun hne => len_ne_zero_of_nonempty hq hne hq0
      rw [hqe, rev_empty, (FINSEQ_1.th34 hf).1, (FINSEQ_1.th34 (rev_isFinSequence hf)).2]
    · intro k hk ih q hq hqk
      have hq_split := th21 hq hk hqk.symm
      have hcut_len : FINSEQ_1.len (FINSEQ_1.cut q k) = k :=
        FINSEQ_1.th59 hq hk (hqk ▸ NAT_1.th11 hk one_isNatural)
      calc Rev (FINSEQ_1.concat f q)
          = Rev (FINSEQ_1.concat f (FINSEQ_1.concat (FINSEQ_1.cut q k) (FINSEQ_1.singletonSeq (PARTFUN1.apply_at q (FINSEQ_1.len q))))) := by rw [← hq_split]
        _ = Rev (FINSEQ_1.concat (FINSEQ_1.concat f (FINSEQ_1.cut q k)) (FINSEQ_1.singletonSeq (PARTFUN1.apply_at q (FINSEQ_1.len q)))) := by
            rw [FINSEQ_1.th32 hf (FINSEQ_1.cut_isFinSequence hq hk) (FINSEQ_1.singletonSeq_isFinSequence _)]
        _ = FINSEQ_1.concat (FINSEQ_1.singletonSeq (PARTFUN1.apply_at q (FINSEQ_1.len q))) (Rev (FINSEQ_1.concat f (FINSEQ_1.cut q k))) :=
            th63 (FINSEQ_1.concat_isFinSequence hf (FINSEQ_1.cut_isFinSequence hq hk))
        _ = FINSEQ_1.concat (FINSEQ_1.singletonSeq (PARTFUN1.apply_at q (FINSEQ_1.len q))) (FINSEQ_1.concat (Rev (FINSEQ_1.cut q k)) (Rev f)) := by
            rw [ih (FINSEQ_1.cut q k) (FINSEQ_1.cut_isFinSequence hq hk) hcut_len]
        _ = FINSEQ_1.concat (FINSEQ_1.concat (FINSEQ_1.singletonSeq (PARTFUN1.apply_at q (FINSEQ_1.len q))) (Rev (FINSEQ_1.cut q k))) (Rev f) :=
            (FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence _) (rev_isFinSequence (FINSEQ_1.cut_isFinSequence hq hk)) (rev_isFinSequence hf)).symm
        _ = FINSEQ_1.concat (Rev (FINSEQ_1.concat (FINSEQ_1.cut q k) (FINSEQ_1.singletonSeq (PARTFUN1.apply_at q (FINSEQ_1.len q))))) (Rev f) := by
            rw [← th63 (FINSEQ_1.cut_isFinSequence hq hk)]
        _ = FINSEQ_1.concat (Rev q) (Rev f) := by rw [← hq_split]
  exact hall (FINSEQ_1.len g) (FINSEQ_1.len_isNatural hg) g hg rfl

/-- Redefinition (`FINSEQ_5` line 1326): `Rev f` is a `FinSequence of D` when `f` is. -/
theorem rev_isFinSequenceOf {D f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequenceOf D f) :
    FINSEQ_1.isFinSequenceOf D (Rev f) :=
  ⟨rev_isFinSequence hf.1, (th57 hf.1).2 ▸ hf.2⟩

/-- `FINSEQ_5:65`: for non-empty `f`, `f/.1 = (Rev f)/.(len f) ∧ f/.(len f) = (Rev f)/.1`. -/
theorem th65 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (_hne : f ≠ ∅) :
    PARTFUN1.apply_at f FUNCT_3.one = PARTFUN1.apply_at (Rev f) (FINSEQ_1.len f) ∧
    PARTFUN1.apply_at f (FINSEQ_1.len f) = PARTFUN1.apply_at (Rev f) FUNCT_3.one :=
  th62 hf

/-- `FINSEQ_5:66`: `i ∈ dom f ∧ i + j = len f + 1 → f/.i = (Rev f)/.j`. -/
theorem th66 {f i j : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hdom : i ∈ RELAT_1.dom f) (hsum : i +ᶜ j = FINSEQ_1.len f +ᶜ FUNCT_3.one) :
    PARTFUN1.apply_at f i = PARTFUN1.apply_at (Rev f) j := by
  have hj_dom := th59 hf hi hj hdom hsum
  have hi_eq : (FINSEQ_1.len f -ᶜ j) +ᶜ FUNCT_3.one = i := by
    have hL := nat_isReal (FINSEQ_1.len_isNatural hf); have hiR := nat_isReal hi; have hjR := nat_isReal hj
    have := congrArg (fun t => t -ᶜ j) hsum
    rw [add_sub_c hiR hjR] at this
    rw [this, XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_0.add_comm (rc hL) (rc one_isReal),
      ← XCMPLX_1.th1 (rc one_isReal) (rc hL) (rc (XREAL_0.neg_isReal hjR)),
      XCMPLX_0.add_comm (rc one_isReal) (rc (XREAL_0.add_isReal hL (XREAL_0.neg_isReal hjR)))]
  show FUNCT_1.apply f i = FUNCT_1.apply (Rev f) j
  rw [(def3 hf).2.2 j hj_dom, hi_eq]

-- ============================================================================
-- Insertion `Ins(f, n, p)` and remaining theorems (Def4, Th67–Th84)
-- ============================================================================

/-- `FINSEQ_5:def 4` (`Def4`): `Ins(f, n, p) = (f | n) ^ <*p*> ^ (f /^ n)`. -/
noncomputable def Ins (f n p : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSEQ_1.concat (FINSEQ_1.concat (FINSEQ_1.cut f n) (FINSEQ_1.singletonSeq p)) (RFINSEQ.drop f n)

theorem ins_isFinSequence {f n p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hn : ORDINAL1.isNatural n) :
    FINSEQ_1.isFinSequence (Ins f n p) :=
  FINSEQ_1.concat_isFinSequence (FINSEQ_1.concat_isFinSequence (FINSEQ_1.cut_isFinSequence hf hn) (FINSEQ_1.singletonSeq_isFinSequence p)) (RFINSEQ.drop_isFinSequence f n)

theorem ins_isFinSequenceOf {D f n p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequenceOf D f)
    (hn : ORDINAL1.isNatural n) (hp : p ∈ D) : FINSEQ_1.isFinSequenceOf D (Ins f n p) :=
  FINSEQ_1.th75 (FINSEQ_1.th75 (FINSEQ_1.cut_isFinSequenceOf hf hn) (FINSEQ_1.th74 hp)) (RFINSEQ.drop_isFinSequenceOf hf hn)

/-- `FINSEQ_5:67`: `Ins(f, 0, p) = <*p*> ^ f`. -/
theorem th67 {f p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    Ins f ∅ p = FINSEQ_1.concat (FINSEQ_1.singletonSeq p) f := by
  unfold Ins; rw [FINSEQ_1.cut, FINSEQ_1.th72, (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence p)).2, th28 hf]

/-- `FINSEQ_5:68` (`Th68`): `len f ≤ n → Ins(f, n, p) = f ^ <*p*>`. -/
theorem th68 {f n p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hn : ORDINAL1.isNatural n)
    (hle : FINSEQ_1.len f ≤ᵉ n) : Ins f n p = FINSEQ_1.concat f (FINSEQ_1.singletonSeq p) := by
  unfold Ins; rw [FINSEQ_1.th58 hf hn hle, th32 hf hn hle,
    (FINSEQ_1.th34 (FINSEQ_1.concat_isFinSequence hf (FINSEQ_1.singletonSeq_isFinSequence p))).1]

/-- `FINSEQ_5:69`: `len (Ins(f, n, p)) = len f + 1`. -/
theorem th69 {f n p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hn : ORDINAL1.isNatural n) :
    FINSEQ_1.len (Ins f n p) = FINSEQ_1.len f +ᶜ FUNCT_3.one := by
  unfold Ins
  rw [FINSEQ_1.th22 (FINSEQ_1.concat_isFinSequence (FINSEQ_1.cut_isFinSequence hf hn) (FINSEQ_1.singletonSeq_isFinSequence p)) (RFINSEQ.drop_isFinSequence f n),
    FINSEQ_1.th22 (FINSEQ_1.cut_isFinSequence hf hn) (FINSEQ_1.singletonSeq_isFinSequence p), FINSEQ_1.len_singletonSeq]
  have hsplit : FINSEQ_1.len (FINSEQ_1.cut f n) +ᶜ FINSEQ_1.len (RFINSEQ.drop f n) = FINSEQ_1.len f := by
    have h8 := congrArg FINSEQ_1.len (RFINSEQ.th8 hf hn)
    rwa [FINSEQ_1.th22 (FINSEQ_1.cut_isFinSequence hf hn) (RFINSEQ.drop_isFinSequence f n)] at h8
  have h1 := nat_isReal (FINSEQ_1.len_isNatural (FINSEQ_1.cut_isFinSequence hf hn))
  have h2 := nat_isReal (FINSEQ_1.len_isNatural (RFINSEQ.drop_isFinSequence f n))
  rw [← XCMPLX_1.th1 (rc h1) (rc one_isReal) (rc h2), XCMPLX_0.add_comm (rc one_isReal) (rc h2),
    XCMPLX_1.th1 (rc h1) (rc h2) (rc one_isReal), hsplit]

/-- `FINSEQ_5:70` (`Th70`): `rng (Ins(f, n, p)) = {p} ∪ rng f`. -/
theorem th70 {f n p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hn : ORDINAL1.isNatural n) :
    RELAT_1.rng (Ins f n p) = TARSKI.singleton p ∪ RELAT_1.rng f := by
  unfold Ins
  rw [FINSEQ_1.th31 (FINSEQ_1.concat_isFinSequence (FINSEQ_1.cut_isFinSequence hf hn) (FINSEQ_1.singletonSeq_isFinSequence p)) (RFINSEQ.drop_isFinSequence f n),
    FINSEQ_1.th31 (FINSEQ_1.cut_isFinSequence hf hn) (FINSEQ_1.singletonSeq_isFinSequence p), rng_singletonSeq]
  have hrng : RELAT_1.rng (FINSEQ_1.cut f n) ∪ RELAT_1.rng (RFINSEQ.drop f n) = RELAT_1.rng f := by
    have h8 := congrArg RELAT_1.rng (RFINSEQ.th8 hf hn)
    rwa [FINSEQ_1.th31 (FINSEQ_1.cut_isFinSequence hf hn) (RFINSEQ.drop_isFinSequence f n)] at h8
  rw [← hrng, ← XBOOLE_1.th4, XBOOLE_0.union_comm (RELAT_1.rng (FINSEQ_1.cut f n)) (TARSKI.singleton p), XBOOLE_1.th4]

/-- Registration (`FINSEQ_5` line 1434): `Ins(f, n, p)` is non-empty. -/
theorem ins_nonempty {f n p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hn : ORDINAL1.isNatural n) :
    Ins f n p ≠ ∅ := by
  refine (FINSEQ_1.th20 (ins_isFinSequence hf hn)).mpr ?_
  rw [th69 hf hn, XCMPLX_0.add_comm (rc (nat_isReal (FINSEQ_1.len_isNatural hf))) (rc one_isReal)]
  exact NAT_1.th11 one_isNatural (FINSEQ_1.len_isNatural hf)

/-- `FINSEQ_5:71`: `p ∈ rng (Ins(f, n, p))`. -/
theorem th71 {f n p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hn : ORDINAL1.isNatural n) :
    p ∈ RELAT_1.rng (Ins f n p) := by
  rw [th70 hf hn]; exact (XBOOLE_0.def3 _ _ p).mpr (Or.inl ((TARSKI.def1 _ _).mpr rfl))

/-- `FINSEQ_5:72` (`Th72`): `i ∈ dom (f | n) → (Ins(f, n, p))/.i = f/.i`. -/
theorem th72 {f n p i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hn : ORDINAL1.isNatural n)
    (hi : i ∈ RELAT_1.dom (FINSEQ_1.cut f n)) :
    PARTFUN1.apply_at (Ins f n p) i = PARTFUN1.apply_at f i := by
  have hcut := FINSEQ_1.cut_isFinSequence hf hn
  have h1 := FINSEQ_1.concat_isFinSequence hcut (FINSEQ_1.singletonSeq_isFinSequence p)
  have hi1 : i ∈ RELAT_1.dom (FINSEQ_1.concat (FINSEQ_1.cut f n) (FINSEQ_1.singletonSeq p)) :=
    FINSEQ_1.th26 hcut (FINSEQ_1.singletonSeq_isFinSequence p) i hi
  obtain ⟨hiN, h1i, hil⟩ := (mem_dom_iff hcut).mp hi
  have hi_seg : i ∈ FINSEQ_1.Seg n :=
    (FINSEQ_1.th1 hiN).mpr ⟨h1i, le_trans_r (nat_isReal hiN) (nat_isReal (FINSEQ_1.len_isNatural hcut)) (nat_isReal hn) hil (th17 hf hn)⟩
  show FUNCT_1.apply (FINSEQ_1.concat (FINSEQ_1.concat (FINSEQ_1.cut f n) (FINSEQ_1.singletonSeq p)) (RFINSEQ.drop f n)) i = FUNCT_1.apply f i
  rw [(FINSEQ_1.def7 h1 (RFINSEQ.drop_isFinSequence f n)).2.1 i hi1,
    (FINSEQ_1.def7 hcut (FINSEQ_1.singletonSeq_isFinSequence p)).2.1 i hi, FINSEQ_1.cut, FUNCT_1.th49 hf.1.2 hi_seg]

/-- `FINSEQ_5:73`: `n ≤ len f → (Ins(f, n, p))/.(n + 1) = p`. -/
theorem th73 {f n p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hn : ORDINAL1.isNatural n)
    (hle : n ≤ᵉ FINSEQ_1.len f) : PARTFUN1.apply_at (Ins f n p) (n +ᶜ FUNCT_3.one) = p := by
  have hcut := FINSEQ_1.cut_isFinSequence hf hn
  have h1 := FINSEQ_1.concat_isFinSequence hcut (FINSEQ_1.singletonSeq_isFinSequence p)
  have hclen : FINSEQ_1.len (FINSEQ_1.cut f n) = n := FINSEQ_1.th59 hf hn hle
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq p) :=
    (mem_dom_iff (FINSEQ_1.singletonSeq_isFinSequence p)).mpr ⟨one_isNatural, XXREAL_0.le_refl (re one_isReal), by rw [FINSEQ_1.len_singletonSeq]; exact XXREAL_0.le_refl (re one_isReal)⟩
  have hn1d : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.concat (FINSEQ_1.cut f n) (FINSEQ_1.singletonSeq p)) := by
    refine (mem_dom_iff h1).mpr ⟨NAT_1.add_isNatural hn one_isNatural, ?_, ?_⟩
    · rw [XCMPLX_0.add_comm (rc (nat_isReal hn)) (rc one_isReal)]; exact NAT_1.th11 one_isNatural hn
    · rw [FINSEQ_1.th22 hcut (FINSEQ_1.singletonSeq_isFinSequence p), hclen, FINSEQ_1.len_singletonSeq]
      exact XXREAL_0.le_refl (re (nat_isReal (NAT_1.add_isNatural hn one_isNatural)))
  show FUNCT_1.apply (FINSEQ_1.concat (FINSEQ_1.concat (FINSEQ_1.cut f n) (FINSEQ_1.singletonSeq p)) (RFINSEQ.drop f n)) (n +ᶜ FUNCT_3.one) = p
  rw [(FINSEQ_1.def7 h1 (RFINSEQ.drop_isFinSequence f n)).2.1 _ hn1d]
  have hright := (FINSEQ_1.def7 hcut (FINSEQ_1.singletonSeq_isFinSequence p)).2.2 FUNCT_3.one h1d
  rw [hclen, ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence p)).mp rfl).2] at hright
  exact hright

/-- `FINSEQ_5:74`: `n + 1 ≤ i ∧ i ≤ len f → (Ins(f, n, p))/.(i + 1) = f/.i`. -/
theorem th74 {f n p i : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hn : ORDINAL1.isNatural n)
    (hi : ORDINAL1.isNatural i) (hlo : n +ᶜ FUNCT_3.one ≤ᵉ i) (hhi : i ≤ᵉ FINSEQ_1.len f) :
    PARTFUN1.apply_at (Ins f n p) (i +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f i := by
  have hcut := FINSEQ_1.cut_isFinSequence hf hn
  have h1 := FINSEQ_1.concat_isFinSequence hcut (FINSEQ_1.singletonSeq_isFinSequence p)
  have hle : n ≤ᵉ FINSEQ_1.len f :=
    le_trans_r (nat_isReal hn) (nat_isReal (NAT_1.add_isNatural hn one_isNatural)) (nat_isReal (FINSEQ_1.len_isNatural hf)) (NAT_1.th11 hn one_isNatural) (le_trans_r (nat_isReal (NAT_1.add_isNatural hn one_isNatural)) (nat_isReal hi) (nat_isReal (FINSEQ_1.len_isNatural hf)) hlo hhi)
  obtain ⟨k, hkN, hk_eq⟩ := NAT_1.th10 (NAT_1.add_isNatural hn one_isNatural) hi hlo
  let m := k +ᶜ FUNCT_3.one
  have hmN := NAT_1.add_isNatural hkN one_isNatural
  have hi_eq : i = n +ᶜ m := by
    rw [hk_eq, ← XCMPLX_1.th1 (rc (nat_isReal hn)) (rc one_isReal) (rc (nat_isReal hkN)), XCMPLX_0.add_comm (rc one_isReal) (rc (nat_isReal hkN))]
  have hm_dom : m ∈ RELAT_1.dom (RFINSEQ.drop f n) := by
    refine (mem_dom_iff (RFINSEQ.drop_isFinSequence f n)).mpr ⟨hmN, ?_, ?_⟩
    · show FUNCT_3.one ≤ᵉ k +ᶜ FUNCT_3.one; rw [XCMPLX_0.add_comm (rc (nat_isReal hkN)) (rc one_isReal)]; exact NAT_1.th11 one_isNatural hkN
    · rw [(RFINSEQ.def1_pos hf hn hle).1]
      have h := (XREAL_1.th9 (nat_isReal hi) (nat_isReal (FINSEQ_1.len_isNatural hf)) (nat_isReal hn)).mp hhi
      rwa [hi_eq, add_sub_left_c (nat_isReal hn) (nat_isReal hmN)] at h
  have hlen1 : FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.cut f n) (FINSEQ_1.singletonSeq p)) = n +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hcut (FINSEQ_1.singletonSeq_isFinSequence p), FINSEQ_1.th59 hf hn hle, FINSEQ_1.len_singletonSeq]
  have hright := (FINSEQ_1.def7 h1 (RFINSEQ.drop_isFinSequence f n)).2.2 m hm_dom
  rw [hlen1] at hright
  have hidx : (n +ᶜ FUNCT_3.one) +ᶜ m = i +ᶜ FUNCT_3.one := by
    rw [hi_eq, ← XCMPLX_1.th1 (rc (nat_isReal hn)) (rc one_isReal) (rc (nat_isReal hmN)),
      XCMPLX_0.add_comm (rc one_isReal) (rc (nat_isReal hmN)), XCMPLX_1.th1 (rc (nat_isReal hn)) (rc (nat_isReal hmN)) (rc one_isReal)]
  rw [hidx] at hright
  show FUNCT_1.apply (FINSEQ_1.concat (FINSEQ_1.concat (FINSEQ_1.cut f n) (FINSEQ_1.singletonSeq p)) (RFINSEQ.drop f n)) (i +ᶜ FUNCT_3.one) = FUNCT_1.apply f i
  rw [hright, show FUNCT_1.apply (RFINSEQ.drop f n) m = FUNCT_1.apply f (n +ᶜ m) from th27 hf hn hm_dom, ← hi_eq]

/-- `FINSEQ_5:75`: `1 ≤ n ∧ f ≠ ∅ → (Ins(f, n, p))/.1 = f/.1`. -/
theorem th75 {f n p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hn : ORDINAL1.isNatural n)
    (h1n : FUNCT_3.one ≤ᵉ n) (hne : f ≠ ∅) :
    PARTFUN1.apply_at (Ins f n p) FUNCT_3.one = PARTFUN1.apply_at f FUNCT_3.one := by
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.cut f n) := by
    have h1f := nat_ge_one_of_ne_zero (FINSEQ_1.len_isNatural hf) (len_ne_zero_of_nonempty hf hne)
    refine (mem_dom_iff (FINSEQ_1.cut_isFinSequence hf hn)).mpr ⟨one_isNatural, XXREAL_0.le_refl (re one_isReal), ?_⟩
    rcases XXREAL_0.le_connected (re (nat_isReal hn)) (re (nat_isReal (FINSEQ_1.len_isNatural hf))) with hle | hle
    · rw [FINSEQ_1.th59 hf hn hle]; exact h1n
    · rw [FINSEQ_1.th58 hf hn hle]; exact h1f
  exact th72 hf hn h1d

/-- `FINSEQ_5:76`: `f` one-to-one ∧ `p ∉ rng f` → `Ins(f, n, p)` one-to-one. -/
theorem th76 {f n p : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hn : ORDINAL1.isNatural n)
    (h11 : FUNCT_1.isOneToOne f) (hp : p ∉ RELAT_1.rng f) : FUNCT_1.isOneToOne (Ins f n p) := by
  have hcut := FINSEQ_1.cut_isFinSequence hf hn
  have hdrop := RFINSEQ.drop_isFinSequence f n
  have hmiss1 : XBOOLE_0.misses (RELAT_1.rng (FINSEQ_1.cut f n)) (RELAT_1.rng (FINSEQ_1.singletonSeq p)) := by
    exact Classical.byContradiction fun hmeet => by
      obtain ⟨y, hy1, hy2⟩ := (XBOOLE_0.th3 _ _).mp hmeet
      rw [rng_singletonSeq] at hy2; rw [(TARSKI.def1 _ _).mp hy2] at hy1
      exact hp (th19 hf hn p hy1)
  have h1_11 : FUNCT_1.isOneToOne (FINSEQ_1.concat (FINSEQ_1.cut f n) (FINSEQ_1.singletonSeq p)) :=
    concat_isOneToOne_aux hcut (FINSEQ_1.singletonSeq_isFinSequence p) (cut_isOneToOne hf h11) (FINSEQ_3.th93 p) hmiss1
  have hmiss2 : XBOOLE_0.misses (RELAT_1.rng (FINSEQ_1.concat (FINSEQ_1.cut f n) (FINSEQ_1.singletonSeq p))) (RELAT_1.rng (RFINSEQ.drop f n)) := by
    exact Classical.byContradiction fun hmeet => by
      obtain ⟨y, hy1, hy2⟩ := (XBOOLE_0.th3 _ _).mp hmeet
      rw [FINSEQ_1.th31 hcut (FINSEQ_1.singletonSeq_isFinSequence p), rng_singletonSeq] at hy1
      rcases (XBOOLE_0.def3 _ _ y).mp hy1 with h1 | h2
      · exact (XBOOLE_0.empty_iff y).mp (th34 hf hn h11 ▸ (XBOOLE_0.def4 _ _ y).mpr ⟨h1, hy2⟩)
      · rw [(TARSKI.def1 _ _).mp h2] at hy2; exact hp (th33 hf hn p hy2)
  exact concat_isOneToOne_aux (FINSEQ_1.concat_isFinSequence hcut (FINSEQ_1.singletonSeq_isFinSequence p)) hdrop h1_11 (drop_isOneToOne hf hn h11) hmiss2

/-- `FINSEQ_5:77`: `i1 ≤ i2 → (f | i1) | i2 = f | i1 ∧ (f | i2) | i1 = f | i1`. -/
theorem th77 {f i1 i2 : TarskiSet.{u}} (_hf : FINSEQ_1.isFinSequence f)
    (hi1 : ORDINAL1.isNatural i1) (hi2 : ORDINAL1.isNatural i2) (hle : i1 ≤ᵉ i2) :
    FINSEQ_1.cut (FINSEQ_1.cut f i1) i2 = FINSEQ_1.cut f i1 ∧
    FINSEQ_1.cut (FINSEQ_1.cut f i2) i1 = FINSEQ_1.cut f i1 := by
  have hsub : FINSEQ_1.Seg i1 ⊆ FINSEQ_1.Seg i2 := (FINSEQ_1.th5 hi1 hi2).mp hle
  unfold FINSEQ_1.cut
  exact ⟨by rw [RELAT_1.th71, XBOOLE_1.th28 hsub], by rw [RELAT_1.th71, XBOOLE_0.inter_comm, XBOOLE_1.th28 hsub]⟩

/-- `FINSEQ_5:78`: `(<*> D) | i = <*> D`. -/
theorem th78 (D i : TarskiSet.{u}) : FINSEQ_1.cut (FINSEQ_1.emptySeq D) i = FINSEQ_1.emptySeq D :=
  restrict_empty_eq (FINSEQ_1.Seg i)

/-- `FINSEQ_5:79`: `Rev (<*> D) = <*> D`. -/
theorem th79 (D : TarskiSet.{u}) : Rev (FINSEQ_1.emptySeq D) = FINSEQ_1.emptySeq D :=
  rev_empty

/-- Registration (`FINSEQ_5` line 1570): existence of a non-trivial FinSequence. -/
theorem exists_nontrivial_finSeq :
    ∃ f : TarskiSet.{u}, FINSEQ_1.isFinSequence f ∧ ¬ ZFMISC_1.isTrivial f := by
  refine ⟨FINSEQ_1.pairSeq ∅ ∅, FINSEQ_1.pairSeq_isFinSequence ∅ ∅, fun htr => ?_⟩
  have h1 : TARSKI.pair FUNCT_3.one ∅ ∈ FINSEQ_1.pairSeq ∅ ∅ := by
    have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.pairSeq ∅ ∅) :=
      (mem_dom_iff (FINSEQ_1.pairSeq_isFinSequence ∅ ∅)).mpr ⟨one_isNatural, XXREAL_0.le_refl (re one_isReal), by rw [pairSeq_len, two_eq_one_add_one]; exact NAT_1.th11 one_isNatural one_isNatural⟩
    exact (FUNCT_1.th1 (FINSEQ_1.pairSeq_isFinSequence ∅ ∅).1.2).mpr ⟨h1d, (pairSeq_fst ∅ ∅).symm⟩
  have h2 : TARSKI.pair XCMPLX_1.two ∅ ∈ FINSEQ_1.pairSeq ∅ ∅ := by
    have h2d : XCMPLX_1.two ∈ RELAT_1.dom (FINSEQ_1.pairSeq ∅ ∅) :=
      (mem_dom_iff (FINSEQ_1.pairSeq_isFinSequence ∅ ∅)).mpr ⟨two_isNatural, two_eq_one_add_one ▸ NAT_1.th11 one_isNatural one_isNatural, by rw [pairSeq_len]; exact XXREAL_0.le_refl (re two_isReal)⟩
    exact (FUNCT_1.th1 (FINSEQ_1.pairSeq_isFinSequence ∅ ∅).1.2).mpr ⟨h2d, (pairSeq_snd ∅ ∅).symm⟩
  have heq := (XTUPLE_0.th1 (htr _ _ h1 h2)).1
  exact (XREAL_1.th29 one_isReal one_isReal zero_lt_one).2 (two_eq_one_add_one ▸ heq)

/-- `FINSEQ_5:80`: `(f /^ l1) | (l2 -' l1) = (f | l2) /^ l1`. -/
theorem th80 {f l1 l2 : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hl1 : ORDINAL1.isNatural l1) (hl2 : ORDINAL1.isNatural l2) :
    FINSEQ_1.cut (RFINSEQ.drop f l1) (l2 -' l1) = RFINSEQ.drop (FINSEQ_1.cut f l2) l1 := by
  have hsubN : ORDINAL1.isNatural (l2 -' l1) := NAT_D.subPlus_isNatural hl2 hl1
  have hL := FINSEQ_1.cut_isFinSequence (RFINSEQ.drop_isFinSequence f l1) hsubN
  have hR := RFINSEQ.drop_isFinSequence (FINSEQ_1.cut f l2) l1
  rcases XXREAL_0.le_connected (re (nat_isReal hl2)) (re (nat_isReal hl1)) with h21 | h12
  · have hsub0 : l2 -' l1 = ∅ := subPlus_eq_zero_of_le (nat_isReal hl2) (nat_isReal hl1) h21
    have hcut_le : FINSEQ_1.len (FINSEQ_1.cut f l2) ≤ᵉ l1 :=
      le_trans_r (nat_isReal (FINSEQ_1.len_isNatural (FINSEQ_1.cut_isFinSequence hf hl2))) (nat_isReal hl2) (nat_isReal hl1) (th17 hf hl2) h21
    rw [hsub0, FINSEQ_1.cut, FINSEQ_1.th72, th32 (FINSEQ_1.cut_isFinSequence hf hl2) hl1 hcut_le]
  · have hsub_eq : l2 -' l1 = l2 -ᶜ l1 := XREAL_1.th233 (nat_isReal hl2) (nat_isReal hl1) h12
    rcases XXREAL_0.le_connected (re (nat_isReal (FINSEQ_1.len_isNatural hf))) (re (nat_isReal hl1)) with hfl1 | hl1f
    · have hcut_le : FINSEQ_1.len (FINSEQ_1.cut f l2) ≤ᵉ l1 :=
        le_trans_r (nat_isReal (FINSEQ_1.len_isNatural (FINSEQ_1.cut_isFinSequence hf hl2))) (nat_isReal (FINSEQ_1.len_isNatural hf)) (nat_isReal hl1) (th16 hf hl2) hfl1
      rw [th32 hf hl1 hfl1, FINSEQ_1.cut, restrict_empty_eq, th32 (FINSEQ_1.cut_isFinSequence hf hl2) hl1 hcut_le]
    · rcases XXREAL_0.le_connected (re (nat_isReal hl2)) (re (nat_isReal (FINSEQ_1.len_isNatural hf))) with hl2f | hfl2
      · -- l1 ≤ l2 ≤ len f
        have hlenL : FINSEQ_1.len (FINSEQ_1.cut (RFINSEQ.drop f l1) (l2 -' l1)) = l2 -ᶜ l1 := by
          rw [FINSEQ_1.th59 (RFINSEQ.drop_isFinSequence f l1) hsubN (by rw [(RFINSEQ.def1_pos hf hl1 hl1f).1, hsub_eq]; exact (XREAL_1.th9 (nat_isReal hl2) (nat_isReal (FINSEQ_1.len_isNatural hf)) (nat_isReal hl1)).mp hl2f), hsub_eq]
        have hlenR : FINSEQ_1.len (RFINSEQ.drop (FINSEQ_1.cut f l2) l1) = l2 -ᶜ l1 := by
          rw [(RFINSEQ.def1_pos (FINSEQ_1.cut_isFinSequence hf hl2) hl1 (by rw [FINSEQ_1.th59 hf hl2 hl2f]; exact h12)).1, FINSEQ_1.th59 hf hl2 hl2f]
        refine finseq_ext hL hR (hlenL.trans hlenR.symm) fun k hk => ?_
        obtain ⟨hkN, h1k, hkl⟩ := (mem_dom_iff hL).mp hk
        rw [hlenL] at hkl
        have hk_seg : k ∈ FINSEQ_1.Seg (l2 -' l1) := (FINSEQ_1.th1 hkN).mpr ⟨h1k, hsub_eq.symm ▸ hkl⟩
        have hk_drop : k ∈ RELAT_1.dom (RFINSEQ.drop f l1) := th18 (RFINSEQ.drop_isFinSequence f l1) hsubN k hk
        have hk_R : k ∈ RELAT_1.dom (RFINSEQ.drop (FINSEQ_1.cut f l2) l1) := by
          rwa [dom_eq_seg hL, hlenL, ← hlenR, ← dom_eq_seg hR] at hk
        have hkl1_seg : l1 +ᶜ k ∈ FINSEQ_1.Seg l2 := by
          refine (FINSEQ_1.th1 (NAT_1.add_isNatural hl1 hkN)).mpr ⟨le_trans_r one_isReal (nat_isReal hkN) (nat_isReal (NAT_1.add_isNatural hl1 hkN)) h1k (by rw [XCMPLX_0.add_comm (rc (nat_isReal hl1)) (rc (nat_isReal hkN))]; exact NAT_1.th11 hkN hl1), ?_⟩
          have h := XREAL_1.th7 (nat_isReal hkN) (XREAL_0.sub_isReal (nat_isReal hl2) (nat_isReal hl1)) (nat_isReal hl1) (nat_isReal hl1) hkl (XXREAL_0.le_refl (re (nat_isReal hl1)))
          rwa [XCMPLX_0.add_comm (rc (nat_isReal hkN)) (rc (nat_isReal hl1)), sub_add_c (nat_isReal hl2) (nat_isReal hl1)] at h
        show FUNCT_1.apply (RELAT_1.restrict (RFINSEQ.drop f l1) (FINSEQ_1.Seg (l2 -' l1))) k = _
        rw [FUNCT_1.th49 (RFINSEQ.drop_isFinSequence f l1).1.2 hk_seg,
          show FUNCT_1.apply (RFINSEQ.drop f l1) k = FUNCT_1.apply f (l1 +ᶜ k) from th27 hf hl1 hk_drop,
          show FUNCT_1.apply (RFINSEQ.drop (FINSEQ_1.cut f l2) l1) k = FUNCT_1.apply (FINSEQ_1.cut f l2) (l1 +ᶜ k) from th27 (FINSEQ_1.cut_isFinSequence hf hl2) hl1 hk_R,
          FINSEQ_1.cut, FUNCT_1.th49 hf.1.2 hkl1_seg]
      · -- l1 ≤ len f ≤ l2
        rw [FINSEQ_1.th58 hf hl2 hfl2]
        exact FINSEQ_1.th58 (RFINSEQ.drop_isFinSequence f l1) hsubN (by rw [(RFINSEQ.def1_pos hf hl1 hl1f).1, hsub_eq]; exact (XREAL_1.th9 (nat_isReal (FINSEQ_1.len_isNatural hf)) (nat_isReal hl2) (nat_isReal hl1)).mp hfl2)

/-- `FINSEQ_5:81`: `len f ≥ 2 → f | 2 = <*f/.1, f/.2*>`. -/
theorem th81 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (h2 : XCMPLX_1.two ≤ᵉ FINSEQ_1.len f) :
    FINSEQ_1.cut f XCMPLX_1.two = FINSEQ_1.pairSeq (PARTFUN1.apply_at f FUNCT_3.one) (PARTFUN1.apply_at f XCMPLX_1.two) := by
  have hcut := FINSEQ_1.cut_isFinSequence hf two_isNatural
  have hpair := FINSEQ_1.pairSeq_isFinSequence (PARTFUN1.apply_at f FUNCT_3.one) (PARTFUN1.apply_at f XCMPLX_1.two)
  have hlen : FINSEQ_1.len (FINSEQ_1.cut f XCMPLX_1.two) = FINSEQ_1.len (FINSEQ_1.pairSeq (PARTFUN1.apply_at f FUNCT_3.one) (PARTFUN1.apply_at f XCMPLX_1.two)) := by
    rw [FINSEQ_1.th59 hf two_isNatural h2, pairSeq_len]
  refine finseq_ext hcut hpair hlen fun k hk => ?_
  obtain ⟨hkN, h1k, hk2⟩ := (mem_dom_iff hcut).mp hk
  rw [FINSEQ_1.th59 hf two_isNatural h2] at hk2
  show FUNCT_1.apply (RELAT_1.restrict f (FINSEQ_1.Seg XCMPLX_1.two)) k = _
  rw [FUNCT_1.th49 hf.1.2 ((FINSEQ_1.th1 hkN).mpr ⟨h1k, hk2⟩)]
  by_cases hk1 : k = FUNCT_3.one
  · rw [hk1, pairSeq_fst]; rfl
  · have hkeq2 : k = XCMPLX_1.two := by
      obtain ⟨j, hjN, hj_eq⟩ := (NAT_1.th6 hkN).resolve_left (fun h0 => zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (h0 ▸ h1k)))
      have h1j := nat_ge_one_of_ne_zero hjN (fun h0 => hk1 (by rw [hj_eq, h0, zero_add_r one_isReal]))
      have h2le : XCMPLX_1.two ≤ᵉ k := by
        rw [hj_eq, two_eq_one_add_one]; exact XREAL_1.th7 one_isReal (nat_isReal hjN) one_isReal one_isReal h1j (XXREAL_0.le_refl (re one_isReal))
      exact le_antisymm_r (nat_isReal hkN) two_isReal hk2 h2le
    rw [hkeq2, pairSeq_snd]; rfl

/-- `FINSEQ_5:82` (`Th82`): `k + 1 ≤ len f → f | (k + 1) = (f | k) ^ <*f/.(k + 1)*>`. -/
theorem th82 {f k : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hk : ORDINAL1.isNatural k)
    (hle : k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f) :
    FINSEQ_1.cut f (k +ᶜ FUNCT_3.one) = FINSEQ_1.concat (FINSEQ_1.cut f k) (FINSEQ_1.singletonSeq (PARTFUN1.apply_at f (k +ᶜ FUNCT_3.one))) := by
  have hdom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom f :=
    (mem_dom_iff hf).mpr ⟨NAT_1.add_isNatural hk one_isNatural, by rw [XCMPLX_0.add_comm (rc (nat_isReal hk)) (rc one_isReal)]; exact NAT_1.th11 one_isNatural hk, hle⟩
  exact th10 hf (FINSEQ_1.cut_isFinSequence hf hk) hk hdom rfl

/-- `FINSEQ_5:83` (`Th83`): `i < len p → p | (i + 1) = (p | i) ^ <*p.(i + 1)*>`. -/
theorem th83 {p i : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hi : ORDINAL1.isNatural i)
    (hlt : i <ᵉ FINSEQ_1.len p) :
    FINSEQ_1.cut p (i +ᶜ FUNCT_3.one) = FINSEQ_1.concat (FINSEQ_1.cut p i) (FINSEQ_1.singletonSeq (FUNCT_1.apply p (i +ᶜ FUNCT_3.one))) := by
  have hne : p ≠ ∅ := fun h0 => by rw [h0, FINSEQ_1.len_empty] at hlt; exact hlt.2 (le_antisymm_r (nat_isReal hi) zero_isReal hlt.1 (NAT_1.th2 hi))
  obtain ⟨j, hjN, hj_eq⟩ := th7 hp hne
  have hij : i ≤ᵉ j := (NAT_1.th13 hi hjN).mp (hj_eq.symm ▸ hlt)
  have hle : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len p := by
    rw [← hj_eq]; exact XREAL_1.th7 (nat_isReal hi) (nat_isReal hjN) one_isReal one_isReal hij (XXREAL_0.le_refl (re one_isReal))
  exact th82 hp hi hle

/-- `FINSEQ_5:84`: `1 ≤ n ∧ n ≤ len p → p = (p | (n -' 1)) ^ <*p.n*> ^ (p /^ n)`. -/
theorem th84 {p n : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hn : ORDINAL1.isNatural n)
    (h1n : FUNCT_3.one ≤ᵉ n) (hnle : n ≤ᵉ FINSEQ_1.len p) :
    p = FINSEQ_1.concat (FINSEQ_1.concat (FINSEQ_1.cut p (n -' FUNCT_3.one)) (FINSEQ_1.singletonSeq (FUNCT_1.apply p n))) (RFINSEQ.drop p n) := by
  obtain ⟨k, hkN, hk_eq⟩ := (NAT_1.th6 hn).resolve_left (fun h0 => zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 (h0 ▸ h1n)))
  have hsub : n -' FUNCT_3.one = k := by
    rw [XREAL_1.th233 (nat_isReal hn) one_isReal h1n, hk_eq, add_sub_c (nat_isReal hkN) one_isReal]
  have h82 := th82 hp hkN (hk_eq ▸ hnle)
  rw [← hk_eq] at h82
  rw [hsub, show FUNCT_1.apply p n = PARTFUN1.apply_at p n from rfl, ← h82, RFINSEQ.th8 hp hn]

end FINSEQ_5
