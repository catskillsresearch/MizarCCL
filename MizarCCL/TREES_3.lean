module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ENUMSET1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_6
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.FINSET_1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XXREAL_3
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.TREES_1
public import MizarCCL.TREES_2

/-!
# MML Article `TREES_3` (index 118)

Translation of MML article `TREES_3` ("Sets and Functions of Trees and Joining Operations
of Trees", by Grzegorz Bancerek).

Contents:
- Definitions `Def1`–`Def18`: `Trees`, `FinTrees`, `constituted-Trees` / `FinTrees` / `DTrees`,
  `DTree-set of D`, `Trees(D)`, `FinTrees(D)`, `Tree-yielding` / `FinTree-yielding` /
  `DTree-yielding`, `DecoratedTree of D,E`, `DTree-set of D,E`, `T`1`, `T`2`,
  `T-Substitution of T`, `T-Substitution of n`, `tree p`, `^T`, `tree(T1,T2)`, `roots p`;
- Redefinitions and cluster registrations;
- Theorems `th1`–`th81` (0 canceled).
-/

@[expose] public section

namespace TREES_3

open TARSKI (pair upair)

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

-- ============================================================================
-- Local helpers
-- ============================================================================

private theorem rc {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  XCMPLX_0.real_isComplex hx

private theorem re {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  XXREAL_0.real_isExtReal hx

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  (ORDINAL1.def12 _).mpr NUMBERS.zero_mem_NAT

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro x
  change x ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ x ∈ (∅ : TarskiSet.{u}) ∪ TARSKI.singleton ∅
  rw [XBOOLE_0.def3]
  exact ⟨Or.inr, fun h => h.elim (fun h0 => False.elim ((XBOOLE_0.empty_iff x).mp h0)) id⟩

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  show (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.NAT
  rw [one_eq_succ_zero]
  exact (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1

private theorem nat_mem_omega {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n ∈ ORDINAL1.omega :=
  (ORDINAL1.def12 n).mp hn

private theorem mem_omega_nat {n : TarskiSet.{u}} (hn : n ∈ ORDINAL1.omega) : ORDINAL1.isNatural n :=
  (ORDINAL1.def12 n).mpr hn

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  (XREAL_0.def1 n).mpr (NUMBERS.th19 n (nat_mem_omega hn))

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XXREAL_0.isExtReal n :=
  re (nat_isReal hn)

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := nat_isReal zero_isNatural
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := nat_isReal one_isNatural

private theorem two_eq_one_add_one : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one :=
  NAT_1.th38 one_isNatural

private theorem two_isNatural : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) := by
  rw [two_eq_one_add_one]; exact NAT_1.add_isNatural one_isNatural one_isNatural

private theorem one_ne_zero : (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := by
  intro h
  have h0 : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := (TARSKI.def1 ∅ ∅).mpr rfl
  change (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) at h0
  rw [h] at h0; exact (XBOOLE_0.empty_iff ∅).mp h0

private theorem le_refl_n {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n ≤ᵉ n :=
  XXREAL_0.le_refl (nat_isExtReal hn)

private theorem le_trans_n {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (nat_isExtReal ha) (nat_isExtReal hb) (nat_isExtReal hc) h1 h2

private theorem le_antisymm_n {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (nat_isExtReal ha) (nat_isExtReal hb) h1 h2

private theorem le_total_n {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) : a ≤ᵉ b ∨ b ≤ᵉ a :=
  XXREAL_0.le_connected (nat_isExtReal ha) (nat_isExtReal hb)

private theorem lt_trans_le_n {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c :=
  ⟨le_trans_n ha hb hc h1.1 h2, fun heq => h1.2 (le_antisymm_n ha hb h1.1 (heq ▸ h2))⟩

private theorem le_trans_lt_n {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h1 : a ≤ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans_n ha hb hc h1 h2.1, fun heq => h2.2 (le_antisymm_n hb hc h2.1 (heq ▸ h1))⟩

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨NAT_1.nat_nonneg one_isNatural, Ne.symm one_ne_zero⟩

private theorem one_lt_two : (FUNCT_3.one : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
  rw [two_eq_one_add_one]; exact XREAL_1.th29 one_isReal one_isReal zero_lt_one

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two :=
  lt_trans_le_n zero_isNatural one_isNatural two_isNatural zero_lt_one one_lt_two.1

private theorem add_zero_n {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n +ᶜ (∅ : TarskiSet.{u}) = n := by
  rw [← XXREAL_3.extAdd_real (nat_isReal hn) zero_isReal, XXREAL_3.th4 (nat_isExtReal hn)]

private theorem zero_add_n {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    (∅ : TarskiSet.{u}) +ᶜ n = n := by
  rw [XCMPLX_0.add_comm (rc zero_isReal) (rc (nat_isReal hn)), add_zero_n hn]

noncomputable def sep (X : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation X P)

theorem sep_iff (X : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) (x : TarskiSet.{u}) :
    x ∈ sep X P ↔ x ∈ X ∧ P x :=
  Classical.choose_spec (XBOOLE_0.sch_separation X P) x

private theorem rng_singletonSeq (x : TarskiSet.{u}) :
    RELAT_1.rng (FINSEQ_1.singletonSeq x) = TARSKI.singleton x :=
  ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2

private theorem seg_isNatural {k x : TarskiSet.{u}} (hx : x ∈ FINSEQ_1.Seg k) :
    ORDINAL1.isNatural x := ((FINSEQ_1.def1 k x).mp hx).1

private theorem seg_zero : FINSEQ_1.Seg (∅ : TarskiSet.{u}) = ∅ := by
  refine TARSKI.extensionality fun x => ⟨fun hx => ?_, fun hx => ((XBOOLE_0.empty_iff x).mp hx).elim⟩
  have hN := seg_isNatural hx
  obtain ⟨h1, h0⟩ := (FINSEQ_1.th1 hN).mp hx
  exact (zero_lt_one.2 (le_antisymm_n zero_isNatural one_isNatural zero_lt_one.1
    (le_trans_n one_isNatural hN zero_isNatural h1 h0))).elim

private theorem eq_empty_of_len_zero {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (h : FINSEQ_1.len p = ∅) : p = ∅ := by
  have hd : RELAT_1.dom p = ∅ := by rw [← FINSEQ_1.def3 hp, h, seg_zero]
  exact RELAT_1.th41 hp.1.1 (Or.inl hd)

private theorem finseq_lambda {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k)
    (F : TarskiSet.{u} → TarskiSet.{u}) :
    ∃ q : TarskiSet.{u}, FINSEQ_1.isFinSequence q ∧ FINSEQ_1.len q = k ∧
      ∀ j, j ∈ FINSEQ_1.Seg k → FUNCT_1.apply q j = F j := by
  obtain ⟨q, hqf, hqdom, hqapp⟩ := FUNCT_1.sch_Lambda (FINSEQ_1.Seg k) F
  have hqfs : FINSEQ_1.isFinSequence q := ⟨hqf, k, hk, hqdom⟩
  exact ⟨q, hqfs, FINSEQ_1.len_eq_of_dom hqfs hk hqdom, hqapp⟩

private theorem def7_left {p q k : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hq : FINSEQ_1.isFinSequence q) (hk : k ∈ RELAT_1.dom p) :
    FUNCT_1.apply (FINSEQ_1.concat p q) k = FUNCT_1.apply p k :=
  (FINSEQ_1.def7 hp hq).2.1 k hk

private theorem def7_right {p q k : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hq : FINSEQ_1.isFinSequence q) (hk : k ∈ RELAT_1.dom q) :
    FUNCT_1.apply (FINSEQ_1.concat p q) (FINSEQ_1.len p +ᶜ k) = FUNCT_1.apply q k :=
  (FINSEQ_1.def7 hp hq).2.2 k hk

private theorem concat_empty_r {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    FINSEQ_1.concat p (∅ : TarskiSet.{u}) = p := (FINSEQ_1.th34 hp).1

private theorem concat_empty_l {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    FINSEQ_1.concat (∅ : TarskiSet.{u}) p = p := (FINSEQ_1.th34 hp).2


private theorem nat_one_le_of_ne_zero {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hk0 : k ≠ ∅) :
    FUNCT_3.one ≤ᵉ k := by
  by_cases hk1 : k = FUNCT_3.one
  · rw [hk1]; exact le_refl_n one_isNatural
  · rcases le_total_n one_isNatural hk with h | h
    · exact h
    · exfalso
      have hklt : k <ᵉ (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one := by
        rw [zero_add_n one_isNatural]; exact ⟨h, hk1⟩
      have hk0' : k ≤ᵉ ∅ := (NAT_1.th13 hk zero_isNatural).mp hklt
      exact hk0 (le_antisymm_n hk zero_isNatural hk0' (NAT_1.nat_nonneg hk))

private theorem nat_lt_iff_add_one_le {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    a <ᵉ b ↔ a +ᶜ FUNCT_3.one ≤ᵉ b := by
  constructor
  · intro hlt
    obtain ⟨k, hk, hbk⟩ := NAT_1.th10 ha hb hlt.1
    have hk0 : k ≠ ∅ := by intro h0; subst h0; rw [add_zero_n ha] at hbk; exact hlt.2 hbk.symm
    have h1k := nat_one_le_of_ne_zero hk hk0
    rw [hbk, XCMPLX_0.add_comm (rc (nat_isReal ha)) (rc one_isReal),
        XCMPLX_0.add_comm (rc (nat_isReal ha)) (rc (nat_isReal hk))]
    exact (XREAL_1.th6 one_isReal (nat_isReal hk) (nat_isReal ha)).mp h1k
  · intro hle
    exact lt_trans_le_n ha (NAT_1.add_isNatural ha one_isNatural) hb
      (XREAL_1.th29 one_isReal (nat_isReal ha) zero_lt_one) hle

private theorem concat_cancel_left {r p q : TarskiSet.{u}}
    (hr : FINSEQ_1.isFinSequence r) (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (h : FINSEQ_1.concat r p = FINSEQ_1.concat r q) : p = q :=
  FINSEQ_1.th33 hp hq hr (Or.inr h)

private theorem inter_self_set (X : TarskiSet.{u}) : X ∩ X = X :=
  TARSKI.extensionality fun x => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (hX : X ≠ ∅) : ∃ x, x ∈ X :=
  Classical.byContradiction fun h => hX (TARSKI.extensionality fun x =>
    ⟨fun hx => (h ⟨x, hx⟩).elim, fun hx => ((XBOOLE_0.empty_iff x).mp hx).elim⟩)

private theorem ne_empty_of_mem {X x : TarskiSet.{u}} (hx : x ∈ X) : X ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hx)

private theorem concat_isFinSeqOf_nat {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequenceOf ORDINAL1.omega p) (hq : FINSEQ_1.isFinSequenceOf ORDINAL1.omega q) :
    FINSEQ_1.isFinSequenceOf ORDINAL1.omega (FINSEQ_1.concat p q) :=
  ⟨FINSEQ_1.concat_isFinSequence hp.1 hq.1,
   by rw [FINSEQ_1.th31 hp.1 hq.1]; exact XBOOLE_1.th8 hp.2 hq.2⟩

private theorem singleton_nat_isFinSeqOf {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSEQ_1.isFinSequenceOf ORDINAL1.omega (FINSEQ_1.singletonSeq n) :=
  ⟨FINSEQ_1.singletonSeq_isFinSequence n, by
    rw [rng_singletonSeq n]
    intro x hx; rw [(TARSKI.def1 n x).mp hx]; exact nat_mem_omega hn⟩

private theorem tree_elem_isFinSeqOf {T x : TarskiSet.{u}} (hT : TREES_1.isTree T) (hx : x ∈ T) :
    FINSEQ_1.isFinSequenceOf ORDINAL1.omega x :=
  (FINSEQ_1.def11 ORDINAL1.omega x).mp (hT.1.1 x hx)

private theorem lm3 {p n : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hn : ORDINAL1.isNatural n) (hlt : n <ᵉ FINSEQ_1.len p) :
    n +ᶜ FUNCT_3.one ∈ RELAT_1.dom p ∧ FUNCT_1.apply p (n +ᶜ FUNCT_3.one) ∈ RELAT_1.rng p := by
  have h1le : FUNCT_3.one ≤ᵉ n +ᶜ FUNCT_3.one := by
    have h := NAT_1.th11 one_isNatural hn
    rwa [XCMPLX_0.add_comm (rc one_isReal) (rc (nat_isReal hn))] at h
  have hle : n +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len p :=
    (nat_lt_iff_add_one_le hn (FINSEQ_1.len_isNatural hp)).mp hlt
  have hdom : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := by
    rw [← FINSEQ_1.def3 hp]
    exact (FINSEQ_1.th1 (NAT_1.add_isNatural hn one_isNatural)).mpr ⟨h1le, hle⟩
  exact ⟨hdom, (FUNCT_1.def3 hp.1.2).mpr ⟨n +ᶜ FUNCT_3.one, hdom, rfl⟩⟩

private theorem singleton_concat_inj {n m p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (heq : FINSEQ_1.concat (FINSEQ_1.singletonSeq n) p =
           FINSEQ_1.concat (FINSEQ_1.singletonSeq m) q) :
    n = m ∧ p = q := by
  have h1n : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq n) := by
    rw [(FINSEQ_1.def8 n).1]; exact (FINSEQ_1.th1 one_isNatural).mpr ⟨le_refl_n one_isNatural, le_refl_n one_isNatural⟩
  have h1m : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq m) := by
    rw [(FINSEQ_1.def8 m).1]; exact (FINSEQ_1.th1 one_isNatural).mpr ⟨le_refl_n one_isNatural, le_refl_n one_isNatural⟩
  have hnm : n = m := by
    have hL := def7_left (FINSEQ_1.singletonSeq_isFinSequence n) hp h1n
    have hR := def7_left (FINSEQ_1.singletonSeq_isFinSequence m) hq h1m
    rw [(FINSEQ_1.def8 n).2] at hL
    rw [(FINSEQ_1.def8 m).2] at hR
    rw [← hL, ← hR, heq]
  subst hnm
  exact ⟨rfl, concat_cancel_left (FINSEQ_1.singletonSeq_isFinSequence n) hp hq heq⟩

private theorem singleton_concat_ne_empty {n p : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) :
    FINSEQ_1.concat (FINSEQ_1.singletonSeq n) p ≠ ∅ := by
  intro h
  have hlen := FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence n) hp
  rw [h, FINSEQ_1.len_empty, FINSEQ_1.len_singletonSeq] at hlen
  have h1 : FUNCT_3.one ≤ᵉ (∅ : TarskiSet.{u}) := by
    rw [hlen]; exact NAT_1.th11 one_isNatural (FINSEQ_1.len_isNatural hp)
  exact zero_lt_one.2 (le_antisymm_n zero_isNatural one_isNatural zero_lt_one.1 h1)

private theorem non_empty_finseq_head {x : TarskiSet.{u}}
    (hx : FINSEQ_1.isFinSequenceOf ORDINAL1.omega x) (hne : x ≠ ∅) :
    ∃ n q, ORDINAL1.isNatural n ∧ FINSEQ_1.isFinSequenceOf ORDINAL1.omega q ∧
      x = FINSEQ_1.concat (FINSEQ_1.singletonSeq n) q := by
  have hlen_ne : FINSEQ_1.len x ≠ ∅ := fun h => hne (eq_empty_of_len_zero hx.1 h)
  have hlen_pos : (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len x :=
    ⟨NAT_1.nat_nonneg (FINSEQ_1.len_isNatural hx.1), Ne.symm hlen_ne⟩
  have h1le : FUNCT_3.one ≤ᵉ FINSEQ_1.len x := by
    have := (nat_lt_iff_add_one_le zero_isNatural (FINSEQ_1.len_isNatural hx.1)).mp hlen_pos
    rwa [zero_add_n one_isNatural] at this
  obtain ⟨m, hm, hlen_eq⟩ := NAT_1.th10 one_isNatural (FINSEQ_1.len_isNatural hx.1) h1le
  have h1dom : FUNCT_3.one ∈ RELAT_1.dom x := by
    rw [← FINSEQ_1.def3 hx.1]
    exact (FINSEQ_1.th1 one_isNatural).mpr ⟨le_refl_n one_isNatural, h1le⟩
  have hn_mem : FUNCT_1.apply x FUNCT_3.one ∈ ORDINAL1.omega :=
    hx.2 _ ((FUNCT_1.def3 hx.1.1.2).mpr ⟨FUNCT_3.one, h1dom, rfl⟩)
  have hn : ORDINAL1.isNatural (FUNCT_1.apply x FUNCT_3.one) := mem_omega_nat hn_mem
  obtain ⟨q, hqfs, hqlen, hqapp⟩ :=
    finseq_lambda (k := m) hm (fun j => FUNCT_1.apply x (FUNCT_3.one +ᶜ j))
  have hqOf : FINSEQ_1.isFinSequenceOf ORDINAL1.omega q := by
    refine ⟨hqfs, fun y hy => ?_⟩
    obtain ⟨j, hjdom, rfl⟩ := (FUNCT_1.def3 hqfs.1.2).mp hy
    rw [← FINSEQ_1.def3 hqfs, hqlen] at hjdom
    have hjN : ORDINAL1.isNatural j := seg_isNatural hjdom
    obtain ⟨hj1, hjm⟩ := (FINSEQ_1.th1 hjN).mp hjdom
    rw [hqapp j hjdom]
    have h1j_dom : FUNCT_3.one +ᶜ j ∈ RELAT_1.dom x := by
      rw [← FINSEQ_1.def3 hx.1]
      refine (FINSEQ_1.th1 (NAT_1.add_isNatural one_isNatural hjN)).mpr ⟨NAT_1.th11 one_isNatural hjN, ?_⟩
      rw [hlen_eq, XCMPLX_0.add_comm (rc one_isReal) (rc (nat_isReal hjN)),
          XCMPLX_0.add_comm (rc one_isReal) (rc (nat_isReal hm))]
      exact (XREAL_1.th6 (nat_isReal hjN) (nat_isReal hm) one_isReal).mp hjm
    exact hx.2 _ ((FUNCT_1.def3 hx.1.1.2).mpr ⟨FUNCT_3.one +ᶜ j, h1j_dom, rfl⟩)
  refine ⟨FUNCT_1.apply x FUNCT_3.one, q, hn, hqOf, ?_⟩
  have hcfs := FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence (FUNCT_1.apply x FUNCT_3.one)) hqfs
  have hclen : FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.singletonSeq (FUNCT_1.apply x FUNCT_3.one)) q) = FINSEQ_1.len x := by
    rw [FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence _) hqfs, FINSEQ_1.len_singletonSeq, hqlen, hlen_eq]
  refine FINSEQ_1.th14 hx.1 hcfs hclen.symm fun j hjN hj1 hjlen => ?_
  by_cases hj1eq : j = FUNCT_3.one
  · subst hj1eq
    have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq (FUNCT_1.apply x FUNCT_3.one)) := by
      rw [(FINSEQ_1.def8 _).1]
      exact (FINSEQ_1.th1 one_isNatural).mpr ⟨le_refl_n one_isNatural, le_refl_n one_isNatural⟩
    rw [def7_left (FINSEQ_1.singletonSeq_isFinSequence _) hqfs h1d, (FINSEQ_1.def8 _).2]
  · obtain ⟨k, hkN, hjk⟩ := NAT_1.th10 one_isNatural hjN hj1
    have hk_ne0 : k ≠ ∅ := by
      intro hk0; subst hk0; rw [add_zero_n one_isNatural] at hjk; exact hj1eq hjk
    have hk1 : FUNCT_3.one ≤ᵉ k := by
      have := (nat_lt_iff_add_one_le zero_isNatural hkN).mp ⟨NAT_1.nat_nonneg hkN, Ne.symm hk_ne0⟩
      rwa [zero_add_n one_isNatural] at this
    have hkm : k ≤ᵉ m := by
      rw [hjk, hlen_eq] at hjlen
      rw [XCMPLX_0.add_comm (rc one_isReal) (rc (nat_isReal hkN)),
          XCMPLX_0.add_comm (rc one_isReal) (rc (nat_isReal hm))] at hjlen
      exact (XREAL_1.th6 (nat_isReal hkN) (nat_isReal hm) one_isReal).mpr hjlen
    have hkseg : k ∈ FINSEQ_1.Seg m := (FINSEQ_1.th1 hkN).mpr ⟨hk1, hkm⟩
    have hkdom : k ∈ RELAT_1.dom q := by rw [← FINSEQ_1.def3 hqfs, hqlen]; exact hkseg
    have hright := def7_right (FINSEQ_1.singletonSeq_isFinSequence (FUNCT_1.apply x FUNCT_3.one)) hqfs hkdom
    rw [FINSEQ_1.len_singletonSeq, ← hjk] at hright
    rw [hright, hqapp k hkseg, ← hjk]

-- ============================================================================
-- Section 1: Trees, FinTrees, and constituted-* attributes (Def1–Def5, th1–th20)
-- ============================================================================

/-- `TREES_3:def 1`: `Trees` is the set of all trees. -/
noncomputable def Trees : TarskiSet.{u} :=
  sep (ZFMISC_1.bool (FINSEQ_1.finSeqs ORDINAL1.omega)) TREES_1.isTree

/-- `TREES_3:def 1` specification: `x ∈ Trees ↔ isTree x`. -/
theorem def1 (x : TarskiSet.{u}) : x ∈ (Trees : TarskiSet.{u}) ↔ TREES_1.isTree x := by
  rw [Trees, sep_iff]
  exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.def1 _ _).mpr h.1.1, h⟩⟩

/-- Registration: `Trees` is non-empty. -/
theorem Trees_ne_empty : (Trees : TarskiSet.{u}) ≠ ∅ :=
  ne_empty_of_mem ((def1 (TARSKI.singleton ∅)).mpr TREES_1.th23)

/-- `TREES_3:def 2`: `FinTrees` is the subset of `Trees` consisting of all finite trees. -/
noncomputable def FinTrees : TarskiSet.{u} :=
  sep (Trees : TarskiSet.{u}) FINSET_1.isFinite

theorem FinTrees_subset_Trees : (FinTrees : TarskiSet.{u}) ⊆ Trees :=
  fun _ hx => ((sep_iff _ _ _).mp hx).1

/-- `TREES_3:def 2` specification: `x ∈ FinTrees ↔ isFinite x ∧ isTree x`. -/
theorem def2 (x : TarskiSet.{u}) :
    x ∈ (FinTrees : TarskiSet.{u}) ↔ FINSET_1.isFinite x ∧ TREES_1.isTree x := by
  rw [FinTrees, sep_iff, def1]; exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩

/-- Registration: `FinTrees` is non-empty. -/
theorem FinTrees_ne_empty : (FinTrees : TarskiSet.{u}) ≠ ∅ :=
  ne_empty_of_mem ((def2 (TARSKI.singleton ∅)).mpr ⟨FINSET_1.singleton_isFinite ∅, TREES_1.th23⟩)

/-- `TREES_3:def 3`: `X is constituted-Trees`. -/
def isConstitutedTrees (X : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ X → TREES_1.isTree x

/-- `TREES_3:def 4`: `X is constituted-FinTrees`. -/
def isConstitutedFinTrees (X : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ X → FINSET_1.isFinite x ∧ TREES_1.isTree x

/-- `TREES_3:def 5`: `X is constituted-DTrees`. -/
def isConstitutedDTrees (X : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ X → TREES_2.isDecoratedTree x

/-- `TREES_3:1`: `X is constituted-Trees ↔ X ⊆ Trees`. -/
theorem th1 {X : TarskiSet.{u}} : isConstitutedTrees X ↔ X ⊆ Trees :=
  ⟨fun h x hx => (def1 x).mpr (h x hx), fun h x hx => (def1 x).mp (h x hx)⟩

/-- `TREES_3:2`: `X is constituted-FinTrees ↔ X ⊆ FinTrees`. -/
theorem th2 {X : TarskiSet.{u}} : isConstitutedFinTrees X ↔ X ⊆ FinTrees :=
  ⟨fun h x hx => (def2 x).mpr (h x hx), fun h x hx => (def2 x).mp (h x hx)⟩

/-- `TREES_3:3`. -/
theorem th3 {X Y : TarskiSet.{u}} :
    (isConstitutedTrees X ∧ isConstitutedTrees Y) ↔ isConstitutedTrees (X ∪ Y) :=
  ⟨fun ⟨hX, hY⟩ x hx => ((XBOOLE_0.def3 X Y x).mp hx).elim (hX x) (hY x),
   fun h => ⟨fun x hx => h x ((XBOOLE_0.def3 X Y x).mpr (Or.inl hx)),
             fun x hx => h x ((XBOOLE_0.def3 X Y x).mpr (Or.inr hx))⟩⟩

/-- `TREES_3:4`. -/
theorem th4 {X Y : TarskiSet.{u}} (hX : isConstitutedTrees X) (hY : isConstitutedTrees Y) :
    isConstitutedTrees (XBOOLE_0.symmdiff X Y) :=
  fun x hx => ((XBOOLE_0.def3 (X \ Y) (Y \ X) x).mp hx).elim
    (fun h => hX x ((XBOOLE_0.def5 X Y x).mp h).1)
    (fun h => hY x ((XBOOLE_0.def5 Y X x).mp h).1)

/-- `TREES_3:5`. -/
theorem th5 {X Y : TarskiSet.{u}} (hX : isConstitutedTrees X) :
    isConstitutedTrees (X ∩ Y) ∧ isConstitutedTrees (Y ∩ X) ∧ isConstitutedTrees (X \ Y) :=
  ⟨fun x hx => hX x ((XBOOLE_0.def4 X Y x).mp hx).1,
   fun x hx => hX x ((XBOOLE_0.def4 Y X x).mp hx).2,
   fun x hx => hX x ((XBOOLE_0.def5 X Y x).mp hx).1⟩

/-- `TREES_3:6`. -/
theorem th6 {X Y : TarskiSet.{u}} :
    (isConstitutedFinTrees X ∧ isConstitutedFinTrees Y) ↔ isConstitutedFinTrees (X ∪ Y) :=
  ⟨fun ⟨hX, hY⟩ x hx => ((XBOOLE_0.def3 X Y x).mp hx).elim (hX x) (hY x),
   fun h => ⟨fun x hx => h x ((XBOOLE_0.def3 X Y x).mpr (Or.inl hx)),
             fun x hx => h x ((XBOOLE_0.def3 X Y x).mpr (Or.inr hx))⟩⟩

/-- `TREES_3:7`. -/
theorem th7 {X Y : TarskiSet.{u}} (hX : isConstitutedFinTrees X) (hY : isConstitutedFinTrees Y) :
    isConstitutedFinTrees (XBOOLE_0.symmdiff X Y) :=
  fun x hx => ((XBOOLE_0.def3 (X \ Y) (Y \ X) x).mp hx).elim
    (fun h => hX x ((XBOOLE_0.def5 X Y x).mp h).1)
    (fun h => hY x ((XBOOLE_0.def5 Y X x).mp h).1)

/-- `TREES_3:8`. -/
theorem th8 {X Y : TarskiSet.{u}} (hX : isConstitutedFinTrees X) :
    isConstitutedFinTrees (X ∩ Y) ∧ isConstitutedFinTrees (Y ∩ X) ∧ isConstitutedFinTrees (X \ Y) :=
  ⟨fun x hx => hX x ((XBOOLE_0.def4 X Y x).mp hx).1,
   fun x hx => hX x ((XBOOLE_0.def4 Y X x).mp hx).2,
   fun x hx => hX x ((XBOOLE_0.def5 X Y x).mp hx).1⟩

/-- `TREES_3:9`. -/
theorem th9 {X Y : TarskiSet.{u}} :
    (isConstitutedDTrees X ∧ isConstitutedDTrees Y) ↔ isConstitutedDTrees (X ∪ Y) :=
  ⟨fun ⟨hX, hY⟩ x hx => ((XBOOLE_0.def3 X Y x).mp hx).elim (hX x) (hY x),
   fun h => ⟨fun x hx => h x ((XBOOLE_0.def3 X Y x).mpr (Or.inl hx)),
             fun x hx => h x ((XBOOLE_0.def3 X Y x).mpr (Or.inr hx))⟩⟩

/-- `TREES_3:10`. -/
theorem th10 {X Y : TarskiSet.{u}} (hX : isConstitutedDTrees X) (hY : isConstitutedDTrees Y) :
    isConstitutedDTrees (XBOOLE_0.symmdiff X Y) :=
  fun x hx => ((XBOOLE_0.def3 (X \ Y) (Y \ X) x).mp hx).elim
    (fun h => hX x ((XBOOLE_0.def5 X Y x).mp h).1)
    (fun h => hY x ((XBOOLE_0.def5 Y X x).mp h).1)

/-- `TREES_3:11`. -/
theorem th11 {X Y : TarskiSet.{u}} (hX : isConstitutedDTrees X) :
    isConstitutedDTrees (X ∩ Y) ∧ isConstitutedDTrees (Y ∩ X) ∧ isConstitutedDTrees (X \ Y) :=
  ⟨fun x hx => hX x ((XBOOLE_0.def4 X Y x).mp hx).1,
   fun x hx => hX x ((XBOOLE_0.def4 Y X x).mp hx).2,
   fun x hx => hX x ((XBOOLE_0.def5 X Y x).mp hx).1⟩

/-- Registration: empty set is `constituted-Trees`, `constituted-FinTrees`, `constituted-DTrees`. -/
theorem empty_isConstituted :
    isConstitutedTrees (∅ : TarskiSet.{u}) ∧
    isConstitutedFinTrees (∅ : TarskiSet.{u}) ∧
    isConstitutedDTrees (∅ : TarskiSet.{u}) :=
  ⟨fun x hx => ((XBOOLE_0.empty_iff x).mp hx).elim,
   fun x hx => ((XBOOLE_0.empty_iff x).mp hx).elim,
   fun x hx => ((XBOOLE_0.empty_iff x).mp hx).elim⟩

/-- `TREES_3:12`. -/
theorem th12 {x : TarskiSet.{u}} : isConstitutedTrees (TARSKI.singleton x) ↔ TREES_1.isTree x :=
  ⟨fun h => h x ((TARSKI.def1 x x).mpr rfl),
   fun hx y hy => (TARSKI.def1 x y).mp hy ▸ hx⟩

/-- `TREES_3:13`. -/
theorem th13 {x : TarskiSet.{u}} :
    isConstitutedFinTrees (TARSKI.singleton x) ↔ FINSET_1.isFinite x ∧ TREES_1.isTree x :=
  ⟨fun h => h x ((TARSKI.def1 x x).mpr rfl),
   fun hx y hy => (TARSKI.def1 x y).mp hy ▸ hx⟩

/-- `TREES_3:14`. -/
theorem th14 {x : TarskiSet.{u}} :
    isConstitutedDTrees (TARSKI.singleton x) ↔ TREES_2.isDecoratedTree x :=
  ⟨fun h => h x ((TARSKI.def1 x x).mpr rfl),
   fun hx y hy => (TARSKI.def1 x y).mp hy ▸ hx⟩

/-- `TREES_3:15`. -/
theorem th15 {x y : TarskiSet.{u}} :
    isConstitutedTrees (upair x y) ↔ TREES_1.isTree x ∧ TREES_1.isTree y :=
  ⟨fun h => ⟨h x ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
             h y ((TARSKI.def2 x y y).mpr (Or.inr rfl))⟩,
   fun ⟨hx, hy⟩ z hz => ((TARSKI.def2 x y z).mp hz).elim (· ▸ hx) (· ▸ hy)⟩

/-- `TREES_3:16`. -/
theorem th16 {x y : TarskiSet.{u}} :
    isConstitutedFinTrees (upair x y) ↔
      (FINSET_1.isFinite x ∧ TREES_1.isTree x) ∧ (FINSET_1.isFinite y ∧ TREES_1.isTree y) :=
  ⟨fun h => ⟨h x ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
             h y ((TARSKI.def2 x y y).mpr (Or.inr rfl))⟩,
   fun ⟨hx, hy⟩ z hz => ((TARSKI.def2 x y z).mp hz).elim (· ▸ hx) (· ▸ hy)⟩

/-- `TREES_3:17`. -/
theorem th17 {x y : TarskiSet.{u}} :
    isConstitutedDTrees (upair x y) ↔ TREES_2.isDecoratedTree x ∧ TREES_2.isDecoratedTree y :=
  ⟨fun h => ⟨h x ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
             h y ((TARSKI.def2 x y y).mpr (Or.inr rfl))⟩,
   fun ⟨hx, hy⟩ z hz => ((TARSKI.def2 x y z).mp hz).elim (· ▸ hx) (· ▸ hy)⟩

/-- `TREES_3:18`. -/
theorem th18 {X Y : TarskiSet.{u}} (hX : isConstitutedTrees X) (hYX : Y ⊆ X) :
    isConstitutedTrees Y := fun x hx => hX x (hYX x hx)

/-- `TREES_3:19`. -/
theorem th19 {X Y : TarskiSet.{u}} (hX : isConstitutedFinTrees X) (hYX : Y ⊆ X) :
    isConstitutedFinTrees Y := fun x hx => hX x (hYX x hx)

/-- `TREES_3:20`. -/
theorem th20 {X Y : TarskiSet.{u}} (hX : isConstitutedDTrees X) (hYX : Y ⊆ X) :
    isConstitutedDTrees Y := fun x hx => hX x (hYX x hx)

-- Registrations for constituted-*
theorem exists_finite_nonempty_constitutedFinTrees :
    ∃ X : TarskiSet.{u}, FINSET_1.isFinite X ∧ isConstitutedTrees X ∧ isConstitutedFinTrees X ∧ X ≠ ∅ :=
  ⟨TARSKI.singleton (TARSKI.singleton ∅),
   FINSET_1.singleton_isFinite _,
   th12.mpr TREES_1.th23,
   th13.mpr ⟨FINSET_1.singleton_isFinite ∅, TREES_1.th23⟩,
   ne_empty_of_mem ((TARSKI.def1 _ _).mpr rfl)⟩

theorem exists_finite_nonempty_constitutedDTrees :
    ∃ X : TarskiSet.{u}, FINSET_1.isFinite X ∧ isConstitutedDTrees X ∧ X ≠ ∅ := by
  have hdt : TREES_2.isDecoratedTree (FUNCOP_1.mapsTo (TARSKI.singleton ∅) ∅) :=
    ⟨FUNCOP_1.mapsTo_isFunction _ _, by unfold TREES_2.isDecoratedTreeLike; rw [FUNCOP_1.mapsTo_dom _ _]; exact TREES_1.th23⟩
  exact ⟨TARSKI.singleton (FUNCOP_1.mapsTo (TARSKI.singleton ∅) ∅),
         FINSET_1.singleton_isFinite _, th14.mpr hdt,
         ne_empty_of_mem ((TARSKI.def1 _ _).mpr rfl)⟩

theorem isConstitutedFinTrees_isConstitutedTrees {X : TarskiSet.{u}} (h : isConstitutedFinTrees X) :
    isConstitutedTrees X := fun x hx => (h x hx).2

theorem isConstitutedDTrees_isFunctional {X : TarskiSet.{u}} (h : isConstitutedDTrees X) :
    ∀ x, x ∈ X → FUNCT_1.isFunction x := fun x hx => (h x hx).1

theorem Trees_isConstitutedTrees : isConstitutedTrees (Trees : TarskiSet.{u}) :=
  fun x hx => (def1 x).mp hx

theorem FinTrees_isConstitutedFinTrees : isConstitutedFinTrees (FinTrees : TarskiSet.{u}) :=
  fun x hx => (def2 x).mp hx

-- ============================================================================
-- Section 2: DTree-set of D, Trees(D), FinTrees(D) (Def6–Def8, th21)
-- ============================================================================

/-- `TREES_3:def 6`: `E is DTree-set of D`. -/
def isDTreeSet (D E : TarskiSet.{u}) : Prop :=
  E ≠ ∅ ∧ ∀ x, x ∈ E → TREES_2.isDecoratedTreeOf D x

/-- Registration: every `DTree-set of D` is `constituted-DTrees`. -/
theorem isDTreeSet_isConstitutedDTrees {D E : TarskiSet.{u}} (h : isDTreeSet D E) :
    isConstitutedDTrees E := fun x hx => (h.2 x hx).1

/-- Registration: existence of a finite non-empty `DTree-set of D` (for `D ≠ ∅`). -/
theorem exists_finite_DTreeSet {D : TarskiSet.{u}} (hD : D ≠ ∅) :
    ∃ E : TarskiSet.{u}, FINSET_1.isFinite E ∧ isDTreeSet D E := by
  obtain ⟨d, hd⟩ := exists_mem_of_ne_empty hD
  have hdt : TREES_2.isDecoratedTreeOf D (FUNCOP_1.mapsTo (TARSKI.singleton ∅) d) :=
    ⟨⟨FUNCOP_1.mapsTo_isFunction _ _, by unfold TREES_2.isDecoratedTreeLike; rw [FUNCOP_1.mapsTo_dom _ _]; exact TREES_1.th23⟩,
     by rw [FUNCOP_1.th8 (ne_empty_of_mem ((TARSKI.def1 _ _).mpr rfl))]
        intro y hy; rw [(TARSKI.def1 d y).mp hy]; exact hd⟩
  exact ⟨TARSKI.singleton _, FINSET_1.singleton_isFinite _,
         ne_empty_of_mem ((TARSKI.def1 _ _).mpr rfl),
         fun x hx => (TARSKI.def1 _ x).mp hx ▸ hdt⟩

/-- Redefinition: `Funcs(T, D)` is a non-empty `DTree-set of D`. -/
theorem funcs_isDTreeSet {T D : TarskiSet.{u}} (hT : TREES_1.isTree T) (hD : D ≠ ∅) :
    isDTreeSet D (FUNCT_2.Funcs T D) := by
  obtain ⟨d, hd⟩ := exists_mem_of_ne_empty hD
  have hmem : FUNCOP_1.mapsTo T d ∈ FUNCT_2.Funcs T D := by
    refine (FUNCT_2.def2 T D _).mpr ⟨_, FUNCOP_1.mapsTo_isFunction T d, rfl, FUNCOP_1.mapsTo_dom T d, ?_⟩
    rw [FUNCOP_1.th8 (ne_empty_of_mem (TREES_1.th22 hT))]
    intro y hy; rw [(TARSKI.def1 d y).mp hy]; exact hd
  refine ⟨ne_empty_of_mem hmem, fun f hf => ?_⟩
  obtain ⟨g, hgf, rfl, hdom, hrng⟩ := (FUNCT_2.def2 T D f).mp hf
  exact ⟨⟨hgf, by unfold TREES_2.isDecoratedTreeLike; rw [hdom]; exact hT⟩, hrng⟩

/-- Registration: every `Function of T, D` (with `T` a Tree, `D ≠ ∅`) is a `DecoratedTree of D`. -/
theorem funcOf_tree_isDecoratedTree {T D f : TarskiSet.{u}}
    (hT : TREES_1.isTree T) (hD : D ≠ ∅) (hf : FUNCT_2.isFunctionOf f T D) :
    TREES_2.isDecoratedTreeOf D f :=
  ⟨⟨hf.1.1, by unfold TREES_2.isDecoratedTreeLike; rw [hf.2.1 hD]; exact hT⟩,
   by intro y hy
      obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp hy
      exact (ZFMISC_1.th87.mp (hf.1.2 (pair x (FUNCT_1.apply f x))
        ((FUNCT_1.th1 hf.1.1.2).mpr ⟨hx, rfl⟩))).2⟩

/-- `TREES_3:def 7`: `Trees(D)`, the set of all `D`-valued decorated trees. -/
noncomputable def TreesOf (D : TarskiSet.{u}) : TarskiSet.{u} :=
  sep (ZFMISC_1.bool (ZFMISC_1.product (FINSEQ_1.finSeqs ORDINAL1.omega) D))
    (TREES_2.isDecoratedTreeOf D)

theorem def7_iff {D T : TarskiSet.{u}} :
    T ∈ TreesOf D ↔ TREES_2.isDecoratedTreeOf D T := by
  rw [TreesOf, sep_iff]
  refine ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.def1 _ _).mpr fun z hz => ?_, h⟩⟩
  obtain ⟨a, b, rfl⟩ := h.1.1.1 z hz
  obtain ⟨ha, hba⟩ := (FUNCT_1.th1 h.1.1.2).mp hz
  have hb : b ∈ RELAT_1.rng T := (FUNCT_1.def3 h.1.1.2).mpr ⟨a, ha, hba⟩
  exact ZFMISC_1.th87.mpr ⟨h.1.2.1.1 a ha, h.2 b hb⟩

/-- `TREES_3:def 7` specification and `DTree-set` coherence. -/
theorem def7 {D T : TarskiSet.{u}} (hT : TREES_2.isDecoratedTreeOf D T) : T ∈ TreesOf D :=
  def7_iff.mpr hT

theorem TreesOf_isDTreeSet {D : TarskiSet.{u}} (hD : D ≠ ∅) : isDTreeSet D (TreesOf D) := by
  obtain ⟨E, _, hEne, hE⟩ := exists_finite_DTreeSet hD
  obtain ⟨T, hT⟩ := exists_mem_of_ne_empty hEne
  exact ⟨ne_empty_of_mem (def7 (hE T hT)), fun _ hx => def7_iff.mp hx⟩

/-- `TREES_3:def 8`: `FinTrees(D)`, the set of all finite-domain `D`-valued decorated trees. -/
noncomputable def FinTreesOf (D : TarskiSet.{u}) : TarskiSet.{u} :=
  sep (TreesOf D) (fun T => FINSET_1.isFinite (RELAT_1.dom T))

theorem def8_iff {D T : TarskiSet.{u}} :
    T ∈ FinTreesOf D ↔ TREES_2.isDecoratedTreeOf D T ∧ FINSET_1.isFinite (RELAT_1.dom T) := by
  rw [FinTreesOf, sep_iff, def7_iff]

/-- `TREES_3:def 8` specification. -/
theorem def8 {D T : TarskiSet.{u}} (hT : TREES_2.isDecoratedTreeOf D T) :
    FINSET_1.isFinite (RELAT_1.dom T) ↔ T ∈ FinTreesOf D :=
  ⟨fun hf => def8_iff.mpr ⟨hT, hf⟩, fun hm => (def8_iff.mp hm).2⟩

theorem FinTreesOf_isDTreeSet {D : TarskiSet.{u}} (hD : D ≠ ∅) : isDTreeSet D (FinTreesOf D) := by
  obtain ⟨d, hd⟩ := exists_mem_of_ne_empty hD
  have hdt : TREES_2.isDecoratedTreeOf D (FUNCOP_1.mapsTo (TARSKI.singleton ∅) d) :=
    ⟨⟨FUNCOP_1.mapsTo_isFunction _ _, by unfold TREES_2.isDecoratedTreeLike; rw [FUNCOP_1.mapsTo_dom _ _]; exact TREES_1.th23⟩,
     by rw [FUNCOP_1.th8 (ne_empty_of_mem ((TARSKI.def1 _ _).mpr rfl))]
        intro y hy; rw [(TARSKI.def1 d y).mp hy]; exact hd⟩
  have hfin : FINSET_1.isFinite (RELAT_1.dom (FUNCOP_1.mapsTo (TARSKI.singleton ∅) d)) := by
    rw [FUNCOP_1.mapsTo_dom _ _]; exact FINSET_1.singleton_isFinite ∅
  exact ⟨ne_empty_of_mem (def8_iff.mpr ⟨hdt, hfin⟩), fun _ hx => (def8_iff.mp hx).1⟩

/-- Addendum registration: for `t ∈ FinTrees(D)`, `dom t` is finite. -/
theorem elem_of_FinTreesOf_dom_finite {D t : TarskiSet.{u}} (ht : t ∈ FinTreesOf D) :
    FINSET_1.isFinite (RELAT_1.dom t) :=
  (def8_iff.mp ht).2

/-- `TREES_3:21`: `FinTrees(D) ⊆ Trees(D)`. -/
theorem th21 {D : TarskiSet.{u}} : FinTreesOf D ⊆ TreesOf D :=
  fun _ hx => ((sep_iff _ _ _).mp hx).1

-- ============================================================================
-- Section 3: Tree-yielding, FinTree-yielding, DTree-yielding (Def9–Def11, th22–th38)
-- ============================================================================

/-- `TREES_3:def 9`: `f is Tree-yielding`. -/
def isTreeYielding (f : TarskiSet.{u}) : Prop :=
  isConstitutedTrees (RELAT_1.rng f)

/-- `TREES_3:def 10`: `f is FinTree-yielding`. -/
def isFinTreeYielding (f : TarskiSet.{u}) : Prop :=
  isConstitutedFinTrees (RELAT_1.rng f)

/-- `TREES_3:def 11`: `f is DTree-yielding`. -/
def isDTreeYielding (f : TarskiSet.{u}) : Prop :=
  isConstitutedDTrees (RELAT_1.rng f)

/-- Registration: empty function is `Tree-yielding`, `FinTree-yielding`, `DTree-yielding`. -/
theorem empty_isYielding :
    isTreeYielding (∅ : TarskiSet.{u}) ∧
    isFinTreeYielding (∅ : TarskiSet.{u}) ∧
    isDTreeYielding (∅ : TarskiSet.{u}) := by
  have hr : RELAT_1.rng (∅ : TarskiSet.{u}) = ∅ := RELAT_1.th38.2
  exact ⟨by rw [isTreeYielding, hr]; exact empty_isConstituted.1,
         by rw [isFinTreeYielding, hr]; exact empty_isConstituted.2.1,
         by rw [isDTreeYielding, hr]; exact empty_isConstituted.2.2⟩

/-- `TREES_3:22`. -/
theorem th22 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isTreeYielding f ↔ ∀ x, x ∈ RELAT_1.dom f → TREES_1.isTree (FUNCT_1.apply f x) :=
  ⟨fun h x hx => h _ ((FUNCT_1.def3 hf.2).mpr ⟨x, hx, rfl⟩),
   fun h y hy => by obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy; exact h x hx⟩

/-- `TREES_3:23`. -/
theorem th23 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isFinTreeYielding f ↔
      ∀ x, x ∈ RELAT_1.dom f → FINSET_1.isFinite (FUNCT_1.apply f x) ∧ TREES_1.isTree (FUNCT_1.apply f x) :=
  ⟨fun h x hx => h _ ((FUNCT_1.def3 hf.2).mpr ⟨x, hx, rfl⟩),
   fun h y hy => by obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy; exact h x hx⟩

/-- `TREES_3:24`. -/
theorem th24 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isDTreeYielding f ↔ ∀ x, x ∈ RELAT_1.dom f → TREES_2.isDecoratedTree (FUNCT_1.apply f x) :=
  ⟨fun h x hx => h _ ((FUNCT_1.def3 hf.2).mpr ⟨x, hx, rfl⟩),
   fun h y hy => by obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy; exact h x hx⟩

/-- `TREES_3:25`. -/
theorem th25 {p q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) :
    (isTreeYielding p ∧ isTreeYielding q) ↔ isTreeYielding (FINSEQ_1.concat p q) := by
  rw [isTreeYielding, isTreeYielding, isTreeYielding, FINSEQ_1.th31 hp hq]; exact th3

/-- `TREES_3:26`. -/
theorem th26 {p q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) :
    (isFinTreeYielding p ∧ isFinTreeYielding q) ↔ isFinTreeYielding (FINSEQ_1.concat p q) := by
  rw [isFinTreeYielding, isFinTreeYielding, isFinTreeYielding, FINSEQ_1.th31 hp hq]; exact th6

/-- `TREES_3:27`. -/
theorem th27 {p q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) :
    (isDTreeYielding p ∧ isDTreeYielding q) ↔ isDTreeYielding (FINSEQ_1.concat p q) := by
  rw [isDTreeYielding, isDTreeYielding, isDTreeYielding, FINSEQ_1.th31 hp hq]; exact th9

/-- `TREES_3:28`. -/
theorem th28 {x : TarskiSet.{u}} : isTreeYielding (FINSEQ_1.singletonSeq x) ↔ TREES_1.isTree x := by
  rw [isTreeYielding, rng_singletonSeq x]; exact th12

/-- `TREES_3:29`. -/
theorem th29 {x : TarskiSet.{u}} :
    isFinTreeYielding (FINSEQ_1.singletonSeq x) ↔ FINSET_1.isFinite x ∧ TREES_1.isTree x := by
  rw [isFinTreeYielding, rng_singletonSeq x]; exact th13

/-- `TREES_3:30`. -/
theorem th30 {x : TarskiSet.{u}} :
    isDTreeYielding (FINSEQ_1.singletonSeq x) ↔ TREES_2.isDecoratedTree x := by
  rw [isDTreeYielding, rng_singletonSeq x]; exact th14

/-- `TREES_3:31`. -/
theorem th31 {x y : TarskiSet.{u}} :
    isTreeYielding (FINSEQ_1.pairSeq x y) ↔ TREES_1.isTree x ∧ TREES_1.isTree y := by
  rw [FINSEQ_1.pairSeq, ← th25 (FINSEQ_1.singletonSeq_isFinSequence x) (FINSEQ_1.singletonSeq_isFinSequence y),
      th28, th28]

/-- `TREES_3:32`. -/
theorem th32 {x y : TarskiSet.{u}} :
    isFinTreeYielding (FINSEQ_1.pairSeq x y) ↔
      (FINSET_1.isFinite x ∧ TREES_1.isTree x) ∧ (FINSET_1.isFinite y ∧ TREES_1.isTree y) := by
  rw [FINSEQ_1.pairSeq, ← th26 (FINSEQ_1.singletonSeq_isFinSequence x) (FINSEQ_1.singletonSeq_isFinSequence y),
      th29, th29]

/-- `TREES_3:33`. -/
theorem th33 {x y : TarskiSet.{u}} :
    isDTreeYielding (FINSEQ_1.pairSeq x y) ↔ TREES_2.isDecoratedTree x ∧ TREES_2.isDecoratedTree y := by
  rw [FINSEQ_1.pairSeq, ← th27 (FINSEQ_1.singletonSeq_isFinSequence x) (FINSEQ_1.singletonSeq_isFinSequence y),
      th30, th30]

private theorem seg_ne_empty_of_ne_zero {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (h0 : i ≠ ∅) :
    FINSEQ_1.Seg i ≠ ∅ := by
  have h1 : FUNCT_3.one ≤ᵉ i := by
    have := (nat_lt_iff_add_one_le zero_isNatural hi).mp ⟨NAT_1.nat_nonneg hi, Ne.symm h0⟩
    rwa [zero_add_n one_isNatural] at this
  exact ne_empty_of_mem ((FINSEQ_1.th1 one_isNatural).mpr ⟨le_refl_n one_isNatural, h1⟩)

/-- `TREES_3:34`. -/
theorem th34 {i x : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (h0 : i ≠ ∅) :
    isTreeYielding (FINSEQ_2.constSeq i x) ↔ TREES_1.isTree x := by
  rw [isTreeYielding, FINSEQ_2.constSeq, FUNCOP_1.th8 (seg_ne_empty_of_ne_zero hi h0)]; exact th12

/-- `TREES_3:35`. -/
theorem th35 {i x : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (h0 : i ≠ ∅) :
    isFinTreeYielding (FINSEQ_2.constSeq i x) ↔ FINSET_1.isFinite x ∧ TREES_1.isTree x := by
  rw [isFinTreeYielding, FINSEQ_2.constSeq, FUNCOP_1.th8 (seg_ne_empty_of_ne_zero hi h0)]; exact th13

/-- `TREES_3:36`. -/
theorem th36 {i x : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (h0 : i ≠ ∅) :
    isDTreeYielding (FINSEQ_2.constSeq i x) ↔ TREES_2.isDecoratedTree x := by
  rw [isDTreeYielding, FINSEQ_2.constSeq, FUNCOP_1.th8 (seg_ne_empty_of_ne_zero hi h0)]; exact th14

-- Registrations for *-yielding
theorem isFinTreeYielding_isTreeYielding {f : TarskiSet.{u}} (h : isFinTreeYielding f) :
    isTreeYielding f := isConstitutedFinTrees_isConstitutedTrees h

theorem finSeqOf_constitutedTrees_isTreeYielding {D p : TarskiSet.{u}}
    (hD : isConstitutedTrees D) (hp : FINSEQ_1.isFinSequenceOf D p) : isTreeYielding p :=
  th18 hD hp.2

theorem finSeqOf_constitutedFinTrees_isFinTreeYielding {D p : TarskiSet.{u}}
    (hD : isConstitutedFinTrees D) (hp : FINSEQ_1.isFinSequenceOf D p) : isFinTreeYielding p :=
  th19 hD hp.2

theorem finSeqOf_constitutedDTrees_isDTreeYielding {D p : TarskiSet.{u}}
    (hD : isConstitutedDTrees D) (hp : FINSEQ_1.isFinSequenceOf D p) : isDTreeYielding p :=
  th20 hD hp.2

theorem constSeq_isTreeYielding {n T : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hT : TREES_1.isTree T) :
    isTreeYielding (FINSEQ_2.constSeq n T) := by
  by_cases h0 : n = ∅
  · subst h0; rw [FINSEQ_2.th58]; exact empty_isYielding.1
  · exact (th34 hn h0).mpr hT

theorem constSeq_isFinTreeYielding {n T : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hTf : FINSET_1.isFinite T) (hT : TREES_1.isTree T) :
    isFinTreeYielding (FINSEQ_2.constSeq n T) := by
  by_cases h0 : n = ∅
  · subst h0; rw [FINSEQ_2.th58]; exact empty_isYielding.2.1
  · exact (th35 hn h0).mpr ⟨hTf, hT⟩

theorem constSeq_isDTreeYielding {n T : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hT : TREES_2.isDecoratedTree T) :
    isDTreeYielding (FINSEQ_2.constSeq n T) := by
  by_cases h0 : n = ∅
  · subst h0; rw [FINSEQ_2.th58]; exact empty_isYielding.2.2
  · exact (th36 hn h0).mpr hT

/-- `TREES_3:37`: for a `DTree-yielding` function `f`, `dom (doms f) = dom f` and `doms f` is `Tree-yielding`. -/
theorem th37 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hdt : isDTreeYielding f) :
    RELAT_1.dom (FUNCT_6.doms f) = RELAT_1.dom f ∧ isTreeYielding (FUNCT_6.doms f) := by
  have hdom_eq : RELAT_1.dom (FUNCT_6.doms f) = RELAT_1.dom f := by
    rw [(FUNCT_6.def2 f).1]
    refine TARSKI.extensionality fun x => ⟨fun hx => ((FUNCT_6.th19 hf x).mp hx).1, fun hx => ?_⟩
    exact (FUNCT_6.th19 hf x).mpr ⟨hx, ((th24 hf).mp hdt x hx).1⟩
  refine ⟨hdom_eq, (th22 (FUNCT_6.doms_isFunction f)).mpr fun x hx => ?_⟩
  rw [hdom_eq] at hx
  have hgx := (th24 hf).mp hdt x hx
  rw [(FUNCT_6.th22 hf hgx.1 hx rfl).2.1]
  exact hgx.2

/-- Registration: for `DTree-yielding` FinSequence `p`, `doms p` is a `Tree-yielding` FinSequence. -/
theorem doms_isFinSequence {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hdt : isDTreeYielding p) :
    FINSEQ_1.isFinSequence (FUNCT_6.doms p) ∧ isTreeYielding (FUNCT_6.doms p) := by
  have h37 := th37 hp.1 hdt
  exact ⟨⟨FUNCT_6.doms_isFunction p, FINSEQ_1.len p, FINSEQ_1.len_isNatural hp,
          by rw [h37.1, ← FINSEQ_1.def3 hp]⟩, h37.2⟩

/-- `TREES_3:38`: for `DTree-yielding` FinSequence `p`, `len (doms p) = len p`. -/
theorem th38 {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hdt : isDTreeYielding p) :
    FINSEQ_1.len (FUNCT_6.doms p) = FINSEQ_1.len p := by
  have hfs := (doms_isFinSequence hp hdt).1
  exact FINSEQ_1.len_eq_of_dom hfs (FINSEQ_1.len_isNatural hp)
    (by rw [(th37 hp.1 hdt).1, FINSEQ_1.def3 hp])

-- ============================================================================
-- Section 4: Product-decorated trees & T-Substitution (Def12–Def14, th39–th42)
-- ============================================================================

/-- `TREES_3` mode `DecoratedTree of D, E`. -/
def isDecoratedTree2 (D E T : TarskiSet.{u}) : Prop :=
  TREES_2.isDecoratedTreeOf (ZFMISC_1.product D E) T

/-- `TREES_3` mode `DTree-set of D, E`. -/
def isDTreeSet2 (D E X : TarskiSet.{u}) : Prop :=
  isDTreeSet (ZFMISC_1.product D E) X

/-- Registration: `<:T1, T2:>` is a `DecoratedTree`. -/
theorem complex_isDecoratedTree {T1 T2 : TarskiSet.{u}}
    (h1 : TREES_2.isDecoratedTree T1) (h2 : TREES_2.isDecoratedTree T2) :
    TREES_2.isDecoratedTree (FUNCT_3.complex T1 T2) := by
  refine ⟨FUNCT_3.complex_isFunction T1 T2, ?_⟩
  unfold TREES_2.isDecoratedTreeLike
  rw [FUNCT_3.complex_dom T1 T2]
  exact TREES_1.th24_inter h1.2 h2.2
where
  TREES_1.th24_inter {A B : TarskiSet.{u}} (hA : TREES_1.isTree A) (hB : TREES_1.isTree B) :
      TREES_1.isTree (A ∩ B) := by
    refine ⟨⟨fun x hx => hA.1.1 x ((XBOOLE_0.def4 A B x).mp hx).1,
             fun p hp hpAB q hq => (XBOOLE_0.def4 A B q).mpr
               ⟨hA.1.2.1 p hp ((XBOOLE_0.def4 A B p).mp hpAB).1 q hq,
                hB.1.2.1 p hp ((XBOOLE_0.def4 A B p).mp hpAB).2 q hq⟩,
             fun p k n hp hk hn hcat hkn => (XBOOLE_0.def4 A B _).mpr
               ⟨hA.1.2.2 p k n hp hk hn ((XBOOLE_0.def4 A B _).mp hcat).1 hkn,
                hB.1.2.2 p k n hp hk hn ((XBOOLE_0.def4 A B _).mp hcat).2 hkn⟩⟩,
            ne_empty_of_mem ((XBOOLE_0.def4 A B ∅).mpr ⟨TREES_1.th22 hA, TREES_1.th22 hB⟩)⟩

/-- Registration: `<:T1, T2:>` is `[:D1, D2:]`-valued. -/
theorem complex_isDecoratedTree2 {D1 D2 T1 T2 : TarskiSet.{u}}
    (h1 : TREES_2.isDecoratedTreeOf D1 T1) (h2 : TREES_2.isDecoratedTreeOf D2 T2) :
    isDecoratedTree2 D1 D2 (FUNCT_3.complex T1 T2) := by
  refine ⟨complex_isDecoratedTree h1.1 h2.1, ?_⟩
  exact XBOOLE_1.th1 (FUNCT_3.th51 h1.1.1 h2.1.1) (ZFMISC_1.th96 h1.2 h2.2)

/-- Registration: `f * T` is a `DecoratedTree of E` for `T : DecoratedTree of D` and `f : D → E`. -/
theorem comp_isDecoratedTreeOf {D E T f : TarskiSet.{u}}
    (hE : E ≠ ∅) (hT : TREES_2.isDecoratedTreeOf D T) (hf : FUNCT_2.isFunctionOf f D E) :
    TREES_2.isDecoratedTreeOf E (RELAT_1.comp T f) := by
  have hfn : FUNCT_1.isFunction (RELAT_1.comp T f) := FUNCT_1.comp_isFunction hT.1.1 hf.1.1
  have hdom : RELAT_1.dom (RELAT_1.comp T f) = RELAT_1.dom T := by
    refine TARSKI.extensionality fun x => ⟨fun hx => ((FUNCT_1.th11 hT.1.1.2).mp hx).1, fun hx => ?_⟩
    refine (FUNCT_1.th11 hT.1.1.2).mpr ⟨hx, ?_⟩
    rw [hf.2.1 hE]
    exact hT.2 _ ((FUNCT_1.def3 hT.1.1.2).mpr ⟨x, hx, rfl⟩)
  refine ⟨⟨hfn, by unfold TREES_2.isDecoratedTreeLike; rw [hdom]; exact hT.1.2⟩, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hfn.2).mp hy
  have hxT : x ∈ RELAT_1.dom T := hdom ▸ hx
  rw [FUNCT_1.th13 hT.1.1.2 hf.1.1.2 hxT]
  have hTx : FUNCT_1.apply T x ∈ RELAT_1.dom f := by
    rw [hf.2.1 hE]; exact hT.2 _ ((FUNCT_1.def3 hT.1.1.2).mpr ⟨x, hxT, rfl⟩)
  exact (ZFMISC_1.th87.mp (hf.1.2 (pair (FUNCT_1.apply T x) (FUNCT_1.apply f (FUNCT_1.apply T x)))
    ((FUNCT_1.th1 hf.1.1.2).mpr ⟨hTx, rfl⟩))).2

/-- Redefinitions: `pr1(D1, D2)` and `pr2(D1, D2)` are functions of `[:D1, D2:]` to `D1` / `D2`. -/
theorem pr1_isFunctionOf (D1 D2 : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (FUNCT_3.pr1 D1 D2) (ZFMISC_1.product D1 D2) D1 :=
  FUNCT_3.pr1_isFunctionOf D1 D2

theorem pr2_isFunctionOf (D1 D2 : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (FUNCT_3.pr2 D1 D2) (ZFMISC_1.product D1 D2) D2 :=
  FUNCT_3.pr2_isFunctionOf D1 D2

/-- `TREES_3:def 12`: `T`1 = pr1(D1, D2) * T`. -/
noncomputable def proj1Tree (D1 D2 T : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.comp T (FUNCT_3.pr1 D1 D2)

/-- `TREES_3:def 13`: `T`2 = pr2(D1, D2) * T`. -/
noncomputable def proj2Tree (D1 D2 T : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.comp T (FUNCT_3.pr2 D1 D2)

theorem proj1Tree_isDecoratedTreeOf {D1 D2 T : TarskiSet.{u}}
    (hD1 : D1 ≠ ∅) (hT : isDecoratedTree2 D1 D2 T) :
    TREES_2.isDecoratedTreeOf D1 (proj1Tree D1 D2 T) :=
  comp_isDecoratedTreeOf hD1 hT (pr1_isFunctionOf D1 D2)

theorem proj2Tree_isDecoratedTreeOf {D1 D2 T : TarskiSet.{u}}
    (hD2 : D2 ≠ ∅) (hT : isDecoratedTree2 D1 D2 T) :
    TREES_2.isDecoratedTreeOf D2 (proj2Tree D1 D2 T) :=
  comp_isDecoratedTreeOf hD2 hT (pr2_isFunctionOf D1 D2)

/-- `TREES_3:39`: `(T.t)`1 = T`1.t ∧ T`2.t = (T.t)`2`. -/
theorem th39 {D1 D2 T t : TarskiSet.{u}}
    (hT : isDecoratedTree2 D1 D2 T) (ht : t ∈ RELAT_1.dom T) :
    XTUPLE_0.fst (FUNCT_1.apply T t) = FUNCT_1.apply (proj1Tree D1 D2 T) t ∧
    FUNCT_1.apply (proj2Tree D1 D2 T) t = XTUPLE_0.snd (FUNCT_1.apply T t) := by
  have hmem : FUNCT_1.apply T t ∈ ZFMISC_1.product D1 D2 :=
    hT.2 _ ((FUNCT_1.def3 hT.1.1.2).mpr ⟨t, ht, rfl⟩)
  obtain ⟨a, b, ha, hb, heq⟩ := (ZFMISC_1.def2 D1 D2 _).mp hmem
  rw [proj1Tree, proj2Tree, FUNCT_1.th13 hT.1.1.2 (FUNCT_3.pr1_isFunction D1 D2).2 ht,
      FUNCT_1.th13 hT.1.1.2 (FUNCT_3.pr2_isFunction D1 D2).2 ht, heq,
      XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨(FUNCT_3.def4 ha hb).symm, FUNCT_3.def5 ha hb⟩

/-- `TREES_3:40`: `<:T`1, T`2:> = T`. -/
theorem th40 {D1 D2 T : TarskiSet.{u}} (hD1 : D1 ≠ ∅) (hD2 : D2 ≠ ∅)
    (hT : isDecoratedTree2 D1 D2 T) :
    FUNCT_3.complex (proj1Tree D1 D2 T) (proj2Tree D1 D2 T) = T := by
  have h1 := proj1Tree_isDecoratedTreeOf hD1 hT
  have h2 := proj2Tree_isDecoratedTreeOf hD2 hT
  have hd1 : RELAT_1.dom (proj1Tree D1 D2 T) = RELAT_1.dom T := by
    refine TARSKI.extensionality fun x => ⟨fun hx => ((FUNCT_1.th11 hT.1.1.2).mp hx).1,
      fun hx => (FUNCT_1.th11 hT.1.1.2).mpr
        ⟨hx, by rw [FUNCT_3.pr1_dom]; exact hT.2 _ ((FUNCT_1.def3 hT.1.1.2).mpr ⟨x, hx, rfl⟩)⟩⟩
  have hd2 : RELAT_1.dom (proj2Tree D1 D2 T) = RELAT_1.dom T := by
    refine TARSKI.extensionality fun x => ⟨fun hx => ((FUNCT_1.th11 hT.1.1.2).mp hx).1,
      fun hx => (FUNCT_1.th11 hT.1.1.2).mpr
        ⟨hx, by rw [FUNCT_3.pr2_dom]; exact hT.2 _ ((FUNCT_1.def3 hT.1.1.2).mpr ⟨x, hx, rfl⟩)⟩⟩
  have hdom : RELAT_1.dom (FUNCT_3.complex (proj1Tree D1 D2 T) (proj2Tree D1 D2 T)) = RELAT_1.dom T := by
    rw [FUNCT_3.complex_dom, hd1, hd2, inter_self_set]
  refine FUNCT_1.th2 (FUNCT_3.complex_isFunction _ _) hT.1.1 hdom fun x hx => ?_
  have hxT : x ∈ RELAT_1.dom T := hdom ▸ hx
  rw [FUNCT_3.def7 hx]
  have h39 := th39 hT hxT
  rw [← h39.1, h39.2]
  obtain ⟨a, b, _, _, heq⟩ := (ZFMISC_1.def2 D1 D2 _).mp (hT.2 _ ((FUNCT_1.def3 hT.1.1.2).mpr ⟨x, hxT, rfl⟩))
  rw [heq, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- Registration: for a finite tree `T`, `Leaves T` is finite and non-empty. -/
theorem Leaves_finite_nonempty {T : TarskiSet.{u}} (hT : TREES_1.isTree T) (hTf : FINSET_1.isFinite T) :
    FINSET_1.isFinite (TREES_1.Leaves T) ∧ TREES_1.Leaves T ≠ ∅ := by
  have hsub : TREES_1.Leaves T ⊆ T := fun p hp => ((TREES_1.def5 T p).mp hp).1
  refine ⟨FINSET_1.th1 hsub hTf, ?_⟩
  obtain ⟨_, ⟨p, hpT, hplen⟩, hmax⟩ := TREES_1.def12_spec hT hTf
  refine ne_empty_of_mem ((TREES_1.def5 T p).mpr ⟨hpT, fun ⟨q, hqT, hpp⟩ => ?_⟩)
  have hpfs := (tree_elem_isFinSeqOf hT hpT).1
  have hqfs := (tree_elem_isFinSeqOf hT hqT).1
  obtain ⟨r, hrfs, hqpr⟩ := (TREES_1.th1 hpfs hqfs).mp ((XBOOLE_0.def8 p q).mp hpp).1
  have hrne : r ≠ ∅ := fun h0 => ((XBOOLE_0.def8 p q).mp hpp).2 (by rw [hqpr, h0, concat_empty_r hpfs])
  have hrpos : (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len r :=
    ⟨NAT_1.nat_nonneg (FINSEQ_1.len_isNatural hrfs), fun h0 => hrne (eq_empty_of_len_zero hrfs h0.symm)⟩
  have hlt : FINSEQ_1.len p <ᵉ FINSEQ_1.len q := by
    rw [hqpr, FINSEQ_1.th22 hpfs hrfs]
    exact XREAL_1.th29 (nat_isReal (FINSEQ_1.len_isNatural hrfs)) (nat_isReal (FINSEQ_1.len_isNatural hpfs)) hrpos
  have hle : FINSEQ_1.len q ≤ᵉ FINSEQ_1.len p := hplen ▸ hmax q hqT
  exact hlt.2 (le_antisymm_n (FINSEQ_1.len_isNatural hpfs) (FINSEQ_1.len_isNatural hqfs) hlt.1 hle)

/-- Redefinition: `Element of S` is an `Element of T` for `S ⊆ T`. -/
theorem elem_of_subset_tree {T S x : TarskiSet.{u}} (hST : S ⊆ T) (hx : x ∈ S) : x ∈ T := hST x hx

/-- Redefinition: `Leaf of T` is an `Element of Leaves T`. -/
theorem leaf_mem_Leaves {T l : TarskiSet.{u}} (hl : TREES_1.isLeaf T l) : l ∈ TREES_1.Leaves T := hl

/-- `TREES_3:def 14`: `S is T-Substitution of T`. -/
def isTSubstitution (T S : TarskiSet.{u}) : Prop :=
  TREES_1.isTree S ∧
  ∀ t, t ∈ S → t ∈ T ∨ ∃ l, l ∈ TREES_1.Leaves T ∧ XBOOLE_0.ssubset l t

/-- Redefinition: `T with-replacement (t, S)` is a `T-Substitution of T` for a leaf `t` of `T`. -/
theorem withReplacement_isTSubstitution {T t S : TarskiSet.{u}}
    (hT : TREES_1.isTree T) (ht : t ∈ TREES_1.Leaves T) (hS : TREES_1.isTree S) :
    isTSubstitution T (TREES_1.withReplacement T t S) := by
  have htT : t ∈ T := ((TREES_1.def5 T t).mp ht).1
  refine ⟨TREES_2.withReplacement_isTree hT htT hS, fun p hp => ?_⟩
  rcases (TREES_1.def9 hT htT hS).mp hp with ⟨hpT, _⟩ | ⟨r, hrS, rfl⟩
  · exact Or.inl hpT
  · by_cases hr0 : r = ∅
    · subst hr0; rw [concat_empty_r (tree_elem_isFinSeqOf hT htT).1]; exact Or.inl htT
    · refine Or.inr ⟨t, ht, ?_⟩
      exact TREES_1.th10 (tree_elem_isFinSeqOf hT htT).1 (tree_elem_isFinSeqOf hS hrS).1 (Or.inr hr0)

/-- Registration: every finite tree `T` has a finite `T-Substitution` (namely `T` itself). -/
theorem exists_finite_TSubstitution {T : TarskiSet.{u}} (hT : TREES_1.isTree T) (hTf : FINSET_1.isFinite T) :
    ∃ S : TarskiSet.{u}, FINSET_1.isFinite S ∧ isTSubstitution T S :=
  ⟨T, hTf, hT, fun _ ht => Or.inl ht⟩

/-- `TREES_3` mode `T-Substitution of n`. -/
def isTSubstitutionN (n S : TarskiSet.{u}) : Prop :=
  isTSubstitution (TREES_1.elementaryTree n) S

/-- `TREES_3:41`: every Tree is a `T-Substitution of 0`. -/
theorem th41 {T : TarskiSet.{u}} (hT : TREES_1.isTree T) : isTSubstitutionN (∅ : TarskiSet.{u}) T := by
  refine ⟨hT, fun t ht => ?_⟩
  by_cases ht0 : t = ∅
  · subst ht0; exact Or.inl (TREES_1.th22 (TREES_1.elementaryTree_isTree zero_isNatural))
  · refine Or.inr ⟨∅, ?_, (XBOOLE_0.def8 ∅ t).mpr ⟨XBOOLE_1.th2, Ne.symm ht0⟩⟩
    rw [TREES_1.th29]
    refine (TREES_1.def5 _ ∅).mpr ⟨(TARSKI.def1 ∅ ∅).mpr rfl, fun ⟨q, hq, hpp⟩ => ?_⟩
    have hq0 : q = ∅ := (TARSKI.def1 ∅ q).mp hq
    exact ((XBOOLE_0.def8 ∅ q).mp hpp).2 hq0.symm

/-- `TREES_3:42`. -/
theorem th42 {T1 T2 : TarskiSet.{u}} (hT1 : TREES_1.isTree T1) (hT2 : TREES_1.isTree T2)
    (hlev : TREES_2.level T1 FUNCT_3.one ⊆ TREES_2.level T2 FUNCT_3.one)
    (hsub : ∀ n, ORDINAL1.isNatural n → FINSEQ_1.singletonSeq n ∈ T1 →
      TREES_1.subtree T1 (FINSEQ_1.singletonSeq n) = TREES_1.subtree T2 (FINSEQ_1.singletonSeq n)) :
    T1 ⊆ T2 := by
  intro x hx
  by_cases hx0 : x = ∅
  · subst hx0; exact TREES_1.th22 hT2
  · obtain ⟨n, q, hn, hqOf, rfl⟩ := non_empty_finseq_head (tree_elem_isFinSeqOf hT1 hx) hx0
    have hsn_in1 : FINSEQ_1.singletonSeq n ∈ T1 :=
      TREES_1.th20 hT1 (FINSEQ_1.singletonSeq_isFinSequence n) hx
        ((TREES_1.th1 (FINSEQ_1.singletonSeq_isFinSequence n)
          (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence n) hqOf.1)).mpr ⟨q, hqOf.1, rfl⟩)
    have hsn_lev1 : FINSEQ_1.singletonSeq n ∈ TREES_2.level T1 FUNCT_3.one :=
      (TREES_2.mem_level T1 FUNCT_3.one _).mpr ⟨hsn_in1, FINSEQ_1.len_singletonSeq n⟩
    have hsn_in2 : FINSEQ_1.singletonSeq n ∈ T2 :=
      ((TREES_2.mem_level T2 FUNCT_3.one _).mp (hlev _ hsn_lev1)).1
    have hq_in1 : q ∈ TREES_1.subtree T1 (FINSEQ_1.singletonSeq n) :=
      (TREES_1.def6 hqOf).mpr hx
    rw [hsub n hn hsn_in1] at hq_in1
    exact (TREES_1.def6 hqOf).mp hq_in1

-- ============================================================================
-- Section 5: Joining of trees (Def15–Def17, th43–th81, roots)
-- ============================================================================

/-- `TREES_3:43`: if `p ∈ Leaves T`, then `T ⊆ T with-replacement (p, T')`. -/
theorem th43 {T T' p : TarskiSet.{u}} (hT : TREES_1.isTree T) (hT' : TREES_1.isTree T')
    (hp : p ∈ TREES_1.Leaves T) : T ⊆ TREES_1.withReplacement T p T' := by
  have hpT := ((TREES_1.def5 T p).mp hp).1
  intro q hq
  refine (TREES_1.def9 hT hpT hT').mpr (Or.inl ⟨hq, fun hpp => ?_⟩)
  exact ((TREES_1.def5 T p).mp hp).2 ⟨q, hq, hpp⟩

/-- `TREES_3:44`: `(T with-replacement (p, T')).p = T'.{}`. -/
theorem th44 {T T' p : TarskiSet.{u}} (hT : TREES_2.isDecoratedTree T) (hT' : TREES_2.isDecoratedTree T')
    (hp : p ∈ RELAT_1.dom T) :
    FUNCT_1.apply (TREES_2.withReplacement T p T') p = FUNCT_1.apply T' ∅ := by
  have hd11 := TREES_2.def11 hT hT' hp
  have hp_in : p ∈ TREES_1.withReplacement (RELAT_1.dom T) p (RELAT_1.dom T') :=
    (TREES_1.def9 hT.2 hp hT'.2).mpr (Or.inr ⟨∅, TREES_1.th22 hT'.2,
      (concat_empty_r (tree_elem_isFinSeqOf hT.2 hp).1).symm⟩)
  rcases hd11.2.2 p hp_in with ⟨hnpre, _⟩ | ⟨r, hr, hpr, happ⟩
  · exact (hnpre ((fun _ h => h))).elim
  · have hr0 : r = ∅ := by
      have hpfs := (tree_elem_isFinSeqOf hT.2 hp).1
      have hrfs := (tree_elem_isFinSeqOf hT'.2 hr).1
      have hcat : FINSEQ_1.concat p (∅ : TarskiSet.{u}) = FINSEQ_1.concat p r := by
        rw [concat_empty_r hpfs]; exact hpr
      exact (concat_cancel_left hpfs FINSEQ_1.empty_isFinSequence hrfs hcat).symm
    subst hr0; exact happ

/-- `TREES_3:45`: if `¬ p ⊆ q`, then `(T with-replacement (p, T')).q = T.q`. -/
theorem th45 {T T' p q : TarskiSet.{u}} (hT : TREES_2.isDecoratedTree T) (hT' : TREES_2.isDecoratedTree T')
    (hp : p ∈ RELAT_1.dom T) (hq : q ∈ RELAT_1.dom T) (hnpre : ¬ p ⊆ q) :
    FUNCT_1.apply (TREES_2.withReplacement T p T') q = FUNCT_1.apply T q := by
  have hd11 := TREES_2.def11 hT hT' hp
  have hq_in : q ∈ TREES_1.withReplacement (RELAT_1.dom T) p (RELAT_1.dom T') :=
    (TREES_1.def9 hT.2 hp hT'.2).mpr (Or.inl ⟨hq, fun hpp => hnpre ((XBOOLE_0.def8 p q).mp hpp).1⟩)
  rcases hd11.2.2 q hq_in with ⟨_, happ⟩ | ⟨r, hr, rfl, _⟩
  · exact happ
  · exfalso
    have hpfs := (tree_elem_isFinSeqOf hT.2 hp).1
    have hrfs := (tree_elem_isFinSeqOf hT'.2 hr).1
    exact hnpre ((TREES_1.th1 hpfs (FINSEQ_1.concat_isFinSequence hpfs hrfs)).mpr ⟨r, hrfs, rfl⟩)

/-- `TREES_3:46`: `(T with-replacement (p, T')).(p ^ q) = T'.q`. -/
theorem th46 {T T' p q : TarskiSet.{u}} (hT : TREES_2.isDecoratedTree T) (hT' : TREES_2.isDecoratedTree T')
    (hp : p ∈ RELAT_1.dom T) (hq : q ∈ RELAT_1.dom T') :
    FUNCT_1.apply (TREES_2.withReplacement T p T') (FINSEQ_1.concat p q) = FUNCT_1.apply T' q := by
  have hd11 := TREES_2.def11 hT hT' hp
  have hpq_in : FINSEQ_1.concat p q ∈ TREES_1.withReplacement (RELAT_1.dom T) p (RELAT_1.dom T') :=
    (TREES_1.def9 hT.2 hp hT'.2).mpr (Or.inr ⟨q, hq, rfl⟩)
  rcases hd11.2.2 _ hpq_in with ⟨hnpre, _⟩ | ⟨r, hr, hpr, happ⟩
  · exfalso
    have hpfs := (tree_elem_isFinSeqOf hT.2 hp).1
    have hqfs := (tree_elem_isFinSeqOf hT'.2 hq).1
    exact hnpre ((TREES_1.th1 hpfs (FINSEQ_1.concat_isFinSequence hpfs hqfs)).mpr ⟨q, hqfs, rfl⟩)
  · have hrq : q = r :=
      concat_cancel_left (tree_elem_isFinSeqOf hT.2 hp).1 (tree_elem_isFinSeqOf hT'.2 hq).1
        (tree_elem_isFinSeqOf hT'.2 hr).1 hpr
    rw [happ, hrq]

/-- Registration: `T1 ∪ T2` is a Tree. -/
theorem union_isTree {T1 T2 : TarskiSet.{u}} (h1 : TREES_1.isTree T1) (h2 : TREES_1.isTree T2) :
    TREES_1.isTree (T1 ∪ T2) := TREES_1.th24 h1 h2

/-- `TREES_3:47`: subtrees of `T1 ∪ T2`. -/
theorem th47 {T1 T2 p : TarskiSet.{u}} (h1 : TREES_1.isTree T1) (h2 : TREES_1.isTree T2)
    (hp : p ∈ T1 ∪ T2) :
    (p ∈ T1 ∧ p ∈ T2 → TREES_1.subtree (T1 ∪ T2) p = TREES_1.subtree T1 p ∪ TREES_1.subtree T2 p) ∧
    (p ∉ T1 → TREES_1.subtree (T1 ∪ T2) p = TREES_1.subtree T2 p) ∧
    (p ∉ T2 → TREES_1.subtree (T1 ∪ T2) p = TREES_1.subtree T1 p) := by
  have hpfs : FINSEQ_1.isFinSequence p := (tree_elem_isFinSeqOf (TREES_1.th24 h1 h2) hp).1
  refine ⟨fun ⟨hp1, hp2⟩ => TARSKI.extensionality fun q => ?_,
          fun hnp1 => TARSKI.extensionality fun q => ?_,
          fun hnp2 => TARSKI.extensionality fun q => ?_⟩
  · constructor
    · intro hq
      have hqOf := tree_elem_isFinSeqOf (TREES_1.subtree_isTree (TREES_1.th24 h1 h2) hp) hq
      have hcat := (TREES_1.def6 hqOf).mp hq
      rcases (XBOOLE_0.def3 T1 T2 _).mp hcat with hq1 | hq2
      · exact (XBOOLE_0.def3 _ _ q).mpr (Or.inl ((TREES_1.def6 hqOf).mpr hq1))
      · exact (XBOOLE_0.def3 _ _ q).mpr (Or.inr ((TREES_1.def6 hqOf).mpr hq2))
    · intro hq
      rcases (XBOOLE_0.def3 _ _ q).mp hq with hq1 | hq2
      · have hqOf := tree_elem_isFinSeqOf (TREES_1.subtree_isTree h1 hp1) hq1
        exact (TREES_1.def6 hqOf).mpr ((XBOOLE_0.def3 T1 T2 _).mpr (Or.inl ((TREES_1.def6 hqOf).mp hq1)))
      · have hqOf := tree_elem_isFinSeqOf (TREES_1.subtree_isTree h2 hp2) hq2
        exact (TREES_1.def6 hqOf).mpr ((XBOOLE_0.def3 T1 T2 _).mpr (Or.inr ((TREES_1.def6 hqOf).mp hq2)))
  · have hp2 : p ∈ T2 := ((XBOOLE_0.def3 T1 T2 p).mp hp).resolve_left hnp1
    constructor
    · intro hq
      have hqOf := tree_elem_isFinSeqOf (TREES_1.subtree_isTree (TREES_1.th24 h1 h2) hp) hq
      have hcat := (TREES_1.def6 hqOf).mp hq
      rcases (XBOOLE_0.def3 T1 T2 _).mp hcat with hq1 | hq2
      · exfalso
        exact hnp1 (TREES_1.th20 h1 hpfs hq1
          ((TREES_1.th1 hpfs (FINSEQ_1.concat_isFinSequence hpfs hqOf.1)).mpr ⟨q, hqOf.1, rfl⟩))
      · exact (TREES_1.def6 hqOf).mpr hq2
    · intro hq
      have hqOf := tree_elem_isFinSeqOf (TREES_1.subtree_isTree h2 hp2) hq
      exact (TREES_1.def6 hqOf).mpr ((XBOOLE_0.def3 T1 T2 _).mpr (Or.inr ((TREES_1.def6 hqOf).mp hq)))
  · have hp1 : p ∈ T1 := ((XBOOLE_0.def3 T1 T2 p).mp hp).resolve_right hnp2
    constructor
    · intro hq
      have hqOf := tree_elem_isFinSeqOf (TREES_1.subtree_isTree (TREES_1.th24 h1 h2) hp) hq
      have hcat := (TREES_1.def6 hqOf).mp hq
      rcases (XBOOLE_0.def3 T1 T2 _).mp hcat with hq1 | hq2
      · exact (TREES_1.def6 hqOf).mpr hq1
      · exfalso
        exact hnp2 (TREES_1.th20 h2 hpfs hq2
          ((TREES_1.th1 hpfs (FINSEQ_1.concat_isFinSequence hpfs hqOf.1)).mpr ⟨q, hqOf.1, rfl⟩))
    · intro hq
      have hqOf := tree_elem_isFinSeqOf (TREES_1.subtree_isTree h1 hp1) hq
      exact (TREES_1.def6 hqOf).mpr ((XBOOLE_0.def3 T1 T2 _).mpr (Or.inl ((TREES_1.def6 hqOf).mp hq)))

/-- `TREES_3:def 15`: `tree p`, joining a Tree-yielding FinSequence `p` under a new root. -/
noncomputable def treeSeq (p : TarskiSet.{u}) : TarskiSet.{u} :=
  sep (FINSEQ_1.finSeqs ORDINAL1.omega) (fun x =>
    x = ∅ ∨ ∃ n q, ORDINAL1.isNatural n ∧ n <ᵉ FINSEQ_1.len p ∧
      q ∈ FUNCT_1.apply p (n +ᶜ FUNCT_3.one) ∧ x = FINSEQ_1.concat (FINSEQ_1.singletonSeq n) q)

/-- `TREES_3:def 15` specification. -/
theorem def15 {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (ht : isTreeYielding p) (x : TarskiSet.{u}) :
    x ∈ treeSeq p ↔
      x = ∅ ∨ ∃ n q, ORDINAL1.isNatural n ∧ n <ᵉ FINSEQ_1.len p ∧
        q ∈ FUNCT_1.apply p (n +ᶜ FUNCT_3.one) ∧ x = FINSEQ_1.concat (FINSEQ_1.singletonSeq n) q := by
  rw [treeSeq, sep_iff]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with rfl | ⟨n, q, hn, hlt, hq, rfl⟩
  · exact (FINSEQ_1.def11 ORDINAL1.omega ∅).mpr ⟨FINSEQ_1.empty_isFinSequence, by rw [RELAT_1.th38.2]; exact XBOOLE_1.th2⟩
  · have hT : TREES_1.isTree (FUNCT_1.apply p (n +ᶜ FUNCT_3.one)) := ht _ (lm3 hp hn hlt).2
    exact (FINSEQ_1.def11 ORDINAL1.omega _).mpr
      (concat_isFinSeqOf_nat (singleton_nat_isFinSeqOf hn) (tree_elem_isFinSeqOf hT hq))

/-- Coherence of `TREES_3:def 15`: `treeSeq p` is a Tree. -/
theorem treeSeq_isTree {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (ht : isTreeYielding p) :
    TREES_1.isTree (treeSeq p) := by
  have hsub : treeSeq p ⊆ FINSEQ_1.finSeqs ORDINAL1.omega :=
    fun _ hx => ((sep_iff _ _ _).mp hx).1
  refine ⟨⟨hsub, fun x hxOf hx y hy => ?_, fun x k n hxOf hk hn hcat hkn => ?_⟩,
          ne_empty_of_mem ((def15 hp ht ∅).mpr (Or.inl rfl))⟩
  · -- Prefix closure
    obtain ⟨y', hyfs, rfl, hssub⟩ := (TREES_1.def2 x y).mp hy
    have hyx : y ⊆ x := ((XBOOLE_0.def8 y x).mp hssub).1
    by_cases hy0 : y = ∅
    · subst hy0; exact (def15 hp ht ∅).mpr (Or.inl rfl)
    · rcases (def15 hp ht x).mp hx with rfl | ⟨n, q, hn, hlt, hq, rfl⟩
      · exfalso
        exact hy0 (XBOOLE_1.th3 hyx)
      · have hT : TREES_1.isTree (FUNCT_1.apply p (n +ᶜ FUNCT_3.one)) := ht _ (lm3 hp hn hlt).2
        have hqOf := tree_elem_isFinSeqOf hT hq
        have hyOf : FINSEQ_1.isFinSequenceOf ORDINAL1.omega y := by
          refine ⟨hyfs, fun z hz => ?_⟩
          have hz_rng : z ∈ RELAT_1.rng (FINSEQ_1.concat (FINSEQ_1.singletonSeq n) q) :=
            (RELAT_1.th11 hyx).2 z hz
          exact (concat_isFinSeqOf_nat (singleton_nat_isFinSeqOf hn) hqOf).2 z hz_rng
        obtain ⟨m, r, hm, hrOf, rfl⟩ := non_empty_finseq_head hyOf hy0
        obtain ⟨s, hs, hcat_eq⟩ := (TREES_1.th1 (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence m) hrOf.1)
          (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence n) hqOf.1)).mp hyx
        rw [FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence m) hrOf.1 hs] at hcat_eq
        obtain ⟨hnm, hqrs⟩ := singleton_concat_inj hqOf.1 (FINSEQ_1.concat_isFinSequence hrOf.1 hs) hcat_eq
        subst hnm
        have hrq : r ⊆ q := (TREES_1.th1 hrOf.1 hqOf.1).mpr ⟨s, hs, hqrs⟩
        have hr_in : r ∈ FUNCT_1.apply p (n +ᶜ FUNCT_3.one) := TREES_1.th20 hT hrOf.1 hq hrq
        exact (def15 hp ht _).mpr (Or.inr ⟨n, r, hn, hlt, hr_in, rfl⟩)
  · -- Left-sibling closure
    by_cases hx0 : x = ∅
    · subst hx0
      rw [concat_empty_l (FINSEQ_1.singletonSeq_isFinSequence k)] at hcat
      rw [concat_empty_l (FINSEQ_1.singletonSeq_isFinSequence n)]
      rcases (def15 hp ht _).mp hcat with h0 | ⟨m, q, hm, hlt, hq, heq⟩
      · exact (singleton_concat_ne_empty FINSEQ_1.empty_isFinSequence (by rwa [concat_empty_r (FINSEQ_1.singletonSeq_isFinSequence k)])).elim
      · have heq' : FINSEQ_1.concat (FINSEQ_1.singletonSeq k) ∅ = FINSEQ_1.concat (FINSEQ_1.singletonSeq m) q := by
          rw [concat_empty_r (FINSEQ_1.singletonSeq_isFinSequence k)]; exact heq
        obtain ⟨hkm, hq0⟩ := singleton_concat_inj FINSEQ_1.empty_isFinSequence
          (tree_elem_isFinSeqOf (ht _ (lm3 hp hm hlt).2) hq).1 heq'
        subst hkm
        have hnlt : n <ᵉ FINSEQ_1.len p := le_trans_lt_n hn hk (FINSEQ_1.len_isNatural hp) hkn hlt
        have hTn : TREES_1.isTree (FUNCT_1.apply p (n +ᶜ FUNCT_3.one)) := ht _ (lm3 hp hn hnlt).2
        exact (def15 hp ht _).mpr (Or.inr ⟨n, ∅, hn, hnlt, TREES_1.th22 hTn,
          (concat_empty_r (FINSEQ_1.singletonSeq_isFinSequence n)).symm⟩)
    · obtain ⟨m, q, hm, hqOf, rfl⟩ := non_empty_finseq_head hxOf hx0
      rw [FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence m) hqOf.1 (FINSEQ_1.singletonSeq_isFinSequence k)] at hcat
      rw [FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence m) hqOf.1 (FINSEQ_1.singletonSeq_isFinSequence n)]
      rcases (def15 hp ht _).mp hcat with h0 | ⟨m', r, hm', hlt', hr, heq⟩
      · exact (singleton_concat_ne_empty (FINSEQ_1.concat_isFinSequence hqOf.1 (FINSEQ_1.singletonSeq_isFinSequence k)) h0).elim
      · have hT' : TREES_1.isTree (FUNCT_1.apply p (m' +ᶜ FUNCT_3.one)) := ht _ (lm3 hp hm' hlt').2
        obtain ⟨hmm', hreq⟩ := singleton_concat_inj
          (FINSEQ_1.concat_isFinSequence hqOf.1 (FINSEQ_1.singletonSeq_isFinSequence k))
          (tree_elem_isFinSeqOf hT' hr).1 heq
        subst hmm'
        have hqk : FINSEQ_1.concat q (FINSEQ_1.singletonSeq k) ∈ FUNCT_1.apply p (m +ᶜ FUNCT_3.one) := hreq ▸ hr
        have hqn : FINSEQ_1.concat q (FINSEQ_1.singletonSeq n) ∈ FUNCT_1.apply p (m +ᶜ FUNCT_3.one) :=
          hT'.1.2.2 q k n hqOf hk hn hqk hkn
        exact (def15 hp ht _).mpr (Or.inr ⟨m, _, hm, hlt', hqn, rfl⟩)


/-- `TREES_3:def 16`: `^T = tree <*T*>`. -/
noncomputable def hatTree (T : TarskiSet.{u}) : TarskiSet.{u} :=
  treeSeq (FINSEQ_1.singletonSeq T)

theorem hatTree_isTree {T : TarskiSet.{u}} (hT : TREES_1.isTree T) : TREES_1.isTree (hatTree T) :=
  treeSeq_isTree (FINSEQ_1.singletonSeq_isFinSequence T) (th28.mpr hT)

/-- `TREES_3:def 17`: `tree(T1, T2) = tree <*T1, T2*>`. -/
noncomputable def treePair (T1 T2 : TarskiSet.{u}) : TarskiSet.{u} :=
  treeSeq (FINSEQ_1.pairSeq T1 T2)

theorem treePair_isTree {T1 T2 : TarskiSet.{u}} (h1 : TREES_1.isTree T1) (h2 : TREES_1.isTree T2) :
    TREES_1.isTree (treePair T1 T2) :=
  treeSeq_isTree (FINSEQ_1.pairSeq_isFinSequence T1 T2) (th31.mpr ⟨h1, h2⟩)

/-- `TREES_3:48`: `<*n*> ^ q ∈ tree p ↔ n < len p ∧ q ∈ p.(n + 1)`. -/
theorem th48 {p n q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (ht : isTreeYielding p)
    (hn : ORDINAL1.isNatural n) (hq : FINSEQ_1.isFinSequence q) :
    FINSEQ_1.concat (FINSEQ_1.singletonSeq n) q ∈ treeSeq p ↔
      n <ᵉ FINSEQ_1.len p ∧ q ∈ FUNCT_1.apply p (n +ᶜ FUNCT_3.one) := by
  rw [def15 hp ht]
  constructor
  · rintro (h0 | ⟨m, r, hm, hlt, hr, heq⟩)
    · exact (singleton_concat_ne_empty hq h0).elim
    · have hTm : TREES_1.isTree (FUNCT_1.apply p (m +ᶜ FUNCT_3.one)) := ht _ (lm3 hp hm hlt).2
      obtain ⟨hnm, hqr⟩ := singleton_concat_inj hq (tree_elem_isFinSeqOf hTm hr).1 heq
      subst hnm; subst hqr; exact ⟨hlt, hr⟩
  · rintro ⟨hlt, hqin⟩
    exact Or.inr ⟨n, q, hn, hlt, hqin, rfl⟩

/-- `TREES_3:49`: level 1 and subtrees of `tree p`. -/
theorem th49 {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (ht : isTreeYielding p) :
    (∀ x, x ∈ TREES_2.level (treeSeq p) FUNCT_3.one ↔
      ∃ n, ORDINAL1.isNatural n ∧ n <ᵉ FINSEQ_1.len p ∧ x = FINSEQ_1.singletonSeq n) ∧
    ∀ n, ORDINAL1.isNatural n → n <ᵉ FINSEQ_1.len p →
      TREES_1.subtree (treeSeq p) (FINSEQ_1.singletonSeq n) = FUNCT_1.apply p (n +ᶜ FUNCT_3.one) := by
  constructor
  · intro x
    rw [TREES_2.mem_level]
    constructor
    · rintro ⟨hx, hxlen⟩
      have hxne : x ≠ ∅ := fun h => one_ne_zero (by rw [← hxlen, h, FINSEQ_1.len_empty])
      rcases (def15 hp ht x).mp hx with rfl | ⟨n, q, hn, hlt, hq, rfl⟩
      · exact (hxne rfl).elim
      · have hTn := ht _ (lm3 hp hn hlt).2
        have hqfs := (tree_elem_isFinSeqOf hTn hq).1
        rw [FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence n) hqfs, FINSEQ_1.len_singletonSeq] at hxlen
        have hqlen0 : FINSEQ_1.len q = ∅ := by
          have hle : FINSEQ_1.len q ≤ᵉ (∅ : TarskiSet.{u}) := by
            have h1 : FINSEQ_1.len q +ᶜ FUNCT_3.one ≤ᵉ (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one := by
              rw [zero_add_n one_isNatural, XCMPLX_0.add_comm (rc (nat_isReal (FINSEQ_1.len_isNatural hqfs))) (rc one_isReal), hxlen]
              exact le_refl_n one_isNatural
            exact (XREAL_1.th6 (nat_isReal (FINSEQ_1.len_isNatural hqfs)) zero_isReal one_isReal).mpr h1
          exact le_antisymm_n (FINSEQ_1.len_isNatural hqfs) zero_isNatural hle (NAT_1.nat_nonneg (FINSEQ_1.len_isNatural hqfs))
        have hq0 : q = ∅ := eq_empty_of_len_zero hqfs hqlen0
        subst hq0
        exact ⟨n, hn, hlt, concat_empty_r (FINSEQ_1.singletonSeq_isFinSequence n)⟩
    · rintro ⟨n, hn, hlt, rfl⟩
      have hTn := ht _ (lm3 hp hn hlt).2
      refine ⟨(def15 hp ht _).mpr (Or.inr ⟨n, ∅, hn, hlt, TREES_1.th22 hTn,
                (concat_empty_r (FINSEQ_1.singletonSeq_isFinSequence n)).symm⟩),
              FINSEQ_1.len_singletonSeq n⟩
  · intro n hn hlt
    have hTn := ht _ (lm3 hp hn hlt).2
    have hsn : FINSEQ_1.singletonSeq n ∈ treeSeq p :=
      (def15 hp ht _).mpr (Or.inr ⟨n, ∅, hn, hlt, TREES_1.th22 hTn,
        (concat_empty_r (FINSEQ_1.singletonSeq_isFinSequence n)).symm⟩)
    refine TARSKI.extensionality fun q => ⟨fun hq => ?_, fun hq => ?_⟩
    · have hqOf := tree_elem_isFinSeqOf (TREES_1.subtree_isTree (treeSeq_isTree hp ht) hsn) hq
      exact ((th48 hp ht hn hqOf.1).mp ((TREES_1.def6 hqOf).mp hq)).2
    · have hqOf := tree_elem_isFinSeqOf hTn hq
      exact (TREES_1.def6 hqOf).mpr ((th48 hp ht hn hqOf.1).mpr ⟨hlt, hq⟩)

/-- `TREES_3:50`: `tree p = tree q → p = q`. -/
theorem th50 {p q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (htp : isTreeYielding p) (htq : isTreeYielding q) (heq : treeSeq p = treeSeq q) : p = q := by
  have hlen : FINSEQ_1.len p = FINSEQ_1.len q := by
    have hle1 : ¬ FINSEQ_1.len p <ᵉ FINSEQ_1.len q := by
      intro hlt
      have hmem : FINSEQ_1.singletonSeq (FINSEQ_1.len p) ∈ TREES_2.level (treeSeq q) FUNCT_3.one :=
        ((th49 hq htq).1 _).mpr ⟨FINSEQ_1.len p, FINSEQ_1.len_isNatural hp, hlt, rfl⟩
      rw [← heq] at hmem
      obtain ⟨m, hm, hmlt, hseq⟩ := ((th49 hp htp).1 _).mp hmem
      have hmeq : FINSEQ_1.len p = m := (FINSEQ_1.th37_inj hseq)
      exact hmlt.2 hmeq.symm
    have hle2 : ¬ FINSEQ_1.len q <ᵉ FINSEQ_1.len p := by
      intro hlt
      have hmem : FINSEQ_1.singletonSeq (FINSEQ_1.len q) ∈ TREES_2.level (treeSeq p) FUNCT_3.one :=
        ((th49 hp htp).1 _).mpr ⟨FINSEQ_1.len q, FINSEQ_1.len_isNatural hq, hlt, rfl⟩
      rw [heq] at hmem
      obtain ⟨m, hm, hmlt, hseq⟩ := ((th49 hq htq).1 _).mp hmem
      have hmeq : FINSEQ_1.len q = m := (FINSEQ_1.th37_inj hseq)
      exact hmlt.2 hmeq.symm
    rcases le_total_n (FINSEQ_1.len_isNatural hp) (FINSEQ_1.len_isNatural hq) with h1 | h2
    · exact Classical.byContradiction fun hne => hle1 ⟨h1, hne⟩
    · exact Classical.byContradiction fun hne => hle2 ⟨h2, Ne.symm hne⟩
  refine FINSEQ_1.th14 hp hq hlen fun i hi hi1 hilen => ?_
  obtain ⟨k, hk, hik⟩ := NAT_1.th10 one_isNatural hi hi1
  have hik' : i = k +ᶜ FUNCT_3.one := by
    rw [hik, XCMPLX_0.add_comm (XCMPLX_0.real_isComplex (nat_isReal one_isNatural))
                               (XCMPLX_0.real_isComplex (nat_isReal hk))]
  have hklt : k <ᵉ FINSEQ_1.len p := (nat_lt_iff_add_one_le hk (FINSEQ_1.len_isNatural hp)).mpr (hik' ▸ hilen)
  rw [hik', ← (th49 hp htp).2 k hk hklt, heq, (th49 hq htq).2 k hk (hlen ▸ hklt)]
where
  FINSEQ_1.th37_inj {a b : TarskiSet.{u}} (h : FINSEQ_1.singletonSeq a = FINSEQ_1.singletonSeq b) : a = b := by
    have ha := (FINSEQ_1.def8 a).2
    have hb := (FINSEQ_1.def8 b).2
    rw [h] at ha; exact ha.symm.trans hb

/-- `TREES_3:51`. -/
theorem th51 {p1 p2 T q : TarskiSet.{u}} (hp1 : FINSEQ_1.isFinSequence p1) (hp2 : FINSEQ_1.isFinSequence p2)
    (ht1 : isTreeYielding p1) (ht2 : isTreeYielding p2) (hT : TREES_1.isTree T)
    (hq : FINSEQ_1.isFinSequence q) :
    q ∈ T ↔ FINSEQ_1.concat (FINSEQ_1.singletonSeq (FINSEQ_1.len p1)) q ∈
      treeSeq (FINSEQ_1.concat (FINSEQ_1.concat p1 (FINSEQ_1.singletonSeq T)) p2) := by
  have h1T := FINSEQ_1.concat_isFinSequence hp1 (FINSEQ_1.singletonSeq_isFinSequence T)
  have hall := FINSEQ_1.concat_isFinSequence h1T hp2
  have ht1T : isTreeYielding (FINSEQ_1.concat p1 (FINSEQ_1.singletonSeq T)) :=
    (th25 hp1 (FINSEQ_1.singletonSeq_isFinSequence T)).mp ⟨ht1, th28.mpr hT⟩
  have htall : isTreeYielding (FINSEQ_1.concat (FINSEQ_1.concat p1 (FINSEQ_1.singletonSeq T)) p2) :=
    (th25 h1T hp2).mp ⟨ht1T, ht2⟩
  have hlen1T : FINSEQ_1.len (FINSEQ_1.concat p1 (FINSEQ_1.singletonSeq T)) = FINSEQ_1.len p1 +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hp1 (FINSEQ_1.singletonSeq_isFinSequence T), FINSEQ_1.len_singletonSeq]
  have hlenall : FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.concat p1 (FINSEQ_1.singletonSeq T)) p2) =
      (FINSEQ_1.len p1 +ᶜ FUNCT_3.one) +ᶜ FINSEQ_1.len p2 := by
    rw [FINSEQ_1.th22 h1T hp2, hlen1T]
  have hlt1 : FINSEQ_1.len p1 <ᵉ FINSEQ_1.len (FINSEQ_1.concat p1 (FINSEQ_1.singletonSeq T)) := by
    rw [hlen1T]
    exact (nat_lt_iff_add_one_le (FINSEQ_1.len_isNatural hp1) (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp1) one_isNatural)).mpr
      (le_refl_n (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp1) one_isNatural))
  have hltall : FINSEQ_1.len p1 <ᵉ FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.concat p1 (FINSEQ_1.singletonSeq T)) p2) := by
    refine lt_trans_le_n (FINSEQ_1.len_isNatural hp1) (FINSEQ_1.len_isNatural h1T) (FINSEQ_1.len_isNatural hall) hlt1 ?_
    rw [FINSEQ_1.th22 h1T hp2]; exact NAT_1.th11 (FINSEQ_1.len_isNatural h1T) (FINSEQ_1.len_isNatural hp2)
  have happ : FUNCT_1.apply (FINSEQ_1.concat (FINSEQ_1.concat p1 (FINSEQ_1.singletonSeq T)) p2)
      (FINSEQ_1.len p1 +ᶜ FUNCT_3.one) = T := by
    have hdom : FINSEQ_1.len p1 +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.concat p1 (FINSEQ_1.singletonSeq T)) :=
      (lm3 h1T (FINSEQ_1.len_isNatural hp1) hlt1).1
    rw [def7_left h1T hp2 hdom, FINSEQ_1.th42 hp1 T]
  rw [th48 hall htall (FINSEQ_1.len_isNatural hp1) hq, happ]
  exact ⟨fun h => ⟨hltall, h⟩, fun h => h.2⟩

/-- `TREES_3:52`: `tree {} = elementary_tree 0`. -/
theorem th52 : treeSeq (∅ : TarskiSet.{u}) = TREES_1.elementaryTree (∅ : TarskiSet.{u}) := by
  rw [TREES_1.th29]
  refine TARSKI.extensionality fun x => ?_
  rw [def15 FINSEQ_1.empty_isFinSequence empty_isYielding.1, TARSKI.def1, FINSEQ_1.len_empty]
  refine ⟨fun h => h.elim id fun ⟨n, _, hn, hlt, _, _⟩ => ?_, Or.inl⟩
  exact (hlt.2 (le_antisymm_n hn zero_isNatural hlt.1 (NAT_1.nat_nonneg hn))).elim

/-- `TREES_3:53`: `elementary_tree (len p) ⊆ tree p`. -/
theorem th53 {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (ht : isTreeYielding p) :
    TREES_1.elementaryTree (FINSEQ_1.len p) ⊆ treeSeq p := by
  intro x hx
  rcases TREES_1.th30 hx with rfl | ⟨n, hn, hlt, rfl⟩
  · exact (def15 hp ht ∅).mpr (Or.inl rfl)
  · have hTn := ht _ (lm3 hp hn hlt).2
    exact (def15 hp ht _).mpr (Or.inr ⟨n, ∅, hn, hlt, TREES_1.th22 hTn,
      (concat_empty_r (FINSEQ_1.singletonSeq_isFinSequence n)).symm⟩)

/-- `TREES_3:54`: `elementary_tree i = tree (i |-> elementary_tree 0)`. -/
theorem th54 {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    TREES_1.elementaryTree i = treeSeq (FINSEQ_2.constSeq i (TREES_1.elementaryTree ∅)) := by
  have hfs := FINSEQ_2.constSeq_isFinSequence hi (TREES_1.elementaryTree ∅)
  have ht := constSeq_isTreeYielding hi (TREES_1.elementaryTree_isTree zero_isNatural)
  have hlen := FINSEQ_2.constSeq_len hi (TREES_1.elementaryTree ∅)
  refine TARSKI.extensionality fun x => ⟨fun hx => th53 hfs ht x (hlen.symm ▸ hx), fun hx => ?_⟩
  rcases (def15 hfs ht x).mp hx with rfl | ⟨n, q, hn, hlt, hq, rfl⟩
  · exact TREES_1.th22 (TREES_1.elementaryTree_isTree hi)
  · rw [hlen] at hlt
    have hseg : n +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg i := by
      have h := (lm3 hfs hn (hlen.symm ▸ hlt)).1
      rwa [← FINSEQ_1.def3 hfs, hlen] at h
    rw [FINSEQ_2.th57 hseg, TREES_1.th29] at hq
    rw [(TARSKI.def1 ∅ q).mp hq, concat_empty_r (FINSEQ_1.singletonSeq_isFinSequence n)]
    exact TREES_1.th28 hn hlt

/-- `TREES_3:55`. -/
theorem th55 {p T : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (ht : isTreeYielding p)
    (hT : TREES_1.isTree T) :
    treeSeq (FINSEQ_1.concat p (FINSEQ_1.singletonSeq T)) =
      TREES_1.withReplacement
        (treeSeq p ∪ TREES_1.elementaryTree (FINSEQ_1.len p +ᶜ FUNCT_3.one))
        (FINSEQ_1.singletonSeq (FINSEQ_1.len p)) T := by
  have hpN := FINSEQ_1.len_isNatural hp
  have hp1N := NAT_1.add_isNatural hpN one_isNatural
  have hltp : FINSEQ_1.len p <ᵉ FINSEQ_1.len p +ᶜ FUNCT_3.one :=
    (nat_lt_iff_add_one_le hpN hp1N).mpr (le_refl_n hp1N)
  have hU : TREES_1.isTree (treeSeq p ∪ TREES_1.elementaryTree (FINSEQ_1.len p +ᶜ FUNCT_3.one)) :=
    TREES_1.th24 (treeSeq_isTree hp ht) (TREES_1.elementaryTree_isTree hp1N)
  have hsn_in : FINSEQ_1.singletonSeq (FINSEQ_1.len p) ∈
      treeSeq p ∪ TREES_1.elementaryTree (FINSEQ_1.len p +ᶜ FUNCT_3.one) :=
    (XBOOLE_0.def3 _ _ _).mpr (Or.inr (TREES_1.th28 hpN hltp))
  have hpT_fs := FINSEQ_1.concat_isFinSequence hp (FINSEQ_1.singletonSeq_isFinSequence T)
  have hpT_ty : isTreeYielding (FINSEQ_1.concat p (FINSEQ_1.singletonSeq T)) :=
    (th25 hp (FINSEQ_1.singletonSeq_isFinSequence T)).mp ⟨ht, th28.mpr hT⟩
  have hlenpT : FINSEQ_1.len (FINSEQ_1.concat p (FINSEQ_1.singletonSeq T)) = FINSEQ_1.len p +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hp (FINSEQ_1.singletonSeq_isFinSequence T), FINSEQ_1.len_singletonSeq]
  refine TARSKI.extensionality fun q => ?_
  rw [def15 hpT_fs hpT_ty, TREES_1.def9 hU hsn_in hT]
  constructor
  · rintro (rfl | ⟨n, r, hn, hlt, hr, rfl⟩)
    · refine Or.inl ⟨TREES_1.th22 hU, fun hpp => ?_⟩
      exact singleton_concat_ne_empty FINSEQ_1.empty_isFinSequence
        (by rw [concat_empty_r (FINSEQ_1.singletonSeq_isFinSequence _)]; exact XBOOLE_1.th3 ((XBOOLE_0.def8 _ _).mp hpp).1)
    · rw [hlenpT] at hlt
      have hnle : n ≤ᵉ FINSEQ_1.len p := (NAT_1.th13 hn hpN).mp hlt
      by_cases hneq : n = FINSEQ_1.len p
      · subst hneq
        rw [FINSEQ_1.th42 hp T] at hr
        exact Or.inr ⟨r, hr, rfl⟩
      · have hnlt : n <ᵉ FINSEQ_1.len p := ⟨hnle, hneq⟩
        have hdom : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := (lm3 hp hn hnlt).1
        rw [def7_left hp (FINSEQ_1.singletonSeq_isFinSequence T) hdom] at hr
        have hmem_p : FINSEQ_1.concat (FINSEQ_1.singletonSeq n) r ∈ treeSeq p :=
          (def15 hp ht _).mpr (Or.inr ⟨n, r, hn, hnlt, hr, rfl⟩)
        refine Or.inl ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inl hmem_p), fun hpp => ?_⟩
        have hrfs := (tree_elem_isFinSeqOf (ht _ (lm3 hp hn hnlt).2) hr).1
        obtain ⟨s, hs, hcat⟩ := (TREES_1.th1 (FINSEQ_1.singletonSeq_isFinSequence (FINSEQ_1.len p))
          (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence n) hrfs)).mp ((XBOOLE_0.def8 _ _).mp hpp).1
        exact hneq (singleton_concat_inj hrfs hs hcat).1
  · rintro (⟨hqU, hnpp⟩ | ⟨r, hr, rfl⟩)
    · rcases (XBOOLE_0.def3 _ _ q).mp hqU with hqp | hqe
      · rcases (def15 hp ht q).mp hqp with rfl | ⟨n, r, hn, hnlt, hr, rfl⟩
        · exact Or.inl rfl
        · have hdom : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := (lm3 hp hn hnlt).1
          refine Or.inr ⟨n, r, hn, by rw [hlenpT]; exact lt_trans_le_n hn hpN hp1N hnlt (NAT_1.th11 hpN one_isNatural),
            by rwa [def7_left hp (FINSEQ_1.singletonSeq_isFinSequence T) hdom], rfl⟩
      · rcases TREES_1.th30 hqe with rfl | ⟨n, hn, hnlt, rfl⟩
        · exact Or.inl rfl
        · by_cases hneq : n = FINSEQ_1.len p
          · subst hneq
            exact Or.inr ⟨FINSEQ_1.len p, ∅, hpN, hlenpT.symm ▸ hltp,
              by rw [FINSEQ_1.th42 hp T]; exact TREES_1.th22 hT,
              (concat_empty_r (FINSEQ_1.singletonSeq_isFinSequence _)).symm⟩
          · have hnle : n ≤ᵉ FINSEQ_1.len p :=
              (XREAL_1.th6 (nat_isReal hn) (nat_isReal hpN) (nat_isReal one_isNatural)).mpr
                ((nat_lt_iff_add_one_le hn hp1N).mp hnlt)
            have hnltp : n <ᵉ FINSEQ_1.len p := ⟨hnle, hneq⟩
            have hdom : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := (lm3 hp hn hnltp).1
            have hTn := ht _ (lm3 hp hn hnltp).2
            exact Or.inr ⟨n, ∅, hn, hlenpT.symm ▸ hnlt,
              by rw [def7_left hp (FINSEQ_1.singletonSeq_isFinSequence T) hdom]; exact TREES_1.th22 hTn,
              (concat_empty_r (FINSEQ_1.singletonSeq_isFinSequence n)).symm⟩
    · exact Or.inr ⟨FINSEQ_1.len p, r, hpN, hlenpT.symm ▸ hltp,
        by rw [FINSEQ_1.th42 hp T]; exact hr, rfl⟩

/-- `TREES_3:56`. -/
theorem th56 {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (ht : isTreeYielding p) :
    treeSeq (FINSEQ_1.concat p (FINSEQ_1.singletonSeq (TREES_1.elementaryTree ∅))) =
      treeSeq p ∪ TREES_1.elementaryTree (FINSEQ_1.len p +ᶜ FUNCT_3.one) := by
  rw [th55 hp ht (TREES_1.elementaryTree_isTree zero_isNatural)]
  have hpN := FINSEQ_1.len_isNatural hp
  have hp1N := NAT_1.add_isNatural hpN one_isNatural
  have hltp : FINSEQ_1.len p <ᵉ FINSEQ_1.len p +ᶜ FUNCT_3.one :=
    (nat_lt_iff_add_one_le hpN hp1N).mpr (le_refl_n hp1N)
  have hU : TREES_1.isTree (treeSeq p ∪ TREES_1.elementaryTree (FINSEQ_1.len p +ᶜ FUNCT_3.one)) :=
    TREES_1.th24 (treeSeq_isTree hp ht) (TREES_1.elementaryTree_isTree hp1N)
  have hsn_in : FINSEQ_1.singletonSeq (FINSEQ_1.len p) ∈
      treeSeq p ∪ TREES_1.elementaryTree (FINSEQ_1.len p +ᶜ FUNCT_3.one) :=
    (XBOOLE_0.def3 _ _ _).mpr (Or.inr (TREES_1.th28 hpN hltp))
  have hsn_leaf : FINSEQ_1.singletonSeq (FINSEQ_1.len p) ∈
      TREES_1.Leaves (treeSeq p ∪ TREES_1.elementaryTree (FINSEQ_1.len p +ᶜ FUNCT_3.one)) := by
    refine (TREES_1.def5 _ _).mpr ⟨hsn_in, fun ⟨q, hq, hpp⟩ => ?_⟩
    have hqfs := (tree_elem_isFinSeqOf hU hq).1
    obtain ⟨s, hs, hcat⟩ := (TREES_1.th1 (FINSEQ_1.singletonSeq_isFinSequence (FINSEQ_1.len p)) hqfs).mp
      ((XBOOLE_0.def8 _ _).mp hpp).1
    have hsne : s ≠ ∅ := fun h => ((XBOOLE_0.def8 _ _).mp hpp).2 (by rw [hcat, h, concat_empty_r (FINSEQ_1.singletonSeq_isFinSequence _)])
    rcases (XBOOLE_0.def3 _ _ q).mp hq with hqp | hqe
    · rw [hcat] at hqp
      have hlt := ((th48 hp ht hpN hs).mp hqp).1
      exact hlt.2 rfl
    · rcases TREES_1.th30 hqe with rfl | ⟨n, hn, _, heq⟩
      · exact singleton_concat_ne_empty hs hcat.symm
      · rw [heq] at hcat
        have hcat' : FINSEQ_1.concat (FINSEQ_1.singletonSeq n) ∅ = FINSEQ_1.concat (FINSEQ_1.singletonSeq (FINSEQ_1.len p)) s := by
          rw [concat_empty_r (FINSEQ_1.singletonSeq_isFinSequence n)]; exact hcat
        exact hsne (singleton_concat_inj FINSEQ_1.empty_isFinSequence hs hcat').2.symm
  refine TARSKI.extensionality fun q => ⟨fun hq => ?_, fun hq => th43 hU (TREES_1.elementaryTree_isTree zero_isNatural) hsn_leaf q hq⟩
  rcases (TREES_1.def9 hU hsn_in (TREES_1.elementaryTree_isTree zero_isNatural)).mp hq with ⟨hqU, _⟩ | ⟨r, hr, rfl⟩
  · exact hqU
  · rw [TREES_1.th29] at hr
    rw [(TARSKI.def1 ∅ r).mp hr, concat_empty_r (FINSEQ_1.singletonSeq_isFinSequence _)]
    exact hsn_in

/-- `TREES_3:57`. -/
theorem th57 {p q T1 T2 : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (htp : isTreeYielding p) (htq : isTreeYielding q) (hT1 : TREES_1.isTree T1) (hT2 : TREES_1.isTree T2) :
    treeSeq (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq T1)) q) =
      TREES_1.withReplacement
        (treeSeq (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq T2)) q))
        (FINSEQ_1.singletonSeq (FINSEQ_1.len p)) T1 := by
  have hp1 := FINSEQ_1.concat_isFinSequence hp (FINSEQ_1.singletonSeq_isFinSequence T1)
  have hp2 := FINSEQ_1.concat_isFinSequence hp (FINSEQ_1.singletonSeq_isFinSequence T2)
  have hw1 := FINSEQ_1.concat_isFinSequence hp1 hq
  have hw2 := FINSEQ_1.concat_isFinSequence hp2 hq
  have htw1 : isTreeYielding (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq T1)) q) :=
    (th25 hp1 hq).mp ⟨(th25 hp (FINSEQ_1.singletonSeq_isFinSequence T1)).mp ⟨htp, th28.mpr hT1⟩, htq⟩
  have htw2 : isTreeYielding (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq T2)) q) :=
    (th25 hp2 hq).mp ⟨(th25 hp (FINSEQ_1.singletonSeq_isFinSequence T2)).mp ⟨htp, th28.mpr hT2⟩, htq⟩
  have hlen1 : FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq T1)) q) =
      (FINSEQ_1.len p +ᶜ FUNCT_3.one) +ᶜ FINSEQ_1.len q := by
    rw [FINSEQ_1.th22 hp1 hq, FINSEQ_1.th22 hp (FINSEQ_1.singletonSeq_isFinSequence T1), FINSEQ_1.len_singletonSeq]
  have hlen2 : FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq T2)) q) =
      (FINSEQ_1.len p +ᶜ FUNCT_3.one) +ᶜ FINSEQ_1.len q := by
    rw [FINSEQ_1.th22 hp2 hq, FINSEQ_1.th22 hp (FINSEQ_1.singletonSeq_isFinSequence T2), FINSEQ_1.len_singletonSeq]
  have hsn_in2 : FINSEQ_1.singletonSeq (FINSEQ_1.len p) ∈
      treeSeq (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq T2)) q) := by
    have h := (th51 hp hq htp htq hT2 FINSEQ_1.empty_isFinSequence).mp (TREES_1.th22 hT2)
    rwa [concat_empty_r (FINSEQ_1.singletonSeq_isFinSequence _)] at h
  -- Helper: for n ≠ len p, w1.(n+1) = w2.(n+1)
  have happ_eq : ∀ n, ORDINAL1.isNatural n → n <ᵉ (FINSEQ_1.len p +ᶜ FUNCT_3.one) +ᶜ FINSEQ_1.len q →
      n ≠ FINSEQ_1.len p →
      FUNCT_1.apply (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq T1)) q) (n +ᶜ FUNCT_3.one) =
      FUNCT_1.apply (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq T2)) q) (n +ᶜ FUNCT_3.one) := by
    intro n hn hlt hne
    have hpN := FINSEQ_1.len_isNatural hp
    have hqN := FINSEQ_1.len_isNatural hq
    rcases le_total_n hn hpN with hle | hge
    · have hnlt : n <ᵉ FINSEQ_1.len p := ⟨hle, hne⟩
      have hdom_p : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := (lm3 hp hn hnlt).1
      have hdom1 : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.concat p (FINSEQ_1.singletonSeq T1)) := by
        rw [← FINSEQ_1.def3 hp1, FINSEQ_1.th22 hp (FINSEQ_1.singletonSeq_isFinSequence T1), FINSEQ_1.len_singletonSeq]
        rw [← FINSEQ_1.def3 hp] at hdom_p
        obtain ⟨h1, h2⟩ := (FINSEQ_1.th1 (NAT_1.add_isNatural hn one_isNatural)).mp hdom_p
        exact (FINSEQ_1.th1 (NAT_1.add_isNatural hn one_isNatural)).mpr
          ⟨h1, le_trans_n (NAT_1.add_isNatural hn one_isNatural) hpN (NAT_1.add_isNatural hpN one_isNatural) h2 (NAT_1.th11 hpN one_isNatural)⟩
      have hdom2 : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.concat p (FINSEQ_1.singletonSeq T2)) := by
        rw [← FINSEQ_1.def3 hp2, FINSEQ_1.th22 hp (FINSEQ_1.singletonSeq_isFinSequence T2), FINSEQ_1.len_singletonSeq]
        rw [← FINSEQ_1.def3 hp] at hdom_p
        obtain ⟨h1, h2⟩ := (FINSEQ_1.th1 (NAT_1.add_isNatural hn one_isNatural)).mp hdom_p
        exact (FINSEQ_1.th1 (NAT_1.add_isNatural hn one_isNatural)).mpr
          ⟨h1, le_trans_n (NAT_1.add_isNatural hn one_isNatural) hpN (NAT_1.add_isNatural hpN one_isNatural) h2 (NAT_1.th11 hpN one_isNatural)⟩
      rw [def7_left hp1 hq hdom1, def7_left hp (FINSEQ_1.singletonSeq_isFinSequence T1) hdom_p,
          def7_left hp2 hq hdom2, def7_left hp (FINSEQ_1.singletonSeq_isFinSequence T2) hdom_p]
    · have hpgt : FINSEQ_1.len p <ᵉ n := ⟨hge, Ne.symm hne⟩
      have hp1le : FINSEQ_1.len p +ᶜ FUNCT_3.one ≤ᵉ n := (nat_lt_iff_add_one_le hpN hn).mp hpgt
      obtain ⟨k, hk, hnk⟩ := NAT_1.th10 (NAT_1.add_isNatural hpN one_isNatural) hn hp1le
      have hk1N := NAT_1.add_isNatural hk one_isNatural
      have hnk1 : n +ᶜ FUNCT_3.one = (FINSEQ_1.len p +ᶜ FUNCT_3.one) +ᶜ (k +ᶜ FUNCT_3.one) := by
        rw [hnk, XCMPLX_1.th1
          (XCMPLX_0.real_isComplex (nat_isReal (NAT_1.add_isNatural hpN one_isNatural)))
          (XCMPLX_0.real_isComplex (nat_isReal hk))
          (XCMPLX_0.real_isComplex (nat_isReal one_isNatural))]
      have hklt : k <ᵉ FINSEQ_1.len q := by
        rw [hnk] at hlt
        refine ⟨?_, ?_⟩
        · have h := (XREAL_1.th6 (nat_isReal hk) (nat_isReal hqN) (nat_isReal (NAT_1.add_isNatural hpN one_isNatural))).mpr
            (by rw [XCMPLX_0.add_comm (rc (nat_isReal hk)) (rc (nat_isReal (NAT_1.add_isNatural hpN one_isNatural))),
                    XCMPLX_0.add_comm (rc (nat_isReal hqN)) (rc (nat_isReal (NAT_1.add_isNatural hpN one_isNatural)))]; exact hlt.1)
          exact h
        · intro heq; subst heq; exact hlt.2 rfl
      have hdomq : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom q := (lm3 hq hk hklt).1
      have h1r := def7_right hp1 hq hdomq
      have h2r := def7_right hp2 hq hdomq
      rw [FINSEQ_1.th22 hp (FINSEQ_1.singletonSeq_isFinSequence T1), FINSEQ_1.len_singletonSeq] at h1r
      rw [FINSEQ_1.th22 hp (FINSEQ_1.singletonSeq_isFinSequence T2), FINSEQ_1.len_singletonSeq] at h2r
      rw [hnk1, h1r, h2r]
  refine TARSKI.extensionality fun r => ?_
  rw [def15 hw1 htw1, TREES_1.def9 (treeSeq_isTree hw2 htw2) hsn_in2 hT1]
  constructor
  · rintro (rfl | ⟨n, s, hn, hlt, hs, rfl⟩)
    · refine Or.inl ⟨TREES_1.th22 (treeSeq_isTree hw2 htw2), fun hpp => ?_⟩
      exact singleton_concat_ne_empty FINSEQ_1.empty_isFinSequence
        (by rw [concat_empty_r (FINSEQ_1.singletonSeq_isFinSequence _)]; exact XBOOLE_1.th3 ((XBOOLE_0.def8 _ _).mp hpp).1)
    · by_cases hneq : n = FINSEQ_1.len p
      · subst hneq
        have hs1 : s ∈ T1 := by
          have hsfs := (tree_elem_isFinSeqOf (htw1 _ (lm3 hw1 (FINSEQ_1.len_isNatural hp) hlt).2) hs).1
          exact (th51 hp hq htp htq hT1 hsfs).mpr ((def15 hw1 htw1 _).mpr (Or.inr ⟨FINSEQ_1.len p, s, FINSEQ_1.len_isNatural hp, hlt, hs, rfl⟩))
        exact Or.inr ⟨s, hs1, rfl⟩
      · rw [hlen1] at hlt
        rw [happ_eq n hn hlt hneq] at hs
        have hmem2 : FINSEQ_1.concat (FINSEQ_1.singletonSeq n) s ∈
            treeSeq (FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq T2)) q) :=
          (def15 hw2 htw2 _).mpr (Or.inr ⟨n, s, hn, hlen2.symm ▸ hlt, hs, rfl⟩)
        refine Or.inl ⟨hmem2, fun hpp => ?_⟩
        have hsfs := (tree_elem_isFinSeqOf (htw2 _ (lm3 hw2 hn (hlen2.symm ▸ hlt)).2) hs).1
        obtain ⟨u, hu, hcat⟩ := (TREES_1.th1 (FINSEQ_1.singletonSeq_isFinSequence (FINSEQ_1.len p))
          (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence n) hsfs)).mp ((XBOOLE_0.def8 _ _).mp hpp).1
        exact hneq (singleton_concat_inj hsfs hu hcat).1
  · rintro (⟨hr2, hnpp⟩ | ⟨s, hs, rfl⟩)
    · rcases (def15 hw2 htw2 r).mp hr2 with rfl | ⟨n, s, hn, hlt, hs, rfl⟩
      · exact Or.inl rfl
      · by_cases hneq : n = FINSEQ_1.len p
        · subst hneq
          have hs0 : s = ∅ := Classical.byContradiction fun hsne =>
            hnpp (TREES_1.th10 (FINSEQ_1.singletonSeq_isFinSequence (FINSEQ_1.len p))
              (tree_elem_isFinSeqOf (htw2 _ (lm3 hw2 (FINSEQ_1.len_isNatural hp) hlt).2) hs).1 (Or.inr hsne))
          subst hs0
          have h := (th51 hp hq htp htq hT1 FINSEQ_1.empty_isFinSequence).mp (TREES_1.th22 hT1)
          exact (def15 hw1 htw1 _).mp h
        · rw [hlen2] at hlt
          rw [← happ_eq n hn hlt hneq] at hs
          exact Or.inr ⟨n, s, hn, hlen1.symm ▸ hlt, hs, rfl⟩
    · have hsfs := (tree_elem_isFinSeqOf hT1 hs).1
      exact (def15 hw1 htw1 _).mp ((th51 hp hq htp htq hT1 hsfs).mp hs)

/-- `TREES_3:58`: `^T = elementary_tree 1 with-replacement (<*0*>, T)`. -/
theorem th58 {T : TarskiSet.{u}} (hT : TREES_1.isTree T) :
    hatTree T = TREES_1.withReplacement (TREES_1.elementaryTree FUNCT_3.one) (FINSEQ_1.singletonSeq ∅) T := by
  have h55 := th55 FINSEQ_1.empty_isFinSequence empty_isYielding.1 hT
  rw [concat_empty_l (FINSEQ_1.singletonSeq_isFinSequence T), FINSEQ_1.len_empty,
      zero_add_n one_isNatural, th52] at h55
  have hunion : TREES_1.elementaryTree (∅ : TarskiSet.{u}) ∪ TREES_1.elementaryTree FUNCT_3.one =
      TREES_1.elementaryTree FUNCT_3.one := by
    refine XBOOLE_1.th12 (fun x hx => ?_)
    rw [TREES_1.th29] at hx; rw [(TARSKI.def1 ∅ x).mp hx]
    exact TREES_1.th22 (TREES_1.elementaryTree_isTree one_isNatural)
  rw [hunion] at h55
  exact h55

/-- `TREES_3:59`: `tree(T1, T2) = (elementary_tree 2 with-replacement (<*0*>, T1)) with-replacement (<*1*>, T2)`. -/
theorem th59 {T1 T2 : TarskiSet.{u}} (h1 : TREES_1.isTree T1) (h2 : TREES_1.isTree T2) :
    treePair T1 T2 =
      TREES_1.withReplacement
        (TREES_1.withReplacement (TREES_1.elementaryTree XCMPLX_1.two) (FINSEQ_1.singletonSeq ∅) T1)
        (FINSEQ_1.singletonSeq FUNCT_3.one) T2 := by
  have h57a := th57 FINSEQ_1.empty_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence (TREES_1.elementaryTree ∅))
    empty_isYielding.1 (th28.mpr (TREES_1.elementaryTree_isTree zero_isNatural)) h1 (TREES_1.elementaryTree_isTree zero_isNatural)
  rw [concat_empty_l (FINSEQ_1.singletonSeq_isFinSequence T1),
      concat_empty_l (FINSEQ_1.singletonSeq_isFinSequence (TREES_1.elementaryTree ∅)),
      FINSEQ_1.len_empty] at h57a
  have h2eq : FINSEQ_1.concat (FINSEQ_1.singletonSeq (TREES_1.elementaryTree ∅))
      (FINSEQ_1.singletonSeq (TREES_1.elementaryTree ∅)) =
      FINSEQ_2.constSeq XCMPLX_1.two (TREES_1.elementaryTree ∅) := by
    have h60 := FINSEQ_2.th60 one_isNatural (TREES_1.elementaryTree ∅)
    rw [FINSEQ_2.th59] at h60
    rw [two_eq_one_add_one]; exact h60.symm
  rw [h2eq, ← th54 two_isNatural] at h57a
  have h57b := th57 (FINSEQ_1.singletonSeq_isFinSequence T1) FINSEQ_1.empty_isFinSequence
    (th28.mpr h1) empty_isYielding.1 h2 (TREES_1.elementaryTree_isTree zero_isNatural)
  rw [concat_empty_r (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence T1) (FINSEQ_1.singletonSeq_isFinSequence T2)),
      concat_empty_r (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence T1) (FINSEQ_1.singletonSeq_isFinSequence (TREES_1.elementaryTree ∅))),
      FINSEQ_1.len_singletonSeq] at h57b
  rw [treePair, FINSEQ_1.pairSeq, h57b, h57a]


private theorem elementaryTree_isFinite {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSET_1.isFinite (TREES_1.elementaryTree n) := by
  refine NAT_1.sch_Ind (P := fun k => FINSET_1.isFinite (TREES_1.elementaryTree k)) ?_ ?_ n hn
  · rw [TREES_1.th29]; exact FINSET_1.singleton_isFinite ∅
  · intro k hk ih
    have hsub : TREES_1.elementaryTree (k +ᶜ FUNCT_3.one) ⊆
        TREES_1.elementaryTree k ∪ TARSKI.singleton (FINSEQ_1.singletonSeq k) := by
      intro x hx
      rcases TREES_1.th30 hx with rfl | ⟨m, hm, hlt, rfl⟩
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (TREES_1.th22 (TREES_1.elementaryTree_isTree hk)))
      · have hle : m ≤ᵉ k := (NAT_1.th13 hm hk).mp hlt
        by_cases hmk : m = k
        · subst hmk; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (TREES_1.th28 hm ⟨hle, hmk⟩))
    exact FINSET_1.th1 hsub (FINSET_1.th2 ih (FINSET_1.singleton_isFinite _))

private theorem withReplacement_isFinite {T p S : TarskiSet.{u}}
    (hT : TREES_1.isTree T) (hp : p ∈ T) (hS : TREES_1.isTree S)
    (hTf : FINSET_1.isFinite T) (hSf : FINSET_1.isFinite S) :
    FINSET_1.isFinite (TREES_1.withReplacement T p S) := by
  obtain ⟨f, hff, hfdom, hfapp⟩ := FUNCT_1.sch_Lambda S (fun r => FINSEQ_1.concat p r)
  have hrng_fin : FINSET_1.isFinite (RELAT_1.rng f) :=
    FINSET_1.th8 hff (hfdom.symm ▸ hSf)
  have hsub : TREES_1.withReplacement T p S ⊆ T ∪ RELAT_1.rng f := by
    intro q hq
    rcases (TREES_1.def9 hT hp hS).mp hq with ⟨hqT, _⟩ | ⟨r, hrS, rfl⟩
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hqT)
    · refine (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((FUNCT_1.def3 hff.2).mpr ⟨r, hfdom.symm ▸ hrS, ?_⟩))
      exact (hfapp r hrS).symm
  exact FINSET_1.th1 hsub (FINSET_1.th2 hTf hrng_fin)

/-- Registration: `tree(p)` is finite for a `FinTree-yielding` FinSequence `p`. -/
theorem treeSeq_isFinite {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hft : isFinTreeYielding p) :
    FINSET_1.isFinite (treeSeq p) := by
  -- Induction on len p via NAT_1.sch_Ind
  have hmain : ∀ n : TarskiSet.{u}, ORDINAL1.isNatural n →
      ∀ q, FINSEQ_1.isFinSequence q → isFinTreeYielding q → FINSEQ_1.len q = n →
        FINSET_1.isFinite (treeSeq q) := by
    intro n hn
    refine NAT_1.sch_Ind (P := fun k => ∀ q, FINSEQ_1.isFinSequence q → isFinTreeYielding q →
      FINSEQ_1.len q = k → FINSET_1.isFinite (treeSeq q)) ?_ ?_ n hn
    · intro q hq _ hlen0
      rw [eq_empty_of_len_zero hq hlen0, th52, TREES_1.th29]
      exact FINSET_1.singleton_isFinite ∅
    · intro k hk ih q hq hqft hqlen
      -- Split q = q' ^ <*T*>
      obtain ⟨q', hq'fs, hq'len, hq'app⟩ :=
        finseq_lambda (k := k) hk (fun j => FUNCT_1.apply q j)
      let T := FUNCT_1.apply q (k +ᶜ FUNCT_3.one)
      have hqeq : q = FINSEQ_1.concat q' (FINSEQ_1.singletonSeq T) := by
        have hcfs := FINSEQ_1.concat_isFinSequence hq'fs (FINSEQ_1.singletonSeq_isFinSequence T)
        have hclen : FINSEQ_1.len (FINSEQ_1.concat q' (FINSEQ_1.singletonSeq T)) = FINSEQ_1.len q := by
          rw [FINSEQ_1.th22 hq'fs (FINSEQ_1.singletonSeq_isFinSequence T), FINSEQ_1.len_singletonSeq, hq'len, hqlen]
        refine FINSEQ_1.th14 hq hcfs hclen.symm fun j hj hj1 hjlen => ?_
        rw [hqlen] at hjlen
        by_cases hjk : j = k +ᶜ FUNCT_3.one
        · subst hjk
          have h42 := FINSEQ_1.th42 hq'fs T
          rw [hq'len] at h42; exact h42.symm
        · have hjle : j ≤ᵉ k := by
            have hlt : j <ᵉ k +ᶜ FUNCT_3.one := ⟨hjlen, hjk⟩
            exact (XREAL_1.th6 (nat_isReal hj) (nat_isReal hk) (nat_isReal one_isNatural)).mpr
              ((nat_lt_iff_add_one_le hj (NAT_1.add_isNatural hk one_isNatural)).mp hlt)
          have hjseg : j ∈ FINSEQ_1.Seg k := (FINSEQ_1.th1 hj).mpr ⟨hj1, hjle⟩
          have hjdom : j ∈ RELAT_1.dom q' := by rw [← FINSEQ_1.def3 hq'fs, hq'len]; exact hjseg
          rw [def7_left hq'fs (FINSEQ_1.singletonSeq_isFinSequence T) hjdom, hq'app j hjseg]
      rw [hqeq] at hqft
      obtain ⟨hq'ft, hTft⟩ := (th26 hq'fs (FINSEQ_1.singletonSeq_isFinSequence T)).mpr hqft
      obtain ⟨hTf, hTt⟩ := th29.mp hTft
      have hq'fin : FINSET_1.isFinite (treeSeq q') := ih q' hq'fs hq'ft hq'len
      have helem_fin : FINSET_1.isFinite (TREES_1.elementaryTree (FINSEQ_1.len q' +ᶜ FUNCT_3.one)) :=
        elementaryTree_isFinite (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hq'fs) one_isNatural)
      have hU_fin : FINSET_1.isFinite (treeSeq q' ∪ TREES_1.elementaryTree (FINSEQ_1.len q' +ᶜ FUNCT_3.one)) :=
        FINSET_1.th2 hq'fin helem_fin
      have hU_t := TREES_1.th24 (treeSeq_isTree hq'fs (isFinTreeYielding_isTreeYielding hq'ft))
        (TREES_1.elementaryTree_isTree (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hq'fs) one_isNatural))
      have hsn_in : FINSEQ_1.singletonSeq (FINSEQ_1.len q') ∈
          treeSeq q' ∪ TREES_1.elementaryTree (FINSEQ_1.len q' +ᶜ FUNCT_3.one) :=
        (XBOOLE_0.def3 _ _ _).mpr (Or.inr (TREES_1.th28 (FINSEQ_1.len_isNatural hq'fs)
          ((nat_lt_iff_add_one_le (FINSEQ_1.len_isNatural hq'fs) (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hq'fs) one_isNatural)).mpr
            (le_refl_n (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hq'fs) one_isNatural)))))
      rw [hqeq, th55 hq'fs (isFinTreeYielding_isTreeYielding hq'ft) hTt]
      exact withReplacement_isFinite hU_t hsn_in hTt hU_fin hTf
  exact hmain (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hp) p hp hft rfl

/-- Registration: `^T` is finite for a finite Tree `T`. -/
theorem hatTree_isFinite {T : TarskiSet.{u}} (hTf : FINSET_1.isFinite T) (hT : TREES_1.isTree T) :
    FINSET_1.isFinite (hatTree T) :=
  treeSeq_isFinite (FINSEQ_1.singletonSeq_isFinSequence T) (th29.mpr ⟨hTf, hT⟩)

/-- Registration: `tree(T1, T2)` is finite for finite Trees `T1, T2`. -/
theorem treePair_isFinite {T1 T2 : TarskiSet.{u}}
    (h1f : FINSET_1.isFinite T1) (h1 : TREES_1.isTree T1)
    (h2f : FINSET_1.isFinite T2) (h2 : TREES_1.isTree T2) :
    FINSET_1.isFinite (treePair T1 T2) :=
  treeSeq_isFinite (FINSEQ_1.pairSeq_isFinSequence T1 T2) (th32.mpr ⟨⟨h1f, h1⟩, ⟨h2f, h2⟩⟩)

/-- `TREES_3:60`. -/
theorem th60 {T x : TarskiSet.{u}} (hT : TREES_1.isTree T) :
    x ∈ hatTree T ↔ x = ∅ ∨ ∃ p, p ∈ T ∧ x = FINSEQ_1.concat (FINSEQ_1.singletonSeq ∅) p := by
  rw [hatTree, def15 (FINSEQ_1.singletonSeq_isFinSequence T) (th28.mpr hT), FINSEQ_1.len_singletonSeq]
  constructor
  · rintro (rfl | ⟨n, q, hn, hlt, hq, rfl⟩)
    · exact Or.inl rfl
    · have hn0 : n = ∅ := by
        have hlt' : n <ᵉ (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one := by rwa [zero_add_n one_isNatural]
        exact le_antisymm_n hn zero_isNatural ((NAT_1.th13 hn zero_isNatural).mp hlt') (NAT_1.nat_nonneg hn)
      subst hn0; rw [zero_add_n one_isNatural, (FINSEQ_1.def8 T).2] at hq
      exact Or.inr ⟨q, hq, rfl⟩
  · rintro (rfl | ⟨p, hp, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨∅, p, zero_isNatural, zero_lt_one, by rw [zero_add_n one_isNatural, (FINSEQ_1.def8 T).2]; exact hp, rfl⟩

/-- `TREES_3:61`. -/
theorem th61 {T p : TarskiSet.{u}} (hT : TREES_1.isTree T) (hp : FINSEQ_1.isFinSequence p) :
    p ∈ T ↔ FINSEQ_1.concat (FINSEQ_1.singletonSeq ∅) p ∈ hatTree T := by
  rw [th60 hT]
  refine ⟨fun h => Or.inr ⟨p, h, rfl⟩, ?_⟩
  rintro (h0 | ⟨q, hq, heq⟩)
  · exact (singleton_concat_ne_empty hp h0).elim
  · rw [(singleton_concat_inj hp (tree_elem_isFinSeqOf hT hq).1 heq).2]; exact hq

/-- `TREES_3:62`: `elementary_tree 1 ⊆ ^T`. -/
theorem th62 {T : TarskiSet.{u}} (hT : TREES_1.isTree T) :
    TREES_1.elementaryTree FUNCT_3.one ⊆ hatTree T := by
  rw [← FINSEQ_1.len_singletonSeq T]
  exact th53 (FINSEQ_1.singletonSeq_isFinSequence T) (th28.mpr hT)

/-- `TREES_3:63`: `T1 ⊆ T2 → ^T1 ⊆ ^T2`. -/
theorem th63 {T1 T2 : TarskiSet.{u}} (h1 : TREES_1.isTree T1) (h2 : TREES_1.isTree T2) (hsub : T1 ⊆ T2) :
    hatTree T1 ⊆ hatTree T2 := fun x hx => by
  rcases (th60 h1).mp hx with rfl | ⟨p, hp, rfl⟩
  · exact (th60 h2).mpr (Or.inl rfl)
  · exact (th60 h2).mpr (Or.inr ⟨p, hsub p hp, rfl⟩)

/-- `TREES_3:64`: `^T1 = ^T2 → T1 = T2`. -/
theorem th64 {T1 T2 : TarskiSet.{u}} (h1 : TREES_1.isTree T1) (h2 : TREES_1.isTree T2)
    (heq : hatTree T1 = hatTree T2) : T1 = T2 := by
  have hs := th50 (FINSEQ_1.singletonSeq_isFinSequence T1) (FINSEQ_1.singletonSeq_isFinSequence T2)
    (th28.mpr h1) (th28.mpr h2) heq
  have ha := (FINSEQ_1.def8 T1).2; rw [hs] at ha; exact ha.symm.trans (FINSEQ_1.def8 T2).2

/-- `TREES_3:65`: `(^T)|<*0*> = T`. -/
theorem th65 {T : TarskiSet.{u}} (hT : TREES_1.isTree T) :
    TREES_1.subtree (hatTree T) (FINSEQ_1.singletonSeq ∅) = T := by
  have h := (th49 (FINSEQ_1.singletonSeq_isFinSequence T) (th28.mpr hT)).2 ∅ zero_isNatural
    (by rw [FINSEQ_1.len_singletonSeq]; exact zero_lt_one)
  rwa [zero_add_n one_isNatural, (FINSEQ_1.def8 T).2] at h

/-- `TREES_3:66`: `^T1 with-replacement (<*0*>, T2) = ^T2`. -/
theorem th66 {T1 T2 : TarskiSet.{u}} (h1 : TREES_1.isTree T1) (h2 : TREES_1.isTree T2) :
    TREES_1.withReplacement (hatTree T1) (FINSEQ_1.singletonSeq ∅) T2 = hatTree T2 := by
  have h57 := th57 FINSEQ_1.empty_isFinSequence FINSEQ_1.empty_isFinSequence
    empty_isYielding.1 empty_isYielding.1 h2 h1
  rw [concat_empty_l (FINSEQ_1.singletonSeq_isFinSequence T2),
      concat_empty_l (FINSEQ_1.singletonSeq_isFinSequence T1),
      concat_empty_r (FINSEQ_1.singletonSeq_isFinSequence T2),
      concat_empty_r (FINSEQ_1.singletonSeq_isFinSequence T1),
      FINSEQ_1.len_empty] at h57
  exact h57.symm

/-- `TREES_3:67`: `^(elementary_tree 0) = elementary_tree 1`. -/
theorem th67 : hatTree (TREES_1.elementaryTree (∅ : TarskiSet.{u})) = TREES_1.elementaryTree FUNCT_3.one := by
  rw [hatTree, ← FINSEQ_2.th59, ← th54 one_isNatural]

/-- `TREES_3:68`. -/
theorem th68 {T1 T2 x : TarskiSet.{u}} (h1 : TREES_1.isTree T1) (h2 : TREES_1.isTree T2) :
    x ∈ treePair T1 T2 ↔
      x = ∅ ∨ ∃ p, (p ∈ T1 ∧ x = FINSEQ_1.concat (FINSEQ_1.singletonSeq ∅) p) ∨
                   (p ∈ T2 ∧ x = FINSEQ_1.concat (FINSEQ_1.singletonSeq FUNCT_3.one) p) := by
  have hfs := FINSEQ_1.pairSeq_isFinSequence T1 T2
  have hty := th31.mpr ⟨h1, h2⟩
  have hlen : FINSEQ_1.len (FINSEQ_1.pairSeq T1 T2) = XCMPLX_1.two := by
    rw [FINSEQ_1.pairSeq, FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence T1) (FINSEQ_1.singletonSeq_isFinSequence T2),
        FINSEQ_1.len_singletonSeq, FINSEQ_1.len_singletonSeq, two_eq_one_add_one]
  have happ1 : FUNCT_1.apply (FINSEQ_1.pairSeq T1 T2) FUNCT_3.one = T1 := by
    have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq T1) := by
      rw [(FINSEQ_1.def8 T1).1]; exact (FINSEQ_1.th1 one_isNatural).mpr ⟨le_refl_n one_isNatural, le_refl_n one_isNatural⟩
    rw [FINSEQ_1.pairSeq, def7_left (FINSEQ_1.singletonSeq_isFinSequence T1) (FINSEQ_1.singletonSeq_isFinSequence T2) h1d,
        (FINSEQ_1.def8 T1).2]
  have happ2 : FUNCT_1.apply (FINSEQ_1.pairSeq T1 T2) XCMPLX_1.two = T2 := by
    rw [FINSEQ_1.pairSeq, two_eq_one_add_one]
    have h42 := FINSEQ_1.th42 (FINSEQ_1.singletonSeq_isFinSequence T1) T2
    rwa [FINSEQ_1.len_singletonSeq] at h42
  rw [treePair, def15 hfs hty, hlen]
  constructor
  · rintro (rfl | ⟨n, q, hn, hlt, hq, rfl⟩)
    · exact Or.inl rfl
    · by_cases hn0 : n = ∅
      · subst hn0; rw [zero_add_n one_isNatural, happ1] at hq
        exact Or.inr ⟨q, Or.inl ⟨hq, rfl⟩⟩
      · have hn1 : n = FUNCT_3.one := by
          have h1le : FUNCT_3.one ≤ᵉ n := by
            have := (nat_lt_iff_add_one_le zero_isNatural hn).mp ⟨NAT_1.nat_nonneg hn, Ne.symm hn0⟩
            rwa [zero_add_n one_isNatural] at this
          have hle1 : n ≤ᵉ FUNCT_3.one := by
            have h := (nat_lt_iff_add_one_le hn two_isNatural).mp hlt
            rw [two_eq_one_add_one] at h
            exact (XREAL_1.th6 (nat_isReal hn) (nat_isReal one_isNatural) (nat_isReal one_isNatural)).mpr h
          exact le_antisymm_n hn one_isNatural hle1 h1le
        subst hn1; rw [← two_eq_one_add_one, happ2] at hq
        exact Or.inr ⟨q, Or.inr ⟨hq, rfl⟩⟩
  · rintro (rfl | ⟨p, ⟨hp, rfl⟩ | ⟨hp, rfl⟩⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨∅, p, zero_isNatural, zero_lt_two, by rw [zero_add_n one_isNatural, happ1]; exact hp, rfl⟩
    · exact Or.inr ⟨FUNCT_3.one, p, one_isNatural, one_lt_two, by rw [← two_eq_one_add_one, happ2]; exact hp, rfl⟩

/-- `TREES_3:69`: `p ∈ T1 ↔ <*0*> ^ p ∈ tree(T1, T2)`. -/
theorem th69 {T1 T2 p : TarskiSet.{u}} (h1 : TREES_1.isTree T1) (h2 : TREES_1.isTree T2)
    (hp : FINSEQ_1.isFinSequence p) :
    p ∈ T1 ↔ FINSEQ_1.concat (FINSEQ_1.singletonSeq ∅) p ∈ treePair T1 T2 := by
  rw [th68 h1 h2]
  refine ⟨fun h => Or.inr ⟨p, Or.inl ⟨h, rfl⟩⟩, ?_⟩
  rintro (h0 | ⟨q, ⟨hq, heq⟩ | ⟨hq, heq⟩⟩)
  · exact (singleton_concat_ne_empty hp h0).elim
  · rw [(singleton_concat_inj hp (tree_elem_isFinSeqOf h1 hq).1 heq).2]; exact hq
  · exact (one_ne_zero (singleton_concat_inj hp (tree_elem_isFinSeqOf h2 hq).1 heq).1.symm).elim

/-- `TREES_3:70`: `p ∈ T2 ↔ <*1*> ^ p ∈ tree(T1, T2)`. -/
theorem th70 {T1 T2 p : TarskiSet.{u}} (h1 : TREES_1.isTree T1) (h2 : TREES_1.isTree T2)
    (hp : FINSEQ_1.isFinSequence p) :
    p ∈ T2 ↔ FINSEQ_1.concat (FINSEQ_1.singletonSeq FUNCT_3.one) p ∈ treePair T1 T2 := by
  rw [th68 h1 h2]
  refine ⟨fun h => Or.inr ⟨p, Or.inr ⟨h, rfl⟩⟩, ?_⟩
  rintro (h0 | ⟨q, ⟨hq, heq⟩ | ⟨hq, heq⟩⟩)
  · exact (singleton_concat_ne_empty hp h0).elim
  · exact (one_ne_zero (singleton_concat_inj hp (tree_elem_isFinSeqOf h1 hq).1 heq).1).elim
  · rw [(singleton_concat_inj hp (tree_elem_isFinSeqOf h2 hq).1 heq).2]; exact hq

/-- `TREES_3:71`: `elementary_tree 2 ⊆ tree(T1, T2)`. -/
theorem th71 {T1 T2 : TarskiSet.{u}} (h1 : TREES_1.isTree T1) (h2 : TREES_1.isTree T2) :
    TREES_1.elementaryTree XCMPLX_1.two ⊆ treePair T1 T2 := by
  have hlen : FINSEQ_1.len (FINSEQ_1.pairSeq T1 T2) = XCMPLX_1.two := by
    rw [FINSEQ_1.pairSeq, FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence T1) (FINSEQ_1.singletonSeq_isFinSequence T2),
        FINSEQ_1.len_singletonSeq, FINSEQ_1.len_singletonSeq, two_eq_one_add_one]
  rw [← hlen]; exact th53 (FINSEQ_1.pairSeq_isFinSequence T1 T2) (th31.mpr ⟨h1, h2⟩)

/-- `TREES_3:72`: `T1 ⊆ W1 ∧ T2 ⊆ W2 → tree(T1, T2) ⊆ tree(W1, W2)`. -/
theorem th72 {T1 T2 W1 W2 : TarskiSet.{u}} (hT1 : TREES_1.isTree T1) (hT2 : TREES_1.isTree T2)
    (hW1 : TREES_1.isTree W1) (hW2 : TREES_1.isTree W2) (h1 : T1 ⊆ W1) (h2 : T2 ⊆ W2) :
    treePair T1 T2 ⊆ treePair W1 W2 := fun x hx => by
  rcases (th68 hT1 hT2).mp hx with rfl | ⟨p, ⟨hp, rfl⟩ | ⟨hp, rfl⟩⟩
  · exact (th68 hW1 hW2).mpr (Or.inl rfl)
  · exact (th68 hW1 hW2).mpr (Or.inr ⟨p, Or.inl ⟨h1 p hp, rfl⟩⟩)
  · exact (th68 hW1 hW2).mpr (Or.inr ⟨p, Or.inr ⟨h2 p hp, rfl⟩⟩)

/-- `TREES_3:73`: `tree(T1, T2) = tree(W1, W2) → T1 = W1 ∧ T2 = W2`. -/
theorem th73 {T1 T2 W1 W2 : TarskiSet.{u}} (hT1 : TREES_1.isTree T1) (hT2 : TREES_1.isTree T2)
    (hW1 : TREES_1.isTree W1) (hW2 : TREES_1.isTree W2) (heq : treePair T1 T2 = treePair W1 W2) :
    T1 = W1 ∧ T2 = W2 := by
  have hp := th50 (FINSEQ_1.pairSeq_isFinSequence T1 T2) (FINSEQ_1.pairSeq_isFinSequence W1 W2)
    (th31.mpr ⟨hT1, hT2⟩) (th31.mpr ⟨hW1, hW2⟩) heq
  have happ1 : ∀ A B : TarskiSet.{u}, FUNCT_1.apply (FINSEQ_1.pairSeq A B) FUNCT_3.one = A := fun A B => by
    have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq A) := by
      rw [(FINSEQ_1.def8 A).1]; exact (FINSEQ_1.th1 one_isNatural).mpr ⟨le_refl_n one_isNatural, le_refl_n one_isNatural⟩
    rw [FINSEQ_1.pairSeq, def7_left (FINSEQ_1.singletonSeq_isFinSequence A) (FINSEQ_1.singletonSeq_isFinSequence B) h1d, (FINSEQ_1.def8 A).2]
  have happ2 : ∀ A B : TarskiSet.{u}, FUNCT_1.apply (FINSEQ_1.pairSeq A B) XCMPLX_1.two = B := fun A B => by
    rw [FINSEQ_1.pairSeq, two_eq_one_add_one]
    have h42 := FINSEQ_1.th42 (FINSEQ_1.singletonSeq_isFinSequence A) B
    rwa [FINSEQ_1.len_singletonSeq] at h42
  exact ⟨by rw [← happ1 T1 T2, hp, happ1 W1 W2], by rw [← happ2 T1 T2, hp, happ2 W1 W2]⟩

/-- `TREES_3:74`: `tree(T1, T2)|<*0*> = T1 ∧ tree(T1, T2)|<*1*> = T2`. -/
theorem th74 {T1 T2 : TarskiSet.{u}} (h1 : TREES_1.isTree T1) (h2 : TREES_1.isTree T2) :
    TREES_1.subtree (treePair T1 T2) (FINSEQ_1.singletonSeq ∅) = T1 ∧
    TREES_1.subtree (treePair T1 T2) (FINSEQ_1.singletonSeq FUNCT_3.one) = T2 := by
  have hfs := FINSEQ_1.pairSeq_isFinSequence T1 T2
  have hty := th31.mpr ⟨h1, h2⟩
  have hlen : FINSEQ_1.len (FINSEQ_1.pairSeq T1 T2) = XCMPLX_1.two := by
    rw [FINSEQ_1.pairSeq, FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence T1) (FINSEQ_1.singletonSeq_isFinSequence T2),
        FINSEQ_1.len_singletonSeq, FINSEQ_1.len_singletonSeq, two_eq_one_add_one]
  have h49 := (th49 hfs hty).2
  constructor
  · have h := h49 ∅ zero_isNatural (hlen.symm ▸ zero_lt_two)
    rw [zero_add_n one_isNatural] at h
    have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq T1) := by
      rw [(FINSEQ_1.def8 T1).1]; exact (FINSEQ_1.th1 one_isNatural).mpr ⟨le_refl_n one_isNatural, le_refl_n one_isNatural⟩
    rw [FINSEQ_1.pairSeq, def7_left (FINSEQ_1.singletonSeq_isFinSequence T1) (FINSEQ_1.singletonSeq_isFinSequence T2) h1d, (FINSEQ_1.def8 T1).2] at h
    exact h
  · have h := h49 FUNCT_3.one one_isNatural (hlen.symm ▸ one_lt_two)
    have h42 := FINSEQ_1.th42 (FINSEQ_1.singletonSeq_isFinSequence T1) T2
    rw [FINSEQ_1.len_singletonSeq] at h42
    rw [FINSEQ_1.pairSeq, h42] at h
    exact h

/-- `TREES_3:75`. -/
theorem th75 {T T1 T2 : TarskiSet.{u}} (hT : TREES_1.isTree T) (h1 : TREES_1.isTree T1) (h2 : TREES_1.isTree T2) :
    TREES_1.withReplacement (treePair T1 T2) (FINSEQ_1.singletonSeq ∅) T = treePair T T2 ∧
    TREES_1.withReplacement (treePair T1 T2) (FINSEQ_1.singletonSeq FUNCT_3.one) T = treePair T1 T := by
  constructor
  · have h := th57 FINSEQ_1.empty_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence T2)
      empty_isYielding.1 (th28.mpr h2) hT h1
    rw [concat_empty_l (FINSEQ_1.singletonSeq_isFinSequence T),
        concat_empty_l (FINSEQ_1.singletonSeq_isFinSequence T1), FINSEQ_1.len_empty] at h
    exact h.symm
  · have h := th57 (FINSEQ_1.singletonSeq_isFinSequence T1) FINSEQ_1.empty_isFinSequence
      (th28.mpr h1) empty_isYielding.1 hT h2
    rw [concat_empty_r (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence T1) (FINSEQ_1.singletonSeq_isFinSequence T)),
        concat_empty_r (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence T1) (FINSEQ_1.singletonSeq_isFinSequence T2)),
        FINSEQ_1.len_singletonSeq] at h
    exact h.symm

/-- `TREES_3:76`: `tree(elementary_tree 0, elementary_tree 0) = elementary_tree 2`. -/
theorem th76 : treePair (TREES_1.elementaryTree (∅ : TarskiSet.{u})) (TREES_1.elementaryTree ∅) =
    TREES_1.elementaryTree XCMPLX_1.two := by
  rw [treePair, FINSEQ_1.pairSeq]
  have h60 := FINSEQ_2.th60 one_isNatural (TREES_1.elementaryTree (∅ : TarskiSet.{u}))
  rw [FINSEQ_2.th59] at h60
  rw [← h60, ← two_eq_one_add_one, ← th54 two_isNatural]

/-- `TREES_3:77`: if every `t ∈ rng w` has `height t ≤ n`, then `height (tree w) ≤ n + 1`. -/
theorem th77 {w n : TarskiSet.{u}} (hw : FINSEQ_1.isFinSequence w) (hft : isFinTreeYielding w)
    (hn : ORDINAL1.isNatural n)
    (hbound : ∀ t, t ∈ RELAT_1.rng w → TREES_1.height t ≤ᵉ n) :
    TREES_1.height (treeSeq w) ≤ᵉ n +ᶜ FUNCT_3.one := by
  have hTw := treeSeq_isTree hw (isFinTreeYielding_isTreeYielding hft)
  have hTwf := treeSeq_isFinite hw hft
  obtain ⟨_, ⟨p, hp, hplen⟩, _⟩ := TREES_1.def12_spec hTw hTwf
  rw [← hplen]
  rcases (def15 hw (isFinTreeYielding_isTreeYielding hft) p).mp hp with rfl | ⟨k, q, hk, hlt, hq, rfl⟩
  · rw [FINSEQ_1.len_empty]; exact NAT_1.nat_nonneg (NAT_1.add_isNatural hn one_isNatural)
  · have hmem : FUNCT_1.apply w (k +ᶜ FUNCT_3.one) ∈ RELAT_1.rng w := (lm3 hw hk hlt).2
    obtain ⟨hTkf, hTk⟩ := hft _ hmem
    have hqfs := (tree_elem_isFinSeqOf hTk hq).1
    have hqle : FINSEQ_1.len q ≤ᵉ TREES_1.height (FUNCT_1.apply w (k +ᶜ FUNCT_3.one)) :=
      (TREES_1.def12_spec hTk hTkf).2.2 q hq
    have hqn : FINSEQ_1.len q ≤ᵉ n :=
      le_trans_n (FINSEQ_1.len_isNatural hqfs) (TREES_1.def12_spec hTk hTkf).1 hn hqle (hbound _ hmem)
    rw [FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence k) hqfs, FINSEQ_1.len_singletonSeq,
        XCMPLX_0.add_comm (XCMPLX_0.real_isComplex (nat_isReal one_isNatural))
                          (XCMPLX_0.real_isComplex (nat_isReal (FINSEQ_1.len_isNatural hqfs)))]
    exact (XREAL_1.th6 (nat_isReal (FINSEQ_1.len_isNatural hqfs)) (nat_isReal hn) (nat_isReal one_isNatural)).mp hqn

/-- `TREES_3:78`: for `t ∈ rng w`, `height t < height (tree w)`. -/
theorem th78 {w t : TarskiSet.{u}} (hw : FINSEQ_1.isFinSequence w) (hft : isFinTreeYielding w)
    (ht : t ∈ RELAT_1.rng w) :
    TREES_1.height t <ᵉ TREES_1.height (treeSeq w) := by
  have hTw := treeSeq_isTree hw (isFinTreeYielding_isTreeYielding hft)
  have hTwf := treeSeq_isFinite hw hft
  obtain ⟨htf, htt⟩ := hft t ht
  obtain ⟨i, hi_dom, rfl⟩ := (FUNCT_1.def3 hw.1.2).mp ht
  rw [← FINSEQ_1.def3 hw] at hi_dom
  have hiN := seg_isNatural hi_dom
  obtain ⟨hi1, hilen⟩ := (FINSEQ_1.th1 hiN).mp hi_dom
  obtain ⟨k, hkN, hik⟩ := NAT_1.th10 one_isNatural hiN hi1
  have hik' : i = k +ᶜ FUNCT_3.one := by
    rw [hik, XCMPLX_0.add_comm (XCMPLX_0.real_isComplex (nat_isReal one_isNatural))
                               (XCMPLX_0.real_isComplex (nat_isReal hkN))]
  have hklt : k <ᵉ FINSEQ_1.len w := (nat_lt_iff_add_one_le hkN (FINSEQ_1.len_isNatural hw)).mpr (hik' ▸ hilen)
  obtain ⟨hhtN, ⟨p, hp, hplen⟩, _⟩ := TREES_1.def12_spec htt htf
  have hpfs := (tree_elem_isFinSeqOf htt hp).1
  have hcat_in : FINSEQ_1.concat (FINSEQ_1.singletonSeq k) p ∈ treeSeq w :=
    (def15 hw (isFinTreeYielding_isTreeYielding hft) _).mpr (Or.inr ⟨k, p, hkN, hklt, hik' ▸ hp, rfl⟩)
  have hle : FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.singletonSeq k) p) ≤ᵉ TREES_1.height (treeSeq w) :=
    (TREES_1.def12_spec hTw hTwf).2.2 _ hcat_in
  rw [FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence k) hpfs, FINSEQ_1.len_singletonSeq, hplen,
      XCMPLX_0.add_comm (XCMPLX_0.real_isComplex (nat_isReal one_isNatural))
                        (XCMPLX_0.real_isComplex (nat_isReal hhtN))] at hle
  exact (nat_lt_iff_add_one_le hhtN (TREES_1.def12_spec hTw hTwf).1).mpr hle

/-- `TREES_3:79`: if `t ∈ rng w` has maximal height in `rng w`, then `height (tree w) = height t + 1`. -/
theorem th79 {w t : TarskiSet.{u}} (hw : FINSEQ_1.isFinSequence w) (hft : isFinTreeYielding w)
    (ht : t ∈ RELAT_1.rng w)
    (hmax : ∀ t', t' ∈ RELAT_1.rng w → TREES_1.height t' ≤ᵉ TREES_1.height t) :
    TREES_1.height (treeSeq w) = TREES_1.height t +ᶜ FUNCT_3.one := by
  obtain ⟨htf, htt⟩ := hft t ht
  have hhtN := (TREES_1.def12_spec htt htf).1
  have hTw := treeSeq_isTree hw (isFinTreeYielding_isTreeYielding hft)
  have hTwf := treeSeq_isFinite hw hft
  have hhwN := (TREES_1.def12_spec hTw hTwf).1
  have hle := th77 hw hft hhtN hmax
  have hge := (nat_lt_iff_add_one_le hhtN hhwN).mp (th78 hw hft ht)
  exact le_antisymm_n hhwN (NAT_1.add_isNatural hhtN one_isNatural) hle hge

/-- `TREES_3:80`: `height (^T) = height T + 1`. -/
theorem th80 {T : TarskiSet.{u}} (hTf : FINSET_1.isFinite T) (hT : TREES_1.isTree T) :
    TREES_1.height (hatTree T) = TREES_1.height T +ᶜ FUNCT_3.one := by
  refine th79 (FINSEQ_1.singletonSeq_isFinSequence T) (th29.mpr ⟨hTf, hT⟩)
    (by rw [rng_singletonSeq T]; exact (TARSKI.def1 T T).mpr rfl) fun t' ht' => ?_
  rw [rng_singletonSeq T] at ht'; rw [(TARSKI.def1 T t').mp ht']
  exact le_refl_n (TREES_1.def12_spec hT hTf).1

/-- `TREES_3:81`: `height (tree(T1, T2)) = max (height T1) (height T2) + 1`. -/
theorem th81 {T1 T2 : TarskiSet.{u}}
    (h1f : FINSET_1.isFinite T1) (h1 : TREES_1.isTree T1)
    (h2f : FINSET_1.isFinite T2) (h2 : TREES_1.isTree T2) :
    TREES_1.height (treePair T1 T2) =
      XXREAL_0.max (TREES_1.height T1) (TREES_1.height T2) +ᶜ FUNCT_3.one := by
  have hrng : RELAT_1.rng (FINSEQ_1.pairSeq T1 T2) = upair T1 T2 := by
    rw [FINSEQ_1.pairSeq, FINSEQ_1.th31 (FINSEQ_1.singletonSeq_isFinSequence T1) (FINSEQ_1.singletonSeq_isFinSequence T2),
        rng_singletonSeq T1, rng_singletonSeq T2]
    exact TARSKI.extensionality fun x => by
      rw [XBOOLE_0.def3, TARSKI.def1, TARSKI.def1, TARSKI.def2]
  have hh1N := (TREES_1.def12_spec h1 h1f).1
  have hh2N := (TREES_1.def12_spec h2 h2f).1
  rcases le_total_n hh1N hh2N with h12 | h21
  · have hmax_eq : XXREAL_0.max (TREES_1.height T1) (TREES_1.height T2) = TREES_1.height T2 :=
      by
      rw [XXREAL_0.def10]
      by_cases h21 : TREES_1.height T2 ≤ᵉ TREES_1.height T1
      · rw [ite_eq_left h21]; exact le_antisymm_n hh1N hh2N h12 h21
      · rw [ite_eq_right h21]
    rw [hmax_eq]
    refine th79 (FINSEQ_1.pairSeq_isFinSequence T1 T2) (th32.mpr ⟨⟨h1f, h1⟩, ⟨h2f, h2⟩⟩)
      (by rw [hrng]; exact (TARSKI.def2 T1 T2 T2).mpr (Or.inr rfl)) fun t' ht' => ?_
    rw [hrng] at ht'
    rcases (TARSKI.def2 T1 T2 t').mp ht' with rfl | rfl
    · exact h12
    · exact le_refl_n hh2N
  · have hmax_eq : XXREAL_0.max (TREES_1.height T1) (TREES_1.height T2) = TREES_1.height T1 :=
      by rw [XXREAL_0.def10, ite_eq_left h21]
    rw [hmax_eq]
    refine th79 (FINSEQ_1.pairSeq_isFinSequence T1 T2) (th32.mpr ⟨⟨h1f, h1⟩, ⟨h2f, h2⟩⟩)
      (by rw [hrng]; exact (TARSKI.def2 T1 T2 T1).mpr (Or.inl rfl)) fun t' ht' => ?_
    rw [hrng] at ht'
    rcases (TARSKI.def2 T1 T2 t').mp ht' with rfl | rfl
    · exact le_refl_n hh1N
    · exact h21


-- ============================================================================
-- Addendum: roots of a DTree-yielding FinSequence (Def18)
-- ============================================================================

/-- `TREES_3:def 18`: `roots p`, the FinSequence of root labels `(p.i).{}`. -/
noncomputable def roots (p : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (RELAT_1.dom p) (fun i => FUNCT_1.apply (FUNCT_1.apply p i) ∅))

theorem roots_isFinSequence {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    FINSEQ_1.isFinSequence (roots p) := by
  have hspec := Classical.choose_spec
    (FUNCT_1.sch_Lambda (RELAT_1.dom p) (fun i => FUNCT_1.apply (FUNCT_1.apply p i) ∅))
  exact ⟨hspec.1, FINSEQ_1.len p, FINSEQ_1.len_isNatural hp, by unfold roots; rw [hspec.2.1, ← FINSEQ_1.def3 hp]⟩

/-- `TREES_3:def 18` specification. -/
theorem def18 {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hdt : isDTreeYielding p) :
    FINSEQ_1.isFinSequence (roots p) ∧
    RELAT_1.dom (roots p) = RELAT_1.dom p ∧
    ∀ i, i ∈ RELAT_1.dom p →
      ∃ T, TREES_2.isDecoratedTree T ∧ T = FUNCT_1.apply p i ∧
        FUNCT_1.apply (roots p) i = FUNCT_1.apply T ∅ := by
  have hspec := Classical.choose_spec
    (FUNCT_1.sch_Lambda (RELAT_1.dom p) (fun i => FUNCT_1.apply (FUNCT_1.apply p i) ∅))
  refine ⟨roots_isFinSequence hp, hspec.2.1, fun i hi => ?_⟩
  exact ⟨FUNCT_1.apply p i, (th24 hp.1).mp hdt i hi, rfl, hspec.2.2 i hi⟩

end TREES_3
