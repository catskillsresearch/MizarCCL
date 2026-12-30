module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_5
public import MizarCCL.FUNCT_6
public import MizarCCL.ORDINAL1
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
public import MizarCCL.TREES_1
public import MizarCCL.TREES_2
public import MizarCCL.TREES_3

/-!
# MML Article `TREES_4` (index 119)

Translation of MML article `TREES_4` ("Joining of Decorated Trees",
by Grzegorz Bancerek).

Contents:
- Definitions `Def1`–`Def7`: `Node of T`, `root-tree x`, `x-flat_tree(p)`,
  `x-tree(p)`, `x-tree T`, `x-tree(T1, T2)`, `(T, x) <- T'`;
- Scheme `ExpandTree`;
- Redefinitions and cluster registrations;
- Theorems `th1`–`th32` (0 canceled).
-/

@[expose] public section

namespace TREES_4

open TARSKI (pair upair)

local infixl:65 " +ᶜ " => XCMPLX_0.add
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

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨NAT_1.nat_nonneg one_isNatural, Ne.symm one_ne_zero⟩

private theorem add_zero_n {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n +ᶜ (∅ : TarskiSet.{u}) = n := by
  rw [← XXREAL_3.extAdd_real (nat_isReal hn) zero_isReal, XXREAL_3.th4 (nat_isExtReal hn)]

private theorem zero_add_n {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    (∅ : TarskiSet.{u}) +ᶜ n = n := by
  rw [XCMPLX_0.add_comm (rc zero_isReal) (rc (nat_isReal hn)), add_zero_n hn]

private theorem nat_one_le_of_ne_zero {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hk0 : k ≠ ∅) :
    FUNCT_3.one ≤ᵉ k := by
  by_cases hk1 : k = FUNCT_3.one
  · rw [hk1]; exact le_refl_n one_isNatural
  · rcases le_total_n one_isNatural hk with h | h
    · exact h
    · exfalso
      have hklt : k <ᵉ (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one := by rw [zero_add_n one_isNatural]; exact ⟨h, hk1⟩
      exact hk0 (le_antisymm_n hk zero_isNatural ((NAT_1.th13 hk zero_isNatural).mp hklt) (NAT_1.nat_nonneg hk))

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
    have hlt1 := XREAL_1.th29 one_isReal (nat_isReal ha) zero_lt_one
    exact ⟨le_trans_n ha (NAT_1.add_isNatural ha one_isNatural) hb hlt1.1 hle,
           fun heq => hlt1.2 (le_antisymm_n ha (NAT_1.add_isNatural ha one_isNatural) hlt1.1 (heq ▸ hle))⟩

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

private theorem singleton_inj {a b : TarskiSet.{u}}
    (h : FINSEQ_1.singletonSeq a = FINSEQ_1.singletonSeq b) : a = b := by
  have ha := (FINSEQ_1.def8 a).2; rw [h] at ha; exact ha.symm.trans (FINSEQ_1.def8 b).2

private theorem singleton_ne_empty (a : TarskiSet.{u}) : FINSEQ_1.singletonSeq a ≠ ∅ :=
  FINSEQ_1.singletonSeq_nonempty a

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
    have hL := (FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence n) hp).2.1 FUNCT_3.one h1n
    have hR := (FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence m) hq).2.1 FUNCT_3.one h1m
    rw [(FINSEQ_1.def8 n).2] at hL; rw [(FINSEQ_1.def8 m).2] at hR; rw [← hL, ← hR, heq]
  subst hnm
  exact ⟨rfl, FINSEQ_1.th33 hp hq (FINSEQ_1.singletonSeq_isFinSequence n) (Or.inr heq)⟩

private theorem singleton_concat_ne_empty {n p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    FINSEQ_1.concat (FINSEQ_1.singletonSeq n) p ≠ ∅ := by
  intro h
  have hlen := FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence n) hp
  rw [h, FINSEQ_1.len_empty, FINSEQ_1.len_singletonSeq] at hlen
  have h1 : FUNCT_3.one ≤ᵉ (∅ : TarskiSet.{u}) := by
    rw [hlen]; exact NAT_1.th11 one_isNatural (FINSEQ_1.len_isNatural hp)
  exact zero_lt_one.2 (le_antisymm_n zero_isNatural one_isNatural zero_lt_one.1 h1)

private theorem tree_elem_isFinSeqOf {T x : TarskiSet.{u}} (hT : TREES_1.isTree T) (hx : x ∈ T) :
    FINSEQ_1.isFinSequenceOf ORDINAL1.omega x :=
  (FINSEQ_1.def11 ORDINAL1.omega x).mp (hT.1.1 x hx)

private theorem lm2 {p n : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hn : ORDINAL1.isNatural n) (hlt : n <ᵉ FINSEQ_1.len p) :
    n +ᶜ FUNCT_3.one ∈ RELAT_1.dom p ∧ FUNCT_1.apply p (n +ᶜ FUNCT_3.one) ∈ RELAT_1.rng p := by
  have h1le : FUNCT_3.one ≤ᵉ n +ᶜ FUNCT_3.one := by
    have h := NAT_1.th11 one_isNatural hn
    rwa [XCMPLX_0.add_comm (rc one_isReal) (rc (nat_isReal hn))] at h
  have hle := (nat_lt_iff_add_one_le hn (FINSEQ_1.len_isNatural hp)).mp hlt
  have hdom : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := by
    rw [← FINSEQ_1.def3 hp]
    exact (FINSEQ_1.th1 (NAT_1.add_isNatural hn one_isNatural)).mpr ⟨h1le, hle⟩
  exact ⟨hdom, (FUNCT_1.def3 hp.1.2).mpr ⟨n +ᶜ FUNCT_3.one, hdom, rfl⟩⟩

private theorem concat_isFinSeqOf_nat {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequenceOf ORDINAL1.omega p) (hq : FINSEQ_1.isFinSequenceOf ORDINAL1.omega q) :
    FINSEQ_1.isFinSequenceOf ORDINAL1.omega (FINSEQ_1.concat p q) :=
  ⟨FINSEQ_1.concat_isFinSequence hp.1 hq.1,
   by rw [FINSEQ_1.th31 hp.1 hq.1]; exact XBOOLE_1.th8 hp.2 hq.2⟩

private theorem pairSeq_len (x y : TarskiSet.{u}) :
    FINSEQ_1.len (FINSEQ_1.pairSeq x y) = XCMPLX_1.two := by
  rw [FINSEQ_1.pairSeq, FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence x) (FINSEQ_1.singletonSeq_isFinSequence y),
      FINSEQ_1.len_singletonSeq, FINSEQ_1.len_singletonSeq, two_eq_one_add_one]

private theorem pairSeq_apply1 (x y : TarskiSet.{u}) :
    FUNCT_1.apply (FINSEQ_1.pairSeq x y) FUNCT_3.one = x := by
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq x) := by
    rw [(FINSEQ_1.def8 x).1]; exact (FINSEQ_1.th1 one_isNatural).mpr ⟨le_refl_n one_isNatural, le_refl_n one_isNatural⟩
  rw [FINSEQ_1.pairSeq, (FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence x) (FINSEQ_1.singletonSeq_isFinSequence y)).2.1 FUNCT_3.one h1d,
      (FINSEQ_1.def8 x).2]

private theorem pairSeq_apply2 (x y : TarskiSet.{u}) :
    FUNCT_1.apply (FINSEQ_1.pairSeq x y) XCMPLX_1.two = y := by
  rw [FINSEQ_1.pairSeq, two_eq_one_add_one]
  have h42 := FINSEQ_1.th42 (FINSEQ_1.singletonSeq_isFinSequence x) y
  rwa [FINSEQ_1.len_singletonSeq] at h42


attribute [local instance] Classical.propDecidable

private theorem prefixes_comparable {u q w : TarskiSet.{u}}
    (hu : FINSEQ_1.isFinSequence u) (hq : FINSEQ_1.isFinSequence q) (hw : FINSEQ_1.isFinSequence w)
    (huw : u ⊆ w) (hqw : q ⊆ w) : u ⊆ q ∨ q ⊆ u := by
  have sub_of_len : ∀ a b : TarskiSet.{u}, FINSEQ_1.isFinSequence a → FINSEQ_1.isFinSequence b →
      a ⊆ w → b ⊆ w → FINSEQ_1.len a ≤ᵉ FINSEQ_1.len b → a ⊆ b := by
    intro a b ha hb haw hbw hlen z hz
    obtain ⟨k, v, rfl⟩ := ha.1.1 z hz
    obtain ⟨hk, hkv⟩ := (FUNCT_1.th1 ha.1.2).mp hz
    have hk_seg : k ∈ FINSEQ_1.Seg (FINSEQ_1.len a) := (FINSEQ_1.def3 ha).symm ▸ hk
    have hkN := seg_isNatural hk_seg
    obtain ⟨hk1, hka⟩ := (FINSEQ_1.th1 hkN).mp hk_seg
    have hkb : k ∈ RELAT_1.dom b := by
      rw [← FINSEQ_1.def3 hb]
      exact (FINSEQ_1.th1 hkN).mpr ⟨hk1, le_trans_n hkN (FINSEQ_1.len_isNatural ha) (FINSEQ_1.len_isNatural hb) hka hlen⟩
    have hw_a := (FUNCT_1.th1 hw.1.2).mp (haw _ hz)
    have hw_b := (FUNCT_1.th1 hw.1.2).mp (hbw _ ((FUNCT_1.th1 hb.1.2).mpr ⟨hkb, rfl⟩))
    exact (FUNCT_1.th1 hb.1.2).mpr ⟨hkb, hw_a.2.trans hw_b.2.symm⟩
  rcases le_total_n (FINSEQ_1.len_isNatural hu) (FINSEQ_1.len_isNatural hq) with h | h
  · exact Or.inl (sub_of_len u q hu hq huw hqw h)
  · exact Or.inr (sub_of_len q u hq hu hqw huw h)

-- ============================================================================
-- Section 1: Nodes, root-tree, flat_tree, x-tree (Def1–Def6, th1–th22)
-- ============================================================================

/-- `TREES_4` mode `Node of T`. -/
abbrev isNode (T x : TarskiSet.{u}) : Prop := x ∈ RELAT_1.dom T

/-- Redefinition: equality of DecoratedTrees via domain and pointwise values. -/
theorem dtree_ext {T1 T2 : TarskiSet.{u}}
    (h1 : TREES_2.isDecoratedTree T1) (h2 : TREES_2.isDecoratedTree T2) :
    T1 = T2 ↔ RELAT_1.dom T1 = RELAT_1.dom T2 ∧ ∀ p, p ∈ RELAT_1.dom T1 → FUNCT_1.apply T1 p = FUNCT_1.apply T2 p :=
  ⟨fun h => ⟨congrArg RELAT_1.dom h, fun _ _ => congrFun (congrArg FUNCT_1.apply h) _⟩,
   fun ⟨hd, hv⟩ => FUNCT_1.th2 h1.1 h2.1 hd hv⟩

/-- `TREES_4:1`: `elementary_tree i ⊆ elementary_tree j → i ≤ j`. -/
theorem th1 {i j : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hsub : TREES_1.elementaryTree i ⊆ TREES_1.elementaryTree j) : i ≤ᵉ j := by
  rcases le_total_n hi hj with h | h
  · exact h
  · by_cases hij : j = i
    · rw [hij]; exact le_refl_n hi
    · exfalso
      have hlt : j <ᵉ i := ⟨h, hij⟩
      have hmem : FINSEQ_1.singletonSeq j ∈ TREES_1.elementaryTree j := hsub _ (TREES_1.th28 hj hlt)
      rcases TREES_1.th30 hmem with h0 | ⟨n, _, hnlt, hseq⟩
      · exact singleton_ne_empty j h0
      · exact hnlt.2 (singleton_inj hseq).symm

/-- `TREES_4:2`: `elementary_tree i = elementary_tree j → i = j`. -/
theorem th2 {i j : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (heq : TREES_1.elementaryTree i = TREES_1.elementaryTree j) : i = j :=
  le_antisymm_n hi hj (th1 hi hj (heq ▸ fun _ h => h)) (th1 hj hi (heq.symm ▸ fun _ h => h))

/-- `TREES_4:def 2`: `root-tree x = (elementary_tree 0) --> x`. -/
noncomputable def rootTree (x : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCOP_1.mapsTo (TREES_1.elementaryTree ∅) x

theorem rootTree_isDecoratedTree (x : TarskiSet.{u}) : TREES_2.isDecoratedTree (rootTree x) :=
  ⟨FUNCOP_1.mapsTo_isFunction _ _, by
    unfold TREES_2.isDecoratedTreeLike
    rw [rootTree, FUNCOP_1.mapsTo_dom]
    exact TREES_1.elementaryTree_isTree zero_isNatural⟩

/-- Redefinition: `root-tree d ∈ FinTrees D` for `d ∈ D`. -/
theorem rootTree_mem_FinTreesOf {D d : TarskiSet.{u}} (hd : d ∈ D) :
    rootTree d ∈ TREES_3.FinTreesOf D := by
  refine TREES_3.def8_iff.mpr ⟨⟨rootTree_isDecoratedTree d, ?_⟩, ?_⟩
  · have hne : TREES_1.elementaryTree (∅ : TarskiSet.{u}) ≠ ∅ := by
      intro h; have h0 := TREES_1.th22 (TREES_1.elementaryTree_isTree zero_isNatural)
      rw [h] at h0; exact (XBOOLE_0.empty_iff ∅).mp h0
    rw [rootTree, FUNCOP_1.th8 hne]
    intro y hy; rw [(TARSKI.def1 d y).mp hy]; exact hd
  · rw [rootTree, FUNCOP_1.mapsTo_dom, TREES_1.th29]; exact FINSET_1.singleton_isFinite ∅

/-- `TREES_4:3`: `dom (root-tree x) = elementary_tree 0 ∧ (root-tree x).{} = x`. -/
theorem th3 (x : TarskiSet.{u}) :
    RELAT_1.dom (rootTree x) = TREES_1.elementaryTree ∅ ∧ FUNCT_1.apply (rootTree x) ∅ = x :=
  ⟨FUNCOP_1.mapsTo_dom _ _, FUNCOP_1.th7 (TREES_1.th22 (TREES_1.elementaryTree_isTree zero_isNatural))⟩

/-- `TREES_4:4`: `root-tree x = root-tree y → x = y`. -/
theorem th4 {x y : TarskiSet.{u}} (h : rootTree x = rootTree y) : x = y := by
  have hx := (th3 x).2; rw [h, (th3 y).2] at hx; exact hx.symm

/-- `TREES_4:5`: if `dom T = elementary_tree 0`, then `T = root-tree (T.{})`. -/
theorem th5 {T : TarskiSet.{u}} (hT : TREES_2.isDecoratedTree T)
    (hdom : RELAT_1.dom T = TREES_1.elementaryTree ∅) :
    T = rootTree (FUNCT_1.apply T ∅) := by
  refine (dtree_ext hT (rootTree_isDecoratedTree _)).mpr ⟨hdom.trans (th3 _).1.symm, fun p hp => ?_⟩
  rw [hdom, TREES_1.th29] at hp
  rw [(TARSKI.def1 ∅ p).mp hp, (th3 _).2]

/-- `TREES_4:6`: `root-tree x = {[∅, x]}`. -/
theorem th6 (x : TarskiSet.{u}) : rootTree x = TARSKI.singleton (pair ∅ x) := by
  refine TARSKI.extensionality fun z => ?_
  rw [TARSKI.def1]
  constructor
  · intro hz
    obtain ⟨a, b, rfl⟩ := (rootTree_isDecoratedTree x).1.1 z hz
    obtain ⟨ha, hba⟩ := (FUNCT_1.th1 (rootTree_isDecoratedTree x).1.2).mp hz
    rw [(th3 x).1, TREES_1.th29] at ha
    have ha0 := (TARSKI.def1 ∅ a).mp ha
    subst ha0; rw [hba, (th3 x).2]
  · rintro rfl
    exact (FUNCT_1.th1 (rootTree_isDecoratedTree x).1.2).mpr
      ⟨(th3 x).1.symm ▸ TREES_1.th22 (TREES_1.elementaryTree_isTree zero_isNatural), (th3 x).2.symm⟩

/-- `TREES_4:def 3`: `x-flat_tree(p)`. -/
noncomputable def flatTree (x p : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (TREES_1.elementaryTree (FINSEQ_1.len p))
    (fun q => if q = ∅ then x else FUNCT_1.apply p (FUNCT_1.apply q FUNCT_3.one +ᶜ FUNCT_3.one)))

/-- `TREES_4:def 3` specification. -/
theorem def3 {x p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    TREES_2.isDecoratedTree (flatTree x p) ∧
    RELAT_1.dom (flatTree x p) = TREES_1.elementaryTree (FINSEQ_1.len p) ∧
    FUNCT_1.apply (flatTree x p) ∅ = x ∧
    ∀ n, ORDINAL1.isNatural n → n <ᵉ FINSEQ_1.len p →
      FUNCT_1.apply (flatTree x p) (FINSEQ_1.singletonSeq n) = FUNCT_1.apply p (n +ᶜ FUNCT_3.one) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (TREES_1.elementaryTree (FINSEQ_1.len p))
    (fun q => if q = ∅ then x else FUNCT_1.apply p (FUNCT_1.apply q FUNCT_3.one +ᶜ FUNCT_3.one)))
  change FUNCT_1.isFunction (flatTree x p) ∧ RELAT_1.dom (flatTree x p) = _ ∧ _ at hspec
  refine ⟨⟨hspec.1, by unfold TREES_2.isDecoratedTreeLike; rw [hspec.2.1]; exact TREES_1.elementaryTree_isTree (FINSEQ_1.len_isNatural hp)⟩,
          hspec.2.1, ?_, ?_⟩
  · unfold flatTree; rw [hspec.2.2 ∅ (TREES_1.th22 (TREES_1.elementaryTree_isTree (FINSEQ_1.len_isNatural hp))), ite_eq_left rfl]
  · intro n hn hlt
    unfold flatTree; rw [hspec.2.2 (FINSEQ_1.singletonSeq n) (TREES_1.th28 hn hlt), ite_eq_right (singleton_ne_empty n), (FINSEQ_1.def8 n).2]

/-- `TREES_4:7`: `x-flat_tree p = y-flat_tree q → x = y ∧ p = q`. -/
theorem th7 {x y p q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (heq : flatTree x p = flatTree y q) : x = y ∧ p = q := by
  have dp := def3 (x := x) hp
  have dq := def3 (x := y) hq
  have hxy : x = y := by rw [← dp.2.2.1, heq, dq.2.2.1]
  have hlen : FINSEQ_1.len p = FINSEQ_1.len q :=
    th2 (FINSEQ_1.len_isNatural hp) (FINSEQ_1.len_isNatural hq) (by rw [← dp.2.1, heq, dq.2.1])
  refine ⟨hxy, FINSEQ_1.th14 hp hq hlen fun i hi hi1 hilen => ?_⟩
  obtain ⟨n, hn, hin⟩ := NAT_1.th10 one_isNatural hi hi1
  have hin' : i = n +ᶜ FUNCT_3.one := by rw [hin, XCMPLX_0.add_comm (rc one_isReal) (rc (nat_isReal hn))]
  have hnlt : n <ᵉ FINSEQ_1.len p := (nat_lt_iff_add_one_le hn (FINSEQ_1.len_isNatural hp)).mpr (hin' ▸ hilen)
  rw [hin', ← dp.2.2.2 n hn hnlt, heq, dq.2.2.2 n hn (hlen ▸ hnlt)]

/-- `TREES_4:8`: `j < i → (elementary_tree i)|<*j*> = elementary_tree 0`. -/
theorem th8 {i j : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hlt : j <ᵉ i) :
    TREES_1.subtree (TREES_1.elementaryTree i) (FINSEQ_1.singletonSeq j) = TREES_1.elementaryTree ∅ := by
  have hTi := TREES_1.elementaryTree_isTree hi
  have hsj : FINSEQ_1.singletonSeq j ∈ TREES_1.elementaryTree i := TREES_1.th28 hj hlt
  rw [TREES_1.th29]
  refine TARSKI.extensionality fun q => ?_
  rw [TARSKI.def1]
  constructor
  · intro hq
    have hqOf := tree_elem_isFinSeqOf (TREES_1.subtree_isTree hTi hsj) hq
    have hcat := (TREES_1.def6 hqOf).mp hq
    rcases TREES_1.th30 hcat with h0 | ⟨n, _, _, heq⟩
    · exact (singleton_concat_ne_empty hqOf.1 h0).elim
    · have heq' : FINSEQ_1.concat (FINSEQ_1.singletonSeq j) q = FINSEQ_1.concat (FINSEQ_1.singletonSeq n) ∅ := by
        rw [(FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence n)).1]; exact heq
      exact (singleton_concat_inj hqOf.1 FINSEQ_1.empty_isFinSequence heq').2
  · rintro rfl
    exact TREES_1.th22 (TREES_1.subtree_isTree hTi hsj)

/-- `TREES_4:9`: `i < len p → (x-flat_tree p)|<*i*> = root-tree (p.(i+1))`. -/
theorem th9 {x p i : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hi : ORDINAL1.isNatural i)
    (hlt : i <ᵉ FINSEQ_1.len p) :
    TREES_2.subtree (flatTree x p) (FINSEQ_1.singletonSeq i) = rootTree (FUNCT_1.apply p (i +ᶜ FUNCT_3.one)) := by
  have dp := def3 (x := x) hp
  have hsi : FINSEQ_1.singletonSeq i ∈ RELAT_1.dom (flatTree x p) := dp.2.1.symm ▸ TREES_1.th28 hi hlt
  have hsub_dt := (TREES_2.def10 dp.1 hsi).1
  have hsub_dom : RELAT_1.dom (TREES_2.subtree (flatTree x p) (FINSEQ_1.singletonSeq i)) = TREES_1.elementaryTree ∅ := by
    rw [(TREES_2.def10 dp.1 hsi).2.1, dp.2.1, th8 (FINSEQ_1.len_isNatural hp) hi hlt]
  have h5 := th5 hsub_dt hsub_dom
  have hroot : FUNCT_1.apply (TREES_2.subtree (flatTree x p) (FINSEQ_1.singletonSeq i)) ∅ =
      FUNCT_1.apply p (i +ᶜ FUNCT_3.one) := by
    have h0in : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom (TREES_2.subtree (flatTree x p) (FINSEQ_1.singletonSeq i)) :=
      TREES_1.th22 hsub_dt.2
    rw [(TREES_2.def10 dp.1 hsi).2.2 ∅ ((TREES_2.def10 dp.1 hsi).2.1 ▸ h0in), (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence i)).1, dp.2.2.2 i hi hlt]
  rw [hroot] at h5; exact h5

/-- `TREES_4:def 4`: `x-tree(p)`, joining a `DTree-yielding` FinSequence `p` under root label `x`. -/
noncomputable def joinDTree (x p : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (TREES_3.treeSeq (FUNCT_6.doms p))
    (fun q => if q = ∅ then x else
      if h : ∃ n r, ORDINAL1.isNatural n ∧ FINSEQ_1.isFinSequence r ∧
        q = FINSEQ_1.concat (FINSEQ_1.singletonSeq n) r
      then FUNCT_1.apply (FUNCT_1.apply p (Classical.choose h +ᶜ FUNCT_3.one)) (Classical.choose (Classical.choose_spec h))
      else ∅))

/-- `TREES_4:def 4` specification. -/
theorem def4 {x p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hdt : TREES_3.isDTreeYielding p) :
    TREES_2.isDecoratedTree (joinDTree x p) ∧
    RELAT_1.dom (joinDTree x p) = TREES_3.treeSeq (FUNCT_6.doms p) ∧
    FUNCT_1.apply (joinDTree x p) ∅ = x ∧
    ∀ n, ORDINAL1.isNatural n → n <ᵉ FINSEQ_1.len p →
      TREES_2.subtree (joinDTree x p) (FINSEQ_1.singletonSeq n) = FUNCT_1.apply p (n +ᶜ FUNCT_3.one) := by
  have hdoms := TREES_3.doms_isFinSequence hp hdt
  have hTdom := TREES_3.treeSeq_isTree hdoms.1 hdoms.2
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda (TREES_3.treeSeq (FUNCT_6.doms p))
    (fun q => if q = ∅ then x else
      if h : ∃ n r, ORDINAL1.isNatural n ∧ FINSEQ_1.isFinSequence r ∧
        q = FINSEQ_1.concat (FINSEQ_1.singletonSeq n) r
      then FUNCT_1.apply (FUNCT_1.apply p (Classical.choose h +ᶜ FUNCT_3.one)) (Classical.choose (Classical.choose_spec h))
      else ∅))
  change FUNCT_1.isFunction (joinDTree x p) ∧ RELAT_1.dom (joinDTree x p) = _ ∧ _ at hspec
  have hdt_j : TREES_2.isDecoratedTree (joinDTree x p) :=
    ⟨hspec.1, by unfold TREES_2.isDecoratedTreeLike; rw [hspec.2.1]; exact hTdom⟩
  refine ⟨hdt_j, hspec.2.1, ?_, ?_⟩
  · unfold joinDTree; rw [hspec.2.2 ∅ (TREES_1.th22 hTdom), ite_eq_left rfl]
  · intro n hn hlt
    have hdom_n := (lm2 hp hn hlt).1
    have hTn : TREES_2.isDecoratedTree (FUNCT_1.apply p (n +ᶜ FUNCT_3.one)) :=
      (TREES_3.th24 hp.1).mp hdt _ hdom_n
    have hdoms_n : FUNCT_1.apply (FUNCT_6.doms p) (n +ᶜ FUNCT_3.one) = RELAT_1.dom (FUNCT_1.apply p (n +ᶜ FUNCT_3.one)) :=
      (FUNCT_6.th22 hp.1 hTn.1 hdom_n rfl).2.1
    have hlt_doms : n <ᵉ FINSEQ_1.len (FUNCT_6.doms p) := by rw [TREES_3.th38 hp hdt]; exact hlt
    have hsn_in : FINSEQ_1.singletonSeq n ∈ RELAT_1.dom (joinDTree x p) := by
      rw [hspec.2.1]
      exact (TREES_3.def15 hdoms.1 hdoms.2 _).mpr
        (Or.inr ⟨n, ∅, hn, hlt_doms, hdoms_n.symm ▸ TREES_1.th22 hTn.2,
                 (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence n)).1.symm⟩)
    have hd10 := TREES_2.def10 hdt_j hsn_in
    have hsub_dom : RELAT_1.dom (TREES_2.subtree (joinDTree x p) (FINSEQ_1.singletonSeq n)) =
        RELAT_1.dom (FUNCT_1.apply p (n +ᶜ FUNCT_3.one)) := by
      rw [hd10.2.1, hspec.2.1, (TREES_3.th49 hdoms.1 hdoms.2).2 n hn hlt_doms, hdoms_n]
    refine (dtree_ext hd10.1 hTn).mpr ⟨hsub_dom, fun q hq => ?_⟩
    rw [hd10.2.2 q (hd10.2.1 ▸ hq)]
    have hqTn : q ∈ RELAT_1.dom (FUNCT_1.apply p (n +ᶜ FUNCT_3.one)) := hsub_dom ▸ hq
    have hqfs := (tree_elem_isFinSeqOf hTn.2 hqTn).1
    have hcat_in : FINSEQ_1.concat (FINSEQ_1.singletonSeq n) q ∈ TREES_3.treeSeq (FUNCT_6.doms p) :=
      (TREES_3.th48 hdoms.1 hdoms.2 hn hqfs).mpr ⟨hlt_doms, hdoms_n.symm ▸ hqTn⟩
    unfold joinDTree; rw [hspec.2.2 _ hcat_in, ite_eq_right (singleton_concat_ne_empty hqfs)]
    have hex : ∃ m r, ORDINAL1.isNatural m ∧ FINSEQ_1.isFinSequence r ∧
        FINSEQ_1.concat (FINSEQ_1.singletonSeq n) q = FINSEQ_1.concat (FINSEQ_1.singletonSeq m) r :=
      ⟨n, q, hn, hqfs, rfl⟩
    rw [dite_eq_left hex]
    have hcs := Classical.choose_spec (Classical.choose_spec hex)
    obtain ⟨hnm, hqr⟩ := singleton_concat_inj hqfs hcs.2.1 hcs.2.2
    exact congr (congrArg FUNCT_1.apply (congrArg (FUNCT_1.apply p) (congrArg (· +ᶜ FUNCT_3.one) hnm.symm))) hqr.symm

/-- `TREES_4:def 5`: `x-tree T = x-tree <*T*>`. -/
noncomputable def joinDTree1 (x T : TarskiSet.{u}) : TarskiSet.{u} :=
  joinDTree x (FINSEQ_1.singletonSeq T)

/-- `TREES_4:def 6`: `x-tree(T1, T2) = x-tree <*T1, T2*>`. -/
noncomputable def joinDTree2 (x T1 T2 : TarskiSet.{u}) : TarskiSet.{u} :=
  joinDTree x (FINSEQ_1.pairSeq T1 T2)

/-- `TREES_4:10`: `dom (x-tree p) = tree (doms p)`. -/
theorem th10 {x p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hdt : TREES_3.isDTreeYielding p) :
    RELAT_1.dom (joinDTree x p) = TREES_3.treeSeq (FUNCT_6.doms p) :=
  (def4 hp hdt).2.1

/-- `TREES_4:11`. -/
theorem th11 {x p y : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hdt : TREES_3.isDTreeYielding p) :
    y ∈ RELAT_1.dom (joinDTree x p) ↔
      y = ∅ ∨ ∃ i T q, ORDINAL1.isNatural i ∧ TREES_2.isDecoratedTree T ∧ isNode T q ∧
        i <ᵉ FINSEQ_1.len p ∧ T = FUNCT_1.apply p (i +ᶜ FUNCT_3.one) ∧
        y = FINSEQ_1.concat (FINSEQ_1.singletonSeq i) q := by
  have hdoms := TREES_3.doms_isFinSequence hp hdt
  rw [th10 hp hdt, TREES_3.def15 hdoms.1 hdoms.2, TREES_3.th38 hp hdt]
  constructor
  · rintro (rfl | ⟨i, q, hi, hlt, hq, rfl⟩)
    · exact Or.inl rfl
    · have hdom_i := (lm2 hp hi hlt).1
      have hTi := (TREES_3.th24 hp.1).mp hdt _ hdom_i
      rw [(FUNCT_6.th22 hp.1 hTi.1 hdom_i rfl).2.1] at hq
      exact Or.inr ⟨i, FUNCT_1.apply p (i +ᶜ FUNCT_3.one), q, hi, hTi, hq, hlt, rfl, rfl⟩
  · rintro (rfl | ⟨i, T, q, hi, hT, hq, hlt, rfl, rfl⟩)
    · exact Or.inl rfl
    · have hdom_i := (lm2 hp hi hlt).1
      refine Or.inr ⟨i, q, hi, hlt, ?_, rfl⟩
      rw [(FUNCT_6.th22 hp.1 hT.1 hdom_i rfl).2.1]; exact hq

/-- `TREES_4:12`. -/
theorem th12 {x p i T q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hdt : TREES_3.isDTreeYielding p)
    (hi : ORDINAL1.isNatural i) (hT : TREES_2.isDecoratedTree T) (hq : isNode T q)
    (hlt : i <ᵉ FINSEQ_1.len p) (hTeq : T = FUNCT_1.apply p (i +ᶜ FUNCT_3.one)) :
    FUNCT_1.apply (joinDTree x p) (FINSEQ_1.concat (FINSEQ_1.singletonSeq i) q) = FUNCT_1.apply T q := by
  have d4 := def4 (x := x) hp hdt
  have hsi : FINSEQ_1.singletonSeq i ∈ RELAT_1.dom (joinDTree x p) := by
    have h := (th11 (x := x) hp hdt).mpr (Or.inr ⟨i, T, ∅, hi, hT, TREES_1.th22 hT.2, hlt, hTeq, rfl⟩)
    rwa [(FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence i)).1] at h
  have hsub := d4.2.2.2 i hi hlt
  have hq_sub : q ∈ RELAT_1.dom (TREES_2.subtree (joinDTree x p) (FINSEQ_1.singletonSeq i)) := by
    rw [hsub, ← hTeq]; exact hq
  rw [← (TREES_2.def10 d4.1 hsi).2.2 q ((TREES_2.def10 d4.1 hsi).2.1 ▸ hq_sub), hsub, ← hTeq]

/-- `TREES_4:13`: `dom (x-tree T) = ^(dom T)`. -/
theorem th13 {x T : TarskiSet.{u}} (hT : TREES_2.isDecoratedTree T) :
    RELAT_1.dom (joinDTree1 x T) = TREES_3.hatTree (RELAT_1.dom T) := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence T
  have hdt := TREES_3.th30.mpr hT
  have hdoms := TREES_3.doms_isFinSequence hs hdt
  rw [joinDTree1, th10 hs hdt, TREES_3.hatTree]
  congr 1
  have hlen : FINSEQ_1.len (FUNCT_6.doms (FINSEQ_1.singletonSeq T)) = FUNCT_3.one := by
    rw [TREES_3.th38 hs hdt, FINSEQ_1.len_singletonSeq]
  refine FINSEQ_1.th14 hdoms.1 (FINSEQ_1.singletonSeq_isFinSequence _) (hlen.trans (FINSEQ_1.len_singletonSeq _).symm) fun j hj hj1 hjlen => ?_
  rw [hlen] at hjlen
  have hj_eq : j = FUNCT_3.one := le_antisymm_n hj one_isNatural hjlen hj1
  subst hj_eq
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq T) := by
    rw [(FINSEQ_1.def8 T).1]; exact (FINSEQ_1.th1 one_isNatural).mpr ⟨le_refl_n one_isNatural, le_refl_n one_isNatural⟩
  rw [(FUNCT_6.th22 hs.1 hT.1 h1d (FINSEQ_1.def8 T).2.symm).2.1, (FINSEQ_1.def8 _).2]

/-- `TREES_4:14`: `dom (x-tree (T1, T2)) = tree (dom T1, dom T2)`. -/
theorem th14 {x T1 T2 : TarskiSet.{u}}
    (h1 : TREES_2.isDecoratedTree T1) (h2 : TREES_2.isDecoratedTree T2) :
    RELAT_1.dom (joinDTree2 x T1 T2) = TREES_3.treePair (RELAT_1.dom T1) (RELAT_1.dom T2) := by
  have hp := FINSEQ_1.pairSeq_isFinSequence T1 T2
  have hdt := TREES_3.th33.mpr ⟨h1, h2⟩
  have hdoms := TREES_3.doms_isFinSequence hp hdt
  rw [joinDTree2, th10 hp hdt, TREES_3.treePair]
  congr 1
  have hlen : FINSEQ_1.len (FUNCT_6.doms (FINSEQ_1.pairSeq T1 T2)) = XCMPLX_1.two := by
    rw [TREES_3.th38 hp hdt, pairSeq_len]
  refine FINSEQ_1.th14 hdoms.1 (FINSEQ_1.pairSeq_isFinSequence _ _) (hlen.trans (pairSeq_len _ _).symm) fun j hj hj1 hjlen => ?_
  rw [hlen] at hjlen
  by_cases hj_eq : j = FUNCT_3.one
  · subst hj_eq
    have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.pairSeq T1 T2) := by
      rw [← FINSEQ_1.def3 hp, pairSeq_len]; exact (FINSEQ_1.th1 one_isNatural).mpr ⟨le_refl_n one_isNatural, by rw [two_eq_one_add_one]; exact NAT_1.th11 one_isNatural one_isNatural⟩
    rw [(FUNCT_6.th22 hp.1 h1.1 h1d (pairSeq_apply1 T1 T2).symm).2.1, pairSeq_apply1]
  · have h2le : XCMPLX_1.two ≤ᵉ j := by
      rw [two_eq_one_add_one]; exact (nat_lt_iff_add_one_le one_isNatural hj).mp ⟨hj1, Ne.symm hj_eq⟩
    have hj2 : j = XCMPLX_1.two := le_antisymm_n hj two_isNatural hjlen h2le
    subst hj2
    have h2d : XCMPLX_1.two ∈ RELAT_1.dom (FINSEQ_1.pairSeq T1 T2) := by
      rw [← FINSEQ_1.def3 hp, pairSeq_len]; exact (FINSEQ_1.th1 two_isNatural).mpr ⟨by rw [two_eq_one_add_one]; exact NAT_1.th11 one_isNatural one_isNatural, le_refl_n two_isNatural⟩
    rw [(FUNCT_6.th22 hp.1 h2.1 h2d (pairSeq_apply2 T1 T2).symm).2.1, pairSeq_apply2]

/-- `TREES_4:15`: `x-tree p = y-tree q → x = y ∧ p = q`. -/
theorem th15 {x y p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hdp : TREES_3.isDTreeYielding p) (hdq : TREES_3.isDTreeYielding q)
    (heq : joinDTree x p = joinDTree y q) : x = y ∧ p = q := by
  have dp := def4 (x := x) hp hdp
  have dq := def4 (x := y) hq hdq
  have hxy : x = y := by rw [← dp.2.2.1, heq, dq.2.2.1]
  have hdoms_eq : FUNCT_6.doms p = FUNCT_6.doms q := by
    have h1 := TREES_3.doms_isFinSequence hp hdp
    have h2 := TREES_3.doms_isFinSequence hq hdq
    exact TREES_3.th50 h1.1 h2.1 h1.2 h2.2 (by rw [← dp.2.1, heq, dq.2.1])
  have hlen : FINSEQ_1.len p = FINSEQ_1.len q := by
    rw [← TREES_3.th38 hp hdp, hdoms_eq, TREES_3.th38 hq hdq]
  refine ⟨hxy, FINSEQ_1.th14 hp hq hlen fun i hi hi1 hilen => ?_⟩
  obtain ⟨n, hn, hin⟩ := NAT_1.th10 one_isNatural hi hi1
  have hin' : i = n +ᶜ FUNCT_3.one := by rw [hin, XCMPLX_0.add_comm (rc one_isReal) (rc (nat_isReal hn))]
  have hnlt : n <ᵉ FINSEQ_1.len p := (nat_lt_iff_add_one_le hn (FINSEQ_1.len_isNatural hp)).mpr (hin' ▸ hilen)
  rw [hin', ← dp.2.2.2 n hn hnlt, heq, dq.2.2.2 n hn (hlen ▸ hnlt)]

/-- `TREES_4:16`: `root-tree x = y-flat_tree p → x = y ∧ p = {}`. -/
theorem th16 {x y p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (heq : rootTree x = flatTree y p) : x = y ∧ p = ∅ := by
  have dp := def3 (x := y) hp
  have hxy : x = y := by rw [← (th3 x).2, heq, dp.2.2.1]
  have hlen : FINSEQ_1.len p = ∅ :=
    th2 (FINSEQ_1.len_isNatural hp) zero_isNatural (by rw [← dp.2.1, ← heq, (th3 x).1])
  exact ⟨hxy, eq_empty_of_len_zero hp hlen⟩

/-- `TREES_4:17`: `root-tree x = y-tree p → x = y ∧ p = {}`. -/
theorem th17 {x y p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hdt : TREES_3.isDTreeYielding p)
    (heq : rootTree x = joinDTree y p) : x = y ∧ p = ∅ := by
  have dp := def4 (x := y) hp hdt
  have hxy : x = y := by rw [← (th3 x).2, heq, dp.2.2.1]
  have hdoms := TREES_3.doms_isFinSequence hp hdt
  have hdoms0 : FUNCT_6.doms p = ∅ :=
    TREES_3.th50 hdoms.1 FINSEQ_1.empty_isFinSequence hdoms.2 TREES_3.empty_isYielding.1
      (by rw [← dp.2.1, ← heq, (th3 x).1, TREES_3.th52])
  have hlen : FINSEQ_1.len p = ∅ := by
    rw [← TREES_3.th38 hp hdt, hdoms0, FINSEQ_1.len_empty]
  exact ⟨hxy, eq_empty_of_len_zero hp hlen⟩

/-- `TREES_4:18`: `x-flat_tree p = y-tree q → x = y ∧ len p = len q ∧ ∀ i ∈ dom p, q.i = root-tree (p.i)`. -/
theorem th18 {x y p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) (hdq : TREES_3.isDTreeYielding q)
    (heq : flatTree x p = joinDTree y q) :
    x = y ∧ FINSEQ_1.len p = FINSEQ_1.len q ∧
    ∀ i, i ∈ RELAT_1.dom p → FUNCT_1.apply q i = rootTree (FUNCT_1.apply p i) := by
  have dp := def3 (x := x) hp
  have dq := def4 (x := y) hq hdq
  have hxy : x = y := by rw [← dp.2.2.1, heq, dq.2.2.1]
  have hdoms := TREES_3.doms_isFinSequence hq hdq
  have hlev : TREES_2.level (TREES_1.elementaryTree (FINSEQ_1.len p)) FUNCT_3.one =
      TREES_2.level (TREES_3.treeSeq (FUNCT_6.doms q)) FUNCT_3.one := by
    rw [← dp.2.1, heq, dq.2.1]
  have hlen : FINSEQ_1.len p = FINSEQ_1.len q := by
    have hle1 : ¬ FINSEQ_1.len p <ᵉ FINSEQ_1.len q := fun hlt => by
      have hm : FINSEQ_1.singletonSeq (FINSEQ_1.len p) ∈ TREES_2.level (TREES_3.treeSeq (FUNCT_6.doms q)) FUNCT_3.one :=
        ((TREES_3.th49 hdoms.1 hdoms.2).1 _).mpr ⟨FINSEQ_1.len p, FINSEQ_1.len_isNatural hp, (TREES_3.th38 hq hdq).symm ▸ hlt, rfl⟩
      rw [← hlev, TREES_2.mem_level] at hm
      rcases TREES_1.th30 hm.1 with h0 | ⟨n, _, hnlt, hseq⟩
      · exact singleton_ne_empty _ h0
      · exact hnlt.2 (singleton_inj hseq).symm
    have hle2 : ¬ FINSEQ_1.len q <ᵉ FINSEQ_1.len p := fun hlt => by
      have hm : FINSEQ_1.singletonSeq (FINSEQ_1.len q) ∈ TREES_2.level (TREES_1.elementaryTree (FINSEQ_1.len p)) FUNCT_3.one :=
        (TREES_2.mem_level _ _ _).mpr ⟨TREES_1.th28 (FINSEQ_1.len_isNatural hq) hlt, FINSEQ_1.len_singletonSeq _⟩
      rw [hlev] at hm
      obtain ⟨n, _, hnlt, hseq⟩ := ((TREES_3.th49 hdoms.1 hdoms.2).1 _).mp hm
      rw [TREES_3.th38 hq hdq] at hnlt
      exact hnlt.2 (singleton_inj hseq).symm
    rcases le_total_n (FINSEQ_1.len_isNatural hp) (FINSEQ_1.len_isNatural hq) with h1 | h2
    · exact Classical.byContradiction fun hne => hle1 ⟨h1, hne⟩
    · exact Classical.byContradiction fun hne => hle2 ⟨h2, Ne.symm hne⟩
  refine ⟨hxy, hlen, fun i hi => ?_⟩
  rw [← FINSEQ_1.def3 hp] at hi
  have hiN := seg_isNatural hi
  obtain ⟨hi1, hilen⟩ := (FINSEQ_1.th1 hiN).mp hi
  obtain ⟨n, hn, hin⟩ := NAT_1.th10 one_isNatural hiN hi1
  have hin' : i = n +ᶜ FUNCT_3.one := by rw [hin, XCMPLX_0.add_comm (rc one_isReal) (rc (nat_isReal hn))]
  have hnlt : n <ᵉ FINSEQ_1.len p := (nat_lt_iff_add_one_le hn (FINSEQ_1.len_isNatural hp)).mpr (hin' ▸ hilen)
  rw [hin', ← dq.2.2.2 n hn (hlen ▸ hnlt), ← heq, th9 hp hn hnlt]

/-- `TREES_4:19`: `(x-tree p).(<*n*> ^ q) = p..(n+1, q)`. -/
theorem th19 {x p n q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hdt : TREES_3.isDTreeYielding p)
    (hn : ORDINAL1.isNatural n) (hq : FINSEQ_1.isFinSequence q)
    (hmem : FINSEQ_1.concat (FINSEQ_1.singletonSeq n) q ∈ RELAT_1.dom (joinDTree x p)) :
    FUNCT_1.apply (joinDTree x p) (FINSEQ_1.concat (FINSEQ_1.singletonSeq n) q) =
      FUNCT_6.apply2 p (n +ᶜ FUNCT_3.one) q := by
  rcases (th11 (x := x) hp hdt).mp hmem with h0 | ⟨i, T, r, hi, hT, hr, hlt, hTeq, hcat⟩
  · exact (singleton_concat_ne_empty hq h0).elim
  · obtain ⟨hni, hqr⟩ := singleton_concat_inj hq (tree_elem_isFinSeqOf hT.2 hr).1 hcat
    subst hni; subst hqr
    rw [th12 hp hdt hn hT hr hlt hTeq, FUNCT_6.def5]
    have hdom_n := (lm2 hp hn hlt).1
    exact (FUNCT_5.th38 hT.1 hdom_n hTeq hr).2.1.symm

/-- `TREES_4:20`: `x-flat_tree({}) = root-tree x ∧ x-tree({}) = root-tree x`. -/
theorem th20 (x : TarskiSet.{u}) :
    flatTree x ∅ = rootTree x ∧ joinDTree x ∅ = rootTree x := by
  have df := def3 (x := x) FINSEQ_1.empty_isFinSequence
  have dj := def4 (x := x) FINSEQ_1.empty_isFinSequence TREES_3.empty_isYielding.2.2
  have hdomf : RELAT_1.dom (flatTree x ∅) = TREES_1.elementaryTree ∅ := by
    rw [df.2.1, FINSEQ_1.len_empty]
  have hdoms0 : FUNCT_6.doms (∅ : TarskiSet.{u}) = ∅ := by
    have h37 := TREES_3.th37 FINSEQ_1.empty_isFinSequence.1 TREES_3.empty_isYielding.2.2
    exact RELAT_1.th41 (FUNCT_6.doms_isFunction ∅).1 (Or.inl (h37.1.trans RELAT_1.th38.1))
  have hdomj : RELAT_1.dom (joinDTree x ∅) = TREES_1.elementaryTree ∅ := by
    rw [dj.2.1, hdoms0, TREES_3.th52]
  exact ⟨by have h := th5 df.1 hdomf; rwa [df.2.2.1] at h,
         by have h := th5 dj.1 hdomj; rwa [dj.2.2.1] at h⟩

/-- `TREES_4:21`: `x-flat_tree(<*y*>) = ((elementary_tree 1) --> x) with-replacement (<*0*>, root-tree y)`. -/
theorem th21 (x y : TarskiSet.{u}) :
    flatTree x (FINSEQ_1.singletonSeq y) =
      TREES_2.withReplacement (FUNCOP_1.mapsTo (TREES_1.elementaryTree FUNCT_3.one) x)
        (FINSEQ_1.singletonSeq ∅) (rootTree y) := by
  have df := def3 (x := x) (FINSEQ_1.singletonSeq_isFinSequence y)
  have hbase : TREES_2.isDecoratedTree (FUNCOP_1.mapsTo (TREES_1.elementaryTree FUNCT_3.one) x) :=
    ⟨FUNCOP_1.mapsTo_isFunction _ _, by
      unfold TREES_2.isDecoratedTreeLike; rw [FUNCOP_1.mapsTo_dom]; exact TREES_1.elementaryTree_isTree one_isNatural⟩
  have h0in : FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}) ∈ RELAT_1.dom (FUNCOP_1.mapsTo (TREES_1.elementaryTree FUNCT_3.one) x) := by
    rw [FUNCOP_1.mapsTo_dom]; exact TREES_1.th28 zero_isNatural zero_lt_one
  have hd11 := TREES_2.def11 hbase (rootTree_isDecoratedTree y) h0in
  have hdom_eq : RELAT_1.dom (flatTree x (FINSEQ_1.singletonSeq y)) =
      RELAT_1.dom (TREES_2.withReplacement (FUNCOP_1.mapsTo (TREES_1.elementaryTree FUNCT_3.one) x) (FINSEQ_1.singletonSeq ∅) (rootTree y)) := by
    rw [df.2.1, FINSEQ_1.len_singletonSeq, hd11.2.1, FUNCOP_1.mapsTo_dom, (th3 y).1,
        ← TREES_3.th58 (TREES_1.elementaryTree_isTree zero_isNatural), TREES_3.th67]
  refine (dtree_ext df.1 hd11.1).mpr ⟨hdom_eq, fun p hp => ?_⟩
  rw [df.2.1, FINSEQ_1.len_singletonSeq] at hp
  rcases TREES_1.th30 hp with rfl | ⟨n, hn, hlt, rfl⟩
  · have hnp : ¬ FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}) ⊆ ∅ := fun h =>
      singleton_ne_empty ∅ (XBOOLE_1.th3 h)
    rw [df.2.2.1, TREES_3.th45 hbase (rootTree_isDecoratedTree y) h0in
        (by rw [FUNCOP_1.mapsTo_dom]; exact TREES_1.th22 (TREES_1.elementaryTree_isTree one_isNatural)) hnp,
        FUNCOP_1.th7 (TREES_1.th22 (TREES_1.elementaryTree_isTree one_isNatural))]
  · have hn0 : n = ∅ := by
      have hlt' : n <ᵉ (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one := by rwa [zero_add_n one_isNatural]
      exact le_antisymm_n hn zero_isNatural ((NAT_1.th13 hn zero_isNatural).mp hlt') (NAT_1.nat_nonneg hn)
    subst hn0
    rw [df.2.2.2 ∅ zero_isNatural (by rw [FINSEQ_1.len_singletonSeq]; exact zero_lt_one),
        zero_add_n one_isNatural, (FINSEQ_1.def8 y).2,
        TREES_3.th44 hbase (rootTree_isDecoratedTree y) h0in, (th3 y).2]

/-- `TREES_4:22`: `x-tree(<*T*>) = ((elementary_tree 1) --> x) with-replacement (<*0*>, T)`. -/
theorem th22 {x T : TarskiSet.{u}} (hT : TREES_2.isDecoratedTree T) :
    joinDTree1 x T =
      TREES_2.withReplacement (FUNCOP_1.mapsTo (TREES_1.elementaryTree FUNCT_3.one) x)
        (FINSEQ_1.singletonSeq ∅) T := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence T
  have hdt := TREES_3.th30.mpr hT
  have dj := def4 (x := x) hs hdt
  have hbase : TREES_2.isDecoratedTree (FUNCOP_1.mapsTo (TREES_1.elementaryTree FUNCT_3.one) x) :=
    ⟨FUNCOP_1.mapsTo_isFunction _ _, by
      unfold TREES_2.isDecoratedTreeLike; rw [FUNCOP_1.mapsTo_dom]; exact TREES_1.elementaryTree_isTree one_isNatural⟩
  have h0in : FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}) ∈ RELAT_1.dom (FUNCOP_1.mapsTo (TREES_1.elementaryTree FUNCT_3.one) x) := by
    rw [FUNCOP_1.mapsTo_dom]; exact TREES_1.th28 zero_isNatural zero_lt_one
  have hd11 := TREES_2.def11 hbase hT h0in
  have hdom_eq : RELAT_1.dom (joinDTree1 x T) =
      RELAT_1.dom (TREES_2.withReplacement (FUNCOP_1.mapsTo (TREES_1.elementaryTree FUNCT_3.one) x) (FINSEQ_1.singletonSeq ∅) T) := by
    rw [th13 hT, hd11.2.1, FUNCOP_1.mapsTo_dom, TREES_3.th58 hT.2]
  refine (dtree_ext dj.1 hd11.1).mpr ⟨hdom_eq, fun p hp => ?_⟩
  change p ∈ RELAT_1.dom (joinDTree1 x T) at hp
  rw [th13 hT] at hp
  rcases (TREES_3.th60 hT.2).mp hp with rfl | ⟨q, hq, rfl⟩
  · have hnp : ¬ FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}) ⊆ ∅ := fun h =>
      singleton_ne_empty ∅ (XBOOLE_1.th3 h)
    rw [dj.2.2.1, TREES_3.th45 hbase hT h0in
        (by rw [FUNCOP_1.mapsTo_dom]; exact TREES_1.th22 (TREES_1.elementaryTree_isTree one_isNatural)) hnp,
        FUNCOP_1.th7 (TREES_1.th22 (TREES_1.elementaryTree_isTree one_isNatural))]
  · rw [th12 hs hdt zero_isNatural hT hq (by rw [FINSEQ_1.len_singletonSeq]; exact zero_lt_one)
        (by rw [zero_add_n one_isNatural, (FINSEQ_1.def8 T).2]),
        TREES_3.th46 hbase hT h0in hq]

-- ============================================================================
-- Section 2: D-valued registrations & FinTrees redefinitions
-- ============================================================================

/-- Registration: `d-flat_tree(p)` is `D`-valued. -/
theorem flatTree_isDecoratedTreeOf {D d p : TarskiSet.{u}}
    (hd : d ∈ D) (hp : FINSEQ_1.isFinSequenceOf D p) :
    TREES_2.isDecoratedTreeOf D (flatTree d p) := by
  have df := def3 (x := d) hp.1
  refine ⟨df.1, fun y hy => ?_⟩
  obtain ⟨q, hq, rfl⟩ := (FUNCT_1.def3 df.1.1.2).mp hy
  rw [df.2.1] at hq
  rcases TREES_1.th30 hq with rfl | ⟨n, hn, hlt, rfl⟩
  · rw [df.2.2.1]; exact hd
  · rw [df.2.2.2 n hn hlt]; exact hp.2 _ (lm2 hp.1 hn hlt).2

/-- Registration: `d-tree(p)` is `D`-valued for `p : FinSequence of F` (`F : DTree-set of D`). -/
theorem joinDTree_isDecoratedTreeOf {D F d p : TarskiSet.{u}}
    (hF : TREES_3.isDTreeSet D F) (hd : d ∈ D) (hp : FINSEQ_1.isFinSequenceOf F p) :
    TREES_2.isDecoratedTreeOf D (joinDTree d p) := by
  have hdt : TREES_3.isDTreeYielding p := TREES_3.finSeqOf_constitutedDTrees_isDTreeYielding (TREES_3.isDTreeSet_isConstitutedDTrees hF) hp
  have dj := def4 (x := d) hp.1 hdt
  refine ⟨dj.1, fun y hy => ?_⟩
  obtain ⟨q, hq, rfl⟩ := (FUNCT_1.def3 dj.1.1.2).mp hy
  rcases (th11 (x := d) hp.1 hdt).mp hq with rfl | ⟨i, T, r, hi, hT, hr, hlt, hTeq, rfl⟩
  · rw [dj.2.2.1]; exact hd
  · rw [th12 hp.1 hdt hi hT hr hlt hTeq]
    have hTF : T ∈ F := hTeq.symm ▸ hp.2 _ (lm2 hp.1 hi hlt).2
    exact (hF.2 T hTF).2 _ ((FUNCT_1.def3 hT.1.2).mpr ⟨r, hr, rfl⟩)

/-- Registration: `d-tree T` is `D`-valued. -/
theorem joinDTree1_isDecoratedTreeOf {D d T : TarskiSet.{u}}
    (hd : d ∈ D) (hT : TREES_2.isDecoratedTreeOf D T) :
    TREES_2.isDecoratedTreeOf D (joinDTree1 d T) := by
  have hF : TREES_3.isDTreeSet D (TARSKI.singleton T) :=
    ⟨fun h => (XBOOLE_0.empty_iff T).mp (h ▸ (TARSKI.def1 T T).mpr rfl),
     fun x hx => (TARSKI.def1 T x).mp hx ▸ hT⟩
  have hs : FINSEQ_1.isFinSequenceOf (TARSKI.singleton T) (FINSEQ_1.singletonSeq T) :=
    ⟨FINSEQ_1.singletonSeq_isFinSequence T,
     by rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence T)).mp rfl).2]⟩
  exact joinDTree_isDecoratedTreeOf hF hd hs

/-- Registration: `d-tree(T1, T2)` is `D`-valued. -/
theorem joinDTree2_isDecoratedTreeOf {D d T1 T2 : TarskiSet.{u}}
    (hd : d ∈ D) (h1 : TREES_2.isDecoratedTreeOf D T1) (h2 : TREES_2.isDecoratedTreeOf D T2) :
    TREES_2.isDecoratedTreeOf D (joinDTree2 d T1 T2) := by
  have hF : TREES_3.isDTreeSet D (upair T1 T2) :=
    ⟨fun h => (XBOOLE_0.empty_iff T1).mp (h ▸ (TARSKI.def2 T1 T2 T1).mpr (Or.inl rfl)),
     fun x hx => ((TARSKI.def2 T1 T2 x).mp hx).elim (· ▸ h1) (· ▸ h2)⟩
  have hp : FINSEQ_1.isFinSequenceOf (upair T1 T2) (FINSEQ_1.pairSeq T1 T2) :=
    ⟨FINSEQ_1.pairSeq_isFinSequence T1 T2, by
      rw [FINSEQ_1.pairSeq, FINSEQ_1.th31 (FINSEQ_1.singletonSeq_isFinSequence T1) (FINSEQ_1.singletonSeq_isFinSequence T2),
          ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence T1)).mp rfl).2,
          ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence T2)).mp rfl).2]
      intro z hz
      rw [XBOOLE_0.def3, TARSKI.def1, TARSKI.def1] at hz
      exact (TARSKI.def2 T1 T2 z).mpr hz⟩
  exact joinDTree_isDecoratedTreeOf hF hd hp

/-- Redefinition: for `p : FinSequence of FinTrees D`, `doms p : FinSequence of FinTrees`. -/
theorem doms_finTrees_isFinSeqOf {D p : TarskiSet.{u}}
    (hD : D ≠ ∅) (hp : FINSEQ_1.isFinSequenceOf (TREES_3.FinTreesOf D) p) :
    FINSEQ_1.isFinSequenceOf TREES_3.FinTrees (FUNCT_6.doms p) := by
  have hF := TREES_3.FinTreesOf_isDTreeSet hD
  have hdt := TREES_3.finSeqOf_constitutedDTrees_isDTreeYielding (TREES_3.isDTreeSet_isConstitutedDTrees hF) hp
  have hdoms := TREES_3.doms_isFinSequence hp.1 hdt
  refine ⟨hdoms.1, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hdoms.1.1.2).mp hy
  rw [(TREES_3.th37 hp.1.1 hdt).1] at hx
  have hpx : FUNCT_1.apply p x ∈ TREES_3.FinTreesOf D := hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨x, hx, rfl⟩)
  obtain ⟨hT, hfin⟩ := TREES_3.def8_iff.mp hpx
  rw [(FUNCT_6.th22 hp.1.1 hT.1.1 hx rfl).2.1]
  exact (TREES_3.def2 _).mpr ⟨hfin, hT.1.2⟩

/-- Redefinition: `d-tree p ∈ FinTrees D` for `p : FinSequence of FinTrees D`. -/
theorem joinDTree_mem_FinTreesOf {D d p : TarskiSet.{u}}
    (hD : D ≠ ∅) (hd : d ∈ D) (hp : FINSEQ_1.isFinSequenceOf (TREES_3.FinTreesOf D) p) :
    joinDTree d p ∈ TREES_3.FinTreesOf D := by
  have hF := TREES_3.FinTreesOf_isDTreeSet hD
  have hdt := TREES_3.finSeqOf_constitutedDTrees_isDTreeYielding (TREES_3.isDTreeSet_isConstitutedDTrees hF) hp
  have hdoms_ft := doms_finTrees_isFinSeqOf hD hp
  have hft : TREES_3.isFinTreeYielding (FUNCT_6.doms p) :=
    TREES_3.finSeqOf_constitutedFinTrees_isFinTreeYielding TREES_3.FinTrees_isConstitutedFinTrees hdoms_ft
  refine TREES_3.def8_iff.mpr ⟨joinDTree_isDecoratedTreeOf hF hd hp, ?_⟩
  rw [th10 hp.1 hdt]
  exact TREES_3.treeSeq_isFinite hdoms_ft.1 hft

/-- Redefinition: `FinSequence of X` is `FinSequence of D` for `X ⊆ D`. -/
theorem finSeqOf_subset {D X p : TarskiSet.{u}} (hXD : X ⊆ D) (hp : FINSEQ_1.isFinSequenceOf X p) :
    FINSEQ_1.isFinSequenceOf D p := ⟨hp.1, XBOOLE_1.th1 hp.2 hXD⟩

/-- Registration: `FinSequence of X` is `DTree-yielding` for `X ⊆ D` (`D` constituted-DTrees). -/
theorem finSeqOf_subset_isDTreeYielding {D X p : TarskiSet.{u}}
    (hD : TREES_3.isConstitutedDTrees D) (hXD : X ⊆ D) (hp : FINSEQ_1.isFinSequenceOf X p) :
    TREES_3.isDTreeYielding p :=
  TREES_3.finSeqOf_constitutedDTrees_isDTreeYielding (TREES_3.th20 hD hXD) hp

-- ============================================================================
-- Section 3: Expanding decorated trees by substitution (ExpandTree, Def7, th23–th32)
-- ============================================================================

/-- `TREES_4:sch 1` (`ExpandTree`): expanding a Tree `T1` at leaves satisfying `P` by `T2`. -/
theorem sch_ExpandTree {T1 T2 : TarskiSet.{u}} {P : TarskiSet.{u} → Prop}
    (hT1 : TREES_1.isTree T1) (hT2 : TREES_1.isTree T2)
    (_hP : ∀ q, q ∈ T1 → P q → q ∈ TREES_1.Leaves T1) :
    ∃ T : TarskiSet.{u}, TREES_1.isTree T ∧
      ∀ p, p ∈ T ↔ p ∈ T1 ∨ ∃ q r, q ∈ T1 ∧ r ∈ T2 ∧ P q ∧ p = FINSEQ_1.concat q r := by
  let T := TREES_3.sep (FINSEQ_1.finSeqs ORDINAL1.omega)
    (fun p => p ∈ T1 ∨ ∃ q r, q ∈ T1 ∧ r ∈ T2 ∧ P q ∧ p = FINSEQ_1.concat q r)
  have hmem : ∀ p, p ∈ T ↔ p ∈ T1 ∨ ∃ q r, q ∈ T1 ∧ r ∈ T2 ∧ P q ∧ p = FINSEQ_1.concat q r := fun p => by
    rw [TREES_3.sep_iff]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases h with hp1 | ⟨q, r, hq1, hr2, _, rfl⟩
    · exact hT1.1.1 p hp1
    · exact (FINSEQ_1.def11 ORDINAL1.omega _).mpr
        (concat_isFinSeqOf_nat (tree_elem_isFinSeqOf hT1 hq1) (tree_elem_isFinSeqOf hT2 hr2))
  refine ⟨T, ⟨⟨fun _ hp => ((TREES_3.sep_iff _ _ _).mp hp).1, ?_, ?_⟩,
          fun h0 => (XBOOLE_0.empty_iff ∅).mp (h0 ▸ (hmem ∅).mpr (Or.inl (TREES_1.th22 hT1)))⟩, hmem⟩
  · -- Prefix closure
    intro p hpOf hpT u hu
    obtain ⟨u', hufs, rfl, hssub⟩ := (TREES_1.def2 p u).mp hu
    have hup : u ⊆ p := ((XBOOLE_0.def8 u p).mp hssub).1
    rcases (hmem p).mp hpT with hp1 | ⟨q, r, hq1, hr2, hPq, rfl⟩
    · exact (hmem u).mpr (Or.inl (TREES_1.th20 hT1 hufs hp1 hup))
    · have hqfs := (tree_elem_isFinSeqOf hT1 hq1).1
      have hrfs := (tree_elem_isFinSeqOf hT2 hr2).1
      rcases prefixes_comparable hufs hqfs (FINSEQ_1.concat_isFinSequence hqfs hrfs) hup
        ((TREES_1.th1 hqfs (FINSEQ_1.concat_isFinSequence hqfs hrfs)).mpr ⟨r, hrfs, rfl⟩) with huq | hqu
      · exact (hmem u).mpr (Or.inl (TREES_1.th20 hT1 hufs hq1 huq))
      · obtain ⟨s, hsfs, rfl⟩ := (TREES_1.th1 hqfs hufs).mp hqu
        obtain ⟨t, htfs, hcat⟩ := (TREES_1.th1 (FINSEQ_1.concat_isFinSequence hqfs hsfs)
          (FINSEQ_1.concat_isFinSequence hqfs hrfs)).mp hup
        rw [FINSEQ_1.th32 hqfs hsfs htfs] at hcat
        have hrs := FINSEQ_1.th33 hrfs (FINSEQ_1.concat_isFinSequence hsfs htfs) hqfs (Or.inr hcat)
        have hsr : s ⊆ r := (TREES_1.th1 hsfs hrfs).mpr ⟨t, htfs, hrs⟩
        exact (hmem _).mpr (Or.inr ⟨q, s, hq1, TREES_1.th20 hT2 hsfs hr2 hsr, hPq, rfl⟩)
  · -- Left-sibling closure
    intro p k n hpOf hk hn hcat hkn
    rcases (hmem _).mp hcat with h1 | ⟨q, r, hq1, hr2, hPq, heq⟩
    · exact (hmem _).mpr (Or.inl (hT1.1.2.2 p k n hpOf hk hn h1 hkn))
    · have hqOf := tree_elem_isFinSeqOf hT1 hq1
      have hrOf := tree_elem_isFinSeqOf hT2 hr2
      by_cases hr0 : r = ∅
      · subst hr0
        rw [(FINSEQ_1.th34 hqOf.1).1] at heq
        exact (hmem _).mpr (Or.inl (hT1.1.2.2 p k n hpOf hk hn (heq.symm ▸ hq1) hkn))
      · have hqp : q ⊆ p := by
          rcases prefixes_comparable hqOf.1 hpOf.1 (FINSEQ_1.concat_isFinSequence hpOf.1 (FINSEQ_1.singletonSeq_isFinSequence k))
            (by rw [heq]; exact (TREES_1.th1 hqOf.1 (FINSEQ_1.concat_isFinSequence hqOf.1 hrOf.1)).mpr ⟨r, hrOf.1, rfl⟩)
            ((TREES_1.th1 hpOf.1 (FINSEQ_1.concat_isFinSequence hpOf.1 (FINSEQ_1.singletonSeq_isFinSequence k))).mpr
              ⟨FINSEQ_1.singletonSeq k, FINSEQ_1.singletonSeq_isFinSequence k, rfl⟩) with h | h
          · exact h
          · obtain ⟨s, hsfs, hqps⟩ := (TREES_1.th1 hpOf.1 hqOf.1).mp h
            rw [hqps, FINSEQ_1.th32 hpOf.1 hsfs hrOf.1] at heq
            have hsrk := FINSEQ_1.th33 (FINSEQ_1.singletonSeq_isFinSequence k)
              (FINSEQ_1.concat_isFinSequence hsfs hrOf.1) hpOf.1 (Or.inr heq)
            have hlen := congrArg FINSEQ_1.len hsrk
            rw [FINSEQ_1.len_singletonSeq, FINSEQ_1.th22 hsfs hrOf.1] at hlen
            have hrpos : FUNCT_3.one ≤ᵉ FINSEQ_1.len r :=
              nat_one_le_of_ne_zero (FINSEQ_1.len_isNatural hrOf.1) (fun h0 => hr0 (eq_empty_of_len_zero hrOf.1 h0))
            have hle : FINSEQ_1.len s +ᶜ FUNCT_3.one ≤ᵉ (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one := by
              have hle' : FINSEQ_1.len s +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len s +ᶜ FINSEQ_1.len r := by
                rw [XCMPLX_0.add_comm (rc (nat_isReal (FINSEQ_1.len_isNatural hsfs))) (rc one_isReal),
                    XCMPLX_0.add_comm (rc (nat_isReal (FINSEQ_1.len_isNatural hsfs))) (rc (nat_isReal (FINSEQ_1.len_isNatural hrOf.1)))]
                exact (XREAL_1.th6 one_isReal (nat_isReal (FINSEQ_1.len_isNatural hrOf.1)) (nat_isReal (FINSEQ_1.len_isNatural hsfs))).mp hrpos
              rw [← hlen] at hle'
              rwa [zero_add_n one_isNatural]
            have hs0 : s = ∅ := eq_empty_of_len_zero hsfs
              (le_antisymm_n (FINSEQ_1.len_isNatural hsfs) zero_isNatural
                ((XREAL_1.th6 (nat_isReal (FINSEQ_1.len_isNatural hsfs)) zero_isReal one_isReal).mpr hle)
                (NAT_1.nat_nonneg (FINSEQ_1.len_isNatural hsfs)))
            rw [hqps, hs0, (FINSEQ_1.th34 hpOf.1).1]
        obtain ⟨s, hsfs, hpqs⟩ := (TREES_1.th1 hqOf.1 hpOf.1).mp hqp
        have hsOf : FINSEQ_1.isFinSequenceOf ORDINAL1.omega s :=
          ⟨hsfs, fun z hz => hpOf.2 z (by rw [hpqs, FINSEQ_1.th31 hqOf.1 hsfs]; exact (XBOOLE_0.def3 _ _ z).mpr (Or.inr hz))⟩
        rw [hpqs, FINSEQ_1.th32 hqOf.1 hsfs (FINSEQ_1.singletonSeq_isFinSequence k)] at heq
        have hsk_eq : FINSEQ_1.concat s (FINSEQ_1.singletonSeq k) = r :=
          FINSEQ_1.th33 (FINSEQ_1.concat_isFinSequence hsfs (FINSEQ_1.singletonSeq_isFinSequence k)) hrOf.1 hqOf.1 (Or.inr heq)
        have hsn_in : FINSEQ_1.concat s (FINSEQ_1.singletonSeq n) ∈ T2 :=
          hT2.1.2.2 s k n hsOf hk hn (hsk_eq.symm ▸ hr2) hkn
        refine (hmem _).mpr (Or.inr ⟨q, FINSEQ_1.concat s (FINSEQ_1.singletonSeq n), hq1, hsn_in, hPq, ?_⟩)
        rw [hpqs, FINSEQ_1.th32 hqOf.1 hsfs (FINSEQ_1.singletonSeq_isFinSequence n)]

/-- `TREES_4:def 7`: `(T, x) <- T'`, substituting `T'` at every leaf of `T` decorated by `x`. -/
noncomputable def substDTree (T x T' : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda
    (TREES_3.sep (FINSEQ_1.finSeqs ORDINAL1.omega)
      (fun p => p ∈ RELAT_1.dom T ∨ ∃ q r, q ∈ RELAT_1.dom T ∧ r ∈ RELAT_1.dom T' ∧
        q ∈ TREES_1.Leaves (RELAT_1.dom T) ∧ FUNCT_1.apply T q = x ∧ p = FINSEQ_1.concat q r))
    (fun p =>
      if h : ∃ q r, q ∈ RELAT_1.dom T ∧ r ∈ RELAT_1.dom T' ∧
        q ∈ TREES_1.Leaves (RELAT_1.dom T) ∧ FUNCT_1.apply T q = x ∧ p = FINSEQ_1.concat q r
      then FUNCT_1.apply T' (Classical.choose (Classical.choose_spec h))
      else FUNCT_1.apply T p))

/-- `TREES_4:def 7` specification. -/
theorem def7 {T x T' : TarskiSet.{u}}
    (hT : TREES_2.isDecoratedTree T) (hT' : TREES_2.isDecoratedTree T') :
    TREES_2.isDecoratedTree (substDTree T x T') ∧
    (∀ p, p ∈ RELAT_1.dom (substDTree T x T') ↔
      p ∈ RELAT_1.dom T ∨ ∃ q r, isNode T q ∧ isNode T' r ∧
        q ∈ TREES_1.Leaves (RELAT_1.dom T) ∧ FUNCT_1.apply T q = x ∧ p = FINSEQ_1.concat q r) ∧
    (∀ p, isNode T p → (p ∉ TREES_1.Leaves (RELAT_1.dom T) ∨ FUNCT_1.apply T p ≠ x) →
      FUNCT_1.apply (substDTree T x T') p = FUNCT_1.apply T p) ∧
    (∀ p q, isNode T p → isNode T' q → p ∈ TREES_1.Leaves (RELAT_1.dom T) → FUNCT_1.apply T p = x →
      FUNCT_1.apply (substDTree T x T') (FINSEQ_1.concat p q) = FUNCT_1.apply T' q) := by
  obtain ⟨D, hDT, hDmem⟩ := sch_ExpandTree (P := fun q => q ∈ TREES_1.Leaves (RELAT_1.dom T) ∧ FUNCT_1.apply T q = x)
    hT.2 hT'.2 (fun _ _ h => h.1)
  have hDeq : TREES_3.sep (FINSEQ_1.finSeqs ORDINAL1.omega)
      (fun p => p ∈ RELAT_1.dom T ∨ ∃ q r, q ∈ RELAT_1.dom T ∧ r ∈ RELAT_1.dom T' ∧
        q ∈ TREES_1.Leaves (RELAT_1.dom T) ∧ FUNCT_1.apply T q = x ∧ p = FINSEQ_1.concat q r) = D := by
    refine TARSKI.extensionality fun p => ?_
    rw [TREES_3.sep_iff, hDmem]
    constructor
    · rintro ⟨_, h | ⟨q, r, hq, hr, hl, hx, rfl⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, r, hq, hr, ⟨hl, hx⟩, rfl⟩
    · rintro (h | ⟨q, r, hq, hr, ⟨hl, hx⟩, rfl⟩)
      · exact ⟨hT.2.1.1 p h, Or.inl h⟩
      · exact ⟨(FINSEQ_1.def11 ORDINAL1.omega _).mpr (concat_isFinSeqOf_nat (tree_elem_isFinSeqOf hT.2 hq) (tree_elem_isFinSeqOf hT'.2 hr)),
               Or.inr ⟨q, r, hq, hr, hl, hx, rfl⟩⟩
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda
    (TREES_3.sep (FINSEQ_1.finSeqs ORDINAL1.omega)
      (fun p => p ∈ RELAT_1.dom T ∨ ∃ q r, q ∈ RELAT_1.dom T ∧ r ∈ RELAT_1.dom T' ∧
        q ∈ TREES_1.Leaves (RELAT_1.dom T) ∧ FUNCT_1.apply T q = x ∧ p = FINSEQ_1.concat q r))
    (fun p =>
      if h : ∃ q r, q ∈ RELAT_1.dom T ∧ r ∈ RELAT_1.dom T' ∧
        q ∈ TREES_1.Leaves (RELAT_1.dom T) ∧ FUNCT_1.apply T q = x ∧ p = FINSEQ_1.concat q r
      then FUNCT_1.apply T' (Classical.choose (Classical.choose_spec h))
      else FUNCT_1.apply T p))
  change FUNCT_1.isFunction (substDTree T x T') ∧ RELAT_1.dom (substDTree T x T') = _ ∧ _ at hspec
  have hdom_iff : ∀ p, p ∈ RELAT_1.dom (substDTree T x T') ↔
      p ∈ RELAT_1.dom T ∨ ∃ q r, isNode T q ∧ isNode T' r ∧
        q ∈ TREES_1.Leaves (RELAT_1.dom T) ∧ FUNCT_1.apply T q = x ∧ p = FINSEQ_1.concat q r := fun p => by
    rw [hspec.2.1, hDeq, hDmem]
    exact ⟨fun h => h.elim Or.inl fun ⟨q, r, hq, hr, ⟨hl, hx⟩, hp⟩ => Or.inr ⟨q, r, hq, hr, hl, hx, hp⟩,
           fun h => h.elim Or.inl fun ⟨q, r, hq, hr, hl, hx, hp⟩ => Or.inr ⟨q, r, hq, hr, ⟨hl, hx⟩, hp⟩⟩
  refine ⟨⟨hspec.1, by unfold TREES_2.isDecoratedTreeLike; rw [hspec.2.1, hDeq]; exact hDT⟩, hdom_iff, ?_, ?_⟩
  · intro p hp hnot
    have hpD : p ∈ RELAT_1.dom (substDTree T x T') := (hdom_iff p).mpr (Or.inl hp)
    unfold substDTree; rw [hspec.2.2 p (hspec.2.1 ▸ hpD)]
    have hnex : ¬ ∃ q r, q ∈ RELAT_1.dom T ∧ r ∈ RELAT_1.dom T' ∧
        q ∈ TREES_1.Leaves (RELAT_1.dom T) ∧ FUNCT_1.apply T q = x ∧ p = FINSEQ_1.concat q r := by
      rintro ⟨q, r, hq, hr, hl, hqx, rfl⟩
      by_cases hr0 : r = ∅
      · subst hr0; rw [(FINSEQ_1.th34 (tree_elem_isFinSeqOf hT.2 hq).1).1] at hnot
        exact hnot.elim (· hl) (· hqx)
      · exact ((TREES_1.def5 _ q).mp hl).2
          ⟨FINSEQ_1.concat q r, hp, TREES_1.th10 (tree_elem_isFinSeqOf hT.2 hq).1 (tree_elem_isFinSeqOf hT'.2 hr).1 (Or.inr hr0)⟩
    rw [dite_eq_right hnex]
  · intro p q hp hq hpl hpx
    have hpqD : FINSEQ_1.concat p q ∈ RELAT_1.dom (substDTree T x T') :=
      (hdom_iff _).mpr (Or.inr ⟨p, q, hp, hq, hpl, hpx, rfl⟩)
    unfold substDTree; rw [hspec.2.2 _ (hspec.2.1 ▸ hpqD)]
    have hex : ∃ q' r', q' ∈ RELAT_1.dom T ∧ r' ∈ RELAT_1.dom T' ∧
        q' ∈ TREES_1.Leaves (RELAT_1.dom T) ∧ FUNCT_1.apply T q' = x ∧
        FINSEQ_1.concat p q = FINSEQ_1.concat q' r' := ⟨p, q, hp, hq, hpl, hpx, rfl⟩
    rw [dite_eq_left hex]
    let q' := Classical.choose hex
    let r' := Classical.choose (Classical.choose_spec hex)
    have hcs' : q' ∈ RELAT_1.dom T ∧ r' ∈ RELAT_1.dom T' ∧
        q' ∈ TREES_1.Leaves (RELAT_1.dom T) ∧ FUNCT_1.apply T q' = x ∧
        FINSEQ_1.concat p q = FINSEQ_1.concat q' r' := Classical.choose_spec (Classical.choose_spec hex)
    have hpfs := (tree_elem_isFinSeqOf hT.2 hp).1
    have hqfs := (tree_elem_isFinSeqOf hT'.2 hq).1
    have hq'fs := (tree_elem_isFinSeqOf hT.2 hcs'.1).1
    have hr'fs := (tree_elem_isFinSeqOf hT'.2 hcs'.2.1).1
    have hpq'_eq : p = q' := by
      have hq'sub : q' ⊆ FINSEQ_1.concat p q := by
        rw [hcs'.2.2.2.2]
        exact (TREES_1.th1 hq'fs (FINSEQ_1.concat_isFinSequence hq'fs hr'fs)).mpr ⟨r', hr'fs, rfl⟩
      rcases prefixes_comparable hpfs hq'fs (FINSEQ_1.concat_isFinSequence hpfs hqfs)
        ((TREES_1.th1 hpfs (FINSEQ_1.concat_isFinSequence hpfs hqfs)).mpr ⟨q, hqfs, rfl⟩) hq'sub with h1 | h2
      · by_cases heq : p = q'
        · exact heq
        · exfalso; exact ((TREES_1.def5 _ p).mp hpl).2 ⟨q', hcs'.1, (XBOOLE_0.def8 _ _).mpr ⟨h1, heq⟩⟩
      · by_cases heq : q' = p
        · exact heq.symm
        · exfalso; exact ((TREES_1.def5 _ q').mp hcs'.2.2.1).2 ⟨p, hp, (XBOOLE_0.def8 _ _).mpr ⟨h2, heq⟩⟩
    have hcat_eq : FINSEQ_1.concat p q = FINSEQ_1.concat p r' := by
      have h := hcs'.2.2.2.2; rw [← hpq'_eq] at h; exact h
    have hqr'_eq : q = r' := FINSEQ_1.th33 hqfs hr'fs hpfs (Or.inr hcat_eq)
    exact congrArg (FUNCT_1.apply T') hqr'_eq.symm

/-- Registration: `(T, x) <- T'` is `D`-valued for `D`-valued `T, T'`. -/
theorem substDTree_isDecoratedTreeOf {D T x T' : TarskiSet.{u}}
    (hT : TREES_2.isDecoratedTreeOf D T) (hT' : TREES_2.isDecoratedTreeOf D T') :
    TREES_2.isDecoratedTreeOf D (substDTree T x T') := by
  have d7 := def7 (x := x) hT.1 hT'.1
  refine ⟨d7.1, fun y hy => ?_⟩
  obtain ⟨z, hz, rfl⟩ := (FUNCT_1.def3 d7.1.1.2).mp hy
  rcases (d7.2.1 z).mp hz with hzT | ⟨q, r, hq, hr, hql, hqx, rfl⟩
  · by_cases hcase : z ∈ TREES_1.Leaves (RELAT_1.dom T) ∧ FUNCT_1.apply T z = x
    · have h0 := d7.2.2.2 z ∅ hzT (TREES_1.th22 hT'.1.2) hcase.1 hcase.2
      rw [(FINSEQ_1.th34 (tree_elem_isFinSeqOf hT.1.2 hzT).1).1] at h0
      rw [h0]
      exact hT'.2 _ ((FUNCT_1.def3 hT'.1.1.2).mpr ⟨∅, TREES_1.th22 hT'.1.2, rfl⟩)
    · have hnot : z ∉ TREES_1.Leaves (RELAT_1.dom T) ∨ FUNCT_1.apply T z ≠ x :=
        Classical.byContradiction fun h => hcase ⟨Classical.byContradiction fun h1 => h (Or.inl h1),
          Classical.byContradiction fun h2 => h (Or.inr h2)⟩
      rw [d7.2.2.1 z hzT hnot]
      exact hT.2 _ ((FUNCT_1.def3 hT.1.1.2).mpr ⟨z, hzT, rfl⟩)
  · rw [d7.2.2.2 q r hq hr hql hqx]
    exact hT'.2 _ ((FUNCT_1.def3 hT'.1.1.2).mpr ⟨r, hr, rfl⟩)

/-- `TREES_4:23`: if `x ∉ rng T ∨ x ∉ Leaves T`, then `(T, x) <- T' = T`. -/
theorem th23 {T T' x : TarskiSet.{u}}
    (hT : TREES_2.isDecoratedTree T) (hT' : TREES_2.isDecoratedTree T')
    (hx : x ∉ RELAT_1.rng T ∨ x ∉ TREES_2.Leaves T) :
    substDTree T x T' = T := by
  have d7 := def7 (x := x) hT hT'
  have hno : ∀ q, isNode T q → q ∈ TREES_1.Leaves (RELAT_1.dom T) → FUNCT_1.apply T q ≠ x := by
    intro q hq hql hqx
    rcases hx with hnr | hnl
    · exact hnr ((FUNCT_1.def3 hT.1.2).mpr ⟨q, hq, hqx.symm⟩)
    · exact hnl ((RELAT_1.def13 T (TREES_1.Leaves (RELAT_1.dom T)) x).mpr
        ⟨q, (FUNCT_1.th1 hT.1.2).mpr ⟨hq, hqx.symm⟩, hql⟩)
  have hdom : RELAT_1.dom (substDTree T x T') = RELAT_1.dom T := by
    refine TARSKI.extensionality fun p => ?_
    rw [d7.2.1]
    exact ⟨fun h => h.elim id fun ⟨q, _, hq, _, hql, hqx, _⟩ => (hno q hq hql hqx).elim, Or.inl⟩
  refine (dtree_ext d7.1 hT).mpr ⟨hdom, fun p hp => ?_⟩
  have hpT : p ∈ RELAT_1.dom T := hdom ▸ hp
  by_cases hpl : p ∈ TREES_1.Leaves (RELAT_1.dom T)
  · exact d7.2.2.1 p hpT (Or.inr (hno p hpT hpl))
  · exact d7.2.2.1 p hpT (Or.inl hpl)

/-- `TREES_4:24`: `dom (T`1) = dom T ∧ dom (T`2) = dom T`. -/
theorem th24 {D1 D2 T : TarskiSet.{u}} (hT : TREES_3.isDecoratedTree2 D1 D2 T) :
    RELAT_1.dom (TREES_3.proj1Tree D1 D2 T) = RELAT_1.dom T ∧
    RELAT_1.dom (TREES_3.proj2Tree D1 D2 T) = RELAT_1.dom T := by
  constructor
  · refine TARSKI.extensionality fun x => ⟨fun hx => ((FUNCT_1.th11 hT.1.1.2).mp hx).1, fun hx => ?_⟩
    exact (FUNCT_1.th11 hT.1.1.2).mpr
      ⟨hx, by rw [FUNCT_3.pr1_dom]; exact hT.2 _ ((FUNCT_1.def3 hT.1.1.2).mpr ⟨x, hx, rfl⟩)⟩
  · refine TARSKI.extensionality fun x => ⟨fun hx => ((FUNCT_1.th11 hT.1.1.2).mp hx).1, fun hx => ?_⟩
    exact (FUNCT_1.th11 hT.1.1.2).mpr
      ⟨hx, by rw [FUNCT_3.pr2_dom]; exact hT.2 _ ((FUNCT_1.def3 hT.1.1.2).mpr ⟨x, hx, rfl⟩)⟩

/-- `TREES_4:25`: `(root-tree [d1, d2])`1 = root-tree d1 ∧ (root-tree [d1, d2])`2 = root-tree d2`. -/
theorem th25 {D1 D2 d1 d2 : TarskiSet.{u}} (h1 : d1 ∈ D1) (h2 : d2 ∈ D2) :
    TREES_3.proj1Tree D1 D2 (rootTree (pair d1 d2)) = rootTree d1 ∧
    TREES_3.proj2Tree D1 D2 (rootTree (pair d1 d2)) = rootTree d2 := by
  have hD1 : D1 ≠ ∅ := fun h => (XBOOLE_0.empty_iff d1).mp (h ▸ h1)
  have hD2 : D2 ≠ ∅ := fun h => (XBOOLE_0.empty_iff d2).mp (h ▸ h2)
  have hrt : TREES_3.isDecoratedTree2 D1 D2 (rootTree (pair d1 d2)) :=
    (TREES_3.def8_iff.mp (rootTree_mem_FinTreesOf (ZFMISC_1.th87.mpr ⟨h1, h2⟩))).1
  have h0in : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom (rootTree (pair d1 d2)) :=
    (th3 _).1.symm ▸ TREES_1.th22 (TREES_1.elementaryTree_isTree zero_isNatural)
  have h39 := TREES_3.th39 hrt h0in
  rw [(th3 _).2, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at h39
  have h24 := th24 hrt
  constructor
  · have h := th5 (TREES_3.proj1Tree_isDecoratedTreeOf hD1 hrt).1 (h24.1.trans (th3 _).1)
    rwa [← h39.1] at h
  · have h := th5 (TREES_3.proj2Tree_isDecoratedTreeOf hD2 hrt).1 (h24.2.trans (th3 _).1)
    rwa [h39.2] at h

/-- `TREES_4:26`: `<:root-tree x, root-tree y:> = root-tree [x, y]`. -/
theorem th26 (x y : TarskiSet.{u}) :
    FUNCT_3.complex (rootTree x) (rootTree y) = rootTree (pair x y) := by
  have hc := TREES_3.complex_isDecoratedTree (rootTree_isDecoratedTree x) (rootTree_isDecoratedTree y)
  have hdom : RELAT_1.dom (FUNCT_3.complex (rootTree x) (rootTree y)) = TREES_1.elementaryTree ∅ := by
    rw [FUNCT_3.complex_dom, (th3 x).1, (th3 y).1]
    exact TARSKI.extensionality fun z => by rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  have h0in : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom (FUNCT_3.complex (rootTree x) (rootTree y)) :=
    hdom.symm ▸ TREES_1.th22 (TREES_1.elementaryTree_isTree zero_isNatural)
  have h := th5 hc hdom
  rw [FUNCT_3.def7 h0in, (th3 x).2, (th3 y).2] at h
  exact h

/-- `TREES_4:27`. -/
theorem th27 {D1 D2 d1 d2 F F1 p p1 : TarskiSet.{u}}
    (hd1 : d1 ∈ D1) (hd2 : d2 ∈ D2)
    (hF : TREES_3.isDTreeSet2 D1 D2 F) (hF1 : TREES_3.isDTreeSet D1 F1)
    (hp : FINSEQ_1.isFinSequenceOf F p) (hp1 : FINSEQ_1.isFinSequenceOf F1 p1)
    (hdom : RELAT_1.dom p1 = RELAT_1.dom p)
    (hval : ∀ i, i ∈ RELAT_1.dom p → ∀ T, T = FUNCT_1.apply p i →
      FUNCT_1.apply p1 i = TREES_3.proj1Tree D1 D2 T) :
    TREES_3.proj1Tree D1 D2 (joinDTree (pair d1 d2) p) = joinDTree d1 p1 := by
  have hD1 : D1 ≠ ∅ := fun h => (XBOOLE_0.empty_iff d1).mp (h ▸ hd1)
  have hdtp := TREES_3.finSeqOf_constitutedDTrees_isDTreeYielding (TREES_3.isDTreeSet_isConstitutedDTrees hF) hp
  have hdtp1 := TREES_3.finSeqOf_constitutedDTrees_isDTreeYielding (TREES_3.isDTreeSet_isConstitutedDTrees hF1) hp1
  have hjoin := joinDTree_isDecoratedTreeOf hF (ZFMISC_1.th87.mpr ⟨hd1, hd2⟩) hp
  have hL := TREES_3.proj1Tree_isDecoratedTreeOf hD1 hjoin
  have hR := joinDTree_isDecoratedTreeOf hF1 hd1 hp1
  have hdoms_eq : FUNCT_6.doms p = FUNCT_6.doms p1 := by
    refine FUNCT_1.th2 (FUNCT_6.doms_isFunction p) (FUNCT_6.doms_isFunction p1)
      (by rw [(TREES_3.th37 hp.1.1 hdtp).1, (TREES_3.th37 hp1.1.1 hdtp1).1, hdom]) fun i hi => ?_
    rw [(TREES_3.th37 hp.1.1 hdtp).1] at hi
    have hTi : TREES_3.isDecoratedTree2 D1 D2 (FUNCT_1.apply p i) :=
      hF.2 _ (hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨i, hi, rfl⟩))
    have hT1i : TREES_2.isDecoratedTreeOf D1 (FUNCT_1.apply p1 i) :=
      hF1.2 _ (hp1.2 _ ((FUNCT_1.def3 hp1.1.1.2).mpr ⟨i, hdom.symm ▸ hi, rfl⟩))
    rw [(FUNCT_6.th22 hp.1.1 hTi.1.1 hi rfl).2.1, (FUNCT_6.th22 hp1.1.1 hT1i.1.1 (hdom.symm ▸ hi) rfl).2.1,
        hval i hi _ rfl, (th24 hTi).1]
  have hdom_LR : RELAT_1.dom (TREES_3.proj1Tree D1 D2 (joinDTree (pair d1 d2) p)) =
      RELAT_1.dom (joinDTree d1 p1) := by
    rw [(th24 hjoin).1, th10 hp.1 hdtp, th10 hp1.1 hdtp1, hdoms_eq]
  have hlen : FINSEQ_1.len p = FINSEQ_1.len p1 :=
    FINSEQ_1.len_eq_of_dom hp.1 (FINSEQ_1.len_isNatural hp1.1) (hdom.symm.trans (FINSEQ_1.def3 hp1.1).symm)
  refine (dtree_ext hL.1 hR.1).mpr ⟨hdom_LR, fun q hq => ?_⟩
  rw [(th24 hjoin).1] at hq
  rw [← (TREES_3.th39 hjoin hq).1]
  rcases (th11 (x := pair d1 d2) hp.1 hdtp).mp hq with rfl | ⟨i, T, r, hi, hT, hr, hlt, hTeq, rfl⟩
  · rw [(def4 hp.1 hdtp).2.2.1, (def4 hp1.1 hdtp1).2.2.1, XTUPLE_0.fst_pair]
  · have hdom_i := (lm2 hp.1 hi hlt).1
    have hT2 : TREES_3.isDecoratedTree2 D1 D2 T := hTeq.symm ▸ hF.2 _ (hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨_, hdom_i, rfl⟩))
    have hT1 := TREES_3.proj1Tree_isDecoratedTreeOf hD1 hT2
    rw [th12 hp.1 hdtp hi hT hr hlt hTeq, (TREES_3.th39 hT2 hr).1]
    have hr1 : r ∈ RELAT_1.dom (TREES_3.proj1Tree D1 D2 T) := (th24 hT2).1.symm ▸ hr
    exact (th12 hp1.1 hdtp1 hi hT1.1 hr1 (hlen ▸ hlt) (hval _ hdom_i T hTeq).symm).symm

/-- `TREES_4:28`. -/
theorem th28 {D1 D2 d1 d2 F F2 p p2 : TarskiSet.{u}}
    (hd1 : d1 ∈ D1) (hd2 : d2 ∈ D2)
    (hF : TREES_3.isDTreeSet2 D1 D2 F) (hF2 : TREES_3.isDTreeSet D2 F2)
    (hp : FINSEQ_1.isFinSequenceOf F p) (hp2 : FINSEQ_1.isFinSequenceOf F2 p2)
    (hdom : RELAT_1.dom p2 = RELAT_1.dom p)
    (hval : ∀ i, i ∈ RELAT_1.dom p → ∀ T, T = FUNCT_1.apply p i →
      FUNCT_1.apply p2 i = TREES_3.proj2Tree D1 D2 T) :
    TREES_3.proj2Tree D1 D2 (joinDTree (pair d1 d2) p) = joinDTree d2 p2 := by
  have hD2 : D2 ≠ ∅ := fun h => (XBOOLE_0.empty_iff d2).mp (h ▸ hd2)
  have hdtp := TREES_3.finSeqOf_constitutedDTrees_isDTreeYielding (TREES_3.isDTreeSet_isConstitutedDTrees hF) hp
  have hdtp2 := TREES_3.finSeqOf_constitutedDTrees_isDTreeYielding (TREES_3.isDTreeSet_isConstitutedDTrees hF2) hp2
  have hjoin := joinDTree_isDecoratedTreeOf hF (ZFMISC_1.th87.mpr ⟨hd1, hd2⟩) hp
  have hL := TREES_3.proj2Tree_isDecoratedTreeOf hD2 hjoin
  have hR := joinDTree_isDecoratedTreeOf hF2 hd2 hp2
  have hdoms_eq : FUNCT_6.doms p = FUNCT_6.doms p2 := by
    refine FUNCT_1.th2 (FUNCT_6.doms_isFunction p) (FUNCT_6.doms_isFunction p2)
      (by rw [(TREES_3.th37 hp.1.1 hdtp).1, (TREES_3.th37 hp2.1.1 hdtp2).1, hdom]) fun i hi => ?_
    rw [(TREES_3.th37 hp.1.1 hdtp).1] at hi
    have hTi : TREES_3.isDecoratedTree2 D1 D2 (FUNCT_1.apply p i) :=
      hF.2 _ (hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨i, hi, rfl⟩))
    have hT2i : TREES_2.isDecoratedTreeOf D2 (FUNCT_1.apply p2 i) :=
      hF2.2 _ (hp2.2 _ ((FUNCT_1.def3 hp2.1.1.2).mpr ⟨i, hdom.symm ▸ hi, rfl⟩))
    rw [(FUNCT_6.th22 hp.1.1 hTi.1.1 hi rfl).2.1, (FUNCT_6.th22 hp2.1.1 hT2i.1.1 (hdom.symm ▸ hi) rfl).2.1,
        hval i hi _ rfl, (th24 hTi).2]
  have hdom_LR : RELAT_1.dom (TREES_3.proj2Tree D1 D2 (joinDTree (pair d1 d2) p)) =
      RELAT_1.dom (joinDTree d2 p2) := by
    rw [(th24 hjoin).2, th10 hp.1 hdtp, th10 hp2.1 hdtp2, hdoms_eq]
  have hlen : FINSEQ_1.len p = FINSEQ_1.len p2 :=
    FINSEQ_1.len_eq_of_dom hp.1 (FINSEQ_1.len_isNatural hp2.1) (hdom.symm.trans (FINSEQ_1.def3 hp2.1).symm)
  refine (dtree_ext hL.1 hR.1).mpr ⟨hdom_LR, fun q hq => ?_⟩
  rw [(th24 hjoin).2] at hq
  rw [(TREES_3.th39 hjoin hq).2]
  rcases (th11 (x := pair d1 d2) hp.1 hdtp).mp hq with rfl | ⟨i, T, r, hi, hT, hr, hlt, hTeq, rfl⟩
  · rw [(def4 hp.1 hdtp).2.2.1, (def4 hp2.1 hdtp2).2.2.1, XTUPLE_0.snd_pair]
  · have hdom_i := (lm2 hp.1 hi hlt).1
    have hT2 : TREES_3.isDecoratedTree2 D1 D2 T := hTeq.symm ▸ hF.2 _ (hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨_, hdom_i, rfl⟩))
    have hT2p := TREES_3.proj2Tree_isDecoratedTreeOf hD2 hT2
    rw [th12 hp.1 hdtp hi hT hr hlt hTeq, ← (TREES_3.th39 hT2 hr).2]
    have hr2 : r ∈ RELAT_1.dom (TREES_3.proj2Tree D1 D2 T) := (th24 hT2).2.symm ▸ hr
    exact (th12 hp2.1 hdtp2 hi hT2p.1 hr2 (hlen ▸ hlt) (hval _ hdom_i T hTeq).symm).symm

/-- `TREES_4:29`. -/
theorem th29 {D1 D2 d1 d2 F p : TarskiSet.{u}}
    (hd1 : d1 ∈ D1) (hd2 : d2 ∈ D2)
    (hF : TREES_3.isDTreeSet2 D1 D2 F) (hp : FINSEQ_1.isFinSequenceOf F p) :
    ∃ p1, FINSEQ_1.isFinSequenceOf (TREES_3.TreesOf D1) p1 ∧
      RELAT_1.dom p1 = RELAT_1.dom p ∧
      (∀ i, i ∈ RELAT_1.dom p → ∃ T, T ∈ F ∧ T = FUNCT_1.apply p i ∧ FUNCT_1.apply p1 i = TREES_3.proj1Tree D1 D2 T) ∧
      TREES_3.proj1Tree D1 D2 (joinDTree (pair d1 d2) p) = joinDTree d1 p1 := by
  have hD1 : D1 ≠ ∅ := fun h => (XBOOLE_0.empty_iff d1).mp (h ▸ hd1)
  obtain ⟨p1, hp1f, hp1dom, hp1app⟩ :=
    FUNCT_1.sch_Lambda (RELAT_1.dom p) (fun i => TREES_3.proj1Tree D1 D2 (FUNCT_1.apply p i))
  have hp1fs : FINSEQ_1.isFinSequence p1 :=
    ⟨hp1f, FINSEQ_1.len p, FINSEQ_1.len_isNatural hp.1, hp1dom.trans (FINSEQ_1.def3 hp.1).symm⟩
  have hp1Of : FINSEQ_1.isFinSequenceOf (TREES_3.TreesOf D1) p1 := by
    refine ⟨hp1fs, fun y hy => ?_⟩
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hp1f.2).mp hy
    have hi_p : i ∈ RELAT_1.dom p := hp1dom ▸ hi
    rw [hp1app i hi_p]
    exact TREES_3.def7 (TREES_3.proj1Tree_isDecoratedTreeOf hD1 (hF.2 _ (hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨i, hi_p, rfl⟩))))
  refine ⟨p1, hp1Of, hp1dom,
    fun i hi => ⟨FUNCT_1.apply p i, hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨i, hi, rfl⟩), rfl, hp1app i hi⟩,
    th27 hd1 hd2 hF (TREES_3.TreesOf_isDTreeSet hD1) hp hp1Of hp1dom (fun i hi T hT => by rw [hp1app i hi, hT])⟩

/-- `TREES_4:30`. -/
theorem th30 {D1 D2 d1 d2 F p : TarskiSet.{u}}
    (hd1 : d1 ∈ D1) (hd2 : d2 ∈ D2)
    (hF : TREES_3.isDTreeSet2 D1 D2 F) (hp : FINSEQ_1.isFinSequenceOf F p) :
    ∃ p2, FINSEQ_1.isFinSequenceOf (TREES_3.TreesOf D2) p2 ∧
      RELAT_1.dom p2 = RELAT_1.dom p ∧
      (∀ i, i ∈ RELAT_1.dom p → ∃ T, T ∈ F ∧ T = FUNCT_1.apply p i ∧ FUNCT_1.apply p2 i = TREES_3.proj2Tree D1 D2 T) ∧
      TREES_3.proj2Tree D1 D2 (joinDTree (pair d1 d2) p) = joinDTree d2 p2 := by
  have hD2 : D2 ≠ ∅ := fun h => (XBOOLE_0.empty_iff d2).mp (h ▸ hd2)
  obtain ⟨p2, hp2f, hp2dom, hp2app⟩ :=
    FUNCT_1.sch_Lambda (RELAT_1.dom p) (fun i => TREES_3.proj2Tree D1 D2 (FUNCT_1.apply p i))
  have hp2fs : FINSEQ_1.isFinSequence p2 :=
    ⟨hp2f, FINSEQ_1.len p, FINSEQ_1.len_isNatural hp.1, hp2dom.trans (FINSEQ_1.def3 hp.1).symm⟩
  have hp2Of : FINSEQ_1.isFinSequenceOf (TREES_3.TreesOf D2) p2 := by
    refine ⟨hp2fs, fun y hy => ?_⟩
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hp2f.2).mp hy
    have hi_p : i ∈ RELAT_1.dom p := hp2dom ▸ hi
    rw [hp2app i hi_p]
    exact TREES_3.def7 (TREES_3.proj2Tree_isDecoratedTreeOf hD2 (hF.2 _ (hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨i, hi_p, rfl⟩))))
  refine ⟨p2, hp2Of, hp2dom,
    fun i hi => ⟨FUNCT_1.apply p i, hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨i, hi, rfl⟩), rfl, hp2app i hi⟩,
    th28 hd1 hd2 hF (TREES_3.TreesOf_isDTreeSet hD2) hp hp2Of hp2dom (fun i hi T hT => by rw [hp2app i hi, hT])⟩

/-- `TREES_4:31`. -/
theorem th31 {D1 D2 d1 d2 p : TarskiSet.{u}}
    (hd1 : d1 ∈ D1) (hd2 : d2 ∈ D2)
    (hp : FINSEQ_1.isFinSequenceOf (TREES_3.FinTreesOf (ZFMISC_1.product D1 D2)) p) :
    ∃ p1, FINSEQ_1.isFinSequenceOf (TREES_3.FinTreesOf D1) p1 ∧
      RELAT_1.dom p1 = RELAT_1.dom p ∧
      (∀ i, i ∈ RELAT_1.dom p → ∃ T, T ∈ TREES_3.FinTreesOf (ZFMISC_1.product D1 D2) ∧
        T = FUNCT_1.apply p i ∧ FUNCT_1.apply p1 i = TREES_3.proj1Tree D1 D2 T) ∧
      TREES_3.proj1Tree D1 D2 (joinDTree (pair d1 d2) p) = joinDTree d1 p1 := by
  have hD1 : D1 ≠ ∅ := fun h => (XBOOLE_0.empty_iff d1).mp (h ▸ hd1)
  have hPne : ZFMISC_1.product D1 D2 ≠ ∅ :=
    fun h => (XBOOLE_0.empty_iff (pair d1 d2)).mp (h ▸ ZFMISC_1.th87.mpr ⟨hd1, hd2⟩)
  obtain ⟨p1, hp1Of, hp1dom, hp1val, hproj⟩ := th29 hd1 hd2 (TREES_3.FinTreesOf_isDTreeSet hPne) hp
  have hp1Fin : FINSEQ_1.isFinSequenceOf (TREES_3.FinTreesOf D1) p1 := by
    refine ⟨hp1Of.1, fun y hy => ?_⟩
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hp1Of.1.1.2).mp hy
    have hi_p : i ∈ RELAT_1.dom p := hp1dom ▸ hi
    obtain ⟨T, hTF, _, hEq⟩ := hp1val i hi_p
    obtain ⟨hTdt, hTfin⟩ := TREES_3.def8_iff.mp hTF
    rw [hEq]
    exact TREES_3.def8_iff.mpr ⟨TREES_3.proj1Tree_isDecoratedTreeOf hD1 hTdt, (th24 hTdt).1.symm ▸ hTfin⟩
  exact ⟨p1, hp1Fin, hp1dom, hp1val, hproj⟩

/-- `TREES_4:32`. -/
theorem th32 {D1 D2 d1 d2 p : TarskiSet.{u}}
    (hd1 : d1 ∈ D1) (hd2 : d2 ∈ D2)
    (hp : FINSEQ_1.isFinSequenceOf (TREES_3.FinTreesOf (ZFMISC_1.product D1 D2)) p) :
    ∃ p2, FINSEQ_1.isFinSequenceOf (TREES_3.FinTreesOf D2) p2 ∧
      RELAT_1.dom p2 = RELAT_1.dom p ∧
      (∀ i, i ∈ RELAT_1.dom p → ∃ T, T ∈ TREES_3.FinTreesOf (ZFMISC_1.product D1 D2) ∧
        T = FUNCT_1.apply p i ∧ FUNCT_1.apply p2 i = TREES_3.proj2Tree D1 D2 T) ∧
      TREES_3.proj2Tree D1 D2 (joinDTree (pair d1 d2) p) = joinDTree d2 p2 := by
  have hD2 : D2 ≠ ∅ := fun h => (XBOOLE_0.empty_iff d2).mp (h ▸ hd2)
  have hPne : ZFMISC_1.product D1 D2 ≠ ∅ :=
    fun h => (XBOOLE_0.empty_iff (pair d1 d2)).mp (h ▸ ZFMISC_1.th87.mpr ⟨hd1, hd2⟩)
  obtain ⟨p2, hp2Of, hp2dom, hp2val, hproj⟩ := th30 hd1 hd2 (TREES_3.FinTreesOf_isDTreeSet hPne) hp
  have hp2Fin : FINSEQ_1.isFinSequenceOf (TREES_3.FinTreesOf D2) p2 := by
    refine ⟨hp2Of.1, fun y hy => ?_⟩
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hp2Of.1.1.2).mp hy
    have hi_p : i ∈ RELAT_1.dom p := hp2dom ▸ hi
    obtain ⟨T, hTF, _, hEq⟩ := hp2val i hi_p
    obtain ⟨hTdt, hTfin⟩ := TREES_3.def8_iff.mp hTF
    rw [hEq]
    exact TREES_3.def8_iff.mpr ⟨TREES_3.proj2Tree_isDecoratedTreeOf hD2 hTdt, (th24 hTdt).2.symm ▸ hTfin⟩
  exact ⟨p2, hp2Fin, hp2dom, hp2val, hproj⟩

end TREES_4
