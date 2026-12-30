module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ENUMSET1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.FINSET_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3

@[expose] public section

/-!
# TREES_1 — Introduction to Trees

Translation of `vendor/mml/trees_1.miz` (Grzegorz Bancerek, 1989).

- All 56 numbered theorems (`th1`–`th56`, 0 canceled).
- All 14 definitions (`def1`–`def14`):
  prefix characterization (`def1`), `ProperPrefixes` (`def2`), `isTreeLike` (`def3`), `isTree`,
  `elementaryTree` (`def4`), `Leaves` (`def5`), `subtree` `T|p` (`def6`), `isLeaf` (`def7`),
  `isSubtree` (`def8`), `withReplacement` (`def9`), `isAntiChainOfPrefixesLike` (`def10`),
  `isAntiChainOfPrefixesOf` (`def11`), `height` (`def12`), `width` (`def13`),
  `TrivialInfiniteTree` (`def14`).
-/

namespace TREES_1

universe u

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Local helpers -/

private theorem eq_of_mem {X Y : TarskiSet.{u}} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  XBOOLE_0.def10.mpr ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

private theorem eq_of_sub {X Y : TarskiSet.{u}} (h1 : X ⊆ Y) (h2 : Y ⊆ X) : X = Y :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  FINSEQ_1.len_empty ▸ FINSEQ_1.len_isNatural FINSEQ_1.empty_isFinSequence

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h := FINSEQ_1.len_isNatural (FINSEQ_1.singletonSeq_isFinSequence (∅ : TarskiSet.{u}))
  rwa [((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence (∅ : TarskiSet.{u}))).mp rfl).1] at h

private theorem num2_isNatural : ORDINAL1.isNatural (CARD_1.num2 : TarskiSet.{u}) := by
  have h := FINSEQ_1.len_isNatural (FINSEQ_1.pairSeq_isFinSequence (∅ : TarskiSet.{u}) ∅)
  rwa [((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence (∅ : TarskiSet.{u}) ∅)).mp rfl).1] at h

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  XREAL_0.natural_isReal hn

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XCMPLX_0.isComplex n :=
  XREAL_0.real_isComplex (nat_isReal hn)

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XXREAL_0.isExtReal n :=
  XXREAL_0.real_isExtReal (nat_isReal hn)

private theorem nat_le_refl {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n ≤ᵉ n :=
  XXREAL_0.le_refl (nat_isExtReal hn)

private theorem nat_le_antisymm {a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (nat_isExtReal ha) (nat_isExtReal hb) h1 h2

private theorem nat_le_trans {a b c : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (hc : ORDINAL1.isNatural c) (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (nat_isExtReal ha) (nat_isExtReal hb) (nat_isExtReal hc) h1 h2

private theorem nat_le_total {a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    a ≤ᵉ b ∨ b ≤ᵉ a :=
  XXREAL_0.le_connected (nat_isExtReal ha) (nat_isExtReal hb)

private theorem nat_lt_of_le_of_lt {a b c : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (hc : ORDINAL1.isNatural c) (h1 : a ≤ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨nat_le_trans ha hb hc h1 h2.1, fun heq => h2.2 (nat_le_antisymm hb hc h2.1 (heq ▸ h1))⟩

private theorem nat_lt_of_lt_of_le {a b c : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (hc : ORDINAL1.isNatural c) (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c :=
  ⟨nat_le_trans ha hb hc h1.1 h2, fun heq => h1.2 (nat_le_antisymm ha hb h1.1 (heq.symm ▸ h2))⟩

private theorem zero_le_nat {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : (∅ : TarskiSet.{u}) ≤ᵉ n :=
  NAT_1.th2 hn

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨zero_le_nat one_isNatural, fun h => by
    have hm : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 _ _).mpr rfl
    rw [← h] at hm; exact (XBOOLE_0.empty_iff _).mp hm⟩

private theorem nat_add_zero {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n +ᶜ (∅ : TarskiSet.{u}) = n := by
  have h := FINSEQ_1.th22 (FINSEQ_2.constSeq_isFinSequence hn (∅ : TarskiSet.{u})) FINSEQ_1.empty_isFinSequence
  rw [(FINSEQ_1.th34 (FINSEQ_2.constSeq_isFinSequence hn (∅ : TarskiSet.{u}))).1, FINSEQ_2.constSeq_len hn, FINSEQ_1.len_empty] at h
  exact h.symm

private theorem nat_zero_add {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : ∅ +ᶜ n = n := by
  rw [XCMPLX_0.add_comm (nat_isComplex zero_isNatural) (nat_isComplex hn), nat_add_zero hn]

private theorem nat_le_add_right {a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    a ≤ᵉ a +ᶜ b := by
  have h := XREAL_1.th7 (nat_isReal ha) (nat_isReal ha) (nat_isReal zero_isNatural) (nat_isReal hb) (nat_le_refl ha) (zero_le_nat hb)
  rwa [nat_add_zero ha] at h

private theorem nat_lt_add_one {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n <ᵉ n +ᶜ FUNCT_3.one := by
  have h := XREAL_1.th8 (nat_isReal zero_isNatural) (nat_isReal one_isNatural) (nat_isReal hn) (nat_isReal hn) zero_lt_one (nat_le_refl hn)
  rwa [nat_zero_add hn, XCMPLX_0.add_comm (nat_isComplex one_isNatural) (nat_isComplex hn)] at h

private theorem mem_seg_isNatural {n k : TarskiSet.{u}} (hk : k ∈ FINSEQ_1.Seg n) :
    ORDINAL1.isNatural k :=
  ((FINSEQ_1.def1 n k).mp hk).1

private theorem one_eq_num1 : (FUNCT_3.one : TarskiSet.{u}) = CARD_1.num1 := by
  apply eq_of_mem; intro x
  show x ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ x ∈ ORDINAL1.succ (∅ : TarskiSet.{u})
  rw [TARSKI.def1, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
  exact ⟨Or.inr, fun h => h.elim (fun h0 => ((XBOOLE_0.empty_iff x).mp h0).elim) id⟩

private theorem apply_of_sub {f g x : TarskiSet.{u}} (_hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hsub : f ⊆ g) (hx : x ∈ RELAT_1.dom f) : FUNCT_1.apply f x = FUNCT_1.apply g x :=
  ((FUNCT_1.th1 hg.2).mp (hsub _ ((FUNCT_1.def2 (f := f) (x := x)).1 hx))).2

private theorem apply_eq_of_pair_mem {f x y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hxy : TARSKI.pair x y ∈ f) : y = FUNCT_1.apply f x :=
  ((FUNCT_1.th1 hf.2).mp hxy).2

private theorem are_equipotent_of_bijection {X Y g : TarskiSet.{u}}
    (hg : FUNCT_1.isFunction g) (hdom : RELAT_1.dom g = X) (hrng : RELAT_1.rng g = Y)
    (hinj : ∀ x1 x2, x1 ∈ X → x2 ∈ X → FUNCT_1.apply g x1 = FUNCT_1.apply g x2 → x1 = x2) :
    TARSKI.are_equipotent X Y := by
  refine ⟨g, fun x hx => ?_, fun y hy => ?_, fun x y z u hxy hzu => ?_⟩
  · have hxd : x ∈ RELAT_1.dom g := hdom.symm ▸ hx
    exact ⟨FUNCT_1.apply g x, hrng ▸ (FUNCT_1.def3 hg.2).mpr ⟨x, hxd, rfl⟩, (FUNCT_1.def2 (f := g) (x := x)).1 hxd⟩
  · obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hg.2).mp (hrng.symm ▸ hy)
    exact ⟨x, hdom ▸ hx, (FUNCT_1.def2 (f := g) (x := x)).1 hx⟩
  · have ⟨hx, hy⟩ := (FUNCT_1.th1 hg.2).mp hxy
    have ⟨hz, hu⟩ := (FUNCT_1.th1 hg.2).mp hzu
    exact ⟨fun hxz => hy.trans ((congrArg (FUNCT_1.apply g) hxz).trans hu.symm),
           fun hyu => hinj x z (hdom ▸ hx) (hdom ▸ hz) (hy.symm.trans (hyu.trans hu))⟩

private theorem are_equipotent_symm {X Y : TarskiSet.{u}} (h : TARSKI.are_equipotent X Y) :
    TARSKI.are_equipotent Y X := by
  obtain ⟨Z, h1, h2, h3⟩ := h
  refine ⟨RELAT_1.converse Z, fun y hy => ?_, fun x hx => ?_, fun y x u z hyx huz => ?_⟩
  · obtain ⟨x, hx, hxy⟩ := h2 y hy
    exact ⟨x, hx, (RELAT_1.def7 Z y x).mpr hxy⟩
  · obtain ⟨y, hy, hxy⟩ := h1 x hx
    exact ⟨y, hy, (RELAT_1.def7 Z y x).mpr hxy⟩
  · exact (h3 x y z u ((RELAT_1.def7 Z y x).mp hyx) ((RELAT_1.def7 Z u z).mp huz)).symm

private theorem card_isNatural_of_finite {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X) :
    ORDINAL1.isNatural (CARD_1.card X) := by
  obtain ⟨n, hn, heq⟩ := CARD_1.th43 hX
  have h1 : CARD_1.card X = n := ((CARD_1.th5 X n).mp heq).trans ((FINSEQ_1.th55 hn).symm.trans (FINSEQ_1.th57 hn))
  exact h1 ▸ hn

private theorem card_le_of_subset {X Y : TarskiSet.{u}} (hX : FINSET_1.isFinite X) (hY : FINSET_1.isFinite Y)
    (hsub : X ⊆ Y) : CARD_1.card X ≤ᵉ CARD_1.card Y :=
  (NAT_1.th39 (card_isNatural_of_finite hX) (card_isNatural_of_finite hY)).mpr (CARD_1.th11 hsub)

private theorem nat_add_left_cancel {a b c : TarskiSet.{u}} (ha : ORDINAL1.isNatural a)
    (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c) (h : a +ᶜ b = a +ᶜ c) : b = c := by
  have h1 : b +ᶜ a ≤ᵉ c +ᶜ a := by
    rw [XCMPLX_0.add_comm (nat_isComplex hb) (nat_isComplex ha), XCMPLX_0.add_comm (nat_isComplex hc) (nat_isComplex ha), h]
    exact nat_le_refl (NAT_1.add_isNatural ha hc)
  have h2 : c +ᶜ a ≤ᵉ b +ᶜ a := by
    rw [XCMPLX_0.add_comm (nat_isComplex hb) (nat_isComplex ha), XCMPLX_0.add_comm (nat_isComplex hc) (nat_isComplex ha), h]
    exact nat_le_refl (NAT_1.add_isNatural ha hc)
  exact nat_le_antisymm hb hc
    ((XREAL_1.th6 (nat_isReal hb) (nat_isReal hc) (nat_isReal ha)).mpr h1)
    ((XREAL_1.th6 (nat_isReal hc) (nat_isReal hb) (nat_isReal ha)).mpr h2)

private theorem finSeq_eq_of_len_apply {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hlen : FINSEQ_1.len p = FINSEQ_1.len q)
    (hval : ∀ k, k ∈ FINSEQ_1.Seg (FINSEQ_1.len p) → FUNCT_1.apply p k = FUNCT_1.apply q k) :
    p = q :=
  FUNCT_1.th2 hp.1 hq.1 ((FINSEQ_3.th29 hp hq).mp hlen) fun k hk => hval k ((FINSEQ_1.def3 hp) ▸ hk)

private theorem nonempty_ex {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) : ∃ x, x ∈ X :=
  Classical.byContradiction fun hall =>
    h (eq_of_mem fun x => ⟨fun hx => (hall ⟨x, hx⟩).elim, fun hx => ((XBOOLE_0.empty_iff x).mp hx).elim⟩)

private theorem empty_of_len_zero {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (h : FINSEQ_1.len p = ∅) : p = ∅ := by
  have hd : RELAT_1.dom p = ∅ :=
    ((FINSEQ_3.th29 hp FINSEQ_1.empty_isFinSequence).mp (h.trans FINSEQ_1.len_empty.symm)).trans RELAT_1.th38.1
  exact RELAT_1.th41 hp.1.1 (Or.inl hd)

private theorem len_singleton (x : TarskiSet.{u}) :
    FINSEQ_1.len (FINSEQ_1.singletonSeq x) = FUNCT_3.one :=
  ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).1

private theorem apply_singleton (x : TarskiSet.{u}) :
    FUNCT_1.apply (FINSEQ_1.singletonSeq x) FUNCT_3.one = x :=
  ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2

private theorem singleton_isFinSequenceOf {D x : TarskiSet.{u}} (hx : x ∈ D) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq x) := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence x
  refine ⟨hs, ?_⟩
  rw [((FINSEQ_1.th38 hs).mp rfl).2]
  intro y hy; rw [(TARSKI.def1 x y).mp hy]; exact hx

private theorem empty_isFinSequenceOf (D : TarskiSet.{u}) :
    FINSEQ_1.isFinSequenceOf D (∅ : TarskiSet.{u}) :=
  ⟨FINSEQ_1.empty_isFinSequence, by rw [RELAT_1.th38.2]; exact XBOOLE_1.th2⟩

private theorem concat_isFinSequenceOf {D p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D q) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.concat p q) := by
  refine ⟨FINSEQ_1.concat_isFinSequence hp.1 hq.1, ?_⟩
  rw [FINSEQ_1.th31 hp.1 hq.1]
  intro y hy
  rcases (XBOOLE_0.def3 _ _ y).mp hy with h1 | h2
  · exact hp.2 y h1
  · exact hq.2 y h2

private theorem nat_lt_one_iff {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    k <ᵉ FUNCT_3.one ↔ k = ∅ := by
  constructor
  · intro hlt
    have h0 : k ≤ᵉ ∅ := (NAT_1.th13 hk zero_isNatural).mp (by rwa [nat_zero_add one_isNatural])
    exact nat_le_antisymm hk zero_isNatural h0 (zero_le_nat hk)
  · rintro rfl; exact zero_lt_one

private theorem one_add_one_eq_num2 : (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one = CARD_1.num2 := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence (∅ : TarskiSet.{u})
  have h1 : FINSEQ_1.len (FINSEQ_1.pairSeq (∅ : TarskiSet.{u}) ∅) = CARD_1.num2 :=
    ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence (∅ : TarskiSet.{u}) ∅)).mp rfl).1
  change FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.singletonSeq (∅ : TarskiSet.{u})) (FINSEQ_1.singletonSeq ∅)) = CARD_1.num2 at h1
  rw [FINSEQ_1.th22 hs hs, len_singleton (∅ : TarskiSet.{u})] at h1
  exact h1

private theorem nat_lt_two_iff {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    k <ᵉ CARD_1.num2 ↔ k = ∅ ∨ k = FUNCT_3.one := by
  constructor
  · intro hlt
    rw [← one_add_one_eq_num2] at hlt
    have hle : k ≤ᵉ FUNCT_3.one := (NAT_1.th13 hk one_isNatural).mp hlt
    by_cases heq : k = FUNCT_3.one
    · exact Or.inr heq
    · exact Or.inl ((nat_lt_one_iff hk).mp ⟨hle, heq⟩)
  · rintro (rfl | rfl)
    · exact nat_lt_of_lt_of_le zero_isNatural one_isNatural num2_isNatural zero_lt_one
        (one_add_one_eq_num2 ▸ nat_le_add_right one_isNatural one_isNatural)
    · rw [← one_add_one_eq_num2]; exact nat_lt_add_one one_isNatural

/-! ## Prefixes, proper prefixes, and `ProperPrefixes` (`Def1`–`Def2`, `Th1`–`Th18`) -/

/-- `TREES_1:def 1` — For FinSequences `p, q`, `p ⊆ q ↔ ∃ n ∈ NAT, p = q | Seg n`. -/
theorem def1 {p q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) :
    p ⊆ q ↔ ∃ n, ORDINAL1.isNatural n ∧ p = FINSEQ_1.cut q n := by
  constructor
  · intro hsub
    exact ⟨FINSEQ_1.len p, FINSEQ_1.len_isNatural hp, (FINSEQ_3.th113 hp hq hsub).symm⟩
  · rintro ⟨n, _, rfl⟩
    exact RELAT_1.th59

/-- `TREES_1:1` (`Th1`) — `p ⊆ q ↔ ∃ r, isFinSequence r ∧ q = p ^ r`. -/
theorem th1 {p q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) :
    p ⊆ q ↔ ∃ r, FINSEQ_1.isFinSequence r ∧ q = FINSEQ_1.concat p r := by
  constructor
  · intro hsub
    have hdom_sub : RELAT_1.dom p ⊆ RELAT_1.dom q := (RELAT_1.th11 hsub).1
    have hle : FINSEQ_1.len p ≤ᵉ FINSEQ_1.len q := (FINSEQ_3.th30 hp hq).mpr hdom_sub
    obtain ⟨m, hm, hlen_q⟩ := NAT_1.th10 (FINSEQ_1.len_isNatural hp) (FINSEQ_1.len_isNatural hq) hle
    obtain ⟨r, hr_fn, hr_dom, hr_val⟩ :=
      FUNCT_1.sch_Lambda (FINSEQ_1.Seg m) (fun k => FUNCT_1.apply q (FINSEQ_1.len p +ᶜ k))
    have hr : FINSEQ_1.isFinSequence r := ⟨hr_fn, m, hm, hr_dom⟩
    have hr_len : FINSEQ_1.len r = m :=
      FINSEQ_1.th6 (FINSEQ_1.len_isNatural hr) hm ((FINSEQ_1.def3 hr).trans hr_dom)
    have hpr := FINSEQ_1.concat_isFinSequence hp hr
    have hlen_eq : FINSEQ_1.len q = FINSEQ_1.len (FINSEQ_1.concat p r) := by
      rw [FINSEQ_1.th22 hp hr, hr_len, hlen_q]
    refine ⟨r, hr, finSeq_eq_of_len_apply hq hpr hlen_eq fun k hk => ?_⟩
    have hkN := mem_seg_isNatural hk
    have ⟨h1k, hkq⟩ := (FINSEQ_1.th1 hkN).mp hk
    rcases nat_le_total hkN (FINSEQ_1.len_isNatural hp) with hkp | hpk
    · have hkP : k ∈ RELAT_1.dom p := (FINSEQ_3.th25 hp hkN).mpr ⟨h1k, hkp⟩
      rw [(FINSEQ_1.def7 hp hr).2.1 k hkP]
      exact (apply_of_sub hp.1 hq.1 hsub hkP).symm
    · by_cases hkeq : k = FINSEQ_1.len p
      · subst hkeq
        have hkP : FINSEQ_1.len p ∈ RELAT_1.dom p := (FINSEQ_3.th25 hp (FINSEQ_1.len_isNatural hp)).mpr ⟨h1k, nat_le_refl (FINSEQ_1.len_isNatural hp)⟩
        rw [(FINSEQ_1.def7 hp hr).2.1 _ hkP]
        exact (apply_of_sub hp.1 hq.1 hsub hkP).symm
      · have hlt : FINSEQ_1.len p <ᵉ k := ⟨hpk, fun h => hkeq h.symm⟩
        obtain ⟨j, hjN, hkj⟩ := NAT_1.th10 (FINSEQ_1.len_isNatural hp) hkN hpk
        have hj0 : j ≠ ∅ := fun h0 => by
          rw [h0, nat_add_zero (FINSEQ_1.len_isNatural hp)] at hkj
          exact hkeq hkj
        have h1j : FUNCT_3.one ≤ᵉ j := by
          rcases NAT_1.th6 hjN with h0 | ⟨j', hj', rfl⟩
          · exact (hj0 h0).elim
          · rw [XCMPLX_0.add_comm (nat_isComplex hj') (nat_isComplex one_isNatural)]
            exact nat_le_add_right one_isNatural hj'
        have hjm : j ≤ᵉ m := by
          have h1 : FINSEQ_1.len p +ᶜ j ≤ᵉ FINSEQ_1.len p +ᶜ m := hkj.symm ▸ hlen_q.symm ▸ hkq
          rw [XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hp)) (nat_isComplex hjN),
              XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hp)) (nat_isComplex hm)] at h1
          exact (XREAL_1.th6 (nat_isReal hjN) (nat_isReal hm) (nat_isReal (FINSEQ_1.len_isNatural hp))).mpr h1
        have hjS : j ∈ FINSEQ_1.Seg m := (FINSEQ_1.th1 hjN).mpr ⟨h1j, hjm⟩
        have hjR : j ∈ RELAT_1.dom r := hr_dom.symm ▸ hjS
        rw [hkj, (FINSEQ_1.def7 hp hr).2.2 j hjR, hr_val j hjS]
  · rintro ⟨r, hr, rfl⟩
    intro z hz
    obtain ⟨k, y, rfl⟩ := hp.1.1 z hz
    have hkP : k ∈ RELAT_1.dom p := (RELAT_1.dom_iff p k).mpr ⟨y, hz⟩
    have hy : y = FUNCT_1.apply p k := apply_eq_of_pair_mem hp.1 hz
    have hkc : k ∈ RELAT_1.dom (FINSEQ_1.concat p r) := by
      have hkN := mem_seg_isNatural ((FINSEQ_1.def3 hp) ▸ hkP)
      have ⟨h1k, hkp⟩ := (FINSEQ_3.th25 hp hkN).mp hkP
      exact (FINSEQ_3.th25 (FINSEQ_1.concat_isFinSequence hp hr) hkN).mpr
        ⟨h1k, by
          rw [FINSEQ_1.th22 hp hr]
          exact nat_le_trans hkN (FINSEQ_1.len_isNatural hp)
            (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp) (FINSEQ_1.len_isNatural hr)) hkp
            (nat_le_add_right (FINSEQ_1.len_isNatural hp) (FINSEQ_1.len_isNatural hr))⟩
    rw [hy, ← (FINSEQ_1.def7 hp hr).2.1 k hkP]
    exact (FUNCT_1.def2 (f := FINSEQ_1.concat p r) (x := k)).1 hkc

/-- `TREES_1:2` (`Th2`) — `p ⊆ q ∧ len p = len q → p = q`. -/
theorem th2 {p q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hsub : p ⊆ q) (hlen : FINSEQ_1.len p = FINSEQ_1.len q) : p = q :=
  FUNCT_1.th2 hp.1 hq.1 ((FINSEQ_3.th29 hp hq).mp hlen) fun _ hk => apply_of_sub hp.1 hq.1 hsub hk

/-- `TREES_1:3` (`Th3`) — `<*x*> ⊆ <*y*> ↔ x = y`. -/
theorem th3 (x y : TarskiSet.{u}) :
    FINSEQ_1.singletonSeq x ⊆ FINSEQ_1.singletonSeq y ↔ x = y := by
  constructor
  · intro hsub
    have heq := th2 (FINSEQ_1.singletonSeq_isFinSequence x) (FINSEQ_1.singletonSeq_isFinSequence y)
      hsub ((len_singleton x).trans (len_singleton y).symm)
    have h1 := congrArg (fun f => FUNCT_1.apply f FUNCT_3.one) heq
    rwa [apply_singleton x, apply_singleton y] at h1
  · rintro rfl; exact fun _ h => h

/-- `TREES_1:4` (`Th4`) — For finite sets `p, q`, `p, q are_c=-comparable ∧ card p = card q → p = q`. -/
theorem th4 {p q : TarskiSet.{u}} (hp : FINSET_1.isFinite p) (hq : FINSET_1.isFinite q)
    (hcomp : XBOOLE_0.are_ccomparable p q) (hcard : CARD_1.card p = CARD_1.card q) : p = q := by
  rcases hcomp with hsub | hsub
  · by_cases heq : p = q
    · exact heq
    · exfalso
      have hlt := (CARD_2.th48 hp hq ⟨hsub, heq⟩).1
      exact hlt.2 hcard
  · by_cases heq : q = p
    · exact heq.symm
    · exfalso
      have hlt := (CARD_2.th48 hq hp ⟨hsub, heq⟩).1
      exact hlt.2 hcard.symm

/-- `TREES_1:5` (`Th5`) — `<*x*>, <*y*> are_c=-comparable → x = y`. -/
theorem th5 {x y : TarskiSet.{u}}
    (h : XBOOLE_0.are_ccomparable (FINSEQ_1.singletonSeq x) (FINSEQ_1.singletonSeq y)) : x = y := by
  rcases h with h1 | h2
  · exact (th3 x y).mp h1
  · exact ((th3 y x).mp h2).symm

/-- `TREES_1:6` (`Th6`) — For finite sets `p, q`, `p ⊂ q → card p < card q`. -/
theorem th6 {p q : TarskiSet.{u}} (hp : FINSET_1.isFinite p) (hq : FINSET_1.isFinite q)
    (hssub : XBOOLE_0.ssubset p q) : CARD_1.card p <ᵉ CARD_1.card q :=
  (CARD_2.th48 hp hq hssub).1

/-- `TREES_1:7` (`Th7`) — `p1 ^ <*x*> ⊆ p2 → p1 ⊂ p2`. -/
theorem th7 {p1 p2 x : TarskiSet.{u}} (hp1 : FINSEQ_1.isFinSequence p1) (hp2 : FINSEQ_1.isFinSequence p2)
    (h : FINSEQ_1.concat p1 (FINSEQ_1.singletonSeq x) ⊆ p2) : XBOOLE_0.ssubset p1 p2 := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence x
  have h1s : p1 ⊆ FINSEQ_1.concat p1 (FINSEQ_1.singletonSeq x) :=
    (th1 hp1 (FINSEQ_1.concat_isFinSequence hp1 hs)).mpr ⟨FINSEQ_1.singletonSeq x, hs, rfl⟩
  refine ⟨XBOOLE_1.th1 h1s h, fun heq => ?_⟩
  subst heq
  have hle : FINSEQ_1.len (FINSEQ_1.concat p1 (FINSEQ_1.singletonSeq x)) ≤ᵉ FINSEQ_1.len p1 :=
    (FINSEQ_3.th30 (FINSEQ_1.concat_isFinSequence hp1 hs) hp1).mpr (RELAT_1.th11 h).1
  rw [FINSEQ_1.th22 hp1 hs, len_singleton] at hle
  exact (nat_lt_of_lt_of_le (FINSEQ_1.len_isNatural hp1) (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp1) one_isNatural)
    (FINSEQ_1.len_isNatural hp1) (nat_lt_add_one (FINSEQ_1.len_isNatural hp1)) hle).2 rfl

/-- `TREES_1:8` (`Th8`) — `p1 ⊆ p2 → p1 ⊂ p2 ^ <*x*>`. -/
theorem th8 {p1 p2 x : TarskiSet.{u}} (hp1 : FINSEQ_1.isFinSequence p1) (hp2 : FINSEQ_1.isFinSequence p2)
    (h : p1 ⊆ p2) : XBOOLE_0.ssubset p1 (FINSEQ_1.concat p2 (FINSEQ_1.singletonSeq x)) := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence x
  have h2s := FINSEQ_1.concat_isFinSequence hp2 hs
  have hsub : p2 ⊆ FINSEQ_1.concat p2 (FINSEQ_1.singletonSeq x) := (th1 hp2 h2s).mpr ⟨FINSEQ_1.singletonSeq x, hs, rfl⟩
  refine ⟨XBOOLE_1.th1 h hsub, fun heq => ?_⟩
  have hle : FINSEQ_1.len p1 ≤ᵉ FINSEQ_1.len p2 := (FINSEQ_3.th30 hp1 hp2).mpr (RELAT_1.th11 h).1
  rw [heq, FINSEQ_1.th22 hp2 hs, len_singleton] at hle
  exact (nat_lt_of_lt_of_le (FINSEQ_1.len_isNatural hp2) (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp2) one_isNatural)
    (FINSEQ_1.len_isNatural hp2) (nat_lt_add_one (FINSEQ_1.len_isNatural hp2)) hle).2 rfl

/-- `TREES_1:9` (`Th9`) — `p1 ⊂ p2 ^ <*x*> → p1 ⊆ p2`. -/
theorem th9 {p1 p2 x : TarskiSet.{u}} (hp1 : FINSEQ_1.isFinSequence p1) (hp2 : FINSEQ_1.isFinSequence p2)
    (h : XBOOLE_0.ssubset p1 (FINSEQ_1.concat p2 (FINSEQ_1.singletonSeq x))) : p1 ⊆ p2 := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence x
  have h2s := FINSEQ_1.concat_isFinSequence hp2 hs
  have hle_c : FINSEQ_1.len p1 ≤ᵉ FINSEQ_1.len (FINSEQ_1.concat p2 (FINSEQ_1.singletonSeq x)) :=
    (FINSEQ_3.th30 hp1 h2s).mpr (RELAT_1.th11 h.1).1
  have hne_len : FINSEQ_1.len p1 ≠ FINSEQ_1.len (FINSEQ_1.concat p2 (FINSEQ_1.singletonSeq x)) :=
    fun heq => h.2 (th2 hp1 h2s h.1 heq)
  rw [FINSEQ_1.th22 hp2 hs, len_singleton] at hle_c hne_len
  have hle : FINSEQ_1.len p1 ≤ᵉ FINSEQ_1.len p2 :=
    (NAT_1.th13 (FINSEQ_1.len_isNatural hp1) (FINSEQ_1.len_isNatural hp2)).mp ⟨hle_c, hne_len⟩
  intro z hz
  obtain ⟨k, y, rfl⟩ := hp1.1.1 z hz
  have hk1 : k ∈ RELAT_1.dom p1 := (RELAT_1.dom_iff p1 k).mpr ⟨y, hz⟩
  have hkN := mem_seg_isNatural ((FINSEQ_1.def3 hp1) ▸ hk1)
  have ⟨h1k, hkp1⟩ := (FINSEQ_3.th25 hp1 hkN).mp hk1
  have hk2 : k ∈ RELAT_1.dom p2 := (FINSEQ_3.th25 hp2 hkN).mpr
    ⟨h1k, nat_le_trans hkN (FINSEQ_1.len_isNatural hp1) (FINSEQ_1.len_isNatural hp2) hkp1 hle⟩
  have hy : y = FUNCT_1.apply p1 k := apply_eq_of_pair_mem hp1.1 hz
  have hy2 : FUNCT_1.apply p1 k = FUNCT_1.apply p2 k := by
    rw [apply_of_sub hp1.1 h2s.1 h.1 hk1, (FINSEQ_1.def7 hp2 hs).2.1 k hk2]
  rw [hy, hy2]
  exact (FUNCT_1.def2 (f := p2) (x := k)).1 hk2

/-- `TREES_1:10` (`Th10`) — `(∅ ⊂ p2 ∨ p2 ≠ ∅) → p1 ⊂ p1 ^ p2`. -/
theorem th10 {p1 p2 : TarskiSet.{u}} (hp1 : FINSEQ_1.isFinSequence p1) (hp2 : FINSEQ_1.isFinSequence p2)
    (h : XBOOLE_0.ssubset (∅ : TarskiSet.{u}) p2 ∨ p2 ≠ ∅) :
    XBOOLE_0.ssubset p1 (FINSEQ_1.concat p1 p2) := by
  have hne : p2 ≠ ∅ := h.elim (fun hs => fun h0 => hs.2 h0.symm) id
  have h12 := FINSEQ_1.concat_isFinSequence hp1 hp2
  refine ⟨(th1 hp1 h12).mpr ⟨p2, hp2, rfl⟩, fun heq => ?_⟩
  have hlen : FINSEQ_1.len p1 = FINSEQ_1.len p1 +ᶜ FINSEQ_1.len p2 := by
    conv => lhs; rw [heq]
    exact FINSEQ_1.th22 hp1 hp2
  have hl2 : FINSEQ_1.len p2 = ∅ :=
    (nat_add_left_cancel (FINSEQ_1.len_isNatural hp1) zero_isNatural (FINSEQ_1.len_isNatural hp2)
      ((nat_add_zero (FINSEQ_1.len_isNatural hp1)).trans hlen)).symm
  exact hne (empty_of_len_zero hp2 hl2)

/-- `TREES_1:def 2` — `ProperPrefixes p = { q | q is FinSequence ∧ q ⊂ p }`. -/
noncomputable def ProperPrefixes (p : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool p) (fun q => FINSEQ_1.isFinSequence q ∧ XBOOLE_0.ssubset q p))

theorem def2 (p x : TarskiSet.{u}) :
    x ∈ ProperPrefixes p ↔ ∃ q, FINSEQ_1.isFinSequence q ∧ x = q ∧ XBOOLE_0.ssubset q p := by
  have hspec := Classical.choose_spec
    (XBOOLE_0.sch_separation (ZFMISC_1.bool p) (fun q => FINSEQ_1.isFinSequence q ∧ XBOOLE_0.ssubset q p)) x
  rw [ProperPrefixes, hspec, ZFMISC_1.def1]
  constructor
  · rintro ⟨_, hx, hss⟩; exact ⟨x, hx, rfl, hss⟩
  · rintro ⟨q, hq, rfl, hss⟩; exact ⟨hss.1, hq, hss⟩

/-- `TREES_1:11` (`Th11`) — `x ∈ ProperPrefixes p → x is FinSequence`. -/
theorem th11 {p x : TarskiSet.{u}} (hx : x ∈ ProperPrefixes p) : FINSEQ_1.isFinSequence x := by
  obtain ⟨q, hq, rfl, _⟩ := (def2 p x).mp hx; exact hq

/-- `TREES_1:12` (`Th12`) — For FinSequence `p`, `p ∈ ProperPrefixes q ↔ p ⊂ q`. -/
theorem th12 {p q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    p ∈ ProperPrefixes q ↔ XBOOLE_0.ssubset p q := by
  rw [def2]
  exact ⟨fun ⟨_, _, heq, hss⟩ => heq ▸ hss, fun hss => ⟨p, hp, rfl, hss⟩⟩

/-- `TREES_1:13` (`Th13`) — `p ∈ ProperPrefixes q → len p < len q`. -/
theorem th13 {p q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (h : p ∈ ProperPrefixes q) : FINSEQ_1.len p <ᵉ FINSEQ_1.len q := by
  have hss := (th12 hp).mp h
  exact ⟨(FINSEQ_3.th30 hp hq).mpr (RELAT_1.th11 hss.1).1, fun heq => hss.2 (th2 hp hq hss.1 heq)⟩

/-- `TREES_1:14` (`Th14`) — `q ^ r ∈ ProperPrefixes p → q ∈ ProperPrefixes p`. -/
theorem th14 {p q r : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hq : FINSEQ_1.isFinSequence q) (hr : FINSEQ_1.isFinSequence r)
    (h : FINSEQ_1.concat q r ∈ ProperPrefixes p) : q ∈ ProperPrefixes p := by
  have hqr := FINSEQ_1.concat_isFinSequence hq hr
  have hss := (th12 hqr).mp h
  have hsub : q ⊆ FINSEQ_1.concat q r := (th1 hq hqr).mpr ⟨r, hr, rfl⟩
  refine (th12 hq).mpr ⟨XBOOLE_1.th1 hsub hss.1, fun heq => ?_⟩
  subst heq
  exact hss.2 (eq_of_sub hss.1 hsub)

/-- `TREES_1:15` (`Th15`) — `ProperPrefixes ∅ = ∅`. -/
theorem th15 : ProperPrefixes (∅ : TarskiSet.{u}) = ∅ := by
  apply eq_of_mem; intro x
  constructor
  · intro hx
    obtain ⟨q, _, rfl, hss⟩ := (def2 ∅ x).mp hx
    exact (hss.2 (eq_of_sub hss.1 XBOOLE_1.th2)).elim
  · intro hx; exact ((XBOOLE_0.empty_iff x).mp hx).elim

/-- `TREES_1:16` (`Th16`) — `ProperPrefixes <*x*> = {∅}`. -/
theorem th16 (x : TarskiSet.{u}) :
    ProperPrefixes (FINSEQ_1.singletonSeq x) = TARSKI.singleton (∅ : TarskiSet.{u}) := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence x
  apply eq_of_mem; intro q
  rw [def2, TARSKI.def1]
  constructor
  · rintro ⟨q', hq', rfl, hss⟩
    have hlt := th13 hq' hs ((th12 hq').mpr hss)
    rw [len_singleton] at hlt
    exact empty_of_len_zero hq' ((nat_lt_one_iff (FINSEQ_1.len_isNatural hq')).mp hlt)
  · rintro rfl
    refine ⟨∅, FINSEQ_1.empty_isFinSequence, rfl, XBOOLE_1.th2, fun h0 => ?_⟩
    have h1 := congrArg FINSEQ_1.len h0
    rw [FINSEQ_1.len_empty, len_singleton] at h1
    exact zero_lt_one.2 h1

/-- `TREES_1:17` (`Th17`) — `p ⊆ q → ProperPrefixes p ⊆ ProperPrefixes q`. -/
theorem th17 {p q : TarskiSet.{u}} (h : p ⊆ q) : ProperPrefixes p ⊆ ProperPrefixes q := by
  intro x hx
  obtain ⟨r, hr, rfl, hss⟩ := (def2 p x).mp hx
  refine (th12 hr).mpr ⟨XBOOLE_1.th1 hss.1 h, fun heq => ?_⟩
  subst heq
  exact hss.2 (eq_of_sub hss.1 h)

/-- `TREES_1:18` (`Th18`) — `q ∈ ProperPrefixes p ∧ r ∈ ProperPrefixes p → q, r are_c=-comparable`. -/
theorem th18 {p q r : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hq : FINSEQ_1.isFinSequence q) (hr : FINSEQ_1.isFinSequence r)
    (hqp : q ∈ ProperPrefixes p) (hrp : r ∈ ProperPrefixes p) :
    XBOOLE_0.are_ccomparable q r := by
  have hqs := ((th12 hq).mp hqp).1
  have hrs := ((th12 hr).mp hrp).1
  rcases nat_le_total (FINSEQ_1.len_isNatural hq) (FINSEQ_1.len_isNatural hr) with hle | hle
  · left
    intro z hz
    obtain ⟨k, y, rfl⟩ := hq.1.1 z hz
    have hkq : k ∈ RELAT_1.dom q := (RELAT_1.dom_iff q k).mpr ⟨y, hz⟩
    have hkN := mem_seg_isNatural ((FINSEQ_1.def3 hq) ▸ hkq)
    have ⟨h1k, hkl⟩ := (FINSEQ_3.th25 hq hkN).mp hkq
    have hkr : k ∈ RELAT_1.dom r := (FINSEQ_3.th25 hr hkN).mpr
      ⟨h1k, nat_le_trans hkN (FINSEQ_1.len_isNatural hq) (FINSEQ_1.len_isNatural hr) hkl hle⟩
    have hy : y = FUNCT_1.apply q k := apply_eq_of_pair_mem hq.1 hz
    have heq : FUNCT_1.apply q k = FUNCT_1.apply r k :=
      (apply_of_sub hq.1 hp.1 hqs hkq).trans (apply_of_sub hr.1 hp.1 hrs hkr).symm
    rw [hy, heq]; exact (FUNCT_1.def2 (f := r) (x := k)).1 hkr
  · right
    intro z hz
    obtain ⟨k, y, rfl⟩ := hr.1.1 z hz
    have hkr : k ∈ RELAT_1.dom r := (RELAT_1.dom_iff r k).mpr ⟨y, hz⟩
    have hkN := mem_seg_isNatural ((FINSEQ_1.def3 hr) ▸ hkr)
    have ⟨h1k, hkl⟩ := (FINSEQ_3.th25 hr hkN).mp hkr
    have hkq : k ∈ RELAT_1.dom q := (FINSEQ_3.th25 hq hkN).mpr
      ⟨h1k, nat_le_trans hkN (FINSEQ_1.len_isNatural hr) (FINSEQ_1.len_isNatural hq) hkl hle⟩
    have hy : y = FUNCT_1.apply r k := apply_eq_of_pair_mem hr.1 hz
    have heq : FUNCT_1.apply r k = FUNCT_1.apply q k :=
      (apply_of_sub hr.1 hp.1 hrs hkr).trans (apply_of_sub hq.1 hp.1 hqs hkq).symm
    rw [hy, heq]; exact (FUNCT_1.def2 (f := q) (x := k)).1 hkq

/-! ## `Tree-like`, `Tree`, `elementary_tree`, `Leaves`, `T|p`, `with-replacement` (`Def3`–`Def9`, `Th19`–`Th33`) -/

/-- `TREES_1:def 3` — `X is Tree-like`. -/
def isTreeLike (X : TarskiSet.{u}) : Prop :=
  X ⊆ FINSEQ_1.finSeqs ORDINAL1.omega ∧
  (∀ p, FINSEQ_1.isFinSequenceOf ORDINAL1.omega p → p ∈ X → ProperPrefixes p ⊆ X) ∧
  (∀ p k n, FINSEQ_1.isFinSequenceOf ORDINAL1.omega p → ORDINAL1.isNatural k → ORDINAL1.isNatural n →
    FINSEQ_1.concat p (FINSEQ_1.singletonSeq k) ∈ X → n ≤ᵉ k →
    FINSEQ_1.concat p (FINSEQ_1.singletonSeq n) ∈ X)

/-- `TREES_1:mode Tree` — a nonempty `Tree-like` set. -/
def isTree (T : TarskiSet.{u}) : Prop :=
  isTreeLike T ∧ T ≠ (∅ : TarskiSet.{u})

/-- `TREES_1:19` (`Th19`) — `x ∈ T → x is FinSequence of NAT`. -/
theorem th19 {T x : TarskiSet.{u}} (hT : isTree T) (hx : x ∈ T) :
    FINSEQ_1.isFinSequenceOf ORDINAL1.omega x :=
  (FINSEQ_1.def11 ORDINAL1.omega x).mp (hT.1.1 x hx)

/-- `TREES_1:20` (`Th20`) — `p ∈ T ∧ q ⊆ p → q ∈ T`. -/
theorem th20 {T p q : TarskiSet.{u}} (hT : isTree T) (hq : FINSEQ_1.isFinSequence q)
    (hpT : p ∈ T) (hqp : q ⊆ p) : q ∈ T := by
  by_cases heq : q = p
  · exact heq ▸ hpT
  · exact hT.1.2.1 p (th19 hT hpT) hpT q ((th12 hq).mpr ⟨hqp, heq⟩)

/-- `TREES_1:21` (`Th21`) — `q ^ r ∈ T → q ∈ T`. -/
theorem th21 {T q r : TarskiSet.{u}} (hT : isTree T) (hq : FINSEQ_1.isFinSequence q)
    (hr : FINSEQ_1.isFinSequence r) (h : FINSEQ_1.concat q r ∈ T) : q ∈ T :=
  th20 hT hq h ((th1 hq (FINSEQ_1.concat_isFinSequence hq hr)).mpr ⟨r, hr, rfl⟩)

/-- `TREES_1:22` (`Th22`) — `∅ ∈ T`. -/
theorem th22 {T : TarskiSet.{u}} (hT : isTree T) : (∅ : TarskiSet.{u}) ∈ T := by
  obtain ⟨p, hpT⟩ := nonempty_ex hT.2
  exact th20 hT FINSEQ_1.empty_isFinSequence hpT XBOOLE_1.th2

/-- `TREES_1:23` (`Th23`) — `{∅} is Tree`. -/
theorem th23 : isTree (TARSKI.singleton (∅ : TarskiSet.{u})) := by
  refine ⟨⟨fun x hx => (TARSKI.def1 _ x).mp hx ▸ (FINSEQ_1.def11 ORDINAL1.omega ∅).mpr (empty_isFinSequenceOf _),
    fun p _ hp => by rw [(TARSKI.def1 _ p).mp hp, th15]; exact XBOOLE_1.th2,
    fun p k _ hp _ _ hmem _ => by
      exfalso
      have h0 := (TARSKI.def1 _ _).mp hmem
      have hl := congrArg FINSEQ_1.len h0
      rw [FINSEQ_1.th22 hp.1 (FINSEQ_1.singletonSeq_isFinSequence k), len_singleton, FINSEQ_1.len_empty] at hl
      have hge := nat_lt_of_le_of_lt zero_isNatural (FINSEQ_1.len_isNatural hp.1)
        (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp.1) one_isNatural)
        (zero_le_nat (FINSEQ_1.len_isNatural hp.1)) (nat_lt_add_one (FINSEQ_1.len_isNatural hp.1))
      exact hge.2 hl.symm⟩,
    fun h0 => by
      have hm : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
      rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm⟩

/-- `TREES_1:24` (`Th24`) — `T ∪ T1 is Tree`. -/
theorem th24 {T T1 : TarskiSet.{u}} (hT : isTree T) (hT1 : isTree T1) : isTree (T ∪ T1) := by
  refine ⟨⟨fun x hx => ((XBOOLE_0.def3 T T1 x).mp hx).elim (hT.1.1 x) (hT1.1.1 x),
    fun p hp hmem x hx => by
      rcases (XBOOLE_0.def3 T T1 p).mp hmem with h1 | h2
      · exact (XBOOLE_0.def3 T T1 x).mpr (Or.inl (hT.1.2.1 p hp h1 x hx))
      · exact (XBOOLE_0.def3 T T1 x).mpr (Or.inr (hT1.1.2.1 p hp h2 x hx)),
    fun p k n hp hk hn hmem hle => by
      rcases (XBOOLE_0.def3 T T1 _).mp hmem with h1 | h2
      · exact (XBOOLE_0.def3 T T1 _).mpr (Or.inl (hT.1.2.2 p k n hp hk hn h1 hle))
      · exact (XBOOLE_0.def3 T T1 _).mpr (Or.inr (hT1.1.2.2 p k n hp hk hn h2 hle))⟩,
    fun h0 => by
      have hm : (∅ : TarskiSet.{u}) ∈ T ∪ T1 := (XBOOLE_0.def3 T T1 ∅).mpr (Or.inl (th22 hT))
      rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm⟩

/-- `TREES_1:25` (`Th25`) — `T ∩ T1 is Tree`. -/
theorem th25 {T T1 : TarskiSet.{u}} (hT : isTree T) (hT1 : isTree T1) : isTree (T ∩ T1) := by
  refine ⟨⟨fun x hx => hT.1.1 x ((XBOOLE_0.def4 T T1 x).mp hx).1,
    fun p hp hmem x hx => by
      have ⟨h1, h2⟩ := (XBOOLE_0.def4 T T1 p).mp hmem
      exact (XBOOLE_0.def4 T T1 x).mpr ⟨hT.1.2.1 p hp h1 x hx, hT1.1.2.1 p hp h2 x hx⟩,
    fun p k n hp hk hn hmem hle => by
      have ⟨h1, h2⟩ := (XBOOLE_0.def4 T T1 _).mp hmem
      exact (XBOOLE_0.def4 T T1 _).mpr ⟨hT.1.2.2 p k n hp hk hn h1 hle, hT1.1.2.2 p k n hp hk hn h2 hle⟩⟩,
    fun h0 => by
      have hm : (∅ : TarskiSet.{u}) ∈ T ∩ T1 := (XBOOLE_0.def4 T T1 ∅).mpr ⟨th22 hT, th22 hT1⟩
      rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm⟩

/-- `TREES_1:26` (`Th26`) — `fT ∪ fT1 is finite Tree`. -/
theorem th26 {fT fT1 : TarskiSet.{u}} (h1 : isTree fT) (h2 : isTree fT1)
    (hf1 : FINSET_1.isFinite fT) (hf2 : FINSET_1.isFinite fT1) :
    isTree (fT ∪ fT1) ∧ FINSET_1.isFinite (fT ∪ fT1) :=
  ⟨th24 h1 h2, FINSET_1.union_isFinite hf1 hf2⟩

/-- `TREES_1:27` (`Th27`) — `fT ∩ T is finite Tree`. -/
theorem th27 {fT T : TarskiSet.{u}} (h1 : isTree fT) (h2 : isTree T)
    (hf1 : FINSET_1.isFinite fT) :
    isTree (fT ∩ T) ∧ FINSET_1.isFinite (fT ∩ T) :=
  ⟨th25 h1 h2, FINSET_1.subset_isFinite XBOOLE_1.th17 hf1⟩

/-- `TREES_1:def 4` — `elementary_tree n = { <*k*> | k < n } ∪ { ∅ }`. -/
noncomputable def elementaryTree (n : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (FINSEQ_1.finSeqs ORDINAL1.omega) (fun p =>
    p = ∅ ∨ ∃ k, ORDINAL1.isNatural k ∧ k <ᵉ n ∧ p = FINSEQ_1.singletonSeq k))

theorem mem_elementaryTree {n p : TarskiSet.{u}} :
    p ∈ elementaryTree n ↔ p = ∅ ∨ ∃ k, ORDINAL1.isNatural k ∧ k <ᵉ n ∧ p = FINSEQ_1.singletonSeq k := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation (FINSEQ_1.finSeqs ORDINAL1.omega) (fun p =>
    p = ∅ ∨ ∃ k, ORDINAL1.isNatural k ∧ k <ᵉ n ∧ p = FINSEQ_1.singletonSeq k)) p
  rw [elementaryTree, hspec]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with rfl | ⟨k, hk, _, rfl⟩
    · exact (FINSEQ_1.def11 ORDINAL1.omega ∅).mpr (empty_isFinSequenceOf _)
    · exact (FINSEQ_1.def11 ORDINAL1.omega _).mpr (singleton_isFinSequenceOf ((ORDINAL1.def12 k).mp hk))

theorem elementaryTree_isTree {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    isTree (elementaryTree n) := by
  refine ⟨⟨fun p hp => by
      rcases mem_elementaryTree.mp hp with rfl | ⟨k, hk, _, rfl⟩
      · exact (FINSEQ_1.def11 ORDINAL1.omega ∅).mpr (empty_isFinSequenceOf _)
      · exact (FINSEQ_1.def11 ORDINAL1.omega _).mpr (singleton_isFinSequenceOf ((ORDINAL1.def12 k).mp hk)),
    fun p _ hp x hx => by
      rcases mem_elementaryTree.mp hp with rfl | ⟨k, _, _, rfl⟩
      · rw [th15] at hx; exact ((XBOOLE_0.empty_iff x).mp hx).elim
      · rw [th16] at hx; rw [(TARSKI.def1 _ x).mp hx]; exact mem_elementaryTree.mpr (Or.inl rfl),
    fun p k m hp hk hm hmem hle => by
      rcases mem_elementaryTree.mp hmem with h0 | ⟨j, hj, hjn, heq⟩
      · exfalso
        have hl := congrArg FINSEQ_1.len h0
        rw [FINSEQ_1.th22 hp.1 (FINSEQ_1.singletonSeq_isFinSequence k), len_singleton, FINSEQ_1.len_empty] at hl
        exact (nat_lt_of_le_of_lt zero_isNatural (FINSEQ_1.len_isNatural hp.1)
          (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp.1) one_isNatural)
          (zero_le_nat (FINSEQ_1.len_isNatural hp.1)) (nat_lt_add_one (FINSEQ_1.len_isNatural hp.1))).2 hl.symm
      · have hlen := congrArg FINSEQ_1.len heq
        rw [FINSEQ_1.th22 hp.1 (FINSEQ_1.singletonSeq_isFinSequence k), len_singleton, len_singleton] at hlen
        have hp0 : FINSEQ_1.len p = ∅ := by
          rw [XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hp.1)) (nat_isComplex one_isNatural)] at hlen
          exact nat_add_left_cancel one_isNatural (FINSEQ_1.len_isNatural hp.1) zero_isNatural
            (hlen.trans (nat_add_zero one_isNatural).symm)
        have hpE : p = ∅ := empty_of_len_zero hp.1 hp0
        rw [hpE, (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence k)).2] at heq
        have hkj : k = j := (th3 k j).mp (heq ▸ fun _ h => h)
        rw [hpE, (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence m)).2]
        exact mem_elementaryTree.mpr (Or.inr ⟨m, hm, nat_lt_of_le_of_lt hm hj hn (hkj ▸ hle) hjn, rfl⟩)⟩,
    fun h0 => by
      have hm : (∅ : TarskiSet.{u}) ∈ elementaryTree n := mem_elementaryTree.mpr (Or.inl rfl)
      rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm⟩

/-- `TREES_1:28` (`Th28`) — `k < n → <*k*> ∈ elementary_tree n`. -/
theorem th28 {k n : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hkn : k <ᵉ n) :
    FINSEQ_1.singletonSeq k ∈ elementaryTree n :=
  mem_elementaryTree.mpr (Or.inr ⟨k, hk, hkn, rfl⟩)

/-- `TREES_1:29` (`Th29`) — `elementary_tree 0 = {∅}`. -/
theorem th29 : elementaryTree (∅ : TarskiSet.{u}) = TARSKI.singleton (∅ : TarskiSet.{u}) := by
  apply eq_of_mem; intro p
  rw [mem_elementaryTree, TARSKI.def1]
  constructor
  · rintro (rfl | ⟨k, hk, hlt, _⟩)
    · rfl
    · exact ((nat_lt_of_le_of_lt zero_isNatural hk zero_isNatural (zero_le_nat hk) hlt).2 rfl).elim
  · rintro rfl; exact Or.inl rfl

/-- `TREES_1:30` (`Th30`) — `p ∈ elementary_tree n → p = ∅ ∨ ∃ k < n, p = <*k*>`. -/
theorem th30 {n p : TarskiSet.{u}} (hp : p ∈ elementaryTree n) :
    p = ∅ ∨ ∃ k, ORDINAL1.isNatural k ∧ k <ᵉ n ∧ p = FINSEQ_1.singletonSeq k :=
  mem_elementaryTree.mp hp

/-- `TREES_1:def 5` — `Leaves T = { p ∈ T | ¬ ∃ q ∈ T, p ⊂ q }`. -/
noncomputable def Leaves (T : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation T (fun p => ¬ ∃ q, q ∈ T ∧ XBOOLE_0.ssubset p q))

theorem def5 (T p : TarskiSet.{u}) :
    p ∈ Leaves T ↔ p ∈ T ∧ ¬ ∃ q, q ∈ T ∧ XBOOLE_0.ssubset p q :=
  Classical.choose_spec (XBOOLE_0.sch_separation T (fun p => ¬ ∃ q, q ∈ T ∧ XBOOLE_0.ssubset p q)) p

/-- `TREES_1:def 6` — `T | p = { q ∈ NAT* | p ^ q ∈ T }` (subtree of `T` rooted at `p`). -/
noncomputable def subtree (T p : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (FINSEQ_1.finSeqs ORDINAL1.omega) (fun q => FINSEQ_1.concat p q ∈ T))

theorem def6 {T p q : TarskiSet.{u}} (hq : FINSEQ_1.isFinSequenceOf ORDINAL1.omega q) :
    q ∈ subtree T p ↔ FINSEQ_1.concat p q ∈ T := by
  have hspec := Classical.choose_spec
    (XBOOLE_0.sch_separation (FINSEQ_1.finSeqs ORDINAL1.omega) (fun q => FINSEQ_1.concat p q ∈ T)) q
  rw [subtree, hspec]
  exact ⟨fun h => h.2, fun h => ⟨(FINSEQ_1.def11 ORDINAL1.omega q).mpr hq, h⟩⟩

theorem subtree_isTree {T p : TarskiSet.{u}} (hT : isTree T) (hpT : p ∈ T) :
    isTree (subtree T p) := by
  have hp := th19 hT hpT
  have hspec := fun q => Classical.choose_spec
    (XBOOLE_0.sch_separation (FINSEQ_1.finSeqs ORDINAL1.omega) (fun q => FINSEQ_1.concat p q ∈ T)) q
  refine ⟨⟨fun q hq => ((hspec q).mp hq).1,
    fun q hq hqS r hr => by
      have hr_fs := th11 hr
      have hss := (th12 hr_fs).mp hr
      have hrN : FINSEQ_1.isFinSequenceOf ORDINAL1.omega r :=
        ⟨hr_fs, XBOOLE_1.th1 (RELAT_1.th11 hss.1).2 hq.2⟩
      obtain ⟨s, hs, hqeq⟩ := (th1 hr_fs hq.1).mp hss.1
      have hpqT : FINSEQ_1.concat p q ∈ T := (def6 hq).mp hqS
      rw [hqeq, ← FINSEQ_1.th32 hp.1 hr_fs hs] at hpqT
      exact (def6 hrN).mpr (th21 hT (FINSEQ_1.concat_isFinSequence hp.1 hr_fs) hs hpqT),
    fun q k n hq hk hn hmem hle => by
      have hqk := concat_isFinSequenceOf hq (singleton_isFinSequenceOf ((ORDINAL1.def12 k).mp hk))
      have hqn := concat_isFinSequenceOf hq (singleton_isFinSequenceOf ((ORDINAL1.def12 n).mp hn))
      have hpqk : FINSEQ_1.concat p (FINSEQ_1.concat q (FINSEQ_1.singletonSeq k)) ∈ T := (def6 hqk).mp hmem
      rw [← FINSEQ_1.th32 hp.1 hq.1 (FINSEQ_1.singletonSeq_isFinSequence k)] at hpqk
      have hpqn := hT.1.2.2 (FINSEQ_1.concat p q) k n (concat_isFinSequenceOf hp hq) hk hn hpqk hle
      rw [FINSEQ_1.th32 hp.1 hq.1 (FINSEQ_1.singletonSeq_isFinSequence n)] at hpqn
      exact (def6 hqn).mpr hpqn⟩,
    fun h0 => by
      have hm : (∅ : TarskiSet.{u}) ∈ subtree T p :=
        (def6 (empty_isFinSequenceOf _)).mpr (by rw [(FINSEQ_1.th34 hp.1).1]; exact hpT)
      rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm⟩

/-- `TREES_1:31` (`Th31`) — `T | (<*> NAT) = T`. -/
theorem th31 {T : TarskiSet.{u}} (hT : isTree T) : subtree T (∅ : TarskiSet.{u}) = T := by
  have hspec := fun q => Classical.choose_spec
    (XBOOLE_0.sch_separation (FINSEQ_1.finSeqs ORDINAL1.omega) (fun q => FINSEQ_1.concat ∅ q ∈ T)) q
  apply eq_of_mem; intro q
  rw [subtree, hspec]
  constructor
  · rintro ⟨hqN, hmem⟩
    have hq := (FINSEQ_1.def11 ORDINAL1.omega q).mp hqN
    rwa [(FINSEQ_1.th34 hq.1).2] at hmem
  · intro hqT
    have hq := th19 hT hqT
    exact ⟨(FINSEQ_1.def11 ORDINAL1.omega q).mpr hq, by rw [(FINSEQ_1.th34 hq.1).2]; exact hqT⟩

/-- `TREES_1:def 7` — `Leaf of T`. -/
def isLeaf (T x : TarskiSet.{u}) : Prop := x ∈ Leaves T

/-- `TREES_1:def 8` — `Subtree of T`. -/
def isSubtree (T S : TarskiSet.{u}) : Prop := ∃ p, p ∈ T ∧ S = subtree T p

/-- `TREES_1:def 9` — `T with-replacement (p, T1)`. -/
noncomputable def withReplacement (T p T1 : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (FINSEQ_1.finSeqs ORDINAL1.omega) (fun q =>
    (q ∈ T ∧ ¬ XBOOLE_0.ssubset p q) ∨ ∃ r, r ∈ T1 ∧ q = FINSEQ_1.concat p r))

theorem def9 {T p T1 q : TarskiSet.{u}} (hT : isTree T) (hpT : p ∈ T) (hT1 : isTree T1) :
    q ∈ withReplacement T p T1 ↔
      (q ∈ T ∧ ¬ XBOOLE_0.ssubset p q) ∨ ∃ r, r ∈ T1 ∧ q = FINSEQ_1.concat p r := by
  have hp := th19 hT hpT
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation (FINSEQ_1.finSeqs ORDINAL1.omega) (fun q =>
    (q ∈ T ∧ ¬ XBOOLE_0.ssubset p q) ∨ ∃ r, r ∈ T1 ∧ q = FINSEQ_1.concat p r)) q
  rw [withReplacement, hspec]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with ⟨hqT, _⟩ | ⟨r, hrT1, rfl⟩
    · exact hT.1.1 q hqT
    · exact (FINSEQ_1.def11 ORDINAL1.omega _).mpr (concat_isFinSequenceOf hp (th19 hT1 hrT1))

/-- `TREES_1:32` (`Th32`) — Membership characterization of `T with-replacement (p, T1)`. -/
theorem th32 {T p T1 q : TarskiSet.{u}} (hT : isTree T) (hpT : p ∈ T) (hT1 : isTree T1) :
    q ∈ withReplacement T p T1 ↔
      (q ∈ T ∧ ¬ XBOOLE_0.ssubset p q) ∨ ∃ s, s ∈ T1 ∧ q = FINSEQ_1.concat p s :=
  def9 hT hpT hT1

/-- `TREES_1:33` (`Th33`) — `p ∈ T → T1 = (T with-replacement (p, T1)) | p`. -/
theorem th33 {T p T1 : TarskiSet.{u}} (hT : isTree T) (hpT : p ∈ T) (hT1 : isTree T1) :
    T1 = subtree (withReplacement T p T1) p := by
  have hp := th19 hT hpT
  have hspec := fun q => Classical.choose_spec
    (XBOOLE_0.sch_separation (FINSEQ_1.finSeqs ORDINAL1.omega) (fun q => FINSEQ_1.concat p q ∈ withReplacement T p T1)) q
  apply eq_of_mem; intro q
  rw [subtree, hspec]
  constructor
  · intro hqT1
    exact ⟨hT1.1.1 q hqT1, (def9 hT hpT hT1).mpr (Or.inr ⟨q, hqT1, rfl⟩)⟩
  · rintro ⟨hqN, hmem⟩
    have hq := (FINSEQ_1.def11 ORDINAL1.omega q).mp hqN
    rcases (def9 hT hpT hT1).mp hmem with ⟨_, hnotss⟩ | ⟨r, hrT1, heq⟩
    · have hq0 : q = ∅ := by
        by_cases h0 : q = ∅
        · exact h0
        · exact (hnotss (th10 hp.1 hq.1 (Or.inr h0))).elim
      rw [hq0]; exact th22 hT1
    · have hr := th19 hT1 hrT1
      have hqr : q = r := FINSEQ_1.th33 hq.1 hr.1 hp.1 (Or.inr heq)
      exact hqr ▸ hrT1


/-! ## Cardinality of `ProperPrefixes`, antichains, `height`, `width`, and `TrivialInfiniteTree` (`Def10`–`Def14`, `Th34`–`Th56`) -/

/-- `TREES_1:34` (`Th34`) — `ProperPrefixes p, dom p are_equipotent`. -/
theorem th34 {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    TARSKI.are_equipotent (ProperPrefixes p) (RELAT_1.dom p) := by
  -- Bijection f : dom p → ProperPrefixes p sending k ↦ p | Seg (k - 1), or inverse g : ProperPrefixes p → dom p sending q ↦ len q + 1.
  obtain ⟨g, hg_fn, hg_dom, hg_val⟩ :=
    FUNCT_1.sch_Lambda (ProperPrefixes p) (fun q => FINSEQ_1.len q +ᶜ FUNCT_3.one)
  have hg_inj : ∀ q1 q2, q1 ∈ ProperPrefixes p → q2 ∈ ProperPrefixes p → FUNCT_1.apply g q1 = FUNCT_1.apply g q2 → q1 = q2 := by
    intro q1 q2 hq1P hq2P heq
    have hq1f := th11 hq1P
    have hq2f := th11 hq2P
    rw [hg_val q1 hq1P, hg_val q2 hq2P] at heq
    rw [XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hq1f)) (nat_isComplex one_isNatural),
        XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hq2f)) (nat_isComplex one_isNatural)] at heq
    have hlen := nat_add_left_cancel one_isNatural (FINSEQ_1.len_isNatural hq1f) (FINSEQ_1.len_isNatural hq2f) heq
    rcases th18 hp hq1f hq2f hq1P hq2P with hsub | hsub
    · exact th2 hq1f hq2f hsub hlen
    · exact (th2 hq2f hq1f hsub hlen.symm).symm
  have hg_rng : RELAT_1.rng g = RELAT_1.dom p := by
    apply eq_of_mem; intro k
    rw [FUNCT_1.def3 hg_fn.2]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqP : q ∈ ProperPrefixes p := hg_dom ▸ hq
      have hqf := th11 hqP
      have hlt := th13 hqf hp hqP
      have hqN := FINSEQ_1.len_isNatural hqf
      rw [hg_val q hqP]
      refine (FINSEQ_3.th25 hp (NAT_1.add_isNatural hqN one_isNatural)).mpr ⟨?_, ?_⟩
      · rw [XCMPLX_0.add_comm (nat_isComplex hqN) (nat_isComplex one_isNatural)]
        exact nat_le_add_right one_isNatural hqN
      · rcases NAT_1.th6 (FINSEQ_1.len_isNatural hp) with h0 | ⟨m, hmN, hlen_p⟩
        · exfalso; rw [h0] at hlt
          exact (nat_lt_of_le_of_lt zero_isNatural hqN zero_isNatural (zero_le_nat hqN) hlt).2 rfl
        · rw [hlen_p] at hlt ⊢
          exact XREAL_1.th7 (nat_isReal hqN) (nat_isReal hmN) (nat_isReal one_isNatural) (nat_isReal one_isNatural)
            ((NAT_1.th13 hqN hmN).mp hlt) (nat_le_refl one_isNatural)

    · intro hkP
      have hkN := mem_seg_isNatural ((FINSEQ_1.def3 hp) ▸ hkP)
      have ⟨h1k, hkp⟩ := (FINSEQ_3.th25 hp hkN).mp hkP
      have hk0 : k ≠ ∅ := fun h0 => (nat_lt_of_lt_of_le zero_isNatural one_isNatural zero_isNatural zero_lt_one (h0 ▸ h1k)).2 rfl
      rcases NAT_1.th6 hkN with h0 | ⟨m, hmN, hkm⟩
      · exact (hk0 h0).elim
      · let q := FINSEQ_1.cut p m
        have hq : FINSEQ_1.isFinSequence q := FINSEQ_1.cut_isFinSequence hp hmN
        have hmp : m ≤ᵉ FINSEQ_1.len p := nat_le_trans hmN (NAT_1.add_isNatural hmN one_isNatural) (FINSEQ_1.len_isNatural hp)
          (nat_le_add_right hmN one_isNatural) (hkm ▸ hkp)
        have hqlen : FINSEQ_1.len q = m := FINSEQ_1.th59 hp hmN hmp
        have hqP : q ∈ ProperPrefixes p := by
          refine (th12 hq).mpr ⟨RELAT_1.th59, fun heq => ?_⟩
          have h1 : FINSEQ_1.len q = FINSEQ_1.len p := congrArg FINSEQ_1.len heq
          rw [hqlen] at h1
          have hlt := nat_lt_of_lt_of_le hmN (NAT_1.add_isNatural hmN one_isNatural) (FINSEQ_1.len_isNatural hp)
            (nat_lt_add_one hmN) (hkm ▸ hkp)
          exact hlt.2 h1
        refine ⟨q, hg_dom.symm ▸ hqP, ?_⟩
        rw [hg_val q hqP, hqlen, hkm]
  exact are_equipotent_of_bijection hg_fn hg_dom hg_rng hg_inj

/-- `TREES_1:35` (`Th35`) — `card (ProperPrefixes p) = len p`. -/
theorem th35 {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    CARD_1.card (ProperPrefixes p) = FINSEQ_1.len p := by
  have h1 := (CARD_1.th5 (ProperPrefixes p) (RELAT_1.dom p)).mp (th34 hp)
  rw [h1, ← FINSEQ_1.def3 hp, FINSEQ_1.th57 (FINSEQ_1.len_isNatural hp)]

/-- `TREES_1:def 10` — `IT is AntiChain_of_Prefixes-like`. -/
def isAntiChainOfPrefixesLike (IT : TarskiSet.{u}) : Prop :=
  (∀ x, x ∈ IT → FINSEQ_1.isFinSequence x) ∧
  (∀ p1 p2, p1 ∈ IT → p2 ∈ IT → p1 ≠ p2 → ¬ XBOOLE_0.are_ccomparable p1 p2)

/-- `TREES_1:36` (`Th36`) — `{w} is AntiChain_of_Prefixes-like`. -/
theorem th36 {w : TarskiSet.{u}} (hw : FINSEQ_1.isFinSequence w) :
    isAntiChainOfPrefixesLike (TARSKI.singleton w) := by
  refine ⟨fun x hx => (TARSKI.def1 w x).mp hx ▸ hw, fun p1 p2 h1 h2 hne => ?_⟩
  exact (hne (((TARSKI.def1 w p1).mp h1).trans ((TARSKI.def1 w p2).mp h2).symm)).elim

/-- `TREES_1:37` (`Th37`) — `¬ p1, p2 are_c=-comparable → {p1, p2} is AntiChain_of_Prefixes-like`. -/
theorem th37 {p1 p2 : TarskiSet.{u}} (hp1 : FINSEQ_1.isFinSequence p1) (hp2 : FINSEQ_1.isFinSequence p2)
    (hnc : ¬ XBOOLE_0.are_ccomparable p1 p2) :
    isAntiChainOfPrefixesLike (TARSKI.upair p1 p2) := by
  refine ⟨fun x hx => by rcases (TARSKI.def2 p1 p2 x).mp hx with rfl | rfl <;> assumption,
    fun q1 q2 h1 h2 hne => ?_⟩
  rcases (TARSKI.def2 p1 p2 q1).mp h1 with hq1 | hq1 <;>
  rcases (TARSKI.def2 p1 p2 q2).mp h2 with hq2 | hq2
  · exact (hne (hq1.trans hq2.symm)).elim
  · rw [hq1, hq2]; exact hnc
  · rw [hq1, hq2]; exact fun hc => hnc (hc.elim Or.inr Or.inl)
  · exact (hne (hq1.trans hq2.symm)).elim

/-- `TREES_1:def 11` — `AntiChain_of_Prefixes of T`. -/
def isAntiChainOfPrefixesOf (T X : TarskiSet.{u}) : Prop :=
  isAntiChainOfPrefixesLike X ∧ X ⊆ T

/-- `TREES_1:38` (`Th38`) — `∅` and `{∅}` are `AntiChain_of_Prefixes of T`. -/
theorem th38 {T : TarskiSet.{u}} (hT : isTree T) :
    isAntiChainOfPrefixesOf T (∅ : TarskiSet.{u}) ∧
    isAntiChainOfPrefixesOf T (TARSKI.singleton (∅ : TarskiSet.{u})) :=
  ⟨⟨⟨fun x hx => ((XBOOLE_0.empty_iff x).mp hx).elim, fun _ _ h => ((XBOOLE_0.empty_iff _).mp h).elim⟩, XBOOLE_1.th2⟩,
   ⟨th36 FINSEQ_1.empty_isFinSequence, fun x hx => (TARSKI.def1 _ x).mp hx ▸ th22 hT⟩⟩

/-- `TREES_1:39` (`Th39`) — `t ∈ T → {t} is AntiChain_of_Prefixes of T`. -/
theorem th39 {T t : TarskiSet.{u}} (hT : isTree T) (ht : t ∈ T) :
    isAntiChainOfPrefixesOf T (TARSKI.singleton t) :=
  ⟨th36 (th19 hT ht).1, fun x hx => (TARSKI.def1 t x).mp hx ▸ ht⟩

/-- `TREES_1:40` (`Th40`) — `t1, t2 ∈ T ∧ ¬ t1, t2 are_c=-comparable → {t1, t2} is AntiChain_of_Prefixes of T`. -/
theorem th40 {T t1 t2 : TarskiSet.{u}} (hT : isTree T) (ht1 : t1 ∈ T) (ht2 : t2 ∈ T)
    (hnc : ¬ XBOOLE_0.are_ccomparable t1 t2) :
    isAntiChainOfPrefixesOf T (TARSKI.upair t1 t2) :=
  ⟨th37 (th19 hT ht1).1 (th19 hT ht2).1 hnc,
   fun x hx => by rcases (TARSKI.def2 t1 t2 x).mp hx with rfl | rfl <;> assumption⟩

private theorem finite_nat_image_has_max {S : TarskiSet.{u}} (hS : FINSET_1.isFinite S)
    (hSne : S ≠ ∅) (f : TarskiSet.{u} → TarskiSet.{u}) (hf : ∀ x, x ∈ S → ORDINAL1.isNatural (f x)) :
    ∃ m, ORDINAL1.isNatural m ∧ (∃ x, x ∈ S ∧ f x = m) ∧ ∀ x, x ∈ S → f x ≤ᵉ m := by
  -- Well-founded induction on card S (which is a natural number for finite S).
  have hcardN : ORDINAL1.isNatural (CARD_1.card S) := card_isNatural_of_finite hS
  have hP : ∀ n, ORDINAL1.isNatural n →
      ∀ A, FINSET_1.isFinite A → A ≠ ∅ → A ⊆ S → CARD_1.card A = n →
        ∃ m, ORDINAL1.isNatural m ∧ (∃ x, x ∈ A ∧ f x = m) ∧ ∀ x, x ∈ A → f x ≤ᵉ m := by
    intro n hn
    refine NAT_1.sch_NatInd (P := fun n => ∀ A, FINSET_1.isFinite A → A ≠ ∅ → A ⊆ S → CARD_1.card A = n →
      ∃ m, ORDINAL1.isNatural m ∧ (∃ x, x ∈ A ∧ f x = m) ∧ ∀ x, x ∈ A → f x ≤ᵉ m) ?_ ?_ n hn
    · intro A hAf hAne _ hc0
      exfalso; exact hAne (by
        obtain ⟨a, haA⟩ := nonempty_ex hAne
        have h1 : CARD_1.card (TARSKI.singleton a) ≤ᵉ CARD_1.card A :=
          card_le_of_subset (FINSET_1.singleton_isFinite a) hAf (fun x hx => (TARSKI.def1 a x).mp hx ▸ haA)
        rw [CARD_1.th30 a, ← one_eq_num1, hc0] at h1
        exact ((nat_lt_of_lt_of_le zero_isNatural one_isNatural zero_isNatural zero_lt_one h1).2 rfl).elim)
    · intro k hk ih A hAf hAne hAS hcA
      obtain ⟨a, haA⟩ := nonempty_ex hAne
      let B := A \ TARSKI.singleton a
      by_cases hB0 : B = ∅
      · refine ⟨f a, hf a (hAS a haA), ⟨a, haA, rfl⟩, fun x hxA => ?_⟩
        have hxa : x = a := Classical.byContradiction fun hne => by
          have hm : x ∈ B := (XBOOLE_0.def5 A _ x).mpr ⟨hxA, fun hs => hne ((TARSKI.def1 a x).mp hs)⟩
          rw [hB0] at hm; exact (XBOOLE_0.empty_iff x).mp hm
        rw [hxa]; exact nat_le_refl (hf a (hAS a haA))
      · have hBf : FINSET_1.isFinite B := FINSET_1.subset_isFinite XBOOLE_1.th36 hAf
        have hBS : B ⊆ S := XBOOLE_1.th1 XBOOLE_1.th36 hAS
        have hAeq : A = B ∪ TARSKI.singleton a := eq_of_mem fun x => by
          rw [XBOOLE_0.def3, XBOOLE_0.def5, TARSKI.def1]
          constructor
          · intro hxA; by_cases hxa : x = a; exact Or.inr hxa; exact Or.inl ⟨hxA, hxa⟩
          · rintro (⟨hxA, _⟩ | rfl); exact hxA; exact haA
        have haB : a ∉ B := fun h => ((XBOOLE_0.def5 A _ a).mp h).2 ((TARSKI.def1 a a).mpr rfl)
        have hcB1 : CARD_1.card A = CARD_1.card B +ᶜ FUNCT_3.one := by
          rw [hAeq]; exact CARD_2.th41 hBf haB
        have hcB : CARD_1.card B = k := by
          have h1 := hcB1.symm.trans hcA
          rw [XCMPLX_0.add_comm (nat_isComplex (card_isNatural_of_finite hBf)) (nat_isComplex one_isNatural),
              XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex one_isNatural)] at h1
          exact nat_add_left_cancel one_isNatural (card_isNatural_of_finite hBf) hk h1
        obtain ⟨m, hmN, ⟨b, hbB, hfb⟩, hmaxB⟩ := ih B hBf hB0 hBS hcB
        rcases nat_le_total (hf a (hAS a haA)) hmN with hle | hle
        · refine ⟨m, hmN, ⟨b, XBOOLE_1.th36 b hbB, hfb⟩, fun x hxA => ?_⟩
          by_cases hxa : x = a
          · rw [hxa]; exact hle
          · exact hmaxB x ((XBOOLE_0.def5 A _ x).mpr ⟨hxA, fun hs => hxa ((TARSKI.def1 a x).mp hs)⟩)
        · refine ⟨f a, hf a (hAS a haA), ⟨a, haA, rfl⟩, fun x hxA => ?_⟩
          by_cases hxa : x = a
          · rw [hxa]; exact nat_le_refl (hf a (hAS a haA))
          · exact nat_le_trans (hf x (hAS x hxA)) hmN (hf a (hAS a haA))
              (hmaxB x ((XBOOLE_0.def5 A _ x).mpr ⟨hxA, fun hs => hxa ((TARSKI.def1 a x).mp hs)⟩)) hle
  exact hP (CARD_1.card S) hcardN S hS hSne (fun _ h => h) rfl

private theorem height_exists {T : TarskiSet.{u}} (hT : isTree T) (hTf : FINSET_1.isFinite T) :
    ∃ n, ORDINAL1.isNatural n ∧ (∃ p, p ∈ T ∧ FINSEQ_1.len p = n) ∧ ∀ p, p ∈ T → FINSEQ_1.len p ≤ᵉ n :=
  finite_nat_image_has_max hTf hT.2 FINSEQ_1.len (fun _ hp => FINSEQ_1.len_isNatural (th19 hT hp).1)

/-- `TREES_1:def 12` — `height T` of a finite tree `T`. -/
noncomputable def height (T : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable
  if h : ∃ n, ORDINAL1.isNatural n ∧ (∃ p, p ∈ T ∧ FINSEQ_1.len p = n) ∧ ∀ p, p ∈ T → FINSEQ_1.len p ≤ᵉ n
  then Classical.choose h else ∅

theorem def12_spec {T : TarskiSet.{u}} (hT : isTree T) (hTf : FINSET_1.isFinite T) :
    ORDINAL1.isNatural (height T) ∧
    (∃ p, p ∈ T ∧ FINSEQ_1.len p = height T) ∧
    (∀ p, p ∈ T → FINSEQ_1.len p ≤ᵉ height T) := by
  unfold height
  have hex := height_exists hT hTf
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem def12_unique {T n : TarskiSet.{u}} (hT : isTree T) (hTf : FINSET_1.isFinite T)
    (hn : ORDINAL1.isNatural n) (hex : ∃ p, p ∈ T ∧ FINSEQ_1.len p = n) (hmax : ∀ p, p ∈ T → FINSEQ_1.len p ≤ᵉ n) :
    height T = n := by
  have hs := def12_spec hT hTf
  obtain ⟨p1, hp1, hl1⟩ := hs.2.1
  obtain ⟨p2, hp2, hl2⟩ := hex
  exact nat_le_antisymm hs.1 hn (hl1 ▸ hmax p1 hp1) (hl2 ▸ hs.2.2 p2 hp2)

private theorem width_exists {T : TarskiSet.{u}} (hT : isTree T) (hTf : FINSET_1.isFinite T) :
    ∃ n, ORDINAL1.isNatural n ∧
      ∃ X, isAntiChainOfPrefixesOf T X ∧ n = CARD_1.card X ∧
        ∀ Y, isAntiChainOfPrefixesOf T Y → CARD_1.card Y ≤ᵉ CARD_1.card X := by
  obtain ⟨S, hS⟩ := XBOOLE_0.sch_separation (ZFMISC_1.bool T) (fun X => isAntiChainOfPrefixesOf T X)
  have hSf : FINSET_1.isFinite S :=
    FINSET_1.subset_isFinite (fun X hX => ((hS X).mp hX).1) (FINSET_1.bool_isFinite hTf)
  have hSne : S ≠ ∅ := fun h0 => by
    have hm : (∅ : TarskiSet.{u}) ∈ S := (hS ∅).mpr ⟨(ZFMISC_1.def1 T ∅).mpr XBOOLE_1.th2, (th38 hT).1⟩
    rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm
  have hcardN : ∀ X, X ∈ S → ORDINAL1.isNatural (CARD_1.card X) := fun X hX =>
    card_isNatural_of_finite (FINSET_1.subset_isFinite ((hS X).mp hX).2.2 hTf)
  obtain ⟨m, hmN, ⟨X, hXS, hcm⟩, hmax⟩ := finite_nat_image_has_max hSf hSne CARD_1.card hcardN
  refine ⟨m, hmN, X, ((hS X).mp hXS).2, hcm.symm, fun Y hY => ?_⟩
  rw [hcm]
  exact hmax Y ((hS Y).mpr ⟨(ZFMISC_1.def1 T Y).mpr hY.2, hY⟩)

/-- `TREES_1:def 13` — `width T` of a finite tree `T`. -/
noncomputable def width (T : TarskiSet.{u}) : TarskiSet.{u} :=
  letI := Classical.propDecidable
  if h : ∃ n, ORDINAL1.isNatural n ∧
      ∃ X, isAntiChainOfPrefixesOf T X ∧ n = CARD_1.card X ∧
        ∀ Y, isAntiChainOfPrefixesOf T Y → CARD_1.card Y ≤ᵉ CARD_1.card X
  then Classical.choose h else ∅

theorem def13_spec {T : TarskiSet.{u}} (hT : isTree T) (hTf : FINSET_1.isFinite T) :
    ORDINAL1.isNatural (width T) ∧
    ∃ X, isAntiChainOfPrefixesOf T X ∧ width T = CARD_1.card X ∧
      ∀ Y, isAntiChainOfPrefixesOf T Y → CARD_1.card Y ≤ᵉ CARD_1.card X := by
  unfold width
  have hex := width_exists hT hTf
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem def13_unique {T n : TarskiSet.{u}} (hT : isTree T) (hTf : FINSET_1.isFinite T)
    (hn : ORDINAL1.isNatural n)
    (h : ∃ X, isAntiChainOfPrefixesOf T X ∧ n = CARD_1.card X ∧
      ∀ Y, isAntiChainOfPrefixesOf T Y → CARD_1.card Y ≤ᵉ CARD_1.card X) :
    width T = n := by
  have hs := def13_spec hT hTf
  obtain ⟨X1, hX1, hc1, hm1⟩ := hs.2
  obtain ⟨X2, hX2, hc2, hm2⟩ := h
  exact nat_le_antisymm hs.1 hn (hc1 ▸ hc2 ▸ hm2 X1 hX1) (hc1 ▸ hc2 ▸ hm1 X2 hX2)

/-- `TREES_1:41` (`Th41`) — `1 ≤ width fT`. -/
theorem th41 {fT : TarskiSet.{u}} (hT : isTree fT) (hTf : FINSET_1.isFinite fT) :
    FUNCT_3.one ≤ᵉ width fT := by
  have hs := def13_spec hT hTf
  obtain ⟨X, _, hcw, hmax⟩ := hs.2
  have h1 := hmax (TARSKI.singleton ∅) (th38 hT).2
  rw [← hcw, CARD_1.th30, ← one_eq_num1] at h1
  exact h1

private theorem singleton_isFinite (x : TarskiSet.{u}) : FINSET_1.isFinite (TARSKI.singleton x) :=
  FINSET_1.singleton_isFinite x

private theorem elementaryTree_isFinite {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSET_1.isFinite (elementaryTree n) := by
  refine NAT_1.sch_NatInd (P := fun m => FINSET_1.isFinite (elementaryTree m)) ?_ ?_ n hn
  · rw [th29]; exact singleton_isFinite ∅
  · intro k hk ih
    have heq : elementaryTree (k +ᶜ FUNCT_3.one) = elementaryTree k ∪ TARSKI.singleton (FINSEQ_1.singletonSeq k) := by
      apply eq_of_mem; intro p
      rw [mem_elementaryTree, XBOOLE_0.def3, mem_elementaryTree, TARSKI.def1]
      constructor
      · rintro (rfl | ⟨j, hj, hlt, rfl⟩)
        · exact Or.inl (Or.inl rfl)
        · have hle : j ≤ᵉ k := (NAT_1.th13 hj hk).mp hlt
          by_cases hjk : j = k
          · exact Or.inr (hjk ▸ rfl)
          · exact Or.inl (Or.inr ⟨j, hj, ⟨hle, hjk⟩, rfl⟩)
      · rintro ((rfl | ⟨j, hj, hlt, rfl⟩) | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨j, hj, nat_lt_of_lt_of_le hj hk (NAT_1.add_isNatural hk one_isNatural) hlt (nat_le_add_right hk one_isNatural), rfl⟩
        · exact Or.inr ⟨k, hk, nat_lt_add_one hk, rfl⟩
    rw [heq]; exact FINSET_1.union_isFinite ih (singleton_isFinite _)

/-- `TREES_1:42` (`Th42`) — `height (elementary_tree 0) = 0`. -/
theorem th42 : height (elementaryTree (∅ : TarskiSet.{u})) = ∅ := by
  refine def12_unique (elementaryTree_isTree zero_isNatural) (elementaryTree_isFinite zero_isNatural)
    zero_isNatural ⟨∅, mem_elementaryTree.mpr (Or.inl rfl), FINSEQ_1.len_empty⟩ fun p hp => ?_
  rw [th29] at hp; rw [(TARSKI.def1 _ p).mp hp, FINSEQ_1.len_empty]; exact nat_le_refl zero_isNatural

/-- `TREES_1:43` (`Th43`) — `height fT = 0 → fT = elementary_tree 0`. -/
theorem th43 {fT : TarskiSet.{u}} (hT : isTree fT) (hTf : FINSET_1.isFinite fT)
    (hh : height fT = ∅) : fT = elementaryTree (∅ : TarskiSet.{u}) := by
  rw [th29]
  have hs := def12_spec hT hTf
  apply eq_of_mem; intro p
  rw [TARSKI.def1]
  constructor
  · intro hp
    have hle : FINSEQ_1.len p ≤ᵉ ∅ := hh ▸ hs.2.2 p hp
    exact empty_of_len_zero (th19 hT hp).1 (nat_le_antisymm (FINSEQ_1.len_isNatural (th19 hT hp).1) zero_isNatural hle (zero_le_nat (FINSEQ_1.len_isNatural (th19 hT hp).1)))
  · rintro rfl; exact th22 hT

/-- `TREES_1:44` (`Th44`) — `height (elementary_tree (n + 1)) = 1`. -/
theorem th44 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    height (elementaryTree (n +ᶜ FUNCT_3.one)) = FUNCT_3.one := by
  have hn1 := NAT_1.add_isNatural hn one_isNatural
  have h0lt : (∅ : TarskiSet.{u}) <ᵉ n +ᶜ FUNCT_3.one :=
    nat_lt_of_le_of_lt zero_isNatural hn hn1 (zero_le_nat hn) (nat_lt_add_one hn)
  refine def12_unique (elementaryTree_isTree hn1) (elementaryTree_isFinite hn1) one_isNatural
    ⟨FINSEQ_1.singletonSeq ∅, th28 zero_isNatural h0lt, len_singleton ∅⟩ fun p hp => ?_
  rcases th30 hp with rfl | ⟨k, _, _, rfl⟩
  · rw [FINSEQ_1.len_empty]; exact zero_le_nat one_isNatural
  · rw [len_singleton]; exact nat_le_refl one_isNatural

/-- `TREES_1:45` (`Th45`) — `width (elementary_tree 0) = 1`. -/
theorem th45 : width (elementaryTree (∅ : TarskiSet.{u})) = FUNCT_3.one := by
  have hT := elementaryTree_isTree zero_isNatural
  have hTf := elementaryTree_isFinite zero_isNatural
  refine def13_unique hT hTf one_isNatural
    ⟨TARSKI.singleton ∅, (th38 hT).2, (CARD_1.th30 ∅ ▸ one_eq_num1), fun Y hY => ?_⟩
  rw [th29] at hY
  have hle := card_le_of_subset (FINSET_1.subset_isFinite hY.2 (singleton_isFinite ∅)) (singleton_isFinite ∅) hY.2
  exact hle

/-- `TREES_1:46` (`Th46`) — `width (elementary_tree (n + 1)) = n + 1`. -/
theorem th46 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    width (elementaryTree (n +ᶜ FUNCT_3.one)) = n +ᶜ FUNCT_3.one := by
  have hn1 := NAT_1.add_isNatural hn one_isNatural
  have hT := elementaryTree_isTree hn1
  have hTf := elementaryTree_isFinite hn1
  let X := elementaryTree (n +ᶜ FUNCT_3.one) \ TARSKI.singleton (∅ : TarskiSet.{u})
  have hXf : FINSET_1.isFinite X := FINSET_1.subset_isFinite XBOOLE_1.th36 hTf
  have hXac : isAntiChainOfPrefixesOf (elementaryTree (n +ᶜ FUNCT_3.one)) X := by
    refine ⟨⟨fun x hx => (th19 hT (XBOOLE_1.th36 x hx)).1, fun p1 p2 h1 h2 hne hc => ?_⟩, XBOOLE_1.th36⟩
    have hp1 := (XBOOLE_0.def5 _ _ p1).mp h1
    have hp2 := (XBOOLE_0.def5 _ _ p2).mp h2
    rcases th30 hp1.1 with rfl | ⟨k1, _, _, rfl⟩
    · exact hp1.2 ((TARSKI.def1 _ _).mpr rfl)
    · rcases th30 hp2.1 with rfl | ⟨k2, _, _, rfl⟩
      · exact hp2.2 ((TARSKI.def1 _ _).mpr rfl)
      · exact hne (congrArg FINSEQ_1.singletonSeq (th5 hc))
  -- card X = n + 1 by induction on n
  have hcardX : CARD_1.card X = n +ᶜ FUNCT_3.one := by
    have hP : ∀ m, ORDINAL1.isNatural m → CARD_1.card (elementaryTree m \ TARSKI.singleton (∅ : TarskiSet.{u})) = m := by
      intro m hm
      refine NAT_1.sch_NatInd (fun m => CARD_1.card (elementaryTree m \ TARSKI.singleton (∅ : TarskiSet.{u})) = m) ?_ ?_ m hm
      · have h0 : elementaryTree (∅ : TarskiSet.{u}) \ TARSKI.singleton (∅ : TarskiSet.{u}) = ∅ := by
          rw [th29]; exact eq_of_mem fun z => by rw [XBOOLE_0.def5]; exact ⟨fun ⟨h1, h2⟩ => (h2 h1).elim, fun h => ((XBOOLE_0.empty_iff z).mp h).elim⟩
        rw [h0]; exact CARD_1.th27
      · intro k hk ih
        have hstep : elementaryTree (k +ᶜ FUNCT_3.one) \ TARSKI.singleton (∅ : TarskiSet.{u}) =
            (elementaryTree k \ TARSKI.singleton (∅ : TarskiSet.{u})) ∪ TARSKI.singleton (FINSEQ_1.singletonSeq k) := by
          apply eq_of_mem; intro p
          rw [XBOOLE_0.def5, mem_elementaryTree, XBOOLE_0.def3, XBOOLE_0.def5, mem_elementaryTree, TARSKI.def1, TARSKI.def1]
          have hne0 : ∀ j, FINSEQ_1.singletonSeq j ≠ (∅ : TarskiSet.{u}) := fun j h0 => by
            have hl := congrArg FINSEQ_1.len h0; rw [len_singleton, FINSEQ_1.len_empty] at hl; exact zero_lt_one.2 hl.symm
          constructor
          · rintro ⟨rfl | ⟨j, hj, hlt, rfl⟩, hp0⟩
            · exact (hp0 rfl).elim
            · have hle : j ≤ᵉ k := (NAT_1.th13 hj hk).mp hlt
              by_cases hjk : j = k
              · exact Or.inr (hjk ▸ rfl)
              · exact Or.inl ⟨Or.inr ⟨j, hj, ⟨hle, hjk⟩, rfl⟩, hne0 j⟩
          · rintro (⟨rfl | ⟨j, hj, hlt, rfl⟩, hp0⟩ | rfl)
            · exact (hp0 rfl).elim
            · exact ⟨Or.inr ⟨j, hj, nat_lt_of_lt_of_le hj hk (NAT_1.add_isNatural hk one_isNatural) hlt (nat_le_add_right hk one_isNatural), rfl⟩, hne0 j⟩
            · exact ⟨Or.inr ⟨k, hk, nat_lt_add_one hk, rfl⟩, hne0 k⟩
        have hnot : FINSEQ_1.singletonSeq k ∉ elementaryTree k \ TARSKI.singleton (∅ : TarskiSet.{u}) := by
          intro hmem
          rcases th30 ((XBOOLE_0.def5 _ _ _).mp hmem).1 with h0 | ⟨j, hj, hlt, heq⟩
          · have hl := congrArg FINSEQ_1.len h0; rw [len_singleton, FINSEQ_1.len_empty] at hl; exact zero_lt_one.2 hl.symm
          · have hkj : k = j := (th3 k j).mp (heq ▸ fun _ h => h)
            exact hlt.2 hkj.symm
        rw [hstep, CARD_2.th41 (FINSET_1.subset_isFinite XBOOLE_1.th36 (elementaryTree_isFinite hk)) hnot, ih]
    exact hP (n +ᶜ FUNCT_3.one) hn1
  refine def13_unique hT hTf hn1 ⟨X, hXac, hcardX.symm, fun Y hY => ?_⟩
  by_cases h0Y : (∅ : TarskiSet.{u}) ∈ Y
  · have hYeq : Y = TARSKI.singleton (∅ : TarskiSet.{u}) := eq_of_mem fun p => by
      rw [TARSKI.def1]
      constructor
      · intro hpY
        exact Classical.byContradiction fun hne =>
          hY.1.2 ∅ p h0Y hpY (fun h => hne h.symm) (Or.inl XBOOLE_1.th2)
      · rintro rfl; exact h0Y
    rw [hYeq, CARD_1.th30, ← one_eq_num1, hcardX]
    rw [XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex one_isNatural)]
    exact nat_le_add_right one_isNatural hn
  · have hYX : Y ⊆ X := fun p hpY =>
      (XBOOLE_0.def5 _ _ p).mpr ⟨hY.2 p hpY, fun h0 => h0Y ((TARSKI.def1 _ p).mp h0 ▸ hpY)⟩
    exact card_le_of_subset (FINSET_1.subset_isFinite hY.2 hTf) hXf hYX

private theorem subtree_isFinite {fT t : TarskiSet.{u}} (hT : isTree fT) (hTf : FINSET_1.isFinite fT)
    (ht : t ∈ fT) : FINSET_1.isFinite (subtree fT t) := by
  have htN := th19 hT ht
  obtain ⟨g, hg_fn, hg_dom, hg_val⟩ := FUNCT_1.sch_Lambda (subtree fT t) (fun q => FINSEQ_1.concat t q)
  have hg_inj : ∀ q1 q2, q1 ∈ subtree fT t → q2 ∈ subtree fT t → FUNCT_1.apply g q1 = FUNCT_1.apply g q2 → q1 = q2 := by
    intro q1 q2 h1s h2s heq
    rw [hg_val q1 h1s, hg_val q2 h2s] at heq
    exact FINSEQ_1.th33 (th19 (subtree_isTree hT ht) h1s).1 (th19 (subtree_isTree hT ht) h2s).1 htN.1 (Or.inr heq)
  have hg_sub : RELAT_1.rng g ⊆ fT := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := (FUNCT_1.def3 hg_fn.2).mp hy
    have hqs : q ∈ subtree fT t := hg_dom ▸ hq
    rw [hg_val q hqs]
    exact (def6 (th19 (subtree_isTree hT ht) hqs)).mp hqs
  have heq : TARSKI.are_equipotent (subtree fT t) (RELAT_1.rng g) :=
    are_equipotent_of_bijection hg_fn hg_dom rfl hg_inj
  exact CARD_1.th38 (are_equipotent_symm heq) (FINSET_1.subset_isFinite hg_sub hTf)

/-- `TREES_1:47` (`Th47`) — `t ∈ fT → height (fT | t) ≤ height fT`. -/
theorem th47 {fT t : TarskiSet.{u}} (hT : isTree fT) (hTf : FINSET_1.isFinite fT) (ht : t ∈ fT) :
    height (subtree fT t) ≤ᵉ height fT := by
  have hs := def12_spec (subtree_isTree hT ht) (subtree_isFinite hT hTf ht)
  have hTspec := def12_spec hT hTf
  obtain ⟨q, hqS, hqlen⟩ := hs.2.1
  have hq := th19 (subtree_isTree hT ht) hqS
  have htN := th19 hT ht
  have htqT : FINSEQ_1.concat t q ∈ fT := (def6 hq).mp hqS
  have hle := hTspec.2.2 _ htqT
  rw [FINSEQ_1.th22 htN.1 hq.1, hqlen] at hle
  rw [XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural htN.1)) (nat_isComplex hs.1)] at hle
  exact nat_le_trans hs.1 (NAT_1.add_isNatural hs.1 (FINSEQ_1.len_isNatural htN.1)) hTspec.1
    (nat_le_add_right hs.1 (FINSEQ_1.len_isNatural htN.1)) hle

/-- `TREES_1:48` (`Th48`) — `t ∈ fT ∧ t ≠ ∅ → height (fT | t) < height fT`. -/
theorem th48 {fT t : TarskiSet.{u}} (hT : isTree fT) (hTf : FINSET_1.isFinite fT) (ht : t ∈ fT) (hne : t ≠ ∅) :
    height (subtree fT t) <ᵉ height fT := by
  have hs := def12_spec (subtree_isTree hT ht) (subtree_isFinite hT hTf ht)
  have hTspec := def12_spec hT hTf
  obtain ⟨q, hqS, hqlen⟩ := hs.2.1
  have hq := th19 (subtree_isTree hT ht) hqS
  have htN := th19 hT ht
  have htqT : FINSEQ_1.concat t q ∈ fT := (def6 hq).mp hqS
  have hle := hTspec.2.2 _ htqT
  rw [FINSEQ_1.th22 htN.1 hq.1, hqlen] at hle
  have hlt0 : (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len t :=
    ⟨zero_le_nat (FINSEQ_1.len_isNatural htN.1), fun h0 => hne (empty_of_len_zero htN.1 h0.symm)⟩
  have hlt : height (subtree fT t) <ᵉ FINSEQ_1.len t +ᶜ height (subtree fT t) := by
    have h1 := XREAL_1.th8 (nat_isReal zero_isNatural) (nat_isReal (FINSEQ_1.len_isNatural htN.1))
      (nat_isReal hs.1) (nat_isReal hs.1) hlt0 (nat_le_refl hs.1)
    rwa [nat_zero_add hs.1] at h1
  exact nat_lt_of_lt_of_le hs.1 (NAT_1.add_isNatural (FINSEQ_1.len_isNatural htN.1) hs.1) hTspec.1 hlt hle

/-- `TREES_1:49` (`Th49`) — `w ^ t ⊂ w ^ s → t ⊂ s`. -/
theorem th49 {w t s : TarskiSet.{u}} (hw : FINSEQ_1.isFinSequence w)
    (ht : FINSEQ_1.isFinSequence t) (hs : FINSEQ_1.isFinSequence s)
    (h : XBOOLE_0.ssubset (FINSEQ_1.concat w t) (FINSEQ_1.concat w s)) :
    XBOOLE_0.ssubset t s := by
  have hwt := FINSEQ_1.concat_isFinSequence hw ht
  have hws := FINSEQ_1.concat_isFinSequence hw hs
  obtain ⟨r, hr, heq⟩ := (th1 hwt hws).mp h.1
  rw [FINSEQ_1.th32 hw ht hr] at heq
  have hseq : s = FINSEQ_1.concat t r := FINSEQ_1.th33 hs (FINSEQ_1.concat_isFinSequence ht hr) hw (Or.inr heq)
  exact ⟨(th1 ht hs).mpr ⟨r, hr, hseq⟩, fun hts => h.2 (hts ▸ rfl)⟩

/-- `TREES_1:50` (`Th50`) — `n ≠ m → ¬ (<*n*> ⊆ <*m*> ^ s)`. -/
theorem th50 {n m s : TarskiSet.{u}} (hs : FINSEQ_1.isFinSequence s) (hne : n ≠ m) :
    ¬ (FINSEQ_1.singletonSeq n ⊆ FINSEQ_1.concat (FINSEQ_1.singletonSeq m) s) := by
  intro hsub
  have hn := FINSEQ_1.singletonSeq_isFinSequence n
  have hm := FINSEQ_1.singletonSeq_isFinSequence m
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq n) := by
    rw [((FINSEQ_1.th38 hn).mp rfl).1, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
  have h1m : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq m) := by
    rw [((FINSEQ_1.th38 hm).mp rfl).1, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
  have heq := apply_of_sub hn.1 (FINSEQ_1.concat_isFinSequence hm hs).1 hsub h1d
  rw [apply_singleton n, (FINSEQ_1.def7 hm hs).2.1 FUNCT_3.one h1m, apply_singleton m] at heq
  exact hne heq

/-- `TREES_1:51` (`Th51`) — `elementary_tree 1 = {∅, <*0*>}`. -/
theorem th51 :
    elementaryTree FUNCT_3.one = TARSKI.upair (∅ : TarskiSet.{u}) (FINSEQ_1.singletonSeq ∅) := by
  apply eq_of_mem; intro p
  rw [mem_elementaryTree, TARSKI.def2]
  constructor
  · rintro (rfl | ⟨k, hk, hlt, rfl⟩)
    · exact Or.inl rfl
    · rw [(nat_lt_one_iff hk).mp hlt]; exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨∅, zero_isNatural, zero_lt_one, rfl⟩

/-- `TREES_1:52` (`Th52`) — `¬ (<*n*> ⊂ <*m*>)`. -/
theorem th52 (n m : TarskiSet.{u}) :
    ¬ XBOOLE_0.ssubset (FINSEQ_1.singletonSeq n) (FINSEQ_1.singletonSeq m) := fun h =>
  h.2 (congrArg FINSEQ_1.singletonSeq ((th3 n m).mp h.1))

/-- `TREES_1:53` (`Th53`) — `elementary_tree 2 = {∅, <*0*>, <*1*>}`. -/
theorem th53 :
    elementaryTree CARD_1.num2 =
      ENUMSET1.enumset3 (∅ : TarskiSet.{u}) (FINSEQ_1.singletonSeq ∅) (FINSEQ_1.singletonSeq FUNCT_3.one) := by
  apply eq_of_mem; intro p
  rw [mem_elementaryTree, ENUMSET1.def1]
  constructor
  · rintro (rfl | ⟨k, hk, hlt, rfl⟩)
    · exact Or.inl rfl
    · rcases (nat_lt_two_iff hk).mp hlt with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨∅, zero_isNatural, (nat_lt_two_iff zero_isNatural).mpr (Or.inl rfl), rfl⟩
    · exact Or.inr ⟨FUNCT_3.one, one_isNatural, (nat_lt_two_iff one_isNatural).mpr (Or.inr rfl), rfl⟩

/-- `TREES_1:54` (`Th54`) — `t ∈ Leaves T ↔ t ^ <*0*> ∉ T`. -/
theorem th54 {T t : TarskiSet.{u}} (hT : isTree T) (ht : t ∈ T) :
    t ∈ Leaves T ↔ FINSEQ_1.concat t (FINSEQ_1.singletonSeq ∅) ∉ T := by
  have htN := th19 hT ht
  rw [def5]
  constructor
  · rintro ⟨_, hno⟩ hmem
    exact hno ⟨FINSEQ_1.concat t (FINSEQ_1.singletonSeq ∅), hmem, th8 htN.1 htN.1 (fun _ h => h)⟩
  · intro hnot
    refine ⟨ht, fun ⟨q, hqT, hss⟩ => ?_⟩
    have hqN := th19 hT hqT
    obtain ⟨r, hr, hqeq⟩ := (th1 htN.1 hqN.1).mp hss.1
    have hrne : r ≠ ∅ := fun h0 => hss.2 (by rw [hqeq, h0, (FINSEQ_1.th34 htN.1).1])
    have hr0 : FINSEQ_1.len r ≠ ∅ := fun h0 => hrne (empty_of_len_zero hr h0)
    have h1r : FUNCT_3.one ∈ RELAT_1.dom r := by
      rcases NAT_1.th6 (FINSEQ_1.len_isNatural hr) with h0 | ⟨m, hmN, hlen⟩
      · exact (hr0 h0).elim
      · refine (FINSEQ_3.th25 hr one_isNatural).mpr ⟨nat_le_refl one_isNatural, ?_⟩
        rw [hlen, XCMPLX_0.add_comm (nat_isComplex hmN) (nat_isComplex one_isNatural)]
        exact nat_le_add_right one_isNatural hmN
    let k := FUNCT_1.apply r FUNCT_3.one
    have hkN : ORDINAL1.isNatural k := by
      have hktq : FINSEQ_1.len t +ᶜ FUNCT_3.one ∈ RELAT_1.dom q := by
        rw [hqeq]
        exact (FINSEQ_3.th25 (FINSEQ_1.concat_isFinSequence htN.1 hr) (NAT_1.add_isNatural (FINSEQ_1.len_isNatural htN.1) one_isNatural)).mpr
          ⟨by
            rw [XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural htN.1)) (nat_isComplex one_isNatural)]
            exact nat_le_add_right one_isNatural (FINSEQ_1.len_isNatural htN.1),
           by
            rw [FINSEQ_1.th22 htN.1 hr]
            exact XREAL_1.th7 (nat_isReal (FINSEQ_1.len_isNatural htN.1)) (nat_isReal (FINSEQ_1.len_isNatural htN.1))
              (nat_isReal one_isNatural) (nat_isReal (FINSEQ_1.len_isNatural hr)) (nat_le_refl (FINSEQ_1.len_isNatural htN.1))
              ((FINSEQ_3.th25 hr one_isNatural).mp h1r).2⟩
      have hval : FUNCT_1.apply q (FINSEQ_1.len t +ᶜ FUNCT_3.one) = k := by
        rw [hqeq]; exact (FINSEQ_1.def7 htN.1 hr).2.2 FUNCT_3.one h1r
      exact (ORDINAL1.def12 k).mpr (hval ▸ hqN.2 _ ((FUNCT_1.def3 hqN.1.1.2).mpr ⟨_, hktq, rfl⟩))
    have htk_sub : FINSEQ_1.concat t (FINSEQ_1.singletonSeq k) ⊆ q := by
      have htk := FINSEQ_1.concat_isFinSequence htN.1 (FINSEQ_1.singletonSeq_isFinSequence k)
      intro z hz
      obtain ⟨j, y, rfl⟩ := htk.1.1 z hz
      have hj : j ∈ RELAT_1.dom (FINSEQ_1.concat t (FINSEQ_1.singletonSeq k)) := (RELAT_1.dom_iff _ j).mpr ⟨y, hz⟩
      have hy : y = FUNCT_1.apply (FINSEQ_1.concat t (FINSEQ_1.singletonSeq k)) j := apply_eq_of_pair_mem htk.1 hz
      have hjN := mem_seg_isNatural ((FINSEQ_1.def3 htk) ▸ hj)
      have ⟨h1j, hjlen⟩ := (FINSEQ_3.th25 htk hjN).mp hj
      rw [FINSEQ_1.th22 htN.1 (FINSEQ_1.singletonSeq_isFinSequence k), len_singleton] at hjlen
      rw [hy]
      by_cases hjeq : j = FINSEQ_1.len t +ᶜ FUNCT_3.one
      · subst hjeq
        have h1s : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq k) := by
          rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence k)).mp rfl).1, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
        have hval_k : FUNCT_1.apply (FINSEQ_1.concat t (FINSEQ_1.singletonSeq k)) (FINSEQ_1.len t +ᶜ FUNCT_3.one) =
            FUNCT_1.apply (FINSEQ_1.concat t r) (FINSEQ_1.len t +ᶜ FUNCT_3.one) := by
          rw [(FINSEQ_1.def7 htN.1 (FINSEQ_1.singletonSeq_isFinSequence k)).2.2 FUNCT_3.one h1s,
              apply_singleton k, (FINSEQ_1.def7 htN.1 hr).2.2 FUNCT_3.one h1r]
        rw [hval_k, hqeq]
        have hdq : FINSEQ_1.len t +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.concat t r) := by
          rw [← hqeq]
          refine (FINSEQ_3.th25 hqN.1 (NAT_1.add_isNatural (FINSEQ_1.len_isNatural htN.1) one_isNatural)).mpr ⟨?_, ?_⟩
          · rw [XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural htN.1)) (nat_isComplex one_isNatural)]
            exact nat_le_add_right one_isNatural (FINSEQ_1.len_isNatural htN.1)
          · rw [hqeq, FINSEQ_1.th22 htN.1 hr]
            exact XREAL_1.th7 (nat_isReal (FINSEQ_1.len_isNatural htN.1)) (nat_isReal (FINSEQ_1.len_isNatural htN.1))
              (nat_isReal one_isNatural) (nat_isReal (FINSEQ_1.len_isNatural hr)) (nat_le_refl (FINSEQ_1.len_isNatural htN.1))
              ((FINSEQ_3.th25 hr one_isNatural).mp h1r).2
        exact (FUNCT_1.def2 (f := FINSEQ_1.concat t r) (x := _)).1 hdq
      · have hjt : j ≤ᵉ FINSEQ_1.len t := (NAT_1.th13 hjN (FINSEQ_1.len_isNatural htN.1)).mp ⟨hjlen, hjeq⟩
        have hjt_dom : j ∈ RELAT_1.dom t := (FINSEQ_3.th25 htN.1 hjN).mpr ⟨h1j, hjt⟩
        rw [(FINSEQ_1.def7 htN.1 (FINSEQ_1.singletonSeq_isFinSequence k)).2.1 j hjt_dom,
            hqeq, ← (FINSEQ_1.def7 htN.1 hr).2.1 j hjt_dom]
        have hdj : j ∈ RELAT_1.dom (FINSEQ_1.concat t r) :=
          (RELAT_1.th11 ((th1 htN.1 (FINSEQ_1.concat_isFinSequence htN.1 hr)).mpr ⟨r, hr, rfl⟩)).1 j hjt_dom
        exact (FUNCT_1.def2 (f := FINSEQ_1.concat t r) (x := j)).1 hdj
    have htkT : FINSEQ_1.concat t (FINSEQ_1.singletonSeq k) ∈ T :=
      th20 hT (FINSEQ_1.concat_isFinSequence htN.1 (FINSEQ_1.singletonSeq_isFinSequence k)) hqT htk_sub
    exact hnot (hT.1.2.2 t k ∅ htN hkN zero_isNatural htkT (zero_le_nat hkN))

/-- `TREES_1:55` (`Th55`) — `t ∈ Leaves T ↔ ¬ ∃ n ∈ NAT, t ^ <*n*> ∈ T`. -/
theorem th55 {T t : TarskiSet.{u}} (hT : isTree T) (ht : t ∈ T) :
    t ∈ Leaves T ↔ ¬ ∃ n, ORDINAL1.isNatural n ∧ FINSEQ_1.concat t (FINSEQ_1.singletonSeq n) ∈ T := by
  rw [th54 hT ht]
  constructor
  · intro hnot ⟨n, hn, hmem⟩
    exact hnot (hT.1.2.2 t n ∅ (th19 hT ht) hn zero_isNatural hmem (zero_le_nat hn))
  · intro hnot h0
    exact hnot ⟨∅, zero_isNatural, h0⟩

/-- `TREES_1:def 14` — `TrivialInfiniteTree = { k |-> 0 | k ∈ NAT }`. -/
noncomputable def TrivialInfiniteTree : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (FINSEQ_1.finSeqs ORDINAL1.omega) (fun p =>
    ∃ k, ORDINAL1.isNatural k ∧ p = FINSEQ_2.constSeq k (∅ : TarskiSet.{u})))

theorem mem_TrivialInfiniteTree (p : TarskiSet.{u}) :
    p ∈ TrivialInfiniteTree ↔ ∃ k, ORDINAL1.isNatural k ∧ p = FINSEQ_2.constSeq k (∅ : TarskiSet.{u}) := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation (FINSEQ_1.finSeqs ORDINAL1.omega) (fun p =>
    ∃ k, ORDINAL1.isNatural k ∧ p = FINSEQ_2.constSeq k (∅ : TarskiSet.{u}))) p
  rw [TrivialInfiniteTree, hspec]
  constructor
  · exact fun h => h.2
  · rintro ⟨k, hk, rfl⟩
    refine ⟨(FINSEQ_1.def11 ORDINAL1.omega _).mpr ⟨FINSEQ_2.constSeq_isFinSequence hk ∅, fun y hy => ?_⟩, k, hk, rfl⟩
    rw [(TARSKI.def1 _ y).mp ((FUNCOP_1.th13 (FINSEQ_1.Seg k) ∅).2 y hy)]
    exact (ORDINAL1.def12 ∅).mp zero_isNatural

/-- `TREES_1:56` (`Th56`) — `NAT, TrivialInfiniteTree are_equipotent`. -/
theorem th56 : TARSKI.are_equipotent (ORDINAL1.omega : TarskiSet.{u}) TrivialInfiniteTree := by
  obtain ⟨g, hg_fn, hg_dom, hg_val⟩ :=
    FUNCT_1.sch_Lambda (ORDINAL1.omega : TarskiSet.{u}) (fun k => FINSEQ_2.constSeq k (∅ : TarskiSet.{u}))
  have hg_inj : ∀ k1 k2, k1 ∈ ORDINAL1.omega → k2 ∈ ORDINAL1.omega → FUNCT_1.apply g k1 = FUNCT_1.apply g k2 → k1 = k2 := by
    intro k1 k2 hk1 hk2 heq
    rw [hg_val k1 hk1, hg_val k2 hk2] at heq
    have hl := congrArg FINSEQ_1.len heq
    rwa [FINSEQ_2.constSeq_len ((ORDINAL1.def12 k1).mpr hk1), FINSEQ_2.constSeq_len ((ORDINAL1.def12 k2).mpr hk2)] at hl
  have hg_rng : RELAT_1.rng g = TrivialInfiniteTree := by
    apply eq_of_mem; intro p
    rw [FUNCT_1.def3 hg_fn.2, mem_TrivialInfiniteTree]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hko : k ∈ ORDINAL1.omega := hg_dom ▸ hk
      exact ⟨k, (ORDINAL1.def12 k).mpr hko, hg_val k hko⟩
    · rintro ⟨k, hk, rfl⟩
      have hko : k ∈ ORDINAL1.omega := (ORDINAL1.def12 k).mp hk
      exact ⟨k, hg_dom.symm ▸ hko, (hg_val k hko).symm⟩
  exact are_equipotent_of_bijection hg_fn hg_dom hg_rng hg_inj

end TREES_1
