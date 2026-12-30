module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.WELLORD2
public import MizarCCL.ORDERS_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.FINSET_1
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.NAT_1
public import MizarCCL.RECDEF_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.TREES_1

/-!
# TREES_2 — König's Lemma

Faithful Lean 4 translation of Mizar Mathematical Library article TREES_2
(vendor/mml/trees_2.miz, by Grzegorz Bancerek).
-/

@[expose] public section

namespace TREES_2

universe u

open TarskiSet

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Local arithmetic and finite-sequence helpers -/

private theorem eq_of_mem {X Y : TarskiSet.{u}} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  XBOOLE_0.def10.mpr ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

private theorem eq_of_sub {X Y : TarskiSet.{u}} (h1 : X ⊆ Y) (h2 : Y ⊆ X) : X = Y :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  FINSEQ_1.len_empty ▸ FINSEQ_1.len_isNatural FINSEQ_1.empty_isFinSequence

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h := FINSEQ_1.len_isNatural (FINSEQ_1.singletonSeq_isFinSequence (∅ : TarskiSet.{u}))
  rwa [FINSEQ_1.len_singletonSeq] at h

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
  apply eq_of_mem; intro x
  show x ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ x ∈ ORDINAL1.succ (∅ : TarskiSet.{u})
  rw [TARSKI.def1, ORDINAL1.succ_def, XBOOLE_0.def3, TARSKI.def1]
  exact ⟨Or.inr, fun h => h.elim (fun h0 => (not_mem_empty x h0).elim) id⟩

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

private theorem nat_add_one_eq_succ {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n +ᶜ FUNCT_3.one = ORDINAL1.succ n :=
  (NAT_1.th38 hn).symm

private theorem nat_lt_succ {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n <ᵉ ORDINAL1.succ n := by
  rw [← nat_add_one_eq_succ hn]
  have h01 : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
    ⟨NAT_1.th2 one_isNatural, fun h => not_mem_empty ∅ (by have hm : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 _ _).mpr rfl; rwa [← h] at hm)⟩
  have h := XREAL_1.th8 (nat_isReal zero_isNatural) (nat_isReal one_isNatural)
    (nat_isReal hn) (nat_isReal hn) h01 (nat_le_refl hn)
  have hz : (∅ : TarskiSet.{u}) +ᶜ n = n := by
    have h1 := FINSEQ_1.th22 FINSEQ_1.empty_isFinSequence (FINSEQ_2.constSeq_isFinSequence hn (∅ : TarskiSet.{u}))
    rw [(FINSEQ_1.th34 (FINSEQ_2.constSeq_isFinSequence hn (∅ : TarskiSet.{u}))).2,
        FINSEQ_2.constSeq_len hn, FINSEQ_1.len_empty] at h1
    exact h1.symm
  rwa [hz, XCMPLX_0.add_comm (nat_isComplex one_isNatural) (nat_isComplex hn)] at h

private theorem nat_lt_iff_mem {n m : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) :
    n <ᵉ m ↔ n ∈ m := by
  -- Induction on m: for m = 0, both false; for m = succ k, n < succ k ↔ n ≤ k ↔ n ∈ k ∨ n = k ↔ n ∈ succ k
  have hInd : ∀ m, ORDINAL1.isNatural m → ∀ n, ORDINAL1.isNatural n → (n <ᵉ m ↔ n ∈ m) := by
    refine NAT_1.sch_Ind (fun m => ∀ n, ORDINAL1.isNatural n → (n <ᵉ m ↔ n ∈ m)) ?_ ?_
    · intro n hn
      constructor
      · intro hlt
        exact absurd (nat_le_antisymm hn zero_isNatural hlt.1 (NAT_1.th2 hn)) hlt.2
      · intro hmem; exact (not_mem_empty n hmem).elim
    · intro k hk ih n hn
      rw [nat_add_one_eq_succ hk, ORDINAL1.succ_def, XBOOLE_0.def3, TARSKI.def1]
      constructor
      · intro hlt
        have hle : n ≤ᵉ k := (NAT_1.th13 hn hk).mp (by rwa [nat_add_one_eq_succ hk])
        by_cases hnk : n = k
        · exact Or.inr hnk
        · exact Or.inl ((ih n hn).mp ⟨hle, hnk⟩)
      · rintro (hmem | rfl)
        · have hlt := (ih n hn).mpr hmem
          have hks := nat_lt_succ hk
          exact ⟨nat_le_trans hn hk (ORDINAL1.succ_isNatural hk) hlt.1 hks.1,
            fun heq => hks.2 (nat_le_antisymm hk (ORDINAL1.succ_isNatural hk) hks.1 (by rw [ORDINAL1.succ_def, ← heq]; exact hlt.1))⟩
        · exact nat_lt_succ hk
  exact hInd m hm n hn

private theorem nat_le_iff_subset {n m : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) :
    n ≤ᵉ m ↔ n ⊆ m := by
  constructor
  · intro hle
    rcases ORDINAL1.th14 (ORDINAL1.natural_isOrdinal hn) (ORDINAL1.natural_isOrdinal hm) with hlt | heq | hgt
    · exact (ORDINAL1.natural_isOrdinal hm).1 _ hlt
    · subst heq; exact fun _ h => h
    · exfalso
      have hlt' : m <ᵉ n := (nat_lt_iff_mem hm hn).mpr hgt
      exact hlt'.2 (nat_le_antisymm hm hn hlt'.1 hle)
  · intro hsub
    rcases ORDINAL1.th14 (ORDINAL1.natural_isOrdinal hn) (ORDINAL1.natural_isOrdinal hm) with hlt | heq | hgt
    · exact ((nat_lt_iff_mem hn hm).mpr hlt).1
    · subst heq; exact nat_le_refl hm
    · exfalso
      exact ORDINAL1.not_mem_self m (hsub m hgt)

private theorem one_le_succ {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    FUNCT_3.one ≤ᵉ ORDINAL1.succ k := by
  rw [nat_le_iff_subset one_isNatural (ORDINAL1.succ_isNatural hk)]
  intro z hz
  have hz0 : z = ∅ := (TARSKI.def1 _ _).mp hz
  rw [hz0]
  rcases ORDINAL1.th14 ORDINAL1.empty_isOrdinal (ORDINAL1.natural_isOrdinal hk) with hlt | heq | hgt
  · rw [ORDINAL1.succ_def, XBOOLE_0.def3]; exact Or.inl hlt
  · rw [← heq, ORDINAL1.succ_def, XBOOLE_0.def3, TARSKI.def1]; exact Or.inr rfl
  · exact absurd hgt (not_mem_empty _)

private theorem ssubset_trans {A B C : TarskiSet.{u}}
    (h1 : XBOOLE_0.ssubset A B) (h2 : XBOOLE_0.ssubset B C) : XBOOLE_0.ssubset A C :=
  ⟨fun x hx => h2.1 x (h1.1 x hx), fun heq => h1.2 (eq_of_sub h1.1 (heq ▸ h2.1))⟩

private theorem ssubset_of_ssubset_of_subset {A B C : TarskiSet.{u}}
    (h1 : XBOOLE_0.ssubset A B) (h2 : B ⊆ C) : XBOOLE_0.ssubset A C :=
  ⟨fun x hx => h2 x (h1.1 x hx), fun heq => h1.2 (eq_of_sub h1.1 (heq ▸ h2))⟩

private theorem dom_mono {R S : TarskiSet.{u}} (h : R ⊆ S) : RELAT_1.dom R ⊆ RELAT_1.dom S :=
  (RELAT_1.th11 h).1

private theorem concat_isFinSequenceOf {D p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D q) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.concat p q) := by
  refine ⟨FINSEQ_1.concat_isFinSequence hp.1 hq.1, fun y hy => ?_⟩
  rw [FINSEQ_1.th31 hp.1 hq.1, XBOOLE_0.def3] at hy
  rcases hy with h1 | h2
  · exact hp.2 y h1
  · exact hq.2 y h2

private theorem len_concat_singleton {v x : TarskiSet.{u}} (hv : FINSEQ_1.isFinSequence v) :
    FINSEQ_1.len (FINSEQ_1.concat v (FINSEQ_1.singletonSeq x)) = ORDINAL1.succ (FINSEQ_1.len v) := by
  rw [FINSEQ_1.th22 hv (FINSEQ_1.singletonSeq_isFinSequence x), FINSEQ_1.len_singletonSeq]
  exact nat_add_one_eq_succ (FINSEQ_1.len_isNatural hv)

private theorem len_le_of_subset {p q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hq : FINSEQ_1.isFinSequence q) (h : p ⊆ q) :
    FINSEQ_1.len p ⊆ FINSEQ_1.len q := by
  have hdom : RELAT_1.dom p ⊆ RELAT_1.dom q := dom_mono h
  rw [← FINSEQ_1.def3 hp, ← FINSEQ_1.def3 hq] at hdom
  have hnp := FINSEQ_1.len_isNatural hp
  have hnq := FINSEQ_1.len_isNatural hq
  rcases ORDINAL1.th14 (ORDINAL1.natural_isOrdinal hnp) (ORDINAL1.natural_isOrdinal hnq) with hlt | heq | hgt
  · exact (ORDINAL1.natural_isOrdinal hnq).1 _ hlt
  · exact heq ▸ fun _ hx => hx
  · exfalso
    have hne : FINSEQ_1.len p ≠ ∅ := by
      intro h0; rw [h0] at hgt; exact not_mem_empty _ hgt
    have h1le : FUNCT_3.one ≤ᵉ FINSEQ_1.len p := by
      rw [nat_le_iff_subset one_isNatural hnp]
      intro z hz
      have hz0 : z = ∅ := (TARSKI.def1 _ _).mp hz
      rw [hz0]
      rcases ORDINAL1.th14 ORDINAL1.empty_isOrdinal (ORDINAL1.natural_isOrdinal hnp) with h0lt | h0eq | h0gt
      · exact h0lt
      · exact absurd h0eq.symm hne
      · exact absurd h0gt (not_mem_empty _)
    have hmem : FINSEQ_1.len p ∈ FINSEQ_1.Seg (FINSEQ_1.len p) :=
      (FINSEQ_1.th1 hnp).mpr ⟨h1le, nat_le_refl hnp⟩
    have hmem' := hdom _ hmem
    have hle := ((FINSEQ_1.th1 hnp).mp hmem').2
    have hsub := (nat_le_iff_subset hnp hnq).mp hle
    exact ORDINAL1.not_mem_self (FINSEQ_1.len q) (hsub (FINSEQ_1.len q) hgt)

private theorem eq_of_subset_len_eq {p q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hq : FINSEQ_1.isFinSequence q) (h : p ⊆ q) (hlen : FINSEQ_1.len p = FINSEQ_1.len q) :
    p = q := by
  refine FUNCT_1.th2 hp.1 hq.1 (by rw [← FINSEQ_1.def3 hp, ← FINSEQ_1.def3 hq, hlen]) fun x hx => ?_
  have hpair : TARSKI.pair x (FUNCT_1.apply p x) ∈ q :=
    h _ ((FUNCT_1.def2 (f := p) (x := x)).1 hx)
  exact ((FUNCT_1.th1 hq.1.2).mp hpair).2

private theorem eq_empty_of_len_zero {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (h : FINSEQ_1.len p = (∅ : TarskiSet.{u})) : p = ∅ := by
  refine FUNCT_1.th2 hp.1 FUNCT_1.empty_isFunction ?_ (fun x hx => absurd hx (by
    rw [← FINSEQ_1.def3 hp, h, FINSEQ_1.seg_zero]; exact not_mem_empty _))
  rw [← FINSEQ_1.def3 hp, h, FINSEQ_1.seg_zero, RELAT_1.th38.1]

private theorem seg_mono {n m : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hm : ORDINAL1.isNatural m) (h : n ⊆ m) : FINSEQ_1.Seg n ⊆ FINSEQ_1.Seg m := by
  intro k hk
  have hkN : ORDINAL1.isNatural k := FINSEQ_1.seg_subset_NAT n k hk
  have ⟨h1, h2⟩ := (FINSEQ_1.th1 hkN).mp hk
  exact (FINSEQ_1.th1 hkN).mpr ⟨h1, nat_le_trans hkN hn hm h2 ((nat_le_iff_subset hn hm).mpr h)⟩

private theorem concat_singleton_inj {p1 p2 x1 x2 : TarskiSet.{u}}
    (hp1 : FINSEQ_1.isFinSequence p1) (hp2 : FINSEQ_1.isFinSequence p2)
    (h : FINSEQ_1.concat p1 (FINSEQ_1.singletonSeq x1) =
         FINSEQ_1.concat p2 (FINSEQ_1.singletonSeq x2)) :
    p1 = p2 ∧ x1 = x2 := by
  have hlen12 : FINSEQ_1.len p1 = FINSEQ_1.len p2 := by
    have he := congrArg FINSEQ_1.len h
    rw [len_concat_singleton hp1, len_concat_singleton hp2] at he
    exact ORDINAL1.th7 he
  have hp12 : p1 = p2 := by
    refine FINSEQ_1.th14 hp1 hp2 hlen12 fun k hk h1k hkl => ?_
    have hk1 : k ∈ RELAT_1.dom p1 := (FINSEQ_1.def3 hp1) ▸ (FINSEQ_1.th1 hk).mpr ⟨h1k, hkl⟩
    have hk2 : k ∈ RELAT_1.dom p2 := (FINSEQ_1.def3 hp2) ▸ (FINSEQ_1.th1 hk).mpr ⟨h1k, hlen12 ▸ hkl⟩
    rw [← (FINSEQ_1.def7 hp1 (FINSEQ_1.singletonSeq_isFinSequence x1)).2.1 k hk1, h,
        (FINSEQ_1.def7 hp2 (FINSEQ_1.singletonSeq_isFinSequence x2)).2.1 k hk2]
  subst hp12
  have hsing := FINSEQ_1.th33 (FINSEQ_1.singletonSeq_isFinSequence x1)
    (FINSEQ_1.singletonSeq_isFinSequence x2) hp1 (Or.inr h)
  exact ⟨rfl, FINSEQ_1.th76 hsing⟩

private theorem card_isNatural_of_finite {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X) :
    ORDINAL1.isNatural (CARD_1.card X) := by
  obtain ⟨n, hn, heq⟩ := CARD_1.th43 hX
  have h1 : CARD_1.card X = n :=
    ((CARD_1.th5 X n).mp heq).trans ((FINSEQ_1.th55 hn).symm.trans (FINSEQ_1.th57 hn))
  rw [h1]; exact hn

noncomputable def replaceSet (A : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.rng (Classical.choose (FUNCT_1.sch_Lambda A F))

theorem mem_replaceSet (A : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) (y : TarskiSet.{u}) :
    y ∈ replaceSet A F ↔ ∃ x, x ∈ A ∧ y = F x := by
  have ⟨hfun, hdom, happ⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda A F)
  unfold replaceSet
  rw [FUNCT_1.def3 hfun.2]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hdom] at hx
    exact ⟨x, hx, happ x hx⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hdom.symm ▸ hx, (happ x hx).symm⟩

private theorem card_replace_le (A : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    CARD_1.card (replaceSet A F) ⊆ CARD_1.card A := by
  let f := Classical.choose (FUNCT_1.sch_Lambda A F)
  have ⟨hfun, hdom, _⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda A F)
  change CARD_1.card (RELAT_1.rng f) ⊆ CARD_1.card A
  exact (CARD_1.th12 (RELAT_1.rng f) A).mpr ⟨f, hfun, hdom, fun _ h => h⟩

private theorem replace_isFinite {A : TarskiSet.{u}} (hA : FINSET_1.isFinite A)
    (F : TarskiSet.{u} → TarskiSet.{u}) : FINSET_1.isFinite (replaceSet A F) := by
  have ⟨hfun, hdom, _⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda A F)
  unfold replaceSet
  exact FINSET_1.th8 hfun (hdom.symm ▸ hA)

private theorem nat_isFinite {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSET_1.isFinite n :=
  NAT_1.sch_Ind FINSET_1.isFinite FINSET_1.empty_isFinite
    (fun k hk ih => by
      rw [nat_add_one_eq_succ hk, ORDINAL1.succ_def]
      exact FINSET_1.union_isFinite ih (FINSET_1.singleton_isFinite k)) n hn

/-! ## Theorems 1–8 and Tree Structural Induction -/

/-- TREES_2:1 (Th1) — Two prefixes of the same finite sequence are subset-comparable. -/
theorem th1 {v1 v2 v : TarskiSet.{u}} (hv1 : FINSEQ_1.isFinSequence v1)
    (hv2 : FINSEQ_1.isFinSequence v2) (hv : FINSEQ_1.isFinSequence v)
    (h1 : v1 ⊆ v) (h2 : v2 ⊆ v) :
    XBOOLE_0.are_ccomparable v1 v2 := by
  have h1' : ∀ p q, FINSEQ_1.isFinSequence p → FINSEQ_1.isFinSequence q →
      p ⊆ v → q ⊆ v → FINSEQ_1.len p ⊆ FINSEQ_1.len q → p ⊆ q := by
    intro p q hp hq hpv hqv hle
    have hdom : RELAT_1.dom p ⊆ RELAT_1.dom q := by
      rw [← FINSEQ_1.def3 hp, ← FINSEQ_1.def3 hq]
      exact seg_mono (FINSEQ_1.len_isNatural hp) (FINSEQ_1.len_isNatural hq) hle
    intro z hz
    obtain ⟨x, y, rfl⟩ := hp.1.1 z hz
    have ⟨hx, hy⟩ := (FUNCT_1.th1 hp.1.2).mp hz
    have hxq := hdom _ hx
    have hyv1 : TARSKI.pair x y ∈ v := hpv _ hz
    have hyv2 : TARSKI.pair x (FUNCT_1.apply q x) ∈ v :=
      hqv _ ((FUNCT_1.def2 (f := q) (x := x)).1 hxq)
    have heq : y = FUNCT_1.apply q x := hv.1.2 x y _ hyv1 hyv2
    rw [heq]
    exact (FUNCT_1.def2 (f := q) (x := x)).1 hxq
  rcases ORDINAL1.th14 (ORDINAL1.natural_isOrdinal (FINSEQ_1.len_isNatural hv1))
      (ORDINAL1.natural_isOrdinal (FINSEQ_1.len_isNatural hv2)) with hlt | heq | hgt
  · exact Or.inl (h1' v1 v2 hv1 hv2 h1 h2 ((ORDINAL1.natural_isOrdinal (FINSEQ_1.len_isNatural hv2)).1 _ hlt))
  · exact Or.inl (h1' v1 v2 hv1 hv2 h1 h2 (heq ▸ fun _ hx => hx))
  · exact Or.inr (h1' v2 v1 hv2 hv1 h2 h1 ((ORDINAL1.natural_isOrdinal (FINSEQ_1.len_isNatural hv1)).1 _ hgt))

/-- TREES_2:2 (Th2) — A proper prefix and a prefix of the same finite sequence are subset-comparable. -/
theorem th2 {v1 v2 v : TarskiSet.{u}} (hv1 : FINSEQ_1.isFinSequence v1)
    (hv2 : FINSEQ_1.isFinSequence v2) (hv : FINSEQ_1.isFinSequence v)
    (h1 : XBOOLE_0.ssubset v1 v) (h2 : v2 ⊆ v) :
    XBOOLE_0.are_ccomparable v1 v2 :=
  th1 hv1 hv2 hv h1.1 h2

/-- TREES_2:3 (Th3) — A finite sequence of length k+1 splits as v2 ^ <*x*> with len v2 = k. -/
theorem th3 {v1 k : TarskiSet.{u}} (hv1 : FINSEQ_1.isFinSequence v1) (_hk : ORDINAL1.isNatural k)
    (hlen : FINSEQ_1.len v1 = ORDINAL1.succ k) :
    ∃ v2 x, FINSEQ_1.isFinSequence v2 ∧
      v1 = FINSEQ_1.concat v2 (FINSEQ_1.singletonSeq x) ∧ FINSEQ_1.len v2 = k := by
  have hne : v1 ≠ ∅ := by
    intro h0; rw [h0, FINSEQ_1.len_empty] at hlen
    have hkmem : k ∈ ORDINAL1.succ k := by
      rw [ORDINAL1.succ_def, XBOOLE_0.def3, TARSKI.def1]; exact Or.inr rfl
    exact not_mem_empty k (hlen ▸ hkmem)
  obtain ⟨v2, x, hv2, heq⟩ := FINSEQ_1.th46 hv1 hne
  refine ⟨v2, x, hv2, heq, ?_⟩
  have h1 : ORDINAL1.succ (FINSEQ_1.len v2) = ORDINAL1.succ k := by
    rw [← len_concat_singleton hv2, ← heq, hlen]
  exact ORDINAL1.th7 h1

/-- TREES_2:4 (Th4) — ProperPrefixes (v ^ <*x*>) = ProperPrefixes v ∪ {v}. -/
theorem th4 {v x : TarskiSet.{u}} (hv : FINSEQ_1.isFinSequence v) :
    TREES_1.ProperPrefixes (FINSEQ_1.concat v (FINSEQ_1.singletonSeq x)) =
      TREES_1.ProperPrefixes v ∪ TARSKI.singleton v := by
  have hvx : FINSEQ_1.isFinSequence (FINSEQ_1.concat v (FINSEQ_1.singletonSeq x)) :=
    FINSEQ_1.concat_isFinSequence hv (FINSEQ_1.singletonSeq_isFinSequence x)
  have hsub : v ⊆ FINSEQ_1.concat v (FINSEQ_1.singletonSeq x) :=
    (TREES_1.th1 hv hvx).mpr ⟨FINSEQ_1.singletonSeq x, FINSEQ_1.singletonSeq_isFinSequence x, rfl⟩
  have hne : v ≠ FINSEQ_1.concat v (FINSEQ_1.singletonSeq x) := by
    intro heq
    have hlen : FINSEQ_1.len v = ORDINAL1.succ (FINSEQ_1.len v) := by
      have h1 := congrArg FINSEQ_1.len heq
      rw [len_concat_singleton hv] at h1
      exact h1
    have hmem : FINSEQ_1.len v ∈ ORDINAL1.succ (FINSEQ_1.len v) := by
      rw [ORDINAL1.succ_def, XBOOLE_0.def3, TARSKI.def1]; exact Or.inr rfl
    rw [← hlen] at hmem
    exact ORDINAL1.not_mem_self (FINSEQ_1.len v) hmem
  apply eq_of_mem; intro q
  rw [XBOOLE_0.def3, TARSKI.def1]
  constructor
  · intro hqpp
    have hq : FINSEQ_1.isFinSequence q := TREES_1.th11 hqpp
    have hqss : XBOOLE_0.ssubset q (FINSEQ_1.concat v (FINSEQ_1.singletonSeq x)) :=
      (TREES_1.th12 hq).mp hqpp
    rcases th1 hq hv hvx hqss.1 hsub with hqv | hvq
    · by_cases heq : q = v
      · exact Or.inr heq
      · exact Or.inl ((TREES_1.th12 hq).mpr ⟨hqv, heq⟩)
    · have hlen_le := len_le_of_subset hq hvx hqss.1
      rw [len_concat_singleton hv] at hlen_le
      have hlen_ne : FINSEQ_1.len q ≠ ORDINAL1.succ (FINSEQ_1.len v) := fun heq =>
        hqss.2 (eq_of_subset_len_eq hq hvx hqss.1 (by rw [heq, len_concat_singleton hv]))
      have hlen_q_lt : FINSEQ_1.len q ∈ ORDINAL1.succ (FINSEQ_1.len v) := by
        rcases ORDINAL1.th14 (ORDINAL1.natural_isOrdinal (FINSEQ_1.len_isNatural hq))
            (ORDINAL1.natural_isOrdinal (ORDINAL1.succ_isNatural (FINSEQ_1.len_isNatural hv))) with hlt | heq | hgt
        · exact hlt
        · exact absurd heq hlen_ne
        · exact absurd (hlen_le _ hgt)
            (ORDINAL1.not_mem_self (ORDINAL1.succ (FINSEQ_1.len v)))
      have hlen_q_le_v : FINSEQ_1.len q ⊆ FINSEQ_1.len v := by
        rw [ORDINAL1.succ_def, XBOOLE_0.def3, TARSKI.def1] at hlen_q_lt
        rcases hlen_q_lt with hlt | heq
        · exact (ORDINAL1.natural_isOrdinal (FINSEQ_1.len_isNatural hv)).1 _ hlt
        · exact heq ▸ fun _ h => h
      have hlen_v_le_q := len_le_of_subset hv hq hvq
      have hlen_eq : FINSEQ_1.len v = FINSEQ_1.len q := eq_of_sub hlen_v_le_q hlen_q_le_v
      exact Or.inr (eq_of_subset_len_eq hv hq hvq hlen_eq).symm
  · rintro (hqpp | rfl)
    · have hq := TREES_1.th11 hqpp
      exact (TREES_1.th12 hq).mpr (ssubset_of_ssubset_of_subset ((TREES_1.th12 hq).mp hqpp) hsub)
    · exact (TREES_1.th12 hv).mpr ⟨hsub, hne⟩

/-- TREES_2:sch 1 (TreeStructInd) — Structural induction on a tree. -/
theorem sch_TreeStructInd {T : TarskiSet.{u}} (hT : TREES_1.isTree T)
    (P : TarskiSet.{u} → Prop)
    (h0 : P (∅ : TarskiSet.{u}))
    (hstep : ∀ t n, t ∈ T → ORDINAL1.isNatural n → P t →
      FINSEQ_1.concat t (FINSEQ_1.singletonSeq n) ∈ T →
      P (FINSEQ_1.concat t (FINSEQ_1.singletonSeq n))) :
    ∀ t, t ∈ T → P t := by
  have hInd : ∀ k, ORDINAL1.isNatural k → ∀ t, t ∈ T → FINSEQ_1.len t = k → P t := by
    refine NAT_1.sch_Ind (fun k => ∀ t, t ∈ T → FINSEQ_1.len t = k → P t) ?_ ?_
    · intro t ht hlen
      have hfq := TREES_1.th19 hT ht
      have ht0 : t = ∅ := eq_empty_of_len_zero hfq.1 hlen
      exact ht0 ▸ h0
    · intro k hk ih t ht hlen
      have hfq := TREES_1.th19 hT ht
      rw [nat_add_one_eq_succ hk] at hlen
      obtain ⟨v2, x, hv2, heq, hlen2⟩ := th3 hfq.1 hk hlen
      have hv2T : v2 ∈ T := by
        have hsub : v2 ⊆ t := (TREES_1.th1 hv2 hfq.1).mpr ⟨FINSEQ_1.singletonSeq x, FINSEQ_1.singletonSeq_isFinSequence x, heq⟩
        exact TREES_1.th20 hT hv2 ht hsub
      have hxN : ORDINAL1.isNatural x := by
        have h1 : x ∈ RELAT_1.rng t := by
          rw [heq, FINSEQ_1.th31 hv2 (FINSEQ_1.singletonSeq_isFinSequence x), XBOOLE_0.def3]
          right
          have hr := (RELAT_1.th9 (FINSEQ_1.th37 x)).2
          rw [hr]; exact (TARSKI.def1 _ _).mpr rfl
        exact hfq.2 _ h1
      rw [heq]
      exact hstep v2 x hv2T hxN (ih v2 hv2T hlen2) (heq ▸ ht)
  intro t ht
  exact hInd (FINSEQ_1.len t) (FINSEQ_1.len_isNatural (TREES_1.th19 hT ht).1) t ht rfl

/-- TREES_2:5 (Th5) — Extensionality for trees over FinSequence of NAT. -/
theorem th5 {W1 W2 : TarskiSet.{u}} (hW1 : TREES_1.isTree W1) (hW2 : TREES_1.isTree W2)
    (h : ∀ p, FINSEQ_1.isFinSequenceOf ORDINAL1.omega p → (p ∈ W1 ↔ p ∈ W2)) :
    W1 = W2 := by
  apply eq_of_mem; intro x
  constructor
  · intro hx; exact (h x (TREES_1.th19 hW1 hx)).mp hx
  · intro hx; exact (h x (TREES_1.th19 hW2 hx)).mpr hx

/-- TREES_2:def 1 (redefinition of =) — Tree extensionality characterization. -/
theorem def1 {W1 W2 : TarskiSet.{u}} (hW1 : TREES_1.isTree W1) (hW2 : TREES_1.isTree W2) :
    W1 = W2 ↔ ∀ p, FINSEQ_1.isFinSequenceOf ORDINAL1.omega p → (p ∈ W1 ↔ p ∈ W2) :=
  ⟨fun heq _ _ => heq ▸ Iff.rfl, th5 hW1 hW2⟩

/-- Helper: T with-replacement (p, T1) is a Tree. -/
theorem withReplacement_isTree {T p T1 : TarskiSet.{u}} (hT : TREES_1.isTree T)
    (hpT : p ∈ T) (hT1 : TREES_1.isTree T1) :
    TREES_1.isTree (TREES_1.withReplacement T p T1) := by
  have hp := TREES_1.th19 hT hpT
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro q hq
    rcases (TREES_1.def9 hT hpT hT1).mp hq with ⟨hqT, _⟩ | ⟨r, hrT1, rfl⟩
    · exact hT.1.1 q hqT
    · exact (FINSEQ_1.def11 ORDINAL1.omega _).mpr
        (concat_isFinSequenceOf hp (TREES_1.th19 hT1 hrT1))
  · intro q hqSeq hq
    rcases (TREES_1.def9 hT hpT hT1).mp hq with ⟨hqT, hnotss⟩ | ⟨r, hrT1, rfl⟩
    · intro u hu
      have huT : u ∈ T := hT.1.2.1 q hqSeq hqT u hu
      have huSeq := TREES_1.th11 hu
      have huss : XBOOLE_0.ssubset u q := (TREES_1.th12 huSeq).mp hu
      apply (TREES_1.def9 hT hpT hT1).mpr
      exact Or.inl ⟨huT, fun hpu => hnotss (ssubset_trans hpu huss)⟩
    · intro u hu
      have huSeq := TREES_1.th11 hu
      have huss := (TREES_1.th12 huSeq).mp hu
      have hr := TREES_1.th19 hT1 hrT1
      have hpr := FINSEQ_1.concat_isFinSequence hp.1 hr.1
      have hp_sub : p ⊆ FINSEQ_1.concat p r :=
        (TREES_1.th1 hp.1 hpr).mpr ⟨r, hr.1, rfl⟩
      apply (TREES_1.def9 hT hpT hT1).mpr
      rcases th1 huSeq hp.1 hpr huss.1 hp_sub with hup | hpu
      · by_cases heq : u = p
        · refine Or.inr ⟨∅, TREES_1.th22 hT1, ?_⟩
          rw [heq, (FINSEQ_1.th34 hp.1).1]
        · exact Or.inl ⟨TREES_1.th20 hT huSeq hpT hup,
            fun hpu' => heq (eq_of_sub hup hpu'.1)⟩
      · obtain ⟨s, hs, hus⟩ := (TREES_1.th1 hp.1 huSeq).mp hpu
        have hsr : s ⊆ r := by
          have h1 : FINSEQ_1.concat p s ⊆ FINSEQ_1.concat p r := hus ▸ huss.1
          obtain ⟨t, ht, hprt⟩ := (TREES_1.th1 (FINSEQ_1.concat_isFinSequence hp.1 hs) hpr).mp h1
          rw [FINSEQ_1.th32 hp.1 hs ht] at hprt
          have hst : r = FINSEQ_1.concat s t :=
            FINSEQ_1.th33 hr.1 (FINSEQ_1.concat_isFinSequence hs ht) hp.1 (Or.inr hprt)
          exact (TREES_1.th1 hs hr.1).mpr ⟨t, ht, hst⟩
        exact Or.inr ⟨s, TREES_1.th20 hT1 hs hrT1 hsr, hus⟩
  · intro q k n hqSeq hk hn hqk hle
    rcases (TREES_1.def9 hT hpT hT1).mp hqk with ⟨hqkT, hnotss⟩ | ⟨r, hrT1, heq⟩
    · apply (TREES_1.def9 hT hpT hT1).mpr
      have hqnT : FINSEQ_1.concat q (FINSEQ_1.singletonSeq n) ∈ T :=
        hT.1.2.2 q k n hqSeq hk hn hqkT hle
      by_cases hpss : XBOOLE_0.ssubset p (FINSEQ_1.concat q (FINSEQ_1.singletonSeq n))
      · exfalso
        have hp_in : p ∈ TREES_1.ProperPrefixes (FINSEQ_1.concat q (FINSEQ_1.singletonSeq n)) :=
          (TREES_1.th12 hp.1).mpr hpss
        rw [th4 hqSeq.1, XBOOLE_0.def3, TARSKI.def1] at hp_in
        have hqkSub : q ⊆ FINSEQ_1.concat q (FINSEQ_1.singletonSeq k) :=
          (TREES_1.th1 hqSeq.1 (FINSEQ_1.concat_isFinSequence hqSeq.1 (FINSEQ_1.singletonSeq_isFinSequence k))).mpr
            ⟨FINSEQ_1.singletonSeq k, FINSEQ_1.singletonSeq_isFinSequence k, rfl⟩
        rcases hp_in with hpq | hpq
        · exact hnotss (ssubset_of_ssubset_of_subset ((TREES_1.th12 hp.1).mp hpq) hqkSub)
        · rw [hpq] at hnotss; exact hnotss ⟨hqkSub, fun heq => by
            have hlen := congrArg FINSEQ_1.len heq
            rw [len_concat_singleton hqSeq.1] at hlen
            have hmem : FINSEQ_1.len q ∈ ORDINAL1.succ (FINSEQ_1.len q) := by
              rw [ORDINAL1.succ_def, XBOOLE_0.def3, TARSKI.def1]; exact Or.inr rfl
            rw [← hlen] at hmem
            exact ORDINAL1.not_mem_self (FINSEQ_1.len q) hmem⟩
      · exact Or.inl ⟨hqnT, hpss⟩
    · apply (TREES_1.def9 hT hpT hT1).mpr
      have hr := TREES_1.th19 hT1 hrT1
      by_cases hr0 : r = ∅
      · rw [hr0, (FINSEQ_1.th34 hp.1).1] at heq
        have hqkT : FINSEQ_1.concat q (FINSEQ_1.singletonSeq k) ∈ T := heq ▸ hpT
        have hqnT : FINSEQ_1.concat q (FINSEQ_1.singletonSeq n) ∈ T :=
          hT.1.2.2 q k n hqSeq hk hn hqkT hle
        by_cases hkn : n = k
        · rw [hkn, heq]
          exact Or.inr ⟨∅, TREES_1.th22 hT1, (FINSEQ_1.th34 hp.1).1.symm⟩
        · refine Or.inl ⟨hqnT, fun hpss => ?_⟩
          have hlen_eq : FINSEQ_1.len p = FINSEQ_1.len (FINSEQ_1.concat q (FINSEQ_1.singletonSeq n)) := by
            rw [← heq, len_concat_singleton hqSeq.1, len_concat_singleton hqSeq.1]
          exact hpss.2 (eq_of_subset_len_eq hp.1
            (FINSEQ_1.concat_isFinSequence hqSeq.1 (FINSEQ_1.singletonSeq_isFinSequence n)) hpss.1 hlen_eq)
      · obtain ⟨r', y, hr', hreq⟩ := FINSEQ_1.th46 hr.1 hr0
        rw [hreq, ← FINSEQ_1.th32 hp.1 hr' (FINSEQ_1.singletonSeq_isFinSequence y)] at heq
        have ⟨hqpr, hky⟩ := concat_singleton_inj hqSeq.1 (FINSEQ_1.concat_isFinSequence hp.1 hr') heq
        have hr'Nat : FINSEQ_1.isFinSequenceOf ORDINAL1.omega r' := by
          refine ⟨hr', fun z hz => hr.2 z ?_⟩
          rw [hreq, FINSEQ_1.th31 hr' (FINSEQ_1.singletonSeq_isFinSequence y), XBOOLE_0.def3]
          exact Or.inl hz
        have hr'n : FINSEQ_1.concat r' (FINSEQ_1.singletonSeq n) ∈ T1 :=
          hT1.1.2.2 r' k n hr'Nat hk hn (hky ▸ hreq ▸ hrT1) hle
        refine Or.inr ⟨FINSEQ_1.concat r' (FINSEQ_1.singletonSeq n), hr'n, ?_⟩
        rw [hqpr, FINSEQ_1.th32 hp.1 hr' (FINSEQ_1.singletonSeq_isFinSequence n)]
  · intro hempty
    have h0 : (∅ : TarskiSet.{u}) ∈ TREES_1.withReplacement T p T1 := by
      apply (TREES_1.def9 hT hpT hT1).mpr
      by_cases hp0 : p = ∅
      · exact Or.inr ⟨∅, TREES_1.th22 hT1, by rw [hp0, (FINSEQ_1.th34 FINSEQ_1.empty_isFinSequence).1]⟩
      · exact Or.inl ⟨TREES_1.th22 hT, fun hss => hp0 (eq_of_sub hss.1 (fun _ h => (not_mem_empty _ h).elim))⟩
    rw [hempty] at h0
    exact not_mem_empty _ h0

/-- TREES_2:6 (Th6) — p ∈ W → W = W with-replacement (p, W | p). -/
theorem th6 {W p : TarskiSet.{u}} (hW : TREES_1.isTree W) (hp : p ∈ W) :
    W = TREES_1.withReplacement W p (TREES_1.subtree W p) := by
  have hWp := TREES_1.subtree_isTree hW hp
  have hpSeq := TREES_1.th19 hW hp
  refine th5 hW (withReplacement_isTree hW hp hWp) fun q hq => ?_
  rw [TREES_1.def9 hW hp hWp]
  constructor
  · intro hqW
    by_cases hpss : XBOOLE_0.ssubset p q
    · obtain ⟨r, hr, hqr⟩ := (TREES_1.th1 hpSeq.1 hq.1).mp hpss.1
      have hrNat : FINSEQ_1.isFinSequenceOf ORDINAL1.omega r := by
        refine ⟨hr, fun z hz => hq.2 z ?_⟩
        rw [hqr, FINSEQ_1.th31 hpSeq.1 hr, XBOOLE_0.def3]
        exact Or.inr hz
      exact Or.inr ⟨r, (TREES_1.def6 hrNat).mpr (hqr ▸ hqW), hqr⟩
    · exact Or.inl ⟨hqW, hpss⟩
  · rintro (⟨hqW, _⟩ | ⟨r, hrWp, rfl⟩)
    · exact hqW
    · exact (TREES_1.def6 (TREES_1.th19 hWp hrWp)).mp hrWp

/-- TREES_2:7 (Th7) — p ∈ W ∧ q ∈ W ∧ ¬(p ⊆ q) → q ∈ W with-replacement (p, W1). -/
theorem th7 {W W1 p q : TarskiSet.{u}} (hW : TREES_1.isTree W) (hW1 : TREES_1.isTree W1)
    (hp : p ∈ W) (hq : q ∈ W) (hnot : ¬ p ⊆ q) :
    q ∈ TREES_1.withReplacement W p W1 :=
  (TREES_1.def9 hW hp hW1).mpr (Or.inl ⟨hq, fun hss => hnot hss.1⟩)

/-- TREES_2:8 (Th8) — Replacements at incomparable nodes commute. -/
theorem th8 {W W1 W2 p q : TarskiSet.{u}} (hW : TREES_1.isTree W)
    (hW1 : TREES_1.isTree W1) (hW2 : TREES_1.isTree W2)
    (hp : p ∈ W) (hq : q ∈ W) (hinc : ¬ XBOOLE_0.are_ccomparable p q) :
    TREES_1.withReplacement (TREES_1.withReplacement W p W1) q W2 =
      TREES_1.withReplacement (TREES_1.withReplacement W q W2) p W1 := by
  have hnotpq : ¬ p ⊆ q := fun h => hinc (Or.inl h)
  have hnotqp : ¬ q ⊆ p := fun h => hinc (Or.inr h)
  have hpSeq := TREES_1.th19 hW hp
  have hqSeq := TREES_1.th19 hW hq
  have hWp1 := withReplacement_isTree hW hp hW1
  have hWq2 := withReplacement_isTree hW hq hW2
  have hq_in : q ∈ TREES_1.withReplacement W p W1 := th7 hW hW1 hp hq hnotpq
  have hp_in : p ∈ TREES_1.withReplacement W q W2 := th7 hW hW2 hq hp hnotqp
  have hno_both : ∀ r, FINSEQ_1.isFinSequence r → ¬ (p ⊆ r ∧ q ⊆ r) := fun r hr ⟨hpr, hqr⟩ =>
    hinc (th1 hpSeq.1 hqSeq.1 hr hpr hqr)
  refine th5 (withReplacement_isTree hWp1 hq_in hW2) (withReplacement_isTree hWq2 hp_in hW1) fun r hr => ?_
  rw [TREES_1.def9 hWp1 hq_in hW2, TREES_1.def9 hW hp hW1,
      TREES_1.def9 hWq2 hp_in hW1, TREES_1.def9 hW hq hW2]
  constructor
  · rintro (⟨⟨hrW, hnp⟩ | ⟨s, hs1, rfl⟩, hnq⟩ | ⟨s, hs2, rfl⟩)
    · exact Or.inl ⟨Or.inl ⟨hrW, hnq⟩, hnp⟩
    · exact Or.inr ⟨s, hs1, rfl⟩
    · have hs := TREES_1.th19 hW2 hs2
      have hqsub : q ⊆ FINSEQ_1.concat q s :=
        (TREES_1.th1 hqSeq.1 (FINSEQ_1.concat_isFinSequence hqSeq.1 hs.1)).mpr ⟨s, hs.1, rfl⟩
      exact Or.inl ⟨Or.inr ⟨s, hs2, rfl⟩, fun hpss =>
        hno_both _ (FINSEQ_1.concat_isFinSequence hqSeq.1 hs.1) ⟨hpss.1, hqsub⟩⟩
  · rintro (⟨⟨hrW, hnq⟩ | ⟨s, hs2, rfl⟩, hnp⟩ | ⟨s, hs1, rfl⟩)
    · exact Or.inl ⟨Or.inl ⟨hrW, hnp⟩, hnq⟩
    · exact Or.inr ⟨s, hs2, rfl⟩
    · have hs := TREES_1.th19 hW1 hs1
      have hpsub : p ⊆ FINSEQ_1.concat p s :=
        (TREES_1.th1 hpSeq.1 (FINSEQ_1.concat_isFinSequence hpSeq.1 hs.1)).mpr ⟨s, hs.1, rfl⟩
      exact Or.inl ⟨Or.inr ⟨s, hs1, rfl⟩, fun hqss =>
        hno_both _ (FINSEQ_1.concat_isFinSequence hpSeq.1 hs.1) ⟨hpsub, hqss.1⟩⟩

/-! ## Definitions 2–6: finite-order, Chain, Level, succ, W-level n, and Theorems 9–18 -/

/-- TREES_2:def 2 — A tree T is finite-order if some n never appears as a child index. -/
def isFiniteOrder (T : TarskiSet.{u}) : Prop :=
  ∃ n, ORDINAL1.isNatural n ∧ ∀ t, t ∈ T → FINSEQ_1.concat t (FINSEQ_1.singletonSeq n) ∉ T

/-- TREES_2:def 3 — Chain of W: a subset of W whose elements are pairwise subset-comparable. -/
def isChain (W C : TarskiSet.{u}) : Prop :=
  C ⊆ W ∧ ∀ p q, p ∈ C → q ∈ C → XBOOLE_0.are_ccomparable p q

/-- TREES_2:def 6 — W-level n = { w ∈ W | len w = n }. -/
noncomputable def level (W n : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation W (fun w => FINSEQ_1.len w = n))

theorem mem_level (W n x : TarskiSet.{u}) :
    x ∈ level W n ↔ x ∈ W ∧ FINSEQ_1.len x = n :=
  Classical.choose_spec (XBOOLE_0.sch_separation W (fun w => FINSEQ_1.len w = n)) x

/-- TREES_2:def 4 — Level of W: a subset of W equal to W-level n for some n ∈ NAT. -/
def isLevel (W L : TarskiSet.{u}) : Prop :=
  L ⊆ W ∧ ∃ n, ORDINAL1.isNatural n ∧ L = level W n

theorem level_isLevel {W n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    isLevel W (level W n) :=
  ⟨fun x hx => ((mem_level W n x).mp hx).1, n, hn, rfl⟩

/-- TREES_2:def 5 — succ w = { w ^ <*n*> | n ∈ NAT ∧ w ^ <*n*> ∈ W }. -/
noncomputable def succ (W w : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation W (fun x =>
    ∃ n, ORDINAL1.isNatural n ∧ x = FINSEQ_1.concat w (FINSEQ_1.singletonSeq n)))

theorem mem_succ (W w x : TarskiSet.{u}) :
    x ∈ succ W w ↔ x ∈ W ∧ ∃ n, ORDINAL1.isNatural n ∧ x = FINSEQ_1.concat w (FINSEQ_1.singletonSeq n) :=
  Classical.choose_spec (XBOOLE_0.sch_separation W (fun x =>
    ∃ n, ORDINAL1.isNatural n ∧ x = FINSEQ_1.concat w (FINSEQ_1.singletonSeq n))) x

theorem succ_subset (W w : TarskiSet.{u}) : succ W w ⊆ W :=
  fun x hx => ((mem_succ W w x).mp hx).1

/-- TREES_2:9 (Th9) — Every Level of W is an AntiChain_of_Prefixes of W. -/
theorem th9 {W L : TarskiSet.{u}} (hW : TREES_1.isTree W) (hL : isLevel W L) :
    TREES_1.isAntiChainOfPrefixesOf W L := by
  obtain ⟨hLW, n, _, rfl⟩ := hL
  refine ⟨⟨?_, ?_⟩, hLW⟩
  · intro x hx; exact (TREES_1.th19 hW (hLW x hx)).1
  · intro p1 p2 hp1 hp2 hne hcomp
    have h1 := (mem_level W n p1).mp hp1
    have h2 := (mem_level W n p2).mp hp2
    have hseq1 := (TREES_1.th19 hW h1.1).1
    have hseq2 := (TREES_1.th19 hW h2.1).1
    rcases hcomp with hsub | hsub
    · exact hne (eq_of_subset_len_eq hseq1 hseq2 hsub (h1.2.trans h2.2.symm))
    · exact hne (eq_of_subset_len_eq hseq2 hseq1 hsub (h2.2.trans h1.2.symm)).symm

/-- TREES_2:10 (Th10) — succ w is an AntiChain_of_Prefixes of W. -/
theorem th10 {W w : TarskiSet.{u}} (hW : TREES_1.isTree W) (hw : w ∈ W) :
    TREES_1.isAntiChainOfPrefixesOf W (succ W w) := by
  have hwSeq := (TREES_1.th19 hW hw).1
  refine ⟨⟨?_, ?_⟩, succ_subset W w⟩
  · intro x hx; exact (TREES_1.th19 hW (succ_subset W w x hx)).1
  · intro p1 p2 hp1 hp2 hne hcomp
    obtain ⟨_, n1, _, hp1eq⟩ := (mem_succ W w p1).mp hp1
    obtain ⟨_, n2, _, hp2eq⟩ := (mem_succ W w p2).mp hp2
    subst hp1eq; subst hp2eq
    have hseq1 := FINSEQ_1.concat_isFinSequence hwSeq (FINSEQ_1.singletonSeq_isFinSequence n1)
    have hseq2 := FINSEQ_1.concat_isFinSequence hwSeq (FINSEQ_1.singletonSeq_isFinSequence n2)
    have hlen : FINSEQ_1.len (FINSEQ_1.concat w (FINSEQ_1.singletonSeq n1)) =
        FINSEQ_1.len (FINSEQ_1.concat w (FINSEQ_1.singletonSeq n2)) := by
      rw [len_concat_singleton hwSeq, len_concat_singleton hwSeq]
    rcases hcomp with hsub | hsub
    · exact hne (eq_of_subset_len_eq hseq1 hseq2 hsub hlen)
    · exact hne (eq_of_subset_len_eq hseq2 hseq1 hsub hlen.symm).symm

/-- TREES_2:11 (Th11) — An antichain and a chain in W intersect in at most one node. -/
theorem th11 {W A C : TarskiSet.{u}} (hW : TREES_1.isTree W)
    (hA : TREES_1.isAntiChainOfPrefixesOf W A) (hC : isChain W C) :
    ∃ w, w ∈ W ∧ A ∩ C ⊆ TARSKI.singleton w := by
  by_cases hne : A ∩ C = ∅
  · exact ⟨∅, TREES_1.th22 hW, by rw [hne]; exact fun _ h => (not_mem_empty _ h).elim⟩
  · obtain ⟨w, hw⟩ := XBOOLE_0.th7 hne
    have ⟨hwA, hwC⟩ := (XBOOLE_0.def4 _ _ _).mp hw
    refine ⟨w, hC.1 w hwC, fun x hx => ?_⟩
    have ⟨hxA, hxC⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    rw [TARSKI.def1]
    exact Classical.byContradiction fun hxw =>
      hA.1.2 x w hxA hwA hxw (hC.2 x w hxC hwC)

/-- TREES_2:12 (Th12) — w ^ <*n*> ∈ succ w ↔ w ^ <*n*> ∈ W. -/
theorem th12 {W w n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSEQ_1.concat w (FINSEQ_1.singletonSeq n) ∈ succ W w ↔
      FINSEQ_1.concat w (FINSEQ_1.singletonSeq n) ∈ W := by
  rw [mem_succ]
  exact ⟨fun h => h.1, fun h => ⟨h, n, hn, rfl⟩⟩

/-- TREES_2:13 (Th13) — w = ∅ → W-level 1 = succ w. -/
theorem th13 {W w : TarskiSet.{u}} (hW : TREES_1.isTree W) (hw : w = (∅ : TarskiSet.{u})) :
    level W FUNCT_3.one = succ W w := by
  subst hw
  apply eq_of_mem; intro x
  rw [mem_level, mem_succ]
  constructor
  · rintro ⟨hxW, hlen⟩
    have hxSeq := TREES_1.th19 hW hxW
    have h1 : FINSEQ_1.len x = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
      rw [hlen, one_eq_succ_zero]
    obtain ⟨v2, n, hv2, heq, hlen2⟩ := th3 hxSeq.1 zero_isNatural h1
    have hv20 : v2 = ∅ := eq_empty_of_len_zero hv2 hlen2
    subst hv20
    have hn : ORDINAL1.isNatural n := by
      have hmem : n ∈ RELAT_1.rng x := by
        rw [heq, (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence n)).2]
        rw [(RELAT_1.th9 (FINSEQ_1.th37 n)).2]; exact (TARSKI.def1 _ _).mpr rfl
      exact hxSeq.2 _ hmem
    exact ⟨hxW, n, hn, heq⟩
  · rintro ⟨hxW, n, _, rfl⟩
    refine ⟨hxW, ?_⟩
    rw [len_concat_singleton FINSEQ_1.empty_isFinSequence, FINSEQ_1.len_empty, one_eq_succ_zero]

/-- TREES_2:14 (Th14) — W = ⋃ { W-level n | n ∈ NAT }. -/
theorem th14 {W : TarskiSet.{u}} (hW : TREES_1.isTree W) :
    W = TARSKI.union (replaceSet ORDINAL1.omega (fun n => level W n)) := by
  apply eq_of_mem; intro x
  rw [TARSKI.def4]
  constructor
  · intro hxW
    have hlenN := FINSEQ_1.len_isNatural (TREES_1.th19 hW hxW).1
    exact ⟨level W (FINSEQ_1.len x), (mem_level W _ x).mpr ⟨hxW, rfl⟩,
      (mem_replaceSet _ _ _).mpr ⟨FINSEQ_1.len x, hlenN, rfl⟩⟩
  · rintro ⟨L, hxL, hL⟩
    obtain ⟨n, _, rfl⟩ := (mem_replaceSet _ _ _).mp hL
    exact ((mem_level W n x).mp hxL).1

/-- TREES_2:15 (Th15) — For finite Tree W, W = ⋃ { W-level n | n ≤ height W }. -/
theorem th15 {W : TarskiSet.{u}} (hW : TREES_1.isTree W) (hWf : FINSET_1.isFinite W) :
    W = TARSKI.union (replaceSet (ORDINAL1.succ (TREES_1.height W)) (fun n => level W n)) := by
  have hhN : ORDINAL1.isNatural (TREES_1.height W) := (TREES_1.def12_spec hW hWf).1
  apply eq_of_mem; intro x
  rw [TARSKI.def4]
  constructor
  · intro hxW
    have hxSeq := (TREES_1.th19 hW hxW).1
    have hlenN := FINSEQ_1.len_isNatural hxSeq
    have hle : FINSEQ_1.len x ≤ᵉ TREES_1.height W := (TREES_1.def12_spec hW hWf).2.2 x hxW
    have hmem : FINSEQ_1.len x ∈ ORDINAL1.succ (TREES_1.height W) := by
      rw [ORDINAL1.succ_def, XBOOLE_0.def3, TARSKI.def1]
      rcases ORDINAL1.th14 (ORDINAL1.natural_isOrdinal hlenN) (ORDINAL1.natural_isOrdinal hhN) with hlt | heq | hgt
      · exact Or.inl hlt
      · exact Or.inr heq
      · exfalso
        exact ORDINAL1.not_mem_self (TREES_1.height W) (((nat_le_iff_subset hlenN hhN).mp hle) _ hgt)
    exact ⟨level W (FINSEQ_1.len x), (mem_level W _ x).mpr ⟨hxW, rfl⟩,
      (mem_replaceSet _ _ _).mpr ⟨FINSEQ_1.len x, hmem, rfl⟩⟩
  · rintro ⟨L, hxL, hL⟩
    obtain ⟨n, _, rfl⟩ := (mem_replaceSet _ _ _).mp hL
    exact ((mem_level W n x).mp hxL).1

/-- TREES_2:16 (Th16) — Every Level of W equals W-level n for some n ∈ NAT. -/
theorem th16 {W L : TarskiSet.{u}} (hL : isLevel W L) :
    ∃ n, ORDINAL1.isNatural n ∧ L = level W n :=
  hL.2

/-- TREES_2:sch 2 (FraenkelCard) — card { F(w) | w ∈ A ∧ w ∈ X } ⊆ card X. -/
theorem sch_FraenkelCard (A X : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    CARD_1.card (replaceSet (A ∩ X) F) ⊆ CARD_1.card X := by
  have h1 : CARD_1.card (replaceSet (A ∩ X) F) ⊆ CARD_1.card (A ∩ X) :=
    card_replace_le (A ∩ X) F
  have h2 : CARD_1.card (A ∩ X) ⊆ CARD_1.card X :=
    CARD_1.th11 (fun x hx => ((XBOOLE_0.def4 _ _ _).mp hx).2)
  exact fun z hz => h2 z (h1 z hz)

/-- TREES_2:sch 3 (FraenkelFinCard) — For finite X, Y = { F(w) | w ∈ A ∧ w ∈ X }, card Y ≤ card X. -/
theorem sch_FraenkelFinCard {A X Y : TarskiSet.{u}}
    (hXf : FINSET_1.isFinite X) (hYf : FINSET_1.isFinite Y)
    (F : TarskiSet.{u} → TarskiSet.{u})
    (hY : Y = replaceSet (A ∩ X) F) :
    CARD_1.card Y ≤ᵉ CARD_1.card X := by
  rw [hY]
  have hle := sch_FraenkelCard A X F
  exact (nat_le_iff_subset (hY ▸ card_isNatural_of_finite hYf)
    (card_isNatural_of_finite hXf)).mpr hle

/-- TREES_2:17 (Th17) — If W is finite-order, there is n such that every succ w is finite with card ≤ n. -/
theorem th17 {W : TarskiSet.{u}} (hW : TREES_1.isTree W) (hfo : isFiniteOrder W) :
    ∃ n, ORDINAL1.isNatural n ∧ ∀ w, w ∈ W →
      FINSET_1.isFinite (succ W w) ∧ CARD_1.card (succ W w) ≤ᵉ n := by
  obtain ⟨n, hn, hnot⟩ := hfo
  refine ⟨n, hn, fun w hw => ?_⟩
  have hsub : succ W w ⊆ replaceSet n (fun k => FINSEQ_1.concat w (FINSEQ_1.singletonSeq k)) := by
    intro x hx
    obtain ⟨hxW, k, hk, hxeq⟩ := (mem_succ W w x).mp hx
    subst hxeq
    have hkn : k ∈ n := by
      rcases ORDINAL1.th14 (ORDINAL1.natural_isOrdinal hk) (ORDINAL1.natural_isOrdinal hn) with hlt | heq | hgt
      · exact hlt
      · exfalso; exact hnot w hw (heq ▸ hxW)
      · exfalso
        have hle : n ≤ᵉ k := (nat_le_iff_subset hn hk).mpr ((ORDINAL1.natural_isOrdinal hk).1 _ hgt)
        exact hnot w hw (hW.1.2.2 w k n (TREES_1.th19 hW hw) hk hn hxW hle)
    exact (mem_replaceSet _ _ _).mpr ⟨k, hkn, rfl⟩
  have hnFin : FINSET_1.isFinite n := nat_isFinite hn
  have hrepFin : FINSET_1.isFinite (replaceSet n (fun k => FINSEQ_1.concat w (FINSEQ_1.singletonSeq k))) :=
    replace_isFinite hnFin _
  have hsuccFin : FINSET_1.isFinite (succ W w) := FINSET_1.subset_isFinite hsub hrepFin
  have hcard1 : CARD_1.card (succ W w) ⊆ CARD_1.card n := by
    have ha := CARD_1.th11 hsub
    have hb := card_replace_le n (fun k => FINSEQ_1.concat w (FINSEQ_1.singletonSeq k))
    exact fun z hz => hb z (ha z hz)
  have hcn : CARD_1.card n = n := (FINSEQ_1.th55 hn).symm.trans (FINSEQ_1.th57 hn)
  rw [hcn] at hcard1
  exact ⟨hsuccFin, (nat_le_iff_subset (card_isNatural_of_finite hsuccFin) hn).mpr hcard1⟩

/-- TREES_2:18 (Th18) — If W is finite-order, succ w is finite for every w ∈ W. -/
theorem th18 {W w : TarskiSet.{u}} (hW : TREES_1.isTree W) (hfo : isFiniteOrder W) (hw : w ∈ W) :
    FINSET_1.isFinite (succ W w) := by
  obtain ⟨_, _, h⟩ := th17 hW hfo
  exact (h w hw).1

/-! ## Chains and Branches: Theorems 19–28 and Definition 7 -/

/-- TREES_2:19 (Th19) — ∅ is a Chain of W. -/
theorem th19 (W : TarskiSet.{u}) : isChain W (∅ : TarskiSet.{u}) :=
  ⟨fun _ h => (not_mem_empty _ h).elim, fun _ _ hp => absurd hp (not_mem_empty _)⟩

/-- TREES_2:20 (Th20) — {∅} is a Chain of W. -/
theorem th20 {W : TarskiSet.{u}} (hW : TREES_1.isTree W) :
    isChain W (TARSKI.singleton (∅ : TarskiSet.{u})) := by
  refine ⟨fun x hx => ((TARSKI.def1 _ _).mp hx) ▸ TREES_1.th22 hW, fun p q hp hq => ?_⟩
  rw [(TARSKI.def1 _ _).mp hp, (TARSKI.def1 _ _).mp hq]
  exact XBOOLE_0.are_ccomparable_refl _

/-- TREES_2:def 7 — Branch-like Chain of W. -/
def isBranchLike (W B : TarskiSet.{u}) : Prop :=
  (∀ p, p ∈ B → TREES_1.ProperPrefixes p ⊆ B) ∧
  ¬ ∃ p, p ∈ W ∧ ∀ q, q ∈ B → XBOOLE_0.ssubset q p

/-- TREES_2:mode Branch — Branch of W = Branch-like Chain of W. -/
def isBranch (W B : TarskiSet.{u}) : Prop :=
  isChain W B ∧ isBranchLike W B

/-- TREES_2:21 (Th21) — In a chain C, v1 ∈ ProperPrefixes v2 or v2 ⊆ v1. -/
theorem th21 {W C v1 v2 : TarskiSet.{u}} (hW : TREES_1.isTree W) (hC : isChain W C)
    (h1 : v1 ∈ C) (h2 : v2 ∈ C) :
    v1 ∈ TREES_1.ProperPrefixes v2 ∨ v2 ⊆ v1 := by
  rcases hC.2 v1 v2 h1 h2 with h12 | h21
  · by_cases heq : v1 = v2
    · exact Or.inr (heq ▸ fun _ h => h)
    · exact Or.inl ((TREES_1.th12 (TREES_1.th19 hW (hC.1 v1 h1)).1).mpr ⟨h12, heq⟩)
  · exact Or.inr h21

/-- TREES_2:22 (Th22) — In a chain C, if v1, v2 ∈ C and v ⊆ v2, then v1 ∈ ProperPrefixes v or v ⊆ v1. -/
theorem th22 {W C v v1 v2 : TarskiSet.{u}} (hW : TREES_1.isTree W) (hC : isChain W C)
    (hv : FINSEQ_1.isFinSequence v) (h1 : v1 ∈ C) (h2 : v2 ∈ C) (hvv2 : v ⊆ v2) :
    v1 ∈ TREES_1.ProperPrefixes v ∨ v ⊆ v1 := by
  have hv1Seq := (TREES_1.th19 hW (hC.1 v1 h1)).1
  have hv2Seq := (TREES_1.th19 hW (hC.1 v2 h2)).1
  rcases hC.2 v1 v2 h1 h2 with h12 | h21
  · rcases th1 hv1Seq hv hv2Seq h12 hvv2 with h1v | hv1
    · by_cases heq : v1 = v
      · exact Or.inr (heq ▸ fun _ h => h)
      · exact Or.inl ((TREES_1.th12 hv1Seq).mpr ⟨h1v, heq⟩)
    · exact Or.inr hv1
  · exact Or.inr (fun x hx => h21 x (hvv2 x hx))

/-- TREES_2:23 (Th23) — Every finite chain C with card C > n contains p with len p ≥ n. -/
theorem th23 {W C n : TarskiSet.{u}} (hW : TREES_1.isTree W) (hC : isChain W C)
    (hCf : FINSET_1.isFinite C) (hn : ORDINAL1.isNatural n)
    (hgt : n <ᵉ CARD_1.card C) :
    ∃ p, p ∈ C ∧ n ≤ᵉ FINSEQ_1.len p := by
  apply Classical.byContradiction
  intro hno
  have hsub : replaceSet C FINSEQ_1.len ⊆ n := by
    intro k hk
    obtain ⟨p, hpC, rfl⟩ := (mem_replaceSet _ _ _).mp hk
    have hpN := FINSEQ_1.len_isNatural (TREES_1.th19 hW (hC.1 p hpC)).1
    rcases ORDINAL1.th14 (ORDINAL1.natural_isOrdinal hpN) (ORDINAL1.natural_isOrdinal hn) with hlt | heq | hgt'
    · exact hlt
    · exfalso; exact hno ⟨p, hpC, by rw [heq]; exact nat_le_refl hn⟩
    · exfalso; exact hno ⟨p, hpC, (nat_le_iff_subset hn hpN).mpr ((ORDINAL1.natural_isOrdinal hpN).1 _ hgt')⟩
  have hCardEq : CARD_1.card C = CARD_1.card (replaceSet C FINSEQ_1.len) := by
    apply (CARD_1.th5 C _).mp
    obtain ⟨f, hfun, hdom, happ⟩ := FUNCT_1.sch_Lambda C FINSEQ_1.len
    refine ⟨f, fun x hx => ?_, fun y hy => ?_, fun x y z u hxy hzu => ?_⟩
    · have hxd : x ∈ RELAT_1.dom f := hdom.symm ▸ hx
      exact ⟨FUNCT_1.apply f x,
        (mem_replaceSet _ _ _).mpr ⟨x, hx, happ x hx⟩,
        (FUNCT_1.def2 (f := f) (x := x)).1 hxd⟩
    · obtain ⟨x, hx, rfl⟩ := (mem_replaceSet _ _ _).mp hy
      have hxd : x ∈ RELAT_1.dom f := hdom.symm ▸ hx
      exact ⟨x, hx, (happ x hx) ▸ (FUNCT_1.def2 (f := f) (x := x)).1 hxd⟩
    · have ⟨hx, hy⟩ := (FUNCT_1.th1 hfun.2).mp hxy
      have ⟨hz, hu⟩ := (FUNCT_1.th1 hfun.2).mp hzu
      have hxC : x ∈ C := hdom ▸ hx
      have hzC : z ∈ C := hdom ▸ hz
      refine ⟨fun hxz => hy.trans ((congrArg (FUNCT_1.apply f) hxz).trans hu.symm), fun hyu => ?_⟩
      have hlen : FINSEQ_1.len x = FINSEQ_1.len z := by
        rw [← happ x hxC, ← happ z hzC, ← hy, hyu, hu]
      have h1 := (TREES_1.th19 hW (hC.1 x hxC)).1
      have h2 := (TREES_1.th19 hW (hC.1 z hzC)).1
      rcases hC.2 x z hxC hzC with h12 | h21
      · exact eq_of_subset_len_eq h1 h2 h12 hlen
      · exact (eq_of_subset_len_eq h2 h1 h21 hlen.symm).symm
  have hle : CARD_1.card C ⊆ n := by
    rw [hCardEq]
    have h1 := CARD_1.th11 hsub
    have hcn : CARD_1.card n = n := (FINSEQ_1.th55 hn).symm.trans (FINSEQ_1.th57 hn)
    rwa [hcn] at h1
  have hlt_mem : n ∈ CARD_1.card C := (nat_lt_iff_mem hn (card_isNatural_of_finite hCf)).mp hgt
  exact ORDINAL1.not_mem_self n (hle _ hlt_mem)

/-- TREES_2:24 (Th24) — The downward prefix closure of a chain C in W is a Chain of W. -/
theorem th24 {W C : TarskiSet.{u}} (hW : TREES_1.isTree W) (hC : isChain W C) :
    isChain W (Classical.choose (XBOOLE_0.sch_separation W (fun w => ∃ p, p ∈ C ∧ w ⊆ p))) := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation W (fun w => ∃ p, p ∈ C ∧ w ⊆ p))
  refine ⟨fun x hx => ((hspec x).mp hx).1, fun q1 q2 hq1 hq2 => ?_⟩
  have ⟨hq1W, p1, hp1C, hq1p1⟩ := (hspec q1).mp hq1
  have ⟨hq2W, p2, hp2C, hq2p2⟩ := (hspec q2).mp hq2
  have hseq1 := (TREES_1.th19 hW hq1W).1
  have hseq2 := (TREES_1.th19 hW hq2W).1
  have hp1Seq := (TREES_1.th19 hW (hC.1 p1 hp1C)).1
  have hp2Seq := (TREES_1.th19 hW (hC.1 p2 hp2C)).1
  rcases hC.2 p1 p2 hp1C hp2C with h12 | h21
  · exact th1 hseq1 hseq2 hp2Seq (fun z hz => h12 z (hq1p1 z hz)) hq2p2
  · exact th1 hseq1 hseq2 hp1Seq hq1p1 (fun z hz => h21 z (hq2p2 z hz))

/-- TREES_2:25 (Th25) — Branches are prefix-closed. -/
theorem th25 {W B p q : TarskiSet.{u}} (_hW : TREES_1.isTree W) (hB : isBranch W B)
    (hp : FINSEQ_1.isFinSequence p) (hpq : p ⊆ q) (hqB : q ∈ B) :
    p ∈ B := by
  by_cases heq : p = q
  · exact heq ▸ hqB
  · exact hB.2.1 q hqB p ((TREES_1.th12 hp).mpr ⟨hpq, heq⟩)

/-- TREES_2:26 (Th26) — ∅ ∈ B for every Branch B of W. -/
theorem th26 {W B : TarskiSet.{u}} (hW : TREES_1.isTree W) (hB : isBranch W B) :
    (∅ : TarskiSet.{u}) ∈ B := by
  by_cases hBe : B = ∅
  · exfalso
    apply hB.2.2
    refine ⟨∅, TREES_1.th22 hW, fun q hq => ?_⟩
    rw [hBe] at hq
    exact absurd hq (not_mem_empty _)
  · obtain ⟨q, hq⟩ := XBOOLE_0.th7 hBe
    exact th25 hW hB FINSEQ_1.empty_isFinSequence (fun _ h => (not_mem_empty _ h).elim) hq

/-- TREES_2:27 (Th27) — In a chain C, len p ≤ len q implies p ⊆ q. -/
theorem th27 {W C p q : TarskiSet.{u}} (hW : TREES_1.isTree W) (hC : isChain W C)
    (hp : p ∈ C) (hq : q ∈ C) (hle : FINSEQ_1.len p ≤ᵉ FINSEQ_1.len q) :
    p ⊆ q := by
  have hpSeq := (TREES_1.th19 hW (hC.1 p hp)).1
  have hqSeq := (TREES_1.th19 hW (hC.1 q hq)).1
  rcases hC.2 p q hp hq with hpq | hqp
  · exact hpq
  · have hlen1 := (nat_le_iff_subset (FINSEQ_1.len_isNatural hpSeq) (FINSEQ_1.len_isNatural hqSeq)).mp hle
    have hlen2 := len_le_of_subset hqSeq hpSeq hqp
    have heq := eq_of_subset_len_eq hqSeq hpSeq hqp (eq_of_sub hlen2 hlen1)
    exact heq ▸ fun _ h => h

/-- TREES_2:28 (Th28) — Every Chain C of W extends to a Branch B of W (via Zorn's Lemma). -/
theorem th28 {W C : TarskiSet.{u}} (hW : TREES_1.isTree W) (hC : isChain W C) :
    ∃ B, isBranch W B ∧ C ⊆ B := by
  obtain ⟨X, hX⟩ := XBOOLE_0.sch_separation (ZFMISC_1.bool W) (fun D => isChain W D ∧ C ⊆ D)
  have hCX : C ∈ X := (hX C).mpr ⟨(ZFMISC_1.def1 W C).mpr hC.1, hC, fun _ h => h⟩
  have hXne : X ≠ ∅ := fun h0 => not_mem_empty C (h0 ▸ hCX)
  obtain ⟨B, hBX, hBmax⟩ := ORDERS_1.th65 hXne (fun Z hZX hZlin => by
    by_cases hZe : Z = ∅
    · exact ⟨C, hCX, fun X1 hX1 => absurd (hZe ▸ hX1) (not_mem_empty _)⟩
    · refine ⟨TARSKI.union Z, (hX _).mpr ⟨?_, ⟨?_, ?_⟩, ?_⟩,
        fun X1 hX1 x hx => (TARSKI.def4 Z x).mpr ⟨X1, hx, hX1⟩⟩
      · apply (ZFMISC_1.def1 W _).mpr
        intro x hx
        obtain ⟨D, hxD, hDZ⟩ := (TARSKI.def4 Z x).mp hx
        exact ((hX D).mp (hZX D hDZ)).2.1.1 x hxD
      · intro x hx
        obtain ⟨D, hxD, hDZ⟩ := (TARSKI.def4 Z x).mp hx
        exact ((hX D).mp (hZX D hDZ)).2.1.1 x hxD
      · intro p q hp hq
        obtain ⟨D1, hpD1, hD1Z⟩ := (TARSKI.def4 Z p).mp hp
        obtain ⟨D2, hqD2, hD2Z⟩ := (TARSKI.def4 Z q).mp hq
        rcases hZlin D1 D2 hD1Z hD2Z with h12 | h21
        · exact ((hX D2).mp (hZX D2 hD2Z)).2.1.2 p q (h12 p hpD1) hqD2
        · exact ((hX D1).mp (hZX D1 hD1Z)).2.1.2 p q hpD1 (h21 q hqD2)
      · obtain ⟨D, hDZ⟩ := XBOOLE_0.th7 hZe
        exact fun x hx => (TARSKI.def4 Z x).mpr ⟨D, ((hX D).mp (hZX D hDZ)).2.2 x hx, hDZ⟩)
  have ⟨_, hBchain, hCB⟩ := (hX B).mp hBX
  refine ⟨B, ⟨hBchain, ?_, ?_⟩, hCB⟩
  · intro p hpB q hqPP
    let B' := Classical.choose (XBOOLE_0.sch_separation W (fun w => ∃ r, r ∈ B ∧ w ⊆ r))
    have hB'spec := Classical.choose_spec (XBOOLE_0.sch_separation W (fun w => ∃ r, r ∈ B ∧ w ⊆ r))
    have hB'chain : isChain W B' := th24 hW hBchain
    have hBB' : B ⊆ B' := fun x hx => (hB'spec x).mpr ⟨hBchain.1 x hx, x, hx, fun _ h => h⟩
    have hB'X : B' ∈ X := (hX B').mpr ⟨(ZFMISC_1.def1 W B').mpr hB'chain.1, hB'chain,
      fun x hx => hBB' x (hCB x hx)⟩
    have hEq : B' = B := Classical.byContradiction fun hne => hBmax B' hB'X hne hBB'
    rw [← hEq]
    have hqSeq := TREES_1.th11 hqPP
    have hqss := (TREES_1.th12 hqSeq).mp hqPP
    exact (hB'spec q).mpr ⟨TREES_1.th20 hW hqSeq (hBchain.1 p hpB) hqss.1, p, hpB, hqss.1⟩
  · rintro ⟨p, hpW, hstrict⟩
    let B' := B ∪ TARSKI.singleton p
    have hpNotB : p ∉ B := fun hpB => (hstrict p hpB).2 rfl
    have hB'chain : isChain W B' := by
      refine ⟨fun x hx => ?_, fun q1 q2 hq1 hq2 => ?_⟩
      · rcases (XBOOLE_0.def3 _ _ _).mp hx with hxB | hxp
        · exact hBchain.1 x hxB
        · exact ((TARSKI.def1 _ _).mp hxp) ▸ hpW
      · rcases (XBOOLE_0.def3 _ _ _).mp hq1 with h1 | h1 <;>
        rcases (XBOOLE_0.def3 _ _ _).mp hq2 with h2 | h2
        · exact hBchain.2 q1 q2 h1 h2
        · rw [(TARSKI.def1 _ _).mp h2]; exact Or.inl (hstrict q1 h1).1
        · rw [(TARSKI.def1 _ _).mp h1]; exact Or.inr (hstrict q2 h2).1
        · rw [(TARSKI.def1 _ _).mp h1, (TARSKI.def1 _ _).mp h2]; exact XBOOLE_0.are_ccomparable_refl _
    have hBB' : B ⊆ B' := fun x hx => (XBOOLE_0.def3 _ _ _).mpr (Or.inl hx)
    have hB'X : B' ∈ X := (hX B').mpr ⟨(ZFMISC_1.def1 W B').mpr hB'chain.1, hB'chain,
      fun x hx => hBB' x (hCB x hx)⟩
    have hne : B' ≠ B := fun heq =>
      hpNotB (heq ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))
    exact hBmax B' hB'X hne hBB'


/-! ## Schemes 4–5 and König's Lemma (Theorems 29–30) -/

/-- TREES_2:sch 4 (FuncExOfMinNat) — Existence of a function assigning to each x ∈ X the least n with P[x, n]. -/
theorem sch_FuncExOfMinNat (X : TarskiSet.{u}) (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hEx : ∀ x, x ∈ X → ∃ n, ORDINAL1.isNatural n ∧ P x n) :
    ∃ f, FUNCT_1.isFunction f ∧ RELAT_1.dom f = X ∧
      ∀ x, x ∈ X → ∃ n, ORDINAL1.isNatural n ∧ FUNCT_1.apply f x = n ∧ P x n ∧
        ∀ m, ORDINAL1.isNatural m → P x m → n ≤ᵉ m := by
  classical
  have hMin : ∀ x, x ∈ X → ∃ n, ORDINAL1.isNatural n ∧ P x n ∧
      ∀ m, ORDINAL1.isNatural m → P x m → n ≤ᵉ m := fun x hx =>
    NAT_1.sch_Min (fun n => P x n) (hEx x hx)
  let F : TarskiSet.{u} → TarskiSet.{u} := fun x =>
    if hx : x ∈ X then Classical.choose (hMin x hx) else ∅
  obtain ⟨f, hfun, hdom, happ⟩ := FUNCT_1.sch_Lambda X F
  refine ⟨f, hfun, hdom, fun x hx => ?_⟩
  have hspec := Classical.choose_spec (hMin x hx)
  refine ⟨Classical.choose (hMin x hx), hspec.1, ?_, hspec.2.1, hspec.2.2⟩
  rw [happ x hx]
  exact dite_eq_left hx

/-- TREES_2:sch 5 (InfiniteChain) — Existence of an infinite sequence in X satisfying P and Q. -/
theorem sch_InfiniteChain {X a : TarskiSet.{u}}
    (Q : TarskiSet.{u} → Prop) (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (ha : a ∈ X ∧ Q a)
    (hstep : ∀ x, x ∈ X → Q x → ∃ y, y ∈ X ∧ P x y ∧ Q y) :
    ∃ f, FUNCT_1.isFunction f ∧ RELAT_1.dom f = NUMBERS.NAT ∧ RELAT_1.rng f ⊆ X ∧
      FUNCT_1.apply f (∅ : TarskiSet.{u}) = a ∧
      ∀ k, ORDINAL1.isNatural k →
        P (FUNCT_1.apply f k) (FUNCT_1.apply f (k +ᶜ FUNCT_3.one)) ∧ Q (FUNCT_1.apply f k) := by
  classical
  let R : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop := fun _ x y =>
    (x ∈ X ∧ Q x) → (y ∈ X ∧ P x y ∧ Q y)
  have hR : ∀ n, ORDINAL1.isNatural n → ∀ x, ∃ y, R n x y := by
    intro _ _ x
    by_cases hxq : x ∈ X ∧ Q x
    · obtain ⟨y, hyX, hP, hQy⟩ := hstep x hxq.1 hxq.2
      exact ⟨y, fun _ => ⟨hyX, hP, hQy⟩⟩
    · exact ⟨∅, fun h => absurd h hxq⟩
  obtain ⟨f, hfun, hdom, hf0, hfstep⟩ := RECDEF_1.sch_RecEx a R hR
  have hXQ : ∀ k, ORDINAL1.isNatural k → FUNCT_1.apply f k ∈ X ∧ Q (FUNCT_1.apply f k) :=
    NAT_1.sch_Ind (fun k => FUNCT_1.apply f k ∈ X ∧ Q (FUNCT_1.apply f k))
      (hf0.symm ▸ ha)
      (fun k hk ih => by
        have h := hfstep k hk ih
        exact ⟨h.1, h.2.2⟩)
  refine ⟨f, hfun, hdom, ?_, hf0, fun k hk => ⟨(hfstep k hk (hXQ k hk)).2.1, (hXQ k hk).2⟩⟩
  intro y hy
  obtain ⟨k, hkd, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hy
  rw [hdom] at hkd
  exact (hXQ k hkd).1

/-- Local helper: maximum of a natural-valued function on a finite set. -/
private theorem finite_max_nat {F : TarskiSet.{u}} (hF : FINSET_1.isFinite F)
    (g : TarskiSet.{u} → TarskiSet.{u}) (hg : ∀ x, x ∈ F → ORDINAL1.isNatural (g x)) :
    ∃ M, ORDINAL1.isNatural M ∧ ∀ x, x ∈ F → g x ≤ᵉ M := by
  have hInd : ∀ n, ORDINAL1.isNatural n →
      ∀ A, FINSET_1.isFinite A → CARD_1.card A = n →
      (∀ x, x ∈ A → ORDINAL1.isNatural (g x)) →
      ∃ M, ORDINAL1.isNatural M ∧ ∀ x, x ∈ A → g x ≤ᵉ M := by
    refine NAT_1.sch_Ind _ ?_ ?_
    · intro A _ hcard _
      refine ⟨∅, zero_isNatural, fun x hx => ?_⟩
      exfalso
      have hne : A ≠ ∅ := fun h0 => not_mem_empty x (h0 ▸ hx)
      have h1 := CARD_1.th11 (show TARSKI.singleton x ⊆ A from fun z hz => ((TARSKI.def1 _ _).mp hz) ▸ hx)
      rw [hcard, CARD_1.th30] at h1
      exact not_mem_empty ∅ (h1 ∅ (by show (∅ : TarskiSet.{u}) ∈ ORDINAL1.succ ∅; rw [ORDINAL1.succ_def, XBOOLE_0.def3, TARSKI.def1]; exact Or.inr rfl))
    · intro k hk ih A hAf hcard hAg
      have hAne : A ≠ ∅ := by
        intro h0; rw [h0, CARD_1.th27] at hcard
        have hmem : k ∈ ORDINAL1.succ k := by
          rw [ORDINAL1.succ_def, XBOOLE_0.def3, TARSKI.def1]; exact Or.inr rfl
        rw [← nat_add_one_eq_succ hk, ← hcard] at hmem
        exact not_mem_empty k hmem
      obtain ⟨a, haA⟩ := XBOOLE_0.th7 hAne
      let A' := A \ TARSKI.singleton a
      have hA'f : FINSET_1.isFinite A' := FINSET_1.diff_isFinite hAf
      have hA'card : CARD_1.card A' = k := by
        have hunion : A = A' ∪ TARSKI.singleton a := by
          apply eq_of_mem; intro z
          rw [XBOOLE_0.def3, XBOOLE_0.def5, TARSKI.def1]
          constructor
          · intro hz
            by_cases hza : z = a
            · exact Or.inr hza
            · exact Or.inl ⟨hz, hza⟩
          · rintro (⟨hz, _⟩ | rfl)
            · exact hz
            · exact haA
        have hnot : a ∉ A' := fun h => ((XBOOLE_0.def5 _ _ _).mp h).2 ((TARSKI.def1 _ _).mpr rfl)
        have hc := CARD_2.th41 hA'f hnot
        rw [← hunion, hcard] at hc
        have hA'N := card_isNatural_of_finite hA'f
        rw [nat_add_one_eq_succ hk, nat_add_one_eq_succ hA'N] at hc
        exact (ORDINAL1.th7 hc).symm
      obtain ⟨M', hM'N, hM'⟩ := ih A' hA'f hA'card (fun x hx => hAg x ((XBOOLE_0.def5 _ _ _).mp hx).1)
      have haN := hAg a haA
      rcases XXREAL_0.le_connected (nat_isExtReal haN) (nat_isExtReal hM'N) with hle | hle
      · refine ⟨M', hM'N, fun x hx => ?_⟩
        by_cases hxa : x = a
        · exact hxa ▸ hle
        · exact hM' x ((XBOOLE_0.def5 _ _ _).mpr ⟨hx, fun h => hxa ((TARSKI.def1 _ _).mp h)⟩)
      · refine ⟨g a, haN, fun x hx => ?_⟩
        by_cases hxa : x = a
        · rw [hxa]; exact nat_le_refl haN
        · exact nat_le_trans (hAg x hx) hM'N haN
            (hM' x ((XBOOLE_0.def5 _ _ _).mpr ⟨hx, fun h => hxa ((TARSKI.def1 _ _).mp h)⟩)) hle
  exact hInd (CARD_1.card F) (card_isNatural_of_finite hF) F hF rfl hg

/-- TREES_2:29 (Th29) — König's Lemma: a finitely-branching tree with arbitrarily long finite chains has an infinite chain. -/
theorem th29 {T : TarskiSet.{u}} (hT : TREES_1.isTree T)
    (hlong : ∀ n, ORDINAL1.isNatural n → ∃ C, isChain T C ∧ FINSET_1.isFinite C ∧ CARD_1.card C = n)
    (hfb : ∀ t, t ∈ T → FINSET_1.isFinite (succ T t)) :
    ∃ B, isChain T B ∧ ¬ FINSET_1.isFinite B := by
  classical
  -- Q t means the subtree T|t has finite chains of every cardinality
  let Q : TarskiSet.{u} → Prop := fun t =>
    ∀ n, ORDINAL1.isNatural n →
      ∃ C, isChain (TREES_1.subtree T t) C ∧ FINSET_1.isFinite C ∧ CARD_1.card C = n
  have hQ0 : (∅ : TarskiSet.{u}) ∈ T ∧ Q ∅ := by
    refine ⟨TREES_1.th22 hT, fun n hn => ?_⟩
    rw [TREES_1.th31 hT]
    exact hlong n hn
  -- Key König step: if t ∈ T and Q t, then some child s ∈ succ T t satisfies Q s
  have hStep : ∀ t, t ∈ T → Q t → ∃ s, s ∈ T ∧ s ∈ succ T t ∧ Q s := by
    intro t ht hQt
    apply Classical.byContradiction
    intro hno
    -- For each s ∈ succ T t, ¬ Q s, so there is m_s ∈ NAT such that no finite chain in T|s has card m_s
    have hfail : ∀ s, s ∈ succ T t → ∃ m, ORDINAL1.isNatural m ∧
        ∀ C, isChain (TREES_1.subtree T s) C → FINSET_1.isFinite C → CARD_1.card C ≠ m := by
      intro s hs
      have hns : ¬ Q s := fun hQs => hno ⟨s, succ_subset T t s hs, hs, hQs⟩
      apply Classical.byContradiction
      intro hall
      apply hns; intro m hm
      apply Classical.byContradiction
      intro hnoC
      exact hall ⟨m, hm, fun C hC hCf hcm => hnoC ⟨C, hC, hCf, hcm⟩⟩
    -- Notice: if a tree has a finite chain C with card C ≥ m, it has a subset chain of card m!
    -- Even simpler: every finite chain C in T|s has card C < m_s (otherwise we can shrink C by removing elements!)
    have hshrink : ∀ S C m, isChain S C → FINSET_1.isFinite C → ORDINAL1.isNatural m →
        m ≤ᵉ CARD_1.card C → ∃ C', isChain S C' ∧ FINSET_1.isFinite C' ∧ CARD_1.card C' = m := by
      intro S
      have hInd : ∀ d, ORDINAL1.isNatural d →
          ∀ C m, isChain S C → FINSET_1.isFinite C → ORDINAL1.isNatural m →
          CARD_1.card C = m +ᶜ d → ∃ C', isChain S C' ∧ FINSET_1.isFinite C' ∧ CARD_1.card C' = m := by
        refine NAT_1.sch_Ind _ ?_ ?_
        · intro C m hC hCf hm hcm
          have hz : m +ᶜ (∅ : TarskiSet.{u}) = m := by
            have h1 := FINSEQ_1.th22 (FINSEQ_2.constSeq_isFinSequence hm (∅ : TarskiSet.{u})) FINSEQ_1.empty_isFinSequence
            rw [(FINSEQ_1.th34 (FINSEQ_2.constSeq_isFinSequence hm (∅ : TarskiSet.{u}))).1,
                FINSEQ_2.constSeq_len hm, FINSEQ_1.len_empty] at h1
            exact h1.symm
          rw [hz] at hcm
          exact ⟨C, hC, hCf, hcm⟩
        · intro d hd ih C m hC hCf hm hcm
          have hCne : C ≠ ∅ := by
            intro h0; rw [h0, CARD_1.th27] at hcm
            have hmdN : ORDINAL1.isNatural (m +ᶜ d) := NAT_1.add_isNatural hm hd
            have h1 : m +ᶜ (d +ᶜ FUNCT_3.one) = (m +ᶜ d) +ᶜ FUNCT_3.one :=
              XCMPLX_1.th1 (nat_isComplex hm) (nat_isComplex hd) (nat_isComplex one_isNatural)
            rw [h1, nat_add_one_eq_succ hmdN] at hcm
            have hmem : m +ᶜ d ∈ ORDINAL1.succ (m +ᶜ d) := by
              rw [ORDINAL1.succ_def, XBOOLE_0.def3, TARSKI.def1]; exact Or.inr rfl
            rw [← hcm] at hmem
            exact not_mem_empty _ hmem
          obtain ⟨a, haC⟩ := XBOOLE_0.th7 hCne
          let C1 := C \ TARSKI.singleton a
          have hC1chain : isChain S C1 :=
            ⟨fun x hx => hC.1 x ((XBOOLE_0.def5 _ _ _).mp hx).1,
             fun p q hp hq => hC.2 p q ((XBOOLE_0.def5 _ _ _).mp hp).1 ((XBOOLE_0.def5 _ _ _).mp hq).1⟩
          have hC1f : FINSET_1.isFinite C1 := FINSET_1.diff_isFinite hCf
          have hC1card : CARD_1.card C1 = m +ᶜ d := by
            have hunion : C = C1 ∪ TARSKI.singleton a := by
              apply eq_of_mem; intro z
              rw [XBOOLE_0.def3, XBOOLE_0.def5, TARSKI.def1]
              exact ⟨fun hz => if hza : z = a then Or.inr hza else Or.inl ⟨hz, hza⟩,
                fun h => h.elim (fun h1 => h1.1) (fun h2 => h2 ▸ haC)⟩
            have hnot : a ∉ C1 := fun h => ((XBOOLE_0.def5 _ _ _).mp h).2 ((TARSKI.def1 _ _).mpr rfl)
            have hc := CARD_2.th41 hC1f hnot
            rw [← hunion, hcm] at hc
            have hmdN : ORDINAL1.isNatural (m +ᶜ d) := NAT_1.add_isNatural hm hd
            have h1 : m +ᶜ (d +ᶜ FUNCT_3.one) = (m +ᶜ d) +ᶜ FUNCT_3.one :=
              XCMPLX_1.th1 (nat_isComplex hm) (nat_isComplex hd) (nat_isComplex one_isNatural)
            rw [h1, nat_add_one_eq_succ hmdN, nat_add_one_eq_succ (card_isNatural_of_finite hC1f)] at hc
            exact (ORDINAL1.th7 hc).symm
          exact ih C1 m hC1chain hC1f hm hC1card
      intro C m hC hCf hm hle
      obtain ⟨d, hd, hsum⟩ := NAT_1.th10 hm (card_isNatural_of_finite hCf) hle
      exact hInd d hd C m hC hCf hm hsum
    let g : TarskiSet.{u} → TarskiSet.{u} := fun s =>
      if hs : s ∈ succ T t then Classical.choose (hfail s hs) else ∅
    have hgN : ∀ s, s ∈ succ T t → ORDINAL1.isNatural (g s) := fun s hs => by
      simp only [g, dite_eq_left hs]; exact (Classical.choose_spec (hfail s hs)).1
    obtain ⟨M, hMN, hMmax⟩ := finite_max_nat (hfb t ht) g hgN
    -- Now take a finite chain C in T|t of cardinality M + 2 = succ (succ M)
    let big := ORDINAL1.succ (ORDINAL1.succ M)
    have hbigN : ORDINAL1.isNatural big := ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural hMN)
    obtain ⟨C, hCchain, hCf, hCcard⟩ := hQt big hbigN
    let C' := C \ TARSKI.singleton (∅ : TarskiSet.{u})
    have hC'f : FINSET_1.isFinite C' := FINSET_1.diff_isFinite hCf
    have hC'ge : ORDINAL1.succ M ≤ᵉ CARD_1.card C' := by
      by_cases h0 : (∅ : TarskiSet.{u}) ∈ C
      · have hunion : C = C' ∪ TARSKI.singleton (∅ : TarskiSet.{u}) := by
          apply eq_of_mem; intro z
          rw [XBOOLE_0.def3, XBOOLE_0.def5, TARSKI.def1]
          exact ⟨fun hz => if hz0 : z = ∅ then Or.inr hz0 else Or.inl ⟨hz, hz0⟩,
            fun h => h.elim (fun h1 => h1.1) (fun h2 => h2 ▸ h0)⟩
        have hnot : (∅ : TarskiSet.{u}) ∉ C' := fun h => ((XBOOLE_0.def5 _ _ _).mp h).2 ((TARSKI.def1 _ _).mpr rfl)
        have hc := CARD_2.th41 hC'f hnot
        rw [← hunion, hCcard, nat_add_one_eq_succ (card_isNatural_of_finite hC'f)] at hc
        have heq : CARD_1.card C' = ORDINAL1.succ M := (ORDINAL1.th7 hc).symm
        rw [heq]; exact nat_le_refl (ORDINAL1.succ_isNatural hMN)
      · have hC'eq : C' = C := by
          apply eq_of_mem; intro z
          rw [XBOOLE_0.def5, TARSKI.def1]
          exact ⟨fun h => h.1, fun hz => ⟨hz, fun hz0 => h0 (hz0 ▸ hz)⟩⟩
        rw [hC'eq, hCcard]
        exact (nat_lt_succ (ORDINAL1.succ_isNatural hMN)).1
    -- C' is nonempty since succ M ≤ card C'
    have hC'ne : C' ≠ ∅ := by
      intro h0; rw [h0, CARD_1.th27] at hC'ge
      have h0eq : ORDINAL1.succ M = ∅ := nat_le_antisymm (ORDINAL1.succ_isNatural hMN) zero_isNatural hC'ge (NAT_1.th2 (ORDINAL1.succ_isNatural hMN))
      have hmem : M ∈ ORDINAL1.succ M := by
        rw [ORDINAL1.succ_def, XBOOLE_0.def3, TARSKI.def1]; exact Or.inr rfl
      rw [h0eq] at hmem; exact not_mem_empty M hmem
    obtain ⟨p0, hp0C'⟩ := XBOOLE_0.th7 hC'ne
    have hp0C : p0 ∈ C := ((XBOOLE_0.def5 _ _ _).mp hp0C').1
    have hp0ne : p0 ≠ ∅ := fun h => ((XBOOLE_0.def5 _ _ _).mp hp0C').2 ((TARSKI.def1 _ _).mpr h)
    have hTt := TREES_1.subtree_isTree hT ht
    have hp0Seq := TREES_1.th19 hTt (hCchain.1 p0 hp0C)
    -- Every nonempty p ∈ C' starts with the SAME first coordinate k = p0(1)!
    have h1dom0 : FUNCT_3.one ∈ RELAT_1.dom p0 := by
      rw [← FINSEQ_1.def3 hp0Seq.1]
      have hlen0ne : FINSEQ_1.len p0 ≠ ∅ := fun h => hp0ne (eq_empty_of_len_zero hp0Seq.1 h)
      have h1le : FUNCT_3.one ≤ᵉ FINSEQ_1.len p0 := by
        rw [nat_le_iff_subset one_isNatural (FINSEQ_1.len_isNatural hp0Seq.1)]
        intro z hz
        have hz0 : z = ∅ := (TARSKI.def1 _ _).mp hz
        rw [hz0]
        rcases ORDINAL1.th14 ORDINAL1.empty_isOrdinal (ORDINAL1.natural_isOrdinal (FINSEQ_1.len_isNatural hp0Seq.1)) with hlt | heq | hgt
        · exact hlt
        · exact absurd heq.symm hlen0ne
        · exact absurd hgt (not_mem_empty _)
      exact (FINSEQ_1.th1 one_isNatural).mpr ⟨nat_le_refl one_isNatural, h1le⟩
    let k := FUNCT_1.apply p0 FUNCT_3.one
    have hkN : ORDINAL1.isNatural k :=
      hp0Seq.2 k ((FUNCT_1.def3 hp0Seq.1.1.2).mpr ⟨FUNCT_3.one, h1dom0, rfl⟩)
    -- <*k*> is a prefix of p0, hence <*k*> ∈ T|t, hence s := t ^ <*k*> ∈ succ T t
    have hsing_sub : ∀ p, p ∈ C' → FINSEQ_1.singletonSeq k ⊆ p := by
      intro p hpC'
      have hpC := ((XBOOLE_0.def5 _ _ _).mp hpC').1
      have hpne : p ≠ ∅ := fun h => ((XBOOLE_0.def5 _ _ _).mp hpC').2 ((TARSKI.def1 _ _).mpr h)
      have hpSeq := TREES_1.th19 hTt (hCchain.1 p hpC)
      have h1dom : FUNCT_3.one ∈ RELAT_1.dom p := by
        rw [← FINSEQ_1.def3 hpSeq.1]
        have hlenne : FINSEQ_1.len p ≠ ∅ := fun h => hpne (eq_empty_of_len_zero hpSeq.1 h)
        have h1le : FUNCT_3.one ≤ᵉ FINSEQ_1.len p := by
          rw [nat_le_iff_subset one_isNatural (FINSEQ_1.len_isNatural hpSeq.1)]
          intro z hz
          have hz0 : z = ∅ := (TARSKI.def1 _ _).mp hz
          rw [hz0]
          rcases ORDINAL1.th14 ORDINAL1.empty_isOrdinal (ORDINAL1.natural_isOrdinal (FINSEQ_1.len_isNatural hpSeq.1)) with hlt | heq | hgt
          · exact hlt
          · exact absurd heq.symm hlenne
          · exact absurd hgt (not_mem_empty _)
        exact (FINSEQ_1.th1 one_isNatural).mpr ⟨nat_le_refl one_isNatural, h1le⟩
      have hpair_p0 : TARSKI.pair FUNCT_3.one k ∈ p0 := (FUNCT_1.def2 (f := p0) (x := FUNCT_3.one)).1 h1dom0
      have hpair_p : TARSKI.pair FUNCT_3.one k ∈ p := by
        rcases hCchain.2 p0 p hp0C hpC with h0p | hp0
        · exact h0p _ hpair_p0
        · have hpp := (FUNCT_1.def2 (f := p) (x := FUNCT_3.one)).1 h1dom
          have h1 := hp0 _ hpp
          have heq := hp0Seq.1.1.2 FUNCT_3.one (FUNCT_1.apply p FUNCT_3.one) k h1 hpair_p0
          exact heq ▸ hpp
      intro z hz
      rw [FINSEQ_1.th37, TARSKI.def1] at hz
      exact hz ▸ hpair_p
    let s := FINSEQ_1.concat t (FINSEQ_1.singletonSeq k)
    have hs_in_Tt : FINSEQ_1.singletonSeq k ∈ TREES_1.subtree T t :=
      TREES_1.th20 hTt (FINSEQ_1.singletonSeq_isFinSequence k) (hCchain.1 p0 hp0C) (hsing_sub p0 hp0C')
    have hsT : s ∈ T := (TREES_1.def6 (FINSEQ_1.th74 hkN)).mp hs_in_Tt
    have hs_succ : s ∈ succ T t := (th12 hkN).mpr hsT
    -- Map each p ∈ C' (which has p = <*k*> ^ q) to q ∈ T|s
    have hsplit : ∀ p, p ∈ C' → ∃ q, FINSEQ_1.isFinSequenceOf ORDINAL1.omega q ∧
        p = FINSEQ_1.concat (FINSEQ_1.singletonSeq k) q ∧ q ∈ TREES_1.subtree T s := by
      intro p hpC'
      have hpC := ((XBOOLE_0.def5 _ _ _).mp hpC').1
      have hpSeq := TREES_1.th19 hTt (hCchain.1 p hpC)
      obtain ⟨q, hq, hpq⟩ := (TREES_1.th1 (FINSEQ_1.singletonSeq_isFinSequence k) hpSeq.1).mp (hsing_sub p hpC')
      have hqNat : FINSEQ_1.isFinSequenceOf ORDINAL1.omega q := by
        refine ⟨hq, fun z hz => hpSeq.2 z ?_⟩
        rw [hpq, FINSEQ_1.th31 (FINSEQ_1.singletonSeq_isFinSequence k) hq, XBOOLE_0.def3]
        exact Or.inr hz
      have hqTs : q ∈ TREES_1.subtree T s := by
        apply (TREES_1.def6 hqNat).mpr
        rw [FINSEQ_1.th32 (TREES_1.th19 hT ht).1 (FINSEQ_1.singletonSeq_isFinSequence k) hq, ← hpq]
        exact (TREES_1.def6 hpSeq).mp (hCchain.1 p hpC)
      exact ⟨q, hqNat, hpq, hqTs⟩
    let strip : TarskiSet.{u} → TarskiSet.{u} := fun p =>
      if hp : p ∈ C' then Classical.choose (hsplit p hp) else ∅
    let D := replaceSet C' strip
    have hDchain : isChain (TREES_1.subtree T s) D := by
      refine ⟨fun q hq => ?_, fun q1 q2 hq1 hq2 => ?_⟩
      · obtain ⟨p, hpC', rfl⟩ := (mem_replaceSet C' strip q).mp hq
        simp only [strip, dite_eq_left hpC']
        exact (Classical.choose_spec (hsplit p hpC')).2.2
      · obtain ⟨p1, hp1, rfl⟩ := (mem_replaceSet C' strip q1).mp hq1
        obtain ⟨p2, hp2, rfl⟩ := (mem_replaceSet C' strip q2).mp hq2
        simp only [strip, dite_eq_left hp1, dite_eq_left hp2]
        have ⟨hq1N, hp1eq, _⟩ := Classical.choose_spec (hsplit p1 hp1)
        have ⟨hq2N, hp2eq, _⟩ := Classical.choose_spec (hsplit p2 hp2)
        have h12 := hCchain.2 p1 p2 ((XBOOLE_0.def5 _ _ _).mp hp1).1 ((XBOOLE_0.def5 _ _ _).mp hp2).1
        rcases h12 with hsub | hsub
        · left
          rw [hp1eq, hp2eq] at hsub
          obtain ⟨r, hr, hreq⟩ := (TREES_1.th1 (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence k) hq1N.1)
            (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence k) hq2N.1)).mp hsub
          rw [FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence k) hq1N.1 hr] at hreq
          have hqeq := FINSEQ_1.th33 hq2N.1 (FINSEQ_1.concat_isFinSequence hq1N.1 hr)
            (FINSEQ_1.singletonSeq_isFinSequence k) (Or.inr hreq)
          exact (TREES_1.th1 hq1N.1 hq2N.1).mpr ⟨r, hr, hqeq⟩
        · right
          rw [hp1eq, hp2eq] at hsub
          obtain ⟨r, hr, hreq⟩ := (TREES_1.th1 (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence k) hq2N.1)
            (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence k) hq1N.1)).mp hsub
          rw [FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence k) hq2N.1 hr] at hreq
          have hqeq := FINSEQ_1.th33 hq1N.1 (FINSEQ_1.concat_isFinSequence hq2N.1 hr)
            (FINSEQ_1.singletonSeq_isFinSequence k) (Or.inr hreq)
          exact (TREES_1.th1 hq2N.1 hq1N.1).mpr ⟨r, hr, hqeq⟩
    have hDf : FINSET_1.isFinite D := replace_isFinite hC'f strip
    have hDcard : CARD_1.card D = CARD_1.card C' := by
      symm
      apply (CARD_1.th5 C' D).mp
      obtain ⟨f, hfun, hdom, happ⟩ := FUNCT_1.sch_Lambda C' strip
      refine ⟨f, fun x hx => ?_, fun y hy => ?_, fun x y z u hxy hzu => ?_⟩
      · have hxd : x ∈ RELAT_1.dom f := hdom.symm ▸ hx
        exact ⟨FUNCT_1.apply f x, (mem_replaceSet C' strip _).mpr ⟨x, hx, happ x hx⟩,
          (FUNCT_1.def2 (f := f) (x := x)).1 hxd⟩
      · obtain ⟨x, hx, rfl⟩ := (mem_replaceSet C' strip y).mp hy
        have hxd : x ∈ RELAT_1.dom f := hdom.symm ▸ hx
        exact ⟨x, hx, (happ x hx) ▸ (FUNCT_1.def2 (f := f) (x := x)).1 hxd⟩
      · have ⟨hx, hy⟩ := (FUNCT_1.th1 hfun.2).mp hxy
        have ⟨hz, hu⟩ := (FUNCT_1.th1 hfun.2).mp hzu
        have hxC' : x ∈ C' := hdom ▸ hx
        have hzC' : z ∈ C' := hdom ▸ hz
        refine ⟨fun hxz => hy.trans ((congrArg (FUNCT_1.apply f) hxz).trans hu.symm), fun hyu => ?_⟩
        have hst : strip x = strip z := by rw [← happ x hxC', ← happ z hzC', ← hy, hyu, hu]
        simp only [strip, dite_eq_left hxC', dite_eq_left hzC'] at hst
        rw [(Classical.choose_spec (hsplit x hxC')).2.1, (Classical.choose_spec (hsplit z hzC')).2.1, hst]
    -- Now g s ≤ M < succ M ≤ card C' = card D, so shrink D to card (g s), contradicting hfail s!
    have hgs_le_D : g s ≤ᵉ CARD_1.card D := by
      rw [hDcard]
      exact nat_le_trans (hgN s hs_succ) (ORDINAL1.succ_isNatural hMN) (card_isNatural_of_finite hC'f)
        (nat_le_trans (hgN s hs_succ) hMN (ORDINAL1.succ_isNatural hMN) (hMmax s hs_succ) (nat_lt_succ hMN).1)
        hC'ge
    obtain ⟨D', hD'c, hD'f, hD'card⟩ := hshrink (TREES_1.subtree T s) D (g s) hDchain hDf (hgN s hs_succ) hgs_le_D
    have hspec := Classical.choose_spec (hfail s hs_succ)
    have hgs_eq : g s = Classical.choose (hfail s hs_succ) := dite_eq_left hs_succ
    exact hspec.2 D' hD'c hD'f (hgs_eq ▸ hD'card)
  -- Apply sch_InfiniteChain!
  obtain ⟨f, hfun, hdom, hrng, hf0, hfstep⟩ :=
    sch_InfiniteChain Q (fun t s => s ∈ succ T t) hQ0 (fun t ht hQt => by
      obtain ⟨s, hsT, hss, hQs⟩ := hStep t ht hQt
      exact ⟨s, hsT, hss, hQs⟩)
  -- Prove len (f k) = k and f k ⊆ f m for k ≤ m
  have hlen : ∀ k, ORDINAL1.isNatural k → FINSEQ_1.len (FUNCT_1.apply f k) = k :=
    NAT_1.sch_Ind (fun k => FINSEQ_1.len (FUNCT_1.apply f k) = k)
      (by rw [hf0, FINSEQ_1.len_empty])
      (fun k hk ih => by
        obtain ⟨_, n, _, heq⟩ := (mem_succ T (FUNCT_1.apply f k) _).mp (hfstep k hk).1
        have hfkT : FUNCT_1.apply f k ∈ T := hrng _ ((FUNCT_1.def3 hfun.2).mpr ⟨k, hdom.symm ▸ hk, rfl⟩)
        rw [heq, len_concat_singleton (TREES_1.th19 hT hfkT).1, ih, nat_add_one_eq_succ hk])
  have hmono : ∀ d, ORDINAL1.isNatural d → ∀ k, ORDINAL1.isNatural k →
      FUNCT_1.apply f k ⊆ FUNCT_1.apply f (k +ᶜ d) :=
    NAT_1.sch_Ind (fun d => ∀ k, ORDINAL1.isNatural k → FUNCT_1.apply f k ⊆ FUNCT_1.apply f (k +ᶜ d))
      (fun k hk => by
        have hz : k +ᶜ (∅ : TarskiSet.{u}) = k := by
          have h1 := FINSEQ_1.th22 (FINSEQ_2.constSeq_isFinSequence hk (∅ : TarskiSet.{u})) FINSEQ_1.empty_isFinSequence
          rw [(FINSEQ_1.th34 (FINSEQ_2.constSeq_isFinSequence hk (∅ : TarskiSet.{u}))).1,
              FINSEQ_2.constSeq_len hk, FINSEQ_1.len_empty] at h1
          exact h1.symm
        intro z hz'; rwa [hz])
      (fun d hd ih k hk => by
        have hkdN := NAT_1.add_isNatural hk hd
        have h1 : k +ᶜ (d +ᶜ FUNCT_3.one) = (k +ᶜ d) +ᶜ FUNCT_3.one :=
          XCMPLX_1.th1 (nat_isComplex hk) (nat_isComplex hd) (nat_isComplex one_isNatural)
        rw [h1]
        obtain ⟨_, n, _, heq⟩ := (mem_succ T (FUNCT_1.apply f (k +ᶜ d)) _).mp (hfstep (k +ᶜ d) hkdN).1
        have hfkdT : FUNCT_1.apply f (k +ᶜ d) ∈ T := hrng _ ((FUNCT_1.def3 hfun.2).mpr ⟨k +ᶜ d, hdom.symm ▸ hkdN, rfl⟩)
        have hfkdSeq := (TREES_1.th19 hT hfkdT).1
        have hsub_step : FUNCT_1.apply f (k +ᶜ d) ⊆ FUNCT_1.apply f ((k +ᶜ d) +ᶜ FUNCT_3.one) := by
          rw [heq]
          exact (TREES_1.th1 hfkdSeq (FINSEQ_1.concat_isFinSequence hfkdSeq (FINSEQ_1.singletonSeq_isFinSequence n))).mpr
            ⟨FINSEQ_1.singletonSeq n, FINSEQ_1.singletonSeq_isFinSequence n, rfl⟩
        exact fun z hz => hsub_step z (ih k hk z hz))
  refine ⟨RELAT_1.rng f, ⟨hrng, fun p q hp hq => ?_⟩, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hp
    obtain ⟨m, hm, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hq
    rw [hdom] at hk hm
    rcases XXREAL_0.le_connected (nat_isExtReal hk) (nat_isExtReal hm) with hle | hle
    · obtain ⟨d, hd, hsum⟩ := NAT_1.th10 hk hm hle
      exact Or.inl (hsum ▸ hmono d hd k hk)
    · obtain ⟨d, hd, hsum⟩ := NAT_1.th10 hm hk hle
      exact Or.inr (hsum ▸ hmono d hd m hm)
  · intro hfin
    -- len maps rng f onto NAT = omega, contradicting finiteness of rng f
    have homega_eq : replaceSet (RELAT_1.rng f) FINSEQ_1.len = ORDINAL1.omega := by
      apply eq_of_mem; intro n
      rw [mem_replaceSet]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact FINSEQ_1.len_isNatural (TREES_1.th19 hT (hrng p hp)).1
      · intro hn
        exact ⟨FUNCT_1.apply f n, (FUNCT_1.def3 hfun.2).mpr ⟨n, hdom.symm ▸ hn, rfl⟩, (hlen n hn).symm⟩
    have homega_fin : FINSET_1.isFinite (ORDINAL1.omega : TarskiSet.{u}) :=
      homega_eq ▸ replace_isFinite hfin FINSEQ_1.len
    exact CARD_1.omega_isInfinite homega_fin

/-- TREES_2:30 (Th30) — König's Lemma for finite-order trees. -/
theorem th30 {T : TarskiSet.{u}} (hT : TREES_1.isTree T) (hfo : isFiniteOrder T)
    (hlong : ∀ n, ORDINAL1.isNatural n → ∃ C, isChain T C ∧ FINSET_1.isFinite C ∧ CARD_1.card C = n) :
    ∃ B, isChain T B ∧ ¬ FINSET_1.isFinite B :=
  th29 hT hlong (fun _ ht => th18 hT hfo ht)

/-! ## Decorated Trees: Definitions 8–11, Schemes 6–7, Theorems 31–36 -/

/-- TREES_2:def 8 — A relation IT is DecoratedTree-like if dom IT is a Tree. -/
def isDecoratedTreeLike (IT : TarskiSet.{u}) : Prop :=
  TREES_1.isTree (RELAT_1.dom IT)

/-- TREES_2:mode DecoratedTree — DecoratedTree = DecoratedTree-like Function. -/
def isDecoratedTree (T : TarskiSet.{u}) : Prop :=
  FUNCT_1.isFunction T ∧ isDecoratedTreeLike T

/-- TREES_2:mode DecoratedTree of D — D-valued DecoratedTree. -/
def isDecoratedTreeOf (D T : TarskiSet.{u}) : Prop :=
  isDecoratedTree T ∧ RELAT_1.rng T ⊆ D

/-- TREES_2:redef (apply) — For a DecoratedTree of D and t ∈ dom T, T.t ∈ D. -/
theorem apply_mem_D {D T t : TarskiSet.{u}} (hT : isDecoratedTreeOf D T) (ht : t ∈ RELAT_1.dom T) :
    FUNCT_1.apply T t ∈ D :=
  hT.2 _ ((FUNCT_1.def3 hT.1.1.2).mpr ⟨t, ht, rfl⟩)

/-- TREES_2:31 (Th31) — Extensionality for DecoratedTrees. -/
theorem th31 {T1 T2 : TarskiSet.{u}} (hT1 : isDecoratedTree T1) (hT2 : isDecoratedTree T2)
    (hdom : RELAT_1.dom T1 = RELAT_1.dom T2)
    (happ : ∀ p, p ∈ RELAT_1.dom T1 → FUNCT_1.apply T1 p = FUNCT_1.apply T2 p) :
    T1 = T2 :=
  FUNCT_1.th2 hT1.1 hT2.1 hdom happ

/-- TREES_2:sch 6 (DTreeEx) — Existence of a DecoratedTree on T satisfying P[p, T.p]. -/
theorem sch_DTreeEx {T : TarskiSet.{u}} (hT : TREES_1.isTree T)
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hEx : ∀ p, p ∈ T → ∃ x, P p x) :
    ∃ DT, isDecoratedTree DT ∧ RELAT_1.dom DT = T ∧
      ∀ p, p ∈ T → P p (FUNCT_1.apply DT p) := by
  classical
  let F : TarskiSet.{u} → TarskiSet.{u} := fun p =>
    if hp : p ∈ T then Classical.choose (hEx p hp) else ∅
  obtain ⟨DT, hfun, hdom, happ⟩ := FUNCT_1.sch_Lambda T F
  refine ⟨DT, ⟨hfun, by unfold isDecoratedTreeLike; rw [hdom]; exact hT⟩, hdom, fun p hp => ?_⟩
  rw [happ p hp]
  simp only [F, dite_eq_left hp]
  exact Classical.choose_spec (hEx p hp)

/-- TREES_2:sch 7 (DTreeLambda) — Existence of a DecoratedTree on T with T.p = f(p). -/
theorem sch_DTreeLambda {T : TarskiSet.{u}} (hT : TREES_1.isTree T)
    (f : TarskiSet.{u} → TarskiSet.{u}) :
    ∃ DT, isDecoratedTree DT ∧ RELAT_1.dom DT = T ∧
      ∀ p, p ∈ T → FUNCT_1.apply DT p = f p := by
  obtain ⟨DT, hfun, hdom, happ⟩ := FUNCT_1.sch_Lambda T f
  exact ⟨DT, ⟨hfun, by unfold isDecoratedTreeLike; rw [hdom]; exact hT⟩, hdom, happ⟩

/-- TREES_2:def 9 — Leaves T = T .: (TREES_1.Leaves (dom T)). -/
noncomputable def Leaves (T : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.image T (TREES_1.Leaves (RELAT_1.dom T))

/-- TREES_2:redef (Leaves) — For a DecoratedTree of D, Leaves T ⊆ D. -/
theorem Leaves_subset {D T : TarskiSet.{u}} (hT : isDecoratedTreeOf D T) :
    Leaves T ⊆ D := by
  intro y hy
  obtain ⟨x, hxy, _⟩ := (RELAT_1.def13 T (TREES_1.Leaves (RELAT_1.dom T)) y).mp hy
  exact hT.2 y ((FUNCT_1.def3 hT.1.1.2).mpr ⟨x, ((FUNCT_1.th1 hT.1.1.2).mp hxy).1,
    ((FUNCT_1.th1 hT.1.1.2).mp hxy).2⟩)

/-- TREES_2:def 10 — Decorated subtree T | p. -/
noncomputable def subtree (T p : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (TREES_1.subtree (RELAT_1.dom T) p)
    (fun q => FUNCT_1.apply T (FINSEQ_1.concat p q)))

theorem def10 {T p : TarskiSet.{u}} (hT : isDecoratedTree T) (hp : p ∈ RELAT_1.dom T) :
    isDecoratedTree (subtree T p) ∧
    RELAT_1.dom (subtree T p) = TREES_1.subtree (RELAT_1.dom T) p ∧
    ∀ q, q ∈ TREES_1.subtree (RELAT_1.dom T) p →
      FUNCT_1.apply (subtree T p) q = FUNCT_1.apply T (FINSEQ_1.concat p q) := by
  unfold subtree
  have ⟨hfun, hdom, happ⟩ := Classical.choose_spec
    (FUNCT_1.sch_Lambda (TREES_1.subtree (RELAT_1.dom T) p)
      (fun q => FUNCT_1.apply T (FINSEQ_1.concat p q)))
  exact ⟨⟨hfun, by unfold isDecoratedTreeLike; rw [hdom]; exact TREES_1.subtree_isTree hT.2 hp⟩, hdom, happ⟩

/-- TREES_2:32 (Th32) — p ∈ dom T → rng (T | p) ⊆ rng T. -/
theorem th32 {T p : TarskiSet.{u}} (hT : isDecoratedTree T) (hp : p ∈ RELAT_1.dom T) :
    RELAT_1.rng (subtree T p) ⊆ RELAT_1.rng T := by
  have ⟨hSub, hdom, happ⟩ := def10 hT hp
  have hSubTree := TREES_1.subtree_isTree hT.2 hp
  intro y hy
  obtain ⟨q, hqd, rfl⟩ := (FUNCT_1.def3 hSub.1.2).mp hy
  rw [hdom] at hqd
  rw [happ q hqd]
  have hpq : FINSEQ_1.concat p q ∈ RELAT_1.dom T := (TREES_1.def6 (TREES_1.th19 hSubTree hqd)).mp hqd
  exact (FUNCT_1.def3 hT.1.2).mpr ⟨FINSEQ_1.concat p q, hpq, rfl⟩

open Classical in
/-- TREES_2:def 11 — T with-replacement (p, T1) for decorated trees. -/
noncomputable def withReplacement (T p T1 : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (TREES_1.withReplacement (RELAT_1.dom T) p (RELAT_1.dom T1))
    (fun q =>
      if h : ∃ r, r ∈ RELAT_1.dom T1 ∧ q = FINSEQ_1.concat p r
      then FUNCT_1.apply T1 (Classical.choose h)
      else FUNCT_1.apply T q))

theorem def11 {T p T1 : TarskiSet.{u}} (hT : isDecoratedTree T) (hT1 : isDecoratedTree T1)
    (hp : p ∈ RELAT_1.dom T) :
    isDecoratedTree (withReplacement T p T1) ∧
    RELAT_1.dom (withReplacement T p T1) = TREES_1.withReplacement (RELAT_1.dom T) p (RELAT_1.dom T1) ∧
    ∀ q, q ∈ TREES_1.withReplacement (RELAT_1.dom T) p (RELAT_1.dom T1) →
      (¬ p ⊆ q ∧ FUNCT_1.apply (withReplacement T p T1) q = FUNCT_1.apply T q) ∨
      (∃ r, r ∈ RELAT_1.dom T1 ∧ q = FINSEQ_1.concat p r ∧
        FUNCT_1.apply (withReplacement T p T1) q = FUNCT_1.apply T1 r) := by
  classical
  unfold withReplacement
  have ⟨hfun, hdom, happ⟩ := Classical.choose_spec
    (FUNCT_1.sch_Lambda (TREES_1.withReplacement (RELAT_1.dom T) p (RELAT_1.dom T1))
      (fun q =>
        if h : ∃ r, r ∈ RELAT_1.dom T1 ∧ q = FINSEQ_1.concat p r
        then FUNCT_1.apply T1 (Classical.choose h)
        else FUNCT_1.apply T q))
  refine ⟨⟨hfun, by unfold isDecoratedTreeLike; rw [hdom]; exact withReplacement_isTree hT.2 hp hT1.2⟩, hdom, fun q hq => ?_⟩
  have hpSeq := TREES_1.th19 hT.2 hp
  by_cases hex : ∃ r, r ∈ RELAT_1.dom T1 ∧ q = FINSEQ_1.concat p r
  · right
    have ⟨r, hr, hqr⟩ := hex
    have hch := Classical.choose_spec hex
    have hr_eq : Classical.choose hex = r :=
      FINSEQ_1.th33 (TREES_1.th19 hT1.2 hch.1).1 (TREES_1.th19 hT1.2 hr).1 hpSeq.1
        (Or.inr (hch.2.symm.trans hqr))
    refine ⟨r, hr, hqr, ?_⟩
    rw [happ q hq, dite_eq_left hex, hr_eq]
  · left
    have hnotpq : ¬ p ⊆ q := by
      intro hpq
      rcases (TREES_1.def9 hT.2 hp hT1.2).mp hq with ⟨hqT, hnotss⟩ | ⟨r, hr, hqr⟩
      · have hpeq : p = q := Classical.byContradiction fun hne => hnotss ⟨hpq, hne⟩
        exact hex ⟨∅, TREES_1.th22 hT1.2, by rw [← hpeq, (FINSEQ_1.th34 hpSeq.1).1]⟩
      · exact hex ⟨r, hr, hqr⟩
    refine ⟨hnotpq, ?_⟩
    rw [happ q hq, dite_eq_right hex]

/-- TREES_2:33 (Th33) — The union of a nonempty set of Trees is a Tree. -/
theorem th33 {D : TarskiSet.{u}} (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hD : ∀ x, x ∈ D → TREES_1.isTree x) :
    TREES_1.isTree (TARSKI.union D) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro q hq
    obtain ⟨T, hqT, hTD⟩ := (TARSKI.def4 D q).mp hq
    exact (hD T hTD).1.1 q hqT
  · intro q hqSeq hq u hu
    obtain ⟨T, hqT, hTD⟩ := (TARSKI.def4 D q).mp hq
    exact (TARSKI.def4 D u).mpr ⟨T, (hD T hTD).1.2.1 q hqSeq hqT u hu, hTD⟩
  · intro q k n hqSeq hk hn hqk hle
    obtain ⟨T, hqkT, hTD⟩ := (TARSKI.def4 D _).mp hqk
    exact (TARSKI.def4 D _).mpr ⟨T, (hD T hTD).1.2.2 q k n hqSeq hk hn hqkT hle, hTD⟩
  · intro hempty
    obtain ⟨T, hTD⟩ := XBOOLE_0.th7 hDne
    have h0 : (∅ : TarskiSet.{u}) ∈ TARSKI.union D :=
      (TARSKI.def4 D ∅).mpr ⟨T, TREES_1.th22 (hD T hTD), hTD⟩
    rw [hempty] at h0
    exact not_mem_empty ∅ h0

/-- TREES_2:34 (Th34) — The union of a c=-linear set of Functions is a Function. -/
theorem th34 {X : TarskiSet.{u}} (hX : ∀ x, x ∈ X → FUNCT_1.isFunction x)
    (hlin : ORDINAL1.isCLinear X) :
    FUNCT_1.isFunction (TARSKI.union X) := by
  refine ⟨fun z hz => ?_, fun x y1 y2 h1 h2 => ?_⟩
  · obtain ⟨f, hzf, hfX⟩ := (TARSKI.def4 X z).mp hz
    exact (hX f hfX).1 z hzf
  · obtain ⟨f1, h1f, hf1X⟩ := (TARSKI.def4 X _).mp h1
    obtain ⟨f2, h2f, hf2X⟩ := (TARSKI.def4 X _).mp h2
    rcases hlin f1 f2 hf1X hf2X with h12 | h21
    · exact (hX f2 hf2X).2 x y1 y2 (h12 _ h1f) h2f
    · exact (hX f1 hf1X).2 x y1 y2 h1f (h21 _ h2f)

/-- TREES_2:35 (Th35) — The union of a nonempty c=-linear set of DecoratedTrees is a DecoratedTree. -/
theorem th35 {D : TarskiSet.{u}} (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hD : ∀ x, x ∈ D → isDecoratedTree x) (hlin : ORDINAL1.isCLinear D) :
    isDecoratedTree (TARSKI.union D) := by
  refine ⟨th34 (fun x hx => (hD x hx).1) hlin, ?_⟩
  have hdom_eq : RELAT_1.dom (TARSKI.union D) = TARSKI.union (replaceSet D RELAT_1.dom) := by
    apply eq_of_mem; intro x
    rw [TARSKI.def4]
    constructor
    · intro hx
      have hxy := (FUNCT_1.def2 (f := TARSKI.union D) (x := x)).1 hx
      obtain ⟨T, hxyT, hTD⟩ := (TARSKI.def4 D _).mp hxy
      exact ⟨RELAT_1.dom T, ((FUNCT_1.th1 (hD T hTD).1.2).mp hxyT).1,
        (mem_replaceSet D RELAT_1.dom _).mpr ⟨T, hTD, rfl⟩⟩
    · rintro ⟨A, hxA, hA⟩
      obtain ⟨T, hTD, rfl⟩ := (mem_replaceSet D RELAT_1.dom A).mp hA
      exact (RELAT_1.th11 (fun z hz => (TARSKI.def4 D z).mpr ⟨T, hz, hTD⟩)).1 x hxA
  unfold isDecoratedTreeLike
  rw [hdom_eq]
  have hrep_ne : replaceSet D RELAT_1.dom ≠ ∅ := by
    intro h0
    obtain ⟨T, hTD⟩ := XBOOLE_0.th7 hDne
    exact not_mem_empty (RELAT_1.dom T) (h0 ▸ (mem_replaceSet D RELAT_1.dom _).mpr ⟨T, hTD, rfl⟩)
  refine th33 hrep_ne fun A hA => ?_
  obtain ⟨T, hTD, rfl⟩ := (mem_replaceSet D RELAT_1.dom A).mp hA
  exact (hD T hTD).2

/-- TREES_2:36 (Th36) — The union of a nonempty c=-linear set of DecoratedTrees of D is a DecoratedTree of D. -/
theorem th36 {D D' : TarskiSet.{u}} (hD'ne : D' ≠ (∅ : TarskiSet.{u}))
    (hD' : ∀ x, x ∈ D' → isDecoratedTreeOf D x) (hlin : ORDINAL1.isCLinear D') :
    isDecoratedTreeOf D (TARSKI.union D') := by
  have hDT := th35 hD'ne (fun x hx => (hD' x hx).1) hlin
  refine ⟨hDT, fun y hy => ?_⟩
  obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hDT.1.2).mp hy
  have hpair := (FUNCT_1.def2 (f := TARSKI.union D') (x := x)).1 hxd
  obtain ⟨T, hpairT, hTD'⟩ := (TARSKI.def4 D' _).mp hpair
  have ⟨hxT, heq⟩ := (FUNCT_1.th1 (hD' T hTD').1.1.2).mp hpairT
  exact (hD' T hTD').2 _ ((FUNCT_1.def3 (hD' T hTD').1.1.2).mpr ⟨x, hxT, heq⟩)

/-! ## Structural Decorated-Tree Existence Schemes (Schemes 8, 9, and Addenda Scheme) -/

/-- Path-trace predicate for structural decorated-tree construction:
    s is a FinSequence of D of length (len t) + 1 with s(1) = d0 and s(i+1) = S(s(i), t(i)). -/
private def isPathTrace (D d0 S t s : TarskiSet.{u}) : Prop :=
  FINSEQ_1.isFinSequenceOf D s ∧
  FINSEQ_1.len s = ORDINAL1.succ (FINSEQ_1.len t) ∧
  FUNCT_1.apply s FUNCT_3.one = d0 ∧
  ∀ i, i ∈ RELAT_1.dom t →
    FUNCT_1.apply s (ORDINAL1.succ i) =
      FUNCT_1.apply S (TARSKI.pair (FUNCT_1.apply s i) (FUNCT_1.apply t i))

private theorem pathTrace_unique {D d0 S t s1 s2 : TarskiSet.{u}}
    (ht : FINSEQ_1.isFinSequence t)
    (h1 : isPathTrace D d0 S t s1) (h2 : isPathTrace D d0 S t s2) :
    s1 = s2 := by
  refine FINSEQ_1.th14 h1.1.1 h2.1.1 (h1.2.1.trans h2.2.1.symm) fun k hk h1k hkl => ?_
  have hInd : ∀ j, ORDINAL1.isNatural j → j ≤ᵉ FINSEQ_1.len t →
      FUNCT_1.apply s1 (ORDINAL1.succ j) = FUNCT_1.apply s2 (ORDINAL1.succ j) := by
    refine NAT_1.sch_Ind (fun j => j ≤ᵉ FINSEQ_1.len t →
        FUNCT_1.apply s1 (ORDINAL1.succ j) = FUNCT_1.apply s2 (ORDINAL1.succ j)) ?_ ?_
    · intro _; rw [← one_eq_succ_zero, h1.2.2.1, h2.2.2.1]
    · intro j hj ih hle
      rw [nat_add_one_eq_succ hj] at hle ⊢
      have hjle : j ≤ᵉ FINSEQ_1.len t :=
        nat_le_trans hj (ORDINAL1.succ_isNatural hj) (FINSEQ_1.len_isNatural ht) (nat_lt_succ hj).1 hle
      have hdom : ORDINAL1.succ j ∈ RELAT_1.dom t := by
        rw [← FINSEQ_1.def3 ht]
        have h1le : FUNCT_3.one ≤ᵉ ORDINAL1.succ j := one_le_succ hj
        exact (FINSEQ_1.th1 (ORDINAL1.succ_isNatural hj)).mpr ⟨h1le, hle⟩
      rw [h1.2.2.2 _ hdom, h2.2.2.2 _ hdom, ih hjle]
  -- Write k = succ j for j ∈ NAT with j ≤ len t
  have hkne : k ≠ ∅ := fun h0 => by
    have h01 := nat_le_antisymm one_isNatural zero_isNatural (h0 ▸ h1k) (NAT_1.th2 one_isNatural)
    have hm : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 _ _).mpr rfl
    rw [h01] at hm; exact not_mem_empty ∅ hm
  rcases NAT_1.th6 hk with rfl | ⟨j, hj, rfl⟩
  · exact absurd rfl hkne
  rw [nat_add_one_eq_succ hj] at hkl ⊢
  rw [h1.2.1] at hkl
  have hjle : j ≤ᵉ FINSEQ_1.len t := by
    rw [nat_le_iff_subset hj (FINSEQ_1.len_isNatural ht)]
    have hsub := (nat_le_iff_subset (ORDINAL1.succ_isNatural hj)
      (ORDINAL1.succ_isNatural (FINSEQ_1.len_isNatural ht))).mp hkl
    intro z hz
    have hzs : z ∈ ORDINAL1.succ (FINSEQ_1.len t) :=
      hsub z (by rw [ORDINAL1.succ_def, XBOOLE_0.def3]; exact Or.inl hz)
    rw [ORDINAL1.succ_def, XBOOLE_0.def3, TARSKI.def1] at hzs
    rcases hzs with hlt | rfl
    · exact hlt
    · exfalso
      -- z = len t ∈ j, so len t ∈ j, hence succ (len t) ⊆ j, contradicting succ j ⊆ succ (len t)
      have hjmem : j ∈ ORDINAL1.succ (FINSEQ_1.len t) :=
        hsub j (by rw [ORDINAL1.succ_def, XBOOLE_0.def3, TARSKI.def1]; exact Or.inr rfl)
      rw [ORDINAL1.succ_def, XBOOLE_0.def3, TARSKI.def1] at hjmem
      rcases hjmem with hlt' | heq'
      · exact ORDINAL1.not_mem_self (FINSEQ_1.len t) ((ORDINAL1.natural_isOrdinal (FINSEQ_1.len_isNatural ht)).1 j hlt' _ hz)
      · exact ORDINAL1.not_mem_self j (heq' ▸ hz)
  exact hInd j hj hjle

private theorem pathTrace_exists {D d0 S t : TarskiSet.{u}}
    (hd0 : d0 ∈ D)
    (hS : FUNCT_2.isFunctionOf S (ZFMISC_1.product D ORDINAL1.omega) D)
    (ht : FINSEQ_1.isFinSequenceOf ORDINAL1.omega t) :
    ∃ s, isPathTrace D d0 S t s := by
  have hInd : ∀ k, ORDINAL1.isNatural k → ∀ t, FINSEQ_1.isFinSequenceOf ORDINAL1.omega t →
      FINSEQ_1.len t = k → ∃ s, isPathTrace D d0 S t s := by
    refine NAT_1.sch_Ind _ ?_ ?_
    · intro t ht hlen
      have ht0 : t = ∅ := eq_empty_of_len_zero ht.1 hlen
      subst ht0
      refine ⟨FINSEQ_1.singletonSeq d0, FINSEQ_1.th74 hd0, ?_, ?_, fun i hi => ?_⟩
      · rw [FINSEQ_1.len_singletonSeq, FINSEQ_1.len_empty, one_eq_succ_zero]
      · exact ((FUNCT_1.th1 (FINSEQ_1.singletonSeq_isFinSequence d0).1.2).mp
          (by rw [FINSEQ_1.th37]; exact (TARSKI.def1 _ _).mpr rfl)).2.symm
      · rw [RELAT_1.th38.1] at hi; exact (not_mem_empty i hi).elim
    · intro k hk ih t ht hlen
      rw [nat_add_one_eq_succ hk] at hlen
      obtain ⟨t', x, ht', heq, hlen'⟩ := th3 ht.1 hk hlen
      have ht'Nat : FINSEQ_1.isFinSequenceOf ORDINAL1.omega t' := by
        refine ⟨ht', fun z hz => ht.2 z ?_⟩
        rw [heq, FINSEQ_1.th31 ht' (FINSEQ_1.singletonSeq_isFinSequence x), XBOOLE_0.def3]
        exact Or.inl hz
      have hxN : ORDINAL1.isNatural x := by
        apply ht.2 x
        rw [heq, FINSEQ_1.th31 ht' (FINSEQ_1.singletonSeq_isFinSequence x), XBOOLE_0.def3]
        right; rw [(RELAT_1.th9 (FINSEQ_1.th37 x)).2]; exact (TARSKI.def1 _ _).mpr rfl
      obtain ⟨s', hs'⟩ := ih t' ht'Nat hlen'
      have hlast_dom : ORDINAL1.succ k ∈ RELAT_1.dom s' := by
        rw [← FINSEQ_1.def3 hs'.1.1, hs'.2.1, hlen']
        have h1le : FUNCT_3.one ≤ᵉ ORDINAL1.succ k := one_le_succ hk
        exact (FINSEQ_1.th1 (ORDINAL1.succ_isNatural hk)).mpr ⟨h1le, nat_le_refl (ORDINAL1.succ_isNatural hk)⟩
      let last := FUNCT_1.apply s' (ORDINAL1.succ k)
      have hlastD : last ∈ D := hs'.1.2 _ ((FUNCT_1.def3 hs'.1.1.1.2).mpr ⟨ORDINAL1.succ k, hlast_dom, rfl⟩)
      let nxt := FUNCT_1.apply S (TARSKI.pair last x)
      have hDne : D ≠ ∅ := fun h0 => not_mem_empty d0 (h0 ▸ hd0)
      have hnxtD : nxt ∈ D := FUNCT_2.th5 hS hDne (ZFMISC_1.th87.mpr ⟨hlastD, hxN⟩)
      let s := FINSEQ_1.concat s' (FINSEQ_1.singletonSeq nxt)
      refine ⟨s, concat_isFinSequenceOf hs'.1 (FINSEQ_1.th74 hnxtD), ?_, ?_, fun i hi => ?_⟩
      · rw [len_concat_singleton hs'.1.1, hs'.2.1, hlen', hlen]
      · have h1dom : FUNCT_3.one ∈ RELAT_1.dom s' := by
          rw [← FINSEQ_1.def3 hs'.1.1, hs'.2.1, hlen']
          have h1le : FUNCT_3.one ≤ᵉ ORDINAL1.succ k := one_le_succ hk
          exact (FINSEQ_1.th1 one_isNatural).mpr ⟨nat_le_refl one_isNatural, h1le⟩
        rw [(FINSEQ_1.def7 hs'.1.1 (FINSEQ_1.singletonSeq_isFinSequence nxt)).2.1 _ h1dom, hs'.2.2.1]
      · rw [heq] at hi ⊢
        have hiN : ORDINAL1.isNatural i := FINSEQ_1.seg_subset_NAT _ i ((FINSEQ_1.def3 (heq ▸ ht.1)) ▸ hi)
        rcases FINSEQ_1.th25 ht' (FINSEQ_1.singletonSeq_isFinSequence x) hiN hi with hit' | ⟨m, hm, hmx, rfl⟩
        · have his' : i ∈ RELAT_1.dom s' := by
            rw [← FINSEQ_1.def3 hs'.1.1, hs'.2.1]
            have h1 := ((FINSEQ_1.th1 hiN).mp ((FINSEQ_1.def3 ht') ▸ hit'))
            exact (FINSEQ_1.th1 hiN).mpr ⟨h1.1,
              nat_le_trans hiN (FINSEQ_1.len_isNatural ht') (ORDINAL1.succ_isNatural (FINSEQ_1.len_isNatural ht'))
                h1.2 (nat_lt_succ (FINSEQ_1.len_isNatural ht')).1⟩
          have hsi_dom : ORDINAL1.succ i ∈ RELAT_1.dom s' := by
            rw [← FINSEQ_1.def3 hs'.1.1, hs'.2.1]
            have h1 := ((FINSEQ_1.th1 hiN).mp ((FINSEQ_1.def3 ht') ▸ hit'))
            have h1le : FUNCT_3.one ≤ᵉ ORDINAL1.succ i :=
              nat_le_trans one_isNatural hiN (ORDINAL1.succ_isNatural hiN) h1.1 (nat_lt_succ hiN).1
            have hsub := (nat_le_iff_subset hiN (FINSEQ_1.len_isNatural ht')).mp h1.2
            have hssub : ORDINAL1.succ i ⊆ ORDINAL1.succ (FINSEQ_1.len t') := by
              intro z hz
              rw [ORDINAL1.succ_def, XBOOLE_0.def3, TARSKI.def1] at hz ⊢
              rcases hz with hz | rfl
              · exact Or.inl (hsub z hz)
              · rcases ORDINAL1.th14 (ORDINAL1.natural_isOrdinal hiN) (ORDINAL1.natural_isOrdinal (FINSEQ_1.len_isNatural ht')) with hlt | heq' | hgt
                · exact Or.inl hlt
                · exact Or.inr heq'
                · exact absurd (hsub _ hgt) (ORDINAL1.not_mem_self (FINSEQ_1.len t'))
            exact (FINSEQ_1.th1 (ORDINAL1.succ_isNatural hiN)).mpr ⟨h1le,
              (nat_le_iff_subset (ORDINAL1.succ_isNatural hiN) (ORDINAL1.succ_isNatural (FINSEQ_1.len_isNatural ht'))).mpr hssub⟩
          rw [(FINSEQ_1.def7 hs'.1.1 (FINSEQ_1.singletonSeq_isFinSequence nxt)).2.1 _ hsi_dom,
              (FINSEQ_1.def7 hs'.1.1 (FINSEQ_1.singletonSeq_isFinSequence nxt)).2.1 _ his',
              (FINSEQ_1.def7 ht' (FINSEQ_1.singletonSeq_isFinSequence x)).2.1 _ hit',
              hs'.2.2.2 i hit']
        · have hm1 : m = FUNCT_3.one := FINSEQ_1.th90 hmx
          subst hm1
          have h1s : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq nxt) := by
            rw [← FINSEQ_1.def3 (FINSEQ_1.singletonSeq_isFinSequence nxt), FINSEQ_1.len_singletonSeq]
            exact (FINSEQ_1.th1 one_isNatural).mpr ⟨nat_le_refl one_isNatural, nat_le_refl one_isNatural⟩
          have hlen_t'1 : FINSEQ_1.len t' +ᶜ FUNCT_3.one = ORDINAL1.succ k := by
            rw [hlen', nat_add_one_eq_succ hk]
          have hlen_s'1 : ORDINAL1.succ (FINSEQ_1.len t' +ᶜ FUNCT_3.one) = FINSEQ_1.len s' +ᶜ FUNCT_3.one := by
            rw [hlen_t'1, hs'.2.1, hlen', nat_add_one_eq_succ (ORDINAL1.succ_isNatural hk)]
          rw [hlen_s'1,
              (FINSEQ_1.def7 hs'.1.1 (FINSEQ_1.singletonSeq_isFinSequence nxt)).2.2 FUNCT_3.one h1s,
              hlen_t'1,
              (FINSEQ_1.def7 hs'.1.1 (FINSEQ_1.singletonSeq_isFinSequence nxt)).2.1 (ORDINAL1.succ k) hlast_dom,
              ← hlen_t'1,
              (FINSEQ_1.def7 ht' (FINSEQ_1.singletonSeq_isFinSequence x)).2.2 FUNCT_3.one hmx]
          have happ_x : FUNCT_1.apply (FINSEQ_1.singletonSeq x) FUNCT_3.one = x :=
            ((FUNCT_1.th1 (FINSEQ_1.singletonSeq_isFinSequence x).1.2).mp
              (by rw [FINSEQ_1.th37]; exact (TARSKI.def1 _ _).mpr rfl)).2.symm
          have happ_nxt : FUNCT_1.apply (FINSEQ_1.singletonSeq nxt) FUNCT_3.one = nxt :=
            ((FUNCT_1.th1 (FINSEQ_1.singletonSeq_isFinSequence nxt).1.2).mp
              (by rw [FINSEQ_1.th37]; exact (TARSKI.def1 _ _).mpr rfl)).2.symm
          rw [happ_x, happ_nxt, hlen_t'1]
  exact hInd (FINSEQ_1.len t) (FINSEQ_1.len_isNatural ht.1) t ht rfl

/-- TREES_2:sch 10 (Addenda DTreeStructEx with predicate Q[k, d]) —
    Existence of a DecoratedTree of D specified structurally by root d0, branching predicate Q, and step function S. -/
theorem sch_DTreeStructEx_pred {D d0 S : TarskiSet.{u}}
    (hd0 : d0 ∈ D)
    (Q : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hS : FUNCT_2.isFunctionOf S (ZFMISC_1.product D ORDINAL1.omega) D)
    (hdown : ∀ d k1 k2, d ∈ D → ORDINAL1.isNatural k1 → ORDINAL1.isNatural k2 →
      k1 ≤ᵉ k2 → Q k2 d → Q k1 d) :
    ∃ T, isDecoratedTreeOf D T ∧ FUNCT_1.apply T (∅ : TarskiSet.{u}) = d0 ∧
      ∀ t, t ∈ RELAT_1.dom T →
        succ (RELAT_1.dom T) t =
          replaceSet (Classical.choose (XBOOLE_0.sch_separation ORDINAL1.omega
            (fun k => Q k (FUNCT_1.apply T t))))
            (fun k => FINSEQ_1.concat t (FINSEQ_1.singletonSeq k)) ∧
        ∀ n, ORDINAL1.isNatural n → Q n (FUNCT_1.apply T t) →
          FUNCT_1.apply T (FINSEQ_1.concat t (FINSEQ_1.singletonSeq n)) =
            FUNCT_1.apply S (TARSKI.pair (FUNCT_1.apply T t) n) := by
  classical
  -- valid t iff t ∈ ω* and its unique path trace s satisfies Q(t(i), s(i)) for all i ∈ dom t
  let valid : TarskiSet.{u} → Prop := fun t =>
    FINSEQ_1.isFinSequenceOf ORDINAL1.omega t ∧
    ∃ s, isPathTrace D d0 S t s ∧ ∀ i, i ∈ RELAT_1.dom t → Q (FUNCT_1.apply t i) (FUNCT_1.apply s i)
  let eval : TarskiSet.{u} → TarskiSet.{u} := fun t =>
    if h : FINSEQ_1.isFinSequenceOf ORDINAL1.omega t then
      FUNCT_1.apply (Classical.choose (pathTrace_exists hd0 hS h)) (ORDINAL1.succ (FINSEQ_1.len t))
    else ∅
  have heval_eq : ∀ t s, FINSEQ_1.isFinSequenceOf ORDINAL1.omega t → isPathTrace D d0 S t s →
      eval t = FUNCT_1.apply s (ORDINAL1.succ (FINSEQ_1.len t)) := by
    intro t s ht hs
    simp only [eval, dite_eq_left ht]
    rw [pathTrace_unique ht.1 (Classical.choose_spec (pathTrace_exists hd0 hS ht)) hs]
  -- Key step characterization: valid (t ^ <*k*>) ↔ valid t ∧ Q k (eval t), and eval (t ^ <*k*>) = S(eval t, k)
  have hstep_char : ∀ t k, FINSEQ_1.isFinSequenceOf ORDINAL1.omega t → ORDINAL1.isNatural k →
      (valid (FINSEQ_1.concat t (FINSEQ_1.singletonSeq k)) ↔ valid t ∧ Q k (eval t)) ∧
      eval (FINSEQ_1.concat t (FINSEQ_1.singletonSeq k)) = FUNCT_1.apply S (TARSKI.pair (eval t) k) := by
    intro t k ht hk
    have htk : FINSEQ_1.isFinSequenceOf ORDINAL1.omega (FINSEQ_1.concat t (FINSEQ_1.singletonSeq k)) :=
      concat_isFinSequenceOf ht (FINSEQ_1.th74 hk)
    obtain ⟨s, hs⟩ := pathTrace_exists hd0 hS ht
    have hltN := FINSEQ_1.len_isNatural ht.1
    have hlast_dom : ORDINAL1.succ (FINSEQ_1.len t) ∈ RELAT_1.dom s := by
      rw [← FINSEQ_1.def3 hs.1.1, hs.2.1]
      have h1le : FUNCT_3.one ≤ᵉ ORDINAL1.succ (FINSEQ_1.len t) := one_le_succ hltN
      exact (FINSEQ_1.th1 (ORDINAL1.succ_isNatural hltN)).mpr ⟨h1le, nat_le_refl (ORDINAL1.succ_isNatural hltN)⟩
    have hlastD : FUNCT_1.apply s (ORDINAL1.succ (FINSEQ_1.len t)) ∈ D :=
      hs.1.2 _ ((FUNCT_1.def3 hs.1.1.1.2).mpr ⟨_, hlast_dom, rfl⟩)
    let nxt := FUNCT_1.apply S (TARSKI.pair (FUNCT_1.apply s (ORDINAL1.succ (FINSEQ_1.len t))) k)
    have hDne : D ≠ ∅ := fun h0 => not_mem_empty d0 (h0 ▸ hd0)
    have hnxtD : nxt ∈ D := FUNCT_2.th5 hS hDne (ZFMISC_1.th87.mpr ⟨hlastD, hk⟩)
    let s' := FINSEQ_1.concat s (FINSEQ_1.singletonSeq nxt)
    have hs' : isPathTrace D d0 S (FINSEQ_1.concat t (FINSEQ_1.singletonSeq k)) s' := by
      refine ⟨concat_isFinSequenceOf hs.1 (FINSEQ_1.th74 hnxtD), ?_, ?_, fun i hi => ?_⟩
      · rw [len_concat_singleton hs.1.1, hs.2.1, len_concat_singleton ht.1]
      · have h1dom : FUNCT_3.one ∈ RELAT_1.dom s := by
          rw [← FINSEQ_1.def3 hs.1.1, hs.2.1]
          have h1le : FUNCT_3.one ≤ᵉ ORDINAL1.succ (FINSEQ_1.len t) := one_le_succ hltN
          exact (FINSEQ_1.th1 one_isNatural).mpr ⟨nat_le_refl one_isNatural, h1le⟩
        rw [(FINSEQ_1.def7 hs.1.1 (FINSEQ_1.singletonSeq_isFinSequence nxt)).2.1 _ h1dom, hs.2.2.1]
      · have hiN : ORDINAL1.isNatural i := FINSEQ_1.seg_subset_NAT _ i ((FINSEQ_1.def3 htk.1) ▸ hi)
        rcases FINSEQ_1.th25 ht.1 (FINSEQ_1.singletonSeq_isFinSequence k) hiN hi with hit | ⟨m, hm, hmk, rfl⟩
        · have his : i ∈ RELAT_1.dom s := by
            rw [← FINSEQ_1.def3 hs.1.1, hs.2.1]
            have h1 := (FINSEQ_1.th1 hiN).mp ((FINSEQ_1.def3 ht.1) ▸ hit)
            exact (FINSEQ_1.th1 hiN).mpr ⟨h1.1, nat_le_trans hiN hltN (ORDINAL1.succ_isNatural hltN) h1.2 (nat_lt_succ hltN).1⟩
          have hsi : ORDINAL1.succ i ∈ RELAT_1.dom s := by
            rw [← FINSEQ_1.def3 hs.1.1, hs.2.1]
            have h1 := (FINSEQ_1.th1 hiN).mp ((FINSEQ_1.def3 ht.1) ▸ hit)
            have hsub := (nat_le_iff_subset hiN hltN).mp h1.2
            have hssub : ORDINAL1.succ i ⊆ ORDINAL1.succ (FINSEQ_1.len t) := by
              intro z hz
              rw [ORDINAL1.succ_def, XBOOLE_0.def3, TARSKI.def1] at hz ⊢
              rcases hz with hz | rfl
              · exact Or.inl (hsub z hz)
              · rcases ORDINAL1.th14 (ORDINAL1.natural_isOrdinal hiN) (ORDINAL1.natural_isOrdinal hltN) with hlt | heq' | hgt
                · exact Or.inl hlt
                · exact Or.inr heq'
                · exact absurd (hsub _ hgt) (ORDINAL1.not_mem_self (FINSEQ_1.len t))
            exact (FINSEQ_1.th1 (ORDINAL1.succ_isNatural hiN)).mpr
              ⟨nat_le_trans one_isNatural hiN (ORDINAL1.succ_isNatural hiN) h1.1 (nat_lt_succ hiN).1,
               (nat_le_iff_subset (ORDINAL1.succ_isNatural hiN) (ORDINAL1.succ_isNatural hltN)).mpr hssub⟩
          rw [(FINSEQ_1.def7 hs.1.1 (FINSEQ_1.singletonSeq_isFinSequence nxt)).2.1 _ hsi,
              (FINSEQ_1.def7 hs.1.1 (FINSEQ_1.singletonSeq_isFinSequence nxt)).2.1 _ his,
              (FINSEQ_1.def7 ht.1 (FINSEQ_1.singletonSeq_isFinSequence k)).2.1 _ hit,
              hs.2.2.2 i hit]
        · have hm1 : m = FUNCT_3.one := FINSEQ_1.th90 hmk
          subst hm1
          have h1s : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq nxt) := by
            rw [← FINSEQ_1.def3 (FINSEQ_1.singletonSeq_isFinSequence nxt), FINSEQ_1.len_singletonSeq]
            exact (FINSEQ_1.th1 one_isNatural).mpr ⟨nat_le_refl one_isNatural, nat_le_refl one_isNatural⟩
          have heq1 : ORDINAL1.succ (FINSEQ_1.len t +ᶜ FUNCT_3.one) = FINSEQ_1.len s +ᶜ FUNCT_3.one := by
            rw [nat_add_one_eq_succ hltN, hs.2.1, nat_add_one_eq_succ (ORDINAL1.succ_isNatural hltN)]
          rw [heq1,
              (FINSEQ_1.def7 hs.1.1 (FINSEQ_1.singletonSeq_isFinSequence nxt)).2.2 FUNCT_3.one h1s,
              nat_add_one_eq_succ hltN,
              (FINSEQ_1.def7 hs.1.1 (FINSEQ_1.singletonSeq_isFinSequence nxt)).2.1 _ hlast_dom,
              ← nat_add_one_eq_succ hltN,
              (FINSEQ_1.def7 ht.1 (FINSEQ_1.singletonSeq_isFinSequence k)).2.2 FUNCT_3.one hmk]
          have happ_k : FUNCT_1.apply (FINSEQ_1.singletonSeq k) FUNCT_3.one = k :=
            ((FUNCT_1.th1 (FINSEQ_1.singletonSeq_isFinSequence k).1.2).mp
              (by rw [FINSEQ_1.th37]; exact (TARSKI.def1 _ _).mpr rfl)).2.symm
          have happ_nxt : FUNCT_1.apply (FINSEQ_1.singletonSeq nxt) FUNCT_3.one = nxt :=
            ((FUNCT_1.th1 (FINSEQ_1.singletonSeq_isFinSequence nxt).1.2).mp
              (by rw [FINSEQ_1.th37]; exact (TARSKI.def1 _ _).mpr rfl)).2.symm
          rw [happ_k, happ_nxt, nat_add_one_eq_succ hltN]
    have h1k_dom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq k) := by
      rw [← FINSEQ_1.def3 (FINSEQ_1.singletonSeq_isFinSequence k), FINSEQ_1.len_singletonSeq]
      exact (FINSEQ_1.th1 one_isNatural).mpr ⟨nat_le_refl one_isNatural, nat_le_refl one_isNatural⟩
    have happ_k : FUNCT_1.apply (FINSEQ_1.singletonSeq k) FUNCT_3.one = k :=
      ((FUNCT_1.th1 (FINSEQ_1.singletonSeq_isFinSequence k).1.2).mp
        (by rw [FINSEQ_1.th37]; exact (TARSKI.def1 _ _).mpr rfl)).2.symm
    have hlast_in_tk : FINSEQ_1.len t +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.concat t (FINSEQ_1.singletonSeq k)) :=
      FINSEQ_1.th28 ht.1 (FINSEQ_1.singletonSeq_isFinSequence k) h1k_dom
    constructor
    · constructor
      · rintro ⟨_, s1, hs1, hQ1⟩
        have hs1eq : s1 = s' := pathTrace_unique htk.1 hs1 hs'
        subst hs1eq
        refine ⟨⟨ht, s, hs, fun i hi => ?_⟩, ?_⟩
        · have hi_tk : i ∈ RELAT_1.dom (FINSEQ_1.concat t (FINSEQ_1.singletonSeq k)) :=
            FINSEQ_1.th26 ht.1 (FINSEQ_1.singletonSeq_isFinSequence k) i hi
          have his : i ∈ RELAT_1.dom s := by
            rw [← FINSEQ_1.def3 hs.1.1, hs.2.1]
            have hiN := FINSEQ_1.seg_subset_NAT _ i ((FINSEQ_1.def3 ht.1) ▸ hi)
            have h1 := (FINSEQ_1.th1 hiN).mp ((FINSEQ_1.def3 ht.1) ▸ hi)
            exact (FINSEQ_1.th1 hiN).mpr ⟨h1.1, nat_le_trans hiN hltN (ORDINAL1.succ_isNatural hltN) h1.2 (nat_lt_succ hltN).1⟩
          have hq := hQ1 i hi_tk
          rwa [(FINSEQ_1.def7 ht.1 (FINSEQ_1.singletonSeq_isFinSequence k)).2.1 i hi,
               (FINSEQ_1.def7 hs.1.1 (FINSEQ_1.singletonSeq_isFinSequence nxt)).2.1 i his] at hq
        · have hq := hQ1 (FINSEQ_1.len t +ᶜ FUNCT_3.one) hlast_in_tk
          rw [(FINSEQ_1.def7 ht.1 (FINSEQ_1.singletonSeq_isFinSequence k)).2.2 FUNCT_3.one h1k_dom,
              happ_k, nat_add_one_eq_succ hltN,
              (FINSEQ_1.def7 hs.1.1 (FINSEQ_1.singletonSeq_isFinSequence nxt)).2.1 _ hlast_dom] at hq
          rwa [heval_eq t s ht hs]
      · rintro ⟨⟨_, s0, hs0, hQ0⟩, hQk⟩
        have hs0eq : s0 = s := pathTrace_unique ht.1 hs0 hs
        rw [hs0eq] at hQ0
        refine ⟨htk, s', hs', fun i hi => ?_⟩
        have hiN := FINSEQ_1.seg_subset_NAT _ i ((FINSEQ_1.def3 htk.1) ▸ hi)
        rcases FINSEQ_1.th25 ht.1 (FINSEQ_1.singletonSeq_isFinSequence k) hiN hi with hit | ⟨m, _, hmk, rfl⟩
        · have his : i ∈ RELAT_1.dom s := by
            rw [← FINSEQ_1.def3 hs.1.1, hs.2.1]
            have h1 := (FINSEQ_1.th1 hiN).mp ((FINSEQ_1.def3 ht.1) ▸ hit)
            exact (FINSEQ_1.th1 hiN).mpr ⟨h1.1, nat_le_trans hiN hltN (ORDINAL1.succ_isNatural hltN) h1.2 (nat_lt_succ hltN).1⟩
          rw [(FINSEQ_1.def7 ht.1 (FINSEQ_1.singletonSeq_isFinSequence k)).2.1 i hit,
              (FINSEQ_1.def7 hs.1.1 (FINSEQ_1.singletonSeq_isFinSequence nxt)).2.1 i his]
          exact hQ0 i hit
        · have hm1 : m = FUNCT_3.one := FINSEQ_1.th90 hmk
          subst hm1
          rw [(FINSEQ_1.def7 ht.1 (FINSEQ_1.singletonSeq_isFinSequence k)).2.2 FUNCT_3.one hmk,
              happ_k, nat_add_one_eq_succ hltN,
              (FINSEQ_1.def7 hs.1.1 (FINSEQ_1.singletonSeq_isFinSequence nxt)).2.1 _ hlast_dom]
          rwa [heval_eq t s ht hs] at hQk
    · rw [heval_eq _ s' htk hs', heval_eq t s ht hs, len_concat_singleton ht.1]
      have h1s : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq nxt) := by
        rw [← FINSEQ_1.def3 (FINSEQ_1.singletonSeq_isFinSequence nxt), FINSEQ_1.len_singletonSeq]
        exact (FINSEQ_1.th1 one_isNatural).mpr ⟨nat_le_refl one_isNatural, nat_le_refl one_isNatural⟩
      have heq1 : ORDINAL1.succ (ORDINAL1.succ (FINSEQ_1.len t)) = FINSEQ_1.len s +ᶜ FUNCT_3.one := by
        rw [hs.2.1, nat_add_one_eq_succ (ORDINAL1.succ_isNatural hltN)]
      rw [heq1, (FINSEQ_1.def7 hs.1.1 (FINSEQ_1.singletonSeq_isFinSequence nxt)).2.2 FUNCT_3.one h1s]
      exact ((FUNCT_1.th1 (FINSEQ_1.singletonSeq_isFinSequence nxt).1.2).mp
        (by rw [FINSEQ_1.th37]; exact (TARSKI.def1 _ _).mpr rfl)).2.symm
  -- Build the underlying Tree W = { t ∈ ω* | valid t }
  obtain ⟨W, hWspec⟩ := XBOOLE_0.sch_separation (FINSEQ_1.finSeqs ORDINAL1.omega) valid
  have h0valid : valid (∅ : TarskiSet.{u}) := by
    have h0seq : FINSEQ_1.isFinSequenceOf ORDINAL1.omega (∅ : TarskiSet.{u}) :=
      ⟨FINSEQ_1.empty_isFinSequence, fun _ h => (not_mem_empty _ (RELAT_1.th38.2 ▸ h)).elim⟩
    refine ⟨h0seq, FINSEQ_1.singletonSeq d0, ⟨FINSEQ_1.th74 hd0, ?_, ?_, fun i hi => ?_⟩, fun i hi => ?_⟩
    · rw [FINSEQ_1.len_singletonSeq, FINSEQ_1.len_empty, one_eq_succ_zero]
    · exact ((FUNCT_1.th1 (FINSEQ_1.singletonSeq_isFinSequence d0).1.2).mp
        (by rw [FINSEQ_1.th37]; exact (TARSKI.def1 _ _).mpr rfl)).2.symm
    · rw [RELAT_1.th38.1] at hi; exact (not_mem_empty i hi).elim
    · rw [RELAT_1.th38.1] at hi; exact (not_mem_empty i hi).elim
  have hWtree : TREES_1.isTree W := by
    refine ⟨⟨fun t ht => ((hWspec t).mp ht).1, ?_, ?_⟩, ?_⟩
    · -- Prefix closure by induction on len p
      have hpref : ∀ m, ORDINAL1.isNatural m → ∀ p, FINSEQ_1.isFinSequenceOf ORDINAL1.omega p →
          FINSEQ_1.len p = m → p ∈ W → TREES_1.ProperPrefixes p ⊆ W := by
        refine NAT_1.sch_Ind _ ?_ ?_
        · intro p hp hlen _ u hu
          rw [eq_empty_of_len_zero hp.1 hlen, TREES_1.th15] at hu
          exact (not_mem_empty u hu).elim
        · intro m hm ih p hp hlen hpW u hu
          rw [nat_add_one_eq_succ hm] at hlen
          obtain ⟨p', x, hp', heq, hlen'⟩ := th3 hp.1 hm hlen
          have hp'Nat : FINSEQ_1.isFinSequenceOf ORDINAL1.omega p' := by
            refine ⟨hp', fun z hz => hp.2 z ?_⟩
            rw [heq, FINSEQ_1.th31 hp' (FINSEQ_1.singletonSeq_isFinSequence x), XBOOLE_0.def3]
            exact Or.inl hz
          have hxN : ORDINAL1.isNatural x := by
            apply hp.2 x
            rw [heq, FINSEQ_1.th31 hp' (FINSEQ_1.singletonSeq_isFinSequence x), XBOOLE_0.def3]
            right; rw [(RELAT_1.th9 (FINSEQ_1.th37 x)).2]; exact (TARSKI.def1 _ _).mpr rfl
          have hp'valid : valid p' := ((hstep_char p' x hp'Nat hxN).1.mp (heq ▸ ((hWspec p).mp hpW).2)).1
          have hp'W : p' ∈ W := (hWspec p').mpr ⟨(FINSEQ_1.def11 ORDINAL1.omega p').mpr hp'Nat, hp'valid⟩
          rw [heq, th4 hp', XBOOLE_0.def3, TARSKI.def1] at hu
          rcases hu with hupp | rfl
          · exact ih p' hp'Nat hlen' hp'W u hupp
          · exact hp'W
      intro p hp hpW
      exact hpref (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hp.1) p hp rfl hpW
    · intro p k n hp hk hn hpk hle
      have ⟨hpvalid, hQk⟩ := (hstep_char p k hp hk).1.mp ((hWspec _).mp hpk).2
      have hevalD : eval p ∈ D := by
        obtain ⟨_, s, hs, _⟩ := hpvalid
        rw [heval_eq p s hp hs]
        have hltN := FINSEQ_1.len_isNatural hp.1
        have hlast_dom : ORDINAL1.succ (FINSEQ_1.len p) ∈ RELAT_1.dom s := by
          rw [← FINSEQ_1.def3 hs.1.1, hs.2.1]
          have h1le : FUNCT_3.one ≤ᵉ ORDINAL1.succ (FINSEQ_1.len p) := one_le_succ hltN
          exact (FINSEQ_1.th1 (ORDINAL1.succ_isNatural hltN)).mpr ⟨h1le, nat_le_refl (ORDINAL1.succ_isNatural hltN)⟩
        exact hs.1.2 _ ((FUNCT_1.def3 hs.1.1.1.2).mpr ⟨_, hlast_dom, rfl⟩)
      have hQn : Q n (eval p) := hdown (eval p) n k hevalD hn hk hle hQk
      have hpnValid := (hstep_char p n hp hn).1.mpr ⟨hpvalid, hQn⟩
      exact (hWspec _).mpr ⟨(FINSEQ_1.def11 ORDINAL1.omega _).mpr (concat_isFinSequenceOf hp (FINSEQ_1.th74 hn)), hpnValid⟩
    · intro h0
      have h0W : (∅ : TarskiSet.{u}) ∈ W :=
        (hWspec ∅).mpr ⟨(FINSEQ_1.def11 ORDINAL1.omega ∅).mpr h0valid.1, h0valid⟩
      exact not_mem_empty ∅ (h0 ▸ h0W)
  -- Build DecoratedTree T on W with T.t = eval t
  obtain ⟨T, hDT, hTdom, hTapp⟩ := sch_DTreeLambda hWtree eval
  have hTrng : RELAT_1.rng T ⊆ D := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := (FUNCT_1.def3 hDT.1.2).mp hy
    rw [hTdom] at ht
    rw [hTapp t ht]
    obtain ⟨htSeq, s, hs, _⟩ := ((hWspec t).mp ht).2
    rw [heval_eq t s htSeq hs]
    have hltN := FINSEQ_1.len_isNatural htSeq.1
    have hlast_dom : ORDINAL1.succ (FINSEQ_1.len t) ∈ RELAT_1.dom s := by
      rw [← FINSEQ_1.def3 hs.1.1, hs.2.1]
      have h1le : FUNCT_3.one ≤ᵉ ORDINAL1.succ (FINSEQ_1.len t) := one_le_succ hltN
      exact (FINSEQ_1.th1 (ORDINAL1.succ_isNatural hltN)).mpr ⟨h1le, nat_le_refl (ORDINAL1.succ_isNatural hltN)⟩
    exact hs.1.2 _ ((FUNCT_1.def3 hs.1.1.1.2).mpr ⟨_, hlast_dom, rfl⟩)
  refine ⟨T, ⟨hDT, hTrng⟩, ?_, fun t ht => ?_⟩
  · rw [hTapp ∅ (TREES_1.th22 hWtree)]
    obtain ⟨h0seq, s, hs, _⟩ := h0valid
    rw [heval_eq ∅ s h0seq hs, FINSEQ_1.len_empty, ← one_eq_succ_zero, hs.2.2.1]
  · have htW : t ∈ W := hTdom ▸ ht
    have htSeq := TREES_1.th19 hWtree htW
    have htValid := ((hWspec t).mp htW).2
    constructor
    · apply eq_of_mem; intro x
      rw [mem_succ, mem_replaceSet]
      have hsep := Classical.choose_spec (XBOOLE_0.sch_separation ORDINAL1.omega (fun k => Q k (FUNCT_1.apply T t)))
      constructor
      · rintro ⟨hxT, k, hk, rfl⟩
        have hxW : FINSEQ_1.concat t (FINSEQ_1.singletonSeq k) ∈ W := hTdom ▸ hxT
        have hQk : Q k (eval t) := ((hstep_char t k htSeq hk).1.mp ((hWspec _).mp hxW).2).2
        exact ⟨k, (hsep k).mpr ⟨hk, hTapp t htW ▸ hQk⟩, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        have ⟨hkN, hQk⟩ := (hsep k).mp hk
        rw [hTapp t htW] at hQk
        have htkW : FINSEQ_1.concat t (FINSEQ_1.singletonSeq k) ∈ W :=
          (hWspec _).mpr ⟨(FINSEQ_1.def11 ORDINAL1.omega _).mpr (concat_isFinSequenceOf htSeq (FINSEQ_1.th74 hkN)),
            (hstep_char t k htSeq hkN).1.mpr ⟨htValid, hQk⟩⟩
        exact ⟨hTdom.symm ▸ htkW, k, hkN, rfl⟩
    · intro n hn hQn
      rw [hTapp t htW] at hQn ⊢
      have htnW : FINSEQ_1.concat t (FINSEQ_1.singletonSeq n) ∈ W :=
        (hWspec _).mpr ⟨(FINSEQ_1.def11 ORDINAL1.omega _).mpr (concat_isFinSequenceOf htSeq (FINSEQ_1.th74 hn)),
          (hstep_char t n htSeq hn).1.mpr ⟨htValid, hQn⟩⟩
      rw [hTapp _ htnW]
      exact (hstep_char t n htSeq hn).2

/-- TREES_2:sch 8 (DTreeStructEx) — Structural decorated-tree existence with branching set F(d). -/
theorem sch_DTreeStructEx {D d0 S : TarskiSet.{u}}
    (hd0 : d0 ∈ D)
    (F : TarskiSet.{u} → TarskiSet.{u})
    (hS : FUNCT_2.isFunctionOf S (ZFMISC_1.product D ORDINAL1.omega) D)
    (hdown : ∀ d k1 k2, d ∈ D → ORDINAL1.isNatural k1 → ORDINAL1.isNatural k2 →
      k1 ≤ᵉ k2 → k2 ∈ F d → k1 ∈ F d) :
    ∃ T, isDecoratedTreeOf D T ∧ FUNCT_1.apply T (∅ : TarskiSet.{u}) = d0 ∧
      ∀ t, t ∈ RELAT_1.dom T →
        succ (RELAT_1.dom T) t =
          replaceSet (Classical.choose (XBOOLE_0.sch_separation ORDINAL1.omega
            (fun k => k ∈ F (FUNCT_1.apply T t))))
            (fun k => FINSEQ_1.concat t (FINSEQ_1.singletonSeq k)) ∧
        ∀ n, ORDINAL1.isNatural n → n ∈ F (FUNCT_1.apply T t) →
          FUNCT_1.apply T (FINSEQ_1.concat t (FINSEQ_1.singletonSeq n)) =
            FUNCT_1.apply S (TARSKI.pair (FUNCT_1.apply T t) n) :=
  sch_DTreeStructEx_pred hd0 (fun k d => k ∈ F d) hS hdown

/-- TREES_2:sch 9 (DTreeStructFinEx) — Structural decorated-tree existence with finite branching degree F(d) ∈ NAT. -/
theorem sch_DTreeStructFinEx {D d0 S : TarskiSet.{u}}
    (hd0 : d0 ∈ D)
    (F : TarskiSet.{u} → TarskiSet.{u})
    (hFN : ∀ d, d ∈ D → ORDINAL1.isNatural (F d))
    (hS : FUNCT_2.isFunctionOf S (ZFMISC_1.product D ORDINAL1.omega) D) :
    ∃ T, isDecoratedTreeOf D T ∧ FUNCT_1.apply T (∅ : TarskiSet.{u}) = d0 ∧
      ∀ t, t ∈ RELAT_1.dom T →
        succ (RELAT_1.dom T) t =
          replaceSet (Classical.choose (XBOOLE_0.sch_separation ORDINAL1.omega
            (fun k => k <ᵉ F (FUNCT_1.apply T t))))
            (fun k => FINSEQ_1.concat t (FINSEQ_1.singletonSeq k)) ∧
        ∀ n, ORDINAL1.isNatural n → n <ᵉ F (FUNCT_1.apply T t) →
          FUNCT_1.apply T (FINSEQ_1.concat t (FINSEQ_1.singletonSeq n)) =
            FUNCT_1.apply S (TARSKI.pair (FUNCT_1.apply T t) n) :=
  sch_DTreeStructEx_pred hd0 (fun k d => k <ᵉ F d) hS
    (fun d _k1 _k2 hd hk1 hk2 hle hlt =>
      ⟨nat_le_trans hk1 hk2 (hFN d hd) hle hlt.1,
       fun heq => hlt.2 (nat_le_antisymm hk2 (hFN d hd) hlt.1 (heq ▸ hle))⟩)

/-! ## Addenda: Definition 12 and Theorems 37–40 -/

/-- TREES_2:def 12 — Branching degree of a node v in a finite tree Tr. -/
noncomputable def branchdeg (Tr v : TarskiSet.{u}) : TarskiSet.{u} :=
  CARD_1.card (succ Tr v)

/-- TREES_2:37 (Th37) — In Z1 with-replacement (p, Z2), succ (p ^ w) is equipotent to succ w. -/
theorem th37 {Z1 Z2 p v w : TarskiSet.{u}} (hZ1 : TREES_1.isTree Z1) (hZ2 : TREES_1.isTree Z2)
    (hp : p ∈ Z1) (hw : w ∈ Z2) (hv : v = FINSEQ_1.concat p w) :
    TARSKI.are_equipotent (succ (TREES_1.withReplacement Z1 p Z2) v) (succ Z2 w) := by
  have hpSeq := TREES_1.th19 hZ1 hp
  have hwSeq := TREES_1.th19 hZ2 hw
  -- Bijection g : succ Z2 w → succ (Z1 with-replacement (p, Z2)) (p ^ w) given by q ↦ p ^ q
  obtain ⟨g, hfun, hdom, happ⟩ := FUNCT_1.sch_Lambda (succ Z2 w) (fun q => FINSEQ_1.concat p q)
  have hrng : RELAT_1.rng g = succ (TREES_1.withReplacement Z1 p Z2) v := by
    apply eq_of_mem; intro y
    rw [FUNCT_1.def3 hfun.2, mem_succ]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [hdom] at hq
      obtain ⟨hqZ2, n, hn, hqeq⟩ := (mem_succ Z2 w q).mp hq
      rw [happ q hq]
      refine ⟨(TREES_1.def9 hZ1 hp hZ2).mpr (Or.inr ⟨q, hqZ2, rfl⟩), n, hn, ?_⟩
      rw [hv, hqeq, FINSEQ_1.th32 hpSeq.1 hwSeq.1 (FINSEQ_1.singletonSeq_isFinSequence n)]
    · rintro ⟨hyW, n, hn, rfl⟩
      have hv_n : FINSEQ_1.concat v (FINSEQ_1.singletonSeq n) =
          FINSEQ_1.concat p (FINSEQ_1.concat w (FINSEQ_1.singletonSeq n)) := by
        rw [hv, FINSEQ_1.th32 hpSeq.1 hwSeq.1 (FINSEQ_1.singletonSeq_isFinSequence n)]
      have hwnZ2 : FINSEQ_1.concat w (FINSEQ_1.singletonSeq n) ∈ Z2 := by
        rcases (TREES_1.def9 hZ1 hp hZ2).mp hyW with ⟨_, hnotss⟩ | ⟨r, hrZ2, hreq⟩
        · exfalso
          apply hnotss
          have hwnSeq := FINSEQ_1.concat_isFinSequence hwSeq.1 (FINSEQ_1.singletonSeq_isFinSequence n)
          refine ⟨hv_n.symm ▸ (TREES_1.th1 hpSeq.1 (FINSEQ_1.concat_isFinSequence hpSeq.1 hwnSeq)).mpr ⟨_, hwnSeq, rfl⟩,
            fun heq => ?_⟩
          have hlen := congrArg FINSEQ_1.len (heq.trans hv_n)
          rw [FINSEQ_1.th22 hpSeq.1 hwnSeq, len_concat_singleton hwSeq.1] at hlen
          have h1 : FINSEQ_1.len p +ᶜ (∅ : TarskiSet.{u}) = FINSEQ_1.len p := by
            have h := FINSEQ_1.th22 (FINSEQ_2.constSeq_isFinSequence (FINSEQ_1.len_isNatural hpSeq.1) (∅ : TarskiSet.{u})) FINSEQ_1.empty_isFinSequence
            rw [(FINSEQ_1.th34 (FINSEQ_2.constSeq_isFinSequence (FINSEQ_1.len_isNatural hpSeq.1) (∅ : TarskiSet.{u}))).1,
                FINSEQ_2.constSeq_len (FINSEQ_1.len_isNatural hpSeq.1), FINSEQ_1.len_empty] at h
            exact h.symm
          have h0 : ORDINAL1.succ (FINSEQ_1.len w) = ∅ :=
            XCMPLX_1.th2 (nat_isComplex (ORDINAL1.succ_isNatural (FINSEQ_1.len_isNatural hwSeq.1)))
              (nat_isComplex zero_isNatural) (nat_isComplex (FINSEQ_1.len_isNatural hpSeq.1))
              (by rw [XCMPLX_0.add_comm (nat_isComplex (ORDINAL1.succ_isNatural (FINSEQ_1.len_isNatural hwSeq.1))) (nat_isComplex (FINSEQ_1.len_isNatural hpSeq.1)),
                      XCMPLX_0.add_comm (nat_isComplex zero_isNatural) (nat_isComplex (FINSEQ_1.len_isNatural hpSeq.1)),
                      ← hlen, h1])
          have hmem : FINSEQ_1.len w ∈ ORDINAL1.succ (FINSEQ_1.len w) := by
            rw [ORDINAL1.succ_def, XBOOLE_0.def3, TARSKI.def1]; exact Or.inr rfl
          exact not_mem_empty _ (h0 ▸ hmem)
        · have heq := FINSEQ_1.th33 (FINSEQ_1.concat_isFinSequence hwSeq.1 (FINSEQ_1.singletonSeq_isFinSequence n))
            (TREES_1.th19 hZ2 hrZ2).1 hpSeq.1 (Or.inr (hv_n.symm.trans hreq))
          exact heq ▸ hrZ2
      have hwn_in : FINSEQ_1.concat w (FINSEQ_1.singletonSeq n) ∈ succ Z2 w := (th12 hn).mpr hwnZ2
      exact ⟨_, hdom.symm ▸ hwn_in, hv_n.trans (happ _ hwn_in).symm⟩
  -- Inverse equipotence via RELAT_1.converse g
  refine ⟨RELAT_1.converse g, fun y hy => ?_, fun x hx => ?_, fun y x u z hyx huz => ?_⟩
  · obtain ⟨x, hx, hxy⟩ := (FUNCT_1.def3 hfun.2).mp (hrng.symm ▸ hy)
    exact ⟨x, hdom ▸ hx, (RELAT_1.def7 g y x).mpr (hxy ▸ (FUNCT_1.def2 (f := g) (x := x)).1 hx)⟩
  · have hxd : x ∈ RELAT_1.dom g := hdom.symm ▸ hx
    exact ⟨FUNCT_1.apply g x, hrng ▸ (FUNCT_1.def3 hfun.2).mpr ⟨x, hxd, rfl⟩,
      (RELAT_1.def7 g _ x).mpr ((FUNCT_1.def2 (f := g) (x := x)).1 hxd)⟩
  · have ⟨hx, hy⟩ := (FUNCT_1.th1 hfun.2).mp ((RELAT_1.def7 g y x).mp hyx)
    have ⟨hz, hu⟩ := (FUNCT_1.th1 hfun.2).mp ((RELAT_1.def7 g u z).mp huz)
    have hxS : x ∈ succ Z2 w := hdom ▸ hx
    have hzS : z ∈ succ Z2 w := hdom ▸ hz
    refine ⟨fun hyu => ?_, fun hxz => hy.trans ((congrArg (FUNCT_1.apply g) hxz).trans hu.symm)⟩
    have heq : FINSEQ_1.concat p x = FINSEQ_1.concat p z := by
      rw [← happ x hxS, ← happ z hzS, ← hy, hyu, hu]
    exact FINSEQ_1.th33 (TREES_1.th19 hZ2 (succ_subset Z2 w x hxS)).1
      (TREES_1.th19 hZ2 (succ_subset Z2 w z hzS)).1 hpSeq.1 (Or.inr heq)

/-- TREES_2:38 (Th38) — Two trees with identical levels at every n ∈ NAT are equal. -/
theorem th38 {T1 T2 : TarskiSet.{u}} (hT1 : TREES_1.isTree T1) (hT2 : TREES_1.isTree T2)
    (h : ∀ n, ORDINAL1.isNatural n → level T1 n = level T2 n) :
    T1 = T2 := by
  rw [th14 hT1, th14 hT2]
  congr 1
  apply eq_of_mem; intro L
  rw [mem_replaceSet, mem_replaceSet]
  constructor
  · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, h n hn⟩
  · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, (h n hn).symm⟩

/-- TREES_2:39 (Th39) — TrivialInfiniteTree-level n = { n |-> 0 }. -/
theorem th39 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    level TREES_1.TrivialInfiniteTree n = TARSKI.singleton (FINSEQ_2.constSeq n (∅ : TarskiSet.{u})) := by
  apply eq_of_mem; intro p
  rw [mem_level, TREES_1.mem_TrivialInfiniteTree, TARSKI.def1]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hlen⟩
    rw [FINSEQ_2.constSeq_len hk] at hlen
    rw [hlen]
  · rintro rfl
    exact ⟨⟨n, hn, rfl⟩, FINSEQ_2.constSeq_len hn (∅ : TarskiSet.{u})⟩

/-- TREES_2:40 (Th40) — The union of a c=-linear subset of PFuncs(X, Y) belongs to PFuncs(X, Y). -/
theorem th40 {X Y B : TarskiSet.{u}} (hB : B ⊆ PARTFUN1.PFuncs X Y) (hlin : ORDINAL1.isCLinear B) :
    TARSKI.union B ∈ PARTFUN1.PFuncs X Y := by
  have hfun : FUNCT_1.isFunction (TARSKI.union B) :=
    th34 (fun f hf => by
      obtain ⟨g, hg, rfl, _, _⟩ := (PARTFUN1.def3 X Y f).mp (hB f hf)
      exact hg) hlin
  refine (PARTFUN1.def3 X Y _).mpr ⟨TARSKI.union B, hfun, rfl, ?_, ?_⟩
  · intro x hx
    have hxy := (FUNCT_1.def2 (f := TARSKI.union B) (x := x)).1 hx
    obtain ⟨f, hxyf, hfB⟩ := (TARSKI.def4 B _).mp hxy
    obtain ⟨g, hg, rfl, hd, _⟩ := (PARTFUN1.def3 X Y f).mp (hB f hfB)
    exact hd x ((FUNCT_1.th1 hg.2).mp hxyf).1
  · intro y hy
    obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hy
    have hxy := (FUNCT_1.def2 (f := TARSKI.union B) (x := x)).1 hxd
    obtain ⟨f, hxyf, hfB⟩ := (TARSKI.def4 B _).mp hxy
    obtain ⟨g, hg, rfl, _, hr⟩ := (PARTFUN1.def3 X Y f).mp (hB f hfB)
    have ⟨hxg, heq⟩ := (FUNCT_1.th1 hg.2).mp hxyf
    exact hr _ ((FUNCT_1.def3 hg.2).mpr ⟨x, hxg, heq⟩)

end TREES_2
