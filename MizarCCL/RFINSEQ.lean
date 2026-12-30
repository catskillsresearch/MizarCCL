module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ORDINAL1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.PARTFUN1
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.NAT_D
public import MizarCCL.INT_1
public import MizarCCL.FINSET_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.WELLORD2
public import MizarCCL.VALUED_0
public import MizarCCL.VALUED_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3
public import MizarCCL.FINSEQ_4
public import MizarCCL.CLASSES1
public import MizarCCL.RVSUM_1
public import MizarCCL.SEQM_3

/-!
# RFINSEQ — Functions and Finite Sequences of Real Numbers

Mizar Mathematical Library article RFINSEQ (index 102).
Translates all 33 theorems (th1-th33, 0 canceled), the drop operation (def1),
MIM (def2), and the redefinition of non-increasing for finite sequences of REAL (def3),
plus cluster registrations.
-/

@[expose] public section

namespace RFINSEQ

open TarskiSet TARSKI

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local prefix:75 "-ᶜ" => XCMPLX_0.neg
local infixl:65 " -' " => XREAL_0.subPlus
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " ^ᶠ " => FINSEQ_1.concat

/-! ## Private helpers -/

private theorem eq_of_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem eq_of_mem {A B : TarskiSet.{u}} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  eq_of_sub (fun x hx => (h x).mp hx) (fun x hx => (h x).mpr hx)

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) := NUMBERS.zero_mem_NAT

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ :=
  eq_of_sub
    (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx))
    (fun x hx => by
      rcases (XBOOLE_0.def3 _ _ x).mp hx with h0 | h1
      · exact ((XBOOLE_0.empty_iff x).mp h0).elim
      · exact h1)

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  show (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.NAT
  rw [one_eq_succ_zero]
  exact (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1

private theorem nat_mem_NAT {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n ∈ NUMBERS.NAT :=
  (ORDINAL1.def12 n).mp hn

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  NUMBERS.NAT_sub_REAL n (nat_mem_NAT hn)

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XCMPLX_0.isComplex n :=
  XREAL_0.real_isComplex (nat_isReal hn)

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := nat_isReal zero_isNatural
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := nat_isReal one_isNatural

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one := by
  refine ⟨NAT_1.th2 one_isNatural, fun h0 => ?_⟩
  have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by rw [one_eq_succ_zero]; exact ORDINAL1.th6 ∅
  exact (XBOOLE_0.empty_iff ∅).mp (h0.symm ▸ hmem)

private theorem le_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb) (XREAL_0.real_isExtReal hc) h1 h2

private theorem le_antisymm_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb) h1 h2

private theorem le_or_lt_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) : a ≤ᵉ b ∨ b <ᵉ a := by
  rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb) with h | h
  · exact Or.inl h
  · by_cases heq : b = a
    · subst heq; exact Or.inl (XXREAL_0.le_refl (XREAL_0.real_isExtReal ha))
    · exact Or.inr ⟨h, heq⟩

private theorem not_lt_of_le_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (h : a ≤ᵉ b) : ¬ b <ᵉ a := fun hlt =>
  hlt.2 (le_antisymm_r hb ha hlt.1 h)

private theorem nat_succ_le_of_lt {n m : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hm : ORDINAL1.isNatural m) (h : n <ᵉ m) : (n +ᶜ FUNCT_3.one) ≤ᵉ m := by
  rcases le_or_lt_r (nat_isReal (NAT_1.add_isNatural hn one_isNatural)) (nat_isReal hm) with hle | hlt
  · exact hle
  · exact (not_lt_of_le_r (nat_isReal hm) (nat_isReal hn) ((NAT_1.th13 hm hn).mp hlt) h).elim

private theorem nat_one_le_of_ne_zero {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (h : n ≠ ∅) :
    FUNCT_3.one ≤ᵉ n := by
  rcases le_or_lt_r one_isReal (nat_isReal hn) with hle | hlt
  · exact hle
  · exact (h (NAT_1.th14 hn hlt)).elim

private theorem sub_isNatural {n k : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hk : ORDINAL1.isNatural k) (h : k ≤ᵉ n) : ORDINAL1.isNatural (n -ᶜ k) :=
  (ORDINAL1.def12 _).mpr (NAT_1.th21 hk hn h)

private theorem finite_card_isNatural {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X) :
    ORDINAL1.isNatural (CARD_1.card X) :=
  (ORDINAL1.def12 _).mpr (CARD_1.card_finite_mem_omega hX)

private theorem neg_zero_c : -ᶜ (∅ : TarskiSet.{u}) = ∅ :=
  XCMPLX_1.th3 (XREAL_0.real_isComplex zero_isReal) (XCMPLX_0.neg_isComplex (XREAL_0.real_isComplex zero_isReal))
    (XCMPLX_0.def6 (XREAL_0.real_isComplex zero_isReal)).symm

private theorem add_zero_c {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x) : x +ᶜ ∅ = x := by
  have h := XCMPLX_1.th17 hx hx
  have h0 : x -ᶜ x = ∅ := by rw [XCMPLX_0.def8]; exact XCMPLX_0.def6 hx
  rw [h0, XCMPLX_0.def8, neg_zero_c] at h
  exact h.symm

private theorem zero_add_c {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : (∅ : TarskiSet.{u}) +ᶜ x = x := by
  rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex zero_isReal) (XREAL_0.real_isComplex hx)]
  exact add_zero_c (XREAL_0.real_isComplex hx)

private theorem le_refl_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a ≤ᵉ a :=
  XXREAL_0.le_refl (XREAL_0.real_isExtReal ha)

private theorem lt_of_not_le {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (h : ¬ a ≤ᵉ b) : b <ᵉ a := by
  rcases le_or_lt_r ha hb with hle | hlt
  · exact (h hle).elim
  · exact hlt

private theorem le_of_not_lt {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (h : ¬ b <ᵉ a) : a ≤ᵉ b := by
  rcases le_or_lt_r ha hb with hle | hlt
  · exact hle
  · exact (h hlt).elim

/-- Membership in the domain of a finite sequence, with naturality. -/
private theorem dom_mem {p k : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hk : k ∈ RELAT_1.dom p) :
    ORDINAL1.isNatural k ∧ FUNCT_3.one ≤ᵉ k ∧ k ≤ᵉ FINSEQ_1.len p := by
  have hn := FINSEQ_3.th23 hp hk
  exact ⟨hn, ((FINSEQ_3.th25 hp hn).mp hk).1, ((FINSEQ_3.th25 hp hn).mp hk).2⟩

private theorem mem_dom_of {p k : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hk : ORDINAL1.isNatural k) (h1 : FUNCT_3.one ≤ᵉ k) (h2 : k ≤ᵉ FINSEQ_1.len p) :
    k ∈ RELAT_1.dom p :=
  (FINSEQ_3.th25 hp hk).mpr ⟨h1, h2⟩

private theorem one_le_succ {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FUNCT_3.one ≤ᵉ n +ᶜ FUNCT_3.one :=
  le_trans_r one_isReal (nat_isReal (NAT_1.add_isNatural zero_isNatural one_isNatural))
    (nat_isReal (NAT_1.add_isNatural hn one_isNatural))
    (by rw [zero_add_c one_isReal]; exact le_refl_r one_isReal)
    ((XREAL_1.th6 zero_isReal (nat_isReal hn) one_isReal).mp (NAT_1.th2 hn))

private theorem succ_le_succ {a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a)
    (hb : ORDINAL1.isNatural b) (h : a ≤ᵉ b) : a +ᶜ FUNCT_3.one ≤ᵉ b +ᶜ FUNCT_3.one :=
  (XREAL_1.th6 (nat_isReal ha) (nat_isReal hb) one_isReal).mp h

private theorem le_succ_self {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) :
    a ≤ᵉ a +ᶜ FUNCT_3.one :=
  NAT_1.th11 ha one_isNatural

private theorem sub_add_cancel {a b : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a)
    (hb : XCMPLX_0.isComplex b) : (a -ᶜ b) +ᶜ b = a :=
  (XCMPLX_1.th27 ha hb).symm

private theorem coim_finite {f x : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSET_1.isFinite (RELAT_1.Coim f x) :=
  FINSET_1.subset_isFinite
    (XBOOLE_1.th1 (RELAT_1.th132) ((FINSEQ_1.def3 hf) ▸ fun _ h => h))
    (FINSEQ_1.seg_isFinite (FINSEQ_1.len_isNatural hf))

private theorem coim_card_nat {f x : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    ORDINAL1.isNatural (CARD_1.card (RELAT_1.Coim f x)) :=
  finite_card_isNatural (coim_finite hf)

private theorem coim_card_concat {p q x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hq : FINSEQ_1.isFinSequence q) :
    CARD_1.card (RELAT_1.Coim (p ^ᶠ q) x) =
      CARD_1.card (RELAT_1.Coim p x) +ᶜ CARD_1.card (RELAT_1.Coim q x) :=
  FINSEQ_3.th57 hp hq

private theorem cancel_right {a b c : TarskiSet.{u}} (ha : ORDINAL1.isNatural a)
    (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h : a +ᶜ c = b +ᶜ c) : a = b :=
  XCMPLX_1.th2 (nat_isComplex ha) (nat_isComplex hb) (nat_isComplex hc) h

/-! ## Registration: Coim(f,x) is finite for a finite sequence -/

/-- Registration: for a finite sequence f, Coim(f,x) is finite. -/
theorem coim_isFinite {f x : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSET_1.isFinite (RELAT_1.Coim f x) :=
  coim_finite hf

/-! ## Fiberwise equipotence -/

/-- RFINSEQ:1 (Th1) — f,g fiberwise equipotent ↔ f^h, g^h fiberwise equipotent. -/
theorem th1 {f g h : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hg : FINSEQ_1.isFinSequence g) (hh : FINSEQ_1.isFinSequence h) :
    CLASSES1.areFiberwiseEquipotent f g ↔
      CLASSES1.areFiberwiseEquipotent (f ^ᶠ h) (g ^ᶠ h) := by
  constructor
  · intro hfg x
    rw [coim_card_concat hf hh, coim_card_concat hg hh, hfg x]
  · intro hfg x
    have e1 := coim_card_concat hf hh (x := x)
    have e2 := coim_card_concat hg hh (x := x)
    have h := hfg x
    rw [e1, e2] at h
    exact cancel_right (coim_card_nat hf) (coim_card_nat hg) (coim_card_nat hh) h

/-- RFINSEQ:2 (Th2) — f^g, g^f are fiberwise equipotent. -/
theorem th2 {f g : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hg : FINSEQ_1.isFinSequence g) :
    CLASSES1.areFiberwiseEquipotent (f ^ᶠ g) (g ^ᶠ f) := by
  intro y
  rw [coim_card_concat hf hg, coim_card_concat hg hf,
    XCMPLX_0.add_comm (nat_isComplex (coim_card_nat hf)) (nat_isComplex (coim_card_nat hg))]

/-- RFINSEQ:3 (Th3) — fiberwise equipotent finite sequences have equal length and domain. -/
theorem th3 {f g : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hg : FINSEQ_1.isFinSequence g) (hfg : CLASSES1.areFiberwiseEquipotent f g) :
    FINSEQ_1.len f = FINSEQ_1.len g ∧ RELAT_1.dom f = RELAT_1.dom g := by
  have hc := CLASSES1.th81 hf.1 hg.1 hfg
  rw [← FINSEQ_1.def3 hf, ← FINSEQ_1.def3 hg, FINSEQ_1.th57 (FINSEQ_1.len_isNatural hf),
    FINSEQ_1.th57 (FINSEQ_1.len_isNatural hg)] at hc
  exact ⟨hc, by rw [← FINSEQ_1.def3 hf, ← FINSEQ_1.def3 hg, hc]⟩

/-- RFINSEQ:4 (Th4) — fiberwise equipotent ↔ f = g * P for a permutation P of dom g. -/
theorem th4 {f g : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hg : FINSEQ_1.isFinSequence g) :
    CLASSES1.areFiberwiseEquipotent f g ↔
      ∃ P, FUNCT_2.isPermutation P (RELAT_1.dom g) ∧ f = RELAT_1.comp P g := by
  constructor
  · intro hfg
    have hdom := (th3 hf hg hfg).2
    obtain ⟨P, hP, heq⟩ := (CLASSES1.th80 hf.1 hg.1 hdom).mp hfg
    exact ⟨P, hdom ▸ hP, heq⟩
  · rintro ⟨P, hP, heq⟩
    have hrng : RELAT_1.rng P ⊆ RELAT_1.dom g := by
      exact hP.2.2 ▸ fun _ h => h
    have hdomP : RELAT_1.dom P = RELAT_1.dom g := by
      by_cases hE : RELAT_1.dom g = (∅ : TarskiSet.{u})
      · have hP0 : P = (∅ : TarskiSet.{u}) := hP.1.2.2 hE
        rw [hP0, RELAT_1.th38.1, hE]
      · exact FUNCT_2.functionOf_dom_eq hP.1 hE
    have hdomf : RELAT_1.dom f = RELAT_1.dom g := by
      rw [heq, RELAT_1.th27 hrng, hdomP]
    have hP' : FUNCT_2.isPermutation P (RELAT_1.dom f) := hdomf ▸ (hdomP ▸ hP)
    exact (CLASSES1.th80 hf.1 hg.1 hdomf).mpr ⟨P, hP', heq⟩

/-! ## Th5: restrictions of functions to finite sets -/

private theorem dom_restrict_subset (F X : TarskiSet.{u}) : RELAT_1.dom (RELAT_1.restrict F X) ⊆ X := by
  rw [RELAT_1.th61]; exact fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2

/-- RFINSEQ:5 (Th5) — for a function F and a finite set X, some finite sequence is
fiberwise equipotent to F|X. -/
theorem th5 {F X : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) (hX : FINSET_1.isFinite X) :
    ∃ f, FINSEQ_1.isFinSequence f ∧
      CLASSES1.areFiberwiseEquipotent (RELAT_1.restrict F X) f := by
  let g := RELAT_1.restrict F X
  have hg : FUNCT_1.isFunction g := FUNCT_1.restrict_isFunction hF
  have hDfin : FINSET_1.isFinite (RELAT_1.dom g) :=
    FINSET_1.subset_isFinite (dom_restrict_subset F X) hX
  obtain ⟨n, hn, hDn⟩ := CARD_1.th43 hDfin
  have hcard : CARD_1.card (RELAT_1.dom g) = n := by
    rw [(CARD_1.th5 _ _).mp hDn]
    exact CARD_1.card_of_cardinal (CARD_1.th37 ((ORDINAL1.def12 n).mp hn))
  have hSeg : TARSKI.are_equipotent (FINSEQ_1.Seg n) (RELAT_1.dom g) := by
    apply (CARD_1.th5 _ _).mpr
    rw [FINSEQ_1.th57 hn, hcard]
  obtain ⟨e, he, he11, hde, hre⟩ := (WELLORD2.are_equipotent_fun _ _).mp hSeg
  let f := RELAT_1.comp e g
  have hf : FUNCT_1.isFunction f := FUNCT_1.comp_isFunction he hg
  have hdomf : RELAT_1.dom f = FINSEQ_1.Seg n := by
    have : RELAT_1.rng e ⊆ RELAT_1.dom g := hre ▸ fun _ h => h
    rw [RELAT_1.th27 this, hde]
  have hfs : FINSEQ_1.isFinSequence f := ⟨hf, n, hn, hdomf⟩
  refine ⟨f, hfs, ?_⟩
  -- fiberwise: g and f via CLASSES1.th77 with H = e, but orientation
  have hfib : CLASSES1.areFiberwiseEquipotent f g :=
    (CLASSES1.th77 hf hg).mpr ⟨e, he, by rw [hdomf, hde], hre, he11, rfl⟩
  intro x
  exact (hfib x).symm


/-! ## Def1: the drop operation -/

theorem drop_exists (f n : TarskiSet.{u}) :
    ∃ p, FINSEQ_1.isFinSequence p ∧
      (n ≤ᵉ FINSEQ_1.len f ∧ FINSEQ_1.isFinSequence f ∧ ORDINAL1.isNatural n →
        FINSEQ_1.len p = FINSEQ_1.len f -ᶜ n ∧
          ∀ m, m ∈ RELAT_1.dom p → FUNCT_1.apply p m = FUNCT_1.apply f (m +ᶜ n)) ∧
      (¬ (n ≤ᵉ FINSEQ_1.len f ∧ FINSEQ_1.isFinSequence f ∧ ORDINAL1.isNatural n) →
        p = (∅ : TarskiSet.{u})) := by
  by_cases h : n ≤ᵉ FINSEQ_1.len f ∧ FINSEQ_1.isFinSequence f ∧ ORDINAL1.isNatural n
  · have hk : ORDINAL1.isNatural (FINSEQ_1.len f -ᶜ n) :=
      sub_isNatural (FINSEQ_1.len_isNatural h.2.1) h.2.2 h.1
    obtain ⟨p, hp, hlen, hval⟩ :=
      FINSEQ_1.sch_SeqLambda hk (fun m => FUNCT_1.apply f (m +ᶜ n))
    exact ⟨p, hp, fun _ => ⟨hlen, hval⟩, fun hn => (hn h).elim⟩
  · exact ⟨∅, FINSEQ_1.empty_isFinSequence, fun hh => (h hh).elim, fun _ => rfl⟩

/-- RFINSEQ:def 1 — drop f n: drop the first n terms of f if n ≤ len f, else {}. -/
noncomputable def drop (f n : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (drop_exists f n)

theorem drop_isFinSequence (f n : TarskiSet.{u}) : FINSEQ_1.isFinSequence (drop f n) :=
  (Classical.choose_spec (drop_exists f n)).1

/-- RFINSEQ:def 1, positive case. -/
theorem def1_pos {f n : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hn : ORDINAL1.isNatural n) (hle : n ≤ᵉ FINSEQ_1.len f) :
    FINSEQ_1.len (drop f n) = FINSEQ_1.len f -ᶜ n ∧
      ∀ m, m ∈ RELAT_1.dom (drop f n) →
        FUNCT_1.apply (drop f n) m = FUNCT_1.apply f (m +ᶜ n) :=
  (Classical.choose_spec (drop_exists f n)).2.1 ⟨hle, hf, hn⟩

/-- RFINSEQ:def 1, negative case. -/
theorem def1_neg {f n : TarskiSet.{u}}
    (h : ¬ (n ≤ᵉ FINSEQ_1.len f ∧ FINSEQ_1.isFinSequence f ∧ ORDINAL1.isNatural n)) :
    drop f n = (∅ : TarskiSet.{u}) :=
  (Classical.choose_spec (drop_exists f n)).2.2 h

theorem drop_eq_empty_of_lt {f n : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hn : ORDINAL1.isNatural n) (hlt : FINSEQ_1.len f <ᵉ n) :
    drop f n = (∅ : TarskiSet.{u}) :=
  def1_neg (fun h => not_lt_of_le_r (nat_isReal hn) (nat_isReal (FINSEQ_1.len_isNatural hf)) h.1 hlt)

/-- Redefinition: the drop of a finite sequence of D is a finite sequence of D. -/
theorem drop_isFinSequenceOf {D f n : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequenceOf D f)
    (hn : ORDINAL1.isNatural n) : FINSEQ_1.isFinSequenceOf D (drop f n) := by
  refine ⟨drop_isFinSequence f n, ?_⟩
  intro x hx
  by_cases hle : n ≤ᵉ FINSEQ_1.len f
  · obtain ⟨hlen, hval⟩ := def1_pos hf.1 hn hle
    obtain ⟨m, hm, hmd, hmx⟩ := FINSEQ_2.th10 (drop_isFinSequence f n) hx
    have hdm := dom_mem (drop_isFinSequence f n) hmd
    have hmn : ORDINAL1.isNatural (m +ᶜ n) := NAT_1.add_isNatural hm hn
    have h1 : FUNCT_3.one ≤ᵉ m +ᶜ n :=
      le_trans_r one_isReal (nat_isReal hm) (nat_isReal hmn) hdm.2.1 (NAT_1.th11 hm hn)
    have h2 : m +ᶜ n ≤ᵉ FINSEQ_1.len f := by
      have := (XREAL_1.th6 (nat_isReal hm) (nat_isReal (sub_isNatural (FINSEQ_1.len_isNatural hf.1) hn hle))
        (nat_isReal hn)).mp (by rw [← hlen]; exact hdm.2.2)
      rwa [sub_add_cancel (nat_isComplex (FINSEQ_1.len_isNatural hf.1)) (nat_isComplex hn)] at this
    have hmem := mem_dom_of hf.1 hmn h1 h2
    rw [← hmx, hval m hmd]
    exact hf.2 _ (FUNCT_1.th3 hf.1.1.2 hmem)
  · have hlt := lt_of_not_le (nat_isReal hn) (nat_isReal (FINSEQ_1.len_isNatural hf.1)) hle
    rw [drop_eq_empty_of_lt hf.1 hn hlt] at hx
    exact ((XBOOLE_0.empty_iff x).mp (RELAT_1.th38.2 ▸ hx)).elim

/-! ## Cuts -/

/-- RFINSEQ:Lm3 — len f ≤ n → f|n = f. -/
theorem lm3 {f n : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hn : ORDINAL1.isNatural n) (h : FINSEQ_1.len f ≤ᵉ n) : FINSEQ_1.cut f n = f := by
  unfold FINSEQ_1.cut
  apply RELAT_1.th68 hf.1.1
  rw [← FINSEQ_1.def3 hf]
  exact (FINSEQ_1.th5 (FINSEQ_1.len_isNatural hf) hn).mp h

private theorem cut_len_of_le {f n : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hn : ORDINAL1.isNatural n) (h : n ≤ᵉ FINSEQ_1.len f) :
    FINSEQ_1.len (FINSEQ_1.cut f n) = n :=
  FINSEQ_1.th59 hf hn h

/-- RFINSEQ:6 (Th6) — n ∈ dom f ∧ m ∈ Seg n → (f|n).m = f.m ∧ m ∈ dom f. -/
theorem th6 {f n m : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (hnd : n ∈ RELAT_1.dom f) (hms : m ∈ FINSEQ_1.Seg n) :
    FUNCT_1.apply (FINSEQ_1.cut f n) m = FUNCT_1.apply f m ∧ m ∈ RELAT_1.dom f := by
  have hnl := (dom_mem hf hnd).2.2
  have hsub : FINSEQ_1.Seg n ⊆ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf]; exact (FINSEQ_1.th5 hn (FINSEQ_1.len_isNatural hf)).mp hnl
  have hmd : m ∈ RELAT_1.dom f := hsub m hms
  refine ⟨?_, hmd⟩
  have hle := ((FINSEQ_1.th1 hm).mp hms).2
  exact FINSEQ_3.th112 hf hm hn hle

/-- RFINSEQ:7 (Th7) — len f = n+1 ∧ x = f.(n+1) → f = (f|n) ^ <*x*>. -/
theorem th7 {f n x : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hn : ORDINAL1.isNatural n) (hlen : FINSEQ_1.len f = n +ᶜ FUNCT_3.one)
    (hx : x = FUNCT_1.apply f (n +ᶜ FUNCT_3.one)) :
    f = FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq x := by
  have hn1 : ORDINAL1.isNatural (n +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hn one_isNatural
  have hnl : n ≤ᵉ FINSEQ_1.len f := hlen ▸ le_succ_self hn
  have hcut := FINSEQ_1.cut_isFinSequence hf hn
  have hlc : FINSEQ_1.len (FINSEQ_1.cut f n) = n := cut_len_of_le hf hn hnl
  have hs := FINSEQ_1.singletonSeq_isFinSequence x
  have hlr : FINSEQ_1.len (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq x) = FINSEQ_1.len f := by
    rw [FINSEQ_1.th22 hcut hs, hlc, FINSEQ_1.len_singletonSeq, hlen]
  symm
  apply FINSEQ_2.th9 (FINSEQ_1.concat_isFinSequence hcut hs) hf hlr
  intro m hm hmd
  have hmm := dom_mem (FINSEQ_1.concat_isFinSequence hcut hs) hmd
  have hmle : m ≤ᵉ n +ᶜ FUNCT_3.one := hlen ▸ hlr ▸ hmm.2.2
  by_cases hlast : m = n +ᶜ FUNCT_3.one
  · subst hlast
    have h42 := FINSEQ_1.th42 hcut x
    rw [hlc] at h42
    rw [h42, hx]
  · have hlt : m <ᵉ n +ᶜ FUNCT_3.one := ⟨hmle, hlast⟩
    have hmn : m ≤ᵉ n := (NAT_1.th13 hm hn).mp hlt
    have h1n : FUNCT_3.one ≤ᵉ n :=
      le_trans_r one_isReal (nat_isReal hm) (nat_isReal hn) hmm.2.1 hmn
    have hnd : n ∈ RELAT_1.dom f := mem_dom_of hf hn h1n hnl
    have hms : m ∈ FINSEQ_1.Seg n := (FINSEQ_1.th1 hm).mpr ⟨hmm.2.1, hmn⟩
    have hmdc : m ∈ RELAT_1.dom (FINSEQ_1.cut f n) := by
      rw [← FINSEQ_1.def3 hcut, hlc]; exact hms
    rw [(FINSEQ_1.def7 hcut hs).2.1 m hmdc]
    exact (th6 hf hn hm hnd hms).1


private theorem sub_add_nat {m n : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) : (m -ᶜ n) +ᶜ n = m :=
  (XCMPLX_1.th27 (nat_isComplex hm) (nat_isComplex hn)).symm

private theorem one_le_sub_of_lt {m n : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) (h : n <ᵉ m) : FUNCT_3.one ≤ᵉ m -ᶜ n := by
  have h1 := (XREAL_1.th9 (nat_isReal (NAT_1.add_isNatural hn one_isNatural)) (nat_isReal hm)
    (nat_isReal hn)).mp (nat_succ_le_of_lt hn hm h)
  have e : (n +ᶜ FUNCT_3.one) -ᶜ n = FUNCT_3.one := by
    rw [XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex one_isNatural)]
    exact (XCMPLX_1.th26 (nat_isComplex one_isNatural) (nat_isComplex hn)).symm
  rwa [e] at h1

private theorem sub_le_sub_right {a b c : TarskiSet.{u}} (ha : ORDINAL1.isNatural a)
    (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c) (h : a ≤ᵉ b) : a -ᶜ c ≤ᵉ b -ᶜ c :=
  (XREAL_1.th9 (nat_isReal ha) (nat_isReal hb) (nat_isReal hc)).mp h

/-- RFINSEQ:8 (Th8) — (f|n) ^ (f /^ n) = f. -/
theorem th8 {f n : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hn : ORDINAL1.isNatural n) :
    FINSEQ_1.cut f n ^ᶠ drop f n = f := by
  have hcut := FINSEQ_1.cut_isFinSequence hf hn
  have hdrop := drop_isFinSequence f n
  by_cases hle : n ≤ᵉ FINSEQ_1.len f
  · obtain ⟨hld, hval⟩ := def1_pos hf hn hle
    have hlc : FINSEQ_1.len (FINSEQ_1.cut f n) = n := cut_len_of_le hf hn hle
    have hlf := FINSEQ_1.len_isNatural hf
    have hcat := FINSEQ_1.concat_isFinSequence hcut hdrop
    have hlen : FINSEQ_1.len (FINSEQ_1.cut f n ^ᶠ drop f n) = FINSEQ_1.len f := by
      rw [FINSEQ_1.th22 hcut hdrop, hlc, hld, XCMPLX_0.add_comm (nat_isComplex hn)
        (nat_isComplex (sub_isNatural hlf hn hle))]
      exact sub_add_nat hlf hn
    apply FINSEQ_2.th9 hcat hf hlen
    intro m hm hmd
    have hmm := dom_mem hcat hmd
    have hmlef : m ≤ᵉ FINSEQ_1.len f := by rw [← hlen]; exact hmm.2.2
    by_cases hmn : m ≤ᵉ n
    · have h1n : FUNCT_3.one ≤ᵉ n :=
        le_trans_r one_isReal (nat_isReal hm) (nat_isReal hn) hmm.2.1 hmn
      have hnd : n ∈ RELAT_1.dom f := mem_dom_of hf hn h1n hle
      have hms : m ∈ FINSEQ_1.Seg n := (FINSEQ_1.th1 hm).mpr ⟨hmm.2.1, hmn⟩
      have hmdc : m ∈ RELAT_1.dom (FINSEQ_1.cut f n) := by
        rw [← FINSEQ_1.def3 hcut, hlc]; exact hms
      rw [(FINSEQ_1.def7 hcut hdrop).2.1 m hmdc]
      exact (th6 hf hn hm hnd hms).1
    · have hlt : n <ᵉ m := lt_of_not_le (nat_isReal hm) (nat_isReal hn) hmn
      have hk : ORDINAL1.isNatural (m -ᶜ n) := sub_isNatural hm hn hlt.1
      have hkn : (m -ᶜ n) +ᶜ n = m := sub_add_nat hm hn
      have h1k : FUNCT_3.one ≤ᵉ m -ᶜ n := one_le_sub_of_lt hm hn hlt
      have hklen : m -ᶜ n ≤ᵉ FINSEQ_1.len (drop f n) := by
        rw [hld]; exact sub_le_sub_right hm hlf hn hmlef
      have hkd : m -ᶜ n ∈ RELAT_1.dom (drop f n) := mem_dom_of hdrop hk h1k hklen
      have hgt : FINSEQ_1.len (FINSEQ_1.cut f n) <ᵉ m := by rw [hlc]; exact hlt
      have hmcat : m ≤ᵉ FINSEQ_1.len (FINSEQ_1.cut f n ^ᶠ drop f n) := by rw [hlen]; exact hmlef
      rw [FINSEQ_1.th24 hcut hdrop hm hgt hmcat, hlc, hval _ hkd, hkn]
  · have hlt : FINSEQ_1.len f <ᵉ n := lt_of_not_le (nat_isReal hn) (nat_isReal (FINSEQ_1.len_isNatural hf)) hle
    rw [drop_eq_empty_of_lt hf hn hlt, (FINSEQ_1.th34 hcut).1, lm3 hf hn hlt.1]

/-! ## Th9: sums of fiberwise equipotent real sequences -/

private theorem concat_isFinSequenceOf {D p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D q) :
    FINSEQ_1.isFinSequenceOf D (p ^ᶠ q) :=
  ⟨FINSEQ_1.concat_isFinSequence hp.1 hq.1, fun y hy => by
    rw [FINSEQ_1.th31 hp.1 hq.1] at hy
    rcases (XBOOLE_0.def3 _ _ y).mp hy with h1 | h2
    · exact hp.2 y h1
    · exact hq.2 y h2⟩

private theorem eq_empty_of_len_zero {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hlen : FINSEQ_1.len p = ∅) : p = (∅ : TarskiSet.{u}) :=
  Classical.byContradiction fun hne => by
    have h1 : FUNCT_3.one ≤ᵉ FINSEQ_1.len p := (FINSEQ_1.th20 hp).mp hne
    rw [hlen] at h1
    exact zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal (NAT_1.th2 one_isNatural) h1)

private theorem apply_isReal {R k : TarskiSet.{u}} (hR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R)
    (hk : k ∈ RELAT_1.dom R) : XREAL_0.isReal (FUNCT_1.apply R k) :=
  (XREAL_0.def1 _).mpr (hR.2 _ (FUNCT_1.th3 hR.1.1.2 hk))

private theorem singleton_isFinSequenceOf_REAL {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL (FINSEQ_1.singletonSeq x) :=
  FINSEQ_1.th74 ((XREAL_0.def1 x).mp hx)

private theorem pred_succ {m : TarskiSet.{u}} (hm : ORDINAL1.isNatural m) (h1 : FUNCT_3.one ≤ᵉ m) :
    ORDINAL1.isNatural (m -ᶜ FUNCT_3.one) ∧ (m -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = m :=
  ⟨sub_isNatural hm one_isNatural h1, sub_add_nat hm one_isNatural⟩

private theorem cut_cut {f a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (h : a ≤ᵉ b) : FINSEQ_1.cut (FINSEQ_1.cut f b) a = FINSEQ_1.cut f a := by
  unfold FINSEQ_1.cut
  rw [RELAT_1.th71]
  congr 1
  rw [XBOOLE_0.inter_comm]
  exact XBOOLE_1.th28 ((FINSEQ_1.th5 ha hb).mp h)

/-- RFINSEQ:9 (Th9) — fiberwise equipotent finite sequences of REAL have equal Sum. -/
theorem th9 {R1 R2 : TarskiSet.{u}} (hR1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R1)
    (hR2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R2)
    (h : CLASSES1.areFiberwiseEquipotent R1 R2) :
    RVSUM_1.Sum R1 = RVSUM_1.Sum R2 := by
  have key : ∀ n, ORDINAL1.isNatural n →
      ∀ f g, FINSEQ_1.isFinSequenceOf NUMBERS.REAL f → FINSEQ_1.isFinSequenceOf NUMBERS.REAL g →
        CLASSES1.areFiberwiseEquipotent f g → FINSEQ_1.len f = n →
        RVSUM_1.Sum f = RVSUM_1.Sum g := by
    apply NAT_1.sch_NatInd
    · intro f g hf hg hfg hlen
      have hgl : FINSEQ_1.len g = ∅ := by rw [← (th3 hf.1 hg.1 hfg).1, hlen]
      rw [eq_empty_of_len_zero hf.1 hlen, eq_empty_of_len_zero hg.1 hgl]
    · intro n hn ih f g hf hg hfg hlen
      have hn1 : ORDINAL1.isNatural (n +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hn one_isNatural
      let a := FUNCT_1.apply f (n +ᶜ FUNCT_3.one)
      have hlast : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom f :=
        mem_dom_of hf.1 hn1 (one_le_succ hn) (by rw [hlen]; exact le_refl_r (nat_isReal hn1))
      have ha : XREAL_0.isReal a := apply_isReal hf hlast
      have hrng : RELAT_1.rng f = RELAT_1.rng g := CLASSES1.th75 hf.1.1 hg.1.1 hfg
      have hag : a ∈ RELAT_1.rng g := hrng ▸ FUNCT_1.th3 hf.1.1.2 hlast
      obtain ⟨m, hm, hmd, hma⟩ := FINSEQ_2.th10 hg.1 hag
      have hmm := dom_mem hg.1 hmd
      have hgl : FINSEQ_1.len g = n +ᶜ FUNCT_3.one := by rw [← (th3 hf.1 hg.1 hfg).1, hlen]
      obtain ⟨hm1n, hm1s⟩ := pred_succ hm hmm.2.1
      let gm := FINSEQ_1.cut g m
      let gg := drop g m
      have hgm : FINSEQ_1.isFinSequence gm := FINSEQ_1.cut_isFinSequence hg.1 hm
      have hgg : FINSEQ_1.isFinSequence gg := drop_isFinSequence g m
      have hgmR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL gm := FINSEQ_1.cut_isFinSequenceOf hg hm
      have hggR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL gg := drop_isFinSequenceOf hg hm
      have hlgm : FINSEQ_1.len gm = m := cut_len_of_le hg.1 hm hmm.2.2
      have hm1m : m -ᶜ FUNCT_3.one ≤ᵉ m := by
        have := NAT_1.th11 hm1n one_isNatural
        rwa [hm1s] at this
      let gm1 := FINSEQ_1.cut g (m -ᶜ FUNCT_3.one)
      have hgm1 : FINSEQ_1.isFinSequence gm1 := FINSEQ_1.cut_isFinSequence hg.1 hm1n
      have hgm1R : FINSEQ_1.isFinSequenceOf NUMBERS.REAL gm1 := FINSEQ_1.cut_isFinSequenceOf hg hm1n
      have hcutgm : FINSEQ_1.cut gm (m -ᶜ FUNCT_3.one) = gm1 := cut_cut hm1n hm hm1m
      have hms : m ∈ FINSEQ_1.Seg m := (FINSEQ_1.th1 hm).mpr ⟨hmm.2.1, le_refl_r (nat_isReal hm)⟩
      have hgmval : FUNCT_1.apply gm m = a := ((th6 hg.1 hm hm hmd hms).1).trans hma
      have hgmsplit : gm = FINSEQ_1.cut gm (m -ᶜ FUNCT_3.one) ^ᶠ FINSEQ_1.singletonSeq a :=
        th7 hgm hm1n (by rw [hlgm, hm1s]) (by rw [hm1s]; exact hgmval.symm)
      rw [hcutgm] at hgmsplit
      have hgsplit : g = gm ^ᶠ gg := (th8 hg.1 hm).symm
      let fn := FINSEQ_1.cut f n
      have hfn : FINSEQ_1.isFinSequence fn := FINSEQ_1.cut_isFinSequence hf.1 hn
      have hfnR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL fn := FINSEQ_1.cut_isFinSequenceOf hf hn
      have hnl : n ≤ᵉ FINSEQ_1.len f := hlen ▸ le_succ_self hn
      have hlfn : FINSEQ_1.len fn = n := cut_len_of_le hf.1 hn hnl
      have hfsplit : f = fn ^ᶠ FINSEQ_1.singletonSeq a := th7 hf.1 hn hlen rfl
      have hsR := singleton_isFinSequenceOf_REAL ha
      have hs := FINSEQ_1.singletonSeq_isFinSequence a
      -- fiberwise fn and gm1 ^ gg
      have hfib : CLASSES1.areFiberwiseEquipotent fn (gm1 ^ᶠ gg) := by
        intro x
        have e0 := hfg x
        have lhs : CARD_1.card (RELAT_1.Coim f x) =
            CARD_1.card (RELAT_1.Coim fn x) +ᶜ CARD_1.card (RELAT_1.Coim (FINSEQ_1.singletonSeq a) x) := by
          conv => lhs; rw [hfsplit]
          exact coim_card_concat hfn hs
        have rhs : CARD_1.card (RELAT_1.Coim g x) =
            (CARD_1.card (RELAT_1.Coim gm1 x) +ᶜ CARD_1.card (RELAT_1.Coim (FINSEQ_1.singletonSeq a) x)) +ᶜ
              CARD_1.card (RELAT_1.Coim gg x) := by
          conv => lhs; rw [hgsplit, hgmsplit]
          rw [show gm1 ^ᶠ FINSEQ_1.singletonSeq a ^ᶠ gg = gm1 ^ᶠ (FINSEQ_1.singletonSeq a ^ᶠ gg) from
            FINSEQ_1.th32 hgm1 hs hgg]
          rw [coim_card_concat hgm1 (FINSEQ_1.concat_isFinSequence hs hgg),
            coim_card_concat hs hgg]
          exact (XCMPLX_1.th1 (nat_isComplex (coim_card_nat hgm1 (x := x)))
            (nat_isComplex (coim_card_nat hs (x := x)))
            (nat_isComplex (coim_card_nat hgg (x := x))))
        rw [lhs, rhs] at e0
        have hmid : CARD_1.card (RELAT_1.Coim (gm1 ^ᶠ gg) x) =
            CARD_1.card (RELAT_1.Coim gm1 x) +ᶜ CARD_1.card (RELAT_1.Coim gg x) :=
          coim_card_concat hgm1 hgg
        rw [hmid]
        have c1 := coim_card_nat hfn (x := x)
        have c2 := coim_card_nat hgm1 (x := x)
        have c3 := coim_card_nat hgg (x := x)
        have cs := coim_card_nat hs (x := x)
        apply cancel_right c1 (NAT_1.add_isNatural c2 c3) cs
        rw [e0]
        -- (c2 + cs) + c3 = (c2 + c3) + cs
        rw [← XCMPLX_1.th1 (nat_isComplex c2) (nat_isComplex cs) (nat_isComplex c3),
          XCMPLX_0.add_comm (nat_isComplex cs) (nat_isComplex c3),
          ← XCMPLX_1.th1 (nat_isComplex c2) (nat_isComplex c3) (nat_isComplex cs)]
      have hsum := ih fn (gm1 ^ᶠ gg) hfnR (concat_isFinSequenceOf hgm1R hggR) hfib hlfn
      have hgmR' : FINSEQ_1.isFinSequenceOf NUMBERS.REAL gm := hgmR
      calc RVSUM_1.Sum f
          = RVSUM_1.Sum fn +ᶜ RVSUM_1.Sum (FINSEQ_1.singletonSeq a) := by
            conv => lhs; rw [hfsplit]
            exact RVSUM_1.th75 hfnR hsR
        _ = RVSUM_1.Sum (gm1 ^ᶠ gg) +ᶜ RVSUM_1.Sum (FINSEQ_1.singletonSeq a) := by rw [hsum]
        _ = (RVSUM_1.Sum gm1 +ᶜ RVSUM_1.Sum gg) +ᶜ RVSUM_1.Sum (FINSEQ_1.singletonSeq a) := by
            rw [RVSUM_1.th75 hgm1R hggR]
        _ = (RVSUM_1.Sum gm1 +ᶜ RVSUM_1.Sum (FINSEQ_1.singletonSeq a)) +ᶜ RVSUM_1.Sum gg := by
            have c1 := XREAL_0.real_isComplex (RVSUM_1.Sum_isReal hgm1R)
            have c2 := XREAL_0.real_isComplex (RVSUM_1.Sum_isReal hggR)
            have c3 := XREAL_0.real_isComplex (RVSUM_1.Sum_isReal hsR)
            rw [← XCMPLX_1.th1 c1 c2 c3, XCMPLX_0.add_comm c2 c3, XCMPLX_1.th1 c1 c3 c2]
        _ = RVSUM_1.Sum gm +ᶜ RVSUM_1.Sum gg := by
            rw [← RVSUM_1.th75 hgm1R hsR, ← hgmsplit]
        _ = RVSUM_1.Sum g := by
            rw [← RVSUM_1.th75 hgmR' hggR, ← hgsplit]
  exact key _ (FINSEQ_1.len_isNatural hR1.1) R1 R2 hR1 hR2 h rfl


/-! ## Def2: MIM -/

open Classical in
noncomputable def mimVal (R m : TarskiSet.{u}) : TarskiSet.{u} :=
  if m = FINSEQ_1.len R then FUNCT_1.apply R (FINSEQ_1.len R)
  else FUNCT_1.apply R m -ᶜ FUNCT_1.apply R (m +ᶜ FUNCT_3.one)

theorem mim_exists (R : TarskiSet.{u}) :
    ∃ p, FINSEQ_1.isFinSequence p ∧
      (FINSEQ_1.isFinSequence R → FINSEQ_1.len p = FINSEQ_1.len R ∧
        ∀ m, m ∈ RELAT_1.dom p → FUNCT_1.apply p m = mimVal R m) ∧
      (¬ FINSEQ_1.isFinSequence R → p = (∅ : TarskiSet.{u})) := by
  by_cases hR : FINSEQ_1.isFinSequence R
  · obtain ⟨p, hp, hlen, hval⟩ := FINSEQ_1.sch_SeqLambda (FINSEQ_1.len_isNatural hR) (mimVal R)
    exact ⟨p, hp, fun _ => ⟨hlen, hval⟩, fun hn => (hn hR).elim⟩
  · exact ⟨∅, FINSEQ_1.empty_isFinSequence, fun h => (hR h).elim, fun _ => rfl⟩

/-- RFINSEQ:def 2 — MIM(R): same length, last term R.(len R), and
MIM(R).n = R.n - R.(n+1) for 1 ≤ n ≤ len R - 1. -/
noncomputable def MIM (R : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (mim_exists R)

theorem MIM_isFinSequence (R : TarskiSet.{u}) : FINSEQ_1.isFinSequence (MIM R) :=
  (Classical.choose_spec (mim_exists R)).1

theorem MIM_len {R : TarskiSet.{u}} (hR : FINSEQ_1.isFinSequence R) :
    FINSEQ_1.len (MIM R) = FINSEQ_1.len R :=
  ((Classical.choose_spec (mim_exists R)).2.1 hR).1

theorem MIM_apply {R m : TarskiSet.{u}} (hR : FINSEQ_1.isFinSequence R)
    (hm : m ∈ RELAT_1.dom (MIM R)) :
    FUNCT_1.apply (MIM R) m = mimVal R m :=
  ((Classical.choose_spec (mim_exists R)).2.1 hR).2 m hm

private theorem lt_succ_self {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n <ᵉ n +ᶜ FUNCT_3.one :=
  XREAL_1.th29 one_isReal (nat_isReal hn) zero_lt_one

/-- RFINSEQ:def 2, last term. -/
theorem def2_last {R : TarskiSet.{u}} (hR : FINSEQ_1.isFinSequence R)
    (hne : FINSEQ_1.len R ≠ (∅ : TarskiSet.{u})) :
    FUNCT_1.apply (MIM R) (FINSEQ_1.len (MIM R)) = FUNCT_1.apply R (FINSEQ_1.len R) := by
  have hl := FINSEQ_1.len_isNatural hR
  have hmem : FINSEQ_1.len R ∈ RELAT_1.dom (MIM R) :=
    mem_dom_of (MIM_isFinSequence R) hl (nat_one_le_of_ne_zero hl hne)
      (by rw [MIM_len hR]; exact le_refl_r (nat_isReal hl))
  rw [MIM_len hR, MIM_apply hR hmem]
  unfold mimVal
  rw [ite_eq_left rfl]

/-- RFINSEQ:def 2, earlier terms. -/
theorem def2_apply {R m : TarskiSet.{u}} (hR : FINSEQ_1.isFinSequence R)
    (hm : ORDINAL1.isNatural m) (h1 : FUNCT_3.one ≤ᵉ m)
    (h2 : m ≤ᵉ FINSEQ_1.len (MIM R) -ᶜ FUNCT_3.one) :
    FUNCT_1.apply (MIM R) m = FUNCT_1.apply R m -ᶜ FUNCT_1.apply R (m +ᶜ FUNCT_3.one) := by
  have hl := FINSEQ_1.len_isNatural hR
  rw [MIM_len hR] at h2
  have hlne : FINSEQ_1.len R ≠ (∅ : TarskiSet.{u}) := by
    intro h0
    have hsub0 : FINSEQ_1.len R -ᶜ FUNCT_3.one ≤ᵉ (∅ : TarskiSet.{u}) := by
      rw [h0]
      exact XREAL_1.th47 zero_isReal one_isReal (NAT_1.th2 one_isNatural)
    have hm0 : m ≤ᵉ (∅ : TarskiSet.{u}) :=
      le_trans_r (nat_isReal hm) (XREAL_0.sub_isReal (nat_isReal hl) one_isReal) zero_isReal h2 hsub0
    have h10 : FUNCT_3.one ≤ᵉ (∅ : TarskiSet.{u}) :=
      le_trans_r one_isReal (nat_isReal hm) zero_isReal h1 hm0
    exact zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal (NAT_1.th2 one_isNatural) h10)
  have h1l : FUNCT_3.one ≤ᵉ FINSEQ_1.len R := nat_one_le_of_ne_zero hl hlne
  have hml : m +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len R := by
    have := (XREAL_1.th6 (nat_isReal hm)
      (nat_isReal (sub_isNatural hl one_isNatural h1l)) one_isReal).mp h2
    rwa [sub_add_nat hl one_isNatural] at this
  have hmd : m ∈ RELAT_1.dom (MIM R) :=
    mem_dom_of (MIM_isFinSequence R) hm h1 (by
      rw [MIM_len hR]
      exact le_trans_r (nat_isReal hm) (nat_isReal (NAT_1.add_isNatural hm one_isNatural))
        (nat_isReal hl) (le_succ_self hm) hml)
  rw [MIM_apply hR hmd]
  unfold mimVal
  have hne : m ≠ FINSEQ_1.len R := by
    intro he
    rw [he] at hml
    exact (lt_succ_self hl).2 (le_antisymm_r (nat_isReal hl)
      (nat_isReal (NAT_1.add_isNatural hl one_isNatural)) (le_succ_self hl) hml)
  rw [ite_eq_right hne]

private theorem dom_MIM_eq {R : TarskiSet.{u}} (hR : FINSEQ_1.isFinSequence R) :
    RELAT_1.dom (MIM R) = RELAT_1.dom R := by
  rw [← FINSEQ_1.def3 (MIM_isFinSequence R), ← FINSEQ_1.def3 hR, MIM_len hR]

/-- Redefinition: MIM of a finite sequence of REAL is a finite sequence of REAL. -/
theorem MIM_isFinSequenceOf_REAL {R : TarskiSet.{u}} (hR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL (MIM R) := by
  refine ⟨MIM_isFinSequence R, ?_⟩
  intro y hy
  obtain ⟨m, hm, hmd, hmy⟩ := FINSEQ_2.th10 (MIM_isFinSequence R) hy
  have hmm := dom_mem (MIM_isFinSequence R) hmd
  have hmR : m ∈ RELAT_1.dom R := (dom_MIM_eq hR.1) ▸ hmd
  rw [← hmy, MIM_apply hR.1 hmd]
  unfold mimVal
  by_cases hlast : m = FINSEQ_1.len R
  · rw [ite_eq_left hlast]
    exact hR.2 _ (FUNCT_1.th3 hR.1.1.2 (hlast ▸ hmR))
  · rw [ite_eq_right hlast]
    have hlt : m <ᵉ FINSEQ_1.len R := ⟨by rw [← MIM_len hR.1]; exact hmm.2.2, hlast⟩
    have hm1 : m +ᶜ FUNCT_3.one ∈ RELAT_1.dom R :=
      mem_dom_of hR.1 (NAT_1.add_isNatural hm one_isNatural)
        (le_trans_r one_isReal (nat_isReal hm)
          (nat_isReal (NAT_1.add_isNatural hm one_isNatural)) hmm.2.1 (le_succ_self hm))
        (nat_succ_le_of_lt hm (FINSEQ_1.len_isNatural hR.1) hlt)
    exact XREAL_0.sub_isReal (apply_isReal hR hmR) (apply_isReal hR hm1)

private theorem le_sub_one_of_lt {m l : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hl : ORDINAL1.isNatural l) (h : m <ᵉ l) :
    m ≤ᵉ l -ᶜ FUNCT_3.one := by
  have := sub_le_sub_right (NAT_1.add_isNatural hm one_isNatural) hl one_isNatural
    (nat_succ_le_of_lt hm hl h)
  rwa [show (m +ᶜ FUNCT_3.one) -ᶜ FUNCT_3.one = m from
    (XCMPLX_1.th26 (nat_isComplex hm) (nat_isComplex one_isNatural)).symm] at this


private theorem num2_eq : (CARD_1.num2 : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
  show ORDINAL1.succ CARD_1.num1 = _
  rw [show (CARD_1.num1 : TarskiSet.{u}) = FUNCT_3.one from one_eq_succ_zero.symm,
    NAT_1.th38 one_isNatural]

private theorem num2_isNatural : ORDINAL1.isNatural (CARD_1.num2 : TarskiSet.{u}) := by
  rw [num2_eq]; exact NAT_1.add_isNatural one_isNatural one_isNatural

private theorem len_pairSeq (x y : TarskiSet.{u}) :
    FINSEQ_1.len (FINSEQ_1.pairSeq x y) = CARD_1.num2 :=
  ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x y)).mp rfl).1

private theorem pairSeq_apply_one (x y : TarskiSet.{u}) :
    FUNCT_1.apply (FINSEQ_1.pairSeq x y) FUNCT_3.one = x :=
  ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x y)).mp rfl).2.1

private theorem pairSeq_apply_two (x y : TarskiSet.{u}) :
    FUNCT_1.apply (FINSEQ_1.pairSeq x y) CARD_1.num2 = y :=
  ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x y)).mp rfl).2.2

/-- Value of MIM at an index strictly below the length. -/
private theorem MIM_apply_of_lt {R m : TarskiSet.{u}} (hR : FINSEQ_1.isFinSequence R)
    (hm : ORDINAL1.isNatural m) (h1 : FUNCT_3.one ≤ᵉ m) (hlt : m <ᵉ FINSEQ_1.len R) :
    FUNCT_1.apply (MIM R) m = FUNCT_1.apply R m -ᶜ FUNCT_1.apply R (m +ᶜ FUNCT_3.one) :=
  def2_apply hR hm h1 (by rw [MIM_len hR]; exact le_sub_one_of_lt hm (FINSEQ_1.len_isNatural hR) hlt)

/-- Value of MIM at the last index, when the length is positive. -/
private theorem MIM_apply_last {R : TarskiSet.{u}} (hR : FINSEQ_1.isFinSequence R)
    (hne : FINSEQ_1.len R ≠ (∅ : TarskiSet.{u})) :
    FUNCT_1.apply (MIM R) (FINSEQ_1.len R) = FUNCT_1.apply R (FINSEQ_1.len R) := by
  have := def2_last hR hne
  rwa [MIM_len hR] at this

private theorem len_pos_of_succ {l n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h : l = n +ᶜ FUNCT_3.one) : l ≠ (∅ : TarskiSet.{u}) := by
  intro h0
  have h1 : FUNCT_3.one ≤ᵉ l := h ▸ one_le_succ hn
  rw [h0] at h1
  exact zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal (NAT_1.th2 one_isNatural) h1)

private theorem n2_eq {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n +ᶜ CARD_1.num2 = (n +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
  rw [num2_eq, XCMPLX_1.th1 (nat_isComplex hn) (nat_isComplex one_isNatural) (nat_isComplex one_isNatural)]

private theorem n_le_n2 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n ≤ᵉ n +ᶜ CARD_1.num2 := by
  rw [n2_eq hn]
  exact le_trans_r (nat_isReal hn) (nat_isReal (NAT_1.add_isNatural hn one_isNatural))
    (nat_isReal (NAT_1.add_isNatural (NAT_1.add_isNatural hn one_isNatural) one_isNatural))
    (le_succ_self hn) (le_succ_self (NAT_1.add_isNatural hn one_isNatural))

private theorem n1_le_n2 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n +ᶜ FUNCT_3.one ≤ᵉ n +ᶜ CARD_1.num2 := by
  rw [n2_eq hn]
  exact le_succ_self (NAT_1.add_isNatural hn one_isNatural)

/-- RFINSEQ:10 (Th10) — len R = n+2 ∧ R.(n+1) = r → MIM(R|(n+1)) = MIM(R)|n ^ <*r*>. -/
theorem th10 {R r n : TarskiSet.{u}} (hR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R)
    (hn : ORDINAL1.isNatural n) (hlen : FINSEQ_1.len R = n +ᶜ CARD_1.num2)
    (hr : FUNCT_1.apply R (n +ᶜ FUNCT_3.one) = r) :
    MIM (FINSEQ_1.cut R (n +ᶜ FUNCT_3.one)) =
      FINSEQ_1.cut (MIM R) n ^ᶠ FINSEQ_1.singletonSeq r := by
  have hn1 : ORDINAL1.isNatural (n +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hn one_isNatural
  have hn2 : ORDINAL1.isNatural (n +ᶜ CARD_1.num2) := NAT_1.add_isNatural hn num2_isNatural
  have hRs := hR.1
  have hf1R : FINSEQ_1.isFinSequenceOf NUMBERS.REAL (FINSEQ_1.cut R (n +ᶜ FUNCT_3.one)) :=
    FINSEQ_1.cut_isFinSequenceOf hR hn1
  have hf1 := hf1R.1
  have hlf1 : FINSEQ_1.len (FINSEQ_1.cut R (n +ᶜ FUNCT_3.one)) = n +ᶜ FUNCT_3.one :=
    cut_len_of_le hRs hn1 (hlen ▸ n1_le_n2 hn)
  have hm1 := MIM_isFinSequence (FINSEQ_1.cut R (n +ᶜ FUNCT_3.one))
  have hlm1 : FINSEQ_1.len (MIM (FINSEQ_1.cut R (n +ᶜ FUNCT_3.one))) = n +ᶜ FUNCT_3.one := by
    rw [MIM_len hf1, hlf1]
  have hmf := MIM_isFinSequence R
  have hlmf : FINSEQ_1.len (MIM R) = n +ᶜ CARD_1.num2 := by rw [MIM_len hRs, hlen]
  have hfn := FINSEQ_1.cut_isFinSequence hmf hn
  have hlfn : FINSEQ_1.len (FINSEQ_1.cut (MIM R) n) = n :=
    cut_len_of_le hmf hn (hlmf ▸ n_le_n2 hn)
  have hs := FINSEQ_1.singletonSeq_isFinSequence r
  have hrhs : FINSEQ_1.isFinSequence (FINSEQ_1.cut (MIM R) n ^ᶠ FINSEQ_1.singletonSeq r) :=
    FINSEQ_1.concat_isFinSequence hfn hs
  have hlrhs : FINSEQ_1.len (FINSEQ_1.cut (MIM R) n ^ᶠ FINSEQ_1.singletonSeq r) = n +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hfn hs, hlfn, FINSEQ_1.len_singletonSeq]
  -- last value of f1
  have hn1d : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom R :=
    mem_dom_of hRs hn1 (one_le_succ hn) (hlen ▸ n1_le_n2 hn)
  have hn1s : n +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg (n +ᶜ FUNCT_3.one) :=
    (FINSEQ_1.th1 hn1).mpr ⟨one_le_succ hn, le_refl_r (nat_isReal hn1)⟩
  have hf1last : FUNCT_1.apply (FINSEQ_1.cut R (n +ᶜ FUNCT_3.one)) (n +ᶜ FUNCT_3.one) = r :=
    ((th6 hRs hn1 hn1 hn1d hn1s).1).trans hr
  apply FINSEQ_2.th9 hm1 hrhs (hlm1.trans hlrhs.symm)
  intro m hm hmd
  have hmm := dom_mem hm1 hmd
  have hmle : m ≤ᵉ n +ᶜ FUNCT_3.one := hlm1 ▸ hmm.2.2
  by_cases hlast : m = n +ᶜ FUNCT_3.one
  · subst hlast
    have h42 := FINSEQ_1.th42 hfn r
    rw [hlfn] at h42
    rw [h42]
    have := MIM_apply_last hf1 (len_pos_of_succ hn hlf1)
    rw [hlf1] at this
    rw [this, hf1last]
  · have hlt : m <ᵉ n +ᶜ FUNCT_3.one := ⟨hmle, hlast⟩
    have hmn : m ≤ᵉ n := (NAT_1.th13 hm hn).mp hlt
    have hms : m ∈ FINSEQ_1.Seg n := (FINSEQ_1.th1 hm).mpr ⟨hmm.2.1, hmn⟩
    have h1n : FUNCT_3.one ≤ᵉ n :=
      le_trans_r one_isReal (nat_isReal hm) (nat_isReal hn) hmm.2.1 hmn
    have hnd : n ∈ RELAT_1.dom (MIM R) :=
      mem_dom_of hmf hn h1n (hlmf ▸ n_le_n2 hn)
    have hmdfn : m ∈ RELAT_1.dom (FINSEQ_1.cut (MIM R) n) := by
      rw [← FINSEQ_1.def3 hfn, hlfn]; exact hms
    rw [(FINSEQ_1.def7 hfn hs).2.1 m hmdfn, (th6 hmf hn hm hnd hms).1]
    -- MIM R . m = R.m - R.(m+1)
    have hmlt : m <ᵉ FINSEQ_1.len R := by
      rw [hlen]
      refine ⟨le_trans_r (nat_isReal hm) (nat_isReal hn) (nat_isReal hn2) hmn (n_le_n2 hn), ?_⟩
      intro h
      have h' : n +ᶜ CARD_1.num2 ≤ᵉ n +ᶜ FUNCT_3.one := h ▸ hmle
      rw [n2_eq hn] at h'
      exact (lt_succ_self hn1).2 (le_antisymm_r
        (nat_isReal (NAT_1.add_isNatural (NAT_1.add_isNatural hn one_isNatural) one_isNatural))
        (nat_isReal hn1) h' (le_succ_self hn1)).symm
    rw [MIM_apply_of_lt hRs hm hmm.2.1 hmlt]
    -- left side
    have hmlt1 : m <ᵉ FINSEQ_1.len (FINSEQ_1.cut R (n +ᶜ FUNCT_3.one)) := by rw [hlf1]; exact hlt
    rw [MIM_apply_of_lt hf1 hm hmm.2.1 hmlt1]
    have hm1le : m +ᶜ FUNCT_3.one ≤ᵉ n +ᶜ FUNCT_3.one := succ_le_succ hm hn hmn
    have hm1s : m +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg (n +ᶜ FUNCT_3.one) :=
      (FINSEQ_1.th1 (NAT_1.add_isNatural hm one_isNatural)).mpr
        ⟨le_trans_r one_isReal (nat_isReal hm) (nat_isReal (NAT_1.add_isNatural hm one_isNatural)) hmm.2.1 (le_succ_self hm), hm1le⟩
    rw [(th6 hRs hn1 (NAT_1.add_isNatural hm one_isNatural) hn1d hm1s).1]
    have hmdf1 : m ∈ RELAT_1.dom (FINSEQ_1.cut R (n +ᶜ FUNCT_3.one)) := by
      rw [← FINSEQ_1.def3 hf1, hlf1]
      exact (FINSEQ_1.th1 hm).mpr ⟨hmm.2.1, hlt.1⟩
    rw [(th6 hRs hn1 hm hn1d ((FINSEQ_1.th1 hm).mpr ⟨hmm.2.1, hlt.1⟩)).1]

private theorem succ_ne_self {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n +ᶜ FUNCT_3.one ≠ n :=
  fun h => (lt_succ_self hn).2 h.symm

private theorem pairSeq_isFinSequenceOf_REAL {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x)
    (hy : XREAL_0.isReal y) : FINSEQ_1.isFinSequenceOf NUMBERS.REAL (FINSEQ_1.pairSeq x y) :=
  concat_isFinSequenceOf (singleton_isFinSequenceOf_REAL hx) (singleton_isFinSequenceOf_REAL hy)

private theorem le_of_lt_succ {m k : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hk : ORDINAL1.isNatural k) (h : m <ᵉ k +ᶜ FUNCT_3.one) : m ≤ᵉ k :=
  (NAT_1.th13 hm hk).mp h

/-- RFINSEQ:11 (Th11) — len R = n+2 ∧ R.(n+1) = r ∧ R.(n+2) = s → MIM(R) = MIM(R)|n ^ <*r-s, s*>. -/
theorem th11 {R r s n : TarskiSet.{u}} (hR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R)
    (hn : ORDINAL1.isNatural n) (hlen : FINSEQ_1.len R = n +ᶜ CARD_1.num2)
    (hr : FUNCT_1.apply R (n +ᶜ FUNCT_3.one) = r) (hs : FUNCT_1.apply R (n +ᶜ CARD_1.num2) = s) :
    MIM R = FINSEQ_1.cut (MIM R) n ^ᶠ FINSEQ_1.pairSeq (r -ᶜ s) s := by
  have hn1 : ORDINAL1.isNatural (n +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hn one_isNatural
  have hn2 : ORDINAL1.isNatural (n +ᶜ CARD_1.num2) := NAT_1.add_isNatural hn num2_isNatural
  have hRs := hR.1
  have hmf := MIM_isFinSequence R
  have hlmf : FINSEQ_1.len (MIM R) = n +ᶜ CARD_1.num2 := by rw [MIM_len hRs, hlen]
  have hfn := FINSEQ_1.cut_isFinSequence hmf hn
  have hlfn : FINSEQ_1.len (FINSEQ_1.cut (MIM R) n) = n := cut_len_of_le hmf hn (hlmf ▸ n_le_n2 hn)
  have hp := FINSEQ_1.pairSeq_isFinSequence (r -ᶜ s) s
  have hrhs := FINSEQ_1.concat_isFinSequence hfn hp
  have hlrhs : FINSEQ_1.len (FINSEQ_1.cut (MIM R) n ^ᶠ FINSEQ_1.pairSeq (r -ᶜ s) s) = n +ᶜ CARD_1.num2 := by
    rw [FINSEQ_1.th22 hfn hp, hlfn, len_pairSeq]
  apply FINSEQ_2.th9 hmf hrhs (hlmf.trans hlrhs.symm)
  intro m hm hmd
  have hmm := dom_mem hmf hmd
  have hmle : m ≤ᵉ n +ᶜ CARD_1.num2 := hlmf ▸ hmm.2.2
  -- index arithmetic for the right part
  have hsub2 : (n +ᶜ CARD_1.num2) -ᶜ n = CARD_1.num2 := by
    rw [XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex num2_isNatural)]
    exact (XCMPLX_1.th26 (nat_isComplex num2_isNatural) (nat_isComplex hn)).symm
  have hsub1 : (n +ᶜ FUNCT_3.one) -ᶜ n = FUNCT_3.one := by
    rw [XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex one_isNatural)]
    exact (XCMPLX_1.th26 (nat_isComplex one_isNatural) (nat_isComplex hn)).symm
  by_cases hlast : m = n +ᶜ CARD_1.num2
  · subst hlast
    have hl := MIM_apply_last hRs (len_pos_of_succ hn1 (hlen.trans (n2_eq hn)))
    rw [hlen] at hl
    rw [hl, hs]
    have hgt : FINSEQ_1.len (FINSEQ_1.cut (MIM R) n) <ᵉ n +ᶜ CARD_1.num2 := by
      rw [hlfn, n2_eq hn]
      have hlt' : n <ᵉ (n +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one :=
        ⟨le_trans_r (nat_isReal hn) (nat_isReal hn1) (nat_isReal (NAT_1.add_isNatural hn1 one_isNatural)) (le_succ_self hn) (le_succ_self hn1),
          fun h => (lt_succ_self hn1).2 (le_antisymm_r
            (nat_isReal (NAT_1.add_isNatural hn1 one_isNatural)) (nat_isReal hn1)
            (h ▸ le_succ_self hn) (le_succ_self hn1)).symm⟩
      exact hlt'
    have hle' : n +ᶜ CARD_1.num2 ≤ᵉ
        FINSEQ_1.len (FINSEQ_1.cut (MIM R) n ^ᶠ FINSEQ_1.pairSeq (r -ᶜ s) s) :=
      by rw [hlrhs]; exact le_refl_r (nat_isReal hn2)
    rw [FINSEQ_1.th24 hfn hp hn2 hgt hle', hlfn, hsub2, pairSeq_apply_two]
  · have hlt2 : m <ᵉ n +ᶜ CARD_1.num2 := ⟨hmle, hlast⟩
    have hmle1 : m ≤ᵉ n +ᶜ FUNCT_3.one := by
      rw [n2_eq hn] at hlt2
      exact le_of_lt_succ hm hn1 hlt2
    by_cases hmid : m = n +ᶜ FUNCT_3.one
    · subst hmid
      have hltR : n +ᶜ FUNCT_3.one <ᵉ FINSEQ_1.len R := by
        rw [hlen, n2_eq hn]; exact lt_succ_self hn1
      rw [MIM_apply_of_lt hRs hn1 (one_le_succ hn) hltR, hr]
      have e : (n +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = n +ᶜ CARD_1.num2 := (n2_eq hn).symm
      rw [e, hs]
      have hgt : FINSEQ_1.len (FINSEQ_1.cut (MIM R) n) <ᵉ n +ᶜ FUNCT_3.one := by
        rw [hlfn]; exact lt_succ_self hn
      have hle' : n +ᶜ FUNCT_3.one ≤ᵉ
          FINSEQ_1.len (FINSEQ_1.cut (MIM R) n ^ᶠ FINSEQ_1.pairSeq (r -ᶜ s) s) := by
        rw [hlrhs]; exact n1_le_n2 hn
      rw [FINSEQ_1.th24 hfn hp hn1 hgt hle', hlfn, hsub1, pairSeq_apply_one]
    · have hlt1 : m <ᵉ n +ᶜ FUNCT_3.one := ⟨hmle1, hmid⟩
      have hmn : m ≤ᵉ n := le_of_lt_succ hm hn hlt1
      have hms : m ∈ FINSEQ_1.Seg n := (FINSEQ_1.th1 hm).mpr ⟨hmm.2.1, hmn⟩
      have h1n : FUNCT_3.one ≤ᵉ n :=
        le_trans_r one_isReal (nat_isReal hm) (nat_isReal hn) hmm.2.1 hmn
      have hnd : n ∈ RELAT_1.dom (MIM R) := mem_dom_of hmf hn h1n (hlmf ▸ n_le_n2 hn)
      have hmdfn : m ∈ RELAT_1.dom (FINSEQ_1.cut (MIM R) n) := by
        rw [← FINSEQ_1.def3 hfn, hlfn]; exact hms
      rw [(FINSEQ_1.def7 hfn hp).2.1 m hmdfn, (th6 hmf hn hm hnd hms).1]

private theorem empty_isFinSequenceOf_REAL :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL (∅ : TarskiSet.{u}) :=
  ⟨FINSEQ_1.empty_isFinSequence, by rw [RELAT_1.th38.2]; exact XBOOLE_1.th2⟩

/-- RFINSEQ:12 (Th12) — MIM(<*>REAL) = <*>REAL. -/
theorem th12 : MIM (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  apply eq_empty_of_len_zero (MIM_isFinSequence _)
  rw [MIM_len FINSEQ_1.empty_isFinSequence, FINSEQ_1.len_empty]

/-- RFINSEQ:13 (Th13) — MIM(<*r*>) = <*r*>. -/
theorem th13 {r : TarskiSet.{u}} (_hr : XREAL_0.isReal r) :
    MIM (FINSEQ_1.singletonSeq r) = FINSEQ_1.singletonSeq r := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence r
  have hm := MIM_isFinSequence (FINSEQ_1.singletonSeq r)
  have hlen : FINSEQ_1.len (MIM (FINSEQ_1.singletonSeq r)) = FUNCT_3.one := by
    rw [MIM_len hs, FINSEQ_1.len_singletonSeq]
  apply FINSEQ_2.th9 hm hs (hlen.trans (FINSEQ_1.len_singletonSeq r).symm)
  intro k hk hkd
  have hkk := dom_mem hm hkd
  have hk1 : k = FUNCT_3.one := by
    have hseg : k ∈ FINSEQ_1.Seg FUNCT_3.one := by
      rw [← FINSEQ_1.def3 hm, hlen] at hkd; exact hkd
    rw [FINSEQ_1.th2.1] at hseg
    exact (TARSKI.def1 _ _).mp hseg
  subst hk1
  have hl := MIM_apply_last hs (by rw [FINSEQ_1.len_singletonSeq]; exact fun h => zero_lt_one.2 h.symm)
  rw [FINSEQ_1.len_singletonSeq] at hl
  rw [hl, (FINSEQ_1.def8 r).2]

/-- RFINSEQ:14 (Th14) — MIM(<*r,s*>) = <*r-s, s*>. -/
theorem th14 {r s : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hs : XREAL_0.isReal s) :
    MIM (FINSEQ_1.pairSeq r s) = FINSEQ_1.pairSeq (r -ᶜ s) s := by
  have hp := pairSeq_isFinSequenceOf_REAL hr hs
  have hlen : FINSEQ_1.len (FINSEQ_1.pairSeq r s) = ∅ +ᶜ CARD_1.num2 := by
    rw [len_pairSeq, zero_add_c (nat_isReal num2_isNatural)]
  have h11 := th11 (r := r) (s := s) hp zero_isNatural hlen
    (by rw [zero_add_c one_isReal]; exact pairSeq_apply_one r s)
    (by rw [zero_add_c (nat_isReal num2_isNatural)]; exact pairSeq_apply_two r s)
  rw [h11]
  have hc := FINSEQ_1.cut_isFinSequence (MIM_isFinSequence (FINSEQ_1.pairSeq r s)) zero_isNatural
  have hcut0 : FINSEQ_1.cut (MIM (FINSEQ_1.pairSeq r s)) ∅ = ∅ := by
    apply eq_empty_of_len_zero hc
    have hl : (∅ : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len (MIM (FINSEQ_1.pairSeq r s)) :=
      NAT_1.th2 (FINSEQ_1.len_isNatural (MIM_isFinSequence (FINSEQ_1.pairSeq r s)))
    exact cut_len_of_le (MIM_isFinSequence (FINSEQ_1.pairSeq r s)) zero_isNatural hl
  rw [hcut0, (FINSEQ_1.th34 (FINSEQ_1.pairSeq_isFinSequence _ _)).2]

/-- RFINSEQ:15 (Th15) — MIM(R) /^ n = MIM(R /^ n). -/
theorem th15 {R n : TarskiSet.{u}} (hR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R)
    (hn : ORDINAL1.isNatural n) :
    drop (MIM R) n = MIM (drop R n) := by
  have hRs := hR.1
  have hmf := MIM_isFinSequence R
  by_cases hle : n ≤ᵉ FINSEQ_1.len R
  · have hleM : n ≤ᵉ FINSEQ_1.len (MIM R) := by rw [MIM_len hRs]; exact hle
    obtain ⟨hld, hvald⟩ := def1_pos hmf hn hleM
    obtain ⟨hlr, hvalr⟩ := def1_pos hRs hn hle
    have hdR := drop_isFinSequenceOf hR hn
    have hM := MIM_isFinSequence (drop R n)
    have hlen : FINSEQ_1.len (drop (MIM R) n) = FINSEQ_1.len (MIM (drop R n)) := by
      rw [hld, MIM_len hdR.1, hlr, MIM_len hRs]
    apply FINSEQ_2.th9 (drop_isFinSequence _ _) hM hlen
    intro m hm hmd
    have hmm := dom_mem (drop_isFinSequence _ _) hmd
    have hmle : m ≤ᵉ FINSEQ_1.len R -ᶜ n := by rw [← hlr]; rw [hlen, MIM_len hdR.1] at hmm; exact hmm.2.2
    have hmn : ORDINAL1.isNatural (m +ᶜ n) := NAT_1.add_isNatural hm hn
    rw [hvald m hmd]
    by_cases hlast : m = FINSEQ_1.len (drop R n)
    · -- m is last of drop, so m+n = len R
      have hmlast : m +ᶜ n = FINSEQ_1.len R := by
        rw [hlr] at hlast
        rw [hlast, sub_add_nat (FINSEQ_1.len_isNatural hRs) hn]
      have hpos : FINSEQ_1.len (MIM R) ≠ ∅ := by
        rw [MIM_len hRs]
        intro h0
        rw [h0] at hle
        have : n = ∅ := le_antisymm_r (nat_isReal hn) zero_isReal hle (NAT_1.th2 hn)
        -- len R = 0 and n = 0, drop length 0, m in dom impossible? if length 0 domain empty
        have hlen0 : FINSEQ_1.len (drop (MIM R) n) = ∅ := by
          rw [hld, MIM_len hRs, h0, this]
          exact XCMPLX_0.def6 (XREAL_0.real_isComplex zero_isReal) 
        rw [hlen0] at hmm
        exact hmm.2.1 |> fun h1 => zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal (NAT_1.th2 one_isNatural)
          (le_trans_r one_isReal (nat_isReal hm) zero_isReal h1 hmm.2.2))
      have h1 := MIM_apply_last hRs (by rw [MIM_len hRs] at hpos; exact hpos)
      rw [hmlast, h1]
      have h2 := MIM_apply_last hdR.1 (by
        intro h0
        have : m ≤ᵉ FINSEQ_1.len (drop R n) := by
          have := hmm.2.2
          rw [hlen, MIM_len hdR.1] at this
          exact this
        rw [h0] at this
        exact zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal (NAT_1.th2 one_isNatural)
          (le_trans_r one_isReal (nat_isReal hm) zero_isReal hmm.2.1 this)))
      rw [← hlast] at h2
      rw [h2]
      have hmd' : m ∈ RELAT_1.dom (drop R n) := by
        rw [← FINSEQ_1.def3 hdR.1]
        refine (FINSEQ_1.th1 hm).mpr ⟨hmm.2.1, ?_⟩
        have := hmm.2.2
        rw [hlen, MIM_len hdR.1] at this
        exact this
      rw [hvalr m hmd', hmlast]
    · have hlt : m <ᵉ FINSEQ_1.len (drop R n) :=
        ⟨by
          have := hmm.2.2
          rw [hlen, MIM_len hdR.1] at this
          exact this, hlast⟩
      have hltR : m +ᶜ n <ᵉ FINSEQ_1.len R := by
        rw [hlr] at hlt
        constructor
        · have := (XREAL_1.th6 (nat_isReal hm) (nat_isReal (sub_isNatural (FINSEQ_1.len_isNatural hRs) hn hle))
            (nat_isReal hn)).mp hlt.1
          rwa [sub_add_nat (FINSEQ_1.len_isNatural hRs) hn] at this
        · intro h
          apply hlt.2
          have := congrArg (fun t => t -ᶜ n) h
          rw [show (m +ᶜ n) -ᶜ n = m from (XCMPLX_1.th26 (nat_isComplex hm) (nat_isComplex hn)).symm,
            ] at this
          exact this
      rw [MIM_apply_of_lt hRs hmn
        (le_trans_r one_isReal (nat_isReal hm) (nat_isReal hmn) hmm.2.1 (NAT_1.th11 hm hn)) hltR]
      rw [MIM_apply_of_lt hdR.1 hm hmm.2.1 hlt]
      have hm1d : m +ᶜ FUNCT_3.one ∈ RELAT_1.dom (drop R n) :=
        mem_dom_of hdR.1 (NAT_1.add_isNatural hm one_isNatural)
          (le_trans_r one_isReal (nat_isReal hm) (nat_isReal (NAT_1.add_isNatural hm one_isNatural)) hmm.2.1 (le_succ_self hm))
          (nat_succ_le_of_lt hm (FINSEQ_1.len_isNatural hdR.1) hlt)
      rw [hvalr m (by
        rw [← FINSEQ_1.def3 hdR.1, hlr]
        exact (FINSEQ_1.th1 hm).mpr ⟨hmm.2.1, by rw [← hlr]; exact hlt.1⟩),
        hvalr (m +ᶜ FUNCT_3.one) hm1d]
      congr 2
      rw [← XCMPLX_1.th1 (nat_isComplex hm) (nat_isComplex hn) (nat_isComplex one_isNatural),
        XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex one_isNatural),
        XCMPLX_1.th1 (nat_isComplex hm) (nat_isComplex one_isNatural) (nat_isComplex hn)]
  · have hlt : FINSEQ_1.len R <ᵉ n :=
      lt_of_not_le (nat_isReal hn) (nat_isReal (FINSEQ_1.len_isNatural hRs)) hle
    have hltM : FINSEQ_1.len (MIM R) <ᵉ n := by rw [MIM_len hRs]; exact hlt
    rw [drop_eq_empty_of_lt hmf hn hltM, drop_eq_empty_of_lt hRs hn hlt, th12]

private theorem sub_self {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a -ᶜ a = ∅ := by
  rw [XCMPLX_0.def8]; exact XCMPLX_0.def6 ha

private theorem sub_sub_self {a b : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a)
    (hb : XCMPLX_0.isComplex b) : (a -ᶜ b) +ᶜ b = a :=
  (XCMPLX_1.th27 ha hb).symm

/-- RFINSEQ:16 (Th16) — len R ≠ 0 → Sum MIM(R) = R.1. -/
theorem th16 {R : TarskiSet.{u}} (hR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R)
    (hne : FINSEQ_1.len R ≠ (∅ : TarskiSet.{u})) :
    RVSUM_1.Sum (MIM R) = FUNCT_1.apply R FUNCT_3.one := by
  have key : ∀ n, ORDINAL1.isNatural n → ∀ R, FINSEQ_1.isFinSequenceOf NUMBERS.REAL R →
      FINSEQ_1.len R ≠ (∅ : TarskiSet.{u}) → FINSEQ_1.len R = n →
      RVSUM_1.Sum (MIM R) = FUNCT_1.apply R FUNCT_3.one := by
    apply NAT_1.sch_NatInd
    · intro R hR hne hlen
      exact (hne hlen).elim
    · intro n hn ih R hR hne hlen
      have hn1 : ORDINAL1.isNatural (n +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hn one_isNatural
      by_cases hn0 : n = ∅
      · -- len R = 1
        have hl1 : FINSEQ_1.len R = FUNCT_3.one := by rw [hlen, hn0, zero_add_c one_isReal]
        have hsing : R = FINSEQ_1.singletonSeq (FUNCT_1.apply R FUNCT_3.one) :=
          (FINSEQ_1.th40 hR.1).mpr ⟨hl1, rfl⟩
        have hr1 : XREAL_0.isReal (FUNCT_1.apply R FUNCT_3.one) :=
          apply_isReal hR (mem_dom_of hR.1 one_isNatural (le_refl_r one_isReal)
            (by rw [hl1]; exact le_refl_r one_isReal))
        conv => lhs; rw [hsing]
        rw [th13 hr1, RVSUM_1.th73 hr1]
      · have hn1pos : FUNCT_3.one ≤ᵉ n := nat_one_le_of_ne_zero hn hn0
        have hn1n := sub_isNatural hn one_isNatural hn1pos
        have hn1eq : n = (n -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := (sub_add_nat hn one_isNatural).symm
        let n1 := n -ᶜ FUNCT_3.one
        -- n = n1 + 1, len R = n1 + 2
        have hlen2 : FINSEQ_1.len R = n1 +ᶜ CARD_1.num2 := by
          rw [hlen, hn1eq, num2_eq, XCMPLX_1.th1 (nat_isComplex hn1n) (nat_isComplex one_isNatural)
            (nat_isComplex one_isNatural)]
        let f1 := FINSEQ_1.cut R (n1 +ᶜ FUNCT_3.one)
        have hn1' : ORDINAL1.isNatural (n1 +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hn1n one_isNatural
        have hf1R : FINSEQ_1.isFinSequenceOf NUMBERS.REAL f1 := FINSEQ_1.cut_isFinSequenceOf hR hn1'
        have hlf1 : FINSEQ_1.len f1 = n1 +ᶜ FUNCT_3.one :=
          cut_len_of_le hR.1 hn1' (by rw [hlen2]; exact n1_le_n2 hn1n)
        let r := FUNCT_1.apply R (n1 +ᶜ FUNCT_3.one)
        let s := FUNCT_1.apply R (n1 +ᶜ CARD_1.num2)
        have hn1d : n1 +ᶜ FUNCT_3.one ∈ RELAT_1.dom R :=
          mem_dom_of hR.1 hn1' (one_le_succ hn1n) (by rw [hlen2]; exact n1_le_n2 hn1n)
        have hn2d : n1 +ᶜ CARD_1.num2 ∈ RELAT_1.dom R :=
          mem_dom_of hR.1 (NAT_1.add_isNatural hn1n num2_isNatural)
            (le_trans_r one_isReal (nat_isReal hn1') (nat_isReal (NAT_1.add_isNatural hn1n num2_isNatural)) (one_le_succ hn1n) (n1_le_n2 hn1n))
            (by rw [hlen2]; exact le_refl_r (nat_isReal (NAT_1.add_isNatural hn1n num2_isNatural)))
        have hrr : XREAL_0.isReal r := apply_isReal hR hn1d
        have hsr : XREAL_0.isReal s := apply_isReal hR hn2d
        have h10 := th10 hR hn1n hlen2 (r := r) rfl
        have h11 := th11 hR hn1n hlen2 (r := r) (s := s) rfl rfl
        have hmf := MIM_isFinSequence R
        have hfn := FINSEQ_1.cut_isFinSequence hmf hn1n
        have hfnR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL (FINSEQ_1.cut (MIM R) n1) :=
          FINSEQ_1.cut_isFinSequenceOf (MIM_isFinSequenceOf_REAL hR) hn1n
        have hrs : XREAL_0.isReal (r -ᶜ s) := XREAL_0.sub_isReal hrr hsr
        have hpairR := pairSeq_isFinSequenceOf_REAL hrs hsr
        have hf1one : FUNCT_1.apply f1 FUNCT_3.one = FUNCT_1.apply R FUNCT_3.one := by
          have this' : FUNCT_3.one ∈ FINSEQ_1.Seg (n1 +ᶜ FUNCT_3.one) :=
            (FINSEQ_1.th1 one_isNatural).mpr ⟨le_refl_r one_isReal, one_le_succ hn1n⟩
          exact (th6 hR.1 hn1' one_isNatural hn1d this').1
        have ih' := ih f1 hf1R (len_pos_of_succ hn1n hlf1) (hlf1.trans hn1eq.symm)
        calc RVSUM_1.Sum (MIM R)
            = RVSUM_1.Sum (FINSEQ_1.cut (MIM R) n1 ^ᶠ FINSEQ_1.pairSeq (r -ᶜ s) s) := by rw [← h11]
          _ = RVSUM_1.Sum (FINSEQ_1.cut (MIM R) n1) +ᶜ RVSUM_1.Sum (FINSEQ_1.pairSeq (r -ᶜ s) s) :=
              RVSUM_1.th75 hfnR hpairR
          _ = RVSUM_1.Sum (FINSEQ_1.cut (MIM R) n1) +ᶜ ((r -ᶜ s) +ᶜ s) := by
              rw [RVSUM_1.th77 hrs hsr]
          _ = RVSUM_1.Sum (FINSEQ_1.cut (MIM R) n1) +ᶜ r := by
              rw [sub_sub_self (XREAL_0.real_isComplex hrr) (XREAL_0.real_isComplex hsr)]
          _ = RVSUM_1.Sum (FINSEQ_1.cut (MIM R) n1 ^ᶠ FINSEQ_1.singletonSeq r) := by
              rw [RVSUM_1.th74 hfnR hrr]
          _ = RVSUM_1.Sum (MIM f1) := by rw [← h10]
          _ = FUNCT_1.apply f1 FUNCT_3.one := ih'
          _ = FUNCT_1.apply R FUNCT_3.one := hf1one
  exact key _ (FINSEQ_1.len_isNatural hR.1) R hR hne rfl

/-- RFINSEQ:17 (Th17) — n < len R → Sum MIM(R /^ n) = R.(n+1). -/
theorem th17 {R n : TarskiSet.{u}} (hR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R)
    (hn : ORDINAL1.isNatural n) (hlt : n <ᵉ FINSEQ_1.len R) :
    RVSUM_1.Sum (MIM (drop R n)) = FUNCT_1.apply R (n +ᶜ FUNCT_3.one) := by
  have hdR := drop_isFinSequenceOf hR hn
  obtain ⟨hld, hval⟩ := def1_pos hR.1 hn hlt.1
  have hne : FINSEQ_1.len (drop R n) ≠ (∅ : TarskiSet.{u}) := by
    rw [hld]
    intro h0
    have h1 : FINSEQ_1.len R ≤ᵉ n := by
      have := congrArg (fun t => t +ᶜ n) h0
      rw [sub_add_nat (FINSEQ_1.len_isNatural hR.1) hn, zero_add_c (nat_isReal hn)] at this
      rw [← this]; exact le_refl_r (nat_isReal (FINSEQ_1.len_isNatural hR.1))
    exact not_lt_of_le_r (nat_isReal (FINSEQ_1.len_isNatural hR.1)) (nat_isReal hn) h1 hlt
  rw [th16 hdR hne]
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (drop R n) := by
    apply mem_dom_of hdR.1 one_isNatural (le_refl_r one_isReal)
    rw [hld]
    have := sub_le_sub_right (NAT_1.add_isNatural hn one_isNatural) (FINSEQ_1.len_isNatural hR.1) hn
      (nat_succ_le_of_lt hn (FINSEQ_1.len_isNatural hR.1) hlt)
    rwa [show (n +ᶜ FUNCT_3.one) -ᶜ n = FUNCT_3.one from by
      rw [XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex one_isNatural)]
      exact (XCMPLX_1.th26 (nat_isComplex one_isNatural) (nat_isComplex hn)).symm] at this
  rw [hval FUNCT_3.one h1d, XCMPLX_0.add_comm (nat_isComplex one_isNatural) (nat_isComplex hn)]

/-! ## Def3: non-increasing finite sequences of REAL -/

/-- RFINSEQ:def 3 — a finite sequence of REAL is non-increasing iff consecutive terms satisfy
IT.n ≥ IT.(n+1). -/
theorem def3 {R : TarskiSet.{u}} (hR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R) :
    VALUED_0.isNonIncreasing R ↔
      ∀ n, ORDINAL1.isNatural n → n ∈ RELAT_1.dom R → (n +ᶜ FUNCT_3.one) ∈ RELAT_1.dom R →
        FUNCT_1.apply R (n +ᶜ FUNCT_3.one) ≤ᵉ FUNCT_1.apply R n := by
  constructor
  · intro h n hn hnd hn1d
    exact h n (n +ᶜ FUNCT_3.one) (XREAL_0.real_isExtReal (nat_isReal hn))
      (XREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural hn one_isNatural))) hnd hn1d
      (le_succ_self hn)
  · intro hstep e1 e2 he1 he2 hd1 hd2 hle
    have hn1 := FINSEQ_3.th23 hR.1 hd1
    have hn2 := FINSEQ_3.th23 hR.1 hd2
    have key : ∀ k, ORDINAL1.isNatural k →
        k ∈ RELAT_1.dom R → e1 ≤ᵉ k → FUNCT_1.apply R k ≤ᵉ FUNCT_1.apply R e1 := by
      apply NAT_1.sch_NatInd
      · intro hkd hle0
        have : e1 ≤ᵉ (∅ : TarskiSet.{u}) := hle0
        have he1one := (dom_mem hR.1 hd1).2.1
        have : FUNCT_3.one ≤ᵉ (∅ : TarskiSet.{u}) :=
          le_trans_r one_isReal (nat_isReal hn1) zero_isReal he1one this
        exact (zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal (NAT_1.th2 one_isNatural) this)).elim
      · intro k hk ih hkd hlek
        by_cases heq : e1 = k +ᶜ FUNCT_3.one
        · rw [heq]; exact le_refl_r (apply_isReal hR hkd)
        · have hlt : e1 <ᵉ k +ᶜ FUNCT_3.one := ⟨hlek, heq⟩
          have hle1 : e1 ≤ᵉ k := le_of_lt_succ hn1 hk hlt
          have hkd0 : k ∈ RELAT_1.dom R := by
            have hklen : k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len R := (dom_mem hR.1 hkd).2.2
            have hk1 : FUNCT_3.one ≤ᵉ k :=
              le_trans_r one_isReal (nat_isReal hn1) (nat_isReal hk)
                (dom_mem hR.1 hd1).2.1 hle1
            exact mem_dom_of hR.1 hk hk1 (le_trans_r (nat_isReal hk)
              (nat_isReal (NAT_1.add_isNatural hk one_isNatural))
              (nat_isReal (FINSEQ_1.len_isNatural hR.1)) (le_succ_self hk) hklen)
          have hprev := ih hkd0 hle1
          have hstep' := hstep k hk hkd0 hkd
          exact le_trans_r (apply_isReal hR hkd) (apply_isReal hR hkd0) (apply_isReal hR hd1)
            hstep' hprev
    exact key e2 hn2 hd2 hle

/-- Registration: a non-increasing finite sequence of REAL exists (the empty sequence). -/
theorem empty_isNonIncreasing :
    VALUED_0.isNonIncreasing (∅ : TarskiSet.{u}) := by
  intro e1 e2 _ _ h1 _ _
  exact ((XBOOLE_0.empty_iff e1).mp (RELAT_1.th38.1 ▸ h1)).elim

/-- RFINSEQ:18 (Th18) — len R = 0 ∨ len R = 1 → R is non-increasing. -/
theorem th18 {R : TarskiSet.{u}} (hR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R)
    (h : FINSEQ_1.len R = ∅ ∨ FINSEQ_1.len R = FUNCT_3.one) :
    VALUED_0.isNonIncreasing R := by
  rw [def3 hR]
  intro n hn hnd hn1d
  rcases h with h0 | h1
  · have := (dom_mem hR.1 hnd).2.2
    rw [h0] at this
    exact (zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal (NAT_1.th2 one_isNatural)
      (le_trans_r one_isReal (nat_isReal hn) zero_isReal (dom_mem hR.1 hnd).2.1 this))).elim
  · have hn_eq : n = FUNCT_3.one :=
      le_antisymm_r (nat_isReal hn) one_isReal (h1 ▸ (dom_mem hR.1 hnd).2.2) (dom_mem hR.1 hnd).2.1
    have hn1 := (dom_mem hR.1 hn1d).2.2
    rw [h1, hn_eq] at hn1
    exact ((lt_succ_self one_isNatural).2 (le_antisymm_r one_isReal
      (nat_isReal (NAT_1.add_isNatural one_isNatural one_isNatural))
      (le_succ_self one_isNatural) hn1)).elim

/-- RFINSEQ:19 (Th19) — non-increasing ↔ n < m in dom implies R.n ≥ R.m. -/
theorem th19 {R : TarskiSet.{u}} (hR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R) :
    VALUED_0.isNonIncreasing R ↔
      ∀ n m, ORDINAL1.isNatural n → ORDINAL1.isNatural m →
        n ∈ RELAT_1.dom R → m ∈ RELAT_1.dom R → n <ᵉ m →
        FUNCT_1.apply R m ≤ᵉ FUNCT_1.apply R n := by
  constructor
  · intro hni n m hn hm hnd hmd hlt
    exact hni n m (XREAL_0.real_isExtReal (nat_isReal hn)) (XREAL_0.real_isExtReal (nat_isReal hm))
      hnd hmd hlt.1
  · intro h
    rw [def3 hR]
    intro n hn hnd hn1d
    exact h n (n +ᶜ FUNCT_3.one) hn (NAT_1.add_isNatural hn one_isNatural) hnd hn1d (lt_succ_self hn)

/-- RFINSEQ:20 (Th20) — the cut of a non-increasing finite sequence of REAL is non-increasing. -/
theorem th20 {R n : TarskiSet.{u}} (hR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R)
    (hni : VALUED_0.isNonIncreasing R) (hn : ORDINAL1.isNatural n) :
    VALUED_0.isNonIncreasing (FINSEQ_1.cut R n) := by
  have hcR := FINSEQ_1.cut_isFinSequenceOf hR hn
  by_cases hle : FINSEQ_1.len R ≤ᵉ n
  · rw [lm3 hR.1 hn hle]; exact hni
  · have hlt : n <ᵉ FINSEQ_1.len R :=
      lt_of_not_le (nat_isReal (FINSEQ_1.len_isNatural hR.1)) (nat_isReal hn) hle
    by_cases hn0 : n = ∅
    · apply th18 hcR
      left
      rw [cut_len_of_le hR.1 hn (hlt.1 |> fun _ => by rw [hn0]; exact NAT_1.th2 (FINSEQ_1.len_isNatural hR.1)), hn0]
    · have h1n : FUNCT_3.one ≤ᵉ n := nat_one_le_of_ne_zero hn hn0
      have hnd : n ∈ RELAT_1.dom R :=
        mem_dom_of hR.1 hn h1n hlt.1
      have hlc : FINSEQ_1.len (FINSEQ_1.cut R n) = n := cut_len_of_le hR.1 hn hlt.1
      rw [def3 hcR]
      intro m hm hmd hm1d
      have hmm := dom_mem hcR.1 hmd
      have hm1 := dom_mem hcR.1 hm1d
      have hmlen : m +ᶜ FUNCT_3.one ≤ᵉ n := hlc ▸ hm1.2.2
      have hms : m ∈ FINSEQ_1.Seg n := (FINSEQ_1.th1 hm).mpr ⟨hmm.2.1, le_trans_r (nat_isReal hm)
        (nat_isReal (NAT_1.add_isNatural hm one_isNatural)) (nat_isReal hn) (le_succ_self hm) hmlen⟩
      have hm1s : m +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg n :=
        (FINSEQ_1.th1 (NAT_1.add_isNatural hm one_isNatural)).mpr ⟨hm1.2.1, hmlen⟩
      have e1 := (th6 hR.1 hn hm hnd hms).1
      have e2 := (th6 hR.1 hn (NAT_1.add_isNatural hm one_isNatural) hnd hm1s).1
      rw [e1, e2]
      exact (def3 hR).mp hni m hm (th6 hR.1 hn hm hnd hms).2 (th6 hR.1 hn (NAT_1.add_isNatural hm one_isNatural) hnd hm1s).2

/-- RFINSEQ:21 (Th21) — the drop of a non-increasing finite sequence of REAL is non-increasing. -/
theorem th21 {R n : TarskiSet.{u}} (hR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R)
    (hni : VALUED_0.isNonIncreasing R) (hn : ORDINAL1.isNatural n) :
    VALUED_0.isNonIncreasing (drop R n) := by
  have hdR := drop_isFinSequenceOf hR hn
  by_cases hle : n ≤ᵉ FINSEQ_1.len R
  · obtain ⟨hld, hval⟩ := def1_pos hR.1 hn hle
    rw [def3 hdR]
    intro m hm hmd hm1d
    have hmm := dom_mem hdR.1 hmd
    have hm1 := dom_mem hdR.1 hm1d
    have hmn : ORDINAL1.isNatural (m +ᶜ n) := NAT_1.add_isNatural hm hn
    have hm1n : ORDINAL1.isNatural (m +ᶜ FUNCT_3.one +ᶜ n) :=
      NAT_1.add_isNatural (NAT_1.add_isNatural hm one_isNatural) hn
    have hshift : (m +ᶜ FUNCT_3.one) +ᶜ n = (m +ᶜ n) +ᶜ FUNCT_3.one := by
      rw [XCMPLX_1.th1 (nat_isComplex hm) (nat_isComplex one_isNatural) (nat_isComplex hn) |>.symm,
        XCMPLX_0.add_comm (nat_isComplex one_isNatural) (nat_isComplex hn),
        XCMPLX_1.th1 (nat_isComplex hm) (nat_isComplex hn) (nat_isComplex one_isNatural)]
    rw [hval m hmd, hval (m +ᶜ FUNCT_3.one) hm1d, hshift]
    have hbound : m +ᶜ n ≤ᵉ FINSEQ_1.len R := by
      have := hmm.2.2
      rw [hld] at this
      have := (XREAL_1.th6 (nat_isReal hm) (nat_isReal (sub_isNatural (FINSEQ_1.len_isNatural hR.1) hn hle))
        (nat_isReal hn)).mp this
      rwa [sub_add_nat (FINSEQ_1.len_isNatural hR.1) hn] at this
    have hbound1 : (m +ᶜ n) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len R := by
      have := hm1.2.2
      rw [hld] at this
      have := (XREAL_1.th6 (nat_isReal (NAT_1.add_isNatural hm one_isNatural))
        (nat_isReal (sub_isNatural (FINSEQ_1.len_isNatural hR.1) hn hle)) (nat_isReal hn)).mp this
      rw [sub_add_nat (FINSEQ_1.len_isNatural hR.1) hn] at this
      rwa [hshift] at this
    have hd1 : m +ᶜ n ∈ RELAT_1.dom R :=
      mem_dom_of hR.1 hmn
        (le_trans_r one_isReal (nat_isReal hm) (nat_isReal hmn) hmm.2.1 (NAT_1.th11 hm hn)) hbound
    have hd2 : (m +ᶜ n) +ᶜ FUNCT_3.one ∈ RELAT_1.dom R :=
      mem_dom_of hR.1 (NAT_1.add_isNatural hmn one_isNatural)
        (le_trans_r one_isReal (nat_isReal hmn) (nat_isReal (NAT_1.add_isNatural hmn one_isNatural)) (le_trans_r one_isReal (nat_isReal hm)
          (nat_isReal hmn) hmm.2.1 (NAT_1.th11 hm hn)) (le_succ_self hmn)) hbound1
    exact (def3 hR).mp hni (m +ᶜ n) hmn hd1 hd2
  · have hlt : FINSEQ_1.len R <ᵉ n :=
      lt_of_not_le (nat_isReal hn) (nat_isReal (FINSEQ_1.len_isNatural hR.1)) hle
    rw [drop_eq_empty_of_lt hR.1 hn hlt]
    exact empty_isNonIncreasing

/-- RFINSEQ:Lm4 — non-increasing fiberwise equipotent sequences of length n+1 have equal last terms
and fiberwise equipotent cuts. -/
theorem lm4 {f g n : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequenceOf NUMBERS.REAL f)
    (hg : FINSEQ_1.isFinSequenceOf NUMBERS.REAL g)
    (hnf : VALUED_0.isNonIncreasing f) (hng : VALUED_0.isNonIncreasing g)
    (hn : ORDINAL1.isNatural n) (hlen : FINSEQ_1.len f = n +ᶜ FUNCT_3.one)
    (hlen2 : FINSEQ_1.len f = FINSEQ_1.len g)
    (hfg : CLASSES1.areFiberwiseEquipotent f g) :
    FUNCT_1.apply f (FINSEQ_1.len f) = FUNCT_1.apply g (FINSEQ_1.len g) ∧
      CLASSES1.areFiberwiseEquipotent (FINSEQ_1.cut f n) (FINSEQ_1.cut g n) := by
  have hn1 : ORDINAL1.isNatural (n +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hn one_isNatural
  have hgl : FINSEQ_1.len g = n +ᶜ FUNCT_3.one := hlen2 ▸ hlen
  let r := FUNCT_1.apply f (n +ᶜ FUNCT_3.one)
  let s := FUNCT_1.apply g (n +ᶜ FUNCT_3.one)
  have hfd : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom f :=
    mem_dom_of hf.1 hn1 (one_le_succ hn) (by rw [hlen]; exact le_refl_r (nat_isReal hn1))
  have hgd : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom g :=
    mem_dom_of hg.1 hn1 (one_le_succ hn) (by rw [hgl]; exact le_refl_r (nat_isReal hn1))
  have hr : XREAL_0.isReal r := apply_isReal hf hfd
  have hs : XREAL_0.isReal s := apply_isReal hg hgd
  have hrs : r = s := by
    refine Classical.byContradiction fun hne => ?_
    have hrng : RELAT_1.rng f = RELAT_1.rng g := CLASSES1.th75 hf.1.1 hg.1.1 hfg
    rcases le_or_lt_r hr hs with hle | hlt
    · -- r ≤ s and r ≠ s so r < s
      have hlt' : r <ᵉ s := ⟨hle, hne⟩
      have hrg : r ∈ RELAT_1.rng g := hrng ▸ FUNCT_1.th3 hf.1.1.2 hfd
      obtain ⟨m, hm, hmd, hmr⟩ := FINSEQ_2.th10 hg.1 hrg
      have hmm := dom_mem hg.1 hmd
      by_cases hlast : m = n +ᶜ FUNCT_3.one
      · rw [hlast] at hmr
        exact hlt'.2 hmr.symm
      · have hmlt : m <ᵉ n +ᶜ FUNCT_3.one := ⟨hgl ▸ hmm.2.2, hlast⟩
        have hge := (th19 hg).mp hng m (n +ᶜ FUNCT_3.one) hm hn1 hmd hgd hmlt
        -- g.(n+1) ≤ g.m = r < s = g.(n+1)
        rw [hmr] at hge
        exact not_lt_of_le_r hs hr hge hlt'
    · have hlt' : s <ᵉ r := hlt
      have hsf : s ∈ RELAT_1.rng f := hrng.symm ▸ FUNCT_1.th3 hg.1.1.2 hgd
      obtain ⟨m, hm, hmd, hms⟩ := FINSEQ_2.th10 hf.1 hsf
      have hmm := dom_mem hf.1 hmd
      by_cases hlast : m = n +ᶜ FUNCT_3.one
      · rw [hlast] at hms
        exact hlt'.2 hms.symm
      · have hmlt : m <ᵉ n +ᶜ FUNCT_3.one := ⟨hlen ▸ hmm.2.2, hlast⟩
        have hge := (th19 hf).mp hnf m (n +ᶜ FUNCT_3.one) hm hn1 hmd hfd hmlt
        rw [hms] at hge
        exact not_lt_of_le_r hr hs hge hlt'
  have hfsplit : f = FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq r := th7 hf.1 hn hlen rfl
  have hgsplit : g = FINSEQ_1.cut g n ^ᶠ FINSEQ_1.singletonSeq r := by
    have h := th7 hg.1 hn hgl (x := s) rfl
    rw [← hrs] at h
    exact h
  have hcf := FINSEQ_1.cut_isFinSequence hf.1 hn
  have hcg := FINSEQ_1.cut_isFinSequence hg.1 hn
  have hsing := FINSEQ_1.singletonSeq_isFinSequence r
  refine ⟨?_, ?_⟩
  · rw [hlen, hgl]; exact hrs
  · intro x
    have e := hfg x
    have l : CARD_1.card (RELAT_1.Coim f x) =
        CARD_1.card (RELAT_1.Coim (FINSEQ_1.cut f n) x) +ᶜ
          CARD_1.card (RELAT_1.Coim (FINSEQ_1.singletonSeq r) x) := by
      conv => lhs; rw [hfsplit]
      exact coim_card_concat hcf hsing
    have rr : CARD_1.card (RELAT_1.Coim g x) =
        CARD_1.card (RELAT_1.Coim (FINSEQ_1.cut g n) x) +ᶜ
          CARD_1.card (RELAT_1.Coim (FINSEQ_1.singletonSeq r) x) := by
      conv => lhs; rw [hgsplit]
      exact coim_card_concat hcg hsing
    rw [l, rr] at e
    exact cancel_right (coim_card_nat hcf) (coim_card_nat hcg) (coim_card_nat hsing) e

private theorem mem_rng_apply {f k : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hk : k ∈ RELAT_1.dom f) : FUNCT_1.apply f k ∈ RELAT_1.rng f :=
  FUNCT_1.th3 hf.2 hk

private theorem le_of_succ_le_succ {m l : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hl : ORDINAL1.isNatural l) (h : m +ᶜ FUNCT_3.one ≤ᵉ l +ᶜ FUNCT_3.one) : m ≤ᵉ l :=
  (XREAL_1.th6 (nat_isReal hm) (nat_isReal hl) one_isReal).mpr h

/-- Appending q when q is ≤ every term of the non-increasing sequence a keeps it non-increasing. -/
private theorem append_noninc {a q : TarskiSet.{u}}
    (ha : FINSEQ_1.isFinSequenceOf NUMBERS.REAL a) (hni : VALUED_0.isNonIncreasing a)
    (hq : XREAL_0.isReal q) (hall : ∀ t, t ∈ RELAT_1.rng a → q ≤ᵉ t) :
    VALUED_0.isNonIncreasing (a ^ᶠ FINSEQ_1.singletonSeq q) := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence q
  have hbR := concat_isFinSequenceOf ha (singleton_isFinSequenceOf_REAL hq)
  have hb := hbR.1
  have hlb : FINSEQ_1.len (a ^ᶠ FINSEQ_1.singletonSeq q) = FINSEQ_1.len a +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 ha.1 hs, FINSEQ_1.len_singletonSeq]
  rw [def3 hbR]
  intro m hm hmd hm1d
  have hmm := dom_mem hb hmd
  have hm1 := dom_mem hb hm1d
  have hmle : m ≤ᵉ FINSEQ_1.len a :=
    le_of_succ_le_succ hm (FINSEQ_1.len_isNatural ha.1) (hlb ▸ hm1.2.2)
  have hmd_a : m ∈ RELAT_1.dom a := mem_dom_of ha.1 hm hmm.2.1 hmle
  have hbm : FUNCT_1.apply (a ^ᶠ FINSEQ_1.singletonSeq q) m = FUNCT_1.apply a m :=
    (FINSEQ_1.def7 ha.1 hs).2.1 m hmd_a
  by_cases hlast : m +ᶜ FUNCT_3.one = FINSEQ_1.len a +ᶜ FUNCT_3.one
  · have h42 := FINSEQ_1.th42 ha.1 q
    rw [hbm, hlast, h42]
    exact hall _ (mem_rng_apply ha.1.1 hmd_a)
  · have hlt : m +ᶜ FUNCT_3.one <ᵉ FINSEQ_1.len a +ᶜ FUNCT_3.one :=
      ⟨hlb ▸ hm1.2.2, hlast⟩
    have hm1le : m +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len a :=
      le_of_lt_succ (NAT_1.add_isNatural hm one_isNatural) (FINSEQ_1.len_isNatural ha.1) hlt
    have hm1a : m +ᶜ FUNCT_3.one ∈ RELAT_1.dom a :=
      mem_dom_of ha.1 (NAT_1.add_isNatural hm one_isNatural) hm1.2.1 hm1le
    rw [hbm, (FINSEQ_1.def7 ha.1 hs).2.1 _ hm1a]
    exact (def3 ha).mp hni m hm hmd_a hm1a

private theorem drop_zero {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    drop f ∅ = f := by
  have h := th8 hf zero_isNatural
  have hc : FINSEQ_1.cut f ∅ = ∅ := by
    apply eq_empty_of_len_zero (FINSEQ_1.cut_isFinSequence hf zero_isNatural)
    exact cut_len_of_le hf zero_isNatural (NAT_1.th2 (FINSEQ_1.len_isNatural hf))
  rw [hc, (FINSEQ_1.th34 (drop_isFinSequence f ∅)).2] at h
  exact h

private theorem add_sub_cancel_left {a b : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a)
    (hb : XCMPLX_0.isComplex b) : (a +ᶜ b) -ᶜ a = b := by
  rw [XCMPLX_0.add_comm ha hb]
  exact (XCMPLX_1.th26 hb ha).symm

/-- The insertion case: some term of a is < q. -/
private theorem insert_middle {a q : TarskiSet.{u}}
    (ha : FINSEQ_1.isFinSequenceOf NUMBERS.REAL a) (hni : VALUED_0.isNonIncreasing a)
    (hq : XREAL_0.isReal q)
    (hex : ∃ t, t ∈ RELAT_1.rng a ∧ t <ᵉ q) :
    ∃ b, FINSEQ_1.isFinSequenceOf NUMBERS.REAL b ∧ VALUED_0.isNonIncreasing b ∧
      CLASSES1.areFiberwiseEquipotent (a ^ᶠ FINSEQ_1.singletonSeq q) b := by
  obtain ⟨t, ht, htq⟩ := hex
  obtain ⟨k0, hk0, hk0d, hk0t⟩ := FINSEQ_2.th10 ha.1 ht
  have hexQ : ∃ k, ORDINAL1.isNatural k ∧ k ∈ RELAT_1.dom a ∧ FUNCT_1.apply a k <ᵉ q :=
    ⟨k0, hk0, hk0d, by rw [hk0t]; exact htq⟩
  obtain ⟨mi, hmi, ⟨hmid, hmiq⟩, hleast⟩ :=
    NAT_1.sch_Min (fun k => k ∈ RELAT_1.dom a ∧ FUNCT_1.apply a k <ᵉ q) hexQ
  have hmim := dom_mem ha.1 hmid
  obtain ⟨hk, hk1⟩ := pred_succ hmi hmim.2.1
  let k := mi -ᶜ FUNCT_3.one
  have hkle : k ≤ᵉ mi := by
    have := NAT_1.th11 hk one_isNatural
    change k ≤ᵉ k +ᶜ FUNCT_3.one at this
    rwa [hk1] at this
  have hkl : k ≤ᵉ FINSEQ_1.len a :=
    le_trans_r (nat_isReal hk) (nat_isReal hmi) (nat_isReal (FINSEQ_1.len_isNatural ha.1)) hkle hmim.2.2
  let ak := FINSEQ_1.cut a k
  let dr := drop a k
  let b := (ak ^ᶠ FINSEQ_1.singletonSeq q) ^ᶠ dr
  have hak := FINSEQ_1.cut_isFinSequence ha.1 hk
  have hdr := drop_isFinSequence a k
  have hakR := FINSEQ_1.cut_isFinSequenceOf ha hk
  have hdrR := drop_isFinSequenceOf ha hk
  have hs := FINSEQ_1.singletonSeq_isFinSequence q
  have hsR := singleton_isFinSequenceOf_REAL hq
  have hlak : FINSEQ_1.len ak = k := cut_len_of_le ha.1 hk hkl
  have hldr : FINSEQ_1.len dr = FINSEQ_1.len a -ᶜ k := (def1_pos ha.1 hk hkl).1
  have hpre := FINSEQ_1.concat_isFinSequence hak hs
  have hlpre : FINSEQ_1.len (ak ^ᶠ FINSEQ_1.singletonSeq q) = k +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hak hs, hlak, FINSEQ_1.len_singletonSeq]
  have hb := FINSEQ_1.concat_isFinSequence hpre hdr
  have hbR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL b :=
    concat_isFinSequenceOf (concat_isFinSequenceOf hakR hsR) hdrR
  have hlb : FINSEQ_1.len b = FINSEQ_1.len a +ᶜ FUNCT_3.one := by
    show FINSEQ_1.len ((ak ^ᶠ FINSEQ_1.singletonSeq q) ^ᶠ dr) = _
    rw [FINSEQ_1.th22 hpre hdr, hlpre, hldr]
    -- k + 1 + (len - k) = len + 1
    have hlf := FINSEQ_1.len_isNatural ha.1
    rw [XCMPLX_0.add_comm (nat_isComplex (NAT_1.add_isNatural hk one_isNatural))
      (nat_isComplex (sub_isNatural hlf hk hkl))]
    rw [XCMPLX_1.th1 (nat_isComplex (sub_isNatural hlf hk hkl)) (nat_isComplex hk)
      (nat_isComplex one_isNatural)]
    rw [sub_add_nat hlf hk]
  refine ⟨b, hbR, ?_, ?_⟩

  · rw [def3 hbR]
    intro m hm hmd hm1d
    have hmm := dom_mem hb hmd
    have hm1 := dom_mem hb hm1d
    -- values
    have hval_pre : ∀ j, ORDINAL1.isNatural j → j ≤ᵉ k → FUNCT_3.one ≤ᵉ j →
        FUNCT_1.apply b j = FUNCT_1.apply a j := by
      intro j hj hjk hj1
      have hjs : j ∈ FINSEQ_1.Seg k := (FINSEQ_1.th1 hj).mpr ⟨hj1, hjk⟩
      have hjd : j ∈ RELAT_1.dom ak := by rw [← FINSEQ_1.def3 hak, hlak]; exact hjs
      have hjpre : j ∈ RELAT_1.dom (ak ^ᶠ FINSEQ_1.singletonSeq q) :=
        FINSEQ_1.th26 hak hs j hjd
      show FUNCT_1.apply ((ak ^ᶠ FINSEQ_1.singletonSeq q) ^ᶠ dr) j = _
      rw [(FINSEQ_1.def7 hpre hdr).2.1 j hjpre, (FINSEQ_1.def7 hak hs).2.1 j hjd]
      by_cases hk0 : k = ∅
      · rw [hk0] at hjk
        exact (zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal (NAT_1.th2 one_isNatural)
          (le_trans_r one_isReal (nat_isReal hj) zero_isReal hj1 hjk))).elim
      · have h1k : FUNCT_3.one ≤ᵉ k := nat_one_le_of_ne_zero hk hk0
        have hkd : k ∈ RELAT_1.dom a := mem_dom_of ha.1 hk h1k hkl
        exact (th6 ha.1 hk hj hkd hjs).1
    have hpre_dom : ∀ j, j ∈ RELAT_1.dom (ak ^ᶠ FINSEQ_1.singletonSeq q) ↔
        j ∈ FINSEQ_1.Seg (k +ᶜ FUNCT_3.one) := by
      intro j; rw [← FINSEQ_1.def3 hpre, hlpre]
    have hval_q : FUNCT_1.apply b (k +ᶜ FUNCT_3.one) = q := by
      have hqin : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom (ak ^ᶠ FINSEQ_1.singletonSeq q) := by
        rw [hpre_dom]
        exact (FINSEQ_1.th1 (NAT_1.add_isNatural hk one_isNatural)).mpr
          ⟨one_le_succ hk, le_refl_r (nat_isReal (NAT_1.add_isNatural hk one_isNatural))⟩
      show FUNCT_1.apply ((ak ^ᶠ FINSEQ_1.singletonSeq q) ^ᶠ dr) _ = q
      rw [(FINSEQ_1.def7 hpre hdr).2.1 _ hqin]
      have := FINSEQ_1.th42 hak q
      rwa [hlak] at this
    have hval_tail : ∀ j, ORDINAL1.isNatural j → k +ᶜ FUNCT_3.one <ᵉ j →
        j ≤ᵉ FINSEQ_1.len b →
        FUNCT_1.apply b j = FUNCT_1.apply a (j -ᶜ FUNCT_3.one) := by
      intro j hj hgt hjle
      have hgt' : FINSEQ_1.len (ak ^ᶠ FINSEQ_1.singletonSeq q) <ᵉ j := by rw [hlpre]; exact hgt
      have hjb : j ≤ᵉ FINSEQ_1.len ((ak ^ᶠ FINSEQ_1.singletonSeq q) ^ᶠ dr) := hjle
      show FUNCT_1.apply ((ak ^ᶠ FINSEQ_1.singletonSeq q) ^ᶠ dr) j = _
      rw [FINSEQ_1.th24 hpre hdr hj hgt' hjb, hlpre]
      -- dr.(j - (k+1)) = a.((j-(k+1)) + k) = a.(j-1)
      have hidx : j -ᶜ (k +ᶜ FUNCT_3.one) ∈ RELAT_1.dom dr := by
        have hj1 : FUNCT_3.one ≤ᵉ j -ᶜ (k +ᶜ FUNCT_3.one) :=
          one_le_sub_of_lt hj (NAT_1.add_isNatural hk one_isNatural) hgt
        have hsub : j -ᶜ (k +ᶜ FUNCT_3.one) ≤ᵉ FINSEQ_1.len dr := by
          rw [hldr]
          have hle' : j -ᶜ (k +ᶜ FUNCT_3.one) ≤ᵉ FINSEQ_1.len b -ᶜ (k +ᶜ FUNCT_3.one) :=
            sub_le_sub_right hj (FINSEQ_1.len_isNatural hb) (NAT_1.add_isNatural hk one_isNatural) hjle
          have heq : FINSEQ_1.len b -ᶜ (k +ᶜ FUNCT_3.one) = FINSEQ_1.len a -ᶜ k := by
            rw [hlb]
            -- (len a + 1) - (k + 1) = len a - k
            have hlf := FINSEQ_1.len_isNatural ha.1
            have e : FINSEQ_1.len a +ᶜ FUNCT_3.one = (FINSEQ_1.len a -ᶜ k) +ᶜ (k +ᶜ FUNCT_3.one) := by
              rw [XCMPLX_1.th1 (nat_isComplex (sub_isNatural hlf hk hkl)) (nat_isComplex hk)
                (nat_isComplex one_isNatural), sub_add_nat hlf hk]
            rw [e, XCMPLX_0.add_comm (nat_isComplex (sub_isNatural hlf hk hkl))
              (nat_isComplex (NAT_1.add_isNatural hk one_isNatural))]
            exact add_sub_cancel_left (nat_isComplex (NAT_1.add_isNatural hk one_isNatural))
              (nat_isComplex (sub_isNatural hlf hk hkl))
          rwa [heq] at hle'
        exact mem_dom_of hdr (sub_isNatural hj (NAT_1.add_isNatural hk one_isNatural) hgt.1) hj1 hsub
      rw [(def1_pos ha.1 hk hkl).2 _ hidx]
      congr 1
      -- (j - (k+1)) + k = j - 1
      have hkj : k +ᶜ FUNCT_3.one ≤ᵉ j := hgt.1
      have := sub_add_nat hj (NAT_1.add_isNatural hk one_isNatural)
      -- (j - (k+1)) + (k+1) = j
      -- so (j-(k+1)) + k = j - 1
      have hc1 := nat_isComplex (sub_isNatural hj (NAT_1.add_isNatural hk one_isNatural) hkj)
      have hck := nat_isComplex hk
      have hc1' := nat_isComplex one_isNatural
      have hcj := nat_isComplex hj
      calc (j -ᶜ (k +ᶜ FUNCT_3.one)) +ᶜ k
          = ((j -ᶜ (k +ᶜ FUNCT_3.one)) +ᶜ (k +ᶜ FUNCT_3.one)) -ᶜ FUNCT_3.one := by
            refine Eq.trans (XCMPLX_1.th26 (XCMPLX_0.add_isComplex hc1 hck) hc1') ?_
            exact congrArg (fun t => t -ᶜ FUNCT_3.one) (XCMPLX_1.th1 hc1 hck hc1').symm
        _ = j -ᶜ FUNCT_3.one := by rw [this]
    -- cases on m
    by_cases hmk : m +ᶜ FUNCT_3.one ≤ᵉ k
    · have hmk' : m ≤ᵉ k :=
        le_trans_r (nat_isReal hm) (nat_isReal (NAT_1.add_isNatural hm one_isNatural)) (nat_isReal hk)
          (le_succ_self hm) hmk
      rw [hval_pre m hm hmk' hmm.2.1, hval_pre (m +ᶜ FUNCT_3.one) (NAT_1.add_isNatural hm one_isNatural) hmk hm1.2.1]
      have hmd_a : m ∈ RELAT_1.dom a := mem_dom_of ha.1 hm hmm.2.1
        (le_trans_r (nat_isReal hm) (nat_isReal hk) (nat_isReal (FINSEQ_1.len_isNatural ha.1)) hmk' hkl)
      have hm1a : m +ᶜ FUNCT_3.one ∈ RELAT_1.dom a := mem_dom_of ha.1 (NAT_1.add_isNatural hm one_isNatural)
        hm1.2.1 (le_trans_r (nat_isReal (NAT_1.add_isNatural hm one_isNatural)) (nat_isReal hk) (nat_isReal (FINSEQ_1.len_isNatural ha.1)) hmk hkl)
      exact (def3 ha).mp hni m hm hmd_a hm1a
    · have hklt : k <ᵉ m +ᶜ FUNCT_3.one := lt_of_not_le (nat_isReal (NAT_1.add_isNatural hm one_isNatural))
        (nat_isReal hk) hmk
      -- k ≤ m
      have hkm : k ≤ᵉ m := (NAT_1.th13 hk hm).mp (by
        -- k < m+1 ↔ k ≤ m
        exact hklt)
      by_cases hmk2 : m = k
      · rw [hmk2]
        rw [hval_q]
        have hk0 : k ≠ ∅ := fun h0 => by
          have := hmm.2.1
          rw [hmk2, h0] at this
          exact zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal (NAT_1.th2 one_isNatural) this)
        have h1k : FUNCT_3.one ≤ᵉ k := nat_one_le_of_ne_zero hk hk0
        rw [hval_pre k hk (le_refl_r (nat_isReal hk)) h1k]
        have hkd : k ∈ RELAT_1.dom a := mem_dom_of ha.1 hk h1k hkl
        have hkltmi : k <ᵉ mi := by rw [← hk1]; exact lt_succ_self hk
        have hnot : ¬ FUNCT_1.apply a k <ᵉ q := by
          intro hlt
          exact not_lt_of_le_r (nat_isReal hmi) (nat_isReal hk) (hleast k hk ⟨hkd, hlt⟩) hkltmi
        exact le_of_not_lt hq (apply_isReal ha hkd) hnot
      · have hkltm : k <ᵉ m := ⟨hkm, fun h => hmk2 h.symm⟩
        have hk1m : k +ᶜ FUNCT_3.one ≤ᵉ m := nat_succ_le_of_lt hk hm hkltm
        by_cases hmq : m = k +ᶜ FUNCT_3.one
        · subst hmq
          rw [hval_q]
          have hnext : k +ᶜ FUNCT_3.one +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len b := hm1.2.2
          have hgt : k +ᶜ FUNCT_3.one <ᵉ k +ᶜ FUNCT_3.one +ᶜ FUNCT_3.one :=
            lt_succ_self (NAT_1.add_isNatural hk one_isNatural)
          rw [hval_tail _ (NAT_1.add_isNatural (NAT_1.add_isNatural hk one_isNatural) one_isNatural)
            hgt hnext]
          have e : (k +ᶜ FUNCT_3.one +ᶜ FUNCT_3.one) -ᶜ FUNCT_3.one = k +ᶜ FUNCT_3.one :=
            (XCMPLX_1.th26 (nat_isComplex (NAT_1.add_isNatural hk one_isNatural))
              (nat_isComplex one_isNatural)).symm
          rw [e, hk1]
          exact hmiq.1
        · have hgtm : k +ᶜ FUNCT_3.one <ᵉ m := ⟨hk1m, fun h => hmq h.symm⟩
          have hgtm1 : k +ᶜ FUNCT_3.one <ᵉ m +ᶜ FUNCT_3.one :=
            ⟨le_trans_r (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) (nat_isReal hm)
              (nat_isReal (NAT_1.add_isNatural hm one_isNatural)) hgtm.1 (le_succ_self hm),
              fun h => (lt_succ_self hm).2 (le_antisymm_r (nat_isReal hm)
                (nat_isReal (NAT_1.add_isNatural hm one_isNatural))
                (le_succ_self hm) (h ▸ hgtm.1))⟩
          rw [hval_tail m hm hgtm hmm.2.2, hval_tail (m +ᶜ FUNCT_3.one)
            (NAT_1.add_isNatural hm one_isNatural) hgtm1 hm1.2.2]
          have e : (m +ᶜ FUNCT_3.one) -ᶜ FUNCT_3.one = m :=
            (XCMPLX_1.th26 (nat_isComplex hm) (nat_isComplex one_isNatural)).symm
          rw [e]
          have hm1nat := sub_isNatural hm one_isNatural hmm.2.1
          have hlt' : m -ᶜ FUNCT_3.one <ᵉ m :=
            XREAL_1.th44 one_isReal (nat_isReal hm) zero_lt_one
          have h1m : FUNCT_3.one <ᵉ m := by
            -- k+1 < m and 1 ≤ k+1
            have h1k1 : FUNCT_3.one ≤ᵉ k +ᶜ FUNCT_3.one := one_le_succ hk
            refine ⟨le_trans_r one_isReal (nat_isReal (NAT_1.add_isNatural hk one_isNatural))
              (nat_isReal hm) h1k1 hgtm.1, fun h => hgtm.2 ?_⟩
            exact le_antisymm_r (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) (nat_isReal hm)
              hgtm.1 (h ▸ h1k1)
          have hd1 : m -ᶜ FUNCT_3.one ∈ RELAT_1.dom a := by
            apply mem_dom_of ha.1 hm1nat (one_le_sub_of_lt hm one_isNatural h1m)
            have hmle : m ≤ᵉ FINSEQ_1.len a +ᶜ FUNCT_3.one := hlb ▸ hmm.2.2
            have := sub_le_sub_right hm (NAT_1.add_isNatural (FINSEQ_1.len_isNatural ha.1) one_isNatural)
              one_isNatural hmle
            rwa [show (FINSEQ_1.len a +ᶜ FUNCT_3.one) -ᶜ FUNCT_3.one = FINSEQ_1.len a from
              (XCMPLX_1.th26 (nat_isComplex (FINSEQ_1.len_isNatural ha.1))
                (nat_isComplex one_isNatural)).symm] at this
          have hd2 : m ∈ RELAT_1.dom a := by
            apply mem_dom_of ha.1 hm hmm.2.1
            have hm1le : m +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len b := hm1.2.2
            rw [hlb] at hm1le
            exact le_of_succ_le_succ hm (FINSEQ_1.len_isNatural ha.1) hm1le
          exact (th19 ha).mp hni (m -ᶜ FUNCT_3.one) m hm1nat hm hd1 hd2 hlt'

  · intro x
    have hsplit : ak ^ᶠ dr = a := th8 ha.1 hk
    have c1 := coim_card_nat hak (x := x)
    have c2 := coim_card_nat hdr (x := x)
    have cs := coim_card_nat hs (x := x)
    show CARD_1.card (RELAT_1.Coim (a ^ᶠ FINSEQ_1.singletonSeq q) x) = CARD_1.card (RELAT_1.Coim b x)
    rw [coim_card_concat ha.1 hs]
    show _ = CARD_1.card (RELAT_1.Coim ((ak ^ᶠ FINSEQ_1.singletonSeq q) ^ᶠ dr) x)
    rw [coim_card_concat hpre hdr, coim_card_concat hak hs]
    have hmid : CARD_1.card (RELAT_1.Coim a x) =
        CARD_1.card (RELAT_1.Coim ak x) +ᶜ CARD_1.card (RELAT_1.Coim dr x) := by
      conv => lhs; rw [← hsplit]
      exact coim_card_concat hak hdr
    rw [hmid]
    rw [← XCMPLX_1.th1 (nat_isComplex c1) (nat_isComplex cs) (nat_isComplex c2),
      XCMPLX_0.add_comm (nat_isComplex cs) (nat_isComplex c2),
      XCMPLX_1.th1 (nat_isComplex c1) (nat_isComplex c2) (nat_isComplex cs)]


private theorem fw_trans {f g h : TarskiSet.{u}} (h1 : CLASSES1.areFiberwiseEquipotent f g)
    (h2 : CLASSES1.areFiberwiseEquipotent g h) : CLASSES1.areFiberwiseEquipotent f h :=
  fun x => (h1 x).trans (h2 x)

/-- RFINSEQ:22 (Th22) — every finite sequence of REAL is fiberwise equipotent to a
non-increasing finite sequence of REAL. -/
theorem th22 {R : TarskiSet.{u}} (hR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R) :
    ∃ R1, FINSEQ_1.isFinSequenceOf NUMBERS.REAL R1 ∧ VALUED_0.isNonIncreasing R1 ∧
      CLASSES1.areFiberwiseEquipotent R R1 := by
  have key : ∀ n, ORDINAL1.isNatural n → ∀ S, FINSEQ_1.isFinSequenceOf NUMBERS.REAL S →
      FINSEQ_1.len S = n →
      ∃ b, FINSEQ_1.isFinSequenceOf NUMBERS.REAL b ∧ VALUED_0.isNonIncreasing b ∧
        CLASSES1.areFiberwiseEquipotent S b := by
    refine NAT_1.sch_NatInd (fun n => ∀ S, FINSEQ_1.isFinSequenceOf NUMBERS.REAL S →
      FINSEQ_1.len S = n →
      ∃ b, FINSEQ_1.isFinSequenceOf NUMBERS.REAL b ∧ VALUED_0.isNonIncreasing b ∧
        CLASSES1.areFiberwiseEquipotent S b) ?_ ?_
    · intro S hS hl
      exact ⟨S, hS, th18 hS (Or.inl hl), CLASSES1.areFiberwiseEquipotent_refl S⟩
    · intro n hn ih S hS hl
      have hn1 : ORDINAL1.isNatural (n +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hn one_isNatural
      have hfnR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL (FINSEQ_1.cut S n) :=
        FINSEQ_1.cut_isFinSequenceOf hS hn
      have hnl : n ≤ᵉ FINSEQ_1.len S := hl ▸ le_succ_self hn
      have hlf : FINSEQ_1.len (FINSEQ_1.cut S n) = n := cut_len_of_le hS.1 hn hnl
      obtain ⟨a, haR, hani, hfa⟩ := ih _ hfnR hlf
      have hla : FINSEQ_1.len a = n := ((th3 hfnR.1 haR.1 hfa).1).symm.trans hlf
      have hn1d : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom S :=
        mem_dom_of hS.1 hn1 (one_le_succ hn) (hl.symm ▸ le_refl_r (nat_isReal hn1))
      have hq : XREAL_0.isReal (FUNCT_1.apply S (n +ᶜ FUNCT_3.one)) := apply_isReal hS hn1d
      have hsplit : S = FINSEQ_1.cut S n ^ᶠ
          FINSEQ_1.singletonSeq (FUNCT_1.apply S (n +ᶜ FUNCT_3.one)) := th7 hS.1 hn hl rfl
      have hs := FINSEQ_1.singletonSeq_isFinSequence (FUNCT_1.apply S (n +ᶜ FUNCT_3.one))
      have hcat : CLASSES1.areFiberwiseEquipotent S
          (a ^ᶠ FINSEQ_1.singletonSeq (FUNCT_1.apply S (n +ᶜ FUNCT_3.one))) := by
        conv => lhs; rw [hsplit]
        exact (th1 hfnR.1 haR.1 hs).mp hfa
      by_cases hall : ∀ t, t ∈ RELAT_1.rng a → FUNCT_1.apply S (n +ᶜ FUNCT_3.one) ≤ᵉ t
      · refine ⟨a ^ᶠ FINSEQ_1.singletonSeq (FUNCT_1.apply S (n +ᶜ FUNCT_3.one)),
          concat_isFinSequenceOf haR (singleton_isFinSequenceOf_REAL hq),
          append_noninc haR hani hq hall, hcat⟩
      · have hex : ∃ t, t ∈ RELAT_1.rng a ∧ t <ᵉ FUNCT_1.apply S (n +ᶜ FUNCT_3.one) := by
          apply Classical.byContradiction
          intro hno
          apply hall
          intro t ht
          have htr : XREAL_0.isReal t := by
            obtain ⟨k, _, hkd, hkt⟩ := FINSEQ_2.th10 haR.1 ht
            rw [← hkt]; exact apply_isReal haR hkd
          exact le_of_not_lt hq htr (fun hlt => hno ⟨t, ht, hlt⟩)
        obtain ⟨b, hbR, hbni, hbw⟩ := insert_middle haR hani hq hex
        exact ⟨b, hbR, hbni, fw_trans hcat hbw⟩
  exact key _ (FINSEQ_1.len_isNatural hR.1) R hR rfl



/-- RFINSEQ:Lm7 — non-increasing fiberwise equipotent finite sequences of REAL of length n
are equal. -/
theorem lm7 (n : TarskiSet.{u}) (hn : ORDINAL1.isNatural n) :
    ∀ g1 g2, FINSEQ_1.isFinSequenceOf NUMBERS.REAL g1 → FINSEQ_1.isFinSequenceOf NUMBERS.REAL g2 →
      VALUED_0.isNonIncreasing g1 → VALUED_0.isNonIncreasing g2 →
      n = FINSEQ_1.len g1 → CLASSES1.areFiberwiseEquipotent g1 g2 → g1 = g2 := by
  refine NAT_1.sch_NatInd (fun n =>
    ∀ g1 g2, FINSEQ_1.isFinSequenceOf NUMBERS.REAL g1 → FINSEQ_1.isFinSequenceOf NUMBERS.REAL g2 →
      VALUED_0.isNonIncreasing g1 → VALUED_0.isNonIncreasing g2 →
      n = FINSEQ_1.len g1 → CLASSES1.areFiberwiseEquipotent g1 g2 → g1 = g2) ?_ ?_ n hn
  · intro g1 g2 h1 h2 _ _ hl hfg
    have hl2 : FINSEQ_1.len g2 = ∅ := ((th3 h1.1 h2.1 hfg).1).symm.trans hl.symm
    rw [eq_empty_of_len_zero h1.1 hl.symm, eq_empty_of_len_zero h2.1 hl2]
  · intro n hn ih g1 g2 h1 h2 hn1 hn2 hl hfg
    have hlen : FINSEQ_1.len g1 = n +ᶜ FUNCT_3.one := hl.symm
    have hlen2 : FINSEQ_1.len g1 = FINSEQ_1.len g2 := (th3 h1.1 h2.1 hfg).1
    obtain ⟨hlast, hcuts⟩ := lm4 h1 h2 hn1 hn2 hn hlen hlen2 hfg
    have hnl : n ≤ᵉ FINSEQ_1.len g1 := hlen ▸ le_succ_self hn
    have hnl2 : n ≤ᵉ FINSEQ_1.len g2 := hlen2 ▸ hnl
    have hc1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL (FINSEQ_1.cut g1 n) :=
      FINSEQ_1.cut_isFinSequenceOf h1 hn
    have hc2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL (FINSEQ_1.cut g2 n) :=
      FINSEQ_1.cut_isFinSequenceOf h2 hn
    have hlc1 : FINSEQ_1.len (FINSEQ_1.cut g1 n) = n := cut_len_of_le h1.1 hn hnl
    have heq : FINSEQ_1.cut g1 n = FINSEQ_1.cut g2 n :=
      ih _ _ hc1 hc2 (th20 h1 hn1 hn) (th20 h2 hn2 hn) hlc1.symm hcuts
    have e1 : g1 = FINSEQ_1.cut g1 n ^ᶠ FINSEQ_1.singletonSeq (FUNCT_1.apply g1 (n +ᶜ FUNCT_3.one)) :=
      th7 h1.1 hn hlen rfl
    have hlg2 : FINSEQ_1.len g2 = n +ᶜ FUNCT_3.one := hlen2.symm.trans hlen
    have e2 : g2 = FINSEQ_1.cut g2 n ^ᶠ FINSEQ_1.singletonSeq (FUNCT_1.apply g2 (n +ᶜ FUNCT_3.one)) :=
      th7 h2.1 hn hlg2 rfl
    have hlast' : FUNCT_1.apply g1 (n +ᶜ FUNCT_3.one) = FUNCT_1.apply g2 (n +ᶜ FUNCT_3.one) := by
      rw [hlen, hlg2] at hlast; exact hlast
    rw [e1, e2, heq, hlast']

/-- RFINSEQ:23 (Th23) — fiberwise equipotent non-increasing finite sequences of REAL are equal. -/
theorem th23 {R1 R2 : TarskiSet.{u}} (h1 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R1)
    (h2 : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R2)
    (hn1 : VALUED_0.isNonIncreasing R1) (hn2 : VALUED_0.isNonIncreasing R2)
    (hfg : CLASSES1.areFiberwiseEquipotent R1 R2) : R1 = R2 :=
  lm7 _ (FINSEQ_1.len_isNatural h1.1) R1 R2 h1 h2 hn1 hn2 rfl hfg



/-- RFINSEQ:24 (Th24) — r ≠ 0 → R"{s/r} = (r*R)"{s}. -/
theorem th24 {R r s : TarskiSet.{u}} (hR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R)
    (hr : XREAL_0.isReal r) (hs : XREAL_0.isReal s) (hr0 : r ≠ ∅) :
    RELAT_1.invimage R (TARSKI.singleton (s /ᶜ r)) =
      RELAT_1.invimage (VALUED_1.smul r R) (TARSKI.singleton s) := by
  have hRc : XCMPLX_0.isComplex r := XREAL_0.real_isComplex hr
  have hsc : XCMPLX_0.isComplex s := XREAL_0.real_isComplex hs
  have hfR : FUNCT_1.isFunctionLike R := hR.1.1.2
  have hsm : FUNCT_1.isFunctionLike (VALUED_1.smul r R) := (VALUED_1.smul_isFinSequence hR.1).1.2
  apply eq_of_mem
  intro x
  constructor
  · intro hx
    obtain ⟨hxd, hxv⟩ := (FUNCT_1.def7 hfR).mp hx
    have hv : FUNCT_1.apply R x = s /ᶜ r := (TARSKI.def1 _ _).mp hxv
    have hRi : XCMPLX_0.isComplex (FUNCT_1.apply R x) :=
      XREAL_0.real_isComplex (apply_isReal hR hxd)
    refine (FUNCT_1.def7 hsm).mpr ⟨(VALUED_1.def5_dom r R).symm ▸ hxd, ?_⟩
    rw [RVSUM_1.th44 hr, hv, XCMPLX_0.mul_comm hRc (XCMPLX_0.div_isComplex hsc hRc)]
    exact (TARSKI.def1 _ _).mpr (XCMPLX_1.th87 hsc hRc hr0)
  · intro hx
    obtain ⟨hxd, hxv⟩ := (FUNCT_1.def7 hsm).mp hx
    rw [VALUED_1.def5_dom] at hxd
    have hv : FUNCT_1.apply (VALUED_1.smul r R) x = s := (TARSKI.def1 _ _).mp hxv
    rw [RVSUM_1.th44 hr] at hv
    have hRi : XCMPLX_0.isComplex (FUNCT_1.apply R x) :=
      XREAL_0.real_isComplex (apply_isReal hR hxd)
    refine (FUNCT_1.def7 hfR).mpr ⟨hxd, (TARSKI.def1 _ _).mpr ?_⟩
    rw [XCMPLX_1.th89 hRi hRc hr0, XCMPLX_0.mul_comm hRi hRc, hv]

/-- RFINSEQ:25 (Th25) — (0*R)"{0} = dom R. -/
theorem th25 {R : TarskiSet.{u}} (hR : FINSEQ_1.isFinSequenceOf NUMBERS.REAL R) :
    RELAT_1.invimage (VALUED_1.smul (∅ : TarskiSet.{u}) R) (TARSKI.singleton (∅ : TarskiSet.{u})) =
      RELAT_1.dom R := by
  have hsm : FUNCT_1.isFunctionLike (VALUED_1.smul (∅ : TarskiSet.{u}) R) :=
    (VALUED_1.smul_isFinSequence hR.1).1.2
  apply eq_of_mem
  intro x
  constructor
  · intro hx
    have := @RELAT_1.th132 _ _ _ hx
    rwa [VALUED_1.def5_dom] at this
  · intro hx
    refine (FUNCT_1.def7 hsm).mpr ⟨(VALUED_1.def5_dom _ _).symm ▸ hx, (TARSKI.def1 _ _).mpr ?_⟩
    rw [RVSUM_1.th44 zero_isReal]
    have ha := XREAL_0.real_isComplex (apply_isReal hR hx)
    have hz : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) := XREAL_0.real_isComplex zero_isReal
    have hp : XCMPLX_0.isComplex ((∅ : TarskiSet.{u}) *ᶜ FUNCT_1.apply R x) := XCMPLX_0.mul_isComplex hz ha
    apply XCMPLX_1.th2 hp hz hp
    symm
    calc (∅ : TarskiSet.{u}) +ᶜ ∅ *ᶜ FUNCT_1.apply R x = ∅ *ᶜ FUNCT_1.apply R x := zero_add_c (XREAL_0.mul_isReal zero_isReal (apply_isReal hR hx))
      _ = (∅ +ᶜ ∅) *ᶜ FUNCT_1.apply R x := by rw [zero_add_c zero_isReal]
      _ = _ := by
        rw [XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex hz hz) ha, XCMPLX_1.th8 ha hz hz,
          XCMPLX_0.mul_comm ha hz]


/-- RFINSEQ:26 (Th26) — one-to-one functions with equal ranges are fiberwise equipotent. -/
theorem th26 {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hr : RELAT_1.rng f = RELAT_1.rng g) (h1 : FUNCT_1.isOneToOne f) (h2 : FUNCT_1.isOneToOne g) :
    CLASSES1.areFiberwiseEquipotent f g := by
  intro x
  show CARD_1.card (RELAT_1.invimage f (TARSKI.singleton x)) =
    CARD_1.card (RELAT_1.invimage g (TARSKI.singleton x))
  by_cases hx : x ∈ RELAT_1.rng f
  · rw [FINSEQ_4.th73 hf h1 hx, FINSEQ_4.th73 hg h2 (hr ▸ hx)]
  · have ef : RELAT_1.invimage f (TARSKI.singleton x) = ∅ :=
      Classical.byContradiction fun hne => hx ((FUNCT_1.th72).mpr hne)
    have eg : RELAT_1.invimage g (TARSKI.singleton x) = ∅ :=
      Classical.byContradiction fun hne => hx (hr ▸ (FUNCT_1.th72).mpr hne)
    rw [ef, eg]

/-- RFINSEQ:27 (Th27) — f /^ len f = {}. -/
theorem th27 {D f : TarskiSet.{u}} (_hf : FINSEQ_1.isFinSequenceOf D f) :
    drop f (FINSEQ_1.len f) = (∅ : TarskiSet.{u}) := by
  have hf := _hf.1
  obtain ⟨hl, _⟩ := def1_pos hf (FINSEQ_1.len_isNatural hf) (le_refl_r (nat_isReal (FINSEQ_1.len_isNatural hf)))
  apply eq_empty_of_len_zero (drop_isFinSequence f _)
  rw [hl]
  exact sub_self (nat_isComplex (FINSEQ_1.len_isNatural hf))



private theorem mem_coim {f x y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    y ∈ RELAT_1.Coim f x ↔ y ∈ RELAT_1.dom f ∧ FUNCT_1.apply f y = x := by
  unfold RELAT_1.Coim
  rw [FUNCT_1.def7 hf.2]
  exact and_congr Iff.rfl (TARSKI.def1 _ _)

open Classical in
private theorem union_singleton_equipotent {D a b : TarskiSet.{u}} (ha : a ∉ D) (hb : b ∉ D) :
    TARSKI.are_equipotent (D ∪ TARSKI.singleton a) (D ∪ TARSKI.singleton b) := by
  obtain ⟨F, hF, hFd, hFv⟩ := PARTFUN1.sch_LambdaC (D ∪ TARSKI.singleton a) (fun x => x = a)
    (fun _ => b) (fun x => x)
  have hval : ∀ x, x ∈ D ∪ TARSKI.singleton a →
      FUNCT_1.apply F x = (if x = a then b else x) := by
    intro x hx
    by_cases hxa : x = a
    · rw [ite_eq_left hxa]; exact (hFv x hx).1 hxa
    · rw [ite_eq_right hxa]; exact (hFv x hx).2 hxa
  have haU : a ∈ D ∪ TARSKI.singleton a := (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
  refine (WELLORD2.are_equipotent_fun _ _).mpr ⟨F, hF, ?_, hFd, ?_⟩
  · intro x y hx hy hxy
    rw [hFd] at hx hy
    rw [hval x hx, hval y hy] at hxy
    by_cases hxa : x = a <;> by_cases hya : y = a
    · rw [hxa, hya]
    · rw [ite_eq_left hxa, ite_eq_right hya] at hxy
      have hyD : y ∈ D := by
        rcases (XBOOLE_0.def3 _ _ _).mp hy with h | h
        · exact h
        · exact (hya ((TARSKI.def1 _ _).mp h)).elim
      exact (hb (hxy ▸ hyD)).elim
    · rw [ite_eq_right hxa, ite_eq_left hya] at hxy
      have hxD : x ∈ D := by
        rcases (XBOOLE_0.def3 _ _ _).mp hx with h | h
        · exact h
        · exact (hxa ((TARSKI.def1 _ _).mp h)).elim
      exact (hb (hxy ▸ hxD)).elim
    · rw [ite_eq_right hxa, ite_eq_right hya] at hxy; exact hxy
  · apply eq_of_mem
    intro y
    constructor
    · intro hy
      obtain ⟨x, hxd, hxv⟩ := (FUNCT_1.def3 hF.2).mp hy
      rw [hFd] at hxd
      rw [hxv]
      have hv := hval x hxd
      by_cases hxa : x = a
      · rw [hv, ite_eq_left hxa]
        exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
      · rw [hv, ite_eq_right hxa]
        rcases (XBOOLE_0.def3 _ _ _).mp hxd with h | h
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl h)
        · exact (hxa ((TARSKI.def1 _ _).mp h)).elim
    · intro hy
      rcases (XBOOLE_0.def3 _ _ _).mp hy with hyD | hyb
      · have hyU : y ∈ D ∪ TARSKI.singleton a := (XBOOLE_0.def3 _ _ _).mpr (Or.inl hyD)
        have hya : y ≠ a := fun h => ha (h ▸ hyD)
        refine (FUNCT_1.def3 hF.2).mpr ⟨y, hFd.symm ▸ hyU, ?_⟩
        rw [hval y hyU, ite_eq_right hya]
      · have hyb' : y = b := (TARSKI.def1 _ _).mp hyb
        refine (FUNCT_1.def3 hF.2).mpr ⟨a, hFd.symm ▸ haU, ?_⟩
        rw [hval a haU, ite_eq_left rfl, hyb']

/-- RFINSEQ:28 (Th28) — swapping the values at two arguments preserves fiberwise equipotence. -/
theorem th28 {f g m n : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (h1 : FUNCT_1.apply f m = FUNCT_1.apply g n) (h2 : FUNCT_1.apply f n = FUNCT_1.apply g m)
    (hm : m ∈ RELAT_1.dom f) (hn : n ∈ RELAT_1.dom f) (hd : RELAT_1.dom f = RELAT_1.dom g)
    (hrest : ∀ k, k ≠ m → k ≠ n → k ∈ RELAT_1.dom f → FUNCT_1.apply f k = FUNCT_1.apply g k) :
    CLASSES1.areFiberwiseEquipotent f g := by
  intro x
  let A := RELAT_1.Coim f x
  let B := RELAT_1.Coim g x
  let D := (A \ TARSKI.singleton m) \ TARSKI.singleton n
  have hmg : m ∈ RELAT_1.dom g := hd ▸ hm
  have hng : n ∈ RELAT_1.dom g := hd ▸ hn
  have hD : ∀ z, z ∈ D ↔ z ∈ A ∧ z ≠ m ∧ z ≠ n := by
    intro z
    constructor
    · intro hz
      obtain ⟨hz1, hzn⟩ := (XBOOLE_0.def5 _ _ _).mp hz
      obtain ⟨hzA, hzm⟩ := (XBOOLE_0.def5 _ _ _).mp hz1
      exact ⟨hzA, fun h => hzm ((TARSKI.def1 _ _).mpr h), fun h => hzn ((TARSKI.def1 _ _).mpr h)⟩
    · rintro ⟨hzA, hzm, hzn⟩
      exact (XBOOLE_0.def5 _ _ _).mpr
        ⟨(XBOOLE_0.def5 _ _ _).mpr ⟨hzA, fun h => hzm ((TARSKI.def1 _ _).mp h)⟩,
          fun h => hzn ((TARSKI.def1 _ _).mp h)⟩
  have hDB : ∀ z, z ∈ D ↔ z ∈ B ∧ z ≠ m ∧ z ≠ n := by
    intro z
    rw [hD]
    constructor
    · rintro ⟨hzA, hzm, hzn⟩
      obtain ⟨hzd, hzv⟩ := (mem_coim hf).mp hzA
      exact ⟨(mem_coim hg).mpr ⟨hd ▸ hzd, (hrest z hzm hzn hzd).symm.trans hzv⟩, hzm, hzn⟩
    · rintro ⟨hzB, hzm, hzn⟩
      obtain ⟨hzd, hzv⟩ := (mem_coim hg).mp hzB
      have hzd' : z ∈ RELAT_1.dom f := hd.symm ▸ hzd
      exact ⟨(mem_coim hf).mpr ⟨hzd', (hrest z hzm hzn hzd').trans hzv⟩, hzm, hzn⟩
  have hmA : m ∈ A ↔ FUNCT_1.apply f m = x :=
    ⟨fun h => ((mem_coim hf).mp h).2, fun h => (mem_coim hf).mpr ⟨hm, h⟩⟩
  have hnA : n ∈ A ↔ FUNCT_1.apply f n = x :=
    ⟨fun h => ((mem_coim hf).mp h).2, fun h => (mem_coim hf).mpr ⟨hn, h⟩⟩
  have hmB : m ∈ B ↔ FUNCT_1.apply f n = x :=
    ⟨fun h => h2 ▸ ((mem_coim hg).mp h).2, fun h => (mem_coim hg).mpr ⟨hmg, h2.symm.trans h⟩⟩
  have hnB : n ∈ B ↔ FUNCT_1.apply f m = x :=
    ⟨fun h => h1 ▸ ((mem_coim hg).mp h).2, fun h => (mem_coim hg).mpr ⟨hng, h1.symm.trans h⟩⟩
  have hmD : m ∉ D := fun h => ((hD m).mp h).2.1 rfl
  have hnD : n ∉ D := fun h => ((hD n).mp h).2.2 rfl
  have shape : ∀ S, (∀ z, z ∈ D ↔ z ∈ S ∧ z ≠ m ∧ z ≠ n) →
      (m ∈ S → n ∈ S → S = (D ∪ TARSKI.singleton m) ∪ TARSKI.singleton n) ∧
      (m ∉ S → n ∉ S → S = D) ∧
      (m ∈ S → n ∉ S → S = D ∪ TARSKI.singleton m) ∧
      (m ∉ S → n ∈ S → S = D ∪ TARSKI.singleton n) := by
    intro S hS
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hms hns
      apply eq_of_mem; intro z
      constructor
      · intro hz
        by_cases hzm : z = m
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr hzm))))
        · by_cases hzn : z = n
          · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr hzn))
          · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def3 _ _ _).mpr (Or.inl ((hS z).mpr ⟨hz, hzm, hzn⟩))))
      · intro hz
        rcases (XBOOLE_0.def3 _ _ _).mp hz with hz | hz
        · rcases (XBOOLE_0.def3 _ _ _).mp hz with hz | hz
          · exact ((hS z).mp hz).1
          · exact ((TARSKI.def1 _ _).mp hz) ▸ hms
        · exact ((TARSKI.def1 _ _).mp hz) ▸ hns
    · intro hms hns
      apply eq_of_mem; intro z
      constructor
      · intro hz
        exact (hS z).mpr ⟨hz, fun h => hms (h ▸ hz), fun h => hns (h ▸ hz)⟩
      · intro hz
        refine (hS z).mp hz |>.1
    · intro hms hns
      apply eq_of_mem; intro z
      constructor
      · intro hz
        by_cases hzm : z = m
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr hzm))
        · by_cases hzn : z = n
          · exact (hns (hzn ▸ hz)).elim
          · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((hS z).mpr ⟨hz, hzm, hzn⟩))
      · intro hz
        rcases (XBOOLE_0.def3 _ _ _).mp hz with hz | hz
        · exact ((hS z).mp hz).1
        · exact ((TARSKI.def1 _ _).mp hz) ▸ hms
    · intro hms hns
      apply eq_of_mem; intro z
      constructor
      · intro hz
        by_cases hzn : z = n
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr hzn))
        · by_cases hzm : z = m
          · exact (hms (hzm ▸ hz)).elim
          · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((hS z).mpr ⟨hz, hzm, hzn⟩))
      · intro hz
        rcases (XBOOLE_0.def3 _ _ _).mp hz with hz | hz
        · exact ((hS z).mp hz).1
        · exact ((TARSKI.def1 _ _).mp hz) ▸ hns
  obtain ⟨sA1, sA2, sA3, sA4⟩ := shape A hD
  obtain ⟨sB1, sB2, sB3, sB4⟩ := shape B hDB
  show CARD_1.card A = CARD_1.card B
  by_cases hma : m ∈ A <;> by_cases hna : n ∈ A
  · have hmB' : m ∈ B := hmB.mpr (hnA.mp hna)
    have hnB' : n ∈ B := hnB.mpr (hmA.mp hma)
    rw [sA1 hma hna, sB1 hmB' hnB']
  · have hmB' : m ∉ B := fun h => hna (hnA.mpr (hmB.mp h))
    have hnB' : n ∈ B := hnB.mpr (hmA.mp hma)
    rw [sA3 hma hna, sB4 hmB' hnB']
    exact (CARD_1.th5 _ _).mp (union_singleton_equipotent hmD hnD)
  · have hmB' : m ∈ B := hmB.mpr (hnA.mp hna)
    have hnB' : n ∉ B := fun h => hma (hmA.mpr (hnB.mp h))
    rw [sA4 hma hna, sB3 hmB' hnB']
    exact (CARD_1.th5 _ _).mp (union_singleton_equipotent hnD hmD)
  · have hmB' : m ∉ B := fun h => hna (hnA.mpr (hmB.mp h))
    have hnB' : n ∉ B := fun h => hma (hmA.mpr (hnB.mp h))
    rw [sA2 hma hna, sB2 hmB' hnB']



/-- RFINSEQ:29 (Th29) — len (f /^ k) = len f -' k. -/
theorem th29 {D f k : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequenceOf D f) (hk : ORDINAL1.isNatural k) :
    FINSEQ_1.len (drop f k) = XREAL_0.subPlus (FINSEQ_1.len f) k := by
  have hlf := FINSEQ_1.len_isNatural hf.1
  by_cases hle : k ≤ᵉ FINSEQ_1.len f
  · rw [(def1_pos hf.1 hk hle).1]
    exact (XREAL_1.th233 (nat_isReal hlf) (nat_isReal hk) hle).symm
  · have hlt : FINSEQ_1.len f <ᵉ k := lt_of_not_le (nat_isReal hk) (nat_isReal hlf) hle
    rw [drop_eq_empty_of_lt hf.1 hk hlt, FINSEQ_1.len_empty, XREAL_0.def2]
    have hneg := XREAL_1.th49 (nat_isReal hlf) (nat_isReal hk) hlt
    rw [ite_eq_right]
    intro h0
    exact hneg.2 (le_antisymm_r (XREAL_0.sub_isReal (nat_isReal hlf) (nat_isReal hk)) zero_isReal hneg.1 h0)



/-- RFINSEQ:30 (Th30) — if x ∈ dom g and f, g are fiberwise equipotent, some y ∈ dom g has f.x = g.y. -/
theorem th30 {f g x : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hg : FINSEQ_1.isFinSequence g)
    (hx : x ∈ RELAT_1.dom g) (hfg : CLASSES1.areFiberwiseEquipotent f g) :
    ∃ y, y ∈ RELAT_1.dom g ∧ FUNCT_1.apply f x = FUNCT_1.apply g y := by
  obtain ⟨P, hP, hfeq⟩ := (th4 hf hg).mp hfg
  have hne : RELAT_1.dom g ≠ ∅ := fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hx)
  have hdomP : RELAT_1.dom P = RELAT_1.dom g := FUNCT_2.functionOf_dom_eq hP.1 hne
  have hxP : x ∈ RELAT_1.dom P := hdomP.symm ▸ hx
  refine ⟨FUNCT_1.apply P x, ?_, ?_⟩
  · exact FUNCT_2.th5 hP.1 hne hx
  · rw [hfeq, FUNCT_1.th13 (FUNCT_2.functionOf_isFunction hP.1).2 hg.1.2 hxP]

/-- RFINSEQ:31 (Th31) — f, g fiberwise equipotent iff h^f, h^g are. -/
theorem th31 {f g h : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hg : FINSEQ_1.isFinSequence g) (hh : FINSEQ_1.isFinSequence h) :
    CLASSES1.areFiberwiseEquipotent f g ↔
      CLASSES1.areFiberwiseEquipotent (h ^ᶠ f) (h ^ᶠ g) := by
  constructor
  · intro hfg x
    rw [coim_card_concat hh hf, coim_card_concat hh hg, hfg x]
  · intro hfg x
    have e1 := coim_card_concat hh hf (x := x)
    have e2 := coim_card_concat hh hg (x := x)
    have hc := hfg x
    rw [e1, e2] at hc
    rw [XCMPLX_0.add_comm (nat_isComplex (coim_card_nat hh)) (nat_isComplex (coim_card_nat hf)),
      XCMPLX_0.add_comm (nat_isComplex (coim_card_nat hh)) (nat_isComplex (coim_card_nat hg))] at hc
    exact cancel_right (coim_card_nat hf) (coim_card_nat hg) (coim_card_nat hh) hc



private theorem add_le_add_left_nat {a b c : TarskiSet.{u}} (ha : ORDINAL1.isNatural a)
    (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c) (h : a ≤ᵉ b) : c +ᶜ a ≤ᵉ c +ᶜ b := by
  rw [XCMPLX_0.add_comm (nat_isComplex hc) (nat_isComplex ha),
    XCMPLX_0.add_comm (nat_isComplex hc) (nat_isComplex hb)]
  exact (XREAL_1.th6 (nat_isReal ha) (nat_isReal hb) (nat_isReal hc)).mp h

private theorem lt_add_of_one_le {n i : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hi : ORDINAL1.isNatural i) (h1 : FUNCT_3.one ≤ᵉ i) : n <ᵉ n +ᶜ i := by
  have hn1i : n +ᶜ FUNCT_3.one ≤ᵉ n +ᶜ i := add_le_add_left_nat one_isNatural hi hn h1
  exact ⟨le_trans_r (nat_isReal hn) (nat_isReal (NAT_1.add_isNatural hn one_isNatural))
      (nat_isReal (NAT_1.add_isNatural hn hi)) (le_succ_self hn) hn1i,
    fun h => (lt_succ_self hn).2 (le_antisymm_r (nat_isReal hn)
      (nat_isReal (NAT_1.add_isNatural hn one_isNatural)) (le_succ_self hn)
        (le_trans_r (nat_isReal (NAT_1.add_isNatural hn one_isNatural))
          (nat_isReal (NAT_1.add_isNatural hn hi)) (nat_isReal hn) hn1i (h ▸ le_refl_r (nat_isReal hn))))⟩

/-- RFINSEQ:32 (Th32) — if f, g agree on [1,m] and on (n, len f], and m < j ≤ n,
some k with m < k ≤ n has f.j = g.k. -/
theorem th32 {f g m n j : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hg : FINSEQ_1.isFinSequence g)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) (hj : ORDINAL1.isNatural j)
    (hfg : CLASSES1.areFiberwiseEquipotent f g) (hmn : m ≤ᵉ n) (hnl : n ≤ᵉ FINSEQ_1.len f)
    (hpre : ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i ≤ᵉ m →
      FUNCT_1.apply f i = FUNCT_1.apply g i)
    (hsuf : ∀ i, ORDINAL1.isNatural i → n <ᵉ i → i ≤ᵉ FINSEQ_1.len f →
      FUNCT_1.apply f i = FUNCT_1.apply g i)
    (hmj : m <ᵉ j) (hjn : j ≤ᵉ n) :
    ∃ k, ORDINAL1.isNatural k ∧ m <ᵉ k ∧ k ≤ᵉ n ∧ FUNCT_1.apply f j = FUNCT_1.apply g k := by
  have hlf := FINSEQ_1.len_isNatural hf
  have hleneq : FINSEQ_1.len f = FINSEQ_1.len g := (th3 hf hg hfg).1
  let m3 := FINSEQ_1.len f -ᶜ n
  have hm3 : ORDINAL1.isNatural m3 := sub_isNatural hlf hn hnl
  have hsplitf : FINSEQ_1.len f = n +ᶜ m3 := by
    rw [XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex hm3)]
    exact (sub_add_nat hlf hn).symm
  have hsplitg : FINSEQ_1.len g = n +ᶜ m3 := hleneq.symm.trans hsplitf
  obtain ⟨s1, r1, hs1, hr1, hls1, hlr1, hfcat⟩ := FINSEQ_2.th22 hf hn hm3 hsplitf
  obtain ⟨s2, r2, hs2, hr2, hls2, hlr2, hgcat⟩ := FINSEQ_2.th22 hg hn hm3 hsplitg
  have hr_eq : r1 = r2 := by
    apply FINSEQ_2.th9 hr1 hr2 (hlr1.trans hlr2.symm)
    intro i hi hid
    have hidm := dom_mem hr1 hid
    have hid2 : i ∈ RELAT_1.dom r2 :=
      mem_dom_of hr2 hi hidm.2.1 (by rw [hlr2, ← hlr1]; exact hidm.2.2)
    have hni : ORDINAL1.isNatural (n +ᶜ i) := NAT_1.add_isNatural hn hi
    have hgt : n <ᵉ n +ᶜ i := lt_add_of_one_le hn hi hidm.2.1
    have hile : i ≤ᵉ m3 := hlr1 ▸ hidm.2.2
    have hle : n +ᶜ i ≤ᵉ FINSEQ_1.len f := hsplitf ▸ add_le_add_left_nat hi hm3 hn hile
    have e1 : FUNCT_1.apply r1 i = FUNCT_1.apply f (n +ᶜ i) := by
      rw [hfcat, ← hls1]; exact ((FINSEQ_1.def7 hs1 hr1).2.2 i hid).symm
    have e2 : FUNCT_1.apply r2 i = FUNCT_1.apply g (n +ᶜ i) := by
      rw [hgcat, ← hls2]; exact ((FINSEQ_1.def7 hs2 hr2).2.2 i hid2).symm
    rw [e1, e2]
    exact hsuf _ hni hgt hle
  have hs_fw : CLASSES1.areFiberwiseEquipotent s1 s2 := by
    have h := hfg
    rw [hfcat, hgcat, hr_eq] at h
    exact (th1 hs1 hs2 hr2).mpr h
  let m2 := n -ᶜ m
  have hm2 : ORDINAL1.isNatural m2 := sub_isNatural hn hm hmn
  have hns : n = m +ᶜ m2 := by
    rw [XCMPLX_0.add_comm (nat_isComplex hm) (nat_isComplex hm2)]
    exact (sub_add_nat hn hm).symm
  obtain ⟨p1, q1, hp1, hq1, hlp1, hlq1, hs1cat⟩ := FINSEQ_2.th22 hs1 hm hm2 (hls1.trans hns)
  obtain ⟨p2, q2, hp2, hq2, hlp2, hlq2, hs2cat⟩ := FINSEQ_2.th22 hs2 hm hm2 (hls2.trans hns)
  have hf3 : f = p1 ^ᶠ (q1 ^ᶠ r1) := by rw [hfcat, hs1cat, FINSEQ_1.th32 hp1 hq1 hr1]
  have hg3 : g = p2 ^ᶠ (q2 ^ᶠ r2) := by rw [hgcat, hs2cat, FINSEQ_1.th32 hp2 hq2 hr2]
  have hp_eq : p1 = p2 := by
    apply FINSEQ_2.th9 hp1 hp2 (hlp1.trans hlp2.symm)
    intro i hi hid
    have hidm := dom_mem hp1 hid
    have hid2 : i ∈ RELAT_1.dom p2 :=
      mem_dom_of hp2 hi hidm.2.1 (by rw [hlp2, ← hlp1]; exact hidm.2.2)
    have him : i ≤ᵉ m := hlp1 ▸ hidm.2.2
    have e1 : FUNCT_1.apply p1 i = FUNCT_1.apply f i := by
      rw [hf3]; exact ((FINSEQ_1.def7 hp1 (FINSEQ_1.concat_isFinSequence hq1 hr1)).2.1 i hid).symm
    have e2 : FUNCT_1.apply p2 i = FUNCT_1.apply g i := by
      rw [hg3]; exact ((FINSEQ_1.def7 hp2 (FINSEQ_1.concat_isFinSequence hq2 hr2)).2.1 i hid2).symm
    rw [e1, e2]
    exact hpre i hi hidm.2.1 him
  have hq_fw : CLASSES1.areFiberwiseEquipotent q1 q2 := by
    have h := hs_fw
    rw [hs1cat, hs2cat, hp_eq] at h
    exact (th31 hq1 hq2 hp2).mpr h
  let xx := j -ᶜ m
  have hmj_le : m ≤ᵉ j := hmj.1
  have hxx : ORDINAL1.isNatural xx := sub_isNatural hj hm hmj_le
  have h1x : FUNCT_3.one ≤ᵉ xx := one_le_sub_of_lt hj hm hmj
  have hxle : xx ≤ᵉ m2 := by
    have := sub_le_sub_right hj hn hm hjn
    exact this
  have hxd : xx ∈ RELAT_1.dom q2 := mem_dom_of hq2 hxx h1x (hlq2 ▸ hxle)
  obtain ⟨y, hyd, hyv⟩ := th30 hq1 hq2 hxd hq_fw
  have hy := dom_mem hq2 hyd
  have hyN : ORDINAL1.isNatural y := hy.1
  let k := m +ᶜ y
  have hk : ORDINAL1.isNatural k := NAT_1.add_isNatural hm hyN
  refine ⟨k, hk, ?_, ?_, ?_⟩
  · have := lt_add_of_one_le hm hyN hy.2.1
    exact this
  · have hyle : y ≤ᵉ m2 := hlq2 ▸ hy.2.2
    have := add_le_add_left_nat hyN hm2 hm hyle
    rw [← hns] at this
    exact this
  · have hjd : xx ∈ RELAT_1.dom q1 := by
      apply mem_dom_of hq1 hxx h1x
      rw [hlq1]; exact hxle
    have hj_eq : j = m +ᶜ xx := by
      rw [XCMPLX_0.add_comm (nat_isComplex hm) (nat_isComplex hxx)]
      exact (sub_add_nat hj hm).symm
    have h1j : FUNCT_3.one ≤ᵉ j := by
      by_cases hj0 : j = ∅
      · exact (hmj.2 (le_antisymm_r (nat_isReal hm) (nat_isReal hj)
          hmj.1 (hj0 ▸ NAT_1.th2 hm))).elim
      · exact nat_one_le_of_ne_zero hj hj0
    have hjs : j ∈ RELAT_1.dom s1 := mem_dom_of hs1 hj h1j (by rw [hls1]; exact hjn)
    have e1 : FUNCT_1.apply f j = FUNCT_1.apply q1 xx := by
      rw [hfcat, (FINSEQ_1.def7 hs1 hr1).2.1 j hjs, hs1cat, hj_eq, ← hlp1]
      exact (FINSEQ_1.def7 hp1 hq1).2.2 xx hjd
    have hks : k ∈ RELAT_1.dom s2 := FINSEQ_1.th28 hp2 hq2 hyd |> fun h => by
      rw [← hs2cat, hlp2] at h; exact h
    have e2 : FUNCT_1.apply q2 y = FUNCT_1.apply g k := by
      rw [hgcat, (FINSEQ_1.def7 hs2 hr2).2.1 k hks, hs2cat]
      show _ = FUNCT_1.apply (p2 ^ᶠ q2) (m +ᶜ y)
      rw [← hlp2]
      exact ((FINSEQ_1.def7 hp2 hq2).2.2 y hyd).symm
    rw [e1, hyv, e2]



/-- RFINSEQ:33 (Th33) — every finite sequence of INT is fiberwise equipotent to a
non-increasing finite sequence of INT. -/
theorem th33 {t : TarskiSet.{u}} (ht : FINSEQ_1.isFinSequenceOf NUMBERS.INT t) :
    ∃ u, FINSEQ_1.isFinSequenceOf NUMBERS.REAL u ∧ CLASSES1.areFiberwiseEquipotent t u ∧
      FINSEQ_1.isFinSequenceOf NUMBERS.INT u ∧ VALUED_0.isNonIncreasing u := by
  have htR := FINSEQ_3.th117 ht
  obtain ⟨u, hu, hni, htu⟩ := th22 htR
  refine ⟨u, hu, htu, ⟨hu.1, ?_⟩, hni⟩
  have hr := CLASSES1.th75 ht.1.1 hu.1.1 htu
  rw [← hr]
  exact ht.2


end RFINSEQ
