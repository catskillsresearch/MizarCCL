module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.ENUMSET1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_4
public import MizarCCL.FUNCT_5
public import MizarCCL.FUNCT_6
public import MizarCCL.FUNCOP_1
public import MizarCCL.BINOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.ORDINAL2
public import MizarCCL.ARYTM_0
public import MizarCCL.ARYTM_2
public import MizarCCL.XCMPLX_1
public import MizarCCL.REAL_1
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.CARD_3
public import MizarCCL.FINSET_1
public import MizarCCL.WELLORD2
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQOP
public import MizarCCL.EQREL_1

/-!
# Mizar FINSEQ_3 — Non-contiguous Substrings and One-to-one Finite Sequences

Translated from vendor/mml/finseq_3.miz (Wojciech A. Trybulec, 1990).
Covers all 4 definitions (subseqDiff p - A def1, Del def2, ExtendRel def3,
isRepresentativesFS def4) and all 150 active numbered theorems (th1–th152,
with th27–th28 canceled in MML).
-/

@[expose] public section

namespace FINSEQ_3

universe u

open XBOOLE_0

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Local helpers -/

private theorem eq_of_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem eq_of_mem {A B : TarskiSet.{u}} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  eq_of_sub (fun x hx => (h x).mp hx) (fun x hx => (h x).mpr hx)

private theorem nat_mem_omega {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n ∈ ORDINAL1.omega :=
  (ORDINAL1.def12 n).mp hn

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  XREAL_0.natural_isReal hn

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XCMPLX_0.isComplex n :=
  XREAL_0.real_isComplex (nat_isReal hn)

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XXREAL_0.isExtReal n :=
  XXREAL_0.real_isExtReal (nat_isReal hn)

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  (ORDINAL1.def12 ∅).mpr ORDINAL1.def11.2.1

private theorem one_eq_num1 : (FUNCT_3.one : TarskiSet.{u}) = CARD_1.num1 := by
  apply eq_of_mem; intro x
  show x ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ x ∈ ORDINAL1.succ (∅ : TarskiSet.{u})
  rw [TARSKI.def1, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
  exact ⟨Or.inr, fun h => h.elim (fun h0 => ((XBOOLE_0.empty_iff x).mp h0).elim) id⟩

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_num1]
  exact (ORDINAL1.def12 _).mpr ((ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1)

private theorem num_succ_isNatural {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ORDINAL1.isNatural (ORDINAL1.succ n) :=
  (ORDINAL1.def12 _).mpr ((ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 n (nat_mem_omega hn))

private theorem num2_isNatural : ORDINAL1.isNatural (CARD_1.num2 : TarskiSet.{u}) :=
  num_succ_isNatural (one_eq_num1 ▸ one_isNatural)
private theorem num3_isNatural : ORDINAL1.isNatural (CARD_1.num3 : TarskiSet.{u}) := num_succ_isNatural num2_isNatural
private theorem num4_isNatural : ORDINAL1.isNatural (CARD_1.num4 : TarskiSet.{u}) := num_succ_isNatural num3_isNatural
private theorem num5_isNatural : ORDINAL1.isNatural (CARD_1.num5 : TarskiSet.{u}) := num_succ_isNatural num4_isNatural
private theorem num6_isNatural : ORDINAL1.isNatural (CARD_1.num6 : TarskiSet.{u}) := num_succ_isNatural num5_isNatural
private theorem num7_isNatural : ORDINAL1.isNatural (CARD_1.num7 : TarskiSet.{u}) := num_succ_isNatural num6_isNatural
private theorem num8_isNatural : ORDINAL1.isNatural (CARD_1.num8 : TarskiSet.{u}) := num_succ_isNatural num7_isNatural

private theorem succ_eq_add_one {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ORDINAL1.succ n = n +ᶜ FUNCT_3.one := by
  have hnP : n ∈ ARYTM_2.REALplus := ARYTM_2.th2 n (nat_mem_omega hn)
  have h1P : (FUNCT_3.one : TarskiSet.{u}) ∈ ARYTM_2.REALplus := ARYTM_2.th20.{u, u}.2
  rw [XCMPLX_0.add_real (nat_isReal hn) (nat_isReal one_isNatural), ARYTM_0.add_pos_pos hnP h1P,
      ARYTM_2.lm47 (ARYTM_2.lm5 n (nat_mem_omega hn))
                   (ARYTM_2.lm5 FUNCT_3.one (nat_mem_omega one_isNatural)),
      ← ARYTM_2.lm45 (nat_mem_omega hn) (nat_mem_omega one_isNatural), NUMBERS.lm2,
      ORDINAL2.th28 (ORDINAL1.natural_isOrdinal hn) (ORDINAL1.natural_isOrdinal zero_isNatural),
      ORDINAL2.th27 (ORDINAL1.natural_isOrdinal hn)]

private theorem mem_seg_isNatural {n k : TarskiSet.{u}} (hk : k ∈ FINSEQ_1.Seg n) :
    ORDINAL1.isNatural k :=
  ((FINSEQ_1.def1 n k).mp hk).1

private theorem nat_le_refl {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) : a ≤ᵉ a :=
  XXREAL_0.le_refl (nat_isExtReal ha)

private theorem nat_le_antisymm {a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (nat_isExtReal ha) (nat_isExtReal hb) h1 h2

private theorem nat_le_trans {a b c : TarskiSet.{u}} (ha : ORDINAL1.isNatural a)
    (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c) (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (nat_isExtReal ha) (nat_isExtReal hb) (nat_isExtReal hc) h1 h2

private theorem nat_lt_of_le_of_lt {a b c : TarskiSet.{u}} (ha : ORDINAL1.isNatural a)
    (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c) (h1 : a ≤ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨nat_le_trans ha hb hc h1 h2.1, fun heq => h2.2 (nat_le_antisymm hb hc h2.1 (heq ▸ h1))⟩

private theorem nat_lt_of_lt_of_le {a b c : TarskiSet.{u}} (ha : ORDINAL1.isNatural a)
    (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c) (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c :=
  ⟨nat_le_trans ha hb hc h1.1 h2, fun heq => h1.2 (nat_le_antisymm ha hb h1.1 (heq ▸ h2))⟩

private theorem nat_lt_trans {a b c : TarskiSet.{u}} (ha : ORDINAL1.isNatural a)
    (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c) (h1 : a <ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  nat_lt_of_lt_of_le ha hb hc h1 h2.1

private theorem nat_zero_le {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : (∅ : TarskiSet.{u}) ≤ᵉ n :=
  NAT_1.th2 hn

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one := by
  refine ⟨NAT_1.th2 one_isNatural, fun h => ?_⟩
  have h01 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 ∅ ∅).mpr rfl
  exact (XBOOLE_0.empty_iff ∅).mp (h ▸ h01)

private theorem nat_add_zero {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n +ᶜ (∅ : TarskiSet.{u}) = n := by
  rw [XCMPLX_0.add_real (nat_isReal hn) (nat_isReal zero_isNatural)]
  exact ARYTM_0.th11 (nat_isReal hn) (nat_isReal zero_isNatural) rfl

private theorem nat_zero_add {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : (∅ : TarskiSet.{u}) +ᶜ n = n := by
  rw [XCMPLX_0.add_comm (nat_isComplex zero_isNatural) (nat_isComplex hn)]; exact nat_add_zero hn

private theorem nat_add_left_cancel {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h : a +ᶜ b = a +ᶜ c) : b = c := by
  rw [XCMPLX_0.add_comm (nat_isComplex ha) (nat_isComplex hb),
      XCMPLX_0.add_comm (nat_isComplex ha) (nat_isComplex hc)] at h
  exact XCMPLX_1.th2 (nat_isComplex hb) (nat_isComplex hc) (nat_isComplex ha) h

private theorem nat_add_sub_cancel {a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    (a +ᶜ b) -ᶜ b = a :=
  (XCMPLX_1.th26 (nat_isComplex ha) (nat_isComplex hb)).symm

private theorem nat_sub_add_cancel {a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    (a -ᶜ b) +ᶜ b = a :=
  (XCMPLX_1.th27 (nat_isComplex ha) (nat_isComplex hb)).symm

private theorem nat_le_total {a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    a ≤ᵉ b ∨ b ≤ᵉ a := by
  refine NAT_1.sch_NatInd (fun b => a ≤ᵉ b ∨ b ≤ᵉ a) (Or.inr (NAT_1.th2 ha)) ?_ b hb
  intro k hk ih
  rcases ih with h | h
  · exact Or.inl (NAT_1.th12 ha hk one_isNatural h)
  · by_cases heq : k = a
    · rw [heq]; exact Or.inl (NAT_1.th11 ha one_isNatural)
    · right
      rcases NAT_1.th6 ha with rfl | ⟨m, hm, rfl⟩
      · exact (heq (nat_le_antisymm hk zero_isNatural h (NAT_1.th2 hk))).elim
      · have hkm : k ≤ᵉ m := (NAT_1.th13 hk hm).mp ⟨h, heq⟩
        exact (XREAL_1.th6 (nat_isReal hk) (nat_isReal hm) (nat_isReal one_isNatural)).mp hkm

private theorem nat_one_le_of_ne_zero {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (h0 : n ≠ ∅) :
    FUNCT_3.one ≤ᵉ n := by
  rcases NAT_1.th6 hn with rfl | ⟨m, hm, rfl⟩
  · exact (h0 rfl).elim
  · rw [XCMPLX_0.add_comm (nat_isComplex hm) (nat_isComplex one_isNatural)]
    exact NAT_1.th11 one_isNatural hm

private theorem nat_le_add_right {a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    a ≤ᵉ a +ᶜ b :=
  NAT_1.th11 ha hb

private theorem seg_add_one {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSEQ_1.Seg (n +ᶜ FUNCT_3.one) = FINSEQ_1.Seg n ∪ TARSKI.singleton (n +ᶜ FUNCT_3.one) :=
  (FINSEQ_1.th9 hn).symm

private theorem nonempty_ex {A : TarskiSet.{u}} (h : A ≠ ∅) : ∃ x, x ∈ A :=
  Classical.byContradiction fun hnot => h (eq_of_sub (fun x hx => (hnot ⟨x, hx⟩).elim) XBOOLE_1.th2)

private theorem not_mem_self (x : TarskiSet.{u}) : x ∉ x := fun h => by
  obtain ⟨y, hy, hdisj⟩ := TARSKI.th2 (X := TARSKI.singleton x) ((TARSKI.def1 x x).mpr rfl)
  rw [(TARSKI.def1 x y).mp hy] at hdisj
  exact hdisj ⟨x, (TARSKI.def1 x x).mpr rfl, h⟩

private theorem invimage_iff {f A x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    x ∈ RELAT_1.invimage f A ↔ x ∈ RELAT_1.dom f ∧ FUNCT_1.apply f x ∈ A := by
  rw [RELAT_1.def14]
  constructor
  · rintro ⟨y, hxy, hyA⟩
    have ⟨hxd, heq⟩ := (FUNCT_1.th1 hf.2).mp hxy
    exact ⟨hxd, heq ▸ hyA⟩
  · rintro ⟨hxd, hfxA⟩
    exact ⟨FUNCT_1.apply f x, (FUNCT_1.th1 hf.2).mpr ⟨hxd, rfl⟩, hfxA⟩

private theorem seg_succ {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSEQ_1.Seg (ORDINAL1.succ n) = FINSEQ_1.Seg n ∪ TARSKI.singleton (ORDINAL1.succ n) := by
  rw [succ_eq_add_one hn]; exact seg_add_one hn

private theorem finSeq_eq_of_len_apply {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hlen : FINSEQ_1.len p = FINSEQ_1.len q)
    (hval : ∀ k, k ∈ FINSEQ_1.Seg (FINSEQ_1.len p) → FUNCT_1.apply p k = FUNCT_1.apply q k) : p = q :=
  FINSEQ_1.th14 hp hq hlen (fun k hkN h1 h2 => hval k ((FINSEQ_1.th1 hkN).mpr ⟨h1, h2⟩))

/-! ## Seg concrete sets and arithmetic (Th1–Th21) -/

/-- FINSEQ_3:1 (Th1) — Seg 3 = {1, 2, 3}. -/
theorem th1 : FINSEQ_1.Seg CARD_1.num3 = ENUMSET1.enumset3 CARD_1.num1 CARD_1.num2 CARD_1.num3 := by
  change FINSEQ_1.Seg (ORDINAL1.succ CARD_1.num2) = _
  rw [seg_succ num2_isNatural, FINSEQ_1.th2.2]
  apply eq_of_mem; intro x
  rw [XBOOLE_0.def3, TARSKI.def2, TARSKI.def1, ENUMSET1.def1, one_eq_num1]
  exact ⟨fun h => h.elim (fun h12 => h12.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr),
         fun h => h.elim (Or.inl ∘ Or.inl) (fun h23 => h23.elim (Or.inl ∘ Or.inr) Or.inr)⟩

/-- FINSEQ_3:2 (Th2) — Seg 4 = {1, 2, 3, 4}. -/
theorem th2 : FINSEQ_1.Seg CARD_1.num4 = ENUMSET1.enumset4 CARD_1.num1 CARD_1.num2 CARD_1.num3 CARD_1.num4 := by
  change FINSEQ_1.Seg (ORDINAL1.succ CARD_1.num3) = _
  rw [seg_succ num3_isNatural, th1]
  apply eq_of_mem; intro x
  rw [XBOOLE_0.def3, ENUMSET1.def1, TARSKI.def1, ENUMSET1.def2]
  exact ⟨fun h => h.elim (fun h123 => h123.elim Or.inl (fun h23 => h23.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl))) (Or.inr ∘ Or.inr ∘ Or.inr),
         fun h => h.elim (Or.inl ∘ Or.inl) (fun h234 => h234.elim (Or.inl ∘ Or.inr ∘ Or.inl) (fun h34 => h34.elim (Or.inl ∘ Or.inr ∘ Or.inr) Or.inr))⟩

/-- FINSEQ_3:3 (Th3) — Seg 5 = {1, 2, 3, 4, 5}. -/
theorem th3 : FINSEQ_1.Seg CARD_1.num5 = ENUMSET1.enumset5 CARD_1.num1 CARD_1.num2 CARD_1.num3 CARD_1.num4 CARD_1.num5 := by
  change FINSEQ_1.Seg (ORDINAL1.succ CARD_1.num4) = _
  rw [seg_succ num4_isNatural, th2]
  apply eq_of_mem; intro x
  rw [XBOOLE_0.def3, ENUMSET1.def2, TARSKI.def1, ENUMSET1.def3]
  exact ⟨fun h => by rcases h with ((h1 | h2 | h3 | h4) | h5) <;> first | exact Or.inl h1 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (Or.inl h3)) | exact Or.inr (Or.inr (Or.inr (Or.inl h4))) | exact Or.inr (Or.inr (Or.inr (Or.inr h5))),
         fun h => by rcases h with h1 | h2 | h3 | h4 | h5 <;> first | exact Or.inl (Or.inl h1) | exact Or.inl (Or.inr (Or.inl h2)) | exact Or.inl (Or.inr (Or.inr (Or.inl h3))) | exact Or.inl (Or.inr (Or.inr (Or.inr h4))) | exact Or.inr h5⟩

/-- FINSEQ_3:4 (Th4) — Seg 6 = {1, 2, 3, 4, 5, 6}. -/
theorem th4 : FINSEQ_1.Seg CARD_1.num6 = ENUMSET1.enumset6 CARD_1.num1 CARD_1.num2 CARD_1.num3 CARD_1.num4 CARD_1.num5 CARD_1.num6 := by
  change FINSEQ_1.Seg (ORDINAL1.succ CARD_1.num5) = _
  rw [seg_succ num5_isNatural, th3]
  apply eq_of_mem; intro x
  rw [XBOOLE_0.def3, ENUMSET1.def3, TARSKI.def1, ENUMSET1.def4]
  exact ⟨fun h => by rcases h with ((h1 | h2 | h3 | h4 | h5) | h6) <;> first | exact Or.inl h1 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (Or.inl h3)) | exact Or.inr (Or.inr (Or.inr (Or.inl h4))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6)))),
         fun h => by rcases h with h1 | h2 | h3 | h4 | h5 | h6 <;> first | exact Or.inl (Or.inl h1) | exact Or.inl (Or.inr (Or.inl h2)) | exact Or.inl (Or.inr (Or.inr (Or.inl h3))) | exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h4)))) | exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h5)))) | exact Or.inr h6⟩

/-- FINSEQ_3:5 (Th5) — Seg 7 = {1, 2, 3, 4, 5, 6, 7}. -/
theorem th5 : FINSEQ_1.Seg CARD_1.num7 = ENUMSET1.enumset7 CARD_1.num1 CARD_1.num2 CARD_1.num3 CARD_1.num4 CARD_1.num5 CARD_1.num6 CARD_1.num7 := by
  change FINSEQ_1.Seg (ORDINAL1.succ CARD_1.num6) = _
  rw [seg_succ num6_isNatural, th4]
  apply eq_of_mem; intro x
  rw [XBOOLE_0.def3, ENUMSET1.def4, TARSKI.def1, ENUMSET1.def5]
  exact ⟨fun h => by rcases h with ((h1 | h2 | h3 | h4 | h5 | h6) | h7) <;> first | exact Or.inl h1 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (Or.inl h3)) | exact Or.inr (Or.inr (Or.inr (Or.inl h4))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7))))),
         fun h => by rcases h with h1 | h2 | h3 | h4 | h5 | h6 | h7 <;> first | exact Or.inl (Or.inl h1) | exact Or.inl (Or.inr (Or.inl h2)) | exact Or.inl (Or.inr (Or.inr (Or.inl h3))) | exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h4)))) | exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))) | exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))) | exact Or.inr h7⟩

/-- FINSEQ_3:6 (Th6) — Seg 8 = {1, 2, 3, 4, 5, 6, 7, 8}. -/
theorem th6 : FINSEQ_1.Seg CARD_1.num8 = ENUMSET1.enumset8 CARD_1.num1 CARD_1.num2 CARD_1.num3 CARD_1.num4 CARD_1.num5 CARD_1.num6 CARD_1.num7 CARD_1.num8 := by
  change FINSEQ_1.Seg (ORDINAL1.succ CARD_1.num7) = _
  rw [seg_succ num7_isNatural, th5]
  apply eq_of_mem; intro x
  rw [XBOOLE_0.def3, ENUMSET1.def5, TARSKI.def1, ENUMSET1.def6]
  exact ⟨fun h => by rcases h with ((h1 | h2 | h3 | h4 | h5 | h6 | h7) | h8) <;> first | exact Or.inl h1 | exact Or.inr (Or.inl h2) | exact Or.inr (Or.inr (Or.inl h3)) | exact Or.inr (Or.inr (Or.inr (Or.inl h4))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h8)))))),
         fun h => by rcases h with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 <;> first | exact Or.inl (Or.inl h1) | exact Or.inl (Or.inr (Or.inl h2)) | exact Or.inl (Or.inr (Or.inr (Or.inl h3))) | exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h4)))) | exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))) | exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))) | exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))) | exact Or.inr h8⟩

/-- FINSEQ_3:7 (Th7) — Seg k = ∅ ↔ k ∉ Seg k. -/
theorem th7 {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    FINSEQ_1.Seg k = (∅ : TarskiSet.{u}) ↔ k ∉ FINSEQ_1.Seg k := by
  constructor
  · intro h0 hmem; rw [h0] at hmem; exact (XBOOLE_0.empty_iff k).mp hmem
  · intro hnot
    by_cases hk0 : k = ∅
    · subst hk0; exact FINSEQ_1.seg_zero
    · exact (hnot ((FINSEQ_1.th1 hk).mpr ⟨nat_one_le_of_ne_zero hk hk0, nat_le_refl hk⟩)).elim

/-- FINSEQ_3:8 (Th8) — k + 1 ∉ Seg k. -/
theorem th8 {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    (k +ᶜ FUNCT_3.one) ∉ FINSEQ_1.Seg k := by
  intro h
  have hle := ((FINSEQ_1.th1 (NAT_1.add_isNatural hk one_isNatural)).mp h).2
  have hlt : k <ᵉ k +ᶜ FUNCT_3.one := by
    have := XREAL_1.th8 (nat_isReal zero_isNatural) (nat_isReal one_isNatural) (nat_isReal hk) (nat_isReal hk) zero_lt_one (nat_le_refl hk)
    rw [nat_zero_add hk, XCMPLX_0.add_comm (nat_isComplex one_isNatural) (nat_isComplex hk)] at this; exact this
  exact (nat_lt_of_lt_of_le hk (NAT_1.add_isNatural hk one_isNatural) hk hlt hle).2 rfl

/-- FINSEQ_3:9 (Th9) — k ≠ 0 → k ∈ Seg (k + n). -/
theorem th9 {k n : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n) (hk0 : k ≠ ∅) :
    k ∈ FINSEQ_1.Seg (k +ᶜ n) :=
  (FINSEQ_1.th1 hk).mpr ⟨nat_one_le_of_ne_zero hk hk0, nat_le_add_right hk hn⟩

/-- FINSEQ_3:10 (Th10) — k + n ∈ Seg k → n = 0. -/
theorem th10 {k n : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n)
    (h : (k +ᶜ n) ∈ FINSEQ_1.Seg k) : n = ∅ := by
  have hle := ((FINSEQ_1.th1 (NAT_1.add_isNatural hk hn)).mp h).2
  by_cases hn0 : n = ∅
  · exact hn0
  · exfalso
    have hlt : (∅ : TarskiSet.{u}) <ᵉ n := ⟨nat_zero_le hn, fun h0 => hn0 h0.symm⟩
    have hlt2 := XREAL_1.th8 (nat_isReal zero_isNatural) (nat_isReal hn) (nat_isReal hk) (nat_isReal hk) hlt (nat_le_refl hk)
    rw [nat_zero_add hk, XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex hk)] at hlt2
    exact (nat_lt_of_lt_of_le hk (NAT_1.add_isNatural hk hn) hk hlt2 hle).2 rfl

/-- FINSEQ_3:11 (Th11) — k < n → k + 1 ∈ Seg n. -/
theorem th11 {k n : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n) (h : k <ᵉ n) :
    (k +ᶜ FUNCT_3.one) ∈ FINSEQ_1.Seg n := by
  have hk1 := NAT_1.add_isNatural hk one_isNatural
  refine (FINSEQ_1.th1 hk1).mpr ⟨?_, ?_⟩
  · have := XREAL_1.th7 (nat_isReal zero_isNatural) (nat_isReal hk) (nat_isReal one_isNatural) (nat_isReal one_isNatural) (nat_zero_le hk) (nat_le_refl one_isNatural)
    rwa [nat_zero_add one_isNatural] at this
  · rcases NAT_1.th6 hn with rfl | ⟨m, hm, rfl⟩
    · exact ((nat_lt_of_le_of_lt zero_isNatural hk zero_isNatural (nat_zero_le hk) h).2 rfl).elim
    · exact (XREAL_1.th6 (nat_isReal hk) (nat_isReal hm) (nat_isReal one_isNatural)).mp ((NAT_1.th13 hk hm).mp h)


/-- FINSEQ_3:12 (Th12) — k ∈ Seg n ∧ m < k → k - m ∈ Seg n. -/
theorem th12 {k m n : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hm : ORDINAL1.isNatural m)
    (hn : ORDINAL1.isNatural n) (hkn : k ∈ FINSEQ_1.Seg n) (hmk : m <ᵉ k) :
    (k -ᶜ m) ∈ FINSEQ_1.Seg n := by
  have hle_mk : m ≤ᵉ k := hmk.1
  obtain ⟨d, hdN, hd⟩ := NAT_1.th10 hm hk hle_mk
  have hsub : k -ᶜ m = d := by
    rw [hd, XCMPLX_0.add_comm (nat_isComplex hm) (nat_isComplex hdN)]
    exact nat_add_sub_cancel hdN hm
  rw [hsub]
  have hd0 : d ≠ ∅ := by
    intro h0; subst h0; rw [nat_add_zero hm] at hd
    exact hmk.2 hd.symm
  refine (FINSEQ_1.th1 hdN).mpr ⟨nat_one_le_of_ne_zero hdN hd0, ?_⟩
  have hdk : d ≤ᵉ k := by
    rw [hd, XCMPLX_0.add_comm (nat_isComplex hm) (nat_isComplex hdN)]
    exact nat_le_add_right hdN hm
  exact nat_le_trans hdN hk hn hdk ((FINSEQ_1.th1 hk).mp hkn).2

/-- FINSEQ_3:13 (Th13) — k - n ∈ Seg k ↔ n < k. -/
theorem th13 {k n : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n) :
    (k -ᶜ n) ∈ FINSEQ_1.Seg k ↔ n <ᵉ k := by
  constructor
  · intro h
    have hdN := mem_seg_isNatural h
    have ⟨h1d, _⟩ := (FINSEQ_1.th1 hdN).mp h
    have h0d : (∅ : TarskiSet.{u}) <ᵉ (k -ᶜ n) :=
      nat_lt_of_lt_of_le zero_isNatural one_isNatural hdN zero_lt_one h1d
    have hlt := XREAL_1.th8 (nat_isReal zero_isNatural) (nat_isReal hdN) (nat_isReal hn) (nat_isReal hn) h0d (nat_le_refl hn)
    rw [nat_zero_add hn, nat_sub_add_cancel hk hn] at hlt
    exact hlt
  · intro hnk
    have hk0 : k ≠ ∅ := fun h0 => by
      subst h0
      exact (nat_lt_of_le_of_lt zero_isNatural hn zero_isNatural (nat_zero_le hn) hnk).2 rfl
    exact th12 hk hn hk ((FINSEQ_1.th1 hk).mpr ⟨nat_one_le_of_ne_zero hk hk0, nat_le_refl hk⟩) hnk

/-- FINSEQ_3:14 (Th14) — Seg k misses {k + 1}. -/
theorem th14 {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    XBOOLE_0.misses (FINSEQ_1.Seg k) (TARSKI.singleton (k +ᶜ FUNCT_3.one)) := by
  by_cases h : FINSEQ_1.Seg k ∩ TARSKI.singleton (k +ᶜ FUNCT_3.one) = ∅
  · exact h
  · exfalso
    obtain ⟨x, hx⟩ := nonempty_ex h
    have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ x).mp hx
    rw [(TARSKI.def1 _ x).mp hx2] at hx1
    exact th8 hk hx1

/-- FINSEQ_3:15 (Th15) — Seg (k + 1) \ Seg k = {k + 1}. -/
theorem th15 {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    FINSEQ_1.Seg (k +ᶜ FUNCT_3.one) \ FINSEQ_1.Seg k = TARSKI.singleton (k +ᶜ FUNCT_3.one) := by
  rw [seg_add_one hk]
  apply eq_of_mem; intro x
  rw [XBOOLE_0.def5, XBOOLE_0.def3, TARSKI.def1]
  constructor
  · rintro ⟨h1 | h2, hnot⟩
    · exact (hnot h1).elim
    · exact h2
  · intro rfl; exact ⟨Or.inr rfl, th8 hk⟩

/-- FINSEQ_3:16 (Th16) — Seg k ≠ Seg (k + 1). -/
theorem th16 {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    FINSEQ_1.Seg k ≠ FINSEQ_1.Seg (k +ᶜ FUNCT_3.one) := by
  intro h
  have hmem : k +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg (k +ᶜ FUNCT_3.one) := by
    rw [seg_add_one hk]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
  rw [← h] at hmem
  exact th8 hk hmem

/-- FINSEQ_3:17 (Th17) — Seg k = Seg (k + n) → n = 0. -/
theorem th17 {k n : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n)
    (h : FINSEQ_1.Seg k = FINSEQ_1.Seg (k +ᶜ n)) : n = ∅ := by
  have heq := FINSEQ_1.th6 hk (NAT_1.add_isNatural hk hn) h
  have h0 : k +ᶜ (∅ : TarskiSet.{u}) = k +ᶜ n := (nat_add_zero hk).trans heq
  exact (nat_add_left_cancel hk zero_isNatural hn h0).symm

/-- FINSEQ_3:18 (Th18) — Seg k ⊆ Seg (k + n). -/
theorem th18 {k n : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n) :
    FINSEQ_1.Seg k ⊆ FINSEQ_1.Seg (k +ᶜ n) :=
  (FINSEQ_1.th5 hk (NAT_1.add_isNatural hk hn)).mp (nat_le_add_right hk hn)

/-- FINSEQ_3:19 (Th19) — Seg k ⊆ Seg n ∨ Seg n ⊆ Seg k. -/
theorem th19 {k n : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n) :
    XBOOLE_0.are_ccomparable (FINSEQ_1.Seg k) (FINSEQ_1.Seg n) := by
  rcases nat_le_total hk hn with h | h
  · exact Or.inl ((FINSEQ_1.th5 hk hn).mp h)
  · exact Or.inr ((FINSEQ_1.th5 hn hk).mp h)

/-- FINSEQ_3:20 (Th20) — Seg k = {y} → k = 1 ∧ y = 1. -/
theorem th20 {k y : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (h : FINSEQ_1.Seg k = TARSKI.singleton y) :
    k = FUNCT_3.one ∧ y = FUNCT_3.one := by
  have hy_mem : y ∈ FINSEQ_1.Seg k := h ▸ (TARSKI.def1 y y).mpr rfl
  have hk0 : k ≠ ∅ := fun h0 => by
    subst h0; rw [FINSEQ_1.seg_zero] at hy_mem; exact (XBOOLE_0.empty_iff y).mp hy_mem
  have h1_mem : FUNCT_3.one ∈ FINSEQ_1.Seg k :=
    (FINSEQ_1.th1 one_isNatural).mpr ⟨nat_le_refl one_isNatural, nat_one_le_of_ne_zero hk hk0⟩
  have hy1 : y = FUNCT_3.one := ((TARSKI.def1 y FUNCT_3.one).mp (h ▸ h1_mem)).symm
  have hk_mem : k ∈ FINSEQ_1.Seg k := (FINSEQ_1.th1 hk).mpr ⟨nat_one_le_of_ne_zero hk hk0, nat_le_refl hk⟩
  have hky : k = y := (TARSKI.def1 y k).mp (h ▸ hk_mem)
  exact ⟨hky.trans hy1, hy1⟩

/-- FINSEQ_3:21 (Th21) — Seg k = {x, y} ∧ x ≠ y → k = 2 ∧ {x, y} = {1, 2}. -/
theorem th21 {k x y : TarskiSet.{u}} (hk : ORDINAL1.isNatural k)
    (h : FINSEQ_1.Seg k = TARSKI.upair x y) (hxy : x ≠ y) :
    k = CARD_1.num2 ∧ TARSKI.upair x y = TARSKI.upair CARD_1.num1 CARD_1.num2 := by
  have hcard : CARD_1.card (FINSEQ_1.Seg k) = CARD_1.card (TARSKI.upair x y) := congrArg CARD_1.card h
  rw [FINSEQ_1.th57 hk, CARD_2.th57 hxy] at hcard
  have hk2 : k = CARD_1.num2 := hcard
  refine ⟨hk2, ?_⟩
  rw [← h, hk2, FINSEQ_1.th2.2, one_eq_num1]

/-! ## Finite sequence domains, lengths, and small tuples (Th22–Th38, Th27–Th28 canceled) -/

/-- FINSEQ_3:22 (Th22) — x ∈ dom p → x ∈ dom (p ^ q). -/
theorem th22 {p q x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hx : x ∈ RELAT_1.dom p) : x ∈ RELAT_1.dom (FINSEQ_1.concat p q) := by
  rw [(FINSEQ_1.def7 hp hq).1]
  rw [← FINSEQ_1.def3 hp] at hx
  exact th18 (FINSEQ_1.len_isNatural hp) (FINSEQ_1.len_isNatural hq) x hx

/-- FINSEQ_3:23 (Th23) — x ∈ dom p → x is natural. -/
theorem th23 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.dom p) :
    ORDINAL1.isNatural x :=
  mem_seg_isNatural ((FINSEQ_1.def3 hp) ▸ hx)

/-- FINSEQ_3:24 (Th24) — x ∈ dom p → x ≠ 0. -/
theorem th24 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.dom p) :
    x ≠ (∅ : TarskiSet.{u}) := by
  have hxN := th23 hp hx
  have h1le := ((FINSEQ_1.th1 hxN).mp ((FINSEQ_1.def3 hp) ▸ hx)).1
  intro h0; subst h0
  exact (nat_lt_of_lt_of_le zero_isNatural one_isNatural zero_isNatural zero_lt_one h1le).2 rfl

/-- FINSEQ_3:25 (Th25) — n ∈ dom p ↔ 1 ≤ n ∧ n ≤ len p. -/
theorem th25 {p n : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hn : ORDINAL1.isNatural n) :
    n ∈ RELAT_1.dom p ↔ FUNCT_3.one ≤ᵉ n ∧ n ≤ᵉ FINSEQ_1.len p := by
  rw [← FINSEQ_1.def3 hp]; exact FINSEQ_1.th1 hn

/-- FINSEQ_3:26 (Th26) — n ∈ dom p ↔ n - 1 is Nat ∧ len p - n is Nat. -/
theorem th26 {p n : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hn : ORDINAL1.isNatural n) :
    n ∈ RELAT_1.dom p ↔ ORDINAL1.isNatural (n -ᶜ FUNCT_3.one) ∧ ORDINAL1.isNatural (FINSEQ_1.len p -ᶜ n) := by
  rw [th25 hp hn]
  have hlen := FINSEQ_1.len_isNatural hp
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, haN, ha⟩ := NAT_1.th10 one_isNatural hn h1
    obtain ⟨b, hbN, hb⟩ := NAT_1.th10 hn hlen h2
    have hsub1 : n -ᶜ FUNCT_3.one = a := by
      rw [ha, XCMPLX_0.add_comm (nat_isComplex one_isNatural) (nat_isComplex haN)]
      exact nat_add_sub_cancel haN one_isNatural
    have hsub2 : FINSEQ_1.len p -ᶜ n = b := by
      rw [hb, XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex hbN)]
      exact nat_add_sub_cancel hbN hn
    exact ⟨hsub1 ▸ haN, hsub2 ▸ hbN⟩
  · rintro ⟨haN, hbN⟩
    have h1 : FUNCT_3.one ≤ᵉ n := by
      have h := nat_le_add_right one_isNatural haN
      rwa [XCMPLX_0.add_comm (nat_isComplex one_isNatural) (nat_isComplex haN),
           nat_sub_add_cancel hn one_isNatural] at h
    have h2 : n ≤ᵉ FINSEQ_1.len p := by
      have h := nat_le_add_right hn hbN
      rwa [XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex hbN),
           nat_sub_add_cancel hlen hn] at h
    exact ⟨h1, h2⟩

-- FINSEQ_3:27 and FINSEQ_3:28 are canceled in MML.

/-- FINSEQ_3:29 (Th29) — len p = len q ↔ dom p = dom q. -/
theorem th29 {p q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) :
    FINSEQ_1.len p = FINSEQ_1.len q ↔ RELAT_1.dom p = RELAT_1.dom q := by
  rw [← FINSEQ_1.def3 hp, ← FINSEQ_1.def3 hq]
  exact ⟨congrArg FINSEQ_1.Seg, FINSEQ_1.th6 (FINSEQ_1.len_isNatural hp) (FINSEQ_1.len_isNatural hq)⟩

/-- FINSEQ_3:30 (Th30) — len p ≤ len q ↔ dom p ⊆ dom q. -/
theorem th30 {p q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) :
    FINSEQ_1.len p ≤ᵉ FINSEQ_1.len q ↔ RELAT_1.dom p ⊆ RELAT_1.dom q := by
  rw [← FINSEQ_1.def3 hp, ← FINSEQ_1.def3 hq]
  exact FINSEQ_1.th5 (FINSEQ_1.len_isNatural hp) (FINSEQ_1.len_isNatural hq)

/-- FINSEQ_3:31 (Th31) — x ∈ rng p → 1 ∈ dom p. -/
theorem th31 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hx : x ∈ RELAT_1.rng p) :
    FUNCT_3.one ∈ RELAT_1.dom p := by
  obtain ⟨k, hk, _⟩ := (FUNCT_1.def3 hp.1.2).mp hx
  have hk0 : FINSEQ_1.len p ≠ ∅ := fun h0 => by
    rw [← FINSEQ_1.def3 hp, h0, FINSEQ_1.seg_zero] at hk
    exact (XBOOLE_0.empty_iff k).mp hk
  exact (th25 hp one_isNatural).mpr ⟨nat_le_refl one_isNatural, nat_one_le_of_ne_zero (FINSEQ_1.len_isNatural hp) hk0⟩

/-- FINSEQ_3:32 (Th32) — rng p ≠ ∅ → 1 ∈ dom p. -/
theorem th32 {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hr : RELAT_1.rng p ≠ ∅) :
    FUNCT_3.one ∈ RELAT_1.dom p := by
  obtain ⟨x, hx⟩ := nonempty_ex hr
  exact th31 hp hx

/-- FINSEQ_3:33 (Th33) — ∅ ≠ <*x, y*>. -/
theorem th33 (x y : TarskiSet.{u}) : (∅ : TarskiSet.{u}) ≠ FINSEQ_1.pairSeq x y := by
  intro h
  have hlen := congrArg FINSEQ_1.len h
  rw [FINSEQ_1.len_empty, ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x y)).mp rfl).1] at hlen
  exact (XBOOLE_0.empty_iff CARD_1.num1).mp (hlen ▸ (XBOOLE_0.def3 _ _ CARD_1.num1).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))

/-- FINSEQ_3:34 (Th34) — ∅ ≠ <*x, y, z*>. -/
theorem th34 (x y z : TarskiSet.{u}) : (∅ : TarskiSet.{u}) ≠ FINSEQ_1.tripleSeq x y z := by
  intro h
  have hlen := congrArg FINSEQ_1.len h
  rw [FINSEQ_1.len_empty, ((FINSEQ_1.th45 (FINSEQ_1.tripleSeq_isFinSequence x y z)).mp rfl).1] at hlen
  exact (XBOOLE_0.empty_iff CARD_1.num2).mp (hlen ▸ (XBOOLE_0.def3 _ _ CARD_1.num2).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))

/-- FINSEQ_3:35 (Th35) — <*x*> ≠ <*y, z*>. -/
theorem th35 (x y z : TarskiSet.{u}) : FINSEQ_1.singletonSeq x ≠ FINSEQ_1.pairSeq y z := by
  intro h
  have hlen := congrArg FINSEQ_1.len h
  rw [((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).1,
      ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence y z)).mp rfl).1, one_eq_num1] at hlen
  have hmem : CARD_1.num1 ∈ CARD_1.num2 := (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
  rw [← hlen] at hmem
  exact not_mem_self CARD_1.num1 hmem

/-- FINSEQ_3:36 (Th36) — <*u*> ≠ <*x, y, z*>. -/
theorem th36 (u x y z : TarskiSet.{u}) : FINSEQ_1.singletonSeq u ≠ FINSEQ_1.tripleSeq x y z := by
  intro h
  have hlen := congrArg FINSEQ_1.len h
  rw [((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence u)).mp rfl).1,
      ((FINSEQ_1.th45 (FINSEQ_1.tripleSeq_isFinSequence x y z)).mp rfl).1, one_eq_num1] at hlen
  have hmem : CARD_1.num1 ∈ CARD_1.num3 :=
    (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))))
  rw [← hlen] at hmem
  exact not_mem_self CARD_1.num1 hmem

/-- FINSEQ_3:37 (Th37) — <*u, v*> ≠ <*x, y, z*>. -/
theorem th37 (u v x y z : TarskiSet.{u}) : FINSEQ_1.pairSeq u v ≠ FINSEQ_1.tripleSeq x y z := by
  intro h
  have hlen := congrArg FINSEQ_1.len h
  rw [((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence u v)).mp rfl).1,
      ((FINSEQ_1.th45 (FINSEQ_1.tripleSeq_isFinSequence x y z)).mp rfl).1] at hlen
  have hmem : CARD_1.num2 ∈ CARD_1.num3 := (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
  rw [← hlen] at hmem
  exact not_mem_self CARD_1.num2 hmem

/-- FINSEQ_3:38 (Th38) — Characterization of r = p ^ q. -/
theorem th38 {p q r : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hr : FINSEQ_1.isFinSequence r)
    (hlen : FINSEQ_1.len r = FINSEQ_1.len p +ᶜ FINSEQ_1.len q)
    (h1 : ∀ k, ORDINAL1.isNatural k → k ∈ RELAT_1.dom p → FUNCT_1.apply r k = FUNCT_1.apply p k)
    (h2 : ∀ k, ORDINAL1.isNatural k → k ∈ RELAT_1.dom q → FUNCT_1.apply r (FINSEQ_1.len p +ᶜ k) = FUNCT_1.apply q k) :
    r = FINSEQ_1.concat p q := by
  have hpq := FINSEQ_1.concat_isFinSequence hp hq
  refine finSeq_eq_of_len_apply hr hpq (hlen.trans (FINSEQ_1.th22 hp hq).symm) fun k hk => ?_
  rw [hlen] at hk
  have hkdom : k ∈ RELAT_1.dom (FINSEQ_1.concat p q) := by rw [(FINSEQ_1.def7 hp hq).1]; exact hk
  rcases FINSEQ_1.th25 hp hq (mem_seg_isNatural hk) hkdom with hkp | ⟨n, hnN, hnq, rfl⟩
  · rw [(FINSEQ_1.def7 hp hq).2.1 _ hkp]; exact h1 k (mem_seg_isNatural hk) hkp
  · rw [(FINSEQ_1.def7 hp hq).2.2 _ hnq]; exact h2 n hnN hnq

/-! ## Sgm, idseq, restrictions, and preimage cardinality (Th39–Th58) -/

private theorem sgm_oneToOne {X k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hX : X ⊆ FINSEQ_1.Seg k) :
    FUNCT_1.isOneToOne (FINSEQ_1.Sgm X) := by
  have hspec := FINSEQ_1.def13 ⟨k, hk, hX⟩
  have hf := hspec.1.1
  intro x1 x2 hx1 hx2 heq
  have hx1N := th23 hf hx1; have hx2N := th23 hf hx2
  have ⟨h1x1, hx1le⟩ := (th25 hf hx1N).mp hx1
  have ⟨h1x2, hx2le⟩ := (th25 hf hx2N).mp hx2
  have hy1N : ORDINAL1.isNatural (FUNCT_1.apply (FINSEQ_1.Sgm X) x1) :=
    (ORDINAL1.def12 _).mpr (hspec.1.2 _ ((FUNCT_1.def3 hf.1.2).mpr ⟨x1, hx1, rfl⟩))
  have hy2N : ORDINAL1.isNatural (FUNCT_1.apply (FINSEQ_1.Sgm X) x2) :=
    (ORDINAL1.def12 _).mpr (hspec.1.2 _ ((FUNCT_1.def3 hf.1.2).mpr ⟨x2, hx2, rfl⟩))
  by_cases heq12 : x1 = x2
  · exact heq12
  · exfalso
    rcases nat_le_total hx1N hx2N with hle | hle
    · have hlt' := hspec.2.2 x1 x2 _ _ hx1N hx2N hy1N hy2N h1x1 ⟨hle, heq12⟩ hx2le rfl rfl
      rw [heq] at hlt'; exact hlt'.2 rfl
    · have hlt' := hspec.2.2 x2 x1 _ _ hx2N hx1N hy2N hy1N h1x2 ⟨hle, fun h => heq12 h.symm⟩ hx1le rfl rfl
      rw [heq] at hlt'; exact hlt'.2 rfl

/-- FINSEQ_3:39 (Th39) — A ⊆ Seg k → len (Sgm A) = card A. -/
theorem th39 {A k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hA : A ⊆ FINSEQ_1.Seg k) :
    FINSEQ_1.len (FINSEQ_1.Sgm A) = CARD_1.card A := by
  have hspec := FINSEQ_1.def13 ⟨k, hk, hA⟩
  have hf := hspec.1.1
  have h11 := sgm_oneToOne hk hA
  have heq : TARSKI.are_equipotent (RELAT_1.dom (FINSEQ_1.Sgm A)) A :=
    (WELLORD2.are_equipotent_fun _ _).mpr ⟨FINSEQ_1.Sgm A, hf.1, h11, rfl, hspec.2.1⟩
  have hc := (CARD_1.th5 _ _).mp heq
  rw [← FINSEQ_1.def3 hf, FINSEQ_1.th57 (FINSEQ_1.len_isNatural hf)] at hc
  exact hc

/-- FINSEQ_3:40 (Th40) — A ⊆ Seg k → dom (Sgm A) = Seg (card A). -/
theorem th40 {A k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hA : A ⊆ FINSEQ_1.Seg k) :
    RELAT_1.dom (FINSEQ_1.Sgm A) = FINSEQ_1.Seg (CARD_1.card A) := by
  have hf := (FINSEQ_1.def13 ⟨k, hk, hA⟩).1.1
  rw [← FINSEQ_1.def3 hf, th39 hk hA]

/-- FINSEQ_3:41 (Th41) — Strict monotonicity inverse for Sgm X. -/
theorem th41 {X i k l m n : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hk : ORDINAL1.isNatural k) (hl : ORDINAL1.isNatural l)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (hX : X ⊆ FINSEQ_1.Seg i) (hkl : k <ᵉ l)
    (h1n : FUNCT_3.one ≤ᵉ n) (hmlen : m ≤ᵉ FINSEQ_1.len (FINSEQ_1.Sgm X))
    (hSm : FUNCT_1.apply (FINSEQ_1.Sgm X) m = k) (hSn : FUNCT_1.apply (FINSEQ_1.Sgm X) n = l) :
    m <ᵉ n := by
  have hspec := FINSEQ_1.def13 ⟨i, hi, hX⟩
  rcases nat_le_total hm hn with hmn | hnm
  · by_cases heq : m = n
    · subst heq; rw [hSm] at hSn; exact (hkl.2 hSn).elim
    · exact ⟨hmn, heq⟩
  · exfalso
    by_cases heq : n = m
    · subst heq; rw [hSm] at hSn; exact hkl.2 hSn
    · have hlk := hspec.2.2 n m l k hn hm hl hk h1n ⟨hnm, heq⟩ hmlen hSn.symm hSm.symm
      exact (nat_lt_trans hk hl hk hkl hlk).2 rfl

/-- FINSEQ_3:42 (Th42) — Sgm (X ∪ Y) = Sgm X ^ Sgm Y iff ∀ m ∈ X, n ∈ Y, m < n. -/
theorem th42 {X Y i j : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hX : X ⊆ FINSEQ_1.Seg i) (hY : Y ⊆ FINSEQ_1.Seg j) :
    (∀ m n, ORDINAL1.isNatural m → ORDINAL1.isNatural n → m ∈ X → n ∈ Y → m <ᵉ n) ↔
      FINSEQ_1.Sgm (X ∪ Y) = FINSEQ_1.concat (FINSEQ_1.Sgm X) (FINSEQ_1.Sgm Y) := by
  have hXY : X ∪ Y ⊆ FINSEQ_1.Seg (i +ᶜ j) := fun z hz => by
    rcases (XBOOLE_0.def3 X Y z).mp hz with hx | hy
    · exact th18 hi hj z (hX z hx)
    · rw [XCMPLX_0.add_comm (nat_isComplex hi) (nat_isComplex hj)]
      exact th18 hj hi z (hY z hy)
  have hSX := FINSEQ_1.def13 ⟨i, hi, hX⟩
  have hSY := FINSEQ_1.def13 ⟨j, hj, hY⟩
  have hSXY := FINSEQ_1.def13 ⟨i +ᶜ j, NAT_1.add_isNatural hi hj, hXY⟩
  have hcat_f := FINSEQ_1.concat_isFinSequence hSX.1.1 hSY.1.1
  constructor
  · intro hlt
    have hcat_of : FINSEQ_1.isFinSequenceOf ORDINAL1.omega (FINSEQ_1.concat (FINSEQ_1.Sgm X) (FINSEQ_1.Sgm Y)) :=
      ⟨hcat_f, fun y hy => by
        rw [FINSEQ_1.th31 hSX.1.1 hSY.1.1] at hy
        rcases (XBOOLE_0.def3 _ _ y).mp hy with h1 | h2
        · exact hSX.1.2 y h1
        · exact hSY.1.2 y h2⟩
    have hrng : RELAT_1.rng (FINSEQ_1.concat (FINSEQ_1.Sgm X) (FINSEQ_1.Sgm Y)) = X ∪ Y := by
      rw [FINSEQ_1.th31 hSX.1.1 hSY.1.1, hSX.2.1, hSY.2.1]
    symm
    refine FINSEQ_1.def13_unique ⟨i +ᶜ j, NAT_1.add_isNatural hi hj, hXY⟩ hcat_of hrng ?_
    intro l m k1 k2 hl hm hk1 hk2 h1l hlm hmlen heq1 heq2
    have hdom_cat : RELAT_1.dom (FINSEQ_1.concat (FINSEQ_1.Sgm X) (FINSEQ_1.Sgm Y)) =
        FINSEQ_1.Seg (FINSEQ_1.len (FINSEQ_1.Sgm X) +ᶜ FINSEQ_1.len (FINSEQ_1.Sgm Y)) :=
      (FINSEQ_1.def7 hSX.1.1 hSY.1.1).1
    rw [FINSEQ_1.th22 hSX.1.1 hSY.1.1] at hmlen
    have h1m : FUNCT_3.one ≤ᵉ m := nat_le_trans one_isNatural hl hm h1l (hlm.1)
    have hllen : l ≤ᵉ FINSEQ_1.len (FINSEQ_1.Sgm X) +ᶜ FINSEQ_1.len (FINSEQ_1.Sgm Y) :=
      nat_le_trans hl hm (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hSX.1.1) (FINSEQ_1.len_isNatural hSY.1.1))
        (hlm.1) hmlen
    have hldom : l ∈ RELAT_1.dom (FINSEQ_1.concat (FINSEQ_1.Sgm X) (FINSEQ_1.Sgm Y)) :=
      hdom_cat ▸ (FINSEQ_1.th1 hl).mpr ⟨h1l, hllen⟩
    have hmdom : m ∈ RELAT_1.dom (FINSEQ_1.concat (FINSEQ_1.Sgm X) (FINSEQ_1.Sgm Y)) :=
      hdom_cat ▸ (FINSEQ_1.th1 hm).mpr ⟨h1m, hmlen⟩
    rcases FINSEQ_1.th25 hSX.1.1 hSY.1.1 hl hldom with hlX | ⟨a, haN, haY, rfl⟩
    · rcases FINSEQ_1.th25 hSX.1.1 hSY.1.1 hm hmdom with hmX | ⟨b, hbN, hbY, rfl⟩
      · rw [(FINSEQ_1.def7 hSX.1.1 hSY.1.1).2.1 _ hlX] at heq1
        rw [(FINSEQ_1.def7 hSX.1.1 hSY.1.1).2.1 _ hmX] at heq2
        exact hSX.2.2 l m k1 k2 hl hm hk1 hk2 h1l hlm ((th25 hSX.1.1 hm).mp hmX).2 heq1 heq2
      · rw [(FINSEQ_1.def7 hSX.1.1 hSY.1.1).2.1 _ hlX] at heq1
        rw [(FINSEQ_1.def7 hSX.1.1 hSY.1.1).2.2 _ hbY] at heq2
        have hk1X : k1 ∈ X := hSX.2.1 ▸ heq1 ▸ (FUNCT_1.def3 hSX.1.1.1.2).mpr ⟨l, hlX, rfl⟩
        have hk2Y : k2 ∈ Y := hSY.2.1 ▸ heq2 ▸ (FUNCT_1.def3 hSY.1.1.1.2).mpr ⟨b, hbY, rfl⟩
        exact hlt k1 k2 hk1 hk2 hk1X hk2Y
    · rcases FINSEQ_1.th25 hSX.1.1 hSY.1.1 hm hmdom with hmX | ⟨b, hbN, hbY, rfl⟩
      · exfalso
        have hmle := ((th25 hSX.1.1 hm).mp hmX).2
        have hlenX := FINSEQ_1.len_isNatural hSX.1.1
        have hlen_lt : FINSEQ_1.len (FINSEQ_1.Sgm X) <ᵉ FINSEQ_1.len (FINSEQ_1.Sgm X) +ᶜ a := by
          have h0a : (∅ : TarskiSet.{u}) <ᵉ a := ⟨nat_zero_le haN, (th24 hSY.1.1 haY).symm⟩
          have := XREAL_1.th8 (nat_isReal zero_isNatural) (nat_isReal haN) (nat_isReal hlenX) (nat_isReal hlenX) h0a (nat_le_refl hlenX)
          rwa [nat_zero_add hlenX, XCMPLX_0.add_comm (nat_isComplex haN) (nat_isComplex hlenX)] at this
        exact (nat_lt_of_lt_of_le hlenX hm hlenX (nat_lt_trans hlenX (NAT_1.add_isNatural hlenX haN) hm hlen_lt hlm) hmle).2 rfl
      · rw [(FINSEQ_1.def7 hSX.1.1 hSY.1.1).2.2 _ haY] at heq1
        rw [(FINSEQ_1.def7 hSX.1.1 hSY.1.1).2.2 _ hbY] at heq2
        have hlenX := FINSEQ_1.len_isNatural hSX.1.1
        have hab : a <ᵉ b := ⟨(XREAL_1.th6 (nat_isReal haN) (nat_isReal hbN) (nat_isReal hlenX)).mpr (by rw [XCMPLX_0.add_comm (nat_isComplex haN) (nat_isComplex hlenX), XCMPLX_0.add_comm (nat_isComplex hbN) (nat_isComplex hlenX)]; exact hlm.1), fun heq => hlm.2 (heq ▸ rfl)⟩
        exact hSY.2.2 a b k1 k2 haN hbN hk1 hk2 ((th25 hSY.1.1 haN).mp haY).1 hab ((th25 hSY.1.1 hbN).mp hbY).2 heq1 heq2
  · intro heq m n hm hn hmX hnY
    obtain ⟨a, haX, hSa⟩ := (FUNCT_1.def3 hSX.1.1.1.2).mp (hSX.2.1.symm ▸ hmX)
    obtain ⟨b, hbY, hSb⟩ := (FUNCT_1.def3 hSY.1.1.1.2).mp (hSY.2.1.symm ▸ hnY)
    have haN := th23 hSX.1.1 haX; have hbN := th23 hSY.1.1 hbY
    have hlenX := FINSEQ_1.len_isNatural hSX.1.1
    have h1a := ((th25 hSX.1.1 haN).mp haX).1
    have hale := ((th25 hSX.1.1 haN).mp haX).2
    have hble := ((th25 hSY.1.1 hbN).mp hbY).2
    have hlt_ab : a <ᵉ FINSEQ_1.len (FINSEQ_1.Sgm X) +ᶜ b := by
      have h0b : (∅ : TarskiSet.{u}) <ᵉ b := ⟨nat_zero_le hbN, (th24 hSY.1.1 hbY).symm⟩
      have h1 := XREAL_1.th8 (nat_isReal zero_isNatural) (nat_isReal hbN) (nat_isReal hlenX) (nat_isReal hlenX) h0b (nat_le_refl hlenX)
      rw [nat_zero_add hlenX, XCMPLX_0.add_comm (nat_isComplex hbN) (nat_isComplex hlenX)] at h1
      exact nat_lt_of_le_of_lt haN hlenX (NAT_1.add_isNatural hlenX hbN) hale h1
    have hle_len : FINSEQ_1.len (FINSEQ_1.Sgm X) +ᶜ b ≤ᵉ FINSEQ_1.len (FINSEQ_1.Sgm (X ∪ Y)) := by
      rw [heq, FINSEQ_1.th22 hSX.1.1 hSY.1.1]
      exact XREAL_1.th7 (nat_isReal hlenX) (nat_isReal hlenX) (nat_isReal hbN) (nat_isReal (FINSEQ_1.len_isNatural hSY.1.1))
        (nat_le_refl hlenX) hble
    have hEq1 : m = FUNCT_1.apply (FINSEQ_1.Sgm (X ∪ Y)) a := by
      rw [heq, (FINSEQ_1.def7 hSX.1.1 hSY.1.1).2.1 _ haX, hSa]
    have hEq2 : n = FUNCT_1.apply (FINSEQ_1.Sgm (X ∪ Y)) (FINSEQ_1.len (FINSEQ_1.Sgm X) +ᶜ b) := by
      rw [heq, (FINSEQ_1.def7 hSX.1.1 hSY.1.1).2.2 _ hbY, hSb]
    exact hSXY.2.2 a (FINSEQ_1.len (FINSEQ_1.Sgm X) +ᶜ b) m n haN (NAT_1.add_isNatural hlenX hbN) hm hn h1a hlt_ab hle_len hEq1 hEq2

/-- FINSEQ_3:43 (Th43) — Sgm ∅ = ∅. -/
theorem th43 : FINSEQ_1.Sgm (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  (FINSEQ_1.th51 ⟨∅, zero_isNatural, XBOOLE_1.th2⟩).mpr rfl

/-- FINSEQ_3:44 (Th44) — n ≠ 0 → Sgm {n} = <*n*>. -/
theorem th44 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅) :
    FINSEQ_1.Sgm (TARSKI.singleton n) = FINSEQ_1.singletonSeq n := by
  have hsub : TARSKI.singleton n ⊆ FINSEQ_1.Seg n := fun x hx =>
    (TARSKI.def1 n x).mp hx ▸ (FINSEQ_1.th1 hn).mpr ⟨nat_one_le_of_ne_zero hn hn0, nat_le_refl hn⟩
  symm
  refine FINSEQ_1.def13_unique ⟨n, hn, hsub⟩
    ⟨FINSEQ_1.singletonSeq_isFinSequence n, fun y hy => by
      rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence n)).mp rfl).2] at hy
      exact (TARSKI.def1 n y).mp hy ▸ (ORDINAL1.def12 n).mp hn⟩
    ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence n)).mp rfl).2 ?_
  intro l m k1 k2 hl hm _ _ h1l hlm hmlen _ _
  rw [((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence n)).mp rfl).1] at hmlen
  have hcontr := nat_lt_of_le_of_lt one_isNatural hl hm h1l hlm
  exact ((nat_lt_of_lt_of_le one_isNatural hm one_isNatural hcontr hmlen).2 rfl).elim

/-- FINSEQ_3:45 (Th45) — 0 < n ∧ n < m → Sgm {n, m} = <*n, m*>. -/
theorem th45 {n m : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (h0n : (∅ : TarskiSet.{u}) <ᵉ n) (hnm : n <ᵉ m) :
    FINSEQ_1.Sgm (TARSKI.upair n m) = FINSEQ_1.pairSeq n m := by
  have hn0 : n ≠ ∅ := fun h0 => h0n.2 h0.symm
  have hm0 : m ≠ ∅ := fun h0 => by subst h0; exact (nat_lt_trans zero_isNatural hn zero_isNatural h0n hnm).2 rfl
  have h1 : TARSKI.singleton n ⊆ FINSEQ_1.Seg n := fun x hx => (TARSKI.def1 n x).mp hx ▸ (FINSEQ_1.th1 hn).mpr ⟨nat_one_le_of_ne_zero hn hn0, nat_le_refl hn⟩
  have h2 : TARSKI.singleton m ⊆ FINSEQ_1.Seg m := fun x hx => (TARSKI.def1 m x).mp hx ▸ (FINSEQ_1.th1 hm).mpr ⟨nat_one_le_of_ne_zero hm hm0, nat_le_refl hm⟩
  have hunion : TARSKI.upair n m = TARSKI.singleton n ∪ TARSKI.singleton m := by
    apply eq_of_mem; intro x; rw [XBOOLE_0.def3, TARSKI.def2, TARSKI.def1, TARSKI.def1]
  rw [hunion, (th42 hn hm h1 h2).mp (fun a b _ _ ha hb => by
    rw [(TARSKI.def1 n a).mp ha, (TARSKI.def1 m b).mp hb]; exact hnm),
      th44 hn hn0, th44 hm hm0]
  rfl

/-- FINSEQ_3:46 (Th46) — len (Sgm (Seg k)) = k. -/
theorem th46 {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    FINSEQ_1.len (FINSEQ_1.Sgm (FINSEQ_1.Seg k)) = k := by
  rw [th39 hk (fun _ x => x), FINSEQ_1.th57 hk]

/-- FINSEQ_3:48 (Th48) — Sgm (Seg k) = idseq k. -/
theorem th48 {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    FINSEQ_1.Sgm (FINSEQ_1.Seg k) = FINSEQ_2.idseq k := by
  have hid := FINSEQ_2.idseq_isFinSequence hk
  have hid_of : FINSEQ_1.isFinSequenceOf ORDINAL1.omega (FINSEQ_2.idseq k) :=
    ⟨hid, fun y hy => by
      rw [FINSEQ_2.idseq, RELAT_1.th45.2] at hy
      exact (ORDINAL1.def12 y).mp (mem_seg_isNatural hy)⟩
  symm
  refine FINSEQ_1.def13_unique ⟨k, hk, fun _ x => x⟩ hid_of
    (by rw [FINSEQ_2.idseq, RELAT_1.th45.2]) ?_
  intro l m k1 k2 hl hm _ _ h1l hlm hmlen heq1 heq2
  rw [FINSEQ_2.idseq_len hk] at hmlen
  have hlseg : l ∈ FINSEQ_1.Seg k := (FINSEQ_1.th1 hl).mpr ⟨h1l, nat_le_trans hl hm hk (hlm.1) hmlen⟩
  have hmseg : m ∈ FINSEQ_1.Seg k := (FINSEQ_1.th1 hm).mpr ⟨nat_le_trans one_isNatural hl hm h1l (hlm.1), hmlen⟩
  rw [FINSEQ_2.idseq, FUNCT_1.th18 hlseg] at heq1
  rw [FINSEQ_2.idseq, FUNCT_1.th18 hmseg] at heq2
  rw [heq1, heq2]; exact hlm

/-- FINSEQ_3:47 (Th47) — Sgm (Seg (k + n)) | Seg k = Sgm (Seg k). -/
theorem th47 {k n : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hn : ORDINAL1.isNatural n) :
    RELAT_1.restrict (FINSEQ_1.Sgm (FINSEQ_1.Seg (k +ᶜ n))) (FINSEQ_1.Seg k) = FINSEQ_1.Sgm (FINSEQ_1.Seg k) := by
  rw [th48 (NAT_1.add_isNatural hk hn), th48 hk, FINSEQ_2.idseq, FINSEQ_2.idseq]
  have hfunL : FUNCT_1.isFunction (RELAT_1.restrict (RELAT_1.id (FINSEQ_1.Seg (k +ᶜ n))) (FINSEQ_1.Seg k)) := FUNCT_1.restrict_isFunction (FUNCT_1.id_isFunction (FINSEQ_1.Seg (k +ᶜ n)))
  have hdomL : RELAT_1.dom (RELAT_1.restrict (RELAT_1.id (FINSEQ_1.Seg (k +ᶜ n))) (FINSEQ_1.Seg k)) = FINSEQ_1.Seg k := by
    rw [RELAT_1.th61, RELAT_1.th45.1]
    exact eq_of_sub (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2)
      (fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨th18 hk hn x hx, hx⟩)
  refine FUNCT_1.th2 hfunL (FUNCT_1.id_isFunction (FINSEQ_1.Seg k)) (hdomL.trans RELAT_1.th45.1.symm) fun x hx => ?_
  rw [hdomL] at hx
  rw [FUNCT_1.th49 (FUNCT_1.id_isFunction (FINSEQ_1.Seg (k +ᶜ n))).2 hx,
      FUNCT_1.th18 (th18 hk hn x hx), FUNCT_1.th18 hx]

/-- FINSEQ_3:49 (Th49) — p | Seg n = p ↔ len p ≤ n. -/
theorem th49 {p n : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hn : ORDINAL1.isNatural n) :
    RELAT_1.restrict p (FINSEQ_1.Seg n) = p ↔ FINSEQ_1.len p ≤ᵉ n := by
  constructor
  · intro h
    have hdom : RELAT_1.dom p ⊆ FINSEQ_1.Seg n := by
      rw [← h, RELAT_1.th61]; exact fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2
    rw [← FINSEQ_1.def3 hp] at hdom
    exact (FINSEQ_1.th5 (FINSEQ_1.len_isNatural hp) hn).mpr hdom
  · intro hle
    exact FINSEQ_1.th58 hp hn hle

/-- FINSEQ_3:50 (Th50) — idseq (n + k) | Seg n = idseq n. -/
theorem th50 {n k : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hk : ORDINAL1.isNatural k) :
    RELAT_1.restrict (FINSEQ_2.idseq (n +ᶜ k)) (FINSEQ_1.Seg n) = FINSEQ_2.idseq n := by
  rw [← th48 (NAT_1.add_isNatural hn hk), ← th48 hn]; exact th47 hn hk

/-- FINSEQ_3:51 (Th51) — idseq n | Seg m = idseq m ↔ m ≤ n. -/
theorem th51 {n m : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) :
    RELAT_1.restrict (FINSEQ_2.idseq n) (FINSEQ_1.Seg m) = FINSEQ_2.idseq m ↔ m ≤ᵉ n := by
  constructor
  · intro h
    have hdom := congrArg RELAT_1.dom h
    rw [RELAT_1.th61, FINSEQ_2.idseq, FINSEQ_2.idseq, RELAT_1.th45.1, RELAT_1.th45.1] at hdom
    have hsub : FINSEQ_1.Seg m ⊆ FINSEQ_1.Seg n := fun x hx => by
      rw [← hdom] at hx; exact ((XBOOLE_0.def4 _ _ x).mp hx).1
    exact (FINSEQ_1.th5 hm hn).mpr hsub
  · intro hle
    obtain ⟨k, hkN, rfl⟩ := NAT_1.th10 hm hn hle
    exact th50 hm hkN

/-- FINSEQ_3:52 (Th52) — idseq n | Seg m = idseq n ↔ n ≤ m. -/
theorem th52 {n m : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) :
    RELAT_1.restrict (FINSEQ_2.idseq n) (FINSEQ_1.Seg m) = FINSEQ_2.idseq n ↔ n ≤ᵉ m := by
  rw [th49 (FINSEQ_2.idseq_isFinSequence hn) hm, FINSEQ_2.idseq_len hn]

/-- FINSEQ_3:53 (Th53) — len p = k + l ∧ q = p | Seg k → len q = k. -/
theorem th53 {p q k l : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hk : ORDINAL1.isNatural k) (hl : ORDINAL1.isNatural l)
    (hlen : FINSEQ_1.len p = k +ᶜ l) (hq : q = RELAT_1.restrict p (FINSEQ_1.Seg k)) :
    FINSEQ_1.len q = k := by
  subst hq
  exact FINSEQ_1.th59 hp hk (hlen ▸ nat_le_add_right hk hl)

/-- FINSEQ_3:54 (Th54) — len p = k + l ∧ q = p | Seg k → dom q = Seg k. -/
theorem th54 {p q k l : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hk : ORDINAL1.isNatural k) (hl : ORDINAL1.isNatural l)
    (hlen : FINSEQ_1.len p = k +ᶜ l) (hq : q = RELAT_1.restrict p (FINSEQ_1.Seg k)) :
    RELAT_1.dom q = FINSEQ_1.Seg k := by
  subst hq
  rw [← FINSEQ_1.def3 (FINSEQ_1.th15 hp hk), th53 hp hk hl hlen rfl]

/-- FINSEQ_3:55 (Th55) — len p = k + 1 ∧ q = p | Seg k → p = q ^ <*p.(k + 1)*>. -/
theorem th55 {p q k : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hk : ORDINAL1.isNatural k)
    (hlen : FINSEQ_1.len p = k +ᶜ FUNCT_3.one) (hq : q = RELAT_1.restrict p (FINSEQ_1.Seg k)) :
    p = FINSEQ_1.concat q (FINSEQ_1.singletonSeq (FUNCT_1.apply p (k +ᶜ FUNCT_3.one))) := by
  subst hq
  have hqf := FINSEQ_1.th15 hp hk
  have hqlen : FINSEQ_1.len (RELAT_1.restrict p (FINSEQ_1.Seg k)) = k := th53 hp hk one_isNatural hlen rfl
  have hqdom : RELAT_1.dom (RELAT_1.restrict p (FINSEQ_1.Seg k)) = FINSEQ_1.Seg k := th54 hp hk one_isNatural hlen rfl
  have hs := FINSEQ_1.singletonSeq_isFinSequence (FUNCT_1.apply p (k +ᶜ FUNCT_3.one))
  refine th38 hqf hs hp ?_ ?_ ?_
  · rw [hlen, hqlen, ((FINSEQ_1.th39 hs).mp rfl).1]
  · intro m _ hm
    rw [hqdom] at hm
    exact (FUNCT_1.th49 hp.1.2 hm).symm
  · intro m _ hm
    rw [((FINSEQ_1.th38 hs).mp rfl).1, FINSEQ_1.th2.1] at hm
    rw [(TARSKI.def1 _ m).mp hm, hqlen, ((FINSEQ_1.th40 hs).mp rfl).2]

/-- FINSEQ_3:56 (Th56) — p | X is FinSequence ↔ ∃ k : Nat, X ∩ dom p = Seg k. -/
theorem th56 {p X : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    FINSEQ_1.isFinSequence (RELAT_1.restrict p X) ↔
      ∃ k, ORDINAL1.isNatural k ∧ X ∩ RELAT_1.dom p = FINSEQ_1.Seg k := by
  constructor
  · intro h
    refine ⟨FINSEQ_1.len (RELAT_1.restrict p X), FINSEQ_1.len_isNatural h, ?_⟩
    rw [FINSEQ_1.def3 h, RELAT_1.th61, XBOOLE_0.inter_comm]
  · rintro ⟨k, hk, heq⟩
    refine ⟨FUNCT_1.restrict_isFunction hp.1, k, hk, ?_⟩
    rw [RELAT_1.th61, XBOOLE_0.inter_comm]; exact heq

/-- FINSEQ_3:58 (Th58) — p " A ⊆ (p ^ q) " A. -/
theorem th58 {p q A : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) :
    RELAT_1.invimage p A ⊆ RELAT_1.invimage (FINSEQ_1.concat p q) A := by
  intro x hx
  have ⟨hxdom, hpx⟩ := (invimage_iff hp.1).mp hx
  exact (invimage_iff (FINSEQ_1.concat_isFinSequence hp hq).1).mpr
    ⟨th22 hp hq hxdom, (FINSEQ_1.def7 hp hq).2.1 x hxdom ▸ hpx⟩

/-- FINSEQ_3:57 (Th57) — card ((p ^ q) " A) = card (p " A) + card (q " A). -/
theorem th57 {p q A : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) :
    CARD_1.card (RELAT_1.invimage (FINSEQ_1.concat p q) A) =
      CARD_1.card (RELAT_1.invimage p A) +ᶜ CARD_1.card (RELAT_1.invimage q A) := by
  have hpq := FINSEQ_1.concat_isFinSequence hp hq
  have hfin_p : FINSET_1.isFinite (RELAT_1.invimage p A) :=
    FINSET_1.subset_isFinite (fun x hx => (FINSEQ_1.def3 hp) ▸ ((invimage_iff hp.1).mp hx).1) (FINSEQ_1.seg_isFinite (FINSEQ_1.len_isNatural hp))
  have hfin_q : FINSET_1.isFinite (RELAT_1.invimage q A) :=
    FINSET_1.subset_isFinite (fun x hx => (FINSEQ_1.def3 hq) ▸ ((invimage_iff hq.1).mp hx).1) (FINSEQ_1.seg_isFinite (FINSEQ_1.len_isNatural hq))
  let B : TarskiSet.{u} := RELAT_1.invimage (FINSEQ_1.concat p q) A \ RELAT_1.invimage p A
  have hfin_pq : FINSET_1.isFinite (RELAT_1.invimage (FINSEQ_1.concat p q) A) :=
    FINSET_1.subset_isFinite (fun x hx => (FINSEQ_1.def3 hpq) ▸ ((invimage_iff hpq.1).mp hx).1) (FINSEQ_1.seg_isFinite (FINSEQ_1.len_isNatural hpq))
  have hfin_B : FINSET_1.isFinite B := FINSET_1.subset_isFinite (fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1) hfin_pq
  have hunion : RELAT_1.invimage (FINSEQ_1.concat p q) A = RELAT_1.invimage p A ∪ B :=
    eq_of_mem fun x => by
      rw [XBOOLE_0.def3, XBOOLE_0.def5]
      exact ⟨fun h => Classical.byCases Or.inl fun hnot => Or.inr ⟨h, hnot⟩,
             fun h => h.elim (th58 hp hq x) And.left⟩
  have hmiss : XBOOLE_0.misses (RELAT_1.invimage p A) B := by
    by_cases h : RELAT_1.invimage p A ∩ B = ∅
    · exact h
    · exfalso; obtain ⟨x, hx⟩ := nonempty_ex h
      have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ x).mp hx
      exact ((XBOOLE_0.def5 _ _ x).mp h2).2 h1
  have hcard_u : CARD_1.card (RELAT_1.invimage (FINSEQ_1.concat p q) A) =
      CARD_1.card (RELAT_1.invimage p A) +ᶜ CARD_1.card B := by
    rw [hunion]; exact CARD_2.th40 hfin_p hfin_B hmiss
  have hlenp := FINSEQ_1.len_isNatural hp
  have hmemB : ∀ x, x ∈ B ↔ ∃ n, ORDINAL1.isNatural n ∧ n ∈ RELAT_1.invimage q A ∧ x = FINSEQ_1.len p +ᶜ n := by
    intro x; constructor
    · intro hx
      have ⟨hxpq, hnxp⟩ := (XBOOLE_0.def5 _ _ x).mp hx
      have ⟨hxdom, hval⟩ := (invimage_iff hpq.1).mp hxpq
      rcases FINSEQ_1.th25 hp hq (th23 hpq hxdom) hxdom with hxp | ⟨n, hnN, hnq, rfl⟩
      · exact (hnxp ((invimage_iff hp.1).mpr ⟨hxp, (FINSEQ_1.def7 hp hq).2.1 x hxp ▸ hval⟩)).elim
      · rw [(FINSEQ_1.def7 hp hq).2.2 n hnq] at hval
        exact ⟨n, hnN, (invimage_iff hq.1).mpr ⟨hnq, hval⟩, rfl⟩
    · rintro ⟨n, hnN, hnqA, rfl⟩
      have ⟨hnq, hqn⟩ := (invimage_iff hq.1).mp hnqA
      have hdom : FINSEQ_1.len p +ᶜ n ∈ RELAT_1.dom (FINSEQ_1.concat p q) := by
        rw [(FINSEQ_1.def7 hp hq).1, XCMPLX_0.add_comm (nat_isComplex hlenp) (nat_isComplex hnN),
            XCMPLX_0.add_comm (nat_isComplex hlenp) (nat_isComplex (FINSEQ_1.len_isNatural hq))]
        exact FINSEQ_1.th60 hnN (FINSEQ_1.len_isNatural hq) hlenp ((FINSEQ_1.def3 hq) ▸ hnq)
      have hmem1 : FINSEQ_1.len p +ᶜ n ∈ RELAT_1.invimage (FINSEQ_1.concat p q) A :=
        (invimage_iff hpq.1).mpr ⟨hdom, (FINSEQ_1.def7 hp hq).2.2 n hnq ▸ hqn⟩
      have hnot : FINSEQ_1.len p +ᶜ n ∉ RELAT_1.invimage p A := by
        intro hmemp
        have hdomp := ((invimage_iff hp.1).mp hmemp).1
        rw [← FINSEQ_1.def3 hp] at hdomp
        exact th24 hq hnq (th10 hlenp hnN hdomp)
      exact (XBOOLE_0.def5 _ _ _).mpr ⟨hmem1, hnot⟩
  obtain ⟨f, hf, hdomf, hvalf⟩ := FUNCT_1.sch_Lambda (RELAT_1.invimage q A) (fun n => FINSEQ_1.len p +ᶜ n)
  have hf11 : FUNCT_1.isOneToOne f := fun x1 x2 hx1 hx2 heq => by
    rw [hvalf x1 (hdomf ▸ hx1), hvalf x2 (hdomf ▸ hx2)] at heq
    have hx1N := th23 hq ((invimage_iff hq.1).mp (hdomf ▸ hx1)).1
    have hx2N := th23 hq ((invimage_iff hq.1).mp (hdomf ▸ hx2)).1
    exact nat_add_left_cancel hlenp hx1N hx2N heq
  have hrngf : RELAT_1.rng f = B := eq_of_mem fun y => by
    rw [FUNCT_1.def3 hf.2, hmemB]
    constructor
    · rintro ⟨n, hn, rfl⟩
      rw [hdomf] at hn
      exact ⟨n, th23 hq ((invimage_iff hq.1).mp hn).1, hn, hvalf n hn⟩
    · rintro ⟨n, _, hn, rfl⟩
      exact ⟨n, hdomf ▸ hn, (hvalf n hn).symm⟩
  have hcardB : CARD_1.card (RELAT_1.invimage q A) = CARD_1.card B :=
    (CARD_1.th5 _ _).mp ((WELLORD2.are_equipotent_fun _ _).mpr ⟨f, hf, hf11, hdomf, hrngf⟩)
  rw [hcard_u, ← hcardB]


/-! ## Non-contiguous substrings `p - A` (`Def1`, `Th59`–`Th90`) -/

/-- FINSEQ_3:def 1 — Non-contiguous substring `p - A = p * Sgm (dom p \ p " A)`. -/
private theorem card_isNatural_of_finite {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X) :
    ORDINAL1.isNatural (CARD_1.card X) := by
  obtain ⟨n, hn, heq⟩ := FINSEQ_1.th56 hX
  rw [(CARD_1.th5 X (FINSEQ_1.Seg n)).mp heq, FINSEQ_1.th57 hn]; exact hn

private theorem eq_empty_of_card_eq_empty {X : TarskiSet.{u}} (h : CARD_1.card X = ∅) : X = ∅ := by
  have heq : TARSKI.are_equipotent X ∅ := (CARD_1.th5 X ∅).mpr (h.trans CARD_1.th27.symm)
  obtain ⟨f, _, _, hdom, hrng⟩ := (WELLORD2.are_equipotent_fun X ∅).mp heq
  exact eq_of_sub (fun x hx => by
    obtain ⟨y, hxy⟩ := (RELAT_1.dom_iff f x).mp (hdom.symm ▸ hx)
    have hyr : y ∈ RELAT_1.rng f := (RELAT_1.rng_iff f y).mpr ⟨x, hxy⟩
    rw [hrng] at hyr; exact ((XBOOLE_0.empty_iff y).mp hyr).elim) XBOOLE_1.th2

private theorem diff_empty (A : TarskiSet.{u}) : A \ (∅ : TarskiSet.{u}) = A :=
  eq_of_sub (fun x hx => ((XBOOLE_0.def5 A ∅ x).mp hx).1)
    (fun x hx => (XBOOLE_0.def5 A ∅ x).mpr ⟨hx, (XBOOLE_0.empty_iff x).mp⟩)

noncomputable def subseqDiff (p A : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.comp (FINSEQ_1.Sgm (RELAT_1.dom p \ RELAT_1.invimage p A)) p

private theorem subseqDiff_diff_sub {p A : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    RELAT_1.dom p \ RELAT_1.invimage p A ⊆ FINSEQ_1.Seg (FINSEQ_1.len p) := fun x hx =>
  (FINSEQ_1.def3 hp) ▸ ((XBOOLE_0.def5 _ _ x).mp hx).1

theorem subseqDiff_isFinSequence {p A : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    FINSEQ_1.isFinSequence (subseqDiff p A) := by
  have hsub := subseqDiff_diff_sub (A := A) hp
  have hS := FINSEQ_1.def13 ⟨FINSEQ_1.len p, FINSEQ_1.len_isNatural hp, hsub⟩
  refine FINSEQ_1.th16 hS.1.1 hp.1 ?_
  rw [hS.2.1]; exact fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1

private theorem subseqDiff_dom_eq {p A : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    RELAT_1.dom (subseqDiff p A) = RELAT_1.dom (FINSEQ_1.Sgm (RELAT_1.dom p \ RELAT_1.invimage p A)) := by
  have hsub := subseqDiff_diff_sub (A := A) hp
  have hS := FINSEQ_1.def13 ⟨FINSEQ_1.len p, FINSEQ_1.len_isNatural hp, hsub⟩
  apply eq_of_mem; intro x
  rw [subseqDiff, FUNCT_1.th11 hS.1.1.1.2]
  constructor
  · exact And.left
  · intro hx
    have hrng : FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom p \ RELAT_1.invimage p A)) x ∈ RELAT_1.rng (FINSEQ_1.Sgm (RELAT_1.dom p \ RELAT_1.invimage p A)) :=
      (FUNCT_1.def3 hS.1.1.1.2).mpr ⟨x, hx, rfl⟩
    have hmem : FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom p \ RELAT_1.invimage p A)) x ∈ RELAT_1.dom p \ RELAT_1.invimage p A := by rw [hS.2.1] at hrng; exact hrng
    exact ⟨hx, ((XBOOLE_0.def5 _ _ _).mp hmem).1⟩

private theorem subseqDiff_len_eq_card {p A : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    FINSEQ_1.len (subseqDiff p A) = CARD_1.card (RELAT_1.dom p \ RELAT_1.invimage p A) := by
  have hsub := subseqDiff_diff_sub (A := A) hp
  have hS := FINSEQ_1.def13 ⟨FINSEQ_1.len p, FINSEQ_1.len_isNatural hp, hsub⟩
  have hdom : RELAT_1.dom (subseqDiff p A) = RELAT_1.dom (FINSEQ_1.Sgm (RELAT_1.dom p \ RELAT_1.invimage p A)) :=
    subseqDiff_dom_eq hp
  rw [(th29 (subseqDiff_isFinSequence hp) hS.1.1).mpr hdom]
  exact th39 (FINSEQ_1.len_isNatural hp) hsub

/-- FINSEQ_3:59 (Th59) — len (p - A) = len p - card (p " A). -/
theorem th59 {p A : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    FINSEQ_1.len (subseqDiff p A) = FINSEQ_1.len p -ᶜ CARD_1.card (RELAT_1.invimage p A) := by
  rw [subseqDiff_len_eq_card hp]
  have hfin_dom : FINSET_1.isFinite (RELAT_1.dom p) := (FINSEQ_1.def3 hp) ▸ FINSEQ_1.seg_isFinite (FINSEQ_1.len_isNatural hp)
  have hsub_inv : RELAT_1.invimage p A ⊆ RELAT_1.dom p := fun x hx => ((invimage_iff hp.1).mp hx).1
  have hfin_inv : FINSET_1.isFinite (RELAT_1.invimage p A) := FINSET_1.subset_isFinite hsub_inv hfin_dom
  rw [CARD_2.th44 hfin_dom hfin_inv hsub_inv, ← FINSEQ_1.def3 hp, FINSEQ_1.th57 (FINSEQ_1.len_isNatural hp)]

/-- FINSEQ_3:60 (Th60) — len (p - A) ≤ len p. -/
theorem th60 {p A : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    FINSEQ_1.len (subseqDiff p A) ≤ᵉ FINSEQ_1.len p := by
  have hfin_dom : FINSET_1.isFinite (RELAT_1.dom p) := (FINSEQ_1.def3 hp) ▸ FINSEQ_1.seg_isFinite (FINSEQ_1.len_isNatural hp)
  have hsub_inv : RELAT_1.invimage p A ⊆ RELAT_1.dom p := fun x hx => ((invimage_iff hp.1).mp hx).1
  have hcN := card_isNatural_of_finite (FINSET_1.subset_isFinite hsub_inv hfin_dom)
  have hle := nat_le_add_right (FINSEQ_1.len_isNatural (subseqDiff_isFinSequence (A := A) hp)) hcN
  rw [th59 hp, nat_sub_add_cancel (FINSEQ_1.len_isNatural hp) hcN] at hle
  rwa [← th59 hp] at hle

/-- FINSEQ_3:61 (Th61) — len (p - A) = len p → A misses rng p. -/
theorem th61 {p A : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hlen : FINSEQ_1.len (subseqDiff p A) = FINSEQ_1.len p) :
    XBOOLE_0.misses A (RELAT_1.rng p) := by
  have h59 := th59 (A := A) hp
  rw [hlen] at h59
  have hfin_dom : FINSET_1.isFinite (RELAT_1.dom p) := (FINSEQ_1.def3 hp) ▸ FINSEQ_1.seg_isFinite (FINSEQ_1.len_isNatural hp)
  have hsub_inv : RELAT_1.invimage p A ⊆ RELAT_1.dom p := fun x hx => ((invimage_iff hp.1).mp hx).1
  have hfin_inv : FINSET_1.isFinite (RELAT_1.invimage p A) := FINSET_1.subset_isFinite hsub_inv hfin_dom
  have hcN : ORDINAL1.isNatural (CARD_1.card (RELAT_1.invimage p A)) := card_isNatural_of_finite hfin_inv
  have hlenN := FINSEQ_1.len_isNatural hp
  have heq0 : FINSEQ_1.len p +ᶜ CARD_1.card (RELAT_1.invimage p A) = FINSEQ_1.len p +ᶜ ∅ := by
    rw [nat_add_zero hlenN]
    calc FINSEQ_1.len p +ᶜ CARD_1.card (RELAT_1.invimage p A)
        = (FINSEQ_1.len p -ᶜ CARD_1.card (RELAT_1.invimage p A)) +ᶜ CARD_1.card (RELAT_1.invimage p A) := by rw [← h59]
      _ = FINSEQ_1.len p := nat_sub_add_cancel hlenN hcN
  have hc0 : CARD_1.card (RELAT_1.invimage p A) = ∅ := nat_add_left_cancel hlenN hcN zero_isNatural heq0
  have hinv0 : RELAT_1.invimage p A = ∅ := eq_empty_of_card_eq_empty hc0
  by_cases h : A ∩ RELAT_1.rng p = ∅
  · exact h
  · exfalso; obtain ⟨y, hy⟩ := nonempty_ex h
    have ⟨hyA, hyr⟩ := (XBOOLE_0.def4 A (RELAT_1.rng p) y).mp hy
    obtain ⟨x, hxd, hpx⟩ := (FUNCT_1.def3 hp.1.2).mp hyr
    have hmem : x ∈ RELAT_1.invimage p A := (invimage_iff hp.1).mpr ⟨hxd, hpx.symm ▸ hyA⟩
    rw [hinv0] at hmem; exact (XBOOLE_0.empty_iff x).mp hmem

/-- FINSEQ_3:62 (Th62) — n = len p - card (p " A) → dom (p - A) = Seg n. -/
theorem th62 {p A n : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hn : n = FINSEQ_1.len p -ᶜ CARD_1.card (RELAT_1.invimage p A)) :
    RELAT_1.dom (subseqDiff p A) = FINSEQ_1.Seg n := by
  rw [← FINSEQ_1.def3 (subseqDiff_isFinSequence hp), th59 hp, ← hn]

/-- FINSEQ_3:63 (Th63) — dom (p - A) ⊆ dom p. -/
theorem th63 {p A : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    RELAT_1.dom (subseqDiff p A) ⊆ RELAT_1.dom p :=
  (th30 (subseqDiff_isFinSequence hp) hp).mp (th60 hp)

/-- FINSEQ_3:64 (Th64) — dom (p - A) = dom p → A misses rng p. -/
theorem th64 {p A : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (h : RELAT_1.dom (subseqDiff p A) = RELAT_1.dom p) :
    XBOOLE_0.misses A (RELAT_1.rng p) :=
  th61 hp ((th29 (subseqDiff_isFinSequence hp) hp).mpr h)

/-- FINSEQ_3:65 (Th65) — rng (p - A) = rng p \ A. -/
theorem th65 {p A : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    RELAT_1.rng (subseqDiff p A) = RELAT_1.rng p \ A := by
  have hsub := subseqDiff_diff_sub (A := A) hp
  have hS := FINSEQ_1.def13 ⟨FINSEQ_1.len p, FINSEQ_1.len_isNatural hp, hsub⟩
  apply eq_of_mem; intro y
  rw [XBOOLE_0.def5, FUNCT_1.def3 (subseqDiff_isFinSequence hp).1.2, FUNCT_1.def3 hp.1.2]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hkS : k ∈ RELAT_1.dom (FINSEQ_1.Sgm (RELAT_1.dom p \ RELAT_1.invimage p A)) := subseqDiff_dom_eq hp ▸ hk
    rw [subseqDiff, FUNCT_1.th12 hS.1.1.1.2 hp.1.2 hk]
    have hSk_rng : FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom p \ RELAT_1.invimage p A)) k ∈ RELAT_1.rng (FINSEQ_1.Sgm (RELAT_1.dom p \ RELAT_1.invimage p A)) :=
      (FUNCT_1.def3 hS.1.1.1.2).mpr ⟨k, hkS, rfl⟩
    have hSk : FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom p \ RELAT_1.invimage p A)) k ∈ RELAT_1.dom p \ RELAT_1.invimage p A := by rw [hS.2.1] at hSk_rng; exact hSk_rng
    have ⟨hdom, hnot⟩ := (XBOOLE_0.def5 _ _ _).mp hSk
    exact ⟨⟨FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom p \ RELAT_1.invimage p A)) k, hdom, rfl⟩, fun hA => hnot ((invimage_iff hp.1).mpr ⟨hdom, hA⟩)⟩
  · rintro ⟨⟨x, hxd, rfl⟩, hnotA⟩
    have hx_diff : x ∈ RELAT_1.dom p \ RELAT_1.invimage p A :=
      (XBOOLE_0.def5 _ _ x).mpr ⟨hxd, fun hi => hnotA ((invimage_iff hp.1).mp hi).2⟩
    obtain ⟨k, hkS, hSk⟩ := (FUNCT_1.def3 hS.1.1.1.2).mp (hS.2.1.symm ▸ hx_diff)
    have hk : k ∈ RELAT_1.dom (subseqDiff p A) := (subseqDiff_dom_eq hp).symm ▸ hkS
    refine ⟨k, hk, ?_⟩
    rw [subseqDiff, FUNCT_1.th12 hS.1.1.1.2 hp.1.2 hk, hSk]

/-- FINSEQ_3:66 (Th66) — rng (p - A) ⊆ rng p. -/
theorem th66 {p A : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    RELAT_1.rng (subseqDiff p A) ⊆ RELAT_1.rng p := by
  rw [th65 hp]; exact fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1

/-- FINSEQ_3:67 (Th67) — rng (p - A) = rng p → A misses rng p. -/
theorem th67 {p A : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (h : RELAT_1.rng (subseqDiff p A) = RELAT_1.rng p) :
    XBOOLE_0.misses A (RELAT_1.rng p) := by
  rw [th65 hp] at h
  by_cases h0 : A ∩ RELAT_1.rng p = ∅
  · exact h0
  · exfalso; obtain ⟨y, hy⟩ := nonempty_ex h0
    have ⟨hyA, hyr⟩ := (XBOOLE_0.def4 A (RELAT_1.rng p) y).mp hy
    rw [← h] at hyr; exact ((XBOOLE_0.def5 _ _ y).mp hyr).2 hyA

/-- FINSEQ_3:68 (Th68) — p - A = ∅ ↔ rng p ⊆ A. -/
theorem th68 {p A : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    subseqDiff p A = (∅ : TarskiSet.{u}) ↔ RELAT_1.rng p ⊆ A := by
  constructor
  · intro h0 y hy
    by_cases hyA : y ∈ A
    · exact hyA
    · exfalso
      have : y ∈ RELAT_1.rng (subseqDiff p A) := by rw [th65 hp]; exact (XBOOLE_0.def5 _ _ y).mpr ⟨hy, hyA⟩
      rw [h0, RELAT_1.th38.2] at this; exact (XBOOLE_0.empty_iff y).mp this
  · intro hsub
    have hr0 : RELAT_1.rng (subseqDiff p A) = ∅ := by
      rw [th65 hp]; exact eq_of_sub (fun y hy => by
        have ⟨hy1, hy2⟩ := (XBOOLE_0.def5 _ _ y).mp hy; exact (hy2 (hsub y hy1)).elim) XBOOLE_1.th2
    exact RELAT_1.th41 (subseqDiff_isFinSequence hp).1.1 (Or.inr hr0)

/-- FINSEQ_3:69 (Th69) — p - A = p ↔ A misses rng p. -/
theorem th69 {p A : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    subseqDiff p A = p ↔ XBOOLE_0.misses A (RELAT_1.rng p) := by
  constructor
  · intro h; exact th61 hp (congrArg FINSEQ_1.len h)
  · intro hmiss
    have hinv0 : RELAT_1.invimage p A = ∅ := eq_of_sub (fun x hx => by
      have ⟨hxd, hpxA⟩ := (invimage_iff hp.1).mp hx
      have hyr : FUNCT_1.apply p x ∈ RELAT_1.rng p := (FUNCT_1.def3 hp.1.2).mpr ⟨x, hxd, rfl⟩
      have hmem : FUNCT_1.apply p x ∈ A ∩ RELAT_1.rng p := (XBOOLE_0.def4 _ _ _).mpr ⟨hpxA, hyr⟩
      rw [hmiss] at hmem; exact ((XBOOLE_0.empty_iff _).mp hmem).elim) XBOOLE_1.th2
    have hdiff : RELAT_1.dom p \ RELAT_1.invimage p A = FINSEQ_1.Seg (FINSEQ_1.len p) := by
      rw [hinv0, diff_empty, FINSEQ_1.def3 hp]
    rw [subseqDiff, hdiff, th48 (FINSEQ_1.len_isNatural hp), FINSEQ_2.idseq]
    have hfun : FUNCT_1.isFunction (RELAT_1.comp (RELAT_1.id (FINSEQ_1.Seg (FINSEQ_1.len p))) p) :=
      FUNCT_1.comp_isFunction (FUNCT_1.id_isFunction _) hp.1
    have hdom : RELAT_1.dom (RELAT_1.comp (RELAT_1.id (FINSEQ_1.Seg (FINSEQ_1.len p))) p) = RELAT_1.dom p := by
      apply eq_of_mem; intro x; rw [FUNCT_1.th11 (FUNCT_1.id_isFunction _).2, RELAT_1.th45.1]
      constructor
      · intro ⟨h1, _⟩; exact (FINSEQ_1.def3 hp) ▸ h1
      · intro hx; have hxs : x ∈ FINSEQ_1.Seg (FINSEQ_1.len p) := (FINSEQ_1.def3 hp).symm ▸ hx
        exact ⟨hxs, by rw [FUNCT_1.th18 hxs]; exact hx⟩
    refine FUNCT_1.th2 hfun hp.1 hdom fun x hx => ?_
    have hxs : x ∈ FINSEQ_1.Seg (FINSEQ_1.len p) := (FINSEQ_1.def3 hp).symm ▸ (hdom ▸ hx)
    rw [FUNCT_1.th12 (FUNCT_1.id_isFunction _).2 hp.1.2 hx, FUNCT_1.th18 hxs]

/-- FINSEQ_3:70 (Th70) — p - {x} = p ↔ x ∉ rng p. -/
theorem th70 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    subseqDiff p (TARSKI.singleton x) = p ↔ x ∉ RELAT_1.rng p := by
  rw [th69 hp]
  constructor
  · intro hmiss hx
    have hmem : x ∈ TARSKI.singleton x ∩ RELAT_1.rng p := (XBOOLE_0.def4 _ _ x).mpr ⟨(TARSKI.def1 x x).mpr rfl, hx⟩
    rw [hmiss] at hmem; exact (XBOOLE_0.empty_iff x).mp hmem
  · intro hnot
    exact eq_of_sub (fun y hy => by
      have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ y).mp hy
      rw [(TARSKI.def1 x y).mp h1] at h2; exact (hnot h2).elim) XBOOLE_1.th2

/-- FINSEQ_3:71 (Th71) — p - ∅ = p. -/
theorem th71 {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    subseqDiff p (∅ : TarskiSet.{u}) = p :=
  (th69 hp).mpr (eq_of_sub XBOOLE_1.th17 XBOOLE_1.th2)

/-- FINSEQ_3:72 (Th72) — p - rng p = ∅. -/
theorem th72 {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    subseqDiff p (RELAT_1.rng p) = (∅ : TarskiSet.{u}) :=
  (th68 hp).mpr (fun _ x => x)

/-- FINSEQ_3:73 (Th73) — (p ^ q) - A = (p - A) ^ (q - A). -/
theorem th73 {p q A : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) :
    subseqDiff (FINSEQ_1.concat p q) A = FINSEQ_1.concat (subseqDiff p A) (subseqDiff q A) := by
  have hpq := FINSEQ_1.concat_isFinSequence hp hq
  have hlenp := FINSEQ_1.len_isNatural hp
  have hlenq := FINSEQ_1.len_isNatural hq
  let X : TarskiSet.{u} := RELAT_1.dom p \ RELAT_1.invimage p A
  let Y : TarskiSet.{u} := RELAT_1.dom q \ RELAT_1.invimage q A
  let Z : TarskiSet.{u} := (RELAT_1.dom (FINSEQ_1.concat p q) \ RELAT_1.invimage (FINSEQ_1.concat p q) A) \ X
  have hXsub : X ⊆ FINSEQ_1.Seg (FINSEQ_1.len p) := subseqDiff_diff_sub hp
  have hYsub : Y ⊆ FINSEQ_1.Seg (FINSEQ_1.len q) := subseqDiff_diff_sub hq
  have hZsub : Z ⊆ FINSEQ_1.Seg (FINSEQ_1.len p +ᶜ FINSEQ_1.len q) := fun x hx => by
    have h1 := ((XBOOLE_0.def5 _ _ x).mp hx).1
    have h2 := ((XBOOLE_0.def5 _ _ x).mp h1).1
    rwa [(FINSEQ_1.def7 hp hq).1] at h2
  have hmemZ : ∀ x, x ∈ Z ↔ ∃ n, ORDINAL1.isNatural n ∧ n ∈ Y ∧ x = FINSEQ_1.len p +ᶜ n := by
    intro x; constructor
    · intro hx
      have ⟨h1, hnotX⟩ := (XBOOLE_0.def5 _ _ x).mp hx
      have ⟨hxdom, hnotA⟩ := (XBOOLE_0.def5 _ _ x).mp h1
      rcases FINSEQ_1.th25 hp hq (th23 hpq hxdom) hxdom with hxp | ⟨n, hnN, hnq, rfl⟩
      · exfalso; apply hnotX
        refine (XBOOLE_0.def5 _ _ x).mpr ⟨hxp, fun hi => hnotA ?_⟩
        exact th58 hp hq x hi
      · refine ⟨n, hnN, (XBOOLE_0.def5 _ _ n).mpr ⟨hnq, fun hi => hnotA ?_⟩, rfl⟩
        have ⟨_, hqnA⟩ := (invimage_iff hq.1).mp hi
        exact (invimage_iff hpq.1).mpr ⟨hxdom, (FINSEQ_1.def7 hp hq).2.2 n hnq ▸ hqnA⟩
    · rintro ⟨n, hnN, hnY, rfl⟩
      have ⟨hnq, hnotAq⟩ := (XBOOLE_0.def5 _ _ n).mp hnY
      have hdom : FINSEQ_1.len p +ᶜ n ∈ RELAT_1.dom (FINSEQ_1.concat p q) := by
        rw [(FINSEQ_1.def7 hp hq).1, XCMPLX_0.add_comm (nat_isComplex hlenp) (nat_isComplex hnN),
            XCMPLX_0.add_comm (nat_isComplex hlenp) (nat_isComplex hlenq)]
        exact FINSEQ_1.th60 hnN hlenq hlenp ((FINSEQ_1.def3 hq) ▸ hnq)
      have hnotA : FINSEQ_1.len p +ᶜ n ∉ RELAT_1.invimage (FINSEQ_1.concat p q) A := fun hi => by
        have ⟨_, hval⟩ := (invimage_iff hpq.1).mp hi
        rw [(FINSEQ_1.def7 hp hq).2.2 n hnq] at hval
        exact hnotAq ((invimage_iff hq.1).mpr ⟨hnq, hval⟩)
      have hnotX : FINSEQ_1.len p +ᶜ n ∉ X := fun hX => by
        have hdomp := ((XBOOLE_0.def5 _ _ _).mp hX).1
        rw [← FINSEQ_1.def3 hp] at hdomp
        exact th24 hq hnq (th10 hlenp hnN hdomp)
      exact (XBOOLE_0.def5 _ _ _).mpr ⟨(XBOOLE_0.def5 _ _ _).mpr ⟨hdom, hnotA⟩, hnotX⟩
  have hXZ_eq : RELAT_1.dom (FINSEQ_1.concat p q) \ RELAT_1.invimage (FINSEQ_1.concat p q) A = X ∪ Z := by
    apply eq_of_mem; intro x; rw [XBOOLE_0.def3]
    constructor
    · intro h; exact Classical.byCases Or.inl fun hnot => Or.inr ((XBOOLE_0.def5 _ _ x).mpr ⟨h, hnot⟩)
    · rintro (hx | hz)
      · have ⟨hxp, hnotAp⟩ := (XBOOLE_0.def5 _ _ x).mp hx
        refine (XBOOLE_0.def5 _ _ x).mpr ⟨th22 hp hq hxp, fun hi => hnotAp ?_⟩
        have ⟨_, hval⟩ := (invimage_iff hpq.1).mp hi
        rw [(FINSEQ_1.def7 hp hq).2.1 x hxp] at hval
        exact (invimage_iff hp.1).mpr ⟨hxp, hval⟩
      · exact ((XBOOLE_0.def5 _ _ x).mp hz).1
  -- Every element of X is < every element of Z
  have hXZ_lt : ∀ m n, ORDINAL1.isNatural m → ORDINAL1.isNatural n → m ∈ X → n ∈ Z → m <ᵉ n := by
    intro m n hm hn hmX hnZ
    have hmle := ((FINSEQ_1.th1 hm).mp (hXsub m hmX)).2
    obtain ⟨a, haN, haY, rfl⟩ := (hmemZ n).mp hnZ
    have ha0 : a ≠ ∅ := th24 hq ((XBOOLE_0.def5 _ _ a).mp haY).1
    have h0a : (∅ : TarskiSet.{u}) <ᵉ a := ⟨nat_zero_le haN, ha0.symm⟩
    have h1 := XREAL_1.th8 (nat_isReal zero_isNatural) (nat_isReal haN) (nat_isReal hlenp) (nat_isReal hlenp) h0a (nat_le_refl hlenp)
    rw [nat_zero_add hlenp, XCMPLX_0.add_comm (nat_isComplex haN) (nat_isComplex hlenp)] at h1
    exact nat_lt_of_le_of_lt hm hlenp (NAT_1.add_isNatural hlenp haN) hmle h1
  have hSgm_union : FINSEQ_1.Sgm (X ∪ Z) = FINSEQ_1.concat (FINSEQ_1.Sgm X) (FINSEQ_1.Sgm Z) :=
    (th42 hlenp (NAT_1.add_isNatural hlenp hlenq) hXsub hZsub).mp hXZ_lt
  -- Show Sgm Z = shifted Sgm Y (i.e. dom (Sgm Z) = dom (Sgm Y) and (Sgm Z).k = len p + (Sgm Y).k)
  have hSY := FINSEQ_1.def13 ⟨FINSEQ_1.len q, hlenq, hYsub⟩
  obtain ⟨g, hg, hdomg, hvalg⟩ := FUNCT_1.sch_Lambda (RELAT_1.dom (FINSEQ_1.Sgm Y)) (fun k => FINSEQ_1.len p +ᶜ FUNCT_1.apply (FINSEQ_1.Sgm Y) k)
  have hg_fs : FINSEQ_1.isFinSequence g := ⟨hg, FINSEQ_1.len (FINSEQ_1.Sgm Y), FINSEQ_1.len_isNatural hSY.1.1, hdomg.trans (FINSEQ_1.def3 hSY.1.1).symm⟩
  have hglen : FINSEQ_1.len g = FINSEQ_1.len (FINSEQ_1.Sgm Y) := (th29 hg_fs hSY.1.1).mpr hdomg
  have hg_of : FINSEQ_1.isFinSequenceOf ORDINAL1.omega g := ⟨hg_fs, fun y hy => by
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hg.2).mp hy
    have hkY : k ∈ RELAT_1.dom (FINSEQ_1.Sgm Y) := hdomg ▸ hk
    rw [hvalg k hkY]
    have hSYk_rng : FUNCT_1.apply (FINSEQ_1.Sgm Y) k ∈ RELAT_1.rng (FINSEQ_1.Sgm Y) :=
      (FUNCT_1.def3 hSY.1.1.1.2).mpr ⟨k, hkY, rfl⟩
    have hSYkN : ORDINAL1.isNatural (FUNCT_1.apply (FINSEQ_1.Sgm Y) k) :=
      (ORDINAL1.def12 _).mpr (hSY.1.2 _ hSYk_rng)
    exact (ORDINAL1.def12 _).mp (NAT_1.add_isNatural hlenp hSYkN)⟩
  have hgrng : RELAT_1.rng g = Z := eq_of_mem fun y => by
    rw [FUNCT_1.def3 hg.2, hmemZ]; constructor
    · rintro ⟨k, hk, rfl⟩
      have hkY : k ∈ RELAT_1.dom (FINSEQ_1.Sgm Y) := hdomg ▸ hk
      have hmemY_rng : FUNCT_1.apply (FINSEQ_1.Sgm Y) k ∈ RELAT_1.rng (FINSEQ_1.Sgm Y) := (FUNCT_1.def3 hSY.1.1.1.2).mpr ⟨k, hkY, rfl⟩
      have hmemY : FUNCT_1.apply (FINSEQ_1.Sgm Y) k ∈ Y := by rw [hSY.2.1] at hmemY_rng; exact hmemY_rng
      exact ⟨_, mem_seg_isNatural (hYsub _ hmemY), hmemY, hvalg k hkY⟩
    · rintro ⟨n, _, hnY, rfl⟩
      obtain ⟨k, hkY, hSk⟩ := (FUNCT_1.def3 hSY.1.1.1.2).mp (hSY.2.1.symm ▸ hnY)
      exact ⟨k, hdomg.symm ▸ hkY, (hvalg k hkY).symm ▸ hSk ▸ rfl⟩
  have hSZ_eq : g = FINSEQ_1.Sgm Z := by
    refine FINSEQ_1.def13_unique ⟨FINSEQ_1.len p +ᶜ FINSEQ_1.len q, NAT_1.add_isNatural hlenp hlenq, hZsub⟩ hg_of hgrng ?_
    intro l m k1 k2 hl hm _ _ h1l hlm hmlen heq1 heq2
    rw [hglen] at hmlen
    have hlY : l ∈ RELAT_1.dom (FINSEQ_1.Sgm Y) :=
      (th25 hSY.1.1 hl).mpr ⟨h1l, nat_le_trans hl hm (FINSEQ_1.len_isNatural hSY.1.1) hlm.1 hmlen⟩
    have hmY : m ∈ RELAT_1.dom (FINSEQ_1.Sgm Y) :=
      (th25 hSY.1.1 hm).mpr ⟨nat_le_trans one_isNatural hl hm h1l hlm.1, hmlen⟩
    rw [hvalg l hlY] at heq1; rw [hvalg m hmY] at heq2
    have haN : ORDINAL1.isNatural (FUNCT_1.apply (FINSEQ_1.Sgm Y) l) :=
      (ORDINAL1.def12 _).mpr (hSY.1.2 _ ((FUNCT_1.def3 hSY.1.1.1.2).mpr ⟨l, hlY, rfl⟩))
    have hbN : ORDINAL1.isNatural (FUNCT_1.apply (FINSEQ_1.Sgm Y) m) :=
      (ORDINAL1.def12 _).mpr (hSY.1.2 _ ((FUNCT_1.def3 hSY.1.1.1.2).mpr ⟨m, hmY, rfl⟩))
    have hlt_ab := hSY.2.2 l m _ _ hl hm haN hbN h1l hlm hmlen rfl rfl
    rw [heq1, heq2, XCMPLX_0.add_comm (nat_isComplex hlenp) (nat_isComplex haN),
        XCMPLX_0.add_comm (nat_isComplex hlenp) (nat_isComplex hbN)]
    exact XREAL_1.th8 (nat_isReal haN) (nat_isReal hbN) (nat_isReal hlenp) (nat_isReal hlenp) hlt_ab (nat_le_refl hlenp)
  -- Conclude via th38
  have hSX := FINSEQ_1.def13 ⟨FINSEQ_1.len p, hlenp, hXsub⟩
  have hSZ := FINSEQ_1.def13 ⟨FINSEQ_1.len p +ᶜ FINSEQ_1.len q, NAT_1.add_isNatural hlenp hlenq, hZsub⟩
  have hL := subseqDiff_isFinSequence (A := A) hpq
  have hRp := subseqDiff_isFinSequence (A := A) hp
  have hRq := subseqDiff_isFinSequence (A := A) hq
  have hlenL : FINSEQ_1.len (subseqDiff (FINSEQ_1.concat p q) A) = FINSEQ_1.len (subseqDiff p A) +ᶜ FINSEQ_1.len (subseqDiff q A) := by
    have hdomL : RELAT_1.dom (subseqDiff (FINSEQ_1.concat p q) A) = RELAT_1.dom (FINSEQ_1.concat (FINSEQ_1.Sgm X) (FINSEQ_1.Sgm Z)) := by
      rw [subseqDiff_dom_eq hpq, hXZ_eq, hSgm_union]
    have hlen_pA : FINSEQ_1.len (subseqDiff p A) = FINSEQ_1.len (FINSEQ_1.Sgm X) :=
      (th29 hRp hSX.1.1).mpr (subseqDiff_dom_eq hp)
    have hlen_qA : FINSEQ_1.len (subseqDiff q A) = FINSEQ_1.len (FINSEQ_1.Sgm Z) := by
      rw [(th29 hRq hSY.1.1).mpr (subseqDiff_dom_eq hq), ← hglen, hSZ_eq]
    rw [(th29 hL (FINSEQ_1.concat_isFinSequence hSX.1.1 hSZ.1.1)).mpr hdomL, FINSEQ_1.th22 hSX.1.1 hSZ.1.1, hlen_pA, hlen_qA]
  refine th38 hRp hRq hL hlenL ?_ ?_
  · intro k _ hk
    have hkSX : k ∈ RELAT_1.dom (FINSEQ_1.Sgm X) := subseqDiff_dom_eq hp ▸ hk
    have hkL : k ∈ RELAT_1.dom (subseqDiff (FINSEQ_1.concat p q) A) := by
      rw [subseqDiff_dom_eq hpq, hXZ_eq, hSgm_union]; exact th22 hSX.1.1 hSZ.1.1 hkSX
    have hSXk_dom : FUNCT_1.apply (FINSEQ_1.Sgm X) k ∈ RELAT_1.dom p :=
      ((XBOOLE_0.def5 _ _ _).mp (hSX.2.1 ▸ (FUNCT_1.def3 hSX.1.1.1.2).mpr ⟨k, hkSX, rfl⟩)).1
    rw [subseqDiff, subseqDiff, FUNCT_1.th12 (FINSEQ_1.def13 ⟨FINSEQ_1.len (FINSEQ_1.concat p q), FINSEQ_1.len_isNatural hpq, subseqDiff_diff_sub hpq⟩).1.1.1.2 hpq.1.2 hkL,
        FUNCT_1.th12 hSX.1.1.1.2 hp.1.2 hk]
    change FUNCT_1.apply (FINSEQ_1.concat p q) (FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom (FINSEQ_1.concat p q) \ RELAT_1.invimage (FINSEQ_1.concat p q) A)) k) = _
    rw [hXZ_eq, hSgm_union, (FINSEQ_1.def7 hSX.1.1 hSZ.1.1).2.1 k hkSX, (FINSEQ_1.def7 hp hq).2.1 _ hSXk_dom]
  · intro k hkN hk
    have hkSY : k ∈ RELAT_1.dom (FINSEQ_1.Sgm Y) := subseqDiff_dom_eq hq ▸ hk
    have hkSZ : k ∈ RELAT_1.dom (FINSEQ_1.Sgm Z) := hSZ_eq ▸ hdomg.symm ▸ hkSY
    have hlen_pA : FINSEQ_1.len (subseqDiff p A) = FINSEQ_1.len (FINSEQ_1.Sgm X) :=
      (th29 hRp hSX.1.1).mpr (subseqDiff_dom_eq hp)
    have hkL : FINSEQ_1.len (subseqDiff p A) +ᶜ k ∈ RELAT_1.dom (subseqDiff (FINSEQ_1.concat p q) A) := by
      rw [subseqDiff_dom_eq hpq, hXZ_eq, hSgm_union, (FINSEQ_1.def7 hSX.1.1 hSZ.1.1).1, hlen_pA,
          XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hSX.1.1)) (nat_isComplex hkN),
          XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hSX.1.1)) (nat_isComplex (FINSEQ_1.len_isNatural hSZ.1.1))]
      exact FINSEQ_1.th60 hkN (FINSEQ_1.len_isNatural hSZ.1.1) (FINSEQ_1.len_isNatural hSX.1.1) ((FINSEQ_1.def3 hSZ.1.1) ▸ hkSZ)
    have hSYk_dom : FUNCT_1.apply (FINSEQ_1.Sgm Y) k ∈ RELAT_1.dom q :=
      ((XBOOLE_0.def5 _ _ _).mp (hSY.2.1 ▸ (FUNCT_1.def3 hSY.1.1.1.2).mpr ⟨k, hkSY, rfl⟩)).1
    have hLval : FUNCT_1.apply (subseqDiff (FINSEQ_1.concat p q) A) (FINSEQ_1.len (subseqDiff p A) +ᶜ k) =
        FUNCT_1.apply (FINSEQ_1.concat p q) (FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom (FINSEQ_1.concat p q) \ RELAT_1.invimage (FINSEQ_1.concat p q) A)) (FINSEQ_1.len (subseqDiff p A) +ᶜ k)) :=
      FUNCT_1.th12 (FINSEQ_1.def13 ⟨FINSEQ_1.len (FINSEQ_1.concat p q), FINSEQ_1.len_isNatural hpq, subseqDiff_diff_sub hpq⟩).1.1.1.2 hpq.1.2 hkL
    have hRval : FUNCT_1.apply (subseqDiff q A) k = FUNCT_1.apply q (FUNCT_1.apply (FINSEQ_1.Sgm Y) k) :=
      FUNCT_1.th12 hSY.1.1.1.2 hq.1.2 hk
    rw [hLval, hRval]
    change FUNCT_1.apply (FINSEQ_1.concat p q) (FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom (FINSEQ_1.concat p q) \ RELAT_1.invimage (FINSEQ_1.concat p q) A)) (FINSEQ_1.len (subseqDiff p A) +ᶜ k)) = _
    rw [hXZ_eq, hSgm_union, hlen_pA, (FINSEQ_1.def7 hSX.1.1 hSZ.1.1).2.2 k hkSZ, ← hSZ_eq, hvalg k hkSY, (FINSEQ_1.def7 hp hq).2.2 _ hSYk_dom]

/-- FINSEQ_3:74 (Th74) — ∅ - A = ∅. -/
theorem th74 (A : TarskiSet.{u}) : subseqDiff (∅ : TarskiSet.{u}) A = (∅ : TarskiSet.{u}) :=
  (th68 FINSEQ_1.empty_isFinSequence).mpr (by rw [RELAT_1.th38.2]; exact XBOOLE_1.th2)

/-- FINSEQ_3:75 (Th75) — <*x*> - A = <*x*> ↔ x ∉ A. -/
theorem th75 (x A : TarskiSet.{u}) :
    subseqDiff (FINSEQ_1.singletonSeq x) A = FINSEQ_1.singletonSeq x ↔ x ∉ A := by
  rw [th69 (FINSEQ_1.singletonSeq_isFinSequence x), ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2]
  constructor
  · intro hmiss hx
    have hmem : x ∈ A ∩ TARSKI.singleton x := (XBOOLE_0.def4 _ _ x).mpr ⟨hx, (TARSKI.def1 x x).mpr rfl⟩
    rw [hmiss] at hmem; exact (XBOOLE_0.empty_iff x).mp hmem
  · intro hnot
    exact eq_of_sub (fun y hy => by
      have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ y).mp hy
      rw [(TARSKI.def1 x y).mp h2] at h1; exact (hnot h1).elim) XBOOLE_1.th2

/-- FINSEQ_3:76 (Th76) — <*x*> - A = ∅ ↔ x ∈ A. -/
theorem th76 (x A : TarskiSet.{u}) :
    subseqDiff (FINSEQ_1.singletonSeq x) A = (∅ : TarskiSet.{u}) ↔ x ∈ A := by
  rw [th68 (FINSEQ_1.singletonSeq_isFinSequence x), ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2]
  exact ⟨fun h => h x ((TARSKI.def1 x x).mpr rfl), fun hx y hy => (TARSKI.def1 x y).mp hy ▸ hx⟩

private theorem pairSeq_eq_concat (x y : TarskiSet.{u}) :
    FINSEQ_1.pairSeq x y = FINSEQ_1.concat (FINSEQ_1.singletonSeq x) (FINSEQ_1.singletonSeq y) := rfl

/-- FINSEQ_3:77 (Th77) — <*x, y*> - A = ∅ ↔ x ∈ A ∧ y ∈ A. -/
theorem th77 (x y A : TarskiSet.{u}) :
    subseqDiff (FINSEQ_1.pairSeq x y) A = (∅ : TarskiSet.{u}) ↔ x ∈ A ∧ y ∈ A := by
  rw [th68 (FINSEQ_1.pairSeq_isFinSequence x y), pairSeq_eq_concat,
      FINSEQ_1.th31 (FINSEQ_1.singletonSeq_isFinSequence x) (FINSEQ_1.singletonSeq_isFinSequence y),
      ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2,
      ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence y)).mp rfl).2]
  constructor
  · intro h
    exact ⟨h x ((XBOOLE_0.def3 _ _ x).mpr (Or.inl ((TARSKI.def1 x x).mpr rfl))),
           h y ((XBOOLE_0.def3 _ _ y).mpr (Or.inr ((TARSKI.def1 y y).mpr rfl)))⟩
  · rintro ⟨hx, hy⟩ z hz
    rcases (XBOOLE_0.def3 _ _ z).mp hz with h1 | h2
    · exact (TARSKI.def1 x z).mp h1 ▸ hx
    · exact (TARSKI.def1 y z).mp h2 ▸ hy

/-- FINSEQ_3:78 (Th78) — x ∈ A ∧ y ∉ A → <*x, y*> - A = <*y*>. -/
theorem th78 {x y A : TarskiSet.{u}} (hx : x ∈ A) (hy : y ∉ A) :
    subseqDiff (FINSEQ_1.pairSeq x y) A = FINSEQ_1.singletonSeq y := by
  rw [pairSeq_eq_concat, th73 (FINSEQ_1.singletonSeq_isFinSequence x) (FINSEQ_1.singletonSeq_isFinSequence y),
      (th76 x A).mpr hx, (th75 y A).mpr hy, FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence y) |>.2]

/-- FINSEQ_3:79 (Th79) — <*x, y*> - A = <*y*> ∧ x ≠ y → x ∈ A ∧ y ∉ A. -/
theorem th79 {x y A : TarskiSet.{u}} (h : subseqDiff (FINSEQ_1.pairSeq x y) A = FINSEQ_1.singletonSeq y) (hxy : x ≠ y) :
    x ∈ A ∧ y ∉ A := by
  have hr : RELAT_1.rng (subseqDiff (FINSEQ_1.pairSeq x y) A) = TARSKI.singleton y := by
    rw [h, ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence y)).mp rfl).2]
  rw [th65 (FINSEQ_1.pairSeq_isFinSequence x y), pairSeq_eq_concat,
      FINSEQ_1.th31 (FINSEQ_1.singletonSeq_isFinSequence x) (FINSEQ_1.singletonSeq_isFinSequence y),
      ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2,
      ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence y)).mp rfl).2] at hr
  constructor
  · by_cases hxA : x ∈ A
    · exact hxA
    · exfalso
      have hmem : x ∈ TARSKI.singleton y := by
        rw [← hr]; exact (XBOOLE_0.def5 _ _ x).mpr ⟨(XBOOLE_0.def3 _ _ x).mpr (Or.inl ((TARSKI.def1 x x).mpr rfl)), hxA⟩
      exact hxy ((TARSKI.def1 y x).mp hmem)
  · intro hyA
    have hmem : y ∈ TARSKI.singleton y := (TARSKI.def1 y y).mpr rfl
    rw [← hr] at hmem; exact ((XBOOLE_0.def5 _ _ y).mp hmem).2 hyA

/-- FINSEQ_3:80 (Th80) — x ∉ A ∧ y ∈ A → <*x, y*> - A = <*x*>. -/
theorem th80 {x y A : TarskiSet.{u}} (hx : x ∉ A) (hy : y ∈ A) :
    subseqDiff (FINSEQ_1.pairSeq x y) A = FINSEQ_1.singletonSeq x := by
  rw [pairSeq_eq_concat, th73 (FINSEQ_1.singletonSeq_isFinSequence x) (FINSEQ_1.singletonSeq_isFinSequence y),
      (th75 x A).mpr hx, (th76 y A).mpr hy, (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence x)).1]

/-- FINSEQ_3:81 (Th81) — <*x, y*> - A = <*x*> ∧ x ≠ y → x ∉ A ∧ y ∈ A. -/
theorem th81 {x y A : TarskiSet.{u}} (h : subseqDiff (FINSEQ_1.pairSeq x y) A = FINSEQ_1.singletonSeq x) (hxy : x ≠ y) :
    x ∉ A ∧ y ∈ A := by
  have hr : RELAT_1.rng (subseqDiff (FINSEQ_1.pairSeq x y) A) = TARSKI.singleton x := by
    rw [h, ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2]
  rw [th65 (FINSEQ_1.pairSeq_isFinSequence x y), pairSeq_eq_concat,
      FINSEQ_1.th31 (FINSEQ_1.singletonSeq_isFinSequence x) (FINSEQ_1.singletonSeq_isFinSequence y),
      ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2,
      ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence y)).mp rfl).2] at hr
  constructor
  · intro hxA
    have hmem : x ∈ TARSKI.singleton x := (TARSKI.def1 x x).mpr rfl
    rw [← hr] at hmem; exact ((XBOOLE_0.def5 _ _ x).mp hmem).2 hxA
  · by_cases hyA : y ∈ A
    · exact hyA
    · exfalso
      have hmem : y ∈ TARSKI.singleton x := by
        rw [← hr]; exact (XBOOLE_0.def5 _ _ y).mpr ⟨(XBOOLE_0.def3 _ _ y).mpr (Or.inr ((TARSKI.def1 y y).mpr rfl)), hyA⟩
      exact hxy ((TARSKI.def1 x y).mp hmem).symm

/-- FINSEQ_3:82 (Th82) — <*x, y*> - A = <*x, y*> ↔ x ∉ A ∧ y ∉ A. -/
theorem th82 (x y A : TarskiSet.{u}) :
    subseqDiff (FINSEQ_1.pairSeq x y) A = FINSEQ_1.pairSeq x y ↔ x ∉ A ∧ y ∉ A := by
  rw [th69 (FINSEQ_1.pairSeq_isFinSequence x y), pairSeq_eq_concat,
      FINSEQ_1.th31 (FINSEQ_1.singletonSeq_isFinSequence x) (FINSEQ_1.singletonSeq_isFinSequence y),
      ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2,
      ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence y)).mp rfl).2]
  constructor
  · intro hmiss
    constructor
    · intro hx; have hm : x ∈ A ∩ (TARSKI.singleton x ∪ TARSKI.singleton y) := (XBOOLE_0.def4 _ _ x).mpr ⟨hx, (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((TARSKI.def1 x x).mpr rfl))⟩
      rw [hmiss] at hm; exact (XBOOLE_0.empty_iff x).mp hm
    · intro hy; have hm : y ∈ A ∩ (TARSKI.singleton x ∪ TARSKI.singleton y) := (XBOOLE_0.def4 _ _ y).mpr ⟨hy, (XBOOLE_0.def3 _ _ y).mpr (Or.inr ((TARSKI.def1 y y).mpr rfl))⟩
      rw [hmiss] at hm; exact (XBOOLE_0.empty_iff y).mp hm
  · rintro ⟨hx, hy⟩
    exact eq_of_sub (fun z hz => by
      have ⟨hzA, hzU⟩ := (XBOOLE_0.def4 _ _ z).mp hz
      rcases (XBOOLE_0.def3 _ _ z).mp hzU with h1 | h2
      · exact (hx ((TARSKI.def1 x z).mp h1 ▸ hzA)).elim
      · exact (hy ((TARSKI.def1 y z).mp h2 ▸ hzA)).elim) XBOOLE_1.th2

/-- FINSEQ_3:83 (Th83) — len p = k + 1 ∧ q = p | Seg k → (p.(k+1) ∈ A ↔ p - A = q - A). -/
theorem th83 {p q k A : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hk : ORDINAL1.isNatural k)
    (hlen : FINSEQ_1.len p = k +ᶜ FUNCT_3.one) (hq : q = RELAT_1.restrict p (FINSEQ_1.Seg k)) :
    FUNCT_1.apply p (k +ᶜ FUNCT_3.one) ∈ A ↔ subseqDiff p A = subseqDiff q A := by
  have hqf : FINSEQ_1.isFinSequence q := hq ▸ FINSEQ_1.th15 hp hk
  have hp_eq := th55 hp hk hlen hq
  constructor
  · intro hmem
    have h1 := congrArg (fun r => subseqDiff r A) hp_eq
    rw [th73 hqf (FINSEQ_1.singletonSeq_isFinSequence (FUNCT_1.apply p (k +ᶜ FUNCT_3.one))), (th76 (FUNCT_1.apply p (k +ᶜ FUNCT_3.one)) A).mpr hmem, (FINSEQ_1.th34 (subseqDiff_isFinSequence hqf)).1] at h1
    exact h1
  · intro heq
    by_cases hmem : FUNCT_1.apply p (k +ᶜ FUNCT_3.one) ∈ A
    · exact hmem
    · exfalso
      have h1 := congrArg (fun r => subseqDiff r A) hp_eq
      rw [th73 hqf (FINSEQ_1.singletonSeq_isFinSequence (FUNCT_1.apply p (k +ᶜ FUNCT_3.one))), (th75 (FUNCT_1.apply p (k +ᶜ FUNCT_3.one)) A).mpr hmem] at h1
      rw [heq] at h1
      have hlen_eq := congrArg FINSEQ_1.len h1
      rw [FINSEQ_1.th22 (subseqDiff_isFinSequence hqf) (FINSEQ_1.singletonSeq_isFinSequence _),
          ((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence _)).mp rfl).1] at hlen_eq
      have hlN := FINSEQ_1.len_isNatural (subseqDiff_isFinSequence (A := A) hqf)
      have h01 : (∅ : TarskiSet.{u}) = FUNCT_3.one := nat_add_left_cancel hlN zero_isNatural one_isNatural ((nat_add_zero hlN).trans hlen_eq)
      exact zero_lt_one.2 h01

/-- FINSEQ_3:84 (Th84) — len p = k + 1 ∧ q = p | Seg k → (p.(k+1) ∉ A ↔ p - A = (q - A) ^ <*p.(k+1)*>). -/
theorem th84 {p q k A : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hk : ORDINAL1.isNatural k)
    (hlen : FINSEQ_1.len p = k +ᶜ FUNCT_3.one) (hq : q = RELAT_1.restrict p (FINSEQ_1.Seg k)) :
    FUNCT_1.apply p (k +ᶜ FUNCT_3.one) ∉ A ↔
      subseqDiff p A = FINSEQ_1.concat (subseqDiff q A) (FINSEQ_1.singletonSeq (FUNCT_1.apply p (k +ᶜ FUNCT_3.one))) := by
  have hqf : FINSEQ_1.isFinSequence q := hq ▸ FINSEQ_1.th15 hp hk
  have hp_eq := th55 hp hk hlen hq
  constructor
  · intro hnot
    have h1 := congrArg (fun r => subseqDiff r A) hp_eq
    rw [th73 hqf (FINSEQ_1.singletonSeq_isFinSequence (FUNCT_1.apply p (k +ᶜ FUNCT_3.one))), (th75 (FUNCT_1.apply p (k +ᶜ FUNCT_3.one)) A).mpr hnot] at h1
    exact h1
  · intro heq hmem
    have h1 := (th83 hp hk hlen hq).mp hmem
    rw [h1] at heq
    have hlen_eq := congrArg FINSEQ_1.len heq
    rw [FINSEQ_1.th22 (subseqDiff_isFinSequence hqf) (FINSEQ_1.singletonSeq_isFinSequence _),
        ((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence _)).mp rfl).1] at hlen_eq
    have hlN := FINSEQ_1.len_isNatural (subseqDiff_isFinSequence (A := A) hqf)
    exact zero_lt_one.2 (nat_add_left_cancel hlN zero_isNatural one_isNatural ((nat_add_zero hlN).trans hlen_eq))

/-- FINSEQ_3:85 (Th85) — Index shift formula for `p - A`. -/
theorem th85 {p A n B : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hn : n ∈ RELAT_1.dom p) (hB : B = FINSEQ_1.Seg n ∩ RELAT_1.invimage p A) :
    FUNCT_1.apply p n ∈ A ∨ FUNCT_1.apply (subseqDiff p A) (n -ᶜ CARD_1.card B) = FUNCT_1.apply p n := by
  by_cases hA : FUNCT_1.apply p n ∈ A
  · exact Or.inl hA
  · right
    have hnN := th23 hp hn
    have hlenN := FINSEQ_1.len_isNatural hp
    let D : TarskiSet.{u} := RELAT_1.dom p \ RELAT_1.invimage p A
    let X1 : TarskiSet.{u} := D ∩ FINSEQ_1.Seg n
    let X2 : TarskiSet.{u} := D \ FINSEQ_1.Seg n
    have hDsub : D ⊆ FINSEQ_1.Seg (FINSEQ_1.len p) := subseqDiff_diff_sub hp
    have hX1sub : X1 ⊆ FINSEQ_1.Seg n := fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2
    have hX2sub : X2 ⊆ FINSEQ_1.Seg (FINSEQ_1.len p) := fun x hx => hDsub x ((XBOOLE_0.def5 _ _ x).mp hx).1
    have hD_eq : D = X1 ∪ X2 := eq_of_mem fun x => by
      rw [XBOOLE_0.def3]
      exact ⟨fun h => Classical.byCases (fun h1 => Or.inl ((XBOOLE_0.def4 _ _ x).mpr ⟨h, h1⟩)) (fun h2 => Or.inr ((XBOOLE_0.def5 _ _ x).mpr ⟨h, h2⟩)),
             fun h => h.elim (fun h1 => ((XBOOLE_0.def4 _ _ x).mp h1).1) (fun h2 => ((XBOOLE_0.def5 _ _ x).mp h2).1)⟩
    have hX1X2 : ∀ a b, ORDINAL1.isNatural a → ORDINAL1.isNatural b → a ∈ X1 → b ∈ X2 → a <ᵉ b := by
      intro a b ha hb ha1 hb2
      have hale := ((FINSEQ_1.th1 ha).mp (hX1sub a ha1)).2
      have h1b := ((FINSEQ_1.th1 hb).mp (hX2sub b hb2)).1
      have hbnot := ((XBOOLE_0.def5 _ _ b).mp hb2).2
      have hnb : n <ᵉ b := by
        rcases nat_le_total hb hnN with hle | hle
        · exact (hbnot ((FINSEQ_1.th1 hb).mpr ⟨h1b, hle⟩)).elim
        · refine ⟨hle, fun heq => hbnot ((FINSEQ_1.th1 hb).mpr ⟨h1b, heq ▸ nat_le_refl hnN⟩)⟩
      exact nat_lt_of_le_of_lt ha hnN hb hale hnb
    have hSgm_eq : FINSEQ_1.Sgm D = FINSEQ_1.concat (FINSEQ_1.Sgm X1) (FINSEQ_1.Sgm X2) := by
      rw [hD_eq]; exact (th42 hnN hlenN hX1sub hX2sub).mp hX1X2
    -- X1 = Seg n \ B, so card X1 = n - card B
    have hX1_eq : X1 = FINSEQ_1.Seg n \ B := by
      subst hB; apply eq_of_mem; intro x
      rw [XBOOLE_0.def4, XBOOLE_0.def5, XBOOLE_0.def5, XBOOLE_0.def4]
      have hnle : n ≤ᵉ FINSEQ_1.len p := ((th25 hp hnN).mp hn).2
      have hseg_sub : FINSEQ_1.Seg n ⊆ RELAT_1.dom p :=
        (FINSEQ_1.def3 hp) ▸ (FINSEQ_1.th5 hnN hlenN).mp hnle
      exact ⟨fun ⟨⟨_, hnot⟩, hs⟩ => ⟨hs, fun ⟨_, hi⟩ => hnot hi⟩,
             fun ⟨hs, hnot⟩ => ⟨⟨hseg_sub x hs, fun hi => hnot ⟨hs, hi⟩⟩, hs⟩⟩
    have hfin_seg : FINSET_1.isFinite (FINSEQ_1.Seg n) := FINSEQ_1.seg_isFinite hnN
    have hBsub : B ⊆ FINSEQ_1.Seg n := fun x hx => ((XBOOLE_0.def4 _ _ x).mp (hB ▸ hx)).1
    have hfin_B : FINSET_1.isFinite B := FINSET_1.subset_isFinite hBsub hfin_seg
    have hcardX1 : CARD_1.card X1 = n -ᶜ CARD_1.card B := by
      rw [hX1_eq, CARD_2.th44 hfin_seg hfin_B hBsub, FINSEQ_1.th57 hnN]
    have hSX1 := FINSEQ_1.def13 ⟨n, hnN, hX1sub⟩
    have hSX2 := FINSEQ_1.def13 ⟨FINSEQ_1.len p, hlenN, hX2sub⟩
    have hlenX1 : FINSEQ_1.len (FINSEQ_1.Sgm X1) = n -ᶜ CARD_1.card B := (th39 hnN hX1sub).trans hcardX1
    -- n ∈ X1 and n is the maximum of X1, so (Sgm X1).(len (Sgm X1)) = n
    have hnX1 : n ∈ X1 := by
      refine (XBOOLE_0.def4 _ _ n).mpr ⟨(XBOOLE_0.def5 _ _ n).mpr ⟨hn, fun hi => hA ((invimage_iff hp.1).mp hi).2⟩, ?_⟩
      exact (FINSEQ_1.th1 hnN).mpr ⟨((th25 hp hnN).mp hn).1, nat_le_refl hnN⟩
    obtain ⟨k, hkX1, hSk⟩ := (FUNCT_1.def3 hSX1.1.1.1.2).mp (hSX1.2.1.symm ▸ hnX1)
    have hkN := th23 hSX1.1.1 hkX1
    have hkl := ((th25 hSX1.1.1 hkN).mp hkX1).2
    have hk_eq : k = FINSEQ_1.len (FINSEQ_1.Sgm X1) := by
      by_cases heq : k = FINSEQ_1.len (FINSEQ_1.Sgm X1)
      · exact heq
      · exfalso
        have hlt : k <ᵉ FINSEQ_1.len (FINSEQ_1.Sgm X1) := ⟨hkl, heq⟩
        have hlenX1N := FINSEQ_1.len_isNatural hSX1.1.1
        have hmax_dom : FINSEQ_1.len (FINSEQ_1.Sgm X1) ∈ RELAT_1.dom (FINSEQ_1.Sgm X1) :=
          (th25 hSX1.1.1 hlenX1N).mpr ⟨nat_le_trans one_isNatural hkN hlenX1N ((th25 hSX1.1.1 hkN).mp hkX1).1 hkl, nat_le_refl hlenX1N⟩
        have hmax_rng : FUNCT_1.apply (FINSEQ_1.Sgm X1) (FINSEQ_1.len (FINSEQ_1.Sgm X1)) ∈ RELAT_1.rng (FINSEQ_1.Sgm X1) :=
          (FUNCT_1.def3 hSX1.1.1.1.2).mpr ⟨FINSEQ_1.len (FINSEQ_1.Sgm X1), hmax_dom, rfl⟩
        have hmax_mem : FUNCT_1.apply (FINSEQ_1.Sgm X1) (FINSEQ_1.len (FINSEQ_1.Sgm X1)) ∈ X1 := by rw [hSX1.2.1] at hmax_rng; exact hmax_rng
        have hmaxN := mem_seg_isNatural (hX1sub _ hmax_mem)
        have hlt_val := hSX1.2.2 k (FINSEQ_1.len (FINSEQ_1.Sgm X1)) n (FUNCT_1.apply (FINSEQ_1.Sgm X1) (FINSEQ_1.len (FINSEQ_1.Sgm X1))) hkN hlenX1N hnN hmaxN
          ((th25 hSX1.1.1 hkN).mp hkX1).1 hlt (nat_le_refl hlenX1N) hSk rfl
        have hle_n := ((FINSEQ_1.th1 hmaxN).mp (hX1sub _ hmax_mem)).2
        exact (nat_lt_of_lt_of_le hnN hmaxN hnN hlt_val hle_n).2 rfl
    rw [hk_eq] at hkX1 hSk
    have hdom_diff : FINSEQ_1.len (FINSEQ_1.Sgm X1) ∈ RELAT_1.dom (subseqDiff p A) := by
      rw [subseqDiff_dom_eq hp]; change _ ∈ RELAT_1.dom (FINSEQ_1.Sgm D)
      rw [hSgm_eq]; exact th22 hSX1.1.1 hSX2.1.1 hkX1
    rw [← hlenX1, subseqDiff, FUNCT_1.th12 (FINSEQ_1.def13 ⟨FINSEQ_1.len p, hlenN, hDsub⟩).1.1.1.2 hp.1.2 hdom_diff]
    change FUNCT_1.apply p (FUNCT_1.apply (FINSEQ_1.Sgm D) (FINSEQ_1.len (FINSEQ_1.Sgm X1))) = _
    rw [hSgm_eq, (FINSEQ_1.def7 hSX1.1.1 hSX2.1.1).2.1 _ hkX1, hSk]

/-- FINSEQ_3:86 (Th86) — p is FinSequence of D → p - A is FinSequence of D. -/
theorem th86 {D p A : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf D p) :
    FINSEQ_1.isFinSequenceOf D (subseqDiff p A) :=
  ⟨subseqDiff_isFinSequence hp.1, fun y hy => hp.2 y (th66 hp.1 y hy)⟩

/-- FINSEQ_3:87 (Th87) — p is one-to-one → p - A is one-to-one. -/
theorem th87 {p A : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (h11 : FUNCT_1.isOneToOne p) :
    FUNCT_1.isOneToOne (subseqDiff p A) := by
  have hsub := subseqDiff_diff_sub (A := A) hp
  have hS := FINSEQ_1.def13 ⟨FINSEQ_1.len p, FINSEQ_1.len_isNatural hp, hsub⟩
  have hS11 := sgm_oneToOne (FINSEQ_1.len_isNatural hp) hsub
  intro x1 x2 hx1 hx2 heq
  rw [subseqDiff, FUNCT_1.th12 hS.1.1.1.2 hp.1.2 hx1, FUNCT_1.th12 hS.1.1.1.2 hp.1.2 hx2] at heq
  have hx1S : x1 ∈ RELAT_1.dom (FINSEQ_1.Sgm (RELAT_1.dom p \ RELAT_1.invimage p A)) := subseqDiff_dom_eq hp ▸ hx1
  have hx2S : x2 ∈ RELAT_1.dom (FINSEQ_1.Sgm (RELAT_1.dom p \ RELAT_1.invimage p A)) := subseqDiff_dom_eq hp ▸ hx2
  have hy1 : FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom p \ RELAT_1.invimage p A)) x1 ∈ RELAT_1.dom p :=
    ((XBOOLE_0.def5 _ _ _).mp (hS.2.1 ▸ (FUNCT_1.def3 hS.1.1.1.2).mpr ⟨x1, hx1S, rfl⟩)).1
  have hy2 : FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom p \ RELAT_1.invimage p A)) x2 ∈ RELAT_1.dom p :=
    ((XBOOLE_0.def5 _ _ _).mp (hS.2.1 ▸ (FUNCT_1.def3 hS.1.1.1.2).mpr ⟨x2, hx2S, rfl⟩)).1
  exact hS11 x1 x2 hx1S hx2S (h11 _ _ hy1 hy2 heq)

/-- FINSEQ_3:88 (Th88) — p is one-to-one → len (p - A) = len p - card (A ∩ rng p). -/
theorem th88 {p A : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (h11 : FUNCT_1.isOneToOne p) :
    FINSEQ_1.len (subseqDiff p A) = FINSEQ_1.len p -ᶜ CARD_1.card (A ∩ RELAT_1.rng p) := by
  rw [th59 hp]
  -- Bijection p | (p " A) : p " A → A ∩ rng p
  let g := RELAT_1.restrict p (RELAT_1.invimage p A)
  have hg : FUNCT_1.isFunction g := FUNCT_1.restrict_isFunction hp.1
  have hdomg : RELAT_1.dom g = RELAT_1.invimage p A := by
    rw [RELAT_1.th61]
    exact eq_of_sub (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2)
      (fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨((invimage_iff hp.1).mp hx).1, hx⟩)
  have hg11 : FUNCT_1.isOneToOne g := fun x1 x2 hx1 hx2 heq => by
    have hx1i : x1 ∈ RELAT_1.invimage p A := hdomg ▸ hx1
    have hx2i : x2 ∈ RELAT_1.invimage p A := hdomg ▸ hx2
    rw [FUNCT_1.th49 hp.1.2 hx1i, FUNCT_1.th49 hp.1.2 hx2i] at heq
    exact h11 x1 x2 ((invimage_iff hp.1).mp hx1i).1 ((invimage_iff hp.1).mp hx2i).1 heq
  have hrngg : RELAT_1.rng g = A ∩ RELAT_1.rng p := eq_of_mem fun y => by
    rw [FUNCT_1.def3 hg.2, XBOOLE_0.def4, FUNCT_1.def3 hp.1.2]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxi : x ∈ RELAT_1.invimage p A := hdomg ▸ hx
      rw [FUNCT_1.th49 hp.1.2 hxi]
      have ⟨hxd, hpxA⟩ := (invimage_iff hp.1).mp hxi
      exact ⟨hpxA, ⟨x, hxd, rfl⟩⟩
    · rintro ⟨hyA, ⟨x, hxd, rfl⟩⟩
      have hxi : x ∈ RELAT_1.invimage p A := (invimage_iff hp.1).mpr ⟨hxd, hyA⟩
      exact ⟨x, hdomg.symm ▸ hxi, (FUNCT_1.th49 hp.1.2 hxi).symm⟩
  have hcard : CARD_1.card (RELAT_1.invimage p A) = CARD_1.card (A ∩ RELAT_1.rng p) :=
    (CARD_1.th5 _ _).mp ((WELLORD2.are_equipotent_fun _ _).mpr ⟨g, hg, hg11, hdomg, hrngg⟩)
  rw [hcard]

/-- FINSEQ_3:89 (Th89) — p is one-to-one ∧ A ⊆ rng p → len (p - A) = len p - card A. -/
theorem th89 {p A : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (h11 : FUNCT_1.isOneToOne p)
    (hsub : A ⊆ RELAT_1.rng p) :
    FINSEQ_1.len (subseqDiff p A) = FINSEQ_1.len p -ᶜ CARD_1.card A := by
  rw [th88 hp h11, XBOOLE_1.th28 hsub]

/-- FINSEQ_3:90 (Th90) — p is one-to-one ∧ x ∈ rng p → len (p - {x}) = len p - 1. -/
theorem th90 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (h11 : FUNCT_1.isOneToOne p)
    (hx : x ∈ RELAT_1.rng p) :
    FINSEQ_1.len (subseqDiff p (TARSKI.singleton x)) = FINSEQ_1.len p -ᶜ FUNCT_3.one := by
  rw [th89 hp h11 (fun y hy => (TARSKI.def1 x y).mp hy ▸ hx), CARD_1.th30 x, one_eq_num1]

/-! ## One-to-one finite sequences (`Th91`–`Th103`) -/

/-- FINSEQ_3:91 (Th91) — rng p misses rng q ∧ p is 1-1 ∧ q is 1-1 ↔ p ^ q is 1-1. -/
theorem th91 {p q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) :
    (XBOOLE_0.misses (RELAT_1.rng p) (RELAT_1.rng q) ∧ FUNCT_1.isOneToOne p ∧ FUNCT_1.isOneToOne q) ↔
      FUNCT_1.isOneToOne (FINSEQ_1.concat p q) := by
  have hpq := FINSEQ_1.concat_isFinSequence hp hq
  constructor
  · rintro ⟨hmiss, hp11, hq11⟩ x1 x2 hx1 hx2 heq
    rcases FINSEQ_1.th25 hp hq (th23 hpq hx1) hx1 with h1p | ⟨n1, hn1N, hn1q, rfl⟩
    · rcases FINSEQ_1.th25 hp hq (th23 hpq hx2) hx2 with h2p | ⟨n2, _, hn2q, rfl⟩
      · rw [(FINSEQ_1.def7 hp hq).2.1 _ h1p, (FINSEQ_1.def7 hp hq).2.1 _ h2p] at heq
        exact hp11 x1 x2 h1p h2p heq
      · exfalso
        rw [(FINSEQ_1.def7 hp hq).2.1 _ h1p, (FINSEQ_1.def7 hp hq).2.2 _ hn2q] at heq
        have h1r : FUNCT_1.apply p x1 ∈ RELAT_1.rng p := (FUNCT_1.def3 hp.1.2).mpr ⟨x1, h1p, rfl⟩
        have h2r : FUNCT_1.apply p x1 ∈ RELAT_1.rng q := heq ▸ (FUNCT_1.def3 hq.1.2).mpr ⟨n2, hn2q, rfl⟩
        have hm : FUNCT_1.apply p x1 ∈ RELAT_1.rng p ∩ RELAT_1.rng q := (XBOOLE_0.def4 _ _ _).mpr ⟨h1r, h2r⟩
        rw [hmiss] at hm; exact (XBOOLE_0.empty_iff _).mp hm
    · rcases FINSEQ_1.th25 hp hq (th23 hpq hx2) hx2 with h2p | ⟨n2, _, hn2q, rfl⟩
      · exfalso
        rw [(FINSEQ_1.def7 hp hq).2.2 _ hn1q, (FINSEQ_1.def7 hp hq).2.1 _ h2p] at heq
        have h1r : FUNCT_1.apply p x2 ∈ RELAT_1.rng p := (FUNCT_1.def3 hp.1.2).mpr ⟨x2, h2p, rfl⟩
        have h2r : FUNCT_1.apply p x2 ∈ RELAT_1.rng q := heq.symm ▸ (FUNCT_1.def3 hq.1.2).mpr ⟨n1, hn1q, rfl⟩
        have hm : FUNCT_1.apply p x2 ∈ RELAT_1.rng p ∩ RELAT_1.rng q := (XBOOLE_0.def4 _ _ _).mpr ⟨h1r, h2r⟩
        rw [hmiss] at hm; exact (XBOOLE_0.empty_iff _).mp hm
      · rw [(FINSEQ_1.def7 hp hq).2.2 _ hn1q, (FINSEQ_1.def7 hp hq).2.2 _ hn2q] at heq
        rw [hq11 n1 n2 hn1q hn2q heq]
  · intro hpq11
    refine ⟨?_, ?_, ?_⟩
    · by_cases h0 : RELAT_1.rng p ∩ RELAT_1.rng q = ∅
      · exact h0
      · exfalso; obtain ⟨y, hy⟩ := nonempty_ex h0
        have ⟨hyp, hyq⟩ := (XBOOLE_0.def4 _ _ y).mp hy
        obtain ⟨a, hap, hpa⟩ := (FUNCT_1.def3 hp.1.2).mp hyp
        obtain ⟨b, hbq, hqb⟩ := (FUNCT_1.def3 hq.1.2).mp hyq
        have ha_pq : a ∈ RELAT_1.dom (FINSEQ_1.concat p q) := th22 hp hq hap
        have hbN := th23 hq hbq
        have hb_pq : FINSEQ_1.len p +ᶜ b ∈ RELAT_1.dom (FINSEQ_1.concat p q) := by
          rw [(FINSEQ_1.def7 hp hq).1, XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hp)) (nat_isComplex hbN),
              XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hp)) (nat_isComplex (FINSEQ_1.len_isNatural hq))]
          exact FINSEQ_1.th60 hbN (FINSEQ_1.len_isNatural hq) (FINSEQ_1.len_isNatural hp) ((FINSEQ_1.def3 hq) ▸ hbq)
        have heq_ab : a = FINSEQ_1.len p +ᶜ b := hpq11 a (FINSEQ_1.len p +ᶜ b) ha_pq hb_pq
          (by rw [(FINSEQ_1.def7 hp hq).2.1 a hap, (FINSEQ_1.def7 hp hq).2.2 b hbq]; exact hpa.symm.trans hqb)
        rw [heq_ab, ← FINSEQ_1.def3 hp] at hap
        exact th24 hq hbq (th10 (FINSEQ_1.len_isNatural hp) hbN hap)
    · intro x1 x2 hx1 hx2 heq
      exact hpq11 x1 x2 (th22 hp hq hx1) (th22 hp hq hx2)
        (by rw [(FINSEQ_1.def7 hp hq).2.1 _ hx1, (FINSEQ_1.def7 hp hq).2.1 _ hx2]; exact heq)
    · intro x1 x2 hx1 hx2 heq
      have hx1N := th23 hq hx1; have hx2N := th23 hq hx2
      have hlenp := FINSEQ_1.len_isNatural hp
      have h1_pq : FINSEQ_1.len p +ᶜ x1 ∈ RELAT_1.dom (FINSEQ_1.concat p q) := by
        rw [(FINSEQ_1.def7 hp hq).1, XCMPLX_0.add_comm (nat_isComplex hlenp) (nat_isComplex hx1N),
            XCMPLX_0.add_comm (nat_isComplex hlenp) (nat_isComplex (FINSEQ_1.len_isNatural hq))]
        exact FINSEQ_1.th60 hx1N (FINSEQ_1.len_isNatural hq) hlenp ((FINSEQ_1.def3 hq) ▸ hx1)
      have h2_pq : FINSEQ_1.len p +ᶜ x2 ∈ RELAT_1.dom (FINSEQ_1.concat p q) := by
        rw [(FINSEQ_1.def7 hp hq).1, XCMPLX_0.add_comm (nat_isComplex hlenp) (nat_isComplex hx2N),
            XCMPLX_0.add_comm (nat_isComplex hlenp) (nat_isComplex (FINSEQ_1.len_isNatural hq))]
        exact FINSEQ_1.th60 hx2N (FINSEQ_1.len_isNatural hq) hlenp ((FINSEQ_1.def3 hq) ▸ hx2)
      have heq' := hpq11 _ _ h1_pq h2_pq (by rw [(FINSEQ_1.def7 hp hq).2.2 _ hx1, (FINSEQ_1.def7 hp hq).2.2 _ hx2]; exact heq)
      exact nat_add_left_cancel hlenp hx1N hx2N heq'

/-- FINSEQ_3:92 (Th92) — A ⊆ Seg k → Sgm A is one-to-one. -/
theorem th92 {A k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hA : A ⊆ FINSEQ_1.Seg k) :
    FUNCT_1.isOneToOne (FINSEQ_1.Sgm A) :=
  sgm_oneToOne hk hA

/-- FINSEQ_3:93 (Th93) — <*x*> is one-to-one. -/
theorem th93 (x : TarskiSet.{u}) : FUNCT_1.isOneToOne (FINSEQ_1.singletonSeq x) := by
  intro a b ha hb _
  rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).1, FINSEQ_1.th2.1] at ha hb
  exact ((TARSKI.def1 _ a).mp ha).trans ((TARSKI.def1 _ b).mp hb).symm

/-- FINSEQ_3:94 (Th94) — x ≠ y ↔ <*x, y*> is one-to-one. -/
theorem th94 (x y : TarskiSet.{u}) : x ≠ y ↔ FUNCT_1.isOneToOne (FINSEQ_1.pairSeq x y) := by
  rw [pairSeq_eq_concat, ← th91 (FINSEQ_1.singletonSeq_isFinSequence x) (FINSEQ_1.singletonSeq_isFinSequence y),
      ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2,
      ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence y)).mp rfl).2]
  constructor
  · intro hxy
    refine ⟨eq_of_sub (fun z hz => by
      have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ z).mp hz
      exact (hxy (((TARSKI.def1 x z).mp h1).symm.trans ((TARSKI.def1 y z).mp h2))).elim) XBOOLE_1.th2, th93 x, th93 y⟩
  · rintro ⟨hmiss, _, _⟩ rfl
    have hm : x ∈ TARSKI.singleton x ∩ TARSKI.singleton x := (XBOOLE_0.def4 _ _ x).mpr ⟨(TARSKI.def1 x x).mpr rfl, (TARSKI.def1 x x).mpr rfl⟩
    rw [hmiss] at hm; exact (XBOOLE_0.empty_iff x).mp hm

/-- FINSEQ_3:95 (Th95) — x ≠ y ∧ y ≠ z ∧ z ≠ x ↔ <*x, y, z*> is one-to-one. -/
theorem th95 (x y z : TarskiSet.{u}) :
    (x ≠ y ∧ y ≠ z ∧ z ≠ x) ↔ FUNCT_1.isOneToOne (FINSEQ_1.tripleSeq x y z) := by
  have htri : FINSEQ_1.tripleSeq x y z = FINSEQ_1.concat (FINSEQ_1.pairSeq x y) (FINSEQ_1.singletonSeq z) := rfl
  rw [htri, ← th91 (FINSEQ_1.pairSeq_isFinSequence x y) (FINSEQ_1.singletonSeq_isFinSequence z),
      pairSeq_eq_concat, FINSEQ_1.th31 (FINSEQ_1.singletonSeq_isFinSequence x) (FINSEQ_1.singletonSeq_isFinSequence y),
      ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2,
      ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence y)).mp rfl).2,
      ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence z)).mp rfl).2, ← pairSeq_eq_concat, ← th94 x y]
  constructor
  · rintro ⟨hxy, hyz, hzx⟩
    refine ⟨eq_of_sub (fun w hw => by
      have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ w).mp hw
      rw [(TARSKI.def1 z w).mp h2] at h1
      rcases (XBOOLE_0.def3 _ _ z).mp h1 with hzx' | hzy'
      · exact (hzx ((TARSKI.def1 x z).mp hzx')).elim
      · exact (hyz ((TARSKI.def1 y z).mp hzy').symm).elim) XBOOLE_1.th2, hxy, th93 z⟩
  · rintro ⟨hmiss, hxy, _⟩
    refine ⟨hxy, fun hyz => ?_, fun hzx => ?_⟩
    · subst hyz; have hm : y ∈ (TARSKI.singleton x ∪ TARSKI.singleton y) ∩ TARSKI.singleton y := (XBOOLE_0.def4 _ _ y).mpr ⟨(XBOOLE_0.def3 _ _ y).mpr (Or.inr ((TARSKI.def1 y y).mpr rfl)), (TARSKI.def1 y y).mpr rfl⟩
      rw [hmiss] at hm; exact (XBOOLE_0.empty_iff y).mp hm
    · subst hzx; have hm : z ∈ (TARSKI.singleton z ∪ TARSKI.singleton y) ∩ TARSKI.singleton z := (XBOOLE_0.def4 _ _ z).mpr ⟨(XBOOLE_0.def3 _ _ z).mpr (Or.inl ((TARSKI.def1 z z).mpr rfl)), (TARSKI.def1 z z).mpr rfl⟩
      rw [hmiss] at hm; exact (XBOOLE_0.empty_iff z).mp hm

private theorem len_eq_card_rng_of_oneToOne {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (h11 : FUNCT_1.isOneToOne p) :
    FINSEQ_1.len p = CARD_1.card (RELAT_1.rng p) := by
  have heq : TARSKI.are_equipotent (RELAT_1.dom p) (RELAT_1.rng p) :=
    (WELLORD2.are_equipotent_fun _ _).mpr ⟨p, hp.1, h11, rfl, rfl⟩
  have hc := (CARD_1.th5 _ _).mp heq
  rwa [← FINSEQ_1.def3 hp, FINSEQ_1.th57 (FINSEQ_1.len_isNatural hp)] at hc

/-- FINSEQ_3:96 (Th96) — p is 1-1 ∧ rng p = {x} → len p = 1. -/
theorem th96 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (h11 : FUNCT_1.isOneToOne p)
    (hr : RELAT_1.rng p = TARSKI.singleton x) : FINSEQ_1.len p = FUNCT_3.one := by
  rw [len_eq_card_rng_of_oneToOne hp h11, hr, CARD_1.th30 x, one_eq_num1]

/-- FINSEQ_3:97 (Th97) — p is 1-1 ∧ rng p = {x} → p = <*x*>. -/
theorem th97 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (h11 : FUNCT_1.isOneToOne p)
    (hr : RELAT_1.rng p = TARSKI.singleton x) : p = FINSEQ_1.singletonSeq x :=
  (FINSEQ_1.th39 hp).mpr ⟨th96 hp h11 hr, hr⟩

/-- FINSEQ_3:98 (Th98) — p is 1-1 ∧ rng p = {x, y} ∧ x ≠ y → len p = 2. -/
theorem th98 {p x y : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (h11 : FUNCT_1.isOneToOne p)
    (hr : RELAT_1.rng p = TARSKI.upair x y) (hxy : x ≠ y) : FINSEQ_1.len p = CARD_1.num2 := by
  rw [len_eq_card_rng_of_oneToOne hp h11, hr, CARD_2.th57 hxy]

/-- FINSEQ_3:99 (Th99) — p is 1-1 ∧ rng p = {x, y} ∧ x ≠ y → p = <*x, y*> ∨ p = <*y, x*>. -/
theorem th99 {p x y : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (h11 : FUNCT_1.isOneToOne p)
    (hr : RELAT_1.rng p = TARSKI.upair x y) (hxy : x ≠ y) :
    p = FINSEQ_1.pairSeq x y ∨ p = FINSEQ_1.pairSeq y x := by
  have hlen := th98 hp h11 hr hxy
  have hdom : RELAT_1.dom p = TARSKI.upair FUNCT_3.one CARD_1.num2 := by
    rw [← FINSEQ_1.def3 hp, hlen, FINSEQ_1.th2.2]
  have h1d : FUNCT_3.one ∈ RELAT_1.dom p := hdom ▸ (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  have h2d : CARD_1.num2 ∈ RELAT_1.dom p := hdom ▸ (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  have h1r : FUNCT_1.apply p FUNCT_3.one ∈ TARSKI.upair x y := hr ▸ (FUNCT_1.def3 hp.1.2).mpr ⟨_, h1d, rfl⟩
  have h2r : FUNCT_1.apply p CARD_1.num2 ∈ TARSKI.upair x y := hr ▸ (FUNCT_1.def3 hp.1.2).mpr ⟨_, h2d, rfl⟩
  have hne12 : FUNCT_3.one ≠ CARD_1.num2 := fun h => by
    rw [one_eq_num1] at h
    have hm : CARD_1.num1 ∈ CARD_1.num2 := (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
    rw [← h] at hm; exact not_mem_self CARD_1.num1 hm
  have hne_val : FUNCT_1.apply p FUNCT_3.one ≠ FUNCT_1.apply p CARD_1.num2 := fun h => hne12 (h11 _ _ h1d h2d h)
  rcases (TARSKI.def2 x y _).mp h1r with h1x | h1y
  · rcases (TARSKI.def2 x y _).mp h2r with h2x | h2y
    · exact (hne_val (h1x.trans h2x.symm)).elim
    · exact Or.inl ((FINSEQ_1.th44 hp).mpr ⟨hlen, h1x, h2y⟩)
  · rcases (TARSKI.def2 x y _).mp h2r with h2x | h2y
    · exact Or.inr ((FINSEQ_1.th44 hp).mpr ⟨hlen, h1y, h2x⟩)
    · exact (hne_val (h1y.trans h2y.symm)).elim

/-- FINSEQ_3:101 (Th101) — p is 1-1 ∧ rng p = {x, y, z} ∧ x, y, z distinct → len p = 3. -/
theorem th101 {p x y z : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (h11 : FUNCT_1.isOneToOne p)
    (hr : RELAT_1.rng p = ENUMSET1.enumset3 x y z) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    FINSEQ_1.len p = CARD_1.num3 := by
  rw [len_eq_card_rng_of_oneToOne hp h11, hr]
  have hun : ENUMSET1.enumset3 x y z = TARSKI.upair x y ∪ TARSKI.singleton z := eq_of_mem fun w => by
    rw [ENUMSET1.def1, XBOOLE_0.def3, TARSKI.def2, TARSKI.def1]
    exact ⟨fun h => h.elim (Or.inl ∘ Or.inl) (fun h2 => h2.elim (Or.inl ∘ Or.inr) Or.inr),
           fun h => h.elim (fun h1 => h1.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr)⟩
  have hmiss : XBOOLE_0.misses (TARSKI.upair x y) (TARSKI.singleton z) := eq_of_sub (fun w hw => by
    have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ w).mp hw
    rw [(TARSKI.def1 z w).mp h2] at h1
    rcases (TARSKI.def2 x y z).mp h1 with h | h
    · exact (hxz h.symm).elim
    · exact (hyz h.symm).elim) XBOOLE_1.th2
  have hfin1 : FINSET_1.isFinite (TARSKI.upair x y) := FINSET_1.upair_isFinite x y
  have hfin2 : FINSET_1.isFinite (TARSKI.singleton z) := FINSET_1.singleton_isFinite z
  rw [hun, CARD_2.th40 hfin1 hfin2 hmiss, CARD_2.th57 hxy, CARD_1.th30 z, ← one_eq_num1, ← succ_eq_add_one num2_isNatural]
  rfl

/-- FINSEQ_3:100 (Th100) — p is 1-1 ∧ rng p = {x, y, z} ∧ <*x, y, z*> is 1-1 → len p = 3. -/
theorem th100 {p x y z : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (h11 : FUNCT_1.isOneToOne p)
    (hr : RELAT_1.rng p = ENUMSET1.enumset3 x y z) (ht : FUNCT_1.isOneToOne (FINSEQ_1.tripleSeq x y z)) :
    FINSEQ_1.len p = CARD_1.num3 := by
  have ⟨hxy, hyz, hzx⟩ := (th95 x y z).mpr ht
  exact th101 hp h11 hr hxy hyz (fun h => hzx h.symm)

/-- FINSEQ_3:102 (Th102) — Nonempty FinSequence of D splits as <*d*> ^ df1. -/
theorem th102 {D df : TarskiSet.{u}} (hdf : FINSEQ_1.isFinSequenceOf D df) (hne : df ≠ ∅) :
    ∃ d df1, d ∈ D ∧ FINSEQ_1.isFinSequenceOf D df1 ∧ d = FUNCT_1.apply df FUNCT_3.one ∧
      df = FINSEQ_1.concat (FINSEQ_1.singletonSeq d) df1 := by
  have hlen0 : FINSEQ_1.len df ≠ ∅ := fun h0 => hne (RELAT_1.th41 hdf.1.1.1 (Or.inl (by rw [← FINSEQ_1.def3 hdf.1, h0, FINSEQ_1.seg_zero])))
  have hlenN := FINSEQ_1.len_isNatural hdf.1
  rcases NAT_1.th6 hlenN with h0 | ⟨m, hmN, hlen_eq⟩
  · exact (hlen0 h0).elim
  · have h1d : FUNCT_3.one ∈ RELAT_1.dom df :=
      (th25 hdf.1 one_isNatural).mpr ⟨nat_le_refl one_isNatural, nat_one_le_of_ne_zero hlenN hlen0⟩
    let d := FUNCT_1.apply df FUNCT_3.one
    have hd : d ∈ D := hdf.2 d ((FUNCT_1.def3 hdf.1.1.2).mpr ⟨FUNCT_3.one, h1d, rfl⟩)
    obtain ⟨df1, hdf1, hdom1, hval1⟩ := FUNCT_1.sch_Lambda (FINSEQ_1.Seg m) (fun k => FUNCT_1.apply df (FUNCT_3.one +ᶜ k))
    have hdf1_fs : FINSEQ_1.isFinSequence df1 := ⟨hdf1, m, hmN, hdom1⟩
    have hdf1_len : FINSEQ_1.len df1 = m := FINSEQ_1.th6 (FINSEQ_1.len_isNatural hdf1_fs) hmN ((FINSEQ_1.def3 hdf1_fs).trans hdom1)
    have hdf1_of : FINSEQ_1.isFinSequenceOf D df1 := ⟨hdf1_fs, fun y hy => by
      obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hdf1.2).mp hy
      have hks : k ∈ FINSEQ_1.Seg m := hdom1 ▸ hk
      rw [hval1 k hks]
      have hkN := mem_seg_isNatural hks
      have hk1_dom : FUNCT_3.one +ᶜ k ∈ RELAT_1.dom df := by
        rw [← FINSEQ_1.def3 hdf.1, hlen_eq, XCMPLX_0.add_comm (nat_isComplex one_isNatural) (nat_isComplex hkN)]
        exact FINSEQ_1.th60 hkN hmN one_isNatural hks
      exact hdf.2 _ ((FUNCT_1.def3 hdf.1.1.2).mpr ⟨_, hk1_dom, rfl⟩)⟩
    refine ⟨d, df1, hd, hdf1_of, rfl, ?_⟩
    have hs := FINSEQ_1.singletonSeq_isFinSequence d
    refine th38 hs hdf1_fs hdf.1 ?_ ?_ ?_
    · rw [hlen_eq, ((FINSEQ_1.th39 hs).mp rfl).1, hdf1_len, XCMPLX_0.add_comm (nat_isComplex hmN) (nat_isComplex one_isNatural)]
    · intro k _ hk
      rw [((FINSEQ_1.th38 hs).mp rfl).1, FINSEQ_1.th2.1] at hk
      rw [(TARSKI.def1 _ k).mp hk, ((FINSEQ_1.th40 hs).mp rfl).2]
    · intro k _ hk
      rw [((FINSEQ_1.th39 hs).mp rfl).1, hval1 k (hdom1 ▸ hk)]

/-- FINSEQ_3:103 (Th103) — i ∈ dom df → (<*d*> ^ df).(i + 1) = df.i. -/
theorem th103 {df d i : TarskiSet.{u}} (hdf : FINSEQ_1.isFinSequence df) (hi : i ∈ RELAT_1.dom df) :
    FUNCT_1.apply (FINSEQ_1.concat (FINSEQ_1.singletonSeq d) df) (i +ᶜ FUNCT_3.one) = FUNCT_1.apply df i := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence d
  have h1 : FINSEQ_1.len (FINSEQ_1.singletonSeq d) = FUNCT_3.one := ((FINSEQ_1.th39 hs).mp rfl).1
  rw [XCMPLX_0.add_comm (nat_isComplex (th23 hdf hi)) (nat_isComplex one_isNatural), ← h1]
  exact (FINSEQ_1.def7 hs hdf).2.2 i hi


/-! ## Deleting an element `Del(p, i)` (`Def2`, `Th104`–`Th118`) -/

/-- FINSEQ_3:def 2 — `Del(p, i) = p * Sgm (dom p \ {i})`. -/
noncomputable def Del (p i : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.comp (FINSEQ_1.Sgm (RELAT_1.dom p \ TARSKI.singleton i)) p

private theorem del_diff_sub {p i : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    RELAT_1.dom p \ TARSKI.singleton i ⊆ FINSEQ_1.Seg (FINSEQ_1.len p) := fun x hx =>
  (FINSEQ_1.def3 hp) ▸ ((XBOOLE_0.def5 _ _ x).mp hx).1

theorem del_isFinSequence {p i : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    FINSEQ_1.isFinSequence (Del p i) := by
  have hS := FINSEQ_1.def13 ⟨FINSEQ_1.len p, FINSEQ_1.len_isNatural hp, del_diff_sub (i := i) hp⟩
  refine FINSEQ_1.th16 hS.1.1 hp.1 ?_
  rw [hS.2.1]; exact fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1

private theorem del_dom_eq {p i : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    RELAT_1.dom (Del p i) = RELAT_1.dom (FINSEQ_1.Sgm (RELAT_1.dom p \ TARSKI.singleton i)) := by
  have hS := FINSEQ_1.def13 ⟨FINSEQ_1.len p, FINSEQ_1.len_isNatural hp, del_diff_sub (i := i) hp⟩
  apply eq_of_mem; intro x; rw [Del, FUNCT_1.th11 hS.1.1.1.2]
  constructor
  · exact And.left
  · intro hx
    have hrng : FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom p \ TARSKI.singleton i)) x ∈ RELAT_1.rng (FINSEQ_1.Sgm (RELAT_1.dom p \ TARSKI.singleton i)) :=
      (FUNCT_1.def3 hS.1.1.1.2).mpr ⟨x, hx, rfl⟩
    rw [hS.2.1] at hrng
    exact ⟨hx, ((XBOOLE_0.def5 _ _ _).mp hrng).1⟩

/-- FINSEQ_3:107 (Th107) — n = m + 1 ∧ i ∈ Seg n → len (Sgm (Seg n \ {i})) = m. -/
theorem th107 {n m i : TarskiSet.{u}} (hm : ORDINAL1.isNatural m)
    (hn : n = m +ᶜ FUNCT_3.one) (hi : i ∈ FINSEQ_1.Seg n) :
    FINSEQ_1.len (FINSEQ_1.Sgm (FINSEQ_1.Seg n \ TARSKI.singleton i)) = m := by
  have hnN : ORDINAL1.isNatural n := hn ▸ NAT_1.add_isNatural hm one_isNatural
  have hsub : FINSEQ_1.Seg n \ TARSKI.singleton i ⊆ FINSEQ_1.Seg n := fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1
  have hfin_n := FINSEQ_1.seg_isFinite hnN
  have hsub_i : TARSKI.singleton i ⊆ FINSEQ_1.Seg n := fun x hx => (TARSKI.def1 i x).mp hx ▸ hi
  rw [th39 hnN hsub, CARD_2.th44 hfin_n (FINSET_1.singleton_isFinite i) hsub_i,
      FINSEQ_1.th57 hnN, CARD_1.th30 i, ← one_eq_num1, hn]
  exact nat_add_sub_cancel hm one_isNatural

/-- FINSEQ_3:104 (Th104) — Length and no-op characterization of Del(p, i). -/
theorem th104 {p i : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    (i ∈ RELAT_1.dom p → ∃ m, ORDINAL1.isNatural m ∧ FINSEQ_1.len p = m +ᶜ FUNCT_3.one ∧ FINSEQ_1.len (Del p i) = m) ∧
    (i ∉ RELAT_1.dom p → Del p i = p) := by
  constructor
  · intro hi
    have hlenN := FINSEQ_1.len_isNatural hp
    rcases NAT_1.th6 hlenN with h0 | ⟨m, hmN, hlen_eq⟩
    · rw [← FINSEQ_1.def3 hp, h0, FINSEQ_1.seg_zero] at hi; exact ((XBOOLE_0.empty_iff i).mp hi).elim
    · refine ⟨m, hmN, hlen_eq, ?_⟩
      have hS := FINSEQ_1.def13 ⟨FINSEQ_1.len p, hlenN, del_diff_sub (i := i) hp⟩
      rw [(th29 (del_isFinSequence hp) hS.1.1).mpr (del_dom_eq hp), ← FINSEQ_1.def3 hp]
      exact th107 hmN hlen_eq ((FINSEQ_1.def3 hp) ▸ hi)
  · intro hnot
    have hdiff : RELAT_1.dom p \ TARSKI.singleton i = FINSEQ_1.Seg (FINSEQ_1.len p) := by
      rw [← FINSEQ_1.def3 hp]
      exact eq_of_sub (fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1)
        (fun x hx => (XBOOLE_0.def5 _ _ x).mpr ⟨hx, fun hs => hnot ((TARSKI.def1 i x).mp hs ▸ ((FINSEQ_1.def3 hp).symm ▸ hx))⟩)
    rw [Del, hdiff, th48 (FINSEQ_1.len_isNatural hp), FINSEQ_2.idseq]
    have hfun : FUNCT_1.isFunction (RELAT_1.comp (RELAT_1.id (FINSEQ_1.Seg (FINSEQ_1.len p))) p) :=
      FUNCT_1.comp_isFunction (FUNCT_1.id_isFunction _) hp.1
    have hdom : RELAT_1.dom (RELAT_1.comp (RELAT_1.id (FINSEQ_1.Seg (FINSEQ_1.len p))) p) = RELAT_1.dom p := by
      apply eq_of_mem; intro x; rw [FUNCT_1.th11 (FUNCT_1.id_isFunction _).2, RELAT_1.th45.1]
      exact ⟨fun ⟨h1, _⟩ => (FINSEQ_1.def3 hp) ▸ h1, fun hx => by
        have hxs : x ∈ FINSEQ_1.Seg (FINSEQ_1.len p) := (FINSEQ_1.def3 hp).symm ▸ hx
        exact ⟨hxs, by rw [FUNCT_1.th18 hxs]; exact hx⟩⟩
    refine FUNCT_1.th2 hfun hp.1 hdom fun x hx => ?_
    have hxs : x ∈ FINSEQ_1.Seg (FINSEQ_1.len p) := (FINSEQ_1.def3 hp).symm ▸ (hdom ▸ hx)
    rw [FUNCT_1.th12 (FUNCT_1.id_isFunction _).2 hp.1.2 hx, FUNCT_1.th18 hxs]

/-- FINSEQ_3:106 (Th106) — rng (Del(p, i)) ⊆ rng p. -/
theorem th106 {p i : TarskiSet.{u}} (_hp : FINSEQ_1.isFinSequence p) :
    RELAT_1.rng (Del p i) ⊆ RELAT_1.rng p :=
  RELAT_1.th26

/-- FINSEQ_3:105 (Th105) — p is FinSequence of D → Del(p, i) is FinSequence of D. -/
theorem th105 {D p i : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf D p) :
    FINSEQ_1.isFinSequenceOf D (Del p i) :=
  ⟨del_isFinSequence hp.1, fun y hy => hp.2 y (th106 hp.1 y hy)⟩

/-- FINSEQ_3:108 (Th108) — Explicit formula for Sgm (Seg (m + 1) \ {k}). -/
theorem th108 {i k m n : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hk : ORDINAL1.isNatural k)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (hnm : n = m +ᶜ FUNCT_3.one) (hkS : k ∈ FINSEQ_1.Seg n) (hiS : i ∈ FINSEQ_1.Seg m) :
    (FUNCT_3.one ≤ᵉ i ∧ i <ᵉ k → FUNCT_1.apply (FINSEQ_1.Sgm (FINSEQ_1.Seg n \ TARSKI.singleton k)) i = i) ∧
    (k ≤ᵉ i ∧ i ≤ᵉ m → FUNCT_1.apply (FINSEQ_1.Sgm (FINSEQ_1.Seg n \ TARSKI.singleton k)) i = i +ᶜ FUNCT_3.one) := by
  letI := Classical.propDecidable
  let F : TarskiSet.{u} → TarskiSet.{u} := fun j => if j <ᵉ k then j else j +ᶜ FUNCT_3.one
  obtain ⟨g, hg, hdomg, hvalg⟩ := FUNCT_1.sch_Lambda (FINSEQ_1.Seg m) F
  have hg_fs : FINSEQ_1.isFinSequence g := ⟨hg, m, hm, hdomg⟩
  have hglen : FINSEQ_1.len g = m := FINSEQ_1.th6 (FINSEQ_1.len_isNatural hg_fs) hm ((FINSEQ_1.def3 hg_fs).trans hdomg)
  have hg_of : FINSEQ_1.isFinSequenceOf ORDINAL1.omega g := ⟨hg_fs, fun y hy => by
    obtain ⟨j, hj, rfl⟩ := (FUNCT_1.def3 hg.2).mp hy
    have hjs : j ∈ FINSEQ_1.Seg m := hdomg ▸ hj
    have hjN := mem_seg_isNatural hjs
    rw [hvalg j hjs]; dsimp only [F]
    by_cases hjk : j <ᵉ k
    · rw [ite_eq_left hjk]; exact (ORDINAL1.def12 j).mp hjN
    · rw [ite_eq_right hjk]; exact (ORDINAL1.def12 _).mp (NAT_1.add_isNatural hjN one_isNatural)⟩
  have hgrng : RELAT_1.rng g = FINSEQ_1.Seg n \ TARSKI.singleton k := eq_of_mem fun y => by
    rw [FUNCT_1.def3 hg.2, XBOOLE_0.def5, TARSKI.def1]; constructor
    · rintro ⟨j, hj, rfl⟩
      have hjs : j ∈ FINSEQ_1.Seg m := hdomg ▸ hj
      have hjN := mem_seg_isNatural hjs
      have ⟨h1j, hjm⟩ := (FINSEQ_1.th1 hjN).mp hjs
      rw [hvalg j hjs]; dsimp only [F]
      by_cases hlt : j <ᵉ k
      · rw [ite_eq_left hlt]
        refine ⟨(FINSEQ_1.th1 hjN).mpr ⟨h1j, hnm ▸ nat_le_trans hjN hm (NAT_1.add_isNatural hm one_isNatural) hjm (nat_le_add_right hm one_isNatural)⟩, hlt.2⟩
      · rw [ite_eq_right hlt]
        have hkj : k ≤ᵉ j := by
          rcases nat_le_total hjN hk with hle | hle
          · by_cases heq : j = k
            · rw [heq]; exact nat_le_refl hk
            · exact (hlt ⟨hle, heq⟩).elim
          · exact hle
        have hj1_mem : j +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg n := by
          rw [hnm]; exact FINSEQ_1.th60 hjN hm one_isNatural hjs
        have hj1_ne : j +ᶜ FUNCT_3.one ≠ k := fun heq => by
          have hlt_j : j <ᵉ j +ᶜ FUNCT_3.one := by
            have := XREAL_1.th8 (nat_isReal zero_isNatural) (nat_isReal one_isNatural) (nat_isReal hjN) (nat_isReal hjN) zero_lt_one (nat_le_refl hjN)
            rwa [nat_zero_add hjN, XCMPLX_0.add_comm (nat_isComplex one_isNatural) (nat_isComplex hjN)] at this
          rw [heq] at hlt_j
          exact (nat_lt_of_lt_of_le hjN hk hjN hlt_j hkj).2 rfl
        exact ⟨hj1_mem, hj1_ne⟩
    · rintro ⟨hyS, hynk⟩
      have hyN := mem_seg_isNatural hyS
      have ⟨h1y, hyn⟩ := (FINSEQ_1.th1 hyN).mp hyS
      rcases nat_le_total hyN hk with hyk | hky
      · have hlt : y <ᵉ k := ⟨hyk, hynk⟩
        have hkm : k ≤ᵉ m +ᶜ FUNCT_3.one := hnm ▸ ((FINSEQ_1.th1 hk).mp hkS).2
        have hym : y ≤ᵉ m := (NAT_1.th13 hyN hm).mp (nat_lt_of_lt_of_le hyN hk (NAT_1.add_isNatural hm one_isNatural) hlt hkm)
        have hys : y ∈ FINSEQ_1.Seg m := (FINSEQ_1.th1 hyN).mpr ⟨h1y, hym⟩
        refine ⟨y, hdomg.symm ▸ hys, ?_⟩
        rw [hvalg y hys]; dsimp only [F]; rw [ite_eq_left hlt]
      · have hky_lt : k <ᵉ y := ⟨hky, fun h => hynk h.symm⟩
        have hy0 : y ≠ ∅ := fun h0 => (nat_lt_of_lt_of_le zero_isNatural one_isNatural zero_isNatural zero_lt_one (h0 ▸ h1y)).2 rfl
        rcases NAT_1.th6 hyN with h0 | ⟨j, hjN, rfl⟩
        · exact (hy0 h0).elim
        · have hjm : j ≤ᵉ m := (XREAL_1.th6 (nat_isReal hjN) (nat_isReal hm) (nat_isReal one_isNatural)).mpr (hnm ▸ hyn)
          have hkj : k ≤ᵉ j := (NAT_1.th13 hk hjN).mp hky_lt
          have h1j : FUNCT_3.one ≤ᵉ j := nat_le_trans one_isNatural hk hjN ((FINSEQ_1.th1 hk).mp hkS).1 hkj
          have hjs : j ∈ FINSEQ_1.Seg m := (FINSEQ_1.th1 hjN).mpr ⟨h1j, hjm⟩
          have hnot_lt : ¬(j <ᵉ k) := fun hlt => (nat_lt_of_lt_of_le hjN hk hjN hlt hkj).2 rfl
          refine ⟨j, hdomg.symm ▸ hjs, ?_⟩
          rw [hvalg j hjs]; dsimp only [F]; rw [ite_eq_right hnot_lt]
  have hsub : FINSEQ_1.Seg n \ TARSKI.singleton k ⊆ FINSEQ_1.Seg n := fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1
  have hg_eq : g = FINSEQ_1.Sgm (FINSEQ_1.Seg n \ TARSKI.singleton k) := by
    refine FINSEQ_1.def13_unique ⟨n, hn, hsub⟩ hg_of hgrng ?_
    intro a b k1 k2 ha hb _ _ h1a hab hbm heq1 heq2
    rw [hglen] at hbm
    have has : a ∈ FINSEQ_1.Seg m := (FINSEQ_1.th1 ha).mpr ⟨h1a, nat_le_trans ha hb hm hab.1 hbm⟩
    have hbs : b ∈ FINSEQ_1.Seg m := (FINSEQ_1.th1 hb).mpr ⟨nat_le_trans one_isNatural ha hb h1a hab.1, hbm⟩
    rw [hvalg a has] at heq1; rw [hvalg b hbs] at heq2
    rw [heq1, heq2]; dsimp only [F]
    by_cases h1 : a <ᵉ k <;> by_cases h2 : b <ᵉ k
    · rw [ite_eq_left h1, ite_eq_left h2]; exact hab
    · rw [ite_eq_left h1, ite_eq_right h2]
      have hlt_b : b <ᵉ b +ᶜ FUNCT_3.one := by
        have := XREAL_1.th8 (nat_isReal zero_isNatural) (nat_isReal one_isNatural) (nat_isReal hb) (nat_isReal hb) zero_lt_one (nat_le_refl hb)
        rwa [nat_zero_add hb, XCMPLX_0.add_comm (nat_isComplex one_isNatural) (nat_isComplex hb)] at this
      exact nat_lt_trans ha hb (NAT_1.add_isNatural hb one_isNatural) hab hlt_b
    · exfalso; exact h1 (nat_lt_trans ha hb hk hab h2)
    · rw [ite_eq_right h1, ite_eq_right h2]
      exact XREAL_1.th8 (nat_isReal ha) (nat_isReal hb) (nat_isReal one_isNatural) (nat_isReal one_isNatural) hab (nat_le_refl one_isNatural)
  rw [← hg_eq, hvalg i hiS]; dsimp only [F]
  constructor
  · intro ⟨_, hilt⟩; rw [ite_eq_left hilt]
  · intro ⟨hki, _⟩; rw [ite_eq_right (fun hilt => (nat_lt_of_lt_of_le hi hk hi hilt hki).2 rfl)]

/-- FINSEQ_3:109 (Th109) — len f = m + 1 ∧ n ∈ dom f → len (Del(f, n)) = m. -/
theorem th109 {f m n : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hm : ORDINAL1.isNatural m)
    (hlen : FINSEQ_1.len f = m +ᶜ FUNCT_3.one) (hn : n ∈ RELAT_1.dom f) :
    FINSEQ_1.len (Del f n) = m := by
  obtain ⟨m', hm', hlen', hdel⟩ := (th104 hf).1 hn
  have heq : m' = m := XCMPLX_1.th2 (nat_isComplex hm') (nat_isComplex hm) (nat_isComplex one_isNatural) (hlen'.symm.trans hlen)
  exact hdel.trans heq

/-- FINSEQ_3:110 (Th110) — k < n → Del(f, n).k = f.k. -/
theorem th110 {f k n : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hk : ORDINAL1.isNatural k)
    (hn : ORDINAL1.isNatural n) (hkn : k <ᵉ n) :
    FUNCT_1.apply (Del f n) k = FUNCT_1.apply f k := by
  by_cases hn_dom : n ∈ RELAT_1.dom f
  · have hlenN := FINSEQ_1.len_isNatural hf
    rcases NAT_1.th6 hlenN with h0 | ⟨m, hmN, hlen_eq⟩
    · rw [← FINSEQ_1.def3 hf, h0, FINSEQ_1.seg_zero] at hn_dom; exact ((XBOOLE_0.empty_iff n).mp hn_dom).elim
    · by_cases hk_dom : k ∈ RELAT_1.dom (Del f n)
      · have hS := FINSEQ_1.def13 ⟨FINSEQ_1.len f, hlenN, del_diff_sub (i := n) hf⟩
        have hdel_len : FINSEQ_1.len (Del f n) = m := th109 hf hmN hlen_eq hn_dom
        have hkS : k ∈ FINSEQ_1.Seg m := hdel_len ▸ ((FINSEQ_1.def3 (del_isFinSequence hf)) ▸ hk_dom)
        have h1k := ((FINSEQ_1.th1 hk).mp hkS).1
        rw [Del, FUNCT_1.th12 hS.1.1.1.2 hf.1.2 hk_dom, ← FINSEQ_1.def3 hf,
            (th108 hk hn hmN hlenN hlen_eq ((FINSEQ_1.def3 hf) ▸ hn_dom) hkS).1 ⟨h1k, hkn⟩]
      · have hk_not_f : k ∉ RELAT_1.dom f := by
          intro hkf
          have hdel_len : FINSEQ_1.len (Del f n) = m := th109 hf hmN hlen_eq hn_dom
          have ⟨h1k, _⟩ := (th25 hf hk).mp hkf
          have hnm : n ≤ᵉ m +ᶜ FUNCT_3.one := hlen_eq ▸ ((th25 hf hn).mp hn_dom).2
          have hkm : k ≤ᵉ m := (NAT_1.th13 hk hmN).mp (nat_lt_of_lt_of_le hk hn (NAT_1.add_isNatural hmN one_isNatural) hkn hnm)
          exact hk_dom ((th25 (del_isFinSequence hf) hk).mpr ⟨h1k, hdel_len ▸ hkm⟩)
        rw [(FUNCT_1.def2 (f := Del f n) (x := k)).2 hk_dom, (FUNCT_1.def2 (f := f) (x := k)).2 hk_not_f]
  · rw [(th104 hf).2 hn_dom]

/-- FINSEQ_3:111 (Th111) — len f = m + 1 ∧ n ∈ dom f ∧ n ≤ k ∧ k ≤ m → Del(f, n).k = f.(k + 1). -/
theorem th111 {f k m n : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hk : ORDINAL1.isNatural k)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (hlen : FINSEQ_1.len f = m +ᶜ FUNCT_3.one) (hndom : n ∈ RELAT_1.dom f) (hnk : n ≤ᵉ k) (hkm : k ≤ᵉ m) :
    FUNCT_1.apply (Del f n) k = FUNCT_1.apply f (k +ᶜ FUNCT_3.one) := by
  have hlenN := FINSEQ_1.len_isNatural hf
  have hS := FINSEQ_1.def13 ⟨FINSEQ_1.len f, hlenN, del_diff_sub (i := n) hf⟩
  have h1n := ((th25 hf hn).mp hndom).1
  have h1k := nat_le_trans one_isNatural hn hk h1n hnk
  have hkS : k ∈ FINSEQ_1.Seg m := (FINSEQ_1.th1 hk).mpr ⟨h1k, hkm⟩
  have hdel_len : FINSEQ_1.len (Del f n) = m := th109 hf hm hlen hndom
  have hkdom : k ∈ RELAT_1.dom (Del f n) := (FINSEQ_1.def3 (del_isFinSequence hf)).symm ▸ hdel_len.symm ▸ hkS
  rw [Del, FUNCT_1.th12 hS.1.1.1.2 hf.1.2 hkdom, ← FINSEQ_1.def3 hf,
      (th108 hk hn hm hlenN hlen ((FINSEQ_1.def3 hf) ▸ hndom) hkS).2 ⟨hnk, hkm⟩]

/-- FINSEQ_3:112 (Th112) — k ≤ n → (f | n).k = f.k. -/
theorem th112 {f k n : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hk : ORDINAL1.isNatural k)
    (hn : ORDINAL1.isNatural n) (hkn : k ≤ᵉ n) :
    FUNCT_1.apply (FINSEQ_1.cut f n) k = FUNCT_1.apply f k := by
  by_cases h1k : FUNCT_3.one ≤ᵉ k
  · exact FUNCT_1.th49 hf.1.2 ((FINSEQ_1.th1 hk).mpr ⟨h1k, hkn⟩)
  · have hk0 : k = ∅ := by
      by_cases h0 : k = ∅
      · exact h0
      · exact (h1k (nat_one_le_of_ne_zero hk h0)).elim
    subst hk0
    have hnot1 : (∅ : TarskiSet.{u}) ∉ RELAT_1.dom (FINSEQ_1.cut f n) := fun h => th24 (FINSEQ_1.cut_isFinSequence hf hn) h rfl
    have hnot2 : (∅ : TarskiSet.{u}) ∉ RELAT_1.dom f := fun h => th24 hf h rfl
    rw [(FUNCT_1.def2 (f := FINSEQ_1.cut f n) (x := ∅)).2 hnot1, (FUNCT_1.def2 (f := f) (x := ∅)).2 hnot2]

/-- FINSEQ_3:113 (Th113) — p ⊆ q → q | len p = p. -/
theorem th113 {p q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hsub : p ⊆ q) : FINSEQ_1.cut q (FINSEQ_1.len p) = p := by
  have hdom_sub : RELAT_1.dom p ⊆ RELAT_1.dom q := RELAT_1.th11 hsub |>.1
  have hlen_le : FINSEQ_1.len p ≤ᵉ FINSEQ_1.len q := (th30 hp hq).mpr hdom_sub
  have hcut := FINSEQ_1.cut_isFinSequence hq (FINSEQ_1.len_isNatural hp)
  have hcut_len : FINSEQ_1.len (FINSEQ_1.cut q (FINSEQ_1.len p)) = FINSEQ_1.len p :=
    FINSEQ_1.th59 hq (FINSEQ_1.len_isNatural hp) hlen_le
  refine finSeq_eq_of_len_apply hcut hp hcut_len fun k hk => ?_
  rw [hcut_len] at hk
  have hkN := mem_seg_isNatural hk
  rw [th112 hq hkN (FINSEQ_1.len_isNatural hp) ((FINSEQ_1.th1 hkN).mp hk).2]
  have hkp : k ∈ RELAT_1.dom p := (FINSEQ_1.def3 hp) ▸ hk
  have hpair : TARSKI.pair k (FUNCT_1.apply p k) ∈ q := hsub _ ((FUNCT_1.th1 hp.1.2).mpr ⟨hkp, rfl⟩)
  exact ((FUNCT_1.th1 hq.1.2).mp hpair).2.symm

/-- FINSEQ_3:114 (Th114) — Sgm (F " A) ^ Sgm (F " (rng F \ A)) is a permutation of dom F. -/
theorem th114 {A F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequence F) :
    FUNCT_2.isPermutation (FINSEQ_1.concat (FINSEQ_1.Sgm (RELAT_1.invimage F A))
      (FINSEQ_1.Sgm (RELAT_1.invimage F (RELAT_1.rng F \ A)))) (RELAT_1.dom F) := by
  have hlenN := FINSEQ_1.len_isNatural hF
  let X := RELAT_1.invimage F A
  let Y := RELAT_1.invimage F (RELAT_1.rng F \ A)
  have hXsub : X ⊆ FINSEQ_1.Seg (FINSEQ_1.len F) := fun x hx => (FINSEQ_1.def3 hF) ▸ ((invimage_iff hF.1).mp hx).1
  have hYsub : Y ⊆ FINSEQ_1.Seg (FINSEQ_1.len F) := fun x hx => (FINSEQ_1.def3 hF) ▸ ((invimage_iff hF.1).mp hx).1
  have hSX := FINSEQ_1.def13 ⟨FINSEQ_1.len F, hlenN, hXsub⟩
  have hSY := FINSEQ_1.def13 ⟨FINSEQ_1.len F, hlenN, hYsub⟩
  have hP_fs := FINSEQ_1.concat_isFinSequence hSX.1.1 hSY.1.1
  have hmiss : XBOOLE_0.misses X Y := eq_of_sub (fun x hx => by
    have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 X Y x).mp hx
    exact (((XBOOLE_0.def5 _ _ _).mp ((invimage_iff hF.1).mp hx2).2).2 ((invimage_iff hF.1).mp hx1).2).elim) XBOOLE_1.th2
  have hunion : X ∪ Y = RELAT_1.dom F := eq_of_mem fun x => by
    rw [XBOOLE_0.def3]; constructor
    · exact fun h => h.elim (fun h1 => ((invimage_iff hF.1).mp h1).1) (fun h2 => ((invimage_iff hF.1).mp h2).1)
    · intro hxd
      by_cases hA : FUNCT_1.apply F x ∈ A
      · exact Or.inl ((invimage_iff hF.1).mpr ⟨hxd, hA⟩)
      · exact Or.inr ((invimage_iff hF.1).mpr ⟨hxd, (XBOOLE_0.def5 _ _ _).mpr ⟨(FUNCT_1.def3 hF.1.2).mpr ⟨x, hxd, rfl⟩, hA⟩⟩)
  have hrng : RELAT_1.rng (FINSEQ_1.concat (FINSEQ_1.Sgm X) (FINSEQ_1.Sgm Y)) = RELAT_1.dom F := by
    rw [FINSEQ_1.th31 hSX.1.1 hSY.1.1, hSX.2.1, hSY.2.1, hunion]
  have h11 : FUNCT_1.isOneToOne (FINSEQ_1.concat (FINSEQ_1.Sgm X) (FINSEQ_1.Sgm Y)) :=
    (th91 hSX.1.1 hSY.1.1).mp ⟨by rw [hSX.2.1, hSY.2.1]; exact hmiss, sgm_oneToOne hlenN hXsub, sgm_oneToOne hlenN hYsub⟩
  have hfinX : FINSET_1.isFinite X := FINSET_1.subset_isFinite hXsub (FINSEQ_1.seg_isFinite hlenN)
  have hfinY : FINSET_1.isFinite Y := FINSET_1.subset_isFinite hYsub (FINSEQ_1.seg_isFinite hlenN)
  have hdom : RELAT_1.dom (FINSEQ_1.concat (FINSEQ_1.Sgm X) (FINSEQ_1.Sgm Y)) = RELAT_1.dom F := by
    rw [(FINSEQ_1.def7 hSX.1.1 hSY.1.1).1, th39 hlenN hXsub, th39 hlenN hYsub,
        ← CARD_2.th40 hfinX hfinY hmiss, hunion, ← FINSEQ_1.def3 hF, FINSEQ_1.th57 hlenN]
  have hrel : RELSET_1.isRelationOf (FINSEQ_1.concat (FINSEQ_1.Sgm X) (FINSEQ_1.Sgm Y)) (RELAT_1.dom F) (RELAT_1.dom F) := fun z hz => by
    obtain ⟨a, b, rfl⟩ := hP_fs.1.1 z hz
    exact ZFMISC_1.th87.mpr ⟨hdom ▸ (RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩, hrng ▸ (RELAT_1.rng_iff _ b).mpr ⟨a, hz⟩⟩
  have hfunOf : FUNCT_2.isFunctionOf (FINSEQ_1.concat (FINSEQ_1.Sgm X) (FINSEQ_1.Sgm Y)) (RELAT_1.dom F) (RELAT_1.dom F) :=
    ⟨⟨hP_fs.1, hrel⟩, fun _ => hdom, fun h0 => RELAT_1.th41 hP_fs.1.1 (Or.inl (hdom.trans h0))⟩
  exact ⟨hfunOf, h11, hrng⟩

/-- FINSEQ_3:115 (Th115) — For A ⊆ rng F, ∃ p permutation of dom F with (F - (rng F \ A)) ^ (F - A) = F * p. -/
theorem th115 {F A : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequence F) :
    ∃ p, FUNCT_2.isPermutation p (RELAT_1.dom F) ∧
      FINSEQ_1.concat (subseqDiff F (RELAT_1.rng F \ A)) (subseqDiff F A) = RELAT_1.comp p F := by
  let X := RELAT_1.invimage F A
  let Y := RELAT_1.invimage F (RELAT_1.rng F \ A)
  let p := FINSEQ_1.concat (FINSEQ_1.Sgm X) (FINSEQ_1.Sgm Y)
  refine ⟨p, th114 hF, ?_⟩
  have hlenN := FINSEQ_1.len_isNatural hF
  have hXsub : X ⊆ FINSEQ_1.Seg (FINSEQ_1.len F) := fun x hx => (FINSEQ_1.def3 hF) ▸ ((invimage_iff hF.1).mp hx).1
  have hYsub : Y ⊆ FINSEQ_1.Seg (FINSEQ_1.len F) := fun x hx => (FINSEQ_1.def3 hF) ▸ ((invimage_iff hF.1).mp hx).1
  have hSX := FINSEQ_1.def13 ⟨FINSEQ_1.len F, hlenN, hXsub⟩
  have hSY := FINSEQ_1.def13 ⟨FINSEQ_1.len F, hlenN, hYsub⟩
  have hX_eq : RELAT_1.dom F \ RELAT_1.invimage F (RELAT_1.rng F \ A) = X := eq_of_mem fun x => by
    rw [XBOOLE_0.def5, invimage_iff hF.1, invimage_iff hF.1, XBOOLE_0.def5]
    constructor
    · rintro ⟨hxd, hnot⟩
      exact ⟨hxd, Classical.byContradiction fun hna => hnot ⟨hxd, (FUNCT_1.def3 hF.1.2).mpr ⟨x, hxd, rfl⟩, hna⟩⟩
    · rintro ⟨hxd, hA⟩; exact ⟨hxd, fun ⟨_, _, hna⟩ => hna hA⟩
  have hY_eq : RELAT_1.dom F \ RELAT_1.invimage F A = Y := eq_of_mem fun x => by
    rw [XBOOLE_0.def5, invimage_iff hF.1, invimage_iff hF.1, XBOOLE_0.def5]
    exact ⟨fun ⟨hxd, hnot⟩ => ⟨hxd, (FUNCT_1.def3 hF.1.2).mpr ⟨x, hxd, rfl⟩, fun hA => hnot ⟨hxd, hA⟩⟩,
           fun ⟨hxd, _, hna⟩ => ⟨hxd, fun ⟨_, hA⟩ => hna hA⟩⟩
  have h1 := subseqDiff_isFinSequence (A := RELAT_1.rng F \ A) hF
  have h2 := subseqDiff_isFinSequence (A := A) hF
  have hp_fs := FINSEQ_1.concat_isFinSequence hSX.1.1 hSY.1.1
  have hR_fs : FINSEQ_1.isFinSequence (RELAT_1.comp p F) :=
    FINSEQ_1.th16 hp_fs hF.1 (fun x hx => (th114 hF).2.2 ▸ hx)
  have hdomR : RELAT_1.dom (RELAT_1.comp p F) = RELAT_1.dom p := by
    apply eq_of_mem; intro x; rw [FUNCT_1.th11 hp_fs.1.2]
    exact ⟨And.left, fun hx => ⟨hx, (th114 hF).2.2 ▸ (FUNCT_1.def3 hp_fs.1.2).mpr ⟨x, hx, rfl⟩⟩⟩
  have hlen1 : FINSEQ_1.len (subseqDiff F (RELAT_1.rng F \ A)) = FINSEQ_1.len (FINSEQ_1.Sgm X) := by
    rw [(th29 h1 hSX.1.1).mpr (by rw [subseqDiff_dom_eq hF, hX_eq])]
  have hlen2 : FINSEQ_1.len (subseqDiff F A) = FINSEQ_1.len (FINSEQ_1.Sgm Y) := by
    rw [(th29 h2 hSY.1.1).mpr (by rw [subseqDiff_dom_eq hF, hY_eq])]
  have hlenR : FINSEQ_1.len (RELAT_1.comp p F) = FINSEQ_1.len (subseqDiff F (RELAT_1.rng F \ A)) +ᶜ FINSEQ_1.len (subseqDiff F A) := by
    rw [(th29 hR_fs hp_fs).mpr hdomR, FINSEQ_1.th22 hSX.1.1 hSY.1.1, hlen1, hlen2]
  symm; refine th38 h1 h2 hR_fs hlenR ?_ ?_
  · intro k _ hk
    have hkSX : k ∈ RELAT_1.dom (FINSEQ_1.Sgm X) := hX_eq ▸ subseqDiff_dom_eq hF ▸ hk
    have hkp : k ∈ RELAT_1.dom p := th22 hSX.1.1 hSY.1.1 hkSX
    have hLval : FUNCT_1.apply (RELAT_1.comp p F) k = FUNCT_1.apply F (FUNCT_1.apply p k) :=
      FUNCT_1.th12 hp_fs.1.2 hF.1.2 (hdomR.symm ▸ hkp)
    have hRval : FUNCT_1.apply (subseqDiff F (RELAT_1.rng F \ A)) k = FUNCT_1.apply F (FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom F \ RELAT_1.invimage F (RELAT_1.rng F \ A))) k) :=
      FUNCT_1.th12 (FINSEQ_1.def13 ⟨FINSEQ_1.len F, hlenN, subseqDiff_diff_sub hF⟩).1.1.1.2 hF.1.2 hk
    rw [hLval, hRval, hX_eq, (FINSEQ_1.def7 hSX.1.1 hSY.1.1).2.1 k hkSX]
  · intro k hkN hk
    have hkSY : k ∈ RELAT_1.dom (FINSEQ_1.Sgm Y) := hY_eq ▸ subseqDiff_dom_eq hF ▸ hk
    have hkp : FINSEQ_1.len (FINSEQ_1.Sgm X) +ᶜ k ∈ RELAT_1.dom p := by
      rw [(FINSEQ_1.def7 hSX.1.1 hSY.1.1).1, XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hSX.1.1)) (nat_isComplex hkN),
          XCMPLX_0.add_comm (nat_isComplex (FINSEQ_1.len_isNatural hSX.1.1)) (nat_isComplex (FINSEQ_1.len_isNatural hSY.1.1))]
      exact FINSEQ_1.th60 hkN (FINSEQ_1.len_isNatural hSY.1.1) (FINSEQ_1.len_isNatural hSX.1.1) ((FINSEQ_1.def3 hSY.1.1) ▸ hkSY)
    rw [hlen1]
    have hLval : FUNCT_1.apply (RELAT_1.comp p F) (FINSEQ_1.len (FINSEQ_1.Sgm X) +ᶜ k) = FUNCT_1.apply F (FUNCT_1.apply p (FINSEQ_1.len (FINSEQ_1.Sgm X) +ᶜ k)) :=
      FUNCT_1.th12 hp_fs.1.2 hF.1.2 (hdomR.symm ▸ hkp)
    have hRval : FUNCT_1.apply (subseqDiff F A) k = FUNCT_1.apply F (FUNCT_1.apply (FINSEQ_1.Sgm (RELAT_1.dom F \ RELAT_1.invimage F A)) k) :=
      FUNCT_1.th12 (FINSEQ_1.def13 ⟨FINSEQ_1.len F, hlenN, subseqDiff_diff_sub hF⟩).1.1.1.2 hF.1.2 hk
    rw [hLval, hRval, hY_eq, (FINSEQ_1.def7 hSX.1.1 hSY.1.1).2.2 k hkSY]

/-- FINSEQ_3:116 (Th116) — f is FinSequence → Seq f = f. -/
theorem th116 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSEQ_1.Seq f = f := by
  rw [FINSEQ_1.Seq, ← FINSEQ_1.def3 hf, th48 (FINSEQ_1.len_isNatural hf), FINSEQ_2.idseq]
  have hfun : FUNCT_1.isFunction (RELAT_1.comp (RELAT_1.id (FINSEQ_1.Seg (FINSEQ_1.len f))) f) :=
    FUNCT_1.comp_isFunction (FUNCT_1.id_isFunction _) hf.1
  have hdom : RELAT_1.dom (RELAT_1.comp (RELAT_1.id (FINSEQ_1.Seg (FINSEQ_1.len f))) f) = RELAT_1.dom f := by
    apply eq_of_mem; intro x; rw [FUNCT_1.th11 (FUNCT_1.id_isFunction _).2, RELAT_1.th45.1]
    exact ⟨fun ⟨h1, _⟩ => (FINSEQ_1.def3 hf) ▸ h1, fun hx => by
      have hxs : x ∈ FINSEQ_1.Seg (FINSEQ_1.len f) := (FINSEQ_1.def3 hf).symm ▸ hx
      exact ⟨hxs, by rw [FUNCT_1.th18 hxs]; exact hx⟩⟩
  refine FUNCT_1.th2 hfun hf.1 hdom fun x hx => ?_
  have hxs : x ∈ FINSEQ_1.Seg (FINSEQ_1.len f) := (FINSEQ_1.def3 hf).symm ▸ (hdom ▸ hx)
  rw [FUNCT_1.th12 (FUNCT_1.id_isFunction _).2 hf.1.2 hx, FUNCT_1.th18 hxs]

/-- FINSEQ_3:117 (Th117) — FinSequence of INT is FinSequence of REAL. -/
theorem th117 {t : TarskiSet.{u}} (ht : FINSEQ_1.isFinSequenceOf NUMBERS.INT t) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL t :=
  ⟨ht.1, fun y hy => INT_1.lm3 (ht.2 y hy)⟩

/-- FINSEQ_3:118 (Th118) — len p < len q ↔ dom p ⊂ dom q. -/
theorem th118 {p q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) :
    FINSEQ_1.len p <ᵉ FINSEQ_1.len q ↔ XBOOLE_0.ssubset (RELAT_1.dom p) (RELAT_1.dom q) := by
  unfold XBOOLE_0.ssubset
  exact ⟨fun ⟨hle, hne⟩ => ⟨(th30 hp hq).mp hle, fun h => hne ((th29 hp hq).mpr h)⟩,
         fun ⟨hsub, hne⟩ => ⟨(th30 hp hq).mpr hsub, fun h => hne ((th29 hp hq).mp h)⟩⟩

/-- FINSEQ_3:119 (Th119) — i ≠ 0 ∧ A = ∅ ↔ i-tuples_on A = ∅. -/
theorem th119 {A i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    (i ≠ ∅ ∧ A = ∅) ↔ FINSEQ_2.tuplesOn i A = ∅ := by
  constructor
  · rintro ⟨hi0, rfl⟩
    exact eq_of_sub (fun x hx => by
      have ht := (FINSEQ_2.mem_tuplesOn_iff i ∅ x).mp hx
      have h1d : FUNCT_3.one ∈ RELAT_1.dom x :=
        (th25 ht.1.1 one_isNatural).mpr ⟨nat_le_refl one_isNatural, ht.2 ▸ nat_one_le_of_ne_zero hi hi0⟩
      exact ((XBOOLE_0.empty_iff _).mp (ht.1.2 _ ((FUNCT_1.def3 ht.1.1.1.2).mpr ⟨FUNCT_3.one, h1d, rfl⟩))).elim) XBOOLE_1.th2
  · intro h0
    by_cases hi0 : i = ∅
    · exfalso; subst hi0
      have hm : (∅ : TarskiSet.{u}) ∈ FINSEQ_2.tuplesOn ∅ A :=
        (FINSEQ_2.mem_tuplesOn_iff ∅ A ∅).mpr ⟨⟨FINSEQ_1.empty_isFinSequence, by rw [RELAT_1.th38.2]; exact XBOOLE_1.th2⟩, FINSEQ_1.len_empty⟩
      rw [h0] at hm; exact (XBOOLE_0.empty_iff ∅).mp hm
    · refine ⟨hi0, ?_⟩
      by_cases hA : A = ∅
      · exact hA
      · exfalso; obtain ⟨a, ha⟩ := nonempty_ex hA
        have hm : FINSEQ_2.constSeq i a ∈ FINSEQ_2.tuplesOn i A :=
          (FINSEQ_2.mem_tuplesOn_iff i A _).mpr ⟨⟨FINSEQ_2.constSeq_isFinSequence hi a, fun y hy =>
            (TARSKI.def1 a y).mp ((FUNCOP_1.th13 (FINSEQ_1.Seg i) a).2 y hy) ▸ ha⟩, FINSEQ_2.constSeq_len hi a⟩
        rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm

/-- FINSEQ_3:120 (Th120) — dom (f * p) = dom p ∧ len (f * p) = len p ∧ ∀ n ∈ dom p, (f * p).n = f.(p.n). -/
theorem th120 {D1 D2 p f : TarskiSet.{u}} (hD2 : D2 ≠ ∅)
    (hp : FINSEQ_1.isFinSequenceOf D1 p) (hf : FUNCT_2.isFunctionOf f D1 D2) :
    RELAT_1.dom (RELAT_1.comp p f) = RELAT_1.dom p ∧
    FINSEQ_1.len (RELAT_1.comp p f) = FINSEQ_1.len p ∧
    ∀ n, n ∈ RELAT_1.dom p → FUNCT_1.apply (RELAT_1.comp p f) n = FUNCT_1.apply f (FUNCT_1.apply p n) := by
  have hfp := FINSEQ_2.th32 hp hf (Or.inl hD2)
  have hlen : FINSEQ_1.len (RELAT_1.comp p f) = FINSEQ_1.len p := FINSEQ_2.th33 hp hf (Or.inl hD2) rfl
  have hdom : RELAT_1.dom (RELAT_1.comp p f) = RELAT_1.dom p := (th29 hfp.1 hp.1).mp hlen
  exact ⟨hdom, hlen, fun n hn => FUNCT_1.th12 hp.1.1.2 hf.1.1.2 (hdom.symm ▸ hn)⟩

/-! ## `ExtendRel` and `isRepresentativesFS` (`Def3`, `Def4`, `Th121`–`Th122`) -/

/-- FINSEQ_3:def 3 — `ExtendRel(R)`: pointwise lift of a relation `R` on `D` to `D*`. -/
noncomputable def ExtendRel (D R : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.product (FINSEQ_1.finSeqs D) (FINSEQ_1.finSeqs D)) (fun z =>
    ∃ x y, z = TARSKI.pair x y ∧ FINSEQ_1.len x = FINSEQ_1.len y ∧
      ∀ n, n ∈ RELAT_1.dom x → TARSKI.pair (FUNCT_1.apply x n) (FUNCT_1.apply y n) ∈ R))

private theorem mem_ExtendRel {D R z : TarskiSet.{u}} :
    z ∈ ExtendRel D R ↔
      z ∈ ZFMISC_1.product (FINSEQ_1.finSeqs D) (FINSEQ_1.finSeqs D) ∧
      ∃ x y, z = TARSKI.pair x y ∧ FINSEQ_1.len x = FINSEQ_1.len y ∧
        ∀ n, n ∈ RELAT_1.dom x → TARSKI.pair (FUNCT_1.apply x n) (FUNCT_1.apply y n) ∈ R :=
  Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.product (FINSEQ_1.finSeqs D) (FINSEQ_1.finSeqs D)) (fun z =>
    ∃ x y, z = TARSKI.pair x y ∧ FINSEQ_1.len x = FINSEQ_1.len y ∧
      ∀ n, n ∈ RELAT_1.dom x → TARSKI.pair (FUNCT_1.apply x n) (FUNCT_1.apply y n) ∈ R)) z

theorem def3 {D R x y : TarskiSet.{u}} (hx : FINSEQ_1.isFinSequenceOf D x) (hy : FINSEQ_1.isFinSequenceOf D y) :
    TARSKI.pair x y ∈ ExtendRel D R ↔
      FINSEQ_1.len x = FINSEQ_1.len y ∧ ∀ n, n ∈ RELAT_1.dom x → TARSKI.pair (FUNCT_1.apply x n) (FUNCT_1.apply y n) ∈ R := by
  rw [mem_ExtendRel]
  constructor
  · rintro ⟨_, x', y', heq, hlen, hall⟩
    have ⟨rfl, rfl⟩ := XTUPLE_0.th1 heq
    exact ⟨hlen, hall⟩
  · rintro ⟨hlen, hall⟩
    exact ⟨ZFMISC_1.th87.mpr ⟨(FINSEQ_1.def11 D x).mpr hx, (FINSEQ_1.def11 D y).mpr hy⟩, x, y, rfl, hlen, hall⟩

/-- FINSEQ_3:121 (Th121) — ExtendRel (id D) = id (D*). -/
theorem th121 (D : TarskiSet.{u}) : ExtendRel D (RELAT_1.id D) = RELAT_1.id (FINSEQ_1.finSeqs D) := by
  apply eq_of_mem; intro z
  constructor
  · intro hz
    obtain ⟨hprod, x, y, rfl, hlen, hall⟩ := mem_ExtendRel.mp hz
    have ⟨hxD, hyD⟩ := ZFMISC_1.th87.mp hprod
    have hx := (FINSEQ_1.def11 D x).mp hxD
    have hy := (FINSEQ_1.def11 D y).mp hyD
    have hxy : x = y := finSeq_eq_of_len_apply hx.1 hy.1 hlen fun k hk =>
      ((RELAT_1.def10 D _ _).mp (hall k ((FINSEQ_1.def3 hx.1) ▸ hk))).2
    exact (RELAT_1.def10 (FINSEQ_1.finSeqs D) x y).mpr ⟨hxD, hxy⟩
  · intro hz
    obtain ⟨x, y, rfl⟩ := (FUNCT_1.id_isFunction (FINSEQ_1.finSeqs D)).1 z hz
    have ⟨hxD, rfl⟩ := (RELAT_1.def10 (FINSEQ_1.finSeqs D) x y).mp hz
    have hx := (FINSEQ_1.def11 D x).mp hxD
    exact (def3 hx hx).mpr ⟨rfl, fun n hn => (RELAT_1.def10 D _ _).mpr ⟨hx.2 _ ((FUNCT_1.def3 hx.1.1.2).mpr ⟨n, hn, rfl⟩), rfl⟩⟩

/-- FINSEQ_3:def 4 — `x is_representatives_FS y` wrt equivalence relation `R`. -/
def isRepresentativesFS (R y x : TarskiSet.{u}) : Prop :=
  FINSEQ_1.len x = FINSEQ_1.len y ∧ ∀ n, n ∈ RELAT_1.dom x → EQREL_1.Class R (FUNCT_1.apply x n) = FUNCT_1.apply y n

/-- FINSEQ_3:122 (Th122) — Existence of a representatives finite sequence for y : FinSequence of Class(R). -/
theorem th122 {D R y : TarskiSet.{u}} (_hD : D ≠ ∅) (hR : EQREL_1.isEquivalenceRelation D R)
    (hy : FINSEQ_1.isFinSequenceOf (EQREL_1.Classes D R) y) :
    ∃ x, FINSEQ_1.isFinSequenceOf D x ∧ isRepresentativesFS R y x := by
  have hlenN := FINSEQ_1.len_isNatural hy.1
  have hP : ∀ k, k ∈ FINSEQ_1.Seg (FINSEQ_1.len y) → ∃ a, a ∈ D ∧ EQREL_1.Class R a = FUNCT_1.apply y k := by
    intro k hk
    have hmem : FUNCT_1.apply y k ∈ EQREL_1.Classes D R := hy.2 _ ((FUNCT_1.def3 hy.1.1.2).mpr ⟨k, (FINSEQ_1.def3 hy.1) ▸ hk, rfl⟩)
    obtain ⟨a, haD, heq⟩ := (EQREL_1.def3 hR).mp hmem
    exact ⟨a, haD, heq.symm⟩
  obtain ⟨x, hx, hdomx, hall⟩ := FINSEQ_1.sch_SeqDEx hlenN (fun k a => EQREL_1.Class R a = FUNCT_1.apply y k) hP
  have hlenx : FINSEQ_1.len x = FINSEQ_1.len y := FINSEQ_1.th6 (FINSEQ_1.len_isNatural hx.1) hlenN ((FINSEQ_1.def3 hx.1).trans hdomx)
  exact ⟨x, hx, hlenx, fun n hn => hall n (hdomx ▸ hn)⟩

/-! ## Products, `doms`/`rngs`, `Union`/`meet`, `Frege`, `Funcs` on small tuples (`Th123`–`Th152`) -/

/-- FINSEQ_3:123 (Th123) — x ∈ product <*X*> ↔ ∃ y ∈ X, x = <*y*>. -/
theorem th123 (X x : TarskiSet.{u}) :
    x ∈ CARD_3.product (FINSEQ_1.singletonSeq X) ↔ ∃ y, y ∈ X ∧ x = FINSEQ_1.singletonSeq y := by
  have hsX := FINSEQ_1.singletonSeq_isFinSequence X
  rw [CARD_3.def5 hsX.1 x]
  have hdomX : RELAT_1.dom (FINSEQ_1.singletonSeq X) = TARSKI.singleton FUNCT_3.one := by
    rw [((FINSEQ_1.th38 hsX).mp rfl).1, FINSEQ_1.th2.1]
  constructor
  · rintro ⟨g, hg, hgx, hdomg, hall⟩
    have hg_fs : FINSEQ_1.isFinSequence g := ⟨hg, FUNCT_3.one, one_isNatural, by rw [hdomg, ((FINSEQ_1.th38 hsX).mp rfl).1]⟩
    have hglen : FINSEQ_1.len g = FUNCT_3.one := FINSEQ_1.th6 (FINSEQ_1.len_isNatural hg_fs) one_isNatural ((FINSEQ_1.def3 hg_fs).trans (hdomg.trans ((FINSEQ_1.th38 hsX).mp rfl).1))
    have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq X) := hdomX ▸ (TARSKI.def1 _ _).mpr rfl
    have hyX : FUNCT_1.apply g FUNCT_3.one ∈ X := by
      have h := hall FUNCT_3.one h1d
      rwa [((FINSEQ_1.th40 hsX).mp rfl).2] at h
    exact ⟨FUNCT_1.apply g FUNCT_3.one, hyX, hgx.trans ((FINSEQ_1.th40 hg_fs).mpr ⟨hglen, rfl⟩)⟩
  · rintro ⟨y, hyX, rfl⟩
    have hsy := FINSEQ_1.singletonSeq_isFinSequence y
    refine ⟨FINSEQ_1.singletonSeq y, hsy.1, rfl, by rw [((FINSEQ_1.th38 hsy).mp rfl).1, ((FINSEQ_1.th38 hsX).mp rfl).1], fun k hk => ?_⟩
    rw [hdomX] at hk; rw [(TARSKI.def1 _ k).mp hk, ((FINSEQ_1.th40 hsy).mp rfl).2, ((FINSEQ_1.th40 hsX).mp rfl).2]; exact hyX

/-- FINSEQ_3:124 (Th124) — z ∈ product <*X, Y*> ↔ ∃ x ∈ X, ∃ y ∈ Y, z = <*x, y*>. -/
theorem th124 (X Y z : TarskiSet.{u}) :
    z ∈ CARD_3.product (FINSEQ_1.pairSeq X Y) ↔ ∃ x y, x ∈ X ∧ y ∈ Y ∧ z = FINSEQ_1.pairSeq x y := by
  have hpXY := FINSEQ_1.pairSeq_isFinSequence X Y
  have h44 := (FINSEQ_1.th44 hpXY).mp rfl
  rw [CARD_3.def5 hpXY.1 z]
  have hdomXY : RELAT_1.dom (FINSEQ_1.pairSeq X Y) = TARSKI.upair FUNCT_3.one CARD_1.num2 := by
    rw [← FINSEQ_1.def3 hpXY, h44.1, FINSEQ_1.th2.2]
  constructor
  · rintro ⟨g, hg, hgx, hdomg, hall⟩
    have hg_fs : FINSEQ_1.isFinSequence g := ⟨hg, CARD_1.num2, num2_isNatural, by rw [hdomg, ← FINSEQ_1.def3 hpXY, h44.1]⟩
    have hglen : FINSEQ_1.len g = CARD_1.num2 := FINSEQ_1.th6 (FINSEQ_1.len_isNatural hg_fs) num2_isNatural ((FINSEQ_1.def3 hg_fs).trans (hdomg.trans (by rw [← FINSEQ_1.def3 hpXY, h44.1])))
    have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.pairSeq X Y) := hdomXY ▸ (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
    have h2d : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.pairSeq X Y) := hdomXY ▸ (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
    have hxX : FUNCT_1.apply g FUNCT_3.one ∈ X := by have h := hall _ h1d; rwa [h44.2.1] at h
    have hyY : FUNCT_1.apply g CARD_1.num2 ∈ Y := by have h := hall _ h2d; rwa [h44.2.2] at h
    exact ⟨_, _, hxX, hyY, hgx.trans ((FINSEQ_1.th44 hg_fs).mpr ⟨hglen, rfl, rfl⟩)⟩
  · rintro ⟨x, y, hxX, hyY, rfl⟩
    have hpxy := FINSEQ_1.pairSeq_isFinSequence x y
    have h44' := (FINSEQ_1.th44 hpxy).mp rfl
    refine ⟨FINSEQ_1.pairSeq x y, hpxy.1, rfl, (th29 hpxy hpXY).mp (h44'.1.trans h44.1.symm), fun k hk => ?_⟩
    rw [hdomXY] at hk
    rcases (TARSKI.def2 _ _ k).mp hk with rfl | rfl
    · rw [h44'.2.1, h44.2.1]; exact hxX
    · rw [h44'.2.2, h44.2.2]; exact hyY

/-- FINSEQ_3:125 (Th125) — a ∈ product <*X, Y, Z*> ↔ ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z, a = <*x, y, z*>. -/
theorem th125 (X Y Z a : TarskiSet.{u}) :
    a ∈ CARD_3.product (FINSEQ_1.tripleSeq X Y Z) ↔ ∃ x y z, x ∈ X ∧ y ∈ Y ∧ z ∈ Z ∧ a = FINSEQ_1.tripleSeq x y z := by
  have htXYZ := FINSEQ_1.tripleSeq_isFinSequence X Y Z
  have h45 := (FINSEQ_1.th45 htXYZ).mp rfl
  rw [CARD_3.def5 htXYZ.1 a]
  have hdomXYZ : RELAT_1.dom (FINSEQ_1.tripleSeq X Y Z) = ENUMSET1.enumset3 FUNCT_3.one CARD_1.num2 CARD_1.num3 := by
    rw [← FINSEQ_1.def3 htXYZ, h45.1, th1, one_eq_num1]
  constructor
  · rintro ⟨g, hg, hgx, hdomg, hall⟩
    have hg_fs : FINSEQ_1.isFinSequence g := ⟨hg, CARD_1.num3, num3_isNatural, by rw [hdomg, ← FINSEQ_1.def3 htXYZ, h45.1]⟩
    have hglen : FINSEQ_1.len g = CARD_1.num3 := FINSEQ_1.th6 (FINSEQ_1.len_isNatural hg_fs) num3_isNatural ((FINSEQ_1.def3 hg_fs).trans (hdomg.trans (by rw [← FINSEQ_1.def3 htXYZ, h45.1])))
    have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.tripleSeq X Y Z) := hdomXYZ ▸ (ENUMSET1.def1 _ _ _ _).mpr (Or.inl rfl)
    have h2d : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq X Y Z) := hdomXYZ ▸ (ENUMSET1.def1 _ _ _ _).mpr (Or.inr (Or.inl rfl))
    have h3d : CARD_1.num3 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq X Y Z) := hdomXYZ ▸ (ENUMSET1.def1 _ _ _ _).mpr (Or.inr (Or.inr rfl))
    have hxX : FUNCT_1.apply g FUNCT_3.one ∈ X := by have h := hall _ h1d; rwa [h45.2.1] at h
    have hyY : FUNCT_1.apply g CARD_1.num2 ∈ Y := by have h := hall _ h2d; rwa [h45.2.2.1] at h
    have hzZ : FUNCT_1.apply g CARD_1.num3 ∈ Z := by have h := hall _ h3d; rwa [h45.2.2.2] at h
    exact ⟨_, _, _, hxX, hyY, hzZ, hgx.trans ((FINSEQ_1.th45 hg_fs).mpr ⟨hglen, rfl, rfl, rfl⟩)⟩
  · rintro ⟨x, y, z, hxX, hyY, hzZ, rfl⟩
    have htxyz := FINSEQ_1.tripleSeq_isFinSequence x y z
    have h45' := (FINSEQ_1.th45 htxyz).mp rfl
    refine ⟨FINSEQ_1.tripleSeq x y z, htxyz.1, rfl, (th29 htxyz htXYZ).mp (h45'.1.trans h45.1.symm), fun k hk => ?_⟩
    rw [hdomXYZ] at hk
    rcases (ENUMSET1.def1 _ _ _ k).mp hk with rfl | rfl | rfl
    · rw [h45'.2.1, h45.2.1]; exact hxX
    · rw [h45'.2.2.1, h45.2.2.1]; exact hyY
    · rw [h45'.2.2.2, h45.2.2.2]; exact hzZ

/-- FINSEQ_3:126 (Th126) — product <*D*> = 1-tuples_on D. -/
theorem th126 (D : TarskiSet.{u}) :
    CARD_3.product (FINSEQ_1.singletonSeq D) = FINSEQ_2.tuplesOn FUNCT_3.one D := by
  apply eq_of_mem; intro x
  rw [th123, FINSEQ_2.mem_tuplesOn_iff]
  constructor
  · rintro ⟨y, hyD, rfl⟩
    refine ⟨⟨FINSEQ_1.singletonSeq_isFinSequence y, ?_⟩, ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence y)).mp rfl).1⟩
    rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence y)).mp rfl).2]
    intro z hz; rw [(TARSKI.def1 y z).mp hz]; exact hyD
  · rintro ⟨⟨hx, hxrng⟩, hxlen⟩
    have h1d : FUNCT_3.one ∈ RELAT_1.dom x := by
      rw [← FINSEQ_1.def3 hx, hxlen, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
    have hyD : FUNCT_1.apply x FUNCT_3.one ∈ D := hxrng _ ((FUNCT_1.def3 hx.1.2).mpr ⟨FUNCT_3.one, h1d, rfl⟩)
    exact ⟨FUNCT_1.apply x FUNCT_3.one, hyD, (FINSEQ_1.th40 hx).mpr ⟨hxlen, rfl⟩⟩

/-- FINSEQ_3:127 (Th127) — a ∈ product <*D1, D2*> ↔ ∃ d1 ∈ D1, ∃ d2 ∈ D2, a = <*d1, d2*>. -/
theorem th127 (D1 D2 a : TarskiSet.{u}) :
    a ∈ CARD_3.product (FINSEQ_1.pairSeq D1 D2) ↔
      ∃ d1 d2, d1 ∈ D1 ∧ d2 ∈ D2 ∧ a = FINSEQ_1.pairSeq d1 d2 :=
  th124 D1 D2 a

/-- FINSEQ_3:128 (Th128) — product <*D, D*> = 2-tuples_on D. -/
theorem th128 (D : TarskiSet.{u}) :
    CARD_3.product (FINSEQ_1.pairSeq D D) = FINSEQ_2.tuplesOn CARD_1.num2 D := by
  apply eq_of_mem; intro z
  rw [th124, FINSEQ_2.mem_tuplesOn_iff]
  constructor
  · rintro ⟨x, y, hxD, hyD, rfl⟩
    have hp := FINSEQ_1.pairSeq_isFinSequence x y
    refine ⟨⟨hp, ?_⟩, ((FINSEQ_1.th44 hp).mp rfl).1⟩
    rw [FINSEQ_2.th127]; intro w hw
    rcases (TARSKI.def2 x y w).mp hw with rfl | rfl <;> assumption
  · rintro ⟨⟨hz, hzrng⟩, hzlen⟩
    have hdom : RELAT_1.dom z = TARSKI.upair FUNCT_3.one CARD_1.num2 := by
      rw [← FINSEQ_1.def3 hz, hzlen, FINSEQ_1.th2.2]
    have h1d : FUNCT_3.one ∈ RELAT_1.dom z := hdom ▸ (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
    have h2d : CARD_1.num2 ∈ RELAT_1.dom z := hdom ▸ (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
    exact ⟨FUNCT_1.apply z FUNCT_3.one, FUNCT_1.apply z CARD_1.num2,
      hzrng _ ((FUNCT_1.def3 hz.1.2).mpr ⟨_, h1d, rfl⟩),
      hzrng _ ((FUNCT_1.def3 hz.1.2).mpr ⟨_, h2d, rfl⟩),
      (FINSEQ_1.th44 hz).mpr ⟨hzlen, rfl, rfl⟩⟩

/-- FINSEQ_3:129 (Th129) — a ∈ product <*D1, D2, D3*> ↔ ∃ d1 ∈ D1, ∃ d2 ∈ D2, ∃ d3 ∈ D3, a = <*d1, d2, d3*>. -/
theorem th129 (D1 D2 D3 a : TarskiSet.{u}) :
    a ∈ CARD_3.product (FINSEQ_1.tripleSeq D1 D2 D3) ↔
      ∃ d1 d2 d3, d1 ∈ D1 ∧ d2 ∈ D2 ∧ d3 ∈ D3 ∧ a = FINSEQ_1.tripleSeq d1 d2 d3 :=
  th125 D1 D2 D3 a

/-- FINSEQ_3:130 (Th130) — product <*D, D, D*> = 3-tuples_on D. -/
theorem th130 (D : TarskiSet.{u}) :
    CARD_3.product (FINSEQ_1.tripleSeq D D D) = FINSEQ_2.tuplesOn CARD_1.num3 D := by
  apply eq_of_mem; intro a
  rw [th125, FINSEQ_2.mem_tuplesOn_iff]
  constructor
  · rintro ⟨x, y, z, hxD, hyD, hzD, rfl⟩
    have ht := FINSEQ_1.tripleSeq_isFinSequence x y z
    refine ⟨⟨ht, ?_⟩, ((FINSEQ_1.th45 ht).mp rfl).1⟩
    rw [FINSEQ_2.th128]; intro w hw
    rcases (ENUMSET1.def1 x y z w).mp hw with rfl | rfl | rfl <;> assumption
  · rintro ⟨⟨ha, harng⟩, halen⟩
    have hdom : RELAT_1.dom a = ENUMSET1.enumset3 FUNCT_3.one CARD_1.num2 CARD_1.num3 := by
      rw [← FINSEQ_1.def3 ha, halen, th1, one_eq_num1]
    have h1d : FUNCT_3.one ∈ RELAT_1.dom a := hdom ▸ (ENUMSET1.def1 _ _ _ _).mpr (Or.inl rfl)
    have h2d : CARD_1.num2 ∈ RELAT_1.dom a := hdom ▸ (ENUMSET1.def1 _ _ _ _).mpr (Or.inr (Or.inl rfl))
    have h3d : CARD_1.num3 ∈ RELAT_1.dom a := hdom ▸ (ENUMSET1.def1 _ _ _ _).mpr (Or.inr (Or.inr rfl))
    exact ⟨FUNCT_1.apply a FUNCT_3.one, FUNCT_1.apply a CARD_1.num2, FUNCT_1.apply a CARD_1.num3,
      harng _ ((FUNCT_1.def3 ha.1.2).mpr ⟨_, h1d, rfl⟩),
      harng _ ((FUNCT_1.def3 ha.1.2).mpr ⟨_, h2d, rfl⟩),
      harng _ ((FUNCT_1.def3 ha.1.2).mpr ⟨_, h3d, rfl⟩),
      (FINSEQ_1.th45 ha).mpr ⟨halen, rfl, rfl, rfl⟩⟩

/-- FINSEQ_3:131 (Th131) — product (i |-> D) = i-tuples_on D. -/
theorem th131 {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (D : TarskiSet.{u}) :
    CARD_3.product (FINSEQ_2.constSeq i D) = FINSEQ_2.tuplesOn i D := by
  have hcs := FINSEQ_2.constSeq_isFinSequence hi D
  have hdom_cs : RELAT_1.dom (FINSEQ_2.constSeq i D) = FINSEQ_1.Seg i := (FUNCOP_1.th13 (FINSEQ_1.Seg i) D).1
  apply eq_of_mem; intro x
  rw [CARD_3.def5 hcs.1 x, FINSEQ_2.mem_tuplesOn_iff i D x]
  constructor
  · rintro ⟨g, hg, hgx, hdomg, hall⟩
    have hg_fs : FINSEQ_1.isFinSequence g := ⟨hg, i, hi, hdomg.trans hdom_cs⟩
    have hglen : FINSEQ_1.len g = i := FINSEQ_1.th6 (FINSEQ_1.len_isNatural hg_fs) hi ((FINSEQ_1.def3 hg_fs).trans (hdomg.trans hdom_cs))
    rw [hgx]
    refine ⟨⟨hg_fs, fun y hy => ?_⟩, hglen⟩
    obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hg.2).mp hy
    have h := hall k (hdomg ▸ hk)
    rwa [show FUNCT_1.apply (FINSEQ_2.constSeq i D) k = D from FUNCOP_1.th7 (hdom_cs ▸ hdomg ▸ hk)] at h
  · rintro ⟨⟨hx_fs, hxrng⟩, hxlen⟩
    refine ⟨x, hx_fs.1, rfl, (FINSEQ_1.def3 hx_fs).symm.trans (hxlen ▸ hdom_cs.symm), fun k hk => ?_⟩
    rw [show FUNCT_1.apply (FINSEQ_2.constSeq i D) k = D from FUNCOP_1.th7 (hdom_cs ▸ hk)]
    exact hxrng _ ((FUNCT_1.def3 hx_fs.1.2).mpr ⟨k, (FINSEQ_1.def3 hx_fs) ▸ hxlen.symm ▸ (hdom_cs ▸ hk), rfl⟩)

/-- FINSEQ_3:132 (Th132) — doms <*f*> = <*dom f*> ∧ rngs <*f*> = <*rng f*>. -/
theorem th132 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    FUNCT_6.doms (FINSEQ_1.singletonSeq f) = FINSEQ_1.singletonSeq (RELAT_1.dom f) ∧
    FUNCT_6.rngs (FINSEQ_1.singletonSeq f) = FINSEQ_1.singletonSeq (RELAT_1.rng f) := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence f
  have hfy : FUNCOP_1.isFunctionYielding (FINSEQ_1.singletonSeq f) := fun y hy => by
    rw [((FINSEQ_1.th38 hs).mp rfl).1, FINSEQ_1.th2.1] at hy
    rw [(TARSKI.def1 _ y).mp hy, ((FINSEQ_1.th40 hs).mp rfl).2]; exact hf
  have hdom_d : RELAT_1.dom (FUNCT_6.doms (FINSEQ_1.singletonSeq f)) = FINSEQ_1.Seg FUNCT_3.one := by
    rw [FUNCT_6.th59 hs.1 hfy, ((FINSEQ_1.th38 hs).mp rfl).1]
  have hdom_r : RELAT_1.dom (FUNCT_6.rngs (FINSEQ_1.singletonSeq f)) = FINSEQ_1.Seg FUNCT_3.one := by
    rw [(FUNCT_6.def3 _).1, ← (FUNCT_6.def2 _).1, hdom_d]
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq f) := by
    rw [((FINSEQ_1.th38 hs).mp rfl).1, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
  have h22 := FUNCT_6.th22 hs.1 hf h1d ((FINSEQ_1.th40 hs).mp rfl).2.symm
  have hd_fs : FINSEQ_1.isFinSequence (FUNCT_6.doms (FINSEQ_1.singletonSeq f)) := ⟨FUNCT_6.doms_isFunction _, FUNCT_3.one, one_isNatural, hdom_d⟩
  have hr_fs : FINSEQ_1.isFinSequence (FUNCT_6.rngs (FINSEQ_1.singletonSeq f)) := ⟨FUNCT_6.rngs_isFunction _, FUNCT_3.one, one_isNatural, hdom_r⟩
  exact ⟨(FINSEQ_1.th40 hd_fs).mpr ⟨FINSEQ_1.th6 (FINSEQ_1.len_isNatural hd_fs) one_isNatural ((FINSEQ_1.def3 hd_fs).trans hdom_d), h22.2.1⟩,
         (FINSEQ_1.th40 hr_fs).mpr ⟨FINSEQ_1.th6 (FINSEQ_1.len_isNatural hr_fs) one_isNatural ((FINSEQ_1.def3 hr_fs).trans hdom_r), h22.2.2.2⟩⟩

/-- FINSEQ_3:133 (Th133) — doms <*f, g*> = <*dom f, dom g*> ∧ rngs <*f, g*> = <*rng f, rng g*>. -/
theorem th133 {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) :
    FUNCT_6.doms (FINSEQ_1.pairSeq f g) = FINSEQ_1.pairSeq (RELAT_1.dom f) (RELAT_1.dom g) ∧
    FUNCT_6.rngs (FINSEQ_1.pairSeq f g) = FINSEQ_1.pairSeq (RELAT_1.rng f) (RELAT_1.rng g) := by
  have hp := FINSEQ_1.pairSeq_isFinSequence f g
  have h44 := (FINSEQ_1.th44 hp).mp rfl
  have hfy : FUNCOP_1.isFunctionYielding (FINSEQ_1.pairSeq f g) := fun y hy => by
    rw [← FINSEQ_1.def3 hp, h44.1, FINSEQ_1.th2.2] at hy
    rcases (TARSKI.def2 _ _ y).mp hy with rfl | rfl
    · rw [h44.2.1]; exact hf
    · rw [h44.2.2]; exact hg
  have hdom_d : RELAT_1.dom (FUNCT_6.doms (FINSEQ_1.pairSeq f g)) = FINSEQ_1.Seg CARD_1.num2 := by
    rw [FUNCT_6.th59 hp.1 hfy, ← FINSEQ_1.def3 hp, h44.1]
  have hdom_r : RELAT_1.dom (FUNCT_6.rngs (FINSEQ_1.pairSeq f g)) = FINSEQ_1.Seg CARD_1.num2 := by
    rw [(FUNCT_6.def3 _).1, ← (FUNCT_6.def2 _).1, hdom_d]
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.pairSeq f g) := by
    rw [← FINSEQ_1.def3 hp, h44.1, FINSEQ_1.th2.2]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  have h2d : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.pairSeq f g) := by
    rw [← FINSEQ_1.def3 hp, h44.1, FINSEQ_1.th2.2]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  have h22_1 := FUNCT_6.th22 hp.1 hf h1d h44.2.1.symm
  have h22_2 := FUNCT_6.th22 hp.1 hg h2d h44.2.2.symm
  have hd_fs : FINSEQ_1.isFinSequence (FUNCT_6.doms (FINSEQ_1.pairSeq f g)) := ⟨FUNCT_6.doms_isFunction _, CARD_1.num2, num2_isNatural, hdom_d⟩
  have hr_fs : FINSEQ_1.isFinSequence (FUNCT_6.rngs (FINSEQ_1.pairSeq f g)) := ⟨FUNCT_6.rngs_isFunction _, CARD_1.num2, num2_isNatural, hdom_r⟩
  exact ⟨(FINSEQ_1.th44 hd_fs).mpr ⟨FINSEQ_1.th6 (FINSEQ_1.len_isNatural hd_fs) num2_isNatural ((FINSEQ_1.def3 hd_fs).trans hdom_d), h22_1.2.1, h22_2.2.1⟩,
         (FINSEQ_1.th44 hr_fs).mpr ⟨FINSEQ_1.th6 (FINSEQ_1.len_isNatural hr_fs) num2_isNatural ((FINSEQ_1.def3 hr_fs).trans hdom_r), h22_1.2.2.2, h22_2.2.2.2⟩⟩

/-- FINSEQ_3:134 (Th134) — doms <*f, g, h*> = <*dom f, dom g, dom h*> ∧ rngs <*f, g, h*> = <*rng f, rng g, rng h*>. -/
theorem th134 {f g h : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h) :
    FUNCT_6.doms (FINSEQ_1.tripleSeq f g h) = FINSEQ_1.tripleSeq (RELAT_1.dom f) (RELAT_1.dom g) (RELAT_1.dom h) ∧
    FUNCT_6.rngs (FINSEQ_1.tripleSeq f g h) = FINSEQ_1.tripleSeq (RELAT_1.rng f) (RELAT_1.rng g) (RELAT_1.rng h) := by
  have ht := FINSEQ_1.tripleSeq_isFinSequence f g h
  have h45 := (FINSEQ_1.th45 ht).mp rfl
  have hfy : FUNCOP_1.isFunctionYielding (FINSEQ_1.tripleSeq f g h) := fun y hy => by
    rw [← FINSEQ_1.def3 ht, h45.1, th1, ← one_eq_num1] at hy
    rcases (ENUMSET1.def1 _ _ _ y).mp hy with rfl | rfl | rfl
    · rw [h45.2.1]; exact hf
    · rw [h45.2.2.1]; exact hg
    · rw [h45.2.2.2]; exact hh
  have hdom_d : RELAT_1.dom (FUNCT_6.doms (FINSEQ_1.tripleSeq f g h)) = FINSEQ_1.Seg CARD_1.num3 := by
    rw [FUNCT_6.th59 ht.1 hfy, ← FINSEQ_1.def3 ht, h45.1]
  have hdom_r : RELAT_1.dom (FUNCT_6.rngs (FINSEQ_1.tripleSeq f g h)) = FINSEQ_1.Seg CARD_1.num3 := by
    rw [(FUNCT_6.def3 _).1, ← (FUNCT_6.def2 _).1, hdom_d]
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.tripleSeq f g h) := by
    rw [← FINSEQ_1.def3 ht, h45.1, th1, ← one_eq_num1]; exact (ENUMSET1.def1 _ _ _ _).mpr (Or.inl rfl)
  have h2d : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq f g h) := by
    rw [← FINSEQ_1.def3 ht, h45.1, th1, ← one_eq_num1]; exact (ENUMSET1.def1 _ _ _ _).mpr (Or.inr (Or.inl rfl))
  have h3d : CARD_1.num3 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq f g h) := by
    rw [← FINSEQ_1.def3 ht, h45.1, th1, ← one_eq_num1]; exact (ENUMSET1.def1 _ _ _ _).mpr (Or.inr (Or.inr rfl))
  have h22_1 := FUNCT_6.th22 ht.1 hf h1d h45.2.1.symm
  have h22_2 := FUNCT_6.th22 ht.1 hg h2d h45.2.2.1.symm
  have h22_3 := FUNCT_6.th22 ht.1 hh h3d h45.2.2.2.symm
  have hd_fs : FINSEQ_1.isFinSequence (FUNCT_6.doms (FINSEQ_1.tripleSeq f g h)) := ⟨FUNCT_6.doms_isFunction _, CARD_1.num3, num3_isNatural, hdom_d⟩
  have hr_fs : FINSEQ_1.isFinSequence (FUNCT_6.rngs (FINSEQ_1.tripleSeq f g h)) := ⟨FUNCT_6.rngs_isFunction _, CARD_1.num3, num3_isNatural, hdom_r⟩
  exact ⟨(FINSEQ_1.th45 hd_fs).mpr ⟨FINSEQ_1.th6 (FINSEQ_1.len_isNatural hd_fs) num3_isNatural ((FINSEQ_1.def3 hd_fs).trans hdom_d), h22_1.2.1, h22_2.2.1, h22_3.2.1⟩,
         (FINSEQ_1.th45 hr_fs).mpr ⟨FINSEQ_1.th6 (FINSEQ_1.len_isNatural hr_fs) num3_isNatural ((FINSEQ_1.def3 hr_fs).trans hdom_r), h22_1.2.2.2, h22_2.2.2.2, h22_3.2.2.2⟩⟩

/-- FINSEQ_3:135 (Th135) — Union <*X*> = X ∧ meet <*X*> = X. -/
theorem th135 (X : TarskiSet.{u}) :
    CARD_3.Union (FINSEQ_1.singletonSeq X) = X ∧ FUNCT_6.meet (FINSEQ_1.singletonSeq X) = X := by
  have hr := ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence X)).mp rfl).2
  rw [CARD_3.def4, FUNCT_6.def4, hr]
  exact ⟨ZFMISC_1.th25, SETFAM_1.th10⟩

/-- FINSEQ_3:136 (Th136) — Union <*X, Y*> = X ∪ Y ∧ meet <*X, Y*> = X ∩ Y. -/
theorem th136 (X Y : TarskiSet.{u}) :
    CARD_3.Union (FINSEQ_1.pairSeq X Y) = X ∪ Y ∧ FUNCT_6.meet (FINSEQ_1.pairSeq X Y) = X ∩ Y := by
  have hr : RELAT_1.rng (FINSEQ_1.pairSeq X Y) = TARSKI.upair X Y := by
    rw [pairSeq_eq_concat, FINSEQ_1.th31 (FINSEQ_1.singletonSeq_isFinSequence X) (FINSEQ_1.singletonSeq_isFinSequence Y),
        ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence X)).mp rfl).2, ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence Y)).mp rfl).2]
    exact eq_of_mem fun z => by rw [XBOOLE_0.def3, TARSKI.def1, TARSKI.def1, TARSKI.def2]
  rw [CARD_3.def4, FUNCT_6.def4, hr]
  exact ⟨ZFMISC_1.th75, SETFAM_1.th11⟩

/-- FINSEQ_3:137 (Th137) — Union <*X, Y, Z*> = X ∪ Y ∪ Z ∧ meet <*X, Y, Z*> = X ∩ Y ∩ Z. -/
theorem th137 (X Y Z : TarskiSet.{u}) :
    CARD_3.Union (FINSEQ_1.tripleSeq X Y Z) = (X ∪ Y) ∪ Z ∧ FUNCT_6.meet (FINSEQ_1.tripleSeq X Y Z) = (X ∩ Y) ∩ Z := by
  have hr : RELAT_1.rng (FINSEQ_1.tripleSeq X Y Z) = ENUMSET1.enumset3 X Y Z := by
    have htri : FINSEQ_1.tripleSeq X Y Z = FINSEQ_1.concat (FINSEQ_1.pairSeq X Y) (FINSEQ_1.singletonSeq Z) := rfl
    rw [htri, FINSEQ_1.th31 (FINSEQ_1.pairSeq_isFinSequence X Y) (FINSEQ_1.singletonSeq_isFinSequence Z),
        pairSeq_eq_concat, FINSEQ_1.th31 (FINSEQ_1.singletonSeq_isFinSequence X) (FINSEQ_1.singletonSeq_isFinSequence Y),
        ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence X)).mp rfl).2,
        ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence Y)).mp rfl).2,
        ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence Z)).mp rfl).2]
    exact eq_of_mem fun w => by
      rw [XBOOLE_0.def3, XBOOLE_0.def3, TARSKI.def1, TARSKI.def1, TARSKI.def1, ENUMSET1.def1]
      exact ⟨fun h => h.elim (fun h1 => h1.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr),
             fun h => h.elim (Or.inl ∘ Or.inl) (fun h2 => h2.elim (Or.inl ∘ Or.inr) Or.inr)⟩
  rw [CARD_3.def4, FUNCT_6.def4, hr]
  constructor
  · exact eq_of_mem fun w => by
      rw [TARSKI.def4, XBOOLE_0.def3, XBOOLE_0.def3]
      constructor
      · rintro ⟨A, hwA, hA⟩
        rcases (ENUMSET1.def1 X Y Z A).mp hA with rfl | rfl | rfl
        · exact Or.inl (Or.inl hwA)
        · exact Or.inl (Or.inr hwA)
        · exact Or.inr hwA
      · rintro ((hwX | hwY) | hwZ)
        · exact ⟨X, hwX, (ENUMSET1.def1 X Y Z X).mpr (Or.inl rfl)⟩
        · exact ⟨Y, hwY, (ENUMSET1.def1 X Y Z Y).mpr (Or.inr (Or.inl rfl))⟩
        · exact ⟨Z, hwZ, (ENUMSET1.def1 X Y Z Z).mpr (Or.inr (Or.inr rfl))⟩
  · have hne : ENUMSET1.enumset3 X Y Z ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff X).mp (h0 ▸ (ENUMSET1.def1 X Y Z X).mpr (Or.inl rfl))
    exact eq_of_mem fun w => by
      rw [SETFAM_1.def1 hne, XBOOLE_0.def4, XBOOLE_0.def4]
      constructor
      · intro hall
        exact ⟨⟨hall X ((ENUMSET1.def1 X Y Z X).mpr (Or.inl rfl)), hall Y ((ENUMSET1.def1 X Y Z Y).mpr (Or.inr (Or.inl rfl)))⟩,
                hall Z ((ENUMSET1.def1 X Y Z Z).mpr (Or.inr (Or.inr rfl)))⟩
      · rintro ⟨⟨hwX, hwY⟩, hwZ⟩ A hA
        rcases (ENUMSET1.def1 X Y Z A).mp hA with rfl | rfl | rfl
        · exact hwX
        · exact hwY
        · exact hwZ

private theorem apply2_of_val {F k f x : TarskiSet.{u}} (_hF : FUNCT_1.isFunction F) (hf : FUNCT_1.isFunction f)
    (hk : k ∈ RELAT_1.dom F) (hFk : FUNCT_1.apply F k = f) (hx : x ∈ RELAT_1.dom f) :
    FUNCT_6.apply2 F k x = FUNCT_1.apply f x := by
  rw [FUNCT_6.def5]
  exact (FUNCT_5.th38 hf hk hFk.symm hx).2.1

/-- FINSEQ_3:138 (Th138) — x ∈ dom f → <*f*>..(1, x) = f.x ∧ <*f, g*>..(1, x) = f.x ∧ <*f, g, h*>..(1, x) = f.x. -/
theorem th138 {f g h x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hx : x ∈ RELAT_1.dom f) :
    FUNCT_6.apply2 (FINSEQ_1.singletonSeq f) FUNCT_3.one x = FUNCT_1.apply f x ∧
    FUNCT_6.apply2 (FINSEQ_1.pairSeq f g) FUNCT_3.one x = FUNCT_1.apply f x ∧
    FUNCT_6.apply2 (FINSEQ_1.tripleSeq f g h) FUNCT_3.one x = FUNCT_1.apply f x := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence f
  have hp := FINSEQ_1.pairSeq_isFinSequence f g
  have ht := FINSEQ_1.tripleSeq_isFinSequence f g h
  have h1s : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq f) := by rw [((FINSEQ_1.th38 hs).mp rfl).1, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
  have h1p : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.pairSeq f g) := by rw [← FINSEQ_1.def3 hp, ((FINSEQ_1.th44 hp).mp rfl).1, FINSEQ_1.th2.2]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  have h1t : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.tripleSeq f g h) := by rw [← FINSEQ_1.def3 ht, ((FINSEQ_1.th45 ht).mp rfl).1, th1, ← one_eq_num1]; exact (ENUMSET1.def1 _ _ _ _).mpr (Or.inl rfl)
  exact ⟨apply2_of_val hs.1 hf h1s ((FINSEQ_1.th40 hs).mp rfl).2 hx,
         apply2_of_val hp.1 hf h1p ((FINSEQ_1.th44 hp).mp rfl).2.1 hx,
         apply2_of_val ht.1 hf h1t ((FINSEQ_1.th45 ht).mp rfl).2.1 hx⟩

/-- FINSEQ_3:139 (Th139) — x ∈ dom g → <*f, g*>..(2, x) = g.x ∧ <*f, g, h*>..(2, x) = g.x. -/
theorem th139 {f g h x : TarskiSet.{u}} (hg : FUNCT_1.isFunction g) (hx : x ∈ RELAT_1.dom g) :
    FUNCT_6.apply2 (FINSEQ_1.pairSeq f g) CARD_1.num2 x = FUNCT_1.apply g x ∧
    FUNCT_6.apply2 (FINSEQ_1.tripleSeq f g h) CARD_1.num2 x = FUNCT_1.apply g x := by
  have hp := FINSEQ_1.pairSeq_isFinSequence f g
  have ht := FINSEQ_1.tripleSeq_isFinSequence f g h
  have h2p : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.pairSeq f g) := by rw [← FINSEQ_1.def3 hp, ((FINSEQ_1.th44 hp).mp rfl).1, FINSEQ_1.th2.2]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  have h2t : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq f g h) := by rw [← FINSEQ_1.def3 ht, ((FINSEQ_1.th45 ht).mp rfl).1, th1, ← one_eq_num1]; exact (ENUMSET1.def1 _ _ _ _).mpr (Or.inr (Or.inl rfl))
  exact ⟨apply2_of_val hp.1 hg h2p ((FINSEQ_1.th44 hp).mp rfl).2.2 hx,
         apply2_of_val ht.1 hg h2t ((FINSEQ_1.th45 ht).mp rfl).2.2.1 hx⟩

/-- FINSEQ_3:140 (Th140) — x ∈ dom h → <*f, g, h*>..(3, x) = h.x. -/
theorem th140 {f g h x : TarskiSet.{u}} (hh : FUNCT_1.isFunction h) (hx : x ∈ RELAT_1.dom h) :
    FUNCT_6.apply2 (FINSEQ_1.tripleSeq f g h) CARD_1.num3 x = FUNCT_1.apply h x := by
  have ht := FINSEQ_1.tripleSeq_isFinSequence f g h
  have h3t : CARD_1.num3 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq f g h) := by rw [← FINSEQ_1.def3 ht, ((FINSEQ_1.th45 ht).mp rfl).1, th1, ← one_eq_num1]; exact (ENUMSET1.def1 _ _ _ _).mpr (Or.inr (Or.inr rfl))
  exact apply2_of_val ht.1 hh h3t ((FINSEQ_1.th45 ht).mp rfl).2.2.2 hx

/-- FINSEQ_3:141 (Th141) — dom <: <*h*> :> = dom h ∧ ∀ x ∈ dom h, <: <*h*> :>.x = <*h.x*>. -/
theorem th141 {h : TarskiSet.{u}} (hh : FUNCT_1.isFunction h) :
    RELAT_1.dom (FUNCT_6.prodFun (FINSEQ_1.singletonSeq h)) = RELAT_1.dom h ∧
    ∀ x, x ∈ RELAT_1.dom h → FUNCT_1.apply (FUNCT_6.prodFun (FINSEQ_1.singletonSeq h)) x = FINSEQ_1.singletonSeq (FUNCT_1.apply h x) := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence h
  have hdom : RELAT_1.dom (FUNCT_6.prodFun (FINSEQ_1.singletonSeq h)) = RELAT_1.dom h := by
    rw [(FUNCT_6.th29 hs.1).1, (th132 hh).1, (th135 (RELAT_1.dom h)).2]
  refine ⟨hdom, fun x hx => ?_⟩
  have hgx := FUNCT_6.th31 hs.1 (hdom.symm ▸ hx) rfl
  have hdom_g : RELAT_1.dom (FUNCT_1.apply (FUNCT_6.prodFun (FINSEQ_1.singletonSeq h)) x) = FINSEQ_1.Seg FUNCT_3.one := by
    rw [hgx.1, ← (FUNCT_6.def2 (FINSEQ_1.singletonSeq h)).1, (th132 hh).1,
        ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence (RELAT_1.dom h))).mp rfl).1]
  have hg_fs : FINSEQ_1.isFinSequence (FUNCT_1.apply (FUNCT_6.prodFun (FINSEQ_1.singletonSeq h)) x) :=
    ⟨FUNCT_5.th30 (hdom.symm ▸ hx), FUNCT_3.one, one_isNatural, hdom_g⟩
  have h1g : FUNCT_3.one ∈ RELAT_1.dom (FUNCT_1.apply (FUNCT_6.prodFun (FINSEQ_1.singletonSeq h)) x) := by
    rw [hdom_g, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
  refine (FINSEQ_1.th40 hg_fs).mpr ⟨FINSEQ_1.th6 (FINSEQ_1.len_isNatural hg_fs) one_isNatural ((FINSEQ_1.def3 hg_fs).trans hdom_g), ?_⟩
  rw [(hgx.2 FUNCT_3.one h1g).2, ← FUNCT_6.def5, (th138 (g := ∅) (h := ∅) hh hx).1]

/-- FINSEQ_3:142 (Th142) — dom <: <*f1, f2*> :> = dom f1 ∩ dom f2 ∧ ∀ x ∈ dom f1 ∩ dom f2, <: <*f1, f2*> :>.x = <*f1.x, f2.x*>. -/
theorem th142 {f1 f2 : TarskiSet.{u}} (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2) :
    RELAT_1.dom (FUNCT_6.prodFun (FINSEQ_1.pairSeq f1 f2)) = RELAT_1.dom f1 ∩ RELAT_1.dom f2 ∧
    ∀ x, x ∈ RELAT_1.dom f1 ∩ RELAT_1.dom f2 → FUNCT_1.apply (FUNCT_6.prodFun (FINSEQ_1.pairSeq f1 f2)) x = FINSEQ_1.pairSeq (FUNCT_1.apply f1 x) (FUNCT_1.apply f2 x) := by
  have hp := FINSEQ_1.pairSeq_isFinSequence f1 f2
  have h44 := (FINSEQ_1.th44 hp).mp rfl
  have hdom : RELAT_1.dom (FUNCT_6.prodFun (FINSEQ_1.pairSeq f1 f2)) = RELAT_1.dom f1 ∩ RELAT_1.dom f2 := by
    rw [(FUNCT_6.th29 hp.1).1, (th133 hf1 hf2).1, (th136 (RELAT_1.dom f1) (RELAT_1.dom f2)).2]
  refine ⟨hdom, fun x hx => ?_⟩
  have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ x).mp hx
  have hgx := FUNCT_6.th31 hp.1 (hdom.symm ▸ hx) rfl
  have hdom_g : RELAT_1.dom (FUNCT_1.apply (FUNCT_6.prodFun (FINSEQ_1.pairSeq f1 f2)) x) = FINSEQ_1.Seg CARD_1.num2 := by
    rw [hgx.1, ← (FUNCT_6.def2 (FINSEQ_1.pairSeq f1 f2)).1, (th133 hf1 hf2).1,
        ← FINSEQ_1.def3 (FINSEQ_1.pairSeq_isFinSequence (RELAT_1.dom f1) (RELAT_1.dom f2)),
        ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence (RELAT_1.dom f1) (RELAT_1.dom f2))).mp rfl).1]
  have hg_fs : FINSEQ_1.isFinSequence (FUNCT_1.apply (FUNCT_6.prodFun (FINSEQ_1.pairSeq f1 f2)) x) :=
    ⟨FUNCT_5.th30 (hdom.symm ▸ hx), CARD_1.num2, num2_isNatural, hdom_g⟩
  have h1g : FUNCT_3.one ∈ RELAT_1.dom (FUNCT_1.apply (FUNCT_6.prodFun (FINSEQ_1.pairSeq f1 f2)) x) := by
    rw [hdom_g, FINSEQ_1.th2.2]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  have h2g : CARD_1.num2 ∈ RELAT_1.dom (FUNCT_1.apply (FUNCT_6.prodFun (FINSEQ_1.pairSeq f1 f2)) x) := by
    rw [hdom_g, FINSEQ_1.th2.2]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  refine (FINSEQ_1.th44 hg_fs).mpr ⟨FINSEQ_1.th6 (FINSEQ_1.len_isNatural hg_fs) num2_isNatural ((FINSEQ_1.def3 hg_fs).trans hdom_g), ?_, ?_⟩
  · rw [(hgx.2 FUNCT_3.one h1g).2, ← FUNCT_6.def5, (th138 (g := f2) (h := ∅) hf1 hx1).2.1]
  · rw [(hgx.2 CARD_1.num2 h2g).2, ← FUNCT_6.def5, (th139 (f := f1) (h := ∅) hf2 hx2).1]

/-- FINSEQ_3:143 (Th143) — Frege <*h*> dom, rng, and pointwise evaluation. -/
theorem th143 {h : TarskiSet.{u}} (hh : FUNCT_1.isFunction h) :
    RELAT_1.dom (FUNCT_6.Frege (FINSEQ_1.singletonSeq h)) = CARD_3.product (FINSEQ_1.singletonSeq (RELAT_1.dom h)) ∧
    RELAT_1.rng (FUNCT_6.Frege (FINSEQ_1.singletonSeq h)) = CARD_3.product (FINSEQ_1.singletonSeq (RELAT_1.rng h)) ∧
    ∀ x, x ∈ RELAT_1.dom h → FUNCT_1.apply (FUNCT_6.Frege (FINSEQ_1.singletonSeq h)) (FINSEQ_1.singletonSeq x) = FINSEQ_1.singletonSeq (FUNCT_1.apply h x) := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence h
  have hdom : RELAT_1.dom (FUNCT_6.Frege (FINSEQ_1.singletonSeq h)) = CARD_3.product (FINSEQ_1.singletonSeq (RELAT_1.dom h)) := by
    rw [(FUNCT_6.def7 _).1, (th132 hh).1]
  have hrng : RELAT_1.rng (FUNCT_6.Frege (FINSEQ_1.singletonSeq h)) = CARD_3.product (FINSEQ_1.singletonSeq (RELAT_1.rng h)) := by
    rw [FUNCT_6.th38 hs.1, (th132 hh).2]
  refine ⟨hdom, hrng, fun x hx => ?_⟩
  have hsx := FINSEQ_1.singletonSeq_isFinSequence x
  have hsx_mem : FINSEQ_1.singletonSeq x ∈ CARD_3.product (FUNCT_6.doms (FINSEQ_1.singletonSeq h)) := by
    rw [(th132 hh).1]; exact (th123 _ _).mpr ⟨x, hx, rfl⟩
  obtain ⟨v, hv_fn, hv_eq, hv_dom, hv_app⟩ := (FUNCT_6.def7 (FINSEQ_1.singletonSeq h)).2 (FINSEQ_1.singletonSeq x) hsx.1 hsx_mem
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq h) := by rw [((FINSEQ_1.th38 hs).mp rfl).1, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
  have hdom_v : RELAT_1.dom v = FINSEQ_1.Seg FUNCT_3.one := by
    rw [hv_dom, ← (FUNCT_6.def2 (FINSEQ_1.singletonSeq h)).1, (th132 hh).1, ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence (RELAT_1.dom h))).mp rfl).1]
  have hv_fs : FINSEQ_1.isFinSequence v := ⟨hv_fn, FUNCT_3.one, one_isNatural, hdom_v⟩
  have h1v : FUNCT_3.one ∈ RELAT_1.dom v := by rw [hdom_v, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
  rw [hv_eq]
  refine (FINSEQ_1.th40 hv_fs).mpr ⟨FINSEQ_1.th6 (FINSEQ_1.len_isNatural hv_fs) one_isNatural ((FINSEQ_1.def3 hv_fs).trans hdom_v), ?_⟩
  rw [hv_app FUNCT_3.one h1v, ((FINSEQ_1.th40 hsx).mp rfl).2, ← FUNCT_6.def5, (th138 (g := ∅) (h := ∅) hh hx).1]

/-- FINSEQ_3:144 (Th144) — Frege <*f1, f2*> dom, rng, and pointwise evaluation. -/
theorem th144 {f1 f2 : TarskiSet.{u}} (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2) :
    RELAT_1.dom (FUNCT_6.Frege (FINSEQ_1.pairSeq f1 f2)) = CARD_3.product (FINSEQ_1.pairSeq (RELAT_1.dom f1) (RELAT_1.dom f2)) ∧
    RELAT_1.rng (FUNCT_6.Frege (FINSEQ_1.pairSeq f1 f2)) = CARD_3.product (FINSEQ_1.pairSeq (RELAT_1.rng f1) (RELAT_1.rng f2)) ∧
    ∀ x y, x ∈ RELAT_1.dom f1 → y ∈ RELAT_1.dom f2 → FUNCT_1.apply (FUNCT_6.Frege (FINSEQ_1.pairSeq f1 f2)) (FINSEQ_1.pairSeq x y) = FINSEQ_1.pairSeq (FUNCT_1.apply f1 x) (FUNCT_1.apply f2 y) := by
  have hp := FINSEQ_1.pairSeq_isFinSequence f1 f2
  have hdom : RELAT_1.dom (FUNCT_6.Frege (FINSEQ_1.pairSeq f1 f2)) = CARD_3.product (FINSEQ_1.pairSeq (RELAT_1.dom f1) (RELAT_1.dom f2)) := by
    rw [(FUNCT_6.def7 _).1, (th133 hf1 hf2).1]
  have hrng : RELAT_1.rng (FUNCT_6.Frege (FINSEQ_1.pairSeq f1 f2)) = CARD_3.product (FINSEQ_1.pairSeq (RELAT_1.rng f1) (RELAT_1.rng f2)) := by
    rw [FUNCT_6.th38 hp.1, (th133 hf1 hf2).2]
  refine ⟨hdom, hrng, fun x y hx hy => ?_⟩
  have hpxy := FINSEQ_1.pairSeq_isFinSequence x y
  have h44xy := (FINSEQ_1.th44 hpxy).mp rfl
  have hmem : FINSEQ_1.pairSeq x y ∈ CARD_3.product (FUNCT_6.doms (FINSEQ_1.pairSeq f1 f2)) := by
    rw [(th133 hf1 hf2).1]; exact (th124 _ _ _).mpr ⟨x, y, hx, hy, rfl⟩
  obtain ⟨v, hv_fn, hv_eq, hv_dom, hv_app⟩ := (FUNCT_6.def7 (FINSEQ_1.pairSeq f1 f2)).2 (FINSEQ_1.pairSeq x y) hpxy.1 hmem
  have hdom_v : RELAT_1.dom v = FINSEQ_1.Seg CARD_1.num2 := by
    rw [hv_dom, ← (FUNCT_6.def2 (FINSEQ_1.pairSeq f1 f2)).1, (th133 hf1 hf2).1,
        ← FINSEQ_1.def3 (FINSEQ_1.pairSeq_isFinSequence (RELAT_1.dom f1) (RELAT_1.dom f2)),
        ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence (RELAT_1.dom f1) (RELAT_1.dom f2))).mp rfl).1]
  have hv_fs : FINSEQ_1.isFinSequence v := ⟨hv_fn, CARD_1.num2, num2_isNatural, hdom_v⟩
  have h1v : FUNCT_3.one ∈ RELAT_1.dom v := by rw [hdom_v, FINSEQ_1.th2.2]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  have h2v : CARD_1.num2 ∈ RELAT_1.dom v := by rw [hdom_v, FINSEQ_1.th2.2]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  rw [hv_eq]
  refine (FINSEQ_1.th44 hv_fs).mpr ⟨FINSEQ_1.th6 (FINSEQ_1.len_isNatural hv_fs) num2_isNatural ((FINSEQ_1.def3 hv_fs).trans hdom_v), ?_, ?_⟩
  · rw [hv_app FUNCT_3.one h1v, h44xy.2.1, ← FUNCT_6.def5, (th138 (g := f2) (h := ∅) hf1 hx).2.1]
  · rw [hv_app CARD_1.num2 h2v, h44xy.2.2, ← FUNCT_6.def5, (th139 (f := f1) (h := ∅) hf2 hy).1]

/-- FINSEQ_3:145 (Th145) — <:f1, f2:>.x = [y1, y2] ↔ <: <*f1, f2*> :>.x = <*y1, y2*>. -/
theorem th145 {f1 f2 x y1 y2 : TarskiSet.{u}} (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hx1 : x ∈ RELAT_1.dom f1) (hx2 : x ∈ RELAT_1.dom f2) :
    FUNCT_1.apply (FUNCT_3.complex f1 f2) x = TARSKI.pair y1 y2 ↔
      FUNCT_1.apply (FUNCT_6.prodFun (FINSEQ_1.pairSeq f1 f2)) x = FINSEQ_1.pairSeq y1 y2 := by
  have hxi : x ∈ RELAT_1.dom f1 ∩ RELAT_1.dom f2 := (XBOOLE_0.def4 _ _ x).mpr ⟨hx1, hx2⟩
  rw [FUNCT_3.th48 hxi, (th142 hf1 hf2).2 x hxi]
  constructor
  · intro h; have ⟨h1, h2⟩ := XTUPLE_0.th1 h; rw [h1, h2]
  · intro h
    have h1 := ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence (FUNCT_1.apply f1 x) (FUNCT_1.apply f2 x))).mp h)
    rw [((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence (FUNCT_1.apply f1 x) (FUNCT_1.apply f2 x))).mp rfl).2.1,
        ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence (FUNCT_1.apply f1 x) (FUNCT_1.apply f2 x))).mp rfl).2.2] at h1
    rw [h1.2.1, h1.2.2]

/-- FINSEQ_3:146 (Th146) — [:f1, f2:].(x, y) = [y1, y2] ↔ (Frege <*f1, f2*>).<*x, y*> = <*y1, y2*>. -/
theorem th146 {f1 f2 x y y1 y2 : TarskiSet.{u}} (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hx : x ∈ RELAT_1.dom f1) (hy : y ∈ RELAT_1.dom f2) :
    FUNCT_1.apply (FUNCT_3.productFunc f1 f2) (TARSKI.pair x y) = TARSKI.pair y1 y2 ↔
      FUNCT_1.apply (FUNCT_6.Frege (FINSEQ_1.pairSeq f1 f2)) (FINSEQ_1.pairSeq x y) = FINSEQ_1.pairSeq y1 y2 := by
  rw [show FUNCT_1.apply (FUNCT_3.productFunc f1 f2) (TARSKI.pair x y) = TARSKI.pair (FUNCT_1.apply f1 x) (FUNCT_1.apply f2 y) from FUNCT_3.def8 hx hy, (th144 hf1 hf2).2.2 x y hx hy]
  constructor
  · intro h; have ⟨h1, h2⟩ := XTUPLE_0.th1 h; rw [h1, h2]
  · intro h
    have h1 := (FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence (FUNCT_1.apply f1 x) (FUNCT_1.apply f2 y))).mp h
    rw [((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence (FUNCT_1.apply f1 x) (FUNCT_1.apply f2 y))).mp rfl).2.1,
        ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence (FUNCT_1.apply f1 x) (FUNCT_1.apply f2 y))).mp rfl).2.2] at h1
    rw [h1.2.1, h1.2.2]

/-- FINSEQ_3:147 (Th147) — Funcs (<*X*>, Y) = <*Funcs(X, Y)*>. -/
theorem th147 (X Y : TarskiSet.{u}) :
    FUNCT_6.FuncsL (FINSEQ_1.singletonSeq X) Y = FINSEQ_1.singletonSeq (FUNCT_2.Funcs X Y) := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence X
  have hdef := FUNCT_6.def8 (FINSEQ_1.singletonSeq X) Y
  have hdom : RELAT_1.dom (FUNCT_6.FuncsL (FINSEQ_1.singletonSeq X) Y) = FINSEQ_1.Seg FUNCT_3.one := by
    rw [hdef.1, ((FINSEQ_1.th38 hs).mp rfl).1]
  have hf_fs : FINSEQ_1.isFinSequence (FUNCT_6.FuncsL (FINSEQ_1.singletonSeq X) Y) :=
    ⟨FUNCT_6.FuncsL_isFunction _ _, FUNCT_3.one, one_isNatural, hdom⟩
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq X) := by rw [((FINSEQ_1.th38 hs).mp rfl).1, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
  refine (FINSEQ_1.th40 hf_fs).mpr ⟨FINSEQ_1.th6 (FINSEQ_1.len_isNatural hf_fs) one_isNatural ((FINSEQ_1.def3 hf_fs).trans hdom), ?_⟩
  rw [hdef.2 FUNCT_3.one h1d, ((FINSEQ_1.th40 hs).mp rfl).2]

/-- FINSEQ_3:148 (Th148) — Funcs (<*X, Y*>, Z) = <*Funcs(X, Z), Funcs(Y, Z)*>. -/
theorem th148 (X Y Z : TarskiSet.{u}) :
    FUNCT_6.FuncsL (FINSEQ_1.pairSeq X Y) Z = FINSEQ_1.pairSeq (FUNCT_2.Funcs X Z) (FUNCT_2.Funcs Y Z) := by
  have hp := FINSEQ_1.pairSeq_isFinSequence X Y
  have h44 := (FINSEQ_1.th44 hp).mp rfl
  have hdef := FUNCT_6.def8 (FINSEQ_1.pairSeq X Y) Z
  have hdom : RELAT_1.dom (FUNCT_6.FuncsL (FINSEQ_1.pairSeq X Y) Z) = FINSEQ_1.Seg CARD_1.num2 := by
    rw [hdef.1, ← FINSEQ_1.def3 hp, h44.1]
  have hf_fs : FINSEQ_1.isFinSequence (FUNCT_6.FuncsL (FINSEQ_1.pairSeq X Y) Z) :=
    ⟨FUNCT_6.FuncsL_isFunction _ _, CARD_1.num2, num2_isNatural, hdom⟩
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.pairSeq X Y) := by rw [← FINSEQ_1.def3 hp, h44.1, FINSEQ_1.th2.2]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  have h2d : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.pairSeq X Y) := by rw [← FINSEQ_1.def3 hp, h44.1, FINSEQ_1.th2.2]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  refine (FINSEQ_1.th44 hf_fs).mpr ⟨FINSEQ_1.th6 (FINSEQ_1.len_isNatural hf_fs) num2_isNatural ((FINSEQ_1.def3 hf_fs).trans hdom), ?_, ?_⟩
  · rw [hdef.2 FUNCT_3.one h1d, h44.2.1]
  · rw [hdef.2 CARD_1.num2 h2d, h44.2.2]

/-- FINSEQ_3:149 (Th149) — Funcs (X, <*Y*>) = <*Funcs(X, Y)*>. -/
theorem th149 (X Y : TarskiSet.{u}) :
    FUNCT_6.FuncsR X (FINSEQ_1.singletonSeq Y) = FINSEQ_1.singletonSeq (FUNCT_2.Funcs X Y) := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence Y
  have hdef := FUNCT_6.def9 X (FINSEQ_1.singletonSeq Y)
  have hdom : RELAT_1.dom (FUNCT_6.FuncsR X (FINSEQ_1.singletonSeq Y)) = FINSEQ_1.Seg FUNCT_3.one := by
    rw [hdef.1, ((FINSEQ_1.th38 hs).mp rfl).1]
  have hf_fs : FINSEQ_1.isFinSequence (FUNCT_6.FuncsR X (FINSEQ_1.singletonSeq Y)) :=
    ⟨FUNCT_6.FuncsR_isFunction _ _, FUNCT_3.one, one_isNatural, hdom⟩
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq Y) := by rw [((FINSEQ_1.th38 hs).mp rfl).1, FINSEQ_1.th2.1]; exact (TARSKI.def1 _ _).mpr rfl
  refine (FINSEQ_1.th40 hf_fs).mpr ⟨FINSEQ_1.th6 (FINSEQ_1.len_isNatural hf_fs) one_isNatural ((FINSEQ_1.def3 hf_fs).trans hdom), ?_⟩
  rw [hdef.2 FUNCT_3.one h1d, ((FINSEQ_1.th40 hs).mp rfl).2]

/-- FINSEQ_3:150 (Th150) — Funcs (X, <*Y, Z*>) = <*Funcs(X, Y), Funcs(X, Z)*>. -/
theorem th150 (X Y Z : TarskiSet.{u}) :
    FUNCT_6.FuncsR X (FINSEQ_1.pairSeq Y Z) = FINSEQ_1.pairSeq (FUNCT_2.Funcs X Y) (FUNCT_2.Funcs X Z) := by
  have hp := FINSEQ_1.pairSeq_isFinSequence Y Z
  have h44 := (FINSEQ_1.th44 hp).mp rfl
  have hdef := FUNCT_6.def9 X (FINSEQ_1.pairSeq Y Z)
  have hdom : RELAT_1.dom (FUNCT_6.FuncsR X (FINSEQ_1.pairSeq Y Z)) = FINSEQ_1.Seg CARD_1.num2 := by
    rw [hdef.1, ← FINSEQ_1.def3 hp, h44.1]
  have hf_fs : FINSEQ_1.isFinSequence (FUNCT_6.FuncsR X (FINSEQ_1.pairSeq Y Z)) :=
    ⟨FUNCT_6.FuncsR_isFunction _ _, CARD_1.num2, num2_isNatural, hdom⟩
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.pairSeq Y Z) := by rw [← FINSEQ_1.def3 hp, h44.1, FINSEQ_1.th2.2]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  have h2d : CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.pairSeq Y Z) := by rw [← FINSEQ_1.def3 hp, h44.1, FINSEQ_1.th2.2]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  refine (FINSEQ_1.th44 hf_fs).mpr ⟨FINSEQ_1.th6 (FINSEQ_1.len_isNatural hf_fs) num2_isNatural ((FINSEQ_1.def3 hf_fs).trans hdom), ?_, ?_⟩
  · rw [hdef.2 FUNCT_3.one h1d, h44.2.1]
  · rw [hdef.2 CARD_1.num2 h2d, h44.2.2]

/-- FINSEQ_3:151 (Th151) — rng f = {x, y} ∧ len f = 2 → (f.1 = x ∧ f.2 = y) ∨ (f.1 = y ∧ f.2 = x). -/
theorem th151 {f x y : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hr : RELAT_1.rng f = TARSKI.upair x y) (hlen : FINSEQ_1.len f = CARD_1.num2) :
    (FUNCT_1.apply f FUNCT_3.one = x ∧ FUNCT_1.apply f CARD_1.num2 = y) ∨
    (FUNCT_1.apply f FUNCT_3.one = y ∧ FUNCT_1.apply f CARD_1.num2 = x) := by
  have hdom : RELAT_1.dom f = TARSKI.upair FUNCT_3.one CARD_1.num2 := by
    rw [← FINSEQ_1.def3 hf, hlen, FINSEQ_1.th2.2]
  have h1d : FUNCT_3.one ∈ RELAT_1.dom f := hdom ▸ (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  have h2d : CARD_1.num2 ∈ RELAT_1.dom f := hdom ▸ (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  have hx_mem : x ∈ RELAT_1.rng f := hr.symm ▸ (TARSKI.def2 x y x).mpr (Or.inl rfl)
  have hy_mem : y ∈ RELAT_1.rng f := hr.symm ▸ (TARSKI.def2 x y y).mpr (Or.inr rfl)
  obtain ⟨a, had, hfa⟩ := (FUNCT_1.def3 hf.1.2).mp hx_mem
  obtain ⟨b, hbd, hfb⟩ := (FUNCT_1.def3 hf.1.2).mp hy_mem
  rw [hdom] at had hbd
  rcases (TARSKI.def2 _ _ a).mp had with rfl | rfl
  · rcases (TARSKI.def2 _ _ b).mp hbd with rfl | rfl
    · have hxy : x = y := hfa.trans hfb.symm
      have h2r : FUNCT_1.apply f CARD_1.num2 ∈ TARSKI.upair x y := hr ▸ (FUNCT_1.def3 hf.1.2).mpr ⟨_, h2d, rfl⟩
      rcases (TARSKI.def2 x y _).mp h2r with h2x | h2y
      · exact Or.inl ⟨hfa.symm, h2x.trans hxy⟩
      · exact Or.inl ⟨hfa.symm, h2y⟩
    · exact Or.inl ⟨hfa.symm, hfb.symm⟩
  · rcases (TARSKI.def2 _ _ b).mp hbd with rfl | rfl
    · exact Or.inr ⟨hfb.symm, hfa.symm⟩
    · have hxy : x = y := hfa.trans hfb.symm
      have h1r : FUNCT_1.apply f FUNCT_3.one ∈ TARSKI.upair x y := hr ▸ (FUNCT_1.def3 hf.1.2).mpr ⟨_, h1d, rfl⟩
      rcases (TARSKI.def2 x y _).mp h1r with h1x | h1y
      · exact Or.inl ⟨h1x, hfb.symm⟩
      · exact Or.inr ⟨h1y, hfa.symm⟩

/-- FINSEQ_3:152 (Th152) — X ⊆ Seg k ∧ m ∈ dom (Sgm X) → m ≤ (Sgm X).m. -/
theorem th152 {X k m n : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) (hm : ORDINAL1.isNatural m)
    (hX : X ⊆ FINSEQ_1.Seg k) (hmd : m ∈ RELAT_1.dom (FINSEQ_1.Sgm X)) (hn : n = FUNCT_1.apply (FINSEQ_1.Sgm X) m) :
    m ≤ᵉ n := by
  subst hn
  have hS := FINSEQ_1.def13 ⟨k, hk, hX⟩
  refine NAT_1.sch_NatInd (fun m => m ∈ RELAT_1.dom (FINSEQ_1.Sgm X) → m ≤ᵉ FUNCT_1.apply (FINSEQ_1.Sgm X) m) ?_ ?_ m hm hmd
  · intro h0; exact (th24 hS.1.1 h0 rfl).elim
  · intro j hj ih hj1d
    have hj1N := NAT_1.add_isNatural hj one_isNatural
    have hj1_rng : FUNCT_1.apply (FINSEQ_1.Sgm X) (j +ᶜ FUNCT_3.one) ∈ RELAT_1.rng (FINSEQ_1.Sgm X) :=
      (FUNCT_1.def3 hS.1.1.1.2).mpr ⟨_, hj1d, rfl⟩
    rw [hS.2.1] at hj1_rng
    have hv1N := mem_seg_isNatural (hX _ hj1_rng)
    by_cases hj0 : j = ∅
    · subst hj0; rw [nat_zero_add one_isNatural] at hj1_rng hv1N ⊢
      exact ((FINSEQ_1.th1 hv1N).mp (hX _ hj1_rng)).1
    · have h1j := nat_one_le_of_ne_zero hj hj0
      have hj1le := ((th25 hS.1.1 hj1N).mp hj1d).2
      have hjle := nat_le_trans hj hj1N (FINSEQ_1.len_isNatural hS.1.1) (nat_le_add_right hj one_isNatural) hj1le
      have hjd : j ∈ RELAT_1.dom (FINSEQ_1.Sgm X) := (th25 hS.1.1 hj).mpr ⟨h1j, hjle⟩
      have hj_rng : FUNCT_1.apply (FINSEQ_1.Sgm X) j ∈ RELAT_1.rng (FINSEQ_1.Sgm X) := (FUNCT_1.def3 hS.1.1.1.2).mpr ⟨j, hjd, rfl⟩
      rw [hS.2.1] at hj_rng
      have hvN := mem_seg_isNatural (hX _ hj_rng)
      have hlt_j : j <ᵉ j +ᶜ FUNCT_3.one := by
        have := XREAL_1.th8 (nat_isReal zero_isNatural) (nat_isReal one_isNatural) (nat_isReal hj) (nat_isReal hj) zero_lt_one (nat_le_refl hj)
        rwa [nat_zero_add hj, XCMPLX_0.add_comm (nat_isComplex one_isNatural) (nat_isComplex hj)] at this
      have hlt_v := hS.2.2 j (j +ᶜ FUNCT_3.one) _ _ hj hj1N hvN hv1N h1j hlt_j hj1le rfl rfl
      have hj_lt_v1 := nat_lt_of_le_of_lt hj hvN hv1N (ih hjd) hlt_v
      rcases NAT_1.th6 hv1N with h0 | ⟨r, hrN, hr⟩
      · exact ((nat_lt_of_le_of_lt zero_isNatural hj zero_isNatural (nat_zero_le hj) (h0 ▸ hj_lt_v1)).2 rfl).elim
      · rw [hr] at hj_lt_v1 ⊢
        exact (XREAL_1.th6 (nat_isReal hj) (nat_isReal hrN) (nat_isReal one_isNatural)).mp ((NAT_1.th13 hj hrN).mp hj_lt_v1)

end FINSEQ_3
