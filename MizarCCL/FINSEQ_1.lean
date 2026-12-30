module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.ORDINAL1
public import MizarCCL.RELSET_1
public import MizarCCL.PARTFUN1
public import MizarCCL.WELLORD2
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_4
public import MizarCCL.ORDINAL2
public import MizarCCL.ORDINAL3
public import MizarCCL.FINSET_1
public import MizarCCL.CARD_1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.AXIOMS
public import MizarCCL.NAT_1
public import MizarCCL.VALUED_0

/-!
# FINSEQ_1 — Segments of Natural Numbers and Finite Sequences

Full translation of `vendor/mml/finseq_1.miz` (index 76 of 368).
- 90 theorems (`th1`–`th90`, 0 canceled)
- Definitions: `Seg` (`def1`), `isFinSequenceLike` (`def2`), `isFinSequence`, `len` (`def3`),
  `isFinSequenceOf` (`def4`), `singletonSeq` `<*x*>` (`def5`/`def8`), `emptySeq` `<*>D` (`def6`),
  `concat` `p ^ q` (`def7`), `pairSeq` `<*x,y*>` (`def9`), `tripleSeq` `<*x,y,z*>` (`def10`),
  `finSeqs` `D*` (`def11`), `isFinSubsequenceLike` (`def12`), `isFinSubsequence`,
  `Sgm` (`def13`), `Seq` (`def14`), `cut` `p | m` (`def15`), `transClosure` `R[*]` (`def16`),
  `isFinSequenceMembered` (`def18`)
- Schemes: `sch_SeqEx`, `sch_SeqLambda`, `sch_IndSeq`, `sch_SepSeq`, `sch_SeqDEx`, `sch_FinSegRng`
- All cluster registrations.
-/

@[expose] public section

open TarskiSet TARSKI

namespace FINSEQ_1

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Private natural-number & set helpers -/

private theorem eq_of_sub {X Y : TarskiSet.{u}} (h1 : X ⊆ Y) (h2 : Y ⊆ X) : X = Y :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem nat_mem_omega {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n ∈ ORDINAL1.omega := (ORDINAL1.def12 n).mp hn

private theorem mem_omega_nat {n : TarskiSet.{u}} (hn : n ∈ ORDINAL1.omega) :
    ORDINAL1.isNatural n := (ORDINAL1.def12 n).mpr hn

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XREAL_0.isReal n :=
  NUMBERS.NAT_sub_REAL n (nat_mem_omega hn)

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XCMPLX_0.isComplex n :=
  XREAL_0.real_isComplex (nat_isReal hn)

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XXREAL_0.isExtReal n :=
  XXREAL_0.real_isExtReal (nat_isReal hn)

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  (ORDINAL1.def12 ∅).mpr ORDINAL1.def11.2.1

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
  unfold FUNCT_3.one ORDINAL1.succ
  exact eq_of_sub
    (fun z hz => (XBOOLE_0.def3 ∅ (TARSKI.singleton ∅) z).mpr (Or.inr hz))
    (fun z hz => by
      rcases (XBOOLE_0.def3 ∅ (TARSKI.singleton ∅) z).mp hz with h | h
      · exact ((XBOOLE_0.empty_iff z).mp h).elim
      · exact h)

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_succ_zero]
  exact (ORDINAL1.def12 _).mpr ((ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1)

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one := by
  refine ⟨NAT_1.th2 one_isNatural, fun h => ?_⟩
  have h01 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by rw [one_eq_succ_zero]; exact ORDINAL1.th6 ∅
  exact (XBOOLE_0.empty_iff ∅).mp (h ▸ h01)

private theorem le_refl_nat {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) : a ≤ᵉ a :=
  XXREAL_0.le_refl (nat_isExtReal ha)

private theorem le_antisymm_nat {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (nat_isExtReal ha) (nat_isExtReal hb) h1 h2

private theorem le_trans_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (nat_isExtReal ha) (nat_isExtReal hb) (nat_isExtReal hc) h1 h2

private theorem lt_of_le_of_lt_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h1 : a ≤ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans_nat ha hb hc h1 h2.1, fun heq => h2.2 (le_antisymm_nat hb hc h2.1 (heq ▸ h1))⟩

private theorem lt_of_lt_of_le_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c :=
  ⟨le_trans_nat ha hb hc h1.1 h2, fun heq => h1.2 (le_antisymm_nat ha hb h1.1 (heq ▸ h2))⟩

private theorem le_total_nat {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) : a ≤ᵉ b ∨ b ≤ᵉ a := by
  have h1 : a ≤ᵉ b ∨ b ≤ᵉ a := by
    refine NAT_1.sch_NatInd (fun b => a ≤ᵉ b ∨ b ≤ᵉ a) (Or.inr (NAT_1.th2 ha)) ?_ b hb
    intro k hk ih
    rcases ih with h | h
    · exact Or.inl (NAT_1.th12 ha hk one_isNatural h)
    · by_cases heq : k = a
      · rw [heq]; exact Or.inl (NAT_1.th11 ha one_isNatural)
      · right
        rcases NAT_1.th6 ha with rfl | ⟨m, hm, rfl⟩
        · exact (heq (le_antisymm_nat hk zero_isNatural h (NAT_1.th2 hk))).elim
        · have hkm : k ≤ᵉ m := (NAT_1.th13 hk hm).mp ⟨h, heq⟩
          exact (XREAL_1.th6 (nat_isReal hk) (nat_isReal hm) (nat_isReal one_isNatural)).mp hkm
  exact h1

private theorem lt_or_ge_nat {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) : a <ᵉ b ∨ b ≤ᵉ a := by
  rcases le_total_nat ha hb with h | h
  · by_cases heq : a = b
    · exact Or.inr (heq ▸ le_refl_nat ha)
    · exact Or.inl ⟨h, heq⟩
  · exact Or.inr h

private theorem add_zero_nat {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) : a +ᶜ ∅ = a := by
  rw [XCMPLX_0.add_real (nat_isReal ha) (nat_isReal zero_isNatural)]
  exact ARYTM_0.th11 (nat_isReal ha) (nat_isReal zero_isNatural) rfl

private theorem zero_add_nat {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) : ∅ +ᶜ a = a :=
  (XCMPLX_0.add_comm (nat_isComplex zero_isNatural) (nat_isComplex ha)).trans (add_zero_nat ha)

private theorem add_comm_nat {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) : a +ᶜ b = b +ᶜ a :=
  XCMPLX_0.add_comm (nat_isComplex ha) (nat_isComplex hb)

private theorem add_assoc_nat {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c) :
    a +ᶜ (b +ᶜ c) = (a +ᶜ b) +ᶜ c :=
  XCMPLX_1.th1 (nat_isComplex ha) (nat_isComplex hb) (nat_isComplex hc)

private theorem add_le_add_nat {a b c d : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (hc : ORDINAL1.isNatural c) (hd : ORDINAL1.isNatural d)
    (h1 : a ≤ᵉ b) (h2 : c ≤ᵉ d) : (a +ᶜ c) ≤ᵉ (b +ᶜ d) :=
  XREAL_1.th7 (nat_isReal ha) (nat_isReal hb) (nat_isReal hc) (nat_isReal hd) h1 h2

private theorem sub_isNatural {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (h : b ≤ᵉ a) :
    ORDINAL1.isNatural (a -ᶜ b) := by
  obtain ⟨k, hk, heq⟩ := NAT_1.th10 hb ha h
  have : a -ᶜ b = k := by
    rw [heq, add_comm_nat hb hk]
    exact (XCMPLX_1.th26 (nat_isComplex hk) (nat_isComplex hb)).symm
  rwa [this]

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

private theorem num1_eq_one : (CARD_1.num1 : TarskiSet.{u}) = FUNCT_3.one :=
  one_eq_succ_zero.symm

private theorem num_add_one {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ORDINAL1.succ n = n +ᶜ FUNCT_3.one := succ_eq_add_one hn

private theorem num2_isNat : ORDINAL1.isNatural (CARD_1.num2 : TarskiSet.{u}) :=
  (ORDINAL1.def12 _).mpr ((ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 _ (nat_mem_omega (num1_eq_one.symm ▸ one_isNatural)))
private theorem num3_isNat : ORDINAL1.isNatural (CARD_1.num3 : TarskiSet.{u}) :=
  (ORDINAL1.def12 _).mpr ((ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 _ (nat_mem_omega num2_isNat))
private theorem num4_isNat : ORDINAL1.isNatural (CARD_1.num4 : TarskiSet.{u}) :=
  (ORDINAL1.def12 _).mpr ((ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 _ (nat_mem_omega num3_isNat))
private theorem num5_isNat : ORDINAL1.isNatural (CARD_1.num5 : TarskiSet.{u}) :=
  (ORDINAL1.def12 _).mpr ((ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 _ (nat_mem_omega num4_isNat))
private theorem num6_isNat : ORDINAL1.isNatural (CARD_1.num6 : TarskiSet.{u}) :=
  (ORDINAL1.def12 _).mpr ((ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 _ (nat_mem_omega num5_isNat))
private theorem num7_isNat : ORDINAL1.isNatural (CARD_1.num7 : TarskiSet.{u}) :=
  (ORDINAL1.def12 _).mpr ((ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 _ (nat_mem_omega num6_isNat))
private theorem num8_isNat : ORDINAL1.isNatural (CARD_1.num8 : TarskiSet.{u}) :=
  (ORDINAL1.def12 _).mpr ((ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 _ (nat_mem_omega num7_isNat))
private theorem num9_isNat : ORDINAL1.isNatural (CARD_1.num9 : TarskiSet.{u}) :=
  (ORDINAL1.def12 _).mpr ((ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 _ (nat_mem_omega num8_isNat))

private theorem num2_eq : (CARD_1.num2 : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
  change ORDINAL1.succ CARD_1.num1 = _; rw [num1_eq_one, succ_eq_add_one one_isNatural]
private theorem num3_eq : (CARD_1.num3 : TarskiSet.{u}) = CARD_1.num2 +ᶜ FUNCT_3.one :=
  succ_eq_add_one num2_isNat
private theorem num4_eq : (CARD_1.num4 : TarskiSet.{u}) = CARD_1.num3 +ᶜ FUNCT_3.one :=
  succ_eq_add_one num3_isNat
private theorem num5_eq : (CARD_1.num5 : TarskiSet.{u}) = CARD_1.num4 +ᶜ FUNCT_3.one :=
  succ_eq_add_one num4_isNat
private theorem num6_eq : (CARD_1.num6 : TarskiSet.{u}) = CARD_1.num5 +ᶜ FUNCT_3.one :=
  succ_eq_add_one num5_isNat
private theorem num7_eq : (CARD_1.num7 : TarskiSet.{u}) = CARD_1.num6 +ᶜ FUNCT_3.one :=
  succ_eq_add_one num6_isNat
private theorem num8_eq : (CARD_1.num8 : TarskiSet.{u}) = CARD_1.num7 +ᶜ FUNCT_3.one :=
  succ_eq_add_one num7_isNat
private theorem num9_eq : (CARD_1.num9 : TarskiSet.{u}) = CARD_1.num8 +ᶜ FUNCT_3.one :=
  succ_eq_add_one num8_isNat

private theorem ge_one_of_ne_zero {a : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hne : a ≠ (∅ : TarskiSet.{u})) : FUNCT_3.one ≤ᵉ a := by
  rcases NAT_1.th6 ha with rfl | ⟨k, hk, rfl⟩
  · exact (hne rfl).elim
  · rw [add_comm_nat hk one_isNatural]; exact NAT_1.th11 one_isNatural hk

private theorem lt_of_add_one_le {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (h : (a +ᶜ FUNCT_3.one) ≤ᵉ b) : a <ᵉ b :=
  lt_of_lt_of_le_nat ha (NAT_1.add_isNatural ha one_isNatural) hb
    (XREAL_1.th29 (nat_isReal one_isNatural) (nat_isReal ha) zero_lt_one) h

private theorem add_one_le_of_lt {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (h : a <ᵉ b) :
    (a +ᶜ FUNCT_3.one) ≤ᵉ b := by
  rcases NAT_1.th6 hb with rfl | ⟨k, hk, rfl⟩
  · exact (h.2 (le_antisymm_nat ha zero_isNatural h.1 (NAT_1.th2 ha))).elim
  · have hak : a ≤ᵉ k := (NAT_1.th13 ha hk).mp h
    exact (XREAL_1.th6 (nat_isReal ha) (nat_isReal hk) (nat_isReal one_isNatural)).mp hak

private theorem sum_eq_zero_iff {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    a +ᶜ b = (∅ : TarskiSet.{u}) ↔ a = ∅ ∧ b = ∅ := by
  constructor
  · intro h
    have ha0 : a = ∅ := le_antisymm_nat ha zero_isNatural
      (h ▸ NAT_1.th11 ha hb) (NAT_1.th2 ha)
    subst ha0; rw [zero_add_nat hb] at h; exact ⟨rfl, h⟩
  · rintro ⟨rfl, rfl⟩; exact add_zero_nat zero_isNatural

private theorem nat_isCardinal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    CARD_1.isCardinal n :=
  CARD_1.natural_isCardinal hn

private theorem card_nat {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    CARD_1.card n = n :=
  CARD_1.card_of_cardinal (nat_isCardinal hn)

/-! ## `Seg n` (`Def1`), `Th1`–`Th10`, `Th83`, `Th53`–`Th57`, `Th60`–`Th61` -/

/-- `FINSEQ_1:def 1` — `Seg n = { k ∈ NAT | 1 ≤ k ∧ k ≤ n }`. -/
noncomputable def Seg (n : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation ORDINAL1.omega (fun k => FUNCT_3.one ≤ᵉ k ∧ k ≤ᵉ n))

theorem def1 (n k : TarskiSet.{u}) :
    k ∈ Seg n ↔ k ∈ ORDINAL1.omega ∧ FUNCT_3.one ≤ᵉ k ∧ k ≤ᵉ n :=
  Classical.choose_spec (XBOOLE_0.sch_separation ORDINAL1.omega (fun k => FUNCT_3.one ≤ᵉ k ∧ k ≤ᵉ n)) k

/-- Redefinition: `Seg n ⊆ NAT`. -/
theorem seg_subset_NAT (n : TarskiSet.{u}) : Seg n ⊆ ORDINAL1.omega :=
  fun k hk => ((def1 n k).mp hk).1

/-- `FINSEQ_1:1` — `a ∈ Seg b ↔ 1 ≤ a ∧ a ≤ b` (for natural `a`). -/
theorem th1 {a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) :
    a ∈ Seg b ↔ FUNCT_3.one ≤ᵉ a ∧ a ≤ᵉ b := by
  rw [def1]
  exact ⟨fun h => h.2, fun h => ⟨nat_mem_omega ha, h⟩⟩

/-- Cluster: `Seg 0 = ∅`. -/
theorem seg_zero : Seg (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  refine eq_of_sub ?_ XBOOLE_1.th2
  intro k hk
  have ⟨hko, h1k, hk0⟩ := (def1 ∅ k).mp hk
  have h10 : FUNCT_3.one ≤ᵉ (∅ : TarskiSet.{u}) :=
    le_trans_nat one_isNatural (mem_omega_nat hko) zero_isNatural h1k hk0
  exact (zero_lt_one.2 (le_antisymm_nat zero_isNatural one_isNatural (NAT_1.th2 one_isNatural) h10)).elim

/-- `FINSEQ_1:2` — `Seg 1 = {1} ∧ Seg 2 = {1, 2}`. -/
theorem th2 :
    Seg.{u} FUNCT_3.one = TARSKI.singleton FUNCT_3.one ∧
    Seg.{u} CARD_1.num2 = TARSKI.upair FUNCT_3.one CARD_1.num2 := by
  constructor
  · refine eq_of_sub ?_ ?_
    · intro x hx
      have ⟨hxo, h1x, hx1⟩ := (def1 FUNCT_3.one x).mp hx
      exact (TARSKI.def1 FUNCT_3.one x).mpr (le_antisymm_nat (mem_omega_nat hxo) one_isNatural hx1 h1x)
    · intro x hx
      rw [(TARSKI.def1 FUNCT_3.one x).mp hx]
      exact (th1 one_isNatural).mpr ⟨le_refl_nat one_isNatural, le_refl_nat one_isNatural⟩
  · refine eq_of_sub ?_ ?_
    · intro x hx
      have ⟨hxo, h1x, hx2⟩ := (def1 CARD_1.num2 x).mp hx
      have hxn := mem_omega_nat hxo
      rw [num2_eq] at hx2
      rcases NAT_1.th8 hxn one_isNatural hx2 with hx1 | heq
      · exact (TARSKI.def2 FUNCT_3.one CARD_1.num2 x).mpr
          (Or.inl (le_antisymm_nat hxn one_isNatural hx1 h1x))
      · exact (TARSKI.def2 FUNCT_3.one CARD_1.num2 x).mpr (Or.inr (heq.trans num2_eq.symm))
    · intro x hx
      rcases (TARSKI.def2 FUNCT_3.one CARD_1.num2 x).mp hx with rfl | rfl
      · exact (th1 one_isNatural).mpr ⟨le_refl_nat one_isNatural, num2_eq ▸ NAT_1.th11 one_isNatural one_isNatural⟩
      · exact (th1 num2_isNat).mpr ⟨num2_eq ▸ NAT_1.th11 one_isNatural one_isNatural, le_refl_nat num2_isNat⟩

/-- `FINSEQ_1:3` — `a = 0 ∨ a ∈ Seg a`. -/
theorem th3 {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) :
    a = (∅ : TarskiSet.{u}) ∨ a ∈ Seg a := by
  by_cases h0 : a = ∅
  · exact Or.inl h0
  · exact Or.inr ((th1 ha).mpr ⟨ge_one_of_ne_zero ha h0, le_refl_nat ha⟩)

/-- Cluster: `n ≠ 0 → Seg n ≠ ∅`. -/
theorem seg_nonempty {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hne : n ≠ (∅ : TarskiSet.{u})) :
    Seg n ≠ (∅ : TarskiSet.{u}) := fun h0 => by
  rcases th3 hn with h | h
  · exact hne h
  · exact (XBOOLE_0.empty_iff n).mp (h0 ▸ h)

/-- `FINSEQ_1:4` — `a + 1 ∈ Seg (a + 1)`. -/
theorem th4 {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) :
    (a +ᶜ FUNCT_3.one) ∈ Seg (a +ᶜ FUNCT_3.one) := by
  have ha1 := NAT_1.add_isNatural ha one_isNatural
  refine (th1 ha1).mpr ⟨?_, le_refl_nat ha1⟩
  rw [add_comm_nat ha one_isNatural]; exact NAT_1.th11 one_isNatural ha

/-- `FINSEQ_1:5` — `a ≤ b ↔ Seg a ⊆ Seg b`. -/
theorem th5 {a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    a ≤ᵉ b ↔ Seg a ⊆ Seg b := by
  constructor
  · intro hab k hk
    have ⟨hko, h1k, hka⟩ := (def1 a k).mp hk
    exact (def1 b k).mpr ⟨hko, h1k, le_trans_nat (mem_omega_nat hko) ha hb hka hab⟩
  · intro hsub
    rcases th3 ha with rfl | haa
    · exact NAT_1.th2 hb
    · exact ((th1 ha).mp (hsub a haa)).2

/-- `FINSEQ_1:6` — `Seg a = Seg b → a = b`. -/
theorem th6 {a b : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (h : Seg a = Seg b) : a = b :=
  le_antisymm_nat ha hb ((th5 ha hb).mpr (h ▸ fun _ x => x)) ((th5 hb ha).mpr (h.symm ▸ fun _ x => x))

/-- `FINSEQ_1:7` — `c ≤ a → Seg c = Seg a ∩ Seg c`. -/
theorem th7 {a c : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hc : ORDINAL1.isNatural c)
    (h : c ≤ᵉ a) : Seg c = Seg a ∩ Seg c :=
  (XBOOLE_1.th28 ((th5 hc ha).mp h)).symm.trans (XBOOLE_0.inter_comm (Seg c) (Seg a))

/-- `FINSEQ_1:8` — `Seg c = Seg c ∩ Seg a → c ≤ a`. -/
theorem th8 {a c : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) (hc : ORDINAL1.isNatural c)
    (h : Seg c = Seg c ∩ Seg a) : c ≤ᵉ a :=
  (th5 hc ha).mpr (fun x hx => ((XBOOLE_0.def4 (Seg c) (Seg a) x).mp (h ▸ hx)).2)

/-- `FINSEQ_1:9` — `Seg a ∪ {a + 1} = Seg (a + 1)`. -/
theorem th9 {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) :
    Seg a ∪ TARSKI.singleton (a +ᶜ FUNCT_3.one) = Seg (a +ᶜ FUNCT_3.one) := by
  have ha1 := NAT_1.add_isNatural ha one_isNatural
  refine eq_of_sub ?_ ?_
  · intro x hx
    rcases (XBOOLE_0.def3 _ _ x).mp hx with h1 | h2
    · exact (th5 ha ha1).mp (NAT_1.th11 ha one_isNatural) x h1
    · rw [(TARSKI.def1 _ x).mp h2]; exact th4 ha
  · intro x hx
    have ⟨hxo, h1x, hxa1⟩ := (def1 _ x).mp hx
    rcases NAT_1.th8 (mem_omega_nat hxo) ha hxa1 with hxa | rfl
    · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((def1 a x).mpr ⟨hxo, h1x, hxa⟩))
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))

/-- `FINSEQ_1:10` — `Seg k = Seg (k + 1) \ {k + 1}`. -/
theorem th10 {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    Seg k = Seg (k +ᶜ FUNCT_3.one) \ TARSKI.singleton (k +ᶜ FUNCT_3.one) := by
  have hk1 := NAT_1.add_isNatural hk one_isNatural
  refine eq_of_sub ?_ ?_
  · intro x hx
    refine (XBOOLE_0.def5 _ _ x).mpr ⟨(th5 hk hk1).mp (NAT_1.th11 hk one_isNatural) x hx, fun h => ?_⟩
    rw [(TARSKI.def1 _ x).mp h] at hx
    have hle := ((th1 hk1).mp hx).2
    have hlt := XREAL_1.th29 (nat_isReal one_isNatural) (nat_isReal hk) zero_lt_one
    exact hlt.2 (le_antisymm_nat hk hk1 hlt.1 hle)
  · intro x hx
    have ⟨h1, h2⟩ := (XBOOLE_0.def5 _ _ x).mp hx
    rw [← th9 hk] at h1
    rcases (XBOOLE_0.def3 _ _ x).mp h1 with h | h
    · exact h
    · exact (h2 h).elim

/-- `FINSEQ_1:60` — `i ∈ Seg n → i + m ∈ Seg (n + m)`. -/
theorem th60 {i n m : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (h : i ∈ Seg n) : (i +ᶜ m) ∈ Seg (n +ᶜ m) := by
  have ⟨h1i, hin⟩ := (th1 hi).mp h
  refine (th1 (NAT_1.add_isNatural hi hm)).mpr ⟨?_, ?_⟩
  · exact le_trans_nat one_isNatural hi (NAT_1.add_isNatural hi hm) h1i (NAT_1.th11 hi hm)
  · exact (XREAL_1.th6 (nat_isReal hi) (nat_isReal hn) (nat_isReal hm)).mp hin

/-- `FINSEQ_1:61` — `0 < i ∧ i + m ∈ Seg (n + m) → i ∈ Seg n ∧ i ∈ Seg (n + m)`. -/
theorem th61 {i n m : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (hi0 : (∅ : TarskiSet.{u}) <ᵉ i) (h : (i +ᶜ m) ∈ Seg (n +ᶜ m)) :
    i ∈ Seg n ∧ i ∈ Seg (n +ᶜ m) := by
  have h1i : FUNCT_3.one ≤ᵉ i := ge_one_of_ne_zero hi (fun h0 => hi0.2 h0.symm)
  have him : (i +ᶜ m) ≤ᵉ (n +ᶜ m) := ((th1 (NAT_1.add_isNatural hi hm)).mp h).2
  have hin : i ≤ᵉ n := (XREAL_1.th6 (nat_isReal hi) (nat_isReal hn) (nat_isReal hm)).mpr him
  exact ⟨(th1 hi).mpr ⟨h1i, hin⟩,
    (th1 hi).mpr ⟨h1i, le_trans_nat hi hn (NAT_1.add_isNatural hn hm) hin (NAT_1.th11 hn hm)⟩⟩

/-- `FINSEQ_1:83` — `Seg n = (n + 1) \ {0}`. -/
theorem th83 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    Seg n = (n +ᶜ FUNCT_3.one) \ TARSKI.singleton (∅ : TarskiSet.{u}) := by
  have hn1 := NAT_1.add_isNatural hn one_isNatural
  have hax := AXIOMS.th4 hn1
  refine eq_of_sub ?_ ?_
  · intro x hx
    have ⟨hxo, h1x, hxn⟩ := (def1 n x).mp hx
    have hxn_nat := mem_omega_nat hxo
    have hxlt : x <ᵉ (n +ᶜ FUNCT_3.one) := (NAT_1.th13 hxn_nat hn).mpr hxn
    have hx_in : x ∈ (n +ᶜ FUNCT_3.one) := by
      rw [hax]; exact (AXIOMS.sep_iff _ _ _).mpr ⟨hxo, hxlt⟩
    refine (XBOOLE_0.def5 _ _ x).mpr ⟨hx_in, fun h0 => ?_⟩
    rw [(TARSKI.def1 ∅ x).mp h0] at h1x
    exact zero_lt_one.2 (le_antisymm_nat zero_isNatural one_isNatural (NAT_1.th2 one_isNatural) h1x)
  · intro x hx
    have ⟨hx1, hxne⟩ := (XBOOLE_0.def5 _ _ x).mp hx
    rw [hax] at hx1
    have ⟨hxo, hxlt⟩ := (AXIOMS.sep_iff _ _ _).mp hx1
    have hxn_nat := mem_omega_nat hxo
    have hne : x ≠ ∅ := fun h0 => hxne ((TARSKI.def1 ∅ x).mpr h0)
    exact (def1 n x).mpr ⟨hxo, ge_one_of_ne_zero hxn_nat hne, (NAT_1.th13 hxn_nat hn).mp hxlt⟩

/-- `FINSEQ_1:54` — `Seg n, n are_equipotent`. -/
theorem th54 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    TARSKI.are_equipotent (Seg n) n := by
  -- Bijection f : n → Seg n given by k ↦ k + 1
  obtain ⟨f, hfun, hdom, hval⟩ := FUNCT_1.sch_Lambda n (fun k => k +ᶜ FUNCT_3.one)
  have hn_ax := AXIOMS.th4 hn
  have h11 : FUNCT_1.isOneToOne f := by
    intro x1 x2 hx1 hx2 heq
    have hx1n : x1 ∈ n := hdom ▸ hx1
    have hx2n : x2 ∈ n := hdom ▸ hx2
    rw [hval x1 hx1n, hval x2 hx2n] at heq
    rw [hn_ax] at hx1n hx2n
    have hx1_nat := mem_omega_nat ((AXIOMS.sep_iff _ _ _).mp hx1n).1
    have hx2_nat := mem_omega_nat ((AXIOMS.sep_iff _ _ _).mp hx2n).1
    exact XCMPLX_1.th2 (nat_isComplex hx1_nat) (nat_isComplex hx2_nat) (nat_isComplex one_isNatural) heq
  have hrng : RELAT_1.rng f = Seg n := by
    refine eq_of_sub ?_ ?_
    · intro y hy
      obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hy
      have hxn : x ∈ n := hdom ▸ hxd
      rw [hval x hxn]
      rw [hn_ax] at hxn
      have ⟨hxo, hxlt⟩ := (AXIOMS.sep_iff _ _ _).mp hxn
      have hx_nat := mem_omega_nat hxo
      have hx1_nat := NAT_1.add_isNatural hx_nat one_isNatural
      refine (th1 hx1_nat).mpr ⟨?_, add_one_le_of_lt hx_nat hn hxlt⟩
      rw [add_comm_nat hx_nat one_isNatural]; exact NAT_1.th11 one_isNatural hx_nat
    · intro y hy
      have ⟨hyo, h1y, hyn⟩ := (def1 n y).mp hy
      have hy_nat := mem_omega_nat hyo
      have hne : y ≠ ∅ := fun h0 => zero_lt_one.2 (le_antisymm_nat zero_isNatural one_isNatural (NAT_1.th2 one_isNatural) (h0 ▸ h1y))
      rcases NAT_1.th6 hy_nat with h0 | ⟨k, hk, rfl⟩
      · exact (hne h0).elim
      · have hkn : k ∈ n := by
          rw [hn_ax]; exact (AXIOMS.sep_iff _ _ _).mpr ⟨nat_mem_omega hk, lt_of_add_one_le hk hn hyn⟩
        rw [← hval k hkn]
        exact (FUNCT_1.def3 hfun.2).mpr ⟨k, hdom.symm ▸ hkn, rfl⟩
  have hneq : TARSKI.are_equipotent n (Seg n) :=
    (WELLORD2.are_equipotent_fun n (Seg n)).mpr ⟨f, hfun, h11, hdom, hrng⟩
  exact WELLORD2.are_equipotent_symm hneq

/-- `FINSEQ_1:55` — `card (Seg n) = card n`. -/
theorem th55 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    CARD_1.card (Seg n) = CARD_1.card n :=
  (CARD_1.th5 (Seg n) n).mp (th54 hn)

/-- `FINSEQ_1:57` — `card (Seg n) = n`. -/
theorem th57 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    CARD_1.card (Seg n) = n :=
  (th55 hn).trans (card_nat hn)

/-- Cluster: `Seg n` is finite. -/
theorem seg_isFinite {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSET_1.isFinite (Seg n) := by
  obtain ⟨f, hfun, _, hdom, hrng⟩ := (WELLORD2.are_equipotent_fun n (Seg n)).mp (WELLORD2.are_equipotent_symm (th54 hn))
  exact (FINSET_1.def1 (Seg n)).mpr ⟨f, hfun, hrng, hdom.symm ▸ hn⟩

/-- Cluster: `Seg n` is `n`-element. -/
theorem seg_isNElement {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    CARD_1.isNElement n (Seg n) :=
  th57 hn

/-- `FINSEQ_1:53` — `Seg n, Seg m are_equipotent → n = m`. -/
theorem th53 {n m : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (h : TARSKI.are_equipotent (Seg n) (Seg m)) : n = m := by
  have h1 := (CARD_1.th5 (Seg n) (Seg m)).mp h
  rwa [th57 hn, th57 hm] at h1

/-- `FINSEQ_1:56` — `X is finite → ∃ n : Nat, X, Seg n are_equipotent`. -/
theorem th56 {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X) :
    ∃ n : TarskiSet.{u}, ORDINAL1.isNatural n ∧ TARSKI.are_equipotent X (Seg n) := by
  obtain ⟨p, hpfun, hprng, hpdom⟩ := (FINSET_1.def1 X).mp hX
  have hcard_le : CARD_1.card X ⊆ CARD_1.card (RELAT_1.dom p) :=
    (CARD_1.th12 X (RELAT_1.dom p)).mpr ⟨p, hpfun, rfl, hprng ▸ fun _ z => z⟩
  rw [card_nat hpdom] at hcard_le
  have hcard_nat : ORDINAL1.isNatural (CARD_1.card X) := by
    have hc_ord : ORDINAL1.isOrdinal (CARD_1.card X) := CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X)
    rcases ORDINAL1.th14 hc_ord (ORDINAL1.natural_isOrdinal hpdom) with hlt | heq | hgt
    · exact mem_omega_nat (ORDINAL1.th10 ORDINAL1.def11.1.1 hlt (nat_mem_omega hpdom))
    · rwa [heq]
    · exact (ORDINAL1.not_mem_self _ (hcard_le _ hgt)).elim
  exact ⟨CARD_1.card X, hcard_nat,
    WELLORD2.th15 (CARD_1.def2 X) (WELLORD2.are_equipotent_symm (th54 hcard_nat))⟩

/-! ## `FinSequence`, `len`, `Th11`–`Th20`, `SeqEx`, `SeqLambda` -/

/-- `FINSEQ_1:def 2` — `IT is FinSequence-like ↔ ∃ n : Nat, dom IT = Seg n`. -/
def isFinSequenceLike (IT : TarskiSet.{u}) : Prop :=
  ∃ n : TarskiSet.{u}, ORDINAL1.isNatural n ∧ RELAT_1.dom IT = Seg n

theorem def2 (IT : TarskiSet.{u}) :
    isFinSequenceLike IT ↔ ∃ n : TarskiSet.{u}, ORDINAL1.isNatural n ∧ RELAT_1.dom IT = Seg n :=
  Iff.rfl

/-- Cluster: empty relation is `FinSequence-like`. -/
theorem empty_isFinSequenceLike : isFinSequenceLike (∅ : TarskiSet.{u}) :=
  ⟨∅, zero_isNatural, by rw [RELAT_1.th38.1, seg_zero]⟩

/-- Mizar mode `FinSequence` (`FINSEQ_1`): a `FinSequence-like Function`. -/
def isFinSequence (p : TarskiSet.{u}) : Prop :=
  FUNCT_1.isFunction p ∧ isFinSequenceLike p

theorem empty_isFinSequence : isFinSequence (∅ : TarskiSet.{u}) :=
  ⟨FUNCT_1.empty_isFunction, empty_isFinSequenceLike⟩

/-- Cluster: every `FinSequence` is finite. -/
theorem finSequence_isFinite {p : TarskiSet.{u}} (hp : isFinSequence p) :
    FINSET_1.isFinite p := by
  obtain ⟨n, hn, hdom⟩ := hp.2
  have hc : CARD_1.card p = n := by rw [CARD_1.th62 hp.1, hdom, th57 hn]
  have heq : TARSKI.are_equipotent p n := hc ▸ CARD_1.def2 p
  obtain ⟨f, hfun, _, hfd, hfr⟩ := (WELLORD2.are_equipotent_fun n p).mp (WELLORD2.are_equipotent_symm heq)
  exact (FINSET_1.def1 p).mpr ⟨f, hfun, hfr, hfd.symm ▸ hn⟩

/-- `FINSEQ_1:def 3` — `len p`: the unique natural number `n` with `Seg n = dom p` (equals `card p`). -/
noncomputable def len (p : TarskiSet.{u}) : TarskiSet.{u} := CARD_1.card p

theorem len_isNatural {p : TarskiSet.{u}} (hp : isFinSequence p) :
    ORDINAL1.isNatural (len p) := by
  obtain ⟨n, hn, hdom⟩ := hp.2
  have hc : len p = n := by show CARD_1.card p = n; rw [CARD_1.th62 hp.1, hdom, th57 hn]
  rwa [hc]

theorem def3 {p : TarskiSet.{u}} (hp : isFinSequence p) :
    Seg (len p) = RELAT_1.dom p := by
  obtain ⟨n, hn, hdom⟩ := hp.2
  have hc : len p = n := by show CARD_1.card p = n; rw [CARD_1.th62 hp.1, hdom, th57 hn]
  rw [hc, hdom]

theorem len_eq_of_dom {p n : TarskiSet.{u}} (hp : isFinSequence p) (hn : ORDINAL1.isNatural n)
    (hdom : RELAT_1.dom p = Seg n) : len p = n :=
  th6 (len_isNatural hp) hn ((def3 hp).trans hdom)

theorem len_empty : len (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  CARD_1.th27

theorem dom_subset_NAT {p : TarskiSet.{u}} (hp : isFinSequence p) :
    RELAT_1.dom p ⊆ ORDINAL1.omega := by
  rw [← def3 hp]; exact seg_subset_NAT (len p)

/-- `FINSEQ_1:11` — `(∃ k : Nat, dom f ⊆ Seg k) → ∃ p : FinSequence, f ⊆ p`. -/
theorem th11 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (h : ∃ k : TarskiSet.{u}, ORDINAL1.isNatural k ∧ RELAT_1.dom f ⊆ Seg k) :
    ∃ p : TarskiSet.{u}, isFinSequence p ∧ f ⊆ p := by
  obtain ⟨k, hk, hsub⟩ := h
  have := Classical.propDecidable
  obtain ⟨p, hpfun, hpdom, hpval⟩ :=
    FUNCT_1.sch_Lambda (Seg k) (fun x => if x ∈ RELAT_1.dom f then FUNCT_1.apply f x else ∅)
  refine ⟨p, ⟨hpfun, k, hk, hpdom⟩, ?_⟩
  intro z hz
  obtain ⟨x, y, rfl⟩ := hf.1 z hz
  have hxd : x ∈ RELAT_1.dom f := (RELAT_1.dom_iff f x).mpr ⟨y, hz⟩
  have hxk : x ∈ Seg k := hsub x hxd
  have hy : y = FUNCT_1.apply f x := ((FUNCT_1.th1 hf.2).mp hz).2
  have hpv : FUNCT_1.apply p x = y := by rw [hpval x hxk, ite_eq_left hxd, ← hy]
  rw [← hpv]
  exact FUNCT_1.def2.1 (hpdom.symm ▸ hxk)

/-- `FINSEQ_1:sch 1` (`SeqEx`) — Existence of a finite sequence of length `A` satisfying `P[k, p.k]`. -/
theorem sch_SeqEx {A : TarskiSet.{u}} (hA : ORDINAL1.isNatural A)
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hP : ∀ k, k ∈ Seg A → ∃ x, P k x) :
    ∃ p : TarskiSet.{u}, isFinSequence p ∧ RELAT_1.dom p = Seg A ∧
      ∀ k, k ∈ Seg A → P k (FUNCT_1.apply p k) := by
  have := Classical.propDecidable
  obtain ⟨p, hfun, hdom, hval⟩ :=
    FUNCT_1.sch_Lambda (Seg A) (fun k => if h : k ∈ Seg A then Classical.choose (hP k h) else ∅)
  refine ⟨p, ⟨hfun, A, hA, hdom⟩, hdom, fun k hk => ?_⟩
  rw [hval k hk, dite_eq_left hk]
  exact Classical.choose_spec (hP k hk)

/-- `FINSEQ_1:sch 2` (`SeqLambda`) — Lambda construction of a finite sequence of length `A`. -/
theorem sch_SeqLambda {A : TarskiSet.{u}} (hA : ORDINAL1.isNatural A)
    (F : TarskiSet.{u} → TarskiSet.{u}) :
    ∃ p : TarskiSet.{u}, isFinSequence p ∧ len p = A ∧
      ∀ k, k ∈ RELAT_1.dom p → FUNCT_1.apply p k = F k := by
  obtain ⟨p, hfun, hdom, hval⟩ := FUNCT_1.sch_Lambda (Seg A) F
  have hp : isFinSequence p := ⟨hfun, A, hA, hdom⟩
  exact ⟨p, hp, len_eq_of_dom hp hA hdom, fun k hk => hval k (hdom ▸ hk)⟩

/-- `FINSEQ_1:12` — `z ∈ p → ∃ k : Nat, k ∈ dom p ∧ z = [k, p.k]`. -/
theorem th12 {p z : TarskiSet.{u}} (hp : isFinSequence p) (hz : z ∈ p) :
    ∃ k : TarskiSet.{u}, ORDINAL1.isNatural k ∧ k ∈ RELAT_1.dom p ∧ z = TARSKI.pair k (FUNCT_1.apply p k) := by
  obtain ⟨k, y, rfl⟩ := hp.1.1 z hz
  have hkd : k ∈ RELAT_1.dom p := (RELAT_1.dom_iff p k).mpr ⟨y, hz⟩
  have hy : y = FUNCT_1.apply p k := ((FUNCT_1.th1 hp.1.2).mp hz).2
  exact ⟨k, mem_omega_nat (dom_subset_NAT hp k hkd), hkd, hy ▸ rfl⟩

/-- `FINSEQ_1:13` — Extensionality of finite sequences by domain. -/
theorem th13 {p q : TarskiSet.{u}} (hp : isFinSequence p) (hq : isFinSequence q)
    (hdom : RELAT_1.dom p = RELAT_1.dom q)
    (hval : ∀ k, ORDINAL1.isNatural k → k ∈ RELAT_1.dom p → FUNCT_1.apply p k = FUNCT_1.apply q k) :
    p = q :=
  FUNCT_1.th2 hp.1 hq.1 hdom (fun k hk => hval k (mem_omega_nat (dom_subset_NAT hp k hk)) hk)

/-- `FINSEQ_1:14` — Extensionality of finite sequences by length. -/
theorem th14 {p q : TarskiSet.{u}} (hp : isFinSequence p) (hq : isFinSequence q)
    (hlen : len p = len q)
    (hval : ∀ k, ORDINAL1.isNatural k → FUNCT_3.one ≤ᵉ k → k ≤ᵉ len p →
      FUNCT_1.apply p k = FUNCT_1.apply q k) :
    p = q := by
  refine th13 hp hq ((def3 hp).symm.trans (hlen ▸ def3 hq)) fun k hk hkd => ?_
  have ⟨h1k, hkl⟩ := (th1 hk).mp ((def3 hp).symm ▸ hkd)
  exact hval k hk h1k hkl

/-- `FINSEQ_1:15` — `p | Seg a` is a `FinSequence`. -/
theorem th15 {p a : TarskiSet.{u}} (hp : isFinSequence p) (ha : ORDINAL1.isNatural a) :
    isFinSequence (RELAT_1.restrict p (Seg a)) := by
  refine ⟨FUNCT_1.restrict_isFunction hp.1, ?_⟩
  have hdom : RELAT_1.dom (RELAT_1.restrict p (Seg a)) = Seg (len p) ∩ Seg a := by
    rw [RELAT_1.th61, def3 hp]
  rcases le_total_nat ha (len_isNatural hp) with h | h
  · exact ⟨a, ha, hdom.trans (th7 (len_isNatural hp) ha h).symm⟩
  · exact ⟨len p, len_isNatural hp, hdom.trans
      ((XBOOLE_0.inter_comm _ _).trans (th7 ha (len_isNatural hp) h).symm)⟩

/-- `FINSEQ_1:16` — `rng p ⊆ dom f → f * p` (`comp p f`) is a `FinSequence`. -/
theorem th16 {p f : TarskiSet.{u}} (hp : isFinSequence p) (hf : FUNCT_1.isFunction f)
    (hrng : RELAT_1.rng p ⊆ RELAT_1.dom f) :
    isFinSequence (RELAT_1.comp p f) := by
  refine ⟨FUNCT_1.comp_isFunction hp.1 hf, len p, len_isNatural hp, ?_⟩
  rw [RELAT_1.th27 hrng, def3 hp]

/-- `FINSEQ_1:17` — `a ≤ len p ∧ q = p | Seg a → len q = a ∧ dom q = Seg a`. -/
theorem th17 {p q a : TarskiSet.{u}} (hp : isFinSequence p) (ha : ORDINAL1.isNatural a)
    (hle : a ≤ᵉ len p) (hq : q = RELAT_1.restrict p (Seg a)) :
    len q = a ∧ RELAT_1.dom q = Seg a := by
  subst hq
  have hdom : RELAT_1.dom (RELAT_1.restrict p (Seg a)) = Seg a := by
    rw [RELAT_1.th61, ← def3 hp]
    exact (th7 (len_isNatural hp) ha hle).symm
  exact ⟨len_eq_of_dom (th15 hp ha) ha hdom, hdom⟩

/-- `FINSEQ_1:def 4` — Mizar mode `FinSequence of D`. -/
def isFinSequenceOf (D p : TarskiSet.{u}) : Prop :=
  isFinSequence p ∧ RELAT_1.rng p ⊆ D

theorem def4 (D p : TarskiSet.{u}) :
    isFinSequenceOf D p ↔ isFinSequence p ∧ RELAT_1.rng p ⊆ D := Iff.rfl

/-- `FINSEQ_1:18` — `p : FinSequence of D → p | Seg a : FinSequence of D`. -/
theorem th18 {D p a : TarskiSet.{u}} (hp : isFinSequenceOf D p) (ha : ORDINAL1.isNatural a) :
    isFinSequenceOf D (RELAT_1.restrict p (Seg a)) :=
  ⟨th15 hp.1 ha, fun y hy => hp.2 y (RELAT_1.th70 y hy)⟩

/-- `FINSEQ_1:19` — For non-empty `D` and `a : Nat`, there exists `p : FinSequence of D` with `len p = a`. -/
theorem th19 {D a : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u})) (ha : ORDINAL1.isNatural a) :
    ∃ p : TarskiSet.{u}, isFinSequenceOf D p ∧ len p = a := by
  obtain ⟨d, hd⟩ := XBOOLE_0.th7 hD
  obtain ⟨p, hp, hlen, hval⟩ := sch_SeqLambda ha (fun _ => d)
  refine ⟨p, ⟨hp, fun y hy => ?_⟩, hlen⟩
  obtain ⟨k, hkd, rfl⟩ := (FUNCT_1.def3 hp.1.2).mp hy
  rw [hval k hkd]; exact hd

/-- `FINSEQ_1:20` — `p ≠ ∅ ↔ 1 ≤ len p`. -/
theorem th20 {p : TarskiSet.{u}} (hp : isFinSequence p) :
    p ≠ (∅ : TarskiSet.{u}) ↔ FUNCT_3.one ≤ᵉ len p := by
  constructor
  · intro hne
    have hlen0 : len p ≠ ∅ := by
      intro h0
      have hd : RELAT_1.dom p = ∅ := (def3 hp).symm.trans (h0 ▸ seg_zero)
      exact hne (RELAT_1.th41 hp.1.1 (Or.inl hd))
    exact ge_one_of_ne_zero (len_isNatural hp) hlen0
  · intro h1 h0
    subst h0
    rw [len_empty] at h1
    exact zero_lt_one.2 (le_antisymm_nat zero_isNatural one_isNatural (NAT_1.th2 one_isNatural) h1)

/-! ## `<*x*>`, `<*>D`, `p ^ q` (`Def5`–`Def10`), `Th21`–`Th49`, `IndSeq`, `D*` -/

/-- `FINSEQ_1:def 5` — `<*x*> = { [1, x] }`. -/
noncomputable def singletonSeq (x : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.singleton (TARSKI.pair FUNCT_3.one x)

/-- `FINSEQ_1:def 6` — `<*>D = ∅`. -/
noncomputable def emptySeq (_D : TarskiSet.{u}) : TarskiSet.{u} := (∅ : TarskiSet.{u})

theorem emptySeq_isFinSequenceOf (D : TarskiSet.{u}) : isFinSequenceOf D (emptySeq D) :=
  ⟨empty_isFinSequence, by rw [emptySeq, RELAT_1.th38.2]; exact XBOOLE_1.th2⟩

theorem singletonSeq_isFinSequence (x : TarskiSet.{u}) : isFinSequence (singletonSeq x) := by
  have hrel : RELAT_1.isRelation (singletonSeq x) := fun z hz =>
    ⟨FUNCT_3.one, x, (TARSKI.def1 _ z).mp hz⟩
  have hfl : FUNCT_1.isFunctionLike (singletonSeq x) := fun a y1 y2 h1 h2 => by
    have e1 := (TARSKI.def1 _ _).mp h1
    have e2 := (TARSKI.def1 _ _).mp h2
    exact ((XTUPLE_0.th1 e1).2).trans ((XTUPLE_0.th1 e2).2).symm
  have hdom : RELAT_1.dom (singletonSeq x) = Seg FUNCT_3.one := by
    rw [th2.1]
    refine eq_of_sub ?_ ?_
    · intro a ha
      obtain ⟨y, hy⟩ := (RELAT_1.dom_iff _ a).mp ha
      exact (TARSKI.def1 _ a).mpr (XTUPLE_0.th1 ((TARSKI.def1 _ _).mp hy)).1
    · intro a ha
      rw [(TARSKI.def1 _ a).mp ha]
      exact (RELAT_1.dom_iff _ _).mpr ⟨x, (TARSKI.def1 _ _).mpr rfl⟩
  exact ⟨⟨hrel, hfl⟩, FUNCT_3.one, one_isNatural, hdom⟩

/-- `FINSEQ_1:def 8` — `dom <*x*> = Seg 1 ∧ <*x*>.1 = x`. -/
theorem def8 (x : TarskiSet.{u}) :
    RELAT_1.dom (singletonSeq x) = Seg FUNCT_3.one ∧
    FUNCT_1.apply (singletonSeq x) FUNCT_3.one = x := by
  have hdom : RELAT_1.dom (singletonSeq x) = Seg FUNCT_3.one := by
    rw [th2.1]
    refine eq_of_sub ?_ ?_
    · intro a ha
      obtain ⟨y, hy⟩ := (RELAT_1.dom_iff _ a).mp ha
      exact (TARSKI.def1 _ a).mpr (XTUPLE_0.th1 ((TARSKI.def1 _ _).mp hy)).1
    · intro a ha
      rw [(TARSKI.def1 _ a).mp ha]
      exact (RELAT_1.dom_iff _ _).mpr ⟨x, (TARSKI.def1 _ _).mpr rfl⟩
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (singletonSeq x) := by
    rw [hdom, th2.1]; exact (TARSKI.def1 _ _).mpr rfl
  have hmem : TARSKI.pair FUNCT_3.one x ∈ singletonSeq x := (TARSKI.def1 _ _).mpr rfl
  exact ⟨hdom, ((FUNCT_1.th1 (singletonSeq_isFinSequence x).1.2).mp hmem).2.symm⟩

theorem len_singletonSeq (x : TarskiSet.{u}) : len (singletonSeq x) = FUNCT_3.one :=
  len_eq_of_dom (singletonSeq_isFinSequence x) one_isNatural (def8 x).1

theorem singletonSeq_nonempty (x : TarskiSet.{u}) : singletonSeq x ≠ (∅ : TarskiSet.{u}) := by
  intro h0
  have hmem : TARSKI.pair FUNCT_3.one x ∈ singletonSeq x := (TARSKI.def1 _ _).mpr rfl
  exact (XBOOLE_0.empty_iff _).mp (h0 ▸ hmem)

theorem concat_exists {p q : TarskiSet.{u}}
    (hp : isFinSequence p) (hq : isFinSequence q) :
    ∃ r : TarskiSet.{u}, isFinSequence r ∧
      RELAT_1.dom r = Seg (len p +ᶜ len q) ∧
      (∀ k, k ∈ RELAT_1.dom p → FUNCT_1.apply r k = FUNCT_1.apply p k) ∧
      (∀ k, k ∈ RELAT_1.dom q → FUNCT_1.apply r (len p +ᶜ k) = FUNCT_1.apply q k) := by
  have hlen := NAT_1.add_isNatural (len_isNatural hp) (len_isNatural hq)
  have := Classical.propDecidable
  let F : TarskiSet.{u} → TarskiSet.{u} := fun k =>
    if k ∈ RELAT_1.dom p then FUNCT_1.apply p k else FUNCT_1.apply q (k -ᶜ len p)
  obtain ⟨r, hr, hrlen, hrval⟩ := sch_SeqLambda hlen F
  have hrdom : RELAT_1.dom r = Seg (len p +ᶜ len q) := (def3 hr).symm.trans (hrlen ▸ rfl)
  refine ⟨r, hr, hrdom, ?_, ?_⟩
  · intro k hkp
    have hk_in : k ∈ RELAT_1.dom r := by
      rw [hrdom]
      exact (th5 (len_isNatural hp) hlen).mp (NAT_1.th11 (len_isNatural hp) (len_isNatural hq)) k
        ((def3 hp).symm ▸ hkp)
    rw [hrval k hk_in]; exact ite_eq_left hkp
  · intro k hkq
    have hk_nat := mem_omega_nat (dom_subset_NAT hq k hkq)
    have ⟨h1k, hklq⟩ := (th1 hk_nat).mp ((def3 hq).symm ▸ hkq)
    have hpk_nat := NAT_1.add_isNatural (len_isNatural hp) hk_nat
    have hpk_in : (len p +ᶜ k) ∈ RELAT_1.dom r := by
      rw [hrdom, add_comm_nat (len_isNatural hp) hk_nat, add_comm_nat (len_isNatural hp) (len_isNatural hq)]
      exact th60 hk_nat (len_isNatural hq) (len_isNatural hp) ((def3 hq).symm ▸ hkq)
    have hnot : (len p +ᶜ k) ∉ RELAT_1.dom p := by
      intro hmem
      have hle := ((th1 hpk_nat).mp ((def3 hp).symm ▸ hmem)).2
      have hlt : len p <ᵉ (len p +ᶜ k) :=
        XREAL_1.th29 (nat_isReal hk_nat) (nat_isReal (len_isNatural hp))
          (lt_of_lt_of_le_nat zero_isNatural one_isNatural hk_nat zero_lt_one h1k)
      exact hlt.2 (le_antisymm_nat (len_isNatural hp) hpk_nat hlt.1 hle)
    rw [hrval _ hpk_in]
    dsimp only [F]
    rw [ite_eq_right hnot, add_comm_nat (len_isNatural hp) hk_nat,
      ← XCMPLX_1.th26 (nat_isComplex hk_nat) (nat_isComplex (len_isNatural hp))]

/-- `FINSEQ_1:def 7` — Concatenation `p ^ q` of finite sequences. -/
noncomputable def concat (p q : TarskiSet.{u}) : TarskiSet.{u} :=
  have := Classical.propDecidable
  if h : isFinSequence p ∧ isFinSequence q
  then Classical.choose (concat_exists h.1 h.2)
  else ∅

local infixl:65 " ^ᶠ " => concat

theorem concat_isFinSequence {p q : TarskiSet.{u}}
    (hp : isFinSequence p) (hq : isFinSequence q) :
    isFinSequence (p ^ᶠ q) := by
  unfold concat; rw [dite_eq_left ⟨hp, hq⟩]
  exact (Classical.choose_spec (concat_exists hp hq)).1

theorem def7 {p q : TarskiSet.{u}} (hp : isFinSequence p) (hq : isFinSequence q) :
    RELAT_1.dom (p ^ᶠ q) = Seg (len p +ᶜ len q) ∧
    (∀ k, k ∈ RELAT_1.dom p → FUNCT_1.apply (p ^ᶠ q) k = FUNCT_1.apply p k) ∧
    (∀ k, k ∈ RELAT_1.dom q → FUNCT_1.apply (p ^ᶠ q) (len p +ᶜ k) = FUNCT_1.apply q k) := by
  unfold concat; rw [dite_eq_left ⟨hp, hq⟩]
  exact (Classical.choose_spec (concat_exists hp hq)).2

/-- `FINSEQ_1:21` — `p = (p ^ q) | dom p`. -/
theorem th21 {p q : TarskiSet.{u}} (hp : isFinSequence p) (hq : isFinSequence q) :
    p = RELAT_1.restrict (p ^ᶠ q) (RELAT_1.dom p) := by
  have h7 := def7 hp hq
  have hpq := concat_isFinSequence hp hq
  have hsub : RELAT_1.dom p ⊆ RELAT_1.dom (p ^ᶠ q) := by
    rw [h7.1, ← def3 hp]
    exact (th5 (len_isNatural hp) (NAT_1.add_isNatural (len_isNatural hp) (len_isNatural hq))).mp
      (NAT_1.th11 (len_isNatural hp) (len_isNatural hq))
  have hdom : RELAT_1.dom (RELAT_1.restrict (p ^ᶠ q) (RELAT_1.dom p)) = RELAT_1.dom p :=
    RELAT_1.th62 hsub
  refine FUNCT_1.th2 hp.1 (FUNCT_1.restrict_isFunction hpq.1) hdom.symm fun k hk => ?_
  rw [FUNCT_1.th47 hpq.1.2 (hdom.symm ▸ hk), h7.2.1 k hk]

/-- `FINSEQ_1:22` — `len (p ^ q) = len p + len q`. -/
theorem th22 {p q : TarskiSet.{u}} (hp : isFinSequence p) (hq : isFinSequence q) :
    len (p ^ᶠ q) = len p +ᶜ len q :=
  len_eq_of_dom (concat_isFinSequence hp hq)
    (NAT_1.add_isNatural (len_isNatural hp) (len_isNatural hq)) (def7 hp hq).1

/-- `FINSEQ_1:23` — `len p + 1 ≤ k ∧ k ≤ len p + len q → (p ^ q).k = q.(k - len p)`. -/
theorem th23 {p q k : TarskiSet.{u}} (hp : isFinSequence p) (hq : isFinSequence q)
    (hk : ORDINAL1.isNatural k) (h1 : (len p +ᶜ FUNCT_3.one) ≤ᵉ k) (h2 : k ≤ᵉ (len p +ᶜ len q)) :
    FUNCT_1.apply (p ^ᶠ q) k = FUNCT_1.apply q (k -ᶜ len p) := by
  have hlp := len_isNatural hp
  have hlq := len_isNatural hq
  have hle_p : len p ≤ᵉ k :=
    le_trans_nat hlp (NAT_1.add_isNatural hlp one_isNatural) hk (NAT_1.th11 hlp one_isNatural) h1
  have hm_nat : ORDINAL1.isNatural (k -ᶜ len p) := sub_isNatural hk hlp hle_p
  have h1m : FUNCT_3.one ≤ᵉ (k -ᶜ len p) := by
    rw [add_comm_nat hlp one_isNatural] at h1
    exact (XREAL_1.th19 (nat_isReal one_isNatural) (nat_isReal hlp) (nat_isReal hk)).mp h1
  have hmlq : (k -ᶜ len p) ≤ᵉ len q :=
    (XREAL_1.th20 (nat_isReal hk) (nat_isReal hlp) (nat_isReal hlq)).mp h2
  have hmd : (k -ᶜ len p) ∈ RELAT_1.dom q := (def3 hq) ▸ (th1 hm_nat).mpr ⟨h1m, hmlq⟩
  have hsum : len p +ᶜ (k -ᶜ len p) = k := by
    rw [add_comm_nat hlp hm_nat]
    exact (XCMPLX_1.th27 (nat_isComplex hk) (nat_isComplex hlp)).symm
  have h := (def7 hp hq).2.2 (k -ᶜ len p) hmd
  rwa [hsum] at h

/-- `FINSEQ_1:24` — `len p < k ∧ k ≤ len (p ^ q) → (p ^ q).k = q.(k - len p)`. -/
theorem th24 {p q k : TarskiSet.{u}} (hp : isFinSequence p) (hq : isFinSequence q)
    (hk : ORDINAL1.isNatural k) (h1 : len p <ᵉ k) (h2 : k ≤ᵉ len (p ^ᶠ q)) :
    FUNCT_1.apply (p ^ᶠ q) k = FUNCT_1.apply q (k -ᶜ len p) :=
  th23 hp hq hk (add_one_le_of_lt (len_isNatural hp) hk h1) (th22 hp hq ▸ h2)

/-- `FINSEQ_1:25` — `k ∈ dom (p ^ q) → k ∈ dom p ∨ ∃ n : Nat, n ∈ dom q ∧ k = len p + n`. -/
theorem th25 {p q k : TarskiSet.{u}} (hp : isFinSequence p) (hq : isFinSequence q)
    (hk : ORDINAL1.isNatural k) (hkd : k ∈ RELAT_1.dom (p ^ᶠ q)) :
    k ∈ RELAT_1.dom p ∨ ∃ n : TarskiSet.{u}, ORDINAL1.isNatural n ∧ n ∈ RELAT_1.dom q ∧ k = len p +ᶜ n := by
  have hlp := len_isNatural hp
  have hlq := len_isNatural hq
  have ⟨h1k, hkpq⟩ := (th1 hk).mp ((def7 hp hq).1 ▸ hkd)
  rcases le_total_nat hk hlp with h | h
  · exact Or.inl ((def3 hp) ▸ (th1 hk).mpr ⟨h1k, h⟩)
  · by_cases heq : k = len p
    · exact Or.inl ((def3 hp) ▸ (th1 hk).mpr ⟨h1k, heq ▸ le_refl_nat hk⟩)
    · right
      have hlt : len p <ᵉ k := ⟨h, fun e => heq e.symm⟩
      have hn_nat := sub_isNatural hk hlp h
      have h1n : FUNCT_3.one ≤ᵉ (k -ᶜ len p) := by
        have h1' := add_one_le_of_lt hlp hk hlt
        rw [add_comm_nat hlp one_isNatural] at h1'
        exact (XREAL_1.th19 (nat_isReal one_isNatural) (nat_isReal hlp) (nat_isReal hk)).mp h1'
      have hnlq : (k -ᶜ len p) ≤ᵉ len q :=
        (XREAL_1.th20 (nat_isReal hk) (nat_isReal hlp) (nat_isReal hlq)).mp hkpq
      refine ⟨k -ᶜ len p, hn_nat, (def3 hq) ▸ (th1 hn_nat).mpr ⟨h1n, hnlq⟩, ?_⟩
      rw [add_comm_nat hlp hn_nat]
      exact XCMPLX_1.th27 (nat_isComplex hk) (nat_isComplex hlp)

/-- `FINSEQ_1:26` — `dom p ⊆ dom (p ^ q)`. -/
theorem th26 {p q : TarskiSet.{u}} (hp : isFinSequence p) (hq : isFinSequence q) :
    RELAT_1.dom p ⊆ RELAT_1.dom (p ^ᶠ q) := by
  rw [(def7 hp hq).1, ← def3 hp]
  exact (th5 (len_isNatural hp) (NAT_1.add_isNatural (len_isNatural hp) (len_isNatural hq))).mp
    (NAT_1.th11 (len_isNatural hp) (len_isNatural hq))

/-- `FINSEQ_1:27` — `x ∈ dom q → ∃ k : Nat, k = x ∧ len p + k ∈ dom (p ^ q)`. -/
theorem th27 {p q x : TarskiSet.{u}} (hp : isFinSequence p) (hq : isFinSequence q)
    (hx : x ∈ RELAT_1.dom q) :
    ∃ k : TarskiSet.{u}, ORDINAL1.isNatural k ∧ k = x ∧ (len p +ᶜ k) ∈ RELAT_1.dom (p ^ᶠ q) := by
  have hx_nat := mem_omega_nat (dom_subset_NAT hq x hx)
  refine ⟨x, hx_nat, rfl, ?_⟩
  rw [(def7 hp hq).1, add_comm_nat (len_isNatural hp) hx_nat, add_comm_nat (len_isNatural hp) (len_isNatural hq)]
  exact th60 hx_nat (len_isNatural hq) (len_isNatural hp) ((def3 hq).symm ▸ hx)

/-- `FINSEQ_1:28` — `k ∈ dom q → len p + k ∈ dom (p ^ q)`. -/
theorem th28 {p q k : TarskiSet.{u}} (hp : isFinSequence p) (hq : isFinSequence q)
    (hk : k ∈ RELAT_1.dom q) : (len p +ᶜ k) ∈ RELAT_1.dom (p ^ᶠ q) := by
  obtain ⟨_, _, rfl, h⟩ := th27 hp hq hk; exact h

/-- `FINSEQ_1:29` — `rng p ⊆ rng (p ^ q)`. -/
theorem th29 {p q : TarskiSet.{u}} (hp : isFinSequence p) (hq : isFinSequence q) :
    RELAT_1.rng p ⊆ RELAT_1.rng (p ^ᶠ q) := by
  intro y hy
  obtain ⟨k, hkd, rfl⟩ := (FUNCT_1.def3 hp.1.2).mp hy
  rw [← (def7 hp hq).2.1 k hkd]
  exact (FUNCT_1.def3 (concat_isFinSequence hp hq).1.2).mpr ⟨k, th26 hp hq k hkd, rfl⟩

/-- `FINSEQ_1:30` — `rng q ⊆ rng (p ^ q)`. -/
theorem th30 {p q : TarskiSet.{u}} (hp : isFinSequence p) (hq : isFinSequence q) :
    RELAT_1.rng q ⊆ RELAT_1.rng (p ^ᶠ q) := by
  intro y hy
  obtain ⟨k, hkd, rfl⟩ := (FUNCT_1.def3 hq.1.2).mp hy
  rw [← (def7 hp hq).2.2 k hkd]
  exact (FUNCT_1.def3 (concat_isFinSequence hp hq).1.2).mpr ⟨len p +ᶜ k, th28 hp hq hkd, rfl⟩

/-- `FINSEQ_1:31` — `rng (p ^ q) = rng p ∪ rng q`. -/
theorem th31 {p q : TarskiSet.{u}} (hp : isFinSequence p) (hq : isFinSequence q) :
    RELAT_1.rng (p ^ᶠ q) = RELAT_1.rng p ∪ RELAT_1.rng q := by
  refine eq_of_sub ?_ (XBOOLE_1.th8 (th29 hp hq) (th30 hp hq))
  intro y hy
  have hpq := concat_isFinSequence hp hq
  obtain ⟨k, hkd, rfl⟩ := (FUNCT_1.def3 hpq.1.2).mp hy
  have hk_nat := mem_omega_nat (dom_subset_NAT hpq k hkd)
  rcases th25 hp hq hk_nat hkd with hkp | ⟨n, _, hnq, rfl⟩
  · rw [(def7 hp hq).2.1 k hkp]
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((FUNCT_1.def3 hp.1.2).mpr ⟨k, hkp, rfl⟩))
  · rw [(def7 hp hq).2.2 n hnq]
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((FUNCT_1.def3 hq.1.2).mpr ⟨n, hnq, rfl⟩))

/-- `FINSEQ_1:32` — `(p ^ q) ^ r = p ^ (q ^ r)`. -/
theorem th32 {p q r : TarskiSet.{u}}
    (hp : isFinSequence p) (hq : isFinSequence q) (hr : isFinSequence r) :
    (p ^ᶠ q) ^ᶠ r = p ^ᶠ (q ^ᶠ r) := by
  have hpq := concat_isFinSequence hp hq
  have hqr := concat_isFinSequence hq hr
  have hlhs := concat_isFinSequence hpq hr
  have hrhs := concat_isFinSequence hp hqr
  have hlen : len ((p ^ᶠ q) ^ᶠ r) = len (p ^ᶠ (q ^ᶠ r)) := by
    rw [th22 hpq hr, th22 hp hq, th22 hp hqr, th22 hq hr,
      add_assoc_nat (len_isNatural hp) (len_isNatural hq) (len_isNatural hr)]
  refine th13 hlhs hrhs ((def3 hlhs).symm.trans (hlen ▸ def3 hrhs)) fun k hk hkd => ?_
  rcases th25 hpq hr hk hkd with hkpq | ⟨n, hn, hnr, rfl⟩
  · rw [(def7 hpq hr).2.1 k hkpq]
    rcases th25 hp hq hk hkpq with hkp | ⟨n, hn, hnq, rfl⟩
    · rw [(def7 hp hq).2.1 k hkp, (def7 hp hqr).2.1 k hkp]
    · rw [(def7 hp hq).2.2 n hnq, (def7 hp hqr).2.2 n (th26 hq hr n hnq), (def7 hq hr).2.1 n hnq]
  · rw [(def7 hpq hr).2.2 n hnr, th22 hp hq,
      ← add_assoc_nat (len_isNatural hp) (len_isNatural hq) hn,
      (def7 hp hqr).2.2 (len q +ᶜ n) (th28 hq hr hnr), (def7 hq hr).2.2 n hnr]

/-- `FINSEQ_1:33` — `p ^ r = q ^ r ∨ r ^ p = r ^ q → p = q`. -/
theorem th33 {p q r : TarskiSet.{u}}
    (hp : isFinSequence p) (hq : isFinSequence q) (hr : isFinSequence r)
    (h : p ^ᶠ r = q ^ᶠ r ∨ r ^ᶠ p = r ^ᶠ q) : p = q := by
  rcases h with h1 | h2
  · have hlen : len p = len q := by
      have e : len p +ᶜ len r = len q +ᶜ len r := by rw [← th22 hp hr, ← th22 hq hr, h1]
      exact XCMPLX_1.th2 (nat_isComplex (len_isNatural hp)) (nat_isComplex (len_isNatural hq))
        (nat_isComplex (len_isNatural hr)) e
    refine th14 hp hq hlen fun k hk h1k hkl => ?_
    have hkp : k ∈ RELAT_1.dom p := (def3 hp) ▸ (th1 hk).mpr ⟨h1k, hkl⟩
    have hkq : k ∈ RELAT_1.dom q := (def3 hq) ▸ (th1 hk).mpr ⟨h1k, hlen ▸ hkl⟩
    rw [← (def7 hp hr).2.1 k hkp, h1, (def7 hq hr).2.1 k hkq]
  · have hlen : len p = len q := by
      have e : len p +ᶜ len r = len q +ᶜ len r := by
        rw [add_comm_nat (len_isNatural hp) (len_isNatural hr),
            add_comm_nat (len_isNatural hq) (len_isNatural hr),
            ← th22 hr hp, ← th22 hr hq, h2]
      exact XCMPLX_1.th2 (nat_isComplex (len_isNatural hp)) (nat_isComplex (len_isNatural hq))
        (nat_isComplex (len_isNatural hr)) e
    refine th14 hp hq hlen fun k hk h1k hkl => ?_
    have hkp : k ∈ RELAT_1.dom p := (def3 hp) ▸ (th1 hk).mpr ⟨h1k, hkl⟩
    have hkq : k ∈ RELAT_1.dom q := (def3 hq) ▸ (th1 hk).mpr ⟨h1k, hlen ▸ hkl⟩
    rw [← (def7 hr hp).2.2 k hkp, h2, (def7 hr hq).2.2 k hkq]

/-- `FINSEQ_1:34` — `p ^ ∅ = p ∧ ∅ ^ p = p`. -/
theorem th34 {p : TarskiSet.{u}} (hp : isFinSequence p) :
    p ^ᶠ ∅ = p ∧ ∅ ^ᶠ p = p := by
  have he := empty_isFinSequence
  constructor
  · have hlen : len (p ^ᶠ ∅) = len p := by
      rw [th22 hp he, len_empty, add_zero_nat (len_isNatural hp)]
    refine th14 (concat_isFinSequence hp he) hp hlen fun k hk h1k hkl => ?_
    have hkp : k ∈ RELAT_1.dom p := (def3 hp) ▸ (th1 hk).mpr ⟨h1k, hlen ▸ hkl⟩
    exact (def7 hp he).2.1 k hkp
  · have hlen : len (∅ ^ᶠ p) = len p := by
      rw [th22 he hp, len_empty, zero_add_nat (len_isNatural hp)]
    refine th14 (concat_isFinSequence he hp) hp hlen fun k hk h1k hkl => ?_
    have hkp : k ∈ RELAT_1.dom p := (def3 hp) ▸ (th1 hk).mpr ⟨h1k, hlen ▸ hkl⟩
    have h := (def7 he hp).2.2 k hkp
    rwa [len_empty, zero_add_nat hk] at h

/-- `FINSEQ_1:35` — `p ^ q = ∅ → p = ∅ ∧ q = ∅`. -/
theorem th35 {p q : TarskiSet.{u}} (hp : isFinSequence p) (hq : isFinSequence q)
    (h : p ^ᶠ q = (∅ : TarskiSet.{u})) : p = ∅ ∧ q = ∅ := by
  have hlen : len p +ᶜ len q = ∅ := by rw [← th22 hp hq, h, len_empty]
  have ⟨hp0, hq0⟩ := (sum_eq_zero_iff (len_isNatural hp) (len_isNatural hq)).mp hlen
  have hpe : p = ∅ := RELAT_1.th41 hp.1.1 (Or.inl ((def3 hp).symm.trans (hp0 ▸ seg_zero)))
  have hqe : q = ∅ := RELAT_1.th41 hq.1.1 (Or.inl ((def3 hq).symm.trans (hq0 ▸ seg_zero)))
  exact ⟨hpe, hqe⟩

/-- Redefinition / `FINSEQ_1:75` — `p, q : FinSequence of D → p ^ q : FinSequence of D`. -/
theorem th75 {D p q : TarskiSet.{u}} (hp : isFinSequenceOf D p) (hq : isFinSequenceOf D q) :
    isFinSequenceOf D (p ^ᶠ q) := by
  refine ⟨concat_isFinSequence hp.1 hq.1, ?_⟩
  rw [th31 hp.1 hq.1]; exact XBOOLE_1.th8 hp.2 hq.2

/-- `FINSEQ_1:36` — `p ^ q : FinSequence of D → p : FinSequence of D ∧ q : FinSequence of D`. -/
theorem th36 {D p q : TarskiSet.{u}} (hp : isFinSequence p) (hq : isFinSequence q)
    (h : isFinSequenceOf D (p ^ᶠ q)) : isFinSequenceOf D p ∧ isFinSequenceOf D q :=
  ⟨⟨hp, XBOOLE_1.th1 (th29 hp hq) h.2⟩, ⟨hq, XBOOLE_1.th1 (th30 hp hq) h.2⟩⟩

/-- `FINSEQ_1:def 9` — `<*x, y*> = <*x*> ^ <*y*>`. -/
noncomputable def pairSeq (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  singletonSeq x ^ᶠ singletonSeq y

/-- `FINSEQ_1:def 10` — `<*x, y, z*> = <*x*> ^ <*y*> ^ <*z*>`. -/
noncomputable def tripleSeq (x y z : TarskiSet.{u}) : TarskiSet.{u} :=
  (singletonSeq x ^ᶠ singletonSeq y) ^ᶠ singletonSeq z

theorem pairSeq_isFinSequence (x y : TarskiSet.{u}) : isFinSequence (pairSeq x y) :=
  concat_isFinSequence (singletonSeq_isFinSequence x) (singletonSeq_isFinSequence y)

theorem tripleSeq_isFinSequence (x y z : TarskiSet.{u}) : isFinSequence (tripleSeq x y z) :=
  concat_isFinSequence (pairSeq_isFinSequence x y) (singletonSeq_isFinSequence z)

/-- `FINSEQ_1:37` — `<*x*> = { [1, x] }`. -/
theorem th37 (x : TarskiSet.{u}) : singletonSeq x = TARSKI.singleton (TARSKI.pair FUNCT_3.one x) := rfl

/-- `FINSEQ_1:38` — `p = <*x*> ↔ dom p = Seg 1 ∧ rng p = {x}`. -/
theorem th38 {p x : TarskiSet.{u}} (hp : isFinSequence p) :
    p = singletonSeq x ↔ RELAT_1.dom p = Seg FUNCT_3.one ∧ RELAT_1.rng p = TARSKI.singleton x := by
  have hs := singletonSeq_isFinSequence x
  have h1d : FUNCT_3.one ∈ Seg FUNCT_3.one := by rw [th2.1]; exact (TARSKI.def1 _ _).mpr rfl
  constructor
  · rintro rfl
    refine ⟨(def8 x).1, eq_of_sub ?_ ?_⟩
    · intro y hy
      obtain ⟨k, hkd, rfl⟩ := (FUNCT_1.def3 hs.1.2).mp hy
      have hk1 : k = FUNCT_3.one := (TARSKI.def1 _ k).mp (th2.1 ▸ (def8 x).1 ▸ hkd)
      rw [hk1, (def8 x).2]; exact (TARSKI.def1 _ _).mpr rfl
    · intro y hy
      rw [(TARSKI.def1 x y).mp hy]
      exact (FUNCT_1.def3 hs.1.2).mpr ⟨FUNCT_3.one, (def8 x).1.symm ▸ h1d, (def8 x).2.symm⟩
  · rintro ⟨hdom, hrng⟩
    refine th13 hp hs (hdom.trans (def8 x).1.symm) fun k _ hkd => ?_
    have hk1 : k = FUNCT_3.one := (TARSKI.def1 _ k).mp (th2.1 ▸ hdom ▸ hkd)
    rw [hk1, (def8 x).2]
    have hmem : FUNCT_1.apply p FUNCT_3.one ∈ TARSKI.singleton x :=
      hrng ▸ (FUNCT_1.def3 hp.1.2).mpr ⟨FUNCT_3.one, hdom.symm ▸ h1d, rfl⟩
    exact (TARSKI.def1 x _).mp hmem

/-- `FINSEQ_1:39` — `p = <*x*> ↔ len p = 1 ∧ rng p = {x}`. -/
theorem th39 {p x : TarskiSet.{u}} (hp : isFinSequence p) :
    p = singletonSeq x ↔ len p = FUNCT_3.one ∧ RELAT_1.rng p = TARSKI.singleton x := by
  rw [th38 hp]
  constructor
  · rintro ⟨hdom, hrng⟩; exact ⟨len_eq_of_dom hp one_isNatural hdom, hrng⟩
  · rintro ⟨hlen, hrng⟩; exact ⟨(def3 hp).symm.trans (hlen ▸ rfl), hrng⟩

/-- `FINSEQ_1:40` — `p = <*x*> ↔ len p = 1 ∧ p.1 = x`. -/
theorem th40 {p x : TarskiSet.{u}} (hp : isFinSequence p) :
    p = singletonSeq x ↔ len p = FUNCT_3.one ∧ FUNCT_1.apply p FUNCT_3.one = x := by
  constructor
  · rintro rfl; exact ⟨len_singletonSeq x, (def8 x).2⟩
  · rintro ⟨hlen, hv⟩
    refine th13 hp (singletonSeq_isFinSequence x) ((def3 hp).symm.trans (hlen ▸ (def8 x).1.symm)) fun k _ hkd => ?_
    have hk1 : k = FUNCT_3.one := (TARSKI.def1 _ k).mp (th2.1 ▸ hlen ▸ (def3 hp).symm ▸ hkd)
    rw [hk1, hv, (def8 x).2]

/-- `FINSEQ_1:41` — `(<*x*> ^ p).1 = x`. -/
theorem th41 {p : TarskiSet.{u}} (hp : isFinSequence p) (x : TarskiSet.{u}) :
    FUNCT_1.apply (singletonSeq x ^ᶠ p) FUNCT_3.one = x := by
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (singletonSeq x) := by
    rw [(def8 x).1, th2.1]; exact (TARSKI.def1 _ _).mpr rfl
  rw [(def7 (singletonSeq_isFinSequence x) hp).2.1 FUNCT_3.one h1d, (def8 x).2]

/-- `FINSEQ_1:42` — `(p ^ <*x*>).(len p + 1) = x`. -/
theorem th42 {p : TarskiSet.{u}} (hp : isFinSequence p) (x : TarskiSet.{u}) :
    FUNCT_1.apply (p ^ᶠ singletonSeq x) (len p +ᶜ FUNCT_3.one) = x := by
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (singletonSeq x) := by
    rw [(def8 x).1, th2.1]; exact (TARSKI.def1 _ _).mpr rfl
  rw [(def7 hp (singletonSeq_isFinSequence x)).2.2 FUNCT_3.one h1d, (def8 x).2]

/-- `FINSEQ_1:43` — `<*x, y, z*> = <*x*> ^ <*y, z*> ∧ <*x, y, z*> = <*x, y*> ^ <*z*>`. -/
theorem th43 (x y z : TarskiSet.{u}) :
    tripleSeq x y z = singletonSeq x ^ᶠ pairSeq y z ∧
    tripleSeq x y z = pairSeq x y ^ᶠ singletonSeq z :=
  ⟨th32 (singletonSeq_isFinSequence x) (singletonSeq_isFinSequence y) (singletonSeq_isFinSequence z), rfl⟩

/-- `FINSEQ_1:44` — `p = <*x, y*> ↔ len p = 2 ∧ p.1 = x ∧ p.2 = y`. -/
theorem th44 {p x y : TarskiSet.{u}} (hp : isFinSequence p) :
    p = pairSeq x y ↔ len p = CARD_1.num2 ∧ FUNCT_1.apply p FUNCT_3.one = x ∧ FUNCT_1.apply p CARD_1.num2 = y := by
  have hlen2 : len (pairSeq x y) = CARD_1.num2 := by
    unfold pairSeq; rw [th22 (singletonSeq_isFinSequence x) (singletonSeq_isFinSequence y),
      len_singletonSeq, len_singletonSeq, num2_eq]
  have hv1 : FUNCT_1.apply (pairSeq x y) FUNCT_3.one = x := th41 (singletonSeq_isFinSequence y) x
  have hv2 : FUNCT_1.apply (pairSeq x y) CARD_1.num2 = y := by
    have h := th42 (singletonSeq_isFinSequence x) y
    rw [len_singletonSeq x, ← num2_eq] at h
    exact h
  constructor
  · rintro rfl; exact ⟨hlen2, hv1, hv2⟩
  · rintro ⟨hlen, h1, h2⟩
    refine th13 hp (pairSeq_isFinSequence x y) ((def3 hp).symm.trans (hlen ▸ hlen2 ▸ def3 (pairSeq_isFinSequence x y))) fun k _ hkd => ?_
    have hk2 : k ∈ TARSKI.upair FUNCT_3.one CARD_1.num2 := th2.2 ▸ hlen ▸ (def3 hp).symm ▸ hkd
    rcases (TARSKI.def2 _ _ k).mp hk2 with rfl | rfl
    · exact h1.trans hv1.symm
    · exact h2.trans hv2.symm

/-- `FINSEQ_1:45` — `p = <*x, y, z*> ↔ len p = 3 ∧ p.1 = x ∧ p.2 = y ∧ p.3 = z`. -/
theorem th45 {p x y z : TarskiSet.{u}} (hp : isFinSequence p) :
    p = tripleSeq x y z ↔
      len p = CARD_1.num3 ∧ FUNCT_1.apply p FUNCT_3.one = x ∧
      FUNCT_1.apply p CARD_1.num2 = y ∧ FUNCT_1.apply p CARD_1.num3 = z := by
  have hxy := pairSeq_isFinSequence x y
  have hlenxy : len (pairSeq x y) = CARD_1.num2 := ((th44 hxy).mp rfl).1
  have hlen3 : len (tripleSeq x y z) = CARD_1.num3 := by
    rw [(th43 x y z).2, th22 hxy (singletonSeq_isFinSequence z), hlenxy, len_singletonSeq, num3_eq]
  have h1d : FUNCT_3.one ∈ RELAT_1.dom (pairSeq x y) := by
    rw [← def3 hxy, hlenxy, th2.2]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  have h2d : CARD_1.num2 ∈ RELAT_1.dom (pairSeq x y) := by
    rw [← def3 hxy, hlenxy, th2.2]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  have hv1 : FUNCT_1.apply (tripleSeq x y z) FUNCT_3.one = x := by
    rw [(th43 x y z).2, (def7 hxy (singletonSeq_isFinSequence z)).2.1 _ h1d, ((th44 hxy).mp rfl).2.1]
  have hv2 : FUNCT_1.apply (tripleSeq x y z) CARD_1.num2 = y := by
    rw [(th43 x y z).2, (def7 hxy (singletonSeq_isFinSequence z)).2.1 _ h2d, ((th44 hxy).mp rfl).2.2]
  have hv3 : FUNCT_1.apply (tripleSeq x y z) CARD_1.num3 = z := by
    rw [(th43 x y z).2, num3_eq, ← hlenxy]; exact th42 hxy z
  constructor
  · rintro rfl; exact ⟨hlen3, hv1, hv2, hv3⟩
  · rintro ⟨hlen, h1, h2, h3⟩
    refine th14 hp (tripleSeq_isFinSequence x y z) (hlen.trans hlen3.symm) fun k hk h1k hkl => ?_
    rw [hlen, num3_eq] at hkl
    rcases NAT_1.th8 hk num2_isNat hkl with hk2 | rfl
    · have hkmem : k ∈ TARSKI.upair FUNCT_3.one CARD_1.num2 := th2.2 ▸ (th1 hk).mpr ⟨h1k, hk2⟩
      rcases (TARSKI.def2 _ _ k).mp hkmem with rfl | rfl
      · exact h1.trans hv1.symm
      · exact h2.trans hv2.symm
    · rw [← num3_eq]; exact h3.trans hv3.symm

/-- `FINSEQ_1:46` — `p ≠ ∅ → ∃ q : FinSequence, ∃ x, p = q ^ <*x*>`. -/
theorem th46 {p : TarskiSet.{u}} (hp : isFinSequence p) (hne : p ≠ (∅ : TarskiSet.{u})) :
    ∃ q x : TarskiSet.{u}, isFinSequence q ∧ p = q ^ᶠ singletonSeq x := by
  have h1le := (th20 hp).mp hne
  rcases NAT_1.th6 (len_isNatural hp) with h0 | ⟨n, hn, hlen⟩
  · rw [h0] at h1le
    exact (zero_lt_one.2 (le_antisymm_nat zero_isNatural one_isNatural (NAT_1.th2 one_isNatural) h1le)).elim
  · let q := RELAT_1.restrict p (Seg n)
    have hq := th15 hp hn
    have hqlen : len q = n := (th17 hp hn (hlen ▸ NAT_1.th11 hn one_isNatural) rfl).1
    have hqdom : RELAT_1.dom q = Seg n := (th17 hp hn (hlen ▸ NAT_1.th11 hn one_isNatural) rfl).2
    let x := FUNCT_1.apply p (n +ᶜ FUNCT_3.one)
    refine ⟨q, x, hq, ?_⟩
    have hqs := concat_isFinSequence hq (singletonSeq_isFinSequence x)
    have hlen_eq : len p = len (q ^ᶠ singletonSeq x) := by
      rw [th22 hq (singletonSeq_isFinSequence x), hqlen, len_singletonSeq, hlen]
    refine th14 hp hqs hlen_eq fun k hk h1k hkl => ?_
    rw [hlen] at hkl
    rcases NAT_1.th8 hk hn hkl with hkn | rfl
    · have hkq : k ∈ RELAT_1.dom q := hqdom ▸ (th1 hk).mpr ⟨h1k, hkn⟩
      rw [(def7 hq (singletonSeq_isFinSequence x)).2.1 k hkq]
      exact (FUNCT_1.th47 hp.1.2 hkq).symm
    · rw [← hqlen, th42 hq x, hqlen]

/-- Redefinition / `FINSEQ_1:74` — `x ∈ D → <*x*> : FinSequence of D`. -/
theorem th74 {D x : TarskiSet.{u}} (hx : x ∈ D) : isFinSequenceOf D (singletonSeq x) := by
  refine ⟨singletonSeq_isFinSequence x, ?_⟩
  rw [((th38 (singletonSeq_isFinSequence x)).mp rfl).2]
  intro y hy; rw [(TARSKI.def1 x y).mp hy]; exact hx

/-- `FINSEQ_1:sch 5` (`IndSeq`) — Structural induction on finite sequences. -/
theorem sch_IndSeq (P : TarskiSet.{u} → Prop)
    (h0 : P (∅ : TarskiSet.{u}))
    (hstep : ∀ p x, isFinSequence p → P p → P (p ^ᶠ singletonSeq x)) :
    ∀ p, isFinSequence p → P p := by
  suffices h : ∀ n, ORDINAL1.isNatural n → ∀ p, isFinSequence p → len p = n → P p from
    fun p hp => h (len p) (len_isNatural hp) p hp rfl
  refine NAT_1.sch_NatInd (fun n => ∀ p, isFinSequence p → len p = n → P p) ?_ ?_
  · intro p hp hlen
    have hpe : p = ∅ := RELAT_1.th41 hp.1.1 (Or.inl ((def3 hp).symm.trans (hlen ▸ seg_zero)))
    rwa [hpe]
  · intro k hk ih p hp hlen
    have hne : p ≠ ∅ := (th20 hp).mpr (by rw [hlen, add_comm_nat hk one_isNatural]; exact NAT_1.th11 one_isNatural hk)
    obtain ⟨q, x, hq, rfl⟩ := th46 hp hne
    rw [th22 hq (singletonSeq_isFinSequence x), len_singletonSeq] at hlen
    have hqlen : len q = k := XCMPLX_1.th2 (nat_isComplex (len_isNatural hq)) (nat_isComplex hk) (nat_isComplex one_isNatural) hlen
    exact hstep q x hq (ih q hq hqlen)

/-- `FINSEQ_1:47` — `p ^ q = r ^ s ∧ len p ≤ len r → ∃ t : FinSequence, p ^ t = r`. -/
theorem th47 {p q r s : TarskiSet.{u}}
    (hp : isFinSequence p) (hq : isFinSequence q) (hr : isFinSequence r) (hs : isFinSequence s)
    (heq : p ^ᶠ q = r ^ᶠ s) (hle : len p ≤ᵉ len r) :
    ∃ t : TarskiSet.{u}, isFinSequence t ∧ p ^ᶠ t = r := by
  have hm := sub_isNatural (len_isNatural hr) (len_isNatural hp) hle
  obtain ⟨t, ht, htlen, htval⟩ := sch_SeqLambda hm (fun k => FUNCT_1.apply r (len p +ᶜ k))
  refine ⟨t, ht, ?_⟩
  have hpt := concat_isFinSequence hp ht
  have hlen_eq : len (p ^ᶠ t) = len r := by
    rw [th22 hp ht, htlen, add_comm_nat (len_isNatural hp) hm]
    exact (XCMPLX_1.th27 (nat_isComplex (len_isNatural hr)) (nat_isComplex (len_isNatural hp))).symm
  refine th14 hpt hr hlen_eq fun k hk h1k hkl => ?_
  have hkd : k ∈ RELAT_1.dom (p ^ᶠ t) := (def3 hpt) ▸ (th1 hk).mpr ⟨h1k, hkl⟩
  rcases th25 hp ht hk hkd with hkp | ⟨n, hn, hnt, rfl⟩
  · have hkr : k ∈ RELAT_1.dom r := (def3 hr) ▸ (th1 hk).mpr ⟨h1k, hlen_eq ▸ hkl⟩
    rw [(def7 hp ht).2.1 k hkp, ← (def7 hp hq).2.1 k hkp, heq, (def7 hr hs).2.1 k hkr]
  · rw [(def7 hp ht).2.2 n hnt, htval n hnt]

/-- `FINSEQ_1:def 11` — `D* = { p | p is FinSequence of D }`. -/
theorem finSeqs_exists (D : TarskiSet.{u}) :
    ∃ X : TarskiSet.{u}, ∀ x, x ∈ X ↔ isFinSequenceOf D x := by
  let U := ZFMISC_1.bool (ZFMISC_1.product ORDINAL1.omega D)
  obtain ⟨X, hX⟩ := XBOOLE_0.sch_separation U (fun x => isFinSequenceOf D x)
  refine ⟨X, fun x => ⟨fun hx => ((hX x).mp hx).2, fun hx => (hX x).mpr ⟨?_, hx⟩⟩⟩
  refine (ZFMISC_1.def1 _ x).mpr fun z hz => ?_
  obtain ⟨k, _, hkd, rfl⟩ := th12 hx.1 hz
  exact ZFMISC_1.th87.mpr ⟨dom_subset_NAT hx.1 k hkd, hx.2 _ ((FUNCT_1.def3 hx.1.1.2).mpr ⟨k, hkd, rfl⟩)⟩

noncomputable def finSeqs (D : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (finSeqs_exists D)

theorem def11 (D x : TarskiSet.{u}) : x ∈ finSeqs D ↔ isFinSequenceOf D x :=
  Classical.choose_spec (finSeqs_exists D) x

/-- `FINSEQ_1:49` — `∅ ∈ D*`. -/
theorem th49 (D : TarskiSet.{u}) : (∅ : TarskiSet.{u}) ∈ finSeqs D :=
  (def11 D ∅).mpr (emptySeq_isFinSequenceOf D)

/-- Cluster: `D*` is non-empty. -/
theorem finSeqs_nonempty (D : TarskiSet.{u}) : finSeqs D ≠ (∅ : TarskiSet.{u}) :=
  fun h0 => (XBOOLE_0.empty_iff ∅).mp (h0 ▸ th49 D)

/-- `FINSEQ_1:48` — `rng p = rng q ∧ p is one-to-one ∧ q is one-to-one → len p = len q`. -/
theorem th48 {p q : TarskiSet.{u}} (hp : isFinSequence p) (hq : isFinSequence q)
    (hrng : RELAT_1.rng p = RELAT_1.rng q)
    (hp1 : FUNCT_1.isOneToOne p) (hq1 : FUNCT_1.isOneToOne q) :
    len p = len q := by
  have h1 : TARSKI.are_equipotent (RELAT_1.dom p) (RELAT_1.rng p) :=
    (WELLORD2.are_equipotent_fun _ _).mpr ⟨p, hp.1, hp1, rfl, rfl⟩
  have h2 : TARSKI.are_equipotent (RELAT_1.dom q) (RELAT_1.rng q) :=
    (WELLORD2.are_equipotent_fun _ _).mpr ⟨q, hq.1, hq1, rfl, rfl⟩
  have h3 : TARSKI.are_equipotent (Seg (len p)) (Seg (len q)) := by
    rw [def3 hp, def3 hq]
    exact WELLORD2.th15 h1 (WELLORD2.are_equipotent_symm (hrng ▸ h2))
  exact th53 (len_isNatural hp) (len_isNatural hq) h3

/-- `FINSEQ_1:sch 6` (`SepSeq`) — Separation on `D*`. -/
theorem sch_SepSeq (D : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) :
    ∃ X : TarskiSet.{u}, ∀ x, x ∈ X ↔ ∃ p, p ∈ finSeqs D ∧ P p ∧ x = p := by
  obtain ⟨X, hX⟩ := XBOOLE_0.sch_separation (finSeqs D) P
  refine ⟨X, fun x => ⟨fun hx => ⟨x, ((hX x).mp hx).1, ((hX x).mp hx).2, rfl⟩, fun h => ?_⟩⟩
  obtain ⟨p, hp, hPp, rfl⟩ := h
  exact (hX x).mpr ⟨hp, hPp⟩

/-! ## `FinSubsequence`, `Sgm`, `Seq` (`Def12`–`Def14`), `Th50`–`Th52` -/

/-- `FINSEQ_1:def 12` — `IT is FinSubsequence-like ↔ ∃ k : Nat, dom IT ⊆ Seg k`. -/
def isFinSubsequenceLike (IT : TarskiSet.{u}) : Prop :=
  ∃ k : TarskiSet.{u}, ORDINAL1.isNatural k ∧ RELAT_1.dom IT ⊆ Seg k

theorem def12 (IT : TarskiSet.{u}) :
    isFinSubsequenceLike IT ↔ ∃ k : TarskiSet.{u}, ORDINAL1.isNatural k ∧ RELAT_1.dom IT ⊆ Seg k :=
  Iff.rfl

/-- Mizar mode `FinSubsequence`: a `FinSubsequence-like Function`. -/
def isFinSubsequence (p9 : TarskiSet.{u}) : Prop :=
  FUNCT_1.isFunction p9 ∧ isFinSubsequenceLike p9

/-- Cluster: every `FinSequence` is a `FinSubsequence`. -/
theorem finSequence_isFinSubsequence {p : TarskiSet.{u}} (hp : isFinSequence p) :
    isFinSubsequence p :=
  ⟨hp.1, len p, len_isNatural hp, (def3 hp).symm ▸ fun _ x => x⟩

/-- Cluster: every `FinSubsequence` is `NAT`-defined. -/
theorem finSubsequence_dom_subset_NAT {p9 : TarskiSet.{u}} (hp9 : isFinSubsequence p9) :
    RELAT_1.dom p9 ⊆ ORDINAL1.omega := by
  obtain ⟨k, _, hsub⟩ := hp9.2
  exact XBOOLE_1.th1 hsub (seg_subset_NAT k)

def isStrictlyIncNatSeq (p : TarskiSet.{u}) : Prop :=
  ∀ l m k1 k2, ORDINAL1.isNatural l → ORDINAL1.isNatural m →
    ORDINAL1.isNatural k1 → ORDINAL1.isNatural k2 →
    FUNCT_3.one ≤ᵉ l → l <ᵉ m → m ≤ᵉ len p →
    k1 = FUNCT_1.apply p l → k2 = FUNCT_1.apply p m → k1 <ᵉ k2

theorem sgm_exists {X : TarskiSet.{u}}
    (hX : ∃ k : TarskiSet.{u}, ORDINAL1.isNatural k ∧ X ⊆ Seg k) :
    ∃ p : TarskiSet.{u}, isFinSequenceOf ORDINAL1.omega p ∧
      RELAT_1.rng p = X ∧ isStrictlyIncNatSeq p := by
  obtain ⟨k, hk, hsub⟩ := hX
  suffices ∀ X, X ⊆ Seg k → ∃ p, isFinSequenceOf ORDINAL1.omega p ∧
      RELAT_1.rng p = X ∧ isStrictlyIncNatSeq p from this X hsub
  refine NAT_1.sch_NatInd
    (fun k => ∀ X, X ⊆ Seg k → ∃ p, isFinSequenceOf ORDINAL1.omega p ∧
      RELAT_1.rng p = X ∧ isStrictlyIncNatSeq p) ?_ ?_ k hk
  · intro X hsub
    have hX0 : X = ∅ := eq_of_sub (seg_zero ▸ hsub) XBOOLE_1.th2
    refine ⟨∅, emptySeq_isFinSequenceOf ORDINAL1.omega, hX0 ▸ RELAT_1.th38.2, ?_⟩
    intro l m _ _ hl hm _ _ h1l hlm hm0 _ _
    rw [len_empty] at hm0
    have h10 : FUNCT_3.one ≤ᵉ (∅ : TarskiSet.{u}) :=
      le_trans_nat one_isNatural hl zero_isNatural h1l (le_trans_nat hl hm zero_isNatural hlm.1 hm0)
    exact (zero_lt_one.2 (le_antisymm_nat zero_isNatural one_isNatural (NAT_1.th2 one_isNatural) h10)).elim
  · intro n hn ih X hsub
    have hn1 := NAT_1.add_isNatural hn one_isNatural
    by_cases hmem : (n +ᶜ FUNCT_3.one) ∈ X
    · let X' := X \ TARSKI.singleton (n +ᶜ FUNCT_3.one)
      have hsub' : X' ⊆ Seg n := by
        intro x hx
        have ⟨hxX, hxne⟩ := (XBOOLE_0.def5 _ _ x).mp hx
        have hx1 := hsub x hxX
        rw [← th9 hn] at hx1
        rcases (XBOOLE_0.def3 _ _ x).mp hx1 with h | h
        · exact h
        · exact (hxne h).elim
      obtain ⟨p, hp, hrng, hinc⟩ := ih X' hsub'
      let q := p ^ᶠ singletonSeq (n +ᶜ FUNCT_3.one)
      have hs := th74 (D := ORDINAL1.omega) (nat_mem_omega hn1)
      have hq := th75 hp hs
      refine ⟨q, hq, ?_, ?_⟩
      · rw [th31 hp.1 hs.1, hrng, ((th38 hs.1).mp rfl).2]
        refine eq_of_sub ?_ ?_
        · intro x hx
          rcases (XBOOLE_0.def3 _ _ x).mp hx with h1 | h2
          · exact ((XBOOLE_0.def5 _ _ x).mp h1).1
          · rw [(TARSKI.def1 _ x).mp h2]; exact hmem
        · intro x hx
          by_cases h : x = n +ᶜ FUNCT_3.one
          · rw [h]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
          · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((XBOOLE_0.def5 _ _ x).mpr ⟨hx, fun h' => h ((TARSKI.def1 _ x).mp h')⟩))
      · intro l m k1 k2 hl hm hk1 hk2 h1l hlm hmq e1 e2
        have hqlen : len q = len p +ᶜ FUNCT_3.one := by
          rw [th22 hp.1 hs.1, len_singletonSeq]
        rw [hqlen] at hmq
        rcases NAT_1.th8 hm (len_isNatural hp.1) hmq with hmp | rfl
        · have hlp : l ≤ᵉ len p := le_trans_nat hl hm (len_isNatural hp.1) hlm.1 hmp
          have hld : l ∈ RELAT_1.dom p := (def3 hp.1) ▸ (th1 hl).mpr ⟨h1l, hlp⟩
          have hmd : m ∈ RELAT_1.dom p := (def3 hp.1) ▸ (th1 hm).mpr ⟨le_trans_nat one_isNatural hl hm h1l hlm.1, hmp⟩
          rw [(def7 hp.1 hs.1).2.1 l hld] at e1
          rw [(def7 hp.1 hs.1).2.1 m hmd] at e2
          exact hinc l m k1 k2 hl hm hk1 hk2 h1l hlm hmp e1 e2
        · have hlp : l ≤ᵉ len p := (NAT_1.th13 hl (len_isNatural hp.1)).mp hlm
          have hld : l ∈ RELAT_1.dom p := (def3 hp.1) ▸ (th1 hl).mpr ⟨h1l, hlp⟩
          rw [(def7 hp.1 hs.1).2.1 l hld] at e1
          rw [th42 hp.1 (n +ᶜ FUNCT_3.one)] at e2
          have hk1_in : k1 ∈ Seg n := hsub' k1 (hrng ▸ e1 ▸ (FUNCT_1.def3 hp.1.1.2).mpr ⟨l, hld, rfl⟩)
          have hk1_le : k1 ≤ᵉ n := ((th1 hk1).mp hk1_in).2
          rw [e2]
          exact (NAT_1.th13 hk1 hn).mpr hk1_le
    · have hsub' : X ⊆ Seg n := by
        intro x hx
        have hx1 := hsub x hx
        rw [← th9 hn] at hx1
        rcases (XBOOLE_0.def3 _ _ x).mp hx1 with h | h
        · exact h
        · exact (hmem ((TARSKI.def1 _ x).mp h ▸ hx)).elim
      exact ih X hsub'

private theorem sgm_unique {X p q : TarskiSet.{u}}
    (hp : isFinSequenceOf ORDINAL1.omega p) (hq : isFinSequenceOf ORDINAL1.omega q)
    (hrp : RELAT_1.rng p = X) (hrq : RELAT_1.rng q = X)
    (hip : isStrictlyIncNatSeq p) (hiq : isStrictlyIncNatSeq q) : p = q := by
  have hp1 : FUNCT_1.isOneToOne p := by
    intro x1 x2 hx1 hx2 heq
    have hx1n := mem_omega_nat (dom_subset_NAT hp.1 x1 hx1)
    have hx2n := mem_omega_nat (dom_subset_NAT hp.1 x2 hx2)
    have ⟨h11, h1l⟩ := (th1 hx1n).mp ((def3 hp.1).symm ▸ hx1)
    have ⟨h21, h2l⟩ := (th1 hx2n).mp ((def3 hp.1).symm ▸ hx2)
    have hv1n := mem_omega_nat (hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨x1, hx1, rfl⟩))
    have hv2n := mem_omega_nat (hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨x2, hx2, rfl⟩))
    rcases lt_or_ge_nat hx1n hx2n with hlt | hge
    · exact ((hip x1 x2 _ _ hx1n hx2n hv1n hv2n h11 hlt h2l rfl rfl).2 heq).elim
    · by_cases h : x1 = x2
      · exact h
      · have hlt : x2 <ᵉ x1 := ⟨hge, fun e => h e.symm⟩
        exact ((hip x2 x1 _ _ hx2n hx1n hv2n hv1n h21 hlt h1l rfl rfl).2 heq.symm).elim
  have hq1 : FUNCT_1.isOneToOne q := by
    intro x1 x2 hx1 hx2 heq
    have hx1n := mem_omega_nat (dom_subset_NAT hq.1 x1 hx1)
    have hx2n := mem_omega_nat (dom_subset_NAT hq.1 x2 hx2)
    have ⟨h11, h1l⟩ := (th1 hx1n).mp ((def3 hq.1).symm ▸ hx1)
    have ⟨h21, h2l⟩ := (th1 hx2n).mp ((def3 hq.1).symm ▸ hx2)
    have hv1n := mem_omega_nat (hq.2 _ ((FUNCT_1.def3 hq.1.1.2).mpr ⟨x1, hx1, rfl⟩))
    have hv2n := mem_omega_nat (hq.2 _ ((FUNCT_1.def3 hq.1.1.2).mpr ⟨x2, hx2, rfl⟩))
    rcases lt_or_ge_nat hx1n hx2n with hlt | hge
    · exact ((hiq x1 x2 _ _ hx1n hx2n hv1n hv2n h11 hlt h2l rfl rfl).2 heq).elim
    · by_cases h : x1 = x2
      · exact h
      · have hlt : x2 <ᵉ x1 := ⟨hge, fun e => h e.symm⟩
        exact ((hiq x2 x1 _ _ hx2n hx1n hv2n hv1n h21 hlt h1l rfl rfl).2 heq.symm).elim
  have hlen : len p = len q := th48 hp.1 hq.1 (hrp.trans hrq.symm) hp1 hq1
  refine th14 hp.1 hq.1 hlen ?_
  -- Strong induction on k from 1 to len p
  refine NAT_1.sch_CompInd (fun k => FUNCT_3.one ≤ᵉ k → k ≤ᵉ len p → FUNCT_1.apply p k = FUNCT_1.apply q k) ?_
  intro k hk ih h1k hkl
  have hkd_p : k ∈ RELAT_1.dom p := (def3 hp.1) ▸ (th1 hk).mpr ⟨h1k, hkl⟩
  have hkd_q : k ∈ RELAT_1.dom q := (def3 hq.1) ▸ (th1 hk).mpr ⟨h1k, hlen ▸ hkl⟩
  have hpk_n := mem_omega_nat (hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨k, hkd_p, rfl⟩))
  have hqk_n := mem_omega_nat (hq.2 _ ((FUNCT_1.def3 hq.1.1.2).mpr ⟨k, hkd_q, rfl⟩))
  -- p.k ∈ rng q, so p.k = q.j for some j ∈ dom q
  have hpk_in_q : FUNCT_1.apply p k ∈ RELAT_1.rng q := hrq.symm ▸ hrp ▸ (FUNCT_1.def3 hp.1.1.2).mpr ⟨k, hkd_p, rfl⟩
  obtain ⟨j, hjd, hpkeq⟩ := (FUNCT_1.def3 hq.1.1.2).mp hpk_in_q
  have hjn := mem_omega_nat (dom_subset_NAT hq.1 j hjd)
  have ⟨h1j, hjl⟩ := (th1 hjn).mp ((def3 hq.1).symm ▸ hjd)
  have hqk_le_pk : FUNCT_1.apply q k ≤ᵉ FUNCT_1.apply p k := by
    rcases lt_or_ge_nat hjn hk with hjk | hkj
    · -- j < k → q.j = p.j = p.k, contradicting p one-to-one!
      have hjl' : j ≤ᵉ len p := le_trans_nat hjn hk (len_isNatural hp.1) hjk.1 hkl
      have hjd_p : j ∈ RELAT_1.dom p := (def3 hp.1) ▸ (th1 hjn).mpr ⟨h1j, hjl'⟩
      have heq : FUNCT_1.apply p j = FUNCT_1.apply p k := (ih j hjn hjk h1j hjl').trans hpkeq.symm
      exact (hjk.2 (hp1 j k hjd_p hkd_p heq)).elim
    · by_cases h : k = j
      · subst h; rw [hpkeq]; exact le_refl_nat hqk_n
      · exact (hiq k j _ _ hk hjn hqk_n hpk_n h1k ⟨hkj, h⟩ hjl rfl hpkeq).1
  -- Symmetrically q.k ∈ rng p, so p.k ≤ q.k
  have hqk_in_p : FUNCT_1.apply q k ∈ RELAT_1.rng p := hrp.symm ▸ hrq ▸ (FUNCT_1.def3 hq.1.1.2).mpr ⟨k, hkd_q, rfl⟩
  obtain ⟨i, hid, hqkeq⟩ := (FUNCT_1.def3 hp.1.1.2).mp hqk_in_p
  have hin := mem_omega_nat (dom_subset_NAT hp.1 i hid)
  have ⟨h1i, hil⟩ := (th1 hin).mp ((def3 hp.1).symm ▸ hid)
  have hpk_le_qk : FUNCT_1.apply p k ≤ᵉ FUNCT_1.apply q k := by
    rcases lt_or_ge_nat hin hk with hik | hki
    · have hid_q : i ∈ RELAT_1.dom q := (def3 hq.1) ▸ (th1 hin).mpr ⟨h1i, hlen ▸ hil⟩
      have heq : FUNCT_1.apply q i = FUNCT_1.apply q k := (ih i hin hik h1i hil).symm.trans hqkeq.symm
      exact (hik.2 (hq1 i k hid_q hkd_q heq)).elim
    · by_cases h : k = i
      · subst h; rw [hqkeq]; exact le_refl_nat hpk_n
      · exact (hip k i _ _ hk hin hpk_n hqk_n h1k ⟨hki, h⟩ hil rfl hqkeq).1
  exact le_antisymm_nat hpk_n hqk_n hpk_le_qk hqk_le_pk

/-- `FINSEQ_1:def 13` — `Sgm X`: the unique strictly increasing `FinSequence of NAT` with range `X`. -/
noncomputable def Sgm (X : TarskiSet.{u}) : TarskiSet.{u} :=
  have := Classical.propDecidable
  if h : ∃ k : TarskiSet.{u}, ORDINAL1.isNatural k ∧ X ⊆ Seg k
  then Classical.choose (sgm_exists h)
  else ∅

theorem def13 {X : TarskiSet.{u}}
    (hX : ∃ k : TarskiSet.{u}, ORDINAL1.isNatural k ∧ X ⊆ Seg k) :
    isFinSequenceOf ORDINAL1.omega (Sgm X) ∧
    RELAT_1.rng (Sgm X) = X ∧
    (∀ l m k1 k2, ORDINAL1.isNatural l → ORDINAL1.isNatural m →
      ORDINAL1.isNatural k1 → ORDINAL1.isNatural k2 →
      FUNCT_3.one ≤ᵉ l → l <ᵉ m → m ≤ᵉ len (Sgm X) →
      k1 = FUNCT_1.apply (Sgm X) l → k2 = FUNCT_1.apply (Sgm X) m → k1 <ᵉ k2) := by
  unfold Sgm; rw [dite_eq_left hX]
  exact Classical.choose_spec (sgm_exists hX)

theorem def13_unique {X p : TarskiSet.{u}}
    (hX : ∃ k : TarskiSet.{u}, ORDINAL1.isNatural k ∧ X ⊆ Seg k)
    (hp : isFinSequenceOf ORDINAL1.omega p) (hrp : RELAT_1.rng p = X)
    (hip : ∀ l m k1 k2, ORDINAL1.isNatural l → ORDINAL1.isNatural m →
      ORDINAL1.isNatural k1 → ORDINAL1.isNatural k2 →
      FUNCT_3.one ≤ᵉ l → l <ᵉ m → m ≤ᵉ len p →
      k1 = FUNCT_1.apply p l → k2 = FUNCT_1.apply p m → k1 <ᵉ k2) :
    p = Sgm X :=
  sgm_unique hp (def13 hX).1 hrp (def13 hX).2.1 hip (def13 hX).2.2

/-- `FINSEQ_1:50` — `rng (Sgm (dom p9)) = dom p9`. -/
theorem th50 {p9 : TarskiSet.{u}} (hp9 : isFinSubsequence p9) :
    RELAT_1.rng (Sgm (RELAT_1.dom p9)) = RELAT_1.dom p9 :=
  (def13 hp9.2).2.1

/-- `FINSEQ_1:def 14` — `Seq p9 = p9 * Sgm (dom p9)`. -/
noncomputable def Seq (p9 : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.comp (Sgm (RELAT_1.dom p9)) p9

/-- Cluster: `Seq p9` is a `FinSequence`. -/
theorem seq_isFinSequence {p9 : TarskiSet.{u}} (hp9 : isFinSubsequence p9) :
    isFinSequence (Seq p9) :=
  th16 (def13 hp9.2).1.1 hp9.1 (fun _ x => (th50 hp9) ▸ x)

/-- `FINSEQ_1:51` — `(∃ k : Nat, X ⊆ Seg k) → (Sgm X = ∅ ↔ X = ∅)`. -/
theorem th51 {X : TarskiSet.{u}}
    (hX : ∃ k : TarskiSet.{u}, ORDINAL1.isNatural k ∧ X ⊆ Seg k) :
    Sgm X = (∅ : TarskiSet.{u}) ↔ X = (∅ : TarskiSet.{u}) := by
  have h13 := def13 hX
  constructor
  · intro h0; rw [← h13.2.1, h0, RELAT_1.th38.2]
  · intro h0
    have hr : RELAT_1.rng (Sgm X) = ∅ := h13.2.1.trans h0
    exact RELAT_1.th41 h13.1.1.1.1 (Or.inr hr)

/-- `FINSEQ_1:52` — `D is finite ↔ ∃ p : FinSequence, D = rng p`. -/
theorem th52 (D : TarskiSet.{u}) :
    FINSET_1.isFinite D ↔ ∃ p : TarskiSet.{u}, isFinSequence p ∧ D = RELAT_1.rng p := by
  constructor
  · intro hfin
    obtain ⟨n, hn, heq⟩ := th56 hfin
    obtain ⟨f, hfun, _, hdom, hrng⟩ := (WELLORD2.are_equipotent_fun (Seg n) D).mp (WELLORD2.are_equipotent_symm heq)
    exact ⟨f, ⟨hfun, n, hn, hdom⟩, hrng.symm⟩
  · rintro ⟨p, hp, rfl⟩
    rw [← RELAT_1.th113]
    exact FINSET_1.th5 hp.1 (def3 hp ▸ seg_isFinite (len_isNatural hp))

/-! ## `SeqDEx`, `p | m`, `Th58`–`Th59`, `R[*]`, `Th62`–`Th90`, `FinSegRng`, `FinSequence-membered` -/

/-- `FINSEQ_1:sch 7` (`SeqDEx`) — Existence of a `FinSequence of D` of length `A` satisfying `P[k, p.k]`. -/
theorem sch_SeqDEx {D A : TarskiSet.{u}} (hA : ORDINAL1.isNatural A)
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hP : ∀ k, k ∈ Seg A → ∃ x, x ∈ D ∧ P k x) :
    ∃ p : TarskiSet.{u}, isFinSequenceOf D p ∧ RELAT_1.dom p = Seg A ∧
      ∀ k, k ∈ Seg A → P k (FUNCT_1.apply p k) := by
  obtain ⟨p, hp, hdom, hall⟩ := sch_SeqEx hA (fun k x => x ∈ D ∧ P k x) hP
  refine ⟨p, ⟨hp, fun y hy => ?_⟩, hdom, fun k hk => (hall k hk).2⟩
  obtain ⟨k, hkd, rfl⟩ := (FUNCT_1.def3 hp.1.2).mp hy
  exact (hall k (hdom ▸ hkd)).1

/-- `FINSEQ_1:def 15` — `p | m = p | Seg m`. -/
noncomputable def cut (p m : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.restrict p (Seg m)

theorem cut_isFinSequence {p m : TarskiSet.{u}} (hp : isFinSequence p) (hm : ORDINAL1.isNatural m) :
    isFinSequence (cut p m) := th15 hp hm

theorem cut_isFinSequenceOf {D p m : TarskiSet.{u}} (hp : isFinSequenceOf D p) (hm : ORDINAL1.isNatural m) :
    isFinSequenceOf D (cut p m) := th18 hp hm

/-- `FINSEQ_1:72` — `p | Seg 0 = ∅`. -/
theorem th72 (p : TarskiSet.{u}) : RELAT_1.restrict p (Seg (∅ : TarskiSet.{u})) = (∅ : TarskiSet.{u}) := by
  rw [seg_zero]; exact RELAT_1.th81

/-- `FINSEQ_1:73` — `f | Seg 0 = g | Seg 0`. -/
theorem th73 (f g : TarskiSet.{u}) :
    RELAT_1.restrict f (Seg (∅ : TarskiSet.{u})) = RELAT_1.restrict g (Seg (∅ : TarskiSet.{u})) := by
  rw [th72, th72]

/-- `FINSEQ_1:58` — `len q ≤ i → q | i = q`. -/
theorem th58 {q i : TarskiSet.{u}} (hq : isFinSequence q) (hi : ORDINAL1.isNatural i)
    (hle : len q ≤ᵉ i) : cut q i = q := by
  unfold cut
  have hsub : RELAT_1.dom q ⊆ Seg i := (def3 hq) ▸ (th5 (len_isNatural hq) hi).mp hle
  exact RELAT_1.th68 hq.1.1 hsub

/-- `FINSEQ_1:59` — `i ≤ len q → len (q | i) = i`. -/
theorem th59 {q i : TarskiSet.{u}} (hq : isFinSequence q) (hi : ORDINAL1.isNatural i)
    (hle : i ≤ᵉ len q) : len (cut q i) = i :=
  (th17 hq hi hle rfl).1

/-- `FINSEQ_1:def 16` — `R[*]`: reflexive-transitive closure of relation `R` on `field R`. -/
def hasPath (R x y : TarskiSet.{u}) : Prop :=
  ∃ p : TarskiSet.{u}, isFinSequence p ∧ FUNCT_3.one ≤ᵉ len p ∧
    FUNCT_1.apply p FUNCT_3.one = x ∧ FUNCT_1.apply p (len p) = y ∧
    ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i <ᵉ len p →
      TARSKI.pair (FUNCT_1.apply p i) (FUNCT_1.apply p (i +ᶜ FUNCT_3.one)) ∈ R

theorem transClosure_exists (R : TarskiSet.{u}) :
    ∃ S : TarskiSet.{u}, RELAT_1.isRelation S ∧
      ∀ x y, TARSKI.pair x y ∈ S ↔ x ∈ RELAT_1.field R ∧ y ∈ RELAT_1.field R ∧ hasPath R x y := by
  let U := ZFMISC_1.product (RELAT_1.field R) (RELAT_1.field R)
  obtain ⟨S, hS⟩ := XBOOLE_0.sch_separation U (fun z => ∃ x y, z = TARSKI.pair x y ∧ hasPath R x y)
  refine ⟨S, fun z hz => ?_, fun x y => ?_⟩
  · obtain ⟨_, x, y, rfl, _⟩ := (hS z).mp hz; exact ⟨x, y, rfl⟩
  · constructor
    · intro h
      have ⟨hU, a, b, heq, hp⟩ := (hS _).mp h
      have ⟨hx, hy⟩ := ZFMISC_1.th87.mp hU
      have ⟨ea, eb⟩ := XTUPLE_0.th1 heq
      exact ⟨hx, hy, ea ▸ eb ▸ hp⟩
    · rintro ⟨hx, hy, hp⟩
      exact (hS _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hy⟩, x, y, rfl, hp⟩

noncomputable def transClosure (R : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (transClosure_exists R)

theorem def16 (R : TarskiSet.{u}) :
    RELAT_1.isRelation (transClosure R) ∧
    ∀ x y, TARSKI.pair x y ∈ transClosure R ↔
      x ∈ RELAT_1.field R ∧ y ∈ RELAT_1.field R ∧
      ∃ p : TarskiSet.{u}, isFinSequence p ∧ FUNCT_3.one ≤ᵉ len p ∧
        FUNCT_1.apply p FUNCT_3.one = x ∧ FUNCT_1.apply p (len p) = y ∧
        ∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i <ᵉ len p →
          TARSKI.pair (FUNCT_1.apply p i) (FUNCT_1.apply p (i +ᶜ FUNCT_3.one)) ∈ R :=
  Classical.choose_spec (transClosure_exists R)

/-- `FINSEQ_1:62` — `D1 ⊆ D2 → D1* ⊆ D2*`. -/
theorem th62 {D1 D2 : TarskiSet.{u}} (h : D1 ⊆ D2) : finSeqs D1 ⊆ finSeqs D2 := by
  intro x hx
  have hx1 := (def11 D1 x).mp hx
  exact (def11 D2 x).mpr ⟨hx1.1, XBOOLE_1.th1 hx1.2 h⟩

/-- `FINSEQ_1:63` — `p ⊆ q → len p ≤ len q`. -/
theorem th63 {p q : TarskiSet.{u}} (hp : isFinSequence p) (hq : isFinSequence q)
    (hsub : p ⊆ q) : len p ≤ᵉ len q := by
  have hd : RELAT_1.dom p ⊆ RELAT_1.dom q := (RELAT_1.th11 hsub).1
  rw [← def3 hp, ← def3 hq] at hd
  exact (th5 (len_isNatural hp) (len_isNatural hq)).mpr hd

/-- `FINSEQ_1:64` — `1 ≤ i ∧ i ≤ len p → (p ^ q).i = p.i`. -/
theorem th64 {p q i : TarskiSet.{u}} (hp : isFinSequence p) (hq : isFinSequence q)
    (hi : ORDINAL1.isNatural i) (h1 : FUNCT_3.one ≤ᵉ i) (h2 : i ≤ᵉ len p) :
    FUNCT_1.apply (p ^ᶠ q) i = FUNCT_1.apply p i :=
  (def7 hp hq).2.1 i ((def3 hp) ▸ (th1 hi).mpr ⟨h1, h2⟩)

/-- `FINSEQ_1:65` — `1 ≤ i ∧ i ≤ len q → (p ^ q).(len p + i) = q.i`. -/
theorem th65 {p q i : TarskiSet.{u}} (hp : isFinSequence p) (hq : isFinSequence q)
    (hi : ORDINAL1.isNatural i) (h1 : FUNCT_3.one ≤ᵉ i) (h2 : i ≤ᵉ len q) :
    FUNCT_1.apply (p ^ᶠ q) (len p +ᶜ i) = FUNCT_1.apply q i :=
  (def7 hp hq).2.2 i ((def3 hq) ▸ (th1 hi).mpr ⟨h1, h2⟩)

/-- `FINSEQ_1:sch 8` (`FinSegRng`) — `{ F(i) | i ∈ NAT, m ≤ i ∧ i ≤ n ∧ P(i) }` is finite. -/
theorem sch_FinSegRng {m n : TarskiSet.{u}} (_hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (F : TarskiSet.{u} → TarskiSet.{u}) (P : TarskiSet.{u} → Prop) :
    ∀ X : TarskiSet.{u},
      (∀ x, x ∈ X ↔ ∃ i, ORDINAL1.isNatural i ∧ m ≤ᵉ i ∧ i ≤ᵉ n ∧ P i ∧ x = F i) →
      FINSET_1.isFinite X := by
  intro X hX
  -- X is a subset of image of (Seg n ∪ {∅}) under F!
  let S := Seg n ∪ TARSKI.singleton (∅ : TarskiSet.{u})
  have hSfin : FINSET_1.isFinite S := FINSET_1.union_isFinite (seg_isFinite hn) (FINSET_1.singleton_isFinite ∅)
  obtain ⟨f, hfun, hdom, hval⟩ := FUNCT_1.sch_Lambda S F
  have hsub : X ⊆ RELAT_1.rng f := by
    intro x hx
    obtain ⟨i, hi, _, hin, _, rfl⟩ := (hX x).mp hx
    have hiS : i ∈ S := by
      by_cases h0 : i = ∅
      · rw [h0]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
      · exact (XBOOLE_0.def3 _ _ i).mpr (Or.inl ((th1 hi).mpr ⟨ge_one_of_ne_zero hi h0, hin⟩))
    rw [← hval i hiS]
    exact (FUNCT_1.def3 hfun.2).mpr ⟨i, hdom.symm ▸ hiS, rfl⟩
  have hrfin : FINSET_1.isFinite (RELAT_1.rng f) := by
    rw [← RELAT_1.th113, hdom]; exact FINSET_1.th5 hfun hSfin
  exact FINSET_1.th1 hsub hrfin

/-! ### `Th66`–`Th71` — Length and entries of 4- to 9-element concatenations -/

private theorem append_singleton_props {p x k : TarskiSet.{u}}
    (hp : isFinSequence p) (_hk : ORDINAL1.isNatural k) (hlen : len p = k) :
    len (p ^ᶠ singletonSeq x) = k +ᶜ FUNCT_3.one ∧
    FUNCT_1.apply (p ^ᶠ singletonSeq x) (k +ᶜ FUNCT_3.one) = x ∧
    (∀ i, ORDINAL1.isNatural i → FUNCT_3.one ≤ᵉ i → i ≤ᵉ k →
      FUNCT_1.apply (p ^ᶠ singletonSeq x) i = FUNCT_1.apply p i) :=
  ⟨by rw [th22 hp (singletonSeq_isFinSequence x), hlen, len_singletonSeq],
   by rw [← hlen]; exact th42 hp x,
   fun i hi h1 hik => th64 hp (singletonSeq_isFinSequence x) hi h1 (hlen ▸ hik)⟩

private theorem one_le_num2 : FUNCT_3.one ≤ᵉ CARD_1.num2 := by
  rw [num2_eq]; exact NAT_1.th11 one_isNatural one_isNatural
private theorem num2_le_num3 : CARD_1.num2 ≤ᵉ CARD_1.num3 := by
  rw [num3_eq]; exact NAT_1.th11 num2_isNat one_isNatural
private theorem num3_le_num4 : CARD_1.num3 ≤ᵉ CARD_1.num4 := by
  rw [num4_eq]; exact NAT_1.th11 num3_isNat one_isNatural
private theorem num4_le_num5 : CARD_1.num4 ≤ᵉ CARD_1.num5 := by
  rw [num5_eq]; exact NAT_1.th11 num4_isNat one_isNatural
private theorem num5_le_num6 : CARD_1.num5 ≤ᵉ CARD_1.num6 := by
  rw [num6_eq]; exact NAT_1.th11 num5_isNat one_isNatural
private theorem num6_le_num7 : CARD_1.num6 ≤ᵉ CARD_1.num7 := by
  rw [num7_eq]; exact NAT_1.th11 num6_isNat one_isNatural
private theorem num7_le_num8 : CARD_1.num7 ≤ᵉ CARD_1.num8 := by
  rw [num8_eq]; exact NAT_1.th11 num7_isNat one_isNatural

/-- `FINSEQ_1:66` — 4-element concatenation. -/
theorem th66 {x1 x2 x3 x4 p : TarskiSet.{u}}
    (hp : p = ((singletonSeq x1 ^ᶠ singletonSeq x2) ^ᶠ singletonSeq x3) ^ᶠ singletonSeq x4) :
    len p = CARD_1.num4 ∧
    FUNCT_1.apply p FUNCT_3.one = x1 ∧ FUNCT_1.apply p CARD_1.num2 = x2 ∧
    FUNCT_1.apply p CARD_1.num3 = x3 ∧ FUNCT_1.apply p CARD_1.num4 = x4 := by
  subst hp
  have h3 := (th45 (tripleSeq_isFinSequence x1 x2 x3)).mp rfl
  obtain ⟨hl, h4, hprev⟩ := append_singleton_props (tripleSeq_isFinSequence x1 x2 x3) num3_isNat h3.1
  have h13 : FUNCT_3.one ≤ᵉ CARD_1.num3 := le_trans_nat one_isNatural num2_isNat num3_isNat one_le_num2 num2_le_num3
  refine ⟨hl.trans num4_eq.symm,
    (hprev _ one_isNatural (le_refl_nat one_isNatural) h13).trans h3.2.1,
    (hprev _ num2_isNat one_le_num2 num2_le_num3).trans h3.2.2.1,
    (hprev _ num3_isNat h13 (le_refl_nat num3_isNat)).trans h3.2.2.2,
    num4_eq.symm ▸ h4⟩

/-- `FINSEQ_1:67` — 5-element concatenation. -/
theorem th67 {x1 x2 x3 x4 x5 p : TarskiSet.{u}}
    (hp : p = (((singletonSeq x1 ^ᶠ singletonSeq x2) ^ᶠ singletonSeq x3) ^ᶠ singletonSeq x4) ^ᶠ singletonSeq x5) :
    len p = CARD_1.num5 ∧
    FUNCT_1.apply p FUNCT_3.one = x1 ∧ FUNCT_1.apply p CARD_1.num2 = x2 ∧
    FUNCT_1.apply p CARD_1.num3 = x3 ∧ FUNCT_1.apply p CARD_1.num4 = x4 ∧
    FUNCT_1.apply p CARD_1.num5 = x5 := by
  subst hp
  have hp4 : isFinSequence (((singletonSeq x1 ^ᶠ singletonSeq x2) ^ᶠ singletonSeq x3) ^ᶠ singletonSeq x4) :=
    concat_isFinSequence (tripleSeq_isFinSequence x1 x2 x3) (singletonSeq_isFinSequence x4)
  have h4 := th66 (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) rfl
  obtain ⟨hl, h5, hprev⟩ := append_singleton_props hp4 num4_isNat h4.1
  have h13 := le_trans_nat one_isNatural num2_isNat num3_isNat one_le_num2 num2_le_num3
  have h14 := le_trans_nat one_isNatural num3_isNat num4_isNat h13 num3_le_num4
  have h24 := le_trans_nat num2_isNat num3_isNat num4_isNat num2_le_num3 num3_le_num4
  refine ⟨hl.trans num5_eq.symm,
    (hprev _ one_isNatural (le_refl_nat one_isNatural) h14).trans h4.2.1,
    (hprev _ num2_isNat one_le_num2 h24).trans h4.2.2.1,
    (hprev _ num3_isNat h13 num3_le_num4).trans h4.2.2.2.1,
    (hprev _ num4_isNat h14 (le_refl_nat num4_isNat)).trans h4.2.2.2.2,
    num5_eq.symm ▸ h5⟩

/-- `FINSEQ_1:68` — 6-element concatenation. -/
theorem th68 {x1 x2 x3 x4 x5 x6 p : TarskiSet.{u}}
    (hp : p = ((((singletonSeq x1 ^ᶠ singletonSeq x2) ^ᶠ singletonSeq x3) ^ᶠ singletonSeq x4) ^ᶠ singletonSeq x5) ^ᶠ singletonSeq x6) :
    len p = CARD_1.num6 ∧
    FUNCT_1.apply p FUNCT_3.one = x1 ∧ FUNCT_1.apply p CARD_1.num2 = x2 ∧
    FUNCT_1.apply p CARD_1.num3 = x3 ∧ FUNCT_1.apply p CARD_1.num4 = x4 ∧
    FUNCT_1.apply p CARD_1.num5 = x5 ∧ FUNCT_1.apply p CARD_1.num6 = x6 := by
  subst hp
  have hp5 : isFinSequence ((((singletonSeq x1 ^ᶠ singletonSeq x2) ^ᶠ singletonSeq x3) ^ᶠ singletonSeq x4) ^ᶠ singletonSeq x5) :=
    concat_isFinSequence (concat_isFinSequence (tripleSeq_isFinSequence x1 x2 x3) (singletonSeq_isFinSequence x4)) (singletonSeq_isFinSequence x5)
  have h5 := th67 (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) rfl
  obtain ⟨hl, h6, hprev⟩ := append_singleton_props hp5 num5_isNat h5.1
  have h13 := le_trans_nat one_isNatural num2_isNat num3_isNat one_le_num2 num2_le_num3
  have h14 := le_trans_nat one_isNatural num3_isNat num4_isNat h13 num3_le_num4
  have h15 := le_trans_nat one_isNatural num4_isNat num5_isNat h14 num4_le_num5
  have h25 := le_trans_nat num2_isNat num4_isNat num5_isNat (le_trans_nat num2_isNat num3_isNat num4_isNat num2_le_num3 num3_le_num4) num4_le_num5
  have h35 := le_trans_nat num3_isNat num4_isNat num5_isNat num3_le_num4 num4_le_num5
  refine ⟨hl.trans num6_eq.symm,
    (hprev _ one_isNatural (le_refl_nat one_isNatural) h15).trans h5.2.1,
    (hprev _ num2_isNat one_le_num2 h25).trans h5.2.2.1,
    (hprev _ num3_isNat h13 h35).trans h5.2.2.2.1,
    (hprev _ num4_isNat h14 num4_le_num5).trans h5.2.2.2.2.1,
    (hprev _ num5_isNat h15 (le_refl_nat num5_isNat)).trans h5.2.2.2.2.2,
    num6_eq.symm ▸ h6⟩

/-- `FINSEQ_1:69` — 7-element concatenation. -/
theorem th69 {x1 x2 x3 x4 x5 x6 x7 p : TarskiSet.{u}}
    (hp : p = (((((singletonSeq x1 ^ᶠ singletonSeq x2) ^ᶠ singletonSeq x3) ^ᶠ singletonSeq x4) ^ᶠ singletonSeq x5) ^ᶠ singletonSeq x6) ^ᶠ singletonSeq x7) :
    len p = CARD_1.num7 ∧
    FUNCT_1.apply p FUNCT_3.one = x1 ∧ FUNCT_1.apply p CARD_1.num2 = x2 ∧
    FUNCT_1.apply p CARD_1.num3 = x3 ∧ FUNCT_1.apply p CARD_1.num4 = x4 ∧
    FUNCT_1.apply p CARD_1.num5 = x5 ∧ FUNCT_1.apply p CARD_1.num6 = x6 ∧
    FUNCT_1.apply p CARD_1.num7 = x7 := by
  subst hp
  have hp6 : isFinSequence (((((singletonSeq x1 ^ᶠ singletonSeq x2) ^ᶠ singletonSeq x3) ^ᶠ singletonSeq x4) ^ᶠ singletonSeq x5) ^ᶠ singletonSeq x6) :=
    concat_isFinSequence (concat_isFinSequence (concat_isFinSequence (tripleSeq_isFinSequence x1 x2 x3) (singletonSeq_isFinSequence x4)) (singletonSeq_isFinSequence x5)) (singletonSeq_isFinSequence x6)
  have h6 := th68 (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) rfl
  obtain ⟨hl, h7, hprev⟩ := append_singleton_props hp6 num6_isNat h6.1
  have h13 := le_trans_nat one_isNatural num2_isNat num3_isNat one_le_num2 num2_le_num3
  have h14 := le_trans_nat one_isNatural num3_isNat num4_isNat h13 num3_le_num4
  have h15 := le_trans_nat one_isNatural num4_isNat num5_isNat h14 num4_le_num5
  have h16 := le_trans_nat one_isNatural num5_isNat num6_isNat h15 num5_le_num6
  have h26 := le_trans_nat num2_isNat num5_isNat num6_isNat (le_trans_nat num2_isNat num4_isNat num5_isNat (le_trans_nat num2_isNat num3_isNat num4_isNat num2_le_num3 num3_le_num4) num4_le_num5) num5_le_num6
  have h36 := le_trans_nat num3_isNat num5_isNat num6_isNat (le_trans_nat num3_isNat num4_isNat num5_isNat num3_le_num4 num4_le_num5) num5_le_num6
  have h46 := le_trans_nat num4_isNat num5_isNat num6_isNat num4_le_num5 num5_le_num6
  refine ⟨hl.trans num7_eq.symm,
    (hprev _ one_isNatural (le_refl_nat one_isNatural) h16).trans h6.2.1,
    (hprev _ num2_isNat one_le_num2 h26).trans h6.2.2.1,
    (hprev _ num3_isNat h13 h36).trans h6.2.2.2.1,
    (hprev _ num4_isNat h14 h46).trans h6.2.2.2.2.1,
    (hprev _ num5_isNat h15 num5_le_num6).trans h6.2.2.2.2.2.1,
    (hprev _ num6_isNat h16 (le_refl_nat num6_isNat)).trans h6.2.2.2.2.2.2,
    num7_eq.symm ▸ h7⟩

/-- `FINSEQ_1:70` — 8-element concatenation. -/
theorem th70 {x1 x2 x3 x4 x5 x6 x7 x8 p : TarskiSet.{u}}
    (hp : p = ((((((singletonSeq x1 ^ᶠ singletonSeq x2) ^ᶠ singletonSeq x3) ^ᶠ singletonSeq x4) ^ᶠ singletonSeq x5) ^ᶠ singletonSeq x6) ^ᶠ singletonSeq x7) ^ᶠ singletonSeq x8) :
    len p = CARD_1.num8 ∧
    FUNCT_1.apply p FUNCT_3.one = x1 ∧ FUNCT_1.apply p CARD_1.num2 = x2 ∧
    FUNCT_1.apply p CARD_1.num3 = x3 ∧ FUNCT_1.apply p CARD_1.num4 = x4 ∧
    FUNCT_1.apply p CARD_1.num5 = x5 ∧ FUNCT_1.apply p CARD_1.num6 = x6 ∧
    FUNCT_1.apply p CARD_1.num7 = x7 ∧ FUNCT_1.apply p CARD_1.num8 = x8 := by
  subst hp
  have hp7 : isFinSequence ((((((singletonSeq x1 ^ᶠ singletonSeq x2) ^ᶠ singletonSeq x3) ^ᶠ singletonSeq x4) ^ᶠ singletonSeq x5) ^ᶠ singletonSeq x6) ^ᶠ singletonSeq x7) :=
    concat_isFinSequence (concat_isFinSequence (concat_isFinSequence (concat_isFinSequence (tripleSeq_isFinSequence x1 x2 x3) (singletonSeq_isFinSequence x4)) (singletonSeq_isFinSequence x5)) (singletonSeq_isFinSequence x6)) (singletonSeq_isFinSequence x7)
  have h7 := th69 (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) rfl
  obtain ⟨hl, h8, hprev⟩ := append_singleton_props hp7 num7_isNat h7.1
  have h13 := le_trans_nat one_isNatural num2_isNat num3_isNat one_le_num2 num2_le_num3
  have h14 := le_trans_nat one_isNatural num3_isNat num4_isNat h13 num3_le_num4
  have h15 := le_trans_nat one_isNatural num4_isNat num5_isNat h14 num4_le_num5
  have h16 := le_trans_nat one_isNatural num5_isNat num6_isNat h15 num5_le_num6
  have h17 := le_trans_nat one_isNatural num6_isNat num7_isNat h16 num6_le_num7
  have h27 := le_trans_nat num2_isNat num6_isNat num7_isNat (le_trans_nat num2_isNat num5_isNat num6_isNat (le_trans_nat num2_isNat num4_isNat num5_isNat (le_trans_nat num2_isNat num3_isNat num4_isNat num2_le_num3 num3_le_num4) num4_le_num5) num5_le_num6) num6_le_num7
  have h37 := le_trans_nat num3_isNat num6_isNat num7_isNat (le_trans_nat num3_isNat num5_isNat num6_isNat (le_trans_nat num3_isNat num4_isNat num5_isNat num3_le_num4 num4_le_num5) num5_le_num6) num6_le_num7
  have h47 := le_trans_nat num4_isNat num6_isNat num7_isNat (le_trans_nat num4_isNat num5_isNat num6_isNat num4_le_num5 num5_le_num6) num6_le_num7
  have h57 := le_trans_nat num5_isNat num6_isNat num7_isNat num5_le_num6 num6_le_num7
  refine ⟨hl.trans num8_eq.symm,
    (hprev _ one_isNatural (le_refl_nat one_isNatural) h17).trans h7.2.1,
    (hprev _ num2_isNat one_le_num2 h27).trans h7.2.2.1,
    (hprev _ num3_isNat h13 h37).trans h7.2.2.2.1,
    (hprev _ num4_isNat h14 h47).trans h7.2.2.2.2.1,
    (hprev _ num5_isNat h15 h57).trans h7.2.2.2.2.2.1,
    (hprev _ num6_isNat h16 num6_le_num7).trans h7.2.2.2.2.2.2.1,
    (hprev _ num7_isNat h17 (le_refl_nat num7_isNat)).trans h7.2.2.2.2.2.2.2,
    num8_eq.symm ▸ h8⟩

/-- `FINSEQ_1:71` — 9-element concatenation. -/
theorem th71 {x1 x2 x3 x4 x5 x6 x7 x8 x9 p : TarskiSet.{u}}
    (hp : p = (((((((singletonSeq x1 ^ᶠ singletonSeq x2) ^ᶠ singletonSeq x3) ^ᶠ singletonSeq x4) ^ᶠ singletonSeq x5) ^ᶠ singletonSeq x6) ^ᶠ singletonSeq x7) ^ᶠ singletonSeq x8) ^ᶠ singletonSeq x9) :
    len p = CARD_1.num9 ∧
    FUNCT_1.apply p FUNCT_3.one = x1 ∧ FUNCT_1.apply p CARD_1.num2 = x2 ∧
    FUNCT_1.apply p CARD_1.num3 = x3 ∧ FUNCT_1.apply p CARD_1.num4 = x4 ∧
    FUNCT_1.apply p CARD_1.num5 = x5 ∧ FUNCT_1.apply p CARD_1.num6 = x6 ∧
    FUNCT_1.apply p CARD_1.num7 = x7 ∧ FUNCT_1.apply p CARD_1.num8 = x8 ∧
    FUNCT_1.apply p CARD_1.num9 = x9 := by
  subst hp
  have hp8 : isFinSequence (((((((singletonSeq x1 ^ᶠ singletonSeq x2) ^ᶠ singletonSeq x3) ^ᶠ singletonSeq x4) ^ᶠ singletonSeq x5) ^ᶠ singletonSeq x6) ^ᶠ singletonSeq x7) ^ᶠ singletonSeq x8) :=
    concat_isFinSequence (concat_isFinSequence (concat_isFinSequence (concat_isFinSequence (concat_isFinSequence (tripleSeq_isFinSequence x1 x2 x3) (singletonSeq_isFinSequence x4)) (singletonSeq_isFinSequence x5)) (singletonSeq_isFinSequence x6)) (singletonSeq_isFinSequence x7)) (singletonSeq_isFinSequence x8)
  have h8 := th70 (x1 := x1) (x2 := x2) (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7) (x8 := x8) rfl
  obtain ⟨hl, h9, hprev⟩ := append_singleton_props hp8 num8_isNat h8.1
  have h13 := le_trans_nat one_isNatural num2_isNat num3_isNat one_le_num2 num2_le_num3
  have h14 := le_trans_nat one_isNatural num3_isNat num4_isNat h13 num3_le_num4
  have h15 := le_trans_nat one_isNatural num4_isNat num5_isNat h14 num4_le_num5
  have h16 := le_trans_nat one_isNatural num5_isNat num6_isNat h15 num5_le_num6
  have h17 := le_trans_nat one_isNatural num6_isNat num7_isNat h16 num6_le_num7
  have h18 := le_trans_nat one_isNatural num7_isNat num8_isNat h17 num7_le_num8
  have h28 := le_trans_nat num2_isNat num7_isNat num8_isNat (le_trans_nat num2_isNat num6_isNat num7_isNat (le_trans_nat num2_isNat num5_isNat num6_isNat (le_trans_nat num2_isNat num4_isNat num5_isNat (le_trans_nat num2_isNat num3_isNat num4_isNat num2_le_num3 num3_le_num4) num4_le_num5) num5_le_num6) num6_le_num7) num7_le_num8
  have h38 := le_trans_nat num3_isNat num7_isNat num8_isNat (le_trans_nat num3_isNat num6_isNat num7_isNat (le_trans_nat num3_isNat num5_isNat num6_isNat (le_trans_nat num3_isNat num4_isNat num5_isNat num3_le_num4 num4_le_num5) num5_le_num6) num6_le_num7) num7_le_num8
  have h48 := le_trans_nat num4_isNat num7_isNat num8_isNat (le_trans_nat num4_isNat num6_isNat num7_isNat (le_trans_nat num4_isNat num5_isNat num6_isNat num4_le_num5 num5_le_num6) num6_le_num7) num7_le_num8
  have h58 := le_trans_nat num5_isNat num7_isNat num8_isNat (le_trans_nat num5_isNat num6_isNat num7_isNat num5_le_num6 num6_le_num7) num7_le_num8
  have h68 := le_trans_nat num6_isNat num7_isNat num8_isNat num6_le_num7 num7_le_num8
  refine ⟨hl.trans num9_eq.symm,
    (hprev _ one_isNatural (le_refl_nat one_isNatural) h18).trans h8.2.1,
    (hprev _ num2_isNat one_le_num2 h28).trans h8.2.2.1,
    (hprev _ num3_isNat h13 h38).trans h8.2.2.2.1,
    (hprev _ num4_isNat h14 h48).trans h8.2.2.2.2.1,
    (hprev _ num5_isNat h15 h58).trans h8.2.2.2.2.2.1,
    (hprev _ num6_isNat h16 h68).trans h8.2.2.2.2.2.2.1,
    (hprev _ num7_isNat h17 num7_le_num8).trans h8.2.2.2.2.2.2.2.1,
    (hprev _ num8_isNat h18 (le_refl_nat num8_isNat)).trans h8.2.2.2.2.2.2.2.2,
    num9_eq.symm ▸ h9⟩

/-- `FINSEQ_1:76` — `<*a*> = <*b*> → a = b`. -/
theorem th76 {a b : TarskiSet.{u}} (h : singletonSeq a = singletonSeq b) : a = b := by
  have h1 := ((th40 (singletonSeq_isFinSequence a)).mp h).2
  rwa [(def8 a).2] at h1

/-- `FINSEQ_1:77` — `<*a, b*> = <*c, d*> → a = c ∧ b = d`. -/
theorem th77 {a b c d : TarskiSet.{u}} (h : pairSeq a b = pairSeq c d) : a = c ∧ b = d := by
  have h1 := (th44 (pairSeq_isFinSequence a b)).mp h
  have h0 := (th44 (pairSeq_isFinSequence a b)).mp rfl
  exact ⟨h0.2.1.symm.trans h1.2.1, h0.2.2.symm.trans h1.2.2⟩

/-- `FINSEQ_1:78` — `<*a, b, c*> = <*d, e, f*> → a = d ∧ b = e ∧ c = f`. -/
theorem th78 {a b c d e f : TarskiSet.{u}} (h : tripleSeq a b c = tripleSeq d e f) :
    a = d ∧ b = e ∧ c = f := by
  have h1 := (th45 (tripleSeq_isFinSequence a b c)).mp h
  have h0 := (th45 (tripleSeq_isFinSequence a b c)).mp rfl
  exact ⟨h0.2.1.symm.trans h1.2.1, h0.2.2.1.symm.trans h1.2.2.1, h0.2.2.2.symm.trans h1.2.2.2⟩

/-- `FINSEQ_1:79` — `q = p | Seg n → len q ≤ len p`. -/
theorem th79 {p q n : TarskiSet.{u}} (hp : isFinSequence p) (hn : ORDINAL1.isNatural n)
    (hq : q = RELAT_1.restrict p (Seg n)) : len q ≤ᵉ len p := by
  subst hq
  exact th63 (th15 hp hn) hp (RELAT_1.th59 (R := p) (X := Seg n))

/-- `FINSEQ_1:80` — `r = p | Seg n → ∃ q : FinSequence, p = r ^ q`. -/
theorem th80 {p r n : TarskiSet.{u}} (hp : isFinSequence p) (hn : ORDINAL1.isNatural n)
    (hr : r = RELAT_1.restrict p (Seg n)) :
    ∃ q : TarskiSet.{u}, isFinSequence q ∧ p = r ^ᶠ q := by
  subst hr
  have hr_fs := th15 hp hn
  have hle : len (RELAT_1.restrict p (Seg n)) ≤ᵉ len p := th79 hp hn rfl
  have hm := sub_isNatural (len_isNatural hp) (len_isNatural hr_fs) hle
  obtain ⟨q, hq, hqlen, hqval⟩ := sch_SeqLambda hm (fun k => FUNCT_1.apply p (len (RELAT_1.restrict p (Seg n)) +ᶜ k))
  refine ⟨q, hq, ?_⟩
  have hrq := concat_isFinSequence hr_fs hq
  have hlen_eq : len p = len (RELAT_1.restrict p (Seg n) ^ᶠ q) := by
    rw [th22 hr_fs hq, hqlen, add_comm_nat (len_isNatural hr_fs) hm]
    exact XCMPLX_1.th27 (nat_isComplex (len_isNatural hp)) (nat_isComplex (len_isNatural hr_fs))
  refine th14 hp hrq hlen_eq fun k hk h1k hkl => ?_
  have hkd : k ∈ RELAT_1.dom (RELAT_1.restrict p (Seg n) ^ᶠ q) := (def3 hrq) ▸ (th1 hk).mpr ⟨h1k, hlen_eq ▸ hkl⟩
  rcases th25 hr_fs hq hk hkd with hkr | ⟨j, _, hjq, rfl⟩
  · rw [(def7 hr_fs hq).2.1 k hkr, FUNCT_1.th47 hp.1.2 hkr]
  · rw [(def7 hr_fs hq).2.2 j hjq, hqval j hjq]

/-- `FINSEQ_1:81` — `card M1 = 0 ∧ card M2 = 0 → M1 = M2`. -/
theorem th81 {M1 M2 : TarskiSet.{u}}
    (h1 : CARD_1.card M1 = (∅ : TarskiSet.{u})) (h2 : CARD_1.card M2 = (∅ : TarskiSet.{u})) :
    M1 = M2 := by
  have e1 : M1 = ∅ := Classical.byContradiction fun hne => by
    obtain ⟨f, _, _, hfd, hfr⟩ := (WELLORD2.are_equipotent_fun M1 (CARD_1.card M1)).mp (CARD_1.def2 M1)
    rw [h1] at hfr
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hne
    obtain ⟨y, hy⟩ := (RELAT_1.dom_iff f x).mp (hfd.symm ▸ hx)
    exact (XBOOLE_0.empty_iff y).mp (hfr ▸ (RELAT_1.rng_iff f y).mpr ⟨x, hy⟩)
  have e2 : M2 = ∅ := Classical.byContradiction fun hne => by
    obtain ⟨f, _, _, hfd, hfr⟩ := (WELLORD2.are_equipotent_fun M2 (CARD_1.card M2)).mp (CARD_1.def2 M2)
    rw [h2] at hfr
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hne
    obtain ⟨y, hy⟩ := (RELAT_1.dom_iff f x).mp (hfd.symm ▸ hx)
    exact (XBOOLE_0.empty_iff y).mp (hfr ▸ (RELAT_1.rng_iff f y).mpr ⟨x, hy⟩)
  exact e1.trans e2.symm

/-- `FINSEQ_1:82` — `m ≤ n → (p | n) | m = p | m`. -/
theorem th82 {p n m : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (hle : m ≤ᵉ n) : cut (cut p n) m = cut p m := by
  unfold cut
  exact RELAT_1.th74 ((th5 hm hn).mp hle)

/-- `FINSEQ_1:def 18` — `X is FinSequence-membered ↔ ∀ x ∈ X, x is FinSequence`. -/
def isFinSequenceMembered (X : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ X → isFinSequence x

theorem def18 (X : TarskiSet.{u}) :
    isFinSequenceMembered X ↔ ∀ x, x ∈ X → isFinSequence x := Iff.rfl

theorem empty_isFinSequenceMembered : isFinSequenceMembered (∅ : TarskiSet.{u}) :=
  fun x hx => ((XBOOLE_0.empty_iff x).mp hx).elim

theorem finSeqs_isFinSequenceMembered (X : TarskiSet.{u}) : isFinSequenceMembered (finSeqs X) :=
  fun x hx => ((def11 X x).mp hx).1

theorem subset_isFinSequenceMembered {X Y : TarskiSet.{u}}
    (hX : isFinSequenceMembered X) (hYX : Y ⊆ X) : isFinSequenceMembered Y :=
  fun x hx => hX x (hYX x hx)

/-- `FINSEQ_1:84` — `f ∈ D* ∧ x ∈ dom f → f.x ∈ D`. -/
theorem th84 {D f x : TarskiSet.{u}} (hf : f ∈ finSeqs D) (hx : x ∈ RELAT_1.dom f) :
    FUNCT_1.apply f x ∈ D := by
  have h := (def11 D f).mp hf
  exact h.2 _ ((FUNCT_1.def3 h.1.1.2).mpr ⟨x, hx, rfl⟩)

/-- `FINSEQ_1:85` — Every `FinSequence-membered` set `X` is a subset of `Y*` for some non-empty `Y`. -/
theorem th85 {X : TarskiSet.{u}} (hX : isFinSequenceMembered X) :
    ∃ Y : TarskiSet.{u}, Y ≠ (∅ : TarskiSet.{u}) ∧ X ⊆ finSeqs Y := by
  -- Every f ∈ X has rng f ⊆ union (union (union X))!
  let Y := TARSKI.union (TARSKI.union (TARSKI.union X)) ∪ TARSKI.singleton (∅ : TarskiSet.{u})
  have h0Y : (∅ : TarskiSet.{u}) ∈ Y :=
    (XBOOLE_0.def3 _ _ (∅ : TarskiSet.{u})).mpr (Or.inr ((TARSKI.def1 (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})).mpr rfl))
  refine ⟨Y, fun h0 => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h0 ▸ h0Y), ?_⟩
  intro f hf
  have hfs := hX f hf
  refine (def11 Y f).mpr ⟨hfs, fun y hy => ?_⟩
  obtain ⟨k, hkf⟩ := (RELAT_1.rng_iff f y).mp hy
  -- [k, y] = {{k, y}, {k}} ∈ f ∈ X → y ∈ {k, y} ∈ [k, y] ∈ f ∈ X
  have h1 : TARSKI.upair k y ∈ TARSKI.pair k y := (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  have h2 : y ∈ TARSKI.upair k y := (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  have h3 : TARSKI.pair k y ∈ TARSKI.union X := (TARSKI.def4 X _).mpr ⟨f, hkf, hf⟩
  have h4 : TARSKI.upair k y ∈ TARSKI.union (TARSKI.union X) := (TARSKI.def4 _ _).mpr ⟨TARSKI.pair k y, h1, h3⟩
  have h5 : y ∈ TARSKI.union (TARSKI.union (TARSKI.union X)) := (TARSKI.def4 _ _).mpr ⟨TARSKI.upair k y, h2, h4⟩
  exact (XBOOLE_0.def3 _ _ y).mpr (Or.inl h5)

/-- `FINSEQ_1:86` — `q = p | Seg n → len q ≤ n`. -/
theorem th86 {p q n : TarskiSet.{u}} (hp : isFinSequence p) (hn : ORDINAL1.isNatural n)
    (hq : q = RELAT_1.restrict p (Seg n)) : len q ≤ᵉ n := by
  subst hq
  have hq := th15 hp hn
  have hsub : RELAT_1.dom (RELAT_1.restrict p (Seg n)) ⊆ Seg n := by
    rw [RELAT_1.th61, XBOOLE_0.inter_comm]; exact XBOOLE_1.th17
  rw [← def3 hq] at hsub
  exact (th5 (len_isNatural hq) hn).mpr hsub

/-- `FINSEQ_1:87` — `p = p ^ q ∨ p = q ^ p → q = ∅`. -/
theorem th87 {p q : TarskiSet.{u}} (hp : isFinSequence p) (hq : isFinSequence q)
    (h : p = p ^ᶠ q ∨ p = q ^ᶠ p) : q = (∅ : TarskiSet.{u}) := by
  have hlen : len q = ∅ := by
    rcases h with h1 | h2
    · have e : len p = len p +ᶜ len q := by rw [← th22 hp hq, ← h1]
      exact XCMPLX_1.th3 (nat_isComplex (len_isNatural hp)) (nat_isComplex (len_isNatural hq)) e
    · have e : len p = len p +ᶜ len q := by
        rw [add_comm_nat (len_isNatural hp) (len_isNatural hq), ← th22 hq hp, ← h2]
      exact XCMPLX_1.th3 (nat_isComplex (len_isNatural hp)) (nat_isComplex (len_isNatural hq)) e
  exact RELAT_1.th41 hq.1.1 (Or.inl ((def3 hq).symm.trans (hlen ▸ seg_zero)))

/-- `FINSEQ_1:88` — `p ^ q = <*x*> → (p = <*x*> ∧ q = ∅) ∨ (p = ∅ ∧ q = <*x*>)`. -/
theorem th88 {p q x : TarskiSet.{u}} (hp : isFinSequence p) (hq : isFinSequence q)
    (h : p ^ᶠ q = singletonSeq x) :
    (p = singletonSeq x ∧ q = (∅ : TarskiSet.{u})) ∨ (p = (∅ : TarskiSet.{u}) ∧ q = singletonSeq x) := by
  have hlen : len p +ᶜ len q = FUNCT_3.one := by
    rw [← th22 hp hq, h, len_singletonSeq]
  have hlp_le : len p ≤ᵉ FUNCT_3.one := hlen ▸ NAT_1.th11 (len_isNatural hp) (len_isNatural hq)
  rw [← zero_add_nat one_isNatural] at hlp_le
  rcases NAT_1.th8 (len_isNatural hp) zero_isNatural hlp_le with hp0 | hp1
  · have hpe : len p = ∅ := le_antisymm_nat (len_isNatural hp) zero_isNatural hp0 (NAT_1.th2 (len_isNatural hp))
    have hp_empty : p = ∅ := RELAT_1.th41 hp.1.1 (Or.inl ((def3 hp).symm.trans (hpe ▸ seg_zero)))
    rw [hp_empty, (th34 hq).2] at h
    exact Or.inr ⟨hp_empty, h⟩
  · rw [zero_add_nat one_isNatural] at hp1
    rw [hp1] at hlen
    have hq0 : len q = ∅ := XCMPLX_1.th3 (nat_isComplex one_isNatural) (nat_isComplex (len_isNatural hq)) hlen.symm
    have hq_empty : q = ∅ := RELAT_1.th41 hq.1.1 (Or.inl ((def3 hq).symm.trans (hq0 ▸ seg_zero)))
    rw [hq_empty, (th34 hp).1] at h
    exact Or.inl ⟨h, hq_empty⟩

/-- `FINSEQ_1:89` — `f is n-element FinSequence → dom f = Seg n`. -/
theorem th89 {f n : TarskiSet.{u}} (hf : isFinSequence f) (hn : CARD_1.isNElement n f) :
    RELAT_1.dom f = Seg n := by
  have hlen : len f = n := hn
  exact (def3 hf).symm.trans (hlen ▸ rfl)

/-- `FINSEQ_1:90` — `x ∈ dom <*y*> → x = 1`. -/
theorem th90 {x y : TarskiSet.{u}} (h : x ∈ RELAT_1.dom (singletonSeq y)) : x = FUNCT_3.one := by
  rw [(def8 y).1, th2.{u}.1] at h
  exact (TARSKI.def1 FUNCT_3.one x).mp h

/-! ## Additional cluster registrations -/

theorem concat_nonempty_right {f1 f2 : TarskiSet.{u}}
    (hf1 : isFinSequence f1) (hf2 : isFinSequence f2) (hne : f2 ≠ (∅ : TarskiSet.{u})) :
    f1 ^ᶠ f2 ≠ (∅ : TarskiSet.{u}) :=
  fun h0 => hne (th35 hf1 hf2 h0).2

theorem concat_nonempty_left {f1 f2 : TarskiSet.{u}}
    (hf1 : isFinSequence f1) (hf2 : isFinSequence f2) (hne : f1 ≠ (∅ : TarskiSet.{u})) :
    f1 ^ᶠ f2 ≠ (∅ : TarskiSet.{u}) :=
  fun h0 => hne (th35 hf1 hf2 h0).1

theorem pairSeq_nonempty (x y : TarskiSet.{u}) : pairSeq x y ≠ (∅ : TarskiSet.{u}) :=
  concat_nonempty_left (singletonSeq_isFinSequence x) (singletonSeq_isFinSequence y) (singletonSeq_nonempty x)

theorem tripleSeq_nonempty (x y z : TarskiSet.{u}) : tripleSeq x y z ≠ (∅ : TarskiSet.{u}) :=
  concat_nonempty_left (pairSeq_isFinSequence x y) (singletonSeq_isFinSequence z) (pairSeq_nonempty x y)

theorem concat_isNElement {n m f g : TarskiSet.{u}}
    (hf : isFinSequence f) (hg : isFinSequence g)
    (hfn : CARD_1.isNElement n f) (hgm : CARD_1.isNElement m g) :
    CARD_1.isNElement (n +ᶜ m) (f ^ᶠ g) := by
  have h1 : len f = n := hfn
  have h2 : len g = m := hgm
  show len (f ^ᶠ g) = n +ᶜ m
  rw [th22 hf hg, h1, h2]

theorem increasing_finSequence_isOneToOne {f : TarskiSet.{u}}
    (hf : isFinSequence f) (hinc : VALUED_0.isIncreasing f) :
    FUNCT_1.isOneToOne f := by
  intro x1 x2 hx1 hx2 heq
  have hx1n := mem_omega_nat (dom_subset_NAT hf x1 hx1)
  have hx2n := mem_omega_nat (dom_subset_NAT hf x2 hx2)
  rcases lt_or_ge_nat hx1n hx2n with hlt | hge
  · exact ((hinc x1 x2 (nat_isExtReal hx1n) (nat_isExtReal hx2n) hx1 hx2 hlt).2 heq).elim
  · by_cases h : x1 = x2
    · exact h
    · exact ((hinc x2 x1 (nat_isExtReal hx2n) (nat_isExtReal hx1n) hx2 hx1 ⟨hge, fun e => h e.symm⟩).2 heq.symm).elim

end FINSEQ_1
