module
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_3
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.XXREAL_0
public import MizarCCL.NAT_1
public import MizarCCL.FINSEQ_1

@[expose] public section

namespace ZF_LANG

open TARSKI Classical FINSEQ_1 NAT_1 XXREAL_0 CARD_2

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " ^ᶠ " => FINSEQ_1.concat

/-! # ZF_LANG: A Model of ZF Set Theory Language
    Formalization of Mizar MML article `ZF_LANG` (Grzegorz Bancerek, 1989). -/

-- ============================================================================
-- Small numerals and arithmetic helpers
-- ============================================================================

noncomputable abbrev num0 : TarskiSet.{u} := (∅ : TarskiSet.{u})
noncomputable abbrev num1 : TarskiSet.{u} := FUNCT_3.one
noncomputable def num2 : TarskiSet.{u} := ORDINAL1.succ num1
noncomputable def num3 : TarskiSet.{u} := ORDINAL1.succ num2
noncomputable def num4 : TarskiSet.{u} := ORDINAL1.succ num3
noncomputable def num5 : TarskiSet.{u} := ORDINAL1.succ num4

private theorem omega_isOrd : ORDINAL1.isOrdinal (ORDINAL1.omega : TarskiSet.{u}) :=
  CARD_1.cardinal_isOrdinal CARD_1.omega_isCardinal

private theorem omega_succ {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ORDINAL1.isNatural (ORDINAL1.succ n) :=
  (ORDINAL1.def12 _).mpr ((ORDINAL1.th28 omega_isOrd).mp ORDINAL1.def11.2.2.1 n ((ORDINAL1.def12 n).mp hn))

theorem num0_isNat : ORDINAL1.isNatural (num0 : TarskiSet.{u}) := (ORDINAL1.def12 _).mpr ORDINAL1.def11.2.1
theorem num1_isNat : ORDINAL1.isNatural (num1 : TarskiSet.{u}) := by
  have h : (num1 : TarskiSet.{u}) = ORDINAL1.succ num0 := by
    apply TARSKI.th1; intro x
    simp only [num1, num0, FUNCT_3.one, ORDINAL1.th8, XBOOLE_0.empty_iff, false_or, TARSKI.def1]
  rw [h]; exact omega_succ num0_isNat
theorem num2_isNat : ORDINAL1.isNatural (num2 : TarskiSet.{u}) := omega_succ num1_isNat
theorem num3_isNat : ORDINAL1.isNatural (num3 : TarskiSet.{u}) := omega_succ num2_isNat
theorem num4_isNat : ORDINAL1.isNatural (num4 : TarskiSet.{u}) := omega_succ num3_isNat
theorem num5_isNat : ORDINAL1.isNatural (num5 : TarskiSet.{u}) := omega_succ num4_isNat

private theorem num1_eq_succ_0 : (num1 : TarskiSet.{u}) = ORDINAL1.succ num0 := by
  apply TARSKI.th1; intro x
  simp only [num1, num0, FUNCT_3.one, ORDINAL1.th8, XBOOLE_0.empty_iff, false_or, TARSKI.def1]



private theorem nat_isOrd {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : ORDINAL1.isOrdinal n :=
  ORDINAL1.natural_isOrdinal hn

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  NUMBERS.NAT_sub_REAL n ((ORDINAL1.def12 n).mp hn)

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XCMPLX_0.isComplex n :=
  XREAL_0.real_isComplex (nat_isReal hn)

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XXREAL_0.isExtReal n :=
  XXREAL_0.real_isExtReal (nat_isReal hn)

private theorem not_mem_empty (x : TarskiSet.{u}) (h : x ∈ (∅ : TarskiSet.{u})) : False :=
  (XBOOLE_0.empty_iff x).mp h

private theorem ord_sub_iff {A B : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B) :
    A ⊆ B ↔ A ∈ B ∨ A = B := by
  constructor
  · intro hsub
    rcases ORDINAL1.th14 hA hB with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (ORDINAL1.th5 h hsub)
  · rintro (h | rfl)
    · exact hB.1 A h
    · exact fun _ hx => hx

private theorem nat_le_iff_sub {m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    m ≤ᵉ n ↔ m ⊆ n :=
  NAT_1.th39 hm hn

private theorem nat_lt_iff_mem {m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    m <ᵉ n ↔ m ∈ n :=
  (NAT_1.th44 hm hn).symm

private theorem nat_add_isNat {m n : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    ORDINAL1.isNatural (m +ᶜ n) := NAT_1.add_isNatural hm hn

private theorem nat_add_one {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n +ᶜ num1 = ORDINAL1.succ n := (NAT_1.th38 hn).symm

private theorem nat_add_zero {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n +ᶜ num0 = n := by
  rw [XCMPLX_0.add_real (nat_isReal hn) (nat_isReal num0_isNat), ARYTM_0.th11 (nat_isReal hn) (nat_isReal num0_isNat) rfl]

private theorem one_add_one : (num1 : TarskiSet.{u}) +ᶜ num1 = num2 := nat_add_one num1_isNat

private theorem nat_lt_asymm {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (h1 : a <ᵉ b) (h2 : b <ᵉ a) : False :=
  ORDINAL1.th5 ((nat_lt_iff_mem ha hb).mp h1) ((nat_isOrd ha).1 b ((nat_lt_iff_mem hb ha).mp h2))

private theorem nat_zero_add {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    num0 +ᶜ n = n := by
  rw [XCMPLX_0.add_comm (nat_isComplex num0_isNat) (nat_isComplex hn)]
  exact nat_add_zero hn

private theorem nat_add_assoc {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c) :
    (a +ᶜ b) +ᶜ c = a +ᶜ (b +ᶜ c) :=
  (XCMPLX_1.th1 (nat_isComplex ha) (nat_isComplex hb) (nat_isComplex hc)).symm

private theorem nat_add_comm {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    a +ᶜ b = b +ᶜ a := XCMPLX_0.add_comm (nat_isComplex ha) (nat_isComplex hb)

private theorem nat_sub_eq_of_add {c a b : TarskiSet.{u}}
    (_hc : ORDINAL1.isNatural c) (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (heq : c = a +ᶜ b) : c -ᶜ a = b := by
  rw [heq, nat_add_comm ha hb]
  exact (XCMPLX_1.th26 (nat_isComplex hb) (nat_isComplex ha)).symm

private theorem nat_le_trans {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (nat_isExtReal ha) (nat_isExtReal hb) (nat_isExtReal hc) h1 h2

private theorem nat_add_le_add_left {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h : b ≤ᵉ c) : (a +ᶜ b) ≤ᵉ (a +ᶜ c) := by
  rw [nat_add_comm ha hb, nat_add_comm ha hc]
  exact (XREAL_1.th6 (nat_isReal hb) (nat_isReal hc) (nat_isReal ha)).mp h

private theorem nat_lt_succ (n : TarskiSet.{u}) : n ∈ ORDINAL1.succ n := ORDINAL1.th6 n

private theorem num0_in_1 : (num0 : TarskiSet.{u}) ∈ num1 := by
  have h : (num1 : TarskiSet.{u}) = ORDINAL1.succ num0 := by
    apply TARSKI.th1; intro x
    simp only [num1, num0, FUNCT_3.one, ORDINAL1.th8, XBOOLE_0.empty_iff, false_or, TARSKI.def1]
  rw [h]; exact ORDINAL1.th6 num0
private theorem num1_in_2 : (num1 : TarskiSet.{u}) ∈ num2 := ORDINAL1.th6 num1
private theorem num2_in_3 : (num2 : TarskiSet.{u}) ∈ num3 := ORDINAL1.th6 num2
private theorem num3_in_4 : (num3 : TarskiSet.{u}) ∈ num4 := ORDINAL1.th6 num3
private theorem num4_in_5 : (num4 : TarskiSet.{u}) ∈ num5 := ORDINAL1.th6 num4

private theorem ord_mem_ne {a b : TarskiSet.{u}} (h : a ∈ b) : a ≠ b :=
  fun heq => ORDINAL1.th5 (heq ▸ h) (fun _ hx => hx)

private theorem ord_mem_trans {a b c : TarskiSet.{u}}
    (hc : ORDINAL1.isOrdinal c) (hab : a ∈ b) (hbc : b ∈ c) : a ∈ c :=
  hc.1 b hbc a hab

private theorem num0_ne_num1 : (num0 : TarskiSet.{u}) ≠ num1 := ord_mem_ne num0_in_1
private theorem num0_ne_num2 : (num0 : TarskiSet.{u}) ≠ num2 := ord_mem_ne (ord_mem_trans (nat_isOrd num2_isNat) num0_in_1 num1_in_2)
private theorem num0_ne_num3 : (num0 : TarskiSet.{u}) ≠ num3 := ord_mem_ne (ord_mem_trans (nat_isOrd num3_isNat) (ord_mem_trans (nat_isOrd num2_isNat) num0_in_1 num1_in_2) num2_in_3)
private theorem num0_ne_num4 : (num0 : TarskiSet.{u}) ≠ num4 := ord_mem_ne (ord_mem_trans (nat_isOrd num4_isNat) (ord_mem_trans (nat_isOrd num3_isNat) (ord_mem_trans (nat_isOrd num2_isNat) num0_in_1 num1_in_2) num2_in_3) num3_in_4)
private theorem num1_ne_num2 : (num1 : TarskiSet.{u}) ≠ num2 := ord_mem_ne num1_in_2
private theorem num1_ne_num3 : (num1 : TarskiSet.{u}) ≠ num3 := ord_mem_ne (ord_mem_trans (nat_isOrd num3_isNat) num1_in_2 num2_in_3)
private theorem num1_ne_num4 : (num1 : TarskiSet.{u}) ≠ num4 := ord_mem_ne (ord_mem_trans (nat_isOrd num4_isNat) (ord_mem_trans (nat_isOrd num3_isNat) num1_in_2 num2_in_3) num3_in_4)
private theorem num2_ne_num3 : (num2 : TarskiSet.{u}) ≠ num3 := ord_mem_ne num2_in_3
private theorem num2_ne_num4 : (num2 : TarskiSet.{u}) ≠ num4 := ord_mem_ne (ord_mem_trans (nat_isOrd num4_isNat) num2_in_3 num3_in_4)
private theorem num3_ne_num4 : (num3 : TarskiSet.{u}) ≠ num4 := ord_mem_ne num3_in_4

private theorem len_singleton (x : TarskiSet.{u}) : FINSEQ_1.len (FINSEQ_1.singletonSeq x) = num1 :=
  ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).1

private theorem apply_singleton (x : TarskiSet.{u}) : FUNCT_1.apply (FINSEQ_1.singletonSeq x) num1 = x :=
  ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2

private theorem singleton_isFinSeqOf {D x : TarskiSet.{u}} (hx : x ∈ D) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq x) := by
  refine ⟨FINSEQ_1.singletonSeq_isFinSequence x, ?_⟩
  have hrng := ((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2
  rw [hrng]
  intro y hy
  exact ((TARSKI.singleton_iff x y).mp hy) ▸ hx

private theorem concat_isFinSeqOf {D p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequenceOf D p) (hq : FINSEQ_1.isFinSequenceOf D q) :
    FINSEQ_1.isFinSequenceOf D (p ^ᶠ q) := by
  refine ⟨FINSEQ_1.concat_isFinSequence hp.1 hq.1, ?_⟩
  rw [FINSEQ_1.th31 hp.1 hq.1]
  intro y hy
  rcases (XBOOLE_0.def3 _ _ y).mp hy with h | h
  · exact hp.2 y h
  · exact hq.2 y h

private theorem singleton_inj {x y : TarskiSet.{u}}
    (h : FINSEQ_1.singletonSeq x = FINSEQ_1.singletonSeq y) : x = y := by
  have h1 := apply_singleton x
  rw [h, apply_singleton] at h1
  exact h1.symm

private theorem triple_len (a b c : TarskiSet.{u}) :
    FINSEQ_1.len ((FINSEQ_1.singletonSeq a ^ᶠ FINSEQ_1.singletonSeq b) ^ᶠ FINSEQ_1.singletonSeq c) = num3 := by
  have ha := FINSEQ_1.singletonSeq_isFinSequence a
  have hb := FINSEQ_1.singletonSeq_isFinSequence b
  have hc := FINSEQ_1.singletonSeq_isFinSequence c
  rw [FINSEQ_1.th22 (FINSEQ_1.concat_isFinSequence ha hb) hc, FINSEQ_1.th22 ha hb,
      len_singleton, len_singleton, len_singleton, nat_add_one num1_isNat]
  exact nat_add_one num2_isNat

private theorem triple_apply1 (a b c : TarskiSet.{u}) :
    FUNCT_1.apply ((FINSEQ_1.singletonSeq a ^ᶠ FINSEQ_1.singletonSeq b) ^ᶠ FINSEQ_1.singletonSeq c) num1 = a := by
  have ha := FINSEQ_1.singletonSeq_isFinSequence a
  have hb := FINSEQ_1.singletonSeq_isFinSequence b
  have hc := FINSEQ_1.singletonSeq_isFinSequence c
  rw [FINSEQ_1.th32 ha hb hc]
  exact FINSEQ_1.th41 (FINSEQ_1.concat_isFinSequence hb hc) a

private theorem triple_apply2 (a b c : TarskiSet.{u}) :
    FUNCT_1.apply ((FINSEQ_1.singletonSeq a ^ᶠ FINSEQ_1.singletonSeq b) ^ᶠ FINSEQ_1.singletonSeq c) num2 = b := by
  have ha := FINSEQ_1.singletonSeq_isFinSequence a
  have hb := FINSEQ_1.singletonSeq_isFinSequence b
  have hc := FINSEQ_1.singletonSeq_isFinSequence c
  rw [FINSEQ_1.th32 ha hb hc]
  have hbc := FINSEQ_1.concat_isFinSequence hb hc
  have hlen_bc : FINSEQ_1.len (FINSEQ_1.singletonSeq b ^ᶠ FINSEQ_1.singletonSeq c) = num2 := by
    rw [FINSEQ_1.th22 hb hc, len_singleton, len_singleton]; exact nat_add_one num1_isNat
  have h2le : num2 ≤ᵉ (FINSEQ_1.len (FINSEQ_1.singletonSeq a) +ᶜ FINSEQ_1.len (FINSEQ_1.singletonSeq b ^ᶠ FINSEQ_1.singletonSeq c)) := by
    rw [len_singleton, hlen_bc, nat_add_comm num1_isNat num2_isNat, nat_add_one num2_isNat]
    exact (nat_le_iff_sub num2_isNat num3_isNat).mpr ((nat_isOrd num3_isNat).1 num2 num2_in_3)
  have h1le : (FINSEQ_1.len (FINSEQ_1.singletonSeq a) +ᶜ num1) ≤ᵉ num2 := by
    rw [len_singleton, nat_add_one num1_isNat]
    exact (nat_le_iff_sub num2_isNat num2_isNat).mpr (fun _ hx => hx)
  have h23 := FINSEQ_1.th23 ha hbc num2_isNat h1le h2le
  rw [len_singleton] at h23
  have hsub1 : (num2 -ᶜ num1) = num1 := by
    -- num2 = num1 + 1, so num2 - num1 = 1
    exact nat_sub_eq_of_add num2_isNat num1_isNat num1_isNat (nat_add_one num1_isNat).symm
  rw [h23]
  -- Apply th41 on <*b*> ^ <*c*>
  have harg : (num2 -ᶜ num1) = num1 := hsub1
  rw [harg]
  exact FINSEQ_1.th41 hc b

private theorem triple_apply3 (a b c : TarskiSet.{u}) :
    FUNCT_1.apply ((FINSEQ_1.singletonSeq a ^ᶠ FINSEQ_1.singletonSeq b) ^ᶠ FINSEQ_1.singletonSeq c) num3 = c := by
  have ha := FINSEQ_1.singletonSeq_isFinSequence a
  have hb := FINSEQ_1.singletonSeq_isFinSequence b
  have hc := FINSEQ_1.singletonSeq_isFinSequence c
  have hab := FINSEQ_1.concat_isFinSequence ha hb
  have hlen_ab : FINSEQ_1.len (FINSEQ_1.singletonSeq a ^ᶠ FINSEQ_1.singletonSeq b) = num2 := by
    rw [FINSEQ_1.th22 ha hb, len_singleton, len_singleton]; exact nat_add_one num1_isNat
  have h1 : (FINSEQ_1.len (FINSEQ_1.singletonSeq a ^ᶠ FINSEQ_1.singletonSeq b) +ᶜ num1) ≤ᵉ num3 := by
    rw [hlen_ab, nat_add_one num2_isNat]
    exact (nat_le_iff_sub num3_isNat num3_isNat).mpr (fun _ hx => hx)
  have h2 : num3 ≤ᵉ (FINSEQ_1.len (FINSEQ_1.singletonSeq a ^ᶠ FINSEQ_1.singletonSeq b) +ᶜ FINSEQ_1.len (FINSEQ_1.singletonSeq c)) := by
    rw [hlen_ab, len_singleton, nat_add_one num2_isNat]
    exact (nat_le_iff_sub num3_isNat num3_isNat).mpr (fun _ hx => hx)
  have h23 := FINSEQ_1.th23 hab hc num3_isNat h1 h2
  rw [hlen_ab] at h23
  have hsub : (num3 -ᶜ num2) = num1 :=
    nat_sub_eq_of_add num3_isNat num2_isNat num1_isNat (nat_add_one num2_isNat).symm
  rw [h23, hsub]
  exact apply_singleton c

-- ============================================================================
-- Variables and Formula Constructors (Def1-Def9, Th1-Th4)
-- ============================================================================

/-- `ZF_LANG:def 1` (`Def1`): `VAR = { k ∈ NAT | 5 ≤ k }`. -/
noncomputable def VAR : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation ORDINAL1.omega (fun k => num5 ≤ᵉ k))

theorem mem_VAR {k : TarskiSet.{u}} : k ∈ (VAR : TarskiSet.{u}) ↔ ORDINAL1.isNatural k ∧ num5 ≤ᵉ k :=
  Classical.choose_spec (XBOOLE_0.sch_separation ORDINAL1.omega (fun k => num5 ≤ᵉ k)) k

theorem VAR_subset_NAT : (VAR : TarskiSet.{u}) ⊆ ORDINAL1.omega :=
  fun _ hk => (mem_VAR.mp hk).1

/-- `ZF_LANG` registration 1: `VAR -> non empty`. -/
theorem reg_VAR_nonempty : (VAR : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
  intro h0
  have h5 : num5 ∈ (VAR : TarskiSet.{u}) :=
    mem_VAR.mpr ⟨num5_isNat, (nat_le_iff_sub num5_isNat num5_isNat).mpr (fun _ hx => hx)⟩
  exact not_mem_empty num5 (h0 ▸ h5)

/-- `ZF_LANG:def 2` (`Def2`): `mode Variable is Element of VAR`. -/
def isVariable (x : TarskiSet.{u}) : Prop := x ∈ (VAR : TarskiSet.{u})

theorem isVariable_isNatural {x : TarskiSet.{u}} (hx : isVariable x) : ORDINAL1.isNatural x :=
  (mem_VAR.mp hx).1

/-- `ZF_LANG:def 3` (`Def3`): `x.n = 5 + n`. -/
noncomputable def varX (n : TarskiSet.{u}) : TarskiSet.{u} := num5 +ᶜ n

theorem varX_isVariable {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : isVariable (varX n) :=
  mem_VAR.mpr ⟨nat_add_isNat num5_isNat hn, NAT_1.th11 num5_isNat hn⟩

/-- `ZF_LANG` redefinition: `<*x*> -> FinSequence of NAT` for `x : Variable`. -/
theorem redef_singletonSeq_var {x : TarskiSet.{u}} (hx : isVariable x) :
    FINSEQ_1.isFinSequenceOf ORDINAL1.omega (FINSEQ_1.singletonSeq x) :=
  singleton_isFinSeqOf (isVariable_isNatural hx)

/-- `ZF_LANG:def 4` (`Def4`): `x '=' y = <*0*>^<*x*>^<*y*>`. -/
noncomputable def eqForm (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  (FINSEQ_1.singletonSeq num0 ^ᶠ FINSEQ_1.singletonSeq x) ^ᶠ FINSEQ_1.singletonSeq y

/-- `ZF_LANG:def 5` (`Def5`): `x 'in' y = <*1*>^<*x*>^<*y*>`. -/
noncomputable def inForm (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  (FINSEQ_1.singletonSeq num1 ^ᶠ FINSEQ_1.singletonSeq x) ^ᶠ FINSEQ_1.singletonSeq y

theorem eqForm_isFinSeqOf {x y : TarskiSet.{u}} (hx : isVariable x) (hy : isVariable y) :
    FINSEQ_1.isFinSequenceOf ORDINAL1.omega (eqForm x y) :=
  concat_isFinSeqOf (concat_isFinSeqOf (singleton_isFinSeqOf num0_isNat) (redef_singletonSeq_var hx)) (redef_singletonSeq_var hy)

theorem inForm_isFinSeqOf {x y : TarskiSet.{u}} (hx : isVariable x) (hy : isVariable y) :
    FINSEQ_1.isFinSequenceOf ORDINAL1.omega (inForm x y) :=
  concat_isFinSeqOf (concat_isFinSeqOf (singleton_isFinSeqOf num1_isNat) (redef_singletonSeq_var hx)) (redef_singletonSeq_var hy)

/-- `ZF_LANG:1` (unlabeled): `x '=' y = z '=' t → x = z ∧ y = t`. -/
theorem th1 {x y z t : TarskiSet.{u}} (h : eqForm x y = eqForm z t) : x = z ∧ y = t := by
  have h2 := congrArg (fun p => FUNCT_1.apply p num2) h
  have h3 := congrArg (fun p => FUNCT_1.apply p num3) h
  rw [eqForm, eqForm, triple_apply2, triple_apply2] at h2
  rw [eqForm, eqForm, triple_apply3, triple_apply3] at h3
  exact ⟨h2, h3⟩

/-- `ZF_LANG:2` (unlabeled): `x 'in' y = z 'in' t → x = z ∧ y = t`. -/
theorem th2 {x y z t : TarskiSet.{u}} (h : inForm x y = inForm z t) : x = z ∧ y = t := by
  have h2 := congrArg (fun p => FUNCT_1.apply p num2) h
  have h3 := congrArg (fun p => FUNCT_1.apply p num3) h
  rw [inForm, inForm, triple_apply2, triple_apply2] at h2
  rw [inForm, inForm, triple_apply3, triple_apply3] at h3
  exact ⟨h2, h3⟩

/-- `ZF_LANG:def 6` (`Def6`): `'not' p = <*2*>^p`. -/
noncomputable def negForm (p : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSEQ_1.singletonSeq num2 ^ᶠ p

/-- `ZF_LANG:def 7` (`Def7`): `p '&' q = <*3*>^p^q`. -/
noncomputable def conjForm (p q : TarskiSet.{u}) : TarskiSet.{u} :=
  (FINSEQ_1.singletonSeq num3 ^ᶠ p) ^ᶠ q

/-- `ZF_LANG` unlabeled def: `All(x, p) = <*4*>^<*x*>^p`. -/
noncomputable def allForm (x p : TarskiSet.{u}) : TarskiSet.{u} :=
  (FINSEQ_1.singletonSeq num4 ^ᶠ FINSEQ_1.singletonSeq x) ^ᶠ p

theorem negForm_isFinSeqOf {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf ORDINAL1.omega p) :
    FINSEQ_1.isFinSequenceOf ORDINAL1.omega (negForm p) :=
  concat_isFinSeqOf (singleton_isFinSeqOf num2_isNat) hp

theorem conjForm_isFinSeqOf {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequenceOf ORDINAL1.omega p) (hq : FINSEQ_1.isFinSequenceOf ORDINAL1.omega q) :
    FINSEQ_1.isFinSequenceOf ORDINAL1.omega (conjForm p q) :=
  concat_isFinSeqOf (concat_isFinSeqOf (singleton_isFinSeqOf num3_isNat) hp) hq

theorem allForm_isFinSeqOf {x p : TarskiSet.{u}} (hx : isVariable x)
    (hp : FINSEQ_1.isFinSequenceOf ORDINAL1.omega p) :
    FINSEQ_1.isFinSequenceOf ORDINAL1.omega (allForm x p) :=
  concat_isFinSeqOf (concat_isFinSeqOf (singleton_isFinSeqOf num4_isNat) (redef_singletonSeq_var hx)) hp

/-- `ZF_LANG:3` (`Th3`): `All(x, p) = All(y, q) → x = y ∧ p = q`. -/
theorem th3 {x y p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (h : allForm x p = allForm y q) : x = y ∧ p = q := by
  have h4 := FINSEQ_1.singletonSeq_isFinSequence (num4 : TarskiSet.{u})
  have hx := FINSEQ_1.singletonSeq_isFinSequence x
  have hy := FINSEQ_1.singletonSeq_isFinSequence y
  unfold allForm at h
  rw [FINSEQ_1.th32 h4 hx hp, FINSEQ_1.th32 h4 hy hq] at h
  have h1 : FINSEQ_1.singletonSeq x ^ᶠ p = FINSEQ_1.singletonSeq y ^ᶠ q :=
    FINSEQ_1.th33 (FINSEQ_1.concat_isFinSequence hx hp) (FINSEQ_1.concat_isFinSequence hy hq) h4 (Or.inr h)
  have hxy : x = y := by
    have ha := congrArg (fun r => FUNCT_1.apply r num1) h1
    rwa [FINSEQ_1.th41 hp x, FINSEQ_1.th41 hq y] at ha
  subst hxy
  have hpq : p = q := FINSEQ_1.th33 hp hq hx (Or.inr h1)
  exact ⟨rfl, hpq⟩

/-- Closure predicate for `WFF`. -/
def isWFFClosed (D : TarskiSet.{u}) : Prop :=
  (∀ a, a ∈ D → FINSEQ_1.isFinSequenceOf ORDINAL1.omega a) ∧
  (∀ x y, isVariable x → isVariable y → eqForm x y ∈ D ∧ inForm x y ∈ D) ∧
  (∀ p, p ∈ D → negForm p ∈ D) ∧
  (∀ p q, p ∈ D → q ∈ D → conjForm p q ∈ D) ∧
  (∀ x p, isVariable x → p ∈ D → allForm x p ∈ D)

/-- `ZF_LANG:def 8` (`Def8`): `WFF`, the least set of finite sequences of naturals
    closed under `eqForm`, `inForm`, `negForm`, `conjForm`, `allForm`. -/
noncomputable def WFF : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (FINSEQ_1.finSeqs ORDINAL1.omega)
    (fun a => ∀ D, isWFFClosed D → a ∈ D))

theorem mem_WFF {a : TarskiSet.{u}} :
    a ∈ (WFF : TarskiSet.{u}) ↔ a ∈ FINSEQ_1.finSeqs ORDINAL1.omega ∧ ∀ D, isWFFClosed D → a ∈ D :=
  Classical.choose_spec (XBOOLE_0.sch_separation (FINSEQ_1.finSeqs ORDINAL1.omega)
    (fun a => ∀ D, isWFFClosed D → a ∈ D)) a

theorem WFF_isWFFClosed : isWFFClosed (WFF : TarskiSet.{u}) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact (FINSEQ_1.def11 _ _).mp (mem_WFF.mp ha).1
  · intro x y hx hy
    refine ⟨mem_WFF.mpr ⟨(FINSEQ_1.def11 _ _).mpr (eqForm_isFinSeqOf hx hy), fun D hD => (hD.2.1 x y hx hy).1⟩,
            mem_WFF.mpr ⟨(FINSEQ_1.def11 _ _).mpr (inForm_isFinSeqOf hx hy), fun D hD => (hD.2.1 x y hx hy).2⟩⟩
  · intro p hp
    have hpF := (FINSEQ_1.def11 _ _).mp (mem_WFF.mp hp).1
    exact mem_WFF.mpr ⟨(FINSEQ_1.def11 _ _).mpr (negForm_isFinSeqOf hpF), fun D hD => hD.2.2.1 p ((mem_WFF.mp hp).2 D hD)⟩
  · intro p q hp hq
    have hpF := (FINSEQ_1.def11 _ _).mp (mem_WFF.mp hp).1
    have hqF := (FINSEQ_1.def11 _ _).mp (mem_WFF.mp hq).1
    exact mem_WFF.mpr ⟨(FINSEQ_1.def11 _ _).mpr (conjForm_isFinSeqOf hpF hqF), fun D hD => hD.2.2.2.1 p q ((mem_WFF.mp hp).2 D hD) ((mem_WFF.mp hq).2 D hD)⟩
  · intro x p hx hp
    have hpF := (FINSEQ_1.def11 _ _).mp (mem_WFF.mp hp).1
    exact mem_WFF.mpr ⟨(FINSEQ_1.def11 _ _).mpr (allForm_isFinSeqOf hx hpF), fun D hD => hD.2.2.2.2 x p hx ((mem_WFF.mp hp).2 D hD)⟩

theorem WFF_min {D : TarskiSet.{u}} (hD : isWFFClosed D) : (WFF : TarskiSet.{u}) ⊆ D :=
  fun _ ha => (mem_WFF.mp ha).2 D hD

theorem WFF_nonempty : (WFF : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
  intro h0
  have h5 : isVariable num5 := mem_VAR.mpr ⟨num5_isNat, (nat_le_iff_sub num5_isNat num5_isNat).mpr (fun _ hx => hx)⟩
  exact not_mem_empty _ (h0 ▸ (WFF_isWFFClosed.2.1 num5 num5 h5 h5).1)

/-- Structural induction on `WFF` via `Def8` minimality. -/
theorem WFF_ind (P : TarskiSet.{u} → Prop)
    (heq : ∀ x y, isVariable x → isVariable y → P (eqForm x y))
    (hin : ∀ x y, isVariable x → isVariable y → P (inForm x y))
    (hneg : ∀ p, p ∈ WFF → P p → P (negForm p))
    (hconj : ∀ p q, p ∈ WFF → q ∈ WFF → P p → P q → P (conjForm p q))
    (hall : ∀ x p, isVariable x → p ∈ WFF → P p → P (allForm x p)) :
    ∀ H, H ∈ (WFF : TarskiSet.{u}) → P H := by
  obtain ⟨D, hD⟩ := XBOOLE_0.sch_separation (WFF : TarskiSet.{u}) P
  have hDcl : isWFFClosed D := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a ha; exact WFF_isWFFClosed.1 a ((hD a).mp ha).1
    · intro x y hx hy
      exact ⟨(hD _).mpr ⟨(WFF_isWFFClosed.2.1 x y hx hy).1, heq x y hx hy⟩,
             (hD _).mpr ⟨(WFF_isWFFClosed.2.1 x y hx hy).2, hin x y hx hy⟩⟩
    · intro p hp
      have ⟨hpW, hPp⟩ := (hD p).mp hp
      exact (hD _).mpr ⟨WFF_isWFFClosed.2.2.1 p hpW, hneg p hpW hPp⟩
    · intro p q hp hq
      have ⟨hpW, hPp⟩ := (hD p).mp hp
      have ⟨hqW, hPq⟩ := (hD q).mp hq
      exact (hD _).mpr ⟨WFF_isWFFClosed.2.2.2.1 p q hpW hqW, hconj p q hpW hqW hPp hPq⟩
    · intro x p hx hp
      have ⟨hpW, hPp⟩ := (hD p).mp hp
      exact (hD _).mpr ⟨WFF_isWFFClosed.2.2.2.2 x p hx hpW, hall x p hx hpW hPp⟩
  intro H hH
  exact ((hD H).mp (WFF_min hDcl H hH)).2

/-- `ZF_LANG:def 9` (`Def9`): `IT is ZF-formula-like`. -/
def isZFFormulaLike (IT : TarskiSet.{u}) : Prop := IT ∈ (WFF : TarskiSet.{u})

/-- `ZF_LANG` mode `ZF-formula`: `ZF-formula-like FinSequence of NAT`. -/
def isZFFormula (H : TarskiSet.{u}) : Prop :=
  FINSEQ_1.isFinSequenceOf ORDINAL1.omega H ∧ isZFFormulaLike H

/-- `ZF_LANG` registration 2: existence of a `ZF-formula`. -/
theorem reg_zfFormula_exists : ∃ H : TarskiSet.{u}, isZFFormula H := by
  have h5 : isVariable num5 := mem_VAR.mpr ⟨num5_isNat, (nat_le_iff_sub num5_isNat num5_isNat).mpr (fun _ hx => hx)⟩
  exact ⟨eqForm num5 num5, eqForm_isFinSeqOf h5 h5, (WFF_isWFFClosed.2.1 num5 num5 h5 h5).1⟩

/-- `ZF_LANG:4` (unlabeled): `a is ZF-formula ↔ a ∈ WFF`. -/
theorem th4 {a : TarskiSet.{u}} : isZFFormula a ↔ a ∈ (WFF : TarskiSet.{u}) :=
  ⟨fun h => h.2, fun h => ⟨WFF_isWFFClosed.1 a h, h⟩⟩

/-- `ZF_LANG` registrations 3-5: constructors preserve `ZF-formula-like`. -/
theorem reg_eqForm_zf {x y : TarskiSet.{u}} (hx : isVariable x) (hy : isVariable y) :
    isZFFormula (eqForm x y) := th4.mpr (WFF_isWFFClosed.2.1 x y hx hy).1
theorem reg_inForm_zf {x y : TarskiSet.{u}} (hx : isVariable x) (hy : isVariable y) :
    isZFFormula (inForm x y) := th4.mpr (WFF_isWFFClosed.2.1 x y hx hy).2
theorem reg_negForm_zf {H : TarskiSet.{u}} (hH : isZFFormula H) :
    isZFFormula (negForm H) := th4.mpr (WFF_isWFFClosed.2.2.1 H hH.2)
theorem reg_conjForm_zf {H G : TarskiSet.{u}} (hH : isZFFormula H) (hG : isZFFormula G) :
    isZFFormula (conjForm H G) := th4.mpr (WFF_isWFFClosed.2.2.2.1 H G hH.2 hG.2)
theorem reg_allForm_zf {x H : TarskiSet.{u}} (hx : isVariable x) (hH : isZFFormula H) :
    isZFFormula (allForm x H) := th4.mpr (WFF_isWFFClosed.2.2.2.2 x H hx hH.2)

-- ============================================================================
-- Attributes and Derived Connectives (Def10-Def27, Th5-Th8)
-- ============================================================================

def isBeingEquality (H : TarskiSet.{u}) : Prop := ∃ x y, isVariable x ∧ isVariable y ∧ H = eqForm x y
def isBeingMembership (H : TarskiSet.{u}) : Prop := ∃ x y, isVariable x ∧ isVariable y ∧ H = inForm x y
def isNegative (H : TarskiSet.{u}) : Prop := ∃ H1, isZFFormula H1 ∧ H = negForm H1
def isConjunctive (H : TarskiSet.{u}) : Prop := ∃ F G, isZFFormula F ∧ isZFFormula G ∧ H = conjForm F G
def isUniversal (H : TarskiSet.{u}) : Prop := ∃ x H1, isVariable x ∧ isZFFormula H1 ∧ H = allForm x H1

/-- `ZF_LANG:5` (unlabeled): characterization of primary formula attributes. -/
theorem th5 (H : TarskiSet.{u}) :
    (isBeingEquality H ↔ ∃ x y, isVariable x ∧ isVariable y ∧ H = eqForm x y) ∧
    (isBeingMembership H ↔ ∃ x y, isVariable x ∧ isVariable y ∧ H = inForm x y) ∧
    (isNegative H ↔ ∃ H1, isZFFormula H1 ∧ H = negForm H1) ∧
    (isConjunctive H ↔ ∃ F G, isZFFormula F ∧ isZFFormula G ∧ H = conjForm F G) ∧
    (isUniversal H ↔ ∃ x H1, isVariable x ∧ isZFFormula H1 ∧ H = allForm x H1) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- `ZF_LANG:def 15` (`Def15`): `H is atomic`. -/
def isAtomic (H : TarskiSet.{u}) : Prop := isBeingEquality H ∨ isBeingMembership H

/-- `ZF_LANG:def 16` (`Def16`): `F 'or' G = 'not' ('not' F '&' 'not' G)`. -/
noncomputable def orForm (F G : TarskiSet.{u}) : TarskiSet.{u} :=
  negForm (conjForm (negForm F) (negForm G))

/-- `ZF_LANG:def 17` (`Def17`): `F => G = 'not' (F '&' 'not' G)`. -/
noncomputable def impForm (F G : TarskiSet.{u}) : TarskiSet.{u} :=
  negForm (conjForm F (negForm G))

/-- `ZF_LANG:def 18` (`Def18`): `F <=> G = (F => G) '&' (G => F)`. -/
noncomputable def iffForm (F G : TarskiSet.{u}) : TarskiSet.{u} :=
  conjForm (impForm F G) (impForm G F)

/-- `ZF_LANG:def 19` (`Def19`): `Ex(x, H) = 'not' All(x, 'not' H)`. -/
noncomputable def exForm (x H : TarskiSet.{u}) : TarskiSet.{u} :=
  negForm (allForm x (negForm H))

theorem orForm_zf {F G : TarskiSet.{u}} (hF : isZFFormula F) (hG : isZFFormula G) :
    isZFFormula (orForm F G) := reg_negForm_zf (reg_conjForm_zf (reg_negForm_zf hF) (reg_negForm_zf hG))
theorem impForm_zf {F G : TarskiSet.{u}} (hF : isZFFormula F) (hG : isZFFormula G) :
    isZFFormula (impForm F G) := reg_negForm_zf (reg_conjForm_zf hF (reg_negForm_zf hG))
theorem iffForm_zf {F G : TarskiSet.{u}} (hF : isZFFormula F) (hG : isZFFormula G) :
    isZFFormula (iffForm F G) := reg_conjForm_zf (impForm_zf hF hG) (impForm_zf hG hF)
theorem exForm_zf {x H : TarskiSet.{u}} (hx : isVariable x) (hH : isZFFormula H) :
    isZFFormula (exForm x H) := reg_negForm_zf (reg_allForm_zf hx (reg_negForm_zf hH))

def isDisjunctive (H : TarskiSet.{u}) : Prop := ∃ F G, isZFFormula F ∧ isZFFormula G ∧ H = orForm F G
def isConditional (H : TarskiSet.{u}) : Prop := ∃ F G, isZFFormula F ∧ isZFFormula G ∧ H = impForm F G
def isBiconditional (H : TarskiSet.{u}) : Prop := ∃ F G, isZFFormula F ∧ isZFFormula G ∧ H = iffForm F G
def isExistential (H : TarskiSet.{u}) : Prop := ∃ x H1, isVariable x ∧ isZFFormula H1 ∧ H = exForm x H1

/-- `ZF_LANG:6` (unlabeled): characterization of derived formula attributes. -/
theorem th6 (H : TarskiSet.{u}) :
    (isDisjunctive H ↔ ∃ F G, isZFFormula F ∧ isZFFormula G ∧ H = orForm F G) ∧
    (isConditional H ↔ ∃ F G, isZFFormula F ∧ isZFFormula G ∧ H = impForm F G) ∧
    (isBiconditional H ↔ ∃ F G, isZFFormula F ∧ isZFFormula G ∧ H = iffForm F G) ∧
    (isExistential H ↔ ∃ x H1, isVariable x ∧ isZFFormula H1 ∧ H = exForm x H1) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

noncomputable def allForm2 (x y H : TarskiSet.{u}) : TarskiSet.{u} := allForm x (allForm y H)
noncomputable def exForm2 (x y H : TarskiSet.{u}) : TarskiSet.{u} := exForm x (exForm y H)
noncomputable def allForm3 (x y z H : TarskiSet.{u}) : TarskiSet.{u} := allForm x (allForm2 y z H)
noncomputable def exForm3 (x y z H : TarskiSet.{u}) : TarskiSet.{u} := exForm x (exForm2 y z H)

/-- `ZF_LANG:7` (unlabeled). -/
theorem th7 (x y H : TarskiSet.{u}) :
    allForm2 x y H = allForm x (allForm y H) ∧ exForm2 x y H = exForm x (exForm y H) := ⟨rfl, rfl⟩

/-- `ZF_LANG:8` (unlabeled). -/
theorem th8 (x y z H : TarskiSet.{u}) :
    allForm3 x y z H = allForm x (allForm2 y z H) ∧ exForm3 x y z H = exForm x (exForm2 y z H) := ⟨rfl, rfl⟩

-- ============================================================================
-- Exhaustiveness, Lengths, First Symbol, Unique Readability (Th9-Th34)
-- ============================================================================

/-- `ZF_LANG:9` (`Th9`): every ZF-formula is equality, membership, negative, conjunctive, or universal. -/
theorem th9 {H : TarskiSet.{u}} (hH : isZFFormula H) :
    isBeingEquality H ∨ isBeingMembership H ∨ isNegative H ∨ isConjunctive H ∨ isUniversal H := by
  refine WFF_ind (fun F => isBeingEquality F ∨ isBeingMembership F ∨ isNegative F ∨ isConjunctive F ∨ isUniversal F)
    ?_ ?_ ?_ ?_ ?_ H hH.2
  · intro x y hx hy; exact Or.inl ⟨x, y, hx, hy, rfl⟩
  · intro x y hx hy; exact Or.inr (Or.inl ⟨x, y, hx, hy, rfl⟩)
  · intro p hp _; exact Or.inr (Or.inr (Or.inl ⟨p, th4.mpr hp, rfl⟩))
  · intro p q hp hq _ _; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q, th4.mpr hp, th4.mpr hq, rfl⟩)))
  · intro x p hx hp _; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, p, hx, th4.mpr hp, rfl⟩)))

/-- `ZF_LANG:10` (`Th10`). -/
theorem th10 {H : TarskiSet.{u}} (hH : isZFFormula H) :
    isAtomic H ∨ isNegative H ∨ isConjunctive H ∨ isUniversal H := by
  rcases th9 hH with h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- `ZF_LANG:11` (`Th11`): `H is atomic → len H = 3`. -/
theorem th11 {H : TarskiSet.{u}} (hA : isAtomic H) : FINSEQ_1.len H = num3 := by
  rcases hA with ⟨x, y, _, _, rfl⟩ | ⟨x, y, _, _, rfl⟩
  · exact triple_len num0 x y
  · exact triple_len num1 x y

/-- `ZF_LANG:12` (`Th12`): `H is atomic ∨ ∃ H1, len H1 + 1 ≤ len H`. -/
theorem th12 {H : TarskiSet.{u}} (hH : isZFFormula H) :
    isAtomic H ∨ ∃ H1, isZFFormula H1 ∧ (FINSEQ_1.len H1 +ᶜ num1) ≤ᵉ FINSEQ_1.len H := by
  rcases th10 hH with h | ⟨H1, hH1, rfl⟩ | ⟨F, G, hF, hG, rfl⟩ | ⟨x, H1, _, hH1, rfl⟩
  · exact Or.inl h
  · right; refine ⟨H1, hH1, ?_⟩
    rw [negForm, FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence num2) hH1.1.1, len_singleton,
        nat_add_comm num1_isNat (FINSEQ_1.len_isNatural hH1.1.1)]
    exact (nat_le_iff_sub (nat_add_isNat (FINSEQ_1.len_isNatural hH1.1.1) num1_isNat)
      (nat_add_isNat (FINSEQ_1.len_isNatural hH1.1.1) num1_isNat)).mpr (fun _ hx => hx)
  · right; refine ⟨F, hF, ?_⟩
    have h3 := FINSEQ_1.singletonSeq_isFinSequence (num3 : TarskiSet.{u})
    rw [conjForm, FINSEQ_1.th22 (FINSEQ_1.concat_isFinSequence h3 hF.1.1) hG.1.1,
        FINSEQ_1.th22 h3 hF.1.1, len_singleton, nat_add_comm num1_isNat (FINSEQ_1.len_isNatural hF.1.1)]
    exact NAT_1.th11 (nat_add_isNat (FINSEQ_1.len_isNatural hF.1.1) num1_isNat) (FINSEQ_1.len_isNatural hG.1.1)
  · right; refine ⟨H1, hH1, ?_⟩
    have h4 := FINSEQ_1.singletonSeq_isFinSequence (num4 : TarskiSet.{u})
    have hx := FINSEQ_1.singletonSeq_isFinSequence x
    rw [allForm, FINSEQ_1.th22 (FINSEQ_1.concat_isFinSequence h4 hx) hH1.1.1,
        FINSEQ_1.th22 h4 hx, len_singleton, len_singleton, one_add_one,
        nat_add_comm num2_isNat (FINSEQ_1.len_isNatural hH1.1.1),
        ← one_add_one, ← nat_add_assoc (FINSEQ_1.len_isNatural hH1.1.1) num1_isNat num1_isNat]
    exact NAT_1.th11 (nat_add_isNat (FINSEQ_1.len_isNatural hH1.1.1) num1_isNat) num1_isNat

/-- `ZF_LANG:13` (`Th13`): `3 ≤ len H`. -/
theorem th13 {H : TarskiSet.{u}} (hH : isZFFormula H) : num3 ≤ᵉ FINSEQ_1.len H := by
  refine WFF_ind (fun F => num3 ≤ᵉ FINSEQ_1.len F) ?_ ?_ ?_ ?_ ?_ H hH.2
  · intro x y _ _; rw [eqForm, triple_len]; exact (nat_le_iff_sub num3_isNat num3_isNat).mpr (fun _ hx => hx)
  · intro x y _ _; rw [inForm, triple_len]; exact (nat_le_iff_sub num3_isNat num3_isNat).mpr (fun _ hx => hx)
  · intro p hp hIH
    have hpF := (th4.mpr hp).1.1
    rw [negForm, FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence num2) hpF, len_singleton,
        nat_add_comm num1_isNat (FINSEQ_1.len_isNatural hpF)]
    exact NAT_1.th12 num3_isNat (FINSEQ_1.len_isNatural hpF) num1_isNat hIH
  · intro p q hp hq hIHp _
    have hpF := (th4.mpr hp).1.1; have hqF := (th4.mpr hq).1.1
    have h3 := FINSEQ_1.singletonSeq_isFinSequence (num3 : TarskiSet.{u})
    rw [conjForm, FINSEQ_1.th22 (FINSEQ_1.concat_isFinSequence h3 hpF) hqF, FINSEQ_1.th22 h3 hpF,
        len_singleton, nat_add_comm num1_isNat (FINSEQ_1.len_isNatural hpF)]
    exact NAT_1.th12 num3_isNat (nat_add_isNat (FINSEQ_1.len_isNatural hpF) num1_isNat) (FINSEQ_1.len_isNatural hqF)
      (NAT_1.th12 num3_isNat (FINSEQ_1.len_isNatural hpF) num1_isNat hIHp)
  · intro x p _ hp hIH
    have hpF := (th4.mpr hp).1.1
    have h4 := FINSEQ_1.singletonSeq_isFinSequence (num4 : TarskiSet.{u})
    have hx := FINSEQ_1.singletonSeq_isFinSequence x
    rw [allForm, FINSEQ_1.th22 (FINSEQ_1.concat_isFinSequence h4 hx) hpF, FINSEQ_1.th22 h4 hx,
        len_singleton, len_singleton, one_add_one, nat_add_comm num2_isNat (FINSEQ_1.len_isNatural hpF)]
    exact NAT_1.th12 num3_isNat (FINSEQ_1.len_isNatural hpF) num2_isNat hIH

/-- `ZF_LANG:14` (unlabeled): `len H = 3 → H is atomic`. -/
theorem th14 {H : TarskiSet.{u}} (hH : isZFFormula H) (hlen : FINSEQ_1.len H = num3) : isAtomic H := by
  rcases th12 hH with h | ⟨H1, hH1, hle⟩
  · exact h
  · rw [hlen] at hle
    have h3 : num3 ≤ᵉ FINSEQ_1.len H1 := th13 hH1
    have h3sub := (nat_le_iff_sub num3_isNat (FINSEQ_1.len_isNatural hH1.1.1)).mp h3
    have hlesub := (nat_le_iff_sub (nat_add_isNat (FINSEQ_1.len_isNatural hH1.1.1) num1_isNat) num3_isNat).mp hle
    rw [nat_add_one (FINSEQ_1.len_isNatural hH1.1.1)] at hlesub
    exact False.elim (ORDINAL1.th5 (ORDINAL1.th6 (FINSEQ_1.len H1)) (fun z hz => h3sub z (hlesub z hz)))

/-- `ZF_LANG:15` (`Th15`): `(x '=' y).1 = 0 ∧ (x 'in' y).1 = 1`. -/
theorem th15 (x y : TarskiSet.{u}) :
    FUNCT_1.apply (eqForm x y) num1 = num0 ∧ FUNCT_1.apply (inForm x y) num1 = num1 :=
  ⟨triple_apply1 num0 x y, triple_apply1 num1 x y⟩

/-- `ZF_LANG:16` (`Th16`): `(F '&' G).1 = 3`. -/
theorem th16 {F G : TarskiSet.{u}} (hF : isZFFormula F) (hG : isZFFormula G) :
    FUNCT_1.apply (conjForm F G) num1 = num3 := by
  unfold conjForm
  rw [FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence num3) hF.1.1 hG.1.1]
  exact FINSEQ_1.th41 (FINSEQ_1.concat_isFinSequence hF.1.1 hG.1.1) num3

/-- `ZF_LANG:17` (`Th17`): `All(x, H).1 = 4`. -/
theorem th17 {x H : TarskiSet.{u}} (hH : isZFFormula H) :
    FUNCT_1.apply (allForm x H) num1 = num4 := by
  unfold allForm
  rw [FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence num4) (FINSEQ_1.singletonSeq_isFinSequence x) hH.1.1]
  exact FINSEQ_1.th41 (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence x) hH.1.1) num4

/-- `ZF_LANG:18` (`Th18`): `H is being_equality → H.1 = 0`. -/
theorem th18 {H : TarskiSet.{u}} (h : isBeingEquality H) : FUNCT_1.apply H num1 = num0 := by
  obtain ⟨x, y, _, _, rfl⟩ := h; exact (th15 x y).1

/-- `ZF_LANG:19` (`Th19`): `H is being_membership → H.1 = 1`. -/
theorem th19 {H : TarskiSet.{u}} (h : isBeingMembership H) : FUNCT_1.apply H num1 = num1 := by
  obtain ⟨x, y, _, _, rfl⟩ := h; exact (th15 x y).2

/-- `ZF_LANG:20` (`Th20`): `H is negative → H.1 = 2`. -/
theorem th20 {H : TarskiSet.{u}} (h : isNegative H) : FUNCT_1.apply H num1 = num2 := by
  obtain ⟨H1, hH1, rfl⟩ := h; exact FINSEQ_1.th41 hH1.1.1 num2

/-- `ZF_LANG:21` (`Th21`): `H is conjunctive → H.1 = 3`. -/
theorem th21 {H : TarskiSet.{u}} (h : isConjunctive H) : FUNCT_1.apply H num1 = num3 := by
  obtain ⟨F, G, hF, hG, rfl⟩ := h; exact th16 hF hG

/-- `ZF_LANG:22` (`Th22`): `H is universal → H.1 = 4`. -/
theorem th22 {H : TarskiSet.{u}} (h : isUniversal H) : FUNCT_1.apply H num1 = num4 := by
  obtain ⟨x, H1, _, hH1, rfl⟩ := h; exact th17 hH1

/-- `ZF_LANG:23` (`Th23`). -/
theorem th23 {H : TarskiSet.{u}} (hH : isZFFormula H) :
    (isBeingEquality H ∧ FUNCT_1.apply H num1 = num0) ∨
    (isBeingMembership H ∧ FUNCT_1.apply H num1 = num1) ∨
    (isNegative H ∧ FUNCT_1.apply H num1 = num2) ∨
    (isConjunctive H ∧ FUNCT_1.apply H num1 = num3) ∨
    (isUniversal H ∧ FUNCT_1.apply H num1 = num4) := by
  rcases th9 hH with h | h | h | h | h
  · exact Or.inl ⟨h, th18 h⟩
  · exact Or.inr (Or.inl ⟨h, th19 h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, th20 h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, th21 h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, th22 h⟩)))

/-- `ZF_LANG:24` (unlabeled): `H.1 = 0 → H is being_equality`. -/
theorem th24 {H : TarskiSet.{u}} (hH : isZFFormula H) (h1 : FUNCT_1.apply H num1 = num0) : isBeingEquality H := by
  rcases th23 hH with ⟨h, _⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩
  · exact h
  · exact False.elim (num0_ne_num1 (h1.symm.trans he))
  · exact False.elim (num0_ne_num2 (h1.symm.trans he))
  · exact False.elim (num0_ne_num3 (h1.symm.trans he))
  · exact False.elim (num0_ne_num4 (h1.symm.trans he))

/-- `ZF_LANG:25` (unlabeled): `H.1 = 1 → H is being_membership`. -/
theorem th25 {H : TarskiSet.{u}} (hH : isZFFormula H) (h1 : FUNCT_1.apply H num1 = num1) : isBeingMembership H := by
  rcases th23 hH with ⟨_, he⟩ | ⟨h, _⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩
  · exact False.elim (num0_ne_num1 (he.symm.trans h1))
  · exact h
  · exact False.elim (num1_ne_num2 (h1.symm.trans he))
  · exact False.elim (num1_ne_num3 (h1.symm.trans he))
  · exact False.elim (num1_ne_num4 (h1.symm.trans he))

/-- `ZF_LANG:26` (unlabeled): `H.1 = 2 → H is negative`. -/
theorem th26 {H : TarskiSet.{u}} (hH : isZFFormula H) (h1 : FUNCT_1.apply H num1 = num2) : isNegative H := by
  rcases th23 hH with ⟨_, he⟩ | ⟨_, he⟩ | ⟨h, _⟩ | ⟨_, he⟩ | ⟨_, he⟩
  · exact False.elim (num0_ne_num2 (he.symm.trans h1))
  · exact False.elim (num1_ne_num2 (he.symm.trans h1))
  · exact h
  · exact False.elim (num2_ne_num3 (h1.symm.trans he))
  · exact False.elim (num2_ne_num4 (h1.symm.trans he))

/-- `ZF_LANG:27` (unlabeled): `H.1 = 3 → H is conjunctive`. -/
theorem th27 {H : TarskiSet.{u}} (hH : isZFFormula H) (h1 : FUNCT_1.apply H num1 = num3) : isConjunctive H := by
  rcases th23 hH with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨h, _⟩ | ⟨_, he⟩
  · exact False.elim (num0_ne_num3 (he.symm.trans h1))
  · exact False.elim (num1_ne_num3 (he.symm.trans h1))
  · exact False.elim (num2_ne_num3 (he.symm.trans h1))
  · exact h
  · exact False.elim (num3_ne_num4 (h1.symm.trans he))

/-- `ZF_LANG:28` (unlabeled): `H.1 = 4 → H is universal`. -/
theorem th28 {H : TarskiSet.{u}} (hH : isZFFormula H) (h1 : FUNCT_1.apply H num1 = num4) : isUniversal H := by
  rcases th23 hH with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨h, _⟩
  · exact False.elim (num0_ne_num4 (he.symm.trans h1))
  · exact False.elim (num1_ne_num4 (he.symm.trans h1))
  · exact False.elim (num2_ne_num4 (he.symm.trans h1))
  · exact False.elim (num3_ne_num4 (he.symm.trans h1))
  · exact h

/-- Helper: `(p ^ q).1 = p.1` when `p` is a nonempty finite sequence. -/
private theorem concat_apply1 {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) (hne : p ≠ ∅) :
    FUNCT_1.apply (p ^ᶠ q) num1 = FUNCT_1.apply p num1 := by
  have h1in : num1 ∈ RELAT_1.dom p := by
    have h1le := (FINSEQ_1.th20 hp).mp hne
    rw [(FINSEQ_1.def3 hp).symm]
    exact (FINSEQ_1.th1 num1_isNat).mpr ⟨(nat_le_iff_sub num1_isNat num1_isNat).mpr (fun _ h => h), h1le⟩
  have h21 := FINSEQ_1.th21 hp hq
  have hres := FUNCT_1.th49 (FINSEQ_1.concat_isFinSequence hp hq).1.2 h1in
  rw [← h21] at hres
  exact hres.symm

/-- Helper: if `p ^ s1 = q ^ s2` and `len p = len q`, then `p = q ∧ s1 = s2`. -/
private theorem concat_eq_of_len_eq {p q s1 s2 : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hs1 : FINSEQ_1.isFinSequence s1) (hs2 : FINSEQ_1.isFinSequence s2)
    (hlen : FINSEQ_1.len p = FINSEQ_1.len q) (heq : p ^ᶠ s1 = q ^ᶠ s2) :
    p = q ∧ s1 = s2 := by
  have hdom : RELAT_1.dom p = RELAT_1.dom q := by
    rw [(FINSEQ_1.def3 hp).symm, (FINSEQ_1.def3 hq).symm, hlen]
  have hpq : p = q := by
    rw [FINSEQ_1.th21 hp hs1, heq, hdom, ← FINSEQ_1.th21 hq hs2]
  subst hpq
  exact ⟨rfl, FINSEQ_1.th33 hs1 hs2 hp (Or.inr heq)⟩

/-- Strengthened unique readability (prefix-free property of Polish notation). -/
private theorem WFF_prefix_unique {F : TarskiSet.{u}} (hF : isZFFormula F) :
    ∀ H sq1 sq2, isZFFormula H → FINSEQ_1.isFinSequence sq1 → FINSEQ_1.isFinSequence sq2 →
      H ^ᶠ sq1 = F ^ᶠ sq2 → H = F ∧ sq1 = sq2 := by
  refine WFF_ind (fun F => ∀ H sq1 sq2, isZFFormula H → FINSEQ_1.isFinSequence sq1 → FINSEQ_1.isFinSequence sq2 →
    H ^ᶠ sq1 = F ^ᶠ sq2 → H = F ∧ sq1 = sq2) ?_ ?_ ?_ ?_ ?_ F hF.2
  · intro x y hx hy H sq1 sq2 hH hs1 hs2 heq
    have hHne : H ≠ ∅ := (FINSEQ_1.th20 hH.1.1).mpr (nat_le_trans num1_isNat num3_isNat (FINSEQ_1.len_isNatural hH.1.1) ((nat_le_iff_sub num1_isNat num3_isNat).mpr ((nat_isOrd num3_isNat).1 num1 (ord_mem_trans (nat_isOrd num3_isNat) num1_in_2 num2_in_3))) (th13 hH))
    have hFzf := reg_eqForm_zf hx hy
    have hFne : eqForm x y ≠ ∅ := (FINSEQ_1.th20 hFzf.1.1).mpr (nat_le_trans num1_isNat num3_isNat (FINSEQ_1.len_isNatural hFzf.1.1) ((nat_le_iff_sub num1_isNat num3_isNat).mpr ((nat_isOrd num3_isNat).1 num1 (ord_mem_trans (nat_isOrd num3_isNat) num1_in_2 num2_in_3))) (th13 hFzf))
    have h1 : FUNCT_1.apply H num1 = num0 := by
      have := congrArg (fun r => FUNCT_1.apply r num1) heq
      rw [concat_apply1 hH.1.1 hs1 hHne, concat_apply1 hFzf.1.1 hs2 hFne, (th15 x y).1] at this
      exact this
    have hHeq := th24 hH h1
    have hlen : FINSEQ_1.len H = FINSEQ_1.len (eqForm x y) := by
      rw [th11 (Or.inl hHeq), eqForm, triple_len]
    exact concat_eq_of_len_eq hH.1.1 hFzf.1.1 hs1 hs2 hlen heq
  · intro x y hx hy H sq1 sq2 hH hs1 hs2 heq
    have hHne : H ≠ ∅ := (FINSEQ_1.th20 hH.1.1).mpr (nat_le_trans num1_isNat num3_isNat (FINSEQ_1.len_isNatural hH.1.1) ((nat_le_iff_sub num1_isNat num3_isNat).mpr ((nat_isOrd num3_isNat).1 num1 (ord_mem_trans (nat_isOrd num3_isNat) num1_in_2 num2_in_3))) (th13 hH))
    have hFzf := reg_inForm_zf hx hy
    have hFne : inForm x y ≠ ∅ := (FINSEQ_1.th20 hFzf.1.1).mpr (nat_le_trans num1_isNat num3_isNat (FINSEQ_1.len_isNatural hFzf.1.1) ((nat_le_iff_sub num1_isNat num3_isNat).mpr ((nat_isOrd num3_isNat).1 num1 (ord_mem_trans (nat_isOrd num3_isNat) num1_in_2 num2_in_3))) (th13 hFzf))
    have h1 : FUNCT_1.apply H num1 = num1 := by
      have := congrArg (fun r => FUNCT_1.apply r num1) heq
      rw [concat_apply1 hH.1.1 hs1 hHne, concat_apply1 hFzf.1.1 hs2 hFne, (th15 x y).2] at this
      exact this
    have hHin := th25 hH h1
    have hlen : FINSEQ_1.len H = FINSEQ_1.len (inForm x y) := by
      rw [th11 (Or.inr hHin), inForm, triple_len]
    exact concat_eq_of_len_eq hH.1.1 hFzf.1.1 hs1 hs2 hlen heq
  · intro p hp hIH H sq1 sq2 hH hs1 hs2 heq
    have hpzf := th4.mpr hp
    have hFzf := reg_negForm_zf hpzf
    have hHne : H ≠ ∅ := (FINSEQ_1.th20 hH.1.1).mpr (nat_le_trans num1_isNat num3_isNat (FINSEQ_1.len_isNatural hH.1.1) ((nat_le_iff_sub num1_isNat num3_isNat).mpr ((nat_isOrd num3_isNat).1 num1 (ord_mem_trans (nat_isOrd num3_isNat) num1_in_2 num2_in_3))) (th13 hH))
    have hFne : negForm p ≠ ∅ := (FINSEQ_1.th20 hFzf.1.1).mpr (nat_le_trans num1_isNat num3_isNat (FINSEQ_1.len_isNatural hFzf.1.1) ((nat_le_iff_sub num1_isNat num3_isNat).mpr ((nat_isOrd num3_isNat).1 num1 (ord_mem_trans (nat_isOrd num3_isNat) num1_in_2 num2_in_3))) (th13 hFzf))
    have h1 : FUNCT_1.apply H num1 = num2 := by
      have := congrArg (fun r => FUNCT_1.apply r num1) heq
      rw [concat_apply1 hH.1.1 hs1 hHne, concat_apply1 hFzf.1.1 hs2 hFne, th20 ⟨p, hpzf, rfl⟩] at this
      exact this
    obtain ⟨H1, hH1, rfl⟩ := th26 hH h1
    have h2 := FINSEQ_1.singletonSeq_isFinSequence (num2 : TarskiSet.{u})
    unfold negForm at heq
    rw [FINSEQ_1.th32 h2 hH1.1.1 hs1, FINSEQ_1.th32 h2 hpzf.1.1 hs2] at heq
    have hcan := FINSEQ_1.th33 (FINSEQ_1.concat_isFinSequence hH1.1.1 hs1) (FINSEQ_1.concat_isFinSequence hpzf.1.1 hs2) h2 (Or.inr heq)
    have ⟨hEq, hSq⟩ := hIH H1 sq1 sq2 hH1 hs1 hs2 hcan
    exact ⟨congrArg negForm hEq, hSq⟩
  · intro p q hp hq hIHp hIHq H sq1 sq2 hH hs1 hs2 heq
    have hpzf := th4.mpr hp; have hqzf := th4.mpr hq
    have hFzf := reg_conjForm_zf hpzf hqzf
    have hHne : H ≠ ∅ := (FINSEQ_1.th20 hH.1.1).mpr (nat_le_trans num1_isNat num3_isNat (FINSEQ_1.len_isNatural hH.1.1) ((nat_le_iff_sub num1_isNat num3_isNat).mpr ((nat_isOrd num3_isNat).1 num1 (ord_mem_trans (nat_isOrd num3_isNat) num1_in_2 num2_in_3))) (th13 hH))
    have hFne : conjForm p q ≠ ∅ := (FINSEQ_1.th20 hFzf.1.1).mpr (nat_le_trans num1_isNat num3_isNat (FINSEQ_1.len_isNatural hFzf.1.1) ((nat_le_iff_sub num1_isNat num3_isNat).mpr ((nat_isOrd num3_isNat).1 num1 (ord_mem_trans (nat_isOrd num3_isNat) num1_in_2 num2_in_3))) (th13 hFzf))
    have h1 : FUNCT_1.apply H num1 = num3 := by
      have := congrArg (fun r => FUNCT_1.apply r num1) heq
      rw [concat_apply1 hH.1.1 hs1 hHne, concat_apply1 hFzf.1.1 hs2 hFne, th16 hpzf hqzf] at this
      exact this
    obtain ⟨H1, H2, hH1, hH2, rfl⟩ := th27 hH h1
    have h3 := FINSEQ_1.singletonSeq_isFinSequence (num3 : TarskiSet.{u})
    unfold conjForm at heq
    rw [FINSEQ_1.th32 (FINSEQ_1.concat_isFinSequence h3 hH1.1.1) hH2.1.1 hs1,
        FINSEQ_1.th32 h3 hH1.1.1 (FINSEQ_1.concat_isFinSequence hH2.1.1 hs1),
        FINSEQ_1.th32 (FINSEQ_1.concat_isFinSequence h3 hpzf.1.1) hqzf.1.1 hs2,
        FINSEQ_1.th32 h3 hpzf.1.1 (FINSEQ_1.concat_isFinSequence hqzf.1.1 hs2)] at heq
    have hcan := FINSEQ_1.th33
      (FINSEQ_1.concat_isFinSequence hH1.1.1 (FINSEQ_1.concat_isFinSequence hH2.1.1 hs1))
      (FINSEQ_1.concat_isFinSequence hpzf.1.1 (FINSEQ_1.concat_isFinSequence hqzf.1.1 hs2)) h3 (Or.inr heq)
    have ⟨hEq1, hRest⟩ := hIHp H1 (H2 ^ᶠ sq1) (q ^ᶠ sq2) hH1
      (FINSEQ_1.concat_isFinSequence hH2.1.1 hs1) (FINSEQ_1.concat_isFinSequence hqzf.1.1 hs2) hcan
    have ⟨hEq2, hSq⟩ := hIHq H2 sq1 sq2 hH2 hs1 hs2 hRest
    exact ⟨by rw [hEq1, hEq2], hSq⟩
  · intro x p hx hp hIH H sq1 sq2 hH hs1 hs2 heq
    have hpzf := th4.mpr hp
    have hFzf := reg_allForm_zf hx hpzf
    have hHne : H ≠ ∅ := (FINSEQ_1.th20 hH.1.1).mpr (nat_le_trans num1_isNat num3_isNat (FINSEQ_1.len_isNatural hH.1.1) ((nat_le_iff_sub num1_isNat num3_isNat).mpr ((nat_isOrd num3_isNat).1 num1 (ord_mem_trans (nat_isOrd num3_isNat) num1_in_2 num2_in_3))) (th13 hH))
    have hFne : allForm x p ≠ ∅ := (FINSEQ_1.th20 hFzf.1.1).mpr (nat_le_trans num1_isNat num3_isNat (FINSEQ_1.len_isNatural hFzf.1.1) ((nat_le_iff_sub num1_isNat num3_isNat).mpr ((nat_isOrd num3_isNat).1 num1 (ord_mem_trans (nat_isOrd num3_isNat) num1_in_2 num2_in_3))) (th13 hFzf))
    have h1 : FUNCT_1.apply H num1 = num4 := by
      have := congrArg (fun r => FUNCT_1.apply r num1) heq
      rw [concat_apply1 hH.1.1 hs1 hHne, concat_apply1 hFzf.1.1 hs2 hFne, th17 hpzf] at this
      exact this
    obtain ⟨y, H1, _, hH1, rfl⟩ := th28 hH h1
    have h4 := FINSEQ_1.singletonSeq_isFinSequence (num4 : TarskiSet.{u})
    have hxS := FINSEQ_1.singletonSeq_isFinSequence x
    have hyS := FINSEQ_1.singletonSeq_isFinSequence y
    unfold allForm at heq
    rw [FINSEQ_1.th32 (FINSEQ_1.concat_isFinSequence h4 hyS) hH1.1.1 hs1,
        FINSEQ_1.th32 h4 hyS (FINSEQ_1.concat_isFinSequence hH1.1.1 hs1),
        FINSEQ_1.th32 (FINSEQ_1.concat_isFinSequence h4 hxS) hpzf.1.1 hs2,
        FINSEQ_1.th32 h4 hxS (FINSEQ_1.concat_isFinSequence hpzf.1.1 hs2)] at heq
    have hcan := FINSEQ_1.th33
      (FINSEQ_1.concat_isFinSequence hyS (FINSEQ_1.concat_isFinSequence hH1.1.1 hs1))
      (FINSEQ_1.concat_isFinSequence hxS (FINSEQ_1.concat_isFinSequence hpzf.1.1 hs2)) h4 (Or.inr heq)
    have hyx : y = x := by
      have ha := congrArg (fun r => FUNCT_1.apply r num1) hcan
      rwa [FINSEQ_1.th41 (FINSEQ_1.concat_isFinSequence hH1.1.1 hs1) y,
           FINSEQ_1.th41 (FINSEQ_1.concat_isFinSequence hpzf.1.1 hs2) x] at ha
    subst hyx
    have hcan2 := FINSEQ_1.th33 (FINSEQ_1.concat_isFinSequence hH1.1.1 hs1) (FINSEQ_1.concat_isFinSequence hpzf.1.1 hs2) hyS (Or.inr hcan)
    have ⟨hEq, hSq⟩ := hIH H1 sq1 sq2 hH1 hs1 hs2 hcan2
    exact ⟨congrArg (allForm y) hEq, hSq⟩

/-- `ZF_LANG:29` (`Th29`): `H = F ^ sq → H = F`. -/
theorem th29 {H F sq : TarskiSet.{u}} (hH : isZFFormula H) (hF : isZFFormula F)
    (hsq : FINSEQ_1.isFinSequence sq) (heq : H = F ^ᶠ sq) : H = F := by
  have h0 : H ^ᶠ (∅ : TarskiSet.{u}) = F ^ᶠ sq := (FINSEQ_1.th34 hH.1.1).1.trans heq
  exact (WFF_prefix_unique hF H ∅ sq hH FINSEQ_1.empty_isFinSequence hsq h0).1

/-- `ZF_LANG:30` (`Th30`): `H '&' G = H1 '&' G1 → H = H1 ∧ G = G1`. -/
theorem th30 {H G H1 G1 : TarskiSet.{u}}
    (hH : isZFFormula H) (hG : isZFFormula G) (hH1 : isZFFormula H1) (hG1 : isZFFormula G1)
    (heq : conjForm H G = conjForm H1 G1) : H = H1 ∧ G = G1 := by
  have h3 := FINSEQ_1.singletonSeq_isFinSequence (num3 : TarskiSet.{u})
  unfold conjForm at heq
  rw [FINSEQ_1.th32 h3 hH.1.1 hG.1.1, FINSEQ_1.th32 h3 hH1.1.1 hG1.1.1] at heq
  have hcan := FINSEQ_1.th33 (FINSEQ_1.concat_isFinSequence hH.1.1 hG.1.1)
    (FINSEQ_1.concat_isFinSequence hH1.1.1 hG1.1.1) h3 (Or.inr heq)
  exact WFF_prefix_unique hH1 H G G1 hH hG.1.1 hG1.1.1 hcan

private theorem negForm_inj {F G : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequence F) (hG : FINSEQ_1.isFinSequence G)
    (h : negForm F = negForm G) : F = G :=
  FINSEQ_1.th33 hF hG (FINSEQ_1.singletonSeq_isFinSequence num2) (Or.inr h)

/-- `ZF_LANG:31` (`Th31`): `F 'or' G = F1 'or' G1 → F = F1 ∧ G = G1`. -/
theorem th31 {F G F1 G1 : TarskiSet.{u}}
    (hF : isZFFormula F) (hG : isZFFormula G) (hF1 : isZFFormula F1) (hG1 : isZFFormula G1)
    (heq : orForm F G = orForm F1 G1) : F = F1 ∧ G = G1 := by
  have hc := negForm_inj (reg_conjForm_zf (reg_negForm_zf hF) (reg_negForm_zf hG)).1.1
    (reg_conjForm_zf (reg_negForm_zf hF1) (reg_negForm_zf hG1)).1.1 heq
  have ⟨h1, h2⟩ := th30 (reg_negForm_zf hF) (reg_negForm_zf hG) (reg_negForm_zf hF1) (reg_negForm_zf hG1) hc
  exact ⟨negForm_inj hF.1.1 hF1.1.1 h1, negForm_inj hG.1.1 hG1.1.1 h2⟩

/-- `ZF_LANG:32` (`Th32`): `F => G = F1 => G1 → F = F1 ∧ G = G1`. -/
theorem th32 {F G F1 G1 : TarskiSet.{u}}
    (hF : isZFFormula F) (hG : isZFFormula G) (hF1 : isZFFormula F1) (hG1 : isZFFormula G1)
    (heq : impForm F G = impForm F1 G1) : F = F1 ∧ G = G1 := by
  have hc := negForm_inj (reg_conjForm_zf hF (reg_negForm_zf hG)).1.1
    (reg_conjForm_zf hF1 (reg_negForm_zf hG1)).1.1 heq
  have ⟨h1, h2⟩ := th30 hF (reg_negForm_zf hG) hF1 (reg_negForm_zf hG1) hc
  exact ⟨h1, negForm_inj hG.1.1 hG1.1.1 h2⟩

/-- `ZF_LANG:33` (`Th33`): `F <=> G = F1 <=> G1 → F = F1 ∧ G = G1`. -/
theorem th33 {F G F1 G1 : TarskiSet.{u}}
    (hF : isZFFormula F) (hG : isZFFormula G) (hF1 : isZFFormula F1) (hG1 : isZFFormula G1)
    (heq : iffForm F G = iffForm F1 G1) : F = F1 ∧ G = G1 := by
  have ⟨h1, _⟩ := th30 (impForm_zf hF hG) (impForm_zf hG hF) (impForm_zf hF1 hG1) (impForm_zf hG1 hF1) heq
  exact th32 hF hG hF1 hG1 h1

/-- `ZF_LANG:34` (`Th34`): `Ex(x, H) = Ex(y, G) → x = y ∧ H = G`. -/
theorem th34 {x y H G : TarskiSet.{u}} (hx : isVariable x) (hy : isVariable y)
    (hH : isZFFormula H) (hG : isZFFormula G)
    (heq : exForm x H = exForm y G) : x = y ∧ H = G := by
  have ha := negForm_inj (reg_allForm_zf hx (reg_negForm_zf hH)).1.1
    (reg_allForm_zf hy (reg_negForm_zf hG)).1.1 heq
  have ⟨hxy, hng⟩ := th3 (reg_negForm_zf hH).1.1 (reg_negForm_zf hG).1.1 ha
  exact ⟨hxy, negForm_inj hH.1.1 hG.1.1 hng⟩

-- ============================================================================
-- Destructors (Def28-Def38, Th35-Th49)
-- ============================================================================

/-- `ZF_LANG:def 28` (`Def28`): `Var1 H = H.2`. -/
noncomputable def Var1 (H : TarskiSet.{u}) : TarskiSet.{u} := FUNCT_1.apply H num2
/-- `ZF_LANG:def 29` (`Def29`): `Var2 H = H.3`. -/
noncomputable def Var2 (H : TarskiSet.{u}) : TarskiSet.{u} := FUNCT_1.apply H num3

theorem Var1_isVariable {H : TarskiSet.{u}} (hA : isAtomic H) : isVariable (Var1 H) := by
  rcases hA with ⟨x, y, hx, _, rfl⟩ | ⟨x, y, hx, _, rfl⟩
  · rw [Var1, eqForm, triple_apply2]; exact hx
  · rw [Var1, inForm, triple_apply2]; exact hx

theorem Var2_isVariable {H : TarskiSet.{u}} (hA : isAtomic H) : isVariable (Var2 H) := by
  rcases hA with ⟨x, y, _, hy, rfl⟩ | ⟨x, y, _, hy, rfl⟩
  · rw [Var2, eqForm, triple_apply3]; exact hy
  · rw [Var2, inForm, triple_apply3]; exact hy

/-- `ZF_LANG:35` (unlabeled). -/
theorem th35 (H : TarskiSet.{u}) : Var1 H = FUNCT_1.apply H num2 ∧ Var2 H = FUNCT_1.apply H num3 := ⟨rfl, rfl⟩

/-- `ZF_LANG:36` (`Th36`): `H is being_equality → H = (Var1 H) '=' (Var2 H)`. -/
theorem th36 {H : TarskiSet.{u}} (h : isBeingEquality H) : H = eqForm (Var1 H) (Var2 H) := by
  obtain ⟨x, y, _, _, rfl⟩ := h
  rw [Var1, Var2, eqForm, triple_apply2, triple_apply3]; rfl

/-- `ZF_LANG:37` (`Th37`): `H is being_membership → H = (Var1 H) 'in' (Var2 H)`. -/
theorem th37 {H : TarskiSet.{u}} (h : isBeingMembership H) : H = inForm (Var1 H) (Var2 H) := by
  obtain ⟨x, y, _, _, rfl⟩ := h
  rw [Var1, Var2, inForm, triple_apply2, triple_apply3]; rfl

/-- `ZF_LANG:def 30` (`Def30`): `the_argument_of H`. -/
noncomputable def theArgumentOf (H : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : isNegative H then Classical.choose h else ∅

theorem def30 {H : TarskiSet.{u}} (h : isNegative H) :
    isZFFormula (theArgumentOf H) ∧ negForm (theArgumentOf H) = H := by
  unfold theArgumentOf; rw [dite_eq_left h]
  have hs := Classical.choose_spec h
  exact ⟨hs.1, hs.2.symm⟩

theorem theArgumentOf_eq {H F : TarskiSet.{u}} (hF : isZFFormula F) (heq : negForm F = H) :
    theArgumentOf H = F := by
  have hneg : isNegative H := ⟨F, hF, heq.symm⟩
  have ⟨hA, hAeq⟩ := def30 hneg
  exact negForm_inj hA.1.1 hF.1.1 (hAeq.trans heq.symm)

/-- `ZF_LANG:def 31` (`Def31`): `the_left_argument_of H`. -/
noncomputable def theLeftArgumentOf (H : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : isConjunctive H then Classical.choose h
  else if h' : isDisjunctive H then Classical.choose h'
  else ∅

/-- `ZF_LANG:def 32` (`Def32`): `the_right_argument_of H`. -/
noncomputable def theRightArgumentOf (H : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : isConjunctive H then Classical.choose (Classical.choose_spec h)
  else if h' : isDisjunctive H then Classical.choose (Classical.choose_spec h')
  else ∅

theorem disjunctive_not_conjunctive {H : TarskiSet.{u}} (hD : isDisjunctive H) : ¬ isConjunctive H := by
  intro hC
  obtain ⟨F, G, hF, hG, rfl⟩ := hD
  have h1 : FUNCT_1.apply (orForm F G) num1 = num2 := th20 ⟨_, reg_conjForm_zf (reg_negForm_zf hF) (reg_negForm_zf hG), rfl⟩
  exact num2_ne_num3 (h1.symm.trans (th21 hC))

theorem theLeftRight_conj {H : TarskiSet.{u}} (h : isConjunctive H) :
    isZFFormula (theLeftArgumentOf H) ∧ isZFFormula (theRightArgumentOf H) ∧
      conjForm (theLeftArgumentOf H) (theRightArgumentOf H) = H := by
  unfold theLeftArgumentOf theRightArgumentOf; rw [dite_eq_left h, dite_eq_left h]
  have hs := Classical.choose_spec (Classical.choose_spec h)
  exact ⟨hs.1, hs.2.1, hs.2.2.symm⟩

theorem theLeftRight_disj {H : TarskiSet.{u}} (h : isDisjunctive H) :
    isZFFormula (theLeftArgumentOf H) ∧ isZFFormula (theRightArgumentOf H) ∧
      orForm (theLeftArgumentOf H) (theRightArgumentOf H) = H := by
  have hnc := disjunctive_not_conjunctive h
  unfold theLeftArgumentOf theRightArgumentOf; rw [dite_eq_right hnc, dite_eq_left h, dite_eq_right hnc, dite_eq_left h]
  have hs := Classical.choose_spec (Classical.choose_spec h)
  exact ⟨hs.1, hs.2.1, hs.2.2.symm⟩

/-- `ZF_LANG:38` (unlabeled). -/
theorem th38 {H F : TarskiSet.{u}} (hC : isConjunctive H) (hF : isZFFormula F) :
    (F = theLeftArgumentOf H ↔ ∃ G, isZFFormula G ∧ conjForm F G = H) ∧
    (F = theRightArgumentOf H ↔ ∃ G, isZFFormula G ∧ conjForm G F = H) := by
  have ⟨hL, hR, hLR⟩ := theLeftRight_conj hC
  constructor
  · constructor
    · rintro rfl; exact ⟨theRightArgumentOf H, hR, hLR⟩
    · rintro ⟨G, hG, hFG⟩; exact (th30 hF hG hL hR (hFG.trans hLR.symm)).1
  · constructor
    · rintro rfl; exact ⟨theLeftArgumentOf H, hL, hLR⟩
    · rintro ⟨G, hG, hGF⟩; exact (th30 hG hF hL hR (hGF.trans hLR.symm)).2

/-- `ZF_LANG:39` (`Th39`). -/
theorem th39 {H F : TarskiSet.{u}} (hD : isDisjunctive H) (hF : isZFFormula F) :
    (F = theLeftArgumentOf H ↔ ∃ G, isZFFormula G ∧ orForm F G = H) ∧
    (F = theRightArgumentOf H ↔ ∃ G, isZFFormula G ∧ orForm G F = H) := by
  have ⟨hL, hR, hLR⟩ := theLeftRight_disj hD
  constructor
  · constructor
    · rintro rfl; exact ⟨theRightArgumentOf H, hR, hLR⟩
    · rintro ⟨G, hG, hFG⟩; exact (th31 hF hG hL hR (hFG.trans hLR.symm)).1
  · constructor
    · rintro rfl; exact ⟨theLeftArgumentOf H, hL, hLR⟩
    · rintro ⟨G, hG, hGF⟩; exact (th31 hG hF hL hR (hGF.trans hLR.symm)).2

/-- `ZF_LANG:40` (`Th40`). -/
theorem th40 {H : TarskiSet.{u}} (hC : isConjunctive H) :
    H = conjForm (theLeftArgumentOf H) (theRightArgumentOf H) :=
  (theLeftRight_conj hC).2.2.symm

/-- `ZF_LANG:41` (unlabeled). -/
theorem th41 {H : TarskiSet.{u}} (hD : isDisjunctive H) :
    H = orForm (theLeftArgumentOf H) (theRightArgumentOf H) :=
  (theLeftRight_disj hD).2.2.symm

/-- `ZF_LANG:def 33` (`Def33`): `bound_in H`. -/
noncomputable def boundIn (H : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : isUniversal H then Classical.choose h
  else if h' : isExistential H then Classical.choose h'
  else ∅

/-- `ZF_LANG:def 34` (`Def34`): `the_scope_of H`. -/
noncomputable def theScopeOf (H : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : isUniversal H then Classical.choose (Classical.choose_spec h)
  else if h' : isExistential H then Classical.choose (Classical.choose_spec h')
  else ∅

theorem existential_not_universal {H : TarskiSet.{u}} (hE : isExistential H) : ¬ isUniversal H := by
  intro hU
  obtain ⟨x, F, hx, hF, rfl⟩ := hE
  have h1 : FUNCT_1.apply (exForm x F) num1 = num2 := th20 ⟨_, reg_allForm_zf hx (reg_negForm_zf hF), rfl⟩
  exact num2_ne_num4 (h1.symm.trans (th22 hU))

theorem boundScope_univ {H : TarskiSet.{u}} (h : isUniversal H) :
    isVariable (boundIn H) ∧ isZFFormula (theScopeOf H) ∧ allForm (boundIn H) (theScopeOf H) = H := by
  unfold boundIn theScopeOf; rw [dite_eq_left h, dite_eq_left h]
  have hs := Classical.choose_spec (Classical.choose_spec h)
  exact ⟨hs.1, hs.2.1, hs.2.2.symm⟩

theorem boundScope_ex {H : TarskiSet.{u}} (h : isExistential H) :
    isVariable (boundIn H) ∧ isZFFormula (theScopeOf H) ∧ exForm (boundIn H) (theScopeOf H) = H := by
  have hnu := existential_not_universal h
  unfold boundIn theScopeOf; rw [dite_eq_right hnu, dite_eq_left h, dite_eq_right hnu, dite_eq_left h]
  have hs := Classical.choose_spec (Classical.choose_spec h)
  exact ⟨hs.1, hs.2.1, hs.2.2.symm⟩

/-- `ZF_LANG:42` (unlabeled). -/
theorem th42 {H x H1 : TarskiSet.{u}} (hU : isUniversal H) (hx : isVariable x) (hH1 : isZFFormula H1) :
    (x = boundIn H ↔ ∃ F, isZFFormula F ∧ allForm x F = H) ∧
    (H1 = theScopeOf H ↔ ∃ y, isVariable y ∧ allForm y H1 = H) := by
  have ⟨hb, hs, hbs⟩ := boundScope_univ hU
  constructor
  · constructor
    · rintro rfl; exact ⟨theScopeOf H, hs, hbs⟩
    · rintro ⟨F, hF, hAF⟩; exact (th3 hF.1.1 hs.1.1 (hAF.trans hbs.symm)).1
  · constructor
    · rintro rfl; exact ⟨boundIn H, hb, hbs⟩
    · rintro ⟨y, _, hAH⟩; exact (th3 hH1.1.1 hs.1.1 (hAH.trans hbs.symm)).2

/-- `ZF_LANG:43` (`Th43`). -/
theorem th43 {H x H1 : TarskiSet.{u}} (hE : isExistential H) (hx : isVariable x) (hH1 : isZFFormula H1) :
    (x = boundIn H ↔ ∃ F, isZFFormula F ∧ exForm x F = H) ∧
    (H1 = theScopeOf H ↔ ∃ y, isVariable y ∧ exForm y H1 = H) := by
  have ⟨hb, hs, hbs⟩ := boundScope_ex hE
  constructor
  · constructor
    · rintro rfl; exact ⟨theScopeOf H, hs, hbs⟩
    · rintro ⟨F, hF, hEF⟩; exact (th34 hx hb hF hs (hEF.trans hbs.symm)).1
  · constructor
    · rintro rfl; exact ⟨boundIn H, hb, hbs⟩
    · rintro ⟨y, hy, hEH⟩; exact (th34 hy hb hH1 hs (hEH.trans hbs.symm)).2

/-- `ZF_LANG:44` (`Th44`). -/
theorem th44 {H : TarskiSet.{u}} (hU : isUniversal H) : H = allForm (boundIn H) (theScopeOf H) :=
  (boundScope_univ hU).2.2.symm

/-- `ZF_LANG:45` (unlabeled). -/
theorem th45 {H : TarskiSet.{u}} (hE : isExistential H) : H = exForm (boundIn H) (theScopeOf H) :=
  (boundScope_ex hE).2.2.symm

/-- `ZF_LANG:def 35` (`Def35`): `the_antecedent_of H`. -/
noncomputable def theAntecedentOf (H : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : isConditional H then Classical.choose h else ∅

/-- `ZF_LANG:def 36` (`Def36`): `the_consequent_of H`. -/
noncomputable def theConsequentOf (H : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : isConditional H then Classical.choose (Classical.choose_spec h) else ∅

theorem antCons_cond {H : TarskiSet.{u}} (h : isConditional H) :
    isZFFormula (theAntecedentOf H) ∧ isZFFormula (theConsequentOf H) ∧
      H = impForm (theAntecedentOf H) (theConsequentOf H) := by
  unfold theAntecedentOf theConsequentOf; rw [dite_eq_left h, dite_eq_left h]
  exact Classical.choose_spec (Classical.choose_spec h)

/-- `ZF_LANG:46` (unlabeled). -/
theorem th46 {H F : TarskiSet.{u}} (hC : isConditional H) (hF : isZFFormula F) :
    (F = theAntecedentOf H ↔ ∃ G, isZFFormula G ∧ H = impForm F G) ∧
    (F = theConsequentOf H ↔ ∃ G, isZFFormula G ∧ H = impForm G F) := by
  have ⟨hA, hB, hAB⟩ := antCons_cond hC
  constructor
  · constructor
    · rintro rfl; exact ⟨theConsequentOf H, hB, hAB⟩
    · rintro ⟨G, hG, hFG⟩; exact (th32 hF hG hA hB (hFG.symm.trans hAB)).1
  · constructor
    · rintro rfl; exact ⟨theAntecedentOf H, hA, hAB⟩
    · rintro ⟨G, hG, hGF⟩; exact (th32 hG hF hA hB (hGF.symm.trans hAB)).2

/-- `ZF_LANG:47` (unlabeled). -/
theorem th47 {H : TarskiSet.{u}} (hC : isConditional H) :
    H = impForm (theAntecedentOf H) (theConsequentOf H) := (antCons_cond hC).2.2

/-- `ZF_LANG:def 37` (`Def37`): `the_left_side_of H`. -/
noncomputable def theLeftSideOf (H : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : isBiconditional H then Classical.choose h else ∅

/-- `ZF_LANG:def 38` (`Def38`): `the_right_side_of H`. -/
noncomputable def theRightSideOf (H : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : isBiconditional H then Classical.choose (Classical.choose_spec h) else ∅

theorem sides_bicond {H : TarskiSet.{u}} (h : isBiconditional H) :
    isZFFormula (theLeftSideOf H) ∧ isZFFormula (theRightSideOf H) ∧
      H = iffForm (theLeftSideOf H) (theRightSideOf H) := by
  unfold theLeftSideOf theRightSideOf; rw [dite_eq_left h, dite_eq_left h]
  exact Classical.choose_spec (Classical.choose_spec h)

/-- `ZF_LANG:48` (unlabeled). -/
theorem th48 {H F : TarskiSet.{u}} (hB : isBiconditional H) (hF : isZFFormula F) :
    (F = theLeftSideOf H ↔ ∃ G, isZFFormula G ∧ H = iffForm F G) ∧
    (F = theRightSideOf H ↔ ∃ G, isZFFormula G ∧ H = iffForm G F) := by
  have ⟨hL, hR, hLR⟩ := sides_bicond hB
  constructor
  · constructor
    · rintro rfl; exact ⟨theRightSideOf H, hR, hLR⟩
    · rintro ⟨G, hG, hFG⟩; exact (th33 hF hG hL hR (hFG.symm.trans hLR)).1
  · constructor
    · rintro rfl; exact ⟨theLeftSideOf H, hL, hLR⟩
    · rintro ⟨G, hG, hGF⟩; exact (th33 hG hF hL hR (hGF.symm.trans hLR)).2

/-- `ZF_LANG:49` (unlabeled). -/
theorem th49 {H : TarskiSet.{u}} (hB : isBiconditional H) :
    H = iffForm (theLeftSideOf H) (theRightSideOf H) := (sides_bicond hB).2.2

-- ============================================================================
-- Immediate Constituents, Subformulae, and Induction Schemes (Def39-Def42, Th50-Th89)
-- ============================================================================

/-- `ZF_LANG:def 39` (`Def39`): `H is_immediate_constituent_of F`. -/
def isImmediateConstituentOf (H F : TarskiSet.{u}) : Prop :=
  F = negForm H ∨ (∃ H1, isZFFormula H1 ∧ (F = conjForm H H1 ∨ F = conjForm H1 H)) ∨
  ∃ x, isVariable x ∧ F = allForm x H

/-- `ZF_LANG:50` (`Th50`): `¬ H is_immediate_constituent_of (x '=' y)`. -/
theorem th50 {H x y : TarskiSet.{u}} (hH : isZFFormula H) :
    ¬ isImmediateConstituentOf H (eqForm x y) := by
  rintro (h | ⟨H1, hH1, h | h⟩ | ⟨z, _, h⟩)
  · have h1 := congrArg (fun p => FUNCT_1.apply p num1) h
    rw [(th15 x y).1, th20 ⟨H, hH, rfl⟩] at h1; exact num0_ne_num2 h1
  · have h1 := congrArg (fun p => FUNCT_1.apply p num1) h
    rw [(th15 x y).1, th16 hH hH1] at h1; exact num0_ne_num3 h1
  · have h1 := congrArg (fun p => FUNCT_1.apply p num1) h
    rw [(th15 x y).1, th16 hH1 hH] at h1; exact num0_ne_num3 h1
  · have h1 := congrArg (fun p => FUNCT_1.apply p num1) h
    rw [(th15 x y).1, th17 hH] at h1; exact num0_ne_num4 h1

/-- `ZF_LANG:51` (`Th51`): `¬ H is_immediate_constituent_of (x 'in' y)`. -/
theorem th51 {H x y : TarskiSet.{u}} (hH : isZFFormula H) :
    ¬ isImmediateConstituentOf H (inForm x y) := by
  rintro (h | ⟨H1, hH1, h | h⟩ | ⟨z, _, h⟩)
  · have h1 := congrArg (fun p => FUNCT_1.apply p num1) h
    rw [(th15 x y).2, th20 ⟨H, hH, rfl⟩] at h1; exact num1_ne_num2 h1
  · have h1 := congrArg (fun p => FUNCT_1.apply p num1) h
    rw [(th15 x y).2, th16 hH hH1] at h1; exact num1_ne_num3 h1
  · have h1 := congrArg (fun p => FUNCT_1.apply p num1) h
    rw [(th15 x y).2, th16 hH1 hH] at h1; exact num1_ne_num3 h1
  · have h1 := congrArg (fun p => FUNCT_1.apply p num1) h
    rw [(th15 x y).2, th17 hH] at h1; exact num1_ne_num4 h1

/-- `ZF_LANG:52` (`Th52`): `F is_immediate_constituent_of ('not' H) ↔ F = H`. -/
theorem th52 {F H : TarskiSet.{u}} (hF : isZFFormula F) (hH : isZFFormula H) :
    isImmediateConstituentOf F (negForm H) ↔ F = H := by
  constructor
  · rintro (h | ⟨H1, hH1, h | h⟩ | ⟨z, _, h⟩)
    · exact (negForm_inj hH.1.1 hF.1.1 h).symm
    · have h1 := congrArg (fun p => FUNCT_1.apply p num1) h
      rw [th20 ⟨H, hH, rfl⟩, th16 hF hH1] at h1; exact False.elim (num2_ne_num3 h1)
    · have h1 := congrArg (fun p => FUNCT_1.apply p num1) h
      rw [th20 ⟨H, hH, rfl⟩, th16 hH1 hF] at h1; exact False.elim (num2_ne_num3 h1)
    · have h1 := congrArg (fun p => FUNCT_1.apply p num1) h
      rw [th20 ⟨H, hH, rfl⟩, th17 hF] at h1; exact False.elim (num2_ne_num4 h1)
  · rintro rfl; exact Or.inl rfl

/-- `ZF_LANG:53` (`Th53`): `F is_immediate_constituent_of (G '&' H) ↔ F = G ∨ F = H`. -/
theorem th53 {F G H : TarskiSet.{u}} (hF : isZFFormula F) (hG : isZFFormula G) (hH : isZFFormula H) :
    isImmediateConstituentOf F (conjForm G H) ↔ F = G ∨ F = H := by
  constructor
  · rintro (h | ⟨H1, hH1, h | h⟩ | ⟨z, _, h⟩)
    · have h1 := congrArg (fun p => FUNCT_1.apply p num1) h
      rw [th16 hG hH, th20 ⟨F, hF, rfl⟩] at h1; exact False.elim (num2_ne_num3 h1.symm)
    · exact Or.inl (th30 hG hH hF hH1 h).1.symm
    · exact Or.inr (th30 hG hH hH1 hF h).2.symm
    · have h1 := congrArg (fun p => FUNCT_1.apply p num1) h
      rw [th16 hG hH, th17 hF] at h1; exact False.elim (num3_ne_num4 h1)
  · rintro (rfl | rfl)
    · exact Or.inr (Or.inl ⟨H, hH, Or.inl rfl⟩)
    · exact Or.inr (Or.inl ⟨G, hG, Or.inr rfl⟩)

/-- `ZF_LANG:54` (`Th54`): `F is_immediate_constituent_of All(x, H) ↔ F = H`. -/
theorem th54 {F x H : TarskiSet.{u}} (hF : isZFFormula F) (hx : isVariable x) (hH : isZFFormula H) :
    isImmediateConstituentOf F (allForm x H) ↔ F = H := by
  constructor
  · rintro (h | ⟨H1, hH1, h | h⟩ | ⟨z, _, h⟩)
    · have h1 := congrArg (fun p => FUNCT_1.apply p num1) h
      rw [th17 hH, th20 ⟨F, hF, rfl⟩] at h1; exact False.elim (num2_ne_num4 h1.symm)
    · have h1 := congrArg (fun p => FUNCT_1.apply p num1) h
      rw [th17 hH, th16 hF hH1] at h1; exact False.elim (num3_ne_num4 h1.symm)
    · have h1 := congrArg (fun p => FUNCT_1.apply p num1) h
      rw [th17 hH, th16 hH1 hF] at h1; exact False.elim (num3_ne_num4 h1.symm)
    · exact (th3 hH.1.1 hF.1.1 h).2.symm
  · rintro rfl; exact Or.inr (Or.inr ⟨x, hx, rfl⟩)

/-- `ZF_LANG:55` (unlabeled): `H is atomic → ¬ F is_immediate_constituent_of H`. -/
theorem th55 {F H : TarskiSet.{u}} (hF : isZFFormula F) (hA : isAtomic H) :
    ¬ isImmediateConstituentOf F H := by
  rcases hA with ⟨x, y, _, _, rfl⟩ | ⟨x, y, _, _, rfl⟩
  · exact th50 hF
  · exact th51 hF

/-- `ZF_LANG:56` (`Th56`). -/
theorem th56 {F H : TarskiSet.{u}} (hF : isZFFormula F) (hN : isNegative H) :
    isImmediateConstituentOf F H ↔ F = theArgumentOf H := by
  have ⟨hA, hAeq⟩ := def30 hN
  have h := th52 hF hA; rwa [hAeq] at h

/-- `ZF_LANG:57` (`Th57`). -/
theorem th57 {F H : TarskiSet.{u}} (hF : isZFFormula F) (hC : isConjunctive H) :
    isImmediateConstituentOf F H ↔ F = theLeftArgumentOf H ∨ F = theRightArgumentOf H := by
  have ⟨hL, hR, hLR⟩ := theLeftRight_conj hC
  have h := th53 hF hL hR; rwa [hLR] at h

/-- `ZF_LANG:58` (`Th58`). -/
theorem th58 {F H : TarskiSet.{u}} (hF : isZFFormula F) (hU : isUniversal H) :
    isImmediateConstituentOf F H ↔ F = theScopeOf H := by
  have ⟨hb, hs, hbs⟩ := boundScope_univ hU
  have h := th54 hF hb hs; rwa [hbs] at h

/-- `ZF_LANG:def 40` (`Def40`): `H is_subformula_of F`. -/
def isSubformulaOf (H F : TarskiSet.{u}) : Prop :=
  ∃ n L, ORDINAL1.isNatural n ∧ num1 ≤ᵉ n ∧ FINSEQ_1.isFinSequence L ∧ FINSEQ_1.len L = n ∧
    FUNCT_1.apply L num1 = H ∧ FUNCT_1.apply L n = F ∧
    ∀ k, ORDINAL1.isNatural k → num1 ≤ᵉ k → k <ᵉ n →
      ∃ H1 F1, isZFFormula H1 ∧ isZFFormula F1 ∧
        FUNCT_1.apply L k = H1 ∧ FUNCT_1.apply L (k +ᶜ num1) = F1 ∧ isImmediateConstituentOf H1 F1

/-- `ZF_LANG:59` (`Th59`): `H is_subformula_of H`. -/
theorem th59 (H : TarskiSet.{u}) : isSubformulaOf H H := by
  refine ⟨num1, FINSEQ_1.singletonSeq H, num1_isNat,
    (nat_le_iff_sub num1_isNat num1_isNat).mpr (fun _ h => h),
    FINSEQ_1.singletonSeq_isFinSequence H, len_singleton H, apply_singleton H, apply_singleton H, ?_⟩
  intro k hk h1k hk1
  have h1 := (nat_le_iff_sub num1_isNat hk).mp h1k
  have h2 := (nat_lt_iff_mem hk num1_isNat).mp hk1
  exact False.elim (ORDINAL1.th5 h2 h1)

/-- `ZF_LANG:def 41` (`Def41`): `H is_proper_subformula_of F`. -/
def isProperSubformulaOf (H F : TarskiSet.{u}) : Prop :=
  isSubformulaOf H F ∧ H ≠ F

/-- `ZF_LANG:60` (`Th60`): `H is_immediate_constituent_of F → len H < len F`. -/
theorem th60 {H F : TarskiSet.{u}} (hH : isZFFormula H) (hic : isImmediateConstituentOf H F) :
    FINSEQ_1.len H <ᵉ FINSEQ_1.len F := by
  have hHn := FINSEQ_1.len_isNatural hH.1.1
  rcases hic with rfl | ⟨H1, hH1, rfl | rfl⟩ | ⟨x, _, rfl⟩
  · rw [negForm, FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence num2) hH.1.1, len_singleton,
        nat_add_comm num1_isNat hHn, nat_add_one hHn]
    exact (nat_lt_iff_mem hHn (omega_succ hHn)).mpr (ORDINAL1.th6 _)
  · have h3 := FINSEQ_1.singletonSeq_isFinSequence (num3 : TarskiSet.{u})
    have hH1n := FINSEQ_1.len_isNatural hH1.1.1
    rw [conjForm, FINSEQ_1.th22 (FINSEQ_1.concat_isFinSequence h3 hH.1.1) hH1.1.1, FINSEQ_1.th22 h3 hH.1.1,
        len_singleton, nat_add_comm num1_isNat hHn, nat_add_one hHn]
    have hlt1 : FINSEQ_1.len H <ᵉ ORDINAL1.succ (FINSEQ_1.len H) :=
      (nat_lt_iff_mem hHn (omega_succ hHn)).mpr (ORDINAL1.th6 _)
    have hle2 : ORDINAL1.succ (FINSEQ_1.len H) ≤ᵉ (ORDINAL1.succ (FINSEQ_1.len H) +ᶜ FINSEQ_1.len H1) :=
      NAT_1.th11 (omega_succ hHn) hH1n
    exact (nat_lt_iff_mem hHn (nat_add_isNat (omega_succ hHn) hH1n)).mpr
      ((nat_le_iff_sub (omega_succ hHn) (nat_add_isNat (omega_succ hHn) hH1n)).mp hle2 _ ((nat_lt_iff_mem hHn (omega_succ hHn)).mp hlt1))
  · have h3 := FINSEQ_1.singletonSeq_isFinSequence (num3 : TarskiSet.{u})
    have hH1n := FINSEQ_1.len_isNatural hH1.1.1
    rw [conjForm, FINSEQ_1.th22 (FINSEQ_1.concat_isFinSequence h3 hH1.1.1) hH.1.1, FINSEQ_1.th22 h3 hH1.1.1,
        len_singleton, nat_add_assoc num1_isNat hH1n hHn, nat_add_comm num1_isNat (nat_add_isNat hH1n hHn),
        nat_add_one (nat_add_isNat hH1n hHn)]
    have hle1 : FINSEQ_1.len H ⊆ (FINSEQ_1.len H1 +ᶜ FINSEQ_1.len H) := by
      rw [nat_add_comm hH1n hHn]
      exact (nat_le_iff_sub hHn (nat_add_isNat hHn hH1n)).mp (NAT_1.th11 hHn hH1n)
    have hlt2 : (FINSEQ_1.len H1 +ᶜ FINSEQ_1.len H) ∈ ORDINAL1.succ (FINSEQ_1.len H1 +ᶜ FINSEQ_1.len H) := ORDINAL1.th6 _
    rcases (ord_sub_iff (nat_isOrd hHn) (nat_isOrd (nat_add_isNat hH1n hHn))).mp hle1 with h | h
    · exact (nat_lt_iff_mem hHn (omega_succ (nat_add_isNat hH1n hHn))).mpr (ord_mem_trans (nat_isOrd (omega_succ (nat_add_isNat hH1n hHn))) h hlt2)
    · exact (nat_lt_iff_mem hHn (omega_succ (nat_add_isNat hH1n hHn))).mpr (h ▸ hlt2)
  · have h4 := FINSEQ_1.singletonSeq_isFinSequence (num4 : TarskiSet.{u})
    have hx := FINSEQ_1.singletonSeq_isFinSequence x
    rw [allForm, FINSEQ_1.th22 (FINSEQ_1.concat_isFinSequence h4 hx) hH.1.1, FINSEQ_1.th22 h4 hx,
        len_singleton, len_singleton, one_add_one, nat_add_comm num2_isNat hHn,
        ← one_add_one, ← nat_add_assoc hHn num1_isNat num1_isNat,
        nat_add_one hHn, nat_add_one (omega_succ hHn)]
    exact (nat_lt_iff_mem hHn (omega_succ (omega_succ hHn))).mpr
      (ord_mem_trans (nat_isOrd (omega_succ (omega_succ hHn))) (ORDINAL1.th6 _) (ORDINAL1.th6 _))

/-- `ZF_LANG:61` (`Th61`): `H is_immediate_constituent_of F → H is_proper_subformula_of F`. -/
theorem th61 {H F : TarskiSet.{u}} (hH : isZFFormula H) (hF : isZFFormula F)
    (hic : isImmediateConstituentOf H F) : isProperSubformulaOf H F := by
  refine ⟨?_, ?_⟩
  · let L := FINSEQ_1.singletonSeq H ^ᶠ FINSEQ_1.singletonSeq F
    have hH1 := FINSEQ_1.singletonSeq_isFinSequence H
    have hF1 := FINSEQ_1.singletonSeq_isFinSequence F
    have hL := FINSEQ_1.concat_isFinSequence hH1 hF1
    have hlen : FINSEQ_1.len L = num2 := by
      rw [FINSEQ_1.th22 hH1 hF1, len_singleton, len_singleton]; exact nat_add_one num1_isNat
    have hL1 : FUNCT_1.apply L num1 = H := FINSEQ_1.th41 hF1 H
    have hL2 : FUNCT_1.apply L num2 = F := by
      have h23 := FINSEQ_1.th23 hH1 hF1 num2_isNat
        (by rw [len_singleton, nat_add_one num1_isNat]; exact (nat_le_iff_sub num2_isNat num2_isNat).mpr (fun _ h => h))
        (by rw [len_singleton, len_singleton, nat_add_one num1_isNat]; exact (nat_le_iff_sub num2_isNat num2_isNat).mpr (fun _ h => h))
      rw [len_singleton, nat_sub_eq_of_add num2_isNat num1_isNat num1_isNat (nat_add_one num1_isNat).symm, apply_singleton] at h23
      exact h23
    refine ⟨num2, L, num2_isNat, (nat_le_iff_sub num1_isNat num2_isNat).mpr ((nat_isOrd num2_isNat).1 num1 num1_in_2),
            hL, hlen, hL1, hL2, ?_⟩
    intro k hk h1k hk2
    have hk1 : k = num1 := by
      have hle := (nat_le_iff_sub num1_isNat hk).mp h1k
      have hlt := (nat_lt_iff_mem hk num2_isNat).mp hk2
      rcases (ORDINAL1.th8 k num1).mp hlt with h | h
      · exact False.elim (ORDINAL1.th5 h hle)
      · exact h
    subst hk1
    rw [nat_add_one num1_isNat]
    exact ⟨H, F, hH, hF, hL1, hL2, hic⟩
  · intro heq; subst heq
    have hlt := (nat_lt_iff_mem (FINSEQ_1.len_isNatural hH.1.1) (FINSEQ_1.len_isNatural hH.1.1)).mp (th60 hH hic)
    exact ORDINAL1.th5 hlt (fun _ h => h)

private theorem chain_len_mono {n L : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (_h1n : num1 ≤ᵉ n)
    (hstep : ∀ k, ORDINAL1.isNatural k → num1 ≤ᵉ k → k <ᵉ n →
      ∃ H1 F1, isZFFormula H1 ∧ isZFFormula F1 ∧
        FUNCT_1.apply L k = H1 ∧ FUNCT_1.apply L (k +ᶜ num1) = F1 ∧ isImmediateConstituentOf H1 F1) :
    ∀ k, ORDINAL1.isNatural k → num1 <ᵉ k → k ≤ᵉ n →
      FINSEQ_1.len (FUNCT_1.apply L num1) <ᵉ FINSEQ_1.len (FUNCT_1.apply L k) := by
  intro k hk
  refine ORDINAL1.sch_TransfiniteInd (P := fun m => ORDINAL1.isNatural m → num1 <ᵉ m → m ≤ᵉ n →
      FINSEQ_1.len (FUNCT_1.apply L num1) <ᵉ FINSEQ_1.len (FUNCT_1.apply L m)) ?_ k (nat_isOrd hk) hk
  intro m hmO hIH hmN h1m hmn
  have hm0 : m ≠ ∅ := fun h0 => not_mem_empty num1 (h0 ▸ (nat_lt_iff_mem num1_isNat hmN).mp h1m)
  have hm_notlim : ¬ ORDINAL1.isLimitOrdinal m := fun hlim =>
    ORDINAL1.th5 hmN (ORDINAL1.def11.2.2.2 m hmO (by rcases ORDINAL1.th14 ORDINAL1.empty_isOrdinal hmO with h | h | h; exact h; exact False.elim (hm0 h.symm); exact False.elim (not_mem_empty m h)) hlim)
  obtain ⟨p, hpO, rfl⟩ := (ORDINAL1.th29 hmO).mp hm_notlim
  have hpN : ORDINAL1.isNatural p := omega_isOrd.1 _ hmN _ (ORDINAL1.th6 p)
  have h1p : num1 ≤ᵉ p := by
    have hlt := (nat_lt_iff_mem num1_isNat hmN).mp h1m
    rcases (ORDINAL1.th8 num1 p).mp hlt with h | rfl
    · exact (nat_le_iff_sub num1_isNat hpN).mpr (hpO.1 num1 h)
    · exact (nat_le_iff_sub num1_isNat num1_isNat).mpr (fun _ h => h)
  have hpn : p <ᵉ n := by
    have hsp_sub := (nat_le_iff_sub hmN hn).mp hmn
    exact (nat_lt_iff_mem hpN hn).mpr (hsp_sub p (ORDINAL1.th6 p))
  obtain ⟨H1, F1, hH1, hF1, hpH1, hspF1, hic⟩ := hstep p hpN h1p hpn
  rw [nat_add_one hpN] at hspF1
  have hlt_step : FINSEQ_1.len H1 <ᵉ FINSEQ_1.len F1 := th60 hH1 hic
  rw [← hpH1, ← hspF1] at hlt_step
  by_cases hp1 : p = num1
  · subst hp1; exact hlt_step
  · have h1_lt_p : num1 <ᵉ p := by
      rcases (ord_sub_iff (nat_isOrd num1_isNat) hpO).mp ((nat_le_iff_sub num1_isNat hpN).mp h1p) with h | h
      · exact (nat_lt_iff_mem num1_isNat hpN).mpr h
      · exact False.elim (hp1 h.symm)
    have hprev := hIH p (ORDINAL1.th6 p) hpN h1_lt_p ((nat_le_iff_sub hpN hn).mpr ((nat_isOrd hn).1 p ((nat_lt_iff_mem hpN hn).mp hpn)))
    have h1n' := FINSEQ_1.len_isNatural (by
      have h1_lt_n : num1 <ᵉ n := (nat_lt_iff_mem num1_isNat hn).mpr (ord_mem_trans (nat_isOrd hn) ((nat_lt_iff_mem num1_isNat hpN).mp h1_lt_p) ((nat_lt_iff_mem hpN hn).mp hpn))
      obtain ⟨A0, _, hA0, _, hL1A0, _, _⟩ := hstep num1 num1_isNat ((nat_le_iff_sub num1_isNat num1_isNat).mpr (fun _ h => h)) h1_lt_n
      exact hL1A0 ▸ hA0.1.1)
    have hpn' := FINSEQ_1.len_isNatural (hpH1 ▸ hH1.1.1)
    have hspn' := FINSEQ_1.len_isNatural (hspF1 ▸ hF1.1.1)
    exact (nat_lt_iff_mem h1n' hspn').mpr (ord_mem_trans (nat_isOrd hspn') ((nat_lt_iff_mem h1n' hpn').mp hprev) ((nat_lt_iff_mem hpn' hspn').mp hlt_step))

/-- `ZF_LANG:62` (`Th62`): `H is_proper_subformula_of F → len H < len F`. -/
theorem th62 {H F : TarskiSet.{u}} (h : isProperSubformulaOf H F) :
    FINSEQ_1.len H <ᵉ FINSEQ_1.len F := by
  obtain ⟨⟨n, L, hn, h1n, _, _, hL1, hLn, hstep⟩, hne⟩ := h
  have h1_lt_n : num1 <ᵉ n := by
    rcases (ord_sub_iff (nat_isOrd num1_isNat) (nat_isOrd hn)).mp ((nat_le_iff_sub num1_isNat hn).mp h1n) with hlt | heq
    · exact (nat_lt_iff_mem num1_isNat hn).mpr hlt
    · rw [← heq] at hLn; exact False.elim (hne (hL1.symm.trans hLn))
  have hlt := chain_len_mono hn h1n hstep n hn h1_lt_n ((nat_le_iff_sub hn hn).mpr (fun _ hx => hx))
  rwa [hL1, hLn] at hlt

/-- `ZF_LANG:63` (`Th63`): `H is_proper_subformula_of F → ∃ G, G is_immediate_constituent_of F`. -/
theorem th63 {H F : TarskiSet.{u}} (h : isProperSubformulaOf H F) :
    ∃ G, isZFFormula G ∧ isImmediateConstituentOf G F := by
  obtain ⟨⟨n, L, hn, h1n, _, _, hL1, hLn, hstep⟩, hne⟩ := h
  have h1_lt_n : num1 <ᵉ n := by
    rcases (ord_sub_iff (nat_isOrd num1_isNat) (nat_isOrd hn)).mp ((nat_le_iff_sub num1_isNat hn).mp h1n) with hlt | heq
    · exact (nat_lt_iff_mem num1_isNat hn).mpr hlt
    · rw [← heq] at hLn; exact False.elim (hne (hL1.symm.trans hLn))
  have hn0 : n ≠ ∅ := fun h0 => not_mem_empty num1 (h0 ▸ (nat_lt_iff_mem num1_isNat hn).mp h1_lt_n)
  have hn_notlim : ¬ ORDINAL1.isLimitOrdinal n := fun hlim =>
    ORDINAL1.th5 hn (ORDINAL1.def11.2.2.2 n (nat_isOrd hn) (by rcases ORDINAL1.th14 ORDINAL1.empty_isOrdinal (nat_isOrd hn) with h | h | h; exact h; exact False.elim (hn0 h.symm); exact False.elim (not_mem_empty n h)) hlim)
  obtain ⟨p, hpO, rfl⟩ := (ORDINAL1.th29 (nat_isOrd hn)).mp hn_notlim
  have hpN : ORDINAL1.isNatural p := omega_isOrd.1 _ hn _ (ORDINAL1.th6 p)
  have h1p : num1 ≤ᵉ p := by
    rcases (ORDINAL1.th8 num1 p).mp ((nat_lt_iff_mem num1_isNat hn).mp h1_lt_n) with h | rfl
    · exact (nat_le_iff_sub num1_isNat hpN).mpr (hpO.1 num1 h)
    · exact (nat_le_iff_sub num1_isNat num1_isNat).mpr (fun _ hx => hx)
  have hpn : p <ᵉ ORDINAL1.succ p := (nat_lt_iff_mem hpN hn).mpr (ORDINAL1.th6 p)
  obtain ⟨H1, F1, hH1, _, _, hspF1, hic⟩ := hstep p hpN h1p hpn
  rw [nat_add_one hpN, hLn] at hspF1
  exact ⟨H1, hH1, hspF1 ▸ hic⟩

private theorem isSubformulaOf_trans {F G H : TarskiSet.{u}}
    (hFG : isSubformulaOf F G) (hGH : isSubformulaOf G H) : isSubformulaOf F H := by
  obtain ⟨n1, L1, hn1, h1n1, _, _, hL1_1, hL1_n, hstep1⟩ := hFG
  obtain ⟨n2, L2, hn2, h1n2, _, _, hL2_1, hL2_n, hstep2⟩ := hGH
  have hn2_0 : n2 ≠ ∅ := fun h0 => not_mem_empty num0 (h0 ▸ (nat_le_iff_sub num1_isNat hn2).mp h1n2 num0 num0_in_1)
  have hn2_notlim : ¬ ORDINAL1.isLimitOrdinal n2 := fun hlim =>
    ORDINAL1.th5 hn2 (ORDINAL1.def11.2.2.2 n2 (nat_isOrd hn2) (by rcases ORDINAL1.th14 ORDINAL1.empty_isOrdinal (nat_isOrd hn2) with h | h | h; exact h; exact False.elim (hn2_0 h.symm); exact False.elim (not_mem_empty n2 h)) hlim)
  obtain ⟨p2, hp2O, rfl⟩ := (ORDINAL1.th29 (nat_isOrd hn2)).mp hn2_notlim
  have hp2N : ORDINAL1.isNatural p2 := omega_isOrd.1 _ hn2 _ (ORDINAL1.th6 p2)
  let m := n1 +ᶜ p2
  have hmN : ORDINAL1.isNatural m := nat_add_isNat hn1 hp2N
  let val : TarskiSet.{u} → TarskiSet.{u} := fun k =>
    if k ≤ᵉ n1 then FUNCT_1.apply L1 k else FUNCT_1.apply L2 ((k -ᶜ n1) +ᶜ num1)
  obtain ⟨L, hLfun, hLdom, hLapp⟩ := FUNCT_1.sch_Lambda (FINSEQ_1.Seg m) val
  have hLfs : FINSEQ_1.isFinSequence L := ⟨hLfun, m, hmN, hLdom⟩
  have hLlen : FINSEQ_1.len L = m := FINSEQ_1.len_eq_of_dom hLfs hmN hLdom
  have h1m : num1 ≤ᵉ m := NAT_1.th12 num1_isNat hn1 hp2N h1n1
  have h1_in_m : num1 ∈ FINSEQ_1.Seg m :=
    (FINSEQ_1.th1 num1_isNat).mpr ⟨(nat_le_iff_sub num1_isNat num1_isNat).mpr (fun _ h => h), h1m⟩
  have hm_in_m : m ∈ FINSEQ_1.Seg m :=
    (FINSEQ_1.th1 hmN).mpr ⟨h1m, (nat_le_iff_sub hmN hmN).mpr (fun _ h => h)⟩
  have hL_1 : FUNCT_1.apply L num1 = F := by
    rw [hLapp num1 h1_in_m]; simp only [val, h1n1, ↓reduceIte]; exact hL1_1
  have hL_m : FUNCT_1.apply L m = H := by
    rw [hLapp m hm_in_m]
    by_cases hp20 : p2 = ∅
    · subst hp20
      have hmeq : m = n1 := nat_add_zero hn1
      rw [hmeq]
      simp only [val, (nat_le_iff_sub hn1 hn1).mpr (fun _ h => h), ↓reduceIte]
      rw [← num1_eq_succ_0] at hL2_n; exact hL1_n.trans (hL2_1.symm.trans hL2_n)
    · have hn1_lt_m : ¬ m ≤ᵉ n1 := by
        intro hle
        have h0p2 : (∅ : TarskiSet.{u}) ∈ p2 := by
          rcases ORDINAL1.th14 ORDINAL1.empty_isOrdinal hp2O with h | h | h
          · exact h
          · exact False.elim (hp20 h.symm)
          · exact False.elim (not_mem_empty p2 h)
        have h1p2 : num1 ≤ᵉ p2 := (nat_le_iff_sub num1_isNat hp2N).mpr (num1_eq_succ_0 ▸ (ORDINAL1.th21 ORDINAL1.empty_isOrdinal hp2O).mp h0p2)
        have hsub : (n1 +ᶜ num1) ⊆ m :=
          (nat_le_iff_sub (nat_add_isNat hn1 num1_isNat) hmN).mp (nat_add_le_add_left hn1 num1_isNat hp2N h1p2)
        rw [nat_add_one hn1] at hsub
        exact ORDINAL1.th5 (ORDINAL1.th6 n1) (fun z hz => (nat_le_iff_sub hmN hn1).mp hle z (hsub z hz))
      simp only [val, hn1_lt_m, ↓reduceIte]
      have hsub : (m -ᶜ n1) = p2 := nat_sub_eq_of_add hmN hn1 hp2N rfl
      rw [hsub, nat_add_one hp2N]; exact hL2_n
  refine ⟨m, L, hmN, h1m, hLfs, hLlen, hL_1, hL_m, ?_⟩
  intro k hk h1k hkm
  have hks_le_m : (k +ᶜ num1) ≤ᵉ m := by
    rw [nat_add_one hk]
    exact (nat_le_iff_sub (omega_succ hk) hmN).mpr ((ORDINAL1.th21 (nat_isOrd hk) (nat_isOrd hmN)).mp ((nat_lt_iff_mem hk hmN).mp hkm))
  have hk_in : k ∈ FINSEQ_1.Seg m := (FINSEQ_1.th1 hk).mpr ⟨h1k, (nat_le_iff_sub hk hmN).mpr ((nat_isOrd hmN).1 k ((nat_lt_iff_mem hk hmN).mp hkm))⟩
  have hks_in : (k +ᶜ num1) ∈ FINSEQ_1.Seg m :=
    (FINSEQ_1.th1 (nat_add_isNat hk num1_isNat)).mpr ⟨NAT_1.th12 num1_isNat hk num1_isNat h1k, hks_le_m⟩
  rw [hLapp k hk_in, hLapp (k +ᶜ num1) hks_in]
  by_cases hkn1 : k <ᵉ n1
  · have hkle : k ≤ᵉ n1 := (nat_le_iff_sub hk hn1).mpr ((nat_isOrd hn1).1 k ((nat_lt_iff_mem hk hn1).mp hkn1))
    have hksle : (k +ᶜ num1) ≤ᵉ n1 := by
      rw [nat_add_one hk]
      exact (nat_le_iff_sub (omega_succ hk) hn1).mpr ((ORDINAL1.th21 (nat_isOrd hk) (nat_isOrd hn1)).mp ((nat_lt_iff_mem hk hn1).mp hkn1))
    simp only [val, hkle, hksle, ↓reduceIte]
    exact hstep1 k hk h1k hkn1
  · have hn1_le_k : n1 ≤ᵉ k := by
      rcases ORDINAL1.th14 (nat_isOrd hn1) (nat_isOrd hk) with h | rfl | h
      · exact (nat_le_iff_sub hn1 hk).mpr ((nat_isOrd hk).1 n1 h)
      · exact (nat_le_iff_sub hn1 hn1).mpr (fun _ h => h)
      · exact False.elim (hkn1 ((nat_lt_iff_mem hk hn1).mpr h))
    have hks_not_le : ¬ (k +ᶜ num1) ≤ᵉ n1 := by
      intro hle
      have h1 := (nat_le_iff_sub (nat_add_isNat hk num1_isNat) hn1).mp hle
      rw [nat_add_one hk] at h1
      exact ORDINAL1.th5 (ORDINAL1.th6 k) (fun z hz => (nat_le_iff_sub hn1 hk).mp hn1_le_k z (h1 z hz))
    obtain ⟨d, hdN, hkeq⟩ := NAT_1.th10 hn1 hk hn1_le_k
    have hsub_k : (k -ᶜ n1) = d := nat_sub_eq_of_add hk hn1 hdN hkeq
    have hsub_ks : ((k +ᶜ num1) -ᶜ n1) = d +ᶜ num1 :=
      nat_sub_eq_of_add (nat_add_isNat hk num1_isNat) hn1 (nat_add_isNat hdN num1_isNat)
        (by rw [hkeq, nat_add_assoc hn1 hdN num1_isNat])
    have hd_lt_p2 : d <ᵉ p2 := by
      have hmem := (nat_lt_iff_mem hk hmN).mp hkm
      rw [hkeq] at hmem
      refine Classical.byContradiction fun hnd => ?_
      have hp2d : p2 ≤ᵉ d := by
        rcases ORDINAL1.th14 hp2O (nat_isOrd hdN) with h | rfl | h
        · exact (nat_le_iff_sub hp2N hdN).mpr ((nat_isOrd hdN).1 p2 h)
        · exact (nat_le_iff_sub hp2N hp2N).mpr (fun _ h => h)
        · exact False.elim (hnd ((nat_lt_iff_mem hdN hp2N).mpr h))
      have hle := (nat_le_iff_sub hmN (nat_add_isNat hn1 hdN)).mp (nat_add_le_add_left hn1 hp2N hdN hp2d)
      exact ORDINAL1.th5 hmem hle
    have hd1_lt_n2 : (d +ᶜ num1) <ᵉ ORDINAL1.succ p2 := by
      rw [nat_add_one hdN]
      exact (nat_lt_iff_mem (omega_succ hdN) hn2).mpr (by
        have h1 := (ORDINAL1.th21 (nat_isOrd hdN) hp2O).mp ((nat_lt_iff_mem hdN hp2N).mp hd_lt_p2)
        rcases (ord_sub_iff (nat_isOrd (omega_succ hdN)) hp2O).mp h1 with h | h
        · exact (ORDINAL1.th8 _ p2).mpr (Or.inl h)
        · exact h ▸ ORDINAL1.th6 p2)
    have h1_le_d1 : num1 ≤ᵉ (d +ᶜ num1) := by
      rw [nat_add_comm hdN num1_isNat]; exact NAT_1.th11 num1_isNat hdN
    have hst := hstep2 (d +ᶜ num1) (nat_add_isNat hdN num1_isNat) h1_le_d1 hd1_lt_n2
    by_cases hkeqn1 : k = n1
    · have hd0 : d = ∅ := by
        have h := hkeq; rw [hkeqn1] at h
        have hs := nat_sub_eq_of_add hn1 hn1 hdN h
        have hs0 := nat_sub_eq_of_add hn1 hn1 num0_isNat (nat_add_zero hn1).symm
        exact hs.symm.trans hs0
      have hkle : k ≤ᵉ n1 := hkeqn1 ▸ (nat_le_iff_sub hn1 hn1).mpr (fun _ h => h)
      simp only [val, hkle, hks_not_le, ↓reduceIte, hsub_ks, hd0, nat_zero_add num1_isNat]
      rw [hkeqn1, hL1_n, ← hL2_1]
      rw [hd0, nat_zero_add num1_isNat] at hst
      exact hst
    · have hk_not_le : ¬ k ≤ᵉ n1 := fun hle =>
        hkeqn1 ((XBOOLE_0.def10).mpr ⟨(nat_le_iff_sub hk hn1).mp hle, (nat_le_iff_sub hn1 hk).mp hn1_le_k⟩)
      simp only [val, hk_not_le, hks_not_le, ↓reduceIte, hsub_k, hsub_ks]
      exact hst

private theorem properSubformula_isZF {F G : TarskiSet.{u}}
    (h : isProperSubformulaOf F G) : isZFFormula F ∧ isZFFormula G := by
  obtain ⟨⟨n, L, hn, h1n, _, _, hL1, hLn, hstep⟩, hne⟩ := h
  have h1_lt_n : num1 <ᵉ n := ⟨h1n, fun h1eq => hne (by rw [← hL1, h1eq, hLn])⟩
  obtain ⟨A, _, hA, _, hA1, _, _⟩ := hstep num1 num1_isNat ((nat_le_iff_sub num1_isNat num1_isNat).mpr (fun _ hx => hx)) h1_lt_n
  have hF : isZFFormula F := hL1 ▸ hA1 ▸ hA
  rcases NAT_1.th6 hn with rfl | ⟨p, hpN, rfl⟩
  · exact False.elim (not_mem_empty num1 ((nat_lt_iff_mem num1_isNat num0_isNat).mp h1_lt_n))
  · have h1p : num1 ≤ᵉ p := by
      rcases NAT_1.th6 hpN with rfl | ⟨q, hqN, rfl⟩
      · rw [nat_zero_add num1_isNat] at h1_lt_n
        exact False.elim (h1_lt_n.2 rfl)
      · exact NAT_1.th12 num1_isNat num1_isNat hqN ((nat_le_iff_sub num1_isNat num1_isNat).mpr (fun _ hx => hx)) |> fun h => by
          rwa [nat_add_comm num1_isNat hqN] at h
    have hpn : p <ᵉ (p +ᶜ num1) := by
      rw [nat_add_one hpN]; exact (nat_lt_iff_mem hpN (omega_succ hpN)).mpr (ORDINAL1.th6 p)
    obtain ⟨_, B, _, hB, _, hBn, _⟩ := hstep p hpN h1p hpn
    exact ⟨hF, hLn ▸ hBn ▸ hB⟩

/-- `ZF_LANG:64` (`Th64`): transitivity of `isProperSubformulaOf`. -/
theorem th64 {F G H : TarskiSet.{u}}
    (hFG : isProperSubformulaOf F G) (hGH : isProperSubformulaOf G H) :
    isProperSubformulaOf F H := by
  refine ⟨isSubformulaOf_trans hFG.1 hGH.1, ?_⟩
  intro heq; subst heq
  have ⟨hF, hG⟩ := properSubformula_isZF hFG
  exact nat_lt_asymm (FINSEQ_1.len_isNatural hF.1.1) (FINSEQ_1.len_isNatural hG.1.1) (th62 hFG) (th62 hGH)

/-- `ZF_LANG:65` (`Th65`): transitivity of `isSubformulaOf`. -/
theorem th65 {F G H : TarskiSet.{u}}
    (hFG : isSubformulaOf F G) (hGH : isSubformulaOf G H) :
    isSubformulaOf F H := isSubformulaOf_trans hFG hGH

/-- `ZF_LANG:66` (unlabeled): antisymmetry of `isSubformulaOf`. -/
theorem th66 {G H : TarskiSet.{u}}
    (hGH : isSubformulaOf G H) (hHG : isSubformulaOf H G) : G = H := by
  refine Classical.byContradiction fun hne => ?_
  have ⟨hG, hH⟩ := properSubformula_isZF ⟨hGH, hne⟩
  exact nat_lt_asymm (FINSEQ_1.len_isNatural hG.1.1) (FINSEQ_1.len_isNatural hH.1.1) (th62 ⟨hGH, hne⟩) (th62 ⟨hHG, fun h => hne h.symm⟩)

/-- `ZF_LANG:67` (`Th67`): `¬ F is_proper_subformula_of (x '=' y)`. -/
theorem th67 {F x y : TarskiSet.{u}} : ¬ isProperSubformulaOf F (eqForm x y) := by
  intro h
  obtain ⟨G, hG, hic⟩ := th63 h
  exact th50 hG hic

/-- `ZF_LANG:68` (`Th68`): `¬ F is_proper_subformula_of (x 'in' y)`. -/
theorem th68 {F x y : TarskiSet.{u}} : ¬ isProperSubformulaOf F (inForm x y) := by
  intro h
  obtain ⟨G, hG, hic⟩ := th63 h
  exact th51 hG hic

/-- Helper: peel off the last step of a proper subformula chain. -/
private theorem proper_subformula_last_step {F H : TarskiSet.{u}}
    (h : isProperSubformulaOf F H) :
    ∃ G, isZFFormula G ∧ isSubformulaOf F G ∧ isImmediateConstituentOf G H := by
  obtain ⟨⟨n, L, hn, h1n, hLfs, hLlen, hL1, hLn, hstep⟩, hne⟩ := h
  have h1_lt_n : num1 <ᵉ n := by
    rcases (ord_sub_iff (nat_isOrd num1_isNat) (nat_isOrd hn)).mp ((nat_le_iff_sub num1_isNat hn).mp h1n) with hlt | heq
    · exact (nat_lt_iff_mem num1_isNat hn).mpr hlt
    · rw [← heq] at hLn; exact False.elim (hne (hL1.symm.trans hLn))
  have hn0 : n ≠ ∅ := fun h0 => not_mem_empty num1 (h0 ▸ (nat_lt_iff_mem num1_isNat hn).mp h1_lt_n)
  have hn_notlim : ¬ ORDINAL1.isLimitOrdinal n := fun hlim =>
    ORDINAL1.th5 hn (ORDINAL1.def11.2.2.2 n (nat_isOrd hn) (by rcases ORDINAL1.th14 ORDINAL1.empty_isOrdinal (nat_isOrd hn) with h | h | h; exact h; exact False.elim (hn0 h.symm); exact False.elim (not_mem_empty n h)) hlim)
  obtain ⟨p, hpO, rfl⟩ := (ORDINAL1.th29 (nat_isOrd hn)).mp hn_notlim
  have hpN : ORDINAL1.isNatural p := omega_isOrd.1 _ hn _ (ORDINAL1.th6 p)
  have h1p : num1 ≤ᵉ p := by
    rcases (ORDINAL1.th8 num1 p).mp ((nat_lt_iff_mem num1_isNat hn).mp h1_lt_n) with h | rfl
    · exact (nat_le_iff_sub num1_isNat hpN).mpr (hpO.1 num1 h)
    · exact (nat_le_iff_sub num1_isNat num1_isNat).mpr (fun _ hx => hx)
  have hpn : p <ᵉ ORDINAL1.succ p := (nat_lt_iff_mem hpN hn).mpr (ORDINAL1.th6 p)
  obtain ⟨G, F1, hG, _, hpG, hspF1, hic⟩ := hstep p hpN h1p hpn
  rw [nat_add_one hpN, hLn] at hspF1
  -- Restrict L to Seg p
  let L' := RELAT_1.restrict L (FINSEQ_1.Seg p)
  have hSeg_sub : FINSEQ_1.Seg p ⊆ RELAT_1.dom L := by
    rw [(FINSEQ_1.def3 hLfs).symm, hLlen]
    exact (FINSEQ_1.th5 hpN hn).mp ((nat_le_iff_sub hpN hn).mpr ((nat_isOrd hn).1 p (ORDINAL1.th6 p)))
  have hL'fun : FUNCT_1.isFunction L' := FUNCT_1.restrict_isFunction hLfs.1
  have hL'dom : RELAT_1.dom L' = FINSEQ_1.Seg p := RELAT_1.th62 hSeg_sub
  have hL'fs : FINSEQ_1.isFinSequence L' := ⟨hL'fun, p, hpN, hL'dom⟩
  have hL'len : FINSEQ_1.len L' = p := FINSEQ_1.len_eq_of_dom hL'fs hpN hL'dom
  have h1in : num1 ∈ FINSEQ_1.Seg p := (FINSEQ_1.th1 num1_isNat).mpr ⟨(nat_le_iff_sub num1_isNat num1_isNat).mpr (fun _ hx => hx), h1p⟩
  have hpin : p ∈ FINSEQ_1.Seg p := (FINSEQ_1.th1 hpN).mpr ⟨h1p, (nat_le_iff_sub hpN hpN).mpr (fun _ hx => hx)⟩
  have hL'1 : FUNCT_1.apply L' num1 = F := (FUNCT_1.th49 hLfs.1.2 h1in).trans hL1
  have hL'p : FUNCT_1.apply L' p = G := (FUNCT_1.th49 hLfs.1.2 hpin).trans hpG
  refine ⟨G, hG, ⟨p, L', hpN, h1p, hL'fs, hL'len, hL'1, hL'p, ?_⟩, hspF1 ▸ hic⟩
  intro k hk h1k hkp
  have hkin : k ∈ FINSEQ_1.Seg p := (FINSEQ_1.th1 hk).mpr ⟨h1k, (nat_le_iff_sub hk hpN).mpr (hpO.1 k ((nat_lt_iff_mem hk hpN).mp hkp))⟩
  have hksin : (k +ᶜ num1) ∈ FINSEQ_1.Seg p := by
    refine (FINSEQ_1.th1 (nat_add_isNat hk num1_isNat)).mpr ⟨NAT_1.th12 num1_isNat hk num1_isNat h1k, ?_⟩
    rw [nat_add_one hk]
    exact (nat_le_iff_sub (omega_succ hk) hpN).mpr ((ORDINAL1.th21 (nat_isOrd hk) hpO).mp ((nat_lt_iff_mem hk hpN).mp hkp))
  rw [FUNCT_1.th49 hLfs.1.2 hkin, FUNCT_1.th49 hLfs.1.2 hksin]
  exact hstep k hk h1k ((nat_lt_iff_mem hk hn).mpr (ord_mem_trans (nat_isOrd hn) ((nat_lt_iff_mem hk hpN).mp hkp) (ORDINAL1.th6 p)))

/-- `ZF_LANG:69` (`Th69`): `F is_proper_subformula_of ('not' H) → F is_subformula_of H`. -/
theorem th69 {F H : TarskiSet.{u}} (hH : isZFFormula H)
    (h : isProperSubformulaOf F (negForm H)) : isSubformulaOf F H := by
  obtain ⟨G, hG, hFG, hic⟩ := proper_subformula_last_step h
  rw [(th52 hG hH).mp hic] at hFG
  exact hFG

/-- `ZF_LANG:70` (`Th70`): `F is_proper_subformula_of (G '&' H) → F is_subformula_of G ∨ F is_subformula_of H`. -/
theorem th70 {F G H : TarskiSet.{u}} (hG : isZFFormula G) (hH : isZFFormula H)
    (h : isProperSubformulaOf F (conjForm G H)) : isSubformulaOf F G ∨ isSubformulaOf F H := by
  obtain ⟨K, hK, hFK, hic⟩ := proper_subformula_last_step h
  rcases (th53 hK hG hH).mp hic with rfl | rfl
  · exact Or.inl hFK
  · exact Or.inr hFK

/-- `ZF_LANG:71` (`Th71`): `F is_proper_subformula_of All(x, H) → F is_subformula_of H`. -/
theorem th71 {F x H : TarskiSet.{u}} (hx : isVariable x) (hH : isZFFormula H)
    (h : isProperSubformulaOf F (allForm x H)) : isSubformulaOf F H := by
  obtain ⟨G, hG, hFG, hic⟩ := proper_subformula_last_step h
  rw [(th54 hG hx hH).mp hic] at hFG
  exact hFG

/-- `ZF_LANG:72` (unlabeled): `H is atomic → ¬ F is_proper_subformula_of H`. -/
theorem th72 {F H : TarskiSet.{u}} (hA : isAtomic H) : ¬ isProperSubformulaOf F H := by
  rcases hA with ⟨x, y, _, _, rfl⟩ | ⟨x, y, _, _, rfl⟩
  · exact th67
  · exact th68

/-- `ZF_LANG:73` (unlabeled): `H is negative → the_argument_of H is_proper_subformula_of H`. -/
theorem th73 {H : TarskiSet.{u}} (hH : isZFFormula H) (hN : isNegative H) :
    isProperSubformulaOf (theArgumentOf H) H := by
  have ⟨hA, hAeq⟩ := def30 hN
  exact th61 hA hH ((th56 hA hN).mpr rfl)

/-- `ZF_LANG:74` (unlabeled). -/
theorem th74 {H : TarskiSet.{u}} (hH : isZFFormula H) (hC : isConjunctive H) :
    isProperSubformulaOf (theLeftArgumentOf H) H ∧ isProperSubformulaOf (theRightArgumentOf H) H := by
  have ⟨hL, hR, _⟩ := theLeftRight_conj hC
  exact ⟨th61 hL hH ((th57 hL hC).mpr (Or.inl rfl)), th61 hR hH ((th57 hR hC).mpr (Or.inr rfl))⟩

/-- `ZF_LANG:75` (unlabeled). -/
theorem th75 {H : TarskiSet.{u}} (hH : isZFFormula H) (hU : isUniversal H) :
    isProperSubformulaOf (theScopeOf H) H := by
  have ⟨_, hs, _⟩ := boundScope_univ hU
  exact th61 hs hH ((th58 hs hU).mpr rfl)

/-- `ZF_LANG:76` (`Th76`): `H is_subformula_of (x '=' y) ↔ H = x '=' y`. -/
theorem th76 {H x y : TarskiSet.{u}} : isSubformulaOf H (eqForm x y) ↔ H = eqForm x y := by
  constructor
  · intro h; refine Classical.byContradiction fun hne => th67 ⟨h, hne⟩
  · rintro rfl; exact th59 _

/-- `ZF_LANG:77` (`Th77`): `H is_subformula_of (x 'in' y) ↔ H = x 'in' y`. -/
theorem th77 {H x y : TarskiSet.{u}} : isSubformulaOf H (inForm x y) ↔ H = inForm x y := by
  constructor
  · intro h; refine Classical.byContradiction fun hne => th68 ⟨h, hne⟩
  · rintro rfl; exact th59 _

/-- `ZF_LANG:def 42` (`Def42`): `Subformulae H = { F ∈ WFF | F is_subformula_of H }`. -/
noncomputable def Subformulae (H : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (WFF : TarskiSet.{u}) (fun F => isSubformulaOf F H))

theorem mem_Subformulae {H a : TarskiSet.{u}} :
    a ∈ Subformulae H ↔ isZFFormula a ∧ isSubformulaOf a H := by
  have h := Classical.choose_spec (XBOOLE_0.sch_separation (WFF : TarskiSet.{u}) (fun F => isSubformulaOf F H)) a
  exact h.trans ⟨fun ⟨hW, hs⟩ => ⟨th4.mpr hW, hs⟩, fun ⟨hF, hs⟩ => ⟨hF.2, hs⟩⟩

/-- `ZF_LANG:78` (`Th78`): `G ∈ Subformulae H → G is_subformula_of H`. -/
theorem th78 {G H : TarskiSet.{u}} (h : G ∈ Subformulae H) : isSubformulaOf G H :=
  (mem_Subformulae.mp h).2

/-- `ZF_LANG:79` (`Th79`): `F is_subformula_of H → Subformulae F ⊆ Subformulae H`. -/
theorem th79 {F H : TarskiSet.{u}} (h : isSubformulaOf F H) : Subformulae F ⊆ Subformulae H := by
  intro a ha
  have ⟨haF, haSub⟩ := mem_Subformulae.mp ha
  exact mem_Subformulae.mpr ⟨haF, th65 haSub h⟩

/-- `ZF_LANG:80` (`Th80`): `Subformulae (x '=' y) = { x '=' y }`. -/
theorem th80 {x y : TarskiSet.{u}} (hx : isVariable x) (hy : isVariable y) :
    Subformulae (eqForm x y) = TARSKI.singleton (eqForm x y) := by
  apply TARSKI.th1; intro a
  rw [mem_Subformulae, TARSKI.singleton_iff, th76]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ reg_eqForm_zf hx hy, h⟩⟩

/-- `ZF_LANG:81` (`Th81`): `Subformulae (x 'in' y) = { x 'in' y }`. -/
theorem th81 {x y : TarskiSet.{u}} (hx : isVariable x) (hy : isVariable y) :
    Subformulae (inForm x y) = TARSKI.singleton (inForm x y) := by
  apply TARSKI.th1; intro a
  rw [mem_Subformulae, TARSKI.singleton_iff, th77]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ reg_inForm_zf hx hy, h⟩⟩

/-- `ZF_LANG:82` (`Th82`): `Subformulae ('not' H) = Subformulae H ∪ { 'not' H }`. -/
theorem th82 {H : TarskiSet.{u}} (hH : isZFFormula H) :
    Subformulae (negForm H) = Subformulae H ∪ TARSKI.singleton (negForm H) := by
  apply TARSKI.th1; intro a
  rw [XBOOLE_0.def3, mem_Subformulae, mem_Subformulae, TARSKI.singleton_iff]
  constructor
  · rintro ⟨ha, hsub⟩
    by_cases heq : a = negForm H
    · exact Or.inr heq
    · exact Or.inl ⟨ha, th69 hH ⟨hsub, heq⟩⟩
  · rintro (⟨ha, hsub⟩ | rfl)
    · exact ⟨ha, th65 hsub (th61 hH (reg_negForm_zf hH) (Or.inl rfl)).1⟩
    · exact ⟨reg_negForm_zf hH, th59 _⟩

/-- `ZF_LANG:83` (`Th83`): `Subformulae (H '&' F) = Subformulae H ∪ Subformulae F ∪ { H '&' F }`. -/
theorem th83 {H F : TarskiSet.{u}} (hH : isZFFormula H) (hF : isZFFormula F) :
    Subformulae (conjForm H F) = (Subformulae H ∪ Subformulae F) ∪ TARSKI.singleton (conjForm H F) := by
  apply TARSKI.th1; intro a
  rw [XBOOLE_0.def3, XBOOLE_0.def3, mem_Subformulae, mem_Subformulae, mem_Subformulae, TARSKI.singleton_iff]
  constructor
  · rintro ⟨ha, hsub⟩
    by_cases heq : a = conjForm H F
    · exact Or.inr heq
    · rcases th70 hH hF ⟨hsub, heq⟩ with h1 | h2
      · exact Or.inl (Or.inl ⟨ha, h1⟩)
      · exact Or.inl (Or.inr ⟨ha, h2⟩)
  · rintro ((⟨ha, h1⟩ | ⟨ha, h2⟩) | rfl)
    · exact ⟨ha, th65 h1 (th61 hH (reg_conjForm_zf hH hF) ((th53 hH hH hF).mpr (Or.inl rfl))).1⟩
    · exact ⟨ha, th65 h2 (th61 hF (reg_conjForm_zf hH hF) ((th53 hF hH hF).mpr (Or.inr rfl))).1⟩
    · exact ⟨reg_conjForm_zf hH hF, th59 _⟩

/-- `ZF_LANG:84` (`Th84`): `Subformulae All(x, H) = Subformulae H ∪ { All(x, H) }`. -/
theorem th84 {x H : TarskiSet.{u}} (hx : isVariable x) (hH : isZFFormula H) :
    Subformulae (allForm x H) = Subformulae H ∪ TARSKI.singleton (allForm x H) := by
  apply TARSKI.th1; intro a
  rw [XBOOLE_0.def3, mem_Subformulae, mem_Subformulae, TARSKI.singleton_iff]
  constructor
  · rintro ⟨ha, hsub⟩
    by_cases heq : a = allForm x H
    · exact Or.inr heq
    · exact Or.inl ⟨ha, th71 hx hH ⟨hsub, heq⟩⟩
  · rintro (⟨ha, hsub⟩ | rfl)
    · exact ⟨ha, th65 hsub (th61 hH (reg_allForm_zf hx hH) ((th54 hH hx hH).mpr rfl)).1⟩
    · exact ⟨reg_allForm_zf hx hH, th59 _⟩

/-- `ZF_LANG:85` (unlabeled): `H is atomic ↔ Subformulae H = { H }`. -/
theorem th85 {H : TarskiSet.{u}} (hH : isZFFormula H) :
    isAtomic H ↔ Subformulae H = TARSKI.singleton H := by
  constructor
  · rintro (⟨x, y, hx, hy, rfl⟩ | ⟨x, y, hx, hy, rfl⟩)
    · exact th80 hx hy
    · exact th81 hx hy
  · intro heq
    rcases th10 hH with hA | hN | hC | hU
    · exact hA
    · have hprop := th73 hH hN
      have hmem : theArgumentOf H ∈ Subformulae H := mem_Subformulae.mpr ⟨(def30 hN).1, hprop.1⟩
      rw [heq, TARSKI.singleton_iff] at hmem
      exact False.elim (hprop.2 hmem)
    · have hprop := (th74 hH hC).1
      have hmem : theLeftArgumentOf H ∈ Subformulae H := mem_Subformulae.mpr ⟨(theLeftRight_conj hC).1, hprop.1⟩
      rw [heq, TARSKI.singleton_iff] at hmem
      exact False.elim (hprop.2 hmem)
    · have hprop := th75 hH hU
      have hmem : theScopeOf H ∈ Subformulae H := mem_Subformulae.mpr ⟨(boundScope_univ hU).2.1, hprop.1⟩
      rw [heq, TARSKI.singleton_iff] at hmem
      exact False.elim (hprop.2 hmem)

/-- `ZF_LANG:86` (unlabeled). -/
theorem th86 {H : TarskiSet.{u}} (hN : isNegative H) :
    Subformulae H = Subformulae (theArgumentOf H) ∪ TARSKI.singleton H := by
  have ⟨hA, hAeq⟩ := def30 hN
  have h := th82 hA; rwa [hAeq] at h

/-- `ZF_LANG:87` (unlabeled). -/
theorem th87 {H : TarskiSet.{u}} (hC : isConjunctive H) :
    Subformulae H = (Subformulae (theLeftArgumentOf H) ∪ Subformulae (theRightArgumentOf H)) ∪ TARSKI.singleton H := by
  have ⟨hL, hR, hLR⟩ := theLeftRight_conj hC
  have h := th83 hL hR; rwa [hLR] at h

/-- `ZF_LANG:88` (unlabeled). -/
theorem th88 {H : TarskiSet.{u}} (hU : isUniversal H) :
    Subformulae H = Subformulae (theScopeOf H) ∪ TARSKI.singleton H := by
  have ⟨hb, hs, hbs⟩ := boundScope_univ hU
  have h := th84 hb hs; rwa [hbs] at h

/-- `ZF_LANG:89` (unlabeled). -/
theorem th89 {H G F : TarskiSet.{u}} (hH : isZFFormula H)
    (hrel : isImmediateConstituentOf H G ∨ isProperSubformulaOf H G ∨ isSubformulaOf H G)
    (hGF : G ∈ Subformulae F) : H ∈ Subformulae F := by
  have ⟨hG, hGsub⟩ := mem_Subformulae.mp hGF
  have hHG : isSubformulaOf H G := by
    rcases hrel with hic | hprop | hsub
    · exact (th61 hH hG hic).1
    · exact hprop.1
    · exact hsub
  exact mem_Subformulae.mpr ⟨hH, th65 hHG hGsub⟩

/-- `ZF_LANG:sch 1` (`ZFInd`): structural induction on ZF-formulae. -/
theorem sch_ZFInd (P : TarskiSet.{u} → Prop)
    (hAtom : ∀ H, isZFFormula H → isAtomic H → P H)
    (hNeg : ∀ H, isZFFormula H → isNegative H → P (theArgumentOf H) → P H)
    (hConj : ∀ H, isZFFormula H → isConjunctive H → P (theLeftArgumentOf H) → P (theRightArgumentOf H) → P H)
    (hUniv : ∀ H, isZFFormula H → isUniversal H → P (theScopeOf H) → P H) :
    ∀ H, isZFFormula H → P H := by
  intro H hH
  refine WFF_ind P ?_ ?_ ?_ ?_ ?_ H hH.2
  · intro x y hx hy; exact hAtom _ (reg_eqForm_zf hx hy) (Or.inl ⟨x, y, hx, hy, rfl⟩)
  · intro x y hx hy; exact hAtom _ (reg_inForm_zf hx hy) (Or.inr ⟨x, y, hx, hy, rfl⟩)
  · intro p hp hPp
    have hpzf := th4.mpr hp
    have hN : isNegative (negForm p) := ⟨p, hpzf, rfl⟩
    refine hNeg (negForm p) (reg_negForm_zf hpzf) hN ?_
    rwa [theArgumentOf_eq hpzf rfl]
  · intro p q hp hq hPp hPq
    have hpzf := th4.mpr hp; have hqzf := th4.mpr hq
    have hC : isConjunctive (conjForm p q) := ⟨p, q, hpzf, hqzf, rfl⟩
    have hL : p = theLeftArgumentOf (conjForm p q) := (th38 hC hpzf).1.mpr ⟨q, hqzf, rfl⟩
    have hR : q = theRightArgumentOf (conjForm p q) := (th38 hC hqzf).2.mpr ⟨p, hpzf, rfl⟩
    exact hConj (conjForm p q) (reg_conjForm_zf hpzf hqzf) hC (hL ▸ hPp) (hR ▸ hPq)
  · intro x p hx hp hPp
    have hpzf := th4.mpr hp
    have hU : isUniversal (allForm x p) := ⟨x, p, hx, hpzf, rfl⟩
    have hS : p = theScopeOf (allForm x p) := (th42 hU hx hpzf).2.mpr ⟨x, hx, rfl⟩
    exact hUniv (allForm x p) (reg_allForm_zf hx hpzf) hU (hS ▸ hPp)

/-- `ZF_LANG:sch 2` (`ZFCompInd`): strong (subformula) induction on ZF-formulae. -/
theorem sch_ZFCompInd (P : TarskiSet.{u} → Prop)
    (hStep : ∀ H, isZFFormula H → (∀ F, isZFFormula F → isProperSubformulaOf F H → P F) → P H) :
    ∀ H, isZFFormula H → P H := by
  intro H hH
  -- Complete induction on len H (using ORDINAL1.sch_TransfiniteInd)
  have hall : ∀ n, ORDINAL1.isOrdinal n → ∀ F, isZFFormula F → FINSEQ_1.len F = n → P F := by
    intro n hn
    refine ORDINAL1.sch_TransfiniteInd (P := fun m => ∀ F, isZFFormula F → FINSEQ_1.len F = m → P F) ?_ n hn
    intro m _ hIH F hF hlen
    refine hStep F hF ?_
    intro G hG hprop
    have hlt := (nat_lt_iff_mem (FINSEQ_1.len_isNatural hG.1.1) (FINSEQ_1.len_isNatural hF.1.1)).mp (th62 hprop)
    rw [hlen] at hlt
    exact hIH (FINSEQ_1.len G) hlt G hG rfl
  exact hall (FINSEQ_1.len H) (nat_isOrd (FINSEQ_1.len_isNatural hH.1.1)) H hH rfl

end ZF_LANG
