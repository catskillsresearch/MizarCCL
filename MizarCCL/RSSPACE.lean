/-
Copyright (c) 2001-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See doc/COPYING.* and the notices in vendor/mml/rsspace.miz.
Authors: Noboru Endou, Yasumasa Suzuki, Yasunari Shidama (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.BINOP_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.RLSUB_1
public import MizarCCL.BHSP_1
public import MizarCCL.VALUED_1
public import MizarCCL.SEQ_1
public import MizarCCL.SEQ_2
public import MizarCCL.SERIES_1

@[expose] public section

universe u

namespace RSSPACE

open RLVECT_1

local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ " => XCMPLX_0.neg

/-! ## Local Helpers -/

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  NUMBERS.th19 _ ((ORDINAL1.def12 _).mp ORDINAL1.empty_isNatural)

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply TARSKI.th1; intro x
    simp only [FUNCT_3.one, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    constructor
    · intro h; exact Or.inr h
    · rintro (h | h)
      · exact False.elim ((XBOOLE_0.empty_iff x).mp h)
      · exact h
  rw [h1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  NUMBERS.th19 _ ((ORDINAL1.def12 _).mp one_isNatural)

private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) :=
  NUMBERS.th19 _ ((ORDINAL1.def12 _).mp (ORDINAL1.succ_isNatural one_isNatural))

private theorem real_isComplex {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  NUMBERS.th11 _ hx

private theorem real_isExtReal {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  NUMBERS.th31 _ hx

private theorem zero_le_one : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_3.one :=
  NAT_1.th2 one_isNatural

private theorem zero_ne_one : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := by
  intro h
  have hmem : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) :=
    (TARSKI.def1 (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})).mpr rfl
  rw [← h] at hmem
  exact (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp hmem

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨zero_le_one, zero_ne_one⟩

private theorem add_zero_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    a +ᶜ (∅ : TarskiSet.{u}) = a := by
  rw [XCMPLX_0.add_real ha zero_isReal, ARYTM_0.th11 ha zero_isReal rfl]

private theorem one_mul_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_real one_isReal ha, ARYTM_0.mul_comm one_isReal ha, ARYTM_0.th19 ha one_isReal rfl]

private theorem zero_mul_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    (∅ : TarskiSet.{u}) *ᶜ a = ∅ := by
  rw [XCMPLX_0.mul_real zero_isReal ha, ARYTM_0.mul_comm zero_isReal ha, ARYTM_0.th12 ha zero_isReal rfl]

private theorem mem_of_isElem {S : STRUCT_0.OneSorted.{u}} (hne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x S) : x ∈ S.carrier :=
  hx.elim (fun h => absurd (TARSKI.th1 fun z =>
    ⟨fun hz => absurd ⟨z, hz⟩ h.1, fun hz => absurd hz (XBOOLE_0.empty_iff z).mp⟩) hne) (fun h => h.2)

private theorem nat_mem_isNatural {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) :
    ORDINAL1.isNatural n :=
  (ORDINAL1.def12 n).mpr hn

private theorem realSeq_isManySortedSet {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    PBOOLE.isManySortedSet NUMBERS.NAT s :=
  ⟨SEQ_1.isRealSequence_isFunction hs, SEQ_1.isRealSequence_dom hs⟩

private theorem sq_nonneg {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    (∅ : TarskiSet.{u}) ≤ᵉ (a *ᶜ a) := by
  rcases XXREAL_0.le_connected (real_isExtReal zero_isReal) (real_isExtReal ha) with h | h
  · have hm := XREAL_1.th64 zero_isReal ha ha h h
    rwa [zero_mul_real ha] at hm
  · have hneg : (∅ : TarskiSet.{u}) ≤ᵉ (-ᶜ a) := by
      by_cases ha0 : a = ∅
      · subst ha0; rw [XCMPLX_0.neg_real zero_isReal, ARYTM_0.opp_zero]
        exact XXREAL_0.le_refl (real_isExtReal zero_isReal)
      · exact ((XREAL_1.th58 ha).mp ⟨h, ha0⟩).1
    have hna : XREAL_0.isReal (-ᶜ a) := XREAL_0.neg_isReal ha
    have hm := XREAL_1.th64 zero_isReal hna hna hneg hneg
    rw [zero_mul_real hna] at hm
    have heq : (-ᶜ a) *ᶜ (-ᶜ a) = a *ᶜ a := by
      rw [XCMPLX_1.th174 (real_isComplex ha) (real_isComplex hna),
          XCMPLX_0.mul_comm (real_isComplex ha) (real_isComplex hna),
          XCMPLX_1.th174 (real_isComplex ha) (real_isComplex ha),
          XCMPLX_0.neg_involutive (real_isComplex (XREAL_0.mul_isReal ha ha))]
    rwa [heq] at hm

private theorem expand_sq_add {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a +ᶜ b) *ᶜ (a +ᶜ b) = (a *ᶜ a +ᶜ XCMPLX_1.two *ᶜ (a *ᶜ b)) +ᶜ b *ᶜ b := by
  have hca := real_isComplex ha
  have hcb := real_isComplex hb
  have hcab := XCMPLX_0.add_isComplex hca hcb
  have haa := XCMPLX_0.mul_isComplex hca hca
  have hab := XCMPLX_0.mul_isComplex hca hcb
  have hbb := XCMPLX_0.mul_isComplex hcb hcb
  have h2c := real_isComplex two_isReal
  calc (a +ᶜ b) *ᶜ (a +ᶜ b)
      = (a +ᶜ b) *ᶜ a +ᶜ (a +ᶜ b) *ᶜ b := XCMPLX_1.th8 hcab hca hcb
    _ = a *ᶜ (a +ᶜ b) +ᶜ b *ᶜ (a +ᶜ b) := by
          rw [XCMPLX_0.mul_comm hcab hca, XCMPLX_0.mul_comm hcab hcb]
    _ = (a *ᶜ a +ᶜ a *ᶜ b) +ᶜ (b *ᶜ a +ᶜ b *ᶜ b) := by
          rw [XCMPLX_1.th8 hca hca hcb, XCMPLX_1.th8 hcb hca hcb]
    _ = (a *ᶜ a +ᶜ b *ᶜ a) +ᶜ (a *ᶜ b +ᶜ b *ᶜ b) := by
          rw [XCMPLX_0.mul_comm hca hcb]
    _ = (a *ᶜ a +ᶜ a *ᶜ b) +ᶜ (a *ᶜ b +ᶜ b *ᶜ b) := by rw [XCMPLX_0.mul_comm hcb hca]
    _ = a *ᶜ a +ᶜ (a *ᶜ b +ᶜ (a *ᶜ b +ᶜ b *ᶜ b)) :=
          (XCMPLX_1.th1 haa hab (XCMPLX_0.add_isComplex hab hbb)).symm
    _ = a *ᶜ a +ᶜ ((a *ᶜ b +ᶜ a *ᶜ b) +ᶜ b *ᶜ b) := by
          rw [XCMPLX_1.th1 hab hab hbb]
    _ = a *ᶜ a +ᶜ (XCMPLX_1.two *ᶜ (a *ᶜ b) +ᶜ b *ᶜ b) := by
          rw [← XCMPLX_1.th11 hab]
    _ = (a *ᶜ a +ᶜ XCMPLX_1.two *ᶜ (a *ᶜ b)) +ᶜ b *ᶜ b :=
          XCMPLX_1.th1 haa (XCMPLX_0.mul_isComplex h2c hab) hbb

private theorem two_mul_le_sq_add_sq {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a +ᶜ b) *ᶜ (a +ᶜ b) ≤ᵉ (XCMPLX_1.two *ᶜ (a *ᶜ a) +ᶜ XCMPLX_1.two *ᶜ (b *ᶜ b)) := by
  have hsq : (∅ : TarskiSet.{u}) ≤ᵉ ((a -ᶜ b) *ᶜ (a -ᶜ b)) := sq_nonneg (XREAL_0.sub_isReal ha hb)
  have hca := real_isComplex ha
  have hcb := real_isComplex hb
  have hnb : XREAL_0.isReal (-ᶜ b) := XREAL_0.neg_isReal hb
  have hcnb := real_isComplex hnb
  have haa := XCMPLX_0.mul_isComplex hca hca
  have hbb := XCMPLX_0.mul_isComplex hcb hcb
  have hab := XCMPLX_0.mul_isComplex hca hcb
  have h2c := real_isComplex two_isReal
  have h2ab := XCMPLX_0.mul_isComplex h2c hab
  have hn2ab := XCMPLX_0.neg_isComplex h2ab
  have h1 := expand_sq_add ha hb
  have h2 : (a -ᶜ b) *ᶜ (a -ᶜ b) = (a *ᶜ a +ᶜ (-ᶜ (XCMPLX_1.two *ᶜ (a *ᶜ b)))) +ᶜ b *ᶜ b := by
    change (a +ᶜ (-ᶜ b)) *ᶜ (a +ᶜ (-ᶜ b)) = _
    rw [expand_sq_add ha hnb]
    have hnb2 : (-ᶜ b) *ᶜ (-ᶜ b) = b *ᶜ b := by
      rw [XCMPLX_1.th174 hcb hcnb, XCMPLX_0.mul_comm hcb hcnb,
          XCMPLX_1.th174 hcb hcb, XCMPLX_0.neg_involutive hbb]
    have hanb : XCMPLX_1.two *ᶜ (a *ᶜ (-ᶜ b)) = -ᶜ (XCMPLX_1.two *ᶜ (a *ᶜ b)) := by
      rw [XCMPLX_0.mul_comm hca hcnb, XCMPLX_1.th174 hcb hca, XCMPLX_0.mul_comm hcb hca,
          XCMPLX_0.mul_comm h2c (XCMPLX_0.neg_isComplex hab),
          XCMPLX_1.th174 hab h2c, XCMPLX_0.mul_comm hab h2c]
    rw [hnb2, hanb]
  have hid : (a +ᶜ b) *ᶜ (a +ᶜ b) +ᶜ (a -ᶜ b) *ᶜ (a -ᶜ b) =
      XCMPLX_1.two *ᶜ (a *ᶜ a) +ᶜ XCMPLX_1.two *ᶜ (b *ᶜ b) := by
    rw [h1, h2]
    calc ((a *ᶜ a +ᶜ XCMPLX_1.two *ᶜ (a *ᶜ b)) +ᶜ b *ᶜ b) +ᶜ
          ((a *ᶜ a +ᶜ (-ᶜ (XCMPLX_1.two *ᶜ (a *ᶜ b)))) +ᶜ b *ᶜ b)
        = (a *ᶜ a +ᶜ XCMPLX_1.two *ᶜ (a *ᶜ b)) +ᶜ
            (b *ᶜ b +ᶜ ((a *ᶜ a +ᶜ (-ᶜ (XCMPLX_1.two *ᶜ (a *ᶜ b)))) +ᶜ b *ᶜ b)) :=
          (XCMPLX_1.th1 (XCMPLX_0.add_isComplex haa h2ab) hbb
            (XCMPLX_0.add_isComplex (XCMPLX_0.add_isComplex haa hn2ab) hbb)).symm
      _ = (a *ᶜ a +ᶜ XCMPLX_1.two *ᶜ (a *ᶜ b)) +ᶜ
            (((a *ᶜ a +ᶜ (-ᶜ (XCMPLX_1.two *ᶜ (a *ᶜ b)))) +ᶜ b *ᶜ b) +ᶜ b *ᶜ b) := by
          rw [XCMPLX_0.add_comm hbb (XCMPLX_0.add_isComplex (XCMPLX_0.add_isComplex haa hn2ab) hbb)]
      _ = (a *ᶜ a +ᶜ XCMPLX_1.two *ᶜ (a *ᶜ b)) +ᶜ
            ((a *ᶜ a +ᶜ (-ᶜ (XCMPLX_1.two *ᶜ (a *ᶜ b)))) +ᶜ (b *ᶜ b +ᶜ b *ᶜ b)) := by
          rw [← XCMPLX_1.th1 (XCMPLX_0.add_isComplex haa hn2ab) hbb hbb]
      _ = ((a *ᶜ a +ᶜ XCMPLX_1.two *ᶜ (a *ᶜ b)) +ᶜ (a *ᶜ a +ᶜ (-ᶜ (XCMPLX_1.two *ᶜ (a *ᶜ b))))) +ᶜ
            (b *ᶜ b +ᶜ b *ᶜ b) :=
          XCMPLX_1.th1 (XCMPLX_0.add_isComplex haa h2ab) (XCMPLX_0.add_isComplex haa hn2ab)
            (XCMPLX_0.add_isComplex hbb hbb)
      _ = (a *ᶜ a +ᶜ (XCMPLX_1.two *ᶜ (a *ᶜ b) +ᶜ ((-ᶜ (XCMPLX_1.two *ᶜ (a *ᶜ b))) +ᶜ a *ᶜ a))) +ᶜ
            (b *ᶜ b +ᶜ b *ᶜ b) := by
          rw [← XCMPLX_1.th1 haa h2ab (XCMPLX_0.add_isComplex haa hn2ab), XCMPLX_0.add_comm haa hn2ab]
      _ = (a *ᶜ a +ᶜ ((XCMPLX_1.two *ᶜ (a *ᶜ b) +ᶜ (-ᶜ (XCMPLX_1.two *ᶜ (a *ᶜ b)))) +ᶜ a *ᶜ a)) +ᶜ
            (b *ᶜ b +ᶜ b *ᶜ b) := by
          rw [XCMPLX_1.th1 h2ab hn2ab haa]
      _ = (a *ᶜ a +ᶜ a *ᶜ a) +ᶜ (b *ᶜ b +ᶜ b *ᶜ b) := by
          rw [XCMPLX_0.def6 h2ab, XCMPLX_0.add_comm (real_isComplex zero_isReal) haa,
              add_zero_real (XREAL_0.mul_isReal ha ha)]
      _ = XCMPLX_1.two *ᶜ (a *ᶜ a) +ᶜ XCMPLX_1.two *ᶜ (b *ᶜ b) := by
          rw [← XCMPLX_1.th11 haa, ← XCMPLX_1.th11 hbb]
  have hab2 := XREAL_0.mul_isReal (XREAL_0.add_isReal ha hb) (XREAL_0.add_isReal ha hb)
  have hle := XREAL_1.th7 hab2 hab2 zero_isReal (XREAL_0.mul_isReal (XREAL_0.sub_isReal ha hb) (XREAL_0.sub_isReal ha hb))
    (XXREAL_0.le_refl (real_isExtReal hab2)) hsq
  rw [add_zero_real hab2, hid] at hle
  exact hle

/-! ## Section 1: The Real Linear Space of Real Sequences (Def 1–7, Th 1–10) -/

/-- `RSSPACE:def 1` (`Def1`): `the_set_of_RealSequences`. -/
noncomputable def the_set_of_RealSequences : TarskiSet.{u} :=
  FUNCT_2.Funcs NUMBERS.NAT NUMBERS.REAL

/-- `RSSPACE:def 1` (`Def1`): `x ∈ the_set_of_RealSequences ↔ x is Real_Sequence`. -/
theorem def1 (x : TarskiSet.{u}) :
    x ∈ (the_set_of_RealSequences : TarskiSet.{u}) ↔ SEQ_1.isRealSequence x := by
  unfold the_set_of_RealSequences
  rw [FUNCT_2.def2]
  constructor
  · rintro ⟨f, hfun, rfl, hdom, hrng⟩
    exact FUNCT_2.functionOf_of hfun hdom hrng
  · intro hfn
    exact ⟨x, SEQ_1.isRealSequence_isFunction hfn, rfl, SEQ_1.isRealSequence_dom hfn,
      SEQ_1.isRealSequence_rng hfn⟩

/-- `RSSPACE:def 2` (`Def2`): `seq_id(a) = a`. -/
def seq_id (a : TarskiSet.{u}) : TarskiSet.{u} := a

/-- `RSSPACE:def 3` (`Def3`): `R_id(a) = a`. -/
def R_id (a : TarskiSet.{u}) : TarskiSet.{u} := a

/-- `RSSPACE:def 4` (`Def4`): pointwise addition `l_add` on `the_set_of_RealSequences`. -/
noncomputable def l_add : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda
    (ZFMISC_1.product the_set_of_RealSequences the_set_of_RealSequences)
    (fun p => VALUED_1.fadd (XTUPLE_0.fst p) (XTUPLE_0.snd p)))

theorem l_add_isFunction : FUNCT_1.isFunction (l_add : TarskiSet.{u}) :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product the_set_of_RealSequences the_set_of_RealSequences)
    (fun p => VALUED_1.fadd (XTUPLE_0.fst p) (XTUPLE_0.snd p)))).1

theorem l_add_dom :
    RELAT_1.dom (l_add : TarskiSet.{u}) =
      ZFMISC_1.product the_set_of_RealSequences the_set_of_RealSequences :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product the_set_of_RealSequences the_set_of_RealSequences)
    (fun p => VALUED_1.fadd (XTUPLE_0.fst p) (XTUPLE_0.snd p)))).2.1

/-- `RSSPACE:def 4` (`Def4`): `l_add.(a, b) = seq_id a + seq_id b`. -/
theorem def4 {a b : TarskiSet.{u}}
    (ha : a ∈ (the_set_of_RealSequences : TarskiSet.{u}))
    (hb : b ∈ (the_set_of_RealSequences : TarskiSet.{u})) :
    BINOP_1.apply2 l_add a b = VALUED_1.fadd (seq_id a) (seq_id b) := by
  have hspec := (Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product the_set_of_RealSequences the_set_of_RealSequences)
    (fun p => VALUED_1.fadd (XTUPLE_0.fst p) (XTUPLE_0.snd p)))).2.2
  have hp : TARSKI.pair a b ∈ ZFMISC_1.product the_set_of_RealSequences the_set_of_RealSequences :=
    ZFMISC_1.th87.mpr ⟨ha, hb⟩
  have hval := hspec (TARSKI.pair a b) hp
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hval
  exact hval

theorem l_add_isBinOp :
    FUNCT_2.isFunctionOf (l_add : TarskiSet.{u})
      (ZFMISC_1.product the_set_of_RealSequences the_set_of_RealSequences)
      the_set_of_RealSequences := by
  refine FUNCT_2.functionOf_of l_add_isFunction l_add_dom (fun y hy => ?_)
  obtain ⟨p, hp, hpy⟩ := (FUNCT_1.def3 l_add_isFunction.2).mp hy
  have hp' : p ∈ ZFMISC_1.product the_set_of_RealSequences the_set_of_RealSequences := l_add_dom ▸ hp
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp'
  rw [hpy]
  have heq : FUNCT_1.apply l_add (TARSKI.pair a b) = VALUED_1.fadd a b := def4 ha hb
  rw [heq]
  exact (def1 _).mpr (SEQ_1.fadd_isRealSequence ((def1 a).mp ha) ((def1 b).mp hb))

/-- `RSSPACE:def 5` (`Def5`): scalar multiplication `l_mult` on `the_set_of_RealSequences`. -/
noncomputable def l_mult : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda
    (ZFMISC_1.product NUMBERS.REAL the_set_of_RealSequences)
    (fun p => VALUED_1.smul (XTUPLE_0.fst p) (XTUPLE_0.snd p)))

theorem l_mult_isFunction : FUNCT_1.isFunction (l_mult : TarskiSet.{u}) :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product NUMBERS.REAL the_set_of_RealSequences)
    (fun p => VALUED_1.smul (XTUPLE_0.fst p) (XTUPLE_0.snd p)))).1

theorem l_mult_dom :
    RELAT_1.dom (l_mult : TarskiSet.{u}) = ZFMISC_1.product NUMBERS.REAL the_set_of_RealSequences :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product NUMBERS.REAL the_set_of_RealSequences)
    (fun p => VALUED_1.smul (XTUPLE_0.fst p) (XTUPLE_0.snd p)))).2.1

/-- `RSSPACE:def 5` (`Def5`): `l_mult.(r, x) = R_id r (#) seq_id x`. -/
theorem def5 {r x : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (hx : x ∈ (the_set_of_RealSequences : TarskiSet.{u})) :
    BINOP_1.apply2 l_mult r x = VALUED_1.smul (R_id r) (seq_id x) := by
  have hspec := (Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product NUMBERS.REAL the_set_of_RealSequences)
    (fun p => VALUED_1.smul (XTUPLE_0.fst p) (XTUPLE_0.snd p)))).2.2
  have hp : TARSKI.pair r x ∈ ZFMISC_1.product NUMBERS.REAL the_set_of_RealSequences :=
    ZFMISC_1.th87.mpr ⟨hr, hx⟩
  have hval := hspec (TARSKI.pair r x) hp
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hval
  exact hval

theorem l_mult_isFunctionOf :
    FUNCT_2.isFunctionOf (l_mult : TarskiSet.{u})
      (ZFMISC_1.product NUMBERS.REAL the_set_of_RealSequences)
      the_set_of_RealSequences := by
  refine FUNCT_2.functionOf_of l_mult_isFunction l_mult_dom (fun y hy => ?_)
  obtain ⟨p, hp, hpy⟩ := (FUNCT_1.def3 l_mult_isFunction.2).mp hy
  have hp' : p ∈ ZFMISC_1.product NUMBERS.REAL the_set_of_RealSequences := l_mult_dom ▸ hp
  obtain ⟨r, x, hr, hx, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp'
  rw [hpy]
  have heq : FUNCT_1.apply l_mult (TARSKI.pair r x) = VALUED_1.smul r x := def5 hr hx
  rw [heq]
  exact (def1 _).mpr (SEQ_1.smul_isRealSequence hr ((def1 x).mp hx))

/-- `RSSPACE:def 6` (`Def6`): zero sequence `Zeroseq`. -/
noncomputable def Zeroseq : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda NUMBERS.NAT (fun _ => (∅ : TarskiSet.{u})))

theorem Zeroseq_isRealSequence : SEQ_1.isRealSequence (Zeroseq : TarskiSet.{u}) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda NUMBERS.NAT (fun _ => (∅ : TarskiSet.{u})))
  refine FUNCT_2.functionOf_of hspec.1 hspec.2.1 (fun y hy => ?_)
  obtain ⟨n, hn, hny⟩ := (FUNCT_1.def3 hspec.1.2).mp hy
  rw [hny, hspec.2.2 n (hspec.2.1 ▸ hn)]; exact zero_isReal

theorem Zeroseq_mem : (Zeroseq : TarskiSet.{u}) ∈ (the_set_of_RealSequences : TarskiSet.{u}) :=
  (def1 _).mpr Zeroseq_isRealSequence

/-- `RSSPACE:def 6` (`Def6`): `(seq_id Zeroseq).n = 0` for all `n ∈ NAT`. -/
theorem def6 {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (seq_id Zeroseq) n = (∅ : TarskiSet.{u}) :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda NUMBERS.NAT (fun _ => (∅ : TarskiSet.{u})))).2.2 n hn

theorem the_set_of_RealSequences_nonEmpty :
    (the_set_of_RealSequences : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff _).mp (h ▸ Zeroseq_mem)

/-- `RSSPACE:def 7`: `Linear_Space_of_RealSequences`. -/
noncomputable def Linear_Space_of_RealSequences : RLSStruct.{u} where
  carrier := the_set_of_RealSequences
  ZeroF := Zeroseq
  zeroF_elem := Or.inr ⟨fun h0 => h0 ⟨Zeroseq, Zeroseq_mem⟩, Zeroseq_mem⟩
  addF := l_add
  addF_binOp := l_add_isBinOp
  Mult := l_mult
  Mult_isFunctionOf := l_mult_isFunctionOf

/-- `RSSPACE:1` (`Th1`): `seq_id x = x`. -/
theorem th1 (x : TarskiSet.{u}) : seq_id x = x := rfl

/-- `RSSPACE:2` (`Th2`): addition in `Linear_Space_of_RealSequences` is pointwise sequence addition. -/
theorem th2 {v w : TarskiSet.{u}}
    (hv : v ∈ Linear_Space_of_RealSequences.carrier)
    (hw : w ∈ Linear_Space_of_RealSequences.carrier) :
    ALGSTR_0.add Linear_Space_of_RealSequences.toAddMagma v w = VALUED_1.fadd (seq_id v) (seq_id w) :=
  def4 hv hw

/-- `RSSPACE:3` (`Th3`): scalar multiplication in `Linear_Space_of_RealSequences` is pointwise scaling. -/
theorem th3 {r v : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (hv : v ∈ Linear_Space_of_RealSequences.carrier) :
    smul Linear_Space_of_RealSequences r v = VALUED_1.smul r (seq_id v) :=
  def5 hr hv

/-- Cluster registration: `Linear_Space_of_RealSequences` is Abelian. -/
theorem Linear_Space_of_RealSequences_Abelian :
    RLVECT_1.isAbelian Linear_Space_of_RealSequences.toAddMagma := by
  intro v w hv hw
  have hv' := mem_of_isElem the_set_of_RealSequences_nonEmpty hv
  have hw' := mem_of_isElem the_set_of_RealSequences_nonEmpty hw
  rw [th2 hv' hw', th2 hw' hv']
  have hvs := (def1 v).mp hv'
  have hws := (def1 w).mp hw'
  apply (SEQ_1.seq_eq_iff (SEQ_1.fadd_isRealSequence hvs hws) (SEQ_1.fadd_isRealSequence hws hvs)).mpr
  intro n hn
  have hdom1 : RELAT_1.dom (VALUED_1.fadd v w) = NUMBERS.NAT :=
    SEQ_1.isRealSequence_dom (SEQ_1.fadd_isRealSequence hvs hws)
  have hdom2 : RELAT_1.dom (VALUED_1.fadd w v) = NUMBERS.NAT :=
    SEQ_1.isRealSequence_dom (SEQ_1.fadd_isRealSequence hws hvs)
  rw [VALUED_1.def1_apply (hdom1 ▸ hn), VALUED_1.def1_apply (hdom2 ▸ hn)]
  exact XCMPLX_0.add_comm (SEQ_1.isRealSequence_apply_isComplex hvs) (SEQ_1.isRealSequence_apply_isComplex hws)

/-- `RSSPACE:4` (`Th4`): associativity of addition in `Linear_Space_of_RealSequences`. -/
theorem th4 {u v w : TarskiSet.{u}}
    (hu : u ∈ Linear_Space_of_RealSequences.carrier)
    (hv : v ∈ Linear_Space_of_RealSequences.carrier)
    (hw : w ∈ Linear_Space_of_RealSequences.carrier) :
    ALGSTR_0.add Linear_Space_of_RealSequences.toAddMagma
        (ALGSTR_0.add Linear_Space_of_RealSequences.toAddMagma u v) w =
      ALGSTR_0.add Linear_Space_of_RealSequences.toAddMagma u
        (ALGSTR_0.add Linear_Space_of_RealSequences.toAddMagma v w) := by
  have hus := (def1 u).mp hu
  have hvs := (def1 v).mp hv
  have hws := (def1 w).mp hw
  have huv := SEQ_1.fadd_isRealSequence hus hvs
  have hvw := SEQ_1.fadd_isRealSequence hvs hws
  rw [th2 hu hv, th2 hv hw]; simp only [seq_id]
  rw [th2 ((def1 _).mpr huv) hw, th2 hu ((def1 _).mpr hvw)]; simp only [seq_id]
  apply (SEQ_1.seq_eq_iff (SEQ_1.fadd_isRealSequence huv hws) (SEQ_1.fadd_isRealSequence hus hvw)).mpr
  intro n hn
  change FUNCT_1.apply (VALUED_1.fadd (VALUED_1.fadd u v) w) n =
    FUNCT_1.apply (VALUED_1.fadd u (VALUED_1.fadd v w)) n
  rw [VALUED_1.def1_apply (SEQ_1.isRealSequence_dom (SEQ_1.fadd_isRealSequence huv hws) ▸ hn),
      VALUED_1.def1_apply (SEQ_1.isRealSequence_dom huv ▸ hn),
      VALUED_1.def1_apply (SEQ_1.isRealSequence_dom (SEQ_1.fadd_isRealSequence hus hvw) ▸ hn),
      VALUED_1.def1_apply (SEQ_1.isRealSequence_dom hvw ▸ hn)]
  exact (XCMPLX_1.th1 (SEQ_1.isRealSequence_apply_isComplex hus)
    (SEQ_1.isRealSequence_apply_isComplex hvs) (SEQ_1.isRealSequence_apply_isComplex hws)).symm

/-- `RSSPACE:5` (`Th5`): right zero in `Linear_Space_of_RealSequences`. -/
theorem th5 {v : TarskiSet.{u}} (hv : v ∈ Linear_Space_of_RealSequences.carrier) :
    ALGSTR_0.add Linear_Space_of_RealSequences.toAddMagma v Linear_Space_of_RealSequences.ZeroF = v := by
  have hvs := (def1 v).mp hv
  change ALGSTR_0.add Linear_Space_of_RealSequences.toAddMagma v Zeroseq = v
  rw [th2 hv Zeroseq_mem]
  apply (SEQ_1.seq_eq_iff (SEQ_1.fadd_isRealSequence hvs Zeroseq_isRealSequence) hvs).mpr
  intro n hn
  change FUNCT_1.apply (VALUED_1.fadd v Zeroseq) n = FUNCT_1.apply v n
  rw [VALUED_1.def1_apply (SEQ_1.isRealSequence_dom (SEQ_1.fadd_isRealSequence hvs Zeroseq_isRealSequence) ▸ hn)]
  have h0n : FUNCT_1.apply Zeroseq n = ∅ := def6 hn
  rw [h0n]
  exact add_zero_real (SEQ_1.isRealSequence_apply_isReal hvs)

/-- `RSSPACE:6` (`Th6`): right additive inverse in `Linear_Space_of_RealSequences`. -/
theorem th6 {v : TarskiSet.{u}} (hv : v ∈ Linear_Space_of_RealSequences.carrier) :
    ∃ w, w ∈ Linear_Space_of_RealSequences.carrier ∧
      ALGSTR_0.add Linear_Space_of_RealSequences.toAddMagma v w = Linear_Space_of_RealSequences.ZeroF := by
  have hvs := (def1 v).mp hv
  have hnv := SEQ_1.smul_isRealSequence (XREAL_0.neg_isReal one_isReal) hvs
  refine ⟨VALUED_1.smul (-ᶜ FUNCT_3.one) v, (def1 _).mpr hnv, ?_⟩
  rw [th2 hv ((def1 _).mpr hnv)]
  apply (SEQ_1.seq_eq_iff (SEQ_1.fadd_isRealSequence hvs hnv) Zeroseq_isRealSequence).mpr
  intro n hn
  change FUNCT_1.apply (VALUED_1.fadd v (VALUED_1.smul (-ᶜ FUNCT_3.one) v)) n = FUNCT_1.apply (seq_id Zeroseq) n
  rw [VALUED_1.def1_apply (SEQ_1.isRealSequence_dom (SEQ_1.fadd_isRealSequence hvs hnv) ▸ hn),
      VALUED_1.def5_apply (SEQ_1.isRealSequence_dom hnv ▸ hn), def6 hn,
      XCMPLX_1.th174 (real_isComplex one_isReal) (SEQ_1.isRealSequence_apply_isComplex hvs),
      one_mul_real (SEQ_1.isRealSequence_apply_isReal hvs)]
  exact XCMPLX_0.def6 (SEQ_1.isRealSequence_apply_isComplex hvs)

/-- `RSSPACE:7` (`Th7`): vector distributivity in `Linear_Space_of_RealSequences`. -/
theorem th7 {a v w : TarskiSet.{u}}
    (ha : XREAL_0.isReal a)
    (hv : v ∈ Linear_Space_of_RealSequences.carrier)
    (hw : w ∈ Linear_Space_of_RealSequences.carrier) :
    smul Linear_Space_of_RealSequences a (ALGSTR_0.add Linear_Space_of_RealSequences.toAddMagma v w) =
      ALGSTR_0.add Linear_Space_of_RealSequences.toAddMagma
        (smul Linear_Space_of_RealSequences a v) (smul Linear_Space_of_RealSequences a w) := by
  have hvs := (def1 v).mp hv
  have hws := (def1 w).mp hw
  have hvw := SEQ_1.fadd_isRealSequence hvs hws
  have hav := SEQ_1.smul_isRealSequence ha hvs
  have haw := SEQ_1.smul_isRealSequence ha hws
  rw [th2 hv hw, th3 ha hv, th3 ha hw]; simp only [seq_id]
  rw [th3 ha ((def1 _).mpr hvw), th2 ((def1 _).mpr hav) ((def1 _).mpr haw)]; simp only [seq_id]
  apply (SEQ_1.seq_eq_iff (SEQ_1.smul_isRealSequence ha hvw) (SEQ_1.fadd_isRealSequence hav haw)).mpr
  intro n hn
  change FUNCT_1.apply (VALUED_1.smul a (VALUED_1.fadd v w)) n =
    FUNCT_1.apply (VALUED_1.fadd (VALUED_1.smul a v) (VALUED_1.smul a w)) n
  rw [VALUED_1.def5_apply (SEQ_1.isRealSequence_dom (SEQ_1.smul_isRealSequence ha hvw) ▸ hn),
      VALUED_1.def1_apply (SEQ_1.isRealSequence_dom hvw ▸ hn),
      VALUED_1.def1_apply (SEQ_1.isRealSequence_dom (SEQ_1.fadd_isRealSequence hav haw) ▸ hn),
      VALUED_1.def5_apply (SEQ_1.isRealSequence_dom hav ▸ hn),
      VALUED_1.def5_apply (SEQ_1.isRealSequence_dom haw ▸ hn)]
  have hca := real_isComplex ha
  have hcv := SEQ_1.isRealSequence_apply_isComplex hvs (n := n)
  have hcw := SEQ_1.isRealSequence_apply_isComplex hws (n := n)
  exact XCMPLX_1.th8 hca hcv hcw

/-- `RSSPACE:8` (`Th8`): scalar distributivity in `Linear_Space_of_RealSequences`. -/
theorem th8 {a b v : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hv : v ∈ Linear_Space_of_RealSequences.carrier) :
    smul Linear_Space_of_RealSequences (a +ᶜ b) v =
      ALGSTR_0.add Linear_Space_of_RealSequences.toAddMagma
        (smul Linear_Space_of_RealSequences a v) (smul Linear_Space_of_RealSequences b v) := by
  have hvs := (def1 v).mp hv
  have hav := SEQ_1.smul_isRealSequence ha hvs
  have hbv := SEQ_1.smul_isRealSequence hb hvs
  rw [th3 (XREAL_0.add_isReal ha hb) hv, th3 ha hv, th3 hb hv]; simp only [seq_id]
  rw [th2 ((def1 _).mpr hav) ((def1 _).mpr hbv)]; simp only [seq_id]
  apply (SEQ_1.seq_eq_iff (SEQ_1.smul_isRealSequence (XREAL_0.add_isReal ha hb) hvs)
    (SEQ_1.fadd_isRealSequence hav hbv)).mpr
  intro n hn
  change FUNCT_1.apply (VALUED_1.smul (a +ᶜ b) v) n =
    FUNCT_1.apply (VALUED_1.fadd (VALUED_1.smul a v) (VALUED_1.smul b v)) n
  rw [VALUED_1.def5_apply (SEQ_1.isRealSequence_dom (SEQ_1.smul_isRealSequence (XREAL_0.add_isReal ha hb) hvs) ▸ hn),
      VALUED_1.def1_apply (SEQ_1.isRealSequence_dom (SEQ_1.fadd_isRealSequence hav hbv) ▸ hn),
      VALUED_1.def5_apply (SEQ_1.isRealSequence_dom hav ▸ hn),
      VALUED_1.def5_apply (SEQ_1.isRealSequence_dom hbv ▸ hn)]
  have hca := real_isComplex ha
  have hcb := real_isComplex hb
  have hcv := SEQ_1.isRealSequence_apply_isComplex hvs (n := n)
  rw [XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex hca hcb) hcv,
      XCMPLX_1.th8 hcv hca hcb,
      XCMPLX_0.mul_comm hcv hca, XCMPLX_0.mul_comm hcv hcb]

/-- `RSSPACE:9` (`Th9`): scalar associativity in `Linear_Space_of_RealSequences`. -/
theorem th9 {a b v : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hv : v ∈ Linear_Space_of_RealSequences.carrier) :
    smul Linear_Space_of_RealSequences (a *ᶜ b) v =
      smul Linear_Space_of_RealSequences a (smul Linear_Space_of_RealSequences b v) := by
  have hvs := (def1 v).mp hv
  have hbv := SEQ_1.smul_isRealSequence hb hvs
  rw [th3 (XREAL_0.mul_isReal ha hb) hv, th3 hb hv]; simp only [seq_id]
  rw [th3 ha ((def1 _).mpr hbv)]; simp only [seq_id]
  apply (SEQ_1.seq_eq_iff (SEQ_1.smul_isRealSequence (XREAL_0.mul_isReal ha hb) hvs)
    (SEQ_1.smul_isRealSequence ha hbv)).mpr
  intro n hn
  change FUNCT_1.apply (VALUED_1.smul (a *ᶜ b) v) n =
    FUNCT_1.apply (VALUED_1.smul a (VALUED_1.smul b v)) n
  rw [VALUED_1.def5_apply (SEQ_1.isRealSequence_dom (SEQ_1.smul_isRealSequence (XREAL_0.mul_isReal ha hb) hvs) ▸ hn),
      VALUED_1.def5_apply (SEQ_1.isRealSequence_dom (SEQ_1.smul_isRealSequence ha hbv) ▸ hn),
      VALUED_1.def5_apply (SEQ_1.isRealSequence_dom hbv ▸ hn)]
  exact (XCMPLX_1.th4 (real_isComplex ha) (real_isComplex hb) (SEQ_1.isRealSequence_apply_isComplex hvs)).symm

/-- `RSSPACE:10` (`Th10`): scalar unitality in `Linear_Space_of_RealSequences`. -/
theorem th10 {v : TarskiSet.{u}} (hv : v ∈ Linear_Space_of_RealSequences.carrier) :
    smul Linear_Space_of_RealSequences FUNCT_3.one v = v := by
  have hvs := (def1 v).mp hv
  rw [th3 one_isReal hv]
  apply (SEQ_1.seq_eq_iff (SEQ_1.smul_isRealSequence one_isReal hvs) hvs).mpr
  intro n hn
  change FUNCT_1.apply (VALUED_1.smul FUNCT_3.one v) n = FUNCT_1.apply v n
  rw [VALUED_1.def5_apply (SEQ_1.isRealSequence_dom (SEQ_1.smul_isRealSequence one_isReal hvs) ▸ hn)]
  exact one_mul_real (SEQ_1.isRealSequence_apply_isReal hvs)

/-- Cluster registration: `Linear_Space_of_RealSequences` is a `RealLinearSpace`. -/
theorem Linear_Space_of_RealSequences_isRealLinearSpace :
    isRealLinearSpace (Linear_Space_of_RealSequences : RLSStruct.{u}) := by
  refine ⟨the_set_of_RealSequences_nonEmpty, Linear_Space_of_RealSequences_Abelian,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v w hu hv hw
    exact th4 (mem_of_isElem the_set_of_RealSequences_nonEmpty hu)
      (mem_of_isElem the_set_of_RealSequences_nonEmpty hv)
      (mem_of_isElem the_set_of_RealSequences_nonEmpty hw)
  · intro v hv
    exact th5 (mem_of_isElem the_set_of_RealSequences_nonEmpty hv)
  · intro v hv
    obtain ⟨w, hw, heq⟩ := th6 (mem_of_isElem the_set_of_RealSequences_nonEmpty hv)
    exact ⟨w, Or.inr ⟨fun h0 => h0 ⟨w, hw⟩, hw⟩, heq⟩
  · intro a v w ha hv hw
    exact th7 ha (mem_of_isElem the_set_of_RealSequences_nonEmpty hv)
      (mem_of_isElem the_set_of_RealSequences_nonEmpty hw)
  · intro a b v ha hb hv
    exact th8 ha hb (mem_of_isElem the_set_of_RealSequences_nonEmpty hv)
  · intro a b v ha hb hv
    exact th9 ha hb (mem_of_isElem the_set_of_RealSequences_nonEmpty hv)
  · intro v hv
    exact th10 (mem_of_isElem the_set_of_RealSequences_nonEmpty hv)

/-! ## Section 2: Restricted Operations and Subspaces (Def 8–10, Th 11) -/

/-- `RSSPACE:def 8` (`Def8`): `Add_(X1, X) = (the addF of X) || X1`. -/
noncomputable def Add_ (X1 : TarskiSet.{u}) (X : RLSStruct.{u}) : TarskiSet.{u} :=
  RELAT_1.restrict X.addF (ZFMISC_1.product X1 X1)

/-- `RSSPACE:def 9` (`Def9`): `Mult_(X1, X) = (the Mult of X) | [:REAL, X1:]`. -/
noncomputable def Mult_ (X1 : TarskiSet.{u}) (X : RLSStruct.{u}) : TarskiSet.{u} :=
  RELAT_1.restrict X.Mult (ZFMISC_1.product NUMBERS.REAL X1)

/-- `RSSPACE:def 10` (`Def10`): `Zero_(X1, X) = 0.X`. -/
def Zero_ (_X1 : TarskiSet.{u}) (X : RLSStruct.{u}) : TarskiSet.{u} :=
  X.ZeroF

/-- `RSSPACE:11` (`Th11`): a linearly-closed non-empty subset `V1` of a `RealLinearSpace V`
induces a `Subspace of V` with `Zero_(V1, V)`, `Add_(V1, V)`, `Mult_(V1, V)`. -/
theorem th11 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {V1 : TarskiSet.{u}} (hV1sub : V1 ⊆ V.carrier)
    (hV1lc : RLSUB_1.isLinearlyClosed V V1) (hV1ne : V1 ≠ (∅ : TarskiSet.{u})) :
    ∃ W : RLSStruct.{u},
      W.carrier = V1 ∧ W.ZeroF = Zero_ V1 V ∧ W.addF = Add_ V1 V ∧ W.Mult = Mult_ V1 V ∧
      RLSUB_1.isSubspace W V := by
  exact ⟨RLSUB_1.mkSubspace hV hV1sub hV1ne hV1lc, rfl, rfl, rfl, rfl,
    RLSUB_1.th24 hV hV1sub hV1ne hV1lc⟩

/-! ## Section 3: Zero-Sequence Summability Lemmas (Th 16–17) -/

/-- `RSSPACE:16` (`Th16`): a sequence identically `0` is summable with `Sum = 0`. -/
theorem th16 {rseq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence rseq)
    (h0 : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply rseq n = (∅ : TarskiSet.{u})) :
    SERIES_1.isSummable rseq ∧ SERIES_1.Sum rseq = (∅ : TarskiSet.{u}) := by
  have hdef := SERIES_1.def1 (realSeq_isManySortedSet hs) (SEQ_1.isRealSequence_isComplexValued hs)
  have hps0 : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply (SERIES_1.PartialSums rseq) n = (∅ : TarskiSet.{u}) := by
    intro n hn
    have hnat := nat_mem_isNatural hn
    let P : TarskiSet.{u} → Prop := fun k => FUNCT_1.apply (SERIES_1.PartialSums rseq) k = ∅
    have hp0 : P (∅ : TarskiSet.{u}) := by
      change FUNCT_1.apply (SERIES_1.PartialSums rseq) ∅ = ∅
      rw [hdef.2.2.1]; exact h0 ∅ NUMBERS.zero_mem_NAT
    have hps : ∀ k, ORDINAL1.isNatural k → P k → P (k +ᶜ FUNCT_3.one) := by
      intro k hk hPk
      change FUNCT_1.apply (SERIES_1.PartialSums rseq) (k +ᶜ FUNCT_3.one) = ∅
      have hskN : k +ᶜ FUNCT_3.one ∈ NUMBERS.NAT := (ORDINAL1.def12 _).mp (NAT_1.add_isNatural hk one_isNatural)
      rw [hdef.2.2.2 k hk, hPk, h0 (k +ᶜ FUNCT_3.one) hskN, add_zero_real zero_isReal]
    exact NAT_1.sch_Ind P hp0 hps n hnat
  have hps_seq := SERIES_1.PartialSums_isRealSequence hs
  have hconv : COMSEQ_2.isConvergent (SERIES_1.PartialSums rseq) :=
    SEQ_2.constant_isConvergent zero_isReal hps0
  have hlim : SEQ_2.lim (SERIES_1.PartialSums rseq) = (∅ : TarskiSet.{u}) := by
    symm
    apply (SEQ_2.def7 hps_seq hconv zero_isReal).mpr
    intro p hp hp0
    refine ⟨∅, NUMBERS.zero_mem_NAT, fun m hm _ => ?_⟩
    rw [hps0 m hm, XCMPLX_1.th14 (real_isComplex zero_isReal), COMPLEX1.th44]
    exact hp0
  exact ⟨hconv, hlim⟩

/-- `RSSPACE:17` (`Th17`): if `0 ≤ rseq.n` for all `n`, `rseq` is summable, and `Sum rseq = 0`,
then `rseq.n = 0` for all `n`. -/
theorem th17 {rseq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence rseq)
    (hnn : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply rseq n)
    (hsum : SERIES_1.isSummable rseq) (hsum0 : SERIES_1.Sum rseq = (∅ : TarskiSet.{u})) :
    ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply rseq n = (∅ : TarskiSet.{u}) := by
  have hdef := SERIES_1.def1 (realSeq_isManySortedSet hs) (SEQ_1.isRealSequence_isComplexValued hs)
  have hps_seq := SERIES_1.PartialSums_isRealSequence hs
  -- First show ∀ n ∈ NAT, rseq.n ≤ (PartialSums rseq).n
  have hps_ge : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply rseq n ≤ᵉ FUNCT_1.apply (SERIES_1.PartialSums rseq) n := by
    intro n hn
    have hnat := nat_mem_isNatural hn
    let P : TarskiSet.{u} → Prop := fun k =>
      k ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply (SERIES_1.PartialSums rseq) k ∧
        FUNCT_1.apply rseq k ≤ᵉ FUNCT_1.apply (SERIES_1.PartialSums rseq) k
    have hp0 : P (∅ : TarskiSet.{u}) := by
      intro _
      rw [hdef.2.2.1]
      exact ⟨hnn ∅ NUMBERS.zero_mem_NAT,
        XXREAL_0.le_refl (real_isExtReal (SEQ_1.isRealSequence_apply_isReal hs))⟩
    have hps : ∀ k, ORDINAL1.isNatural k → P k → P (k +ᶜ FUNCT_3.one) := by
      intro k hk hPk _
      have hkN : k ∈ NUMBERS.NAT := (ORDINAL1.def12 k).mp hk
      have hskN : k +ᶜ FUNCT_3.one ∈ NUMBERS.NAT := (ORDINAL1.def12 _).mp (NAT_1.add_isNatural hk one_isNatural)
      have hpk_nn := (hPk hkN).1
      have hr_sk := SEQ_1.isRealSequence_apply_isReal hs (n := k +ᶜ FUNCT_3.one)
      have hps_k := SEQ_1.isRealSequence_apply_isReal hps_seq (n := k)
      have h1 : FUNCT_1.apply rseq (k +ᶜ FUNCT_3.one) ≤ᵉ
          FUNCT_1.apply (SERIES_1.PartialSums rseq) k +ᶜ FUNCT_1.apply rseq (k +ᶜ FUNCT_3.one) := by
        have h := XREAL_1.th7 zero_isReal hps_k hr_sk hr_sk hpk_nn (XXREAL_0.le_refl (real_isExtReal hr_sk))
        rwa [XCMPLX_0.add_comm (real_isComplex zero_isReal) (real_isComplex hr_sk), add_zero_real hr_sk] at h
      rw [hdef.2.2.2 k hk]
      exact ⟨XXREAL_0.th2 (real_isExtReal zero_isReal) (real_isExtReal hr_sk)
        (real_isExtReal (XREAL_0.add_isReal hps_k hr_sk)) (hnn _ hskN) h1, h1⟩
    exact (NAT_1.sch_Ind P hp0 hps n hnat hn).2
  -- Show PartialSums rseq is non-decreasing: for m ≥ n, (PartialSums rseq).n ≤ (PartialSums rseq).m
  have hps_mono : ∀ n m, n ∈ NUMBERS.NAT → m ∈ NUMBERS.NAT → n ≤ᵉ m →
      FUNCT_1.apply (SERIES_1.PartialSums rseq) n ≤ᵉ FUNCT_1.apply (SERIES_1.PartialSums rseq) m := by
    intro n m hn hm hnm
    have hnatm := nat_mem_isNatural hm
    let P : TarskiSet.{u} → Prop := fun k =>
      k ∈ NUMBERS.NAT → n ≤ᵉ k →
        FUNCT_1.apply (SERIES_1.PartialSums rseq) n ≤ᵉ FUNCT_1.apply (SERIES_1.PartialSums rseq) k
    have hp0 : P (∅ : TarskiSet.{u}) := by
      intro _ hn0
      have hneq0 : n = ∅ := XXREAL_0.th1 (real_isExtReal (NUMBERS.th19 n hn)) (real_isExtReal zero_isReal)
        hn0 (NAT_1.th2 (nat_mem_isNatural hn))
      rw [hneq0]; exact XXREAL_0.le_refl (real_isExtReal (SEQ_1.isRealSequence_apply_isReal hps_seq))
    have hps : ∀ k, ORDINAL1.isNatural k → P k → P (k +ᶜ FUNCT_3.one) := by
      intro k hk hPk _ hnsk
      by_cases heq : n = k +ᶜ FUNCT_3.one
      · rw [heq]; exact XXREAL_0.le_refl (real_isExtReal (SEQ_1.isRealSequence_apply_isReal hps_seq))
      · have hnk : n ≤ᵉ k := (NAT_1.th13 (nat_mem_isNatural hn) hk).mp ⟨hnsk, heq⟩
        have hkN : k ∈ NUMBERS.NAT := (ORDINAL1.def12 k).mp hk
        have hskN : k +ᶜ FUNCT_3.one ∈ NUMBERS.NAT := (ORDINAL1.def12 _).mp (NAT_1.add_isNatural hk one_isNatural)
        have hstep : FUNCT_1.apply (SERIES_1.PartialSums rseq) k ≤ᵉ
            FUNCT_1.apply (SERIES_1.PartialSums rseq) (k +ᶜ FUNCT_3.one) := by
          rw [hdef.2.2.2 k hk]
          have hpk := SEQ_1.isRealSequence_apply_isReal hps_seq (n := k)
          have hrsk := SEQ_1.isRealSequence_apply_isReal hs (n := k +ᶜ FUNCT_3.one)
          have h := XREAL_1.th7 hpk hpk zero_isReal hrsk (XXREAL_0.le_refl (real_isExtReal hpk)) (hnn _ hskN)
          rwa [add_zero_real hpk] at h
        exact XXREAL_0.th2 (real_isExtReal (SEQ_1.isRealSequence_apply_isReal hps_seq))
          (real_isExtReal (SEQ_1.isRealSequence_apply_isReal hps_seq))
          (real_isExtReal (SEQ_1.isRealSequence_apply_isReal hps_seq))
          (hPk hkN hnk) hstep
    exact NAT_1.sch_Ind P hp0 hps m hnatm hm hnm
  -- Now if rseq.n ≠ 0, then 0 < rseq.n ≤ (PartialSums rseq).m for all m ≥ n, contradicting lim = 0
  intro n hn
  apply Classical.byContradiction; intro hne
  have hrn : XREAL_0.isReal (FUNCT_1.apply rseq n) := SEQ_1.isRealSequence_apply_isReal hs
  have hrn_pos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply rseq n := ⟨hnn n hn, fun h => hne h.symm⟩
  have hlim_def := (SEQ_2.def7 hps_seq hsum zero_isReal).mp hsum0.symm
  obtain ⟨k, hk, hkm⟩ := hlim_def (FUNCT_1.apply rseq n) hrn hrn_pos
  -- Choose m = max n k (either n or k)
  rcases XXREAL_0.le_connected (real_isExtReal (NUMBERS.th19 n hn)) (real_isExtReal (NUMBERS.th19 k hk)) with hnk | hkn
  · have hlt := hkm k hk (XXREAL_0.le_refl (real_isExtReal (NUMBERS.th19 k hk)))
    have hge : FUNCT_1.apply rseq n ≤ᵉ FUNCT_1.apply (SERIES_1.PartialSums rseq) k :=
      XXREAL_0.th2 (real_isExtReal hrn)
        (real_isExtReal (SEQ_1.isRealSequence_apply_isReal hps_seq))
        (real_isExtReal (SEQ_1.isRealSequence_apply_isReal hps_seq))
        (hps_ge n hn) (hps_mono n k hn hk hnk)
    have hpk := SEQ_1.isRealSequence_apply_isReal hps_seq (n := k)
    have hsub0 : FUNCT_1.apply (SERIES_1.PartialSums rseq) k -ᶜ (∅ : TarskiSet.{u}) =
        FUNCT_1.apply (SERIES_1.PartialSums rseq) k := by
      rw [XCMPLX_0.def8, XCMPLX_0.neg_real zero_isReal, ARYTM_0.opp_zero, add_zero_real hpk]
    have hpk_nn : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply (SERIES_1.PartialSums rseq) k :=
      XXREAL_0.th2 (real_isExtReal zero_isReal) (real_isExtReal hrn) (real_isExtReal hpk) (hnn n hn) hge
    rw [hsub0, COMPLEX1.th43 hpk hpk_nn] at hlt
    exact hlt.2 (XXREAL_0.th1 (real_isExtReal hpk) (real_isExtReal hrn) hlt.1 hge)
  · have hlt := hkm n hn hkn
    have hge : FUNCT_1.apply rseq n ≤ᵉ FUNCT_1.apply (SERIES_1.PartialSums rseq) n := hps_ge n hn
    have hpn := SEQ_1.isRealSequence_apply_isReal hps_seq (n := n)
    have hsub0 : FUNCT_1.apply (SERIES_1.PartialSums rseq) n -ᶜ (∅ : TarskiSet.{u}) =
        FUNCT_1.apply (SERIES_1.PartialSums rseq) n := by
      rw [XCMPLX_0.def8, XCMPLX_0.neg_real zero_isReal, ARYTM_0.opp_zero, add_zero_real hpn]
    have hpn_nn : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply (SERIES_1.PartialSums rseq) n :=
      XXREAL_0.th2 (real_isExtReal zero_isReal) (real_isExtReal hrn) (real_isExtReal hpn) (hnn n hn) hge
    rw [hsub0, COMPLEX1.th43 hpn hpn_nn] at hlt
    exact hlt.2 (XXREAL_0.th1 (real_isExtReal hpn) (real_isExtReal hrn) hlt.1 hge)

/-! ## Section 4: The Hilbert Space `l2_Space` (Def 11–13, Th 12–15) -/

/-- `RSSPACE:def 11` (`Def11`): `the_set_of_l2RealSequences`. -/
noncomputable def the_set_of_l2RealSequences : TarskiSet.{u} :=
  AXIOMS.sep the_set_of_RealSequences
    (fun x => SERIES_1.isSummable (VALUED_1.fmul (seq_id x) (seq_id x)))

/-- `RSSPACE:def 11` (`Def11`): membership characterization of `the_set_of_l2RealSequences`. -/
theorem def11 (x : TarskiSet.{u}) :
    x ∈ (the_set_of_l2RealSequences : TarskiSet.{u}) ↔
      x ∈ (the_set_of_RealSequences : TarskiSet.{u}) ∧
      SERIES_1.isSummable (VALUED_1.fmul (seq_id x) (seq_id x)) :=
  AXIOMS.sep_iff _ _ x

theorem l2_subset :
    (the_set_of_l2RealSequences : TarskiSet.{u}) ⊆ Linear_Space_of_RealSequences.carrier :=
  fun x hx => ((def11 x).mp hx).1

/-- Cluster registration: `the_set_of_l2RealSequences` is non-empty (contains `Zeroseq`). -/
theorem Zeroseq_mem_l2 : (Zeroseq : TarskiSet.{u}) ∈ (the_set_of_l2RealSequences : TarskiSet.{u}) := by
  refine (def11 Zeroseq).mpr ⟨Zeroseq_mem, ?_⟩
  have hsq := SEQ_1.fmul_isRealSequence Zeroseq_isRealSequence Zeroseq_isRealSequence
  refine (th16 hsq (fun n hn => ?_)).1
  change FUNCT_1.apply (VALUED_1.fmul Zeroseq Zeroseq) n = ∅
  rw [VALUED_1.def4_apply (SEQ_1.isRealSequence_dom hsq ▸ hn)]
  have h0n : FUNCT_1.apply Zeroseq n = ∅ := def6 hn
  rw [h0n, zero_mul_real zero_isReal]

theorem l2_nonEmpty : (the_set_of_l2RealSequences : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff _).mp (h ▸ Zeroseq_mem_l2)

/-- Cluster registration: `the_set_of_l2RealSequences` is linearly closed in `Linear_Space_of_RealSequences`. -/
theorem l2_isLinearlyClosed :
    RLSUB_1.isLinearlyClosed Linear_Space_of_RealSequences the_set_of_l2RealSequences := by
  constructor
  · intro u v hu hv
    have huL := l2_subset u hu
    have hvL := l2_subset v hv
    have hus := (def1 u).mp huL
    have hvs := (def1 v).mp hvL
    have hu_sum := ((def11 u).mp hu).2
    have hv_sum := ((def11 v).mp hv).2
    rw [th2 huL hvL]
    have huv := SEQ_1.fadd_isRealSequence hus hvs
    refine (def11 _).mpr ⟨(def1 _).mpr huv, ?_⟩
    have hu2 := SEQ_1.fmul_isRealSequence hus hus
    have hv2 := SEQ_1.fmul_isRealSequence hvs hvs
    have h2u2 := SEQ_1.smul_isRealSequence two_isReal hu2
    have h2v2 := SEQ_1.smul_isRealSequence two_isReal hv2
    have hsum_2u2 := (SERIES_1.th10 two_isReal hu2 hu_sum).1
    have hsum_2v2 := (SERIES_1.th10 two_isReal hv2 hv_sum).1
    have hsum_rhs := (SERIES_1.th7 h2u2 h2v2 hsum_2u2 hsum_2v2).1
    have huv2 := SEQ_1.fmul_isRealSequence huv huv
    refine (SERIES_1.th20 huv2 (SEQ_1.fadd_isRealSequence h2u2 h2v2) (fun n hn => ?_) hsum_rhs).1
    rw [VALUED_1.def4_apply (SEQ_1.isRealSequence_dom huv2 ▸ hn),
        VALUED_1.def1_apply (SEQ_1.isRealSequence_dom huv ▸ hn),
        VALUED_1.def1_apply (SEQ_1.isRealSequence_dom (SEQ_1.fadd_isRealSequence h2u2 h2v2) ▸ hn),
        VALUED_1.def5_apply (SEQ_1.isRealSequence_dom h2u2 ▸ hn),
        VALUED_1.def5_apply (SEQ_1.isRealSequence_dom h2v2 ▸ hn),
        VALUED_1.def4_apply (SEQ_1.isRealSequence_dom hu2 ▸ hn),
        VALUED_1.def4_apply (SEQ_1.isRealSequence_dom hv2 ▸ hn)]
    have hau := SEQ_1.isRealSequence_apply_isReal hus (n := n)
    have hbv := SEQ_1.isRealSequence_apply_isReal hvs (n := n)
    exact ⟨sq_nonneg (XREAL_0.add_isReal hau hbv), two_mul_le_sq_add_sq hau hbv⟩
  · intro a v ha hv
    have hvL := l2_subset v hv
    have hvs := (def1 v).mp hvL
    have hv_sum := ((def11 v).mp hv).2
    rw [th3 ha hvL]
    have hav := SEQ_1.smul_isRealSequence ha hvs
    refine (def11 _).mpr ⟨(def1 _).mpr hav, ?_⟩
    have hv2 := SEQ_1.fmul_isRealSequence hvs hvs
    have hav2 := SEQ_1.fmul_isRealSequence hav hav
    have hscaled := SEQ_1.smul_isRealSequence (XREAL_0.mul_isReal ha ha) hv2
    have heq : VALUED_1.fmul (VALUED_1.smul a v) (VALUED_1.smul a v) =
        VALUED_1.smul (a *ᶜ a) (VALUED_1.fmul v v) := by
      apply (SEQ_1.seq_eq_iff hav2 hscaled).mpr
      intro n hn
      rw [VALUED_1.def4_apply (SEQ_1.isRealSequence_dom hav2 ▸ hn),
          VALUED_1.def5_apply (SEQ_1.isRealSequence_dom hav ▸ hn),
          VALUED_1.def5_apply (SEQ_1.isRealSequence_dom hscaled ▸ hn),
          VALUED_1.def4_apply (SEQ_1.isRealSequence_dom hv2 ▸ hn)]
      have hca := real_isComplex ha
      have hcv := SEQ_1.isRealSequence_apply_isComplex hvs (n := n)
      calc (a *ᶜ FUNCT_1.apply v n) *ᶜ (a *ᶜ FUNCT_1.apply v n)
          = ((a *ᶜ FUNCT_1.apply v n) *ᶜ a) *ᶜ FUNCT_1.apply v n :=
            XCMPLX_1.th4 (XCMPLX_0.mul_isComplex hca hcv) hca hcv
        _ = (a *ᶜ (FUNCT_1.apply v n *ᶜ a)) *ᶜ FUNCT_1.apply v n := by
            rw [← XCMPLX_1.th4 hca hcv hca]
        _ = (a *ᶜ (a *ᶜ FUNCT_1.apply v n)) *ᶜ FUNCT_1.apply v n := by
            rw [XCMPLX_0.mul_comm hcv hca]
        _ = ((a *ᶜ a) *ᶜ FUNCT_1.apply v n) *ᶜ FUNCT_1.apply v n := by
            rw [XCMPLX_1.th4 hca hca hcv]
        _ = (a *ᶜ a) *ᶜ (FUNCT_1.apply v n *ᶜ FUNCT_1.apply v n) :=
            (XCMPLX_1.th4 (XCMPLX_0.mul_isComplex hca hca) hcv hcv).symm
    change SERIES_1.isSummable (VALUED_1.fmul (VALUED_1.smul a v) (VALUED_1.smul a v))
    rw [heq]
    exact (SERIES_1.th10 (XREAL_0.mul_isReal ha ha) hv2 hv_sum).1

/-- `RSSPACE:12` (`Th12`): `the_set_of_l2RealSequences` induces a `Subspace of Linear_Space_of_RealSequences`. -/
theorem th12 :
    ∃ W : RLSStruct.{u},
      W.carrier = the_set_of_l2RealSequences ∧
      W.ZeroF = Zero_ the_set_of_l2RealSequences Linear_Space_of_RealSequences ∧
      W.addF = Add_ the_set_of_l2RealSequences Linear_Space_of_RealSequences ∧
      W.Mult = Mult_ the_set_of_l2RealSequences Linear_Space_of_RealSequences ∧
      RLSUB_1.isSubspace W Linear_Space_of_RealSequences :=
  th11 Linear_Space_of_RealSequences_isRealLinearSpace l2_subset l2_isLinearlyClosed l2_nonEmpty

/-- `RSSPACE:13` (`Th13`): the `l2` subspace is a `RealLinearSpace`. -/
theorem th13 :
    ∃ W : RLSStruct.{u},
      W.carrier = the_set_of_l2RealSequences ∧
      W.ZeroF = Zero_ the_set_of_l2RealSequences Linear_Space_of_RealSequences ∧
      W.addF = Add_ the_set_of_l2RealSequences Linear_Space_of_RealSequences ∧
      W.Mult = Mult_ the_set_of_l2RealSequences Linear_Space_of_RealSequences ∧
      isRealLinearSpace W := by
  obtain ⟨W, h1, h2, h3, h4, hsub⟩ := th12
  exact ⟨W, h1, h2, h3, h4, hsub.1⟩

/-- `RSSPACE:14` (`Th14`): summary of carrier, vectors, addition, and scaling of `Linear_Space_of_RealSequences`. -/
theorem th14 :
    Linear_Space_of_RealSequences.carrier = (the_set_of_RealSequences : TarskiSet.{u}) ∧
    (∀ x, x ∈ Linear_Space_of_RealSequences.carrier ↔ SEQ_1.isRealSequence x) ∧
    (∀ u, u = seq_id u) ∧
    (∀ u v, u ∈ Linear_Space_of_RealSequences.carrier → v ∈ Linear_Space_of_RealSequences.carrier →
      ALGSTR_0.add Linear_Space_of_RealSequences.toAddMagma u v = VALUED_1.fadd (seq_id u) (seq_id v)) ∧
    (∀ r u, XREAL_0.isReal r → u ∈ Linear_Space_of_RealSequences.carrier →
      smul Linear_Space_of_RealSequences r u = VALUED_1.smul r (seq_id u)) :=
  ⟨rfl, def1, fun _ => rfl, fun _ _ hu hv => th2 hu hv, fun _ _ hr hu => th3 hr hu⟩

private theorem l2_mul_isSummable {x y : TarskiSet.{u}}
    (hx : x ∈ (the_set_of_l2RealSequences : TarskiSet.{u}))
    (hy : y ∈ (the_set_of_l2RealSequences : TarskiSet.{u})) :
    SERIES_1.isSummable (VALUED_1.fmul x y) := by
  have hxs := (def1 x).mp (l2_subset x hx)
  have hys := (def1 y).mp (l2_subset y hy)
  have hxy_l2 : VALUED_1.fadd x y ∈ (the_set_of_l2RealSequences : TarskiSet.{u}) := by
    have h := l2_isLinearlyClosed.1 x y hx hy
    rwa [th2 (l2_subset x hx) (l2_subset y hy)] at h
  have hsum_xy := ((def11 _).mp hxy_l2).2
  have hsum_x := ((def11 x).mp hx).2
  have hsum_y := ((def11 y).mp hy).2
  have hxy := SEQ_1.fadd_isRealSequence hxs hys
  have hxy2 := SEQ_1.fmul_isRealSequence hxy hxy
  have hx2 := SEQ_1.fmul_isRealSequence hxs hxs
  have hy2 := SEQ_1.fmul_isRealSequence hys hys
  have h2ne : (XCMPLX_1.two : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
    have h12 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ (FUNCT_3.one +ᶜ FUNCT_3.one) :=
      XREAL_1.th29 one_isReal one_isReal zero_lt_one
    have h2eq : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
      have h := XCMPLX_1.th11 (real_isComplex one_isReal)
      rwa [XCMPLX_0.mul_comm (real_isComplex two_isReal) (real_isComplex one_isReal), one_mul_real two_isReal] at h
    rw [h2eq]
    intro h0
    exact zero_lt_one.2 (XXREAL_0.th1 (real_isExtReal zero_isReal) (real_isExtReal one_isReal)
      zero_le_one (h0 ▸ h12.1))
  have hhalf_r : XREAL_0.isReal (XCMPLX_0.inv (XCMPLX_1.two : TarskiSet.{u})) := XREAL_0.inv_isReal two_isReal
  have hn1 := XREAL_0.neg_isReal one_isReal
  have hnx2 := SEQ_1.smul_isRealSequence hn1 hx2
  have hny2 := SEQ_1.smul_isRealSequence hn1 hy2
  have hsum_nx2 := (SERIES_1.th10 hn1 hx2 hsum_x).1
  have hsum_ny2 := (SERIES_1.th10 hn1 hy2 hsum_y).1
  have hd1 := SEQ_1.fadd_isRealSequence hxy2 hnx2
  have hd2 := SEQ_1.fadd_isRealSequence hd1 hny2
  have hsum_d1 := (SERIES_1.th7 hxy2 hnx2 hsum_xy hsum_nx2).1
  have hsum_d2 := (SERIES_1.th7 hd1 hny2 hsum_d1 hsum_ny2).1
  have hsum_fin := (SERIES_1.th10 hhalf_r hd2 hsum_d2).1
  have heq : VALUED_1.fmul x y =
      VALUED_1.smul (XCMPLX_0.inv (XCMPLX_1.two : TarskiSet.{u}))
        (VALUED_1.fadd (VALUED_1.fadd (VALUED_1.fmul (VALUED_1.fadd x y) (VALUED_1.fadd x y))
          (VALUED_1.smul (-ᶜ FUNCT_3.one) (VALUED_1.fmul x x)))
          (VALUED_1.smul (-ᶜ FUNCT_3.one) (VALUED_1.fmul y y))) := by
    apply (SEQ_1.seq_eq_iff (SEQ_1.fmul_isRealSequence hxs hys) (SEQ_1.smul_isRealSequence hhalf_r hd2)).mpr
    intro n hn
    rw [VALUED_1.def4_apply (SEQ_1.isRealSequence_dom (SEQ_1.fmul_isRealSequence hxs hys) ▸ hn),
        VALUED_1.def5_apply (SEQ_1.isRealSequence_dom (SEQ_1.smul_isRealSequence hhalf_r hd2) ▸ hn),
        VALUED_1.def1_apply (SEQ_1.isRealSequence_dom hd2 ▸ hn),
        VALUED_1.def1_apply (SEQ_1.isRealSequence_dom hd1 ▸ hn),
        VALUED_1.def4_apply (SEQ_1.isRealSequence_dom hxy2 ▸ hn),
        VALUED_1.def1_apply (SEQ_1.isRealSequence_dom hxy ▸ hn),
        VALUED_1.def5_apply (SEQ_1.isRealSequence_dom hnx2 ▸ hn),
        VALUED_1.def4_apply (SEQ_1.isRealSequence_dom hx2 ▸ hn),
        VALUED_1.def5_apply (SEQ_1.isRealSequence_dom hny2 ▸ hn),
        VALUED_1.def4_apply (SEQ_1.isRealSequence_dom hy2 ▸ hn)]
    let a := FUNCT_1.apply x n
    let b := FUNCT_1.apply y n
    change a *ᶜ b = XCMPLX_0.inv XCMPLX_1.two *ᶜ (((a +ᶜ b) *ᶜ (a +ᶜ b) +ᶜ -ᶜ FUNCT_3.one *ᶜ (a *ᶜ a)) +ᶜ -ᶜ FUNCT_3.one *ᶜ (b *ᶜ b))
    have ha : XREAL_0.isReal a := SEQ_1.isRealSequence_apply_isReal hxs
    have hb : XREAL_0.isReal b := SEQ_1.isRealSequence_apply_isReal hys
    have hca := real_isComplex ha
    have hcb := real_isComplex hb
    have haa := XCMPLX_0.mul_isComplex hca hca
    have hbb := XCMPLX_0.mul_isComplex hcb hcb
    have hab := XCMPLX_0.mul_isComplex hca hcb
    have h2c := real_isComplex two_isReal
    rw [XCMPLX_1.th174 (real_isComplex one_isReal) haa, one_mul_real (XREAL_0.mul_isReal ha ha),
        XCMPLX_1.th174 (real_isComplex one_isReal) hbb, one_mul_real (XREAL_0.mul_isReal hb hb)]
    have h1 := expand_sq_add ha hb
    have hnum : (((a +ᶜ b) *ᶜ (a +ᶜ b)) +ᶜ (-ᶜ (a *ᶜ a))) +ᶜ (-ᶜ (b *ᶜ b)) =
        XCMPLX_1.two *ᶜ (a *ᶜ b) := by
      have h2ab := XCMPLX_0.mul_isComplex h2c hab
      calc (((a +ᶜ b) *ᶜ (a +ᶜ b)) +ᶜ (-ᶜ (a *ᶜ a))) +ᶜ (-ᶜ (b *ᶜ b))
          = (((a *ᶜ a +ᶜ XCMPLX_1.two *ᶜ (a *ᶜ b)) +ᶜ b *ᶜ b) +ᶜ (-ᶜ (a *ᶜ a))) +ᶜ (-ᶜ (b *ᶜ b)) := by rw [h1]
        _ = ((a *ᶜ a +ᶜ XCMPLX_1.two *ᶜ (a *ᶜ b)) +ᶜ (b *ᶜ b +ᶜ (-ᶜ (a *ᶜ a)))) +ᶜ (-ᶜ (b *ᶜ b)) := by
            rw [← XCMPLX_1.th1 (XCMPLX_0.add_isComplex haa h2ab) hbb (XCMPLX_0.neg_isComplex haa)]
        _ = ((a *ᶜ a +ᶜ XCMPLX_1.two *ᶜ (a *ᶜ b)) +ᶜ ((-ᶜ (a *ᶜ a)) +ᶜ b *ᶜ b)) +ᶜ (-ᶜ (b *ᶜ b)) := by
            rw [XCMPLX_0.add_comm hbb (XCMPLX_0.neg_isComplex haa)]
        _ = (((a *ᶜ a +ᶜ XCMPLX_1.two *ᶜ (a *ᶜ b)) +ᶜ (-ᶜ (a *ᶜ a))) +ᶜ b *ᶜ b) +ᶜ (-ᶜ (b *ᶜ b)) := by
            rw [XCMPLX_1.th1 (XCMPLX_0.add_isComplex haa h2ab) (XCMPLX_0.neg_isComplex haa) hbb]
        _ = ((a *ᶜ a +ᶜ XCMPLX_1.two *ᶜ (a *ᶜ b)) +ᶜ (-ᶜ (a *ᶜ a))) +ᶜ (b *ᶜ b +ᶜ (-ᶜ (b *ᶜ b))) :=
            (XCMPLX_1.th1 (XCMPLX_0.add_isComplex (XCMPLX_0.add_isComplex haa h2ab) (XCMPLX_0.neg_isComplex haa))
              hbb (XCMPLX_0.neg_isComplex hbb)).symm
        _ = ((a *ᶜ a +ᶜ XCMPLX_1.two *ᶜ (a *ᶜ b)) +ᶜ (-ᶜ (a *ᶜ a))) := by
            rw [XCMPLX_0.def6 hbb, add_zero_real (XREAL_0.add_isReal (XREAL_0.add_isReal (XREAL_0.mul_isReal ha ha)
              (XREAL_0.mul_isReal two_isReal (XREAL_0.mul_isReal ha hb))) (XREAL_0.neg_isReal (XREAL_0.mul_isReal ha ha)))]
        _ = ((XCMPLX_1.two *ᶜ (a *ᶜ b) +ᶜ a *ᶜ a) +ᶜ (-ᶜ (a *ᶜ a))) := by
            rw [XCMPLX_0.add_comm haa h2ab]
        _ = XCMPLX_1.two *ᶜ (a *ᶜ b) +ᶜ (a *ᶜ a +ᶜ (-ᶜ (a *ᶜ a))) :=
            (XCMPLX_1.th1 h2ab haa (XCMPLX_0.neg_isComplex haa)).symm
        _ = XCMPLX_1.two *ᶜ (a *ᶜ b) := by
            rw [XCMPLX_0.def6 haa, add_zero_real (XREAL_0.mul_isReal two_isReal (XREAL_0.mul_isReal ha hb))]
    symm
    rw [hnum,
        XCMPLX_1.th4 (real_isComplex hhalf_r) h2c hab,
        XCMPLX_0.mul_comm (real_isComplex hhalf_r) h2c,
        ← XCMPLX_1.th215 h2c, XCMPLX_1.th106 h2c h2ne,
        one_mul_real (XREAL_0.mul_isReal ha hb)]
  rw [heq]; exact hsum_fin

/-- `RSSPACE:def 12` (`Def12`): inner product `l_scalar` on `the_set_of_l2RealSequences`. -/
noncomputable def l_scalar : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda
    (ZFMISC_1.product the_set_of_l2RealSequences the_set_of_l2RealSequences)
    (fun p => SERIES_1.Sum (VALUED_1.fmul (seq_id (XTUPLE_0.fst p)) (seq_id (XTUPLE_0.snd p)))))

theorem l_scalar_isFunction : FUNCT_1.isFunction (l_scalar : TarskiSet.{u}) :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product the_set_of_l2RealSequences the_set_of_l2RealSequences)
    (fun p => SERIES_1.Sum (VALUED_1.fmul (seq_id (XTUPLE_0.fst p)) (seq_id (XTUPLE_0.snd p)))))).1

theorem l_scalar_dom :
    RELAT_1.dom (l_scalar : TarskiSet.{u}) =
      ZFMISC_1.product the_set_of_l2RealSequences the_set_of_l2RealSequences :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product the_set_of_l2RealSequences the_set_of_l2RealSequences)
    (fun p => SERIES_1.Sum (VALUED_1.fmul (seq_id (XTUPLE_0.fst p)) (seq_id (XTUPLE_0.snd p)))))).2.1

/-- `RSSPACE:def 12` (`Def12`): `l_scalar.(x, y) = Sum (seq_id x (#) seq_id y)`. -/
theorem def12 {x y : TarskiSet.{u}}
    (hx : x ∈ (the_set_of_l2RealSequences : TarskiSet.{u}))
    (hy : y ∈ (the_set_of_l2RealSequences : TarskiSet.{u})) :
    BINOP_1.apply2 l_scalar x y = SERIES_1.Sum (VALUED_1.fmul (seq_id x) (seq_id y)) := by
  have hspec := (Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product the_set_of_l2RealSequences the_set_of_l2RealSequences)
    (fun p => SERIES_1.Sum (VALUED_1.fmul (seq_id (XTUPLE_0.fst p)) (seq_id (XTUPLE_0.snd p)))))).2.2
  have hp : TARSKI.pair x y ∈ ZFMISC_1.product the_set_of_l2RealSequences the_set_of_l2RealSequences :=
    ZFMISC_1.th87.mpr ⟨hx, hy⟩
  have hval := hspec (TARSKI.pair x y) hp
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hval
  exact hval

theorem l_scalar_isFunctionOf :
    FUNCT_2.isFunctionOf (l_scalar : TarskiSet.{u})
      (ZFMISC_1.product the_set_of_l2RealSequences the_set_of_l2RealSequences)
      NUMBERS.REAL := by
  refine FUNCT_2.functionOf_of l_scalar_isFunction l_scalar_dom (fun z hz => ?_)
  obtain ⟨p, hp, hpz⟩ := (FUNCT_1.def3 l_scalar_isFunction.2).mp hz
  have hp' : p ∈ ZFMISC_1.product the_set_of_l2RealSequences the_set_of_l2RealSequences := l_scalar_dom ▸ hp
  obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp'
  rw [hpz]
  have heq : FUNCT_1.apply l_scalar (TARSKI.pair x y) = SERIES_1.Sum (VALUED_1.fmul x y) := def12 hx hy
  rw [heq]
  exact SERIES_1.Sum_isReal (SEQ_1.fmul_isRealSequence ((def1 x).mp (l2_subset x hx)) ((def1 y).mp (l2_subset y hy)))
    (l2_mul_isSummable hx hy)

/-- `RSSPACE:def 13` (`Def13`): the `l2_Space` unitary space structure. -/
noncomputable def l2_Space : BHSP_1.UNITSTR.{u} where
  carrier := the_set_of_l2RealSequences
  ZeroF := Zero_ the_set_of_l2RealSequences Linear_Space_of_RealSequences
  zeroF_elem := Or.inr ⟨fun h0 => h0 ⟨Zeroseq, Zeroseq_mem_l2⟩, Zeroseq_mem_l2⟩
  addF := Add_ the_set_of_l2RealSequences Linear_Space_of_RealSequences
  addF_binOp := RLSUB_1.mkSubspace_addF_binOp Linear_Space_of_RealSequences_isRealLinearSpace
    l2_subset l2_nonEmpty l2_isLinearlyClosed
  Mult := Mult_ the_set_of_l2RealSequences Linear_Space_of_RealSequences
  Mult_isFunctionOf := RLSUB_1.mkSubspace_Mult_fn Linear_Space_of_RealSequences_isRealLinearSpace
    l2_subset l2_nonEmpty l2_isLinearlyClosed
  scalar := l_scalar
  scalar_isFunctionOf := l_scalar_isFunctionOf

/-- `RSSPACE:15` (`Th15`): if the underlying `RLSStruct` of `l` is a `RealLinearSpace`, then `l` is a `RealLinearSpace`. -/
theorem th15 {l : BHSP_1.UNITSTR.{u}} (hl : isRealLinearSpace l.toRLSStruct) :
    isRealLinearSpace l.toRLSStruct :=
  hl

/-- Cluster registration: `l2_Space` is a `RealLinearSpace`. -/
theorem l2_Space_isRealLinearSpace : isRealLinearSpace (l2_Space : BHSP_1.UNITSTR.{u}).toRLSStruct :=
  (RLSUB_1.th24 Linear_Space_of_RealSequences_isRealLinearSpace
    l2_subset l2_nonEmpty l2_isLinearlyClosed).1

end RSSPACE
