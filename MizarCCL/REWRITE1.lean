module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.RELAT_2
public import MizarCCL.FUNCT_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.CARD_1
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.PARTFUN1
public import MizarCCL.WELLORD1
public import MizarCCL.WELLORD2
public import MizarCCL.PBOOLE
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_5

/-!
# REWRITE1 — Reduction Relations

Translation of Mizar MML article `REWRITE1` (`vendor/mml/rewrite1.miz`,
by Grzegorz Bancerek, November 14, 1995) — index 108 in the MizarCCL
translation order.

Covers:
- Forgetting concatenation `p $^ q` (`def1`), `th1`–`th5`, `PathCatenation` (`sch1`)
- Reduction sequences `isRedSequence` (`def2`), `th6`–`th10`
- Reducibility `reduces` (`def3`), convertibility `areConvertible` (`def4`), `th11`–`th32`
- Normal forms `isNormalForm` (`def5`), `isNormalFormOf` (`def6`),
  convergent/divergent (`def7`–`def10`), `hasNormalForm` (`def11`), `nf` (`def12`), `th33`–`th46`
- `coWellFounded` (`def13`, redefinition `def16`), `weaklyNormalizing` (`def14`),
  `stronglyNormalizing` (`def15`), `coNoetherianInduction` (`sch2`), `th47`
- Commutation `commutesWeakly` (`def17`), `commutes` (`def18`), `th48`
- `withUNProperty` (`def19`), `withNFProperty` (`def20`), `subcommutative` (`def21`),
  `confluent` (`def22`), `withChurchRosserProperty` (`def23`), `locallyConfluent` (`def24`),
  `th49`–`th55`, Newman's Lemma
- `isComplete` (`def25`), `th56`–`th58`, `areEquivalent` (`def26`),
  `areCritical` (`def27`), `th59`–`th62`, `isCompletion` (`def28`), `th63`–`th65`
-/

@[expose] public section

namespace REWRITE1

open Classical

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Local arithmetic & FinSequence helpers -/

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

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  NUMBERS.NAT_sub_REAL n ((ORDINAL1.def12 n).mp hn)

private theorem rc {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  XREAL_0.real_isComplex hx

private theorem re {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  XXREAL_0.real_isExtReal hx

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := nat_isReal zero_isNatural
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := nat_isReal one_isNatural
private theorem zero_isComplex : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) := rc zero_isReal
private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) := rc one_isReal

private theorem rel_eq_empty_of_dom_empty {R : TarskiSet.{u}} (hR : RELAT_1.isRelation R)
    (hdom : RELAT_1.dom R = ∅) : R = ∅ := by
  apply TARSKI.th1; intro z; constructor
  · intro hz
    obtain ⟨x, y, rfl⟩ := hR z hz
    exact ((XBOOLE_0.empty_iff x).mp (hdom ▸ (RELAT_1.dom_iff R x).mpr ⟨y, hz⟩)).elim
  · intro hz; exact ((XBOOLE_0.empty_iff z).mp hz).elim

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
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (re ha) (re hb) h1 h2

private theorem lt_of_lt_of_le_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hbc : b ≤ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc hab.1 hbc, fun h => hab.2 (le_antisymm_r ha hb hab.1 (h ▸ hbc))⟩

private theorem lt_of_le_of_lt_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc hab hbc.1, fun h => hbc.2 (le_antisymm_r hb hc hbc.1 (h ▸ hab))⟩

private theorem neg_zero_c : XCMPLX_0.neg (∅ : TarskiSet.{u}) = ∅ := by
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

private theorem add_comm_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    a +ᶜ b = b +ᶜ a :=
  XCMPLX_0.add_comm (rc ha) (rc hb)

private theorem add_assoc_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    (a +ᶜ b) +ᶜ c = a +ᶜ (b +ᶜ c) :=
  (XCMPLX_1.th1 (rc ha) (rc hb) (rc hc)).symm

private theorem add_sub_c {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a +ᶜ b) -ᶜ b = a :=
  (XCMPLX_1.th26 (rc ha) (rc hb)).symm

private theorem add_sub_left_c {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a +ᶜ b) -ᶜ a = b := by
  rw [add_comm_r ha hb]; exact add_sub_c hb ha

private theorem sub_add_c {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a -ᶜ b) +ᶜ b = a :=
  (XCMPLX_1.th27 (rc ha) (rc hb)).symm

private theorem nat_ge_one_of_ne_zero {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hne : n ≠ ∅) :
    FUNCT_3.one ≤ᵉ n := by
  rcases NAT_1.th6 hn with h0 | ⟨k, hk, rfl⟩
  · exact (hne h0).elim
  · rw [add_comm_r (nat_isReal hk) one_isReal]; exact NAT_1.th11 one_isNatural hk

private theorem nat_lt_iff_add_one_le {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    a <ᵉ b ↔ a +ᶜ FUNCT_3.one ≤ᵉ b := by
  constructor
  · intro hlt
    obtain ⟨d, hdN, hd_eq⟩ := NAT_1.th10 ha hb hlt.1
    have hd_ne0 : d ≠ ∅ := fun h0 => hlt.2 (by rw [hd_eq, h0, add_zero_r (nat_isReal ha)])
    have h1d := nat_ge_one_of_ne_zero hdN hd_ne0
    rw [hd_eq]
    exact XREAL_1.th7 (nat_isReal ha) (nat_isReal ha) one_isReal (nat_isReal hdN) (XXREAL_0.le_refl (re (nat_isReal ha))) h1d
  · intro hle
    exact lt_of_lt_of_le_r (nat_isReal ha) (nat_isReal (NAT_1.add_isNatural ha one_isNatural)) (nat_isReal hb)
      (XREAL_1.th29 one_isReal (nat_isReal ha) zero_lt_one) hle

private theorem dom_eq_seg {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    RELAT_1.dom f = FINSEQ_1.Seg (FINSEQ_1.len f) :=
  (FINSEQ_1.def3 hf).symm

private theorem mem_dom_iff {f k : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    k ∈ RELAT_1.dom f ↔ ORDINAL1.isNatural k ∧ FUNCT_3.one ≤ᵉ k ∧ k ≤ᵉ FINSEQ_1.len f := by
  rw [dom_eq_seg hf, FINSEQ_1.def1]
  exact ⟨fun ⟨h1, h2⟩ => ⟨(ORDINAL1.def12 k).mpr h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(ORDINAL1.def12 k).mp h1, h2⟩⟩

private theorem rev_len {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSEQ_1.len (FINSEQ_5.Rev f) = FINSEQ_1.len f :=
  FINSEQ_1.len_eq_of_dom (FINSEQ_5.rev_isFinSequence hf) (FINSEQ_1.len_isNatural hf)
    ((FINSEQ_5.th57 hf).1.symm.trans (dom_eq_seg hf))

private theorem rev_rev {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSEQ_5.Rev (FINSEQ_5.Rev f) = f := by
  have hrf := FINSEQ_5.rev_isFinSequence hf
  have hrrf := FINSEQ_5.rev_isFinSequence hrf
  refine FUNCT_1.th2 hrrf.1 hf.1 ((FINSEQ_5.th57 hrf).1.symm.trans (FINSEQ_5.th57 hf).1.symm) fun k hk => ?_
  have hk_rf : k ∈ RELAT_1.dom (FINSEQ_5.Rev f) := (FINSEQ_5.th57 hrf).1.symm ▸ hk
  have hk_f : k ∈ RELAT_1.dom f := (FINSEQ_5.th57 hf).1.symm ▸ hk_rf
  have hkN := ((mem_dom_iff hf).mp hk_f).1
  rw [FINSEQ_5.th58 hrf hk_rf, rev_len hf]
  have hj_f : (FINSEQ_1.len f -ᶜ k) +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
    rw [dom_eq_seg hf]; exact FINSEQ_5.th2 hkN (FINSEQ_1.len_isNatural hf) (dom_eq_seg hf ▸ hk_f)
  rw [FINSEQ_5.th58 hf hj_f]
  congr 1
  have hl := rc (nat_isReal (FINSEQ_1.len_isNatural hf))
  have hk_c := rc (nat_isReal hkN)
  have hsub : FINSEQ_1.len f -ᶜ ((FINSEQ_1.len f -ᶜ k) +ᶜ FUNCT_3.one) = k -ᶜ FUNCT_3.one := by
    rw [XCMPLX_1.th36 hl (XCMPLX_0.sub_isComplex hl hk_c) one_isComplex,
        XCMPLX_1.th37 hl hl hk_c, XCMPLX_1.th14 hl, zero_add_r (nat_isReal hkN)]
  rw [hsub, sub_add_c (nat_isReal hkN) one_isReal]

private theorem len_ne_zero_of_nonempty {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hne : f ≠ ∅) :
    FINSEQ_1.len f ≠ ∅ := by
  intro h0
  apply hne
  have hdom : RELAT_1.dom f = ∅ := by rw [dom_eq_seg hf, h0, FINSEQ_1.seg_zero]
  exact rel_eq_empty_of_dom_empty hf.1.1 hdom

private theorem len_gt_zero_iff_nonempty {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len f ↔ f ≠ ∅ := by
  constructor
  · intro hgt h0; rw [h0, FINSEQ_1.len_empty] at hgt; exact hgt.2 rfl
  · intro hne; exact ⟨NAT_1.th2 (FINSEQ_1.len_isNatural hf), fun h => len_ne_zero_of_nonempty hf hne h.symm⟩

private theorem len_ge_one_of_nonempty {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hne : f ≠ ∅) :
    FUNCT_3.one ≤ᵉ FINSEQ_1.len f :=
  nat_ge_one_of_ne_zero (FINSEQ_1.len_isNatural hf) (len_ne_zero_of_nonempty hf hne)

private theorem singleton_len (x : TarskiSet.{u}) :
    FINSEQ_1.len (FINSEQ_1.singletonSeq x) = FUNCT_3.one :=
  ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).1

private theorem singleton_apply (x : TarskiSet.{u}) :
    FUNCT_1.apply (FINSEQ_1.singletonSeq x) FUNCT_3.one = x :=
  ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2

private theorem num2_eq_two : (CARD_1.num2 : TarskiSet.{u}) = XCMPLX_1.two := by
  have h1 : (CARD_1.num1 : TarskiSet.{u}) = FUNCT_3.one := by
    apply TARSKI.th1; intro x
    show x ∈ ORDINAL1.succ (∅ : TarskiSet.{u}) ↔ x ∈ TARSKI.singleton (∅ : TarskiSet.{u})
    rw [ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    exact ⟨fun h => h.elim (fun h0 => ((XBOOLE_0.empty_iff x).mp h0).elim) id, Or.inr⟩
  show ORDINAL1.succ CARD_1.num1 = ORDINAL1.succ (FUNCT_3.one : TarskiSet.{u})
  rw [h1]

private theorem two_eq_one_add_one : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one :=
  NAT_1.th38 one_isNatural

private theorem two_isNatural : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) :=
  two_eq_one_add_one ▸ NAT_1.add_isNatural one_isNatural one_isNatural

private theorem pairSeq_len (x y : TarskiSet.{u}) :
    FINSEQ_1.len (FINSEQ_1.pairSeq x y) = XCMPLX_1.two :=
  ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x y)).mp rfl).1.trans num2_eq_two

private theorem pairSeq_fst (x y : TarskiSet.{u}) :
    FUNCT_1.apply (FINSEQ_1.pairSeq x y) FUNCT_3.one = x :=
  ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x y)).mp rfl).2.1

private theorem pairSeq_snd (x y : TarskiSet.{u}) :
    FUNCT_1.apply (FINSEQ_1.pairSeq x y) XCMPLX_1.two = y :=
  num2_eq_two ▸ ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x y)).mp rfl).2.2

private theorem cut_apply {f n k : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (_hn : ORDINAL1.isNatural n) (hk : k ∈ RELAT_1.dom (FINSEQ_1.cut f n)) :
    FUNCT_1.apply (FINSEQ_1.cut f n) k = FUNCT_1.apply f k := by
  have hdom : RELAT_1.dom (FINSEQ_1.cut f n) = RELAT_1.dom f ∩ FINSEQ_1.Seg n :=
    RELAT_1.th61 (R := f) (X := FINSEQ_1.Seg n)
  have hk_seg : k ∈ FINSEQ_1.Seg n := ((XBOOLE_0.def4 _ _ k).mp (hdom ▸ hk)).2
  exact FUNCT_1.th49 hf.1.2 hk_seg

private theorem union_idem (A : TarskiSet.{u}) : A ∪ A = A :=
  TARSKI.th1 fun x => ⟨fun h => ((XBOOLE_0.def3 A A x).mp h).elim id id, fun h => (XBOOLE_0.def3 A A x).mpr (Or.inl h)⟩

private theorem dom_empty_eq : RELAT_1.dom (∅ : TarskiSet.{u}) = ∅ :=
  TARSKI.th1 fun x => ⟨fun h => let ⟨_, hy⟩ := (RELAT_1.dom_iff ∅ x).mp h; ((XBOOLE_0.empty_iff _).mp hy).elim, fun h => ((XBOOLE_0.empty_iff x).mp h).elim⟩

private theorem rng_empty_eq : RELAT_1.rng (∅ : TarskiSet.{u}) = ∅ :=
  TARSKI.th1 fun x => ⟨fun h => let ⟨_, hy⟩ := (RELAT_1.rng_iff ∅ x).mp h; ((XBOOLE_0.empty_iff _).mp hy).elim, fun h => ((XBOOLE_0.empty_iff x).mp h).elim⟩

private theorem rel_union_isRelation {R Q : TarskiSet.{u}}
    (hR : RELAT_1.isRelation R) (hQ : RELAT_1.isRelation Q) :
    RELAT_1.isRelation (R ∪ Q) := fun z hz =>
  ((XBOOLE_0.def3 R Q z).mp hz).elim (hR z) (hQ z)

private theorem field_converse {R : TarskiSet.{u}} (_hR : RELAT_1.isRelation R) :
    RELAT_1.field (RELAT_1.converse R) = RELAT_1.field R := by
  have ⟨h1, h2⟩ := RELAT_1.th20 (R := R)
  rw [RELAT_1.field, RELAT_1.field, ← h1, ← h2, XBOOLE_0.union_comm]

private theorem field_union {R Q : TarskiSet.{u}}
    (_hR : RELAT_1.isRelation R) (_hQ : RELAT_1.isRelation Q) :
    RELAT_1.field (R ∪ Q) = RELAT_1.field R ∪ RELAT_1.field Q :=
  RELAT_1.th18 (P := R) (R := Q)

private theorem mem_converse_iff {R a b : TarskiSet.{u}} (_hR : RELAT_1.isRelation R) :
    TARSKI.pair a b ∈ RELAT_1.converse R ↔ TARSKI.pair b a ∈ R :=
  RELAT_1.def7 R a b

/-! ## Forgetting concatenation `p $^ q` (`Def1`, `Th1`–`Th5`, `PathCatenation`) -/

/-- `REWRITE1:def 1` — Forgetting concatenation `p $^ q`. -/
noncomputable def forgetConcat (p q : TarskiSet.{u}) : TarskiSet.{u} :=
  if p = ∅ ∨ q = ∅ then FINSEQ_1.concat p q
  else
    let i := FINSEQ_1.len p -ᶜ FUNCT_3.one
    FINSEQ_1.concat (FINSEQ_1.cut p i) q

theorem forgetConcat_isFinSequence {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) :
    FINSEQ_1.isFinSequence (forgetConcat p q) := by
  unfold forgetConcat
  by_cases h : p = ∅ ∨ q = ∅
  · rw [ite_eq_left h]; exact FINSEQ_1.concat_isFinSequence hp hq
  · rw [ite_eq_right h]
    have hpne : p ≠ ∅ := fun h0 => h (Or.inl h0)
    obtain ⟨i, hiN, hi_eq⟩ := NAT_1.th10 one_isNatural (FINSEQ_1.len_isNatural hp) (len_ge_one_of_nonempty hp hpne)
    have hsub : FINSEQ_1.len p -ᶜ FUNCT_3.one = i := by
      rw [hi_eq, add_sub_left_c one_isReal (nat_isReal hiN)]
    rw [hsub]
    exact FINSEQ_1.concat_isFinSequence (FINSEQ_1.cut_isFinSequence hp hiN) hq

theorem def1 {p q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (_hq : FINSEQ_1.isFinSequence q) :
    ((p = ∅ ∨ q = ∅) → forgetConcat p q = FINSEQ_1.concat p q) ∧
    (¬(p = ∅ ∨ q = ∅) → ∃ i r, ORDINAL1.isNatural i ∧ FINSEQ_1.isFinSequence r ∧
      FINSEQ_1.len p = i +ᶜ FUNCT_3.one ∧ r = FINSEQ_1.cut p i ∧
      forgetConcat p q = FINSEQ_1.concat r q) := by
  constructor
  · intro h; unfold forgetConcat; rw [ite_eq_left h]
  · intro h; unfold forgetConcat; rw [ite_eq_right h]
    have hpne : p ≠ ∅ := fun h0 => h (Or.inl h0)
    obtain ⟨i, hiN, hi_eq⟩ := NAT_1.th10 one_isNatural (FINSEQ_1.len_isNatural hp) (len_ge_one_of_nonempty hp hpne)
    have hsub : FINSEQ_1.len p -ᶜ FUNCT_3.one = i := by
      rw [hi_eq, add_sub_left_c one_isReal (nat_isReal hiN)]
    refine ⟨i, FINSEQ_1.cut p i, hiN, FINSEQ_1.cut_isFinSequence hp hiN,
      hi_eq.trans (add_comm_r one_isReal (nat_isReal hiN)), rfl, by rw [hsub]⟩

theorem def1_unique {p q it : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (h1 : (p = ∅ ∨ q = ∅) → it = FINSEQ_1.concat p q)
    (h2 : ¬(p = ∅ ∨ q = ∅) → ∃ i r, ORDINAL1.isNatural i ∧ FINSEQ_1.isFinSequence r ∧
      FINSEQ_1.len p = i +ᶜ FUNCT_3.one ∧ r = FINSEQ_1.cut p i ∧ it = FINSEQ_1.concat r q) :
    it = forgetConcat p q := by
  by_cases h : p = ∅ ∨ q = ∅
  · rw [h1 h, (def1 hp hq).1 h]
  · obtain ⟨i1, r1, hi1, _, hlen1, hr1, hit1⟩ := h2 h
    obtain ⟨i2, r2, hi2, _, hlen2, hr2, hit2⟩ := (def1 hp hq).2 h
    have hi : i1 = i2 := by
      have heq := congrArg (fun z => z -ᶜ FUNCT_3.one) (hlen1.symm.trans hlen2)
      rwa [add_sub_c (nat_isReal hi1) one_isReal, add_sub_c (nat_isReal hi2) one_isReal] at heq
    rw [hit1, hit2, hr1, hr2, hi]

/-- `REWRITE1:1` — `{} $^ p = p ∧ p $^ {} = p`. -/
theorem th1 {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    forgetConcat ∅ p = p ∧ forgetConcat p ∅ = p := by
  constructor
  · rw [(def1 FINSEQ_1.empty_isFinSequence hp).1 (Or.inl rfl), (FINSEQ_1.th34 hp).2]
  · rw [(def1 hp FINSEQ_1.empty_isFinSequence).1 (Or.inr rfl), (FINSEQ_1.th34 hp).1]

/-- `REWRITE1:2` (`Th2`) — `q ≠ {} → (p ^ <*x*>) $^ q = p ^ q`. -/
theorem th2 {p q x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hqne : q ≠ ∅) :
    forgetConcat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)) q = FINSEQ_1.concat p q := by
  have hpx := FINSEQ_1.concat_isFinSequence hp (FINSEQ_1.singletonSeq_isFinSequence x)
  have hlen : FINSEQ_1.len (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)) = FINSEQ_1.len p +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hp (FINSEQ_1.singletonSeq_isFinSequence x), singleton_len]
  have hpx_ne : FINSEQ_1.concat p (FINSEQ_1.singletonSeq x) ≠ ∅ := by
    intro h0
    have h1 : FINSEQ_1.len p +ᶜ FUNCT_3.one = ∅ := by rw [← hlen, h0, FINSEQ_1.len_empty]
    have hpos : (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len p +ᶜ FUNCT_3.one :=
      lt_of_lt_of_le_r zero_isReal one_isReal
        (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp) one_isNatural))
        zero_lt_one (NAT_1.th11 one_isNatural (FINSEQ_1.len_isNatural hp) |> fun h =>
          (add_comm_r one_isReal (nat_isReal (FINSEQ_1.len_isNatural hp))) ▸ h)
    exact hpos.2 h1.symm
  have hnot : ¬(FINSEQ_1.concat p (FINSEQ_1.singletonSeq x) = ∅ ∨ q = ∅) := fun h => h.elim hpx_ne hqne
  have hcut : FINSEQ_1.cut (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)) (FINSEQ_1.len p) = p := by
    apply FINSEQ_1.th13 (FINSEQ_1.cut_isFinSequence hpx (FINSEQ_1.len_isNatural hp)) hp
    · rw [dom_eq_seg (FINSEQ_1.cut_isFinSequence hpx (FINSEQ_1.len_isNatural hp)),
          FINSEQ_1.th59 hpx (FINSEQ_1.len_isNatural hp) (hlen ▸ NAT_1.th11 (FINSEQ_1.len_isNatural hp) one_isNatural),
          dom_eq_seg hp]
    · intro k _ hk
      rw [cut_apply hpx (FINSEQ_1.len_isNatural hp) hk]
      have hkp : k ∈ RELAT_1.dom p := by
        rw [dom_eq_seg (FINSEQ_1.cut_isFinSequence hpx (FINSEQ_1.len_isNatural hp)),
            FINSEQ_1.th59 hpx (FINSEQ_1.len_isNatural hp) (hlen ▸ NAT_1.th11 (FINSEQ_1.len_isNatural hp) one_isNatural)] at hk
        exact (dom_eq_seg hp).symm ▸ hk
      exact (FINSEQ_1.def7 hp (FINSEQ_1.singletonSeq_isFinSequence x)).2.1 k hkp
  exact (def1_unique hpx hq (fun h => (hnot h).elim) (fun _ =>
    ⟨FINSEQ_1.len p, p, FINSEQ_1.len_isNatural hp, hp, hlen, hcut.symm, rfl⟩)).symm

/-- `REWRITE1:3` — `(p ^ <*x*>) $^ (<*y*> ^ q) = p ^ <*y*> ^ q`. -/
theorem th3 {p q x y : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q) :
    forgetConcat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)) (FINSEQ_1.concat (FINSEQ_1.singletonSeq y) q) =
    FINSEQ_1.concat (FINSEQ_1.concat p (FINSEQ_1.singletonSeq y)) q := by
  have hyq := FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence y) hq
  have hyq_ne : FINSEQ_1.concat (FINSEQ_1.singletonSeq y) q ≠ ∅ := by
    intro h0
    have hlen : FUNCT_3.one +ᶜ FINSEQ_1.len q = ∅ := by
      rw [← singleton_len y, ← FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence y) hq, h0, FINSEQ_1.len_empty]
    have hpos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one +ᶜ FINSEQ_1.len q :=
      lt_of_lt_of_le_r (zero_isReal) (one_isReal)
        (nat_isReal (NAT_1.add_isNatural one_isNatural (FINSEQ_1.len_isNatural hq)))
        zero_lt_one (NAT_1.th11 one_isNatural (FINSEQ_1.len_isNatural hq))
    exact hpos.2 hlen.symm
  rw [th2 hp hyq hyq_ne, FINSEQ_1.th32 hp (FINSEQ_1.singletonSeq_isFinSequence y) hq]

/-- `REWRITE1:4` — `q ≠ {} → <*x*> $^ q = q`. -/
theorem th4 {q x : TarskiSet.{u}} (hq : FINSEQ_1.isFinSequence q) (hqne : q ≠ ∅) :
    forgetConcat (FINSEQ_1.singletonSeq x) q = q := by
  have h := th2 FINSEQ_1.empty_isFinSequence hq hqne (x := x)
  rwa [(FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence x)).2, (FINSEQ_1.th34 hq).2] at h

/-- `REWRITE1:5` — `p ≠ {} → ∃ x q, p = <*x*> ^ q ∧ len p = len q + 1`. -/
theorem th5 {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hpne : p ≠ ∅) :
    ∃ x q, FINSEQ_1.isFinSequence q ∧
      p = FINSEQ_1.concat (FINSEQ_1.singletonSeq x) q ∧
      FINSEQ_1.len p = FINSEQ_1.len q +ᶜ FUNCT_3.one := by
  have hrev := FINSEQ_5.rev_isFinSequence hp
  obtain ⟨k, hkN, hlen_eq⟩ := NAT_1.th10 one_isNatural (FINSEQ_1.len_isNatural hp) (len_ge_one_of_nonempty hp hpne)
  have hlen_rev : FINSEQ_1.len (FINSEQ_5.Rev p) = k +ᶜ FUNCT_3.one := by
    rw [rev_len hp, hlen_eq, add_comm_r one_isReal (nat_isReal hkN)]
  have hsplit := FINSEQ_5.th21 hrev hkN hlen_rev.symm
  let x := PARTFUN1.apply_at (FINSEQ_5.Rev p) (FINSEQ_1.len (FINSEQ_5.Rev p))
  let q := FINSEQ_5.Rev (FINSEQ_1.cut (FINSEQ_5.Rev p) k)
  have hcut := FINSEQ_1.cut_isFinSequence hrev hkN
  have hq : FINSEQ_1.isFinSequence q := FINSEQ_5.rev_isFinSequence hcut
  have hp_eq : p = FINSEQ_1.concat (FINSEQ_1.singletonSeq x) q := by
    have hrr := congrArg FINSEQ_5.Rev hsplit
    rw [rev_rev hp, FINSEQ_5.th63 hcut] at hrr
    exact hrr
  have hlen_q : FINSEQ_1.len q = k := by
    rw [rev_len hcut, FINSEQ_1.th59 hrev hkN (hlen_rev ▸ NAT_1.th11 hkN one_isNatural)]
  refine ⟨x, q, hq, hp_eq, ?_⟩
  rw [hlen_q, hlen_eq, add_comm_r one_isReal (nat_isReal hkN)]

/-- Helper: length and indexing of `p $^ q` when both `p ≠ ∅` and `q ≠ ∅`. -/
private theorem forgetConcat_props {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hpne : p ≠ ∅) (hqne : q ≠ ∅) :
    ∃ k, ORDINAL1.isNatural k ∧
      FINSEQ_1.len p = k +ᶜ FUNCT_3.one ∧
      forgetConcat p q = FINSEQ_1.concat (FINSEQ_1.cut p k) q ∧
      FINSEQ_1.len (forgetConcat p q) = k +ᶜ FINSEQ_1.len q ∧
      FINSEQ_1.len (FINSEQ_1.cut p k) = k := by
  have hnot : ¬(p = ∅ ∨ q = ∅) := fun h => h.elim hpne hqne
  obtain ⟨k, r, hkN, _, hlen, rfl, hfc⟩ := (def1 hp hq).2 hnot
  have hcut_len : FINSEQ_1.len (FINSEQ_1.cut p k) = k :=
    FINSEQ_1.th59 hp hkN (hlen ▸ NAT_1.th11 hkN one_isNatural)
  refine ⟨k, hkN, hlen, hfc, ?_, hcut_len⟩
  rw [hfc, FINSEQ_1.th22 (FINSEQ_1.cut_isFinSequence hp hkN) hq, hcut_len]

/-- `REWRITE1:sch 1` (`PathCatenation`). -/
theorem sch1_PathCatenation {P : TarskiSet.{u} → TarskiSet.{u} → Prop} {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hP_p : ∀ i, ORDINAL1.isNatural i → i ∈ RELAT_1.dom p → i +ᶜ FUNCT_3.one ∈ RELAT_1.dom p →
      P (FUNCT_1.apply p i) (FUNCT_1.apply p (i +ᶜ FUNCT_3.one)))
    (hP_q : ∀ i, ORDINAL1.isNatural i → i ∈ RELAT_1.dom q → i +ᶜ FUNCT_3.one ∈ RELAT_1.dom q →
      P (FUNCT_1.apply q i) (FUNCT_1.apply q (i +ᶜ FUNCT_3.one)))
    (hjoin : (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len p → (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len q →
      FUNCT_1.apply p (FINSEQ_1.len p) = FUNCT_1.apply q FUNCT_3.one) :
    ∀ i, ORDINAL1.isNatural i →
      i ∈ RELAT_1.dom (forgetConcat p q) → i +ᶜ FUNCT_3.one ∈ RELAT_1.dom (forgetConcat p q) →
      ∀ x y, x = FUNCT_1.apply (forgetConcat p q) i →
        y = FUNCT_1.apply (forgetConcat p q) (i +ᶜ FUNCT_3.one) → P x y := by
  intro i hiN hi hi1 x y rfl rfl
  by_cases hp0 : p = ∅
  · rw [hp0, (th1 hq).1] at hi hi1 ⊢; exact hP_q i hiN hi hi1
  · by_cases hq0 : q = ∅
    · rw [hq0, (th1 hp).2] at hi hi1 ⊢; exact hP_p i hiN hi hi1
    · obtain ⟨k, hkN, hlen_p, hfc, hlen_fc, hcut_len⟩ := forgetConcat_props hp hq hp0 hq0
      have hcut := FINSEQ_1.cut_isFinSequence hp hkN
      have hfc_fs := forgetConcat_isFinSequence hp hq
      have ⟨_, h1i, hile⟩ := (mem_dom_iff hfc_fs).mp hi
      have ⟨_, _, hi1le⟩ := (mem_dom_iff hfc_fs).mp hi1
      rw [hlen_fc] at hile hi1le
      by_cases hle_k : i +ᶜ FUNCT_3.one ≤ᵉ k
      · have hik : i ≤ᵉ k := le_trans_r ((nat_isReal hiN)) (nat_isReal (NAT_1.add_isNatural hiN one_isNatural)) (nat_isReal hkN)
          (NAT_1.th11 hiN one_isNatural) hle_k
        have hi_cut : i ∈ RELAT_1.dom (FINSEQ_1.cut p k) := (mem_dom_iff hcut).mpr ⟨hiN, h1i, hcut_len.symm ▸ hik⟩
        have hi1_cut : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.cut p k) :=
          (mem_dom_iff hcut).mpr ⟨NAT_1.add_isNatural hiN one_isNatural,
            le_trans_r (one_isReal) ((nat_isReal hiN)) (nat_isReal (NAT_1.add_isNatural hiN one_isNatural)) h1i (NAT_1.th11 hiN one_isNatural),
            hcut_len.symm ▸ hle_k⟩
        rw [hfc, (FINSEQ_1.def7 hcut hq).2.1 i hi_cut, (FINSEQ_1.def7 hcut hq).2.1 (i +ᶜ FUNCT_3.one) hi1_cut,
            cut_apply hp hkN hi_cut, cut_apply hp hkN hi1_cut]
        have hi_p : i ∈ RELAT_1.dom p := (mem_dom_iff hp).mpr ⟨hiN, h1i, hlen_p ▸ le_trans_r ((nat_isReal hiN)) (nat_isReal hkN) (nat_isReal (NAT_1.add_isNatural hkN one_isNatural)) hik (NAT_1.th11 hkN one_isNatural)⟩
        have hi1_p : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := (mem_dom_iff hp).mpr ⟨NAT_1.add_isNatural hiN one_isNatural,
          le_trans_r (one_isReal) ((nat_isReal hiN)) (nat_isReal (NAT_1.add_isNatural hiN one_isNatural)) h1i (NAT_1.th11 hiN one_isNatural),
          hlen_p ▸ le_trans_r ((nat_isReal (NAT_1.add_isNatural hiN one_isNatural))) (nat_isReal hkN) (nat_isReal (NAT_1.add_isNatural hkN one_isNatural)) hle_k (NAT_1.th11 hkN one_isNatural)⟩
        exact hP_p i hiN hi_p hi1_p
      · by_cases hik : i = k
        · have hi_cut : i ∈ RELAT_1.dom (FINSEQ_1.cut p k) := (mem_dom_iff hcut).mpr ⟨hiN, h1i, hcut_len.symm ▸ (hik.symm ▸ XXREAL_0.le_refl (re (nat_isReal hkN)))⟩
          have h1q : FUNCT_3.one ∈ RELAT_1.dom q := (mem_dom_iff hq).mpr ⟨one_isNatural, XXREAL_0.le_refl (re one_isReal), len_ge_one_of_nonempty hq hq0⟩
          have hi1_eq : i +ᶜ FUNCT_3.one = FINSEQ_1.len (FINSEQ_1.cut p k) +ᶜ FUNCT_3.one := by rw [hik, hcut_len]
          rw [hfc, (FINSEQ_1.def7 hcut hq).2.1 i hi_cut, cut_apply hp hkN hi_cut, hi1_eq,
              (FINSEQ_1.def7 hcut hq).2.2 FUNCT_3.one h1q,
              ← hjoin ((len_gt_zero_iff_nonempty hp).mpr hp0) ((len_gt_zero_iff_nonempty hq).mpr hq0),
              hlen_p, ← hik]
          have hi_p : i ∈ RELAT_1.dom p := (mem_dom_iff hp).mpr ⟨hiN, h1i, hlen_p ▸ hik.symm ▸ NAT_1.th11 hkN one_isNatural⟩
          have hi1_p : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := (mem_dom_iff hp).mpr ⟨NAT_1.add_isNatural hiN one_isNatural,
            le_trans_r (one_isReal) ((nat_isReal hiN)) (nat_isReal (NAT_1.add_isNatural hiN one_isNatural)) h1i (NAT_1.th11 hiN one_isNatural),
            hlen_p ▸ hik.symm ▸ XXREAL_0.le_refl (re (nat_isReal (NAT_1.add_isNatural hkN one_isNatural)))⟩
          exact hP_p i hiN hi_p hi1_p
        · have hk_le_i : k ≤ᵉ i := by
            rcases XXREAL_0.le_connected (re (nat_isReal hkN)) (re (nat_isReal hiN)) with h | h
            · exact h
            · exact absurd ((nat_lt_iff_add_one_le hiN hkN).mp ⟨h, hik⟩) hle_k
          obtain ⟨m, hmN, hm_eq⟩ := NAT_1.th10 hkN hiN hk_le_i
          have hm_ne0 : m ≠ ∅ := fun h0 => hik (by rw [hm_eq, h0, add_zero_r (nat_isReal hkN)])
          have h1m := nat_ge_one_of_ne_zero hmN hm_ne0
          have hm1_le : m +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len q := by
            have h := (XREAL_1.th9 (nat_isReal (NAT_1.add_isNatural hiN one_isNatural))
              (nat_isReal (NAT_1.add_isNatural hkN (FINSEQ_1.len_isNatural hq))) (nat_isReal hkN)).mp hi1le
            rwa [hm_eq, add_assoc_r (nat_isReal hkN) (nat_isReal hmN) one_isReal,
                 add_sub_left_c (nat_isReal hkN) (nat_isReal (NAT_1.add_isNatural hmN one_isNatural)),
                 add_sub_left_c (nat_isReal hkN) (nat_isReal (FINSEQ_1.len_isNatural hq))] at h
          have hm_le : m ≤ᵉ FINSEQ_1.len q :=
            le_trans_r ((nat_isReal hmN)) (nat_isReal (NAT_1.add_isNatural hmN one_isNatural)) (nat_isReal (FINSEQ_1.len_isNatural hq))
              (NAT_1.th11 hmN one_isNatural) hm1_le
          have hm_dom : m ∈ RELAT_1.dom q := (mem_dom_iff hq).mpr ⟨hmN, h1m, hm_le⟩
          have hm1_dom : m +ᶜ FUNCT_3.one ∈ RELAT_1.dom q :=
            (mem_dom_iff hq).mpr ⟨NAT_1.add_isNatural hmN one_isNatural,
              le_trans_r (one_isReal) ((nat_isReal hmN)) (nat_isReal (NAT_1.add_isNatural hmN one_isNatural)) h1m (NAT_1.th11 hmN one_isNatural),
              hm1_le⟩
          have hi_eq : i = FINSEQ_1.len (FINSEQ_1.cut p k) +ᶜ m := by rw [hcut_len, hm_eq]
          have hi1_eq : i +ᶜ FUNCT_3.one = FINSEQ_1.len (FINSEQ_1.cut p k) +ᶜ (m +ᶜ FUNCT_3.one) := by
            rw [hcut_len, hm_eq, add_assoc_r (nat_isReal hkN) (nat_isReal hmN) one_isReal]
          rw [hfc, hi1_eq, hi_eq, (FINSEQ_1.def7 hcut hq).2.2 m hm_dom, (FINSEQ_1.def7 hcut hq).2.2 (m +ᶜ FUNCT_3.one) hm1_dom]
          exact hP_q m hmN hm_dom hm1_dom

/-! ## Reduction sequences (`Def2`, `Th6`–`Th10`) -/

/-- `REWRITE1:def 2` — `p` is a `RedSequence of R`. -/
def isRedSequence (R p : TarskiSet.{u}) : Prop :=
  FINSEQ_1.isFinSequence p ∧
  (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len p ∧
  ∀ i, ORDINAL1.isNatural i → i ∈ RELAT_1.dom p → i +ᶜ FUNCT_3.one ∈ RELAT_1.dom p →
    TARSKI.pair (FUNCT_1.apply p i) (FUNCT_1.apply p (i +ᶜ FUNCT_3.one)) ∈ R

/-- Registration (`REWRITE1` L276): every `RedSequence of R` is non-empty. -/
theorem isRedSequence_nonempty {R p : TarskiSet.{u}} (hp : isRedSequence R p) : p ≠ ∅ :=
  (len_gt_zero_iff_nonempty hp.1).mp hp.2.1

/-- `REWRITE1:6` (`Th6`) — `<*a*> is RedSequence of R`. -/
theorem th6 (R a : TarskiSet.{u}) : isRedSequence R (FINSEQ_1.singletonSeq a) := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence a
  refine ⟨hs, by rw [singleton_len]; exact zero_lt_one, fun i hiN hi hi1 => ?_⟩
  have ⟨_, h1i, _⟩ := (mem_dom_iff hs).mp hi
  have ⟨_, _, hi1le⟩ := (mem_dom_iff hs).mp hi1
  rw [singleton_len] at hi1le
  have hlt : FUNCT_3.one <ᵉ i +ᶜ FUNCT_3.one :=
    lt_of_le_of_lt_r (one_isReal) ((nat_isReal hiN)) (nat_isReal (NAT_1.add_isNatural hiN one_isNatural))
      h1i (XREAL_1.th29 one_isReal (nat_isReal hiN) zero_lt_one)
  exact (hlt.2 (le_antisymm_r one_isReal (nat_isReal (NAT_1.add_isNatural hiN one_isNatural)) hlt.1 hi1le)).elim

/-- Existence of `RedSequence of R` (`Def2` existence). -/
theorem isRedSequence_exists (R : TarskiSet.{u}) : ∃ p, isRedSequence R p :=
  ⟨FINSEQ_1.singletonSeq ∅, th6 R ∅⟩

/-- `REWRITE1:7` (`Th7`) — `[a, b] ∈ R → <*a, b*> is RedSequence of R`. -/
theorem th7 {R a b : TarskiSet.{u}} (hab : TARSKI.pair a b ∈ R) :
    isRedSequence R (FINSEQ_1.pairSeq a b) := by
  have hp := FINSEQ_1.pairSeq_isFinSequence a b
  have hlen : FINSEQ_1.len (FINSEQ_1.pairSeq a b) = XCMPLX_1.two := pairSeq_len a b
  have hpos : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two :=
    lt_of_lt_of_le_r (zero_isReal) (one_isReal) (nat_isReal two_isNatural)
      zero_lt_one (two_eq_one_add_one ▸ NAT_1.th11 one_isNatural one_isNatural)
  refine ⟨hp, hlen ▸ hpos, fun i hiN hi hi1 => ?_⟩
  have ⟨_, h1i, _⟩ := (mem_dom_iff hp).mp hi
  have ⟨_, _, hi1le⟩ := (mem_dom_iff hp).mp hi1
  rw [hlen, two_eq_one_add_one] at hi1le
  have hi_le1 : i ≤ᵉ FUNCT_3.one := by
    have h := (XREAL_1.th9 (nat_isReal (NAT_1.add_isNatural hiN one_isNatural)) (nat_isReal (NAT_1.add_isNatural one_isNatural one_isNatural)) one_isReal).mp hi1le
    rwa [add_sub_c (nat_isReal hiN) one_isReal, add_sub_c one_isReal one_isReal] at h
  have hi_eq1 : i = FUNCT_3.one := le_antisymm_r (nat_isReal hiN) one_isReal hi_le1 h1i
  rw [hi_eq1, ← two_eq_one_add_one, pairSeq_fst, pairSeq_snd]
  exact hab

/-- `REWRITE1:8` (`Th8`) — `p.(len p) = q.1 → p $^ q is RedSequence of R`. -/
theorem th8 {R p q : TarskiSet.{u}} (hp : isRedSequence R p) (hq : isRedSequence R q)
    (hjoin : FUNCT_1.apply p (FINSEQ_1.len p) = FUNCT_1.apply q FUNCT_3.one) :
    isRedSequence R (forgetConcat p q) := by
  have hpne := isRedSequence_nonempty hp
  have hqne := isRedSequence_nonempty hq
  obtain ⟨k, hkN, _, _, hlen_fc, _⟩ := forgetConcat_props hp.1 hq.1 hpne hqne
  have hfc_pos : (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len (forgetConcat p q) := by
    rw [hlen_fc]
    exact lt_of_lt_of_le_r (zero_isReal) ((nat_isReal (FINSEQ_1.len_isNatural hq.1)))
      (nat_isReal (NAT_1.add_isNatural hkN (FINSEQ_1.len_isNatural hq.1)))
      hq.2.1 ((add_comm_r (nat_isReal (FINSEQ_1.len_isNatural hq.1)) (nat_isReal hkN)) ▸ NAT_1.th11 (FINSEQ_1.len_isNatural hq.1) hkN)
  refine ⟨forgetConcat_isFinSequence hp.1 hq.1, hfc_pos, fun i hiN hi hi1 => ?_⟩
  exact sch1_PathCatenation (P := fun x y => TARSKI.pair x y ∈ R) hp.1 hq.1 hp.2.2 hq.2.2
    (fun _ _ => hjoin) i hiN hi hi1 _ _ rfl rfl

/-- `REWRITE1:9` (`Th9`) — `p is RedSequence of R → Rev p is RedSequence of R~`. -/
theorem th9 {R p : TarskiSet.{u}} (hR : RELAT_1.isRelation R) (hp : isRedSequence R p) :
    isRedSequence (RELAT_1.converse R) (FINSEQ_5.Rev p) := by
  have hrev := FINSEQ_5.rev_isFinSequence hp.1
  have hlen : FINSEQ_1.len (FINSEQ_5.Rev p) = FINSEQ_1.len p := rev_len hp.1
  refine ⟨hrev, hlen ▸ hp.2.1, fun i hiN hi hi1 => ?_⟩
  have hi_p : i ∈ RELAT_1.dom p := by rw [dom_eq_seg hp.1, ← hlen, ← dom_eq_seg hrev]; exact hi
  have hi1_p : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := by rw [dom_eq_seg hp.1, ← hlen, ← dom_eq_seg hrev]; exact hi1
  rw [FINSEQ_5.th58 hp.1 hi_p, FINSEQ_5.th58 hp.1 hi1_p, mem_converse_iff hR]
  let j := FINSEQ_1.len p -ᶜ (i +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one
  have hj_dom : j ∈ RELAT_1.dom p := by
    rw [dom_eq_seg hp.1]
    exact FINSEQ_5.th2 (NAT_1.add_isNatural hiN one_isNatural) (FINSEQ_1.len_isNatural hp.1) (dom_eq_seg hp.1 ▸ hi1_p)
  have hjN := ((mem_dom_iff hp.1).mp hj_dom).1
  have hj1_eq : j +ᶜ FUNCT_3.one = (FINSEQ_1.len p -ᶜ i) +ᶜ FUNCT_3.one := by
    have hlp := nat_isReal (FINSEQ_1.len_isNatural hp.1)
    have hir := nat_isReal hiN
    show ((FINSEQ_1.len p -ᶜ (i +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = (FINSEQ_1.len p -ᶜ i) +ᶜ FUNCT_3.one
    have hsub : (FINSEQ_1.len p -ᶜ (i +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one = FINSEQ_1.len p -ᶜ i := by
      rw [XCMPLX_1.th36 (XREAL_0.real_isComplex hlp) (XREAL_0.real_isComplex hir) one_isComplex,
          sub_add_c (XREAL_0.sub_isReal hlp hir) one_isReal]
    rw [hsub]
  have hj1_dom : j +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := by
    rw [hj1_eq, dom_eq_seg hp.1]
    exact FINSEQ_5.th2 hiN (FINSEQ_1.len_isNatural hp.1) (dom_eq_seg hp.1 ▸ hi_p)
  rw [← hj1_eq]
  exact hp.2.2 j hjN hj_dom hj1_dom

/-- `REWRITE1:10` (`Th10`) — `R ⊆ Q → p is RedSequence of R → p is RedSequence of Q`. -/
theorem th10 {R Q p : TarskiSet.{u}} (hRQ : R ⊆ Q) (hp : isRedSequence R p) :
    isRedSequence Q p :=
  ⟨hp.1, hp.2.1, fun i hiN hi hi1 => hRQ _ (hp.2.2 i hiN hi hi1)⟩

/-! ## Reducibility and Convertibility (`Def3`, `Def4`, `Th11`–`Th32`) -/

/-- `REWRITE1:def 3` — `R reduces a, b`. -/
def reduces (R a b : TarskiSet.{u}) : Prop :=
  ∃ p, isRedSequence R p ∧ FUNCT_1.apply p FUNCT_3.one = a ∧ FUNCT_1.apply p (FINSEQ_1.len p) = b

/-- `REWRITE1:def 4` — `a, b are_convertible_wrt R`. -/
def areConvertible (R a b : TarskiSet.{u}) : Prop :=
  reduces (R ∪ RELAT_1.converse R) a b

/-- `REWRITE1:11` (`Th11`). -/
theorem th11 (R a b : TarskiSet.{u}) :
    reduces R a b ↔
      ∃ p, FINSEQ_1.isFinSequence p ∧ (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len p ∧
        FUNCT_1.apply p FUNCT_3.one = a ∧ FUNCT_1.apply p (FINSEQ_1.len p) = b ∧
        ∀ i, ORDINAL1.isNatural i → i ∈ RELAT_1.dom p → i +ᶜ FUNCT_3.one ∈ RELAT_1.dom p →
          TARSKI.pair (FUNCT_1.apply p i) (FUNCT_1.apply p (i +ᶜ FUNCT_3.one)) ∈ R := by
  constructor
  · rintro ⟨p, ⟨h1, h2, h3⟩, ha, hb⟩; exact ⟨p, h1, h2, ha, hb, h3⟩
  · rintro ⟨p, h1, h2, ha, hb, h3⟩; exact ⟨p, ⟨h1, h2, h3⟩, ha, hb⟩

/-- `REWRITE1:12` (`Th12`) — `R reduces a, a`. -/
theorem th12 (R a : TarskiSet.{u}) : reduces R a a :=
  ⟨FINSEQ_1.singletonSeq a, th6 R a, singleton_apply a, by rw [singleton_len, singleton_apply]⟩

/-- `REWRITE1:13` (`Th13`) — `{} reduces a, b → a = b`. -/
theorem th13 {a b : TarskiSet.{u}} (h : reduces ∅ a b) : a = b := by
  obtain ⟨p, hp, ha, hb⟩ := h
  have h1 : FINSEQ_1.len p = FUNCT_3.one := by
    have hge1 := len_ge_one_of_nonempty hp.1 (isRedSequence_nonempty hp)
    rcases XXREAL_0.le_connected (re (nat_isReal (FINSEQ_1.len_isNatural hp.1))) (re one_isReal) with hle | hge
    · exact le_antisymm_r (nat_isReal (FINSEQ_1.len_isNatural hp.1)) one_isReal hle hge1
    · by_cases heq : FINSEQ_1.len p = FUNCT_3.one
      · exact heq
      · have hlt : FUNCT_3.one <ᵉ FINSEQ_1.len p := ⟨hge, fun h => heq h.symm⟩
        have h2le : FUNCT_3.one +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len p := (nat_lt_iff_add_one_le one_isNatural (FINSEQ_1.len_isNatural hp.1)).mp hlt
        have h1d : FUNCT_3.one ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨one_isNatural, XXREAL_0.le_refl (re one_isReal), hge1⟩
        have h2d : FUNCT_3.one +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨NAT_1.add_isNatural one_isNatural one_isNatural, NAT_1.th11 one_isNatural one_isNatural, h2le⟩
        exact ((XBOOLE_0.empty_iff _).mp (hp.2.2 FUNCT_3.one one_isNatural h1d h2d)).elim
  rw [← ha, ← hb, h1]

/-- `REWRITE1:14` (`Th14`) — `R reduces a, b → a ∉ field R → a = b`. -/
theorem th14 {R a b : TarskiSet.{u}} (h : reduces R a b) (ha : a ∉ RELAT_1.field R) : a = b := by
  obtain ⟨p, hp, hp1, hpl⟩ := h
  have h1 : FINSEQ_1.len p = FUNCT_3.one := by
    have hge1 := len_ge_one_of_nonempty hp.1 (isRedSequence_nonempty hp)
    by_cases heq : FINSEQ_1.len p = FUNCT_3.one
    · exact heq
    · have h2le : FUNCT_3.one +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len p :=
        (nat_lt_iff_add_one_le one_isNatural (FINSEQ_1.len_isNatural hp.1)).mp ⟨hge1, fun h => heq h.symm⟩
      have h1d : FUNCT_3.one ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨one_isNatural, XXREAL_0.le_refl (re one_isReal), hge1⟩
      have h2d : FUNCT_3.one +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨NAT_1.add_isNatural one_isNatural one_isNatural, NAT_1.th11 one_isNatural one_isNatural, h2le⟩
      have hmem := hp.2.2 FUNCT_3.one one_isNatural h1d h2d
      rw [hp1] at hmem
      exact (ha (RELAT_1.th15 hmem).1).elim
  rw [← hp1, ← hpl, h1]

/-- `REWRITE1:15` (`Th15`) — `[a, b] ∈ R → R reduces a, b`. -/
theorem th15 {R a b : TarskiSet.{u}} (hab : TARSKI.pair a b ∈ R) : reduces R a b :=
  ⟨FINSEQ_1.pairSeq a b, th7 hab, pairSeq_fst a b, by rw [pairSeq_len, pairSeq_snd]⟩

/-- `REWRITE1:16` (`Th16`) — `R reduces a, b → R reduces b, c → R reduces a, c`. -/
theorem th16 {R a b c : TarskiSet.{u}} (hab : reduces R a b) (hbc : reduces R b c) :
    reduces R a c := by
  obtain ⟨p, hp, hp1, hpl⟩ := hab
  obtain ⟨q, hq, hq1, hql⟩ := hbc
  have hjoin : FUNCT_1.apply p (FINSEQ_1.len p) = FUNCT_1.apply q FUNCT_3.one := hpl.trans hq1.symm
  have hpq := th8 hp hq hjoin
  obtain ⟨k, hkN, hlen_p, hfc, hlen_fc, hcut_len⟩ := forgetConcat_props hp.1 hq.1 (isRedSequence_nonempty hp) (isRedSequence_nonempty hq)
  have hcut := FINSEQ_1.cut_isFinSequence hp.1 hkN
  refine ⟨forgetConcat p q, hpq, ?_, ?_⟩
  · by_cases hk0 : k = ∅
    · have hlen1 : FINSEQ_1.len p = FUNCT_3.one := by rw [hlen_p, hk0, zero_add_r one_isReal]
      have hcut_empty : FINSEQ_1.cut p k = ∅ := by
        have hdom : RELAT_1.dom (FINSEQ_1.cut p k) = ∅ := by rw [dom_eq_seg hcut, hcut_len, hk0, FINSEQ_1.seg_zero]
        exact rel_eq_empty_of_dom_empty hcut.1.1 hdom
      rw [hfc, hcut_empty, (FINSEQ_1.th34 hq.1).2, hq1, ← hpl, hlen1, hp1]
    · have h1k := nat_ge_one_of_ne_zero hkN hk0
      have h1cut : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.cut p k) := (mem_dom_iff hcut).mpr ⟨one_isNatural, XXREAL_0.le_refl (re one_isReal), hcut_len.symm ▸ h1k⟩
      rw [hfc, (FINSEQ_1.def7 hcut hq.1).2.1 FUNCT_3.one h1cut, cut_apply hp.1 hkN h1cut, hp1]
  · have hqlen_dom : FINSEQ_1.len q ∈ RELAT_1.dom q :=
      (mem_dom_iff hq.1).mpr ⟨FINSEQ_1.len_isNatural hq.1, len_ge_one_of_nonempty hq.1 (isRedSequence_nonempty hq), XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hq.1)))⟩
    rw [hlen_fc, ← hcut_len, hfc, (FINSEQ_1.def7 hcut hq.1).2.2 (FINSEQ_1.len q) hqlen_dom, hql]

/-- `REWRITE1:17` (`Th17`) — Along a reduction sequence, `i ≤ j → R reduces p.i, p.j`. -/
theorem th17 {R p i j : TarskiSet.{u}} (hp : isRedSequence R p)
    (hiN : ORDINAL1.isNatural i) (hjN : ORDINAL1.isNatural j)
    (hi : i ∈ RELAT_1.dom p) (hj : j ∈ RELAT_1.dom p) (hij : i ≤ᵉ j) :
    reduces R (FUNCT_1.apply p i) (FUNCT_1.apply p j) := by
  obtain ⟨d, hdN, hd_eq⟩ := NAT_1.th10 hiN hjN hij
  have hall : ∀ n, ORDINAL1.isNatural n → i +ᶜ n ∈ RELAT_1.dom p →
      reduces R (FUNCT_1.apply p i) (FUNCT_1.apply p (i +ᶜ n)) := by
    refine NAT_1.sch_NatInd (fun n => i +ᶜ n ∈ RELAT_1.dom p → reduces R (FUNCT_1.apply p i) (FUNCT_1.apply p (i +ᶜ n))) ?_ ?_
    · intro _; rw [add_zero_r (nat_isReal hiN)]; exact th12 R _
    · intro k hk ih hk1_dom
      have ⟨_, h1i, _⟩ := (mem_dom_iff hp.1).mp hi
      have ⟨_, _, hk1_le⟩ := (mem_dom_iff hp.1).mp hk1_dom
      have hk_dom : i +ᶜ k ∈ RELAT_1.dom p := by
        refine (mem_dom_iff hp.1).mpr ⟨NAT_1.add_isNatural hiN hk,
          le_trans_r (one_isReal) ((nat_isReal hiN)) (nat_isReal (NAT_1.add_isNatural hiN hk)) h1i (NAT_1.th11 hiN hk),
          le_trans_r ((nat_isReal (NAT_1.add_isNatural hiN hk)))
            (nat_isReal (NAT_1.add_isNatural hiN (NAT_1.add_isNatural hk one_isNatural)))
            (nat_isReal (FINSEQ_1.len_isNatural hp.1))
            ((add_assoc_r (nat_isReal hiN) (nat_isReal hk) one_isReal) ▸ NAT_1.th11 (NAT_1.add_isNatural hiN hk) one_isNatural) hk1_le⟩
      have hstep : TARSKI.pair (FUNCT_1.apply p (i +ᶜ k)) (FUNCT_1.apply p ((i +ᶜ k) +ᶜ FUNCT_3.one)) ∈ R :=
        hp.2.2 (i +ᶜ k) (NAT_1.add_isNatural hiN hk) hk_dom ((add_assoc_r (nat_isReal hiN) (nat_isReal hk) one_isReal) ▸ hk1_dom)
      rw [← add_assoc_r (nat_isReal hiN) (nat_isReal hk) one_isReal]
      exact th16 (ih hk_dom) (th15 hstep)
  rw [hd_eq]; exact hall d hdN (hd_eq ▸ hj)

/-- `REWRITE1:18` (`Th18`) — `R reduces a, b → a ≠ b → a ∈ field R ∧ b ∈ field R`. -/
theorem th18 {R a b : TarskiSet.{u}} (h : reduces R a b) (hne : a ≠ b) :
    a ∈ RELAT_1.field R ∧ b ∈ RELAT_1.field R := by
  have ha : a ∈ RELAT_1.field R := Classical.byContradiction fun hna => hne (th14 h hna)
  obtain ⟨p, hp, hp1, hpl⟩ := h
  have hge1 := len_ge_one_of_nonempty hp.1 (isRedSequence_nonempty hp)
  have hne1 : FINSEQ_1.len p ≠ FUNCT_3.one := fun h1 => hne (by rw [← hp1, ← hpl, h1])
  have h2le : FUNCT_3.one +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len p :=
    (nat_lt_iff_add_one_le one_isNatural (FINSEQ_1.len_isNatural hp.1)).mp ⟨hge1, fun h => hne1 h.symm⟩
  obtain ⟨k, hkN, hk_eq⟩ := NAT_1.th10 one_isNatural (FINSEQ_1.len_isNatural hp.1) hge1
  have hk_ne0 : k ≠ ∅ := fun h0 => hne1 (by rw [hk_eq, h0, add_zero_r one_isReal])
  have h1k := nat_ge_one_of_ne_zero hkN hk_ne0
  have hk_eq' : FINSEQ_1.len p = k +ᶜ FUNCT_3.one := hk_eq.trans (add_comm_r one_isReal (nat_isReal hkN))
  have hk_dom : k ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨hkN, h1k, hk_eq' ▸ NAT_1.th11 hkN one_isNatural⟩
  have hk1_dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨NAT_1.add_isNatural hkN one_isNatural,
    le_trans_r (one_isReal) ((nat_isReal hkN)) (nat_isReal (NAT_1.add_isNatural hkN one_isNatural)) h1k (NAT_1.th11 hkN one_isNatural),
    hk_eq'.symm ▸ XXREAL_0.le_refl (re (nat_isReal (NAT_1.add_isNatural hkN one_isNatural)))⟩
  have hmem := hp.2.2 k hkN hk_dom hk1_dom
  rw [← hk_eq', hpl] at hmem
  exact ⟨ha, (RELAT_1.th15 hmem).2⟩

/-- `REWRITE1:19` — `R reduces a, b → (a ∈ field R ↔ b ∈ field R)`. -/
theorem th19 {R a b : TarskiSet.{u}} (h : reduces R a b) :
    a ∈ RELAT_1.field R ↔ b ∈ RELAT_1.field R := by
  by_cases heq : a = b
  · rw [heq]
  · have ⟨ha, hb⟩ := th18 h heq; exact ⟨fun _ => hb, fun _ => ha⟩

/-- `REWRITE1:20` (`Th20`) — `R reduces a, b ↔ a = b ∨ [a, b] ∈ R[*]`. -/
theorem th20 (R a b : TarskiSet.{u}) :
    reduces R a b ↔ a = b ∨ TARSKI.pair a b ∈ FINSEQ_1.transClosure R := by
  constructor
  · intro h
    by_cases heq : a = b
    · exact Or.inl heq
    · right
      have ⟨ha, hb⟩ := th18 h heq
      obtain ⟨p, hp, hp1, hpl⟩ := h
      refine ((FINSEQ_1.def16 R).2 a b).mpr ⟨ha, hb, p, hp.1, len_ge_one_of_nonempty hp.1 (isRedSequence_nonempty hp), hp1, hpl, fun i hiN h1i hilt => ?_⟩
      have hi1le : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len p := (nat_lt_iff_add_one_le hiN (FINSEQ_1.len_isNatural hp.1)).mp hilt
      have hid : i ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨hiN, h1i, hilt.1⟩
      have hi1d : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨NAT_1.add_isNatural hiN one_isNatural,
        le_trans_r (one_isReal) ((nat_isReal hiN)) (nat_isReal (NAT_1.add_isNatural hiN one_isNatural)) h1i (NAT_1.th11 hiN one_isNatural), hi1le⟩
      exact hp.2.2 i hiN hid hi1d
  · rintro (rfl | htc)
    · exact th12 R a
    · obtain ⟨_, _, p, hp, h1len, hp1, hpl, hstep⟩ := ((FINSEQ_1.def16 R).2 a b).mp htc
      refine ⟨p, ⟨hp, lt_of_lt_of_le_r (zero_isReal) (one_isReal) (nat_isReal (FINSEQ_1.len_isNatural hp)) zero_lt_one h1len, fun i hiN hi hi1 => ?_⟩, hp1, hpl⟩
      have ⟨_, h1i, _⟩ := (mem_dom_iff hp).mp hi
      have ⟨_, _, hi1le⟩ := (mem_dom_iff hp).mp hi1
      exact hstep i hiN h1i ((nat_lt_iff_add_one_le hiN (FINSEQ_1.len_isNatural hp)).mpr hi1le)

/-- `REWRITE1:21` (`Th21`) — `R reduces a, b ↔ R[*] reduces a, b`. -/
theorem th21 (R a b : TarskiSet.{u}) :
    reduces R a b ↔ reduces (FINSEQ_1.transClosure R) a b := by
  constructor
  · intro h
    rcases (th20 R a b).mp h with rfl | htc
    · exact th12 _ a
    · exact th15 htc
  · intro h
    obtain ⟨p, hp, hp1, hpl⟩ := h
    have hall : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len p →
        reduces R (FUNCT_1.apply p FUNCT_3.one) (FUNCT_1.apply p n) := by
      refine NAT_1.sch_NatInd (fun n => FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len p → reduces R (FUNCT_1.apply p FUNCT_3.one) (FUNCT_1.apply p n)) ?_ ?_
      · intro h10 _; exact (zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 h10)).elim
      · intro k hk ih _ hk1_le
        by_cases hk0 : k = ∅
        · rw [hk0, zero_add_r one_isReal]; exact th12 R _
        · have h1k := nat_ge_one_of_ne_zero hk hk0
          have hk_le : k ≤ᵉ FINSEQ_1.len p :=
            le_trans_r ((nat_isReal hk)) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) (nat_isReal (FINSEQ_1.len_isNatural hp.1))
              (NAT_1.th11 hk one_isNatural) hk1_le
          have hk_dom : k ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨hk, h1k, hk_le⟩
          have hk1_dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨NAT_1.add_isNatural hk one_isNatural,
            le_trans_r (one_isReal) ((nat_isReal hk)) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) h1k (NAT_1.th11 hk one_isNatural), hk1_le⟩
          have hstep := (th20 R _ _).mpr (Or.inr (hp.2.2 k hk hk_dom hk1_dom))
          exact th16 (ih h1k hk_le) hstep
    rw [← hp1, ← hpl]
    exact hall (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hp.1) (len_ge_one_of_nonempty hp.1 (isRedSequence_nonempty hp))
      (XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hp.1))))

/-- `REWRITE1:22` (`Th22`) — `R ⊆ Q → R reduces a, b → Q reduces a, b`. -/
theorem th22 {R Q a b : TarskiSet.{u}} (hRQ : R ⊆ Q) (h : reduces R a b) : reduces Q a b := by
  obtain ⟨p, hp, ha, hb⟩ := h
  exact ⟨p, th10 hRQ hp, ha, hb⟩

/-- `REWRITE1:23` — `R reduces a, b ↔ R ∪ id X reduces a, b`. -/
theorem th23 (R X a b : TarskiSet.{u}) :
    reduces R a b ↔ reduces (R ∪ RELAT_1.id X) a b := by
  constructor
  · exact th22 (XBOOLE_1.th7 (X := R) (Y := RELAT_1.id X))
  · intro h
    obtain ⟨p, hp, hp1, hpl⟩ := h
    have hall : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len p →
        reduces R (FUNCT_1.apply p FUNCT_3.one) (FUNCT_1.apply p n) := by
      refine NAT_1.sch_NatInd (fun n => FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len p → reduces R (FUNCT_1.apply p FUNCT_3.one) (FUNCT_1.apply p n)) ?_ ?_
      · intro h10 _; exact (zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 h10)).elim
      · intro k hk ih _ hk1_le
        by_cases hk0 : k = ∅
        · rw [hk0, zero_add_r one_isReal]; exact th12 R _
        · have h1k := nat_ge_one_of_ne_zero hk hk0
          have hk_le : k ≤ᵉ FINSEQ_1.len p :=
            le_trans_r ((nat_isReal hk)) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) (nat_isReal (FINSEQ_1.len_isNatural hp.1))
              (NAT_1.th11 hk one_isNatural) hk1_le
          have hk_dom : k ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨hk, h1k, hk_le⟩
          have hk1_dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨NAT_1.add_isNatural hk one_isNatural,
            le_trans_r (one_isReal) ((nat_isReal hk)) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) h1k (NAT_1.th11 hk one_isNatural), hk1_le⟩
          rcases (XBOOLE_0.def3 _ _ _).mp (hp.2.2 k hk hk_dom hk1_dom) with hR | hid
          · exact th16 (ih h1k hk_le) (th15 hR)
          · have heq := ((RELAT_1.def10 X _ _).mp hid).2
            rw [← heq]; exact ih h1k hk_le
    rw [← hp1, ← hpl]
    exact hall (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hp.1) (len_ge_one_of_nonempty hp.1 (isRedSequence_nonempty hp))
      (XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hp.1))))

/-- `REWRITE1:24` (`Th24`) — `R reduces a, b → R~ reduces b, a`. -/
theorem th24 {R a b : TarskiSet.{u}} (hR : RELAT_1.isRelation R) (h : reduces R a b) :
    reduces (RELAT_1.converse R) b a := by
  obtain ⟨p, hp, hp1, hpl⟩ := h
  refine ⟨FINSEQ_5.Rev p, th9 hR hp, ?_, ?_⟩
  · rw [← (FINSEQ_5.th62 hp.1).2, hpl]
  · rw [rev_len hp.1, ← (FINSEQ_5.th62 hp.1).1, hp1]

private theorem converse_union_symm {R : TarskiSet.{u}} (hR : RELAT_1.isRelation R) :
    RELAT_1.converse (R ∪ RELAT_1.converse R) = R ∪ RELAT_1.converse R := by
  have hconv := RELAT_1.converse_isRelation R
  have hun := rel_union_isRelation hR hconv
  apply TARSKI.th1; intro z
  constructor
  · intro hz
    obtain ⟨x, y, rfl⟩ := RELAT_1.converse_isRelation (R ∪ RELAT_1.converse R) z hz
    rcases (XBOOLE_0.def3 _ _ _).mp ((mem_converse_iff hun).mp hz) with h1 | h2
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((mem_converse_iff hR).mpr h1))
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((mem_converse_iff hR).mp h2))
  · intro hz
    obtain ⟨x, y, rfl⟩ := hun z hz
    rw [mem_converse_iff hun]
    rcases (XBOOLE_0.def3 _ _ _).mp hz with h1 | h2
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((mem_converse_iff hR).mpr h1))
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((mem_converse_iff hR).mp h2))

/-- `REWRITE1:25` (`Th25`) — `R reduces a, b → a, b are_convertible_wrt R ∧ b, a are_convertible_wrt R`. -/
theorem th25 {R a b : TarskiSet.{u}} (hR : RELAT_1.isRelation R) (h : reduces R a b) :
    areConvertible R a b ∧ areConvertible R b a :=
  ⟨th22 (XBOOLE_1.th7 (X := R) (Y := RELAT_1.converse R)) h,
   th22 (by rw [XBOOLE_0.union_comm]; exact XBOOLE_1.th7 (X := RELAT_1.converse R) (Y := R)) (th24 hR h)⟩

/-- `REWRITE1:26` (`Th26`) — `a, a are_convertible_wrt R`. -/
theorem th26 (R a : TarskiSet.{u}) : areConvertible R a a :=
  th12 (R ∪ RELAT_1.converse R) a

/-- `REWRITE1:27` (`Th27`) — `a, b are_convertible_wrt {} → a = b`. -/
theorem th27 {a b : TarskiSet.{u}} (h : areConvertible ∅ a b) : a = b := by
  have hconv0 : RELAT_1.converse (∅ : TarskiSet.{u}) = ∅ := by
    apply TARSKI.th1; intro z; constructor
    · intro hz
      obtain ⟨x, y, rfl⟩ := RELAT_1.converse_isRelation ∅ z hz
      exact ((XBOOLE_0.empty_iff _).mp ((mem_converse_iff RELAT_1.empty_isRelation).mp hz)).elim
    · intro hz; exact ((XBOOLE_0.empty_iff z).mp hz).elim
  unfold areConvertible at h
  rw [hconv0, union_idem] at h
  exact th13 h

/-- `REWRITE1:28` — `a, b are_convertible_wrt R → a ∉ field R → a = b`. -/
theorem th28 {R a b : TarskiSet.{u}} (hR : RELAT_1.isRelation R)
    (h : areConvertible R a b) (ha : a ∉ RELAT_1.field R) : a = b := by
  apply th14 h
  rw [field_union hR (RELAT_1.converse_isRelation R), field_converse hR, union_idem]
  exact ha

/-- `REWRITE1:29` (`Th29`) — `[a, b] ∈ R → a, b are_convertible_wrt R`. -/
theorem th29 {R a b : TarskiSet.{u}} (hR : RELAT_1.isRelation R) (hab : TARSKI.pair a b ∈ R) :
    areConvertible R a b :=
  (th25 hR (th15 hab)).1

/-- `REWRITE1:30` (`Th30`) — Transitivity of `areConvertible`. -/
theorem th30 {R a b c : TarskiSet.{u}} (hab : areConvertible R a b) (hbc : areConvertible R b c) :
    areConvertible R a c :=
  th16 hab hbc

/-- `REWRITE1:31` — Symmetry of `areConvertible`. -/
theorem th31 {R a b : TarskiSet.{u}} (hR : RELAT_1.isRelation R) (h : areConvertible R a b) :
    areConvertible R b a := by
  have hun := rel_union_isRelation hR (RELAT_1.converse_isRelation R)
  have h2 := th24 hun h
  rwa [converse_union_symm hR] at h2

/-- `REWRITE1:32` (`Th32`) — `a, b are_convertible_wrt R → a ≠ b → a ∈ field R ∧ b ∈ field R`. -/
theorem th32 {R a b : TarskiSet.{u}} (hR : RELAT_1.isRelation R)
    (h : areConvertible R a b) (hne : a ≠ b) :
    a ∈ RELAT_1.field R ∧ b ∈ RELAT_1.field R := by
  have h18 := th18 h hne
  rwa [field_union hR (RELAT_1.converse_isRelation R), field_converse hR, union_idem] at h18

/-! ## Normal forms, convergence, divergence (`Def5`–`Def12`, `Th33`–`Th46`) -/

/-- `REWRITE1:def 5` — `a is_a_normal_form_wrt R`. -/
def isNormalForm (R a : TarskiSet.{u}) : Prop :=
  ¬∃ b, TARSKI.pair a b ∈ R

/-- `REWRITE1:33` (`Th33`) — `a is_a_normal_form_wrt R → R reduces a, b → a = b`. -/
theorem th33 {R a b : TarskiSet.{u}} (hnf : isNormalForm R a) (h : reduces R a b) : a = b := by
  obtain ⟨p, hp, hp1, hpl⟩ := h
  have h1 : FINSEQ_1.len p = FUNCT_3.one := by
    have hge1 := len_ge_one_of_nonempty hp.1 (isRedSequence_nonempty hp)
    by_cases heq : FINSEQ_1.len p = FUNCT_3.one
    · exact heq
    · have h2le : FUNCT_3.one +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len p :=
        (nat_lt_iff_add_one_le one_isNatural (FINSEQ_1.len_isNatural hp.1)).mp ⟨hge1, fun h => heq h.symm⟩
      have h1d : FUNCT_3.one ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨one_isNatural, XXREAL_0.le_refl (re one_isReal), hge1⟩
      have h2d : FUNCT_3.one +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨NAT_1.add_isNatural one_isNatural one_isNatural, NAT_1.th11 one_isNatural one_isNatural, h2le⟩
      have hmem := hp.2.2 FUNCT_3.one one_isNatural h1d h2d
      rw [hp1] at hmem
      exact (hnf ⟨_, hmem⟩).elim
  rw [← hp1, ← hpl, h1]

/-- `REWRITE1:34` (`Th34`) — `a ∉ field R → a is_a_normal_form_wrt R`. -/
theorem th34 {R a : TarskiSet.{u}} (ha : a ∉ RELAT_1.field R) : isNormalForm R a :=
  fun ⟨_, h⟩ => ha (RELAT_1.th15 h).1

/-- `REWRITE1:def 6` — `b is_a_normal_form_of a, R`. -/
def isNormalFormOf (R a b : TarskiSet.{u}) : Prop :=
  isNormalForm R b ∧ reduces R a b

/-- `REWRITE1:def 7` — `a, b are_convergent_wrt R`. -/
def areConvergent (R a b : TarskiSet.{u}) : Prop :=
  ∃ c, reduces R a c ∧ reduces R b c

/-- `REWRITE1:def 8` — `a, b are_divergent_wrt R`. -/
def areDivergent (R a b : TarskiSet.{u}) : Prop :=
  ∃ c, reduces R c a ∧ reduces R c b

/-- `REWRITE1:def 9` — `a, b are_convergent<=1_wrt R`. -/
def areConvergent1 (R a b : TarskiSet.{u}) : Prop :=
  ∃ c, (TARSKI.pair a c ∈ R ∨ a = c) ∧ (TARSKI.pair b c ∈ R ∨ b = c)

/-- `REWRITE1:def 10` — `a, b are_divergent<=1_wrt R`. -/
def areDivergent1 (R a b : TarskiSet.{u}) : Prop :=
  ∃ c, (TARSKI.pair c a ∈ R ∨ a = c) ∧ (TARSKI.pair c b ∈ R ∨ b = c)

/-- `REWRITE1:35` (`Th35`) — `a ∉ field R → a is_a_normal_form_of a, R`. -/
theorem th35 {R a : TarskiSet.{u}} (ha : a ∉ RELAT_1.field R) : isNormalFormOf R a a :=
  ⟨th34 ha, th12 R a⟩

/-- `REWRITE1:36` (`Th36`). -/
theorem th36 {R a b : TarskiSet.{u}} (h : reduces R a b) :
    areConvergent R a b ∧ areDivergent R a b ∧ areConvergent R b a ∧ areDivergent R b a :=
  ⟨⟨b, h, th12 R b⟩, ⟨a, th12 R a, h⟩, ⟨b, th12 R b, h⟩, ⟨a, h, th12 R a⟩⟩

/-- `REWRITE1:37` (`Th37`). -/
theorem th37 {R a b : TarskiSet.{u}} (hR : RELAT_1.isRelation R)
    (h : areConvergent R a b ∨ areDivergent R a b) : areConvertible R a b := by
  rcases h with ⟨c, hac, hbc⟩ | ⟨c, hca, hcb⟩
  · exact th30 (th25 hR hac).1 (th25 hR hbc).2
  · exact th30 (th25 hR hca).2 (th25 hR hcb).1

/-- `REWRITE1:38` (`Th38`). -/
theorem th38 (R a : TarskiSet.{u}) : areConvergent R a a ∧ areDivergent R a a :=
  ⟨⟨a, th12 R a, th12 R a⟩, ⟨a, th12 R a, th12 R a⟩⟩

/-- `REWRITE1:39` (`Th39`). -/
theorem th39 {a b : TarskiSet.{u}} (h : areConvergent ∅ a b ∨ areDivergent ∅ a b) : a = b := by
  rcases h with ⟨c, hac, hbc⟩ | ⟨c, hca, hcb⟩
  · exact (th13 hac).trans (th13 hbc).symm
  · exact (th13 hca).symm.trans (th13 hcb)

/-- `REWRITE1:40`. -/
theorem th40 {R a b : TarskiSet.{u}} (h : areConvergent R a b) : areConvergent R b a :=
  let ⟨c, h1, h2⟩ := h; ⟨c, h2, h1⟩

/-- `REWRITE1:41`. -/
theorem th41 {R a b : TarskiSet.{u}} (h : areDivergent R a b) : areDivergent R b a :=
  let ⟨c, h1, h2⟩ := h; ⟨c, h2, h1⟩

/-- `REWRITE1:42` (`Th42`). -/
theorem th42 {R a b c : TarskiSet.{u}}
    (h : (reduces R a b ∧ areConvergent R b c) ∨ (areConvergent R a b ∧ reduces R c b)) :
    areConvergent R a c := by
  rcases h with ⟨hab, d, hbd, hcd⟩ | ⟨⟨d, had, hbd⟩, hcb⟩
  · exact ⟨d, th16 hab hbd, hcd⟩
  · exact ⟨d, had, th16 hcb hbd⟩

/-- `REWRITE1:43`. -/
theorem th43 {R a b c : TarskiSet.{u}}
    (h : (reduces R b a ∧ areDivergent R b c) ∨ (areDivergent R a b ∧ reduces R b c)) :
    areDivergent R a c := by
  rcases h with ⟨hba, d, hdb, hdc⟩ | ⟨⟨d, hda, hdb⟩, hbc⟩
  · exact ⟨d, th16 hdb hba, hdc⟩
  · exact ⟨d, hda, th16 hdb hbc⟩

/-- `REWRITE1:44` (`Th44`). -/
theorem th44 {R a b : TarskiSet.{u}} (h : areConvergent1 R a b) : areConvergent R a b := by
  obtain ⟨c, hac, hbc⟩ := h
  exact ⟨c, hac.elim th15 (fun e => e ▸ th12 R a), hbc.elim th15 (fun e => e ▸ th12 R b)⟩

/-- `REWRITE1:45` (`Th45`). -/
theorem th45 {R a b : TarskiSet.{u}} (h : areDivergent1 R a b) : areDivergent R a b := by
  obtain ⟨c, hca, hcb⟩ := h
  exact ⟨c, hca.elim th15 (fun e => e ▸ th12 R c), hcb.elim th15 (fun e => e ▸ th12 R c)⟩

/-- `REWRITE1:def 11` — `a has_a_normal_form_wrt R`. -/
def hasNormalForm (R a : TarskiSet.{u}) : Prop :=
  ∃ b, isNormalFormOf R a b

/-- `REWRITE1:46` (`Th46`) — `a ∉ field R → a has_a_normal_form_wrt R`. -/
theorem th46 {R a : TarskiSet.{u}} (ha : a ∉ RELAT_1.field R) : hasNormalForm R a :=
  ⟨a, th35 ha⟩

/-- `REWRITE1:def 12` — `nf(a, R)`: the unique normal form of `a` wrt `R`. -/
noncomputable def nf (a R : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : hasNormalForm R a then Classical.choose h else ∅

theorem def12 {R a : TarskiSet.{u}} (hex : hasNormalForm R a) :
    isNormalFormOf R a (nf a R) := by
  unfold nf; rw [dite_eq_left hex]; exact Classical.choose_spec hex

theorem def12_unique {R a b : TarskiSet.{u}}
    (hex : hasNormalForm R a)
    (huniq : ∀ x y, isNormalFormOf R a x → isNormalFormOf R a y → x = y)
    (hb : isNormalFormOf R a b) : b = nf a R :=
  huniq b (nf a R) hb (def12 hex)

/-! ## Normalization, co-well-foundedness, co-Noetherian induction (`Def13`–`Def16`, `Sch2`, `Th47`) -/

/-- `REWRITE1:def 13` — `R is co-well_founded`. -/
def isCoWellFounded (R : TarskiSet.{u}) : Prop :=
  WELLORD1.isWellFounded (RELAT_1.converse R)

/-- `REWRITE1:def 14` — `R is weakly-normalizing`. -/
def isWeaklyNormalizing (R : TarskiSet.{u}) : Prop :=
  ∀ a, a ∈ RELAT_1.field R → hasNormalForm R a

/-- `REWRITE1:def 15` — `R is strongly-normalizing`. -/
def isStronglyNormalizing (R : TarskiSet.{u}) : Prop :=
  ∀ f, PBOOLE.isManySortedSet NUMBERS.NAT f →
    ∃ i, ORDINAL1.isNatural i ∧
      TARSKI.pair (FUNCT_1.apply f i) (FUNCT_1.apply f (i +ᶜ FUNCT_3.one)) ∉ R

/-- Redefinition `REWRITE1:def 16` — characterization of `isCoWellFounded`. -/
theorem def16 {R : TarskiSet.{u}} (hR : RELAT_1.isRelation R) :
    isCoWellFounded R ↔
      ∀ Y, Y ⊆ RELAT_1.field R → Y ≠ ∅ →
        ∃ a, a ∈ Y ∧ ∀ b, b ∈ Y → a ≠ b → TARSKI.pair a b ∉ R := by
  unfold isCoWellFounded WELLORD1.isWellFounded
  rw [field_converse hR]
  constructor
  · intro h Y hY hYne
    obtain ⟨a, haY, hmiss⟩ := h Y hY hYne
    refine ⟨a, haY, fun b hbY hab hmem => ?_⟩
    have hb_seg : b ∈ WELLORD1.seg (RELAT_1.converse R) a :=
      (WELLORD1.th1 (RELAT_1.converse R) a b).mpr ⟨hab.symm, (mem_converse_iff hR).mpr hmem⟩
    exact (XBOOLE_0.empty_iff b).mp (hmiss ▸ (XBOOLE_0.def4 _ _ b).mpr ⟨hb_seg, hbY⟩)
  · intro h Y hY hYne
    obtain ⟨a, haY, hmax⟩ := h Y hY hYne
    refine ⟨a, haY, ?_⟩
    apply TARSKI.th1; intro b; constructor
    · intro hb
      have ⟨hb_seg, hbY⟩ := (XBOOLE_0.def4 _ _ b).mp hb
      have ⟨hba, hmem⟩ := (WELLORD1.th1 (RELAT_1.converse R) a b).mp hb_seg
      exact (hmax b hbY hba.symm ((mem_converse_iff hR).mp hmem)).elim
    · intro hb; exact ((XBOOLE_0.empty_iff b).mp hb).elim

/-- `REWRITE1:sch 2` (`coNoetherianInduction`). -/
theorem sch2_coNoetherianInduction {R : TarskiSet.{u}} {P : TarskiSet.{u} → Prop}
    (hR : RELAT_1.isRelation R) (hcwf : isCoWellFounded R)
    (hstep : ∀ a, (∀ b, TARSKI.pair a b ∈ R → a ≠ b → P b) → P a) :
    ∀ a, a ∈ RELAT_1.field R → P a := by
  intro a ha
  refine Classical.byContradiction fun hna => ?_
  obtain ⟨Y, hY⟩ := XBOOLE_0.sch_separation (RELAT_1.field R) (fun x => ¬P x)
  have hYsub : Y ⊆ RELAT_1.field R := fun x hx => ((hY x).mp hx).1
  have hYne : Y ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff a).mp (h0 ▸ (hY a).mpr ⟨ha, hna⟩)
  obtain ⟨m, hmY, hmax⟩ := (def16 hR).mp hcwf Y hYsub hYne
  have hm_notP : ¬P m := ((hY m).mp hmY).2
  apply hm_notP
  apply hstep m
  intro b hmb hne
  refine Classical.byContradiction fun hnb => ?_
  have hbY : b ∈ Y := (hY b).mpr ⟨(RELAT_1.th15 hmb).2, hnb⟩
  exact hmax b hbY hne hmb

/-- Pure `TarskiSet` iteration helper: given `a0 ∈ Y` and `step : TarskiSet → TarskiSet`
    with `∀ x ∈ Y, step x ∈ Y`, build a `ManySortedSet of NAT` with `f.0 = a0` and
    `f.(i+1) = step (f.i)`. -/
private theorem iter_manySortedSet_exists {Y a0 : TarskiSet.{u}} {step : TarskiSet.{u} → TarskiSet.{u}}
    (ha0 : a0 ∈ Y) (hstep : ∀ x, x ∈ Y → step x ∈ Y) :
    ∃ f, PBOOLE.isManySortedSet NUMBERS.NAT f ∧
      FUNCT_1.apply f ∅ = a0 ∧
      ∀ i, ORDINAL1.isNatural i →
        FUNCT_1.apply f i ∈ Y ∧ FUNCT_1.apply f (i +ᶜ FUNCT_3.one) = step (FUNCT_1.apply f i) := by
  -- A finite prefix of length n is a function g with dom g = {k ∈ NAT | k ≤ n}, g.0 = a0, g.(k+1) = step(g.k).
  let isPrefix (n g : TarskiSet.{u}) : Prop :=
    RELAT_1.isRelation g ∧ FUNCT_1.isFunctionLike g ∧
    (∀ k, k ∈ RELAT_1.dom g ↔ ORDINAL1.isNatural k ∧ k ≤ᵉ n) ∧
    FUNCT_1.apply g ∅ = a0 ∧
    (∀ k, ORDINAL1.isNatural k → k +ᶜ FUNCT_3.one ≤ᵉ n →
      FUNCT_1.apply g (k +ᶜ FUNCT_3.one) = step (FUNCT_1.apply g k))
  have huniq : ∀ n1 n2 g1 g2, ORDINAL1.isNatural n1 → ORDINAL1.isNatural n2 →
      isPrefix n1 g1 → isPrefix n2 g2 →
      ∀ k, ORDINAL1.isNatural k → k ≤ᵉ n1 → k ≤ᵉ n2 → FUNCT_1.apply g1 k = FUNCT_1.apply g2 k := by
    intro n1 n2 g1 g2 _ _ hp1 hp2
    refine NAT_1.sch_NatInd (fun k => k ≤ᵉ n1 → k ≤ᵉ n2 → FUNCT_1.apply g1 k = FUNCT_1.apply g2 k) ?_ ?_
    · intro _ _; rw [hp1.2.2.2.1, hp2.2.2.2.1]
    · intro k hk ih hk1n1 hk1n2
      have hkn1 : k ≤ᵉ n1 := le_trans_r ((nat_isReal hk)) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) (nat_isReal ‹_›) (NAT_1.th11 hk one_isNatural) hk1n1
      have hkn2 : k ≤ᵉ n2 := le_trans_r ((nat_isReal hk)) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) (nat_isReal ‹_›) (NAT_1.th11 hk one_isNatural) hk1n2
      rw [hp1.2.2.2.2 k hk hk1n1, hp2.2.2.2.2 k hk hk1n2, ih hkn1 hkn2]
  have hex : ∀ n, ORDINAL1.isNatural n → ∃ g, isPrefix n g ∧ FUNCT_1.apply g n ∈ Y := by
    refine NAT_1.sch_NatInd (fun n => ∃ g, isPrefix n g ∧ FUNCT_1.apply g n ∈ Y) ?_ ?_
    · let g0 := TARSKI.singleton (TARSKI.pair (∅ : TarskiSet.{u}) a0)
      have hrel : RELAT_1.isRelation g0 := fun z hz => by rw [(TARSKI.def1 _ z).mp hz]; exact ⟨∅, a0, rfl⟩
      have hfun : FUNCT_1.isFunctionLike g0 := fun x y1 y2 h1 h2 => by
        have e1 := XTUPLE_0.th1 ((TARSKI.def1 _ _).mp h1)
        have e2 := XTUPLE_0.th1 ((TARSKI.def1 _ _).mp h2)
        exact e1.2.trans e2.2.symm
      have hdom : ∀ k, k ∈ RELAT_1.dom g0 ↔ ORDINAL1.isNatural k ∧ k ≤ᵉ (∅ : TarskiSet.{u}) := fun k => by
        constructor
        · intro hk
          obtain ⟨y, hy⟩ := (RELAT_1.dom_iff g0 k).mp hk
          have ek := (XTUPLE_0.th1 ((TARSKI.def1 _ _).mp hy)).1
          rw [ek]; exact ⟨zero_isNatural, XXREAL_0.le_refl (re zero_isReal)⟩
        · rintro ⟨hkN, hk0⟩
          have ek : k = ∅ := le_antisymm_r (nat_isReal hkN) zero_isReal hk0 (NAT_1.th2 hkN)
          rw [ek]; exact (RELAT_1.dom_iff g0 ∅).mpr ⟨a0, (TARSKI.def1 _ _).mpr rfl⟩
      have happ0 : FUNCT_1.apply g0 ∅ = a0 :=
        ((FUNCT_1.th1 hfun).mp ((TARSKI.def1 _ _).mpr rfl)).2.symm
      refine ⟨g0, ⟨hrel, hfun, hdom, happ0, fun k hk hk1 => ?_⟩, happ0 ▸ ha0⟩
      have hpos : (∅ : TarskiSet.{u}) <ᵉ k +ᶜ FUNCT_3.one :=
        lt_of_lt_of_le_r (zero_isReal) (one_isReal) (nat_isReal (NAT_1.add_isNatural hk one_isNatural))
          zero_lt_one ((add_comm_r one_isReal (nat_isReal hk)) ▸ NAT_1.th11 one_isNatural hk)
      exact (hpos.2 (le_antisymm_r zero_isReal (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) hpos.1 hk1)).elim
    · intro k hk ⟨g, hg, hgkY⟩
      let n1 := k +ᶜ FUNCT_3.one
      have hn1N := NAT_1.add_isNatural hk one_isNatural
      let g' := g ∪ TARSKI.singleton (TARSKI.pair n1 (step (FUNCT_1.apply g k)))
      have hn1_not_dom : n1 ∉ RELAT_1.dom g := by
        intro hmem
        have hle := ((hg.2.2.1 n1).mp hmem).2
        have hlt := XREAL_1.th29 one_isReal (nat_isReal hk) zero_lt_one
        exact hlt.2 (le_antisymm_r (nat_isReal hk) (nat_isReal hn1N) hlt.1 hle)
      have hrel' : RELAT_1.isRelation g' := fun z hz => by
        rcases (XBOOLE_0.def3 _ _ z).mp hz with h1 | h2
        · exact hg.1 z h1
        · rw [(TARSKI.def1 _ z).mp h2]; exact ⟨_, _, rfl⟩
      have hfun' : FUNCT_1.isFunctionLike g' := fun x y1 y2 h1 h2 => by
        rcases (XBOOLE_0.def3 _ _ _).mp h1 with ha | ha <;> rcases (XBOOLE_0.def3 _ _ _).mp h2 with hb | hb
        · exact hg.2.1 x y1 y2 ha hb
        · have e := XTUPLE_0.th1 ((TARSKI.def1 _ _).mp hb)
          exact (hn1_not_dom (e.1 ▸ (RELAT_1.dom_iff g x).mpr ⟨y1, ha⟩)).elim
        · have e := XTUPLE_0.th1 ((TARSKI.def1 _ _).mp ha)
          exact (hn1_not_dom (e.1 ▸ (RELAT_1.dom_iff g x).mpr ⟨y2, hb⟩)).elim
        · exact (XTUPLE_0.th1 ((TARSKI.def1 _ _).mp ha)).2.trans (XTUPLE_0.th1 ((TARSKI.def1 _ _).mp hb)).2.symm
      have hdom' : ∀ m, m ∈ RELAT_1.dom g' ↔ ORDINAL1.isNatural m ∧ m ≤ᵉ n1 := fun m => by
        constructor
        · intro hm
          obtain ⟨y, hy⟩ := (RELAT_1.dom_iff g' m).mp hm
          rcases (XBOOLE_0.def3 _ _ _).mp hy with h1 | h2
          · have ⟨hmN, hmk⟩ := (hg.2.2.1 m).mp ((RELAT_1.dom_iff g m).mpr ⟨y, h1⟩)
            exact ⟨hmN, le_trans_r ((nat_isReal hmN)) (nat_isReal hk) (nat_isReal hn1N) hmk (NAT_1.th11 hk one_isNatural)⟩
          · rw [(XTUPLE_0.th1 ((TARSKI.def1 _ _).mp h2)).1]; exact ⟨hn1N, XXREAL_0.le_refl (re (nat_isReal hn1N))⟩
        · rintro ⟨hmN, hmn1⟩
          by_cases hm_eq : m = n1
          · rw [hm_eq]; exact (RELAT_1.dom_iff g' n1).mpr ⟨_, (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))⟩
          · have hmk : m ≤ᵉ k := by
              have h1 := (nat_lt_iff_add_one_le hmN hn1N).mp ⟨hmn1, hm_eq⟩
              have h2 := (XREAL_1.th9 (nat_isReal (NAT_1.add_isNatural hmN one_isNatural)) (nat_isReal hn1N) one_isReal).mp h1
              rwa [add_sub_c (nat_isReal hmN) one_isReal, add_sub_c (nat_isReal hk) one_isReal] at h2
            obtain ⟨y, hy⟩ := (RELAT_1.dom_iff g m).mp ((hg.2.2.1 m).mpr ⟨hmN, hmk⟩)
            exact (RELAT_1.dom_iff g' m).mpr ⟨y, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hy)⟩
      have happ_old : ∀ m, m ∈ RELAT_1.dom g → FUNCT_1.apply g' m = FUNCT_1.apply g m := fun m hm => by
        have hmem := (FUNCT_1.th1 hg.2.1).mpr ⟨hm, rfl⟩
        exact ((FUNCT_1.th1 hfun').mp ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hmem))).2.symm
      have happ_new : FUNCT_1.apply g' n1 = step (FUNCT_1.apply g k) :=
        ((FUNCT_1.th1 hfun').mp ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))).2.symm
      have h0dom : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom g := (hg.2.2.1 ∅).mpr ⟨zero_isNatural, NAT_1.th2 hk⟩
      have hkdom : k ∈ RELAT_1.dom g := (hg.2.2.1 k).mpr ⟨hk, XXREAL_0.le_refl (re (nat_isReal hk))⟩
      refine ⟨g', ⟨hrel', hfun', hdom', (happ_old ∅ h0dom).trans hg.2.2.2.1, fun m hm hm1 => ?_⟩, happ_new ▸ hstep _ hgkY⟩
      by_cases hmeq : m = k
      · rw [hmeq, happ_old k hkdom]; exact happ_new
      · have hmk : m +ᶜ FUNCT_3.one ≤ᵉ k := by
          have hm1_ne : m +ᶜ FUNCT_3.one ≠ n1 := fun h => hmeq (by
            have h' := congrArg (fun z => z -ᶜ FUNCT_3.one) h
            rwa [add_sub_c (nat_isReal hm) one_isReal, add_sub_c (nat_isReal hk) one_isReal] at h')
          have h1 := (nat_lt_iff_add_one_le (NAT_1.add_isNatural hm one_isNatural) hn1N).mp ⟨hm1, hm1_ne⟩
          have h2 := (XREAL_1.th9 (nat_isReal (NAT_1.add_isNatural (NAT_1.add_isNatural hm one_isNatural) one_isNatural)) (nat_isReal hn1N) one_isReal).mp h1
          rwa [add_sub_c (nat_isReal (NAT_1.add_isNatural hm one_isNatural)) one_isReal, add_sub_c (nat_isReal hk) one_isReal] at h2
        have hmdom : m ∈ RELAT_1.dom g := (hg.2.2.1 m).mpr ⟨hm, le_trans_r ((nat_isReal hm)) (nat_isReal (NAT_1.add_isNatural hm one_isNatural)) (nat_isReal hk) (NAT_1.th11 hm one_isNatural) hmk⟩
        have hm1dom : m +ᶜ FUNCT_3.one ∈ RELAT_1.dom g := (hg.2.2.1 _).mpr ⟨NAT_1.add_isNatural hm one_isNatural, hmk⟩
        rw [happ_old _ hm1dom, happ_old _ hmdom]
        exact hg.2.2.2.2 m hm hmk
  let val (i : TarskiSet.{u}) : TarskiSet.{u} :=
    if hi : ORDINAL1.isNatural i then FUNCT_1.apply (Classical.choose (hex i hi)) i else ∅
  have hval_eq : ∀ n g, ORDINAL1.isNatural n → isPrefix n g →
      ∀ i, ORDINAL1.isNatural i → i ≤ᵉ n → val i = FUNCT_1.apply g i := by
    intro n g hn hg i hi hin
    unfold val; rw [dite_eq_left hi]
    exact huniq i n _ g hi hn (Classical.choose_spec (hex i hi)).1 hg i hi (XXREAL_0.le_refl (re (nat_isReal hi))) hin
  obtain ⟨f, hf, hdomf, happf⟩ := FUNCT_1.sch_Lambda NUMBERS.NAT val
  refine ⟨f, ⟨hf, hdomf⟩, ?_, fun i hi => ?_⟩
  · have h0mem : (∅ : TarskiSet.{u}) ∈ NUMBERS.NAT := (ORDINAL1.def12 ∅).mp zero_isNatural
    rw [happf ∅ h0mem]
    obtain ⟨g, hg, _⟩ := hex ∅ zero_isNatural
    rw [hval_eq ∅ g zero_isNatural hg ∅ zero_isNatural (XXREAL_0.le_refl (re zero_isReal)), hg.2.2.2.1]
  · have himem : i ∈ NUMBERS.NAT := (ORDINAL1.def12 i).mp hi
    have hi1N := NAT_1.add_isNatural hi one_isNatural
    have hi1mem : i +ᶜ FUNCT_3.one ∈ NUMBERS.NAT := (ORDINAL1.def12 (i +ᶜ FUNCT_3.one)).mp hi1N
    rw [happf i himem, happf (i +ᶜ FUNCT_3.one) hi1mem]
    constructor
    · unfold val; rw [dite_eq_left hi]; exact (Classical.choose_spec (hex i hi)).2
    · obtain ⟨g, hg, _⟩ := hex (i +ᶜ FUNCT_3.one) hi1N
      rw [hval_eq _ g hi1N hg _ hi1N (XXREAL_0.le_refl (re (nat_isReal hi1N))),
          hval_eq _ g hi1N hg i hi (NAT_1.th11 hi one_isNatural)]
      exact hg.2.2.2.2 i hi (XXREAL_0.le_refl (re (nat_isReal hi1N)))

/-- Registration (`REWRITE1` L1213): `strongly-normalizing → irreflexive ∧ co-well_founded`. -/
theorem stronglyNormalizing_irreflexive_coWellFounded {R : TarskiSet.{u}}
    (hR : RELAT_1.isRelation R) (hsn : isStronglyNormalizing R) :
    RELAT_2.isIrreflexive R ∧ isCoWellFounded R := by
  constructor
  · intro x _ hxx
    let f := FUNCOP_1.mapsTo NUMBERS.NAT x
    have hf : PBOOLE.isManySortedSet NUMBERS.NAT f :=
      ⟨FUNCOP_1.mapsTo_isFunction NUMBERS.NAT x, (FUNCOP_1.th13 NUMBERS.NAT x).1⟩
    obtain ⟨i, hiN, hnot⟩ := hsn f hf
    rw [FUNCOP_1.th7 ((ORDINAL1.def12 i).mp hiN),
        FUNCOP_1.th7 ((ORDINAL1.def12 _).mp (NAT_1.add_isNatural hiN one_isNatural))] at hnot
    exact hnot hxx
  · rw [def16 hR]
    intro Y hYsub hYne
    refine Classical.byContradiction fun hno => ?_
    have hall : ∀ a, a ∈ Y → ∃ b, b ∈ Y ∧ TARSKI.pair a b ∈ R := fun a ha => by
      refine Classical.byContradiction fun h => hno ⟨a, ha, fun b hb _ hmem => h ⟨b, hb, hmem⟩⟩
    obtain ⟨a0, ha0⟩ := XBOOLE_0.th7 hYne
    let step (a : TarskiSet.{u}) : TarskiSet.{u} :=
      if ha : a ∈ Y then Classical.choose (hall a ha) else a0
    have hstep_Y : ∀ a, a ∈ Y → step a ∈ Y := fun a ha => by
      unfold step; rw [dite_eq_left ha]; exact (Classical.choose_spec (hall a ha)).1
    have hstep_R : ∀ a, a ∈ Y → TARSKI.pair a (step a) ∈ R := fun a ha => by
      unfold step; rw [dite_eq_left ha]; exact (Classical.choose_spec (hall a ha)).2
    obtain ⟨f, hf, _, hf_step⟩ := iter_manySortedSet_exists ha0 hstep_Y
    obtain ⟨i, hiN, hnot⟩ := hsn f hf
    have ⟨hfiY, hfi1⟩ := hf_step i hiN
    rw [hfi1] at hnot
    exact hnot (hstep_R _ hfiY)

/-- Registration (`REWRITE1` L1296): `empty → weakly-normalizing ∧ strongly-normalizing`. -/
theorem empty_normalizing :
    isWeaklyNormalizing (∅ : TarskiSet.{u}) ∧ isStronglyNormalizing (∅ : TarskiSet.{u}) :=
  ⟨fun a ha => ((XBOOLE_0.empty_iff a).mp (by
      rw [RELAT_1.field, dom_empty_eq, rng_empty_eq, union_idem] at ha; exact ha)).elim,
   fun _ _ => ⟨∅, zero_isNatural, (XBOOLE_0.empty_iff _).mp⟩⟩

/-- `REWRITE1:47` — `Q is co-well_founded → R ⊆ Q → R is co-well_founded`. -/
theorem th47 {R Q : TarskiSet.{u}} (hR : RELAT_1.isRelation R) (hQ : RELAT_1.isRelation Q)
    (hQcwf : isCoWellFounded Q) (hRQ : R ⊆ Q) : isCoWellFounded R := by
  rw [def16 hR]
  intro Y hYsub hYne
  have hfield : RELAT_1.field R ⊆ RELAT_1.field Q := fun x hx => by
    rcases (XBOOLE_0.def3 _ _ x).mp hx with hd | hr
    · obtain ⟨y, hy⟩ := (RELAT_1.dom_iff R x).mp hd; exact (RELAT_1.th15 (hRQ _ hy)).1
    · obtain ⟨y, hy⟩ := (RELAT_1.rng_iff R x).mp hr; exact (RELAT_1.th15 (hRQ _ hy)).2
  obtain ⟨a, haY, hmax⟩ := (def16 hQ).mp hQcwf Y (XBOOLE_1.th1 hYsub hfield) hYne
  exact ⟨a, haY, fun b hbY hab hmem => hmax b hbY hab (hRQ _ hmem)⟩

/-- Registration (`REWRITE1` L1340): `strongly-normalizing → weakly-normalizing`. -/
theorem stronglyNormalizing_weaklyNormalizing {R : TarskiSet.{u}}
    (hR : RELAT_1.isRelation R) (hsn : isStronglyNormalizing R) :
    isWeaklyNormalizing R := by
  have ⟨hirr, hcwf⟩ := stronglyNormalizing_irreflexive_coWellFounded hR hsn
  intro a ha
  obtain ⟨Y, hY⟩ := XBOOLE_0.sch_separation (RELAT_1.field R) (fun x => reduces R a x)
  have hYsub : Y ⊆ RELAT_1.field R := fun x hx => ((hY x).mp hx).1
  have hYne : Y ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff a).mp (h0 ▸ (hY a).mpr ⟨ha, th12 R a⟩)
  obtain ⟨b, hbY, hmax⟩ := (def16 hR).mp hcwf Y hYsub hYne
  have ⟨hbF, hab⟩ := (hY b).mp hbY
  refine ⟨b, ⟨fun ⟨c, hbc⟩ => ?_, hab⟩⟩
  by_cases heq : b = c
  · exact hirr b hbF (heq ▸ hbc)
  · have hcY : c ∈ Y := (hY c).mpr ⟨(RELAT_1.th15 hbc).2, th16 hab (th15 hbc)⟩
    exact hmax c hcY heq hbc

/-! ## Commutation (`Def17`, `Def18`, `Th48`) -/

/-- `REWRITE1:def 17` — `R commutes-weakly_with Q`. -/
def commutesWeakly (R Q : TarskiSet.{u}) : Prop :=
  ∀ a b c, TARSKI.pair a b ∈ R → TARSKI.pair a c ∈ Q → ∃ d, reduces Q b d ∧ reduces R c d

theorem commutesWeakly_symm {R Q : TarskiSet.{u}} (h : commutesWeakly R Q) : commutesWeakly Q R :=
  fun a b c h1 h2 => let ⟨d, hd1, hd2⟩ := h a c b h2 h1; ⟨d, hd2, hd1⟩

/-- `REWRITE1:def 18` — `R commutes_with Q`. -/
def commutes (R Q : TarskiSet.{u}) : Prop :=
  ∀ a b c, reduces R a b → reduces Q a c → ∃ d, reduces Q b d ∧ reduces R c d

theorem commutes_symm {R Q : TarskiSet.{u}} (h : commutes R Q) : commutes Q R :=
  fun a b c h1 h2 => let ⟨d, hd1, hd2⟩ := h a c b h2 h1; ⟨d, hd2, hd1⟩

/-- `REWRITE1:48` — `R commutes_with Q → R commutes-weakly_with Q`. -/
theorem th48 {R Q : TarskiSet.{u}} (h : commutes R Q) : commutesWeakly R Q :=
  fun a b c h1 h2 => h a b c (th15 h1) (th15 h2)

/-! ## Confluence, Church-Rosser, UN/NF properties (`Def19`–`Def24`, `Th49`–`Th55`) -/

/-- `REWRITE1:def 19` — `R is with_UN_property`. -/
def withUNProperty (R : TarskiSet.{u}) : Prop :=
  ∀ a b, isNormalForm R a → isNormalForm R b → areConvertible R a b → a = b

/-- `REWRITE1:def 20` — `R is with_NF_property`. -/
def withNFProperty (R : TarskiSet.{u}) : Prop :=
  ∀ a b, isNormalForm R a → areConvertible R a b → reduces R b a

/-- `REWRITE1:def 21` — `R is subcommutative`. -/
def isSubcommutative (R : TarskiSet.{u}) : Prop :=
  ∀ a b c, TARSKI.pair a b ∈ R → TARSKI.pair a c ∈ R → areConvergent1 R b c

/-- `REWRITE1:def 22` — `R is confluent`. -/
def isConfluent (R : TarskiSet.{u}) : Prop :=
  ∀ a b, areDivergent R a b → areConvergent R a b

/-- `REWRITE1:def 23` — `R is with_Church-Rosser_property`. -/
def withChurchRosserProperty (R : TarskiSet.{u}) : Prop :=
  ∀ a b, areConvertible R a b → areConvergent R a b

/-- `REWRITE1:def 24` — `R is locally-confluent`. -/
def isLocallyConfluent (R : TarskiSet.{u}) : Prop :=
  ∀ a b c, TARSKI.pair a b ∈ R → TARSKI.pair a c ∈ R → areConvergent R b c

/-- `REWRITE1:49` (`Th49`) — Subcommutative strip lemma. -/
theorem th49 {R a b c : TarskiSet.{u}} (hsub : isSubcommutative R)
    (hab : reduces R a b) (hac : TARSKI.pair a c ∈ R) :
    areConvergent R b c := by
  obtain ⟨p, hp, hp1, hpl⟩ := hab
  have hall : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len p →
      ∃ d, reduces R c d ∧ (TARSKI.pair (FUNCT_1.apply p n) d ∈ R ∨ FUNCT_1.apply p n = d) := by
    refine NAT_1.sch_NatInd (fun n => FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len p →
        ∃ d, reduces R c d ∧ (TARSKI.pair (FUNCT_1.apply p n) d ∈ R ∨ FUNCT_1.apply p n = d)) ?_ ?_
    · intro h10 _; exact (zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 h10)).elim
    · intro k hk ih _ hk1_le
      by_cases hk0 : k = ∅
      · rw [hk0, zero_add_r one_isReal, hp1]
        exact ⟨c, th12 R c, Or.inl hac⟩
      · have h1k := nat_ge_one_of_ne_zero hk hk0
        have hk_le : k ≤ᵉ FINSEQ_1.len p :=
          le_trans_r ((nat_isReal hk)) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) (nat_isReal (FINSEQ_1.len_isNatural hp.1))
            (NAT_1.th11 hk one_isNatural) hk1_le
        obtain ⟨d, hcd, hpkd⟩ := ih h1k hk_le
        have hk_dom : k ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨hk, h1k, hk_le⟩
        have hk1_dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨NAT_1.add_isNatural hk one_isNatural,
          le_trans_r (one_isReal) ((nat_isReal hk)) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) h1k (NAT_1.th11 hk one_isNatural), hk1_le⟩
        have hstep := hp.2.2 k hk hk_dom hk1_dom
        rcases hpkd with hR | heq
        · obtain ⟨e, hpk1e, hde⟩ := hsub _ _ _ hstep hR
          exact ⟨e, th16 hcd (hde.elim th15 (fun e' => e' ▸ th12 R d)), hpk1e⟩
        · exact ⟨FUNCT_1.apply p (k +ᶜ FUNCT_3.one), th16 hcd (heq ▸ th15 hstep), Or.inr rfl⟩
  obtain ⟨d, hcd, hbd⟩ := hall (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hp.1)
    (len_ge_one_of_nonempty hp.1 (isRedSequence_nonempty hp))
    (XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hp.1))))
  rw [hpl] at hbd
  exact ⟨d, hbd.elim th15 (fun e => e ▸ th12 R b), hcd⟩

/-- `REWRITE1:50` — `R is confluent ↔ R commutes_with R`. -/
theorem th50 (R : TarskiSet.{u}) : isConfluent R ↔ commutes R R :=
  ⟨fun hc a b c hab hac => hc b c ⟨a, hab, hac⟩,
   fun hcm a b ⟨c, hca, hcb⟩ => hcm c a b hca hcb⟩

/-- `REWRITE1:51` (`Th51`) — Strip-lemma characterization of confluence. -/
theorem th51 (R : TarskiSet.{u}) :
    isConfluent R ↔ ∀ a b c, reduces R a b → TARSKI.pair a c ∈ R → areConvergent R b c := by
  constructor
  · intro hc a b c hab hac; exact hc b c ⟨a, hab, th15 hac⟩
  · intro hstrip b c ⟨a, hab, hac⟩
    obtain ⟨p, hp, hp1, hpl⟩ := hac
    have hall : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len p →
        areConvergent R b (FUNCT_1.apply p n) := by
      refine NAT_1.sch_NatInd (fun n => FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len p → areConvergent R b (FUNCT_1.apply p n)) ?_ ?_
      · intro h10 _; exact (zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 h10)).elim
      · intro k hk ih _ hk1_le
        by_cases hk0 : k = ∅
        · rw [hk0, zero_add_r one_isReal, hp1]; exact ⟨b, th12 R b, hab⟩
        · have h1k := nat_ge_one_of_ne_zero hk hk0
          have hk_le : k ≤ᵉ FINSEQ_1.len p :=
            le_trans_r ((nat_isReal hk)) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) (nat_isReal (FINSEQ_1.len_isNatural hp.1))
              (NAT_1.th11 hk one_isNatural) hk1_le
          obtain ⟨d, hbd, hpkd⟩ := ih h1k hk_le
          have hk_dom : k ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨hk, h1k, hk_le⟩
          have hk1_dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨NAT_1.add_isNatural hk one_isNatural,
            le_trans_r (one_isReal) ((nat_isReal hk)) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) h1k (NAT_1.th11 hk one_isNatural), hk1_le⟩
          obtain ⟨e, hde, hpk1e⟩ := hstrip _ d _ hpkd (hp.2.2 k hk hk_dom hk1_dom)
          exact ⟨e, th16 hbd hde, hpk1e⟩
    rw [← hpl]
    exact hall (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hp.1)
      (len_ge_one_of_nonempty hp.1 (isRedSequence_nonempty hp))
      (XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hp.1))))

/-- `REWRITE1:52` — `R is locally-confluent ↔ R commutes-weakly_with R`. -/
theorem th52 (R : TarskiSet.{u}) : isLocallyConfluent R ↔ commutesWeakly R R := Iff.rfl

/-- Registration (`REWRITE1` L1642): `with_Church-Rosser_property → confluent`. -/
theorem churchRosser_confluent {R : TarskiSet.{u}} (hR : RELAT_1.isRelation R)
    (hcr : withChurchRosserProperty R) : isConfluent R :=
  fun a b hdiv => hcr a b (th37 hR (Or.inr hdiv))

/-- Registration (`REWRITE1` L1654): `confluent → locally-confluent ∧ with_Church-Rosser_property`. -/
theorem confluent_locallyConfluent_churchRosser {R : TarskiSet.{u}} (hR : RELAT_1.isRelation R)
    (hc : isConfluent R) : isLocallyConfluent R ∧ withChurchRosserProperty R := by
  refine ⟨fun a b c hab hac => hc b c ⟨a, th15 hab, th15 hac⟩, fun a b hconv => ?_⟩
  obtain ⟨p, hp, hp1, hpl⟩ := hconv
  have hall : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len p →
      areConvergent R (FUNCT_1.apply p FUNCT_3.one) (FUNCT_1.apply p n) := by
    refine NAT_1.sch_NatInd (fun n => FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len p → areConvergent R (FUNCT_1.apply p FUNCT_3.one) (FUNCT_1.apply p n)) ?_ ?_
    · intro h10 _; exact (zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 h10)).elim
    · intro k hk ih _ hk1_le
      by_cases hk0 : k = ∅
      · rw [hk0, zero_add_r one_isReal]; exact (th38 R _).1
      · have h1k := nat_ge_one_of_ne_zero hk hk0
        have hk_le : k ≤ᵉ FINSEQ_1.len p :=
          le_trans_r ((nat_isReal hk)) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) (nat_isReal (FINSEQ_1.len_isNatural hp.1))
            (NAT_1.th11 hk one_isNatural) hk1_le
        obtain ⟨d, h1d, hkd⟩ := ih h1k hk_le
        have hk_dom : k ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨hk, h1k, hk_le⟩
        have hk1_dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨NAT_1.add_isNatural hk one_isNatural,
          le_trans_r (one_isReal) ((nat_isReal hk)) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) h1k (NAT_1.th11 hk one_isNatural), hk1_le⟩
        rcases (XBOOLE_0.def3 _ _ _).mp (hp.2.2 k hk hk_dom hk1_dom) with hfwd | hbwd
        · obtain ⟨e, hde, hk1e⟩ := hc d (FUNCT_1.apply p (k +ᶜ FUNCT_3.one)) ⟨FUNCT_1.apply p k, hkd, th15 hfwd⟩
          exact ⟨e, th16 h1d hde, hk1e⟩
        · exact ⟨d, h1d, th16 (th15 ((mem_converse_iff hR).mp hbwd)) hkd⟩
  rw [← hp1, ← hpl]
  exact hall (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hp.1)
    (len_ge_one_of_nonempty hp.1 (isRedSequence_nonempty hp))
    (XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hp.1))))

/-- Registration (`REWRITE1` L1710): `subcommutative → confluent`. -/
theorem subcommutative_confluent {R : TarskiSet.{u}} (hsub : isSubcommutative R) : isConfluent R :=
  (th51 R).mpr fun _ _ _ hab hac => th49 hsub hab hac

/-- Registration (`REWRITE1` L1719): `with_Church-Rosser_property → with_NF_property`. -/
theorem churchRosser_withNFProperty {R : TarskiSet.{u}} (hcr : withChurchRosserProperty R) :
    withNFProperty R := fun a b hnf hconv => by
  obtain ⟨c, hac, hbc⟩ := hcr a b hconv
  rw [th33 hnf hac]; exact hbc

/-- Registration (`REWRITE1` L1733): `with_NF_property → with_UN_property`. -/
theorem withNFProperty_withUNProperty {R : TarskiSet.{u}} (hnfP : withNFProperty R) :
    withUNProperty R := fun a b hnfa hnfb hconv =>
  (th33 hnfb (hnfP a b hnfa hconv)).symm

/-- Registration (`REWRITE1` L1744): `with_UN_property ∧ weakly-normalizing → with_Church-Rosser_property`. -/
theorem un_weaklyNormalizing_churchRosser {R : TarskiSet.{u}} (hR : RELAT_1.isRelation R)
    (hun : withUNProperty R) (hwn : isWeaklyNormalizing R) :
    withChurchRosserProperty R := fun a b hconv => by
  have ha_nf : hasNormalForm R a :=
    if ha : a ∈ RELAT_1.field R then hwn a ha else th46 ha
  have hb_nf : hasNormalForm R b :=
    if hb : b ∈ RELAT_1.field R then hwn b hb else th46 hb
  obtain ⟨x, hnfx, hax⟩ := ha_nf
  obtain ⟨y, hnfy, hby⟩ := hb_nf
  have hxy_conv : areConvertible R x y := th30 (th25 hR hax).2 (th30 hconv (th25 hR hby).1)
  have hxy : x = y := hun x y hnfx hnfy hxy_conv
  exact ⟨x, hax, hxy ▸ hby⟩

/-- Registration (`REWRITE1` L1789): `empty → subcommutative`. -/
theorem empty_subcommutative : isSubcommutative (∅ : TarskiSet.{u}) :=
  fun _ _ _ h => ((XBOOLE_0.empty_iff _).mp h).elim

/-- `REWRITE1:53` (`Th53`) — Uniqueness of normal forms under `with_UN_property`. -/
theorem th53 {R a b c : TarskiSet.{u}} (hR : RELAT_1.isRelation R) (hun : withUNProperty R)
    (hb : isNormalFormOf R a b) (hc : isNormalFormOf R a c) : b = c :=
  hun b c hb.1 hc.1 (th30 (th25 hR hb.2).2 (th25 hR hc.2).1)

/-- `REWRITE1:54` (`Th54`) — `nf(a, R) is_a_normal_form_of a, R`. -/
theorem th54 {R a : TarskiSet.{u}} (_hun : withUNProperty R) (hwn : isWeaklyNormalizing R) :
    isNormalFormOf R a (nf a R) :=
  def12 (if ha : a ∈ RELAT_1.field R then hwn a ha else th46 ha)

/-- `REWRITE1:55` (`Th55`) — Convertible elements have equal normal forms. -/
theorem th55 {R a b : TarskiSet.{u}} (hR : RELAT_1.isRelation R)
    (hun : withUNProperty R) (hwn : isWeaklyNormalizing R) (hconv : areConvertible R a b) :
    nf a R = nf b R := by
  have ha := th54 hun hwn (a := a)
  have hb := th54 hun hwn (a := b)
  exact hun (nf a R) (nf b R) ha.1 hb.1 (th30 (th25 hR ha.2).2 (th30 hconv (th25 hR hb.2).1))

/-- Registration (`REWRITE1` L1853, Newman's Lemma):
    `strongly-normalizing ∧ locally-confluent → confluent`. -/
theorem newman_lemma {R : TarskiSet.{u}} (hR : RELAT_1.isRelation R)
    (hsn : isStronglyNormalizing R) (hlc : isLocallyConfluent R) :
    isConfluent R := by
  have ⟨hirr, hcwf⟩ := stronglyNormalizing_irreflexive_coWellFounded hR hsn
  let P (a : TarskiSet.{u}) : Prop := ∀ b c, reduces R a b → reduces R a c → areConvergent R b c
  have hfirst_step : ∀ a b, reduces R a b → a ≠ b → ∃ x, TARSKI.pair a x ∈ R ∧ reduces R x b := by
    intro a b hab hne
    obtain ⟨p, hp, hp1, hpl⟩ := hab
    have hge1 := len_ge_one_of_nonempty hp.1 (isRedSequence_nonempty hp)
    have hne1 : FINSEQ_1.len p ≠ FUNCT_3.one := fun h1 => hne (by rw [← hp1, ← hpl, h1])
    have h2le : FUNCT_3.one +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len p :=
      (nat_lt_iff_add_one_le one_isNatural (FINSEQ_1.len_isNatural hp.1)).mp ⟨hge1, fun h => hne1 h.symm⟩
    have h1d : FUNCT_3.one ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨one_isNatural, XXREAL_0.le_refl (re one_isReal), hge1⟩
    have h2d : FUNCT_3.one +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨NAT_1.add_isNatural one_isNatural one_isNatural, NAT_1.th11 one_isNatural one_isNatural, h2le⟩
    have hld : FINSEQ_1.len p ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨FINSEQ_1.len_isNatural hp.1, hge1, XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hp.1)))⟩
    refine ⟨FUNCT_1.apply p (FUNCT_3.one +ᶜ FUNCT_3.one), hp1 ▸ hp.2.2 FUNCT_3.one one_isNatural h1d h2d, ?_⟩
    rw [← hpl]
    exact th17 hp (NAT_1.add_isNatural one_isNatural one_isNatural) (FINSEQ_1.len_isNatural hp.1) h2d hld h2le
  have hP_field : ∀ a, a ∈ RELAT_1.field R → P a :=
    sch2_coNoetherianInduction hR hcwf fun a ih b c hab hac => by
      by_cases hab_eq : a = b
      · rw [← hab_eq]; exact ⟨c, hac, th12 R c⟩
      · by_cases hac_eq : a = c
        · rw [← hac_eq]; exact ⟨b, th12 R b, hab⟩
        · obtain ⟨b1, hab1, hb1b⟩ := hfirst_step a b hab hab_eq
          obtain ⟨c1, hac1, hc1c⟩ := hfirst_step a c hac hac_eq
          have hne_b1 : a ≠ b1 := fun h => hirr a (RELAT_1.th15 hab1).1 (h ▸ hab1)
          have hne_c1 : a ≠ c1 := fun h => hirr a (RELAT_1.th15 hac1).1 (h ▸ hac1)
          obtain ⟨d, hb1d, hc1d⟩ := hlc a b1 c1 hab1 hac1
          obtain ⟨e, hbe, hde⟩ := ih b1 hab1 hne_b1 b d hb1b hb1d
          obtain ⟨f, hfe, hcf⟩ := ih c1 hac1 hne_c1 e c (th16 hc1d hde) hc1c
          exact ⟨f, th16 hbe hfe, hcf⟩
  intro b c ⟨a, hab, hac⟩
  by_cases ha : a ∈ RELAT_1.field R
  · exact hP_field a ha b c hab hac
  · rw [← th14 hab ha, ← th14 hac ha]; exact (th38 R a).1

/-! ## Complete relations, Hindley-Rosen, critical pairs, Completion (`Def25`–`Def28`, `Th56`–`Th65`) -/

/-- `REWRITE1:def 25` — `R is complete`. -/
def isComplete (R : TarskiSet.{u}) : Prop :=
  isConfluent R ∧ isStronglyNormalizing R

/-- Registrations (`REWRITE1` L1955): `complete ↔ confluent ∧ strongly-normalizing`. -/
theorem complete_iff (R : TarskiSet.{u}) :
    isComplete R ↔ isConfluent R ∧ isStronglyNormalizing R := Iff.rfl

/-- Registration (`REWRITE1` L1962): existence of a non-empty complete relation `{[0, 1]}`. -/
theorem exists_nonempty_complete :
    ∃ R : TarskiSet.{u}, RELAT_1.isRelation R ∧ R ≠ ∅ ∧ isComplete R := by
  let R : TarskiSet.{u} := TARSKI.singleton (TARSKI.pair (∅ : TarskiSet.{u}) FUNCT_3.one)
  have hR : RELAT_1.isRelation R := fun z hz => by rw [(TARSKI.def1 _ z).mp hz]; exact ⟨∅, FUNCT_3.one, rfl⟩
  have hmemR : TARSKI.pair (∅ : TarskiSet.{u}) FUNCT_3.one ∈ R := (TARSKI.def1 _ _).mpr rfl
  have hne : R ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hmemR)
  have hsub : isSubcommutative R := fun a b c hab hac => by
    have e1 := XTUPLE_0.th1 ((TARSKI.def1 _ _).mp hab)
    have e2 := XTUPLE_0.th1 ((TARSKI.def1 _ _).mp hac)
    exact ⟨FUNCT_3.one, Or.inr e1.2, Or.inr e2.2⟩
  have hsn : isStronglyNormalizing R := fun f _ => by
    by_cases h0 : TARSKI.pair (FUNCT_1.apply f ∅) (FUNCT_1.apply f (∅ +ᶜ FUNCT_3.one)) ∈ R
    · have e := XTUPLE_0.th1 ((TARSKI.def1 _ _).mp h0)
      rw [zero_add_r one_isReal] at e
      refine ⟨FUNCT_3.one, one_isNatural, fun h1 => ?_⟩
      have e1 := XTUPLE_0.th1 ((TARSKI.def1 _ _).mp h1)
      exact zero_lt_one.2 (e1.1.symm.trans e.2)
    · exact ⟨∅, zero_isNatural, h0⟩
  exact ⟨R, hR, hne, subcommutative_confluent hsub, hsn⟩

/-- `REWRITE1:56` (Hindley-Rosen Lemma) — Union of commuting Church-Rosser relations is Church-Rosser. -/
theorem th56 {R Q : TarskiSet.{u}} (hR : RELAT_1.isRelation R) (hQ : RELAT_1.isRelation Q)
    (hRcr : withChurchRosserProperty R) (hQcr : withChurchRosserProperty Q)
    (hcomm : commutes R Q) :
    withChurchRosserProperty (R ∪ Q) := by
  have hRc := churchRosser_confluent hR hRcr
  have hQc := churchRosser_confluent hQ hQcr
  have hRQ_rel := rel_union_isRelation hR hQ
  -- Step 1: R commutes with R ∪ Q (by induction on length of R∪Q-reduction)
  have hR_comm_RQ : commutes R (R ∪ Q) := fun a b c hab hac => by
    obtain ⟨p, hp, hp1, hpl⟩ := hac
    have hall : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len p →
        ∃ d, reduces (R ∪ Q) b d ∧ reduces R (FUNCT_1.apply p n) d := by
      refine NAT_1.sch_NatInd (fun n => FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len p →
          ∃ d, reduces (R ∪ Q) b d ∧ reduces R (FUNCT_1.apply p n) d) ?_ ?_
      · intro h10 _; exact (zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 h10)).elim
      · intro k hk ih _ hk1_le
        by_cases hk0 : k = ∅
        · rw [hk0, zero_add_r one_isReal, hp1]; exact ⟨b, th12 _ b, hab⟩
        · have h1k := nat_ge_one_of_ne_zero hk hk0
          have hk_le : k ≤ᵉ FINSEQ_1.len p :=
            le_trans_r ((nat_isReal hk)) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) (nat_isReal (FINSEQ_1.len_isNatural hp.1))
              (NAT_1.th11 hk one_isNatural) hk1_le
          obtain ⟨d, hbd, hpkd⟩ := ih h1k hk_le
          have hk_dom : k ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨hk, h1k, hk_le⟩
          have hk1_dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨NAT_1.add_isNatural hk one_isNatural,
            le_trans_r (one_isReal) ((nat_isReal hk)) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) h1k (NAT_1.th11 hk one_isNatural), hk1_le⟩
          rcases (XBOOLE_0.def3 _ _ _).mp (hp.2.2 k hk hk_dom hk1_dom) with hstepR | hstepQ
          · obtain ⟨e, hde, hk1e⟩ := hRc d _ ⟨_, hpkd, th15 hstepR⟩
            exact ⟨e, th16 hbd (th22 (XBOOLE_1.th7 (X := R) (Y := Q)) hde), hk1e⟩
          · obtain ⟨e, hde, hk1e⟩ := hcomm _ d _ hpkd (th15 hstepQ)
            exact ⟨e, th16 hbd (th22 (by rw [XBOOLE_0.union_comm]; exact XBOOLE_1.th7 (X := Q) (Y := R)) hde), hk1e⟩
    rw [← hpl]
    exact hall (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hp.1)
      (len_ge_one_of_nonempty hp.1 (isRedSequence_nonempty hp))
      (XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hp.1))))
  -- Step 2: Q commutes with R ∪ Q symmetrically
  have hQ_comm_RQ : commutes Q (R ∪ Q) := fun a b c hab hac => by
    obtain ⟨p, hp, hp1, hpl⟩ := hac
    have hall : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len p →
        ∃ d, reduces (R ∪ Q) b d ∧ reduces Q (FUNCT_1.apply p n) d := by
      refine NAT_1.sch_NatInd (fun n => FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len p →
          ∃ d, reduces (R ∪ Q) b d ∧ reduces Q (FUNCT_1.apply p n) d) ?_ ?_
      · intro h10 _; exact (zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 h10)).elim
      · intro k hk ih _ hk1_le
        by_cases hk0 : k = ∅
        · rw [hk0, zero_add_r one_isReal, hp1]; exact ⟨b, th12 _ b, hab⟩
        · have h1k := nat_ge_one_of_ne_zero hk hk0
          have hk_le : k ≤ᵉ FINSEQ_1.len p :=
            le_trans_r ((nat_isReal hk)) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) (nat_isReal (FINSEQ_1.len_isNatural hp.1))
              (NAT_1.th11 hk one_isNatural) hk1_le
          obtain ⟨d, hbd, hpkd⟩ := ih h1k hk_le
          have hk_dom : k ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨hk, h1k, hk_le⟩
          have hk1_dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨NAT_1.add_isNatural hk one_isNatural,
            le_trans_r (one_isReal) ((nat_isReal hk)) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) h1k (NAT_1.th11 hk one_isNatural), hk1_le⟩
          rcases (XBOOLE_0.def3 _ _ _).mp (hp.2.2 k hk hk_dom hk1_dom) with hstepR | hstepQ
          · obtain ⟨e, hde, hk1e⟩ := commutes_symm hcomm _ d _ hpkd (th15 hstepR)
            exact ⟨e, th16 hbd (th22 (XBOOLE_1.th7 (X := R) (Y := Q)) hde), hk1e⟩
          · obtain ⟨e, hde, hk1e⟩ := hQc d _ ⟨_, hpkd, th15 hstepQ⟩
            exact ⟨e, th16 hbd (th22 (by rw [XBOOLE_0.union_comm]; exact XBOOLE_1.th7 (X := Q) (Y := R)) hde), hk1e⟩
    rw [← hpl]
    exact hall (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hp.1)
      (len_ge_one_of_nonempty hp.1 (isRedSequence_nonempty hp))
      (XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hp.1))))
  -- Step 3: R ∪ Q is confluent via Th51, hence Church-Rosser
  have hRQ_conf : isConfluent (R ∪ Q) := (th51 (R ∪ Q)).mpr fun a b c hab hac => by
    rcases (XBOOLE_0.def3 _ _ _).mp hac with hRstep | hQstep
    · obtain ⟨d, hcd, hbd⟩ := hR_comm_RQ a c b (th15 hRstep) hab
      exact ⟨d, th22 (XBOOLE_1.th7 (X := R) (Y := Q)) hbd, hcd⟩
    · obtain ⟨d, hcd, hbd⟩ := hQ_comm_RQ a c b (th15 hQstep) hab
      exact ⟨d, th22 (by rw [XBOOLE_0.union_comm]; exact XBOOLE_1.th7 (X := Q) (Y := R)) hbd, hcd⟩
  exact (confluent_locallyConfluent_churchRosser hRQ_rel hRQ_conf).2

/-- `REWRITE1:57` — `R is confluent ↔ R[*] is locally-confluent`. -/
theorem th57 (R : TarskiSet.{u}) :
    isConfluent R ↔ isLocallyConfluent (FINSEQ_1.transClosure R) := by
  constructor
  · intro hc a b c hab hac
    obtain ⟨d, hbd, hcd⟩ := hc b c ⟨a, (th20 R a b).mpr (Or.inr hab), (th20 R a c).mpr (Or.inr hac)⟩
    exact ⟨d, (th21 R b d).mp hbd, (th21 R c d).mp hcd⟩
  · intro hlc b c ⟨a, hab, hac⟩
    rcases (th20 R a b).mp hab with rfl | hab'
    · exact ⟨c, hac, th12 R c⟩
    · rcases (th20 R a c).mp hac with rfl | hac'
      · exact ⟨b, th12 R b, hab⟩
      · obtain ⟨d, hbd, hcd⟩ := hlc a b c hab' hac'
        exact ⟨d, (th21 R b d).mpr hbd, (th21 R c d).mpr hcd⟩

/-- `REWRITE1:58` — `R is confluent ↔ R[*] is subcommutative`. -/
theorem th58 (R : TarskiSet.{u}) :
    isConfluent R ↔ isSubcommutative (FINSEQ_1.transClosure R) := by
  constructor
  · intro hc a b c hab hac
    obtain ⟨d, hbd, hcd⟩ := hc b c ⟨a, (th20 R a b).mpr (Or.inr hab), (th20 R a c).mpr (Or.inr hac)⟩
    exact ⟨d, ((th20 R b d).mp hbd).symm, ((th20 R c d).mp hcd).symm⟩
  · intro hsub
    exact (th57 R).mpr fun a b c hab hac => th44 (hsub a b c hab hac)

/-- `REWRITE1:def 26` — `R, Q are_equivalent`. -/
def areEquivalent (R Q : TarskiSet.{u}) : Prop :=
  ∀ a b, areConvertible R a b ↔ areConvertible Q a b

theorem areEquivalent_symm {R Q : TarskiSet.{u}} (h : areEquivalent R Q) : areEquivalent Q R :=
  fun a b => (h a b).symm

/-- `REWRITE1:def 27` — `a, b are_critical_wrt R`. -/
def areCritical (R a b : TarskiSet.{u}) : Prop :=
  areDivergent1 R a b ∧ ¬areConvergent R a b

/-- `REWRITE1:59` (`Th59`) — Critical pairs are convertible. -/
theorem th59 {R a b : TarskiSet.{u}} (hR : RELAT_1.isRelation R) (h : areCritical R a b) :
    areConvertible R a b :=
  th37 hR (Or.inr (th45 h.1))

/-- `REWRITE1:60` — No critical pairs implies locally confluent. -/
theorem th60 {R : TarskiSet.{u}} (h : ¬∃ a b, areCritical R a b) : isLocallyConfluent R :=
  fun a b c hab hac => Classical.byContradiction fun hnc =>
    h ⟨b, c, ⟨a, Or.inl hab, Or.inl hac⟩, hnc⟩

/-- `REWRITE1:61` — Adding critical pairs preserves convertibility equivalence. -/
theorem th61 {R Q : TarskiSet.{u}} (hR : RELAT_1.isRelation R) (hQ : RELAT_1.isRelation Q)
    (hcrit : ∀ a b, TARSKI.pair a b ∈ Q → areCritical R a b) :
    areEquivalent R (R ∪ Q) := by
  intro a b
  constructor
  · intro h
    have hsub : R ∪ RELAT_1.converse R ⊆ (R ∪ Q) ∪ RELAT_1.converse (R ∪ Q) := fun z hz => by
      rcases (XBOOLE_0.def3 _ _ z).mp hz with h1 | h2
      · exact (XBOOLE_0.def3 _ _ z).mpr (Or.inl ((XBOOLE_0.def3 _ _ z).mpr (Or.inl h1)))
      · obtain ⟨x, y, rfl⟩ := RELAT_1.converse_isRelation R z h2
        exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((mem_converse_iff (rel_union_isRelation hR hQ)).mpr
          ((XBOOLE_0.def3 _ _ _).mpr (Or.inl ((mem_converse_iff hR).mp h2)))))
    exact th22 hsub h
  · intro h
    obtain ⟨p, hp, hp1, hpl⟩ := h
    have hRQ := rel_union_isRelation hR hQ
    have hall : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len p →
        areConvertible R (FUNCT_1.apply p FUNCT_3.one) (FUNCT_1.apply p n) := by
      refine NAT_1.sch_NatInd (fun n => FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len p → areConvertible R (FUNCT_1.apply p FUNCT_3.one) (FUNCT_1.apply p n)) ?_ ?_
      · intro h10 _; exact (zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 h10)).elim
      · intro k hk ih _ hk1_le
        by_cases hk0 : k = ∅
        · rw [hk0, zero_add_r one_isReal]; exact th26 R _
        · have h1k := nat_ge_one_of_ne_zero hk hk0
          have hk_le : k ≤ᵉ FINSEQ_1.len p :=
            le_trans_r ((nat_isReal hk)) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) (nat_isReal (FINSEQ_1.len_isNatural hp.1))
              (NAT_1.th11 hk one_isNatural) hk1_le
          have hk_dom : k ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨hk, h1k, hk_le⟩
          have hk1_dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨NAT_1.add_isNatural hk one_isNatural,
            le_trans_r (one_isReal) ((nat_isReal hk)) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) h1k (NAT_1.th11 hk one_isNatural), hk1_le⟩
          have hstep_conv : areConvertible R (FUNCT_1.apply p k) (FUNCT_1.apply p (k +ᶜ FUNCT_3.one)) := by
            rcases (XBOOLE_0.def3 _ _ _).mp (hp.2.2 k hk hk_dom hk1_dom) with h1 | h2
            · rcases (XBOOLE_0.def3 _ _ _).mp h1 with h1R | h1Q
              · exact th29 hR h1R
              · exact th59 hR (hcrit _ _ h1Q)
            · rcases (XBOOLE_0.def3 _ _ _).mp ((mem_converse_iff hRQ).mp h2) with h2R | h2Q
              · exact th31 hR (th29 hR h2R)
              · exact th31 hR (th59 hR (hcrit _ _ h2Q))
          exact th30 (ih h1k hk_le) hstep_conv
    rw [← hp1, ← hpl]
    exact hall (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hp.1)
      (len_ge_one_of_nonempty hp.1 (isRedSequence_nonempty hp))
      (XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hp.1))))

/-- `REWRITE1:62` (`Th62`) — Every relation `R` has a complete equivalent relation `Q`
    with `field Q ⊆ field R`. -/
theorem th62 {R : TarskiSet.{u}} (hR : RELAT_1.isRelation R) :
    ∃ Q, RELAT_1.isRelation Q ∧ isComplete Q ∧ RELAT_1.field Q ⊆ RELAT_1.field R ∧
      ∀ a b, areConvertible R a b ↔ areConvergent Q a b := by
  -- Build equivalence classes of convertibility on field R as a family M of pairwise disjoint nonempty subsets
  let F := RELAT_1.field R
  let eqClass (x : TarskiSet.{u}) : TarskiSet.{u} :=
    Classical.choose (XBOOLE_0.sch_separation F (fun y => areConvertible R x y))
  have heqClass : ∀ x y, y ∈ eqClass x ↔ y ∈ F ∧ areConvertible R x y := fun x =>
    Classical.choose_spec (XBOOLE_0.sch_separation F (fun y => areConvertible R x y))
  obtain ⟨M, hM⟩ := XBOOLE_0.sch_separation (ZFMISC_1.bool F) (fun A => ∃ x, x ∈ F ∧ A = eqClass x)
  have hMne : ∀ A, A ∈ M → A ≠ ∅ := fun A hA => by
    obtain ⟨_, x, hxF, rfl⟩ := (hM A).mp hA
    exact fun h0 => (XBOOLE_0.empty_iff x).mp (h0 ▸ (heqClass x x).mpr ⟨hxF, th26 R x⟩)
  have hMdisj : ∀ A B, A ∈ M → B ∈ M → A ≠ B → XBOOLE_0.misses A B := fun A B hA hB hne => by
    obtain ⟨_, x, _, rfl⟩ := (hM A).mp hA
    obtain ⟨_, y, _, rfl⟩ := (hM B).mp hB
    apply TARSKI.th1; intro z; constructor
    · intro hz
      have ⟨hzA, hzB⟩ := (XBOOLE_0.def4 _ _ z).mp hz
      have hxz := ((heqClass x z).mp hzA).2
      have hyz := ((heqClass y z).mp hzB).2
      have hxy := th30 hxz (th31 hR hyz)
      have heq : eqClass x = eqClass y := TARSKI.th1 fun w => by
        rw [heqClass, heqClass]
        exact ⟨fun ⟨hw, hxw⟩ => ⟨hw, th30 (th31 hR hxy) hxw⟩, fun ⟨hw, hyw⟩ => ⟨hw, th30 hxy hyw⟩⟩
      exact (hne heq).elim
    · intro hz; exact ((XBOOLE_0.empty_iff z).mp hz).elim
  obtain ⟨X, hX⟩ := WELLORD2.th18 hMne hMdisj
  have hX_class : ∀ a, a ∈ F → ∃ x, X ∩ eqClass a = TARSKI.singleton x := fun a ha =>
    hX (eqClass a) ((hM (eqClass a)).mpr ⟨(ZFMISC_1.def1 F (eqClass a)).mpr fun y hy => ((heqClass a y).mp hy).1, a, ha, rfl⟩)
  -- Define Q = { [a, b] ∈ F × F | a ≠ b ∧ a,b are_convertible_wrt R ∧ b ∈ X }
  obtain ⟨Q, hQ⟩ := XBOOLE_0.sch_separation (ZFMISC_1.product F F)
    (fun z => ∃ a b, z = TARSKI.pair a b ∧ a ≠ b ∧ areConvertible R a b ∧ b ∈ X)
  have hQ_rel : RELAT_1.isRelation Q := fun z hz => by
    obtain ⟨_, a, b, rfl, _⟩ := (hQ z).mp hz; exact ⟨a, b, rfl⟩
  have hQ_iff : ∀ a b, TARSKI.pair a b ∈ Q ↔ a ∈ F ∧ b ∈ F ∧ a ≠ b ∧ areConvertible R a b ∧ b ∈ X := fun a b => by
    rw [hQ, ZFMISC_1.th87]
    constructor
    · rintro ⟨⟨ha, hb⟩, x, y, heq, hne, hc, hyX⟩
      have ⟨e1, e2⟩ := XTUPLE_0.th1 heq; exact ⟨ha, hb, e1 ▸ e2 ▸ hne, e1 ▸ e2 ▸ hc, e2 ▸ hyX⟩
    · rintro ⟨ha, hb, hne, hc, hbX⟩; exact ⟨⟨ha, hb⟩, a, b, rfl, hne, hc, hbX⟩
  have hQ_field : RELAT_1.field Q ⊆ F := fun x hx => by
    rcases (XBOOLE_0.def3 _ _ x).mp hx with hd | hr
    · obtain ⟨y, hy⟩ := (RELAT_1.dom_iff Q x).mp hd; exact ((hQ_iff x y).mp hy).1
    · obtain ⟨y, hy⟩ := (RELAT_1.rng_iff Q x).mp hr; exact ((hQ_iff y x).mp hy).2.1
  -- Q is functional (at most one outgoing edge, to the unique representative in X), hence subcommutative & confluent!
  have hQ_uniq : ∀ a b c, TARSKI.pair a b ∈ Q → TARSKI.pair a c ∈ Q → b = c := fun a b c hab hac => by
    have ⟨haF, hbF, _, hconv_ab, hbX⟩ := (hQ_iff a b).mp hab
    have ⟨_, hcF, _, hconv_ac, hcX⟩ := (hQ_iff a c).mp hac
    obtain ⟨x, hx⟩ := hX_class a haF
    have hb_eq : b = x := (TARSKI.def1 x b).mp (hx ▸ (XBOOLE_0.def4 _ _ b).mpr ⟨hbX, (heqClass a b).mpr ⟨hbF, hconv_ab⟩⟩)
    have hc_eq : c = x := (TARSKI.def1 x c).mp (hx ▸ (XBOOLE_0.def4 _ _ c).mpr ⟨hcX, (heqClass a c).mpr ⟨hcF, hconv_ac⟩⟩)
    exact hb_eq.trans hc_eq.symm
  have hQ_conf : isConfluent Q := subcommutative_confluent fun a b c hab hac =>
    ⟨b, Or.inr rfl, Or.inr (hQ_uniq a b c hab hac).symm⟩
  -- Every Q-step lands in X, and elements of X have no outgoing Q-edges (every path has length ≤ 1!), so Q is strongly normalizing!
  have hQ_no_two : ∀ a b c, TARSKI.pair a b ∈ Q → TARSKI.pair b c ∈ Q → False := fun a b c hab hbc => by
    have ⟨haF, hbF, _, hconv_ab, hbX⟩ := (hQ_iff a b).mp hab
    have ⟨_, hcF, hne_bc, hconv_bc, hcX⟩ := (hQ_iff b c).mp hbc
    obtain ⟨x, hx⟩ := hX_class b hbF
    have hb_eq : b = x := (TARSKI.def1 x b).mp (hx ▸ (XBOOLE_0.def4 _ _ b).mpr ⟨hbX, (heqClass b b).mpr ⟨hbF, th26 R b⟩⟩)
    have hc_eq : c = x := (TARSKI.def1 x c).mp (hx ▸ (XBOOLE_0.def4 _ _ c).mpr ⟨hcX, (heqClass b c).mpr ⟨hcF, hconv_bc⟩⟩)
    exact hne_bc (hb_eq.trans hc_eq.symm)
  have hQ_sn : isStronglyNormalizing Q := fun f _ => by
    by_cases h0 : TARSKI.pair (FUNCT_1.apply f ∅) (FUNCT_1.apply f (∅ +ᶜ FUNCT_3.one)) ∈ Q
    · rw [zero_add_r one_isReal] at h0
      exact ⟨FUNCT_3.one, one_isNatural, fun h1 => hQ_no_two _ _ _ h0 h1⟩
    · exact ⟨∅, zero_isNatural, h0⟩
  -- Every Q-reduction preserves R-convertibility
  have hQ_imp_R : ∀ a b, reduces Q a b → areConvertible R a b := fun a b hab => by
    obtain ⟨p, hp, hp1, hpl⟩ := hab
    have hall : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len p →
        areConvertible R (FUNCT_1.apply p FUNCT_3.one) (FUNCT_1.apply p n) := by
      refine NAT_1.sch_NatInd (fun n => FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len p → areConvertible R (FUNCT_1.apply p FUNCT_3.one) (FUNCT_1.apply p n)) ?_ ?_
      · intro h10 _; exact (zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 h10)).elim
      · intro k hk ih _ hk1_le
        by_cases hk0 : k = ∅
        · rw [hk0, zero_add_r one_isReal]; exact th26 R _
        · have h1k := nat_ge_one_of_ne_zero hk hk0
          have hk_le : k ≤ᵉ FINSEQ_1.len p :=
            le_trans_r ((nat_isReal hk)) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) (nat_isReal (FINSEQ_1.len_isNatural hp.1))
              (NAT_1.th11 hk one_isNatural) hk1_le
          have hk_dom : k ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨hk, h1k, hk_le⟩
          have hk1_dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨NAT_1.add_isNatural hk one_isNatural,
            le_trans_r (one_isReal) ((nat_isReal hk)) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) h1k (NAT_1.th11 hk one_isNatural), hk1_le⟩
          exact th30 (ih h1k hk_le) ((hQ_iff _ _).mp (hp.2.2 k hk hk_dom hk1_dom)).2.2.2.1
    rw [← hp1, ← hpl]
    exact hall (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hp.1)
      (len_ge_one_of_nonempty hp.1 (isRedSequence_nonempty hp))
      (XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hp.1))))
  refine ⟨Q, hQ_rel, ⟨hQ_conf, hQ_sn⟩, hQ_field, fun a b => ⟨fun hconv => ?_, fun ⟨c, hac, hbc⟩ => th30 (hQ_imp_R a c hac) (th31 hR (hQ_imp_R b c hbc))⟩⟩
  by_cases hab : a = b
  · rw [hab]; exact (th38 Q b).1
  · have ⟨haF, hbF⟩ := th32 hR hconv hab
    obtain ⟨x, hx⟩ := hX_class a haF
    have hx_mem : x ∈ X ∩ eqClass a := hx.symm ▸ (TARSKI.def1 x x).mpr rfl
    have ⟨hxX, hx_cl⟩ := (XBOOLE_0.def4 _ _ x).mp hx_mem
    have ⟨hxF, hax_conv⟩ := (heqClass a x).mp hx_cl
    have hbx_conv : areConvertible R b x := th30 (th31 hR hconv) hax_conv
    refine ⟨x, ?_, ?_⟩
    · by_cases hax : a = x
      · rw [hax]; exact th12 Q x
      · exact th15 ((hQ_iff a x).mpr ⟨haF, hxF, hax, hax_conv, hxX⟩)
    · by_cases hbx : b = x
      · rw [hbx]; exact th12 Q x
      · exact th15 ((hQ_iff b x).mpr ⟨hbF, hxF, hbx, hbx_conv, hxX⟩)

/-- `REWRITE1:def 28` — `C is Completion of R`. -/
def isCompletion (R C : TarskiSet.{u}) : Prop :=
  RELAT_1.isRelation C ∧ isComplete C ∧
  ∀ a b, areConvertible R a b ↔ areConvergent C a b

theorem isCompletion_exists {R : TarskiSet.{u}} (hR : RELAT_1.isRelation R) :
    ∃ C, isCompletion R C := by
  obtain ⟨Q, hQ, hcomp, _, hiff⟩ := th62 hR
  exact ⟨Q, hQ, hcomp, hiff⟩

/-- `REWRITE1:63` — Every completion of `R` is equivalent to `R`. -/
theorem th63 {R C : TarskiSet.{u}} (hC : isCompletion R C) : areEquivalent R C := fun a b => by
  have hCR := (confluent_locallyConfluent_churchRosser hC.1 hC.2.1.1).2
  exact ⟨fun h => th37 hC.1 (Or.inl ((hC.2.2 a b).mp h)), fun h => (hC.2.2 a b).mpr (hCR a b h)⟩

/-- `REWRITE1:64` — Any complete relation equivalent to `R` is a completion of `R`. -/
theorem th64 {R Q : TarskiSet.{u}} (hQ : RELAT_1.isRelation Q) (hcomp : isComplete Q)
    (heq : areEquivalent R Q) : isCompletion R Q :=
  ⟨hQ, hcomp, fun a b =>
    ⟨fun h => (confluent_locallyConfluent_churchRosser hQ hcomp.1).2 a b ((heq a b).mp h),
     fun h => (heq a b).mpr (th37 hQ (Or.inl h))⟩⟩

/-- `REWRITE1:65` — For a completion `C` of `R`, `a, b are_convertible_wrt R ↔ nf(a, C) = nf(b, C)`. -/
theorem th65 {R C a b : TarskiSet.{u}} (hC : isCompletion R C) :
    areConvertible R a b ↔ nf a C = nf b C := by
  have hCR := (confluent_locallyConfluent_churchRosser hC.1 hC.2.1.1).2
  have hUN := withNFProperty_withUNProperty (churchRosser_withNFProperty hCR)
  have hWN := stronglyNormalizing_weaklyNormalizing hC.1 hC.2.1.2
  constructor
  · intro h
    exact th55 hC.1 hUN hWN ((th63 hC a b).mp h)
  · intro hnf
    have ha := th54 hUN hWN (a := a)
    have hb := th54 hUN hWN (a := b)
    exact (hC.2.2 a b).mpr ⟨nf a C, ha.2, hnf ▸ hb.2⟩

end REWRITE1
