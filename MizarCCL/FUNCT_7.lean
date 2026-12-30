module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ENUMSET1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_4
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.NAT_D
public import MizarCCL.CARD_1
public import MizarCCL.FINSET_1
public import MizarCCL.CLASSES1
public import MizarCCL.PBOOLE
public import MizarCCL.FUNCT_3
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_5
public import MizarCCL.RFINSEQ
public import MizarCCL.VALUED_1
public import MizarCCL.REWRITE1

/-!
# FUNCT_7 — Miscellaneous Facts about Functions

Translation of Mizar MML article `FUNCT_7` (`vendor/mml/funct_7.miz`,
by Grzegorz Bancerek and Andrzej Trybulec, January 12, 1996) — index 109
in the MizarCCL translation order.

Covers:
- Preliminaries on function composition, images, overrides, `INT ≠ INT*`,
  downward-closed subsets of `NAT`, maximal elements of finite families,
  and `Function-yielding` finite sequences (`th1`–`th23`, `sch1`–`sch5`, `reg1`–`reg6`)
- `In(x, y)` (`def1`, `th24`), `equalOutside` (`def2`, `th25`–`th29`),
  point update `update f i x` (`f +* (i, x)`, `def3`, `th30`–`th38`, `reg7`, redef)
- Composition `compose(p, X)` (`def4`) and application `apply(p, x)` (`def5`),
  `firstdom` (`def6`), `lastrng` (`def7`), `FuncSeq-like` / `FuncSequence`
  (`def8`–`def10`, `th39`–`th67`, `reg8`–`reg12`, redef)
- Relation and function iteration `iter(R, n)` (`def11`, `reg13`–`reg14`, `th68`–`th88`)
- Further update lemmas, `Swap(F, x, y)` (`def12`, `reg15`, `th89`–`th117`, `sch6`)
- `followedBy` (`def13`), `followedBy2` (`def14`), `th118`–`th139`, `reg16`–`reg18`, redefs
-/

@[expose] public section

namespace FUNCT_7

open Classical

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:65 " -' " => XREAL_0.subPlus
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Local helpers -/

private theorem rc {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  XREAL_0.real_isComplex hx

private theorem re {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  XXREAL_0.real_isExtReal hx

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

private theorem two_eq_one_add_one : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one :=
  NAT_1.th38 one_isNatural

private theorem two_isNatural : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) :=
  two_eq_one_add_one ▸ NAT_1.add_isNatural one_isNatural one_isNatural

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  NUMBERS.NAT_sub_REAL n ((ORDINAL1.def12 n).mp hn)

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := nat_isReal zero_isNatural
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := nat_isReal one_isNatural
private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) := nat_isReal two_isNatural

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
    a +ᶜ b = b +ᶜ a := XCMPLX_0.add_comm (rc ha) (rc hb)

private theorem add_assoc_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    (a +ᶜ b) +ᶜ c = a +ᶜ (b +ᶜ c) := (XCMPLX_1.th1 (rc ha) (rc hb) (rc hc)).symm

private theorem add_sub_c {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a +ᶜ b) -ᶜ b = a := (XCMPLX_1.th26 (rc ha) (rc hb)).symm

private theorem add_sub_left_c {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a +ᶜ b) -ᶜ a = b := by rw [add_comm_r ha hb]; exact add_sub_c hb ha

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
    RELAT_1.dom f = FINSEQ_1.Seg (FINSEQ_1.len f) := (FINSEQ_1.def3 hf).symm

private theorem mem_dom_iff {f k : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    k ∈ RELAT_1.dom f ↔ ORDINAL1.isNatural k ∧ FUNCT_3.one ≤ᵉ k ∧ k ≤ᵉ FINSEQ_1.len f := by
  rw [dom_eq_seg hf, FINSEQ_1.def1]
  exact ⟨fun ⟨h1, h2⟩ => ⟨(ORDINAL1.def12 k).mpr h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(ORDINAL1.def12 k).mp h1, h2⟩⟩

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

private theorem pairSeq_len (x y : TarskiSet.{u}) :
    FINSEQ_1.len (FINSEQ_1.pairSeq x y) = XCMPLX_1.two :=
  ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x y)).mp rfl).1.trans num2_eq_two

private theorem pairSeq_fst (x y : TarskiSet.{u}) :
    FUNCT_1.apply (FINSEQ_1.pairSeq x y) FUNCT_3.one = x :=
  ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x y)).mp rfl).2.1

private theorem pairSeq_snd (x y : TarskiSet.{u}) :
    FUNCT_1.apply (FINSEQ_1.pairSeq x y) XCMPLX_1.two = y :=
  num2_eq_two ▸ ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x y)).mp rfl).2.2

private theorem dom_empty_eq : RELAT_1.dom (∅ : TarskiSet.{u}) = ∅ :=
  TARSKI.th1 fun x => ⟨fun h => let ⟨_, hy⟩ := (RELAT_1.dom_iff ∅ x).mp h; ((XBOOLE_0.empty_iff _).mp hy).elim, fun h => ((XBOOLE_0.empty_iff x).mp h).elim⟩

private theorem rng_empty_eq : RELAT_1.rng (∅ : TarskiSet.{u}) = ∅ :=
  TARSKI.th1 fun x => ⟨fun h => let ⟨_, hy⟩ := (RELAT_1.rng_iff ∅ x).mp h; ((XBOOLE_0.empty_iff _).mp hy).elim, fun h => ((XBOOLE_0.empty_iff x).mp h).elim⟩

private theorem rel_eq_empty_of_dom_empty {R : TarskiSet.{u}} (hR : RELAT_1.isRelation R)
    (hdom : RELAT_1.dom R = ∅) : R = ∅ := by
  apply TARSKI.th1; intro z; constructor
  · intro hz; obtain ⟨x, y, rfl⟩ := hR z hz
    exact ((XBOOLE_0.empty_iff x).mp (hdom ▸ (RELAT_1.dom_iff R x).mpr ⟨y, hz⟩)).elim
  · intro hz; exact ((XBOOLE_0.empty_iff z).mp hz).elim

private theorem dotArrow_dom (x y : TarskiSet.{u}) :
    RELAT_1.dom (FUNCOP_1.dotArrow x y) = TARSKI.singleton x :=
  (FUNCOP_1.th13 (TARSKI.singleton x) y).1

private theorem dotArrow_apply (x y : TarskiSet.{u}) :
    FUNCT_1.apply (FUNCOP_1.dotArrow x y) x = y :=
  FUNCOP_1.th7 ((TARSKI.def1 x x).mpr rfl)

private theorem dotArrow_isFunction (x y : TarskiSet.{u}) :
    FUNCT_1.isFunction (FUNCOP_1.dotArrow x y) :=
  FUNCOP_1.mapsTo_isFunction (TARSKI.singleton x) y


private theorem dom_id_eq (X : TarskiSet.{u}) : RELAT_1.dom (RELAT_1.id X) = X := by
  apply TARSKI.th1; intro x; rw [RELAT_1.dom_iff]
  exact ⟨fun ⟨y, h⟩ => ((RELAT_1.def10 X x y).mp h).1, fun hx => ⟨x, (RELAT_1.def10 X x x).mpr ⟨hx, rfl⟩⟩⟩

private theorem rng_id_eq (X : TarskiSet.{u}) : RELAT_1.rng (RELAT_1.id X) = X := by
  apply TARSKI.th1; intro y; rw [RELAT_1.rng_iff]
  exact ⟨fun ⟨x, h⟩ => ((RELAT_1.def10 X x y).mp h).2 ▸ ((RELAT_1.def10 X x y).mp h).1,
         fun hy => ⟨y, (RELAT_1.def10 X y y).mpr ⟨hy, rfl⟩⟩⟩

private theorem mk_isFunctionOf {f X Y : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hdom : RELAT_1.dom f = X) (hrng : RELAT_1.rng f ⊆ Y) :
    FUNCT_2.isFunctionOf f X Y := by
  have hrel : RELSET_1.isRelationOf f X Y := fun z hz => by
    obtain ⟨a, b, rfl⟩ := hf.1 z hz
    exact ZFMISC_1.th87.mpr ⟨hdom ▸ (RELAT_1.dom_iff f a).mpr ⟨b, hz⟩, hrng b ((RELAT_1.rng_iff f b).mpr ⟨a, hz⟩)⟩
  refine ⟨⟨hf, hrel⟩, fun _ => hdom, fun hY => ?_⟩
  apply TARSKI.th1; intro z; constructor
  · intro hz; obtain ⟨a, b, rfl⟩ := hf.1 z hz
    exact ((XBOOLE_0.empty_iff b).mp (hY ▸ hrng b ((RELAT_1.rng_iff f b).mpr ⟨a, hz⟩))).elim
  · intro hz; exact ((XBOOLE_0.empty_iff z).mp hz).elim

private theorem functionOf_dom_eq {f X Y : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) (hY : Y ≠ ∅) : RELAT_1.dom f = X :=
  hf.2.1 hY

private theorem override_isFunction_f {f g : TarskiSet.{u}}
    (_hf : FUNCT_1.isFunction f) (_hg : FUNCT_1.isFunction g) :
    FUNCT_1.isFunction (FUNCT_4.override f g) :=
  FUNCT_4.override_isFunction f g

private theorem override_dom_f {f g : TarskiSet.{u}}
    (_hf : FUNCT_1.isFunction f) (_hg : FUNCT_1.isFunction g) :
    RELAT_1.dom (FUNCT_4.override f g) = RELAT_1.dom f ∪ RELAT_1.dom g :=
  (FUNCT_4.def1 f g).2.1

private theorem override_apply_not_mem {f g x : TarskiSet.{u}}
    (_hf : FUNCT_1.isFunction f) (_hg : FUNCT_1.isFunction g) (hx : x ∉ RELAT_1.dom g) :
    FUNCT_1.apply (FUNCT_4.override f g) x = FUNCT_1.apply f x :=
  FUNCT_4.th11 hx

private theorem override_apply_mem {f g x : TarskiSet.{u}}
    (_hf : FUNCT_1.isFunction f) (_hg : FUNCT_1.isFunction g) (hx : x ∈ RELAT_1.dom g) :
    FUNCT_1.apply (FUNCT_4.override f g) x = FUNCT_1.apply g x :=
  FUNCT_4.th13 hx

private theorem comp_dom_iff {f g x : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (_hg : FUNCT_1.isFunction g) :
    x ∈ RELAT_1.dom (RELAT_1.comp f g) ↔ x ∈ RELAT_1.dom f ∧ FUNCT_1.apply f x ∈ RELAT_1.dom g :=
  FUNCT_1.th11 hf.2

private theorem comp_apply_eq {f g x : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) (hx : x ∈ RELAT_1.dom (RELAT_1.comp f g)) :
    FUNCT_1.apply (RELAT_1.comp f g) x = FUNCT_1.apply g (FUNCT_1.apply f x) :=
  FUNCT_1.th12 hf.2 hg.2 hx

private theorem comp_assoc_r {P R Q : TarskiSet.{u}} :
    RELAT_1.comp (RELAT_1.comp P R) Q = RELAT_1.comp P (RELAT_1.comp R Q) :=
  RELAT_1.th36

private theorem mem_Funcs_iff {A B f : TarskiSet.{u}} :
    f ∈ FUNCT_2.Funcs A B ↔ FUNCT_1.isFunction f ∧ RELAT_1.dom f = A ∧ RELAT_1.rng f ⊆ B := by
  rw [FUNCT_2.def2]
  exact ⟨by rintro ⟨g, hg, rfl, hd, hr⟩; exact ⟨hg, hd, hr⟩, fun ⟨hf, hd, hr⟩ => ⟨f, hf, rfl, hd, hr⟩⟩

private theorem one_mem_dom_singleton (x : TarskiSet.{u}) :
    FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq x) := by
  rw [dom_eq_seg (FINSEQ_1.singletonSeq_isFinSequence x), singleton_len]
  exact (FINSEQ_1.def1 _ _).mpr ⟨(ORDINAL1.def12 _).mp one_isNatural, XXREAL_0.le_refl (re one_isReal), XXREAL_0.le_refl (re one_isReal)⟩

private theorem drop_len {f n : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hn : ORDINAL1.isNatural n) (hle : n ≤ᵉ FINSEQ_1.len f) :
    FINSEQ_1.len (RFINSEQ.drop f n) = FINSEQ_1.len f -ᶜ n :=
  (RFINSEQ.def1_pos hf hn hle).1

private theorem mul_one_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ FUNCT_3.one = a := by
  rw [XCMPLX_0.mul_real ha one_isReal]
  exact ARYTM_0.th19 ((XREAL_0.def1 a).mp ha) ((XREAL_0.def1 _).mp one_isReal) rfl

private theorem mul_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ ∅ = ∅ := by
  rw [XCMPLX_0.mul_real ha zero_isReal]
  exact ARYTM_0.th12 ((XREAL_0.def1 a).mp ha) ((XREAL_0.def1 _).mp zero_isReal) rfl

private theorem mul_add_r {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    a *ᶜ (b +ᶜ c) = a *ᶜ b +ᶜ a *ᶜ c :=
  XCMPLX_1.th8 (rc ha) (rc hb) (rc hc)

private theorem drop_apply {f n m : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hn : ORDINAL1.isNatural n) (hle : n ≤ᵉ FINSEQ_1.len f) (hm : m ∈ RELAT_1.dom (RFINSEQ.drop f n)) :
    FUNCT_1.apply (RFINSEQ.drop f n) m = FUNCT_1.apply f (m +ᶜ n) :=
  (RFINSEQ.def1_pos hf hn hle).2 m hm

/-! ## Preliminaries (`Th1`–`Th23`, `Sch1`–`Sch5`, `Reg1`–`Reg6`) -/

/-- `FUNCT_7:1` — `rng f ⊆ X → (id X) * f = f`. -/
theorem th1 {f X : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hrng : RELAT_1.rng f ⊆ X) :
    RELAT_1.comp f (RELAT_1.id X) = f := by
  have hid := FUNCT_1.id_isFunction X
  have hcomp := FUNCT_1.comp_isFunction hf hid
  refine FUNCT_1.th2 hcomp hf ?_ fun x hx => ?_
  · apply TARSKI.th1; intro x
    rw [comp_dom_iff hf hid, dom_id_eq _]
    exact ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, hrng _ ((FUNCT_1.def3 hf.2).mpr ⟨x, hx, rfl⟩)⟩⟩
  · have hx_f : x ∈ RELAT_1.dom f := ((comp_dom_iff hf hid).mp hx).1
    rw [comp_apply_eq hf hid hx, FUNCT_1.th18 (hrng _ ((FUNCT_1.def3 hf.2).mpr ⟨x, hx_f, rfl⟩))]

/-- `FUNCT_7:2` — For injective `f : X → Y`, `C ⊆ f.:B → f"C ⊆ B`. -/
theorem th2 {X Y f B C : TarskiSet.{u}} (_hY : Y ≠ ∅) (hf : FUNCT_2.isFunctionOf f X Y)
    (h11 : FUNCT_1.isOneToOne f) (_hB : B ⊆ X) (_hC : C ⊆ Y) (hCB : C ⊆ RELAT_1.image f B) :
    RELAT_1.invimage f C ⊆ B := by
  intro x hx
  obtain ⟨y, hxy, hyC⟩ := (RELAT_1.def14 f C x).mp hx
  obtain ⟨x', hx'y, hx'B⟩ := (RELAT_1.def13 f B y).mp (hCB y hyC)
  have hx_eq : x = x' := h11 x x' ((RELAT_1.dom_iff f x).mpr ⟨y, hxy⟩) ((RELAT_1.dom_iff f x').mpr ⟨y, hx'y⟩)
    (((FUNCT_1.th1 hf.1.1.2).mp hxy).2.symm.trans ((FUNCT_1.th1 hf.1.1.2).mp hx'y).2)
  exact hx_eq ▸ hx'B

/-- `FUNCT_7:3` (`Th3`) — For injective `f : X → Y`, `f.x ∈ f.:A → x ∈ A`. -/
theorem th3 {X Y f x A : TarskiSet.{u}} (_hX : X ≠ ∅) (hY : Y ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f X Y) (h11 : FUNCT_1.isOneToOne f)
    (hx : x ∈ X) (_hA : A ⊆ X) (hfx : FUNCT_1.apply f x ∈ RELAT_1.image f A) : x ∈ A := by
  have hdom : RELAT_1.dom f = X := functionOf_dom_eq hf hY
  obtain ⟨a, hafx, haA⟩ := (RELAT_1.def13 f A _).mp hfx
  have ha_dom : a ∈ RELAT_1.dom f := (RELAT_1.dom_iff f a).mpr ⟨_, hafx⟩
  have hfa : FUNCT_1.apply f a = FUNCT_1.apply f x := ((FUNCT_1.th1 hf.1.1.2).mp hafx).2.symm
  have heq : a = x := h11 a x ha_dom (hdom ▸ hx) hfa
  exact heq ▸ haA

/-- `FUNCT_7:4` (`Th4`) — For injective `f : X → Y`, `f.x ∈ f.:A \ B → x ∈ A \ f"B`. -/
theorem th4 {X Y f x A B : TarskiSet.{u}} (hX : X ≠ ∅) (hY : Y ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f X Y) (h11 : FUNCT_1.isOneToOne f)
    (hx : x ∈ X) (hA : A ⊆ X) (_hB : B ⊆ Y)
    (hfx : FUNCT_1.apply f x ∈ RELAT_1.image f A \ B) :
    x ∈ A \ RELAT_1.invimage f B := by
  have ⟨h1, h2⟩ := (XBOOLE_0.def5 _ _ _).mp hfx
  refine (XBOOLE_0.def5 _ _ _).mpr ⟨th3 hX hY hf h11 hx hA h1, fun hxB => ?_⟩
  obtain ⟨y, hxy, hyB⟩ := (RELAT_1.def14 f B x).mp hxB
  have hy_eq : y = FUNCT_1.apply f x := ((FUNCT_1.th1 hf.1.1.2).mp hxy).2
  exact h2 (hy_eq ▸ hyB)

/-- `FUNCT_7:5` — For injective `f : X → Y`, `y ∈ f.:A \ B → f".y ∈ A \ f"B`. -/
theorem th5 {X Y f y A B : TarskiSet.{u}} (hX : X ≠ ∅) (hY : Y ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f X Y) (h11 : FUNCT_1.isOneToOne f)
    (_hy : y ∈ Y) (hA : A ⊆ X) (hB : B ⊆ Y)
    (hyAB : y ∈ RELAT_1.image f A \ B) :
    FUNCT_1.apply (FUNCT_1.inv f) y ∈ A \ RELAT_1.invimage f B := by
  have ⟨hyA, _⟩ := (XBOOLE_0.def5 _ _ _).mp hyAB
  obtain ⟨x, hxy, hxA⟩ := (RELAT_1.def13 f A y).mp hyA
  have hx_dom : x ∈ RELAT_1.dom f := (RELAT_1.dom_iff f x).mpr ⟨y, hxy⟩
  have hfx_eq : FUNCT_1.apply f x = y := ((FUNCT_1.th1 hf.1.1.2).mp hxy).2.symm
  have hinv : FUNCT_1.apply (FUNCT_1.inv f) y = x := by
    rw [← hfx_eq]; exact (FUNCT_1.th34 hf.1.1 h11 hx_dom).1
  rw [hinv]
  exact th4 hX hY hf h11 (hA x hxA) hA hB (hfx_eq.symm ▸ hyAB)

/-- `FUNCT_7:6` (`Th6`) — `a ∈ dom f → f | {a} = a .--> f.a`. -/
theorem th6 {f a : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (ha : a ∈ RELAT_1.dom f) :
    RELAT_1.restrict f (TARSKI.singleton a) = FUNCOP_1.dotArrow a (FUNCT_1.apply f a) := by
  have hres := (FUNCT_1.restrict_isFunction hf (X := TARSKI.singleton a))
  refine FUNCT_1.th2 hres (dotArrow_isFunction a (FUNCT_1.apply f a)) ?_ fun x hx => ?_
  · rw [RELAT_1.th61 (R := f) (X := TARSKI.singleton a), dotArrow_dom]
    apply TARSKI.th1; intro x
    rw [XBOOLE_0.def4, TARSKI.def1]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ ha, h⟩⟩
  · have hxa : x = a := (TARSKI.def1 a x).mp (((XBOOLE_0.def4 _ _ x).mp ((RELAT_1.th61 (R := f) (X := TARSKI.singleton a)) ▸ hx)).2)
    rw [hxa, FUNCT_1.th49 hf.2 ((TARSKI.def1 a a).mpr rfl), dotArrow_apply]

/-- Registration 1 (`FUNCT_7` L135): `x .--> y` is non-empty. -/
theorem dotArrow_nonempty (x y : TarskiSet.{u}) : FUNCOP_1.dotArrow x y ≠ ∅ := by
  intro h0
  have hmem : x ∈ RELAT_1.dom (FUNCOP_1.dotArrow x y) := by rw [dotArrow_dom]; exact (TARSKI.def1 x x).mpr rfl
  rw [h0, dom_empty_eq] at hmem; exact (XBOOLE_0.empty_iff x).mp hmem

/-- Registration 2 (`FUNCT_7` L141): `(x, y) --> (a, b)` is non-empty. -/
theorem pairMapsTo_nonempty (x y a b : TarskiSet.{u}) : FUNCT_4.pairMapsTo x y a b ≠ ∅ := by
  intro h0
  have hdom : RELAT_1.dom (FUNCT_4.pairMapsTo x y a b) = TARSKI.upair x y := (FUNCT_4.th62 x y a b).1
  have hmem : x ∈ RELAT_1.dom (FUNCT_4.pairMapsTo x y a b) := by rw [hdom]; exact (TARSKI.def2 x y x).mpr (Or.inl rfl)
  rw [h0, dom_empty_eq] at hmem; exact (XBOOLE_0.empty_iff x).mp hmem

/-- `FUNCT_7:7` (`Th7`) — For ManySortedSet `M` of `I`, `i ∈ I → i .--> M.i = M | {i}`. -/
theorem th7 {I M i : TarskiSet.{u}} (hM : PBOOLE.isManySortedSet I M) (hi : i ∈ I) :
    FUNCOP_1.dotArrow i (FUNCT_1.apply M i) = RELAT_1.restrict M (TARSKI.singleton i) :=
  (th6 hM.1 (hM.2.symm ▸ hi)).symm

/-- `FUNCT_7:8` — For ManySortedSet `M` of `[:I, J:]`, `(i, j) :-> M.(i, j) = M | [:{i}, {j}:]`. -/
theorem th8 {I J M i j : TarskiSet.{u}} (hM : PBOOLE.isManySortedSet (ZFMISC_1.product I J) M)
    (hi : i ∈ I) (hj : j ∈ J) :
    FUNCOP_1.mapsTo2 i j (FUNCT_1.apply M (TARSKI.pair i j)) =
    RELAT_1.restrict M (ZFMISC_1.product (TARSKI.singleton i) (TARSKI.singleton j)) := by
  have hprod : ZFMISC_1.product (TARSKI.singleton i) (TARSKI.singleton j) = TARSKI.singleton (TARSKI.pair i j) := by
    apply TARSKI.th1; intro z; constructor
    · intro hz
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ z).mp hz
      rw [(TARSKI.def1 i a).mp ha, (TARSKI.def1 j b).mp hb]; exact (TARSKI.def1 _ _).mpr rfl
    · intro hz
      rw [(TARSKI.def1 _ z).mp hz]
      exact ZFMISC_1.th87.mpr ⟨(TARSKI.def1 i i).mpr rfl, (TARSKI.def1 j j).mpr rfl⟩
  rw [hprod]
  have hij : TARSKI.pair i j ∈ RELAT_1.dom M := hM.2.symm ▸ ZFMISC_1.th87.mpr ⟨hi, hj⟩
  unfold FUNCOP_1.mapsTo2
  exact (th6 hM.1 hij).symm

/-- `FUNCT_7:9` (`Th9`) — `rng h ⊆ dom f → f * (g +* h) = (f * g) +* (f * h)`. -/
theorem th9 {f g h : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h)
    (hrng : RELAT_1.rng h ⊆ RELAT_1.dom f) :
    RELAT_1.comp (FUNCT_4.override g h) f =
    FUNCT_4.override (RELAT_1.comp g f) (RELAT_1.comp h f) := by
  have hgh := override_isFunction_f hg hh
  have hfg := FUNCT_1.comp_isFunction hg hf
  have hfh := FUNCT_1.comp_isFunction hh hf
  have hlhs := FUNCT_1.comp_isFunction hgh hf
  have hrhs := override_isFunction_f hfg hfh
  have hdom : RELAT_1.dom (RELAT_1.comp (FUNCT_4.override g h) f) =
      RELAT_1.dom (FUNCT_4.override (RELAT_1.comp g f) (RELAT_1.comp h f)) := by
    apply TARSKI.th1; intro x
    rw [comp_dom_iff hgh hf, override_dom_f hg hh, override_dom_f hfg hfh,
        XBOOLE_0.def3, XBOOLE_0.def3, comp_dom_iff hg hf, comp_dom_iff hh hf]
    constructor
    · rintro ⟨hxg | hxh, hfx⟩
      · by_cases hx_h : x ∈ RELAT_1.dom h
        · exact Or.inr ⟨hx_h, hrng _ ((FUNCT_1.def3 hh.2).mpr ⟨x, hx_h, rfl⟩)⟩
        · rw [override_apply_not_mem hg hh hx_h] at hfx; exact Or.inl ⟨hxg, hfx⟩
      · exact Or.inr ⟨hxh, hrng _ ((FUNCT_1.def3 hh.2).mpr ⟨x, hxh, rfl⟩)⟩
    · rintro (⟨hxg, hfgx⟩ | ⟨hxh, hfhx⟩)
      · by_cases hx_h : x ∈ RELAT_1.dom h
        · refine ⟨Or.inr hx_h, ?_⟩
          rw [override_apply_mem hg hh hx_h]; exact hrng _ ((FUNCT_1.def3 hh.2).mpr ⟨x, hx_h, rfl⟩)
        · refine ⟨Or.inl hxg, ?_⟩
          rw [override_apply_not_mem hg hh hx_h]; exact hfgx
      · refine ⟨Or.inr hxh, ?_⟩
        rw [override_apply_mem hg hh hxh]; exact hfhx
  refine FUNCT_1.th2 hlhs hrhs hdom fun x hx => ?_
  rw [comp_apply_eq hgh hf hx]
  by_cases hxh : x ∈ RELAT_1.dom h
  · have hxfh : x ∈ RELAT_1.dom (RELAT_1.comp h f) :=
      (comp_dom_iff hh hf).mpr ⟨hxh, hrng _ ((FUNCT_1.def3 hh.2).mpr ⟨x, hxh, rfl⟩)⟩
    rw [override_apply_mem hg hh hxh, override_apply_mem hfg hfh hxfh, comp_apply_eq hh hf hxfh]
  · have hnotfh : x ∉ RELAT_1.dom (RELAT_1.comp h f) := fun h => hxh ((comp_dom_iff hh hf).mp h).1
    have hxfg : x ∈ RELAT_1.dom (RELAT_1.comp g f) := by
      have ⟨hxgh, hfx⟩ := (comp_dom_iff hgh hf).mp hx
      have hxg : x ∈ RELAT_1.dom g := ((XBOOLE_0.def3 _ _ x).mp (override_dom_f hg hh ▸ hxgh)).resolve_right hxh
      rw [override_apply_not_mem hg hh hxh] at hfx
      exact (comp_dom_iff hg hf).mpr ⟨hxg, hfx⟩
    rw [override_apply_not_mem hg hh hxh, override_apply_not_mem hfg hfh hnotfh, comp_apply_eq hg hf hxfg]

/-- `FUNCT_7:10` (`Th10`) — `(g +* h) * f = (g * f) +* (h * f)`. -/
theorem th10 {f g h : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h) :
    RELAT_1.comp f (FUNCT_4.override g h) =
    FUNCT_4.override (RELAT_1.comp f g) (RELAT_1.comp f h) := by
  have hgh := override_isFunction_f hg hh
  have hgf := FUNCT_1.comp_isFunction hf hg
  have hhf := FUNCT_1.comp_isFunction hf hh
  have hlhs := FUNCT_1.comp_isFunction hf hgh
  have hrhs := override_isFunction_f hgf hhf
  have hdom : RELAT_1.dom (RELAT_1.comp f (FUNCT_4.override g h)) =
      RELAT_1.dom (FUNCT_4.override (RELAT_1.comp f g) (RELAT_1.comp f h)) := by
    apply TARSKI.th1; intro x
    rw [comp_dom_iff hf hgh, override_dom_f hg hh, override_dom_f hgf hhf,
        XBOOLE_0.def3, XBOOLE_0.def3, comp_dom_iff hf hg, comp_dom_iff hf hh]
    exact ⟨fun ⟨hx, hfx⟩ => hfx.elim (fun h1 => Or.inl ⟨hx, h1⟩) (fun h2 => Or.inr ⟨hx, h2⟩),
           fun h => h.elim (fun ⟨hx, h1⟩ => ⟨hx, Or.inl h1⟩) (fun ⟨hx, h2⟩ => ⟨hx, Or.inr h2⟩)⟩
  refine FUNCT_1.th2 hlhs hrhs hdom fun x hx => ?_
  have ⟨hxf, hfxgh⟩ := (comp_dom_iff hf hgh).mp hx
  rw [comp_apply_eq hf hgh hx]
  by_cases hfxh : FUNCT_1.apply f x ∈ RELAT_1.dom h
  · have hxhf : x ∈ RELAT_1.dom (RELAT_1.comp f h) := (comp_dom_iff hf hh).mpr ⟨hxf, hfxh⟩
    rw [override_apply_mem hg hh hfxh, override_apply_mem hgf hhf hxhf, comp_apply_eq hf hh hxhf]
  · have hnothf : x ∉ RELAT_1.dom (RELAT_1.comp f h) := fun h => hfxh ((comp_dom_iff hf hh).mp h).2
    have hxgf : x ∈ RELAT_1.dom (RELAT_1.comp f g) :=
      (comp_dom_iff hf hg).mpr ⟨hxf, ((XBOOLE_0.def3 _ _ _).mp (override_dom_f hg hh ▸ hfxgh)).resolve_right hfxh⟩
    rw [override_apply_not_mem hg hh hfxh, override_apply_not_mem hgf hhf hnothf, comp_apply_eq hf hg hxgf]

/-- `FUNCT_7:11` — `rng f misses dom g → (h +* g) * f = h * f`. -/
theorem th11 {f g h : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h)
    (hmiss : XBOOLE_0.misses (RELAT_1.rng f) (RELAT_1.dom g)) :
    RELAT_1.comp f (FUNCT_4.override h g) = RELAT_1.comp f h := by
  rw [th10 hf hh hg]
  have hgf0 : RELAT_1.comp f g = ∅ := by
    apply rel_eq_empty_of_dom_empty (FUNCT_1.comp_isFunction hf hg).1
    apply TARSKI.th1; intro x; constructor
    · intro hx
      have ⟨hxf, hfxg⟩ := (comp_dom_iff hf hg).mp hx
      have hmem : FUNCT_1.apply f x ∈ RELAT_1.rng f ∩ RELAT_1.dom g :=
        (XBOOLE_0.def4 _ _ _).mpr ⟨(FUNCT_1.def3 hf.2).mpr ⟨x, hxf, rfl⟩, hfxg⟩
      exact ((XBOOLE_0.empty_iff _).mp (hmiss ▸ hmem)).elim
    · intro hx; exact ((XBOOLE_0.empty_iff x).mp hx).elim
  rw [hgf0, FUNCT_4.th21 (FUNCT_1.comp_isFunction hf hh)]

/-- `FUNCT_7:12` (`Th12`) — `A meets rng(id B +* (A --> y)) → y ∈ A`. -/
theorem th12 {A B y : TarskiSet.{u}}
    (hmeet : XBOOLE_0.meets A (RELAT_1.rng (FUNCT_4.override (RELAT_1.id B) (FUNCOP_1.mapsTo A y)))) :
    y ∈ A := by
  obtain ⟨z, hzA, hzrng⟩ := (XBOOLE_0.th3 _ _).mp hmeet
  have hid := FUNCT_1.id_isFunction B
  have hm := FUNCOP_1.mapsTo_isFunction A y
  have hov := override_isFunction_f hid hm
  obtain ⟨x, hxdom, hxz⟩ := (FUNCT_1.def3 hov.2).mp hzrng
  by_cases hxA : x ∈ A
  · have hx_m : x ∈ RELAT_1.dom (FUNCOP_1.mapsTo A y) := (FUNCOP_1.th13 A y).1.symm ▸ hxA
    rw [override_apply_mem hid hm hx_m, FUNCOP_1.th7 hxA] at hxz
    exact hxz ▸ hzA
  · have hx_notm : x ∉ RELAT_1.dom (FUNCOP_1.mapsTo A y) := fun h => hxA ((FUNCOP_1.th13 A y).1 ▸ h)
    have hxB : x ∈ B := by
      have hx_id : x ∈ RELAT_1.dom (RELAT_1.id B) := ((XBOOLE_0.def3 _ _ x).mp (override_dom_f hid hm ▸ hxdom)).resolve_right hx_notm
      exact dom_id_eq B ▸ hx_id
    rw [override_apply_not_mem hid hm hx_notm, FUNCT_1.th18 hxB] at hxz
    exact (hxA (hxz ▸ hzA)).elim

/-- `FUNCT_7:13` — `x ≠ y → x ∉ rng(id A +* (x .--> y))`. -/
theorem th13 {x y A : TarskiSet.{u}} (hxy : x ≠ y) :
    x ∉ RELAT_1.rng (FUNCT_4.override (RELAT_1.id A) (FUNCOP_1.dotArrow x y)) := by
  intro hx
  have hmeet : XBOOLE_0.meets (TARSKI.singleton x) (RELAT_1.rng (FUNCT_4.override (RELAT_1.id A) (FUNCOP_1.mapsTo (TARSKI.singleton x) y))) :=
    (XBOOLE_0.th3 _ _).mpr ⟨x, (TARSKI.def1 x x).mpr rfl, hx⟩
  exact hxy ((TARSKI.def1 x y).mp (th12 hmeet)).symm

/-- `FUNCT_7:14` — `dom f = X ∪ {a} → f = (f | X) +* (a .--> f.a)`. -/
theorem th14 {X a f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hdom : RELAT_1.dom f = X ∪ TARSKI.singleton a) :
    f = FUNCT_4.override (RELAT_1.restrict f X) (FUNCOP_1.dotArrow a (FUNCT_1.apply f a)) := by
  have hres := (FUNCT_1.restrict_isFunction hf (X := X))
  have hd := dotArrow_isFunction a (FUNCT_1.apply f a)
  have hov := override_isFunction_f hres hd
  refine FUNCT_1.th2 hf hov ?_ fun x hx => ?_
  · rw [override_dom_f hres hd, RELAT_1.th61 (R := f) (X := X), dotArrow_dom, hdom]
    apply TARSKI.th1; intro x
    simp only [XBOOLE_0.def3, XBOOLE_0.def4, TARSKI.def1]; exact ⟨fun h => h.elim (fun hx => Or.inl ⟨Or.inl hx, hx⟩) Or.inr, fun h => h.elim (fun h1 => Or.inl h1.2) Or.inr⟩
  · by_cases hxa : x = a
    · have hx_d : x ∈ RELAT_1.dom (FUNCOP_1.dotArrow a (FUNCT_1.apply f a)) := by
        rw [dotArrow_dom]; exact (TARSKI.def1 a x).mpr hxa
      rw [override_apply_mem hres hd hx_d, hxa, dotArrow_apply]
    · have hx_notd : x ∉ RELAT_1.dom (FUNCOP_1.dotArrow a (FUNCT_1.apply f a)) := by
        rw [dotArrow_dom, TARSKI.def1]; exact hxa
      have hxX : x ∈ X := ((XBOOLE_0.def3 _ _ x).mp (hdom ▸ hx)).resolve_right (by rw [TARSKI.def1]; exact hxa)
      rw [override_apply_not_mem hres hd hx_notd, FUNCT_1.th49 hf.2 hxX]

/-- `FUNCT_7:15` — `(f +* (X --> y)) +* (X --> z) = f +* (X --> z)`. -/
theorem th15 {f X y z : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    FUNCT_4.override (FUNCT_4.override f (FUNCOP_1.mapsTo X y)) (FUNCOP_1.mapsTo X z) =
    FUNCT_4.override f (FUNCOP_1.mapsTo X z) := by
  have hmy := FUNCOP_1.mapsTo_isFunction X y
  have hmz := FUNCOP_1.mapsTo_isFunction X z
  have h1 := override_isFunction_f hf hmy
  have hlhs := override_isFunction_f h1 hmz
  have hrhs := override_isFunction_f hf hmz
  refine FUNCT_1.th2 hlhs hrhs ?_ fun x _ => ?_
  · rw [override_dom_f h1 hmz, override_dom_f hf hmy, override_dom_f hf hmz,
        (FUNCOP_1.th13 X y).1, (FUNCOP_1.th13 X z).1]
    apply TARSKI.th1; intro x; simp only [XBOOLE_0.def3]; exact ⟨fun h => h.elim id Or.inr, Or.inl⟩
  · by_cases hxX : x ∈ X
    · have hxz : x ∈ RELAT_1.dom (FUNCOP_1.mapsTo X z) := (FUNCOP_1.th13 X z).1.symm ▸ hxX
      rw [override_apply_mem h1 hmz hxz, override_apply_mem hf hmz hxz]
    · have hxnotz : x ∉ RELAT_1.dom (FUNCOP_1.mapsTo X z) := fun h => hxX ((FUNCOP_1.th13 X z).1 ▸ h)
      have hxnoty : x ∉ RELAT_1.dom (FUNCOP_1.mapsTo X y) := fun h => hxX ((FUNCOP_1.th13 X y).1 ▸ h)
      rw [override_apply_not_mem h1 hmz hxnotz, override_apply_not_mem hf hmy hxnoty, override_apply_not_mem hf hmz hxnotz]

/-- `FUNCT_7:16` — `INT ≠ INT*`. -/
theorem th16 : (NUMBERS.INT : TarskiSet.{u}) ≠ FINSEQ_1.finSeqs NUMBERS.INT := by
  intro h
  have h0_mem : (∅ : TarskiSet.{u}) ∈ NUMBERS.INT := INT_1.zero_isInteger
  have h1_mem : (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.INT := INT_1.natural_isInteger one_isNatural
  have h1_fs : FINSEQ_1.isFinSequence (FUNCT_3.one : TarskiSet.{u}) :=
    ((FINSEQ_1.def11 NUMBERS.INT _).mp (h ▸ h1_mem)).1
  have h0_in_1 : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
  obtain ⟨a, b, hab⟩ := h1_fs.1.1 ∅ h0_in_1
  have hne : TARSKI.pair a b ≠ ∅ := fun h0 =>
    (XBOOLE_0.empty_iff (TARSKI.singleton a)).mp (h0 ▸ (TARSKI.def2 (TARSKI.upair a b) (TARSKI.singleton a) (TARSKI.singleton a)).mpr (Or.inr rfl))
  exact hne hab.symm

/-- `FUNCT_7:17` — `{}* = {{}}`. -/
theorem th17 : FINSEQ_1.finSeqs (∅ : TarskiSet.{u}) = TARSKI.singleton (∅ : TarskiSet.{u}) := by
  apply TARSKI.th1; intro x; rw [FINSEQ_1.def11, TARSKI.def1]
  constructor
  · rintro ⟨hxfs, hxrng⟩
    have hrng0 : RELAT_1.rng x = ∅ :=
      TARSKI.th1 fun y => ⟨fun hy => hxrng y hy, fun hy => ((XBOOLE_0.empty_iff y).mp hy).elim⟩
    apply TARSKI.th1; intro z; constructor
    · intro hz; obtain ⟨a, b, rfl⟩ := hxfs.1.1 z hz
      exact ((XBOOLE_0.empty_iff b).mp (hrng0 ▸ (RELAT_1.rng_iff x b).mpr ⟨a, hz⟩)).elim
    · intro hz; exact ((XBOOLE_0.empty_iff z).mp hz).elim
  · rintro rfl; exact ⟨FINSEQ_1.empty_isFinSequence, fun y hy => ((XBOOLE_0.empty_iff y).mp (rng_empty_eq ▸ hy)).elim⟩

/-- `FUNCT_7:18` (`Th18`) — `<*x*> ∈ A* ↔ x ∈ A`. -/
theorem th18 (x A : TarskiSet.{u}) :
    FINSEQ_1.singletonSeq x ∈ FINSEQ_1.finSeqs A ↔ x ∈ A := by
  rw [FINSEQ_1.def11]
  have hrng : RELAT_1.rng (FINSEQ_1.singletonSeq x) = TARSKI.singleton x :=
    ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2
  constructor
  · intro h; exact (hrng ▸ h.2) x ((TARSKI.def1 x x).mpr rfl)
  · intro hx; exact ⟨FINSEQ_1.singletonSeq_isFinSequence x, hrng.symm ▸ fun y hy => (TARSKI.def1 x y).mp hy ▸ hx⟩

/-- `FUNCT_7:19` — `A* ⊆ B* → A ⊆ B`. -/
theorem th19 {A B : TarskiSet.{u}} (h : FINSEQ_1.finSeqs A ⊆ FINSEQ_1.finSeqs B) : A ⊆ B :=
  fun x hx => (th18 x B).mp (h _ ((th18 x A).mpr hx))

/-- `FUNCT_7:20` — A downward-closed subset of `NAT` is a `Cardinal`. -/
theorem th20 {A : TarskiSet.{u}} (hA : A ⊆ NUMBERS.NAT)
    (hdown : ∀ n m, ORDINAL1.isNatural n → ORDINAL1.isNatural m → n ∈ A → m <ᵉ n → m ∈ A) :
    CARD_1.isCardinal A := by
  by_cases hall : A = NUMBERS.NAT
  · rw [hall]; exact CARD_1.omega_isCardinal
  · have hex : ∃ n, ORDINAL1.isNatural n ∧ n ∉ A := by
      refine Classical.byContradiction fun hno => hall (TARSKI.th1 fun x => ⟨fun hx => hA x hx, fun hx => ?_⟩)
      exact Classical.byContradiction fun hna => hno ⟨x, (ORDINAL1.def12 x).mpr hx, hna⟩
    obtain ⟨m, hmN, hm_notA, hmin⟩ := NAT_1.sch_Min (fun n => n ∉ A) hex
    have hA_eq : A = m := by
      apply TARSKI.th1; intro x; constructor
      · intro hxA
        have hxN : ORDINAL1.isNatural x := (ORDINAL1.def12 x).mpr (hA x hxA)
        have hx_lt_m : x <ᵉ m := by
          rcases XXREAL_0.le_connected (re (nat_isReal hxN)) (re (nat_isReal hmN)) with hle | hle
          · exact ⟨hle, fun heq => hm_notA (heq ▸ hxA)⟩
          · by_cases heq : x = m
            · exact (hm_notA (heq ▸ hxA)).elim
            · exact (hm_notA (hdown x m hxN hmN hxA ⟨hle, fun h => heq h.symm⟩)).elim
        exact (NAT_1.th44 hxN hmN).mpr hx_lt_m
      · intro hxm
        have hmOrd : ORDINAL1.isOrdinal m := ORDINAL1.natural_isOrdinal hmN
        have hxOrd : ORDINAL1.isOrdinal x := ORDINAL1.th13 hmOrd hxm
        have hxN : ORDINAL1.isNatural x := (ORDINAL1.def12 x).mpr (ORDINAL1.th10 ORDINAL1.def11.1.1 hxm ((ORDINAL1.def12 m).mp hmN))
        have hx_lt_m : x <ᵉ m := (NAT_1.th44 hxN hmN).mp hxm
        exact Classical.byContradiction fun hx_notA => hx_lt_m.2 (le_antisymm_r (nat_isReal hxN) (nat_isReal hmN) hx_lt_m.1 (hmin x hxN hx_notA))
    rw [hA_eq]; exact CARD_1.natural_isCardinal hmN

/-- `FUNCT_7:21` — Every nonempty family of subsets of a finite set has a maximal element. -/
theorem th21 {A X : TarskiSet.{u}} (hAfin : FINSET_1.isFinite A)
    (hXsub : X ⊆ ZFMISC_1.bool A) (hXne : X ≠ ∅) :
    ∃ C, C ∈ X ∧ ∀ B, B ∈ X → C ⊆ B → B = C := by
  have hall : ∀ S, FINSET_1.isFinite S → ∀ Y, Y ⊆ ZFMISC_1.bool S → Y ≠ ∅ →
      ∃ C, C ∈ Y ∧ ∀ B, B ∈ Y → C ⊆ B → B = C := by
    intro S hS
    refine FINSET_1.sch_Finite (A := S) (fun T => ∀ Y, Y ⊆ ZFMISC_1.bool T → Y ≠ ∅ → ∃ C, C ∈ Y ∧ ∀ B, B ∈ Y → C ⊆ B → B = C) hS ?_ ?_
    · intro Y hYsub hYne
      obtain ⟨C, hCY⟩ := XBOOLE_0.th7 hYne
      have hC0 : C = ∅ := TARSKI.th1 fun x => ⟨fun hx => (ZFMISC_1.def1 ∅ C).mp (hYsub C hCY) x hx, fun hx => ((XBOOLE_0.empty_iff x).mp hx).elim⟩
      refine ⟨C, hCY, fun B hBY _ => ?_⟩
      rw [hC0]; exact TARSKI.th1 fun x => ⟨fun hx => (ZFMISC_1.def1 ∅ B).mp (hYsub B hBY) x hx, fun hx => ((XBOOLE_0.empty_iff x).mp hx).elim⟩
    · intro a S _ _ ih Y hYsub hYne
      by_cases hex : ∃ B, B ∈ Y ∧ a ∈ B
      · obtain ⟨Y', hY'⟩ := XBOOLE_0.sch_separation (ZFMISC_1.bool S) (fun D => a ∉ D ∧ D ∪ TARSKI.singleton a ∈ Y)
        have hY'sub : Y' ⊆ ZFMISC_1.bool S := fun D hD => ((hY' D).mp hD).1
        have hY'ne : Y' ≠ ∅ := by
          obtain ⟨B0, hB0Y, haB0⟩ := hex
          let D0 := B0 \ TARSKI.singleton a
          have hD0S : D0 ⊆ S := fun x hx => by
            have ⟨hxB0, hxna⟩ := (XBOOLE_0.def5 _ _ x).mp hx
            have hxSa := (ZFMISC_1.def1 _ B0).mp (hYsub B0 hB0Y) x hxB0
            exact ((XBOOLE_0.def3 _ _ x).mp hxSa).resolve_right hxna
          have hD0eq : D0 ∪ TARSKI.singleton a = B0 := by
            apply TARSKI.th1; intro x; rw [XBOOLE_0.def3, XBOOLE_0.def5, TARSKI.def1]
            exact ⟨fun h => h.elim (fun ⟨h1, _⟩ => h1) (fun e => e ▸ haB0),
                   fun hx => if hxa : x = a then Or.inr hxa else Or.inl ⟨hx, hxa⟩⟩
          exact fun h0 => (XBOOLE_0.empty_iff D0).mp (h0 ▸ (hY' D0).mpr ⟨(ZFMISC_1.def1 S D0).mpr hD0S, fun haD0 => ((XBOOLE_0.def5 _ _ a).mp haD0).2 ((TARSKI.def1 a a).mpr rfl), hD0eq.symm ▸ hB0Y⟩)
        obtain ⟨C0, hC0Y', hC0max⟩ := ih Y' hY'sub hY'ne
        have ⟨hC0S_mem, hnaC0, hC0aY⟩ := (hY' C0).mp hC0Y'
        have hC0S : C0 ⊆ S := (ZFMISC_1.def1 S C0).mp hC0S_mem
        refine ⟨C0 ∪ TARSKI.singleton a, hC0aY, fun B hBY hsub => ?_⟩
        have haB : a ∈ B := hsub a ((XBOOLE_0.def3 _ _ a).mpr (Or.inr ((TARSKI.def1 a a).mpr rfl)))
        let D := B \ TARSKI.singleton a
        have hDS : D ⊆ S := fun x hx => by
          have ⟨hxB, hxna⟩ := (XBOOLE_0.def5 _ _ x).mp hx
          exact ((XBOOLE_0.def3 _ _ x).mp ((ZFMISC_1.def1 _ B).mp (hYsub B hBY) x hxB)).resolve_right hxna
        have hDeq : D ∪ TARSKI.singleton a = B := by
          apply TARSKI.th1; intro x; rw [XBOOLE_0.def3, XBOOLE_0.def5, TARSKI.def1]
          exact ⟨fun h => h.elim (fun ⟨h1, _⟩ => h1) (fun e => e ▸ haB),
                 fun hx => if hxa : x = a then Or.inr hxa else Or.inl ⟨hx, hxa⟩⟩
        have hDY' : D ∈ Y' := (hY' D).mpr ⟨(ZFMISC_1.def1 S D).mpr hDS, fun haD => ((XBOOLE_0.def5 _ _ a).mp haD).2 ((TARSKI.def1 a a).mpr rfl), hDeq.symm ▸ hBY⟩
        have hC0D : C0 ⊆ D := fun x hx =>
          (XBOOLE_0.def5 _ _ x).mpr ⟨hsub x ((XBOOLE_0.def3 _ _ x).mpr (Or.inl hx)), fun hxa => hnaC0 ((TARSKI.def1 a x).mp hxa ▸ hx)⟩
        rw [← hDeq, hC0max D hDY' hC0D]
      · have hYS : Y ⊆ ZFMISC_1.bool S := fun B hB => (ZFMISC_1.def1 S B).mpr fun x hx => by
          have hxSa := (ZFMISC_1.def1 _ B).mp (hYsub B hB) x hx
          exact ((XBOOLE_0.def3 _ _ x).mp hxSa).resolve_right fun hxa => hex ⟨B, hB, (TARSKI.def1 a x).mp hxa ▸ hx⟩
        exact ih Y hYS hYne
  exact hall A hAfin X hXsub hXne

/-- `FUNCT_7:22` (`Th22`) — `len p = len q + 1 → (i ∈ dom q ↔ i ∈ dom p ∧ i + 1 ∈ dom p)`. -/
theorem th22 {p q i : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hlen : FINSEQ_1.len p = FINSEQ_1.len q +ᶜ FUNCT_3.one) (hiN : ORDINAL1.isNatural i) :
    i ∈ RELAT_1.dom q ↔ i ∈ RELAT_1.dom p ∧ i +ᶜ FUNCT_3.one ∈ RELAT_1.dom p := by
  rw [mem_dom_iff hq, mem_dom_iff hp, mem_dom_iff hp, hlen]
  constructor
  · rintro ⟨_, h1i, hiq⟩
    have hi1N := NAT_1.add_isNatural hiN one_isNatural
    have hi1_le : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len q +ᶜ FUNCT_3.one :=
      XREAL_1.th7 (nat_isReal hiN) (nat_isReal (FINSEQ_1.len_isNatural hq)) one_isReal one_isReal hiq (XXREAL_0.le_refl (re one_isReal))
    exact ⟨⟨hiN, h1i, le_trans_r (nat_isReal hiN) (nat_isReal (FINSEQ_1.len_isNatural hq)) (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hq) one_isNatural)) hiq (NAT_1.th11 (FINSEQ_1.len_isNatural hq) one_isNatural)⟩,
           ⟨hi1N, le_trans_r one_isReal (nat_isReal hiN) (nat_isReal hi1N) h1i (NAT_1.th11 hiN one_isNatural), hi1_le⟩⟩
  · rintro ⟨⟨_, h1i, _⟩, ⟨_, _, hi1le⟩⟩
    have hiq : i ≤ᵉ FINSEQ_1.len q := by
      have h := (XREAL_1.th9 (nat_isReal (NAT_1.add_isNatural hiN one_isNatural)) (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hq) one_isNatural)) one_isReal).mp hi1le
      rwa [add_sub_c (nat_isReal hiN) one_isReal, add_sub_c (nat_isReal (FINSEQ_1.len_isNatural hq)) one_isReal] at h
    exact ⟨hiN, h1i, hiq⟩

/-- Registrations 3–6 (`FUNCT_7` L584–L668): `Function-yielding` FinSequences. -/
theorem exists_nonempty_functionYielding_finseq :
    ∃ p : TarskiSet.{u}, FINSEQ_1.isFinSequence p ∧ FUNCOP_1.isFunctionYielding p ∧ p ≠ ∅ ∧
      ∀ x, x ∈ RELAT_1.rng p → x ≠ ∅ := by
  let f := FINSEQ_1.singletonSeq (∅ : TarskiSet.{u})
  let p := FINSEQ_1.singletonSeq f
  have hrf : RELAT_1.rng p = TARSKI.singleton f := ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence f)).mp rfl).2
  have hfne : f ≠ ∅ := fun h0 => by
    have h1 : FINSEQ_1.len f = FUNCT_3.one := singleton_len (∅ : TarskiSet.{u})
    rw [h0, FINSEQ_1.len_empty] at h1; exact zero_lt_one.2 h1
  have hpne : p ≠ ∅ := fun h0 => by
    have h1 : FINSEQ_1.len p = FUNCT_3.one := singleton_len f
    rw [h0, FINSEQ_1.len_empty] at h1; exact zero_lt_one.2 h1
  refine ⟨p, FINSEQ_1.singletonSeq_isFinSequence f, fun y hy => ?_, hpne, fun y hy => ?_⟩
  · have hmem : FUNCT_1.apply p y ∈ RELAT_1.rng p := (FUNCT_1.def3 (FINSEQ_1.singletonSeq_isFinSequence f).1.2).mpr ⟨y, hy, rfl⟩
    rw [hrf, TARSKI.def1] at hmem; exact hmem ▸ (FINSEQ_1.singletonSeq_isFinSequence ∅).1
  · rw [hrf, TARSKI.def1] at hy; exact hy ▸ hfne

theorem empty_isFunctionYielding : FUNCOP_1.isFunctionYielding (∅ : TarskiSet.{u}) :=
  fun y hy => ((XBOOLE_0.empty_iff y).mp (dom_empty_eq ▸ hy)).elim

theorem singletonSeq_isFunctionYielding {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    FUNCOP_1.isFunctionYielding (FINSEQ_1.singletonSeq f) := fun y hy => by
  have hrf : RELAT_1.rng (FINSEQ_1.singletonSeq f) = TARSKI.singleton f :=
    ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence f)).mp rfl).2
  have hmem : FUNCT_1.apply (FINSEQ_1.singletonSeq f) y ∈ RELAT_1.rng (FINSEQ_1.singletonSeq f) :=
    (FUNCT_1.def3 (FINSEQ_1.singletonSeq_isFinSequence f).1.2).mpr ⟨y, hy, rfl⟩
  rw [hrf, TARSKI.def1] at hmem; rw [hmem]; exact hf

theorem constSeq_isFunctionYielding {n f : TarskiSet.{u}} (_hn : ORDINAL1.isNatural n) (hf : FUNCT_1.isFunction f) :
    FUNCOP_1.isFunctionYielding (FINSEQ_2.constSeq n f) := fun y hy => by
  have hsub : RELAT_1.rng (FINSEQ_2.constSeq n f) ⊆ TARSKI.singleton f :=
    (FUNCOP_1.th13 (FINSEQ_1.Seg n) f).2
  have hmem : FUNCT_1.apply (FINSEQ_2.constSeq n f) y ∈ RELAT_1.rng (FINSEQ_2.constSeq n f) :=
    (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction (FINSEQ_1.Seg n) f).2).mpr ⟨y, hy, rfl⟩
  rw [(TARSKI.def1 f _).mp (hsub _ hmem)]; exact hf

theorem concat_isFunctionYielding {p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hpf : FUNCOP_1.isFunctionYielding p) (hqf : FUNCOP_1.isFunctionYielding q) :
    FUNCOP_1.isFunctionYielding (FINSEQ_1.concat p q) := fun y hy => by
  have hmem : FUNCT_1.apply (FINSEQ_1.concat p q) y ∈ RELAT_1.rng (FINSEQ_1.concat p q) :=
    (FUNCT_1.def3 (FINSEQ_1.concat_isFinSequence hp hq).1.2).mpr ⟨y, hy, rfl⟩
  rw [FINSEQ_1.th31 hp hq, XBOOLE_0.def3] at hmem
  rcases hmem with h1 | h2
  · obtain ⟨x, hx, heq⟩ := (FUNCT_1.def3 hp.1.2).mp h1; exact heq ▸ hpf x hx
  · obtain ⟨x, hx, heq⟩ := (FUNCT_1.def3 hq.1.2).mp h2; exact heq ▸ hqf x hx

/-- `FUNCT_7:23` (`Th23`) — `p ^ q is Function-yielding → p is Function-yielding ∧ q is Function-yielding`. -/
theorem th23 {p q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hpq : FUNCOP_1.isFunctionYielding (FINSEQ_1.concat p q)) :
    FUNCOP_1.isFunctionYielding p ∧ FUNCOP_1.isFunctionYielding q := by
  have hpq_fs := FINSEQ_1.concat_isFinSequence hp hq
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have hmem : FUNCT_1.apply p y ∈ RELAT_1.rng (FINSEQ_1.concat p q) :=
      FINSEQ_1.th31 hp hq ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((FUNCT_1.def3 hp.1.2).mpr ⟨y, hy, rfl⟩))
    obtain ⟨x, hx, heq⟩ := (FUNCT_1.def3 hpq_fs.1.2).mp hmem
    exact heq ▸ hpq x hx
  · have hmem : FUNCT_1.apply q y ∈ RELAT_1.rng (FINSEQ_1.concat p q) :=
      FINSEQ_1.th31 hp hq ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((FUNCT_1.def3 hq.1.2).mpr ⟨y, hy, rfl⟩))
    obtain ⟨x, hx, heq⟩ := (FUNCT_1.def3 hpq_fs.1.2).mp hmem
    exact heq ▸ hpq x hx

/-- `FUNCT_7:sch 1` (`Kappa2D`). -/
theorem sch1_Kappa2D {X Y Z : TarskiSet.{u}} {F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (_hX : X ≠ ∅) (_hY : Y ≠ ∅) (_hZ : Z ≠ ∅)
    (hF : ∀ x y, x ∈ X → y ∈ Y → F x y ∈ Z) :
    ∃ f, FUNCT_2.isFunctionOf f (ZFMISC_1.product X Y) Z ∧
      ∀ x y, x ∈ X → y ∈ Y → FUNCT_1.apply f (TARSKI.pair x y) = F x y := by
  let G (z : TarskiSet.{u}) : TarskiSet.{u} := F (XTUPLE_0.fst z) (XTUPLE_0.snd z)
  obtain ⟨f, hf, hdom, happ⟩ := FUNCT_1.sch_Lambda (ZFMISC_1.product X Y) G
  have hrng : RELAT_1.rng f ⊆ Z := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := (FUNCT_1.def3 hf.2).mp hw
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 X Y z).mp (hdom ▸ hz)
    rw [happ _ (hdom ▸ hz)]
    show F (XTUPLE_0.fst (TARSKI.pair x y)) (XTUPLE_0.snd (TARSKI.pair x y)) ∈ Z
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact hF x y hx hy
  refine ⟨f, mk_isFunctionOf hf hdom hrng, fun x y hx hy => ?_⟩
  rw [happ _ (ZFMISC_1.th87.mpr ⟨hx, hy⟩)]
  show F (XTUPLE_0.fst (TARSKI.pair x y)) (XTUPLE_0.snd (TARSKI.pair x y)) = F x y
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- `FUNCT_7:sch 2` (`FinMono`). -/
theorem sch2_FinMono {A D : TarskiSet.{u}} {F G : TarskiSet.{u} → TarskiSet.{u}}
    (hAfin : FINSET_1.isFinite A)
    (hinj : ∀ d1 d2, d1 ∈ D → d2 ∈ D → G d1 = G d2 → d1 = d2) :
    ∃ S, (∀ y, y ∈ S ↔ ∃ d, d ∈ D ∧ G d ∈ A ∧ y = F d) ∧ FINSET_1.isFinite S := by
  -- Build a partial function H on A sending G d ↦ F d (well-defined by injectivity of G), so S = rng H is finite!
  obtain ⟨A', hA'⟩ := XBOOLE_0.sch_separation A (fun a => ∃ d, d ∈ D ∧ G d = a)
  have hA'fin : FINSET_1.isFinite A' := FINSET_1.subset_isFinite (fun x hx => ((hA' x).mp hx).1) hAfin
  let Hval (a : TarskiSet.{u}) : TarskiSet.{u} :=
    if h : ∃ d, d ∈ D ∧ G d = a then F (Classical.choose h) else ∅
  obtain ⟨H, hHf, hHdom, hHapp⟩ := FUNCT_1.sch_Lambda A' Hval
  refine ⟨RELAT_1.rng H, fun y => ?_, FINSET_1.th8 hHf (hHdom.symm ▸ hA'fin)⟩
  constructor
  · intro hy
    obtain ⟨a, ha, rfl⟩ := (FUNCT_1.def3 hHf.2).mp hy
    have ha' : a ∈ A' := hHdom ▸ ha
    have ⟨haA, hex⟩ := (hA' a).mp ha'
    have ⟨hdD, hGd⟩ := Classical.choose_spec hex
    rw [hHapp a ha']
    refine ⟨Classical.choose hex, hdD, hGd.symm ▸ haA, ?_⟩
    unfold Hval; rw [dite_eq_left hex]
  · rintro ⟨d, hdD, hGdA, rfl⟩
    have ha' : G d ∈ A' := (hA' (G d)).mpr ⟨hGdA, d, hdD, rfl⟩
    refine (FUNCT_1.def3 hHf.2).mpr ⟨G d, hHdom.symm ▸ ha', ?_⟩
    rw [hHapp (G d) ha']
    unfold Hval
    have hex : ∃ d', d' ∈ D ∧ G d' = G d := ⟨d, hdD, rfl⟩
    rw [dite_eq_left hex]
    have ⟨hd'D, hGd'⟩ := Classical.choose_spec hex
    rw [hinj _ d hd'D hdD hGd']

/-- `FUNCT_7:sch 3` (`CardMono`). -/
theorem sch3_CardMono {A D : TarskiSet.{u}} {G : TarskiSet.{u} → TarskiSet.{u}}
    (hsurj : ∀ x, x ∈ A → ∃ d, d ∈ D ∧ x = G d)
    (hinj : ∀ d1 d2, d1 ∈ D → d2 ∈ D → G d1 = G d2 → d1 = d2) :
    ∃ S, (∀ d, d ∈ S ↔ d ∈ D ∧ G d ∈ A) ∧ TARSKI.are_equipotent A S := by
  obtain ⟨S, hS⟩ := XBOOLE_0.sch_separation D (fun d => G d ∈ A)
  obtain ⟨f, hf, hdom, happ⟩ := FUNCT_1.sch_Lambda S G
  have h11 : FUNCT_1.isOneToOne f := fun d1 d2 hd1 hd2 heq => by
    have h1 : d1 ∈ S := hdom ▸ hd1
    have h2 : d2 ∈ S := hdom ▸ hd2
    rw [happ d1 h1, happ d2 h2] at heq
    exact hinj d1 d2 ((hS d1).mp h1).1 ((hS d2).mp h2).1 heq
  have hrng : RELAT_1.rng f = A := by
    apply TARSKI.th1; intro x; constructor
    · intro hx
      obtain ⟨d, hd, rfl⟩ := (FUNCT_1.def3 hf.2).mp hx
      rw [happ d (hdom ▸ hd)]; exact ((hS d).mp (hdom ▸ hd)).2
    · intro hx
      obtain ⟨d, hdD, rfl⟩ := hsurj x hx
      have hdS : d ∈ S := (hS d).mpr ⟨hdD, hx⟩
      exact (FUNCT_1.def3 hf.2).mpr ⟨d, hdom.symm ▸ hdS, (happ d hdS).symm⟩
  exact ⟨S, hS, WELLORD2.are_equipotent_symm ((WELLORD2.are_equipotent_fun _ _).mpr ⟨f, hf, h11, hdom, hrng⟩)⟩

/-- `FUNCT_7:sch 4` (`CardMono9`). -/
theorem sch4_CardMono9 {A D : TarskiSet.{u}} {G : TarskiSet.{u} → TarskiSet.{u}}
    (hAD : A ⊆ D) (hinj : ∀ d1 d2, d1 ∈ D → d2 ∈ D → G d1 = G d2 → d1 = d2) :
    ∃ S, (∀ y, y ∈ S ↔ ∃ d, d ∈ A ∧ y = G d) ∧ TARSKI.are_equipotent A S := by
  obtain ⟨f, hf, hdom, happ⟩ := FUNCT_1.sch_Lambda A G
  have h11 : FUNCT_1.isOneToOne f := fun d1 d2 hd1 hd2 heq => by
    have h1 : d1 ∈ A := hdom ▸ hd1
    have h2 : d2 ∈ A := hdom ▸ hd2
    rw [happ d1 h1, happ d2 h2] at heq
    exact hinj d1 d2 (hAD d1 h1) (hAD d2 h2) heq
  refine ⟨RELAT_1.rng f, fun y => ?_, (WELLORD2.are_equipotent_fun _ _).mpr ⟨f, hf, h11, hdom, rfl⟩⟩
  constructor
  · intro hy
    obtain ⟨d, hd, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    exact ⟨d, hdom ▸ hd, happ d (hdom ▸ hd)⟩
  · rintro ⟨d, hdA, rfl⟩
    exact (FUNCT_1.def3 hf.2).mpr ⟨d, hdom.symm ▸ hdA, (happ d hdA).symm⟩

/-- `FUNCT_7:sch 5` (`FuncSeqInd`) — Induction on `Function-yielding` FinSequences. -/
theorem sch5_FuncSeqInd {P : TarskiSet.{u} → Prop}
    (h0 : P ∅)
    (hstep : ∀ p f, FINSEQ_1.isFinSequence p → FUNCOP_1.isFunctionYielding p → P p →
      FUNCT_1.isFunction f → P (FINSEQ_1.concat p (FINSEQ_1.singletonSeq f))) :
    ∀ p, FINSEQ_1.isFinSequence p → FUNCOP_1.isFunctionYielding p → P p := by
  have hall : ∀ n, ORDINAL1.isNatural n →
      ∀ p, FINSEQ_1.isFinSequence p → FUNCOP_1.isFunctionYielding p → FINSEQ_1.len p = n → P p := by
    refine NAT_1.sch_NatInd (fun n => ∀ p, FINSEQ_1.isFinSequence p → FUNCOP_1.isFunctionYielding p → FINSEQ_1.len p = n → P p) ?_ ?_
    · intro p hp _ hlen0
      have hp0 : p = ∅ := rel_eq_empty_of_dom_empty hp.1.1 (by rw [dom_eq_seg hp, hlen0, FINSEQ_1.seg_zero])
      exact hp0 ▸ h0
    · intro k hk ih p hp hpf hlen
      have hsplit := FINSEQ_5.th21 hp hk hlen.symm
      have hcut := FINSEQ_1.cut_isFinSequence hp hk
      have hcut_len : FINSEQ_1.len (FINSEQ_1.cut p k) = k :=
        FINSEQ_1.th59 hp hk (hlen ▸ NAT_1.th11 hk one_isNatural)
      have hfy_split : FUNCOP_1.isFunctionYielding (FINSEQ_1.concat (FINSEQ_1.cut p k) (FINSEQ_1.singletonSeq (PARTFUN1.apply_at p (FINSEQ_1.len p)))) :=
        hsplit ▸ hpf
      have ⟨hcut_fy, hsing_fy⟩ := th23 hcut (FINSEQ_1.singletonSeq_isFinSequence _) hfy_split
      have hfn : FUNCT_1.isFunction (PARTFUN1.apply_at p (FINSEQ_1.len p)) := by
        have h1dom : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq (PARTFUN1.apply_at p (FINSEQ_1.len p))) := by
          rw [dom_eq_seg (FINSEQ_1.singletonSeq_isFinSequence _), singleton_len]
          exact (FINSEQ_1.def1 _ _).mpr ⟨(ORDINAL1.def12 _).mp one_isNatural, XXREAL_0.le_refl (re one_isReal), XXREAL_0.le_refl (re one_isReal)⟩
        have h1app : FUNCT_1.apply (FINSEQ_1.singletonSeq (PARTFUN1.apply_at p (FINSEQ_1.len p))) FUNCT_3.one =
            PARTFUN1.apply_at p (FINSEQ_1.len p) := by
          have hmem := (FUNCT_1.def3 (FINSEQ_1.singletonSeq_isFinSequence _).1.2).mpr ⟨FUNCT_3.one, h1dom, rfl⟩
          rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence _)).mp rfl).2, TARSKI.def1] at hmem
          exact hmem
        exact h1app ▸ hsing_fy FUNCT_3.one h1dom
      rw [hsplit]
      exact hstep _ _ hcut hcut_fy (ih _ hcut hcut_fy hcut_len) hfn
  intro p hp hpf
  exact hall (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hp) p hp hpf rfl

/-! ## `In`, `equal_outside`, and point update `f +* (i, x)` (`Def1`–`Def3`, `Th24`–`Th38`) -/

/-- `FUNCT_7:def 1` — `In(x, y)`: returns `x` when `x ∈ y`. -/
noncomputable def In (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  if x ∈ y then x else ∅

theorem def1 {x y : TarskiSet.{u}} (h : x ∈ y) : In x y = x := by
  unfold In; rw [ite_eq_left h]

/-- `FUNCT_7:24` — `x ∈ A ∩ B → In(x, A) = In(x, B)`. -/
theorem th24 {x A B : TarskiSet.{u}} (h : x ∈ A ∩ B) : In x A = In x B := by
  have ⟨hA, hB⟩ := (XBOOLE_0.def4 A B x).mp h
  rw [def1 hA, def1 hB]

/-- `FUNCT_7:def 2` — `f, g equal_outside A`. -/
def equalOutside (f g A : TarskiSet.{u}) : Prop :=
  RELAT_1.restrict f (RELAT_1.dom f \ A) = RELAT_1.restrict g (RELAT_1.dom g \ A)

/-- `FUNCT_7:25` (`Th25`) — Reflexivity of `equalOutside`. -/
theorem th25 (f A : TarskiSet.{u}) : equalOutside f f A := rfl

/-- `FUNCT_7:26` (`Th26`) — Symmetry of `equalOutside`. -/
theorem th26 {f g A : TarskiSet.{u}} (h : equalOutside f g A) : equalOutside g f A := h.symm

/-- `FUNCT_7:27` (`Th27`) — Transitivity of `equalOutside`. -/
theorem th27 {f g h A : TarskiSet.{u}} (h1 : equalOutside f g A) (h2 : equalOutside g h A) :
    equalOutside f h A := h1.trans h2

/-- `FUNCT_7:28` (`Th28`) — `f, g equal_outside A → dom f \ A = dom g \ A`. -/
theorem th28 {f g A : TarskiSet.{u}} (h : equalOutside f g A) :
    RELAT_1.dom f \ A = RELAT_1.dom g \ A := by
  have hd := congrArg RELAT_1.dom h
  rw [RELAT_1.th61 (R := f) (X := RELAT_1.dom f \ A),
      RELAT_1.th61 (R := g) (X := RELAT_1.dom g \ A)] at hd
  have hsub1 : RELAT_1.dom f ∩ (RELAT_1.dom f \ A) = RELAT_1.dom f \ A :=
    TARSKI.th1 fun x => by simp only [XBOOLE_0.def4, XBOOLE_0.def5]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hsub2 : RELAT_1.dom g ∩ (RELAT_1.dom g \ A) = RELAT_1.dom g \ A :=
    TARSKI.th1 fun x => by simp only [XBOOLE_0.def4, XBOOLE_0.def5]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  rwa [hsub1, hsub2] at hd

/-- `FUNCT_7:29` (`Th29`) — `dom g ⊆ A → f, f +* g equal_outside A`. -/
theorem th29 {f g A : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hdom : RELAT_1.dom g ⊆ A) : equalOutside f (FUNCT_4.override f g) A := by
  have hov := override_isFunction_f hf hg
  have hres1 := (FUNCT_1.restrict_isFunction hf (X := RELAT_1.dom f \ A))
  have hres2 := (FUNCT_1.restrict_isFunction hov (X := RELAT_1.dom (FUNCT_4.override f g) \ A))
  refine FUNCT_1.th2 hres1 hres2 ?_ fun x hx => ?_
  · rw [RELAT_1.th61 (R := f) (X := RELAT_1.dom f \ A),
        RELAT_1.th61 (R := FUNCT_4.override f g) (X := RELAT_1.dom (FUNCT_4.override f g) \ A),
        override_dom_f hf hg]
    apply TARSKI.th1; intro x
    simp only [XBOOLE_0.def4, XBOOLE_0.def5, XBOOLE_0.def3]
    constructor
    · rintro ⟨hxf, _, hna⟩; exact ⟨Or.inl hxf, Or.inl hxf, hna⟩
    · rintro ⟨_, hxf | hxg, hna⟩
      · exact ⟨hxf, hxf, hna⟩
      · exact (hna (hdom x hxg)).elim
  · have hxd1 : x ∈ RELAT_1.dom f \ A := ((XBOOLE_0.def4 _ _ x).mp (RELAT_1.th61 (R := f) (X := RELAT_1.dom f \ A) ▸ hx)).2
    have ⟨hxf, hna⟩ := (XBOOLE_0.def5 _ _ x).mp hxd1
    have hxd2 : x ∈ RELAT_1.dom (FUNCT_4.override f g) \ A :=
      (XBOOLE_0.def5 _ _ x).mpr ⟨override_dom_f hf hg ▸ (XBOOLE_0.def3 _ _ x).mpr (Or.inl hxf), hna⟩
    have hxnotg : x ∉ RELAT_1.dom g := fun hxg => hna (hdom x hxg)
    rw [FUNCT_1.th49 hf.2 hxd1, FUNCT_1.th49 hov.2 hxd2, override_apply_not_mem hf hg hxnotg]

/-- `FUNCT_7:def 3` — Point update `f +* (i, x)`. -/
noncomputable def update (f i x : TarskiSet.{u}) : TarskiSet.{u} :=
  if i ∈ RELAT_1.dom f then FUNCT_4.override f (FUNCOP_1.dotArrow i x) else f

theorem update_isFunction {f i x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    FUNCT_1.isFunction (update f i x) := by
  unfold update; by_cases hi : i ∈ RELAT_1.dom f
  · rw [ite_eq_left hi]; exact override_isFunction_f hf (dotArrow_isFunction i x)
  · rw [ite_eq_right hi]; exact hf

/-- `FUNCT_7:30` (`Th30`) — `dom (f +* (i, d)) = dom f`. -/
theorem th30 {f d i : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    RELAT_1.dom (update f i d) = RELAT_1.dom f := by
  unfold update; by_cases hi : i ∈ RELAT_1.dom f
  · rw [ite_eq_left hi, override_dom_f hf (dotArrow_isFunction i d), dotArrow_dom]
    apply TARSKI.th1; intro x; rw [XBOOLE_0.def3, TARSKI.def1]
    exact ⟨fun h => h.elim id (fun e => e ▸ hi), Or.inl⟩
  · rw [ite_eq_right hi]

/-- `FUNCT_7:31` (`Th31`) — `i ∈ dom f → (f +* (i, d)).i = d`. -/
theorem th31 {f d i : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hi : i ∈ RELAT_1.dom f) :
    FUNCT_1.apply (update f i d) i = d := by
  unfold update; rw [ite_eq_left hi]
  have hid : i ∈ RELAT_1.dom (FUNCOP_1.dotArrow i d) := by rw [dotArrow_dom]; exact (TARSKI.def1 i i).mpr rfl
  rw [override_apply_mem hf (dotArrow_isFunction i d) hid, dotArrow_apply]

/-- `FUNCT_7:32` (`Th32`) — `i ≠ j → (f +* (i, d)).j = f.j`. -/
theorem th32 {f d i j : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hij : i ≠ j) :
    FUNCT_1.apply (update f i d) j = FUNCT_1.apply f j := by
  unfold update; by_cases hi : i ∈ RELAT_1.dom f
  · rw [ite_eq_left hi]
    have hjnot : j ∉ RELAT_1.dom (FUNCOP_1.dotArrow i d) := by rw [dotArrow_dom, TARSKI.def1]; exact fun h => hij h.symm
    rw [override_apply_not_mem hf (dotArrow_isFunction i d) hjnot]
  · rw [ite_eq_right hi]

/-- `FUNCT_7:33` — `i ≠ j → f +* (i, d) +* (j, e) = f +* (j, e) +* (i, d)`. -/
theorem th33 {f d e i j : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hij : i ≠ j) :
    update (update f i d) j e = update (update f j e) i d := by
  have h1 := update_isFunction (i := i) (x := d) hf
  have h2 := update_isFunction (i := j) (x := e) hf
  refine FUNCT_1.th2 (update_isFunction h1) (update_isFunction h2) (by rw [th30 h1, th30 hf, th30 h2, th30 hf]) fun k hk => ?_
  have hkf : k ∈ RELAT_1.dom f := by rwa [th30 h1, th30 hf] at hk
  by_cases hkj : k = j
  · rw [hkj, th31 h1 (by rw [th30 hf]; exact hkj ▸ hkf), th32 h2 hij, th31 hf (hkj ▸ hkf)]
  · by_cases hki : k = i
    · rw [hki, th32 h1 hij.symm, th31 hf (hki ▸ hkf), th31 h2 (by rw [th30 hf]; exact hki ▸ hkf)]
    · rw [th32 h1 (fun h => hkj h.symm), th32 hf (fun h => hki h.symm),
          th32 h2 (fun h => hki h.symm), th32 hf (fun h => hkj h.symm)]

/-- `FUNCT_7:34` — `f +* (i, d) +* (i, e) = f +* (i, e)`. -/
theorem th34 {f d e i : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    update (update f i d) i e = update f i e := by
  have h1 := update_isFunction (i := i) (x := d) hf
  refine FUNCT_1.th2 (update_isFunction h1) (update_isFunction hf) (by rw [th30 h1, th30 hf, th30 hf]) fun k hk => ?_
  have hkf : k ∈ RELAT_1.dom f := by rwa [th30 h1, th30 hf] at hk
  by_cases hki : k = i
  · rw [hki, th31 h1 (by rw [th30 hf]; exact hki ▸ hkf), th31 hf (hki ▸ hkf)]
  · rw [th32 h1 (fun h => hki h.symm), th32 hf (fun h => hki h.symm), th32 hf (fun h => hki h.symm)]

/-- `FUNCT_7:35` (`Th35`) — `f +* (i, f.i) = f`. -/
theorem th35 {f i : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    update f i (FUNCT_1.apply f i) = f := by
  refine FUNCT_1.th2 (update_isFunction hf) hf (th30 hf) fun k hk => ?_
  have hkf : k ∈ RELAT_1.dom f := th30 hf ▸ hk
  by_cases hki : k = i
  · rw [hki, th31 hf (hki ▸ hkf)]
  · rw [th32 hf (fun h => hki h.symm)]

/-- Registration 7 (`FUNCT_7` L1179): `f +* (i, x)` is a `FinSequence` when `f` is. -/
theorem update_isFinSequence {f i x : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSEQ_1.isFinSequence (update f i x) :=
  ⟨update_isFunction hf.1, FINSEQ_1.len f, FINSEQ_1.len_isNatural hf, (th30 hf.1).trans (dom_eq_seg hf)⟩

/-- Redefinition (`FUNCT_7` L1190): `f +* (i, d)` is a `FinSequence of D`. -/
theorem update_isFinSequenceOf {D f i d : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf D f) (hd : d ∈ D) :
    FINSEQ_1.isFinSequenceOf D (update f i d) := by
  refine ⟨update_isFinSequence hf.1, fun y hy => ?_⟩
  obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 (update_isFunction hf.1.1).2).mp hy
  have hkf : k ∈ RELAT_1.dom f := th30 hf.1.1 ▸ hk
  by_cases hki : k = i
  · rw [hki, th31 hf.1.1 (hki ▸ hkf)]; exact hd
  · rw [th32 hf.1.1 (fun h => hki h.symm)]
    exact hf.2 _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨k, hkf, rfl⟩)

/-- `FUNCT_7:36` — `i ∈ dom f → (f +* (i, d))/.i = d`. -/
theorem th36 {D f d i : TarskiSet.{u}} (_hD : D ≠ ∅) (hf : FINSEQ_1.isFinSequenceOf D f)
    (_hd : d ∈ D) (_hiN : ORDINAL1.isNatural i) (hi : i ∈ RELAT_1.dom f) :
    PARTFUN1.apply_at (update f i d) i = d :=
  th31 hf.1.1 hi

/-- `FUNCT_7:37` — `i ≠ j → j ∈ dom f → (f +* (i, d))/.j = f/.j`. -/
theorem th37 {D f d i j : TarskiSet.{u}} (_hD : D ≠ ∅) (hf : FINSEQ_1.isFinSequenceOf D f)
    (_hd : d ∈ D) (_hiN : ORDINAL1.isNatural i) (_hjN : ORDINAL1.isNatural j)
    (hij : i ≠ j) (_hj : j ∈ RELAT_1.dom f) :
    PARTFUN1.apply_at (update f i d) j = PARTFUN1.apply_at f j :=
  th32 hf.1.1 hij

/-- `FUNCT_7:38` — `f +* (i, f/.i) = f`. -/
theorem th38 {D f i : TarskiSet.{u}} (_hD : D ≠ ∅) (hf : FINSEQ_1.isFinSequenceOf D f)
    (_hiN : ORDINAL1.isNatural i) :
    update f i (PARTFUN1.apply_at f i) = f :=
  th35 hf.1.1

/-! ## `compose(p, X)`, `apply(p, x)`, `firstdom`, `lastrng`, `FuncSequence` (`Def4`–`Def10`, `Th39`–`Th67`) -/

theorem compose_rec_exists (p X : TarskiSet.{u}) :
    ∃ F, FUNCT_1.isFunction F ∧ RELAT_1.dom F = NUMBERS.NAT ∧
      FUNCT_1.apply F ∅ = RELAT_1.id X ∧
      ∀ k, ORDINAL1.isNatural k →
        FUNCT_1.apply F (k +ᶜ FUNCT_3.one) =
          RELAT_1.comp (FUNCT_1.apply F k) (FUNCT_1.apply p (k +ᶜ FUNCT_3.one)) := by
  obtain ⟨F, hFf, hFdom, hF0, hFstep⟩ :=
    NAT_1.sch_LambdaRecEx (RELAT_1.id X) (fun k v => RELAT_1.comp v (FUNCT_1.apply p (k +ᶜ FUNCT_3.one)))
  exact ⟨F, hFf, hFdom, hF0, fun k hk => hFstep k hk⟩

/-- `FUNCT_7:def 4` — `compose(p, X)`: composition of a function-yielding finite sequence `p` on `X`. -/
noncomputable def compose (p X : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (Classical.choose (compose_rec_exists p X)) (FINSEQ_1.len p)

private theorem compose_rec_unique {p X F1 F2 : TarskiSet.{u}}
    (h10 : FUNCT_1.apply F1 ∅ = RELAT_1.id X)
    (h20 : FUNCT_1.apply F2 ∅ = RELAT_1.id X)
    (h1s : ∀ k, ORDINAL1.isNatural k → FUNCT_1.apply F1 (k +ᶜ FUNCT_3.one) = RELAT_1.comp (FUNCT_1.apply F1 k) (FUNCT_1.apply p (k +ᶜ FUNCT_3.one)))
    (h2s : ∀ k, ORDINAL1.isNatural k → FUNCT_1.apply F2 (k +ᶜ FUNCT_3.one) = RELAT_1.comp (FUNCT_1.apply F2 k) (FUNCT_1.apply p (k +ᶜ FUNCT_3.one))) :
    ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply F1 n = FUNCT_1.apply F2 n :=
  NAT_1.sch_NatInd (fun n => FUNCT_1.apply F1 n = FUNCT_1.apply F2 n) (h10.trans h20.symm)
    fun k hk ih => by rw [h1s k hk, h2s k hk, ih]

theorem compose_isFunction {p X : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hpf : FUNCOP_1.isFunctionYielding p) :
    FUNCT_1.isFunction (compose p X) := by
  let F := Classical.choose (compose_rec_exists p X)
  have ⟨_, _, hF0, hFs⟩ := Classical.choose_spec (compose_rec_exists p X)
  have hall : ∀ n, ORDINAL1.isNatural n → n ≤ᵉ FINSEQ_1.len p → FUNCT_1.isFunction (FUNCT_1.apply F n) := by
    refine NAT_1.sch_NatInd (fun n => n ≤ᵉ FINSEQ_1.len p → FUNCT_1.isFunction (FUNCT_1.apply F n)) ?_ ?_
    · intro _; rw [hF0]; exact FUNCT_1.id_isFunction X
    · intro k hk ih hk1_le
      rw [hFs k hk]
      have hk_le := le_trans_r (nat_isReal hk) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) (nat_isReal (FINSEQ_1.len_isNatural hp)) (NAT_1.th11 hk one_isNatural) hk1_le
      have hk1_dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom p :=
        (mem_dom_iff hp).mpr ⟨NAT_1.add_isNatural hk one_isNatural, (add_comm_r one_isReal (nat_isReal hk)) ▸ NAT_1.th11 one_isNatural hk, hk1_le⟩
      have hfn : FUNCT_1.isFunction (FUNCT_1.apply p (k +ᶜ FUNCT_3.one)) := hpf _ hk1_dom
      exact FUNCT_1.comp_isFunction (ih hk_le) hfn
  exact hall (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hp) (XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hp))))

theorem def4 {p X : TarskiSet.{u}} (_hp : FINSEQ_1.isFinSequence p) (_hpf : FUNCOP_1.isFunctionYielding p) :
    ∃ f, FUNCT_1.isFunction f ∧ RELAT_1.dom f = NUMBERS.NAT ∧
      FUNCT_1.apply f ∅ = RELAT_1.id X ∧
      (∀ k, ORDINAL1.isNatural k → k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len p →
        FUNCT_1.apply f (k +ᶜ FUNCT_3.one) = RELAT_1.comp (FUNCT_1.apply f k) (FUNCT_1.apply p (k +ᶜ FUNCT_3.one))) ∧
      compose p X = FUNCT_1.apply f (FINSEQ_1.len p) := by
  let F := Classical.choose (compose_rec_exists p X)
  have ⟨hFf, hFdom, hF0, hFs⟩ := Classical.choose_spec (compose_rec_exists p X)
  exact ⟨F, hFf, hFdom, hF0, fun k hk _ => hFs k hk, rfl⟩

theorem apply_rec_exists (p x : TarskiSet.{u}) :
    ∃ G, FUNCT_1.isFunction G ∧ RELAT_1.dom G = NUMBERS.NAT ∧
      FUNCT_1.apply G ∅ = x ∧
      ∀ k, ORDINAL1.isNatural k →
        FUNCT_1.apply G (k +ᶜ FUNCT_3.one) =
          FUNCT_1.apply (FUNCT_1.apply p (k +ᶜ FUNCT_3.one)) (FUNCT_1.apply G k) :=
  NAT_1.sch_LambdaRecEx x (fun k v => FUNCT_1.apply (FUNCT_1.apply p (k +ᶜ FUNCT_3.one)) v)

/-- `FUNCT_7:def 5` — `apply(p, x)`: finite sequence of successive applications of `p` to `x`. -/
noncomputable def applySeq (p x : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (FINSEQ_1.Seg (FINSEQ_1.len p +ᶜ FUNCT_3.one))
    (fun i => FUNCT_1.apply (Classical.choose (apply_rec_exists p x)) (i -ᶜ FUNCT_3.one)))

theorem def5 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    FINSEQ_1.isFinSequence (applySeq p x) ∧
    FINSEQ_1.len (applySeq p x) = FINSEQ_1.len p +ᶜ FUNCT_3.one ∧
    FUNCT_1.apply (applySeq p x) FUNCT_3.one = x ∧
    ∀ i, ORDINAL1.isNatural i → i ∈ RELAT_1.dom p →
      FUNCT_1.apply (applySeq p x) (i +ᶜ FUNCT_3.one) =
        FUNCT_1.apply (FUNCT_1.apply p i) (FUNCT_1.apply (applySeq p x) i) := by
  let G := Classical.choose (apply_rec_exists p x)
  have ⟨_, _, hG0, hGs⟩ := Classical.choose_spec (apply_rec_exists p x)
  have hL := Classical.choose_spec (FUNCT_1.sch_Lambda (FINSEQ_1.Seg (FINSEQ_1.len p +ᶜ FUNCT_3.one))
    (fun i => FUNCT_1.apply G (i -ᶜ FUNCT_3.one)))
  have hfs : FINSEQ_1.isFinSequence (applySeq p x) :=
    ⟨hL.1, FINSEQ_1.len p +ᶜ FUNCT_3.one, NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp) one_isNatural, hL.2.1⟩
  have hlen : FINSEQ_1.len (applySeq p x) = FINSEQ_1.len p +ᶜ FUNCT_3.one :=
    FINSEQ_1.len_eq_of_dom hfs (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp) one_isNatural) hL.2.1
  have h1seg : FUNCT_3.one ∈ FINSEQ_1.Seg (FINSEQ_1.len p +ᶜ FUNCT_3.one) :=
    (FINSEQ_1.def1 _ _).mpr ⟨(ORDINAL1.def12 _).mp one_isNatural, XXREAL_0.le_refl (re one_isReal),
      (add_comm_r one_isReal (nat_isReal (FINSEQ_1.len_isNatural hp))) ▸ NAT_1.th11 one_isNatural (FINSEQ_1.len_isNatural hp)⟩
  refine ⟨hfs, hlen, ?_, fun i hiN hip => ?_⟩
  · unfold applySeq; rw [hL.2.2 FUNCT_3.one h1seg, XCMPLX_1.th14 (rc one_isReal), hG0]
  · have ⟨_, h1i, hilp⟩ := (mem_dom_iff hp).mp hip
    have hi_seg : i ∈ FINSEQ_1.Seg (FINSEQ_1.len p +ᶜ FUNCT_3.one) :=
      (FINSEQ_1.def1 _ _).mpr ⟨(ORDINAL1.def12 i).mp hiN, h1i,
        le_trans_r (nat_isReal hiN) (nat_isReal (FINSEQ_1.len_isNatural hp)) (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp) one_isNatural)) hilp (NAT_1.th11 (FINSEQ_1.len_isNatural hp) one_isNatural)⟩
    have hi1_seg : i +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg (FINSEQ_1.len p +ᶜ FUNCT_3.one) :=
      (FINSEQ_1.def1 _ _).mpr ⟨(ORDINAL1.def12 _).mp (NAT_1.add_isNatural hiN one_isNatural),
        le_trans_r one_isReal (nat_isReal hiN) (nat_isReal (NAT_1.add_isNatural hiN one_isNatural)) h1i (NAT_1.th11 hiN one_isNatural),
        XREAL_1.th7 (nat_isReal hiN) (nat_isReal (FINSEQ_1.len_isNatural hp)) one_isReal one_isReal hilp (XXREAL_0.le_refl (re one_isReal))⟩
    obtain ⟨k, hkN, hk_eq⟩ := NAT_1.th10 one_isNatural hiN h1i
    have hi_eq : i = k +ᶜ FUNCT_3.one := hk_eq.trans (add_comm_r one_isReal (nat_isReal hkN))
    have hsub1 : i -ᶜ FUNCT_3.one = k := by rw [hi_eq, add_sub_c (nat_isReal hkN) one_isReal]
    unfold applySeq; rw [hL.2.2 (i +ᶜ FUNCT_3.one) hi1_seg, hL.2.2 i hi_seg, add_sub_c (nat_isReal hiN) one_isReal, hsub1, hi_eq, hGs k hkN]

theorem def5_unique {p x q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hq : FINSEQ_1.isFinSequence q)
    (hlen : FINSEQ_1.len q = FINSEQ_1.len p +ᶜ FUNCT_3.one)
    (hq1 : FUNCT_1.apply q FUNCT_3.one = x)
    (hstep : ∀ i, ORDINAL1.isNatural i → i ∈ RELAT_1.dom p →
      FUNCT_1.apply q (i +ᶜ FUNCT_3.one) = FUNCT_1.apply (FUNCT_1.apply p i) (FUNCT_1.apply q i)) :
    q = applySeq p x := by
  have ⟨hfs, hlen_a, ha1, hastep⟩ := def5 (x := x) hp
  refine FUNCT_1.th2 hq.1 hfs.1 (by rw [dom_eq_seg hq, dom_eq_seg hfs, hlen, hlen_a]) fun k hk => ?_
  have ⟨hkN, h1k, hkle⟩ := (mem_dom_iff hq).mp hk
  have hall : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len q →
      FUNCT_1.apply q n = FUNCT_1.apply (applySeq p x) n := by
    refine NAT_1.sch_NatInd (fun n => FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len q → FUNCT_1.apply q n = FUNCT_1.apply (applySeq p x) n) ?_ ?_
    · intro h10 _; exact (zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 h10)).elim
    · intro m hm ih _ hm1le
      by_cases hm0 : m = ∅
      · rw [hm0, zero_add_r one_isReal, hq1, ha1]
      · have h1m := nat_ge_one_of_ne_zero hm hm0
        have hm_dom_p : m ∈ RELAT_1.dom p := by
          rw [mem_dom_iff hp]
          have h := (XREAL_1.th9 (nat_isReal (NAT_1.add_isNatural hm one_isNatural)) (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp) one_isNatural)) one_isReal).mp (hlen ▸ hm1le)
          rw [add_sub_c (nat_isReal hm) one_isReal, add_sub_c (nat_isReal (FINSEQ_1.len_isNatural hp)) one_isReal] at h
          exact ⟨hm, h1m, h⟩
        have hm_le_q := le_trans_r (nat_isReal hm) (nat_isReal (NAT_1.add_isNatural hm one_isNatural)) (nat_isReal (FINSEQ_1.len_isNatural hq)) (NAT_1.th11 hm one_isNatural) hm1le
        rw [hstep m hm hm_dom_p, hastep m hm hm_dom_p, ih h1m hm_le_q]
  exact hall k hkN h1k hkle

/-- `FUNCT_7:39` (`Th39`) — `compose({}, X) = id X`. -/
theorem th39 (X : TarskiSet.{u}) : compose ∅ X = RELAT_1.id X := by
  unfold compose; rw [FINSEQ_1.len_empty]
  exact (Classical.choose_spec (compose_rec_exists ∅ X)).2.2.1

/-- `FUNCT_7:40` (`Th40`) — `apply({}, x) = <*x*>`. -/
theorem th40 (x : TarskiSet.{u}) : applySeq ∅ x = FINSEQ_1.singletonSeq x := by
  refine (def5_unique FINSEQ_1.empty_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence x)
    (by rw [singleton_len, FINSEQ_1.len_empty, zero_add_r one_isReal])
    (singleton_apply x) fun i _ hi => ((XBOOLE_0.empty_iff i).mp (dom_empty_eq ▸ hi)).elim).symm

/-- `FUNCT_7:41` (`Th41`) — `compose(p ^ <*f*>, X) = f * compose(p, X)`. -/
theorem th41 {p f X : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (_hpf : FUNCOP_1.isFunctionYielding p) (_hf : FUNCT_1.isFunction f) :
    compose (FINSEQ_1.concat p (FINSEQ_1.singletonSeq f)) X = RELAT_1.comp (compose p X) f := by
  let q := FINSEQ_1.concat p (FINSEQ_1.singletonSeq f)
  have hlen_q : FINSEQ_1.len q = FINSEQ_1.len p +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hp (FINSEQ_1.singletonSeq_isFinSequence f), singleton_len]
  let Fp := Classical.choose (compose_rec_exists p X)
  have ⟨_, _, hFp0, hFps⟩ := Classical.choose_spec (compose_rec_exists p X)
  let Fq := Classical.choose (compose_rec_exists q X)
  have ⟨_, _, hFq0, hFqs⟩ := Classical.choose_spec (compose_rec_exists q X)
  have hagree : ∀ n, ORDINAL1.isNatural n → n ≤ᵉ FINSEQ_1.len p → FUNCT_1.apply Fq n = FUNCT_1.apply Fp n := by
    refine NAT_1.sch_NatInd (fun n => n ≤ᵉ FINSEQ_1.len p → FUNCT_1.apply Fq n = FUNCT_1.apply Fp n)
      (fun _ => hFq0.trans hFp0.symm) fun k hk ih hk1_le => ?_
    have hk_le := le_trans_r (nat_isReal hk) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) (nat_isReal (FINSEQ_1.len_isNatural hp)) (NAT_1.th11 hk one_isNatural) hk1_le
    have hk1_dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom p :=
      (mem_dom_iff hp).mpr ⟨NAT_1.add_isNatural hk one_isNatural, (add_comm_r one_isReal (nat_isReal hk)) ▸ NAT_1.th11 one_isNatural hk, hk1_le⟩
    rw [hFqs k hk, hFps k hk, ih hk_le, (FINSEQ_1.def7 hp (FINSEQ_1.singletonSeq_isFinSequence f)).2.1 _ hk1_dom]
  unfold compose
  change FUNCT_1.apply Fq (FINSEQ_1.len q) = RELAT_1.comp (FUNCT_1.apply Fp (FINSEQ_1.len p)) f
  rw [hlen_q, hFqs (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hp),
      hagree (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hp) (XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hp))))]
  have h1s : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq f) :=
    one_mem_dom_singleton f
  rw [(FINSEQ_1.def7 hp (FINSEQ_1.singletonSeq_isFinSequence f)).2.2 FUNCT_3.one h1s, singleton_apply f]

/-- `FUNCT_7:42` (`Th42`) — `apply(p ^ <*f*>, x) = apply(p, x) ^ <*f.(apply(p, x).(len p + 1))*>`. -/
theorem th42 {p f x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (_hpf : FUNCOP_1.isFunctionYielding p) (_hf : FUNCT_1.isFunction f) :
    applySeq (FINSEQ_1.concat p (FINSEQ_1.singletonSeq f)) x =
      FINSEQ_1.concat (applySeq p x) (FINSEQ_1.singletonSeq (FUNCT_1.apply f (FUNCT_1.apply (applySeq p x) (FINSEQ_1.len p +ᶜ FUNCT_3.one)))) := by
  have hpf_fs := FINSEQ_1.concat_isFinSequence hp (FINSEQ_1.singletonSeq_isFinSequence f)
  have ⟨hap_fs, hap_len, hap1, hap_step⟩ := def5 (x := x) hp
  let y := FUNCT_1.apply f (FUNCT_1.apply (applySeq p x) (FINSEQ_1.len p +ᶜ FUNCT_3.one))
  let rhs := FINSEQ_1.concat (applySeq p x) (FINSEQ_1.singletonSeq y)
  have hrhs_fs := FINSEQ_1.concat_isFinSequence hap_fs (FINSEQ_1.singletonSeq_isFinSequence y)
  have hlen_pf : FINSEQ_1.len (FINSEQ_1.concat p (FINSEQ_1.singletonSeq f)) = FINSEQ_1.len p +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hp (FINSEQ_1.singletonSeq_isFinSequence f), singleton_len]
  have hrhs_len : FINSEQ_1.len rhs = FINSEQ_1.len (FINSEQ_1.concat p (FINSEQ_1.singletonSeq f)) +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hap_fs (FINSEQ_1.singletonSeq_isFinSequence y), hap_len, singleton_len, hlen_pf]
  have h1ap : FUNCT_3.one ∈ RELAT_1.dom (applySeq p x) :=
    (mem_dom_iff hap_fs).mpr ⟨one_isNatural, XXREAL_0.le_refl (re one_isReal),
      hap_len.symm ▸ (add_comm_r one_isReal (nat_isReal (FINSEQ_1.len_isNatural hp))) ▸ NAT_1.th11 one_isNatural (FINSEQ_1.len_isNatural hp)⟩
  have hrhs1 : FUNCT_1.apply rhs FUNCT_3.one = x := by
    rw [(FINSEQ_1.def7 hap_fs (FINSEQ_1.singletonSeq_isFinSequence y)).2.1 FUNCT_3.one h1ap, hap1]
  refine (def5_unique hpf_fs hrhs_fs hrhs_len hrhs1 fun i hiN hi => ?_).symm
  have ⟨_, h1i, hile⟩ := (mem_dom_iff hpf_fs).mp hi
  rw [hlen_pf] at hile
  have hi_ap : i ∈ RELAT_1.dom (applySeq p x) := (mem_dom_iff hap_fs).mpr ⟨hiN, h1i, hap_len.symm ▸ hile⟩
  by_cases hi_last : i = FINSEQ_1.len p +ᶜ FUNCT_3.one
  · have h1s : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq y) :=
      one_mem_dom_singleton y
    have h1f : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq f) :=
      one_mem_dom_singleton f
    rw [hi_last, ← hap_len, (FINSEQ_1.def7 hap_fs (FINSEQ_1.singletonSeq_isFinSequence y)).2.2 FUNCT_3.one h1s,
        singleton_apply y, hap_len,
        (FINSEQ_1.def7 hap_fs (FINSEQ_1.singletonSeq_isFinSequence y)).2.1 _ (hi_last ▸ hi_ap),
        (FINSEQ_1.def7 hp (FINSEQ_1.singletonSeq_isFinSequence f)).2.2 FUNCT_3.one h1f, singleton_apply f]
  · have hi_le_p : i ≤ᵉ FINSEQ_1.len p := by
      have h1 := (nat_lt_iff_add_one_le hiN (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp) one_isNatural)).mp ⟨hile, hi_last⟩
      have h2 := (XREAL_1.th9 (nat_isReal (NAT_1.add_isNatural hiN one_isNatural)) (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp) one_isNatural)) one_isReal).mp h1
      rwa [add_sub_c (nat_isReal hiN) one_isReal, add_sub_c (nat_isReal (FINSEQ_1.len_isNatural hp)) one_isReal] at h2
    have hip : i ∈ RELAT_1.dom p := (mem_dom_iff hp).mpr ⟨hiN, h1i, hi_le_p⟩
    have hi1_ap : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom (applySeq p x) :=
      (mem_dom_iff hap_fs).mpr ⟨NAT_1.add_isNatural hiN one_isNatural,
        le_trans_r one_isReal (nat_isReal hiN) (nat_isReal (NAT_1.add_isNatural hiN one_isNatural)) h1i (NAT_1.th11 hiN one_isNatural),
        hap_len.symm ▸ XREAL_1.th7 (nat_isReal hiN) (nat_isReal (FINSEQ_1.len_isNatural hp)) one_isReal one_isReal hi_le_p (XXREAL_0.le_refl (re one_isReal))⟩
    rw [(FINSEQ_1.def7 hap_fs (FINSEQ_1.singletonSeq_isFinSequence y)).2.1 _ hi1_ap,
        (FINSEQ_1.def7 hap_fs (FINSEQ_1.singletonSeq_isFinSequence y)).2.1 _ hi_ap,
        (FINSEQ_1.def7 hp (FINSEQ_1.singletonSeq_isFinSequence f)).2.1 _ hip]
    exact hap_step i hiN hip

/-- `FUNCT_7:43` — `compose(<*f*> ^ p, X) = compose(p, f.:X) * (f | X)`. -/
theorem th43 {p f X : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hpf : FUNCOP_1.isFunctionYielding p) (hf : FUNCT_1.isFunction f) :
    compose (FINSEQ_1.concat (FINSEQ_1.singletonSeq f) p) X =
      RELAT_1.comp (RELAT_1.restrict f X) (compose p (RELAT_1.image f X)) := by
  have hall : ∀ q, FINSEQ_1.isFinSequence q → FUNCOP_1.isFunctionYielding q →
      compose (FINSEQ_1.concat (FINSEQ_1.singletonSeq f) q) X =
        RELAT_1.comp (RELAT_1.restrict f X) (compose q (RELAT_1.image f X)) :=
    sch5_FuncSeqInd (by
      rw [(FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence f)).1,
          ← (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence f)).2,
          th41 FINSEQ_1.empty_isFinSequence empty_isFunctionYielding hf, th39, th39]
      have hres := (FUNCT_1.restrict_isFunction hf (X := X))
      have h1 : RELAT_1.comp (RELAT_1.id X) f = RELAT_1.restrict f X := by
        refine FUNCT_1.th2 (FUNCT_1.comp_isFunction (FUNCT_1.id_isFunction X) hf) hres ?_ fun x hx => ?_
        · rw [RELAT_1.th61 (R := f) (X := X)]
          apply TARSKI.th1; intro x
          rw [comp_dom_iff (FUNCT_1.id_isFunction X) hf, dom_id_eq _, XBOOLE_0.def4]
          constructor
          · rintro ⟨hxX, hfx⟩; rw [FUNCT_1.th18 hxX] at hfx; exact ⟨hfx, hxX⟩
          · rintro ⟨hxf, hxX⟩; rw [FUNCT_1.th18 hxX]; exact ⟨hxX, hxf⟩
        · have hxX : x ∈ X := dom_id_eq X ▸ ((comp_dom_iff (FUNCT_1.id_isFunction X) hf).mp hx).1
          rw [comp_apply_eq (FUNCT_1.id_isFunction X) hf hx, FUNCT_1.th18 hxX, FUNCT_1.th49 hf.2 hxX]
      rw [h1]
      have hrng_sub : RELAT_1.rng (RELAT_1.restrict f X) ⊆ RELAT_1.image f X := fun y hy => by
        obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hres.2).mp hy
        have ⟨hxf, hxX⟩ := (XBOOLE_0.def4 _ _ x).mp (RELAT_1.th61 (R := f) (X := X) ▸ hx)
        rw [FUNCT_1.th49 hf.2 hxX]
        exact (RELAT_1.def13 f X _).mpr ⟨x, (FUNCT_1.th1 hf.2).mpr ⟨hxf, rfl⟩, hxX⟩
      exact (th1 hres hrng_sub).symm)
    fun q g hq hqf ih hg => by
      rw [← FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence f) hq (FINSEQ_1.singletonSeq_isFinSequence g),
          th41 (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence f) hq)
            (concat_isFunctionYielding (FINSEQ_1.singletonSeq_isFinSequence f) hq (singletonSeq_isFunctionYielding hf) hqf) hg,
          ih, th41 hq hqf hg, comp_assoc_r]
  exact hall p hp hpf

/-- `FUNCT_7:44` — `apply(<*f*> ^ p, x) = <*x*> ^ apply(p, f.x)`. -/
theorem th44 {p f x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hpf : FUNCOP_1.isFunctionYielding p) (hf : FUNCT_1.isFunction f) :
    applySeq (FINSEQ_1.concat (FINSEQ_1.singletonSeq f) p) x =
      FINSEQ_1.concat (FINSEQ_1.singletonSeq x) (applySeq p (FUNCT_1.apply f x)) := by
  have hall : ∀ q, FINSEQ_1.isFinSequence q → FUNCOP_1.isFunctionYielding q →
      applySeq (FINSEQ_1.concat (FINSEQ_1.singletonSeq f) q) x =
        FINSEQ_1.concat (FINSEQ_1.singletonSeq x) (applySeq q (FUNCT_1.apply f x)) :=
    sch5_FuncSeqInd (by
      rw [(FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence f)).1, th40,
          ← (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence f)).2,
          th42 FINSEQ_1.empty_isFinSequence empty_isFunctionYielding hf,
          th40, FINSEQ_1.len_empty, zero_add_r one_isReal, singleton_apply])
    fun q g hq hqf ih hg => by
      have ⟨haq_fs, haq_len, _, _⟩ := def5 (x := FUNCT_1.apply f x) hq
      have hlen_fq : FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.singletonSeq f) q) = FUNCT_3.one +ᶜ FINSEQ_1.len q := by
        rw [FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence f) hq, singleton_len]
      have hdom_last : FINSEQ_1.len q +ᶜ FUNCT_3.one ∈ RELAT_1.dom (applySeq q (FUNCT_1.apply f x)) :=
        (mem_dom_iff haq_fs).mpr ⟨NAT_1.add_isNatural (FINSEQ_1.len_isNatural hq) one_isNatural,
          (add_comm_r one_isReal (nat_isReal (FINSEQ_1.len_isNatural hq))) ▸ NAT_1.th11 one_isNatural (FINSEQ_1.len_isNatural hq),
          haq_len.symm ▸ XXREAL_0.le_refl (re (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hq) one_isNatural)))⟩
      rw [← FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence f) hq (FINSEQ_1.singletonSeq_isFinSequence g),
          th42 (FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence f) hq)
            (concat_isFunctionYielding (FINSEQ_1.singletonSeq_isFinSequence f) hq (singletonSeq_isFunctionYielding hf) hqf) hg,
          ih, hlen_fq, add_assoc_r one_isReal (nat_isReal (FINSEQ_1.len_isNatural hq)) one_isReal]
      have hidx : FUNCT_3.one +ᶜ (FINSEQ_1.len q +ᶜ FUNCT_3.one) =
          FINSEQ_1.len (FINSEQ_1.singletonSeq x) +ᶜ (FINSEQ_1.len q +ᶜ FUNCT_3.one) := by rw [singleton_len]
      rw [hidx, (FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence x) haq_fs).2.2 _ hdom_last,
          th42 hq hqf hg,
          FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence x) haq_fs (FINSEQ_1.singletonSeq_isFinSequence _)]
  exact hall p hp hpf

/-- `FUNCT_7:45` (`Th45`) — `compose(<*f*>, X) = f * id X`. -/
theorem th45 {f X : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    compose (FINSEQ_1.singletonSeq f) X = RELAT_1.comp (RELAT_1.id X) f := by
  rw [← (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence f)).2,
      th41 FINSEQ_1.empty_isFinSequence empty_isFunctionYielding hf, th39]

/-- `FUNCT_7:46` — `dom f ⊆ X → compose(<*f*>, X) = f`. -/
theorem th46 {f X : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hdom : RELAT_1.dom f ⊆ X) :
    compose (FINSEQ_1.singletonSeq f) X = f := by
  rw [th45 hf]
  refine FUNCT_1.th2 (FUNCT_1.comp_isFunction (FUNCT_1.id_isFunction X) hf) hf ?_ fun x hx => ?_
  · apply TARSKI.th1; intro x
    rw [comp_dom_iff (FUNCT_1.id_isFunction X) hf, dom_id_eq _]
    constructor
    · rintro ⟨hxX, hfx⟩; rwa [FUNCT_1.th18 hxX] at hfx
    · intro hxf; have hxX := hdom x hxf; rw [FUNCT_1.th18 hxX]; exact ⟨hxX, hxf⟩
  · have hxX : x ∈ X := dom_id_eq X ▸ ((comp_dom_iff (FUNCT_1.id_isFunction X) hf).mp hx).1
    rw [comp_apply_eq (FUNCT_1.id_isFunction X) hf hx, FUNCT_1.th18 hxX]

/-- `FUNCT_7:47` (`Th47`) — `apply(<*f*>, x) = <*x, f.x*>`. -/
theorem th47 {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    applySeq (FINSEQ_1.singletonSeq f) x = FINSEQ_1.pairSeq x (FUNCT_1.apply f x) := by
  rw [← (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence f)).2,
      th42 FINSEQ_1.empty_isFinSequence empty_isFunctionYielding hf,
      th40, FINSEQ_1.len_empty, zero_add_r one_isReal, singleton_apply]
  rfl

/-- `FUNCT_7:48` — `rng compose(p, X) ⊆ Y → compose(p ^ q, X) = compose(q, Y) * compose(p, X)`. -/
theorem th48 {p q X Y : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hpf : FUNCOP_1.isFunctionYielding p) (hqf : FUNCOP_1.isFunctionYielding q)
    (hrng : RELAT_1.rng (compose p X) ⊆ Y) :
    compose (FINSEQ_1.concat p q) X = RELAT_1.comp (compose p X) (compose q Y) := by
  have hall : ∀ r, FINSEQ_1.isFinSequence r → FUNCOP_1.isFunctionYielding r →
      compose (FINSEQ_1.concat p r) X = RELAT_1.comp (compose p X) (compose r Y) :=
    sch5_FuncSeqInd (by
      rw [(FINSEQ_1.th34 hp).1, th39, th1 (compose_isFunction hp hpf) hrng])
    fun r g hr hrf ih hg => by
      rw [← FINSEQ_1.th32 hp hr (FINSEQ_1.singletonSeq_isFinSequence g),
          th41 (FINSEQ_1.concat_isFinSequence hp hr) (concat_isFunctionYielding hp hr hpf hrf) hg,
          ih, th41 hr hrf hg, comp_assoc_r]
  exact hall q hq hqf

/-- `FUNCT_7:49` (`Th49`) — `apply(p ^ q, x).(len(p ^ q) + 1) = apply(q, apply(p, x).(len p + 1)).(len q + 1)`. -/
theorem th49 {p q x : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hpf : FUNCOP_1.isFunctionYielding p) (hqf : FUNCOP_1.isFunctionYielding q) :
    FUNCT_1.apply (applySeq (FINSEQ_1.concat p q) x) (FINSEQ_1.len (FINSEQ_1.concat p q) +ᶜ FUNCT_3.one) =
      FUNCT_1.apply (applySeq q (FUNCT_1.apply (applySeq p x) (FINSEQ_1.len p +ᶜ FUNCT_3.one))) (FINSEQ_1.len q +ᶜ FUNCT_3.one) := by
  let a := FUNCT_1.apply (applySeq p x) (FINSEQ_1.len p +ᶜ FUNCT_3.one)
  have hall : ∀ r, FINSEQ_1.isFinSequence r → FUNCOP_1.isFunctionYielding r →
      FUNCT_1.apply (applySeq (FINSEQ_1.concat p r) x) (FINSEQ_1.len (FINSEQ_1.concat p r) +ᶜ FUNCT_3.one) =
        FUNCT_1.apply (applySeq r a) (FINSEQ_1.len r +ᶜ FUNCT_3.one) :=
    sch5_FuncSeqInd (by
      rw [(FINSEQ_1.th34 hp).1, th40, FINSEQ_1.len_empty, zero_add_r one_isReal, singleton_apply])
    fun r g hr hrf ih hg => by
      have hpr := FINSEQ_1.concat_isFinSequence hp hr
      have ⟨hapr_fs, hapr_len, _, _⟩ := def5 (x := x) hpr
      have ⟨har_fs, har_len, _, _⟩ := def5 (x := a) hr
      have h1s : ∀ z, FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq z) := fun z =>
        one_mem_dom_singleton z
      rw [← FINSEQ_1.th32 hp hr (FINSEQ_1.singletonSeq_isFinSequence g),
          th42 hpr (concat_isFunctionYielding hp hr hpf hrf) hg,
          FINSEQ_1.th22 hpr (FINSEQ_1.singletonSeq_isFinSequence g), singleton_len,
          ← hapr_len, (FINSEQ_1.def7 hapr_fs (FINSEQ_1.singletonSeq_isFinSequence _)).2.2 FUNCT_3.one (h1s _),
          singleton_apply, hapr_len, ih,
          th42 hr hrf hg, FINSEQ_1.th22 hr (FINSEQ_1.singletonSeq_isFinSequence g), singleton_len,
          ← har_len, (FINSEQ_1.def7 har_fs (FINSEQ_1.singletonSeq_isFinSequence _)).2.2 FUNCT_3.one (h1s _),
          singleton_apply, har_len]
  exact hall q hq hqf

/-- `FUNCT_7:50` — `apply(p ^ q, x) = apply(p, x) $^ apply(q, apply(p, x).(len p + 1))`. -/
theorem th50 {p q x : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hpf : FUNCOP_1.isFunctionYielding p) (hqf : FUNCOP_1.isFunctionYielding q) :
    applySeq (FINSEQ_1.concat p q) x =
      REWRITE1.forgetConcat (applySeq p x) (applySeq q (FUNCT_1.apply (applySeq p x) (FINSEQ_1.len p +ᶜ FUNCT_3.one))) := by
  let a := FUNCT_1.apply (applySeq p x) (FINSEQ_1.len p +ᶜ FUNCT_3.one)
  have hall : ∀ r, FINSEQ_1.isFinSequence r → FUNCOP_1.isFunctionYielding r →
      applySeq (FINSEQ_1.concat p r) x = REWRITE1.forgetConcat (applySeq p x) (applySeq r a) :=
    sch5_FuncSeqInd (by
      rw [(FINSEQ_1.th34 hp).1, th40]
      have ⟨hap_fs, hap_len, _, _⟩ := def5 (x := x) hp
      have hsplit := FINSEQ_5.th21 hap_fs (FINSEQ_1.len_isNatural hp) hap_len.symm
      have hcut := FINSEQ_1.cut_isFinSequence hap_fs (FINSEQ_1.len_isNatural hp)
      have hcut_len : FINSEQ_1.len (FINSEQ_1.cut (applySeq p x) (FINSEQ_1.len p)) = FINSEQ_1.len p :=
        FINSEQ_1.th59 hap_fs (FINSEQ_1.len_isNatural hp) (hap_len ▸ NAT_1.th11 (FINSEQ_1.len_isNatural hp) one_isNatural)
      have hap_ne : applySeq p x ≠ ∅ := fun h0 => by
        have hpos : (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len p +ᶜ FUNCT_3.one :=
          lt_of_lt_of_le_r zero_isReal one_isReal (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp) one_isNatural))
            zero_lt_one ((add_comm_r one_isReal (nat_isReal (FINSEQ_1.len_isNatural hp))) ▸ NAT_1.th11 one_isNatural (FINSEQ_1.len_isNatural hp))
        rw [← hap_len, h0, FINSEQ_1.len_empty] at hpos; exact hpos.2 rfl
      have hsing_ne : FINSEQ_1.singletonSeq a ≠ ∅ := fun h0 => by
        have h1 := singleton_len a; rw [h0, FINSEQ_1.len_empty] at h1; exact zero_lt_one.2 h1
      have hfc := (REWRITE1.def1_unique hap_fs (FINSEQ_1.singletonSeq_isFinSequence a)
        (fun h => (h.elim hap_ne hsing_ne).elim)
        (fun _ => ⟨FINSEQ_1.len p, FINSEQ_1.cut (applySeq p x) (FINSEQ_1.len p), FINSEQ_1.len_isNatural hp, hcut, hap_len, rfl, hap_len ▸ hsplit⟩))
      exact hfc)
    fun r g hr hrf ih hg => by
      have hpr := FINSEQ_1.concat_isFinSequence hp hr
      have ⟨hap_fs, hap_len, _, _⟩ := def5 (x := x) hp
      have ⟨har_fs, har_len, _, _⟩ := def5 (x := a) hr
      have hap_ne : applySeq p x ≠ ∅ := fun h0 => by
        have hpos : (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len p +ᶜ FUNCT_3.one :=
          lt_of_lt_of_le_r zero_isReal one_isReal (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp) one_isNatural))
            zero_lt_one ((add_comm_r one_isReal (nat_isReal (FINSEQ_1.len_isNatural hp))) ▸ NAT_1.th11 one_isNatural (FINSEQ_1.len_isNatural hp))
        rw [← hap_len, h0, FINSEQ_1.len_empty] at hpos; exact hpos.2 rfl
      have har_ne : applySeq r a ≠ ∅ := fun h0 => by
        have hpos : (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len r +ᶜ FUNCT_3.one :=
          lt_of_lt_of_le_r zero_isReal one_isReal (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hr) one_isNatural))
            zero_lt_one ((add_comm_r one_isReal (nat_isReal (FINSEQ_1.len_isNatural hr))) ▸ NAT_1.th11 one_isNatural (FINSEQ_1.len_isNatural hr))
        rw [← har_len, h0, FINSEQ_1.len_empty] at hpos; exact hpos.2 rfl
      let z := FUNCT_1.apply g (FUNCT_1.apply (applySeq r a) (FINSEQ_1.len r +ᶜ FUNCT_3.one))
      have hnot1 : ¬(applySeq p x = ∅ ∨ applySeq r a = ∅) := fun h => h.elim hap_ne har_ne
      have hnot2 : ¬(applySeq p x = ∅ ∨ FINSEQ_1.concat (applySeq r a) (FINSEQ_1.singletonSeq z) = ∅) := by
        rintro (h1 | h2)
        · exact hap_ne h1
        · have hlen2 : FINSEQ_1.len (applySeq r a) +ᶜ FUNCT_3.one = ∅ := by
            rw [← singleton_len z, ← FINSEQ_1.th22 har_fs (FINSEQ_1.singletonSeq_isFinSequence z), h2, FINSEQ_1.len_empty]
          have hpos : (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len (applySeq r a) +ᶜ FUNCT_3.one :=
            lt_of_lt_of_le_r zero_isReal one_isReal (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural har_fs) one_isNatural))
              zero_lt_one ((add_comm_r one_isReal (nat_isReal (FINSEQ_1.len_isNatural har_fs))) ▸ NAT_1.th11 one_isNatural (FINSEQ_1.len_isNatural har_fs))
          exact hpos.2 hlen2.symm
      obtain ⟨k1, c1, hk1N, hc1, hlen1, rfl, hfc1⟩ := (REWRITE1.def1 hap_fs har_fs).2 hnot1
      obtain ⟨k2, c2, hk2N, hc2, hlen2, rfl, hfc2⟩ := (REWRITE1.def1 hap_fs (FINSEQ_1.concat_isFinSequence har_fs (FINSEQ_1.singletonSeq_isFinSequence z))).2 hnot2
      have hk12 : k1 = k2 := by
        have heq := congrArg (fun w => w -ᶜ FUNCT_3.one) (hlen1.symm.trans hlen2)
        rwa [add_sub_c (nat_isReal hk1N) one_isReal, add_sub_c (nat_isReal hk2N) one_isReal] at heq
      rw [← FINSEQ_1.th32 hp hr (FINSEQ_1.singletonSeq_isFinSequence g),
          th42 hpr (concat_isFunctionYielding hp hr hpf hrf) hg,
          th49 hp hr hpf hrf, ih, hfc1, th42 hr hrf hg, hfc2, hk12,
          FINSEQ_1.th32 hc2 har_fs (FINSEQ_1.singletonSeq_isFinSequence z)]
  exact hall q hq hqf

/-- `FUNCT_7:51` (`Th51`) — `compose(<*f, g*>, X) = g * f * id X`. -/
theorem th51 {f g X : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) :
    compose (FINSEQ_1.pairSeq f g) X = RELAT_1.comp (RELAT_1.comp (RELAT_1.id X) f) g := by
  show compose (FINSEQ_1.concat (FINSEQ_1.singletonSeq f) (FINSEQ_1.singletonSeq g)) X = _
  rw [th41 (FINSEQ_1.singletonSeq_isFinSequence f) (singletonSeq_isFunctionYielding hf) hg, th45 hf]

/-- `FUNCT_7:52` — `dom f ⊆ X ∨ dom(g * f) ⊆ X → compose(<*f, g*>, X) = g * f`. -/
theorem th52 {f g X : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hdom : RELAT_1.dom f ⊆ X ∨ RELAT_1.dom (RELAT_1.comp f g) ⊆ X) :
    compose (FINSEQ_1.pairSeq f g) X = RELAT_1.comp f g := by
  rw [th51 hf hg]
  rcases hdom with h1 | h2
  · rw [← th45 hf, th46 hf h1]
  · rw [comp_assoc_r]
    exact (th45 (FUNCT_1.comp_isFunction hf hg)).symm.trans (th46 (FUNCT_1.comp_isFunction hf hg) h2)

/-- `FUNCT_7:53` (`Th53`) — `apply(<*f, g*>, x) = <*x, f.x, g.(f.x)*>`. -/
theorem th53 {f g x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) :
    applySeq (FINSEQ_1.pairSeq f g) x =
      FINSEQ_1.tripleSeq x (FUNCT_1.apply f x) (FUNCT_1.apply g (FUNCT_1.apply f x)) := by
  show applySeq (FINSEQ_1.concat (FINSEQ_1.singletonSeq f) (FINSEQ_1.singletonSeq g)) x = _
  rw [th42 (FINSEQ_1.singletonSeq_isFinSequence f) (singletonSeq_isFunctionYielding hf) hg,
      th47 hf, singleton_len, ← two_eq_one_add_one, pairSeq_snd]
  rfl

/-- `FUNCT_7:54` (`Th54`) — `compose(<*f, g, h*>, X) = h * g * f * id X`. -/
theorem th54 {f g h X : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h) :
    compose (FINSEQ_1.tripleSeq f g h) X =
      RELAT_1.comp (RELAT_1.comp (RELAT_1.comp (RELAT_1.id X) f) g) h := by
  show compose (FINSEQ_1.concat (FINSEQ_1.pairSeq f g) (FINSEQ_1.singletonSeq h)) X = _
  rw [th41 (FINSEQ_1.pairSeq_isFinSequence f g)
        (concat_isFunctionYielding (FINSEQ_1.singletonSeq_isFinSequence f) (FINSEQ_1.singletonSeq_isFinSequence g)
          (singletonSeq_isFunctionYielding hf) (singletonSeq_isFunctionYielding hg)) hh,
      th51 hf hg]

/-- `FUNCT_7:55` — `dom f ⊆ X ∨ dom(g*f) ⊆ X ∨ dom(h*g*f) ⊆ X → compose(<*f, g, h*>, X) = h * g * f`. -/
theorem th55 {f g h X : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h)
    (hdom : RELAT_1.dom f ⊆ X ∨ RELAT_1.dom (RELAT_1.comp f g) ⊆ X ∨
            RELAT_1.dom (RELAT_1.comp (RELAT_1.comp f g) h) ⊆ X) :
    compose (FINSEQ_1.tripleSeq f g h) X = RELAT_1.comp (RELAT_1.comp f g) h := by
  rw [th54 hf hg hh]
  rcases hdom with h1 | h2 | h3
  · rw [← th45 hf, th46 hf h1]
  · rw [← th51 hf hg, th52 hf hg (Or.inr h2)]
  · rw [comp_assoc_r, comp_assoc_r]
    have hfg := FUNCT_1.comp_isFunction hf hg
    have hfgh := FUNCT_1.comp_isFunction hfg hh
    rw [← comp_assoc_r (P := f) (R := g) (Q := h)]
    exact (th45 hfgh).symm.trans (th46 hfgh h3)

/-- `FUNCT_7:56` — `apply(<*f, g, h*>, x) = <*x*> ^ <*f.x, g.(f.x), h.(g.(f.x))*>`. -/
theorem th56 {f g h x : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h) :
    applySeq (FINSEQ_1.tripleSeq f g h) x =
      FINSEQ_1.concat (FINSEQ_1.singletonSeq x)
        (FINSEQ_1.tripleSeq (FUNCT_1.apply f x) (FUNCT_1.apply g (FUNCT_1.apply f x))
          (FUNCT_1.apply h (FUNCT_1.apply g (FUNCT_1.apply f x)))) := by
  have hgh_fy : FUNCOP_1.isFunctionYielding (FINSEQ_1.pairSeq g h) :=
    concat_isFunctionYielding (FINSEQ_1.singletonSeq_isFinSequence g) (FINSEQ_1.singletonSeq_isFinSequence h)
      (singletonSeq_isFunctionYielding hg) (singletonSeq_isFunctionYielding hh)
  have htrip : FINSEQ_1.tripleSeq f g h = FINSEQ_1.concat (FINSEQ_1.singletonSeq f) (FINSEQ_1.pairSeq g h) :=
    FINSEQ_1.th32 (FINSEQ_1.singletonSeq_isFinSequence f) (FINSEQ_1.singletonSeq_isFinSequence g) (FINSEQ_1.singletonSeq_isFinSequence h)
  rw [htrip, th44 (FINSEQ_1.pairSeq_isFinSequence g h) hgh_fy hf, th53 hg hh]

/-- `FUNCT_7:def 6` — `firstdom F`. -/
noncomputable def firstdom (F : TarskiSet.{u}) : TarskiSet.{u} :=
  if F = ∅ then ∅ else XTUPLE_0.proj1 (FUNCT_1.apply F FUNCT_3.one)

/-- `FUNCT_7:def 7` — `lastrng F`. -/
noncomputable def lastrng (F : TarskiSet.{u}) : TarskiSet.{u} :=
  if F = ∅ then ∅ else XTUPLE_0.proj2 (FUNCT_1.apply F (FINSEQ_1.len F))

/-- `FUNCT_7:57` (`Th57`) — `firstdom {} = {} ∧ lastrng {} = {}`. -/
theorem th57 : firstdom (∅ : TarskiSet.{u}) = ∅ ∧ lastrng (∅ : TarskiSet.{u}) = ∅ :=
  ⟨by unfold firstdom; rw [ite_eq_left rfl], by unfold lastrng; rw [ite_eq_left rfl]⟩

/-- `FUNCT_7:58` (`Th58`) — `firstdom (<*f*> ^ p) = dom f ∧ lastrng (p ^ <*f*>) = rng f`. -/
theorem th58 {f p : TarskiSet.{u}} (_hf : FUNCT_1.isFunction f) (hp : FINSEQ_1.isFinSequence p) :
    firstdom (FINSEQ_1.concat (FINSEQ_1.singletonSeq f) p) = RELAT_1.dom f ∧
    lastrng (FINSEQ_1.concat p (FINSEQ_1.singletonSeq f)) = RELAT_1.rng f := by
  have h1s : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq f) :=
    one_mem_dom_singleton f
  have hne1 : FINSEQ_1.concat (FINSEQ_1.singletonSeq f) p ≠ ∅ := fun h0 => by
    have hlen : FUNCT_3.one +ᶜ FINSEQ_1.len p = ∅ := by
      rw [← singleton_len f, ← FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence f) hp, h0, FINSEQ_1.len_empty]
    have hpos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one +ᶜ FINSEQ_1.len p :=
      lt_of_lt_of_le_r zero_isReal one_isReal (nat_isReal (NAT_1.add_isNatural one_isNatural (FINSEQ_1.len_isNatural hp)))
        zero_lt_one (NAT_1.th11 one_isNatural (FINSEQ_1.len_isNatural hp))
    exact hpos.2 hlen.symm
  have hne2 : FINSEQ_1.concat p (FINSEQ_1.singletonSeq f) ≠ ∅ := fun h0 => by
    have hlen : FINSEQ_1.len p +ᶜ FUNCT_3.one = ∅ := by
      rw [← singleton_len f, ← FINSEQ_1.th22 hp (FINSEQ_1.singletonSeq_isFinSequence f), h0, FINSEQ_1.len_empty]
    have hpos : (∅ : TarskiSet.{u}) <ᵉ FINSEQ_1.len p +ᶜ FUNCT_3.one :=
      lt_of_lt_of_le_r zero_isReal one_isReal (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp) one_isNatural))
        zero_lt_one ((add_comm_r one_isReal (nat_isReal (FINSEQ_1.len_isNatural hp))) ▸ NAT_1.th11 one_isNatural (FINSEQ_1.len_isNatural hp))
    exact hpos.2 hlen.symm
  constructor
  · unfold firstdom; rw [ite_eq_right hne1, (FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence f) hp).2.1 FUNCT_3.one h1s, singleton_apply f]; rfl
  · unfold lastrng; rw [ite_eq_right hne2, FINSEQ_1.th22 hp (FINSEQ_1.singletonSeq_isFinSequence f), singleton_len,
      (FINSEQ_1.def7 hp (FINSEQ_1.singletonSeq_isFinSequence f)).2.2 FUNCT_3.one h1s, singleton_apply f]; rfl

/-- `FUNCT_7:59` (`Th59`) — `p ≠ {} → rng compose(p, X) ⊆ lastrng p`. -/
theorem th59 {p X : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hpf : FUNCOP_1.isFunctionYielding p) (hpne : p ≠ ∅) :
    RELAT_1.rng (compose p X) ⊆ lastrng p := by
  have hall : ∀ q, FINSEQ_1.isFinSequence q → FUNCOP_1.isFunctionYielding q →
      q ≠ ∅ → RELAT_1.rng (compose q X) ⊆ lastrng q :=
    sch5_FuncSeqInd (fun h => (h rfl).elim) fun q f hq hqf _ hf _ => by
      rw [th41 hq hqf hf, (th58 hf hq).2]
      exact RELAT_1.th26 (P := compose q X) (R := f)
  exact hall p hp hpf hpne

/-- `FUNCT_7:def 8` — `IT is FuncSeq-like`. -/
def isFuncSeqLike (IT : TarskiSet.{u}) : Prop :=
  FINSEQ_1.isFinSequence IT ∧
  ∃ p, FINSEQ_1.isFinSequence p ∧ FINSEQ_1.len p = FINSEQ_1.len IT +ᶜ FUNCT_3.one ∧
    ∀ i, ORDINAL1.isNatural i → i ∈ RELAT_1.dom IT →
      FUNCT_1.apply IT i ∈ FUNCT_2.Funcs (FUNCT_1.apply p i) (FUNCT_1.apply p (i +ᶜ FUNCT_3.one))

/-- `FUNCT_7:60` (`Th60`) — `p ^ q is FuncSeq-like → p is FuncSeq-like ∧ q is FuncSeq-like`. -/
theorem th60 {p q : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hq : FINSEQ_1.isFinSequence q)
    (hpq : isFuncSeqLike (FINSEQ_1.concat p q)) :
    isFuncSeqLike p ∧ isFuncSeqLike q := by
  obtain ⟨_, r, hr, hlen_r, hr_step⟩ := hpq
  have hlen_pq : FINSEQ_1.len (FINSEQ_1.concat p q) = FINSEQ_1.len p +ᶜ FINSEQ_1.len q := FINSEQ_1.th22 hp hq
  rw [hlen_pq] at hlen_r
  constructor
  · -- Prefix r | (len p + 1)
    let rp := FINSEQ_1.cut r (FINSEQ_1.len p +ᶜ FUNCT_3.one)
    have hlp1N := NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp) one_isNatural
    have hlp1_le : FINSEQ_1.len p +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len r := by
      rw [hlen_r]
      exact XREAL_1.th7 (nat_isReal (FINSEQ_1.len_isNatural hp)) (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp) (FINSEQ_1.len_isNatural hq)))
        one_isReal one_isReal (NAT_1.th11 (FINSEQ_1.len_isNatural hp) (FINSEQ_1.len_isNatural hq)) (XXREAL_0.le_refl (re one_isReal))
    have hrp := FINSEQ_1.cut_isFinSequence hr hlp1N
    have hrp_len : FINSEQ_1.len rp = FINSEQ_1.len p +ᶜ FUNCT_3.one := FINSEQ_1.th59 hr hlp1N hlp1_le
    refine ⟨hp, rp, hrp, hrp_len, fun i hiN hip => ?_⟩
    have ⟨_, h1i, hilp⟩ := (mem_dom_iff hp).mp hip
    have hi_seg : i ∈ FINSEQ_1.Seg (FINSEQ_1.len p +ᶜ FUNCT_3.one) :=
      (FINSEQ_1.def1 _ _).mpr ⟨(ORDINAL1.def12 i).mp hiN, h1i,
        le_trans_r (nat_isReal hiN) (nat_isReal (FINSEQ_1.len_isNatural hp)) (nat_isReal hlp1N) hilp (NAT_1.th11 (FINSEQ_1.len_isNatural hp) one_isNatural)⟩
    have hi1_seg : i +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg (FINSEQ_1.len p +ᶜ FUNCT_3.one) :=
      (FINSEQ_1.def1 _ _).mpr ⟨(ORDINAL1.def12 _).mp (NAT_1.add_isNatural hiN one_isNatural),
        le_trans_r one_isReal (nat_isReal hiN) (nat_isReal (NAT_1.add_isNatural hiN one_isNatural)) h1i (NAT_1.th11 hiN one_isNatural),
        XREAL_1.th7 (nat_isReal hiN) (nat_isReal (FINSEQ_1.len_isNatural hp)) one_isReal one_isReal hilp (XXREAL_0.le_refl (re one_isReal))⟩
    show FUNCT_1.apply p i ∈ FUNCT_2.Funcs (FUNCT_1.apply (RELAT_1.restrict r (FINSEQ_1.Seg (FINSEQ_1.len p +ᶜ FUNCT_3.one))) i) (FUNCT_1.apply (RELAT_1.restrict r (FINSEQ_1.Seg (FINSEQ_1.len p +ᶜ FUNCT_3.one))) (i +ᶜ FUNCT_3.one))
    rw [FUNCT_1.th49 hr.1.2 hi_seg, FUNCT_1.th49 hr.1.2 hi1_seg, ← (FINSEQ_1.def7 hp hq).2.1 i hip]
    exact hr_step i hiN (FINSEQ_1.th26 hp hq i hip)
  · -- Suffix r /^ (len p)
    let rq := RFINSEQ.drop r (FINSEQ_1.len p)
    have hrq := RFINSEQ.drop_isFinSequence r (FINSEQ_1.len p)
    have hlp_le : FINSEQ_1.len p ≤ᵉ FINSEQ_1.len r := by
      rw [hlen_r]
      exact le_trans_r (nat_isReal (FINSEQ_1.len_isNatural hp))
        (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp) (FINSEQ_1.len_isNatural hq)))
        (nat_isReal (NAT_1.add_isNatural (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp) (FINSEQ_1.len_isNatural hq)) one_isNatural))
        (NAT_1.th11 (FINSEQ_1.len_isNatural hp) (FINSEQ_1.len_isNatural hq))
        (NAT_1.th11 (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp) (FINSEQ_1.len_isNatural hq)) one_isNatural)
    have hrq_len : FINSEQ_1.len rq = FINSEQ_1.len q +ᶜ FUNCT_3.one := by
      rw [drop_len hr (FINSEQ_1.len_isNatural hp) hlp_le, hlen_r,
          add_assoc_r (nat_isReal (FINSEQ_1.len_isNatural hp)) (nat_isReal (FINSEQ_1.len_isNatural hq)) one_isReal,
          add_sub_left_c (nat_isReal (FINSEQ_1.len_isNatural hp)) (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hq) one_isNatural))]
    refine ⟨hq, rq, hrq, hrq_len, fun i hiN hiq => ?_⟩
    have ⟨_, h1i, hilq⟩ := (mem_dom_iff hq).mp hiq
    have hi_rq : i ∈ RELAT_1.dom rq :=
      (mem_dom_iff hrq).mpr ⟨hiN, h1i, hrq_len.symm ▸ le_trans_r (nat_isReal hiN) (nat_isReal (FINSEQ_1.len_isNatural hq)) (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hq) one_isNatural)) hilq (NAT_1.th11 (FINSEQ_1.len_isNatural hq) one_isNatural)⟩
    have hi1_rq : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom rq :=
      (mem_dom_iff hrq).mpr ⟨NAT_1.add_isNatural hiN one_isNatural,
        le_trans_r one_isReal (nat_isReal hiN) (nat_isReal (NAT_1.add_isNatural hiN one_isNatural)) h1i (NAT_1.th11 hiN one_isNatural),
        hrq_len.symm ▸ XREAL_1.th7 (nat_isReal hiN) (nat_isReal (FINSEQ_1.len_isNatural hq)) one_isReal one_isReal hilq (XXREAL_0.le_refl (re one_isReal))⟩
    have hpi_dom : FINSEQ_1.len p +ᶜ i ∈ RELAT_1.dom (FINSEQ_1.concat p q) :=
      (mem_dom_iff (FINSEQ_1.concat_isFinSequence hp hq)).mpr ⟨NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp) hiN,
        le_trans_r one_isReal (nat_isReal hiN) (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp) hiN)) h1i ((add_comm_r (nat_isReal hiN) (nat_isReal (FINSEQ_1.len_isNatural hp))) ▸ NAT_1.th11 hiN (FINSEQ_1.len_isNatural hp)),
        hlen_pq.symm ▸ XREAL_1.th7 (nat_isReal (FINSEQ_1.len_isNatural hp)) (nat_isReal (FINSEQ_1.len_isNatural hp)) (nat_isReal hiN) (nat_isReal (FINSEQ_1.len_isNatural hq)) (XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hp)))) hilq⟩
    rw [drop_apply hr (FINSEQ_1.len_isNatural hp) hlp_le hi_rq,
        drop_apply hr (FINSEQ_1.len_isNatural hp) hlp_le hi1_rq,
        add_comm_r (nat_isReal hiN) (nat_isReal (FINSEQ_1.len_isNatural hp)),
        add_comm_r (nat_isReal (NAT_1.add_isNatural hiN one_isNatural)) (nat_isReal (FINSEQ_1.len_isNatural hp)),
        ← add_assoc_r (nat_isReal (FINSEQ_1.len_isNatural hp)) (nat_isReal hiN) one_isReal,
        ← (FINSEQ_1.def7 hp hq).2.2 i hiq]
    exact hr_step (FINSEQ_1.len p +ᶜ i) (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hp) hiN) hpi_dom

/-- Registrations 8–11 (`FUNCT_7` L1926–L1993). -/
theorem funcSeqLike_isFunctionYielding {p : TarskiSet.{u}} (hp : isFuncSeqLike p) :
    FUNCOP_1.isFunctionYielding p := fun i hi => by
  obtain ⟨hpfs, r, _, _, hr_step⟩ := hp
  exact (mem_Funcs_iff.mp (hr_step i ((mem_dom_iff hpfs).mp hi).1 hi)).1

theorem empty_isFuncSeqLike : isFuncSeqLike (∅ : TarskiSet.{u}) :=
  ⟨FINSEQ_1.empty_isFinSequence, FINSEQ_1.singletonSeq ∅, FINSEQ_1.singletonSeq_isFinSequence ∅,
   by rw [singleton_len, FINSEQ_1.len_empty, zero_add_r one_isReal],
   fun i _ hi => ((XBOOLE_0.empty_iff i).mp (dom_empty_eq ▸ hi)).elim⟩

theorem singletonSeq_isFuncSeqLike {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isFuncSeqLike (FINSEQ_1.singletonSeq f) := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence f
  refine ⟨hs, FINSEQ_1.pairSeq (RELAT_1.dom f) (RELAT_1.rng f), FINSEQ_1.pairSeq_isFinSequence _ _,
    by rw [pairSeq_len, singleton_len, two_eq_one_add_one], fun i hiN hi => ?_⟩
  have ⟨_, h1i, hil⟩ := (mem_dom_iff hs).mp hi
  rw [singleton_len] at hil
  have hi1 : i = FUNCT_3.one := le_antisymm_r (nat_isReal hiN) one_isReal hil h1i
  rw [hi1, singleton_apply, pairSeq_fst, ← two_eq_one_add_one, pairSeq_snd]
  exact (mem_Funcs_iff).mpr ⟨hf, rfl, fun y hy => hy⟩

theorem exists_nonempty_funcSeqLike :
    ∃ p : TarskiSet.{u}, isFuncSeqLike p ∧ p ≠ ∅ ∧ ∀ y, y ∈ RELAT_1.rng p → y ≠ ∅ := by
  let f := FINSEQ_1.singletonSeq (∅ : TarskiSet.{u})
  have hf := (FINSEQ_1.singletonSeq_isFinSequence (∅ : TarskiSet.{u})).1
  have hfne : f ≠ ∅ := fun h0 => by
    have h1 : FINSEQ_1.len f = FUNCT_3.one := singleton_len (∅ : TarskiSet.{u}); rw [h0, FINSEQ_1.len_empty] at h1; exact zero_lt_one.2 h1
  have hpne : FINSEQ_1.singletonSeq f ≠ ∅ := fun h0 => by
    have h1 := singleton_len f; rw [h0, FINSEQ_1.len_empty] at h1; exact zero_lt_one.2 h1
  have hrf : RELAT_1.rng (FINSEQ_1.singletonSeq f) = TARSKI.singleton f :=
    ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence f)).mp rfl).2
  exact ⟨FINSEQ_1.singletonSeq f, singletonSeq_isFuncSeqLike hf, hpne, fun y hy => (TARSKI.def1 f y).mp (hrf ▸ hy) ▸ hfne⟩

/-- `FUNCT_7:61` (`Th61`) — `p is FuncSequence → p ≠ {} → dom compose(p, X) = firstdom p ∩ X`. -/
theorem th61 {p X : TarskiSet.{u}} (hp : isFuncSeqLike p) (hpne : p ≠ ∅) :
    RELAT_1.dom (compose p X) = firstdom p ∩ X := by
  obtain ⟨hpfs, r, hr, hlen_r, hr_step⟩ := hp
  have hpf := funcSeqLike_isFunctionYielding ⟨hpfs, r, hr, hlen_r, hr_step⟩
  let F := Classical.choose (compose_rec_exists p X)
  have ⟨_, _, hF0, hFs⟩ := Classical.choose_spec (compose_rec_exists p X)
  have h1p : FUNCT_3.one ∈ RELAT_1.dom p := by
    have hne0 : FINSEQ_1.len p ≠ ∅ := fun h0 => hpne (rel_eq_empty_of_dom_empty hpfs.1.1 (by rw [dom_eq_seg hpfs, h0, FINSEQ_1.seg_zero]))
    exact (mem_dom_iff hpfs).mpr ⟨one_isNatural, XXREAL_0.le_refl (re one_isReal), nat_ge_one_of_ne_zero (FINSEQ_1.len_isNatural hpfs) hne0⟩
  have hdom_p1 : RELAT_1.dom (FUNCT_1.apply p FUNCT_3.one) = FUNCT_1.apply r FUNCT_3.one :=
    ((mem_Funcs_iff).mp (hr_step FUNCT_3.one one_isNatural h1p)).2.1
  have hfd : firstdom p = FUNCT_1.apply r FUNCT_3.one := by
    unfold firstdom; rw [ite_eq_right hpne]; exact hdom_p1
  have hall : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len p →
      FUNCT_1.isFunction (FUNCT_1.apply F n) ∧
      RELAT_1.dom (FUNCT_1.apply F n) = FUNCT_1.apply r FUNCT_3.one ∩ X ∧
      RELAT_1.rng (FUNCT_1.apply F n) ⊆ FUNCT_1.apply r (n +ᶜ FUNCT_3.one) := by
    refine NAT_1.sch_NatInd (fun n => FUNCT_3.one ≤ᵉ n → n ≤ᵉ FINSEQ_1.len p →
      FUNCT_1.isFunction (FUNCT_1.apply F n) ∧
      RELAT_1.dom (FUNCT_1.apply F n) = FUNCT_1.apply r FUNCT_3.one ∩ X ∧
      RELAT_1.rng (FUNCT_1.apply F n) ⊆ FUNCT_1.apply r (n +ᶜ FUNCT_3.one)) ?_ ?_
    · intro h10 _; exact (zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 h10)).elim
    · intro k hk ih _ hk1_le
      have hk1_dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom p :=
        (mem_dom_iff hpfs).mpr ⟨NAT_1.add_isNatural hk one_isNatural, (add_comm_r one_isReal (nat_isReal hk)) ▸ NAT_1.th11 one_isNatural hk, hk1_le⟩
      have ⟨hfn_k1, hdom_k1, hrng_k1⟩ := (mem_Funcs_iff).mp (hr_step _ (NAT_1.add_isNatural hk one_isNatural) hk1_dom)
      rw [hFs k hk]
      by_cases hk0 : k = ∅
      · rw [hk0, zero_add_r one_isReal] at hfn_k1 hdom_k1 hrng_k1
        rw [hk0, zero_add_r one_isReal, hF0]
        have hcomp := FUNCT_1.comp_isFunction (FUNCT_1.id_isFunction X) hfn_k1
        refine ⟨hcomp, ?_, fun y hy => hrng_k1 y (RELAT_1.th26 (P := RELAT_1.id X) (R := FUNCT_1.apply p FUNCT_3.one) y hy)⟩
        apply TARSKI.th1; intro x
        rw [comp_dom_iff (FUNCT_1.id_isFunction X) hfn_k1, dom_id_eq _, XBOOLE_0.def4, hdom_p1]
        constructor
        · rintro ⟨hxX, hfx⟩; rw [FUNCT_1.th18 hxX] at hfx; exact ⟨hfx, hxX⟩
        · rintro ⟨hxr, hxX⟩; rw [FUNCT_1.th18 hxX]; exact ⟨hxX, hxr⟩
      · have h1k := nat_ge_one_of_ne_zero hk hk0
        have hk_le := le_trans_r (nat_isReal hk) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) (nat_isReal (FINSEQ_1.len_isNatural hpfs)) (NAT_1.th11 hk one_isNatural) hk1_le
        have ⟨hFk, hFk_dom, hFk_rng⟩ := ih h1k hk_le
        have hcomp := FUNCT_1.comp_isFunction hFk hfn_k1
        refine ⟨hcomp, ?_, fun y hy => hrng_k1 y (RELAT_1.th26 (P := FUNCT_1.apply F k) (R := FUNCT_1.apply p (k +ᶜ FUNCT_3.one)) y hy)⟩
        apply TARSKI.th1; intro x
        rw [comp_dom_iff hFk hfn_k1, hFk_dom, hdom_k1]
        exact ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, hFk_rng _ ((FUNCT_1.def3 hFk.2).mpr ⟨x, hFk_dom.symm ▸ hx, rfl⟩)⟩⟩
  have h1len : FUNCT_3.one ≤ᵉ FINSEQ_1.len p := ((mem_dom_iff hpfs).mp h1p).2.2
  rw [hfd]
  exact (hall (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hpfs) h1len (XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hpfs))))).2.1

/-- `FUNCT_7:62` (`Th62`) — `p is FuncSequence → dom compose(p, firstdom p) = firstdom p`. -/
theorem th62 {p : TarskiSet.{u}} (hp : isFuncSeqLike p) :
    RELAT_1.dom (compose p (firstdom p)) = firstdom p := by
  by_cases hp0 : p = ∅
  · rw [hp0, th57.1, th39, dom_id_eq _]
  · rw [th61 hp hp0]
    exact TARSKI.th1 fun x => ⟨fun h => ((XBOOLE_0.def4 _ _ x).mp h).1, fun h => (XBOOLE_0.def4 _ _ x).mpr ⟨h, h⟩⟩

/-- `FUNCT_7:63` — `p is FuncSequence → rng f ⊆ firstdom p → <*f*> ^ p is FuncSequence`. -/
theorem th63 {p f : TarskiSet.{u}} (hp : isFuncSeqLike p) (hf : FUNCT_1.isFunction f)
    (hrng : RELAT_1.rng f ⊆ firstdom p) :
    isFuncSeqLike (FINSEQ_1.concat (FINSEQ_1.singletonSeq f) p) := by
  by_cases hp0 : p = ∅
  · rw [hp0, (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence f)).1]
    exact singletonSeq_isFuncSeqLike hf
  · obtain ⟨hpfs, r, hr, hlen_r, hr_step⟩ := hp
    have h1p : FUNCT_3.one ∈ RELAT_1.dom p := by
      have hne0 : FINSEQ_1.len p ≠ ∅ := fun h0 => hp0 (rel_eq_empty_of_dom_empty hpfs.1.1 (by rw [dom_eq_seg hpfs, h0, FINSEQ_1.seg_zero]))
      exact (mem_dom_iff hpfs).mpr ⟨one_isNatural, XXREAL_0.le_refl (re one_isReal), nat_ge_one_of_ne_zero (FINSEQ_1.len_isNatural hpfs) hne0⟩
    have hr1 : FUNCT_1.apply r FUNCT_3.one = firstdom p := by
      unfold firstdom; rw [ite_eq_right hp0]
      exact ((mem_Funcs_iff).mp (hr_step FUNCT_3.one one_isNatural h1p)).2.1.symm
    let r' := FINSEQ_1.concat (FINSEQ_1.singletonSeq (RELAT_1.dom f)) r
    have hr' := FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence (RELAT_1.dom f)) hr
    have hfp := FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence f) hpfs
    refine ⟨hfp, r', hr', ?_, fun i hiN hi => ?_⟩
    · rw [FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence _) hr, singleton_len, hlen_r,
          FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence f) hpfs, singleton_len,
          add_assoc_r one_isReal (nat_isReal (FINSEQ_1.len_isNatural hpfs)) one_isReal]
    · have ⟨_, h1i, hile⟩ := (mem_dom_iff hfp).mp hi
      have h1sd : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq (RELAT_1.dom f)) :=
        one_mem_dom_singleton _
      have h1sf : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq f) :=
        one_mem_dom_singleton f
      by_cases hi1 : i = FUNCT_3.one
      · have h1r : FUNCT_3.one ∈ RELAT_1.dom r :=
          (mem_dom_iff hr).mpr ⟨one_isNatural, XXREAL_0.le_refl (re one_isReal),
            hlen_r.symm ▸ (add_comm_r one_isReal (nat_isReal (FINSEQ_1.len_isNatural hpfs))) ▸ NAT_1.th11 one_isNatural (FINSEQ_1.len_isNatural hpfs)⟩
        rw [hi1, (FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence f) hpfs).2.1 FUNCT_3.one h1sf, singleton_apply f,
            (FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence _) hr).2.1 FUNCT_3.one h1sd, singleton_apply,
            show FUNCT_1.apply (FINSEQ_1.concat (FINSEQ_1.singletonSeq (RELAT_1.dom f)) r) (FUNCT_3.one +ᶜ FUNCT_3.one) = FUNCT_1.apply r FUNCT_3.one by
              have hidx : FUNCT_3.one +ᶜ FUNCT_3.one = FINSEQ_1.len (FINSEQ_1.singletonSeq (RELAT_1.dom f)) +ᶜ FUNCT_3.one := by rw [singleton_len]
              rw [hidx, (FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence _) hr).2.2 FUNCT_3.one h1r], hr1]
        exact (mem_Funcs_iff).mpr ⟨hf, rfl, hrng⟩
      · obtain ⟨k, hkN, hk_eq⟩ := NAT_1.th10 one_isNatural hiN h1i
        have hk_ne0 : k ≠ ∅ := fun h0 => hi1 (by rw [hk_eq, h0, add_zero_r one_isReal])
        have h1k := nat_ge_one_of_ne_zero hkN hk_ne0
        rw [FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence f) hpfs, singleton_len] at hile
        have hk_le_p : k ≤ᵉ FINSEQ_1.len p := by
          have h := (XREAL_1.th9 (nat_isReal hiN) (nat_isReal (NAT_1.add_isNatural one_isNatural (FINSEQ_1.len_isNatural hpfs))) one_isReal).mp hile
          rwa [hk_eq, add_sub_left_c one_isReal (nat_isReal hkN), add_sub_left_c one_isReal (nat_isReal (FINSEQ_1.len_isNatural hpfs))] at h
        have hkp : k ∈ RELAT_1.dom p := (mem_dom_iff hpfs).mpr ⟨hkN, h1k, hk_le_p⟩
        have hkr : k ∈ RELAT_1.dom r := (mem_dom_iff hr).mpr ⟨hkN, h1k, hlen_r.symm ▸ le_trans_r (nat_isReal hkN) (nat_isReal (FINSEQ_1.len_isNatural hpfs)) (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hpfs) one_isNatural)) hk_le_p (NAT_1.th11 (FINSEQ_1.len_isNatural hpfs) one_isNatural)⟩
        have hk1r : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom r := (mem_dom_iff hr).mpr ⟨NAT_1.add_isNatural hkN one_isNatural,
          le_trans_r one_isReal (nat_isReal hkN) (nat_isReal (NAT_1.add_isNatural hkN one_isNatural)) h1k (NAT_1.th11 hkN one_isNatural),
          hlen_r.symm ▸ XREAL_1.th7 (nat_isReal hkN) (nat_isReal (FINSEQ_1.len_isNatural hpfs)) one_isReal one_isReal hk_le_p (XXREAL_0.le_refl (re one_isReal))⟩
        have hi_eq1 : i = FINSEQ_1.len (FINSEQ_1.singletonSeq f) +ᶜ k := by rw [singleton_len, hk_eq]
        have hi_eq2 : i = FINSEQ_1.len (FINSEQ_1.singletonSeq (RELAT_1.dom f)) +ᶜ k := by rw [singleton_len, hk_eq]
        have hi1_eq2 : i +ᶜ FUNCT_3.one = FINSEQ_1.len (FINSEQ_1.singletonSeq (RELAT_1.dom f)) +ᶜ (k +ᶜ FUNCT_3.one) := by
          rw [singleton_len, hk_eq, add_assoc_r one_isReal (nat_isReal hkN) one_isReal]
        rw [hi1_eq2, (FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence _) hr).2.2 _ hk1r]
        rw [hi_eq1, (FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence f) hpfs).2.2 k hkp]
        have heq_len : FINSEQ_1.len (FINSEQ_1.singletonSeq f) = FINSEQ_1.len (FINSEQ_1.singletonSeq (RELAT_1.dom f)) := by
          rw [singleton_len, singleton_len]
        rw [heq_len, (FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence _) hr).2.2 k hkr]
        exact hr_step k hkN hkp

/-- `FUNCT_7:64` — `p is FuncSequence → lastrng p ⊆ dom f → p ^ <*f*> is FuncSequence`. -/
theorem th64 {p f : TarskiSet.{u}} (hp : isFuncSeqLike p) (hf : FUNCT_1.isFunction f)
    (hrng : lastrng p ⊆ RELAT_1.dom f) :
    isFuncSeqLike (FINSEQ_1.concat p (FINSEQ_1.singletonSeq f)) := by
  by_cases hp0 : p = ∅
  · rw [hp0, (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence f)).2]
    exact singletonSeq_isFuncSeqLike hf
  · obtain ⟨hpfs, r, hr, hlen_r, hr_step⟩ := hp
    -- Replace r.(len p + 1) by dom f, and append rng f!
    let r_mod := update r (FINSEQ_1.len p +ᶜ FUNCT_3.one) (RELAT_1.dom f)
    have hrm := update_isFinSequence (i := FINSEQ_1.len p +ᶜ FUNCT_3.one) (x := RELAT_1.dom f) hr
    have hrm_len : FINSEQ_1.len r_mod = FINSEQ_1.len p +ᶜ FUNCT_3.one :=
      FINSEQ_1.len_eq_of_dom hrm (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hpfs) one_isNatural)
        ((th30 hr.1).trans ((dom_eq_seg hr).trans (hlen_r ▸ rfl)))
    let r' := FINSEQ_1.concat r_mod (FINSEQ_1.singletonSeq (RELAT_1.rng f))
    have hr' := FINSEQ_1.concat_isFinSequence hrm (FINSEQ_1.singletonSeq_isFinSequence (RELAT_1.rng f))
    have hpf := FINSEQ_1.concat_isFinSequence hpfs (FINSEQ_1.singletonSeq_isFinSequence f)
    have hlp1_dom_r : FINSEQ_1.len p +ᶜ FUNCT_3.one ∈ RELAT_1.dom r :=
      (mem_dom_iff hr).mpr ⟨NAT_1.add_isNatural (FINSEQ_1.len_isNatural hpfs) one_isNatural,
        (add_comm_r one_isReal (nat_isReal (FINSEQ_1.len_isNatural hpfs))) ▸ NAT_1.th11 one_isNatural (FINSEQ_1.len_isNatural hpfs),
        hlen_r.symm ▸ XXREAL_0.le_refl (re (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hpfs) one_isNatural)))⟩
    refine ⟨hpf, r', hr', ?_, fun i hiN hi => ?_⟩
    · rw [FINSEQ_1.th22 hrm (FINSEQ_1.singletonSeq_isFinSequence _), hrm_len, singleton_len,
          FINSEQ_1.th22 hpfs (FINSEQ_1.singletonSeq_isFinSequence f), singleton_len]
    · have ⟨_, h1i, hile⟩ := (mem_dom_iff hpf).mp hi
      rw [FINSEQ_1.th22 hpfs (FINSEQ_1.singletonSeq_isFinSequence f), singleton_len] at hile
      have hi_rm : i ∈ RELAT_1.dom r_mod := (mem_dom_iff hrm).mpr ⟨hiN, h1i, hrm_len.symm ▸ hile⟩
      by_cases hi_last : i = FINSEQ_1.len p +ᶜ FUNCT_3.one
      · have h1sf : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq f) :=
          one_mem_dom_singleton f
        have h1sr : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq (RELAT_1.rng f)) :=
          one_mem_dom_singleton _
        have hi_rm' : FINSEQ_1.len p +ᶜ FUNCT_3.one ∈ RELAT_1.dom r_mod := hi_last ▸ hi_rm
        rw [hi_last, (FINSEQ_1.def7 hpfs (FINSEQ_1.singletonSeq_isFinSequence f)).2.2 FUNCT_3.one h1sf, singleton_apply f,
            (FINSEQ_1.def7 hrm (FINSEQ_1.singletonSeq_isFinSequence _)).2.1 _ hi_rm',
            th31 hr.1 hlp1_dom_r, ← hrm_len,
            (FINSEQ_1.def7 hrm (FINSEQ_1.singletonSeq_isFinSequence _)).2.2 FUNCT_3.one h1sr, singleton_apply]
        exact (mem_Funcs_iff).mpr ⟨hf, rfl, fun y hy => hy⟩
      · have hi_le_p : i ≤ᵉ FINSEQ_1.len p := by
          have h1 := (nat_lt_iff_add_one_le hiN (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hpfs) one_isNatural)).mp ⟨hile, hi_last⟩
          have h2 := (XREAL_1.th9 (nat_isReal (NAT_1.add_isNatural hiN one_isNatural)) (nat_isReal (NAT_1.add_isNatural (FINSEQ_1.len_isNatural hpfs) one_isNatural)) one_isReal).mp h1
          rwa [add_sub_c (nat_isReal hiN) one_isReal, add_sub_c (nat_isReal (FINSEQ_1.len_isNatural hpfs)) one_isReal] at h2
        have hip : i ∈ RELAT_1.dom p := (mem_dom_iff hpfs).mpr ⟨hiN, h1i, hi_le_p⟩
        have hi1_rm : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom r_mod :=
          (mem_dom_iff hrm).mpr ⟨NAT_1.add_isNatural hiN one_isNatural,
            le_trans_r one_isReal (nat_isReal hiN) (nat_isReal (NAT_1.add_isNatural hiN one_isNatural)) h1i (NAT_1.th11 hiN one_isNatural),
            hrm_len.symm ▸ XREAL_1.th7 (nat_isReal hiN) (nat_isReal (FINSEQ_1.len_isNatural hpfs)) one_isReal one_isReal hi_le_p (XXREAL_0.le_refl (re one_isReal))⟩
        rw [(FINSEQ_1.def7 hpfs (FINSEQ_1.singletonSeq_isFinSequence f)).2.1 i hip,
            (FINSEQ_1.def7 hrm (FINSEQ_1.singletonSeq_isFinSequence _)).2.1 i hi_rm,
            (FINSEQ_1.def7 hrm (FINSEQ_1.singletonSeq_isFinSequence _)).2.1 (i +ᶜ FUNCT_3.one) hi1_rm,
            th32 hr.1 (fun h => hi_last h.symm)]
        by_cases hi1_eq : i +ᶜ FUNCT_3.one = FINSEQ_1.len p +ᶜ FUNCT_3.one
        · have hi_eq_lp : i = FINSEQ_1.len p := by
            have h := congrArg (fun w => w -ᶜ FUNCT_3.one) hi1_eq
            rwa [add_sub_c (nat_isReal hiN) one_isReal, add_sub_c (nat_isReal (FINSEQ_1.len_isNatural hpfs)) one_isReal] at h
          rw [hi1_eq, th31 hr.1 hlp1_dom_r]
          have ⟨hfi, hdi, _⟩ := (mem_Funcs_iff).mp (hr_step i hiN hip)
          refine (mem_Funcs_iff).mpr ⟨hfi, hdi, ?_⟩
          rw [hi_eq_lp]; unfold lastrng at hrng; rw [ite_eq_right hp0] at hrng; exact hrng
        · rw [th32 hr.1 (fun h => hi1_eq h.symm)]
          exact hr_step i hiN hip

/-- `FUNCT_7:65` — `p is FuncSequence → x ∈ firstdom p → x ∈ X → apply(p, x).(len p + 1) = compose(p, X).x`. -/
theorem th65 {p x X : TarskiSet.{u}} (hp : isFuncSeqLike p)
    (hx1 : x ∈ firstdom p) (hxX : x ∈ X) :
    FUNCT_1.apply (applySeq p x) (FINSEQ_1.len p +ᶜ FUNCT_3.one) = FUNCT_1.apply (compose p X) x := by
  have hpne : p ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff x).mp (by rw [h0, th57.1] at hx1; exact hx1)
  obtain ⟨hpfs, r, hr, hlen_r, hr_step⟩ := hp
  let F := Classical.choose (compose_rec_exists p X)
  have ⟨_, _, hF0, hFs⟩ := Classical.choose_spec (compose_rec_exists p X)
  have ⟨_, _, hap1, hap_step⟩ := def5 (x := x) hpfs
  have h1p : FUNCT_3.one ∈ RELAT_1.dom p := by
    have hne0 : FINSEQ_1.len p ≠ ∅ := fun h0 => hpne (rel_eq_empty_of_dom_empty hpfs.1.1 (by rw [dom_eq_seg hpfs, h0, FINSEQ_1.seg_zero]))
    exact (mem_dom_iff hpfs).mpr ⟨one_isNatural, XXREAL_0.le_refl (re one_isReal), nat_ge_one_of_ne_zero (FINSEQ_1.len_isNatural hpfs) hne0⟩
  have hxr1 : x ∈ FUNCT_1.apply r FUNCT_3.one := by
    have hr1 := ((mem_Funcs_iff).mp (hr_step FUNCT_3.one one_isNatural h1p)).2.1
    unfold firstdom at hx1; rw [ite_eq_right hpne] at hx1; exact hr1 ▸ hx1
  have hall : ∀ n, ORDINAL1.isNatural n → n ≤ᵉ FINSEQ_1.len p →
      FUNCT_1.isFunction (FUNCT_1.apply F n) ∧
      x ∈ RELAT_1.dom (FUNCT_1.apply F n) ∧
      FUNCT_1.apply (FUNCT_1.apply F n) x ∈ FUNCT_1.apply r (n +ᶜ FUNCT_3.one) ∧
      FUNCT_1.apply (applySeq p x) (n +ᶜ FUNCT_3.one) = FUNCT_1.apply (FUNCT_1.apply F n) x := by
    refine NAT_1.sch_NatInd (fun n => n ≤ᵉ FINSEQ_1.len p →
      FUNCT_1.isFunction (FUNCT_1.apply F n) ∧
      x ∈ RELAT_1.dom (FUNCT_1.apply F n) ∧
      FUNCT_1.apply (FUNCT_1.apply F n) x ∈ FUNCT_1.apply r (n +ᶜ FUNCT_3.one) ∧
      FUNCT_1.apply (applySeq p x) (n +ᶜ FUNCT_3.one) = FUNCT_1.apply (FUNCT_1.apply F n) x) ?_ ?_
    · intro _
      rw [hF0, zero_add_r one_isReal, dom_id_eq _, FUNCT_1.th18 hxX, hap1]
      exact ⟨FUNCT_1.id_isFunction X, hxX, hxr1, rfl⟩
    · intro k hk ih hk1_le
      have hk_le := le_trans_r (nat_isReal hk) (nat_isReal (NAT_1.add_isNatural hk one_isNatural)) (nat_isReal (FINSEQ_1.len_isNatural hpfs)) (NAT_1.th11 hk one_isNatural) hk1_le
      have ⟨hFk_fn, hxFk, hFkx_r, hapk⟩ := ih hk_le
      have hk1_dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom p :=
        (mem_dom_iff hpfs).mpr ⟨NAT_1.add_isNatural hk one_isNatural, (add_comm_r one_isReal (nat_isReal hk)) ▸ NAT_1.th11 one_isNatural hk, hk1_le⟩
      have ⟨hfn_k1, hdom_k1, hrng_k1⟩ := (mem_Funcs_iff).mp (hr_step _ (NAT_1.add_isNatural hk one_isNatural) hk1_dom)
      have hx_in_k1 : FUNCT_1.apply (FUNCT_1.apply F k) x ∈ RELAT_1.dom (FUNCT_1.apply p (k +ᶜ FUNCT_3.one)) :=
        hdom_k1.symm ▸ hFkx_r
      have hxFk1 : x ∈ RELAT_1.dom (RELAT_1.comp (FUNCT_1.apply F k) (FUNCT_1.apply p (k +ᶜ FUNCT_3.one))) :=
        (comp_dom_iff hFk_fn hfn_k1).mpr ⟨hxFk, hx_in_k1⟩
      rw [hFs k hk]
      refine ⟨FUNCT_1.comp_isFunction hFk_fn hfn_k1, hxFk1, ?_, ?_⟩
      · rw [comp_apply_eq hFk_fn hfn_k1 hxFk1]
        exact hrng_k1 _ ((FUNCT_1.def3 hfn_k1.2).mpr ⟨_, hx_in_k1, rfl⟩)
      · rw [comp_apply_eq hFk_fn hfn_k1 hxFk1, hap_step _ (NAT_1.add_isNatural hk one_isNatural) hk1_dom, hapk]
  exact (hall (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hpfs) (XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hpfs))))).2.2.2

/-- `FUNCT_7:def 9` — `FuncSequence of X, Y`. -/
def isFuncSequenceOf (X Y F : TarskiSet.{u}) : Prop :=
  isFuncSeqLike F ∧ firstdom F = X ∧ lastrng F ⊆ Y

theorem isFuncSequenceOf_exists {X Y : TarskiSet.{u}} (hXY : Y = ∅ → X = ∅) :
    ∃ F, isFuncSequenceOf X Y F := by
  by_cases hX0 : X = ∅
  · exact ⟨∅, empty_isFuncSeqLike, hX0 ▸ th57.1, fun y hy => ((XBOOLE_0.empty_iff y).mp (th57.2 ▸ hy)).elim⟩
  · have hYne : Y ≠ ∅ := fun h => hX0 (hXY h)
    obtain ⟨y0, hy0⟩ := XBOOLE_0.th7 hYne
    let f := FUNCOP_1.mapsTo X y0
    have hf := FUNCOP_1.mapsTo_isFunction X y0
    have hdom : RELAT_1.dom f = X := (FUNCOP_1.th13 X y0).1
    have hrng : RELAT_1.rng f ⊆ Y := fun y hy =>
      (TARSKI.def1 y0 y).mp ((FUNCOP_1.th13 X y0).2 y hy) ▸ hy0
    refine ⟨FINSEQ_1.singletonSeq f, singletonSeq_isFuncSeqLike hf, ?_, ?_⟩
    · have h := (th58 hf FINSEQ_1.empty_isFinSequence).1
      rwa [(FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence f)).1, hdom] at h
    · have h := (th58 hf FINSEQ_1.empty_isFinSequence).2
      rw [(FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence f)).2] at h
      rw [h]; exact hrng

/-- Redefinition (`FUNCT_7` L2333): for `Y ≠ ∅` and `F : FuncSequence of X, Y`,
    `compose(F, X)` is a `Function of X, Y`. -/
theorem compose_isFunctionOf {X Y F : TarskiSet.{u}} (_hY : Y ≠ ∅) (hF : isFuncSequenceOf X Y F) :
    FUNCT_2.isFunctionOf (compose F X) X Y := by
  have hfn := compose_isFunction (X := X) hF.1.1 (funcSeqLike_isFunctionYielding hF.1)
  have hdom : RELAT_1.dom (compose F X) = X := by
    rw [← hF.2.1]; exact th62 hF.1
  have hrng : RELAT_1.rng (compose F X) ⊆ Y := by
    by_cases hF0 : F = ∅
    · have hX0 : X = ∅ := hF.2.1.symm.trans (hF0 ▸ th57.1)
      rw [hF0, hX0, th39]
      intro y hy; exact ((XBOOLE_0.empty_iff y).mp (rng_id_eq ∅ ▸ hy)).elim
    · exact XBOOLE_1.th1 (th59 hF.1.1 (funcSeqLike_isFunctionYielding hF.1) hF0) hF.2.2
  exact mk_isFunctionOf hfn hdom hrng

/-- `FUNCT_7:def 10` — `FuncSequence of q` (along a non-empty, non-empty-yielding FinSequence `q`). -/
def isFuncSequenceAlong (q p : TarskiSet.{u}) : Prop :=
  FINSEQ_1.isFinSequence p ∧
  FINSEQ_1.len p +ᶜ FUNCT_3.one = FINSEQ_1.len q ∧
  ∀ i, ORDINAL1.isNatural i → i ∈ RELAT_1.dom p →
    FUNCT_1.apply p i ∈ FUNCT_2.Funcs (FUNCT_1.apply q i) (FUNCT_1.apply q (i +ᶜ FUNCT_3.one))

/-- Registration 12 (`FUNCT_7` L2403): every `FuncSequence of q` is `FuncSeq-like` and non-empty-yielding. -/
theorem funcSequenceAlong_isFuncSeqLike {q p : TarskiSet.{u}}
    (hq : FINSEQ_1.isFinSequence q) (hq_ne_yield : ∀ y, y ∈ RELAT_1.rng q → y ≠ ∅)
    (hp : isFuncSequenceAlong q p) :
    isFuncSeqLike p ∧ ∀ y, y ∈ RELAT_1.rng p → y ≠ ∅ := by
  refine ⟨⟨hp.1, q, hq, hp.2.1.symm, hp.2.2⟩, fun y hy => ?_⟩
  obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hp.1.1.2).mp hy
  have hiN := ((mem_dom_iff hp.1).mp hi).1
  have ⟨_, hdom_i, _⟩ := (mem_Funcs_iff).mp (hp.2.2 i hiN hi)
  have hiq : i ∈ RELAT_1.dom q := ((th22 hq hp.1 hp.2.1.symm hiN).mp hi).1
  have hqi_ne : FUNCT_1.apply q i ≠ ∅ := hq_ne_yield _ ((FUNCT_1.def3 hq.1.2).mpr ⟨i, hiq, rfl⟩)
  intro h0; apply hqi_ne; rw [← hdom_i, h0, dom_empty_eq]

/-- `FUNCT_7:66` (`Th66`) — For `p : FuncSequence of q`, `p ≠ {} → firstdom p = q.1 ∧ lastrng p ⊆ q.(len q)`. -/
theorem th66 {q p : TarskiSet.{u}} (_hq : FINSEQ_1.isFinSequence q)
    (hp : isFuncSequenceAlong q p) (hpne : p ≠ ∅) :
    firstdom p = FUNCT_1.apply q FUNCT_3.one ∧ lastrng p ⊆ FUNCT_1.apply q (FINSEQ_1.len q) := by
  have hlen_ne0 : FINSEQ_1.len p ≠ ∅ := fun h0 =>
    hpne (rel_eq_empty_of_dom_empty hp.1.1.1 (by rw [dom_eq_seg hp.1, h0, FINSEQ_1.seg_zero]))
  have h1len := nat_ge_one_of_ne_zero (FINSEQ_1.len_isNatural hp.1) hlen_ne0
  have h1p : FUNCT_3.one ∈ RELAT_1.dom p := (mem_dom_iff hp.1).mpr ⟨one_isNatural, XXREAL_0.le_refl (re one_isReal), h1len⟩
  have hlp : FINSEQ_1.len p ∈ RELAT_1.dom p :=
    (mem_dom_iff hp.1).mpr ⟨FINSEQ_1.len_isNatural hp.1, h1len, XXREAL_0.le_refl (re (nat_isReal (FINSEQ_1.len_isNatural hp.1)))⟩
  constructor
  · unfold firstdom; rw [ite_eq_right hpne]
    exact ((mem_Funcs_iff).mp (hp.2.2 FUNCT_3.one one_isNatural h1p)).2.1
  · unfold lastrng; rw [ite_eq_right hpne, ← hp.2.1]
    exact ((mem_Funcs_iff).mp (hp.2.2 (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hp.1) hlp)).2.2

/-- `FUNCT_7:67` — For `p : FuncSequence of q`, `dom compose(p, q.1) = q.1 ∧ rng compose(p, q.1) ⊆ q.(len q)`. -/
theorem th67 {q p : TarskiSet.{u}} (hq : FINSEQ_1.isFinSequence q)
    (hp : isFuncSequenceAlong q p) :
    RELAT_1.dom (compose p (FUNCT_1.apply q FUNCT_3.one)) = FUNCT_1.apply q FUNCT_3.one ∧
    RELAT_1.rng (compose p (FUNCT_1.apply q FUNCT_3.one)) ⊆ FUNCT_1.apply q (FINSEQ_1.len q) := by
  by_cases hp0 : p = ∅
  · have hq1 : FINSEQ_1.len q = FUNCT_3.one := by rw [← hp.2.1, hp0, FINSEQ_1.len_empty, zero_add_r one_isReal]
    rw [hp0, th39, hq1, dom_id_eq _, rng_id_eq _]
    exact ⟨rfl, fun y hy => hy⟩
  · have hfl : isFuncSeqLike p := ⟨hp.1, q, hq, hp.2.1.symm, hp.2.2⟩
    have ⟨hfd, hlr⟩ := th66 hq hp hp0
    refine ⟨by rw [← hfd]; exact th62 hfl,
            XBOOLE_1.th1 (th59 hp.1 (funcSeqLike_isFunctionYielding hfl) hp0) hlr⟩

/-! ## Iteration of relations and functions `iter(R, n)` (`Def11`, `Reg13`–`Reg14`, `Th68`–`Th88`) -/

/-- Registration 13 (`FUNCT_7` L2473): values of a `Function of NAT, bool [:X, X:]` are relations. -/
theorem relSeq_apply_isRelation {X f n : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f NUMBERS.NAT (ZFMISC_1.bool (ZFMISC_1.product X X)))
    (hn : ORDINAL1.isNatural n) :
    RELAT_1.isRelation (FUNCT_1.apply f n) := by
  have hne : ZFMISC_1.bool (ZFMISC_1.product X X) ≠ ∅ := fun h0 =>
    (XBOOLE_0.empty_iff ∅).mp (h0 ▸ (ZFMISC_1.def1 (ZFMISC_1.product X X) ∅).mpr fun z hz => ((XBOOLE_0.empty_iff z).mp hz).elim)
  have hdom : RELAT_1.dom f = NUMBERS.NAT := functionOf_dom_eq hf hne
  have hmem : FUNCT_1.apply f n ∈ ZFMISC_1.bool (ZFMISC_1.product X X) :=
    FUNCT_2.functionOf_rng_sub hf _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨n, hdom.symm ▸ (ORDINAL1.def12 n).mp hn, rfl⟩)
  intro z hz
  obtain ⟨a, b, _, _, rfl⟩ := (ZFMISC_1.def2 X X z).mp ((ZFMISC_1.def1 _ _).mp hmem z hz)
  exact ⟨a, b, rfl⟩

theorem iter_rec_exists (R : TarskiSet.{u}) :
    ∃ p, FUNCT_1.isFunction p ∧ RELAT_1.dom p = NUMBERS.NAT ∧
      FUNCT_1.apply p ∅ = RELAT_1.id (RELAT_1.field R) ∧
      ∀ k, ORDINAL1.isNatural k →
        FUNCT_1.apply p (k +ᶜ FUNCT_3.one) = RELAT_1.comp (FUNCT_1.apply p k) R :=
  NAT_1.sch_LambdaRecEx (RELAT_1.id (RELAT_1.field R)) (fun _ v => RELAT_1.comp v R)

/-- `FUNCT_7:def 11` — `iter(R, n)`: `n`-fold composition of relation `R`. -/
noncomputable def iter (R n : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (Classical.choose (iter_rec_exists R)) n

/-- `FUNCT_7:68` (`Th68`) — `iter(R, 0) = id(field R)`. -/
theorem th68 (R : TarskiSet.{u}) : iter R ∅ = RELAT_1.id (RELAT_1.field R) :=
  (Classical.choose_spec (iter_rec_exists R)).2.2.1

/-- `FUNCT_7:69` (`Th69`) — `iter(R, n + 1) = R * iter(R, n)`. -/
theorem th69 (R : TarskiSet.{u}) {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    iter R (n +ᶜ FUNCT_3.one) = RELAT_1.comp (iter R n) R :=
  (Classical.choose_spec (iter_rec_exists R)).2.2.2 n hn

theorem iter_isRelation {R n : TarskiSet.{u}} (_hR : RELAT_1.isRelation R) (hn : ORDINAL1.isNatural n) :
    RELAT_1.isRelation (iter R n) := by
  refine NAT_1.sch_NatInd (fun k => RELAT_1.isRelation (iter R k)) ?_ ?_ n hn
  · rw [th68]; exact (FUNCT_1.id_isFunction (RELAT_1.field R)).1
  · intro k hk _; rw [th69 R hk]; exact RELAT_1.comp_isRelation (iter R k) R

/-- Registration 14 (`FUNCT_7` L2562): `iter(f, n)` is a function when `f` is a function. -/
theorem iter_isFunction {f n : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hn : ORDINAL1.isNatural n) :
    FUNCT_1.isFunction (iter f n) := by
  refine NAT_1.sch_NatInd (fun k => FUNCT_1.isFunction (iter f k)) ?_ ?_ n hn
  · rw [th68]; exact FUNCT_1.id_isFunction (RELAT_1.field f)
  · intro k hk ih; rw [th69 f hk]; exact FUNCT_1.comp_isFunction ih hf

private theorem id_field_comp_left {R : TarskiSet.{u}} (hR : RELAT_1.isRelation R) :
    RELAT_1.comp (RELAT_1.id (RELAT_1.field R)) R = R := by
  apply TARSKI.th1; intro z; constructor
  · intro hz
    obtain ⟨a, b, rfl⟩ := RELAT_1.comp_isRelation _ R z hz
    obtain ⟨c, hac, hcb⟩ := (RELAT_1.def8 (RELAT_1.id (RELAT_1.field R)) R a b).mp hz
    have heq := ((RELAT_1.def10 (RELAT_1.field R) a c).mp hac).2
    exact heq ▸ hcb
  · intro hz
    obtain ⟨a, b, rfl⟩ := hR z hz
    exact (RELAT_1.def8 (RELAT_1.id (RELAT_1.field R)) R a b).mpr
      ⟨a, (RELAT_1.def10 (RELAT_1.field R) a a).mpr ⟨(RELAT_1.th15 hz).1, rfl⟩, hz⟩

private theorem id_field_comp_right {R : TarskiSet.{u}} (hR : RELAT_1.isRelation R) :
    RELAT_1.comp R (RELAT_1.id (RELAT_1.field R)) = R := by
  apply TARSKI.th1; intro z; constructor
  · intro hz
    obtain ⟨a, b, rfl⟩ := RELAT_1.comp_isRelation R _ z hz
    obtain ⟨c, hac, hcb⟩ := (RELAT_1.def8 R (RELAT_1.id (RELAT_1.field R)) a b).mp hz
    have heq := ((RELAT_1.def10 (RELAT_1.field R) c b).mp hcb).2
    exact heq ▸ hac
  · intro hz
    obtain ⟨a, b, rfl⟩ := hR z hz
    exact (RELAT_1.def8 R (RELAT_1.id (RELAT_1.field R)) a b).mpr
      ⟨b, hz, (RELAT_1.def10 (RELAT_1.field R) b b).mpr ⟨(RELAT_1.th15 hz).2, rfl⟩⟩

/-- `FUNCT_7:70` (`Th70`) — `iter(R, 1) = R`. -/
theorem th70 {R : TarskiSet.{u}} (hR : RELAT_1.isRelation R) : iter R FUNCT_3.one = R := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ∅ +ᶜ FUNCT_3.one := (zero_add_r one_isReal).symm
  rw [h1, th69 R zero_isNatural, th68, id_field_comp_left hR]

/-- `FUNCT_7:71` (`Th71`) — `iter(R, n + 1) = iter(R, n) * R`. -/
theorem th71 {R n : TarskiSet.{u}} (hR : RELAT_1.isRelation R) (hn : ORDINAL1.isNatural n) :
    iter R (n +ᶜ FUNCT_3.one) = RELAT_1.comp R (iter R n) := by
  refine NAT_1.sch_NatInd (fun k => iter R (k +ᶜ FUNCT_3.one) = RELAT_1.comp R (iter R k)) ?_ ?_ n hn
  · rw [zero_add_r one_isReal, th70 hR, th68, id_field_comp_right hR]
  · intro k hk ih
    rw [th69 R (NAT_1.add_isNatural hk one_isNatural), ih, comp_assoc_r, ← th69 R hk, ih]

/-- `FUNCT_7:72` (`Th72`) — `dom iter(R, n) ⊆ field R ∧ rng iter(R, n) ⊆ field R`. -/
theorem th72 {R n : TarskiSet.{u}} (_hR : RELAT_1.isRelation R) (hn : ORDINAL1.isNatural n) :
    RELAT_1.dom (iter R n) ⊆ RELAT_1.field R ∧ RELAT_1.rng (iter R n) ⊆ RELAT_1.field R := by
  refine NAT_1.sch_NatInd (fun k => RELAT_1.dom (iter R k) ⊆ RELAT_1.field R ∧ RELAT_1.rng (iter R k) ⊆ RELAT_1.field R) ?_ ?_ n hn
  · rw [th68, dom_id_eq _, rng_id_eq _]; exact ⟨fun _ h => h, fun _ h => h⟩
  · intro k hk ⟨hd, _⟩
    rw [th69 R hk]
    exact ⟨XBOOLE_1.th1 (RELAT_1.th25 (P := iter R k) (R := R)) hd,
           XBOOLE_1.th1 (RELAT_1.th26 (P := iter R k) (R := R)) (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx))⟩

/-- `FUNCT_7:73` — `n ≠ 0 → dom iter(R, n) ⊆ dom R ∧ rng iter(R, n) ⊆ rng R`. -/
theorem th73 {R n : TarskiSet.{u}} (hR : RELAT_1.isRelation R) (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅) :
    RELAT_1.dom (iter R n) ⊆ RELAT_1.dom R ∧ RELAT_1.rng (iter R n) ⊆ RELAT_1.rng R := by
  obtain ⟨k, hkN, rfl⟩ := (NAT_1.th6 hn).resolve_left hn0
  exact ⟨by rw [th71 hR hkN]; exact RELAT_1.th25 (P := R) (R := iter R k),
         by rw [th69 R hkN]; exact RELAT_1.th26 (P := iter R k) (R := R)⟩

/-- `FUNCT_7:74` (`Th74`) — `rng R ⊆ dom R → dom iter(R, n) = dom R ∧ rng iter(R, n) ⊆ dom R`. -/
theorem th74 {R n : TarskiSet.{u}} (_hR : RELAT_1.isRelation R) (hn : ORDINAL1.isNatural n)
    (hrng : RELAT_1.rng R ⊆ RELAT_1.dom R) :
    RELAT_1.dom (iter R n) = RELAT_1.dom R ∧ RELAT_1.rng (iter R n) ⊆ RELAT_1.dom R := by
  have hfield : RELAT_1.field R = RELAT_1.dom R := by
    apply TARSKI.th1; intro x; rw [RELAT_1.field, XBOOLE_0.def3]
    exact ⟨fun h => h.elim id (hrng x), Or.inl⟩
  refine NAT_1.sch_NatInd (fun k => RELAT_1.dom (iter R k) = RELAT_1.dom R ∧ RELAT_1.rng (iter R k) ⊆ RELAT_1.dom R) ?_ ?_ n hn
  · rw [th68, hfield, dom_id_eq _, rng_id_eq _]; exact ⟨rfl, fun _ h => h⟩
  · intro k hk ⟨hdk, hrk⟩
    rw [th69 R hk]
    refine ⟨?_, XBOOLE_1.th1 (RELAT_1.th26 (P := iter R k) (R := R)) hrng⟩
    apply TARSKI.th1; intro x; constructor
    · intro hx; exact hdk ▸ RELAT_1.th25 (P := iter R k) (R := R) x hx
    · intro hx
      obtain ⟨y, hxy⟩ := (RELAT_1.dom_iff (iter R k) x).mp (hdk.symm ▸ hx)
      have hy_dom : y ∈ RELAT_1.dom R := hrk y ((RELAT_1.rng_iff (iter R k) y).mpr ⟨x, hxy⟩)
      obtain ⟨z, hyz⟩ := (RELAT_1.dom_iff R y).mp hy_dom
      exact (RELAT_1.dom_iff _ x).mpr ⟨z, (RELAT_1.def8 (iter R k) R x z).mpr ⟨y, hxy, hyz⟩⟩

/-- `FUNCT_7:75` (`Th75`) — `id(field R) * iter(R, n) = iter(R, n)`. -/
theorem th75 {R n : TarskiSet.{u}} (hR : RELAT_1.isRelation R) (hn : ORDINAL1.isNatural n) :
    RELAT_1.comp (iter R n) (RELAT_1.id (RELAT_1.field R)) = iter R n := by
  have ⟨_, hrng⟩ := th72 hR hn
  have hir := iter_isRelation hR hn
  apply TARSKI.th1; intro z; constructor
  · intro hz
    obtain ⟨a, b, rfl⟩ := RELAT_1.comp_isRelation (iter R n) _ z hz
    obtain ⟨c, hac, hcb⟩ := (RELAT_1.def8 (iter R n) (RELAT_1.id (RELAT_1.field R)) a b).mp hz
    exact ((RELAT_1.def10 (RELAT_1.field R) c b).mp hcb).2 ▸ hac
  · intro hz
    obtain ⟨a, b, rfl⟩ := hir z hz
    exact (RELAT_1.def8 (iter R n) (RELAT_1.id (RELAT_1.field R)) a b).mpr
      ⟨b, hz, (RELAT_1.def10 (RELAT_1.field R) b b).mpr ⟨hrng b ((RELAT_1.rng_iff _ b).mpr ⟨a, hz⟩), rfl⟩⟩

/-- `FUNCT_7:76` — `iter(R, n) * id(field R) = iter(R, n)`. -/
theorem th76 {R n : TarskiSet.{u}} (hR : RELAT_1.isRelation R) (hn : ORDINAL1.isNatural n) :
    RELAT_1.comp (RELAT_1.id (RELAT_1.field R)) (iter R n) = iter R n := by
  have ⟨hdom, _⟩ := th72 hR hn
  have hir := iter_isRelation hR hn
  apply TARSKI.th1; intro z; constructor
  · intro hz
    obtain ⟨a, b, rfl⟩ := RELAT_1.comp_isRelation _ (iter R n) z hz
    obtain ⟨c, hac, hcb⟩ := (RELAT_1.def8 (RELAT_1.id (RELAT_1.field R)) (iter R n) a b).mp hz
    exact ((RELAT_1.def10 (RELAT_1.field R) a c).mp hac).2 ▸ hcb
  · intro hz
    obtain ⟨a, b, rfl⟩ := hir z hz
    exact (RELAT_1.def8 (RELAT_1.id (RELAT_1.field R)) (iter R n) a b).mpr
      ⟨a, (RELAT_1.def10 (RELAT_1.field R) a a).mpr ⟨hdom a ((RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩), rfl⟩, hz⟩

/-- `FUNCT_7:77` (`Th77`) — `iter(R, m) * iter(R, n) = iter(R, n + m)`. -/
theorem th77 {R m n : TarskiSet.{u}} (hR : RELAT_1.isRelation R)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    RELAT_1.comp (iter R n) (iter R m) = iter R (n +ᶜ m) := by
  refine NAT_1.sch_NatInd (fun k => RELAT_1.comp (iter R n) (iter R k) = iter R (n +ᶜ k)) ?_ ?_ m hm
  · rw [th68, add_zero_r (nat_isReal hn), th75 hR hn]
  · intro k hk ih
    rw [th69 R hk, ← comp_assoc_r, ih, ← add_assoc_r (nat_isReal hn) (nat_isReal hk) one_isReal,
        th69 R (NAT_1.add_isNatural hn hk)]

/-- `FUNCT_7:78` — `n ≠ 0 → iter(iter(R, m), n) = iter(R, m * n)`. -/
theorem th78 {R m n : TarskiSet.{u}} (hR : RELAT_1.isRelation R)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅) :
    iter (iter R m) n = iter R (m *ᶜ n) := by
  have hall : ∀ k, ORDINAL1.isNatural k → k ≠ ∅ → iter (iter R m) k = iter R (m *ᶜ k) := by
    refine NAT_1.sch_NatInd (fun k => k ≠ ∅ → iter (iter R m) k = iter R (m *ᶜ k))
      (fun h => (h rfl).elim) fun k hk ih _ => ?_
    by_cases hk0 : k = ∅
    · rw [hk0, zero_add_r one_isReal, th70 (iter_isRelation hR hm), mul_one_r (nat_isReal hm)]
    · rw [th69 (iter R m) hk, ih hk0, th77 hR hm (NAT_1.mul_isNatural hm hk),
          mul_add_r (nat_isReal hm) (nat_isReal hk) one_isReal,
          mul_one_r (nat_isReal hm)]
  exact hall n hn hn0

/-- `FUNCT_7:79` (`Th79`) — `rng R ⊆ dom R → iter(iter(R, m), n) = iter(R, m * n)`. -/
theorem th79 {R m n : TarskiSet.{u}} (hR : RELAT_1.isRelation R)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n)
    (hrng : RELAT_1.rng R ⊆ RELAT_1.dom R) :
    iter (iter R m) n = iter R (m *ᶜ n) := by
  by_cases hn0 : n = ∅
  · rw [hn0, mul_zero_r (nat_isReal hm), th68, th68]
    have ⟨hdm, hrm⟩ := th74 hR hm hrng
    have hf1 : RELAT_1.field (iter R m) = RELAT_1.dom R := by
      apply TARSKI.th1; intro x; rw [RELAT_1.field, XBOOLE_0.def3, hdm]
      exact ⟨fun h => h.elim id (hrm x), Or.inl⟩
    have hf2 : RELAT_1.field R = RELAT_1.dom R := by
      apply TARSKI.th1; intro x; rw [RELAT_1.field, XBOOLE_0.def3]
      exact ⟨fun h => h.elim id (hrng x), Or.inl⟩
    rw [hf1, hf2]
  · exact th78 hR hm hn hn0

/-- `FUNCT_7:80` — `iter({}, n) = {}`. -/
theorem th80 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : iter (∅ : TarskiSet.{u}) n = ∅ := by
  refine NAT_1.sch_NatInd (fun k => iter (∅ : TarskiSet.{u}) k = ∅) ?_ ?_ n hn
  · rw [th68]
    have hf0 : RELAT_1.field (∅ : TarskiSet.{u}) = ∅ := by
      rw [RELAT_1.field, dom_empty_eq, rng_empty_eq]
      exact TARSKI.th1 fun x => ⟨fun h => ((XBOOLE_0.def3 _ _ x).mp h).elim id id, fun h => (XBOOLE_0.def3 _ _ x).mpr (Or.inl h)⟩
    rw [hf0]; exact rel_eq_empty_of_dom_empty (FUNCT_1.id_isFunction ∅).1 (dom_id_eq ∅)
  · intro k hk ih
    rw [th69 ∅ hk, ih]
    exact rel_eq_empty_of_dom_empty (RELAT_1.comp_isRelation ∅ ∅)
      (TARSKI.th1 fun x => ⟨fun hx => ((XBOOLE_0.empty_iff x).mp (dom_empty_eq ▸ RELAT_1.th25 (P := ∅) (R := ∅) x hx)).elim, fun hx => ((XBOOLE_0.empty_iff x).mp hx).elim⟩)

/-- `FUNCT_7:81` — `iter(id X, n) = id X`. -/
theorem th81 (X : TarskiSet.{u}) {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    iter (RELAT_1.id X) n = RELAT_1.id X := by
  have hf : RELAT_1.field (RELAT_1.id X) = X := by
    rw [RELAT_1.field, dom_id_eq _, rng_id_eq _]
    exact TARSKI.th1 fun x => ⟨fun h => ((XBOOLE_0.def3 _ _ x).mp h).elim id id, fun h => (XBOOLE_0.def3 _ _ x).mpr (Or.inl h)⟩
  refine NAT_1.sch_NatInd (fun k => iter (RELAT_1.id X) k = RELAT_1.id X) ?_ ?_ n hn
  · rw [th68, hf]
  · intro k hk ih; rw [th69 _ hk, ih]; exact th1 (FUNCT_1.id_isFunction X) (fun x hx => rng_id_eq X ▸ hx)

/-- `FUNCT_7:82` — `rng R misses dom R → iter(R, 2) = {}`. -/
theorem th82 {R : TarskiSet.{u}} (hR : RELAT_1.isRelation R)
    (hmiss : XBOOLE_0.misses (RELAT_1.rng R) (RELAT_1.dom R)) :
    iter R XCMPLX_1.two = ∅ := by
  rw [two_eq_one_add_one, th69 R one_isNatural, th70 hR]
  apply TARSKI.th1; intro z; constructor
  · intro hz
    obtain ⟨a, b, rfl⟩ := RELAT_1.comp_isRelation R R z hz
    obtain ⟨c, hac, hcb⟩ := (RELAT_1.def8 R R a b).mp hz
    have hc : c ∈ RELAT_1.rng R ∩ RELAT_1.dom R :=
      (XBOOLE_0.def4 _ _ c).mpr ⟨(RELAT_1.rng_iff R c).mpr ⟨a, hac⟩, (RELAT_1.dom_iff R c).mpr ⟨b, hcb⟩⟩
    exact ((XBOOLE_0.empty_iff c).mp (hmiss ▸ hc)).elim
  · intro hz; exact ((XBOOLE_0.empty_iff z).mp hz).elim

/-- `FUNCT_7:83` — For `f : X → X`, `iter(f, n)` is a `Function of X, X`. -/
theorem th83 {X f n : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X X) (hn : ORDINAL1.isNatural n) :
    FUNCT_2.isFunctionOf (iter f n) X X := by
  by_cases hX0 : X = ∅
  · have hf0 : f = ∅ := hf.2.2 hX0
    rw [hf0, th80 hn, ← hf0]; exact hf
  · have hdom : RELAT_1.dom f = X := functionOf_dom_eq hf hX0
    have hrng : RELAT_1.rng f ⊆ RELAT_1.dom f := hdom.symm ▸ FUNCT_2.functionOf_rng_sub hf
    have ⟨hdn, hrn⟩ := th74 hf.1.1.1 hn hrng
    exact mk_isFunctionOf (iter_isFunction hf.1.1 hn) (hdn.trans hdom) (hdom ▸ hrn)

/-- `FUNCT_7:84` — For `f : X → X`, `iter(f, 0) = id X`. -/
theorem th84 {X f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X X) :
    iter f ∅ = RELAT_1.id X := by
  rw [th68]
  by_cases hX0 : X = ∅
  · have hf0 : f = ∅ := hf.2.2 hX0
    rw [hf0, hX0, RELAT_1.field, dom_empty_eq, rng_empty_eq]
    congr 1; exact TARSKI.th1 fun x => ⟨fun h => ((XBOOLE_0.def3 _ _ x).mp h).elim id id, fun h => (XBOOLE_0.def3 _ _ x).mpr (Or.inl h)⟩
  · have hdom : RELAT_1.dom f = X := functionOf_dom_eq hf hX0
    have hfield : RELAT_1.field f = X := by
      apply TARSKI.th1; intro x; rw [RELAT_1.field, XBOOLE_0.def3, hdom]
      exact ⟨fun h => h.elim id (FUNCT_2.functionOf_rng_sub hf x), Or.inl⟩
    rw [hfield]

/-- `FUNCT_7:85` — For `f : X → X`, `iter(iter(f, m), n) = iter(f, m * n)`. -/
theorem th85 {X f m n : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X X)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    iter (iter f m) n = iter f (m *ᶜ n) := by
  by_cases hX0 : X = ∅
  · have hf0 : f = ∅ := hf.2.2 hX0
    rw [hf0, th80 hm, th80 hn, th80 (NAT_1.mul_isNatural hm hn)]
  · exact th79 hf.1.1.1 hm hn (functionOf_dom_eq hf hX0 ▸ FUNCT_2.functionOf_rng_sub hf)

/-- `FUNCT_7:86` — For `f : PartFunc of X, X`, `iter(f, n)` is a `PartFunc of X, X`. -/
theorem th86 {X f n : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f X X) (hn : ORDINAL1.isNatural n) :
    PARTFUN1.isPartFunc (iter f n) X X := by
  have hfn := iter_isFunction hf.1 hn
  have hfield : RELAT_1.field f ⊆ X := fun x hx => by
    rcases (XBOOLE_0.def3 _ _ x).mp hx with h1 | h2
    · obtain ⟨y, hy⟩ := (RELAT_1.dom_iff f x).mp h1; exact (ZFMISC_1.th87.mp (hf.2 _ hy)).1
    · obtain ⟨y, hy⟩ := (RELAT_1.rng_iff f x).mp h2; exact (ZFMISC_1.th87.mp (hf.2 _ hy)).2
  have ⟨hdn, hrn⟩ := th72 hf.1.1 hn
  refine ⟨hfn, fun z hz => ?_⟩
  obtain ⟨a, b, rfl⟩ := hfn.1 z hz
  exact ZFMISC_1.th87.mpr ⟨hfield a (hdn a ((RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩)),
                           hfield b (hrn b ((RELAT_1.rng_iff _ b).mpr ⟨a, hz⟩))⟩

/-- `FUNCT_7:87` — `n ≠ 0 → a ∈ X → f = X --> a → iter(f, n) = f`. -/
theorem th87 {X a f n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅)
    (ha : a ∈ X) (hf : f = FUNCOP_1.mapsTo X a) : iter f n = f := by
  rw [hf]
  have hmf := FUNCOP_1.mapsTo_isFunction X a
  have hdom : RELAT_1.dom (FUNCOP_1.mapsTo X a) = X := (FUNCOP_1.th13 X a).1
  have hstep : RELAT_1.comp (FUNCOP_1.mapsTo X a) (FUNCOP_1.mapsTo X a) = FUNCOP_1.mapsTo X a := by
    refine FUNCT_1.th2 (FUNCT_1.comp_isFunction hmf hmf) hmf ?_ fun x hx => ?_
    · apply TARSKI.th1; intro x
      rw [comp_dom_iff hmf hmf, hdom]
      exact ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, by rw [FUNCOP_1.th7 hx]; exact ha⟩⟩
    · have hxX : x ∈ X := hdom ▸ ((comp_dom_iff hmf hmf).mp hx).1
      rw [comp_apply_eq hmf hmf hx, FUNCOP_1.th7 hxX, FUNCOP_1.th7 ha]
  have hall : ∀ k, ORDINAL1.isNatural k → k ≠ ∅ → iter (FUNCOP_1.mapsTo X a) k = FUNCOP_1.mapsTo X a := by
    refine NAT_1.sch_NatInd (fun k => k ≠ ∅ → iter (FUNCOP_1.mapsTo X a) k = FUNCOP_1.mapsTo X a)
      (fun h => (h rfl).elim) fun k hk ih _ => ?_
    by_cases hk0 : k = ∅
    · rw [hk0, zero_add_r one_isReal, th70 hmf.1]
    · rw [th69 _ hk, ih hk0, hstep]
  exact hall n hn hn0

/-- `FUNCT_7:88` — `iter(f, n) = compose(n |-> f, field f)`. -/
theorem th88 {f n : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hn : ORDINAL1.isNatural n) :
    iter f n = compose (FINSEQ_2.constSeq n f) (RELAT_1.field f) := by
  refine NAT_1.sch_NatInd (fun k => iter f k = compose (FINSEQ_2.constSeq k f) (RELAT_1.field f)) ?_ ?_ n hn
  · rw [th68, FINSEQ_2.th58, th39]
  · intro k hk ih
    have hsplit : FINSEQ_2.constSeq (k +ᶜ FUNCT_3.one) f =
        FINSEQ_1.concat (FINSEQ_2.constSeq k f) (FINSEQ_1.singletonSeq f) := FINSEQ_2.th60 hk f
    rw [th69 f hk, ih, hsplit,
        th41 (FINSEQ_2.constSeq_isFinSequence hk f) (constSeq_isFunctionYielding hk hf) hf]

/-! ## Further update lemmas and `Swap(F, x, y)` (`Def12`, `Reg15`, `Th89`–`Th117`, `Sch6`) -/

/-- `FUNCT_7:89` — `g ⊆ f → x ∉ dom g → g ⊆ f +* (x, y)`. -/
theorem th89 {f g x y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hgf : g ⊆ f) (hxnot : x ∉ RELAT_1.dom g) : g ⊆ update f x y := by
  intro z hz
  obtain ⟨a, b, rfl⟩ := hg.1 z hz
  have hag : a ∈ RELAT_1.dom g := (RELAT_1.dom_iff g a).mpr ⟨b, hz⟩
  have hne : x ≠ a := fun h => hxnot (h ▸ hag)
  have haf : a ∈ RELAT_1.dom f := (RELAT_1.dom_iff f a).mpr ⟨b, hgf _ hz⟩
  have hb : b = FUNCT_1.apply f a := ((FUNCT_1.th1 hf.2).mp (hgf _ hz)).2
  exact (FUNCT_1.th1 (update_isFunction hf).2).mpr ⟨th30 hf ▸ haf, hb.trans (th32 hf hne).symm⟩

/-- `FUNCT_7:90` — `f | A = g | A → f, g equal_outside A → f = g`. -/
theorem th90 {f g A : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (h1 : RELAT_1.restrict f A = RELAT_1.restrict g A) (h2 : equalOutside f g A) : f = g := by
  have hdomA : RELAT_1.dom f ∩ A = RELAT_1.dom g ∩ A := by
    have hd := congrArg RELAT_1.dom h1
    rwa [RELAT_1.th61 (R := f) (X := A), RELAT_1.th61 (R := g) (X := A)] at hd
  have hdomOut : RELAT_1.dom f \ A = RELAT_1.dom g \ A := th28 h2
  have hdom : RELAT_1.dom f = RELAT_1.dom g := by
    apply TARSKI.th1; intro x
    by_cases hxA : x ∈ A
    · constructor
      · intro hxf; exact ((XBOOLE_0.def4 _ _ x).mp (hdomA ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxf, hxA⟩)).1
      · intro hxg; exact ((XBOOLE_0.def4 _ _ x).mp (hdomA.symm ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxg, hxA⟩)).1
    · constructor
      · intro hxf; exact ((XBOOLE_0.def5 _ _ x).mp (hdomOut ▸ (XBOOLE_0.def5 _ _ x).mpr ⟨hxf, hxA⟩)).1
      · intro hxg; exact ((XBOOLE_0.def5 _ _ x).mp (hdomOut.symm ▸ (XBOOLE_0.def5 _ _ x).mpr ⟨hxg, hxA⟩)).1
  refine FUNCT_1.th2 hf hg hdom fun x hx => ?_
  by_cases hxA : x ∈ A
  · rw [← FUNCT_1.th49 hf.2 hxA, h1, FUNCT_1.th49 hg.2 hxA]
  · have hxd1 : x ∈ RELAT_1.dom f \ A := (XBOOLE_0.def5 _ _ x).mpr ⟨hx, hxA⟩
    have hxd2 : x ∈ RELAT_1.dom g \ A := hdomOut ▸ hxd1
    rw [← FUNCT_1.th49 hf.2 hxd1, h2, FUNCT_1.th49 hg.2 hxd2]

/-- `FUNCT_7:91` — `a ∈ A → f, f +* (a, b) equal_outside A`. -/
theorem th91 {f a b A : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (ha : a ∈ A) :
    equalOutside f (update f a b) A := by
  unfold update; by_cases hdom : a ∈ RELAT_1.dom f
  · rw [ite_eq_left hdom]; exact th29 hf (dotArrow_isFunction a b) (fun x hx => (TARSKI.def1 a x).mp (dotArrow_dom a b ▸ hx) ▸ ha)
  · rw [ite_eq_right hdom]; exact th25 f A

/-- `FUNCT_7:92` (`Th92`) — `a ∈ A ∨ (f +* (a, b)) | A = f | A`. -/
theorem th92 {f a b A : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    a ∈ A ∨ RELAT_1.restrict (update f a b) A = RELAT_1.restrict f A := by
  by_cases ha : a ∈ A
  · exact Or.inl ha
  · right
    have huf := update_isFunction (i := a) (x := b) hf
    refine FUNCT_1.th2 ((FUNCT_1.restrict_isFunction huf (X := A))) ((FUNCT_1.restrict_isFunction hf (X := A))) ?_ fun x hx => ?_
    · rw [RELAT_1.th61 (R := update f a b) (X := A), RELAT_1.th61 (R := f) (X := A), th30 hf]
    · have hxA : x ∈ A := ((XBOOLE_0.def4 _ _ x).mp (RELAT_1.th61 (R := update f a b) (X := A) ▸ hx)).2
      have hne : a ≠ x := fun h => ha (h ▸ hxA)
      rw [FUNCT_1.th49 huf.2 hxA, FUNCT_1.th49 hf.2 hxA, th32 hf hne]

/-- `FUNCT_7:93` — `f | A = g | A → (f +* (a, b)) | A = (g +* (a, b)) | A`. -/
theorem th93 {f g a b A : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hfg : RELAT_1.restrict f A = RELAT_1.restrict g A) :
    RELAT_1.restrict (update f a b) A = RELAT_1.restrict (update g a b) A := by
  have huf := update_isFunction (i := a) (x := b) hf
  have hug := update_isFunction (i := a) (x := b) hg
  have hdomA : RELAT_1.dom f ∩ A = RELAT_1.dom g ∩ A := by
    have hd := congrArg RELAT_1.dom hfg
    rwa [RELAT_1.th61 (R := f) (X := A), RELAT_1.th61 (R := g) (X := A)] at hd
  refine FUNCT_1.th2 ((FUNCT_1.restrict_isFunction huf (X := A))) ((FUNCT_1.restrict_isFunction hug (X := A))) ?_ fun x hx => ?_
  · rw [RELAT_1.th61 (R := update f a b) (X := A), RELAT_1.th61 (R := update g a b) (X := A), th30 hf, th30 hg, hdomA]
  · have ⟨hx_uf, hxA⟩ := (XBOOLE_0.def4 _ _ x).mp (RELAT_1.th61 (R := update f a b) (X := A) ▸ hx)
    have hxf : x ∈ RELAT_1.dom f := th30 hf ▸ hx_uf
    have hxg : x ∈ RELAT_1.dom g := ((XBOOLE_0.def4 _ _ x).mp (hdomA ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxf, hxA⟩)).1
    rw [FUNCT_1.th49 huf.2 hxA, FUNCT_1.th49 hug.2 hxA]
    by_cases hxa : x = a
    · rw [hxa, th31 hf (hxa ▸ hxf), th31 hg (hxa ▸ hxg)]
    · rw [th32 hf (fun h => hxa h.symm), th32 hg (fun h => hxa h.symm),
          ← FUNCT_1.th49 hf.2 hxA, hfg, FUNCT_1.th49 hg.2 hxA]

/-- `FUNCT_7:94` (`Th94`) — `(f +* (a .--> b)).a = b`. -/
theorem th94 {f a b : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    FUNCT_1.apply (FUNCT_4.override f (FUNCOP_1.dotArrow a b)) a = b := by
  have had : a ∈ RELAT_1.dom (FUNCOP_1.dotArrow a b) := by rw [dotArrow_dom]; exact (TARSKI.def1 a a).mpr rfl
  rw [override_apply_mem hf (dotArrow_isFunction a b) had, dotArrow_apply]

/-- `FUNCT_7:95` — `<*a*> +* (1, b) = <*b*>`. -/
theorem th95 (a b : TarskiSet.{u}) :
    update (FINSEQ_1.singletonSeq a) FUNCT_3.one b = FINSEQ_1.singletonSeq b := by
  have hsa := FINSEQ_1.singletonSeq_isFinSequence a
  have hsb := FINSEQ_1.singletonSeq_isFinSequence b
  have hu := update_isFinSequence (i := FUNCT_3.one) (x := b) hsa
  have h1a : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq a) :=
    one_mem_dom_singleton a
  refine FUNCT_1.th2 hu.1 hsb.1 (by rw [th30 hsa.1, dom_eq_seg hsa, dom_eq_seg hsb, singleton_len, singleton_len]) fun k hk => ?_
  have ⟨hkN, h1k, hkle⟩ := (mem_dom_iff hsa).mp (th30 hsa.1 ▸ hk)
  rw [singleton_len] at hkle
  have hk1 : k = FUNCT_3.one := le_antisymm_r (nat_isReal hkN) one_isReal hkle h1k
  rw [hk1, th31 hsa.1 h1a, singleton_apply]

/-- `FUNCT_7:96` — `x ∈ dom f → f +* (x .--> f.x) = f`. -/
theorem th96 {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hx : x ∈ RELAT_1.dom f) :
    FUNCT_4.override f (FUNCOP_1.dotArrow x (FUNCT_1.apply f x)) = f := by
  have h := th35 (i := x) hf
  unfold update at h; rwa [ite_eq_left hx] at h

/-- `FUNCT_7:97` (`Th97`) — `len (w +* (i, r)) = len w`. -/
theorem th97 {w r i : TarskiSet.{u}} (hw : FINSEQ_1.isFinSequence w) :
    FINSEQ_1.len (update w i r) = FINSEQ_1.len w :=
  FINSEQ_1.len_eq_of_dom (update_isFinSequence hw) (FINSEQ_1.len_isNatural hw)
    ((th30 hw.1).trans (dom_eq_seg hw))

/-- `FUNCT_7:98` — `i ∈ dom w → w +* (i, r) = (w | (i -' 1)) ^ <*r*> ^ (w /^ i)`. -/
theorem th98 {D w r i : TarskiSet.{u}} (_hD : D ≠ ∅) (hw : FINSEQ_1.isFinSequenceOf D w)
    (_hr : r ∈ D) (hiN : ORDINAL1.isNatural i) (hi : i ∈ RELAT_1.dom w) :
    update w i r =
      FINSEQ_1.concat (FINSEQ_1.concat (FINSEQ_1.cut w (i -' FUNCT_3.one)) (FINSEQ_1.singletonSeq r)) (RFINSEQ.drop w i) := by
  have ⟨_, h1i, hilw⟩ := (mem_dom_iff hw.1).mp hi
  obtain ⟨k, hkN, hk_eq⟩ := NAT_1.th10 one_isNatural hiN h1i
  have hi_eq : i = k +ᶜ FUNCT_3.one := hk_eq.trans (add_comm_r one_isReal (nat_isReal hkN))
  have hsub : i -' FUNCT_3.one = k := by
    rw [XREAL_1.th233 (nat_isReal hiN) one_isReal h1i, hi_eq, add_sub_c (nat_isReal hkN) one_isReal]
  have hcut := FINSEQ_1.cut_isFinSequence hw.1 hkN
  have hdrop := RFINSEQ.drop_isFinSequence w i
  have hcut_len : FINSEQ_1.len (FINSEQ_1.cut w k) = k :=
    FINSEQ_1.th59 hw.1 hkN (le_trans_r (nat_isReal hkN) (nat_isReal hiN) (nat_isReal (FINSEQ_1.len_isNatural hw.1)) (hi_eq ▸ NAT_1.th11 hkN one_isNatural) hilw)
  have hdrop_len : FINSEQ_1.len (RFINSEQ.drop w i) = FINSEQ_1.len w -ᶜ i :=
    drop_len hw.1 hiN hilw
  have hcr := FINSEQ_1.concat_isFinSequence hcut (FINSEQ_1.singletonSeq_isFinSequence r)
  have hrhs := FINSEQ_1.concat_isFinSequence hcr hdrop
  have hrhs_len : FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.concat (FINSEQ_1.cut w k) (FINSEQ_1.singletonSeq r)) (RFINSEQ.drop w i)) = FINSEQ_1.len w := by
    rw [FINSEQ_1.th22 hcr hdrop, FINSEQ_1.th22 hcut (FINSEQ_1.singletonSeq_isFinSequence r),
        hcut_len, singleton_len, hdrop_len, ← hi_eq, add_comm_r (nat_isReal hiN) (XREAL_0.sub_isReal (nat_isReal (FINSEQ_1.len_isNatural hw.1)) (nat_isReal hiN)),
        (XCMPLX_1.th27 (rc (nat_isReal (FINSEQ_1.len_isNatural hw.1))) (rc (nat_isReal hiN))).symm]
  rw [hsub]
  refine FUNCT_1.th2 (update_isFunction hw.1.1) hrhs.1
    (by rw [th30 hw.1.1, dom_eq_seg hw.1, dom_eq_seg hrhs, hrhs_len]) fun m hm => ?_
  have hmw : m ∈ RELAT_1.dom w := th30 hw.1.1 ▸ hm
  have ⟨hmN, h1m, hmlw⟩ := (mem_dom_iff hw.1).mp hmw
  have hcr_len : FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.cut w k) (FINSEQ_1.singletonSeq r)) = i := by
    rw [FINSEQ_1.th22 hcut (FINSEQ_1.singletonSeq_isFinSequence r), hcut_len, singleton_len, hi_eq]
  by_cases hmk : m ≤ᵉ k
  · have hne : i ≠ m := fun h => by
      have hlt := XREAL_1.th29 one_isReal (nat_isReal hkN) zero_lt_one
      rw [← hi_eq, h] at hlt
      exact hlt.2 (le_antisymm_r (nat_isReal hkN) (nat_isReal hmN) hlt.1 hmk)
    have hm_cut : m ∈ RELAT_1.dom (FINSEQ_1.cut w k) := (mem_dom_iff hcut).mpr ⟨hmN, h1m, hcut_len.symm ▸ hmk⟩
    have hm_cr : m ∈ RELAT_1.dom (FINSEQ_1.concat (FINSEQ_1.cut w k) (FINSEQ_1.singletonSeq r)) :=
      FINSEQ_1.th26 hcut (FINSEQ_1.singletonSeq_isFinSequence r) m hm_cut
    have hm_seg : m ∈ FINSEQ_1.Seg k := (FINSEQ_1.def1 k m).mpr ⟨(ORDINAL1.def12 m).mp hmN, h1m, hmk⟩
    rw [th32 hw.1.1 hne, (FINSEQ_1.def7 hcr hdrop).2.1 m hm_cr,
        (FINSEQ_1.def7 hcut (FINSEQ_1.singletonSeq_isFinSequence r)).2.1 m hm_cut]
    unfold FINSEQ_1.cut; rw [FUNCT_1.th49 hw.1.1.2 hm_seg]
  · by_cases hmi : m = i
    · have h1r : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq r) :=
        one_mem_dom_singleton r
      have hi_cr : i ∈ RELAT_1.dom (FINSEQ_1.concat (FINSEQ_1.cut w k) (FINSEQ_1.singletonSeq r)) :=
        (mem_dom_iff hcr).mpr ⟨hiN, h1i, hcr_len.symm ▸ XXREAL_0.le_refl (re (nat_isReal hiN))⟩
      have hidx : k +ᶜ FUNCT_3.one = FINSEQ_1.len (FINSEQ_1.cut w k) +ᶜ FUNCT_3.one := by rw [hcut_len]
      rw [hmi, th31 hw.1.1 hi, (FINSEQ_1.def7 hcr hdrop).2.1 i hi_cr,
          hi_eq, hidx, (FINSEQ_1.def7 hcut (FINSEQ_1.singletonSeq_isFinSequence r)).2.2 FUNCT_3.one h1r, singleton_apply r]
    · have hi_le_m : i ≤ᵉ m := by
        rcases XXREAL_0.le_connected (re (nat_isReal hmN)) (re (nat_isReal hkN)) with h | h
        · exact (hmk h).elim
        · have hk_lt_m : k <ᵉ m := ⟨h, fun heq => hmk (by rw [heq]; exact XXREAL_0.le_refl (re (nat_isReal hmN)))⟩
          rw [hi_eq]; exact (nat_lt_iff_add_one_le hkN hmN).mp hk_lt_m
      obtain ⟨d, hdN, hd_eq⟩ := NAT_1.th10 hiN hmN hi_le_m
      have hd_ne0 : d ≠ ∅ := fun h0 => hmi (by rw [hd_eq, h0, add_zero_r (nat_isReal hiN)])
      have h1d := nat_ge_one_of_ne_zero hdN hd_ne0
      have hd_le : d ≤ᵉ FINSEQ_1.len w -ᶜ i := by
        have h := (XREAL_1.th9 (nat_isReal hmN) (nat_isReal (FINSEQ_1.len_isNatural hw.1)) (nat_isReal hiN)).mp hmlw
        rwa [hd_eq, add_sub_left_c (nat_isReal hiN) (nat_isReal hdN)] at h
      have hd_drop : d ∈ RELAT_1.dom (RFINSEQ.drop w i) := (mem_dom_iff hdrop).mpr ⟨hdN, h1d, hdrop_len.symm ▸ hd_le⟩
      have hidx : i +ᶜ d = FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.cut w k) (FINSEQ_1.singletonSeq r)) +ᶜ d := by rw [hcr_len]
      rw [th32 hw.1.1 (fun h => hmi h.symm), hd_eq, hidx,
          (FINSEQ_1.def7 hcr hdrop).2.2 d hd_drop,
          drop_apply hw.1 hiN hilw hd_drop,
          add_comm_r (nat_isReal hdN) (nat_isReal hiN), hcr_len]

/-- `FUNCT_7:def 12` — `Swap(F, x, y)`: swap the values of `F` at `x` and `y`. -/
noncomputable def Swap (F x y : TarskiSet.{u}) : TarskiSet.{u} :=
  if x ∈ RELAT_1.dom F ∧ y ∈ RELAT_1.dom F then
    update (update F x (FUNCT_1.apply F y)) y (FUNCT_1.apply F x)
  else F

/-- Registration 15 (`FUNCT_7` L3239): `Swap(F, x, y)` is a function when `F` is. -/
theorem swap_isFunction {F x y : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) :
    FUNCT_1.isFunction (Swap F x y) := by
  unfold Swap; by_cases h : x ∈ RELAT_1.dom F ∧ y ∈ RELAT_1.dom F
  · rw [ite_eq_left h]; exact update_isFunction (update_isFunction hF)
  · rw [ite_eq_right h]; exact hF

/-- `FUNCT_7:99` (`Th99`) — `dom Swap(F, x, y) = dom F`. -/
theorem th99 {F x y : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) :
    RELAT_1.dom (Swap F x y) = RELAT_1.dom F := by
  unfold Swap; by_cases h : x ∈ RELAT_1.dom F ∧ y ∈ RELAT_1.dom F
  · rw [ite_eq_left h, th30 (update_isFunction hF), th30 hF]
  · rw [ite_eq_right h]

/-- `FUNCT_7:100` (`Th100`) — `rng (F +* (x, y)) ⊆ rng F ∪ {y}`. -/
theorem th100 {F x y : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) :
    RELAT_1.rng (update F x y) ⊆ RELAT_1.rng F ∪ TARSKI.singleton y := fun z hz => by
  obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 (update_isFunction hF).2).mp hz
  have hkF : k ∈ RELAT_1.dom F := th30 hF ▸ hk
  rw [XBOOLE_0.def3, TARSKI.def1]
  by_cases hkx : k = x
  · right; rw [hkx, th31 hF (hkx ▸ hkF)]
  · left; rw [th32 hF (fun h => hkx h.symm)]; exact (FUNCT_1.def3 hF.2).mpr ⟨k, hkF, rfl⟩

/-- `FUNCT_7:101` (`Th101`) — `rng F ⊆ rng (F +* (x, y)) ∪ {F.x}`. -/
theorem th101 {F x y : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) :
    RELAT_1.rng F ⊆ RELAT_1.rng (update F x y) ∪ TARSKI.singleton (FUNCT_1.apply F x) := fun z hz => by
  obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hF.2).mp hz
  rw [XBOOLE_0.def3, TARSKI.def1]
  by_cases hkx : k = x
  · right; rw [hkx]
  · left
    exact (FUNCT_1.def3 (update_isFunction hF).2).mpr ⟨k, (th30 hF).symm ▸ hk, (th32 hF (fun h => hkx h.symm)).symm⟩

/-- `FUNCT_7:102` (`Th102`) — `x ∈ dom F → y ∈ rng (F +* (x, y))`. -/
theorem th102 {F x y : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) (hx : x ∈ RELAT_1.dom F) :
    y ∈ RELAT_1.rng (update F x y) :=
  (FUNCT_1.def3 (update_isFunction hF).2).mpr ⟨x, (th30 hF).symm ▸ hx, (th31 hF hx).symm⟩

/-- `FUNCT_7:103` — `rng Swap(F, x, y) = rng F`. -/
theorem th103 {F x y : TarskiSet.{u}} (hF : FUNCT_1.isFunction F) :
    RELAT_1.rng (Swap F x y) = RELAT_1.rng F := by
  unfold Swap; by_cases hxy : x ∈ RELAT_1.dom F ∧ y ∈ RELAT_1.dom F
  · rw [ite_eq_left hxy]
    obtain ⟨hx, hy⟩ := hxy
    have hu1 := update_isFunction (i := x) (x := FUNCT_1.apply F y) hF
    have hu2 := update_isFunction (i := y) (x := FUNCT_1.apply F x) hu1
    apply TARSKI.th1; intro z; constructor
    · intro hz
      obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hu2.2).mp hz
      have hkF : k ∈ RELAT_1.dom F := by rwa [th30 hu1, th30 hF] at hk
      by_cases hky : k = y
      · rw [hky, th31 hu1 (by rw [th30 hF]; exact hy)]; exact (FUNCT_1.def3 hF.2).mpr ⟨x, hx, rfl⟩
      · rw [th32 hu1 (fun h => hky h.symm)]
        by_cases hkx : k = x
        · rw [hkx, th31 hF hx]; exact (FUNCT_1.def3 hF.2).mpr ⟨y, hy, rfl⟩
        · rw [th32 hF (fun h => hkx h.symm)]; exact (FUNCT_1.def3 hF.2).mpr ⟨k, hkF, rfl⟩
    · intro hz
      obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hF.2).mp hz
      by_cases hkx : k = x
      · rw [hkx]; exact th102 hu1 ((th30 hF).symm ▸ hy)
      · by_cases hky : k = y
        · rw [hky]
          refine (FUNCT_1.def3 hu2.2).mpr ⟨x, by rw [th30 hu1, th30 hF]; exact hx, ?_⟩
          by_cases hxy_eq : x = y
          · subst hxy_eq; rw [th31 (update_isFunction hF) ((th30 hF).symm ▸ hy)]
          · rw [th32 hu1 (fun h => hxy_eq h.symm), th31 hF hx]
        · refine (FUNCT_1.def3 hu2.2).mpr ⟨k, by rw [th30 hu1, th30 hF]; exact hk, ?_⟩
          rw [th32 hu1 (fun h => hky h.symm), th32 hF (fun h => hkx h.symm)]
  · rw [ite_eq_right hxy]

/-- `FUNCT_7:sch 6` (unlabeled duplicate of `CardMono9` at L3385). -/
theorem sch6 {A D : TarskiSet.{u}} {G : TarskiSet.{u} → TarskiSet.{u}}
    (hAD : A ⊆ D) (hinj : ∀ d1 d2, d1 ∈ D → d2 ∈ D → G d1 = G d2 → d1 = d2) :
    ∃ S, (∀ y, y ∈ S ↔ ∃ d, d ∈ A ∧ y = G d) ∧ TARSKI.are_equipotent A S :=
  sch4_CardMono9 hAD hinj

/-- `FUNCT_7:104` — `f, g equal_outside A → f +* h, g +* h equal_outside A`. -/
theorem th104 {f g h A : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h)
    (heq : equalOutside f g A) :
    equalOutside (FUNCT_4.override f h) (FUNCT_4.override g h) A := by
  have hfh := override_isFunction_f hf hh
  have hgh := override_isFunction_f hg hh
  have hd_fg : RELAT_1.dom f \ A = RELAT_1.dom g \ A := th28 heq
  have hd_eq : RELAT_1.dom (FUNCT_4.override f h) \ A = RELAT_1.dom (FUNCT_4.override g h) \ A := by
    rw [override_dom_f hf hh, override_dom_f hg hh]
    apply TARSKI.th1; intro x
    simp only [XBOOLE_0.def5, XBOOLE_0.def3]
    constructor
    · rintro ⟨hxf | hxh, hna⟩
      · exact ⟨Or.inl ((XBOOLE_0.def5 _ _ x).mp (hd_fg ▸ (XBOOLE_0.def5 _ _ x).mpr ⟨hxf, hna⟩)).1, hna⟩
      · exact ⟨Or.inr hxh, hna⟩
    · rintro ⟨hxg | hxh, hna⟩
      · exact ⟨Or.inl ((XBOOLE_0.def5 _ _ x).mp (hd_fg.symm ▸ (XBOOLE_0.def5 _ _ x).mpr ⟨hxg, hna⟩)).1, hna⟩
      · exact ⟨Or.inr hxh, hna⟩
  refine FUNCT_1.th2 ((FUNCT_1.restrict_isFunction hfh)) ((FUNCT_1.restrict_isFunction hgh)) ?_ fun x hx => ?_
  · rw [RELAT_1.th61 (R := FUNCT_4.override f h), RELAT_1.th61 (R := FUNCT_4.override g h)]
    apply TARSKI.th1; intro x
    rw [XBOOLE_0.def4, XBOOLE_0.def4, hd_eq]
    constructor
    · rintro ⟨_, h2⟩; exact ⟨((XBOOLE_0.def5 _ _ x).mp h2).1, h2⟩
    · rintro ⟨_, h2⟩; exact ⟨((XBOOLE_0.def5 _ _ x).mp (hd_eq.symm ▸ h2)).1, h2⟩
  · have hxd1 : x ∈ RELAT_1.dom (FUNCT_4.override f h) \ A :=
      ((XBOOLE_0.def4 _ _ x).mp (RELAT_1.th61 (R := FUNCT_4.override f h) ▸ hx)).2
    have hxd2 : x ∈ RELAT_1.dom (FUNCT_4.override g h) \ A := hd_eq ▸ hxd1
    rw [FUNCT_1.th49 hfh.2 hxd1, FUNCT_1.th49 hgh.2 hxd2]
    by_cases hxh : x ∈ RELAT_1.dom h
    · rw [override_apply_mem hf hh hxh, override_apply_mem hg hh hxh]
    · rw [override_apply_not_mem hf hh hxh, override_apply_not_mem hg hh hxh]
      have ⟨hxov, hna⟩ := (XBOOLE_0.def5 _ _ x).mp hxd1
      have hxf : x ∈ RELAT_1.dom f := ((XBOOLE_0.def3 _ _ x).mp (override_dom_f hf hh ▸ hxov)).resolve_right hxh
      have hxfA : x ∈ RELAT_1.dom f \ A := (XBOOLE_0.def5 _ _ x).mpr ⟨hxf, hna⟩
      have hxgA : x ∈ RELAT_1.dom g \ A := hd_fg ▸ hxfA
      rw [← FUNCT_1.th49 hf.2 hxfA, heq, FUNCT_1.th49 hg.2 hxgA]

/-- `FUNCT_7:105` — `f, g equal_outside A → h +* f, h +* g equal_outside A`. -/
theorem th105 {f g h A : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h)
    (heq : equalOutside f g A) :
    equalOutside (FUNCT_4.override h f) (FUNCT_4.override h g) A := by
  have hhf := override_isFunction_f hh hf
  have hhg := override_isFunction_f hh hg
  have hd_fg : RELAT_1.dom f \ A = RELAT_1.dom g \ A := th28 heq
  have hd_eq : RELAT_1.dom (FUNCT_4.override h f) \ A = RELAT_1.dom (FUNCT_4.override h g) \ A := by
    rw [override_dom_f hh hf, override_dom_f hh hg]
    apply TARSKI.th1; intro x
    simp only [XBOOLE_0.def5, XBOOLE_0.def3]
    constructor
    · rintro ⟨hxh | hxf, hna⟩
      · exact ⟨Or.inl hxh, hna⟩
      · exact ⟨Or.inr ((XBOOLE_0.def5 _ _ x).mp (hd_fg ▸ (XBOOLE_0.def5 _ _ x).mpr ⟨hxf, hna⟩)).1, hna⟩
    · rintro ⟨hxh | hxg, hna⟩
      · exact ⟨Or.inl hxh, hna⟩
      · exact ⟨Or.inr ((XBOOLE_0.def5 _ _ x).mp (hd_fg.symm ▸ (XBOOLE_0.def5 _ _ x).mpr ⟨hxg, hna⟩)).1, hna⟩
  refine FUNCT_1.th2 ((FUNCT_1.restrict_isFunction hhf)) ((FUNCT_1.restrict_isFunction hhg)) ?_ fun x hx => ?_
  · rw [RELAT_1.th61 (R := FUNCT_4.override h f), RELAT_1.th61 (R := FUNCT_4.override h g)]
    apply TARSKI.th1; intro x
    rw [XBOOLE_0.def4, XBOOLE_0.def4, hd_eq]
    constructor
    · rintro ⟨_, h2⟩; exact ⟨((XBOOLE_0.def5 _ _ x).mp h2).1, h2⟩
    · rintro ⟨_, h2⟩; exact ⟨((XBOOLE_0.def5 _ _ x).mp (hd_eq.symm ▸ h2)).1, h2⟩
  · have hxd1 : x ∈ RELAT_1.dom (FUNCT_4.override h f) \ A :=
      ((XBOOLE_0.def4 _ _ x).mp (RELAT_1.th61 (R := FUNCT_4.override h f) ▸ hx)).2
    have hxd2 : x ∈ RELAT_1.dom (FUNCT_4.override h g) \ A := hd_eq ▸ hxd1
    have hna : x ∉ A := ((XBOOLE_0.def5 _ _ x).mp hxd1).2
    rw [FUNCT_1.th49 hhf.2 hxd1, FUNCT_1.th49 hhg.2 hxd2]
    by_cases hxf : x ∈ RELAT_1.dom f
    · have hxfA : x ∈ RELAT_1.dom f \ A := (XBOOLE_0.def5 _ _ x).mpr ⟨hxf, hna⟩
      have hxgA : x ∈ RELAT_1.dom g \ A := hd_fg ▸ hxfA
      have hxg : x ∈ RELAT_1.dom g := ((XBOOLE_0.def5 _ _ x).mp hxgA).1
      rw [override_apply_mem hh hf hxf, override_apply_mem hh hg hxg, ← FUNCT_1.th49 hf.2 hxfA, heq, FUNCT_1.th49 hg.2 hxgA]
    · have hxnotg : x ∉ RELAT_1.dom g := fun hxg => hxf ((XBOOLE_0.def5 _ _ x).mp (hd_fg.symm ▸ (XBOOLE_0.def5 _ _ x).mpr ⟨hxg, hna⟩)).1
      rw [override_apply_not_mem hh hf hxf, override_apply_not_mem hh hg hxnotg]

/-- `FUNCT_7:106` — `f +* h = g +* h ↔ f, g equal_outside dom h`. -/
theorem th106 {f g h : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h) :
    FUNCT_4.override f h = FUNCT_4.override g h ↔ equalOutside f g (RELAT_1.dom h) := by
  constructor
  · intro heq
    have h1 := th29 hf hh (fun _ h => h)
    have h2 := th29 hg hh (fun _ h => h)
    rw [heq] at h1
    exact th27 h1 (th26 h2)
  · intro heq
    have hfh := override_isFunction_f hf hh
    have hgh := override_isFunction_f hg hh
    apply th90 hfh hgh _ (th104 hf hg hh heq)
    refine FUNCT_1.th2 (FUNCT_1.restrict_isFunction hfh (X := RELAT_1.dom h)) (FUNCT_1.restrict_isFunction hgh (X := RELAT_1.dom h)) ?_ fun x hx => ?_
    · rw [RELAT_1.th61 (R := FUNCT_4.override f h), RELAT_1.th61 (R := FUNCT_4.override g h),
          override_dom_f hf hh, override_dom_f hg hh]
      apply TARSKI.th1; intro x; simp only [XBOOLE_0.def4, XBOOLE_0.def3]; exact ⟨fun h => ⟨Or.inr h.2, h.2⟩, fun h => ⟨Or.inr h.2, h.2⟩⟩
    · have hxh : x ∈ RELAT_1.dom h := ((XBOOLE_0.def4 _ _ x).mp (RELAT_1.th61 (R := FUNCT_4.override f h) ▸ hx)).2
      rw [FUNCT_1.th49 hfh.2 hxh, FUNCT_1.th49 hgh.2 hxh, override_apply_mem hf hh hxh, override_apply_mem hg hh hxh]

/-- `FUNCT_7:107` (`Th107`) — `f.x = f.y → f.a = (f * ((id dom f) +* (x, y))).a`. -/
theorem th107 {x y a f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hxy : FUNCT_1.apply f x = FUNCT_1.apply f y) (hy : x ∈ RELAT_1.dom f → y ∈ RELAT_1.dom f) :
    FUNCT_1.apply f a = FUNCT_1.apply (RELAT_1.comp (update (RELAT_1.id (RELAT_1.dom f)) x y) f) a := by
  let u := update (RELAT_1.id (RELAT_1.dom f)) x y
  have hid := FUNCT_1.id_isFunction (RELAT_1.dom f)
  have hu := update_isFunction (i := x) (x := y) hid
  have hdom_u : RELAT_1.dom u = RELAT_1.dom f := (th30 hid).trans (dom_id_eq _)
  by_cases ha : a ∈ RELAT_1.dom f
  · have hau : a ∈ RELAT_1.dom u := hdom_u.symm ▸ ha
    have hua : FUNCT_1.apply u a ∈ RELAT_1.dom f := by
      by_cases hax : a = x
      · rw [hax, th31 hid ((dom_id_eq _).symm ▸ (hax ▸ ha))]; exact hy (hax ▸ ha)
      · rw [th32 hid (fun h => hax h.symm), FUNCT_1.th18 ha]; exact ha
    have ha_comp : a ∈ RELAT_1.dom (RELAT_1.comp u f) := (comp_dom_iff hu hf).mpr ⟨hau, hua⟩
    rw [comp_apply_eq hu hf ha_comp]
    by_cases hax : a = x
    · rw [hax, th31 hid ((dom_id_eq _).symm ▸ (hax ▸ ha)), hxy]
    · rw [th32 hid (fun h => hax h.symm), FUNCT_1.th18 ha]
  · have hnot_comp : a ∉ RELAT_1.dom (RELAT_1.comp u f) := fun h => ha (hdom_u ▸ ((comp_dom_iff hu hf).mp h).1)
    rw [FUNCT_1.apply_of_not_mem ha, FUNCT_1.apply_of_not_mem hnot_comp]

/-- `FUNCT_7:108` — `(x ∈ dom f → y ∈ dom f ∧ f.x = f.y) → f = f * ((id dom f) +* (x, y))`. -/
theorem th108 {x y f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (h : x ∈ RELAT_1.dom f → y ∈ RELAT_1.dom f ∧ FUNCT_1.apply f x = FUNCT_1.apply f y) :
    f = RELAT_1.comp (update (RELAT_1.id (RELAT_1.dom f)) x y) f := by
  let u := update (RELAT_1.id (RELAT_1.dom f)) x y
  have hid := FUNCT_1.id_isFunction (RELAT_1.dom f)
  have hu := update_isFunction (i := x) (x := y) hid
  have hdom_u : RELAT_1.dom u = RELAT_1.dom f := (th30 hid).trans (dom_id_eq _)
  refine FUNCT_1.th2 hf (FUNCT_1.comp_isFunction hu hf) ?_ fun a ha => ?_
  · apply TARSKI.th1; intro a
    rw [comp_dom_iff hu hf, hdom_u]
    constructor
    · intro haf; refine ⟨haf, ?_⟩
      by_cases hax : a = x
      · rw [hax, th31 hid ((dom_id_eq _).symm ▸ (hax ▸ haf))]; exact (h (hax ▸ haf)).1
      · rw [th32 hid (fun h => hax h.symm), FUNCT_1.th18 haf]; exact haf
    · exact fun ⟨h1, _⟩ => h1
  · have ha_comp : a ∈ RELAT_1.dom (RELAT_1.comp u f) := by
      refine (comp_dom_iff hu hf).mpr ⟨hdom_u.symm ▸ ha, ?_⟩
      by_cases hax : a = x
      · rw [hax, th31 hid ((dom_id_eq _).symm ▸ (hax ▸ ha))]; exact (h (hax ▸ ha)).1
      · rw [th32 hid (fun h => hax h.symm), FUNCT_1.th18 ha]; exact ha
    rw [comp_apply_eq hu hf ha_comp]
    by_cases hax : a = x
    · rw [hax, th31 hid ((dom_id_eq _).symm ▸ (hax ▸ ha)), (h (hax ▸ ha)).2]
    · rw [th32 hid (fun h => hax h.symm), FUNCT_1.th18 ha]

/-- `FUNCT_7:109` — `x ∈ dom f → f +* (x .--> f.x) = f` (duplicate of `Th96`). -/
theorem th109 {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hx : x ∈ RELAT_1.dom f) :
    FUNCT_4.override f (FUNCOP_1.dotArrow x (FUNCT_1.apply f x)) = f :=
  th96 hf hx

/-- `FUNCT_7:110` (`Th110`) — Swapping two values of a permutation gives a permutation. -/
theorem th110 {X p x y : TarskiSet.{u}} (hp : FUNCT_2.isPermutation p X)
    (hx : x ∈ X) (hy : y ∈ X) :
    FUNCT_2.isPermutation (update (update p x (FUNCT_1.apply p y)) y (FUNCT_1.apply p x)) X := by
  have hXne : X ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff x).mp (h0 ▸ hx)
  have hdom : RELAT_1.dom p = X := functionOf_dom_eq hp.1 hXne
  have hsw_eq : update (update p x (FUNCT_1.apply p y)) y (FUNCT_1.apply p x) = Swap p x y := by
    unfold Swap; rw [ite_eq_left ⟨hdom.symm ▸ hx, hdom.symm ▸ hy⟩]
  rw [hsw_eq]
  have hsw_fn := swap_isFunction (x := x) (y := y) hp.1.1.1
  have hsw_dom : RELAT_1.dom (Swap p x y) = X := (th99 hp.1.1.1).trans hdom
  have hsw_rng : RELAT_1.rng (Swap p x y) = X := (th103 hp.1.1.1).trans hp.2.2
  have hsw_11 : FUNCT_1.isOneToOne (Swap p x y) := by
    intro a b ha hb heq
    have haX : a ∈ X := hsw_dom ▸ ha
    have hbX : b ∈ X := hsw_dom ▸ hb
    have hval : ∀ z, z ∈ X → FUNCT_1.apply (Swap p x y) z =
        if z = y then FUNCT_1.apply p x else if z = x then FUNCT_1.apply p y else FUNCT_1.apply p z := fun z hz => by
      rw [← hsw_eq]
      have hu1 := update_isFunction (i := x) (x := FUNCT_1.apply p y) hp.1.1.1
      by_cases hzy : z = y
      · rw [ite_eq_left hzy, hzy, th31 hu1 (by rw [th30 hp.1.1.1, hdom]; exact hy)]
      · rw [ite_eq_right hzy, th32 hu1 (fun h => hzy h.symm)]
        by_cases hzx : z = x
        · rw [ite_eq_left hzx, hzx, th31 hp.1.1.1 (hdom.symm ▸ hx)]
        · rw [ite_eq_right hzx, th32 hp.1.1.1 (fun h => hzx h.symm)]
    rw [hval a haX, hval b hbX] at heq
    have hp11 := hp.2.1
    by_cases hay : a = y
    · rw [ite_eq_left hay] at heq
      by_cases hby : b = y
      · exact hay.trans hby.symm
      · rw [ite_eq_right hby] at heq
        by_cases hbx : b = x
        · rw [ite_eq_left hbx] at heq
          have := hp11 x y (hdom.symm ▸ hx) (hdom.symm ▸ hy) heq
          exact hay.trans (this.symm.trans hbx.symm)
        · rw [ite_eq_right hbx] at heq
          have := hp11 x b (hdom.symm ▸ hx) (hdom.symm ▸ hbX) heq
          exact (hbx this.symm).elim
    · rw [ite_eq_right hay] at heq
      by_cases hax : a = x
      · rw [ite_eq_left hax] at heq
        by_cases hby : b = y
        · rw [ite_eq_left hby] at heq
          have := hp11 y x (hdom.symm ▸ hy) (hdom.symm ▸ hx) heq
          exact hax.trans (this.symm.trans hby.symm)
        · rw [ite_eq_right hby] at heq
          by_cases hbx : b = x
          · exact hax.trans hbx.symm
          · rw [ite_eq_right hbx] at heq
            have := hp11 y b (hdom.symm ▸ hy) (hdom.symm ▸ hbX) heq
            exact (hby this.symm).elim
      · rw [ite_eq_right hax] at heq
        by_cases hby : b = y
        · rw [ite_eq_left hby] at heq
          have := hp11 a x (hdom.symm ▸ haX) (hdom.symm ▸ hx) heq
          exact (hax this).elim
        · rw [ite_eq_right hby] at heq
          by_cases hbx : b = x
          · rw [ite_eq_left hbx] at heq
            have := hp11 a y (hdom.symm ▸ haX) (hdom.symm ▸ hy) heq
            exact (hay this).elim
          · rw [ite_eq_right hbx] at heq
            exact hp11 a b (hdom.symm ▸ haX) (hdom.symm ▸ hbX) heq
  exact ⟨mk_isFunctionOf hsw_fn hsw_dom (hsw_rng ▸ fun _ h => h), hsw_11, hsw_rng⟩

/-- `FUNCT_7:111` — Swapping two entries of `f` equals `f * p` for a permutation `p` of `dom f`. -/
theorem th111 {f x y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hx : x ∈ RELAT_1.dom f) (hy : y ∈ RELAT_1.dom f) :
    ∃ p, FUNCT_2.isPermutation p (RELAT_1.dom f) ∧
      update (update f x (FUNCT_1.apply f y)) y (FUNCT_1.apply f x) = RELAT_1.comp p f := by
  let X := RELAT_1.dom f
  have hid_perm : FUNCT_2.isPermutation (RELAT_1.id X) X :=
    ⟨mk_isFunctionOf (FUNCT_1.id_isFunction X) (dom_id_eq X) (fun _ h => rng_id_eq X ▸ h),
     FUNCT_1.id_isOneToOne X, rng_id_eq _⟩
  let p := update (update (RELAT_1.id X) x (FUNCT_1.apply (RELAT_1.id X) y)) y (FUNCT_1.apply (RELAT_1.id X) x)
  have hp_perm : FUNCT_2.isPermutation p X := th110 hid_perm hx hy
  have hp_fn : FUNCT_1.isFunction p := hp_perm.1.1.1
  have hXne : X ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff x).mp (h0 ▸ hx)
  have hp_dom : RELAT_1.dom p = X := functionOf_dom_eq hp_perm.1 hXne
  have hu1 := update_isFunction (i := x) (x := FUNCT_1.apply f y) hf
  have hu2 := update_isFunction (i := y) (x := FUNCT_1.apply f x) hu1
  have hcomp := FUNCT_1.comp_isFunction hp_fn hf
  refine ⟨p, hp_perm, FUNCT_1.th2 hu2 hcomp ?_ fun k hk => ?_⟩
  · rw [th30 hu1, th30 hf]
    apply TARSKI.th1; intro k
    rw [comp_dom_iff hp_fn hf, hp_dom]
    exact ⟨fun h => ⟨h, FUNCT_2.functionOf_rng_sub hp_perm.1 _ ((FUNCT_1.def3 hp_fn.2).mpr ⟨k, hp_dom.symm ▸ h, rfl⟩)⟩, fun ⟨h, _⟩ => h⟩
  · have hkX : k ∈ X := by rwa [th30 hu1, th30 hf] at hk
    have hk_comp : k ∈ RELAT_1.dom (RELAT_1.comp p f) :=
      (comp_dom_iff hp_fn hf).mpr ⟨hp_dom.symm ▸ hkX, FUNCT_2.functionOf_rng_sub hp_perm.1 _ ((FUNCT_1.def3 hp_fn.2).mpr ⟨k, hp_dom.symm ▸ hkX, rfl⟩)⟩
    rw [comp_apply_eq hp_fn hf hk_comp]
    have hid := FUNCT_1.id_isFunction X
    have hidu1 := update_isFunction (i := x) (x := FUNCT_1.apply (RELAT_1.id X) y) hid
    by_cases hky : k = y
    · rw [hky, th31 hu1 ((th30 hf).symm ▸ hy), th31 hidu1 ((th30 hid).symm ▸ ((dom_id_eq _).symm ▸ hy)), FUNCT_1.th18 hx]
    · rw [th32 hu1 (fun h => hky h.symm), th32 hidu1 (fun h => hky h.symm)]
      by_cases hkx : k = x
      · rw [hkx, th31 hf hx, th31 hid ((dom_id_eq _).symm ▸ hx), FUNCT_1.th18 hy]
      · rw [th32 hf (fun h => hkx h.symm), th32 hid (fun h => hkx h.symm), FUNCT_1.th18 hkX]

/-- `FUNCT_7:112` — `d ∈ dom f → dom f = dom (f +* (d .--> r))`. -/
theorem th112 {f d r : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hd : d ∈ RELAT_1.dom f) :
    RELAT_1.dom f = RELAT_1.dom (FUNCT_4.override f (FUNCOP_1.dotArrow d r)) := by
  have h := (th30 (d := r) (i := d) hf).symm
  unfold update at h; rwa [ite_eq_left hd] at h

/-- `FUNCT_7:113` — Swapping two positions of a `FinSequence of INT` preserves values and fiberwise equipotence. -/
theorem th113 {f g m n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf NUMBERS.INT f) (_hg : FINSEQ_1.isFinSequenceOf NUMBERS.INT g)
    (hmN : ORDINAL1.isNatural m) (hnN : ORDINAL1.isNatural n)
    (h1n : FUNCT_3.one ≤ᵉ n) (hnle : n ≤ᵉ FINSEQ_1.len f)
    (h1m : FUNCT_3.one ≤ᵉ m) (hmle : m ≤ᵉ FINSEQ_1.len f)
    (heq : g = update (update f m (PARTFUN1.apply_at f n)) n (PARTFUN1.apply_at f m)) :
    FUNCT_1.apply f m = FUNCT_1.apply g n ∧
    FUNCT_1.apply f n = FUNCT_1.apply g m ∧
    (∀ k, k ≠ m → k ≠ n → k ∈ RELAT_1.dom f → FUNCT_1.apply f k = FUNCT_1.apply g k) ∧
    CLASSES1.areFiberwiseEquipotent f g := by
  have hm : m ∈ RELAT_1.dom f := (mem_dom_iff hf.1).mpr ⟨hmN, h1m, hmle⟩
  have hn : n ∈ RELAT_1.dom f := (mem_dom_iff hf.1).mpr ⟨hnN, h1n, hnle⟩
  have hu1 := update_isFunction (i := m) (x := FUNCT_1.apply f n) hf.1.1
  unfold PARTFUN1.apply_at at heq
  rw [heq]
  refine ⟨(th31 hu1 ((th30 hf.1.1).symm ▸ hn)).symm, ?_, fun k hkm hkn _ => ?_, ?_⟩
  · by_cases hmn : m = n
    · subst hmn; rw [th31 (update_isFunction hf.1.1) ((th30 hf.1.1).symm ▸ hn)]
    · rw [th32 hu1 (fun h => hmn h.symm), th31 hf.1.1 hm]
  · rw [th32 hu1 (fun h => hkn h.symm), th32 hf.1.1 (fun h => hkm h.symm)]
  · obtain ⟨p, hp_perm, hp_eq⟩ := th111 hf.1.1 hm hn
    have hu2 := update_isFunction (i := n) (x := FUNCT_1.apply f m) hu1
    have hdom_eq : RELAT_1.dom f = RELAT_1.dom (update (update f m (FUNCT_1.apply f n)) n (FUNCT_1.apply f m)) := by
      rw [th30 hu1, th30 hf.1.1]
    have hfe := (CLASSES1.th80 hu2 hf.1.1 hdom_eq.symm).mpr ⟨p, hdom_eq ▸ hp_perm, hp_eq⟩
    exact fun y => (hfe y).symm

/-- `FUNCT_7:114` — `a ≠ b → a ≠ c → (f +* (a .--> A) +* (b .--> B) +* (c .--> C)).a = A`. -/
theorem th114 {f a A b B c C : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hab : a ≠ b) (hac : a ≠ c) :
    FUNCT_1.apply (FUNCT_4.override (FUNCT_4.override (FUNCT_4.override f (FUNCOP_1.dotArrow a A)) (FUNCOP_1.dotArrow b B)) (FUNCOP_1.dotArrow c C)) a = A := by
  have h1 := override_isFunction_f hf (dotArrow_isFunction a A)
  have h2 := override_isFunction_f h1 (dotArrow_isFunction b B)
  have hnotc : a ∉ RELAT_1.dom (FUNCOP_1.dotArrow c C) := by rw [dotArrow_dom, TARSKI.def1]; exact hac
  have hnotb : a ∉ RELAT_1.dom (FUNCOP_1.dotArrow b B) := by rw [dotArrow_dom, TARSKI.def1]; exact hab
  rw [override_apply_not_mem h2 (dotArrow_isFunction c C) hnotc,
      override_apply_not_mem h1 (dotArrow_isFunction b B) hnotb, th94 hf]

/-- `FUNCT_7:115` (`Th115`) — `b ∈ B → f : A → B → f +* (a, b) : A → B`. -/
theorem th115 {A B a b f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f A B) (hb : b ∈ B) :
    FUNCT_2.isFunctionOf (update f a b) A B := by
  have hBne : B ≠ ∅ := fun h0 => (XBOOLE_0.empty_iff b).mp (h0 ▸ hb)
  have hdom : RELAT_1.dom (update f a b) = A := (th30 hf.1.1).trans (functionOf_dom_eq hf hBne)
  have hrng : RELAT_1.rng (update f a b) ⊆ B := fun y hy => by
    rcases (XBOOLE_0.def3 _ _ y).mp (th100 hf.1.1 y hy) with h1 | h2
    · exact FUNCT_2.functionOf_rng_sub hf y h1
    · exact (TARSKI.def1 b y).mp h2 ▸ hb
  exact mk_isFunctionOf (update_isFunction hf.1.1) hdom hrng

/-- `FUNCT_7:116` (`Th116`) — `rng f ⊆ A → f +~ (x, y) = ((id A) +* (x, y)) * f`. -/
theorem th116 {f A x y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hrng : RELAT_1.rng f ⊆ A) :
    FUNCT_4.rangeUpdate f x y = RELAT_1.comp f (update (RELAT_1.id A) x y) := by
  have hid := FUNCT_1.id_isFunction A
  have hu := update_isFunction (i := x) (x := y) hid
  have hru := FUNCT_4.rangeUpdate_isFunction hf x y
  have hdom_u : RELAT_1.dom (update (RELAT_1.id A) x y) = A := (th30 hid).trans (dom_id_eq A)
  refine FUNCT_1.th2 hru (FUNCT_1.comp_isFunction hf hu) ?_ fun a ha => ?_
  · rw [FUNCT_4.th99 hf]
    apply TARSKI.th1; intro a
    rw [comp_dom_iff hf hu, hdom_u]
    exact ⟨fun haf => ⟨haf, hrng _ ((FUNCT_1.def3 hf.2).mpr ⟨a, haf, rfl⟩)⟩, fun ⟨h, _⟩ => h⟩
  · have haf : a ∈ RELAT_1.dom f := FUNCT_4.th99 hf ▸ ha
    have hfaA : FUNCT_1.apply f a ∈ A := hrng _ ((FUNCT_1.def3 hf.2).mpr ⟨a, haf, rfl⟩)
    have ha_comp : a ∈ RELAT_1.dom (RELAT_1.comp f (update (RELAT_1.id A) x y)) :=
      (comp_dom_iff hf hu).mpr ⟨haf, hdom_u.symm ▸ hfaA⟩
    rw [comp_apply_eq hf hu ha_comp]
    by_cases hfx : FUNCT_1.apply f a = x
    · rw [FUNCT_4.th106 hf haf hfx, hfx, th31 hid ((dom_id_eq A).symm ▸ (hfx ▸ hfaA))]
    · rw [FUNCT_4.th105 hf hfx, th32 hid (fun h => hfx h.symm), FUNCT_1.th18 hfaA]

/-- `FUNCT_7:117` — `(f +* g) +~ (x, y) = (f +~ (x, y)) +* (g +~ (x, y))`. -/
theorem th117 {f g x y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) :
    FUNCT_4.rangeUpdate (FUNCT_4.override f g) x y =
      FUNCT_4.override (FUNCT_4.rangeUpdate f x y) (FUNCT_4.rangeUpdate g x y) := by
  let A := RELAT_1.rng f ∪ RELAT_1.rng g
  have hfg := override_isFunction_f hf hg
  have hrf : RELAT_1.rng f ⊆ A := XBOOLE_1.th7 (X := RELAT_1.rng f) (Y := RELAT_1.rng g)
  have hrg : RELAT_1.rng g ⊆ A := fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx)
  have hrfg : RELAT_1.rng (FUNCT_4.override f g) ⊆ A := FUNCT_4.th17 hf hg
  rw [th116 hfg hrfg, th116 hf hrf, th116 hg hrg]
  exact th9 (update_isFunction (FUNCT_1.id_isFunction A)) hf hg
    (by rw [th30 (FUNCT_1.id_isFunction A), dom_id_eq _]; exact hrg)

/-! ## `followed_by`, `equal_outside`, and `Shift` (`Def13`–`Def14`, `Th118`–`Th139`) -/

/-- `FUNCT_7:def 13` — `a followed_by b = (NAT --> b) +* (0, a)`. -/
noncomputable def followedBy (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  update (FUNCOP_1.mapsTo NUMBERS.NAT b) ∅ a

/-- Registration 16 (`FUNCT_7` L4062): `a followed_by b` is a function. -/
theorem followedBy_isFunction (a b : TarskiSet.{u}) : FUNCT_1.isFunction (followedBy a b) :=
  update_isFunction (FUNCOP_1.mapsTo_isFunction NUMBERS.NAT b)

/-- `FUNCT_7:118` (`Th118`) — `dom (a followed_by b) = NAT`. -/
theorem th118 (a b : TarskiSet.{u}) : RELAT_1.dom (followedBy a b) = NUMBERS.NAT :=
  (th30 (FUNCOP_1.mapsTo_isFunction NUMBERS.NAT b)).trans (FUNCOP_1.th13 NUMBERS.NAT b).1

/-- Redefinition (`FUNCT_7` L4079): for `a, b ∈ X`, `a followed_by b` is a `sequence of X`. -/
theorem followedBy_isFunctionOf {X a b : TarskiSet.{u}} (ha : a ∈ X) (hb : b ∈ X) :
    FUNCT_2.isFunctionOf (followedBy a b) NUMBERS.NAT X := by
  have hm := FUNCOP_1.mapsTo_isFunction NUMBERS.NAT b
  have hmf : FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo NUMBERS.NAT b) NUMBERS.NAT X :=
    mk_isFunctionOf hm (FUNCOP_1.th13 NUMBERS.NAT b).1
      fun y hy => (TARSKI.def1 b y).mp ((FUNCOP_1.th13 NUMBERS.NAT b).2 y hy) ▸ hb
  exact th115 hmf ha

/-- `FUNCT_7:119` (`Th119`) — `(a followed_by b).0 = a`. -/
theorem th119 (a b : TarskiSet.{u}) : FUNCT_1.apply (followedBy a b) ∅ = a :=
  th31 (FUNCOP_1.mapsTo_isFunction NUMBERS.NAT b)
    ((FUNCOP_1.th13 NUMBERS.NAT b).1.symm ▸ NUMBERS.zero_mem_NAT)

/-- `FUNCT_7:120` (`Th120`) — `n > 0 → (a followed_by b).n = b`. -/
theorem th120 {n : TarskiSet.{u}} (a b : TarskiSet.{u}) (hn : ORDINAL1.isNatural n)
    (hgt : (∅ : TarskiSet.{u}) <ᵉ n) : FUNCT_1.apply (followedBy a b) n = b := by
  rw [followedBy, th32 (FUNCOP_1.mapsTo_isFunction NUMBERS.NAT b) hgt.2,
      FUNCOP_1.th7 ((ORDINAL1.def12 n).mp hn)]

/-- `FUNCT_7:def 14` — `(a, b) followed_by c = (NAT --> c) +* ((0, 1) --> (a, b))`. -/
noncomputable def followedBy2 (a b c : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_4.override (FUNCOP_1.mapsTo NUMBERS.NAT c) (FUNCT_4.pairMapsTo ∅ FUNCT_3.one a b)

/-- Registration 17 (`FUNCT_7` L4116): `(a, b) followed_by c` is a function. -/
theorem followedBy2_isFunction (a b c : TarskiSet.{u}) : FUNCT_1.isFunction (followedBy2 a b c) :=
  override_isFunction_f (FUNCOP_1.mapsTo_isFunction NUMBERS.NAT c) (FUNCT_4.pairMapsTo_isFunction ∅ FUNCT_3.one a b)

/-- `FUNCT_7:121` (`Th121`) — `dom ((a, b) followed_by c) = NAT`. -/
theorem th121 (a b c : TarskiSet.{u}) : RELAT_1.dom (followedBy2 a b c) = NUMBERS.NAT := by
  rw [followedBy2, override_dom_f (FUNCOP_1.mapsTo_isFunction NUMBERS.NAT c) (FUNCT_4.pairMapsTo_isFunction ∅ FUNCT_3.one a b),
      (FUNCOP_1.th13 NUMBERS.NAT c).1, (FUNCT_4.th62 ∅ FUNCT_3.one a b).1]
  apply TARSKI.th1; intro x; rw [XBOOLE_0.def3, TARSKI.def2]
  exact ⟨fun h => h.elim id (fun h2 => h2.elim (fun e => e ▸ NUMBERS.zero_mem_NAT) (fun e => e ▸ (ORDINAL1.def12 _).mp one_isNatural)), Or.inl⟩

/-- `FUNCT_7:122` (`Th122`) — `((a, b) followed_by c).0 = a`. -/
theorem th122 (a b c : TarskiSet.{u}) : FUNCT_1.apply (followedBy2 a b c) ∅ = a := by
  have h0 : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom (FUNCT_4.pairMapsTo ∅ FUNCT_3.one a b) := by
    rw [(FUNCT_4.th62 ∅ FUNCT_3.one a b).1]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  rw [followedBy2, override_apply_mem (FUNCOP_1.mapsTo_isFunction NUMBERS.NAT c) (FUNCT_4.pairMapsTo_isFunction ∅ FUNCT_3.one a b) h0,
      (FUNCT_4.th63 ∅ FUNCT_3.one a b).1 zero_lt_one.2]

/-- `FUNCT_7:123` (`Th123`) — `((a, b) followed_by c).1 = b`. -/
theorem th123 (a b c : TarskiSet.{u}) : FUNCT_1.apply (followedBy2 a b c) FUNCT_3.one = b := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (FUNCT_4.pairMapsTo ∅ FUNCT_3.one a b) := by
    rw [(FUNCT_4.th62 ∅ FUNCT_3.one a b).1]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  rw [followedBy2, override_apply_mem (FUNCOP_1.mapsTo_isFunction NUMBERS.NAT c) (FUNCT_4.pairMapsTo_isFunction ∅ FUNCT_3.one a b) h1,
      (FUNCT_4.th63 ∅ FUNCT_3.one a b).2]

/-- `FUNCT_7:124` (`Th124`) — `n > 1 → ((a, b) followed_by c).n = c`. -/
theorem th124 {n : TarskiSet.{u}} (a b c : TarskiSet.{u}) (hn : ORDINAL1.isNatural n)
    (hgt : FUNCT_3.one <ᵉ n) : FUNCT_1.apply (followedBy2 a b c) n = c := by
  have hnot : n ∉ RELAT_1.dom (FUNCT_4.pairMapsTo ∅ FUNCT_3.one a b) := by
    rw [(FUNCT_4.th62 ∅ FUNCT_3.one a b).1, TARSKI.def2]; rintro (rfl | rfl)
    · exact zero_lt_one.2 (le_antisymm_r zero_isReal one_isReal zero_lt_one.1 hgt.1)
    · exact hgt.2 rfl
  rw [followedBy2, override_apply_not_mem (FUNCOP_1.mapsTo_isFunction NUMBERS.NAT c) (FUNCT_4.pairMapsTo_isFunction ∅ FUNCT_3.one a b) hnot,
      FUNCOP_1.th7 ((ORDINAL1.def12 n).mp hn)]

/-- `FUNCT_7:125` (`Th125`) — `(a, b) followed_by c = (a followed_by c) +* (1, b)`. -/
theorem th125 (a b c : TarskiSet.{u}) :
    followedBy2 a b c = update (followedBy a c) FUNCT_3.one b := by
  have hf1 := followedBy2_isFunction a b c
  have hf2 := update_isFunction (i := FUNCT_3.one) (x := b) (followedBy_isFunction a c)
  refine FUNCT_1.th2 hf1 hf2 (by rw [th121, th30 (followedBy_isFunction a c), th118]) fun n hn => ?_
  have hnN : ORDINAL1.isNatural n := (ORDINAL1.def12 n).mpr (by rwa [th121] at hn)
  by_cases hn0 : n = ∅
  · rw [hn0, th122, th32 (followedBy_isFunction a c) (fun h => zero_lt_one.2 h.symm), th119]
  · by_cases hn1 : n = FUNCT_3.one
    · rw [hn1, th123, th31 (followedBy_isFunction a c) ((th118 a c).symm ▸ (ORDINAL1.def12 _).mp one_isNatural)]
    · have h1le := nat_ge_one_of_ne_zero hnN hn0
      have hgt1 : FUNCT_3.one <ᵉ n := ⟨h1le, fun h => hn1 h.symm⟩
      have hgt0 : (∅ : TarskiSet.{u}) <ᵉ n := ⟨NAT_1.th2 hnN, fun h => hn0 h.symm⟩
      rw [th124 a b c hnN hgt1, th32 (followedBy_isFunction a c) (fun h => hn1 h.symm), th120 a c hnN hgt0]

/-- Redefinition (`FUNCT_7` L4199): for `a, b, c ∈ X`, `(a, b) followed_by c` is a `sequence of X`. -/
theorem followedBy2_isFunctionOf {X a b c : TarskiSet.{u}} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) :
    FUNCT_2.isFunctionOf (followedBy2 a b c) NUMBERS.NAT X := by
  rw [th125]; exact th115 (followedBy_isFunctionOf ha hc) hb

/-- `FUNCT_7:126` (`Th126`) — `rng (a followed_by b) = {a, b}`. -/
theorem th126 (a b : TarskiSet.{u}) :
    RELAT_1.rng (followedBy a b) = TARSKI.upair a b := by
  have hf := followedBy_isFunction a b
  apply TARSKI.th1; intro y; rw [TARSKI.def2]; constructor
  · intro hy
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    have hnN : ORDINAL1.isNatural n := (ORDINAL1.def12 n).mpr (by rwa [th118] at hn)
    by_cases hn0 : n = ∅
    · left; rw [hn0, th119]
    · right; exact th120 a b hnN ⟨NAT_1.th2 hnN, fun h => hn0 h.symm⟩
  · rintro (hy | hy)
    · rw [hy]; exact (FUNCT_1.def3 hf.2).mpr ⟨∅, (th118 a b).symm ▸ NUMBERS.zero_mem_NAT, (th119 a b).symm⟩
    · rw [hy]; exact (FUNCT_1.def3 hf.2).mpr ⟨FUNCT_3.one, (th118 a b).symm ▸ (ORDINAL1.def12 _).mp one_isNatural, (th120 a b one_isNatural zero_lt_one).symm⟩

/-- `FUNCT_7:127` — `rng ((a, b) followed_by c) = {a, b, c}`. -/
theorem th127 (a b c : TarskiSet.{u}) :
    RELAT_1.rng (followedBy2 a b c) = ENUMSET1.enumset3 a b c := by
  have hf := followedBy2_isFunction a b c
  apply TARSKI.th1; intro y; rw [ENUMSET1.def1]; constructor
  · intro hy
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    have hnN : ORDINAL1.isNatural n := (ORDINAL1.def12 n).mpr (by rwa [th121] at hn)
    by_cases hn0 : n = ∅
    · left; rw [hn0, th122]
    · by_cases hn1 : n = FUNCT_3.one
      · right; left; rw [hn1, th123]
      · right; right; exact th124 a b c hnN ⟨nat_ge_one_of_ne_zero hnN hn0, fun h => hn1 h.symm⟩
  · rintro (hy | hy | hy)
    · rw [hy]; exact (FUNCT_1.def3 hf.2).mpr ⟨∅, (th121 a b c).symm ▸ NUMBERS.zero_mem_NAT, (th122 a b c).symm⟩
    · rw [hy]; exact (FUNCT_1.def3 hf.2).mpr ⟨FUNCT_3.one, (th121 a b c).symm ▸ (ORDINAL1.def12 _).mp one_isNatural, (th123 a b c).symm⟩
    · rw [hy]
      have h1lt2 : FUNCT_3.one <ᵉ XCMPLX_1.two :=
        two_eq_one_add_one.symm ▸ XREAL_1.th29 one_isReal one_isReal zero_lt_one
      exact (FUNCT_1.def3 hf.2).mpr ⟨XCMPLX_1.two, (th121 a b c).symm ▸ (ORDINAL1.def12 _).mp two_isNatural, (th124 a b c two_isNatural h1lt2).symm⟩

/-- Redefinition (`FUNCT_7` L4258): for `f : A → B` and `y ∈ B`, `f +* (x, y) : A → B`. -/
theorem update_isFunctionOf {A B f x y : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hy : y ∈ B) :
    FUNCT_2.isFunctionOf (update f x y) A B :=
  th115 hf hy

/-- `FUNCT_7:128` — For `A, B ≠ ∅`, `f : A → B`, `x ∈ A`, `(f +* (x, y)).x = y`. -/
theorem th128 {A B f x y : TarskiSet.{u}} (_hA : A ≠ ∅) (hB : B ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A B) (hx : x ∈ A) :
    FUNCT_1.apply (update f x y) x = y :=
  th31 hf.1.1 (functionOf_dom_eq hf hB ▸ hx)

/-- `FUNCT_7:129` — If `f, g : A → B` agree everywhere except possibly at `x`, and `f.x = g.x`, then `f = g`
    (Mizar statement: `(∀ y ∈ A, f.y ≠ g.y → y = x) → f.x = g.x → f = g`, wait: check L4297!). -/
theorem th129 {A B f g x : TarskiSet.{u}} (_hA : A ≠ ∅) (hB : B ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A B) (hg : FUNCT_2.isFunctionOf g A B)
    (hdiff : ∀ y, y ∈ A → FUNCT_1.apply f y ≠ FUNCT_1.apply g y → y = x)
    (heqx : FUNCT_1.apply f x = FUNCT_1.apply g x) : f = g := by
  have hdf : RELAT_1.dom f = A := functionOf_dom_eq hf hB
  have hdg : RELAT_1.dom g = A := functionOf_dom_eq hg hB
  refine FUNCT_1.th2 hf.1.1 hg.1.1 (hdf.trans hdg.symm) fun y hy => ?_
  by_cases hfg : FUNCT_1.apply f y = FUNCT_1.apply g y
  · exact hfg
  · rw [hdiff y (hdf ▸ hy) hfg]; exact heqx

/-- `FUNCT_7:130` (`Th130`) — For `A`-defined `g`, `f, f +* g equal_outside A`. -/
theorem th130 {f g A : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hA : RELAT_1.isXdefined g A) : equalOutside f (FUNCT_4.override f g) A :=
  th29 hf hg hA

/-- `FUNCT_7:131` — Any two `A`-defined functions are `equal_outside A`. -/
theorem th131 {f g A : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hfA : RELAT_1.isXdefined f A) (hgA : RELAT_1.isXdefined g A) : equalOutside f g A := by
  have h1 : RELAT_1.dom f \ A = ∅ :=
    TARSKI.th1 fun x => ⟨fun hx => let ⟨hxf, hna⟩ := (XBOOLE_0.def5 _ _ x).mp hx; (hna (hfA x hxf)).elim, fun hx => ((XBOOLE_0.empty_iff x).mp hx).elim⟩
  have h2 : RELAT_1.dom g \ A = ∅ :=
    TARSKI.th1 fun x => ⟨fun hx => let ⟨hxg, hna⟩ := (XBOOLE_0.def5 _ _ x).mp hx; (hna (hgA x hxg)).elim, fun hx => ((XBOOLE_0.empty_iff x).mp hx).elim⟩
  unfold equalOutside; rw [h1, h2]
  have hr1 : RELAT_1.restrict f ∅ = ∅ := rel_eq_empty_of_dom_empty ((FUNCT_1.restrict_isFunction hf (X := ∅))).1
    (by rw [RELAT_1.th61 (R := f) (X := ∅)]; exact TARSKI.th1 fun x => ⟨fun h => ((XBOOLE_0.def4 _ _ x).mp h).2, fun h => ((XBOOLE_0.empty_iff x).mp h).elim⟩)
  have hr2 : RELAT_1.restrict g ∅ = ∅ := rel_eq_empty_of_dom_empty ((FUNCT_1.restrict_isFunction hg (X := ∅))).1
    (by rw [RELAT_1.th61 (R := g) (X := ∅)]; exact TARSKI.th1 fun x => ⟨fun h => ((XBOOLE_0.def4 _ _ x).mp h).2, fun h => ((XBOOLE_0.empty_iff x).mp h).elim⟩)
  rw [hr1, hr2]

/-- `FUNCT_7:132` — For `A`-defined `f, g`, `h +* f, h +* g equal_outside A`. -/
theorem th132 {f g h A : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h)
    (hfA : RELAT_1.isXdefined f A) (hgA : RELAT_1.isXdefined g A) :
    equalOutside (FUNCT_4.override h f) (FUNCT_4.override h g) A :=
  th105 hf hg hh (th131 hf hg hfA hgA)

/-- `FUNCT_7:133` — For `NAT`-defined function `I`, `card Shift(I, m) = card I`. -/
theorem th133 {I m : TarskiSet.{u}} (hI : FUNCT_1.isFunction I)
    (hdom : RELAT_1.isXdefined I NUMBERS.NAT) (hm : ORDINAL1.isNatural m) :
    CARD_1.card (VALUED_1.Shift I m) = CARD_1.card I := by
  -- Bijection φ : I → Shift(I, m) sending [k, y] ↦ [k + m, y]
  have hS := VALUED_1.Shift_isFunction I m
  let G (z : TarskiSet.{u}) : TarskiSet.{u} := TARSKI.pair (XTUPLE_0.fst z +ᶜ m) (XTUPLE_0.snd z)
  obtain ⟨φ, hφ, hφdom, hφapp⟩ := FUNCT_1.sch_Lambda I G
  have h11 : FUNCT_1.isOneToOne φ := fun z1 z2 hz1 hz2 heq => by
    have h1 : z1 ∈ I := hφdom ▸ hz1
    have h2 : z2 ∈ I := hφdom ▸ hz2
    rw [hφapp z1 h1, hφapp z2 h2] at heq
    obtain ⟨k1, y1, rfl⟩ := hI.1 z1 h1
    obtain ⟨k2, y2, rfl⟩ := hI.1 z2 h2
    have ⟨ek, ey⟩ := XTUPLE_0.th1 heq
    simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at ek ey
    have hk1N : ORDINAL1.isNatural k1 := (ORDINAL1.def12 k1).mpr (hdom k1 ((RELAT_1.dom_iff I k1).mpr ⟨y1, h1⟩))
    have hk2N : ORDINAL1.isNatural k2 := (ORDINAL1.def12 k2).mpr (hdom k2 ((RELAT_1.dom_iff I k2).mpr ⟨y2, h2⟩))
    have hk12 : k1 = k2 := by
      have h := congrArg (fun w => w -ᶜ m) ek
      rwa [add_sub_c (nat_isReal hk1N) (nat_isReal hm), add_sub_c (nat_isReal hk2N) (nat_isReal hm)] at h
    rw [hk12, ey]
  have hrng : RELAT_1.rng φ = VALUED_1.Shift I m := by
    apply TARSKI.th1; intro w; constructor
    · intro hw
      obtain ⟨z, hz, rfl⟩ := (FUNCT_1.def3 hφ.2).mp hw
      have hzI : z ∈ I := hφdom ▸ hz
      obtain ⟨k, y, rfl⟩ := hI.1 z hzI
      have hkI : k ∈ RELAT_1.dom I := (RELAT_1.dom_iff I k).mpr ⟨y, hzI⟩
      have hkN : ORDINAL1.isNatural k := (ORDINAL1.def12 k).mpr (hdom k hkI)
      have hy : y = FUNCT_1.apply I k := ((FUNCT_1.th1 hI.2).mp hzI).2
      rw [hφapp _ hzI]
      show TARSKI.pair (XTUPLE_0.fst (TARSKI.pair k y) +ᶜ m) (XTUPLE_0.snd (TARSKI.pair k y)) ∈ VALUED_1.Shift I m
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      have hkm_dom : k +ᶜ m ∈ RELAT_1.dom (VALUED_1.Shift I m) :=
        VALUED_1.th24 hkN hkI
      exact (FUNCT_1.th1 hS.2).mpr ⟨hkm_dom, hy.trans (VALUED_1.def12_apply hm hkN hkI).symm⟩
    · intro hw
      obtain ⟨a, y, rfl⟩ := hS.1 w hw
      have haS : a ∈ RELAT_1.dom (VALUED_1.Shift I m) := (RELAT_1.dom_iff _ a).mpr ⟨y, hw⟩
      obtain ⟨k, hkN, hkI, rfl⟩ := VALUED_1.th39 haS
      have hy : y = FUNCT_1.apply I k := ((FUNCT_1.th1 hS.2).mp hw).2.trans (VALUED_1.def12_apply hm hkN hkI)
      have hkyI : TARSKI.pair k y ∈ I := (FUNCT_1.th1 hI.2).mpr ⟨hkI, hy⟩
      refine (FUNCT_1.def3 hφ.2).mpr ⟨TARSKI.pair k y, hφdom.symm ▸ hkyI, ?_⟩
      rw [hφapp _ hkyI]
      show TARSKI.pair (k +ᶜ m) y = TARSKI.pair (XTUPLE_0.fst (TARSKI.pair k y) +ᶜ m) (XTUPLE_0.snd (TARSKI.pair k y))
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ((CARD_1.th5 I (VALUED_1.Shift I m)).mp ((WELLORD2.are_equipotent_fun _ _).mpr ⟨φ, hφ, h11, hφdom, hrng⟩)).symm

/-- `FUNCT_7:134` (`Th134`) — `dom f = dom g → dom f ⊆ A ∪ B → f | B = g | B → f, g equal_outside A`. -/
theorem th134 {f g A B : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hdom : RELAT_1.dom f = RELAT_1.dom g) (hsub : RELAT_1.dom f ⊆ A ∪ B)
    (hB : RELAT_1.restrict f B = RELAT_1.restrict g B) : equalOutside f g A := by
  unfold equalOutside
  refine FUNCT_1.th2 ((FUNCT_1.restrict_isFunction hf)) ((FUNCT_1.restrict_isFunction hg)) ?_ fun x hx => ?_
  · rw [RELAT_1.th61 (R := f), RELAT_1.th61 (R := g), hdom]
  · have hxd : x ∈ RELAT_1.dom f \ A := ((XBOOLE_0.def4 _ _ x).mp (RELAT_1.th61 (R := f) ▸ hx)).2
    have ⟨hxf, hna⟩ := (XBOOLE_0.def5 _ _ x).mp hxd
    have hxB : x ∈ B := ((XBOOLE_0.def3 _ _ x).mp (hsub x hxf)).resolve_left hna
    rw [FUNCT_1.th49 hf.2 hxd, FUNCT_1.th49 hg.2 (hdom ▸ hxd),
        ← FUNCT_1.th49 hf.2 hxB, hB, FUNCT_1.th49 hg.2 hxB]

/-- `FUNCT_7:135` (`Th135`) — `dom f = dom g → B ⊆ dom f → A misses B → f, g equal_outside A → f | B = g | B`. -/
theorem th135 {f g A B : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hdom : RELAT_1.dom f = RELAT_1.dom g) (hB : B ⊆ RELAT_1.dom f)
    (hmiss : XBOOLE_0.misses A B) (heq : equalOutside f g A) :
    RELAT_1.restrict f B = RELAT_1.restrict g B := by
  refine FUNCT_1.th2 ((FUNCT_1.restrict_isFunction hf (X := B))) ((FUNCT_1.restrict_isFunction hg (X := B))) ?_ fun x hx => ?_
  · rw [RELAT_1.th61 (R := f) (X := B), RELAT_1.th61 (R := g) (X := B), hdom]
  · have hxB : x ∈ B := ((XBOOLE_0.def4 _ _ x).mp (RELAT_1.th61 (R := f) (X := B) ▸ hx)).2
    have hna : x ∉ A := fun hxA => (XBOOLE_0.empty_iff x).mp (hmiss ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxA, hxB⟩)
    have hxd : x ∈ RELAT_1.dom f \ A := (XBOOLE_0.def5 _ _ x).mpr ⟨hB x hxB, hna⟩
    rw [FUNCT_1.th49 hf.2 hxB, FUNCT_1.th49 hg.2 hxB, ← FUNCT_1.th49 hf.2 hxd, heq, FUNCT_1.th49 hg.2 (hdom ▸ hxd)]

/-- `FUNCT_7:136` — ManySortedSet specialization of `Th134`. -/
theorem th136 {I X Y A B : TarskiSet.{u}}
    (hX : PBOOLE.isManySortedSet I X) (hY : PBOOLE.isManySortedSet I Y)
    (hsub : I ⊆ A ∪ B) (hB : RELAT_1.restrict X B = RELAT_1.restrict Y B) :
    equalOutside X Y A :=
  th134 hX.1 hY.1 (hX.2.trans hY.2.symm) (hX.2.symm ▸ hsub) hB

/-- `FUNCT_7:137` — ManySortedSet specialization of `Th135`. -/
theorem th137 {I X Y A B : TarskiSet.{u}}
    (hX : PBOOLE.isManySortedSet I X) (hY : PBOOLE.isManySortedSet I Y)
    (hB : B ⊆ I) (hmiss : XBOOLE_0.misses A B) (heq : equalOutside X Y A) :
    RELAT_1.restrict X B = RELAT_1.restrict Y B :=
  th135 hX.1 hY.1 (hX.2.trans hY.2.symm) (hX.2.symm ▸ hB) hmiss heq

/-- Registration 18 (`FUNCT_7` L4463): `f +* (x, y)` is `V`-valued when `f` is `V`-valued and `y ∈ V`. -/
theorem update_isXvalued {V f x y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hV : RELAT_1.isXvalued f V) (hy : y ∈ V) :
    RELAT_1.isXvalued (update f x y) V := fun z hz => by
  rcases (XBOOLE_0.def3 _ _ z).mp (th100 hf z hz) with h1 | h2
  · exact hV z h1
  · exact (TARSKI.def1 y z).mp h2 ▸ hy

/-- `FUNCT_7:138` — `f ⊆ g → x ∉ dom f → f ⊆ g +* (x, y)` (duplicate of `Th89`). -/
theorem th138 {f g x y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hfg : f ⊆ g) (hx : x ∉ RELAT_1.dom f) : f ⊆ update g x y :=
  th89 hg hf hfg hx

/-- `FUNCT_7:139` — For ManySortedSet `X` of `I`, `X +* ((l1, l2) --> (i1, i2)) = X +* (l1, i1) +* (l2, i2)`. -/
theorem th139 {I X l1 l2 i1 i2 : TarskiSet.{u}} (_hI : I ≠ ∅)
    (hX : PBOOLE.isManySortedSet I X) (hl1 : l1 ∈ I) (hl2 : l2 ∈ I) :
    FUNCT_4.override X (FUNCT_4.pairMapsTo l1 l2 i1 i2) = update (update X l1 i1) l2 i2 := by
  have hl1d : l1 ∈ RELAT_1.dom X := hX.2.symm ▸ hl1
  have hl2d : l2 ∈ RELAT_1.dom (update X l1 i1) := by rw [th30 hX.1, hX.2]; exact hl2
  show FUNCT_4.override X (FUNCT_4.override (FUNCOP_1.dotArrow l1 i1) (FUNCOP_1.dotArrow l2 i2)) = _
  rw [← FUNCT_4.th14 X (FUNCOP_1.dotArrow l1 i1) (FUNCOP_1.dotArrow l2 i2)]
  unfold update; rw [ite_eq_left hl1d]
  have hl2d' : l2 ∈ RELAT_1.dom (FUNCT_4.override X (FUNCOP_1.dotArrow l1 i1)) := by
    unfold update at hl2d; rwa [ite_eq_left hl1d] at hl2d
  rw [ite_eq_left hl2d']

end FUNCT_7
