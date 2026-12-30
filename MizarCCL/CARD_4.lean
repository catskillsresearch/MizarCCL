module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.ORDINAL1
public import MizarCCL.WELLORD2
public import MizarCCL.FUNCT_2
public import MizarCCL.FINSET_1
public import MizarCCL.ORDERS_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.CARD_3
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.NAT_D
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.NEWTON

/-!
# CARD_4 — Countable Sets and Hessenberg's Theorem

Lean 4 translation of vendor/mml/card_4.miz (index 97 of 368).

Translates all 24 theorems (th1–th24, 0 canceled) and all 3 schemes
(sch_FraenCoun1, sch_FraenCoun2, sch_FraenCoun3), including countability
closure properties and Hessenberg's theorem (M * M = M for infinite cardinals M).
-/

@[expose] public section

namespace CARD_4

open TarskiSet
open scoped XBOOLE_0

attribute [local instance] Classical.propDecidable

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Private helpers -/

private theorem eq_of_mem {X Y : TarskiSet.{u}} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  XBOOLE_0.def10.mpr ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

private theorem ord_mem_subset {A B : TarskiSet.{u}} (hB : ORDINAL1.isOrdinal B) (h : A ∈ B) : A ⊆ B :=
  (ORDINAL1.def2 B).mp hB.1 A h

private theorem ord_irrefl (A : TarskiSet.{u}) : A ∉ A :=
  fun h => ORDINAL1.th5 h (fun _ hx => hx)

private theorem finite_of_equipotent {X Y : TarskiSet.{u}}
    (h : TARSKI.are_equipotent X Y) (hX : FINSET_1.isFinite X) : FINSET_1.isFinite Y :=
  CARD_1.th38 h hX

private theorem card_eq_empty_iff (X : TarskiSet.{u}) : CARD_1.card X = ∅ ↔ X = ∅ := by
  constructor
  · intro h
    rw [← CARD_1.th27] at h
    obtain ⟨f, hfun, _, hdom, hrng⟩ := (WELLORD2.are_equipotent_fun X ∅).mp ((CARD_1.th5 X ∅).mpr h)
    refine eq_of_mem fun x => ⟨fun hx => ?_, fun hx => ((XBOOLE_0.empty_iff _).mp hx).elim⟩
    have hx' : x ∈ RELAT_1.dom f := hdom.symm ▸ hx
    have hy : FUNCT_1.apply f x ∈ RELAT_1.rng f := (FUNCT_1.def3 hfun.2).mpr ⟨x, hx', rfl⟩
    rw [hrng] at hy; exact ((XBOOLE_0.empty_iff _).mp hy).elim
  · intro h; rw [h]; exact CARD_1.th27

private theorem card_rng_le_dom {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    CARD_1.card (RELAT_1.rng f) ⊆ CARD_1.card (RELAT_1.dom f) :=
  (CARD_1.th12 (RELAT_1.rng f) (RELAT_1.dom f)).mpr ⟨f, hf, rfl, fun _ h => h⟩

private theorem ord_lt_or_ge {A B : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B) : A ∈ B ∨ B ⊆ A :=
  (ORDINAL1.th16 hB hA).symm

private theorem NAT_eq_omega : (NUMBERS.NAT : TarskiSet.{u}) = ORDINAL1.omega :=
  eq_of_mem fun x => ⟨fun hx => (ORDINAL1.def12 x).mp hx, fun hx => (ORDINAL1.def12 x).mpr hx⟩

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  ORDINAL1.empty_isNatural

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) :=
  ARYTM_3.lm2

private theorem two_isNatural : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural one_isNatural

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  XREAL_0.natural_isReal hn

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XCMPLX_0.isComplex n :=
  XREAL_0.real_isComplex (nat_isReal hn)

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one : TarskiSet.{u}) := by
  refine ⟨NAT_1.th2 one_isNatural, fun h => ?_⟩
  have hm : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
  rw [← h] at hm; exact (XBOOLE_0.empty_iff _).mp hm

private theorem le_refl_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a ≤ᵉ a :=
  XXREAL_0.le_refl (XXREAL_0.real_isExtReal ha)

private theorem card_cardMul_eq {X Y : TarskiSet.{u}} :
    CARD_1.card (ZFMISC_1.product X Y) = CARD_2.cardMul (CARD_1.card X) (CARD_1.card Y) := by
  unfold CARD_2.cardMul
  exact (CARD_2.th8 (CARD_1.def2 X) (CARD_1.def2 Y)).2

private theorem cardMul_comm (M N : TarskiSet.{u}) :
    CARD_2.cardMul M N = CARD_2.cardMul N M := by
  unfold CARD_2.cardMul
  exact (CARD_2.th4 M N).2

private theorem cardMul_mono {K1 K2 M1 M2 : TarskiSet.{u}}
    (h1 : K1 ⊆ K2) (h2 : M1 ⊆ M2) :
    CARD_2.cardMul K1 M1 ⊆ CARD_2.cardMul K2 M2 :=
  CARD_1.th11 (ZFMISC_1.th96 h1 h2)

private theorem cardAdd_mono {K1 K2 M1 M2 : TarskiSet.{u}}
    (hK1 : CARD_1.isCardinal K1) (hK2 : CARD_1.isCardinal K2)
    (hM1 : CARD_1.isCardinal M1) (hM2 : CARD_1.isCardinal M2)
    (h1 : K1 ⊆ K2) (h2 : M1 ⊆ M2) :
    CARD_2.cardAdd K1 M1 ⊆ CARD_2.cardAdd K2 M2 :=
  (CARD_2.th83 hK1 hK2 hM1 hM2 (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))).1

private theorem omega_subset_infinite_card {M : TarskiSet.{u}}
    (hM : CARD_1.isCardinal M) (hinf : ¬ FINSET_1.isFinite M) :
    ORDINAL1.omega ⊆ M := by
  rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal hM) ORDINAL1.def11.1 with hmem | hge
  · exact (hinf (CARD_1.th39 hmem).1).elim
  · exact hge

private theorem countable_of_subset {X Y : TarskiSet.{u}}
    (hXY : X ⊆ Y) (hY : CARD_3.isCountable Y) : CARD_3.isCountable X :=
  fun z hz => hY z (CARD_1.th11 hXY z hz)

private theorem countable_of_equipotent {X Y : TarskiSet.{u}}
    (heq : TARSKI.are_equipotent X Y) (hY : CARD_3.isCountable Y) : CARD_3.isCountable X := by
  unfold CARD_3.isCountable at hY ⊢
  rwa [(CARD_1.th5 X Y).mp heq]

private theorem countable_of_surj {A B f : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hdom : RELAT_1.dom f = A) (hrng : B ⊆ RELAT_1.rng f)
    (hA : CARD_3.isCountable A) : CARD_3.isCountable B := by
  have h1 : CARD_1.card B ⊆ CARD_1.card (RELAT_1.rng f) := CARD_1.th11 hrng
  have h2 : CARD_1.card (RELAT_1.rng f) ⊆ CARD_1.card (RELAT_1.dom f) := card_rng_le_dom hf
  rw [hdom] at h2
  exact fun z hz => hA z (h2 z (h1 z hz))

/-! ## Countability of finite sets, omega, and NAT × NAT (Th1–Th7) -/

/-- CARD_4:1 — X is finite -> X is countable. -/
theorem th1 {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X) : CARD_3.isCountable X := by
  obtain ⟨n, hn, heq⟩ := CARD_1.th43 hX
  unfold CARD_3.isCountable
  rw [(CARD_1.th5 X n).mp heq, CARD_1.card_of_cardinal (CARD_1.th37 hn)]
  exact ord_mem_subset ORDINAL1.def11.1 hn

/-- CARD_4:2 — omega is countable. -/
theorem th2 : CARD_3.isCountable (ORDINAL1.omega : TarskiSet.{u}) := by
  unfold CARD_3.isCountable
  rw [CARD_1.th47]

/-- CARD_4:3 (Th3) — r <> 0 or n = 0 iff r |^ n <> 0. -/
theorem th3 {r n : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hn : ORDINAL1.isNatural n) :
    (r ≠ ∅ ∨ n = ∅) ↔ NEWTON.pow r n ≠ ∅ :=
  NEWTON.th87 hr hn

/-- CARD_4:4 (Th4) — (2|^n1)*(2*m1+1) = (2|^n2)*(2*m2+1) -> n1 = n2 & m1 = m2. -/
theorem th4 {n1 n2 m1 m2 : TarskiSet.{u}}
    (hn1 : ORDINAL1.isNatural n1) (hn2 : ORDINAL1.isNatural n2)
    (hm1 : ORDINAL1.isNatural m1) (hm2 : ORDINAL1.isNatural m2)
    (heq : NEWTON.pow (XCMPLX_1.two : TarskiSet.{u}) n1 *ᶜ ((XCMPLX_1.two *ᶜ m1) +ᶜ FUNCT_3.one) =
           NEWTON.pow (XCMPLX_1.two : TarskiSet.{u}) n2 *ᶜ ((XCMPLX_1.two *ᶜ m2) +ᶜ FUNCT_3.one)) :
    n1 = n2 ∧ m1 = m2 :=
  NEWTON.th88 hn1 hn2 hm1 hm2 heq

/-- CARD_4:5 (Th5) — [:NAT, NAT:] and NAT are equipotent, and card NAT = card [:NAT, NAT:]. -/
theorem th5 :
    TARSKI.are_equipotent (ZFMISC_1.product (NUMBERS.NAT : TarskiSet.{u}) NUMBERS.NAT) NUMBERS.NAT ∧
    CARD_1.card (NUMBERS.NAT : TarskiSet.{u}) = CARD_1.card (ZFMISC_1.product (NUMBERS.NAT : TarskiSet.{u}) NUMBERS.NAT) := by
  -- Injection f : NAT × NAT → NAT given by (n, m) ↦ (2|^n) * (2*m + 1)
  let F : TarskiSet.{u} → TarskiSet.{u} := fun z =>
    NEWTON.pow (XCMPLX_1.two : TarskiSet.{u}) (XTUPLE_0.fst z) *ᶜ
      ((XCMPLX_1.two *ᶜ XTUPLE_0.snd z) +ᶜ FUNCT_3.one)
  let f := VALUED_1.mkFun (ZFMISC_1.product NUMBERS.NAT NUMBERS.NAT) F
  have hfun : FUNCT_1.isFunction f := VALUED_1.mkFun_isFunction _ _
  have hdom : RELAT_1.dom f = ZFMISC_1.product NUMBERS.NAT NUMBERS.NAT := VALUED_1.mkFun_dom _ _
  have hrng : RELAT_1.rng f ⊆ NUMBERS.NAT := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hy
    rw [hdom] at hz
    obtain ⟨n, m, hn, hm, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hz
    have hnd : TARSKI.pair n m ∈ ZFMISC_1.product NUMBERS.NAT NUMBERS.NAT :=
      (ZFMISC_1.def2 _ _ _).mpr ⟨n, m, hn, hm, rfl⟩
    rw [VALUED_1.mkFun_apply hnd]
    have hnN := (ORDINAL1.def12 n).mp hn
    have hmN := (ORDINAL1.def12 m).mp hm
    show NEWTON.pow XCMPLX_1.two (XTUPLE_0.fst (TARSKI.pair n m)) *ᶜ
      ((XCMPLX_1.two *ᶜ XTUPLE_0.snd (TARSKI.pair n m)) +ᶜ FUNCT_3.one) ∈ NUMBERS.NAT
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact (ORDINAL1.def12 _).mpr (NAT_1.mul_isNatural (NEWTON.pow_isNatural two_isNatural hnN)
      (NAT_1.add_isNatural (NAT_1.mul_isNatural two_isNatural hmN) one_isNatural))
  have hinj : FUNCT_1.isOneToOne f := by
    refine (FUNCT_1.def4 f).mpr fun z1 z2 hz1 hz2 hfeq => ?_
    rw [hdom] at hz1 hz2
    obtain ⟨n1, m1, hn1, hm1, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hz1
    obtain ⟨n2, m2, hn2, hm2, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hz2
    rw [VALUED_1.mkFun_apply hz1, VALUED_1.mkFun_apply hz2] at hfeq
    dsimp only [F] at hfeq
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hfeq
    have ⟨hn, hm⟩ := th4 ((ORDINAL1.def12 _).mp hn1) ((ORDINAL1.def12 _).mp hn2)
      ((ORDINAL1.def12 _).mp hm1) ((ORDINAL1.def12 _).mp hm2) hfeq
    rw [hn, hm]
  -- So card (NAT × NAT) ⊆ card NAT
  have hle1 : CARD_1.card (ZFMISC_1.product NUMBERS.NAT NUMBERS.NAT) ⊆ CARD_1.card (NUMBERS.NAT : TarskiSet.{u}) := by
    have h1 : TARSKI.are_equipotent (ZFMISC_1.product NUMBERS.NAT NUMBERS.NAT) (RELAT_1.rng f) :=
      (WELLORD2.are_equipotent_fun _ _).mpr ⟨f, hfun, hinj, hdom, rfl⟩
    rw [(CARD_1.th5 _ _).mp h1]
    exact CARD_1.th11 hrng
  -- And NAT ⊆ NAT × NAT via n ↦ (n, 0)
  have hle2 : CARD_1.card (NUMBERS.NAT : TarskiSet.{u}) ⊆ CARD_1.card (ZFMISC_1.product NUMBERS.NAT NUMBERS.NAT) := by
    have h1 : TARSKI.are_equipotent (NUMBERS.NAT : TarskiSet.{u}) (ZFMISC_1.product NUMBERS.NAT (TARSKI.singleton (∅ : TarskiSet.{u}))) :=
      (CARD_2.th6 NUMBERS.NAT (∅ : TarskiSet.{u})).1
    rw [(CARD_1.th5 _ _).mp h1]
    refine CARD_1.th11 (ZFMISC_1.th96 (fun _ hx => hx) fun x hx => ?_)
    rw [(TARSKI.def1 _ _).mp hx]
    exact (ORDINAL1.def12 _).mpr zero_isNatural
  have hcard : CARD_1.card (ZFMISC_1.product (NUMBERS.NAT : TarskiSet.{u}) NUMBERS.NAT) = CARD_1.card (NUMBERS.NAT : TarskiSet.{u}) :=
    XBOOLE_0.def10.mpr ⟨hle1, hle2⟩
  exact ⟨(CARD_1.th5 (ZFMISC_1.product (NUMBERS.NAT : TarskiSet.{u}) NUMBERS.NAT) NUMBERS.NAT).mpr hcard, hcard.symm⟩

/-- CARD_4:6 (Th6) — omega * omega = omega. -/
theorem th6 : CARD_2.cardMul (ORDINAL1.omega : TarskiSet.{u}) ORDINAL1.omega = ORDINAL1.omega := by
  unfold CARD_2.cardMul
  have h := (th5.{u}).2.symm
  rw [NAT_eq_omega, CARD_1.th47] at h
  exact h

/-- CARD_4:7 (Th7) — X is countable & Y is countable -> [:X, Y:] is countable. -/
theorem th7 {X Y : TarskiSet.{u}} (hX : CARD_3.isCountable X) (hY : CARD_3.isCountable Y) :
    CARD_3.isCountable (ZFMISC_1.product X Y) := by
  unfold CARD_3.isCountable at hX hY ⊢
  rw [card_cardMul_eq]
  have h := cardMul_mono hX hY
  rwa [th6] at h

/-! ## Tuples, countable unions, and D* (Th8–Th14) -/

/-- CARD_4:8 (Th8) — 1-tuples_on D and D are equipotent, and card (1-tuples_on D) = card D. -/
theorem th8 (D : TarskiSet.{u}) :
    TARSKI.are_equipotent (FINSEQ_2.tuplesOn FUNCT_3.one D) D ∧
    CARD_1.card (FINSEQ_2.tuplesOn FUNCT_3.one D) = CARD_1.card D := by
  let f := VALUED_1.mkFun D (fun d => FINSEQ_1.singletonSeq d)
  have hfun : FUNCT_1.isFunction f := VALUED_1.mkFun_isFunction _ _
  have hdom : RELAT_1.dom f = D := VALUED_1.mkFun_dom _ _
  have hinj : FUNCT_1.isOneToOne f := by
    refine (FUNCT_1.def4 f).mpr fun x y hx hy hxy => ?_
    rw [hdom] at hx hy
    rw [VALUED_1.mkFun_apply hx, VALUED_1.mkFun_apply hy] at hxy
    have hx1 := ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2
    have hy1 := ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence y)).mp rfl).2
    rw [← hx1, ← hy1, hxy]
  have hrng : RELAT_1.rng f = FINSEQ_2.tuplesOn FUNCT_3.one D := by
    refine eq_of_mem fun p => ⟨fun hp => ?_, fun hp => ?_⟩
    · obtain ⟨d, hd, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hp
      rw [hdom] at hd
      rw [VALUED_1.mkFun_apply hd]
      refine (FINSEQ_2.mem_tuplesOn_iff FUNCT_3.one D _).mpr ⟨⟨FINSEQ_1.singletonSeq_isFinSequence d, fun y hy => ?_⟩,
        ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence d)).mp rfl).1⟩
      rw [((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence d)).mp rfl).2] at hy
      rw [(TARSKI.def1 _ _).mp hy]; exact hd
    · have ⟨⟨hpfs, hprng⟩, hplen⟩ := (FINSEQ_2.mem_tuplesOn_iff FUNCT_3.one D p).mp hp
      have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom p := by
        rw [← FINSEQ_1.def3 hpfs, hplen]
        exact (FINSEQ_1.def1 _ _).mpr ⟨one_isNatural, le_refl_r (nat_isReal one_isNatural), le_refl_r (nat_isReal one_isNatural)⟩
      have hdD : FUNCT_1.apply p FUNCT_3.one ∈ D := hprng _ ((FUNCT_1.def3 hpfs.1.2).mpr ⟨FUNCT_3.one, h1dom, rfl⟩)
      have hpeq : p = FINSEQ_1.singletonSeq (FUNCT_1.apply p FUNCT_3.one) :=
        (FINSEQ_1.th40 hpfs).mpr ⟨hplen, rfl⟩
      refine (FUNCT_1.def3 hfun.2).mpr ⟨FUNCT_1.apply p FUNCT_3.one, hdom.symm ▸ hdD, ?_⟩
      rw [VALUED_1.mkFun_apply hdD, ← hpeq]
  have heq : TARSKI.are_equipotent (FINSEQ_2.tuplesOn FUNCT_3.one D) D :=
    WELLORD2.are_equipotent_symm ((WELLORD2.are_equipotent_fun _ _).mpr ⟨f, hfun, hinj, hdom, hrng⟩)
  exact ⟨heq, (CARD_1.th5 _ _).mp heq⟩

/-- CARD_4:9 (Th9) — [:n-tuples_on D, m-tuples_on D:] and (n+m)-tuples_on D are equipotent. -/
theorem th9 {n m : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (D : TarskiSet.{u}) :
    TARSKI.are_equipotent (ZFMISC_1.product (FINSEQ_2.tuplesOn n D) (FINSEQ_2.tuplesOn m D))
      (FINSEQ_2.tuplesOn (n +ᶜ m) D) ∧
    CARD_1.card (ZFMISC_1.product (FINSEQ_2.tuplesOn n D) (FINSEQ_2.tuplesOn m D)) =
      CARD_1.card (FINSEQ_2.tuplesOn (n +ᶜ m) D) := by
  let A := ZFMISC_1.product (FINSEQ_2.tuplesOn n D) (FINSEQ_2.tuplesOn m D)
  let f := VALUED_1.mkFun A (fun z => FINSEQ_1.concat (XTUPLE_0.fst z) (XTUPLE_0.snd z))
  have hfun : FUNCT_1.isFunction f := VALUED_1.mkFun_isFunction _ _
  have hdom : RELAT_1.dom f = A := VALUED_1.mkFun_dom _ _
  have hinj : FUNCT_1.isOneToOne f := by
    refine (FUNCT_1.def4 f).mpr fun z1 z2 hz1 hz2 hfeq => ?_
    rw [hdom] at hz1 hz2
    obtain ⟨p1, q1, hp1, hq1, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hz1
    obtain ⟨p2, q2, hp2, hq2, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hz2
    rw [VALUED_1.mkFun_apply hz1, VALUED_1.mkFun_apply hz2,
        XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at hfeq
    have ⟨⟨hp1fs, _⟩, hp1len⟩ := (FINSEQ_2.mem_tuplesOn_iff n D p1).mp hp1
    have ⟨⟨hq1fs, _⟩, hq1len⟩ := (FINSEQ_2.mem_tuplesOn_iff m D q1).mp hq1
    have ⟨⟨hp2fs, _⟩, hp2len⟩ := (FINSEQ_2.mem_tuplesOn_iff n D p2).mp hp2
    have ⟨⟨hq2fs, _⟩, hq2len⟩ := (FINSEQ_2.mem_tuplesOn_iff m D q2).mp hq2
    have hp_eq : p1 = p2 := by
      refine FINSEQ_1.th14 hp1fs hp2fs (hp1len.trans hp2len.symm) fun k hkN h1k hklen => ?_
      have hk1 : k ∈ RELAT_1.dom p1 := by rw [← FINSEQ_1.def3 hp1fs]; exact (FINSEQ_1.def1 _ _).mpr ⟨hkN, h1k, hklen⟩
      have hk2 : k ∈ RELAT_1.dom p2 := by rw [← FINSEQ_1.def3 hp2fs, hp2len, ← hp1len]; exact (FINSEQ_1.def1 _ _).mpr ⟨hkN, h1k, hklen⟩
      rw [← (FINSEQ_1.def7 hp1fs hq1fs).2.1 k hk1, ← (FINSEQ_1.def7 hp2fs hq2fs).2.1 k hk2, hfeq]
    have hq_eq : q1 = q2 := by
      refine FINSEQ_1.th14 hq1fs hq2fs (hq1len.trans hq2len.symm) fun k hkN h1k hklen => ?_
      have hk1 : k ∈ RELAT_1.dom q1 := by rw [← FINSEQ_1.def3 hq1fs]; exact (FINSEQ_1.def1 _ _).mpr ⟨hkN, h1k, hklen⟩
      have hk2 : k ∈ RELAT_1.dom q2 := by rw [← FINSEQ_1.def3 hq2fs, hq2len, ← hq1len]; exact (FINSEQ_1.def1 _ _).mpr ⟨hkN, h1k, hklen⟩
      have h1 := (FINSEQ_1.def7 hp1fs hq1fs).2.2 k hk1
      have h2 := (FINSEQ_1.def7 hp2fs hq2fs).2.2 k hk2
      rw [hp1len] at h1; rw [hp2len] at h2
      rw [← h1, ← h2, hfeq]
    rw [hp_eq, hq_eq]
  have hrng : RELAT_1.rng f = FINSEQ_2.tuplesOn (n +ᶜ m) D := by
    refine eq_of_mem fun r => ⟨fun hr => ?_, fun hr => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hr
      rw [hdom] at hz
      obtain ⟨p, q, hp, hq, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hz
      rw [VALUED_1.mkFun_apply hz, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      have ⟨⟨hpfs, hprng⟩, hplen⟩ := (FINSEQ_2.mem_tuplesOn_iff n D p).mp hp
      have ⟨⟨hqfs, hqrng⟩, hqlen⟩ := (FINSEQ_2.mem_tuplesOn_iff m D q).mp hq
      refine (FINSEQ_2.mem_tuplesOn_iff (n +ᶜ m) D _).mpr ⟨⟨FINSEQ_1.concat_isFinSequence hpfs hqfs, fun y hy => ?_⟩, ?_⟩
      · rw [FINSEQ_1.th31 hpfs hqfs] at hy
        rcases (XBOOLE_0.def3 _ _ _).mp hy with h1 | h2
        · exact hprng y h1
        · exact hqrng y h2
      · rw [FINSEQ_1.th22 hpfs hqfs, hplen, hqlen]
    · have ⟨⟨hrfs, hrrng⟩, hrlen⟩ := (FINSEQ_2.mem_tuplesOn_iff (n +ᶜ m) D r).mp hr
      let p := VALUED_1.mkFun (FINSEQ_1.Seg n) (fun k => FUNCT_1.apply r k)
      let q := VALUED_1.mkFun (FINSEQ_1.Seg m) (fun k => FUNCT_1.apply r (n +ᶜ k))
      have hpfs : FINSEQ_1.isFinSequence p := ⟨VALUED_1.mkFun_isFunction _ _, n, hn, VALUED_1.mkFun_dom _ _⟩
      have hqfs : FINSEQ_1.isFinSequence q := ⟨VALUED_1.mkFun_isFunction _ _, m, hm, VALUED_1.mkFun_dom _ _⟩
      have hplen : FINSEQ_1.len p = n := FINSEQ_1.len_eq_of_dom hpfs hn (VALUED_1.mkFun_dom _ _)
      have hqlen : FINSEQ_1.len q = m := FINSEQ_1.len_eq_of_dom hqfs hm (VALUED_1.mkFun_dom _ _)
      have hpD : p ∈ FINSEQ_2.tuplesOn n D := by
        refine (FINSEQ_2.mem_tuplesOn_iff n D p).mpr ⟨⟨hpfs, fun y hy => ?_⟩, hplen⟩
        obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 (VALUED_1.mkFun_isFunction _ _).2).mp hy
        rw [VALUED_1.mkFun_dom] at hk
        rw [VALUED_1.mkFun_apply hk]
        have ⟨hkN, h1k, hkn⟩ := (FINSEQ_1.def1 _ k).mp hk
        have hkr : k ∈ RELAT_1.dom r := by
          rw [← FINSEQ_1.def3 hrfs, hrlen]
          exact (FINSEQ_1.def1 _ _).mpr ⟨hkN, h1k, XXREAL_0.th2 (XXREAL_0.real_isExtReal (nat_isReal hkN))
            (XXREAL_0.real_isExtReal (nat_isReal hn)) (XXREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural hn hm)))
            hkn (NAT_1.th11 hn hm)⟩
        exact hrrng _ ((FUNCT_1.def3 hrfs.1.2).mpr ⟨k, hkr, rfl⟩)
      have hqD : q ∈ FINSEQ_2.tuplesOn m D := by
        refine (FINSEQ_2.mem_tuplesOn_iff m D q).mpr ⟨⟨hqfs, fun y hy => ?_⟩, hqlen⟩
        obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 (VALUED_1.mkFun_isFunction _ _).2).mp hy
        rw [VALUED_1.mkFun_dom] at hk
        rw [VALUED_1.mkFun_apply hk]
        have ⟨hkN, h1k, hkm⟩ := (FINSEQ_1.def1 _ k).mp hk
        have hkr : n +ᶜ k ∈ RELAT_1.dom r := by
          rw [← FINSEQ_1.def3 hrfs, hrlen]
          exact (FINSEQ_1.def1 _ _).mpr ⟨NAT_1.add_isNatural hn hkN,
            XXREAL_0.th2 (XXREAL_0.real_isExtReal (nat_isReal one_isNatural)) (XXREAL_0.real_isExtReal (nat_isReal hkN))
              (XXREAL_0.real_isExtReal (nat_isReal (NAT_1.add_isNatural hn hkN))) h1k
              (by rw [XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex hkN)]; exact NAT_1.th11 hkN hn),
            by rw [XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex hkN), XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex hm)]
               exact (XREAL_1.th6 (nat_isReal hkN) (nat_isReal hm) (nat_isReal hn)).mp hkm⟩
        exact hrrng _ ((FUNCT_1.def3 hrfs.1.2).mpr ⟨n +ᶜ k, hkr, rfl⟩)
      have hreq : FINSEQ_1.concat p q = r := by
        refine FINSEQ_1.th14 (FINSEQ_1.concat_isFinSequence hpfs hqfs) hrfs
          (by rw [FINSEQ_1.th22 hpfs hqfs, hplen, hqlen, hrlen]) fun k hkN h1k hklen => ?_
        rw [FINSEQ_1.th22 hpfs hqfs, hplen, hqlen] at hklen
        rcases XXREAL_0.le_connected (XXREAL_0.real_isExtReal (nat_isReal hkN)) (XXREAL_0.real_isExtReal (nat_isReal hn)) with hkn | hnk
        · have hkSeg : k ∈ FINSEQ_1.Seg n := (FINSEQ_1.def1 _ _).mpr ⟨hkN, h1k, hkn⟩
          have hkdom : k ∈ RELAT_1.dom p := (VALUED_1.mkFun_dom _ _).symm ▸ hkSeg
          rw [(FINSEQ_1.def7 hpfs hqfs).2.1 k hkdom, VALUED_1.mkFun_apply hkSeg]
        · by_cases heq : k = n
          · subst heq
            have hkSeg : k ∈ FINSEQ_1.Seg k := (FINSEQ_1.def1 _ _).mpr ⟨hkN, h1k, le_refl_r (nat_isReal hkN)⟩
            have hkdom : k ∈ RELAT_1.dom p := (VALUED_1.mkFun_dom _ _).symm ▸ hkSeg
            rw [(FINSEQ_1.def7 hpfs hqfs).2.1 k hkdom, VALUED_1.mkFun_apply hkSeg]
          · obtain ⟨j, hjN, hk_eq⟩ := NAT_1.th10 hn hkN hnk
            have hj0 : j ≠ ∅ := fun h => heq (by
              rw [hk_eq, h]
              have hadd0 : n +ᶜ (∅ : TarskiSet.{u}) = n := by
                have hc := nat_isComplex hn
                have h0c := nat_isComplex zero_isNatural
                have hsub := XCMPLX_1.th26 hc h0c
                -- n = (n + 0) - 0; simpler: XCMPLX_0.add_zero or XREAL_1:
                obtain ⟨a, b, ha, hb, rfl⟩ := ARYTM_0.th9 hc
                have h0R : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := (XREAL_0.def1 _).mp (nat_isReal zero_isNatural)
                rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex ha hb h0R h0R,
                    ARYTM_0.th11 ha h0R rfl, ARYTM_0.th11 hb h0R rfl]
              exact hadd0)
            have h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j := by
              have h0j : (∅ : TarskiSet.{u}) <ᵉ j := ⟨NAT_1.th2 hjN, fun h => hj0 h.symm⟩
              obtain ⟨j', hj', hj_eq⟩ := (NAT_1.th6 hjN).resolve_left hj0
              rw [hj_eq, XCMPLX_0.add_comm (nat_isComplex hj') (nat_isComplex one_isNatural)]
              exact NAT_1.th11 one_isNatural hj'
            have hjm : j ≤ᵉ m := by
              rw [hk_eq, XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex hjN),
                  XCMPLX_0.add_comm (nat_isComplex hn) (nat_isComplex hm)] at hklen
              exact (XREAL_1.th6 (nat_isReal hjN) (nat_isReal hm) (nat_isReal hn)).mpr hklen
            have hjSeg : j ∈ FINSEQ_1.Seg m := (FINSEQ_1.def1 _ _).mpr ⟨hjN, h1j, hjm⟩
            have hjdom : j ∈ RELAT_1.dom q := (VALUED_1.mkFun_dom _ _).symm ▸ hjSeg
            have h2 := (FINSEQ_1.def7 hpfs hqfs).2.2 j hjdom
            rw [hplen, ← hk_eq] at h2
            rw [h2, VALUED_1.mkFun_apply hjSeg, ← hk_eq]
      have hzA : TARSKI.pair p q ∈ A := (ZFMISC_1.def2 _ _ _).mpr ⟨p, q, hpD, hqD, rfl⟩
      refine (FUNCT_1.def3 hfun.2).mpr ⟨TARSKI.pair p q, hdom.symm ▸ hzA, ?_⟩
      rw [VALUED_1.mkFun_apply hzA, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, hreq]
  have heq : TARSKI.are_equipotent A (FINSEQ_2.tuplesOn (n +ᶜ m) D) :=
    (WELLORD2.are_equipotent_fun _ _).mpr ⟨f, hfun, hinj, hdom, hrng⟩
  exact ⟨heq, (CARD_1.th5 _ _).mp heq⟩

/-- CARD_4:10 (Th10) — D is countable -> n-tuples_on D is countable. -/
theorem th10 {n D : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hD : CARD_3.isCountable D) :
    CARD_3.isCountable (FINSEQ_2.tuplesOn n D) := by
  refine NAT_1.sch_NatInd (fun k => CARD_3.isCountable (FINSEQ_2.tuplesOn k D)) ?_ ?_ n hn
  · rw [FINSEQ_2.th94 D]
    exact th1 (FINSET_1.singleton_isFinite ∅)
  · intro k hk ih
    have h1 : CARD_3.isCountable (FINSEQ_2.tuplesOn FUNCT_3.one D) :=
      countable_of_equipotent (th8 D).1 hD
    exact countable_of_equipotent (WELLORD2.are_equipotent_symm (th9 hk one_isNatural D).1) (th7 ih h1)

/-- CARD_4:11 (Th11) — dom f countable & ∀ x ∈ dom f, f.x countable -> Union f is countable. -/
theorem th11 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hdom : CARD_3.isCountable (RELAT_1.dom f))
    (hval : ∀ x, x ∈ RELAT_1.dom f → CARD_3.isCountable (FUNCT_1.apply f x)) :
    CARD_3.isCountable (CARD_3.Union f) := by
  -- For each x ∈ dom f, if f.x ≠ ∅ there is a surjection NAT → f.x (since card (f.x) ⊆ omega);
  -- together with a surjection NAT → dom f (when dom f ≠ ∅), this gives a surjection NAT × NAT → Union f.
  by_cases hemp : CARD_3.Union f = ∅
  · rw [hemp]; exact th1 FINSET_1.empty_isFinite
  · have hdom_ne : RELAT_1.dom f ≠ ∅ := by
      intro h0
      apply hemp
      refine eq_of_mem fun z => ⟨fun hz => ?_, fun hz => ((XBOOLE_0.empty_iff _).mp hz).elim⟩
      obtain ⟨y, _, hy⟩ := (TARSKI.def4 _ _).mp hz
      obtain ⟨x, hx, _⟩ := (FUNCT_1.def3 hf.2).mp hy
      rw [h0] at hx; exact ((XBOOLE_0.empty_iff _).mp hx).elim
    obtain ⟨g, hgof, hgrng⟩ := CARD_3.th96 hdom_ne hdom
    have hgfun : FUNCT_1.isFunction g := hgof.1.1
    have hgdom : RELAT_1.dom g = ORDINAL1.omega := hgof.2.1 hdom_ne
    -- For each x ∈ dom f, choose a surjection h_x : NAT → f.x if f.x ≠ ∅, else const ∅
    have hex : ∀ x, x ∈ RELAT_1.dom f → FUNCT_1.apply f x ≠ ∅ →
        ∃ h, FUNCT_1.isFunction h ∧ RELAT_1.dom h = ORDINAL1.omega ∧ RELAT_1.rng h = FUNCT_1.apply f x := by
      intro x hx hne
      obtain ⟨h, hhof, hhrng⟩ := CARD_3.th96 hne (hval x hx)
      exact ⟨h, hhof.1.1, hhof.2.1 hne, hhrng⟩
    -- Define F : omega × omega → Union f (partial/total via default element y0 ∈ Union f)
    have ⟨y0, hy0⟩ : ∃ y0, y0 ∈ CARD_3.Union f := by
      refine Classical.byContradiction fun h => hemp (eq_of_mem fun z => ⟨fun hz => (h ⟨z, hz⟩).elim, fun hz => ((XBOOLE_0.empty_iff _).mp hz).elim⟩)
    let G : TarskiSet.{u} → TarskiSet.{u} := fun z =>
      let x := FUNCT_1.apply g (XTUPLE_0.fst z)
      if hx : x ∈ RELAT_1.dom f then
        if hne : FUNCT_1.apply f x ≠ ∅ then
          FUNCT_1.apply (Classical.choose (hex x hx hne)) (XTUPLE_0.snd z)
        else y0
      else y0
    let F := VALUED_1.mkFun (ZFMISC_1.product ORDINAL1.omega ORDINAL1.omega) G
    have hFfun : FUNCT_1.isFunction F := VALUED_1.mkFun_isFunction _ _
    have hFdom : RELAT_1.dom F = ZFMISC_1.product ORDINAL1.omega ORDINAL1.omega := VALUED_1.mkFun_dom _ _
    have hFrng : CARD_3.Union f ⊆ RELAT_1.rng F := by
      intro z hz
      obtain ⟨Y, hzY, hY⟩ := (TARSKI.def4 _ _).mp hz
      obtain ⟨x, hx, hfx⟩ := (FUNCT_1.def3 hf.2).mp hY
      rw [hfx] at hzY
      have hne : FUNCT_1.apply f x ≠ ∅ := fun h0 => by rw [h0] at hzY; exact (XBOOLE_0.empty_iff _).mp hzY
      have hxrg : x ∈ RELAT_1.rng g := hgrng.symm ▸ hx
      obtain ⟨n1, hn1, hgn1⟩ := (FUNCT_1.def3 hgfun.2).mp hxrg
      rw [hgdom] at hn1
      have hspec := Classical.choose_spec (hex x hx hne)
      have hzrg : z ∈ RELAT_1.rng (Classical.choose (hex x hx hne)) := hspec.2.2.symm ▸ hzY
      obtain ⟨n2, hn2, hhn2⟩ := (FUNCT_1.def3 hspec.1.2).mp hzrg
      rw [hspec.2.1] at hn2
      have hpair : TARSKI.pair n1 n2 ∈ ZFMISC_1.product ORDINAL1.omega ORDINAL1.omega :=
        (ZFMISC_1.def2 _ _ _).mpr ⟨n1, n2, hn1, hn2, rfl⟩
      refine (FUNCT_1.def3 hFfun.2).mpr ⟨TARSKI.pair n1 n2, hFdom.symm ▸ hpair, ?_⟩
      rw [VALUED_1.mkFun_apply hpair]
      dsimp only [G]
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, ← hgn1, dite_eq_left hx, dite_eq_left hne, hhn2]
    exact countable_of_surj hFfun hFdom hFrng (th7 th2 th2)

/-- CARD_4:12 — (X countable & ∀ Y ∈ X, Y countable) -> union X is countable. -/
theorem th12 {X : TarskiSet.{u}} (hX : CARD_3.isCountable X)
    (hY : ∀ Y, Y ∈ X → CARD_3.isCountable Y) : CARD_3.isCountable (TARSKI.union X) := by
  have hf := FUNCT_1.id_isFunction X
  have hdom : RELAT_1.dom (RELAT_1.id X) = X := RELAT_1.id_dom X
  have hval : ∀ x, x ∈ RELAT_1.dom (RELAT_1.id X) → CARD_3.isCountable (FUNCT_1.apply (RELAT_1.id X) x) := by
    intro x hx
    rw [hdom] at hx
    rw [FUNCT_1.th18 hx]
    exact hY x hx
  have hU : CARD_3.Union (RELAT_1.id X) = TARSKI.union X := by
    unfold CARD_3.Union
    rw [RELAT_1.th45.2]
  rw [← hU]
  exact th11 hf (hdom.symm ▸ hX) hval

/-- CARD_4:13 — D is countable -> D* is countable. -/
theorem th13 {D : TarskiSet.{u}} (hD : CARD_3.isCountable D) :
    CARD_3.isCountable (FINSEQ_1.finSeqs D) := by
  let f := VALUED_1.mkFun ORDINAL1.omega (fun n => FINSEQ_2.tuplesOn n D)
  have hfun : FUNCT_1.isFunction f := VALUED_1.mkFun_isFunction _ _
  have hdom : RELAT_1.dom f = ORDINAL1.omega := VALUED_1.mkFun_dom _ _
  have hval : ∀ n, n ∈ RELAT_1.dom f → CARD_3.isCountable (FUNCT_1.apply f n) := by
    intro n hn
    rw [hdom] at hn
    rw [VALUED_1.mkFun_apply hn]
    exact th10 hn hD
  have hsub : FINSEQ_1.finSeqs D ⊆ CARD_3.Union f := by
    intro p hp
    have hpfs : FINSEQ_1.isFinSequenceOf D p := (FINSEQ_1.def11 D p).mp hp
    have hlenN : ORDINAL1.isNatural (FINSEQ_1.len p) := FINSEQ_1.len_isNatural hpfs.1
    refine (TARSKI.def4 _ _).mpr ⟨FINSEQ_2.tuplesOn (FINSEQ_1.len p) D,
      (FINSEQ_2.mem_tuplesOn_iff _ D p).mpr ⟨hpfs, rfl⟩, ?_⟩
    refine (FUNCT_1.def3 hfun.2).mpr ⟨FINSEQ_1.len p, hdom.symm ▸ hlenN, ?_⟩
    rw [VALUED_1.mkFun_apply hlenN]
  exact countable_of_subset hsub (th11 hfun (hdom.symm ▸ th2) hval)

/-- CARD_4:14 — for nonempty D, omega c= card (D*). -/
theorem th14 {D : TarskiSet.{u}} (hD : D ≠ ∅) :
    (ORDINAL1.omega : TarskiSet.{u}) ⊆ CARD_1.card (FINSEQ_1.finSeqs D) := by
  obtain ⟨d, hd⟩ : ∃ d, d ∈ D :=
    Classical.byContradiction fun h => hD (eq_of_mem fun x => ⟨fun hx => (h ⟨x, hx⟩).elim, fun hx => ((XBOOLE_0.empty_iff _).mp hx).elim⟩)
  let f := VALUED_1.mkFun ORDINAL1.omega (fun n => FINSEQ_2.constSeq n d)
  have hfun : FUNCT_1.isFunction f := VALUED_1.mkFun_isFunction _ _
  have hdom : RELAT_1.dom f = ORDINAL1.omega := VALUED_1.mkFun_dom _ _
  have hinj : FUNCT_1.isOneToOne f := by
    refine (FUNCT_1.def4 f).mpr fun n m hn hm hnm => ?_
    rw [hdom] at hn hm
    rw [VALUED_1.mkFun_apply hn, VALUED_1.mkFun_apply hm] at hnm
    have h1 := FINSEQ_2.constSeq_len hn d
    have h2 := FINSEQ_2.constSeq_len hm d
    rw [← h1, ← h2, hnm]
  have hrng : RELAT_1.rng f ⊆ FINSEQ_1.finSeqs D := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hp
    rw [hdom] at hn
    rw [VALUED_1.mkFun_apply hn]
    exact (FINSEQ_1.def11 D _).mpr ((FINSEQ_2.mem_tuplesOn_iff n D _).mp (FINSEQ_2.th112 hn hd)).1
  have heq : TARSKI.are_equipotent (ORDINAL1.omega : TarskiSet.{u}) (RELAT_1.rng f) :=
    (WELLORD2.are_equipotent_fun _ _).mpr ⟨f, hfun, hinj, hdom, rfl⟩
  rw [← CARD_1.th47, (CARD_1.th5 _ _).mp heq]
  exact CARD_1.th11 hrng

/-! ## Fraenkel countability schemes (sch_FraenCoun1–sch_FraenCoun3) -/

/-- CARD_4:sch FraenCoun1 — { F(n) : n ∈ NAT ∧ P(n) } is countable. -/
theorem sch_FraenCoun1 (F : TarskiSet.{u} → TarskiSet.{u}) (P : TarskiSet.{u} → Prop)
    (A : TarskiSet.{u})
    (hA : ∀ x, x ∈ A ↔ ∃ n, ORDINAL1.isNatural n ∧ x = F n ∧ P n) :
    CARD_3.isCountable A := by
  let f := VALUED_1.mkFun ORDINAL1.omega F
  have hfun : FUNCT_1.isFunction f := VALUED_1.mkFun_isFunction _ _
  have hdom : RELAT_1.dom f = ORDINAL1.omega := VALUED_1.mkFun_dom _ _
  have hrng : A ⊆ RELAT_1.rng f := by
    intro x hx
    obtain ⟨n, hn, rfl, _⟩ := (hA x).mp hx
    refine (FUNCT_1.def3 hfun.2).mpr ⟨n, hdom.symm ▸ hn, (VALUED_1.mkFun_apply hn).symm⟩
  exact countable_of_surj hfun hdom hrng th2

/-- CARD_4:sch FraenCoun2 — { F(n1, n2) : n1, n2 ∈ NAT ∧ P(n1, n2) } is countable. -/
theorem sch_FraenCoun2 (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop) (A : TarskiSet.{u})
    (hA : ∀ x, x ∈ A ↔ ∃ n1 n2, ORDINAL1.isNatural n1 ∧ ORDINAL1.isNatural n2 ∧ x = F n1 n2 ∧ P n1 n2) :
    CARD_3.isCountable A := by
  let f := VALUED_1.mkFun (ZFMISC_1.product ORDINAL1.omega ORDINAL1.omega) (fun z => F (XTUPLE_0.fst z) (XTUPLE_0.snd z))
  have hfun : FUNCT_1.isFunction f := VALUED_1.mkFun_isFunction _ _
  have hdom : RELAT_1.dom f = ZFMISC_1.product ORDINAL1.omega ORDINAL1.omega := VALUED_1.mkFun_dom _ _
  have hrng : A ⊆ RELAT_1.rng f := by
    intro x hx
    obtain ⟨n1, n2, hn1, hn2, rfl, _⟩ := (hA x).mp hx
    have hp : TARSKI.pair n1 n2 ∈ ZFMISC_1.product ORDINAL1.omega ORDINAL1.omega :=
      (ZFMISC_1.def2 _ _ _).mpr ⟨n1, n2, hn1, hn2, rfl⟩
    refine (FUNCT_1.def3 hfun.2).mpr ⟨TARSKI.pair n1 n2, hdom.symm ▸ hp, ?_⟩
    rw [VALUED_1.mkFun_apply hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact countable_of_surj hfun hdom hrng (th7 th2 th2)

/-- CARD_4:sch FraenCoun3 — { F(n1, n2, n3) : n1, n2, n3 ∈ NAT ∧ P(n1, n2, n3) } is countable. -/
theorem sch_FraenCoun3 (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop) (A : TarskiSet.{u})
    (hA : ∀ x, x ∈ A ↔ ∃ n1 n2 n3, ORDINAL1.isNatural n1 ∧ ORDINAL1.isNatural n2 ∧ ORDINAL1.isNatural n3 ∧
      x = F n1 n2 n3 ∧ P n1 n2 n3) :
    CARD_3.isCountable A := by
  let D3 := ZFMISC_1.product (ZFMISC_1.product ORDINAL1.omega ORDINAL1.omega) ORDINAL1.omega
  let f := VALUED_1.mkFun D3 (fun z => F (XTUPLE_0.fst (XTUPLE_0.fst z)) (XTUPLE_0.snd (XTUPLE_0.fst z)) (XTUPLE_0.snd z))
  have hfun : FUNCT_1.isFunction f := VALUED_1.mkFun_isFunction _ _
  have hdom : RELAT_1.dom f = D3 := VALUED_1.mkFun_dom _ _
  have hrng : A ⊆ RELAT_1.rng f := by
    intro x hx
    obtain ⟨n1, n2, n3, hn1, hn2, hn3, rfl, _⟩ := (hA x).mp hx
    have hp12 : TARSKI.pair n1 n2 ∈ ZFMISC_1.product ORDINAL1.omega ORDINAL1.omega :=
      (ZFMISC_1.def2 _ _ _).mpr ⟨n1, n2, hn1, hn2, rfl⟩
    have hp3 : TARSKI.pair (TARSKI.pair n1 n2) n3 ∈ D3 :=
      (ZFMISC_1.def2 _ _ _).mpr ⟨TARSKI.pair n1 n2, n3, hp12, hn3, rfl⟩
    refine (FUNCT_1.def3 hfun.2).mpr ⟨TARSKI.pair (TARSKI.pair n1 n2) n3, hdom.symm ▸ hp3, ?_⟩
    rw [VALUED_1.mkFun_apply hp3, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact countable_of_surj hfun hdom hrng (th7 (th7 th2 th2) th2)

/-! ## Hessenberg's Theorem and Cardinal Arithmetic Corollaries (Th15–Th24) -/

/-- CARD_4:15 (Th15) — Hessenberg's Theorem: for every infinite cardinal M, M * M = M. -/
theorem th15 {M : TarskiSet.{u}} (hM : CARD_1.isCardinal M) (hinf : ¬ FINSET_1.isFinite M) :
    CARD_2.cardMul M M = M := by
  have hωM : ORDINAL1.omega ⊆ M := omega_subset_infinite_card hM hinf
  -- Family S of partial bijections f ⊆ (M × M) × M with dom f = rng f × rng f and omega ⊆ rng f
  let P : TarskiSet.{u} → Prop := fun f =>
    FUNCT_1.isFunction f ∧ FUNCT_1.isOneToOne f ∧
    RELAT_1.dom f = ZFMISC_1.product (RELAT_1.rng f) (RELAT_1.rng f) ∧
    ORDINAL1.omega ⊆ RELAT_1.rng f
  let U := ZFMISC_1.bool (ZFMISC_1.product (ZFMISC_1.product M M) M)
  obtain ⟨S, hS⟩ := XBOOLE_0.sch_separation U P
  -- S is nonempty: witness f0 : omega × omega → omega from th6
  have hS_ne : S ≠ ∅ := by
    obtain ⟨f0, hf0fun, hf0inj, hf0dom, hf0rng⟩ :=
      (WELLORD2.are_equipotent_fun (ZFMISC_1.product (ORDINAL1.omega : TarskiSet.{u}) ORDINAL1.omega) ORDINAL1.omega).mp
        ((CARD_1.th5 (ZFMISC_1.product (ORDINAL1.omega : TarskiSet.{u}) ORDINAL1.omega) ORDINAL1.omega).mpr
          (by rw [CARD_1.th47]; exact th6))
    have hf0U : f0 ∈ U := by
      refine (ZFMISC_1.def1 _ _).mpr fun z hz => ?_
      obtain ⟨a, b, rfl⟩ := hf0fun.1 z hz
      have ha : a ∈ ZFMISC_1.product ORDINAL1.omega ORDINAL1.omega := hf0dom ▸ (RELAT_1.dom_iff _ a).mpr ⟨b, hz⟩
      have hb : b ∈ ORDINAL1.omega := hf0rng ▸ (RELAT_1.rng_iff _ b).mpr ⟨a, hz⟩
      exact (ZFMISC_1.def2 _ _ _).mpr ⟨a, b, ZFMISC_1.th96 hωM hωM a ha, hωM b hb, rfl⟩
    have hf0S : f0 ∈ S := (hS f0).mpr ⟨hf0U, hf0fun, hf0inj, by rw [hf0dom, hf0rng], by rw [hf0rng]⟩
    exact fun h0 => by rw [h0] at hf0S; exact (XBOOLE_0.empty_iff _).mp hf0S
  -- Every chain Z ⊆ S has upper bound ⋃ Z ∈ S (or f0 if Z = ∅)
  have hZorn : ∀ Z, Z ⊆ S → ORDINAL1.isCLinear Z → ∃ Y, Y ∈ S ∧ ∀ X1, X1 ∈ Z → X1 ⊆ Y := by
    intro Z hZS hZlin
    by_cases hZ0 : Z = ∅
    · obtain ⟨f0, hf0⟩ : ∃ f0, f0 ∈ S :=
        Classical.byContradiction fun h => hS_ne (eq_of_mem fun x => ⟨fun hx => (h ⟨x, hx⟩).elim, fun hx => ((XBOOLE_0.empty_iff _).mp hx).elim⟩)
      exact ⟨f0, hf0, fun X1 hX1 => by rw [hZ0] at hX1; exact ((XBOOLE_0.empty_iff _).mp hX1).elim⟩
    · let g := TARSKI.union Z
      have hgU : g ∈ U := by
        refine (ZFMISC_1.def1 _ _).mpr fun z hz => ?_
        obtain ⟨f, hzf, hfZ⟩ := (TARSKI.def4 _ _).mp hz
        exact (ZFMISC_1.def1 _ _).mp ((hS f).mp (hZS f hfZ)).1 z hzf
      have hgrel : RELAT_1.isRelation g := fun z hz => by
        obtain ⟨f, hzf, hfZ⟩ := (TARSKI.def4 _ _).mp hz
        exact ((hS f).mp (hZS f hfZ)).2.1.1 z hzf
      have hgfun : FUNCT_1.isFunction g := by
        refine ⟨hgrel, fun x y1 y2 h1 h2 => ?_⟩
        obtain ⟨f1, h1', hf1Z⟩ := (TARSKI.def4 _ _).mp h1
        obtain ⟨f2, h2', hf2Z⟩ := (TARSKI.def4 _ _).mp h2
        rcases hZlin f1 f2 hf1Z hf2Z with hsub | hsub
        · exact ((hS f2).mp (hZS f2 hf2Z)).2.1.2 x y1 y2 (hsub _ h1') h2'
        · exact ((hS f1).mp (hZS f1 hf1Z)).2.1.2 x y1 y2 h1' (hsub _ h2')
      have hginj : FUNCT_1.isOneToOne g := by
        refine (FUNCT_1.def4 g).mpr fun x1 x2 hx1 hx2 heq => ?_
        have h1 : TARSKI.pair x1 (FUNCT_1.apply g x1) ∈ g := (FUNCT_1.def2 (f := g) (x := x1)).1 hx1
        have h2 : TARSKI.pair x2 (FUNCT_1.apply g x2) ∈ g := (FUNCT_1.def2 (f := g) (x := x2)).1 hx2
        rw [heq] at h1
        obtain ⟨f1, h1', hf1Z⟩ := (TARSKI.def4 _ _).mp h1
        obtain ⟨f2, h2', hf2Z⟩ := (TARSKI.def4 _ _).mp h2
        rcases hZlin f1 f2 hf1Z hf2Z with hsub | hsub
        · have hf2 := ((hS f2).mp (hZS f2 hf2Z)).2
          have h1'' := hsub _ h1'
          have hd1 : x1 ∈ RELAT_1.dom f2 := (RELAT_1.dom_iff _ _).mpr ⟨_, h1''⟩
          have hd2 : x2 ∈ RELAT_1.dom f2 := (RELAT_1.dom_iff _ _).mpr ⟨_, h2'⟩
          have he1 : FUNCT_1.apply f2 x1 = FUNCT_1.apply g x2 :=
            hf2.1.2 x1 _ _ ((FUNCT_1.def2 (f := f2) (x := x1)).1 hd1) h1''
          have he2 : FUNCT_1.apply f2 x2 = FUNCT_1.apply g x2 :=
            hf2.1.2 x2 _ _ ((FUNCT_1.def2 (f := f2) (x := x2)).1 hd2) h2'
          exact (FUNCT_1.def4 f2).mp hf2.2.1 x1 x2 hd1 hd2 (he1.trans he2.symm)
        · have hf1 := ((hS f1).mp (hZS f1 hf1Z)).2
          have h2'' := hsub _ h2'
          have hd1 : x1 ∈ RELAT_1.dom f1 := (RELAT_1.dom_iff _ _).mpr ⟨_, h1'⟩
          have hd2 : x2 ∈ RELAT_1.dom f1 := (RELAT_1.dom_iff _ _).mpr ⟨_, h2''⟩
          have he1 : FUNCT_1.apply f1 x1 = FUNCT_1.apply g x2 :=
            hf1.1.2 x1 _ _ ((FUNCT_1.def2 (f := f1) (x := x1)).1 hd1) h1'
          have he2 : FUNCT_1.apply f1 x2 = FUNCT_1.apply g x2 :=
            hf1.1.2 x2 _ _ ((FUNCT_1.def2 (f := f1) (x := x2)).1 hd2) h2''
          exact (FUNCT_1.def4 f1).mp hf1.2.1 x1 x2 hd1 hd2 (he1.trans he2.symm)
      have hgdom : RELAT_1.dom g = ZFMISC_1.product (RELAT_1.rng g) (RELAT_1.rng g) := by
        refine eq_of_mem fun z => ⟨fun hz => ?_, fun hz => ?_⟩
        · obtain ⟨y, hy⟩ := (RELAT_1.dom_iff _ z).mp hz
          obtain ⟨f, hzf, hfZ⟩ := (TARSKI.def4 _ _).mp hy
          have hfp := ((hS f).mp (hZS f hfZ)).2
          have hzd : z ∈ ZFMISC_1.product (RELAT_1.rng f) (RELAT_1.rng f) :=
            hfp.2.2.1 ▸ (RELAT_1.dom_iff _ z).mpr ⟨y, hzf⟩
          have hrsub : RELAT_1.rng f ⊆ RELAT_1.rng g := fun w hw => by
            obtain ⟨u, hu⟩ := (RELAT_1.rng_iff _ w).mp hw
            exact (RELAT_1.rng_iff _ w).mpr ⟨u, (TARSKI.def4 _ _).mpr ⟨f, hu, hfZ⟩⟩
          exact ZFMISC_1.th96 hrsub hrsub z hzd
        · obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hz
          obtain ⟨u1, hu1⟩ := (RELAT_1.rng_iff _ a).mp ha
          obtain ⟨u2, hu2⟩ := (RELAT_1.rng_iff _ b).mp hb
          obtain ⟨f1, h1', hf1Z⟩ := (TARSKI.def4 _ _).mp hu1
          obtain ⟨f2, h2', hf2Z⟩ := (TARSKI.def4 _ _).mp hu2
          rcases hZlin f1 f2 hf1Z hf2Z with hsub | hsub
          · have hfp := ((hS f2).mp (hZS f2 hf2Z)).2
            have ha2 : a ∈ RELAT_1.rng f2 := (RELAT_1.rng_iff _ a).mpr ⟨u1, hsub _ h1'⟩
            have hb2 : b ∈ RELAT_1.rng f2 := (RELAT_1.rng_iff _ b).mpr ⟨u2, h2'⟩
            have hab : TARSKI.pair a b ∈ RELAT_1.dom f2 :=
              hfp.2.2.1.symm ▸ (ZFMISC_1.def2 _ _ _).mpr ⟨a, b, ha2, hb2, rfl⟩
            obtain ⟨y, hy⟩ := (RELAT_1.dom_iff _ _).mp hab
            exact (RELAT_1.dom_iff _ _).mpr ⟨y, (TARSKI.def4 _ _).mpr ⟨f2, hy, hf2Z⟩⟩
          · have hfp := ((hS f1).mp (hZS f1 hf1Z)).2
            have ha1 : a ∈ RELAT_1.rng f1 := (RELAT_1.rng_iff _ a).mpr ⟨u1, h1'⟩
            have hb1 : b ∈ RELAT_1.rng f1 := (RELAT_1.rng_iff _ b).mpr ⟨u2, hsub _ h2'⟩
            have hab : TARSKI.pair a b ∈ RELAT_1.dom f1 :=
              hfp.2.2.1.symm ▸ (ZFMISC_1.def2 _ _ _).mpr ⟨a, b, ha1, hb1, rfl⟩
            obtain ⟨y, hy⟩ := (RELAT_1.dom_iff _ _).mp hab
            exact (RELAT_1.dom_iff _ _).mpr ⟨y, (TARSKI.def4 _ _).mpr ⟨f1, hy, hf1Z⟩⟩
      have hgω : ORDINAL1.omega ⊆ RELAT_1.rng g := by
        obtain ⟨f, hfZ⟩ : ∃ f, f ∈ Z :=
          Classical.byContradiction fun h => hZ0 (eq_of_mem fun x => ⟨fun hx => (h ⟨x, hx⟩).elim, fun hx => ((XBOOLE_0.empty_iff _).mp hx).elim⟩)
        intro w hw
        have hwf : w ∈ RELAT_1.rng f := ((hS f).mp (hZS f hfZ)).2.2.2.2 w hw
        obtain ⟨u, hu⟩ := (RELAT_1.rng_iff _ w).mp hwf
        exact (RELAT_1.rng_iff _ w).mpr ⟨u, (TARSKI.def4 _ _).mpr ⟨f, hu, hfZ⟩⟩
      exact ⟨g, (hS g).mpr ⟨hgU, hgfun, hginj, hgdom, hgω⟩, fun f hfZ z hzf => (TARSKI.def4 _ _).mpr ⟨f, hzf, hfZ⟩⟩
  -- Apply Kuratowski-Zorn (ORDERS_1.th65) to obtain maximal f ∈ S
  obtain ⟨f, hfS, hfmax⟩ := ORDERS_1.th65 hS_ne hZorn
  have ⟨hfU, hffun, hfinj, hfdom, hfω⟩ := (hS f).mp hfS
  let A := RELAT_1.rng f
  have hAM : A ⊆ M := fun y hy => by
    obtain ⟨x, hx⟩ := (RELAT_1.rng_iff _ y).mp hy
    obtain ⟨a, b, _, hbM, heq⟩ := (ZFMISC_1.def2 _ _ _).mp ((ZFMISC_1.def1 _ _).mp hfU _ hx)
    have hpair := XTUPLE_0.th1 heq
    rw [hpair.2]; exact hbM
  have hAA : CARD_2.cardMul (CARD_1.card A) (CARD_1.card A) = CARD_1.card A := by
    rw [← card_cardMul_eq]
    exact (CARD_1.th5 _ _).mp ((WELLORD2.are_equipotent_fun _ _).mpr ⟨f, hffun, hfinj, hfdom, rfl⟩)
  have hcardA_le : CARD_1.card A ⊆ M := by
    rw [← CARD_1.card_of_cardinal hM]
    exact CARD_1.th11 hAM
  -- Show card A = M by contradiction (if card A ∈ M, extend f on a disjoint copy B ⊆ M \ A)
  have hcardA_eq : CARD_1.card A = M := by
    by_cases hAeq : CARD_1.card A = M
    · exact hAeq
    · exfalso
      have hlt : CARD_1.card A ∈ M :=
        ORDINAL1.th11 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal A)).1 (CARD_1.cardinal_isOrdinal hM) ⟨hcardA_le, hAeq⟩
      -- First, card A ⊆ card (M \ A); otherwise card (M \ A) ⊆ card A and M = card (A ∪ (M \ A)) ≤ card A + card A ≤ card A * card A = card A
      have hA_le_diff : CARD_1.card A ⊆ CARD_1.card (M \ A) := by
        rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal (M \ A))) (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal A)) with hlt' | hge'
        · exfalso
          have hsub' : CARD_1.card (M \ A) ⊆ CARD_1.card A :=
            ord_mem_subset (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal A)) hlt'
          have hM_eq : M = A ∪ (M \ A) := eq_of_mem fun x => by
            rw [XBOOLE_0.def3, XBOOLE_0.def5]
            exact ⟨fun hxM => if h : x ∈ A then Or.inl h else Or.inr ⟨hxM, h⟩,
                   fun h => h.elim (fun hA => hAM x hA) (fun hD => hD.1)⟩
          have hMle1 : M ⊆ CARD_2.cardAdd (CARD_1.card A) (CARD_1.card (M \ A)) := by
            conv => lhs; rw [← CARD_1.card_of_cardinal hM, hM_eq]
            exact CARD_2.th34 A (M \ A)
          have hMle2 : CARD_2.cardAdd (CARD_1.card A) (CARD_1.card (M \ A)) ⊆
              CARD_2.cardAdd (CARD_1.card A) (CARD_1.card A) :=
            cardAdd_mono (CARD_1.card_isCardinal A) (CARD_1.card_isCardinal A) (CARD_1.card_isCardinal (M \ A)) (CARD_1.card_isCardinal A) (fun _ hx => hx) hsub'
          have h2leA : (CARD_1.num2 : TarskiSet.{u}) ⊆ CARD_1.card A := by
            have hωA : ORDINAL1.omega ⊆ CARD_1.card A := by rw [← CARD_1.th47]; exact CARD_1.th11 hfω
            have h2nat : ORDINAL1.isNatural (CARD_1.num2 : TarskiSet.{u}) :=
              ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural zero_isNatural)
            exact fun z hz => hωA z (ord_mem_subset ORDINAL1.def11.1 h2nat z hz)
          have hMle3 : CARD_2.cardAdd (CARD_1.card A) (CARD_1.card A) ⊆ CARD_1.card A := by
            have h := cardMul_mono h2leA (fun (_ : TarskiSet.{u}) (hx : _ ∈ CARD_1.card A) => hx)
            rwa [CARD_2.th23 (CARD_1.card_isCardinal A), hAA] at h
          have hMleA : M ⊆ CARD_1.card A := fun z hz => hMle3 z (hMle2 z (hMle1 z hz))
          exact ord_irrefl (CARD_1.card A) (hMleA _ hlt)
        · exact hge'
      -- Since card A ⊆ card (M \ A), there is B ⊆ M \ A with B ≈ A
      obtain ⟨h_inj, h_fun, h_one, h_dom, h_rng⟩ :=
        (WELLORD2.are_equipotent_fun _ _).mp (CARD_1.def2 A)
      -- Simpler: use CARD_1.th11 / equipotence of card A with a subset of M \ A
      obtain ⟨j, hjfun, hjinj, hjdom, hjrng⟩ :=
        (WELLORD2.are_equipotent_fun _ _).mp (CARD_1.def2 (M \ A))
      -- j : M \ A → card (M \ A) is a bijection, and card A ⊆ card (M \ A)
      -- Let B = { x ∈ M \ A | j.x ∈ card A } ⊆ M \ A, so j|_B : B → card A is a bijection, hence B ≈ card A ≈ A!
      obtain ⟨B, hBmem⟩ := XBOOLE_0.sch_separation (M \ A) (fun x => FUNCT_1.apply j x ∈ CARD_1.card A)
      have hBM : B ⊆ M \ A := fun y hy => ((hBmem y).mp hy).1
      have hBdisj : XBOOLE_0.misses A B := eq_of_mem fun x =>
        ⟨fun hx => by
          have ⟨hxA, hxB⟩ := (XBOOLE_0.def4 _ _ _).mp hx
          exact (((XBOOLE_0.def5 _ _ _).mp (hBM x hxB)).2 hxA).elim,
         fun hx => ((XBOOLE_0.empty_iff _).mp hx).elim⟩
      have hBA : TARSKI.are_equipotent A B := by
        let jres := VALUED_1.mkFun B (fun x => FUNCT_1.apply j x)
        have hres_fun : FUNCT_1.isFunction jres := VALUED_1.mkFun_isFunction _ _
        have hres_dom : RELAT_1.dom jres = B := VALUED_1.mkFun_dom _ _
        have hres_inj : FUNCT_1.isOneToOne jres := (FUNCT_1.def4 jres).mpr fun x1 x2 hx1 hx2 heq => by
          rw [hres_dom] at hx1 hx2
          rw [VALUED_1.mkFun_apply hx1, VALUED_1.mkFun_apply hx2] at heq
          exact (FUNCT_1.def4 j).mp hjinj x1 x2 (hjdom.symm ▸ hBM x1 hx1) (hjdom.symm ▸ hBM x2 hx2) heq
        have hres_rng : RELAT_1.rng jres = CARD_1.card A := eq_of_mem fun y => by
          constructor
          · intro hy
            obtain ⟨x, hx, hxy⟩ := (FUNCT_1.def3 hres_fun.2).mp hy
            rw [hres_dom] at hx
            rw [hxy, VALUED_1.mkFun_apply hx]
            exact ((hBmem x).mp hx).2
          · intro hy
            have hy' : y ∈ RELAT_1.rng j := hjrng.symm ▸ hA_le_diff y hy
            obtain ⟨x, hx, hxy⟩ := (FUNCT_1.def3 hjfun.2).mp hy'
            rw [hjdom] at hx
            have hxB : x ∈ B := (hBmem x).mpr ⟨hx, hxy ▸ hy⟩
            exact (FUNCT_1.def3 hres_fun.2).mpr ⟨x, hres_dom.symm ▸ hxB, by rw [VALUED_1.mkFun_apply hxB, hxy]⟩
        have hBcardA : TARSKI.are_equipotent B (CARD_1.card A) :=
          (WELLORD2.are_equipotent_fun _ _).mpr ⟨jres, hres_fun, hres_inj, hres_dom, hres_rng⟩
        exact WELLORD2.th15 (CARD_1.def2 A) (WELLORD2.are_equipotent_symm hBcardA)
      have hcardB : CARD_1.card B = CARD_1.card A := ((CARD_1.th5 A B).mp hBA).symm
      -- Let C = (A × B) ∪ (B × A) ∪ (B × B); show card C = card B (hence C ≈ B)
      let C := (ZFMISC_1.product A B ∪ ZFMISC_1.product B A) ∪ ZFMISC_1.product B B
      have hcardC_le : CARD_1.card C ⊆ CARD_1.card B := by
        have h1 : CARD_1.card C ⊆ CARD_2.cardAdd (CARD_1.card (ZFMISC_1.product A B ∪ ZFMISC_1.product B A)) (CARD_1.card (ZFMISC_1.product B B)) :=
          CARD_2.th34 _ _
        have h2 : CARD_1.card (ZFMISC_1.product A B ∪ ZFMISC_1.product B A) ⊆
            CARD_2.cardAdd (CARD_1.card (ZFMISC_1.product A B)) (CARD_1.card (ZFMISC_1.product B A)) :=
          CARD_2.th34 _ _
        have hAB : CARD_1.card (ZFMISC_1.product A B) = CARD_1.card A := by rw [card_cardMul_eq, hcardB, hAA]
        have hBA' : CARD_1.card (ZFMISC_1.product B A) = CARD_1.card A := by rw [card_cardMul_eq, hcardB, hAA]
        have hBB : CARD_1.card (ZFMISC_1.product B B) = CARD_1.card A := by rw [card_cardMul_eq, hcardB, hAA]
        have h2A : CARD_2.cardAdd (CARD_1.card A) (CARD_1.card A) ⊆ CARD_1.card A := by
          have hωA : ORDINAL1.omega ⊆ CARD_1.card A := by rw [← CARD_1.th47]; exact CARD_1.th11 hfω
          have h2nat : ORDINAL1.isNatural (CARD_1.num2 : TarskiSet.{u}) :=
            ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural zero_isNatural)
          have h2leA : (CARD_1.num2 : TarskiSet.{u}) ⊆ CARD_1.card A :=
            fun z hz => hωA z (ord_mem_subset ORDINAL1.def11.1 h2nat z hz)
          have h := cardMul_mono h2leA (fun (_ : TarskiSet.{u}) (hx : _ ∈ CARD_1.card A) => hx)
          rwa [CARD_2.th23 (CARD_1.card_isCardinal A), hAA] at h
        rw [hAB, hBA'] at h2
        rw [hBB] at h1
        rw [hcardB]
        have hstep1 : CARD_1.card (ZFMISC_1.product A B ∪ ZFMISC_1.product B A) ⊆ CARD_1.card A :=
          fun z hz => h2A z (h2 z hz)
        have hstep2 := cardAdd_mono (CARD_1.card_isCardinal _) (CARD_1.card_isCardinal A) (CARD_1.card_isCardinal A) (CARD_1.card_isCardinal A) hstep1 (fun _ hx => hx)
        exact fun z hz => h2A z (hstep2 z (h1 z hz))
      have hcardB_le : CARD_1.card B ⊆ CARD_1.card C := by
        have hsub : ZFMISC_1.product B B ⊆ C := fun z hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inr hz)
        have hBB : CARD_1.card (ZFMISC_1.product B B) = CARD_1.card B := by rw [card_cardMul_eq, hcardB, hAA]
        rw [← hBB]; exact CARD_1.th11 hsub
      have hCB : TARSKI.are_equipotent C B :=
        (CARD_1.th5 C B).mpr (XBOOLE_0.def10.mpr ⟨hcardC_le, hcardB_le⟩)
      obtain ⟨g, hgfun, hginj, hgdom, hgrng⟩ := (WELLORD2.are_equipotent_fun C B).mp hCB
      -- Now f ∪ g ∈ S strictly extends f!
      let fg := f ∪ g
      have hdom_disj : XBOOLE_0.misses (RELAT_1.dom f) (RELAT_1.dom g) := by
        rw [hfdom, hgdom]
        refine eq_of_mem fun z => ⟨fun hz => ?_, fun hz => ((XBOOLE_0.empty_iff _).mp hz).elim⟩
        have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp hz
        obtain ⟨x, y, hxA, hyA, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp h1
        rcases (XBOOLE_0.def3 _ _ _).mp h2 with h12 | h3
        · rcases (XBOOLE_0.def3 _ _ _).mp h12 with h1' | h2'
          · obtain ⟨x', y', _, hyB, heq⟩ := (ZFMISC_1.def2 _ _ _).mp h1'
            have hy := (XTUPLE_0.th1 heq).2
            exact ((XBOOLE_0.empty_iff y).mp (hBdisj ▸ (XBOOLE_0.def4 A B y).mpr ⟨hyA, hy ▸ hyB⟩)).elim
          · obtain ⟨x', y', hxB, _, heq⟩ := (ZFMISC_1.def2 _ _ _).mp h2'
            have hx := (XTUPLE_0.th1 heq).1
            exact ((XBOOLE_0.empty_iff x).mp (hBdisj ▸ (XBOOLE_0.def4 A B x).mpr ⟨hxA, hx ▸ hxB⟩)).elim
        · obtain ⟨x', y', hxB, _, heq⟩ := (ZFMISC_1.def2 _ _ _).mp h3
          have hx := (XTUPLE_0.th1 heq).1
          exact ((XBOOLE_0.empty_iff x).mp (hBdisj ▸ (XBOOLE_0.def4 A B x).mpr ⟨hxA, hx ▸ hxB⟩)).elim
      have hfgU : fg ∈ U := by
        refine (ZFMISC_1.def1 _ _).mpr fun z hz => ?_
        rcases (XBOOLE_0.def3 _ _ _).mp hz with hzf | hzg
        · exact (ZFMISC_1.def1 _ _).mp hfU z hzf
        · obtain ⟨a, b, rfl⟩ := hgfun.1 z hzg
          have haC : a ∈ C := hgdom ▸ (RELAT_1.dom_iff _ a).mpr ⟨b, hzg⟩
          have hbB : b ∈ B := hgrng ▸ (RELAT_1.rng_iff _ b).mpr ⟨a, hzg⟩
          have hBM' : B ⊆ M := fun x hx => ((XBOOLE_0.def5 _ _ _).mp (hBM x hx)).1
          have haMM : a ∈ ZFMISC_1.product M M := by
            rcases (XBOOLE_0.def3 _ _ _).mp haC with h12 | h3
            · rcases (XBOOLE_0.def3 _ _ _).mp h12 with h1' | h2'
              · exact ZFMISC_1.th96 hAM hBM' a h1'
              · exact ZFMISC_1.th96 hBM' hAM a h2'
            · exact ZFMISC_1.th96 hBM' hBM' a h3
          exact (ZFMISC_1.def2 _ _ _).mpr ⟨a, b, haMM, hBM' b hbB, rfl⟩
      have hfgfun : FUNCT_1.isFunction fg := by
        refine ⟨fun z hz => (XBOOLE_0.def3 _ _ _).mp hz |>.elim (hffun.1 z) (hgfun.1 z), fun x y1 y2 h1 h2 => ?_⟩
        rcases (XBOOLE_0.def3 _ _ _).mp h1 with h1f | h1g <;> rcases (XBOOLE_0.def3 _ _ _).mp h2 with h2f | h2g
        · exact hffun.2 x y1 y2 h1f h2f
        · exact ((XBOOLE_0.empty_iff x).mp (hdom_disj ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨(RELAT_1.dom_iff _ _).mpr ⟨y1, h1f⟩, (RELAT_1.dom_iff _ _).mpr ⟨y2, h2g⟩⟩)).elim
        · exact ((XBOOLE_0.empty_iff x).mp (hdom_disj ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨(RELAT_1.dom_iff _ _).mpr ⟨y2, h2f⟩, (RELAT_1.dom_iff _ _).mpr ⟨y1, h1g⟩⟩)).elim
        · exact hgfun.2 x y1 y2 h1g h2g
      have hfginj : FUNCT_1.isOneToOne fg := by
        refine (FUNCT_1.def4 fg).mpr fun x1 x2 hx1 hx2 heq => ?_
        have h1 : TARSKI.pair x1 (FUNCT_1.apply fg x1) ∈ fg := (FUNCT_1.def2 (f := fg) (x := x1)).1 hx1
        have h2 : TARSKI.pair x2 (FUNCT_1.apply fg x2) ∈ fg := (FUNCT_1.def2 (f := fg) (x := x2)).1 hx2
        rw [heq] at h1
        rcases (XBOOLE_0.def3 _ _ _).mp h1 with h1f | h1g <;> rcases (XBOOLE_0.def3 _ _ _).mp h2 with h2f | h2g
        · have hd1 : x1 ∈ RELAT_1.dom f := (RELAT_1.dom_iff _ _).mpr ⟨_, h1f⟩
          have hd2 : x2 ∈ RELAT_1.dom f := (RELAT_1.dom_iff _ _).mpr ⟨_, h2f⟩
          exact (FUNCT_1.def4 f).mp hfinj x1 x2 hd1 hd2
            ((hffun.2 x1 _ _ ((FUNCT_1.def2 (f := f) (x := x1)).1 hd1) h1f).trans
             (hffun.2 x2 _ _ ((FUNCT_1.def2 (f := f) (x := x2)).1 hd2) h2f).symm)
        · exact ((XBOOLE_0.empty_iff _).mp (hBdisj ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨(RELAT_1.rng_iff _ _).mpr ⟨x1, h1f⟩, hgrng ▸ (RELAT_1.rng_iff _ _).mpr ⟨x2, h2g⟩⟩)).elim
        · exact ((XBOOLE_0.empty_iff _).mp (hBdisj ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨(RELAT_1.rng_iff _ _).mpr ⟨x2, h2f⟩, hgrng ▸ (RELAT_1.rng_iff _ _).mpr ⟨x1, h1g⟩⟩)).elim
        · have hd1 : x1 ∈ RELAT_1.dom g := (RELAT_1.dom_iff _ _).mpr ⟨_, h1g⟩
          have hd2 : x2 ∈ RELAT_1.dom g := (RELAT_1.dom_iff _ _).mpr ⟨_, h2g⟩
          exact (FUNCT_1.def4 g).mp hginj x1 x2 hd1 hd2
            ((hgfun.2 x1 _ _ ((FUNCT_1.def2 (f := g) (x := x1)).1 hd1) h1g).trans
             (hgfun.2 x2 _ _ ((FUNCT_1.def2 (f := g) (x := x2)).1 hd2) h2g).symm)
      have hfgrng : RELAT_1.rng fg = A ∪ B := by
        rw [RELAT_1.th12, hgrng]
      have hfgdom : RELAT_1.dom fg = ZFMISC_1.product (RELAT_1.rng fg) (RELAT_1.rng fg) := by
        rw [RELAT_1.th1, hfdom, hgdom, hfgrng]
        refine eq_of_mem fun z => ⟨fun hz => ?_, fun hz => ?_⟩
        · rcases (XBOOLE_0.def3 _ _ _).mp hz with hAA' | hC'
          · exact ZFMISC_1.th96 (fun _ h => (XBOOLE_0.def3 _ _ _).mpr (Or.inl h)) (fun _ h => (XBOOLE_0.def3 _ _ _).mpr (Or.inl h)) z hAA'
          · rcases (XBOOLE_0.def3 _ _ _).mp hC' with h12 | h3
            · rcases (XBOOLE_0.def3 _ _ _).mp h12 with h1' | h2'
              · exact ZFMISC_1.th96 (fun _ h => (XBOOLE_0.def3 _ _ _).mpr (Or.inl h)) (fun _ h => (XBOOLE_0.def3 _ _ _).mpr (Or.inr h)) z h1'
              · exact ZFMISC_1.th96 (fun _ h => (XBOOLE_0.def3 _ _ _).mpr (Or.inr h)) (fun _ h => (XBOOLE_0.def3 _ _ _).mpr (Or.inl h)) z h2'
            · exact ZFMISC_1.th96 (fun _ h => (XBOOLE_0.def3 _ _ _).mpr (Or.inr h)) (fun _ h => (XBOOLE_0.def3 _ _ _).mpr (Or.inr h)) z h3
        · obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hz
          rcases (XBOOLE_0.def3 _ _ _).mp hx with hxA | hxB <;> rcases (XBOOLE_0.def3 _ _ _).mp hy with hyA | hyB
          · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((ZFMISC_1.def2 _ _ _).mpr ⟨x, y, hxA, hyA, rfl⟩))
          · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def3 _ _ _).mpr (Or.inl ((ZFMISC_1.def2 _ _ _).mpr ⟨x, y, hxA, hyB, rfl⟩))))))
          · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((ZFMISC_1.def2 _ _ _).mpr ⟨x, y, hxB, hyA, rfl⟩))))))
          · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((ZFMISC_1.def2 _ _ _).mpr ⟨x, y, hxB, hyB, rfl⟩))))
      have hfgS : fg ∈ S := (hS fg).mpr ⟨hfgU, hfgfun, hfginj, hfgdom, fun w hw => by rw [hfgrng]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (hfω w hw))⟩
      have hfg_ne : fg ≠ f := by
        intro heq
        have hBne : B ≠ ∅ := fun h0 => by
          rw [h0, CARD_1.th27] at hcardB
          have h0in : (∅ : TarskiSet.{u}) ∈ A := hfω ∅ zero_isNatural
          have hne : CARD_1.card A ≠ ∅ := fun hc =>
            (XBOOLE_0.empty_iff _).mp ((card_eq_empty_iff A).mp hc ▸ h0in)
          exact hne hcardB.symm
        obtain ⟨b, hbB⟩ : ∃ b, b ∈ B :=
          Classical.byContradiction fun h => hBne (eq_of_mem fun x => ⟨fun hx => (h ⟨x, hx⟩).elim, fun hx => ((XBOOLE_0.empty_iff _).mp hx).elim⟩)
        have hbA : b ∈ A := by
          have : b ∈ RELAT_1.rng fg := by rw [hfgrng]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hbB)
          rwa [heq] at this
        exact (XBOOLE_0.empty_iff b).mp (hBdisj ▸ (XBOOLE_0.def4 A B b).mpr ⟨hbA, hbB⟩)
      exact hfmax fg hfgS hfg_ne (fun z hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inl hz))
  rw [← hcardA_eq, hAA]

/-- CARD_4:16 (Th16) — not M is finite & 0 in N & (N c= M or N in M) -> M*N = M & N*M = M. -/
theorem th16 {M N : TarskiSet.{u}} (hM : CARD_1.isCardinal M) (_hN : CARD_1.isCardinal N)
    (hinf : ¬ FINSET_1.isFinite M) (h0N : (∅ : TarskiSet.{u}) ∈ N)
    (hNM : N ⊆ M ∨ N ∈ M) :
    CARD_2.cardMul M N = M ∧ CARD_2.cardMul N M = M := by
  have hNsub : N ⊆ M := hNM.elim id (fun h => ord_mem_subset (CARD_1.cardinal_isOrdinal hM) h)
  have h1N : CARD_1.num1 ⊆ N := fun z hz => by
    have hz0 : z = ∅ := by
      have h1 : (CARD_1.num1 : TarskiSet.{u}) = TARSKI.singleton (∅ : TarskiSet.{u}) :=
        eq_of_mem fun x => by
          show x ∈ ORDINAL1.succ (∅ : TarskiSet.{u}) ↔ x ∈ TARSKI.singleton (∅ : TarskiSet.{u})
          rw [ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
          exact ⟨fun h => h.elim (fun h0 => ((XBOOLE_0.empty_iff _).mp h0).elim) id, Or.inr⟩
      rw [h1] at hz; exact (TARSKI.def1 _ _).mp hz
    rw [hz0]; exact h0N
  have hle : CARD_2.cardMul M N ⊆ M := by
    have h := cardMul_mono (K1 := M) (K2 := M) (M1 := N) (M2 := M) (fun _ hx => hx) hNsub
    rwa [th15 hM hinf] at h
  have hge : M ⊆ CARD_2.cardMul M N := by
    have h := cardMul_mono (K1 := M) (K2 := M) (M1 := CARD_1.num1) (M2 := N) (fun _ hx => hx) h1N
    rwa [CARD_2.th21 hM] at h
  have heq : CARD_2.cardMul M N = M := XBOOLE_0.def10.mpr ⟨hle, hge⟩
  exact ⟨heq, (cardMul_comm N M).trans heq⟩

/-- CARD_4:17 (Th17) — not M is finite & (N c= M or N in M) -> M*N c= M & N*M c= M. -/
theorem th17 {M N : TarskiSet.{u}} (hM : CARD_1.isCardinal M) (_hN : CARD_1.isCardinal N)
    (hinf : ¬ FINSET_1.isFinite M) (hNM : N ⊆ M ∨ N ∈ M) :
    CARD_2.cardMul M N ⊆ M ∧ CARD_2.cardMul N M ⊆ M := by
  have hNsub : N ⊆ M := hNM.elim id (fun h => ord_mem_subset (CARD_1.cardinal_isOrdinal hM) h)
  have hle : CARD_2.cardMul M N ⊆ M := by
    have h := cardMul_mono (K1 := M) (K2 := M) (M1 := N) (M2 := M) (fun _ hx => hx) hNsub
    rwa [th15 hM hinf] at h
  exact ⟨hle, (cardMul_comm N M) ▸ hle⟩

/-- CARD_4:18 — not X is finite -> [:X, X:], X are equipotent & card [:X, X:] = card X. -/
theorem th18 {X : TarskiSet.{u}} (hinf : ¬ FINSET_1.isFinite X) :
    TARSKI.are_equipotent (ZFMISC_1.product X X) X ∧
    CARD_1.card (ZFMISC_1.product X X) = CARD_1.card X := by
  have hcard_inf : ¬ FINSET_1.isFinite (CARD_1.card X) := fun hf =>
    hinf (finite_of_equipotent (WELLORD2.are_equipotent_symm (CARD_1.def2 X)) hf)
  have h := th15 (CARD_1.card_isCardinal X) hcard_inf
  rw [← card_cardMul_eq] at h
  exact ⟨(CARD_1.th5 _ _).mpr h, h⟩

/-- CARD_4:19 — not X is finite & Y is finite & Y <> {} -> [:X, Y:], X are equipotent & card [:X, Y:] = card X. -/
theorem th19 {X Y : TarskiSet.{u}} (hinf : ¬ FINSET_1.isFinite X)
    (hYfin : FINSET_1.isFinite Y) (hYne : Y ≠ ∅) :
    TARSKI.are_equipotent (ZFMISC_1.product X Y) X ∧
    CARD_1.card (ZFMISC_1.product X Y) = CARD_1.card X := by
  have hXinf : ¬ FINSET_1.isFinite (CARD_1.card X) := fun hf =>
    hinf (finite_of_equipotent (WELLORD2.are_equipotent_symm (CARD_1.def2 X)) hf)
  have hYcard_fin : FINSET_1.isFinite (CARD_1.card Y) :=
    finite_of_equipotent (CARD_1.def2 Y) hYfin
  have hYsub : CARD_1.card Y ⊆ CARD_1.card X := by
    rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal Y)) (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X)) with hlt | hge
    · exact ord_mem_subset (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X)) hlt
    · exact (hXinf (FINSET_1.subset_isFinite hge hYcard_fin)).elim
  have h0Y : (∅ : TarskiSet.{u}) ∈ CARD_1.card Y := by
    have hne : CARD_1.card Y ≠ ∅ := fun h0 => hYne ((card_eq_empty_iff Y).mp h0)
    rcases ord_lt_or_ge ORDINAL1.empty_isOrdinal (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal Y)) with h | h
    · exact h
    · exact (hne (XBOOLE_0.def10.mpr ⟨h, fun _ hx => ((XBOOLE_0.empty_iff _).mp hx).elim⟩)).elim
  have h := (th16 (CARD_1.card_isCardinal X) (CARD_1.card_isCardinal Y) hXinf h0Y (Or.inl hYsub)).1
  rw [← card_cardMul_eq] at h
  exact ⟨(CARD_1.th5 _ _).mpr h, h⟩

/-- CARD_4:20 — K in L & M in N -> K*M in L*N & M*K in L*N. -/
theorem th20 {K L M N : TarskiSet.{u}}
    (hK : CARD_1.isCardinal K) (hL : CARD_1.isCardinal L)
    (hM : CARD_1.isCardinal M) (hN : CARD_1.isCardinal N)
    (hKL : K ∈ L) (hMN : M ∈ N) :
    CARD_2.cardMul K M ∈ CARD_2.cardMul L N ∧ CARD_2.cardMul M K ∈ CARD_2.cardMul L N := by
  -- Either both L and N are finite (natural multiplication strictly monotonic),
  -- or at least one of L, N is infinite, in which case L * N = max(L, N) and K * M ≤ max(K, M) < max(L, N) (or finite).
  have h1 : CARD_2.cardMul K M ∈ CARD_2.cardMul L N := by
    by_cases hLfin : FINSET_1.isFinite L
    · by_cases hNfin : FINSET_1.isFinite N
      · -- All four are natural numbers!
        have hLnat : ORDINAL1.isNatural L := by
          obtain ⟨n, hn, heq⟩ := CARD_1.th43 hLfin
          have h := (CARD_1.th5 L n).mp heq
          rw [CARD_1.card_of_cardinal hL, CARD_1.card_of_cardinal (CARD_1.th37 hn)] at h
          rw [h]; exact hn
        have hNnat : ORDINAL1.isNatural N := by
          obtain ⟨n, hn, heq⟩ := CARD_1.th43 hNfin
          have h := (CARD_1.th5 N n).mp heq
          rw [CARD_1.card_of_cardinal hN, CARD_1.card_of_cardinal (CARD_1.th37 hn)] at h
          rw [h]; exact hn
        have hKnat : ORDINAL1.isNatural K := ord_mem_subset ORDINAL1.def11.1 hLnat K hKL
        have hMnat : ORDINAL1.isNatural M := ord_mem_subset ORDINAL1.def11.1 hNnat M hMN
        have hKM_eq : CARD_2.cardMul K M = K *ᶜ M := by
          have h := CARD_2.th39 hKnat hMnat
          rw [CARD_1.card_of_cardinal hK, CARD_1.card_of_cardinal hM,
              CARD_1.card_of_cardinal (CARD_1.th37 (NAT_1.mul_isNatural hKnat hMnat))] at h
          exact h.symm
        have hLN_eq : CARD_2.cardMul L N = L *ᶜ N := by
          have h := CARD_2.th39 hLnat hNnat
          rw [CARD_1.card_of_cardinal hL, CARD_1.card_of_cardinal hN,
              CARD_1.card_of_cardinal (CARD_1.th37 (NAT_1.mul_isNatural hLnat hNnat))] at h
          exact h.symm
        rw [hKM_eq, hLN_eq]
        have hKLlt : K <ᵉ L := (NAT_1.th41 hKnat hLnat).mp (by rwa [CARD_1.card_of_cardinal hK, CARD_1.card_of_cardinal hL])
        have hMNlt : M <ᵉ N := (NAT_1.th41 hMnat hNnat).mp (by rwa [CARD_1.card_of_cardinal hM, CARD_1.card_of_cardinal hN])
        have hNpos : (∅ : TarskiSet.{u}) <ᵉ N :=
          ⟨XXREAL_0.th2 (XXREAL_0.real_isExtReal (nat_isReal zero_isNatural))
              (XXREAL_0.real_isExtReal (nat_isReal hMnat)) (XXREAL_0.real_isExtReal (nat_isReal hNnat))
              (NAT_1.th2 hMnat) hMNlt.1,
           fun h0N => hMNlt.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal (nat_isReal hMnat))
              (XXREAL_0.real_isExtReal (nat_isReal hNnat)) hMNlt.1 (h0N ▸ NAT_1.th2 hMnat))⟩
        have hKM_le_KN : (K *ᶜ M) ≤ᵉ (K *ᶜ N) := by
          rw [XCMPLX_0.mul_comm (nat_isComplex hKnat) (nat_isComplex hMnat),
              XCMPLX_0.mul_comm (nat_isComplex hKnat) (nat_isComplex hNnat)]
          exact XREAL_1.th64 (nat_isReal hMnat) (nat_isReal hNnat) (nat_isReal hKnat) hMNlt.1 (NAT_1.th2 hKnat)
        have hKN_lt_LN : (K *ᶜ N) <ᵉ (L *ᶜ N) :=
          XREAL_1.th68 (nat_isReal hKnat) (nat_isReal hLnat) (nat_isReal hNnat) hNpos hKLlt
        have h1' : (K *ᶜ M) <ᵉ (L *ᶜ N) :=
          ⟨XXREAL_0.th2 (XXREAL_0.real_isExtReal (nat_isReal (NAT_1.mul_isNatural hKnat hMnat)))
              (XXREAL_0.real_isExtReal (nat_isReal (NAT_1.mul_isNatural hKnat hNnat)))
              (XXREAL_0.real_isExtReal (nat_isReal (NAT_1.mul_isNatural hLnat hNnat)))
              hKM_le_KN hKN_lt_LN.1,
           fun heq => hKN_lt_LN.2 (XXREAL_0.th1
              (XXREAL_0.real_isExtReal (nat_isReal (NAT_1.mul_isNatural hKnat hNnat)))
              (XXREAL_0.real_isExtReal (nat_isReal (NAT_1.mul_isNatural hLnat hNnat)))
              hKN_lt_LN.1 (heq ▸ hKM_le_KN))⟩
        have hres := (NAT_1.th41 (NAT_1.mul_isNatural hKnat hMnat) (NAT_1.mul_isNatural hLnat hNnat)).mpr h1'
        rwa [CARD_1.card_of_cardinal (CARD_1.th37 (NAT_1.mul_isNatural hKnat hMnat)),
             CARD_1.card_of_cardinal (CARD_1.th37 (NAT_1.mul_isNatural hLnat hNnat))] at hres
      · -- L finite, N infinite, L > 0 (since K ∈ L)
        have h0L : (∅ : TarskiSet.{u}) ∈ L := by
          rcases ord_lt_or_ge ORDINAL1.empty_isOrdinal (CARD_1.cardinal_isOrdinal hK) with h0K | hK0
          · exact ord_mem_subset (CARD_1.cardinal_isOrdinal hL) hKL ∅ h0K
          · have hKe : K = ∅ := XBOOLE_0.def10.mpr ⟨hK0, fun _ hx => ((XBOOLE_0.empty_iff _).mp hx).elim⟩
            rwa [← hKe]
        have hLNsub : L ⊆ N := by
          rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal hL) (CARD_1.cardinal_isOrdinal hN) with hlt | hge
          · exact ord_mem_subset (CARD_1.cardinal_isOrdinal hN) hlt
          · exact (hNfin (FINSET_1.subset_isFinite hge hLfin)).elim
        have hLN : CARD_2.cardMul L N = N := (th16 hN hL hNfin h0L (Or.inl hLNsub)).2
        rw [hLN]
        by_cases hMfin : FINSET_1.isFinite M
        · have hKMfin : FINSET_1.isFinite (CARD_2.cardMul K M) :=
            finite_of_equipotent (CARD_1.def2 _) (FINSET_1.product_isFinite (CARD_3.th92 hL hLfin (Or.inr hKL)) hMfin)
          rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)) (CARD_1.cardinal_isOrdinal hN) with hlt | hge
          · exact hlt
          · exact (hNfin (FINSET_1.subset_isFinite hge hKMfin)).elim
        · have hKM_le : K ⊆ M := by
            rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal hK) (CARD_1.cardinal_isOrdinal hM) with hlt | hge
            · exact ord_mem_subset (CARD_1.cardinal_isOrdinal hM) hlt
            · exact (hMfin (FINSET_1.subset_isFinite hge (CARD_3.th92 hL hLfin (Or.inr hKL)))).elim
          have hKM_sub : CARD_2.cardMul K M ⊆ M := (th17 hM hK hMfin (Or.inl hKM_le)).2
          rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)) (CARD_1.cardinal_isOrdinal hN) with hlt | hge
          · exact hlt
          · exact (ord_irrefl M (hKM_sub _ (hge _ hMN))).elim
    · -- L infinite
      have h0N : (∅ : TarskiSet.{u}) ∈ N := by
        rcases ord_lt_or_ge ORDINAL1.empty_isOrdinal (CARD_1.cardinal_isOrdinal hM) with h0M | hM0
        · exact ord_mem_subset (CARD_1.cardinal_isOrdinal hN) hMN ∅ h0M
        · have hMe : M = ∅ := XBOOLE_0.def10.mpr ⟨hM0, fun _ hx => ((XBOOLE_0.empty_iff _).mp hx).elim⟩
          rwa [← hMe]
      rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal hL) (CARD_1.cardinal_isOrdinal hN) with hLNlt | hNLle
      · -- L ∈ N, so N is also infinite and L * N = N
        have hNinf : ¬ FINSET_1.isFinite N := fun hf => hLfin (CARD_3.th92 hN hf (Or.inr hLNlt))
        have h0L : (∅ : TarskiSet.{u}) ∈ L := by
          rcases ord_lt_or_ge ORDINAL1.empty_isOrdinal (CARD_1.cardinal_isOrdinal hK) with h0K | hK0
          · exact ord_mem_subset (CARD_1.cardinal_isOrdinal hL) hKL ∅ h0K
          · have hKe : K = ∅ := XBOOLE_0.def10.mpr ⟨hK0, fun _ hx => ((XBOOLE_0.empty_iff _).mp hx).elim⟩
            rwa [← hKe]
        rw [(th16 hN hL hNinf h0L (Or.inr hLNlt)).2]
        -- Now show K * M ∈ N
        rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal hK) (CARD_1.cardinal_isOrdinal hM) with hKMlt | hMKle
        · -- K ∈ M ∈ N
          by_cases hMfin : FINSET_1.isFinite M
          · have hKMfin : FINSET_1.isFinite (CARD_2.cardMul K M) :=
              finite_of_equipotent (CARD_1.def2 _) (FINSET_1.product_isFinite (CARD_3.th92 hM hMfin (Or.inr hKMlt)) hMfin)
            rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)) (CARD_1.cardinal_isOrdinal hN) with h | h
            · exact h
            · exact (hNinf (FINSET_1.subset_isFinite h hKMfin)).elim
          · have hsub := (th17 hM hK hMfin (Or.inr hKMlt)).2
            rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)) (CARD_1.cardinal_isOrdinal hN) with h | h
            · exact h
            · exact (ord_irrefl M (hsub _ (h _ hMN))).elim
        · -- M ⊆ K ∈ L ∈ N
          have hKN : K ∈ N := ord_mem_subset (CARD_1.cardinal_isOrdinal hN) hLNlt K hKL
          by_cases hKfin : FINSET_1.isFinite K
          · have hKMfin : FINSET_1.isFinite (CARD_2.cardMul K M) :=
              finite_of_equipotent (CARD_1.def2 _) (FINSET_1.product_isFinite hKfin (FINSET_1.subset_isFinite hMKle hKfin))
            rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)) (CARD_1.cardinal_isOrdinal hN) with h | h
            · exact h
            · exact (hNinf (FINSET_1.subset_isFinite h hKMfin)).elim
          · have hsub := (th17 hK hM hKfin (Or.inl hMKle)).1
            rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)) (CARD_1.cardinal_isOrdinal hN) with h | h
            · exact h
            · exact (ord_irrefl K (hsub _ (h _ hKN))).elim
      · -- N ⊆ L, so L * N = L
        rw [(th16 hL hN hLfin h0N (Or.inl hNLle)).1]
        rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal hK) (CARD_1.cardinal_isOrdinal hM) with hKMlt | hMKle
        · have hML : M ∈ L := hNLle M hMN
          by_cases hMfin : FINSET_1.isFinite M
          · have hKMfin : FINSET_1.isFinite (CARD_2.cardMul K M) :=
              finite_of_equipotent (CARD_1.def2 _) (FINSET_1.product_isFinite (CARD_3.th92 hM hMfin (Or.inr hKMlt)) hMfin)
            rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)) (CARD_1.cardinal_isOrdinal hL) with h | h
            · exact h
            · exact (hLfin (FINSET_1.subset_isFinite h hKMfin)).elim
          · have hsub := (th17 hM hK hMfin (Or.inr hKMlt)).2
            rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)) (CARD_1.cardinal_isOrdinal hL) with h | h
            · exact h
            · exact (ord_irrefl M (hsub _ (h _ hML))).elim
        · by_cases hKfin : FINSET_1.isFinite K
          · have hKMfin : FINSET_1.isFinite (CARD_2.cardMul K M) :=
              finite_of_equipotent (CARD_1.def2 _) (FINSET_1.product_isFinite hKfin (FINSET_1.subset_isFinite hMKle hKfin))
            rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)) (CARD_1.cardinal_isOrdinal hL) with h | h
            · exact h
            · exact (hLfin (FINSET_1.subset_isFinite h hKMfin)).elim
          · have hsub := (th17 hK hM hKfin (Or.inl hMKle)).1
            rcases ord_lt_or_ge (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _)) (CARD_1.cardinal_isOrdinal hL) with h | h
            · exact h
            · exact (ord_irrefl K (hsub _ (h _ hKL))).elim
  exact ⟨h1, (cardMul_comm M K) ▸ h1⟩

/-- CARD_4:21 (Th21) — not X is finite -> card X = omega * card X. -/
theorem th21 {X : TarskiSet.{u}} (hinf : ¬ FINSET_1.isFinite X) :
    CARD_1.card X = CARD_2.cardMul ORDINAL1.omega (CARD_1.card X) := by
  have hXinf : ¬ FINSET_1.isFinite (CARD_1.card X) := fun hf =>
    hinf (finite_of_equipotent (WELLORD2.are_equipotent_symm (CARD_1.def2 X)) hf)
  have hωX := omega_subset_infinite_card (CARD_1.card_isCardinal X) hXinf
  exact ((th16 (CARD_1.card_isCardinal X) (CARD_1.th47 ▸ CARD_1.card_isCardinal ORDINAL1.omega)
    hXinf zero_isNatural (Or.inl hωX)).2).symm

/-- CARD_4:22 — X <> {} & X is finite & not Y is finite -> card Y * card X = card Y. -/
theorem th22 {X Y : TarskiSet.{u}} (hXne : X ≠ ∅) (hXfin : FINSET_1.isFinite X)
    (hYinf : ¬ FINSET_1.isFinite Y) :
    CARD_2.cardMul (CARD_1.card Y) (CARD_1.card X) = CARD_1.card Y := by
  rw [← card_cardMul_eq]
  exact (th19 hYinf hXfin hXne).2

/-- CARD_4:23 (Th23) — not D is finite & n <> 0 -> n-tuples_on D, D are equipotent & card (n-tuples_on D) = card D. -/
theorem th23 {D n : TarskiSet.{u}} (hinf : ¬ FINSET_1.isFinite D)
    (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅) :
    TARSKI.are_equipotent (FINSEQ_2.tuplesOn n D) D ∧
    CARD_1.card (FINSEQ_2.tuplesOn n D) = CARD_1.card D := by
  have hcard : CARD_1.card (FINSEQ_2.tuplesOn n D) = CARD_1.card D := by
    refine NAT_1.sch_NatInd (fun k => k ≠ ∅ → CARD_1.card (FINSEQ_2.tuplesOn k D) = CARD_1.card D) ?_ ?_ n hn hn0
    · intro h; exact (h rfl).elim
    · intro k hk ih _
      by_cases hk0 : k = ∅
      · subst hk0
        have h01 : (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one = FUNCT_3.one := by
          rw [XCMPLX_0.add_comm (nat_isComplex zero_isNatural) (nat_isComplex one_isNatural)]
          obtain ⟨r, s, hr, hs, h1eq⟩ := ARYTM_0.th9 (nat_isComplex one_isNatural)
          have h0R : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := (XREAL_0.def1 _).mp (nat_isReal zero_isNatural)
          rw [h1eq, XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs h0R h0R, ARYTM_0.th11 hr h0R rfl, ARYTM_0.th11 hs h0R rfl]
        rw [h01]; exact (th8 D).2
      · rw [← (th9 hk one_isNatural D).2, card_cardMul_eq, ih hk0, (th8 D).2, ← card_cardMul_eq]
        exact (th18 hinf).2
  exact ⟨(CARD_1.th5 _ _).mpr hcard, hcard⟩

/-- CARD_4:24 — not D is finite -> card D = card (D*). -/
theorem th24 {D : TarskiSet.{u}} (hinf : ¬ FINSET_1.isFinite D) :
    CARD_1.card D = CARD_1.card (FINSEQ_1.finSeqs D) := by
  -- Lower bound: D ≈ 1-tuples_on D ⊆ D*
  have hle1 : CARD_1.card D ⊆ CARD_1.card (FINSEQ_1.finSeqs D) := by
    rw [← (th8 D).2]
    refine CARD_1.th11 fun p hp => ?_
    exact (FINSEQ_1.def11 D p).mpr ((FINSEQ_2.mem_tuplesOn_iff FUNCT_3.one D p).mp hp).1
  -- Upper bound: D* = ⋃_{n ∈ ω} (n-tuples_on D), each of card ≤ card D, so card (D*) ≤ ω * card D = card D
  have hDne : D ≠ ∅ := fun h0 => hinf (h0 ▸ FINSET_1.empty_isFinite)
  have hle2 : CARD_1.card (FINSEQ_1.finSeqs D) ⊆ CARD_1.card D := by
    -- For each n ∈ ω, card (n-tuples_on D) ⊆ card D (for n=0: 1 ⊆ card D; for n≠0: = card D)
    have hsurj : ∀ n, ORDINAL1.isNatural n → ∃ g, FUNCT_1.isFunction g ∧ RELAT_1.dom g = D ∧ FINSEQ_2.tuplesOn n D ⊆ RELAT_1.rng g := by
      intro n hn
      by_cases hn0 : n = ∅
      · subst hn0
        let g := VALUED_1.mkFun D (fun _ => (∅ : TarskiSet.{u}))
        refine ⟨g, VALUED_1.mkFun_isFunction _ _, VALUED_1.mkFun_dom _ _, fun p hp => ?_⟩
        rw [FINSEQ_2.th94 D] at hp
        rw [(TARSKI.def1 _ _).mp hp]
        obtain ⟨d, hd⟩ : ∃ d, d ∈ D :=
          Classical.byContradiction fun h => hDne (eq_of_mem fun x => ⟨fun hx => (h ⟨x, hx⟩).elim, fun hx => ((XBOOLE_0.empty_iff _).mp hx).elim⟩)
        exact (FUNCT_1.def3 (VALUED_1.mkFun_isFunction D (fun _ => (∅ : TarskiSet.{u}))).2).mpr ⟨d, (VALUED_1.mkFun_dom _ _).symm ▸ hd, (VALUED_1.mkFun_apply (F := fun _ => (∅ : TarskiSet.{u})) hd).symm⟩
      · obtain ⟨g, hgfun, _, hgdom, hgrng⟩ := (WELLORD2.are_equipotent_fun D (FINSEQ_2.tuplesOn n D)).mp (WELLORD2.are_equipotent_symm (th23 hinf hn hn0).1)
        exact ⟨g, hgfun, hgdom, hgrng ▸ fun _ hx => hx⟩
    let F := VALUED_1.mkFun (ZFMISC_1.product ORDINAL1.omega D) (fun z =>
      if hn : ORDINAL1.isNatural (XTUPLE_0.fst z) then
        FUNCT_1.apply (Classical.choose (hsurj (XTUPLE_0.fst z) hn)) (XTUPLE_0.snd z)
      else ∅)
    have hFfun : FUNCT_1.isFunction F := VALUED_1.mkFun_isFunction _ _
    have hFdom : RELAT_1.dom F = ZFMISC_1.product ORDINAL1.omega D := VALUED_1.mkFun_dom _ _
    have hFrng : FINSEQ_1.finSeqs D ⊆ RELAT_1.rng F := by
      intro p hp
      have hpfs := (FINSEQ_1.def11 D p).mp hp
      have hn := FINSEQ_1.len_isNatural hpfs.1
      have hspec := Classical.choose_spec (hsurj (FINSEQ_1.len p) hn)
      have hpmem : p ∈ RELAT_1.rng (Classical.choose (hsurj (FINSEQ_1.len p) hn)) :=
        hspec.2.2 p ((FINSEQ_2.mem_tuplesOn_iff _ D p).mpr ⟨hpfs, rfl⟩)
      obtain ⟨d, hd, hgd⟩ := (FUNCT_1.def3 hspec.1.2).mp hpmem
      rw [hspec.2.1] at hd
      have hpair : TARSKI.pair (FINSEQ_1.len p) d ∈ ZFMISC_1.product ORDINAL1.omega D :=
        (ZFMISC_1.def2 _ _ _).mpr ⟨FINSEQ_1.len p, d, hn, hd, rfl⟩
      refine (FUNCT_1.def3 hFfun.2).mpr ⟨TARSKI.pair (FINSEQ_1.len p) d, hFdom.symm ▸ hpair, ?_⟩
      rw [VALUED_1.mkFun_apply hpair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, dite_eq_left hn]
      exact hgd
    have h1 := CARD_1.th11 hFrng
    have h2 := card_rng_le_dom hFfun
    rw [hFdom, card_cardMul_eq, CARD_1.th47, ← th21 hinf] at h2
    exact fun z hz => h2 z (h1 z hz)
  exact XBOOLE_0.def10.mpr ⟨hle1, hle2⟩

end CARD_4

end
