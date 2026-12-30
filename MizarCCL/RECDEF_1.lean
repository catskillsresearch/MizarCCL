module

public import MizarCCL.FINSEQ_1
public import MizarCCL.VALUED_0
public import MizarCCL.NAT_1
public import MizarCCL.XREAL_1
public import MizarCCL.PARTFUN1

/-
Translated from MML 4.181.1147 `RECDEF_1` (`vendor/mml/recdef_1.miz`).
Original Mizar article copyright (c) 1990-2012 Association of Mizar Users,
by Krzysztof Hryniewiecki.
See `doc/COPYING.*` and the notices in `vendor/mml/recdef_1.miz`.
-/

/-!
# `RECDEF_1` — Recursive Definitions

Translates MML 4.181.1147 `RECDEF_1` (`vendor/mml/recdef_1.miz`, index 77 of 368).

Covers:
- `lm1`: elements of a `FinSequence of D` at indices `1 ≤ n ≤ len p` lie in `D`
- Redefinition `redef_naturalValued_apply`: `p.n ∈ NAT` for natural-valued functions `p`
- All 18 schemes: `sch_RecEx`, `sch_RecExD`, `sch_FinRecEx`, `sch_FinRecExD`,
  `sch_SeqBinOpEx`, `sch_LambdaSeqBinOpEx`, `sch_FinRecUn`, `sch_FinRecUnD`,
  `sch_SeqBinOpUn`, `sch_LambdaSeqBinOpUn`, `sch_DefRec`, `sch_LambdaDefRec`,
  `sch_DefRecD`, `sch_LambdaDefRecD`, `sch_SeqBinOpDef`, `sch_LambdaSeqBinOpDef`,
  `sch_SeqExD`, `sch_FinRecExD2`.
-/

@[expose] public section

open TarskiSet TARSKI

namespace RECDEF_1

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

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

private theorem add_one_isNatural {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ORDINAL1.isNatural (n +ᶜ FUNCT_3.one) := by
  rw [← NAT_1.th38 hn]
  exact ORDINAL1.succ_isNatural hn

private theorem one_le_add_one {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    FUNCT_3.one ≤ᵉ k +ᶜ FUNCT_3.one := by
  rw [XCMPLX_0.add_comm (nat_isComplex hk) (nat_isComplex one_isNatural)]
  exact NAT_1.th11 one_isNatural hk

private theorem one_le_of_ne_zero {N : TarskiSet.{u}} (hN : ORDINAL1.isNatural N)
    (hne : N ≠ ∅) : FUNCT_3.one ≤ᵉ N := by
  rcases NAT_1.th6 hN with h0 | ⟨k, hk, rfl⟩
  · exact (hne h0).elim
  · exact one_le_add_one hk

private theorem add_one_le_iff_lt {n N : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hN : ORDINAL1.isNatural N) :
    n +ᶜ FUNCT_3.one ≤ᵉ N ↔ n <ᵉ N := by
  rcases NAT_1.th6 hN with rfl | ⟨k, hk, rfl⟩
  · constructor
    · intro hle
      have h10 : FUNCT_3.one ≤ᵉ (∅ : TarskiSet.{u}) :=
        XXREAL_0.th2 (nat_isExtReal one_isNatural) (nat_isExtReal (add_one_isNatural hn))
          (nat_isExtReal zero_isNatural) (one_le_add_one hn) hle
      exact (zero_lt_one.2 (XXREAL_0.th1 (nat_isExtReal zero_isNatural) (nat_isExtReal one_isNatural) zero_lt_one.1 h10)).elim
    · intro hlt
      exact (hlt.2 (XXREAL_0.th1 (nat_isExtReal hn) (nat_isExtReal zero_isNatural) hlt.1 (NAT_1.th2 hn))).elim
  · rw [NAT_1.th13 hn hk]
    exact (XREAL_1.th6 (nat_isReal hn) (nat_isReal hk) (nat_isReal one_isNatural)).symm

private theorem le_sub_one_iff_lt {n N : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hN : ORDINAL1.isNatural N) :
    n ≤ᵉ N -ᶜ FUNCT_3.one ↔ n <ᵉ N := by
  rw [← add_one_le_iff_lt hn hN]
  exact (XREAL_1.th19 (nat_isReal hn) (nat_isReal one_isNatural) (nat_isReal hN)).symm

private theorem nat_sub_one_add_one {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h1 : FUNCT_3.one ≤ᵉ n) :
    ORDINAL1.isNatural (n -ᶜ FUNCT_3.one) ∧ (n -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = n := by
  rcases NAT_1.th6 hn with rfl | ⟨k, hk, rfl⟩
  · exact (zero_lt_one.2 (XXREAL_0.th1 (nat_isExtReal zero_isNatural) (nat_isExtReal one_isNatural) zero_lt_one.1 h1)).elim
  · have hsub : (k +ᶜ FUNCT_3.one) -ᶜ FUNCT_3.one = k :=
      (XCMPLX_1.th26 (nat_isComplex hk) (nat_isComplex one_isNatural)).symm
    rw [hsub]
    exact ⟨hk, rfl⟩

private theorem apply_mem_rng {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hx : x ∈ RELAT_1.dom f) : FUNCT_1.apply f x ∈ RELAT_1.rng f :=
  (FUNCT_1.def3 hf.2).mpr ⟨x, hx, rfl⟩

private theorem rng_sub_of_relOf {f X Y : TarskiSet.{u}} (hf : RELSET_1.isRelationOf f X Y) :
    RELAT_1.rng f ⊆ Y := by
  intro y hy
  obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff f y).mp hy
  exact (ZFMISC_1.th87.mp (hf _ hxy)).2

private theorem eq_empty_of_len_zero {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hlen : FINSEQ_1.len p = ∅) : p = ∅ :=
  Classical.byContradiction fun hne => by
    have h1 : FUNCT_3.one ≤ᵉ FINSEQ_1.len p := (FINSEQ_1.th20 hp).mp hne
    rw [hlen] at h1
    exact zero_lt_one.2 (XXREAL_0.th1 (nat_isExtReal zero_isNatural) (nat_isExtReal one_isNatural) zero_lt_one.1 h1)

/-! ## `Lm1` and natural-valued function redefinition -/

/-- `RECDEF_1:lm 1` — For a `FinSequence of D` and `1 ≤ n ≤ len p`, `p.n ∈ D`. -/
theorem lm1 {D p n : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf D p)
    (hn : ORDINAL1.isNatural n) (h1 : FUNCT_3.one ≤ᵉ n) (hle : n ≤ᵉ FINSEQ_1.len p) :
    FUNCT_1.apply p n ∈ D := by
  have hmem : n ∈ FINSEQ_1.Seg (FINSEQ_1.len p) := (FINSEQ_1.th1 hn).mpr ⟨h1, hle⟩
  have hdom : n ∈ RELAT_1.dom p := (FINSEQ_1.def3 hp.1).symm ▸ hmem
  exact hp.2 (FUNCT_1.apply p n) (apply_mem_rng hp.1.1 hdom)

/-- `RECDEF_1` redefinition: for a natural-valued function `p` and any `n`, `p.n ∈ NAT`. -/
theorem redef_naturalValued_apply {p : TarskiSet.{u}} (hp : FUNCT_1.isFunction p)
    (hnat : VALUED_0.isNaturalValued p) (n : TarskiSet.{u}) :
    FUNCT_1.apply p n ∈ NUMBERS.NAT := by
  by_cases h : n ∈ RELAT_1.dom p
  · exact hnat (FUNCT_1.apply p n) (apply_mem_rng hp h)
  · rw [FUNCT_1.apply_of_not_mem h]
    exact nat_mem_omega zero_isNatural

/-! ## Recursive existence schemes on `NAT` (`RecEx`, `RecExD`) -/

/-- `RECDEF_1:sch 1` (`RecEx`) — Existence of a function on `NAT` defined by a recursive relation. -/
theorem sch_RecEx (A : TarskiSet.{u})
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hP : ∀ n, ORDINAL1.isNatural n → ∀ x, ∃ y, P n x y) :
    ∃ f : TarskiSet.{u}, FUNCT_1.isFunction f ∧ RELAT_1.dom f = NUMBERS.NAT ∧
      FUNCT_1.apply f (∅ : TarskiSet.{u}) = A ∧
      ∀ n, ORDINAL1.isNatural n → P n (FUNCT_1.apply f n) (FUNCT_1.apply f (n +ᶜ FUNCT_3.one)) := by
  classical
  let RecFun : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun n x =>
    if hn : ORDINAL1.isNatural n then Classical.choose (hP n hn x) else ∅
  obtain ⟨f, hfun, hdom, h0, hstep⟩ := NAT_1.sch_LambdaRecEx A RecFun
  refine ⟨f, hfun, hdom, h0, fun n hn => ?_⟩
  rw [hstep n hn]
  simp only [RecFun, dite_eq_left hn]
  exact Classical.choose_spec (hP n hn (FUNCT_1.apply f n))

/-- `RECDEF_1:sch 2` (`RecExD`) — Existence of a `Function of NAT, D` defined by a recursive relation. -/
theorem sch_RecExD {D A : TarskiSet.{u}} (hD : D ≠ ∅) (hA : A ∈ D)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hP : ∀ n, ORDINAL1.isNatural n → ∀ x, x ∈ D → ∃ y, y ∈ D ∧ P n x y) :
    ∃ f : TarskiSet.{u}, FUNCT_2.isFunctionOf f NUMBERS.NAT D ∧
      FUNCT_1.apply f (∅ : TarskiSet.{u}) = A ∧
      ∀ n, ORDINAL1.isNatural n → P n (FUNCT_1.apply f n) (FUNCT_1.apply f (n +ᶜ FUNCT_3.one)) := by
  classical
  let RecFun : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun n x =>
    if h : ORDINAL1.isNatural n ∧ x ∈ D then Classical.choose (hP n h.1 x h.2) else A
  have hRec : ∀ n x, ORDINAL1.isNatural n → x ∈ D → RecFun n x ∈ D := by
    intro n x hn hx
    simp only [RecFun, dite_eq_left (And.intro hn hx)]
    exact (Classical.choose_spec (hP n hn x hx)).1
  obtain ⟨f, hf, h0, hstep⟩ := NAT_1.sch_LambdaRecExD hD hA RecFun hRec
  have hdom : RELAT_1.dom f = NUMBERS.NAT := hf.2.1 hD
  refine ⟨f, hf, h0, fun n hn => ?_⟩
  have hfnD : FUNCT_1.apply f n ∈ D := by
    have hmem : n ∈ RELAT_1.dom f := hdom ▸ nat_mem_omega hn
    exact rng_sub_of_relOf hf.1.2 (FUNCT_1.apply f n) (apply_mem_rng hf.1.1 hmem)
  rw [hstep n hn]
  simp only [RecFun, dite_eq_left (And.intro hn hfnD)]
  exact (Classical.choose_spec (hP n hn (FUNCT_1.apply f n) hfnD)).2

/-! ## Finite recursive existence schemes (`FinRecEx`, `FinRecExD`) -/

/-- `RECDEF_1:sch 3` (`FinRecEx`) — Existence of a `FinSequence` of length `N` defined recursively. -/
theorem sch_FinRecEx (A : TarskiSet.{u}) {N : TarskiSet.{u}} (hN : ORDINAL1.isNatural N)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hP : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n <ᵉ N → ∀ x, ∃ y, P n x y) :
    ∃ p : TarskiSet.{u}, FINSEQ_1.isFinSequence p ∧ FINSEQ_1.len p = N ∧
      (FUNCT_1.apply p FUNCT_3.one = A ∨ N = ∅) ∧
      ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n <ᵉ N →
        P n (FUNCT_1.apply p n) (FUNCT_1.apply p (n +ᶜ FUNCT_3.one)) := by
  let Q : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop := fun k x y =>
    k +ᶜ FUNCT_3.one <ᵉ N → P (k +ᶜ FUNCT_3.one) x y
  have hQ : ∀ k, ORDINAL1.isNatural k → ∀ x, ∃ y, Q k x y := by
    intro k hk x
    by_cases hlt : k +ᶜ FUNCT_3.one <ᵉ N
    · obtain ⟨y, hy⟩ := hP (k +ᶜ FUNCT_3.one) (add_one_isNatural hk) (one_le_add_one hk) hlt x
      exact ⟨y, fun _ => hy⟩
    · exact ⟨∅, fun h => (hlt h).elim⟩
  obtain ⟨f, _hf, _hdomf, hf0, hfstep⟩ := sch_RecEx A Q hQ
  obtain ⟨p, hp, hlenp, hvalp⟩ := FINSEQ_1.sch_SeqLambda hN (fun i => FUNCT_1.apply f (i -ᶜ FUNCT_3.one))
  have hdomp : RELAT_1.dom p = FINSEQ_1.Seg N := hlenp ▸ (FINSEQ_1.def3 hp).symm
  refine ⟨p, hp, hlenp, ?_, ?_⟩
  · by_cases hN0 : N = ∅
    · exact Or.inr hN0
    · left
      have h1le : FUNCT_3.one ≤ᵉ N := one_le_of_ne_zero hN hN0
      have h1dom : FUNCT_3.one ∈ RELAT_1.dom p :=
        hdomp ▸ (FINSEQ_1.th1 one_isNatural).mpr ⟨XXREAL_0.le_refl (nat_isExtReal one_isNatural), h1le⟩
      rw [hvalp FUNCT_3.one h1dom,
          XCMPLX_1.th14 (nat_isComplex one_isNatural)]
      exact hf0
  · intro n hn h1n hnlt
    have ⟨hk, hkeq⟩ := nat_sub_one_add_one hn h1n
    have hnle : n ≤ᵉ N := hnlt.1
    have hn1le : n +ᶜ FUNCT_3.one ≤ᵉ N := (add_one_le_iff_lt hn hN).mpr hnlt
    have hndom : n ∈ RELAT_1.dom p := hdomp ▸ (FINSEQ_1.th1 hn).mpr ⟨h1n, hnle⟩
    have hn1dom : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom p :=
      hdomp ▸ (FINSEQ_1.th1 (add_one_isNatural hn)).mpr ⟨one_le_add_one hn, hn1le⟩
    rw [hvalp n hndom, hvalp (n +ᶜ FUNCT_3.one) hn1dom,
        ← XCMPLX_1.th26 (nat_isComplex hn) (nat_isComplex one_isNatural)]
    have hstep := hfstep (n -ᶜ FUNCT_3.one) hk
    dsimp only [Q] at hstep
    rw [hkeq] at hstep
    exact hstep hnlt

/-- `RECDEF_1:sch 4` (`FinRecExD`) — Existence of a `FinSequence of D` of length `N` defined recursively. -/
theorem sch_FinRecExD {D A N : TarskiSet.{u}} (hD : D ≠ ∅) (hA : A ∈ D) (hN : ORDINAL1.isNatural N)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hP : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n <ᵉ N → ∀ x, x ∈ D → ∃ y, y ∈ D ∧ P n x y) :
    ∃ p : TarskiSet.{u}, FINSEQ_1.isFinSequenceOf D p ∧ FINSEQ_1.len p = N ∧
      (FUNCT_1.apply p FUNCT_3.one = A ∨ N = ∅) ∧
      ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n <ᵉ N →
        P n (FUNCT_1.apply p n) (FUNCT_1.apply p (n +ᶜ FUNCT_3.one)) := by
  let Q : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop := fun k x y =>
    k +ᶜ FUNCT_3.one <ᵉ N → P (k +ᶜ FUNCT_3.one) x y
  have hQ : ∀ k, ORDINAL1.isNatural k → ∀ x, x ∈ D → ∃ y, y ∈ D ∧ Q k x y := by
    intro k hk x hx
    by_cases hlt : k +ᶜ FUNCT_3.one <ᵉ N
    · obtain ⟨y, hyD, hyP⟩ := hP (k +ᶜ FUNCT_3.one) (add_one_isNatural hk) (one_le_add_one hk) hlt x hx
      exact ⟨y, hyD, fun _ => hyP⟩
    · exact ⟨A, hA, fun h => (hlt h).elim⟩
  obtain ⟨f, hf, hf0, hfstep⟩ := sch_RecExD hD hA Q hQ
  have hdomf : RELAT_1.dom f = NUMBERS.NAT := hf.2.1 hD
  have hrngf : RELAT_1.rng f ⊆ D := rng_sub_of_relOf hf.1.2
  obtain ⟨p, hp, hlenp, hvalp⟩ := FINSEQ_1.sch_SeqLambda hN (fun i => FUNCT_1.apply f (i -ᶜ FUNCT_3.one))
  have hdomp : RELAT_1.dom p = FINSEQ_1.Seg N := hlenp ▸ (FINSEQ_1.def3 hp).symm
  have hpD : FINSEQ_1.isFinSequenceOf D p := by
    refine ⟨hp, fun y hy => ?_⟩
    obtain ⟨i, hid, rfl⟩ := (FUNCT_1.def3 hp.1.2).mp hy
    have hiSeg : i ∈ FINSEQ_1.Seg N := hdomp ▸ hid
    have hiNat : ORDINAL1.isNatural i := mem_omega_nat (FINSEQ_1.dom_subset_NAT hp i hid)
    have ⟨h1i, _⟩ := (FINSEQ_1.th1 hiNat).mp hiSeg
    have ⟨hk, _⟩ := nat_sub_one_add_one hiNat h1i
    rw [hvalp i hid]
    exact hrngf _ (apply_mem_rng hf.1.1 (hdomf ▸ nat_mem_omega hk))
  refine ⟨p, hpD, hlenp, ?_, ?_⟩
  · by_cases hN0 : N = ∅
    · exact Or.inr hN0
    · left
      have h1le : FUNCT_3.one ≤ᵉ N := one_le_of_ne_zero hN hN0
      have h1dom : FUNCT_3.one ∈ RELAT_1.dom p :=
        hdomp ▸ (FINSEQ_1.th1 one_isNatural).mpr ⟨XXREAL_0.le_refl (nat_isExtReal one_isNatural), h1le⟩
      rw [hvalp FUNCT_3.one h1dom,
          XCMPLX_1.th14 (nat_isComplex one_isNatural)]
      exact hf0
  · intro n hn h1n hnlt
    have ⟨hk, hkeq⟩ := nat_sub_one_add_one hn h1n
    have hnle : n ≤ᵉ N := hnlt.1
    have hn1le : n +ᶜ FUNCT_3.one ≤ᵉ N := (add_one_le_iff_lt hn hN).mpr hnlt
    have hndom : n ∈ RELAT_1.dom p := hdomp ▸ (FINSEQ_1.th1 hn).mpr ⟨h1n, hnle⟩
    have hn1dom : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom p :=
      hdomp ▸ (FINSEQ_1.th1 (add_one_isNatural hn)).mpr ⟨one_le_add_one hn, hn1le⟩
    rw [hvalp n hndom, hvalp (n +ᶜ FUNCT_3.one) hn1dom,
        ← XCMPLX_1.th26 (nat_isComplex hn) (nat_isComplex one_isNatural)]
    have hstep := hfstep (n -ᶜ FUNCT_3.one) hk
    dsimp only [Q] at hstep
    rw [hkeq] at hstep
    exact hstep hnlt

/-! ## Binary operation folding existence schemes (`SeqBinOpEx`, `LambdaSeqBinOpEx`) -/

/-- `RECDEF_1:sch 5` (`SeqBinOpEx`) — Existence of fold sequence over a `FinSequence`. -/
theorem sch_SeqBinOpEx {S : TarskiSet.{u}} (hS : FINSEQ_1.isFinSequence S)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hP : ∀ k, ORDINAL1.isNatural k → FUNCT_3.one ≤ᵉ k → k <ᵉ FINSEQ_1.len S →
      ∀ x, ∃ y, P (FUNCT_1.apply S (k +ᶜ FUNCT_3.one)) x y) :
    ∃ x, ∃ p, FINSEQ_1.isFinSequence p ∧
      x = FUNCT_1.apply p (FINSEQ_1.len p) ∧
      FINSEQ_1.len p = FINSEQ_1.len S ∧
      FUNCT_1.apply p FUNCT_3.one = FUNCT_1.apply S FUNCT_3.one ∧
      ∀ k, ORDINAL1.isNatural k → FUNCT_3.one ≤ᵉ k → k <ᵉ FINSEQ_1.len S →
        P (FUNCT_1.apply S (k +ᶜ FUNCT_3.one)) (FUNCT_1.apply p k) (FUNCT_1.apply p (k +ᶜ FUNCT_3.one)) := by
  have hN : ORDINAL1.isNatural (FINSEQ_1.len S) := FINSEQ_1.len_isNatural hS
  obtain ⟨p, hp, hlen, hp1, hstep⟩ :=
    sch_FinRecEx (FUNCT_1.apply S FUNCT_3.one) hN
      (fun k x y => P (FUNCT_1.apply S (k +ᶜ FUNCT_3.one)) x y) hP
  refine ⟨FUNCT_1.apply p (FINSEQ_1.len p), p, hp, rfl, hlen, ?_, hstep⟩
  rcases hp1 with h1 | h0
  · exact h1
  · have hS0 : S = ∅ := eq_empty_of_len_zero hS h0
    have hp0 : p = ∅ := eq_empty_of_len_zero hp (hlen.trans h0)
    rw [hp0, hS0]

/-- `RECDEF_1:sch 6` (`LambdaSeqBinOpEx`) — Functional fold existence over a `FinSequence`. -/
theorem sch_LambdaSeqBinOpEx {S : TarskiSet.{u}} (hS : FINSEQ_1.isFinSequence S)
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}) :
    ∃ x, ∃ p, FINSEQ_1.isFinSequence p ∧
      x = FUNCT_1.apply p (FINSEQ_1.len p) ∧
      FINSEQ_1.len p = FINSEQ_1.len S ∧
      FUNCT_1.apply p FUNCT_3.one = FUNCT_1.apply S FUNCT_3.one ∧
      ∀ k, ORDINAL1.isNatural k → FUNCT_3.one ≤ᵉ k → k <ᵉ FINSEQ_1.len S →
        FUNCT_1.apply p (k +ᶜ FUNCT_3.one) = F (FUNCT_1.apply S (k +ᶜ FUNCT_3.one)) (FUNCT_1.apply p k) :=
  sch_SeqBinOpEx hS (fun a b c => c = F a b) (fun _ _ _ _ x => ⟨F _ x, rfl⟩)

/-! ## Finite recursive uniqueness schemes (`FinRecUn`, `FinRecUnD`, `SeqBinOpUn`, `LambdaSeqBinOpUn`) -/

/-- `RECDEF_1:sch 7` (`FinRecUn`) — Uniqueness of a recursively specified `FinSequence`. -/
theorem sch_FinRecUn (A : TarskiSet.{u}) {N F G : TarskiSet.{u}}
    (hN : ORDINAL1.isNatural N)
    (hF : FINSEQ_1.isFinSequence F) (hG : FINSEQ_1.isFinSequence G)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (huniq : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n <ᵉ N →
      ∀ x y1 y2, P n x y1 → P n x y2 → y1 = y2)
    (hFlen : FINSEQ_1.len F = N)
    (hF1 : FUNCT_1.apply F FUNCT_3.one = A ∨ N = ∅)
    (hFP : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n <ᵉ N →
      P n (FUNCT_1.apply F n) (FUNCT_1.apply F (n +ᶜ FUNCT_3.one)))
    (hGlen : FINSEQ_1.len G = N)
    (hG1 : FUNCT_1.apply G FUNCT_3.one = A ∨ N = ∅)
    (hGP : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n <ᵉ N →
      P n (FUNCT_1.apply G n) (FUNCT_1.apply G (n +ᶜ FUNCT_3.one))) :
    F = G := by
  by_cases hN0 : N = ∅
  · exact (eq_empty_of_len_zero hF (hFlen.trans hN0)).trans (eq_empty_of_len_zero hG (hGlen.trans hN0)).symm
  · have hF1' : FUNCT_1.apply F FUNCT_3.one = A := hF1.resolve_right hN0
    have hG1' : FUNCT_1.apply G FUNCT_3.one = A := hG1.resolve_right hN0
    have heq : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n →
        (n ≤ᵉ N → FUNCT_1.apply F n = FUNCT_1.apply G n) := by
      intro n hn h1n
      exact NAT_1.sch_Indfrom1 (fun k => k ≤ᵉ N → FUNCT_1.apply F k = FUNCT_1.apply G k)
        (fun _ => hF1'.trans hG1'.symm)
        (fun k hk h1k ih hk1le => by
          have hklt : k <ᵉ N := (add_one_le_iff_lt hk hN).mp hk1le
          have hkle : k ≤ᵉ N := hklt.1
          have hFkGk := ih hkle
          exact huniq k hk h1k hklt (FUNCT_1.apply F k) _ _
            (hFP k hk h1k hklt) (hFkGk ▸ hGP k hk h1k hklt))
        n hn h1n
    exact FINSEQ_1.th14 hF hG (hFlen.trans hGlen.symm)
      (fun k hk h1k hkl => heq k hk h1k (hFlen ▸ hkl))

/-- `RECDEF_1:sch 8` (`FinRecUnD`) — Uniqueness of a recursively specified `FinSequence of D`. -/
theorem sch_FinRecUnD {D A N F G : TarskiSet.{u}}
    (_hD : D ≠ ∅) (_hA : A ∈ D) (hN : ORDINAL1.isNatural N)
    (hF : FINSEQ_1.isFinSequenceOf D F) (hG : FINSEQ_1.isFinSequenceOf D G)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (huniq : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n <ᵉ N →
      ∀ x y1 y2, x ∈ D → y1 ∈ D → y2 ∈ D → P n x y1 → P n x y2 → y1 = y2)
    (hFlen : FINSEQ_1.len F = N)
    (hF1 : FUNCT_1.apply F FUNCT_3.one = A ∨ N = ∅)
    (hFP : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n <ᵉ N →
      P n (FUNCT_1.apply F n) (FUNCT_1.apply F (n +ᶜ FUNCT_3.one)))
    (hGlen : FINSEQ_1.len G = N)
    (hG1 : FUNCT_1.apply G FUNCT_3.one = A ∨ N = ∅)
    (hGP : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n <ᵉ N →
      P n (FUNCT_1.apply G n) (FUNCT_1.apply G (n +ᶜ FUNCT_3.one))) :
    F = G := by
  by_cases hN0 : N = ∅
  · exact (eq_empty_of_len_zero hF.1 (hFlen.trans hN0)).trans (eq_empty_of_len_zero hG.1 (hGlen.trans hN0)).symm
  · have hF1' : FUNCT_1.apply F FUNCT_3.one = A := hF1.resolve_right hN0
    have hG1' : FUNCT_1.apply G FUNCT_3.one = A := hG1.resolve_right hN0
    have heq : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n →
        (n ≤ᵉ N → FUNCT_1.apply F n = FUNCT_1.apply G n) := by
      intro n hn h1n
      exact NAT_1.sch_Indfrom1 (fun k => k ≤ᵉ N → FUNCT_1.apply F k = FUNCT_1.apply G k)
        (fun _ => hF1'.trans hG1'.symm)
        (fun k hk h1k ih hk1le => by
          have hklt : k <ᵉ N := (add_one_le_iff_lt hk hN).mp hk1le
          have hkle : k ≤ᵉ N := hklt.1
          have hFkGk := ih hkle
          have hFkD : FUNCT_1.apply F k ∈ D := lm1 hF hk h1k (hFlen.symm ▸ hkle)
          have hFk1D : FUNCT_1.apply F (k +ᶜ FUNCT_3.one) ∈ D :=
            lm1 hF (add_one_isNatural hk) (one_le_add_one hk) (hFlen.symm ▸ hk1le)
          have hGk1D : FUNCT_1.apply G (k +ᶜ FUNCT_3.one) ∈ D :=
            lm1 hG (add_one_isNatural hk) (one_le_add_one hk) (hGlen.symm ▸ hk1le)
          exact huniq k hk h1k hklt _ _ _ hFkD hFk1D hGk1D
            (hFP k hk h1k hklt) (hFkGk ▸ hGP k hk h1k hklt))
        n hn h1n
    exact FINSEQ_1.th14 hF.1 hG.1 (hFlen.trans hGlen.symm)
      (fun k hk h1k hkl => heq k hk h1k (hFlen ▸ hkl))

/-- `RECDEF_1:sch 9` (`SeqBinOpUn`) — Uniqueness of fold value over a `FinSequence`. -/
theorem sch_SeqBinOpUn {S x y : TarskiSet.{u}} (hS : FINSEQ_1.isFinSequence S)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (huniq : ∀ k, ORDINAL1.isNatural k → FUNCT_3.one ≤ᵉ k → k <ᵉ FINSEQ_1.len S →
      ∀ a y1 y2 z, z = FUNCT_1.apply S (k +ᶜ FUNCT_3.one) → P z a y1 → P z a y2 → y1 = y2)
    (hx : ∃ p, FINSEQ_1.isFinSequence p ∧
      x = FUNCT_1.apply p (FINSEQ_1.len p) ∧
      FINSEQ_1.len p = FINSEQ_1.len S ∧
      FUNCT_1.apply p FUNCT_3.one = FUNCT_1.apply S FUNCT_3.one ∧
      ∀ k, ORDINAL1.isNatural k → FUNCT_3.one ≤ᵉ k → k <ᵉ FINSEQ_1.len S →
        P (FUNCT_1.apply S (k +ᶜ FUNCT_3.one)) (FUNCT_1.apply p k) (FUNCT_1.apply p (k +ᶜ FUNCT_3.one)))
    (hy : ∃ p, FINSEQ_1.isFinSequence p ∧
      y = FUNCT_1.apply p (FINSEQ_1.len p) ∧
      FINSEQ_1.len p = FINSEQ_1.len S ∧
      FUNCT_1.apply p FUNCT_3.one = FUNCT_1.apply S FUNCT_3.one ∧
      ∀ k, ORDINAL1.isNatural k → FUNCT_3.one ≤ᵉ k → k <ᵉ FINSEQ_1.len S →
        P (FUNCT_1.apply S (k +ᶜ FUNCT_3.one)) (FUNCT_1.apply p k) (FUNCT_1.apply p (k +ᶜ FUNCT_3.one))) :
    x = y := by
  obtain ⟨p1, hp1, rfl, hlen1, hp11, hstep1⟩ := hx
  obtain ⟨p2, hp2, rfl, hlen2, hp21, hstep2⟩ := hy
  have hp : p1 = p2 := sch_FinRecUn (FUNCT_1.apply S FUNCT_3.one) (FINSEQ_1.len_isNatural hS)
    hp1 hp2 (fun k a b => P (FUNCT_1.apply S (k +ᶜ FUNCT_3.one)) a b)
    (fun k hk h1k hklt a y1 y2 h1 h2 => huniq k hk h1k hklt a y1 y2 _ rfl h1 h2)
    hlen1 (Or.inl hp11) hstep1 hlen2 (Or.inl hp21) hstep2
  rw [hp]

/-- `RECDEF_1:sch 10` (`LambdaSeqBinOpUn`) — Uniqueness of functional fold value over a `FinSequence`. -/
theorem sch_LambdaSeqBinOpUn {S x y : TarskiSet.{u}} (hS : FINSEQ_1.isFinSequence S)
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hx : ∃ p, FINSEQ_1.isFinSequence p ∧
      x = FUNCT_1.apply p (FINSEQ_1.len p) ∧
      FINSEQ_1.len p = FINSEQ_1.len S ∧
      FUNCT_1.apply p FUNCT_3.one = FUNCT_1.apply S FUNCT_3.one ∧
      ∀ k, ORDINAL1.isNatural k → FUNCT_3.one ≤ᵉ k → k <ᵉ FINSEQ_1.len S →
        FUNCT_1.apply p (k +ᶜ FUNCT_3.one) = F (FUNCT_1.apply S (k +ᶜ FUNCT_3.one)) (FUNCT_1.apply p k))
    (hy : ∃ p, FINSEQ_1.isFinSequence p ∧
      y = FUNCT_1.apply p (FINSEQ_1.len p) ∧
      FINSEQ_1.len p = FINSEQ_1.len S ∧
      FUNCT_1.apply p FUNCT_3.one = FUNCT_1.apply S FUNCT_3.one ∧
      ∀ k, ORDINAL1.isNatural k → FUNCT_3.one ≤ᵉ k → k <ᵉ FINSEQ_1.len S →
        FUNCT_1.apply p (k +ᶜ FUNCT_3.one) = F (FUNCT_1.apply S (k +ᶜ FUNCT_3.one)) (FUNCT_1.apply p k)) :
    x = y :=
  sch_SeqBinOpUn hS (fun a b c => c = F a b)
    (fun _ _ _ _ _ _ _ _ _ h1 h2 => h1.trans h2.symm) hx hy

/-! ## Existence-and-uniqueness definition schemes (`DefRec`, `LambdaDefRec`, `DefRecD`, `LambdaDefRecD`, `SeqBinOpDef`, `LambdaSeqBinOpDef`) -/

/-- `RECDEF_1:sch 11` (`DefRec`) — Existence and uniqueness of `f.n` for recursive relation `P`. -/
theorem sch_DefRec (A : TarskiSet.{u}) {n : TarskiSet.{u}} (_hn : ORDINAL1.isNatural n)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hEx : ∀ k, ORDINAL1.isNatural k → ∀ x, ∃ y, P k x y)
    (hUniq : ∀ k, ORDINAL1.isNatural k → ∀ x y1 y2, P k x y1 → P k x y2 → y1 = y2) :
    (∃ y, ∃ f, FUNCT_1.isFunction f ∧ y = FUNCT_1.apply f n ∧ RELAT_1.dom f = NUMBERS.NAT ∧
      FUNCT_1.apply f ∅ = A ∧
      ∀ k, ORDINAL1.isNatural k → P k (FUNCT_1.apply f k) (FUNCT_1.apply f (k +ᶜ FUNCT_3.one))) ∧
    ∀ y1 y2,
      (∃ f, FUNCT_1.isFunction f ∧ y1 = FUNCT_1.apply f n ∧ RELAT_1.dom f = NUMBERS.NAT ∧
        FUNCT_1.apply f ∅ = A ∧
        ∀ k, ORDINAL1.isNatural k → P k (FUNCT_1.apply f k) (FUNCT_1.apply f (k +ᶜ FUNCT_3.one))) →
      (∃ f, FUNCT_1.isFunction f ∧ y2 = FUNCT_1.apply f n ∧ RELAT_1.dom f = NUMBERS.NAT ∧
        FUNCT_1.apply f ∅ = A ∧
        ∀ k, ORDINAL1.isNatural k → P k (FUNCT_1.apply f k) (FUNCT_1.apply f (k +ᶜ FUNCT_3.one))) →
      y1 = y2 := by
  constructor
  · obtain ⟨f, hf, hdom, h0, hstep⟩ := sch_RecEx A P hEx
    exact ⟨FUNCT_1.apply f n, f, hf, rfl, hdom, h0, hstep⟩
  · intro y1 y2 ⟨f1, hf1, hy1, hdom1, h01, hstep1⟩ ⟨f2, hf2, hy2, hdom2, h02, hstep2⟩
    have hf : f1 = f2 := NAT_1.sch_RecUn A P hf1 hf2
      hdom1 h01 hstep1 hdom2 h02 hstep2
      (fun k x a b hk h1 h2 => hUniq k hk x a b h1 h2)
    rw [hy1, hy2, hf]

/-- `RECDEF_1:sch 12` (`LambdaDefRec`) — Existence and uniqueness of `f.n` for functional recursion. -/
theorem sch_LambdaDefRec (A : TarskiSet.{u}) {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (RecFun : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}) :
    (∃ y, ∃ f, FUNCT_1.isFunction f ∧ y = FUNCT_1.apply f n ∧ RELAT_1.dom f = NUMBERS.NAT ∧
      FUNCT_1.apply f ∅ = A ∧
      ∀ k, ORDINAL1.isNatural k → FUNCT_1.apply f (k +ᶜ FUNCT_3.one) = RecFun k (FUNCT_1.apply f k)) ∧
    ∀ y1 y2,
      (∃ f, FUNCT_1.isFunction f ∧ y1 = FUNCT_1.apply f n ∧ RELAT_1.dom f = NUMBERS.NAT ∧
        FUNCT_1.apply f ∅ = A ∧
        ∀ k, ORDINAL1.isNatural k → FUNCT_1.apply f (k +ᶜ FUNCT_3.one) = RecFun k (FUNCT_1.apply f k)) →
      (∃ f, FUNCT_1.isFunction f ∧ y2 = FUNCT_1.apply f n ∧ RELAT_1.dom f = NUMBERS.NAT ∧
        FUNCT_1.apply f ∅ = A ∧
        ∀ k, ORDINAL1.isNatural k → FUNCT_1.apply f (k +ᶜ FUNCT_3.one) = RecFun k (FUNCT_1.apply f k)) →
      y1 = y2 :=
  sch_DefRec A hn (fun k x y => y = RecFun k x)
    (fun k _ x => ⟨RecFun k x, rfl⟩)
    (fun _ _ _ _ _ h1 h2 => h1.trans h2.symm)

/-- `RECDEF_1:sch 13` (`DefRecD`) — Existence and uniqueness of `f.n ∈ D` for recursive relation `P`. -/
theorem sch_DefRecD {D A n : TarskiSet.{u}} (hD : D ≠ ∅) (hA : A ∈ D) (hn : ORDINAL1.isNatural n)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hEx : ∀ k, ORDINAL1.isNatural k → ∀ x, x ∈ D → ∃ y, y ∈ D ∧ P k x y)
    (hUniq : ∀ k, ORDINAL1.isNatural k → ∀ x y1 y2, x ∈ D → y1 ∈ D → y2 ∈ D →
      P k x y1 → P k x y2 → y1 = y2) :
    (∃ y, y ∈ D ∧ ∃ f, FUNCT_2.isFunctionOf f NUMBERS.NAT D ∧ y = FUNCT_1.apply f n ∧
      FUNCT_1.apply f ∅ = A ∧
      ∀ k, ORDINAL1.isNatural k → P k (FUNCT_1.apply f k) (FUNCT_1.apply f (k +ᶜ FUNCT_3.one))) ∧
    ∀ y1 y2, y1 ∈ D → y2 ∈ D →
      (∃ f, FUNCT_2.isFunctionOf f NUMBERS.NAT D ∧ y1 = FUNCT_1.apply f n ∧
        FUNCT_1.apply f ∅ = A ∧
        ∀ k, ORDINAL1.isNatural k → P k (FUNCT_1.apply f k) (FUNCT_1.apply f (k +ᶜ FUNCT_3.one))) →
      (∃ f, FUNCT_2.isFunctionOf f NUMBERS.NAT D ∧ y2 = FUNCT_1.apply f n ∧
        FUNCT_1.apply f ∅ = A ∧
        ∀ k, ORDINAL1.isNatural k → P k (FUNCT_1.apply f k) (FUNCT_1.apply f (k +ᶜ FUNCT_3.one))) →
      y1 = y2 := by
  constructor
  · obtain ⟨f, hf, h0, hstep⟩ := sch_RecExD hD hA P hEx
    have hdom : RELAT_1.dom f = NUMBERS.NAT := hf.2.1 hD
    have hfnD : FUNCT_1.apply f n ∈ D :=
      rng_sub_of_relOf hf.1.2 _ (apply_mem_rng hf.1.1 (hdom ▸ nat_mem_omega hn))
    exact ⟨FUNCT_1.apply f n, hfnD, f, hf, rfl, h0, hstep⟩
  · intro y1 y2 _ _ ⟨f1, hf1, hy1, h01, hstep1⟩ ⟨f2, hf2, hy2, h02, hstep2⟩
    have hf : f1 = f2 := NAT_1.sch_RecUnD hD (A := A) P
      hf1 hf2 h01 hstep1 h02 hstep2
      (fun k x a b hk hx ha hb h1 h2 => hUniq k hk x a b hx ha hb h1 h2)
    rw [hy1, hy2, hf]

/-- `RECDEF_1:sch 14` (`LambdaDefRecD`) — Existence and uniqueness of `f.n ∈ D` for functional recursion. -/
theorem sch_LambdaDefRecD {D A n : TarskiSet.{u}} (hD : D ≠ ∅) (hA : A ∈ D) (hn : ORDINAL1.isNatural n)
    (RecFun : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hRec : ∀ k x, ORDINAL1.isNatural k → x ∈ D → RecFun k x ∈ D) :
    (∃ y, y ∈ D ∧ ∃ f, FUNCT_2.isFunctionOf f NUMBERS.NAT D ∧ y = FUNCT_1.apply f n ∧
      FUNCT_1.apply f ∅ = A ∧
      ∀ k, ORDINAL1.isNatural k → FUNCT_1.apply f (k +ᶜ FUNCT_3.one) = RecFun k (FUNCT_1.apply f k)) ∧
    ∀ y1 y2, y1 ∈ D → y2 ∈ D →
      (∃ f, FUNCT_2.isFunctionOf f NUMBERS.NAT D ∧ y1 = FUNCT_1.apply f n ∧
        FUNCT_1.apply f ∅ = A ∧
        ∀ k, ORDINAL1.isNatural k → FUNCT_1.apply f (k +ᶜ FUNCT_3.one) = RecFun k (FUNCT_1.apply f k)) →
      (∃ f, FUNCT_2.isFunctionOf f NUMBERS.NAT D ∧ y2 = FUNCT_1.apply f n ∧
        FUNCT_1.apply f ∅ = A ∧
        ∀ k, ORDINAL1.isNatural k → FUNCT_1.apply f (k +ᶜ FUNCT_3.one) = RecFun k (FUNCT_1.apply f k)) →
      y1 = y2 :=
  sch_DefRecD hD hA hn (fun k x y => y = RecFun k x)
    (fun k hk x hx => ⟨RecFun k x, hRec k x hk hx, rfl⟩)
    (fun _ _ _ _ _ _ _ _ h1 h2 => h1.trans h2.symm)

/-- `RECDEF_1:sch 15` (`SeqBinOpDef`) — Existence and uniqueness of fold over a `FinSequence`. -/
theorem sch_SeqBinOpDef {S : TarskiSet.{u}} (hS : FINSEQ_1.isFinSequence S)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hEx : ∀ k, ORDINAL1.isNatural k → FUNCT_3.one ≤ᵉ k → k <ᵉ FINSEQ_1.len S →
      ∀ y, ∃ z, P (FUNCT_1.apply S (k +ᶜ FUNCT_3.one)) y z)
    (hUniq : ∀ k, ORDINAL1.isNatural k → FUNCT_3.one ≤ᵉ k → k <ᵉ FINSEQ_1.len S →
      ∀ x y1 y2 z, z = FUNCT_1.apply S (k +ᶜ FUNCT_3.one) → P z x y1 → P z x y2 → y1 = y2) :
    (∃ x, ∃ p, FINSEQ_1.isFinSequence p ∧
      x = FUNCT_1.apply p (FINSEQ_1.len p) ∧
      FINSEQ_1.len p = FINSEQ_1.len S ∧
      FUNCT_1.apply p FUNCT_3.one = FUNCT_1.apply S FUNCT_3.one ∧
      ∀ k, ORDINAL1.isNatural k → FUNCT_3.one ≤ᵉ k → k <ᵉ FINSEQ_1.len S →
        P (FUNCT_1.apply S (k +ᶜ FUNCT_3.one)) (FUNCT_1.apply p k) (FUNCT_1.apply p (k +ᶜ FUNCT_3.one))) ∧
    ∀ x y,
      (∃ p, FINSEQ_1.isFinSequence p ∧
        x = FUNCT_1.apply p (FINSEQ_1.len p) ∧
        FINSEQ_1.len p = FINSEQ_1.len S ∧
        FUNCT_1.apply p FUNCT_3.one = FUNCT_1.apply S FUNCT_3.one ∧
        ∀ k, ORDINAL1.isNatural k → FUNCT_3.one ≤ᵉ k → k <ᵉ FINSEQ_1.len S →
          P (FUNCT_1.apply S (k +ᶜ FUNCT_3.one)) (FUNCT_1.apply p k) (FUNCT_1.apply p (k +ᶜ FUNCT_3.one))) →
      (∃ p, FINSEQ_1.isFinSequence p ∧
        y = FUNCT_1.apply p (FINSEQ_1.len p) ∧
        FINSEQ_1.len p = FINSEQ_1.len S ∧
        FUNCT_1.apply p FUNCT_3.one = FUNCT_1.apply S FUNCT_3.one ∧
        ∀ k, ORDINAL1.isNatural k → FUNCT_3.one ≤ᵉ k → k <ᵉ FINSEQ_1.len S →
          P (FUNCT_1.apply S (k +ᶜ FUNCT_3.one)) (FUNCT_1.apply p k) (FUNCT_1.apply p (k +ᶜ FUNCT_3.one))) →
      x = y :=
  ⟨sch_SeqBinOpEx hS P hEx, fun _ _ hx hy => sch_SeqBinOpUn hS P hUniq hx hy⟩

/-- `RECDEF_1:sch 16` (`LambdaSeqBinOpDef`) — Existence and uniqueness of functional fold over a `FinSequence`. -/
theorem sch_LambdaSeqBinOpDef {S : TarskiSet.{u}} (hS : FINSEQ_1.isFinSequence S)
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}) :
    (∃ x, ∃ p, FINSEQ_1.isFinSequence p ∧
      x = FUNCT_1.apply p (FINSEQ_1.len p) ∧
      FINSEQ_1.len p = FINSEQ_1.len S ∧
      FUNCT_1.apply p FUNCT_3.one = FUNCT_1.apply S FUNCT_3.one ∧
      ∀ k, ORDINAL1.isNatural k → FUNCT_3.one ≤ᵉ k → k <ᵉ FINSEQ_1.len S →
        FUNCT_1.apply p (k +ᶜ FUNCT_3.one) = F (FUNCT_1.apply S (k +ᶜ FUNCT_3.one)) (FUNCT_1.apply p k)) ∧
    ∀ x y,
      (∃ p, FINSEQ_1.isFinSequence p ∧
        x = FUNCT_1.apply p (FINSEQ_1.len p) ∧
        FINSEQ_1.len p = FINSEQ_1.len S ∧
        FUNCT_1.apply p FUNCT_3.one = FUNCT_1.apply S FUNCT_3.one ∧
        ∀ k, ORDINAL1.isNatural k → FUNCT_3.one ≤ᵉ k → k <ᵉ FINSEQ_1.len S →
          FUNCT_1.apply p (k +ᶜ FUNCT_3.one) = F (FUNCT_1.apply S (k +ᶜ FUNCT_3.one)) (FUNCT_1.apply p k)) →
      (∃ p, FINSEQ_1.isFinSequence p ∧
        y = FUNCT_1.apply p (FINSEQ_1.len p) ∧
        FINSEQ_1.len p = FINSEQ_1.len S ∧
        FUNCT_1.apply p FUNCT_3.one = FUNCT_1.apply S FUNCT_3.one ∧
        ∀ k, ORDINAL1.isNatural k → FUNCT_3.one ≤ᵉ k → k <ᵉ FINSEQ_1.len S →
          FUNCT_1.apply p (k +ᶜ FUNCT_3.one) = F (FUNCT_1.apply S (k +ᶜ FUNCT_3.one)) (FUNCT_1.apply p k)) →
      x = y :=
  ⟨sch_LambdaSeqBinOpEx hS F, fun _ _ hx hy => sch_LambdaSeqBinOpUn hS F hx hy⟩

/-! ## `SeqExD` and `FinRecExD2` (with `PARTFUN1.apply_at`, `p/.k`) -/

/-- `RECDEF_1:sch 17` (`SeqExD`) — Existence of a `FinSequence of D` with `P[k, p/.k]`. -/
theorem sch_SeqExD {D N : TarskiSet.{u}} (_hD : D ≠ ∅) (hN : ORDINAL1.isNatural N)
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hP : ∀ k, ORDINAL1.isNatural k → k ∈ FINSEQ_1.Seg N → ∃ x, x ∈ D ∧ P k x) :
    ∃ p : TarskiSet.{u}, FINSEQ_1.isFinSequenceOf D p ∧ RELAT_1.dom p = FINSEQ_1.Seg N ∧
      ∀ k, ORDINAL1.isNatural k → k ∈ FINSEQ_1.Seg N → P k (PARTFUN1.apply_at p k) := by
  obtain ⟨p, hp, hdom, hall⟩ := FINSEQ_1.sch_SeqDEx hN P (fun k hk =>
    hP k (mem_omega_nat (((FINSEQ_1.def1 N k).mp hk).1)) hk)
  exact ⟨p, hp, hdom, fun k _ hk => hall k hk⟩

/-- `RECDEF_1:sch 18` (`FinRecExD2`) — Existence of a `FinSequence of D` defined recursively using `p/.n` and `n ≤ N - 1`. -/
theorem sch_FinRecExD2 {D A N : TarskiSet.{u}} (hD : D ≠ ∅) (hA : A ∈ D) (hN : ORDINAL1.isNatural N)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hP : ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n ≤ᵉ N -ᶜ FUNCT_3.one →
      ∀ x, x ∈ D → ∃ y, y ∈ D ∧ P n x y) :
    ∃ p : TarskiSet.{u}, FINSEQ_1.isFinSequenceOf D p ∧ FINSEQ_1.len p = N ∧
      (PARTFUN1.apply_at p FUNCT_3.one = A ∨ N = ∅) ∧
      ∀ n, ORDINAL1.isNatural n → FUNCT_3.one ≤ᵉ n → n ≤ᵉ N -ᶜ FUNCT_3.one →
        P n (PARTFUN1.apply_at p n) (PARTFUN1.apply_at p (n +ᶜ FUNCT_3.one)) := by
  obtain ⟨p, hp, hlen, hp1, hstep⟩ := sch_FinRecExD hD hA hN P
    (fun n hn h1n hnlt => hP n hn h1n ((le_sub_one_iff_lt hn hN).mpr hnlt))
  exact ⟨p, hp, hlen, hp1, fun n hn h1n hle => hstep n hn h1n ((le_sub_one_iff_lt hn hN).mp hle)⟩

end RECDEF_1
