module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_4
public import MizarCCL.FUNCOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XXREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_3
public import MizarCCL.COMPLEX1
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.METRIC_1
public import MizarCCL.PCOMPS_1
public import MizarCCL.TOPMETR
public import MizarCCL.YELLOW_8
public import MizarCCL.SEQ_4

/-!
# FRECHET: First-countable, Sequential, and Fréchet Spaces

Full 1-to-1 translation of Mizar article `FRECHET` by Bartłomiej Skorulski (1998).
Formalizes:
- Local bases of open balls `Balls(x)` in metric spaces and first-countability (`Def1`, `Def2`, `Th11`, `Th20`),
- Function override / identity-constant map identities (`Th12`–`Th19`, auxiliary `Th35`),
- Sequence convergence, limit sets `Lim S`, Fréchet spaces, and sequential spaces (`Def3`–`Def7`, `Th22`–`Th26`),
- The quotient space `REAL?` (`REAL_Q`, `Def8`) collapsing `NAT` in `R^1` to a single point `REAL`,
  and the proof that `REAL?` is Fréchet (`Th33`) but not first-countable (`Th32`).
-/

@[expose] public section

namespace FRECHET

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun hx => XBOOLE_0.emptySet_empty ⟨x, hx⟩
private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) : ∃ x, x ∈ X :=
  Classical.byContradiction fun hno =>
    h (TARSKI.th1 fun x => ⟨fun hx => False.elim (hno ⟨x, hx⟩), fun hx => False.elim (not_mem_empty x hx)⟩)

private theorem zero_isNat : ORDINAL1.isNatural (∅ : TarskiSet.{u}) := ORDINAL1.empty_isNatural
private theorem one_isNat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply TARSKI.th1; intro x
    rw [ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    exact ⟨fun hx => Or.inr ((TARSKI.def1 ∅ x).mp hx),
      fun h => h.elim (fun h0 => False.elim (not_mem_empty x h0)) (fun heq => (TARSKI.def1 ∅ x).mpr heq)⟩
  rw [h1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural
private theorem nat_isReal {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) : XREAL_0.isReal k :=
  (XREAL_0.def1 k).mpr (NUMBERS.NAT_sub_REAL k ((ORDINAL1.def12 k).mp hk))
private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := nat_isReal zero_isNat
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := nat_isReal one_isNat
private theorem realC {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  XREAL_0.real_isComplex hx
private theorem realE {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  XREAL_0.real_isExtReal hx
private theorem zero_mem_REAL : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL :=
  NUMBERS.NAT_sub_REAL ∅ NUMBERS.zero_mem_NAT
private theorem add_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a +ᶜ ∅ = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs zero_mem_REAL zero_mem_REAL,
      ARYTM_0.th11 hr zero_mem_REAL rfl, ARYTM_0.th11 hs zero_mem_REAL rfl]
private theorem zero_add_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : ∅ +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (realC zero_isReal) ha, add_zero_c ha]
private theorem neg_zero_c : XCMPLX_0.neg (∅ : TarskiSet.{u}) = ∅ := by
  rw [XCMPLX_0.neg_real zero_mem_REAL, ARYTM_0.opp_zero]
private theorem mul_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a *ᶜ ∅ = ∅ := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  rw [XCMPLX_0.lm1, XCMPLX_0.mul_mkComplex hr hs zero_mem_REAL zero_mem_REAL,
      ARYTM_0.th12 hr zero_mem_REAL rfl, ARYTM_0.th12 hs zero_mem_REAL rfl,
      ARYTM_0.opp_zero, ARYTM_0.th11 zero_mem_REAL zero_mem_REAL rfl]
private theorem zero_mul_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : ∅ *ᶜ a = ∅ := by
  rw [XCMPLX_0.mul_comm (realC zero_isReal) ha, mul_zero_c ha]
private theorem zero_div_c {b : TarskiSet.{u}} (hb : XCMPLX_0.isComplex b) :
    (∅ : TarskiSet.{u}) /ᶜ b = ∅ := zero_mul_c (XCMPLX_0.inv_isComplex hb)
private theorem invimage_empty (f : TarskiSet.{u}) : RELAT_1.invimage f (∅ : TarskiSet.{u}) = ∅ := by
  apply TARSKI.th1; intro x; rw [RELAT_1.def14]
  exact ⟨fun ⟨_, _, h⟩ => False.elim (not_mem_empty _ h), fun h => False.elim (not_mem_empty x h)⟩
private theorem nat_add_one_le {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hab : a <ᵉ b) :
    (a +ᶜ FUNCT_3.one) ≤ᵉ b := by
  rcases XXREAL_0.le_connected (realE (nat_isReal (NAT_1.add_isNatural ha one_isNat))) (realE (nat_isReal hb)) with h | h
  · exact h
  · by_cases heq : b = a +ᶜ FUNCT_3.one
    · rw [heq]; exact XXREAL_0.le_refl (realE (nat_isReal (NAT_1.add_isNatural ha one_isNat)))
    · exfalso
      have hba : b ≤ᵉ a := (NAT_1.th13 hb ha).mp ⟨h, heq⟩
      exact hab.2 (XXREAL_0.th1 (realE (nat_isReal ha)) (realE (nat_isReal hb)) hab.1 hba)
private theorem lt_trans_e {a b c : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) (hc : XXREAL_0.isExtReal c)
    (hab : a <ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 ha hb hc hab.1 hbc.1, fun h => hab.2 (XXREAL_0.th1 ha hb hab.1 (h ▸ hbc.1))⟩
private theorem lt_of_le_of_lt_e {a b c : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) (hc : XXREAL_0.isExtReal c)
    (hab : a ≤ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 ha hb hc hab hbc.1, fun h => hbc.2 (XXREAL_0.th1 hb hc hbc.1 (h ▸ hab))⟩
private theorem lt_of_lt_of_le_e {a b c : TarskiSet.{u}}
    (ha : XXREAL_0.isExtReal a) (hb : XXREAL_0.isExtReal b) (hc : XXREAL_0.isExtReal c)
    (hab : a <ᵉ b) (hbc : b ≤ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 ha hb hc hab.1 hbc, fun h => hab.2 (XXREAL_0.th1 ha hb hab.1 (h ▸ hbc))⟩
private theorem isReal_of_between_e {a b y : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hy : XXREAL_0.isExtReal y)
    (hay : a ≤ᵉ y) (hyb : y ≤ᵉ b) : XREAL_0.isReal y := by
  rcases XXREAL_0.th14 hy with hyR | rfl | rfl
  · exact (XREAL_0.def1 y).mpr hyR
  · exact False.elim ((XXREAL_0.th9 ((XREAL_0.def1 b).mp hb)).2
      (XXREAL_0.th1 (realE hb) hy (XXREAL_0.th3 b) hyb))
  · exact False.elim ((XXREAL_0.th12 ((XREAL_0.def1 a).mp ha)).2
      (XXREAL_0.th1 hy (realE ha) (XXREAL_0.th5 a) hay))

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one : TarskiSet.{u}) := by
  refine ⟨NAT_1.th2 one_isNat, fun h0 => ?_⟩
  have hmem : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 ∅ ∅).mpr rfl
  exact not_mem_empty ∅ (h0.symm ▸ hmem)
private theorem two_isNat : ORDINAL1.isNatural (FUNCT_3.one +ᶜ FUNCT_3.one : TarskiSet.{u}) :=
  NAT_1.add_isNatural one_isNat one_isNat
private theorem four_isNat :
    ORDINAL1.isNatural ((FUNCT_3.one +ᶜ FUNCT_3.one) +ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) : TarskiSet.{u}) :=
  NAT_1.add_isNatural two_isNat two_isNat
noncomputable abbrev num4 : TarskiSet.{u} :=
  (FUNCT_3.one +ᶜ FUNCT_3.one) +ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one)
private theorem num4_isReal : XREAL_0.isReal (num4 : TarskiSet.{u}) := nat_isReal four_isNat
private theorem zero_lt_num4 : (∅ : TarskiSet.{u}) <ᵉ (num4 : TarskiSet.{u}) := by
  have h12 : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one +ᶜ FUNCT_3.one) :=
    lt_trans_e (realE zero_isReal) (realE one_isReal) (realE (nat_isReal two_isNat))
      zero_lt_one (XREAL_1.lm9 one_isReal one_isReal zero_lt_one)
  exact lt_trans_e (realE zero_isReal) (realE (nat_isReal two_isNat)) (realE num4_isReal)
    h12 (XREAL_1.lm9 (nat_isReal two_isNat) (nat_isReal two_isNat) h12)
private theorem quarter_isReal : XREAL_0.isReal (FUNCT_3.one /ᶜ num4 : TarskiSet.{u}) :=
  XREAL_0.div_isReal one_isReal num4_isReal
private theorem zero_lt_quarter : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one /ᶜ num4 : TarskiSet.{u}) := by
  have h0d : (∅ : TarskiSet.{u}) /ᶜ num4 = ∅ := zero_div_c (realC num4_isReal)
  rw [← h0d]
  exact XREAL_1.lm26 zero_isReal one_isReal num4_isReal zero_lt_num4 zero_lt_one

/-- Helper: `0 < a → 0 < b → a < b → 1/b < 1/a`. -/
private theorem inv_lt_inv {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b)
    (hab : a <ᵉ b) : (FUNCT_3.one /ᶜ b) <ᵉ (FUNCT_3.one /ᶜ a) := by
  have h1 : (FUNCT_3.one /ᶜ b) *ᶜ b = FUNCT_3.one :=
    XCMPLX_1.lm3 (realC one_isReal) (realC hb) (fun h => hb0.2 h.symm)
  have h2 : (FUNCT_3.one /ᶜ a) *ᶜ a = FUNCT_3.one :=
    XCMPLX_1.lm3 (realC one_isReal) (realC ha) (fun h => ha0.2 h.symm)
  have hba : (FUNCT_3.one /ᶜ b) *ᶜ a <ᵉ (FUNCT_3.one /ᶜ b) *ᶜ b := by
    have h0b : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one /ᶜ b) := by
      have h0d : (∅ : TarskiSet.{u}) /ᶜ b = ∅ := zero_div_c (realC hb)
      rw [← h0d]; exact XREAL_1.lm26 zero_isReal one_isReal hb hb0 zero_lt_one
    rw [XCMPLX_0.mul_comm (realC (XREAL_0.div_isReal one_isReal hb)) (realC ha),
        XCMPLX_0.mul_comm (realC (XREAL_0.div_isReal one_isReal hb)) (realC hb)]
    exact XREAL_1.lm13 ha hb (XREAL_0.div_isReal one_isReal hb) h0b hab
  have hba' : (FUNCT_3.one /ᶜ b) *ᶜ a <ᵉ (FUNCT_3.one /ᶜ a) *ᶜ a := by rw [h2]; rwa [h1] at hba
  have hdiv := XREAL_1.lm26 (XREAL_0.mul_isReal (XREAL_0.div_isReal one_isReal hb) ha)
    (XREAL_0.mul_isReal (XREAL_0.div_isReal one_isReal ha) ha) ha ha0 hba'
  rwa [← XCMPLX_1.lm9 (realC (XREAL_0.div_isReal one_isReal hb)) (realC ha) (fun h => ha0.2 h.symm),
       ← XCMPLX_1.lm9 (realC (XREAL_0.div_isReal one_isReal ha)) (realC ha) (fun h => ha0.2 h.symm)] at hdiv

/-- Helper: `XREAL_0.isReal r → r ≠ 0 → 1 / (1 / r) = r`. -/
private theorem inv_inv_real {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr0 : r ≠ ∅) :
    FUNCT_3.one /ᶜ (FUNCT_3.one /ᶜ r) = r := by
  have h1r := XREAL_0.div_isReal one_isReal hr
  have hne : FUNCT_3.one /ᶜ r ≠ ∅ := fun h => by
    have hm : (FUNCT_3.one /ᶜ r) *ᶜ r = FUNCT_3.one := XCMPLX_1.lm3 (realC one_isReal) (realC hr) hr0
    rw [h, zero_mul_c (realC hr)] at hm
    exact zero_lt_one.2 hm
  have hmul : (FUNCT_3.one /ᶜ (FUNCT_3.one /ᶜ r)) *ᶜ (FUNCT_3.one /ᶜ r) = r *ᶜ (FUNCT_3.one /ᶜ r) := by
    rw [XCMPLX_1.lm3 (realC one_isReal) (realC h1r) hne,
        XCMPLX_0.mul_comm (realC hr) (realC h1r),
        XCMPLX_1.lm3 (realC one_isReal) (realC hr) hr0]
  have hdiv : ((FUNCT_3.one /ᶜ (FUNCT_3.one /ᶜ r)) *ᶜ (FUNCT_3.one /ᶜ r)) /ᶜ (FUNCT_3.one /ᶜ r) =
      (r *ᶜ (FUNCT_3.one /ᶜ r)) /ᶜ (FUNCT_3.one /ᶜ r) := congrArg (fun z => z /ᶜ (FUNCT_3.one /ᶜ r)) hmul
  rwa [← XCMPLX_1.lm9 (realC (XREAL_0.div_isReal one_isReal h1r)) (realC h1r) hne,
       ← XCMPLX_1.lm9 (realC hr) (realC h1r) hne] at hdiv

/-- Helper: sequence of `T` is a `Function of NAT, T.carrier`. -/
abbrev isSequenceOf (S : TarskiSet.{u}) (T : STRUCT_0.OneSorted.{u}) : Prop :=
  FUNCT_2.isFunctionOf S NUMBERS.NAT T.carrier

/-- Mizar `FRECHET:Lm1` — for every `r > 0`, there exists `n ∈ NAT` with `1 / n < r ∧ 0 < n`. -/
theorem lm1 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr0 : (∅ : TarskiSet.{u}) <ᵉ r) :
    ∃ n, n ∈ NUMBERS.NAT ∧ (FUNCT_3.one /ᶜ n) <ᵉ r ∧ (∅ : TarskiSet.{u}) <ᵉ n := by
  have h1r := XREAL_0.div_isReal one_isReal hr
  have h1r0 : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one /ᶜ r) := by
    have h0d : (∅ : TarskiSet.{u}) /ᶜ r = ∅ := zero_div_c (realC hr)
    rw [← h0d]; exact XREAL_1.lm26 zero_isReal one_isReal hr hr0 zero_lt_one
  obtain ⟨n, hn, hlt⟩ := SEQ_4.th3 h1r
  have hnR := nat_isReal hn
  have hn0 : (∅ : TarskiSet.{u}) <ᵉ n :=
    lt_trans_e (realE zero_isReal) (realE h1r) (realE hnR) h1r0 hlt
  refine ⟨n, (ORDINAL1.def12 n).mp hn, ?_, hn0⟩
  have hinv := inv_lt_inv h1r hnR h1r0 hn0 hlt
  rwa [inv_inv_real hr (fun h => hr0.2 h.symm)] at hinv

/-- Mizar `FRECHET:1` — range of a sequence of `T` is a subset of `T`. -/
theorem th1 {T : STRUCT_0.OneSorted.{u}} (_hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {S : TarskiSet.{u}} (hS : isSequenceOf S T) :
    RELAT_1.rng S ⊆ T.carrier := by
  intro y hy
  obtain ⟨x, hxy⟩ := (XTUPLE_0.def5 S y).mp hy
  exact (ZFMISC_1.th87.mp (hS.1.2 _ hxy)).2

/-- Mizar `FRECHET:2` — if `rng S ⊆ T2.carrier` for a sequence `S` of `T1`, then `S` is a sequence of `T2`. -/
theorem th2 {T1 T2 : STRUCT_0.OneSorted.{u}} (_hT1ne : T1.carrier ≠ (∅ : TarskiSet.{u}))
    {S : TarskiSet.{u}} (hS : isSequenceOf S T1) (hrng : RELAT_1.rng S ⊆ T2.carrier) :
    isSequenceOf S T2 := by
  have hdom : RELAT_1.dom S = NUMBERS.NAT := hS.2.1 (fun h => by
    have : (∅ : TarskiSet.{u}) ∈ NUMBERS.NAT := NUMBERS.zero_mem_NAT
    have hT2ne : T2.carrier ≠ ∅ := fun h0 => by
      have h0d : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom S := hS.2.1 (fun h1 => _hT1ne h1) ▸ this
      obtain ⟨y, hy⟩ := (RELAT_1.dom_iff S ∅).mp h0d
      exact not_mem_empty y (h0 ▸ hrng y ((XTUPLE_0.def5 S y).mpr ⟨∅, hy⟩))
    exact _hT1ne h)
  have hT2ne : T2.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have h0d : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom S := hdom ▸ NUMBERS.zero_mem_NAT
    obtain ⟨y, hy⟩ := (RELAT_1.dom_iff S ∅).mp h0d
    exact not_mem_empty y (h0 ▸ hrng y ((XTUPLE_0.def5 S y).mpr ⟨∅, hy⟩))
  refine ⟨⟨hS.1.1, fun p hp => ?_⟩, fun _ => hdom, fun h0 => False.elim (hT2ne h0)⟩
  obtain ⟨x, y, rfl⟩ := hS.1.1.1 p hp
  exact ZFMISC_1.th87.mpr ⟨hdom ▸ (RELAT_1.dom_iff S x).mpr ⟨y, hp⟩,
    hrng y ((XTUPLE_0.def5 S y).mpr ⟨x, hp⟩)⟩

/-- Mizar `FRECHET:3` — every local basis at a point of a non-empty `TopSpace` is non-empty. -/
theorem th3 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (_hTne : T.carrier ≠ (∅ : TarskiSet.{u})) {x B : TarskiSet.{u}}
    (hx : x ∈ T.carrier) (hB : YELLOW_8.isBasisAt T x B) :
    B ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨V, hVB, _⟩ := YELLOW_8.th13 hB (TARSKI.subset_refl T.carrier) hx hT.1
  exact fun h0 => not_mem_empty V (h0 ▸ hVB)

/-- Registration: `Basis of x` is non-empty. -/
theorem basisAt_nonempty {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) {x B : TarskiSet.{u}}
    (hx : x ∈ T.carrier) (hB : YELLOW_8.isBasisAt T x B) :
    B ≠ (∅ : TarskiSet.{u}) := th3 hT hTne hx hB

/-- Mizar `FRECHET:Lm2` — `A is open ↔ [#]T \ A is closed`. -/
theorem lm2 {T : PRE_TOPC.TopStruct.{u}} {A : TarskiSet.{u}} (hA : A ⊆ T.carrier) :
    PRE_TOPC.isOpen T A ↔ PRE_TOPC.isClosed T (T.carrier \ A) := by
  change PRE_TOPC.isOpen T A ↔ PRE_TOPC.isOpen T (T.carrier \ (T.carrier \ A))
  have hcc : T.carrier \ (T.carrier \ A) = A := by
    apply TARSKI.th1; intro x
    rw [XBOOLE_0.def5, XBOOLE_0.def5]
    exact ⟨fun ⟨hxT, hnot⟩ => Classical.byContradiction fun h => hnot ⟨hxT, h⟩,
      fun hxA => ⟨hA x hxA, fun ⟨_, hn⟩ => hn hxA⟩⟩
  rw [hcc]

/-- Mizar `FRECHET:4` — `A is open ∧ B is closed → A \ B is open`. -/
theorem th4 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A B : TarskiSet.{u}} (hA : A ⊆ T.carrier) (_hB : B ⊆ T.carrier)
    (hAo : PRE_TOPC.isOpen T A) (hBc : PRE_TOPC.isClosed T B) :
    PRE_TOPC.isOpen T (A \ B) := by
  have heq : A \ B = A ∩ (T.carrier \ B) := by
    apply TARSKI.th1; intro x
    rw [XBOOLE_0.def5, XBOOLE_0.def4, XBOOLE_0.def5]
    exact ⟨fun ⟨hxA, hxB⟩ => ⟨hxA, hA x hxA, hxB⟩, fun ⟨hxA, _, hxB⟩ => ⟨hxA, hxB⟩⟩
  rw [heq]
  exact hT.2.2 A (T.carrier \ B) hA (fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1) hAo hBc

/-- Mizar `FRECHET:5` — characterization of `TopSpace` via closed sets. -/
theorem th5 {T : PRE_TOPC.TopStruct.{u}}
    (h0 : PRE_TOPC.isClosed T (∅ : TarskiSet.{u}))
    (hcar : PRE_TOPC.isClosed T T.carrier)
    (hun : ∀ A B, A ⊆ T.carrier → B ⊆ T.carrier →
      PRE_TOPC.isClosed T A → PRE_TOPC.isClosed T B → PRE_TOPC.isClosed T (A ∪ B))
    (hmeet : ∀ F, F ⊆ ZFMISC_1.bool T.carrier → TOPS_2.isClosedFamily T F →
      PRE_TOPC.isClosed T (SETFAM_1.meet F)) :
    PRE_TOPC.isTopSpace T := by
  refine ⟨?_, ?_, ?_⟩
  · have : T.carrier \ (∅ : TarskiSet.{u}) = T.carrier := by apply TARSKI.th1; intro x; rw [XBOOLE_0.def5]; exact ⟨fun h => h.1, fun h => ⟨h, not_mem_empty x⟩⟩
    exact this ▸ h0
  · intro G hG
    intro hGtop
    have hGsub : G ⊆ ZFMISC_1.bool T.carrier := hG
    by_cases hG0 : G = (∅ : TarskiSet.{u})
    · rw [hG0, ZFMISC_1.th2]
      have : T.carrier \ T.carrier = (∅ : TarskiSet.{u}) := XBOOLE_1.th37.mpr (TARSKI.subset_refl T.carrier)
      exact this ▸ hcar
    · let F := AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun C => ∃ A, A ∈ G ∧ C = T.carrier \ A)
      have hFsub : F ⊆ ZFMISC_1.bool T.carrier := fun C hC => ((AXIOMS.sep_iff _ _ C).mp hC).1
      have hFcl : TOPS_2.isClosedFamily T F := by
        intro C hCF
        obtain ⟨A, hAG, rfl⟩ := ((AXIOMS.sep_iff _ _ C).mp hCF).2
        have hAT : A ⊆ T.carrier := (ZFMISC_1.def1 T.carrier A).mp (hGsub A hAG)
        exact (lm2 hAT).mp (hGtop A hAG)
      have hFne : F ≠ (∅ : TarskiSet.{u}) := by
        obtain ⟨A, hAG⟩ := exists_mem_of_ne_empty hG0
        intro h0F
        have hm : T.carrier \ A ∈ F := (AXIOMS.sep_iff _ _ _).mpr
          ⟨(ZFMISC_1.def1 T.carrier _).mpr (fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1), A, hAG, rfl⟩
        exact not_mem_empty _ (h0F ▸ hm)
      have hUGsub : TARSKI.union G ⊆ T.carrier := by
        intro x hx; obtain ⟨A, hxA, hAG⟩ := (TARSKI.def4 G x).mp hx
        exact (ZFMISC_1.def1 T.carrier A).mp (hGsub A hAG) x hxA
      have hcompl : T.carrier \ TARSKI.union G = SETFAM_1.meet F := by
        apply TARSKI.th1; intro x
        rw [XBOOLE_0.def5, SETFAM_1.def1 hFne]
        constructor
        · rintro ⟨hxT, hxU⟩ C hCF
          obtain ⟨A, hAG, rfl⟩ := ((AXIOMS.sep_iff _ _ C).mp hCF).2
          exact (XBOOLE_0.def5 _ _ x).mpr ⟨hxT, fun hxA => hxU ((TARSKI.def4 G x).mpr ⟨A, hxA, hAG⟩)⟩
        · intro hall
          obtain ⟨A0, hA0G⟩ := exists_mem_of_ne_empty hG0
          have hC0 : T.carrier \ A0 ∈ F := (AXIOMS.sep_iff _ _ _).mpr
            ⟨(ZFMISC_1.def1 T.carrier _).mpr (fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1), A0, hA0G, rfl⟩
          have hxT : x ∈ T.carrier := ((XBOOLE_0.def5 _ _ x).mp (hall _ hC0)).1
          refine ⟨hxT, fun hxU => ?_⟩
          obtain ⟨A, hxA, hAG⟩ := (TARSKI.def4 G x).mp hxU
          have hCA : T.carrier \ A ∈ F := (AXIOMS.sep_iff _ _ _).mpr
            ⟨(ZFMISC_1.def1 T.carrier _).mpr (fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1), A, hAG, rfl⟩
          exact ((XBOOLE_0.def5 _ _ x).mp (hall _ hCA)).2 hxA
      exact (lm2 hUGsub).mpr (hcompl ▸ hmeet F hFsub hFcl)
  · intro A B hAT hBT hAo hBo
    have hABT : A ∩ B ⊆ T.carrier := fun x hx => hAT x ((XBOOLE_0.def4 A B x).mp hx).1
    have hdem : T.carrier \ (A ∩ B) = (T.carrier \ A) ∪ (T.carrier \ B) := by
      apply TARSKI.th1; intro x
      rw [XBOOLE_0.def5, XBOOLE_0.def4, XBOOLE_0.def3, XBOOLE_0.def5, XBOOLE_0.def5]
      constructor
      · rintro ⟨hxT, hnot⟩
        by_cases hxA : x ∈ A
        · exact Or.inr ⟨hxT, fun hxB => hnot ⟨hxA, hxB⟩⟩
        · exact Or.inl ⟨hxT, hxA⟩
      · rintro (⟨hxT, hxA⟩ | ⟨hxT, hxB⟩)
        · exact ⟨hxT, fun ⟨h, _⟩ => hxA h⟩
        · exact ⟨hxT, fun ⟨_, h⟩ => hxB h⟩
    exact (lm2 hABT).mpr (hdem ▸ hun (T.carrier \ A) (T.carrier \ B)
      (fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1)
      (fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1)
      ((lm2 hAT).mp hAo) ((lm2 hBT).mp hBo))

/-- Helper: `x ∈ f ⁻¹' A ↔ x ∈ dom f ∧ f.x ∈ A` for a function `f`. -/
private theorem invimage_iff {f A x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    x ∈ RELAT_1.invimage f A ↔ x ∈ RELAT_1.dom f ∧ FUNCT_1.apply f x ∈ A := by
  rw [RELAT_1.def14]
  constructor
  · rintro ⟨y, hxy, hyA⟩
    have hx : x ∈ RELAT_1.dom f := (RELAT_1.dom_iff f x).mpr ⟨y, hxy⟩
    exact ⟨hx, ((FUNCT_1.th1 hf.2).mp hxy).2 ▸ hyA⟩
  · rintro ⟨hx, hyA⟩
    exact ⟨FUNCT_1.apply f x, FUNCT_1.def2.1 hx, hyA⟩

/-- Mizar `FRECHET:6` — quotient-topology criterion: if `A closed ↔ f ⁻¹' A closed`, then `S` is a `TopSpace`. -/
theorem th6 {T S : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T.carrier S.carrier)
    (hiff : ∀ A, A ⊆ S.carrier → (PRE_TOPC.isClosed S A ↔ PRE_TOPC.isClosed T (RELAT_1.invimage f A))) :
    PRE_TOPC.isTopSpace S := by
  have hdom : RELAT_1.dom f = T.carrier := hf.2.1 (fun h => hSne h)
  have hinv_sub : ∀ A, RELAT_1.invimage f A ⊆ T.carrier := fun A x hx =>
    hdom ▸ ((invimage_iff hf.1.1).mp hx).1
  refine th5 ?_ ?_ ?_ ?_
  · rw [hiff ∅ XBOOLE_1.th2, invimage_empty f]
    change PRE_TOPC.isOpen T (T.carrier \ ∅)
    have h0e : T.carrier \ (∅ : TarskiSet.{u}) = T.carrier := by
      apply TARSKI.th1; intro x; rw [XBOOLE_0.def5]; exact ⟨fun h => h.1, fun h => ⟨h, not_mem_empty x⟩⟩
    rw [h0e]; exact hT.1
  · rw [hiff S.carrier (TARSKI.subset_refl S.carrier)]
    have heq : RELAT_1.invimage f S.carrier = T.carrier := by
      apply TARSKI.th1; intro x
      rw [invimage_iff hf.1.1, hdom]
      refine ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, ?_⟩⟩
      have hp := FUNCT_1.def2.1 (hdom.symm ▸ hx)
      exact (ZFMISC_1.th87.mp (hf.1.2 _ hp)).2
    rw [heq]
    change PRE_TOPC.isOpen T (T.carrier \ T.carrier)
    rw [XBOOLE_1.th37.mpr (TARSKI.subset_refl T.carrier)]
    exact PRE_TOPC.th1 hT
  · intro A B hA hB hAcl hBcl
    have hAB : A ∪ B ⊆ S.carrier := fun x hx =>
      ((XBOOLE_0.def3 A B x).mp hx).elim (hA x) (hB x)
    rw [hiff (A ∪ B) hAB]
    have hun : RELAT_1.invimage f (A ∪ B) = RELAT_1.invimage f A ∪ RELAT_1.invimage f B := by
      apply TARSKI.th1; intro x
      rw [invimage_iff hf.1.1, XBOOLE_0.def3, XBOOLE_0.def3, invimage_iff hf.1.1, invimage_iff hf.1.1]
      exact ⟨fun ⟨hd, h⟩ => h.elim (fun h1 => Or.inl ⟨hd, h1⟩) (fun h2 => Or.inr ⟨hd, h2⟩),
        fun h => h.elim (fun ⟨hd, h1⟩ => ⟨hd, Or.inl h1⟩) (fun ⟨hd, h2⟩ => ⟨hd, Or.inr h2⟩)⟩
    rw [hun]
    change PRE_TOPC.isOpen T (T.carrier \ (RELAT_1.invimage f A ∪ RELAT_1.invimage f B))
    have hdem : T.carrier \ (RELAT_1.invimage f A ∪ RELAT_1.invimage f B) =
        (T.carrier \ RELAT_1.invimage f A) ∩ (T.carrier \ RELAT_1.invimage f B) := by
      apply TARSKI.th1; intro x
      rw [XBOOLE_0.def5, XBOOLE_0.def3, XBOOLE_0.def4, XBOOLE_0.def5, XBOOLE_0.def5]
      exact ⟨fun ⟨hxT, hnot⟩ => ⟨⟨hxT, fun h => hnot (Or.inl h)⟩, ⟨hxT, fun h => hnot (Or.inr h)⟩⟩,
        fun ⟨⟨hxT, h1⟩, ⟨_, h2⟩⟩ => ⟨hxT, fun h => h.elim h1 h2⟩⟩
    rw [hdem]
    exact hT.2.2 _ _ (fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1)
      (fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1) ((hiff A hA).mp hAcl) ((hiff B hB).mp hBcl)
  · intro F hF hFcl
    by_cases hF0 : F = (∅ : TarskiSet.{u})
    · rw [hF0, SETFAM_1.def1_empty, hiff ∅ XBOOLE_1.th2, invimage_empty f]
      change PRE_TOPC.isOpen T (T.carrier \ ∅)
      have h0e : T.carrier \ (∅ : TarskiSet.{u}) = T.carrier := by
        apply TARSKI.th1; intro x; rw [XBOOLE_0.def5]; exact ⟨fun h => h.1, fun h => ⟨h, not_mem_empty x⟩⟩
      rw [h0e]; exact hT.1
    · have hmS : SETFAM_1.meet F ⊆ S.carrier := by
        obtain ⟨A0, hA0⟩ := exists_mem_of_ne_empty hF0
        intro x hx
        exact (ZFMISC_1.def1 S.carrier A0).mp (hF A0 hA0) x ((SETFAM_1.def1 hF0).mp hx A0 hA0)
      rw [hiff (SETFAM_1.meet F) hmS]
      let G := AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun B => ∃ A, A ∈ F ∧ B = RELAT_1.invimage f A)
      have hGsub : G ⊆ ZFMISC_1.bool T.carrier := fun B hB => ((AXIOMS.sep_iff _ _ B).mp hB).1
      have hGne : G ≠ (∅ : TarskiSet.{u}) := by
        obtain ⟨A0, hA0⟩ := exists_mem_of_ne_empty hF0
        intro h0G
        have hm : RELAT_1.invimage f A0 ∈ G := (AXIOMS.sep_iff _ _ _).mpr
          ⟨(ZFMISC_1.def1 T.carrier _).mpr (hinv_sub A0), A0, hA0, rfl⟩
        exact not_mem_empty _ (h0G ▸ hm)
      have hGcl : ∀ B, B ∈ G → PRE_TOPC.isClosed T B := by
        intro B hBG
        obtain ⟨A, hAF, rfl⟩ := ((AXIOMS.sep_iff _ _ B).mp hBG).2
        have hAS : A ⊆ S.carrier := (ZFMISC_1.def1 S.carrier A).mp (hF A hAF)
        exact (hiff A hAS).mp (hFcl A hAF)
      have heq : RELAT_1.invimage f (SETFAM_1.meet F) = SETFAM_1.meet G := by
        apply TARSKI.th1; intro x
        rw [invimage_iff hf.1.1, SETFAM_1.def1 hF0, SETFAM_1.def1 hGne]
        constructor
        · rintro ⟨hd, hall⟩ B hBG
          obtain ⟨A, hAF, rfl⟩ := ((AXIOMS.sep_iff _ _ B).mp hBG).2
          exact (invimage_iff hf.1.1).mpr ⟨hd, hall A hAF⟩
        · intro hall
          obtain ⟨A0, hA0⟩ := exists_mem_of_ne_empty hF0
          have hB0 : RELAT_1.invimage f A0 ∈ G := (AXIOMS.sep_iff _ _ _).mpr
            ⟨(ZFMISC_1.def1 T.carrier _).mpr (hinv_sub A0), A0, hA0, rfl⟩
          have hd : x ∈ RELAT_1.dom f := ((invimage_iff hf.1.1).mp (hall _ hB0)).1
          refine ⟨hd, fun A hAF => ?_⟩
          have hBA : RELAT_1.invimage f A ∈ G := (AXIOMS.sep_iff _ _ _).mpr
            ⟨(ZFMISC_1.def1 T.carrier _).mpr (hinv_sub A), A, hAF, rfl⟩
          exact ((invimage_iff hf.1.1).mp (hall _ hBA)).2
      rw [heq]
      exact PRE_TOPC.th14 hT hGsub hGcl

/-- Helper: `cabs (x - y) < r ↔ x - r < y ∧ y < x + r` for real `x, y, r`. -/
private theorem cabs_sub_lt_iff {x y r : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) (hr : XREAL_0.isReal r) :
    COMPLEX1.cabs (x -ᶜ y) <ᵉ r ↔ (x -ᶜ r) <ᵉ y ∧ y <ᵉ (x +ᶜ r) := by
  have hxy := XREAL_0.sub_isReal hx hy
  have hyx := XREAL_0.sub_isReal hy hx
  have hxr := XREAL_0.sub_isReal hx hr
  have hxpr := XREAL_0.add_isReal hx hr
  have hneg : XCMPLX_0.neg (x -ᶜ y) = y -ᶜ x := by
    have h1 := XCMPLX_1.th142 (realC hx) (realC hy)
    exact h1
  have habs : COMPLEX1.cabs (x -ᶜ y) = x -ᶜ y ∨ COMPLEX1.cabs (x -ᶜ y) = y -ᶜ x := by
    rcases XXREAL_0.le_connected (realE zero_isReal) (realE hxy) with h0 | h0
    · exact Or.inl (COMPLEX1.th43 hxy h0)
    · right
      have h0' : (∅ : TarskiSet.{u}) ≤ᵉ (y -ᶜ x) := by
        rw [← hneg]
        have := XREAL_1.lm14 hxy zero_isReal h0
        rwa [neg_zero_c] at this
      rw [← COMPLEX1.th52 (realC hxy), hneg]
      exact COMPLEX1.th43 hyx h0'
  constructor
  · intro hlt
    have hlt1 : (x -ᶜ y) <ᵉ r := by
      rcases habs with h | h
      · rwa [← h]
      · have hle : (x -ᶜ y) ≤ᵉ COMPLEX1.cabs (x -ᶜ y) := by
          rw [h]
          have h0 : (x -ᶜ y) ≤ᵉ (∅ : TarskiSet.{u}) := by
            rcases XXREAL_0.le_connected (realE zero_isReal) (realE hxy) with hpos | hneg0
            · have : COMPLEX1.cabs (x -ᶜ y) = x -ᶜ y := COMPLEX1.th43 hxy hpos
              rw [this] at h

              have h0' := XREAL_1.lm14 zero_isReal hxy hpos
              rw [neg_zero_c, hneg] at h0'
              rw [← h] at h0'; exact h0'
            · exact hneg0
          have h0' : (∅ : TarskiSet.{u}) ≤ᵉ (y -ᶜ x) := by
            rw [← hneg]; have := XREAL_1.lm14 hxy zero_isReal h0; rwa [neg_zero_c] at this
          exact XXREAL_0.th2 (realE hxy) (realE zero_isReal) (realE hyx) h0 h0'
        exact lt_of_le_of_lt_e (realE hxy) (realE (COMPLEX1.cabs_isReal _)) (realE hr) hle hlt
    have hlt2 : (y -ᶜ x) <ᵉ r := by
      rcases habs with h | h
      · have hle : (y -ᶜ x) ≤ᵉ COMPLEX1.cabs (x -ᶜ y) := by
          have : COMPLEX1.cabs (y -ᶜ x) = COMPLEX1.cabs (x -ᶜ y) := by
            rw [← hneg, COMPLEX1.th52 (realC hxy)]
          rw [← this]
          rcases XXREAL_0.le_connected (realE zero_isReal) (realE hyx) with hpos | hneg0
          · rw [COMPLEX1.th43 hyx hpos]; exact XXREAL_0.le_refl (realE hyx)
          · exact XXREAL_0.th2 (realE hyx) (realE zero_isReal) (realE (COMPLEX1.cabs_isReal _))
              hneg0 (COMPLEX1.th46 (realC hyx))
        exact lt_of_le_of_lt_e (realE hyx) (realE (COMPLEX1.cabs_isReal _)) (realE hr) hle hlt
      · rwa [← h]
    constructor
    · -- x - r < y from x - y < r
      have h1 := XREAL_1.lm8 hxy hr (XREAL_0.sub_isReal hy hr) (XREAL_0.sub_isReal hy hr) hlt1
        (XXREAL_0.le_refl (realE (XREAL_0.sub_isReal hy hr)))
      have hL : (x -ᶜ y) +ᶜ (y -ᶜ r) = x -ᶜ r := by
        change (x -ᶜ y) +ᶜ (y +ᶜ XCMPLX_0.neg r) = x +ᶜ XCMPLX_0.neg r
        rw [XCMPLX_1.th1 (realC hxy) (realC hy) (XCMPLX_0.neg_isComplex (realC hr)),
            ← XCMPLX_1.th27 (realC hx) (realC hy)]
      have hR : r +ᶜ (y -ᶜ r) = y := by
        rw [XCMPLX_0.add_comm (realC hr) (realC (XREAL_0.sub_isReal hy hr)),
            ← XCMPLX_1.th27 (realC hy) (realC hr)]
      rwa [hL, hR] at h1
    · -- y < x + r from y - x < r
      have h1 := XREAL_1.lm8 hyx hr hx hx hlt2 (XXREAL_0.le_refl (realE hx))
      have hL : (y -ᶜ x) +ᶜ x = y := (XCMPLX_1.th27 (realC hy) (realC hx)).symm
      rw [hL, XCMPLX_0.add_comm (realC hr) (realC hx)] at h1
      exact h1
  · rintro ⟨h1, h2⟩
    rcases habs with h | h
    · rw [h]
      have h3 := XREAL_1.lm8 hxr hy (XREAL_0.sub_isReal hr hy) (XREAL_0.sub_isReal hr hy) h1
        (XXREAL_0.le_refl (realE (XREAL_0.sub_isReal hr hy)))
      have hL : (x -ᶜ r) +ᶜ (r -ᶜ y) = x -ᶜ y := by
        change (x -ᶜ r) +ᶜ (r +ᶜ XCMPLX_0.neg y) = x +ᶜ XCMPLX_0.neg y
        rw [XCMPLX_1.th1 (realC hxr) (realC hr) (XCMPLX_0.neg_isComplex (realC hy)),
            ← XCMPLX_1.th27 (realC hx) (realC hr)]
      have hR : y +ᶜ (r -ᶜ y) = r := by
        rw [XCMPLX_0.add_comm (realC hy) (realC (XREAL_0.sub_isReal hr hy)),
            ← XCMPLX_1.th27 (realC hr) (realC hy)]
      rwa [hL, hR] at h3
    · rw [h]
      have h3 := XREAL_1.lm8 hy hxpr (XREAL_0.neg_isReal hx) (XREAL_0.neg_isReal hx) h2
        (XXREAL_0.le_refl (realE (XREAL_0.neg_isReal hx)))
      have hR : (x +ᶜ r) +ᶜ XCMPLX_0.neg x = r := by
        rw [XCMPLX_0.add_comm (realC hx) (realC hr),
            ← XCMPLX_1.th1 (realC hr) (realC hx) (XCMPLX_0.neg_isComplex (realC hx)),
            show x +ᶜ XCMPLX_0.neg x = ∅ from XCMPLX_1.th14 (realC hx), add_zero_c (realC hr)]
      rwa [hR] at h3

/-- Mizar `FRECHET:7` — `Ball(x, r) = ].x - r, x + r.[` in `RealSpace`. -/
theorem th7 {x r : TarskiSet.{u}} (hx : x ∈ METRIC_1.RealSpace.{u}.carrier)
    (hr : XREAL_0.isReal r) :
    METRIC_1.Ball METRIC_1.RealSpace x r = XXREAL_1.openInt (x -ᶜ r) (x +ᶜ r) := by
  have hxR : XREAL_0.isReal x := (XREAL_0.def1 x).mpr hx
  have hxe : STRUCT_0.isElement x METRIC_1.RealSpace.toOneSorted := SUBSET_1.isElement_of hx
  have hRne : METRIC_1.RealSpace.{u}.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    not_mem_empty x (h0 ▸ hx)
  apply TARSKI.th1; intro y
  constructor
  · intro hy
    have hyR_mem : y ∈ NUMBERS.REAL := METRIC_1.Ball_sub METRIC_1.RealSpace x r y hy
    have hyR : XREAL_0.isReal y := (XREAL_0.def1 y).mpr hyR_mem
    have hye : STRUCT_0.isElement y METRIC_1.RealSpace.toOneSorted := SUBSET_1.isElement_of hyR_mem
    have hlt := ((METRIC_1.th11 hxe hye).mp hy).2
    change BINOP_1.apply2 METRIC_1.real_dist x y <ᵉ r at hlt
    rw [METRIC_1.def12 hxe hye] at hlt
    exact (XXREAL_1.th4 (realE hyR)).mpr ((cabs_sub_lt_iff hxR hyR hr).mp hlt)
  · intro hy
    have hyE : XXREAL_0.isExtReal y := ((AXIOMS.sep_iff _ _ _).mp hy).1
    have ⟨h1, h2⟩ := (XXREAL_1.th4 hyE).mp hy
    have hxr := XREAL_0.sub_isReal hxR hr
    have hxpr := XREAL_0.add_isReal hxR hr
    have hyR : XREAL_0.isReal y :=
      isReal_of_between_e hxr hxpr hyE h1.1 h2.1
    have hyR_mem : y ∈ NUMBERS.REAL := (XREAL_0.def1 y).mp hyR
    have hye : STRUCT_0.isElement y METRIC_1.RealSpace.toOneSorted := SUBSET_1.isElement_of hyR_mem
    refine (METRIC_1.th11 hxe hye).mpr ⟨hRne, ?_⟩
    change BINOP_1.apply2 METRIC_1.real_dist x y <ᵉ r
    rw [METRIC_1.def12 hxe hye]
    exact (cabs_sub_lt_iff hxR hyR hr).mpr ⟨h1, h2⟩

/-- Mizar `FRECHET:8` (unnamed theorem after `Th7`) — open sets in `R^1` via open intervals. -/
theorem th8 {A : TarskiSet.{u}} (hA : A ⊆ TOPMETR.R1.{u}.carrier) :
    PRE_TOPC.isOpen TOPMETR.R1 A ↔
      ∀ x, x ∈ A → ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
        XXREAL_1.openInt (x -ᶜ r) (x +ᶜ r) ⊆ A := by
  change PRE_TOPC.isOpen (PCOMPS_1.TopSpaceMetr METRIC_1.RealSpace) A ↔ _
  rw [TOPMETR.th15 hA]
  constructor
  · intro h x hx
    obtain ⟨r, hr, hr0, hsub⟩ := h x hx
    exact ⟨r, hr, hr0, (th7 (hA x hx) hr) ▸ hsub⟩
  · intro h x hx
    obtain ⟨r, hr, hr0, hsub⟩ := h x hx
    exact ⟨r, hr, hr0, (th7 (hA x hx) hr).symm ▸ hsub⟩

/-- Helper: `].a, b.[` is a subset of `REAL` when `a, b` are real. -/
private theorem openInt_sub_REAL {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    XXREAL_1.openInt a b ⊆ NUMBERS.REAL := by
  intro y hy
  have hyE := ((AXIOMS.sep_iff _ _ _).mp hy).1
  have ⟨h1, h2⟩ := (XXREAL_1.th4 hyE).mp hy
  exact (XREAL_0.def1 y).mp (isReal_of_between_e ha hb hyE h1.1 h2.1)

/-- Helper: `n ∈ NAT ∧ m ∈ NAT ∧ n ≠ m → ¬ (∃ x, x ∈ ].n - 1/4, n + 1/4.[ ∧ x ∈ ].m - 1/4, m + 1/4.[)`. -/
private theorem quarter_intervals_disjoint {n m : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) (hnm : n ≠ m) :
    XBOOLE_0.misses (XXREAL_1.openInt (n -ᶜ (FUNCT_3.one /ᶜ num4)) (n +ᶜ (FUNCT_3.one /ᶜ num4)))
                    (XXREAL_1.openInt (m -ᶜ (FUNCT_3.one /ᶜ num4)) (m +ᶜ (FUNCT_3.one /ᶜ num4))) := by
  have h14 := quarter_isReal
  have hnR := nat_isReal hn
  have hmR := nat_isReal hm
  -- 1/4 + 1/4 < 1
  have h2q : (FUNCT_3.one /ᶜ num4) +ᶜ (FUNCT_3.one /ᶜ num4) <ᵉ FUNCT_3.one := by
    have h4ne : (num4 : TarskiSet.{u}) ≠ ∅ := fun h => zero_lt_num4.2 h.symm
    have hsum : (FUNCT_3.one /ᶜ num4) +ᶜ (FUNCT_3.one /ᶜ num4) = (FUNCT_3.one +ᶜ FUNCT_3.one) /ᶜ num4 := by
      exact XCMPLX_1.th62 (realC one_isReal) (realC one_isReal) (realC num4_isReal)
    rw [hsum]
    have h2lt4 : (FUNCT_3.one +ᶜ FUNCT_3.one) <ᵉ num4 := by
      have h02 : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one +ᶜ FUNCT_3.one) :=
        lt_trans_e (realE zero_isReal) (realE one_isReal) (realE (nat_isReal two_isNat))
          zero_lt_one (XREAL_1.lm9 one_isReal one_isReal zero_lt_one)
      exact XREAL_1.lm9 (nat_isReal two_isNat) (nat_isReal two_isNat) h02
    have hdiv := XREAL_1.lm26 (nat_isReal two_isNat) num4_isReal num4_isReal zero_lt_num4 h2lt4
    rwa [XCMPLX_1.th60 (realC num4_isReal) h4ne] at hdiv
  -- Without loss of generality n < m or m < n
  have aux : ∀ a b, ORDINAL1.isNatural a → ORDINAL1.isNatural b → a <ᵉ b →
      ∀ x, x ∈ XXREAL_1.openInt (a -ᶜ (FUNCT_3.one /ᶜ num4)) (a +ᶜ (FUNCT_3.one /ᶜ num4)) →
           x ∈ XXREAL_1.openInt (b -ᶜ (FUNCT_3.one /ᶜ num4)) (b +ᶜ (FUNCT_3.one /ᶜ num4)) → False := by
    intro a b ha hb hab x hxa hxb
    have haR := nat_isReal ha
    have hbR := nat_isReal hb
    have hxR : XREAL_0.isReal x := (XREAL_0.def1 x).mpr
      (openInt_sub_REAL (XREAL_0.sub_isReal haR h14) (XREAL_0.add_isReal haR h14) x hxa)
    have h1 := ((XXREAL_1.th4 (realE hxR)).mp hxa).2
    have h2 := ((XXREAL_1.th4 (realE hxR)).mp hxb).1
    have h3 : (b -ᶜ (FUNCT_3.one /ᶜ num4)) <ᵉ (a +ᶜ (FUNCT_3.one /ᶜ num4)) :=
      lt_trans_e (realE (XREAL_0.sub_isReal hbR h14)) (realE hxR)
        (realE (XREAL_0.add_isReal haR h14)) h2 h1
    have ha1_le_b : (a +ᶜ FUNCT_3.one) ≤ᵉ b := nat_add_one_le ha hb hab
    -- b - 1/4 ≥ a + 1 - 1/4 > a + 1/4, contradicting h3
    have h4 := XREAL_1.lm8 (XREAL_0.add_isReal h14 h14) one_isReal haR haR h2q (XXREAL_0.le_refl (realE haR))
    rw [XCMPLX_0.add_comm (realC (XREAL_0.add_isReal h14 h14)) (realC haR),
        XCMPLX_0.add_comm (realC one_isReal) (realC haR)] at h4
    have h5 : (a +ᶜ ((FUNCT_3.one /ᶜ num4) +ᶜ (FUNCT_3.one /ᶜ num4))) <ᵉ b :=
      lt_of_lt_of_le_e (realE (XREAL_0.add_isReal haR (XREAL_0.add_isReal h14 h14)))
        (realE (nat_isReal (NAT_1.add_isNatural ha one_isNat))) (realE hbR) h4 ha1_le_b
    have h6 := XREAL_1.lm8 (XREAL_0.sub_isReal hbR h14) (XREAL_0.add_isReal haR h14) h14 h14 h3
      (XXREAL_0.le_refl (realE h14))
    have hL : (b -ᶜ (FUNCT_3.one /ᶜ num4)) +ᶜ (FUNCT_3.one /ᶜ num4) = b :=
      (XCMPLX_1.th27 (realC hbR) (realC h14)).symm
    have hR : (a +ᶜ (FUNCT_3.one /ᶜ num4)) +ᶜ (FUNCT_3.one /ᶜ num4) =
        a +ᶜ ((FUNCT_3.one /ᶜ num4) +ᶜ (FUNCT_3.one /ᶜ num4)) :=
      (XCMPLX_1.th1 (realC haR) (realC h14) (realC h14)).symm
    rw [hL, hR] at h6
    exact (lt_trans_e (realE hbR) (realE (XREAL_0.add_isReal haR (XREAL_0.add_isReal h14 h14)))
      (realE hbR) h6 h5).2 rfl
  exact Classical.byContradiction fun hne => by
    obtain ⟨x, hx⟩ := exists_mem_of_ne_empty hne
    have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ x).mp hx
    rcases XXREAL_0.le_connected (realE hnR) (realE hmR) with hle | hge
    · exact aux n m hn hm ⟨hle, hnm⟩ x h1 h2
    · exact aux m n hm hn ⟨hge, fun h => hnm h.symm⟩ x h2 h1

/-- Mizar `FRECHET:9` — if `S.n ∈ ].n - 1/4, n + 1/4.[` for all `n ∈ NAT`, then `rng S` is closed in `R^1`. -/
theorem th9 {S : TarskiSet.{u}} (hS : isSequenceOf S TOPMETR.R1.toOneSorted)
    (hSn : ∀ n, n ∈ NUMBERS.NAT →
      FUNCT_1.apply S n ∈ XXREAL_1.openInt (n -ᶜ (FUNCT_3.one /ᶜ num4)) (n +ᶜ (FUNCT_3.one /ᶜ num4))) :
    PRE_TOPC.isClosed TOPMETR.R1 (RELAT_1.rng S) := by
  have hR1ne : TOPMETR.R1.{u}.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    not_mem_empty ∅ (h0 ▸ NUMBERS.NAT_sub_REAL ∅ NUMBERS.zero_mem_NAT)
  have hdom : RELAT_1.dom S = NUMBERS.NAT := hS.2.1 hR1ne
  have hrng_sub : RELAT_1.rng S ⊆ TOPMETR.R1.{u}.carrier := th1 hR1ne hS
  have h14 := quarter_isReal
  have h0_14 := zero_lt_quarter
  -- Show R1.carrier  rng S is open using th8
  refine (th8 (fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1)).mpr fun x hx => ?_
  have ⟨hxR_mem, hxnot⟩ := (XBOOLE_0.def5 _ _ x).mp hx
  have hxR : XREAL_0.isReal x := (XREAL_0.def1 x).mpr hxR_mem
  -- Consider whether x is within 1/4 of some natural number n, or not.
  -- In fact, at most one natural number n satisfies |x - n| < 1/2 (in fact, let's check directly:
  -- if ∃ n ∈ NAT with S.n ∈ (x - 1/4, x + 1/4), wait: could there be two?
  -- No! If n ≠ m, |n - m| ≥ 1, and |S.n - n| < 1/4, |S.m - m| < 1/4, so |S.n - S.m| > 1/2!
  -- Thus (x - 1/4, x + 1/4) contains AT MOST ONE element of rng S!)
  have hatmost1 : ∀ n m, n ∈ NUMBERS.NAT → m ∈ NUMBERS.NAT →
      FUNCT_1.apply S n ∈ XXREAL_1.openInt (x -ᶜ (FUNCT_3.one /ᶜ num4)) (x +ᶜ (FUNCT_3.one /ᶜ num4)) →
      FUNCT_1.apply S m ∈ XXREAL_1.openInt (x -ᶜ (FUNCT_3.one /ᶜ num4)) (x +ᶜ (FUNCT_3.one /ᶜ num4)) →
      n = m := by
    intro n m hn hm h1 h2
    refine Classical.byContradiction fun hnm => ?_
    have hnNat := (ORDINAL1.def12 n).mpr hn
    have hmNat := (ORDINAL1.def12 m).mpr hm
    have hsnR : XREAL_0.isReal (FUNCT_1.apply S n) := (XREAL_0.def1 _).mpr
      (openInt_sub_REAL (XREAL_0.sub_isReal (nat_isReal hnNat) h14)
        (XREAL_0.add_isReal (nat_isReal hnNat) h14) _ (hSn n hn))
    have hsmR : XREAL_0.isReal (FUNCT_1.apply S m) := (XREAL_0.def1 _).mpr
      (openInt_sub_REAL (XREAL_0.sub_isReal (nat_isReal hmNat) h14)
        (XREAL_0.add_isReal (nat_isReal hmNat) h14) _ (hSn m hm))
    -- |S.n - x| < 1/4 and |S.m - x| < 1/4, |S.n - n| < 1/4, |S.m - m| < 1/4 => |n - m| < 1, contradiction!
    have hd1 := (cabs_sub_lt_iff hxR hsnR h14).mpr ((XXREAL_1.th4 (realE hsnR)).mp h1)
    have hd2 := (cabs_sub_lt_iff hxR hsmR h14).mpr ((XXREAL_1.th4 (realE hsmR)).mp h2)
    have hd3 := (cabs_sub_lt_iff (nat_isReal hnNat) hsnR h14).mpr ((XXREAL_1.th4 (realE hsnR)).mp (hSn n hn))
    have hd4 := (cabs_sub_lt_iff (nat_isReal hmNat) hsmR h14).mpr ((XXREAL_1.th4 (realE hsmR)).mp (hSn m hm))
    -- Use triangle inequality: |n - m| ≤ |n - S.n| + |S.n - x| + |x - S.m| + |S.m - m| < 4 * (1/4) = 1
    have htri1 : COMPLEX1.cabs (n -ᶜ m) ≤ᵉ
        COMPLEX1.cabs (n -ᶜ FUNCT_1.apply S n) +ᶜ COMPLEX1.cabs (FUNCT_1.apply S n -ᶜ m) := by
      have hsp : (n -ᶜ FUNCT_1.apply S n) +ᶜ (FUNCT_1.apply S n -ᶜ m) = n -ᶜ m := by
        change (n -ᶜ FUNCT_1.apply S n) +ᶜ (FUNCT_1.apply S n +ᶜ XCMPLX_0.neg m) = n +ᶜ XCMPLX_0.neg m
        rw [XCMPLX_1.th1 (realC (XREAL_0.sub_isReal (nat_isReal hnNat) hsnR)) (realC hsnR) (XCMPLX_0.neg_isComplex (realC (nat_isReal hmNat))),
            ← XCMPLX_1.th27 (realC (nat_isReal hnNat)) (realC hsnR)]
      rw [← hsp]; exact COMPLEX1.th56 (realC (XREAL_0.sub_isReal (nat_isReal hnNat) hsnR))
        (realC (XREAL_0.sub_isReal hsnR (nat_isReal hmNat)))
    have htri2 : COMPLEX1.cabs (FUNCT_1.apply S n -ᶜ m) ≤ᵉ
        COMPLEX1.cabs (FUNCT_1.apply S n -ᶜ x) +ᶜ COMPLEX1.cabs (x -ᶜ m) := by
      have hsp : (FUNCT_1.apply S n -ᶜ x) +ᶜ (x -ᶜ m) = FUNCT_1.apply S n -ᶜ m := by
        change (FUNCT_1.apply S n -ᶜ x) +ᶜ (x +ᶜ XCMPLX_0.neg m) = FUNCT_1.apply S n +ᶜ XCMPLX_0.neg m
        rw [XCMPLX_1.th1 (realC (XREAL_0.sub_isReal hsnR hxR)) (realC hxR) (XCMPLX_0.neg_isComplex (realC (nat_isReal hmNat))),
            ← XCMPLX_1.th27 (realC hsnR) (realC hxR)]
      rw [← hsp]; exact COMPLEX1.th56 (realC (XREAL_0.sub_isReal hsnR hxR))
        (realC (XREAL_0.sub_isReal hxR (nat_isReal hmNat)))
    have htri3 : COMPLEX1.cabs (x -ᶜ m) ≤ᵉ
        COMPLEX1.cabs (x -ᶜ FUNCT_1.apply S m) +ᶜ COMPLEX1.cabs (FUNCT_1.apply S m -ᶜ m) := by
      have hsp : (x -ᶜ FUNCT_1.apply S m) +ᶜ (FUNCT_1.apply S m -ᶜ m) = x -ᶜ m := by
        change (x -ᶜ FUNCT_1.apply S m) +ᶜ (FUNCT_1.apply S m +ᶜ XCMPLX_0.neg m) = x +ᶜ XCMPLX_0.neg m
        rw [XCMPLX_1.th1 (realC (XREAL_0.sub_isReal hxR hsmR)) (realC hsmR) (XCMPLX_0.neg_isComplex (realC (nat_isReal hmNat))),
            ← XCMPLX_1.th27 (realC hxR) (realC hsmR)]
      rw [← hsp]; exact COMPLEX1.th56 (realC (XREAL_0.sub_isReal hxR hsmR))
        (realC (XREAL_0.sub_isReal hsmR (nat_isReal hmNat)))
    have hsym1 : COMPLEX1.cabs (FUNCT_1.apply S n -ᶜ x) = COMPLEX1.cabs (x -ᶜ FUNCT_1.apply S n) :=
      COMPLEX1.th60 (realC hsnR) (realC hxR)
    have hsym2 : COMPLEX1.cabs (FUNCT_1.apply S m -ᶜ m) = COMPLEX1.cabs (m -ᶜ FUNCT_1.apply S m) :=
      COMPLEX1.th60 (realC hsmR) (realC (nat_isReal hmNat))
    have hlt_xm : COMPLEX1.cabs (x -ᶜ m) <ᵉ (FUNCT_3.one /ᶜ num4) +ᶜ (FUNCT_3.one /ᶜ num4) := by
      have hadd := XREAL_1.lm8 (COMPLEX1.cabs_isReal _) h14 (COMPLEX1.cabs_isReal _) h14 hd2 (hsym2 ▸ hd4).1
      exact lt_of_le_of_lt_e (realE (COMPLEX1.cabs_isReal _))
        (realE (XREAL_0.add_isReal (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _)))
        (realE (XREAL_0.add_isReal h14 h14)) htri3 hadd
    have hlt_snm : COMPLEX1.cabs (FUNCT_1.apply S n -ᶜ m) <ᵉ
        (FUNCT_3.one /ᶜ num4) +ᶜ ((FUNCT_3.one /ᶜ num4) +ᶜ (FUNCT_3.one /ᶜ num4)) := by
      have hadd := XREAL_1.lm8 (COMPLEX1.cabs_isReal _) h14 (COMPLEX1.cabs_isReal _) (XREAL_0.add_isReal h14 h14)
        (hsym1 ▸ hd1) hlt_xm.1
      exact lt_of_le_of_lt_e (realE (COMPLEX1.cabs_isReal _))
        (realE (XREAL_0.add_isReal (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _)))
        (realE (XREAL_0.add_isReal h14 (XREAL_0.add_isReal h14 h14))) htri2 hadd
    have hlt_nm : COMPLEX1.cabs (n -ᶜ m) <ᵉ FUNCT_3.one := by
      have hadd := XREAL_1.lm8 (COMPLEX1.cabs_isReal _) h14 (COMPLEX1.cabs_isReal _)
        (XREAL_0.add_isReal h14 (XREAL_0.add_isReal h14 h14)) hd3 hlt_snm.1
      have hsum1 : (FUNCT_3.one /ᶜ num4) +ᶜ ((FUNCT_3.one /ᶜ num4) +ᶜ ((FUNCT_3.one /ᶜ num4) +ᶜ (FUNCT_3.one /ᶜ num4))) =
          FUNCT_3.one := by
        have h4ne : (num4 : TarskiSet.{u}) ≠ ∅ := fun h => zero_lt_num4.2 h.symm
        rw [XCMPLX_1.th62 (realC one_isReal) (realC one_isReal) (realC num4_isReal),
            XCMPLX_1.th62 (realC one_isReal) (realC (nat_isReal two_isNat)) (realC num4_isReal),
            XCMPLX_1.th62 (realC one_isReal) (realC (XREAL_0.add_isReal one_isReal (nat_isReal two_isNat))) (realC num4_isReal)]
        have h4eq : FUNCT_3.one +ᶜ (FUNCT_3.one +ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one)) = num4 := by
          unfold num4
          exact XCMPLX_1.th1 (realC one_isReal) (realC one_isReal) (realC (nat_isReal two_isNat))
        rw [h4eq, XCMPLX_1.th60 (realC num4_isReal) h4ne]
      rw [hsum1] at hadd
      exact lt_of_le_of_lt_e (realE (COMPLEX1.cabs_isReal _))
        (realE (XREAL_0.add_isReal (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _)))
        (realE one_isReal) htri1 hadd
    -- But n ≠ m in NAT implies |n - m| ≥ 1!
    have hge1 : FUNCT_3.one ≤ᵉ COMPLEX1.cabs (n -ᶜ m) := by
      rcases XXREAL_0.le_connected (realE (nat_isReal hnNat)) (realE (nat_isReal hmNat)) with hle | hge
      · have h1 : (n +ᶜ FUNCT_3.one) ≤ᵉ m := nat_add_one_le hnNat hmNat ⟨hle, hnm⟩
        have hsub : FUNCT_3.one ≤ᵉ (m -ᶜ n) :=
          XREAL_1.lm16 one_isReal (nat_isReal hnNat) (nat_isReal hmNat)
            (by rw [XCMPLX_0.add_comm (realC one_isReal) (realC (nat_isReal hnNat))]; exact h1)
        have h0mn : (∅ : TarskiSet.{u}) ≤ᵉ (m -ᶜ n) :=
          XXREAL_0.th2 (realE zero_isReal) (realE one_isReal)
            (realE (XREAL_0.sub_isReal (nat_isReal hmNat) (nat_isReal hnNat))) zero_lt_one.1 hsub
        rw [COMPLEX1.th60 (realC (nat_isReal hnNat)) (realC (nat_isReal hmNat)),
            COMPLEX1.th43 (XREAL_0.sub_isReal (nat_isReal hmNat) (nat_isReal hnNat)) h0mn]
        exact hsub
      · have h1 : (m +ᶜ FUNCT_3.one) ≤ᵉ n := nat_add_one_le hmNat hnNat ⟨hge, fun h => hnm h.symm⟩
        have hsub : FUNCT_3.one ≤ᵉ (n -ᶜ m) :=
          XREAL_1.lm16 one_isReal (nat_isReal hmNat) (nat_isReal hnNat)
            (by rw [XCMPLX_0.add_comm (realC one_isReal) (realC (nat_isReal hmNat))]; exact h1)
        have h0nm : (∅ : TarskiSet.{u}) ≤ᵉ (n -ᶜ m) :=
          XXREAL_0.th2 (realE zero_isReal) (realE one_isReal)
            (realE (XREAL_0.sub_isReal (nat_isReal hnNat) (nat_isReal hmNat))) zero_lt_one.1 hsub
        rw [COMPLEX1.th43 (XREAL_0.sub_isReal (nat_isReal hnNat) (nat_isReal hmNat)) h0nm]
        exact hsub
    exact (lt_of_le_of_lt_e (realE one_isReal) (realE (COMPLEX1.cabs_isReal _)) (realE one_isReal) hge1 hlt_nm).2 rfl
  -- Now either (x - 1/4, x + 1/4) misses rng S, or it hits a unique S.n ≠ x (so take r = |x - S.n|).
  by_cases hex : ∃ n, n ∈ NUMBERS.NAT ∧
      FUNCT_1.apply S n ∈ XXREAL_1.openInt (x -ᶜ (FUNCT_3.one /ᶜ num4)) (x +ᶜ (FUNCT_3.one /ᶜ num4))
  · obtain ⟨n, hn, hSni⟩ := hex
    have hsnR : XREAL_0.isReal (FUNCT_1.apply S n) := (XREAL_0.def1 _).mpr
      (hrng_sub _ ((FUNCT_1.def3 hS.1.1.2).mpr ⟨n, hdom.symm ▸ hn, rfl⟩))
    let r := COMPLEX1.cabs (x -ᶜ FUNCT_1.apply S n)
    have hr : XREAL_0.isReal r := COMPLEX1.cabs_isReal _
    have hne : x -ᶜ FUNCT_1.apply S n ≠ ∅ := fun h0 => by
      have heq : x = FUNCT_1.apply S n := by
        have h1 := XCMPLX_1.th27 (realC hxR) (realC hsnR)
        rw [h0, zero_add_c (realC hsnR)] at h1; exact h1
      exact hxnot (heq ▸ (FUNCT_1.def3 hS.1.1.2).mpr ⟨n, hdom.symm ▸ hn, rfl⟩)
    have hr0 : (∅ : TarskiSet.{u}) <ᵉ r := (COMPLEX1.th47 (realC (XREAL_0.sub_isReal hxR hsnR))).mp hne
    have hr_lt : r <ᵉ (FUNCT_3.one /ᶜ num4) :=
      (cabs_sub_lt_iff hxR hsnR h14).mpr ((XXREAL_1.th4 (realE hsnR)).mp hSni)
    refine ⟨r, hr, hr0, fun y hy => ?_⟩
    have hyR_mem : y ∈ NUMBERS.REAL :=
      openInt_sub_REAL (XREAL_0.sub_isReal hxR hr) (XREAL_0.add_isReal hxR hr) y hy
    have hyR : XREAL_0.isReal y := (XREAL_0.def1 y).mpr hyR_mem
    refine (XBOOLE_0.def5 _ _ y).mpr ⟨hyR_mem, fun hyrng => ?_⟩
    obtain ⟨m, hm_dom, rfl⟩ := (FUNCT_1.def3 hS.1.1.2).mp hyrng
    have hm : m ∈ NUMBERS.NAT := hdom ▸ hm_dom
    have hlt_r : COMPLEX1.cabs (x -ᶜ FUNCT_1.apply S m) <ᵉ r :=
      (cabs_sub_lt_iff hxR hyR hr).mpr ((XXREAL_1.th4 (realE hyR)).mp hy)
    have hlt_14 : COMPLEX1.cabs (x -ᶜ FUNCT_1.apply S m) <ᵉ (FUNCT_3.one /ᶜ num4) :=
      lt_trans_e (realE (COMPLEX1.cabs_isReal _)) (realE hr) (realE h14) hlt_r hr_lt
    have hSmi : FUNCT_1.apply S m ∈ XXREAL_1.openInt (x -ᶜ (FUNCT_3.one /ᶜ num4)) (x +ᶜ (FUNCT_3.one /ᶜ num4)) :=
      (XXREAL_1.th4 (realE hyR)).mpr ((cabs_sub_lt_iff hxR hyR h14).mp hlt_14)
    have hmn : m = n := hatmost1 m n hm hn hSmi hSni
    rw [hmn] at hlt_r
    exact hlt_r.2 rfl
  · refine ⟨FUNCT_3.one /ᶜ num4, h14, h0_14, fun y hy => ?_⟩
    have hyR_mem : y ∈ NUMBERS.REAL :=
      openInt_sub_REAL (XREAL_0.sub_isReal hxR h14) (XREAL_0.add_isReal hxR h14) y hy
    refine (XBOOLE_0.def5 _ _ y).mpr ⟨hyR_mem, fun hyrng => ?_⟩
    obtain ⟨n, hn_dom, rfl⟩ := (FUNCT_1.def3 hS.1.1.2).mp hyrng
    exact hex ⟨n, hdom ▸ hn_dom, hy⟩

/-- Mizar `FRECHET:10` — `NAT` is closed in `R^1`. -/
theorem th10 {B : TarskiSet.{u}} (_hB : B ⊆ TOPMETR.R1.{u}.carrier) (hBeq : B = NUMBERS.NAT) :
    PRE_TOPC.isClosed TOPMETR.R1 B := by
  subst hBeq
  have hid_fn : isSequenceOf (RELAT_1.id NUMBERS.NAT) TOPMETR.R1.toOneSorted := by
    have hR1ne : TOPMETR.R1.{u}.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 =>
      not_mem_empty ∅ (h0 ▸ NUMBERS.NAT_sub_REAL ∅ NUMBERS.zero_mem_NAT)
    refine ⟨⟨FUNCT_1.id_isFunction NUMBERS.NAT, fun p hp => ?_⟩,
      fun _ => (RELAT_1.th45 (X := NUMBERS.NAT)).1, fun h0 => False.elim (hR1ne h0)⟩
    obtain ⟨x, y, rfl⟩ := (FUNCT_1.id_isFunction NUMBERS.NAT).1 p hp
    have ⟨hx, hxy⟩ := (RELAT_1.def10 NUMBERS.NAT x y).mp hp
    rw [← hxy]; exact ZFMISC_1.th87.mpr ⟨hx, NUMBERS.NAT_sub_REAL x hx⟩
  have hrng : RELAT_1.rng (RELAT_1.id NUMBERS.NAT) = NUMBERS.NAT := (RELAT_1.th45 (X := NUMBERS.NAT)).2
  rw [← hrng]
  refine th9 hid_fn fun n hn => ?_
  rw [FUNCT_1.th18 hn]
  have hnR := nat_isReal ((ORDINAL1.def12 n).mpr hn)
  refine (XXREAL_1.th4 (realE hnR)).mpr ((cabs_sub_lt_iff hnR hnR quarter_isReal).mp ?_)
  rw [XCMPLX_1.th14 (realC hnR), COMPLEX1.th44]; exact zero_lt_quarter

/-- Mizar `FRECHET:def 1` — `Balls(x) = { Ball(x, 1/n) | n ∈ NAT, n ≠ 0 }`. -/
noncomputable def Balls (M : METRIC_1.MetrStruct.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool (PCOMPS_1.TopSpaceMetr M).carrier)
    (fun A => ∃ n, n ∈ NUMBERS.NAT ∧ n ≠ (∅ : TarskiSet.{u}) ∧
      A = METRIC_1.Ball M x (FUNCT_3.one /ᶜ n))

theorem def1 {M : METRIC_1.MetrStruct.{u}} {x A : TarskiSet.{u}} :
    A ∈ Balls M x ↔ ∃ n, n ∈ NUMBERS.NAT ∧ n ≠ (∅ : TarskiSet.{u}) ∧
      A = METRIC_1.Ball M x (FUNCT_3.one /ᶜ n) := by
  unfold Balls; rw [AXIOMS.sep_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨n, hn, hne, rfl⟩
    exact ⟨(ZFMISC_1.def1 _ _).mpr (METRIC_1.Ball_sub M x _), n, hn, hne, rfl⟩

/-- Registration: `Balls(x)` is a `Subset-Family` of `TopSpaceMetr M`, open, and an `x-quasi_basis` (hence a `Basis of x`). -/
theorem Balls_isBasisAt {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M)
    {x : TarskiSet.{u}} (hx : x ∈ (PCOMPS_1.TopSpaceMetr M).carrier) :
    YELLOW_8.isBasisAt (PCOMPS_1.TopSpaceMetr M) x (Balls M x) := by
  have hxM : x ∈ M.carrier := hx
  have hxe : STRUCT_0.isElement x M.toOneSorted := SUBSET_1.isElement_of hxM
  have hMne : M.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty x (h0 ▸ hxM)
  have hsub : Balls M x ⊆ ZFMISC_1.bool (PCOMPS_1.TopSpaceMetr M).carrier :=
    fun A hA => ((AXIOMS.sep_iff _ _ A).mp hA).1
  have hop : TOPS_2.isOpenFamily (PCOMPS_1.TopSpaceMetr M) (Balls M x) := by
    intro A hA
    obtain ⟨n, hn, _, rfl⟩ := def1.mp hA
    exact PCOMPS_1.th29 hM.2.2.2 hxe (XREAL_0.div_isReal one_isReal (nat_isReal ((ORDINAL1.def12 n).mpr hn)))
  have hBne : Balls M x ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have h1 : METRIC_1.Ball M x (FUNCT_3.one /ᶜ FUNCT_3.one) ∈ Balls M x :=
      def1.mpr ⟨FUNCT_3.one, (ORDINAL1.def12 _).mp one_isNat, fun h => zero_lt_one.2 h.symm, rfl⟩
    exact not_mem_empty _ (h0 ▸ h1)
  refine ⟨hsub, hop, ?_, ?_⟩
  · rw [SETFAM_1.def9 hBne, SETFAM_1.def1 hBne]
    intro A hA
    obtain ⟨n, hn, hne, rfl⟩ := def1.mp hA
    have hnNat := (ORDINAL1.def12 n).mpr hn
    have hn0 : (∅ : TarskiSet.{u}) <ᵉ n := ⟨NAT_1.th2 hnNat, fun h => hne h.symm⟩
    have h1n0 : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one /ᶜ n) := by
      have h0d : (∅ : TarskiSet.{u}) /ᶜ n = ∅ := zero_div_c (realC (nat_isReal hnNat))
      rw [← h0d]; exact XREAL_1.lm26 zero_isReal one_isReal (nat_isReal hnNat) hn0 zero_lt_one
    refine (METRIC_1.th11 hxe hxe).mpr ⟨hMne, ?_⟩
    change BINOP_1.apply2 M.distance x x <ᵉ _; rw [hM.1 x hxe]; exact h1n0
  · intro O hOT hOop hxO
    obtain ⟨r, hr, hr0, hsubO⟩ := (TOPMETR.th15 hOT).mp hOop x hxO
    obtain ⟨n, hn, h1nr, hn0⟩ := lm1 hr hr0
    have hnNat := (ORDINAL1.def12 n).mpr hn
    refine ⟨METRIC_1.Ball M x (FUNCT_3.one /ᶜ n),
      def1.mpr ⟨n, hn, fun h => hn0.2 h.symm, rfl⟩,
      XBOOLE_1.th1 (PCOMPS_1.th1 hxe (XREAL_0.div_isReal one_isReal (nat_isReal hnNat)) hr h1nr.1) hsubO⟩

/-- Mizar `FRECHET:11` — enumeration of `Balls(x)` by `n ↦ Ball(x, 1/(n+1))`. -/
theorem th11 {M : METRIC_1.MetrStruct.{u}} (_hM : METRIC_1.isMetrSpace M)
    {x : TarskiSet.{u}} (_hx : x ∈ (PCOMPS_1.TopSpaceMetr M).carrier) :
    ∃ f, FUNCT_2.isFunctionOf f NUMBERS.NAT (Balls M x) ∧
      ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply f n = METRIC_1.Ball M x (FUNCT_3.one /ᶜ (n +ᶜ FUNCT_3.one)) := by
  obtain ⟨f, hf, hdom, happ⟩ := FUNCT_1.sch_Lambda NUMBERS.NAT
    (fun n => METRIC_1.Ball M x (FUNCT_3.one /ᶜ (n +ᶜ FUNCT_3.one)))
  have hBne : Balls M x ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have h1 : METRIC_1.Ball M x (FUNCT_3.one /ᶜ FUNCT_3.one) ∈ Balls M x :=
      def1.mpr ⟨FUNCT_3.one, (ORDINAL1.def12 _).mp one_isNat, fun h => zero_lt_one.2 h.symm, rfl⟩
    exact not_mem_empty _ (h0 ▸ h1)
  have hfn : FUNCT_2.isFunctionOf f NUMBERS.NAT (Balls M x) := by
    refine ⟨⟨hf, fun p hp => ?_⟩, fun _ => hdom, fun h0 => False.elim (hBne h0)⟩
    obtain ⟨n, y, rfl⟩ := hf.1 p hp
    have hn : n ∈ NUMBERS.NAT := hdom ▸ (RELAT_1.dom_iff f n).mpr ⟨y, hp⟩
    have hy : y = FUNCT_1.apply f n := ((FUNCT_1.th1 hf.2).mp hp).2
    rw [hy, happ n hn]
    have hnNat := (ORDINAL1.def12 n).mpr hn
    have hnp1 := NAT_1.add_isNatural hnNat one_isNat
    have hnp1_pos : (∅ : TarskiSet.{u}) <ᵉ (n +ᶜ FUNCT_3.one) :=
      lt_of_le_of_lt_e (realE zero_isReal) (realE (nat_isReal hnNat))
        (realE (nat_isReal hnp1)) (NAT_1.th2 hnNat) (XREAL_1.lm9 one_isReal (nat_isReal hnNat) zero_lt_one)
    exact ZFMISC_1.th87.mpr ⟨hn, def1.mpr ⟨n +ᶜ FUNCT_3.one, (ORDINAL1.def12 _).mp hnp1,
      fun h => hnp1_pos.2 h.symm, rfl⟩⟩
  exact ⟨f, hfn, happ⟩

/-- Registration: `Balls(x)` is countable. -/
theorem Balls_isCountable {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M)
    {x : TarskiSet.{u}} (hx : x ∈ (PCOMPS_1.TopSpaceMetr M).carrier) :
    CARD_3.isCountable (Balls M x) := by
  obtain ⟨f, hf, happ⟩ := th11 hM hx
  have hBne : Balls M x ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have h1 : METRIC_1.Ball M x (FUNCT_3.one /ᶜ FUNCT_3.one) ∈ Balls M x :=
      def1.mpr ⟨FUNCT_3.one, (ORDINAL1.def12 _).mp one_isNat, fun h => zero_lt_one.2 h.symm, rfl⟩
    exact not_mem_empty _ (h0 ▸ h1)
  have hdom : RELAT_1.dom f = ORDINAL1.omega := hf.2.1 hBne
  refine (CARD_3.th93 (Balls M x)).mpr ⟨f, hf.1.1, hdom, fun A hA => ?_⟩
  obtain ⟨n, hn, hne, rfl⟩ := def1.mp hA
  have hnNat := (ORDINAL1.def12 n).mpr hn
  -- n ≠ 0 in NAT means n = k + 1 for some k ∈ NAT
  obtain ⟨k, hk, hnk⟩ : ∃ k, k ∈ NUMBERS.NAT ∧ n = k +ᶜ FUNCT_3.one := by
    obtain ⟨k, hkNat, hsucc⟩ := (NAT_1.th6 hnNat).resolve_left hne
    exact ⟨k, (ORDINAL1.def12 k).mp hkNat, hsucc⟩
  rw [FUNCT_1.def3 hf.1.1.2]
  exact ⟨k, hdom.symm ▸ hk, by rw [happ k hk, ← hnk]⟩

/-- Mizar `FRECHET:12` — `rng(f +* g) = f.:(dom f \ dom g) ∪ rng g`. -/
theorem th12 {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g) :
    RELAT_1.rng (FUNCT_4.override f g) =
      RELAT_1.image f (RELAT_1.dom f \ RELAT_1.dom g) ∪ RELAT_1.rng g := by
  have hfg := FUNCT_4.override_isFunction f g
  have hdom := FUNCT_4.override_dom f g
  apply TARSKI.th1; intro y
  rw [FUNCT_1.def3 hfg.2, XBOOLE_0.def3, FUNCT_1.def3 hg.2, RELAT_1.def13]
  constructor
  · rintro ⟨x, hxd, rfl⟩
    rw [hdom, XBOOLE_0.def3] at hxd
    by_cases hxg : x ∈ RELAT_1.dom g
    · exact Or.inr ⟨x, hxg, FUNCT_4.th13 hxg⟩
    · rcases hxd with hxf | hxg'
      · refine Or.inl ⟨x, ?_, (XBOOLE_0.def5 _ _ x).mpr ⟨hxf, hxg⟩⟩
        rw [FUNCT_4.th11 hxg]
        exact FUNCT_1.def2.1 hxf
      · exact False.elim (hxg hxg')
  · rintro (⟨x, hxy, hxdiff⟩ | ⟨x, hxg, rfl⟩)
    · have ⟨hxf, hxg⟩ := (XBOOLE_0.def5 _ _ x).mp hxdiff
      refine ⟨x, hdom.symm ▸ (XBOOLE_0.def3 _ _ x).mpr (Or.inl hxf), ?_⟩
      rw [FUNCT_4.th11 hxg]
      exact ((FUNCT_1.th1 hf.2).mp hxy).2
    · exact ⟨x, hdom.symm ▸ (XBOOLE_0.def3 _ _ x).mpr (Or.inr hxg), (FUNCT_4.th13 hxg).symm⟩

/-- Mizar `FRECHET:13` — `B ⊆ A → (id A).:B = B`. -/
theorem th13 {A B : TarskiSet.{u}} (hBA : B ⊆ A) :
    RELAT_1.image (RELAT_1.id A) B = B := by
  apply TARSKI.th1; intro y
  rw [RELAT_1.def13]
  constructor
  · rintro ⟨x, hxy, hxB⟩
    have ⟨_, heq⟩ := (RELAT_1.def10 A x y).mp hxy
    exact heq ▸ hxB
  · intro hyB
    exact ⟨y, (RELAT_1.def10 A y y).mpr ⟨hBA y hyB, rfl⟩, hyB⟩

/-- Mizar `FRECHET:14` — `dom((id A) +* (B --> x)) = A ∪ B`. -/
theorem th14 (A B x : TarskiSet.{u}) :
    RELAT_1.dom (FUNCT_4.override (RELAT_1.id A) (FUNCOP_1.mapsTo B x)) = A ∪ B := by
  rw [FUNCT_4.override_dom, (RELAT_1.th45 (X := A)).1, (FUNCOP_1.th13 B x).1]

/-- Mizar `FRECHET:15` — `B ≠ ∅ → rng((id A) +* (B --> x)) = (A \ B) ∪ {x}`. -/
theorem th15 {A B x : TarskiSet.{u}} (hB : B ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.rng (FUNCT_4.override (RELAT_1.id A) (FUNCOP_1.mapsTo B x)) =
      (A \ B) ∪ TARSKI.singleton x := by
  rw [th12 (FUNCT_1.id_isFunction A) (FUNCOP_1.mapsTo_isFunction B x),
      (RELAT_1.th45 (X := A)).1, (FUNCOP_1.th13 B x).1,
      th13 (fun z hz => ((XBOOLE_0.def5 A B z).mp hz).1)]
  have hrngB : RELAT_1.rng (FUNCOP_1.mapsTo B x) = TARSKI.singleton x := by
    apply TARSKI.th1; intro y
    rw [FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction B x).2, (FUNCOP_1.th13 B x).1, TARSKI.def1]
    constructor
    · rintro ⟨z, hzB, rfl⟩; exact FUNCOP_1.th7 hzB
    · rintro rfl; obtain ⟨z, hzB⟩ := exists_mem_of_ne_empty hB; exact ⟨z, hzB, (FUNCOP_1.th7 hzB).symm⟩
  rw [hrngB]

/-- Mizar `FRECHET:16` — `C ⊆ A → ((id A) +* (B --> x))⁻¹'(C \ {x}) = (C \ B) \ {x}`. -/
theorem th16 {A B C x : TarskiSet.{u}} (hCA : C ⊆ A) :
    RELAT_1.invimage (FUNCT_4.override (RELAT_1.id A) (FUNCOP_1.mapsTo B x)) (C \ TARSKI.singleton x) =
      (C \ B) \ TARSKI.singleton x := by
  have hfg := FUNCT_4.override_isFunction (RELAT_1.id A) (FUNCOP_1.mapsTo B x)
  apply TARSKI.th1; intro y
  rw [invimage_iff hfg, th14, XBOOLE_0.def5, XBOOLE_0.def5, XBOOLE_0.def5]
  constructor
  · rintro ⟨hyAB, hyC, hyneq⟩
    by_cases hyB : y ∈ B
    · rw [FUNCT_4.th13 ((FUNCOP_1.th13 B x).1.symm ▸ hyB), FUNCOP_1.th7 hyB] at hyneq
      exact False.elim (hyneq ((TARSKI.def1 x x).mpr rfl))
    · have hyA : y ∈ A := ((XBOOLE_0.def3 A B y).mp hyAB).elim id (fun h => False.elim (hyB h))
      rw [FUNCT_4.th11 (fun h => hyB ((FUNCOP_1.th13 B x).1 ▸ h)), FUNCT_1.th18 hyA] at hyC hyneq
      exact ⟨⟨hyC, hyB⟩, hyneq⟩
  · rintro ⟨⟨hyC, hyB⟩, hyneq⟩
    have hyA : y ∈ A := hCA y hyC
    refine ⟨(XBOOLE_0.def3 A B y).mpr (Or.inl hyA), ?_⟩
    rw [FUNCT_4.th11 (fun h => hyB ((FUNCOP_1.th13 B x).1 ▸ h)), FUNCT_1.th18 hyA]
    exact ⟨hyC, hyneq⟩

/-- Mizar `FRECHET:17` — `x ∉ A → ((id A) +* (B --> x))⁻¹'{x} = B`. -/
theorem th17 {A B x : TarskiSet.{u}} (hxA : x ∉ A) :
    RELAT_1.invimage (FUNCT_4.override (RELAT_1.id A) (FUNCOP_1.mapsTo B x)) (TARSKI.singleton x) = B := by
  have hfg := FUNCT_4.override_isFunction (RELAT_1.id A) (FUNCOP_1.mapsTo B x)
  apply TARSKI.th1; intro y
  rw [invimage_iff hfg, th14, TARSKI.def1]
  constructor
  · rintro ⟨hyAB, hval⟩
    by_cases hyB : y ∈ B
    · exact hyB
    · have hyA : y ∈ A := ((XBOOLE_0.def3 A B y).mp hyAB).elim id (fun h => False.elim (hyB h))
      rw [FUNCT_4.th11 (fun h => hyB ((FUNCOP_1.th13 B x).1 ▸ h)), FUNCT_1.th18 hyA] at hval
      exact False.elim (hxA (hval ▸ hyA))
  · intro hyB
    refine ⟨(XBOOLE_0.def3 A B y).mpr (Or.inr hyB), ?_⟩
    rw [FUNCT_4.th13 ((FUNCOP_1.th13 B x).1.symm ▸ hyB), FUNCOP_1.th7 hyB]

/-- Mizar `FRECHET:18` — `C ⊆ A ∧ x ∉ A → ((id A) +* (B --> x))⁻¹'(C ∪ {x}) = C ∪ B`. -/
theorem th18 {A B C x : TarskiSet.{u}} (hCA : C ⊆ A) (hxA : x ∉ A) :
    RELAT_1.invimage (FUNCT_4.override (RELAT_1.id A) (FUNCOP_1.mapsTo B x)) (C ∪ TARSKI.singleton x) =
      C ∪ B := by
  have hfg := FUNCT_4.override_isFunction (RELAT_1.id A) (FUNCOP_1.mapsTo B x)
  apply TARSKI.th1; intro y
  rw [invimage_iff hfg, th14, XBOOLE_0.def3, XBOOLE_0.def3, XBOOLE_0.def3, TARSKI.def1]
  constructor
  · rintro ⟨hyAB, hval⟩
    by_cases hyB : y ∈ B
    · exact Or.inr hyB
    · have hyA : y ∈ A := hyAB.elim id (fun h => False.elim (hyB h))
      rw [FUNCT_4.th11 (fun h => hyB ((FUNCOP_1.th13 B x).1 ▸ h)), FUNCT_1.th18 hyA] at hval
      rcases hval with hyC | rfl
      · exact Or.inl hyC
      · exact False.elim (hxA hyA)
  · rintro (hyC | hyB)
    · by_cases hyB : y ∈ B
      · refine ⟨Or.inr hyB, Or.inr ?_⟩
        rw [FUNCT_4.th13 ((FUNCOP_1.th13 B x).1.symm ▸ hyB), FUNCOP_1.th7 hyB]
      · have hyA : y ∈ A := hCA y hyC
        refine ⟨Or.inl hyA, Or.inl ?_⟩
        rw [FUNCT_4.th11 (fun h => hyB ((FUNCOP_1.th13 B x).1 ▸ h)), FUNCT_1.th18 hyA]
        exact hyC
    · refine ⟨Or.inr hyB, Or.inr ?_⟩
      rw [FUNCT_4.th13 ((FUNCOP_1.th13 B x).1.symm ▸ hyB), FUNCOP_1.th7 hyB]

/-- Mizar `FRECHET:19` — `C ⊆ A ∧ x ∉ A → ((id A) +* (B --> x))⁻¹'(C \ {x}) = C \ B`. -/
theorem th19 {A B C x : TarskiSet.{u}} (hCA : C ⊆ A) (hxA : x ∉ A) :
    RELAT_1.invimage (FUNCT_4.override (RELAT_1.id A) (FUNCOP_1.mapsTo B x)) (C \ TARSKI.singleton x) =
      C \ B := by
  rw [th16 hCA]
  apply TARSKI.th1; intro y
  rw [XBOOLE_0.def5, XBOOLE_0.def5, TARSKI.def1]
  exact ⟨fun ⟨h, _⟩ => h, fun ⟨hyC, hyB⟩ => ⟨⟨hyC, hyB⟩, fun h => hxA (h ▸ hCA y hyC)⟩⟩

/-- Mizar `FRECHET:def 2` — first-countable topological space. -/
def isFirstCountable (T : PRE_TOPC.TopStruct.{u}) : Prop :=
  ∀ x, x ∈ T.carrier → ∃ B, YELLOW_8.isBasisAt T x B ∧ CARD_3.isCountable B

/-- Mizar `FRECHET:20` — every non-empty metric space is first-countable. -/
theorem th20 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M)
    (_hMne : M.carrier ≠ (∅ : TarskiSet.{u})) :
    isFirstCountable (PCOMPS_1.TopSpaceMetr M) :=
  fun x hx => ⟨Balls M x, Balls_isBasisAt hM hx, Balls_isCountable hM hx⟩

/-- Mizar `FRECHET:21` & registration — `R^1` is first-countable. -/
theorem R1_isFirstCountable : isFirstCountable TOPMETR.R1.{u} :=
  th20 METRIC_1.RealSpace_isMetrSpace.{u}.2 (fun h0 =>
    not_mem_empty (∅ : TarskiSet.{u}) (h0 ▸ NUMBERS.NAT_sub_REAL ∅ NUMBERS.zero_mem_NAT))

/-- Mizar `FRECHET:def 3` — sequence `S` converges to `x` in `T`. -/
def isConvergentTo (T : PRE_TOPC.TopStruct.{u}) (S x : TarskiSet.{u}) : Prop :=
  ∀ U, U ⊆ T.carrier → PRE_TOPC.isOpen T U → x ∈ U →
    ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m → FUNCT_1.apply S m ∈ U

/-- Mizar `FRECHET:22` — constant sequence `NAT --> x` converges to `x`. -/
theorem th22 {T : PRE_TOPC.TopStruct.{u}} (_hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {x S : TarskiSet.{u}} (_hx : x ∈ T.carrier) (hSeq : S = FUNCOP_1.mapsTo NUMBERS.NAT x) :
    isConvergentTo T S x := by
  intro U _ _ hxU
  refine ⟨∅, NUMBERS.zero_mem_NAT, fun m hm _ => ?_⟩
  rw [hSeq, FUNCOP_1.th7 hm]; exact hxU

/-- Mizar `FRECHET:def 4` — sequence `S` is convergent in `T`. -/
def isConvergent (T : PRE_TOPC.TopStruct.{u}) (S : TarskiSet.{u}) : Prop :=
  ∃ x, x ∈ T.carrier ∧ isConvergentTo T S x

/-- Mizar `FRECHET:def 5` — limit set `Lim S = { x ∈ T | S is_convergent_to x }`. -/
noncomputable def Lim (T : PRE_TOPC.TopStruct.{u}) (S : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep T.carrier (fun x => isConvergentTo T S x)

theorem def5 {T : PRE_TOPC.TopStruct.{u}} {S x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    x ∈ Lim T S ↔ isConvergentTo T S x := by
  unfold Lim; rw [AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

/-- Mizar `FRECHET:def 6` — Fréchet space. -/
def isFrechet (T : PRE_TOPC.TopStruct.{u}) : Prop :=
  ∀ A, A ⊆ T.carrier → ∀ x, x ∈ T.carrier → x ∈ PRE_TOPC.Cl T A →
    ∃ S, isSequenceOf S T.toOneSorted ∧ RELAT_1.rng S ⊆ A ∧ x ∈ Lim T S

/-- Mizar `FRECHET:def 7` — sequential space. -/
def isSequential (T : PRE_TOPC.TopStruct.{u}) : Prop :=
  ∀ A, A ⊆ T.carrier →
    (PRE_TOPC.isClosed T A ↔
      ∀ S, isSequenceOf S T.toOneSorted → isConvergent T S → RELAT_1.rng S ⊆ A → Lim T S ⊆ A)

/-- Mizar `FRECHET:23` & registration — every first-countable `TopSpace` is Fréchet. -/
theorem th23 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hfc : isFirstCountable T) :
    isFrechet T := by
  intro A hA x hx hxCl
  obtain ⟨B, hB, hBcnt⟩ := hfc x hx
  have hBne : B ≠ (∅ : TarskiSet.{u}) := th3 hT hTne hx hB
  obtain ⟨f, hf, hfrng⟩ := CARD_3.th96 hBne hBcnt
  have hfdom : RELAT_1.dom f = NUMBERS.NAT := hf.2.1 hBne
  -- Define nested open neighborhoods G(n) = ⋂_{k ≤ n} f(k)
  let G : TarskiSet.{u} → TarskiSet.{u} := fun n =>
    AXIOMS.sep T.carrier (fun y => ∀ k, k ∈ NUMBERS.NAT → k ≤ᵉ n → y ∈ FUNCT_1.apply f k)
  -- For each n ∈ NAT, G(n) is open and x ∈ G(n) (proved by induction on n!)
  have hG_open_x : ∀ n, ORDINAL1.isNatural n →
      G n ⊆ T.carrier ∧ PRE_TOPC.isOpen T (G n) ∧ x ∈ G n := by
    refine NAT_1.sch_Ind (fun n => G n ⊆ T.carrier ∧ PRE_TOPC.isOpen T (G n) ∧ x ∈ G n) ?_ ?_
    · -- Base case n = 0
      have hf0B : FUNCT_1.apply f ∅ ∈ B :=
        hfrng ▸ (FUNCT_1.def3 hf.1.1.2).mpr ⟨∅, hfdom.symm ▸ NUMBERS.zero_mem_NAT, rfl⟩
      have hf0_sub : FUNCT_1.apply f ∅ ⊆ T.carrier := (ZFMISC_1.def1 T.carrier _).mp (hB.1 _ hf0B)
      have hG0 : G ∅ = FUNCT_1.apply f ∅ := by
        apply TARSKI.th1; intro y
        change y ∈ AXIOMS.sep T.carrier _ ↔ _
        rw [AXIOMS.sep_iff]
        constructor
        · rintro ⟨_, hall⟩; exact hall ∅ NUMBERS.zero_mem_NAT (XXREAL_0.le_refl (realE zero_isReal))
        · intro hy; refine ⟨hf0_sub y hy, fun k hk hkle => ?_⟩
          have hk0 : k = ∅ := XXREAL_0.th1 (realE (nat_isReal ((ORDINAL1.def12 k).mpr hk)))
            (realE zero_isReal) hkle (NAT_1.th2 ((ORDINAL1.def12 k).mpr hk))
          rwa [hk0]
      rw [hG0]
      exact ⟨hf0_sub, YELLOW_8.th12 hB hf0B⟩
    · -- Step n → n + 1
      intro n hn ⟨hGn_sub, hGn_op, hxGn⟩
      have hnp1 := NAT_1.add_isNatural hn one_isNat
      have hfnp1B : FUNCT_1.apply f (n +ᶜ FUNCT_3.one) ∈ B :=
        hfrng ▸ (FUNCT_1.def3 hf.1.1.2).mpr ⟨n +ᶜ FUNCT_3.one,
          hfdom.symm ▸ (ORDINAL1.def12 _).mp hnp1, rfl⟩
      have ⟨hfn_op, hxfn⟩ := YELLOW_8.th12 hB hfnp1B
      have hGstep : G (n +ᶜ FUNCT_3.one) = G n ∩ FUNCT_1.apply f (n +ᶜ FUNCT_3.one) := by
        apply TARSKI.th1; intro y
        change y ∈ AXIOMS.sep T.carrier _ ↔ y ∈ AXIOMS.sep T.carrier _ ∩ _
        rw [XBOOLE_0.def4, AXIOMS.sep_iff, AXIOMS.sep_iff]
        constructor
        · rintro ⟨hyT, hall⟩
          refine ⟨⟨hyT, fun k hk hkn => hall k hk (XXREAL_0.th2
            (realE (nat_isReal ((ORDINAL1.def12 k).mpr hk))) (realE (nat_isReal hn))
            (realE (nat_isReal hnp1)) hkn (NAT_1.th11 hn one_isNat))⟩,
            hall (n +ᶜ FUNCT_3.one) ((ORDINAL1.def12 _).mp hnp1) (XXREAL_0.le_refl (realE (nat_isReal hnp1)))⟩
        · rintro ⟨⟨hyT, hall⟩, hy1⟩
          refine ⟨hyT, fun k hk hkn1 => ?_⟩
          have hkNat := (ORDINAL1.def12 k).mpr hk
          by_cases heq : k = n +ᶜ FUNCT_3.one
          · rwa [heq]
          · exact hall k hk ((NAT_1.th13 hkNat hn).mp ⟨hkn1, heq⟩)
      rw [hGstep]
      exact ⟨fun y hy => hGn_sub y ((XBOOLE_0.def4 _ _ y).mp hy).1,
        hT.2.2 _ _ hGn_sub ((ZFMISC_1.def1 T.carrier _).mp (hB.1 _ hfnp1B)) hGn_op hfn_op, (XBOOLE_0.def4 _ _ x).mpr ⟨hxGn, hxfn⟩⟩
  -- For each n ∈ NAT, A meets G n (since x ∈ Cl A and x ∈ G n open), so pick S.n ∈ A ∩ G n
  have hex_pt : ∀ n, n ∈ NUMBERS.NAT → ∃ y, y ∈ A ∩ G n := by
    intro n hn
    have ⟨hGn_sub, hGn_op, hxGn⟩ := hG_open_x n ((ORDINAL1.def12 n).mpr hn)
    have hmeet := ((PRE_TOPC.def7 hx).mp hxCl) (G n) hGn_sub hGn_op hxGn
    exact exists_mem_of_ne_empty hmeet
  open Classical in
  obtain ⟨S, hSfn, hSdom, hSapp⟩ := FUNCT_1.sch_Lambda NUMBERS.NAT
    (fun n => if h : n ∈ NUMBERS.NAT then Classical.choose (hex_pt n h) else x)
  have hSseq : isSequenceOf S T.toOneSorted := by
    refine ⟨⟨hSfn, fun p hp => ?_⟩, fun _ => hSdom, fun h0 => False.elim (hTne h0)⟩
    obtain ⟨n, y, rfl⟩ := hSfn.1 p hp
    have hn : n ∈ NUMBERS.NAT := hSdom ▸ (RELAT_1.dom_iff S n).mpr ⟨y, hp⟩
    have hy : y = FUNCT_1.apply S n := ((FUNCT_1.th1 hSfn.2).mp hp).2
    rw [hy, hSapp n hn, dite_eq_left hn]
    exact ZFMISC_1.th87.mpr ⟨hn, hA _ ((XBOOLE_0.def4 _ _ _).mp (Classical.choose_spec (hex_pt n hn))).1⟩
  have hSrng : RELAT_1.rng S ⊆ A := by
    intro y hy
    obtain ⟨n, hn_dom, rfl⟩ := (FUNCT_1.def3 hSfn.2).mp hy
    have hn : n ∈ NUMBERS.NAT := hSdom ▸ hn_dom
    rw [hSapp n hn, dite_eq_left hn]
    exact ((XBOOLE_0.def4 _ _ _).mp (Classical.choose_spec (hex_pt n hn))).1
  refine ⟨S, hSseq, hSrng, (def5 hx).mpr ?_⟩
  intro U hUT hUop hxU
  obtain ⟨V, hVB, hVU⟩ := YELLOW_8.th13 hB hUT hxU hUop
  obtain ⟨n, hn_dom, hfnV⟩ := (FUNCT_1.def3 hf.1.1.2).mp (hfrng.symm ▸ hVB)
  have hn : n ∈ NUMBERS.NAT := hfdom ▸ hn_dom
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  rw [hSapp m hm, dite_eq_left hm]
  have hGm : Classical.choose (hex_pt m hm) ∈ G m :=
    ((XBOOLE_0.def4 _ _ _).mp (Classical.choose_spec (hex_pt m hm))).2
  have hfn_mem : Classical.choose (hex_pt m hm) ∈ FUNCT_1.apply f n :=
    ((AXIOMS.sep_iff _ _ _).mp hGm).2 n hn hnm
  exact hVU _ (hfnV ▸ hfn_mem)

/-- Mizar `FRECHET:24` — if `A` is closed and `rng S ⊆ A`, then `Lim S ⊆ A`. -/
theorem th24 {T : PRE_TOPC.TopStruct.{u}} (_hT : PRE_TOPC.isTopSpace T)
    (_hTne : T.carrier ≠ (∅ : TarskiSet.{u})) {A S : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hAcl : PRE_TOPC.isClosed T A)
    (hS : isSequenceOf S T.toOneSorted) (hSrng : RELAT_1.rng S ⊆ A) :
    Lim T S ⊆ A := by
  have hSdom : RELAT_1.dom S = NUMBERS.NAT := hS.2.1 _hTne
  intro x hxLim
  have ⟨hxT, hconv⟩ := (AXIOMS.sep_iff _ _ x).mp hxLim
  have hxCl : x ∈ PRE_TOPC.Cl T A := by
    refine (PRE_TOPC.def7 hxT).mpr fun U hUT hUop hxU => ?_
    obtain ⟨n, hn, htail⟩ := hconv U hUT hUop hxU
    have hSnU : FUNCT_1.apply S n ∈ U := htail n hn (XXREAL_0.le_refl (realE (nat_isReal ((ORDINAL1.def12 n).mpr hn))))
    have hSnA : FUNCT_1.apply S n ∈ A :=
      hSrng _ ((FUNCT_1.def3 hS.1.1.2).mpr ⟨n, hSdom.symm ▸ hn, rfl⟩)
    exact fun h0 => not_mem_empty _ (h0 ▸ (XBOOLE_0.def4 A U _).mpr ⟨hSnA, hSnU⟩)
  rw [← (PRE_TOPC.th22 hA).1 hAcl]
  exact hxCl

/-- Mizar `FRECHET:25` — sufficient condition for a `TopSpace` to be sequential. -/
theorem th25 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (h : ∀ A, A ⊆ T.carrier →
      (∀ S, isSequenceOf S T.toOneSorted → isConvergent T S → RELAT_1.rng S ⊆ A → Lim T S ⊆ A) →
      PRE_TOPC.isClosed T A) :
    isSequential T :=
  fun A hA => ⟨fun hAcl _S hS _ hSrng => th24 hT hTne hA hAcl hS hSrng, h A hA⟩

/-- Mizar `FRECHET:26` & registration — every Fréchet `TopSpace` is sequential. -/
theorem th26 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hF : isFrechet T) :
    isSequential T := by
  refine th25 hT hTne fun A hA hseq => ?_
  refine (PRE_TOPC.th22 hA).2 hT (XBOOLE_0.def10.mpr ⟨?_, PRE_TOPC.th18 hA⟩)
  intro x hxCl
  have hxT : x ∈ T.carrier := PRE_TOPC.Cl_isSubset T A x hxCl
  obtain ⟨S, hS, hSrng, hxLim⟩ := hF A hA x hxT hxCl
  exact hseq S hS ⟨x, hxT, (def5 hxT).mp hxLim⟩ hSrng x hxLim


/-- Helper: regularity gives `x ∉ x` for any set `x`. -/
private theorem not_mem_self (x : TarskiSet.{u}) : x ∉ x := by
  intro hxx
  obtain ⟨Y, hYs, hdisj⟩ := TARSKI.regularity ((TARSKI.def1 x x).mpr rfl)
  have hYx : Y = x := (TARSKI.def1 x Y).mp hYs
  rw [hYx] at hdisj
  exact hdisj ⟨x, (TARSKI.def1 x x).mpr rfl, hxx⟩

/-- Helper: `REAL ∉ REAL`. -/
private theorem REAL_not_mem_REAL : (NUMBERS.REAL : TarskiSet.{u}) ∉ (NUMBERS.REAL : TarskiSet.{u}) :=
  not_mem_self NUMBERS.REAL

/-- Quotient map `qMap = (id REAL) +* (NAT --> REAL)` from `R^1` onto `REAL?`. -/
noncomputable def qMap : TarskiSet.{u} :=
  FUNCT_4.override (RELAT_1.id NUMBERS.REAL) (FUNCOP_1.mapsTo NUMBERS.NAT NUMBERS.REAL)

/-- Carrier of `REAL?`: `(REAL \ NAT) ∪ {REAL}`. -/
noncomputable def REAL_Q_carrier : TarskiSet.{u} :=
  (NUMBERS.REAL \ NUMBERS.NAT) ∪ TARSKI.singleton NUMBERS.REAL

theorem qMap_isFunctionOf :
    FUNCT_2.isFunctionOf qMap.{u} TOPMETR.R1.{u}.carrier REAL_Q_carrier.{u} := by
  have hNATne : (NUMBERS.NAT : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    not_mem_empty ∅ (h0 ▸ NUMBERS.zero_mem_NAT)
  have hCne : REAL_Q_carrier.{u} ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    not_mem_empty NUMBERS.REAL (h0 ▸ (XBOOLE_0.def3 _ _ NUMBERS.REAL).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))
  have hfn := FUNCT_4.override_isFunction (RELAT_1.id NUMBERS.REAL) (FUNCOP_1.mapsTo NUMBERS.NAT NUMBERS.REAL)
  have hdom : RELAT_1.dom qMap.{u} = NUMBERS.REAL := by
    unfold qMap; rw [th14]
    apply TARSKI.th1; intro x; rw [XBOOLE_0.def3]
    exact ⟨fun h => h.elim id (NUMBERS.NAT_sub_REAL x), fun h => Or.inl h⟩
  have hrng : RELAT_1.rng qMap.{u} = REAL_Q_carrier.{u} := th15 hNATne
  refine ⟨⟨hfn, fun p hp => ?_⟩, fun _ => hdom, fun h0 => False.elim (hCne h0)⟩
  obtain ⟨x, y, rfl⟩ := hfn.1 p hp
  exact ZFMISC_1.th87.mpr ⟨TOPMETR.th17.symm ▸ (hdom ▸ (RELAT_1.dom_iff qMap x).mpr ⟨y, hp⟩),
    hrng ▸ (XTUPLE_0.def5 qMap y).mpr ⟨x, hp⟩⟩

/-- Mizar `FRECHET:def 8` — the quotient topological space `REAL?` (`R^1 / NAT`). -/
noncomputable def REAL_Q : PRE_TOPC.TopStruct.{u} where
  toOneSorted := ⟨REAL_Q_carrier.{u}⟩
  topology := AXIOMS.sep (ZFMISC_1.bool REAL_Q_carrier.{u})
    (fun U => PRE_TOPC.isClosed TOPMETR.R1 (RELAT_1.invimage qMap (REAL_Q_carrier.{u} \ U)))
  topology_family := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1

theorem REAL_Q_closed_iff {A : TarskiSet.{u}} (hA : A ⊆ REAL_Q.{u}.carrier) :
    PRE_TOPC.isClosed REAL_Q A ↔ PRE_TOPC.isClosed TOPMETR.R1 (RELAT_1.invimage qMap A) := by
  change REAL_Q_carrier \ A ∈ AXIOMS.sep (ZFMISC_1.bool REAL_Q_carrier) _ ↔ _
  rw [AXIOMS.sep_iff]
  have hsub : REAL_Q_carrier \ A ⊆ REAL_Q_carrier := fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1
  have hcc : REAL_Q_carrier \ (REAL_Q_carrier \ A) = A := by
    apply TARSKI.th1; intro x; rw [XBOOLE_0.def5, XBOOLE_0.def5]
    exact ⟨fun ⟨hxC, hnot⟩ => Classical.byContradiction fun h => hnot ⟨hxC, h⟩,
      fun hxA => ⟨hA x hxA, fun ⟨_, hn⟩ => hn hxA⟩⟩
  rw [hcc]
  exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.def1 _ _).mpr hsub, h⟩⟩

/-- Registration: `REAL?` is a non-empty `TopSpace`. -/
theorem REAL_Q_nonempty : REAL_Q.{u}.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 =>
  not_mem_empty NUMBERS.REAL (h0 ▸ (XBOOLE_0.def3 _ _ NUMBERS.REAL).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))

theorem REAL_Q_isTopSpace : PRE_TOPC.isTopSpace REAL_Q.{u} :=
  th6 (PCOMPS_1.th33 METRIC_1.RealSpace.{u})
    REAL_Q_nonempty qMap_isFunctionOf (fun _ hA => REAL_Q_closed_iff hA)

theorem def8 :
    REAL_Q.{u}.carrier = (NUMBERS.REAL \ NUMBERS.NAT) ∪ TARSKI.singleton NUMBERS.REAL ∧
    ∃ f, FUNCT_2.isFunctionOf f TOPMETR.R1.{u}.carrier REAL_Q.{u}.carrier ∧
      f = qMap.{u} ∧
      ∀ A, A ⊆ REAL_Q.{u}.carrier →
        (PRE_TOPC.isClosed REAL_Q A ↔ PRE_TOPC.isClosed TOPMETR.R1 (RELAT_1.invimage f A)) :=
  ⟨rfl, qMap, qMap_isFunctionOf, rfl, fun _ hA => REAL_Q_closed_iff hA⟩

/-- Uniqueness of `REAL?` (`FRECHET:def 8`). -/
theorem def8_unique {X Y : PRE_TOPC.TopStruct.{u}}
    (hX : X.carrier = REAL_Q_carrier.{u} ∧
      ∀ A, A ⊆ X.carrier → (PRE_TOPC.isClosed X A ↔ PRE_TOPC.isClosed TOPMETR.R1 (RELAT_1.invimage qMap A)))
    (hY : Y.carrier = REAL_Q_carrier.{u} ∧
      ∀ A, A ⊆ Y.carrier → (PRE_TOPC.isClosed Y A ↔ PRE_TOPC.isClosed TOPMETR.R1 (RELAT_1.invimage qMap A))) :
    X.carrier = Y.carrier ∧ X.topology = Y.topology := by
  have hcar : X.carrier = Y.carrier := hX.1.trans hY.1.symm
  refine ⟨hcar, TARSKI.th1 fun U => ?_⟩
  constructor
  · intro hUX
    have hUsubX : U ⊆ X.carrier := (ZFMISC_1.def1 X.carrier U).mp (X.topology_family U hUX)
    have hUsubY : U ⊆ Y.carrier := hcar ▸ hUsubX
    have hclX : PRE_TOPC.isClosed X (X.carrier \ U) := (lm2 hUsubX).mp hUX
    have hclR := (hX.2 (X.carrier \ U) (fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1)).mp hclX
    have hclY : PRE_TOPC.isClosed Y (Y.carrier \ U) :=
      (hY.2 (Y.carrier \ U) (fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1)).mpr (hcar ▸ hclR)
    exact (lm2 hUsubY).mpr hclY
  · intro hUY
    have hUsubY : U ⊆ Y.carrier := (ZFMISC_1.def1 Y.carrier U).mp (Y.topology_family U hUY)
    have hUsubX : U ⊆ X.carrier := hcar.symm ▸ hUsubY
    have hclY : PRE_TOPC.isClosed Y (Y.carrier \ U) := (lm2 hUsubY).mp hUY
    have hclR := (hY.2 (Y.carrier \ U) (fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1)).mp hclY
    have hclX : PRE_TOPC.isClosed X (X.carrier \ U) :=
      (hX.2 (X.carrier \ U) (fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1)).mpr (hcar.symm ▸ hclR)
    exact (lm2 hUsubX).mpr hclX

/-- Mizar `FRECHET:Lm3` — `{REAL} ⊆ the carrier of REAL?`. -/
theorem lm3 : TARSKI.singleton NUMBERS.REAL ⊆ REAL_Q.{u}.carrier := fun x hx =>
  (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx)

/-- Mizar `FRECHET:27` — `REAL` is a point of `REAL?`. -/
theorem th27 : (NUMBERS.REAL : TarskiSet.{u}) ∈ REAL_Q.{u}.carrier :=
  lm3 NUMBERS.REAL ((TARSKI.def1 _ _).mpr rfl)

/-- Helper: `qMap ⁻¹' (REAL_Q.carrier \ A) = REAL \ qMap ⁻¹' A` for `A ⊆ REAL_Q.carrier`. -/
private theorem qMap_invimage_compl {A : TarskiSet.{u}} (_hA : A ⊆ REAL_Q.{u}.carrier) :
    RELAT_1.invimage qMap.{u} (REAL_Q.{u}.carrier \ A) =
      NUMBERS.REAL \ RELAT_1.invimage qMap.{u} A := by
  have hfn := qMap_isFunctionOf.{u}
  have hdom : RELAT_1.dom qMap.{u} = NUMBERS.REAL := hfn.2.1 REAL_Q_nonempty
  apply TARSKI.th1; intro x
  rw [invimage_iff hfn.1.1, XBOOLE_0.def5, XBOOLE_0.def5, invimage_iff hfn.1.1, hdom]
  constructor
  · rintro ⟨hxR, _, hnotA⟩; exact ⟨hxR, fun ⟨_, hA⟩ => hnotA hA⟩
  · rintro ⟨hxR, hnot⟩
    have hp := FUNCT_1.def2.1 (hdom.symm ▸ hxR)
    have hqC : FUNCT_1.apply qMap x ∈ REAL_Q.{u}.carrier := (ZFMISC_1.th87.mp (hfn.1.2 _ hp)).2
    exact ⟨hxR, hqC, fun hA => hnot ⟨hxR, hA⟩⟩

/-- Helper: `A` is open in `REAL?` iff `qMap ⁻¹' A` is open in `R^1`. -/
private theorem REAL_Q_open_iff {A : TarskiSet.{u}} (hA : A ⊆ REAL_Q.{u}.carrier) :
    PRE_TOPC.isOpen REAL_Q A ↔ PRE_TOPC.isOpen TOPMETR.R1 (RELAT_1.invimage qMap A) := by
  rw [lm2 hA, REAL_Q_closed_iff (fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1), qMap_invimage_compl hA]
  have hdom : RELAT_1.dom qMap.{u} = NUMBERS.REAL := qMap_isFunctionOf.2.1 REAL_Q_nonempty
  have hinv_sub : RELAT_1.invimage qMap A ⊆ TOPMETR.R1.{u}.carrier := fun x hx =>
    TOPMETR.th17.symm ▸ (hdom ▸ ((invimage_iff qMap_isFunctionOf.1.1).mp hx).1)
  exact (lm2 hinv_sub).symm

/-- Mizar `FRECHET:28` — open neighborhoods of `REAL` in `REAL?`. -/
theorem th28 {A : TarskiSet.{u}} (hA : A ⊆ REAL_Q.{u}.carrier) :
    (PRE_TOPC.isOpen REAL_Q A ∧ NUMBERS.REAL ∈ A) ↔
      ∃ O, O ⊆ TOPMETR.R1.{u}.carrier ∧ PRE_TOPC.isOpen TOPMETR.R1 O ∧
        NUMBERS.NAT ⊆ O ∧ A = (O \ NUMBERS.NAT) ∪ TARSKI.singleton NUMBERS.REAL := by
  have hRnot : (NUMBERS.REAL : TarskiSet.{u}) ∉ NUMBERS.REAL := REAL_not_mem_REAL
  constructor
  · rintro ⟨hAop, hRA⟩
    let C := A \ TARSKI.singleton NUMBERS.REAL
    have hCR : C ⊆ NUMBERS.REAL := fun x hx => by
      have ⟨hxA, hxnR⟩ := (XBOOLE_0.def5 _ _ x).mp hx
      rcases (XBOOLE_0.def3 _ _ x).mp (hA x hxA) with h1 | h2
      · exact ((XBOOLE_0.def5 _ _ x).mp h1).1
      · exact False.elim (hxnR h2)
    have hAeq : A = C ∪ TARSKI.singleton NUMBERS.REAL := by
      apply TARSKI.th1; intro x; rw [XBOOLE_0.def3, XBOOLE_0.def5]
      exact ⟨fun hxA => by
        by_cases h : x ∈ TARSKI.singleton NUMBERS.REAL
        · exact Or.inr h
        · exact Or.inl ⟨hxA, h⟩,
        fun h => h.elim (fun h1 => h1.1) (fun h2 => ((TARSKI.def1 _ _).mp h2) ▸ hRA)⟩
    let O := C ∪ NUMBERS.NAT
    have hOR : O ⊆ TOPMETR.R1.{u}.carrier := fun x hx =>
      ((XBOOLE_0.def3 _ _ x).mp hx).elim (hCR x) (NUMBERS.NAT_sub_REAL x)
    have hinv : RELAT_1.invimage qMap A = O := by
      rw [hAeq]; exact th18 hCR hRnot
    refine ⟨O, hOR, hinv ▸ (REAL_Q_open_iff hA).mp hAop,
      fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx), ?_⟩
    apply TARSKI.th1; intro x
    rw [hAeq, XBOOLE_0.def3, XBOOLE_0.def3]
    constructor
    · rintro (hxC | hxR)
      · left
        have ⟨hxA, hxnR⟩ := (XBOOLE_0.def5 A (TARSKI.singleton NUMBERS.REAL) x).mp hxC
        have hxnotN : x ∉ NUMBERS.NAT := by
          rcases (XBOOLE_0.def3 _ _ x).mp (hA x hxA) with h1 | h2
          · exact ((XBOOLE_0.def5 _ _ x).mp h1).2
          · exact False.elim (hxnR h2)
        exact (XBOOLE_0.def5 O NUMBERS.NAT x).mpr ⟨(XBOOLE_0.def3 C NUMBERS.NAT x).mpr (Or.inl hxC), hxnotN⟩
      · exact Or.inr hxR
    · rintro (hxON | hxR)
      · have ⟨hxO, hnotN⟩ := (XBOOLE_0.def5 O NUMBERS.NAT x).mp hxON
        rcases (XBOOLE_0.def3 C NUMBERS.NAT x).mp hxO with hxC | hxN
        · exact Or.inl hxC
        · exact False.elim (hnotN hxN)
      · exact Or.inr hxR
  · rintro ⟨O, hOR, hOop, hNO, rfl⟩
    have hCsub : O \ NUMBERS.NAT ⊆ NUMBERS.REAL := fun x hx => hOR x ((XBOOLE_0.def5 _ _ x).mp hx).1
    have hinv : RELAT_1.invimage qMap ((O \ NUMBERS.NAT) ∪ TARSKI.singleton NUMBERS.REAL) = O := by
      unfold qMap; rw [th18 hCsub hRnot]
      apply TARSKI.th1; intro x; rw [XBOOLE_0.def3, XBOOLE_0.def5]
      refine ⟨fun h => h.elim (fun h1 => h1.1) (hNO x), fun hxO => ?_⟩
      by_cases h : x ∈ NUMBERS.NAT
      · exact Or.inr h
      · exact Or.inl ⟨hxO, h⟩
    refine ⟨(REAL_Q_open_iff hA).mpr (hinv.symm ▸ hOop),
      (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))⟩

/-- Mizar `FRECHET:29` — subsets of `REAL?` not containing `REAL` are subsets of `R^1` disjoint from `NAT`. -/
theorem th29 (A : TarskiSet.{u}) :
    (A ⊆ REAL_Q.{u}.carrier ∧ NUMBERS.REAL ∉ A) ↔
      (A ⊆ TOPMETR.R1.{u}.carrier ∧ NUMBERS.NAT ∩ A = (∅ : TarskiSet.{u})) := by
  constructor
  · rintro ⟨hA, hnotR⟩
    refine ⟨fun x hx => ?_, TARSKI.th1 fun x => ⟨fun hx => ?_, fun hx => False.elim (not_mem_empty x hx)⟩⟩
    · rcases (XBOOLE_0.def3 _ _ x).mp (hA x hx) with h1 | h2
      · exact ((XBOOLE_0.def5 _ _ x).mp h1).1
      · exact False.elim (hnotR (((TARSKI.def1 _ _).mp h2) ▸ hx))
    · have ⟨hxN, hxA⟩ := (XBOOLE_0.def4 _ _ x).mp hx
      rcases (XBOOLE_0.def3 _ _ x).mp (hA x hxA) with h1 | h2
      · exact False.elim (((XBOOLE_0.def5 _ _ x).mp h1).2 hxN)
      · exact False.elim (hnotR (((TARSKI.def1 _ _).mp h2) ▸ hxA))
  · rintro ⟨hA, hdisj⟩
    refine ⟨fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((XBOOLE_0.def5 _ _ x).mpr ⟨hA x hx, fun hxN =>
      not_mem_empty x (hdisj ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxN, hx⟩)⟩)),
      fun hRA => REAL_not_mem_REAL (hA NUMBERS.REAL hRA)⟩

/-- Mizar `FRECHET:30` — open sets of `REAL?` not containing `REAL` coincide with open sets of `R^1` disjoint from `NAT`. -/
theorem th30 {A B : TarskiSet.{u}} (hA : A ⊆ TOPMETR.R1.{u}.carrier) (hB : B ⊆ REAL_Q.{u}.carrier)
    (hAB : A = B) :
    (NUMBERS.NAT ∩ A = (∅ : TarskiSet.{u}) ∧ PRE_TOPC.isOpen TOPMETR.R1 A) ↔
      (NUMBERS.REAL ∉ B ∧ PRE_TOPC.isOpen REAL_Q B) := by
  subst hAB
  have hinv_eq : NUMBERS.NAT ∩ A = (∅ : TarskiSet.{u}) → RELAT_1.invimage qMap A = A := by
    intro hdisj
    have hA' : A \ TARSKI.singleton NUMBERS.REAL = A := by
      apply TARSKI.th1; intro x; rw [XBOOLE_0.def5, TARSKI.def1]
      exact ⟨fun h => h.1, fun hxA => ⟨hxA, fun h => by have hr : x ∈ NUMBERS.REAL := hA x hxA; exact REAL_not_mem_REAL (h ▸ hr)⟩⟩
    have hAN : A \ NUMBERS.NAT = A := by
      apply TARSKI.th1; intro x; rw [XBOOLE_0.def5]
      exact ⟨fun h => h.1, fun hxA => ⟨hxA, fun hxN =>
        not_mem_empty x (hdisj ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hxN, hxA⟩)⟩⟩
    have hA_R : A ⊆ NUMBERS.REAL := hA
    have hinv_step := th19 (B := NUMBERS.NAT) hA_R REAL_not_mem_REAL
    rw [hA', hAN] at hinv_step; exact hinv_step
  constructor
  · rintro ⟨hdisj, hAop⟩
    exact ⟨((th29 A).mpr ⟨hA, hdisj⟩).2, (REAL_Q_open_iff hB).mpr ((hinv_eq hdisj).symm ▸ hAop)⟩
  · rintro ⟨hnotR, hAop⟩
    have hdisj := ((th29 A).mp ⟨hB, hnotR⟩).2
    exact ⟨hdisj, (hinv_eq hdisj) ▸ (REAL_Q_open_iff hB).mp hAop⟩

/-- Mizar `FRECHET:31` — `{REAL}` is closed in `REAL?`. -/
theorem th31 {A : TarskiSet.{u}} (hA : A ⊆ REAL_Q.{u}.carrier)
    (hAeq : A = TARSKI.singleton NUMBERS.REAL) :
    PRE_TOPC.isClosed REAL_Q A := by
  rw [REAL_Q_closed_iff hA, hAeq]; unfold qMap; rw [th17 REAL_not_mem_REAL]
  exact th10 NUMBERS.NAT_sub_REAL rfl

/-- Mizar `FRECHET:32` — `REAL?` is not first-countable. -/
theorem th32 : ¬ isFirstCountable REAL_Q.{u} := by
  intro hfc
  obtain ⟨B, hB, hBcnt⟩ := hfc NUMBERS.REAL th27
  have hBne : B ≠ (∅ : TarskiSet.{u}) := th3 REAL_Q_isTopSpace REAL_Q_nonempty th27 hB
  obtain ⟨f, hf, hfrng⟩ := CARD_3.th96 hBne hBcnt
  have hfdom : RELAT_1.dom f = NUMBERS.NAT := hf.2.1 hBne
  have hR1ne : TOPMETR.R1.{u}.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    not_mem_empty ∅ (h0 ▸ NUMBERS.NAT_sub_REAL ∅ NUMBERS.zero_mem_NAT)
  -- For each n ∈ NAT, pick a point y ∈ (f.n  {REAL}) ∩ ].n - 1/4, n + 1/4.[
  have hex_y : ∀ n, n ∈ NUMBERS.NAT →
      ∃ y, y ∈ NUMBERS.REAL ∧ y ∈ FUNCT_1.apply f n ∧ y ∉ NUMBERS.NAT ∧
        y ∈ XXREAL_1.openInt (n -ᶜ (FUNCT_3.one /ᶜ num4)) (n +ᶜ (FUNCT_3.one /ᶜ num4)) := by
    intro n hn
    have hfnB : FUNCT_1.apply f n ∈ B :=
      hfrng ▸ (FUNCT_1.def3 hf.1.1.2).mpr ⟨n, hfdom.symm ▸ hn, rfl⟩
    have hfn_sub : FUNCT_1.apply f n ⊆ REAL_Q.{u}.carrier := (ZFMISC_1.def1 _ _).mp (hB.1 _ hfnB)
    have ⟨hfn_op, hR_fn⟩ := YELLOW_8.th12 hB hfnB
    obtain ⟨O, hOR, hOop, hNO, hfn_eq⟩ := (th28 hfn_sub).mp ⟨hfn_op, hR_fn⟩
    obtain ⟨r, hr, hr0, hsubO⟩ := (th8 hOR).mp hOop n (hNO n hn)
    -- Let d = m / 2 > 0 where m = min(r, 1/4), and y = n + d
    have h2R : XREAL_0.isReal (FUNCT_3.one +ᶜ FUNCT_3.one) := nat_isReal two_isNat
    have h02 : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one +ᶜ FUNCT_3.one) :=
      lt_trans_e (realE zero_isReal) (realE one_isReal) (realE h2R)
        zero_lt_one (XREAL_1.lm9 one_isReal one_isReal zero_lt_one)
    have hm_ex : ∃ m, XREAL_0.isReal m ∧ (∅ : TarskiSet.{u}) <ᵉ m ∧ m ≤ᵉ r ∧ m ≤ᵉ (FUNCT_3.one /ᶜ num4) := by
      rcases XXREAL_0.le_connected (realE hr) (realE quarter_isReal) with h | h
      · exact ⟨r, hr, hr0, XXREAL_0.le_refl (realE hr), h⟩
      · exact ⟨FUNCT_3.one /ᶜ num4, quarter_isReal, zero_lt_quarter, h, XXREAL_0.le_refl (realE quarter_isReal)⟩
    obtain ⟨m, hmR, hm0, hm_le_r, hm_le_q⟩ := hm_ex
    let d := m /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one)
    have hdR : XREAL_0.isReal d := XREAL_0.div_isReal hmR h2R
    have hd0 : (∅ : TarskiSet.{u}) <ᵉ d := by
      have h0d : (∅ : TarskiSet.{u}) /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) = ∅ := zero_div_c (realC h2R)
      rw [← h0d]; exact XREAL_1.lm26 zero_isReal hmR h2R h02 hm0
    have hd_lt_m : d <ᵉ m := by
      have hm_lt_2m : m <ᵉ m *ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) := by
        rw [XCMPLX_1.th8 (realC hmR) (realC one_isReal) (realC one_isReal)]
        have hm1 : m *ᶜ FUNCT_3.one = m := by
          have h1 := XCMPLX_1.th60 (realC hmR) (fun h => hm0.2 h.symm)
          rw [← h1, XCMPLX_1.th74 (realC hmR) (realC hmR) (realC hmR),
              ← XCMPLX_1.lm9 (realC hmR) (realC hmR) (fun h => hm0.2 h.symm)]
        rw [hm1]; exact XREAL_1.lm9 hmR hmR hm0
      have hdiv := XREAL_1.lm26 hmR (XREAL_0.mul_isReal hmR h2R) h2R h02 hm_lt_2m
      rwa [← XCMPLX_1.lm9 (realC hmR) (realC h2R) (fun h => h02.2 h.symm)] at hdiv
    have hd_lt_r : d <ᵉ r := lt_of_lt_of_le_e (realE hdR) (realE hmR) (realE hr) hd_lt_m hm_le_r
    have hd_lt_q : d <ᵉ (FUNCT_3.one /ᶜ num4) :=
      lt_of_lt_of_le_e (realE hdR) (realE hmR) (realE quarter_isReal) hd_lt_m hm_le_q
    have hnNat := (ORDINAL1.def12 n).mpr hn
    have hnR := nat_isReal hnNat
    let y := n +ᶜ d
    have hyR : XREAL_0.isReal y := XREAL_0.add_isReal hnR hdR
    have hyn_gt : n <ᵉ y := XREAL_1.lm9 hdR hnR hd0
    -- y ∈ (n - r, n + r) ⊆ O
    have hy_in_nr : y ∈ XXREAL_1.openInt (n -ᶜ r) (n +ᶜ r) := by
      refine (XXREAL_1.th4 (realE hyR)).mpr ⟨?_, ?_⟩
      · have hnr_lt_n : (n -ᶜ r) <ᵉ n := by
          have := XREAL_1.lm9 hr (XREAL_0.sub_isReal hnR hr) hr0
          rwa [(XCMPLX_1.th27 (realC hnR) (realC hr)).symm] at this
        exact lt_trans_e (realE (XREAL_0.sub_isReal hnR hr)) (realE hnR) (realE hyR) hnr_lt_n hyn_gt
      · have := XREAL_1.lm8 hdR hr hnR hnR hd_lt_r (XXREAL_0.le_refl (realE hnR))
        rwa [XCMPLX_0.add_comm (realC hdR) (realC hnR), XCMPLX_0.add_comm (realC hr) (realC hnR)] at this
    -- y ∈ (n - 1/4, n + 1/4)
    have hy_in_nq : y ∈ XXREAL_1.openInt (n -ᶜ (FUNCT_3.one /ᶜ num4)) (n +ᶜ (FUNCT_3.one /ᶜ num4)) := by
      refine (XXREAL_1.th4 (realE hyR)).mpr ⟨?_, ?_⟩
      · have hnq_lt_n : (n -ᶜ (FUNCT_3.one /ᶜ num4)) <ᵉ n := by
          have := XREAL_1.lm9 quarter_isReal (XREAL_0.sub_isReal hnR quarter_isReal) zero_lt_quarter
          rwa [(XCMPLX_1.th27 (realC hnR) (realC quarter_isReal)).symm] at this
        exact lt_trans_e (realE (XREAL_0.sub_isReal hnR quarter_isReal)) (realE hnR) (realE hyR) hnq_lt_n hyn_gt
      · have := XREAL_1.lm8 hdR quarter_isReal hnR hnR hd_lt_q (XXREAL_0.le_refl (realE hnR))
        rwa [XCMPLX_0.add_comm (realC hdR) (realC hnR), XCMPLX_0.add_comm (realC quarter_isReal) (realC hnR)] at this
    -- y ∉ NAT since n < y < n + 1/4 < n + 1
    have hy_not_N : y ∉ NUMBERS.NAT := by
      intro hyN
      have hyNat := (ORDINAL1.def12 y).mpr hyN
      have hn1_le_y : (n +ᶜ FUNCT_3.one) ≤ᵉ y := nat_add_one_le hnNat hyNat hyn_gt
      have h14_lt_1 : (FUNCT_3.one /ᶜ num4) <ᵉ FUNCT_3.one := by
        have h1_lt_4 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ num4 := by
          have h12 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ (FUNCT_3.one +ᶜ FUNCT_3.one) :=
            XREAL_1.lm9 one_isReal one_isReal zero_lt_one
          exact lt_trans_e (realE one_isReal) (realE h2R) (realE num4_isReal) h12
            (XREAL_1.lm9 h2R h2R h02)
        have hdiv := XREAL_1.lm26 one_isReal num4_isReal num4_isReal zero_lt_num4 h1_lt_4
        rwa [XCMPLX_1.th60 (realC num4_isReal) (fun h => zero_lt_num4.2 h.symm)] at hdiv
      have hd_lt_1 : d <ᵉ FUNCT_3.one :=
        lt_trans_e (realE hdR) (realE quarter_isReal) (realE one_isReal) hd_lt_q h14_lt_1
      have hy_lt_n1 : y <ᵉ (n +ᶜ FUNCT_3.one) := by
        have := XREAL_1.lm8 hdR one_isReal hnR hnR hd_lt_1 (XXREAL_0.le_refl (realE hnR))
        rwa [XCMPLX_0.add_comm (realC hdR) (realC hnR), XCMPLX_0.add_comm (realC one_isReal) (realC hnR)] at this
      exact (lt_of_le_of_lt_e (realE (nat_isReal (NAT_1.add_isNatural hnNat one_isNat)))
        (realE hyR) (realE (nat_isReal (NAT_1.add_isNatural hnNat one_isNat))) hn1_le_y hy_lt_n1).2 rfl
    refine ⟨y, (XREAL_0.def1 y).mp hyR, ?_, hy_not_N, hy_in_nq⟩
    rw [hfn_eq]
    exact (XBOOLE_0.def3 _ _ y).mpr (Or.inl ((XBOOLE_0.def5 _ _ y).mpr ⟨hsubO y hy_in_nr, hy_not_N⟩))
  -- Build the diagonal sequence S
  open Classical in
  obtain ⟨S, hSfn, hSdom, hSapp⟩ := FUNCT_1.sch_Lambda NUMBERS.NAT
    (fun n => if h : n ∈ NUMBERS.NAT then Classical.choose (hex_y n h) else (∅ : TarskiSet.{u}))
  have hSseq : isSequenceOf S TOPMETR.R1.toOneSorted := by
    refine ⟨⟨hSfn, fun p hp => ?_⟩, fun _ => hSdom, fun h0 => False.elim (hR1ne h0)⟩
    obtain ⟨n, y, rfl⟩ := hSfn.1 p hp
    have hn : n ∈ NUMBERS.NAT := hSdom ▸ (RELAT_1.dom_iff S n).mpr ⟨y, hp⟩
    have hy : y = FUNCT_1.apply S n := ((FUNCT_1.th1 hSfn.2).mp hp).2
    rw [hy, hSapp n hn, dite_eq_left hn]
    exact ZFMISC_1.th87.mpr ⟨hn, (Classical.choose_spec (hex_y n hn)).1⟩
  have hScl : PRE_TOPC.isClosed TOPMETR.R1 (RELAT_1.rng S) := by
    refine th9 hSseq fun n hn => ?_
    rw [hSapp n hn, dite_eq_left hn]
    exact (Classical.choose_spec (hex_y n hn)).2.2.2
  -- W = ((REAL  rng S)  NAT) ∪ {REAL} is an open neighborhood of REAL in REAL?
  let O := TOPMETR.R1.{u}.carrier \ RELAT_1.rng S
  have hOR : O ⊆ TOPMETR.R1.{u}.carrier := fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1
  have hNO : NUMBERS.NAT ⊆ O := fun n hn => (XBOOLE_0.def5 _ _ n).mpr ⟨NUMBERS.NAT_sub_REAL n hn, fun hnrng => by
    obtain ⟨k, hk_dom, hSk⟩ := (FUNCT_1.def3 hSfn.2).mp hnrng
    have hk : k ∈ NUMBERS.NAT := hSdom ▸ hk_dom
    rw [hSapp k hk, dite_eq_left hk] at hSk
    exact (Classical.choose_spec (hex_y k hk)).2.2.1 (hSk ▸ hn)⟩
  let W := (O \ NUMBERS.NAT) ∪ TARSKI.singleton NUMBERS.REAL
  have hWsub : W ⊆ REAL_Q.{u}.carrier := fun x hx => by
    rcases (XBOOLE_0.def3 _ _ x).mp hx with h1 | h2
    · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((XBOOLE_0.def5 _ _ x).mpr
        ⟨hOR x ((XBOOLE_0.def5 _ _ x).mp h1).1, ((XBOOLE_0.def5 _ _ x).mp h1).2⟩))
    · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr h2)
  have ⟨hWop, hRW⟩ := (th28 hWsub).mpr ⟨O, hOR, hScl, hNO, rfl⟩
  obtain ⟨V, hVB, hVW⟩ := YELLOW_8.th13 hB hWsub hRW hWop
  obtain ⟨n, hn_dom, hfnV⟩ := (FUNCT_1.def3 hf.1.1.2).mp (hfrng.symm ▸ hVB)
  have hn : n ∈ NUMBERS.NAT := hfdom ▸ hn_dom
  have hSn_in_V : FUNCT_1.apply S n ∈ V := by
    rw [hfnV, hSapp n hn, dite_eq_left hn]
    exact (Classical.choose_spec (hex_y n hn)).2.1
  have hSn_in_W : FUNCT_1.apply S n ∈ W := hVW _ hSn_in_V
  rcases (XBOOLE_0.def3 _ _ _).mp hSn_in_W with h1 | h2
  · have hSnO : FUNCT_1.apply S n ∈ O := ((XBOOLE_0.def5 _ _ _).mp h1).1
    exact ((XBOOLE_0.def5 _ _ _).mp hSnO).2 ((FUNCT_1.def3 hSfn.2).mpr ⟨n, hSdom.symm ▸ hn, rfl⟩)
  · have hSnR : FUNCT_1.apply S n = NUMBERS.REAL := (TARSKI.def1 _ _).mp h2
    have hSn_real : FUNCT_1.apply S n ∈ NUMBERS.REAL := by
      rw [hSapp n hn, dite_eq_left hn]; exact (Classical.choose_spec (hex_y n hn)).1
    exact REAL_not_mem_REAL (hSnR ▸ hSn_real)

/-- Mizar `FRECHET:33` — `REAL?` is a Fréchet space. -/
theorem th33 : isFrechet REAL_Q.{u} := by
  have hR1top : PRE_TOPC.isTopSpace TOPMETR.R1.{u} :=
    PCOMPS_1.th33 METRIC_1.RealSpace.{u}
  have hR1ne : TOPMETR.R1.{u}.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    not_mem_empty ∅ (h0 ▸ NUMBERS.NAT_sub_REAL ∅ NUMBERS.zero_mem_NAT)
  have hR1fr : isFrechet TOPMETR.R1.{u} := th23 hR1top hR1ne R1_isFirstCountable
  intro A hA x hx hxCl
  by_cases hxR : x = NUMBERS.REAL
  · -- Case x = REAL
    subst hxR
    by_cases hRA : NUMBERS.REAL ∈ A
    · -- Constant sequence NAT --> REAL
      let S := FUNCOP_1.mapsTo NUMBERS.NAT NUMBERS.REAL
      have hSseq : isSequenceOf S REAL_Q.toOneSorted := by
        refine ⟨⟨FUNCOP_1.mapsTo_isFunction _ _, fun p hp => ?_⟩,
          fun _ => (FUNCOP_1.th13 _ _).1, fun h0 => False.elim (REAL_Q_nonempty h0)⟩
        obtain ⟨n, y, rfl⟩ := (FUNCOP_1.mapsTo_isFunction NUMBERS.NAT NUMBERS.REAL).1 p hp
        have hn : n ∈ NUMBERS.NAT := (FUNCOP_1.th13 NUMBERS.NAT NUMBERS.REAL).1 ▸ (RELAT_1.dom_iff S n).mpr ⟨y, hp⟩
        have hy : y = NUMBERS.REAL := by
          have := ((FUNCT_1.th1 (FUNCOP_1.mapsTo_isFunction NUMBERS.NAT NUMBERS.REAL).2).mp hp).2
          rw [this]; exact FUNCOP_1.th7 hn
        rw [hy]; exact ZFMISC_1.th87.mpr ⟨hn, th27⟩
      have hSrng : RELAT_1.rng S ⊆ A := by
        intro y hy
        obtain ⟨n, hn_dom, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction _ _).2).mp hy
        rw [FUNCOP_1.th7 ((FUNCOP_1.th13 NUMBERS.NAT NUMBERS.REAL).1 ▸ hn_dom)]
        exact hRA
      exact ⟨S, hSseq, hSrng, (def5 th27).mpr (th22 REAL_Q_nonempty th27 rfl)⟩
    · -- REAL ∉ A, so A ⊆ R^1 and NAT ∩ A = ∅
      have ⟨hAR, hdisj⟩ := (th29 A).mp ⟨hA, hRA⟩
      -- There must be some n ∈ NAT with n ∈ Cl R^1 A
      have hex_n : ∃ n, n ∈ NUMBERS.NAT ∧ n ∈ PRE_TOPC.Cl TOPMETR.R1 A := by
        refine Classical.byContradiction fun hno => ?_
        let O := TOPMETR.R1.{u}.carrier \ PRE_TOPC.Cl TOPMETR.R1 A
        have hOR : O ⊆ TOPMETR.R1.{u}.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
        have hOop : PRE_TOPC.isOpen TOPMETR.R1 O := by
          let F := AXIOMS.sep (ZFMISC_1.bool TOPMETR.R1.{u}.carrier) (fun U => PRE_TOPC.isOpen TOPMETR.R1 U ∧ U ⊆ O)
          have hOF : O = TARSKI.union F := by
            apply TARSKI.th1; intro z
            rw [TARSKI.def4]
            constructor
            · intro hzO
              have ⟨hzR, hznotCl⟩ := (XBOOLE_0.def5 _ _ z).mp hzO
              have hnotAll : ¬ (∀ U, U ⊆ TOPMETR.R1.{u}.carrier → PRE_TOPC.isOpen TOPMETR.R1 U → z ∈ U → ¬ XBOOLE_0.misses A U) :=
                fun hall => hznotCl ((PRE_TOPC.def7 hzR).mpr hall)
              have hexU : ∃ U, U ⊆ TOPMETR.R1.{u}.carrier ∧ PRE_TOPC.isOpen TOPMETR.R1 U ∧ z ∈ U ∧ XBOOLE_0.misses A U :=
                Classical.byContradiction fun hno => hnotAll fun U hUR hUop hzU hmiss => hno ⟨U, hUR, hUop, hzU, hmiss⟩
              obtain ⟨U, hUR, hUop, hzU, hmiss⟩ := hexU
              have hUO : U ⊆ O := fun w hw => (XBOOLE_0.def5 _ _ w).mpr ⟨hUR w hw, fun hwCl =>
                ((PRE_TOPC.def7 (hUR w hw)).mp hwCl) U hUR hUop hw hmiss⟩
              exact ⟨U, hzU, (AXIOMS.sep_iff _ _ U).mpr ⟨(ZFMISC_1.def1 _ _).mpr hUR, hUop, hUO⟩⟩
            · rintro ⟨U, hzU, hUF⟩; exact ((AXIOMS.sep_iff _ _ U).mp hUF).2.2 z hzU
          rw [hOF]; exact hR1top.2.1 F (fun U hUF => ((AXIOMS.sep_iff _ _ U).mp hUF).1) (fun U hUF => ((AXIOMS.sep_iff _ _ U).mp hUF).2.1)
        have hNO : NUMBERS.NAT ⊆ O := fun n hn =>
          (XBOOLE_0.def5 _ _ n).mpr ⟨NUMBERS.NAT_sub_REAL n hn, fun hnCl => hno ⟨n, hn, hnCl⟩⟩
        let W := (O \ NUMBERS.NAT) ∪ TARSKI.singleton NUMBERS.REAL
        have hWsub : W ⊆ REAL_Q.{u}.carrier := fun z hz => by
          rcases (XBOOLE_0.def3 _ _ z).mp hz with h1 | h2
          · exact (XBOOLE_0.def3 _ _ z).mpr (Or.inl ((XBOOLE_0.def5 _ _ z).mpr
              ⟨hOR z ((XBOOLE_0.def5 _ _ z).mp h1).1, ((XBOOLE_0.def5 _ _ z).mp h1).2⟩))
          · exact (XBOOLE_0.def3 _ _ z).mpr (Or.inr h2)
        have ⟨hWop, hRW⟩ := (th28 hWsub).mpr ⟨O, hOR, hOop, hNO, rfl⟩
        have hmeet := ((PRE_TOPC.def7 th27).mp hxCl) W hWsub hWop hRW
        obtain ⟨z, hz⟩ := exists_mem_of_ne_empty hmeet
        have ⟨hzA, hzW⟩ := (XBOOLE_0.def4 A W z).mp hz
        rcases (XBOOLE_0.def3 _ _ z).mp hzW with h1 | h2
        · have hzO : z ∈ O := ((XBOOLE_0.def5 _ _ z).mp h1).1
          exact ((XBOOLE_0.def5 _ _ z).mp hzO).2 (PRE_TOPC.th18 hAR z hzA)
        · exact hRA (((TARSKI.def1 _ _).mp h2) ▸ hzA)
      obtain ⟨n, hn, hnCl⟩ := hex_n
      obtain ⟨S, hS_R1, hSrng, hnLim⟩ := hR1fr A hAR n (NUMBERS.NAT_sub_REAL n hn) hnCl
      have hS_Q : isSequenceOf S REAL_Q.toOneSorted :=
        th2 hR1ne hS_R1 (XBOOLE_1.th1 hSrng hA)
      have hSdom : RELAT_1.dom S = NUMBERS.NAT := hS_R1.2.1 hR1ne
      refine ⟨S, hS_Q, hSrng, (def5 th27).mpr ?_⟩
      intro W hWsub hWop hRW
      obtain ⟨O, hOR, hOop, hNO, hWeq⟩ := (th28 hWsub).mp ⟨hWop, hRW⟩
      obtain ⟨k, hk, htail⟩ := (def5 (NUMBERS.NAT_sub_REAL n hn)).mp hnLim O hOR hOop (hNO n hn)
      refine ⟨k, hk, fun m hm hkm => ?_⟩
      rw [hWeq]
      have hSmO := htail m hm hkm
      have hSmA : FUNCT_1.apply S m ∈ A :=
        hSrng _ ((FUNCT_1.def3 hS_R1.1.1.2).mpr ⟨m, hSdom.symm ▸ hm, rfl⟩)
      have hSmnotN : FUNCT_1.apply S m ∉ NUMBERS.NAT := fun hN =>
        not_mem_empty _ (hdisj ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hN, hSmA⟩)
      exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def5 _ _ _).mpr ⟨hSmO, hSmnotN⟩))
  · -- Case x ≠ REAL, so x ∈ REAL  NAT
    have hxRN : x ∈ NUMBERS.REAL \ NUMBERS.NAT := by
      rcases (XBOOLE_0.def3 _ _ x).mp hx with h1 | h2
      · exact h1
      · exact False.elim (hxR ((TARSKI.def1 _ _).mp h2))
    have ⟨hxReal, hxnotN⟩ := (XBOOLE_0.def5 _ _ x).mp hxRN
    let A' := A \ TARSKI.singleton NUMBERS.REAL
    have hA'_subQ : A' ⊆ REAL_Q.{u}.carrier := fun z hz => hA z ((XBOOLE_0.def5 _ _ z).mp hz).1
    have hA'_notR : NUMBERS.REAL ∉ A' := fun h =>
      ((XBOOLE_0.def5 _ _ _).mp h).2 ((TARSKI.def1 _ _).mpr rfl)
    have ⟨hA'R, _⟩ := (th29 A').mp ⟨hA'_subQ, hA'_notR⟩
    have hxCl_R1 : x ∈ PRE_TOPC.Cl TOPMETR.R1 A' := by
      refine (PRE_TOPC.def7 hxReal).mpr fun U hUR hUop hxU => ?_
      have hUN_subR : U \ NUMBERS.NAT ⊆ TOPMETR.R1.{u}.carrier := fun z hz => hUR z ((XBOOLE_0.def5 _ _ z).mp hz).1
      have hUN_opR : PRE_TOPC.isOpen TOPMETR.R1 (U \ NUMBERS.NAT) :=
        th4 hR1top hUR NUMBERS.NAT_sub_REAL hUop (th10 NUMBERS.NAT_sub_REAL rfl)
      have hUN_disj : NUMBERS.NAT ∩ (U \ NUMBERS.NAT) = (∅ : TarskiSet.{u}) := by
        apply TARSKI.th1; intro z; rw [XBOOLE_0.def4, XBOOLE_0.def5]
        exact ⟨fun ⟨h1, _, h2⟩ => False.elim (h2 h1), fun h => False.elim (not_mem_empty z h)⟩
      have hUN_subQ : U \ NUMBERS.NAT ⊆ REAL_Q.{u}.carrier := ((th29 _).mpr ⟨hUN_subR, hUN_disj⟩).1
      have ⟨_, hUN_opQ⟩ := (th30 hUN_subR hUN_subQ rfl).mp ⟨hUN_disj, hUN_opR⟩
      have hxUN : x ∈ U \ NUMBERS.NAT := (XBOOLE_0.def5 _ _ x).mpr ⟨hxU, hxnotN⟩
      have hmeet := ((PRE_TOPC.def7 hx).mp hxCl) (U \ NUMBERS.NAT) hUN_subQ hUN_opQ hxUN
      obtain ⟨z, hz⟩ := exists_mem_of_ne_empty hmeet
      have ⟨hzA, hzUN⟩ := (XBOOLE_0.def4 A (U \ NUMBERS.NAT) z).mp hz
      have hzU : z ∈ U := ((XBOOLE_0.def5 _ _ z).mp hzUN).1
      have hznotR : z ∉ TARSKI.singleton NUMBERS.REAL := fun h => by
        have hzr : z ∈ NUMBERS.REAL := hUR z hzU
        exact REAL_not_mem_REAL (((TARSKI.def1 _ _).mp h) ▸ hzr)
      exact fun h0 => not_mem_empty z (h0 ▸ (XBOOLE_0.def4 A' U z).mpr ⟨(XBOOLE_0.def5 _ _ z).mpr ⟨hzA, hznotR⟩, hzU⟩)
    obtain ⟨S, hS_R1, hSrng', hxLim⟩ := hR1fr A' hA'R x hxReal hxCl_R1
    have hSrng : RELAT_1.rng S ⊆ A := fun z hz => ((XBOOLE_0.def5 _ _ z).mp (hSrng' z hz)).1
    have hS_Q : isSequenceOf S REAL_Q.toOneSorted := th2 hR1ne hS_R1 (XBOOLE_1.th1 hSrng hA)
    refine ⟨S, hS_Q, hSrng, (def5 hx).mpr ?_⟩
    intro W hWsub hWop hxW
    let V := W \ TARSKI.singleton NUMBERS.REAL
    have hVsubQ : V ⊆ REAL_Q.{u}.carrier := fun z hz => hWsub z ((XBOOLE_0.def5 _ _ z).mp hz).1
    have hVopQ : PRE_TOPC.isOpen REAL_Q V :=
      th4 REAL_Q_isTopSpace hWsub lm3 hWop (th31 lm3 rfl)
    have hVnotR : NUMBERS.REAL ∉ V := fun h => ((XBOOLE_0.def5 _ _ _).mp h).2 ((TARSKI.def1 _ _).mpr rfl)
    have ⟨hVsubR, _⟩ := (th29 V).mp ⟨hVsubQ, hVnotR⟩
    have ⟨_, hVopR⟩ := (th30 hVsubR hVsubQ rfl).mpr ⟨hVnotR, hVopQ⟩
    have hxV : x ∈ V := (XBOOLE_0.def5 _ _ x).mpr ⟨hxW, fun h => hxR ((TARSKI.def1 _ _).mp h)⟩
    obtain ⟨k, hk, htail⟩ := (def5 hxReal).mp hxLim V hVsubR hVopR hxV
    exact ⟨k, hk, fun m hm hkm => ((XBOOLE_0.def5 _ _ _).mp (htail m hm hkm)).1⟩

/-- Mizar `FRECHET:34` (unnamed theorem after `Th33`) — not every Fréchet space is first-countable. -/
theorem th34 :
    ¬ (∀ T : PRE_TOPC.TopStruct.{u}, PRE_TOPC.isTopSpace T → T.carrier ≠ (∅ : TarskiSet.{u}) →
        isFrechet T → isFirstCountable T) :=
  fun h => th32 (h REAL_Q REAL_Q_isTopSpace REAL_Q_nonempty th33)

/-- Mizar `FRECHET:35` (auxiliary theorem) — if `f` tolerates `g`, then `rng(f +* g) = rng f ∪ rng g`. -/
theorem th35 {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (htol : PARTFUN1.tolerates f g) :
    RELAT_1.rng (FUNCT_4.override f g) = RELAT_1.rng f ∪ RELAT_1.rng g := by
  have hfg := FUNCT_4.override_isFunction f g
  have hdom := FUNCT_4.override_dom f g
  apply TARSKI.th1; intro y
  rw [FUNCT_1.def3 hfg.2, XBOOLE_0.def3, FUNCT_1.def3 hf.2, FUNCT_1.def3 hg.2]
  constructor
  · rintro ⟨x, hxd, rfl⟩
    rw [hdom, XBOOLE_0.def3] at hxd
    by_cases hxg : x ∈ RELAT_1.dom g
    · exact Or.inr ⟨x, hxg, FUNCT_4.th13 hxg⟩
    · rcases hxd with hxf | hxg'
      · exact Or.inl ⟨x, hxf, FUNCT_4.th11 hxg⟩
      · exact False.elim (hxg hxg')
  · rintro (⟨x, hxf, rfl⟩ | ⟨x, hxg, rfl⟩)
    · refine ⟨x, hdom.symm ▸ (XBOOLE_0.def3 _ _ x).mpr (Or.inl hxf), ?_⟩
      by_cases hxg : x ∈ RELAT_1.dom g
      · rw [FUNCT_4.th13 hxg]
        exact htol x ((XBOOLE_0.def4 _ _ x).mpr ⟨hxf, hxg⟩)
      · rw [FUNCT_4.th11 hxg]
    · exact ⟨x, hdom.symm ▸ (XBOOLE_0.def3 _ _ x).mpr (Or.inr hxg), (FUNCT_4.th13 hxg).symm⟩

/-- Mizar `FRECHET:36` (auxiliary theorem) — Archimedean `1/n < r` (restatement of `Lm1`). -/
theorem th36 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr0 : (∅ : TarskiSet.{u}) <ᵉ r) :
    ∃ n, n ∈ NUMBERS.NAT ∧ (FUNCT_3.one /ᶜ n) <ᵉ r ∧ (∅ : TarskiSet.{u}) <ᵉ n :=
  lm1 hr hr0

end FRECHET
