module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.XXREAL_0
public import MizarCCL.NAT_1
public import MizarCCL.CARD_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_3
public import MizarCCL.FINSEQ_4
public import MizarCCL.FINSEQ_5
public import MizarCCL.RFINSEQ
public import MizarCCL.PRE_TOPC
public import MizarCCL.COMPTS_1
public import MizarCCL.RLTOPSP1
public import MizarCCL.EUCLID
public import MizarCCL.TOPREAL1
public import MizarCCL.TOPREAL3
public import MizarCCL.TOPREAL4
public import MizarCCL.SPPOL_1

/-!
# SPPOL_2: Special Polygons

Mizar article `SPPOL_2` by Czesław Byliński and Yatsuka Nakamura (1995).
Formalizes `LSeg` and `L~` algebra under `Rev`, `|n`, `/^n`, `^`, `-:p`, `:-p`,
and `Ins`; preservation of `unfolded`, `s.n.c.`, `special`, and `being_S-Seq`;
the `p1, p2 split P` predicate and arbitrary two-point splitting of special polygons;
axis-aligned rectangles `[.r1, r2, r1', r2'.]`; and compactness of `being_S-P_arc`
and `Special_polygon_in_R2`.
-/

@[expose] public section

namespace SPPOL_2

open TARSKI XBOOLE_0

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " ^ᶠ " => FINSEQ_1.concat

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun hx => XBOOLE_0.emptySet_empty ⟨x, hx⟩

private theorem zero_isNat : ORDINAL1.isNatural (∅ : TarskiSet.{u}) := ORDINAL1.empty_isNatural
private theorem one_eq_num1 : (FUNCT_3.one : TarskiSet.{u}) = CARD_1.num1 := by
  rw [CARD_1.th49, CARD_1.num0]; rfl
private theorem one_isNat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_num1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural
private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  (XREAL_0.def1 _).mpr (NUMBERS.NAT_sub_REAL _ zero_isNat)
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  (XREAL_0.def1 _).mpr (NUMBERS.NAT_sub_REAL _ one_isNat)
private theorem two_isReal : XREAL_0.isReal (CARD_1.num2 : TarskiSet.{u}) :=
  (XREAL_0.def1 _).mpr (NUMBERS.NAT_sub_REAL _ EUCLID.two_isNatural)
private theorem nat_isReal {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) : XREAL_0.isReal k :=
  (XREAL_0.def1 _).mpr (NUMBERS.NAT_sub_REAL _ hk)
private theorem realC {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  XREAL_0.real_isComplex hx
private theorem realE {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  XREAL_0.real_isExtReal hx

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨NAT_1.th2 one_isNat, fun h => not_mem_empty (∅ : TarskiSet.{u})
    (by have : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})).mpr rfl
        rwa [← h] at this)⟩

private theorem one_add_one : (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one = CARD_1.num2 := by
  have h := NAT_1.th38 (ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural)
  have h1 : ORDINAL1.succ (∅ : TarskiSet.{u}) = FUNCT_3.one := by rw [one_eq_num1]; rfl
  have h2 : CARD_1.num2 = ORDINAL1.succ (ORDINAL1.succ (∅ : TarskiSet.{u})) := rfl
  rw [h2, h, h1]

private theorem add_zero_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ (∅ : TarskiSet.{u}) = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 (realC ha)
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs zero_isReal zero_isReal,
      ARYTM_0.th11 hr zero_isReal rfl, ARYTM_0.th11 hs zero_isReal rfl]

private theorem zero_add_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (realC zero_isReal) (realC ha)]; exact add_zero_c ha

private theorem singleton_len (p : TarskiSet.{u}) : FINSEQ_1.len (FINSEQ_1.singletonSeq p) = FUNCT_3.one :=
  ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence p)).mp rfl).1

private theorem singleton_apply_one (p : TarskiSet.{u}) :
    PARTFUN1.apply_at (FINSEQ_1.singletonSeq p) FUNCT_3.one = p :=
  ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence p)).mp rfl).2

private theorem mul_one_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ FUNCT_3.one = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 (realC ha)
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ARYTM_0.mkComplex FUNCT_3.one ∅ :=
    ((ARYTM_0.def5 FUNCT_3.one ∅).1 rfl).symm
  rw [h1, XCMPLX_0.mul_mkComplex hr hs one_isReal zero_isReal,
      ARYTM_0.th19 hr one_isReal rfl, ARYTM_0.th12 hs zero_isReal rfl,
      ARYTM_0.th12 hr zero_isReal rfl, ARYTM_0.th19 hs one_isReal rfl,
      ARYTM_0.opp_zero, ARYTM_0.th11 hr zero_isReal rfl,
      ARYTM_0.add_comm zero_isReal hs, ARYTM_0.th11 hs zero_isReal rfl]

private theorem one_mul_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_comm (realC one_isReal) (realC ha)]; exact mul_one_c ha

private theorem mul_zero_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ (∅ : TarskiSet.{u}) = ∅ := by
  have h : a *ᶜ (∅ : TarskiSet.{u}) = a *ᶜ ((∅ : TarskiSet.{u}) +ᶜ (∅ : TarskiSet.{u})) := by
    rw [add_zero_c zero_isReal]
  rw [XCMPLX_1.th8 (realC ha) (realC zero_isReal) (realC zero_isReal)] at h
  have hz := XCMPLX_0.mul_isComplex (realC ha) (realC zero_isReal)
  have h2 := congrArg (· -ᶜ (a *ᶜ (∅ : TarskiSet.{u}))) h
  rw [XCMPLX_1.th14 hz, (XCMPLX_1.th26 hz hz).symm] at h2
  exact h2.symm

private theorem zero_mul_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) *ᶜ a = ∅ := by
  rw [XCMPLX_0.mul_comm (realC zero_isReal) (realC ha)]; exact mul_zero_c ha

private theorem sub_zero_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    a -ᶜ (∅ : TarskiSet.{u}) = a := by
  have h := XCMPLX_1.th26 (realC ha) (realC zero_isReal)
  rw [add_zero_c ha] at h; exact h.symm

private theorem le_succ_nat {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    i ≤ᵉ i +ᶜ FUNCT_3.one := by
  rw [XCMPLX_0.add_comm (realC (nat_isReal hi)) (realC one_isReal)]
  exact XREAL_1.th31 one_isReal (nat_isReal hi) zero_lt_one.1

private theorem nat_zero_le {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    (∅ : TarskiSet.{u}) ≤ᵉ i := NAT_1.th2 hi

private theorem one_le_of_pos_nat {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hne : i ≠ (∅ : TarskiSet.{u})) : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i := by
  refine Classical.byContradiction fun hnot => ?_
  have hlt : i <ᵉ FUNCT_3.one := by
    rcases XXREAL_0.le_connected (realE one_isReal) (realE (nat_isReal hi)) with hle | hge
    · exact False.elim (hnot hle)
    · exact ⟨hge, fun heq => hnot (heq ▸ XXREAL_0.le_refl (realE (nat_isReal hi)))⟩
  exact hne (NAT_1.th14 hi hlt)

private theorem nat_succ_le_of_lt {i j : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j) (h : i <ᵉ j) :
    i +ᶜ FUNCT_3.one ≤ᵉ j := by
  refine Classical.byContradiction fun hnot => ?_
  have hlt : j <ᵉ i +ᶜ FUNCT_3.one := by
    rcases XXREAL_0.le_connected (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat))) (realE (nat_isReal hj)) with hle | hge
    · exact False.elim (hnot hle)
    · exact ⟨hge, fun heq => hnot (heq ▸ XXREAL_0.le_refl (realE (nat_isReal hj)))⟩
  exact h.2 (XXREAL_0.th1 (realE (nat_isReal hi)) (realE (nat_isReal hj)) h.1 ((NAT_1.th13 hj hi).mp hlt))

private theorem LSeg2_symm {p1 p2 : TarskiSet.{u}}
    (hp1 : p1 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hp2 : p2 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    TOPREAL1.LSeg2 p1 p2 = TOPREAL1.LSeg2 p2 p1 := by
  have hV := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
  have hsub : ∀ u v, u ∈ TOPREAL1.TOP_REAL_2.{u}.carrier → v ∈ TOPREAL1.TOP_REAL_2.{u}.carrier →
      TOPREAL1.LSeg2 u v ⊆ TOPREAL1.LSeg2 v u := by
    intro u v hu hv
    have hu_in : u ∈ TOPREAL1.LSeg2 v u := by
      refine (RLTOPSP1.LSeg_mem (EUCLID.TOP_REAL_nonempty EUCLID.two_isNatural) hv hu).mpr
        ⟨FUNCT_3.one, one_isReal, zero_lt_one.1, XXREAL_0.le_refl (realE one_isReal), ?_⟩
      obtain ⟨x1, y1, hx1, hy1, rfl⟩ := EUCLID.th51 hv
      obtain ⟨x2, y2, hx2, hy2, rfl⟩ := EUCLID.th51 hu
      rw [XCMPLX_1.th14 (realC one_isReal), EUCLID.th58 zero_isReal hx1 hy1, EUCLID.th58 one_isReal hx2 hy2,
          zero_mul_c hx1, zero_mul_c hy1, one_mul_c hx2, one_mul_c hy2,
          EUCLID.th56 zero_isReal zero_isReal hx2 hy2,
          zero_add_c hx2, zero_add_c hy2]
    exact TOPREAL1.th6 EUCLID.two_isNatural hv hu hu hv hu_in (RLTOPSP1.th68 hV hv hu)
  exact XBOOLE_0.def10.mpr ⟨hsub p1 p2 hp1 hp2, hsub p2 p1 hp2 hp1⟩

private theorem LSeg2_left {p q : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    p ∈ TOPREAL1.LSeg2 p q :=
  RLTOPSP1.th68 (EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural) hp hq

private theorem LSeg2_right {p q : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    q ∈ TOPREAL1.LSeg2 p q := by
  rw [LSeg2_symm hp hq]; exact LSeg2_left hq hp

private theorem apply_at_mem_tr2 {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hi : ORDINAL1.isNatural i)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hile : i ≤ᵉ FINSEQ_1.len f) :
    PARTFUN1.apply_at f i ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := by
  have hi_dom : i ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hi).mpr ⟨h1i, hile⟩
  exact hf.2 _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨i, hi_dom, rfl⟩)

private theorem len_pos_of_nonempty {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hne : f ≠ (∅ : TarskiSet.{u})) :
    (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f := by
  have hlen0 : FINSEQ_1.len f ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    hne (by
      have hdom : RELAT_1.dom f = (∅ : TarskiSet.{u}) := by
        rw [← FINSEQ_1.def3 hf, h0]; exact FINSEQ_1.seg_zero
      exact RELAT_1.th41 hf.1.1 (Or.inl hdom))
  exact one_le_of_pos_nat (FINSEQ_1.len_isNatural hf) hlen0

/-! ## Section 1: Segments and `L~` Algebra (`Th1`–`Th25`, `Lm1`) -/

/-- `SPPOL_2:1` (`Th1`): `|[r1, r2]| = |[r1', r2']| → r1 = r1' ∧ r2 = r2'`. -/
theorem th1 {r1 r2 r1' r2' : TarskiSet.{u}}
    (h : EUCLID.point2 r1 r2 = EUCLID.point2 r1' r2') : r1 = r1' ∧ r2 = r2' :=
  ⟨by rw [← (EUCLID.th52 r1 r2).1, h, (EUCLID.th52 r1' r2').1],
   by rw [← (EUCLID.th52 r1 r2).2, h, (EUCLID.th52 r1' r2').2]⟩

/-- `SPPOL_2:2` (`Th2`): if `i + j = len f`, then `LSeg(f, i) = LSeg(Rev f, j)`. -/
theorem th2 {f i j : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hsum : i +ᶜ j = FINSEQ_1.len f) :
    TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i =
    TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_5.Rev f) j := by
  have hlenR : FINSEQ_1.len (FINSEQ_5.Rev f) = FINSEQ_1.len f := (FINSEQ_5.def3 hf.1).2.1
  have hlenN := FINSEQ_1.len_isNatural hf.1
  have hiR := nat_isReal hi; have hjR := nat_isReal hj; have hlR := nat_isReal hlenN
  by_cases hb : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f
  · obtain ⟨h1i, hi1⟩ := hb
    have h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j := by
      have h := (XREAL_1.th9 (XREAL_0.add_isReal hiR one_isReal) hlR hiR).mp hi1
      rw [XCMPLX_0.add_comm (realC hiR) (realC one_isReal),
          ← XCMPLX_1.th26 (realC one_isReal) (realC hiR), ← hsum,
          XCMPLX_0.add_comm (realC hiR) (realC hjR),
          ← XCMPLX_1.th26 (realC hjR) (realC hiR)] at h
      exact h
    have hj1 : j +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_5.Rev f) := by
      rw [hlenR, ← hsum, XCMPLX_0.add_comm (realC hiR) (realC hjR)]
      exact (XREAL_1.th6 one_isReal hiR hjR).mp h1i |> fun h => by
        rwa [XCMPLX_0.add_comm (realC one_isReal) (realC hjR),
             XCMPLX_0.add_comm (realC hiR) (realC hjR)] at h
    rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i hi1,
        TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1j hj1]
    have hi_le : i ≤ᵉ FINSEQ_1.len f :=
      XXREAL_0.th2 (realE hiR) (realE (XREAL_0.add_isReal hiR one_isReal)) (realE hlR) (le_succ_nat hi) hi1
    have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
      XXREAL_0.th2 (realE one_isReal) (realE hiR) (realE (XREAL_0.add_isReal hiR one_isReal)) h1i (le_succ_nat hi)
    have hdom_i : i ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hi).mpr ⟨h1i, hi_le⟩
    have hdom_i1 : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
      rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 (NAT_1.add_isNatural hi one_isNat)).mpr ⟨h1i1, hi1⟩
    have hsum1 : i +ᶜ (j +ᶜ FUNCT_3.one) = FINSEQ_1.len f +ᶜ FUNCT_3.one := by
      rw [XCMPLX_1.th1 (realC hiR) (realC hjR) (realC one_isReal), hsum]
    have hsum2 : (i +ᶜ FUNCT_3.one) +ᶜ j = FINSEQ_1.len f +ᶜ FUNCT_3.one := by
      rw [XCMPLX_0.add_comm (realC hiR) (realC one_isReal),
          ← XCMPLX_1.th1 (realC one_isReal) (realC hiR) (realC hjR),
          hsum, XCMPLX_0.add_comm (realC one_isReal) (realC hlR)]
    have heq1 := FINSEQ_5.th66 hf.1 hi (NAT_1.add_isNatural hj one_isNat) hdom_i hsum1
    have heq2 := FINSEQ_5.th66 hf.1 (NAT_1.add_isNatural hi one_isNat) hj hdom_i1 hsum2
    have hp1 := apply_at_mem_tr2 hf hi h1i hi_le
    have hp2 := apply_at_mem_tr2 hf (NAT_1.add_isNatural hi one_isNat) h1i1 hi1
    change TOPREAL1.LSeg2 (PARTFUN1.apply_at f i) (PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one)) =
      TOPREAL1.LSeg2 (PARTFUN1.apply_at (FINSEQ_5.Rev f) j) (PARTFUN1.apply_at (FINSEQ_5.Rev f) (j +ᶜ FUNCT_3.one))
    rw [LSeg2_symm hp1 hp2, heq1, heq2]
  · have hnb' : ¬((FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j ∧ j +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_5.Rev f)) := by
      intro ⟨h1j, hj1⟩
      rw [hlenR] at hj1
      have h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i := by
        have h := (XREAL_1.th9 (XREAL_0.add_isReal hjR one_isReal) hlR hjR).mp hj1
        rw [XCMPLX_0.add_comm (realC hjR) (realC one_isReal),
            ← XCMPLX_1.th26 (realC one_isReal) (realC hjR), ← hsum,
            ← XCMPLX_1.th26 (realC hiR) (realC hjR)] at h
        exact h
      have hi1 : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := by
        rw [← hsum]
        have h := (XREAL_1.th6 one_isReal hjR hiR).mp h1j
        rwa [XCMPLX_0.add_comm (realC one_isReal) (realC hiR),
             XCMPLX_0.add_comm (realC hjR) (realC hiR)] at h
      exact hb ⟨h1i, hi1⟩
    rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural hb,
        TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural hnb']

/-- `SPPOL_2:3` (`Th3`): if `i + 1 ≤ len(f | n)`, then `LSeg(f | n, i) = LSeg(f, i)`. -/
theorem th3 {f i n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hi : ORDINAL1.isNatural i) (hn : ORDINAL1.isNatural n)
    (hle : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.cut f n)) :
    TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f n) i =
    TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i := by
  have hcut := FINSEQ_1.cut_isFinSequence hf hn
  have hlen_le : FINSEQ_1.len (FINSEQ_1.cut f n) ≤ᵉ FINSEQ_1.len f := by
    rcases XXREAL_0.le_connected (realE (nat_isReal hn)) (realE (nat_isReal (FINSEQ_1.len_isNatural hf))) with h | h
    · rw [FINSEQ_1.th59 hf hn h]; exact h
    · rw [FINSEQ_1.th58 hf hn h]; exact XXREAL_0.le_refl (realE (nat_isReal (FINSEQ_1.len_isNatural hf)))
  have hlen_n : FINSEQ_1.len (FINSEQ_1.cut f n) ≤ᵉ n := by
    rcases XXREAL_0.le_connected (realE (nat_isReal hn)) (realE (nat_isReal (FINSEQ_1.len_isNatural hf))) with h | h
    · rw [FINSEQ_1.th59 hf hn h]; exact XXREAL_0.le_refl (realE (nat_isReal hn))
    · rw [FINSEQ_1.th58 hf hn h]; exact h
  have hi1_f : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
      (realE (nat_isReal (FINSEQ_1.len_isNatural hcut))) (realE (nat_isReal (FINSEQ_1.len_isNatural hf))) hle hlen_le
  by_cases h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i
  · rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i hle,
        TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i hi1_f]
    have hi_le_cut : i ≤ᵉ FINSEQ_1.len (FINSEQ_1.cut f n) :=
      XXREAL_0.th2 (realE (nat_isReal hi)) (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
        (realE (nat_isReal (FINSEQ_1.len_isNatural hcut))) (le_succ_nat hi) hle
    have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
      XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi))
        (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat))) h1i (le_succ_nat hi)
    have hi_seg : i ∈ FINSEQ_1.Seg n :=
      (FINSEQ_1.th1 hi).mpr ⟨h1i, XXREAL_0.th2 (realE (nat_isReal hi))
        (realE (nat_isReal (FINSEQ_1.len_isNatural hcut))) (realE (nat_isReal hn)) hi_le_cut hlen_n⟩
    have hi1_seg : i +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg n :=
      (FINSEQ_1.th1 (NAT_1.add_isNatural hi one_isNat)).mpr ⟨h1i1, XXREAL_0.th2
        (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
        (realE (nat_isReal (FINSEQ_1.len_isNatural hcut))) (realE (nat_isReal hn)) hle hlen_n⟩
    have ha1 : PARTFUN1.apply_at (FINSEQ_1.cut f n) i = PARTFUN1.apply_at f i :=
      FUNCT_1.th49 hf.1.2 hi_seg
    have ha2 : PARTFUN1.apply_at (FINSEQ_1.cut f n) (i +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) :=
      FUNCT_1.th49 hf.1.2 hi1_seg
    rw [ha1, ha2]
  · rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural (fun h => h1i h.1),
        TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural (fun h => h1i h.1)]

/-- `SPPOL_2:4` (`Th4`): if `n ≤ len f` and `1 ≤ i`, then `LSeg(f /^ n, i) = LSeg(f, n + i)`. -/
theorem th4 {f i n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hi : ORDINAL1.isNatural i) (hn : ORDINAL1.isNatural n)
    (hnle : n ≤ᵉ FINSEQ_1.len f) (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) :
    TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (RFINSEQ.drop f n) i =
    TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (n +ᶜ i) := by
  have hdrop := RFINSEQ.drop_isFinSequence f n
  have hlen_drop : FINSEQ_1.len (RFINSEQ.drop f n) = FINSEQ_1.len f -ᶜ n :=
    (RFINSEQ.def1_pos hf hn hnle).1
  have hnR := nat_isReal hn; have hiR := nat_isReal hi; have hlR := nat_isReal (FINSEQ_1.len_isNatural hf)
  have h1ni : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n +ᶜ i :=
    XXREAL_0.th2 (realE one_isReal) (realE hiR) (realE (XREAL_0.add_isReal hnR hiR)) h1i
      (XREAL_1.th31 hnR hiR (nat_zero_le hn))
  have hiff : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (RFINSEQ.drop f n) ↔
      (n +ᶜ i) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := by
    rw [hlen_drop, XREAL_1.th9 (XREAL_0.add_isReal (XREAL_0.add_isReal hnR hiR) one_isReal) hlR hnR]
    have hsub : ((n +ᶜ i) +ᶜ FUNCT_3.one) -ᶜ n = i +ᶜ FUNCT_3.one := by
      rw [← XCMPLX_1.th1 (realC hnR) (realC hiR) (realC one_isReal),
          XCMPLX_0.add_comm (realC hnR) (realC (XREAL_0.add_isReal hiR one_isReal)),
          ← XCMPLX_1.th26 (realC (XREAL_0.add_isReal hiR one_isReal)) (realC hnR)]
    rw [hsub]
  by_cases hb : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (RFINSEQ.drop f n)
  · have hb' := hiff.mp hb
    rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i hb,
        TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1ni hb']
    have hi_le : i ≤ᵉ FINSEQ_1.len (RFINSEQ.drop f n) :=
      XXREAL_0.th2 (realE hiR) (realE (XREAL_0.add_isReal hiR one_isReal))
        (realE (nat_isReal (FINSEQ_1.len_isNatural hdrop))) (le_succ_nat hi) hb
    have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
      XXREAL_0.th2 (realE one_isReal) (realE hiR) (realE (XREAL_0.add_isReal hiR one_isReal)) h1i (le_succ_nat hi)
    have hdom_i : i ∈ RELAT_1.dom (RFINSEQ.drop f n) := by
      rw [← FINSEQ_1.def3 hdrop]; exact (FINSEQ_1.th1 hi).mpr ⟨h1i, hi_le⟩
    have hdom_i1 : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom (RFINSEQ.drop f n) := by
      rw [← FINSEQ_1.def3 hdrop]; exact (FINSEQ_1.th1 (NAT_1.add_isNatural hi one_isNat)).mpr ⟨h1i1, hb⟩
    have ha1 : PARTFUN1.apply_at (RFINSEQ.drop f n) i = PARTFUN1.apply_at f (n +ᶜ i) := by
      have h := (RFINSEQ.def1_pos hf hn hnle).2 i hdom_i
      rwa [XCMPLX_0.add_comm (realC hiR) (realC hnR)] at h
    have ha2 : PARTFUN1.apply_at (RFINSEQ.drop f n) (i +ᶜ FUNCT_3.one) =
        PARTFUN1.apply_at f ((n +ᶜ i) +ᶜ FUNCT_3.one) := by
      have h := (RFINSEQ.def1_pos hf hn hnle).2 (i +ᶜ FUNCT_3.one) hdom_i1
      rwa [XCMPLX_0.add_comm (realC (XREAL_0.add_isReal hiR one_isReal)) (realC hnR),
           XCMPLX_1.th1 (realC hnR) (realC hiR) (realC one_isReal)] at h
    rw [ha1, ha2]
  · rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural (fun h => hb h.2),
        TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural (fun h => hb (hiff.mpr h.2))]

/-- `SPPOL_2:5` (`Th5`): if `1 ≤ i` and `i + 1 ≤ len f - n`, then `LSeg(f /^ n, i) = LSeg(f, n + i)`. -/
theorem th5 {f i n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hi : ORDINAL1.isNatural i) (hn : ORDINAL1.isNatural n)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i)
    (hle : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f -ᶜ n) :
    TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (RFINSEQ.drop f n) i =
    TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (n +ᶜ i) := by
  have hnR := nat_isReal hn; have hiR := nat_isReal hi; have hlR := nat_isReal (FINSEQ_1.len_isNatural hf)
  have h0_le : (∅ : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f -ᶜ n :=
    XXREAL_0.th2 (realE zero_isReal) (realE (XREAL_0.add_isReal hiR one_isReal))
      (realE (XREAL_0.sub_isReal hlR hnR)) (nat_zero_le (NAT_1.add_isNatural hi one_isNat)) hle
  have hnle : n ≤ᵉ FINSEQ_1.len f := by
    have h1 := (XREAL_1.th6 zero_isReal (XREAL_0.sub_isReal hlR hnR) hnR).mp h0_le
    rwa [zero_add_c hnR, ← XCMPLX_1.th27 (realC hlR) (realC hnR)] at h1
  exact th4 hf hi hn hnle h1i

/-- `SPPOL_2:6` (`Th6`): if `i + 1 ≤ len f`, then `LSeg(f ^ g, i) = LSeg(f, i)`. -/
theorem th6 {f g i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hg : FINSEQ_1.isFinSequence g) (hi : ORDINAL1.isNatural i)
    (hle : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f) :
    TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (f ^ᶠ g) i =
    TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i := by
  have hiR := nat_isReal hi; have hlfR := nat_isReal (FINSEQ_1.len_isNatural hf)
  have hlgR := nat_isReal (FINSEQ_1.len_isNatural hg)
  have hle_fg : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (f ^ᶠ g) := by
    rw [FINSEQ_1.th22 hf hg]
    exact XXREAL_0.th2 (realE (XREAL_0.add_isReal hiR one_isReal)) (realE hlfR)
      (realE (XREAL_0.add_isReal hlfR hlgR)) hle
      (by rw [XCMPLX_0.add_comm (realC hlfR) (realC hlgR)]; exact XREAL_1.th31 hlgR hlfR (nat_zero_le (FINSEQ_1.len_isNatural hg)))
  by_cases h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i
  · rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i hle_fg,
        TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i hle]
    have hi_le : i ≤ᵉ FINSEQ_1.len f :=
      XXREAL_0.th2 (realE hiR) (realE (XREAL_0.add_isReal hiR one_isReal)) (realE hlfR) (le_succ_nat hi) hle
    have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
      XXREAL_0.th2 (realE one_isReal) (realE hiR) (realE (XREAL_0.add_isReal hiR one_isReal)) h1i (le_succ_nat hi)
    have ha1 : PARTFUN1.apply_at (f ^ᶠ g) i = PARTFUN1.apply_at f i :=
      FINSEQ_1.th64 hf hg hi h1i hi_le
    have ha2 : PARTFUN1.apply_at (f ^ᶠ g) (i +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) :=
      FINSEQ_1.th64 hf hg (NAT_1.add_isNatural hi one_isNat) h1i1 hle
    rw [ha1, ha2]
  · rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural (fun h => h1i h.1),
        TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural (fun h => h1i h.1)]

/-- `SPPOL_2:7` (`Th7`): if `1 ≤ i`, then `LSeg(f ^ g, len f + i) = LSeg(g, i)`. -/
theorem th7 {f g i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hg : FINSEQ_1.isFinSequence g) (hi : ORDINAL1.isNatural i)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) :
    TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (f ^ᶠ g) (FINSEQ_1.len f +ᶜ i) =
    TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g i := by
  have hiR := nat_isReal hi; have hlfN := FINSEQ_1.len_isNatural hf
  have hlfR := nat_isReal hlfN; have hlgR := nat_isReal (FINSEQ_1.len_isNatural hg)
  have h1fi : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f +ᶜ i :=
    XXREAL_0.th2 (realE one_isReal) (realE hiR) (realE (XREAL_0.add_isReal hlfR hiR)) h1i
      (XREAL_1.th31 hlfR hiR (nat_zero_le hlfN))
  have hiff : (FINSEQ_1.len f +ᶜ i) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (f ^ᶠ g) ↔
      i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len g := by
    rw [FINSEQ_1.th22 hf hg, ← XCMPLX_1.th1 (realC hlfR) (realC hiR) (realC one_isReal),
        XCMPLX_0.add_comm (realC hlfR) (realC (XREAL_0.add_isReal hiR one_isReal)),
        XCMPLX_0.add_comm (realC hlfR) (realC hlgR)]
    exact (XREAL_1.th6 (XREAL_0.add_isReal hiR one_isReal) hlgR hlfR).symm
  by_cases hb : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len g
  · rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1fi (hiff.mpr hb),
        TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i hb]
    have hi_le : i ≤ᵉ FINSEQ_1.len g :=
      XXREAL_0.th2 (realE hiR) (realE (XREAL_0.add_isReal hiR one_isReal)) (realE hlgR) (le_succ_nat hi) hb
    have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
      XXREAL_0.th2 (realE one_isReal) (realE hiR) (realE (XREAL_0.add_isReal hiR one_isReal)) h1i (le_succ_nat hi)
    have ha1 : PARTFUN1.apply_at (f ^ᶠ g) (FINSEQ_1.len f +ᶜ i) = PARTFUN1.apply_at g i :=
      FINSEQ_1.th65 hf hg hi h1i hi_le
    have ha2 : PARTFUN1.apply_at (f ^ᶠ g) ((FINSEQ_1.len f +ᶜ i) +ᶜ FUNCT_3.one) =
        PARTFUN1.apply_at g (i +ᶜ FUNCT_3.one) := by
      rw [← XCMPLX_1.th1 (realC hlfR) (realC hiR) (realC one_isReal)]
      exact FINSEQ_1.th65 hf hg (NAT_1.add_isNatural hi one_isNat) h1i1 hb
    rw [ha1, ha2]
  · rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural (fun h => hb (hiff.mp h.2)),
        TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural (fun h => hb h.2)]

/-- `SPPOL_2:8` (`Th8`): if `f ≠ ∅` and `g ≠ ∅`, then `LSeg(f ^ g, len f) = LSeg(f/.len f, g/.1)`. -/
theorem th8 {f g : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hg : FINSEQ_1.isFinSequence g)
    (hfne : f ≠ (∅ : TarskiSet.{u})) (hgne : g ≠ (∅ : TarskiSet.{u})) :
    TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (f ^ᶠ g) (FINSEQ_1.len f) =
    TOPREAL1.LSeg2 (PARTFUN1.apply_at f (FINSEQ_1.len f)) (PARTFUN1.apply_at g FUNCT_3.one) := by
  have h1f := len_pos_of_nonempty hf hfne
  have h1g := len_pos_of_nonempty hg hgne
  have hlfN := FINSEQ_1.len_isNatural hf
  have hlfR := nat_isReal hlfN; have hlgR := nat_isReal (FINSEQ_1.len_isNatural hg)
  have hle : FINSEQ_1.len f +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (f ^ᶠ g) := by
    rw [FINSEQ_1.th22 hf hg]
    have h := (XREAL_1.th6 one_isReal hlgR hlfR).mp h1g
    rwa [XCMPLX_0.add_comm (realC one_isReal) (realC hlfR),
         XCMPLX_0.add_comm (realC hlgR) (realC hlfR)] at h
  rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1f hle]
  have ha1 : PARTFUN1.apply_at (f ^ᶠ g) (FINSEQ_1.len f) = PARTFUN1.apply_at f (FINSEQ_1.len f) :=
    FINSEQ_1.th64 hf hg hlfN h1f (XXREAL_0.le_refl (realE hlfR))
  have ha2 : PARTFUN1.apply_at (f ^ᶠ g) (FINSEQ_1.len f +ᶜ FUNCT_3.one) = PARTFUN1.apply_at g FUNCT_3.one :=
    FINSEQ_1.th65 hf hg one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1g
  rw [ha1, ha2]

/-- `SPPOL_2:9` (`Th9`): if `i + 1 ≤ len(f -: p)`, then `LSeg(f -: p, i) = LSeg(f, i)`. -/
theorem th9 {f p i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hi : ORDINAL1.isNatural i)
    (hle : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_5.cutBefore f p)) :
    TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_5.cutBefore f p) i =
    TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i :=
  th3 hf hi (FINSEQ_4.def4_isNatural hf) hle

/-- `SPPOL_2:10` (`Th10`): if `p ∈ rng f`, then `LSeg(f :- p, i + 1) = LSeg(f, i + p..f)`. -/
theorem th10 {f p i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hi : ORDINAL1.isNatural i) (hp : p ∈ RELAT_1.rng f) :
    TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_5.cutAfter f p) (i +ᶜ FUNCT_3.one) =
    TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (i +ᶜ FINSEQ_4.indexOf p f) := by
  have hca := FINSEQ_5.cutAfter_isFinSequence f p
  have hidN := FINSEQ_4.def4_isNatural hf (x := p)
  have hlenN := FINSEQ_1.len_isNatural hf
  have hiR := nat_isReal hi; have hidR := nat_isReal hidN; have hlR := nat_isReal hlenN
  have hpdom := FINSEQ_4.th20 hf hp
  have hpseg : FINSEQ_4.indexOf p f ∈ FINSEQ_1.Seg (FINSEQ_1.len f) := FINSEQ_1.def3 hf ▸ hpdom
  have ⟨h1id, hid_le⟩ := (FINSEQ_1.th1 hidN).mp hpseg
  have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
    XREAL_1.th31 hiR one_isReal (nat_zero_le hi)
  have h1iid : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FINSEQ_4.indexOf p f :=
    XXREAL_0.th2 (realE one_isReal) (realE hidR) (realE (XREAL_0.add_isReal hiR hidR)) h1id
      (XREAL_1.th31 hiR hidR (nat_zero_le hi))
  have hiff : (i +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_5.cutAfter f p) ↔
      (i +ᶜ FINSEQ_4.indexOf p f) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := by
    rw [FINSEQ_5.th50 hf hp]
    have h1 := (XREAL_1.th6 (XREAL_0.add_isReal hiR one_isReal) (XREAL_0.sub_isReal hlR hidR) one_isReal).symm
    have h2 := XREAL_1.th9 (XREAL_0.add_isReal (XREAL_0.add_isReal hiR hidR) one_isReal) hlR hidR
    have hsub : ((i +ᶜ FINSEQ_4.indexOf p f) +ᶜ FUNCT_3.one) -ᶜ FINSEQ_4.indexOf p f = i +ᶜ FUNCT_3.one := by
      rw [XCMPLX_1.th29 (realC (XREAL_0.add_isReal hiR hidR)) (realC one_isReal) (realC hidR),
          ← XCMPLX_1.th26 (realC hiR) (realC hidR)]
    rw [hsub] at h2
    exact h1.trans h2.symm
  by_cases hb : (i +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_5.cutAfter f p)
  · rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i1 hb,
        TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1iid (hiff.mp hb)]
    have hi1_le : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_5.cutAfter f p) :=
      XXREAL_0.th2 (realE (XREAL_0.add_isReal hiR one_isReal))
        (realE (XREAL_0.add_isReal (XREAL_0.add_isReal hiR one_isReal) one_isReal))
        (realE (nat_isReal (FINSEQ_1.len_isNatural hca))) (le_succ_nat (NAT_1.add_isNatural hi one_isNat)) hb
    have h1i2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (i +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one :=
      XXREAL_0.th2 (realE one_isReal) (realE (XREAL_0.add_isReal hiR one_isReal))
        (realE (XREAL_0.add_isReal (XREAL_0.add_isReal hiR one_isReal) one_isReal)) h1i1
        (le_succ_nat (NAT_1.add_isNatural hi one_isNat))
    have hdom1 : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_5.cutAfter f p) := by
      rw [← FINSEQ_1.def3 hca]; exact (FINSEQ_1.th1 (NAT_1.add_isNatural hi one_isNat)).mpr ⟨h1i1, hi1_le⟩
    have hdom2 : (i +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_5.cutAfter f p) := by
      rw [← FINSEQ_1.def3 hca]
      exact (FINSEQ_1.th1 (NAT_1.add_isNatural (NAT_1.add_isNatural hi one_isNat) one_isNat)).mpr ⟨h1i2, hb⟩
    have ha1 := FINSEQ_5.th52 hf hi hp hdom1
    have ha2 := FINSEQ_5.th52 hf (NAT_1.add_isNatural hi one_isNat) hp hdom2
    have hidx : (i +ᶜ FUNCT_3.one) +ᶜ FINSEQ_4.indexOf p f = (i +ᶜ FINSEQ_4.indexOf p f) +ᶜ FUNCT_3.one := by
      rw [← XCMPLX_1.th1 (realC hiR) (realC one_isReal) (realC hidR),
          XCMPLX_0.add_comm (realC one_isReal) (realC hidR),
          XCMPLX_1.th1 (realC hiR) (realC hidR) (realC one_isReal)]
    rw [ha1, ha2, hidx]
  · rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural (fun h => hb h.2),
        TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural (fun h => hb (hiff.mpr h.2))]

/-- `SPPOL_2:11` (`Th11`): `L~ (<*> TOP-REAL 2) = ∅`. -/
theorem th11 :
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.emptySeq TOPREAL1.TOP_REAL_2.{u}.carrier) =
    (∅ : TarskiSet.{u}) :=
  (TOPREAL1.th22 EUCLID.two_isNatural (FINSEQ_1.emptySeq_isFinSequenceOf _)).mp
    (Or.inl (by change FINSEQ_1.len (∅ : TarskiSet.{u}) = ∅; exact FINSEQ_1.len_empty))

/-- `SPPOL_2:12` (`Th12`): `L~ <*p*> = ∅`. -/
theorem th12 {p : TarskiSet.{u}} (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.singletonSeq p) = (∅ : TarskiSet.{u}) :=
  (TOPREAL1.th22 EUCLID.two_isNatural (FINSEQ_1.th74 hp)).mp (Or.inr (singleton_len p))

/-- `SPPOL_2:13` (`Th13`): `p ∈ L~f → ∃ i, 1 ≤ i ∧ i + 1 ≤ len f ∧ p ∈ LSeg(f, i)`. -/
theorem th13 {f p : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f) :
    ∃ i, ORDINAL1.isNatural i ∧ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧
      i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f ∧
      p ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i :=
  (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mp hp

/-- `SPPOL_2:14` (`Th14`): `p ∈ L~f → ∃ i, 1 ≤ i ∧ i + 1 ≤ len f ∧ p ∈ LSeg(f/.i, f/.(i+1))`. -/
theorem th14 {f p : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f) :
    ∃ i, ORDINAL1.isNatural i ∧ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧
      i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f ∧
      p ∈ TOPREAL1.LSeg2 (PARTFUN1.apply_at f i) (PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one)) := by
  obtain ⟨i, hi, h1i, hi1, hmem⟩ := th13 hp
  rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i hi1] at hmem
  exact ⟨i, hi, h1i, hi1, hmem⟩

/-- `SPPOL_2:15` (`Th15`): `1 ≤ i ∧ i + 1 ≤ len f ∧ p ∈ LSeg(f/.i, f/.(i+1)) → p ∈ L~f`. -/
theorem th15 {f i p : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hi1 : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f)
    (hp : p ∈ TOPREAL1.LSeg2 (PARTFUN1.apply_at f i) (PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one))) :
    p ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f := by
  refine (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mpr ⟨i, hi, h1i, hi1, ?_⟩
  rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i hi1]; exact hp

/-- `SPPOL_2:16` (`Th16`): `1 ≤ i ∧ i + 1 ≤ len f → LSeg(f/.i, f/.(i+1)) ⊆ L~f`. -/
theorem th16 {f i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hi1 : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f) :
    TOPREAL1.LSeg2 (PARTFUN1.apply_at f i) (PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one)) ⊆
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f :=
  fun _ hp => th15 hi h1i hi1 hp

/-- `SPPOL_2:17` (`Th17`): `p ∈ LSeg(f, i) → p ∈ L~f`. -/
theorem th17 {f i p : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hp : p ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i) :
    p ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f := by
  by_cases hb : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f
  · exact (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mpr ⟨i, hi, hb.1, hb.2, hp⟩
  · rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural hb] at hp
    exact False.elim (not_mem_empty p hp)

/-- `SPPOL_2:18` (`Th18`): `len f ≥ 2 → rng f ⊆ L~f`. -/
theorem th18 {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hlen2 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f) :
    RELAT_1.rng f ⊆ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f := by
  intro x hx
  obtain ⟨i, hidom, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp hx
  have hlenN := FINSEQ_1.len_isNatural hf.1
  have hiseg : i ∈ FINSEQ_1.Seg (FINSEQ_1.len f) := FINSEQ_1.def3 hf.1 ▸ hidom
  have hiNat : ORDINAL1.isNatural i := ((AXIOMS.sep_iff _ _ _).mp hiseg).1
  have ⟨h1i, hile⟩ := (FINSEQ_1.th1 hiNat).mp hiseg
  by_cases hiL : i = FINSEQ_1.len f
  · subst hiL
    have hjNat : ORDINAL1.isNatural (FINSEQ_1.len f -ᶜ FUNCT_3.one) :=
      NAT_1.th21 one_isNat hlenN (XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE (nat_isReal hlenN))
        (by rw [← one_add_one]; exact le_succ_nat one_isNat) hlen2)
    have h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f -ᶜ FUNCT_3.one := by
      have h := (XREAL_1.th9 two_isReal (nat_isReal hlenN) one_isReal).mp hlen2
      have h2m1 : CARD_1.num2 -ᶜ FUNCT_3.one = FUNCT_3.one := by
        rw [← one_add_one, ← XCMPLX_1.th26 (realC one_isReal) (realC one_isReal)]
      rwa [h2m1] at h
    have hj1 : (FINSEQ_1.len f -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = FINSEQ_1.len f :=
      (XCMPLX_1.th27 (realC (nat_isReal hlenN)) (realC one_isReal)).symm
    have hj_le : FINSEQ_1.len f -ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := by
      have h := le_succ_nat hjNat; rwa [hj1] at h
    have hpj := apply_at_mem_tr2 hf hjNat h1j hj_le
    have hpL := apply_at_mem_tr2 hf hlenN h1i (XXREAL_0.le_refl (realE (nat_isReal hlenN)))
    have hmem : PARTFUN1.apply_at f (FINSEQ_1.len f) ∈
        TOPREAL1.LSeg2 (PARTFUN1.apply_at f (FINSEQ_1.len f -ᶜ FUNCT_3.one))
          (PARTFUN1.apply_at f ((FINSEQ_1.len f -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one)) := by
      rw [hj1]; exact LSeg2_right hpj hpL
    exact th15 hjNat h1j (by rw [hj1]; exact XXREAL_0.le_refl (realE (nat_isReal hlenN))) hmem
  · have hi1 : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := nat_succ_le_of_lt hiNat hlenN ⟨hile, hiL⟩
    have hpi := apply_at_mem_tr2 hf hiNat h1i hile
    have hpi1 := apply_at_mem_tr2 hf (NAT_1.add_isNatural hiNat one_isNat)
      (XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hiNat))
        (realE (nat_isReal (NAT_1.add_isNatural hiNat one_isNat))) h1i (le_succ_nat hiNat)) hi1
    exact th15 hiNat h1i hi1 (LSeg2_left hpi hpi1)

/-- `SPPOL_2:19` (`Th19`): if `f ≠ ∅`, then `L~(f ^ <*p*>) = L~f ∪ LSeg(f/.len f, p)`. -/
theorem th19 {f p : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hfne : f ≠ (∅ : TarskiSet.{u})) :
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (f ^ᶠ FINSEQ_1.singletonSeq p) =
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f ∪
      TOPREAL1.LSeg2 (PARTFUN1.apply_at f (FINSEQ_1.len f)) p := by
  have hpseq := FINSEQ_1.singletonSeq_isFinSequence p
  have hlenN := FINSEQ_1.len_isNatural hf
  have hlenR := nat_isReal hlenN
  have hlen_fg : FINSEQ_1.len (f ^ᶠ FINSEQ_1.singletonSeq p) = FINSEQ_1.len f +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hf hpseq, singleton_len p]
  have h8 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (f ^ᶠ FINSEQ_1.singletonSeq p) (FINSEQ_1.len f) =
      TOPREAL1.LSeg2 (PARTFUN1.apply_at f (FINSEQ_1.len f)) p := by
    rw [th8 hf hpseq hfne (FINSEQ_1.singletonSeq_nonempty p)]
    have hp1 : PARTFUN1.apply_at (FINSEQ_1.singletonSeq p) FUNCT_3.one = p := singleton_apply_one p
    rw [hp1]
  refine XBOOLE_0.def10.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, h1i, hi1, hmem⟩ := th13 hx
    rw [hlen_fg] at hi1
    have hile : i ≤ᵉ FINSEQ_1.len f := (XREAL_1.th6 (nat_isReal hi) hlenR one_isReal).mpr hi1
    by_cases hiL : i = FINSEQ_1.len f
    · subst hiL; rw [h8] at hmem; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hmem)
    · have hi1_f : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := nat_succ_le_of_lt hi hlenN ⟨hile, hiL⟩
      rw [th6 hf hpseq hi hi1_f] at hmem
      exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (th17 hi hmem))
  · rcases (XBOOLE_0.def3 _ _ _).mp hx with hx1 | hx2
    · obtain ⟨i, hi, h1i, hi1, hmem⟩ := th13 hx1
      rw [← th6 hf hpseq hi hi1] at hmem
      exact th17 hi hmem
    · rw [← h8] at hx2
      exact th17 hlenN hx2

/-- `SPPOL_2:20` (`Th20`): if `f ≠ ∅`, then `L~(<*p*> ^ f) = LSeg(p, f/.1) ∪ L~f`. -/
theorem th20 {f p : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hfne : f ≠ (∅ : TarskiSet.{u})) :
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.singletonSeq p ^ᶠ f) =
    TOPREAL1.LSeg2 p (PARTFUN1.apply_at f FUNCT_3.one) ∪
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f := by
  have hpseq := FINSEQ_1.singletonSeq_isFinSequence p
  have hlenN := FINSEQ_1.len_isNatural hf
  have hlenR := nat_isReal hlenN
  have hlen_pf : FINSEQ_1.len (FINSEQ_1.singletonSeq p ^ᶠ f) = FUNCT_3.one +ᶜ FINSEQ_1.len f := by
    rw [FINSEQ_1.th22 hpseq hf, singleton_len p]
  have h8 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.singletonSeq p ^ᶠ f) FUNCT_3.one =
      TOPREAL1.LSeg2 p (PARTFUN1.apply_at f FUNCT_3.one) := by
    have h := th8 hpseq hf (FINSEQ_1.singletonSeq_nonempty p) hfne
    rw [singleton_len p] at h
    have hp1 : PARTFUN1.apply_at (FINSEQ_1.singletonSeq p) FUNCT_3.one = p := singleton_apply_one p
    rwa [hp1] at h
  refine XBOOLE_0.def10.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, h1i, hi1, hmem⟩ := th13 hx
    by_cases hi1eq : i = FUNCT_3.one
    · subst hi1eq; rw [h8] at hmem; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hmem)
    · have hjNat : ORDINAL1.isNatural (i -ᶜ FUNCT_3.one) := NAT_1.th21 one_isNat hi h1i
      have h2i : CARD_1.num2 ≤ᵉ i := by rw [← one_add_one]; exact nat_succ_le_of_lt one_isNat hi ⟨h1i, Ne.symm hi1eq⟩
      have h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i -ᶜ FUNCT_3.one := by
        have h := (XREAL_1.th9 two_isReal (nat_isReal hi) one_isReal).mp h2i
        have h2m1 : CARD_1.num2 -ᶜ FUNCT_3.one = FUNCT_3.one := by
          rw [← one_add_one, ← XCMPLX_1.th26 (realC one_isReal) (realC one_isReal)]
        rw [h2m1] at h; exact h
      have h1j_eq : FINSEQ_1.len (FINSEQ_1.singletonSeq p) +ᶜ (i -ᶜ FUNCT_3.one) = i := by
        rw [singleton_len p, XCMPLX_0.add_comm (realC one_isReal) (realC (nat_isReal hjNat)),
            ← XCMPLX_1.th27 (realC (nat_isReal hi)) (realC one_isReal)]
      rw [← h1j_eq, th7 hpseq hf hjNat h1j] at hmem
      exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr (th17 hjNat hmem))
  · rcases (XBOOLE_0.def3 _ _ _).mp hx with hx1 | hx2
    · rw [← h8] at hx1; exact th17 one_isNat hx1
    · obtain ⟨i, hi, h1i, _, hmem⟩ := th13 hx2
      rw [← th7 hpseq hf hi h1i, singleton_len p] at hmem
      exact th17 (NAT_1.add_isNatural one_isNat hi) hmem

/-- `SPPOL_2:21` (`Th21`): `L~ <*p, q*> = LSeg(p, q)`. -/
theorem th21 {p q : TarskiSet.{u}} (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.pairSeq p q) = TOPREAL1.LSeg2 p q := by
  change TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural
    (FINSEQ_1.singletonSeq p ^ᶠ FINSEQ_1.singletonSeq q) = _
  rw [th19 (FINSEQ_1.singletonSeq_isFinSequence p) (FINSEQ_1.singletonSeq_nonempty p),
      th12 hp, singleton_len p, singleton_apply_one p]
  exact XBOOLE_0.def10.mpr ⟨fun x hx => by
    rcases (XBOOLE_0.def3 _ _ _).mp hx with h1 | h2
    · exact absurd h1 (not_mem_empty x)
    · exact h2,
    fun x hx => (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx)⟩

/-- `SPPOL_2:22` (`Th22`): `L~f = L~(Rev f)`. -/
theorem th22 {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f) :
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f =
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_5.Rev f) := by
  have hlenN := FINSEQ_1.len_isNatural hf.1
  have hlenR := nat_isReal hlenN
  have hlenRev : FINSEQ_1.len (FINSEQ_5.Rev f) = FINSEQ_1.len f := (FINSEQ_5.def3 hf.1).2.1
  refine XBOOLE_0.def10.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, _, hi1, hmem⟩ := th13 hx
    have hile : i ≤ᵉ FINSEQ_1.len f :=
      XXREAL_0.th2 (realE (nat_isReal hi)) (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
        (realE hlenR) (le_succ_nat hi) hi1
    have hjNat : ORDINAL1.isNatural (FINSEQ_1.len f -ᶜ i) := NAT_1.th21 hi hlenN hile
    have hsum : i +ᶜ (FINSEQ_1.len f -ᶜ i) = FINSEQ_1.len f := by
      rw [XCMPLX_0.add_comm (realC (nat_isReal hi)) (realC (nat_isReal hjNat)),
          ← XCMPLX_1.th27 (realC hlenR) (realC (nat_isReal hi))]
    rw [th2 hf hi hjNat hsum] at hmem
    exact th17 hjNat hmem
  · obtain ⟨j, hj, _, hj1, hmem⟩ := th13 hx
    rw [hlenRev] at hj1
    have hjle : j ≤ᵉ FINSEQ_1.len f :=
      XXREAL_0.th2 (realE (nat_isReal hj)) (realE (nat_isReal (NAT_1.add_isNatural hj one_isNat)))
        (realE hlenR) (le_succ_nat hj) hj1
    have hiNat : ORDINAL1.isNatural (FINSEQ_1.len f -ᶜ j) := NAT_1.th21 hj hlenN hjle
    have hsum : (FINSEQ_1.len f -ᶜ j) +ᶜ j = FINSEQ_1.len f :=
      (XCMPLX_1.th27 (realC hlenR) (realC (nat_isReal hj))).symm
    rw [← th2 hf hiNat hj hsum] at hmem
    exact th17 hiNat hmem

/-- `SPPOL_2:23` (`Th23`): if `f1 ≠ ∅` and `f2 ≠ ∅`, then
    `L~(f1 ^ f2) = L~f1 ∪ LSeg(f1/.len f1, f2/.1) ∪ L~f2`. -/
theorem th23 {f1 f2 : TarskiSet.{u}}
    (hf1 : FINSEQ_1.isFinSequence f1) (hf2 : FINSEQ_1.isFinSequence f2)
    (hne1 : f1 ≠ (∅ : TarskiSet.{u})) (hne2 : f2 ≠ (∅ : TarskiSet.{u})) :
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (f1 ^ᶠ f2) =
    (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f1 ∪
      TOPREAL1.LSeg2 (PARTFUN1.apply_at f1 (FINSEQ_1.len f1)) (PARTFUN1.apply_at f2 FUNCT_3.one)) ∪
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f2 := by
  have hl1N := FINSEQ_1.len_isNatural hf1
  have hl1R := nat_isReal hl1N
  have h8 := th8 hf1 hf2 hne1 hne2
  refine XBOOLE_0.def10.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, h1i, _, hmem⟩ := th13 hx
    rcases XXREAL_0.le_connected (realE (nat_isReal hi)) (realE hl1R) with hile | hge
    · by_cases hiL : i = FINSEQ_1.len f1
      · subst hiL; rw [h8] at hmem
        exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def3 _ _ _).mpr (Or.inr hmem)))
      · have hi1 : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f1 := nat_succ_le_of_lt hi hl1N ⟨hile, hiL⟩
        rw [th6 hf1 hf2 hi hi1] at hmem
        exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def3 _ _ _).mpr (Or.inl (th17 hi hmem))))
    · by_cases hiL : i = FINSEQ_1.len f1
      · subst hiL; rw [h8] at hmem
        exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def3 _ _ _).mpr (Or.inr hmem)))
      · have hjNat : ORDINAL1.isNatural (i -ᶜ FINSEQ_1.len f1) := NAT_1.th21 hl1N hi hge
        have h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i -ᶜ FINSEQ_1.len f1 := by
          have h := nat_succ_le_of_lt hl1N hi ⟨hge, Ne.symm hiL⟩
          have h2 := (XREAL_1.th9 (XREAL_0.add_isReal hl1R one_isReal) (nat_isReal hi) hl1R).mp h
          rwa [XCMPLX_0.add_comm (realC hl1R) (realC one_isReal),
               ← XCMPLX_1.th26 (realC one_isReal) (realC hl1R)] at h2
        have hsum : FINSEQ_1.len f1 +ᶜ (i -ᶜ FINSEQ_1.len f1) = i := by
          rw [XCMPLX_0.add_comm (realC hl1R) (realC (nat_isReal hjNat)),
              ← XCMPLX_1.th27 (realC (nat_isReal hi)) (realC hl1R)]
        rw [← hsum, th7 hf1 hf2 hjNat h1j] at hmem
        exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr (th17 hjNat hmem))
  · rcases (XBOOLE_0.def3 _ _ _).mp hx with hx12 | hx3
    · rcases (XBOOLE_0.def3 _ _ _).mp hx12 with hx1 | hx2
      · obtain ⟨i, hi, _, hi1, hmem⟩ := th13 hx1
        rw [← th6 hf1 hf2 hi hi1] at hmem
        exact th17 hi hmem
      · rw [← h8] at hx2; exact th17 hl1N hx2
    · obtain ⟨i, hi, h1i, _, hmem⟩ := th13 hx3
      rw [← th7 hf1 hf2 hi h1i] at hmem
      exact th17 (NAT_1.add_isNatural hl1N hi) hmem

/-- `SPPOL_2:Lm1` (`Lm1`): `L~(f | n) ⊆ L~f`. -/
theorem lm1 {f n : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) (hn : ORDINAL1.isNatural n) :
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f n) ⊆
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f := by
  intro x hx
  obtain ⟨i, hi, _, hi1, hmem⟩ := th13 hx
  rw [th3 hf hi hn hi1] at hmem
  exact th17 hi hmem

/-- `SPPOL_2:24` (`Th24`): if `q ∈ rng f`, then `L~f = L~(f -: q) ∪ L~(f :- q)`. -/
theorem th24 {f q : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hq : q ∈ RELAT_1.rng f) :
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f =
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_5.cutBefore f q) ∪
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_5.cutAfter f q) := by
  have hidN := FINSEQ_4.def4_isNatural hf (x := q)
  have hidR := nat_isReal hidN
  have hlen_cb := FINSEQ_5.th42 hf hq
  refine XBOOLE_0.def10.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, h1i, _, hmem⟩ := th13 hx
    rcases XXREAL_0.le_connected (realE (nat_isReal hi)) (realE hidR) with hile | hge
    · by_cases hiq : i = FINSEQ_4.indexOf q f
      · subst hiq
        have hsum : (∅ : TarskiSet.{u}) +ᶜ FINSEQ_4.indexOf q f = FINSEQ_4.indexOf q f := zero_add_c hidR
        rw [← hsum, ← th10 hf zero_isNat hq] at hmem
        exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr (th17 (NAT_1.add_isNatural zero_isNat one_isNat) hmem))
      · have hle : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_5.cutBefore f q) :=
          hlen_cb.symm ▸ nat_succ_le_of_lt hi hidN ⟨hile, hiq⟩
        rw [← th9 hf hi hle] at hmem
        exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (th17 hi hmem))
    · have hjNat : ORDINAL1.isNatural (i -ᶜ FINSEQ_4.indexOf q f) := NAT_1.th21 hidN hi hge
      have hsum : (i -ᶜ FINSEQ_4.indexOf q f) +ᶜ FINSEQ_4.indexOf q f = i :=
        (XCMPLX_1.th27 (realC (nat_isReal hi)) (realC hidR)).symm
      rw [← hsum, ← th10 hf hjNat hq] at hmem
      exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr (th17 (NAT_1.add_isNatural hjNat one_isNat) hmem))
  · rcases (XBOOLE_0.def3 _ _ _).mp hx with hx1 | hx2
    · exact lm1 hf hidN x hx1
    · obtain ⟨i, hi, h1i, _, hmem⟩ := th13 hx2
      have hjNat : ORDINAL1.isNatural (i -ᶜ FUNCT_3.one) := NAT_1.th21 one_isNat hi h1i
      have hj1 : (i -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = i :=
        (XCMPLX_1.th27 (realC (nat_isReal hi)) (realC one_isReal)).symm
      rw [← hj1, th10 hf hjNat hq] at hmem
      exact th17 (NAT_1.add_isNatural hjNat hidN) hmem

/-- `SPPOL_2:25` (`Th25`): if `p ∈ LSeg(f, n)`, then `L~f = L~Ins(f, n, p)`. -/
theorem th25 {f n p : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hn : ORDINAL1.isNatural n)
    (hp : p ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f n) :
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f =
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_5.Ins f n p) := by
  have hb : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n ∧ n +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f :=
    Classical.byContradiction fun hnb => by
      rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural hnb] at hp
      exact not_mem_empty p hp
  obtain ⟨h1n, hn1⟩ := hb
  have hlenN := FINSEQ_1.len_isNatural hf.1
  have hn_le : n ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE (nat_isReal hn)) (realE (nat_isReal (NAT_1.add_isNatural hn one_isNat)))
      (realE (nat_isReal hlenN)) (le_succ_nat hn) hn1
  have h1n1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hn))
      (realE (nat_isReal (NAT_1.add_isNatural hn one_isNat))) h1n (le_succ_nat hn)
  have hcut := FINSEQ_1.cut_isFinSequence hf.1 hn
  have hdrop := RFINSEQ.drop_isFinSequence f n
  have hcut_len : FINSEQ_1.len (FINSEQ_1.cut f n) = n := FINSEQ_1.th59 hf.1 hn hn_le
  have hdrop_len : FINSEQ_1.len (RFINSEQ.drop f n) = FINSEQ_1.len f -ᶜ n := (RFINSEQ.def1_pos hf.1 hn hn_le).1
  have hlen_zero_of_empty : ∀ {g : TarskiSet.{u}}, FINSEQ_1.isFinSequence g → g = (∅ : TarskiSet.{u}) → FINSEQ_1.len g = (∅ : TarskiSet.{u}) := by
    intro g hg h0; rw [h0]; exact FINSEQ_1.len_empty
  have hcut_ne : FINSEQ_1.cut f n ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have h := hlen_zero_of_empty hcut h0
    rw [hcut_len] at h
    exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 (h ▸ h1n))
  have hdrop_ne : RFINSEQ.drop f n ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have h := hlen_zero_of_empty hdrop h0
    rw [hdrop_len] at h
    have h1 := (XREAL_1.th9 (nat_isReal (NAT_1.add_isNatural hn one_isNat)) (nat_isReal hlenN) (nat_isReal hn)).mp hn1
    rw [XCMPLX_0.add_comm (realC (nat_isReal hn)) (realC one_isReal),
        ← XCMPLX_1.th26 (realC one_isReal) (realC (nat_isReal hn)), h] at h1
    exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 h1)
  have hcut_last : PARTFUN1.apply_at (FINSEQ_1.cut f n) (FINSEQ_1.len (FINSEQ_1.cut f n)) = PARTFUN1.apply_at f n := by
    rw [hcut_len]
    exact FUNCT_1.th49 hf.1.1.2 ((FINSEQ_1.th1 hn).mpr ⟨h1n, XXREAL_0.le_refl (realE (nat_isReal hn))⟩)
  have hdrop_first : PARTFUN1.apply_at (RFINSEQ.drop f n) FUNCT_3.one = PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one) := by
    have h1d : FUNCT_3.one ∈ RELAT_1.dom (RFINSEQ.drop f n) := by
      rw [← FINSEQ_1.def3 hdrop]
      exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), len_pos_of_nonempty hdrop hdrop_ne⟩
    have h := (RFINSEQ.def1_pos hf.1 hn hn_le).2 FUNCT_3.one h1d
    rwa [XCMPLX_0.add_comm (realC one_isReal) (realC (nat_isReal hn))] at h
  have hp_seg : p ∈ TOPREAL1.LSeg2 (PARTFUN1.apply_at f n) (PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one)) := by
    rwa [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1n hn1] at hp
  have hpn := apply_at_mem_tr2 hf hn h1n hn_le
  have hpn1 := apply_at_mem_tr2 hf (NAT_1.add_isNatural hn one_isNat) h1n1 hn1
  have hp_car : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := RLTOPSP1.LSeg_sub _ _ _ p hp_seg
  have hsplit : TOPREAL1.LSeg2 (PARTFUN1.apply_at f n) (PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one)) =
      TOPREAL1.LSeg2 (PARTFUN1.apply_at f n) p ∪ TOPREAL1.LSeg2 p (PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one)) :=
    TOPREAL1.th5 EUCLID.two_isNatural hp_car hpn hpn1 hp_seg
  -- Expand f = (f|n) ^ (f/^n) and Ins(f,n,p) = ((f|n) ^ <*p*>) ^ (f/^n)
  have hf_eq : f = FINSEQ_1.cut f n ^ᶠ RFINSEQ.drop f n := (RFINSEQ.th8 hf.1 hn).symm
  have hcp := FINSEQ_1.concat_isFinSequence hcut (FINSEQ_1.singletonSeq_isFinSequence p)
  have hcp_ne : FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have h := hlen_zero_of_empty hcp h0
    rw [FINSEQ_1.th22 hcut (FINSEQ_1.singletonSeq_isFinSequence p), singleton_len p, hcut_len] at h
    have h1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n +ᶜ FUNCT_3.one := h1n1
    exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 (h ▸ h1))
  have hcp_last : PARTFUN1.apply_at (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p)
      (FINSEQ_1.len (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p)) = p := by
    rw [FINSEQ_1.th22 hcut (FINSEQ_1.singletonSeq_isFinSequence p), singleton_len p]
    have h := FINSEQ_1.th65 hcut (FINSEQ_1.singletonSeq_isFinSequence p) one_isNat
      (XXREAL_0.le_refl (realE one_isReal)) (by rw [singleton_len p]; exact XXREAL_0.le_refl (realE one_isReal))
    exact h.trans (singleton_apply_one p)
  have hL : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f =
      (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f n) ∪
        (TOPREAL1.LSeg2 (PARTFUN1.apply_at f n) p ∪
         TOPREAL1.LSeg2 p (PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one)))) ∪
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (RFINSEQ.drop f n) :=
    calc TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f
        = TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f n ^ᶠ RFINSEQ.drop f n) :=
          congrArg (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural) hf_eq
      _ = _ := by rw [th23 hcut hdrop hcut_ne hdrop_ne, hcut_last, hdrop_first, hsplit]
  rw [hL]
  unfold FINSEQ_5.Ins
  rw [th23 hcp hdrop hcp_ne hdrop_ne, th19 hcut hcut_ne, hcut_last, hcp_last, hdrop_first,
      ← XBOOLE_1.th4]

/-! ## Section 2: `being_S-Seq` Registrations and `unfolded` Properties (`Th26`–`Th32`, `Lm2`–`Lm5`) -/

private theorem seg_mem_nat {n x : TarskiSet.{u}} (hx : x ∈ FINSEQ_1.Seg n) :
    ORDINAL1.isNatural x ∧ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ x ∧ x ≤ᵉ n := by
  exact (FINSEQ_1.def1 n x).mp hx

private theorem two_isNat : ORDINAL1.isNatural (CARD_1.num2 : TarskiSet.{u}) :=
  EUCLID.two_isNatural

private theorem one_lt_two : (FUNCT_3.one : TarskiSet.{u}) <ᵉ CARD_1.num2 := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ CARD_1.num2 := by
    rw [← one_add_one]; exact le_succ_nat one_isNat
  refine ⟨h1, fun heq => ?_⟩
  have h01 : (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one = FUNCT_3.one +ᶜ FUNCT_3.one := by
    rw [zero_add_c one_isReal, one_add_one]; exact heq
  exact zero_lt_one.2 (XCMPLX_1.th2 (realC zero_isReal) (realC one_isReal) (realC one_isReal) h01)

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ CARD_1.num2 :=
  XXREAL_0.th2 (realE zero_isReal) (realE one_isReal) (realE two_isReal) zero_lt_one.1 one_lt_two.1
    |> fun hle => ⟨hle, fun h0 => zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 (h0.symm ▸ one_lt_two.1))⟩

private theorem add_two_eq_add_one_add_one {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    a +ᶜ CARD_1.num2 = (a +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
  rw [← one_add_one, XCMPLX_1.th1 (realC ha) (realC one_isReal) (realC one_isReal)]

private theorem concat_isFinSequenceOf {D f g : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf D f) (hg : FINSEQ_1.isFinSequenceOf D g) :
    FINSEQ_1.isFinSequenceOf D (f ^ᶠ g) := by
  refine ⟨FINSEQ_1.concat_isFinSequence hf.1 hg.1, fun y hy => ?_⟩
  rw [FINSEQ_1.th31 hf.1 hg.1] at hy
  rcases (XBOOLE_0.def3 _ _ _).mp hy with hy1 | hy2
  · exact hf.2 y hy1
  · exact hg.2 y hy2

private theorem singleton_isFinSequenceOf {D p : TarskiSet.{u}} (hp : p ∈ D) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.singletonSeq p) := by
  have hpseq := FINSEQ_1.singletonSeq_isFinSequence p
  refine ⟨hpseq, fun y hy => ?_⟩
  rw [((FINSEQ_1.th38 hpseq).mp rfl).2] at hy
  rwa [(TARSKI.def1 p y).mp hy]

private theorem pairSeq_len (p q : TarskiSet.{u}) :
    FINSEQ_1.len (FINSEQ_1.pairSeq p q) = CARD_1.num2 := by
  change FINSEQ_1.len (FINSEQ_1.singletonSeq p ^ᶠ FINSEQ_1.singletonSeq q) = CARD_1.num2
  rw [FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence p) (FINSEQ_1.singletonSeq_isFinSequence q),
      singleton_len p, singleton_len q, one_add_one]

private theorem pairSeq_apply_one (p q : TarskiSet.{u}) :
    PARTFUN1.apply_at (FINSEQ_1.pairSeq p q) FUNCT_3.one = p := by
  change FUNCT_1.apply (FINSEQ_1.singletonSeq p ^ᶠ FINSEQ_1.singletonSeq q) FUNCT_3.one = p
  rw [FINSEQ_1.th64 (FINSEQ_1.singletonSeq_isFinSequence p) (FINSEQ_1.singletonSeq_isFinSequence q)
    one_isNat (XXREAL_0.le_refl (realE one_isReal)) (by rw [singleton_len p]; exact XXREAL_0.le_refl (realE one_isReal))]
  exact singleton_apply_one p

private theorem pairSeq_apply_two (p q : TarskiSet.{u}) :
    PARTFUN1.apply_at (FINSEQ_1.pairSeq p q) CARD_1.num2 = q := by
  change FUNCT_1.apply (FINSEQ_1.singletonSeq p ^ᶠ FINSEQ_1.singletonSeq q) CARD_1.num2 = q
  have hlen : FINSEQ_1.len (FINSEQ_1.singletonSeq p) +ᶜ FUNCT_3.one = CARD_1.num2 := by
    rw [singleton_len p, one_add_one]
  rw [← hlen]
  have h := FINSEQ_1.th65 (FINSEQ_1.singletonSeq_isFinSequence p) (FINSEQ_1.singletonSeq_isFinSequence q)
    one_isNat (XXREAL_0.le_refl (realE one_isReal)) (by rw [singleton_len q]; exact XXREAL_0.le_refl (realE one_isReal))
  exact h.trans (singleton_apply_one q)

private theorem pairSeq_isFinSequenceOf {D p q : TarskiSet.{u}} (hp : p ∈ D) (hq : q ∈ D) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.pairSeq p q) :=
  concat_isFinSequenceOf (singleton_isFinSequenceOf hp) (singleton_isFinSequenceOf hq)

private theorem nat_cases_1_2 {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (h1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (h2 : i ≤ᵉ CARD_1.num2) :
    i = FUNCT_3.one ∨ i = CARD_1.num2 := by
  by_cases heq : i = FUNCT_3.one
  · exact Or.inl heq
  · have h2i : CARD_1.num2 ≤ᵉ i := by
      rw [← one_add_one]; exact nat_succ_le_of_lt one_isNat hi ⟨h1, Ne.symm heq⟩
    exact Or.inr (XXREAL_0.th1 (realE (nat_isReal hi)) (realE two_isReal) h2 h2i)

private theorem pairSeq_isOneToOne {p q : TarskiSet.{u}} (hne : p ≠ q) :
    FUNCT_1.isOneToOne (FINSEQ_1.pairSeq p q) := by
  have hseq := FINSEQ_1.pairSeq_isFinSequence p q
  intro x1 x2 hx1 hx2 heq
  rw [← FINSEQ_1.def3 hseq, pairSeq_len p q] at hx1 hx2
  obtain ⟨hx1N, h1x1, hx12⟩ := seg_mem_nat hx1
  obtain ⟨hx2N, h1x2, hx22⟩ := seg_mem_nat hx2
  rcases nat_cases_1_2 hx1N h1x1 hx12 with rfl | rfl <;>
  rcases nat_cases_1_2 hx2N h1x2 hx22 with rfl | rfl
  · rfl
  · exfalso; change PARTFUN1.apply_at _ _ = PARTFUN1.apply_at _ _ at heq
    rw [pairSeq_apply_one, pairSeq_apply_two] at heq; exact hne heq
  · exfalso; change PARTFUN1.apply_at _ _ = PARTFUN1.apply_at _ _ at heq
    rw [pairSeq_apply_two, pairSeq_apply_one] at heq; exact hne heq.symm
  · rfl

private theorem len_ge_two_iff_nontrivial {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f ↔ ¬ ZFMISC_1.isTrivial f := by
  have hlenN := FINSEQ_1.len_isNatural hf
  constructor
  · intro h2 htriv
    have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f := by
      rw [← FINSEQ_1.def3 hf]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal),
        XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE (nat_isReal hlenN)) one_lt_two.1 h2⟩
    have h2dom : (CARD_1.num2 : TarskiSet.{u}) ∈ RELAT_1.dom f := by
      rw [← FINSEQ_1.def3 hf]; exact (FINSEQ_1.th1 two_isNat).mpr ⟨one_lt_two.1, h2⟩
    have hp1 : TARSKI.pair FUNCT_3.one (FUNCT_1.apply f FUNCT_3.one) ∈ f :=
      (FUNCT_1.th1 hf.1.2).mpr ⟨h1dom, rfl⟩
    have hp2 : TARSKI.pair CARD_1.num2 (FUNCT_1.apply f CARD_1.num2) ∈ f :=
      (FUNCT_1.th1 hf.1.2).mpr ⟨h2dom, rfl⟩
    have heq := XTUPLE_0.th1 (htriv _ _ hp1 hp2)
    exact one_lt_two.2 heq.1
  · intro hnt
    by_cases h0 : FINSEQ_1.len f = (∅ : TarskiSet.{u})
    · exfalso; apply hnt
      have hdom : RELAT_1.dom f = (∅ : TarskiSet.{u}) := by
        rw [← FINSEQ_1.def3 hf, h0]; exact FINSEQ_1.seg_zero
      rw [RELAT_1.th41 hf.1.1 (Or.inl hdom)]; exact ZFMISC_1.empty_trivial
    · have h1le : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f := one_le_of_pos_nat hlenN h0
      by_cases h1 : FINSEQ_1.len f = FUNCT_3.one
      · exfalso; apply hnt
        intro a b ha hb
        obtain ⟨x1, y1, rfl⟩ := hf.1.1 a ha
        obtain ⟨x2, y2, rfl⟩ := hf.1.1 b hb
        have hx1 : x1 ∈ FINSEQ_1.Seg FUNCT_3.one := by
          rw [← h1, FINSEQ_1.def3 hf]; exact ((FUNCT_1.th1 hf.1.2).mp ha).1
        have hx2 : x2 ∈ FINSEQ_1.Seg FUNCT_3.one := by
          rw [← h1, FINSEQ_1.def3 hf]; exact ((FUNCT_1.th1 hf.1.2).mp hb).1
        rw [FINSEQ_1.th2.1] at hx1 hx2
        have hxeq : x1 = x2 := ((TARSKI.def1 _ _).mp hx1).trans ((TARSKI.def1 _ _).mp hx2).symm
        subst hxeq
        have hyeq : y1 = y2 := hf.1.2 _ _ _ ha hb
        rw [hyeq]
      · rw [← one_add_one]; exact nat_succ_le_of_lt one_isNat hlenN ⟨h1le, Ne.symm h1⟩

private theorem rev_rev {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FINSEQ_5.Rev (FINSEQ_5.Rev f) = f := by
  have hrf := (FINSEQ_5.def3 hf).1
  have hrrf := (FINSEQ_5.def3 hrf).1
  have hlenR : FINSEQ_1.len (FINSEQ_5.Rev f) = FINSEQ_1.len f := (FINSEQ_5.def3 hf).2.1
  have hlenRR : FINSEQ_1.len (FINSEQ_5.Rev (FINSEQ_5.Rev f)) = FINSEQ_1.len f :=
    ((FINSEQ_5.def3 hrf).2.1).trans hlenR
  have hdom : RELAT_1.dom (FINSEQ_5.Rev (FINSEQ_5.Rev f)) = RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hrrf, ← FINSEQ_1.def3 hf, hlenRR]
  refine FUNCT_1.th2 hrrf.1 hf.1 hdom (fun x hx => ?_)
  have hx_f : x ∈ RELAT_1.dom f := hdom ▸ hx
  have hx_rf : x ∈ RELAT_1.dom (FINSEQ_5.Rev f) := (FINSEQ_5.th57 hf).1 ▸ hx_f
  rw [FINSEQ_5.th58 hrf hx_rf, hlenR]
  rw [← FINSEQ_1.def3 hf] at hx_f
  obtain ⟨hxN, h1x, hxle⟩ := seg_mem_nat hx_f
  have hlenN := FINSEQ_1.len_isNatural hf
  have hlenR' := nat_isReal hlenN
  have hxR := nat_isReal hxN
  have hyN : ORDINAL1.isNatural ((FINSEQ_1.len f -ᶜ x) +ᶜ FUNCT_3.one) :=
    NAT_1.add_isNatural (NAT_1.th21 hxN hlenN hxle) one_isNat
  have h1y : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (FINSEQ_1.len f -ᶜ x) +ᶜ FUNCT_3.one := by
    have h := (XREAL_1.th6 zero_isReal (nat_isReal (NAT_1.th21 hxN hlenN hxle)) one_isReal).mp
      (nat_zero_le (NAT_1.th21 hxN hlenN hxle))
    rwa [zero_add_c one_isReal] at h
  have hyle : (FINSEQ_1.len f -ᶜ x) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := by
    have h := (XREAL_1.th6 one_isReal hxR (XREAL_0.sub_isReal hlenR' hxR)).mp h1x
    rw [XCMPLX_0.add_comm (realC one_isReal) (realC (XREAL_0.sub_isReal hlenR' hxR)),
        XCMPLX_0.add_comm (realC hxR) (realC (XREAL_0.sub_isReal hlenR' hxR)),
        ← XCMPLX_1.th27 (realC hlenR') (realC hxR)] at h
    exact h
  have hy_dom : (FINSEQ_1.len f -ᶜ x) +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf]; exact (FINSEQ_1.th1 hyN).mpr ⟨h1y, hyle⟩
  rw [FINSEQ_5.th58 hf hy_dom]
  congr 1
  -- (len f - ((len f - x) + 1)) + 1 = x
  have h1 : ((FINSEQ_1.len f -ᶜ ((FINSEQ_1.len f -ᶜ x) +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one) +ᶜ (FINSEQ_1.len f -ᶜ x) =
      x +ᶜ (FINSEQ_1.len f -ᶜ x) := by
    have hyR := nat_isReal hyN
    have hsubR := XREAL_0.sub_isReal hlenR' hyR
    rw [← XCMPLX_1.th1 (realC hsubR) (realC one_isReal) (realC (XREAL_0.sub_isReal hlenR' hxR)),
        XCMPLX_0.add_comm (realC one_isReal) (realC (XREAL_0.sub_isReal hlenR' hxR)),
        ← XCMPLX_1.th27 (realC hlenR') (realC hyR),
        XCMPLX_0.add_comm (realC hxR) (realC (XREAL_0.sub_isReal hlenR' hxR)),
        ← XCMPLX_1.th27 (realC hlenR') (realC hxR)]
  exact XCMPLX_1.th2 (realC (XREAL_0.add_isReal (XREAL_0.sub_isReal hlenR' (nat_isReal hyN)) one_isReal))
    (realC hxR) (realC (XREAL_0.sub_isReal hlenR' hxR)) h1

/-- `SPPOL_2:26` (`Th26`): `len f ≤ 2 → f is unfolded`. -/
theorem th26 {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hle : FINSEQ_1.len f ≤ᵉ CARD_1.num2) : TOPREAL1.isUnfolded f := by
  intro i hi h1i hi2
  have h12 : (FUNCT_3.one : TarskiSet.{u}) +ᶜ CARD_1.num2 ≤ᵉ i +ᶜ CARD_1.num2 :=
    (XREAL_1.th6 one_isReal (nat_isReal hi) two_isReal).mp h1i
  have h2lt : (CARD_1.num2 : TarskiSet.{u}) <ᵉ FUNCT_3.one +ᶜ CARD_1.num2 := by
    have hle' : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ FUNCT_3.one +ᶜ CARD_1.num2 := by
      rw [XCMPLX_0.add_comm (realC one_isReal) (realC two_isReal)]; exact le_succ_nat two_isNat
    refine ⟨hle', fun heq => ?_⟩
    have h01 : (∅ : TarskiSet.{u}) +ᶜ CARD_1.num2 = FUNCT_3.one +ᶜ CARD_1.num2 := by
      rw [zero_add_c two_isReal]; exact heq
    exact zero_lt_one.2 (XCMPLX_1.th2 (realC zero_isReal) (realC one_isReal) (realC two_isReal) h01)
  have hle3 : (FUNCT_3.one : TarskiSet.{u}) +ᶜ CARD_1.num2 ≤ᵉ CARD_1.num2 :=
    XXREAL_0.th2 (realE (XREAL_0.add_isReal one_isReal two_isReal))
      (realE (XREAL_0.add_isReal (nat_isReal hi) two_isReal))
      (realE two_isReal) h12
      (XXREAL_0.th2 (realE (XREAL_0.add_isReal (nat_isReal hi) two_isReal))
        (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))) (realE two_isReal) hi2 hle)
  exact (h2lt.2 (XXREAL_0.th1 (realE two_isReal) (realE (XREAL_0.add_isReal one_isReal two_isReal)) h2lt.1 hle3)).elim

/-- `SPPOL_2:Lm2`: `<*p, q*> is unfolded`. -/
theorem lm2 {p q : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    TOPREAL1.isUnfolded (FINSEQ_1.pairSeq p q) :=
  th26 (pairSeq_isFinSequenceOf hp hq) (by rw [pairSeq_len p q]; exact XXREAL_0.le_refl (realE two_isReal))

/-- `SPPOL_2` cluster registration: existence of `being_S-Seq`. -/
theorem being_SSeq_exists :
    ∃ f : TarskiSet.{u},
      FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f ∧ TOPREAL1.isBeingSSeq f := by
  let p := EUCLID.point2 (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})
  let q := EUCLID.point2 (∅ : TarskiSet.{u}) FUNCT_3.one
  have hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := EUCLID.point2_mem_TOP_REAL_2 zero_isReal zero_isReal
  have hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := EUCLID.point2_mem_TOP_REAL_2 zero_isReal one_isReal
  have hpq : p ≠ q := fun h => zero_lt_one.2 (th1 h).2
  refine ⟨FINSEQ_1.pairSeq p q, pairSeq_isFinSequenceOf hp hq, pairSeq_isOneToOne hpq,
    by rw [pairSeq_len p q]; exact XXREAL_0.le_refl (realE two_isReal), lm2 hp hq, ?_, ?_⟩
  · intro i j hi hj hij
    rw [XBOOLE_0.def7]
    refine XBOOLE_0.def10.mpr ⟨fun x hx => ?_, fun x hx => absurd hx (not_mem_empty x)⟩
    have hxi := ((XBOOLE_0.def4 _ _ _).mp hx).1
    have hxj := ((XBOOLE_0.def4 _ _ _).mp hx).2
    by_cases h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i
    · have h2j : (CARD_1.num2 : TarskiSet.{u}) <ᵉ j := by
        have h2le : CARD_1.num2 ≤ᵉ i +ᶜ FUNCT_3.one := by
          rw [← one_add_one]; exact (XREAL_1.th6 one_isReal (nat_isReal hi) one_isReal).mp h1i
        exact ⟨XXREAL_0.th2 (realE two_isReal) (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
          (realE (nat_isReal hj)) h2le hij.1,
          fun heq => hij.2 (XXREAL_0.th1 (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
            (realE (nat_isReal hj)) hij.1 (heq ▸ h2le))⟩
      have hnb : ¬ ((FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j ∧ j +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.pairSeq p q)) := by
        rintro ⟨_, hj1⟩
        rw [pairSeq_len p q] at hj1
        have hjle := XXREAL_0.th2 (realE (nat_isReal hj))
          (realE (nat_isReal (NAT_1.add_isNatural hj one_isNat))) (realE two_isReal) (le_succ_nat hj) hj1
        exact h2j.2 (XXREAL_0.th1 (realE two_isReal) (realE (nat_isReal hj)) h2j.1 hjle)
      rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural hnb] at hxj
      exact absurd hxj (not_mem_empty x)
    · have hnb : ¬ ((FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.pairSeq p q)) :=
        fun ⟨h, _⟩ => h1i h
      rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural hnb] at hxi
      exact absurd hxi (not_mem_empty x)
  · intro i hi h1i hi1
    rw [pairSeq_len p q] at hi1
    have hi_eq : i = FUNCT_3.one := by
      by_cases h : i = FUNCT_3.one
      · exact h
      · exfalso
        have h2i : CARD_1.num2 ≤ᵉ i := by
          rw [← one_add_one]; exact nat_succ_le_of_lt one_isNat hi ⟨h1i, Ne.symm h⟩
        have h3le : CARD_1.num2 +ᶜ FUNCT_3.one ≤ᵉ CARD_1.num2 :=
          XXREAL_0.th2 (realE (XREAL_0.add_isReal two_isReal one_isReal))
            (realE (XREAL_0.add_isReal (nat_isReal hi) one_isReal)) (realE two_isReal)
            ((XREAL_1.th6 two_isReal (nat_isReal hi) one_isReal).mp h2i) hi1
        have h2lt3 : CARD_1.num2 <ᵉ CARD_1.num2 +ᶜ FUNCT_3.one := by
          refine ⟨le_succ_nat two_isNat, fun heq => ?_⟩
          have h01 : (∅ : TarskiSet.{u}) +ᶜ CARD_1.num2 = FUNCT_3.one +ᶜ CARD_1.num2 := by
            rw [zero_add_c two_isReal, XCMPLX_0.add_comm (realC one_isReal) (realC two_isReal)]; exact heq
          exact zero_lt_one.2 (XCMPLX_1.th2 (realC zero_isReal) (realC one_isReal) (realC two_isReal) h01)
        exact h2lt3.2 (XXREAL_0.th1 (realE two_isReal) (realE (XREAL_0.add_isReal two_isReal one_isReal)) h2lt3.1 h3le)
    subst hi_eq
    rw [one_add_one, pairSeq_apply_one, pairSeq_apply_two]
    exact Or.inl (by rw [(EUCLID.th52 _ _).1, (EUCLID.th52 _ _).1])

/-- `SPPOL_2` cluster registration: `being_S-Seq → one-to-one ∧ unfolded ∧ s.n.c. ∧ special ∧ non trivial`. -/
theorem being_SSeq_implies {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hS : TOPREAL1.isBeingSSeq f) :
    FUNCT_1.isOneToOne f ∧ TOPREAL1.isUnfolded f ∧ TOPREAL1.isSNC f ∧
      TOPREAL1.isSpecial f ∧ ¬ ZFMISC_1.isTrivial f :=
  ⟨hS.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, (len_ge_two_iff_nontrivial hf.1).mp hS.2.1⟩

/-- `SPPOL_2` cluster registration: `one-to-one ∧ unfolded ∧ s.n.c. ∧ special ∧ non trivial → being_S-Seq`. -/
theorem being_SSeq_of_attrs {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (h11 : FUNCT_1.isOneToOne f) (hunf : TOPREAL1.isUnfolded f)
    (hsnc : TOPREAL1.isSNC f) (hsp : TOPREAL1.isSpecial f)
    (hnt : ¬ ZFMISC_1.isTrivial f) : TOPREAL1.isBeingSSeq f :=
  ⟨h11, (len_ge_two_iff_nontrivial hf.1).mpr hnt, hunf, hsnc, hsp⟩

/-- `SPPOL_2` cluster registration: `being_S-Seq → non empty`. -/
theorem being_SSeq_nonempty {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hS : TOPREAL1.isBeingSSeq f) : f ≠ (∅ : TarskiSet.{u}) := fun h0 =>
  (being_SSeq_implies hf hS).2.2.2.2 (h0 ▸ ZFMISC_1.empty_trivial)

/-- `SPPOL_2` cluster registration: existence of `one-to-one unfolded s.n.c. special non trivial`. -/
theorem oneToOne_unfolded_snc_special_nontrivial_exists :
    ∃ f : TarskiSet.{u},
      FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f ∧
      FUNCT_1.isOneToOne f ∧ TOPREAL1.isUnfolded f ∧ TOPREAL1.isSNC f ∧
      TOPREAL1.isSpecial f ∧ ¬ ZFMISC_1.isTrivial f :=
  let ⟨f, hf, hS⟩ := being_SSeq_exists
  ⟨f, hf, being_SSeq_implies hf hS⟩

/-- `SPPOL_2:Lm3`: `f is unfolded → f|n is unfolded`. -/
theorem lm3 {f n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hn : ORDINAL1.isNatural n) (hunf : TOPREAL1.isUnfolded f) :
    TOPREAL1.isUnfolded (FINSEQ_1.cut f n) := by
  intro i hi h1i hi2
  have hcut := FINSEQ_1.cut_isFinSequence hf.1 hn
  have hlenN := FINSEQ_1.len_isNatural hf.1
  have hcut_len_le_f : FINSEQ_1.len (FINSEQ_1.cut f n) ≤ᵉ FINSEQ_1.len f := by
    by_cases hnf : n ≤ᵉ FINSEQ_1.len f
    · rw [FINSEQ_1.th59 hf.1 hn hnf]; exact hnf
    · have hfn : FINSEQ_1.len f ≤ᵉ n :=
        (XXREAL_0.le_connected (realE (nat_isReal hlenN)) (realE (nat_isReal hn))).resolve_right hnf
      rw [FINSEQ_1.th58 hf.1 hn hfn]; exact XXREAL_0.le_refl (realE (nat_isReal hlenN))
  have hcut_len_le_n : FINSEQ_1.len (FINSEQ_1.cut f n) ≤ᵉ n := by
    by_cases hnf : n ≤ᵉ FINSEQ_1.len f
    · rw [FINSEQ_1.th59 hf.1 hn hnf]; exact XXREAL_0.le_refl (realE (nat_isReal hn))
    · have hfn : FINSEQ_1.len f ≤ᵉ n :=
        (XXREAL_0.le_connected (realE (nat_isReal hlenN)) (realE (nat_isReal hn))).resolve_right hnf
      rw [FINSEQ_1.th58 hf.1 hn hfn]; exact hfn
  have hi2_f : i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE (XREAL_0.add_isReal (nat_isReal hi) two_isReal))
      (realE (nat_isReal (FINSEQ_1.len_isNatural hcut))) (realE (nat_isReal hlenN)) hi2 hcut_len_le_f
  have hi2_n : i +ᶜ CARD_1.num2 ≤ᵉ n :=
    XXREAL_0.th2 (realE (XREAL_0.add_isReal (nat_isReal hi) two_isReal))
      (realE (nat_isReal (FINSEQ_1.len_isNatural hcut))) (realE (nat_isReal hn)) hi2 hcut_len_le_n
  have hi1_n : i +ᶜ FUNCT_3.one ≤ᵉ n :=
    XXREAL_0.th2 (realE (XREAL_0.add_isReal (nat_isReal hi) one_isReal))
      (realE (XREAL_0.add_isReal (nat_isReal hi) two_isReal)) (realE (nat_isReal hn))
      (by rw [add_two_eq_add_one_add_one (nat_isReal hi)]; exact le_succ_nat (NAT_1.add_isNatural hi one_isNat)) hi2_n
  have hi1_cut : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.cut f n) :=
    XXREAL_0.th2 (realE (XREAL_0.add_isReal (nat_isReal hi) one_isReal))
      (realE (XREAL_0.add_isReal (nat_isReal hi) two_isReal))
      (realE (nat_isReal (FINSEQ_1.len_isNatural hcut)))
      (by rw [add_two_eq_add_one_add_one (nat_isReal hi)]; exact le_succ_nat (NAT_1.add_isNatural hi one_isNat)) hi2
  have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi))
      (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat))) h1i (le_succ_nat hi)
  have hdom_i1 : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.cut f n) := by
    rw [← FINSEQ_1.def3 hcut]
    exact (FINSEQ_1.th1 (NAT_1.add_isNatural hi one_isNat)).mpr ⟨h1i1, hi1_cut⟩
  have hseg1 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f n) i =
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i := th3 hf.1 hi hn hi1_cut
  have hseg2 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f n) (i +ᶜ FUNCT_3.one) =
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (i +ᶜ FUNCT_3.one) :=
    th3 hf.1 (NAT_1.add_isNatural hi one_isNat) hn (by rw [← add_two_eq_add_one_add_one (nat_isReal hi)]; exact hi2)
  have happ : PARTFUN1.apply_at (FINSEQ_1.cut f n) (i +ᶜ FUNCT_3.one) =
      PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) := by
    change FUNCT_1.apply (FINSEQ_1.cut f n) (i +ᶜ FUNCT_3.one) = FUNCT_1.apply f (i +ᶜ FUNCT_3.one)
    exact FUNCT_1.th47 hf.1.1.2 hdom_i1
  rw [hseg1, hseg2, happ]
  exact hunf i hi h1i hi2_f

/-- `SPPOL_2:Lm4`: `f is unfolded → f/^n is unfolded`. -/
theorem lm4 {f n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hn : ORDINAL1.isNatural n) (hunf : TOPREAL1.isUnfolded f) :
    TOPREAL1.isUnfolded (RFINSEQ.drop f n) := by
  intro i hi h1i hi2
  have hdrop := RFINSEQ.drop_isFinSequence f n
  have hlenN := FINSEQ_1.len_isNatural hf.1
  have hnf : n ≤ᵉ FINSEQ_1.len f := Classical.byContradiction fun hlt => by
    have hfn : FINSEQ_1.len f <ᵉ n :=
      ⟨(XXREAL_0.le_connected (realE (nat_isReal hlenN)) (realE (nat_isReal hn))).resolve_right hlt,
       fun h => hlt (h.symm ▸ XXREAL_0.le_refl (realE (nat_isReal hn)))⟩
    have hemp := RFINSEQ.drop_eq_empty_of_lt hf.1 hn hfn
    have hlen0 : FINSEQ_1.len (RFINSEQ.drop f n) = (∅ : TarskiSet.{u}) := by
      rw [hemp]; exact FINSEQ_1.len_empty
    rw [hlen0] at hi2
    have h2le0 : CARD_1.num2 ≤ᵉ (∅ : TarskiSet.{u}) :=
      XXREAL_0.th2 (realE two_isReal) (realE (XREAL_0.add_isReal (nat_isReal hi) two_isReal))
        (realE zero_isReal)
        (by have := (XREAL_1.th6 zero_isReal (nat_isReal hi) two_isReal).mp (nat_zero_le hi)
            rwa [zero_add_c two_isReal] at this) hi2
    exact zero_lt_two.2 (XXREAL_0.th1 (realE zero_isReal) (realE two_isReal) zero_lt_two.1 h2le0)
  have hdrop_len : FINSEQ_1.len (RFINSEQ.drop f n) = FINSEQ_1.len f -ᶜ n :=
    (RFINSEQ.def1_pos hf.1 hn hnf).1
  rw [hdrop_len] at hi2
  have hni2 : (n +ᶜ i) +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f := by
    have h := (XREAL_1.th6 (XREAL_0.add_isReal (nat_isReal hi) two_isReal)
      (XREAL_0.sub_isReal (nat_isReal hlenN) (nat_isReal hn)) (nat_isReal hn)).mp hi2
    rw [← XCMPLX_1.th27 (realC (nat_isReal hlenN)) (realC (nat_isReal hn))] at h
    have hcomm : (i +ᶜ CARD_1.num2) +ᶜ n = (n +ᶜ i) +ᶜ CARD_1.num2 := by
      rw [XCMPLX_0.add_comm (realC (XREAL_0.add_isReal (nat_isReal hi) two_isReal)) (realC (nat_isReal hn)),
          XCMPLX_1.th1 (realC (nat_isReal hn)) (realC (nat_isReal hi)) (realC two_isReal)]
    rwa [hcomm] at h
  have h1ni : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n +ᶜ i := by
    have h := (XREAL_1.th6 zero_isReal (nat_isReal hn) (nat_isReal hi)).mp (nat_zero_le hn)
    rw [zero_add_c (nat_isReal hi)] at h
    exact XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi))
      (realE (XREAL_0.add_isReal (nat_isReal hn) (nat_isReal hi))) h1i h
  have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi))
      (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat))) h1i (le_succ_nat hi)
  have hi1_drop : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (RFINSEQ.drop f n) := by
    rw [hdrop_len]
    exact XXREAL_0.th2 (realE (XREAL_0.add_isReal (nat_isReal hi) one_isReal))
      (realE (XREAL_0.add_isReal (nat_isReal hi) two_isReal))
      (realE (XREAL_0.sub_isReal (nat_isReal hlenN) (nat_isReal hn)))
      (by rw [add_two_eq_add_one_add_one (nat_isReal hi)]; exact le_succ_nat (NAT_1.add_isNatural hi one_isNat)) hi2
  have hseg1 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (RFINSEQ.drop f n) i =
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (n +ᶜ i) :=
    th4 hf.1 hi hn hnf h1i
  have hseg2 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (RFINSEQ.drop f n) (i +ᶜ FUNCT_3.one) =
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f ((n +ᶜ i) +ᶜ FUNCT_3.one) := by
    rw [← XCMPLX_1.th1 (realC (nat_isReal hn)) (realC (nat_isReal hi)) (realC one_isReal)]
    exact th4 hf.1 (NAT_1.add_isNatural hi one_isNat) hn hnf h1i1
  have happ : PARTFUN1.apply_at (RFINSEQ.drop f n) (i +ᶜ FUNCT_3.one) =
      PARTFUN1.apply_at f ((n +ᶜ i) +ᶜ FUNCT_3.one) := by
    have hdom : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom (RFINSEQ.drop f n) := by
      rw [← FINSEQ_1.def3 hdrop]
      exact (FINSEQ_1.th1 (NAT_1.add_isNatural hi one_isNat)).mpr ⟨h1i1, hi1_drop⟩
    change FUNCT_1.apply (RFINSEQ.drop f n) (i +ᶜ FUNCT_3.one) = FUNCT_1.apply f ((n +ᶜ i) +ᶜ FUNCT_3.one)
    rw [(RFINSEQ.def1_pos hf.1 hn hnf).2 (i +ᶜ FUNCT_3.one) hdom,
        XCMPLX_0.add_comm (realC (nat_isReal (NAT_1.add_isNatural hi one_isNat))) (realC (nat_isReal hn)),
        XCMPLX_1.th1 (realC (nat_isReal hn)) (realC (nat_isReal hi)) (realC one_isReal)]
  rw [hseg1, hseg2, happ]
  exact hunf (n +ᶜ i) (NAT_1.add_isNatural hn hi) h1ni hni2

/-- `SPPOL_2` cluster registration: `f|n` is unfolded when `f` is unfolded. -/
theorem cut_isUnfolded {f n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hn : ORDINAL1.isNatural n) (hunf : TOPREAL1.isUnfolded f) :
    TOPREAL1.isUnfolded (FINSEQ_1.cut f n) := lm3 hf hn hunf

/-- `SPPOL_2` cluster registration: `f/^n` is unfolded when `f` is unfolded. -/
theorem drop_isUnfolded {f n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hn : ORDINAL1.isNatural n) (hunf : TOPREAL1.isUnfolded f) :
    TOPREAL1.isUnfolded (RFINSEQ.drop f n) := lm4 hf hn hunf

/-- `SPPOL_2:27` (`Th27`): `p ∈ rng f ∧ f is unfolded → f:-p is unfolded`. -/
theorem th27 {f p : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hp : p ∈ RELAT_1.rng f) (hunf : TOPREAL1.isUnfolded f) :
    TOPREAL1.isUnfolded (FINSEQ_5.cutAfter f p) := by
  obtain ⟨i, hi, _, heq⟩ := FINSEQ_5.th49 hf.1 hp
  rw [heq]
  exact lm4 hf (ORDINAL1.def12 i |>.mp hi) hunf

/-- `SPPOL_2:Lm5`: `f is unfolded → f-:p is unfolded`. -/
theorem lm5 {f p : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hunf : TOPREAL1.isUnfolded f) :
    TOPREAL1.isUnfolded (FINSEQ_5.cutBefore f p) := by
  unfold FINSEQ_5.cutBefore
  exact lm3 hf (FINSEQ_4.def4_isNatural hf.1) hunf

/-- `SPPOL_2` cluster registration: `f-:p` is unfolded when `f` is unfolded. -/
theorem cutBefore_isUnfolded {f p : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hunf : TOPREAL1.isUnfolded f) :
    TOPREAL1.isUnfolded (FINSEQ_5.cutBefore f p) := lm5 hf hunf

/-- `SPPOL_2:28` (`Th28`): `f is unfolded → Rev f is unfolded`. -/
theorem th28 {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hunf : TOPREAL1.isUnfolded f) :
    TOPREAL1.isUnfolded (FINSEQ_5.Rev f) := by
  intro i hi h1i hi2
  have hlenN := FINSEQ_1.len_isNatural hf.1
  have hlenR := nat_isReal hlenN
  have hlenRev : FINSEQ_1.len (FINSEQ_5.Rev f) = FINSEQ_1.len f := (FINSEQ_5.def3 hf.1).2.1
  rw [hlenRev] at hi2
  have hiR := nat_isReal hi
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hi1R := nat_isReal hi1N
  have hi2N := NAT_1.add_isNatural hi two_isNat
  have hi2R := nat_isReal hi2N
  have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE hiR) (realE hi1R) h1i (le_succ_nat hi)
  have hi1le : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE hi1R) (realE hi2R) (realE hlenR)
      (by rw [add_two_eq_add_one_add_one hiR]; exact le_succ_nat hi1N) hi2
  have hjN : ORDINAL1.isNatural (FINSEQ_1.len f -ᶜ (i +ᶜ FUNCT_3.one)) :=
    NAT_1.th21 hi1N hlenN hi1le
  have hjR := nat_isReal hjN
  have h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f -ᶜ (i +ᶜ FUNCT_3.one) := by
    have h := (XREAL_1.th9 hi2R hlenR hi1R).mp hi2
    have hsub : (i +ᶜ CARD_1.num2) -ᶜ (i +ᶜ FUNCT_3.one) = FUNCT_3.one := by
      rw [add_two_eq_add_one_add_one hiR, XCMPLX_0.add_comm (realC hi1R) (realC one_isReal),
          ← XCMPLX_1.th26 (realC one_isReal) (realC hi1R)]
    rw [hsub] at h; exact h
  have hj_add_i1 : (FINSEQ_1.len f -ᶜ (i +ᶜ FUNCT_3.one)) +ᶜ (i +ᶜ FUNCT_3.one) = FINSEQ_1.len f :=
    (XCMPLX_1.th27 (realC hlenR) (realC hi1R)).symm
  have hj1_eq : (FINSEQ_1.len f -ᶜ (i +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one = FINSEQ_1.len f -ᶜ i := by
    have h1 : ((FINSEQ_1.len f -ᶜ (i +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one) +ᶜ i = FINSEQ_1.len f := by
      rw [← XCMPLX_1.th1 (realC hjR) (realC one_isReal) (realC hiR),
          XCMPLX_0.add_comm (realC one_isReal) (realC hiR), hj_add_i1]
    have h2 : (FINSEQ_1.len f -ᶜ i) +ᶜ i = FINSEQ_1.len f :=
      (XCMPLX_1.th27 (realC hlenR) (realC hiR)).symm
    exact XCMPLX_1.th2 (realC (XREAL_0.add_isReal hjR one_isReal))
      (realC (XREAL_0.sub_isReal hlenR hiR)) (realC hiR) (h1.trans h2.symm)
  have hj2_le : (FINSEQ_1.len f -ᶜ (i +ᶜ FUNCT_3.one)) +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f := by
    have hsub1 : (FINSEQ_1.len f -ᶜ (i +ᶜ FUNCT_3.one)) +ᶜ CARD_1.num2 = (FINSEQ_1.len f -ᶜ i) +ᶜ FUNCT_3.one := by
      rw [add_two_eq_add_one_add_one hjR, hj1_eq]
    rw [hsub1]
    have hle := (XREAL_1.th6 one_isReal hiR (XREAL_0.sub_isReal hlenR hiR)).mp h1i
    rw [XCMPLX_0.add_comm (realC one_isReal) (realC (XREAL_0.sub_isReal hlenR hiR)),
        XCMPLX_0.add_comm (realC hiR) (realC (XREAL_0.sub_isReal hlenR hiR)),
        ← XCMPLX_1.th27 (realC hlenR) (realC hiR)] at hle
    exact hle
  have hsum1 : ((FINSEQ_1.len f -ᶜ (i +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one) +ᶜ i = FINSEQ_1.len f := by
    rw [hj1_eq, ← XCMPLX_1.th27 (realC hlenR) (realC hiR)]
  have hsum2 : (FINSEQ_1.len f -ᶜ (i +ᶜ FUNCT_3.one)) +ᶜ (i +ᶜ FUNCT_3.one) = FINSEQ_1.len f :=
    hj_add_i1
  have hseg1 := (th2 hf (NAT_1.add_isNatural hjN one_isNat) hi hsum1).symm
  have hseg2 := (th2 hf hjN hi1N hsum2).symm
  have hdom_f : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hi1N).mpr ⟨h1i1, hi1le⟩
  have happ : PARTFUN1.apply_at (FINSEQ_5.Rev f) (i +ᶜ FUNCT_3.one) =
      PARTFUN1.apply_at f ((FINSEQ_1.len f -ᶜ (i +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one) :=
    FINSEQ_5.th58 hf.1 hdom_f
  rw [hseg1, hseg2, happ, XBOOLE_0.inter_comm]
  exact hunf (FINSEQ_1.len f -ᶜ (i +ᶜ FUNCT_3.one)) hjN h1j hj2_le

/-- `SPPOL_2:29` (`Th29`): `g is unfolded ∧ LSeg(p, g/.1) ∩ LSeg(g, 1) = {g/.1} → <*p*> ^ g is unfolded`. -/
theorem th29 {g p : TarskiSet.{u}}
    (hg : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g)
    (hunf : TOPREAL1.isUnfolded g)
    (hinter : TOPREAL1.LSeg2 p (PARTFUN1.apply_at g FUNCT_3.one) ∩
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g FUNCT_3.one =
      TARSKI.singleton (PARTFUN1.apply_at g FUNCT_3.one)) :
    TOPREAL1.isUnfolded (FINSEQ_1.singletonSeq p ^ᶠ g) := by
  intro i hi h1i hi2
  have hpseq := FINSEQ_1.singletonSeq_isFinSequence p
  have hlen_pg : FINSEQ_1.len (FINSEQ_1.singletonSeq p ^ᶠ g) = FUNCT_3.one +ᶜ FINSEQ_1.len g := by
    rw [FINSEQ_1.th22 hpseq hg.1, singleton_len p]
  rw [hlen_pg] at hi2
  have hlenN := FINSEQ_1.len_isNatural hg.1
  have hlenR := nat_isReal hlenN
  by_cases hi1 : i = FUNCT_3.one
  · subst hi1
    have h2leg : CARD_1.num2 ≤ᵉ FINSEQ_1.len g := by
      have h := (XREAL_1.th9 (XREAL_0.add_isReal one_isReal two_isReal)
        (XREAL_0.add_isReal one_isReal hlenR) one_isReal).mp hi2
      rw [XCMPLX_0.add_comm (realC one_isReal) (realC two_isReal),
          XCMPLX_0.add_comm (realC one_isReal) (realC hlenR),
          ← XCMPLX_1.th26 (realC two_isReal) (realC one_isReal),
          ← XCMPLX_1.th26 (realC hlenR) (realC one_isReal)] at h
      exact h
    have h1leg : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g :=
      XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE hlenR) one_lt_two.1 h2leg
    have h1_pg : PARTFUN1.apply_at (FINSEQ_1.singletonSeq p ^ᶠ g) FUNCT_3.one = p := by
      change FUNCT_1.apply (FINSEQ_1.singletonSeq p ^ᶠ g) FUNCT_3.one = p
      rw [FINSEQ_1.th64 hpseq hg.1 one_isNat (XXREAL_0.le_refl (realE one_isReal))
          (by rw [singleton_len p]; exact XXREAL_0.le_refl (realE one_isReal))]
      exact singleton_apply_one p
    have h2_pg : PARTFUN1.apply_at (FINSEQ_1.singletonSeq p ^ᶠ g) CARD_1.num2 =
        PARTFUN1.apply_at g FUNCT_3.one := by
      change FUNCT_1.apply (FINSEQ_1.singletonSeq p ^ᶠ g) CARD_1.num2 = FUNCT_1.apply g FUNCT_3.one
      have hlen1 : FINSEQ_1.len (FINSEQ_1.singletonSeq p) +ᶜ FUNCT_3.one = CARD_1.num2 := by
        rw [singleton_len p, one_add_one]
      rw [← hlen1]
      exact FINSEQ_1.th65 hpseq hg.1 one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1leg
    have hseg1 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.singletonSeq p ^ᶠ g) FUNCT_3.one =
        TOPREAL1.LSeg2 p (PARTFUN1.apply_at g FUNCT_3.one) := by
      have h12 : (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.singletonSeq p ^ᶠ g) := by
        rw [hlen_pg, one_add_one]
        exact XXREAL_0.th2 (realE two_isReal) (realE hlenR)
          (realE (XREAL_0.add_isReal one_isReal hlenR)) h2leg
          (by rw [XCMPLX_0.add_comm (realC one_isReal) (realC hlenR)]; exact le_succ_nat hlenN)
      rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural (XXREAL_0.le_refl (realE one_isReal)) h12,
          one_add_one, h1_pg, h2_pg]
    have hseg2 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.singletonSeq p ^ᶠ g)
        (FUNCT_3.one +ᶜ FUNCT_3.one) =
        TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g FUNCT_3.one := by
      have hlen1 : FINSEQ_1.len (FINSEQ_1.singletonSeq p) +ᶜ FUNCT_3.one = FUNCT_3.one +ᶜ FUNCT_3.one := by
        rw [singleton_len p]
      rw [← hlen1]
      exact th7 hpseq hg.1 one_isNat (XXREAL_0.le_refl (realE one_isReal))
    rw [hseg1, hseg2, one_add_one, h2_pg]
    exact hinter
  · have hiR := nat_isReal hi
    have h2i : CARD_1.num2 ≤ᵉ i := by
      rw [← one_add_one]; exact nat_succ_le_of_lt one_isNat hi ⟨h1i, Ne.symm hi1⟩
    have hjN : ORDINAL1.isNatural (i -ᶜ FUNCT_3.one) := NAT_1.th21 one_isNat hi h1i
    have hjR := nat_isReal hjN
    have h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i -ᶜ FUNCT_3.one := by
      have h := (XREAL_1.th9 two_isReal hiR one_isReal).mp h2i
      have h2m1 : CARD_1.num2 -ᶜ FUNCT_3.one = FUNCT_3.one := by
        rw [← one_add_one, ← XCMPLX_1.th26 (realC one_isReal) (realC one_isReal)]
      rw [h2m1] at h; exact h
    have hj_add : FUNCT_3.one +ᶜ (i -ᶜ FUNCT_3.one) = i := by
      rw [XCMPLX_0.add_comm (realC one_isReal) (realC hjR),
          ← XCMPLX_1.th27 (realC hiR) (realC one_isReal)]
    have hj2_g : (i -ᶜ FUNCT_3.one) +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len g := by
      have h := (XREAL_1.th9 (XREAL_0.add_isReal hiR two_isReal)
        (XREAL_0.add_isReal one_isReal hlenR) one_isReal).mp hi2
      rw [XCMPLX_0.add_comm (realC one_isReal) (realC hlenR),
          ← XCMPLX_1.th26 (realC hlenR) (realC one_isReal),
          ← hj_add, ← XCMPLX_1.th1 (realC one_isReal) (realC hjR) (realC two_isReal),
          XCMPLX_0.add_comm (realC one_isReal) (realC (XREAL_0.add_isReal hjR two_isReal)),
          ← XCMPLX_1.th26 (realC (XREAL_0.add_isReal hjR two_isReal)) (realC one_isReal)] at h
      exact h
    have hj1N := NAT_1.add_isNatural hjN one_isNat
    have hj1R := nat_isReal hj1N
    have h1j1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (i -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one :=
      XXREAL_0.th2 (realE one_isReal) (realE hjR) (realE hj1R) h1j (le_succ_nat hjN)
    have hj1_g : (i -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len g :=
      XXREAL_0.th2 (realE hj1R) (realE (XREAL_0.add_isReal hjR two_isReal)) (realE hlenR)
        (by rw [add_two_eq_add_one_add_one hjR]; exact le_succ_nat hj1N) hj2_g
    have hseg1 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.singletonSeq p ^ᶠ g) i =
        TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g (i -ᶜ FUNCT_3.one) := by
      have hlen1 : FINSEQ_1.len (FINSEQ_1.singletonSeq p) +ᶜ (i -ᶜ FUNCT_3.one) = i := by
        rw [singleton_len p, hj_add]
      exact (congrArg (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.singletonSeq p ^ᶠ g)) hlen1.symm).trans
        (th7 hpseq hg.1 hjN h1j)
    have hseg2 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.singletonSeq p ^ᶠ g) (i +ᶜ FUNCT_3.one) =
        TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g ((i -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) := by
      have heq : FINSEQ_1.len (FINSEQ_1.singletonSeq p) +ᶜ ((i -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) = i +ᶜ FUNCT_3.one := by
        rw [singleton_len p, XCMPLX_1.th1 (realC one_isReal) (realC hjR) (realC one_isReal), hj_add]
      rw [← heq]
      exact th7 hpseq hg.1 hj1N h1j1
    have happ : PARTFUN1.apply_at (FINSEQ_1.singletonSeq p ^ᶠ g) (i +ᶜ FUNCT_3.one) =
        PARTFUN1.apply_at g ((i -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) := by
      change FUNCT_1.apply (FINSEQ_1.singletonSeq p ^ᶠ g) (i +ᶜ FUNCT_3.one) =
        FUNCT_1.apply g ((i -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one)
      have heq : FINSEQ_1.len (FINSEQ_1.singletonSeq p) +ᶜ ((i -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) = i +ᶜ FUNCT_3.one := by
        rw [singleton_len p, XCMPLX_1.th1 (realC one_isReal) (realC hjR) (realC one_isReal), hj_add]
      rw [← heq]
      exact FINSEQ_1.th65 hpseq hg.1 hj1N h1j1 hj1_g
    rw [hseg1, hseg2, happ]
    exact hunf (i -ᶜ FUNCT_3.one) hjN h1j hj2_g

/-- `SPPOL_2:30` (`Th30`): `f is unfolded ∧ k+1 = len f ∧ LSeg(f, k) ∩ LSeg(f/.len f, p) = {f/.len f} → f ^ <*p*> is unfolded`. -/
theorem th30 {f k p : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hk : ORDINAL1.isNatural k) (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hunf : TOPREAL1.isUnfolded f)
    (hklen : k +ᶜ FUNCT_3.one = FINSEQ_1.len f)
    (hinter : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k ∩
      TOPREAL1.LSeg2 (PARTFUN1.apply_at f (FINSEQ_1.len f)) p =
      TARSKI.singleton (PARTFUN1.apply_at f (FINSEQ_1.len f))) :
    TOPREAL1.isUnfolded (f ^ᶠ FINSEQ_1.singletonSeq p) := by
  have hpseq := FINSEQ_1.singletonSeq_isFinSequence p
  have hpof : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier (FINSEQ_1.singletonSeq p) :=
    singleton_isFinSequenceOf hp
  have hrev_of : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier (FINSEQ_5.Rev f) :=
    ⟨(FINSEQ_5.def3 hf.1).1, fun y hy => hf.2 y ((FINSEQ_5.th57 hf.1).2.symm ▸ hy)⟩
  have h1le : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f := by
    rw [← hklen]
    have h := (XREAL_1.th6 zero_isReal (nat_isReal hk) one_isReal).mp (nat_zero_le hk)
    rwa [zero_add_c one_isReal] at h
  have hrev1 : PARTFUN1.apply_at (FINSEQ_5.Rev f) FUNCT_3.one = PARTFUN1.apply_at f (FINSEQ_1.len f) :=
    (FINSEQ_5.th62 hf.1).2.symm
  have hseg_rev1 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_5.Rev f) FUNCT_3.one =
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k :=
    (th2 hf hk one_isNat hklen).symm
  have hpf := apply_at_mem_tr2 hf (FINSEQ_1.len_isNatural hf.1) h1le
    (XXREAL_0.le_refl (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))))
  have hinter' : TOPREAL1.LSeg2 p (PARTFUN1.apply_at (FINSEQ_5.Rev f) FUNCT_3.one) ∩
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_5.Rev f) FUNCT_3.one =
      TARSKI.singleton (PARTFUN1.apply_at (FINSEQ_5.Rev f) FUNCT_3.one) := by
    rw [hrev1, hseg_rev1, LSeg2_symm hp hpf, XBOOLE_0.inter_comm]
    exact hinter
  have hunf_rev : TOPREAL1.isUnfolded (FINSEQ_1.singletonSeq p ^ᶠ FINSEQ_5.Rev f) :=
    th29 hrev_of (th28 hf hunf) hinter'
  have hrev_eq : FINSEQ_5.Rev (FINSEQ_1.singletonSeq p ^ᶠ FINSEQ_5.Rev f) = f ^ᶠ FINSEQ_1.singletonSeq p := by
    rw [FINSEQ_5.th64 hpseq (FINSEQ_5.def3 hf.1).1, FINSEQ_5.th60 p, rev_rev hf.1]
  rw [← hrev_eq]
  exact th28 (concat_isFinSequenceOf hpof hrev_of) hunf_rev

/-- `SPPOL_2:31` (`Th31`): concatenation of two unfolded sequences with clean join is unfolded. -/
theorem th31 {f g k : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hg : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g)
    (hk : ORDINAL1.isNatural k)
    (hunf_f : TOPREAL1.isUnfolded f) (hunf_g : TOPREAL1.isUnfolded g)
    (hklen : k +ᶜ FUNCT_3.one = FINSEQ_1.len f)
    (hinter1 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k ∩
      TOPREAL1.LSeg2 (PARTFUN1.apply_at f (FINSEQ_1.len f)) (PARTFUN1.apply_at g FUNCT_3.one) =
      TARSKI.singleton (PARTFUN1.apply_at f (FINSEQ_1.len f)))
    (hinter2 : TOPREAL1.LSeg2 (PARTFUN1.apply_at f (FINSEQ_1.len f)) (PARTFUN1.apply_at g FUNCT_3.one) ∩
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g FUNCT_3.one =
      TARSKI.singleton (PARTFUN1.apply_at g FUNCT_3.one)) :
    TOPREAL1.isUnfolded (f ^ᶠ g) := by
  intro i hi h1i hi2
  have hlenfN := FINSEQ_1.len_isNatural hf.1
  have hlenfR := nat_isReal hlenfN
  have hlengN := FINSEQ_1.len_isNatural hg.1
  have hlengR := nat_isReal hlengN
  have hiR := nat_isReal hi
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hi1R := nat_isReal hi1N
  rw [FINSEQ_1.th22 hf.1 hg.1] at hi2
  have h1lenf : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f := by
    rw [← hklen]
    have h := (XREAL_1.th6 zero_isReal (nat_isReal hk) one_isReal).mp (nat_zero_le hk)
    rwa [zero_add_c one_isReal] at h
  by_cases hc1 : i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f
  · have hi1f : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f :=
      XXREAL_0.th2 (realE hi1R) (realE (XREAL_0.add_isReal hiR two_isReal)) (realE hlenfR)
        (by rw [add_two_eq_add_one_add_one hiR]; exact le_succ_nat hi1N) hc1
    have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
      XXREAL_0.th2 (realE one_isReal) (realE hiR) (realE hi1R) h1i (le_succ_nat hi)
    have happ : PARTFUN1.apply_at (f ^ᶠ g) (i +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) :=
      FINSEQ_1.th64 hf.1 hg.1 hi1N h1i1 hi1f
    rw [th6 hf.1 hg.1 hi hi1f,
        th6 hf.1 hg.1 hi1N (by rw [← add_two_eq_add_one_add_one hiR]; exact hc1), happ]
    exact hunf_f i hi h1i hc1
  · have hlt_f : FINSEQ_1.len f <ᵉ i +ᶜ CARD_1.num2 :=
      ⟨(XXREAL_0.le_connected (realE hlenfR) (realE (XREAL_0.add_isReal hiR two_isReal))).resolve_right hc1,
       fun h => hc1 (h ▸ XXREAL_0.le_refl (realE hlenfR))⟩
    have hlen_le_i1 : FINSEQ_1.len f ≤ᵉ i +ᶜ FUNCT_3.one := by
      have h := nat_succ_le_of_lt hlenfN (NAT_1.add_isNatural hi two_isNat) hlt_f
      rw [add_two_eq_add_one_add_one hiR] at h
      exact (XREAL_1.th6 hlenfR hi1R one_isReal).mpr h
    by_cases hc2 : i +ᶜ FUNCT_3.one = FINSEQ_1.len f
    · have hik : i = k := XCMPLX_1.th2 (realC hiR) (realC (nat_isReal hk)) (realC one_isReal) (hc2.trans hklen.symm)
      have h1leng : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g := by
        rw [add_two_eq_add_one_add_one hiR, hc2] at hi2
        have h := (XREAL_1.th9 (XREAL_0.add_isReal hlenfR one_isReal)
          (XREAL_0.add_isReal hlenfR hlengR) hlenfR).mp hi2
        rw [XCMPLX_0.add_comm (realC hlenfR) (realC one_isReal),
            XCMPLX_0.add_comm (realC hlenfR) (realC hlengR),
            ← XCMPLX_1.th26 (realC one_isReal) (realC hlenfR),
            ← XCMPLX_1.th26 (realC hlengR) (realC hlenfR)] at h
        exact h
      have hseg1 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (f ^ᶠ g) i =
          TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k := by
        rw [← hik]; exact th6 hf.1 hg.1 hi (by rw [hc2]; exact XXREAL_0.le_refl (realE hlenfR))
      have hseg2 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (f ^ᶠ g) (i +ᶜ FUNCT_3.one) =
          TOPREAL1.LSeg2 (PARTFUN1.apply_at f (FINSEQ_1.len f)) (PARTFUN1.apply_at g FUNCT_3.one) := by
        rw [hc2]
        have hf_ne : f ≠ (∅ : TarskiSet.{u}) := fun h0 => by
          have h0len : FINSEQ_1.len f = (∅ : TarskiSet.{u}) := by rw [h0]; exact FINSEQ_1.len_empty
          exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 (h0len ▸ h1lenf))
        have hg_ne : g ≠ (∅ : TarskiSet.{u}) := fun h0 => by
          have h0len : FINSEQ_1.len g = (∅ : TarskiSet.{u}) := by rw [h0]; exact FINSEQ_1.len_empty
          exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 (h0len ▸ h1leng))
        exact th8 hf.1 hg.1 hf_ne hg_ne
      have happ : PARTFUN1.apply_at (f ^ᶠ g) (i +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f (FINSEQ_1.len f) := by
        rw [hc2]
        exact FINSEQ_1.th64 hf.1 hg.1 hlenfN h1lenf (XXREAL_0.le_refl (realE hlenfR))
      rw [hseg1, hseg2, happ]; exact hinter1
    · have hlen_le_i : FINSEQ_1.len f ≤ᵉ i := by
        have h := nat_succ_le_of_lt hlenfN hi1N ⟨hlen_le_i1, Ne.symm hc2⟩
        exact (XREAL_1.th6 hlenfR hiR one_isReal).mpr h
      by_cases hc3 : i = FINSEQ_1.len f
      · subst hc3
        have h2leng : CARD_1.num2 ≤ᵉ FINSEQ_1.len g := by
          have h := (XREAL_1.th9 (XREAL_0.add_isReal hlenfR two_isReal)
            (XREAL_0.add_isReal hlenfR hlengR) hlenfR).mp hi2
          rw [XCMPLX_0.add_comm (realC hlenfR) (realC two_isReal),
              XCMPLX_0.add_comm (realC hlenfR) (realC hlengR),
              ← XCMPLX_1.th26 (realC two_isReal) (realC hlenfR),
              ← XCMPLX_1.th26 (realC hlengR) (realC hlenfR)] at h
          exact h
        have h1leng : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g :=
          XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE hlengR) one_lt_two.1 h2leng
        have hf_ne : f ≠ (∅ : TarskiSet.{u}) := fun h0 => by
          have h0len : FINSEQ_1.len f = (∅ : TarskiSet.{u}) := by rw [h0]; exact FINSEQ_1.len_empty
          exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 (h0len ▸ h1lenf))
        have hg_ne : g ≠ (∅ : TarskiSet.{u}) := fun h0 => by
          have h0len : FINSEQ_1.len g = (∅ : TarskiSet.{u}) := by rw [h0]; exact FINSEQ_1.len_empty
          exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 (h0len ▸ h1leng))
        have happ : PARTFUN1.apply_at (f ^ᶠ g) (FINSEQ_1.len f +ᶜ FUNCT_3.one) = PARTFUN1.apply_at g FUNCT_3.one :=
          FINSEQ_1.th65 hf.1 hg.1 one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1leng
        rw [th8 hf.1 hg.1 hf_ne hg_ne,
            th7 hf.1 hg.1 one_isNat (XXREAL_0.le_refl (realE one_isReal)), happ]
        exact hinter2
      · have hjN : ORDINAL1.isNatural (i -ᶜ FINSEQ_1.len f) := NAT_1.th21 hlenfN hi hlen_le_i
        have hjR := nat_isReal hjN
        have h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i -ᶜ FINSEQ_1.len f := by
          have hlt := nat_succ_le_of_lt hlenfN hi ⟨hlen_le_i, Ne.symm hc3⟩
          have h := (XREAL_1.th9 (XREAL_0.add_isReal hlenfR one_isReal) hiR hlenfR).mp hlt
          rw [XCMPLX_0.add_comm (realC hlenfR) (realC one_isReal),
              ← XCMPLX_1.th26 (realC one_isReal) (realC hlenfR)] at h
          exact h
        have hj_add : FINSEQ_1.len f +ᶜ (i -ᶜ FINSEQ_1.len f) = i := by
          rw [XCMPLX_0.add_comm (realC hlenfR) (realC hjR),
              ← XCMPLX_1.th27 (realC hiR) (realC hlenfR)]
        have hj2_g : (i -ᶜ FINSEQ_1.len f) +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len g := by
          have h := (XREAL_1.th9 (XREAL_0.add_isReal hiR two_isReal)
            (XREAL_0.add_isReal hlenfR hlengR) hlenfR).mp hi2
          rw [XCMPLX_0.add_comm (realC hlenfR) (realC hlengR),
              ← XCMPLX_1.th26 (realC hlengR) (realC hlenfR),
              ← hj_add, ← XCMPLX_1.th1 (realC hlenfR) (realC hjR) (realC two_isReal),
              XCMPLX_0.add_comm (realC hlenfR) (realC (XREAL_0.add_isReal hjR two_isReal)),
              ← XCMPLX_1.th26 (realC (XREAL_0.add_isReal hjR two_isReal)) (realC hlenfR)] at h
          exact h
        have hj1N := NAT_1.add_isNatural hjN one_isNat
        have hj1R := nat_isReal hj1N
        have h1j1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (i -ᶜ FINSEQ_1.len f) +ᶜ FUNCT_3.one :=
          XXREAL_0.th2 (realE one_isReal) (realE hjR) (realE hj1R) h1j (le_succ_nat hjN)
        have hj1_g : (i -ᶜ FINSEQ_1.len f) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len g :=
          XXREAL_0.th2 (realE hj1R) (realE (XREAL_0.add_isReal hjR two_isReal)) (realE hlengR)
            (by rw [add_two_eq_add_one_add_one hjR]; exact le_succ_nat hj1N) hj2_g
        have hseg1 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (f ^ᶠ g) i =
            TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g (i -ᶜ FINSEQ_1.len f) :=
          (congrArg (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (f ^ᶠ g)) hj_add.symm).trans
            (th7 hf.1 hg.1 hjN h1j)
        have hseg2 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (f ^ᶠ g) (i +ᶜ FUNCT_3.one) =
            TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g ((i -ᶜ FINSEQ_1.len f) +ᶜ FUNCT_3.one) := by
          have heq : FINSEQ_1.len f +ᶜ ((i -ᶜ FINSEQ_1.len f) +ᶜ FUNCT_3.one) = i +ᶜ FUNCT_3.one := by
            rw [XCMPLX_1.th1 (realC hlenfR) (realC hjR) (realC one_isReal), hj_add]
          rw [← heq]; exact th7 hf.1 hg.1 hj1N h1j1
        have happ : PARTFUN1.apply_at (f ^ᶠ g) (i +ᶜ FUNCT_3.one) =
            PARTFUN1.apply_at g ((i -ᶜ FINSEQ_1.len f) +ᶜ FUNCT_3.one) := by
          change FUNCT_1.apply (f ^ᶠ g) (i +ᶜ FUNCT_3.one) =
            FUNCT_1.apply g ((i -ᶜ FINSEQ_1.len f) +ᶜ FUNCT_3.one)
          have heq : FINSEQ_1.len f +ᶜ ((i -ᶜ FINSEQ_1.len f) +ᶜ FUNCT_3.one) = i +ᶜ FUNCT_3.one := by
            rw [XCMPLX_1.th1 (realC hlenfR) (realC hjR) (realC one_isReal), hj_add]
          rw [← heq]; exact FINSEQ_1.th65 hf.1 hg.1 hj1N h1j1 hj1_g
        rw [hseg1, hseg2, happ]
        exact hunf_g (i -ᶜ FINSEQ_1.len f) hjN h1j hj2_g

/-- `SPPOL_2:32` (`Th32`): `f is unfolded ∧ p ∈ LSeg(f, n) → Ins(f, n, p) is unfolded`. -/
theorem th32 {f n p : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hn : ORDINAL1.isNatural n) (hunf : TOPREAL1.isUnfolded f)
    (hp : p ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f n) :
    TOPREAL1.isUnfolded (FINSEQ_5.Ins f n p) := by
  have hb : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n ∧ n +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f :=
    Classical.byContradiction fun hnb => by
      rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural hnb] at hp
      exact not_mem_empty p hp
  obtain ⟨h1n, hn1⟩ := hb
  have hlenN := FINSEQ_1.len_isNatural hf.1
  have hlenR := nat_isReal hlenN
  have hnR := nat_isReal hn
  have hn_le : n ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE hnR) (realE (XREAL_0.add_isReal hnR one_isReal)) (realE hlenR) (le_succ_nat hn) hn1
  have h1n1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE hnR) (realE (XREAL_0.add_isReal hnR one_isReal)) h1n (le_succ_nat hn)
  have hp_seg : p ∈ TOPREAL1.LSeg2 (PARTFUN1.apply_at f n) (PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one)) := by
    rwa [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1n hn1] at hp
  have hpn := apply_at_mem_tr2 hf hn h1n hn_le
  have hpn1 := apply_at_mem_tr2 hf (NAT_1.add_isNatural hn one_isNat) h1n1 hn1
  have hp_car : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := RLTOPSP1.LSeg_sub _ _ _ p hp_seg
  have hpseq := FINSEQ_1.singletonSeq_isFinSequence p
  have hpof : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier (FINSEQ_1.singletonSeq p) :=
    singleton_isFinSequenceOf hp_car
  have hf1_of : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier (FINSEQ_1.cut f n) :=
    FINSEQ_1.cut_isFinSequenceOf hf hn
  have hf2_of : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier (RFINSEQ.drop f n) :=
    RFINSEQ.drop_isFinSequenceOf hf hn
  have hg1_of : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p) :=
    concat_isFinSequenceOf hf1_of hpof
  have hf1_len : FINSEQ_1.len (FINSEQ_1.cut f n) = n := FINSEQ_1.th59 hf.1 hn hn_le
  have hg1_len : FINSEQ_1.len (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p) = n +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hf1_of.1 hpseq, hf1_len, singleton_len p]
  have hf2_len : FINSEQ_1.len (RFINSEQ.drop f n) = FINSEQ_1.len f -ᶜ n :=
    (RFINSEQ.def1_pos hf.1 hn hn_le).1
  have h1f2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len (RFINSEQ.drop f n) := by
    rw [hf2_len]
    have h := (XREAL_1.th9 (XREAL_0.add_isReal hnR one_isReal) hlenR hnR).mp hn1
    rwa [XCMPLX_0.add_comm (realC hnR) (realC one_isReal),
         ← XCMPLX_1.th26 (realC one_isReal) (realC hnR)] at h
  have hf1_last : PARTFUN1.apply_at (FINSEQ_1.cut f n) n = PARTFUN1.apply_at f n := by
    have hdom : n ∈ RELAT_1.dom (FINSEQ_1.cut f n) := by
      rw [← FINSEQ_1.def3 hf1_of.1, hf1_len]
      exact (FINSEQ_1.th1 hn).mpr ⟨h1n, XXREAL_0.le_refl (realE hnR)⟩
    exact FUNCT_1.th47 hf.1.1.2 hdom
  have hf2_first : PARTFUN1.apply_at (RFINSEQ.drop f n) FUNCT_3.one = PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one) := by
    have hdom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (RFINSEQ.drop f n) := by
      rw [← FINSEQ_1.def3 hf2_of.1]
      exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1f2⟩
    change FUNCT_1.apply (RFINSEQ.drop f n) FUNCT_3.one = FUNCT_1.apply f (n +ᶜ FUNCT_3.one)
    rw [(RFINSEQ.def1_pos hf.1 hn hn_le).2 FUNCT_3.one hdom,
        XCMPLX_0.add_comm (realC one_isReal) (realC hnR)]
  have hg1_last : PARTFUN1.apply_at (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p) (n +ᶜ FUNCT_3.one) = p := by
    change FUNCT_1.apply (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p) (n +ᶜ FUNCT_3.one) = p
    have hlen_eq : FINSEQ_1.len (FINSEQ_1.cut f n) +ᶜ FUNCT_3.one = n +ᶜ FUNCT_3.one := by rw [hf1_len]
    rw [← hlen_eq]
    have h := FINSEQ_1.th65 hf1_of.1 hpseq one_isNat (XXREAL_0.le_refl (realE one_isReal))
      (by rw [singleton_len p]; exact XXREAL_0.le_refl (realE one_isReal))
    exact h.trans (singleton_apply_one p)
  have hsplit := TOPREAL1.th5 EUCLID.two_isNatural hp_car hpn hpn1 hp_seg
  have hunf_g1 : TOPREAL1.isUnfolded (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p) := by
    have hkN : ORDINAL1.isNatural (n -ᶜ FUNCT_3.one) := NAT_1.th21 one_isNat hn h1n
    have hk1 : (n -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = FINSEQ_1.len (FINSEQ_1.cut f n) := by
      rw [hf1_len, ← XCMPLX_1.th27 (realC hnR) (realC one_isReal)]
    by_cases hk0 : n -ᶜ FUNCT_3.one = (∅ : TarskiSet.{u})
    · apply th26 hg1_of
      have hn1eq : n = FUNCT_3.one := by
        rw [← hf1_len, ← hk1, hk0, zero_add_c one_isReal]
      rw [hg1_len, hn1eq, one_add_one]; exact XXREAL_0.le_refl (realE two_isReal)
    · have h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n -ᶜ FUNCT_3.one := one_le_of_pos_nat hkN hk0
      have hk_len : (n -ᶜ FUNCT_3.one) +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f := by
        rw [add_two_eq_add_one_add_one (nat_isReal hkN),
            ← XCMPLX_1.th27 (realC hnR) (realC one_isReal)]
        exact hn1
      have hseg_k : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f n) (n -ᶜ FUNCT_3.one) =
          TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (n -ᶜ FUNCT_3.one) :=
        th3 hf.1 hkN hn (by rw [hf1_len, ← XCMPLX_1.th27 (realC hnR) (realC one_isReal)]; exact XXREAL_0.le_refl (realE hnR))
      have hunf_k := hunf (n -ᶜ FUNCT_3.one) hkN h1k hk_len
      rw [← XCMPLX_1.th27 (realC hnR) (realC one_isReal)] at hunf_k
      have hinter_g1 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f n) (n -ᶜ FUNCT_3.one) ∩
          TOPREAL1.LSeg2 (PARTFUN1.apply_at (FINSEQ_1.cut f n) (FINSEQ_1.len (FINSEQ_1.cut f n))) p =
          TARSKI.singleton (PARTFUN1.apply_at (FINSEQ_1.cut f n) (FINSEQ_1.len (FINSEQ_1.cut f n))) := by
        rw [hf1_len, hf1_last, hseg_k]
        refine XBOOLE_0.def10.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
        · obtain ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
          have hx_fn : x ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f n := by
            rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1n hn1, hsplit]
            exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hx2)
          rw [← hunf_k]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hx1, hx_fn⟩
        · have hx_inter : x ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (n -ᶜ FUNCT_3.one) ∩
              TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f n := hunf_k.symm ▸ hx
          have hxeq : x = PARTFUN1.apply_at f n := (TARSKI.def1 _ _).mp hx
          exact (XBOOLE_0.def4 _ _ _).mpr ⟨((XBOOLE_0.def4 _ _ _).mp hx_inter).1, hxeq.symm ▸ LSeg2_left hpn hp_car⟩
      exact th30 hf1_of hkN hp_car (lm3 hf hn hunf) hk1 hinter_g1
  have hg1_n : PARTFUN1.apply_at (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p) n = PARTFUN1.apply_at f n := by
    change FUNCT_1.apply (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p) n = PARTFUN1.apply_at f n
    rw [FINSEQ_1.th64 hf1_of.1 hpseq hn h1n (by rw [hf1_len]; exact XXREAL_0.le_refl (realE hnR))]
    exact hf1_last
  have hseg_g1n : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p) n =
      TOPREAL1.LSeg2 (PARTFUN1.apply_at f n) p := by
    rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1n (by rw [hg1_len]; exact XXREAL_0.le_refl (realE (XREAL_0.add_isReal hnR one_isReal))),
        hg1_n, hg1_last]
  have hinter_mid : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p) n ∩
      TOPREAL1.LSeg2 (PARTFUN1.apply_at (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p)
        (FINSEQ_1.len (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p)))
        (PARTFUN1.apply_at (RFINSEQ.drop f n) FUNCT_3.one) =
      TARSKI.singleton (PARTFUN1.apply_at (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p)
        (FINSEQ_1.len (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p))) := by
    rw [hseg_g1n, hg1_len, hg1_last, hf2_first]
    exact TOPREAL1.th8 EUCLID.two_isNatural hp_car hpn hpn1 hp_seg
  unfold FINSEQ_5.Ins
  by_cases hf2_1 : FINSEQ_1.len (RFINSEQ.drop f n) = FUNCT_3.one
  · have hf2_eq : RFINSEQ.drop f n = FINSEQ_1.singletonSeq (PARTFUN1.apply_at (RFINSEQ.drop f n) FUNCT_3.one) :=
      FINSEQ_5.th14 hf2_of.1 hf2_1
    rw [hf2_eq]
    exact th30 hg1_of hn (hf2_first ▸ hpn1) hunf_g1 hg1_len.symm hinter_mid
  · have h2f2 : CARD_1.num2 ≤ᵉ FINSEQ_1.len (RFINSEQ.drop f n) := by
      rw [← one_add_one]
      exact nat_succ_le_of_lt one_isNat (FINSEQ_1.len_isNatural hf2_of.1) ⟨h1f2, Ne.symm hf2_1⟩
    have hn2_le : n +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f := by
      rw [hf2_len] at h2f2
      have h := (XREAL_1.th6 two_isReal (XREAL_0.sub_isReal hlenR hnR) hnR).mp h2f2
      rw [← XCMPLX_1.th27 (realC hlenR) (realC hnR),
          XCMPLX_0.add_comm (realC two_isReal) (realC hnR)] at h
      exact h
    have hseg_f2_1 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (RFINSEQ.drop f n) FUNCT_3.one =
        TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (n +ᶜ FUNCT_3.one) :=
      th4 hf.1 one_isNat hn hn_le (XXREAL_0.le_refl (realE one_isReal))
    have hunf_n := hunf n hn h1n hn2_le
    have hinter2 : TOPREAL1.LSeg2 (PARTFUN1.apply_at (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p)
        (FINSEQ_1.len (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p)))
        (PARTFUN1.apply_at (RFINSEQ.drop f n) FUNCT_3.one) ∩
        TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (RFINSEQ.drop f n) FUNCT_3.one =
        TARSKI.singleton (PARTFUN1.apply_at (RFINSEQ.drop f n) FUNCT_3.one) := by
      rw [hg1_len, hg1_last, hf2_first, hseg_f2_1]
      refine XBOOLE_0.def10.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
      · obtain ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
        have hx_fn : x ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f n := by
          rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1n hn1, hsplit]
          exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx1)
        rw [← hunf_n]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hx_fn, hx2⟩
      · have hx_inter : x ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f n ∩
            TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (n +ᶜ FUNCT_3.one) := hunf_n.symm ▸ hx
        have hxeq : x = PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one) := (TARSKI.def1 _ _).mp hx
        exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxeq.symm ▸ LSeg2_right hp_car hpn1, ((XBOOLE_0.def4 _ _ _).mp hx_inter).2⟩
    exact th31 hg1_of hf2_of hn hunf_g1 (lm4 hf hn hunf) hg1_len.symm hinter_mid hinter2


/-! ## Section 3: `s.n.c.` Properties (`Th33`–`Th37`, `Lm6`–`Lm9`) -/

private theorem misses_empty_left (B : TarskiSet.{u}) : XBOOLE_0.misses (∅ : TarskiSet.{u}) B := by
  rw [XBOOLE_0.def7]
  exact XBOOLE_0.def10.mpr ⟨fun x hx => ((XBOOLE_0.def4 _ _ _).mp hx).1, fun x hx => absurd hx (not_mem_empty x)⟩

private theorem misses_empty_right (A : TarskiSet.{u}) : XBOOLE_0.misses A (∅ : TarskiSet.{u}) := by
  rw [XBOOLE_0.def7]
  exact XBOOLE_0.def10.mpr ⟨fun x hx => ((XBOOLE_0.def4 _ _ _).mp hx).2, fun x hx => absurd hx (not_mem_empty x)⟩

private theorem misses_mono {A A' B B' : TarskiSet.{u}}
    (hA : A' ⊆ A) (hB : B' ⊆ B) (h : XBOOLE_0.misses A B) : XBOOLE_0.misses A' B' := by
  rw [XBOOLE_0.def7] at h ⊢
  refine XBOOLE_0.def10.mpr ⟨fun x hx => ?_, fun x hx => absurd hx (not_mem_empty x)⟩
  obtain ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
  have hmem : x ∈ A ∩ B := (XBOOLE_0.def4 _ _ _).mpr ⟨hA x h1, hB x h2⟩
  rwa [h] at hmem

private theorem LSegSeq_empty_or_bounds {f i : TarskiSet.{u}}
    (h : ¬ ((FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f)) :
    TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i = (∅ : TarskiSet.{u}) :=
  TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural h

/-- `SPPOL_2:33` (`Th33`): `len f ≤ 2 → f is s.n.c.`. -/
theorem th33 {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hle : FINSEQ_1.len f ≤ᵉ CARD_1.num2) : TOPREAL1.isSNC f := by
  intro i j hi hj hij
  by_cases hbi : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f
  · have h2le : CARD_1.num2 ≤ᵉ i +ᶜ FUNCT_3.one := by
      rw [← one_add_one]; exact (XREAL_1.th6 one_isReal (nat_isReal hi) one_isReal).mp hbi.1
    have h2ltj : CARD_1.num2 <ᵉ j :=
      ⟨XXREAL_0.th2 (realE two_isReal) (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
        (realE (nat_isReal hj)) h2le hij.1,
       fun heq => hij.2 (XXREAL_0.th1 (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
        (realE (nat_isReal hj)) hij.1 (heq ▸ h2le))⟩
    have hnbj : ¬ ((FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j ∧ j +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f) := by
      rintro ⟨_, hj1⟩
      have hjle : j ≤ᵉ CARD_1.num2 :=
        XXREAL_0.th2 (realE (nat_isReal hj)) (realE (nat_isReal (NAT_1.add_isNatural hj one_isNat)))
          (realE two_isReal) (le_succ_nat hj)
          (XXREAL_0.th2 (realE (nat_isReal (NAT_1.add_isNatural hj one_isNat)))
            (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))) (realE two_isReal) hj1 hle)
      exact h2ltj.2 (XXREAL_0.th1 (realE two_isReal) (realE (nat_isReal hj)) h2ltj.1 hjle)
    rw [LSegSeq_empty_or_bounds hnbj]; exact misses_empty_right _
  · rw [LSegSeq_empty_or_bounds hbi]; exact misses_empty_left _

/-- `SPPOL_2:Lm6`: `<*p, q*> is s.n.c.`. -/
theorem lm6 {p q : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    TOPREAL1.isSNC (FINSEQ_1.pairSeq p q) :=
  th33 (pairSeq_isFinSequenceOf hp hq) (by rw [pairSeq_len p q]; exact XXREAL_0.le_refl (realE two_isReal))

/-- `SPPOL_2:Lm7`: `f is s.n.c. → f|n is s.n.c.`. -/
theorem lm7 {f n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hn : ORDINAL1.isNatural n) (hsnc : TOPREAL1.isSNC f) :
    TOPREAL1.isSNC (FINSEQ_1.cut f n) := by
  intro i j hi hj hij
  by_cases hbi : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.cut f n)
  · by_cases hbj : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j ∧ j +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.cut f n)
    · rw [th3 hf.1 hi hn hbi.2, th3 hf.1 hj hn hbj.2]
      exact hsnc i j hi hj hij
    · rw [LSegSeq_empty_or_bounds hbj]; exact misses_empty_right _
  · rw [LSegSeq_empty_or_bounds hbi]; exact misses_empty_left _

/-- `SPPOL_2:Lm8`: `f is s.n.c. → f/^n is s.n.c.`. -/
theorem lm8 {f n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hn : ORDINAL1.isNatural n) (hsnc : TOPREAL1.isSNC f) :
    TOPREAL1.isSNC (RFINSEQ.drop f n) := by
  intro i j hi hj hij
  by_cases hbi : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (RFINSEQ.drop f n)
  · by_cases hbj : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j ∧ j +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (RFINSEQ.drop f n)
    · have hlenN := FINSEQ_1.len_isNatural hf.1
      have hnf : n ≤ᵉ FINSEQ_1.len f := Classical.byContradiction fun hlt => by
        have hfn : FINSEQ_1.len f <ᵉ n :=
          ⟨(XXREAL_0.le_connected (realE (nat_isReal hlenN)) (realE (nat_isReal hn))).resolve_right hlt,
           fun h => hlt (h.symm ▸ XXREAL_0.le_refl (realE (nat_isReal hn)))⟩
        have h0 : FINSEQ_1.len (RFINSEQ.drop f n) = (∅ : TarskiSet.{u}) := by
          rw [RFINSEQ.drop_eq_empty_of_lt hf.1 hn hfn]; exact FINSEQ_1.len_empty
        rw [h0] at hbi
        have h10 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (∅ : TarskiSet.{u}) :=
          XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE zero_isReal) hbi.1
            (XXREAL_0.th2 (realE (nat_isReal hi)) (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
              (realE zero_isReal) (le_succ_nat hi) hbi.2)
        exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 h10)
      rw [th4 hf.1 hi hn hnf hbi.1, th4 hf.1 hj hn hnf hbj.1]
      have hni_lt : (n +ᶜ i) +ᶜ FUNCT_3.one <ᵉ n +ᶜ j := by
        have hle := (XREAL_1.th6 (nat_isReal (NAT_1.add_isNatural hi one_isNat)) (nat_isReal hj) (nat_isReal hn)).mp hij.1
        rw [XCMPLX_0.add_comm (realC (nat_isReal (NAT_1.add_isNatural hi one_isNat))) (realC (nat_isReal hn)),
            XCMPLX_0.add_comm (realC (nat_isReal hj)) (realC (nat_isReal hn)),
            XCMPLX_1.th1 (realC (nat_isReal hn)) (realC (nat_isReal hi)) (realC one_isReal)] at hle
        refine ⟨hle, fun heq => hij.2 ?_⟩
        rw [← XCMPLX_1.th1 (realC (nat_isReal hn)) (realC (nat_isReal hi)) (realC one_isReal),
            XCMPLX_0.add_comm (realC (nat_isReal hn)) (realC (nat_isReal (NAT_1.add_isNatural hi one_isNat))),
            XCMPLX_0.add_comm (realC (nat_isReal hn)) (realC (nat_isReal hj))] at heq
        exact XCMPLX_1.th2 (realC (nat_isReal (NAT_1.add_isNatural hi one_isNat))) (realC (nat_isReal hj)) (realC (nat_isReal hn)) heq
      exact hsnc (n +ᶜ i) (n +ᶜ j) (NAT_1.add_isNatural hn hi) (NAT_1.add_isNatural hn hj) hni_lt
    · rw [LSegSeq_empty_or_bounds hbj]; exact misses_empty_right _
  · rw [LSegSeq_empty_or_bounds hbi]; exact misses_empty_left _

/-- `SPPOL_2` cluster registration: `f|n` is s.n.c. when `f` is s.n.c. -/
theorem cut_isSNC {f n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hn : ORDINAL1.isNatural n) (hsnc : TOPREAL1.isSNC f) :
    TOPREAL1.isSNC (FINSEQ_1.cut f n) := lm7 hf hn hsnc

/-- `SPPOL_2` cluster registration: `f/^n` is s.n.c. when `f` is s.n.c. -/
theorem drop_isSNC {f n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hn : ORDINAL1.isNatural n) (hsnc : TOPREAL1.isSNC f) :
    TOPREAL1.isSNC (RFINSEQ.drop f n) := lm8 hf hn hsnc

/-- `SPPOL_2:Lm9`: `f is s.n.c. → f-:p is s.n.c.`. -/
theorem lm9 {f p : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hsnc : TOPREAL1.isSNC f) :
    TOPREAL1.isSNC (FINSEQ_5.cutBefore f p) := by
  unfold FINSEQ_5.cutBefore
  exact lm7 hf (FINSEQ_4.def4_isNatural hf.1) hsnc

/-- `SPPOL_2` cluster registration: `f-:p` is s.n.c. when `f` is s.n.c. -/
theorem cutBefore_isSNC {f p : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hsnc : TOPREAL1.isSNC f) :
    TOPREAL1.isSNC (FINSEQ_5.cutBefore f p) := lm9 hf hsnc

/-- `SPPOL_2:34` (`Th34`): `p ∈ rng f ∧ f is s.n.c. → f:-p is s.n.c.`. -/
theorem th34 {f p : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hp : p ∈ RELAT_1.rng f) (hsnc : TOPREAL1.isSNC f) :
    TOPREAL1.isSNC (FINSEQ_5.cutAfter f p) := by
  obtain ⟨i, hi, _, heq⟩ := FINSEQ_5.th49 hf.1 hp
  rw [heq]
  exact lm8 hf ((ORDINAL1.def12 i).mp hi) hsnc

/-- `SPPOL_2:35` (`Th35`): `f is s.n.c. → Rev f is s.n.c.`. -/
theorem th35 {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hsnc : TOPREAL1.isSNC f) :
    TOPREAL1.isSNC (FINSEQ_5.Rev f) := by
  intro i j hi hj hij
  have hlenRev : FINSEQ_1.len (FINSEQ_5.Rev f) = FINSEQ_1.len f := (FINSEQ_5.def3 hf.1).2.1
  by_cases hbi : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_5.Rev f)
  · by_cases hbj : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j ∧ j +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_5.Rev f)
    · rw [hlenRev] at hbi hbj
      have hlenN := FINSEQ_1.len_isNatural hf.1
      have hlenR := nat_isReal hlenN
      have hiR := nat_isReal hi
      have hjR := nat_isReal hj
      have hile : i ≤ᵉ FINSEQ_1.len f :=
        XXREAL_0.th2 (realE hiR) (realE (XREAL_0.add_isReal hiR one_isReal)) (realE hlenR) (le_succ_nat hi) hbi.2
      have hjle : j ≤ᵉ FINSEQ_1.len f :=
        XXREAL_0.th2 (realE hjR) (realE (XREAL_0.add_isReal hjR one_isReal)) (realE hlenR) (le_succ_nat hj) hbj.2
      have hi'N : ORDINAL1.isNatural (FINSEQ_1.len f -ᶜ j) := NAT_1.th21 hj hlenN hjle
      have hj'N : ORDINAL1.isNatural (FINSEQ_1.len f -ᶜ i) := NAT_1.th21 hi hlenN hile
      have hsum_i : (FINSEQ_1.len f -ᶜ i) +ᶜ i = FINSEQ_1.len f := (XCMPLX_1.th27 (realC hlenR) (realC hiR)).symm
      have hsum_j : (FINSEQ_1.len f -ᶜ j) +ᶜ j = FINSEQ_1.len f := (XCMPLX_1.th27 (realC hlenR) (realC hjR)).symm
      rw [(th2 hf hj'N hi hsum_i).symm, (th2 hf hi'N hj hsum_j).symm]
      have hlt' : (FINSEQ_1.len f -ᶜ j) +ᶜ FUNCT_3.one <ᵉ FINSEQ_1.len f -ᶜ i := by
        -- equivalent to (len f - j + 1) + (i + j) < (len f - i) + (i + j), i.e., len f + i + 1 < len f + j
        have hi'R := nat_isReal hi'N
        have hj'R := nat_isReal hj'N
        have hstep : ((FINSEQ_1.len f -ᶜ j) +ᶜ FUNCT_3.one) +ᶜ (i +ᶜ j) = FINSEQ_1.len f +ᶜ (i +ᶜ FUNCT_3.one) := by
          rw [XCMPLX_0.add_comm (realC hiR) (realC hjR),
              XCMPLX_1.th1 (realC (XREAL_0.add_isReal hi'R one_isReal)) (realC hjR) (realC hiR),
              XCMPLX_0.add_comm (realC hi'R) (realC one_isReal),
              ← XCMPLX_1.th1 (realC one_isReal) (realC hi'R) (realC hjR),
              hsum_j,
              XCMPLX_0.add_comm (realC one_isReal) (realC hlenR),
              ← XCMPLX_1.th1 (realC hlenR) (realC one_isReal) (realC hiR),
              XCMPLX_0.add_comm (realC one_isReal) (realC hiR)]
        have hstep2 : (FINSEQ_1.len f -ᶜ i) +ᶜ (i +ᶜ j) = FINSEQ_1.len f +ᶜ j := by
          rw [XCMPLX_1.th1 (realC hj'R) (realC hiR) (realC hjR), hsum_i]
        have hle_sum : FINSEQ_1.len f +ᶜ (i +ᶜ FUNCT_3.one) ≤ᵉ FINSEQ_1.len f +ᶜ j := by
          have h := (XREAL_1.th6 (XREAL_0.add_isReal hiR one_isReal) hjR hlenR).mp hij.1
          rwa [XCMPLX_0.add_comm (realC (XREAL_0.add_isReal hiR one_isReal)) (realC hlenR),
               XCMPLX_0.add_comm (realC hjR) (realC hlenR)] at h
        rw [← hstep, ← hstep2] at hle_sum
        have hle' := (XREAL_1.th6 (XREAL_0.add_isReal hi'R one_isReal) hj'R (XREAL_0.add_isReal hiR hjR)).mpr hle_sum
        refine ⟨hle', fun heq => hij.2 ?_⟩
        have heq2 : FINSEQ_1.len f +ᶜ (i +ᶜ FUNCT_3.one) = FINSEQ_1.len f +ᶜ j := by
          rw [← hstep, ← hstep2, heq]
        rw [XCMPLX_0.add_comm (realC hlenR) (realC (XREAL_0.add_isReal hiR one_isReal)),
            XCMPLX_0.add_comm (realC hlenR) (realC hjR)] at heq2
        exact XCMPLX_1.th2 (realC (XREAL_0.add_isReal hiR one_isReal)) (realC hjR) (realC hlenR) heq2
      have hmiss := hsnc (FINSEQ_1.len f -ᶜ j) (FINSEQ_1.len f -ᶜ i) hi'N hj'N hlt'
      rw [XBOOLE_0.def7] at hmiss ⊢
      rw [XBOOLE_0.inter_comm]; exact hmiss
    · rw [LSegSeq_empty_or_bounds hbj]; exact misses_empty_right _
  · rw [LSegSeq_empty_or_bounds hbi]; exact misses_empty_left _

/-- `SPPOL_2:36` (`Th36`): concatenation of two s.n.c. sequences with disjoint `L~` and clean join is s.n.c. -/
theorem th36 {f g : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hg : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g)
    (hsnc_f : TOPREAL1.isSNC f) (hsnc_g : TOPREAL1.isSNC g)
    (hmiss_fg : XBOOLE_0.misses
      (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f)
      (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g))
    (hmiss_f : ∀ i, ORDINAL1.isNatural i → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i →
      i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f →
      XBOOLE_0.misses
        (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i)
        (TOPREAL1.LSeg2 (PARTFUN1.apply_at f (FINSEQ_1.len f)) (PARTFUN1.apply_at g FUNCT_3.one)))
    (hmiss_g : ∀ i, ORDINAL1.isNatural i → (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ i →
      i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len g →
      XBOOLE_0.misses
        (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g i)
        (TOPREAL1.LSeg2 (PARTFUN1.apply_at f (FINSEQ_1.len f)) (PARTFUN1.apply_at g FUNCT_3.one))) :
    TOPREAL1.isSNC (f ^ᶠ g) := by
  intro i j hi hj hij
  by_cases hbi : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (f ^ᶠ g)
  · by_cases hbj : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j ∧ j +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (f ^ᶠ g)
    · rw [FINSEQ_1.th22 hf.1 hg.1] at hbi hbj
      have hlenfN := FINSEQ_1.len_isNatural hf.1
      have hlenfR := nat_isReal hlenfN
      have hlengN := FINSEQ_1.len_isNatural hg.1
      have hlengR := nat_isReal hlengN
      have hiR := nat_isReal hi
      have hjR := nat_isReal hj
      -- Case split on i < len f, i = len f, i > len f
      rcases XXREAL_0.le_connected (realE hiR) (realE hlenfR) with hi_le | hlen_le_i
      · by_cases hi_eq : i = FINSEQ_1.len f
        · -- i = len f; then len f + 1 < j, so k = j - len f ≥ 2
          subst hi_eq
          have hj_gt : FINSEQ_1.len f ≤ᵉ j :=
            XXREAL_0.th2 (realE hlenfR) (realE (XREAL_0.add_isReal hlenfR one_isReal)) (realE hjR) (le_succ_nat hlenfN) hij.1
          have hkN : ORDINAL1.isNatural (j -ᶜ FINSEQ_1.len f) := NAT_1.th21 hlenfN hj hj_gt
          have hkR := nat_isReal hkN
          have hk_add : FINSEQ_1.len f +ᶜ (j -ᶜ FINSEQ_1.len f) = j := by
            rw [XCMPLX_0.add_comm (realC hlenfR) (realC hkR), ← XCMPLX_1.th27 (realC hjR) (realC hlenfR)]
          have h2k : CARD_1.num2 ≤ᵉ j -ᶜ FINSEQ_1.len f := by
            have hlt := nat_succ_le_of_lt (NAT_1.add_isNatural hlenfN one_isNat) hj hij
            rw [← add_two_eq_add_one_add_one hlenfR] at hlt
            have h := (XREAL_1.th9 (XREAL_0.add_isReal hlenfR two_isReal) hjR hlenfR).mp hlt
            rwa [XCMPLX_0.add_comm (realC hlenfR) (realC two_isReal),
                 ← XCMPLX_1.th26 (realC two_isReal) (realC hlenfR)] at h
          have h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j -ᶜ FINSEQ_1.len f :=
            XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE hkR) one_lt_two.1 h2k
          have hk1_g : (j -ᶜ FINSEQ_1.len f) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len g := by
            have h := (XREAL_1.th9 (XREAL_0.add_isReal hjR one_isReal) (XREAL_0.add_isReal hlenfR hlengR) hlenfR).mp hbj.2
            rw [XCMPLX_0.add_comm (realC hlenfR) (realC hlengR),
                ← XCMPLX_1.th26 (realC hlengR) (realC hlenfR),
                ← hk_add, ← XCMPLX_1.th1 (realC hlenfR) (realC hkR) (realC one_isReal),
                XCMPLX_0.add_comm (realC hlenfR) (realC (XREAL_0.add_isReal hkR one_isReal)),
                ← XCMPLX_1.th26 (realC (XREAL_0.add_isReal hkR one_isReal)) (realC hlenfR)] at h
            exact h
          have hf_ne : f ≠ (∅ : TarskiSet.{u}) := fun h0 => by
            have h0len : FINSEQ_1.len f = (∅ : TarskiSet.{u}) := by rw [h0]; exact FINSEQ_1.len_empty
            exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 (h0len ▸ hbi.1))
          have hg_ne : g ≠ (∅ : TarskiSet.{u}) := fun h0 => by
            have h0len : FINSEQ_1.len g = (∅ : TarskiSet.{u}) := by rw [h0]; exact FINSEQ_1.len_empty
            have h1g : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g :=
              XXREAL_0.th2 (realE one_isReal) (realE (XREAL_0.add_isReal hkR one_isReal)) (realE hlengR)
                (XXREAL_0.th2 (realE one_isReal) (realE hkR) (realE (XREAL_0.add_isReal hkR one_isReal)) h1k (le_succ_nat hkN)) hk1_g
            exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 (h0len ▸ h1g))
          have hseg_j : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (f ^ᶠ g) j =
              TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g (j -ᶜ FINSEQ_1.len f) :=
            (congrArg (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (f ^ᶠ g)) hk_add.symm).trans
              (th7 hf.1 hg.1 hkN h1k)
          rw [th8 hf.1 hg.1 hf_ne hg_ne, hseg_j]
          have hm := hmiss_g (j -ᶜ FINSEQ_1.len f) hkN h2k hk1_g
          rw [XBOOLE_0.def7] at hm ⊢; rw [XBOOLE_0.inter_comm]; exact hm
        · -- i < len f, so i + 1 ≤ len f
          have hi1_f : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := nat_succ_le_of_lt hi hlenfN ⟨hi_le, hi_eq⟩
          rw [th6 hf.1 hg.1 hi hi1_f]
          -- Subcase on j < len f, j = len f, j > len f
          rcases XXREAL_0.le_connected (realE hjR) (realE hlenfR) with hj_le | hlen_le_j
          · by_cases hj_eq : j = FINSEQ_1.len f
            · subst hj_eq
              have hi2_f : i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f := by
                rw [add_two_eq_add_one_add_one hiR]
                exact nat_succ_le_of_lt (NAT_1.add_isNatural hi one_isNat) hlenfN hij
              have hf_ne : f ≠ (∅ : TarskiSet.{u}) := fun h0 => by
                have h0len : FINSEQ_1.len f = (∅ : TarskiSet.{u}) := by rw [h0]; exact FINSEQ_1.len_empty
                exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 (h0len ▸ hbj.1))
              have hg_ne : g ≠ (∅ : TarskiSet.{u}) := fun h0 => by
                have h0len : FINSEQ_1.len g = (∅ : TarskiSet.{u}) := by rw [h0]; exact FINSEQ_1.len_empty
                rw [h0len, add_zero_c hlenfR] at hbj
                have h10 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (∅ : TarskiSet.{u}) := by
                  have h := (XREAL_1.th9 (XREAL_0.add_isReal hlenfR one_isReal) hlenfR hlenfR).mp hbj.2
                  rwa [XCMPLX_0.add_comm (realC hlenfR) (realC one_isReal),
                       ← XCMPLX_1.th26 (realC one_isReal) (realC hlenfR),
                       XCMPLX_1.th14 (realC hlenfR)] at h
                exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 h10)
              rw [th8 hf.1 hg.1 hf_ne hg_ne]
              exact hmiss_f i hi hbi.1 hi2_f
            · have hj1_f : j +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := nat_succ_le_of_lt hj hlenfN ⟨hj_le, hj_eq⟩
              rw [th6 hf.1 hg.1 hj hj1_f]
              exact hsnc_f i j hi hj hij
          · by_cases hj_eq : j = FINSEQ_1.len f
            · subst hj_eq
              have hi2_f : i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f := by
                rw [add_two_eq_add_one_add_one hiR]
                exact nat_succ_le_of_lt (NAT_1.add_isNatural hi one_isNat) hlenfN hij
              have hf_ne : f ≠ (∅ : TarskiSet.{u}) := fun h0 => by
                have h0len : FINSEQ_1.len f = (∅ : TarskiSet.{u}) := by rw [h0]; exact FINSEQ_1.len_empty
                exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 (h0len ▸ hbj.1))
              have hg_ne : g ≠ (∅ : TarskiSet.{u}) := fun h0 => by
                have h0len : FINSEQ_1.len g = (∅ : TarskiSet.{u}) := by rw [h0]; exact FINSEQ_1.len_empty
                rw [h0len, add_zero_c hlenfR] at hbj
                have h10 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (∅ : TarskiSet.{u}) := by
                  have h := (XREAL_1.th9 (XREAL_0.add_isReal hlenfR one_isReal) hlenfR hlenfR).mp hbj.2
                  rwa [XCMPLX_0.add_comm (realC hlenfR) (realC one_isReal),
                       ← XCMPLX_1.th26 (realC one_isReal) (realC hlenfR),
                       XCMPLX_1.th14 (realC hlenfR)] at h
                exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 h10)
              rw [th8 hf.1 hg.1 hf_ne hg_ne]
              exact hmiss_f i hi hbi.1 hi2_f
            · -- len f < j: LSeg(f, i) ⊆ L~f and LSeg(f^g, j) = LSeg(g, j - len f) ⊆ L~g
              have hkN : ORDINAL1.isNatural (j -ᶜ FINSEQ_1.len f) := NAT_1.th21 hlenfN hj hlen_le_j
              have hkR := nat_isReal hkN
              have hk_add : FINSEQ_1.len f +ᶜ (j -ᶜ FINSEQ_1.len f) = j := by
                rw [XCMPLX_0.add_comm (realC hlenfR) (realC hkR), ← XCMPLX_1.th27 (realC hjR) (realC hlenfR)]
              have h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j -ᶜ FINSEQ_1.len f := by
                have hlt := nat_succ_le_of_lt hlenfN hj ⟨hlen_le_j, Ne.symm hj_eq⟩
                have h := (XREAL_1.th9 (XREAL_0.add_isReal hlenfR one_isReal) hjR hlenfR).mp hlt
                rwa [XCMPLX_0.add_comm (realC hlenfR) (realC one_isReal),
                     ← XCMPLX_1.th26 (realC one_isReal) (realC hlenfR)] at h
              have hseg_j : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (f ^ᶠ g) j =
                  TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g (j -ᶜ FINSEQ_1.len f) :=
                (congrArg (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (f ^ᶠ g)) hk_add.symm).trans
                  (th7 hf.1 hg.1 hkN h1k)
              rw [hseg_j]
              exact misses_mono (fun x hx => th17 hi hx) (fun x hx => th17 hkN hx) hmiss_fg
      · by_cases hi_eq : i = FINSEQ_1.len f
        · -- duplicate of i = len f
          subst hi_eq
          have hj_gt : FINSEQ_1.len f ≤ᵉ j :=
            XXREAL_0.th2 (realE hlenfR) (realE (XREAL_0.add_isReal hlenfR one_isReal)) (realE hjR) (le_succ_nat hlenfN) hij.1
          have hkN : ORDINAL1.isNatural (j -ᶜ FINSEQ_1.len f) := NAT_1.th21 hlenfN hj hj_gt
          have hkR := nat_isReal hkN
          have hk_add : FINSEQ_1.len f +ᶜ (j -ᶜ FINSEQ_1.len f) = j := by
            rw [XCMPLX_0.add_comm (realC hlenfR) (realC hkR), ← XCMPLX_1.th27 (realC hjR) (realC hlenfR)]
          have h2k : CARD_1.num2 ≤ᵉ j -ᶜ FINSEQ_1.len f := by
            have hlt := nat_succ_le_of_lt (NAT_1.add_isNatural hlenfN one_isNat) hj hij
            rw [← add_two_eq_add_one_add_one hlenfR] at hlt
            have h := (XREAL_1.th9 (XREAL_0.add_isReal hlenfR two_isReal) hjR hlenfR).mp hlt
            rwa [XCMPLX_0.add_comm (realC hlenfR) (realC two_isReal),
                 ← XCMPLX_1.th26 (realC two_isReal) (realC hlenfR)] at h
          have h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j -ᶜ FINSEQ_1.len f :=
            XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE hkR) one_lt_two.1 h2k
          have hk1_g : (j -ᶜ FINSEQ_1.len f) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len g := by
            have h := (XREAL_1.th9 (XREAL_0.add_isReal hjR one_isReal) (XREAL_0.add_isReal hlenfR hlengR) hlenfR).mp hbj.2
            rw [XCMPLX_0.add_comm (realC hlenfR) (realC hlengR),
                ← XCMPLX_1.th26 (realC hlengR) (realC hlenfR),
                ← hk_add, ← XCMPLX_1.th1 (realC hlenfR) (realC hkR) (realC one_isReal),
                XCMPLX_0.add_comm (realC hlenfR) (realC (XREAL_0.add_isReal hkR one_isReal)),
                ← XCMPLX_1.th26 (realC (XREAL_0.add_isReal hkR one_isReal)) (realC hlenfR)] at h
            exact h
          have hf_ne : f ≠ (∅ : TarskiSet.{u}) := fun h0 => by
            have h0len : FINSEQ_1.len f = (∅ : TarskiSet.{u}) := by rw [h0]; exact FINSEQ_1.len_empty
            exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 (h0len ▸ hbi.1))
          have hg_ne : g ≠ (∅ : TarskiSet.{u}) := fun h0 => by
            have h0len : FINSEQ_1.len g = (∅ : TarskiSet.{u}) := by rw [h0]; exact FINSEQ_1.len_empty
            have h1g : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g :=
              XXREAL_0.th2 (realE one_isReal) (realE (XREAL_0.add_isReal hkR one_isReal)) (realE hlengR)
                (XXREAL_0.th2 (realE one_isReal) (realE hkR) (realE (XREAL_0.add_isReal hkR one_isReal)) h1k (le_succ_nat hkN)) hk1_g
            exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 (h0len ▸ h1g))
          have hseg_j : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (f ^ᶠ g) j =
              TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g (j -ᶜ FINSEQ_1.len f) :=
            (congrArg (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (f ^ᶠ g)) hk_add.symm).trans
              (th7 hf.1 hg.1 hkN h1k)
          rw [th8 hf.1 hg.1 hf_ne hg_ne, hseg_j]
          have hm := hmiss_g (j -ᶜ FINSEQ_1.len f) hkN h2k hk1_g
          rw [XBOOLE_0.def7] at hm ⊢; rw [XBOOLE_0.inter_comm]; exact hm
        · -- len f < i < j
          have hlen_le_j : FINSEQ_1.len f ≤ᵉ j :=
            XXREAL_0.th2 (realE hlenfR) (realE hiR) (realE hjR) hlen_le_i
              (XXREAL_0.th2 (realE hiR) (realE (XREAL_0.add_isReal hiR one_isReal)) (realE hjR) (le_succ_nat hi) hij.1)
          have haN : ORDINAL1.isNatural (i -ᶜ FINSEQ_1.len f) := NAT_1.th21 hlenfN hi hlen_le_i
          have hbN : ORDINAL1.isNatural (j -ᶜ FINSEQ_1.len f) := NAT_1.th21 hlenfN hj hlen_le_j
          have haR := nat_isReal haN
          have hbR := nat_isReal hbN
          have ha_add : FINSEQ_1.len f +ᶜ (i -ᶜ FINSEQ_1.len f) = i := by
            rw [XCMPLX_0.add_comm (realC hlenfR) (realC haR), ← XCMPLX_1.th27 (realC hiR) (realC hlenfR)]
          have hb_add : FINSEQ_1.len f +ᶜ (j -ᶜ FINSEQ_1.len f) = j := by
            rw [XCMPLX_0.add_comm (realC hlenfR) (realC hbR), ← XCMPLX_1.th27 (realC hjR) (realC hlenfR)]
          have h1a : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i -ᶜ FINSEQ_1.len f := by
            have hlt := nat_succ_le_of_lt hlenfN hi ⟨hlen_le_i, Ne.symm hi_eq⟩
            have h := (XREAL_1.th9 (XREAL_0.add_isReal hlenfR one_isReal) hiR hlenfR).mp hlt
            rwa [XCMPLX_0.add_comm (realC hlenfR) (realC one_isReal),
                 ← XCMPLX_1.th26 (realC one_isReal) (realC hlenfR)] at h
          have hab_lt : (i -ᶜ FINSEQ_1.len f) +ᶜ FUNCT_3.one <ᵉ j -ᶜ FINSEQ_1.len f := by
            have h := (XREAL_1.th9 (XREAL_0.add_isReal hiR one_isReal) hjR hlenfR).mp hij.1
            have hsub : (i +ᶜ FUNCT_3.one) -ᶜ FINSEQ_1.len f = (i -ᶜ FINSEQ_1.len f) +ᶜ FUNCT_3.one := by
              have h1 : i +ᶜ FUNCT_3.one = ((i -ᶜ FINSEQ_1.len f) +ᶜ FUNCT_3.one) +ᶜ FINSEQ_1.len f := by
                rw [XCMPLX_0.add_comm (realC (XREAL_0.add_isReal haR one_isReal)) (realC hlenfR),
                    XCMPLX_1.th1 (realC hlenfR) (realC haR) (realC one_isReal), ha_add]
              rw [h1, ← XCMPLX_1.th26 (realC (XREAL_0.add_isReal haR one_isReal)) (realC hlenfR)]
            rw [hsub] at h
            refine ⟨h, fun heq => hij.2 ?_⟩
            have hsum : FINSEQ_1.len f +ᶜ ((i -ᶜ FINSEQ_1.len f) +ᶜ FUNCT_3.one) = FINSEQ_1.len f +ᶜ (j -ᶜ FINSEQ_1.len f) :=
              congrArg (fun z => FINSEQ_1.len f +ᶜ z) heq
            rwa [XCMPLX_1.th1 (realC hlenfR) (realC haR) (realC one_isReal), ha_add, hb_add] at hsum
          have h1b : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j -ᶜ FINSEQ_1.len f :=
            XXREAL_0.th2 (realE one_isReal) (realE (XREAL_0.add_isReal haR one_isReal)) (realE hbR)
              (XXREAL_0.th2 (realE one_isReal) (realE haR) (realE (XREAL_0.add_isReal haR one_isReal)) h1a (le_succ_nat haN)) hab_lt.1
          have hseg_i : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (f ^ᶠ g) i =
              TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g (i -ᶜ FINSEQ_1.len f) :=
            (congrArg (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (f ^ᶠ g)) ha_add.symm).trans
              (th7 hf.1 hg.1 haN h1a)
          have hseg_j : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (f ^ᶠ g) j =
              TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural g (j -ᶜ FINSEQ_1.len f) :=
            (congrArg (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (f ^ᶠ g)) hb_add.symm).trans
              (th7 hf.1 hg.1 hbN h1b)
          rw [hseg_i, hseg_j]
          exact hsnc_g (i -ᶜ FINSEQ_1.len f) (j -ᶜ FINSEQ_1.len f) haN hbN hab_lt
    · rw [LSegSeq_empty_or_bounds hbj]; exact misses_empty_right _
  · rw [LSegSeq_empty_or_bounds hbi]; exact misses_empty_left _

/-- `SPPOL_2:37` (`Th37`): `f is unfolded ∧ f is s.n.c. ∧ p ∈ LSeg(f, n) ∧ p ∉ rng f → Ins(f, n, p) is s.n.c.`. -/
theorem th37 {f n p : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hn : ORDINAL1.isNatural n) (hunf : TOPREAL1.isUnfolded f) (hsnc : TOPREAL1.isSNC f)
    (hp : p ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f n)
    (hp_not_rng : p ∉ RELAT_1.rng f) :
    TOPREAL1.isSNC (FINSEQ_5.Ins f n p) := by
  have hb : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n ∧ n +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f :=
    Classical.byContradiction fun hnb => by
      rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural hnb] at hp
      exact not_mem_empty p hp
  obtain ⟨h1n, hn1⟩ := hb
  have hlenN := FINSEQ_1.len_isNatural hf.1
  have hlenR := nat_isReal hlenN
  have hnR := nat_isReal hn
  have hn1N := NAT_1.add_isNatural hn one_isNat
  have hn1R := nat_isReal hn1N
  have hn_le : n ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE hnR) (realE hn1R) (realE hlenR) (le_succ_nat hn) hn1
  have h1n1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE hnR) (realE hn1R) h1n (le_succ_nat hn)
  have hp_seg : p ∈ TOPREAL1.LSeg2 (PARTFUN1.apply_at f n) (PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one)) := by
    rwa [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1n hn1] at hp
  have hpn := apply_at_mem_tr2 hf hn h1n hn_le
  have hpn1 := apply_at_mem_tr2 hf hn1N h1n1 hn1
  have hp_car : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := RLTOPSP1.LSeg_sub _ _ _ p hp_seg
  have hsplit := TOPREAL1.th5 EUCLID.two_isNatural hp_car hpn hpn1 hp_seg
  have hcap := TOPREAL1.th8 EUCLID.two_isNatural hp_car hpn hpn1 hp_seg
  have hpn_rng : PARTFUN1.apply_at f n ∈ RELAT_1.rng f := by
    have hdom : n ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hn).mpr ⟨h1n, hn_le⟩
    exact (FUNCT_1.def3 hf.1.1.2).mpr ⟨n, hdom, rfl⟩
  have hpn1_rng : PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one) ∈ RELAT_1.rng f := by
    have hdom : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hn1N).mpr ⟨h1n1, hn1⟩
    exact (FUNCT_1.def3 hf.1.1.2).mpr ⟨n +ᶜ FUNCT_3.one, hdom, rfl⟩
  -- Characterize LSeg(Ins(f, n, p), k)
  have hpseq := FINSEQ_1.singletonSeq_isFinSequence p
  have hf1 := FINSEQ_1.cut_isFinSequence hf.1 hn
  have hf2 := RFINSEQ.drop_isFinSequence f n
  have hg1 := FINSEQ_1.concat_isFinSequence hf1 hpseq
  have hf1_len : FINSEQ_1.len (FINSEQ_1.cut f n) = n := FINSEQ_1.th59 hf.1 hn hn_le
  have hg1_len : FINSEQ_1.len (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p) = n +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hf1 hpseq, hf1_len, singleton_len p]
  have hf2_len : FINSEQ_1.len (RFINSEQ.drop f n) = FINSEQ_1.len f -ᶜ n := (RFINSEQ.def1_pos hf.1 hn hn_le).1
  have h1f2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len (RFINSEQ.drop f n) := by
    rw [hf2_len]
    have h := (XREAL_1.th9 hn1R hlenR hnR).mp hn1
    rwa [XCMPLX_0.add_comm (realC hnR) (realC one_isReal),
         ← XCMPLX_1.th26 (realC one_isReal) (realC hnR)] at h
  have hf1_last : PARTFUN1.apply_at (FINSEQ_1.cut f n) n = PARTFUN1.apply_at f n := by
    have hdom : n ∈ RELAT_1.dom (FINSEQ_1.cut f n) := by
      rw [← FINSEQ_1.def3 hf1, hf1_len]; exact (FINSEQ_1.th1 hn).mpr ⟨h1n, XXREAL_0.le_refl (realE hnR)⟩
    exact FUNCT_1.th47 hf.1.1.2 hdom
  have hf2_first : PARTFUN1.apply_at (RFINSEQ.drop f n) FUNCT_3.one = PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one) := by
    have hdom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (RFINSEQ.drop f n) := by
      rw [← FINSEQ_1.def3 hf2]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1f2⟩
    change FUNCT_1.apply (RFINSEQ.drop f n) FUNCT_3.one = FUNCT_1.apply f (n +ᶜ FUNCT_3.one)
    rw [(RFINSEQ.def1_pos hf.1 hn hn_le).2 FUNCT_3.one hdom, XCMPLX_0.add_comm (realC one_isReal) (realC hnR)]
  have hg1_ne : FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have h0len : FINSEQ_1.len (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p) = (∅ : TarskiSet.{u}) := by
      rw [h0]; exact FINSEQ_1.len_empty
    rw [hg1_len] at h0len
    exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 (h0len ▸ h1n1))
  have hf2_ne : RFINSEQ.drop f n ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have h0len : FINSEQ_1.len (RFINSEQ.drop f n) = (∅ : TarskiSet.{u}) := by rw [h0]; exact FINSEQ_1.len_empty
    exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 (h0len ▸ h1f2))
  have hf1_ne : FINSEQ_1.cut f n ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have h0len : FINSEQ_1.len (FINSEQ_1.cut f n) = (∅ : TarskiSet.{u}) := by rw [h0]; exact FINSEQ_1.len_empty
    rw [hf1_len] at h0len
    exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 (h0len ▸ h1n))
  have hseg_lt : ∀ k, ORDINAL1.isNatural k → k +ᶜ FUNCT_3.one ≤ᵉ n →
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_5.Ins f n p) k =
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k := by
    intro k hk hk1
    unfold FINSEQ_5.Ins
    have hk1_g1 : k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p) := by
      rw [hg1_len]
      exact XXREAL_0.th2 (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal)) (realE hnR) (realE hn1R) hk1 (le_succ_nat hn)
    rw [th6 hg1 hf2 hk hk1_g1, th6 hf1 hpseq hk (by rw [hf1_len]; exact hk1),
        th3 hf.1 hk hn (by rw [hf1_len]; exact hk1)]
  have hseg_n : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_5.Ins f n p) n =
      TOPREAL1.LSeg2 (PARTFUN1.apply_at f n) p := by
    unfold FINSEQ_5.Ins
    rw [th6 hg1 hf2 hn (by rw [hg1_len]; exact XXREAL_0.le_refl (realE hn1R))]
    have h := th8 hf1 hpseq hf1_ne (FINSEQ_1.singletonSeq_nonempty p)
    rw [hf1_len, hf1_last, singleton_apply_one p] at h
    exact h
  have hseg_n1 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_5.Ins f n p) (n +ᶜ FUNCT_3.one) =
      TOPREAL1.LSeg2 p (PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one)) := by
    unfold FINSEQ_5.Ins
    have h := th8 hg1 hf2 hg1_ne hf2_ne
    have hg1_last : PARTFUN1.apply_at (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p) (n +ᶜ FUNCT_3.one) = p := by
      change FUNCT_1.apply (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p) (n +ᶜ FUNCT_3.one) = p
      have heq : FINSEQ_1.len (FINSEQ_1.cut f n) +ᶜ FUNCT_3.one = n +ᶜ FUNCT_3.one := by rw [hf1_len]
      rw [← heq]
      exact (FINSEQ_1.th65 hf1 hpseq one_isNat (XXREAL_0.le_refl (realE one_isReal))
        (by rw [singleton_len p]; exact XXREAL_0.le_refl (realE one_isReal))).trans (singleton_apply_one p)
    rw [hg1_len, hg1_last, hf2_first] at h
    exact h
  have hseg_gt : ∀ k, ORDINAL1.isNatural k → n +ᶜ CARD_1.num2 ≤ᵉ k →
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_5.Ins f n p) k =
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (k -ᶜ FUNCT_3.one) := by
    intro k hk hk2
    unfold FINSEQ_5.Ins
    have hkR := nat_isReal hk
    have hn1_le_k : n +ᶜ FUNCT_3.one ≤ᵉ k :=
      XXREAL_0.th2 (realE hn1R) (realE (XREAL_0.add_isReal hnR two_isReal)) (realE hkR)
        (by rw [add_two_eq_add_one_add_one hnR]; exact le_succ_nat hn1N) hk2
    have hmN : ORDINAL1.isNatural (k -ᶜ (n +ᶜ FUNCT_3.one)) := NAT_1.th21 hn1N hk hn1_le_k
    have hmR := nat_isReal hmN
    have h1m : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k -ᶜ (n +ᶜ FUNCT_3.one) := by
      have h := (XREAL_1.th9 (XREAL_0.add_isReal hnR two_isReal) hkR hn1R).mp hk2
      have hsub : (n +ᶜ CARD_1.num2) -ᶜ (n +ᶜ FUNCT_3.one) = FUNCT_3.one := by
        rw [add_two_eq_add_one_add_one hnR, XCMPLX_0.add_comm (realC hn1R) (realC one_isReal),
            ← XCMPLX_1.th26 (realC one_isReal) (realC hn1R)]
      rw [hsub] at h; exact h
    have hm_add : FINSEQ_1.len (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p) +ᶜ (k -ᶜ (n +ᶜ FUNCT_3.one)) = k := by
      rw [hg1_len, XCMPLX_0.add_comm (realC hn1R) (realC hmR), ← XCMPLX_1.th27 (realC hkR) (realC hn1R)]
    have h1 := (congrArg (TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p ^ᶠ RFINSEQ.drop f n)) hm_add.symm).trans
      (th7 hg1 hf2 hmN h1m)
    rw [h1, th4 hf.1 hmN hn hn_le h1m]
    congr 1
    -- n + (k - (n + 1)) = k - 1
    have hsum : (n +ᶜ (k -ᶜ (n +ᶜ FUNCT_3.one))) +ᶜ FUNCT_3.one = (k -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
      rw [← XCMPLX_1.th1 (realC hnR) (realC hmR) (realC one_isReal),
          XCMPLX_0.add_comm (realC hmR) (realC one_isReal),
          XCMPLX_1.th1 (realC hnR) (realC one_isReal) (realC hmR),
          XCMPLX_0.add_comm (realC hn1R) (realC hmR),
          ← XCMPLX_1.th27 (realC hkR) (realC hn1R),
          ← XCMPLX_1.th27 (realC hkR) (realC one_isReal)]
    exact XCMPLX_1.th2 (realC (XREAL_0.add_isReal hnR hmR)) (realC (XREAL_0.sub_isReal hkR one_isReal)) (realC one_isReal) hsum
  have hsub_n : TOPREAL1.LSeg2 (PARTFUN1.apply_at f n) p ⊆
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f n := by
    rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1n hn1, hsplit]
    exact fun x hx => (XBOOLE_0.def3 _ _ _).mpr (Or.inl hx)
  have hsub_n1 : TOPREAL1.LSeg2 p (PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one)) ⊆
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f n := by
    rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1n hn1, hsplit]
    exact fun x hx => (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx)
  have hquad : ∀ k, ORDINAL1.isNatural k →
      k +ᶜ FUNCT_3.one ≤ᵉ n ∨ k = n ∨ k = n +ᶜ FUNCT_3.one ∨ n +ᶜ CARD_1.num2 ≤ᵉ k := by
    intro k hk
    by_cases h1 : k +ᶜ FUNCT_3.one ≤ᵉ n
    · exact Or.inl h1
    · by_cases h2 : k = n
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : k = n +ᶜ FUNCT_3.one
        · exact Or.inr (Or.inr (Or.inl h3))
        · right; right; right
          have hn_le_k : n ≤ᵉ k := by
            rcases XXREAL_0.le_connected (realE (nat_isReal hk)) (realE hnR) with hle | hge
            · exact (h1 (nat_succ_le_of_lt hk hn ⟨hle, h2⟩)).elim
            · exact hge
          have hn1_le_k : n +ᶜ FUNCT_3.one ≤ᵉ k := nat_succ_le_of_lt hn hk ⟨hn_le_k, Ne.symm h2⟩
          rw [add_two_eq_add_one_add_one hnR]
          exact nat_succ_le_of_lt hn1N hk ⟨hn1_le_k, Ne.symm h3⟩
  -- Helper: if n + 2 ≤ k, then k - 1 is Nat and n + 1 ≤ k - 1
  have hsub1 : ∀ k, ORDINAL1.isNatural k → n +ᶜ CARD_1.num2 ≤ᵉ k →
      ORDINAL1.isNatural (k -ᶜ FUNCT_3.one) ∧ n +ᶜ FUNCT_3.one ≤ᵉ k -ᶜ FUNCT_3.one := by
    intro k hk hk2
    have hkR := nat_isReal hk
    have h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k :=
      XXREAL_0.th2 (realE one_isReal) (realE hn1R) (realE hkR) h1n1
        (XXREAL_0.th2 (realE hn1R) (realE (XREAL_0.add_isReal hnR two_isReal)) (realE hkR)
          (by rw [add_two_eq_add_one_add_one hnR]; exact le_succ_nat hn1N) hk2)
    refine ⟨NAT_1.th21 one_isNat hk h1k, ?_⟩
    have h := (XREAL_1.th9 (XREAL_0.add_isReal hnR two_isReal) hkR one_isReal).mp hk2
    have h2m1 : (n +ᶜ CARD_1.num2) -ᶜ FUNCT_3.one = n +ᶜ FUNCT_3.one := by
      rw [add_two_eq_add_one_add_one hnR, ← XCMPLX_1.th26 (realC hn1R) (realC one_isReal)]
    rwa [h2m1] at h
  intro i j hi hj hij
  have hiR := nat_isReal hi
  have hjR := nat_isReal hj
  by_cases hbi : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_5.Ins f n p)
  · by_cases hbj : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j ∧ j +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_5.Ins f n p)
    · have hlen_ins : FINSEQ_1.len (FINSEQ_5.Ins f n p) = FINSEQ_1.len f +ᶜ FUNCT_3.one := by
        unfold FINSEQ_5.Ins
        rw [FINSEQ_1.th22 hg1 hf2, hg1_len, hf2_len,
            ← XCMPLX_1.th1 (realC hnR) (realC one_isReal) (realC (XREAL_0.sub_isReal hlenR hnR)),
            XCMPLX_0.add_comm (realC one_isReal) (realC (XREAL_0.sub_isReal hlenR hnR)),
            XCMPLX_1.th1 (realC hnR) (realC (XREAL_0.sub_isReal hlenR hnR)) (realC one_isReal),
            XCMPLX_0.add_comm (realC hnR) (realC (XREAL_0.sub_isReal hlenR hnR)),
            ← XCMPLX_1.th27 (realC hlenR) (realC hnR)]
      rcases hquad i hi with hi_lt | hi_n | hi_n1 | hi_gt
      · rw [hseg_lt i hi hi_lt]
        rcases hquad j hj with hj_lt | hj_n | hj_n1 | hj_gt
        · rw [hseg_lt j hj hj_lt]; exact hsnc i j hi hj hij
        · rw [hj_n] at hij ⊢; rw [hseg_n]; exact misses_mono (fun _ h => h) hsub_n (hsnc i n hi hn hij)
        · rw [hj_n1]; rw [hseg_n1]
          by_cases hi1_eq : i +ᶜ FUNCT_3.one = n
          · have hi2_f : i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f := by
              rw [add_two_eq_add_one_add_one hiR, hi1_eq]; exact hn1
            have hunf_i := hunf i hi hbi.1 hi2_f
            rw [hi1_eq] at hunf_i
            rw [XBOOLE_0.def7]
            refine XBOOLE_0.def10.mpr ⟨fun x hx => ?_, fun x hx => absurd hx (not_mem_empty x)⟩
            obtain ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
            have hxeq : x = PARTFUN1.apply_at f n := by
              have hmem : x ∈ TARSKI.singleton (PARTFUN1.apply_at f n) := by
                rw [← hunf_i]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hx1, hsub_n1 x hx2⟩
              exact (TARSKI.def1 _ _).mp hmem
            subst hxeq
            have hmem_cap : PARTFUN1.apply_at f n ∈ TARSKI.singleton p := by
              rw [← hcap]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨LSeg2_left hpn hp_car, hx2⟩
            exact absurd (((TARSKI.def1 _ _).mp hmem_cap) ▸ hpn_rng) hp_not_rng
          · exact misses_mono (fun _ h => h) hsub_n1 (hsnc i n hi hn ⟨hi_lt, hi1_eq⟩)
        · obtain ⟨hj'N, hn1_j'⟩ := hsub1 j hj hj_gt
          rw [hseg_gt j hj hj_gt]
          have hlt' : i +ᶜ FUNCT_3.one <ᵉ j -ᶜ FUNCT_3.one := by
            have hle' := XXREAL_0.th2 (realE (XREAL_0.add_isReal hiR one_isReal)) (realE hnR)
              (realE (nat_isReal hj'N)) hi_lt
              (XXREAL_0.th2 (realE hnR) (realE hn1R) (realE (nat_isReal hj'N)) (le_succ_nat hn) hn1_j')
            refine ⟨hle', fun heq => ?_⟩
            have hn1_le_n : n +ᶜ FUNCT_3.one ≤ᵉ n :=
              XXREAL_0.th2 (realE hn1R) (realE (nat_isReal hj'N)) (realE hnR) hn1_j' (heq ▸ hi_lt)
            have h10 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (∅ : TarskiSet.{u}) := by
              have h := (XREAL_1.th9 hn1R hnR hnR).mp hn1_le_n
              rwa [XCMPLX_0.add_comm (realC hnR) (realC one_isReal),
                   ← XCMPLX_1.th26 (realC one_isReal) (realC hnR),
                   XCMPLX_1.th14 (realC hnR)] at h
            exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 h10)
          exact hsnc i (j -ᶜ FUNCT_3.one) hi hj'N hlt'
      · -- i = n, so n + 1 < j, hence n + 2 ≤ j
        rw [hi_n] at hij ⊢
        have hj_gt : n +ᶜ CARD_1.num2 ≤ᵉ j := by
          rw [add_two_eq_add_one_add_one hnR]; exact nat_succ_le_of_lt hn1N hj hij
        obtain ⟨hj'N, hn1_j'⟩ := hsub1 j hj hj_gt
        rw [hseg_n, hseg_gt j hj hj_gt]
        by_cases hj'eq : j -ᶜ FUNCT_3.one = n +ᶜ FUNCT_3.one
        · rw [hj'eq]
          have hn2_f : n +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f := by
            rw [hlen_ins] at hbj
            have hj_eq : j = n +ᶜ CARD_1.num2 := by
              have h := congrArg (fun z => z +ᶜ FUNCT_3.one) hj'eq
              rwa [← XCMPLX_1.th27 (realC hjR) (realC one_isReal), ← add_two_eq_add_one_add_one hnR] at h
            rw [hj_eq] at hbj
            have h := (XREAL_1.th9 (XREAL_0.add_isReal (XREAL_0.add_isReal hnR two_isReal) one_isReal)
              (XREAL_0.add_isReal hlenR one_isReal) one_isReal).mp hbj.2
            rwa [← XCMPLX_1.th26 (realC (XREAL_0.add_isReal hnR two_isReal)) (realC one_isReal),
                 ← XCMPLX_1.th26 (realC hlenR) (realC one_isReal)] at h
          have hunf_n := hunf n hn h1n hn2_f
          rw [XBOOLE_0.def7]
          refine XBOOLE_0.def10.mpr ⟨fun x hx => ?_, fun x hx => absurd hx (not_mem_empty x)⟩
          obtain ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
          have hxeq : x = PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one) := by
            have hmem : x ∈ TARSKI.singleton (PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one)) := by
              rw [← hunf_n]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hsub_n x hx1, hx2⟩
            exact (TARSKI.def1 _ _).mp hmem
          subst hxeq
          have hmem_cap : PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one) ∈ TARSKI.singleton p := by
            rw [← hcap]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hx1, LSeg2_right hp_car hpn1⟩
          exact absurd (((TARSKI.def1 _ _).mp hmem_cap) ▸ hpn1_rng) hp_not_rng
        · exact misses_mono hsub_n (fun _ h => h) (hsnc n (j -ᶜ FUNCT_3.one) hn hj'N ⟨hn1_j', Ne.symm hj'eq⟩)
      · -- i = n + 1, so n + 2 < j, hence n + 1 < j - 1
        rw [hi_n1] at hij ⊢
        have hj_gt : n +ᶜ CARD_1.num2 ≤ᵉ j := by
          rw [add_two_eq_add_one_add_one hnR]; exact hij.1
        obtain ⟨hj'N, hn1_j'⟩ := hsub1 j hj hj_gt
        rw [hseg_n1, hseg_gt j hj hj_gt]
        have hlt' : n +ᶜ FUNCT_3.one <ᵉ j -ᶜ FUNCT_3.one := by
          refine ⟨hn1_j', fun heq => hij.2 ?_⟩
          have h := congrArg (fun z => z +ᶜ FUNCT_3.one) heq
          rwa [← XCMPLX_1.th27 (realC hjR) (realC one_isReal)] at h
        exact misses_mono hsub_n1 (fun _ h => h) (hsnc n (j -ᶜ FUNCT_3.one) hn hj'N hlt')
      · -- i ≥ n + 2, so j > i + 1 ≥ n + 3 > n + 2
        have hj_gt : n +ᶜ CARD_1.num2 ≤ᵉ j :=
          XXREAL_0.th2 (realE (XREAL_0.add_isReal hnR two_isReal)) (realE hiR) (realE hjR) hi_gt
            (XXREAL_0.th2 (realE hiR) (realE (XREAL_0.add_isReal hiR one_isReal)) (realE hjR) (le_succ_nat hi) hij.1)
        obtain ⟨hi'N, _⟩ := hsub1 i hi hi_gt
        obtain ⟨hj'N, _⟩ := hsub1 j hj hj_gt
        rw [hseg_gt i hi hi_gt, hseg_gt j hj hj_gt]
        have hlt' : (i -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one <ᵉ j -ᶜ FUNCT_3.one := by
          rw [← XCMPLX_1.th27 (realC hiR) (realC one_isReal)]
          have h := (XREAL_1.th9 (XREAL_0.add_isReal hiR one_isReal) hjR one_isReal).mp hij.1
          rw [← XCMPLX_1.th26 (realC hiR) (realC one_isReal)] at h
          refine ⟨h, fun heq => hij.2 ?_⟩
          have h2 := congrArg (fun z => z +ᶜ FUNCT_3.one) heq
          rwa [← XCMPLX_1.th27 (realC hjR) (realC one_isReal)] at h2
        exact hsnc (i -ᶜ FUNCT_3.one) (j -ᶜ FUNCT_3.one) hi'N hj'N hlt'
    · rw [LSegSeq_empty_or_bounds hbj]; exact misses_empty_right _
  · rw [LSegSeq_empty_or_bounds hbi]; exact misses_empty_left _


/-! ## Section 4: `special` and `being_S-Seq` Preservation (`Th38`–`Th49`, `Lm10`–`Lm15`) -/

/-- `SPPOL_2` cluster registration: `<*>(the carrier of TOP-REAL 2)` is special. -/
theorem empty_isSpecial :
    TOPREAL1.isSpecial (FINSEQ_1.emptySeq TOPREAL1.TOP_REAL_2.{u}.carrier) := by
  intro i hi h1i hi1
  change i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (∅ : TarskiSet.{u}) at hi1
  rw [FINSEQ_1.len_empty] at hi1
  have h10 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (∅ : TarskiSet.{u}) :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE zero_isReal) h1i
      (XXREAL_0.th2 (realE (nat_isReal hi)) (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
        (realE zero_isReal) (le_succ_nat hi) hi1)
  exact (zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 h10)).elim

/-- `SPPOL_2` cluster registration: `<*p*>` is special. -/
theorem singleton_isSpecial (p : TarskiSet.{u}) :
    TOPREAL1.isSpecial (FINSEQ_1.singletonSeq p) := by
  intro i hi h1i hi1
  rw [singleton_len p] at hi1
  have h2le1 : CARD_1.num2 ≤ᵉ FUNCT_3.one := by
    rw [← one_add_one]
    exact XXREAL_0.th2 (realE (XREAL_0.add_isReal one_isReal one_isReal))
      (realE (XREAL_0.add_isReal (nat_isReal hi) one_isReal)) (realE one_isReal)
      ((XREAL_1.th6 one_isReal (nat_isReal hi) one_isReal).mp h1i) hi1
  exact (one_lt_two.2 (XXREAL_0.th1 (realE one_isReal) (realE two_isReal) one_lt_two.1 h2le1)).elim

/-- `SPPOL_2:38` (`Th38`): `p`1 = q`1 ∨ p`2 = q`2 → <*p, q*> is special`. -/
theorem th38 {p q : TarskiSet.{u}}
    (h : EUCLID.coord1 p = EUCLID.coord1 q ∨ EUCLID.coord2 p = EUCLID.coord2 q) :
    TOPREAL1.isSpecial (FINSEQ_1.pairSeq p q) := by
  intro i hi h1i hi1
  rw [pairSeq_len p q] at hi1
  have hi_eq : i = FUNCT_3.one := by
    by_cases heq : i = FUNCT_3.one
    · exact heq
    · exfalso
      have h2i : CARD_1.num2 ≤ᵉ i := by
        rw [← one_add_one]; exact nat_succ_le_of_lt one_isNat hi ⟨h1i, Ne.symm heq⟩
      have h32 : CARD_1.num2 +ᶜ FUNCT_3.one ≤ᵉ CARD_1.num2 :=
        XXREAL_0.th2 (realE (XREAL_0.add_isReal two_isReal one_isReal))
          (realE (XREAL_0.add_isReal (nat_isReal hi) one_isReal)) (realE two_isReal)
          ((XREAL_1.th6 two_isReal (nat_isReal hi) one_isReal).mp h2i) hi1
      have h10 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (∅ : TarskiSet.{u}) := by
        have h' := (XREAL_1.th9 (XREAL_0.add_isReal two_isReal one_isReal) two_isReal two_isReal).mp h32
        rwa [XCMPLX_0.add_comm (realC two_isReal) (realC one_isReal),
             ← XCMPLX_1.th26 (realC one_isReal) (realC two_isReal),
             XCMPLX_1.th14 (realC two_isReal)] at h'
      exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 h10)
  subst hi_eq
  rw [one_add_one, pairSeq_apply_one, pairSeq_apply_two]
  exact h

/-- `SPPOL_2:Lm10`: `f is special → f|n is special`. -/
theorem lm10 {f n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hn : ORDINAL1.isNatural n) (hsp : TOPREAL1.isSpecial f) :
    TOPREAL1.isSpecial (FINSEQ_1.cut f n) := by
  intro i hi h1i hi1
  have hcut := FINSEQ_1.cut_isFinSequence hf.1 hn
  have hlenN := FINSEQ_1.len_isNatural hf.1
  have hcut_len_le : FINSEQ_1.len (FINSEQ_1.cut f n) ≤ᵉ FINSEQ_1.len f := by
    by_cases hnf : n ≤ᵉ FINSEQ_1.len f
    · rw [FINSEQ_1.th59 hf.1 hn hnf]; exact hnf
    · have hfn : FINSEQ_1.len f ≤ᵉ n :=
        (XXREAL_0.le_connected (realE (nat_isReal hlenN)) (realE (nat_isReal hn))).resolve_right hnf
      rw [FINSEQ_1.th58 hf.1 hn hfn]; exact XXREAL_0.le_refl (realE (nat_isReal hlenN))
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hile : i ≤ᵉ FINSEQ_1.len (FINSEQ_1.cut f n) :=
    XXREAL_0.th2 (realE (nat_isReal hi)) (realE (nat_isReal hi1N))
      (realE (nat_isReal (FINSEQ_1.len_isNatural hcut))) (le_succ_nat hi) hi1
  have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal hi1N)) h1i (le_succ_nat hi)
  have hdom_i : i ∈ RELAT_1.dom (FINSEQ_1.cut f n) := by
    rw [← FINSEQ_1.def3 hcut]; exact (FINSEQ_1.th1 hi).mpr ⟨h1i, hile⟩
  have hdom_i1 : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.cut f n) := by
    rw [← FINSEQ_1.def3 hcut]; exact (FINSEQ_1.th1 hi1N).mpr ⟨h1i1, hi1⟩
  have ha1 : PARTFUN1.apply_at (FINSEQ_1.cut f n) i = PARTFUN1.apply_at f i :=
    FUNCT_1.th47 hf.1.1.2 hdom_i
  have ha2 : PARTFUN1.apply_at (FINSEQ_1.cut f n) (i +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) :=
    FUNCT_1.th47 hf.1.1.2 hdom_i1
  rw [ha1, ha2]
  exact hsp i hi h1i (XXREAL_0.th2 (realE (nat_isReal hi1N))
    (realE (nat_isReal (FINSEQ_1.len_isNatural hcut))) (realE (nat_isReal hlenN)) hi1 hcut_len_le)

/-- `SPPOL_2:Lm11`: `f is special → f/^n is special`. -/
theorem lm11 {f n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hn : ORDINAL1.isNatural n) (hsp : TOPREAL1.isSpecial f) :
    TOPREAL1.isSpecial (RFINSEQ.drop f n) := by
  intro i hi h1i hi1
  have hdrop := RFINSEQ.drop_isFinSequence f n
  have hlenN := FINSEQ_1.len_isNatural hf.1
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hnf : n ≤ᵉ FINSEQ_1.len f := Classical.byContradiction fun hlt => by
    have hfn : FINSEQ_1.len f <ᵉ n :=
      ⟨(XXREAL_0.le_connected (realE (nat_isReal hlenN)) (realE (nat_isReal hn))).resolve_right hlt,
       fun h => hlt (h.symm ▸ XXREAL_0.le_refl (realE (nat_isReal hn)))⟩
    have h0 : FINSEQ_1.len (RFINSEQ.drop f n) = (∅ : TarskiSet.{u}) := by
      rw [RFINSEQ.drop_eq_empty_of_lt hf.1 hn hfn]; exact FINSEQ_1.len_empty
    rw [h0] at hi1
    have h10 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (∅ : TarskiSet.{u}) :=
      XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE zero_isReal) h1i
        (XXREAL_0.th2 (realE (nat_isReal hi)) (realE (nat_isReal hi1N)) (realE zero_isReal) (le_succ_nat hi) hi1)
    exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 h10)
  have hdrop_len : FINSEQ_1.len (RFINSEQ.drop f n) = FINSEQ_1.len f -ᶜ n := (RFINSEQ.def1_pos hf.1 hn hnf).1
  have hile : i ≤ᵉ FINSEQ_1.len (RFINSEQ.drop f n) :=
    XXREAL_0.th2 (realE (nat_isReal hi)) (realE (nat_isReal hi1N))
      (realE (nat_isReal (FINSEQ_1.len_isNatural hdrop))) (le_succ_nat hi) hi1
  have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE (nat_isReal hi1N)) h1i (le_succ_nat hi)
  have hdom_i : i ∈ RELAT_1.dom (RFINSEQ.drop f n) := by
    rw [← FINSEQ_1.def3 hdrop]; exact (FINSEQ_1.th1 hi).mpr ⟨h1i, hile⟩
  have hdom_i1 : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom (RFINSEQ.drop f n) := by
    rw [← FINSEQ_1.def3 hdrop]; exact (FINSEQ_1.th1 hi1N).mpr ⟨h1i1, hi1⟩
  have ha1 : PARTFUN1.apply_at (RFINSEQ.drop f n) i = PARTFUN1.apply_at f (n +ᶜ i) := by
    change FUNCT_1.apply (RFINSEQ.drop f n) i = FUNCT_1.apply f (n +ᶜ i)
    rw [(RFINSEQ.def1_pos hf.1 hn hnf).2 i hdom_i, XCMPLX_0.add_comm (realC (nat_isReal hi)) (realC (nat_isReal hn))]
  have ha2 : PARTFUN1.apply_at (RFINSEQ.drop f n) (i +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f ((n +ᶜ i) +ᶜ FUNCT_3.one) := by
    change FUNCT_1.apply (RFINSEQ.drop f n) (i +ᶜ FUNCT_3.one) = FUNCT_1.apply f ((n +ᶜ i) +ᶜ FUNCT_3.one)
    rw [(RFINSEQ.def1_pos hf.1 hn hnf).2 (i +ᶜ FUNCT_3.one) hdom_i1,
        XCMPLX_0.add_comm (realC (nat_isReal hi1N)) (realC (nat_isReal hn)),
        XCMPLX_1.th1 (realC (nat_isReal hn)) (realC (nat_isReal hi)) (realC one_isReal)]
  rw [ha1, ha2]
  have h1ni : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n +ᶜ i := by
    have h := (XREAL_1.th6 zero_isReal (nat_isReal hn) (nat_isReal hi)).mp (nat_zero_le hn)
    rw [zero_add_c (nat_isReal hi)] at h
    exact XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi))
      (realE (XREAL_0.add_isReal (nat_isReal hn) (nat_isReal hi))) h1i h
  have hni1 : (n +ᶜ i) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := by
    rw [hdrop_len] at hi1
    have h := (XREAL_1.th6 (nat_isReal hi1N) (XREAL_0.sub_isReal (nat_isReal hlenN) (nat_isReal hn)) (nat_isReal hn)).mp hi1
    rw [← XCMPLX_1.th27 (realC (nat_isReal hlenN)) (realC (nat_isReal hn)),
        XCMPLX_0.add_comm (realC (nat_isReal hi1N)) (realC (nat_isReal hn)),
        XCMPLX_1.th1 (realC (nat_isReal hn)) (realC (nat_isReal hi)) (realC one_isReal)] at h
    exact h
  exact hsp (n +ᶜ i) (NAT_1.add_isNatural hn hi) h1ni hni1

/-- `SPPOL_2` cluster registration: `f|n` is special when `f` is special. -/
theorem cut_isSpecial {f n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hn : ORDINAL1.isNatural n) (hsp : TOPREAL1.isSpecial f) :
    TOPREAL1.isSpecial (FINSEQ_1.cut f n) := lm10 hf hn hsp

/-- `SPPOL_2` cluster registration: `f/^n` is special when `f` is special. -/
theorem drop_isSpecial {f n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hn : ORDINAL1.isNatural n) (hsp : TOPREAL1.isSpecial f) :
    TOPREAL1.isSpecial (RFINSEQ.drop f n) := lm11 hf hn hsp

/-- `SPPOL_2:39` (`Th39`): `p ∈ rng f ∧ f is special → f:-p is special`. -/
theorem th39 {f p : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hp : p ∈ RELAT_1.rng f) (hsp : TOPREAL1.isSpecial f) :
    TOPREAL1.isSpecial (FINSEQ_5.cutAfter f p) := by
  obtain ⟨i, hi, _, heq⟩ := FINSEQ_5.th49 hf.1 hp
  rw [heq]
  exact lm11 hf ((ORDINAL1.def12 i).mp hi) hsp

/-- `SPPOL_2:Lm12`: `f is special → f-:p is special`. -/
theorem lm12 {f p : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hsp : TOPREAL1.isSpecial f) :
    TOPREAL1.isSpecial (FINSEQ_5.cutBefore f p) := by
  unfold FINSEQ_5.cutBefore
  exact lm10 hf (FINSEQ_4.def4_isNatural hf.1) hsp

/-- `SPPOL_2` cluster registration: `f-:p` is special when `f` is special. -/
theorem cutBefore_isSpecial {f p : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hsp : TOPREAL1.isSpecial f) :
    TOPREAL1.isSpecial (FINSEQ_5.cutBefore f p) := lm12 hf hsp

/-- `SPPOL_2:40` (`Th40`): `f is special → Rev f is special`. -/
theorem th40 {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hsp : TOPREAL1.isSpecial f) :
    TOPREAL1.isSpecial (FINSEQ_5.Rev f) := by
  intro i hi h1i hi1
  have hlenN := FINSEQ_1.len_isNatural hf.1
  have hlenR := nat_isReal hlenN
  have hlenRev : FINSEQ_1.len (FINSEQ_5.Rev f) = FINSEQ_1.len f := (FINSEQ_5.def3 hf.1).2.1
  rw [hlenRev] at hi1
  have hiR := nat_isReal hi
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hi1R := nat_isReal hi1N
  have hile : i ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE hiR) (realE hi1R) (realE hlenR) (le_succ_nat hi) hi1
  have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE hiR) (realE hi1R) h1i (le_succ_nat hi)
  have hdom_i : i ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hi).mpr ⟨h1i, hile⟩
  have hdom_i1 : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hi1N).mpr ⟨h1i1, hi1⟩
  have ha1 : PARTFUN1.apply_at (FINSEQ_5.Rev f) i = PARTFUN1.apply_at f ((FINSEQ_1.len f -ᶜ i) +ᶜ FUNCT_3.one) :=
    FINSEQ_5.th58 hf.1 hdom_i
  have ha2 : PARTFUN1.apply_at (FINSEQ_5.Rev f) (i +ᶜ FUNCT_3.one) =
      PARTFUN1.apply_at f ((FINSEQ_1.len f -ᶜ (i +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one) :=
    FINSEQ_5.th58 hf.1 hdom_i1
  have hjN : ORDINAL1.isNatural ((FINSEQ_1.len f -ᶜ (i +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one) :=
    NAT_1.add_isNatural (NAT_1.th21 hi1N hlenN hi1) one_isNat
  have hjR := nat_isReal hjN
  have h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (FINSEQ_1.len f -ᶜ (i +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one := by
    have h := (XREAL_1.th6 zero_isReal (nat_isReal (NAT_1.th21 hi1N hlenN hi1)) one_isReal).mp
      (nat_zero_le (NAT_1.th21 hi1N hlenN hi1))
    rwa [zero_add_c one_isReal] at h
  have hj1_eq : ((FINSEQ_1.len f -ᶜ (i +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one =
      (FINSEQ_1.len f -ᶜ i) +ᶜ FUNCT_3.one := by
    congr 1
    have hsubN := NAT_1.th21 hi1N hlenN hi1
    have h1 : ((FINSEQ_1.len f -ᶜ (i +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one) +ᶜ i = (FINSEQ_1.len f -ᶜ i) +ᶜ i := by
      rw [← XCMPLX_1.th1 (realC (nat_isReal hsubN)) (realC one_isReal) (realC hiR),
          XCMPLX_0.add_comm (realC one_isReal) (realC hiR),
          ← XCMPLX_1.th27 (realC hlenR) (realC hi1R),
          ← XCMPLX_1.th27 (realC hlenR) (realC hiR)]
    exact XCMPLX_1.th2 (realC hjR) (realC (XREAL_0.sub_isReal hlenR hiR)) (realC hiR) h1
  have hj1_le : ((FINSEQ_1.len f -ᶜ (i +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := by
    rw [hj1_eq]
    have h := (XREAL_1.th6 one_isReal hiR (XREAL_0.sub_isReal hlenR hiR)).mp h1i
    rwa [XCMPLX_0.add_comm (realC one_isReal) (realC (XREAL_0.sub_isReal hlenR hiR)),
         XCMPLX_0.add_comm (realC hiR) (realC (XREAL_0.sub_isReal hlenR hiR)),
         ← XCMPLX_1.th27 (realC hlenR) (realC hiR)] at h
  rw [ha1, ha2, ← hj1_eq]
  rcases hsp _ hjN h1j hj1_le with h1 | h2
  · exact Or.inl h1.symm
  · exact Or.inr h2.symm

/-- `SPPOL_2:Lm13`: concatenation of two special sequences with axis-aligned join is special. -/
theorem lm13 {f g : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hg : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g)
    (hsp_f : TOPREAL1.isSpecial f) (hsp_g : TOPREAL1.isSpecial g)
    (hjoin : EUCLID.coord1 (PARTFUN1.apply_at f (FINSEQ_1.len f)) = EUCLID.coord1 (PARTFUN1.apply_at g FUNCT_3.one) ∨
      EUCLID.coord2 (PARTFUN1.apply_at f (FINSEQ_1.len f)) = EUCLID.coord2 (PARTFUN1.apply_at g FUNCT_3.one)) :
    TOPREAL1.isSpecial (f ^ᶠ g) := by
  intro i hi h1i hi1
  rw [FINSEQ_1.th22 hf.1 hg.1] at hi1
  have hlenfN := FINSEQ_1.len_isNatural hf.1
  have hlenfR := nat_isReal hlenfN
  have hlengN := FINSEQ_1.len_isNatural hg.1
  have hlengR := nat_isReal hlengN
  have hiR := nat_isReal hi
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hi1R := nat_isReal hi1N
  by_cases hc1 : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f
  · have hile : i ≤ᵉ FINSEQ_1.len f :=
      XXREAL_0.th2 (realE hiR) (realE hi1R) (realE hlenfR) (le_succ_nat hi) hc1
    have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
      XXREAL_0.th2 (realE one_isReal) (realE hiR) (realE hi1R) h1i (le_succ_nat hi)
    have ha1 : PARTFUN1.apply_at (f ^ᶠ g) i = PARTFUN1.apply_at f i := FINSEQ_1.th64 hf.1 hg.1 hi h1i hile
    have ha2 : PARTFUN1.apply_at (f ^ᶠ g) (i +ᶜ FUNCT_3.one) = PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) :=
      FINSEQ_1.th64 hf.1 hg.1 hi1N h1i1 hc1
    rw [ha1, ha2]; exact hsp_f i hi h1i hc1
  · by_cases hc2 : i = FINSEQ_1.len f
    · subst hc2
      have h1g : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g := by
        have h := (XREAL_1.th9 (XREAL_0.add_isReal hlenfR one_isReal) (XREAL_0.add_isReal hlenfR hlengR) hlenfR).mp hi1
        rwa [XCMPLX_0.add_comm (realC hlenfR) (realC one_isReal),
             XCMPLX_0.add_comm (realC hlenfR) (realC hlengR),
             ← XCMPLX_1.th26 (realC one_isReal) (realC hlenfR),
             ← XCMPLX_1.th26 (realC hlengR) (realC hlenfR)] at h
      have ha1 : PARTFUN1.apply_at (f ^ᶠ g) (FINSEQ_1.len f) = PARTFUN1.apply_at f (FINSEQ_1.len f) :=
        FINSEQ_1.th64 hf.1 hg.1 hlenfN h1i (XXREAL_0.le_refl (realE hlenfR))
      have ha2 : PARTFUN1.apply_at (f ^ᶠ g) (FINSEQ_1.len f +ᶜ FUNCT_3.one) = PARTFUN1.apply_at g FUNCT_3.one :=
        FINSEQ_1.th65 hf.1 hg.1 one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1g
      rw [ha1, ha2]; exact hjoin
    · have hlen_le_i : FINSEQ_1.len f ≤ᵉ i := by
        rcases XXREAL_0.le_connected (realE hiR) (realE hlenfR) with hle | hge
        · exact (hc1 (nat_succ_le_of_lt hi hlenfN ⟨hle, hc2⟩)).elim
        · exact hge
      have hjN : ORDINAL1.isNatural (i -ᶜ FINSEQ_1.len f) := NAT_1.th21 hlenfN hi hlen_le_i
      have hjR := nat_isReal hjN
      have h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i -ᶜ FINSEQ_1.len f := by
        have hlt := nat_succ_le_of_lt hlenfN hi ⟨hlen_le_i, Ne.symm hc2⟩
        have h := (XREAL_1.th9 (XREAL_0.add_isReal hlenfR one_isReal) hiR hlenfR).mp hlt
        rwa [XCMPLX_0.add_comm (realC hlenfR) (realC one_isReal),
             ← XCMPLX_1.th26 (realC one_isReal) (realC hlenfR)] at h
      have hj_add : FINSEQ_1.len f +ᶜ (i -ᶜ FINSEQ_1.len f) = i := by
        rw [XCMPLX_0.add_comm (realC hlenfR) (realC hjR), ← XCMPLX_1.th27 (realC hiR) (realC hlenfR)]
      have hj1N := NAT_1.add_isNatural hjN one_isNat
      have hj1R := nat_isReal hj1N
      have hj1_g : (i -ᶜ FINSEQ_1.len f) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len g := by
        have h := (XREAL_1.th9 hi1R (XREAL_0.add_isReal hlenfR hlengR) hlenfR).mp hi1
        have hsub : (i +ᶜ FUNCT_3.one) -ᶜ FINSEQ_1.len f = (i -ᶜ FINSEQ_1.len f) +ᶜ FUNCT_3.one := by
          have h1 : i +ᶜ FUNCT_3.one = ((i -ᶜ FINSEQ_1.len f) +ᶜ FUNCT_3.one) +ᶜ FINSEQ_1.len f := by
            rw [XCMPLX_0.add_comm (realC hj1R) (realC hlenfR),
                XCMPLX_1.th1 (realC hlenfR) (realC hjR) (realC one_isReal), hj_add]
          rw [h1, ← XCMPLX_1.th26 (realC hj1R) (realC hlenfR)]
        rwa [hsub, XCMPLX_0.add_comm (realC hlenfR) (realC hlengR),
             ← XCMPLX_1.th26 (realC hlengR) (realC hlenfR)] at h
      have hj_g : i -ᶜ FINSEQ_1.len f ≤ᵉ FINSEQ_1.len g :=
        XXREAL_0.th2 (realE hjR) (realE hj1R) (realE hlengR) (le_succ_nat hjN) hj1_g
      have h1j1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (i -ᶜ FINSEQ_1.len f) +ᶜ FUNCT_3.one :=
        XXREAL_0.th2 (realE one_isReal) (realE hjR) (realE hj1R) h1j (le_succ_nat hjN)
      have ha1 : PARTFUN1.apply_at (f ^ᶠ g) i = PARTFUN1.apply_at g (i -ᶜ FINSEQ_1.len f) :=
        (congrArg (FUNCT_1.apply (f ^ᶠ g)) hj_add.symm).trans (FINSEQ_1.th65 hf.1 hg.1 hjN h1j hj_g)
      have ha2 : PARTFUN1.apply_at (f ^ᶠ g) (i +ᶜ FUNCT_3.one) =
          PARTFUN1.apply_at g ((i -ᶜ FINSEQ_1.len f) +ᶜ FUNCT_3.one) := by
        have heq : FINSEQ_1.len f +ᶜ ((i -ᶜ FINSEQ_1.len f) +ᶜ FUNCT_3.one) = i +ᶜ FUNCT_3.one := by
          rw [XCMPLX_1.th1 (realC hlenfR) (realC hjR) (realC one_isReal), hj_add]
        exact (congrArg (FUNCT_1.apply (f ^ᶠ g)) heq.symm).trans (FINSEQ_1.th65 hf.1 hg.1 hj1N h1j1 hj1_g)
      rw [ha1, ha2]; exact hsp_g (i -ᶜ FINSEQ_1.len f) hjN h1j hj1_g

/-- `SPPOL_2:41` (`Th41`): `f is special ∧ p ∈ LSeg(f, n) → Ins(f, n, p) is special`. -/
theorem th41 {f n p : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hn : ORDINAL1.isNatural n) (hsp : TOPREAL1.isSpecial f)
    (hp : p ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f n) :
    TOPREAL1.isSpecial (FINSEQ_5.Ins f n p) := by
  have hb : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n ∧ n +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f :=
    Classical.byContradiction fun hnb => by
      rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural hnb] at hp
      exact not_mem_empty p hp
  obtain ⟨h1n, hn1⟩ := hb
  have hlenN := FINSEQ_1.len_isNatural hf.1
  have hnR := nat_isReal hn
  have hn1N := NAT_1.add_isNatural hn one_isNat
  have hn_le : n ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE hnR) (realE (nat_isReal hn1N)) (realE (nat_isReal hlenN)) (le_succ_nat hn) hn1
  have h1n1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE hnR) (realE (nat_isReal hn1N)) h1n (le_succ_nat hn)
  have hp_seg : p ∈ TOPREAL1.LSeg2 (PARTFUN1.apply_at f n) (PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one)) := by
    rwa [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1n hn1] at hp
  have hpn := apply_at_mem_tr2 hf hn h1n hn_le
  have hpn1 := apply_at_mem_tr2 hf hn1N h1n1 hn1
  have hp_car : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := RLTOPSP1.LSeg_sub _ _ _ p hp_seg
  obtain ⟨x1, y1, hx1, hy1, heq1⟩ := EUCLID.th51 hpn
  obtain ⟨x2, y2, hx2, hy2, heq2⟩ := EUCLID.th51 hpn1
  have hjoin1 : EUCLID.coord1 (PARTFUN1.apply_at f n) = EUCLID.coord1 p ∨
      EUCLID.coord2 (PARTFUN1.apply_at f n) = EUCLID.coord2 p := by
    rcases hsp n hn h1n hn1 with hc1 | hc2
    · left
      rw [heq1, heq2, (EUCLID.th52 x1 y1).1, (EUCLID.th52 x2 y2).1] at hc1
      subst hc1
      rw [heq1, heq2] at hp_seg
      rw [heq1, (EUCLID.th52 x1 y1).1, TOPREAL3.th11 hx1 hy1 hy2 hp_seg]
    · right
      rw [heq1, heq2, (EUCLID.th52 x1 y1).2, (EUCLID.th52 x2 y2).2] at hc2
      subst hc2
      rw [heq1, heq2] at hp_seg
      rw [heq1, (EUCLID.th52 x1 y1).2, TOPREAL3.th12 hy1 hx1 hx2 hp_seg]
  have hjoin2 : EUCLID.coord1 p = EUCLID.coord1 (PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one)) ∨
      EUCLID.coord2 p = EUCLID.coord2 (PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one)) := by
    rcases hsp n hn h1n hn1 with hc1 | hc2
    · left
      rw [heq1, heq2, (EUCLID.th52 x1 y1).1, (EUCLID.th52 x2 y2).1] at hc1
      subst hc1
      rw [heq1, heq2] at hp_seg
      rw [heq2, (EUCLID.th52 x1 y2).1, TOPREAL3.th11 hx1 hy1 hy2 hp_seg]
    · right
      rw [heq1, heq2, (EUCLID.th52 x1 y1).2, (EUCLID.th52 x2 y2).2] at hc2
      subst hc2
      rw [heq1, heq2] at hp_seg
      rw [heq2, (EUCLID.th52 x2 y1).2, TOPREAL3.th12 hy1 hx1 hx2 hp_seg]
  have hf1_of := FINSEQ_1.cut_isFinSequenceOf hf hn
  have hf2_of := RFINSEQ.drop_isFinSequenceOf hf hn
  have hp_of := singleton_isFinSequenceOf hp_car
  have hf1_len : FINSEQ_1.len (FINSEQ_1.cut f n) = n := FINSEQ_1.th59 hf.1 hn hn_le
  have hf1_last : PARTFUN1.apply_at (FINSEQ_1.cut f n) (FINSEQ_1.len (FINSEQ_1.cut f n)) = PARTFUN1.apply_at f n := by
    rw [hf1_len]
    have hdom : n ∈ RELAT_1.dom (FINSEQ_1.cut f n) := by
      rw [← FINSEQ_1.def3 hf1_of.1, hf1_len]; exact (FINSEQ_1.th1 hn).mpr ⟨h1n, XXREAL_0.le_refl (realE hnR)⟩
    exact FUNCT_1.th47 hf.1.1.2 hdom
  have hg1_sp : TOPREAL1.isSpecial (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p) := by
    refine lm13 hf1_of hp_of (lm10 hf hn hsp) (singleton_isSpecial p) ?_
    rw [hf1_last, singleton_apply_one p]; exact hjoin1
  have hg1_last : PARTFUN1.apply_at (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p)
      (FINSEQ_1.len (FINSEQ_1.cut f n ^ᶠ FINSEQ_1.singletonSeq p)) = p := by
    change FUNCT_1.apply _ _ = p
    rw [FINSEQ_1.th22 hf1_of.1 hp_of.1, singleton_len p]
    exact (FINSEQ_1.th65 hf1_of.1 hp_of.1 one_isNat (XXREAL_0.le_refl (realE one_isReal))
      (by rw [singleton_len p]; exact XXREAL_0.le_refl (realE one_isReal))).trans (singleton_apply_one p)
  have hf2_first : PARTFUN1.apply_at (RFINSEQ.drop f n) FUNCT_3.one = PARTFUN1.apply_at f (n +ᶜ FUNCT_3.one) := by
    have h1f2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len (RFINSEQ.drop f n) := by
      rw [(RFINSEQ.def1_pos hf.1 hn hn_le).1]
      have h := (XREAL_1.th9 (nat_isReal hn1N) (nat_isReal hlenN) hnR).mp hn1
      rwa [XCMPLX_0.add_comm (realC hnR) (realC one_isReal),
           ← XCMPLX_1.th26 (realC one_isReal) (realC hnR)] at h
    have hdom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (RFINSEQ.drop f n) := by
      rw [← FINSEQ_1.def3 hf2_of.1]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1f2⟩
    change FUNCT_1.apply _ _ = FUNCT_1.apply _ _
    rw [(RFINSEQ.def1_pos hf.1 hn hn_le).2 FUNCT_3.one hdom, XCMPLX_0.add_comm (realC one_isReal) (realC hnR)]
  unfold FINSEQ_5.Ins
  refine lm13 (concat_isFinSequenceOf hf1_of hp_of) hf2_of hg1_sp (lm11 hf hn hsp) ?_
  rw [hg1_last, hf2_first]; exact hjoin2

/-- `SPPOL_2:42` (`Th42`): if `q ∈ rng f`, `1 ≠ q..f`, `q..f ≠ len f`, and `f` is unfolded and s.n.c.,
    then `L~(f-:q) ∩ L~(f:-q) = {q}`. -/
theorem th42 {f q : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hq : q ∈ RELAT_1.rng f)
    (h1ne : (FUNCT_3.one : TarskiSet.{u}) ≠ FINSEQ_4.indexOf q f)
    (hlenne : FINSEQ_4.indexOf q f ≠ FINSEQ_1.len f)
    (hunf : TOPREAL1.isUnfolded f) (hsnc : TOPREAL1.isSNC f) :
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_5.cutBefore f q) ∩
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_5.cutAfter f q) =
    TARSKI.singleton q := by
  have hidN := FINSEQ_4.def4_isNatural hf.1 (x := q)
  have hidR := nat_isReal hidN
  have hlenN := FINSEQ_1.len_isNatural hf.1
  have hlenR := nat_isReal hlenN
  have hdom_id : FINSEQ_4.indexOf q f ∈ RELAT_1.dom f := FINSEQ_4.th20 hf.1 hq
  rw [← FINSEQ_1.def3 hf.1] at hdom_id
  obtain ⟨_, h1id, hidle⟩ := seg_mem_nat hdom_id
  have h2id : CARD_1.num2 ≤ᵉ FINSEQ_4.indexOf q f := by
    rw [← one_add_one]; exact nat_succ_le_of_lt one_isNat hidN ⟨h1id, h1ne⟩
  have hid1_le : FINSEQ_4.indexOf q f +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f :=
    nat_succ_le_of_lt hidN hlenN ⟨hidle, hlenne⟩
  have hkN : ORDINAL1.isNatural (FINSEQ_4.indexOf q f -ᶜ FUNCT_3.one) := NAT_1.th21 one_isNat hidN h1id
  have hkR := nat_isReal hkN
  have hk1 : (FINSEQ_4.indexOf q f -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = FINSEQ_4.indexOf q f :=
    (XCMPLX_1.th27 (realC hidR) (realC one_isReal)).symm
  have h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_4.indexOf q f -ᶜ FUNCT_3.one := by
    have h := (XREAL_1.th9 two_isReal hidR one_isReal).mp h2id
    have h2m1 : CARD_1.num2 -ᶜ FUNCT_3.one = FUNCT_3.one := by
      rw [← one_add_one, ← XCMPLX_1.th26 (realC one_isReal) (realC one_isReal)]
    rwa [h2m1] at h
  have hfq : PARTFUN1.apply_at f (FINSEQ_4.indexOf q f) = q := FINSEQ_4.th19 hf.1 hq
  have hcb_len : FINSEQ_1.len (FINSEQ_5.cutBefore f q) = FINSEQ_4.indexOf q f := FINSEQ_5.th42 hf.1 hq
  refine XBOOLE_0.def10.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    obtain ⟨i, hi, h1i, hi1, hxi⟩ := th13 hx1
    obtain ⟨j, hj, h1j, _, hxj⟩ := th13 hx2
    rw [th9 hf.1 hi hi1] at hxi
    have hj'N : ORDINAL1.isNatural (j -ᶜ FUNCT_3.one) := NAT_1.th21 one_isNat hj h1j
    have hj'1 : (j -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = j := (XCMPLX_1.th27 (realC (nat_isReal hj)) (realC one_isReal)).symm
    rw [← hj'1, th10 hf.1 hj'N hq] at hxj
    rw [hcb_len] at hi1
    -- i + 1 ≤ id, and m = (j - 1) + id ≥ id
    have hmN := NAT_1.add_isNatural hj'N hidN
    have hm_ge : FINSEQ_4.indexOf q f ≤ᵉ (j -ᶜ FUNCT_3.one) +ᶜ FINSEQ_4.indexOf q f := by
      have h := (XREAL_1.th6 zero_isReal (nat_isReal hj'N) hidR).mp (nat_zero_le hj'N)
      rwa [zero_add_c hidR] at h
    have hi1_le_m : i +ᶜ FUNCT_3.one ≤ᵉ (j -ᶜ FUNCT_3.one) +ᶜ FINSEQ_4.indexOf q f :=
      XXREAL_0.th2 (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat))) (realE hidR)
        (realE (nat_isReal hmN)) hi1 hm_ge
    by_cases heq : i +ᶜ FUNCT_3.one = (j -ᶜ FUNCT_3.one) +ᶜ FINSEQ_4.indexOf q f
    · -- Then i + 1 = id = m, so by unfolded of f, x ∈ LSeg(f, i) ∩ LSeg(f, i+1) = {f/.(i+1)} = {q}
      have hi1_id : i +ᶜ FUNCT_3.one = FINSEQ_4.indexOf q f :=
        XXREAL_0.th1 (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat))) (realE hidR) hi1 (heq.symm ▸ hm_ge)
      have hi2_f : i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f := by
        rw [add_two_eq_add_one_add_one (nat_isReal hi), hi1_id]; exact hid1_le
      have hunf_i := hunf i hi h1i hi2_f
      rw [← heq] at hxj
      have hmem : x ∈ TARSKI.singleton (PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one)) := by
        rw [← hunf_i]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxi, hxj⟩
      rwa [hi1_id, hfq] at hmem
    · -- i + 1 < m, contradicting s.n.c. of f
      have hmiss := hsnc i ((j -ᶜ FUNCT_3.one) +ᶜ FINSEQ_4.indexOf q f) hi hmN ⟨hi1_le_m, heq⟩
      rw [XBOOLE_0.def7] at hmiss
      have hmem : x ∈ (∅ : TarskiSet.{u}) := hmiss ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hxi, hxj⟩
      exact absurd hmem (not_mem_empty x)
  · have hxeq : x = q := (TARSKI.def1 _ _).mp hx
    rw [hxeq]
    -- q ∈ LSeg(f-:q, k) and q ∈ LSeg(f:-q, 1)
    have hq_cb : q ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_5.cutBefore f q) := by
      apply th17 hkN
      rw [th9 hf.1 hkN (by rw [hcb_len, hk1]; exact XXREAL_0.le_refl (realE hidR)),
          TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1k (by rw [hk1]; exact hidle), hk1, hfq]
      exact LSeg2_right (apply_at_mem_tr2 hf hkN h1k
        (XXREAL_0.th2 (realE hkR) (realE hidR) (realE hlenR) (by have h := le_succ_nat hkN; rwa [hk1] at h) hidle))
        (hf.2 q hq)
    have hq_ca : q ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_5.cutAfter f q) := by
      apply th17 one_isNat
      have h01 : (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one = FUNCT_3.one := zero_add_c one_isReal
      rw [← h01, th10 hf.1 zero_isNat hq, zero_add_c hidR,
          TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1id hid1_le, hfq]
      exact LSeg2_left (hf.2 q hq)
        (apply_at_mem_tr2 hf (NAT_1.add_isNatural hidN one_isNat)
          (XXREAL_0.th2 (realE one_isReal) (realE hidR) (realE (XREAL_0.add_isReal hidR one_isReal)) h1id (le_succ_nat hidN))
          hid1_le)
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨hq_cb, hq_ca⟩

/-- `SPPOL_2:43` (`Th43`): `p ≠ q ∧ (p`1 = q`1 ∨ p`2 = q`2) → <*p, q*> is being_S-Seq`. -/
theorem th43 {p q : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hne : p ≠ q)
    (halign : EUCLID.coord1 p = EUCLID.coord1 q ∨ EUCLID.coord2 p = EUCLID.coord2 q) :
    TOPREAL1.isBeingSSeq (FINSEQ_1.pairSeq p q) :=
  ⟨pairSeq_isOneToOne hne,
   by rw [pairSeq_len p q]; exact XXREAL_0.le_refl (realE two_isReal),
   lm2 hp hq, lm6 hp hq, th38 halign⟩

/-- `SPPOL_2` mode `S-Sequence_in_R2`: a `being_S-Seq FinSequence of TOP-REAL 2`. -/
def isSSequenceInR2 (f : TarskiSet.{u}) : Prop :=
  FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f ∧ TOPREAL1.isBeingSSeq f

/-- `SPPOL_2` cluster registration: `Rev f` is `being_S-Seq` for `f : S-Sequence_in_R2`. -/
theorem Rev_isBeingSSeq {f : TarskiSet.{u}} (hf : isSSequenceInR2 f) :
    TOPREAL1.isBeingSSeq (FINSEQ_5.Rev f) :=
  ⟨FINSEQ_5.rev_isOneToOne hf.1.1 hf.2.1,
   by rw [(FINSEQ_5.def3 hf.1.1).2.1]; exact hf.2.2.1,
   th28 hf.1 hf.2.2.2.1,
   th35 hf.1 hf.2.2.2.2.1,
   th40 hf.1 hf.2.2.2.2.2⟩

/-- `SPPOL_2:44` (unnamed): for `f : S-Sequence_in_R2`, `i ∈ dom f → f/.i ∈ L~f`. -/
theorem th44 {f i : TarskiSet.{u}}
    (hf : isSSequenceInR2 f) (hi : i ∈ RELAT_1.dom f) :
    PARTFUN1.apply_at f i ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f := by
  rw [← FINSEQ_1.def3 hf.1.1] at hi
  obtain ⟨hiN, h1i, hile⟩ := seg_mem_nat hi
  have hlenN := FINSEQ_1.len_isNatural hf.1.1
  have hlenR := nat_isReal hlenN
  have hiR := nat_isReal hiN
  by_cases hi_len : i = FINSEQ_1.len f
  · subst hi_len
    have hkN : ORDINAL1.isNatural (FINSEQ_1.len f -ᶜ FUNCT_3.one) := NAT_1.th21 one_isNat hlenN h1i
    have hk1 : (FINSEQ_1.len f -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = FINSEQ_1.len f :=
      (XCMPLX_1.th27 (realC hlenR) (realC one_isReal)).symm
    have h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f -ᶜ FUNCT_3.one := by
      have h := (XREAL_1.th9 two_isReal hlenR one_isReal).mp hf.2.2.1
      have h2m1 : CARD_1.num2 -ᶜ FUNCT_3.one = FUNCT_3.one := by
        rw [← one_add_one, ← XCMPLX_1.th26 (realC one_isReal) (realC one_isReal)]
      rwa [h2m1] at h
    apply th17 hkN
    rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1k (by rw [hk1]; exact XXREAL_0.le_refl (realE hlenR)), hk1]
    exact LSeg2_right
      (apply_at_mem_tr2 hf.1 hkN h1k (by have h := le_succ_nat hkN; rwa [hk1] at h))
      (apply_at_mem_tr2 hf.1 hlenN h1i (XXREAL_0.le_refl (realE hlenR)))
  · have hi1_le : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := nat_succ_le_of_lt hiN hlenN ⟨hile, hi_len⟩
    have h1i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
      XXREAL_0.th2 (realE one_isReal) (realE hiR) (realE (XREAL_0.add_isReal hiR one_isReal)) h1i (le_succ_nat hiN)
    apply th17 hiN
    rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i hi1_le]
    exact LSeg2_left (apply_at_mem_tr2 hf.1 hiN h1i hile)
      (apply_at_mem_tr2 hf.1 (NAT_1.add_isNatural hiN one_isNat) h1i1 hi1_le)

/-- `SPPOL_2:45` (unnamed): `p ≠ q ∧ (p`1 = q`1 ∨ p`2 = q`2) → LSeg(p, q) is being_S-P_arc`. -/
theorem th45 {p q : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hne : p ≠ q)
    (halign : EUCLID.coord1 p = EUCLID.coord1 q ∨ EUCLID.coord2 p = EUCLID.coord2 q) :
    TOPREAL1.isBeingSPArc (TOPREAL1.LSeg2 p q) :=
  ⟨FINSEQ_1.pairSeq p q, pairSeq_isFinSequenceOf hp hq, th43 hp hq hne halign, (th21 hp).symm⟩

/-- `SPPOL_2:Lm14`: `p ∈ rng f → L~(f-:p) ⊆ L~f`. -/
theorem lm14 {f p : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hp : p ∈ RELAT_1.rng f) :
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_5.cutBefore f p) ⊆
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f := by
  rw [th24 hf hp]
  exact fun x hx => (XBOOLE_0.def3 _ _ _).mpr (Or.inl hx)

/-- `SPPOL_2:Lm15`: `p ∈ rng f → L~(f:-p) ⊆ L~f`. -/
theorem lm15 {f p : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hp : p ∈ RELAT_1.rng f) :
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_5.cutAfter f p) ⊆
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f := by
  rw [th24 hf hp]
  exact fun x hx => (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx)

/-- `SPPOL_2:46` (`Th46`): for `f : S-Sequence_in_R2`, `p ∈ rng f ∧ p..f ≠ 1 → f-:p is being_S-Seq`. -/
theorem th46 {f p : TarskiSet.{u}}
    (hf : isSSequenceInR2 f) (hp : p ∈ RELAT_1.rng f)
    (h1ne : FINSEQ_4.indexOf p f ≠ FUNCT_3.one) :
    TOPREAL1.isBeingSSeq (FINSEQ_5.cutBefore f p) := by
  have hidN := FINSEQ_4.def4_isNatural hf.1.1 (x := p)
  have hdom_id : FINSEQ_4.indexOf p f ∈ RELAT_1.dom f := FINSEQ_4.th20 hf.1.1 hp
  rw [← FINSEQ_1.def3 hf.1.1] at hdom_id
  obtain ⟨_, h1id, _⟩ := seg_mem_nat hdom_id
  have h2len : CARD_1.num2 ≤ᵉ FINSEQ_1.len (FINSEQ_5.cutBefore f p) := by
    rw [FINSEQ_5.th42 hf.1.1 hp, ← one_add_one]
    exact nat_succ_le_of_lt one_isNat hidN ⟨h1id, Ne.symm h1ne⟩
  exact ⟨FINSEQ_5.cutBefore_isOneToOne hf.1.1 hf.2.1, h2len,
    lm5 hf.1 hf.2.2.2.1, lm9 hf.1 hf.2.2.2.2.1, lm12 hf.1 hf.2.2.2.2.2⟩

/-- `SPPOL_2:47` (unnamed): for `f : S-Sequence_in_R2`, `p ∈ rng f ∧ p..f ≠ len f → f:-p is being_S-Seq`. -/
theorem th47 {f p : TarskiSet.{u}}
    (hf : isSSequenceInR2 f) (hp : p ∈ RELAT_1.rng f)
    (hlenne : FINSEQ_4.indexOf p f ≠ FINSEQ_1.len f) :
    TOPREAL1.isBeingSSeq (FINSEQ_5.cutAfter f p) := by
  have hidN := FINSEQ_4.def4_isNatural hf.1.1 (x := p)
  have hlenN := FINSEQ_1.len_isNatural hf.1.1
  have hdom_id : FINSEQ_4.indexOf p f ∈ RELAT_1.dom f := FINSEQ_4.th20 hf.1.1 hp
  rw [← FINSEQ_1.def3 hf.1.1] at hdom_id
  obtain ⟨_, _, hidle⟩ := seg_mem_nat hdom_id
  have h2len : CARD_1.num2 ≤ᵉ FINSEQ_1.len (FINSEQ_5.cutAfter f p) := by
    rw [FINSEQ_5.th50 hf.1.1 hp, ← one_add_one]
    have hlt := nat_succ_le_of_lt hidN hlenN ⟨hidle, hlenne⟩
    have h1sub : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f -ᶜ FINSEQ_4.indexOf p f := by
      have h := (XREAL_1.th9 (XREAL_0.add_isReal (nat_isReal hidN) one_isReal) (nat_isReal hlenN) (nat_isReal hidN)).mp hlt
      rwa [XCMPLX_0.add_comm (realC (nat_isReal hidN)) (realC one_isReal),
           ← XCMPLX_1.th26 (realC one_isReal) (realC (nat_isReal hidN))] at h
    exact (XREAL_1.th6 one_isReal (XREAL_0.sub_isReal (nat_isReal hlenN) (nat_isReal hidN)) one_isReal).mp h1sub
  exact ⟨FINSEQ_5.th56 hf.1.1 hp hf.2.1, h2len,
    th27 hf.1 hp hf.2.2.2.1, th34 hf.1 hp hf.2.2.2.2.1, th39 hf.1 hp hf.2.2.2.2.2⟩

/-- `SPPOL_2:48` (`Th48`): for `f : S-Sequence_in_R2`, `p ∈ LSeg(f, i) ∧ p ∉ rng f → Ins(f, i, p) is being_S-Seq`. -/
theorem th48 {f i p : TarskiSet.{u}}
    (hf : isSSequenceInR2 f) (hi : ORDINAL1.isNatural i)
    (hp : p ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i)
    (hp_not_rng : p ∉ RELAT_1.rng f) :
    TOPREAL1.isBeingSSeq (FINSEQ_5.Ins f i p) := by
  have h2len : CARD_1.num2 ≤ᵉ FINSEQ_1.len (FINSEQ_5.Ins f i p) := by
    rw [FINSEQ_5.th69 hf.1.1 hi]
    exact XXREAL_0.th2 (realE two_isReal) (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1.1)))
      (realE (XREAL_0.add_isReal (nat_isReal (FINSEQ_1.len_isNatural hf.1.1)) one_isReal))
      hf.2.2.1 (le_succ_nat (FINSEQ_1.len_isNatural hf.1.1))
  exact ⟨FINSEQ_5.th76 hf.1.1 hi hf.2.1 hp_not_rng, h2len,
    th32 hf.1 hi hf.2.2.2.1 hp,
    th37 hf.1 hi hf.2.2.2.1 hf.2.2.2.2.1 hp hp_not_rng,
    th41 hf.1 hi hf.2.2.2.2.2 hp⟩

/-- `SPPOL_2` cluster registration: existence of `being_S-P_arc`. -/
theorem being_SPArc_exists :
    ∃ P : TarskiSet.{u}, P ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧ TOPREAL1.isBeingSPArc P := by
  let p := EUCLID.point2 (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})
  let q := EUCLID.point2 (∅ : TarskiSet.{u}) FUNCT_3.one
  have hp := EUCLID.point2_mem_TOP_REAL_2 zero_isReal zero_isReal
  have hq := EUCLID.point2_mem_TOP_REAL_2 zero_isReal one_isReal
  have hpq : p ≠ q := fun h => zero_lt_one.2 (th1 h).2
  have halign : EUCLID.coord1 p = EUCLID.coord1 q ∨ EUCLID.coord2 p = EUCLID.coord2 q :=
    Or.inl (by rw [(EUCLID.th52 _ _).1, (EUCLID.th52 _ _).1])
  exact ⟨TOPREAL1.LSeg2 p q, RLTOPSP1.LSeg_sub _ _ _, th45 hp hq hpq halign⟩

/-- `SPPOL_2:49` (unnamed): `P is_S-P_arc_joining p1, p2 → P is_S-P_arc_joining p2, p1`. -/
theorem th49 {P p1 p2 : TarskiSet.{u}}
    (h : TOPREAL4.isSP_ArcJoining P p1 p2) :
    TOPREAL4.isSP_ArcJoining P p2 p1 := by
  obtain ⟨f, hf, hS, hP, hp1, hp2⟩ := h
  have hrev_of : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier (FINSEQ_5.Rev f) :=
    ⟨(FINSEQ_5.def3 hf.1).1, fun y hy => hf.2 y ((FINSEQ_5.th57 hf.1).2.symm ▸ hy)⟩
  refine ⟨FINSEQ_5.Rev f, hrev_of, Rev_isBeingSSeq ⟨hf, hS⟩,
    hP.trans (th22 hf), ?_, ?_⟩
  · exact hp2.trans (FINSEQ_5.th62 hf.1).2
  · rw [(FINSEQ_5.def3 hf.1).2.1]; exact hp1.trans (FINSEQ_5.th62 hf.1).1


/-! ## Section 5: Polygon Splitting (`Def1`, `Th50`–`Th53`, `Lm16`–`Lm17`, `Def2`) -/

/-- `SPPOL_2:def 1` (`Def1`): `p1, p2 split P`. -/
def splits (p1 p2 P : TarskiSet.{u}) : Prop :=
  p1 ≠ p2 ∧
  ∃ f1 f2,
    isSSequenceInR2 f1 ∧ isSSequenceInR2 f2 ∧
    p1 = PARTFUN1.apply_at f1 FUNCT_3.one ∧
    p1 = PARTFUN1.apply_at f2 FUNCT_3.one ∧
    p2 = PARTFUN1.apply_at f1 (FINSEQ_1.len f1) ∧
    p2 = PARTFUN1.apply_at f2 (FINSEQ_1.len f2) ∧
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f1 ∩
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f2 = TARSKI.upair p1 p2 ∧
    P = TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f1 ∪
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f2

/-- `SPPOL_2:50` (`Th50`): `p1, p2 split P → p2, p1 split P`. -/
theorem th50 {p1 p2 P : TarskiSet.{u}} (h : splits p1 p2 P) : splits p2 p1 P := by
  obtain ⟨hne, f1, f2, hf1, hf2, h11, h12, h21, h22, hinter, hunion⟩ := h
  have hr1 : isSSequenceInR2 (FINSEQ_5.Rev f1) :=
    ⟨⟨(FINSEQ_5.def3 hf1.1.1).1, fun y hy => hf1.1.2 y ((FINSEQ_5.th57 hf1.1.1).2.symm ▸ hy)⟩,
     Rev_isBeingSSeq hf1⟩
  have hr2 : isSSequenceInR2 (FINSEQ_5.Rev f2) :=
    ⟨⟨(FINSEQ_5.def3 hf2.1.1).1, fun y hy => hf2.1.2 y ((FINSEQ_5.th57 hf2.1.1).2.symm ▸ hy)⟩,
     Rev_isBeingSSeq hf2⟩
  refine ⟨hne.symm, FINSEQ_5.Rev f1, FINSEQ_5.Rev f2, hr1, hr2,
    h21.trans (FINSEQ_5.th62 hf1.1.1).2,
    h22.trans (FINSEQ_5.th62 hf2.1.1).2,
    by rw [(FINSEQ_5.def3 hf1.1.1).2.1]; exact h11.trans (FINSEQ_5.th62 hf1.1.1).1,
    by rw [(FINSEQ_5.def3 hf2.1.1).2.1]; exact h12.trans (FINSEQ_5.th62 hf2.1.1).1,
    ?_, ?_⟩
  · rw [← th22 hf1.1, ← th22 hf2.1, hinter]
    exact XBOOLE_0.def10.mpr ⟨fun x hx => by
      rcases (TARSKI.def2 p1 p2 x).mp hx with h1 | h2
      · exact (TARSKI.def2 p2 p1 x).mpr (Or.inr h1)
      · exact (TARSKI.def2 p2 p1 x).mpr (Or.inl h2),
      fun x hx => by
      rcases (TARSKI.def2 p2 p1 x).mp hx with h1 | h2
      · exact (TARSKI.def2 p1 p2 x).mpr (Or.inr h1)
      · exact (TARSKI.def2 p1 p2 x).mpr (Or.inl h2)⟩
  · rw [← th22 hf1.1, ← th22 hf2.1]; exact hunion

private theorem drop_isOneToOne {f n : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hn : ORDINAL1.isNatural n) (h11 : FUNCT_1.isOneToOne f) :
    FUNCT_1.isOneToOne (RFINSEQ.drop f n) := by
  have hdrop := RFINSEQ.drop_isFinSequence f n
  intro x1 x2 hx1 hx2 heq
  have hlenN := FINSEQ_1.len_isNatural hf
  have hnf : n ≤ᵉ FINSEQ_1.len f := Classical.byContradiction fun hlt => by
    have hfn : FINSEQ_1.len f <ᵉ n :=
      ⟨(XXREAL_0.le_connected (realE (nat_isReal hlenN)) (realE (nat_isReal hn))).resolve_right hlt,
       fun h => hlt (h.symm ▸ XXREAL_0.le_refl (realE (nat_isReal hn)))⟩
    have hemp := RFINSEQ.drop_eq_empty_of_lt hf hn hfn
    rw [← FINSEQ_1.def3 hdrop, hemp, FINSEQ_1.len_empty, FINSEQ_1.seg_zero] at hx1
    exact not_mem_empty x1 hx1
  have hdef := RFINSEQ.def1_pos hf hn hnf
  rw [hdef.2 x1 hx1, hdef.2 x2 hx2] at heq
  rw [← FINSEQ_1.def3 hdrop, hdef.1] at hx1 hx2
  obtain ⟨hx1N, h1x1, hx1le⟩ := seg_mem_nat hx1
  obtain ⟨hx2N, h1x2, hx2le⟩ := seg_mem_nat hx2
  have hdom1 : x1 +ᶜ n ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf]
    refine (FINSEQ_1.th1 (NAT_1.add_isNatural hx1N hn)).mpr ⟨?_, ?_⟩
    · have h := (XREAL_1.th6 zero_isReal (nat_isReal hn) (nat_isReal hx1N)).mp (nat_zero_le hn)
      rw [zero_add_c (nat_isReal hx1N), XCMPLX_0.add_comm (realC (nat_isReal hn)) (realC (nat_isReal hx1N))] at h
      exact XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hx1N))
        (realE (XREAL_0.add_isReal (nat_isReal hx1N) (nat_isReal hn))) h1x1 h
    · have h := (XREAL_1.th6 (nat_isReal hx1N) (XREAL_0.sub_isReal (nat_isReal hlenN) (nat_isReal hn)) (nat_isReal hn)).mp hx1le
      rwa [← XCMPLX_1.th27 (realC (nat_isReal hlenN)) (realC (nat_isReal hn))] at h
  have hdom2 : x2 +ᶜ n ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf]
    refine (FINSEQ_1.th1 (NAT_1.add_isNatural hx2N hn)).mpr ⟨?_, ?_⟩
    · have h := (XREAL_1.th6 zero_isReal (nat_isReal hn) (nat_isReal hx2N)).mp (nat_zero_le hn)
      rw [zero_add_c (nat_isReal hx2N), XCMPLX_0.add_comm (realC (nat_isReal hn)) (realC (nat_isReal hx2N))] at h
      exact XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hx2N))
        (realE (XREAL_0.add_isReal (nat_isReal hx2N) (nat_isReal hn))) h1x2 h
    · have h := (XREAL_1.th6 (nat_isReal hx2N) (XREAL_0.sub_isReal (nat_isReal hlenN) (nat_isReal hn)) (nat_isReal hn)).mp hx2le
      rwa [← XCMPLX_1.th27 (realC (nat_isReal hlenN)) (realC (nat_isReal hn))] at h
  have heq' := h11 (x1 +ᶜ n) (x2 +ᶜ n) hdom1 hdom2 heq
  exact XCMPLX_1.th2 (realC (nat_isReal hx1N)) (realC (nat_isReal hx2N)) (realC (nat_isReal hn)) heq'

private theorem concat_isOneToOne {f g : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hg : FINSEQ_1.isFinSequence g)
    (h11f : FUNCT_1.isOneToOne f) (h11g : FUNCT_1.isOneToOne g)
    (hmiss : XBOOLE_0.misses (RELAT_1.rng f) (RELAT_1.rng g)) :
    FUNCT_1.isOneToOne (f ^ᶠ g) := by
  have hfg := FINSEQ_1.concat_isFinSequence hf hg
  have hlenfN := FINSEQ_1.len_isNatural hf
  have hlenfR := nat_isReal hlenfN
  have hlengN := FINSEQ_1.len_isNatural hg
  have hlengR := nat_isReal hlengN
  intro x1 x2 hx1 hx2 heq
  rw [← FINSEQ_1.def3 hfg, FINSEQ_1.th22 hf hg] at hx1 hx2
  obtain ⟨hx1N, h1x1, hx1le⟩ := seg_mem_nat hx1
  obtain ⟨hx2N, h1x2, hx2le⟩ := seg_mem_nat hx2
  have hsplit_idx : ∀ x, ORDINAL1.isNatural x → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ x →
      x ≤ᵉ FINSEQ_1.len f +ᶜ FINSEQ_1.len g →
      (x ≤ᵉ FINSEQ_1.len f ∧ FUNCT_1.apply (f ^ᶠ g) x = FUNCT_1.apply f x ∧ FUNCT_1.apply f x ∈ RELAT_1.rng f) ∨
      (∃ k, ORDINAL1.isNatural k ∧ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k ∧ k ≤ᵉ FINSEQ_1.len g ∧
        FINSEQ_1.len f +ᶜ k = x ∧ FUNCT_1.apply (f ^ᶠ g) x = FUNCT_1.apply g k ∧ FUNCT_1.apply g k ∈ RELAT_1.rng g) := by
    intro x hxN h1x hxle
    by_cases hle : x ≤ᵉ FINSEQ_1.len f
    · left
      have hdom : x ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf]; exact (FINSEQ_1.th1 hxN).mpr ⟨h1x, hle⟩
      exact ⟨hle, FINSEQ_1.th64 hf hg hxN h1x hle, (FUNCT_1.def3 hf.1.2).mpr ⟨x, hdom, rfl⟩⟩
    · right
      have hgt : FINSEQ_1.len f ≤ᵉ x :=
        (XXREAL_0.le_connected (realE (nat_isReal hxN)) (realE hlenfR)).resolve_left hle
      have hne : FINSEQ_1.len f ≠ x := fun h => hle (h ▸ XXREAL_0.le_refl (realE hlenfR))
      have hkN : ORDINAL1.isNatural (x -ᶜ FINSEQ_1.len f) := NAT_1.th21 hlenfN hxN hgt
      have hkR := nat_isReal hkN
      have h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ x -ᶜ FINSEQ_1.len f := by
        have hlt := nat_succ_le_of_lt hlenfN hxN ⟨hgt, hne⟩
        have h := (XREAL_1.th9 (XREAL_0.add_isReal hlenfR one_isReal) (nat_isReal hxN) hlenfR).mp hlt
        rwa [XCMPLX_0.add_comm (realC hlenfR) (realC one_isReal),
             ← XCMPLX_1.th26 (realC one_isReal) (realC hlenfR)] at h
      have hkle : x -ᶜ FINSEQ_1.len f ≤ᵉ FINSEQ_1.len g := by
        have h := (XREAL_1.th9 (nat_isReal hxN) (XREAL_0.add_isReal hlenfR hlengR) hlenfR).mp hxle
        rwa [XCMPLX_0.add_comm (realC hlenfR) (realC hlengR),
             ← XCMPLX_1.th26 (realC hlengR) (realC hlenfR)] at h
      have hk_add : FINSEQ_1.len f +ᶜ (x -ᶜ FINSEQ_1.len f) = x := by
        rw [XCMPLX_0.add_comm (realC hlenfR) (realC hkR), ← XCMPLX_1.th27 (realC (nat_isReal hxN)) (realC hlenfR)]
      have hdom : x -ᶜ FINSEQ_1.len f ∈ RELAT_1.dom g := by
        rw [← FINSEQ_1.def3 hg]; exact (FINSEQ_1.th1 hkN).mpr ⟨h1k, hkle⟩
      exact ⟨x -ᶜ FINSEQ_1.len f, hkN, h1k, hkle, hk_add,
        (congrArg (FUNCT_1.apply (f ^ᶠ g)) hk_add.symm).trans (FINSEQ_1.th65 hf hg hkN h1k hkle),
        (FUNCT_1.def3 hg.1.2).mpr ⟨x -ᶜ FINSEQ_1.len f, hdom, rfl⟩⟩
  rcases hsplit_idx x1 hx1N h1x1 hx1le with ⟨hx1f, ha1, hr1⟩ | ⟨k1, hk1N, h1k1, hk1g, hadd1, ha1, hr1⟩ <;>
  rcases hsplit_idx x2 hx2N h1x2 hx2le with ⟨hx2f, ha2, hr2⟩ | ⟨k2, hk2N, h1k2, hk2g, hadd2, ha2, hr2⟩
  · rw [ha1, ha2] at heq
    have hd1 : x1 ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf]; exact (FINSEQ_1.th1 hx1N).mpr ⟨h1x1, hx1f⟩
    have hd2 : x2 ∈ RELAT_1.dom f := by rw [← FINSEQ_1.def3 hf]; exact (FINSEQ_1.th1 hx2N).mpr ⟨h1x2, hx2f⟩
    exact h11f x1 x2 hd1 hd2 heq
  · rw [ha1, ha2] at heq
    rw [XBOOLE_0.def7] at hmiss
    have hm : FUNCT_1.apply f x1 ∈ (∅ : TarskiSet.{u}) :=
      hmiss ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hr1, heq ▸ hr2⟩
    exact (not_mem_empty _ hm).elim
  · rw [ha1, ha2] at heq
    rw [XBOOLE_0.def7] at hmiss
    have hm : FUNCT_1.apply f x2 ∈ (∅ : TarskiSet.{u}) :=
      hmiss ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hr2, heq.symm ▸ hr1⟩
    exact (not_mem_empty _ hm).elim
  · rw [ha1, ha2] at heq
    have hd1 : k1 ∈ RELAT_1.dom g := by rw [← FINSEQ_1.def3 hg]; exact (FINSEQ_1.th1 hk1N).mpr ⟨h1k1, hk1g⟩
    have hd2 : k2 ∈ RELAT_1.dom g := by rw [← FINSEQ_1.def3 hg]; exact (FINSEQ_1.th1 hk2N).mpr ⟨h1k2, hk2g⟩
    have hk_eq := h11g k1 k2 hd1 hd2 heq
    rw [← hadd1, ← hadd2, hk_eq]

/-- `SPPOL_2:Lm16`: re-splitting a polygon at any vertex `q ∈ rng f1` with `q ≠ p1`. -/
theorem lm16 {p1 p2 q P f1 f2 : TarskiSet.{u}}
    (hf1 : isSSequenceInR2 f1) (hf2 : isSSequenceInR2 f2)
    (h11 : p1 = PARTFUN1.apply_at f1 FUNCT_3.one)
    (h12 : p1 = PARTFUN1.apply_at f2 FUNCT_3.one)
    (h21 : p2 = PARTFUN1.apply_at f1 (FINSEQ_1.len f1))
    (h22 : p2 = PARTFUN1.apply_at f2 (FINSEQ_1.len f2))
    (hinter : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f1 ∩
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f2 = TARSKI.upair p1 p2)
    (hunion : P = TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f1 ∪
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f2)
    (hq1 : q ≠ p1) (hqrng : q ∈ RELAT_1.rng f1) :
    ∃ g1 g2,
      isSSequenceInR2 g1 ∧ isSSequenceInR2 g2 ∧
      p1 = PARTFUN1.apply_at g1 FUNCT_3.one ∧
      p1 = PARTFUN1.apply_at g2 FUNCT_3.one ∧
      q = PARTFUN1.apply_at g1 (FINSEQ_1.len g1) ∧
      q = PARTFUN1.apply_at g2 (FINSEQ_1.len g2) ∧
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g1 ∩
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g2 = TARSKI.upair p1 q ∧
      P = TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g1 ∪
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g2 := by
  by_cases hq2 : q = p2
  · subst hq2
    exact ⟨f1, f2, hf1, hf2, h11, h12, h21, h22, hinter, hunion⟩
  · -- q ≠ p1 and q ≠ p2, so 1 ≠ q..f1 and q..f1 ≠ len f1
    have hq_idx_ne1 : FINSEQ_4.indexOf q f1 ≠ FUNCT_3.one := fun h => by
      have := FINSEQ_4.th19 hf1.1.1 hqrng
      rw [h] at this; exact hq1 (this.symm.trans h11.symm)
    have hq_idx_nelen : FINSEQ_4.indexOf q f1 ≠ FINSEQ_1.len f1 := fun h => by
      have := FINSEQ_4.th19 hf1.1.1 hqrng
      rw [h] at this; exact hq2 (this.symm.trans h21.symm)
    have hq_car : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := hf1.1.2 q hqrng
    -- g1 = f1 -: q
    let g1 := FINSEQ_5.cutBefore f1 q
    have hg1_S : isSSequenceInR2 g1 :=
      ⟨FINSEQ_5.cutBefore_isFinSequenceOf hf1.1, th46 hf1 hqrng hq_idx_ne1⟩
    have hg1_1 : p1 = PARTFUN1.apply_at g1 FUNCT_3.one :=
      h11.trans (FINSEQ_5.th44 hf1.1.1 hqrng).symm
    have hg1_last : q = PARTFUN1.apply_at g1 (FINSEQ_1.len g1) := by
      rw [FINSEQ_5.th42 hf1.1.1 hqrng]
      exact (FINSEQ_5.th45 hf1.1.1 hqrng).symm
    -- h = Rev (f1 :- q)
    let ca := FINSEQ_5.cutAfter f1 q
    have hca_S : isSSequenceInR2 ca :=
      ⟨FINSEQ_5.cutAfter_isFinSequenceOf hf1.1 hq_car, th47 hf1 hqrng hq_idx_nelen⟩
    let h := FINSEQ_5.Rev ca
    have hh_S : isSSequenceInR2 h :=
      ⟨⟨(FINSEQ_5.def3 hca_S.1.1).1, fun y hy => hca_S.1.2 y ((FINSEQ_5.th57 hca_S.1.1).2.symm ▸ hy)⟩,
       Rev_isBeingSSeq hca_S⟩
    have hh_1 : PARTFUN1.apply_at h FUNCT_3.one = p2 := by
      change FUNCT_1.apply (FINSEQ_5.Rev ca) FUNCT_3.one = p2
      rw [← (FINSEQ_5.th62 hca_S.1.1).2]
      exact (FINSEQ_5.th54 hf1.1.1 hqrng).trans h21.symm
    have hh_last : PARTFUN1.apply_at h (FINSEQ_1.len h) = q := by
      change FUNCT_1.apply (FINSEQ_5.Rev ca) (FINSEQ_1.len (FINSEQ_5.Rev ca)) = q
      rw [(FINSEQ_5.def3 hca_S.1.1).2.1, ← (FINSEQ_5.th62 hca_S.1.1).1]
      exact FINSEQ_5.th53 f1 q
    have hLh : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h =
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural ca := (th22 hca_S.1).symm
    -- Key intersection: L~f2 ∩ L~h = {p2} and L~g1 ∩ L~f2 = {p1}
    have hLg1_sub : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g1 ⊆
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f1 := lm14 hf1.1.1 hqrng
    have hLh_sub : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h ⊆
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f1 := by
      rw [hLh]; exact lm15 hf1.1.1 hqrng
    have hLg1_Lh : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g1 ∩
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h = TARSKI.singleton q := by
      rw [hLh]
      exact th42 hf1.1 hqrng (Ne.symm hq_idx_ne1) hq_idx_nelen hf1.2.2.2.1 hf1.2.2.2.2.1
    have hp1_g1 : p1 ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g1 := by
      have h1d : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom g1 := by
        rw [← FINSEQ_1.def3 hg1_S.1.1]
        exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal),
          XXREAL_0.th2 (realE one_isReal) (realE two_isReal)
            (realE (nat_isReal (FINSEQ_1.len_isNatural hg1_S.1.1))) one_lt_two.1 hg1_S.2.2.1⟩
      rw [hg1_1]; exact th44 hg1_S h1d
    have hp1_f2 : p1 ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f2 := by
      have h1d : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f2 := by
        rw [← FINSEQ_1.def3 hf2.1.1]
        exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal),
          XXREAL_0.th2 (realE one_isReal) (realE two_isReal)
            (realE (nat_isReal (FINSEQ_1.len_isNatural hf2.1.1))) one_lt_two.1 hf2.2.2.1⟩
      rw [h12]; exact th44 hf2 h1d
    have hp2_h : p2 ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h := by
      have h1d : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom h := by
        rw [← FINSEQ_1.def3 hh_S.1.1]
        exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal),
          XXREAL_0.th2 (realE one_isReal) (realE two_isReal)
            (realE (nat_isReal (FINSEQ_1.len_isNatural hh_S.1.1))) one_lt_two.1 hh_S.2.2.1⟩
      rw [← hh_1]; exact th44 hh_S h1d
    have hp2_f2 : p2 ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f2 := by
      have hld : FINSEQ_1.len f2 ∈ RELAT_1.dom f2 := by
        rw [← FINSEQ_1.def3 hf2.1.1]
        exact (FINSEQ_1.th1 (FINSEQ_1.len_isNatural hf2.1.1)).mpr
          ⟨XXREAL_0.th2 (realE one_isReal) (realE two_isReal)
            (realE (nat_isReal (FINSEQ_1.len_isNatural hf2.1.1))) one_lt_two.1 hf2.2.2.1,
           XXREAL_0.le_refl (realE (nat_isReal (FINSEQ_1.len_isNatural hf2.1.1)))⟩
      rw [h22]; exact th44 hf2 hld
    have hp1_not_h : p1 ∉ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h := fun hm => by
      have hmem : p1 ∈ TARSKI.singleton q := hLg1_Lh ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hp1_g1, hm⟩
      exact hq1 ((TARSKI.def1 q p1).mp hmem).symm
    have hp2_not_g1 : p2 ∉ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g1 := fun hm => by
      have hmem : p2 ∈ TARSKI.singleton q := hLg1_Lh ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hm, hp2_h⟩
      exact hq2 ((TARSKI.def1 q p2).mp hmem).symm
    have hLf2_Lh : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f2 ∩
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h = TARSKI.singleton p2 := by
      refine XBOOLE_0.def10.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
      · obtain ⟨hx2, hxh⟩ := (XBOOLE_0.def4 _ _ _).mp hx
        have hx12 : x ∈ TARSKI.upair p1 p2 := hinter ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hLh_sub x hxh, hx2⟩
        rcases (TARSKI.def2 p1 p2 x).mp hx12 with hx1 | hx2
        · exact absurd (hx1 ▸ hxh) hp1_not_h
        · exact (TARSKI.def1 p2 x).mpr hx2
      · rw [(TARSKI.def1 p2 x).mp hx]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hp2_f2, hp2_h⟩
    have hLg1_Lf2 : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g1 ∩
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f2 = TARSKI.singleton p1 := by
      refine XBOOLE_0.def10.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
      · obtain ⟨hxg, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
        have hx12 : x ∈ TARSKI.upair p1 p2 := hinter ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hLg1_sub x hxg, hx2⟩
        rcases (TARSKI.def2 p1 p2 x).mp hx12 with hx1 | hx2
        · exact (TARSKI.def1 p1 x).mpr hx1
        · exact absurd (hx2 ▸ hxg) hp2_not_g1
      · rw [(TARSKI.def1 p1 x).mp hx]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hp1_g1, hp1_f2⟩
    -- Now build g2 = f2 ^ (h /^ 1)
    let h' := RFINSEQ.drop h FUNCT_3.one
    have hh'_of : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier h' :=
      RFINSEQ.drop_isFinSequenceOf hh_S.1 one_isNat
    have hlenhN := FINSEQ_1.len_isNatural hh_S.1.1
    have hlenhR := nat_isReal hlenhN
    have h1lenh : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len h :=
      XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE hlenhR) one_lt_two.1 hh_S.2.2.1
    have hh'_len : FINSEQ_1.len h' = FINSEQ_1.len h -ᶜ FUNCT_3.one :=
      (RFINSEQ.def1_pos hh_S.1.1 one_isNat h1lenh).1
    have h1h' : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len h' := by
      rw [hh'_len]
      have h'1 := (XREAL_1.th9 two_isReal hlenhR one_isReal).mp hh_S.2.2.1
      have h2m1 : CARD_1.num2 -ᶜ FUNCT_3.one = FUNCT_3.one := by
        rw [← one_add_one, ← XCMPLX_1.th26 (realC one_isReal) (realC one_isReal)]
      rwa [h2m1] at h'1
    have hh'_ne : h' ≠ (∅ : TarskiSet.{u}) := fun h0 => by
      have h0len : FINSEQ_1.len h' = (∅ : TarskiSet.{u}) := by rw [h0]; exact FINSEQ_1.len_empty
      exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 (h0len ▸ h1h'))
    have hf2_ne : f2 ≠ (∅ : TarskiSet.{u}) := being_SSeq_nonempty hf2.1 hf2.2
    have hh'_1 : PARTFUN1.apply_at h' FUNCT_3.one = PARTFUN1.apply_at h CARD_1.num2 := by
      have hdom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom h' := by
        rw [← FINSEQ_1.def3 hh'_of.1]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1h'⟩
      change FUNCT_1.apply h' FUNCT_3.one = FUNCT_1.apply h CARD_1.num2
      rw [(RFINSEQ.def1_pos hh_S.1.1 one_isNat h1lenh).2 FUNCT_3.one hdom, one_add_one]
    have hh'_last : PARTFUN1.apply_at h' (FINSEQ_1.len h') = q := by
      have hdom : FINSEQ_1.len h' ∈ RELAT_1.dom h' := by
        rw [← FINSEQ_1.def3 hh'_of.1]
        exact (FINSEQ_1.th1 (FINSEQ_1.len_isNatural hh'_of.1)).mpr ⟨h1h', XXREAL_0.le_refl (realE (nat_isReal (FINSEQ_1.len_isNatural hh'_of.1)))⟩
      change FUNCT_1.apply h' (FINSEQ_1.len h') = q
      rw [(RFINSEQ.def1_pos hh_S.1.1 one_isNat h1lenh).2 (FINSEQ_1.len h') hdom, hh'_len,
          ← XCMPLX_1.th27 (realC hlenhR) (realC one_isReal)]
      exact hh_last
    have hseg_join : TOPREAL1.LSeg2 (PARTFUN1.apply_at f2 (FINSEQ_1.len f2)) (PARTFUN1.apply_at h' FUNCT_3.one) =
        TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural h FUNCT_3.one := by
      rw [← h22, ← hh_1, hh'_1,
          TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural (XXREAL_0.le_refl (realE one_isReal))
            (by rw [one_add_one]; exact hh_S.2.2.1), one_add_one]
    have hh_decomp : h = FINSEQ_1.singletonSeq p2 ^ᶠ h' := by
      have hc := (RFINSEQ.th8 hh_S.1.1 one_isNat).symm
      have hcut1 : FINSEQ_1.cut h FUNCT_3.one = FINSEQ_1.singletonSeq p2 := by
        have hlen1 : FINSEQ_1.len (FINSEQ_1.cut h FUNCT_3.one) = FUNCT_3.one :=
          FINSEQ_1.th59 hh_S.1.1 one_isNat h1lenh
        have h1eq := FINSEQ_5.th14 (FINSEQ_1.cut_isFinSequence hh_S.1.1 one_isNat) hlen1
        have hdom1 : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (FINSEQ_1.cut h FUNCT_3.one) := by
          rw [← FINSEQ_1.def3 (FINSEQ_1.cut_isFinSequence hh_S.1.1 one_isNat), hlen1]
          exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), XXREAL_0.le_refl (realE one_isReal)⟩
        have ha1 : PARTFUN1.apply_at (FINSEQ_1.cut h FUNCT_3.one) FUNCT_3.one = p2 :=
          (FUNCT_1.th47 hh_S.1.1.1.2 hdom1).trans hh_1
        rwa [ha1] at h1eq
      rwa [hcut1] at hc
    have hLh_decomp : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h =
        TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural h FUNCT_3.one ∪
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h' := by
      conv => lhs; rw [hh_decomp]
      rw [th20 hh'_of.1 hh'_ne, ← hseg_join, ← h22]
    let g2 := f2 ^ᶠ h'
    have hg2_of : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g2 :=
      concat_isFinSequenceOf hf2.1 hh'_of
    have hLg2 : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural g2 =
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f2 ∪
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h := by
      change TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (f2 ^ᶠ h') = _
      rw [th23 hf2.1.1 hh'_of.1 hf2_ne hh'_ne, hseg_join, hLh_decomp, ← XBOOLE_1.th4]
    -- 1. rng f2 misses rng h' (so g2 is one-to-one)
    have hmiss_rng : XBOOLE_0.misses (RELAT_1.rng f2) (RELAT_1.rng h') := by
      rw [XBOOLE_0.def7]
      refine XBOOLE_0.def10.mpr ⟨fun x hx => ?_, fun x hx => absurd hx (not_mem_empty x)⟩
      obtain ⟨hx2, hxh'⟩ := (XBOOLE_0.def4 _ _ _).mp hx
      obtain ⟨i2, hi2dom, hi2eq⟩ := (FUNCT_1.def3 hf2.1.1.1.2).mp hx2
      obtain ⟨ih', hih'dom, hih'eq⟩ := (FUNCT_1.def3 hh'_of.1.1.2).mp hxh'
      have hx_f2 : x ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f2 := hi2eq ▸ th44 hf2 hi2dom
      have hih'_h : ih' +ᶜ FUNCT_3.one ∈ RELAT_1.dom h := by
        rw [← FINSEQ_1.def3 hh'_of.1, hh'_len] at hih'dom
        obtain ⟨hiN, h1i, hile⟩ := seg_mem_nat hih'dom
        rw [← FINSEQ_1.def3 hh_S.1.1]
        refine (FINSEQ_1.th1 (NAT_1.add_isNatural hiN one_isNat)).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hiN)) (realE (XREAL_0.add_isReal (nat_isReal hiN) one_isReal)) h1i (le_succ_nat hiN), ?_⟩
        have h'l := (XREAL_1.th6 (nat_isReal hiN) (XREAL_0.sub_isReal hlenhR one_isReal) one_isReal).mp hile
        rwa [← XCMPLX_1.th27 (realC hlenhR) (realC one_isReal)] at h'l
      have hxeq_h : x = FUNCT_1.apply h (ih' +ᶜ FUNCT_3.one) :=
        hih'eq.trans ((RFINSEQ.def1_pos hh_S.1.1 one_isNat h1lenh).2 ih' hih'dom)
      have hx_h : x ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h := hxeq_h ▸ th44 hh_S hih'_h
      have hx_p2 : x = p2 := (TARSKI.def1 p2 x).mp (hLf2_Lh ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hx_f2, hx_h⟩)
      have h1dom_h : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom h := by
        rw [← FINSEQ_1.def3 hh_S.1.1]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1lenh⟩
      have heq_idx : ih' +ᶜ FUNCT_3.one = FUNCT_3.one :=
        hh_S.2.1 (ih' +ᶜ FUNCT_3.one) FUNCT_3.one hih'_h h1dom_h (hxeq_h.symm.trans (hx_p2.trans hh_1.symm))
      rw [← FINSEQ_1.def3 hh'_of.1] at hih'dom
      obtain ⟨hiN, h1i, _⟩ := seg_mem_nat hih'dom
      have hi0 : ih' = (∅ : TarskiSet.{u}) :=
        XCMPLX_1.th2 (realC (nat_isReal hiN)) (realC zero_isReal) (realC one_isReal) (heq_idx.trans (zero_add_c one_isReal).symm)
      exact (zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 (hi0 ▸ h1i))).elim
    have hg2_11 : FUNCT_1.isOneToOne g2 :=
      concat_isOneToOne hf2.1.1 hh'_of.1 hf2.2.1 (drop_isOneToOne hh_S.1.1 one_isNat hh_S.2.1) hmiss_rng
    -- 2. len g2 ≥ 2
    have hg2_len2 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len g2 := by
      change CARD_1.num2 ≤ᵉ FINSEQ_1.len (f2 ^ᶠ h')
      rw [FINSEQ_1.th22 hf2.1.1 hh'_of.1]
      have h'le := (XREAL_1.th6 zero_isReal (nat_isReal (FINSEQ_1.len_isNatural hh'_of.1))
        (nat_isReal (FINSEQ_1.len_isNatural hf2.1.1))).mp (nat_zero_le (FINSEQ_1.len_isNatural hh'_of.1))
      rw [zero_add_c (nat_isReal (FINSEQ_1.len_isNatural hf2.1.1)),
          XCMPLX_0.add_comm (realC (nat_isReal (FINSEQ_1.len_isNatural hh'_of.1)))
            (realC (nat_isReal (FINSEQ_1.len_isNatural hf2.1.1)))] at h'le
      exact XXREAL_0.th2 (realE two_isReal) (realE (nat_isReal (FINSEQ_1.len_isNatural hf2.1.1)))
        (realE (XREAL_0.add_isReal (nat_isReal (FINSEQ_1.len_isNatural hf2.1.1)) (nat_isReal (FINSEQ_1.len_isNatural hh'_of.1))))
        hf2.2.2.1 h'le
    -- 3. unfolded
    have hlenf2N := FINSEQ_1.len_isNatural hf2.1.1
    have hlenf2R := nat_isReal hlenf2N
    have h1f2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f2 :=
      XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE hlenf2R) one_lt_two.1 hf2.2.2.1
    have hkN : ORDINAL1.isNatural (FINSEQ_1.len f2 -ᶜ FUNCT_3.one) := NAT_1.th21 one_isNat hlenf2N h1f2
    have hk1 : (FINSEQ_1.len f2 -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = FINSEQ_1.len f2 :=
      (XCMPLX_1.th27 (realC hlenf2R) (realC one_isReal)).symm
    have h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f2 -ᶜ FUNCT_3.one := by
      have h'1 := (XREAL_1.th9 two_isReal hlenf2R one_isReal).mp hf2.2.2.1
      have h2m1 : CARD_1.num2 -ᶜ FUNCT_3.one = FUNCT_3.one := by
        rw [← one_add_one, ← XCMPLX_1.th26 (realC one_isReal) (realC one_isReal)]
      rwa [h2m1] at h'1
    have hinter_f2_join : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f2 (FINSEQ_1.len f2 -ᶜ FUNCT_3.one) ∩
        TOPREAL1.LSeg2 (PARTFUN1.apply_at f2 (FINSEQ_1.len f2)) (PARTFUN1.apply_at h' FUNCT_3.one) =
        TARSKI.singleton (PARTFUN1.apply_at f2 (FINSEQ_1.len f2)) := by
      rw [hseg_join, ← h22]
      refine XBOOLE_0.def10.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
      · obtain ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
        rw [← hLf2_Lh]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨th17 hkN hx1, th17 one_isNat hx2⟩
      · rw [(TARSKI.def1 p2 x).mp hx]
        refine (XBOOLE_0.def4 _ _ _).mpr ⟨?_, ?_⟩
        · rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1k (by rw [hk1]; exact XXREAL_0.le_refl (realE hlenf2R)), hk1, ← h22]
          exact LSeg2_right (apply_at_mem_tr2 hf2.1 hkN h1k (by have h := le_succ_nat hkN; rwa [hk1] at h))
            (h22 ▸ apply_at_mem_tr2 hf2.1 hlenf2N h1f2 (XXREAL_0.le_refl (realE hlenf2R)))
        · rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural (XXREAL_0.le_refl (realE one_isReal))
              (by rw [one_add_one]; exact hh_S.2.2.1), one_add_one, hh_1]
          exact LSeg2_left (hh_1 ▸ apply_at_mem_tr2 hh_S.1 one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1lenh)
            (apply_at_mem_tr2 hh_S.1 two_isNat one_lt_two.1 hh_S.2.2.1)
    have hg2_unf : TOPREAL1.isUnfolded g2 := by
      by_cases hh'1 : FINSEQ_1.len h' = FUNCT_3.one
      · have hh'_eq : h' = FINSEQ_1.singletonSeq (PARTFUN1.apply_at h' FUNCT_3.one) :=
          FINSEQ_5.th14 hh'_of.1 hh'1
        change TOPREAL1.isUnfolded (f2 ^ᶠ h')
        rw [hh'_eq]
        exact th30 hf2.1 hkN (apply_at_mem_tr2 hh'_of one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1h')
          hf2.2.2.2.1 hk1 hinter_f2_join
      · have h2h' : CARD_1.num2 ≤ᵉ FINSEQ_1.len h' := by
          rw [← one_add_one]; exact nat_succ_le_of_lt one_isNat (FINSEQ_1.len_isNatural hh'_of.1) ⟨h1h', Ne.symm hh'1⟩
        have h3h : FUNCT_3.one +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len h := by
          rw [hh'_len] at h2h'
          have h'l := (XREAL_1.th6 two_isReal (XREAL_0.sub_isReal hlenhR one_isReal) one_isReal).mp h2h'
          rwa [← XCMPLX_1.th27 (realC hlenhR) (realC one_isReal),
               XCMPLX_0.add_comm (realC two_isReal) (realC one_isReal)] at h'l
        have hinter2 : TOPREAL1.LSeg2 (PARTFUN1.apply_at f2 (FINSEQ_1.len f2)) (PARTFUN1.apply_at h' FUNCT_3.one) ∩
            TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural h' FUNCT_3.one =
            TARSKI.singleton (PARTFUN1.apply_at h' FUNCT_3.one) := by
          rw [hseg_join, hh'_1, th4 hh_S.1.1 one_isNat one_isNat h1lenh (XXREAL_0.le_refl (realE one_isReal))]
          have hu := hh_S.2.2.2.1 FUNCT_3.one one_isNat (XXREAL_0.le_refl (realE one_isReal)) h3h
          rw [one_add_one] at hu ⊢ <;> assumption
        exact th31 hf2.1 hh'_of hkN hf2.2.2.2.1 (lm4 hh_S.1 one_isNat hh_S.2.2.2.1) hk1 hinter_f2_join hinter2
    -- 4. s.n.c. via th36
    have hg2_snc : TOPREAL1.isSNC g2 := by
      refine th36 hf2.1 hh'_of hf2.2.2.2.2.1 (lm8 hh_S.1 one_isNat hh_S.2.2.2.2.1) ?_ ?_ ?_
      · -- L~f2 misses L~h'
        rw [XBOOLE_0.def7]
        refine XBOOLE_0.def10.mpr ⟨fun x hx => ?_, fun x hx => absurd hx (not_mem_empty x)⟩
        obtain ⟨hx2, hxh'⟩ := (XBOOLE_0.def4 _ _ _).mp hx
        have hx_h : x ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h := by
          rw [hLh_decomp]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hxh')
        have hxp2 : x = p2 := (TARSKI.def1 p2 x).mp (hLf2_Lh ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hx2, hx_h⟩)
        rw [hxp2] at hxh' ⊢
        obtain ⟨j, hj, h1j, hj1, hp2j⟩ := th13 hxh'
        rw [th4 hh_S.1.1 hj one_isNat h1lenh h1j] at hp2j
        have hp2_seg1 : p2 ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural h FUNCT_3.one := by
          rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural (XXREAL_0.le_refl (realE one_isReal))
              (by rw [one_add_one]; exact hh_S.2.2.1), one_add_one, hh_1]
          exact LSeg2_left (hh_1 ▸ apply_at_mem_tr2 hh_S.1 one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1lenh)
            (apply_at_mem_tr2 hh_S.1 two_isNat one_lt_two.1 hh_S.2.2.1)
        by_cases hj_1 : j = FUNCT_3.one
        · subst hj_1
          have h3h : FUNCT_3.one +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len h := by
            rw [hh'_len] at hj1
            have h'l := (XREAL_1.th6 (XREAL_0.add_isReal one_isReal one_isReal) (XREAL_0.sub_isReal hlenhR one_isReal) one_isReal).mp hj1
            rwa [one_add_one, ← XCMPLX_1.th27 (realC hlenhR) (realC one_isReal),
                 XCMPLX_0.add_comm (realC two_isReal) (realC one_isReal)] at h'l
          have hunf1 := hh_S.2.2.2.1 FUNCT_3.one one_isNat (XXREAL_0.le_refl (realE one_isReal)) h3h
          have hp2_eq : p2 = PARTFUN1.apply_at h CARD_1.num2 := by
            rw [← one_add_one]
            exact (TARSKI.def1 _ _).mp (hunf1 ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hp2_seg1, hp2j⟩)
          have hd1 : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom h := by
            rw [← FINSEQ_1.def3 hh_S.1.1]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1lenh⟩
          have hd2 : CARD_1.num2 ∈ RELAT_1.dom h := by
            rw [← FINSEQ_1.def3 hh_S.1.1]; exact (FINSEQ_1.th1 two_isNat).mpr ⟨one_lt_two.1, hh_S.2.2.1⟩
          exact (one_lt_two.2 (hh_S.2.1 FUNCT_3.one CARD_1.num2 hd1 hd2 (hh_1.trans hp2_eq))).elim
        · have h2j : CARD_1.num2 ≤ᵉ j := by
            rw [← one_add_one]; exact nat_succ_le_of_lt one_isNat hj ⟨h1j, Ne.symm hj_1⟩
          have h2lt : FUNCT_3.one +ᶜ FUNCT_3.one <ᵉ FUNCT_3.one +ᶜ j := by
            rw [one_add_one]
            have hle := (XREAL_1.th6 two_isReal (nat_isReal hj) one_isReal).mp h2j
            rw [XCMPLX_0.add_comm (realC two_isReal) (realC one_isReal),
                XCMPLX_0.add_comm (realC (nat_isReal hj)) (realC one_isReal)] at hle
            have h2lt3 : CARD_1.num2 <ᵉ FUNCT_3.one +ᶜ CARD_1.num2 := by
              refine ⟨by rw [XCMPLX_0.add_comm (realC one_isReal) (realC two_isReal)]; exact le_succ_nat two_isNat, fun heq => ?_⟩
              have h01 : (∅ : TarskiSet.{u}) +ᶜ CARD_1.num2 = FUNCT_3.one +ᶜ CARD_1.num2 := by rw [zero_add_c two_isReal]; exact heq
              exact zero_lt_one.2 (XCMPLX_1.th2 (realC zero_isReal) (realC one_isReal) (realC two_isReal) h01)
            exact ⟨XXREAL_0.th2 (realE two_isReal) (realE (XREAL_0.add_isReal one_isReal two_isReal))
              (realE (XREAL_0.add_isReal one_isReal (nat_isReal hj))) h2lt3.1 hle,
              fun heq => h2lt3.2 (XXREAL_0.th1 (realE two_isReal) (realE (XREAL_0.add_isReal one_isReal two_isReal)) h2lt3.1 (heq ▸ hle))⟩
          have hmiss := hh_S.2.2.2.2.1 FUNCT_3.one (FUNCT_3.one +ᶜ j) one_isNat (NAT_1.add_isNatural one_isNat hj) h2lt
          rw [XBOOLE_0.def7] at hmiss
          exact hmiss ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hp2_seg1, hp2j⟩
      · -- ∀ i, 1 ≤ i ∧ i + 2 ≤ len f2 → LSeg(f2, i) misses LSeg(f2/.len f2, h'/.1)
        intro i hi h1i hi2
        rw [hseg_join, XBOOLE_0.def7]
        refine XBOOLE_0.def10.mpr ⟨fun x hx => ?_, fun x hx => absurd hx (not_mem_empty x)⟩
        obtain ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
        have hxp2 : x = p2 := (TARSKI.def1 p2 x).mp (hLf2_Lh ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨th17 hi hx1, th17 one_isNat hx2⟩)
        rw [hxp2] at hx1 ⊢
        have hp2_segk : p2 ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f2 (FINSEQ_1.len f2 -ᶜ FUNCT_3.one) := by
          rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1k (by rw [hk1]; exact XXREAL_0.le_refl (realE hlenf2R)), hk1, ← h22]
          exact LSeg2_right (apply_at_mem_tr2 hf2.1 hkN h1k (by have h := le_succ_nat hkN; rwa [hk1] at h))
            (h22 ▸ apply_at_mem_tr2 hf2.1 hlenf2N h1f2 (XXREAL_0.le_refl (realE hlenf2R)))
        have hi1_le_k : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f2 -ᶜ FUNCT_3.one := by
          have h'l := (XREAL_1.th9 (XREAL_0.add_isReal (nat_isReal hi) two_isReal) hlenf2R one_isReal).mp hi2
          have hsub : (i +ᶜ CARD_1.num2) -ᶜ FUNCT_3.one = i +ᶜ FUNCT_3.one := by
            rw [add_two_eq_add_one_add_one (nat_isReal hi),
                ← XCMPLX_1.th26 (realC (XREAL_0.add_isReal (nat_isReal hi) one_isReal)) (realC one_isReal)]
          rwa [hsub] at h'l
        by_cases hi1_eq : i +ᶜ FUNCT_3.one = FINSEQ_1.len f2 -ᶜ FUNCT_3.one
        · have hunf_i := hf2.2.2.2.1 i hi h1i hi2
          rw [hi1_eq] at hunf_i
          have hp2_eq : p2 = PARTFUN1.apply_at f2 (FINSEQ_1.len f2 -ᶜ FUNCT_3.one) :=
            (TARSKI.def1 _ _).mp (hunf_i ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hx1, hp2_segk⟩)
          have hdk : FINSEQ_1.len f2 -ᶜ FUNCT_3.one ∈ RELAT_1.dom f2 := by
            rw [← FINSEQ_1.def3 hf2.1.1]
            exact (FINSEQ_1.th1 hkN).mpr ⟨h1k, by have h := le_succ_nat hkN; rwa [hk1] at h⟩
          have hdl : FINSEQ_1.len f2 ∈ RELAT_1.dom f2 := by
            rw [← FINSEQ_1.def3 hf2.1.1]; exact (FINSEQ_1.th1 hlenf2N).mpr ⟨h1f2, XXREAL_0.le_refl (realE hlenf2R)⟩
          have heq_idx : FINSEQ_1.len f2 -ᶜ FUNCT_3.one = FINSEQ_1.len f2 :=
            hf2.2.1 _ _ hdk hdl (hp2_eq.symm.trans h22)
          have h01 : (∅ : TarskiSet.{u}) +ᶜ FINSEQ_1.len f2 = FUNCT_3.one +ᶜ FINSEQ_1.len f2 := by
            rw [zero_add_c hlenf2R, XCMPLX_0.add_comm (realC one_isReal) (realC hlenf2R)]
            calc FINSEQ_1.len f2 = (FINSEQ_1.len f2 -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := hk1.symm
              _ = FINSEQ_1.len f2 +ᶜ FUNCT_3.one := congrArg (fun z => z +ᶜ FUNCT_3.one) heq_idx
          exact (zero_lt_one.2 (XCMPLX_1.th2 (realC zero_isReal) (realC one_isReal) (realC hlenf2R) h01)).elim
        · have hmiss := hf2.2.2.2.2.1 i (FINSEQ_1.len f2 -ᶜ FUNCT_3.one) hi hkN ⟨hi1_le_k, hi1_eq⟩
          rw [XBOOLE_0.def7] at hmiss
          exact hmiss ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hx1, hp2_segk⟩
      · -- ∀ i, 2 ≤ i ∧ i + 1 ≤ len h' → LSeg(h', i) misses LSeg(f2/.len f2, h'/.1)
        intro i hi h2i _
        have h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i :=
          XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE (nat_isReal hi)) one_lt_two.1 h2i
        rw [hseg_join, th4 hh_S.1.1 hi one_isNat h1lenh h1i]
        have h2lt : FUNCT_3.one +ᶜ FUNCT_3.one <ᵉ FUNCT_3.one +ᶜ i := by
          rw [one_add_one]
          have hle := (XREAL_1.th6 two_isReal (nat_isReal hi) one_isReal).mp h2i
          rw [XCMPLX_0.add_comm (realC two_isReal) (realC one_isReal),
              XCMPLX_0.add_comm (realC (nat_isReal hi)) (realC one_isReal)] at hle
          have h2lt3 : CARD_1.num2 <ᵉ FUNCT_3.one +ᶜ CARD_1.num2 := by
            refine ⟨by rw [XCMPLX_0.add_comm (realC one_isReal) (realC two_isReal)]; exact le_succ_nat two_isNat, fun heq => ?_⟩
            have h01 : (∅ : TarskiSet.{u}) +ᶜ CARD_1.num2 = FUNCT_3.one +ᶜ CARD_1.num2 := by rw [zero_add_c two_isReal]; exact heq
            exact zero_lt_one.2 (XCMPLX_1.th2 (realC zero_isReal) (realC one_isReal) (realC two_isReal) h01)
          exact ⟨XXREAL_0.th2 (realE two_isReal) (realE (XREAL_0.add_isReal one_isReal two_isReal))
            (realE (XREAL_0.add_isReal one_isReal (nat_isReal hi))) h2lt3.1 hle,
            fun heq => h2lt3.2 (XXREAL_0.th1 (realE two_isReal) (realE (XREAL_0.add_isReal one_isReal two_isReal)) h2lt3.1 (heq ▸ hle))⟩
        have hm := hh_S.2.2.2.2.1 FUNCT_3.one (FUNCT_3.one +ᶜ i) one_isNat (NAT_1.add_isNatural one_isNat hi) h2lt
        rw [XBOOLE_0.def7] at hm ⊢; rw [XBOOLE_0.inter_comm]; exact hm
    -- 5. special via lm13
    have hg2_sp : TOPREAL1.isSpecial g2 := by
      refine lm13 hf2.1 hh'_of hf2.2.2.2.2.2 (lm11 hh_S.1 one_isNat hh_S.2.2.2.2.2) ?_
      rw [← h22, ← hh_1, hh'_1, ← one_add_one]
      exact hh_S.2.2.2.2.2 FUNCT_3.one one_isNat (XXREAL_0.le_refl (realE one_isReal)) (by rw [one_add_one]; exact hh_S.2.2.1)
    have hg2_S : isSSequenceInR2 g2 := ⟨hg2_of, hg2_11, hg2_len2, hg2_unf, hg2_snc, hg2_sp⟩
    have hg2_1 : p1 = PARTFUN1.apply_at g2 FUNCT_3.one := by
      change p1 = FUNCT_1.apply (f2 ^ᶠ h') FUNCT_3.one
      rw [FINSEQ_1.th64 hf2.1.1 hh'_of.1 one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1f2]
      exact h12
    have hg2_last : q = PARTFUN1.apply_at g2 (FINSEQ_1.len g2) := by
      change q = FUNCT_1.apply (f2 ^ᶠ h') (FINSEQ_1.len (f2 ^ᶠ h'))
      rw [FINSEQ_1.th22 hf2.1.1 hh'_of.1,
          FINSEQ_1.th65 hf2.1.1 hh'_of.1 (FINSEQ_1.len_isNatural hh'_of.1) h1h'
            (XXREAL_0.le_refl (realE (nat_isReal (FINSEQ_1.len_isNatural hh'_of.1))))]
      exact hh'_last.symm
    refine ⟨g1, g2, hg1_S, hg2_S, hg1_1, hg2_1, hg1_last, hg2_last, ?_, ?_⟩
    · rw [hLg2, XBOOLE_1.th23, hLg1_Lf2, hLg1_Lh]
      exact XBOOLE_0.def10.mpr ⟨fun x hx => by
        rcases (XBOOLE_0.def3 _ _ _).mp hx with h1 | h2
        · exact (TARSKI.def2 p1 q x).mpr (Or.inl ((TARSKI.def1 p1 x).mp h1))
        · exact (TARSKI.def2 p1 q x).mpr (Or.inr ((TARSKI.def1 q x).mp h2)),
        fun x hx => by
        rcases (TARSKI.def2 p1 q x).mp hx with h1 | h2
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((TARSKI.def1 p1 x).mpr h1))
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 q x).mpr h2))⟩
    · rw [hunion, th24 hf1.1.1 hqrng, hLg2, hLh]
      exact XBOOLE_0.def10.mpr ⟨fun x hx => by
        rcases (XBOOLE_0.def3 _ _ _).mp hx with h1 | h2
        · rcases (XBOOLE_0.def3 _ _ _).mp h1 with h1a | h1b
          · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl h1a)
          · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XBOOLE_0.def3 _ _ _).mpr (Or.inr h1b)))
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XBOOLE_0.def3 _ _ _).mpr (Or.inl h2))),
        fun x hx => by
        rcases (XBOOLE_0.def3 _ _ _).mp hx with h1 | h2
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def3 _ _ _).mpr (Or.inl h1)))
        · rcases (XBOOLE_0.def3 _ _ _).mp h2 with h2a | h2b
          · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr h2a)
          · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def3 _ _ _).mpr (Or.inr h2b)))⟩

/-- `SPPOL_2:51` (`Th51`): `p1, p2 split P ∧ q ∈ P ∧ q ≠ p1 → p1, q split P`. -/
theorem th51 {p1 p2 q P : TarskiSet.{u}}
    (h : splits p1 p2 P) (hq : q ∈ P) (hne : q ≠ p1) : splits p1 q P := by
  obtain ⟨_, f1, f2, hf1, hf2, h11, h12, h21, h22, hinter, hunion⟩ := h
  have hAux : ∀ f1 f2, isSSequenceInR2 f1 → isSSequenceInR2 f2 →
      p1 = PARTFUN1.apply_at f1 FUNCT_3.one → p1 = PARTFUN1.apply_at f2 FUNCT_3.one →
      p2 = PARTFUN1.apply_at f1 (FINSEQ_1.len f1) → p2 = PARTFUN1.apply_at f2 (FINSEQ_1.len f2) →
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f1 ∩
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f2 = TARSKI.upair p1 p2 →
      P = TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f1 ∪
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f2 →
      q ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f1 →
      splits p1 q P := by
    intro a1 a2 ha1 ha2 ha11 ha12 ha21 ha22 hia hua hqa1
    by_cases hqr : q ∈ RELAT_1.rng a1
    · exact ⟨hne.symm, lm16 ha1 ha2 ha11 ha12 ha21 ha22 hia hua hne hqr⟩
    · obtain ⟨i, hi, h1i, hi1, hqseg⟩ := th13 hqa1
      have hlenN := FINSEQ_1.len_isNatural ha1.1.1
      have hile : i ≤ᵉ FINSEQ_1.len a1 :=
        XXREAL_0.th2 (realE (nat_isReal hi)) (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
          (realE (nat_isReal hlenN)) (le_succ_nat hi) hi1
      have hq_car : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := TOPREAL1.LSegSeq_subset EUCLID.two_isNatural q hqseg
      let b1 := FINSEQ_5.Ins a1 i q
      have hb1_of : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier b1 :=
        concat_isFinSequenceOf (concat_isFinSequenceOf (FINSEQ_1.cut_isFinSequenceOf ha1.1 hi)
          (singleton_isFinSequenceOf hq_car)) (RFINSEQ.drop_isFinSequenceOf ha1.1 hi)
      have hb1_S : isSSequenceInR2 b1 := ⟨hb1_of, th48 ha1 hi hqseg hqr⟩
      have hb1_L : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural b1 =
          TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural a1 := (th25 ha1.1 hi hqseg).symm
      have hb1_1 : p1 = PARTFUN1.apply_at b1 FUNCT_3.one := by
        have h1d : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom (FINSEQ_1.cut a1 i) := by
          rw [← FINSEQ_1.def3 (FINSEQ_1.cut_isFinSequence ha1.1.1 hi), FINSEQ_1.th59 ha1.1.1 hi hile]
          exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1i⟩
        have h := FINSEQ_5.th72 ha1.1.1 hi (i := FUNCT_3.one) (p := q) h1d
        exact ha11.trans h.symm
      have hb1_last : p2 = PARTFUN1.apply_at b1 (FINSEQ_1.len b1) := by
        have h := FINSEQ_5.th74 ha1.1.1 hi (i := FINSEQ_1.len a1) (p := q) hlenN hi1 (XXREAL_0.le_refl (realE (nat_isReal hlenN)))
        rw [FINSEQ_5.th69 ha1.1.1 hi]; exact ha21.trans h.symm
      have hq_rng_b1 : q ∈ RELAT_1.rng b1 := by
        rw [FINSEQ_5.th70 ha1.1.1 hi]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((TARSKI.def1 q q).mpr rfl))
      exact ⟨hne.symm, lm16 hb1_S ha2 hb1_1 ha12 hb1_last ha22 (by rw [hb1_L]; exact hia) (by rw [hb1_L]; exact hua) hne hq_rng_b1⟩
  rw [hunion] at hq
  rcases (XBOOLE_0.def3 _ _ _).mp hq with hq1 | hq2
  · exact hAux f1 f2 hf1 hf2 h11 h12 h21 h22 hinter hunion hq1
  · exact hAux f2 f1 hf2 hf1 h12 h11 h22 h21 (by rw [XBOOLE_0.inter_comm]; exact hinter) (by rw [XBOOLE_0.union_comm]; exact hunion) hq2

/-- `SPPOL_2:52` (`Th52`): `p1, p2 split P ∧ q ∈ P ∧ q ≠ p2 → q, p2 split P`. -/
theorem th52 {p1 p2 q P : TarskiSet.{u}}
    (h : splits p1 p2 P) (hq : q ∈ P) (hne : q ≠ p2) : splits q p2 P :=
  th50 (th51 (th50 h) hq hne)

/-- `SPPOL_2:53` (`Th53`): `p1, p2 split P ∧ q1 ∈ P ∧ q2 ∈ P ∧ q1 ≠ q2 → q1, q2 split P`. -/
theorem th53 {p1 p2 q1 q2 P : TarskiSet.{u}}
    (h : splits p1 p2 P) (hq1 : q1 ∈ P) (hq2 : q2 ∈ P) (hne : q1 ≠ q2) :
    splits q1 q2 P := by
  by_cases h12 : q1 = p2
  · subst h12; exact th51 (th50 h) hq2 hne.symm
  · exact th51 (th52 h hq1 h12) hq2 hne.symm

/-- `SPPOL_2:def 2` (`Def2` compatibility): `P is being_special_polygon ↔ ∃ p1 p2, p1, p2 split P`. -/
theorem isBeingSpecialPolygon_iff_exists_splits {P : TarskiSet.{u}} :
    TOPREAL4.isBeingSpecialPolygon P ↔ ∃ p1 p2, splits p1 p2 P := by
  constructor
  · rintro ⟨p1, p2, P1, P2, _, _, _, _, hne, _, _, ⟨f1, hf1, hS1, hP1, h11, h21⟩, ⟨f2, hf2, hS2, hP2, h12, h22⟩, hinter, hunion⟩
    exact ⟨p1, p2, hne, f1, f2, ⟨hf1, hS1⟩, ⟨hf2, hS2⟩, h11, h12, h21, h22, hP1 ▸ hP2 ▸ hinter, hP1 ▸ hP2 ▸ hunion⟩
  · rintro ⟨p1, p2, hne, f1, f2, hf1, hf2, h11, h12, h21, h22, hinter, hunion⟩
    have h1d : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f1 := by
      rw [← FINSEQ_1.def3 hf1.1.1]
      exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal),
        XXREAL_0.th2 (realE one_isReal) (realE two_isReal)
          (realE (nat_isReal (FINSEQ_1.len_isNatural hf1.1.1))) one_lt_two.1 hf1.2.2.1⟩
    have hld : FINSEQ_1.len f1 ∈ RELAT_1.dom f1 := by
      rw [← FINSEQ_1.def3 hf1.1.1]
      exact (FINSEQ_1.th1 (FINSEQ_1.len_isNatural hf1.1.1)).mpr
        ⟨XXREAL_0.th2 (realE one_isReal) (realE two_isReal)
          (realE (nat_isReal (FINSEQ_1.len_isNatural hf1.1.1))) one_lt_two.1 hf1.2.2.1,
         XXREAL_0.le_refl (realE (nat_isReal (FINSEQ_1.len_isNatural hf1.1.1)))⟩
    have hp1_f1 : p1 ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f1 := h11 ▸ th44 hf1 h1d
    have hp2_f1 : p2 ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f1 := h21 ▸ th44 hf1 hld
    exact ⟨p1, p2, TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f1,
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f2,
      TOPREAL1.L_tilde_subset EUCLID.two_isNatural p1 hp1_f1,
      TOPREAL1.L_tilde_subset EUCLID.two_isNatural p2 hp2_f1,
      TOPREAL1.L_tilde_subset EUCLID.two_isNatural,
      TOPREAL1.L_tilde_subset EUCLID.two_isNatural,
      hne,
      hunion ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inl hp1_f1),
      hunion ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inl hp2_f1),
      ⟨f1, hf1.1, hf1.2, rfl, h11, h21⟩,
      ⟨f2, hf2.1, hf2.2, rfl, h12, h22⟩,
      hinter, hunion⟩

/-- `SPPOL_2:Lm17`: every special polygon has two distinct points. -/
theorem lm17 {P : TarskiSet.{u}} (hP : TOPREAL4.isBeingSpecialPolygon P) :
    ∃ p1 p2, p1 ≠ p2 ∧ p1 ∈ P ∧ p2 ∈ P := by
  obtain ⟨p1, p2, _, _, _, _, _, _, hne, hp1, hp2, _⟩ := hP
  exact ⟨p1, p2, hne, hp1, hp2⟩


/-! ## Section 6: Rectangles, Compactness, and Arbitrary Splitting (`Th54`–`Th59`) -/

/-- `SPPOL_2:def 3` (`[.r1, r2, r1', r2'.]`): axis-aligned rectangle boundary in `TOP-REAL 2`. -/
noncomputable def rect (r1 r2 r1' r2' : TarskiSet.{u}) : TarskiSet.{u} :=
  (TOPREAL1.LSeg2 (EUCLID.point2 r1 r1') (EUCLID.point2 r1 r2') ∪
    TOPREAL1.LSeg2 (EUCLID.point2 r1 r2') (EUCLID.point2 r2 r2')) ∪
  (TOPREAL1.LSeg2 (EUCLID.point2 r2 r2') (EUCLID.point2 r2 r1') ∪
    TOPREAL1.LSeg2 (EUCLID.point2 r2 r1') (EUCLID.point2 r1 r1'))

theorem rect_subset (r1 r2 r1' r2' : TarskiSet.{u}) :
    rect r1 r2 r1' r2' ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier := by
  intro x hx
  rcases (XBOOLE_0.def3 _ _ _).mp hx with h1 | h2
  · rcases (XBOOLE_0.def3 _ _ _).mp h1 with h | h <;> exact RLTOPSP1.LSeg_sub _ _ _ x h
  · rcases (XBOOLE_0.def3 _ _ _).mp h2 with h | h <;> exact RLTOPSP1.LSeg_sub _ _ _ x h

/-- `SPPOL_2` cluster registration: `LSeg(p1, p2)` is compact in `TOP-REAL n`. -/
theorem LSeg_isCompact {n p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier) :
    COMPTS_1.isCompactSubset (EUCLID.TOP_REAL n hn).toTopStruct (TOPREAL1.LSegN n hn p1 p2) :=
  SPPOL_1.LSeg_isCompact hn hp1 hp2

/-- `SPPOL_2` cluster registration: `[.r1, r2, r1', r2'.]` is non-empty and compact. -/
theorem rect_nonempty {r1 r2 r1' r2' : TarskiSet.{u}}
    (hr1 : XREAL_0.isReal r1) (hr1' : XREAL_0.isReal r1') (hr2' : XREAL_0.isReal r2') :
    rect r1 r2 r1' r2' ≠ (∅ : TarskiSet.{u}) := fun h0 => by
  have hp : EUCLID.point2 r1 r1' ∈ rect r1 r2 r1' r2' :=
    (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def3 _ _ _).mpr (Or.inl
      (LSeg2_left (EUCLID.point2_mem_TOP_REAL_2 hr1 hr1') (EUCLID.point2_mem_TOP_REAL_2 hr1 hr2')))))
  rw [h0] at hp
  exact not_mem_empty _ hp

theorem rect_isCompact {r1 r2 r1' r2' : TarskiSet.{u}}
    (hr1 : XREAL_0.isReal r1) (hr2 : XREAL_0.isReal r2)
    (hr1' : XREAL_0.isReal r1') (hr2' : XREAL_0.isReal r2') :
    COMPTS_1.isCompactSubset TOPREAL1.TOP_REAL_2.{u}.toTopStruct (rect r1 r2 r1' r2') := by
  have p11 := EUCLID.point2_mem_TOP_REAL_2 hr1 hr1'
  have p12 := EUCLID.point2_mem_TOP_REAL_2 hr1 hr2'
  have p22 := EUCLID.point2_mem_TOP_REAL_2 hr2 hr2'
  have p21 := EUCLID.point2_mem_TOP_REAL_2 hr2 hr1'
  exact COMPTS_1.th10
    (COMPTS_1.th10 (LSeg_isCompact EUCLID.two_isNatural p11 p12) (LSeg_isCompact EUCLID.two_isNatural p12 p22))
    (COMPTS_1.th10 (LSeg_isCompact EUCLID.two_isNatural p22 p21) (LSeg_isCompact EUCLID.two_isNatural p21 p11))

/-- `SPPOL_2:54` (unnamed): coordinate characterization of `[.r1, r2, r1', r2'.]` for `r1 ≤ r2 ∧ r1' ≤ r2'`. -/
theorem th54 {r1 r2 r1' r2' : TarskiSet.{u}}
    (hr1 : XREAL_0.isReal r1) (hr2 : XREAL_0.isReal r2)
    (hr1' : XREAL_0.isReal r1') (hr2' : XREAL_0.isReal r2')
    (h12 : r1 ≤ᵉ r2) (h12' : r1' ≤ᵉ r2') :
    rect r1 r2 r1' r2' = AXIOMS.sep TOPREAL1.TOP_REAL_2.{u}.carrier (fun p =>
      (EUCLID.coord1 p = r1 ∧ EUCLID.coord2 p ≤ᵉ r2' ∧ r1' ≤ᵉ EUCLID.coord2 p) ∨
      (EUCLID.coord1 p ≤ᵉ r2 ∧ r1 ≤ᵉ EUCLID.coord1 p ∧ EUCLID.coord2 p = r2') ∨
      (EUCLID.coord1 p ≤ᵉ r2 ∧ r1 ≤ᵉ EUCLID.coord1 p ∧ EUCLID.coord2 p = r1') ∨
      (EUCLID.coord1 p = r2 ∧ EUCLID.coord2 p ≤ᵉ r2' ∧ r1' ≤ᵉ EUCLID.coord2 p)) := by
  have p11 := EUCLID.point2_mem_TOP_REAL_2 hr1 hr1'
  have p12 := EUCLID.point2_mem_TOP_REAL_2 hr1 hr2'
  have p22 := EUCLID.point2_mem_TOP_REAL_2 hr2 hr2'
  have p21 := EUCLID.point2_mem_TOP_REAL_2 hr2 hr1'
  have hs1 := (TOPREAL3.th9 hr1 hr1' hr2' h12').symm
  have hs2 := (TOPREAL3.th10 hr2' hr1 hr2 h12).symm
  have hs3 : TOPREAL1.LSeg2 (EUCLID.point2 r2 r2') (EUCLID.point2 r2 r1') =
      AXIOMS.sep TOPREAL1.TOP_REAL_2.{u}.carrier
        (fun p => EUCLID.coord1 p = r2 ∧ r1' ≤ᵉ EUCLID.coord2 p ∧ EUCLID.coord2 p ≤ᵉ r2') := by
    rw [LSeg2_symm p22 p21]; exact (TOPREAL3.th9 hr2 hr1' hr2' h12').symm
  have hs4 : TOPREAL1.LSeg2 (EUCLID.point2 r2 r1') (EUCLID.point2 r1 r1') =
      AXIOMS.sep TOPREAL1.TOP_REAL_2.{u}.carrier
        (fun p => EUCLID.coord2 p = r1' ∧ r1 ≤ᵉ EUCLID.coord1 p ∧ EUCLID.coord1 p ≤ᵉ r2) := by
    rw [LSeg2_symm p21 p11]; exact (TOPREAL3.th10 hr1' hr1 hr2 h12).symm
  unfold rect
  rw [hs1, hs2, hs3, hs4]
  refine XBOOLE_0.def10.mpr ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rcases (XBOOLE_0.def3 _ _ _).mp hp with hA | hB
    · rcases (XBOOLE_0.def3 _ _ _).mp hA with h1 | h2
      · obtain ⟨hTR, hc1, hge, hle⟩ := (AXIOMS.sep_iff _ _ _).mp h1
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨hTR, Or.inl ⟨hc1, hle, hge⟩⟩
      · obtain ⟨hTR, hc2, hge, hle⟩ := (AXIOMS.sep_iff _ _ _).mp h2
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨hTR, Or.inr (Or.inl ⟨hle, hge, hc2⟩)⟩
    · rcases (XBOOLE_0.def3 _ _ _).mp hB with h3 | h4
      · obtain ⟨hTR, hc1, hge, hle⟩ := (AXIOMS.sep_iff _ _ _).mp h3
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨hTR, Or.inr (Or.inr (Or.inr ⟨hc1, hle, hge⟩))⟩
      · obtain ⟨hTR, hc2, hge, hle⟩ := (AXIOMS.sep_iff _ _ _).mp h4
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨hTR, Or.inr (Or.inr (Or.inl ⟨hle, hge, hc2⟩))⟩
  · obtain ⟨hTR, h1 | h2 | h3 | h4⟩ := (AXIOMS.sep_iff _ _ _).mp hp
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def3 _ _ _).mpr (Or.inl
        ((AXIOMS.sep_iff _ _ _).mpr ⟨hTR, h1.1, h1.2.2, h1.2.1⟩))))
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def3 _ _ _).mpr (Or.inr
        ((AXIOMS.sep_iff _ _ _).mpr ⟨hTR, h2.2.2, h2.2.1, h2.1⟩))))
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XBOOLE_0.def3 _ _ _).mpr (Or.inr
        ((AXIOMS.sep_iff _ _ _).mpr ⟨hTR, h3.2.2, h3.2.1, h3.1⟩))))
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XBOOLE_0.def3 _ _ _).mpr (Or.inl
        ((AXIOMS.sep_iff _ _ _).mpr ⟨hTR, h4.1, h4.2.2, h4.2.1⟩))))

/-- `SPPOL_2:55` (`Th55`): `r1 ≠ r2 ∧ r1' ≠ r2' → [.r1, r2, r1', r2'.] is special_polygonal`. -/
theorem th55 {r1 r2 r1' r2' : TarskiSet.{u}}
    (hr1 : XREAL_0.isReal r1) (hr2 : XREAL_0.isReal r2)
    (hr1' : XREAL_0.isReal r1') (hr2' : XREAL_0.isReal r2')
    (h12 : r1 ≠ r2) (h12' : r1' ≠ r2') :
    TOPREAL4.isBeingSpecialPolygon (rect r1 r2 r1' r2') := by
  let a := EUCLID.point2 r1 r1'
  let b := EUCLID.point2 r1 r2'
  let c := EUCLID.point2 r2 r2'
  let d := EUCLID.point2 r2 r1'
  have ha := EUCLID.point2_mem_TOP_REAL_2 hr1 hr1'
  have hb := EUCLID.point2_mem_TOP_REAL_2 hr1 hr2'
  have hc := EUCLID.point2_mem_TOP_REAL_2 hr2 hr2'
  have hd := EUCLID.point2_mem_TOP_REAL_2 hr2 hr1'
  have hab : a ≠ b := fun h => h12' (th1 h).2
  have hbc : b ≠ c := fun h => h12 (th1 h).1
  have hac : a ≠ c := fun h => h12 (th1 h).1
  have had : a ≠ d := fun h => h12 (th1 h).1
  have hdc : d ≠ c := fun h => h12' (th1 h).2
  -- Two 3-point S-Sequences: f1 = <*a, b*> ^ <*c*>, f2 = <*a, d*> ^ <*c*>
  let f1 := FINSEQ_1.pairSeq a b ^ᶠ FINSEQ_1.singletonSeq c
  let f2 := FINSEQ_1.pairSeq a d ^ᶠ FINSEQ_1.singletonSeq c
  have hf1_of : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f1 :=
    concat_isFinSequenceOf (pairSeq_isFinSequenceOf ha hb) (singleton_isFinSequenceOf hc)
  have hf2_of : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f2 :=
    concat_isFinSequenceOf (pairSeq_isFinSequenceOf ha hd) (singleton_isFinSequenceOf hc)
  have hf1_len : FINSEQ_1.len f1 = CARD_1.num2 +ᶜ FUNCT_3.one := by
    change FINSEQ_1.len (FINSEQ_1.pairSeq a b ^ᶠ FINSEQ_1.singletonSeq c) = _
    rw [FINSEQ_1.th22 (FINSEQ_1.pairSeq_isFinSequence a b) (FINSEQ_1.singletonSeq_isFinSequence c),
        pairSeq_len a b, singleton_len c]
  have hf2_len : FINSEQ_1.len f2 = CARD_1.num2 +ᶜ FUNCT_3.one := by
    change FINSEQ_1.len (FINSEQ_1.pairSeq a d ^ᶠ FINSEQ_1.singletonSeq c) = _
    rw [FINSEQ_1.th22 (FINSEQ_1.pairSeq_isFinSequence a d) (FINSEQ_1.singletonSeq_isFinSequence c),
        pairSeq_len a d, singleton_len c]
  have hL_f1 : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f1 =
      TOPREAL1.LSeg2 a b ∪ TOPREAL1.LSeg2 b c := by
    change TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.pairSeq a b ^ᶠ FINSEQ_1.singletonSeq c) = _
    have hne : FINSEQ_1.pairSeq a b ≠ (∅ : TarskiSet.{u}) := fun h0 => by
      have h := pairSeq_len a b; rw [h0, FINSEQ_1.len_empty] at h; exact zero_lt_two.2 h
    rw [th19 (FINSEQ_1.pairSeq_isFinSequence a b) hne, th21 ha, pairSeq_len a b, pairSeq_apply_two a b]
  have hL_f2 : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f2 =
      TOPREAL1.LSeg2 a d ∪ TOPREAL1.LSeg2 d c := by
    change TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.pairSeq a d ^ᶠ FINSEQ_1.singletonSeq c) = _
    have hne : FINSEQ_1.pairSeq a d ≠ (∅ : TarskiSet.{u}) := fun h0 => by
      have h := pairSeq_len a d; rw [h0, FINSEQ_1.len_empty] at h; exact zero_lt_two.2 h
    rw [th19 (FINSEQ_1.pairSeq_isFinSequence a d) hne, th21 ha, pairSeq_len a d, pairSeq_apply_two a d]
  -- Segment intersections via TOPREAL3.th11 / th12
  have hseg_ab_bc : TOPREAL1.LSeg2 a b ∩ TOPREAL1.LSeg2 b c = TARSKI.singleton b := by
    refine XBOOLE_0.def10.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
      have hc1 : EUCLID.coord1 x = r1 := TOPREAL3.th11 hr1 hr1' hr2' h1
      have hc2 : EUCLID.coord2 x = r2' := TOPREAL3.th12 hr2' hr1 hr2 h2
      have hxeq : x = b := by
        rw [EUCLID.th53 (RLTOPSP1.LSeg_sub _ _ _ x h1), hc1, hc2]
      exact (TARSKI.def1 b x).mpr hxeq
    · rw [(TARSKI.def1 b x).mp hx]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨LSeg2_right ha hb, LSeg2_left hb hc⟩
  have hseg_ad_dc : TOPREAL1.LSeg2 a d ∩ TOPREAL1.LSeg2 d c = TARSKI.singleton d := by
    refine XBOOLE_0.def10.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
      have hc2 : EUCLID.coord2 x = r1' := TOPREAL3.th12 hr1' hr1 hr2 h1
      have hc1 : EUCLID.coord1 x = r2 := TOPREAL3.th11 hr2 hr1' hr2' h2
      have hxeq : x = d := by
        rw [EUCLID.th53 (RLTOPSP1.LSeg_sub _ _ _ x h1), hc1, hc2]
      exact (TARSKI.def1 d x).mpr hxeq
    · rw [(TARSKI.def1 d x).mp hx]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨LSeg2_right ha hd, LSeg2_left hd hc⟩
  have hS_helper : ∀ u v w : TarskiSet.{u},
      u ∈ TOPREAL1.TOP_REAL_2.{u}.carrier → v ∈ TOPREAL1.TOP_REAL_2.{u}.carrier → w ∈ TOPREAL1.TOP_REAL_2.{u}.carrier →
      u ≠ v → v ≠ w → u ≠ w →
      (EUCLID.coord1 u = EUCLID.coord1 v ∨ EUCLID.coord2 u = EUCLID.coord2 v) →
      (EUCLID.coord1 v = EUCLID.coord1 w ∨ EUCLID.coord2 v = EUCLID.coord2 w) →
      TOPREAL1.LSeg2 u v ∩ TOPREAL1.LSeg2 v w = TARSKI.singleton v →
      isSSequenceInR2 (FINSEQ_1.pairSeq u v ^ᶠ FINSEQ_1.singletonSeq w) := by
    intro u v w hu hv hw huv hvw huw hal1 hal2 hcap
    have hof := concat_isFinSequenceOf (pairSeq_isFinSequenceOf hu hv) (singleton_isFinSequenceOf hw)
    have hlen : FINSEQ_1.len (FINSEQ_1.pairSeq u v ^ᶠ FINSEQ_1.singletonSeq w) = CARD_1.num2 +ᶜ FUNCT_3.one := by
      rw [FINSEQ_1.th22 (FINSEQ_1.pairSeq_isFinSequence u v) (FINSEQ_1.singletonSeq_isFinSequence w),
          pairSeq_len u v, singleton_len w]
    refine ⟨hof, ?_, by rw [hlen]; exact le_succ_nat two_isNat, ?_, ?_, ?_⟩
    · -- one-to-one
      refine concat_isOneToOne (FINSEQ_1.pairSeq_isFinSequence u v) (FINSEQ_1.singletonSeq_isFinSequence w)
        (pairSeq_isOneToOne huv) ?_ ?_
      · intro x1 x2 hx1 hx2 _
        rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence w)).mp rfl).1, FINSEQ_1.th2.1] at hx1 hx2
        exact ((TARSKI.def1 _ _).mp hx1).trans ((TARSKI.def1 _ _).mp hx2).symm
      · rw [XBOOLE_0.def7]
        refine XBOOLE_0.def10.mpr ⟨fun x hx => ?_, fun x hx => absurd hx (not_mem_empty x)⟩
        obtain ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
        rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence w)).mp rfl).2] at hx2
        have hxw : x = w := (TARSKI.def1 w x).mp hx2
        obtain ⟨i, hid, hieq⟩ := (FUNCT_1.def3 (FINSEQ_1.pairSeq_isFinSequence u v).1.2).mp hx1
        rw [← FINSEQ_1.def3 (FINSEQ_1.pairSeq_isFinSequence u v), pairSeq_len u v] at hid
        obtain ⟨hiN, h1i, hi2⟩ := seg_mem_nat hid
        rcases nat_cases_1_2 hiN h1i hi2 with rfl | rfl
        · change x = PARTFUN1.apply_at _ _ at hieq
          rw [pairSeq_apply_one] at hieq; exact absurd (hieq.symm.trans hxw) huw
        · change x = PARTFUN1.apply_at _ _ at hieq
          rw [pairSeq_apply_two] at hieq; exact absurd (hieq.symm.trans hxw) hvw
    · -- unfolded via th30
      refine th30 (pairSeq_isFinSequenceOf hu hv) one_isNat hw (lm2 hu hv)
        (by rw [pairSeq_len u v, one_add_one]) ?_
      rw [pairSeq_len u v, pairSeq_apply_two u v,
          TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural (XXREAL_0.le_refl (realE one_isReal))
            (by rw [pairSeq_len u v, one_add_one]; exact XXREAL_0.le_refl (realE two_isReal)),
          one_add_one, pairSeq_apply_one, pairSeq_apply_two]
      exact hcap
    · -- s.n.c.: len = 3, so no i, j with 1 ≤ i, i + 1 < j, j + 1 ≤ 3
      intro i j hi hj hij
      by_cases hbi : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.pairSeq u v ^ᶠ FINSEQ_1.singletonSeq w)
      · by_cases hbj : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j ∧ j +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.pairSeq u v ^ᶠ FINSEQ_1.singletonSeq w)
        · exfalso
          rw [hlen] at hbj
          have h2le : CARD_1.num2 ≤ᵉ i +ᶜ FUNCT_3.one := by
            rw [← one_add_one]; exact (XREAL_1.th6 one_isReal (nat_isReal hi) one_isReal).mp hbi.1
          have h2ltj : CARD_1.num2 <ᵉ j :=
            ⟨XXREAL_0.th2 (realE two_isReal) (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
              (realE (nat_isReal hj)) h2le hij.1,
             fun heq => hij.2 (XXREAL_0.th1 (realE (nat_isReal (NAT_1.add_isNatural hi one_isNat)))
              (realE (nat_isReal hj)) hij.1 (heq ▸ h2le))⟩
          have h3j : CARD_1.num2 +ᶜ FUNCT_3.one ≤ᵉ j := nat_succ_le_of_lt two_isNat hj h2ltj
          have h4le3 : (CARD_1.num2 +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one ≤ᵉ CARD_1.num2 +ᶜ FUNCT_3.one :=
            XXREAL_0.th2 (realE (XREAL_0.add_isReal (XREAL_0.add_isReal two_isReal one_isReal) one_isReal))
              (realE (XREAL_0.add_isReal (nat_isReal hj) one_isReal)) (realE (XREAL_0.add_isReal two_isReal one_isReal))
              ((XREAL_1.th6 (XREAL_0.add_isReal two_isReal one_isReal) (nat_isReal hj) one_isReal).mp h3j) hbj.2
          have h10 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (∅ : TarskiSet.{u}) := by
            have h' := (XREAL_1.th9 (XREAL_0.add_isReal (XREAL_0.add_isReal two_isReal one_isReal) one_isReal)
              (XREAL_0.add_isReal two_isReal one_isReal) (XREAL_0.add_isReal two_isReal one_isReal)).mp h4le3
            rwa [XCMPLX_0.add_comm (realC (XREAL_0.add_isReal two_isReal one_isReal)) (realC one_isReal),
                 ← XCMPLX_1.th26 (realC one_isReal) (realC (XREAL_0.add_isReal two_isReal one_isReal)),
                 XCMPLX_1.th14 (realC (XREAL_0.add_isReal two_isReal one_isReal))] at h'
          exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 h10)
        · rw [LSegSeq_empty_or_bounds hbj]; exact misses_empty_right _
      · rw [LSegSeq_empty_or_bounds hbi]; exact misses_empty_left _
    · -- special via lm13
      refine lm13 (pairSeq_isFinSequenceOf hu hv) (singleton_isFinSequenceOf hw) (th38 hal1) (singleton_isSpecial w) ?_
      rw [pairSeq_len u v, pairSeq_apply_two u v, singleton_apply_one w]; exact hal2
  have hf1_S : isSSequenceInR2 f1 :=
    hS_helper a b c ha hb hc hab hbc hac
      (Or.inl (by rw [(EUCLID.th52 r1 r1').1, (EUCLID.th52 r1 r2').1]))
      (Or.inr (by rw [(EUCLID.th52 r1 r2').2, (EUCLID.th52 r2 r2').2]))
      hseg_ab_bc
  have hf2_S : isSSequenceInR2 f2 :=
    hS_helper a d c ha hd hc had hdc hac
      (Or.inr (by rw [(EUCLID.th52 r1 r1').2, (EUCLID.th52 r2 r1').2]))
      (Or.inl (by rw [(EUCLID.th52 r2 r1').1, (EUCLID.th52 r2 r2').1]))
      hseg_ad_dc
  -- Now show splits a c (rect r1 r2 r1' r2')
  rw [isBeingSpecialPolygon_iff_exists_splits]
  refine ⟨a, c, hac, f1, f2, hf1_S, hf2_S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change a = FUNCT_1.apply (FINSEQ_1.pairSeq a b ^ᶠ FINSEQ_1.singletonSeq c) FUNCT_3.one
    rw [FINSEQ_1.th64 (FINSEQ_1.pairSeq_isFinSequence a b) (FINSEQ_1.singletonSeq_isFinSequence c)
      one_isNat (XXREAL_0.le_refl (realE one_isReal)) (by rw [pairSeq_len a b]; exact one_lt_two.1)]
    exact (pairSeq_apply_one a b).symm
  · change a = FUNCT_1.apply (FINSEQ_1.pairSeq a d ^ᶠ FINSEQ_1.singletonSeq c) FUNCT_3.one
    rw [FINSEQ_1.th64 (FINSEQ_1.pairSeq_isFinSequence a d) (FINSEQ_1.singletonSeq_isFinSequence c)
      one_isNat (XXREAL_0.le_refl (realE one_isReal)) (by rw [pairSeq_len a d]; exact one_lt_two.1)]
    exact (pairSeq_apply_one a d).symm
  · change c = FUNCT_1.apply (FINSEQ_1.pairSeq a b ^ᶠ FINSEQ_1.singletonSeq c) (FINSEQ_1.len _)
    rw [FINSEQ_1.th22 (FINSEQ_1.pairSeq_isFinSequence a b) (FINSEQ_1.singletonSeq_isFinSequence c), singleton_len c,
        FINSEQ_1.th65 (FINSEQ_1.pairSeq_isFinSequence a b) (FINSEQ_1.singletonSeq_isFinSequence c)
          one_isNat (XXREAL_0.le_refl (realE one_isReal)) (by rw [singleton_len c]; exact XXREAL_0.le_refl (realE one_isReal))]
    exact (singleton_apply_one c).symm
  · change c = FUNCT_1.apply (FINSEQ_1.pairSeq a d ^ᶠ FINSEQ_1.singletonSeq c) (FINSEQ_1.len _)
    rw [FINSEQ_1.th22 (FINSEQ_1.pairSeq_isFinSequence a d) (FINSEQ_1.singletonSeq_isFinSequence c), singleton_len c,
        FINSEQ_1.th65 (FINSEQ_1.pairSeq_isFinSequence a d) (FINSEQ_1.singletonSeq_isFinSequence c)
          one_isNat (XXREAL_0.le_refl (realE one_isReal)) (by rw [singleton_len c]; exact XXREAL_0.le_refl (realE one_isReal))]
    exact (singleton_apply_one c).symm
  · rw [hL_f1, hL_f2]
    refine XBOOLE_0.def10.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
      rcases (XBOOLE_0.def3 _ _ _).mp hx1 with hab' | hbc' <;>
      rcases (XBOOLE_0.def3 _ _ _).mp hx2 with had' | hdc'
      · have hc1 := TOPREAL3.th11 hr1 hr1' hr2' hab'
        have hc2 := TOPREAL3.th12 hr1' hr1 hr2 had'
        exact (TARSKI.def2 a c x).mpr (Or.inl (by rw [EUCLID.th53 (RLTOPSP1.LSeg_sub _ _ _ x hab'), hc1, hc2]))
      · exact absurd ((TOPREAL3.th11 hr1 hr1' hr2' hab').symm.trans (TOPREAL3.th11 hr2 hr1' hr2' hdc')) h12
      · exact absurd ((TOPREAL3.th12 hr2' hr1 hr2 hbc').symm.trans (TOPREAL3.th12 hr1' hr1 hr2 had')) h12'.symm
      · have hc2 := TOPREAL3.th12 hr2' hr1 hr2 hbc'
        have hc1 := TOPREAL3.th11 hr2 hr1' hr2' hdc'
        exact (TARSKI.def2 a c x).mpr (Or.inr (by rw [EUCLID.th53 (RLTOPSP1.LSeg_sub _ _ _ x hbc'), hc1, hc2]))
    · rcases (TARSKI.def2 a c x).mp hx with hxa | hxc
      · rw [hxa]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inl (LSeg2_left ha hb)),
          (XBOOLE_0.def3 _ _ _).mpr (Or.inl (LSeg2_left ha hd))⟩
      · rw [hxc]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inr (LSeg2_right hb hc)),
          (XBOOLE_0.def3 _ _ _).mpr (Or.inr (LSeg2_right hd hc))⟩
  · rw [hL_f1, hL_f2]; unfold rect
    rw [LSeg2_symm hc hd, LSeg2_symm hd ha, XBOOLE_0.union_comm (TOPREAL1.LSeg2 d c) (TOPREAL1.LSeg2 a d)]

/-- `SPPOL_2:56` (`Th56`): `R^2-unit_square = [.0, 1, 0, 1.]`. -/
theorem th56 :
    TOPREAL1.R2_unit_square.{u} = rect (∅ : TarskiSet.{u}) FUNCT_3.one (∅ : TarskiSet.{u}) FUNCT_3.one := rfl

/-- `SPPOL_2` cluster registration: `R^2-unit_square` is special_polygonal. -/
theorem R2_unit_square_isSpecialPolygon :
    TOPREAL4.isBeingSpecialPolygon TOPREAL1.R2_unit_square.{u} := by
  rw [th56]; exact th55 zero_isReal one_isReal zero_isReal one_isReal zero_lt_one.2 zero_lt_one.2

/-- `SPPOL_2` cluster registration: existence of `special_polygonal`. -/
theorem special_polygonal_exists :
    ∃ P : TarskiSet.{u}, P ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧ TOPREAL4.isBeingSpecialPolygon P :=
  ⟨TOPREAL1.R2_unit_square.{u}, TOPREAL1.R2_unit_square_subset, R2_unit_square_isSpecialPolygon⟩

/-- `SPPOL_2` cluster registration: `special_polygonal → non empty`. -/
theorem special_polygonal_nonempty {P : TarskiSet.{u}} (hP : TOPREAL4.isBeingSpecialPolygon P) :
    P ≠ (∅ : TarskiSet.{u}) := fun h0 => by
  obtain ⟨p1, _, _, hp1, _⟩ := lm17 hP
  rw [h0] at hp1; exact not_mem_empty p1 hp1

/-- `SPPOL_2` cluster registration: `special_polygonal → non trivial`. -/
theorem special_polygonal_nontrivial {P : TarskiSet.{u}} (hP : TOPREAL4.isBeingSpecialPolygon P) :
    ¬ ZFMISC_1.isTrivial P := fun htriv => by
  obtain ⟨p1, p2, hne, hp1, hp2⟩ := lm17 hP
  exact hne (htriv p1 p2 hp1 hp2)

/-- `SPPOL_2` mode `Special_polygon_in_R2`: a `special_polygonal Subset of TOP-REAL 2`. -/
def isSpecialPolygonInR2 (P : TarskiSet.{u}) : Prop :=
  P ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧ TOPREAL4.isBeingSpecialPolygon P

/-- `SPPOL_2:57` (`Th57`): `P is being_S-P_arc → P is compact`. -/
theorem th57 {P : TarskiSet.{u}} (hP : TOPREAL1.isBeingSPArc P) :
    COMPTS_1.isCompactSubset TOPREAL1.TOP_REAL_2.{u}.toTopStruct P := by
  obtain ⟨f, hf, _, rfl⟩ := hP
  -- Induction on n: L~(f|n) is compact for all n ∈ Nat
  have hInd : ∀ n, ORDINAL1.isNatural n →
      COMPTS_1.isCompactSubset TOPREAL1.TOP_REAL_2.{u}.toTopStruct
        (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f n)) := by
    refine NAT_1.sch_Ind
      (P := fun n => COMPTS_1.isCompactSubset TOPREAL1.TOP_REAL_2.{u}.toTopStruct
        (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f n))) ?_ ?_
    · -- n = 0: L~(f|0) = ∅ is compact
      have hlen0 : FINSEQ_1.len (FINSEQ_1.cut f (∅ : TarskiSet.{u})) = (∅ : TarskiSet.{u}) :=
        FINSEQ_1.th59 hf.1 zero_isNat (nat_zero_le (FINSEQ_1.len_isNatural hf.1))
      have hcut0 : FINSEQ_1.cut f (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
        have hdom : RELAT_1.dom (FINSEQ_1.cut f (∅ : TarskiSet.{u})) = (∅ : TarskiSet.{u}) := by
          rw [← FINSEQ_1.def3 (FINSEQ_1.cut_isFinSequence hf.1 zero_isNat), hlen0]; exact FINSEQ_1.seg_zero
        exact RELAT_1.th41 (FINSEQ_1.cut_isFinSequence hf.1 zero_isNat).1.1 (Or.inl hdom)
      rw [hcut0]
      change COMPTS_1.isCompactSubset _ (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.emptySeq TOPREAL1.TOP_REAL_2.{u}.carrier))
      rw [th11]
      intro F _ _ _
      exact ⟨(∅ : TarskiSet.{u}), fun _ hx => absurd hx (not_mem_empty _),
        fun _ hx => absurd hx (not_mem_empty _), fun _ hx => absurd hx (not_mem_empty _), FINSET_1.empty_isFinite⟩
    · intro k hk ih
      by_cases hkf : k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f
      · have hk1N := NAT_1.add_isNatural hk one_isNat
        have h1k1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k +ᶜ FUNCT_3.one := by
          have h := (XREAL_1.th6 zero_isReal (nat_isReal hk) one_isReal).mp (nat_zero_le hk)
          rwa [zero_add_c one_isReal] at h
        have hcut_eq : FINSEQ_1.cut f (k +ᶜ FUNCT_3.one) =
            FINSEQ_1.cut f k ^ᶠ FINSEQ_1.singletonSeq (PARTFUN1.apply_at f (k +ᶜ FUNCT_3.one)) := by
          have hc1 := FINSEQ_1.cut_isFinSequence hf.1 hk1N
          have hc2 := FINSEQ_1.concat_isFinSequence (FINSEQ_1.cut_isFinSequence hf.1 hk)
            (FINSEQ_1.singletonSeq_isFinSequence (PARTFUN1.apply_at f (k +ᶜ FUNCT_3.one)))
          have hkle : k ≤ᵉ FINSEQ_1.len f :=
            XXREAL_0.th2 (realE (nat_isReal hk)) (realE (nat_isReal hk1N))
              (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))) (le_succ_nat hk) hkf
          have hl1 : FINSEQ_1.len (FINSEQ_1.cut f (k +ᶜ FUNCT_3.one)) = k +ᶜ FUNCT_3.one :=
            FINSEQ_1.th59 hf.1 hk1N hkf
          have hl2 : FINSEQ_1.len (FINSEQ_1.cut f k ^ᶠ FINSEQ_1.singletonSeq (PARTFUN1.apply_at f (k +ᶜ FUNCT_3.one))) = k +ᶜ FUNCT_3.one := by
            rw [FINSEQ_1.th22 (FINSEQ_1.cut_isFinSequence hf.1 hk) (FINSEQ_1.singletonSeq_isFinSequence _),
                FINSEQ_1.th59 hf.1 hk hkle, singleton_len]
          have hdom : RELAT_1.dom (FINSEQ_1.cut f (k +ᶜ FUNCT_3.one)) =
              RELAT_1.dom (FINSEQ_1.cut f k ^ᶠ FINSEQ_1.singletonSeq (PARTFUN1.apply_at f (k +ᶜ FUNCT_3.one))) := by
            rw [← FINSEQ_1.def3 hc1, ← FINSEQ_1.def3 hc2, hl1, hl2]
          refine FUNCT_1.th2 hc1.1 hc2.1 hdom (fun x hx => ?_)
          have hx_c1 := hx
          rw [← FINSEQ_1.def3 hc1, hl1] at hx
          obtain ⟨hxN, h1x, hxle⟩ := seg_mem_nat hx
          have hval : FUNCT_1.apply (FINSEQ_1.cut f (k +ᶜ FUNCT_3.one)) x = FUNCT_1.apply f x :=
            FUNCT_1.th47 hf.1.1.2 hx_c1
          rw [hval]
          by_cases hxk : x ≤ᵉ k
          · rw [FINSEQ_1.th64 (FINSEQ_1.cut_isFinSequence hf.1 hk) (FINSEQ_1.singletonSeq_isFinSequence _) hxN h1x
                (by rw [FINSEQ_1.th59 hf.1 hk hkle]; exact hxk)]
            have hx_ck : x ∈ RELAT_1.dom (FINSEQ_1.cut f k) := by
              rw [← FINSEQ_1.def3 (FINSEQ_1.cut_isFinSequence hf.1 hk), FINSEQ_1.th59 hf.1 hk hkle]
              exact (FINSEQ_1.th1 hxN).mpr ⟨h1x, hxk⟩
            exact (FUNCT_1.th47 hf.1.1.2 hx_ck).symm
          · have hxeq : x = k +ᶜ FUNCT_3.one := by
              have hgt : k ≤ᵉ x := (XXREAL_0.le_connected (realE (nat_isReal hxN)) (realE (nat_isReal hk))).resolve_left hxk
              have hne : k ≠ x := fun h => hxk (h ▸ XXREAL_0.le_refl (realE (nat_isReal hk)))
              exact XXREAL_0.th1 (realE (nat_isReal hxN)) (realE (nat_isReal hk1N)) hxle (nat_succ_le_of_lt hk hxN ⟨hgt, hne⟩)
            rw [hxeq]
            have hlen_ck : FINSEQ_1.len (FINSEQ_1.cut f k) +ᶜ FUNCT_3.one = k +ᶜ FUNCT_3.one := by
              rw [FINSEQ_1.th59 hf.1 hk hkle]
            rw [← hlen_ck, FINSEQ_1.th65 (FINSEQ_1.cut_isFinSequence hf.1 hk) (FINSEQ_1.singletonSeq_isFinSequence _)
                one_isNat (XXREAL_0.le_refl (realE one_isReal)) (by rw [singleton_len]; exact XXREAL_0.le_refl (realE one_isReal))]
            exact (singleton_apply_one _).symm
        rw [hcut_eq]
        by_cases hk0 : k = (∅ : TarskiSet.{u})
        · subst hk0
          have hcut0 : FINSEQ_1.cut f (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
            have hlen0 : FINSEQ_1.len (FINSEQ_1.cut f (∅ : TarskiSet.{u})) = (∅ : TarskiSet.{u}) :=
              FINSEQ_1.th59 hf.1 zero_isNat (nat_zero_le (FINSEQ_1.len_isNatural hf.1))
            have hdom : RELAT_1.dom (FINSEQ_1.cut f (∅ : TarskiSet.{u})) = (∅ : TarskiSet.{u}) := by
              rw [← FINSEQ_1.def3 (FINSEQ_1.cut_isFinSequence hf.1 zero_isNat), hlen0]; exact FINSEQ_1.seg_zero
            exact RELAT_1.th41 (FINSEQ_1.cut_isFinSequence hf.1 zero_isNat).1.1 (Or.inl hdom)
          rw [hcut0, (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence _)).2,
              th12 (apply_at_mem_tr2 hf hk1N h1k1 hkf)]
          intro F _ _ _
          exact ⟨(∅ : TarskiSet.{u}), fun _ hx => absurd hx (not_mem_empty _),
            fun _ hx => absurd hx (not_mem_empty _), fun _ hx => absurd hx (not_mem_empty _), FINSET_1.empty_isFinite⟩
        · have h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k := one_le_of_pos_nat hk hk0
          have hkle : k ≤ᵉ FINSEQ_1.len f :=
            XXREAL_0.th2 (realE (nat_isReal hk)) (realE (nat_isReal hk1N))
              (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))) (le_succ_nat hk) hkf
          have hcut_ne : FINSEQ_1.cut f k ≠ (∅ : TarskiSet.{u}) := fun h0 => by
            have h := FINSEQ_1.th59 hf.1 hk hkle; rw [h0, FINSEQ_1.len_empty] at h
            exact zero_lt_one.2 (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) zero_lt_one.1 (h.symm ▸ h1k))
          rw [th19 (FINSEQ_1.cut_isFinSequence hf.1 hk) hcut_ne]
          have hck_of := FINSEQ_1.cut_isFinSequenceOf hf hk
          have hck_len : FINSEQ_1.len (FINSEQ_1.cut f k) = k := FINSEQ_1.th59 hf.1 hk hkle
          exact COMPTS_1.th10 ih (LSeg_isCompact EUCLID.two_isNatural
            (apply_at_mem_tr2 hck_of (FINSEQ_1.len_isNatural hck_of.1) (by rw [hck_len]; exact h1k)
              (XXREAL_0.le_refl (realE (nat_isReal (FINSEQ_1.len_isNatural hck_of.1)))))
            (apply_at_mem_tr2 hf hk1N h1k1 hkf))
      · -- len f ≤ k, so f|(k+1) = f = f|k
        have hfk : FINSEQ_1.len f ≤ᵉ k := by
          have hlt := (XXREAL_0.le_connected (realE (nat_isReal (NAT_1.add_isNatural hk one_isNat)))
            (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1)))).resolve_left hkf
          have hne : FINSEQ_1.len f ≠ k +ᶜ FUNCT_3.one := fun h => hkf (h ▸ XXREAL_0.le_refl (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))))
          have h1 := nat_succ_le_of_lt (FINSEQ_1.len_isNatural hf.1) (NAT_1.add_isNatural hk one_isNat) ⟨hlt, hne⟩
          exact (XREAL_1.th6 (nat_isReal (FINSEQ_1.len_isNatural hf.1)) (nat_isReal hk) one_isReal).mpr h1
        have hfk1 : FINSEQ_1.len f ≤ᵉ k +ᶜ FUNCT_3.one :=
          XXREAL_0.th2 (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))) (realE (nat_isReal hk))
            (realE (nat_isReal (NAT_1.add_isNatural hk one_isNat))) hfk (le_succ_nat hk)
        rw [FINSEQ_1.th58 hf.1 (NAT_1.add_isNatural hk one_isNat) hfk1]
        rwa [FINSEQ_1.th58 hf.1 hk hfk] at ih
  have h := hInd (FINSEQ_1.len f) (FINSEQ_1.len_isNatural hf.1)
  rwa [FINSEQ_1.th58 hf.1 (FINSEQ_1.len_isNatural hf.1) (XXREAL_0.le_refl (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))))] at h

/-- `SPPOL_2` cluster registration: every `Special_polygon_in_R2` is compact. -/
theorem Special_polygon_in_R2_isCompact {P : TarskiSet.{u}} (hP : isSpecialPolygonInR2 P) :
    COMPTS_1.isCompactSubset TOPREAL1.TOP_REAL_2.{u}.toTopStruct P := by
  obtain ⟨_, _, P1, P2, _, _, _, _, _, _, _, hA1, hA2, _, rfl⟩ := hP.2
  exact COMPTS_1.th10 (th57 (TOPREAL4.th1 hA1)) (th57 (TOPREAL4.th1 hA2))

/-- `SPPOL_2:58` (`Th58`): any two distinct points of a special polygon split it. -/
theorem th58 {P p1 p2 : TarskiSet.{u}}
    (hP : TOPREAL4.isBeingSpecialPolygon P) (hne : p1 ≠ p2) (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) :
    splits p1 p2 P := by
  obtain ⟨q1, q2, hq⟩ := isBeingSpecialPolygon_iff_exists_splits.mp hP
  exact th53 hq hp1 hp2 hne

/-- `SPPOL_2:59` (unnamed): any two distinct points of a special polygon are joined by two S-P arcs
    whose intersection is `{p1, p2}` and union is `P`. -/
theorem th59 {P p1 p2 : TarskiSet.{u}}
    (hP : TOPREAL4.isBeingSpecialPolygon P) (hne : p1 ≠ p2) (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) :
    ∃ P1 P2,
      P1 ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧ P2 ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧
      TOPREAL4.isSP_ArcJoining P1 p1 p2 ∧ TOPREAL4.isSP_ArcJoining P2 p1 p2 ∧
      P1 ∩ P2 = TARSKI.upair p1 p2 ∧ P = P1 ∪ P2 := by
  obtain ⟨_, f1, f2, hf1, hf2, h11, h12, h21, h22, hinter, hunion⟩ := th58 hP hne hp1 hp2
  exact ⟨TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f1,
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f2,
    TOPREAL1.L_tilde_subset EUCLID.two_isNatural,
    TOPREAL1.L_tilde_subset EUCLID.two_isNatural,
    ⟨f1, hf1.1, hf1.2, rfl, h11, h21⟩,
    ⟨f2, hf2.1, hf2.2, rfl, h12, h22⟩,
    hinter, hunion⟩

end SPPOL_2
end
