module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.CARD_1
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.XXREAL_0
public import MizarCCL.SQUARE_1
public import MizarCCL.COMPLEX1
public import MizarCCL.NAT_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.PARTFUN1
public import MizarCCL.VALUED_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3
public import MizarCCL.FINSEQ_4
public import MizarCCL.RVSUM_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.METRIC_1
public import MizarCCL.PRE_TOPC
public import MizarCCL.RLTOPSP1
public import MizarCCL.EUCLID
public import MizarCCL.TOPREAL1

/-!
# TOPREAL3 — Properties of Sets in TOP-REAL 2

Translation of Mizar MML article `TOPREAL3` (by Yatsuka Nakamura and Jarosław Kotowicz, 1992).
Covers all 46 theorems (`Th1`–`Th46`).
-/

@[expose] public section

universe u

namespace TOPREAL3

local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ " => XCMPLX_0.neg

/-! ## Local Helpers -/

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := RFUNCT_3.zero_isReal
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := RFUNCT_3.one_isReal
private theorem nat_isReal {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) : XREAL_0.isReal k :=
  NUMBERS.th19 _ ((ORDINAL1.def12 _).mp hk)

private theorem one_eq_num1 : (FUNCT_3.one : TarskiSet.{u}) = CARD_1.num1 := by
  apply TARSKI.extensionality; intro x
  simp only [FUNCT_3.one, CARD_1.num1, CARD_1.num0, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
  exact ⟨fun h => Or.inr h, fun h => h.elim (fun h0 => False.elim ((XBOOLE_0.empty_iff x).mp h0)) id⟩

private theorem one_isNat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_num1]; exact ORDINAL1.succ_isNatural EUCLID.zero_isNatural

private theorem three_isNat : ORDINAL1.isNatural (CARD_1.num3 : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural EUCLID.two_isNatural

private theorem two_isReal : XREAL_0.isReal (CARD_1.num2 : TarskiSet.{u}) :=
  nat_isReal EUCLID.two_isNatural

private theorem three_isReal : XREAL_0.isReal (CARD_1.num3 : TarskiSet.{u}) :=
  nat_isReal three_isNat

private theorem realC {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  XCMPLX_0.real_isComplex hx

private theorem realE {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  XXREAL_0.real_isExtReal hx

private theorem zero_isComplex : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) := realC zero_isReal
private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) := realC one_isReal
private theorem two_isComplex : XCMPLX_0.isComplex (CARD_1.num2 : TarskiSet.{u}) := realC two_isReal

private theorem add_zero_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ ∅ = a := by
  rw [XCMPLX_0.add_real ha zero_isReal]; exact ARYTM_0.th11 ha zero_isReal rfl

private theorem zero_add_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : ∅ +ᶜ a = a := by
  rw [XCMPLX_0.add_comm zero_isComplex (realC ha), add_zero_c ha]

private theorem mul_zero_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ ∅ = ∅ := by
  rw [XCMPLX_0.mul_real ha zero_isReal]; exact ARYTM_0.th12 ha zero_isReal rfl

private theorem mul_one_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ FUNCT_3.one = a := by
  rw [XCMPLX_0.mul_real ha one_isReal]; exact ARYTM_0.th19 ha one_isReal rfl

private theorem one_mul_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_comm one_isComplex (realC ha), mul_one_c ha]

private theorem sub_self_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a -ᶜ a = ∅ :=
  XCMPLX_1.th14 (realC ha)

private theorem sub_mul_c {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    (a -ᶜ b) *ᶜ c = (a *ᶜ c) -ᶜ (b *ᶜ c) := by
  rw [XCMPLX_0.mul_comm (XCMPLX_0.sub_isComplex (realC ha) (realC hb)) (realC hc),
      XCMPLX_1.th40 (realC hc) (realC ha) (realC hb),
      XCMPLX_0.mul_comm (realC hc) (realC ha),
      XCMPLX_0.mul_comm (realC hc) (realC hb)]

private theorem one_add_one : (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one = CARD_1.num2 := by
  rw [← NAT_1.th38 one_isNat, one_eq_num1]; rfl

private theorem two_add_one : (CARD_1.num2 : TarskiSet.{u}) +ᶜ FUNCT_3.one = CARD_1.num3 := by
  rw [← NAT_1.th38 EUCLID.two_isNatural]; rfl

private theorem one_le_two : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ CARD_1.num2 := by
  have := (XREAL_1.th6 zero_isReal one_isReal one_isReal).mp XREAL_0.lm8
  rwa [zero_add_c one_isReal, one_add_one] at this

private theorem two_le_three : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ CARD_1.num3 := by
  have := (XREAL_1.th6 zero_isReal one_isReal two_isReal).mp XREAL_0.lm8
  rwa [zero_add_c two_isReal, XCMPLX_0.add_comm one_isComplex two_isComplex, two_add_one] at this

private theorem one_le_three : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ CARD_1.num3 :=
  XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE three_isReal) one_le_two two_le_three

private theorem zero_ne_one : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := by
  intro h
  have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 ∅ ∅).mpr rfl
  rw [← h] at hmem; exact (XBOOLE_0.empty_iff ∅).mp hmem

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ CARD_1.num2 := by
  refine ⟨XXREAL_0.th2 (realE zero_isReal) (realE one_isReal) (realE two_isReal) XREAL_0.lm8 one_le_two, ?_⟩
  intro h
  have hmem : (∅ : TarskiSet.{u}) ∈ CARD_1.num2 := by
    apply (XBOOLE_0.def3 CARD_1.num1 (TARSKI.singleton CARD_1.num1) ∅).mpr
    left; rw [← one_eq_num1]; exact (TARSKI.def1 ∅ ∅).mpr rfl
  rw [← h] at hmem; exact (XBOOLE_0.empty_iff ∅).mp hmem

private theorem two_ne_zero : (CARD_1.num2 : TarskiSet.{u}) ≠ ∅ :=
  fun h => zero_lt_two.2 h.symm

private theorem lt_of_le_of_lt_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 (realE ha) (realE hb) (realE hc) hab hbc.1,
   fun hac => hbc.2 (XXREAL_0.th1 (realE hb) (realE hc) hbc.1 (hac ▸ hab))⟩

private theorem avg_self {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    (x +ᶜ x) /ᶜ CARD_1.num2 = x := by
  have h2 : x +ᶜ x = x *ᶜ CARD_1.num2 := by
    have h1 := XCMPLX_1.th8 (realC hx) one_isComplex one_isComplex
    rw [one_add_one, mul_one_c hx] at h1; exact h1.symm
  rw [h2, ← XCMPLX_1.th89 (realC hx) two_isComplex two_ne_zero]

private theorem tr_to_euclid {n p : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp : p ∈ (EUCLID.TOP_REAL n hn).carrier) : p ∈ (EUCLID.Euclid n).carrier := by
  change p ∈ EUCLID.REALn n; rw [← EUCLID.th22 hn]; exact hp

private theorem mem_elem {X x : TarskiSet.{u}} (hx : x ∈ X) : SUBSET_1.isElement x X :=
  Or.inr ⟨fun h => h ⟨x, hx⟩, hx⟩

private theorem coord1_isReal {p : TarskiSet.{u}} (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    XREAL_0.isReal (EUCLID.coord1 p) := by
  obtain ⟨x, y, hx, _, rfl⟩ := EUCLID.th51 hp; rw [(EUCLID.th52 x y).1]; exact hx

private theorem coord2_isReal {p : TarskiSet.{u}} (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    XREAL_0.isReal (EUCLID.coord2 p) := by
  obtain ⟨x, y, _, hy, rfl⟩ := EUCLID.th51 hp; rw [(EUCLID.th52 x y).2]; exact hy

private theorem half_isReal : XREAL_0.isReal (FUNCT_3.one /ᶜ CARD_1.num2) :=
  XREAL_0.div_isReal one_isReal two_isReal

private theorem half_ge0 : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_3.one /ᶜ CARD_1.num2 :=
  XREAL_1.th136 one_isReal two_isReal XREAL_0.lm8 zero_lt_two.1

private theorem half_le1 : FUNCT_3.one /ᶜ CARD_1.num2 ≤ᵉ FUNCT_3.one :=
  XREAL_1.th183 one_isReal two_isReal XREAL_0.lm8 one_le_two

private theorem one_sub_half : FUNCT_3.one -ᶜ (FUNCT_3.one /ᶜ CARD_1.num2) = FUNCT_3.one /ᶜ CARD_1.num2 := by
  have h2 : (FUNCT_3.one /ᶜ CARD_1.num2) +ᶜ (FUNCT_3.one /ᶜ CARD_1.num2) = FUNCT_3.one := by
    rw [XCMPLX_1.th62 one_isComplex one_isComplex two_isComplex, one_add_one,
        XCMPLX_1.th60 two_isComplex two_ne_zero]
  have h := congrArg (fun t => t -ᶜ (FUNCT_3.one /ᶜ CARD_1.num2)) h2
  change ((FUNCT_3.one /ᶜ CARD_1.num2) +ᶜ (FUNCT_3.one /ᶜ CARD_1.num2)) -ᶜ (FUNCT_3.one /ᶜ CARD_1.num2) =
    FUNCT_3.one -ᶜ (FUNCT_3.one /ᶜ CARD_1.num2) at h
  rw [XCMPLX_1.th29 (realC half_isReal) (realC half_isReal) (realC half_isReal),
      sub_self_c half_isReal, zero_add_c half_isReal] at h
  exact h.symm

private theorem convex_comb_eq_add {r a b : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (FUNCT_3.one -ᶜ r) *ᶜ a +ᶜ r *ᶜ b = a +ᶜ r *ᶜ (b -ᶜ a) := by
  rw [sub_mul_c one_isReal hr ha, one_mul_c ha,
      XCMPLX_1.th40 (realC hr) (realC hb) (realC ha),
      ← XCMPLX_1.th29 (realC ha) (XCMPLX_0.mul_isComplex (realC hr) (realC hb))
        (XCMPLX_0.mul_isComplex (realC hr) (realC ha)),
      XCMPLX_0.def8 (a +ᶜ r *ᶜ b) (r *ᶜ a),
      XCMPLX_0.def8 (r *ᶜ b) (r *ᶜ a),
      XCMPLX_1.th1 (realC ha) (XCMPLX_0.mul_isComplex (realC hr) (realC hb))
        (XCMPLX_0.neg_isComplex (XCMPLX_0.mul_isComplex (realC hr) (realC ha)))]

private theorem LSeg2_mem {p1 p2 z : TarskiSet.{u}}
    (hp1 : p1 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hp2 : p2 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    z ∈ TOPREAL1.LSeg2 p1 p2 ↔
      ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) ≤ᵉ r ∧ r ≤ᵉ FUNCT_3.one ∧
        z = ALGSTR_0.add TOPREAL1.TOP_REAL_2.{u}.toAddMagma
          (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct (FUNCT_3.one -ᶜ r) p1)
          (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct r p2) :=
  RLTOPSP1.LSeg_mem (EUCLID.TOP_REAL_nonempty EUCLID.two_isNatural) hp1 hp2

/-! ## Section 1: Coordinates, `Pitag_dist 2`, and Horizontal/Vertical Segments (`Th1`–`Th14`) -/

/-- `TOPREAL3:1` (`Th1`): `1 ∈ dom <*x, y, z*> ∧ 2 ∈ dom <*x, y, z*> ∧ 3 ∈ dom <*x, y, z*>`. -/
theorem th1 (x y z : TarskiSet.{u}) :
    FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.tripleSeq x y z) ∧
    CARD_1.num2 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq x y z) ∧
    CARD_1.num3 ∈ RELAT_1.dom (FINSEQ_1.tripleSeq x y z) := by
  have hfs := FINSEQ_1.tripleSeq_isFinSequence x y z
  have hlen : FINSEQ_1.len (FINSEQ_1.tripleSeq x y z) = CARD_1.num3 := ((FINSEQ_1.th45 hfs).mp rfl).1
  rw [← FINSEQ_1.def3 hfs, hlen]
  exact ⟨(FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), one_le_three⟩,
         (FINSEQ_1.th1 EUCLID.two_isNatural).mpr ⟨one_le_two, two_le_three⟩,
         (FINSEQ_1.th1 three_isNat).mpr ⟨one_le_three, XXREAL_0.le_refl (realE three_isReal)⟩⟩

/-- `TOPREAL3:2` (`Th2`): `(p1 + p2)`1 = p1`1 + p2`1 ∧ (p1 + p2)`2 = p1`2 + p2`2`. -/
theorem th2 {p1 p2 : TarskiSet.{u}}
    (hp1 : p1 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hp2 : p2 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    EUCLID.coord1 (ALGSTR_0.add TOPREAL1.TOP_REAL_2.{u}.toAddMagma p1 p2) = EUCLID.coord1 p1 +ᶜ EUCLID.coord1 p2 ∧
    EUCLID.coord2 (ALGSTR_0.add TOPREAL1.TOP_REAL_2.{u}.toAddMagma p1 p2) = EUCLID.coord2 p1 +ᶜ EUCLID.coord2 p2 := by
  rw [EUCLID.th55 hp1 hp2]; exact EUCLID.th52 _ _

/-- `TOPREAL3:3` (`Th3`): `(p1 - p2)`1 = p1`1 - p2`1 ∧ (p1 - p2)`2 = p1`2 - p2`2`. -/
theorem th3 {p1 p2 : TarskiSet.{u}}
    (hp1 : p1 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hp2 : p2 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    EUCLID.coord1 (ALGSTR_0.sub TOPREAL1.TOP_REAL_2.{u}.toAddLoopStr p1 p2) = EUCLID.coord1 p1 -ᶜ EUCLID.coord1 p2 ∧
    EUCLID.coord2 (ALGSTR_0.sub TOPREAL1.TOP_REAL_2.{u}.toAddLoopStr p1 p2) = EUCLID.coord2 p1 -ᶜ EUCLID.coord2 p2 := by
  rw [EUCLID.th61 hp1 hp2]; exact EUCLID.th52 _ _

/-- `TOPREAL3:4` (`Th4`): `(r * p)`1 = r * p`1 ∧ (r * p)`2 = r * p`2`. -/
theorem th4 {r p : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    EUCLID.coord1 (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct r p) = r *ᶜ EUCLID.coord1 p ∧
    EUCLID.coord2 (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct r p) = r *ᶜ EUCLID.coord2 p := by
  rw [EUCLID.th57 hr hp]; exact EUCLID.th52 _ _

/-- `TOPREAL3:5` (`Th5`): coordinatewise addition and subtraction of `<*r1, s1*>` and `<*r2, s2*>`. -/
theorem th5 {r1 s1 r2 s2 : TarskiSet.{u}}
    (hr1 : XREAL_0.isReal r1) (hs1 : XREAL_0.isReal s1)
    (hr2 : XREAL_0.isReal r2) (hs2 : XREAL_0.isReal s2) :
    ALGSTR_0.add TOPREAL1.TOP_REAL_2.{u}.toAddMagma (EUCLID.point2 r1 s1) (EUCLID.point2 r2 s2) =
      EUCLID.point2 (r1 +ᶜ r2) (s1 +ᶜ s2) ∧
    ALGSTR_0.sub TOPREAL1.TOP_REAL_2.{u}.toAddLoopStr (EUCLID.point2 r1 s1) (EUCLID.point2 r2 s2) =
      EUCLID.point2 (r1 -ᶜ r2) (s1 -ᶜ s2) :=
  ⟨EUCLID.th56 hr1 hs1 hr2 hs2, EUCLID.th62 hr1 hs1 hr2 hs2⟩

/-- `TOPREAL3:6` (`Th6`): two points of `TOP-REAL 2` with equal coordinates are equal. -/
theorem th6 {p q : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (h1 : EUCLID.coord1 p = EUCLID.coord1 q) (h2 : EUCLID.coord2 p = EUCLID.coord2 q) :
    p = q := by
  rw [EUCLID.th53 hp, EUCLID.th53 hq, h1, h2]

/-- `TOPREAL3:7` (`Th7`): `(Pitag_dist 2).(p1, p2) = sqrt ((p1`1 - p2`1)^2 + (p1`2 - p2`2)^2)`. -/
theorem th7 {p1 p2 : TarskiSet.{u}}
    (hp1 : p1 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hp2 : p2 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    BINOP_1.apply2 (EUCLID.Pitag_dist CARD_1.num2) p1 p2 =
      SQUARE_1.sqrt (SQUARE_1.sq (EUCLID.coord1 p1 -ᶜ EUCLID.coord1 p2) +ᶜ
        SQUARE_1.sq (EUCLID.coord2 p1 -ᶜ EUCLID.coord2 p2)) := by
  have hp1R : p1 ∈ EUCLID.REALn CARD_1.num2 := tr_to_euclid EUCLID.two_isNatural hp1
  have hp2R : p2 ∈ EUCLID.REALn CARD_1.num2 := tr_to_euclid EUCLID.two_isNatural hp2
  rw [EUCLID.def6 hp1R hp2R]
  have hsub : VALUED_1.fsub p1 p2 = EUCLID.point2 (EUCLID.coord1 p1 -ᶜ EUCLID.coord1 p2)
      (EUCLID.coord2 p1 -ᶜ EUCLID.coord2 p2) := by
    rw [← EUCLID.th69 EUCLID.two_isNatural hp1 hp2, EUCLID.th61 hp1 hp2]
  have hd1R : XREAL_0.isReal (EUCLID.coord1 p1 -ᶜ EUCLID.coord1 p2) :=
    XREAL_0.sub_isReal (coord1_isReal hp1) (coord1_isReal hp2)
  have hd2R : XREAL_0.isReal (EUCLID.coord2 p1 -ᶜ EUCLID.coord2 p2) :=
    XREAL_0.sub_isReal (coord2_isReal hp1) (coord2_isReal hp2)
  rw [hsub]
  unfold EUCLID.norm
  have hsq_eq : VALUED_1.fsq (EUCLID.point2 (EUCLID.coord1 p1 -ᶜ EUCLID.coord1 p2)
      (EUCLID.coord2 p1 -ᶜ EUCLID.coord2 p2)) =
      FINSEQ_1.pairSeq (SQUARE_1.sq (EUCLID.coord1 p1 -ᶜ EUCLID.coord1 p2))
        (SQUARE_1.sq (EUCLID.coord2 p1 -ᶜ EUCLID.coord2 p2)) := by
    have hpt_mem := EUCLID.point2_mem_TOP_REAL_2 hd1R hd2R
    have hptR : EUCLID.point2 (EUCLID.coord1 p1 -ᶜ EUCLID.coord1 p2)
        (EUCLID.coord2 p1 -ᶜ EUCLID.coord2 p2) ∈ EUCLID.REALn CARD_1.num2 :=
      EUCLID.th22 EUCLID.two_isNatural ▸ hpt_mem
    have hfsq_mem := EUCLID.fsq_mem_REALn EUCLID.two_isNatural hptR
    have hfsq_tup : FINSEQ_2.isTupleOf CARD_1.num2 NUMBERS.REAL
        (VALUED_1.fsq (EUCLID.point2 (EUCLID.coord1 p1 -ᶜ EUCLID.coord1 p2)
          (EUCLID.coord2 p1 -ᶜ EUCLID.coord2 p2))) :=
      (FINSEQ_2.mem_tuplesOn_iff _ _ _).mp hfsq_mem
    have hpt_fs := EUCLID.th24 EUCLID.two_isNatural hpt_mem
    have hpt_cv : VALUED_0.isComplexValued (EUCLID.point2 (EUCLID.coord1 p1 -ᶜ EUCLID.coord1 p2)
        (EUCLID.coord2 p1 -ᶜ EUCLID.coord2 p2)) :=
      fun x hx => realC (hpt_fs.2 x hx)
    refine (FINSEQ_1.th44 hfsq_tup.1.1).mpr ⟨hfsq_tup.2, ?_, ?_⟩
    · rw [(VALUED_1.th11 hpt_fs.1.1 hpt_cv).2 FUNCT_3.one]; exact congrArg SQUARE_1.sq (EUCLID.th52 _ _).1
    · rw [(VALUED_1.th11 hpt_fs.1.1 hpt_cv).2 CARD_1.num2]; exact congrArg SQUARE_1.sq (EUCLID.th52 _ _).2
  rw [hsq_eq, RVSUM_1.th77 (SQUARE_1.sq_isReal hd1R) (SQUARE_1.sq_isReal hd2R)]

/-- `TOPREAL3:8` (`Th8`): `the carrier of TOP-REAL n = the carrier of Euclid n`. -/
theorem th8 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    (EUCLID.TOP_REAL n hn).carrier = (EUCLID.Euclid n).carrier :=
  EUCLID.th22 hn

/-- `TOPREAL3:9` (`Th9`): if `r1 ≤ s1`, then `{ p | p`1 = r ∧ r1 ≤ p`2 ≤ s1 } = LSeg(|[r, r1]|, |[r, s1]|)`. -/
theorem th9 {r r1 s1 : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (hr1 : XREAL_0.isReal r1) (hs1 : XREAL_0.isReal s1)
    (hle : r1 ≤ᵉ s1) :
    AXIOMS.sep TOPREAL1.TOP_REAL_2.{u}.carrier
      (fun p => EUCLID.coord1 p = r ∧ r1 ≤ᵉ EUCLID.coord2 p ∧ EUCLID.coord2 p ≤ᵉ s1) =
    TOPREAL1.LSeg2 (EUCLID.point2 r r1) (EUCLID.point2 r s1) := by
  have hp1 := EUCLID.point2_mem_TOP_REAL_2 hr hr1
  have hp2 := EUCLID.point2_mem_TOP_REAL_2 hr hs1
  apply TARSKI.extensionality; intro p
  rw [AXIOMS.sep_iff, LSeg2_mem hp1 hp2]
  constructor
  · rintro ⟨hpTR, hc1, hge, hle2⟩
    have hc2R := coord2_isReal hpTR
    by_cases heq : r1 = s1
    · subst heq
      have hc2eq : EUCLID.coord2 p = r1 := XXREAL_0.th1 (realE hc2R) (realE hr1) hle2 hge
      refine ⟨∅, zero_isReal, XXREAL_0.le_refl (realE zero_isReal), XREAL_0.lm8, ?_⟩
      have h10 : FUNCT_3.one -ᶜ (∅ : TarskiSet.{u}) = FUNCT_3.one := by
        have h := XCMPLX_1.th27 one_isComplex zero_isComplex
        rw [add_zero_c (XREAL_0.sub_isReal one_isReal zero_isReal)] at h; exact h.symm
      rw [h10, (EUCLID.th29 EUCLID.two_isNatural hp1).1, (EUCLID.th29 EUCLID.two_isNatural hp2).2,
          (EUCLID.th27 EUCLID.two_isNatural hp1).2]
      rw [EUCLID.th53 hpTR, hc1, hc2eq]
    · have hdiffR := XREAL_0.sub_isReal hs1 hr1
      have hdiff_ne : s1 -ᶜ r1 ≠ ∅ := fun h => heq (XCMPLX_1.th15 (realC hs1) (realC hr1) h).symm
      have hdiff0 : (∅ : TarskiSet.{u}) ≤ᵉ s1 -ᶜ r1 := XREAL_1.th48 hr1 hs1 hle
      have hnumR := XREAL_0.sub_isReal hc2R hr1
      have hnum0 : (∅ : TarskiSet.{u}) ≤ᵉ EUCLID.coord2 p -ᶜ r1 := XREAL_1.th48 hr1 hc2R hge
      have hnum_le : EUCLID.coord2 p -ᶜ r1 ≤ᵉ s1 -ᶜ r1 := (XREAL_1.th9 hc2R hs1 hr1).mp hle2
      let lam := (EUCLID.coord2 p -ᶜ r1) /ᶜ (s1 -ᶜ r1)
      have hlamR := XREAL_0.div_isReal hnumR hdiffR
      have hlam0 := XREAL_1.th136 hnumR hdiffR hnum0 hdiff0
      have hlam1 := XREAL_1.th183 hnumR hdiffR hnum0 hnum_le
      refine ⟨lam, hlamR, hlam0, hlam1, ?_⟩
      have h1lamR := XREAL_0.sub_isReal one_isReal hlamR
      rw [EUCLID.th58 h1lamR hr hr1, EUCLID.th58 hlamR hr hs1,
          EUCLID.th56 (XREAL_0.mul_isReal h1lamR hr) (XREAL_0.mul_isReal h1lamR hr1)
            (XREAL_0.mul_isReal hlamR hr) (XREAL_0.mul_isReal hlamR hs1)]
      have hx1 : (FUNCT_3.one -ᶜ lam) *ᶜ r +ᶜ lam *ᶜ r = r := by
        rw [convex_comb_eq_add hlamR hr hr, sub_self_c hr, mul_zero_c hlamR, add_zero_c hr]
      have hx2 : (FUNCT_3.one -ᶜ lam) *ᶜ r1 +ᶜ lam *ᶜ s1 = EUCLID.coord2 p := by
        rw [convex_comb_eq_add hlamR hr1 hs1, XCMPLX_1.th87 (realC hnumR) (realC hdiffR) hdiff_ne,
            XCMPLX_0.add_comm (realC hr1) (realC hnumR), ← XCMPLX_1.th27 (realC hc2R) (realC hr1)]
      rw [hx1, hx2, ← hc1]; exact EUCLID.th53 hpTR
  · rintro ⟨lam, hlamR, hlam0, hlam1, rfl⟩
    have h1lamR := XREAL_0.sub_isReal one_isReal hlamR
    have hmem : ALGSTR_0.add TOPREAL1.TOP_REAL_2.{u}.toAddMagma
        (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct (FUNCT_3.one -ᶜ lam) (EUCLID.point2 r r1))
        (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct lam (EUCLID.point2 r s1)) ∈
        TOPREAL1.LSeg2 (EUCLID.point2 r r1) (EUCLID.point2 r s1) :=
      (LSeg2_mem hp1 hp2).mpr ⟨lam, hlamR, hlam0, hlam1, rfl⟩
    have hTR : _ ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := RLTOPSP1.LSeg_sub _ _ _ _ hmem
    have hle' : EUCLID.coord2 (EUCLID.point2 r r1) ≤ᵉ EUCLID.coord2 (EUCLID.point2 r s1) := by
      rw [(EUCLID.th52 r r1).2, (EUCLID.th52 r s1).2]; exact hle
    have ⟨hge2, hle2⟩ := TOPREAL1.th4 hp1 hp2 hle' hmem
    rw [(EUCLID.th52 r r1).2] at hge2; rw [(EUCLID.th52 r s1).2] at hle2
    have hc1 : EUCLID.coord1 (ALGSTR_0.add TOPREAL1.TOP_REAL_2.{u}.toAddMagma
        (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct (FUNCT_3.one -ᶜ lam) (EUCLID.point2 r r1))
        (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct lam (EUCLID.point2 r s1))) = r := by
      rw [EUCLID.th58 h1lamR hr hr1, EUCLID.th58 hlamR hr hs1,
          EUCLID.th56 (XREAL_0.mul_isReal h1lamR hr) (XREAL_0.mul_isReal h1lamR hr1)
            (XREAL_0.mul_isReal hlamR hr) (XREAL_0.mul_isReal hlamR hs1),
          (EUCLID.th52 _ _).1, convex_comb_eq_add hlamR hr hr, sub_self_c hr, mul_zero_c hlamR, add_zero_c hr]
    exact ⟨hTR, hc1, hge2, hle2⟩

/-- `TOPREAL3:10` (`Th10`): if `r1 ≤ s1`, then `{ p | p`2 = r ∧ r1 ≤ p`1 ≤ s1 } = LSeg(|[r1, r]|, |[s1, r]|)`. -/
theorem th10 {r r1 s1 : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (hr1 : XREAL_0.isReal r1) (hs1 : XREAL_0.isReal s1)
    (hle : r1 ≤ᵉ s1) :
    AXIOMS.sep TOPREAL1.TOP_REAL_2.{u}.carrier
      (fun p => EUCLID.coord2 p = r ∧ r1 ≤ᵉ EUCLID.coord1 p ∧ EUCLID.coord1 p ≤ᵉ s1) =
    TOPREAL1.LSeg2 (EUCLID.point2 r1 r) (EUCLID.point2 s1 r) := by
  have hp1 := EUCLID.point2_mem_TOP_REAL_2 hr1 hr
  have hp2 := EUCLID.point2_mem_TOP_REAL_2 hs1 hr
  apply TARSKI.extensionality; intro p
  rw [AXIOMS.sep_iff, LSeg2_mem hp1 hp2]
  constructor
  · rintro ⟨hpTR, hc2, hge, hle1⟩
    have hc1R := coord1_isReal hpTR
    by_cases heq : r1 = s1
    · subst heq
      have hc1eq : EUCLID.coord1 p = r1 := XXREAL_0.th1 (realE hc1R) (realE hr1) hle1 hge
      refine ⟨∅, zero_isReal, XXREAL_0.le_refl (realE zero_isReal), XREAL_0.lm8, ?_⟩
      have h10 : FUNCT_3.one -ᶜ (∅ : TarskiSet.{u}) = FUNCT_3.one := by
        have h := XCMPLX_1.th27 one_isComplex zero_isComplex
        rw [add_zero_c (XREAL_0.sub_isReal one_isReal zero_isReal)] at h; exact h.symm
      rw [h10, (EUCLID.th29 EUCLID.two_isNatural hp1).1, (EUCLID.th29 EUCLID.two_isNatural hp2).2,
          (EUCLID.th27 EUCLID.two_isNatural hp1).2, EUCLID.th53 hpTR, hc1eq, hc2]
    · have hdiffR := XREAL_0.sub_isReal hs1 hr1
      have hdiff_ne : s1 -ᶜ r1 ≠ ∅ := fun h => heq (XCMPLX_1.th15 (realC hs1) (realC hr1) h).symm
      have hdiff0 : (∅ : TarskiSet.{u}) ≤ᵉ s1 -ᶜ r1 := XREAL_1.th48 hr1 hs1 hle
      have hnumR := XREAL_0.sub_isReal hc1R hr1
      have hnum0 : (∅ : TarskiSet.{u}) ≤ᵉ EUCLID.coord1 p -ᶜ r1 := XREAL_1.th48 hr1 hc1R hge
      have hnum_le : EUCLID.coord1 p -ᶜ r1 ≤ᵉ s1 -ᶜ r1 := (XREAL_1.th9 hc1R hs1 hr1).mp hle1
      let lam := (EUCLID.coord1 p -ᶜ r1) /ᶜ (s1 -ᶜ r1)
      have hlamR := XREAL_0.div_isReal hnumR hdiffR
      have hlam0 := XREAL_1.th136 hnumR hdiffR hnum0 hdiff0
      have hlam1 := XREAL_1.th183 hnumR hdiffR hnum0 hnum_le
      refine ⟨lam, hlamR, hlam0, hlam1, ?_⟩
      have h1lamR := XREAL_0.sub_isReal one_isReal hlamR
      rw [EUCLID.th58 h1lamR hr1 hr, EUCLID.th58 hlamR hs1 hr,
          EUCLID.th56 (XREAL_0.mul_isReal h1lamR hr1) (XREAL_0.mul_isReal h1lamR hr)
            (XREAL_0.mul_isReal hlamR hs1) (XREAL_0.mul_isReal hlamR hr)]
      have hx1 : (FUNCT_3.one -ᶜ lam) *ᶜ r1 +ᶜ lam *ᶜ s1 = EUCLID.coord1 p := by
        rw [convex_comb_eq_add hlamR hr1 hs1, XCMPLX_1.th87 (realC hnumR) (realC hdiffR) hdiff_ne,
            XCMPLX_0.add_comm (realC hr1) (realC hnumR), ← XCMPLX_1.th27 (realC hc1R) (realC hr1)]
      have hx2 : (FUNCT_3.one -ᶜ lam) *ᶜ r +ᶜ lam *ᶜ r = r := by
        rw [convex_comb_eq_add hlamR hr hr, sub_self_c hr, mul_zero_c hlamR, add_zero_c hr]
      rw [hx1, hx2, ← hc2]; exact EUCLID.th53 hpTR
  · rintro ⟨lam, hlamR, hlam0, hlam1, rfl⟩
    have h1lamR := XREAL_0.sub_isReal one_isReal hlamR
    have hmem : ALGSTR_0.add TOPREAL1.TOP_REAL_2.{u}.toAddMagma
        (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct (FUNCT_3.one -ᶜ lam) (EUCLID.point2 r1 r))
        (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct lam (EUCLID.point2 s1 r)) ∈
        TOPREAL1.LSeg2 (EUCLID.point2 r1 r) (EUCLID.point2 s1 r) :=
      (LSeg2_mem hp1 hp2).mpr ⟨lam, hlamR, hlam0, hlam1, rfl⟩
    have hTR : _ ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := RLTOPSP1.LSeg_sub _ _ _ _ hmem
    have hle' : EUCLID.coord1 (EUCLID.point2 r1 r) ≤ᵉ EUCLID.coord1 (EUCLID.point2 s1 r) := by
      rw [(EUCLID.th52 r1 r).1, (EUCLID.th52 s1 r).1]; exact hle
    have ⟨hge1, hle1⟩ := TOPREAL1.th3 hp1 hp2 hle' hmem
    rw [(EUCLID.th52 r1 r).1] at hge1; rw [(EUCLID.th52 s1 r).1] at hle1
    have hc2 : EUCLID.coord2 (ALGSTR_0.add TOPREAL1.TOP_REAL_2.{u}.toAddMagma
        (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct (FUNCT_3.one -ᶜ lam) (EUCLID.point2 r1 r))
        (RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct lam (EUCLID.point2 s1 r))) = r := by
      rw [EUCLID.th58 h1lamR hr1 hr, EUCLID.th58 hlamR hs1 hr,
          EUCLID.th56 (XREAL_0.mul_isReal h1lamR hr1) (XREAL_0.mul_isReal h1lamR hr)
            (XREAL_0.mul_isReal hlamR hs1) (XREAL_0.mul_isReal hlamR hr),
          (EUCLID.th52 _ _).2, convex_comb_eq_add hlamR hr hr, sub_self_c hr, mul_zero_c hlamR, add_zero_c hr]
    exact ⟨hTR, hc2, hge1, hle1⟩

/-- `TOPREAL3:11` (`Th11`): `p ∈ LSeg(|[r, r1]|, |[r, s1]|) → p`1 = r`. -/
theorem th11 {p r r1 s1 : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (hr1 : XREAL_0.isReal r1) (hs1 : XREAL_0.isReal s1)
    (hp : p ∈ TOPREAL1.LSeg2 (EUCLID.point2 r r1) (EUCLID.point2 r s1)) :
    EUCLID.coord1 p = r := by
  have hp1 := EUCLID.point2_mem_TOP_REAL_2 hr hr1
  have hp2 := EUCLID.point2_mem_TOP_REAL_2 hr hs1
  obtain ⟨lam, hlamR, _, _, rfl⟩ := (LSeg2_mem hp1 hp2).mp hp
  have h1lamR := XREAL_0.sub_isReal one_isReal hlamR
  rw [EUCLID.th58 h1lamR hr hr1, EUCLID.th58 hlamR hr hs1,
      EUCLID.th56 (XREAL_0.mul_isReal h1lamR hr) (XREAL_0.mul_isReal h1lamR hr1)
        (XREAL_0.mul_isReal hlamR hr) (XREAL_0.mul_isReal hlamR hs1),
      (EUCLID.th52 _ _).1, convex_comb_eq_add hlamR hr hr, sub_self_c hr, mul_zero_c hlamR, add_zero_c hr]

/-- `TOPREAL3:12` (`Th12`): `p ∈ LSeg(|[r1, r]|, |[s1, r]|) → p`2 = r`. -/
theorem th12 {p r r1 s1 : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (hr1 : XREAL_0.isReal r1) (hs1 : XREAL_0.isReal s1)
    (hp : p ∈ TOPREAL1.LSeg2 (EUCLID.point2 r1 r) (EUCLID.point2 s1 r)) :
    EUCLID.coord2 p = r := by
  have hp1 := EUCLID.point2_mem_TOP_REAL_2 hr1 hr
  have hp2 := EUCLID.point2_mem_TOP_REAL_2 hs1 hr
  obtain ⟨lam, hlamR, _, _, rfl⟩ := (LSeg2_mem hp1 hp2).mp hp
  have h1lamR := XREAL_0.sub_isReal one_isReal hlamR
  rw [EUCLID.th58 h1lamR hr1 hr, EUCLID.th58 hlamR hs1 hr,
      EUCLID.th56 (XREAL_0.mul_isReal h1lamR hr1) (XREAL_0.mul_isReal h1lamR hr)
        (XREAL_0.mul_isReal hlamR hs1) (XREAL_0.mul_isReal hlamR hr),
      (EUCLID.th52 _ _).2, convex_comb_eq_add hlamR hr hr, sub_self_c hr, mul_zero_c hlamR, add_zero_c hr]

private theorem midpoint_eq {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (FUNCT_3.one /ᶜ CARD_1.num2) *ᶜ a +ᶜ (FUNCT_3.one /ᶜ CARD_1.num2) *ᶜ b = (a +ᶜ b) /ᶜ CARD_1.num2 := by
  rw [← XCMPLX_1.th8 (realC half_isReal) (realC ha) (realC hb),
      XCMPLX_0.mul_comm (realC half_isReal) (XCMPLX_0.add_isComplex (realC ha) (realC hb)),
      XCMPLX_0.def9 FUNCT_3.one CARD_1.num2, one_mul_c (XREAL_0.inv_isReal two_isReal),
      ← XCMPLX_0.def9 (a +ᶜ b) CARD_1.num2]

/-- `TOPREAL3:13` (`Th13`): `p`1 ≠ q`1 ∧ p`2 = q`2 → |[(p`1 + q`1)/2, p`2]| ∈ LSeg(p, q)`. -/
theorem th13 {p q : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (_hne : EUCLID.coord1 p ≠ EUCLID.coord1 q) (h2 : EUCLID.coord2 p = EUCLID.coord2 q) :
    EUCLID.point2 ((EUCLID.coord1 p +ᶜ EUCLID.coord1 q) /ᶜ CARD_1.num2) (EUCLID.coord2 p) ∈
      TOPREAL1.LSeg2 p q := by
  refine (LSeg2_mem hp hq).mpr ⟨FUNCT_3.one /ᶜ CARD_1.num2, half_isReal, half_ge0, half_le1, ?_⟩
  rw [one_sub_half, EUCLID.th57 half_isReal hp, EUCLID.th57 half_isReal hq,
      EUCLID.th56 (XREAL_0.mul_isReal half_isReal (coord1_isReal hp))
        (XREAL_0.mul_isReal half_isReal (coord2_isReal hp))
        (XREAL_0.mul_isReal half_isReal (coord1_isReal hq))
        (XREAL_0.mul_isReal half_isReal (coord2_isReal hq)),
      midpoint_eq (coord1_isReal hp) (coord1_isReal hq),
      ← h2, midpoint_eq (coord2_isReal hp) (coord2_isReal hp)]
  rw [avg_self (coord2_isReal hp)]

/-- `TOPREAL3:14` (`Th14`): `p`1 = q`1 ∧ p`2 ≠ q`2 → |[p`1, (p`2 + q`2)/2]| ∈ LSeg(p, q)`. -/
theorem th14 {p q : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (h1 : EUCLID.coord1 p = EUCLID.coord1 q) (_hne : EUCLID.coord2 p ≠ EUCLID.coord2 q) :
    EUCLID.point2 (EUCLID.coord1 p) ((EUCLID.coord2 p +ᶜ EUCLID.coord2 q) /ᶜ CARD_1.num2) ∈
      TOPREAL1.LSeg2 p q := by
  refine (LSeg2_mem hp hq).mpr ⟨FUNCT_3.one /ᶜ CARD_1.num2, half_isReal, half_ge0, half_le1, ?_⟩
  rw [one_sub_half, EUCLID.th57 half_isReal hp, EUCLID.th57 half_isReal hq,
      EUCLID.th56 (XREAL_0.mul_isReal half_isReal (coord1_isReal hp))
        (XREAL_0.mul_isReal half_isReal (coord2_isReal hp))
        (XREAL_0.mul_isReal half_isReal (coord1_isReal hq))
        (XREAL_0.mul_isReal half_isReal (coord2_isReal hq)),
      ← h1, midpoint_eq (coord1_isReal hp) (coord1_isReal hp),
      midpoint_eq (coord2_isReal hp) (coord2_isReal hq)]
  rw [avg_self (coord1_isReal hp)]

/-! ## Section 2: `LSeg(f, i)`, `L~f`, Restrictions, and Concatenations (`Th15`–`Th20`) -/

/-- `TOPREAL3:15` (`Th15`): for `f = <*p, p1, q*>`, if `i ≠ 0` and `j > i + 1`, then `LSeg(f, j) = ∅`. -/
theorem th15 {p p1 q i j : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hi0 : i ≠ ∅) (hgt : i +ᶜ FUNCT_3.one <ᵉ j) :
    TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.tripleSeq p p1 q) j = ∅ := by
  have hfs := FINSEQ_1.tripleSeq_isFinSequence p p1 q
  have hlen : FINSEQ_1.len (FINSEQ_1.tripleSeq p p1 q) = CARD_1.num3 := ((FINSEQ_1.th45 hfs).mp rfl).1
  apply TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural
  rintro ⟨_, hjlen⟩
  rw [hlen] at hjlen
  have hi1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i := by
    rcases XXREAL_0.le_connected (realE one_isReal) (realE (nat_isReal hi)) with h | h
    · exact h
    · by_cases heq : i = FUNCT_3.one
      · exact heq.symm ▸ XXREAL_0.le_refl (realE one_isReal)
      · exact absurd (NAT_1.th14 hi ⟨h, heq⟩) hi0
  have hi1_ge2 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one := by
    have := (XREAL_1.th6 one_isReal (nat_isReal hi) one_isReal).mp hi1
    rwa [one_add_one] at this
  have h2_le_j : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ j :=
    XXREAL_0.th2 (realE two_isReal) (realE (XREAL_0.add_isReal (nat_isReal hi) one_isReal))
      (realE (nat_isReal hj)) hi1_ge2 hgt.1
  have h2_ne_j : (CARD_1.num2 : TarskiSet.{u}) ≠ j := fun h => by
    subst h
    exact hgt.2 (XXREAL_0.th1 (realE (XREAL_0.add_isReal (nat_isReal hi) one_isReal)) (realE two_isReal) hgt.1 hi1_ge2)
  have hj_le_2 : j ≤ᵉ CARD_1.num2 := by
    rw [← two_add_one] at hjlen
    exact (XREAL_1.th6 (nat_isReal hj) two_isReal one_isReal).mpr hjlen
  exact h2_ne_j (XXREAL_0.th1 (realE two_isReal) (realE (nat_isReal hj)) h2_le_j hj_le_2)

/-- `TOPREAL3:16` (`Th16`): `L~<*p1, p2, p3*> = LSeg(p1, p2) ∪ LSeg(p2, p3)`. -/
theorem th16 (p1 p2 p3 : TarskiSet.{u}) :
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.tripleSeq p1 p2 p3) =
      TOPREAL1.LSeg2 p1 p2 ∪ TOPREAL1.LSeg2 p2 p3 := by
  have hfs := FINSEQ_1.tripleSeq_isFinSequence p1 p2 p3
  have ⟨hlen, h1, h2, h3⟩ := (FINSEQ_1.th45 hfs).mp rfl
  have hseg1 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.tripleSeq p1 p2 p3) FUNCT_3.one =
      TOPREAL1.LSeg2 p1 p2 := by
    rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural (XXREAL_0.le_refl (realE one_isReal))
          (by rw [hlen, one_add_one]; exact two_le_three)]
    change TOPREAL1.LSeg2 (FUNCT_1.apply _ FUNCT_3.one) (FUNCT_1.apply _ (FUNCT_3.one +ᶜ FUNCT_3.one)) = _
    rw [one_add_one, h1, h2]
  have hseg2 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.tripleSeq p1 p2 p3) CARD_1.num2 =
      TOPREAL1.LSeg2 p2 p3 := by
    rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural one_le_two
          (by rw [hlen, two_add_one]; exact XXREAL_0.le_refl (realE three_isReal))]
    change TOPREAL1.LSeg2 (FUNCT_1.apply _ CARD_1.num2) (FUNCT_1.apply _ (CARD_1.num2 +ᶜ FUNCT_3.one)) = _
    rw [two_add_one, h2, h3]
  apply TARSKI.extensionality; intro x
  rw [TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural, XBOOLE_0.def3]
  constructor
  · rintro ⟨i, hi, hi1, hi2, hx⟩
    rw [hlen] at hi2
    have hi_le_2 : i ≤ᵉ CARD_1.num2 := by
      rw [← two_add_one] at hi2
      exact (XREAL_1.th6 (nat_isReal hi) two_isReal one_isReal).mpr hi2
    by_cases heq1 : i = FUNCT_3.one
    · subst heq1; exact Or.inl (hseg1 ▸ hx)
    · right
      have hi_eq_2 : i = CARD_1.num2 := by
        rcases XXREAL_0.le_connected (realE two_isReal) (realE (nat_isReal hi)) with hge2 | hle2
        · exact XXREAL_0.th1 (realE (nat_isReal hi)) (realE two_isReal) hi_le_2 hge2
        · by_cases hi2eq : i = CARD_1.num2
          · exact hi2eq
          · have hlt2 : i <ᵉ FUNCT_3.one +ᶜ FUNCT_3.one := by rw [one_add_one]; exact ⟨hle2, hi2eq⟩
            have hle1 := (NAT_1.th13 hi one_isNat).mp hlt2
            exact absurd (XXREAL_0.th1 (realE (nat_isReal hi)) (realE one_isReal) hle1 hi1) heq1
      subst hi_eq_2; exact hseg2 ▸ hx
  · rintro (hx1 | hx2)
    · exact ⟨FUNCT_3.one, one_isNat, XXREAL_0.le_refl (realE one_isReal),
        by rw [hlen, one_add_one]; exact two_le_three, hseg1.symm ▸ hx1⟩
    · exact ⟨CARD_1.num2, EUCLID.two_isNatural, one_le_two,
        by rw [hlen, two_add_one]; exact XXREAL_0.le_refl (realE three_isReal), hseg2.symm ▸ hx2⟩

/-- `TOPREAL3:17` (`Th17`): if `j ∈ dom (f|i)` and `j + 1 ∈ dom (f|i)`, then `LSeg(f, j) = LSeg(f|i, j)`. -/
theorem th17 {f i j : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hj_dom : j ∈ RELAT_1.dom (FINSEQ_1.cut f i))
    (hj1_dom : j +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.cut f i)) :
    TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f j =
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f i) j := by
  have hcut_fs : FINSEQ_1.isFinSequence (FINSEQ_1.cut f i) := FINSEQ_1.cut_isFinSequence hf.1 hi
  have hj1Nat : ORDINAL1.isNatural (j +ᶜ FUNCT_3.one) := by
    rw [← NAT_1.th38 hj]; exact ORDINAL1.succ_isNatural hj
  have hj_seg : j ∈ FINSEQ_1.Seg (FINSEQ_1.len (FINSEQ_1.cut f i)) := by
    rw [FINSEQ_1.def3 hcut_fs]; exact hj_dom
  have hj1_seg : j +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg (FINSEQ_1.len (FINSEQ_1.cut f i)) := by
    rw [FINSEQ_1.def3 hcut_fs]; exact hj1_dom
  have h1_le_j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j := ((FINSEQ_1.th1 hj).mp hj_seg).1
  have hj1_le_cut : j +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.cut f i) := ((FINSEQ_1.th1 hj1Nat).mp hj1_seg).2
  have hcut_dom_sub : RELAT_1.dom (FINSEQ_1.cut f i) ⊆ RELAT_1.dom f := RELAT_1.th60
  have hj1_dom_f : j +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := hcut_dom_sub _ hj1_dom
  have hj1_le_f : j +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := by
    rw [← FINSEQ_1.def3 hf.1] at hj1_dom_f
    exact ((FINSEQ_1.th1 hj1Nat).mp hj1_dom_f).2
  rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1_le_j hj1_le_f,
      TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1_le_j hj1_le_cut]
  change TOPREAL1.LSeg2 (FUNCT_1.apply f j) (FUNCT_1.apply f (j +ᶜ FUNCT_3.one)) =
    TOPREAL1.LSeg2 (FUNCT_1.apply (RELAT_1.restrict f (FINSEQ_1.Seg i)) j)
      (FUNCT_1.apply (RELAT_1.restrict f (FINSEQ_1.Seg i)) (j +ᶜ FUNCT_3.one))
  rw [FUNCT_1.th47 hf.1.1.2 hj_dom, FUNCT_1.th47 hf.1.1.2 hj1_dom]

/-- `TOPREAL3:18` (`Th18`): if `j ∈ dom f` and `j + 1 ∈ dom f`, then `LSeg(f ^ h, j) = LSeg(f, j)`. -/
theorem th18 {f h j : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hh : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier h)
    (hj : ORDINAL1.isNatural j)
    (hj_dom : j ∈ RELAT_1.dom f) (hj1_dom : j +ᶜ FUNCT_3.one ∈ RELAT_1.dom f) :
    TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.concat f h) j =
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f j := by
  have hj1Nat : ORDINAL1.isNatural (j +ᶜ FUNCT_3.one) := by
    rw [← NAT_1.th38 hj]; exact ORDINAL1.succ_isNatural hj
  have h1_le_j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j :=
    ((FINSEQ_1.th1 hj).mp (FINSEQ_1.def3 hf.1 ▸ hj_dom)).1
  have hj1_le_f : j +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f :=
    ((FINSEQ_1.th1 hj1Nat).mp (FINSEQ_1.def3 hf.1 ▸ hj1_dom)).2
  have hlen_le : FINSEQ_1.len f ≤ᵉ FINSEQ_1.len (FINSEQ_1.concat f h) := by
    rw [FINSEQ_1.th22 hf.1 hh.1]
    have := (XREAL_1.th6 zero_isReal (nat_isReal (FINSEQ_1.len_isNatural hh.1))
      (nat_isReal (FINSEQ_1.len_isNatural hf.1))).mp (NAT_1.th2 (FINSEQ_1.len_isNatural hh.1))
    rwa [zero_add_c (nat_isReal (FINSEQ_1.len_isNatural hf.1)),
         XCMPLX_0.add_comm (realC (nat_isReal (FINSEQ_1.len_isNatural hh.1)))
           (realC (nat_isReal (FINSEQ_1.len_isNatural hf.1)))] at this
  have hj1_le_fh : j +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.concat f h) :=
    XXREAL_0.th2 (realE (nat_isReal hj1Nat)) (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1)))
      (realE (nat_isReal (FINSEQ_1.len_isNatural (FINSEQ_1.concat_isFinSequence hf.1 hh.1)))) hj1_le_f hlen_le
  rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1_le_j hj1_le_fh,
      TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1_le_j hj1_le_f]
  change TOPREAL1.LSeg2 (FUNCT_1.apply (FINSEQ_1.concat f h) j) (FUNCT_1.apply (FINSEQ_1.concat f h) (j +ᶜ FUNCT_3.one)) =
    TOPREAL1.LSeg2 (FUNCT_1.apply f j) (FUNCT_1.apply f (j +ᶜ FUNCT_3.one))
  rw [(FINSEQ_1.def7 hf.1 hh.1).2.1 j hj_dom, (FINSEQ_1.def7 hf.1 hh.1).2.1 (j +ᶜ FUNCT_3.one) hj1_dom]

/-- `TOPREAL3:19` (`Th19`): `LSeg(f, i) ⊆ L~f`. -/
theorem th19 {n f i : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hi : ORDINAL1.isNatural i) :
    TOPREAL1.LSegSeq n hn f i ⊆ TOPREAL1.L_tilde n hn f := by
  intro x hx
  by_cases hb : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f
  · exact (TOPREAL1.mem_L_tilde_iff hn).mpr ⟨i, hi, hb.1, hb.2, hx⟩
  · rw [TOPREAL1.LSegSeq_of_not_bounds hn hb] at hx
    exact absurd hx (XBOOLE_0.empty_iff x).mp

/-- `TOPREAL3:20` (`Th20`): `L~(f|i) ⊆ L~f`. -/
theorem th20 {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hi : ORDINAL1.isNatural i) :
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f i) ⊆
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f := by
  have hcut_fs := FINSEQ_1.cut_isFinSequence hf.1 hi
  intro x hx
  obtain ⟨j, hj, hj1, hj2, hxj⟩ := (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mp hx
  have hj1Nat : ORDINAL1.isNatural (j +ᶜ FUNCT_3.one) := by
    rw [← NAT_1.th38 hj]; exact ORDINAL1.succ_isNatural hj
  have hj_le_j1 : j ≤ᵉ j +ᶜ FUNCT_3.one := by
    have := (XREAL_1.th6 zero_isReal one_isReal (nat_isReal hj)).mp XREAL_0.lm8
    rwa [zero_add_c (nat_isReal hj), XCMPLX_0.add_comm one_isComplex (realC (nat_isReal hj))] at this
  have hj_dom : j ∈ RELAT_1.dom (FINSEQ_1.cut f i) := by
    rw [← FINSEQ_1.def3 hcut_fs]
    exact (FINSEQ_1.th1 hj).mpr ⟨hj1,
      XXREAL_0.th2 (realE (nat_isReal hj)) (realE (nat_isReal hj1Nat))
        (realE (nat_isReal (FINSEQ_1.len_isNatural hcut_fs))) hj_le_j1 hj2⟩
  have hj1_dom : j +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.cut f i) := by
    rw [← FINSEQ_1.def3 hcut_fs]
    exact (FINSEQ_1.th1 hj1Nat).mpr ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hj))
      (realE (nat_isReal hj1Nat)) hj1 hj_le_j1, hj2⟩
  rw [← th17 hf hi hj hj_dom hj1_dom] at hxj
  exact th19 EUCLID.two_isNatural hj x hxj

/-! ## Section 3: Euclidean Balls and Line Segments (`Th21`–`Th25`) -/

private theorem euclid_dist_eq {n x y : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx : x ∈ (EUCLID.TOP_REAL n hn).carrier) (hy : y ∈ (EUCLID.TOP_REAL n hn).carrier) :
    METRIC_1.dist (EUCLID.Euclid n) x y = EUCLID.norm (VALUED_1.fsub x y) :=
  EUCLID.def6 (EUCLID.th22 hn ▸ hx) (EUCLID.th22 hn ▸ hy)

/-- `TOPREAL3:21` (`Th21`): Euclidean open balls are convex: `p1, p2 ∈ Ball(u, r) → LSeg(p1, p2) ⊆ Ball(u, r)`. -/
theorem th21 {n p1 p2 u r : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hu : u ∈ (EUCLID.Euclid n).carrier) (hr : XREAL_0.isReal r)
    (h1 : p1 ∈ METRIC_1.Ball (EUCLID.Euclid n) u r)
    (h2 : p2 ∈ METRIC_1.Ball (EUCLID.Euclid n) u r) :
    TOPREAL1.LSegN n hn p1 p2 ⊆ METRIC_1.Ball (EUCLID.Euclid n) u r := by
  have huTR : u ∈ (EUCLID.TOP_REAL n hn).carrier := (EUCLID.th22 hn).symm ▸ hu
  have hp1E : p1 ∈ (EUCLID.Euclid n).carrier := tr_to_euclid hn hp1
  have hp2E : p2 ∈ (EUCLID.Euclid n).carrier := tr_to_euclid hn hp2
  have hd1 : METRIC_1.dist (EUCLID.Euclid n) u p1 <ᵉ r :=
    ((METRIC_1.th11 (mem_elem hu) (mem_elem hp1E)).mp h1).2
  have hd2 : METRIC_1.dist (EUCLID.Euclid n) u p2 <ᵉ r :=
    ((METRIC_1.th11 (mem_elem hu) (mem_elem hp2E)).mp h2).2
  rw [euclid_dist_eq hn huTR hp1] at hd1
  rw [euclid_dist_eq hn huTR hp2] at hd2
  have huR : u ∈ EUCLID.REALn n := hu
  have hp1R : p1 ∈ EUCLID.REALn n := hp1E
  have hp2R : p2 ∈ EUCLID.REALn n := hp2E
  have hup1_mem := EUCLID.fsub_mem_REALn hn huR hp1R
  have hup2_mem := EUCLID.fsub_mem_REALn hn huR hp2R
  intro x hx
  have hxTR : x ∈ (EUCLID.TOP_REAL n hn).carrier := RLTOPSP1.LSeg_sub _ _ _ x hx
  have hxE : x ∈ (EUCLID.Euclid n).carrier := tr_to_euclid hn hxTR
  obtain ⟨lam, hlamR, hlam0, hlam1, rfl⟩ :=
    (RLTOPSP1.LSeg_mem (EUCLID.TOP_REAL_nonempty hn) hp1 hp2).mp hx
  have h1lamR := XREAL_0.sub_isReal one_isReal hlamR
  have h1lam0 : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_3.one -ᶜ lam := XREAL_1.th48 hlamR one_isReal hlam1
  -- Show u - ((1 - lam)*p1 + lam*p2) = (1 - lam)*(u - p1) + lam*(u - p2)
  have hV := EUCLID.TOP_REAL_isRealLinearSpace hn
  have htr_smul : ∀ a v, XREAL_0.isReal a → v ∈ (EUCLID.TOP_REAL n hn).carrier →
      RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct a v ∈ (EUCLID.TOP_REAL n hn).carrier :=
    fun a v ha hv => by rw [EUCLID.th65 hn ha hv, EUCLID.th22 hn]; exact EUCLID.smul_mem_REALn hn ha (EUCLID.th22 hn ▸ hv)
  have htr_neg : ∀ v, v ∈ (EUCLID.TOP_REAL n hn).carrier →
      ALGSTR_0.neg (EUCLID.TOP_REAL n hn).toAddLoopStr v ∈ (EUCLID.TOP_REAL n hn).carrier :=
    fun v hv => by rw [EUCLID.th68 hn hv, EUCLID.th22 hn]; exact EUCLID.fneg_mem_REALn hn (EUCLID.th22 hn ▸ hv)
  have htr_add : ∀ v w, v ∈ (EUCLID.TOP_REAL n hn).carrier → w ∈ (EUCLID.TOP_REAL n hn).carrier →
      ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma v w ∈ (EUCLID.TOP_REAL n hn).carrier :=
    fun v w hv hw => by rw [EUCLID.th64 hn hv hw, EUCLID.th22 hn]; exact EUCLID.fadd_mem_REALn hn (EUCLID.th22 hn ▸ hv) (EUCLID.th22 hn ▸ hw)
  have hsub_decomp : VALUED_1.fsub u (ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ lam) p1)
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct lam p2)) =
      VALUED_1.fadd (VALUED_1.smul (FUNCT_3.one -ᶜ lam) (VALUED_1.fsub u p1))
        (VALUED_1.smul lam (VALUED_1.fsub u p2)) := by
    have hsub1 : ALGSTR_0.sub (EUCLID.TOP_REAL n hn).toAddLoopStr u p1 ∈ (EUCLID.TOP_REAL n hn).carrier :=
      htr_add _ _ huTR (htr_neg _ hp1)
    have hsub2 : ALGSTR_0.sub (EUCLID.TOP_REAL n hn).toAddLoopStr u p2 ∈ (EUCLID.TOP_REAL n hn).carrier :=
      htr_add _ _ huTR (htr_neg _ hp2)
    rw [← EUCLID.th69 hn huTR hxTR,
        ← EUCLID.th69 hn huTR hp1, ← EUCLID.th69 hn huTR hp2,
        ← EUCLID.th65 hn h1lamR hsub1,
        ← EUCLID.th65 hn hlamR hsub2,
        ← EUCLID.th64 hn (htr_smul _ _ h1lamR hsub1) (htr_smul _ _ hlamR hsub2)]
    have hu_split : u = ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ lam) u)
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct lam u) := by
      rw [← EUCLID.th33 hn h1lamR hlamR huTR,
          ← XCMPLX_1.th27 one_isComplex (realC hlamR), (EUCLID.th29 hn huTR).1]
    have ha1 := htr_smul _ _ h1lamR huTR
    have ha2 := htr_smul _ _ hlamR huTR
    have hb1 := htr_smul _ _ h1lamR hp1
    have hb2 := htr_smul _ _ hlamR hp2
    have hnb1 := htr_neg _ hb1
    have hnb2 := htr_neg _ hb2
    rw [EUCLID.th49 hn h1lamR huTR hp1, EUCLID.th49 hn hlamR huTR hp2]
    change ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma u
      (ALGSTR_0.neg (EUCLID.TOP_REAL n hn).toAddLoopStr (ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma _ _)) =
      ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
        (ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma _ _)
        (ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma _ _)
    rw [EUCLID.th38 hn hb1 hb2]
    change ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma u
      (ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma _ _) = _
    have hstep := congrArg (fun z => ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma z
      (ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
        (ALGSTR_0.neg (EUCLID.TOP_REAL n hn).toAddLoopStr (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ lam) p1))
        (ALGSTR_0.neg (EUCLID.TOP_REAL n hn).toAddLoopStr (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct lam p2)))) hu_split
    rw [hstep]
    change ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
      (ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma _ _)
      (ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma _ _) = _
    rw [EUCLID.th26 hn ha1 ha2 (htr_add _ _ hnb1 hnb2),
        ← EUCLID.th26 hn ha2 hnb1 hnb2,
        hV.2.1 _ _ (mem_elem ha2) (mem_elem hnb1),
        EUCLID.th26 hn hnb1 ha2 hnb2,
        ← EUCLID.th26 hn ha1 hnb1 (htr_add _ _ ha2 hnb2)]
  -- Apply triangle inequality EUCLID.th12 and homogeneity EUCLID.th11
  have hnorm_le : EUCLID.norm (VALUED_1.fsub u (ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ lam) p1)
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct lam p2))) ≤ᵉ
      (FUNCT_3.one -ᶜ lam) *ᶜ EUCLID.norm (VALUED_1.fsub u p1) +ᶜ
        lam *ᶜ EUCLID.norm (VALUED_1.fsub u p2) := by
    rw [hsub_decomp]
    have htri := EUCLID.th12 hn (EUCLID.smul_mem_REALn hn h1lamR hup1_mem) (EUCLID.smul_mem_REALn hn hlamR hup2_mem)
    rw [EUCLID.th11 h1lamR (EUCLID.th24 hn ((EUCLID.th22 hn).symm ▸ hup1_mem)),
        EUCLID.th11 hlamR (EUCLID.th24 hn ((EUCLID.th22 hn).symm ▸ hup2_mem)),
        COMPLEX1.th43 h1lamR h1lam0, COMPLEX1.th43 hlamR hlam0] at htri
    exact htri
  have hcomb_lt : (FUNCT_3.one -ᶜ lam) *ᶜ EUCLID.norm (VALUED_1.fsub u p1) +ᶜ
      lam *ᶜ EUCLID.norm (VALUED_1.fsub u p2) <ᵉ r := by
    have hn1R := EUCLID.norm_isReal (VALUED_1.fsub u p1)
    have hn2R := EUCLID.norm_isReal (VALUED_1.fsub u p2)
    have hr_split : (FUNCT_3.one -ᶜ lam) *ᶜ r +ᶜ lam *ᶜ r = r := by
      rw [convex_comb_eq_add hlamR hr hr, sub_self_c hr, mul_zero_c hlamR, add_zero_c hr]
    rw [← hr_split]
    by_cases hlamz : lam = ∅
    · subst hlamz
      have h10 : FUNCT_3.one -ᶜ (∅ : TarskiSet.{u}) = FUNCT_3.one := by
        have h := XCMPLX_1.th27 one_isComplex zero_isComplex
        rw [add_zero_c (XREAL_0.sub_isReal one_isReal zero_isReal)] at h; exact h.symm
      rw [h10, one_mul_c hn1R, one_mul_c hr,
          XCMPLX_0.mul_comm zero_isComplex (realC hn2R), mul_zero_c hn2R,
          XCMPLX_0.mul_comm zero_isComplex (realC hr), mul_zero_c hr,
          add_zero_c hn1R, add_zero_c hr]
      exact hd1
    · have hlam_pos : (∅ : TarskiSet.{u}) <ᵉ lam := ⟨hlam0, fun h => hlamz h.symm⟩
      have hterm2_lt : lam *ᶜ EUCLID.norm (VALUED_1.fsub u p2) <ᵉ lam *ᶜ r := by
        rw [XCMPLX_0.mul_comm (realC hlamR) (realC hn2R), XCMPLX_0.mul_comm (realC hlamR) (realC hr)]
        exact XREAL_1.th68 hn2R hr hlamR hlam_pos hd2
      have hterm1_le : (FUNCT_3.one -ᶜ lam) *ᶜ EUCLID.norm (VALUED_1.fsub u p1) ≤ᵉ (FUNCT_3.one -ᶜ lam) *ᶜ r := by
        rw [XCMPLX_0.mul_comm (realC h1lamR) (realC hn1R), XCMPLX_0.mul_comm (realC h1lamR) (realC hr)]
        exact XREAL_1.th64 hn1R hr h1lamR hd1.1 h1lam0
      rw [XCMPLX_0.add_comm (realC (XREAL_0.mul_isReal h1lamR hn1R)) (realC (XREAL_0.mul_isReal hlamR hn2R)),
          XCMPLX_0.add_comm (realC (XREAL_0.mul_isReal h1lamR hr)) (realC (XREAL_0.mul_isReal hlamR hr))]
      exact XREAL_1.th8 (XREAL_0.mul_isReal hlamR hn2R) (XREAL_0.mul_isReal hlamR hr)
        (XREAL_0.mul_isReal h1lamR hn1R) (XREAL_0.mul_isReal h1lamR hr) hterm2_lt hterm1_le
  have hdist_lt : METRIC_1.dist (EUCLID.Euclid n) u
      (ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ lam) p1)
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct lam p2)) <ᵉ r := by
    rw [euclid_dist_eq hn huTR hxTR]
    exact lt_of_le_of_lt_r (EUCLID.norm_isReal _)
      (XREAL_0.add_isReal (XREAL_0.mul_isReal h1lamR (EUCLID.norm_isReal _))
        (XREAL_0.mul_isReal hlamR (EUCLID.norm_isReal _)))
      hr hnorm_le hcomb_lt
  exact (METRIC_1.th11 (mem_elem hu) (mem_elem hxE)).mpr ⟨EUCLID.Euclid_nonempty hn, hdist_lt⟩

/-- `TOPREAL3:22` (`Th22`): projecting `p2 = |[r2, s2]| ∈ Ball(|[r1, s1]|, r)` onto `|[r2, s1]|` stays in the ball. -/
theorem th22 {r1 s1 r2 s2 r : TarskiSet.{u}}
    (hr1 : XREAL_0.isReal r1) (hs1 : XREAL_0.isReal s1)
    (hr2 : XREAL_0.isReal r2) (hs2 : XREAL_0.isReal s2) (hr : XREAL_0.isReal r)
    (h2 : EUCLID.point2 r2 s2 ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) (EUCLID.point2 r1 s1) r) :
    EUCLID.point2 r2 s1 ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) (EUCLID.point2 r1 s1) r := by
  have hp1 := EUCLID.point2_mem_TOP_REAL_2 hr1 hs1
  have hp2 := EUCLID.point2_mem_TOP_REAL_2 hr2 hs2
  have hp := EUCLID.point2_mem_TOP_REAL_2 hr2 hs1
  have huE : EUCLID.point2 r1 s1 ∈ (EUCLID.Euclid CARD_1.num2).carrier := tr_to_euclid EUCLID.two_isNatural hp1
  have hp2E : EUCLID.point2 r2 s2 ∈ (EUCLID.Euclid CARD_1.num2).carrier := tr_to_euclid EUCLID.two_isNatural hp2
  have hpE : EUCLID.point2 r2 s1 ∈ (EUCLID.Euclid CARD_1.num2).carrier := tr_to_euclid EUCLID.two_isNatural hp
  have hd2 : METRIC_1.dist (EUCLID.Euclid CARD_1.num2) (EUCLID.point2 r1 s1) (EUCLID.point2 r2 s2) <ᵉ r :=
    ((METRIC_1.th11 (mem_elem huE) (mem_elem hp2E)).mp h2).2
  have hd2_eq : METRIC_1.dist (EUCLID.Euclid CARD_1.num2) (EUCLID.point2 r1 s1) (EUCLID.point2 r2 s2) =
      SQUARE_1.sqrt (SQUARE_1.sq (r1 -ᶜ r2) +ᶜ SQUARE_1.sq (s1 -ᶜ s2)) := by
    change BINOP_1.apply2 (EUCLID.Pitag_dist CARD_1.num2) _ _ = _
    rw [th7 hp1 hp2, (EUCLID.th52 r1 s1).1, (EUCLID.th52 r2 s2).1,
        (EUCLID.th52 r1 s1).2, (EUCLID.th52 r2 s2).2]
  have hdp_eq : METRIC_1.dist (EUCLID.Euclid CARD_1.num2) (EUCLID.point2 r1 s1) (EUCLID.point2 r2 s1) =
      SQUARE_1.sqrt (SQUARE_1.sq (r1 -ᶜ r2)) := by
    change BINOP_1.apply2 (EUCLID.Pitag_dist CARD_1.num2) _ _ = _
    rw [th7 hp1 hp, (EUCLID.th52 r1 s1).1, (EUCLID.th52 r2 s1).1,
        (EUCLID.th52 r1 s1).2, (EUCLID.th52 r2 s1).2, sub_self_c hs1,
        show SQUARE_1.sq (∅ : TarskiSet.{u}) = ∅ from mul_zero_c zero_isReal,
        add_zero_c (SQUARE_1.sq_isReal (XREAL_0.sub_isReal hr1 hr2))]
  have haR := XREAL_0.mul_isReal (XREAL_0.sub_isReal hr1 hr2) (XREAL_0.sub_isReal hr1 hr2)
  have hbR := XREAL_0.mul_isReal (XREAL_0.sub_isReal hs1 hs2) (XREAL_0.sub_isReal hs1 hs2)
  have ha0 : (∅ : TarskiSet.{u}) ≤ᵉ SQUARE_1.sq (r1 -ᶜ r2) := XREAL_1.th63 (XREAL_0.sub_isReal hr1 hr2)
  have hb0 : (∅ : TarskiSet.{u}) ≤ᵉ SQUARE_1.sq (s1 -ᶜ s2) := XREAL_1.th63 (XREAL_0.sub_isReal hs1 hs2)
  have hle_sum : SQUARE_1.sq (r1 -ᶜ r2) ≤ᵉ SQUARE_1.sq (r1 -ᶜ r2) +ᶜ SQUARE_1.sq (s1 -ᶜ s2) := by
    have := (XREAL_1.th6 zero_isReal hbR haR).mp hb0
    rwa [zero_add_c haR, XCMPLX_0.add_comm (realC hbR) (realC haR)] at this
  have hsqrt_le : SQUARE_1.sqrt (SQUARE_1.sq (r1 -ᶜ r2)) ≤ᵉ
      SQUARE_1.sqrt (SQUARE_1.sq (r1 -ᶜ r2) +ᶜ SQUARE_1.sq (s1 -ᶜ s2)) :=
    SQUARE_1.th26 haR (XREAL_0.add_isReal haR hbR) ha0 hle_sum
  have hdp_lt : METRIC_1.dist (EUCLID.Euclid CARD_1.num2) (EUCLID.point2 r1 s1) (EUCLID.point2 r2 s1) <ᵉ r := by
    rw [hdp_eq]; rw [hd2_eq] at hd2
    exact lt_of_le_of_lt_r (SQUARE_1.sqrt_isReal _) (SQUARE_1.sqrt_isReal _) hr hsqrt_le hd2
  exact (METRIC_1.th11 (mem_elem huE) (mem_elem hpE)).mpr ⟨EUCLID.Euclid_nonempty EUCLID.two_isNatural, hdp_lt⟩

/-- `TOPREAL3:23` (`Th23`): vertical midpoint of two points in `Ball(u, r)` lies in `Ball(u, r)`. -/
theorem th23 {s r1 s1 u r : TarskiSet.{u}}
    (hs : XREAL_0.isReal s) (hr1 : XREAL_0.isReal r1) (hs1 : XREAL_0.isReal s1)
    (hu : u ∈ (EUCLID.Euclid CARD_1.num2).carrier) (hr : XREAL_0.isReal r)
    (h1 : EUCLID.point2 s r1 ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (h2 : EUCLID.point2 s s1 ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r) :
    EUCLID.point2 s ((r1 +ᶜ s1) /ᶜ CARD_1.num2) ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r := by
  have hp1 := EUCLID.point2_mem_TOP_REAL_2 hs hr1
  have hp2 := EUCLID.point2_mem_TOP_REAL_2 hs hs1
  have hmid : EUCLID.point2 s ((r1 +ᶜ s1) /ᶜ CARD_1.num2) ∈
      TOPREAL1.LSeg2 (EUCLID.point2 s r1) (EUCLID.point2 s s1) := by
    by_cases heq : r1 = s1
    · subst heq
      have h2r : (r1 +ᶜ r1) /ᶜ CARD_1.num2 = r1 := by
        exact avg_self hr1
      rw [h2r]; exact RLTOPSP1.th68 (EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural) hp1 hp2
    · have := th14 hp1 hp2
        (by rw [(EUCLID.th52 s r1).1, (EUCLID.th52 s s1).1])
        (by rw [(EUCLID.th52 s r1).2, (EUCLID.th52 s s1).2]; exact heq)
      rwa [(EUCLID.th52 s r1).1, (EUCLID.th52 s r1).2, (EUCLID.th52 s s1).2] at this
  exact th21 EUCLID.two_isNatural hp1 hp2 hu hr h1 h2 _ hmid

/-- `TOPREAL3:24` (`Th24`): horizontal midpoint of two points in `Ball(u, r)` lies in `Ball(u, r)`. -/
theorem th24 {r1 s1 s u r : TarskiSet.{u}}
    (hr1 : XREAL_0.isReal r1) (hs1 : XREAL_0.isReal s1) (hs : XREAL_0.isReal s)
    (hu : u ∈ (EUCLID.Euclid CARD_1.num2).carrier) (hr : XREAL_0.isReal r)
    (h1 : EUCLID.point2 r1 s ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (h2 : EUCLID.point2 s1 s ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r) :
    EUCLID.point2 ((r1 +ᶜ s1) /ᶜ CARD_1.num2) s ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r := by
  have hp1 := EUCLID.point2_mem_TOP_REAL_2 hr1 hs
  have hp2 := EUCLID.point2_mem_TOP_REAL_2 hs1 hs
  have hmid : EUCLID.point2 ((r1 +ᶜ s1) /ᶜ CARD_1.num2) s ∈
      TOPREAL1.LSeg2 (EUCLID.point2 r1 s) (EUCLID.point2 s1 s) := by
    by_cases heq : r1 = s1
    · subst heq
      have h2r : (r1 +ᶜ r1) /ᶜ CARD_1.num2 = r1 := by
        exact avg_self hr1
      rw [h2r]; exact RLTOPSP1.th68 (EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural) hp1 hp2
    · have := th13 hp1 hp2
        (by rw [(EUCLID.th52 r1 s).1, (EUCLID.th52 s1 s).1]; exact heq)
        (by rw [(EUCLID.th52 r1 s).2, (EUCLID.th52 s1 s).2])
      rwa [(EUCLID.th52 r1 s).1, (EUCLID.th52 s1 s).1, (EUCLID.th52 r1 s).2] at this
  exact th21 EUCLID.two_isNatural hp1 hp2 hu hr h1 h2 _ hmid

/-- `TOPREAL3:25` (`Th25`): if `|[r1, r2]|, |[s1, s2]| ∈ Ball(u, r)`, then
    `|[r1, s2]| ∈ Ball(u, r) ∨ |[s1, r2]| ∈ Ball(u, r)`. -/
theorem th25 {r1 r2 s1 s2 u r : TarskiSet.{u}}
    (hr1 : XREAL_0.isReal r1) (hr2 : XREAL_0.isReal r2)
    (hs1 : XREAL_0.isReal s1) (hs2 : XREAL_0.isReal s2)
    (hu : u ∈ (EUCLID.Euclid CARD_1.num2).carrier) (hr : XREAL_0.isReal r)
    (h1 : EUCLID.point2 r1 r2 ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (h2 : EUCLID.point2 s1 s2 ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r) :
    EUCLID.point2 r1 s2 ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r ∨
    EUCLID.point2 s1 r2 ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r := by
  have huTR : u ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := (EUCLID.th22 EUCLID.two_isNatural).symm ▸ hu
  have hu1R := coord1_isReal huTR
  have hu2R := coord2_isReal huTR
  have hp1 := EUCLID.point2_mem_TOP_REAL_2 hr1 hr2
  have hp2 := EUCLID.point2_mem_TOP_REAL_2 hs1 hs2
  have hpa := EUCLID.point2_mem_TOP_REAL_2 hr1 hs2
  have hpb := EUCLID.point2_mem_TOP_REAL_2 hs1 hr2
  have hd1 : METRIC_1.dist (EUCLID.Euclid CARD_1.num2) u (EUCLID.point2 r1 r2) <ᵉ r :=
    ((METRIC_1.th11 (mem_elem hu) (mem_elem (tr_to_euclid EUCLID.two_isNatural hp1))).mp h1).2
  have hd2 : METRIC_1.dist (EUCLID.Euclid CARD_1.num2) u (EUCLID.point2 s1 s2) <ᵉ r :=
    ((METRIC_1.th11 (mem_elem hu) (mem_elem (tr_to_euclid EUCLID.two_isNatural hp2))).mp h2).2
  let a1 := SQUARE_1.sq (EUCLID.coord1 u -ᶜ r1)
  let a2 := SQUARE_1.sq (EUCLID.coord2 u -ᶜ r2)
  let b1 := SQUARE_1.sq (EUCLID.coord1 u -ᶜ s1)
  let b2 := SQUARE_1.sq (EUCLID.coord2 u -ᶜ s2)
  have ha1R : XREAL_0.isReal a1 := XREAL_0.mul_isReal (XREAL_0.sub_isReal hu1R hr1) (XREAL_0.sub_isReal hu1R hr1)
  have ha2R : XREAL_0.isReal a2 := XREAL_0.mul_isReal (XREAL_0.sub_isReal hu2R hr2) (XREAL_0.sub_isReal hu2R hr2)
  have hb1R : XREAL_0.isReal b1 := XREAL_0.mul_isReal (XREAL_0.sub_isReal hu1R hs1) (XREAL_0.sub_isReal hu1R hs1)
  have hb2R : XREAL_0.isReal b2 := XREAL_0.mul_isReal (XREAL_0.sub_isReal hu2R hs2) (XREAL_0.sub_isReal hu2R hs2)
  have ha1_0 : (∅ : TarskiSet.{u}) ≤ᵉ a1 := XREAL_1.th63 (XREAL_0.sub_isReal hu1R hr1)
  have ha2_0 : (∅ : TarskiSet.{u}) ≤ᵉ a2 := XREAL_1.th63 (XREAL_0.sub_isReal hu2R hr2)
  have hb1_0 : (∅ : TarskiSet.{u}) ≤ᵉ b1 := XREAL_1.th63 (XREAL_0.sub_isReal hu1R hs1)
  have hb2_0 : (∅ : TarskiSet.{u}) ≤ᵉ b2 := XREAL_1.th63 (XREAL_0.sub_isReal hu2R hs2)
  have hd1_eq : METRIC_1.dist (EUCLID.Euclid CARD_1.num2) u (EUCLID.point2 r1 r2) = SQUARE_1.sqrt (a1 +ᶜ a2) := by
    change BINOP_1.apply2 (EUCLID.Pitag_dist CARD_1.num2) _ _ = _
    rw [th7 huTR hp1, (EUCLID.th52 r1 r2).1, (EUCLID.th52 r1 r2).2]
  have hd2_eq : METRIC_1.dist (EUCLID.Euclid CARD_1.num2) u (EUCLID.point2 s1 s2) = SQUARE_1.sqrt (b1 +ᶜ b2) := by
    change BINOP_1.apply2 (EUCLID.Pitag_dist CARD_1.num2) _ _ = _
    rw [th7 huTR hp2, (EUCLID.th52 s1 s2).1, (EUCLID.th52 s1 s2).2]
  have hda_eq : METRIC_1.dist (EUCLID.Euclid CARD_1.num2) u (EUCLID.point2 r1 s2) = SQUARE_1.sqrt (a1 +ᶜ b2) := by
    change BINOP_1.apply2 (EUCLID.Pitag_dist CARD_1.num2) _ _ = _
    rw [th7 huTR hpa, (EUCLID.th52 r1 s2).1, (EUCLID.th52 r1 s2).2]
  have hdb_eq : METRIC_1.dist (EUCLID.Euclid CARD_1.num2) u (EUCLID.point2 s1 r2) = SQUARE_1.sqrt (b1 +ᶜ a2) := by
    change BINOP_1.apply2 (EUCLID.Pitag_dist CARD_1.num2) _ _ = _
    rw [th7 huTR hpb, (EUCLID.th52 s1 r2).1, (EUCLID.th52 s1 r2).2]
  rcases XXREAL_0.le_connected (realE ha1R) (realE hb1R) with hle | hge
  · left
    have hsum_le : a1 +ᶜ b2 ≤ᵉ b1 +ᶜ b2 := (XREAL_1.th6 ha1R hb1R hb2R).mp hle
    have hab2_0 : (∅ : TarskiSet.{u}) ≤ᵉ a1 +ᶜ b2 := by
      have := (XREAL_1.th6 zero_isReal hb2R ha1R).mp hb2_0
      rw [zero_add_c ha1R, XCMPLX_0.add_comm (realC hb2R) (realC ha1R)] at this
      exact XXREAL_0.th2 (realE zero_isReal) (realE ha1R) (realE (XREAL_0.add_isReal ha1R hb2R)) ha1_0 this
    have hbb2_0 : (∅ : TarskiSet.{u}) ≤ᵉ b1 +ᶜ b2 :=
      XXREAL_0.th2 (realE zero_isReal) (realE (XREAL_0.add_isReal ha1R hb2R))
        (realE (XREAL_0.add_isReal hb1R hb2R)) hab2_0 hsum_le
    have hsqrt_le := SQUARE_1.th26 (XREAL_0.add_isReal ha1R hb2R) (XREAL_0.add_isReal hb1R hb2R) hab2_0 hsum_le
    have hda_lt : METRIC_1.dist (EUCLID.Euclid CARD_1.num2) u (EUCLID.point2 r1 s2) <ᵉ r := by
      rw [hda_eq]; rw [hd2_eq] at hd2
      exact lt_of_le_of_lt_r (SQUARE_1.sqrt_isReal _) (SQUARE_1.sqrt_isReal _) hr hsqrt_le hd2
    exact (METRIC_1.th11 (mem_elem hu) (mem_elem (tr_to_euclid EUCLID.two_isNatural hpa))).mpr
      ⟨EUCLID.Euclid_nonempty EUCLID.two_isNatural, hda_lt⟩
  · right
    have hsum_le : b1 +ᶜ a2 ≤ᵉ a1 +ᶜ a2 := (XREAL_1.th6 hb1R ha1R ha2R).mp hge
    have hba2_0 : (∅ : TarskiSet.{u}) ≤ᵉ b1 +ᶜ a2 := by
      have := (XREAL_1.th6 zero_isReal ha2R hb1R).mp ha2_0
      rw [zero_add_c hb1R, XCMPLX_0.add_comm (realC ha2R) (realC hb1R)] at this
      exact XXREAL_0.th2 (realE zero_isReal) (realE hb1R) (realE (XREAL_0.add_isReal hb1R ha2R)) hb1_0 this
    have haa2_0 : (∅ : TarskiSet.{u}) ≤ᵉ a1 +ᶜ a2 :=
      XXREAL_0.th2 (realE zero_isReal) (realE (XREAL_0.add_isReal hb1R ha2R))
        (realE (XREAL_0.add_isReal ha1R ha2R)) hba2_0 hsum_le
    have hsqrt_le := SQUARE_1.th26 (XREAL_0.add_isReal hb1R ha2R) (XREAL_0.add_isReal ha1R ha2R) hba2_0 hsum_le
    have hdb_lt : METRIC_1.dist (EUCLID.Euclid CARD_1.num2) u (EUCLID.point2 s1 r2) <ᵉ r := by
      rw [hdb_eq]; rw [hd1_eq] at hd1
      exact lt_of_le_of_lt_r (SQUARE_1.sqrt_isReal _) (SQUARE_1.sqrt_isReal _) hr hsqrt_le hd1
    exact (METRIC_1.th11 (mem_elem hu) (mem_elem (tr_to_euclid EUCLID.two_isNatural hpb))).mpr
      ⟨EUCLID.Euclid_nonempty EUCLID.two_isNatural, hdb_lt⟩


/-! ## Section 4: First Entry into a Ball, L-Shaped Intersections, and S-Sequences (`Th26`–`Th46`) -/

private theorem le_total_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) : a ≤ᵉ b ∨ b ≤ᵉ a :=
  XXREAL_0.le_connected (realE ha) (realE hb)

private theorem one_ne_zero : (FUNCT_3.one : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
  rw [h] at hmem
  exact (XBOOLE_0.empty_iff _).mp hmem

private theorem LSeg2_mem_carrier {p q x : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hx : x ∈ TOPREAL1.LSeg2 p q) : x ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := by
  obtain ⟨r, hr, _, _, rfl⟩ := (LSeg2_mem hp hq).mp hx
  have h1r := XREAL_0.sub_isReal one_isReal hr
  have h1 : RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct (FUNCT_3.one -ᶜ r) p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := by
    rw [EUCLID.th65 EUCLID.two_isNatural h1r hp, EUCLID.th22 EUCLID.two_isNatural]
    exact EUCLID.smul_mem_REALn EUCLID.two_isNatural h1r (EUCLID.th22 EUCLID.two_isNatural ▸ hp)
  have h2 : RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct r q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := by
    rw [EUCLID.th65 EUCLID.two_isNatural hr hq, EUCLID.th22 EUCLID.two_isNatural]
    exact EUCLID.smul_mem_REALn EUCLID.two_isNatural hr (EUCLID.th22 EUCLID.two_isNatural ▸ hq)
  rw [EUCLID.th64 EUCLID.two_isNatural h1 h2, EUCLID.th22 EUCLID.two_isNatural]
  exact EUCLID.fadd_mem_REALn EUCLID.two_isNatural (EUCLID.th22 EUCLID.two_isNatural ▸ h1) (EUCLID.th22 EUCLID.two_isNatural ▸ h2)

private theorem LSeg2_symm {p q : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    TOPREAL1.LSeg2 p q = TOPREAL1.LSeg2 q p := by
  have hV := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
  have hsub : ∀ a b, a ∈ TOPREAL1.TOP_REAL_2.{u}.carrier → b ∈ TOPREAL1.TOP_REAL_2.{u}.carrier →
      TOPREAL1.LSeg2 a b ⊆ TOPREAL1.LSeg2 b a := by
    intro a b ha hb x hx
    obtain ⟨r, hr, hr0, hr1, rfl⟩ := (LSeg2_mem ha hb).mp hx
    have h1r := XREAL_0.sub_isReal one_isReal hr
    have h1r0 : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_3.one -ᶜ r := XREAL_1.th48 hr one_isReal hr1
    have h1r1 : FUNCT_3.one -ᶜ r ≤ᵉ FUNCT_3.one := XREAL_1.th43 hr one_isReal hr0
    have h11r : FUNCT_3.one -ᶜ (FUNCT_3.one -ᶜ r) = r := by
      rw [XCMPLX_1.th18 one_isComplex (realC hr)]
    refine (LSeg2_mem hb ha).mpr ⟨FUNCT_3.one -ᶜ r, h1r, h1r0, h1r1, ?_⟩
    rw [h11r]
    have hs1 : RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct (FUNCT_3.one -ᶜ r) a ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := by
      rw [EUCLID.th65 EUCLID.two_isNatural h1r ha, EUCLID.th22 EUCLID.two_isNatural]
      exact EUCLID.smul_mem_REALn EUCLID.two_isNatural h1r (EUCLID.th22 EUCLID.two_isNatural ▸ ha)
    have hs2 : RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct r b ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := by
      rw [EUCLID.th65 EUCLID.two_isNatural hr hb, EUCLID.th22 EUCLID.two_isNatural]
      exact EUCLID.smul_mem_REALn EUCLID.two_isNatural hr (EUCLID.th22 EUCLID.two_isNatural ▸ hb)
    exact hV.2.1 _ _ (mem_elem hs1) (mem_elem hs2)
  exact TARSKI.extensionality fun x => ⟨fun hx => hsub p q hp hq x hx, fun hx => hsub q p hq hp x hx⟩

private theorem nat_sub_one_isNat {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n) :
    ORDINAL1.isNatural (n -ᶜ FUNCT_3.one) := by
  rcases NAT_1.th6 hn with rfl | ⟨k, hk, hnk⟩
  · exfalso
    exact one_ne_zero (XXREAL_0.th1 (realE one_isReal) (realE zero_isReal) h1 XREAL_0.lm8)
  · rw [hnk, ← XCMPLX_1.th26 (realC (nat_isReal hk)) one_isComplex]
    exact hk

private theorem nat_add_one_isNat {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ORDINAL1.isNatural (n +ᶜ FUNCT_3.one) := by
  rw [← NAT_1.th38 hn]; exact ORDINAL1.succ_isNatural hn

private theorem nat_le_of_lt_succ {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (hlt : a <ᵉ b +ᶜ FUNCT_3.one) : a ≤ᵉ b :=
  (NAT_1.th13 ha hb).mp hlt

private theorem nat_lt_succ_self {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) :
    a <ᵉ a +ᶜ FUNCT_3.one :=
  (NAT_1.th13 ha ha).mpr (XXREAL_0.le_refl (realE (nat_isReal ha)))

private theorem nat_le_succ_self {a : TarskiSet.{u}} (ha : ORDINAL1.isNatural a) :
    a ≤ᵉ a +ᶜ FUNCT_3.one := (nat_lt_succ_self ha).1

private theorem nat_add_one_le_of_lt {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (hlt : a <ᵉ b) : a +ᶜ FUNCT_3.one ≤ᵉ b := by
  rcases NAT_1.th6 hb with rfl | ⟨k, hk, rfl⟩
  · exfalso
    have h0 := NAT_1.th2 ha
    exact hlt.2 (XXREAL_0.th1 (realE (nat_isReal ha)) (realE zero_isReal) hlt.1 h0)
  · have hak : a ≤ᵉ k := (NAT_1.th13 ha hk).mp hlt
    exact (XREAL_1.th6 (nat_isReal ha) (nat_isReal hk) one_isReal).mp hak

private theorem cut_isFinSequenceOf {D f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf D f) (hi : ORDINAL1.isNatural i) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.cut f i) := by
  refine ⟨FINSEQ_1.cut_isFinSequence hf.1 hi, ?_⟩
  intro y hy
  exact hf.2 y (RELAT_1.th70 y hy)

private theorem cut_len_of_le {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hi : ORDINAL1.isNatural i)
    (hle : i ≤ᵉ FINSEQ_1.len f) :
    FINSEQ_1.len (FINSEQ_1.cut f i) = i := by
  have hcut_fs := FINSEQ_1.cut_isFinSequence hf hi
  have hdom : RELAT_1.dom (FINSEQ_1.cut f i) = FINSEQ_1.Seg i := by
    rw [FINSEQ_1.cut, RELAT_1.th61, ← FINSEQ_1.def3 hf]
    have hsub : FINSEQ_1.Seg i ⊆ FINSEQ_1.Seg (FINSEQ_1.len f) :=
      (FINSEQ_1.th5 hi (FINSEQ_1.len_isNatural hf)).mp hle
    rw [XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hsub
  have hseg : FINSEQ_1.Seg (FINSEQ_1.len (FINSEQ_1.cut f i)) = FINSEQ_1.Seg i := by
    rw [FINSEQ_1.def3 hcut_fs, hdom]
  exact FINSEQ_1.th6 (FINSEQ_1.len_isNatural hcut_fs) hi hseg

private theorem cut_apply {f i j : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hi : ORDINAL1.isNatural i)
    (hle : i ≤ᵉ FINSEQ_1.len f) (hj : j ∈ FINSEQ_1.Seg i) :
    FUNCT_1.apply (FINSEQ_1.cut f i) j = FUNCT_1.apply f j := by
  have hcut_fs := FINSEQ_1.cut_isFinSequence hf hi
  have hdom : j ∈ RELAT_1.dom (FINSEQ_1.cut f i) := by
    rw [← FINSEQ_1.def3 hcut_fs, cut_len_of_le hf hi hle]; exact hj
  exact FUNCT_1.th47 hf.1.2 hdom

private theorem LSeg2_const_coord1 {p q x : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (heq : EUCLID.coord1 p = EUCLID.coord1 q) (hx : x ∈ TOPREAL1.LSeg2 p q) :
    EUCLID.coord1 x = EUCLID.coord1 p := by
  have h1 := TOPREAL1.th3 hp hq (heq ▸ XXREAL_0.le_refl (realE (coord1_isReal hp))) hx
  rw [← heq] at h1
  exact XXREAL_0.th1 (realE (coord1_isReal (LSeg2_mem_carrier hp hq hx)))
    (realE (coord1_isReal hp)) h1.2 h1.1

private theorem LSeg2_const_coord2 {p q x : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (heq : EUCLID.coord2 p = EUCLID.coord2 q) (hx : x ∈ TOPREAL1.LSeg2 p q) :
    EUCLID.coord2 x = EUCLID.coord2 p := by
  have h1 := TOPREAL1.th4 hp hq (heq ▸ XXREAL_0.le_refl (realE (coord2_isReal hp))) hx
  rw [← heq] at h1
  exact XXREAL_0.th1 (realE (coord2_isReal (LSeg2_mem_carrier hp hq hx)))
    (realE (coord2_isReal hp)) h1.2 h1.1

private theorem avg_between {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hab : a ≤ᵉ b) :
    a ≤ᵉ (a +ᶜ b) /ᶜ CARD_1.num2 ∧ (a +ᶜ b) /ᶜ CARD_1.num2 ≤ᵉ b := by
  have h2ge0 : (∅ : TarskiSet.{u}) ≤ᵉ CARD_1.num2 :=
    XXREAL_0.th2 (realE zero_isReal) (realE one_isReal) (realE two_isReal) XREAL_0.lm8 one_le_two
  have hle1 : a +ᶜ a ≤ᵉ a +ᶜ b := by
    rw [XCMPLX_0.add_comm (realC ha) (realC ha), XCMPLX_0.add_comm (realC ha) (realC hb)]
    exact (XREAL_1.th6 ha hb ha).mp hab
  have hle2 : a +ᶜ b ≤ᵉ b +ᶜ b := (XREAL_1.th6 ha hb hb).mp hab
  constructor
  · have h := XREAL_1.th72 (XREAL_0.add_isReal ha hb) (XREAL_0.add_isReal ha ha) two_isReal h2ge0 hle1
    rwa [avg_self ha] at h
  · have h := XREAL_1.th72 (XREAL_0.add_isReal hb hb) (XREAL_0.add_isReal ha hb) two_isReal h2ge0 hle2
    rwa [avg_self hb] at h

/-- `TOPREAL3:26` (`Th26`): if `f/.1 ∉ Ball(u, r)` and `m` is the least index with
    `LSeg(f, i) ∩ Ball(u, r) ≠ ∅`, then `f/.m ∉ Ball(u, r)`. -/
theorem th26 {f u r m : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hm : ORDINAL1.isNatural m)
    (h1not : PARTFUN1.apply_at f FUNCT_3.one ∉ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (h1m : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ m)
    (hm_len : m ≤ᵉ FINSEQ_1.len f -ᶜ FUNCT_3.one)
    (hmin : ∀ i, ORDINAL1.isNatural i → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i →
      i ≤ᵉ FINSEQ_1.len f -ᶜ FUNCT_3.one →
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i ∩
        METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r ≠ (∅ : TarskiSet.{u}) →
      m ≤ᵉ i) :
    PARTFUN1.apply_at f m ∉ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r := by
  by_cases hm1 : m = FUNCT_3.one
  · rwa [hm1]
  · intro hm_in
    have hgt1 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ m := ⟨h1m, fun h => hm1 h.symm⟩
    let k := m -ᶜ FUNCT_3.one
    have hkNat : ORDINAL1.isNatural k := nat_sub_one_isNat hm h1m
    have hk1_eq : k +ᶜ FUNCT_3.one = m :=
      (XCMPLX_1.th27 (realC (nat_isReal hm)) one_isComplex).symm
    have h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k := by
      have h2m : CARD_1.num2 ≤ᵉ m := by
        rw [← one_add_one]; exact nat_add_one_le_of_lt one_isNat hm hgt1
      have := (XREAL_1.th6 one_isReal (nat_isReal hkNat) one_isReal).mpr
        (by rw [one_add_one, hk1_eq]; exact h2m)
      exact this
    have hk_le_len1 : k ≤ᵉ FINSEQ_1.len f -ᶜ FUNCT_3.one :=
      XXREAL_0.th2 (realE (nat_isReal hkNat)) (realE (nat_isReal hm))
        (realE (XREAL_0.sub_isReal (nat_isReal (FINSEQ_1.len_isNatural hf.1)) one_isReal))
        (hk1_eq ▸ nat_le_succ_self hkNat) hm_len
    have hk1_le_len : k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := by
      have h := (XREAL_1.th6 (nat_isReal hkNat)
        (XREAL_0.sub_isReal (nat_isReal (FINSEQ_1.len_isNatural hf.1)) one_isReal) one_isReal).mp hk_le_len1
      rwa [← XCMPLX_1.th27 (realC (nat_isReal (FINSEQ_1.len_isNatural hf.1))) one_isComplex] at h
    have hfm_seg : PARTFUN1.apply_at f m ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k := by
      rw [← hk1_eq]
      exact (TOPREAL1.th21 EUCLID.two_isNatural hf hkNat h1k hk1_le_len).2
    have hne : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k ∩
        METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r ≠ (∅ : TarskiSet.{u}) := by
      intro hemp
      have hmem : PARTFUN1.apply_at f m ∈ (∅ : TarskiSet.{u}) := by
        rw [← hemp]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hfm_seg, hm_in⟩
      exact (XBOOLE_0.empty_iff _).mp hmem
    have hm_le_k : m ≤ᵉ k := hmin k hkNat h1k hk_le_len1 hne
    have hlt := nat_lt_succ_self hkNat
    rw [hk1_eq] at hlt
    exact hlt.2 (XXREAL_0.th1 (realE (nat_isReal hkNat)) (realE (nat_isReal hm)) hlt.1 hm_le_k)

/-- `TOPREAL3:27` (`Th27`): if `q`2 = p2`2` and `p`2 ≠ p2`2`, then
    `(LSeg(p2, |[p2`1, p`2]|) ∪ LSeg(|[p2`1, p`2]|, p)) ∩ LSeg(q, p2) = {p2}`. -/
theorem th27 {q p2 p : TarskiSet.{u}}
    (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hp2 : p2 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hq2 : EUCLID.coord2 q = EUCLID.coord2 p2)
    (hp2ne : EUCLID.coord2 p ≠ EUCLID.coord2 p2) :
    (TOPREAL1.LSeg2 p2 (EUCLID.point2 (EUCLID.coord1 p2) (EUCLID.coord2 p)) ∪
      TOPREAL1.LSeg2 (EUCLID.point2 (EUCLID.coord1 p2) (EUCLID.coord2 p)) p) ∩
      TOPREAL1.LSeg2 q p2 = TARSKI.singleton p2 := by
  have hm := EUCLID.point2_mem_TOP_REAL_2 (coord1_isReal hp2) (coord2_isReal hp)
  have hV := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
  apply TARSKI.extensionality; intro x; constructor
  · intro hx
    have ⟨hxu, hxqp⟩ := (XBOOLE_0.def4 _ _ x).mp hx
    have hx_car : x ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := LSeg2_mem_carrier hq hp2 hxqp
    have hx2 : EUCLID.coord2 x = EUCLID.coord2 p2 := by
      have := LSeg2_const_coord2 hq hp2 hq2 hxqp; rwa [hq2] at this
    rcases (XBOOLE_0.def3 _ _ x).mp hxu with hx1 | hx1
    · have hc1 : EUCLID.coord1 x = EUCLID.coord1 p2 :=
        LSeg2_const_coord1 hp2 hm (EUCLID.th52 _ _).1.symm hx1
      have hxeq : x = p2 := by
        rw [EUCLID.th53 hx_car, EUCLID.th53 hp2, hc1, hx2]
      exact (TARSKI.def1 p2 x).mpr hxeq
    · have hc2 : EUCLID.coord2 x = EUCLID.coord2 p := by
        have := LSeg2_const_coord2 hm hp (EUCLID.th52 _ _).2 hx1
        rwa [(EUCLID.th52 _ _).2] at this
      exact absurd (hc2.symm.trans hx2) hp2ne
  · intro hx
    have hxeq : x = p2 := (TARSKI.def1 p2 x).mp hx
    rw [hxeq]
    exact (XBOOLE_0.def4 _ _ p2).mpr
      ⟨(XBOOLE_0.def3 _ _ p2).mpr (Or.inl (RLTOPSP1.th68 hV hp2 hm)),
       (RLTOPSP1.th68 hV hq hp2 |> fun _ => by rw [LSeg2_symm hq hp2]; exact RLTOPSP1.th68 hV hp2 hq)⟩

/-- `TOPREAL3:28` (`Th28`): if `q`1 = p2`1` and `p`1 ≠ p2`1`, then
    `(LSeg(p2, |[p`1, p2`2]|) ∪ LSeg(|[p`1, p2`2]|, p)) ∩ LSeg(q, p2) = {p2}`. -/
theorem th28 {q p2 p : TarskiSet.{u}}
    (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hp2 : p2 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hq1 : EUCLID.coord1 q = EUCLID.coord1 p2)
    (hp1ne : EUCLID.coord1 p ≠ EUCLID.coord1 p2) :
    (TOPREAL1.LSeg2 p2 (EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 p2)) ∪
      TOPREAL1.LSeg2 (EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 p2)) p) ∩
      TOPREAL1.LSeg2 q p2 = TARSKI.singleton p2 := by
  have hm := EUCLID.point2_mem_TOP_REAL_2 (coord1_isReal hp) (coord2_isReal hp2)
  have hV := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
  apply TARSKI.extensionality; intro x; constructor
  · intro hx
    have ⟨hxu, hxqp⟩ := (XBOOLE_0.def4 _ _ x).mp hx
    have hx_car : x ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := LSeg2_mem_carrier hq hp2 hxqp
    have hx1 : EUCLID.coord1 x = EUCLID.coord1 p2 := by
      have := LSeg2_const_coord1 hq hp2 hq1 hxqp; rwa [hq1] at this
    rcases (XBOOLE_0.def3 _ _ x).mp hxu with hx2 | hx2
    · have hc2 : EUCLID.coord2 x = EUCLID.coord2 p2 :=
        LSeg2_const_coord2 hp2 hm (EUCLID.th52 _ _).2.symm hx2
      have hxeq : x = p2 := by
        rw [EUCLID.th53 hx_car, EUCLID.th53 hp2, hx1, hc2]
      exact (TARSKI.def1 p2 x).mpr hxeq
    · have hc1 : EUCLID.coord1 x = EUCLID.coord1 p := by
        have := LSeg2_const_coord1 hm hp (EUCLID.th52 _ _).1 hx2
        rwa [(EUCLID.th52 _ _).1] at this
      exact absurd (hc1.symm.trans hx1) hp1ne
  · intro hx
    have hxeq : x = p2 := (TARSKI.def1 p2 x).mp hx
    rw [hxeq]
    exact (XBOOLE_0.def4 _ _ p2).mpr
      ⟨(XBOOLE_0.def3 _ _ p2).mpr (Or.inl (RLTOPSP1.th68 hV hp2 hm)),
       by rw [LSeg2_symm hq hp2]; exact RLTOPSP1.th68 hV hp2 hq⟩

/-- `TOPREAL3:29` (`Th29`): `LSeg(p, |[p`1, q`2]|) ∩ LSeg(|[p`1, q`2]|, q) = {|[p`1, q`2]|}`. -/
theorem th29 {p q : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    TOPREAL1.LSeg2 p (EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 q)) ∩
      TOPREAL1.LSeg2 (EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 q)) q =
      TARSKI.singleton (EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 q)) := by
  let m := EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 q)
  have hm := EUCLID.point2_mem_TOP_REAL_2 (coord1_isReal hp) (coord2_isReal hq)
  have hV := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
  apply TARSKI.extensionality; intro x; constructor
  · intro hx
    have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ x).mp hx
    have hx_car := LSeg2_mem_carrier hp hm hx1
    have hc1 : EUCLID.coord1 x = EUCLID.coord1 p :=
      LSeg2_const_coord1 hp hm (EUCLID.th52 _ _).1.symm hx1
    have hc2 : EUCLID.coord2 x = EUCLID.coord2 q := by
      have := LSeg2_const_coord2 hm hq (EUCLID.th52 _ _).2 hx2
      rwa [(EUCLID.th52 _ _).2] at this
    exact (TARSKI.def1 m x).mpr (by rw [EUCLID.th53 hx_car, hc1, hc2])
  · intro hx
    rw [(TARSKI.def1 m x).mp hx]
    exact (XBOOLE_0.def4 _ _ m).mpr
      ⟨by rw [LSeg2_symm hp hm]; exact RLTOPSP1.th68 hV hm hp,
       RLTOPSP1.th68 hV hm hq⟩

/-- `TOPREAL3:30` (`Th30`): `LSeg(p, |[q`1, p`2]|) ∩ LSeg(|[q`1, p`2]|, q) = {|[q`1, p`2]|}`. -/
theorem th30 {p q : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    TOPREAL1.LSeg2 p (EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 p)) ∩
      TOPREAL1.LSeg2 (EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 p)) q =
      TARSKI.singleton (EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 p)) := by
  let m := EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 p)
  have hm := EUCLID.point2_mem_TOP_REAL_2 (coord1_isReal hq) (coord2_isReal hp)
  have hV := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
  apply TARSKI.extensionality; intro x; constructor
  · intro hx
    have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ x).mp hx
    have hx_car := LSeg2_mem_carrier hp hm hx1
    have hc2 : EUCLID.coord2 x = EUCLID.coord2 p :=
      LSeg2_const_coord2 hp hm (EUCLID.th52 _ _).2.symm hx1
    have hc1 : EUCLID.coord1 x = EUCLID.coord1 q := by
      have := LSeg2_const_coord1 hm hq (EUCLID.th52 _ _).1 hx2
      rwa [(EUCLID.th52 _ _).1] at this
    exact (TARSKI.def1 m x).mpr (by rw [EUCLID.th53 hx_car, hc1, hc2])
  · intro hx
    rw [(TARSKI.def1 m x).mp hx]
    exact (XBOOLE_0.def4 _ _ m).mpr
      ⟨by rw [LSeg2_symm hp hm]; exact RLTOPSP1.th68 hV hm hp,
       RLTOPSP1.th68 hV hm hq⟩

/-- `TOPREAL3:31` (`Th31`): `p`1 = q`1 ∧ p`2 ≠ q`2 →
    LSeg(p, |[p`1, (p`2 + q`2)/2]|) ∩ LSeg(|[p`1, (p`2 + q`2)/2]|, q) = {|[p`1, (p`2 + q`2)/2]|}`. -/
theorem th31 {p q : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (_h1 : EUCLID.coord1 p = EUCLID.coord1 q) (_h2 : EUCLID.coord2 p ≠ EUCLID.coord2 q) :
    TOPREAL1.LSeg2 p (EUCLID.point2 (EUCLID.coord1 p) ((EUCLID.coord2 p +ᶜ EUCLID.coord2 q) /ᶜ CARD_1.num2)) ∩
      TOPREAL1.LSeg2 (EUCLID.point2 (EUCLID.coord1 p) ((EUCLID.coord2 p +ᶜ EUCLID.coord2 q) /ᶜ CARD_1.num2)) q =
      TARSKI.singleton (EUCLID.point2 (EUCLID.coord1 p) ((EUCLID.coord2 p +ᶜ EUCLID.coord2 q) /ᶜ CARD_1.num2)) := by
  let mid := (EUCLID.coord2 p +ᶜ EUCLID.coord2 q) /ᶜ CARD_1.num2
  let m := EUCLID.point2 (EUCLID.coord1 p) mid
  have hmidR : XREAL_0.isReal mid :=
    XREAL_0.div_isReal (XREAL_0.add_isReal (coord2_isReal hp) (coord2_isReal hq)) two_isReal
  have hm := EUCLID.point2_mem_TOP_REAL_2 (coord1_isReal hp) hmidR
  have hV := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
  apply TARSKI.extensionality; intro x; constructor
  · intro hx
    have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ x).mp hx
    have hx_car := LSeg2_mem_carrier hp hm hx1
    have hc1 : EUCLID.coord1 x = EUCLID.coord1 p :=
      LSeg2_const_coord1 hp hm (EUCLID.th52 _ _).1.symm hx1
    have hc2 : EUCLID.coord2 x = mid := by
      rcases le_total_r (coord2_isReal hp) (coord2_isReal hq) with hle | hge
      · have ⟨hpm, hmq⟩ := avg_between (coord2_isReal hp) (coord2_isReal hq) hle
        have hxm : EUCLID.coord2 x ≤ᵉ mid := by
          have := (TOPREAL1.th4 hp hm (by rw [(EUCLID.th52 _ _).2]; exact hpm) hx1).2
          rwa [(EUCLID.th52 _ _).2] at this
        have hmx : mid ≤ᵉ EUCLID.coord2 x := by
          have := (TOPREAL1.th4 hm hq (by rw [(EUCLID.th52 _ _).2]; exact hmq) hx2).1
          rwa [(EUCLID.th52 _ _).2] at this
        exact XXREAL_0.th1 (realE (coord2_isReal hx_car)) (realE hmidR) hxm hmx
      · have ⟨hqm, hmp⟩ := avg_between (coord2_isReal hq) (coord2_isReal hp) hge
        have hcomm : (EUCLID.coord2 q +ᶜ EUCLID.coord2 p) /ᶜ CARD_1.num2 = mid := by
          rw [XCMPLX_0.add_comm (realC (coord2_isReal hq)) (realC (coord2_isReal hp))]
        rw [hcomm] at hqm hmp
        have hx1' : x ∈ TOPREAL1.LSeg2 m p := by rwa [LSeg2_symm hp hm] at hx1
        have hx2' : x ∈ TOPREAL1.LSeg2 q m := by rwa [LSeg2_symm hm hq] at hx2
        have hmx : mid ≤ᵉ EUCLID.coord2 x := by
          have := (TOPREAL1.th4 hm hp (by rw [(EUCLID.th52 _ _).2]; exact hmp) hx1').1
          rwa [(EUCLID.th52 _ _).2] at this
        have hxm : EUCLID.coord2 x ≤ᵉ mid := by
          have := (TOPREAL1.th4 hq hm (by rw [(EUCLID.th52 _ _).2]; exact hqm) hx2').2
          rwa [(EUCLID.th52 _ _).2] at this
        exact XXREAL_0.th1 (realE (coord2_isReal hx_car)) (realE hmidR) hxm hmx
    exact (TARSKI.def1 m x).mpr (by rw [EUCLID.th53 hx_car, hc1, hc2])
  · intro hx
    rw [(TARSKI.def1 m x).mp hx]
    exact (XBOOLE_0.def4 _ _ m).mpr
      ⟨by rw [LSeg2_symm hp hm]; exact RLTOPSP1.th68 hV hm hp,
       RLTOPSP1.th68 hV hm hq⟩

/-- `TOPREAL3:32` (`Th32`): `p`1 ≠ q`1 ∧ p`2 = q`2 →
    LSeg(p, |[(p`1 + q`1)/2, p`2]|) ∩ LSeg(|[(p`1 + q`1)/2, p`2]|, q) = {|[(p`1 + q`1)/2, p`2]|}`. -/
theorem th32 {p q : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (_h1 : EUCLID.coord1 p ≠ EUCLID.coord1 q) (_h2 : EUCLID.coord2 p = EUCLID.coord2 q) :
    TOPREAL1.LSeg2 p (EUCLID.point2 ((EUCLID.coord1 p +ᶜ EUCLID.coord1 q) /ᶜ CARD_1.num2) (EUCLID.coord2 p)) ∩
      TOPREAL1.LSeg2 (EUCLID.point2 ((EUCLID.coord1 p +ᶜ EUCLID.coord1 q) /ᶜ CARD_1.num2) (EUCLID.coord2 p)) q =
      TARSKI.singleton (EUCLID.point2 ((EUCLID.coord1 p +ᶜ EUCLID.coord1 q) /ᶜ CARD_1.num2) (EUCLID.coord2 p)) := by
  let mid := (EUCLID.coord1 p +ᶜ EUCLID.coord1 q) /ᶜ CARD_1.num2
  let m := EUCLID.point2 mid (EUCLID.coord2 p)
  have hmidR : XREAL_0.isReal mid :=
    XREAL_0.div_isReal (XREAL_0.add_isReal (coord1_isReal hp) (coord1_isReal hq)) two_isReal
  have hm := EUCLID.point2_mem_TOP_REAL_2 hmidR (coord2_isReal hp)
  have hV := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
  apply TARSKI.extensionality; intro x; constructor
  · intro hx
    have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ x).mp hx
    have hx_car := LSeg2_mem_carrier hp hm hx1
    have hc2 : EUCLID.coord2 x = EUCLID.coord2 p :=
      LSeg2_const_coord2 hp hm (EUCLID.th52 _ _).2.symm hx1
    have hc1 : EUCLID.coord1 x = mid := by
      rcases le_total_r (coord1_isReal hp) (coord1_isReal hq) with hle | hge
      · have ⟨hpm, hmq⟩ := avg_between (coord1_isReal hp) (coord1_isReal hq) hle
        have hxm : EUCLID.coord1 x ≤ᵉ mid := by
          have := (TOPREAL1.th3 hp hm (by rw [(EUCLID.th52 _ _).1]; exact hpm) hx1).2
          rwa [(EUCLID.th52 _ _).1] at this
        have hmx : mid ≤ᵉ EUCLID.coord1 x := by
          have := (TOPREAL1.th3 hm hq (by rw [(EUCLID.th52 _ _).1]; exact hmq) hx2).1
          rwa [(EUCLID.th52 _ _).1] at this
        exact XXREAL_0.th1 (realE (coord1_isReal hx_car)) (realE hmidR) hxm hmx
      · have ⟨hqm, hmp⟩ := avg_between (coord1_isReal hq) (coord1_isReal hp) hge
        have hcomm : (EUCLID.coord1 q +ᶜ EUCLID.coord1 p) /ᶜ CARD_1.num2 = mid := by
          rw [XCMPLX_0.add_comm (realC (coord1_isReal hq)) (realC (coord1_isReal hp))]
        rw [hcomm] at hqm hmp
        have hx1' : x ∈ TOPREAL1.LSeg2 m p := by rwa [LSeg2_symm hp hm] at hx1
        have hx2' : x ∈ TOPREAL1.LSeg2 q m := by rwa [LSeg2_symm hm hq] at hx2
        have hmx : mid ≤ᵉ EUCLID.coord1 x := by
          have := (TOPREAL1.th3 hm hp (by rw [(EUCLID.th52 _ _).1]; exact hmp) hx1').1
          rwa [(EUCLID.th52 _ _).1] at this
        have hxm : EUCLID.coord1 x ≤ᵉ mid := by
          have := (TOPREAL1.th3 hq hm (by rw [(EUCLID.th52 _ _).1]; exact hqm) hx2').2
          rwa [(EUCLID.th52 _ _).1] at this
        exact XXREAL_0.th1 (realE (coord1_isReal hx_car)) (realE hmidR) hxm hmx
    exact (TARSKI.def1 m x).mpr (by rw [EUCLID.th53 hx_car, hc1, hc2])
  · intro hx
    rw [(TARSKI.def1 m x).mp hx]
    exact (XBOOLE_0.def4 _ _ m).mpr
      ⟨by rw [LSeg2_symm hp hm]; exact RLTOPSP1.th68 hV hm hp,
       RLTOPSP1.th68 hV hm hq⟩

/-- `TOPREAL3:33` (`Th33`): if `i > 2`, `i ∈ dom f`, and `f` is `being_S-Seq`, then `f|i` is `being_S-Seq`. -/
theorem th33 {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hi : ORDINAL1.isNatural i)
    (hi2 : (CARD_1.num2 : TarskiSet.{u}) <ᵉ i)
    (hidom : i ∈ RELAT_1.dom f)
    (hsseq : TOPREAL1.isBeingSSeq f) :
    TOPREAL1.isBeingSSeq (FINSEQ_1.cut f i) := by
  have hi_le_len : i ≤ᵉ FINSEQ_1.len f :=
    ((FINSEQ_1.th1 hi).mp (FINSEQ_1.def3 hf.1 ▸ hidom)).2
  have hcut_fs := FINSEQ_1.cut_isFinSequence hf.1 hi
  have hcut_len : FINSEQ_1.len (FINSEQ_1.cut f i) = i := cut_len_of_le hf.1 hi hi_le_len
  have hcut_dom : RELAT_1.dom (FINSEQ_1.cut f i) = FINSEQ_1.Seg i := by
    rw [← FINSEQ_1.def3 hcut_fs, hcut_len]
  have ⟨h11, _, hunf, hsnc, hspec⟩ := hsseq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- isOneToOne (f|i)
    intro x1 x2 hx1 hx2 heq
    have hx1f : x1 ∈ RELAT_1.dom f := RELAT_1.th60 _ hx1
    have hx2f : x2 ∈ RELAT_1.dom f := RELAT_1.th60 _ hx2
    change FUNCT_1.apply (RELAT_1.restrict f (FINSEQ_1.Seg i)) x1 =
      FUNCT_1.apply (RELAT_1.restrict f (FINSEQ_1.Seg i)) x2 at heq
    rw [FUNCT_1.th47 hf.1.1.2 hx1, FUNCT_1.th47 hf.1.1.2 hx2] at heq
    exact h11 x1 x2 hx1f hx2f heq
  · -- 2 ≤ len (f|i)
    rw [hcut_len]; exact hi2.1
  · -- isUnfolded (f|i)
    intro j hj h1j hj2
    rw [hcut_len] at hj2
    have hj1Nat := nat_add_one_isNat hj
    have hj2Nat := nat_add_one_isNat hj1Nat
    have hj2_eq : j +ᶜ CARD_1.num2 = (j +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
      rw [← one_add_one, XCMPLX_1.th1 (realC (nat_isReal hj)) one_isComplex one_isComplex]
    have hj2' : (j +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one ≤ᵉ i := by rwa [← hj2_eq]
    have hj1_le_i : j +ᶜ FUNCT_3.one ≤ᵉ i :=
      XXREAL_0.th2 (realE (nat_isReal hj1Nat)) (realE (nat_isReal hj2Nat)) (realE (nat_isReal hi))
        (nat_le_succ_self hj1Nat) hj2'
    have hj_le_i : j ≤ᵉ i :=
      XXREAL_0.th2 (realE (nat_isReal hj)) (realE (nat_isReal hj1Nat)) (realE (nat_isReal hi))
        (nat_le_succ_self hj) hj1_le_i
    have h1_le_j1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j +ᶜ FUNCT_3.one :=
      XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hj)) (realE (nat_isReal hj1Nat)) h1j (nat_le_succ_self hj)
    have h1_le_j2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (j +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one :=
      XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hj1Nat)) (realE (nat_isReal hj2Nat)) h1_le_j1 (nat_le_succ_self hj1Nat)
    have hj_dom : j ∈ RELAT_1.dom (FINSEQ_1.cut f i) := by
      rw [hcut_dom]; exact (FINSEQ_1.th1 hj).mpr ⟨h1j, hj_le_i⟩
    have hj1_dom : j +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.cut f i) := by
      rw [hcut_dom]; exact (FINSEQ_1.th1 hj1Nat).mpr ⟨h1_le_j1, hj1_le_i⟩
    have hj2_dom : (j +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.cut f i) := by
      rw [hcut_dom]; exact (FINSEQ_1.th1 hj2Nat).mpr ⟨h1_le_j2, hj2'⟩
    have hj2_le_len : j +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f :=
      XXREAL_0.th2 (realE (XREAL_0.add_isReal (nat_isReal hj) two_isReal))
        (realE (nat_isReal hi)) (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))) hj2 hi_le_len
    rw [← th17 hf hi hj hj_dom hj1_dom, ← th17 hf hi hj1Nat hj1_dom hj2_dom]
    change TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f j ∩
        TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (j +ᶜ FUNCT_3.one) =
      TARSKI.singleton (FUNCT_1.apply (RELAT_1.restrict f (FINSEQ_1.Seg i)) (j +ᶜ FUNCT_3.one))
    rw [FUNCT_1.th47 hf.1.1.2 hj1_dom]
    exact hunf j hj h1j hj2_le_len
  · -- isSNC (f|i)
    intro k j hk hj hkj
    by_cases hkb : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k ∧ k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.cut f i)
    · by_cases hjb : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j ∧ j +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.cut f i)
      · have hk1Nat := nat_add_one_isNat hk
        have hj1Nat := nat_add_one_isNat hj
        have h1k := hkb.1
        have hj1 : j +ᶜ FUNCT_3.one ≤ᵉ i := hcut_len ▸ hjb.2
        have hj_le_i : j ≤ᵉ i :=
          XXREAL_0.th2 (realE (nat_isReal hj)) (realE (nat_isReal hj1Nat)) (realE (nat_isReal hi))
            (nat_le_succ_self hj) hj1
        have hk1_le_i : k +ᶜ FUNCT_3.one ≤ᵉ i := hcut_len ▸ hkb.2
        have hk_le_i : k ≤ᵉ i :=
          XXREAL_0.th2 (realE (nat_isReal hk)) (realE (nat_isReal hk1Nat)) (realE (nat_isReal hi))
            (nat_le_succ_self hk) hk1_le_i
        have h1_le_k1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k +ᶜ FUNCT_3.one :=
          XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hk)) (realE (nat_isReal hk1Nat)) h1k (nat_le_succ_self hk)
        have h1_le_j1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j +ᶜ FUNCT_3.one :=
          XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hj)) (realE (nat_isReal hj1Nat)) hjb.1 (nat_le_succ_self hj)
        have hk_dom : k ∈ RELAT_1.dom (FINSEQ_1.cut f i) := by rw [hcut_dom]; exact (FINSEQ_1.th1 hk).mpr ⟨h1k, hk_le_i⟩
        have hk1_dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.cut f i) := by rw [hcut_dom]; exact (FINSEQ_1.th1 hk1Nat).mpr ⟨h1_le_k1, hk1_le_i⟩
        have hj_dom : j ∈ RELAT_1.dom (FINSEQ_1.cut f i) := by rw [hcut_dom]; exact (FINSEQ_1.th1 hj).mpr ⟨hjb.1, hj_le_i⟩
        have hj1_dom : j +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.cut f i) := by rw [hcut_dom]; exact (FINSEQ_1.th1 hj1Nat).mpr ⟨h1_le_j1, hj1⟩
        rw [← th17 hf hi hk hk_dom hk1_dom, ← th17 hf hi hj hj_dom hj1_dom]
        exact hsnc k j hk hj hkj
      · rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural hjb]
        exact XBOOLE_1.th65
    · rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural hkb]
      change (∅ : TarskiSet.{u}) ∩ _ = ∅
      rw [XBOOLE_0.inter_comm]; exact XBOOLE_1.th65
  · -- isSpecial (f|i)
    intro j hj h1j hj1
    rw [hcut_len] at hj1
    have hj1Nat := nat_add_one_isNat hj
    have hj_le_i : j ≤ᵉ i :=
      XXREAL_0.th2 (realE (nat_isReal hj)) (realE (nat_isReal hj1Nat)) (realE (nat_isReal hi))
        (nat_le_succ_self hj) hj1
    have h1_le_j1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j +ᶜ FUNCT_3.one :=
      XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hj)) (realE (nat_isReal hj1Nat)) h1j (nat_le_succ_self hj)
    have hj_dom : j ∈ RELAT_1.dom (FINSEQ_1.cut f i) := by rw [hcut_dom]; exact (FINSEQ_1.th1 hj).mpr ⟨h1j, hj_le_i⟩
    have hj1_dom : j +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.cut f i) := by rw [hcut_dom]; exact (FINSEQ_1.th1 hj1Nat).mpr ⟨h1_le_j1, hj1⟩
    change EUCLID.coord1 (FUNCT_1.apply (RELAT_1.restrict f (FINSEQ_1.Seg i)) j) =
        EUCLID.coord1 (FUNCT_1.apply (RELAT_1.restrict f (FINSEQ_1.Seg i)) (j +ᶜ FUNCT_3.one)) ∨
      EUCLID.coord2 (FUNCT_1.apply (RELAT_1.restrict f (FINSEQ_1.Seg i)) j) =
        EUCLID.coord2 (FUNCT_1.apply (RELAT_1.restrict f (FINSEQ_1.Seg i)) (j +ᶜ FUNCT_3.one))
    rw [FUNCT_1.th47 hf.1.1.2 hj_dom, FUNCT_1.th47 hf.1.1.2 hj1_dom]
    exact hspec j hj h1j
      (XXREAL_0.th2 (realE (nat_isReal hj1Nat)) (realE (nat_isReal hi))
        (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))) hj1 hi_le_len)

private theorem nat_cases_1_2_3 {x : TarskiSet.{u}} (hx : ORDINAL1.isNatural x)
    (h1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ x) (h3 : x ≤ᵉ CARD_1.num3) :
    x = FUNCT_3.one ∨ x = CARD_1.num2 ∨ x = CARD_1.num3 := by
  by_cases hx1 : x = FUNCT_3.one
  · exact Or.inl hx1
  · by_cases hx2 : x = CARD_1.num2
    · exact Or.inr (Or.inl hx2)
    · right; right
      have hgt1 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ x := ⟨h1, fun h => hx1 h.symm⟩
      have hge2 : CARD_1.num2 ≤ᵉ x := by
        rw [← one_add_one]; exact nat_add_one_le_of_lt one_isNat hx hgt1
      have hgt2 : CARD_1.num2 <ᵉ x := ⟨hge2, fun h => hx2 h.symm⟩
      have hge3 : CARD_1.num3 ≤ᵉ x := by
        rw [← two_add_one]; exact nat_add_one_le_of_lt EUCLID.two_isNatural hx hgt2
      exact XXREAL_0.th1 (realE (nat_isReal hx)) (realE three_isReal) h3 hge3

private theorem triple_beingSSeq {p m q : TarskiSet.{u}}
    (hpm : p ≠ m) (hmq : m ≠ q) (hpq : p ≠ q)
    (hinter : TOPREAL1.LSeg2 p m ∩ TOPREAL1.LSeg2 m q = TARSKI.singleton m)
    (hsp1 : EUCLID.coord1 p = EUCLID.coord1 m ∨ EUCLID.coord2 p = EUCLID.coord2 m)
    (hsp2 : EUCLID.coord1 m = EUCLID.coord1 q ∨ EUCLID.coord2 m = EUCLID.coord2 q) :
    PARTFUN1.apply_at (FINSEQ_1.tripleSeq p m q) FUNCT_3.one = p ∧
      PARTFUN1.apply_at (FINSEQ_1.tripleSeq p m q) (FINSEQ_1.len (FINSEQ_1.tripleSeq p m q)) = q ∧
      TOPREAL1.isBeingSSeq (FINSEQ_1.tripleSeq p m q) := by
  let f := FINSEQ_1.tripleSeq p m q
  have hfs := FINSEQ_1.tripleSeq_isFinSequence p m q
  have ⟨hlen, hf1, hf2, hf3⟩ := (FINSEQ_1.th45 hfs).mp rfl
  have hdom : RELAT_1.dom f = FINSEQ_1.Seg CARD_1.num3 := by
    rw [← FINSEQ_1.def3 hfs, hlen]
  refine ⟨hf1, by change FUNCT_1.apply f (FINSEQ_1.len f) = q; rw [hlen]; exact hf3, ?_, ?_, ?_, ?_, ?_⟩
  · -- isOneToOne
    intro x1 x2 hx1 hx2 heq
    rw [hdom] at hx1 hx2
    have hx1N : ORDINAL1.isNatural x1 := ((FINSEQ_1.def1 CARD_1.num3 x1).mp hx1).1
    have hx2N : ORDINAL1.isNatural x2 := ((FINSEQ_1.def1 CARD_1.num3 x2).mp hx2).1
    have ⟨h1x1, hx13⟩ := (FINSEQ_1.th1 hx1N).mp hx1
    have ⟨h1x2, hx23⟩ := (FINSEQ_1.th1 hx2N).mp hx2
    rcases nat_cases_1_2_3 hx1N h1x1 hx13 with rfl | rfl | rfl <;>
    rcases nat_cases_1_2_3 hx2N h1x2 hx23 with rfl | rfl | rfl
    · rfl
    · rw [hf1, hf2] at heq; exact absurd heq hpm
    · rw [hf1, hf3] at heq; exact absurd heq hpq
    · rw [hf2, hf1] at heq; exact absurd heq.symm hpm
    · rfl
    · rw [hf2, hf3] at heq; exact absurd heq hmq
    · rw [hf3, hf1] at heq; exact absurd heq.symm hpq
    · rw [hf3, hf2] at heq; exact absurd heq.symm hmq
    · rfl
  · -- 2 ≤ len f
    rw [hlen]; exact two_le_three
  · -- isUnfolded
    intro j hj h1j hj2
    rw [hlen] at hj2
    have hj_eq1 : j = FUNCT_3.one := by
      have hj_le1 : j ≤ᵉ FUNCT_3.one := by
        rw [← two_add_one, XCMPLX_0.add_comm two_isComplex one_isComplex] at hj2
        exact (XREAL_1.th6 (nat_isReal hj) one_isReal two_isReal).mpr hj2
      exact XXREAL_0.th1 (realE (nat_isReal hj)) (realE one_isReal) hj_le1 h1j
    rw [hj_eq1, one_add_one]
    have h1_le_2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ CARD_1.num2 := one_le_two
    have h11_le_len : FUNCT_3.one +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := by
      rw [one_add_one, hlen]; exact two_le_three
    have h21_le_len : CARD_1.num2 +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := by
      rw [two_add_one, hlen]; exact XXREAL_0.le_refl (realE three_isReal)
    rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural (XXREAL_0.le_refl (realE one_isReal)) h11_le_len,
        TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1_le_2 h21_le_len,
        one_add_one, two_add_one]
    change TOPREAL1.LSeg2 (FUNCT_1.apply f FUNCT_3.one) (FUNCT_1.apply f CARD_1.num2) ∩
      TOPREAL1.LSeg2 (FUNCT_1.apply f CARD_1.num2) (FUNCT_1.apply f CARD_1.num3) =
      TARSKI.singleton (FUNCT_1.apply f CARD_1.num2)
    rw [hf1, hf2, hf3]; exact hinter
  · -- isSNC (vacuous for len = 3)
    intro i j hi hj hij
    by_cases hib : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f
    · by_cases hjb : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j ∧ j +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f
      · exfalso
        have h1i := hib.1
        have hj1 : j +ᶜ FUNCT_3.one ≤ᵉ CARD_1.num3 := hlen ▸ hjb.2
        have h2_le_i1 : CARD_1.num2 ≤ᵉ i +ᶜ FUNCT_3.one := by
          rw [← one_add_one]
          exact (XREAL_1.th6 one_isReal (nat_isReal hi) one_isReal).mp h1i
        have h2_lt_j : CARD_1.num2 <ᵉ j :=
          lt_of_le_of_lt_r two_isReal (nat_isReal (nat_add_one_isNat hi)) (nat_isReal hj) h2_le_i1 hij
        have h3_le_j : CARD_1.num3 ≤ᵉ j := by
          rw [← two_add_one]; exact nat_add_one_le_of_lt EUCLID.two_isNatural hj h2_lt_j
        have h3_lt_j1 : CARD_1.num3 <ᵉ j +ᶜ FUNCT_3.one :=
          lt_of_le_of_lt_r three_isReal (nat_isReal hj) (nat_isReal (nat_add_one_isNat hj)) h3_le_j (nat_lt_succ_self hj)
        exact absurd (XXREAL_0.th1 (realE three_isReal) (realE (nat_isReal (nat_add_one_isNat hj))) h3_lt_j1.1 hj1) h3_lt_j1.2
      · rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural hjb]
        exact XBOOLE_1.th65
    · rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural hib]
      change (∅ : TarskiSet.{u}) ∩ _ = ∅
      rw [XBOOLE_0.inter_comm]; exact XBOOLE_1.th65
  · -- isSpecial
    intro j hj h1j hj1
    rw [hlen] at hj1
    have hj_le2 : j ≤ᵉ CARD_1.num2 := by
      rw [← two_add_one] at hj1
      exact (XREAL_1.th6 (nat_isReal hj) two_isReal one_isReal).mpr hj1
    have hj_le3 : j ≤ᵉ CARD_1.num3 :=
      XXREAL_0.th2 (realE (nat_isReal hj)) (realE two_isReal) (realE three_isReal) hj_le2 two_le_three
    rcases nat_cases_1_2_3 hj h1j hj_le3 with rfl | rfl | rfl
    · change EUCLID.coord1 (FUNCT_1.apply f FUNCT_3.one) = EUCLID.coord1 (FUNCT_1.apply f (FUNCT_3.one +ᶜ FUNCT_3.one)) ∨
        EUCLID.coord2 (FUNCT_1.apply f FUNCT_3.one) = EUCLID.coord2 (FUNCT_1.apply f (FUNCT_3.one +ᶜ FUNCT_3.one))
      rw [one_add_one, hf1, hf2]; exact hsp1
    · change EUCLID.coord1 (FUNCT_1.apply f CARD_1.num2) = EUCLID.coord1 (FUNCT_1.apply f (CARD_1.num2 +ᶜ FUNCT_3.one)) ∨
        EUCLID.coord2 (FUNCT_1.apply f CARD_1.num2) = EUCLID.coord2 (FUNCT_1.apply f (CARD_1.num2 +ᶜ FUNCT_3.one))
      rw [two_add_one, hf2, hf3]; exact hsp2
    · exfalso
      have hlt := nat_lt_succ_self EUCLID.two_isNatural
      rw [two_add_one] at hlt
      exact hlt.2 (XXREAL_0.th1 (realE two_isReal) (realE three_isReal) hlt.1 hj_le2)

/-- `TOPREAL3:34` (`Th34`): `p`1 ≠ q`1 ∧ p`2 ≠ q`2 ∧ f = <*p, |[p`1, q`2]|, q*> →
    f/.1 = p ∧ f/.(len f) = q ∧ f is being_S-Seq`. -/
theorem th34 {p q f : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (h1 : EUCLID.coord1 p ≠ EUCLID.coord1 q) (h2 : EUCLID.coord2 p ≠ EUCLID.coord2 q)
    (hf : f = FINSEQ_1.tripleSeq p (EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 q)) q) :
    PARTFUN1.apply_at f FUNCT_3.one = p ∧
      PARTFUN1.apply_at f (FINSEQ_1.len f) = q ∧
      TOPREAL1.isBeingSSeq f := by
  rw [hf]
  refine triple_beingSSeq ?_ ?_ ?_ (th29 hp hq)
    (Or.inl (EUCLID.th52 _ _).1.symm) (Or.inr (EUCLID.th52 _ _).2)
  · intro h; exact h2 (by have := congrArg EUCLID.coord2 h; rwa [(EUCLID.th52 _ _).2] at this)
  · intro h; exact h1 (by have := congrArg EUCLID.coord1 h; rwa [(EUCLID.th52 _ _).1] at this)
  · intro h; exact h1 (congrArg EUCLID.coord1 h)

/-- `TOPREAL3:35` (`Th35`): `p`1 ≠ q`1 ∧ p`2 ≠ q`2 ∧ f = <*p, |[q`1, p`2]|, q*> →
    f/.1 = p ∧ f/.(len f) = q ∧ f is being_S-Seq`. -/
theorem th35 {p q f : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (h1 : EUCLID.coord1 p ≠ EUCLID.coord1 q) (h2 : EUCLID.coord2 p ≠ EUCLID.coord2 q)
    (hf : f = FINSEQ_1.tripleSeq p (EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 p)) q) :
    PARTFUN1.apply_at f FUNCT_3.one = p ∧
      PARTFUN1.apply_at f (FINSEQ_1.len f) = q ∧
      TOPREAL1.isBeingSSeq f := by
  rw [hf]
  refine triple_beingSSeq ?_ ?_ ?_ (th30 hp hq)
    (Or.inr (EUCLID.th52 _ _).2.symm) (Or.inl (EUCLID.th52 _ _).1)
  · intro h; exact h1 (by have := congrArg EUCLID.coord1 h; rwa [(EUCLID.th52 _ _).1] at this)
  · intro h; exact h2 (by have := congrArg EUCLID.coord2 h; rwa [(EUCLID.th52 _ _).2] at this)
  · intro h; exact h1 (congrArg EUCLID.coord1 h)

private theorem mid_ne_left {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hne : a ≠ b) :
    a ≠ (a +ᶜ b) /ᶜ CARD_1.num2 := by
  intro heq
  have hmul : a *ᶜ CARD_1.num2 = a +ᶜ b := by
    have := congrArg (fun z => z *ᶜ CARD_1.num2) heq
    rwa [XCMPLX_1.th87 (XCMPLX_0.add_isComplex (realC ha) (realC hb)) two_isComplex two_ne_zero] at this
  have h2a : a *ᶜ CARD_1.num2 = a +ᶜ a := by
    rw [← one_add_one, XCMPLX_1.th8 (realC ha) one_isComplex one_isComplex, mul_one_c ha]
  rw [h2a] at hmul
  exact hne (XCMPLX_1.th2 (realC ha) (realC hb) (realC ha) (by rw [XCMPLX_0.add_comm (realC ha) (realC hb)] at hmul; exact hmul))

private theorem mid_ne_right {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hne : a ≠ b) :
    (a +ᶜ b) /ᶜ CARD_1.num2 ≠ b := by
  intro heq
  rw [XCMPLX_0.add_comm (realC ha) (realC hb)] at heq
  exact mid_ne_left hb ha hne.symm heq.symm

/-- `TOPREAL3:36` (`Th36`): `p`1 = q`1 ∧ p`2 ≠ q`2 ∧ f = <*p, |[p`1, (p`2+q`2)/2]|, q*> →
    f/.1 = p ∧ f/.(len f) = q ∧ f is being_S-Seq`. -/
theorem th36 {p q f : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (h1 : EUCLID.coord1 p = EUCLID.coord1 q) (h2 : EUCLID.coord2 p ≠ EUCLID.coord2 q)
    (hf : f = FINSEQ_1.tripleSeq p
      (EUCLID.point2 (EUCLID.coord1 p) ((EUCLID.coord2 p +ᶜ EUCLID.coord2 q) /ᶜ CARD_1.num2)) q) :
    PARTFUN1.apply_at f FUNCT_3.one = p ∧
      PARTFUN1.apply_at f (FINSEQ_1.len f) = q ∧
      TOPREAL1.isBeingSSeq f := by
  rw [hf]
  refine triple_beingSSeq ?_ ?_ ?_ (th31 hp hq h1 h2)
    (Or.inl (EUCLID.th52 _ _).1.symm) (Or.inl (by rw [(EUCLID.th52 _ _).1, h1]))
  · intro h; exact mid_ne_left (coord2_isReal hp) (coord2_isReal hq) h2
      (by have := congrArg EUCLID.coord2 h; rwa [(EUCLID.th52 _ _).2] at this)
  · intro h; exact mid_ne_right (coord2_isReal hp) (coord2_isReal hq) h2
      (by have := congrArg EUCLID.coord2 h; rwa [(EUCLID.th52 _ _).2] at this)
  · intro h; exact h2 (congrArg EUCLID.coord2 h)

/-- `TOPREAL3:37` (`Th37`): `p`1 ≠ q`1 ∧ p`2 = q`2 ∧ f = <*p, |[(p`1+q`1)/2, p`2]|, q*> →
    f/.1 = p ∧ f/.(len f) = q ∧ f is being_S-Seq`. -/
theorem th37 {p q f : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (h1 : EUCLID.coord1 p ≠ EUCLID.coord1 q) (h2 : EUCLID.coord2 p = EUCLID.coord2 q)
    (hf : f = FINSEQ_1.tripleSeq p
      (EUCLID.point2 ((EUCLID.coord1 p +ᶜ EUCLID.coord1 q) /ᶜ CARD_1.num2) (EUCLID.coord2 p)) q) :
    PARTFUN1.apply_at f FUNCT_3.one = p ∧
      PARTFUN1.apply_at f (FINSEQ_1.len f) = q ∧
      TOPREAL1.isBeingSSeq f := by
  rw [hf]
  refine triple_beingSSeq ?_ ?_ ?_ (th32 hp hq h1 h2)
    (Or.inr (EUCLID.th52 _ _).2.symm) (Or.inr (by rw [(EUCLID.th52 _ _).2, h2]))
  · intro h; exact mid_ne_left (coord1_isReal hp) (coord1_isReal hq) h1
      (by have := congrArg EUCLID.coord1 h; rwa [(EUCLID.th52 _ _).1] at this)
  · intro h; exact mid_ne_right (coord1_isReal hp) (coord1_isReal hq) h1
      (by have := congrArg EUCLID.coord1 h; rwa [(EUCLID.th52 _ _).1] at this)
  · intro h; exact h1 (congrArg EUCLID.coord1 h)

/-- `TOPREAL3:38` (`Th38`): if `i ∈ dom f` and `i + 1 ∈ dom f`, then
    `L~(f|(i+1)) = L~(f|i) ∪ LSeg(f/.i, f/.(i+1))`. -/
theorem th38 {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hi : ORDINAL1.isNatural i)
    (hidom : i ∈ RELAT_1.dom f)
    (hi1dom : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom f) :
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f (i +ᶜ FUNCT_3.one)) =
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f i) ∪
        TOPREAL1.LSeg2 (PARTFUN1.apply_at f i) (PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one)) := by
  have hi1Nat := nat_add_one_isNat hi
  have ⟨h1i, hi_le_len⟩ := (FINSEQ_1.th1 hi).mp (FINSEQ_1.def3 hf.1 ▸ hidom)
  have ⟨h1i1, hi1_le_len⟩ := (FINSEQ_1.th1 hi1Nat).mp (FINSEQ_1.def3 hf.1 ▸ hi1dom)
  have hlen_i : FINSEQ_1.len (FINSEQ_1.cut f i) = i := cut_len_of_le hf.1 hi hi_le_len
  have hlen_i1 : FINSEQ_1.len (FINSEQ_1.cut f (i +ᶜ FUNCT_3.one)) = i +ᶜ FUNCT_3.one :=
    cut_len_of_le hf.1 hi1Nat hi1_le_len
  have hdom_i : RELAT_1.dom (FINSEQ_1.cut f i) = FINSEQ_1.Seg i := by
    rw [← FINSEQ_1.def3 (FINSEQ_1.cut_isFinSequence hf.1 hi), hlen_i]
  have hdom_i1 : RELAT_1.dom (FINSEQ_1.cut f (i +ᶜ FUNCT_3.one)) = FINSEQ_1.Seg (i +ᶜ FUNCT_3.one) := by
    rw [← FINSEQ_1.def3 (FINSEQ_1.cut_isFinSequence hf.1 hi1Nat), hlen_i1]
  apply TARSKI.extensionality; intro x; constructor
  · intro hx
    obtain ⟨j, hj, h1j, hj1_le, hx_seg⟩ := (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mp hx
    rw [hlen_i1] at hj1_le
    have hj1Nat := nat_add_one_isNat hj
    have hj_le_i : j ≤ᵉ i := (XREAL_1.th6 (nat_isReal hj) (nat_isReal hi) one_isReal).mpr hj1_le
    have h1_le_j1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j +ᶜ FUNCT_3.one :=
      XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hj)) (realE (nat_isReal hj1Nat)) h1j (nat_le_succ_self hj)
    have hj_dom1 : j ∈ RELAT_1.dom (FINSEQ_1.cut f (i +ᶜ FUNCT_3.one)) := by
      rw [hdom_i1]; exact (FINSEQ_1.th1 hj).mpr ⟨h1j, XXREAL_0.th2 (realE (nat_isReal hj))
        (realE (nat_isReal hi)) (realE (nat_isReal hi1Nat)) hj_le_i (nat_le_succ_self hi)⟩
    have hj1_dom1 : j +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.cut f (i +ᶜ FUNCT_3.one)) := by
      rw [hdom_i1]; exact (FINSEQ_1.th1 hj1Nat).mpr ⟨h1_le_j1, hj1_le⟩
    rw [← th17 hf hi1Nat hj hj_dom1 hj1_dom1] at hx_seg
    by_cases hjeq : j = i
    · rw [hjeq, TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i hi1_le_len] at hx_seg
      exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx_seg)
    · have hj_lt_i : j <ᵉ i := ⟨hj_le_i, hjeq⟩
      have hj1_le_i : j +ᶜ FUNCT_3.one ≤ᵉ i := nat_add_one_le_of_lt hj hi hj_lt_i
      have hj_dom : j ∈ RELAT_1.dom (FINSEQ_1.cut f i) := by
        rw [hdom_i]; exact (FINSEQ_1.th1 hj).mpr ⟨h1j, hj_le_i⟩
      have hj1_dom : j +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.cut f i) := by
        rw [hdom_i]; exact (FINSEQ_1.th1 hj1Nat).mpr ⟨h1_le_j1, hj1_le_i⟩
      rw [th17 hf hi hj hj_dom hj1_dom] at hx_seg
      exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl
        ((TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mpr ⟨j, hj, h1j, by rw [hlen_i]; exact hj1_le_i, hx_seg⟩))
  · intro hx
    rcases (XBOOLE_0.def3 _ _ x).mp hx with hxL | hxS
    · obtain ⟨j, hj, h1j, hj1_le, hx_seg⟩ := (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mp hxL
      rw [hlen_i] at hj1_le
      have hj1Nat := nat_add_one_isNat hj
      have hj_le_i : j ≤ᵉ i :=
        XXREAL_0.th2 (realE (nat_isReal hj)) (realE (nat_isReal hj1Nat)) (realE (nat_isReal hi))
          (nat_le_succ_self hj) hj1_le
      have h1_le_j1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j +ᶜ FUNCT_3.one :=
        XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hj)) (realE (nat_isReal hj1Nat)) h1j (nat_le_succ_self hj)
      have hj1_le_i1 : j +ᶜ FUNCT_3.one ≤ᵉ i +ᶜ FUNCT_3.one :=
        XXREAL_0.th2 (realE (nat_isReal hj1Nat)) (realE (nat_isReal hi)) (realE (nat_isReal hi1Nat))
          hj1_le (nat_le_succ_self hi)
      have hj_dom : j ∈ RELAT_1.dom (FINSEQ_1.cut f i) := by rw [hdom_i]; exact (FINSEQ_1.th1 hj).mpr ⟨h1j, hj_le_i⟩
      have hj1_dom : j +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.cut f i) := by rw [hdom_i]; exact (FINSEQ_1.th1 hj1Nat).mpr ⟨h1_le_j1, hj1_le⟩
      have hj_dom1 : j ∈ RELAT_1.dom (FINSEQ_1.cut f (i +ᶜ FUNCT_3.one)) := by
        rw [hdom_i1]; exact (FINSEQ_1.th1 hj).mpr ⟨h1j, XXREAL_0.th2 (realE (nat_isReal hj))
          (realE (nat_isReal hi)) (realE (nat_isReal hi1Nat)) hj_le_i (nat_le_succ_self hi)⟩
      have hj1_dom1 : j +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.cut f (i +ᶜ FUNCT_3.one)) := by
        rw [hdom_i1]; exact (FINSEQ_1.th1 hj1Nat).mpr ⟨h1_le_j1, hj1_le_i1⟩
      rw [← th17 hf hi hj hj_dom hj1_dom, th17 hf hi1Nat hj hj_dom1 hj1_dom1] at hx_seg
      exact (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mpr ⟨j, hj, h1j, by rw [hlen_i1]; exact hj1_le_i1, hx_seg⟩
    · have hi_dom1 : i ∈ RELAT_1.dom (FINSEQ_1.cut f (i +ᶜ FUNCT_3.one)) := by
        rw [hdom_i1]; exact (FINSEQ_1.th1 hi).mpr ⟨h1i, nat_le_succ_self hi⟩
      have hi1_dom1 : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.cut f (i +ᶜ FUNCT_3.one)) := by
        rw [hdom_i1]; exact (FINSEQ_1.th1 hi1Nat).mpr ⟨h1i1, XXREAL_0.le_refl (realE (nat_isReal hi1Nat))⟩
      have hx_seg : x ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f (i +ᶜ FUNCT_3.one)) i := by
        rw [← th17 hf hi1Nat hi hi_dom1 hi1_dom1,
            TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1i hi1_le_len]
        exact hxS
      exact (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mpr
        ⟨i, hi, h1i, by rw [hlen_i1]; exact XXREAL_0.le_refl (realE (nat_isReal hi1Nat)), hx_seg⟩

/-- `TOPREAL3:39` (`Th39`): if `len f ≥ 2` and `p ∉ L~f`, then `f/.n ≠ p` for all `1 ≤ n ≤ len f`. -/
theorem th39 {f p : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hlen : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f)
    (hp : p ∉ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f) :
    ∀ n, ORDINAL1.isNatural n → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n →
      n ≤ᵉ FINSEQ_1.len f → PARTFUN1.apply_at f n ≠ p := by
  intro n hn h1n hn_len heq
  apply hp
  rw [← heq]
  by_cases hne : n = FINSEQ_1.len f
  · let k := n -ᶜ FUNCT_3.one
    have hkNat := nat_sub_one_isNat hn h1n
    have hk1 : k +ᶜ FUNCT_3.one = n := (XCMPLX_1.th27 (realC (nat_isReal hn)) one_isComplex).symm
    have h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k := by
      have := (XREAL_1.th6 one_isReal (nat_isReal hkNat) one_isReal).mpr
        (by rw [one_add_one, hk1, hne]; exact hlen)
      exact this
    have hk1_le : k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := hk1 ▸ hn_len
    have hmem := (TOPREAL1.th21 EUCLID.two_isNatural hf hkNat h1k hk1_le).2
    rw [hk1] at hmem
    exact th19 EUCLID.two_isNatural hkNat _ hmem
  · have hn1_le : n +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f :=
      nat_add_one_le_of_lt hn (FINSEQ_1.len_isNatural hf.1) ⟨hn_len, hne⟩
    exact th19 EUCLID.two_isNatural hn _
      (TOPREAL1.th21 EUCLID.two_isNatural hf hn h1n hn1_le).1

/-- `TOPREAL3:40` (`Th40`): `q ≠ p ∧ LSeg(q, p) ∩ L~f = {q} → p ∉ L~f`. -/
theorem th40 {p q f : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hne : q ≠ p)
    (hinter : TOPREAL1.LSeg2 q p ∩ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f = TARSKI.singleton q) :
    p ∉ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f := by
  intro hpL
  have hV := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
  have hpS : p ∈ TOPREAL1.LSeg2 q p := by
    rw [LSeg2_symm hq hp]; exact RLTOPSP1.th68 hV hp hq
  have hp_in : p ∈ TARSKI.singleton q := by
    rw [← hinter]; exact (XBOOLE_0.def4 _ _ p).mpr ⟨hpS, hpL⟩
  exact hne ((TARSKI.def1 q p).mp hp_in).symm

/-- `TOPREAL3:41` (`Th41`): if `f` is `being_S-Seq`, `f/.(len f) ∈ LSeg(f, m)`, `1 ≤ m`,
    and `m + 1 ≤ len f`, then `m + 1 = len f`. -/
theorem th41 {f m : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hsseq : TOPREAL1.isBeingSSeq f)
    (hm : ORDINAL1.isNatural m)
    (hmem : PARTFUN1.apply_at f (FINSEQ_1.len f) ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f m)
    (h1m : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ m)
    (hm1_le : m +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f) :
    m +ᶜ FUNCT_3.one = FINSEQ_1.len f := by
  refine Classical.byContradiction fun hne => ?_
  have ⟨h11, hlen2, hunf, hsnc, _⟩ := hsseq
  have hlenNat := FINSEQ_1.len_isNatural hf.1
  have hm1Nat := nat_add_one_isNat hm
  have h1_le_len : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE (nat_isReal hlenNat)) one_le_two hlen2
  let k := FINSEQ_1.len f -ᶜ FUNCT_3.one
  have hkNat := nat_sub_one_isNat hlenNat h1_le_len
  have hk1 : k +ᶜ FUNCT_3.one = FINSEQ_1.len f :=
    (XCMPLX_1.th27 (realC (nat_isReal hlenNat)) one_isComplex).symm
  have h1k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k :=
    (XREAL_1.th6 one_isReal (nat_isReal hkNat) one_isReal).mpr (by rw [one_add_one, hk1]; exact hlen2)
  have hflen_k : PARTFUN1.apply_at f (FINSEQ_1.len f) ∈
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k := by
    have h := (TOPREAL1.th21 EUCLID.two_isNatural hf hkNat h1k (by rw [hk1]; exact XXREAL_0.le_refl (realE (nat_isReal hlenNat)))).2
    rwa [hk1] at h
  have hm1_le_k : m +ᶜ FUNCT_3.one ≤ᵉ k := by
    have hm2_le : (m +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one ≤ᵉ k +ᶜ FUNCT_3.one := by
      rw [hk1]; exact nat_add_one_le_of_lt hm1Nat hlenNat ⟨hm1_le, hne⟩
    exact (XREAL_1.th6 (nat_isReal hm1Nat) (nat_isReal hkNat) one_isReal).mpr hm2_le
  by_cases hmk : m +ᶜ FUNCT_3.one = k
  · have hm2_le : m +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f := by
      rw [← one_add_one, XCMPLX_1.th1 (realC (nat_isReal hm)) one_isComplex one_isComplex, hmk, hk1]
      exact XXREAL_0.le_refl (realE (nat_isReal hlenNat))
    have hfin : PARTFUN1.apply_at f (FINSEQ_1.len f) ∈ TARSKI.singleton (PARTFUN1.apply_at f (m +ᶜ FUNCT_3.one)) := by
      rw [← hunf m hm h1m hm2_le]
      exact (XBOOLE_0.def4 _ _ _).mpr ⟨hmem, hmk ▸ hflen_k⟩
    have hfeq : FUNCT_1.apply f (FINSEQ_1.len f) = FUNCT_1.apply f (m +ᶜ FUNCT_3.one) :=
      (TARSKI.def1 _ _).mp hfin
    have hdom1 : FINSEQ_1.len f ∈ RELAT_1.dom f := by
      rw [← FINSEQ_1.def3 hf.1]; exact (FINSEQ_1.th1 hlenNat).mpr ⟨h1_le_len, XXREAL_0.le_refl (realE (nat_isReal hlenNat))⟩
    have hdom2 : m +ᶜ FUNCT_3.one ∈ RELAT_1.dom f := by
      rw [← FINSEQ_1.def3 hf.1]
      exact (FINSEQ_1.th1 hm1Nat).mpr
        ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hm)) (realE (nat_isReal hm1Nat)) h1m (nat_le_succ_self hm), hm1_le⟩
    exact hne (h11 _ _ hdom1 hdom2 hfeq).symm
  · have hlt : m +ᶜ FUNCT_3.one <ᵉ k := ⟨hm1_le_k, hmk⟩
    have hemp : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f m ∩
        TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k = (∅ : TarskiSet.{u}) := hsnc m k hm hkNat hlt
    have hmem0 : PARTFUN1.apply_at f (FINSEQ_1.len f) ∈ (∅ : TarskiSet.{u}) := by
      rw [← hemp]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hmem, hflen_k⟩
    exact (XBOOLE_0.empty_iff _).mp hmem0

/-- `TOPREAL3:42` (`Th42`): if `p1 ∉ Ball(u, r)`, `q, p ∈ Ball(u, r)`, `p ∉ LSeg(p1, q)`,
    `(q, p)` is axis-aligned non-degenerate, and `(p1, q)` is axis-aligned,
    then `LSeg(p1, q) ∩ LSeg(q, p) = {q}`. -/
theorem th42 {p1 q p u r : TarskiSet.{u}}
    (hp1 : p1 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hu : u ∈ (EUCLID.Euclid CARD_1.num2).carrier) (hr : XREAL_0.isReal r)
    (hp1not : p1 ∉ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hqin : q ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hpin : p ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hpnot : p ∉ TOPREAL1.LSeg2 p1 q)
    (hqp : (EUCLID.coord1 q = EUCLID.coord1 p ∧ EUCLID.coord2 q ≠ EUCLID.coord2 p) ∨
      (EUCLID.coord1 q ≠ EUCLID.coord1 p ∧ EUCLID.coord2 q = EUCLID.coord2 p))
    (hp1q : EUCLID.coord1 p1 = EUCLID.coord1 q ∨ EUCLID.coord2 p1 = EUCLID.coord2 q) :
    TOPREAL1.LSeg2 p1 q ∩ TOPREAL1.LSeg2 q p = TARSKI.singleton q := by
  have hV := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
  have hp1_not_qp : p1 ∉ TOPREAL1.LSeg2 q p := fun h =>
    hp1not (th21 EUCLID.two_isNatural hq hp hu hr hqin hpin p1 h)
  apply TARSKI.extensionality; intro x; constructor
  · intro hx
    have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ x).mp hx
    have hx_car := LSeg2_mem_carrier hq hp hx2
    rcases hqp with ⟨hqp1, _⟩ | ⟨_, hqp2⟩
    · -- q`1 = p`1
      have hx_c1 : EUCLID.coord1 x = EUCLID.coord1 q := LSeg2_const_coord1 hq hp hqp1 hx2
      rcases hp1q with hp1q1 | hp1q2
      · -- collinear vertical: p1`1 = q`1 = p`1
        have hx_c2 : EUCLID.coord2 x = EUCLID.coord2 q := by
          rcases le_total_r (coord2_isReal hp1) (coord2_isReal hq) with h12 | h21
          · -- p1`2 ≤ q`2; show q`2 ≤ p`2
            have hqp_le : EUCLID.coord2 q ≤ᵉ EUCLID.coord2 p := by
              rcases le_total_r (coord2_isReal hq) (coord2_isReal hp) with h | h
              · exact h
              · exfalso
                rcases le_total_r (coord2_isReal hp1) (coord2_isReal hp) with h1p | hp1_le
                · -- p1`2 ≤ p`2 ≤ q`2 → p ∈ LSeg(p1, q)
                  have hpin' : p ∈ TOPREAL1.LSeg2 p1 q := by
                    have hseg : p ∈ TOPREAL1.LSeg2 (EUCLID.point2 (EUCLID.coord1 p1) (EUCLID.coord2 p1))
                        (EUCLID.point2 (EUCLID.coord1 p1) (EUCLID.coord2 q)) := by
                      rw [← th9 (coord1_isReal hp1) (coord2_isReal hp1) (coord2_isReal hq) h12]
                      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hp, hqp1.symm.trans hp1q1.symm, h1p, h⟩
                    rwa [← EUCLID.th53 hp1, hp1q1, ← EUCLID.th53 hq] at hseg
                  exact hpnot hpin'
                · -- p`2 ≤ p1`2 ≤ q`2 → p1 ∈ LSeg(q, p)
                  have hp1in' : p1 ∈ TOPREAL1.LSeg2 q p := by
                    rw [LSeg2_symm hq hp]
                    have hseg : p1 ∈ TOPREAL1.LSeg2 (EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 p))
                        (EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 q)) := by
                      rw [← th9 (coord1_isReal hp) (coord2_isReal hp) (coord2_isReal hq) h]
                      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hp1, hp1q1.trans hqp1, hp1_le, h12⟩
                    rwa [← EUCLID.th53 hp, ← hqp1, ← EUCLID.th53 hq] at hseg
                  exact hp1_not_qp hp1in'
            have hx_le := (TOPREAL1.th4 hp1 hq h12 hx1).2
            have hx_ge := (TOPREAL1.th4 hq hp hqp_le hx2).1
            exact XXREAL_0.th1 (realE (coord2_isReal hx_car)) (realE (coord2_isReal hq)) hx_le hx_ge
          · -- q`2 ≤ p1`2; show p`2 ≤ q`2
            have hpq_le : EUCLID.coord2 p ≤ᵉ EUCLID.coord2 q := by
              rcases le_total_r (coord2_isReal hp) (coord2_isReal hq) with h | h
              · exact h
              · exfalso
                rcases le_total_r (coord2_isReal hp) (coord2_isReal hp1) with hp1' | h1p'
                · -- q`2 ≤ p`2 ≤ p1`2 → p ∈ LSeg(p1, q)
                  have hpin' : p ∈ TOPREAL1.LSeg2 p1 q := by
                    rw [LSeg2_symm hp1 hq]
                    have hseg : p ∈ TOPREAL1.LSeg2 (EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 q))
                        (EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 p1)) := by
                      rw [← th9 (coord1_isReal hq) (coord2_isReal hq) (coord2_isReal hp1) h21]
                      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hp, hqp1.symm, h, hp1'⟩
                    rwa [← EUCLID.th53 hq, ← hp1q1, ← EUCLID.th53 hp1] at hseg
                  exact hpnot hpin'
                · -- q`2 ≤ p1`2 ≤ p`2 → p1 ∈ LSeg(q, p)
                  have hp1in' : p1 ∈ TOPREAL1.LSeg2 q p := by
                    have hseg : p1 ∈ TOPREAL1.LSeg2 (EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 q))
                        (EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 p)) := by
                      rw [← th9 (coord1_isReal hq) (coord2_isReal hq) (coord2_isReal hp) h]
                      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hp1, hp1q1, h21, h1p'⟩
                    rwa [← EUCLID.th53 hq, hqp1, ← EUCLID.th53 hp] at hseg
                  exact hp1_not_qp hp1in'
            have hx1' : x ∈ TOPREAL1.LSeg2 q p1 := by rwa [LSeg2_symm hp1 hq] at hx1
            have hx2' : x ∈ TOPREAL1.LSeg2 p q := by rwa [LSeg2_symm hq hp] at hx2
            have hx_ge := (TOPREAL1.th4 hq hp1 h21 hx1').1
            have hx_le := (TOPREAL1.th4 hp hq hpq_le hx2').2
            exact XXREAL_0.th1 (realE (coord2_isReal hx_car)) (realE (coord2_isReal hq)) hx_le hx_ge
        exact (TARSKI.def1 q x).mpr (by rw [EUCLID.th53 hx_car, EUCLID.th53 hq, hx_c1, hx_c2])
      · -- p1`2 = q`2
        have hx_c2 : EUCLID.coord2 x = EUCLID.coord2 q := by
          have := LSeg2_const_coord2 hp1 hq hp1q2 hx1; rwa [hp1q2] at this
        exact (TARSKI.def1 q x).mpr (by rw [EUCLID.th53 hx_car, EUCLID.th53 hq, hx_c1, hx_c2])
    · -- q`2 = p`2
      have hx_c2 : EUCLID.coord2 x = EUCLID.coord2 q := LSeg2_const_coord2 hq hp hqp2 hx2
      rcases hp1q with hp1q1 | hp1q2
      · -- p1`1 = q`1
        have hx_c1 : EUCLID.coord1 x = EUCLID.coord1 q := by
          have := LSeg2_const_coord1 hp1 hq hp1q1 hx1; rwa [hp1q1] at this
        exact (TARSKI.def1 q x).mpr (by rw [EUCLID.th53 hx_car, EUCLID.th53 hq, hx_c1, hx_c2])
      · -- collinear horizontal: p1`2 = q`2 = p`2
        have hx_c1 : EUCLID.coord1 x = EUCLID.coord1 q := by
          rcases le_total_r (coord1_isReal hp1) (coord1_isReal hq) with h12 | h21
          · have hqp_le : EUCLID.coord1 q ≤ᵉ EUCLID.coord1 p := by
              rcases le_total_r (coord1_isReal hq) (coord1_isReal hp) with h | h
              · exact h
              · exfalso
                rcases le_total_r (coord1_isReal hp1) (coord1_isReal hp) with h1p | hp1_le
                · have hpin' : p ∈ TOPREAL1.LSeg2 p1 q := by
                    have hseg : p ∈ TOPREAL1.LSeg2 (EUCLID.point2 (EUCLID.coord1 p1) (EUCLID.coord2 p1))
                        (EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 p1)) := by
                      rw [← th10 (coord2_isReal hp1) (coord1_isReal hp1) (coord1_isReal hq) h12]
                      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hp, hqp2.symm.trans hp1q2.symm, h1p, h⟩
                    rwa [← EUCLID.th53 hp1, hp1q2, ← EUCLID.th53 hq] at hseg
                  exact hpnot hpin'
                · have hp1in' : p1 ∈ TOPREAL1.LSeg2 q p := by
                    rw [LSeg2_symm hq hp]
                    have hseg : p1 ∈ TOPREAL1.LSeg2 (EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 p))
                        (EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 p)) := by
                      rw [← th10 (coord2_isReal hp) (coord1_isReal hp) (coord1_isReal hq) h]
                      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hp1, hp1q2.trans hqp2, hp1_le, h12⟩
                    rwa [← EUCLID.th53 hp, ← hqp2, ← EUCLID.th53 hq] at hseg
                  exact hp1_not_qp hp1in'
            have hx_le := (TOPREAL1.th3 hp1 hq h12 hx1).2
            have hx_ge := (TOPREAL1.th3 hq hp hqp_le hx2).1
            exact XXREAL_0.th1 (realE (coord1_isReal hx_car)) (realE (coord1_isReal hq)) hx_le hx_ge
          · have hpq_le : EUCLID.coord1 p ≤ᵉ EUCLID.coord1 q := by
              rcases le_total_r (coord1_isReal hp) (coord1_isReal hq) with h | h
              · exact h
              · exfalso
                rcases le_total_r (coord1_isReal hp) (coord1_isReal hp1) with hp1' | h1p'
                · have hpin' : p ∈ TOPREAL1.LSeg2 p1 q := by
                    rw [LSeg2_symm hp1 hq]
                    have hseg : p ∈ TOPREAL1.LSeg2 (EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 q))
                        (EUCLID.point2 (EUCLID.coord1 p1) (EUCLID.coord2 q)) := by
                      rw [← th10 (coord2_isReal hq) (coord1_isReal hq) (coord1_isReal hp1) h21]
                      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hp, hqp2.symm, h, hp1'⟩
                    rwa [← EUCLID.th53 hq, ← hp1q2, ← EUCLID.th53 hp1] at hseg
                  exact hpnot hpin'
                · have hp1in' : p1 ∈ TOPREAL1.LSeg2 q p := by
                    have hseg : p1 ∈ TOPREAL1.LSeg2 (EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 q))
                        (EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 q)) := by
                      rw [← th10 (coord2_isReal hq) (coord1_isReal hq) (coord1_isReal hp) h]
                      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hp1, hp1q2, h21, h1p'⟩
                    rwa [← EUCLID.th53 hq, hqp2, ← EUCLID.th53 hp] at hseg
                  exact hp1_not_qp hp1in'
            have hx1' : x ∈ TOPREAL1.LSeg2 q p1 := by rwa [LSeg2_symm hp1 hq] at hx1
            have hx2' : x ∈ TOPREAL1.LSeg2 p q := by rwa [LSeg2_symm hq hp] at hx2
            have hx_ge := (TOPREAL1.th3 hq hp1 h21 hx1').1
            have hx_le := (TOPREAL1.th3 hp hq hpq_le hx2').2
            exact XXREAL_0.th1 (realE (coord1_isReal hx_car)) (realE (coord1_isReal hq)) hx_le hx_ge
        exact (TARSKI.def1 q x).mpr (by rw [EUCLID.th53 hx_car, EUCLID.th53 hq, hx_c1, hx_c2])
  · intro hx
    rw [(TARSKI.def1 q x).mp hx]
    exact (XBOOLE_0.def4 _ _ q).mpr
      ⟨by rw [LSeg2_symm hp1 hq]; exact RLTOPSP1.th68 hV hq hp1,
       RLTOPSP1.th68 hV hq hp⟩

/-- `TOPREAL3:43` (`Th43`): vertical-then-horizontal L-path from `p` to `q` meets `LSeg(p1, p)` only at `p`. -/
theorem th43 {p1 p q u r : TarskiSet.{u}}
    (hp1 : p1 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hu : u ∈ (EUCLID.Euclid CARD_1.num2).carrier) (hr : XREAL_0.isReal r)
    (hp1not : p1 ∉ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hpin : p ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hmin : EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 q) ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hmnot : EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 q) ∉ TOPREAL1.LSeg2 p1 p)
    (hp1p : EUCLID.coord1 p1 = EUCLID.coord1 p)
    (_hpq1 : EUCLID.coord1 p ≠ EUCLID.coord1 q)
    (hpq2 : EUCLID.coord2 p ≠ EUCLID.coord2 q) :
    (TOPREAL1.LSeg2 p (EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 q)) ∪
      TOPREAL1.LSeg2 (EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 q)) q) ∩
      TOPREAL1.LSeg2 p1 p = TARSKI.singleton p := by
  let m := EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 q)
  have hm := EUCLID.point2_mem_TOP_REAL_2 (coord1_isReal hp) (coord2_isReal hq)
  have hV := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
  have h42 := th42 hp1 hp hm hu hr hp1not hpin hmin hmnot
    (Or.inl ⟨(EUCLID.th52 _ _).1.symm, by rw [(EUCLID.th52 _ _).2]; exact hpq2⟩)
    (Or.inl hp1p)
  apply TARSKI.extensionality; intro x; constructor
  · intro hx
    have ⟨hxu, hxp1⟩ := (XBOOLE_0.def4 _ _ x).mp hx
    rcases (XBOOLE_0.def3 _ _ x).mp hxu with hx1 | hx2
    · rw [← h42]; exact (XBOOLE_0.def4 _ _ x).mpr ⟨hxp1, hx1⟩
    · exfalso
      have hx_car := LSeg2_mem_carrier hm hq hx2
      have hc1 : EUCLID.coord1 x = EUCLID.coord1 p := by
        have := LSeg2_const_coord1 hp1 hp hp1p hxp1; rwa [hp1p] at this
      have hc2 : EUCLID.coord2 x = EUCLID.coord2 q := by
        have := LSeg2_const_coord2 hm hq (EUCLID.th52 _ _).2 hx2
        rwa [(EUCLID.th52 _ _).2] at this
      have hxm : x = m := by rw [EUCLID.th53 hx_car, hc1, hc2]
      rw [hxm] at hxp1; exact hmnot hxp1
  · intro hx
    rw [(TARSKI.def1 p x).mp hx]
    exact (XBOOLE_0.def4 _ _ p).mpr
      ⟨(XBOOLE_0.def3 _ _ p).mpr (Or.inl (RLTOPSP1.th68 hV hp hm)),
       by rw [LSeg2_symm hp1 hp]; exact RLTOPSP1.th68 hV hp hp1⟩

/-- `TOPREAL3:44` (`Th44`): horizontal-then-vertical L-path from `p` to `q` meets `LSeg(p1, p)` only at `p`. -/
theorem th44 {p1 p q u r : TarskiSet.{u}}
    (hp1 : p1 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hu : u ∈ (EUCLID.Euclid CARD_1.num2).carrier) (hr : XREAL_0.isReal r)
    (hp1not : p1 ∉ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hpin : p ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hmin : EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 p) ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hmnot : EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 p) ∉ TOPREAL1.LSeg2 p1 p)
    (hp1p : EUCLID.coord2 p1 = EUCLID.coord2 p)
    (hpq1 : EUCLID.coord1 p ≠ EUCLID.coord1 q)
    (_hpq2 : EUCLID.coord2 p ≠ EUCLID.coord2 q) :
    (TOPREAL1.LSeg2 p (EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 p)) ∪
      TOPREAL1.LSeg2 (EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 p)) q) ∩
      TOPREAL1.LSeg2 p1 p = TARSKI.singleton p := by
  let m := EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 p)
  have hm := EUCLID.point2_mem_TOP_REAL_2 (coord1_isReal hq) (coord2_isReal hp)
  have hV := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
  have h42 := th42 hp1 hp hm hu hr hp1not hpin hmin hmnot
    (Or.inr ⟨by rw [(EUCLID.th52 _ _).1]; exact hpq1, (EUCLID.th52 _ _).2.symm⟩)
    (Or.inr hp1p)
  apply TARSKI.extensionality; intro x; constructor
  · intro hx
    have ⟨hxu, hxp1⟩ := (XBOOLE_0.def4 _ _ x).mp hx
    rcases (XBOOLE_0.def3 _ _ x).mp hxu with hx1 | hx2
    · rw [← h42]; exact (XBOOLE_0.def4 _ _ x).mpr ⟨hxp1, hx1⟩
    · exfalso
      have hx_car := LSeg2_mem_carrier hm hq hx2
      have hc2 : EUCLID.coord2 x = EUCLID.coord2 p := by
        have := LSeg2_const_coord2 hp1 hp hp1p hxp1; rwa [hp1p] at this
      have hc1 : EUCLID.coord1 x = EUCLID.coord1 q := by
        have := LSeg2_const_coord1 hm hq (EUCLID.th52 _ _).1 hx2
        rwa [(EUCLID.th52 _ _).1] at this
      have hxm : x = m := by rw [EUCLID.th53 hx_car, hc1, hc2]
      rw [hxm] at hxp1; exact hmnot hxp1
  · intro hx
    rw [(TARSKI.def1 p x).mp hx]
    exact (XBOOLE_0.def4 _ _ p).mpr
      ⟨(XBOOLE_0.def3 _ _ p).mpr (Or.inl (RLTOPSP1.th68 hV hp hm)),
       by rw [LSeg2_symm hp1 hp]; exact RLTOPSP1.th68 hV hp hp1⟩

/-- `TOPREAL3:45` (`Th45`): a real finite sequence of length `n` lies in the carrier of `Euclid n`. -/
theorem th45 {n f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf NUMBERS.REAL.{u} f)
    (hlen : FINSEQ_1.len f = n) :
    f ∈ (EUCLID.Euclid n).carrier :=
  (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL f).mpr ⟨hf, hlen⟩

/-- `TOPREAL3:46` (`Th46`): a real finite sequence of length `n` lies in the carrier of `TOP-REAL n`. -/
theorem th46 {n f : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hf : FINSEQ_1.isFinSequenceOf NUMBERS.REAL.{u} f)
    (hlen : FINSEQ_1.len f = n) :
    f ∈ (EUCLID.TOP_REAL n hn).carrier := by
  rw [EUCLID.th22 hn]; exact th45 hf hlen

end TOPREAL3
