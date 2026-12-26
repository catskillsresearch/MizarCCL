module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.XXREAL_0
public import MizarCCL.NAT_1
public import MizarCCL.CARD_1
public import MizarCCL.SQUARE_1
public import MizarCCL.COMPLEX1
public import MizarCCL.BINOP_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.MATRIX_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.METRIC_1
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.CONNSP_2
public import MizarCCL.PCOMPS_1
public import MizarCCL.TOPMETR
public import MizarCCL.RLTOPSP1
public import MizarCCL.EUCLID
public import MizarCCL.TOPREAL1
public import MizarCCL.TOPREAL3
public import MizarCCL.GOBOARD1
public import MizarCCL.GOBOARD5

/-!
# GOBOARD6: On the Geometry of a Go-board

Mizar article `GOBOARD6` by Andrzej Trybulec (1995).
Formalizes open balls and interiors in `TOP-REAL n`, interiors of Go-board
vertical/horizontal strips (`Th12`–`Th17`) and cells (`Th18`–`Th26`),
cell center points (`Th31`–`Th39`), segments from centers to boundary midpoints
and corners (`Th40`–`Th63`), segments joining adjacent cell centers (`Th64`–`Th81`),
cell-interior intersection lemmas (`Th82`–`Th90`), and metric closure criteria
(`Th91`–`Th93`).
-/

@[expose] public section

namespace GOBOARD6

open TARSKI XBOOLE_0
open scoped Classical

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

noncomputable abbrev TR2 : RLTOPSP1.RLTopStruct.{u} := TOPREAL1.TOP_REAL_2.{u}
noncomputable abbrev TR2_top : PRE_TOPC.TopStruct.{u} := TOPREAL1.TOP_REAL_2.{u}.toTopStruct
noncomputable abbrev Euc2 : METRIC_1.MetrStruct.{u} := EUCLID.Euclid (CARD_1.num2 : TarskiSet.{u})

noncomputable abbrev vadd (p q : TarskiSet.{u}) : TarskiSet.{u} :=
  ALGSTR_0.add TOPREAL1.TOP_REAL_2.{u}.toAddMagma p q

noncomputable abbrev vsub (p q : TarskiSet.{u}) : TarskiSet.{u} :=
  ALGSTR_0.sub TOPREAL1.TOP_REAL_2.{u}.toAddLoopStr p q

noncomputable abbrev vsmul (r p : TarskiSet.{u}) : TarskiSet.{u} :=
  RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct r p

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

private theorem add_zero_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ (∅ : TarskiSet.{u}) = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 (realC ha)
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs zero_isReal zero_isReal,
      ARYTM_0.th11 hr zero_isReal rfl, ARYTM_0.th11 hs zero_isReal rfl]

private theorem zero_add_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (realC zero_isReal) (realC ha)]; exact add_zero_c ha

private theorem sub_zero_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a -ᶜ (∅ : TarskiSet.{u}) = a := by
  have h := XCMPLX_1.th27 (realC ha) (realC zero_isReal)
  rw [add_zero_c (XREAL_0.sub_isReal ha zero_isReal)] at h; exact h.symm

private theorem one_le_of_pos_nat {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (hne : i ≠ (∅ : TarskiSet.{u})) : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i := by
  rcases XXREAL_0.le_connected (realE one_isReal) (realE (nat_isReal hi)) with hle | hge
  · exact hle
  · by_cases heq : i = FUNCT_3.one
    · rw [heq]; exact XXREAL_0.le_refl (realE one_isReal)
    · exfalso; exact hne (NAT_1.th14 hi ⟨hge, heq⟩)

private theorem nat_succ_le_of_lt {i j : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j) (hlt : i <ᵉ j) :
    i +ᶜ FUNCT_3.one ≤ᵉ j := by
  have hdiffN : ORDINAL1.isNatural (j -ᶜ i) := NAT_1.th21 hi hj hlt.1
  have hne0 : j -ᶜ i ≠ (∅ : TarskiSet.{u}) := fun h0 => hlt.2 (by
    have h := XCMPLX_1.th27 (realC (nat_isReal hj)) (realC (nat_isReal hi))
    rw [h0, zero_add_c (nat_isReal hi)] at h; exact h.symm)
  have h1le : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j -ᶜ i := one_le_of_pos_nat hdiffN hne0
  have h := (XREAL_1.th6 one_isReal (nat_isReal hdiffN) (nat_isReal hi)).mp h1le
  rwa [XCMPLX_0.add_comm (realC one_isReal) (realC (nat_isReal hi)),
       ← XCMPLX_1.th27 (realC (nat_isReal hj)) (realC (nat_isReal hi))] at h

private theorem one_le_succ_nat {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one := by
  have h := (XREAL_1.th6 zero_isReal (nat_isReal hi) one_isReal).mp (NAT_1.th2 hi)
  rwa [zero_add_c one_isReal] at h

private theorem lt_of_lt_of_le {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 (realE ha) (realE hb) (realE hc) h1.1 h2, fun heq =>
    h1.2 (XXREAL_0.th1 (realE ha) (realE hb) h1.1 (by rwa [heq]))⟩

private theorem lt_of_le_of_lt {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a ≤ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 (realE ha) (realE hb) (realE hc) h1 h2.1, fun heq =>
    h2.2 (XXREAL_0.th1 (realE hb) (realE hc) h2.1 (by rwa [← heq]))⟩

private theorem coord1_isReal {p : TarskiSet.{u}} (hp : p ∈ TR2.carrier) :
    XREAL_0.isReal (EUCLID.coord1 p) := by
  obtain ⟨x, y, hx, _, rfl⟩ := EUCLID.th51 hp; rw [(EUCLID.th52 x y).1]; exact hx

private theorem coord2_isReal {p : TarskiSet.{u}} (hp : p ∈ TR2.carrier) :
    XREAL_0.isReal (EUCLID.coord2 p) := by
  obtain ⟨x, y, _, hy, rfl⟩ := EUCLID.th51 hp; rw [(EUCLID.th52 x y).2]; exact hy

private theorem mem_to_isElement {S : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}}
    (hx : x ∈ S.carrier) : STRUCT_0.isElement x S :=
  Or.inr ⟨fun he => he ⟨x, hx⟩, hx⟩

private theorem tr2_isTopSpace : PRE_TOPC.isTopSpace TR2_top := by
  unfold TR2_top TOPREAL1.TOP_REAL_2
  rw [EUCLID.def8_top EUCLID.two_isNatural]
  exact PCOMPS_1.th33 Euc2

private theorem goBoard_pos {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) :
    (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len G ∧
    (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ MATRIX_1.width G := by
  have ⟨h1, h2⟩ := (GOBOARD1.lm1 hG.1).mp hG.2.1
  exact ⟨one_le_of_pos_nat (FINSEQ_1.len_isNatural hG.1.1.1) (Ne.symm h1.2),
         one_le_of_pos_nat (MATRIX_1.width_isNatural G) (Ne.symm h2.2)⟩

private theorem entry_mem_TR2 {G i j : TarskiSet.{u}}
    (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i ≤ᵉ FINSEQ_1.len G)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j ≤ᵉ MATRIX_1.width G) :
    MATRIX_1.entry G i j ∈ TR2.carrier := by
  have hi_dom : i ∈ RELAT_1.dom G := by
    rw [← FINSEQ_1.def3 hG.1.1.1]; exact (FINSEQ_1.th1 hi).mpr ⟨h1i, hil⟩
  have hj_seg : j ∈ FINSEQ_1.Seg (MATRIX_1.width G) := (FINSEQ_1.th1 hj).mpr ⟨h1j, hjw⟩
  exact MATRIX_1.entry_mem hG.1 (ZFMISC_1.th87.mpr ⟨hi_dom, hj_seg⟩)

private theorem nonneg_half {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) :
    (∅ : TarskiSet.{u}) <ᵉ a /ᶜ CARD_1.num2 ∧ a /ᶜ CARD_1.num2 <ᵉ a := by
  have h02 : (∅ : TarskiSet.{u}) <ᵉ CARD_1.num2 :=
    lt_of_lt_of_le zero_isReal one_isReal two_isReal zero_lt_one (by
      have h := NAT_1.th38 one_isNat
      have h2 : (CARD_1.num2 : TarskiSet.{u}) = ORDINAL1.succ FUNCT_3.one := by rw [one_eq_num1]; rfl
      rw [h2, h]
      have h1 := (XREAL_1.th6 zero_isReal one_isReal one_isReal).mp zero_lt_one.1
      rwa [zero_add_c one_isReal] at h1)
  have hpos := XREAL_1.th139 ha two_isReal ha0 h02
  have hhalf_lt : a /ᶜ CARD_1.num2 <ᵉ a := by
    have hsum : a /ᶜ CARD_1.num2 +ᶜ a /ᶜ CARD_1.num2 = a := by
      have h2ne : (CARD_1.num2 : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := h02.2.symm
      rw [XCMPLX_1.th62 (realC ha) (realC ha) (realC two_isReal)]
      have h2a : a +ᶜ a = a *ᶜ CARD_1.num2 := by
        have h11 : (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one = CARD_1.num2 := by
          have h := NAT_1.th38 one_isNat
          have h2 : (CARD_1.num2 : TarskiSet.{u}) = ORDINAL1.succ FUNCT_3.one := by rw [one_eq_num1]; rfl
          rw [h2, h]
        have h1a : a *ᶜ FUNCT_3.one = a := by
          have hdiv : (a *ᶜ FUNCT_3.one) /ᶜ a = FUNCT_3.one := by
            rw [XCMPLX_0.mul_comm (realC ha) (realC one_isReal)]
            exact (XCMPLX_1.th89 (realC one_isReal) (realC ha) ha0.2.symm).symm
          exact XCMPLX_1.th58 (realC (XREAL_0.mul_isReal ha one_isReal)) (realC ha) hdiv
        rw [← h11, XCMPLX_1.th8 (realC ha) (realC one_isReal) (realC one_isReal), h1a]
      rw [h2a, ← XCMPLX_1.th89 (realC ha) (realC two_isReal) h2ne]
    have hlt := XREAL_1.th29 (XREAL_0.div_isReal ha two_isReal) (XREAL_0.div_isReal ha two_isReal) hpos
    rwa [hsum] at hlt
  exact ⟨hpos, hhalf_lt⟩

/-! ## Section 1: Basic Coordinate, Ball, and Interior Lemmas (`Lm1`–`Lm6`, `Th1`–`Th11`) -/

/-- `GOBOARD6:Lm1`: `(p + q)`1 = p`1 + q`1 ∧ (p + q)`2 = p`2 + q`2`. -/
theorem lm1 {p q : TarskiSet.{u}} (hp : p ∈ TR2.carrier) (hq : q ∈ TR2.carrier) :
    EUCLID.coord1 (vadd p q) = EUCLID.coord1 p +ᶜ EUCLID.coord1 q ∧
    EUCLID.coord2 (vadd p q) = EUCLID.coord2 p +ᶜ EUCLID.coord2 q := by
  rw [vadd, EUCLID.th55 hp hq]; exact EUCLID.th52 _ _

/-- `GOBOARD6:Lm2`: `(p - q)`1 = p`1 - q`1 ∧ (p - q)`2 = p`2 - q`2`. -/
theorem lm2 {p q : TarskiSet.{u}} (hp : p ∈ TR2.carrier) (hq : q ∈ TR2.carrier) :
    EUCLID.coord1 (vsub p q) = EUCLID.coord1 p -ᶜ EUCLID.coord1 q ∧
    EUCLID.coord2 (vsub p q) = EUCLID.coord2 p -ᶜ EUCLID.coord2 q := by
  rw [vsub, EUCLID.th61 hp hq]; exact EUCLID.th52 _ _

/-- `GOBOARD6:Lm3`: `(r * p)`1 = r * p`1 ∧ (r * p)`2 = r * p`2`. -/
theorem lm3 {r p : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hp : p ∈ TR2.carrier) :
    EUCLID.coord1 (vsmul r p) = r *ᶜ EUCLID.coord1 p ∧
    EUCLID.coord2 (vsmul r p) = r *ᶜ EUCLID.coord2 p := by
  rw [vsmul, EUCLID.th57 hr hp]; exact EUCLID.th52 _ _

/-- `GOBOARD6:1` (`Th1`): in a non-empty reflexive metric structure, `r > 0 → u ∈ Ball(u, r)`. -/
theorem th1 {M : METRIC_1.MetrStruct.{u}} (hne : M.carrier ≠ (∅ : TarskiSet.{u}))
    (hrefl : METRIC_1.isReflexive M) {u r : TarskiSet.{u}}
    (hu : u ∈ M.carrier) (hrpos : (∅ : TarskiSet.{u}) <ᵉ r) :
    u ∈ METRIC_1.Ball M u r := by
  have hue := mem_to_isElement hu
  refine (METRIC_1.th11 hue hue).mpr ⟨hne, ?_⟩
  rw [(METRIC_1.th1 M).mpr hrefl u hue]; exact hrpos

/-- `GOBOARD6:Lm4`: `Ball(u, r)` is open in `TopSpaceMetr M`. -/
theorem lm4 {M : METRIC_1.MetrStruct.{u}} (htri : METRIC_1.isTriangle M)
    {u r : TarskiSet.{u}} (hu : u ∈ M.carrier) (hr : XREAL_0.isReal r) :
    PRE_TOPC.isOpen (PCOMPS_1.TopSpaceMetr M) (METRIC_1.Ball M u r) :=
  TOPMETR.th14 htri hu hr

/-- `GOBOARD6:2` (`Th2`): `Ball(p, r)` is a neighborhood of `q` in `TOP-REAL n` when `p = q` and `r > 0`. -/
theorem th2 {n p r : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp : p ∈ (EUCLID.Euclid n).carrier) (hr : XREAL_0.isReal r) (hrpos : (∅ : TarskiSet.{u}) <ᵉ r) :
    CONNSP_2.isNeighborhoodOfPoint (EUCLID.TOP_REAL n hn).toTopStruct p
      (METRIC_1.Ball (EUCLID.Euclid n) p r) := by
  have hM := EUCLID.Euclid_isMetrSpace hn
  have hne : (EUCLID.Euclid n).carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty p (h ▸ hp)
  have htop := EUCLID.def8_top hn
  rw [htop]
  refine ⟨METRIC_1.Ball_sub _ p r, ?_⟩
  exact (TOPS_1.th22 (PCOMPS_1.th33 (EUCLID.Euclid n)) (METRIC_1.Ball_sub _ p r)).mpr
    ⟨METRIC_1.Ball (EUCLID.Euclid n) p r, METRIC_1.Ball_sub _ p r,
     TOPMETR.th14 hM.2.2.2 hp hr, TARSKI.subset_refl _, th1 hne hM.1 hp hrpos⟩

/-- `GOBOARD6:3` (`Th3`): `Ball(u, r)` is open in `TOP-REAL n`. -/
theorem th3 {n u r : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hu : u ∈ (EUCLID.Euclid n).carrier) (hr : XREAL_0.isReal r) :
    PRE_TOPC.isOpen (EUCLID.TOP_REAL n hn).toTopStruct (METRIC_1.Ball (EUCLID.Euclid n) u r) := by
  rw [EUCLID.def8_top hn]
  exact lm4 (EUCLID.Euclid_isMetrSpace hn).2.2.2 hu hr

/-- `GOBOARD6:4` (`Th4`): `u ∈ Int P ↔ ∃ r > 0, Ball(u, r) ⊆ P` in `TopSpaceMetr M`. -/
theorem th4 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M)
    {u P : TarskiSet.{u}} (hu : u ∈ M.carrier) (hP : P ⊆ M.carrier) :
    u ∈ TOPS_1.Int (PCOMPS_1.TopSpaceMetr M) P ↔
      ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧ METRIC_1.Ball M u r ⊆ P := by
  have hTS := PCOMPS_1.th33 M
  have hne : M.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty u (h ▸ hu)
  constructor
  · intro huI
    have hopen := TOPS_1.Int_isOpen hTS P
    obtain ⟨r, hr, hrpos, hsub⟩ := (TOPMETR.th15 (TOPS_1.Int_isSubset _ P)).mp hopen u huI
    exact ⟨r, hr, hrpos, XBOOLE_1.th1 hsub (TOPS_1.th16 hP)⟩
  · rintro ⟨r, hr, hrpos, hsub⟩
    exact (TOPS_1.th22 hTS hP).mpr
      ⟨METRIC_1.Ball M u r, METRIC_1.Ball_sub M u r, lm4 hM.2.2.2 hu hr, hsub, th1 hne hM.1 hu hrpos⟩

/-- `GOBOARD6:Lm5`: `Int A` depends only on `the TopStruct of T`. -/
theorem lm5 (T : PRE_TOPC.TopStruct.{u}) (A : TarskiSet.{u}) :
    TOPS_1.Int T A = TOPS_1.Int T A := rfl

/-- `GOBOARD6:5` (`Th5`): `u ∈ Int P ↔ ∃ r > 0, Ball(u, r) ⊆ P` in `TOP-REAL n`. -/
theorem th5 {n u P : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hu : u ∈ (EUCLID.Euclid n).carrier) (hP : P ⊆ (EUCLID.TOP_REAL n hn).carrier) :
    u ∈ TOPS_1.Int (EUCLID.TOP_REAL n hn).toTopStruct P ↔
      ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧ METRIC_1.Ball (EUCLID.Euclid n) u r ⊆ P := by
  rw [EUCLID.def8_top hn]
  have hP' : P ⊆ (EUCLID.Euclid n).carrier := by rwa [← TOPREAL3.th8 hn]
  exact th4 (EUCLID.Euclid_isMetrSpace hn) hu hP'

/-- `GOBOARD6:6` (`Th6`): `dist(|[r1, s1]|, |[r2, s2]|) = sqrt((r1 - r2)^2 + (s1 - s2)^2)`. -/
theorem th6 {r1 s1 r2 s2 : TarskiSet.{u}}
    (hr1 : XREAL_0.isReal r1) (hs1 : XREAL_0.isReal s1)
    (hr2 : XREAL_0.isReal r2) (hs2 : XREAL_0.isReal s2) :
    METRIC_1.dist Euc2 (EUCLID.point2 r1 s1) (EUCLID.point2 r2 s2) =
      SQUARE_1.sqrt (SQUARE_1.sq (r1 -ᶜ r2) +ᶜ SQUARE_1.sq (s1 -ᶜ s2)) := by
  have hp1 := EUCLID.point2_mem_TOP_REAL_2 hr1 hs1
  have hp2 := EUCLID.point2_mem_TOP_REAL_2 hr2 hs2
  change BINOP_1.apply2 (EUCLID.Pitag_dist CARD_1.num2) (EUCLID.point2 r1 s1) (EUCLID.point2 r2 s2) = _
  rw [TOPREAL3.th7 hp1 hp2, (EUCLID.th52 r1 s1).1, (EUCLID.th52 r1 s1).2,
      (EUCLID.th52 r2 s2).1, (EUCLID.th52 r2 s2).2]

private theorem sq_zero : SQUARE_1.sq (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  unfold SQUARE_1.sq
  have hm := XCMPLX_1.th8 (realC zero_isReal) (realC zero_isReal) (realC zero_isReal)
  rw [add_zero_c zero_isReal] at hm
  exact XCMPLX_1.th2 (realC (XREAL_0.mul_isReal zero_isReal zero_isReal)) (realC zero_isReal)
    (realC (XREAL_0.mul_isReal zero_isReal zero_isReal))
    (by rw [zero_add_c (XREAL_0.mul_isReal zero_isReal zero_isReal)]; exact hm.symm)

private theorem neg_neg_c {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    XCMPLX_0.neg (XCMPLX_0.neg x) = x := by
  have h1 : (∅ : TarskiSet.{u}) -ᶜ x = XCMPLX_0.neg x := by
    have h := XCMPLX_1.th142 (realC hx) (realC zero_isReal)
    rw [sub_zero_c hx] at h; exact h.symm
  have h2 : (∅ : TarskiSet.{u}) -ᶜ XCMPLX_0.neg x = XCMPLX_0.neg (XCMPLX_0.neg x) := by
    have h := XCMPLX_1.th142 (realC (XREAL_0.neg_isReal hx)) (realC zero_isReal)
    rw [sub_zero_c (XREAL_0.neg_isReal hx)] at h; exact h.symm
  rw [← h2, ← h1, XCMPLX_1.th18 (realC zero_isReal) (realC hx)]

private theorem sq_neg {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    SQUARE_1.sq (XCMPLX_0.neg x) = SQUARE_1.sq x := by
  unfold SQUARE_1.sq
  rw [XCMPLX_1.th174 (realC hx) (realC (XREAL_0.neg_isReal hx)),
      XCMPLX_0.mul_comm (realC hx) (realC (XREAL_0.neg_isReal hx)),
      XCMPLX_1.th174 (realC hx) (realC hx),
      neg_neg_c (XREAL_0.mul_isReal hx hx)]

/-- `GOBOARD6:7` (`Th7`): `0 ≤ r2 < r1 → |[r + r2, s]| ∈ Ball(|[r, s]|, r1)`. -/
theorem th7 {r s r1 r2 : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (hs : XREAL_0.isReal s)
    (_hr1 : XREAL_0.isReal r1) (hr2 : XREAL_0.isReal r2)
    (h0 : (∅ : TarskiSet.{u}) ≤ᵉ r2) (hlt : r2 <ᵉ r1) :
    EUCLID.point2 (r +ᶜ r2) s ∈ METRIC_1.Ball Euc2 (EUCLID.point2 r s) r1 := by
  have hu : EUCLID.point2 r s ∈ Euc2.carrier := by
    rw [← TOPREAL3.th8 EUCLID.two_isNatural]; exact EUCLID.point2_mem_TOP_REAL_2 hr hs
  have hv : EUCLID.point2 (r +ᶜ r2) s ∈ Euc2.carrier := by
    rw [← TOPREAL3.th8 EUCLID.two_isNatural]; exact EUCLID.point2_mem_TOP_REAL_2 (XREAL_0.add_isReal hr hr2) hs
  have hne : Euc2.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ hu)
  refine (METRIC_1.th11 (mem_to_isElement hu) (mem_to_isElement hv)).mpr ⟨hne, ?_⟩
  rw [th6 hr hs (XREAL_0.add_isReal hr hr2) hs, XCMPLX_1.th14 (realC hs), sq_zero,
      add_zero_c (SQUARE_1.sq_isReal (XREAL_0.sub_isReal hr (XREAL_0.add_isReal hr hr2)))]
  have hsub : r -ᶜ (r +ᶜ r2) = XCMPLX_0.neg r2 := by
    rw [← XCMPLX_1.th142 (realC (XREAL_0.add_isReal hr hr2)) (realC hr),
        XCMPLX_0.add_comm (realC hr) (realC hr2), (XCMPLX_1.th26 (realC hr2) (realC hr)).symm]
  rw [hsub, sq_neg hr2, SQUARE_1.th22 hr2 h0]; exact hlt

/-- `GOBOARD6:8` (`Th8`): `0 ≤ s2 < s1 → |[r, s + s2]| ∈ Ball(|[r, s]|, s1)`. -/
theorem th8 {r s s1 s2 : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (hs : XREAL_0.isReal s)
    (_hs1 : XREAL_0.isReal s1) (hs2 : XREAL_0.isReal s2)
    (h0 : (∅ : TarskiSet.{u}) ≤ᵉ s2) (hlt : s2 <ᵉ s1) :
    EUCLID.point2 r (s +ᶜ s2) ∈ METRIC_1.Ball Euc2 (EUCLID.point2 r s) s1 := by
  have hu : EUCLID.point2 r s ∈ Euc2.carrier := by
    rw [← TOPREAL3.th8 EUCLID.two_isNatural]; exact EUCLID.point2_mem_TOP_REAL_2 hr hs
  have hv : EUCLID.point2 r (s +ᶜ s2) ∈ Euc2.carrier := by
    rw [← TOPREAL3.th8 EUCLID.two_isNatural]; exact EUCLID.point2_mem_TOP_REAL_2 hr (XREAL_0.add_isReal hs hs2)
  have hne : Euc2.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ hu)
  refine (METRIC_1.th11 (mem_to_isElement hu) (mem_to_isElement hv)).mpr ⟨hne, ?_⟩
  rw [th6 hr hs hr (XREAL_0.add_isReal hs hs2), XCMPLX_1.th14 (realC hr), sq_zero,
      zero_add_c (SQUARE_1.sq_isReal (XREAL_0.sub_isReal hs (XREAL_0.add_isReal hs hs2)))]
  have hsub : s -ᶜ (s +ᶜ s2) = XCMPLX_0.neg s2 := by
    rw [← XCMPLX_1.th142 (realC (XREAL_0.add_isReal hs hs2)) (realC hs),
        XCMPLX_0.add_comm (realC hs) (realC hs2), (XCMPLX_1.th26 (realC hs2) (realC hs)).symm]
  rw [hsub, sq_neg hs2, SQUARE_1.th22 hs2 h0]; exact hlt

/-- `GOBOARD6:9` (`Th9`): `0 ≤ r2 < r1 → |[r - r2, s]| ∈ Ball(|[r, s]|, r1)`. -/
theorem th9 {r s r1 r2 : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (hs : XREAL_0.isReal s)
    (_hr1 : XREAL_0.isReal r1) (hr2 : XREAL_0.isReal r2)
    (h0 : (∅ : TarskiSet.{u}) ≤ᵉ r2) (hlt : r2 <ᵉ r1) :
    EUCLID.point2 (r -ᶜ r2) s ∈ METRIC_1.Ball Euc2 (EUCLID.point2 r s) r1 := by
  have hu : EUCLID.point2 r s ∈ Euc2.carrier := by
    rw [← TOPREAL3.th8 EUCLID.two_isNatural]; exact EUCLID.point2_mem_TOP_REAL_2 hr hs
  have hv : EUCLID.point2 (r -ᶜ r2) s ∈ Euc2.carrier := by
    rw [← TOPREAL3.th8 EUCLID.two_isNatural]; exact EUCLID.point2_mem_TOP_REAL_2 (XREAL_0.sub_isReal hr hr2) hs
  have hne : Euc2.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ hu)
  refine (METRIC_1.th11 (mem_to_isElement hu) (mem_to_isElement hv)).mpr ⟨hne, ?_⟩
  rw [th6 hr hs (XREAL_0.sub_isReal hr hr2) hs, XCMPLX_1.th14 (realC hs), sq_zero,
      add_zero_c (SQUARE_1.sq_isReal (XREAL_0.sub_isReal hr (XREAL_0.sub_isReal hr hr2))),
      XCMPLX_1.th18 (realC hr) (realC hr2), SQUARE_1.th22 hr2 h0]
  exact hlt

/-- `GOBOARD6:10` (`Th10`): `0 ≤ s2 < s1 → |[r, s - s2]| ∈ Ball(|[r, s]|, s1)`. -/
theorem th10 {r s s1 s2 : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (hs : XREAL_0.isReal s)
    (_hs1 : XREAL_0.isReal s1) (hs2 : XREAL_0.isReal s2)
    (h0 : (∅ : TarskiSet.{u}) ≤ᵉ s2) (hlt : s2 <ᵉ s1) :
    EUCLID.point2 r (s -ᶜ s2) ∈ METRIC_1.Ball Euc2 (EUCLID.point2 r s) s1 := by
  have hu : EUCLID.point2 r s ∈ Euc2.carrier := by
    rw [← TOPREAL3.th8 EUCLID.two_isNatural]; exact EUCLID.point2_mem_TOP_REAL_2 hr hs
  have hv : EUCLID.point2 r (s -ᶜ s2) ∈ Euc2.carrier := by
    rw [← TOPREAL3.th8 EUCLID.two_isNatural]; exact EUCLID.point2_mem_TOP_REAL_2 hr (XREAL_0.sub_isReal hs hs2)
  have hne : Euc2.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ hu)
  refine (METRIC_1.th11 (mem_to_isElement hu) (mem_to_isElement hv)).mpr ⟨hne, ?_⟩
  rw [th6 hr hs hr (XREAL_0.sub_isReal hs hs2), XCMPLX_1.th14 (realC hr), sq_zero,
      zero_add_c (SQUARE_1.sq_isReal (XREAL_0.sub_isReal hs (XREAL_0.sub_isReal hs hs2))),
      XCMPLX_1.th18 (realC hs) (realC hs2), SQUARE_1.th22 hs2 h0]
  exact hlt

/-- `GOBOARD6:11` (`Th11`): parallelogram identity `G*(i,j) + G*(i+1,j+1) = G*(i,j+1) + G*(i+1,j)`. -/
theorem th11 {G i j : TarskiSet.{u}}
    (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G) :
    vadd (MATRIX_1.entry G i j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)) =
    vadd (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hj1N := NAT_1.add_isNatural hj one_isNat
  have hlN := FINSEQ_1.len_isNatural hG.1.1.1
  have hwN := MATRIX_1.width_isNatural G
  have h1i1 := one_le_succ_nat hi; have hi1l := nat_succ_le_of_lt hi hlN hil
  have h1j1 := one_le_succ_nat hj; have hj1w := nat_succ_le_of_lt hj hwN hjw
  have hp00 := entry_mem_TR2 hG hi hj h1i hil.1 h1j hjw.1
  have hp11 := entry_mem_TR2 hG hi1N hj1N h1i1 hi1l h1j1 hj1w
  have hp01 := entry_mem_TR2 hG hi hj1N h1i hil.1 h1j1 hj1w
  have hp10 := entry_mem_TR2 hG hi1N hj h1i1 hi1l h1j hjw.1
  have hc1_a : EUCLID.coord1 (MATRIX_1.entry G i j) = EUCLID.coord1 (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)) := by
    rw [GOBOARD5.th2 hG.1 hG.2.2.1 hi hj h1j hjw.1 h1i hil.1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi hj1N h1j1 hj1w h1i hil.1]
  have hc1_b : EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)) =
      EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j) := by
    rw [GOBOARD5.th2 hG.1 hG.2.2.1 hi1N hj1N h1j1 hj1w h1i1 hi1l,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi1N hj h1j hjw.1 h1i1 hi1l]
  have hc2_a : EUCLID.coord2 (MATRIX_1.entry G i j) = EUCLID.coord2 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j) := by
    rw [GOBOARD5.th1 hG.1 hG.2.2.2.1 hi hj h1j hjw.1 h1i hil.1,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N hj h1j hjw.1 h1i1 hi1l]
  have hc2_b : EUCLID.coord2 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)) =
      EUCLID.coord2 (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)) := by
    rw [GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N hj1N h1j1 hj1w h1i1 hi1l,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi hj1N h1j1 hj1w h1i hil.1]
  rw [vadd, vadd, EUCLID.th55 hp00 hp11, EUCLID.th55 hp01 hp10,
      hc1_a, hc1_b, hc2_a, hc2_b,
      XCMPLX_0.add_comm (realC (coord2_isReal hp10)) (realC (coord2_isReal hp01))]

/-- `GOBOARD6:Lm6`: `the TopStruct of TOP-REAL 2 = TopSpaceMetr (Euclid 2)`. -/
theorem lm6 : TR2_top = PCOMPS_1.TopSpaceMetr Euc2 :=
  EUCLID.def8_top EUCLID.two_isNatural

/-! ## Section 2: Interiors of Strips and Cells (`Th12`–`Th30`) -/

private theorem dist_ge_coord1_sub {p q : TarskiSet.{u}}
    (hp : p ∈ TR2.carrier) (hq : q ∈ TR2.carrier) :
    EUCLID.coord1 q -ᶜ EUCLID.coord1 p ≤ᵉ METRIC_1.dist Euc2 p q ∧
    EUCLID.coord1 p -ᶜ EUCLID.coord1 q ≤ᵉ METRIC_1.dist Euc2 p q := by
  have hp1 := coord1_isReal hp; have hp2 := coord2_isReal hp
  have hq1 := coord1_isReal hq; have hq2 := coord2_isReal hq
  have hpE : p ∈ Euc2.carrier := TOPREAL3.th8 EUCLID.two_isNatural ▸ hp
  have hqE : q ∈ Euc2.carrier := TOPREAL3.th8 EUCLID.two_isNatural ▸ hq
  have hd : METRIC_1.dist Euc2 p q =
      SQUARE_1.sqrt (SQUARE_1.sq (EUCLID.coord1 p -ᶜ EUCLID.coord1 q) +ᶜ
                     SQUARE_1.sq (EUCLID.coord2 p -ᶜ EUCLID.coord2 q)) :=
    TOPREAL3.th7 hp hq
  have hsq1 := XREAL_1.th63 (XREAL_0.sub_isReal hp1 hq1)
  have hsq2 := XREAL_1.th63 (XREAL_0.sub_isReal hp2 hq2)
  have hle_sum : SQUARE_1.sq (EUCLID.coord1 p -ᶜ EUCLID.coord1 q) ≤ᵉ
      SQUARE_1.sq (EUCLID.coord1 p -ᶜ EUCLID.coord1 q) +ᶜ SQUARE_1.sq (EUCLID.coord2 p -ᶜ EUCLID.coord2 q) := by
    have h := (XREAL_1.th6 zero_isReal (SQUARE_1.sq_isReal (XREAL_0.sub_isReal hp2 hq2))
      (SQUARE_1.sq_isReal (XREAL_0.sub_isReal hp1 hq1))).mp hsq2
    rwa [zero_add_c (SQUARE_1.sq_isReal (XREAL_0.sub_isReal hp1 hq1)),
         XCMPLX_0.add_comm (realC (SQUARE_1.sq_isReal (XREAL_0.sub_isReal hp2 hq2)))
           (realC (SQUARE_1.sq_isReal (XREAL_0.sub_isReal hp1 hq1)))] at h
  have hsqrt_le : SQUARE_1.sqrt (SQUARE_1.sq (EUCLID.coord1 p -ᶜ EUCLID.coord1 q)) ≤ᵉ METRIC_1.dist Euc2 p q := by
    rw [hd]; exact SQUARE_1.th26 (SQUARE_1.sq_isReal (XREAL_0.sub_isReal hp1 hq1))
      (XREAL_0.add_isReal (SQUARE_1.sq_isReal (XREAL_0.sub_isReal hp1 hq1))
        (SQUARE_1.sq_isReal (XREAL_0.sub_isReal hp2 hq2))) hsq1 hle_sum
  have hle_abs : ∀ d, XREAL_0.isReal d → d ≤ᵉ SQUARE_1.sqrt (SQUARE_1.sq d) := by
    intro d hdR
    rcases XXREAL_0.le_connected (realE zero_isReal) (realE hdR) with h0d | hd0
    · rw [SQUARE_1.th22 hdR h0d]; exact XXREAL_0.le_refl (realE hdR)
    · have h0sq := (SQUARE_1.def2 (SQUARE_1.sq_isReal hdR) (XREAL_1.th63 hdR)).1
      exact XXREAL_0.th2 (realE hdR) (realE zero_isReal) (realE (SQUARE_1.sqrt_isReal _)) hd0 h0sq
  have h1 : EUCLID.coord1 p -ᶜ EUCLID.coord1 q ≤ᵉ METRIC_1.dist Euc2 p q :=
    XXREAL_0.th2 (realE (XREAL_0.sub_isReal hp1 hq1))
      (realE (SQUARE_1.sqrt_isReal _))
      (realE (METRIC_1.dist_isReal (mem_to_isElement hpE) (mem_to_isElement hqE)))
      (hle_abs _ (XREAL_0.sub_isReal hp1 hq1)) hsqrt_le
  have h2 : EUCLID.coord1 q -ᶜ EUCLID.coord1 p ≤ᵉ METRIC_1.dist Euc2 p q := by
    have hsq_eq : SQUARE_1.sq (EUCLID.coord1 q -ᶜ EUCLID.coord1 p) =
        SQUARE_1.sq (EUCLID.coord1 p -ᶜ EUCLID.coord1 q) := by
      rw [← XCMPLX_1.th142 (realC hp1) (realC hq1), sq_neg (XREAL_0.sub_isReal hp1 hq1)]
    exact XXREAL_0.th2 (realE (XREAL_0.sub_isReal hq1 hp1))
      (realE (SQUARE_1.sqrt_isReal _))
      (realE (METRIC_1.dist_isReal (mem_to_isElement hpE) (mem_to_isElement hqE)))
      (hle_abs _ (XREAL_0.sub_isReal hq1 hp1)) (by rw [hsq_eq]; exact hsqrt_le)
  exact ⟨h2, h1⟩

private theorem dist_ge_coord2_sub {p q : TarskiSet.{u}}
    (hp : p ∈ TR2.carrier) (hq : q ∈ TR2.carrier) :
    EUCLID.coord2 q -ᶜ EUCLID.coord2 p ≤ᵉ METRIC_1.dist Euc2 p q ∧
    EUCLID.coord2 p -ᶜ EUCLID.coord2 q ≤ᵉ METRIC_1.dist Euc2 p q := by
  have hp1 := coord1_isReal hp; have hp2 := coord2_isReal hp
  have hq1 := coord1_isReal hq; have hq2 := coord2_isReal hq
  have hpE : p ∈ Euc2.carrier := TOPREAL3.th8 EUCLID.two_isNatural ▸ hp
  have hqE : q ∈ Euc2.carrier := TOPREAL3.th8 EUCLID.two_isNatural ▸ hq
  have hd : METRIC_1.dist Euc2 p q =
      SQUARE_1.sqrt (SQUARE_1.sq (EUCLID.coord1 p -ᶜ EUCLID.coord1 q) +ᶜ
                     SQUARE_1.sq (EUCLID.coord2 p -ᶜ EUCLID.coord2 q)) :=
    TOPREAL3.th7 hp hq
  have hsq1 := XREAL_1.th63 (XREAL_0.sub_isReal hp1 hq1)
  have hsq2 := XREAL_1.th63 (XREAL_0.sub_isReal hp2 hq2)
  have hle_sum : SQUARE_1.sq (EUCLID.coord2 p -ᶜ EUCLID.coord2 q) ≤ᵉ
      SQUARE_1.sq (EUCLID.coord1 p -ᶜ EUCLID.coord1 q) +ᶜ SQUARE_1.sq (EUCLID.coord2 p -ᶜ EUCLID.coord2 q) := by
    have h := (XREAL_1.th6 zero_isReal (SQUARE_1.sq_isReal (XREAL_0.sub_isReal hp1 hq1))
      (SQUARE_1.sq_isReal (XREAL_0.sub_isReal hp2 hq2))).mp hsq1
    rwa [zero_add_c (SQUARE_1.sq_isReal (XREAL_0.sub_isReal hp2 hq2))] at h
  have hsqrt_le : SQUARE_1.sqrt (SQUARE_1.sq (EUCLID.coord2 p -ᶜ EUCLID.coord2 q)) ≤ᵉ METRIC_1.dist Euc2 p q := by
    rw [hd]; exact SQUARE_1.th26 (SQUARE_1.sq_isReal (XREAL_0.sub_isReal hp2 hq2))
      (XREAL_0.add_isReal (SQUARE_1.sq_isReal (XREAL_0.sub_isReal hp1 hq1))
        (SQUARE_1.sq_isReal (XREAL_0.sub_isReal hp2 hq2))) hsq2 hle_sum
  have hle_abs : ∀ d, XREAL_0.isReal d → d ≤ᵉ SQUARE_1.sqrt (SQUARE_1.sq d) := by
    intro d hdR
    rcases XXREAL_0.le_connected (realE zero_isReal) (realE hdR) with h0d | hd0
    · rw [SQUARE_1.th22 hdR h0d]; exact XXREAL_0.le_refl (realE hdR)
    · have h0sq := (SQUARE_1.def2 (SQUARE_1.sq_isReal hdR) (XREAL_1.th63 hdR)).1
      exact XXREAL_0.th2 (realE hdR) (realE zero_isReal) (realE (SQUARE_1.sqrt_isReal _)) hd0 h0sq
  have h1 : EUCLID.coord2 p -ᶜ EUCLID.coord2 q ≤ᵉ METRIC_1.dist Euc2 p q :=
    XXREAL_0.th2 (realE (XREAL_0.sub_isReal hp2 hq2))
      (realE (SQUARE_1.sqrt_isReal _))
      (realE (METRIC_1.dist_isReal (mem_to_isElement hpE) (mem_to_isElement hqE)))
      (hle_abs _ (XREAL_0.sub_isReal hp2 hq2)) hsqrt_le
  have h2 : EUCLID.coord2 q -ᶜ EUCLID.coord2 p ≤ᵉ METRIC_1.dist Euc2 p q := by
    have hsq_eq : SQUARE_1.sq (EUCLID.coord2 q -ᶜ EUCLID.coord2 p) =
        SQUARE_1.sq (EUCLID.coord2 p -ᶜ EUCLID.coord2 q) := by
      rw [← XCMPLX_1.th142 (realC hp2) (realC hq2), sq_neg (XREAL_0.sub_isReal hp2 hq2)]
    exact XXREAL_0.th2 (realE (XREAL_0.sub_isReal hq2 hp2))
      (realE (SQUARE_1.sqrt_isReal _))
      (realE (METRIC_1.dist_isReal (mem_to_isElement hpE) (mem_to_isElement hqE)))
      (hle_abs _ (XREAL_0.sub_isReal hq2 hp2)) (by rw [hsq_eq]; exact hsqrt_le)
  exact ⟨h2, h1⟩

private theorem int_halfspace_x_le {c : TarskiSet.{u}} (hc : XREAL_0.isReal c) :
    TOPS_1.Int TR2_top (AXIOMS.sep TR2.carrier (fun p => EUCLID.coord1 p ≤ᵉ c)) =
    AXIOMS.sep TR2.carrier (fun p => EUCLID.coord1 p <ᵉ c) := by
  have hsub : AXIOMS.sep TR2.carrier (fun p => EUCLID.coord1 p ≤ᵉ c) ⊆ TR2.carrier :=
    fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1
  apply TARSKI.extensionality; intro p
  rw [AXIOMS.sep_iff]
  constructor
  · intro hpI
    have hpTR := TOPS_1.Int_isSubset TR2_top _ p hpI
    have hpE : p ∈ Euc2.carrier := TOPREAL3.th8 EUCLID.two_isNatural ▸ hpTR
    obtain ⟨r, hr, hrpos, hball⟩ := (th5 EUCLID.two_isNatural hpE hsub).mp hpI
    have ⟨hpos2, hlt2⟩ := nonneg_half hr hrpos
    have hq_ball : EUCLID.point2 (EUCLID.coord1 p +ᶜ r /ᶜ CARD_1.num2) (EUCLID.coord2 p) ∈
        METRIC_1.Ball Euc2 p r := by
      have hb := th7 (coord1_isReal hpTR) (coord2_isReal hpTR) hr (XREAL_0.div_isReal hr two_isReal) hpos2.1 hlt2
      rwa [← EUCLID.th53 hpTR] at hb
    have hq_le := ((AXIOMS.sep_iff _ _ _).mp (hball _ hq_ball)).2
    rw [(EUCLID.th52 _ _).1] at hq_le
    exact ⟨hpTR, lt_of_lt_of_le (coord1_isReal hpTR)
      (XREAL_0.add_isReal (coord1_isReal hpTR) (XREAL_0.div_isReal hr two_isReal)) hc
      (XREAL_1.th29 (XREAL_0.div_isReal hr two_isReal) (coord1_isReal hpTR) hpos2) hq_le⟩
  · rintro ⟨hpTR, hlt⟩
    have hpE : p ∈ Euc2.carrier := TOPREAL3.th8 EUCLID.two_isNatural ▸ hpTR
    refine (th5 EUCLID.two_isNatural hpE hsub).mpr ⟨c -ᶜ EUCLID.coord1 p,
      XREAL_0.sub_isReal hc (coord1_isReal hpTR),
      XREAL_1.th50 (coord1_isReal hpTR) hc hlt, ?_⟩
    intro q hqB
    have hqE := METRIC_1.Ball_sub Euc2 p _ q hqB
    have hqTR : q ∈ TR2.carrier := (TOPREAL3.th8 EUCLID.two_isNatural).symm ▸ hqE
    have hdist := ((METRIC_1.th11 (mem_to_isElement hpE) (mem_to_isElement hqE)).mp hqB).2
    have hdiff := lt_of_le_of_lt (XREAL_0.sub_isReal (coord1_isReal hqTR) (coord1_isReal hpTR))
      (METRIC_1.dist_isReal (mem_to_isElement hpE) (mem_to_isElement hqE))
      (XREAL_0.sub_isReal hc (coord1_isReal hpTR))
      (dist_ge_coord1_sub hpTR hqTR).1 hdist
    have hqlt := (XREAL_1.th6 (XREAL_0.sub_isReal (coord1_isReal hqTR) (coord1_isReal hpTR))
      (XREAL_0.sub_isReal hc (coord1_isReal hpTR)) (coord1_isReal hpTR)).mp hdiff.1
    rw [← XCMPLX_1.th27 (realC (coord1_isReal hqTR)) (realC (coord1_isReal hpTR)),
        ← XCMPLX_1.th27 (realC hc) (realC (coord1_isReal hpTR))] at hqlt
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hqTR, hqlt⟩

private theorem int_halfspace_x_ge {c : TarskiSet.{u}} (hc : XREAL_0.isReal c) :
    TOPS_1.Int TR2_top (AXIOMS.sep TR2.carrier (fun p => c ≤ᵉ EUCLID.coord1 p)) =
    AXIOMS.sep TR2.carrier (fun p => c <ᵉ EUCLID.coord1 p) := by
  have hsub : AXIOMS.sep TR2.carrier (fun p => c ≤ᵉ EUCLID.coord1 p) ⊆ TR2.carrier :=
    fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1
  apply TARSKI.extensionality; intro p
  rw [AXIOMS.sep_iff]
  constructor
  · intro hpI
    have hpTR := TOPS_1.Int_isSubset TR2_top _ p hpI
    have hpE : p ∈ Euc2.carrier := TOPREAL3.th8 EUCLID.two_isNatural ▸ hpTR
    obtain ⟨r, hr, hrpos, hball⟩ := (th5 EUCLID.two_isNatural hpE hsub).mp hpI
    have ⟨hpos2, hlt2⟩ := nonneg_half hr hrpos
    have hq_ball : EUCLID.point2 (EUCLID.coord1 p -ᶜ r /ᶜ CARD_1.num2) (EUCLID.coord2 p) ∈
        METRIC_1.Ball Euc2 p r := by
      have hb := th9 (coord1_isReal hpTR) (coord2_isReal hpTR) hr (XREAL_0.div_isReal hr two_isReal) hpos2.1 hlt2
      rwa [← EUCLID.th53 hpTR] at hb
    have hq_ge := ((AXIOMS.sep_iff _ _ _).mp (hball _ hq_ball)).2
    rw [(EUCLID.th52 _ _).1] at hq_ge
    exact ⟨hpTR, lt_of_le_of_lt hc (XREAL_0.sub_isReal (coord1_isReal hpTR) (XREAL_0.div_isReal hr two_isReal))
      (coord1_isReal hpTR) hq_ge
      (XREAL_1.th44 (XREAL_0.div_isReal hr two_isReal) (coord1_isReal hpTR) hpos2)⟩
  · rintro ⟨hpTR, hlt⟩
    have hpE : p ∈ Euc2.carrier := TOPREAL3.th8 EUCLID.two_isNatural ▸ hpTR
    refine (th5 EUCLID.two_isNatural hpE hsub).mpr ⟨EUCLID.coord1 p -ᶜ c,
      XREAL_0.sub_isReal (coord1_isReal hpTR) hc,
      XREAL_1.th50 hc (coord1_isReal hpTR) hlt, ?_⟩
    intro q hqB
    have hqE := METRIC_1.Ball_sub Euc2 p _ q hqB
    have hqTR : q ∈ TR2.carrier := (TOPREAL3.th8 EUCLID.two_isNatural).symm ▸ hqE
    have hdist := ((METRIC_1.th11 (mem_to_isElement hpE) (mem_to_isElement hqE)).mp hqB).2
    have hdiff := lt_of_le_of_lt (XREAL_0.sub_isReal (coord1_isReal hpTR) (coord1_isReal hqTR))
      (METRIC_1.dist_isReal (mem_to_isElement hpE) (mem_to_isElement hqE))
      (XREAL_0.sub_isReal (coord1_isReal hpTR) hc)
      (dist_ge_coord1_sub hpTR hqTR).2 hdist
    have h1 := (XREAL_1.th6 (XREAL_0.sub_isReal (coord1_isReal hpTR) (coord1_isReal hqTR))
      (XREAL_0.sub_isReal (coord1_isReal hpTR) hc) (coord1_isReal hqTR)).mp hdiff.1
    rw [← XCMPLX_1.th27 (realC (coord1_isReal hpTR)) (realC (coord1_isReal hqTR))] at h1
    have h2 := (XREAL_1.th6 (coord1_isReal hpTR)
      (XREAL_0.add_isReal (XREAL_0.sub_isReal (coord1_isReal hpTR) hc) (coord1_isReal hqTR))
      hc).mp h1
    have h3 : (EUCLID.coord1 p -ᶜ c +ᶜ EUCLID.coord1 q) +ᶜ c = EUCLID.coord1 p +ᶜ EUCLID.coord1 q := by
      rw [XCMPLX_0.add_comm (realC (XREAL_0.sub_isReal (coord1_isReal hpTR) hc)) (realC (coord1_isReal hqTR)),
          ← XCMPLX_1.th1 (realC (coord1_isReal hqTR)) (realC (XREAL_0.sub_isReal (coord1_isReal hpTR) hc)) (realC hc),
          ← XCMPLX_1.th27 (realC (coord1_isReal hpTR)) (realC hc),
          XCMPLX_0.add_comm (realC (coord1_isReal hqTR)) (realC (coord1_isReal hpTR))]
    rw [h3, XCMPLX_0.add_comm (realC (coord1_isReal hpTR)) (realC hc),
        XCMPLX_0.add_comm (realC (coord1_isReal hpTR)) (realC (coord1_isReal hqTR))] at h2
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hqTR, (XREAL_1.th6 hc (coord1_isReal hqTR) (coord1_isReal hpTR)).mpr h2⟩

private theorem int_halfspace_y_le {c : TarskiSet.{u}} (hc : XREAL_0.isReal c) :
    TOPS_1.Int TR2_top (AXIOMS.sep TR2.carrier (fun p => EUCLID.coord2 p ≤ᵉ c)) =
    AXIOMS.sep TR2.carrier (fun p => EUCLID.coord2 p <ᵉ c) := by
  have hsub : AXIOMS.sep TR2.carrier (fun p => EUCLID.coord2 p ≤ᵉ c) ⊆ TR2.carrier :=
    fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1
  apply TARSKI.extensionality; intro p
  rw [AXIOMS.sep_iff]
  constructor
  · intro hpI
    have hpTR := TOPS_1.Int_isSubset TR2_top _ p hpI
    have hpE : p ∈ Euc2.carrier := TOPREAL3.th8 EUCLID.two_isNatural ▸ hpTR
    obtain ⟨r, hr, hrpos, hball⟩ := (th5 EUCLID.two_isNatural hpE hsub).mp hpI
    have ⟨hpos2, hlt2⟩ := nonneg_half hr hrpos
    have hq_ball : EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 p +ᶜ r /ᶜ CARD_1.num2) ∈
        METRIC_1.Ball Euc2 p r := by
      have hb := th8 (coord1_isReal hpTR) (coord2_isReal hpTR) hr (XREAL_0.div_isReal hr two_isReal) hpos2.1 hlt2
      rwa [← EUCLID.th53 hpTR] at hb
    have hq_le := ((AXIOMS.sep_iff _ _ _).mp (hball _ hq_ball)).2
    rw [(EUCLID.th52 _ _).2] at hq_le
    exact ⟨hpTR, lt_of_lt_of_le (coord2_isReal hpTR)
      (XREAL_0.add_isReal (coord2_isReal hpTR) (XREAL_0.div_isReal hr two_isReal)) hc
      (XREAL_1.th29 (XREAL_0.div_isReal hr two_isReal) (coord2_isReal hpTR) hpos2) hq_le⟩
  · rintro ⟨hpTR, hlt⟩
    have hpE : p ∈ Euc2.carrier := TOPREAL3.th8 EUCLID.two_isNatural ▸ hpTR
    refine (th5 EUCLID.two_isNatural hpE hsub).mpr ⟨c -ᶜ EUCLID.coord2 p,
      XREAL_0.sub_isReal hc (coord2_isReal hpTR),
      XREAL_1.th50 (coord2_isReal hpTR) hc hlt, ?_⟩
    intro q hqB
    have hqE := METRIC_1.Ball_sub Euc2 p _ q hqB
    have hqTR : q ∈ TR2.carrier := (TOPREAL3.th8 EUCLID.two_isNatural).symm ▸ hqE
    have hdist := ((METRIC_1.th11 (mem_to_isElement hpE) (mem_to_isElement hqE)).mp hqB).2
    have hdiff := lt_of_le_of_lt (XREAL_0.sub_isReal (coord2_isReal hqTR) (coord2_isReal hpTR))
      (METRIC_1.dist_isReal (mem_to_isElement hpE) (mem_to_isElement hqE))
      (XREAL_0.sub_isReal hc (coord2_isReal hpTR))
      (dist_ge_coord2_sub hpTR hqTR).1 hdist
    have hqlt := (XREAL_1.th6 (XREAL_0.sub_isReal (coord2_isReal hqTR) (coord2_isReal hpTR))
      (XREAL_0.sub_isReal hc (coord2_isReal hpTR)) (coord2_isReal hpTR)).mp hdiff.1
    rw [← XCMPLX_1.th27 (realC (coord2_isReal hqTR)) (realC (coord2_isReal hpTR)),
        ← XCMPLX_1.th27 (realC hc) (realC (coord2_isReal hpTR))] at hqlt
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hqTR, hqlt⟩

private theorem int_halfspace_y_ge {c : TarskiSet.{u}} (hc : XREAL_0.isReal c) :
    TOPS_1.Int TR2_top (AXIOMS.sep TR2.carrier (fun p => c ≤ᵉ EUCLID.coord2 p)) =
    AXIOMS.sep TR2.carrier (fun p => c <ᵉ EUCLID.coord2 p) := by
  have hsub : AXIOMS.sep TR2.carrier (fun p => c ≤ᵉ EUCLID.coord2 p) ⊆ TR2.carrier :=
    fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1
  apply TARSKI.extensionality; intro p
  rw [AXIOMS.sep_iff]
  constructor
  · intro hpI
    have hpTR := TOPS_1.Int_isSubset TR2_top _ p hpI
    have hpE : p ∈ Euc2.carrier := TOPREAL3.th8 EUCLID.two_isNatural ▸ hpTR
    obtain ⟨r, hr, hrpos, hball⟩ := (th5 EUCLID.two_isNatural hpE hsub).mp hpI
    have ⟨hpos2, hlt2⟩ := nonneg_half hr hrpos
    have hq_ball : EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 p -ᶜ r /ᶜ CARD_1.num2) ∈
        METRIC_1.Ball Euc2 p r := by
      have hb := th10 (coord1_isReal hpTR) (coord2_isReal hpTR) hr (XREAL_0.div_isReal hr two_isReal) hpos2.1 hlt2
      rwa [← EUCLID.th53 hpTR] at hb
    have hq_ge := ((AXIOMS.sep_iff _ _ _).mp (hball _ hq_ball)).2
    rw [(EUCLID.th52 _ _).2] at hq_ge
    exact ⟨hpTR, lt_of_le_of_lt hc (XREAL_0.sub_isReal (coord2_isReal hpTR) (XREAL_0.div_isReal hr two_isReal))
      (coord2_isReal hpTR) hq_ge
      (XREAL_1.th44 (XREAL_0.div_isReal hr two_isReal) (coord2_isReal hpTR) hpos2)⟩
  · rintro ⟨hpTR, hlt⟩
    have hpE : p ∈ Euc2.carrier := TOPREAL3.th8 EUCLID.two_isNatural ▸ hpTR
    refine (th5 EUCLID.two_isNatural hpE hsub).mpr ⟨EUCLID.coord2 p -ᶜ c,
      XREAL_0.sub_isReal (coord2_isReal hpTR) hc,
      XREAL_1.th50 hc (coord2_isReal hpTR) hlt, ?_⟩
    intro q hqB
    have hqE := METRIC_1.Ball_sub Euc2 p _ q hqB
    have hqTR : q ∈ TR2.carrier := (TOPREAL3.th8 EUCLID.two_isNatural).symm ▸ hqE
    have hdist := ((METRIC_1.th11 (mem_to_isElement hpE) (mem_to_isElement hqE)).mp hqB).2
    have hdiff := lt_of_le_of_lt (XREAL_0.sub_isReal (coord2_isReal hpTR) (coord2_isReal hqTR))
      (METRIC_1.dist_isReal (mem_to_isElement hpE) (mem_to_isElement hqE))
      (XREAL_0.sub_isReal (coord2_isReal hpTR) hc)
      (dist_ge_coord2_sub hpTR hqTR).2 hdist
    have h1 := (XREAL_1.th6 (XREAL_0.sub_isReal (coord2_isReal hpTR) (coord2_isReal hqTR))
      (XREAL_0.sub_isReal (coord2_isReal hpTR) hc) (coord2_isReal hqTR)).mp hdiff.1
    rw [← XCMPLX_1.th27 (realC (coord2_isReal hpTR)) (realC (coord2_isReal hqTR))] at h1
    have h2 := (XREAL_1.th6 (coord2_isReal hpTR)
      (XREAL_0.add_isReal (XREAL_0.sub_isReal (coord2_isReal hpTR) hc) (coord2_isReal hqTR))
      hc).mp h1
    have h3 : (EUCLID.coord2 p -ᶜ c +ᶜ EUCLID.coord2 q) +ᶜ c = EUCLID.coord2 p +ᶜ EUCLID.coord2 q := by
      rw [XCMPLX_0.add_comm (realC (XREAL_0.sub_isReal (coord2_isReal hpTR) hc)) (realC (coord2_isReal hqTR)),
          ← XCMPLX_1.th1 (realC (coord2_isReal hqTR)) (realC (XREAL_0.sub_isReal (coord2_isReal hpTR) hc)) (realC hc),
          ← XCMPLX_1.th27 (realC (coord2_isReal hpTR)) (realC hc),
          XCMPLX_0.add_comm (realC (coord2_isReal hqTR)) (realC (coord2_isReal hpTR))]
    rw [h3, XCMPLX_0.add_comm (realC (coord2_isReal hpTR)) (realC hc),
        XCMPLX_0.add_comm (realC (coord2_isReal hpTR)) (realC (coord2_isReal hqTR))] at h2
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hqTR, (XREAL_1.th6 hc (coord2_isReal hqTR) (coord2_isReal hpTR)).mpr h2⟩

private theorem sep_inter (D : TarskiSet.{u}) (P Q : TarskiSet.{u} → Prop) :
    AXIOMS.sep D P ∩ AXIOMS.sep D Q = AXIOMS.sep D (fun x => P x ∧ Q x) := by
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.def4, AXIOMS.sep_iff, AXIOMS.sep_iff, AXIOMS.sep_iff]
  exact ⟨fun ⟨⟨hd, hp⟩, ⟨_, hq⟩⟩ => ⟨hd, hp, hq⟩, fun ⟨hd, hp, hq⟩ => ⟨⟨hd, hp⟩, ⟨hd, hq⟩⟩⟩

/-- `GOBOARD6:12` (`Th12`): `Int v_strip(G, 0) = { p | p`1 < G*(1, 1)`1 }`. -/
theorem th12 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) :
    TOPS_1.Int TR2_top (GOBOARD5.v_strip G (∅ : TarskiSet.{u})) =
      AXIOMS.sep TR2.carrier (fun p => EUCLID.coord1 p <ᵉ EUCLID.coord1 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one)) := by
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  rw [GOBOARD5.th10 hG.1 hG.2.1 hG.2.2.1 one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w]
  exact int_halfspace_x_le (coord1_isReal (entry_mem_TR2 hG one_isNat one_isNat
    (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w))

/-- `GOBOARD6:13` (`Th13`): `Int v_strip(G, len G) = { p | G*(len G, 1)`1 < p`1 }`. -/
theorem th13 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) :
    TOPS_1.Int TR2_top (GOBOARD5.v_strip G (FINSEQ_1.len G)) =
      AXIOMS.sep TR2.carrier (fun p => EUCLID.coord1 (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) <ᵉ EUCLID.coord1 p) := by
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hlN := FINSEQ_1.len_isNatural hG.1.1.1
  rw [GOBOARD5.th9 hG.1 hG.2.1 hG.2.2.1 one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w]
  exact int_halfspace_x_ge (coord1_isReal (entry_mem_TR2 hG hlN one_isNat
    h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) (XXREAL_0.le_refl (realE one_isReal)) h1w))

/-- `GOBOARD6:14` (`Th14`): `1 ≤ i < len G → Int v_strip(G, i) = { p | G*(i, 1)`1 < p`1 < G*(i+1, 1)`1 }`. -/
theorem th14 {G i : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G) :
    TOPS_1.Int TR2_top (GOBOARD5.v_strip G i) =
      AXIOMS.sep TR2.carrier (fun p =>
        EUCLID.coord1 (MATRIX_1.entry G i FUNCT_3.one) <ᵉ EUCLID.coord1 p ∧
        EUCLID.coord1 p <ᵉ EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one)) := by
  have ⟨_, h1w⟩ := goBoard_pos hG
  have hlN := FINSEQ_1.len_isNatural hG.1.1.1
  have hi1N := NAT_1.add_isNatural hi one_isNat
  rw [GOBOARD5.th8 hG.1 hG.2.2.1 hi one_isNat h1i hil (XXREAL_0.le_refl (realE one_isReal)) h1w,
      ← sep_inter, ← TOPS_1.th17 tr2_isTopSpace,
      int_halfspace_x_ge (coord1_isReal (entry_mem_TR2 hG hi one_isNat h1i hil.1 (XXREAL_0.le_refl (realE one_isReal)) h1w)),
      int_halfspace_x_le (coord1_isReal (entry_mem_TR2 hG hi1N one_isNat (one_le_succ_nat hi) (nat_succ_le_of_lt hi hlN hil) (XXREAL_0.le_refl (realE one_isReal)) h1w)),
      sep_inter]

/-- `GOBOARD6:15` (`Th15`): `Int h_strip(G, 0) = { p | p`2 < G*(1, 1)`2 }`. -/
theorem th15 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) :
    TOPS_1.Int TR2_top (GOBOARD5.h_strip G (∅ : TarskiSet.{u})) =
      AXIOMS.sep TR2.carrier (fun p => EUCLID.coord2 p <ᵉ EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one)) := by
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  rw [GOBOARD5.th7 hG.1 hG.2.1 hG.2.2.2.1 one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l]
  exact int_halfspace_y_le (coord2_isReal (entry_mem_TR2 hG one_isNat one_isNat
    (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w))

/-- `GOBOARD6:16` (`Th16`): `Int h_strip(G, width G) = { p | G*(1, width G)`2 < p`2 }`. -/
theorem th16 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) :
    TOPS_1.Int TR2_top (GOBOARD5.h_strip G (MATRIX_1.width G)) =
      AXIOMS.sep TR2.carrier (fun p => EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) <ᵉ EUCLID.coord2 p) := by
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hwN := MATRIX_1.width_isNatural G
  rw [GOBOARD5.th6 hG.1 hG.2.1 hG.2.2.2.1 one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l]
  exact int_halfspace_y_ge (coord2_isReal (entry_mem_TR2 hG one_isNat hwN
    (XXREAL_0.le_refl (realE one_isReal)) h1l h1w (XXREAL_0.le_refl (realE (nat_isReal hwN)))))

/-- `GOBOARD6:17` (`Th17`): `1 ≤ j < width G → Int h_strip(G, j) = { p | G*(1, j)`2 < p`2 < G*(1, j+1)`2 }`. -/
theorem th17 {G j : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hj : ORDINAL1.isNatural j) (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G) :
    TOPS_1.Int TR2_top (GOBOARD5.h_strip G j) =
      AXIOMS.sep TR2.carrier (fun p =>
        EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one j) <ᵉ EUCLID.coord2 p ∧
        EUCLID.coord2 p <ᵉ EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one))) := by
  have ⟨h1l, _⟩ := goBoard_pos hG
  have hwN := MATRIX_1.width_isNatural G
  have hj1N := NAT_1.add_isNatural hj one_isNat
  rw [GOBOARD5.th5 hG.1 hG.2.2.2.1 one_isNat hj h1j hjw (XXREAL_0.le_refl (realE one_isReal)) h1l,
      ← sep_inter, ← TOPS_1.th17 tr2_isTopSpace,
      int_halfspace_y_ge (coord2_isReal (entry_mem_TR2 hG one_isNat hj (XXREAL_0.le_refl (realE one_isReal)) h1l h1j hjw.1)),
      int_halfspace_y_le (coord2_isReal (entry_mem_TR2 hG one_isNat hj1N (XXREAL_0.le_refl (realE one_isReal)) h1l (one_le_succ_nat hj) (nat_succ_le_of_lt hj hwN hjw))),
      sep_inter]

/-- `GOBOARD6:18` (`Th18`): `Int cell(G, 0, 0)`. -/
theorem th18 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) :
    TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})) =
      AXIOMS.sep TR2.carrier (fun p =>
        EUCLID.coord1 p <ᵉ EUCLID.coord1 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) ∧
        EUCLID.coord2 p <ᵉ EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one)) := by
  rw [GOBOARD5.cell, ← TOPS_1.th17 tr2_isTopSpace, th12 hG, th15 hG, sep_inter]

/-- `GOBOARD6:19` (`Th19`): `Int cell(G, 0, width G)`. -/
theorem th19 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) :
    TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) (MATRIX_1.width G)) =
      AXIOMS.sep TR2.carrier (fun p =>
        EUCLID.coord1 p <ᵉ EUCLID.coord1 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) ∧
        EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) <ᵉ EUCLID.coord2 p) := by
  rw [GOBOARD5.cell, ← TOPS_1.th17 tr2_isTopSpace, th12 hG, th16 hG, sep_inter]

/-- `GOBOARD6:20` (`Th20`): `Int cell(G, 0, j)` for `1 ≤ j < width G`. -/
theorem th20 {G j : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hj : ORDINAL1.isNatural j) (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G) :
    TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) j) =
      AXIOMS.sep TR2.carrier (fun p =>
        EUCLID.coord1 p <ᵉ EUCLID.coord1 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) ∧
        EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one j) <ᵉ EUCLID.coord2 p ∧
        EUCLID.coord2 p <ᵉ EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one))) := by
  rw [GOBOARD5.cell, ← TOPS_1.th17 tr2_isTopSpace, th12 hG, th17 hG hj h1j hjw, sep_inter]

/-- `GOBOARD6:21` (`Th21`): `Int cell(G, len G, 0)`. -/
theorem th21 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) :
    TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) (∅ : TarskiSet.{u})) =
      AXIOMS.sep TR2.carrier (fun p =>
        EUCLID.coord1 (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) <ᵉ EUCLID.coord1 p ∧
        EUCLID.coord2 p <ᵉ EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one)) := by
  rw [GOBOARD5.cell, ← TOPS_1.th17 tr2_isTopSpace, th13 hG, th15 hG, sep_inter]

/-- `GOBOARD6:22` (`Th22`): `Int cell(G, len G, width G)`. -/
theorem th22 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) :
    TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) (MATRIX_1.width G)) =
      AXIOMS.sep TR2.carrier (fun p =>
        EUCLID.coord1 (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) <ᵉ EUCLID.coord1 p ∧
        EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) <ᵉ EUCLID.coord2 p) := by
  rw [GOBOARD5.cell, ← TOPS_1.th17 tr2_isTopSpace, th13 hG, th16 hG, sep_inter]

/-- `GOBOARD6:23` (`Th23`): `Int cell(G, len G, j)` for `1 ≤ j < width G`. -/
theorem th23 {G j : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hj : ORDINAL1.isNatural j) (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G) :
    TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) j) =
      AXIOMS.sep TR2.carrier (fun p =>
        EUCLID.coord1 (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) <ᵉ EUCLID.coord1 p ∧
        EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one j) <ᵉ EUCLID.coord2 p ∧
        EUCLID.coord2 p <ᵉ EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one))) := by
  rw [GOBOARD5.cell, ← TOPS_1.th17 tr2_isTopSpace, th13 hG, th17 hG hj h1j hjw, sep_inter]

/-- `GOBOARD6:24` (`Th24`): `Int cell(G, i, 0)` for `1 ≤ i < len G`. -/
theorem th24 {G i : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G) :
    TOPS_1.Int TR2_top (GOBOARD5.cell G i (∅ : TarskiSet.{u})) =
      AXIOMS.sep TR2.carrier (fun p =>
        (EUCLID.coord1 (MATRIX_1.entry G i FUNCT_3.one) <ᵉ EUCLID.coord1 p ∧
         EUCLID.coord1 p <ᵉ EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one)) ∧
        EUCLID.coord2 p <ᵉ EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one)) := by
  rw [GOBOARD5.cell, ← TOPS_1.th17 tr2_isTopSpace, th14 hG hi h1i hil, th15 hG, sep_inter]

/-- `GOBOARD6:25` (`Th25`): `Int cell(G, i, width G)` for `1 ≤ i < len G`. -/
theorem th25 {G i : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G) :
    TOPS_1.Int TR2_top (GOBOARD5.cell G i (MATRIX_1.width G)) =
      AXIOMS.sep TR2.carrier (fun p =>
        (EUCLID.coord1 (MATRIX_1.entry G i FUNCT_3.one) <ᵉ EUCLID.coord1 p ∧
         EUCLID.coord1 p <ᵉ EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one)) ∧
        EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) <ᵉ EUCLID.coord2 p) := by
  rw [GOBOARD5.cell, ← TOPS_1.th17 tr2_isTopSpace, th14 hG hi h1i hil, th16 hG, sep_inter]

/-- `GOBOARD6:26` (`Th26`): `Int cell(G, i, j)` for `1 ≤ i < len G`, `1 ≤ j < width G`. -/
theorem th26 {G i j : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G) :
    TOPS_1.Int TR2_top (GOBOARD5.cell G i j) =
      AXIOMS.sep TR2.carrier (fun p =>
        (EUCLID.coord1 (MATRIX_1.entry G i FUNCT_3.one) <ᵉ EUCLID.coord1 p ∧
         EUCLID.coord1 p <ᵉ EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one)) ∧
        (EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one j) <ᵉ EUCLID.coord2 p ∧
         EUCLID.coord2 p <ᵉ EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)))) := by
  rw [GOBOARD5.cell, ← TOPS_1.th17 tr2_isTopSpace, th14 hG hi h1i hil, th17 hG hj h1j hjw, sep_inter]

/-- `GOBOARD6:27` (`Th27`): `1 ≤ j ≤ width G ∧ p ∈ Int h_strip(G, j) → G*(1, j)`2 < p`2`. -/
theorem th27 {G j p : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hj : ORDINAL1.isNatural j) (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j ≤ᵉ MATRIX_1.width G)
    (hp : p ∈ TOPS_1.Int TR2_top (GOBOARD5.h_strip G j)) :
    EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one j) <ᵉ EUCLID.coord2 p := by
  by_cases hjeq : j = MATRIX_1.width G
  · subst hjeq; rw [th16 hG] at hp; exact ((AXIOMS.sep_iff _ _ _).mp hp).2
  · rw [th17 hG hj h1j ⟨hjw, hjeq⟩] at hp; exact ((AXIOMS.sep_iff _ _ _).mp hp).2.1

/-- `GOBOARD6:28` (`Th28`): `j < width G ∧ p ∈ Int h_strip(G, j) → p`2 < G*(1, j+1)`2`. -/
theorem th28 {G j p : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hj : ORDINAL1.isNatural j) (hjw : j <ᵉ MATRIX_1.width G)
    (hp : p ∈ TOPS_1.Int TR2_top (GOBOARD5.h_strip G j)) :
    EUCLID.coord2 p <ᵉ EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)) := by
  by_cases hj0 : j = (∅ : TarskiSet.{u})
  · subst hj0; rw [th15 hG] at hp; rw [zero_add_c one_isReal]; exact ((AXIOMS.sep_iff _ _ _).mp hp).2
  · rw [th17 hG hj (one_le_of_pos_nat hj hj0) hjw] at hp; exact ((AXIOMS.sep_iff _ _ _).mp hp).2.2

/-- `GOBOARD6:29` (`Th29`): `1 ≤ i ≤ len G ∧ p ∈ Int v_strip(G, i) → G*(i, 1)`1 < p`1`. -/
theorem th29 {G i p : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i ≤ᵉ FINSEQ_1.len G)
    (hp : p ∈ TOPS_1.Int TR2_top (GOBOARD5.v_strip G i)) :
    EUCLID.coord1 (MATRIX_1.entry G i FUNCT_3.one) <ᵉ EUCLID.coord1 p := by
  by_cases hieq : i = FINSEQ_1.len G
  · subst hieq; rw [th13 hG] at hp; exact ((AXIOMS.sep_iff _ _ _).mp hp).2
  · rw [th14 hG hi h1i ⟨hil, hieq⟩] at hp; exact ((AXIOMS.sep_iff _ _ _).mp hp).2.1

/-- `GOBOARD6:30` (`Th30`): `i < len G ∧ p ∈ Int v_strip(G, i) → p`1 < G*(i+1, 1)`1`. -/
theorem th30 {G i p : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (hil : i <ᵉ FINSEQ_1.len G)
    (hp : p ∈ TOPS_1.Int TR2_top (GOBOARD5.v_strip G i)) :
    EUCLID.coord1 p <ᵉ EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one) := by
  by_cases hi0 : i = (∅ : TarskiSet.{u})
  · subst hi0; rw [th12 hG] at hp; rw [zero_add_c one_isReal]; exact ((AXIOMS.sep_iff _ _ _).mp hp).2
  · rw [th14 hG hi (one_le_of_pos_nat hi hi0) hil] at hp; exact ((AXIOMS.sep_iff _ _ _).mp hp).2.2

/-! ## Section 3: Cell Center Points (`Th31`–`Th39`) and Center-to-Boundary Segments (`Th40`–`Th63`) -/

noncomputable abbrev half : TarskiSet.{u} := FUNCT_3.one /ᶜ CARD_1.num2

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ CARD_1.num2 :=
  lt_of_lt_of_le zero_isReal one_isReal two_isReal zero_lt_one (by
    have h := NAT_1.th38 one_isNat
    have h2 : (CARD_1.num2 : TarskiSet.{u}) = ORDINAL1.succ FUNCT_3.one := by rw [one_eq_num1]; rfl
    rw [h2, h]
    have h1 := (XREAL_1.th6 zero_isReal one_isReal one_isReal).mp zero_lt_one.1
    rwa [zero_add_c one_isReal] at h1)

private theorem one_add_one : (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one = CARD_1.num2 := by
  have h := NAT_1.th38 one_isNat
  have h2 : (CARD_1.num2 : TarskiSet.{u}) = ORDINAL1.succ FUNCT_3.one := by rw [one_eq_num1]; rfl
  rw [h2, h]

private theorem mul_one_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ FUNCT_3.one = a := by
  by_cases ha0 : a = (∅ : TarskiSet.{u})
  · subst ha0
    have hm := XCMPLX_1.th8 (realC one_isReal) (realC zero_isReal) (realC zero_isReal)
    rw [add_zero_c zero_isReal] at hm
    have hz := XCMPLX_1.th2 (realC (XREAL_0.mul_isReal one_isReal zero_isReal)) (realC zero_isReal)
      (realC (XREAL_0.mul_isReal one_isReal zero_isReal))
      (by rw [zero_add_c (XREAL_0.mul_isReal one_isReal zero_isReal)]; exact hm.symm)
    rw [XCMPLX_0.mul_comm (realC zero_isReal) (realC one_isReal)]; exact hz
  · have hdiv : (a *ᶜ FUNCT_3.one) /ᶜ a = FUNCT_3.one := by
      rw [XCMPLX_0.mul_comm (realC ha) (realC one_isReal)]
      exact (XCMPLX_1.th89 (realC one_isReal) (realC ha) ha0).symm
    exact XCMPLX_1.th58 (realC (XREAL_0.mul_isReal ha one_isReal)) (realC ha) hdiv

private theorem one_mul_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_comm (realC one_isReal) (realC ha)]; exact mul_one_c ha

private theorem zero_mul_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) *ᶜ a = (∅ : TarskiSet.{u}) := by
  have hm := XCMPLX_1.th8 (realC ha) (realC zero_isReal) (realC zero_isReal)
  rw [add_zero_c zero_isReal] at hm
  have hz := XCMPLX_1.th2 (realC (XREAL_0.mul_isReal ha zero_isReal)) (realC zero_isReal)
    (realC (XREAL_0.mul_isReal ha zero_isReal))
    (by rw [zero_add_c (XREAL_0.mul_isReal ha zero_isReal)]; exact hm.symm)
  rw [XCMPLX_0.mul_comm (realC zero_isReal) (realC ha)]; exact hz

private theorem half_isReal : XREAL_0.isReal (half : TarskiSet.{u}) :=
  XREAL_0.div_isReal one_isReal two_isReal

private theorem half_pos : (∅ : TarskiSet.{u}) <ᵉ (half : TarskiSet.{u}) :=
  XREAL_1.th139 one_isReal two_isReal zero_lt_one zero_lt_two

/-- `GOBOARD6:Lm7`: `1/2 + 1/2 = 1`. -/
theorem lm7 : (half : TarskiSet.{u}) +ᶜ half = FUNCT_3.one := by
  unfold half
  rw [XCMPLX_1.th62 (realC one_isReal) (realC one_isReal) (realC two_isReal), one_add_one]
  exact XCMPLX_1.th60 (realC two_isReal) zero_lt_two.2.symm

private theorem half_mul_two_same {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    half *ᶜ (a +ᶜ a) = a := by
  rw [XCMPLX_1.th8 (realC half_isReal) (realC ha) (realC ha),
      XCMPLX_0.mul_comm (realC half_isReal) (realC ha),
      ← XCMPLX_1.th8 (realC ha) (realC half_isReal) (realC half_isReal),
      lm7, mul_one_c ha]

private theorem half_mid_between {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hlt : a <ᵉ b) :
    a <ᵉ half *ᶜ (a +ᶜ b) ∧ half *ᶜ (a +ᶜ b) <ᵉ b := by
  have h1 : a +ᶜ a <ᵉ a +ᶜ b := by
    have h := XREAL_1.th6 (ha) (hb) (ha)
    refine ⟨?_, fun heq => hlt.2 (XCMPLX_1.th2 (realC ha) (realC hb) (realC ha) (by
      rw [XCMPLX_0.add_comm (realC ha) (realC ha), XCMPLX_0.add_comm (realC hb) (realC ha)]; exact heq))⟩
    have hle := h.mp hlt.1
    rwa [XCMPLX_0.add_comm (realC ha) (realC ha), XCMPLX_0.add_comm (realC hb) (realC ha)] at hle
  have h2 : a +ᶜ b <ᵉ b +ᶜ b := by
    refine ⟨(XREAL_1.th6 ha hb hb).mp hlt.1, fun heq => hlt.2 (XCMPLX_1.th2 (realC ha) (realC hb) (realC hb) heq)⟩
  have hm1 := XREAL_1.th68 (XREAL_0.add_isReal ha ha) (XREAL_0.add_isReal ha hb) half_isReal half_pos h1
  have hm2 := XREAL_1.th68 (XREAL_0.add_isReal ha hb) (XREAL_0.add_isReal hb hb) half_isReal half_pos h2
  rw [XCMPLX_0.mul_comm (realC (XREAL_0.add_isReal ha ha)) (realC half_isReal),
      XCMPLX_0.mul_comm (realC (XREAL_0.add_isReal ha hb)) (realC half_isReal),
      half_mul_two_same ha] at hm1
  rw [XCMPLX_0.mul_comm (realC (XREAL_0.add_isReal ha hb)) (realC half_isReal),
      XCMPLX_0.mul_comm (realC (XREAL_0.add_isReal hb hb)) (realC half_isReal),
      half_mul_two_same hb] at hm2
  exact ⟨hm1, hm2⟩

private theorem vadd_mem {p q : TarskiSet.{u}} (hp : p ∈ TR2.carrier) (hq : q ∈ TR2.carrier) :
    vadd p q ∈ TR2.carrier := by
  rw [vadd, EUCLID.th55 hp hq]
  exact EUCLID.point2_mem_TOP_REAL_2 (XREAL_0.add_isReal (coord1_isReal hp) (coord1_isReal hq))
    (XREAL_0.add_isReal (coord2_isReal hp) (coord2_isReal hq))

private theorem vsub_mem {p q : TarskiSet.{u}} (hp : p ∈ TR2.carrier) (hq : q ∈ TR2.carrier) :
    vsub p q ∈ TR2.carrier := by
  rw [vsub, EUCLID.th61 hp hq]
  exact EUCLID.point2_mem_TOP_REAL_2 (XREAL_0.sub_isReal (coord1_isReal hp) (coord1_isReal hq))
    (XREAL_0.sub_isReal (coord2_isReal hp) (coord2_isReal hq))

private theorem vsmul_mem {r p : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hp : p ∈ TR2.carrier) :
    vsmul r p ∈ TR2.carrier := by
  rw [vsmul, EUCLID.th57 hr hp]
  exact EUCLID.point2_mem_TOP_REAL_2 (XREAL_0.mul_isReal hr (coord1_isReal hp))
    (XREAL_0.mul_isReal hr (coord2_isReal hp))

private theorem le_succ_nat {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    i ≤ᵉ i +ᶜ FUNCT_3.one := by
  have h := (XREAL_1.th6 zero_isReal one_isReal (nat_isReal hi)).mp zero_lt_one.1
  rwa [zero_add_c (nat_isReal hi), XCMPLX_0.add_comm (realC one_isReal) (realC (nat_isReal hi))] at h

private theorem lt_succ_nat {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) :
    i <ᵉ i +ᶜ FUNCT_3.one := by
  refine ⟨le_succ_nat hi, fun heq => ?_⟩
  have h1 : i +ᶜ (∅ : TarskiSet.{u}) = i +ᶜ FUNCT_3.one := by
    rw [add_zero_c (nat_isReal hi)]; exact heq
  exact zero_lt_one.2 (XCMPLX_1.th2 (realC zero_isReal) (realC one_isReal) (realC (nat_isReal hi))
    (by rw [XCMPLX_0.add_comm (realC zero_isReal) (realC (nat_isReal hi)),
            XCMPLX_0.add_comm (realC one_isReal) (realC (nat_isReal hi))]; exact h1))

private theorem nat_lt_of_succ_le {i j : TarskiSet.{u}}
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hle : i +ᶜ FUNCT_3.one ≤ᵉ j) : i <ᵉ j :=
  lt_of_lt_of_le (nat_isReal hi) (nat_isReal (NAT_1.add_isNatural hi one_isNat))
    (nat_isReal hj) (lt_succ_nat hi) hle

private theorem convex_lt_of_lt_le {r a b c : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hr0 : (∅ : TarskiSet.{u}) ≤ᵉ r) (hr1 : r <ᵉ FUNCT_3.one)
    (hac : a <ᵉ c) (hbc : b ≤ᵉ c) :
    (FUNCT_3.one -ᶜ r) *ᶜ a +ᶜ r *ᶜ b <ᵉ c := by
  have h1r := XREAL_0.sub_isReal one_isReal hr
  have h1r_pos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one -ᶜ r := XREAL_1.th50 hr one_isReal hr1
  have hm1 : (FUNCT_3.one -ᶜ r) *ᶜ a <ᵉ (FUNCT_3.one -ᶜ r) *ᶜ c := by
    have h := XREAL_1.th68 ha hc h1r h1r_pos hac
    rwa [XCMPLX_0.mul_comm (realC ha) (realC h1r), XCMPLX_0.mul_comm (realC hc) (realC h1r)] at h
  have hm2 : r *ᶜ b ≤ᵉ r *ᶜ c := by
    have h := XREAL_1.th64 hb hc hr hbc hr0
    rwa [XCMPLX_0.mul_comm (realC hb) (realC hr), XCMPLX_0.mul_comm (realC hc) (realC hr)] at h
  have hsum : (FUNCT_3.one -ᶜ r) *ᶜ c +ᶜ r *ᶜ c = c := by
    rw [XCMPLX_0.mul_comm (realC h1r) (realC hc), XCMPLX_0.mul_comm (realC hr) (realC hc),
        ← XCMPLX_1.th8 (realC hc) (realC h1r) (realC hr),
        ← XCMPLX_1.th27 (realC one_isReal) (realC hr), mul_one_c hc]
  have hadd := XREAL_1.th8 (XREAL_0.mul_isReal h1r ha) (XREAL_0.mul_isReal h1r hc)
    (XREAL_0.mul_isReal hr hb) (XREAL_0.mul_isReal hr hc) hm1 hm2
  rwa [hsum] at hadd

private theorem convex_gt_of_gt_ge {r a b c : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hr0 : (∅ : TarskiSet.{u}) ≤ᵉ r) (hr1 : r <ᵉ FUNCT_3.one)
    (hca : c <ᵉ a) (hcb : c ≤ᵉ b) :
    c <ᵉ (FUNCT_3.one -ᶜ r) *ᶜ a +ᶜ r *ᶜ b := by
  have h1r := XREAL_0.sub_isReal one_isReal hr
  have h1r_pos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one -ᶜ r := XREAL_1.th50 hr one_isReal hr1
  have hm1 : (FUNCT_3.one -ᶜ r) *ᶜ c <ᵉ (FUNCT_3.one -ᶜ r) *ᶜ a := by
    have h := XREAL_1.th68 hc ha h1r h1r_pos hca
    rwa [XCMPLX_0.mul_comm (realC hc) (realC h1r), XCMPLX_0.mul_comm (realC ha) (realC h1r)] at h
  have hm2 : r *ᶜ c ≤ᵉ r *ᶜ b := by
    have h := XREAL_1.th64 hc hb hr hcb hr0
    rwa [XCMPLX_0.mul_comm (realC hc) (realC hr), XCMPLX_0.mul_comm (realC hb) (realC hr)] at h
  have hsum : (FUNCT_3.one -ᶜ r) *ᶜ c +ᶜ r *ᶜ c = c := by
    rw [XCMPLX_0.mul_comm (realC h1r) (realC hc), XCMPLX_0.mul_comm (realC hr) (realC hc),
        ← XCMPLX_1.th8 (realC hc) (realC h1r) (realC hr),
        ← XCMPLX_1.th27 (realC one_isReal) (realC hr), mul_one_c hc]
  have hadd := XREAL_1.th8 (XREAL_0.mul_isReal h1r hc) (XREAL_0.mul_isReal h1r ha)
    (XREAL_0.mul_isReal hr hc) (XREAL_0.mul_isReal hr hb) hm1 hm2
  rwa [hsum] at hadd

private theorem lseg2_mem_coords {p q z : TarskiSet.{u}}
    (hp : p ∈ TR2.carrier) (hq : q ∈ TR2.carrier)
    (hz : z ∈ TOPREAL1.LSeg2 p q) (hne : z ≠ q) :
    ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) ≤ᵉ r ∧ r <ᵉ FUNCT_3.one ∧
      EUCLID.coord1 z = (FUNCT_3.one -ᶜ r) *ᶜ EUCLID.coord1 p +ᶜ r *ᶜ EUCLID.coord1 q ∧
      EUCLID.coord2 z = (FUNCT_3.one -ᶜ r) *ᶜ EUCLID.coord2 p +ᶜ r *ᶜ EUCLID.coord2 q := by
  have hneC : TR2.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty p (h ▸ hp)
  obtain ⟨r, hr, h0, h1, rfl⟩ := (RLTOPSP1.LSeg_mem hneC hp hq).mp hz
  have hrlt : r <ᵉ FUNCT_3.one := by
    refine ⟨h1, fun heq => hne ?_⟩
    subst heq
    rw [XCMPLX_1.th14 (realC one_isReal)]
    have h1 := lm1 (vsmul_mem zero_isReal hp) (vsmul_mem one_isReal hq)
    have hz0 := lm3 zero_isReal hp
    have hz1 := lm3 one_isReal hq
    rw [hz0.1, hz1.1, zero_mul_c (coord1_isReal hp), one_mul_c (coord1_isReal hq), zero_add_c (coord1_isReal hq)] at h1
    rw [hz0.2, hz1.2, zero_mul_c (coord2_isReal hp), one_mul_c (coord2_isReal hq), zero_add_c (coord2_isReal hq)] at h1
    have hmem := vadd_mem (vsmul_mem zero_isReal hp) (vsmul_mem one_isReal hq)
    change vadd (vsmul ∅ p) (vsmul FUNCT_3.one q) = q
    rw [EUCLID.th53 hmem, h1.1, h1.2, ← EUCLID.th53 hq]
  have h1r := XREAL_0.sub_isReal one_isReal hr
  have hc := lm1 (vsmul_mem h1r hp) (vsmul_mem hr hq)
  rw [(lm3 h1r hp).1, (lm3 hr hq).1, (lm3 h1r hp).2, (lm3 hr hq).2] at hc
  exact ⟨r, hr, h0, hrlt, hc.1, hc.2⟩

private theorem lseg2_sub_int_union_right {p q U : TarskiSet.{u}}
    (_hp : p ∈ TR2.carrier) (_hq : q ∈ TR2.carrier)
    (hstep : ∀ z, z ∈ TR2.carrier → z ∈ TOPREAL1.LSeg2 p q → z ≠ q → z ∈ U) :
    TOPREAL1.LSeg2 p q ⊆ U ∪ TARSKI.singleton q := by
  intro z hz
  by_cases hzq : z = q
  · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr hzq))
  · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (hstep z (RLTOPSP1.LSeg_sub _ p q z hz) hz hzq))

/-- `GOBOARD6:31` (`Th31`): `1/2 * (G*(i,j) + G*(i+1,j+1)) ∈ Int cell(G, i, j)`. -/
theorem th31 {G i j : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hi1l : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len G)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hj1w : j +ᶜ FUNCT_3.one ≤ᵉ MATRIX_1.width G) :
    vsmul half (vadd (MATRIX_1.entry G i j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one))) ∈
      TOPS_1.Int TR2_top (GOBOARD5.cell G i j) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hj1N := NAT_1.add_isNatural hj one_isNat
  have hil := nat_lt_of_succ_le hi (FINSEQ_1.len_isNatural hG.1.1.1) hi1l
  have hjw := nat_lt_of_succ_le hj (MATRIX_1.width_isNatural G) hj1w
  have h1i1 := one_le_succ_nat hi; have h1j1 := one_le_succ_nat hj
  have hp0 := entry_mem_TR2 hG hi hj h1i hil.1 h1j hjw.1
  have hp1 := entry_mem_TR2 hG hi1N hj1N h1i1 hi1l h1j1 hj1w
  have hmem := vsmul_mem half_isReal (vadd_mem hp0 hp1)
  have hc1 : EUCLID.coord1 (vsmul half (vadd (MATRIX_1.entry G i j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)))) =
      half *ᶜ (EUCLID.coord1 (MATRIX_1.entry G i FUNCT_3.one) +ᶜ EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one)) := by
    rw [(lm3 half_isReal (vadd_mem hp0 hp1)).1, (lm1 hp0 hp1).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi hj h1j hjw.1 h1i hil.1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi1N hj1N h1j1 hj1w h1i1 hi1l]
  have hc2 : EUCLID.coord2 (vsmul half (vadd (MATRIX_1.entry G i j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)))) =
      half *ᶜ (EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one j) +ᶜ EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one))) := by
    rw [(lm3 half_isReal (vadd_mem hp0 hp1)).2, (lm1 hp0 hp1).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi hj h1j hjw.1 h1i hil.1,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N hj1N h1j1 hj1w h1i1 hi1l]
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hxlt := GOBOARD5.th3 hG.1 hG.2.2.2.2.2 hi hi1N one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1i (lt_succ_nat hi) hi1l
  have hylt := GOBOARD5.th4 hG.1 hG.2.2.2.2.1 one_isNat hj hj1N h1j (lt_succ_nat hj) hj1w (XXREAL_0.le_refl (realE one_isReal)) h1l
  rw [th26 hG hi hj h1i hil h1j hjw]
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hmem, ?_, ?_⟩
  · rw [hc1]; exact half_mid_between
      (coord1_isReal (entry_mem_TR2 hG hi one_isNat h1i hil.1 (XXREAL_0.le_refl (realE one_isReal)) h1w))
      (coord1_isReal (entry_mem_TR2 hG hi1N one_isNat h1i1 hi1l (XXREAL_0.le_refl (realE one_isReal)) h1w)) hxlt
  · rw [hc2]; exact half_mid_between
      (coord2_isReal (entry_mem_TR2 hG one_isNat hj (XXREAL_0.le_refl (realE one_isReal)) h1l h1j hjw.1))
      (coord2_isReal (entry_mem_TR2 hG one_isNat hj1N (XXREAL_0.le_refl (realE one_isReal)) h1l h1j1 hj1w)) hylt

/-- `GOBOARD6:32` (`Th32`): `1/2 * (G*(i, width G) + G*(i+1, width G)) + |[0, 1]| ∈ Int cell(G, i, width G)`. -/
theorem th32 {G i : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i)
    (hi1l : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len G) :
    vadd (vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G))
        (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G))))
      (EUCLID.point2 ∅ FUNCT_3.one) ∈
      TOPS_1.Int TR2_top (GOBOARD5.cell G i (MATRIX_1.width G)) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hwN := MATRIX_1.width_isNatural G
  have hil := nat_lt_of_succ_le hi (FINSEQ_1.len_isNatural hG.1.1.1) hi1l
  have h1i1 := one_le_succ_nat hi
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hp0 := entry_mem_TR2 hG hi hwN h1i hil.1 h1w (XXREAL_0.le_refl (realE (nat_isReal hwN)))
  have hp1 := entry_mem_TR2 hG hi1N hwN h1i1 hi1l h1w (XXREAL_0.le_refl (realE (nat_isReal hwN)))
  have h01 := EUCLID.point2_mem_TOP_REAL_2 zero_isReal one_isReal
  have hm := vsmul_mem half_isReal (vadd_mem hp0 hp1)
  have hmem := vadd_mem hm h01
  have hc1 : EUCLID.coord1 (vadd (vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)))) (EUCLID.point2 ∅ FUNCT_3.one)) =
      half *ᶜ (EUCLID.coord1 (MATRIX_1.entry G i FUNCT_3.one) +ᶜ EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one)) := by
    rw [(lm1 hm h01).1, (EUCLID.th52 ∅ FUNCT_3.one).1, add_zero_c (coord1_isReal hm),
        (lm3 half_isReal (vadd_mem hp0 hp1)).1, (lm1 hp0 hp1).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1i hil.1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi1N hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1i1 hi1l]
  have hc2 : EUCLID.coord2 (vadd (vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)))) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) +ᶜ FUNCT_3.one := by
    rw [(lm1 hm h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2, (lm3 half_isReal (vadd_mem hp0 hp1)).2, (lm1 hp0 hp1).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1i hil.1,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1i1 hi1l,
        half_mul_two_same (coord2_isReal (entry_mem_TR2 hG one_isNat hwN (XXREAL_0.le_refl (realE one_isReal)) h1l h1w (XXREAL_0.le_refl (realE (nat_isReal hwN)))))]
  have hxlt := GOBOARD5.th3 hG.1 hG.2.2.2.2.2 hi hi1N one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1i (lt_succ_nat hi) hi1l
  rw [th25 hG hi h1i hil]
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hmem, ?_, ?_⟩
  · rw [hc1]; exact half_mid_between
      (coord1_isReal (entry_mem_TR2 hG hi one_isNat h1i hil.1 (XXREAL_0.le_refl (realE one_isReal)) h1w))
      (coord1_isReal (entry_mem_TR2 hG hi1N one_isNat h1i1 hi1l (XXREAL_0.le_refl (realE one_isReal)) h1w)) hxlt
  · rw [hc2]; exact XREAL_1.th29 one_isReal
      (coord2_isReal (entry_mem_TR2 hG one_isNat hwN (XXREAL_0.le_refl (realE one_isReal)) h1l h1w (XXREAL_0.le_refl (realE (nat_isReal hwN)))))
      zero_lt_one

/-- `GOBOARD6:33` (`Th33`): `1/2 * (G*(i, 1) + G*(i+1, 1)) - |[0, 1]| ∈ Int cell(G, i, 0)`. -/
theorem th33 {G i : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i)
    (hi1l : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len G) :
    vsub (vsmul half (vadd (MATRIX_1.entry G i FUNCT_3.one)
        (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one)))
      (EUCLID.point2 ∅ FUNCT_3.one) ∈
      TOPS_1.Int TR2_top (GOBOARD5.cell G i (∅ : TarskiSet.{u})) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hil := nat_lt_of_succ_le hi (FINSEQ_1.len_isNatural hG.1.1.1) hi1l
  have h1i1 := one_le_succ_nat hi
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hp0 := entry_mem_TR2 hG hi one_isNat h1i hil.1 (XXREAL_0.le_refl (realE one_isReal)) h1w
  have hp1 := entry_mem_TR2 hG hi1N one_isNat h1i1 hi1l (XXREAL_0.le_refl (realE one_isReal)) h1w
  have h01 := EUCLID.point2_mem_TOP_REAL_2 zero_isReal one_isReal
  have hm := vsmul_mem half_isReal (vadd_mem hp0 hp1)
  have hmem := vsub_mem hm h01
  have hc1 : EUCLID.coord1 (vsub (vsmul half (vadd (MATRIX_1.entry G i FUNCT_3.one) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one))) (EUCLID.point2 ∅ FUNCT_3.one)) =
      half *ᶜ (EUCLID.coord1 (MATRIX_1.entry G i FUNCT_3.one) +ᶜ EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one)) := by
    rw [(lm2 hm h01).1, (EUCLID.th52 ∅ FUNCT_3.one).1, sub_zero_c (coord1_isReal hm),
        (lm3 half_isReal (vadd_mem hp0 hp1)).1, (lm1 hp0 hp1).1]
  have hc2 : EUCLID.coord2 (vsub (vsmul half (vadd (MATRIX_1.entry G i FUNCT_3.one) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one))) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) -ᶜ FUNCT_3.one := by
    rw [(lm2 hm h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2, (lm3 half_isReal (vadd_mem hp0 hp1)).2, (lm1 hp0 hp1).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1i hil.1,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1i1 hi1l,
        half_mul_two_same (coord2_isReal (entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w))]
  have hxlt := GOBOARD5.th3 hG.1 hG.2.2.2.2.2 hi hi1N one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1i (lt_succ_nat hi) hi1l
  rw [th24 hG hi h1i hil]
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hmem, ?_, ?_⟩
  · rw [hc1]; exact half_mid_between (coord1_isReal hp0) (coord1_isReal hp1) hxlt
  · rw [hc2]; exact XREAL_1.th44 one_isReal
      (coord2_isReal (entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w))
      zero_lt_one

/-- `GOBOARD6:34` (`Th34`): `1/2 * (G*(len G, j) + G*(len G, j+1)) + |[1, 0]| ∈ Int cell(G, len G, j)`. -/
theorem th34 {G j : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hj : ORDINAL1.isNatural j) (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j)
    (hj1w : j +ᶜ FUNCT_3.one ≤ᵉ MATRIX_1.width G) :
    vadd (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j)
        (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one))))
      (EUCLID.point2 FUNCT_3.one ∅) ∈
      TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) j) := by
  have hj1N := NAT_1.add_isNatural hj one_isNat
  have hlN := FINSEQ_1.len_isNatural hG.1.1.1
  have hjw := nat_lt_of_succ_le hj (MATRIX_1.width_isNatural G) hj1w
  have h1j1 := one_le_succ_nat hj
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hp0 := entry_mem_TR2 hG hlN hj h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) h1j hjw.1
  have hp1 := entry_mem_TR2 hG hlN hj1N h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) h1j1 hj1w
  have h10 := EUCLID.point2_mem_TOP_REAL_2 one_isReal zero_isReal
  have hm := vsmul_mem half_isReal (vadd_mem hp0 hp1)
  have hmem := vadd_mem hm h10
  have hc1 : EUCLID.coord1 (vadd (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord1 (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) +ᶜ FUNCT_3.one := by
    rw [(lm1 hm h10).1, (EUCLID.th52 FUNCT_3.one ∅).1, (lm3 half_isReal (vadd_mem hp0 hp1)).1, (lm1 hp0 hp1).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hlN hj h1j hjw.1 h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))),
        GOBOARD5.th2 hG.1 hG.2.2.1 hlN hj1N h1j1 hj1w h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))),
        half_mul_two_same (coord1_isReal (entry_mem_TR2 hG hlN one_isNat h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) (XXREAL_0.le_refl (realE one_isReal)) h1w))]
  have hc2 : EUCLID.coord2 (vadd (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅)) =
      half *ᶜ (EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one j) +ᶜ EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one))) := by
    rw [(lm1 hm h10).2, (EUCLID.th52 FUNCT_3.one ∅).2, add_zero_c (coord2_isReal hm),
        (lm3 half_isReal (vadd_mem hp0 hp1)).2, (lm1 hp0 hp1).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hlN hj h1j hjw.1 h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))),
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hlN hj1N h1j1 hj1w h1l (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
  have hylt := GOBOARD5.th4 hG.1 hG.2.2.2.2.1 one_isNat hj hj1N h1j (lt_succ_nat hj) hj1w (XXREAL_0.le_refl (realE one_isReal)) h1l
  rw [th23 hG hj h1j hjw]
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hmem, ?_, ?_⟩
  · rw [hc1]; exact XREAL_1.th29 one_isReal
      (coord1_isReal (entry_mem_TR2 hG hlN one_isNat h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) (XXREAL_0.le_refl (realE one_isReal)) h1w))
      zero_lt_one
  · rw [hc2]; exact half_mid_between
      (coord2_isReal (entry_mem_TR2 hG one_isNat hj (XXREAL_0.le_refl (realE one_isReal)) h1l h1j hjw.1))
      (coord2_isReal (entry_mem_TR2 hG one_isNat hj1N (XXREAL_0.le_refl (realE one_isReal)) h1l h1j1 hj1w)) hylt

/-- `GOBOARD6:35` (`Th35`): `1/2 * (G*(1, j) + G*(1, j+1)) - |[1, 0]| ∈ Int cell(G, 0, j)`. -/
theorem th35 {G j : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hj : ORDINAL1.isNatural j) (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j)
    (hj1w : j +ᶜ FUNCT_3.one ≤ᵉ MATRIX_1.width G) :
    vsub (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one j)
        (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one))))
      (EUCLID.point2 FUNCT_3.one ∅) ∈
      TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) j) := by
  have hj1N := NAT_1.add_isNatural hj one_isNat
  have hjw := nat_lt_of_succ_le hj (MATRIX_1.width_isNatural G) hj1w
  have h1j1 := one_le_succ_nat hj
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hp0 := entry_mem_TR2 hG one_isNat hj (XXREAL_0.le_refl (realE one_isReal)) h1l h1j hjw.1
  have hp1 := entry_mem_TR2 hG one_isNat hj1N (XXREAL_0.le_refl (realE one_isReal)) h1l h1j1 hj1w
  have h10 := EUCLID.point2_mem_TOP_REAL_2 one_isReal zero_isReal
  have hm := vsmul_mem half_isReal (vadd_mem hp0 hp1)
  have hmem := vsub_mem hm h10
  have hc1 : EUCLID.coord1 (vsub (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one j) (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord1 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) -ᶜ FUNCT_3.one := by
    rw [(lm2 hm h10).1, (EUCLID.th52 FUNCT_3.one ∅).1, (lm3 half_isReal (vadd_mem hp0 hp1)).1, (lm1 hp0 hp1).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 one_isNat hj h1j hjw.1 (XXREAL_0.le_refl (realE one_isReal)) h1l,
        GOBOARD5.th2 hG.1 hG.2.2.1 one_isNat hj1N h1j1 hj1w (XXREAL_0.le_refl (realE one_isReal)) h1l,
        half_mul_two_same (coord1_isReal (entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w))]
  have hc2 : EUCLID.coord2 (vsub (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one j) (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅)) =
      half *ᶜ (EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one j) +ᶜ EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one))) := by
    rw [(lm2 hm h10).2, (EUCLID.th52 FUNCT_3.one ∅).2, sub_zero_c (coord2_isReal hm),
        (lm3 half_isReal (vadd_mem hp0 hp1)).2, (lm1 hp0 hp1).2]
  have hylt := GOBOARD5.th4 hG.1 hG.2.2.2.2.1 one_isNat hj hj1N h1j (lt_succ_nat hj) hj1w (XXREAL_0.le_refl (realE one_isReal)) h1l
  rw [th20 hG hj h1j hjw]
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hmem, ?_, ?_⟩
  · rw [hc1]; exact XREAL_1.th44 one_isReal
      (coord1_isReal (entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w))
      zero_lt_one
  · rw [hc2]; exact half_mid_between (coord2_isReal hp0) (coord2_isReal hp1) hylt

/-- `GOBOARD6:36` (`Th36`): `G*(1, 1) - |[1, 1]| ∈ Int cell(G, 0, 0)`. -/
theorem th36 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) :
    vsub (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) (EUCLID.point2 FUNCT_3.one FUNCT_3.one) ∈
      TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})) := by
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hp := entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w
  have h11 := EUCLID.point2_mem_TOP_REAL_2 one_isReal one_isReal
  rw [th18 hG]
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨vsub_mem hp h11, ?_, ?_⟩
  · rw [(lm2 hp h11).1, (EUCLID.th52 FUNCT_3.one FUNCT_3.one).1]; exact XREAL_1.th44 one_isReal (coord1_isReal hp) zero_lt_one
  · rw [(lm2 hp h11).2, (EUCLID.th52 FUNCT_3.one FUNCT_3.one).2]; exact XREAL_1.th44 one_isReal (coord2_isReal hp) zero_lt_one

/-- `GOBOARD6:37` (`Th37`): `G*(len G, width G) + |[1, 1]| ∈ Int cell(G, len G, width G)`. -/
theorem th37 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) :
    vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) (EUCLID.point2 FUNCT_3.one FUNCT_3.one) ∈
      TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) (MATRIX_1.width G)) := by
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hlN := FINSEQ_1.len_isNatural hG.1.1.1; have hwN := MATRIX_1.width_isNatural G
  have hp := entry_mem_TR2 hG hlN hwN h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) h1w (XXREAL_0.le_refl (realE (nat_isReal hwN)))
  have h11 := EUCLID.point2_mem_TOP_REAL_2 one_isReal one_isReal
  rw [th22 hG]
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨vadd_mem hp h11, ?_, ?_⟩
  · rw [(lm1 hp h11).1, (EUCLID.th52 FUNCT_3.one FUNCT_3.one).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hlN hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1l (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
    exact XREAL_1.th29 one_isReal (coord1_isReal (entry_mem_TR2 hG hlN one_isNat h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) (XXREAL_0.le_refl (realE one_isReal)) h1w)) zero_lt_one
  · rw [(lm1 hp h11).2, (EUCLID.th52 FUNCT_3.one FUNCT_3.one).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hlN hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1l (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
    exact XREAL_1.th29 one_isReal (coord2_isReal (entry_mem_TR2 hG one_isNat hwN (XXREAL_0.le_refl (realE one_isReal)) h1l h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))))) zero_lt_one

/-- `GOBOARD6:38` (`Th38`): `G*(1, width G) + |[-1, 1]| ∈ Int cell(G, 0, width G)`. -/
theorem th38 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) :
    vadd (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) (EUCLID.point2 (XCMPLX_0.neg FUNCT_3.one) FUNCT_3.one) ∈
      TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) (MATRIX_1.width G)) := by
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hwN := MATRIX_1.width_isNatural G
  have hp := entry_mem_TR2 hG one_isNat hwN (XXREAL_0.le_refl (realE one_isReal)) h1l h1w (XXREAL_0.le_refl (realE (nat_isReal hwN)))
  have hm11 := EUCLID.point2_mem_TOP_REAL_2 (XREAL_0.neg_isReal one_isReal) one_isReal
  rw [th19 hG]
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨vadd_mem hp hm11, ?_, ?_⟩
  · rw [(lm1 hp hm11).1, (EUCLID.th52 _ _).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 one_isNat hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) (XXREAL_0.le_refl (realE one_isReal)) h1l]
    have hsub : EUCLID.coord1 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) +ᶜ XCMPLX_0.neg FUNCT_3.one =
        EUCLID.coord1 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) -ᶜ FUNCT_3.one := rfl
    rw [hsub]
    exact XREAL_1.th44 one_isReal (coord1_isReal (entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w)) zero_lt_one
  · rw [(lm1 hp hm11).2, (EUCLID.th52 _ _).2]
    exact XREAL_1.th29 one_isReal (coord2_isReal hp) zero_lt_one

/-- `GOBOARD6:39` (`Th39`): `G*(len G, 1) + |[1, -1]| ∈ Int cell(G, len G, 0)`. -/
theorem th39 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) :
    vadd (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) (EUCLID.point2 FUNCT_3.one (XCMPLX_0.neg FUNCT_3.one)) ∈
      TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) (∅ : TarskiSet.{u})) := by
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hlN := FINSEQ_1.len_isNatural hG.1.1.1
  have hp := entry_mem_TR2 hG hlN one_isNat h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) (XXREAL_0.le_refl (realE one_isReal)) h1w
  have h1m1 := EUCLID.point2_mem_TOP_REAL_2 one_isReal (XREAL_0.neg_isReal one_isReal)
  rw [th21 hG]
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨vadd_mem hp h1m1, ?_, ?_⟩
  · rw [(lm1 hp h1m1).1, (EUCLID.th52 _ _).1]
    exact XREAL_1.th29 one_isReal (coord1_isReal hp) zero_lt_one
  · rw [(lm1 hp h1m1).2, (EUCLID.th52 _ _).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hlN one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1l (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
    have hsub : EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) +ᶜ XCMPLX_0.neg FUNCT_3.one =
        EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) -ᶜ FUNCT_3.one := rfl
    rw [hsub]
    exact XREAL_1.th44 one_isReal (coord2_isReal (entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w)) zero_lt_one

/-- `GOBOARD6:40` (`Th40`): interior cell center to left-edge midpoint. -/
theorem th40 {G i j : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2
      (vsmul half (vadd (MATRIX_1.entry G i j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one))))
      (vsmul half (vadd (MATRIX_1.entry G i j) (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)))) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G i j) ∪
      TARSKI.singleton (vsmul half (vadd (MATRIX_1.entry G i j) (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)))) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat; have hj1N := NAT_1.add_isNatural hj one_isNat
  have hi1l := nat_succ_le_of_lt hi (FINSEQ_1.len_isNatural hG.1.1.1) hil
  have hj1w := nat_succ_le_of_lt hj (MATRIX_1.width_isNatural G) hjw
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hp_in := th31 hG hi hj h1i hi1l h1j hj1w
  rw [th26 hG hi hj h1i hil h1j hjw] at hp_in ⊢
  have ⟨hpTR, ⟨hpx1, hpx2⟩, ⟨hpy1, hpy2⟩⟩ := (AXIOMS.sep_iff _ _ _).mp hp_in
  have he0 := entry_mem_TR2 hG hi hj h1i hil.1 h1j hjw.1
  have he1 := entry_mem_TR2 hG hi hj1N h1i hil.1 (one_le_succ_nat hj) hj1w
  have hqTR := vsmul_mem half_isReal (vadd_mem he0 he1)
  have hqx : EUCLID.coord1 (vsmul half (vadd (MATRIX_1.entry G i j) (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)))) =
      EUCLID.coord1 (MATRIX_1.entry G i FUNCT_3.one) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).1, (lm1 he0 he1).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi hj h1j hjw.1 h1i hil.1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi hj1N (one_le_succ_nat hj) hj1w h1i hil.1,
        half_mul_two_same (coord1_isReal (entry_mem_TR2 hG hi one_isNat h1i hil.1 (XXREAL_0.le_refl (realE one_isReal)) h1w))]
  have hqy : EUCLID.coord2 (vsmul half (vadd (MATRIX_1.entry G i j) (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)))) =
      half *ᶜ (EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one j) +ᶜ EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one))) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).2, (lm1 he0 he1).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi hj h1j hjw.1 h1i hil.1,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi hj1N (one_le_succ_nat hj) hj1w h1i hil.1]
  have hxlt := GOBOARD5.th3 hG.1 hG.2.2.2.2.2 hi hi1N one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1i (lt_succ_nat hi) hi1l
  have hylt := GOBOARD5.th4 hG.1 hG.2.2.2.2.1 one_isNat hj hj1N h1j (lt_succ_nat hj) hj1w (XXREAL_0.le_refl (realE one_isReal)) h1l
  have ⟨hqy1, hqy2⟩ := half_mid_between
    (coord2_isReal (entry_mem_TR2 hG one_isNat hj (XXREAL_0.le_refl (realE one_isReal)) h1l h1j hjw.1))
    (coord2_isReal (entry_mem_TR2 hG one_isNat hj1N (XXREAL_0.le_refl (realE one_isReal)) h1l (one_le_succ_nat hj) hj1w)) hylt
  refine lseg2_sub_int_union_right hpTR hqTR fun z hzTR hz hne => ?_
  obtain ⟨r, hr, h0, h1, hzc1, hzc2⟩ := lseg2_mem_coords hpTR hqTR hz hne
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hzTR, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hzc1]; exact convex_gt_of_gt_ge hr (coord1_isReal hpTR) (coord1_isReal hqTR)
      (coord1_isReal (entry_mem_TR2 hG hi one_isNat h1i hil.1 (XXREAL_0.le_refl (realE one_isReal)) h1w))
      h0 h1 hpx1 (by rw [hqx]; exact XXREAL_0.le_refl (realE (coord1_isReal (entry_mem_TR2 hG hi one_isNat h1i hil.1 (XXREAL_0.le_refl (realE one_isReal)) h1w))))
  · rw [hzc1]; exact convex_lt_of_lt_le hr (coord1_isReal hpTR) (coord1_isReal hqTR)
      (coord1_isReal (entry_mem_TR2 hG hi1N one_isNat (one_le_succ_nat hi) hi1l (XXREAL_0.le_refl (realE one_isReal)) h1w))
      h0 h1 hpx2 (by rw [hqx]; exact hxlt.1)
  · rw [hzc2]; exact convex_gt_of_gt_ge hr (coord2_isReal hpTR) (coord2_isReal hqTR)
      (coord2_isReal (entry_mem_TR2 hG one_isNat hj (XXREAL_0.le_refl (realE one_isReal)) h1l h1j hjw.1))
      h0 h1 hpy1 (by rw [hqy]; exact hqy1.1)
  · rw [hzc2]; exact convex_lt_of_lt_le hr (coord2_isReal hpTR) (coord2_isReal hqTR)
      (coord2_isReal (entry_mem_TR2 hG one_isNat hj1N (XXREAL_0.le_refl (realE one_isReal)) h1l (one_le_succ_nat hj) hj1w))
      h0 h1 hpy2 (by rw [hqy]; exact hqy2.1)

private theorem lseg2_in_box {p q x1 x2 y1 y2 : TarskiSet.{u}}
    (hx1 : XREAL_0.isReal x1) (hx2 : XREAL_0.isReal x2)
    (hy1 : XREAL_0.isReal y1) (hy2 : XREAL_0.isReal y2)
    (hp : p ∈ AXIOMS.sep TR2.carrier (fun z => (x1 <ᵉ EUCLID.coord1 z ∧ EUCLID.coord1 z <ᵉ x2) ∧ (y1 <ᵉ EUCLID.coord2 z ∧ EUCLID.coord2 z <ᵉ y2)))
    (hqTR : q ∈ TR2.carrier)
    (hqx1 : x1 ≤ᵉ EUCLID.coord1 q) (hqx2 : EUCLID.coord1 q ≤ᵉ x2)
    (hqy1 : y1 ≤ᵉ EUCLID.coord2 q) (hqy2 : EUCLID.coord2 q ≤ᵉ y2) :
    TOPREAL1.LSeg2 p q ⊆
      AXIOMS.sep TR2.carrier (fun z => (x1 <ᵉ EUCLID.coord1 z ∧ EUCLID.coord1 z <ᵉ x2) ∧ (y1 <ᵉ EUCLID.coord2 z ∧ EUCLID.coord2 z <ᵉ y2)) ∪
      TARSKI.singleton q := by
  have ⟨hpTR, ⟨hpx1, hpx2⟩, ⟨hpy1, hpy2⟩⟩ := (AXIOMS.sep_iff _ _ _).mp hp
  refine lseg2_sub_int_union_right hpTR hqTR fun z hzTR hz hne => ?_
  obtain ⟨r, hr, h0, h1, hzc1, hzc2⟩ := lseg2_mem_coords hpTR hqTR hz hne
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hzTR, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hzc1]; exact convex_gt_of_gt_ge hr (coord1_isReal hpTR) (coord1_isReal hqTR) hx1 h0 h1 hpx1 hqx1
  · rw [hzc1]; exact convex_lt_of_lt_le hr (coord1_isReal hpTR) (coord1_isReal hqTR) hx2 h0 h1 hpx2 hqx2
  · rw [hzc2]; exact convex_gt_of_gt_ge hr (coord2_isReal hpTR) (coord2_isReal hqTR) hy1 h0 h1 hpy1 hqy1
  · rw [hzc2]; exact convex_lt_of_lt_le hr (coord2_isReal hpTR) (coord2_isReal hqTR) hy2 h0 h1 hpy2 hqy2

private theorem lseg2_in_left_strip {p q x1 y1 y2 : TarskiSet.{u}}
    (hx1 : XREAL_0.isReal x1) (hy1 : XREAL_0.isReal y1) (hy2 : XREAL_0.isReal y2)
    (hp : p ∈ AXIOMS.sep TR2.carrier (fun z => EUCLID.coord1 z <ᵉ x1 ∧ (y1 <ᵉ EUCLID.coord2 z ∧ EUCLID.coord2 z <ᵉ y2)))
    (hqTR : q ∈ TR2.carrier)
    (hqx : EUCLID.coord1 q ≤ᵉ x1) (hqy1 : y1 ≤ᵉ EUCLID.coord2 q) (hqy2 : EUCLID.coord2 q ≤ᵉ y2) :
    TOPREAL1.LSeg2 p q ⊆
      AXIOMS.sep TR2.carrier (fun z => EUCLID.coord1 z <ᵉ x1 ∧ (y1 <ᵉ EUCLID.coord2 z ∧ EUCLID.coord2 z <ᵉ y2)) ∪
      TARSKI.singleton q := by
  have ⟨hpTR, hpx, hpy1, hpy2⟩ := (AXIOMS.sep_iff _ _ _).mp hp
  refine lseg2_sub_int_union_right hpTR hqTR fun z hzTR hz hne => ?_
  obtain ⟨r, hr, h0, h1, hzc1, hzc2⟩ := lseg2_mem_coords hpTR hqTR hz hne
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hzTR, ?_, ?_, ?_⟩
  · rw [hzc1]; exact convex_lt_of_lt_le hr (coord1_isReal hpTR) (coord1_isReal hqTR) hx1 h0 h1 hpx hqx
  · rw [hzc2]; exact convex_gt_of_gt_ge hr (coord2_isReal hpTR) (coord2_isReal hqTR) hy1 h0 h1 hpy1 hqy1
  · rw [hzc2]; exact convex_lt_of_lt_le hr (coord2_isReal hpTR) (coord2_isReal hqTR) hy2 h0 h1 hpy2 hqy2

private theorem lseg2_in_right_strip {p q x1 y1 y2 : TarskiSet.{u}}
    (hx1 : XREAL_0.isReal x1) (hy1 : XREAL_0.isReal y1) (hy2 : XREAL_0.isReal y2)
    (hp : p ∈ AXIOMS.sep TR2.carrier (fun z => x1 <ᵉ EUCLID.coord1 z ∧ (y1 <ᵉ EUCLID.coord2 z ∧ EUCLID.coord2 z <ᵉ y2)))
    (hqTR : q ∈ TR2.carrier)
    (hqx : x1 ≤ᵉ EUCLID.coord1 q) (hqy1 : y1 ≤ᵉ EUCLID.coord2 q) (hqy2 : EUCLID.coord2 q ≤ᵉ y2) :
    TOPREAL1.LSeg2 p q ⊆
      AXIOMS.sep TR2.carrier (fun z => x1 <ᵉ EUCLID.coord1 z ∧ (y1 <ᵉ EUCLID.coord2 z ∧ EUCLID.coord2 z <ᵉ y2)) ∪
      TARSKI.singleton q := by
  have ⟨hpTR, hpx, hpy1, hpy2⟩ := (AXIOMS.sep_iff _ _ _).mp hp
  refine lseg2_sub_int_union_right hpTR hqTR fun z hzTR hz hne => ?_
  obtain ⟨r, hr, h0, h1, hzc1, hzc2⟩ := lseg2_mem_coords hpTR hqTR hz hne
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hzTR, ?_, ?_, ?_⟩
  · rw [hzc1]; exact convex_gt_of_gt_ge hr (coord1_isReal hpTR) (coord1_isReal hqTR) hx1 h0 h1 hpx hqx
  · rw [hzc2]; exact convex_gt_of_gt_ge hr (coord2_isReal hpTR) (coord2_isReal hqTR) hy1 h0 h1 hpy1 hqy1
  · rw [hzc2]; exact convex_lt_of_lt_le hr (coord2_isReal hpTR) (coord2_isReal hqTR) hy2 h0 h1 hpy2 hqy2

private theorem lseg2_in_bot_strip {p q x1 x2 y1 : TarskiSet.{u}}
    (hx1 : XREAL_0.isReal x1) (hx2 : XREAL_0.isReal x2) (hy1 : XREAL_0.isReal y1)
    (hp : p ∈ AXIOMS.sep TR2.carrier (fun z => (x1 <ᵉ EUCLID.coord1 z ∧ EUCLID.coord1 z <ᵉ x2) ∧ EUCLID.coord2 z <ᵉ y1))
    (hqTR : q ∈ TR2.carrier)
    (hqx1 : x1 ≤ᵉ EUCLID.coord1 q) (hqx2 : EUCLID.coord1 q ≤ᵉ x2) (hqy : EUCLID.coord2 q ≤ᵉ y1) :
    TOPREAL1.LSeg2 p q ⊆
      AXIOMS.sep TR2.carrier (fun z => (x1 <ᵉ EUCLID.coord1 z ∧ EUCLID.coord1 z <ᵉ x2) ∧ EUCLID.coord2 z <ᵉ y1) ∪
      TARSKI.singleton q := by
  have ⟨hpTR, ⟨hpx1, hpx2⟩, hpy⟩ := (AXIOMS.sep_iff _ _ _).mp hp
  refine lseg2_sub_int_union_right hpTR hqTR fun z hzTR hz hne => ?_
  obtain ⟨r, hr, h0, h1, hzc1, hzc2⟩ := lseg2_mem_coords hpTR hqTR hz hne
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hzTR, ⟨?_, ?_⟩, ?_⟩
  · rw [hzc1]; exact convex_gt_of_gt_ge hr (coord1_isReal hpTR) (coord1_isReal hqTR) hx1 h0 h1 hpx1 hqx1
  · rw [hzc1]; exact convex_lt_of_lt_le hr (coord1_isReal hpTR) (coord1_isReal hqTR) hx2 h0 h1 hpx2 hqx2
  · rw [hzc2]; exact convex_lt_of_lt_le hr (coord2_isReal hpTR) (coord2_isReal hqTR) hy1 h0 h1 hpy hqy

private theorem lseg2_in_top_strip {p q x1 x2 y1 : TarskiSet.{u}}
    (hx1 : XREAL_0.isReal x1) (hx2 : XREAL_0.isReal x2) (hy1 : XREAL_0.isReal y1)
    (hp : p ∈ AXIOMS.sep TR2.carrier (fun z => (x1 <ᵉ EUCLID.coord1 z ∧ EUCLID.coord1 z <ᵉ x2) ∧ y1 <ᵉ EUCLID.coord2 z))
    (hqTR : q ∈ TR2.carrier)
    (hqx1 : x1 ≤ᵉ EUCLID.coord1 q) (hqx2 : EUCLID.coord1 q ≤ᵉ x2) (hqy : y1 ≤ᵉ EUCLID.coord2 q) :
    TOPREAL1.LSeg2 p q ⊆
      AXIOMS.sep TR2.carrier (fun z => (x1 <ᵉ EUCLID.coord1 z ∧ EUCLID.coord1 z <ᵉ x2) ∧ y1 <ᵉ EUCLID.coord2 z) ∪
      TARSKI.singleton q := by
  have ⟨hpTR, ⟨hpx1, hpx2⟩, hpy⟩ := (AXIOMS.sep_iff _ _ _).mp hp
  refine lseg2_sub_int_union_right hpTR hqTR fun z hzTR hz hne => ?_
  obtain ⟨r, hr, h0, h1, hzc1, hzc2⟩ := lseg2_mem_coords hpTR hqTR hz hne
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hzTR, ⟨?_, ?_⟩, ?_⟩
  · rw [hzc1]; exact convex_gt_of_gt_ge hr (coord1_isReal hpTR) (coord1_isReal hqTR) hx1 h0 h1 hpx1 hqx1
  · rw [hzc1]; exact convex_lt_of_lt_le hr (coord1_isReal hpTR) (coord1_isReal hqTR) hx2 h0 h1 hpx2 hqx2
  · rw [hzc2]; exact convex_gt_of_gt_ge hr (coord2_isReal hpTR) (coord2_isReal hqTR) hy1 h0 h1 hpy hqy

private theorem lseg2_in_ll {p q x1 y1 : TarskiSet.{u}}
    (hx1 : XREAL_0.isReal x1) (hy1 : XREAL_0.isReal y1)
    (hp : p ∈ AXIOMS.sep TR2.carrier (fun z => EUCLID.coord1 z <ᵉ x1 ∧ EUCLID.coord2 z <ᵉ y1))
    (hqTR : q ∈ TR2.carrier) (hqx : EUCLID.coord1 q ≤ᵉ x1) (hqy : EUCLID.coord2 q ≤ᵉ y1) :
    TOPREAL1.LSeg2 p q ⊆
      AXIOMS.sep TR2.carrier (fun z => EUCLID.coord1 z <ᵉ x1 ∧ EUCLID.coord2 z <ᵉ y1) ∪
      TARSKI.singleton q := by
  have ⟨hpTR, hpx, hpy⟩ := (AXIOMS.sep_iff _ _ _).mp hp
  refine lseg2_sub_int_union_right hpTR hqTR fun z hzTR hz hne => ?_
  obtain ⟨r, hr, h0, h1, hzc1, hzc2⟩ := lseg2_mem_coords hpTR hqTR hz hne
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hzTR, ?_, ?_⟩
  · rw [hzc1]; exact convex_lt_of_lt_le hr (coord1_isReal hpTR) (coord1_isReal hqTR) hx1 h0 h1 hpx hqx
  · rw [hzc2]; exact convex_lt_of_lt_le hr (coord2_isReal hpTR) (coord2_isReal hqTR) hy1 h0 h1 hpy hqy

private theorem lseg2_in_lr {p q x1 y1 : TarskiSet.{u}}
    (hx1 : XREAL_0.isReal x1) (hy1 : XREAL_0.isReal y1)
    (hp : p ∈ AXIOMS.sep TR2.carrier (fun z => x1 <ᵉ EUCLID.coord1 z ∧ EUCLID.coord2 z <ᵉ y1))
    (hqTR : q ∈ TR2.carrier) (hqx : x1 ≤ᵉ EUCLID.coord1 q) (hqy : EUCLID.coord2 q ≤ᵉ y1) :
    TOPREAL1.LSeg2 p q ⊆
      AXIOMS.sep TR2.carrier (fun z => x1 <ᵉ EUCLID.coord1 z ∧ EUCLID.coord2 z <ᵉ y1) ∪
      TARSKI.singleton q := by
  have ⟨hpTR, hpx, hpy⟩ := (AXIOMS.sep_iff _ _ _).mp hp
  refine lseg2_sub_int_union_right hpTR hqTR fun z hzTR hz hne => ?_
  obtain ⟨r, hr, h0, h1, hzc1, hzc2⟩ := lseg2_mem_coords hpTR hqTR hz hne
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hzTR, ?_, ?_⟩
  · rw [hzc1]; exact convex_gt_of_gt_ge hr (coord1_isReal hpTR) (coord1_isReal hqTR) hx1 h0 h1 hpx hqx
  · rw [hzc2]; exact convex_lt_of_lt_le hr (coord2_isReal hpTR) (coord2_isReal hqTR) hy1 h0 h1 hpy hqy

private theorem lseg2_in_ul {p q x1 y1 : TarskiSet.{u}}
    (hx1 : XREAL_0.isReal x1) (hy1 : XREAL_0.isReal y1)
    (hp : p ∈ AXIOMS.sep TR2.carrier (fun z => EUCLID.coord1 z <ᵉ x1 ∧ y1 <ᵉ EUCLID.coord2 z))
    (hqTR : q ∈ TR2.carrier) (hqx : EUCLID.coord1 q ≤ᵉ x1) (hqy : y1 ≤ᵉ EUCLID.coord2 q) :
    TOPREAL1.LSeg2 p q ⊆
      AXIOMS.sep TR2.carrier (fun z => EUCLID.coord1 z <ᵉ x1 ∧ y1 <ᵉ EUCLID.coord2 z) ∪
      TARSKI.singleton q := by
  have ⟨hpTR, hpx, hpy⟩ := (AXIOMS.sep_iff _ _ _).mp hp
  refine lseg2_sub_int_union_right hpTR hqTR fun z hzTR hz hne => ?_
  obtain ⟨r, hr, h0, h1, hzc1, hzc2⟩ := lseg2_mem_coords hpTR hqTR hz hne
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hzTR, ?_, ?_⟩
  · rw [hzc1]; exact convex_lt_of_lt_le hr (coord1_isReal hpTR) (coord1_isReal hqTR) hx1 h0 h1 hpx hqx
  · rw [hzc2]; exact convex_gt_of_gt_ge hr (coord2_isReal hpTR) (coord2_isReal hqTR) hy1 h0 h1 hpy hqy

private theorem lseg2_in_ur {p q x1 y1 : TarskiSet.{u}}
    (hx1 : XREAL_0.isReal x1) (hy1 : XREAL_0.isReal y1)
    (hp : p ∈ AXIOMS.sep TR2.carrier (fun z => x1 <ᵉ EUCLID.coord1 z ∧ y1 <ᵉ EUCLID.coord2 z))
    (hqTR : q ∈ TR2.carrier) (hqx : x1 ≤ᵉ EUCLID.coord1 q) (hqy : y1 ≤ᵉ EUCLID.coord2 q) :
    TOPREAL1.LSeg2 p q ⊆
      AXIOMS.sep TR2.carrier (fun z => x1 <ᵉ EUCLID.coord1 z ∧ y1 <ᵉ EUCLID.coord2 z) ∪
      TARSKI.singleton q := by
  have ⟨hpTR, hpx, hpy⟩ := (AXIOMS.sep_iff _ _ _).mp hp
  refine lseg2_sub_int_union_right hpTR hqTR fun z hzTR hz hne => ?_
  obtain ⟨r, hr, h0, h1, hzc1, hzc2⟩ := lseg2_mem_coords hpTR hqTR hz hne
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hzTR, ?_, ?_⟩
  · rw [hzc1]; exact convex_gt_of_gt_ge hr (coord1_isReal hpTR) (coord1_isReal hqTR) hx1 h0 h1 hpx hqx
  · rw [hzc2]; exact convex_gt_of_gt_ge hr (coord2_isReal hpTR) (coord2_isReal hqTR) hy1 h0 h1 hpy hqy

/-- `GOBOARD6:41` (`Th41`): interior cell center to top-edge midpoint. -/
theorem th41 {G i j : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2
      (vsmul half (vadd (MATRIX_1.entry G i j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one))))
      (vsmul half (vadd (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)))) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G i j) ∪
      TARSKI.singleton (vsmul half (vadd (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)))) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat; have hj1N := NAT_1.add_isNatural hj one_isNat
  have hi1l := nat_succ_le_of_lt hi (FINSEQ_1.len_isNatural hG.1.1.1) hil
  have hj1w := nat_succ_le_of_lt hj (MATRIX_1.width_isNatural G) hjw
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hp_in := th31 hG hi hj h1i hi1l h1j hj1w
  rw [th26 hG hi hj h1i hil h1j hjw] at hp_in ⊢
  have he0 := entry_mem_TR2 hG hi hj1N h1i hil.1 (one_le_succ_nat hj) hj1w
  have he1 := entry_mem_TR2 hG hi1N hj1N (one_le_succ_nat hi) hi1l (one_le_succ_nat hj) hj1w
  have hx0 := coord1_isReal (entry_mem_TR2 hG hi one_isNat h1i hil.1 (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hx1 := coord1_isReal (entry_mem_TR2 hG hi1N one_isNat (one_le_succ_nat hi) hi1l (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hy0 := coord2_isReal (entry_mem_TR2 hG one_isNat hj (XXREAL_0.le_refl (realE one_isReal)) h1l h1j hjw.1)
  have hy1 := coord2_isReal (entry_mem_TR2 hG one_isNat hj1N (XXREAL_0.le_refl (realE one_isReal)) h1l (one_le_succ_nat hj) hj1w)
  have hxlt := GOBOARD5.th3 hG.1 hG.2.2.2.2.2 hi hi1N one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1i (lt_succ_nat hi) hi1l
  have hylt := GOBOARD5.th4 hG.1 hG.2.2.2.2.1 one_isNat hj hj1N h1j (lt_succ_nat hj) hj1w (XXREAL_0.le_refl (realE one_isReal)) h1l
  have ⟨hm1, hm2⟩ := half_mid_between hx0 hx1 hxlt
  have hqx : EUCLID.coord1 (vsmul half (vadd (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)))) =
      half *ᶜ (EUCLID.coord1 (MATRIX_1.entry G i FUNCT_3.one) +ᶜ EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one)) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).1, (lm1 he0 he1).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi hj1N (one_le_succ_nat hj) hj1w h1i hil.1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi1N hj1N (one_le_succ_nat hj) hj1w (one_le_succ_nat hi) hi1l]
  have hqy : EUCLID.coord2 (vsmul half (vadd (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)))) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).2, (lm1 he0 he1).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi hj1N (one_le_succ_nat hj) hj1w h1i hil.1,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N hj1N (one_le_succ_nat hj) hj1w (one_le_succ_nat hi) hi1l,
        half_mul_two_same hy1]
  exact lseg2_in_box hx0 hx1 hy0 hy1 hp_in (vsmul_mem half_isReal (vadd_mem he0 he1))
    (by rw [hqx]; exact hm1.1) (by rw [hqx]; exact hm2.1)
    (by rw [hqy]; exact hylt.1) (by rw [hqy]; exact XXREAL_0.le_refl (realE hy1))

/-- `GOBOARD6:42` (`Th42`): interior cell center to right-edge midpoint. -/
theorem th42 {G i j : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2
      (vsmul half (vadd (MATRIX_1.entry G i j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one))))
      (vsmul half (vadd (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)))) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G i j) ∪
      TARSKI.singleton (vsmul half (vadd (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)))) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat; have hj1N := NAT_1.add_isNatural hj one_isNat
  have hi1l := nat_succ_le_of_lt hi (FINSEQ_1.len_isNatural hG.1.1.1) hil
  have hj1w := nat_succ_le_of_lt hj (MATRIX_1.width_isNatural G) hjw
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hp_in := th31 hG hi hj h1i hi1l h1j hj1w
  rw [th26 hG hi hj h1i hil h1j hjw] at hp_in ⊢
  have he0 := entry_mem_TR2 hG hi1N hj (one_le_succ_nat hi) hi1l h1j hjw.1
  have he1 := entry_mem_TR2 hG hi1N hj1N (one_le_succ_nat hi) hi1l (one_le_succ_nat hj) hj1w
  have hx0 := coord1_isReal (entry_mem_TR2 hG hi one_isNat h1i hil.1 (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hx1 := coord1_isReal (entry_mem_TR2 hG hi1N one_isNat (one_le_succ_nat hi) hi1l (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hy0 := coord2_isReal (entry_mem_TR2 hG one_isNat hj (XXREAL_0.le_refl (realE one_isReal)) h1l h1j hjw.1)
  have hy1 := coord2_isReal (entry_mem_TR2 hG one_isNat hj1N (XXREAL_0.le_refl (realE one_isReal)) h1l (one_le_succ_nat hj) hj1w)
  have hxlt := GOBOARD5.th3 hG.1 hG.2.2.2.2.2 hi hi1N one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1i (lt_succ_nat hi) hi1l
  have hylt := GOBOARD5.th4 hG.1 hG.2.2.2.2.1 one_isNat hj hj1N h1j (lt_succ_nat hj) hj1w (XXREAL_0.le_refl (realE one_isReal)) h1l
  have ⟨hm1, hm2⟩ := half_mid_between hy0 hy1 hylt
  have hqx : EUCLID.coord1 (vsmul half (vadd (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)))) =
      EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).1, (lm1 he0 he1).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi1N hj h1j hjw.1 (one_le_succ_nat hi) hi1l,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi1N hj1N (one_le_succ_nat hj) hj1w (one_le_succ_nat hi) hi1l,
        half_mul_two_same hx1]
  have hqy : EUCLID.coord2 (vsmul half (vadd (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)))) =
      half *ᶜ (EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one j) +ᶜ EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one))) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).2, (lm1 he0 he1).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N hj h1j hjw.1 (one_le_succ_nat hi) hi1l,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N hj1N (one_le_succ_nat hj) hj1w (one_le_succ_nat hi) hi1l]
  exact lseg2_in_box hx0 hx1 hy0 hy1 hp_in (vsmul_mem half_isReal (vadd_mem he0 he1))
    (by rw [hqx]; exact hxlt.1) (by rw [hqx]; exact XXREAL_0.le_refl (realE hx1))
    (by rw [hqy]; exact hm1.1) (by rw [hqy]; exact hm2.1)

/-- `GOBOARD6:43` (`Th43`): interior cell center to bottom-edge midpoint. -/
theorem th43 {G i j : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2
      (vsmul half (vadd (MATRIX_1.entry G i j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one))))
      (vsmul half (vadd (MATRIX_1.entry G i j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j))) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G i j) ∪
      TARSKI.singleton (vsmul half (vadd (MATRIX_1.entry G i j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j))) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat; have hj1N := NAT_1.add_isNatural hj one_isNat
  have hi1l := nat_succ_le_of_lt hi (FINSEQ_1.len_isNatural hG.1.1.1) hil
  have hj1w := nat_succ_le_of_lt hj (MATRIX_1.width_isNatural G) hjw
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hp_in := th31 hG hi hj h1i hi1l h1j hj1w
  rw [th26 hG hi hj h1i hil h1j hjw] at hp_in ⊢
  have he0 := entry_mem_TR2 hG hi hj h1i hil.1 h1j hjw.1
  have he1 := entry_mem_TR2 hG hi1N hj (one_le_succ_nat hi) hi1l h1j hjw.1
  have hx0 := coord1_isReal (entry_mem_TR2 hG hi one_isNat h1i hil.1 (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hx1 := coord1_isReal (entry_mem_TR2 hG hi1N one_isNat (one_le_succ_nat hi) hi1l (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hy0 := coord2_isReal (entry_mem_TR2 hG one_isNat hj (XXREAL_0.le_refl (realE one_isReal)) h1l h1j hjw.1)
  have hy1 := coord2_isReal (entry_mem_TR2 hG one_isNat hj1N (XXREAL_0.le_refl (realE one_isReal)) h1l (one_le_succ_nat hj) hj1w)
  have hxlt := GOBOARD5.th3 hG.1 hG.2.2.2.2.2 hi hi1N one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1i (lt_succ_nat hi) hi1l
  have hylt := GOBOARD5.th4 hG.1 hG.2.2.2.2.1 one_isNat hj hj1N h1j (lt_succ_nat hj) hj1w (XXREAL_0.le_refl (realE one_isReal)) h1l
  have ⟨hm1, hm2⟩ := half_mid_between hx0 hx1 hxlt
  have hqx : EUCLID.coord1 (vsmul half (vadd (MATRIX_1.entry G i j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j))) =
      half *ᶜ (EUCLID.coord1 (MATRIX_1.entry G i FUNCT_3.one) +ᶜ EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one)) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).1, (lm1 he0 he1).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi hj h1j hjw.1 h1i hil.1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi1N hj h1j hjw.1 (one_le_succ_nat hi) hi1l]
  have hqy : EUCLID.coord2 (vsmul half (vadd (MATRIX_1.entry G i j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j))) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one j) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).2, (lm1 he0 he1).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi hj h1j hjw.1 h1i hil.1,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N hj h1j hjw.1 (one_le_succ_nat hi) hi1l,
        half_mul_two_same hy0]
  exact lseg2_in_box hx0 hx1 hy0 hy1 hp_in (vsmul_mem half_isReal (vadd_mem he0 he1))
    (by rw [hqx]; exact hm1.1) (by rw [hqx]; exact hm2.1)
    (by rw [hqy]; exact XXREAL_0.le_refl (realE hy0)) (by rw [hqy]; exact hylt.1)

/-- `GOBOARD6:44` (`Th44`): left-border cell center to right-edge midpoint. -/
theorem th44 {G j : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hj : ORDINAL1.isNatural j) (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2
      (vsub (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one j) (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅))
      (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one j) (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)))) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) j) ∪
      TARSKI.singleton (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one j) (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)))) := by
  have hj1N := NAT_1.add_isNatural hj one_isNat
  have hj1w := nat_succ_le_of_lt hj (MATRIX_1.width_isNatural G) hjw
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hp_in := th35 hG hj h1j hj1w
  rw [th20 hG hj h1j hjw] at hp_in ⊢
  have he0 := entry_mem_TR2 hG one_isNat hj (XXREAL_0.le_refl (realE one_isReal)) h1l h1j hjw.1
  have he1 := entry_mem_TR2 hG one_isNat hj1N (XXREAL_0.le_refl (realE one_isReal)) h1l (one_le_succ_nat hj) hj1w
  have hx := coord1_isReal (entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hy0 := coord2_isReal he0; have hy1 := coord2_isReal he1
  have hylt := GOBOARD5.th4 hG.1 hG.2.2.2.2.1 one_isNat hj hj1N h1j (lt_succ_nat hj) hj1w (XXREAL_0.le_refl (realE one_isReal)) h1l
  have ⟨hm1, hm2⟩ := half_mid_between hy0 hy1 hylt
  have hqx : EUCLID.coord1 (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one j) (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)))) =
      EUCLID.coord1 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).1, (lm1 he0 he1).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 one_isNat hj h1j hjw.1 (XXREAL_0.le_refl (realE one_isReal)) h1l,
        GOBOARD5.th2 hG.1 hG.2.2.1 one_isNat hj1N (one_le_succ_nat hj) hj1w (XXREAL_0.le_refl (realE one_isReal)) h1l,
        half_mul_two_same hx]
  have hqy : EUCLID.coord2 (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one j) (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)))) =
      half *ᶜ (EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one j) +ᶜ EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one))) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).2, (lm1 he0 he1).2]
  exact lseg2_in_left_strip hx hy0 hy1 hp_in (vsmul_mem half_isReal (vadd_mem he0 he1))
    (by rw [hqx]; exact XXREAL_0.le_refl (realE hx)) (by rw [hqy]; exact hm1.1) (by rw [hqy]; exact hm2.1)

/-- `GOBOARD6:45` (`Th45`): right-border cell center to left-edge midpoint. -/
theorem th45 {G j : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hj : ORDINAL1.isNatural j) (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2
      (vadd (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅))
      (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)))) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) j) ∪
      TARSKI.singleton (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)))) := by
  have hj1N := NAT_1.add_isNatural hj one_isNat
  have hlN := FINSEQ_1.len_isNatural hG.1.1.1
  have hj1w := nat_succ_le_of_lt hj (MATRIX_1.width_isNatural G) hjw
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hp_in := th34 hG hj h1j hj1w
  rw [th23 hG hj h1j hjw] at hp_in ⊢
  have he0 := entry_mem_TR2 hG hlN hj h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) h1j hjw.1
  have he1 := entry_mem_TR2 hG hlN hj1N h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) (one_le_succ_nat hj) hj1w
  have hx := coord1_isReal (entry_mem_TR2 hG hlN one_isNat h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hy0 := coord2_isReal (entry_mem_TR2 hG one_isNat hj (XXREAL_0.le_refl (realE one_isReal)) h1l h1j hjw.1)
  have hy1 := coord2_isReal (entry_mem_TR2 hG one_isNat hj1N (XXREAL_0.le_refl (realE one_isReal)) h1l (one_le_succ_nat hj) hj1w)
  have hylt := GOBOARD5.th4 hG.1 hG.2.2.2.2.1 one_isNat hj hj1N h1j (lt_succ_nat hj) hj1w (XXREAL_0.le_refl (realE one_isReal)) h1l
  have ⟨hm1, hm2⟩ := half_mid_between hy0 hy1 hylt
  have hqx : EUCLID.coord1 (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)))) =
      EUCLID.coord1 (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).1, (lm1 he0 he1).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hlN hj h1j hjw.1 h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))),
        GOBOARD5.th2 hG.1 hG.2.2.1 hlN hj1N (one_le_succ_nat hj) hj1w h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))),
        half_mul_two_same hx]
  have hqy : EUCLID.coord2 (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)))) =
      half *ᶜ (EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one j) +ᶜ EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one))) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).2, (lm1 he0 he1).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hlN hj h1j hjw.1 h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))),
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hlN hj1N (one_le_succ_nat hj) hj1w h1l (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
  exact lseg2_in_right_strip hx hy0 hy1 hp_in (vsmul_mem half_isReal (vadd_mem he0 he1))
    (by rw [hqx]; exact XXREAL_0.le_refl (realE hx)) (by rw [hqy]; exact hm1.1) (by rw [hqy]; exact hm2.1)

/-- `GOBOARD6:46` (`Th46`): bottom-border cell center to top-edge midpoint. -/
theorem th46 {G i : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G) :
    TOPREAL1.LSeg2
      (vsub (vsmul half (vadd (MATRIX_1.entry G i FUNCT_3.one) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one))) (EUCLID.point2 ∅ FUNCT_3.one))
      (vsmul half (vadd (MATRIX_1.entry G i FUNCT_3.one) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one))) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G i (∅ : TarskiSet.{u})) ∪
      TARSKI.singleton (vsmul half (vadd (MATRIX_1.entry G i FUNCT_3.one) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one))) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hi1l := nat_succ_le_of_lt hi (FINSEQ_1.len_isNatural hG.1.1.1) hil
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hp_in := th33 hG hi h1i hi1l
  rw [th24 hG hi h1i hil] at hp_in ⊢
  have he0 := entry_mem_TR2 hG hi one_isNat h1i hil.1 (XXREAL_0.le_refl (realE one_isReal)) h1w
  have he1 := entry_mem_TR2 hG hi1N one_isNat (one_le_succ_nat hi) hi1l (XXREAL_0.le_refl (realE one_isReal)) h1w
  have hx0 := coord1_isReal he0; have hx1 := coord1_isReal he1
  have hy := coord2_isReal (entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hxlt := GOBOARD5.th3 hG.1 hG.2.2.2.2.2 hi hi1N one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1i (lt_succ_nat hi) hi1l
  have ⟨hm1, hm2⟩ := half_mid_between hx0 hx1 hxlt
  have hqx : EUCLID.coord1 (vsmul half (vadd (MATRIX_1.entry G i FUNCT_3.one) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one))) =
      half *ᶜ (EUCLID.coord1 (MATRIX_1.entry G i FUNCT_3.one) +ᶜ EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one)) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).1, (lm1 he0 he1).1]
  have hqy : EUCLID.coord2 (vsmul half (vadd (MATRIX_1.entry G i FUNCT_3.one) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one))) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).2, (lm1 he0 he1).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1i hil.1,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w (one_le_succ_nat hi) hi1l,
        half_mul_two_same hy]
  exact lseg2_in_bot_strip hx0 hx1 hy hp_in (vsmul_mem half_isReal (vadd_mem he0 he1))
    (by rw [hqx]; exact hm1.1) (by rw [hqx]; exact hm2.1) (by rw [hqy]; exact XXREAL_0.le_refl (realE hy))

/-- `GOBOARD6:47` (`Th47`): top-border cell center to bottom-edge midpoint. -/
theorem th47 {G i : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G) :
    TOPREAL1.LSeg2
      (vadd (vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)))) (EUCLID.point2 ∅ FUNCT_3.one))
      (vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)))) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G i (MATRIX_1.width G)) ∪
      TARSKI.singleton (vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)))) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hwN := MATRIX_1.width_isNatural G
  have hi1l := nat_succ_le_of_lt hi (FINSEQ_1.len_isNatural hG.1.1.1) hil
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hp_in := th32 hG hi h1i hi1l
  rw [th25 hG hi h1i hil] at hp_in ⊢
  have he0 := entry_mem_TR2 hG hi hwN h1i hil.1 h1w (XXREAL_0.le_refl (realE (nat_isReal hwN)))
  have he1 := entry_mem_TR2 hG hi1N hwN (one_le_succ_nat hi) hi1l h1w (XXREAL_0.le_refl (realE (nat_isReal hwN)))
  have hx0 := coord1_isReal (entry_mem_TR2 hG hi one_isNat h1i hil.1 (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hx1 := coord1_isReal (entry_mem_TR2 hG hi1N one_isNat (one_le_succ_nat hi) hi1l (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hy := coord2_isReal (entry_mem_TR2 hG one_isNat hwN (XXREAL_0.le_refl (realE one_isReal)) h1l h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))))
  have hxlt := GOBOARD5.th3 hG.1 hG.2.2.2.2.2 hi hi1N one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1i (lt_succ_nat hi) hi1l
  have ⟨hm1, hm2⟩ := half_mid_between hx0 hx1 hxlt
  have hqx : EUCLID.coord1 (vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)))) =
      half *ᶜ (EUCLID.coord1 (MATRIX_1.entry G i FUNCT_3.one) +ᶜ EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one)) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).1, (lm1 he0 he1).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1i hil.1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi1N hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) (one_le_succ_nat hi) hi1l]
  have hqy : EUCLID.coord2 (vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)))) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).2, (lm1 he0 he1).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1i hil.1,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) (one_le_succ_nat hi) hi1l,
        half_mul_two_same hy]
  exact lseg2_in_top_strip hx0 hx1 hy hp_in (vsmul_mem half_isReal (vadd_mem he0 he1))
    (by rw [hqx]; exact hm1.1) (by rw [hqx]; exact hm2.1) (by rw [hqy]; exact XXREAL_0.le_refl (realE hy))

/-- `GOBOARD6:48` (`Th48`): left-border cell center to bottom shifted vertex. -/
theorem th48 {G j : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hj : ORDINAL1.isNatural j) (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2
      (vsub (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one j) (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅))
      (vsub (MATRIX_1.entry G FUNCT_3.one j) (EUCLID.point2 FUNCT_3.one ∅)) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) j) ∪
      TARSKI.singleton (vsub (MATRIX_1.entry G FUNCT_3.one j) (EUCLID.point2 FUNCT_3.one ∅)) := by
  have hj1N := NAT_1.add_isNatural hj one_isNat
  have hj1w := nat_succ_le_of_lt hj (MATRIX_1.width_isNatural G) hjw
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hp_in := th35 hG hj h1j hj1w
  rw [th20 hG hj h1j hjw] at hp_in ⊢
  have he0 := entry_mem_TR2 hG one_isNat hj (XXREAL_0.le_refl (realE one_isReal)) h1l h1j hjw.1
  have he1 := entry_mem_TR2 hG one_isNat hj1N (XXREAL_0.le_refl (realE one_isReal)) h1l (one_le_succ_nat hj) hj1w
  have h10 := EUCLID.point2_mem_TOP_REAL_2 one_isReal zero_isReal
  have hx := coord1_isReal (entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hy0 := coord2_isReal he0; have hy1 := coord2_isReal he1
  have hylt := GOBOARD5.th4 hG.1 hG.2.2.2.2.1 one_isNat hj hj1N h1j (lt_succ_nat hj) hj1w (XXREAL_0.le_refl (realE one_isReal)) h1l
  exact lseg2_in_left_strip hx hy0 hy1 hp_in (vsub_mem he0 h10)
    (by rw [(lm2 he0 h10).1, (EUCLID.th52 FUNCT_3.one ∅).1, GOBOARD5.th2 hG.1 hG.2.2.1 one_isNat hj h1j hjw.1 (XXREAL_0.le_refl (realE one_isReal)) h1l]
        exact (XREAL_1.th44 one_isReal hx zero_lt_one).1)
    (by rw [(lm2 he0 h10).2, (EUCLID.th52 FUNCT_3.one ∅).2, sub_zero_c hy0]; exact XXREAL_0.le_refl (realE hy0))
    (by rw [(lm2 he0 h10).2, (EUCLID.th52 FUNCT_3.one ∅).2, sub_zero_c hy0]; exact hylt.1)

/-- `GOBOARD6:49` (`Th49`): left-border cell center to top shifted vertex. -/
theorem th49 {G j : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hj : ORDINAL1.isNatural j) (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2
      (vsub (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one j) (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅))
      (vsub (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)) (EUCLID.point2 FUNCT_3.one ∅)) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) j) ∪
      TARSKI.singleton (vsub (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)) (EUCLID.point2 FUNCT_3.one ∅)) := by
  have hj1N := NAT_1.add_isNatural hj one_isNat
  have hj1w := nat_succ_le_of_lt hj (MATRIX_1.width_isNatural G) hjw
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hp_in := th35 hG hj h1j hj1w
  rw [th20 hG hj h1j hjw] at hp_in ⊢
  have he0 := entry_mem_TR2 hG one_isNat hj (XXREAL_0.le_refl (realE one_isReal)) h1l h1j hjw.1
  have he1 := entry_mem_TR2 hG one_isNat hj1N (XXREAL_0.le_refl (realE one_isReal)) h1l (one_le_succ_nat hj) hj1w
  have h10 := EUCLID.point2_mem_TOP_REAL_2 one_isReal zero_isReal
  have hx := coord1_isReal (entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hy0 := coord2_isReal he0; have hy1 := coord2_isReal he1
  have hylt := GOBOARD5.th4 hG.1 hG.2.2.2.2.1 one_isNat hj hj1N h1j (lt_succ_nat hj) hj1w (XXREAL_0.le_refl (realE one_isReal)) h1l
  exact lseg2_in_left_strip hx hy0 hy1 hp_in (vsub_mem he1 h10)
    (by rw [(lm2 he1 h10).1, (EUCLID.th52 FUNCT_3.one ∅).1, GOBOARD5.th2 hG.1 hG.2.2.1 one_isNat hj1N (one_le_succ_nat hj) hj1w (XXREAL_0.le_refl (realE one_isReal)) h1l]
        exact (XREAL_1.th44 one_isReal hx zero_lt_one).1)
    (by rw [(lm2 he1 h10).2, (EUCLID.th52 FUNCT_3.one ∅).2, sub_zero_c hy1]; exact hylt.1)
    (by rw [(lm2 he1 h10).2, (EUCLID.th52 FUNCT_3.one ∅).2, sub_zero_c hy1]; exact XXREAL_0.le_refl (realE hy1))

/-- `GOBOARD6:50` (`Th50`): right-border cell center to bottom shifted vertex. -/
theorem th50 {G j : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hj : ORDINAL1.isNatural j) (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2
      (vadd (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅))
      (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (EUCLID.point2 FUNCT_3.one ∅)) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) j) ∪
      TARSKI.singleton (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (EUCLID.point2 FUNCT_3.one ∅)) := by
  have hj1N := NAT_1.add_isNatural hj one_isNat; have hlN := FINSEQ_1.len_isNatural hG.1.1.1
  have hj1w := nat_succ_le_of_lt hj (MATRIX_1.width_isNatural G) hjw
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hp_in := th34 hG hj h1j hj1w
  rw [th23 hG hj h1j hjw] at hp_in ⊢
  have he0 := entry_mem_TR2 hG hlN hj h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) h1j hjw.1
  have h10 := EUCLID.point2_mem_TOP_REAL_2 one_isReal zero_isReal
  have hx := coord1_isReal (entry_mem_TR2 hG hlN one_isNat h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hy0 := coord2_isReal (entry_mem_TR2 hG one_isNat hj (XXREAL_0.le_refl (realE one_isReal)) h1l h1j hjw.1)
  have hy1 := coord2_isReal (entry_mem_TR2 hG one_isNat hj1N (XXREAL_0.le_refl (realE one_isReal)) h1l (one_le_succ_nat hj) hj1w)
  have hylt := GOBOARD5.th4 hG.1 hG.2.2.2.2.1 one_isNat hj hj1N h1j (lt_succ_nat hj) hj1w (XXREAL_0.le_refl (realE one_isReal)) h1l
  have hc2 : EUCLID.coord2 (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (EUCLID.point2 FUNCT_3.one ∅)) = EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one j) := by
    rw [(lm1 he0 h10).2, (EUCLID.th52 FUNCT_3.one ∅).2, add_zero_c (coord2_isReal he0),
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hlN hj h1j hjw.1 h1l (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
  exact lseg2_in_right_strip hx hy0 hy1 hp_in (vadd_mem he0 h10)
    (by rw [(lm1 he0 h10).1, (EUCLID.th52 FUNCT_3.one ∅).1, GOBOARD5.th2 hG.1 hG.2.2.1 hlN hj h1j hjw.1 h1l (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
        exact (XREAL_1.th29 one_isReal hx zero_lt_one).1)
    (by rw [hc2]; exact XXREAL_0.le_refl (realE hy0))
    (by rw [hc2]; exact hylt.1)

/-- `GOBOARD6:51` (`Th51`): right-border cell center to top shifted vertex. -/
theorem th51 {G j : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hj : ORDINAL1.isNatural j) (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2
      (vadd (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅))
      (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)) (EUCLID.point2 FUNCT_3.one ∅)) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) j) ∪
      TARSKI.singleton (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)) (EUCLID.point2 FUNCT_3.one ∅)) := by
  have hj1N := NAT_1.add_isNatural hj one_isNat; have hlN := FINSEQ_1.len_isNatural hG.1.1.1
  have hj1w := nat_succ_le_of_lt hj (MATRIX_1.width_isNatural G) hjw
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hp_in := th34 hG hj h1j hj1w
  rw [th23 hG hj h1j hjw] at hp_in ⊢
  have he1 := entry_mem_TR2 hG hlN hj1N h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) (one_le_succ_nat hj) hj1w
  have h10 := EUCLID.point2_mem_TOP_REAL_2 one_isReal zero_isReal
  have hx := coord1_isReal (entry_mem_TR2 hG hlN one_isNat h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hy0 := coord2_isReal (entry_mem_TR2 hG one_isNat hj (XXREAL_0.le_refl (realE one_isReal)) h1l h1j hjw.1)
  have hy1 := coord2_isReal (entry_mem_TR2 hG one_isNat hj1N (XXREAL_0.le_refl (realE one_isReal)) h1l (one_le_succ_nat hj) hj1w)
  have hylt := GOBOARD5.th4 hG.1 hG.2.2.2.2.1 one_isNat hj hj1N h1j (lt_succ_nat hj) hj1w (XXREAL_0.le_refl (realE one_isReal)) h1l
  have hc2 : EUCLID.coord2 (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)) (EUCLID.point2 FUNCT_3.one ∅)) = EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)) := by
    rw [(lm1 he1 h10).2, (EUCLID.th52 FUNCT_3.one ∅).2, add_zero_c (coord2_isReal he1),
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hlN hj1N (one_le_succ_nat hj) hj1w h1l (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
  exact lseg2_in_right_strip hx hy0 hy1 hp_in (vadd_mem he1 h10)
    (by rw [(lm1 he1 h10).1, (EUCLID.th52 FUNCT_3.one ∅).1, GOBOARD5.th2 hG.1 hG.2.2.1 hlN hj1N (one_le_succ_nat hj) hj1w h1l (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
        exact (XREAL_1.th29 one_isReal hx zero_lt_one).1)
    (by rw [hc2]; exact hylt.1)
    (by rw [hc2]; exact XXREAL_0.le_refl (realE hy1))

/-- `GOBOARD6:52` (`Th52`): bottom-border cell center to left shifted vertex. -/
theorem th52 {G i : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G) :
    TOPREAL1.LSeg2
      (vsub (vsmul half (vadd (MATRIX_1.entry G i FUNCT_3.one) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one))) (EUCLID.point2 ∅ FUNCT_3.one))
      (vsub (MATRIX_1.entry G i FUNCT_3.one) (EUCLID.point2 ∅ FUNCT_3.one)) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G i (∅ : TarskiSet.{u})) ∪
      TARSKI.singleton (vsub (MATRIX_1.entry G i FUNCT_3.one) (EUCLID.point2 ∅ FUNCT_3.one)) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hi1l := nat_succ_le_of_lt hi (FINSEQ_1.len_isNatural hG.1.1.1) hil
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hp_in := th33 hG hi h1i hi1l
  rw [th24 hG hi h1i hil] at hp_in ⊢
  have he0 := entry_mem_TR2 hG hi one_isNat h1i hil.1 (XXREAL_0.le_refl (realE one_isReal)) h1w
  have he1 := entry_mem_TR2 hG hi1N one_isNat (one_le_succ_nat hi) hi1l (XXREAL_0.le_refl (realE one_isReal)) h1w
  have h01 := EUCLID.point2_mem_TOP_REAL_2 zero_isReal one_isReal
  have hx0 := coord1_isReal he0; have hx1 := coord1_isReal he1
  have hy := coord2_isReal (entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hxlt := GOBOARD5.th3 hG.1 hG.2.2.2.2.2 hi hi1N one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1i (lt_succ_nat hi) hi1l
  exact lseg2_in_bot_strip hx0 hx1 hy hp_in (vsub_mem he0 h01)
    (by rw [(lm2 he0 h01).1, (EUCLID.th52 ∅ FUNCT_3.one).1, sub_zero_c hx0]; exact XXREAL_0.le_refl (realE hx0))
    (by rw [(lm2 he0 h01).1, (EUCLID.th52 ∅ FUNCT_3.one).1, sub_zero_c hx0]; exact hxlt.1)
    (by rw [(lm2 he0 h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2, GOBOARD5.th1 hG.1 hG.2.2.2.1 hi one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1i hil.1]
        exact (XREAL_1.th44 one_isReal hy zero_lt_one).1)

/-- `GOBOARD6:53` (`Th53`): bottom-border cell center to right shifted vertex. -/
theorem th53 {G i : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G) :
    TOPREAL1.LSeg2
      (vsub (vsmul half (vadd (MATRIX_1.entry G i FUNCT_3.one) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one))) (EUCLID.point2 ∅ FUNCT_3.one))
      (vsub (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one) (EUCLID.point2 ∅ FUNCT_3.one)) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G i (∅ : TarskiSet.{u})) ∪
      TARSKI.singleton (vsub (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one) (EUCLID.point2 ∅ FUNCT_3.one)) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat
  have hi1l := nat_succ_le_of_lt hi (FINSEQ_1.len_isNatural hG.1.1.1) hil
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hp_in := th33 hG hi h1i hi1l
  rw [th24 hG hi h1i hil] at hp_in ⊢
  have he0 := entry_mem_TR2 hG hi one_isNat h1i hil.1 (XXREAL_0.le_refl (realE one_isReal)) h1w
  have he1 := entry_mem_TR2 hG hi1N one_isNat (one_le_succ_nat hi) hi1l (XXREAL_0.le_refl (realE one_isReal)) h1w
  have h01 := EUCLID.point2_mem_TOP_REAL_2 zero_isReal one_isReal
  have hx0 := coord1_isReal he0; have hx1 := coord1_isReal he1
  have hy := coord2_isReal (entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hxlt := GOBOARD5.th3 hG.1 hG.2.2.2.2.2 hi hi1N one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1i (lt_succ_nat hi) hi1l
  exact lseg2_in_bot_strip hx0 hx1 hy hp_in (vsub_mem he1 h01)
    (by rw [(lm2 he1 h01).1, (EUCLID.th52 ∅ FUNCT_3.one).1, sub_zero_c hx1]; exact hxlt.1)
    (by rw [(lm2 he1 h01).1, (EUCLID.th52 ∅ FUNCT_3.one).1, sub_zero_c hx1]; exact XXREAL_0.le_refl (realE hx1))
    (by rw [(lm2 he1 h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2, GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w (one_le_succ_nat hi) hi1l]
        exact (XREAL_1.th44 one_isReal hy zero_lt_one).1)

/-- `GOBOARD6:54` (`Th54`): top-border cell center to left shifted vertex. -/
theorem th54 {G i : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G) :
    TOPREAL1.LSeg2
      (vadd (vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)))) (EUCLID.point2 ∅ FUNCT_3.one))
      (vadd (MATRIX_1.entry G i (MATRIX_1.width G)) (EUCLID.point2 ∅ FUNCT_3.one)) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G i (MATRIX_1.width G)) ∪
      TARSKI.singleton (vadd (MATRIX_1.entry G i (MATRIX_1.width G)) (EUCLID.point2 ∅ FUNCT_3.one)) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat; have hwN := MATRIX_1.width_isNatural G
  have hi1l := nat_succ_le_of_lt hi (FINSEQ_1.len_isNatural hG.1.1.1) hil
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hp_in := th32 hG hi h1i hi1l
  rw [th25 hG hi h1i hil] at hp_in ⊢
  have he0 := entry_mem_TR2 hG hi hwN h1i hil.1 h1w (XXREAL_0.le_refl (realE (nat_isReal hwN)))
  have h01 := EUCLID.point2_mem_TOP_REAL_2 zero_isReal one_isReal
  have hx0 := coord1_isReal (entry_mem_TR2 hG hi one_isNat h1i hil.1 (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hx1 := coord1_isReal (entry_mem_TR2 hG hi1N one_isNat (one_le_succ_nat hi) hi1l (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hy := coord2_isReal (entry_mem_TR2 hG one_isNat hwN (XXREAL_0.le_refl (realE one_isReal)) h1l h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))))
  have hxlt := GOBOARD5.th3 hG.1 hG.2.2.2.2.2 hi hi1N one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1i (lt_succ_nat hi) hi1l
  have hc1 : EUCLID.coord1 (vadd (MATRIX_1.entry G i (MATRIX_1.width G)) (EUCLID.point2 ∅ FUNCT_3.one)) = EUCLID.coord1 (MATRIX_1.entry G i FUNCT_3.one) := by
    rw [(lm1 he0 h01).1, (EUCLID.th52 ∅ FUNCT_3.one).1, add_zero_c (coord1_isReal he0),
        GOBOARD5.th2 hG.1 hG.2.2.1 hi hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1i hil.1]
  exact lseg2_in_top_strip hx0 hx1 hy hp_in (vadd_mem he0 h01)
    (by rw [hc1]; exact XXREAL_0.le_refl (realE hx0))
    (by rw [hc1]; exact hxlt.1)
    (by rw [(lm1 he0 h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2, GOBOARD5.th1 hG.1 hG.2.2.2.1 hi hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1i hil.1]
        exact (XREAL_1.th29 one_isReal hy zero_lt_one).1)

/-- `GOBOARD6:55` (`Th55`): top-border cell center to right shifted vertex. -/
theorem th55 {G i : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G) :
    TOPREAL1.LSeg2
      (vadd (vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)))) (EUCLID.point2 ∅ FUNCT_3.one))
      (vadd (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)) (EUCLID.point2 ∅ FUNCT_3.one)) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G i (MATRIX_1.width G)) ∪
      TARSKI.singleton (vadd (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)) (EUCLID.point2 ∅ FUNCT_3.one)) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat; have hwN := MATRIX_1.width_isNatural G
  have hi1l := nat_succ_le_of_lt hi (FINSEQ_1.len_isNatural hG.1.1.1) hil
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hp_in := th32 hG hi h1i hi1l
  rw [th25 hG hi h1i hil] at hp_in ⊢
  have he1 := entry_mem_TR2 hG hi1N hwN (one_le_succ_nat hi) hi1l h1w (XXREAL_0.le_refl (realE (nat_isReal hwN)))
  have h01 := EUCLID.point2_mem_TOP_REAL_2 zero_isReal one_isReal
  have hx0 := coord1_isReal (entry_mem_TR2 hG hi one_isNat h1i hil.1 (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hx1 := coord1_isReal (entry_mem_TR2 hG hi1N one_isNat (one_le_succ_nat hi) hi1l (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hy := coord2_isReal (entry_mem_TR2 hG one_isNat hwN (XXREAL_0.le_refl (realE one_isReal)) h1l h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))))
  have hxlt := GOBOARD5.th3 hG.1 hG.2.2.2.2.2 hi hi1N one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1i (lt_succ_nat hi) hi1l
  have hc1 : EUCLID.coord1 (vadd (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)) (EUCLID.point2 ∅ FUNCT_3.one)) = EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one) := by
    rw [(lm1 he1 h01).1, (EUCLID.th52 ∅ FUNCT_3.one).1, add_zero_c (coord1_isReal he1),
        GOBOARD5.th2 hG.1 hG.2.2.1 hi1N hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) (one_le_succ_nat hi) hi1l]
  exact lseg2_in_top_strip hx0 hx1 hy hp_in (vadd_mem he1 h01)
    (by rw [hc1]; exact hxlt.1)
    (by rw [hc1]; exact XXREAL_0.le_refl (realE hx1))
    (by rw [(lm1 he1 h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2, GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) (one_le_succ_nat hi) hi1l]
        exact (XREAL_1.th29 one_isReal hy zero_lt_one).1)

/-- `GOBOARD6:56` (`Th56`): `cell(G, 0, 0)` center to `G*(1, 1) - |[1, 0]|`. -/
theorem th56 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) :
    TOPREAL1.LSeg2
      (vsub (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) (EUCLID.point2 FUNCT_3.one FUNCT_3.one))
      (vsub (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) (EUCLID.point2 FUNCT_3.one ∅)) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})) ∪
      TARSKI.singleton (vsub (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) (EUCLID.point2 FUNCT_3.one ∅)) := by
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hp_in := th36 hG; rw [th18 hG] at hp_in ⊢
  have he := entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w
  have h10 := EUCLID.point2_mem_TOP_REAL_2 one_isReal zero_isReal
  exact lseg2_in_ll (coord1_isReal he) (coord2_isReal he) hp_in (vsub_mem he h10)
    (by rw [(lm2 he h10).1, (EUCLID.th52 FUNCT_3.one ∅).1]; exact (XREAL_1.th44 one_isReal (coord1_isReal he) zero_lt_one).1)
    (by rw [(lm2 he h10).2, (EUCLID.th52 FUNCT_3.one ∅).2, sub_zero_c (coord2_isReal he)]; exact XXREAL_0.le_refl (realE (coord2_isReal he)))

/-- `GOBOARD6:57` (`Th57`): `cell(G, len G, 0)` center to `G*(len G, 1) + |[1, 0]|`. -/
theorem th57 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) :
    TOPREAL1.LSeg2
      (vadd (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) (EUCLID.point2 FUNCT_3.one (XCMPLX_0.neg FUNCT_3.one)))
      (vadd (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) (EUCLID.point2 FUNCT_3.one ∅)) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) (∅ : TarskiSet.{u})) ∪
      TARSKI.singleton (vadd (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) (EUCLID.point2 FUNCT_3.one ∅)) := by
  have ⟨h1l, h1w⟩ := goBoard_pos hG; have hlN := FINSEQ_1.len_isNatural hG.1.1.1
  have hp_in := th39 hG; rw [th21 hG] at hp_in ⊢
  have he := entry_mem_TR2 hG hlN one_isNat h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) (XXREAL_0.le_refl (realE one_isReal)) h1w
  have h10 := EUCLID.point2_mem_TOP_REAL_2 one_isReal zero_isReal
  have hy := coord2_isReal (entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w)
  exact lseg2_in_lr (coord1_isReal he) hy hp_in (vadd_mem he h10)
    (by rw [(lm1 he h10).1, (EUCLID.th52 FUNCT_3.one ∅).1]; exact (XREAL_1.th29 one_isReal (coord1_isReal he) zero_lt_one).1)
    (by rw [(lm1 he h10).2, (EUCLID.th52 FUNCT_3.one ∅).2, add_zero_c (coord2_isReal he),
            GOBOARD5.th1 hG.1 hG.2.2.2.1 hlN one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1l (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
        exact XXREAL_0.le_refl (realE hy))

/-- `GOBOARD6:58` (`Th58`): `cell(G, 0, width G)` center to `G*(1, width G) - |[1, 0]|`. -/
theorem th58 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) :
    TOPREAL1.LSeg2
      (vadd (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) (EUCLID.point2 (XCMPLX_0.neg FUNCT_3.one) FUNCT_3.one))
      (vsub (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) (EUCLID.point2 FUNCT_3.one ∅)) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) (MATRIX_1.width G)) ∪
      TARSKI.singleton (vsub (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) (EUCLID.point2 FUNCT_3.one ∅)) := by
  have ⟨h1l, h1w⟩ := goBoard_pos hG; have hwN := MATRIX_1.width_isNatural G
  have hp_in := th38 hG; rw [th19 hG] at hp_in ⊢
  have he := entry_mem_TR2 hG one_isNat hwN (XXREAL_0.le_refl (realE one_isReal)) h1l h1w (XXREAL_0.le_refl (realE (nat_isReal hwN)))
  have h10 := EUCLID.point2_mem_TOP_REAL_2 one_isReal zero_isReal
  have hx := coord1_isReal (entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w)
  exact lseg2_in_ul hx (coord2_isReal he) hp_in (vsub_mem he h10)
    (by rw [(lm2 he h10).1, (EUCLID.th52 FUNCT_3.one ∅).1,
            GOBOARD5.th2 hG.1 hG.2.2.1 one_isNat hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) (XXREAL_0.le_refl (realE one_isReal)) h1l]
        exact (XREAL_1.th44 one_isReal hx zero_lt_one).1)
    (by rw [(lm2 he h10).2, (EUCLID.th52 FUNCT_3.one ∅).2, sub_zero_c (coord2_isReal he)]; exact XXREAL_0.le_refl (realE (coord2_isReal he)))

/-- `GOBOARD6:59` (`Th59`): `cell(G, len G, width G)` center to `G*(len G, width G) + |[1, 0]|`. -/
theorem th59 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) :
    TOPREAL1.LSeg2
      (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) (EUCLID.point2 FUNCT_3.one FUNCT_3.one))
      (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) (EUCLID.point2 FUNCT_3.one ∅)) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) (MATRIX_1.width G)) ∪
      TARSKI.singleton (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) (EUCLID.point2 FUNCT_3.one ∅)) := by
  have ⟨h1l, h1w⟩ := goBoard_pos hG; have hlN := FINSEQ_1.len_isNatural hG.1.1.1; have hwN := MATRIX_1.width_isNatural G
  have hp_in := th37 hG; rw [th22 hG] at hp_in ⊢
  have he := entry_mem_TR2 hG hlN hwN h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) h1w (XXREAL_0.le_refl (realE (nat_isReal hwN)))
  have h10 := EUCLID.point2_mem_TOP_REAL_2 one_isReal zero_isReal
  have hx := coord1_isReal (entry_mem_TR2 hG hlN one_isNat h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hy := coord2_isReal (entry_mem_TR2 hG one_isNat hwN (XXREAL_0.le_refl (realE one_isReal)) h1l h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))))
  exact lseg2_in_ur hx hy hp_in (vadd_mem he h10)
    (by rw [(lm1 he h10).1, (EUCLID.th52 FUNCT_3.one ∅).1,
            GOBOARD5.th2 hG.1 hG.2.2.1 hlN hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1l (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
        exact (XREAL_1.th29 one_isReal hx zero_lt_one).1)
    (by rw [(lm1 he h10).2, (EUCLID.th52 FUNCT_3.one ∅).2, add_zero_c (coord2_isReal he),
            GOBOARD5.th1 hG.1 hG.2.2.2.1 hlN hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1l (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
        exact XXREAL_0.le_refl (realE hy))

/-- `GOBOARD6:60` (`Th60`): `cell(G, 0, 0)` center to `G*(1, 1) - |[0, 1]|`. -/
theorem th60 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) :
    TOPREAL1.LSeg2
      (vsub (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) (EUCLID.point2 FUNCT_3.one FUNCT_3.one))
      (vsub (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) (EUCLID.point2 ∅ FUNCT_3.one)) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})) ∪
      TARSKI.singleton (vsub (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) (EUCLID.point2 ∅ FUNCT_3.one)) := by
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have hp_in := th36 hG; rw [th18 hG] at hp_in ⊢
  have he := entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w
  have h01 := EUCLID.point2_mem_TOP_REAL_2 zero_isReal one_isReal
  exact lseg2_in_ll (coord1_isReal he) (coord2_isReal he) hp_in (vsub_mem he h01)
    (by rw [(lm2 he h01).1, (EUCLID.th52 ∅ FUNCT_3.one).1, sub_zero_c (coord1_isReal he)]; exact XXREAL_0.le_refl (realE (coord1_isReal he)))
    (by rw [(lm2 he h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2]; exact (XREAL_1.th44 one_isReal (coord2_isReal he) zero_lt_one).1)

/-- `GOBOARD6:61` (`Th61`): `cell(G, len G, 0)` center to `G*(len G, 1) - |[0, 1]|`. -/
theorem th61 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) :
    TOPREAL1.LSeg2
      (vadd (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) (EUCLID.point2 FUNCT_3.one (XCMPLX_0.neg FUNCT_3.one)))
      (vsub (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) (EUCLID.point2 ∅ FUNCT_3.one)) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) (∅ : TarskiSet.{u})) ∪
      TARSKI.singleton (vsub (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) (EUCLID.point2 ∅ FUNCT_3.one)) := by
  have ⟨h1l, h1w⟩ := goBoard_pos hG; have hlN := FINSEQ_1.len_isNatural hG.1.1.1
  have hp_in := th39 hG; rw [th21 hG] at hp_in ⊢
  have he := entry_mem_TR2 hG hlN one_isNat h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) (XXREAL_0.le_refl (realE one_isReal)) h1w
  have h01 := EUCLID.point2_mem_TOP_REAL_2 zero_isReal one_isReal
  have hy := coord2_isReal (entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w)
  exact lseg2_in_lr (coord1_isReal he) hy hp_in (vsub_mem he h01)
    (by rw [(lm2 he h01).1, (EUCLID.th52 ∅ FUNCT_3.one).1, sub_zero_c (coord1_isReal he)]; exact XXREAL_0.le_refl (realE (coord1_isReal he)))
    (by rw [(lm2 he h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2,
            GOBOARD5.th1 hG.1 hG.2.2.2.1 hlN one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1l (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
        exact (XREAL_1.th44 one_isReal hy zero_lt_one).1)

/-- `GOBOARD6:62` (`Th62`): `cell(G, 0, width G)` center to `G*(1, width G) + |[0, 1]|`. -/
theorem th62 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) :
    TOPREAL1.LSeg2
      (vadd (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) (EUCLID.point2 (XCMPLX_0.neg FUNCT_3.one) FUNCT_3.one))
      (vadd (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) (EUCLID.point2 ∅ FUNCT_3.one)) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) (MATRIX_1.width G)) ∪
      TARSKI.singleton (vadd (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) (EUCLID.point2 ∅ FUNCT_3.one)) := by
  have ⟨h1l, h1w⟩ := goBoard_pos hG; have hwN := MATRIX_1.width_isNatural G
  have hp_in := th38 hG; rw [th19 hG] at hp_in ⊢
  have he := entry_mem_TR2 hG one_isNat hwN (XXREAL_0.le_refl (realE one_isReal)) h1l h1w (XXREAL_0.le_refl (realE (nat_isReal hwN)))
  have h01 := EUCLID.point2_mem_TOP_REAL_2 zero_isReal one_isReal
  have hx := coord1_isReal (entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w)
  exact lseg2_in_ul hx (coord2_isReal he) hp_in (vadd_mem he h01)
    (by rw [(lm1 he h01).1, (EUCLID.th52 ∅ FUNCT_3.one).1, add_zero_c (coord1_isReal he),
            GOBOARD5.th2 hG.1 hG.2.2.1 one_isNat hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) (XXREAL_0.le_refl (realE one_isReal)) h1l]
        exact XXREAL_0.le_refl (realE hx))
    (by rw [(lm1 he h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2]; exact (XREAL_1.th29 one_isReal (coord2_isReal he) zero_lt_one).1)

/-- `GOBOARD6:63` (`Th63`): `cell(G, len G, width G)` center to `G*(len G, width G) + |[0, 1]|`. -/
theorem th63 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) :
    TOPREAL1.LSeg2
      (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) (EUCLID.point2 FUNCT_3.one FUNCT_3.one))
      (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) (EUCLID.point2 ∅ FUNCT_3.one)) ⊆
    TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) (MATRIX_1.width G)) ∪
      TARSKI.singleton (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) (EUCLID.point2 ∅ FUNCT_3.one)) := by
  have ⟨h1l, h1w⟩ := goBoard_pos hG; have hlN := FINSEQ_1.len_isNatural hG.1.1.1; have hwN := MATRIX_1.width_isNatural G
  have hp_in := th37 hG; rw [th22 hG] at hp_in ⊢
  have he := entry_mem_TR2 hG hlN hwN h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) h1w (XXREAL_0.le_refl (realE (nat_isReal hwN)))
  have h01 := EUCLID.point2_mem_TOP_REAL_2 zero_isReal one_isReal
  have hx := coord1_isReal (entry_mem_TR2 hG hlN one_isNat h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hy := coord2_isReal (entry_mem_TR2 hG one_isNat hwN (XXREAL_0.le_refl (realE one_isReal)) h1l h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))))
  exact lseg2_in_ur hx hy hp_in (vadd_mem he h01)
    (by rw [(lm1 he h01).1, (EUCLID.th52 ∅ FUNCT_3.one).1, add_zero_c (coord1_isReal he),
            GOBOARD5.th2 hG.1 hG.2.2.1 hlN hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1l (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
        exact XXREAL_0.le_refl (realE hx))
    (by rw [(lm1 he h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2,
            GOBOARD5.th1 hG.1 hG.2.2.2.1 hlN hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1l (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
        exact (XREAL_1.th29 one_isReal hy zero_lt_one).1)

/-! ## Section 4: Adjacent Cell-Center Segments (`Th64`–`Th81`), Cell-Interior Intersections (`Th82`–`Th90`), and Closure Criteria (`Th91`–`Th93`) -/

private theorem lseg2_comm {p1 p2 : TarskiSet.{u}}
    (hp1 : p1 ∈ TR2.carrier) (hp2 : p2 ∈ TR2.carrier) :
    TOPREAL1.LSeg2 p1 p2 = TOPREAL1.LSeg2 p2 p1 := by
  have hRLS := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
  have hsub : ∀ u v, u ∈ TR2.carrier → v ∈ TR2.carrier →
      TOPREAL1.LSeg2 u v ⊆ TOPREAL1.LSeg2 v u := by
    intro u v hu hv z hz
    obtain ⟨r, hr, h0, h1, rfl⟩ := (RLTOPSP1.LSeg_mem hRLS.1 hu hv).mp hz
    have h1r := XREAL_0.sub_isReal one_isReal hr
    have h1r0 : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_3.one -ᶜ r := XREAL_1.th48 hr one_isReal h1
    have h1r1 : FUNCT_3.one -ᶜ r ≤ᵉ FUNCT_3.one := XREAL_1.th43 hr one_isReal h0
    have h11r : FUNCT_3.one -ᶜ (FUNCT_3.one -ᶜ r) = r := XCMPLX_1.th18 (realC one_isReal) (realC hr)
    refine (RLTOPSP1.LSeg_mem hRLS.1 hv hu).mpr ⟨FUNCT_3.one -ᶜ r, h1r, h1r0, h1r1, ?_⟩
    rw [h11r]
    have hneE : ¬ XBOOLE_0.isEmpty (EUCLID.TOP_REAL CARD_1.num2 EUCLID.two_isNatural).toAddMagma.carrier :=
      fun he => he ⟨u, hu⟩
    have hm1 : STRUCT_0.isElement (RLVECT_1.smul (EUCLID.TOP_REAL CARD_1.num2 EUCLID.two_isNatural).toRLSStruct (FUNCT_3.one -ᶜ r) u) (EUCLID.TOP_REAL CARD_1.num2 EUCLID.two_isNatural).toAddMagma.toOneSorted :=
      Or.inr ⟨hneE, FUNCT_2.th5 (EUCLID.TOP_REAL CARD_1.num2 EUCLID.two_isNatural).toRLSStruct.Mult_isFunctionOf hRLS.1 (ZFMISC_1.th87.mpr ⟨h1r, hu⟩)⟩
    have hm2 : STRUCT_0.isElement (RLVECT_1.smul (EUCLID.TOP_REAL CARD_1.num2 EUCLID.two_isNatural).toRLSStruct r v) (EUCLID.TOP_REAL CARD_1.num2 EUCLID.two_isNatural).toAddMagma.toOneSorted :=
      Or.inr ⟨hneE, FUNCT_2.th5 (EUCLID.TOP_REAL CARD_1.num2 EUCLID.two_isNatural).toRLSStruct.Mult_isFunctionOf hRLS.1 (ZFMISC_1.th87.mpr ⟨hr, hv⟩)⟩
    exact hRLS.2.1 _ _ hm1 hm2
  exact XBOOLE_0.def10.mpr ⟨hsub p1 p2 hp1 hp2, hsub p2 p1 hp2 hp1⟩

private theorem lseg2_left_mem {p1 p2 : TarskiSet.{u}}
    (hp1 : p1 ∈ TR2.carrier) (hp2 : p2 ∈ TR2.carrier) :
    p1 ∈ TOPREAL1.LSeg2 p1 p2 := by
  have hneC : TR2.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty p1 (h ▸ hp1)
  refine (RLTOPSP1.LSeg_mem hneC hp1 hp2).mpr ⟨∅, zero_isReal, XXREAL_0.le_refl (realE zero_isReal), zero_lt_one.1, ?_⟩
  rw [sub_zero_c one_isReal]
  change p1 = vadd (vsmul FUNCT_3.one p1) (vsmul ∅ p2)
  have hmem := vadd_mem (vsmul_mem one_isReal hp1) (vsmul_mem zero_isReal hp2)
  have hc := lm1 (vsmul_mem one_isReal hp1) (vsmul_mem zero_isReal hp2)
  rw [(lm3 one_isReal hp1).1, (lm3 zero_isReal hp2).1, one_mul_c (coord1_isReal hp1),
      zero_mul_c (coord1_isReal hp2), add_zero_c (coord1_isReal hp1),
      (lm3 one_isReal hp1).2, (lm3 zero_isReal hp2).2, one_mul_c (coord2_isReal hp1),
      zero_mul_c (coord2_isReal hp2), add_zero_c (coord2_isReal hp1)] at hc
  rw [EUCLID.th53 hmem, hc.1, hc.2, ← EUCLID.th53 hp1]

private theorem lseg2_right_mem {p1 p2 : TarskiSet.{u}}
    (hp1 : p1 ∈ TR2.carrier) (hp2 : p2 ∈ TR2.carrier) :
    p2 ∈ TOPREAL1.LSeg2 p1 p2 := by
  rw [lseg2_comm hp1 hp2]; exact lseg2_left_mem hp2 hp1

private theorem lseg2_split_union {a b m A B : TarskiSet.{u}}
    (ha : a ∈ TR2.carrier) (hb : b ∈ TR2.carrier) (hm : m ∈ TR2.carrier)
    (hmin : m ∈ TOPREAL1.LSeg2 a b)
    (hA : TOPREAL1.LSeg2 a m ⊆ A ∪ TARSKI.singleton m)
    (hB : TOPREAL1.LSeg2 b m ⊆ B ∪ TARSKI.singleton m) :
    TOPREAL1.LSeg2 a b ⊆ (A ∪ B) ∪ TARSKI.singleton m := by
  intro z hz
  change z ∈ TOPREAL1.LSegN CARD_1.num2 EUCLID.two_isNatural a b at hz
  rw [TOPREAL1.th5 EUCLID.two_isNatural hm ha hb hmin] at hz
  rcases (XBOOLE_0.def3 _ _ _).mp hz with hz1 | hz2
  · rcases (XBOOLE_0.def3 _ _ _).mp (hA z hz1) with h | h
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def3 _ _ _).mpr (Or.inl h)))
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr h)
  · change z ∈ TOPREAL1.LSeg2 m b at hz2
    rw [lseg2_comm hm hb] at hz2
    rcases (XBOOLE_0.def3 _ _ _).mp (hB z hz2) with h | h
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def3 _ _ _).mpr (Or.inr h)))
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr h)

private theorem mem_lseg2_vert_asc {a b m : TarskiSet.{u}}
    (ha : a ∈ TR2.carrier) (hb : b ∈ TR2.carrier) (hm : m ∈ TR2.carrier)
    (hx1 : EUCLID.coord1 a = EUCLID.coord1 m) (hx2 : EUCLID.coord1 b = EUCLID.coord1 m)
    (hy1 : EUCLID.coord2 a ≤ᵉ EUCLID.coord2 m) (hy2 : EUCLID.coord2 m ≤ᵉ EUCLID.coord2 b) :
    m ∈ TOPREAL1.LSeg2 a b := by
  have hle := XXREAL_0.th2 (realE (coord2_isReal ha)) (realE (coord2_isReal hm)) (realE (coord2_isReal hb)) hy1 hy2
  have hsep := TOPREAL3.th9 (coord1_isReal hm) (coord2_isReal ha) (coord2_isReal hb) hle
  have ha_eq : EUCLID.point2 (EUCLID.coord1 m) (EUCLID.coord2 a) = a := by
    rw [← hx1]; exact (EUCLID.th53 ha).symm
  have hb_eq : EUCLID.point2 (EUCLID.coord1 m) (EUCLID.coord2 b) = b := by
    rw [← hx2]; exact (EUCLID.th53 hb).symm
  rw [ha_eq, hb_eq] at hsep
  rw [← hsep]; exact (AXIOMS.sep_iff _ _ _).mpr ⟨hm, rfl, hy1, hy2⟩

private theorem mem_lseg2_vert_desc {a b m : TarskiSet.{u}}
    (ha : a ∈ TR2.carrier) (hb : b ∈ TR2.carrier) (hm : m ∈ TR2.carrier)
    (hx1 : EUCLID.coord1 a = EUCLID.coord1 m) (hx2 : EUCLID.coord1 b = EUCLID.coord1 m)
    (hy1 : EUCLID.coord2 b ≤ᵉ EUCLID.coord2 m) (hy2 : EUCLID.coord2 m ≤ᵉ EUCLID.coord2 a) :
    m ∈ TOPREAL1.LSeg2 a b := by
  rw [lseg2_comm ha hb]; exact mem_lseg2_vert_asc hb ha hm hx2 hx1 hy1 hy2

private theorem mem_lseg2_horiz_asc {a b m : TarskiSet.{u}}
    (ha : a ∈ TR2.carrier) (hb : b ∈ TR2.carrier) (hm : m ∈ TR2.carrier)
    (hy1 : EUCLID.coord2 a = EUCLID.coord2 m) (hy2 : EUCLID.coord2 b = EUCLID.coord2 m)
    (hx1 : EUCLID.coord1 a ≤ᵉ EUCLID.coord1 m) (hx2 : EUCLID.coord1 m ≤ᵉ EUCLID.coord1 b) :
    m ∈ TOPREAL1.LSeg2 a b := by
  have hle := XXREAL_0.th2 (realE (coord1_isReal ha)) (realE (coord1_isReal hm)) (realE (coord1_isReal hb)) hx1 hx2
  have hsep := TOPREAL3.th10 (coord2_isReal hm) (coord1_isReal ha) (coord1_isReal hb) hle
  have ha_eq : EUCLID.point2 (EUCLID.coord1 a) (EUCLID.coord2 m) = a := by
    rw [← hy1]; exact (EUCLID.th53 ha).symm
  have hb_eq : EUCLID.point2 (EUCLID.coord1 b) (EUCLID.coord2 m) = b := by
    rw [← hy2]; exact (EUCLID.th53 hb).symm
  rw [ha_eq, hb_eq] at hsep
  rw [← hsep]; exact (AXIOMS.sep_iff _ _ _).mpr ⟨hm, rfl, hx1, hx2⟩

private theorem mem_lseg2_horiz_desc {a b m : TarskiSet.{u}}
    (ha : a ∈ TR2.carrier) (hb : b ∈ TR2.carrier) (hm : m ∈ TR2.carrier)
    (hy1 : EUCLID.coord2 a = EUCLID.coord2 m) (hy2 : EUCLID.coord2 b = EUCLID.coord2 m)
    (hx1 : EUCLID.coord1 b ≤ᵉ EUCLID.coord1 m) (hx2 : EUCLID.coord1 m ≤ᵉ EUCLID.coord1 a) :
    m ∈ TOPREAL1.LSeg2 a b := by
  rw [lseg2_comm ha hb]; exact mem_lseg2_horiz_asc hb ha hm hy2 hy1 hx1 hx2

private theorem pred_nat_add_one {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h1lt : (FUNCT_3.one : TarskiSet.{u}) <ᵉ n) :
    ORDINAL1.isNatural (n -ᶜ FUNCT_3.one) ∧
    (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n -ᶜ FUNCT_3.one ∧
    (n -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = n ∧
    n -ᶜ FUNCT_3.one <ᵉ n := by
  have hpN := NAT_1.th21 one_isNat hn h1lt.1
  have heq : (n -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = n := (XCMPLX_1.th27 (realC (nat_isReal hn)) (realC one_isReal)).symm
  have hne0 : n -ᶜ FUNCT_3.one ≠ (∅ : TarskiSet.{u}) := fun h0 => h1lt.2 (by rw [h0, zero_add_c one_isReal] at heq; exact heq)
  exact ⟨hpN, one_le_of_pos_nat hpN hne0, heq, by have hlt := lt_succ_nat hpN; rwa [heq] at hlt⟩

/-- `GOBOARD6:64` (`Th64`): segment between vertically adjacent interior cell centers. -/
theorem th64 {G i j : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hj1w : j +ᶜ FUNCT_3.one <ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2
      (vsmul half (vadd (MATRIX_1.entry G i j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one))))
      (vsmul half (vadd (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ CARD_1.num2)))) ⊆
    (TOPS_1.Int TR2_top (GOBOARD5.cell G i j) ∪ TOPS_1.Int TR2_top (GOBOARD5.cell G i (j +ᶜ FUNCT_3.one))) ∪
      TARSKI.singleton (vsmul half (vadd (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)))) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat; have hj1N := NAT_1.add_isNatural hj one_isNat
  have hj2_eq : j +ᶜ CARD_1.num2 = (j +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
    rw [← one_add_one, XCMPLX_1.th1 (realC (nat_isReal hj)) (realC one_isReal) (realC one_isReal)]
  rw [hj2_eq]
  have hwN := MATRIX_1.width_isNatural G; have hlN := FINSEQ_1.len_isNatural hG.1.1.1
  have hi1l := nat_succ_le_of_lt hi hlN hil
  have hjw := lt_of_lt_of_le (nat_isReal hj) (nat_isReal hj1N) (nat_isReal hwN) (lt_succ_nat hj) hj1w.1
  have hj2w := nat_succ_le_of_lt hj1N hwN hj1w
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have ha_in := th31 hG hi hj h1i hi1l h1j hj1w.1; rw [th26 hG hi hj h1i hil h1j hjw] at ha_in
  have hb_in := th31 hG hi hj1N h1i hi1l (one_le_succ_nat hj) hj2w; rw [th26 hG hi hj1N h1i hil (one_le_succ_nat hj) hj1w] at hb_in
  have ha := ((AXIOMS.sep_iff _ _ _).mp ha_in).1
  have hb := ((AXIOMS.sep_iff _ _ _).mp hb_in).1
  have he0 := entry_mem_TR2 hG hi hj1N h1i hil.1 (one_le_succ_nat hj) hj1w.1
  have he1 := entry_mem_TR2 hG hi1N hj1N (one_le_succ_nat hi) hi1l (one_le_succ_nat hj) hj1w.1
  have hm := vsmul_mem half_isReal (vadd_mem he0 he1)
  have hax : EUCLID.coord1 (vsmul half (vadd (MATRIX_1.entry G i j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)))) =
      half *ᶜ (EUCLID.coord1 (MATRIX_1.entry G i FUNCT_3.one) +ᶜ EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one)) := by
    have hp0 := entry_mem_TR2 hG hi hj h1i hil.1 h1j hjw.1
    rw [(lm3 half_isReal (vadd_mem hp0 he1)).1, (lm1 hp0 he1).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi hj h1j hjw.1 h1i hil.1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi1N hj1N (one_le_succ_nat hj) hj1w.1 (one_le_succ_nat hi) hi1l]
  have hbx : EUCLID.coord1 (vsmul half (vadd (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) ((j +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one)))) =
      half *ᶜ (EUCLID.coord1 (MATRIX_1.entry G i FUNCT_3.one) +ᶜ EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one)) := by
    have hp1 := entry_mem_TR2 hG hi1N (NAT_1.add_isNatural hj1N one_isNat) (one_le_succ_nat hi) hi1l (one_le_succ_nat hj1N) hj2w
    rw [(lm3 half_isReal (vadd_mem he0 hp1)).1, (lm1 he0 hp1).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi hj1N (one_le_succ_nat hj) hj1w.1 h1i hil.1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi1N (NAT_1.add_isNatural hj1N one_isNat) (one_le_succ_nat hj1N) hj2w (one_le_succ_nat hi) hi1l]
  have hmx : EUCLID.coord1 (vsmul half (vadd (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)))) =
      half *ᶜ (EUCLID.coord1 (MATRIX_1.entry G i FUNCT_3.one) +ᶜ EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one)) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).1, (lm1 he0 he1).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi hj1N (one_le_succ_nat hj) hj1w.1 h1i hil.1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi1N hj1N (one_le_succ_nat hj) hj1w.1 (one_le_succ_nat hi) hi1l]
  have hmy : EUCLID.coord2 (vsmul half (vadd (MATRIX_1.entry G i (j +ᶜ FUNCT_3.one)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)))) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).2, (lm1 he0 he1).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi hj1N (one_le_succ_nat hj) hj1w.1 h1i hil.1,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N hj1N (one_le_succ_nat hj) hj1w.1 (one_le_succ_nat hi) hi1l,
        half_mul_two_same (coord2_isReal (entry_mem_TR2 hG one_isNat hj1N (XXREAL_0.le_refl (realE one_isReal)) h1l (one_le_succ_nat hj) hj1w.1))]
  exact lseg2_split_union ha hb hm
    (mem_lseg2_vert_asc ha hb hm (hax.trans hmx.symm) (hbx.trans hmx.symm)
      (by rw [hmy]; exact ((AXIOMS.sep_iff _ _ _).mp ha_in).2.2.2.1)
      (by rw [hmy]; exact ((AXIOMS.sep_iff _ _ _).mp hb_in).2.2.1.1))
    (th41 hG hi hj h1i hil h1j hjw) (th43 hG hi hj1N h1i hil (one_le_succ_nat hj) hj1w)

/-- `GOBOARD6:65` (`Th65`): segment between horizontally adjacent interior cell centers. -/
theorem th65 {G i j : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hi1l : i +ᶜ FUNCT_3.one <ᵉ FINSEQ_1.len G) :
    TOPREAL1.LSeg2
      (vsmul half (vadd (MATRIX_1.entry G i j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one))))
      (vsmul half (vadd (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j) (MATRIX_1.entry G (i +ᶜ CARD_1.num2) (j +ᶜ FUNCT_3.one)))) ⊆
    (TOPS_1.Int TR2_top (GOBOARD5.cell G i j) ∪ TOPS_1.Int TR2_top (GOBOARD5.cell G (i +ᶜ FUNCT_3.one) j)) ∪
      TARSKI.singleton (vsmul half (vadd (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)))) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat; have hj1N := NAT_1.add_isNatural hj one_isNat
  have hi2_eq : i +ᶜ CARD_1.num2 = (i +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
    rw [← one_add_one, XCMPLX_1.th1 (realC (nat_isReal hi)) (realC one_isReal) (realC one_isReal)]
  rw [hi2_eq]
  have hwN := MATRIX_1.width_isNatural G; have hlN := FINSEQ_1.len_isNatural hG.1.1.1
  have hj1w := nat_succ_le_of_lt hj hwN hjw
  have hil := lt_of_lt_of_le (nat_isReal hi) (nat_isReal hi1N) (nat_isReal hlN) (lt_succ_nat hi) hi1l.1
  have hi2l := nat_succ_le_of_lt hi1N hlN hi1l
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have ha_in := th31 hG hi hj h1i hi1l.1 h1j hj1w; rw [th26 hG hi hj h1i hil h1j hjw] at ha_in
  have hb_in := th31 hG hi1N hj (one_le_succ_nat hi) hi2l h1j hj1w; rw [th26 hG hi1N hj (one_le_succ_nat hi) hi1l h1j hjw] at hb_in
  have ha := ((AXIOMS.sep_iff _ _ _).mp ha_in).1
  have hb := ((AXIOMS.sep_iff _ _ _).mp hb_in).1
  have he0 := entry_mem_TR2 hG hi1N hj (one_le_succ_nat hi) hi1l.1 h1j hjw.1
  have he1 := entry_mem_TR2 hG hi1N hj1N (one_le_succ_nat hi) hi1l.1 (one_le_succ_nat hj) hj1w
  have hm := vsmul_mem half_isReal (vadd_mem he0 he1)
  have hay : EUCLID.coord2 (vsmul half (vadd (MATRIX_1.entry G i j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)))) =
      half *ᶜ (EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one j) +ᶜ EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one))) := by
    have hp0 := entry_mem_TR2 hG hi hj h1i hil.1 h1j hjw.1
    rw [(lm3 half_isReal (vadd_mem hp0 he1)).2, (lm1 hp0 he1).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi hj h1j hjw.1 h1i hil.1,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N hj1N (one_le_succ_nat hj) hj1w (one_le_succ_nat hi) hi1l.1]
  have hby : EUCLID.coord2 (vsmul half (vadd (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j) (MATRIX_1.entry G ((i +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)))) =
      half *ᶜ (EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one j) +ᶜ EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one))) := by
    have hp1 := entry_mem_TR2 hG (NAT_1.add_isNatural hi1N one_isNat) hj1N (one_le_succ_nat hi1N) hi2l (one_le_succ_nat hj) hj1w
    rw [(lm3 half_isReal (vadd_mem he0 hp1)).2, (lm1 he0 hp1).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N hj h1j hjw.1 (one_le_succ_nat hi) hi1l.1,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 (NAT_1.add_isNatural hi1N one_isNat) hj1N (one_le_succ_nat hj) hj1w (one_le_succ_nat hi1N) hi2l]
  have hmy : EUCLID.coord2 (vsmul half (vadd (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)))) =
      half *ᶜ (EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one j) +ᶜ EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one))) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).2, (lm1 he0 he1).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N hj h1j hjw.1 (one_le_succ_nat hi) hi1l.1,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N hj1N (one_le_succ_nat hj) hj1w (one_le_succ_nat hi) hi1l.1]
  have hmx : EUCLID.coord1 (vsmul half (vadd (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)))) =
      EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).1, (lm1 he0 he1).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi1N hj h1j hjw.1 (one_le_succ_nat hi) hi1l.1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi1N hj1N (one_le_succ_nat hj) hj1w (one_le_succ_nat hi) hi1l.1,
        half_mul_two_same (coord1_isReal (entry_mem_TR2 hG hi1N one_isNat (one_le_succ_nat hi) hi1l.1 (XXREAL_0.le_refl (realE one_isReal)) h1w))]
  exact lseg2_split_union ha hb hm
    (mem_lseg2_horiz_asc ha hb hm (hay.trans hmy.symm) (hby.trans hmy.symm)
      (by rw [hmx]; exact ((AXIOMS.sep_iff _ _ _).mp ha_in).2.1.2.1)
      (by rw [hmx]; exact ((AXIOMS.sep_iff _ _ _).mp hb_in).2.1.1.1))
    (th42 hG hi hj h1i hil h1j hjw) (th40 hG hi1N hj (one_le_succ_nat hi) hi1l h1j hjw)

/-- `GOBOARD6:66` (`Th66`): bottom-border cell `(i, 0)` to interior cell `(i, 1)`. -/
theorem th66 {G i : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G)
    (h1w : (FUNCT_3.one : TarskiSet.{u}) <ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2
      (vsub (vsmul half (vadd (MATRIX_1.entry G i FUNCT_3.one) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one))) (EUCLID.point2 ∅ FUNCT_3.one))
      (vsmul half (vadd (MATRIX_1.entry G i FUNCT_3.one) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) CARD_1.num2))) ⊆
    (TOPS_1.Int TR2_top (GOBOARD5.cell G i (∅ : TarskiSet.{u})) ∪ TOPS_1.Int TR2_top (GOBOARD5.cell G i FUNCT_3.one)) ∪
      TARSKI.singleton (vsmul half (vadd (MATRIX_1.entry G i FUNCT_3.one) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one))) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat; have hlN := FINSEQ_1.len_isNatural hG.1.1.1; have hwN := MATRIX_1.width_isNatural G
  have hi1l := nat_succ_le_of_lt hi hlN hil
  have h2w : (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one ≤ᵉ MATRIX_1.width G := nat_succ_le_of_lt one_isNat hwN h1w
  have ⟨h1l, _⟩ := goBoard_pos hG
  rw [← one_add_one]
  have ha_in := th33 hG hi h1i hi1l; rw [th24 hG hi h1i hil] at ha_in
  have hb_in := th31 hG hi one_isNat h1i hi1l (XXREAL_0.le_refl (realE one_isReal)) h2w
  rw [th26 hG hi one_isNat h1i hil (XXREAL_0.le_refl (realE one_isReal)) h1w] at hb_in
  have ha := ((AXIOMS.sep_iff _ _ _).mp ha_in).1; have hb := ((AXIOMS.sep_iff _ _ _).mp hb_in).1
  have he0 := entry_mem_TR2 hG hi one_isNat h1i hil.1 (XXREAL_0.le_refl (realE one_isReal)) h1w.1
  have he1 := entry_mem_TR2 hG hi1N one_isNat (one_le_succ_nat hi) hi1l (XXREAL_0.le_refl (realE one_isReal)) h1w.1
  have he2 := entry_mem_TR2 hG hi1N EUCLID.two_isNatural (one_le_succ_nat hi) hi1l (by rw [← one_add_one]; exact one_le_succ_nat one_isNat) (by rw [← one_add_one]; exact h2w)
  have hm := vsmul_mem half_isReal (vadd_mem he0 he1)
  have h01 := EUCLID.point2_mem_TOP_REAL_2 zero_isReal one_isReal
  have hax : EUCLID.coord1 (vsub (vsmul half (vadd (MATRIX_1.entry G i FUNCT_3.one) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one))) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord1 (vsmul half (vadd (MATRIX_1.entry G i FUNCT_3.one) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one))) := by
    rw [(lm2 hm h01).1, (EUCLID.th52 ∅ FUNCT_3.one).1, sub_zero_c (coord1_isReal hm)]
  have hbx : EUCLID.coord1 (vsmul half (vadd (MATRIX_1.entry G i FUNCT_3.one) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (FUNCT_3.one +ᶜ FUNCT_3.one)))) =
      EUCLID.coord1 (vsmul half (vadd (MATRIX_1.entry G i FUNCT_3.one) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one))) := by
    have he2' : MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (FUNCT_3.one +ᶜ FUNCT_3.one) ∈ TR2.carrier := by rwa [one_add_one]
    rw [(lm3 half_isReal (vadd_mem he0 he2')).1, (lm1 he0 he2').1, (lm3 half_isReal (vadd_mem he0 he1)).1, (lm1 he0 he1).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi1N (NAT_1.add_isNatural one_isNat one_isNat) (one_le_succ_nat one_isNat) h2w (one_le_succ_nat hi) hi1l]
  have hmy : EUCLID.coord2 (vsmul half (vadd (MATRIX_1.entry G i FUNCT_3.one) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one))) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).2, (lm1 he0 he1).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w.1 h1i hil.1,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w.1 (one_le_succ_nat hi) hi1l,
        half_mul_two_same (coord2_isReal (entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w.1))]
  exact lseg2_split_union ha hb hm
    (mem_lseg2_vert_asc ha hb hm hax hbx
      (by rw [hmy]; exact ((AXIOMS.sep_iff _ _ _).mp ha_in).2.2.1)
      (by rw [hmy]; exact ((AXIOMS.sep_iff _ _ _).mp hb_in).2.2.1.1))
    (th46 hG hi h1i hil) (th43 hG hi one_isNat h1i hil (XXREAL_0.le_refl (realE one_isReal)) h1w)

/-- `GOBOARD6:67` (`Th67`): top-border cell `(i, width G)` to interior cell `(i, width G - 1)`. -/
theorem th67 {G i : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hil : i <ᵉ FINSEQ_1.len G)
    (h1w : (FUNCT_3.one : TarskiSet.{u}) <ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2
      (vadd (vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)))) (EUCLID.point2 ∅ FUNCT_3.one))
      (vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G -ᶜ FUNCT_3.one)))) ⊆
    (TOPS_1.Int TR2_top (GOBOARD5.cell G i (MATRIX_1.width G -ᶜ FUNCT_3.one)) ∪ TOPS_1.Int TR2_top (GOBOARD5.cell G i (MATRIX_1.width G))) ∪
      TARSKI.singleton (vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)))) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat; have hlN := FINSEQ_1.len_isNatural hG.1.1.1; have hwN := MATRIX_1.width_isNatural G
  have hi1l := nat_succ_le_of_lt hi hlN hil
  have ⟨hjpN, h1jp, hjp_eq, hjplt⟩ := pred_nat_add_one hwN h1w
  have ⟨h1l, _⟩ := goBoard_pos hG
  have ha_in := th32 hG hi h1i hi1l; rw [th25 hG hi h1i hil] at ha_in
  have hb_in := th31 hG hi hjpN h1i hi1l h1jp (by rw [hjp_eq]; exact XXREAL_0.le_refl (realE (nat_isReal hwN)))
  rw [th26 hG hi hjpN h1i hil h1jp hjplt] at hb_in
  have hpar := th11 hG hi hjpN h1i hil h1jp hjplt
  rw [hjp_eq] at hpar
  have hswap : vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G -ᶜ FUNCT_3.one))) =
      vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G -ᶜ FUNCT_3.one)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G))) := by
    rw [hpar]
  rw [hswap]
  have ha := ((AXIOMS.sep_iff _ _ _).mp ha_in).1; have hb : vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G -ᶜ FUNCT_3.one)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G))) ∈ TR2.carrier := by
    have h := ((AXIOMS.sep_iff _ _ _).mp hb_in).1; rwa [hjp_eq] at h
  have he0 := entry_mem_TR2 hG hi hwN h1i hil.1 h1w.1 (XXREAL_0.le_refl (realE (nat_isReal hwN)))
  have he1 := entry_mem_TR2 hG hi1N hwN (one_le_succ_nat hi) hi1l h1w.1 (XXREAL_0.le_refl (realE (nat_isReal hwN)))
  have hep := entry_mem_TR2 hG hi hjpN h1i hil.1 h1jp hjplt.1
  have hm := vsmul_mem half_isReal (vadd_mem he0 he1)
  have h01 := EUCLID.point2_mem_TOP_REAL_2 zero_isReal one_isReal
  have hax : EUCLID.coord1 (vadd (vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)))) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord1 (vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)))) := by
    rw [(lm1 hm h01).1, (EUCLID.th52 ∅ FUNCT_3.one).1, add_zero_c (coord1_isReal hm)]
  have hbx : EUCLID.coord1 (vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G -ᶜ FUNCT_3.one)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)))) =
      EUCLID.coord1 (vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)))) := by
    rw [(lm3 half_isReal (vadd_mem hep he1)).1, (lm1 hep he1).1, (lm3 half_isReal (vadd_mem he0 he1)).1, (lm1 he0 he1).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi hjpN h1jp hjplt.1 h1i hil.1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hi hwN h1w.1 (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1i hil.1]
  have hmy : EUCLID.coord2 (vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)))) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).2, (lm1 he0 he1).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi hwN h1w.1 (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1i hil.1,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N hwN h1w.1 (XXREAL_0.le_refl (realE (nat_isReal hwN))) (one_le_succ_nat hi) hi1l,
        half_mul_two_same (coord2_isReal (entry_mem_TR2 hG one_isNat hwN (XXREAL_0.le_refl (realE one_isReal)) h1l h1w.1 (XXREAL_0.le_refl (realE (nat_isReal hwN)))))]
  rw [XBOOLE_0.union_comm (TOPS_1.Int TR2_top (GOBOARD5.cell G i (MATRIX_1.width G -ᶜ FUNCT_3.one)))]
  have h41 := th41 hG hi hjpN h1i hil h1jp hjplt
  rw [hjp_eq] at h41 hb_in
  exact lseg2_split_union ha hb hm
    (mem_lseg2_vert_desc ha hb hm hax hbx
      (by rw [hmy]; exact ((AXIOMS.sep_iff _ _ _).mp hb_in).2.2.2.1)
      (by rw [hmy]; exact ((AXIOMS.sep_iff _ _ _).mp ha_in).2.2.1))
    (th47 hG hi h1i hil) h41

/-- `GOBOARD6:68` (`Th68`): left-border cell `(0, j)` to interior cell `(1, j)`. -/
theorem th68 {G j : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hj : ORDINAL1.isNatural j) (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G)
    (h1l : (FUNCT_3.one : TarskiSet.{u}) <ᵉ FINSEQ_1.len G) :
    TOPREAL1.LSeg2
      (vsub (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one j) (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅))
      (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one j) (MATRIX_1.entry G CARD_1.num2 (j +ᶜ FUNCT_3.one)))) ⊆
    (TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) j) ∪ TOPS_1.Int TR2_top (GOBOARD5.cell G FUNCT_3.one j)) ∪
      TARSKI.singleton (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one j) (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)))) := by
  have hj1N := NAT_1.add_isNatural hj one_isNat; have hlN := FINSEQ_1.len_isNatural hG.1.1.1; have hwN := MATRIX_1.width_isNatural G
  have hj1w := nat_succ_le_of_lt hj hwN hjw
  have h2l : (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len G := nat_succ_le_of_lt one_isNat hlN h1l
  have ⟨_, h1w⟩ := goBoard_pos hG
  rw [← one_add_one]
  have ha_in := th35 hG hj h1j hj1w; rw [th20 hG hj h1j hjw] at ha_in
  have hb_in := th31 hG one_isNat hj (XXREAL_0.le_refl (realE one_isReal)) h2l h1j hj1w
  rw [th26 hG one_isNat hj (XXREAL_0.le_refl (realE one_isReal)) h1l h1j hjw] at hb_in
  have ha := ((AXIOMS.sep_iff _ _ _).mp ha_in).1; have hb := ((AXIOMS.sep_iff _ _ _).mp hb_in).1
  have he0 := entry_mem_TR2 hG one_isNat hj (XXREAL_0.le_refl (realE one_isReal)) h1l.1 h1j hjw.1
  have he1 := entry_mem_TR2 hG one_isNat hj1N (XXREAL_0.le_refl (realE one_isReal)) h1l.1 (one_le_succ_nat hj) hj1w
  have he2 := entry_mem_TR2 hG (NAT_1.add_isNatural one_isNat one_isNat) hj1N (one_le_succ_nat one_isNat) h2l (one_le_succ_nat hj) hj1w
  have hm := vsmul_mem half_isReal (vadd_mem he0 he1)
  have h10 := EUCLID.point2_mem_TOP_REAL_2 one_isReal zero_isReal
  have hay : EUCLID.coord2 (vsub (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one j) (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord2 (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one j) (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)))) := by
    rw [(lm2 hm h10).2, (EUCLID.th52 FUNCT_3.one ∅).2, sub_zero_c (coord2_isReal hm)]
  have hby : EUCLID.coord2 (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one j) (MATRIX_1.entry G (FUNCT_3.one +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)))) =
      EUCLID.coord2 (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one j) (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)))) := by
    rw [(lm3 half_isReal (vadd_mem he0 he2)).2, (lm1 he0 he2).2, (lm3 half_isReal (vadd_mem he0 he1)).2, (lm1 he0 he1).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 (NAT_1.add_isNatural one_isNat one_isNat) hj1N (one_le_succ_nat hj) hj1w (one_le_succ_nat one_isNat) h2l]
  have hmx : EUCLID.coord1 (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one j) (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)))) =
      EUCLID.coord1 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).1, (lm1 he0 he1).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 one_isNat hj h1j hjw.1 (XXREAL_0.le_refl (realE one_isReal)) h1l.1,
        GOBOARD5.th2 hG.1 hG.2.2.1 one_isNat hj1N (one_le_succ_nat hj) hj1w (XXREAL_0.le_refl (realE one_isReal)) h1l.1,
        half_mul_two_same (coord1_isReal (entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l.1 (XXREAL_0.le_refl (realE one_isReal)) h1w))]
  exact lseg2_split_union ha hb hm
    (mem_lseg2_horiz_asc ha hb hm hay hby
      (by rw [hmx]; exact ((AXIOMS.sep_iff _ _ _).mp ha_in).2.1.1)
      (by rw [hmx]; exact ((AXIOMS.sep_iff _ _ _).mp hb_in).2.1.1.1))
    (th44 hG hj h1j hjw) (th40 hG one_isNat hj (XXREAL_0.le_refl (realE one_isReal)) h1l h1j hjw)

/-- `GOBOARD6:69` (`Th69`): right-border cell `(len G, j)` to interior cell `(len G - 1, j)`. -/
theorem th69 {G j : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hj : ORDINAL1.isNatural j) (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hjw : j <ᵉ MATRIX_1.width G)
    (h1l : (FUNCT_3.one : TarskiSet.{u}) <ᵉ FINSEQ_1.len G) :
    TOPREAL1.LSeg2
      (vadd (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅))
      (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (MATRIX_1.entry G (FINSEQ_1.len G -ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)))) ⊆
    (TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G -ᶜ FUNCT_3.one) j) ∪ TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) j)) ∪
      TARSKI.singleton (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)))) := by
  have hj1N := NAT_1.add_isNatural hj one_isNat; have hlN := FINSEQ_1.len_isNatural hG.1.1.1; have hwN := MATRIX_1.width_isNatural G
  have hj1w := nat_succ_le_of_lt hj hwN hjw
  have ⟨hipN, h1ip, hip_eq, hiplt⟩ := pred_nat_add_one hlN h1l
  have ⟨_, h1w⟩ := goBoard_pos hG
  have ha_in := th34 hG hj h1j hj1w; rw [th23 hG hj h1j hjw] at ha_in
  have hb_in := th31 hG hipN hj h1ip (by rw [hip_eq]; exact XXREAL_0.le_refl (realE (nat_isReal hlN))) h1j hj1w
  rw [th26 hG hipN hj h1ip hiplt h1j hjw] at hb_in
  have hpar := th11 hG hipN hj h1ip hiplt h1j hjw
  rw [hip_eq] at hpar
  have he0 := entry_mem_TR2 hG hlN hj h1l.1 (XXREAL_0.le_refl (realE (nat_isReal hlN))) h1j hjw.1
  have he1 := entry_mem_TR2 hG hlN hj1N h1l.1 (XXREAL_0.le_refl (realE (nat_isReal hlN))) (one_le_succ_nat hj) hj1w
  have hep := entry_mem_TR2 hG hipN hj1N h1ip hiplt.1 (one_le_succ_nat hj) hj1w
  have hswap : vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (MATRIX_1.entry G (FINSEQ_1.len G -ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one))) =
      vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G -ᶜ FUNCT_3.one) j) (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one))) := by
    have hRLS := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
    have hneE : ¬ XBOOLE_0.isEmpty (EUCLID.TOP_REAL CARD_1.num2 EUCLID.two_isNatural).toAddMagma.carrier := fun he => he ⟨_, he0⟩
    congr 1
    have hcm : vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (MATRIX_1.entry G (FINSEQ_1.len G -ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)) =
        vadd (MATRIX_1.entry G (FINSEQ_1.len G -ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)) (MATRIX_1.entry G (FINSEQ_1.len G) j) :=
      hRLS.2.1 _ _ (Or.inr ⟨hneE, he0⟩) (Or.inr ⟨hneE, hep⟩)
    rw [hcm, ← hpar]
  rw [hswap]
  have ha := ((AXIOMS.sep_iff _ _ _).mp ha_in).1
  have hb : vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G -ᶜ FUNCT_3.one) j) (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one))) ∈ TR2.carrier := by
    have h := ((AXIOMS.sep_iff _ _ _).mp hb_in).1; rwa [hip_eq] at h
  have hep0 := entry_mem_TR2 hG hipN hj h1ip hiplt.1 h1j hjw.1
  have hm := vsmul_mem half_isReal (vadd_mem he0 he1)
  have h10 := EUCLID.point2_mem_TOP_REAL_2 one_isReal zero_isReal
  have hay : EUCLID.coord2 (vadd (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord2 (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)))) := by
    rw [(lm1 hm h10).2, (EUCLID.th52 FUNCT_3.one ∅).2, add_zero_c (coord2_isReal hm)]
  have hby : EUCLID.coord2 (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G -ᶜ FUNCT_3.one) j) (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)))) =
      EUCLID.coord2 (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)))) := by
    rw [(lm3 half_isReal (vadd_mem hep0 he1)).2, (lm1 hep0 he1).2, (lm3 half_isReal (vadd_mem he0 he1)).2, (lm1 he0 he1).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hipN hj h1j hjw.1 h1ip hiplt.1,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hlN hj h1j hjw.1 h1l.1 (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
  have hmx : EUCLID.coord1 (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)))) =
      EUCLID.coord1 (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) := by
    rw [(lm3 half_isReal (vadd_mem he0 he1)).1, (lm1 he0 he1).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hlN hj h1j hjw.1 h1l.1 (XXREAL_0.le_refl (realE (nat_isReal hlN))),
        GOBOARD5.th2 hG.1 hG.2.2.1 hlN hj1N (one_le_succ_nat hj) hj1w h1l.1 (XXREAL_0.le_refl (realE (nat_isReal hlN))),
        half_mul_two_same (coord1_isReal (entry_mem_TR2 hG hlN one_isNat h1l.1 (XXREAL_0.le_refl (realE (nat_isReal hlN))) (XXREAL_0.le_refl (realE one_isReal)) h1w))]
  rw [XBOOLE_0.union_comm (TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G -ᶜ FUNCT_3.one) j))]
  have h42 := th42 hG hipN hj h1ip hiplt h1j hjw
  rw [hip_eq] at h42 hb_in
  exact lseg2_split_union ha hb hm
    (mem_lseg2_horiz_desc ha hb hm hay hby
      (by rw [hmx]; exact ((AXIOMS.sep_iff _ _ _).mp hb_in).2.1.2.1)
      (by rw [hmx]; exact ((AXIOMS.sep_iff _ _ _).mp ha_in).2.1.1))
    (th45 hG hj h1j hjw) h42

/-- `GOBOARD6:70` (`Th70`): left-border cells `(0, j)` to `(0, j+1)`. -/
theorem th70 {G j : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hj : ORDINAL1.isNatural j) (_h1l : (FUNCT_3.one : TarskiSet.{u}) <ᵉ FINSEQ_1.len G)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hj1w : j +ᶜ FUNCT_3.one <ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2
      (vsub (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one j) (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅))
      (vsub (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)) (MATRIX_1.entry G FUNCT_3.one (j +ᶜ CARD_1.num2)))) (EUCLID.point2 FUNCT_3.one ∅)) ⊆
    (TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) j) ∪ TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) (j +ᶜ FUNCT_3.one))) ∪
      TARSKI.singleton (vsub (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)) (EUCLID.point2 FUNCT_3.one ∅)) := by
  have hj1N := NAT_1.add_isNatural hj one_isNat; have hwN := MATRIX_1.width_isNatural G
  have hj2_eq : j +ᶜ CARD_1.num2 = (j +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
    rw [← one_add_one, XCMPLX_1.th1 (realC (nat_isReal hj)) (realC one_isReal) (realC one_isReal)]
  rw [hj2_eq]
  have hjw := lt_of_lt_of_le (nat_isReal hj) (nat_isReal hj1N) (nat_isReal hwN) (lt_succ_nat hj) hj1w.1
  have hj2w := nat_succ_le_of_lt hj1N hwN hj1w
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have ha_in := th35 hG hj h1j hj1w.1; rw [th20 hG hj h1j hjw] at ha_in
  have hb_in := th35 hG hj1N (one_le_succ_nat hj) hj2w; rw [th20 hG hj1N (one_le_succ_nat hj) hj1w] at hb_in
  have ha := ((AXIOMS.sep_iff _ _ _).mp ha_in).1; have hb := ((AXIOMS.sep_iff _ _ _).mp hb_in).1
  have he0 := entry_mem_TR2 hG one_isNat hj (XXREAL_0.le_refl (realE one_isReal)) h1l h1j hjw.1
  have he1 := entry_mem_TR2 hG one_isNat hj1N (XXREAL_0.le_refl (realE one_isReal)) h1l (one_le_succ_nat hj) hj1w.1
  have he2 := entry_mem_TR2 hG one_isNat (NAT_1.add_isNatural hj1N one_isNat) (XXREAL_0.le_refl (realE one_isReal)) h1l (one_le_succ_nat hj1N) hj2w
  have h10 := EUCLID.point2_mem_TOP_REAL_2 one_isReal zero_isReal
  have hm := vsub_mem he1 h10
  have hx := coord1_isReal (entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hmx : EUCLID.coord1 (vsub (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord1 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) -ᶜ FUNCT_3.one := by
    rw [(lm2 he1 h10).1, (EUCLID.th52 FUNCT_3.one ∅).1, GOBOARD5.th2 hG.1 hG.2.2.1 one_isNat hj1N (one_le_succ_nat hj) hj1w.1 (XXREAL_0.le_refl (realE one_isReal)) h1l]
  have hax : EUCLID.coord1 (vsub (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one j) (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord1 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) -ᶜ FUNCT_3.one := by
    rw [(lm2 (vsmul_mem half_isReal (vadd_mem he0 he1)) h10).1, (EUCLID.th52 FUNCT_3.one ∅).1,
        (lm3 half_isReal (vadd_mem he0 he1)).1, (lm1 he0 he1).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 one_isNat hj h1j hjw.1 (XXREAL_0.le_refl (realE one_isReal)) h1l,
        GOBOARD5.th2 hG.1 hG.2.2.1 one_isNat hj1N (one_le_succ_nat hj) hj1w.1 (XXREAL_0.le_refl (realE one_isReal)) h1l,
        half_mul_two_same hx]
  have hbx : EUCLID.coord1 (vsub (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)) (MATRIX_1.entry G FUNCT_3.one ((j +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord1 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) -ᶜ FUNCT_3.one := by
    rw [(lm2 (vsmul_mem half_isReal (vadd_mem he1 he2)) h10).1, (EUCLID.th52 FUNCT_3.one ∅).1,
        (lm3 half_isReal (vadd_mem he1 he2)).1, (lm1 he1 he2).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 one_isNat hj1N (one_le_succ_nat hj) hj1w.1 (XXREAL_0.le_refl (realE one_isReal)) h1l,
        GOBOARD5.th2 hG.1 hG.2.2.1 one_isNat (NAT_1.add_isNatural hj1N one_isNat) (one_le_succ_nat hj1N) hj2w (XXREAL_0.le_refl (realE one_isReal)) h1l,
        half_mul_two_same hx]
  have hmy : EUCLID.coord2 (vsub (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)) := by
    rw [(lm2 he1 h10).2, (EUCLID.th52 FUNCT_3.one ∅).2, sub_zero_c (coord2_isReal he1)]
  exact lseg2_split_union ha hb hm
    (mem_lseg2_vert_asc ha hb hm (hax.trans hmx.symm) (hbx.trans hmx.symm)
      (by rw [hmy]; exact ((AXIOMS.sep_iff _ _ _).mp ha_in).2.2.2.1)
      (by rw [hmy]; exact ((AXIOMS.sep_iff _ _ _).mp hb_in).2.2.1.1))
    (th49 hG hj h1j hjw) (th48 hG hj1N (one_le_succ_nat hj) hj1w)

/-- `GOBOARD6:71` (`Th71`): right-border cells `(len G, j)` to `(len G, j+1)`. -/
theorem th71 {G j : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hj : ORDINAL1.isNatural j) (_h1l : (FUNCT_3.one : TarskiSet.{u}) <ᵉ FINSEQ_1.len G)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hj1w : j +ᶜ FUNCT_3.one <ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2
      (vadd (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅))
      (vadd (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)) (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ CARD_1.num2)))) (EUCLID.point2 FUNCT_3.one ∅)) ⊆
    (TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) j) ∪ TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one))) ∪
      TARSKI.singleton (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)) (EUCLID.point2 FUNCT_3.one ∅)) := by
  have hj1N := NAT_1.add_isNatural hj one_isNat; have hwN := MATRIX_1.width_isNatural G; have hlN := FINSEQ_1.len_isNatural hG.1.1.1
  have hj2_eq : j +ᶜ CARD_1.num2 = (j +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
    rw [← one_add_one, XCMPLX_1.th1 (realC (nat_isReal hj)) (realC one_isReal) (realC one_isReal)]
  rw [hj2_eq]
  have hjw := lt_of_lt_of_le (nat_isReal hj) (nat_isReal hj1N) (nat_isReal hwN) (lt_succ_nat hj) hj1w.1
  have hj2w := nat_succ_le_of_lt hj1N hwN hj1w
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have ha_in := th34 hG hj h1j hj1w.1; rw [th23 hG hj h1j hjw] at ha_in
  have hb_in := th34 hG hj1N (one_le_succ_nat hj) hj2w; rw [th23 hG hj1N (one_le_succ_nat hj) hj1w] at hb_in
  have ha := ((AXIOMS.sep_iff _ _ _).mp ha_in).1; have hb := ((AXIOMS.sep_iff _ _ _).mp hb_in).1
  have he0 := entry_mem_TR2 hG hlN hj h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) h1j hjw.1
  have he1 := entry_mem_TR2 hG hlN hj1N h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) (one_le_succ_nat hj) hj1w.1
  have he2 := entry_mem_TR2 hG hlN (NAT_1.add_isNatural hj1N one_isNat) h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) (one_le_succ_nat hj1N) hj2w
  have h10 := EUCLID.point2_mem_TOP_REAL_2 one_isReal zero_isReal
  have hm := vadd_mem he1 h10
  have hx := coord1_isReal (entry_mem_TR2 hG hlN one_isNat h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hmx : EUCLID.coord1 (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord1 (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) +ᶜ FUNCT_3.one := by
    rw [(lm1 he1 h10).1, (EUCLID.th52 FUNCT_3.one ∅).1, GOBOARD5.th2 hG.1 hG.2.2.1 hlN hj1N (one_le_succ_nat hj) hj1w.1 h1l (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
  have hax : EUCLID.coord1 (vadd (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord1 (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) +ᶜ FUNCT_3.one := by
    rw [(lm1 (vsmul_mem half_isReal (vadd_mem he0 he1)) h10).1, (EUCLID.th52 FUNCT_3.one ∅).1,
        (lm3 half_isReal (vadd_mem he0 he1)).1, (lm1 he0 he1).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hlN hj h1j hjw.1 h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))),
        GOBOARD5.th2 hG.1 hG.2.2.1 hlN hj1N (one_le_succ_nat hj) hj1w.1 h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))),
        half_mul_two_same hx]
  have hbx : EUCLID.coord1 (vadd (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)) (MATRIX_1.entry G (FINSEQ_1.len G) ((j +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord1 (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) +ᶜ FUNCT_3.one := by
    rw [(lm1 (vsmul_mem half_isReal (vadd_mem he1 he2)) h10).1, (EUCLID.th52 FUNCT_3.one ∅).1,
        (lm3 half_isReal (vadd_mem he1 he2)).1, (lm1 he1 he2).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hlN hj1N (one_le_succ_nat hj) hj1w.1 h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))),
        GOBOARD5.th2 hG.1 hG.2.2.1 hlN (NAT_1.add_isNatural hj1N one_isNat) (one_le_succ_nat hj1N) hj2w h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))),
        half_mul_two_same hx]
  have hmy : EUCLID.coord2 (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)) := by
    rw [(lm1 he1 h10).2, (EUCLID.th52 FUNCT_3.one ∅).2, add_zero_c (coord2_isReal he1),
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hlN hj1N (one_le_succ_nat hj) hj1w.1 h1l (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
  exact lseg2_split_union ha hb hm
    (mem_lseg2_vert_asc ha hb hm (hax.trans hmx.symm) (hbx.trans hmx.symm)
      (by rw [hmy]; exact ((AXIOMS.sep_iff _ _ _).mp ha_in).2.2.2.1)
      (by rw [hmy]; exact ((AXIOMS.sep_iff _ _ _).mp hb_in).2.2.1.1))
    (th51 hG hj h1j hjw) (th50 hG hj1N (one_le_succ_nat hj) hj1w)

/-- `GOBOARD6:72` (`Th72`): bottom-border cells `(i, 0)` to `(i+1, 0)`. -/
theorem th72 {G i : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (_h1w : (FUNCT_3.one : TarskiSet.{u}) <ᵉ MATRIX_1.width G)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hi1l : i +ᶜ FUNCT_3.one <ᵉ FINSEQ_1.len G) :
    TOPREAL1.LSeg2
      (vsub (vsmul half (vadd (MATRIX_1.entry G i FUNCT_3.one) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one))) (EUCLID.point2 ∅ FUNCT_3.one))
      (vsub (vsmul half (vadd (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one) (MATRIX_1.entry G (i +ᶜ CARD_1.num2) FUNCT_3.one))) (EUCLID.point2 ∅ FUNCT_3.one)) ⊆
    (TOPS_1.Int TR2_top (GOBOARD5.cell G i (∅ : TarskiSet.{u})) ∪ TOPS_1.Int TR2_top (GOBOARD5.cell G (i +ᶜ FUNCT_3.one) (∅ : TarskiSet.{u}))) ∪
      TARSKI.singleton (vsub (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one) (EUCLID.point2 ∅ FUNCT_3.one)) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat; have hlN := FINSEQ_1.len_isNatural hG.1.1.1
  have hi2_eq : i +ᶜ CARD_1.num2 = (i +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
    rw [← one_add_one, XCMPLX_1.th1 (realC (nat_isReal hi)) (realC one_isReal) (realC one_isReal)]
  rw [hi2_eq]
  have hil := lt_of_lt_of_le (nat_isReal hi) (nat_isReal hi1N) (nat_isReal hlN) (lt_succ_nat hi) hi1l.1
  have hi2l := nat_succ_le_of_lt hi1N hlN hi1l
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have ha_in := th33 hG hi h1i hi1l.1; rw [th24 hG hi h1i hil] at ha_in
  have hb_in := th33 hG hi1N (one_le_succ_nat hi) hi2l; rw [th24 hG hi1N (one_le_succ_nat hi) hi1l] at hb_in
  have ha := ((AXIOMS.sep_iff _ _ _).mp ha_in).1; have hb := ((AXIOMS.sep_iff _ _ _).mp hb_in).1
  have he0 := entry_mem_TR2 hG hi one_isNat h1i hil.1 (XXREAL_0.le_refl (realE one_isReal)) h1w
  have he1 := entry_mem_TR2 hG hi1N one_isNat (one_le_succ_nat hi) hi1l.1 (XXREAL_0.le_refl (realE one_isReal)) h1w
  have he2 := entry_mem_TR2 hG (NAT_1.add_isNatural hi1N one_isNat) one_isNat (one_le_succ_nat hi1N) hi2l (XXREAL_0.le_refl (realE one_isReal)) h1w
  have h01 := EUCLID.point2_mem_TOP_REAL_2 zero_isReal one_isReal
  have hm := vsub_mem he1 h01
  have hy := coord2_isReal (entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hmy : EUCLID.coord2 (vsub (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) -ᶜ FUNCT_3.one := by
    rw [(lm2 he1 h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2, GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w (one_le_succ_nat hi) hi1l.1]
  have hay : EUCLID.coord2 (vsub (vsmul half (vadd (MATRIX_1.entry G i FUNCT_3.one) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one))) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) -ᶜ FUNCT_3.one := by
    rw [(lm2 (vsmul_mem half_isReal (vadd_mem he0 he1)) h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2,
        (lm3 half_isReal (vadd_mem he0 he1)).2, (lm1 he0 he1).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1i hil.1,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w (one_le_succ_nat hi) hi1l.1,
        half_mul_two_same hy]
  have hby : EUCLID.coord2 (vsub (vsmul half (vadd (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one) (MATRIX_1.entry G ((i +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) FUNCT_3.one))) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) -ᶜ FUNCT_3.one := by
    rw [(lm2 (vsmul_mem half_isReal (vadd_mem he1 he2)) h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2,
        (lm3 half_isReal (vadd_mem he1 he2)).2, (lm1 he1 he2).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w (one_le_succ_nat hi) hi1l.1,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 (NAT_1.add_isNatural hi1N one_isNat) one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w (one_le_succ_nat hi1N) hi2l,
        half_mul_two_same hy]
  have hmx : EUCLID.coord1 (vsub (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one) := by
    rw [(lm2 he1 h01).1, (EUCLID.th52 ∅ FUNCT_3.one).1, sub_zero_c (coord1_isReal he1)]
  exact lseg2_split_union ha hb hm
    (mem_lseg2_horiz_asc ha hb hm (hay.trans hmy.symm) (hby.trans hmy.symm)
      (by rw [hmx]; exact ((AXIOMS.sep_iff _ _ _).mp ha_in).2.1.2.1)
      (by rw [hmx]; exact ((AXIOMS.sep_iff _ _ _).mp hb_in).2.1.1.1))
    (th53 hG hi h1i hil) (th52 hG hi1N (one_le_succ_nat hi) hi1l)

/-- `GOBOARD6:73` (`Th73`): top-border cells `(i, width G)` to `(i+1, width G)`. -/
theorem th73 {G i : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (hi : ORDINAL1.isNatural i) (_h1w : (FUNCT_3.one : TarskiSet.{u}) <ᵉ MATRIX_1.width G)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hi1l : i +ᶜ FUNCT_3.one <ᵉ FINSEQ_1.len G) :
    TOPREAL1.LSeg2
      (vadd (vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)))) (EUCLID.point2 ∅ FUNCT_3.one))
      (vadd (vsmul half (vadd (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)) (MATRIX_1.entry G (i +ᶜ CARD_1.num2) (MATRIX_1.width G)))) (EUCLID.point2 ∅ FUNCT_3.one)) ⊆
    (TOPS_1.Int TR2_top (GOBOARD5.cell G i (MATRIX_1.width G)) ∪ TOPS_1.Int TR2_top (GOBOARD5.cell G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G))) ∪
      TARSKI.singleton (vadd (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)) (EUCLID.point2 ∅ FUNCT_3.one)) := by
  have hi1N := NAT_1.add_isNatural hi one_isNat; have hlN := FINSEQ_1.len_isNatural hG.1.1.1; have hwN := MATRIX_1.width_isNatural G
  have hi2_eq : i +ᶜ CARD_1.num2 = (i +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
    rw [← one_add_one, XCMPLX_1.th1 (realC (nat_isReal hi)) (realC one_isReal) (realC one_isReal)]
  rw [hi2_eq]
  have hil := lt_of_lt_of_le (nat_isReal hi) (nat_isReal hi1N) (nat_isReal hlN) (lt_succ_nat hi) hi1l.1
  have hi2l := nat_succ_le_of_lt hi1N hlN hi1l
  have ⟨h1l, h1w⟩ := goBoard_pos hG
  have ha_in := th32 hG hi h1i hi1l.1; rw [th25 hG hi h1i hil] at ha_in
  have hb_in := th32 hG hi1N (one_le_succ_nat hi) hi2l; rw [th25 hG hi1N (one_le_succ_nat hi) hi1l] at hb_in
  have ha := ((AXIOMS.sep_iff _ _ _).mp ha_in).1; have hb := ((AXIOMS.sep_iff _ _ _).mp hb_in).1
  have he0 := entry_mem_TR2 hG hi hwN h1i hil.1 h1w (XXREAL_0.le_refl (realE (nat_isReal hwN)))
  have he1 := entry_mem_TR2 hG hi1N hwN (one_le_succ_nat hi) hi1l.1 h1w (XXREAL_0.le_refl (realE (nat_isReal hwN)))
  have he2 := entry_mem_TR2 hG (NAT_1.add_isNatural hi1N one_isNat) hwN (one_le_succ_nat hi1N) hi2l h1w (XXREAL_0.le_refl (realE (nat_isReal hwN)))
  have h01 := EUCLID.point2_mem_TOP_REAL_2 zero_isReal one_isReal
  have hm := vadd_mem he1 h01
  have hy := coord2_isReal (entry_mem_TR2 hG one_isNat hwN (XXREAL_0.le_refl (realE one_isReal)) h1l h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))))
  have hmy : EUCLID.coord2 (vadd (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) +ᶜ FUNCT_3.one := by
    rw [(lm1 he1 h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2, GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) (one_le_succ_nat hi) hi1l.1]
  have hay : EUCLID.coord2 (vadd (vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)))) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) +ᶜ FUNCT_3.one := by
    rw [(lm1 (vsmul_mem half_isReal (vadd_mem he0 he1)) h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2,
        (lm3 half_isReal (vadd_mem he0 he1)).2, (lm1 he0 he1).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1i hil.1,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) (one_le_succ_nat hi) hi1l.1,
        half_mul_two_same hy]
  have hby : EUCLID.coord2 (vadd (vsmul half (vadd (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)) (MATRIX_1.entry G ((i +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one) (MATRIX_1.width G)))) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) +ᶜ FUNCT_3.one := by
    rw [(lm1 (vsmul_mem half_isReal (vadd_mem he1 he2)) h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2,
        (lm3 half_isReal (vadd_mem he1 he2)).2, (lm1 he1 he2).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hi1N hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) (one_le_succ_nat hi) hi1l.1,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 (NAT_1.add_isNatural hi1N one_isNat) hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) (one_le_succ_nat hi1N) hi2l,
        half_mul_two_same hy]
  have hmx : EUCLID.coord1 (vadd (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord1 (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one) := by
    rw [(lm1 he1 h01).1, (EUCLID.th52 ∅ FUNCT_3.one).1, add_zero_c (coord1_isReal he1),
        GOBOARD5.th2 hG.1 hG.2.2.1 hi1N hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) (one_le_succ_nat hi) hi1l.1]
  exact lseg2_split_union ha hb hm
    (mem_lseg2_horiz_asc ha hb hm (hay.trans hmy.symm) (hby.trans hmy.symm)
      (by rw [hmx]; exact ((AXIOMS.sep_iff _ _ _).mp ha_in).2.1.2.1)
      (by rw [hmx]; exact ((AXIOMS.sep_iff _ _ _).mp hb_in).2.1.1.1))
    (th55 hG hi h1i hil) (th54 hG hi1N (one_le_succ_nat hi) hi1l)

/-- `GOBOARD6:74` (`Th74`): corner `(0, 0)` to left-border `(0, 1)`. -/
theorem th74 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (_h1l : (FUNCT_3.one : TarskiSet.{u}) <ᵉ FINSEQ_1.len G)
    (h1w : (FUNCT_3.one : TarskiSet.{u}) <ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2
      (vsub (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) (EUCLID.point2 FUNCT_3.one FUNCT_3.one))
      (vsub (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) (MATRIX_1.entry G FUNCT_3.one CARD_1.num2))) (EUCLID.point2 FUNCT_3.one ∅)) ⊆
    (TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})) ∪ TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) FUNCT_3.one)) ∪
      TARSKI.singleton (vsub (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) (EUCLID.point2 FUNCT_3.one ∅)) := by
  have hwN := MATRIX_1.width_isNatural G; have h2w := nat_succ_le_of_lt one_isNat hwN h1w
  have ⟨h1l, _⟩ := goBoard_pos hG
  rw [← one_add_one]
  have ha_in := th36 hG; rw [th18 hG] at ha_in
  have hb_in := th35 hG one_isNat (XXREAL_0.le_refl (realE one_isReal)) h2w
  rw [th20 hG one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w] at hb_in
  have ha := ((AXIOMS.sep_iff _ _ _).mp ha_in).1; have hb := ((AXIOMS.sep_iff _ _ _).mp hb_in).1
  have he1 := entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w.1
  have he2 := entry_mem_TR2 hG one_isNat (NAT_1.add_isNatural one_isNat one_isNat) (XXREAL_0.le_refl (realE one_isReal)) h1l (one_le_succ_nat one_isNat) h2w
  have h11 := EUCLID.point2_mem_TOP_REAL_2 one_isReal one_isReal
  have h10 := EUCLID.point2_mem_TOP_REAL_2 one_isReal zero_isReal
  have hm := vsub_mem he1 h10
  have hmx : EUCLID.coord1 (vsub (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord1 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) -ᶜ FUNCT_3.one := by
    rw [(lm2 he1 h10).1, (EUCLID.th52 FUNCT_3.one ∅).1]
  have hax : EUCLID.coord1 (vsub (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) (EUCLID.point2 FUNCT_3.one FUNCT_3.one)) =
      EUCLID.coord1 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) -ᶜ FUNCT_3.one := by
    rw [(lm2 he1 h11).1, (EUCLID.th52 FUNCT_3.one FUNCT_3.one).1]
  have hbx : EUCLID.coord1 (vsub (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) (MATRIX_1.entry G FUNCT_3.one (FUNCT_3.one +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord1 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) -ᶜ FUNCT_3.one := by
    rw [(lm2 (vsmul_mem half_isReal (vadd_mem he1 he2)) h10).1, (EUCLID.th52 FUNCT_3.one ∅).1,
        (lm3 half_isReal (vadd_mem he1 he2)).1, (lm1 he1 he2).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 one_isNat (NAT_1.add_isNatural one_isNat one_isNat) (one_le_succ_nat one_isNat) h2w (XXREAL_0.le_refl (realE one_isReal)) h1l,
        half_mul_two_same (coord1_isReal he1)]
  have hmy : EUCLID.coord2 (vsub (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) := by
    rw [(lm2 he1 h10).2, (EUCLID.th52 FUNCT_3.one ∅).2, sub_zero_c (coord2_isReal he1)]
  exact lseg2_split_union ha hb hm
    (mem_lseg2_vert_asc ha hb hm (hax.trans hmx.symm) (hbx.trans hmx.symm)
      (by rw [hmy]; exact ((AXIOMS.sep_iff _ _ _).mp ha_in).2.2.1)
      (by rw [hmy]; exact ((AXIOMS.sep_iff _ _ _).mp hb_in).2.2.1.1))
    (th56 hG) (th48 hG one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w)

/-- `GOBOARD6:75` (`Th75`): corner `(len G, 0)` to right-border `(len G, 1)`. -/
theorem th75 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (_h1l : (FUNCT_3.one : TarskiSet.{u}) <ᵉ FINSEQ_1.len G)
    (h1w : (FUNCT_3.one : TarskiSet.{u}) <ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2
      (vadd (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) (EUCLID.point2 FUNCT_3.one (XCMPLX_0.neg FUNCT_3.one)))
      (vadd (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) (MATRIX_1.entry G (FINSEQ_1.len G) CARD_1.num2))) (EUCLID.point2 FUNCT_3.one ∅)) ⊆
    (TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) (∅ : TarskiSet.{u})) ∪ TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) FUNCT_3.one)) ∪
      TARSKI.singleton (vadd (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) (EUCLID.point2 FUNCT_3.one ∅)) := by
  have hwN := MATRIX_1.width_isNatural G; have hlN := FINSEQ_1.len_isNatural hG.1.1.1; have h2w := nat_succ_le_of_lt one_isNat hwN h1w
  have ⟨h1l, _⟩ := goBoard_pos hG
  rw [← one_add_one]
  have ha_in := th39 hG; rw [th21 hG] at ha_in
  have hb_in := th34 hG one_isNat (XXREAL_0.le_refl (realE one_isReal)) h2w
  rw [th23 hG one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w] at hb_in
  have ha := ((AXIOMS.sep_iff _ _ _).mp ha_in).1; have hb := ((AXIOMS.sep_iff _ _ _).mp hb_in).1
  have he1 := entry_mem_TR2 hG hlN one_isNat h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) (XXREAL_0.le_refl (realE one_isReal)) h1w.1
  have he2 := entry_mem_TR2 hG hlN (NAT_1.add_isNatural one_isNat one_isNat) h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) (one_le_succ_nat one_isNat) h2w
  have h1m1 := EUCLID.point2_mem_TOP_REAL_2 one_isReal (XREAL_0.neg_isReal one_isReal)
  have h10 := EUCLID.point2_mem_TOP_REAL_2 one_isReal zero_isReal
  have hm := vadd_mem he1 h10
  have hmx : EUCLID.coord1 (vadd (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord1 (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) +ᶜ FUNCT_3.one := by
    rw [(lm1 he1 h10).1, (EUCLID.th52 FUNCT_3.one ∅).1]
  have hax : EUCLID.coord1 (vadd (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) (EUCLID.point2 FUNCT_3.one (XCMPLX_0.neg FUNCT_3.one))) =
      EUCLID.coord1 (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) +ᶜ FUNCT_3.one := by
    rw [(lm1 he1 h1m1).1, (EUCLID.th52 _ _).1]
  have hbx : EUCLID.coord1 (vadd (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) (MATRIX_1.entry G (FINSEQ_1.len G) (FUNCT_3.one +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord1 (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) +ᶜ FUNCT_3.one := by
    rw [(lm1 (vsmul_mem half_isReal (vadd_mem he1 he2)) h10).1, (EUCLID.th52 FUNCT_3.one ∅).1,
        (lm3 half_isReal (vadd_mem he1 he2)).1, (lm1 he1 he2).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hlN (NAT_1.add_isNatural one_isNat one_isNat) (one_le_succ_nat one_isNat) h2w h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))),
        half_mul_two_same (coord1_isReal he1)]
  have hmy : EUCLID.coord2 (vadd (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) := by
    rw [(lm1 he1 h10).2, (EUCLID.th52 FUNCT_3.one ∅).2, add_zero_c (coord2_isReal he1),
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hlN one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w.1 h1l (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
  exact lseg2_split_union ha hb hm
    (mem_lseg2_vert_asc ha hb hm (hax.trans hmx.symm) (hbx.trans hmx.symm)
      (by rw [hmy]; exact ((AXIOMS.sep_iff _ _ _).mp ha_in).2.2.1)
      (by rw [hmy]; exact ((AXIOMS.sep_iff _ _ _).mp hb_in).2.2.1.1))
    (th57 hG) (th50 hG one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w)

/-- `GOBOARD6:76` (`Th76`): corner `(0, width G)` to left-border `(0, width G - 1)`. -/
theorem th76 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (_h1l : (FUNCT_3.one : TarskiSet.{u}) <ᵉ FINSEQ_1.len G)
    (h1w : (FUNCT_3.one : TarskiSet.{u}) <ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2
      (vadd (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) (EUCLID.point2 (XCMPLX_0.neg FUNCT_3.one) FUNCT_3.one))
      (vsub (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G -ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅)) ⊆
    (TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) (MATRIX_1.width G)) ∪ TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) (MATRIX_1.width G -ᶜ FUNCT_3.one))) ∪
      TARSKI.singleton (vsub (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) (EUCLID.point2 FUNCT_3.one ∅)) := by
  have hwN := MATRIX_1.width_isNatural G; have ⟨hjpN, h1jp, hjp_eq, hjplt⟩ := pred_nat_add_one hwN h1w
  have ⟨h1l, _⟩ := goBoard_pos hG
  have ha_in := th38 hG; rw [th19 hG] at ha_in
  have hb_in := th35 hG hjpN h1jp (by rw [hjp_eq]; exact XXREAL_0.le_refl (realE (nat_isReal hwN)))
  rw [th20 hG hjpN h1jp hjplt, hjp_eq] at hb_in
  have hew := entry_mem_TR2 hG one_isNat hwN (XXREAL_0.le_refl (realE one_isReal)) h1l h1w.1 (XXREAL_0.le_refl (realE (nat_isReal hwN)))
  have hep := entry_mem_TR2 hG one_isNat hjpN (XXREAL_0.le_refl (realE one_isReal)) h1l h1jp hjplt.1
  have hRLS := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
  have hneE : ¬ XBOOLE_0.isEmpty (EUCLID.TOP_REAL CARD_1.num2 EUCLID.two_isNatural).toAddMagma.carrier := fun he => he ⟨_, hew⟩
  have hcomm : vadd (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G -ᶜ FUNCT_3.one)) =
      vadd (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G -ᶜ FUNCT_3.one)) (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) :=
    hRLS.2.1 _ _ (Or.inr ⟨hneE, hew⟩) (Or.inr ⟨hneE, hep⟩)
  rw [hcomm]
  have ha := ((AXIOMS.sep_iff _ _ _).mp ha_in).1; have hb := ((AXIOMS.sep_iff _ _ _).mp hb_in).1
  have hm11 := EUCLID.point2_mem_TOP_REAL_2 (XREAL_0.neg_isReal one_isReal) one_isReal
  have h10 := EUCLID.point2_mem_TOP_REAL_2 one_isReal zero_isReal
  have hm := vsub_mem hew h10
  have hx := coord1_isReal (entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l (XXREAL_0.le_refl (realE one_isReal)) h1w.1)
  have hmx : EUCLID.coord1 (vsub (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord1 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) -ᶜ FUNCT_3.one := by
    rw [(lm2 hew h10).1, (EUCLID.th52 FUNCT_3.one ∅).1, GOBOARD5.th2 hG.1 hG.2.2.1 one_isNat hwN h1w.1 (XXREAL_0.le_refl (realE (nat_isReal hwN))) (XXREAL_0.le_refl (realE one_isReal)) h1l]
  have hax : EUCLID.coord1 (vadd (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) (EUCLID.point2 (XCMPLX_0.neg FUNCT_3.one) FUNCT_3.one)) =
      EUCLID.coord1 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) -ᶜ FUNCT_3.one := by
    rw [(lm1 hew hm11).1, (EUCLID.th52 _ _).1, GOBOARD5.th2 hG.1 hG.2.2.1 one_isNat hwN h1w.1 (XXREAL_0.le_refl (realE (nat_isReal hwN))) (XXREAL_0.le_refl (realE one_isReal)) h1l]; rfl
  have hbx : EUCLID.coord1 (vsub (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G -ᶜ FUNCT_3.one)) (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)))) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord1 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) -ᶜ FUNCT_3.one := by
    rw [(lm2 (vsmul_mem half_isReal (vadd_mem hep hew)) h10).1, (EUCLID.th52 FUNCT_3.one ∅).1,
        (lm3 half_isReal (vadd_mem hep hew)).1, (lm1 hep hew).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 one_isNat hjpN h1jp hjplt.1 (XXREAL_0.le_refl (realE one_isReal)) h1l,
        GOBOARD5.th2 hG.1 hG.2.2.1 one_isNat hwN h1w.1 (XXREAL_0.le_refl (realE (nat_isReal hwN))) (XXREAL_0.le_refl (realE one_isReal)) h1l,
        half_mul_two_same hx]
  have hmy : EUCLID.coord2 (vsub (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) := by
    rw [(lm2 hew h10).2, (EUCLID.th52 FUNCT_3.one ∅).2, sub_zero_c (coord2_isReal hew)]
  have h49 := th49 hG hjpN h1jp hjplt; rw [hjp_eq] at h49
  exact lseg2_split_union ha hb hm
    (mem_lseg2_vert_desc ha hb hm (hax.trans hmx.symm) (hbx.trans hmx.symm)
      (by rw [hmy]; exact ((AXIOMS.sep_iff _ _ _).mp hb_in).2.2.2.1)
      (by rw [hmy]; exact ((AXIOMS.sep_iff _ _ _).mp ha_in).2.2.1))
    (th58 hG) h49

/-- `GOBOARD6:77` (`Th77`): corner `(len G, width G)` to right-border `(len G, width G - 1)`. -/
theorem th77 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (_h1l : (FUNCT_3.one : TarskiSet.{u}) <ᵉ FINSEQ_1.len G)
    (h1w : (FUNCT_3.one : TarskiSet.{u}) <ᵉ MATRIX_1.width G) :
    TOPREAL1.LSeg2
      (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) (EUCLID.point2 FUNCT_3.one FUNCT_3.one))
      (vadd (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G -ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅)) ⊆
    (TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) (MATRIX_1.width G)) ∪ TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) (MATRIX_1.width G -ᶜ FUNCT_3.one))) ∪
      TARSKI.singleton (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) (EUCLID.point2 FUNCT_3.one ∅)) := by
  have hwN := MATRIX_1.width_isNatural G; have hlN := FINSEQ_1.len_isNatural hG.1.1.1
  have ⟨hjpN, h1jp, hjp_eq, hjplt⟩ := pred_nat_add_one hwN h1w
  have ⟨h1l, _⟩ := goBoard_pos hG
  have ha_in := th37 hG; rw [th22 hG] at ha_in
  have hb_in := th34 hG hjpN h1jp (by rw [hjp_eq]; exact XXREAL_0.le_refl (realE (nat_isReal hwN)))
  rw [th23 hG hjpN h1jp hjplt, hjp_eq] at hb_in
  have hew := entry_mem_TR2 hG hlN hwN h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) h1w.1 (XXREAL_0.le_refl (realE (nat_isReal hwN)))
  have hep := entry_mem_TR2 hG hlN hjpN h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) h1jp hjplt.1
  have hRLS := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
  have hneE : ¬ XBOOLE_0.isEmpty (EUCLID.TOP_REAL CARD_1.num2 EUCLID.two_isNatural).toAddMagma.carrier := fun he => he ⟨_, hew⟩
  have hcomm : vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G -ᶜ FUNCT_3.one)) =
      vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G -ᶜ FUNCT_3.one)) (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) :=
    hRLS.2.1 _ _ (Or.inr ⟨hneE, hew⟩) (Or.inr ⟨hneE, hep⟩)
  rw [hcomm]
  have ha := ((AXIOMS.sep_iff _ _ _).mp ha_in).1; have hb := ((AXIOMS.sep_iff _ _ _).mp hb_in).1
  have h11 := EUCLID.point2_mem_TOP_REAL_2 one_isReal one_isReal
  have h10 := EUCLID.point2_mem_TOP_REAL_2 one_isReal zero_isReal
  have hm := vadd_mem hew h10
  have hx := coord1_isReal (entry_mem_TR2 hG hlN one_isNat h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))) (XXREAL_0.le_refl (realE one_isReal)) h1w.1)
  have hmx : EUCLID.coord1 (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord1 (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) +ᶜ FUNCT_3.one := by
    rw [(lm1 hew h10).1, (EUCLID.th52 FUNCT_3.one ∅).1, GOBOARD5.th2 hG.1 hG.2.2.1 hlN hwN h1w.1 (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1l (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
  have hax : EUCLID.coord1 (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) (EUCLID.point2 FUNCT_3.one FUNCT_3.one)) =
      EUCLID.coord1 (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) +ᶜ FUNCT_3.one := by
    rw [(lm1 hew h11).1, (EUCLID.th52 FUNCT_3.one FUNCT_3.one).1, GOBOARD5.th2 hG.1 hG.2.2.1 hlN hwN h1w.1 (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1l (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
  have hbx : EUCLID.coord1 (vadd (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G -ᶜ FUNCT_3.one)) (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)))) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord1 (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) +ᶜ FUNCT_3.one := by
    rw [(lm1 (vsmul_mem half_isReal (vadd_mem hep hew)) h10).1, (EUCLID.th52 FUNCT_3.one ∅).1,
        (lm3 half_isReal (vadd_mem hep hew)).1, (lm1 hep hew).1,
        GOBOARD5.th2 hG.1 hG.2.2.1 hlN hjpN h1jp hjplt.1 h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))),
        GOBOARD5.th2 hG.1 hG.2.2.1 hlN hwN h1w.1 (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1l (XXREAL_0.le_refl (realE (nat_isReal hlN))),
        half_mul_two_same hx]
  have hmy : EUCLID.coord2 (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) (EUCLID.point2 FUNCT_3.one ∅)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) := by
    rw [(lm1 hew h10).2, (EUCLID.th52 FUNCT_3.one ∅).2, add_zero_c (coord2_isReal hew),
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hlN hwN h1w.1 (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1l (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
  have h51 := th51 hG hjpN h1jp hjplt; rw [hjp_eq] at h51
  exact lseg2_split_union ha hb hm
    (mem_lseg2_vert_desc ha hb hm (hax.trans hmx.symm) (hbx.trans hmx.symm)
      (by rw [hmy]; exact ((AXIOMS.sep_iff _ _ _).mp hb_in).2.2.2.1)
      (by rw [hmy]; exact ((AXIOMS.sep_iff _ _ _).mp ha_in).2.2.1))
    (th59 hG) h51

/-- `GOBOARD6:78` (`Th78`): corner `(0, 0)` to bottom-border `(1, 0)`. -/
theorem th78 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (_h1w : (FUNCT_3.one : TarskiSet.{u}) <ᵉ MATRIX_1.width G)
    (h1l : (FUNCT_3.one : TarskiSet.{u}) <ᵉ FINSEQ_1.len G) :
    TOPREAL1.LSeg2
      (vsub (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) (EUCLID.point2 FUNCT_3.one FUNCT_3.one))
      (vsub (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) (MATRIX_1.entry G CARD_1.num2 FUNCT_3.one))) (EUCLID.point2 ∅ FUNCT_3.one)) ⊆
    (TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})) ∪ TOPS_1.Int TR2_top (GOBOARD5.cell G FUNCT_3.one (∅ : TarskiSet.{u}))) ∪
      TARSKI.singleton (vsub (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) (EUCLID.point2 ∅ FUNCT_3.one)) := by
  have hlN := FINSEQ_1.len_isNatural hG.1.1.1; have h2l := nat_succ_le_of_lt one_isNat hlN h1l
  have ⟨_, h1w⟩ := goBoard_pos hG
  rw [← one_add_one]
  have ha_in := th36 hG; rw [th18 hG] at ha_in
  have hb_in := th33 hG one_isNat (XXREAL_0.le_refl (realE one_isReal)) h2l
  rw [th24 hG one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l] at hb_in
  have ha := ((AXIOMS.sep_iff _ _ _).mp ha_in).1; have hb := ((AXIOMS.sep_iff _ _ _).mp hb_in).1
  have he1 := entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l.1 (XXREAL_0.le_refl (realE one_isReal)) h1w
  have he2 := entry_mem_TR2 hG (NAT_1.add_isNatural one_isNat one_isNat) one_isNat (one_le_succ_nat one_isNat) h2l (XXREAL_0.le_refl (realE one_isReal)) h1w
  have h11 := EUCLID.point2_mem_TOP_REAL_2 one_isReal one_isReal
  have h01 := EUCLID.point2_mem_TOP_REAL_2 zero_isReal one_isReal
  have hm := vsub_mem he1 h01
  have hmy : EUCLID.coord2 (vsub (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) -ᶜ FUNCT_3.one := by
    rw [(lm2 he1 h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2]
  have hay : EUCLID.coord2 (vsub (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) (EUCLID.point2 FUNCT_3.one FUNCT_3.one)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) -ᶜ FUNCT_3.one := by
    rw [(lm2 he1 h11).2, (EUCLID.th52 FUNCT_3.one FUNCT_3.one).2]
  have hby : EUCLID.coord2 (vsub (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) (MATRIX_1.entry G (FUNCT_3.one +ᶜ FUNCT_3.one) FUNCT_3.one))) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) -ᶜ FUNCT_3.one := by
    rw [(lm2 (vsmul_mem half_isReal (vadd_mem he1 he2)) h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2,
        (lm3 half_isReal (vadd_mem he1 he2)).2, (lm1 he1 he2).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 (NAT_1.add_isNatural one_isNat one_isNat) one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w (one_le_succ_nat one_isNat) h2l,
        half_mul_two_same (coord2_isReal he1)]
  have hmx : EUCLID.coord1 (vsub (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord1 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) := by
    rw [(lm2 he1 h01).1, (EUCLID.th52 ∅ FUNCT_3.one).1, sub_zero_c (coord1_isReal he1)]
  exact lseg2_split_union ha hb hm
    (mem_lseg2_horiz_asc ha hb hm (hay.trans hmy.symm) (hby.trans hmy.symm)
      (by rw [hmx]; exact ((AXIOMS.sep_iff _ _ _).mp ha_in).2.1.1)
      (by rw [hmx]; exact ((AXIOMS.sep_iff _ _ _).mp hb_in).2.1.1.1))
    (th60 hG) (th52 hG one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l)

/-- `GOBOARD6:79` (`Th79`): corner `(0, width G)` to top-border `(1, width G)`. -/
theorem th79 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (_h1w : (FUNCT_3.one : TarskiSet.{u}) <ᵉ MATRIX_1.width G)
    (h1l : (FUNCT_3.one : TarskiSet.{u}) <ᵉ FINSEQ_1.len G) :
    TOPREAL1.LSeg2
      (vadd (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) (EUCLID.point2 (XCMPLX_0.neg FUNCT_3.one) FUNCT_3.one))
      (vadd (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) (MATRIX_1.entry G CARD_1.num2 (MATRIX_1.width G)))) (EUCLID.point2 ∅ FUNCT_3.one)) ⊆
    (TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) (MATRIX_1.width G)) ∪ TOPS_1.Int TR2_top (GOBOARD5.cell G FUNCT_3.one (MATRIX_1.width G))) ∪
      TARSKI.singleton (vadd (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) (EUCLID.point2 ∅ FUNCT_3.one)) := by
  have hlN := FINSEQ_1.len_isNatural hG.1.1.1; have hwN := MATRIX_1.width_isNatural G; have h2l := nat_succ_le_of_lt one_isNat hlN h1l
  have ⟨_, h1w⟩ := goBoard_pos hG
  rw [← one_add_one]
  have ha_in := th38 hG; rw [th19 hG] at ha_in
  have hb_in := th32 hG one_isNat (XXREAL_0.le_refl (realE one_isReal)) h2l
  rw [th25 hG one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l] at hb_in
  have ha := ((AXIOMS.sep_iff _ _ _).mp ha_in).1; have hb := ((AXIOMS.sep_iff _ _ _).mp hb_in).1
  have he1 := entry_mem_TR2 hG one_isNat hwN (XXREAL_0.le_refl (realE one_isReal)) h1l.1 h1w (XXREAL_0.le_refl (realE (nat_isReal hwN)))
  have he2 := entry_mem_TR2 hG (NAT_1.add_isNatural one_isNat one_isNat) hwN (one_le_succ_nat one_isNat) h2l h1w (XXREAL_0.le_refl (realE (nat_isReal hwN)))
  have hm11 := EUCLID.point2_mem_TOP_REAL_2 (XREAL_0.neg_isReal one_isReal) one_isReal
  have h01 := EUCLID.point2_mem_TOP_REAL_2 zero_isReal one_isReal
  have hm := vadd_mem he1 h01
  have hmy : EUCLID.coord2 (vadd (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) +ᶜ FUNCT_3.one := by
    rw [(lm1 he1 h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2]
  have hay : EUCLID.coord2 (vadd (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) (EUCLID.point2 (XCMPLX_0.neg FUNCT_3.one) FUNCT_3.one)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) +ᶜ FUNCT_3.one := by
    rw [(lm1 he1 hm11).2, (EUCLID.th52 _ _).2]
  have hby : EUCLID.coord2 (vadd (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) (MATRIX_1.entry G (FUNCT_3.one +ᶜ FUNCT_3.one) (MATRIX_1.width G)))) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) +ᶜ FUNCT_3.one := by
    rw [(lm1 (vsmul_mem half_isReal (vadd_mem he1 he2)) h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2,
        (lm3 half_isReal (vadd_mem he1 he2)).2, (lm1 he1 he2).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 (NAT_1.add_isNatural one_isNat one_isNat) hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) (one_le_succ_nat one_isNat) h2l,
        half_mul_two_same (coord2_isReal he1)]
  have hmx : EUCLID.coord1 (vadd (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord1 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) := by
    rw [(lm1 he1 h01).1, (EUCLID.th52 ∅ FUNCT_3.one).1, add_zero_c (coord1_isReal he1),
        GOBOARD5.th2 hG.1 hG.2.2.1 one_isNat hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) (XXREAL_0.le_refl (realE one_isReal)) h1l.1]
  exact lseg2_split_union ha hb hm
    (mem_lseg2_horiz_asc ha hb hm (hay.trans hmy.symm) (hby.trans hmy.symm)
      (by rw [hmx]; exact ((AXIOMS.sep_iff _ _ _).mp ha_in).2.1.1)
      (by rw [hmx]; exact ((AXIOMS.sep_iff _ _ _).mp hb_in).2.1.1.1))
    (th62 hG) (th54 hG one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l)

/-- `GOBOARD6:80` (`Th80`): corner `(len G, 0)` to bottom-border `(len G - 1, 0)`. -/
theorem th80 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (_h1w : (FUNCT_3.one : TarskiSet.{u}) <ᵉ MATRIX_1.width G)
    (h1l : (FUNCT_3.one : TarskiSet.{u}) <ᵉ FINSEQ_1.len G) :
    TOPREAL1.LSeg2
      (vadd (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) (EUCLID.point2 FUNCT_3.one (XCMPLX_0.neg FUNCT_3.one)))
      (vsub (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) (MATRIX_1.entry G (FINSEQ_1.len G -ᶜ FUNCT_3.one) FUNCT_3.one))) (EUCLID.point2 ∅ FUNCT_3.one)) ⊆
    (TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) (∅ : TarskiSet.{u})) ∪ TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G -ᶜ FUNCT_3.one) (∅ : TarskiSet.{u}))) ∪
      TARSKI.singleton (vsub (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) (EUCLID.point2 ∅ FUNCT_3.one)) := by
  have hlN := FINSEQ_1.len_isNatural hG.1.1.1; have ⟨hipN, h1ip, hip_eq, hiplt⟩ := pred_nat_add_one hlN h1l
  have ⟨_, h1w⟩ := goBoard_pos hG
  have ha_in := th39 hG; rw [th21 hG] at ha_in
  have hb_in := th33 hG hipN h1ip (by rw [hip_eq]; exact XXREAL_0.le_refl (realE (nat_isReal hlN)))
  rw [th24 hG hipN h1ip hiplt, hip_eq] at hb_in
  have hel := entry_mem_TR2 hG hlN one_isNat h1l.1 (XXREAL_0.le_refl (realE (nat_isReal hlN))) (XXREAL_0.le_refl (realE one_isReal)) h1w
  have hep := entry_mem_TR2 hG hipN one_isNat h1ip hiplt.1 (XXREAL_0.le_refl (realE one_isReal)) h1w
  have hRLS := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
  have hneE : ¬ XBOOLE_0.isEmpty (EUCLID.TOP_REAL CARD_1.num2 EUCLID.two_isNatural).toAddMagma.carrier := fun he => he ⟨_, hel⟩
  have hcomm : vadd (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) (MATRIX_1.entry G (FINSEQ_1.len G -ᶜ FUNCT_3.one) FUNCT_3.one) =
      vadd (MATRIX_1.entry G (FINSEQ_1.len G -ᶜ FUNCT_3.one) FUNCT_3.one) (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) :=
    hRLS.2.1 _ _ (Or.inr ⟨hneE, hel⟩) (Or.inr ⟨hneE, hep⟩)
  rw [hcomm]
  have ha := ((AXIOMS.sep_iff _ _ _).mp ha_in).1; have hb := ((AXIOMS.sep_iff _ _ _).mp hb_in).1
  have h1m1 := EUCLID.point2_mem_TOP_REAL_2 one_isReal (XREAL_0.neg_isReal one_isReal)
  have h01 := EUCLID.point2_mem_TOP_REAL_2 zero_isReal one_isReal
  have hm := vsub_mem hel h01
  have hy := coord2_isReal (entry_mem_TR2 hG one_isNat one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1l.1 (XXREAL_0.le_refl (realE one_isReal)) h1w)
  have hmy : EUCLID.coord2 (vsub (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) -ᶜ FUNCT_3.one := by
    rw [(lm2 hel h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2, GOBOARD5.th1 hG.1 hG.2.2.2.1 hlN one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1l.1 (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
  have hay : EUCLID.coord2 (vadd (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) (EUCLID.point2 FUNCT_3.one (XCMPLX_0.neg FUNCT_3.one))) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) -ᶜ FUNCT_3.one := by
    rw [(lm1 hel h1m1).2, (EUCLID.th52 _ _).2, GOBOARD5.th1 hG.1 hG.2.2.2.1 hlN one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1l.1 (XXREAL_0.le_refl (realE (nat_isReal hlN)))]; rfl
  have hby : EUCLID.coord2 (vsub (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G -ᶜ FUNCT_3.one) FUNCT_3.one) (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one))) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) -ᶜ FUNCT_3.one := by
    rw [(lm2 (vsmul_mem half_isReal (vadd_mem hep hel)) h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2,
        (lm3 half_isReal (vadd_mem hep hel)).2, (lm1 hep hel).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hipN one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1ip hiplt.1,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hlN one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1w h1l.1 (XXREAL_0.le_refl (realE (nat_isReal hlN))),
        half_mul_two_same hy]
  have hmx : EUCLID.coord1 (vsub (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord1 (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) := by
    rw [(lm2 hel h01).1, (EUCLID.th52 ∅ FUNCT_3.one).1, sub_zero_c (coord1_isReal hel)]
  have h53 := th53 hG hipN h1ip hiplt; rw [hip_eq] at h53
  exact lseg2_split_union ha hb hm
    (mem_lseg2_horiz_desc ha hb hm (hay.trans hmy.symm) (hby.trans hmy.symm)
      (by rw [hmx]; exact ((AXIOMS.sep_iff _ _ _).mp hb_in).2.1.2.1)
      (by rw [hmx]; exact ((AXIOMS.sep_iff _ _ _).mp ha_in).2.1.1))
    (th61 hG) h53

/-- `GOBOARD6:81` (`Th81`): corner `(len G, width G)` to top-border `(len G - 1, width G)`. -/
theorem th81 {G : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G)
    (_h1w : (FUNCT_3.one : TarskiSet.{u}) <ᵉ MATRIX_1.width G)
    (h1l : (FUNCT_3.one : TarskiSet.{u}) <ᵉ FINSEQ_1.len G) :
    TOPREAL1.LSeg2
      (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) (EUCLID.point2 FUNCT_3.one FUNCT_3.one))
      (vadd (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) (MATRIX_1.entry G (FINSEQ_1.len G -ᶜ FUNCT_3.one) (MATRIX_1.width G)))) (EUCLID.point2 ∅ FUNCT_3.one)) ⊆
    (TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) (MATRIX_1.width G)) ∪ TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G -ᶜ FUNCT_3.one) (MATRIX_1.width G))) ∪
      TARSKI.singleton (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) (EUCLID.point2 ∅ FUNCT_3.one)) := by
  have hlN := FINSEQ_1.len_isNatural hG.1.1.1; have hwN := MATRIX_1.width_isNatural G
  have ⟨hipN, h1ip, hip_eq, hiplt⟩ := pred_nat_add_one hlN h1l
  have ⟨_, h1w⟩ := goBoard_pos hG
  have ha_in := th37 hG; rw [th22 hG] at ha_in
  have hb_in := th32 hG hipN h1ip (by rw [hip_eq]; exact XXREAL_0.le_refl (realE (nat_isReal hlN)))
  rw [th25 hG hipN h1ip hiplt, hip_eq] at hb_in
  have hel := entry_mem_TR2 hG hlN hwN h1l.1 (XXREAL_0.le_refl (realE (nat_isReal hlN))) h1w (XXREAL_0.le_refl (realE (nat_isReal hwN)))
  have hep := entry_mem_TR2 hG hipN hwN h1ip hiplt.1 h1w (XXREAL_0.le_refl (realE (nat_isReal hwN)))
  have hRLS := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
  have hneE : ¬ XBOOLE_0.isEmpty (EUCLID.TOP_REAL CARD_1.num2 EUCLID.two_isNatural).toAddMagma.carrier := fun he => he ⟨_, hel⟩
  have hcomm : vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) (MATRIX_1.entry G (FINSEQ_1.len G -ᶜ FUNCT_3.one) (MATRIX_1.width G)) =
      vadd (MATRIX_1.entry G (FINSEQ_1.len G -ᶜ FUNCT_3.one) (MATRIX_1.width G)) (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) :=
    hRLS.2.1 _ _ (Or.inr ⟨hneE, hel⟩) (Or.inr ⟨hneE, hep⟩)
  rw [hcomm]
  have ha := ((AXIOMS.sep_iff _ _ _).mp ha_in).1; have hb := ((AXIOMS.sep_iff _ _ _).mp hb_in).1
  have h11 := EUCLID.point2_mem_TOP_REAL_2 one_isReal one_isReal
  have h01 := EUCLID.point2_mem_TOP_REAL_2 zero_isReal one_isReal
  have hm := vadd_mem hel h01
  have hy := coord2_isReal (entry_mem_TR2 hG one_isNat hwN (XXREAL_0.le_refl (realE one_isReal)) h1l.1 h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))))
  have hmy : EUCLID.coord2 (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) +ᶜ FUNCT_3.one := by
    rw [(lm1 hel h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2, GOBOARD5.th1 hG.1 hG.2.2.2.1 hlN hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1l.1 (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
  have hay : EUCLID.coord2 (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) (EUCLID.point2 FUNCT_3.one FUNCT_3.one)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) +ᶜ FUNCT_3.one := by
    rw [(lm1 hel h11).2, (EUCLID.th52 FUNCT_3.one FUNCT_3.one).2, GOBOARD5.th1 hG.1 hG.2.2.2.1 hlN hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1l.1 (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
  have hby : EUCLID.coord2 (vadd (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G -ᶜ FUNCT_3.one) (MATRIX_1.width G)) (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)))) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord2 (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) +ᶜ FUNCT_3.one := by
    rw [(lm1 (vsmul_mem half_isReal (vadd_mem hep hel)) h01).2, (EUCLID.th52 ∅ FUNCT_3.one).2,
        (lm3 half_isReal (vadd_mem hep hel)).2, (lm1 hep hel).2,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hipN hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1ip hiplt.1,
        GOBOARD5.th1 hG.1 hG.2.2.2.1 hlN hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1l.1 (XXREAL_0.le_refl (realE (nat_isReal hlN))),
        half_mul_two_same hy]
  have hmx : EUCLID.coord1 (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) (EUCLID.point2 ∅ FUNCT_3.one)) =
      EUCLID.coord1 (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) := by
    rw [(lm1 hel h01).1, (EUCLID.th52 ∅ FUNCT_3.one).1, add_zero_c (coord1_isReal hel),
        GOBOARD5.th2 hG.1 hG.2.2.1 hlN hwN h1w (XXREAL_0.le_refl (realE (nat_isReal hwN))) h1l.1 (XXREAL_0.le_refl (realE (nat_isReal hlN)))]
  have h55 := th55 hG hipN h1ip hiplt; rw [hip_eq] at h55
  exact lseg2_split_union ha hb hm
    (mem_lseg2_horiz_desc ha hb hm (hay.trans hmy.symm) (hby.trans hmy.symm)
      (by rw [hmx]; exact ((AXIOMS.sep_iff _ _ _).mp hb_in).2.1.2.1)
      (by rw [hmx]; exact ((AXIOMS.sep_iff _ _ _).mp ha_in).2.1.1))
    (th63 hG) h55

private theorem meets_of_mem {A B x : TarskiSet.{u}} (hxA : x ∈ A) (hxB : x ∈ B) :
    XBOOLE_0.meets A B := by
  intro h; have hmem : x ∈ A ∩ B := (XBOOLE_0.def4 _ _ _).mpr ⟨hxA, hxB⟩
  rw [h] at hmem; exact not_mem_empty x hmem

/-- `GOBOARD6:82` (`Th82`): `LSeg(center(i,j), p) meets Int cell(G, i, j)`. -/
theorem th82 {G i j p : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) (hp : p ∈ TR2.carrier)
    (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i) (hi1l : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len G)
    (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j) (hj1w : j +ᶜ FUNCT_3.one ≤ᵉ MATRIX_1.width G) :
    XBOOLE_0.meets
      (TOPREAL1.LSeg2 (vsmul half (vadd (MATRIX_1.entry G i j) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (j +ᶜ FUNCT_3.one)))) p)
      (TOPS_1.Int TR2_top (GOBOARD5.cell G i j)) := by
  have hc := th31 hG hi hj h1i hi1l h1j hj1w
  exact meets_of_mem (lseg2_left_mem (TOPS_1.Int_isSubset TR2_top _ _ hc) hp) hc

/-- `GOBOARD6:83` (`Th83`): `LSeg(p, center(i, width G)) meets Int cell(G, i, width G)`. -/
theorem th83 {G i p : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) (hp : p ∈ TR2.carrier)
    (hi : ORDINAL1.isNatural i) (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i)
    (hi1l : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len G) :
    XBOOLE_0.meets
      (TOPREAL1.LSeg2 p (vadd (vsmul half (vadd (MATRIX_1.entry G i (MATRIX_1.width G)) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) (MATRIX_1.width G)))) (EUCLID.point2 ∅ FUNCT_3.one)))
      (TOPS_1.Int TR2_top (GOBOARD5.cell G i (MATRIX_1.width G))) := by
  have hc := th32 hG hi h1i hi1l
  exact meets_of_mem (lseg2_right_mem hp (TOPS_1.Int_isSubset TR2_top _ _ hc)) hc

/-- `GOBOARD6:84` (`Th84`): `LSeg(center(i, 0), p) meets Int cell(G, i, 0)`. -/
theorem th84 {G i p : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) (hp : p ∈ TR2.carrier)
    (hi : ORDINAL1.isNatural i) (h1i : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i)
    (hi1l : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len G) :
    XBOOLE_0.meets
      (TOPREAL1.LSeg2 (vsub (vsmul half (vadd (MATRIX_1.entry G i FUNCT_3.one) (MATRIX_1.entry G (i +ᶜ FUNCT_3.one) FUNCT_3.one))) (EUCLID.point2 ∅ FUNCT_3.one)) p)
      (TOPS_1.Int TR2_top (GOBOARD5.cell G i (∅ : TarskiSet.{u}))) := by
  have hc := th33 hG hi h1i hi1l
  exact meets_of_mem (lseg2_left_mem (TOPS_1.Int_isSubset TR2_top _ _ hc) hp) hc

/-- `GOBOARD6:85` (`Th85`): `LSeg(center(0, j), p) meets Int cell(G, 0, j)`. -/
theorem th85 {G j p : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) (hp : p ∈ TR2.carrier)
    (hj : ORDINAL1.isNatural j) (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j)
    (hj1w : j +ᶜ FUNCT_3.one ≤ᵉ MATRIX_1.width G) :
    XBOOLE_0.meets
      (TOPREAL1.LSeg2 (vsub (vsmul half (vadd (MATRIX_1.entry G FUNCT_3.one j) (MATRIX_1.entry G FUNCT_3.one (j +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅)) p)
      (TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) j)) := by
  have hc := th35 hG hj h1j hj1w
  exact meets_of_mem (lseg2_left_mem (TOPS_1.Int_isSubset TR2_top _ _ hc) hp) hc

/-- `GOBOARD6:86` (`Th86`): `LSeg(p, center(len G, j)) meets Int cell(G, len G, j)`. -/
theorem th86 {G j p : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) (hp : p ∈ TR2.carrier)
    (hj : ORDINAL1.isNatural j) (h1j : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j)
    (hj1w : j +ᶜ FUNCT_3.one ≤ᵉ MATRIX_1.width G) :
    XBOOLE_0.meets
      (TOPREAL1.LSeg2 p (vadd (vsmul half (vadd (MATRIX_1.entry G (FINSEQ_1.len G) j) (MATRIX_1.entry G (FINSEQ_1.len G) (j +ᶜ FUNCT_3.one)))) (EUCLID.point2 FUNCT_3.one ∅)))
      (TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) j)) := by
  have hc := th34 hG hj h1j hj1w
  exact meets_of_mem (lseg2_right_mem hp (TOPS_1.Int_isSubset TR2_top _ _ hc)) hc

/-- `GOBOARD6:87` (`Th87`): `LSeg(p, G*(1, 1) - |[1, 1]|) meets Int cell(G, 0, 0)`. -/
theorem th87 {G p : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) (hp : p ∈ TR2.carrier) :
    XBOOLE_0.meets
      (TOPREAL1.LSeg2 p (vsub (MATRIX_1.entry G FUNCT_3.one FUNCT_3.one) (EUCLID.point2 FUNCT_3.one FUNCT_3.one)))
      (TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}))) := by
  have hc := th36 hG
  exact meets_of_mem (lseg2_right_mem hp (TOPS_1.Int_isSubset TR2_top _ _ hc)) hc

/-- `GOBOARD6:88` (`Th88`): `LSeg(p, G*(len G, width G) + |[1, 1]|) meets Int cell(G, len G, width G)`. -/
theorem th88 {G p : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) (hp : p ∈ TR2.carrier) :
    XBOOLE_0.meets
      (TOPREAL1.LSeg2 p (vadd (MATRIX_1.entry G (FINSEQ_1.len G) (MATRIX_1.width G)) (EUCLID.point2 FUNCT_3.one FUNCT_3.one)))
      (TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) (MATRIX_1.width G))) := by
  have hc := th37 hG
  exact meets_of_mem (lseg2_right_mem hp (TOPS_1.Int_isSubset TR2_top _ _ hc)) hc

/-- `GOBOARD6:89` (`Th89`): `LSeg(p, G*(1, width G) + |[-1, 1]|) meets Int cell(G, 0, width G)`. -/
theorem th89 {G p : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) (hp : p ∈ TR2.carrier) :
    XBOOLE_0.meets
      (TOPREAL1.LSeg2 p (vadd (MATRIX_1.entry G FUNCT_3.one (MATRIX_1.width G)) (EUCLID.point2 (XCMPLX_0.neg FUNCT_3.one) FUNCT_3.one)))
      (TOPS_1.Int TR2_top (GOBOARD5.cell G (∅ : TarskiSet.{u}) (MATRIX_1.width G))) := by
  have hc := th38 hG
  exact meets_of_mem (lseg2_right_mem hp (TOPS_1.Int_isSubset TR2_top _ _ hc)) hc

/-- `GOBOARD6:90` (`Th90`): `LSeg(p, G*(len G, 1) + |[1, -1]|) meets Int cell(G, len G, 0)`. -/
theorem th90 {G p : TarskiSet.{u}} (hG : GOBOARD1.isGoBoard G) (hp : p ∈ TR2.carrier) :
    XBOOLE_0.meets
      (TOPREAL1.LSeg2 p (vadd (MATRIX_1.entry G (FINSEQ_1.len G) FUNCT_3.one) (EUCLID.point2 FUNCT_3.one (XCMPLX_0.neg FUNCT_3.one))))
      (TOPS_1.Int TR2_top (GOBOARD5.cell G (FINSEQ_1.len G) (∅ : TarskiSet.{u}))) := by
  have hc := th39 hG
  exact meets_of_mem (lseg2_right_mem hp (TOPS_1.Int_isSubset TR2_top _ _ hc)) hc

/-- `GOBOARD6:91` (`Th91`): `Ball(p, r)` is a neighborhood of `p` in `TopSpaceMetr M` when `r > 0`. -/
theorem th91 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M)
    {p r : TarskiSet.{u}} (hp : p ∈ M.carrier) (hr : XREAL_0.isReal r) (hrpos : (∅ : TarskiSet.{u}) <ᵉ r) :
    CONNSP_2.isNeighborhoodOfPoint (PCOMPS_1.TopSpaceMetr M) p (METRIC_1.Ball M p r) := by
  have hne : M.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty p (h ▸ hp)
  refine ⟨METRIC_1.Ball_sub M p r, (TOPS_1.th22 (PCOMPS_1.th33 M) (METRIC_1.Ball_sub M p r)).mpr ?_⟩
  exact ⟨METRIC_1.Ball M p r, METRIC_1.Ball_sub M p r, lm4 hM.2.2.2 hp hr, TARSKI.subset_refl _, th1 hne hM.1 hp hrpos⟩

/-- `GOBOARD6:92` (`Th92`): in `TopSpaceMetr M`, `p ∈ Cl A ↔ ∀ r > 0, Ball(p, r) meets A`. -/
theorem th92 {M : METRIC_1.MetrStruct.{u}} (hM : METRIC_1.isMetrSpace M)
    {A p : TarskiSet.{u}} (hA : A ⊆ M.carrier) (hp : p ∈ M.carrier) :
    p ∈ PRE_TOPC.Cl (PCOMPS_1.TopSpaceMetr M) A ↔
      ∀ r, XREAL_0.isReal r → (∅ : TarskiSet.{u}) <ᵉ r → XBOOLE_0.meets (METRIC_1.Ball M p r) A := by
  have hcompl_sub : PRE_TOPC.compl (PCOMPS_1.TopSpaceMetr M).toOneSorted A ⊆ M.carrier :=
    fun x hx => ((XBOOLE_0.def5 _ _ _).mp hx).1
  have hcl_iff_not_int : p ∈ PRE_TOPC.Cl (PCOMPS_1.TopSpaceMetr M) A ↔
      p ∉ TOPS_1.Int (PCOMPS_1.TopSpaceMetr M) (PRE_TOPC.compl (PCOMPS_1.TopSpaceMetr M).toOneSorted A) := by
    unfold TOPS_1.Int
    have hA_top : A ⊆ (PCOMPS_1.TopSpaceMetr M).toOneSorted.carrier := hA
    rw [PRE_TOPC.th3 hA_top]
    constructor
    · intro hcl hint; exact ((XBOOLE_0.def5 _ _ _).mp hint).2 hcl
    · intro hnot
      exact Classical.byContradiction fun hnc => hnot ((XBOOLE_0.def5 _ _ _).mpr ⟨hp, hnc⟩)
  rw [hcl_iff_not_int, th4 hM hp hcompl_sub]
  constructor
  · intro hnot r hr hrpos hmiss
    refine hnot ⟨r, hr, hrpos, fun x hx => ?_⟩
    refine (XBOOLE_0.def5 _ _ _).mpr ⟨METRIC_1.Ball_sub M p r x hx, fun hxA => ?_⟩
    have hmem : x ∈ METRIC_1.Ball M p r ∩ A := (XBOOLE_0.def4 _ _ _).mpr ⟨hx, hxA⟩
    rw [hmiss] at hmem; exact not_mem_empty x hmem
  · intro hall ⟨r, hr, hrpos, hsub⟩
    refine hall r hr hrpos ?_
    apply TARSKI.extensionality; intro x
    refine ⟨fun hx => False.elim ?_, fun hx => False.elim (not_mem_empty x hx)⟩
    have ⟨hxB, hxA⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    exact ((XBOOLE_0.def5 _ _ _).mp (hsub x hxB)).2 hxA

/-- `GOBOARD6:93` (`Th93`): in `TOP-REAL n`, for `s > 0`,
    `p ∈ Cl A ↔ ∀ r, 0 < r ∧ r < s → Ball(p, r) meets A`. -/
theorem th93 {n A p s : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hA : A ⊆ (EUCLID.TOP_REAL n hn).carrier) (hp : p ∈ (EUCLID.Euclid n).carrier)
    (hs : XREAL_0.isReal s) (hspos : (∅ : TarskiSet.{u}) <ᵉ s) :
    p ∈ PRE_TOPC.Cl (EUCLID.TOP_REAL n hn).toTopStruct A ↔
      ∀ r, XREAL_0.isReal r → (∅ : TarskiSet.{u}) <ᵉ r → r <ᵉ s →
        XBOOLE_0.meets (METRIC_1.Ball (EUCLID.Euclid n) p r) A := by
  rw [EUCLID.def8_top hn]
  have hA' : A ⊆ (EUCLID.Euclid n).carrier := by rwa [← TOPREAL3.th8 hn]
  rw [th92 (EUCLID.Euclid_isMetrSpace hn) hA' hp]
  constructor
  · intro hall r hr hrpos _; exact hall r hr hrpos
  · intro hall r hr hrpos
    rcases XXREAL_0.le_connected (realE hr) (realE hs) with hrs | hsr
    · by_cases heq : r = s
      · subst heq
        have ⟨hpos2, hlt2⟩ := nonneg_half hr hrpos
        have hsub := PCOMPS_1.th1 (mem_to_isElement hp) (XREAL_0.div_isReal hr two_isReal) hr hlt2.1
        intro hmiss
        refine hall (r /ᶜ CARD_1.num2) (XREAL_0.div_isReal hr two_isReal) hpos2 hlt2 ?_
        apply TARSKI.extensionality; intro x
        refine ⟨fun hx => False.elim ?_, fun hx => False.elim (not_mem_empty x hx)⟩
        have ⟨hxB, hxA⟩ := (XBOOLE_0.def4 _ _ _).mp hx
        have hmem : x ∈ METRIC_1.Ball (EUCLID.Euclid n) p r ∩ A := (XBOOLE_0.def4 _ _ _).mpr ⟨hsub x hxB, hxA⟩
        rw [hmiss] at hmem; exact not_mem_empty x hmem
      · exact hall r hr hrpos ⟨hrs, heq⟩
    · have ⟨hpos2, hlt2⟩ := nonneg_half hs hspos
      have hle : s /ᶜ CARD_1.num2 ≤ᵉ r := XXREAL_0.th2 (realE (XREAL_0.div_isReal hs two_isReal)) (realE hs) (realE hr) hlt2.1 hsr
      have hsub := PCOMPS_1.th1 (mem_to_isElement hp) (XREAL_0.div_isReal hs two_isReal) hr hle
      intro hmiss
      refine hall (s /ᶜ CARD_1.num2) (XREAL_0.div_isReal hs two_isReal) hpos2 hlt2 ?_
      apply TARSKI.extensionality; intro x
      refine ⟨fun hx => False.elim ?_, fun hx => False.elim (not_mem_empty x hx)⟩
      have ⟨hxB, hxA⟩ := (XBOOLE_0.def4 _ _ _).mp hx
      have hmem : x ∈ METRIC_1.Ball (EUCLID.Euclid n) p r ∩ A := (XBOOLE_0.def4 _ _ _).mpr ⟨hsub x hxB, hxA⟩
      rw [hmiss] at hmem; exact not_mem_empty x hmem

end GOBOARD6
end
