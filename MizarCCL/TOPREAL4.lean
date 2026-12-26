module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_3
public import MizarCCL.PARTFUN1
public import MizarCCL.PARTFUN2
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_3
public import MizarCCL.FINSEQ_4
public import MizarCCL.PRE_TOPC
public import MizarCCL.CONNSP_1
public import MizarCCL.METRIC_1
public import MizarCCL.PCOMPS_1
public import MizarCCL.TBSP_1
public import MizarCCL.RLTOPSP1
public import MizarCCL.EUCLID
public import MizarCCL.TOPMETR
public import MizarCCL.TOPREAL1
public import MizarCCL.TOPREAL2
public import MizarCCL.TOPREAL3

/-!
# TOPREAL4: Connectedness Conditions Using Polygonal Arcs

Mizar article `TOPREAL4` by Yatsuka Nakamura and Jarosław Kotowicz (1992).
Formalizes special polygonal arcs joining two points (`is_S-P_arc_joining`),
special polygons (`being_special_polygon`), regions (`being_Region`),
truncation and extension of special sequences (`being_S-Seq`), and the theorem
that every open connected subset (region) of `TOP-REAL 2` is polygonal-arc-connected.
-/

@[expose] public section

namespace TOPREAL4

open TARSKI XBOOLE_0

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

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

private theorem zero_add_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : ∅ +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (realC zero_isReal) (realC ha), XCMPLX_0.add_real ha zero_isReal]
  exact ARYTM_0.th11 ha zero_isReal rfl

private theorem one_add_one : (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one = CARD_1.num2 := by
  rw [← NAT_1.th38 one_isNat, one_eq_num1]; rfl

private theorem two_add_one : (CARD_1.num2 : TarskiSet.{u}) +ᶜ FUNCT_3.one = CARD_1.num3 := by
  rw [← NAT_1.th38 EUCLID.two_isNatural]; rfl

private theorem one_le_two : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ CARD_1.num2 := by
  have := (XREAL_1.th6 zero_isReal one_isReal one_isReal).mp XREAL_0.lm8
  rwa [zero_add_c one_isReal, one_add_one] at this

private theorem one_ne_two : (FUNCT_3.one : TarskiSet.{u}) ≠ CARD_1.num2 := by
  intro h
  have h1in2 : (FUNCT_3.one : TarskiSet.{u}) ∈ CARD_1.num2 := by
    apply (XBOOLE_0.def3 CARD_1.num1 (TARSKI.singleton CARD_1.num1) FUNCT_3.one).mpr
    right; exact (TARSKI.def1 _ _).mpr one_eq_num1
  rw [← h] at h1in2
  have h10 : (FUNCT_3.one : TarskiSet.{u}) = ∅ := (TARSKI.def1 _ _).mp h1in2
  have h0in1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 _ _).mpr rfl
  rw [h10] at h0in1
  exact (XBOOLE_0.empty_iff ∅).mp h0in1

private theorem one_lt_two : (FUNCT_3.one : TarskiSet.{u}) <ᵉ CARD_1.num2 :=
  ⟨one_le_two, one_ne_two⟩

private theorem coord1_isReal {p : TarskiSet.{u}} (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    XREAL_0.isReal (EUCLID.coord1 p) := by
  obtain ⟨x, y, hx, _, rfl⟩ := EUCLID.th51 hp; rw [(EUCLID.th52 x y).1]; exact hx

private theorem coord2_isReal {p : TarskiSet.{u}} (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    XREAL_0.isReal (EUCLID.coord2 p) := by
  obtain ⟨x, y, _, hy, rfl⟩ := EUCLID.th51 hp; rw [(EUCLID.th52 x y).2]; exact hy

private theorem finseq3_of_TR2 {p1 p2 p3 : TarskiSet.{u}}
    (hp1 : p1 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hp2 : p2 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hp3 : p3 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier (FINSEQ_1.tripleSeq p1 p2 p3) := by
  have hseq := FINSEQ_1.tripleSeq_isFinSequence p1 p2 p3
  refine ⟨hseq, ?_⟩
  intro y hy
  obtain ⟨k, hk, rfl⟩ := (FUNCT_1.def3 hseq.1.2).mp hy
  have h45 := (FINSEQ_1.th45 hseq).mp rfl
  have hdom : RELAT_1.dom (FINSEQ_1.tripleSeq p1 p2 p3) = FINSEQ_1.Seg CARD_1.num3 := by
    rw [← FINSEQ_1.def3 hseq, h45.1]
  rw [hdom] at hk
  obtain ⟨hk_nat, h1le, hle3⟩ := (FINSEQ_1.def1 CARD_1.num3 k).mp hk
  by_cases h1 : k = FUNCT_3.one
  · rw [h1, h45.2.1]; exact hp1
  · have h1lt : FUNCT_3.one <ᵉ k := ⟨h1le, Ne.symm h1⟩
    have h2le : CARD_1.num2 ≤ᵉ k := by
      rcases XXREAL_0.le_connected (realE two_isReal) (realE (nat_isReal hk_nat)) with h | hle
      · exact h
      · by_cases h2k : k = CARD_1.num2
        · rw [h2k]; exact XXREAL_0.le_refl (realE two_isReal)
        · have hlt : k <ᵉ FUNCT_3.one +ᶜ FUNCT_3.one := by rw [one_add_one]; exact ⟨hle, h2k⟩
          have hkle1 := (NAT_1.th13 hk_nat one_isNat).mp hlt
          exact False.elim (h1lt.2 (XXREAL_0.th1 (realE one_isReal) (realE (nat_isReal hk_nat)) h1lt.1 hkle1))
    by_cases h2 : k = CARD_1.num2
    · rw [h2, h45.2.2.1]; exact hp2
    · have h2lt : CARD_1.num2 <ᵉ k := ⟨h2le, Ne.symm h2⟩
      have h3le : CARD_1.num3 ≤ᵉ k := by
        rcases XXREAL_0.le_connected (realE three_isReal) (realE (nat_isReal hk_nat)) with h | hle
        · exact h
        · by_cases h3k : k = CARD_1.num3
          · rw [h3k]; exact XXREAL_0.le_refl (realE three_isReal)
          · have hlt : k <ᵉ CARD_1.num2 +ᶜ FUNCT_3.one := by rw [two_add_one]; exact ⟨hle, h3k⟩
            have hkle2 := (NAT_1.th13 hk_nat EUCLID.two_isNatural).mp hlt
            exact False.elim (h2lt.2 (XXREAL_0.th1 (realE two_isReal) (realE (nat_isReal hk_nat)) h2lt.1 hkle2))
      have hk3 : k = CARD_1.num3 :=
        XXREAL_0.th1 (realE (nat_isReal hk_nat)) (realE three_isReal) hle3 h3le
      rw [hk3, h45.2.2.2]; exact hp3

-- ============================================================================
-- Definitions (Def1 - Def3)
-- ============================================================================

/-- `TOPREAL4:def 1` (`P is_S-P_arc_joining p, q`): `P` is the polygonal arc `L~ f`
of a special sequence `f` in `TOP-REAL 2` starting at `p = f/.1` and ending at `q = f/.len f`. -/
def isSP_ArcJoining (P p q : TarskiSet.{u}) : Prop :=
  ∃ f, FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f ∧
    TOPREAL1.isBeingSSeq f ∧
    P = TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f ∧
    p = PARTFUN1.apply_at f FUNCT_3.one ∧
    q = PARTFUN1.apply_at f (FINSEQ_1.len f)

/-- `TOPREAL4:def 2` (`P is being_special_polygon`): `P` is the union of two
special polygonal arcs joining two distinct points `p1 ≠ p2` of `P` that meet only at `{p1, p2}`. -/
def isBeingSpecialPolygon (P : TarskiSet.{u}) : Prop :=
  ∃ p1 p2 P1 P2,
    p1 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier ∧
    p2 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier ∧
    P1 ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧
    P2 ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧
    p1 ≠ p2 ∧ p1 ∈ P ∧ p2 ∈ P ∧
    isSP_ArcJoining P1 p1 p2 ∧
    isSP_ArcJoining P2 p1 p2 ∧
    P1 ∩ P2 = TARSKI.upair p1 p2 ∧
    P = P1 ∪ P2

/-- `TOPREAL4:def 3` (`P is being_Region`): `P` is an open connected subset of `T`. -/
def isBeingRegion (T : PRE_TOPC.TopStruct.{u}) (P : TarskiSet.{u}) : Prop :=
  PRE_TOPC.isOpen T P ∧ CONNSP_1.isConnected T P

-- ============================================================================
-- Section 1: Basic properties and polygonal arcs in open balls (Th1 - Th10)
-- ============================================================================

/-- `TOPREAL4:1` (`Th1`): an S-P arc joining `p, q` is a `being_S-P_arc`. -/
theorem th1 {P p q : TarskiSet.{u}}
    (h : isSP_ArcJoining P p q) :
    TOPREAL1.isBeingSPArc P := by
  rcases h with ⟨f, hf, hS, hP, _, _⟩
  exact ⟨f, hf, hS, hP⟩

/-- `TOPREAL4:2` (`Th2`): an S-P arc joining `p, q` is an arc of `p, q` in `TOP-REAL 2`. -/
theorem th2 {P p q : TarskiSet.{u}}
    (h : isSP_ArcJoining P p q) :
    TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct P p q := by
  rcases h with ⟨f, hf, hS, rfl, rfl, rfl⟩
  exact TOPREAL1.th25 hf hS

/-- `TOPREAL4:3` (`Th3`): the endpoints of an S-P arc joining `p, q` belong to it. -/
theorem th3 {P p q : TarskiSet.{u}}
    (h : isSP_ArcJoining P p q) :
    p ∈ P ∧ q ∈ P :=
  TOPREAL1.th1 (th2 h)

/-- `TOPREAL4:4` (unnamed): the endpoints of an S-P arc joining `p, q` are distinct. -/
theorem th4 {P p q : TarskiSet.{u}}
    (h : isSP_ArcJoining P p q) :
    p ≠ q := by
  intro hpq
  rcases h with ⟨f, hf, hS, _, rfl, hq⟩
  have h11 := hS.1
  have hlen2 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f := hS.2.1
  have hlen_nat : ORDINAL1.isNatural (FINSEQ_1.len f) := FINSEQ_1.len_isNatural hf.1
  have hlen_real : XREAL_0.isReal (FINSEQ_1.len f) := nat_isReal hlen_nat
  have h1le_len : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE hlen_real) one_le_two hlen2
  have h1ne_len : (FUNCT_3.one : TarskiSet.{u}) ≠ FINSEQ_1.len f := by
    intro heq
    rw [← heq] at hlen2
    exact one_lt_two.2 (XXREAL_0.th1 (realE one_isReal) (realE two_isReal) one_le_two hlen2)
  have hdom_eq : RELAT_1.dom f = FINSEQ_1.Seg (FINSEQ_1.len f) :=
    (FINSEQ_1.def3 hf.1).symm
  have h1dom : FUNCT_3.one ∈ RELAT_1.dom f := by
    rw [hdom_eq]
    exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), h1le_len⟩
  have hlendom : FINSEQ_1.len f ∈ RELAT_1.dom f := by
    rw [hdom_eq]
    exact (FINSEQ_1.th1 hlen_nat).mpr ⟨h1le_len, XXREAL_0.le_refl (realE hlen_real)⟩
  have hEq : FUNCT_1.apply f FUNCT_3.one = FUNCT_1.apply f (FINSEQ_1.len f) := by
    have h1 : PARTFUN1.apply_at f FUNCT_3.one = FUNCT_1.apply f FUNCT_3.one :=
      PARTFUN1.def6 hf.1.1 hf.2 h1dom
    have h2 : PARTFUN1.apply_at f (FINSEQ_1.len f) = FUNCT_1.apply f (FINSEQ_1.len f) :=
      PARTFUN1.def6 hf.1.1 hf.2 hlendom
    rw [← h1, ← h2]; exact hpq.trans hq
  exact h1ne_len (h11 FUNCT_3.one (FINSEQ_1.len f) h1dom hlendom hEq)

/-- `TOPREAL4:5` (unnamed): every special polygon is a simple closed curve. -/
theorem th5 {P : TarskiSet.{u}}
    (hP : P ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (h : isBeingSpecialPolygon P) :
    TOPREAL2.isBeingSimpleClosedCurve P := by
  rcases h with ⟨p1, p2, P1, P2, hp1, hp2, hP1sub, hP2sub, hne, hp1P, hp2P, h1, h2, hinter, hunion⟩
  have hPne : P ≠ (∅ : TarskiSet.{u}) := fun h0 => (XBOOLE_0.empty_iff p1).mp (h0 ▸ hp1P)
  have hP1ne : P1 ≠ (∅ : TarskiSet.{u}) := TOPREAL1.th26 (th1 h1)
  have hP2ne : P2 ≠ (∅ : TarskiSet.{u}) := TOPREAL1.th26 (th1 h2)
  exact (TOPREAL2.th6 hP hPne).mpr
    ⟨p1, p2, P1, P2, hp1, hp2, hP1ne, hP1sub, hP2ne, hP2sub,
      hne, hp1P, hp2P, th2 h1, th2 h2, hunion, hinter⟩

/-- `TOPREAL4:6` (`Th6`): vertical 3-point special sequence inside a ball `Ball(u, r)`. -/
theorem th6 {p q u r f : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hu : u ∈ (EUCLID.Euclid CARD_1.num2).carrier)
    (hr : XREAL_0.isReal r)
    (h1 : EUCLID.coord1 p = EUCLID.coord1 q)
    (h2 : EUCLID.coord2 p ≠ EUCLID.coord2 q)
    (hpB : p ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hqB : q ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hf : f = FINSEQ_1.tripleSeq p
      (EUCLID.point2 (EUCLID.coord1 p) ((EUCLID.coord2 p +ᶜ EUCLID.coord2 q) /ᶜ CARD_1.num2)) q) :
    TOPREAL1.isBeingSSeq f ∧
    PARTFUN1.apply_at f FUNCT_3.one = p ∧
    PARTFUN1.apply_at f (FINSEQ_1.len f) = q ∧
    isSP_ArcJoining (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f) p q ∧
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f ⊆ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r := by
  have h36 := TOPREAL3.th36 hp hq h1 h2 hf
  let m := EUCLID.point2 (EUCLID.coord1 p) ((EUCLID.coord2 p +ᶜ EUCLID.coord2 q) /ᶜ CARD_1.num2)
  have hm_car : m ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
    EUCLID.point2_mem_TOP_REAL_2 (coord1_isReal hp)
      (XREAL_0.div_isReal (XREAL_0.add_isReal (coord2_isReal hp) (coord2_isReal hq)) two_isReal)
  have hf_seq : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f := by
    rw [hf]; exact finseq3_of_TR2 hp hm_car hq
  have hp_eq : p = EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 p) := EUCLID.th53 hp
  have hq_eq : q = EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 q) := EUCLID.th53 hq
  have hmB : m ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r := by
    apply TOPREAL3.th23 (coord1_isReal hp) (coord2_isReal hp) (coord2_isReal hq) hu hr
    · rwa [← hp_eq]
    · rw [h1]; rwa [← hq_eq]
  have hseg1 : TOPREAL1.LSeg2 p m ⊆ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r :=
    TOPREAL3.th21 EUCLID.two_isNatural hp hm_car hu hr hpB hmB
  have hseg2 : TOPREAL1.LSeg2 m q ⊆ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r :=
    TOPREAL3.th21 EUCLID.two_isNatural hm_car hq hu hr hmB hqB
  have hL : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f =
      TOPREAL1.LSeg2 p m ∪ TOPREAL1.LSeg2 m q := by
    rw [hf]; exact TOPREAL3.th16 p m q
  refine ⟨h36.2.2, h36.1, h36.2.1, ⟨f, hf_seq, h36.2.2, rfl, h36.1.symm, h36.2.1.symm⟩, ?_⟩
  rw [hL]
  exact XBOOLE_1.th8 hseg1 hseg2

/-- `TOPREAL4:7` (`Th7`): horizontal 3-point special sequence inside a ball `Ball(u, r)`. -/
theorem th7 {p q u r f : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hu : u ∈ (EUCLID.Euclid CARD_1.num2).carrier)
    (hr : XREAL_0.isReal r)
    (h1 : EUCLID.coord1 p ≠ EUCLID.coord1 q)
    (h2 : EUCLID.coord2 p = EUCLID.coord2 q)
    (hpB : p ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hqB : q ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hf : f = FINSEQ_1.tripleSeq p
      (EUCLID.point2 ((EUCLID.coord1 p +ᶜ EUCLID.coord1 q) /ᶜ CARD_1.num2) (EUCLID.coord2 p)) q) :
    TOPREAL1.isBeingSSeq f ∧
    PARTFUN1.apply_at f FUNCT_3.one = p ∧
    PARTFUN1.apply_at f (FINSEQ_1.len f) = q ∧
    isSP_ArcJoining (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f) p q ∧
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f ⊆ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r := by
  have h37 := TOPREAL3.th37 hp hq h1 h2 hf
  let m := EUCLID.point2 ((EUCLID.coord1 p +ᶜ EUCLID.coord1 q) /ᶜ CARD_1.num2) (EUCLID.coord2 p)
  have hm_car : m ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
    EUCLID.point2_mem_TOP_REAL_2
      (XREAL_0.div_isReal (XREAL_0.add_isReal (coord1_isReal hp) (coord1_isReal hq)) two_isReal)
      (coord2_isReal hp)
  have hf_seq : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f := by
    rw [hf]; exact finseq3_of_TR2 hp hm_car hq
  have hp_eq : p = EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 p) := EUCLID.th53 hp
  have hq_eq : q = EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 q) := EUCLID.th53 hq
  have hmB : m ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r := by
    apply TOPREAL3.th24 (coord1_isReal hp) (coord1_isReal hq) (coord2_isReal hp) hu hr
    · rwa [← hp_eq]
    · rw [h2]; rwa [← hq_eq]
  have hseg1 : TOPREAL1.LSeg2 p m ⊆ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r :=
    TOPREAL3.th21 EUCLID.two_isNatural hp hm_car hu hr hpB hmB
  have hseg2 : TOPREAL1.LSeg2 m q ⊆ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r :=
    TOPREAL3.th21 EUCLID.two_isNatural hm_car hq hu hr hmB hqB
  have hL : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f =
      TOPREAL1.LSeg2 p m ∪ TOPREAL1.LSeg2 m q := by
    rw [hf]; exact TOPREAL3.th16 p m q
  refine ⟨h37.2.2, h37.1, h37.2.1, ⟨f, hf_seq, h37.2.2, rfl, h37.1.symm, h37.2.1.symm⟩, ?_⟩
  rw [hL]
  exact XBOOLE_1.th8 hseg1 hseg2

/-- `TOPREAL4:8` (`Th8`): L-shaped 3-point special sequence via `|[p`1, q`2]|` inside `Ball(u, r)`. -/
theorem th8 {p q u r f : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hu : u ∈ (EUCLID.Euclid CARD_1.num2).carrier)
    (hr : XREAL_0.isReal r)
    (h1 : EUCLID.coord1 p ≠ EUCLID.coord1 q)
    (h2 : EUCLID.coord2 p ≠ EUCLID.coord2 q)
    (hpB : p ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hqB : q ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hmB : EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 q) ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hf : f = FINSEQ_1.tripleSeq p (EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 q)) q) :
    TOPREAL1.isBeingSSeq f ∧
    PARTFUN1.apply_at f FUNCT_3.one = p ∧
    PARTFUN1.apply_at f (FINSEQ_1.len f) = q ∧
    isSP_ArcJoining (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f) p q ∧
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f ⊆ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r := by
  have h34 := TOPREAL3.th34 hp hq h1 h2 hf
  let m := EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 q)
  have hm_car : m ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
    EUCLID.point2_mem_TOP_REAL_2 (coord1_isReal hp) (coord2_isReal hq)
  have hf_seq : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f := by
    rw [hf]; exact finseq3_of_TR2 hp hm_car hq
  have hseg1 : TOPREAL1.LSeg2 p m ⊆ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r :=
    TOPREAL3.th21 EUCLID.two_isNatural hp hm_car hu hr hpB hmB
  have hseg2 : TOPREAL1.LSeg2 m q ⊆ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r :=
    TOPREAL3.th21 EUCLID.two_isNatural hm_car hq hu hr hmB hqB
  have hL : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f =
      TOPREAL1.LSeg2 p m ∪ TOPREAL1.LSeg2 m q := by
    rw [hf]; exact TOPREAL3.th16 p m q
  refine ⟨h34.2.2, h34.1, h34.2.1, ⟨f, hf_seq, h34.2.2, rfl, h34.1.symm, h34.2.1.symm⟩, ?_⟩
  rw [hL]
  exact XBOOLE_1.th8 hseg1 hseg2

/-- `TOPREAL4:9` (`Th9`): L-shaped 3-point special sequence via `|[q`1, p`2]|` inside `Ball(u, r)`. -/
theorem th9 {p q u r f : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hu : u ∈ (EUCLID.Euclid CARD_1.num2).carrier)
    (hr : XREAL_0.isReal r)
    (h1 : EUCLID.coord1 p ≠ EUCLID.coord1 q)
    (h2 : EUCLID.coord2 p ≠ EUCLID.coord2 q)
    (hpB : p ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hqB : q ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hmB : EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 p) ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hf : f = FINSEQ_1.tripleSeq p (EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 p)) q) :
    TOPREAL1.isBeingSSeq f ∧
    PARTFUN1.apply_at f FUNCT_3.one = p ∧
    PARTFUN1.apply_at f (FINSEQ_1.len f) = q ∧
    isSP_ArcJoining (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f) p q ∧
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f ⊆ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r := by
  have h35 := TOPREAL3.th35 hp hq h1 h2 hf
  let m := EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 p)
  have hm_car : m ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
    EUCLID.point2_mem_TOP_REAL_2 (coord1_isReal hq) (coord2_isReal hp)
  have hf_seq : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f := by
    rw [hf]; exact finseq3_of_TR2 hp hm_car hq
  have hseg1 : TOPREAL1.LSeg2 p m ⊆ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r :=
    TOPREAL3.th21 EUCLID.two_isNatural hp hm_car hu hr hpB hmB
  have hseg2 : TOPREAL1.LSeg2 m q ⊆ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r :=
    TOPREAL3.th21 EUCLID.two_isNatural hm_car hq hu hr hmB hqB
  have hL : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f =
      TOPREAL1.LSeg2 p m ∪ TOPREAL1.LSeg2 m q := by
    rw [hf]; exact TOPREAL3.th16 p m q
  refine ⟨h35.2.2, h35.1, h35.2.1, ⟨f, hf_seq, h35.2.2, rfl, h35.1.symm, h35.2.1.symm⟩, ?_⟩
  rw [hL]
  exact XBOOLE_1.th8 hseg1 hseg2

/-- `TOPREAL4:10` (`Th10`): any two distinct points in an open ball `Ball(u, r)`
can be joined by an S-P arc contained in `Ball(u, r)`. -/
theorem th10 {p q u r : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hu : u ∈ (EUCLID.Euclid CARD_1.num2).carrier)
    (hr : XREAL_0.isReal r)
    (hne : p ≠ q)
    (hpB : p ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hqB : q ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r) :
    ∃ P, P ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧
      isSP_ArcJoining P p q ∧
      P ⊆ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r := by
  by_cases h1 : EUCLID.coord1 p = EUCLID.coord1 q
  · have h2 : EUCLID.coord2 p ≠ EUCLID.coord2 q := fun h2 => hne (TOPREAL3.th6 hp hq h1 h2)
    let f := FINSEQ_1.tripleSeq p
      (EUCLID.point2 (EUCLID.coord1 p) ((EUCLID.coord2 p +ᶜ EUCLID.coord2 q) /ᶜ CARD_1.num2)) q
    have h6 := th6 hp hq hu hr h1 h2 hpB hqB rfl
    exact ⟨TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f,
      TOPREAL1.L_tilde_subset EUCLID.two_isNatural, h6.2.2.2.1, h6.2.2.2.2⟩
  · by_cases h2 : EUCLID.coord2 p = EUCLID.coord2 q
    · let f := FINSEQ_1.tripleSeq p
        (EUCLID.point2 ((EUCLID.coord1 p +ᶜ EUCLID.coord1 q) /ᶜ CARD_1.num2) (EUCLID.coord2 p)) q
      have h7 := th7 hp hq hu hr h1 h2 hpB hqB rfl
      exact ⟨TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f,
        TOPREAL1.L_tilde_subset EUCLID.two_isNatural, h7.2.2.2.1, h7.2.2.2.2⟩
    · have hp_eq : p = EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 p) := EUCLID.th53 hp
      have hq_eq : q = EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 q) := EUCLID.th53 hq
      have h25 := TOPREAL3.th25 (coord1_isReal hp) (coord2_isReal hp)
        (coord1_isReal hq) (coord2_isReal hq) hu hr
        (hp_eq ▸ hpB) (hq_eq ▸ hqB)
      rcases h25 with hm1 | hm2
      · let f := FINSEQ_1.tripleSeq p (EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 q)) q
        have h8 := th8 hp hq hu hr h1 h2 hpB hqB hm1 rfl
        exact ⟨TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f,
          TOPREAL1.L_tilde_subset EUCLID.two_isNatural, h8.2.2.2.1, h8.2.2.2.2⟩
      · let f := FINSEQ_1.tripleSeq p (EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 p)) q
        have h9 := th9 hp hq hu hr h1 h2 hpB hqB hm2 rfl
        exact ⟨TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f,
          TOPREAL1.L_tilde_subset EUCLID.two_isNatural, h9.2.2.2.1, h9.2.2.2.2⟩

/-! ### Helper lemmas for truncation and extension (Th11–Th19) -/

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun hx => XBOOLE_0.emptySet_empty ⟨x, hx⟩

private theorem tr2_nonempty : (TOPREAL1.TOP_REAL_2.{u}.carrier : TarskiSet.{u}) ≠ ∅ := by
  intro h
  have hp := EUCLID.point2_mem_TOP_REAL_2 (zero_isReal.{u}) (zero_isReal.{u})
  rw [h] at hp
  exact not_mem_empty _ hp

private theorem apply_at_mem_carrier {f k : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hk : k ∈ RELAT_1.dom f) :
    PARTFUN1.apply_at f k ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := by
  have hrng : FUNCT_1.apply f k ∈ RELAT_1.rng f :=
    (FUNCT_1.def3 hf.1.1.2).mpr ⟨k, hk, rfl⟩
  exact hf.2 _ hrng

private theorem finseq_cut_of_TR2 {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hi : ORDINAL1.isNatural i) :
    FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier (FINSEQ_1.cut f i) := by
  have hcut_fs : FINSEQ_1.isFinSequence (FINSEQ_1.cut f i) := FINSEQ_1.cut_isFinSequence hf.1 hi
  refine ⟨hcut_fs, fun y hy => ?_⟩
  rcases (FUNCT_1.def3 hcut_fs.1.2).mp hy with ⟨x, hx, rfl⟩
  have hxs : x ∈ RELAT_1.dom f ∧ x ∈ FINSEQ_1.Seg i :=
    (XBOOLE_0.def4 _ _ _).mp ((RELAT_1.th61 (R := f) (X := FINSEQ_1.Seg i)).symm ▸ hx)
  have happ : FUNCT_1.apply (FINSEQ_1.cut f i) x = FUNCT_1.apply f x :=
    FUNCT_1.th49 hf.1.1.2 hxs.2
  rw [happ]
  exact hf.2 _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨x, hxs.1, rfl⟩)

private theorem finseq_concat_of_TR2 {f g : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hg : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier g) :
    FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier (FINSEQ_1.concat f g) := by
  have hcat := FINSEQ_1.concat_isFinSequence hf.1 hg.1
  refine ⟨hcat, fun y hy => ?_⟩
  have hrng : RELAT_1.rng (FINSEQ_1.concat f g) = RELAT_1.rng f ∪ RELAT_1.rng g :=
    FINSEQ_1.th31 hf.1 hg.1
  rw [hrng] at hy
  rcases (XBOOLE_0.def3 _ _ _).mp hy with h1 | h2
  · exact hf.2 _ h1
  · exact hg.2 _ h2

private theorem finseq_single_of_TR2 {p : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier (FINSEQ_1.singletonSeq p) := by
  have hs := FINSEQ_1.singletonSeq_isFinSequence p
  refine ⟨hs, fun y hy => ?_⟩
  rw [((FINSEQ_1.th38 hs).mp rfl).2] at hy
  rwa [(TARSKI.def1 p y).mp hy]

private theorem dom_cut_eq_seg {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f)
    (hi : ORDINAL1.isNatural i)
    (hle : i ≤ᵉ FINSEQ_1.len f) :
    RELAT_1.dom (FINSEQ_1.cut f i) = FINSEQ_1.Seg i := by
  have hdomf : RELAT_1.dom f = FINSEQ_1.Seg (FINSEQ_1.len f) := (FINSEQ_1.def3 hf).symm
  have hsub : FINSEQ_1.Seg i ⊆ FINSEQ_1.Seg (FINSEQ_1.len f) :=
    (FINSEQ_1.th5 hi (FINSEQ_1.len_isNatural hf)).mp hle
  calc RELAT_1.dom (FINSEQ_1.cut f i)
      = RELAT_1.dom f ∩ FINSEQ_1.Seg i := RELAT_1.th61
    _ = FINSEQ_1.Seg (FINSEQ_1.len f) ∩ FINSEQ_1.Seg i := by rw [hdomf]
    _ = FINSEQ_1.Seg i := by rw [XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hsub

private theorem len_cut_eq {f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f)
    (hi : ORDINAL1.isNatural i)
    (hle : i ≤ᵉ FINSEQ_1.len f) :
    FINSEQ_1.len (FINSEQ_1.cut f i) = i :=
  FINSEQ_1.len_eq_of_dom (FINSEQ_1.cut_isFinSequence hf hi) hi (dom_cut_eq_seg hf hi hle)

private theorem L_tilde_cut_one {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (h1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f) :
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f FUNCT_3.one) = ∅ := by
  have hcut := finseq_cut_of_TR2 hf one_isNat
  have hlen : FINSEQ_1.len (FINSEQ_1.cut f FUNCT_3.one) = FUNCT_3.one :=
    len_cut_eq hf.1 one_isNat h1
  exact (TOPREAL1.th22 EUCLID.two_isNatural hcut).mp (Or.inr hlen)

private theorem empty_union (A : TarskiSet.{u}) : (∅ : TarskiSet.{u}) ∪ A = A := by
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.def3]
  exact ⟨fun h => h.elim (fun h0 => False.elim (not_mem_empty x h0)) id, Or.inr⟩

private theorem mem_dom_iff_bounds {f k : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hk : ORDINAL1.isNatural k) :
    k ∈ RELAT_1.dom f ↔ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k ∧ k ≤ᵉ FINSEQ_1.len f := by
  rw [← FINSEQ_1.def3 hf]
  exact FINSEQ_1.th1 hk

private theorem mem_seg_isNat {n x : TarskiSet.{u}} (hx : x ∈ FINSEQ_1.Seg n) :
    ORDINAL1.isNatural x :=
  (ORDINAL1.def12 x).mpr (FINSEQ_1.seg_subset_NAT n x hx)

private theorem nat_le_succ {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    k ≤ᵉ k +ᶜ FUNCT_3.one := NAT_1.th11 hk one_isNat


private theorem nat_add_one_le_of_lt {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hlt : a <ᵉ b) :
    a +ᶜ FUNCT_3.one ≤ᵉ b := by
  have h1 := NAT_1.th13 ha hb
  by_cases hle : a +ᶜ FUNCT_3.one ≤ᵉ b
  · exact hle
  · have hlt2 : b <ᵉ a +ᶜ FUNCT_3.one := by
      rcases XXREAL_0.le_connected (realE (XREAL_0.add_isReal (nat_isReal ha) one_isReal)) (realE (nat_isReal hb)) with h | h
      · exact False.elim (hle h)
      · exact ⟨h, fun heq => hle (heq ▸ XXREAL_0.le_refl (realE (nat_isReal hb)))⟩
    have hba : b ≤ᵉ a := (NAT_1.th13 hb ha).mp hlt2
    exact False.elim (hlt.2 (XXREAL_0.th1 (realE (nat_isReal ha)) (realE (nat_isReal hb)) hlt.1 hba))

private theorem nat_le_of_add_one_le_add_one {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (hle : a +ᶜ FUNCT_3.one ≤ᵉ b +ᶜ FUNCT_3.one) : a ≤ᵉ b :=
  (XREAL_1.th6 (nat_isReal ha) (nat_isReal hb) one_isReal).mpr hle

private theorem nat_lt_or_eq_of_le {a b : TarskiSet.{u}} (hle : a ≤ᵉ b) :
    a <ᵉ b ∨ a = b := by
  by_cases h : a = b
  · exact Or.inr h
  · exact Or.inl ⟨hle, h⟩

private theorem nat_le_of_lt_add_one {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hlt : a <ᵉ b +ᶜ FUNCT_3.one) :
    a ≤ᵉ b :=
  (NAT_1.th13 ha hb).mp hlt

private theorem add_two_eq {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    k +ᶜ CARD_1.num2 = (k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one := by
  rw [← one_add_one]
  exact XCMPLX_1.th1 (realC (nat_isReal hk)) (realC one_isReal) (realC one_isReal)

/-- TOPREAL4:11 (Th11): horizontal truncation of the first segment of an S-Seq. -/
theorem th11 {p f h : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : p ≠ PARTFUN1.apply_at f FUNCT_3.one)
    (h2 : EUCLID.coord2 (PARTFUN1.apply_at f FUNCT_3.one) = EUCLID.coord2 p)
    (hsseq : TOPREAL1.isBeingSSeq f)
    (hpL : p ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f FUNCT_3.one)
    (hh : h = FINSEQ_1.tripleSeq (PARTFUN1.apply_at f FUNCT_3.one)
      (EUCLID.point2 ((EUCLID.coord1 (PARTFUN1.apply_at f FUNCT_3.one) +ᶜ EUCLID.coord1 p) /ᶜ CARD_1.num2)
        (EUCLID.coord2 (PARTFUN1.apply_at f FUNCT_3.one))) p) :
    TOPREAL1.isBeingSSeq h ∧
    PARTFUN1.apply_at h FUNCT_3.one = PARTFUN1.apply_at f FUNCT_3.one ∧
    PARTFUN1.apply_at h (FINSEQ_1.len h) = p ∧
    isSP_ArcJoining (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h)
      (PARTFUN1.apply_at f FUNCT_3.one) p ∧
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h ⊆
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f ∧
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h =
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f FUNCT_3.one) ∪
        TOPREAL1.LSeg2 (PARTFUN1.apply_at f FUNCT_3.one) p := by
  let p1 := PARTFUN1.apply_at f FUNCT_3.one
  let q := PARTFUN1.apply_at f (FUNCT_3.one +ᶜ FUNCT_3.one)
  have hlen2 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f := hsseq.2.1
  have hlen1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1)))
      one_le_two hlen2
  have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f :=
    (mem_dom_iff_bounds hf.1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), hlen1⟩
  have h2dom : (FUNCT_3.one +ᶜ FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f := by
    rw [one_add_one]
    exact (mem_dom_iff_bounds hf.1 EUCLID.two_isNatural).mpr ⟨one_le_two, hlen2⟩
  have hp1 : p1 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := apply_at_mem_carrier hf h1dom
  have hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := apply_at_mem_carrier hf h2dom
  have hseg1 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f FUNCT_3.one = TOPREAL1.LSeg2 p1 q :=
    TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural (XXREAL_0.le_refl (realE one_isReal)) (by rw [one_add_one]; exact hlen2)
  have h1ne : EUCLID.coord1 p1 ≠ EUCLID.coord1 p :=
    fun heq => hne (TOPREAL3.th6 hp1 hp heq h2).symm
  have h37 := TOPREAL3.th37 hp1 hp h1ne h2 hh
  let mid := EUCLID.point2 ((EUCLID.coord1 p1 +ᶜ EUCLID.coord1 p) /ᶜ CARD_1.num2) (EUCLID.coord2 p1)
  have hmid_car : mid ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
    EUCLID.point2_mem_TOP_REAL_2
      (XREAL_0.div_isReal (XREAL_0.add_isReal (coord1_isReal hp1) (coord1_isReal hp)) two_isReal)
      (coord2_isReal hp1)
  have hh_seq : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier h := by
    rw [hh]; exact finseq3_of_TR2 hp1 hmid_car hp
  have hLh : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h = TOPREAL1.LSeg2 p1 p := by
    rw [hh, TOPREAL3.th16 p1 mid p]
    exact (TOPREAL1.th5 EUCLID.two_isNatural hmid_car hp1 hp
      (TOPREAL3.th13 hp1 hp h1ne h2)).symm
  have hsub_seg : TOPREAL1.LSeg2 p1 p ⊆ TOPREAL1.LSeg2 p1 q := by
    have hV := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
    have hp_in : p ∈ TOPREAL1.LSeg2 p1 q := hseg1 ▸ hpL
    exact TOPREAL1.th6 EUCLID.two_isNatural hp1 hq hp1 hp (RLTOPSP1.th68 hV hp1 hq) hp_in
  have hsub_L : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h ⊆
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f := by
    rw [hLh]
    exact XBOOLE_1.th1 hsub_seg (hseg1 ▸ TOPREAL3.th19 EUCLID.two_isNatural one_isNat)
  have hcut1 : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f FUNCT_3.one) = ∅ :=
    L_tilde_cut_one hf hlen1
  refine ⟨h37.2.2, h37.1, h37.2.1, ⟨h, hh_seq, h37.2.2, rfl, h37.1.symm, h37.2.1.symm⟩, hsub_L, ?_⟩
  rw [hcut1, empty_union, hLh]

/-- TOPREAL4:12 (Th12): vertical truncation of the first segment of an S-Seq. -/
theorem th12 {p f h : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : p ≠ PARTFUN1.apply_at f FUNCT_3.one)
    (h1 : EUCLID.coord1 (PARTFUN1.apply_at f FUNCT_3.one) = EUCLID.coord1 p)
    (hsseq : TOPREAL1.isBeingSSeq f)
    (hpL : p ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f FUNCT_3.one)
    (hh : h = FINSEQ_1.tripleSeq (PARTFUN1.apply_at f FUNCT_3.one)
      (EUCLID.point2 (EUCLID.coord1 (PARTFUN1.apply_at f FUNCT_3.one))
        ((EUCLID.coord2 (PARTFUN1.apply_at f FUNCT_3.one) +ᶜ EUCLID.coord2 p) /ᶜ CARD_1.num2)) p) :
    TOPREAL1.isBeingSSeq h ∧
    PARTFUN1.apply_at h FUNCT_3.one = PARTFUN1.apply_at f FUNCT_3.one ∧
    PARTFUN1.apply_at h (FINSEQ_1.len h) = p ∧
    isSP_ArcJoining (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h)
      (PARTFUN1.apply_at f FUNCT_3.one) p ∧
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h ⊆
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f ∧
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h =
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f FUNCT_3.one) ∪
        TOPREAL1.LSeg2 (PARTFUN1.apply_at f FUNCT_3.one) p := by
  let p1 := PARTFUN1.apply_at f FUNCT_3.one
  let q := PARTFUN1.apply_at f (FUNCT_3.one +ᶜ FUNCT_3.one)
  have hlen2 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f := hsseq.2.1
  have hlen1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1)))
      one_le_two hlen2
  have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f :=
    (mem_dom_iff_bounds hf.1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), hlen1⟩
  have h2dom : (FUNCT_3.one +ᶜ FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f := by
    rw [one_add_one]
    exact (mem_dom_iff_bounds hf.1 EUCLID.two_isNatural).mpr ⟨one_le_two, hlen2⟩
  have hp1 : p1 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := apply_at_mem_carrier hf h1dom
  have hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := apply_at_mem_carrier hf h2dom
  have hseg1 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f FUNCT_3.one = TOPREAL1.LSeg2 p1 q :=
    TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural (XXREAL_0.le_refl (realE one_isReal)) (by rw [one_add_one]; exact hlen2)
  have h2ne : EUCLID.coord2 p1 ≠ EUCLID.coord2 p :=
    fun heq => hne (TOPREAL3.th6 hp1 hp h1 heq).symm
  have h36 := TOPREAL3.th36 hp1 hp h1 h2ne hh
  let mid := EUCLID.point2 (EUCLID.coord1 p1) ((EUCLID.coord2 p1 +ᶜ EUCLID.coord2 p) /ᶜ CARD_1.num2)
  have hmid_car : mid ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
    EUCLID.point2_mem_TOP_REAL_2 (coord1_isReal hp1)
      (XREAL_0.div_isReal (XREAL_0.add_isReal (coord2_isReal hp1) (coord2_isReal hp)) two_isReal)
  have hh_seq : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier h := by
    rw [hh]; exact finseq3_of_TR2 hp1 hmid_car hp
  have hLh : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h = TOPREAL1.LSeg2 p1 p := by
    rw [hh, TOPREAL3.th16 p1 mid p]
    exact (TOPREAL1.th5 EUCLID.two_isNatural hmid_car hp1 hp
      (TOPREAL3.th14 hp1 hp h1 h2ne)).symm
  have hsub_seg : TOPREAL1.LSeg2 p1 p ⊆ TOPREAL1.LSeg2 p1 q := by
    have hV := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
    have hp_in : p ∈ TOPREAL1.LSeg2 p1 q := hseg1 ▸ hpL
    exact TOPREAL1.th6 EUCLID.two_isNatural hp1 hq hp1 hp (RLTOPSP1.th68 hV hp1 hq) hp_in
  have hsub_L : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h ⊆
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f := by
    rw [hLh]
    exact XBOOLE_1.th1 hsub_seg (hseg1 ▸ TOPREAL3.th19 EUCLID.two_isNatural one_isNat)
  have hcut1 : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f FUNCT_3.one) = ∅ :=
    L_tilde_cut_one hf hlen1
  refine ⟨h36.2.2, h36.1, h36.2.1, ⟨h, hh_seq, h36.2.2, rfl, h36.1.symm, h36.2.1.symm⟩, hsub_L, ?_⟩
  rw [hcut1, empty_union, hLh]

/-- TOPREAL4:13 (Th13): truncating an S-Seq at an interior point of segment i > 1 via (f|i)^<*p*>. -/
theorem th13 {p f h i : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hi : ORDINAL1.isNatural i)
    (hsseq : TOPREAL1.isBeingSSeq f)
    (hidom : i ∈ RELAT_1.dom f)
    (hi1dom : i +ᶜ FUNCT_3.one ∈ RELAT_1.dom f)
    (hi1 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ i)
    (hpL : p ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i)
    (hpne : p ≠ PARTFUN1.apply_at f i)
    (hh : h = FINSEQ_1.concat (FINSEQ_1.cut f i) (FINSEQ_1.singletonSeq p)) :
    TOPREAL1.isBeingSSeq h ∧
    PARTFUN1.apply_at h FUNCT_3.one = PARTFUN1.apply_at f FUNCT_3.one ∧
    PARTFUN1.apply_at h (FINSEQ_1.len h) = p ∧
    isSP_ArcJoining (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h)
      (PARTFUN1.apply_at f FUNCT_3.one) p ∧
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h ⊆
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f ∧
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h =
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f i) ∪
        TOPREAL1.LSeg2 (PARTFUN1.apply_at f i) p := by
  let v := FINSEQ_1.cut f i
  have hv_seq : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier v := finseq_cut_of_TR2 hf hi
  have hp_seq : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier (FINSEQ_1.singletonSeq p) :=
    finseq_single_of_TR2 hp
  have hh_seq : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier h := by
    rw [hh]; exact finseq_concat_of_TR2 hv_seq hp_seq
  have hi_bounds := (mem_dom_iff_bounds hf.1 hi).mp hidom
  have hi1_bounds := (mem_dom_iff_bounds hf.1 (NAT_1.add_isNatural hi one_isNat)).mp hi1dom
  have hdomv : RELAT_1.dom v = FINSEQ_1.Seg i := dom_cut_eq_seg hf.1 hi hi_bounds.2
  have hlenv : FINSEQ_1.len v = i := len_cut_eq hf.1 hi hi_bounds.2
  have hlenh : FINSEQ_1.len h = i +ᶜ FUNCT_3.one := by
    rw [hh, FINSEQ_1.th22 hv_seq.1 hp_seq.1, hlenv, FINSEQ_1.len_singletonSeq]
  have hi_ge2 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ i := by
    have := nat_add_one_le_of_lt one_isNat hi hi1
    rwa [one_add_one] at this
  have h_apply_le : ∀ k, ORDINAL1.isNatural k → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k → k ≤ᵉ i →
      PARTFUN1.apply_at h k = PARTFUN1.apply_at f k := by
    intro k hk h1k hki
    have hkdomv : k ∈ RELAT_1.dom v := by rw [hdomv]; exact (FINSEQ_1.th1 hk).mpr ⟨h1k, hki⟩
    rw [hh, FINSEQ_4.th68 tr2_nonempty hv_seq hp_seq hkdomv, FINSEQ_4.th70 hf hi hkdomv]
  have hh1 : PARTFUN1.apply_at h FUNCT_3.one = PARTFUN1.apply_at f FUNCT_3.one :=
    h_apply_le FUNCT_3.one one_isNat (XXREAL_0.le_refl (realE one_isReal)) hi_bounds.1
  have hhi : PARTFUN1.apply_at h i = PARTFUN1.apply_at f i :=
    h_apply_le i hi hi_bounds.1 (XXREAL_0.le_refl (realE (nat_isReal hi)))
  have hhlast : PARTFUN1.apply_at h (FINSEQ_1.len h) = p := by
    rw [hlenh, ← hlenv, hh]
    exact FINSEQ_4.th67 tr2_nonempty hv_seq hp
  have hqi : PARTFUN1.apply_at f i ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := apply_at_mem_carrier hf hidom
  have hqi1 : PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
    apply_at_mem_carrier hf hi1dom
  have hsegi_f : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i =
      TOPREAL1.LSeg2 (PARTFUN1.apply_at f i) (PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one)) :=
    TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural hi_bounds.1 hi1_bounds.2
  have hsegi_h : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural h i =
      TOPREAL1.LSeg2 (PARTFUN1.apply_at f i) p := by
    rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural hi_bounds.1
      (by rw [hlenh]; exact XXREAL_0.le_refl (realE (XREAL_0.add_isReal (nat_isReal hi) one_isReal)))]
    rw [hhi, ← hlenh, hhlast]
  have hp_in_seg : p ∈ TOPREAL1.LSeg2 (PARTFUN1.apply_at f i) (PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one)) :=
    hsegi_f ▸ hpL
  have hseg_sub_i : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural h i ⊆
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i := by
    rw [hsegi_h, hsegi_f]
    have hV := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
    exact TOPREAL1.th6 EUCLID.two_isNatural hqi hqi1 hqi hp (RLTOPSP1.th68 hV hqi hqi1) hp_in_seg
  have hseg_eq_lt : ∀ k, ORDINAL1.isNatural k → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k →
      k +ᶜ FUNCT_3.one ≤ᵉ i →
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural h k =
        TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k := by
    intro k hk h1k hk1i
    have hk_le_i : k ≤ᵉ i :=
      XXREAL_0.th2 (realE (nat_isReal hk)) (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal))
        (realE (nat_isReal hi)) (nat_le_succ hk) hk1i
    have hkdomv : k ∈ RELAT_1.dom v := by rw [hdomv]; exact (FINSEQ_1.th1 hk).mpr ⟨h1k, hk_le_i⟩
    have hk1domv : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom v := by
      rw [hdomv]; exact (FINSEQ_1.th1 (NAT_1.add_isNatural hk one_isNat)).mpr
        ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hk))
          (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal)) h1k (nat_le_succ hk), hk1i⟩
    rw [hh, TOPREAL3.th18 hv_seq hp_seq hk hkdomv hk1domv, ← TOPREAL3.th17 hf hi hk hkdomv hk1domv]
  have hseg_sub_all : ∀ k, ORDINAL1.isNatural k →
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural h k ⊆
        TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k := by
    intro k hk
    by_cases hb : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k ∧ k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len h
    · have hk1_le : k +ᶜ FUNCT_3.one ≤ᵉ i +ᶜ FUNCT_3.one := hlenh ▸ hb.2
      have hk_le_i : k ≤ᵉ i := nat_le_of_add_one_le_add_one hk hi hk1_le
      rcases nat_lt_or_eq_of_le hk_le_i with hlt | rfl
      · rw [hseg_eq_lt k hk hb.1 (nat_add_one_le_of_lt hk hi hlt)]
      · exact hseg_sub_i
    · rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural hb]
      exact XBOOLE_1.th2
  -- 1. h is one-to-one
  have hh_inj : FUNCT_1.isOneToOne h := by
    have hp_not_in_v : ∀ k, ORDINAL1.isNatural k → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k → k ≤ᵉ i →
        PARTFUN1.apply_at f k ≠ p := by
      intro k hk h1k hki heq
      rcases nat_lt_or_eq_of_le hki with hlt | rfl
      · have hk1_le_i : k +ᶜ FUNCT_3.one ≤ᵉ i := nat_add_one_le_of_lt hk hi hlt
        have hk1_le_lenf : k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f :=
          XXREAL_0.th2 (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal)) (realE (nat_isReal hi))
            (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))) hk1_le_i hi_bounds.2
        have hfk_in_k : PARTFUN1.apply_at f k ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k :=
          (TOPREAL1.th21 EUCLID.two_isNatural hf hk h1k hk1_le_lenf).1
        have hfk_in_i : PARTFUN1.apply_at f k ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f i :=
          heq.symm ▸ hpL
        rcases nat_lt_or_eq_of_le hk1_le_i with hk1_lt_i | hk1_eq_i
        · have hmiss := hsseq.2.2.2.1 k i hk hi hk1_lt_i
          exact not_mem_empty _ (hmiss ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hfk_in_k, hfk_in_i⟩)
        · have hk2_le : k +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f := by
            rw [add_two_eq hk, hk1_eq_i]; exact hi1_bounds.2
          have hunf := hsseq.2.2.1 k hk h1k hk2_le
          rw [hk1_eq_i] at hunf
          have hmem : PARTFUN1.apply_at f k ∈ TARSKI.singleton (PARTFUN1.apply_at f i) := by
            rw [← hunf]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hfk_in_k, hfk_in_i⟩
          have hfk_eq_fi : PARTFUN1.apply_at f k = PARTFUN1.apply_at f i := (TARSKI.def1 _ _).mp hmem
          have hkdomf : k ∈ RELAT_1.dom f :=
            (mem_dom_iff_bounds hf.1 hk).mpr ⟨h1k, XXREAL_0.th2 (realE (nat_isReal hk)) (realE (nat_isReal hi)) (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))) hki hi_bounds.2⟩
          exact hlt.2 (hsseq.1 k i hkdomf hidom hfk_eq_fi)
      · exact hpne heq.symm
    intro x y hx hy hxy
    have hdomh : RELAT_1.dom h = FINSEQ_1.Seg (i +ᶜ FUNCT_3.one) := by
      rw [← hlenh]; exact (FINSEQ_1.def3 hh_seq.1).symm
    rw [hdomh] at hx hy
    have hxn : ORDINAL1.isNatural x := mem_seg_isNat hx
    have hyn : ORDINAL1.isNatural y := mem_seg_isNat hy
    have hxb := (FINSEQ_1.th1 hxn).mp hx
    have hyb := (FINSEQ_1.th1 hyn).mp hy
    rcases nat_lt_or_eq_of_le hxb.2 with hxlt | rfl
    · have hxi : x ≤ᵉ i := nat_le_of_lt_add_one hxn hi hxlt
      rcases nat_lt_or_eq_of_le hyb.2 with hylt | rfl
      · have hyi : y ≤ᵉ i := nat_le_of_lt_add_one hyn hi hylt
        have hxdomf : x ∈ RELAT_1.dom f :=
          (mem_dom_iff_bounds hf.1 hxn).mpr ⟨hxb.1, XXREAL_0.th2 (realE (nat_isReal hxn)) (realE (nat_isReal hi)) (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))) hxi hi_bounds.2⟩
        have hydomf : y ∈ RELAT_1.dom f :=
          (mem_dom_iff_bounds hf.1 hyn).mpr ⟨hyb.1, XXREAL_0.th2 (realE (nat_isReal hyn)) (realE (nat_isReal hi)) (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))) hyi hi_bounds.2⟩
        have hfx : FUNCT_1.apply h x = FUNCT_1.apply f x := h_apply_le x hxn hxb.1 hxi
        have hfy : FUNCT_1.apply h y = FUNCT_1.apply f y := h_apply_le y hyn hyb.1 hyi
        exact hsseq.1 x y hxdomf hydomf (hfx ▸ hfy ▸ hxy)
      · have hfx : FUNCT_1.apply h x = FUNCT_1.apply f x := h_apply_le x hxn hxb.1 hxi
        have hfy : FUNCT_1.apply h (i +ᶜ FUNCT_3.one) = p := hlenh ▸ hhlast
        exact False.elim (hp_not_in_v x hxn hxb.1 hxi (hfx.symm.trans (hxy.trans hfy)))
    · rcases nat_lt_or_eq_of_le hyb.2 with hylt | rfl
      · have hyi : y ≤ᵉ i := nat_le_of_lt_add_one hyn hi hylt
        have hfx : FUNCT_1.apply h (i +ᶜ FUNCT_3.one) = p := hlenh ▸ hhlast
        have hfy : FUNCT_1.apply h y = FUNCT_1.apply f y := h_apply_le y hyn hyb.1 hyi
        exact False.elim (hp_not_in_v y hyn hyb.1 hyi (hfy.symm.trans (hxy.symm.trans hfx)))
      · rfl
  -- 2. len h >= 2
  have hh_len2 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len h := by
    rw [hlenh]
    exact XXREAL_0.th2 (realE two_isReal) (realE (nat_isReal hi))
      (realE (XREAL_0.add_isReal (nat_isReal hi) one_isReal)) hi_ge2 (nat_le_succ hi)
  -- 3. h is unfolded
  have hh_unf : TOPREAL1.isUnfolded h := by
    intro k hk h1k hk2_le
    rw [hlenh, add_two_eq hk] at hk2_le
    have hk1_le_i : k +ᶜ FUNCT_3.one ≤ᵉ i :=
      nat_le_of_add_one_le_add_one (NAT_1.add_isNatural hk one_isNat) hi hk2_le
    rcases nat_lt_or_eq_of_le hk1_le_i with hlt | heq
    · have hk2_le_i : (k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one ≤ᵉ i :=
        nat_add_one_le_of_lt (NAT_1.add_isNatural hk one_isNat) hi hlt
      rw [hseg_eq_lt k hk h1k hk1_le_i,
          hseg_eq_lt (k +ᶜ FUNCT_3.one) (NAT_1.add_isNatural hk one_isNat)
            (XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hk))
              (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal)) h1k (nat_le_succ hk)) hk2_le_i,
          h_apply_le (k +ᶜ FUNCT_3.one) (NAT_1.add_isNatural hk one_isNat)
            (XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hk))
              (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal)) h1k (nat_le_succ hk)) hk1_le_i]
      have hk2_le_f : k +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f := by
        rw [add_two_eq hk]
        exact XXREAL_0.th2 (realE (XREAL_0.add_isReal (XREAL_0.add_isReal (nat_isReal hk) one_isReal) one_isReal))
          (realE (nat_isReal hi)) (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))) hk2_le_i hi_bounds.2
      exact hsseq.2.2.1 k hk h1k hk2_le_f
    · rw [hseg_eq_lt k hk h1k hk1_le_i, heq, hhi]
      have hk2_le_f : k +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f := by
        rw [add_two_eq hk, heq]; exact hi1_bounds.2
      have hunf_f := hsseq.2.2.1 k hk h1k hk2_le_f
      rw [heq] at hunf_f
      apply TARSKI.extensionality; intro x
      constructor
      · intro hx
        rcases (XBOOLE_0.def4 _ _ _).mp hx with ⟨hx1, hx2⟩
        rw [← hunf_f]
        exact (XBOOLE_0.def4 _ _ _).mpr ⟨hx1, hseg_sub_i x hx2⟩
      · intro hx
        rw [(TARSKI.def1 _ _).mp hx]
        have hfi_in_k : PARTFUN1.apply_at f i ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k := by
          have hmem := (TOPREAL1.th21 EUCLID.two_isNatural hf hk h1k (heq ▸ hi_bounds.2)).2
          rwa [heq] at hmem
        have hfi_in_i : PARTFUN1.apply_at f i ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural h i := by
          rw [hsegi_h]
          exact RLTOPSP1.th68 (EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural) hqi hp
        exact (XBOOLE_0.def4 _ _ _).mpr ⟨hfi_in_k, hfi_in_i⟩
  -- 4. h is s.n.c.
  have hh_snc : TOPREAL1.isSNC h := by
    intro k1 k2 hk1 hk2 hlt
    have hmiss := hsseq.2.2.2.1 k1 k2 hk1 hk2 hlt
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      rcases (XBOOLE_0.def4 _ _ _).mp hx with ⟨hx1, hx2⟩
      exact False.elim (not_mem_empty x (hmiss ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hseg_sub_all k1 hk1 x hx1, hseg_sub_all k2 hk2 x hx2⟩))
    · intro hx; exact False.elim (not_mem_empty x hx)
  -- 5. h is special
  have hh_spec : TOPREAL1.isSpecial h := by
    intro k hk h1k hk1_le
    rw [hlenh] at hk1_le
    have hk_le_i : k ≤ᵉ i := nat_le_of_add_one_le_add_one hk hi hk1_le
    rcases nat_lt_or_eq_of_le hk_le_i with hlt | hkeq
    · have hk1_le_i : k +ᶜ FUNCT_3.one ≤ᵉ i := nat_add_one_le_of_lt hk hi hlt
      rw [h_apply_le k hk h1k hk_le_i,
          h_apply_le (k +ᶜ FUNCT_3.one) (NAT_1.add_isNatural hk one_isNat)
            (XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hk))
              (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal)) h1k (nat_le_succ hk)) hk1_le_i]
      exact hsseq.2.2.2.2 k hk h1k
        (XXREAL_0.th2 (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal)) (realE (nat_isReal hi))
          (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))) hk1_le_i hi_bounds.2)
    · rw [hkeq, hhi, ← hlenh, hhlast]
      rcases hsseq.2.2.2.2 i hi hi_bounds.1 hi1_bounds.2 with hc1 | hc2
      · left
        have hb := TOPREAL1.th3 hqi hqi1 (hc1 ▸ XXREAL_0.le_refl (realE (coord1_isReal hqi))) hp_in_seg
        rw [← hc1] at hb
        exact XXREAL_0.th1 (realE (coord1_isReal hqi)) (realE (coord1_isReal hp)) hb.1 hb.2
      · right
        have hb := TOPREAL1.th4 hqi hqi1 (hc2 ▸ XXREAL_0.le_refl (realE (coord2_isReal hqi))) hp_in_seg
        rw [← hc2] at hb
        exact XXREAL_0.th1 (realE (coord2_isReal hqi)) (realE (coord2_isReal hp)) hb.1 hb.2
  have hh_sseq : TOPREAL1.isBeingSSeq h := ⟨hh_inj, hh_len2, hh_unf, hh_snc, hh_spec⟩
  -- 6. L~h ⊆ L~f and L~h = L~(f|i) ∪ LSeg(f/.i, p)
  have hLh_sub_Lf : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h ⊆
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f := by
    intro x hx
    rcases (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mp hx with ⟨k, hk, h1k, hk1h, hxk⟩
    have hk1_le_f : k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f :=
      XXREAL_0.th2 (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal))
        (realE (XREAL_0.add_isReal (nat_isReal hi) one_isReal))
        (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))) (hlenh ▸ hk1h) hi1_bounds.2
    exact (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mpr ⟨k, hk, h1k, hk1_le_f, hseg_sub_all k hk x hxk⟩
  have hLh_eq : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h =
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural v ∪ TOPREAL1.LSeg2 (PARTFUN1.apply_at f i) p := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def3]
    constructor
    · intro hx
      rcases (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mp hx with ⟨k, hk, h1k, hk1h, hxk⟩
      have hk_le_i : k ≤ᵉ i := nat_le_of_add_one_le_add_one hk hi (hlenh ▸ hk1h)
      rcases nat_lt_or_eq_of_le hk_le_i with hlt | rfl
      · left
        have hk1_le_i : k +ᶜ FUNCT_3.one ≤ᵉ i := nat_add_one_le_of_lt hk hi hlt
        have hkdomv : k ∈ RELAT_1.dom v := by rw [hdomv]; exact (FINSEQ_1.th1 hk).mpr ⟨h1k, hk_le_i⟩
        have hk1domv : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom v := by
          rw [hdomv]; exact (FINSEQ_1.th1 (NAT_1.add_isNatural hk one_isNat)).mpr
            ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hk))
              (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal)) h1k (nat_le_succ hk), hk1_le_i⟩
        have hseg_v : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural h k =
            TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural v k := by
          rw [hh]; exact TOPREAL3.th18 hv_seq hp_seq hk hkdomv hk1domv
        exact (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mpr ⟨k, hk, h1k, hlenv.symm ▸ hk1_le_i, hseg_v ▸ hxk⟩
      · right; exact hsegi_h ▸ hxk
    · rintro (hxv | hxp)
      · rcases (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mp hxv with ⟨k, hk, h1k, hk1v, hxk⟩
        have hk1_le_i : k +ᶜ FUNCT_3.one ≤ᵉ i := hlenv ▸ hk1v
        have hk_le_i : k ≤ᵉ i :=
          XXREAL_0.th2 (realE (nat_isReal hk)) (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal))
            (realE (nat_isReal hi)) (nat_le_succ hk) hk1_le_i
        have hkdomv : k ∈ RELAT_1.dom v := by rw [hdomv]; exact (FINSEQ_1.th1 hk).mpr ⟨h1k, hk_le_i⟩
        have hk1domv : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom v := by
          rw [hdomv]; exact (FINSEQ_1.th1 (NAT_1.add_isNatural hk one_isNat)).mpr
            ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hk))
              (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal)) h1k (nat_le_succ hk), hk1_le_i⟩
        have hseg_v : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural h k =
            TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural v k := by
          rw [hh]; exact TOPREAL3.th18 hv_seq hp_seq hk hkdomv hk1domv
        have hk1h : k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len h := by
          rw [hlenh]
          exact XXREAL_0.th2 (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal))
            (realE (nat_isReal hi)) (realE (XREAL_0.add_isReal (nat_isReal hi) one_isReal)) hk1_le_i (nat_le_succ hi)
        exact (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mpr ⟨k, hk, h1k, hk1h, hseg_v.symm ▸ hxk⟩
      · exact (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mpr ⟨i, hi, hi_bounds.1, by rw [hlenh]; exact XXREAL_0.le_refl (realE (XREAL_0.add_isReal (nat_isReal hi) one_isReal)), hsegi_h.symm ▸ hxp⟩
  exact ⟨hh_sseq, hh1, hhlast, ⟨h, hh_seq, hh_sseq, rfl, hh1.symm, hhlast.symm⟩, hLh_sub_Lf, hLh_eq⟩

/-- TOPREAL4:14 (Th14): horizontal first segment f/.1 to f/.2 as an S-P arc. -/
theorem th14 {f h : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : PARTFUN1.apply_at f CARD_1.num2 ≠ PARTFUN1.apply_at f FUNCT_3.one)
    (hsseq : TOPREAL1.isBeingSSeq f)
    (h2 : EUCLID.coord2 (PARTFUN1.apply_at f CARD_1.num2) = EUCLID.coord2 (PARTFUN1.apply_at f FUNCT_3.one))
    (hh : h = FINSEQ_1.tripleSeq (PARTFUN1.apply_at f FUNCT_3.one)
      (EUCLID.point2 ((EUCLID.coord1 (PARTFUN1.apply_at f FUNCT_3.one) +ᶜ EUCLID.coord1 (PARTFUN1.apply_at f CARD_1.num2)) /ᶜ CARD_1.num2)
        (EUCLID.coord2 (PARTFUN1.apply_at f FUNCT_3.one))) (PARTFUN1.apply_at f CARD_1.num2)) :
    TOPREAL1.isBeingSSeq h ∧
    PARTFUN1.apply_at h FUNCT_3.one = PARTFUN1.apply_at f FUNCT_3.one ∧
    PARTFUN1.apply_at h (FINSEQ_1.len h) = PARTFUN1.apply_at f CARD_1.num2 ∧
    isSP_ArcJoining (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h)
      (PARTFUN1.apply_at f FUNCT_3.one) (PARTFUN1.apply_at f CARD_1.num2) ∧
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h ⊆
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f ∧
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h =
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f FUNCT_3.one) ∪
        TOPREAL1.LSeg2 (PARTFUN1.apply_at f FUNCT_3.one) (PARTFUN1.apply_at f CARD_1.num2) ∧
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h =
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f CARD_1.num2) ∪
        TOPREAL1.LSeg2 (PARTFUN1.apply_at f CARD_1.num2) (PARTFUN1.apply_at f CARD_1.num2) := by
  have hlen2 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f := hsseq.2.1
  have hlen1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1)))
      one_le_two hlen2
  have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f :=
    (mem_dom_iff_bounds hf.1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), hlen1⟩
  have h2dom : (CARD_1.num2 : TarskiSet.{u}) ∈ RELAT_1.dom f :=
    (mem_dom_iff_bounds hf.1 EUCLID.two_isNatural).mpr ⟨one_le_two, hlen2⟩
  have hp2 : PARTFUN1.apply_at f CARD_1.num2 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
    apply_at_mem_carrier hf h2dom
  have hp2_in : PARTFUN1.apply_at f CARD_1.num2 ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f FUNCT_3.one := by
    have hmem := (TOPREAL1.th21 EUCLID.two_isNatural hf one_isNat (XXREAL_0.le_refl (realE one_isReal)) (by rw [one_add_one]; exact hlen2)).2
    rwa [one_add_one] at hmem
  have h11 := th11 hp2 hf hne h2.symm hsseq hp2_in hh
  have hcut2 : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f CARD_1.num2) =
      TOPREAL1.LSeg2 (PARTFUN1.apply_at f FUNCT_3.one) (PARTFUN1.apply_at f CARD_1.num2) := by
    have h38 := TOPREAL3.th38 hf one_isNat h1dom (by rw [one_add_one]; exact h2dom)
    rw [one_add_one] at h38
    rw [h38, L_tilde_cut_one hf hlen1, empty_union]
  have hself : TOPREAL1.LSeg2 (PARTFUN1.apply_at f CARD_1.num2) (PARTFUN1.apply_at f CARD_1.num2) =
      TARSKI.singleton (PARTFUN1.apply_at f CARD_1.num2) :=
    RLTOPSP1.th70 (EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural) hp2
  have hlast_eq : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h =
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f CARD_1.num2) ∪
        TOPREAL1.LSeg2 (PARTFUN1.apply_at f CARD_1.num2) (PARTFUN1.apply_at f CARD_1.num2) := by
    have hLh_eq : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h =
        TOPREAL1.LSeg2 (PARTFUN1.apply_at f FUNCT_3.one) (PARTFUN1.apply_at f CARD_1.num2) := by
      rw [h11.2.2.2.2.2, L_tilde_cut_one hf hlen1, empty_union]
    have hp2_in_Lh : PARTFUN1.apply_at f CARD_1.num2 ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h :=
      (th3 h11.2.2.2.1).2
    rw [hcut2, hself, ← hLh_eq]
    rw [XBOOLE_0.union_comm]; exact (XBOOLE_1.th12 (ZFMISC_1.th31.mpr hp2_in_Lh)).symm
  exact ⟨h11.1, h11.2.1, h11.2.2.1, h11.2.2.2.1, h11.2.2.2.2.1, h11.2.2.2.2.2, hlast_eq⟩

/-- TOPREAL4:15 (Th15): vertical first segment f/.1 to f/.2 as an S-P arc. -/
theorem th15 {f h : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : PARTFUN1.apply_at f CARD_1.num2 ≠ PARTFUN1.apply_at f FUNCT_3.one)
    (hsseq : TOPREAL1.isBeingSSeq f)
    (h1 : EUCLID.coord1 (PARTFUN1.apply_at f CARD_1.num2) = EUCLID.coord1 (PARTFUN1.apply_at f FUNCT_3.one))
    (hh : h = FINSEQ_1.tripleSeq (PARTFUN1.apply_at f FUNCT_3.one)
      (EUCLID.point2 (EUCLID.coord1 (PARTFUN1.apply_at f FUNCT_3.one))
        ((EUCLID.coord2 (PARTFUN1.apply_at f FUNCT_3.one) +ᶜ EUCLID.coord2 (PARTFUN1.apply_at f CARD_1.num2)) /ᶜ CARD_1.num2))
      (PARTFUN1.apply_at f CARD_1.num2)) :
    TOPREAL1.isBeingSSeq h ∧
    PARTFUN1.apply_at h FUNCT_3.one = PARTFUN1.apply_at f FUNCT_3.one ∧
    PARTFUN1.apply_at h (FINSEQ_1.len h) = PARTFUN1.apply_at f CARD_1.num2 ∧
    isSP_ArcJoining (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h)
      (PARTFUN1.apply_at f FUNCT_3.one) (PARTFUN1.apply_at f CARD_1.num2) ∧
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h ⊆
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f ∧
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h =
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f FUNCT_3.one) ∪
        TOPREAL1.LSeg2 (PARTFUN1.apply_at f FUNCT_3.one) (PARTFUN1.apply_at f CARD_1.num2) ∧
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h =
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f CARD_1.num2) ∪
        TOPREAL1.LSeg2 (PARTFUN1.apply_at f CARD_1.num2) (PARTFUN1.apply_at f CARD_1.num2) := by
  have hlen2 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f := hsseq.2.1
  have hlen1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1)))
      one_le_two hlen2
  have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f :=
    (mem_dom_iff_bounds hf.1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), hlen1⟩
  have h2dom : (CARD_1.num2 : TarskiSet.{u}) ∈ RELAT_1.dom f :=
    (mem_dom_iff_bounds hf.1 EUCLID.two_isNatural).mpr ⟨one_le_two, hlen2⟩
  have hp2 : PARTFUN1.apply_at f CARD_1.num2 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
    apply_at_mem_carrier hf h2dom
  have hp2_in : PARTFUN1.apply_at f CARD_1.num2 ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f FUNCT_3.one := by
    have hmem := (TOPREAL1.th21 EUCLID.two_isNatural hf one_isNat (XXREAL_0.le_refl (realE one_isReal)) (by rw [one_add_one]; exact hlen2)).2
    rwa [one_add_one] at hmem
  have h12 := th12 hp2 hf hne h1.symm hsseq hp2_in hh
  have hcut2 : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f CARD_1.num2) =
      TOPREAL1.LSeg2 (PARTFUN1.apply_at f FUNCT_3.one) (PARTFUN1.apply_at f CARD_1.num2) := by
    have h38 := TOPREAL3.th38 hf one_isNat h1dom (by rw [one_add_one]; exact h2dom)
    rw [one_add_one] at h38
    rw [h38, L_tilde_cut_one hf hlen1, empty_union]
  have hself : TOPREAL1.LSeg2 (PARTFUN1.apply_at f CARD_1.num2) (PARTFUN1.apply_at f CARD_1.num2) =
      TARSKI.singleton (PARTFUN1.apply_at f CARD_1.num2) :=
    RLTOPSP1.th70 (EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural) hp2
  have hlast_eq : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h =
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f CARD_1.num2) ∪
        TOPREAL1.LSeg2 (PARTFUN1.apply_at f CARD_1.num2) (PARTFUN1.apply_at f CARD_1.num2) := by
    have hLh_eq : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h =
        TOPREAL1.LSeg2 (PARTFUN1.apply_at f FUNCT_3.one) (PARTFUN1.apply_at f CARD_1.num2) := by
      rw [h12.2.2.2.2.2, L_tilde_cut_one hf hlen1, empty_union]
    have hp2_in_Lh : PARTFUN1.apply_at f CARD_1.num2 ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h :=
      (th3 h12.2.2.2.1).2
    rw [hcut2, hself, ← hLh_eq]
    rw [XBOOLE_0.union_comm]; exact (XBOOLE_1.th12 (ZFMISC_1.th31.mpr hp2_in_Lh)).symm
  exact ⟨h12.1, h12.2.1, h12.2.2.1, h12.2.2.2.1, h12.2.2.2.2.1, h12.2.2.2.2.2, hlast_eq⟩

/-- TOPREAL4:16 (Th16): prefix f|i for i > 2 of an S-Seq is an S-Seq joining f/.1 to f/.i. -/
theorem th16 {f h i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hi : ORDINAL1.isNatural i)
    (hsseq : TOPREAL1.isBeingSSeq f)
    (hi2 : (CARD_1.num2 : TarskiSet.{u}) <ᵉ i)
    (hidom : i ∈ RELAT_1.dom f)
    (hh : h = FINSEQ_1.cut f i) :
    TOPREAL1.isBeingSSeq h ∧
    PARTFUN1.apply_at h FUNCT_3.one = PARTFUN1.apply_at f FUNCT_3.one ∧
    PARTFUN1.apply_at h (FINSEQ_1.len h) = PARTFUN1.apply_at f i ∧
    isSP_ArcJoining (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h)
      (PARTFUN1.apply_at f FUNCT_3.one) (PARTFUN1.apply_at f i) ∧
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h ⊆
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f ∧
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h =
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f i) ∪
        TOPREAL1.LSeg2 (PARTFUN1.apply_at f i) (PARTFUN1.apply_at f i) := by
  have hi_bounds := (mem_dom_iff_bounds hf.1 hi).mp hidom
  have hdomh : RELAT_1.dom h = FINSEQ_1.Seg i := hh ▸ dom_cut_eq_seg hf.1 hi hi_bounds.2
  have hlenh : FINSEQ_1.len h = i := hh ▸ len_cut_eq hf.1 hi hi_bounds.2
  have h1domh : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom h := by
    rw [hdomh]; exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), hi_bounds.1⟩
  have hidomh : i ∈ RELAT_1.dom h := by
    rw [hdomh]; exact (FINSEQ_1.th1 hi).mpr ⟨hi_bounds.1, XXREAL_0.le_refl (realE (nat_isReal hi))⟩
  have hh_seq : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier h := hh ▸ finseq_cut_of_TR2 hf hi
  have hh_sseq : TOPREAL1.isBeingSSeq h := hh ▸ TOPREAL3.th33 hf hi hi2 hidom hsseq
  have hh1 : PARTFUN1.apply_at h FUNCT_3.one = PARTFUN1.apply_at f FUNCT_3.one := by
    rw [hh]; exact FINSEQ_4.th70 hf hi (hh ▸ h1domh)
  have hhlast : PARTFUN1.apply_at h (FINSEQ_1.len h) = PARTFUN1.apply_at f i := by
    rw [hlenh, hh]; exact FINSEQ_4.th70 hf hi (hh ▸ hidomh)
  have hjoin : isSP_ArcJoining (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h)
      (PARTFUN1.apply_at f FUNCT_3.one) (PARTFUN1.apply_at f i) :=
    ⟨h, hh_seq, hh_sseq, rfl, hh1.symm, hhlast.symm⟩
  have hsub : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h ⊆
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f :=
    hh ▸ TOPREAL3.th20 hf hi
  have hfi_car : PARTFUN1.apply_at f i ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := apply_at_mem_carrier hf hidom
  have hfi_in : PARTFUN1.apply_at f i ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h :=
    (th3 hjoin).2
  have hself : TOPREAL1.LSeg2 (PARTFUN1.apply_at f i) (PARTFUN1.apply_at f i) =
      TARSKI.singleton (PARTFUN1.apply_at f i) :=
    RLTOPSP1.th70 (EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural) hfi_car
  have heq : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h =
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f i) ∪
        TOPREAL1.LSeg2 (PARTFUN1.apply_at f i) (PARTFUN1.apply_at f i) := by
    rw [← hh, hself]
    rw [XBOOLE_0.union_comm]; exact (XBOOLE_1.th12 (ZFMISC_1.th31.mpr hfi_in)).symm
  exact ⟨hh_sseq, hh1, hhlast, hjoin, hsub, heq⟩

/-- TOPREAL4:17 (Th17): any point p ≠ f/.1 on LSeg(f, n) of an S-Seq is reached by a sub-S-Seq h. -/
theorem th17 {p f n : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hn : ORDINAL1.isNatural n)
    (hne : p ≠ PARTFUN1.apply_at f FUNCT_3.one)
    (hsseq : TOPREAL1.isBeingSSeq f)
    (hpL : p ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f n) :
    ∃ h, FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier h ∧
      TOPREAL1.isBeingSSeq h ∧
      PARTFUN1.apply_at h FUNCT_3.one = PARTFUN1.apply_at f FUNCT_3.one ∧
      PARTFUN1.apply_at h (FINSEQ_1.len h) = p ∧
      isSP_ArcJoining (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h)
        (PARTFUN1.apply_at f FUNCT_3.one) p ∧
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h ⊆
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f ∧
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h =
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f n) ∪
          TOPREAL1.LSeg2 (PARTFUN1.apply_at f n) p := by
  have hbounds : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n ∧ n +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f :=
    Classical.byContradiction fun hnb => by
      rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural hnb] at hpL
      exact not_mem_empty p hpL
  have hn_le_f : n ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE (nat_isReal hn)) (realE (XREAL_0.add_isReal (nat_isReal hn) one_isReal))
      (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))) (nat_le_succ hn) hbounds.2
  have hndom : n ∈ RELAT_1.dom f := (mem_dom_iff_bounds hf.1 hn).mpr ⟨hbounds.1, hn_le_f⟩
  have hn1dom : n +ᶜ FUNCT_3.one ∈ RELAT_1.dom f :=
    (mem_dom_iff_bounds hf.1 (NAT_1.add_isNatural hn one_isNat)).mpr
      ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hn))
        (realE (XREAL_0.add_isReal (nat_isReal hn) one_isReal)) hbounds.1 (nat_le_succ hn), hbounds.2⟩
  have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f :=
    (mem_dom_iff_bounds hf.1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal),
      XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hn)) (realE (nat_isReal (FINSEQ_1.len_isNatural hf.1))) hbounds.1 hn_le_f⟩
  have hp1_car : PARTFUN1.apply_at f FUNCT_3.one ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
    apply_at_mem_carrier hf h1dom
  by_cases hfn : PARTFUN1.apply_at f n = p
  · have h1lt : (FUNCT_3.one : TarskiSet.{u}) <ᵉ n :=
      ⟨hbounds.1, fun h1eq => hne (h1eq ▸ hfn).symm⟩
    have h2le : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ n := by
      have := nat_add_one_le_of_lt one_isNat hn h1lt
      rwa [one_add_one] at this
    rcases nat_lt_or_eq_of_le h2le with h2lt | h2eq
    · have h16 := th16 hf hn hsseq h2lt hndom rfl
      refine ⟨FINSEQ_1.cut f n, finseq_cut_of_TR2 hf hn, h16.1, h16.2.1, ?_, ?_, h16.2.2.2.2.1, ?_⟩
      · rw [← hfn]; exact h16.2.2.1
      · rw [← hfn]; exact h16.2.2.2.1
      · rw [← hfn]; exact h16.2.2.2.2.2
    · have hlen2 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f := hsseq.2.1
      have hne2 : PARTFUN1.apply_at f CARD_1.num2 ≠ PARTFUN1.apply_at f FUNCT_3.one :=
        by rw [h2eq, hfn]; exact hne
      rcases hsseq.2.2.2.2 FUNCT_3.one one_isNat (XXREAL_0.le_refl (realE one_isReal)) (by rw [one_add_one]; exact hlen2) with hc1 | hc2
      · rw [one_add_one] at hc1
        let m := EUCLID.point2 (EUCLID.coord1 (PARTFUN1.apply_at f FUNCT_3.one))
          ((EUCLID.coord2 (PARTFUN1.apply_at f FUNCT_3.one) +ᶜ EUCLID.coord2 (PARTFUN1.apply_at f CARD_1.num2)) /ᶜ CARD_1.num2)
        have hm_car : m ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
          EUCLID.point2_mem_TOP_REAL_2 (coord1_isReal hp1_car)
            (XREAL_0.div_isReal (XREAL_0.add_isReal (coord2_isReal hp1_car) (coord2_isReal (h2eq ▸ hfn ▸ hp))) two_isReal)
        have h15 := th15 hf hne2 hsseq hc1.symm rfl
        have hfn2 : PARTFUN1.apply_at f CARD_1.num2 = p := by rw [h2eq]; exact hfn
        refine ⟨FINSEQ_1.tripleSeq (PARTFUN1.apply_at f FUNCT_3.one) m (PARTFUN1.apply_at f CARD_1.num2),
          finseq3_of_TR2 hp1_car hm_car (hfn2.symm ▸ hp),
          h15.1, h15.2.1, ?_, ?_, h15.2.2.2.2.1, ?_⟩
        · rw [← hfn2]; exact h15.2.2.1
        · rw [← hfn2]; exact h15.2.2.2.1
        · rw [← h2eq, ← hfn2]; exact h15.2.2.2.2.2.2
      · rw [one_add_one] at hc2
        let m := EUCLID.point2 ((EUCLID.coord1 (PARTFUN1.apply_at f FUNCT_3.one) +ᶜ EUCLID.coord1 (PARTFUN1.apply_at f CARD_1.num2)) /ᶜ CARD_1.num2)
          (EUCLID.coord2 (PARTFUN1.apply_at f FUNCT_3.one))
        have hm_car : m ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
          EUCLID.point2_mem_TOP_REAL_2
            (XREAL_0.div_isReal (XREAL_0.add_isReal (coord1_isReal hp1_car) (coord1_isReal (h2eq ▸ hfn ▸ hp))) two_isReal)
            (coord2_isReal hp1_car)
        have h14 := th14 hf hne2 hsseq hc2.symm rfl
        have hfn2 : PARTFUN1.apply_at f CARD_1.num2 = p := by rw [h2eq]; exact hfn
        refine ⟨FINSEQ_1.tripleSeq (PARTFUN1.apply_at f FUNCT_3.one) m (PARTFUN1.apply_at f CARD_1.num2),
          finseq3_of_TR2 hp1_car hm_car (hfn2.symm ▸ hp),
          h14.1, h14.2.1, ?_, ?_, h14.2.2.2.2.1, ?_⟩
        · rw [← hfn2]; exact h14.2.2.1
        · rw [← hfn2]; exact h14.2.2.2.1
        · rw [← h2eq, ← hfn2]; exact h14.2.2.2.2.2.2
  · rcases nat_lt_or_eq_of_le hbounds.1 with h1lt | h1eq
    · have h13 := th13 hp hf hn hsseq hndom hn1dom h1lt hpL (fun h => hfn h.symm) rfl
      exact ⟨FINSEQ_1.concat (FINSEQ_1.cut f n) (FINSEQ_1.singletonSeq p),
        finseq_concat_of_TR2 (finseq_cut_of_TR2 hf hn) (finseq_single_of_TR2 hp),
        h13.1, h13.2.1, h13.2.2.1, h13.2.2.2.1, h13.2.2.2.2.1, h13.2.2.2.2.2⟩
    · subst h1eq
      have hlen2 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f := hsseq.2.1
      have h2dom : (CARD_1.num2 : TarskiSet.{u}) ∈ RELAT_1.dom f :=
        (mem_dom_iff_bounds hf.1 EUCLID.two_isNatural).mpr ⟨one_le_two, hlen2⟩
      have hq2_car : PARTFUN1.apply_at f CARD_1.num2 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
        apply_at_mem_carrier hf h2dom
      have hseg1 : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f FUNCT_3.one =
          TOPREAL1.LSeg2 (PARTFUN1.apply_at f FUNCT_3.one) (PARTFUN1.apply_at f CARD_1.num2) := by
        have := TOPREAL1.LSegSeq_of_bounds (f := f) (i := FUNCT_3.one) EUCLID.two_isNatural (XXREAL_0.le_refl (realE one_isReal)) (by rw [one_add_one]; exact hlen2)
        rwa [one_add_one] at this
      have hp_seg : p ∈ TOPREAL1.LSeg2 (PARTFUN1.apply_at f FUNCT_3.one) (PARTFUN1.apply_at f CARD_1.num2) :=
        hseg1 ▸ hpL
      rcases hsseq.2.2.2.2 FUNCT_3.one one_isNat (XXREAL_0.le_refl (realE one_isReal)) (by rw [one_add_one]; exact hlen2) with hc1 | hc2
      · rw [one_add_one] at hc1
        have hcp1 : EUCLID.coord1 (PARTFUN1.apply_at f FUNCT_3.one) = EUCLID.coord1 p := by
          have hb := TOPREAL1.th3 hp1_car hq2_car (hc1 ▸ XXREAL_0.le_refl (realE (coord1_isReal hp1_car))) hp_seg
          rw [← hc1] at hb
          exact XXREAL_0.th1 (realE (coord1_isReal hp1_car)) (realE (coord1_isReal hp)) hb.1 hb.2
        let m := EUCLID.point2 (EUCLID.coord1 (PARTFUN1.apply_at f FUNCT_3.one))
          ((EUCLID.coord2 (PARTFUN1.apply_at f FUNCT_3.one) +ᶜ EUCLID.coord2 p) /ᶜ CARD_1.num2)
        have hm_car : m ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
          EUCLID.point2_mem_TOP_REAL_2 (coord1_isReal hp1_car)
            (XREAL_0.div_isReal (XREAL_0.add_isReal (coord2_isReal hp1_car) (coord2_isReal hp)) two_isReal)
        have h12 := th12 hp hf hne hcp1 hsseq hpL rfl
        exact ⟨FINSEQ_1.tripleSeq (PARTFUN1.apply_at f FUNCT_3.one) m p,
          finseq3_of_TR2 hp1_car hm_car hp,
          h12.1, h12.2.1, h12.2.2.1, h12.2.2.2.1, h12.2.2.2.2.1, h12.2.2.2.2.2⟩
      · rw [one_add_one] at hc2
        have hcp2 : EUCLID.coord2 (PARTFUN1.apply_at f FUNCT_3.one) = EUCLID.coord2 p := by
          have hb := TOPREAL1.th4 hp1_car hq2_car (hc2 ▸ XXREAL_0.le_refl (realE (coord2_isReal hp1_car))) hp_seg
          rw [← hc2] at hb
          exact XXREAL_0.th1 (realE (coord2_isReal hp1_car)) (realE (coord2_isReal hp)) hb.1 hb.2
        let m := EUCLID.point2 ((EUCLID.coord1 (PARTFUN1.apply_at f FUNCT_3.one) +ᶜ EUCLID.coord1 p) /ᶜ CARD_1.num2)
          (EUCLID.coord2 (PARTFUN1.apply_at f FUNCT_3.one))
        have hm_car : m ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
          EUCLID.point2_mem_TOP_REAL_2
            (XREAL_0.div_isReal (XREAL_0.add_isReal (coord1_isReal hp1_car) (coord1_isReal hp)) two_isReal)
            (coord2_isReal hp1_car)
        have h11 := th11 hp hf hne hcp2 hsseq hpL rfl
        exact ⟨FINSEQ_1.tripleSeq (PARTFUN1.apply_at f FUNCT_3.one) m p,
          finseq3_of_TR2 hp1_car hm_car hp,
          h11.1, h11.2.1, h11.2.2.1, h11.2.2.2.1, h11.2.2.2.2.1, h11.2.2.2.2.2⟩

/-- TOPREAL4:18 (Th18): any point p ≠ f/.1 on L~f of an S-Seq is joined to f/.1 by a sub-S-Seq. -/
theorem th18 {p f : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hne : p ≠ PARTFUN1.apply_at f FUNCT_3.one)
    (hsseq : TOPREAL1.isBeingSSeq f)
    (hpL : p ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f) :
    ∃ h, FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier h ∧
      TOPREAL1.isBeingSSeq h ∧
      PARTFUN1.apply_at h FUNCT_3.one = PARTFUN1.apply_at f FUNCT_3.one ∧
      PARTFUN1.apply_at h (FINSEQ_1.len h) = p ∧
      isSP_ArcJoining (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h)
        (PARTFUN1.apply_at f FUNCT_3.one) p ∧
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h ⊆
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f := by
  rcases (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mp hpL with ⟨n, hn, _, _, hpn⟩
  rcases th17 hp hf hn hne hsseq hpn with ⟨h, hh_seq, hs, h1, hlast, hjoin, hsub, _⟩
  exact ⟨h, hh_seq, hs, h1, hlast, hjoin, hsub⟩

/-- TOPREAL4:19 (Th19): extending an S-Seq by one axis-aligned segment inside Ball(u, r). -/
theorem th19 {p u r f h : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hu : u ∈ (EUCLID.Euclid CARD_1.num2).carrier)
    (hr : XREAL_0.isReal r)
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (haxis : (EUCLID.coord1 p = EUCLID.coord1 (PARTFUN1.apply_at f (FINSEQ_1.len f)) ∧
              EUCLID.coord2 p ≠ EUCLID.coord2 (PARTFUN1.apply_at f (FINSEQ_1.len f))) ∨
             (EUCLID.coord1 p ≠ EUCLID.coord1 (PARTFUN1.apply_at f (FINSEQ_1.len f)) ∧
              EUCLID.coord2 p = EUCLID.coord2 (PARTFUN1.apply_at f (FINSEQ_1.len f))))
    (hlastB : PARTFUN1.apply_at f (FINSEQ_1.len f) ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hpB : p ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hsseq : TOPREAL1.isBeingSSeq f)
    (hinter : TOPREAL1.LSeg2 (PARTFUN1.apply_at f (FINSEQ_1.len f)) p ∩
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f =
      TARSKI.singleton (PARTFUN1.apply_at f (FINSEQ_1.len f)))
    (hh : h = FINSEQ_1.concat f (FINSEQ_1.singletonSeq p)) :
    TOPREAL1.isBeingSSeq h ∧
    isSP_ArcJoining (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h)
      (PARTFUN1.apply_at f FUNCT_3.one) p ∧
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h ⊆
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f ∪
        METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r := by
  let p2 := PARTFUN1.apply_at f (FINSEQ_1.len f)
  have hlen_nat : ORDINAL1.isNatural (FINSEQ_1.len f) := FINSEQ_1.len_isNatural hf.1
  have hlen2 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f := hsseq.2.1
  have hlen1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE (nat_isReal hlen_nat)) one_le_two hlen2
  have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f :=
    (mem_dom_iff_bounds hf.1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), hlen1⟩
  have hlastdom : FINSEQ_1.len f ∈ RELAT_1.dom f :=
    (mem_dom_iff_bounds hf.1 hlen_nat).mpr ⟨hlen1, XXREAL_0.le_refl (realE (nat_isReal hlen_nat))⟩
  have hp2_car : p2 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := apply_at_mem_carrier hf hlastdom
  have hp2_ne_p : p2 ≠ p := by
    intro heq
    rcases haxis with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 (congrArg EUCLID.coord2 heq.symm)
    · exact h1 (congrArg EUCLID.coord1 heq.symm)
  have hp_not_Lf : p ∉ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f :=
    TOPREAL3.th40 hp hp2_car hp2_ne_p hinter
  have hp_seq : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier (FINSEQ_1.singletonSeq p) :=
    finseq_single_of_TR2 hp
  have hh_seq : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier h := by
    rw [hh]; exact finseq_concat_of_TR2 hf hp_seq
  have hlenh : FINSEQ_1.len h = FINSEQ_1.len f +ᶜ FUNCT_3.one := by
    rw [hh, FINSEQ_1.th22 hf.1 hp_seq.1, FINSEQ_1.len_singletonSeq]
  have h_apply_le : ∀ k, k ∈ RELAT_1.dom f → PARTFUN1.apply_at h k = PARTFUN1.apply_at f k := by
    intro k hk; rw [hh]; exact FINSEQ_4.th68 tr2_nonempty hf hp_seq hk
  have hh1 : PARTFUN1.apply_at h FUNCT_3.one = PARTFUN1.apply_at f FUNCT_3.one :=
    h_apply_le FUNCT_3.one h1dom
  have hh_lenf : PARTFUN1.apply_at h (FINSEQ_1.len f) = p2 :=
    h_apply_le (FINSEQ_1.len f) hlastdom
  have hhlast : PARTFUN1.apply_at h (FINSEQ_1.len h) = p := by
    rw [hlenh, hh]; exact FINSEQ_4.th67 tr2_nonempty hf hp
  have hseg_last : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural h (FINSEQ_1.len f) =
      TOPREAL1.LSeg2 p2 p := by
    rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural hlen1
      (by rw [hlenh]; exact XXREAL_0.le_refl (realE (XREAL_0.add_isReal (nat_isReal hlen_nat) one_isReal)))]
    rw [hh_lenf, ← hlenh, hhlast]
  have hseg_eq_lt : ∀ k, ORDINAL1.isNatural k → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k →
      k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f →
      TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural h k =
        TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k := by
    intro k hk h1k hk1
    have hkdom : k ∈ RELAT_1.dom f :=
      (mem_dom_iff_bounds hf.1 hk).mpr ⟨h1k,
        XXREAL_0.th2 (realE (nat_isReal hk)) (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal))
          (realE (nat_isReal hlen_nat)) (nat_le_succ hk) hk1⟩
    have hk1dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom f :=
      (mem_dom_iff_bounds hf.1 (NAT_1.add_isNatural hk one_isNat)).mpr
        ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hk))
          (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal)) h1k (nat_le_succ hk), hk1⟩
    rw [hh]; exact TOPREAL3.th18 hf hp_seq hk hkdom hk1dom
  -- 1. one-to-one
  have hh_inj : FUNCT_1.isOneToOne h := by
    intro x y hx hy hxy
    have hdomh : RELAT_1.dom h = FINSEQ_1.Seg (FINSEQ_1.len f +ᶜ FUNCT_3.one) := by
      rw [← hlenh]; exact (FINSEQ_1.def3 hh_seq.1).symm
    rw [hdomh] at hx hy
    have hxn := mem_seg_isNat hx; have hyn := mem_seg_isNat hy
    have hxb := (FINSEQ_1.th1 hxn).mp hx; have hyb := (FINSEQ_1.th1 hyn).mp hy
    rcases nat_lt_or_eq_of_le hxb.2 with hxlt | rfl
    · have hxf : x ≤ᵉ FINSEQ_1.len f := nat_le_of_lt_add_one hxn hlen_nat hxlt
      have hxdom : x ∈ RELAT_1.dom f := (mem_dom_iff_bounds hf.1 hxn).mpr ⟨hxb.1, hxf⟩
      rcases nat_lt_or_eq_of_le hyb.2 with hylt | rfl
      · have hyf : y ≤ᵉ FINSEQ_1.len f := nat_le_of_lt_add_one hyn hlen_nat hylt
        have hydom : y ∈ RELAT_1.dom f := (mem_dom_iff_bounds hf.1 hyn).mpr ⟨hyb.1, hyf⟩
        have hfx : FUNCT_1.apply h x = FUNCT_1.apply f x := h_apply_le x hxdom
        have hfy : FUNCT_1.apply h y = FUNCT_1.apply f y := h_apply_le y hydom
        exact hsseq.1 x y hxdom hydom (hfx ▸ hfy ▸ hxy)
      · have hfx : FUNCT_1.apply h x = FUNCT_1.apply f x := h_apply_le x hxdom
        have hfy : FUNCT_1.apply h (FINSEQ_1.len f +ᶜ FUNCT_3.one) = p := hlenh ▸ hhlast
        exact False.elim (TOPREAL3.th39 hf hlen2 hp_not_Lf x hxn hxb.1 hxf (hfx.symm.trans (hxy.trans hfy)))
    · rcases nat_lt_or_eq_of_le hyb.2 with hylt | rfl
      · have hyf : y ≤ᵉ FINSEQ_1.len f := nat_le_of_lt_add_one hyn hlen_nat hylt
        have hydom : y ∈ RELAT_1.dom f := (mem_dom_iff_bounds hf.1 hyn).mpr ⟨hyb.1, hyf⟩
        have hfx : FUNCT_1.apply h (FINSEQ_1.len f +ᶜ FUNCT_3.one) = p := hlenh ▸ hhlast
        have hfy : FUNCT_1.apply h y = FUNCT_1.apply f y := h_apply_le y hydom
        exact False.elim (TOPREAL3.th39 hf hlen2 hp_not_Lf y hyn hyb.1 hyf (hfy.symm.trans (hxy.symm.trans hfx)))
      · rfl
  -- 2. len h >= 2
  have hh_len2 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len h := by
    rw [hlenh]
    exact XXREAL_0.th2 (realE two_isReal) (realE (nat_isReal hlen_nat))
      (realE (XREAL_0.add_isReal (nat_isReal hlen_nat) one_isReal)) hlen2 (nat_le_succ hlen_nat)
  -- 3. unfolded
  have hh_unf : TOPREAL1.isUnfolded h := by
    intro k hk h1k hk2_le
    rw [hlenh, add_two_eq hk] at hk2_le
    have hk1_le : k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f :=
      nat_le_of_add_one_le_add_one (NAT_1.add_isNatural hk one_isNat) hlen_nat hk2_le
    rcases nat_lt_or_eq_of_le hk1_le with hlt | heq
    · have hk2_f : (k +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f :=
        nat_add_one_le_of_lt (NAT_1.add_isNatural hk one_isNat) hlen_nat hlt
      have hk1dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom f :=
        (mem_dom_iff_bounds hf.1 (NAT_1.add_isNatural hk one_isNat)).mpr
          ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hk))
            (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal)) h1k (nat_le_succ hk), hk1_le⟩
      rw [hseg_eq_lt k hk h1k hk1_le,
          hseg_eq_lt (k +ᶜ FUNCT_3.one) (NAT_1.add_isNatural hk one_isNat)
            (XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hk))
              (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal)) h1k (nat_le_succ hk)) hk2_f,
          h_apply_le (k +ᶜ FUNCT_3.one) hk1dom]
      exact hsseq.2.2.1 k hk h1k (by rw [add_two_eq hk]; exact hk2_f)
    · rw [hseg_eq_lt k hk h1k hk1_le, heq, hseg_last, hh_lenf]
      apply TARSKI.extensionality; intro x
      constructor
      · intro hx
        rcases (XBOOLE_0.def4 _ _ _).mp hx with ⟨hxk, hxp⟩
        have hxLf : x ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f :=
          TOPREAL3.th19 EUCLID.two_isNatural hk x hxk
        rw [← hinter]
        exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxp, hxLf⟩
      · intro hx
        rw [(TARSKI.def1 _ _).mp hx]
        have hp2_in_k : p2 ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k := by
          have hmem := (TOPREAL1.th21 EUCLID.two_isNatural hf hk h1k hk1_le).2
          rwa [heq] at hmem
        have hp2_in_p : p2 ∈ TOPREAL1.LSeg2 p2 p :=
          RLTOPSP1.th68 (EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural) hp2_car hp
        exact (XBOOLE_0.def4 _ _ _).mpr ⟨hp2_in_k, hp2_in_p⟩
  -- 4. s.n.c.
  have hh_snc : TOPREAL1.isSNC h := by
    intro k1 k2 hk1 hk2 hlt
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      rcases (XBOOLE_0.def4 _ _ _).mp hx with ⟨hx1, hx2⟩
      by_cases hb1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k1 ∧ k1 +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len h
      · by_cases hb2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k2 ∧ k2 +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len h
        · have hk2_le_f : k2 ≤ᵉ FINSEQ_1.len f :=
            nat_le_of_add_one_le_add_one hk2 hlen_nat (hlenh ▸ hb2.2)
          have hk11_lt_f : k1 +ᶜ FUNCT_3.one <ᵉ FINSEQ_1.len f :=
            ⟨XXREAL_0.th2 (realE (XREAL_0.add_isReal (nat_isReal hk1) one_isReal)) (realE (nat_isReal hk2))
              (realE (nat_isReal hlen_nat)) hlt.1 hk2_le_f,
             fun heq => hlt.2 (XXREAL_0.th1 (realE (XREAL_0.add_isReal (nat_isReal hk1) one_isReal))
              (realE (nat_isReal hk2)) hlt.1 (heq ▸ hk2_le_f))⟩
          rw [hseg_eq_lt k1 hk1 hb1.1 hk11_lt_f.1] at hx1
          rcases nat_lt_or_eq_of_le hk2_le_f with hk2_lt | rfl
          · have hk21_le_f : k2 +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := nat_add_one_le_of_lt hk2 hlen_nat hk2_lt
            rw [hseg_eq_lt k2 hk2 hb2.1 hk21_le_f] at hx2
            have hmiss := hsseq.2.2.2.1 k1 k2 hk1 hk2 hlt
            exact False.elim (not_mem_empty x (hmiss ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hx1, hx2⟩))
          · rw [hseg_last] at hx2
            have hxLf : x ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f :=
              TOPREAL3.th19 EUCLID.two_isNatural hk1 x hx1
            have hx_eq : x = p2 := (TARSKI.def1 p2 x).mp (hinter ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hx2, hxLf⟩)
            have hp2_in_k1 : p2 ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k1 := hx_eq ▸ hx1
            have heq := TOPREAL3.th41 hf hsseq hk1 hp2_in_k1 hb1.1 hk11_lt_f.1
            exact False.elim (hk11_lt_f.2 heq)
        · rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural hb2] at hx2
          exact False.elim (not_mem_empty x hx2)
      · rw [TOPREAL1.LSegSeq_of_not_bounds EUCLID.two_isNatural hb1] at hx1
        exact False.elim (not_mem_empty x hx1)
    · intro hx; exact False.elim (not_mem_empty x hx)
  -- 5. special
  have hh_spec : TOPREAL1.isSpecial h := by
    intro k hk h1k hk1_le
    rw [hlenh] at hk1_le
    have hk_le_f : k ≤ᵉ FINSEQ_1.len f := nat_le_of_add_one_le_add_one hk hlen_nat hk1_le
    rcases nat_lt_or_eq_of_le hk_le_f with hlt | hkeq
    · have hk1_le_f : k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := nat_add_one_le_of_lt hk hlen_nat hlt
      have hkdom : k ∈ RELAT_1.dom f := (mem_dom_iff_bounds hf.1 hk).mpr ⟨h1k, hk_le_f⟩
      have hk1dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom f :=
        (mem_dom_iff_bounds hf.1 (NAT_1.add_isNatural hk one_isNat)).mpr
          ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hk))
            (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal)) h1k (nat_le_succ hk), hk1_le_f⟩
      rw [h_apply_le k hkdom, h_apply_le (k +ᶜ FUNCT_3.one) hk1dom]
      exact hsseq.2.2.2.2 k hk h1k hk1_le_f
    · rw [hkeq, hh_lenf, ← hlenh, hhlast]
      rcases haxis with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
  have hh_sseq : TOPREAL1.isBeingSSeq h := ⟨hh_inj, hh_len2, hh_unf, hh_snc, hh_spec⟩
  -- 6. L~h ⊆ L~f ∪ Ball(u, r)
  have hseg_ball : TOPREAL1.LSeg2 p2 p ⊆ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r :=
    TOPREAL3.th21 EUCLID.two_isNatural hp2_car hp hu hr hlastB hpB
  have hsub : TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h ⊆
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f ∪
        METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r := by
    intro x hx
    rcases (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mp hx with ⟨k, hk, h1k, hk1h, hxk⟩
    have hk_le_f : k ≤ᵉ FINSEQ_1.len f := nat_le_of_add_one_le_add_one hk hlen_nat (hlenh ▸ hk1h)
    rw [XBOOLE_0.def3]
    rcases nat_lt_or_eq_of_le hk_le_f with hlt | rfl
    · left
      have hk1_le_f : k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := nat_add_one_le_of_lt hk hlen_nat hlt
      rw [hseg_eq_lt k hk h1k hk1_le_f] at hxk
      exact (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mpr ⟨k, hk, h1k, hk1_le_f, hxk⟩
    · right
      rw [hseg_last] at hxk
      exact hseg_ball x hxk
  exact ⟨hh_sseq, ⟨h, hh_seq, hh_sseq, rfl, hh1.symm, hhlast.symm⟩, hsub⟩

/-- TOPREAL4:20 (Th20): extending an S-Seq by an L-path via |[p`1, (f/.len f)`2]| inside Ball(u, r). -/
theorem th20 {p u r f h : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hu : u ∈ (EUCLID.Euclid CARD_1.num2).carrier)
    (hr : XREAL_0.isReal r)
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hlastB : PARTFUN1.apply_at f (FINSEQ_1.len f) ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hpB : p ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hmB : EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 (PARTFUN1.apply_at f (FINSEQ_1.len f))) ∈
      METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hsseq : TOPREAL1.isBeingSSeq f)
    (h1ne : EUCLID.coord1 p ≠ EUCLID.coord1 (PARTFUN1.apply_at f (FINSEQ_1.len f)))
    (h2ne : EUCLID.coord2 p ≠ EUCLID.coord2 (PARTFUN1.apply_at f (FINSEQ_1.len f)))
    (hh : h = FINSEQ_1.concat f (FINSEQ_1.pairSeq (EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 (PARTFUN1.apply_at f (FINSEQ_1.len f)))) p))
    (hinter : (TOPREAL1.LSeg2 (PARTFUN1.apply_at f (FINSEQ_1.len f))
        (EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 (PARTFUN1.apply_at f (FINSEQ_1.len f)))) ∪
      TOPREAL1.LSeg2 (EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 (PARTFUN1.apply_at f (FINSEQ_1.len f)))) p) ∩
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f =
      TARSKI.singleton (PARTFUN1.apply_at f (FINSEQ_1.len f))) :
    isSP_ArcJoining (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h)
      (PARTFUN1.apply_at f FUNCT_3.one) p ∧
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h ⊆
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f ∪
        METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r := by
  let p1 := PARTFUN1.apply_at f FUNCT_3.one
  let p2 := PARTFUN1.apply_at f (FINSEQ_1.len f)
  let p3 := EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 p2)
  let f1 := FINSEQ_1.concat f (FINSEQ_1.singletonSeq p3)
  let h1 := FINSEQ_1.concat f1 (FINSEQ_1.singletonSeq p)
  have hlen_nat := FINSEQ_1.len_isNatural hf.1
  have hlen2 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f := hsseq.2.1
  have hlen1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE (nat_isReal hlen_nat)) one_le_two hlen2
  have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f :=
    (mem_dom_iff_bounds hf.1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), hlen1⟩
  have hlastdom : FINSEQ_1.len f ∈ RELAT_1.dom f :=
    (mem_dom_iff_bounds hf.1 hlen_nat).mpr ⟨hlen1, XXREAL_0.le_refl (realE (nat_isReal hlen_nat))⟩
  have hp2_car : p2 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := apply_at_mem_carrier hf hlastdom
  have hp3_car : p3 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
    EUCLID.point2_mem_TOP_REAL_2 (coord1_isReal hp) (coord2_isReal hp2_car)
  have hp3_coords : EUCLID.coord1 p3 = EUCLID.coord1 p ∧ EUCLID.coord2 p3 = EUCLID.coord2 p2 :=
    EUCLID.th52 (EUCLID.coord1 p) (EUCLID.coord2 p2)
  have hp3_seq := finseq_single_of_TR2 hp3_car
  have hp_seq := finseq_single_of_TR2 hp
  have hf1_seq := finseq_concat_of_TR2 hf hp3_seq
  have hh_eq_h1 : h = h1 := by
    rw [hh]
    exact (FINSEQ_1.th32 hf.1 hp3_seq.1 hp_seq.1).symm
  -- First step: LSeg(p2, p3) ∩ L~f = {p2}
  have hp2_in_Lf : p2 ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f :=
    (th3 ⟨f, hf, hsseq, rfl, rfl, rfl⟩).2
  have hinter1 : TOPREAL1.LSeg2 p2 p3 ∩ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f =
      TARSKI.singleton p2 := by
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      rcases (XBOOLE_0.def4 _ _ _).mp hx with ⟨hx1, hx2⟩
      rw [← hinter]
      exact (XBOOLE_0.def4 _ _ _).mpr ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inl hx1), hx2⟩
    · intro hx
      rw [(TARSKI.def1 p2 x).mp hx]
      exact (XBOOLE_0.def4 _ _ _).mpr
        ⟨RLTOPSP1.th68 (EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural) hp2_car hp3_car, hp2_in_Lf⟩
  have haxis1 : (EUCLID.coord1 p3 = EUCLID.coord1 p2 ∧ EUCLID.coord2 p3 ≠ EUCLID.coord2 p2) ∨
      (EUCLID.coord1 p3 ≠ EUCLID.coord1 p2 ∧ EUCLID.coord2 p3 = EUCLID.coord2 p2) :=
    Or.inr ⟨hp3_coords.1 ▸ h1ne, hp3_coords.2⟩
  have h19_1 := th19 hp3_car hu hr hf haxis1 hlastB hmB hsseq hinter1 rfl
  have hlenf1 : FINSEQ_1.len f1 = FINSEQ_1.len f +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hf.1 hp3_seq.1, FINSEQ_1.len_singletonSeq]
  have hf1_1 : PARTFUN1.apply_at f1 FUNCT_3.one = p1 :=
    FINSEQ_4.th68 tr2_nonempty hf hp3_seq h1dom
  have hf1_lenf : PARTFUN1.apply_at f1 (FINSEQ_1.len f) = p2 :=
    FINSEQ_4.th68 tr2_nonempty hf hp3_seq hlastdom
  have hf1_last : PARTFUN1.apply_at f1 (FINSEQ_1.len f1) = p3 := by
    rw [hlenf1]; exact FINSEQ_4.th67 tr2_nonempty hf hp3_car
  -- Second step: LSeg(p3, p) ∩ L~f1 = {p3}
  have hp3_in_Lf1 : p3 ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f1 :=
    (th3 h19_1.2.1).2
  have hinter2 : TOPREAL1.LSeg2 p3 p ∩ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f1 =
      TARSKI.singleton p3 := by
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      rcases (XBOOLE_0.def4 _ _ _).mp hx with ⟨hxp, hxf1⟩
      rcases (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mp hxf1 with ⟨k, hk, h1k, hk1f1, hxk⟩
      have hk_le_f : k ≤ᵉ FINSEQ_1.len f := nat_le_of_add_one_le_add_one hk hlen_nat (hlenf1 ▸ hk1f1)
      rcases nat_lt_or_eq_of_le hk_le_f with hlt | rfl
      · have hk1_le_f : k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := nat_add_one_le_of_lt hk hlen_nat hlt
        have hkdom : k ∈ RELAT_1.dom f := (mem_dom_iff_bounds hf.1 hk).mpr ⟨h1k, hk_le_f⟩
        have hk1dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom f :=
          (mem_dom_iff_bounds hf.1 (NAT_1.add_isNatural hk one_isNat)).mpr
            ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hk))
              (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal)) h1k (nat_le_succ hk), hk1_le_f⟩
        rw [TOPREAL3.th18 hf hp3_seq hk hkdom hk1dom] at hxk
        have hxLf : x ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f :=
          TOPREAL3.th19 EUCLID.two_isNatural hk x hxk
        have hx_p2 : x = p2 := (TARSKI.def1 p2 x).mp (hinter ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inr hxp), hxLf⟩)
        have hxp_eq : p2 ∈ TOPREAL1.LSeg2 (EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 p2)) (EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 p)) := by
          have hxp' : p2 ∈ TOPREAL1.LSeg2 p3 p := hx_p2 ▸ hxp
          rwa [← EUCLID.th53 hp]
        have hc1 := TOPREAL3.th11 (coord1_isReal hp) (coord2_isReal hp2_car) (coord2_isReal hp) hxp_eq
        exact False.elim (h1ne hc1.symm)
      · have hseg_last : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f1 (FINSEQ_1.len f) =
            TOPREAL1.LSeg2 p2 p3 := by
          rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural hlen1
            (by rw [hlenf1]; exact XXREAL_0.le_refl (realE (XREAL_0.add_isReal (nat_isReal hlen_nat) one_isReal)))]
          rw [hf1_lenf, ← hlenf1, hf1_last]
        rw [hseg_last] at hxk
        rw [← TOPREAL3.th30 hp2_car hp]
        exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxk, hxp⟩
    · intro hx
      rw [(TARSKI.def1 p3 x).mp hx]
      exact (XBOOLE_0.def4 _ _ _).mpr
        ⟨RLTOPSP1.th68 (EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural) hp3_car hp, hp3_in_Lf1⟩
  have haxis2 : (EUCLID.coord1 p = EUCLID.coord1 (PARTFUN1.apply_at f1 (FINSEQ_1.len f1)) ∧
      EUCLID.coord2 p ≠ EUCLID.coord2 (PARTFUN1.apply_at f1 (FINSEQ_1.len f1))) ∨
      (EUCLID.coord1 p ≠ EUCLID.coord1 (PARTFUN1.apply_at f1 (FINSEQ_1.len f1)) ∧
      EUCLID.coord2 p = EUCLID.coord2 (PARTFUN1.apply_at f1 (FINSEQ_1.len f1))) := by
    rw [hf1_last]
    exact Or.inl ⟨hp3_coords.1.symm, hp3_coords.2 ▸ h2ne⟩
  have h19_2 := th19 hp hu hr hf1_seq haxis2 (hf1_last.symm ▸ hmB) hpB h19_1.1 (hf1_last.symm ▸ hinter2) rfl
  rw [hh_eq_h1]
  refine ⟨by have := h19_2.2.1; rwa [hf1_1] at this, ?_⟩
  intro x hx
  rcases (XBOOLE_0.def3 _ _ _).mp (h19_2.2.2 x hx) with hxf1 | hxB
  · exact h19_1.2.2 x hxf1
  · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hxB)

/-- TOPREAL4:21 (Th21): extending an S-Seq by an L-path via |[(f/.len f)`1, p`2]| inside Ball(u, r). -/
theorem th21 {p u r f h : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hu : u ∈ (EUCLID.Euclid CARD_1.num2).carrier)
    (hr : XREAL_0.isReal r)
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (hlastB : PARTFUN1.apply_at f (FINSEQ_1.len f) ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hpB : p ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hmB : EUCLID.point2 (EUCLID.coord1 (PARTFUN1.apply_at f (FINSEQ_1.len f))) (EUCLID.coord2 p) ∈
      METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hsseq : TOPREAL1.isBeingSSeq f)
    (h1ne : EUCLID.coord1 p ≠ EUCLID.coord1 (PARTFUN1.apply_at f (FINSEQ_1.len f)))
    (h2ne : EUCLID.coord2 p ≠ EUCLID.coord2 (PARTFUN1.apply_at f (FINSEQ_1.len f)))
    (hh : h = FINSEQ_1.concat f (FINSEQ_1.pairSeq (EUCLID.point2 (EUCLID.coord1 (PARTFUN1.apply_at f (FINSEQ_1.len f))) (EUCLID.coord2 p)) p))
    (hinter : (TOPREAL1.LSeg2 (PARTFUN1.apply_at f (FINSEQ_1.len f))
        (EUCLID.point2 (EUCLID.coord1 (PARTFUN1.apply_at f (FINSEQ_1.len f))) (EUCLID.coord2 p)) ∪
      TOPREAL1.LSeg2 (EUCLID.point2 (EUCLID.coord1 (PARTFUN1.apply_at f (FINSEQ_1.len f))) (EUCLID.coord2 p)) p) ∩
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f =
      TARSKI.singleton (PARTFUN1.apply_at f (FINSEQ_1.len f))) :
    isSP_ArcJoining (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h)
      (PARTFUN1.apply_at f FUNCT_3.one) p ∧
    TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h ⊆
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f ∪
        METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r := by
  let p1 := PARTFUN1.apply_at f FUNCT_3.one
  let p2 := PARTFUN1.apply_at f (FINSEQ_1.len f)
  let p3 := EUCLID.point2 (EUCLID.coord1 p2) (EUCLID.coord2 p)
  let f1 := FINSEQ_1.concat f (FINSEQ_1.singletonSeq p3)
  let h1 := FINSEQ_1.concat f1 (FINSEQ_1.singletonSeq p)
  have hlen_nat := FINSEQ_1.len_isNatural hf.1
  have hlen2 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f := hsseq.2.1
  have hlen1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE (nat_isReal hlen_nat)) one_le_two hlen2
  have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f :=
    (mem_dom_iff_bounds hf.1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal), hlen1⟩
  have hlastdom : FINSEQ_1.len f ∈ RELAT_1.dom f :=
    (mem_dom_iff_bounds hf.1 hlen_nat).mpr ⟨hlen1, XXREAL_0.le_refl (realE (nat_isReal hlen_nat))⟩
  have hp2_car : p2 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := apply_at_mem_carrier hf hlastdom
  have hp3_car : p3 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
    EUCLID.point2_mem_TOP_REAL_2 (coord1_isReal hp2_car) (coord2_isReal hp)
  have hp3_coords : EUCLID.coord1 p3 = EUCLID.coord1 p2 ∧ EUCLID.coord2 p3 = EUCLID.coord2 p :=
    EUCLID.th52 (EUCLID.coord1 p2) (EUCLID.coord2 p)
  have hp3_seq := finseq_single_of_TR2 hp3_car
  have hp_seq := finseq_single_of_TR2 hp
  have hf1_seq := finseq_concat_of_TR2 hf hp3_seq
  have hh_eq_h1 : h = h1 := by
    rw [hh]
    exact (FINSEQ_1.th32 hf.1 hp3_seq.1 hp_seq.1).symm
  have hp2_in_Lf : p2 ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f :=
    (th3 ⟨f, hf, hsseq, rfl, rfl, rfl⟩).2
  have hinter1 : TOPREAL1.LSeg2 p2 p3 ∩ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f =
      TARSKI.singleton p2 := by
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      rcases (XBOOLE_0.def4 _ _ _).mp hx with ⟨hx1, hx2⟩
      rw [← hinter]
      exact (XBOOLE_0.def4 _ _ _).mpr ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inl hx1), hx2⟩
    · intro hx
      rw [(TARSKI.def1 p2 x).mp hx]
      exact (XBOOLE_0.def4 _ _ _).mpr
        ⟨RLTOPSP1.th68 (EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural) hp2_car hp3_car, hp2_in_Lf⟩
  have haxis1 : (EUCLID.coord1 p3 = EUCLID.coord1 p2 ∧ EUCLID.coord2 p3 ≠ EUCLID.coord2 p2) ∨
      (EUCLID.coord1 p3 ≠ EUCLID.coord1 p2 ∧ EUCLID.coord2 p3 = EUCLID.coord2 p2) :=
    Or.inl ⟨hp3_coords.1, hp3_coords.2 ▸ h2ne⟩
  have h19_1 := th19 hp3_car hu hr hf haxis1 hlastB hmB hsseq hinter1 rfl
  have hlenf1 : FINSEQ_1.len f1 = FINSEQ_1.len f +ᶜ FUNCT_3.one := by
    rw [FINSEQ_1.th22 hf.1 hp3_seq.1, FINSEQ_1.len_singletonSeq]
  have hf1_1 : PARTFUN1.apply_at f1 FUNCT_3.one = p1 :=
    FINSEQ_4.th68 tr2_nonempty hf hp3_seq h1dom
  have hf1_lenf : PARTFUN1.apply_at f1 (FINSEQ_1.len f) = p2 :=
    FINSEQ_4.th68 tr2_nonempty hf hp3_seq hlastdom
  have hf1_last : PARTFUN1.apply_at f1 (FINSEQ_1.len f1) = p3 := by
    rw [hlenf1]; exact FINSEQ_4.th67 tr2_nonempty hf hp3_car
  have hp3_in_Lf1 : p3 ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f1 :=
    (th3 h19_1.2.1).2
  have hinter2 : TOPREAL1.LSeg2 p3 p ∩ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f1 =
      TARSKI.singleton p3 := by
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      rcases (XBOOLE_0.def4 _ _ _).mp hx with ⟨hxp, hxf1⟩
      rcases (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mp hxf1 with ⟨k, hk, h1k, hk1f1, hxk⟩
      have hk_le_f : k ≤ᵉ FINSEQ_1.len f := nat_le_of_add_one_le_add_one hk hlen_nat (hlenf1 ▸ hk1f1)
      rcases nat_lt_or_eq_of_le hk_le_f with hlt | rfl
      · have hk1_le_f : k +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := nat_add_one_le_of_lt hk hlen_nat hlt
        have hkdom : k ∈ RELAT_1.dom f := (mem_dom_iff_bounds hf.1 hk).mpr ⟨h1k, hk_le_f⟩
        have hk1dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom f :=
          (mem_dom_iff_bounds hf.1 (NAT_1.add_isNatural hk one_isNat)).mpr
            ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hk))
              (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal)) h1k (nat_le_succ hk), hk1_le_f⟩
        rw [TOPREAL3.th18 hf hp3_seq hk hkdom hk1dom] at hxk
        have hxLf : x ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f :=
          TOPREAL3.th19 EUCLID.two_isNatural hk x hxk
        have hx_p2 : x = p2 := (TARSKI.def1 p2 x).mp (hinter ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inr hxp), hxLf⟩)
        have hxp_eq : p2 ∈ TOPREAL1.LSeg2 (EUCLID.point2 (EUCLID.coord1 p2) (EUCLID.coord2 p)) (EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 p)) := by
          have hxp' : p2 ∈ TOPREAL1.LSeg2 p3 p := hx_p2 ▸ hxp
          rwa [← EUCLID.th53 hp]
        have hc2 := TOPREAL3.th12 (coord2_isReal hp) (coord1_isReal hp2_car) (coord1_isReal hp) hxp_eq
        exact False.elim (h2ne hc2.symm)
      · have hseg_last : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f1 (FINSEQ_1.len f) =
            TOPREAL1.LSeg2 p2 p3 := by
          rw [TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural hlen1
            (by rw [hlenf1]; exact XXREAL_0.le_refl (realE (XREAL_0.add_isReal (nat_isReal hlen_nat) one_isReal)))]
          rw [hf1_lenf, ← hlenf1, hf1_last]
        rw [hseg_last] at hxk
        rw [← TOPREAL3.th29 hp2_car hp]
        exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxk, hxp⟩
    · intro hx
      rw [(TARSKI.def1 p3 x).mp hx]
      exact (XBOOLE_0.def4 _ _ _).mpr
        ⟨RLTOPSP1.th68 (EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural) hp3_car hp, hp3_in_Lf1⟩
  have haxis2 : (EUCLID.coord1 p = EUCLID.coord1 (PARTFUN1.apply_at f1 (FINSEQ_1.len f1)) ∧
      EUCLID.coord2 p ≠ EUCLID.coord2 (PARTFUN1.apply_at f1 (FINSEQ_1.len f1))) ∨
      (EUCLID.coord1 p ≠ EUCLID.coord1 (PARTFUN1.apply_at f1 (FINSEQ_1.len f1)) ∧
      EUCLID.coord2 p = EUCLID.coord2 (PARTFUN1.apply_at f1 (FINSEQ_1.len f1))) := by
    rw [hf1_last]
    exact Or.inr ⟨hp3_coords.1 ▸ h1ne, hp3_coords.2.symm⟩
  have h19_2 := th19 hp hu hr hf1_seq haxis2 (hf1_last.symm ▸ hmB) hpB h19_1.1 (hf1_last.symm ▸ hinter2) rfl
  rw [hh_eq_h1]
  refine ⟨by have := h19_2.2.1; rwa [hf1_1] at this, ?_⟩
  intro x hx
  rcases (XBOOLE_0.def3 _ _ _).mp (h19_2.2.2 x hx) with hxf1 | hxB
  · exact h19_1.2.2 x hxf1
  · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hxB)

/-- TOPREAL4:22 (Th22): if an S-Seq starts outside Ball(u, r) and ends inside Ball(u, r),
    any point p ∈ Ball(u, r) \ L~f is joined to f/.1 by an S-P arc inside L~f ∪ Ball(u, r). -/
theorem th22 {p u r f : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hu : u ∈ (EUCLID.Euclid CARD_1.num2).carrier)
    (hr : XREAL_0.isReal r)
    (hf : FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier f)
    (h1not : PARTFUN1.apply_at f FUNCT_3.one ∉ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hlastB : PARTFUN1.apply_at f (FINSEQ_1.len f) ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hpB : p ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hsseq : TOPREAL1.isBeingSSeq f)
    (hpnot : p ∉ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f) :
    ∃ h, FINSEQ_1.isFinSequenceOf TOPREAL1.TOP_REAL_2.{u}.carrier h ∧
      isSP_ArcJoining (TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h)
        (PARTFUN1.apply_at f FUNCT_3.one) p ∧
      TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h ⊆
        TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f ∪
          METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r := by
  let B := METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r
  let p1 := PARTFUN1.apply_at f FUNCT_3.one
  have hlen_nat := FINSEQ_1.len_isNatural hf.1
  have hlen2 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f := hsseq.2.1
  have hlen1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE (nat_isReal hlen_nat)) one_le_two hlen2
  have hn_nat : ORDINAL1.isNatural (FINSEQ_1.len f -ᶜ FUNCT_3.one) := (ORDINAL1.def12 _).mpr (NAT_1.th21 one_isNat hlen_nat hlen1)
  have hn_add : (FINSEQ_1.len f -ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one = FINSEQ_1.len f :=
    (XCMPLX_1.th27 (realC (nat_isReal hlen_nat)) (realC one_isReal)).symm
  have h1_le_n : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f -ᶜ FUNCT_3.one := by
    have h := (XREAL_1.th6 one_isReal (nat_isReal hn_nat) one_isReal).mpr
    rw [one_add_one, hn_add] at h
    exact h hlen2
  have hn_meets : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f (FINSEQ_1.len f -ᶜ FUNCT_3.one) ∩ B ≠ ∅ := by
    have hmem := (TOPREAL1.th21 EUCLID.two_isNatural hf hn_nat h1_le_n
      (by rw [hn_add]; exact XXREAL_0.le_refl (realE (nat_isReal hlen_nat)))).2
    rw [hn_add] at hmem
    intro hemp
    exact not_mem_empty _ (hemp ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hmem, hlastB⟩)
  -- Pick least m with 1 ≤ m ≤ len f - 1 and LSeg(f, m) ∩ B ≠ ∅
  let P : TarskiSet.{u} → Prop := fun k =>
    (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k ∧ k ≤ᵉ FINSEQ_1.len f -ᶜ FUNCT_3.one ∧
    TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k ∩ B ≠ ∅
  obtain ⟨m, hm, ⟨h1m, hm_le_n, hm_meets⟩, hm_min⟩ :=
    NAT_1.sch_Min P ⟨FINSEQ_1.len f -ᶜ FUNCT_3.one, hn_nat, h1_le_n, XXREAL_0.le_refl (realE (nat_isReal hn_nat)), hn_meets⟩
  have hm1_le_f : m +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := by
    have h := (XREAL_1.th6 (nat_isReal hm) (nat_isReal hn_nat) one_isReal).mp hm_le_n
    rwa [hn_add] at h
  have hm_le_f : m ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE (nat_isReal hm)) (realE (XREAL_0.add_isReal (nat_isReal hm) one_isReal))
      (realE (nat_isReal hlen_nat)) (nat_le_succ hm) hm1_le_f
  have hmdom : m ∈ RELAT_1.dom f := (mem_dom_iff_bounds hf.1 hm).mpr ⟨h1m, hm_le_f⟩
  have hm1dom : m +ᶜ FUNCT_3.one ∈ RELAT_1.dom f :=
    (mem_dom_iff_bounds hf.1 (NAT_1.add_isNatural hm one_isNat)).mpr
      ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hm))
        (realE (XREAL_0.add_isReal (nat_isReal hm) one_isReal)) h1m (nat_le_succ hm), hm1_le_f⟩
  let q1 := PARTFUN1.apply_at f m
  let q2 := PARTFUN1.apply_at f (m +ᶜ FUNCT_3.one)
  have hq1_car : q1 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := apply_at_mem_carrier hf hmdom
  have hq2_car : q2 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := apply_at_mem_carrier hf hm1dom
  have hsegm : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f m = TOPREAL1.LSeg2 q1 q2 :=
    TOPREAL1.LSegSeq_of_bounds EUCLID.two_isNatural h1m hm1_le_f
  have hq1_notB : q1 ∉ B :=
    TOPREAL3.th26 hf hm h1not h1m hm_le_n (fun i hi h1i hin hne => hm_min i hi ⟨h1i, hin, hne⟩)
  -- B ∩ L~(f|m) = ∅
  have hB_disj_cut : B ∩ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural (FINSEQ_1.cut f m) = ∅ := by
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      rcases (XBOOLE_0.def4 _ _ _).mp hx with ⟨hxB, hxcut⟩
      rcases (TOPREAL1.mem_L_tilde_iff EUCLID.two_isNatural).mp hxcut with ⟨k, hk, h1k, hk1m, hxk⟩
      have hlenm : FINSEQ_1.len (FINSEQ_1.cut f m) = m := len_cut_eq hf.1 hm hm_le_f
      rw [hlenm] at hk1m
      have hdomm : RELAT_1.dom (FINSEQ_1.cut f m) = FINSEQ_1.Seg m := dom_cut_eq_seg hf.1 hm hm_le_f
      have hk_le_m : k ≤ᵉ m :=
        XXREAL_0.th2 (realE (nat_isReal hk)) (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal))
          (realE (nat_isReal hm)) (nat_le_succ hk) hk1m
      have hkdom : k ∈ RELAT_1.dom (FINSEQ_1.cut f m) := by rw [hdomm]; exact (FINSEQ_1.th1 hk).mpr ⟨h1k, hk_le_m⟩
      have hk1dom : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.cut f m) := by
        rw [hdomm]; exact (FINSEQ_1.th1 (NAT_1.add_isNatural hk one_isNat)).mpr
          ⟨XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hk))
            (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal)) h1k (nat_le_succ hk), hk1m⟩
      rw [← TOPREAL3.th17 hf hm hk hkdom hk1dom] at hxk
      have hk_le_n : k ≤ᵉ FINSEQ_1.len f -ᶜ FUNCT_3.one :=
        XXREAL_0.th2 (realE (nat_isReal hk)) (realE (nat_isReal hm)) (realE (nat_isReal hn_nat)) hk_le_m hm_le_n
      have hk_meets : TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f k ∩ B ≠ ∅ :=
        fun hemp => not_mem_empty x (hemp ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hxk, hxB⟩)
      have hm_le_k : m ≤ᵉ k := hm_min k hk ⟨h1k, hk_le_n, hk_meets⟩
      have hmk1 : k +ᶜ FUNCT_3.one ≤ᵉ k :=
        XXREAL_0.th2 (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal)) (realE (nat_isReal hm))
          (realE (nat_isReal hk)) hk1m hm_le_k
      have hzero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
        ⟨XREAL_0.lm8, fun h => by
          have h01 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
            simp only [FUNCT_3.one, TARSKI.def1]
          rw [← h] at h01; exact not_mem_empty ∅ h01⟩
      have hlt : k <ᵉ k +ᶜ FUNCT_3.one :=
        XREAL_1.th29 one_isReal (nat_isReal hk) hzero_lt_one
      exact False.elim (hlt.2 (XXREAL_0.th1 (realE (nat_isReal hk)) (realE (XREAL_0.add_isReal (nat_isReal hk) one_isReal)) hlt.1 hmk1))
    · intro hx; exact False.elim (not_mem_empty x hx)
  -- Helper: any q ∈ LSeg(f, m) shares a coordinate with q1
  have hq1_coord : ∀ q, q ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f m →
      EUCLID.coord1 q1 = EUCLID.coord1 q ∨ EUCLID.coord2 q1 = EUCLID.coord2 q := by
    intro q hq
    have hq_seg : q ∈ TOPREAL1.LSeg2 q1 q2 := hsegm ▸ hq
    rcases hsseq.2.2.2.2 m hm h1m hm1_le_f with hc1 | hc2
    · left
      have hq_seg' : q ∈ TOPREAL1.LSeg2 (EUCLID.point2 (EUCLID.coord1 q1) (EUCLID.coord2 q1))
          (EUCLID.point2 (EUCLID.coord1 q1) (EUCLID.coord2 q2)) := by
        rw [← EUCLID.th53 hq1_car, hc1, ← EUCLID.th53 hq2_car]; exact hq_seg
      exact (TOPREAL3.th11 (coord1_isReal hq1_car) (coord2_isReal hq1_car) (coord2_isReal hq2_car) hq_seg').symm
    · right
      have hq_seg' : q ∈ TOPREAL1.LSeg2 (EUCLID.point2 (EUCLID.coord1 q1) (EUCLID.coord2 q1))
          (EUCLID.point2 (EUCLID.coord1 q2) (EUCLID.coord2 q1)) := by
        rw [← EUCLID.th53 hq1_car, hc2, ← EUCLID.th53 hq2_car]; exact hq_seg
      exact (TOPREAL3.th12 (coord2_isReal hq1_car) (coord1_isReal hq1_car) (coord1_isReal hq2_car) hq_seg').symm
  -- Case split: does some q ∈ LSeg(f, m) ∩ B share a coordinate with p?
  by_cases hcase : ∃ q, q ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f m ∩ B ∧
      (EUCLID.coord1 p = EUCLID.coord1 q ∨ EUCLID.coord2 p = EUCLID.coord2 q)
  · rcases hcase with ⟨q, hqA, hqp_eq⟩
    rcases (XBOOLE_0.def4 _ _ _).mp hqA with ⟨hqm, hqB⟩
    have hq_car : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
      TOPREAL1.LSegSeq_subset EUCLID.two_isNatural q hqm
    have hq_ne_p1 : q ≠ p1 := fun heq => h1not (by change p1 ∈ B; exact heq ▸ hqB)
    rcases th17 hq_car hf hm hq_ne_p1 hsseq hqm with ⟨h, hh_seq, hh_sseq, hh1, hhlast, hh_join, hh_sub, hh_eq⟩
    have hq_in_Lf : q ∈ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural f :=
      TOPREAL3.th19 EUCLID.two_isNatural hm q hqm
    have hp_ne_q : p ≠ q := fun heq => hpnot (heq ▸ hq_in_Lf)
    have haxis : (EUCLID.coord1 p = EUCLID.coord1 q ∧ EUCLID.coord2 p ≠ EUCLID.coord2 q) ∨
        (EUCLID.coord1 p ≠ EUCLID.coord1 q ∧ EUCLID.coord2 p = EUCLID.coord2 q) := by
      rcases hqp_eq with h1 | h2
      · exact Or.inl ⟨h1, fun h2 => hp_ne_q (TOPREAL3.th6 hp hq_car h1 h2)⟩
      · exact Or.inr ⟨fun h1 => hp_ne_q (TOPREAL3.th6 hp hq_car h1 h2), h2⟩
    have hseg_q1q_sub : TOPREAL1.LSeg2 q1 q ⊆ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f m := by
      rw [hsegm]
      have hqm' : q ∈ TOPREAL1.LSeg2 q1 q2 := hsegm ▸ hqm
      exact TOPREAL1.th6 EUCLID.two_isNatural hq1_car hq2_car hq1_car hq_car
        (RLTOPSP1.th68 (EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural) hq1_car hq2_car) hqm'
    have hp_not_q1q : p ∉ TOPREAL1.LSeg2 q1 q :=
      fun hpq1q => hpnot (TOPREAL3.th19 EUCLID.two_isNatural hm p (hseg_q1q_sub p hpq1q))
    have hseg_qp_B : TOPREAL1.LSeg2 q p ⊆ B := TOPREAL3.th21 EUCLID.two_isNatural hq_car hp hu hr hqB hpB
    have hinter : TOPREAL1.LSeg2 q p ∩ TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h = TARSKI.singleton q := by
      apply TARSKI.extensionality; intro x
      constructor
      · intro hx
        rcases (XBOOLE_0.def4 _ _ _).mp hx with ⟨hxqp, hxh⟩
        rw [hh_eq] at hxh
        rcases (XBOOLE_0.def3 _ _ _).mp hxh with hxcut | hxq1q
        · exact False.elim (not_mem_empty x (hB_disj_cut ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hseg_qp_B x hxqp, hxcut⟩))
        · have haxis_qp : (EUCLID.coord1 q = EUCLID.coord1 p ∧ EUCLID.coord2 q ≠ EUCLID.coord2 p) ∨
              (EUCLID.coord1 q ≠ EUCLID.coord1 p ∧ EUCLID.coord2 q = EUCLID.coord2 p) := by
            rcases haxis with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1.symm, fun h => h2 h.symm⟩
            · exact Or.inr ⟨fun h => h1 h.symm, h2.symm⟩
          rw [← TOPREAL3.th42 hq1_car hq_car hp hu hr hq1_notB hqB hpB hp_not_q1q haxis_qp (hq1_coord q hqm)]
          exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxq1q, hxqp⟩
      · intro hx
        rw [(TARSKI.def1 q x).mp hx]
        exact (XBOOLE_0.def4 _ _ _).mpr
          ⟨RLTOPSP1.th68 (EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural) hq_car hp, (th3 hh_join).2⟩
    let g := FINSEQ_1.concat h (FINSEQ_1.singletonSeq p)
    have h19 := th19 hp hu hr hh_seq (hhlast.symm ▸ haxis) (hhlast.symm ▸ hqB) hpB hh_sseq (hhlast.symm ▸ hinter) rfl
    refine ⟨g, finseq_concat_of_TR2 hh_seq (finseq_single_of_TR2 hp), hh1 ▸ h19.2.1, ?_⟩
    intro x hx
    rcases (XBOOLE_0.def3 _ _ _).mp (h19.2.2 x hx) with hxh | hxB
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (hh_sub x hxh))
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hxB)
  · have hno_share : ∀ q, q ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f m ∩ B →
        EUCLID.coord1 p ≠ EUCLID.coord1 q ∧ EUCLID.coord2 p ≠ EUCLID.coord2 q := by
      intro q hqA
      exact ⟨fun h1 => hcase ⟨q, hqA, Or.inl h1⟩, fun h2 => hcase ⟨q, hqA, Or.inr h2⟩⟩
    obtain ⟨q, hqA⟩ := XBOOLE_0.th7 hm_meets
    rcases (XBOOLE_0.def4 _ _ _).mp hqA with ⟨hqm, hqB⟩
    have hq_car : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
      TOPREAL1.LSegSeq_subset EUCLID.two_isNatural q hqm
    have hqp_ne := hno_share q hqA
    have hq_ne_p1 : q ≠ p1 := fun heq => h1not (by change p1 ∈ B; exact heq ▸ hqB)
    rcases th17 hq_car hf hm hq_ne_p1 hsseq hqm with ⟨h, hh_seq, hh_sseq, hh1, hhlast, hh_join, hh_sub, hh_eq⟩
    have hseg_q1q_sub : TOPREAL1.LSeg2 q1 q ⊆ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f m := by
      rw [hsegm]
      have hqm' : q ∈ TOPREAL1.LSeg2 q1 q2 := hsegm ▸ hqm
      exact TOPREAL1.th6 EUCLID.two_isNatural hq1_car hq2_car hq1_car hq_car
        (RLTOPSP1.th68 (EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural) hq1_car hq2_car) hqm'
    have h25 := TOPREAL3.th25 (coord1_isReal hq_car) (coord2_isReal hq_car) (coord1_isReal hp) (coord2_isReal hp)
      hu hr (EUCLID.th53 hq_car ▸ hqB) (EUCLID.th53 hp ▸ hpB)
    rcases h25 with hv1B | hv2B
    · -- |[q`1, p`2]| ∈ Ball(u, r) -> apply th21
      let v := EUCLID.point2 (EUCLID.coord1 q) (EUCLID.coord2 p)
      have hv_car : v ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
        EUCLID.point2_mem_TOP_REAL_2 (coord1_isReal hq_car) (coord2_isReal hp)
      have hL_sub_B : TOPREAL1.LSeg2 q v ∪ TOPREAL1.LSeg2 v p ⊆ B :=
        XBOOLE_1.th8 (TOPREAL3.th21 EUCLID.two_isNatural hq_car hv_car hu hr hqB hv1B)
          (TOPREAL3.th21 EUCLID.two_isNatural hv_car hp hu hr hv1B hpB)
      have hinter : (TOPREAL1.LSeg2 q v ∪ TOPREAL1.LSeg2 v p) ∩
          TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h = TARSKI.singleton q := by
        apply TARSKI.extensionality; intro x
        constructor
        · intro hx
          rcases (XBOOLE_0.def4 _ _ _).mp hx with ⟨hxL, hxh⟩
          rw [hh_eq] at hxh
          rcases (XBOOLE_0.def3 _ _ _).mp hxh with hxcut | hxq1q
          · exact False.elim (not_mem_empty x (hB_disj_cut ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hL_sub_B x hxL, hxcut⟩))
          · rcases hq1_coord q hqm with hc1 | hc2
            · have hv_not_q1q : v ∉ TOPREAL1.LSeg2 q1 q := by
                intro hv_in
                have hvA : v ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f m ∩ B :=
                  (XBOOLE_0.def4 _ _ _).mpr ⟨hseg_q1q_sub v hv_in, hv1B⟩
                exact (hno_share v hvA).2 (EUCLID.th52 (EUCLID.coord1 q) (EUCLID.coord2 p)).2.symm
              rw [← TOPREAL3.th43 hq1_car hq_car hp hu hr hq1_notB hqB hv1B hv_not_q1q hc1 (fun h => hqp_ne.1 h.symm) (fun h => hqp_ne.2 h.symm)]
              exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxL, hxq1q⟩
            · rw [← TOPREAL3.th27 hq1_car hq_car hp hc2 hqp_ne.2]
              exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxL, hxq1q⟩
        · intro hx
          rw [(TARSKI.def1 q x).mp hx]
          exact (XBOOLE_0.def4 _ _ _).mpr
            ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inl (RLTOPSP1.th68 (EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural) hq_car hv_car)), (th3 hh_join).2⟩
      let g := FINSEQ_1.concat h (FINSEQ_1.pairSeq v p)
      have hg_seq := finseq_concat_of_TR2 hh_seq (finseq_concat_of_TR2 (finseq_single_of_TR2 hv_car) (finseq_single_of_TR2 hp))
      have h21 := th21 hp hu hr hh_seq (hhlast.symm ▸ hqB) hpB (hhlast.symm ▸ hv1B) hh_sseq (hhlast.symm ▸ hqp_ne.1) (hhlast.symm ▸ hqp_ne.2) (by rw [hhlast]) (hhlast.symm ▸ hinter)
      refine ⟨g, hg_seq, hh1 ▸ h21.1, ?_⟩
      intro x hx
      rcases (XBOOLE_0.def3 _ _ _).mp (h21.2 x hx) with hxh | hxB
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (hh_sub x hxh))
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hxB)
    · -- |[p`1, q`2]| ∈ Ball(u, r) -> apply th20
      let v := EUCLID.point2 (EUCLID.coord1 p) (EUCLID.coord2 q)
      have hv_car : v ∈ TOPREAL1.TOP_REAL_2.{u}.carrier :=
        EUCLID.point2_mem_TOP_REAL_2 (coord1_isReal hp) (coord2_isReal hq_car)
      have hL_sub_B : TOPREAL1.LSeg2 q v ∪ TOPREAL1.LSeg2 v p ⊆ B :=
        XBOOLE_1.th8 (TOPREAL3.th21 EUCLID.two_isNatural hq_car hv_car hu hr hqB hv2B)
          (TOPREAL3.th21 EUCLID.two_isNatural hv_car hp hu hr hv2B hpB)
      have hinter : (TOPREAL1.LSeg2 q v ∪ TOPREAL1.LSeg2 v p) ∩
          TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h = TARSKI.singleton q := by
        apply TARSKI.extensionality; intro x
        constructor
        · intro hx
          rcases (XBOOLE_0.def4 _ _ _).mp hx with ⟨hxL, hxh⟩
          rw [hh_eq] at hxh
          rcases (XBOOLE_0.def3 _ _ _).mp hxh with hxcut | hxq1q
          · exact False.elim (not_mem_empty x (hB_disj_cut ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hL_sub_B x hxL, hxcut⟩))
          · rcases hq1_coord q hqm with hc1 | hc2
            · rw [← TOPREAL3.th28 hq1_car hq_car hp hc1 hqp_ne.1]
              exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxL, hxq1q⟩
            · have hv_not_q1q : v ∉ TOPREAL1.LSeg2 q1 q := by
                intro hv_in
                have hvA : v ∈ TOPREAL1.LSegSeq CARD_1.num2 EUCLID.two_isNatural f m ∩ B :=
                  (XBOOLE_0.def4 _ _ _).mpr ⟨hseg_q1q_sub v hv_in, hv2B⟩
                exact (hno_share v hvA).1 (EUCLID.th52 (EUCLID.coord1 p) (EUCLID.coord2 q)).1.symm
              rw [← TOPREAL3.th44 hq1_car hq_car hp hu hr hq1_notB hqB hv2B hv_not_q1q hc2 (fun h => hqp_ne.1 h.symm) (fun h => hqp_ne.2 h.symm)]
              exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxL, hxq1q⟩
        · intro hx
          rw [(TARSKI.def1 q x).mp hx]
          exact (XBOOLE_0.def4 _ _ _).mpr
            ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inl (RLTOPSP1.th68 (EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural) hq_car hv_car)), (th3 hh_join).2⟩
      let g := FINSEQ_1.concat h (FINSEQ_1.pairSeq v p)
      have hg_seq := finseq_concat_of_TR2 hh_seq (finseq_concat_of_TR2 (finseq_single_of_TR2 hv_car) (finseq_single_of_TR2 hp))
      have h20 := th20 hp hu hr hh_seq (hhlast.symm ▸ hqB) hpB (hhlast.symm ▸ hv2B) hh_sseq (hhlast.symm ▸ hqp_ne.1) (hhlast.symm ▸ hqp_ne.2) (by rw [hhlast]) (hhlast.symm ▸ hinter)
      refine ⟨g, hg_seq, hh1 ▸ h20.1, ?_⟩
      intro x hx
      rcases (XBOOLE_0.def3 _ _ _).mp (h20.2 x hx) with hxh | hxB
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (hh_sub x hxh))
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hxB)

/-- TOPREAL4:23 (Th23): extending an S-P arc joining p1 to p2 inside R to any point p ≠ p1
    in a ball Ball(u, r) ⊆ R containing p2. -/
theorem th23 {R p p1 p2 P r u : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hp1 : p1 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hu : u ∈ (EUCLID.Euclid CARD_1.num2).carrier)
    (hr : XREAL_0.isReal r)
    (hne : p ≠ p1)
    (hjoin : isSP_ArcJoining P p1 p2)
    (hPR : P ⊆ R)
    (hpB : p ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hp2B : p2 ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r)
    (hBR : METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r ⊆ R) :
    ∃ P1, P1 ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧ isSP_ArcJoining P1 p1 p ∧ P1 ⊆ R := by
  rcases hjoin with ⟨f, hf, hsseq, hP, hp1_eq, hp2_eq⟩
  by_cases hp1B : p1 ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r
  · rcases th10 hp1 hp hu hr (fun h => hne h.symm) hp1B hpB with ⟨P1, hP1_car, hP1_join, hP1_B⟩
    exact ⟨P1, hP1_car, hP1_join, XBOOLE_1.th1 hP1_B hBR⟩
  · by_cases hpP : p ∈ P
    · rcases th18 hp hf (hp1_eq ▸ hne) hsseq (hP ▸ hpP) with ⟨h, _, _, _, _, hjoin', hsub⟩
      exact ⟨TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h,
        TOPREAL1.L_tilde_subset EUCLID.two_isNatural, hp1_eq ▸ hjoin', XBOOLE_1.th1 (hP ▸ hsub) hPR⟩
    · rcases th22 hp hu hr hf (hp1_eq ▸ hp1B) (hp2_eq ▸ hp2B) hpB hsseq (hP ▸ hpP) with ⟨h, _, hjoin', hsub⟩
      exact ⟨TOPREAL1.L_tilde CARD_1.num2 EUCLID.two_isNatural h,
        TOPREAL1.L_tilde_subset EUCLID.two_isNatural, hp1_eq ▸ hjoin',
        XBOOLE_1.th1 hsub (XBOOLE_1.th8 (hP ▸ hPR) hBR)⟩

/-- TOPREAL4:Lm1: TopSpaceMetr (Euclid 2) = (TOP-REAL 2).toTopStruct. -/
theorem lm1 :
    PCOMPS_1.TopSpaceMetr (EUCLID.Euclid CARD_1.num2) = TOPREAL1.TOP_REAL_2.{u}.toTopStruct :=
  (EUCLID.def8_top EUCLID.two_isNatural).symm

/-- TOPREAL4:24 (Th24): in a region R, the set of points in R \ {p} not S-P-arc-joinable to p in R is open. -/
theorem th24 {R P p : TarskiSet.{u}}
    (hR_sub : R ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hP_sub : P ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hReg : isBeingRegion TOPREAL1.TOP_REAL_2.{u}.toTopStruct R)
    (hP : ∀ q, q ∈ P ↔ q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier ∧ q ≠ p ∧ q ∈ R ∧
      ¬ ∃ P1, P1 ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧ isSP_ArcJoining P1 p q ∧ P1 ⊆ R) :
    PRE_TOPC.isOpen TOPREAL1.TOP_REAL_2.{u}.toTopStruct P := by
  have hcar : (EUCLID.Euclid CARD_1.num2).carrier = TOPREAL1.TOP_REAL_2.{u}.carrier :=
    (EUCLID.th22 EUCLID.two_isNatural).symm
  rw [← lm1] at hReg ⊢
  have hR_open := (TOPMETR.th15 (hcar.symm ▸ hR_sub)).mp hReg.1
  refine (TOPMETR.th15 (hcar.symm ▸ hP_sub)).mpr ?_
  intro u huP
  rcases (hP u).mp huP with ⟨hu_car, hu_nep, huR, hu_no⟩
  rcases hR_open u huR with ⟨r, hr, hr0, hBR⟩
  refine ⟨r, hr, hr0, ?_⟩
  have huE : u ∈ (EUCLID.Euclid CARD_1.num2).carrier := hcar.symm ▸ hu_car
  have huB : u ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r :=
    TBSP_1.th11 ((EUCLID.Euclid_isMetrSpace EUCLID.two_isNatural).1) huE hr0
  intro q hqB
  have hqR : q ∈ R := hBR q hqB
  have hq_car : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := hR_sub q hqR
  by_cases hqp : q = p
  · rcases th10 hq_car hu_car huE hr (hqp ▸ fun h => hu_nep h.symm) hqB huB with ⟨P2, hP2_car, hP2_join, hP2_B⟩
    exact False.elim (hu_no ⟨P2, hP2_car, hqp ▸ hP2_join, XBOOLE_1.th1 hP2_B hBR⟩)
  · refine (hP q).mpr ⟨hq_car, hqp, hqR, ?_⟩
    rintro ⟨P1, _, hP1_join, hP1_R⟩
    have hp_car : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := by
      rcases hP1_join with ⟨f, hf, hfs, _, hp1, _⟩
      exact TOPREAL1.L_tilde_subset EUCLID.two_isNatural p (th3 ⟨f, hf, hfs, rfl, hp1, rfl⟩).1
    rcases th23 hu_car hp_car huE hr hu_nep hP1_join hP1_R huB hqB hBR with ⟨P2, hP2_car, hP2_join, hP2_R⟩
    exact hu_no ⟨P2, hP2_car, hP2_join, hP2_R⟩

/-- TOPREAL4:25 (Th25): in a region R with p ∈ R, the set of points equal to p or S-P-arc-joinable
    to p in R is open. -/
theorem th25 {R P p : TarskiSet.{u}}
    (hR_sub : R ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hP_sub : P ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hReg : isBeingRegion TOPREAL1.TOP_REAL_2.{u}.toTopStruct R)
    (hpR : p ∈ R)
    (hP : ∀ q, q ∈ P ↔ q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier ∧ (q = p ∨
      ∃ P1, P1 ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧ isSP_ArcJoining P1 p q ∧ P1 ⊆ R)) :
    PRE_TOPC.isOpen TOPREAL1.TOP_REAL_2.{u}.toTopStruct P := by
  have hcar : (EUCLID.Euclid CARD_1.num2).carrier = TOPREAL1.TOP_REAL_2.{u}.carrier :=
    (EUCLID.th22 EUCLID.two_isNatural).symm
  have hp_car : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := hR_sub p hpR
  rw [← lm1] at hReg ⊢
  have hR_open := (TOPMETR.th15 (hcar.symm ▸ hR_sub)).mp hReg.1
  refine (TOPMETR.th15 (hcar.symm ▸ hP_sub)).mpr ?_
  intro u huP
  rcases (hP u).mp huP with ⟨hu_car, hu_disj⟩
  have huR : u ∈ R := by
    rcases hu_disj with rfl | ⟨P1, _, hP1_join, hP1_R⟩
    · exact hpR
    · exact hP1_R u (th3 hP1_join).2
  rcases hR_open u huR with ⟨r, hr, hr0, hBR⟩
  refine ⟨r, hr, hr0, ?_⟩
  have huE : u ∈ (EUCLID.Euclid CARD_1.num2).carrier := hcar.symm ▸ hu_car
  have huB : u ∈ METRIC_1.Ball (EUCLID.Euclid CARD_1.num2) u r :=
    TBSP_1.th11 ((EUCLID.Euclid_isMetrSpace EUCLID.two_isNatural).1) huE hr0
  intro q hqB
  have hqR : q ∈ R := hBR q hqB
  have hq_car : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := hR_sub q hqR
  by_cases hqp : q = p
  · exact (hP q).mpr ⟨hq_car, Or.inl hqp⟩
  · refine (hP q).mpr ⟨hq_car, Or.inr ?_⟩
    rcases hu_disj with rfl | ⟨P1, _, hP1_join, hP1_R⟩
    · rcases th10 hp_car hq_car huE hr (fun h => hqp h.symm) huB hqB with ⟨P2, hP2_car, hP2_join, hP2_B⟩
      exact ⟨P2, hP2_car, hP2_join, XBOOLE_1.th1 hP2_B hBR⟩
    · exact th23 hq_car hp_car huE hr hqp hP1_join hP1_R hqB huB hBR

/-- TOPREAL4:26 (Th26): the S-P-arc-connected component of p ∈ R is contained in R. -/
theorem th26 {R P p : TarskiSet.{u}}
    (hpR : p ∈ R)
    (hP : ∀ q, q ∈ P ↔ q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier ∧ (q = p ∨
      ∃ P1, P1 ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧ isSP_ArcJoining P1 p q ∧ P1 ⊆ R)) :
    P ⊆ R := by
  intro q hq
  rcases (hP q).mp hq with ⟨_, rfl | ⟨P1, _, hP1_join, hP1_R⟩⟩
  · exact hpR
  · exact hP1_R q (th3 hP1_join).2

/-- TOPREAL4:27 (Th27): in a region R with p ∈ R, R is contained in the S-P-arc-connected component of p. -/
theorem th27 {R P p : TarskiSet.{u}}
    (hR_sub : R ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hReg : isBeingRegion TOPREAL1.TOP_REAL_2.{u}.toTopStruct R)
    (hpR : p ∈ R)
    (hP : ∀ q, q ∈ P ↔ q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier ∧ (q = p ∨
      ∃ P1, P1 ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧ isSP_ArcJoining P1 p q ∧ P1 ⊆ R)) :
    R ⊆ P := by
  have hP_sub_R : P ⊆ R := th26 hpR hP
  have hP_sub : P ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier := XBOOLE_1.th1 hP_sub_R hR_sub
  let P2 := R \ P
  have hP2_sub_R : P2 ⊆ R := XBOOLE_1.th36
  have hP2_sub : P2 ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier := XBOOLE_1.th1 hP2_sub_R hR_sub
  have hP2_char : ∀ q, q ∈ P2 ↔ q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier ∧ q ≠ p ∧ q ∈ R ∧
      ¬ ∃ P1, P1 ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧ isSP_ArcJoining P1 p q ∧ P1 ⊆ R := by
    intro q
    rw [XBOOLE_0.def5]
    constructor
    · rintro ⟨hqR, hqnP⟩
      have hq_car := hR_sub q hqR
      refine ⟨hq_car, fun hqp => hqnP ((hP q).mpr ⟨hq_car, Or.inl hqp⟩), hqR,
        fun hex => hqnP ((hP q).mpr ⟨hq_car, Or.inr hex⟩)⟩
    · rintro ⟨_, hqnep, hqR, hno⟩
      refine ⟨hqR, fun hqP => ?_⟩
      rcases (hP q).mp hqP with ⟨_, hqp | hex⟩
      · exact hqnep hqp
      · exact hno hex
  have hP_open : PRE_TOPC.isOpen TOPREAL1.TOP_REAL_2.{u}.toTopStruct P :=
    th25 hR_sub hP_sub hReg hpR hP
  have hP2_open : PRE_TOPC.isOpen TOPREAL1.TOP_REAL_2.{u}.toTopStruct P2 :=
    th24 hR_sub hP2_sub hReg hP2_char
  have hT := EUCLID.TOP_REAL_isTopSpace EUCLID.two_isNatural
  let subR := PRE_TOPC.restrictTop TOPREAL1.TOP_REAL_2.{u}.toTopStruct R
  have hsubR_car : subR.carrier = R := PRE_TOPC.restrictTop_carrier TOPREAL1.TOP_REAL_2.{u}.toTopStruct R
  have hsubR_sub : PRE_TOPC.isSubSpace subR TOPREAL1.TOP_REAL_2.{u}.toTopStruct :=
    PRE_TOPC.restrictTop_isSubSpace hR_sub
  have hsubR_top : PRE_TOPC.isTopSpace subR := PRE_TOPC.subSpace_isTopSpace hT hsubR_sub
  have hsubR_conn : CONNSP_1.isConnectedSpace subR := hReg.2
  have hP_open_sub : PRE_TOPC.isOpen subR P := by
    exact (hsubR_sub.2 P (hsubR_car.symm ▸ hP_sub_R)).mpr ⟨P, hP_sub, hP_open, (XBOOLE_1.th28 hP_sub_R).symm⟩
  have hP2_open_sub : PRE_TOPC.isOpen subR P2 := by
    exact (hsubR_sub.2 P2 (hsubR_car.symm ▸ hP2_sub_R)).mpr ⟨P2, hP2_sub, hP2_open, (XBOOLE_1.th28 hP2_sub_R).symm⟩
  have hpart : subR.carrier = P ∪ P2 := by
    rw [hsubR_car]
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def3, XBOOLE_0.def5]
    constructor
    · intro hxR
      by_cases hxP : x ∈ P
      · exact Or.inl hxP
      · exact Or.inr ⟨hxR, hxP⟩
    · rintro (hxP | ⟨hxR, _⟩)
      · exact hP_sub_R x hxP
      · exact hxR
  have hP_ne : P ≠ ∅ := by
    intro hemp
    exact not_mem_empty p (hemp ▸ (hP p).mpr ⟨hR_sub p hpR, Or.inl rfl⟩)
  have hdisj : XBOOLE_0.misses P P2 := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4, XBOOLE_0.def5]
    exact ⟨fun ⟨hxP, _, hxnP⟩ => False.elim (hxnP hxP), fun hx => False.elim (not_mem_empty x hx)⟩
  have hP2_emp : P2 = ∅ :=
    Classical.byContradiction fun hP2_ne =>
      (CONNSP_1.th11 hsubR_top).mp hsubR_conn P P2 (hsubR_car.symm ▸ hP_sub_R)
        (hsubR_car.symm ▸ hP2_sub_R) hpart hP_ne hP2_ne hP_open_sub hP2_open_sub hdisj
  exact XBOOLE_1.th37.mp hP2_emp

/-- TOPREAL4:28 (Th28): in a region R with p ∈ R, R equals the S-P-arc-connected component of p. -/
theorem th28 {R P p : TarskiSet.{u}}
    (hR_sub : R ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hReg : isBeingRegion TOPREAL1.TOP_REAL_2.{u}.toTopStruct R)
    (hpR : p ∈ R)
    (hP : ∀ q, q ∈ P ↔ q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier ∧ (q = p ∨
      ∃ P1, P1 ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧ isSP_ArcJoining P1 p q ∧ P1 ⊆ R)) :
    R = P :=
  XBOOLE_0.def10.mpr ⟨th27 hR_sub hReg hpR hP, th26 hpR hP⟩

/-- TOPREAL4:29 (Th29): every two distinct points of a region R in TOP-REAL 2 can be joined
    by a special polygonal arc contained in R. -/
theorem th29 {R p q : TarskiSet.{u}}
    (hR_sub : R ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier)
    (hReg : isBeingRegion TOPREAL1.TOP_REAL_2.{u}.toTopStruct R)
    (hpR : p ∈ R)
    (hqR : q ∈ R)
    (hne : p ≠ q) :
    ∃ P, P ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧ isSP_ArcJoining P p q ∧ P ⊆ R := by
  obtain ⟨RR, hRR⟩ := XBOOLE_0.sch_separation TOPREAL1.TOP_REAL_2.{u}.carrier
    (fun x => x = p ∨ ∃ P1, P1 ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧ isSP_ArcJoining P1 p x ∧ P1 ⊆ R)
  have hsub : R ⊆ RR := th27 hR_sub hReg hpR hRR
  rcases (hRR q).mp (hsub q hqR) with ⟨_, hqp | hex⟩
  · exact False.elim (hne hqp.symm)
  · exact hex

end TOPREAL4
