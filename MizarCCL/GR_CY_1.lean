module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.INT_2
public import MizarCCL.NAT_D
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.FINSET_1
public import MizarCCL.WELLORD2
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.BINOP_1
public import MizarCCL.BINOP_2
public import MizarCCL.SETWISEO
public import MizarCCL.FINSOP_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.GROUP_1
public import MizarCCL.GROUP_2
public import MizarCCL.GROUP_3
public import MizarCCL.GROUP_4

/-!
# Mizar `GR_CY_1` — Cyclic Groups

Translates Mizar MML `GR_CY_1` (Dariusz Surowik, 1992):
- Definitions (6): `SumInt` (Def1), `INTGroup` (`INT.Group`, Def2), `addintN` (`addint(n)`, Def4),
  `INTGroupN` (`INT.Group(n)`, Def5), `intToGroup` (`@'h`, Def6), `isCyclic` (Def7).
- Registrations (6): `INTGroup_isGroup`, `INTGroupN_isGroup`, `trivialSubgroup_isCyclic`,
  `cyclic_isCommutative`, `INTGroup_isCyclic`, `INTGroupN_isCyclic`.
- All 23 theorems: `th1`–`th23`.
-/

@[expose] public section

namespace GR_CY_1

private theorem int_isReal {i : TarskiSet.{u}} (hi : INT_1.isInteger i) :
    XREAL_0.isReal i := by
  rcases INT_1.th2 hi with ⟨k, hk, h | h⟩
  · rw [h]; exact XREAL_0.natural_isReal ((ORDINAL1.def12 k).mpr hk)
  · rw [h]; exact XREAL_0.neg_isReal (XREAL_0.natural_isReal ((ORDINAL1.def12 k).mpr hk))

private theorem mem_nat_isNatural {n x : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hx : x ∈ n) : ORDINAL1.isNatural x :=
  (ORDINAL1.def12 x).mpr (ORDINAL1.def11.1.1 n ((ORDINAL1.def12 n).mp hn) x hx)

private theorem card_nat_eq {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    CARD_1.card n = n :=
  CARD_1.card_of_cardinal (CARD_1.natural_isCardinal hn)

private theorem card_finite_isNatural {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X) :
    ORDINAL1.isNatural (CARD_1.card X) := by
  obtain ⟨p, hp, hrng, hdom⟩ := (FINSET_1.def1 X).mp hX
  have hsub : CARD_1.card X ⊆ CARD_1.card (RELAT_1.dom p) :=
    (CARD_1.th12 X (RELAT_1.dom p)).mpr ⟨p, hp, rfl, fun x hx => hrng ▸ hx⟩
  rw [card_nat_eq hdom] at hsub
  have hcOrd : ORDINAL1.isOrdinal (CARD_1.card X) :=
    CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X)
  by_cases heq : CARD_1.card X = RELAT_1.dom p
  · exact heq ▸ hdom
  · exact mem_nat_isNatural hdom (ORDINAL1.th11 hcOrd.1 (ORDINAL1.natural_isOrdinal hdom) ⟨hsub, heq⟩)

private theorem card_eq_empty {X : TarskiSet.{u}} (h : CARD_1.card X = (∅ : TarskiSet.{u})) :
    X = (∅ : TarskiSet.{u}) :=
  CARD_1.th26 ((CARD_1.th5 X (∅ : TarskiSet.{u})).mpr (by rw [h, CARD_1.th27]))

private theorem nonneg_int_isNatural {i : TarskiSet.{u}} (hi : INT_1.isInteger i)
    (hge : XXREAL_0.le (∅ : TarskiSet.{u}) i) : ORDINAL1.isNatural i :=
  (ORDINAL1.def12 i).mpr (INT_1.th3 hi hge)

private theorem nat_le_total {x y : TarskiSet.{u}}
    (hx : ORDINAL1.isNatural x) (hy : ORDINAL1.isNatural y) :
    XXREAL_0.le x y ∨ XXREAL_0.le y x := by
  rcases ORDINAL1.th14 (ORDINAL1.natural_isOrdinal hx) (ORDINAL1.natural_isOrdinal hy) with h | rfl | h
  · exact Or.inl ((NAT_1.th39 hx hy).mpr ((ORDINAL1.natural_isOrdinal hy).1 x h))
  · exact Or.inl ((NAT_1.th39 hx hx).mpr (fun _ hz => hz))
  · exact Or.inr ((NAT_1.th39 hy hx).mpr ((ORDINAL1.natural_isOrdinal hx).1 y h))

private theorem omega_not_isFinite : ¬ FINSET_1.isFinite (ORDINAL1.omega : TarskiSet.{u}) := by
  intro hfin
  have hcn : ORDINAL1.isNatural (CARD_1.card ORDINAL1.omega) := card_finite_isNatural hfin
  have hsucc : ORDINAL1.succ (CARD_1.card ORDINAL1.omega) ⊆ ORDINAL1.omega :=
    ORDINAL1.def11.1.1 _ ((ORDINAL1.def12 _).mp (ORDINAL1.succ_isNatural hcn))
  have hle : CARD_1.card (ORDINAL1.succ (CARD_1.card ORDINAL1.omega)) ⊆ CARD_1.card ORDINAL1.omega :=
    CARD_1.th11 hsucc
  rw [card_nat_eq (ORDINAL1.succ_isNatural hcn)] at hle
  exact ORDINAL1.not_mem_self _ (hle _ (by rw [ORDINAL1.succ_def]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))))

private theorem num1_eq_one : (CARD_1.num1 : TarskiSet.{u}) = FUNCT_3.one := by
  rw [CARD_1.th49]; rfl

private theorem isNatural_isFinite {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSET_1.isFinite n :=
  (FINSET_1.def1 n).mpr ⟨RELAT_1.id n, FUNCT_1.id_isFunction n, (RELAT_1.th45 (X := n)).2, by rw [(RELAT_1.th45 (X := n)).1]; exact hn⟩

universe u

private theorem eq_of_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  TARSKI.extensionality (fun x => ⟨h1 x, h2 x⟩)

theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro x
    rw [ORDINAL1.succ_def, XBOOLE_0.def3]
    exact ⟨fun hx => Or.inr hx, fun h => h.elim (fun h0 => False.elim ((XBOOLE_0.empty_iff x).mp h0)) id⟩
  rw [h1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem mem_elem {G : ALGSTR_0.MultMagma.{u}} {a : TarskiSet.{u}}
    (ha : a ∈ G.carrier) : STRUCT_0.isElement a G.toOneSorted :=
  SUBSET_1.isElement_of ha

private theorem elem_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) {a : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a G.toOneSorted) : a ∈ G.carrier :=
  SUBSET_1.isElement_mem (fun h => hne (XBOOLE_0.empty_eq h)) ha

private theorem mul_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) {a b : TarskiSet.{u}}
    (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) : ALGSTR_0.mul G a b ∈ G.carrier :=
  elem_mem hne (ALGSTR_0.mul_isElement G (mem_elem ha) (mem_elem hb))

private theorem one_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) :
    GROUP_1.oneG G ∈ G.carrier :=
  elem_mem hne (GROUP_1.oneG_isElement G)

private theorem mul_one {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    ALGSTR_0.mul G a (GROUP_1.oneG G) = a :=
  (GROUP_1.oneG_spec (GROUP_1.isGroupLike_isUnital hG.2.1) (mem_elem ha)).1

private theorem one_mul {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    ALGSTR_0.mul G (GROUP_1.oneG G) a = a :=
  (GROUP_1.oneG_spec (GROUP_1.isGroupLike_isUnital hG.2.1) (mem_elem ha)).2

private theorem mul_assoc {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b c : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hc : c ∈ G.carrier) :
    ALGSTR_0.mul G (ALGSTR_0.mul G a b) c = ALGSTR_0.mul G a (ALGSTR_0.mul G b c) :=
  hG.2.2 a b c (mem_elem ha) (mem_elem hb) (mem_elem hc)

private theorem inv_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) (a : TarskiSet.{u}) :
    GROUP_1.invG G a ∈ G.carrier :=
  elem_mem hne (GROUP_1.invG_isElement G a)

private theorem add_zero_c {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x) :
    XCMPLX_0.add x (∅ : TarskiSet.{u}) = x := by
  have h1 := XCMPLX_1.th29 hx hx hx
  rw [XCMPLX_1.th14 hx, ← XCMPLX_1.th26 hx hx,
      XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal ORDINAL1.empty_isNatural)) hx] at h1
  exact h1.symm

private theorem zero_add_c {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x) :
    XCMPLX_0.add (∅ : TarskiSet.{u}) x = x := by
  rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal ORDINAL1.empty_isNatural)) hx]
  exact add_zero_c hx

private theorem int_isComplex {i : TarskiSet.{u}} (hi : INT_1.isInteger i) :
    XCMPLX_0.isComplex i :=
  XREAL_0.real_isComplex (int_isReal hi)

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XCMPLX_0.isComplex n :=
  XREAL_0.real_isComplex (XREAL_0.natural_isReal hn)

private theorem pow_zero_eq {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    GROUP_1.pow G a (∅ : TarskiSet.{u}) = GROUP_1.oneG G := by
  rw [GROUP_1.pow_nat ORDINAL1.empty_isNatural, GROUP_1.power_zero hne ha]

private theorem pow_one_eq {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    GROUP_1.pow G a FUNCT_3.one = a := by
  rw [GROUP_1.pow_nat one_isNatural]
  have h1 : FUNCT_3.one = XCMPLX_0.add (∅ : TarskiSet.{u}) FUNCT_3.one := (zero_add_c (nat_isComplex one_isNatural)).symm
  rw [h1, GROUP_1.power_succ hG.1 ha ORDINAL1.empty_isNatural, GROUP_1.power_zero hG.1 ha, one_mul hG ha]

private theorem pow_add_int {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a i j : TarskiSet.{u}} (ha : a ∈ G.carrier) (hi : INT_1.isInteger i) (hj : INT_1.isInteger j) :
    GROUP_1.pow G a (XCMPLX_0.add i j) = ALGSTR_0.mul G (GROUP_1.pow G a i) (GROUP_1.pow G a j) :=
  GROUP_1.th32 hG ha hi hj

private theorem eq_of_sub_of_finite_card_eq {A B : TarskiSet.{u}}
    (hfin : FINSET_1.isFinite B) (hsub : A ⊆ B) (hcard : CARD_1.card A = CARD_1.card B) :
    A = B := by
  apply eq_of_sub hsub
  intro x hxB
  refine Classical.byContradiction fun hxA => ?_
  have hfinA : FINSET_1.isFinite A := FINSET_1.th1 hsub hfin
  have hsub2 : A ∪ TARSKI.singleton x ⊆ B := by
    intro y hy
    rcases (XBOOLE_0.def3 _ _ y).mp hy with hyA | hyx
    · exact hsub y hyA
    · exact (TARSKI.def1 x y).mp hyx ▸ hxB
  have hle : CARD_1.card (A ∪ TARSKI.singleton x) ⊆ CARD_1.card B := CARD_1.th11 hsub2
  have hAn : ORDINAL1.isNatural (CARD_1.card A) := card_finite_isNatural hfinA
  rw [CARD_2.th41 hfinA hxA, hcard, ← NAT_1.th38 (hcard ▸ hAn)] at hle
  have hmem : CARD_1.card B ∈ CARD_1.card B :=
    hle _ (by rw [ORDINAL1.succ_def]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))
  exact ORDINAL1.not_mem_self _ hmem

private theorem card_segm {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    CARD_1.card n = n :=
  card_nat_eq hn

private theorem mem_nat_iff_lt {n k : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    k ∈ n ↔ ORDINAL1.isNatural k ∧ XXREAL_0.lt k n := by
  constructor
  · intro hk
    have hkn : ORDINAL1.isNatural k := mem_nat_isNatural hn hk
    have hsub : k ⊆ n := (ORDINAL1.natural_isOrdinal hn).1 k hk
    have hle : XXREAL_0.le k n := (NAT_1.th39 hkn hn).mpr hsub
    exact ⟨hkn, hle, fun heq => ORDINAL1.not_mem_self k (heq ▸ hk)⟩
  · rintro ⟨hkn, hle, hne⟩
    have hsub : k ⊆ n := (NAT_1.th39 hkn hn).mp hle
    exact ORDINAL1.th11 (ORDINAL1.natural_isOrdinal hkn).1 (ORDINAL1.natural_isOrdinal hn) ⟨hsub, hne⟩

/-! ## Integer Sums and `gr {a}` (`Def1`, `Th1`–`Th5`) -/

/-- Mizar `GR_CY_1:1`: `0` is a unity wrt `addint`. -/
theorem th1 : BINOP_1.is_a_unity_wrt (∅ : TarskiSet.{u}) BINOP_2.addint NUMBERS.INT := by
  rw [← BINOP_2.th4]
  exact BINOP_1.def8 BINOP_2.addint_having_a_unity

/-- Mizar `GR_CY_1:def 1`: `SumInt I = addint "**" I`. -/
noncomputable def SumInt (I : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSOP_1.foldOp NUMBERS.INT BINOP_2.addint I

/-- Mizar `GR_CY_1:2`: `Sum I = addint "**" I`. -/
theorem th2 (I : TarskiSet.{u}) :
    SumInt I = FINSOP_1.foldOp NUMBERS.INT BINOP_2.addint I := rfl

/-- Mizar `GR_CY_1:3`: `Sum (<*> INT) = 0`. -/
theorem th3 : SumInt (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  unfold SumInt
  have hne : (NUMBERS.INT : TarskiSet.{u}) ≠ ∅ := fun h =>
    (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ (INT_1.def2 (∅ : TarskiSet.{u})).mp (INT_1.natural_isInteger ORDINAL1.empty_isNatural))
  rw [FINSOP_1.th10 hne BINOP_2.addint_isBinOp BINOP_2.addint_having_a_unity]
  have hspec := SETWISEO.unity_spec BINOP_2.addint_having_a_unity
  exact BINOP_1.th10 (SETWISEO.unity_isElement BINOP_2.addint_having_a_unity)
    (SUBSET_1.isElement_of ((INT_1.def2 (∅ : TarskiSet.{u})).mp (INT_1.natural_isInteger ORDINAL1.empty_isNatural))) hspec th1

theorem SumInt_isInteger {I : TarskiSet.{u}} (hI : FINSEQ_1.isFinSequenceOf NUMBERS.INT I) :
    INT_1.isInteger (SumInt I) := by
  have hne : (NUMBERS.INT : TarskiSet.{u}) ≠ ∅ := fun h =>
    (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ (INT_1.def2 (∅ : TarskiSet.{u})).mp (INT_1.natural_isInteger ORDINAL1.empty_isNatural))
  refine FINSEQ_2.sch_IndSeqD (fun p => INT_1.isInteger (SumInt p)) ?_ ?_ hI
  · rw [th3]; exact INT_1.natural_isInteger ORDINAL1.empty_isNatural
  · intro p x hp hx ih
    unfold SumInt
    rw [FINSOP_1.th4 hne BINOP_2.addint_isBinOp hp hx (Or.inl BINOP_2.addint_having_a_unity)]
    rw [BINOP_2.def20 (show INT_1.isInteger (FINSOP_1.foldOp NUMBERS.INT BINOP_2.addint p) from ih) ((INT_1.def2 x).mpr hx)]
    exact INT_1.add_isInteger ih ((INT_1.def2 x).mpr hx)

/-- Mizar `GR_CY_1:4`: `Product (((len I) |-> a) |^ I) = a |^ (SumInt I)`. -/
theorem th4 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a I : TarskiSet.{u}} (ha : a ∈ G.carrier) (hI : FINSEQ_1.isFinSequenceOf NUMBERS.INT I) :
    GROUP_4.Product G (GROUP_4.powSeq G (FINSEQ_2.constSeq (FINSEQ_1.len I) a) I) =
      GROUP_1.pow G a (SumInt I) := by
  have hneZ : (NUMBERS.INT : TarskiSet.{u}) ≠ ∅ := fun h =>
    (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ (INT_1.def2 (∅ : TarskiSet.{u})).mp (INT_1.natural_isInteger ORDINAL1.empty_isNatural))
  refine FINSEQ_2.sch_IndSeqD (fun p =>
      GROUP_4.Product G (GROUP_4.powSeq G (FINSEQ_2.constSeq (FINSEQ_1.len p) a) p) =
        GROUP_1.pow G a (SumInt p)) ?_ ?_ hI
  · rw [FINSEQ_1.len_empty, FINSEQ_2.th58, GROUP_4.th21, GROUP_4.th8 hG, th3, pow_zero_eq hG.1 ha]
  · intro p x hp hx ih
    have hpn : ORDINAL1.isNatural (FINSEQ_1.len p) := FINSEQ_1.len_isNatural hp.1
    have hlen : FINSEQ_1.len (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)) = XCMPLX_0.add (FINSEQ_1.len p) FUNCT_3.one :=
      FINSEQ_2.th16 hp.1 x
    have hcp : FINSEQ_1.isFinSequenceOf G.carrier (FINSEQ_2.constSeq (FINSEQ_1.len p) a) := by
      refine ⟨FINSEQ_2.constSeq_isFinSequence hpn a, fun y hy => ?_⟩
      rcases (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction (FINSEQ_1.Seg (FINSEQ_1.len p)) a).2).mp hy with ⟨w, hw, rfl⟩
      have hw' : w ∈ FINSEQ_1.Seg (FINSEQ_1.len p) := by rw [← (FUNCOP_1.th13 (FINSEQ_1.Seg (FINSEQ_1.len p)) a).1]; exact hw
      rw [FUNCOP_1.th7 hw']; exact ha
    have hps_p := GROUP_4.powSeq_isFinSequenceOf hG.1 hcp hp (FINSEQ_2.constSeq_len hpn a)
    have hpowx : GROUP_1.pow G a x ∈ G.carrier :=
      elem_mem hG.1 (GROUP_1.pow_isElement hG.1 ha ((INT_1.def2 x).mpr hx))
    rw [hlen, FINSEQ_2.th60 hpn a,
        GROUP_4.th19 (FINSEQ_2.constSeq_isFinSequence hpn a) (FINSEQ_1.singletonSeq_isFinSequence a)
          hp.1 (FINSEQ_1.singletonSeq_isFinSequence x) (FINSEQ_2.constSeq_len hpn a)
          (by rw [((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence a)).mp rfl).1,
                  ((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).1]),
        GROUP_4.th22, GROUP_4.th6 hG hps_p hpowx, ih]
    unfold SumInt
    rw [FINSOP_1.th4 hneZ BINOP_2.addint_isBinOp hp hx (Or.inl BINOP_2.addint_having_a_unity),
        BINOP_2.def20 (show INT_1.isInteger (FINSOP_1.foldOp NUMBERS.INT BINOP_2.addint p) from SumInt_isInteger hp) ((INT_1.def2 x).mpr hx),
        pow_add_int hG ha (show INT_1.isInteger (FINSOP_1.foldOp NUMBERS.INT BINOP_2.addint p) from SumInt_isInteger hp) ((INT_1.def2 x).mpr hx)]

/-- Mizar `GR_CY_1:5`: `b ∈ gr {a} ↔ ∃ j : Integer, b = a |^ j`. -/
theorem th5 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    b ∈ (GROUP_4.gr hG (show TARSKI.singleton a ⊆ G.carrier from fun x hx => (TARSKI.def1 a x).mp hx ▸ ha)).carrier ↔
      ∃ j, INT_1.isInteger j ∧ b = GROUP_1.pow G a j := by
  rw [GROUP_4.th28 hG]
  constructor
  · rintro ⟨F, I, hF, hI, hlen, hrng, rfl⟩
    have hFeq : F = FINSEQ_2.constSeq (FINSEQ_1.len I) a := by
      have hc := FINSEQ_2.constSeq_isFinSequence (FINSEQ_1.len_isNatural hI.1) a
      refine FUNCT_1.th2 hF.1.1 hc.1 ?_ ?_
      · rw [← FINSEQ_1.def3 hF.1, ← FINSEQ_1.def3 hc, hlen, FINSEQ_2.constSeq_len (FINSEQ_1.len_isNatural hI.1) a]
      · intro k hk
        have hkSeg : k ∈ FINSEQ_1.Seg (FINSEQ_1.len I) := hlen ▸ (FINSEQ_1.def3 hF.1).symm ▸ hk
        rw [FINSEQ_2.th57 hkSeg]
        exact (TARSKI.def1 a _).mp (hrng _ ((FUNCT_1.def3 hF.1.1.2).mpr ⟨k, hk, rfl⟩))
    rw [hFeq, th4 hG ha hI]
    exact ⟨SumInt I, SumInt_isInteger hI, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    have h1a : FINSEQ_1.isFinSequenceOf G.carrier (FINSEQ_1.singletonSeq a) :=
      ⟨FINSEQ_1.singletonSeq_isFinSequence a, fun y hy =>
        (TARSKI.def1 a y).mp (((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence a)).mp rfl).2 ▸ hy) ▸ ha⟩
    have h1j : FINSEQ_1.isFinSequenceOf NUMBERS.INT (FINSEQ_1.singletonSeq j) :=
      ⟨FINSEQ_1.singletonSeq_isFinSequence j, fun y hy =>
        (TARSKI.def1 j y).mp (((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence j)).mp rfl).2 ▸ hy) ▸ (INT_1.def2 j).mp hj⟩
    refine ⟨FINSEQ_1.singletonSeq a, FINSEQ_1.singletonSeq j, h1a, h1j,
      by rw [((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence a)).mp rfl).1,
             ((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence j)).mp rfl).1],
      by rw [((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence a)).mp rfl).2],
      by rw [GROUP_4.th22, GROUP_4.th9 hG.1 (elem_mem hG.1 (GROUP_1.pow_isElement hG.1 ha hj))]⟩

/-! ## Finite Groups, Element Order, and Prime Order (`Th6`–`Th12`) -/

/-- Mizar `GR_CY_1:6`: in a finite group, no element has order `0`. -/
theorem th6 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hfin : FINSET_1.isFinite G.carrier) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    ¬ GROUP_1.isOfOrder0 G a := by
  intro h0
  -- Map f : omega → G.carrier, n ↦ a |^ n would be injective, contradicting finiteness of G
  obtain ⟨f, hfun, happ⟩ := FUNCT_2.sch_FuncEx1 ORDINAL1.omega G.carrier
    (fun n y => y = GROUP_1.pow G a n)
    (fun n hn => ⟨GROUP_1.pow G a n,
      elem_mem hG.1 (GROUP_1.pow_isElement hG.1 ha (INT_1.natural_isInteger ((ORDINAL1.def12 n).mpr hn))), rfl⟩)
  have hdom : RELAT_1.dom f = ORDINAL1.omega := ((FUNCT_2.def1 f ORDINAL1.omega G.carrier).mp hfun.2).1 hG.1
  have hf11 : FUNCT_1.isOneToOne f := by
    intro x y hx hy heq
    have hx' : x ∈ ORDINAL1.omega := hdom ▸ hx
    have hy' : y ∈ ORDINAL1.omega := hdom ▸ hy
    have hxn : ORDINAL1.isNatural x := (ORDINAL1.def12 x).mpr hx'
    have hyn : ORDINAL1.isNatural y := (ORDINAL1.def12 y).mpr hy'
    rw [happ x hx', happ y hy'] at heq
    -- WLOG x ≤ y or y ≤ x; then a |^ (y - x) = 1_G, so y - x = 0, so x = y
    rcases nat_le_total hxn hyn with hxy | hyx
    · have hd : ORDINAL1.isNatural (XCMPLX_0.sub y x) := (ORDINAL1.def12 _).mpr (NAT_1.th21 hxn hyn hxy)
      have hpow : GROUP_1.pow G a (XCMPLX_0.sub y x) = GROUP_1.oneG G := by
        unfold XCMPLX_0.sub
        rw [pow_add_int hG ha (INT_1.natural_isInteger hyn) (INT_1.neg_isInteger (INT_1.natural_isInteger hxn)),
            GROUP_1.th35 hG ha (INT_1.natural_isInteger hxn), ← heq]
        exact (GROUP_1.invG_spec hG (GROUP_1.pow_isElement hG.1 ha (INT_1.natural_isInteger hxn))).1
      have h0d := h0 _ hd hpow
      have h1 := XCMPLX_1.th26 (nat_isComplex hyn) (nat_isComplex hxn)
      have h2 : XCMPLX_0.add (XCMPLX_0.sub y x) x = y := by
        rw [← XCMPLX_1.th29 (nat_isComplex hyn) (nat_isComplex hxn) (nat_isComplex hxn), ← h1]
      rw [h0d, zero_add_c (nat_isComplex hxn)] at h2
      exact h2
    · have hd : ORDINAL1.isNatural (XCMPLX_0.sub x y) := (ORDINAL1.def12 _).mpr (NAT_1.th21 hyn hxn hyx)
      have hpow : GROUP_1.pow G a (XCMPLX_0.sub x y) = GROUP_1.oneG G := by
        unfold XCMPLX_0.sub
        rw [pow_add_int hG ha (INT_1.natural_isInteger hxn) (INT_1.neg_isInteger (INT_1.natural_isInteger hyn)),
            GROUP_1.th35 hG ha (INT_1.natural_isInteger hyn), heq]
        exact (GROUP_1.invG_spec hG (GROUP_1.pow_isElement hG.1 ha (INT_1.natural_isInteger hyn))).1
      have h0d := h0 _ hd hpow
      have h1 := XCMPLX_1.th26 (nat_isComplex hxn) (nat_isComplex hyn)
      have h2 : XCMPLX_0.add (XCMPLX_0.sub x y) y = x := by
        rw [← XCMPLX_1.th29 (nat_isComplex hxn) (nat_isComplex hyn) (nat_isComplex hyn), ← h1]
      rw [h0d, zero_add_c (nat_isComplex hyn)] at h2
      exact h2.symm
  have hrngsub : RELAT_1.rng f ⊆ G.carrier := by
    intro z hz
    rcases (FUNCT_1.def3 hfun.1.1.2).mp hz with ⟨n, hn, rfl⟩
    rw [happ n (hdom ▸ hn)]
    exact elem_mem hG.1 (GROUP_1.pow_isElement hG.1 ha (INT_1.natural_isInteger ((ORDINAL1.def12 n).mpr (hdom ▸ hn))))
  have heq_om : TARSKI.are_equipotent ORDINAL1.omega (RELAT_1.rng f) :=
    (WELLORD2.are_equipotent_fun _ _).mpr ⟨f, hfun.1.1, hf11, hdom, rfl⟩
  have hfin_om : FINSET_1.isFinite ORDINAL1.omega :=
    CARD_1.th38 (WELLORD2.are_equipotent_symm heq_om) (FINSET_1.th1 hrngsub hfin)
  exact omega_not_isFinite hfin_om

/-- Mizar `GR_CY_1:7`: in a finite group, `ord a = card (gr {a})`. -/
theorem th7 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hfin : FINSET_1.isFinite G.carrier) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    GROUP_1.ord G a = CARD_1.card (GROUP_4.gr hG (show TARSKI.singleton a ⊆ G.carrier from fun x hx => (TARSKI.def1 a x).mp hx ▸ ha)).carrier := by
  have hnot0 := th6 hG hfin ha
  have hord_spec := GROUP_1.ord_spec_not0 hnot0
  have hord_nat : ORDINAL1.isNatural (GROUP_1.ord G a) := GROUP_1.ord_isNatural G a
  have hord_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) (GROUP_1.ord G a) :=
    ⟨NAT_1.th2 hord_nat, fun h => hord_spec.1 h.symm⟩
  -- Bijection f : ord a → (gr {a}).carrier, k ↦ a |^ k
  let H := GROUP_4.gr hG (show TARSKI.singleton a ⊆ G.carrier from fun x hx => (TARSKI.def1 a x).mp hx ▸ ha)
  obtain ⟨f, hfun, happ⟩ := FUNCT_2.sch_FuncEx1 (GROUP_1.ord G a) H.carrier
    (fun k y => y = GROUP_1.pow G a k)
    (fun k hk => ⟨GROUP_1.pow G a k,
      (th5 hG ha).mpr ⟨k, INT_1.natural_isInteger ((mem_nat_iff_lt hord_nat).mp hk).1, rfl⟩, rfl⟩)
  have hdom : RELAT_1.dom f = GROUP_1.ord G a :=
    ((FUNCT_2.def1 f (GROUP_1.ord G a) H.carrier).mp hfun.2).1 (GROUP_4.gr_isSubgroup hG _).1
  have hf11 : FUNCT_1.isOneToOne f := by
    intro x y hx hy heq
    have hx' := (mem_nat_iff_lt hord_nat).mp (hdom ▸ hx)
    have hy' := (mem_nat_iff_lt hord_nat).mp (hdom ▸ hy)
    rw [happ x (hdom ▸ hx), happ y (hdom ▸ hy)] at heq
    rcases nat_le_total hx'.1 hy'.1 with hxy | hyx
    · have hd : ORDINAL1.isNatural (XCMPLX_0.sub y x) := (ORDINAL1.def12 _).mpr (NAT_1.th21 hx'.1 hy'.1 hxy)
      have hpow : GROUP_1.pow G a (XCMPLX_0.sub y x) = GROUP_1.oneG G := by
        unfold XCMPLX_0.sub
        rw [pow_add_int hG ha (INT_1.natural_isInteger hy'.1) (INT_1.neg_isInteger (INT_1.natural_isInteger hx'.1)),
            GROUP_1.th35 hG ha (INT_1.natural_isInteger hx'.1), ← heq]
        exact (GROUP_1.invG_spec hG (GROUP_1.pow_isElement hG.1 ha (INT_1.natural_isInteger hx'.1))).1
      have hd0 : XCMPLX_0.sub y x = ∅ := by
        refine Classical.byContradiction fun hne => ?_
        have hge : XXREAL_0.le (GROUP_1.ord G a) (XCMPLX_0.sub y x) := hord_spec.2.2 _ hd hpow hne
        have hle_y : XXREAL_0.le (XCMPLX_0.sub y x) y := by
          have h1 := (XREAL_1.th6 (XREAL_0.natural_isReal ORDINAL1.empty_isNatural)
            (XREAL_0.natural_isReal hx'.1) (XREAL_0.natural_isReal hd)).mp (NAT_1.th2 hx'.1)
          rw [zero_add_c (nat_isComplex hd), XCMPLX_0.add_comm (nat_isComplex hx'.1) (nat_isComplex hd),
              ← XCMPLX_1.th29 (nat_isComplex hy'.1) (nat_isComplex hx'.1) (nat_isComplex hx'.1),
              ← XCMPLX_1.th26 (nat_isComplex hy'.1) (nat_isComplex hx'.1)] at h1
          exact h1
        have hge_y := XXREAL_0.th2 (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hord_nat))
          (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hd))
          (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hy'.1)) hge hle_y
        exact hy'.2.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hy'.1))
          (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hord_nat)) hy'.2.1 hge_y)
      have h2 : XCMPLX_0.add (XCMPLX_0.sub y x) x = y := by
        rw [← XCMPLX_1.th29 (nat_isComplex hy'.1) (nat_isComplex hx'.1) (nat_isComplex hx'.1),
            ← XCMPLX_1.th26 (nat_isComplex hy'.1) (nat_isComplex hx'.1)]
      rw [hd0, zero_add_c (nat_isComplex hx'.1)] at h2
      exact h2
    · have hd : ORDINAL1.isNatural (XCMPLX_0.sub x y) := (ORDINAL1.def12 _).mpr (NAT_1.th21 hy'.1 hx'.1 hyx)
      have hpow : GROUP_1.pow G a (XCMPLX_0.sub x y) = GROUP_1.oneG G := by
        unfold XCMPLX_0.sub
        rw [pow_add_int hG ha (INT_1.natural_isInteger hx'.1) (INT_1.neg_isInteger (INT_1.natural_isInteger hy'.1)),
            GROUP_1.th35 hG ha (INT_1.natural_isInteger hy'.1), heq]
        exact (GROUP_1.invG_spec hG (GROUP_1.pow_isElement hG.1 ha (INT_1.natural_isInteger hy'.1))).1
      have hd0 : XCMPLX_0.sub x y = ∅ := by
        refine Classical.byContradiction fun hne => ?_
        have hge : XXREAL_0.le (GROUP_1.ord G a) (XCMPLX_0.sub x y) := hord_spec.2.2 _ hd hpow hne
        have hle_x : XXREAL_0.le (XCMPLX_0.sub x y) x := by
          have h1 := (XREAL_1.th6 (XREAL_0.natural_isReal ORDINAL1.empty_isNatural)
            (XREAL_0.natural_isReal hy'.1) (XREAL_0.natural_isReal hd)).mp (NAT_1.th2 hy'.1)
          rw [zero_add_c (nat_isComplex hd), XCMPLX_0.add_comm (nat_isComplex hy'.1) (nat_isComplex hd),
              ← XCMPLX_1.th29 (nat_isComplex hx'.1) (nat_isComplex hy'.1) (nat_isComplex hy'.1),
              ← XCMPLX_1.th26 (nat_isComplex hx'.1) (nat_isComplex hy'.1)] at h1
          exact h1
        have hge_x := XXREAL_0.th2 (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hord_nat))
          (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hd))
          (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hx'.1)) hge hle_x
        exact hx'.2.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hx'.1))
          (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hord_nat)) hx'.2.1 hge_x)
      have h2 : XCMPLX_0.add (XCMPLX_0.sub x y) y = x := by
        rw [← XCMPLX_1.th29 (nat_isComplex hx'.1) (nat_isComplex hy'.1) (nat_isComplex hy'.1),
            ← XCMPLX_1.th26 (nat_isComplex hx'.1) (nat_isComplex hy'.1)]
      rw [hd0, zero_add_c (nat_isComplex hy'.1)] at h2
      exact h2.symm
  have hrng : RELAT_1.rng f = H.carrier := by
    apply eq_of_sub
    · intro z hz
      rcases (FUNCT_1.def3 hfun.1.1.2).mp hz with ⟨k, hk, rfl⟩
      rw [happ k (hdom ▸ hk)]
      exact (th5 hG ha).mpr ⟨k, INT_1.natural_isInteger ((mem_nat_iff_lt hord_nat).mp (hdom ▸ hk)).1, rfl⟩
    · intro z hz
      rcases (th5 hG ha).mp hz with ⟨j, hj, rfl⟩
      -- j = ord a * (j div ord a) + (j mod ord a), with 0 ≤ r < ord a
      let r := INT_1.intMod j (GROUP_1.ord G a)
      let q := INT_1.intDiv j (GROUP_1.ord G a)
      have hordZ := INT_1.natural_isInteger hord_nat
      have hr_ge : XXREAL_0.le (∅ : TarskiSet.{u}) r := INT_1.th57 hj hordZ hord_pos.1
      have hr_lt : XXREAL_0.lt r (GROUP_1.ord G a) := INT_1.th58 hj hordZ hord_pos
      have hr_nat : ORDINAL1.isNatural r := nonneg_int_isNatural (INT_1.intMod_isInteger hj hordZ) hr_ge
      have hr_mem : r ∈ GROUP_1.ord G a := (mem_nat_iff_lt hord_nat).mpr ⟨hr_nat, hr_lt⟩
      have hdiv : j = XCMPLX_0.add (XCMPLX_0.mul q (GROUP_1.ord G a)) r :=
        INT_1.th59 hj hordZ hord_spec.1
      have hqZ : INT_1.isInteger q := INT_1.intDiv_isInteger j (GROUP_1.ord G a)
      have hrZ : INT_1.isInteger r := INT_1.natural_isInteger hr_nat
      have hpow_eq : GROUP_1.pow G a j = GROUP_1.pow G a r := by
        rw [hdiv, pow_add_int hG ha (INT_1.mul_isInteger hqZ hordZ) hrZ,
            XCMPLX_0.mul_comm (int_isComplex hqZ) (int_isComplex hordZ),
            GROUP_1.th34 hG ha hordZ hqZ, hord_spec.2.1]
        have h1q : GROUP_1.pow G (GROUP_1.oneG G) q = GROUP_1.oneG G := GROUP_1.th30 hG hqZ
        rw [h1q, one_mul hG (elem_mem hG.1 (GROUP_1.pow_isElement hG.1 ha hrZ))]
      refine (FUNCT_1.def3 hfun.1.1.2).mpr ⟨r, hdom.symm ▸ hr_mem, ?_⟩
      rw [happ r hr_mem, hpow_eq]
  have heq : TARSKI.are_equipotent (GROUP_1.ord G a) H.carrier := (WELLORD2.are_equipotent_fun _ _).mpr ⟨f, hfun.1.1, hf11, hdom, hrng⟩
  rw [← card_segm hord_nat]
  exact (CARD_1.th5 _ _).mp heq

/-- Mizar `GR_CY_1:8`: `ord a divides card G` in a finite group. -/
theorem th8 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hfin : FINSET_1.isFinite G.carrier) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    INT_1.divides (GROUP_1.ord G a) (CARD_1.card G.carrier) := by
  rw [th7 hG hfin ha]
  exact GROUP_2.th148 hG hfin (GROUP_4.gr_isSubgroup hG _)

/-- Mizar `GR_CY_1:9`: `a |^ card G = 1_G` in a finite group. -/
theorem th9 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hfin : FINSET_1.isFinite G.carrier) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    GROUP_1.pow G a (CARD_1.card G.carrier) = GROUP_1.oneG G := by
  have hnot0 := th6 hG hfin ha
  have hord_spec := GROUP_1.ord_spec_not0 hnot0
  have hord_nat := GROUP_1.ord_isNatural G a
  rcases th8 hG hfin ha with ⟨k, hkZ, hcard_eq⟩
  rw [hcard_eq, GROUP_1.th34 hG ha (INT_1.natural_isInteger hord_nat) hkZ,
      hord_spec.2.1, GROUP_1.th30 hG hkZ]

/-- Mizar `GR_CY_1:10`: `(a |^ n)" = a |^ (card G - (n mod card G))` in a finite group. -/
theorem th10 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hfin : FINSET_1.isFinite G.carrier) {a n : TarskiSet.{u}}
    (ha : a ∈ G.carrier) (hn : ORDINAL1.isNatural n) :
    GROUP_1.invG G (GROUP_1.pow G a n) =
      GROUP_1.pow G a (XCMPLX_0.sub (CARD_1.card G.carrier) (INT_1.intMod n (CARD_1.card G.carrier))) := by
  have hGn : ORDINAL1.isNatural (CARD_1.card G.carrier) := card_finite_isNatural hfin
  have hGne : CARD_1.card G.carrier ≠ ∅ := fun h => hG.1 (card_eq_empty h)
  have hGpos : XXREAL_0.lt (∅ : TarskiSet.{u}) (CARD_1.card G.carrier) := ⟨NAT_1.th2 hGn, fun h => hGne h.symm⟩
  have hGZ := INT_1.natural_isInteger hGn
  have hnZ := INT_1.natural_isInteger hn
  let r := INT_1.intMod n (CARD_1.card G.carrier)
  let q := INT_1.intDiv n (CARD_1.card G.carrier)
  have hrZ : INT_1.isInteger r := INT_1.intMod_isInteger hnZ hGZ
  have hqZ : INT_1.isInteger q := INT_1.intDiv_isInteger n (CARD_1.card G.carrier)
  have hdiv : n = XCMPLX_0.add (XCMPLX_0.mul q (CARD_1.card G.carrier)) r := INT_1.th59 hnZ hGZ hGne
  have hpow_nr : GROUP_1.pow G a n = GROUP_1.pow G a r := by
    rw [hdiv, pow_add_int hG ha (INT_1.mul_isInteger hqZ hGZ) hrZ,
        XCMPLX_0.mul_comm (int_isComplex hqZ) (int_isComplex hGZ),
        GROUP_1.th34 hG ha hGZ hqZ, th9 hG hfin ha, GROUP_1.th30 hG hqZ,
        one_mul hG (elem_mem hG.1 (GROUP_1.pow_isElement hG.1 ha hrZ))]
  rw [hpow_nr]
  unfold XCMPLX_0.sub
  rw [pow_add_int hG ha hGZ (INT_1.neg_isInteger hrZ), th9 hG hfin ha,
      GROUP_1.th35 hG ha hrZ, one_mul hG (inv_mem hG.1 _)]

/-- Mizar `GR_CY_1:11`: finite group with `card G > 1` has an element `a ≠ 1_G`. -/
theorem th11 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (_hfin : FINSET_1.isFinite G.carrier)
    (hgt : XXREAL_0.lt FUNCT_3.one (CARD_1.card G.carrier)) :
    ∃ a, a ∈ G.carrier ∧ a ≠ GROUP_1.oneG G := by
  refine Classical.byContradiction fun hno => ?_
  have hsub : G.carrier = TARSKI.singleton (GROUP_1.oneG G) := by
    apply eq_of_sub
    · intro x hx
      refine (TARSKI.def1 _ x).mpr (Classical.byContradiction fun hne => hno ⟨x, hx, hne⟩)
    · intro x hx; exact (TARSKI.def1 _ x).mp hx ▸ one_mem hG.1
  have hc1 : CARD_1.card G.carrier = FUNCT_3.one := by rw [hsub, CARD_1.th30, num1_eq_one]
  exact hgt.2 hc1.symm

/-- Mizar `GR_CY_1:12`: finite group of prime order has only `(1).G` and `G` as subgroups. -/
theorem th12 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hfin : FINSET_1.isFinite G.carrier) (hprime : INT_2.isPrime (CARD_1.card G.carrier))
    (hH : GROUP_2.isSubgroup H G) :
    H = GROUP_2.trivialSubgroup hG ∨ H = G := by
  have hHfin : FINSET_1.isFinite H.carrier := FINSET_1.th1 hH.2.2.1 hfin
  have hHn : ORDINAL1.isNatural (CARD_1.card H.carrier) := card_finite_isNatural hHfin
  have hdiv := GROUP_2.th148 hG hfin hH
  rcases hprime.2 (CARD_1.card H.carrier) hHn hdiv with h1 | hp
  · left
    have hsub1 : (GROUP_2.trivialSubgroup hG).carrier ⊆ H.carrier := (GROUP_2.th65 hG hH).2.2.1
    have hcard1 : CARD_1.card (GROUP_2.trivialSubgroup hG).carrier = FUNCT_3.one := by
      rw [GROUP_2.trivialSubgroup_carrier, CARD_1.th30, num1_eq_one]
    exact GROUP_2.th59 hH (GROUP_2.trivialSubgroup_isSubgroup hG)
      (eq_of_sub_of_finite_card_eq hHfin hsub1 (hcard1.trans h1.symm)).symm
  · right
    exact GROUP_2.th59 hH (GROUP_2.th54 hG)
      (eq_of_sub_of_finite_card_eq hfin hH.2.2.1 hp)

/-! ## `INT.Group` and `INT.Group(n)` (`Def2`–`Def6`, `Th13`–`Th16`) -/

/-- Mizar `GR_CY_1:def 2`: `INT.Group = multMagma (# INT, addint #)`. -/
noncomputable def INTGroup : ALGSTR_0.MultMagma.{u} :=
  { carrier := NUMBERS.INT
    multF := BINOP_2.addint
    multF_binOp := BINOP_2.addint_isBinOp }

/-- Mizar `GR_CY_1` registration: `INT.Group` is a group. -/
theorem INTGroup_isGroup : GROUP_1.isGroup (INTGroup.{u}) := by
  have h0Z : (∅ : TarskiSet.{u}) ∈ NUMBERS.INT :=
    (INT_1.def2 (∅ : TarskiSet.{u})).mp (INT_1.natural_isInteger ORDINAL1.empty_isNatural)
  have hne : (INTGroup.{u}).carrier ≠ ∅ := fun h => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ h0Z)
  have hgl : GROUP_1.isGroupLike (INTGroup.{u}) := by
    refine ⟨∅, mem_elem h0Z, fun h hh => ?_⟩
    have hhZ : h ∈ NUMBERS.INT := elem_mem hne hh
    have hhI : INT_1.isInteger h := (INT_1.def2 h).mpr hhZ
    have hnegZ : XCMPLX_0.neg h ∈ NUMBERS.INT := (INT_1.def2 _).mp (INT_1.neg_isInteger hhI)
    have hmul : ∀ x y, x ∈ NUMBERS.INT → y ∈ NUMBERS.INT → ALGSTR_0.mul INTGroup x y = XCMPLX_0.add x y :=
      fun x y hx hy => BINOP_2.def20 hx hy
    refine ⟨by rw [hmul h ∅ hhZ h0Z, add_zero_c (int_isComplex hhI)],
            by rw [hmul ∅ h h0Z hhZ, zero_add_c (int_isComplex hhI)],
            XCMPLX_0.neg h, mem_elem hnegZ,
            by rw [hmul h _ hhZ hnegZ]; exact XCMPLX_1.th14 (int_isComplex hhI),
            by rw [hmul _ h hnegZ hhZ, XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (int_isComplex hhI)) (int_isComplex hhI)]; exact XCMPLX_1.th14 (int_isComplex hhI)⟩
  have hass : GROUP_1.isAssociative (INTGroup.{u}) := by
    intro a b c ha hb hc
    have haZ := elem_mem hne ha; have hbZ := elem_mem hne hb; have hcZ := elem_mem hne hc
    have haI := (INT_1.def2 a).mpr haZ; have hbI := (INT_1.def2 b).mpr hbZ; have hcI := (INT_1.def2 c).mpr hcZ
    have habZ := (INT_1.def2 _).mp (INT_1.add_isInteger haI hbI)
    have hbcZ := (INT_1.def2 _).mp (INT_1.add_isInteger hbI hcI)
    change BINOP_1.apply2 BINOP_2.addint (BINOP_1.apply2 BINOP_2.addint a b) c =
           BINOP_1.apply2 BINOP_2.addint a (BINOP_1.apply2 BINOP_2.addint b c)
    rw [BINOP_2.def20 haZ hbZ, BINOP_2.def20 habZ hcZ,
        BINOP_2.def20 hbZ hcZ, BINOP_2.def20 haZ hbcZ,
        XCMPLX_1.th1 (int_isComplex haI) (int_isComplex hbI) (int_isComplex hcI)]
  exact ⟨hne, hgl, hass⟩

theorem addintN_exists {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅) :
    ∃ op, BINOP_1.isBinOp op n ∧
      ∀ k l, k ∈ n → l ∈ n → BINOP_1.apply2 op k l = INT_1.intMod (XCMPLX_0.add k l) n := by
  have hnpos : XXREAL_0.lt (∅ : TarskiSet.{u}) n := ⟨NAT_1.th2 hn, fun h => hn0 h.symm⟩
  have hnZ := INT_1.natural_isInteger hn
  obtain ⟨op, hop, hspec⟩ := FUNCT_2.sch_FuncEx1 (ZFMISC_1.product n n) n
    (fun p z => ∀ k l, p = TARSKI.pair k l → z = INT_1.intMod (XCMPLX_0.add k l) n)
    (fun p hp => by
      rcases (ZFMISC_1.def2 n n p).mp hp with ⟨k, l, hk, hl, rfl⟩
      have hkn := ((mem_nat_iff_lt hn).mp hk).1
      have hln := ((mem_nat_iff_lt hn).mp hl).1
      have hklZ := INT_1.natural_isInteger (NAT_1.add_isNatural hkn hln)
      have hr_ge := INT_1.th57 hklZ hnZ hnpos.1
      have hr_lt := INT_1.th58 hklZ hnZ hnpos
      have hr_nat := nonneg_int_isNatural (INT_1.intMod_isInteger hklZ hnZ) hr_ge
      exact ⟨INT_1.intMod (XCMPLX_0.add k l) n, (mem_nat_iff_lt hn).mpr ⟨hr_nat, hr_lt⟩,
        fun k' l' heq => by rw [(XTUPLE_0.th1 heq).1, (XTUPLE_0.th1 heq).2]⟩)
  exact ⟨op, hop, fun k l hk hl => hspec _ (ZFMISC_1.th87.mpr ⟨hk, hl⟩) k l rfl⟩

/-- Mizar `GR_CY_1:def 4`: `addint(n)` — addition modulo `n` on `Segm n`. -/
noncomputable def addintN {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅) : TarskiSet.{u} :=
  Classical.choose (addintN_exists hn hn0)

theorem addintN_isBinOp {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅) :
    BINOP_1.isBinOp (addintN hn hn0) n :=
  (Classical.choose_spec (addintN_exists hn hn0)).1

theorem addintN_apply {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅)
    {k l : TarskiSet.{u}} (hk : k ∈ n) (hl : l ∈ n) :
    BINOP_1.apply2 (addintN hn hn0) k l = INT_1.intMod (XCMPLX_0.add k l) n :=
  (Classical.choose_spec (addintN_exists hn hn0)).2 k l hk hl

/-- Mizar `GR_CY_1:def 5`: `INT.Group(n) = multMagma (# Segm n, addint(n) #)`. -/
noncomputable def INTGroupN {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅) : ALGSTR_0.MultMagma.{u} :=
  { carrier := n
    multF := addintN hn hn0
    multF_binOp := addintN_isBinOp hn hn0 }

private theorem intMod_of_lt {n k : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hk : ORDINAL1.isNatural k) (hlt : XXREAL_0.lt k n) :
    INT_1.intMod k n = k :=
  NAT_D.th24 hk hn hlt

private theorem intMod_add_mod {n a b : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    INT_1.intMod (XCMPLX_0.add (INT_1.intMod a n) b) n = INT_1.intMod (XCMPLX_0.add a b) n :=
  (NAT_D.th22 ha hb hn).symm

/-- Mizar `GR_CY_1` registration: `INT.Group(n)` is a finite group. -/
theorem INTGroupN_isGroup {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅) :
    GROUP_1.isGroup (INTGroupN hn hn0) ∧ FINSET_1.isFinite (INTGroupN hn hn0).carrier := by
  have hnpos : XXREAL_0.lt (∅ : TarskiSet.{u}) n := ⟨NAT_1.th2 hn, fun h => hn0 h.symm⟩
  have h0n : (∅ : TarskiSet.{u}) ∈ n := (mem_nat_iff_lt hn).mpr ⟨ORDINAL1.empty_isNatural, hnpos⟩
  have hne : (INTGroupN hn hn0).carrier ≠ ∅ := fun h => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ h0n)
  have hgl : GROUP_1.isGroupLike (INTGroupN hn hn0) := by
    refine ⟨∅, mem_elem h0n, fun h hh => ?_⟩
    have hhn : h ∈ n := elem_mem hne hh
    have ⟨hh_nat, hh_lt⟩ := (mem_nat_iff_lt hn).mp hhn
    refine ⟨by change BINOP_1.apply2 (addintN hn hn0) h ∅ = h
               rw [addintN_apply hn hn0 hhn h0n, add_zero_c (nat_isComplex hh_nat), intMod_of_lt hn hh_nat hh_lt],
            by change BINOP_1.apply2 (addintN hn hn0) ∅ h = h
               rw [addintN_apply hn hn0 h0n hhn, zero_add_c (nat_isComplex hh_nat), intMod_of_lt hn hh_nat hh_lt], ?_⟩
    by_cases hh0 : h = ∅
    · subst hh0
      refine ⟨∅, mem_elem h0n,
        by change BINOP_1.apply2 (addintN hn hn0) ∅ ∅ = ∅
           rw [addintN_apply hn hn0 h0n h0n, add_zero_c (nat_isComplex ORDINAL1.empty_isNatural), intMod_of_lt hn ORDINAL1.empty_isNatural hnpos],
        by change BINOP_1.apply2 (addintN hn hn0) ∅ ∅ = ∅
           rw [addintN_apply hn hn0 h0n h0n, add_zero_c (nat_isComplex ORDINAL1.empty_isNatural), intMod_of_lt hn ORDINAL1.empty_isNatural hnpos]⟩
    · let inv_h := XCMPLX_0.sub n h
      have hinv_nat : ORDINAL1.isNatural inv_h := (ORDINAL1.def12 _).mpr (NAT_1.th21 hh_nat hn hh_lt.1)
      have hinv_lt : XXREAL_0.lt inv_h n := by
        have hpos_h : XXREAL_0.lt (∅ : TarskiSet.{u}) h := ⟨NAT_1.th2 hh_nat, fun e => hh0 e.symm⟩
        have h1 := (XREAL_1.th6 (XREAL_0.natural_isReal ORDINAL1.empty_isNatural)
          (XREAL_0.natural_isReal hh_nat) (XREAL_0.natural_isReal hinv_nat)).mp hpos_h.1
        rw [zero_add_c (nat_isComplex hinv_nat), XCMPLX_0.add_comm (nat_isComplex hh_nat) (nat_isComplex hinv_nat),
            ← XCMPLX_1.th29 (nat_isComplex hn) (nat_isComplex hh_nat) (nat_isComplex hh_nat),
            ← XCMPLX_1.th26 (nat_isComplex hn) (nat_isComplex hh_nat)] at h1
        refine ⟨h1, fun heq => hh0 ?_⟩
        have h2 : XCMPLX_0.add inv_h h = n := by
          rw [← XCMPLX_1.th29 (nat_isComplex hn) (nat_isComplex hh_nat) (nat_isComplex hh_nat),
              ← XCMPLX_1.th26 (nat_isComplex hn) (nat_isComplex hh_nat)]
        rw [heq] at h2
        have h3 : XCMPLX_0.add h n = XCMPLX_0.add (∅ : TarskiSet.{u}) n := by
          rw [XCMPLX_0.add_comm (nat_isComplex hh_nat) (nat_isComplex hn), h2, zero_add_c (nat_isComplex hn)]
        exact XCMPLX_1.th2 (nat_isComplex hh_nat) (nat_isComplex ORDINAL1.empty_isNatural) (nat_isComplex hn) h3
      have hinv_mem : inv_h ∈ n := (mem_nat_iff_lt hn).mpr ⟨hinv_nat, hinv_lt⟩
      have hsum : XCMPLX_0.add h inv_h = n := by
        rw [XCMPLX_0.add_comm (nat_isComplex hh_nat) (nat_isComplex hinv_nat),
            ← XCMPLX_1.th29 (nat_isComplex hn) (nat_isComplex hh_nat) (nat_isComplex hh_nat),
            ← XCMPLX_1.th26 (nat_isComplex hn) (nat_isComplex hh_nat)]
      have hmodn : INT_1.intMod n n = ∅ := NAT_D.th25 hn
      refine ⟨inv_h, mem_elem hinv_mem,
        by change BINOP_1.apply2 (addintN hn hn0) h inv_h = ∅
           rw [addintN_apply hn hn0 hhn hinv_mem, hsum, hmodn],
        by change BINOP_1.apply2 (addintN hn hn0) inv_h h = ∅
           rw [addintN_apply hn hn0 hinv_mem hhn, XCMPLX_0.add_comm (nat_isComplex hinv_nat) (nat_isComplex hh_nat), hsum, hmodn]⟩
  have hass : GROUP_1.isAssociative (INTGroupN hn hn0) := by
    intro a b c ha hb hc
    have han := elem_mem hne ha; have hbn := elem_mem hne hb; have hcn := elem_mem hne hc
    have haN := ((mem_nat_iff_lt hn).mp han).1
    have hbN := ((mem_nat_iff_lt hn).mp hbn).1
    have hcN := ((mem_nat_iff_lt hn).mp hcn).1
    have hab_mem : BINOP_1.apply2 (addintN hn hn0) a b ∈ n :=
      elem_mem hne (ALGSTR_0.mul_isElement (INTGroupN hn hn0) ha hb)
    have hbc_mem : BINOP_1.apply2 (addintN hn hn0) b c ∈ n :=
      elem_mem hne (ALGSTR_0.mul_isElement (INTGroupN hn hn0) hb hc)
    have hbcN : ORDINAL1.isNatural (INT_1.intMod (XCMPLX_0.add b c) n) := by
      rw [← addintN_apply hn hn0 hbn hcn]; exact ((mem_nat_iff_lt hn).mp hbc_mem).1
    change BINOP_1.apply2 (addintN hn hn0) (BINOP_1.apply2 (addintN hn hn0) a b) c =
           BINOP_1.apply2 (addintN hn hn0) a (BINOP_1.apply2 (addintN hn hn0) b c)
    rw [addintN_apply hn hn0 hab_mem hcn, addintN_apply hn hn0 han hbn,
        addintN_apply hn hn0 han hbc_mem, addintN_apply hn hn0 hbn hcn,
        intMod_add_mod hn (NAT_1.add_isNatural haN hbN) hcN]
    symm
    rw [XCMPLX_0.add_comm (nat_isComplex haN) (nat_isComplex hbcN),
        intMod_add_mod hn (NAT_1.add_isNatural hbN hcN) haN,
        XCMPLX_0.add_comm (nat_isComplex (NAT_1.add_isNatural hbN hcN)) (nat_isComplex haN),
        ← XCMPLX_1.th1 (nat_isComplex haN) (nat_isComplex hbN) (nat_isComplex hcN)]
  have hfin : FINSET_1.isFinite n := isNatural_isFinite hn
  exact ⟨⟨hne, hgl, hass⟩, hfin⟩

/-- Mizar `GR_CY_1:13`: `1_INT.Group = 0`. -/
theorem th13 : GROUP_1.oneG (INTGroup.{u}) = (∅ : TarskiSet.{u}) := by
  have hG := INTGroup_isGroup.{u}
  have h0Z : (∅ : TarskiSet.{u}) ∈ NUMBERS.INT :=
    (INT_1.def2 (∅ : TarskiSet.{u})).mp (INT_1.natural_isInteger ORDINAL1.empty_isNatural)
  exact (GROUP_1.th4 (GROUP_1.isGroupLike_isUnital hG.2.1) (mem_elem h0Z) fun h hh => by
    have hhZ := elem_mem hG.1 hh
    have hhI := (INT_1.def2 h).mpr hhZ
    exact ⟨by change BINOP_1.apply2 BINOP_2.addint h ∅ = h; rw [BINOP_2.def20 hhI (INT_1.natural_isInteger ORDINAL1.empty_isNatural), add_zero_c (int_isComplex hhI)],
           by change BINOP_1.apply2 BINOP_2.addint ∅ h = h; rw [BINOP_2.def20 (INT_1.natural_isInteger ORDINAL1.empty_isNatural) hhI, zero_add_c (int_isComplex hhI)]⟩).symm

/-- Mizar `GR_CY_1:14`: `1_INT.Group(n) = 0`. -/
theorem th14 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅) :
    GROUP_1.oneG (INTGroupN hn hn0) = (∅ : TarskiSet.{u}) := by
  have hG := (INTGroupN_isGroup hn hn0).1
  have hnpos : XXREAL_0.lt (∅ : TarskiSet.{u}) n := ⟨NAT_1.th2 hn, fun h => hn0 h.symm⟩
  have h0n : (∅ : TarskiSet.{u}) ∈ n := (mem_nat_iff_lt hn).mpr ⟨ORDINAL1.empty_isNatural, hnpos⟩
  exact (GROUP_1.th4 (GROUP_1.isGroupLike_isUnital hG.2.1) (mem_elem h0n) fun h hh => by
    have hhn := elem_mem hG.1 hh
    have ⟨hhN, hhlt⟩ := (mem_nat_iff_lt hn).mp hhn
    exact ⟨by change BINOP_1.apply2 (addintN hn hn0) h ∅ = h; rw [addintN_apply hn hn0 hhn h0n, add_zero_c (nat_isComplex hhN), intMod_of_lt hn hhN hhlt],
           by change BINOP_1.apply2 (addintN hn hn0) ∅ h = h; rw [addintN_apply hn hn0 h0n hhn, zero_add_c (nat_isComplex hhN), intMod_of_lt hn hhN hhlt]⟩).symm

/-- Mizar `GR_CY_1:def 6`: `@'h` (coercion of integer `h` to `Element of INT.Group`). -/
def intToGroup (h : TarskiSet.{u}) : TarskiSet.{u} := h

/-- Mizar `GR_CY_1:15`: in `INT.Group`, `h" = -h`. -/
theorem th15 {h : TarskiSet.{u}} (hh : h ∈ NUMBERS.INT) :
    GROUP_1.invG INTGroup h = XCMPLX_0.neg h := by
  have hG := INTGroup_isGroup.{u}
  have hhI := (INT_1.def2 h).mpr hh
  have hnegZ : XCMPLX_0.neg h ∈ NUMBERS.INT := (INT_1.def2 _).mp (INT_1.neg_isInteger hhI)
  refine (GROUP_1.th5 hG (mem_elem hh) (mem_elem hnegZ) ?_ ?_).symm
  · change BINOP_1.apply2 BINOP_2.addint h (XCMPLX_0.neg h) = GROUP_1.oneG INTGroup
    rw [BINOP_2.def20 hhI (INT_1.neg_isInteger hhI), th13, ← XCMPLX_0.def8, XCMPLX_1.th14 (int_isComplex hhI)]
  · change BINOP_1.apply2 BINOP_2.addint (XCMPLX_0.neg h) h = GROUP_1.oneG INTGroup
    rw [BINOP_2.def20 (INT_1.neg_isInteger hhI) hhI, th13,
        XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (int_isComplex hhI)) (int_isComplex hhI),
        ← XCMPLX_0.def8, XCMPLX_1.th14 (int_isComplex hhI)]

/-- Mizar `GR_CY_1:16`: in `INT.Group`, `j = (@'1) |^ j`. -/
theorem th16 {j : TarskiSet.{u}} (hj : INT_1.isInteger j) :
    j = GROUP_1.pow INTGroup FUNCT_3.one j := by
  have hG := INTGroup_isGroup.{u}
  have h1Z : FUNCT_3.one ∈ NUMBERS.INT := (INT_1.def2 _).mp (INT_1.natural_isInteger one_isNatural)
  have hnat : ∀ n, ORDINAL1.isNatural n → n = GROUP_1.pow INTGroup FUNCT_3.one n := by
    intro n hn
    refine NAT_1.sch_NatInd (fun k => k = GROUP_1.pow INTGroup FUNCT_3.one k) ?_ ?_ n hn
    · rw [pow_zero_eq hG.1 h1Z, th13]
    · intro k hk ih
      rw [pow_add_int hG h1Z (INT_1.natural_isInteger hk) (INT_1.natural_isInteger one_isNatural),
          ← ih, pow_one_eq hG h1Z]
      exact (BINOP_2.def20 (INT_1.natural_isInteger hk) (INT_1.natural_isInteger one_isNatural)).symm
  rcases INT_1.th2 hj with ⟨k, hk, heq | heq⟩
  · rw [heq]; exact hnat k ((ORDINAL1.def12 k).mpr hk)
  · have hkn := (ORDINAL1.def12 k).mpr hk
    rw [heq, GROUP_1.th35 hG h1Z (INT_1.natural_isInteger hkn), ← hnat k hkn,
        th15 ((INT_1.def2 k).mp (INT_1.natural_isInteger hkn))]

/-! ## Cyclic Groups (`Def7`, `Th17`–`Th23`) -/

/-- Mizar `GR_CY_1:def 7`: `G` is cyclic (`∃ a ∈ G, gr {a} = G`). -/
def isCyclic {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) : Prop :=
  ∃ a, ∃ ha : a ∈ G.carrier, GROUP_4.gr hG (show TARSKI.singleton a ⊆ G.carrier from fun x hx => (TARSKI.def1 a x).mp hx ▸ ha) = G

/-- Mizar `GR_CY_1` registration: `(1).G` is cyclic. -/
theorem trivialSubgroup_isCyclic {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    isCyclic (GROUP_2.isSubgroup_isGroup hG (GROUP_2.trivialSubgroup_isSubgroup hG)) := by
  have h1 := GROUP_2.trivialSubgroup_isSubgroup hG
  have h1G := GROUP_2.isSubgroup_isGroup hG h1
  have hmem : GROUP_1.oneG G ∈ (GROUP_2.trivialSubgroup hG).carrier := GROUP_2.th46 hG h1
  refine ⟨GROUP_1.oneG G, hmem, ?_⟩
  refine GROUP_2.th59 (GROUP_4.gr_isSubgroup h1G _) (GROUP_2.th54 h1G) ?_
  apply eq_of_sub (GROUP_4.gr_isSubgroup h1G _).2.2.1
  intro x hx
  rw [GROUP_2.trivialSubgroup_carrier] at hx
  exact GROUP_4.gr_contains h1G _ x hx

/-- Mizar `GR_CY_1:17`: `G` is cyclic ↔ `∃ a ∈ G, ∀ b ∈ G, ∃ j : Integer, b = a |^ j`. -/
theorem th17 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    isCyclic hG ↔ ∃ a, a ∈ G.carrier ∧ ∀ b, b ∈ G.carrier → ∃ j, INT_1.isInteger j ∧ b = GROUP_1.pow G a j := by
  constructor
  · rintro ⟨a, ha, hgr⟩
    refine ⟨a, ha, fun b hb => ?_⟩
    have hb' : b ∈ (GROUP_4.gr hG (show TARSKI.singleton a ⊆ G.carrier from fun x hx => (TARSKI.def1 a x).mp hx ▸ ha)).carrier := hgr.symm ▸ hb
    exact (th5 hG ha).mp hb'
  · rintro ⟨a, ha, hall⟩
    refine ⟨a, ha, GROUP_2.th59 (GROUP_4.gr_isSubgroup hG _) (GROUP_2.th54 hG) ?_⟩
    apply eq_of_sub (GROUP_4.gr_isSubgroup hG _).2.2.1
    intro b hb
    exact (th5 hG ha).mpr (hall b hb)

/-- Mizar `GR_CY_1:18`: for finite `G`, `G` cyclic ↔ `∃ a ∈ G, ∀ b ∈ G, ∃ n : Nat, b = a |^ n`. -/
theorem th18 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hfin : FINSET_1.isFinite G.carrier) :
    isCyclic hG ↔ ∃ a, a ∈ G.carrier ∧ ∀ b, b ∈ G.carrier → ∃ n, ORDINAL1.isNatural n ∧ b = GROUP_1.pow G a n := by
  rw [th17 hG]
  constructor
  · rintro ⟨a, ha, hall⟩
    have hnot0 := th6 hG hfin ha
    have hord_spec := GROUP_1.ord_spec_not0 hnot0
    have hord_nat := GROUP_1.ord_isNatural G a
    have hordZ := INT_1.natural_isInteger hord_nat
    have hord_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) (GROUP_1.ord G a) :=
      ⟨NAT_1.th2 hord_nat, fun h => hord_spec.1 h.symm⟩
    refine ⟨a, ha, fun b hb => ?_⟩
    rcases hall b hb with ⟨j, hj, rfl⟩
    let r := INT_1.intMod j (GROUP_1.ord G a)
    let q := INT_1.intDiv j (GROUP_1.ord G a)
    have hr_nat : ORDINAL1.isNatural r :=
      nonneg_int_isNatural (INT_1.intMod_isInteger hj hordZ) (INT_1.th57 hj hordZ hord_pos.1)
    have hrZ := INT_1.natural_isInteger hr_nat
    have hqZ := INT_1.intDiv_isInteger j (GROUP_1.ord G a)
    refine ⟨r, hr_nat, ?_⟩
    rw [INT_1.th59 hj hordZ hord_spec.1,
        pow_add_int hG ha (INT_1.mul_isInteger hqZ hordZ) hrZ,
        XCMPLX_0.mul_comm (int_isComplex hqZ) (int_isComplex hordZ),
        GROUP_1.th34 hG ha hordZ hqZ, hord_spec.2.1, GROUP_1.th30 hG hqZ,
        one_mul hG (elem_mem hG.1 (GROUP_1.pow_isElement hG.1 ha hrZ))]
  · rintro ⟨a, ha, hall⟩
    exact ⟨a, ha, fun b hb => by
      rcases hall b hb with ⟨n, hn, rfl⟩
      exact ⟨n, INT_1.natural_isInteger hn, rfl⟩⟩

/-- Mizar `GR_CY_1:19`: for finite `G`, `G` cyclic ↔ `∃ a ∈ G, ord a = card G`. -/
theorem th19 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hfin : FINSET_1.isFinite G.carrier) :
    isCyclic hG ↔ ∃ a, a ∈ G.carrier ∧ GROUP_1.ord G a = CARD_1.card G.carrier := by
  constructor
  · rintro ⟨a, ha, hgr⟩
    refine ⟨a, ha, ?_⟩
    rw [th7 hG hfin ha, hgr]
  · rintro ⟨a, ha, hord⟩
    refine ⟨a, ha, GROUP_2.th59 (GROUP_4.gr_isSubgroup hG _) (GROUP_2.th54 hG) ?_⟩
    exact eq_of_sub_of_finite_card_eq hfin (GROUP_4.gr_isSubgroup hG _).2.2.1
      ((th7 hG hfin ha).symm.trans hord)

/-- Mizar `GR_CY_1:20`: every subgroup of a finite cyclic group is cyclic. -/
theorem th20 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hfin : FINSET_1.isFinite G.carrier) (hH : GROUP_2.isSubgroup H G)
    (hcyc : isCyclic hG) :
    isCyclic (GROUP_2.isSubgroup_isGroup hG hH) := by
  have hHG := GROUP_2.isSubgroup_isGroup hG hH
  have hHfin : FINSET_1.isFinite H.carrier := FINSET_1.th1 hH.2.2.1 hfin
  rcases (th18 hG hfin).mp hcyc with ⟨a, ha, hall⟩
  by_cases htriv : H = GROUP_2.trivialSubgroup hG
  · subst htriv; exact trivialSubgroup_isCyclic hG
  · -- Pick smallest positive n with a |^ n ∈ H
    have hex_pos : ∃ n, ORDINAL1.isNatural n ∧ n ≠ ∅ ∧ GROUP_1.pow G a n ∈ H.carrier := by
      have hne1 : ∃ b, b ∈ H.carrier ∧ b ≠ GROUP_1.oneG G := by
        refine Classical.byContradiction fun hno => htriv ?_
        refine GROUP_2.th59 hH (GROUP_2.trivialSubgroup_isSubgroup hG) ?_
        apply eq_of_sub
        · intro x hx
          rw [GROUP_2.trivialSubgroup_carrier]
          exact (TARSKI.def1 _ x).mpr (Classical.byContradiction fun hne => hno ⟨x, hx, hne⟩)
        · exact (GROUP_2.th65 hG hH).2.2.1
      rcases hne1 with ⟨b, hbH, hbne⟩
      rcases hall b (hH.2.2.1 b hbH) with ⟨n, hn, rfl⟩
      refine ⟨n, hn, fun hn0 => hbne (by rw [hn0, pow_zero_eq hG.1 ha]), hbH⟩
    obtain ⟨m, hm_nat, ⟨hm_ne, hm_in⟩, hm_min⟩ :=
      NAT_1.sch_Min (fun n => n ≠ ∅ ∧ GROUP_1.pow G a n ∈ H.carrier) hex_pos
    have hm_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) m := ⟨NAT_1.th2 hm_nat, fun h => hm_ne h.symm⟩
    have hmZ := INT_1.natural_isInteger hm_nat
    refine (th17 hHG).mpr ⟨GROUP_1.pow G a m, hm_in, fun b hbH => ?_⟩
    rcases hall b (hH.2.2.1 b hbH) with ⟨k, hk_nat, rfl⟩
    have hkZ := INT_1.natural_isInteger hk_nat
    let r := INT_1.intMod k m
    let q := INT_1.intDiv k m
    have hr_ge := INT_1.th57 hkZ hmZ hm_pos.1
    have hr_lt := INT_1.th58 hkZ hmZ hm_pos
    have hr_nat := nonneg_int_isNatural (INT_1.intMod_isInteger hkZ hmZ) hr_ge
    have hrZ := INT_1.natural_isInteger hr_nat
    have hqZ := INT_1.intDiv_isInteger k m
    have hdiv : k = XCMPLX_0.add (XCMPLX_0.mul q m) r := INT_1.th59 hkZ hmZ hm_ne
    have har_in : GROUP_1.pow G a r ∈ H.carrier := by
      have h1 : GROUP_1.pow G a k = ALGSTR_0.mul G (GROUP_1.pow G (GROUP_1.pow G a m) q) (GROUP_1.pow G a r) := by
        rw [hdiv, pow_add_int hG ha (INT_1.mul_isInteger hqZ hmZ) hrZ,
            XCMPLX_0.mul_comm (int_isComplex hqZ) (int_isComplex hmZ),
            GROUP_1.th34 hG ha hmZ hqZ]
      have hqm_in : GROUP_1.pow G (GROUP_1.pow G a m) q ∈ H.carrier :=
        GROUP_4.th4 hG hH hm_in hqZ
      have hqmG := hH.2.2.1 _ hqm_in
      have harG := elem_mem hG.1 (GROUP_1.pow_isElement hG.1 ha hrZ)
      have h2 : GROUP_1.pow G a r = ALGSTR_0.mul G (GROUP_1.invG G (GROUP_1.pow G (GROUP_1.pow G a m) q)) (GROUP_1.pow G a k) := by
        rw [h1, ← mul_assoc hG (inv_mem hG.1 _) hqmG harG,
            (GROUP_1.invG_spec hG (mem_elem hqmG)).2, one_mul hG harG]
      rw [h2]
      exact GROUP_2.th50 hG.1 hH (GROUP_2.th51 hG hH hqm_in) hbH
    have hr0 : r = ∅ := by
      refine Classical.byContradiction fun hne => ?_
      have hle := hm_min r hr_nat ⟨hne, har_in⟩
      exact hr_lt.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hr_nat))
        (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hm_nat)) hr_lt.1 hle)
    refine ⟨q, hqZ, ?_⟩
    rw [hdiv, hr0, add_zero_c (XCMPLX_0.mul_isComplex (int_isComplex hqZ) (int_isComplex hmZ)),
        XCMPLX_0.mul_comm (int_isComplex hqZ) (int_isComplex hmZ),
        GROUP_1.th34 hG ha hmZ hqZ, GROUP_4.th2 hG hH hm_in hqZ]

/-- Mizar `GR_CY_1:21`: every finite group of prime order is cyclic. -/
theorem th21 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hfin : FINSET_1.isFinite G.carrier) (hprime : INT_2.isPrime (CARD_1.card G.carrier)) :
    isCyclic hG := by
  obtain ⟨a, ha, hane⟩ := th11 hG hfin hprime.1
  refine ⟨a, ha, ?_⟩
  rcases th12 hG hfin hprime (GROUP_4.gr_isSubgroup hG (fun x hx => (TARSKI.def1 a x).mp hx ▸ ha)) with htriv | hfull
  · have haIn : a ∈ (GROUP_4.gr hG (show TARSKI.singleton a ⊆ G.carrier from fun x hx => (TARSKI.def1 a x).mp hx ▸ ha)).carrier :=
      GROUP_4.gr_contains hG _ a ((TARSKI.def1 a a).mpr rfl)
    rw [htriv, GROUP_2.trivialSubgroup_carrier] at haIn
    exact absurd ((TARSKI.def1 _ a).mp haIn) hane
  · exact hfull

/-- Mizar `GR_CY_1:22`: `INT.Group(n)` has a generator `g` such that `∀ b ∈ INT.Group(n), ∃ j : Integer, b = g |^ j`. -/
theorem th22 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅) :
    ∃ g, g ∈ (INTGroupN hn hn0).carrier ∧
      ∀ b, b ∈ (INTGroupN hn hn0).carrier → ∃ j, INT_1.isInteger j ∧ b = GROUP_1.pow (INTGroupN hn hn0) g j := by
  have hG := (INTGroupN_isGroup hn hn0).1
  have hnpos : XXREAL_0.lt (∅ : TarskiSet.{u}) n := ⟨NAT_1.th2 hn, fun h => hn0 h.symm⟩
  have h0n : (∅ : TarskiSet.{u}) ∈ n := (mem_nat_iff_lt hn).mpr ⟨ORDINAL1.empty_isNatural, hnpos⟩
  by_cases hn1 : n = FUNCT_3.one
  · refine ⟨∅, h0n, fun b hb => ?_⟩
    have ⟨hbN, hblt⟩ := (mem_nat_iff_lt hn).mp hb
    rw [hn1] at hblt
    have hb0 : b = ∅ := NAT_1.th14 hbN hblt
    exact ⟨∅, INT_1.natural_isInteger ORDINAL1.empty_isNatural, by rw [hb0, pow_zero_eq hG.1 h0n, th14 hn hn0]⟩
  · have h1lt : XXREAL_0.lt FUNCT_3.one n := by
      have h1le : XXREAL_0.le FUNCT_3.one n := by
        obtain ⟨k, hk, hnk⟩ := (NAT_1.th6 hn).resolve_left hn0
        have h := (XREAL_1.th6 (XREAL_0.natural_isReal ORDINAL1.empty_isNatural)
          (XREAL_0.natural_isReal hk) (XREAL_0.natural_isReal one_isNatural)).mp (NAT_1.th2 hk)
        rwa [zero_add_c (nat_isComplex one_isNatural), ← hnk] at h
      exact ⟨h1le, fun h => hn1 h.symm⟩
    have h1n : FUNCT_3.one ∈ n := (mem_nat_iff_lt hn).mpr ⟨one_isNatural, h1lt⟩
    have hpow : ∀ k, ORDINAL1.isNatural k → XXREAL_0.lt k n → GROUP_1.pow (INTGroupN hn hn0) FUNCT_3.one k = k := by
      intro k hk
      refine NAT_1.sch_NatInd (fun m => XXREAL_0.lt m n → GROUP_1.pow (INTGroupN hn hn0) FUNCT_3.one m = m) ?_ ?_ k hk
      · intro _; rw [pow_zero_eq hG.1 h1n, th14 hn hn0]
      · intro m hm ih hm1lt
        have hmlt : XXREAL_0.lt m n := by
          have h1 := XXREAL_0.th2 (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hm))
            (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (NAT_1.add_isNatural hm one_isNatural)))
            (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hn)) (NAT_1.th11 hm one_isNatural) hm1lt.1
          refine ⟨h1, fun heq => ?_⟩
          have h2 : XXREAL_0.le (XCMPLX_0.add m FUNCT_3.one) m := heq ▸ hm1lt.1
          have h3 := (XREAL_1.th6 (XREAL_0.natural_isReal one_isNatural)
            (XREAL_0.natural_isReal ORDINAL1.empty_isNatural) (XREAL_0.natural_isReal hm)).mpr
            (by rw [XCMPLX_0.add_comm (nat_isComplex one_isNatural) (nat_isComplex hm),
                    XCMPLX_0.add_comm (nat_isComplex ORDINAL1.empty_isNatural) (nat_isComplex hm),
                    add_zero_c (nat_isComplex hm)]; exact h2)
          have h10 : FUNCT_3.one = ∅ := XXREAL_0.th1 (XREAL_0.real_isExtReal (XREAL_0.natural_isReal one_isNatural))
            (XREAL_0.real_isExtReal (XREAL_0.natural_isReal ORDINAL1.empty_isNatural)) h3 (NAT_1.th2 one_isNatural)
          exact (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp
            (by have h01 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})).mpr rfl; rw [h10] at h01; exact h01)
        rw [pow_add_int hG h1n (INT_1.natural_isInteger hm) (INT_1.natural_isInteger one_isNatural),
            ih hmlt, pow_one_eq hG h1n]
        have hmmem : m ∈ n := (mem_nat_iff_lt hn).mpr ⟨hm, hmlt⟩
        change BINOP_1.apply2 (addintN hn hn0) m FUNCT_3.one = XCMPLX_0.add m FUNCT_3.one
        rw [addintN_apply hn hn0 hmmem h1n, intMod_of_lt hn (NAT_1.add_isNatural hm one_isNatural) hm1lt]
    refine ⟨FUNCT_3.one, h1n, fun b hb => ?_⟩
    have ⟨hbN, hblt⟩ := (mem_nat_iff_lt hn).mp hb
    exact ⟨b, INT_1.natural_isInteger hbN, (hpow b hbN hblt).symm⟩

/-- Mizar `GR_CY_1` registration: every cyclic group is commutative. -/
theorem cyclic_isCommutative {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hcyc : isCyclic hG) : GROUP_1.isCommutative G := by
  rcases (th17 hG).mp hcyc with ⟨g, hg, hall⟩
  intro x y hx hy
  rcases hall x (elem_mem hG.1 hx) with ⟨i, hi, rfl⟩
  rcases hall y (elem_mem hG.1 hy) with ⟨j, hj, rfl⟩
  rw [← pow_add_int hG hg hi hj, XCMPLX_0.add_comm (int_isComplex hi) (int_isComplex hj),
      pow_add_int hG hg hj hi]

/-- Mizar `GR_CY_1:23`: `INT.Group = gr {@'1}`. -/
theorem th23 :
    INTGroup.{u} = GROUP_4.gr INTGroup_isGroup.{u}
      (fun x hx => (TARSKI.def1 FUNCT_3.one x).mp hx ▸
        ((INT_1.def2 _).mp (INT_1.natural_isInteger one_isNatural))) := by
  have h1Z : FUNCT_3.one ∈ NUMBERS.INT := (INT_1.def2 _).mp (INT_1.natural_isInteger one_isNatural)
  refine (GROUP_2.th59 (GROUP_4.gr_isSubgroup INTGroup_isGroup _) (GROUP_2.th54 INTGroup_isGroup) ?_).symm
  apply eq_of_sub (GROUP_4.gr_isSubgroup INTGroup_isGroup _).2.2.1
  intro x hx
  exact (th5 INTGroup_isGroup h1Z).mpr ⟨x, (INT_1.def2 x).mpr hx, th16 ((INT_1.def2 x).mpr hx)⟩

/-- Mizar `GR_CY_1` registration: `INT.Group` is cyclic. -/
theorem INTGroup_isCyclic : isCyclic INTGroup_isGroup.{u} :=
  ⟨FUNCT_3.one, (INT_1.def2 _).mp (INT_1.natural_isInteger one_isNatural), th23.symm⟩

/-- Mizar `GR_CY_1` registration: `INT.Group(n)` is cyclic. -/
theorem INTGroupN_isCyclic {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hn0 : n ≠ ∅) :
    isCyclic (INTGroupN_isGroup hn hn0).1 :=
  (th17 (INTGroupN_isGroup hn hn0).1).mpr (th22 hn hn0)

end GR_CY_1
