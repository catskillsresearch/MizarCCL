module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_1
public import MizarCCL.COMPLEX1
public import MizarCCL.ABSVALUE
public import MizarCCL.NAT_1
public import MizarCCL.NUMBERS
public import MizarCCL.INT_1
public import MizarCCL.CARD_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3
public import MizarCCL.BINOP_1
public import MizarCCL.SETWISEO
public import MizarCCL.FINSOP_1
public import MizarCCL.ORDERS_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.LATTICES
public import MizarCCL.GROUP_1
public import MizarCCL.GROUP_2
public import MizarCCL.GROUP_3

/-!
# Mizar `GROUP_4` — Lattice of Subgroups of a Group

Translates Mizar MML `GROUP_4` (Wojciech A. Trybulec, 1990):
- Schemes: `sch_MeetSbgEx`, `sch_SubgrSep`.
- Definitions (12): `intCoerce` (`@i`, Def1), `Product` (Def2), `powSeq` (`F |^ I`, Def3),
  `gr` (Def4), `isGenerating` (Def5), `isMaximal` (Def6), `Phi` (Frattini subgroup, Def7),
  `subProd` (`H1 * H2`, Def8), `subJoin` (`H1 "\/" H2`, Def9), `SubJoin` (Def10),
  `SubMeet` (Def11), `lattice` (Def12).
- Registrations (1): `lattice_isBounded`.
- All 73 theorems: `th1`–`th73`.
-/

@[expose] public section

namespace GROUP_4

universe u

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro x
    rw [ORDINAL1.succ_def, XBOOLE_0.def3]
    constructor
    · intro hx; exact Or.inr hx
    · rintro (h0 | hx)
      · exact False.elim ((XBOOLE_0.empty_iff x).mp h0)
      · exact hx
  rw [h1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem rng_singletonSeq (x : TarskiSet.{u}) :
    RELAT_1.rng (FINSEQ_1.singletonSeq x) = TARSKI.singleton x :=
  ((FINSEQ_1.th38 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).2

private theorem rng_pairSeq (a b : TarskiSet.{u}) :
    RELAT_1.rng (FINSEQ_1.pairSeq a b) = TARSKI.upair a b := by
  change RELAT_1.rng (FINSEQ_1.concat (FINSEQ_1.singletonSeq a) (FINSEQ_1.singletonSeq b)) = _
  rw [FINSEQ_1.th31 (FINSEQ_1.singletonSeq_isFinSequence a) (FINSEQ_1.singletonSeq_isFinSequence b),
      rng_singletonSeq, rng_singletonSeq]
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.def3, TARSKI.def1, TARSKI.def1, TARSKI.def2]

private theorem mem_rng_of_mem_dom {f k : TarskiSet.{u}} (hf : FUNCT_1.isFunctionLike f)
    (hk : k ∈ RELAT_1.dom f) : FUNCT_1.apply f k ∈ RELAT_1.rng f :=
  (FUNCT_1.def3 hf).mpr ⟨k, hk, rfl⟩

private theorem rng_empty : RELAT_1.rng (∅ : TarskiSet.{u}) = ∅ := RELAT_1.th38.2

private theorem len_singletonSeq (x : TarskiSet.{u}) :
    FINSEQ_1.len (FINSEQ_1.singletonSeq x) = FUNCT_3.one :=
  ((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).1

private theorem len_pairSeq (a b : TarskiSet.{u}) :
    FINSEQ_1.len (FINSEQ_1.pairSeq a b) = CARD_1.num2 :=
  ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence a b)).mp rfl).1

private theorem dom_eq_seg {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    RELAT_1.dom p = FINSEQ_1.Seg (FINSEQ_1.len p) :=
  (FINSEQ_1.def3 hp).symm

private theorem seg_mem_isNatural {n k : TarskiSet.{u}} (hk : k ∈ FINSEQ_1.Seg n) :
    ORDINAL1.isNatural k :=
  (ORDINAL1.def12 k).mpr (FINSEQ_1.seg_subset_NAT n k hk)

private theorem nat_sub_isNatural {m k : TarskiSet.{u}}
    (hm : ORDINAL1.isNatural m) (hk : ORDINAL1.isNatural k) (hle : XXREAL_0.le k m) :
    ORDINAL1.isNatural (XCMPLX_0.sub m k) :=
  (ORDINAL1.def12 _).mpr (NAT_1.th21 hk hm hle)

private theorem add_zero_c {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x) :
    XCMPLX_0.add x (∅ : TarskiSet.{u}) = x := by
  have h1 := XCMPLX_1.th29 hx hx hx
  rw [XCMPLX_1.th14 hx, ← XCMPLX_1.th26 hx hx,
      XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal ORDINAL1.empty_isNatural)) hx] at h1
  exact h1.symm

private theorem sub_add_cancel_c {a b : TarskiSet.{u}}
    (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    XCMPLX_0.add (XCMPLX_0.sub a b) b = a := by
  rw [← XCMPLX_1.th29 ha hb hb, ← XCMPLX_1.th26 ha hb]

private theorem eq_of_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  TARSKI.extensionality (fun x => ⟨h1 x, h2 x⟩)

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

private theorem inv_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) (a : TarskiSet.{u}) :
    GROUP_1.invG G a ∈ G.carrier :=
  elem_mem hne (GROUP_1.invG_isElement G a)

private theorem mul_assoc {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b c : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hc : c ∈ G.carrier) :
    ALGSTR_0.mul G (ALGSTR_0.mul G a b) c = ALGSTR_0.mul G a (ALGSTR_0.mul G b c) :=
  hG.2.2 a b c (mem_elem ha) (mem_elem hb) (mem_elem hc)

private theorem mul_one {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    ALGSTR_0.mul G a (GROUP_1.oneG G) = a :=
  (GROUP_1.oneG_spec (GROUP_1.isGroupLike_isUnital hG.2.1) (mem_elem ha)).1

private theorem one_mul {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    ALGSTR_0.mul G (GROUP_1.oneG G) a = a :=
  (GROUP_1.oneG_spec (GROUP_1.isGroupLike_isUnital hG.2.1) (mem_elem ha)).2

private theorem mul_inv {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    ALGSTR_0.mul G a (GROUP_1.invG G a) = GROUP_1.oneG G :=
  (GROUP_1.invG_spec hG (mem_elem ha)).1

private theorem inv_mul {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    ALGSTR_0.mul G (GROUP_1.invG G a) a = GROUP_1.oneG G :=
  (GROUP_1.invG_spec hG (mem_elem ha)).2

private theorem inv_inv {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    GROUP_1.invG G (GROUP_1.invG G a) = a :=
  GROUP_1.invG_involutive hG (mem_elem ha)

private theorem inv_one {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_1.invG G (GROUP_1.oneG G) = GROUP_1.oneG G :=
  GROUP_1.th8 hG

private theorem inv_mul_rev {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    GROUP_1.invG G (ALGSTR_0.mul G a b) = ALGSTR_0.mul G (GROUP_1.invG G b) (GROUP_1.invG G a) :=
  GROUP_1.th16 hG (mem_elem ha) (mem_elem hb)

private theorem cabs_isNatural {i : TarskiSet.{u}} (hi : INT_1.isInteger i) :
    ORDINAL1.isNatural (COMPLEX1.cabs i) := by
  rcases INT_1.th2 hi with ⟨k, hk, h | h⟩
  · have hkn := (ORDINAL1.def12 k).mpr hk
    rw [h, ABSVALUE.def1 (XREAL_0.natural_isReal hkn), ite_eq_left (NAT_1.th2 hkn)]
    exact hkn
  · have hkn := (ORDINAL1.def12 k).mpr hk
    have hkr := XREAL_0.natural_isReal hkn
    have hcab : COMPLEX1.cabs (XCMPLX_0.neg k) = COMPLEX1.cabs k := COMPLEX1.th52 (XREAL_0.real_isComplex hkr)
    rw [h, hcab, ABSVALUE.def1 hkr, ite_eq_left (NAT_1.th2 hkn)]
    exact hkn

private theorem multF_isHavingAUnity {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    SETWISEO.isHavingAUnity G.multF G.carrier := by
  refine ⟨GROUP_1.oneG G, mem_elem (one_mem hG.1),
    fun x hx => one_mul hG (elem_mem hG.1 hx),
    fun x hx => mul_one hG (elem_mem hG.1 hx)⟩

private theorem multF_unity_eq {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    SETWISEO.unity G.multF G.carrier = GROUP_1.oneG G := by
  have hu := multF_isHavingAUnity hG
  have hspec := SETWISEO.unity_spec hu
  have humem : SETWISEO.unity G.multF G.carrier ∈ G.carrier :=
    elem_mem hG.1 (SETWISEO.unity_isElement hu)
  have h2 : ALGSTR_0.mul G (SETWISEO.unity G.multF G.carrier) (GROUP_1.oneG G) = GROUP_1.oneG G :=
    hspec.1 (GROUP_1.oneG G) (mem_elem (one_mem hG.1))
  rw [mul_one hG humem] at h2
  exact h2

private theorem multF_isAssociative {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    BINOP_1.isAssociative G.multF G.carrier := fun _a _b _c ha hb hc =>
  (mul_assoc hG (elem_mem hG.1 ha) (elem_mem hG.1 hb) (elem_mem hG.1 hc)).symm

private theorem multF_isCommutative {G : ALGSTR_0.MultMagma.{u}} (hcomm : GROUP_1.isCommutative G) :
    BINOP_1.isCommutative G.multF G.carrier := fun a b ha hb =>
  hcomm a b ha hb

private theorem empty_of_len_zero {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p)
    (hlen : FINSEQ_1.len p = ∅) : p = ∅ :=
  RELAT_1.th41 hp.1.1 (Or.inl ((dom_eq_seg hp).trans (hlen ▸ FINSEQ_1.seg_zero)))

/-! ## Schemes: `sch_MeetSbgEx` and `sch_SubgrSep` -/

/-- Mizar `GROUP_4:sch 1` (`MeetSbgEx`): intersection of a nonempty family of subgroups is a subgroup. -/
theorem sch_MeetSbgEx {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (P : ALGSTR_0.MultMagma.{u} → Prop)
    (hex : ∃ H, GROUP_2.isSubgroup H G ∧ P H) :
    ∃ H, GROUP_2.isSubgroup H G ∧
      H.carrier = SETFAM_1.meet (Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool G.carrier)
        (fun A => ∃ K, GROUP_2.isSubgroup K G ∧ A = K.carrier ∧ P K))) := by
  let X := Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool G.carrier)
    (fun A => ∃ K, GROUP_2.isSubgroup K G ∧ A = K.carrier ∧ P K))
  have hX : ∀ A, A ∈ X ↔ A ∈ ZFMISC_1.bool G.carrier ∧ ∃ K, GROUP_2.isSubgroup K G ∧ A = K.carrier ∧ P K :=
    Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.bool G.carrier)
      (fun A => ∃ K, GROUP_2.isSubgroup K G ∧ A = K.carrier ∧ P K))
  rcases hex with ⟨H0, hH0, hPH0⟩
  have hH0X : H0.carrier ∈ X := (hX H0.carrier).mpr ⟨(ZFMISC_1.def1 _ _).mpr hH0.2.2.1, H0, hH0, rfl, hPH0⟩
  have hXne : X ≠ ∅ := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ hH0X)
  have hMsub : SETFAM_1.meet X ⊆ G.carrier := fun x hx =>
    hH0.2.2.1 x ((SETFAM_1.def1 hXne).mp hx H0.carrier hH0X)
  have h1M : GROUP_1.oneG G ∈ SETFAM_1.meet X :=
    (SETFAM_1.def1 hXne).mpr fun A hAX => by
      rcases ((hX A).mp hAX).2 with ⟨K, hK, rfl, _⟩
      exact GROUP_2.th46 hG hK
  have hMne : SETFAM_1.meet X ≠ ∅ := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ h1M)
  have hMmul : ∀ a b, a ∈ SETFAM_1.meet X → b ∈ SETFAM_1.meet X → ALGSTR_0.mul G a b ∈ SETFAM_1.meet X := by
    intro a b ha hb
    refine (SETFAM_1.def1 hXne).mpr fun A hAX => ?_
    rcases ((hX A).mp hAX).2 with ⟨K, hK, rfl, _⟩
    exact GROUP_2.th50 hG.1 hK ((SETFAM_1.def1 hXne).mp ha K.carrier hAX)
      ((SETFAM_1.def1 hXne).mp hb K.carrier hAX)
  have hMinv : ∀ a, a ∈ SETFAM_1.meet X → GROUP_1.invG G a ∈ SETFAM_1.meet X := by
    intro a ha
    refine (SETFAM_1.def1 hXne).mpr fun A hAX => ?_
    rcases ((hX A).mp hAX).2 with ⟨K, hK, rfl, _⟩
    exact GROUP_2.th51 hG hK ((SETFAM_1.def1 hXne).mp ha K.carrier hAX)
  exact ⟨GROUP_2.mkSubgroup hG hMsub hMne hMmul hMinv,
    GROUP_2.mkSubgroup_isSubgroup hG hMsub hMne hMmul hMinv, rfl⟩

/-- Mizar `GROUP_4:sch 2` (`SubgrSep`): separation of subgroups in `Subgroups G`. -/
theorem sch_SubgrSep {G : ALGSTR_0.MultMagma.{u}}
    (P : ALGSTR_0.MultMagma.{u} → Prop) :
    ∃ X, X ⊆ GROUP_3.Subgroups G ∧
      ∀ H, GROUP_2.isSubgroup H G → (GROUP_3.encodeSubgroup H ∈ X ↔ P H) := by
  obtain ⟨X, hX⟩ := XBOOLE_0.sch_separation (GROUP_3.Subgroups G)
    (fun x => ∃ H, GROUP_2.isSubgroup H G ∧ x = GROUP_3.encodeSubgroup H ∧ P H)
  refine ⟨X, fun x hx => ((hX x).mp hx).1, fun H hH => ?_⟩
  rw [hX]
  constructor
  · rintro ⟨_, K, _, heq, hPK⟩
    have := GROUP_3.encodeSubgroup_inj heq
    subst this; exact hPK
  · intro hPH
    exact ⟨(GROUP_3.mem_Subgroups_iff).mpr ⟨H, hH, rfl⟩, H, hH, rfl, hPH⟩

/-! ## Powers in Subgroups (`Def1`, `Th1`–`Th4`) -/

/-- Mizar `GROUP_4:def 1`: `@i` (integer coercion, identity on `TarskiSet`). -/
def intCoerce (i : TarskiSet.{u}) : TarskiSet.{u} := i

/-- Mizar `GROUP_4:1`: `a = h → a |^ n = h |^ n` for subgroup `H` of `G`. -/
theorem th1 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_2.isSubgroup H G)
    {a n : TarskiSet.{u}} (ha : a ∈ H.carrier) (hn : ORDINAL1.isNatural n) :
    BINOP_1.apply2 (GROUP_1.power G) a n = BINOP_1.apply2 (GROUP_1.power H) a n := by
  have hHaG : a ∈ G.carrier := hH.2.2.1 a ha
  refine NAT_1.sch_NatInd (fun k => BINOP_1.apply2 (GROUP_1.power G) a k =
      BINOP_1.apply2 (GROUP_1.power H) a k) ?_ ?_ n hn
  · rw [GROUP_1.power_zero hG.1 hHaG, GROUP_1.power_zero hH.1 ha, GROUP_2.th44 hG hH]
  · intro k hk ih
    have hpkH : BINOP_1.apply2 (GROUP_1.power H) a k ∈ H.carrier :=
      elem_mem hH.1 (GROUP_1.power_isElement hH.1 ha hk)
    rw [GROUP_1.power_succ hG.1 hHaG hk, GROUP_1.power_succ hH.1 ha hk, ih]
    exact (GROUP_2.th43 hG.1 hH hpkH ha).symm

/-- Mizar `GROUP_4:2`: `a = h → a |^ i = h |^ i` for integer `i`. -/
theorem th2 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_2.isSubgroup H G)
    {a i : TarskiSet.{u}} (ha : a ∈ H.carrier) (hi : INT_1.isInteger i) :
    GROUP_1.pow G a i = GROUP_1.pow H a i := by
  have hcn : ORDINAL1.isNatural (COMPLEX1.cabs i) := cabs_isNatural hi
  unfold GROUP_1.pow
  split
  · exact th1 hG hH ha hcn
  · rw [th1 hG hH ha hcn]
    have hpkH : BINOP_1.apply2 (GROUP_1.power H) a (COMPLEX1.cabs i) ∈ H.carrier :=
      elem_mem hH.1 (GROUP_1.power_isElement hH.1 ha hcn)
    exact (GROUP_2.th48 hG hH hpkH).symm

/-- Mizar `GROUP_4:3`: `a ∈ H → a |^ n ∈ H`. -/
theorem th3 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_2.isSubgroup H G)
    {a n : TarskiSet.{u}} (ha : a ∈ H.carrier) (hn : ORDINAL1.isNatural n) :
    BINOP_1.apply2 (GROUP_1.power G) a n ∈ H.carrier := by
  rw [th1 hG hH ha hn]
  exact elem_mem hH.1 (GROUP_1.power_isElement hH.1 ha hn)

/-- Mizar `GROUP_4:4`: `a ∈ H → a |^ i ∈ H`. -/
theorem th4 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_2.isSubgroup H G)
    {a i : TarskiSet.{u}} (ha : a ∈ H.carrier) (hi : INT_1.isInteger i) :
    GROUP_1.pow G a i ∈ H.carrier := by
  rw [th2 hG hH ha hi]
  exact elem_mem hH.1 (GROUP_1.pow_isElement hH.1 ha hi)

/-! ## `Product F` (`Def2`, `Th5`–`Th18`) -/

/-- Mizar `GROUP_4:def 2`: `Product F = (the multF of G) "**" F`. -/
noncomputable def Product (G : ALGSTR_0.MultMagma.{u}) (F : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSOP_1.foldOp G.carrier G.multF F

theorem Product_mem {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf G.carrier F) :
    Product G F ∈ G.carrier := by
  refine FINSEQ_2.sch_IndSeqD (fun p => Product G p ∈ G.carrier) ?_ ?_ hF
  · unfold Product
    rw [FINSOP_1.th10 hG.1 G.multF_binOp (multF_isHavingAUnity hG), multF_unity_eq hG]
    exact one_mem hG.1
  · intro p x hp hx ih
    unfold Product
    rw [FINSOP_1.th4 hG.1 G.multF_binOp hp hx (Or.inl (multF_isHavingAUnity hG))]
    exact mul_mem hG.1 ih hx

/-- Mizar `GROUP_4:5`: `Product (F1 ^ F2) = Product F1 * Product F2`. -/
theorem th5 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {F1 F2 : TarskiSet.{u}} (h1 : FINSEQ_1.isFinSequenceOf G.carrier F1)
    (h2 : FINSEQ_1.isFinSequenceOf G.carrier F2) :
    Product G (FINSEQ_1.concat F1 F2) = ALGSTR_0.mul G (Product G F1) (Product G F2) :=
  FINSOP_1.th5 hG.1 G.multF_binOp h1 h2 (multF_isAssociative hG) (Or.inl (multF_isHavingAUnity hG))

/-- Mizar `GROUP_4:6`: `Product (F ^ <*a*>) = Product F * a`. -/
theorem th6 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {F a : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf G.carrier F) (ha : a ∈ G.carrier) :
    Product G (FINSEQ_1.concat F (FINSEQ_1.singletonSeq a)) = ALGSTR_0.mul G (Product G F) a :=
  FINSOP_1.th4 hG.1 G.multF_binOp hF ha (Or.inl (multF_isHavingAUnity hG))

/-- Mizar `GROUP_4:7`: `Product (<*a*> ^ F) = a * Product F`. -/
theorem th7 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {F a : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf G.carrier F) (ha : a ∈ G.carrier) :
    Product G (FINSEQ_1.concat (FINSEQ_1.singletonSeq a) F) = ALGSTR_0.mul G a (Product G F) :=
  FINSOP_1.th6 hG.1 G.multF_binOp hF ha (multF_isAssociative hG) (Or.inl (multF_isHavingAUnity hG))

/-- Mizar `GROUP_4:8`: `Product (<*> G) = 1_G`. -/
theorem th8 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    Product G (∅ : TarskiSet.{u}) = GROUP_1.oneG G := by
  unfold Product
  rw [FINSOP_1.th10 hG.1 G.multF_binOp (multF_isHavingAUnity hG), multF_unity_eq hG]

/-- Mizar `GROUP_4:9`: `Product <*a*> = a`. -/
theorem th9 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) {a : TarskiSet.{u}}
    (ha : a ∈ G.carrier) :
    Product G (FINSEQ_1.singletonSeq a) = a :=
  FINSOP_1.th11 hne G.multF_binOp ha

/-- Mizar `GROUP_4:10`: `Product <*a, b*> = a * b`. -/
theorem th10 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) {a b : TarskiSet.{u}}
    (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    Product G (FINSEQ_1.pairSeq a b) = ALGSTR_0.mul G a b :=
  FINSOP_1.th12 hne G.multF_binOp ha hb

/-- Mizar `GROUP_4:11`: `Product <*a, b, c*> = a * b * c ∧ Product <*a, b, c*> = a * (b * c)`. -/
theorem th11 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) {a b c : TarskiSet.{u}}
    (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hc : c ∈ G.carrier) :
    Product G (FINSEQ_1.tripleSeq a b c) = ALGSTR_0.mul G (ALGSTR_0.mul G a b) c ∧
    Product G (FINSEQ_1.tripleSeq a b c) = ALGSTR_0.mul G a (ALGSTR_0.mul G b c) := by
  have hp : FINSEQ_1.isFinSequenceOf G.carrier (FINSEQ_1.pairSeq a b) := by
    refine ⟨FINSEQ_1.pairSeq_isFinSequence a b, fun x hx => ?_⟩
    rcases (TARSKI.def2 a b x).mp (rng_pairSeq a b ▸ hx) with rfl | rfl <;> assumption
  have h1 : Product G (FINSEQ_1.tripleSeq a b c) = ALGSTR_0.mul G (ALGSTR_0.mul G a b) c := by
    change Product G (FINSEQ_1.concat (FINSEQ_1.pairSeq a b) (FINSEQ_1.singletonSeq c)) = _
    rw [th6 hG hp hc, th10 hG.1 ha hb]
  exact ⟨h1, h1.trans (mul_assoc hG ha hb hc)⟩

/-- Mizar `GROUP_4:12`: `Product (n |-> a) = a |^ n`. -/
theorem th12 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) {a n : TarskiSet.{u}}
    (ha : a ∈ G.carrier) (hn : ORDINAL1.isNatural n) :
    Product G (FINSEQ_2.constSeq n a) = BINOP_1.apply2 (GROUP_1.power G) a n := by
  refine NAT_1.sch_NatInd (fun k => Product G (FINSEQ_2.constSeq k a) =
      BINOP_1.apply2 (GROUP_1.power G) a k) ?_ ?_ n hn
  · rw [FINSEQ_2.th58, th8 hG, GROUP_1.power_zero hG.1 ha]
  · intro k hk ih
    have hck : FINSEQ_1.isFinSequenceOf G.carrier (FINSEQ_2.constSeq k a) := by
      refine ⟨FINSEQ_2.constSeq_isFinSequence hk a, fun x hx => ?_⟩
      rcases (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction (FINSEQ_1.Seg k) a).2).mp hx with ⟨w, hw, rfl⟩
      have hwdom : w ∈ FINSEQ_1.Seg k := (FUNCOP_1.th13 (FINSEQ_1.Seg k) a).1 ▸ hw
      rw [FUNCOP_1.th7 hwdom]; exact ha
    rw [FINSEQ_2.th60 hk a, th6 hG hck ha, ih, GROUP_1.power_succ hG.1 ha hk]

/-- Mizar `GROUP_4:13`: `Product (F - {1_G}) = Product F`. -/
theorem th13 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) {F : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf G.carrier F) :
    Product G (FINSEQ_3.subseqDiff F (TARSKI.singleton (GROUP_1.oneG G))) = Product G F := by
  refine FINSEQ_2.sch_IndSeqD (fun p =>
      Product G (FINSEQ_3.subseqDiff p (TARSKI.singleton (GROUP_1.oneG G))) = Product G p) ?_ ?_ hF
  · rw [FINSEQ_3.th74]
  · intro p x hp hx ih
    have hpd : FINSEQ_1.isFinSequenceOf G.carrier (FINSEQ_3.subseqDiff p (TARSKI.singleton (GROUP_1.oneG G))) :=
      ⟨FINSEQ_3.subseqDiff_isFinSequence hp.1, fun y hy => hp.2 y (FINSEQ_3.th66 hp.1 y hy)⟩
    rw [FINSEQ_3.th73 hp.1 (FINSEQ_1.singletonSeq_isFinSequence x), th6 hG hp hx]
    by_cases hx1 : x = GROUP_1.oneG G
    · subst hx1
      have hsub : RELAT_1.rng (FINSEQ_1.singletonSeq (GROUP_1.oneG G)) ⊆ TARSKI.singleton (GROUP_1.oneG G) := by
        rw [rng_singletonSeq]
      rw [(FINSEQ_3.th68 (FINSEQ_1.singletonSeq_isFinSequence _)).mpr hsub,
          (FINSEQ_1.th34 hpd.1).1, ih, mul_one hG (Product_mem hG hp)]
    · have hnot : GROUP_1.oneG G ∉ RELAT_1.rng (FINSEQ_1.singletonSeq x) := by
        rw [rng_singletonSeq]; intro hm; exact hx1 ((TARSKI.def1 x _).mp hm).symm
      rw [(FINSEQ_3.th70 (FINSEQ_1.singletonSeq_isFinSequence x)).mpr hnot, th6 hG hpd hx, ih]

/-- Helper: drop last element of a nonempty FinSequence of length `n + 1`. -/
private theorem finseq_snoc_decomp {D F n : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf D F) (hn : ORDINAL1.isNatural n)
    (hlen : FINSEQ_1.len F = XCMPLX_0.add n FUNCT_3.one) :
    ∃ p x, FINSEQ_1.isFinSequenceOf D p ∧ x ∈ D ∧ FINSEQ_1.len p = n ∧
      F = FINSEQ_1.concat p (FINSEQ_1.singletonSeq x) := by
  have h1n : XXREAL_0.le FUNCT_3.one (XCMPLX_0.add n FUNCT_3.one) := by
    have h0n : XXREAL_0.le (∅ : TarskiSet.{u}) n := NAT_1.th2 hn
    have h := (XREAL_1.th6 (XREAL_0.natural_isReal ORDINAL1.empty_isNatural)
      (XREAL_0.natural_isReal hn) (XREAL_0.natural_isReal one_isNatural)).mp h0n
    rwa [XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal ORDINAL1.empty_isNatural))
           (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural)),
         add_zero_c (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural))] at h
  have hlenne : FINSEQ_1.len F ≠ ∅ := fun h => by
    have hle : XXREAL_0.le FUNCT_3.one (∅ : TarskiSet.{u}) := (hlen.symm.trans h) ▸ h1n
    have h01 : XXREAL_0.le (∅ : TarskiSet.{u}) FUNCT_3.one := NAT_1.th2 one_isNatural
    have h10 : FUNCT_3.one = (∅ : TarskiSet.{u}) :=
      XXREAL_0.th1 (XREAL_0.real_isExtReal (XREAL_0.natural_isReal one_isNatural))
        (XREAL_0.real_isExtReal (XREAL_0.natural_isReal ORDINAL1.empty_isNatural)) hle h01
    have h0in1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})).mpr rfl
    exact (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h10 ▸ h0in1)
  obtain ⟨p, x, hp, hx, hEq⟩ := FINSEQ_2.th19 hF hlenne
  have hlenp : FINSEQ_1.len p = n := by
    have hc := FINSEQ_1.th22 hp.1 (FINSEQ_1.singletonSeq_isFinSequence x)
    rw [← hEq, hlen, len_singletonSeq x] at hc
    exact XCMPLX_1.th2 (XREAL_0.real_isComplex (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hp.1)))
      (XREAL_0.real_isComplex (XREAL_0.natural_isReal hn))
      (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural)) hc.symm
  exact ⟨p, x, hp, hx, hlenp, hEq⟩

/-- Helper: drop first element of a nonempty FinSequence of length `n + 1`. -/
private theorem finseq_cons_decomp {D F n : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequenceOf D F) (hn : ORDINAL1.isNatural n)
    (hlen : FINSEQ_1.len F = XCMPLX_0.add n FUNCT_3.one) :
    ∃ x q, x ∈ D ∧ FINSEQ_1.isFinSequenceOf D q ∧ FINSEQ_1.len q = n ∧
      F = FINSEQ_1.concat (FINSEQ_1.singletonSeq x) q ∧
      x = FUNCT_1.apply F FUNCT_3.one ∧
      ∀ k, k ∈ FINSEQ_1.Seg n → FUNCT_1.apply q k = FUNCT_1.apply F (XCMPLX_0.add k FUNCT_3.one) := by
  have h1in : FUNCT_3.one ∈ RELAT_1.dom F := by
    rw [dom_eq_seg hF.1, hlen]
    exact (FINSEQ_1.th1 one_isNatural).mpr
      ⟨XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal one_isNatural)), by
        have h := (XREAL_1.th6 (XREAL_0.natural_isReal ORDINAL1.empty_isNatural)
          (XREAL_0.natural_isReal hn) (XREAL_0.natural_isReal one_isNatural)).mp (NAT_1.th2 hn)
        rwa [XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal ORDINAL1.empty_isNatural))
               (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural)),
             add_zero_c (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural))] at h⟩
  let x := FUNCT_1.apply F FUNCT_3.one
  have hx : x ∈ D := hF.2 x (mem_rng_of_mem_dom hF.1.1.2 h1in)
  obtain ⟨q, hq, hqlen, hqapp⟩ := FINSEQ_1.sch_SeqLambda hn (fun k => FUNCT_1.apply F (XCMPLX_0.add k FUNCT_3.one))
  have hqdom : RELAT_1.dom q = FINSEQ_1.Seg n := by rw [dom_eq_seg hq, hqlen]
  have hqD : FINSEQ_1.isFinSequenceOf D q := by
    refine ⟨hq, fun y hy => ?_⟩
    rcases (FUNCT_1.def3 hq.1.2).mp hy with ⟨k, hk, rfl⟩
    have hkSeg : k ∈ FINSEQ_1.Seg n := hqdom ▸ hk
    rw [hqapp k hk]
    have hkn : ORDINAL1.isNatural k := seg_mem_isNatural hkSeg
    have hk1 : XCMPLX_0.add k FUNCT_3.one ∈ RELAT_1.dom F := by
      rw [dom_eq_seg hF.1, hlen]
      rcases (FINSEQ_1.th1 hkn).mp hkSeg with ⟨h1k, hknle⟩
      refine (FINSEQ_1.th1 (NAT_1.add_isNatural hkn one_isNatural)).mpr ⟨?_, ?_⟩
      · have h := (XREAL_1.th6 (XREAL_0.natural_isReal ORDINAL1.empty_isNatural)
          (XREAL_0.natural_isReal hkn) (XREAL_0.natural_isReal one_isNatural)).mp (NAT_1.th2 hkn)
        rwa [XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal ORDINAL1.empty_isNatural))
               (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural)),
             add_zero_c (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural))] at h
      · exact (XREAL_1.th6 (XREAL_0.natural_isReal hkn) (XREAL_0.natural_isReal hn)
          (XREAL_0.natural_isReal one_isNatural)).mp hknle
    exact hF.2 _ (mem_rng_of_mem_dom hF.1.1.2 hk1)
  have hEq : F = FINSEQ_1.concat (FINSEQ_1.singletonSeq x) q := by
    have hcs := FINSEQ_1.concat_isFinSequence (FINSEQ_1.singletonSeq_isFinSequence x) hq
    refine FUNCT_1.th2 hF.1.1 hcs.1 ?_ ?_
    · rw [dom_eq_seg hF.1, dom_eq_seg hcs, FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence x) hq,
          len_singletonSeq, hqlen, hlen,
          XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural))
            (XREAL_0.real_isComplex (XREAL_0.natural_isReal hn))]
    · intro k hk
      have hkSeg : k ∈ FINSEQ_1.Seg (XCMPLX_0.add n FUNCT_3.one) := hlen ▸ (dom_eq_seg hF.1) ▸ hk
      have hkn : ORDINAL1.isNatural k := seg_mem_isNatural hkSeg
      by_cases hk1 : k = FUNCT_3.one
      · subst hk1
        have h1s : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq x) := by
          rw [(FINSEQ_1.def8 x).1]; exact (FINSEQ_1.th1 one_isNatural).mpr
            ⟨XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal one_isNatural)), XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal one_isNatural))⟩
        rw [(FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence x) hq).2.1 _ h1s, (FINSEQ_1.def8 x).2]
      · rcases (FINSEQ_1.th1 hkn).mp hkSeg with ⟨h1k, hkn1⟩
        have h1lt : XXREAL_0.lt FUNCT_3.one k := ⟨h1k, fun h => hk1 h.symm⟩
        let m := XCMPLX_0.sub k FUNCT_3.one
        have hm : ORDINAL1.isNatural m := nat_sub_isNatural hkn one_isNatural h1k
        have hkm : k = XCMPLX_0.add FUNCT_3.one m := by
          rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural))
                (XREAL_0.real_isComplex (XREAL_0.natural_isReal hm)),
              sub_add_cancel_c (XREAL_0.real_isComplex (XREAL_0.natural_isReal hkn))
                (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural))]
        have hmne : m ≠ ∅ := fun h => hk1 (by rw [hkm, h, add_zero_c (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural))])
        have hm1 : XXREAL_0.le FUNCT_3.one m := by
          obtain ⟨j, hj, hmj⟩ := (NAT_1.th6 hm).resolve_left hmne
          have h := (XREAL_1.th6 (XREAL_0.natural_isReal ORDINAL1.empty_isNatural)
            (XREAL_0.natural_isReal hj) (XREAL_0.natural_isReal one_isNatural)).mp (NAT_1.th2 hj)
          rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal ORDINAL1.empty_isNatural))
                (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural)),
              add_zero_c (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural)), ← hmj] at h
          exact h
        have hmle : XXREAL_0.le m n := by
          have h1 : XXREAL_0.le (XCMPLX_0.add m FUNCT_3.one) (XCMPLX_0.add n FUNCT_3.one) := by
            rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal hm))
                  (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural)), ← hkm]
            exact hkn1
          exact (XREAL_1.th6 (XREAL_0.natural_isReal hm) (XREAL_0.natural_isReal hn)
            (XREAL_0.natural_isReal one_isNatural)).mpr h1
        have hmSeg : m ∈ FINSEQ_1.Seg n := (FINSEQ_1.th1 hm).mpr ⟨hm1, hmle⟩
        have hmDom : m ∈ RELAT_1.dom q := hqdom ▸ hmSeg
        have hkEq : k = XCMPLX_0.add (FINSEQ_1.len (FINSEQ_1.singletonSeq x)) m := by
          rw [len_singletonSeq]; exact hkm
        rw [hkEq, (FINSEQ_1.def7 (FINSEQ_1.singletonSeq_isFinSequence x) hq).2.2 _ hmDom,
            hqapp m hmDom, len_singletonSeq,
            XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural))
              (XREAL_0.real_isComplex (XREAL_0.natural_isReal hm))]
  exact ⟨x, q, hx, hqD, hqlen, hEq, rfl, fun k hk => hqapp k (hqdom.symm ▸ hk)⟩

/-- Mizar `GROUP_4:14`: reverse-inverse sequence gives inverse product. -/
theorem th14 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {F1 F2 : TarskiSet.{u}} (h1 : FINSEQ_1.isFinSequenceOf G.carrier F1)
    (h2 : FINSEQ_1.isFinSequenceOf G.carrier F2)
    (hlen : FINSEQ_1.len F1 = FINSEQ_1.len F2)
    (hrev : ∀ k, k ∈ RELAT_1.dom F1 →
      FUNCT_1.apply F2 (XCMPLX_0.add (XCMPLX_0.sub (FINSEQ_1.len F1) k) FUNCT_3.one) =
        GROUP_1.invG G (FUNCT_1.apply F1 k)) :
    Product G F1 = GROUP_1.invG G (Product G F2) := by
  have hP : ∀ n, ORDINAL1.isNatural n →
      ∀ F1 F2, FINSEQ_1.isFinSequenceOf G.carrier F1 → FINSEQ_1.isFinSequenceOf G.carrier F2 →
      FINSEQ_1.len F1 = n → FINSEQ_1.len F1 = FINSEQ_1.len F2 →
      (∀ k, k ∈ RELAT_1.dom F1 →
        FUNCT_1.apply F2 (XCMPLX_0.add (XCMPLX_0.sub (FINSEQ_1.len F1) k) FUNCT_3.one) =
          GROUP_1.invG G (FUNCT_1.apply F1 k)) →
      Product G F1 = GROUP_1.invG G (Product G F2) := by
    intro n hn
    refine NAT_1.sch_NatInd (fun m =>
      ∀ F1 F2, FINSEQ_1.isFinSequenceOf G.carrier F1 → FINSEQ_1.isFinSequenceOf G.carrier F2 →
      FINSEQ_1.len F1 = m → FINSEQ_1.len F1 = FINSEQ_1.len F2 →
      (∀ k, k ∈ RELAT_1.dom F1 →
        FUNCT_1.apply F2 (XCMPLX_0.add (XCMPLX_0.sub (FINSEQ_1.len F1) k) FUNCT_3.one) =
          GROUP_1.invG G (FUNCT_1.apply F1 k)) →
      Product G F1 = GROUP_1.invG G (Product G F2)) ?_ ?_ n hn
    · intro F1 F2 hF1 hF2 hl1 hl12 _
      have h1e : F1 = ∅ := empty_of_len_zero hF1.1 hl1
      have h2e : F2 = ∅ := empty_of_len_zero hF2.1 (hl12.symm.trans hl1)
      rw [h1e, h2e, th8 hG, inv_one hG]
    · intro m hm ih F1 F2 hF1 hF2 hl1 hl12 hrev'
      obtain ⟨p, a, hp, ha, hplen, hF1eq⟩ := finseq_snoc_decomp hF1 hm hl1
      obtain ⟨b, q, hb, hq, hqlen, hF2eq, hbeq, hqapp⟩ := finseq_cons_decomp hF2 hm (hl12.symm.trans hl1)
      have hb_inv : b = GROUP_1.invG G a := by
        have hdom1 : XCMPLX_0.add m FUNCT_3.one ∈ RELAT_1.dom F1 := by
          rw [dom_eq_seg hF1.1, hl1]
          exact (FINSEQ_1.th1 (NAT_1.add_isNatural hm one_isNatural)).mpr
            ⟨by
              have h := (XREAL_1.th6 (XREAL_0.natural_isReal ORDINAL1.empty_isNatural)
                (XREAL_0.natural_isReal hm) (XREAL_0.natural_isReal one_isNatural)).mp (NAT_1.th2 hm)
              rwa [XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal ORDINAL1.empty_isNatural))
                     (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural)),
                   add_zero_c (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural))] at h,
             XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (NAT_1.add_isNatural hm one_isNatural)))⟩
        have hr := hrev' (XCMPLX_0.add m FUNCT_3.one) hdom1
        rw [hl1, XCMPLX_1.th14 (XREAL_0.real_isComplex (XREAL_0.natural_isReal (NAT_1.add_isNatural hm one_isNatural))),
            XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal ORDINAL1.empty_isNatural))
              (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural)),
            add_zero_c (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural))] at hr
        have hFa : FUNCT_1.apply F1 (XCMPLX_0.add m FUNCT_3.one) = a := by
          rw [hF1eq, ← hplen]
          have h1s : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq a) := by
            rw [(FINSEQ_1.def8 a).1]
            exact (FINSEQ_1.th1 one_isNatural).mpr ⟨XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal one_isNatural)), XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal one_isNatural))⟩
          rw [(FINSEQ_1.def7 hp.1 (FINSEQ_1.singletonSeq_isFinSequence a)).2.2 _ h1s, (FINSEQ_1.def8 a).2]
        rw [hFa] at hr
        exact hbeq.trans hr
      have hih : Product G p = GROUP_1.invG G (Product G q) := by
        refine ih p q hp hq hplen (hplen.trans hqlen.symm) ?_
        intro k hk
        have hkSeg : k ∈ FINSEQ_1.Seg m := hplen ▸ (dom_eq_seg hp.1) ▸ hk
        have hkn : ORDINAL1.isNatural k := seg_mem_isNatural hkSeg
        rcases (FINSEQ_1.th1 hkn).mp hkSeg with ⟨h1k, hkm⟩
        have hkm_nat : ORDINAL1.isNatural (XCMPLX_0.sub m k) := nat_sub_isNatural hm hkn hkm
        have hidx_nat : ORDINAL1.isNatural (XCMPLX_0.add (XCMPLX_0.sub m k) FUNCT_3.one) :=
          NAT_1.add_isNatural hkm_nat one_isNatural
        have hidx_seg : XCMPLX_0.add (XCMPLX_0.sub m k) FUNCT_3.one ∈ FINSEQ_1.Seg m := by
          refine (FINSEQ_1.th1 hidx_nat).mpr ⟨?_, ?_⟩
          · have h := (XREAL_1.th6 (XREAL_0.natural_isReal ORDINAL1.empty_isNatural)
              (XREAL_0.natural_isReal hkm_nat) (XREAL_0.natural_isReal one_isNatural)).mp (NAT_1.th2 hkm_nat)
            rwa [XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal ORDINAL1.empty_isNatural))
                   (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural)),
                 add_zero_c (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural))] at h
          · -- m - k + 1 ≤ m because 1 ≤ k
            have h1 := (XREAL_1.th6 (XREAL_0.natural_isReal one_isNatural)
              (XREAL_0.natural_isReal hkn) (XREAL_0.natural_isReal hkm_nat)).mp h1k
            have hmk_k : XCMPLX_0.add (XCMPLX_0.sub m k) k = m :=
              sub_add_cancel_c (XREAL_0.real_isComplex (XREAL_0.natural_isReal hm))
                (XREAL_0.real_isComplex (XREAL_0.natural_isReal hkn))
            rwa [XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural))
                   (XREAL_0.real_isComplex (XREAL_0.natural_isReal hkm_nat)),
                 XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal hkn))
                   (XREAL_0.real_isComplex (XREAL_0.natural_isReal hkm_nat)), hmk_k] at h1
        rw [hplen, hqapp _ hidx_seg]
        have hkF1 : k ∈ RELAT_1.dom F1 := by
          rw [hF1eq, dom_eq_seg (FINSEQ_1.concat_isFinSequence hp.1 (FINSEQ_1.singletonSeq_isFinSequence a)),
              FINSEQ_1.th22 hp.1 (FINSEQ_1.singletonSeq_isFinSequence a), hplen, len_singletonSeq]
          exact (FINSEQ_1.th1 hkn).mpr
            ⟨h1k, XXREAL_0.th2 (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hkn)) (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hm)) (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (NAT_1.add_isNatural hm one_isNatural))) hkm (NAT_1.th11 hm one_isNatural)⟩
        have hr := hrev' k hkF1
        have hF1k : FUNCT_1.apply F1 k = FUNCT_1.apply p k := by
          rw [hF1eq]; exact (FINSEQ_1.def7 hp.1 (FINSEQ_1.singletonSeq_isFinSequence a)).2.1 _ hk
        rw [hF1k, hl1] at hr
        have harith : XCMPLX_0.add (XCMPLX_0.add (XCMPLX_0.sub m k) FUNCT_3.one) FUNCT_3.one =
            XCMPLX_0.add (XCMPLX_0.sub (XCMPLX_0.add m FUNCT_3.one) k) FUNCT_3.one := by
          have hmC := XREAL_0.real_isComplex (XREAL_0.natural_isReal hm)
          have hkC := XREAL_0.real_isComplex (XREAL_0.natural_isReal hkn)
          have h1C := XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural)
          have hsub : XCMPLX_0.add (XCMPLX_0.sub m k) FUNCT_3.one = XCMPLX_0.sub (XCMPLX_0.add m FUNCT_3.one) k := by
            exact (XCMPLX_1.th29 hmC h1C hkC).symm
          rw [hsub]
        rw [harith]; exact hr
      rw [hF1eq, hF2eq, th6 hG hp ha, th7 hG hq hb, hih, hb_inv,
          inv_mul_rev hG (inv_mem hG.1 a) (Product_mem hG hq), inv_inv hG ha]
  exact hP (FINSEQ_1.len F1) (FINSEQ_1.len_isNatural h1.1) F1 F2 h1 h2 rfl hlen hrev

/-- Mizar `GROUP_4:15`: commutative group → `Product F1 = Product (F1 * P)` for permutation `P` of `dom F1`. -/
theorem th15 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hcomm : GROUP_1.isCommutative G)
    {F1 F2 P : TarskiSet.{u}} (h1 : FINSEQ_1.isFinSequenceOf G.carrier F1)
    (h2 : FINSEQ_1.isFinSequenceOf G.carrier F2)
    (hPperm : FUNCT_2.isPermutation P (RELAT_1.dom F1))
    (hF2 : F2 = RELAT_1.comp P F1) :
    Product G F1 = Product G F2 :=
  FINSOP_1.th7 hG.1 G.multF_binOp h1 h2 (multF_isCommutative hcomm) (multF_isAssociative hG)
    (Or.inl (multF_isHavingAUnity hG)) hPperm hF2

/-- Mizar `GROUP_4:16`: commutative group + one-to-one sequences with same range → equal `Product`. -/
theorem th16 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hcomm : GROUP_1.isCommutative G)
    {F1 F2 : TarskiSet.{u}} (h1 : FINSEQ_1.isFinSequenceOf G.carrier F1)
    (h2 : FINSEQ_1.isFinSequenceOf G.carrier F2)
    (h11 : FUNCT_1.isOneToOne F1) (h22 : FUNCT_1.isOneToOne F2)
    (hrng : RELAT_1.rng F1 = RELAT_1.rng F2) :
    Product G F1 = Product G F2 :=
  FINSOP_1.th8 hG.1 G.multF_binOp h1 h2 (Or.inl (multF_isHavingAUnity hG))
    (multF_isAssociative hG) (multF_isCommutative hcomm) h11 h22 hrng

/-- Mizar `GROUP_4:17`: commutative group → pointwise product of sequences has product of Products. -/
theorem th17 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hcomm : GROUP_1.isCommutative G)
    {F F1 F2 : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf G.carrier F)
    (h1 : FINSEQ_1.isFinSequenceOf G.carrier F1) (h2 : FINSEQ_1.isFinSequenceOf G.carrier F2)
    (hl1 : FINSEQ_1.len F = FINSEQ_1.len F1) (hl2 : FINSEQ_1.len F = FINSEQ_1.len F2)
    (hpt : ∀ k, k ∈ RELAT_1.dom F →
      FUNCT_1.apply F k = ALGSTR_0.mul G (FUNCT_1.apply F1 k) (FUNCT_1.apply F2 k)) :
    Product G F = ALGSTR_0.mul G (Product G F1) (Product G F2) := by
  have hP : ∀ n, ORDINAL1.isNatural n →
      ∀ F F1 F2, FINSEQ_1.isFinSequenceOf G.carrier F →
      FINSEQ_1.isFinSequenceOf G.carrier F1 → FINSEQ_1.isFinSequenceOf G.carrier F2 →
      FINSEQ_1.len F = n → FINSEQ_1.len F = FINSEQ_1.len F1 → FINSEQ_1.len F = FINSEQ_1.len F2 →
      (∀ k, k ∈ RELAT_1.dom F →
        FUNCT_1.apply F k = ALGSTR_0.mul G (FUNCT_1.apply F1 k) (FUNCT_1.apply F2 k)) →
      Product G F = ALGSTR_0.mul G (Product G F1) (Product G F2) := by
    intro n hn
    refine NAT_1.sch_NatInd (fun m =>
      ∀ F F1 F2, FINSEQ_1.isFinSequenceOf G.carrier F →
      FINSEQ_1.isFinSequenceOf G.carrier F1 → FINSEQ_1.isFinSequenceOf G.carrier F2 →
      FINSEQ_1.len F = m → FINSEQ_1.len F = FINSEQ_1.len F1 → FINSEQ_1.len F = FINSEQ_1.len F2 →
      (∀ k, k ∈ RELAT_1.dom F →
        FUNCT_1.apply F k = ALGSTR_0.mul G (FUNCT_1.apply F1 k) (FUNCT_1.apply F2 k)) →
      Product G F = ALGSTR_0.mul G (Product G F1) (Product G F2)) ?_ ?_ n hn
    · intro F F1 F2 hF h1 h2 hl hl1 hl2 _
      rw [empty_of_len_zero hF.1 hl,
          empty_of_len_zero h1.1 (hl1.symm.trans hl),
          empty_of_len_zero h2.1 (hl2.symm.trans hl),
          th8 hG, mul_one hG (one_mem hG.1)]
    · intro m hm ih F F1 F2 hF h1 h2 hl hl1 hl2 hpt'
      obtain ⟨p, a, hp, ha, hplen, hFeq⟩ := finseq_snoc_decomp hF hm hl
      obtain ⟨p1, a1, hp1, ha1, hp1len, hF1eq⟩ := finseq_snoc_decomp h1 hm (hl1.symm.trans hl)
      obtain ⟨p2, a2, hp2, ha2, hp2len, hF2eq⟩ := finseq_snoc_decomp h2 hm (hl2.symm.trans hl)
      have haeq : a = ALGSTR_0.mul G a1 a2 := by
        have hdom : XCMPLX_0.add m FUNCT_3.one ∈ RELAT_1.dom F := by
          rw [dom_eq_seg hF.1, hl]
          exact (FINSEQ_1.th1 (NAT_1.add_isNatural hm one_isNatural)).mpr
            ⟨by
              have h := (XREAL_1.th6 (XREAL_0.natural_isReal ORDINAL1.empty_isNatural)
                (XREAL_0.natural_isReal hm) (XREAL_0.natural_isReal one_isNatural)).mp (NAT_1.th2 hm)
              rwa [XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal ORDINAL1.empty_isNatural))
                     (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural)),
                   add_zero_c (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural))] at h,
             XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (NAT_1.add_isNatural hm one_isNatural)))⟩
        have h1s := fun (x : TarskiSet.{u}) => (FINSEQ_1.def8 x).1
        have h1in : ∀ x : TarskiSet.{u}, FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq x) := fun x => by
          rw [h1s x]; exact (FINSEQ_1.th1 one_isNatural).mpr ⟨XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal one_isNatural)), XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal one_isNatural))⟩
        have hptm := hpt' (XCMPLX_0.add m FUNCT_3.one) hdom
        have hFa : FUNCT_1.apply F (XCMPLX_0.add m FUNCT_3.one) = a := by
          rw [hFeq, ← hplen, (FINSEQ_1.def7 hp.1 (FINSEQ_1.singletonSeq_isFinSequence a)).2.2 _ (h1in a), (FINSEQ_1.def8 a).2]
        have hF1a : FUNCT_1.apply F1 (XCMPLX_0.add m FUNCT_3.one) = a1 := by
          rw [hF1eq, ← hp1len, (FINSEQ_1.def7 hp1.1 (FINSEQ_1.singletonSeq_isFinSequence a1)).2.2 _ (h1in a1), (FINSEQ_1.def8 a1).2]
        have hF2a : FUNCT_1.apply F2 (XCMPLX_0.add m FUNCT_3.one) = a2 := by
          rw [hF2eq, ← hp2len, (FINSEQ_1.def7 hp2.1 (FINSEQ_1.singletonSeq_isFinSequence a2)).2.2 _ (h1in a2), (FINSEQ_1.def8 a2).2]
        rw [hFa, hF1a, hF2a] at hptm; exact hptm
      have hih : Product G p = ALGSTR_0.mul G (Product G p1) (Product G p2) := by
        refine ih p p1 p2 hp hp1 hp2 hplen (hplen.trans hp1len.symm) (hplen.trans hp2len.symm) ?_
        intro k hk
        have hk1 : k ∈ RELAT_1.dom p1 := by rw [dom_eq_seg hp1.1, hp1len, ← hplen, ← dom_eq_seg hp.1]; exact hk
        have hk2 : k ∈ RELAT_1.dom p2 := by rw [dom_eq_seg hp2.1, hp2len, ← hplen, ← dom_eq_seg hp.1]; exact hk
        have hkF : k ∈ RELAT_1.dom F := by
          rw [hFeq, dom_eq_seg (FINSEQ_1.concat_isFinSequence hp.1 (FINSEQ_1.singletonSeq_isFinSequence a)),
              FINSEQ_1.th22 hp.1 (FINSEQ_1.singletonSeq_isFinSequence a), hplen, len_singletonSeq]
          have hkSeg : k ∈ FINSEQ_1.Seg m := hplen ▸ (dom_eq_seg hp.1) ▸ hk
          rcases (FINSEQ_1.th1 (seg_mem_isNatural hkSeg)).mp hkSeg with ⟨h1k, hkm⟩
          exact (FINSEQ_1.th1 (seg_mem_isNatural hkSeg)).mpr ⟨h1k, XXREAL_0.th2 (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (seg_mem_isNatural hkSeg))) (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hm)) (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (NAT_1.add_isNatural hm one_isNatural))) hkm (NAT_1.th11 hm one_isNatural)⟩
        have hr := hpt' k hkF
        rw [hFeq, (FINSEQ_1.def7 hp.1 (FINSEQ_1.singletonSeq_isFinSequence a)).2.1 _ hk,
            hF1eq, (FINSEQ_1.def7 hp1.1 (FINSEQ_1.singletonSeq_isFinSequence a1)).2.1 _ hk1,
            hF2eq, (FINSEQ_1.def7 hp2.1 (FINSEQ_1.singletonSeq_isFinSequence a2)).2.1 _ hk2] at hr
        exact hr
      rw [hFeq, hF1eq, hF2eq, th6 hG hp ha, th6 hG hp1 ha1, th6 hG hp2 ha2, hih, haeq]
      have hP1 := Product_mem hG hp1
      have hP2 := Product_mem hG hp2
      rw [mul_assoc hG hP1 hP2 (mul_mem hG.1 ha1 ha2),
          ← mul_assoc hG hP2 ha1 ha2,
          hcomm (Product G p2) a1 (mem_elem hP2) (mem_elem ha1),
          mul_assoc hG ha1 hP2 ha2,
          ← mul_assoc hG hP1 ha1 (mul_mem hG.1 hP2 ha2)]
  exact hP (FINSEQ_1.len F) (FINSEQ_1.len_isNatural hF.1) F F1 F2 hF h1 h2 rfl hl1 hl2 hpt

/-- Mizar `GROUP_4:18`: `rng F ⊆ H → Product F ∈ H`. -/
theorem th18 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_2.isSubgroup H G)
    {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf G.carrier F)
    (hrng : RELAT_1.rng F ⊆ H.carrier) :
    Product G F ∈ H.carrier := by
  have hFH : FINSEQ_1.isFinSequenceOf H.carrier F := ⟨hF.1, hrng⟩
  refine FINSEQ_2.sch_IndSeqD (fun p => Product G p ∈ H.carrier) ?_ ?_ hFH
  · rw [th8 hG]; exact GROUP_2.th46 hG hH
  · intro p x hp hx ih
    have hpG : FINSEQ_1.isFinSequenceOf G.carrier p := ⟨hp.1, fun y hy => hH.2.2.1 y (hp.2 y hy)⟩
    rw [th6 hG hpG (hH.2.2.1 x hx)]
    exact GROUP_2.th50 hG.1 hH ih hx

/-! ## `F |^ I` (`Def3`, `Th19`–`Th27`) -/

/-- Mizar `GROUP_4:def 3`: `F |^ I` — pointwise integer power of FinSequence `F` by `I`. -/
noncomputable def powSeq (G : ALGSTR_0.MultMagma.{u}) (F I : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if hF : FINSEQ_1.isFinSequence F then
    Classical.choose (FINSEQ_1.sch_SeqLambda (FINSEQ_1.len_isNatural hF)
      (fun k => GROUP_1.pow G (FUNCT_1.apply F k) (FUNCT_1.apply I k)))
  else ∅

theorem powSeq_spec {G : ALGSTR_0.MultMagma.{u}} {F I : TarskiSet.{u}}
    (hF : FINSEQ_1.isFinSequence F) :
    FINSEQ_1.isFinSequence (powSeq G F I) ∧
    FINSEQ_1.len (powSeq G F I) = FINSEQ_1.len F ∧
    ∀ k, k ∈ RELAT_1.dom F →
      FUNCT_1.apply (powSeq G F I) k = GROUP_1.pow G (FUNCT_1.apply F k) (FUNCT_1.apply I k) := by
  classical
  unfold powSeq
  rw [dite_eq_left hF]
  have hsp := Classical.choose_spec (FINSEQ_1.sch_SeqLambda (FINSEQ_1.len_isNatural hF)
    (fun k => GROUP_1.pow G (FUNCT_1.apply F k) (FUNCT_1.apply I k)))
  exact ⟨hsp.1, hsp.2.1, fun k hk => hsp.2.2 k (by rw [dom_eq_seg hsp.1, hsp.2.1, ← dom_eq_seg hF]; exact hk)⟩

theorem powSeq_isFinSequenceOf {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    {F I : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf G.carrier F)
    (hI : FINSEQ_1.isFinSequenceOf NUMBERS.INT I) (hlen : FINSEQ_1.len F = FINSEQ_1.len I) :
    FINSEQ_1.isFinSequenceOf G.carrier (powSeq G F I) := by
  have hsp := powSeq_spec (G := G) (I := I) hF.1
  refine ⟨hsp.1, fun y hy => ?_⟩
  rcases (FUNCT_1.def3 hsp.1.1.2).mp hy with ⟨k, hk, rfl⟩
  have hkF : k ∈ RELAT_1.dom F := by rw [dom_eq_seg hF.1, ← hsp.2.1, ← dom_eq_seg hsp.1]; exact hk
  have hkI : k ∈ RELAT_1.dom I := by rw [dom_eq_seg hI.1, ← hlen, ← dom_eq_seg hF.1]; exact hkF
  rw [hsp.2.2 k hkF]
  have hFk : FUNCT_1.apply F k ∈ G.carrier := hF.2 _ (mem_rng_of_mem_dom hF.1.1.2 hkF)
  have hIk : INT_1.isInteger (FUNCT_1.apply I k) :=
    (INT_1.def2 _).mpr (hI.2 _ (mem_rng_of_mem_dom hI.1.1.2 hkI))
  exact elem_mem hne (GROUP_1.pow_isElement hne hFk hIk)

/-- Mizar `GROUP_4:19`: `(F1 ^ F2) |^ (I1 ^ I2) = (F1 |^ I1) ^ (F2 |^ I2)`. -/
theorem th19 {G : ALGSTR_0.MultMagma.{u}} {F1 F2 I1 I2 : TarskiSet.{u}}
    (hF1 : FINSEQ_1.isFinSequence F1) (hF2 : FINSEQ_1.isFinSequence F2)
    (hI1 : FINSEQ_1.isFinSequence I1) (hI2 : FINSEQ_1.isFinSequence I2)
    (hl1 : FINSEQ_1.len F1 = FINSEQ_1.len I1) (hl2 : FINSEQ_1.len F2 = FINSEQ_1.len I2) :
    powSeq G (FINSEQ_1.concat F1 F2) (FINSEQ_1.concat I1 I2) =
      FINSEQ_1.concat (powSeq G F1 I1) (powSeq G F2 I2) := by
  have hF12 := FINSEQ_1.concat_isFinSequence hF1 hF2
  have hsp12 := powSeq_spec (G := G) (I := FINSEQ_1.concat I1 I2) hF12
  have hsp1 := powSeq_spec (G := G) (I := I1) hF1
  have hsp2 := powSeq_spec (G := G) (I := I2) hF2
  have hrhs := FINSEQ_1.concat_isFinSequence hsp1.1 hsp2.1
  refine FUNCT_1.th2 hsp12.1.1 hrhs.1 ?_ ?_
  · rw [dom_eq_seg hsp12.1, dom_eq_seg hrhs, hsp12.2.1,
        FINSEQ_1.th22 hF1 hF2, FINSEQ_1.th22 hsp1.1 hsp2.1, hsp1.2.1, hsp2.2.1]
  · intro k hk
    have hkF12 : k ∈ RELAT_1.dom (FINSEQ_1.concat F1 F2) := by
      rw [dom_eq_seg hF12, ← hsp12.2.1, ← dom_eq_seg hsp12.1]; exact hk
    rw [hsp12.2.2 k hkF12]
    have hkn : ORDINAL1.isNatural k := seg_mem_isNatural ((dom_eq_seg hF12) ▸ hkF12)
    rcases FINSEQ_1.th25 hF1 hF2 hkn hkF12 with hk1 | ⟨m, _, hm2, rfl⟩
    · have hkI1 : k ∈ RELAT_1.dom I1 := by rw [dom_eq_seg hI1, ← hl1, ← dom_eq_seg hF1]; exact hk1
      have hkp1 : k ∈ RELAT_1.dom (powSeq G F1 I1) := by rw [dom_eq_seg hsp1.1, hsp1.2.1, ← dom_eq_seg hF1]; exact hk1
      rw [(FINSEQ_1.def7 hF1 hF2).2.1 _ hk1, (FINSEQ_1.def7 hI1 hI2).2.1 _ hkI1,
          (FINSEQ_1.def7 hsp1.1 hsp2.1).2.1 _ hkp1, hsp1.2.2 k hk1]
    · have hmI2 : m ∈ RELAT_1.dom I2 := by rw [dom_eq_seg hI2, ← hl2, ← dom_eq_seg hF2]; exact hm2
      have hmp2 : m ∈ RELAT_1.dom (powSeq G F2 I2) := by rw [dom_eq_seg hsp2.1, hsp2.2.1, ← dom_eq_seg hF2]; exact hm2
      rw [(FINSEQ_1.def7 hF1 hF2).2.2 _ hm2, hl1,
          (FINSEQ_1.def7 hI1 hI2).2.2 _ hmI2, ← hl1, ← hsp1.2.1,
          (FINSEQ_1.def7 hsp1.1 hsp2.1).2.2 _ hmp2, hsp2.2.2 m hm2]

/-- Mizar `GROUP_4:20`: `rng F ⊆ H → Product (F |^ I) ∈ H`. -/
theorem th20 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_2.isSubgroup H G)
    {F I : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf G.carrier F)
    (hI : FINSEQ_1.isFinSequenceOf NUMBERS.INT I) (hlen : FINSEQ_1.len F = FINSEQ_1.len I)
    (hrng : RELAT_1.rng F ⊆ H.carrier) :
    Product G (powSeq G F I) ∈ H.carrier := by
  have hps := powSeq_isFinSequenceOf hG.1 hF hI hlen
  refine th18 hG hH hps ?_
  intro y hy
  have hsp := powSeq_spec (G := G) (I := I) hF.1
  rcases (FUNCT_1.def3 hsp.1.1.2).mp hy with ⟨k, hk, rfl⟩
  have hkF : k ∈ RELAT_1.dom F := by rw [dom_eq_seg hF.1, ← hsp.2.1, ← dom_eq_seg hsp.1]; exact hk
  have hkI : k ∈ RELAT_1.dom I := by rw [dom_eq_seg hI.1, ← hlen, ← dom_eq_seg hF.1]; exact hkF
  rw [hsp.2.2 k hkF]
  have hFkH : FUNCT_1.apply F k ∈ H.carrier := hrng _ (mem_rng_of_mem_dom hF.1.1.2 hkF)
  have hIk : INT_1.isInteger (FUNCT_1.apply I k) := (INT_1.def2 _).mpr (hI.2 _ (mem_rng_of_mem_dom hI.1.1.2 hkI))
  exact th4 hG hH hFkH hIk

/-- Mizar `GROUP_4:21`: `(<*> G) |^ (<*> INT) = ∅`. -/
theorem th21 (G : ALGSTR_0.MultMagma.{u}) :
    powSeq G (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}) = ∅ := by
  have hsp := powSeq_spec (G := G) (I := ∅) FINSEQ_1.empty_isFinSequence
  exact empty_of_len_zero hsp.1 (hsp.2.1.trans FINSEQ_1.len_empty)

/-- Mizar `GROUP_4:22`: `<*a*> |^ <*i*> = <*a |^ i*>`. -/
theorem th22 (G : ALGSTR_0.MultMagma.{u}) (a i : TarskiSet.{u}) :
    powSeq G (FINSEQ_1.singletonSeq a) (FINSEQ_1.singletonSeq i) =
      FINSEQ_1.singletonSeq (GROUP_1.pow G a i) := by
  have hsp := powSeq_spec (G := G) (I := FINSEQ_1.singletonSeq i) (FINSEQ_1.singletonSeq_isFinSequence a)
  have hrhs := FINSEQ_1.singletonSeq_isFinSequence (GROUP_1.pow G a i)
  refine FUNCT_1.th2 hsp.1.1 hrhs.1 ?_ ?_
  · rw [dom_eq_seg hsp.1, dom_eq_seg hrhs, hsp.2.1, len_singletonSeq, len_singletonSeq]
  · intro k hk
    have hkSeg : k ∈ FINSEQ_1.Seg FUNCT_3.one := by
      rw [← len_singletonSeq a, ← hsp.2.1, ← dom_eq_seg hsp.1]; exact hk
    have hk1 : k = FUNCT_3.one := (TARSKI.def1 FUNCT_3.one k).mp (FINSEQ_1.th2.1 ▸ hkSeg)
    subst hk1
    have h1a : FUNCT_3.one ∈ RELAT_1.dom (FINSEQ_1.singletonSeq a) := by
      rw [(FINSEQ_1.def8 a).1]; exact hkSeg
    rw [hsp.2.2 FUNCT_3.one h1a, (FINSEQ_1.def8 a).2, (FINSEQ_1.def8 i).2, (FINSEQ_1.def8 _).2]

/-- Mizar `GROUP_4:23`: `<*a, b*> |^ <*i, j*> = <*a |^ i, b |^ j*>`. -/
theorem th23 (G : ALGSTR_0.MultMagma.{u}) (a b i j : TarskiSet.{u}) :
    powSeq G (FINSEQ_1.pairSeq a b) (FINSEQ_1.pairSeq i j) =
      FINSEQ_1.pairSeq (GROUP_1.pow G a i) (GROUP_1.pow G b j) := by
  change powSeq G (FINSEQ_1.concat (FINSEQ_1.singletonSeq a) (FINSEQ_1.singletonSeq b))
                  (FINSEQ_1.concat (FINSEQ_1.singletonSeq i) (FINSEQ_1.singletonSeq j)) =
         FINSEQ_1.concat (FINSEQ_1.singletonSeq (GROUP_1.pow G a i)) (FINSEQ_1.singletonSeq (GROUP_1.pow G b j))
  rw [th19 (FINSEQ_1.singletonSeq_isFinSequence a) (FINSEQ_1.singletonSeq_isFinSequence b)
           (FINSEQ_1.singletonSeq_isFinSequence i) (FINSEQ_1.singletonSeq_isFinSequence j)
           (by rw [len_singletonSeq, len_singletonSeq]) (by rw [len_singletonSeq, len_singletonSeq]),
      th22, th22]

/-- Mizar `GROUP_4:24`: `<*a, b, c*> |^ <*i1, i2, i3*> = <*a |^ i1, b |^ i2, c |^ i3*>`. -/
theorem th24 (G : ALGSTR_0.MultMagma.{u}) (a b c i1 i2 i3 : TarskiSet.{u}) :
    powSeq G (FINSEQ_1.tripleSeq a b c) (FINSEQ_1.tripleSeq i1 i2 i3) =
      FINSEQ_1.tripleSeq (GROUP_1.pow G a i1) (GROUP_1.pow G b i2) (GROUP_1.pow G c i3) := by
  change powSeq G (FINSEQ_1.concat (FINSEQ_1.pairSeq a b) (FINSEQ_1.singletonSeq c))
                  (FINSEQ_1.concat (FINSEQ_1.pairSeq i1 i2) (FINSEQ_1.singletonSeq i3)) =
         FINSEQ_1.concat (FINSEQ_1.pairSeq (GROUP_1.pow G a i1) (GROUP_1.pow G b i2))
                         (FINSEQ_1.singletonSeq (GROUP_1.pow G c i3))
  rw [th19 (FINSEQ_1.pairSeq_isFinSequence a b) (FINSEQ_1.singletonSeq_isFinSequence c)
           (FINSEQ_1.pairSeq_isFinSequence i1 i2) (FINSEQ_1.singletonSeq_isFinSequence i3)
           (by rw [len_pairSeq, len_pairSeq]) (by rw [len_singletonSeq, len_singletonSeq]),
      th23, th22]

/-- Mizar `GROUP_4:25`: `F |^ (len F |-> 1) = F`. -/
theorem th25 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf G.carrier F) :
    powSeq G F (FINSEQ_2.constSeq (FINSEQ_1.len F) FUNCT_3.one) = F := by
  have hsp := powSeq_spec (G := G) (I := FINSEQ_2.constSeq (FINSEQ_1.len F) FUNCT_3.one) hF.1
  refine FUNCT_1.th2 hsp.1.1 hF.1.1 ?_ ?_
  · rw [dom_eq_seg hsp.1, dom_eq_seg hF.1, hsp.2.1]
  · intro k hk
    have hkF : k ∈ RELAT_1.dom F := by rw [dom_eq_seg hF.1, ← hsp.2.1, ← dom_eq_seg hsp.1]; exact hk
    have hkSeg : k ∈ FINSEQ_1.Seg (FINSEQ_1.len F) := (dom_eq_seg hF.1) ▸ hkF
    rw [hsp.2.2 k hkF, FINSEQ_2.th57 hkSeg, GROUP_1.pow_nat one_isNatural]
    have hFk : FUNCT_1.apply F k ∈ G.carrier := hF.2 _ (mem_rng_of_mem_dom hF.1.1.2 hkF)
    have h1 : FUNCT_3.one = XCMPLX_0.add (∅ : TarskiSet.{u}) FUNCT_3.one := by
      rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal ORDINAL1.empty_isNatural))
            (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural)),
          add_zero_c (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural))]
    rw [h1, GROUP_1.power_succ hG.1 hFk ORDINAL1.empty_isNatural,
        GROUP_1.power_zero hG.1 hFk, one_mul hG hFk]

/-- Mizar `GROUP_4:26`: `F |^ (len F |-> 0) = len F |-> 1_G`. -/
theorem th26 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {F : TarskiSet.{u}} (hF : FINSEQ_1.isFinSequenceOf G.carrier F) :
    powSeq G F (FINSEQ_2.constSeq (FINSEQ_1.len F) (∅ : TarskiSet.{u})) =
      FINSEQ_2.constSeq (FINSEQ_1.len F) (GROUP_1.oneG G) := by
  have hsp := powSeq_spec (G := G) (I := FINSEQ_2.constSeq (FINSEQ_1.len F) ∅) hF.1
  have hrhs := FINSEQ_2.constSeq_isFinSequence (FINSEQ_1.len_isNatural hF.1) (GROUP_1.oneG G)
  refine FUNCT_1.th2 hsp.1.1 hrhs.1 ?_ ?_
  · rw [dom_eq_seg hsp.1, dom_eq_seg hrhs, hsp.2.1,
        FINSEQ_2.constSeq_len (FINSEQ_1.len_isNatural hF.1)]
  · intro k hk
    have hkF : k ∈ RELAT_1.dom F := by rw [dom_eq_seg hF.1, ← hsp.2.1, ← dom_eq_seg hsp.1]; exact hk
    have hkSeg : k ∈ FINSEQ_1.Seg (FINSEQ_1.len F) := (dom_eq_seg hF.1) ▸ hkF
    rw [hsp.2.2 k hkF, FINSEQ_2.th57 hkSeg, FINSEQ_2.th57 hkSeg,
        GROUP_1.pow_nat ORDINAL1.empty_isNatural,
        GROUP_1.power_zero hG.1 (hF.2 _ (mem_rng_of_mem_dom hF.1.1.2 hkF))]

/-- Mizar `GROUP_4:27`: `len I = n → (n |-> 1_G) |^ I = n |-> 1_G`. -/
theorem th27 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {I n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hI : FINSEQ_1.isFinSequenceOf NUMBERS.INT I) (hlen : FINSEQ_1.len I = n) :
    powSeq G (FINSEQ_2.constSeq n (GROUP_1.oneG G)) I =
      FINSEQ_2.constSeq n (GROUP_1.oneG G) := by
  have hc := FINSEQ_2.constSeq_isFinSequence hn (GROUP_1.oneG G)
  have hsp := powSeq_spec (G := G) (I := I) hc
  have hclen : FINSEQ_1.len (FINSEQ_2.constSeq n (GROUP_1.oneG G)) = n := FINSEQ_2.constSeq_len hn (GROUP_1.oneG G)
  refine FUNCT_1.th2 hsp.1.1 hc.1 ?_ ?_
  · rw [dom_eq_seg hsp.1, dom_eq_seg hc, hsp.2.1]
  · intro k hk
    have hkC : k ∈ RELAT_1.dom (FINSEQ_2.constSeq n (GROUP_1.oneG G)) := by
      rw [dom_eq_seg hc, ← hsp.2.1, ← dom_eq_seg hsp.1]; exact hk
    have hkSeg : k ∈ FINSEQ_1.Seg n := hclen ▸ (dom_eq_seg hc) ▸ hkC
    have hkI : k ∈ RELAT_1.dom I := by rw [dom_eq_seg hI.1, hlen]; exact hkSeg
    rw [hsp.2.2 k hkC, FINSEQ_2.th57 hkSeg]
    have hIk : INT_1.isInteger (FUNCT_1.apply I k) := (INT_1.def2 _).mpr (hI.2 _ (mem_rng_of_mem_dom hI.1.1.2 hkI))
    have h1pow : ∀ m, ORDINAL1.isNatural m → BINOP_1.apply2 (GROUP_1.power G) (GROUP_1.oneG G) m = GROUP_1.oneG G := by
      intro m hm
      refine NAT_1.sch_NatInd (fun j => BINOP_1.apply2 (GROUP_1.power G) (GROUP_1.oneG G) j = GROUP_1.oneG G) ?_ ?_ m hm
      · exact GROUP_1.power_zero hG.1 (one_mem hG.1)
      · intro j hj ih
        rw [GROUP_1.power_succ hG.1 (one_mem hG.1) hj, ih, mul_one hG (one_mem hG.1)]
    unfold GROUP_1.pow
    split
    · exact h1pow _ (cabs_isNatural hIk)
    · rw [h1pow _ (cabs_isNatural hIk), inv_one hG]

/-! ## Generated Subgroup `gr A` (`Def4`, `Th28`–`Th35`) -/

theorem gr_exists {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier) :
    ∃ H, GROUP_2.isSubgroup H G ∧ A ⊆ H.carrier ∧
      ∀ K, GROUP_2.isSubgroup K G → A ⊆ K.carrier → GROUP_2.isSubgroup H K := by
  obtain ⟨H, hH, hHcar⟩ := sch_MeetSbgEx hG (fun K => A ⊆ K.carrier) ⟨G, GROUP_2.th54 hG, hA⟩
  let X := Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool G.carrier)
    (fun B => ∃ K, GROUP_2.isSubgroup K G ∧ B = K.carrier ∧ A ⊆ K.carrier))
  have hX : ∀ B, B ∈ X ↔ B ∈ ZFMISC_1.bool G.carrier ∧ ∃ K, GROUP_2.isSubgroup K G ∧ B = K.carrier ∧ A ⊆ K.carrier :=
    Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.bool G.carrier)
      (fun B => ∃ K, GROUP_2.isSubgroup K G ∧ B = K.carrier ∧ A ⊆ K.carrier))
  have hGX : G.carrier ∈ X := (hX G.carrier).mpr ⟨(ZFMISC_1.def1 _ _).mpr (fun _ h => h), G, GROUP_2.th54 hG, rfl, hA⟩
  have hXne : X ≠ ∅ := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ hGX)
  refine ⟨H, hH, ?_, ?_⟩
  · intro x hxA
    rw [hHcar]
    refine (SETFAM_1.def1 hXne).mpr fun B hBX => ?_
    rcases ((hX B).mp hBX).2 with ⟨_K, _, rfl, hAK⟩
    exact hAK x hxA
  · intro K hK hAK
    have hKX : K.carrier ∈ X := (hX K.carrier).mpr ⟨(ZFMISC_1.def1 _ _).mpr hK.2.2.1, K, hK, rfl, hAK⟩
    refine GROUP_2.th57 hH hK fun x hxH => ?_
    rw [hHcar] at hxH
    exact (SETFAM_1.def1 hXne).mp hxH K.carrier hKX

/-- Mizar `GROUP_4:def 4`: `gr A` — subgroup of `G` generated by `A ⊆ G.carrier`. -/
noncomputable def gr {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier) : ALGSTR_0.MultMagma.{u} :=
  Classical.choose (gr_exists hG hA)

theorem gr_isSubgroup {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier) :
    GROUP_2.isSubgroup (gr hG hA) G :=
  (Classical.choose_spec (gr_exists hG hA)).1

theorem gr_contains {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier) :
    A ⊆ (gr hG hA).carrier :=
  (Classical.choose_spec (gr_exists hG hA)).2.1

theorem gr_minimal {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier) {K : ALGSTR_0.MultMagma.{u}}
    (hK : GROUP_2.isSubgroup K G) (hAK : A ⊆ K.carrier) :
    GROUP_2.isSubgroup (gr hG hA) K :=
  (Classical.choose_spec (gr_exists hG hA)).2.2 K hK hAK

theorem gr_unique {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier)
    (hH : GROUP_2.isSubgroup H G) (hAH : A ⊆ H.carrier)
    (hmin : ∀ K, GROUP_2.isSubgroup K G → A ⊆ K.carrier → GROUP_2.isSubgroup H K) :
    H = gr hG hA :=
  GROUP_2.th59 hH (gr_isSubgroup hG hA)
    (eq_of_sub (hmin (gr hG hA) (gr_isSubgroup hG hA) (gr_contains hG hA)).2.2.1
      (gr_minimal hG hA hH hAH).2.2.1)

/-- Mizar `GROUP_4:28`: `a ∈ gr A ↔ ∃ F I, len F = len I ∧ rng F ⊆ A ∧ Product (F |^ I) = a`. -/
theorem th28 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A a : TarskiSet.{u}} (hA : A ⊆ G.carrier) :
    a ∈ (gr hG hA).carrier ↔
      ∃ F I, FINSEQ_1.isFinSequenceOf G.carrier F ∧ FINSEQ_1.isFinSequenceOf NUMBERS.INT I ∧
        FINSEQ_1.len F = FINSEQ_1.len I ∧ RELAT_1.rng F ⊆ A ∧ Product G (powSeq G F I) = a := by
  constructor
  · intro ha
    obtain ⟨B, hB⟩ := XBOOLE_0.sch_separation G.carrier
      (fun x => ∃ F I, FINSEQ_1.isFinSequenceOf G.carrier F ∧ FINSEQ_1.isFinSequenceOf NUMBERS.INT I ∧
        FINSEQ_1.len F = FINSEQ_1.len I ∧ RELAT_1.rng F ⊆ A ∧ Product G (powSeq G F I) = x)
    have hBsub : B ⊆ G.carrier := fun x hx => ((hB x).mp hx).1
    have h1B : GROUP_1.oneG G ∈ B :=
      (hB _).mpr ⟨one_mem hG.1, ∅, ∅,
        ⟨FINSEQ_1.empty_isFinSequence, by rw [rng_empty]; exact XBOOLE_1.th2⟩,
        ⟨FINSEQ_1.empty_isFinSequence, by rw [rng_empty]; exact XBOOLE_1.th2⟩,
        rfl, by rw [rng_empty]; exact XBOOLE_1.th2, by rw [th21, th8 hG]⟩
    have hBne : B ≠ ∅ := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ h1B)
    have hBmul : ∀ c d, c ∈ B → d ∈ B → ALGSTR_0.mul G c d ∈ B := by
      intro c d hc hd
      rcases ((hB c).mp hc).2 with ⟨F1, I1, hF1, hI1, hl1, hr1, rfl⟩
      rcases ((hB d).mp hd).2 with ⟨F2, I2, hF2, hI2, hl2, hr2, rfl⟩
      have hF12 : FINSEQ_1.isFinSequenceOf G.carrier (FINSEQ_1.concat F1 F2) :=
        ⟨FINSEQ_1.concat_isFinSequence hF1.1 hF2.1, fun x hx => by
          rw [FINSEQ_1.th31 hF1.1 hF2.1] at hx
          rcases (XBOOLE_0.def3 _ _ x).mp hx with h | h
          · exact hF1.2 x h
          · exact hF2.2 x h⟩
      have hI12 : FINSEQ_1.isFinSequenceOf NUMBERS.INT (FINSEQ_1.concat I1 I2) :=
        ⟨FINSEQ_1.concat_isFinSequence hI1.1 hI2.1, fun x hx => by
          rw [FINSEQ_1.th31 hI1.1 hI2.1] at hx
          rcases (XBOOLE_0.def3 _ _ x).mp hx with h | h
          · exact hI1.2 x h
          · exact hI2.2 x h⟩
      have hr12 : RELAT_1.rng (FINSEQ_1.concat F1 F2) ⊆ A := by
        intro x hx; rw [FINSEQ_1.th31 hF1.1 hF2.1] at hx
        rcases (XBOOLE_0.def3 _ _ x).mp hx with h | h
        · exact hr1 x h
        · exact hr2 x h
      have hlen12 : FINSEQ_1.len (FINSEQ_1.concat F1 F2) = FINSEQ_1.len (FINSEQ_1.concat I1 I2) := by
        rw [FINSEQ_1.th22 hF1.1 hF2.1, FINSEQ_1.th22 hI1.1 hI2.1, hl1, hl2]
      have hps1 := powSeq_isFinSequenceOf hG.1 hF1 hI1 hl1
      have hps2 := powSeq_isFinSequenceOf hG.1 hF2 hI2 hl2
      refine (hB _).mpr ⟨mul_mem hG.1 (Product_mem hG hps1) (Product_mem hG hps2),
        FINSEQ_1.concat F1 F2, FINSEQ_1.concat I1 I2, hF12, hI12, hlen12, hr12, ?_⟩
      rw [th19 hF1.1 hF2.1 hI1.1 hI2.1 hl1 hl2, th5 hG hps1 hps2]
    have hBinv : ∀ c, c ∈ B → GROUP_1.invG G c ∈ B := by
      intro c hc
      rcases ((hB c).mp hc).2 with ⟨F1, I1, hF1, hI1, hl1, hr1, rfl⟩
      let n := FINSEQ_1.len F1
      have hn : ORDINAL1.isNatural n := FINSEQ_1.len_isNatural hF1.1
      have hidx : ∀ k, k ∈ FINSEQ_1.Seg n →
          XCMPLX_0.add (XCMPLX_0.sub n k) FUNCT_3.one ∈ FINSEQ_1.Seg n := by
        intro k hkSeg
        have hkn : ORDINAL1.isNatural k := seg_mem_isNatural hkSeg
        rcases (FINSEQ_1.th1 hkn).mp hkSeg with ⟨h1k, hknle⟩
        have hnk : ORDINAL1.isNatural (XCMPLX_0.sub n k) := nat_sub_isNatural hn hkn hknle
        refine (FINSEQ_1.th1 (NAT_1.add_isNatural hnk one_isNatural)).mpr ⟨?_, ?_⟩
        · have h := (XREAL_1.th6 (XREAL_0.natural_isReal ORDINAL1.empty_isNatural)
            (XREAL_0.natural_isReal hnk) (XREAL_0.natural_isReal one_isNatural)).mp (NAT_1.th2 hnk)
          rwa [XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal ORDINAL1.empty_isNatural))
                 (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural)),
               add_zero_c (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural))] at h
        · have h1 := (XREAL_1.th6 (XREAL_0.natural_isReal one_isNatural)
            (XREAL_0.natural_isReal hkn) (XREAL_0.natural_isReal hnk)).mp h1k
          have hnk_k : XCMPLX_0.add (XCMPLX_0.sub n k) k = n :=
            sub_add_cancel_c (XREAL_0.real_isComplex (XREAL_0.natural_isReal hn))
              (XREAL_0.real_isComplex (XREAL_0.natural_isReal hkn))
          rwa [XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural))
                 (XREAL_0.real_isComplex (XREAL_0.natural_isReal hnk)),
               XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal hkn))
                 (XREAL_0.real_isComplex (XREAL_0.natural_isReal hnk)), hnk_k] at h1
      obtain ⟨F2, hF2, hF2len, hF2app⟩ := FINSEQ_1.sch_SeqLambda hn
        (fun k => FUNCT_1.apply F1 (XCMPLX_0.add (XCMPLX_0.sub n k) FUNCT_3.one))
      obtain ⟨I2, hI2, hI2len, hI2app⟩ := FINSEQ_1.sch_SeqLambda hn
        (fun k => XCMPLX_0.neg (FUNCT_1.apply I1 (XCMPLX_0.add (XCMPLX_0.sub n k) FUNCT_3.one)))
      have hF2dom : RELAT_1.dom F2 = FINSEQ_1.Seg n := by rw [dom_eq_seg hF2, hF2len]
      have hI2dom : RELAT_1.dom I2 = FINSEQ_1.Seg n := by rw [dom_eq_seg hI2, hI2len]
      have hF2sub : RELAT_1.rng F2 ⊆ A := by
        intro y hy
        rcases (FUNCT_1.def3 hF2.1.2).mp hy with ⟨k, hk, rfl⟩
        have hkSeg : k ∈ FINSEQ_1.Seg n := hF2dom ▸ hk
        rw [hF2app k hk]
        have hj : XCMPLX_0.add (XCMPLX_0.sub n k) FUNCT_3.one ∈ RELAT_1.dom F1 := by
          rw [dom_eq_seg hF1.1]; exact hidx k hkSeg
        exact hr1 _ (mem_rng_of_mem_dom hF1.1.1.2 hj)
      have hF2G : FINSEQ_1.isFinSequenceOf G.carrier F2 := ⟨hF2, fun y hy => hA y (hF2sub y hy)⟩
      have hI2Z : FINSEQ_1.isFinSequenceOf NUMBERS.INT I2 := by
        refine ⟨hI2, fun y hy => ?_⟩
        rcases (FUNCT_1.def3 hI2.1.2).mp hy with ⟨k, hk, rfl⟩
        have hkSeg : k ∈ FINSEQ_1.Seg n := hI2dom ▸ hk
        rw [hI2app k hk]
        have hj : XCMPLX_0.add (XCMPLX_0.sub n k) FUNCT_3.one ∈ RELAT_1.dom I1 := by
          rw [dom_eq_seg hI1.1, ← hl1]; exact hidx k hkSeg
        have hIj : INT_1.isInteger (FUNCT_1.apply I1 _) := (INT_1.def2 _).mpr (hI1.2 _ (mem_rng_of_mem_dom hI1.1.1.2 hj))
        exact (INT_1.def2 _).mp (INT_1.neg_isInteger hIj)
      have hps1 := powSeq_isFinSequenceOf hG.1 hF1 hI1 hl1
      have hps2 := powSeq_isFinSequenceOf hG.1 hF2G hI2Z (hF2len.trans hI2len.symm)
      have hsp1 := powSeq_spec (G := G) (I := I1) hF1.1
      have hsp2 := powSeq_spec (G := G) (I := I2) hF2
      have hrev : Product G (powSeq G F2 I2) = GROUP_1.invG G (Product G (powSeq G F1 I1)) := by
        have hinv_eq := th14 hG hps1 hps2 (by rw [hsp1.2.1, hsp2.2.1, hF2len]) ?_
        · have h1 := congrArg (GROUP_1.invG G) hinv_eq
          rw [inv_inv hG (Product_mem hG hps2)] at h1
          exact h1.symm
        · intro k hk
          have hkF1 : k ∈ RELAT_1.dom F1 := by rw [dom_eq_seg hF1.1, ← hsp1.2.1, ← dom_eq_seg hsp1.1]; exact hk
          have hkSeg : k ∈ FINSEQ_1.Seg n := (dom_eq_seg hF1.1) ▸ hkF1
          have hjSeg : XCMPLX_0.add (XCMPLX_0.sub n k) FUNCT_3.one ∈ FINSEQ_1.Seg n := hidx k hkSeg
          have hjF2 : XCMPLX_0.add (XCMPLX_0.sub n k) FUNCT_3.one ∈ RELAT_1.dom F2 := hF2dom ▸ hjSeg
          have hkI1 : k ∈ RELAT_1.dom I1 := by rw [dom_eq_seg hI1.1, ← hl1]; exact hkSeg
          have hjI2 : XCMPLX_0.add (XCMPLX_0.sub n k) FUNCT_3.one ∈ RELAT_1.dom I2 := hI2dom ▸ hjSeg
          rw [hsp1.2.1, hsp2.2.2 _ hjF2, hsp1.2.2 k hkF1, hF2app _ hjF2, hI2app _ hjI2]
          have hdouble : XCMPLX_0.add (XCMPLX_0.sub n (XCMPLX_0.add (XCMPLX_0.sub n k) FUNCT_3.one)) FUNCT_3.one = k := by
            have hnC := XREAL_0.real_isComplex (XREAL_0.natural_isReal hn)
            have hkC := XREAL_0.real_isComplex (XREAL_0.natural_isReal (seg_mem_isNatural hkSeg))
            have h1C := XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural)
            have hnkC := XCMPLX_0.sub_isComplex hnC hkC
            have hjC := XCMPLX_0.add_isComplex hnkC h1C
            refine XCMPLX_1.th2 (XCMPLX_0.add_isComplex (XCMPLX_0.sub_isComplex hnC hjC) h1C) hkC hnkC ?_
            have hlhs : XCMPLX_0.add (XCMPLX_0.add (XCMPLX_0.sub n (XCMPLX_0.add (XCMPLX_0.sub n k) FUNCT_3.one)) FUNCT_3.one) (XCMPLX_0.sub n k) = n := by
              rw [← XCMPLX_1.th1 (XCMPLX_0.sub_isComplex hnC hjC) h1C hnkC,
                  XCMPLX_0.add_comm h1C hnkC, sub_add_cancel_c hnC hjC]
            have hrhs : XCMPLX_0.add k (XCMPLX_0.sub n k) = n := by
              rw [XCMPLX_0.add_comm hkC hnkC, sub_add_cancel_c hnC hkC]
            exact hlhs.trans hrhs.symm
          rw [hdouble]
          have hFkG : FUNCT_1.apply F1 k ∈ G.carrier := hF1.2 _ (mem_rng_of_mem_dom hF1.1.1.2 hkF1)
          have hIkZ : INT_1.isInteger (FUNCT_1.apply I1 k) := (INT_1.def2 _).mpr (hI1.2 _ (mem_rng_of_mem_dom hI1.1.1.2 hkI1))
          exact GROUP_1.th35 hG hFkG hIkZ
      exact (hB _).mpr ⟨inv_mem hG.1 _, F2, I2, hF2G, hI2Z, hF2len.trans hI2len.symm, hF2sub, hrev⟩
    have hAB : A ⊆ B := by
      intro x hxA
      have hxG : x ∈ G.carrier := hA x hxA
      have h1Z : FUNCT_3.one ∈ NUMBERS.INT := (INT_1.def2 _).mp (INT_1.natural_isInteger one_isNatural)
      refine (hB x).mpr ⟨hxG, FINSEQ_1.singletonSeq x, FINSEQ_1.singletonSeq FUNCT_3.one,
        ⟨FINSEQ_1.singletonSeq_isFinSequence x, by rw [rng_singletonSeq]; intro y hy; exact (TARSKI.def1 x y).mp hy ▸ hxG⟩,
        ⟨FINSEQ_1.singletonSeq_isFinSequence FUNCT_3.one, by rw [rng_singletonSeq]; intro y hy; exact (TARSKI.def1 _ y).mp hy ▸ h1Z⟩,
        by rw [len_singletonSeq, len_singletonSeq],
        by rw [rng_singletonSeq]; intro y hy; exact (TARSKI.def1 x y).mp hy ▸ hxA, ?_⟩
      rw [th22, th9 hG.1 (elem_mem hG.1 (GROUP_1.pow_isElement hG.1 hxG (INT_1.natural_isInteger one_isNatural))),
          GROUP_1.pow_nat one_isNatural]
      have h1 : FUNCT_3.one = XCMPLX_0.add (∅ : TarskiSet.{u}) FUNCT_3.one := by
        rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal ORDINAL1.empty_isNatural))
              (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural)),
            add_zero_c (XREAL_0.real_isComplex (XREAL_0.natural_isReal one_isNatural))]
      rw [h1, GROUP_1.power_succ hG.1 hxG ORDINAL1.empty_isNatural, GROUP_1.power_zero hG.1 hxG, one_mul hG hxG]
    let K := GROUP_2.mkSubgroup hG hBsub hBne hBmul hBinv
    have hK : GROUP_2.isSubgroup K G := GROUP_2.mkSubgroup_isSubgroup hG hBsub hBne hBmul hBinv
    have hsub : (gr hG hA).carrier ⊆ B := (gr_minimal hG hA hK hAB).2.2.1
    exact ((hB a).mp (hsub a ha)).2
  · rintro ⟨F, I, hF, hI, hlen, hrng, rfl⟩
    exact th20 hG (gr_isSubgroup hG hA) hF hI hlen (fun x hx => gr_contains hG hA x (hrng x hx))

/-- Mizar `GROUP_4:29`: `a ∈ A → a ∈ gr A`. -/
theorem th29 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A a : TarskiSet.{u}} (hA : A ⊆ G.carrier) (ha : a ∈ A) :
    a ∈ (gr hG hA).carrier :=
  gr_contains hG hA a ha

/-- Mizar `GROUP_4:30`: `gr ∅ = (1).G`. -/
theorem th30 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    gr hG (XBOOLE_1.th2 : (∅ : TarskiSet.{u}) ⊆ G.carrier) = GROUP_2.trivialSubgroup hG := by
  exact (gr_unique hG XBOOLE_1.th2 (GROUP_2.trivialSubgroup_isSubgroup hG) XBOOLE_1.th2
    (fun K hK _ => GROUP_2.th65 hG hK)).symm

/-- Mizar `GROUP_4:31`: `gr (carr H) = H`. -/
theorem th31 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_2.isSubgroup H G) :
    gr hG hH.2.2.1 = H :=
  (gr_unique hG hH.2.2.1 hH (fun _ h => h) (fun _K hK hHK => GROUP_2.th57 hH hK hHK)).symm

/-- Mizar `GROUP_4:32`: `A ⊆ B → gr A is Subgroup of gr B`. -/
theorem th32 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A B : TarskiSet.{u}} (hA : A ⊆ G.carrier) (hB : B ⊆ G.carrier) (hAB : A ⊆ B) :
    GROUP_2.isSubgroup (gr hG hA) (gr hG hB) :=
  gr_minimal hG hA (gr_isSubgroup hG hB) (fun x hx => gr_contains hG hB x (hAB x hx))

/-- Mizar `GROUP_4:33`: `gr (A ∩ B) is Subgroup of gr A /\ gr B`. -/
theorem th33 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A B : TarskiSet.{u}} (hA : A ⊆ G.carrier) (hB : B ⊆ G.carrier) :
    GROUP_2.isSubgroup (gr hG (fun x hx => hA x ((XBOOLE_0.def4 A B x).mp hx).1))
      (GROUP_2.subMeet hG (gr_isSubgroup hG hA) (gr_isSubgroup hG hB)) := by
  refine gr_minimal hG _ (GROUP_2.subMeet_isSubgroup hG (gr_isSubgroup hG hA) (gr_isSubgroup hG hB)) ?_
  intro x hx
  rw [GROUP_2.subMeet_carrier, XBOOLE_0.def4]
  rcases (XBOOLE_0.def4 A B x).mp hx with ⟨hxA, hxB⟩
  exact ⟨gr_contains hG hA x hxA, gr_contains hG hB x hxB⟩

/-- Mizar `GROUP_4:34`: `(gr A).carrier = meet {B : ∃ H subgroup of G, B = H.carrier ∧ A ⊆ H.carrier}`. -/
theorem th34 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier) :
    (gr hG hA).carrier =
      SETFAM_1.meet (Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool G.carrier)
        (fun B => ∃ K, GROUP_2.isSubgroup K G ∧ B = K.carrier ∧ A ⊆ K.carrier))) := by
  let X := Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool G.carrier)
    (fun B => ∃ K, GROUP_2.isSubgroup K G ∧ B = K.carrier ∧ A ⊆ K.carrier))
  have hX : ∀ B, B ∈ X ↔ B ∈ ZFMISC_1.bool G.carrier ∧ ∃ K, GROUP_2.isSubgroup K G ∧ B = K.carrier ∧ A ⊆ K.carrier :=
    Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.bool G.carrier)
      (fun B => ∃ K, GROUP_2.isSubgroup K G ∧ B = K.carrier ∧ A ⊆ K.carrier))
  have hgrX : (gr hG hA).carrier ∈ X :=
    (hX _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (gr_isSubgroup hG hA).2.2.1, gr hG hA, gr_isSubgroup hG hA, rfl, gr_contains hG hA⟩
  have hXne : X ≠ ∅ := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ hgrX)
  apply eq_of_sub
  · intro x hx
    refine (SETFAM_1.def1 hXne).mpr fun B hBX => ?_
    rcases ((hX B).mp hBX).2 with ⟨_K, hK, rfl, hAK⟩
    exact (gr_minimal hG hA hK hAK).2.2.1 x hx
  · intro _x hx
    exact (SETFAM_1.def1 hXne).mp hx (gr hG hA).carrier hgrX

/-- Mizar `GROUP_4:35`: `gr A = gr (A \ {1_G})`. -/
theorem th35 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier) :
    gr hG hA = gr hG (fun x hx => hA x ((XBOOLE_0.def5 A (TARSKI.singleton (GROUP_1.oneG G)) x).mp hx).1) := by
  have hsub1 : A \ TARSKI.singleton (GROUP_1.oneG G) ⊆ A := fun x hx => ((XBOOLE_0.def5 _ _ x).mp hx).1
  have hle1 : GROUP_2.isSubgroup (gr hG (fun x hx => hA x (hsub1 x hx))) (gr hG hA) :=
    th32 hG _ hA hsub1
  have hA_in : A ⊆ (gr hG (fun x hx => hA x (hsub1 x hx))).carrier := by
    intro x hxA
    by_cases hx1 : x = GROUP_1.oneG G
    · subst hx1; exact GROUP_2.th46 hG (gr_isSubgroup hG _)
    · exact gr_contains hG _ x ((XBOOLE_0.def5 _ _ x).mpr ⟨hxA, fun h => hx1 ((TARSKI.def1 _ x).mp h)⟩)
  have hle2 : GROUP_2.isSubgroup (gr hG hA) (gr hG (fun x hx => hA x (hsub1 x hx))) :=
    gr_minimal hG hA (gr_isSubgroup hG _) hA_in
  exact GROUP_2.th59 (gr_isSubgroup hG hA) (gr_isSubgroup hG _) (eq_of_sub hle2.2.2.1 hle1.2.2.1)

/-! ## Generating Elements, Maximal Subgroups, Frattini Subgroup `Phi(G)` (`Def5`–`Def7`, `Th36`–`Th42`) -/

/-- Mizar `GROUP_4:def 5`: `a` is generating in `G` (i.e. non-Frattini element). -/
def isGenerating {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (a : TarskiSet.{u}) : Prop :=
  ∃ A, ∃ hA : A ⊆ G.carrier, gr hG hA = G ∧
    gr hG (fun x hx => hA x ((XBOOLE_0.def5 A (TARSKI.singleton a) x).mp hx).1) ≠ G

/-- Mizar `GROUP_4:36`: `1_G` is non-generating. -/
theorem th36 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    ¬ isGenerating hG (GROUP_1.oneG G) := by
  rintro ⟨A, hA, hgr, hne⟩
  exact hne ((th35 hG hA).symm.trans hgr)

/-- Mizar `GROUP_4:def 6`: `H` is a maximal subgroup of `G`. -/
def isMaximal (G H : ALGSTR_0.MultMagma.{u}) : Prop :=
  GROUP_2.isSubgroup H G ∧ H ≠ G ∧
  ∀ K, GROUP_2.isSubgroup K G → H ≠ K → GROUP_2.isSubgroup H K → K = G

/-- Mizar `GROUP_4:37`: `H` maximal and `a ∉ H → gr (H.carrier ∪ {a}) = G`. -/
theorem th37 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hmax : isMaximal G H) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) (haH : a ∉ H.carrier) :
    gr hG (fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim (hmax.1.2.2.1 x) (fun h => (TARSKI.def1 a x).mp h ▸ ha)) = G := by
  let K := gr hG (fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim (hmax.1.2.2.1 x) (fun h => (TARSKI.def1 a x).mp h ▸ ha))
  have hK : GROUP_2.isSubgroup K G := gr_isSubgroup hG _
  have hHK : GROUP_2.isSubgroup H K :=
    GROUP_2.th57 hmax.1 hK (fun x hxH => gr_contains hG _ x ((XBOOLE_0.def3 _ _ x).mpr (Or.inl hxH)))
  have hne : H ≠ K := fun heq =>
    haH (heq ▸ gr_contains hG _ a ((XBOOLE_0.def3 _ _ a).mpr (Or.inr ((TARSKI.def1 a a).mpr rfl))))
  exact hmax.2.2 K hK hne hHK

theorem phi_exists {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    ∃ H, GROUP_2.isSubgroup H G ∧
      ((∃ M, isMaximal G M) →
        H.carrier = SETFAM_1.meet (Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool G.carrier)
          (fun A => ∃ K, GROUP_2.isSubgroup K G ∧ A = K.carrier ∧ isMaximal G K)))) ∧
      ((¬ ∃ M, isMaximal G M) → H = G) := by
  by_cases hex : ∃ M, isMaximal G M
  · obtain ⟨M, hM⟩ := hex
    obtain ⟨H, hH, hHcar⟩ := sch_MeetSbgEx hG (fun K => isMaximal G K) ⟨M, hM.1, hM⟩
    exact ⟨H, hH, fun _ => hHcar, fun hno => absurd ⟨M, hM⟩ hno⟩
  · exact ⟨G, GROUP_2.th54 hG, fun h => absurd h hex, fun _ => rfl⟩

/-- Mizar `GROUP_4:def 7`: Frattini subgroup `Phi(G)`. -/
noncomputable def Phi {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) : ALGSTR_0.MultMagma.{u} :=
  Classical.choose (phi_exists hG)

theorem Phi_isSubgroup {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_2.isSubgroup (Phi hG) G :=
  (Classical.choose_spec (phi_exists hG)).1

/-- Mizar `GROUP_4:38`: if a maximal subgroup exists, `a ∈ Phi(G) ↔ ∀ M maximal, a ∈ M`. -/
theorem th38 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hex : ∃ M, isMaximal G M) {a : TarskiSet.{u}} :
    a ∈ (Phi hG).carrier ↔ ∀ M, isMaximal G M → a ∈ M.carrier := by
  have hcar := (Classical.choose_spec (phi_exists hG)).2.1 hex
  let X := Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool G.carrier)
    (fun B => ∃ K, GROUP_2.isSubgroup K G ∧ B = K.carrier ∧ isMaximal G K))
  have hX : ∀ B, B ∈ X ↔ B ∈ ZFMISC_1.bool G.carrier ∧ ∃ K, GROUP_2.isSubgroup K G ∧ B = K.carrier ∧ isMaximal G K :=
    Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.bool G.carrier)
      (fun B => ∃ K, GROUP_2.isSubgroup K G ∧ B = K.carrier ∧ isMaximal G K))
  rcases hex with ⟨M0, hM0⟩
  have hM0X : M0.carrier ∈ X := (hX M0.carrier).mpr ⟨(ZFMISC_1.def1 _ _).mpr hM0.1.2.2.1, M0, hM0.1, rfl, hM0⟩
  have hXne : X ≠ ∅ := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ hM0X)
  unfold Phi; rw [hcar, SETFAM_1.def1 hXne]
  constructor
  · intro h M hM
    exact h M.carrier ((hX M.carrier).mpr ⟨(ZFMISC_1.def1 _ _).mpr hM.1.2.2.1, M, hM.1, rfl, hM⟩)
  · intro h B hBX
    rcases ((hX B).mp hBX).2 with ⟨K, _, rfl, hKmax⟩
    exact h K hKmax

/-- Mizar `GROUP_4:39`: if `G` has no maximal subgroup, `a ∈ G → a ∈ Phi(G)`. -/
theorem th39 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hno : ∀ M, ¬ isMaximal G M) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    a ∈ (Phi hG).carrier := by
  have heq : Phi hG = G := (Classical.choose_spec (phi_exists hG)).2.2 (fun ⟨M, hM⟩ => hno M hM)
  exact heq.symm ▸ ha

/-- Mizar `GROUP_4:40`: `M` maximal → `Phi(G) is Subgroup of M`. -/
theorem th40 {G M : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hM : isMaximal G M) :
    GROUP_2.isSubgroup (Phi hG) M :=
  GROUP_2.th57 (Phi_isSubgroup hG) hM.1 (fun _x hx => (th38 hG ⟨M, hM⟩).mp hx M hM)

/-- Mizar `GROUP_4:41`: `(Phi G).carrier = {a ∈ G : ¬ isGenerating G a}` (via Zorn's Lemma). -/
theorem th41 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    (Phi hG).carrier =
      Classical.choose (XBOOLE_0.sch_separation G.carrier (fun a => ¬ isGenerating hG a)) := by
  have hS := Classical.choose_spec (XBOOLE_0.sch_separation G.carrier (fun a => ¬ isGenerating hG a))
  apply TARSKI.extensionality; intro a
  rw [hS]
  constructor
  · intro haPhi
    have haG : a ∈ G.carrier := (Phi_isSubgroup hG).2.2.1 a haPhi
    refine ⟨haG, fun hgen => ?_⟩
    rcases hgen with ⟨B, hB, hgrB, hgrMne⟩
    let M := B \ TARSKI.singleton a
    have hMsub : M ⊆ G.carrier := fun x hx => hB x ((XBOOLE_0.def5 _ _ x).mp hx).1
    have hanotgrM : a ∉ (gr hG hMsub).carrier := by
      intro haIn
      have hBin : B ⊆ (gr hG hMsub).carrier := by
        intro x hxB
        by_cases hxa : x = a
        · exact hxa ▸ haIn
        · exact gr_contains hG hMsub x ((XBOOLE_0.def5 _ _ x).mpr ⟨hxB, fun h => hxa ((TARSKI.def1 a x).mp h)⟩)
      have hle := gr_minimal hG hB (gr_isSubgroup hG hMsub) hBin
      rw [hgrB] at hle
      exact hgrMne (GROUP_2.th59 (gr_isSubgroup hG hMsub) (GROUP_2.th54 hG)
        (eq_of_sub (gr_isSubgroup hG hMsub).2.2.1 hle.2.2.1))
    -- Zorn's Lemma on X = { K.carrier : K subgroup of G, M ⊆ K.carrier, a ∉ K.carrier }
    obtain ⟨X, hX⟩ := XBOOLE_0.sch_separation (ZFMISC_1.bool G.carrier)
      (fun C => ∃ K, GROUP_2.isSubgroup K G ∧ C = K.carrier ∧ M ⊆ K.carrier ∧ a ∉ K.carrier)
    have hgrMX : (gr hG hMsub).carrier ∈ X :=
      (hX _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (gr_isSubgroup hG hMsub).2.2.1,
        gr hG hMsub, gr_isSubgroup hG hMsub, rfl, gr_contains hG hMsub, hanotgrM⟩
    have hXne : X ≠ ∅ := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ hgrMX)
    have hZorn : ∀ Z, Z ≠ (∅ : TarskiSet.{u}) → Z ⊆ X → ORDINAL1.isCLinear Z → TARSKI.union Z ∈ X := by
      intro Z hZne hZX hZlin
      let U := TARSKI.union Z
      obtain ⟨C0, hC0Z⟩ := XBOOLE_0.th7 hZne
      rcases ((hX C0).mp (hZX C0 hC0Z)).2 with ⟨K0, hK0, rfl, hMK0, _⟩
      have hUsub : U ⊆ G.carrier := by
        intro x hxU
        rcases (TARSKI.union_iff Z x).mp hxU with ⟨C, hxC, hCZ⟩
        exact (ZFMISC_1.def1 _ _).mp ((hX C).mp (hZX C hCZ)).1 x hxC
      have hUne : U ≠ ∅ := fun h =>
        (XBOOLE_0.empty_iff (GROUP_1.oneG G)).mp
          (h ▸ (TARSKI.union_iff Z _).mpr ⟨K0.carrier, GROUP_2.th46 hG hK0, hC0Z⟩)
      have hUmul : ∀ x y, x ∈ U → y ∈ U → ALGSTR_0.mul G x y ∈ U := by
        intro x y hxU hyU
        rcases (TARSKI.union_iff Z x).mp hxU with ⟨Cx, hxC, hCxZ⟩
        rcases (TARSKI.union_iff Z y).mp hyU with ⟨Cy, hyC, hCyZ⟩
        rcases hZlin Cx Cy hCxZ hCyZ with hsub | hsub
        · rcases ((hX Cy).mp (hZX Cy hCyZ)).2 with ⟨Ky, hKy, rfl, _, _⟩
          exact (TARSKI.union_iff Z _).mpr ⟨Ky.carrier, GROUP_2.th50 hG.1 hKy (hsub x hxC) hyC, hCyZ⟩
        · rcases ((hX Cx).mp (hZX Cx hCxZ)).2 with ⟨Kx, hKx, rfl, _, _⟩
          exact (TARSKI.union_iff Z _).mpr ⟨Kx.carrier, GROUP_2.th50 hG.1 hKx hxC (hsub y hyC), hCxZ⟩
      have hUinv : ∀ x, x ∈ U → GROUP_1.invG G x ∈ U := by
        intro x hxU
        rcases (TARSKI.union_iff Z x).mp hxU with ⟨Cx, hxC, hCxZ⟩
        rcases ((hX Cx).mp (hZX Cx hCxZ)).2 with ⟨Kx, hKx, rfl, _, _⟩
        exact (TARSKI.union_iff Z _).mpr ⟨Kx.carrier, GROUP_2.th51 hG hKx hxC, hCxZ⟩
      have hMU : M ⊆ U := fun x hxM => (TARSKI.union_iff Z x).mpr ⟨K0.carrier, hMK0 x hxM, hC0Z⟩
      have hanotU : a ∉ U := by
        intro haU
        rcases (TARSKI.union_iff Z a).mp haU with ⟨Ca, haCa, hCaZ⟩
        rcases ((hX Ca).mp (hZX Ca hCaZ)).2 with ⟨Ka, _, rfl, _, haNot⟩
        exact haNot haCa
      let KU := GROUP_2.mkSubgroup hG hUsub hUne hUmul hUinv
      have hUX : U ∈ X := (hX U).mpr ⟨(ZFMISC_1.def1 _ _).mpr hUsub, KU,
        GROUP_2.mkSubgroup_isSubgroup hG hUsub hUne hUmul hUinv, rfl, hMU, hanotU⟩
      exact hUX
    obtain ⟨Y, hYX, hYmax⟩ := ORDERS_1.th67 hXne hZorn
    rcases ((hX Y).mp hYX).2 with ⟨K, hK, rfl, hMK, hanotK⟩
    have hKmax : isMaximal G K := by
      refine ⟨hK, fun hKG => hanotK (hKG.symm ▸ haG), fun L hL hKL hKLsub => ?_⟩
      by_cases haL : a ∈ L.carrier
      · have hBL : B ⊆ L.carrier := by
          intro x hxB
          by_cases hxa : x = a
          · exact hxa ▸ haL
          · exact hKLsub.2.2.1 x (hMK x ((XBOOLE_0.def5 _ _ x).mpr ⟨hxB, fun h => hxa ((TARSKI.def1 a x).mp h)⟩))
        have hGL := gr_minimal hG hB hL hBL
        rw [hgrB] at hGL
        exact GROUP_2.th59 hL (GROUP_2.th54 hG) (eq_of_sub hL.2.2.1 hGL.2.2.1)
      · have hLX : L.carrier ∈ X :=
          (hX L.carrier).mpr ⟨(ZFMISC_1.def1 _ _).mpr hL.2.2.1, L, hL, rfl,
            fun x hxM => hKLsub.2.2.1 x (hMK x hxM), haL⟩
        have hKL_eq : K.carrier = L.carrier :=
          Classical.byContradiction fun hne => hYmax L.carrier hLX (fun h => hne h.symm) hKLsub.2.2.1
        exact absurd (GROUP_2.th59 hK hL hKL_eq) hKL
    exact hanotK ((th38 hG ⟨K, hKmax⟩).mp haPhi K hKmax)
  · rintro ⟨haG, hnogen⟩
    by_cases hex : ∃ M, isMaximal G M
    · refine (th38 hG hex).mpr fun M hM => ?_
      refine Classical.byContradiction fun hanotM => ?_
      have hgr1 := th37 hG hM haG hanotM
      have hdiff_eq : (M.carrier ∪ TARSKI.singleton a) \ TARSKI.singleton a = M.carrier := by
        apply TARSKI.extensionality; intro x
        rw [XBOOLE_0.def5, XBOOLE_0.def3, TARSKI.def1]
        constructor
        · rintro ⟨hxM | rfl, hne⟩
          · exact hxM
          · exact absurd rfl hne
        · intro hxM
          exact ⟨Or.inl hxM, fun hxa => hanotM (hxa ▸ hxM)⟩
      have hsubU : M.carrier ∪ TARSKI.singleton a ⊆ G.carrier := fun x hx =>
        ((XBOOLE_0.def3 _ _ x).mp hx).elim (hM.1.2.2.1 x) (fun h => (TARSKI.def1 a x).mp h ▸ haG)
      refine hnogen ⟨M.carrier ∪ TARSKI.singleton a, hsubU, hgr1, ?_⟩
      intro hgrD
      have hsubD : (M.carrier ∪ TARSKI.singleton a) \ TARSKI.singleton a ⊆ G.carrier :=
        fun x hx => hsubU x ((XBOOLE_0.def5 _ _ x).mp hx).1
      have h1 : gr hG hsubD = M :=
        (gr_unique hG hsubD hM.1 (fun x hx => hdiff_eq ▸ hx)
          (fun _K hK hDK => GROUP_2.th57 hM.1 hK (fun x hx => hDK x (hdiff_eq.symm ▸ hx)))).symm
      exact hM.2.1 (h1.symm.trans hgrD)
    · exact th39 hG (fun M hM => hex ⟨M, hM⟩) haG

/-- Mizar `GROUP_4:42`: `a ∈ Phi(G) ↔ ¬ isGenerating G a`. -/
theorem th42 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    a ∈ (Phi hG).carrier ↔ ¬ isGenerating hG a := by
  rw [th41 hG, Classical.choose_spec (XBOOLE_0.sch_separation G.carrier (fun x => ¬ isGenerating hG x))]
  exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩

/-! ## Product of Subgroups `H1 * H2` (`Def8`, `Th43`–`Th48`) -/

/-- Mizar `GROUP_4:def 8`: `H1 * H2 = carr H1 * carr H2`. -/
noncomputable def subProd (G H1 H2 : ALGSTR_0.MultMagma.{u}) : TarskiSet.{u} :=
  GROUP_2.setMul G H1.carrier H2.carrier

/-- Mizar `GROUP_4:43`: `H1 * H2 = carr H1 * carr H2 ∧ H1 * H2 = H1 * carr H2 ∧ H1 * H2 = carr H1 * H2`. -/
theorem th43 (G H1 H2 : ALGSTR_0.MultMagma.{u}) :
    subProd G H1 H2 = GROUP_2.setMul G H1.carrier H2.carrier ∧
    subProd G H1 H2 = GROUP_2.subSetMul G H1 H2.carrier ∧
    subProd G H1 H2 = GROUP_2.setSubMul G H1.carrier H2 :=
  ⟨rfl, rfl, rfl⟩

/-- Mizar `GROUP_4:44`: `(H1 * H2) * H3 = H1 * (H2 * H3)`. -/
theorem th44 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (H1 H2 H3 : ALGSTR_0.MultMagma.{u}) :
    GROUP_2.setSubMul G (subProd G H1 H2) H3 = GROUP_2.subSetMul G H1 (subProd G H2 H3) :=
  GROUP_2.th10 hG.1 hG.2.2 H1.carrier H2.carrier H3.carrier

/-- Mizar `GROUP_4:45`: `(a * H1) * H2 = a * (H1 * H2)`. -/
theorem th45 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (H1 H2 : ALGSTR_0.MultMagma.{u}) (a : TarskiSet.{u}) :
    GROUP_2.setSubMul G (GROUP_2.lCoset G a H1) H2 = GROUP_2.lMul G a (subProd G H1 H2) :=
  GROUP_2.th10 hG.1 hG.2.2 (TARSKI.singleton a) H1.carrier H2.carrier

/-- Mizar `GROUP_4:46`: `(H1 * H2) * a = H1 * (H2 * a)`. -/
theorem th46 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (H1 H2 : ALGSTR_0.MultMagma.{u}) (a : TarskiSet.{u}) :
    GROUP_2.rMul G (subProd G H1 H2) a = GROUP_2.subSetMul G H1 (GROUP_2.rCoset G H2 a) :=
  GROUP_2.th10 hG.1 hG.2.2 H1.carrier H2.carrier (TARSKI.singleton a)

/-- Mizar `GROUP_4:47`: `(A * H1) * H2 = A * (H1 * H2)`. -/
theorem th47 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (H1 H2 : ALGSTR_0.MultMagma.{u}) (A : TarskiSet.{u}) :
    GROUP_2.setSubMul G (GROUP_2.setSubMul G A H1) H2 = GROUP_2.setMul G A (subProd G H1 H2) :=
  GROUP_2.th10 hG.1 hG.2.2 A H1.carrier H2.carrier

/-- Mizar `GROUP_4:48`: `(H1 * H2) * A = H1 * (H2 * A)`. -/
theorem th48 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (H1 H2 : ALGSTR_0.MultMagma.{u}) (A : TarskiSet.{u}) :
    GROUP_2.setMul G (subProd G H1 H2) A = GROUP_2.subSetMul G H1 (GROUP_2.subSetMul G H2 A) :=
  GROUP_2.th10 hG.1 hG.2.2 H1.carrier H2.carrier A

/-! ## Join of Subgroups `H1 "\/" H2` (`Def9`, `Th49`–`Th68`) -/

/-- Mizar `GROUP_4:def 9`: `H1 "\/" H2 = gr (carr H1 ∪ carr H2)`. -/
noncomputable def subJoin {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G) : ALGSTR_0.MultMagma.{u} :=
  gr hG (fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim (h1.2.2.1 x) (h2.2.2.1 x))

theorem subJoin_isSubgroup {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G) :
    GROUP_2.isSubgroup (subJoin hG h1 h2) G :=
  gr_isSubgroup hG _

/-- Mizar `GROUP_4:49`: `a ∈ H1 "\/" H2 ↔ ∃ F I, len F = len I ∧ rng F ⊆ H1 ∪ H2 ∧ Product (F |^ I) = a`. -/
theorem th49 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G) {a : TarskiSet.{u}} :
    a ∈ (subJoin hG h1 h2).carrier ↔
      ∃ F I, FINSEQ_1.isFinSequenceOf G.carrier F ∧ FINSEQ_1.isFinSequenceOf NUMBERS.INT I ∧
        FINSEQ_1.len F = FINSEQ_1.len I ∧ RELAT_1.rng F ⊆ H1.carrier ∪ H2.carrier ∧
        Product G (powSeq G F I) = a :=
  th28 hG _

/-- Mizar `GROUP_4:50`: `H1 "\/" H2 = gr (H1 * H2)`. -/
theorem th50 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G) :
    subJoin hG h1 h2 = gr hG (GROUP_2.setMul_sub G H1.carrier H2.carrier) := by
  have hUsub : H1.carrier ∪ H2.carrier ⊆ subProd G H1 H2 := by
    intro x hx
    rcases (XBOOLE_0.def3 _ _ x).mp hx with hx1 | hx2
    · exact (GROUP_2.th8 hG.1).mpr ⟨x, GROUP_1.oneG G, h1.2.2.1 x hx1, one_mem hG.1,
        (mul_one hG (h1.2.2.1 x hx1)).symm, hx1, GROUP_2.th46 hG h2⟩
    · exact (GROUP_2.th8 hG.1).mpr ⟨GROUP_1.oneG G, x, one_mem hG.1, h2.2.2.1 x hx2,
        (one_mul hG (h2.2.2.1 x hx2)).symm, GROUP_2.th46 hG h1, hx2⟩
  have hPsub : subProd G H1 H2 ⊆ (subJoin hG h1 h2).carrier := by
    intro x hx
    rcases (GROUP_2.th8 hG.1).mp hx with ⟨a, b, _, _, rfl, ha1, hb2⟩
    exact GROUP_2.th50 hG.1 (subJoin_isSubgroup hG h1 h2)
      (gr_contains hG _ a ((XBOOLE_0.def3 _ _ a).mpr (Or.inl ha1)))
      (gr_contains hG _ b ((XBOOLE_0.def3 _ _ b).mpr (Or.inr hb2)))
  have hle1 := th32 hG (fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim (h1.2.2.1 x) (h2.2.2.1 x)) (GROUP_2.setMul_sub G H1.carrier H2.carrier) hUsub
  have hle2 := gr_minimal hG (GROUP_2.setMul_sub G H1.carrier H2.carrier) (subJoin_isSubgroup hG h1 h2) hPsub
  exact GROUP_2.th59 (subJoin_isSubgroup hG h1 h2) (gr_isSubgroup hG _) (eq_of_sub hle1.2.2.1 hle2.2.2.1)

/-- Mizar `GROUP_4:51`: `H1 * H2 = H2 * H1 → (H1 "\/" H2).carrier = H1 * H2`. -/
theorem th51 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G)
    (hcomm : subProd G H1 H2 = subProd G H2 H1) :
    (subJoin hG h1 h2).carrier = subProd G H1 H2 := by
  have hPsubG : subProd G H1 H2 ⊆ G.carrier := GROUP_2.setMul_sub G H1.carrier H2.carrier
  have h1P : GROUP_1.oneG G ∈ subProd G H1 H2 :=
    (GROUP_2.th8 hG.1).mpr ⟨GROUP_1.oneG G, GROUP_1.oneG G, one_mem hG.1, one_mem hG.1,
      (mul_one hG (one_mem hG.1)).symm, GROUP_2.th46 hG h1, GROUP_2.th46 hG h2⟩
  have hPne : subProd G H1 H2 ≠ ∅ := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ h1P)
  have hPmul : ∀ x y, x ∈ subProd G H1 H2 → y ∈ subProd G H1 H2 → ALGSTR_0.mul G x y ∈ subProd G H1 H2 := by
    intro x y hx hy
    rcases (GROUP_2.th8 hG.1).mp hx with ⟨a1, b1, ha1G, hb1G, rfl, ha1, hb1⟩
    rcases (GROUP_2.th8 hG.1).mp hy with ⟨a2, b2, ha2G, hb2G, rfl, ha2, hb2⟩
    have hb1a2 : ALGSTR_0.mul G b1 a2 ∈ subProd G H1 H2 := by
      rw [hcomm]; exact (GROUP_2.th8 hG.1).mpr ⟨b1, a2, hb1G, ha2G, rfl, hb1, ha2⟩
    rcases (GROUP_2.th8 hG.1).mp hb1a2 with ⟨a3, b3, ha3G, hb3G, heq, ha3, hb3⟩
    refine (GROUP_2.th8 hG.1).mpr ⟨ALGSTR_0.mul G a1 a3, ALGSTR_0.mul G b3 b2,
      mul_mem hG.1 ha1G ha3G, mul_mem hG.1 hb3G hb2G, ?_,
      GROUP_2.th50 hG.1 h1 ha1 ha3, GROUP_2.th50 hG.1 h2 hb3 hb2⟩
    rw [mul_assoc hG ha1G hb1G (mul_mem hG.1 ha2G hb2G),
        ← mul_assoc hG hb1G ha2G hb2G, heq,
        mul_assoc hG ha3G hb3G hb2G,
        ← mul_assoc hG ha1G ha3G (mul_mem hG.1 hb3G hb2G)]
  have hPinv : ∀ x, x ∈ subProd G H1 H2 → GROUP_1.invG G x ∈ subProd G H1 H2 := by
    intro x hx
    rcases (GROUP_2.th8 hG.1).mp hx with ⟨a, b, haG, hbG, rfl, ha1, hb2⟩
    rw [inv_mul_rev hG haG hbG, hcomm]
    exact (GROUP_2.th8 hG.1).mpr ⟨GROUP_1.invG G b, GROUP_1.invG G a,
      inv_mem hG.1 b, inv_mem hG.1 a, rfl, GROUP_2.th51 hG h2 hb2, GROUP_2.th51 hG h1 ha1⟩
  let K := GROUP_2.mkSubgroup hG hPsubG hPne hPmul hPinv
  have hK : GROUP_2.isSubgroup K G := GROUP_2.mkSubgroup_isSubgroup hG hPsubG hPne hPmul hPinv
  rw [th50 hG h1 h2]
  have hEq : gr hG hPsubG = K := th31 hG hK
  exact congrArg (fun M => M.carrier) hEq

/-- Mizar `GROUP_4:52`: commutative group → `(H1 "\/" H2).carrier = H1 * H2`. -/
theorem th52 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hcomm : GROUP_1.isCommutative G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G) :
    (subJoin hG h1 h2).carrier = subProd G H1 H2 := by
  refine th51 hG h1 h2 ?_
  apply TARSKI.extensionality; intro x
  rw [subProd, subProd, GROUP_2.th8 hG.1, GROUP_2.th8 hG.1]
  constructor
  · rintro ⟨a, b, ha, hb, rfl, ha1, hb2⟩
    exact ⟨b, a, hb, ha, hcomm a b (mem_elem ha) (mem_elem hb), hb2, ha1⟩
  · rintro ⟨b, a, hb, ha, rfl, hb2, ha1⟩
    exact ⟨a, b, ha, hb, hcomm b a (mem_elem hb) (mem_elem ha), ha1, hb2⟩

/-- Mizar `GROUP_4:53`: `N1, N2` normal → `(N1 "\/" N2).carrier = N1 * N2`. -/
theorem th53 {G N1 N2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {h1 : GROUP_2.isSubgroup N1 G} {h2 : GROUP_2.isSubgroup N2 G}
    (hn1 : GROUP_3.isNormal hG N1 h1) :
    (subJoin hG h1 h2).carrier = subProd G N1 N2 :=
  th51 hG h1 h2 (((GROUP_3.th120 hG h1).mp hn1) N2.carrier h2.2.2.1).symm

/-- Mizar `GROUP_4:54`: `N1, N2` normal → `N1 "\/" N2` is normal. -/
theorem th54 {G N1 N2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {h1 : GROUP_2.isSubgroup N1 G} {h2 : GROUP_2.isSubgroup N2 G}
    (hn1 : GROUP_3.isNormal hG N1 h1) (hn2 : GROUP_3.isNormal hG N2 h2) :
    GROUP_3.isNormal hG (subJoin hG h1 h2) (subJoin_isSubgroup hG h1 h2) := by
  refine (GROUP_3.th117 hG (subJoin_isSubgroup hG h1 h2)).mpr fun a ha => ?_
  have hc : (subJoin hG h1 h2).carrier = subProd G N1 N2 := th53 hG hn1
  unfold GROUP_2.lCoset GROUP_2.rCoset GROUP_2.carr
  rw [hc]
  have h1a := (GROUP_3.th117 hG h1).mp hn1 a ha
  have h2a := (GROUP_3.th117 hG h2).mp hn2 a ha
  change GROUP_2.lMul G a (subProd G N1 N2) = GROUP_2.rMul G (subProd G N1 N2) a
  rw [← th45 hG N1 N2 a, h1a]
  unfold GROUP_2.setSubMul GROUP_2.rCoset GROUP_2.rMul GROUP_2.carr
  rw [GROUP_2.th10 hG.1 hG.2.2 N1.carrier (TARSKI.singleton a) N2.carrier]
  have h2a' : GROUP_2.setMul G (TARSKI.singleton a) N2.carrier = GROUP_2.setMul G N2.carrier (TARSKI.singleton a) := h2a
  rw [h2a', ← GROUP_2.th10 hG.1 hG.2.2 N1.carrier N2.carrier (TARSKI.singleton a)]
  rfl

/-- Mizar `GROUP_4:55`: `H "\/" H = H`. -/
theorem th55 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_2.isSubgroup H G) :
    subJoin hG hH hH = H := by
  refine GROUP_2.th59 (subJoin_isSubgroup hG hH hH) hH ?_
  have hle1 := gr_minimal hG (fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim (hH.2.2.1 x) (hH.2.2.1 x)) hH (fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim id id)
  have hle2 : H.carrier ⊆ (subJoin hG hH hH).carrier := fun x hx =>
    gr_contains hG _ x ((XBOOLE_0.def3 _ _ x).mpr (Or.inl hx))
  exact eq_of_sub hle1.2.2.1 hle2

/-- Mizar `GROUP_4:56`: `H1 "\/" H2 = H2 "\/" H1`. -/
theorem th56 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G) :
    subJoin hG h1 h2 = subJoin hG h2 h1 := by
  refine GROUP_2.th59 (subJoin_isSubgroup hG h1 h2) (subJoin_isSubgroup hG h2 h1) ?_
  have hle1 := gr_minimal hG (fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim (h1.2.2.1 x) (h2.2.2.1 x)) (subJoin_isSubgroup hG h2 h1)
    (fun x hx => gr_contains hG _ x ((XBOOLE_0.def3 _ _ x).mpr (((XBOOLE_0.def3 _ _ x).mp hx).symm)))
  have hle2 := gr_minimal hG (fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim (h2.2.2.1 x) (h1.2.2.1 x)) (subJoin_isSubgroup hG h1 h2)
    (fun x hx => gr_contains hG _ x ((XBOOLE_0.def3 _ _ x).mpr (((XBOOLE_0.def3 _ _ x).mp hx).symm)))
  exact eq_of_sub hle1.2.2.1 hle2.2.2.1

/-- Mizar `GROUP_4:60`: `H1 is Subgroup of H1 "\/" H2 ∧ H2 is Subgroup of H1 "\/" H2`. -/
theorem th60 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G) :
    GROUP_2.isSubgroup H1 (subJoin hG h1 h2) ∧ GROUP_2.isSubgroup H2 (subJoin hG h1 h2) :=
  ⟨GROUP_2.th57 h1 (subJoin_isSubgroup hG h1 h2) (fun x hx => gr_contains hG _ x ((XBOOLE_0.def3 _ _ x).mpr (Or.inl hx))),
   GROUP_2.th57 h2 (subJoin_isSubgroup hG h1 h2) (fun x hx => gr_contains hG _ x ((XBOOLE_0.def3 _ _ x).mpr (Or.inr hx)))⟩

/-- Mizar `GROUP_4:63`: `H1 ≤ H3 ∧ H2 ≤ H3 → H1 "\/" H2 ≤ H3`. -/
theorem th63 {G H1 H2 H3 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G) (h3 : GROUP_2.isSubgroup H3 G)
    (h13 : GROUP_2.isSubgroup H1 H3) (h23 : GROUP_2.isSubgroup H2 H3) :
    GROUP_2.isSubgroup (subJoin hG h1 h2) H3 :=
  gr_minimal hG _ h3 (fun x hx => ((XBOOLE_0.def3 _ _ x).mp hx).elim (h13.2.2.1 x) (h23.2.2.1 x))

/-- Mizar `GROUP_4:57`: `(H1 "\/" H2) "\/" H3 = H1 "\/" (H2 "\/" H3)`. -/
theorem th57 {G H1 H2 H3 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G) (h3 : GROUP_2.isSubgroup H3 G) :
    subJoin hG (subJoin_isSubgroup hG h1 h2) h3 = subJoin hG h1 (subJoin_isSubgroup hG h2 h3) := by
  have h12 := subJoin_isSubgroup hG h1 h2
  have h23 := subJoin_isSubgroup hG h2 h3
  have hL := subJoin_isSubgroup hG h12 h3
  have hR := subJoin_isSubgroup hG h1 h23
  have h1R : GROUP_2.isSubgroup H1 (subJoin hG h1 h23) := (th60 hG h1 h23).1
  have h2R : GROUP_2.isSubgroup H2 (subJoin hG h1 h23) :=
    GROUP_2.th57 h2 hR (fun x hx => (th60 hG h1 h23).2.2.2.1 x ((th60 hG h2 h3).1.2.2.1 x hx))
  have h3R : GROUP_2.isSubgroup H3 (subJoin hG h1 h23) :=
    GROUP_2.th57 h3 hR (fun x hx => (th60 hG h1 h23).2.2.2.1 x ((th60 hG h2 h3).2.2.2.1 x hx))
  have hLR := th63 hG h12 h3 hR (th63 hG h1 h2 hR h1R h2R) h3R
  have h1L : GROUP_2.isSubgroup H1 (subJoin hG h12 h3) :=
    GROUP_2.th57 h1 hL (fun x hx => (th60 hG h12 h3).1.2.2.1 x ((th60 hG h1 h2).1.2.2.1 x hx))
  have h2L : GROUP_2.isSubgroup H2 (subJoin hG h12 h3) :=
    GROUP_2.th57 h2 hL (fun x hx => (th60 hG h12 h3).1.2.2.1 x ((th60 hG h1 h2).2.2.2.1 x hx))
  have h3L : GROUP_2.isSubgroup H3 (subJoin hG h12 h3) := (th60 hG h12 h3).2
  have hRL := th63 hG h1 h23 hL h1L (th63 hG h2 h3 hL h2L h3L)
  exact GROUP_2.th59 hL hR (eq_of_sub hLR.2.2.1 hRL.2.2.1)

/-- Mizar `GROUP_4:58`: `(1).G "\/" H = H ∧ H "\/" (1).G = H`. -/
theorem th58 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_2.isSubgroup H G) :
    subJoin hG (GROUP_2.trivialSubgroup_isSubgroup hG) hH = H ∧
    subJoin hG hH (GROUP_2.trivialSubgroup_isSubgroup hG) = H := by
  have h1 : subJoin hG (GROUP_2.trivialSubgroup_isSubgroup hG) hH = H := by
    have hle1 := th63 hG (GROUP_2.trivialSubgroup_isSubgroup hG) hH hH (GROUP_2.th65 hG hH) (GROUP_2.th54 (GROUP_2.isSubgroup_isGroup hG hH))
    have hle2 := (th60 hG (GROUP_2.trivialSubgroup_isSubgroup hG) hH).2
    exact GROUP_2.th59 (subJoin_isSubgroup hG _ _) hH (eq_of_sub hle1.2.2.1 hle2.2.2.1)
  exact ⟨h1, (th56 hG hH (GROUP_2.trivialSubgroup_isSubgroup hG)).trans h1⟩

/-- Mizar `GROUP_4:59`: `(Omega).G "\/" H = (Omega).G ∧ H "\/" (Omega).G = (Omega).G`. -/
theorem th59 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_2.isSubgroup H G) :
    subJoin hG (GROUP_2.th54 hG) hH = G ∧ subJoin hG hH (GROUP_2.th54 hG) = G := by
  have h1 : subJoin hG (GROUP_2.th54 hG) hH = G :=
    GROUP_2.th59 (subJoin_isSubgroup hG _ _) (GROUP_2.th54 hG)
      (eq_of_sub (subJoin_isSubgroup hG _ _).2.2.1 (th60 hG (GROUP_2.th54 hG) hH).1.2.2.1)
  exact ⟨h1, (th56 hG hH (GROUP_2.th54 hG)).trans h1⟩

/-- Mizar `GROUP_4:61`: `H1 is Subgroup of H2 ↔ H1 "\/" H2 = H2`. -/
theorem th61 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G) :
    GROUP_2.isSubgroup H1 H2 ↔ subJoin hG h1 h2 = H2 := by
  constructor
  · intro h12
    have hle1 := th63 hG h1 h2 h2 h12 (GROUP_2.th54 (GROUP_2.isSubgroup_isGroup hG h2))
    have hle2 := (th60 hG h1 h2).2
    exact GROUP_2.th59 (subJoin_isSubgroup hG h1 h2) h2 (eq_of_sub hle1.2.2.1 hle2.2.2.1)
  · intro heq
    exact heq ▸ (th60 hG h1 h2).1

/-- Mizar `GROUP_4:62`: `H1 ≤ H2 → H1 ≤ H2 "\/" H3`. -/
theorem th62 {G H1 H2 H3 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G) (h3 : GROUP_2.isSubgroup H3 G)
    (h12 : GROUP_2.isSubgroup H1 H2) :
    GROUP_2.isSubgroup H1 (subJoin hG h2 h3) :=
  GROUP_2.th57 h1 (subJoin_isSubgroup hG h2 h3)
    (fun x hx => (th60 hG h2 h3).1.2.2.1 x (h12.2.2.1 x hx))

/-- Mizar `GROUP_4:64`: `H1 ≤ H2 → H1 "\/" H3 ≤ H2 "\/" H3`. -/
theorem th64 {G H1 H2 H3 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G) (h3 : GROUP_2.isSubgroup H3 G)
    (h12 : GROUP_2.isSubgroup H1 H2) :
    GROUP_2.isSubgroup (subJoin hG h1 h3) (subJoin hG h2 h3) :=
  th63 hG h1 h3 (subJoin_isSubgroup hG h2 h3) (th62 hG h1 h2 h3 h12) (th60 hG h2 h3).2

/-- Mizar `GROUP_4:65`: `H1 /\ H2 ≤ H1 "\/" H2`. -/
theorem th65 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G) :
    GROUP_2.isSubgroup (GROUP_2.subMeet hG h1 h2) (subJoin hG h1 h2) :=
  GROUP_2.th57 (GROUP_2.subMeet_isSubgroup hG h1 h2) (subJoin_isSubgroup hG h1 h2)
    (fun x hx => (th60 hG h1 h2).1.2.2.1 x ((XBOOLE_0.def4 _ _ x).mp (GROUP_2.subMeet_carrier hG h1 h2 ▸ hx)).1)

/-- Mizar `GROUP_4:66`: `(H1 /\ H2) "\/" H2 = H2`. -/
theorem th66 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G) :
    subJoin hG (GROUP_2.subMeet_isSubgroup hG h1 h2) h2 = H2 :=
  (th61 hG (GROUP_2.subMeet_isSubgroup hG h1 h2) h2).mp (GROUP_2.th88 hG h1 h2).2

/-- Mizar `GROUP_4:67`: `H1 /\ (H1 "\/" H2) = H1`. -/
theorem th67 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G) :
    GROUP_2.subMeet hG h1 (subJoin_isSubgroup hG h1 h2) = H1 :=
  GROUP_2.th59 (GROUP_2.subMeet_isSubgroup hG h1 (subJoin_isSubgroup hG h1 h2)) h1
    (eq_of_sub (fun x hx => ((XBOOLE_0.def4 _ _ x).mp (GROUP_2.subMeet_carrier hG _ _ ▸ hx)).1)
      (fun x hx => GROUP_2.subMeet_carrier hG _ _ ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hx, (th60 hG h1 h2).1.2.2.1 x hx⟩))

/-- Mizar `GROUP_4:68`: `H1 "\/" H2 = H2 ↔ H1 /\ H2 = H1`. -/
theorem th68 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G) :
    subJoin hG h1 h2 = H2 ↔ GROUP_2.subMeet hG h1 h2 = H1 := by
  rw [← th61 hG h1 h2]
  constructor
  · intro h12
    exact GROUP_2.th59 (GROUP_2.subMeet_isSubgroup hG h1 h2) h1
      (eq_of_sub (fun x hx => ((XBOOLE_0.def4 _ _ x).mp (GROUP_2.subMeet_carrier hG h1 h2 ▸ hx)).1)
        (fun x hx => GROUP_2.subMeet_carrier hG h1 h2 ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hx, h12.2.2.1 x hx⟩))
  · intro hmeet
    exact GROUP_2.th57 h1 h2 (fun x hx => ((XBOOLE_0.def4 _ _ x).mp (GROUP_2.subMeet_carrier hG h1 h2 ▸ hmeet.symm ▸ hx)).2)

/-! ## Subgroup Lattice `lattice G` (`Def10`–`Def12`, `Th69`–`Th73`) -/

theorem subJoin_binOp_exists {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    ∃ op, BINOP_1.isBinOp op (GROUP_3.Subgroups G) ∧
      ∀ H1 H2 (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G),
        BINOP_1.apply2 op (GROUP_3.encodeSubgroup H1) (GROUP_3.encodeSubgroup H2) =
          GROUP_3.encodeSubgroup (subJoin hG h1 h2) := by
  have hfn : ∀ p, p ∈ ZFMISC_1.product (GROUP_3.Subgroups G) (GROUP_3.Subgroups G) →
      ∃ z, z ∈ GROUP_3.Subgroups G ∧
        ∀ H1 H2 (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G),
          p = TARSKI.pair (GROUP_3.encodeSubgroup H1) (GROUP_3.encodeSubgroup H2) →
          z = GROUP_3.encodeSubgroup (subJoin hG h1 h2) := by
    intro p hp
    rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨x, y, hx, hy, rfl⟩
    rcases (GROUP_3.mem_Subgroups_iff).mp hx with ⟨H1, h1, rfl⟩
    rcases (GROUP_3.mem_Subgroups_iff).mp hy with ⟨H2, h2, rfl⟩
    refine ⟨GROUP_3.encodeSubgroup (subJoin hG h1 h2),
      (GROUP_3.mem_Subgroups_iff).mpr ⟨subJoin hG h1 h2, subJoin_isSubgroup hG h1 h2, rfl⟩,
      fun K1 K2 hk1 hk2 heq => ?_⟩
    have h1eq := GROUP_3.encodeSubgroup_inj (XTUPLE_0.th1 heq).1
    have h2eq := GROUP_3.encodeSubgroup_inj (XTUPLE_0.th1 heq).2
    subst h1eq; subst h2eq; rfl
  obtain ⟨op, hop, hspec⟩ := FUNCT_2.sch_FuncEx1 (ZFMISC_1.product (GROUP_3.Subgroups G) (GROUP_3.Subgroups G))
    (GROUP_3.Subgroups G) (fun p z => ∀ H1 H2 (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G),
      p = TARSKI.pair (GROUP_3.encodeSubgroup H1) (GROUP_3.encodeSubgroup H2) →
      z = GROUP_3.encodeSubgroup (subJoin hG h1 h2)) hfn
  refine ⟨op, hop, fun H1 H2 h1 h2 => ?_⟩
  have hmem : TARSKI.pair (GROUP_3.encodeSubgroup H1) (GROUP_3.encodeSubgroup H2) ∈
      ZFMISC_1.product (GROUP_3.Subgroups G) (GROUP_3.Subgroups G) :=
    ZFMISC_1.th87.mpr ⟨(GROUP_3.mem_Subgroups_iff).mpr ⟨H1, h1, rfl⟩, (GROUP_3.mem_Subgroups_iff).mpr ⟨H2, h2, rfl⟩⟩
  exact hspec _ hmem H1 H2 h1 h2 rfl

/-- Mizar `GROUP_4:def 10`: `SubJoin G` — join binary operation on `Subgroups G`. -/
noncomputable def SubJoin {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) : TarskiSet.{u} :=
  Classical.choose (subJoin_binOp_exists hG)

theorem SubJoin_isBinOp {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    BINOP_1.isBinOp (SubJoin hG) (GROUP_3.Subgroups G) :=
  (Classical.choose_spec (subJoin_binOp_exists hG)).1

theorem SubJoin_apply {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G) :
    BINOP_1.apply2 (SubJoin hG) (GROUP_3.encodeSubgroup H1) (GROUP_3.encodeSubgroup H2) =
      GROUP_3.encodeSubgroup (subJoin hG h1 h2) :=
  (Classical.choose_spec (subJoin_binOp_exists hG)).2 H1 H2 h1 h2

theorem subMeet_binOp_exists {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    ∃ op, BINOP_1.isBinOp op (GROUP_3.Subgroups G) ∧
      ∀ H1 H2 (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G),
        BINOP_1.apply2 op (GROUP_3.encodeSubgroup H1) (GROUP_3.encodeSubgroup H2) =
          GROUP_3.encodeSubgroup (GROUP_2.subMeet hG h1 h2) := by
  have hfn : ∀ p, p ∈ ZFMISC_1.product (GROUP_3.Subgroups G) (GROUP_3.Subgroups G) →
      ∃ z, z ∈ GROUP_3.Subgroups G ∧
        ∀ H1 H2 (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G),
          p = TARSKI.pair (GROUP_3.encodeSubgroup H1) (GROUP_3.encodeSubgroup H2) →
          z = GROUP_3.encodeSubgroup (GROUP_2.subMeet hG h1 h2) := by
    intro p hp
    rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨x, y, hx, hy, rfl⟩
    rcases (GROUP_3.mem_Subgroups_iff).mp hx with ⟨H1, h1, rfl⟩
    rcases (GROUP_3.mem_Subgroups_iff).mp hy with ⟨H2, h2, rfl⟩
    refine ⟨GROUP_3.encodeSubgroup (GROUP_2.subMeet hG h1 h2),
      (GROUP_3.mem_Subgroups_iff).mpr ⟨GROUP_2.subMeet hG h1 h2, GROUP_2.subMeet_isSubgroup hG h1 h2, rfl⟩,
      fun K1 K2 hk1 hk2 heq => ?_⟩
    have h1eq := GROUP_3.encodeSubgroup_inj (XTUPLE_0.th1 heq).1
    have h2eq := GROUP_3.encodeSubgroup_inj (XTUPLE_0.th1 heq).2
    subst h1eq; subst h2eq; rfl
  obtain ⟨op, hop, hspec⟩ := FUNCT_2.sch_FuncEx1 (ZFMISC_1.product (GROUP_3.Subgroups G) (GROUP_3.Subgroups G))
    (GROUP_3.Subgroups G) (fun p z => ∀ H1 H2 (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G),
      p = TARSKI.pair (GROUP_3.encodeSubgroup H1) (GROUP_3.encodeSubgroup H2) →
      z = GROUP_3.encodeSubgroup (GROUP_2.subMeet hG h1 h2)) hfn
  refine ⟨op, hop, fun H1 H2 h1 h2 => ?_⟩
  have hmem : TARSKI.pair (GROUP_3.encodeSubgroup H1) (GROUP_3.encodeSubgroup H2) ∈
      ZFMISC_1.product (GROUP_3.Subgroups G) (GROUP_3.Subgroups G) :=
    ZFMISC_1.th87.mpr ⟨(GROUP_3.mem_Subgroups_iff).mpr ⟨H1, h1, rfl⟩, (GROUP_3.mem_Subgroups_iff).mpr ⟨H2, h2, rfl⟩⟩
  exact hspec _ hmem H1 H2 h1 h2 rfl

/-- Mizar `GROUP_4:def 11`: `SubMeet G` — meet binary operation on `Subgroups G`. -/
noncomputable def SubMeet {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) : TarskiSet.{u} :=
  Classical.choose (subMeet_binOp_exists hG)

theorem SubMeet_isBinOp {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    BINOP_1.isBinOp (SubMeet hG) (GROUP_3.Subgroups G) :=
  (Classical.choose_spec (subMeet_binOp_exists hG)).1

theorem SubMeet_apply {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : GROUP_2.isSubgroup H1 G) (h2 : GROUP_2.isSubgroup H2 G) :
    BINOP_1.apply2 (SubMeet hG) (GROUP_3.encodeSubgroup H1) (GROUP_3.encodeSubgroup H2) =
      GROUP_3.encodeSubgroup (GROUP_2.subMeet hG h1 h2) :=
  (Classical.choose_spec (subMeet_binOp_exists hG)).2 H1 H2 h1 h2

/-- Mizar `GROUP_4:def 12`: `lattice G = LattStr (# Subgroups G, SubJoin G, SubMeet G #)`. -/
noncomputable def lattice {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) : LATTICES.LattStr.{u} :=
  { carrier := GROUP_3.Subgroups G
    L_meet := SubMeet hG
    hMeet := SubMeet_isBinOp hG
    L_join := SubJoin hG
    hJoin := SubJoin_isBinOp hG }

/-- Mizar `GROUP_4` registration: `lattice G` is a bounded lattice. -/
theorem lattice_isBounded {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    LATTICES.isLattice (lattice hG) ∧
    LATTICES.isLowerBounded (lattice hG).toMeetSemiLattStr ∧
    LATTICES.isUpperBounded (lattice hG).toJoinSemiLattStr := by
  have hne : ¬ STRUCT_0.isEmpty (lattice hG).toOneSorted := GROUP_3.Subgroups_ne_empty hG
  have hjc : LATTICES.isJoinCommutative (lattice hG).toJoinSemiLattStr := by
    intro a b ha hb
    rcases (GROUP_3.mem_Subgroups_iff).mp ha with ⟨H1, h1, rfl⟩
    rcases (GROUP_3.mem_Subgroups_iff).mp hb with ⟨H2, h2, rfl⟩
    change BINOP_1.apply2 (SubJoin hG) _ _ = BINOP_1.apply2 (SubJoin hG) _ _
    rw [SubJoin_apply hG h1 h2, SubJoin_apply hG h2 h1, th56 hG h1 h2]
  have hja : LATTICES.isJoinAssociative (lattice hG).toJoinSemiLattStr := by
    intro a b c ha hb hc
    rcases (GROUP_3.mem_Subgroups_iff).mp ha with ⟨H1, h1, rfl⟩
    rcases (GROUP_3.mem_Subgroups_iff).mp hb with ⟨H2, h2, rfl⟩
    rcases (GROUP_3.mem_Subgroups_iff).mp hc with ⟨H3, h3, rfl⟩
    change BINOP_1.apply2 (SubJoin hG) _ (BINOP_1.apply2 (SubJoin hG) _ _) =
           BINOP_1.apply2 (SubJoin hG) (BINOP_1.apply2 (SubJoin hG) _ _) _
    rw [SubJoin_apply hG h2 h3, SubJoin_apply hG h1 (subJoin_isSubgroup hG h2 h3),
        SubJoin_apply hG h1 h2, SubJoin_apply hG (subJoin_isSubgroup hG h1 h2) h3,
        (th57 hG h1 h2 h3).symm]
  have hma1 : LATTICES.isMeetAbsorbing (lattice hG) := by
    intro a b ha hb
    rcases (GROUP_3.mem_Subgroups_iff).mp ha with ⟨H1, h1, rfl⟩
    rcases (GROUP_3.mem_Subgroups_iff).mp hb with ⟨H2, h2, rfl⟩
    change BINOP_1.apply2 (SubJoin hG) (BINOP_1.apply2 (SubMeet hG) _ _) _ = _
    rw [SubMeet_apply hG h1 h2, SubJoin_apply hG (GROUP_2.subMeet_isSubgroup hG h1 h2) h2,
        th66 hG h1 h2]
  have hmc : LATTICES.isMeetCommutative (lattice hG).toMeetSemiLattStr := by
    intro a b ha hb
    rcases (GROUP_3.mem_Subgroups_iff).mp ha with ⟨H1, h1, rfl⟩
    rcases (GROUP_3.mem_Subgroups_iff).mp hb with ⟨H2, h2, rfl⟩
    change BINOP_1.apply2 (SubMeet hG) _ _ = BINOP_1.apply2 (SubMeet hG) _ _
    rw [SubMeet_apply hG h1 h2, SubMeet_apply hG h2 h1]
    exact congrArg GROUP_3.encodeSubgroup (GROUP_2.th59 (GROUP_2.subMeet_isSubgroup hG h1 h2) (GROUP_2.subMeet_isSubgroup hG h2 h1)
      (by rw [GROUP_2.subMeet_carrier, GROUP_2.subMeet_carrier]; exact TARSKI.extensionality (fun x => by rw [XBOOLE_0.def4, XBOOLE_0.def4]; exact And.comm)))
  have hma : LATTICES.isMeetAssociative (lattice hG).toMeetSemiLattStr := by
    intro a b c ha hb hc
    rcases (GROUP_3.mem_Subgroups_iff).mp ha with ⟨H1, h1, rfl⟩
    rcases (GROUP_3.mem_Subgroups_iff).mp hb with ⟨H2, h2, rfl⟩
    rcases (GROUP_3.mem_Subgroups_iff).mp hc with ⟨H3, h3, rfl⟩
    change BINOP_1.apply2 (SubMeet hG) _ (BINOP_1.apply2 (SubMeet hG) _ _) =
           BINOP_1.apply2 (SubMeet hG) (BINOP_1.apply2 (SubMeet hG) _ _) _
    rw [SubMeet_apply hG h2 h3, SubMeet_apply hG h1 (GROUP_2.subMeet_isSubgroup hG h2 h3),
        SubMeet_apply hG h1 h2, SubMeet_apply hG (GROUP_2.subMeet_isSubgroup hG h1 h2) h3,
        (GROUP_2.th84 hG h1 h2 h3).symm]
  have hja1 : LATTICES.isJoinAbsorbing (lattice hG) := by
    intro a b ha hb
    rcases (GROUP_3.mem_Subgroups_iff).mp ha with ⟨H1, h1, rfl⟩
    rcases (GROUP_3.mem_Subgroups_iff).mp hb with ⟨H2, h2, rfl⟩
    change BINOP_1.apply2 (SubMeet hG) _ (BINOP_1.apply2 (SubJoin hG) _ _) = _
    rw [SubJoin_apply hG h1 h2, SubMeet_apply hG h1 (subJoin_isSubgroup hG h1 h2),
        th67 hG h1 h2]
  have hlb : LATTICES.isLowerBounded (lattice hG).toMeetSemiLattStr := by
    refine ⟨GROUP_3.encodeSubgroup (GROUP_2.trivialSubgroup hG),
      (GROUP_3.mem_Subgroups_iff).mpr ⟨GROUP_2.trivialSubgroup hG, GROUP_2.trivialSubgroup_isSubgroup hG, rfl⟩,
      fun a ha => ?_⟩
    rcases (GROUP_3.mem_Subgroups_iff).mp ha with ⟨H, hH, rfl⟩
    change BINOP_1.apply2 (SubMeet hG) _ _ = _ ∧ BINOP_1.apply2 (SubMeet hG) _ _ = _
    rw [SubMeet_apply hG (GROUP_2.trivialSubgroup_isSubgroup hG) hH,
        SubMeet_apply hG hH (GROUP_2.trivialSubgroup_isSubgroup hG)]
    exact ⟨congrArg GROUP_3.encodeSubgroup (GROUP_2.th85 hG hH).1,
           congrArg GROUP_3.encodeSubgroup (GROUP_2.th85 hG hH).2⟩
  have hub : LATTICES.isUpperBounded (lattice hG).toJoinSemiLattStr := by
    refine ⟨GROUP_3.encodeSubgroup G,
      (GROUP_3.mem_Subgroups_iff).mpr ⟨G, GROUP_2.th54 hG, rfl⟩, fun a ha => ?_⟩
    rcases (GROUP_3.mem_Subgroups_iff).mp ha with ⟨H, hH, rfl⟩
    change BINOP_1.apply2 (SubJoin hG) _ _ = _ ∧ BINOP_1.apply2 (SubJoin hG) _ _ = _
    rw [SubJoin_apply hG (GROUP_2.th54 hG) hH, SubJoin_apply hG hH (GROUP_2.th54 hG)]
    exact ⟨congrArg GROUP_3.encodeSubgroup (th59 hG hH).1,
           congrArg GROUP_3.encodeSubgroup (th59 hG hH).2⟩
  exact ⟨⟨hne, hjc, hja, hma1, hmc, hma, hja1⟩, hlb, hub⟩

/-- Mizar `GROUP_4:69`: `(lattice G).carrier = Subgroups G`. -/
theorem th69 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    (lattice hG).carrier = GROUP_3.Subgroups G := rfl

/-- Mizar `GROUP_4:70`: `(lattice G).L_join = SubJoin G`. -/
theorem th70 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    (lattice hG).L_join = SubJoin hG := rfl

/-- Mizar `GROUP_4:71`: `(lattice G).L_meet = SubMeet G`. -/
theorem th71 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    (lattice hG).L_meet = SubMeet hG := rfl

/-- Mizar `GROUP_4:72`: `Bottom (lattice G) = (1).G`. -/
theorem th72 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    LATTICES.Bottom (lattice hG).toMeetSemiLattStr = GROUP_3.encodeSubgroup (GROUP_2.trivialSubgroup hG) := by
  have hlb := (lattice_isBounded hG).2.1
  have hbot_mem : LATTICES.Bottom (lattice hG).toMeetSemiLattStr ∈ (lattice hG).carrier :=
    (LATTICES.Bottom_spec hlb).1
  have h1_mem : GROUP_3.encodeSubgroup (GROUP_2.trivialSubgroup hG) ∈ (lattice hG).carrier :=
    (GROUP_3.mem_Subgroups_iff).mpr ⟨GROUP_2.trivialSubgroup hG, GROUP_2.trivialSubgroup_isSubgroup hG, rfl⟩
  have h1 := ((LATTICES.Bottom_spec hlb).2 _ h1_mem).1
  rcases (GROUP_3.mem_Subgroups_iff).mp hbot_mem with ⟨H, hH, hHeq⟩
  have h2 : LATTICES.meet (lattice hG).toMeetSemiLattStr
      (GROUP_3.encodeSubgroup H) (GROUP_3.encodeSubgroup (GROUP_2.trivialSubgroup hG)) =
      GROUP_3.encodeSubgroup (GROUP_2.trivialSubgroup hG) := by
    change BINOP_1.apply2 (SubMeet hG) _ _ = _
    rw [SubMeet_apply hG hH (GROUP_2.trivialSubgroup_isSubgroup hG)]
    exact congrArg GROUP_3.encodeSubgroup (GROUP_2.th85 hG hH).2
  rw [hHeq] at h1
  exact hHeq.trans (h1.symm.trans h2)

/-- Mizar `GROUP_4:73`: `Top (lattice G) = (Omega).G`. -/
theorem th73 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    LATTICES.Top (lattice hG).toJoinSemiLattStr = GROUP_3.encodeSubgroup G := by
  have hub := (lattice_isBounded hG).2.2
  have htop_mem : LATTICES.Top (lattice hG).toJoinSemiLattStr ∈ (lattice hG).carrier :=
    (LATTICES.Top_spec hub).1
  have hG_mem : GROUP_3.encodeSubgroup G ∈ (lattice hG).carrier :=
    (GROUP_3.mem_Subgroups_iff).mpr ⟨G, GROUP_2.th54 hG, rfl⟩
  have h1 := ((LATTICES.Top_spec hub).2 _ hG_mem).1
  rcases (GROUP_3.mem_Subgroups_iff).mp htop_mem with ⟨H, hH, hHeq⟩
  have h2 : LATTICES.join (lattice hG).toJoinSemiLattStr
      (GROUP_3.encodeSubgroup H) (GROUP_3.encodeSubgroup G) = GROUP_3.encodeSubgroup G := by
    change BINOP_1.apply2 (SubJoin hG) _ _ = _
    rw [SubJoin_apply hG hH (GROUP_2.th54 hG)]
    exact congrArg GROUP_3.encodeSubgroup (th59 hG hH).2
  rw [hHeq] at h1
  exact hHeq.trans (h1.symm.trans h2)

end GROUP_4
