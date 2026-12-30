module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ENUMSET1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.ORDINAL1
public import MizarCCL.WELLORD2
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.FINSET_1
public import MizarCCL.FUNCT_3
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.COMPLEX1
public import MizarCCL.ABSVALUE
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.BINOP_1
public import MizarCCL.GROUP_1
public import MizarCCL.GROUP_2

/-!
# GROUP_3 — Classes of Conjugation. Normal Subgroups

Lean 4 translation of Mizar `GROUP_3` (`vendor/mml/group_3.miz`).
-/

@[expose] public section

namespace GROUP_3

universe u

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem eq_of_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  TARSKI.extensionality fun x => ⟨h1 x, h2 x⟩

private theorem mem_elem {G : ALGSTR_0.MultMagma.{u}} {x : TarskiSet.{u}}
    (hx : x ∈ G.carrier) : STRUCT_0.isElement x G.toOneSorted :=
  SUBSET_1.isElement_of hx

private theorem elem_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x G.toOneSorted) : x ∈ G.carrier :=
  SUBSET_1.isElement_mem (fun h => hne (XBOOLE_0.empty_eq h)) hx

theorem one_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) :
    GROUP_1.oneG G ∈ G.carrier :=
  elem_mem hne (GROUP_1.oneG_isElement G)

theorem inv_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) (x : TarskiSet.{u}) :
    GROUP_1.invG G x ∈ G.carrier :=
  elem_mem hne (GROUP_1.invG_isElement G x)

theorem mul_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    {x y : TarskiSet.{u}} (hx : x ∈ G.carrier) (hy : y ∈ G.carrier) :
    ALGSTR_0.mul G x y ∈ G.carrier :=
  elem_mem hne (ALGSTR_0.mul_isElement G (mem_elem hx) (mem_elem hy))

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

private theorem inv_mul_rev {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    GROUP_1.invG G (ALGSTR_0.mul G a b) = ALGSTR_0.mul G (GROUP_1.invG G b) (GROUP_1.invG G a) :=
  GROUP_1.th16 hG (mem_elem ha) (mem_elem hb)

private theorem inv_one {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_1.invG G (GROUP_1.oneG G) = GROUP_1.oneG G :=
  GROUP_1.th8 hG

private theorem mul_left_cancel {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b c : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hc : c ∈ G.carrier)
    (h : ALGSTR_0.mul G a b = ALGSTR_0.mul G a c) : b = c :=
  GROUP_1.th6 hG (mem_elem ha) (mem_elem hb) (mem_elem hc) (Or.inl h)

private theorem mul_right_cancel {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b c : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hc : c ∈ G.carrier)
    (h : ALGSTR_0.mul G b a = ALGSTR_0.mul G c a) : b = c :=
  GROUP_1.th6 hG (mem_elem ha) (mem_elem hb) (mem_elem hc) (Or.inr h)

private theorem equipotent_of_bij {A B : TarskiSet.{u}} (f : TarskiSet.{u} → TarskiSet.{u})
    (hmap : ∀ x, x ∈ A → f x ∈ B)
    (hinj : ∀ x y, x ∈ A → y ∈ A → f x = f y → x = y)
    (hsurj : ∀ y, y ∈ B → ∃ x, x ∈ A ∧ f x = y) :
    TARSKI.are_equipotent A B := by
  rcases FUNCT_1.sch_Lambda A f with ⟨F, hFfn, hFdom, hFapp⟩
  refine (WELLORD2.are_equipotent_fun A B).mpr ⟨F, hFfn, ?_, hFdom, ?_⟩
  · intro x1 x2 hx1 hx2 heq
    rw [hFdom] at hx1 hx2
    rw [hFapp x1 hx1, hFapp x2 hx2] at heq
    exact hinj x1 x2 hx1 hx2 heq
  · apply TARSKI.extensionality; intro y
    rw [FUNCT_1.def3 hFfn.2]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hFdom] at hx; rw [hFapp x hx]; exact hmap x hx
    · intro hy
      rcases hsurj y hy with ⟨x, hx, rfl⟩
      exact ⟨x, hFdom.symm ▸ hx, (hFapp x hx).symm⟩

-- ============================================================================
-- Section 1: Basic Group Identities & Subgroups Set (Th1 - Th15, Def1)
-- ============================================================================

/-- Mizar `GROUP_3:1`: 8 cancellation identities for `a, b` in a group `G`. -/
theorem th1 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    ALGSTR_0.mul G (ALGSTR_0.mul G a b) (GROUP_1.invG G b) = a ∧
    ALGSTR_0.mul G (ALGSTR_0.mul G a (GROUP_1.invG G b)) b = a ∧
    ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G b) b) a = a ∧
    ALGSTR_0.mul G (ALGSTR_0.mul G b (GROUP_1.invG G b)) a = a ∧
    ALGSTR_0.mul G a (ALGSTR_0.mul G b (GROUP_1.invG G b)) = a ∧
    ALGSTR_0.mul G a (ALGSTR_0.mul G (GROUP_1.invG G b) b) = a ∧
    ALGSTR_0.mul G (GROUP_1.invG G b) (ALGSTR_0.mul G b a) = a ∧
    ALGSTR_0.mul G b (ALGSTR_0.mul G (GROUP_1.invG G b) a) = a := by
  have hbi := inv_mem hG.1 b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc hG ha hb hbi, mul_inv hG hb, mul_one hG ha]
  · rw [mul_assoc hG ha hbi hb, inv_mul hG hb, mul_one hG ha]
  · rw [inv_mul hG hb, one_mul hG ha]
  · rw [mul_inv hG hb, one_mul hG ha]
  · rw [mul_inv hG hb, mul_one hG ha]
  · rw [inv_mul hG hb, mul_one hG ha]
  · rw [← mul_assoc hG hbi hb ha, inv_mul hG hb, one_mul hG ha]
  · rw [← mul_assoc hG hb hbi ha, mul_inv hG hb, one_mul hG ha]

/-- Mizar `GROUP_3:2`: `G` is commutative ↔ `G.multF` is commutative. -/
theorem th2 (G : ALGSTR_0.MultMagma.{u}) :
    GROUP_1.isCommutative G ↔ BINOP_1.isCommutative G.multF G.carrier := Iff.rfl

/-- Mizar `GROUP_3:3`: `(1).G` is commutative. -/
theorem th3 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_1.isCommutative (GROUP_2.trivialSubgroup hG) := by
  intro a b ha hb
  have hne : (GROUP_2.trivialSubgroup hG).carrier ≠ ∅ :=
    (GROUP_2.isSubgroup_isGroup hG (GROUP_2.trivialSubgroup_isSubgroup hG)).1
  have ha1 : a = GROUP_1.oneG G :=
    (TARSKI.def1 _ _).mp (GROUP_2.trivialSubgroup_carrier hG ▸ elem_mem hne ha)
  have hb1 : b = GROUP_1.oneG G :=
    (TARSKI.def1 _ _).mp (GROUP_2.trivialSubgroup_carrier hG ▸ elem_mem hne hb)
  rw [ha1, hb1]

/-- Mizar `GROUP_3:4`: `A ⊆ B ∧ C ⊆ D → A * C ⊆ B * D`. -/
theorem th4 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    {A B C D : TarskiSet.{u}} (hAB : A ⊆ B) (hCD : C ⊆ D) :
    GROUP_2.setMul G A C ⊆ GROUP_2.setMul G B D := by
  intro x hx
  rcases (GROUP_2.th8 hne).mp hx with ⟨a, c, ha, hc, rfl, haA, hcC⟩
  exact (GROUP_2.th8 hne).mpr ⟨a, c, ha, hc, rfl, hAB a haA, hCD c hcC⟩

/-- Mizar `GROUP_3:5`: `A ⊆ B → a * A ⊆ a * B ∧ A * a ⊆ B * a`. -/
theorem th5 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    {A B a : TarskiSet.{u}} (hAB : A ⊆ B) :
    GROUP_2.lMul G a A ⊆ GROUP_2.lMul G a B ∧ GROUP_2.rMul G A a ⊆ GROUP_2.rMul G B a :=
  ⟨th4 hne (fun _ h => h) hAB, th4 hne hAB (fun _ h => h)⟩

/-- Mizar `GROUP_3:6`: `H1 is Subgroup of H2 → a * H1 ⊆ a * H2 ∧ H1 * a ⊆ H2 * a`. -/
theorem th6 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    (h12 : GROUP_2.isSubgroup H1 H2) (a : TarskiSet.{u}) :
    GROUP_2.lCoset G a H1 ⊆ GROUP_2.lCoset G a H2 ∧
    GROUP_2.rCoset G H1 a ⊆ GROUP_2.rCoset G H2 a :=
  th5 hne h12.2.2.1

/-- Mizar `GROUP_3:7`: `a * H = {a} * H`. -/
theorem th7 (G H : ALGSTR_0.MultMagma.{u}) (a : TarskiSet.{u}) :
    GROUP_2.lCoset G a H = GROUP_2.setSubMul G (TARSKI.singleton a) H := rfl

/-- Mizar `GROUP_3:8`: `H * a = H * {a}`. -/
theorem th8 (G H : ALGSTR_0.MultMagma.{u}) (a : TarskiSet.{u}) :
    GROUP_2.rCoset G H a = GROUP_2.subSetMul G H (TARSKI.singleton a) := rfl

/-- Mizar `GROUP_3:9`: `A * a * H = A * (a * H)`. -/
theorem th9 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (A a : TarskiSet.{u}) :
    GROUP_2.setSubMul G (GROUP_2.rMul G A a) H = GROUP_2.setMul G A (GROUP_2.lCoset G a H) :=
  GROUP_2.th10 hG.1 hG.2.2 A (TARSKI.singleton a) H.carrier

/-- Mizar `GROUP_3:10`: `a * H * A = a * (H * A)`. -/
theorem th10 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (a A : TarskiSet.{u}) :
    GROUP_2.setMul G (GROUP_2.lCoset G a H) A = GROUP_2.lMul G a (GROUP_2.subSetMul G H A) :=
  GROUP_2.th10 hG.1 hG.2.2 (TARSKI.singleton a) H.carrier A

/-- Mizar `GROUP_3:11`: `A * H * a = A * (H * a)`. -/
theorem th11 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (A a : TarskiSet.{u}) :
    GROUP_2.rMul G (GROUP_2.setSubMul G A H) a = GROUP_2.setMul G A (GROUP_2.rCoset G H a) :=
  GROUP_2.th10 hG.1 hG.2.2 A H.carrier (TARSKI.singleton a)

/-- Mizar `GROUP_3:12`: `H * a * A = H * (a * A)`. -/
theorem th12 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (a A : TarskiSet.{u}) :
    GROUP_2.setMul G (GROUP_2.rCoset G H a) A = GROUP_2.subSetMul G H (GROUP_2.lMul G a A) :=
  GROUP_2.th10 hG.1 hG.2.2 H.carrier (TARSKI.singleton a) A

/-- Mizar `GROUP_3:13`: `H1 * a * H2 = H1 * (a * H2)`. -/
theorem th13 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (a : TarskiSet.{u}) :
    GROUP_2.setSubMul G (GROUP_2.rCoset G H1 a) H2 =
      GROUP_2.setMul G H1.carrier (GROUP_2.lCoset G a H2) :=
  th9 hG H1.carrier a

/-- Canonical TarskiSet encoding of a strict subgroup `H` as `⟨H.carrier, H.multF⟩`. -/
noncomputable def encodeSubgroup (H : ALGSTR_0.MultMagma.{u}) : TarskiSet.{u} :=
  TARSKI.pair H.carrier H.multF

theorem encodeSubgroup_inj {H1 H2 : ALGSTR_0.MultMagma.{u}}
    (h : encodeSubgroup H1 = encodeSubgroup H2) : H1 = H2 := by
  have ⟨hc, hm⟩ := XTUPLE_0.th1 h
  cases H1 with | mk o1 m1 b1 =>
  cases o1 with | mk c1 =>
  cases H2 with | mk o2 m2 b2 =>
  cases o2 with | mk c2 =>
  simp at hc hm; subst hc; subst hm; rfl

/-- Mizar `GROUP_3:def 1`: `Subgroups G`, the set of (encoded) strict subgroups of `G`. -/
noncomputable def Subgroups (G : ALGSTR_0.MultMagma.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation
    (ZFMISC_1.product (ZFMISC_1.bool G.carrier) (ZFMISC_1.bool G.multF))
    (fun x => ∃ H : ALGSTR_0.MultMagma.{u}, GROUP_2.isSubgroup H G ∧ x = encodeSubgroup H))

theorem mem_Subgroups_iff {G : ALGSTR_0.MultMagma.{u}} {x : TarskiSet.{u}} :
    x ∈ Subgroups G ↔ ∃ H : ALGSTR_0.MultMagma.{u}, GROUP_2.isSubgroup H G ∧ x = encodeSubgroup H := by
  have hsp := Classical.choose_spec (XBOOLE_0.sch_separation
    (ZFMISC_1.product (ZFMISC_1.bool G.carrier) (ZFMISC_1.bool G.multF))
    (fun y => ∃ H : ALGSTR_0.MultMagma.{u}, GROUP_2.isSubgroup H G ∧ y = encodeSubgroup H)) x
  constructor
  · intro h; exact (hsp.mp h).2
  · rintro ⟨H, hHG, rfl⟩
    refine hsp.mpr ⟨ZFMISC_1.th87.mpr ⟨(ZFMISC_1.def1 _ _).mpr hHG.2.2.1, (ZFMISC_1.def1 _ _).mpr ?_⟩, H, hHG, rfl⟩
    rw [hHG.2.2.2]
    exact RELAT_1.th59

/-- Registration: `Subgroups G` is non-empty. -/
theorem Subgroups_ne_empty {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    Subgroups G ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff _).mp (h ▸ mem_Subgroups_iff.mpr ⟨G, GROUP_2.th54 hG, rfl⟩)

/-- Mizar `GROUP_3:14`: `G ∈ Subgroups G`. -/
theorem th14 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    encodeSubgroup G ∈ Subgroups G :=
  mem_Subgroups_iff.mpr ⟨G, GROUP_2.th54 hG, rfl⟩

/-- Mizar `GROUP_3:15`: `G` finite → `Subgroups G` finite. -/
theorem th15 {G : ALGSTR_0.MultMagma.{u}} (hGfin : FINSET_1.isFinite G.carrier) :
    FINSET_1.isFinite (Subgroups G) := by
  have hbool : FINSET_1.isFinite (ZFMISC_1.bool G.carrier) := FINSET_1.bool_isFinite hGfin
  have hprod : FINSET_1.isFinite (ZFMISC_1.product G.carrier G.carrier) :=
    FINSET_1.product_isFinite hGfin hGfin
  have hmult : FINSET_1.isFinite G.multF :=
    FINSET_1.subset_isFinite G.multF_binOp.1.2 (FINSET_1.product_isFinite hprod hGfin)
  have hbm : FINSET_1.isFinite (ZFMISC_1.bool G.multF) := FINSET_1.bool_isFinite hmult
  have hsub : Subgroups G ⊆ ZFMISC_1.product (ZFMISC_1.bool G.carrier) (ZFMISC_1.bool G.multF) :=
    fun x hx => (Classical.choose_spec (XBOOLE_0.sch_separation
      (ZFMISC_1.product (ZFMISC_1.bool G.carrier) (ZFMISC_1.bool G.multF))
      (fun y => ∃ H : ALGSTR_0.MultMagma.{u}, GROUP_2.isSubgroup H G ∧ y = encodeSubgroup H)) x).mp hx |>.1
  exact FINSET_1.subset_isFinite hsub (FINSET_1.product_isFinite hbool hbm)

-- ============================================================================
-- Section 2: Element Conjugation `a |^ b` (Def2, Th16 - Th30)
-- ============================================================================

/-- Mizar `GROUP_3:def 2`: conjugation `a |^ b = b" * a * b`. -/
noncomputable def conj (G : ALGSTR_0.MultMagma.{u}) (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G b) a) b

theorem conj_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    conj G a b ∈ G.carrier :=
  mul_mem hne (mul_mem hne (inv_mem hne b) ha) hb

/-- Mizar `GROUP_3:16`: `a |^ g = b |^ g → a = b`. -/
theorem th16 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b g : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hg : g ∈ G.carrier)
    (heq : conj G a g = conj G b g) : a = b := by
  have h1 := mul_right_cancel hG hg (mul_mem hG.1 (inv_mem hG.1 g) ha) (mul_mem hG.1 (inv_mem hG.1 g) hb) heq
  exact mul_left_cancel hG (inv_mem hG.1 g) ha hb h1

/-- Mizar `GROUP_3:17`: `(1_G) |^ a = 1_G`. -/
theorem th17 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    conj G (GROUP_1.oneG G) a = GROUP_1.oneG G := by
  unfold conj; rw [mul_one hG (inv_mem hG.1 a), inv_mul hG ha]

/-- Mizar `GROUP_3:18`: `a |^ b = 1_G → a = 1_G`. -/
theorem th18 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier)
    (h : conj G a b = GROUP_1.oneG G) : a = GROUP_1.oneG G :=
  th16 hG ha (one_mem hG.1) hb (h.trans (th17 hG hb).symm)

/-- Mizar `GROUP_3:19`: `a |^ 1_G = a`. -/
theorem th19 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    conj G a (GROUP_1.oneG G) = a := by
  unfold conj; rw [inv_one hG, one_mul hG ha, mul_one hG ha]

/-- Mizar `GROUP_3:20`: `a |^ a = a`. -/
theorem th20 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    conj G a a = a := by
  unfold conj; rw [inv_mul hG ha, one_mul hG ha]

/-- Mizar `GROUP_3:21`: `a |^ a" = a ∧ a" |^ a = a"`. -/
theorem th21 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    conj G a (GROUP_1.invG G a) = a ∧ conj G (GROUP_1.invG G a) a = GROUP_1.invG G a := by
  unfold conj
  rw [inv_inv hG ha, mul_assoc hG ha ha (inv_mem hG.1 a), mul_inv hG ha, mul_one hG ha,
      mul_assoc hG (inv_mem hG.1 a) (inv_mem hG.1 a) ha, inv_mul hG ha, mul_one hG (inv_mem hG.1 a)]
  exact ⟨rfl, rfl⟩

/-- Mizar `GROUP_3:22`: `a |^ b = a ↔ a * b = b * a`. -/
theorem th22 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    conj G a b = a ↔ ALGSTR_0.mul G a b = ALGSTR_0.mul G b a := by
  unfold conj
  constructor
  · intro h
    have h1 := congrArg (ALGSTR_0.mul G b) h
    rw [← mul_assoc hG hb (mul_mem hG.1 (inv_mem hG.1 b) ha) hb,
        (th1 hG ha hb).2.2.2.2.2.2.2] at h1
    exact h1
  · intro h
    rw [mul_assoc hG (inv_mem hG.1 b) ha hb, h, (th1 hG ha hb).2.2.2.2.2.2.1]

/-- Mizar `GROUP_3:23`: `(a * b) |^ g = (a |^ g) * (b |^ g)`. -/
theorem th23 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b g : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hg : g ∈ G.carrier) :
    conj G (ALGSTR_0.mul G a b) g = ALGSTR_0.mul G (conj G a g) (conj G b g) := by
  unfold conj
  have hgi := inv_mem hG.1 g
  rw [mul_assoc hG (mul_mem hG.1 hgi ha) hg (mul_mem hG.1 (mul_mem hG.1 hgi hb) hg),
      ← mul_assoc hG hg (mul_mem hG.1 hgi hb) hg,
      (th1 hG hb hg).2.2.2.2.2.2.2,
      ← mul_assoc hG (mul_mem hG.1 hgi ha) hb hg,
      mul_assoc hG hgi ha hb]

/-- Mizar `GROUP_3:24`: `(a |^ g) |^ h = a |^ (g * h)`. -/
theorem th24 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a g h : TarskiSet.{u}} (ha : a ∈ G.carrier) (hg : g ∈ G.carrier) (hh : h ∈ G.carrier) :
    conj G (conj G a g) h = conj G a (ALGSTR_0.mul G g h) := by
  unfold conj
  have hgi := inv_mem hG.1 g
  have hhi := inv_mem hG.1 h
  rw [inv_mul_rev hG hg hh,
      ← mul_assoc hG hhi (mul_mem hG.1 hgi ha) hg,
      ← mul_assoc hG hhi hgi ha,
      mul_assoc hG (mul_mem hG.1 (mul_mem hG.1 hhi hgi) ha) hg hh]

/-- Mizar `GROUP_3:25`: `(a |^ b) |^ b" = a ∧ (a |^ b") |^ b = a`. -/
theorem th25 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    conj G (conj G a b) (GROUP_1.invG G b) = a ∧ conj G (conj G a (GROUP_1.invG G b)) b = a := by
  rw [th24 hG ha hb (inv_mem hG.1 b), mul_inv hG hb, th19 hG ha,
      th24 hG ha (inv_mem hG.1 b) hb, inv_mul hG hb, th19 hG ha]
  exact ⟨rfl, rfl⟩

/-- Mizar `GROUP_3:26`: `a" |^ b = (a |^ b)"`. -/
theorem th26 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    conj G (GROUP_1.invG G a) b = GROUP_1.invG G (conj G a b) := by
  unfold conj
  rw [inv_mul_rev hG (mul_mem hG.1 (inv_mem hG.1 b) ha) hb,
      inv_mul_rev hG (inv_mem hG.1 b) ha, inv_inv hG hb,
      ← mul_assoc hG (inv_mem hG.1 b) (inv_mem hG.1 a) hb]

/-- Mizar `GROUP_3:27`: `(a |^ n) |^ b = (a |^ b) |^ n` for `n : Nat`. -/
theorem th27 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b n : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier)
    (hn : ORDINAL1.isNatural n) :
    conj G (BINOP_1.apply2 (GROUP_1.power G) a n) b =
      BINOP_1.apply2 (GROUP_1.power G) (conj G a b) n := by
  refine NAT_1.sch_NatInd (fun k => conj G (BINOP_1.apply2 (GROUP_1.power G) a k) b =
      BINOP_1.apply2 (GROUP_1.power G) (conj G a b) k) ?_ ?_ n hn
  · rw [GROUP_1.power_zero hG.1 ha, GROUP_1.power_zero hG.1 (conj_mem hG.1 ha hb), th17 hG hb]
  · intro k hk ih
    have hpk : BINOP_1.apply2 (GROUP_1.power G) a k ∈ G.carrier :=
      elem_mem hG.1 (GROUP_1.power_isElement hG.1 ha hk)
    rw [GROUP_1.power_succ hG.1 ha hk,
        GROUP_1.power_succ hG.1 (conj_mem hG.1 ha hb) hk,
        th23 hG hpk ha hb, ih]

/-- Mizar `GROUP_3:28`: `(a |^ i) |^ b = (a |^ b) |^ i` for `i : Integer`. -/
theorem th28 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b i : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier)
    (hi : INT_1.isInteger i) :
    conj G (GROUP_1.pow G a i) b = GROUP_1.pow G (conj G a b) i := by
  have hcabs_nat : ORDINAL1.isNatural (COMPLEX1.cabs i) := by
    rcases INT_1.th2 hi with ⟨k, hk, h | h⟩
    · have hkn := (ORDINAL1.def12 k).mpr hk
      rw [h, ABSVALUE.def1 (XREAL_0.natural_isReal hkn), ite_eq_left (NAT_1.th2 hkn)]
      exact hkn
    · have hkn := (ORDINAL1.def12 k).mpr hk
      have hkr := XREAL_0.natural_isReal hkn
      have hcab : COMPLEX1.cabs (XCMPLX_0.neg k) = COMPLEX1.cabs k := COMPLEX1.th52 (XREAL_0.real_isComplex hkr)
      rw [h, hcab, ABSVALUE.def1 hkr, ite_eq_left (NAT_1.th2 hkn)]
      exact hkn
  unfold GROUP_1.pow
  split
  · exact th27 hG ha hb hcabs_nat
  · rw [th26 hG (elem_mem hG.1 (GROUP_1.power_isElement hG.1 ha hcabs_nat)) hb,
        th27 hG ha hb hcabs_nat]

/-- Mizar `GROUP_3:29`: `G` commutative → `a |^ b = a`. -/
theorem th29 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hcomm : GROUP_1.isCommutative G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    conj G a b = a :=
  (th22 hG ha hb).mpr (hcomm a b (mem_elem ha) (mem_elem hb))

/-- Mizar `GROUP_3:30`: `(∀ a b, a |^ b = a) → G` commutative. -/
theorem th30 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h : ∀ a b, a ∈ G.carrier → b ∈ G.carrier → conj G a b = a) :
    GROUP_1.isCommutative G :=
  fun a b ha hb => (th22 hG (elem_mem hG.1 ha) (elem_mem hG.1 hb)).mp
    (h a b (elem_mem hG.1 ha) (elem_mem hG.1 hb))

-- ============================================================================
-- Section 3: Set Conjugation `A |^ B`, `A |^ g`, `g |^ A` (Def3-Def5, Th31-Th57)
-- ============================================================================

/-- Mizar `GROUP_3:def 3`: `A |^ B = { g |^ h : g ∈ A ∧ h ∈ B }`. -/
noncomputable def setConj (G : ALGSTR_0.MultMagma.{u}) (A B : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation G.carrier
    (fun x => ∃ g h, g ∈ G.carrier ∧ h ∈ G.carrier ∧ x = conj G g h ∧ g ∈ A ∧ h ∈ B))

theorem setConj_sub (G : ALGSTR_0.MultMagma.{u}) (A B : TarskiSet.{u}) :
    setConj G A B ⊆ G.carrier :=
  fun x hx => (Classical.choose_spec (XBOOLE_0.sch_separation G.carrier
    (fun y => ∃ g h, g ∈ G.carrier ∧ h ∈ G.carrier ∧ y = conj G g h ∧ g ∈ A ∧ h ∈ B)) x).mp hx |>.1

/-- Mizar `GROUP_3:31`: `x ∈ A |^ B ↔ ∃ g h ∈ G, x = g |^ h ∧ g ∈ A ∧ h ∈ B`. -/
theorem th31 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) {A B x : TarskiSet.{u}} :
    x ∈ setConj G A B ↔ ∃ g h, g ∈ G.carrier ∧ h ∈ G.carrier ∧ x = conj G g h ∧ g ∈ A ∧ h ∈ B := by
  have hsp := Classical.choose_spec (XBOOLE_0.sch_separation G.carrier
    (fun y => ∃ g h, g ∈ G.carrier ∧ h ∈ G.carrier ∧ y = conj G g h ∧ g ∈ A ∧ h ∈ B)) x
  constructor
  · intro h; exact (hsp.mp h).2
  · rintro ⟨g, h, hg, hh, rfl, hgA, hhB⟩
    exact hsp.mpr ⟨conj_mem hne hg hh, g, h, hg, hh, rfl, hgA, hhB⟩

/-- Mizar `GROUP_3:32`: `A |^ B ≠ ∅ ↔ A ≠ ∅ ∧ B ≠ ∅` (for `A, B ⊆ G.carrier`). -/
theorem th32 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) {A B : TarskiSet.{u}}
    (hA : A ⊆ G.carrier) (hB : B ⊆ G.carrier) :
    setConj G A B ≠ ∅ ↔ A ≠ ∅ ∧ B ≠ ∅ := by
  constructor
  · intro h
    rcases XBOOLE_0.th7 h with ⟨x, hx⟩
    rcases (th31 hne).mp hx with ⟨g, k, _, _, _, hgA, hkB⟩
    exact ⟨fun h0 => (XBOOLE_0.empty_iff g).mp (h0 ▸ hgA),
           fun h0 => (XBOOLE_0.empty_iff k).mp (h0 ▸ hkB)⟩
  · rintro ⟨hAne, hBne⟩
    rcases XBOOLE_0.th7 hAne with ⟨g, hgA⟩
    rcases XBOOLE_0.th7 hBne with ⟨k, hkB⟩
    intro h0
    have hm : conj G g k ∈ setConj G A B := (th31 hne).mpr ⟨g, k, hA g hgA, hB k hkB, rfl, hgA, hkB⟩
    rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm

/-- Mizar `GROUP_3:33`: `A |^ B ⊆ B" * A * B`. -/
theorem th33 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) (A B : TarskiSet.{u}) :
    setConj G A B ⊆ GROUP_2.setMul G (GROUP_2.setMul G (GROUP_2.setInv G B) A) B := by
  intro x hx
  rcases (th31 hne).mp hx with ⟨g, h, hg, hh, rfl, hgA, hhB⟩
  refine (GROUP_2.th8 hne).mpr ⟨ALGSTR_0.mul G (GROUP_1.invG G h) g, h,
    mul_mem hne (inv_mem hne h) hg, hh, rfl, ?_, hhB⟩
  refine (GROUP_2.th8 hne).mpr ⟨GROUP_1.invG G h, g, inv_mem hne h, hg, rfl, ?_, hgA⟩
  exact (GROUP_2.th2 hne).mpr ⟨h, hh, rfl, hhB⟩

/-- Mizar `GROUP_3:34`: `(A * B) |^ C ⊆ (A |^ C) * (B |^ C)`. -/
theorem th34 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (A B C : TarskiSet.{u}) :
    setConj G (GROUP_2.setMul G A B) C ⊆ GROUP_2.setMul G (setConj G A C) (setConj G B C) := by
  intro x hx
  rcases (th31 hG.1).mp hx with ⟨ab, c, _, hc, rfl, hab, hcC⟩
  rcases (GROUP_2.th8 hG.1).mp hab with ⟨a, b, ha, hb, rfl, haA, hbB⟩
  rw [th23 hG ha hb hc]
  exact (GROUP_2.th8 hG.1).mpr ⟨conj G a c, conj G b c, conj_mem hG.1 ha hc, conj_mem hG.1 hb hc, rfl,
    (th31 hG.1).mpr ⟨a, c, ha, hc, rfl, haA, hcC⟩,
    (th31 hG.1).mpr ⟨b, c, hb, hc, rfl, hbB, hcC⟩⟩

/-- Mizar `GROUP_3:35`: `(A |^ B) |^ C = A |^ (B * C)`. -/
theorem th35 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (A B C : TarskiSet.{u}) :
    setConj G (setConj G A B) C = setConj G A (GROUP_2.setMul G B C) := by
  apply TARSKI.extensionality; intro x
  rw [th31 hG.1, th31 hG.1]
  constructor
  · rintro ⟨u, c, _, hc, rfl, hu, hcC⟩
    rcases (th31 hG.1).mp hu with ⟨a, b, ha, hb, rfl, haA, hbB⟩
    exact ⟨a, ALGSTR_0.mul G b c, ha, mul_mem hG.1 hb hc, th24 hG ha hb hc, haA,
      (GROUP_2.th8 hG.1).mpr ⟨b, c, hb, hc, rfl, hbB, hcC⟩⟩
  · rintro ⟨a, bc, ha, _, rfl, haA, hbc⟩
    rcases (GROUP_2.th8 hG.1).mp hbc with ⟨b, c, hb, hc, rfl, hbB, hcC⟩
    exact ⟨conj G a b, c, conj_mem hG.1 ha hb, hc, (th24 hG ha hb hc).symm,
      (th31 hG.1).mpr ⟨a, b, ha, hb, rfl, haA, hbB⟩, hcC⟩

/-- Mizar `GROUP_3:36`: `A" |^ B = (A |^ B)"`. -/
theorem th36 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (A B : TarskiSet.{u}) :
    setConj G (GROUP_2.setInv G A) B = GROUP_2.setInv G (setConj G A B) := by
  apply TARSKI.extensionality; intro x
  rw [th31 hG.1, GROUP_2.th2 hG.1]
  constructor
  · rintro ⟨u, b, _, hb, rfl, hu, hbB⟩
    rcases (GROUP_2.th2 hG.1).mp hu with ⟨a, ha, rfl, haA⟩
    exact ⟨conj G a b, conj_mem hG.1 ha hb, th26 hG ha hb, (th31 hG.1).mpr ⟨a, b, ha, hb, rfl, haA, hbB⟩⟩
  · rintro ⟨u, _, rfl, hu⟩
    rcases (th31 hG.1).mp hu with ⟨a, b, ha, hb, rfl, haA, hbB⟩
    exact ⟨GROUP_1.invG G a, b, inv_mem hG.1 a, hb, (th26 hG ha hb).symm,
      (GROUP_2.th2 hG.1).mpr ⟨a, ha, rfl, haA⟩, hbB⟩

/-- Mizar `GROUP_3:37`: `{a} |^ {b} = {a |^ b}`. -/
theorem th37 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    setConj G (TARSKI.singleton a) (TARSKI.singleton b) = TARSKI.singleton (conj G a b) := by
  apply TARSKI.extensionality; intro x
  rw [th31 hne, TARSKI.def1]
  constructor
  · rintro ⟨g, h, _, _, rfl, hg, hh⟩
    rw [(TARSKI.def1 a g).mp hg, (TARSKI.def1 b h).mp hh]
  · rintro rfl
    exact ⟨a, b, ha, hb, rfl, (TARSKI.def1 a a).mpr rfl, (TARSKI.def1 b b).mpr rfl⟩

/-- Mizar `GROUP_3:38`: `{a} |^ {b, c} = {a |^ b, a |^ c}`. -/
theorem th38 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    {a b c : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hc : c ∈ G.carrier) :
    setConj G (TARSKI.singleton a) (TARSKI.upair b c) = TARSKI.upair (conj G a b) (conj G a c) := by
  apply TARSKI.extensionality; intro x
  rw [th31 hne, TARSKI.def2]
  constructor
  · rintro ⟨g, h, _, _, rfl, hg, hh⟩
    rw [(TARSKI.def1 a g).mp hg]
    rcases (TARSKI.def2 b c h).mp hh with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨a, b, ha, hb, rfl, (TARSKI.def1 a a).mpr rfl, (TARSKI.def2 b c b).mpr (Or.inl rfl)⟩
    · exact ⟨a, c, ha, hc, rfl, (TARSKI.def1 a a).mpr rfl, (TARSKI.def2 b c c).mpr (Or.inr rfl)⟩

/-- Mizar `GROUP_3:39`: `{a, b} |^ {c} = {a |^ c, b |^ c}`. -/
theorem th39 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    {a b c : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hc : c ∈ G.carrier) :
    setConj G (TARSKI.upair a b) (TARSKI.singleton c) = TARSKI.upair (conj G a c) (conj G b c) := by
  apply TARSKI.extensionality; intro x
  rw [th31 hne, TARSKI.def2]
  constructor
  · rintro ⟨g, h, _, _, rfl, hg, hh⟩
    rw [(TARSKI.def1 c h).mp hh]
    rcases (TARSKI.def2 a b g).mp hg with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨a, c, ha, hc, rfl, (TARSKI.def2 a b a).mpr (Or.inl rfl), (TARSKI.def1 c c).mpr rfl⟩
    · exact ⟨b, c, hb, hc, rfl, (TARSKI.def2 a b b).mpr (Or.inr rfl), (TARSKI.def1 c c).mpr rfl⟩

/-- Mizar `GROUP_3:40`: `{a, b} |^ {c, d} = {a|^c, a|^d, b|^c, b|^d}`. -/
theorem th40 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    {a b c d : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier)
    (hc : c ∈ G.carrier) (hd : d ∈ G.carrier) :
    setConj G (TARSKI.upair a b) (TARSKI.upair c d) =
      ENUMSET1.enumset4 (conj G a c) (conj G a d) (conj G b c) (conj G b d) := by
  apply TARSKI.extensionality; intro x
  rw [th31 hne, ENUMSET1.def2]
  constructor
  · rintro ⟨g, h, _, _, rfl, hg, hh⟩
    rcases (TARSKI.def2 a b g).mp hg with rfl | rfl <;>
    rcases (TARSKI.def2 c d h).mp hh with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨a, c, ha, hc, rfl, (TARSKI.def2 a b a).mpr (Or.inl rfl), (TARSKI.def2 c d c).mpr (Or.inl rfl)⟩
    · exact ⟨a, d, ha, hd, rfl, (TARSKI.def2 a b a).mpr (Or.inl rfl), (TARSKI.def2 c d d).mpr (Or.inr rfl)⟩
    · exact ⟨b, c, hb, hc, rfl, (TARSKI.def2 a b b).mpr (Or.inr rfl), (TARSKI.def2 c d c).mpr (Or.inl rfl)⟩
    · exact ⟨b, d, hb, hd, rfl, (TARSKI.def2 a b b).mpr (Or.inr rfl), (TARSKI.def2 c d d).mpr (Or.inr rfl)⟩

/-- Mizar `GROUP_3:def 4`: `A |^ g = A |^ {g}`. -/
noncomputable def setConjElem (G : ALGSTR_0.MultMagma.{u}) (A g : TarskiSet.{u}) : TarskiSet.{u} :=
  setConj G A (TARSKI.singleton g)

/-- Mizar `GROUP_3:def 5`: `g |^ A = {g} |^ A`. -/
noncomputable def elemConjSet (G : ALGSTR_0.MultMagma.{u}) (g A : TarskiSet.{u}) : TarskiSet.{u} :=
  setConj G (TARSKI.singleton g) A

/-- Mizar `GROUP_3:41`: `x ∈ A |^ g ↔ ∃ h ∈ G, x = h |^ g ∧ h ∈ A`. -/
theorem th41 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) {A g x : TarskiSet.{u}}
    (hg : g ∈ G.carrier) :
    x ∈ setConjElem G A g ↔ ∃ h, h ∈ G.carrier ∧ x = conj G h g ∧ h ∈ A := by
  unfold setConjElem; rw [th31 hne]
  constructor
  · rintro ⟨h, k, hh, _, rfl, hhA, hk⟩
    rw [(TARSKI.def1 g k).mp hk]; exact ⟨h, hh, rfl, hhA⟩
  · rintro ⟨h, hh, rfl, hhA⟩
    exact ⟨h, g, hh, hg, rfl, hhA, (TARSKI.def1 g g).mpr rfl⟩

/-- Mizar `GROUP_3:42`: `x ∈ g |^ A ↔ ∃ h ∈ G, x = g |^ h ∧ h ∈ A`. -/
theorem th42 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) {g A x : TarskiSet.{u}}
    (hg : g ∈ G.carrier) :
    x ∈ elemConjSet G g A ↔ ∃ h, h ∈ G.carrier ∧ x = conj G g h ∧ h ∈ A := by
  unfold elemConjSet; rw [th31 hne]
  constructor
  · rintro ⟨k, h, _, hh, rfl, hk, hhA⟩
    rw [(TARSKI.def1 g k).mp hk]; exact ⟨h, hh, rfl, hhA⟩
  · rintro ⟨h, hh, rfl, hhA⟩
    exact ⟨g, h, hg, hh, rfl, (TARSKI.def1 g g).mpr rfl, hhA⟩

/-- Mizar `GROUP_3:43`: `g |^ A ⊆ A" * g * A`. -/
theorem th43 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) (g A : TarskiSet.{u}) :
    elemConjSet G g A ⊆ GROUP_2.setMul G (GROUP_2.rMul G (GROUP_2.setInv G A) g) A :=
  th33 hne (TARSKI.singleton g) A

/-- Mizar `GROUP_3:44`: `(A |^ B) |^ g = A |^ (B * g)`. -/
theorem th44 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (A B g : TarskiSet.{u}) :
    setConjElem G (setConj G A B) g = setConj G A (GROUP_2.rMul G B g) :=
  th35 hG A B (TARSKI.singleton g)

/-- Mizar `GROUP_3:45`: `(A |^ g) |^ B = A |^ (g * B)`. -/
theorem th45 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (A g B : TarskiSet.{u}) :
    setConj G (setConjElem G A g) B = setConj G A (GROUP_2.lMul G g B) :=
  th35 hG A (TARSKI.singleton g) B

/-- Mizar `GROUP_3:46`: `(g |^ A) |^ B = g |^ (A * B)`. -/
theorem th46 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (g A B : TarskiSet.{u}) :
    setConj G (elemConjSet G g A) B = elemConjSet G g (GROUP_2.setMul G A B) :=
  th35 hG (TARSKI.singleton g) A B

/-- Mizar `GROUP_3:47`: `(A |^ a) |^ b = A |^ (a * b)`. -/
theorem th47 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    setConjElem G (setConjElem G A a) b = setConjElem G A (ALGSTR_0.mul G a b) := by
  unfold setConjElem; rw [th35 hG, GROUP_2.th18 hG.1 ha hb]

/-- Mizar `GROUP_3:48`: `(a |^ A) |^ b = a |^ (A * b)`. -/
theorem th48 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (a A b : TarskiSet.{u}) :
    setConjElem G (elemConjSet G a A) b = elemConjSet G a (GROUP_2.rMul G A b) :=
  th35 hG (TARSKI.singleton a) A (TARSKI.singleton b)

/-- Mizar `GROUP_3:49`: `(a |^ b) |^ A = a |^ (b * A)`. -/
theorem th49 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b A : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    elemConjSet G (conj G a b) A = elemConjSet G a (GROUP_2.lMul G b A) := by
  unfold elemConjSet; rw [← th37 hG.1 ha hb, th35 hG]; rfl

/-- Mizar `GROUP_3:50`: `A |^ g = g" * A * g`. -/
theorem th50 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A g : TarskiSet.{u}} (hg : g ∈ G.carrier) :
    setConjElem G A g = GROUP_2.rMul G (GROUP_2.lMul G (GROUP_1.invG G g) A) g := by
  apply TARSKI.extensionality; intro x
  rw [th41 hG.1 hg, GROUP_2.th28 hG.1 hg]
  constructor
  · rintro ⟨h, hh, rfl, hhA⟩
    exact ⟨ALGSTR_0.mul G (GROUP_1.invG G g) h, mul_mem hG.1 (inv_mem hG.1 g) hh, rfl,
      (GROUP_2.th27 hG.1 (inv_mem hG.1 g)).mpr ⟨h, hh, rfl, hhA⟩⟩
  · rintro ⟨u, _, rfl, hu⟩
    rcases (GROUP_2.th27 hG.1 (inv_mem hG.1 g)).mp hu with ⟨h, hh, rfl, hhA⟩
    exact ⟨h, hh, rfl, hhA⟩

/-- Mizar `GROUP_3:51`: `(A * B) |^ a ⊆ (A |^ a) * (B |^ a)`. -/
theorem th51 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (A B a : TarskiSet.{u}) :
    setConjElem G (GROUP_2.setMul G A B) a ⊆ GROUP_2.setMul G (setConjElem G A a) (setConjElem G B a) :=
  th34 hG A B (TARSKI.singleton a)

/-- Mizar `GROUP_3:52`: `A |^ 1_G = A` (for `A ⊆ G.carrier`). -/
theorem th52 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier) :
    setConjElem G A (GROUP_1.oneG G) = A := by
  apply TARSKI.extensionality; intro x
  rw [th41 hG.1 (one_mem hG.1)]
  constructor
  · rintro ⟨h, hh, rfl, hhA⟩; rwa [th19 hG hh]
  · intro hxA; exact ⟨x, hA x hxA, (th19 hG (hA x hxA)).symm, hxA⟩

/-- Mizar `GROUP_3:53`: `A ≠ ∅ → (1_G) |^ A = {1_G}` (for `A ⊆ G.carrier`). -/
theorem th53 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier) (hAne : A ≠ ∅) :
    elemConjSet G (GROUP_1.oneG G) A = TARSKI.singleton (GROUP_1.oneG G) := by
  apply TARSKI.extensionality; intro x
  rw [th42 hG.1 (one_mem hG.1), TARSKI.def1]
  constructor
  · rintro ⟨h, hh, rfl, _⟩; exact th17 hG hh
  · rintro rfl
    rcases XBOOLE_0.th7 hAne with ⟨h, hhA⟩
    exact ⟨h, hA h hhA, (th17 hG (hA h hhA)).symm, hhA⟩

/-- Mizar `GROUP_3:54`: `(A |^ a) |^ a" = A ∧ (A |^ a") |^ a = A`. -/
theorem th54 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A a : TarskiSet.{u}} (hA : A ⊆ G.carrier) (ha : a ∈ G.carrier) :
    setConjElem G (setConjElem G A a) (GROUP_1.invG G a) = A ∧
    setConjElem G (setConjElem G A (GROUP_1.invG G a)) a = A := by
  rw [th47 hG ha (inv_mem hG.1 a), mul_inv hG ha, th52 hG hA,
      th47 hG (inv_mem hG.1 a) ha, inv_mul hG ha, th52 hG hA]
  exact ⟨rfl, rfl⟩

/-- Mizar `GROUP_3:55`: `G` commutative ↔ `∀ A B ⊆ G, B ≠ ∅ → A |^ B = A`. -/
theorem th55 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_1.isCommutative G ↔
      ∀ A B, A ⊆ G.carrier → B ⊆ G.carrier → B ≠ ∅ → setConj G A B = A := by
  constructor
  · intro hcomm A B hA hB hBne
    apply TARSKI.extensionality; intro x
    rw [th31 hG.1]
    constructor
    · rintro ⟨g, h, hg, hh, rfl, hgA, _⟩; rwa [th29 hG hcomm hg hh]
    · intro hxA
      rcases XBOOLE_0.th7 hBne with ⟨h, hhB⟩
      exact ⟨x, h, hA x hxA, hB h hhB, (th29 hG hcomm (hA x hxA) (hB h hhB)).symm, hxA, hhB⟩
  · intro hall
    apply th30 hG
    intro a b ha hb
    have h1 := hall (TARSKI.singleton a) (TARSKI.singleton b)
      (fun x hx => (TARSKI.def1 a x).mp hx ▸ ha)
      (fun x hx => (TARSKI.def1 b x).mp hx ▸ hb)
      (fun h => (XBOOLE_0.empty_iff b).mp (h ▸ (TARSKI.def1 b b).mpr rfl))
    rw [th37 hG.1 ha hb] at h1
    exact (TARSKI.def1 a _).mp (h1 ▸ (TARSKI.def1 (conj G a b) (conj G a b)).mpr rfl)

/-- Mizar `GROUP_3:56`: `G` commutative ↔ `∀ A ⊆ G, ∀ g ∈ G, A |^ g = A`. -/
theorem th56 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_1.isCommutative G ↔
      ∀ A g, A ⊆ G.carrier → g ∈ G.carrier → setConjElem G A g = A := by
  constructor
  · intro hcomm A g hA hg
    exact (th55 hG).mp hcomm A (TARSKI.singleton g) hA (fun x hx => (TARSKI.def1 g x).mp hx ▸ hg)
      (fun h => (XBOOLE_0.empty_iff g).mp (h ▸ (TARSKI.def1 g g).mpr rfl))
  · intro hall
    apply th30 hG
    intro a b ha hb
    have h1 := hall (TARSKI.singleton a) b (fun x hx => (TARSKI.def1 a x).mp hx ▸ ha) hb
    unfold setConjElem at h1; rw [th37 hG.1 ha hb] at h1
    exact (TARSKI.def1 a _).mp (h1 ▸ (TARSKI.def1 (conj G a b) (conj G a b)).mpr rfl)

/-- Mizar `GROUP_3:57`: `G` commutative ↔ `∀ A ⊆ G, ∀ g ∈ G, A ≠ ∅ → g |^ A = {g}`. -/
theorem th57 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_1.isCommutative G ↔
      ∀ A g, A ⊆ G.carrier → g ∈ G.carrier → A ≠ ∅ → elemConjSet G g A = TARSKI.singleton g := by
  constructor
  · intro hcomm A g hA hg hAne
    exact (th55 hG).mp hcomm (TARSKI.singleton g) A (fun x hx => (TARSKI.def1 g x).mp hx ▸ hg) hA hAne
  · intro hall
    apply th30 hG
    intro a b ha hb
    have h1 := hall (TARSKI.singleton b) a (fun x hx => (TARSKI.def1 b x).mp hx ▸ hb) ha
      (fun h => (XBOOLE_0.empty_iff b).mp (h ▸ (TARSKI.def1 b b).mpr rfl))
    unfold elemConjSet at h1; rw [th37 hG.1 ha hb] at h1
    exact (TARSKI.def1 a _).mp (h1 ▸ (TARSKI.def1 (conj G a b) (conj G a b)).mpr rfl)

-- ============================================================================
-- Section 4: Subgroup Conjugation `H |^ a` (Def6, Th58 - Th73)
-- ============================================================================

theorem conj_subgroup_closed {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    setConjElem G H.carrier a ⊆ G.carrier ∧
    setConjElem G H.carrier a ≠ ∅ ∧
    (∀ x y, x ∈ setConjElem G H.carrier a → y ∈ setConjElem G H.carrier a →
      ALGSTR_0.mul G x y ∈ setConjElem G H.carrier a) ∧
    (∀ x, x ∈ setConjElem G H.carrier a → GROUP_1.invG G x ∈ setConjElem G H.carrier a) := by
  refine ⟨setConj_sub G H.carrier (TARSKI.singleton a), ?_, ?_, ?_⟩
  · have h1H : GROUP_1.oneG G ∈ H.carrier := GROUP_2.th46 hG hH
    have hmem : GROUP_1.oneG G ∈ setConjElem G H.carrier a :=
      (th41 hG.1 ha).mpr ⟨GROUP_1.oneG G, one_mem hG.1, (th17 hG ha).symm, h1H⟩
    exact fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hmem)
  · intro x y hx hy
    rcases (th41 hG.1 ha).mp hx with ⟨g1, hg1, rfl, hg1H⟩
    rcases (th41 hG.1 ha).mp hy with ⟨g2, hg2, rfl, hg2H⟩
    exact (th41 hG.1 ha).mpr ⟨ALGSTR_0.mul G g1 g2, mul_mem hG.1 hg1 hg2,
      (th23 hG hg1 hg2 ha).symm, GROUP_2.th50 hG.1 hH hg1H hg2H⟩
  · intro x hx
    rcases (th41 hG.1 ha).mp hx with ⟨g, hg, rfl, hgH⟩
    exact (th41 hG.1 ha).mpr ⟨GROUP_1.invG G g, inv_mem hG.1 g,
      (th26 hG hg ha).symm, GROUP_2.th51 hG hH hgH⟩

/-- Mizar `GROUP_3:def 6`: conjugate subgroup `H |^ a`. -/
noncomputable def subConj {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    ALGSTR_0.MultMagma.{u} :=
  have hc := conj_subgroup_closed hG hH ha
  GROUP_2.mkSubgroup hG hc.1 hc.2.1 hc.2.2.1 hc.2.2.2

theorem subConj_isSubgroup {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    GROUP_2.isSubgroup (subConj hG hH ha) G :=
  have hc := conj_subgroup_closed hG hH ha
  GROUP_2.mkSubgroup_isSubgroup hG hc.1 hc.2.1 hc.2.2.1 hc.2.2.2

theorem subConj_carrier {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    (subConj hG hH ha).carrier = setConjElem G H.carrier a := rfl

/-- Mizar `GROUP_3:58`: `x ∈ H |^ a ↔ ∃ g ∈ G, x = g |^ a ∧ g ∈ H`. -/
theorem th58 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) {a x : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    x ∈ (subConj hG hH ha).carrier ↔ ∃ g, g ∈ G.carrier ∧ x = conj G g a ∧ g ∈ H.carrier :=
  th41 hG.1 ha

/-- Mizar `GROUP_3:59`: `(H |^ a).carrier = a" * H * a`. -/
theorem th59 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    (subConj hG hH ha).carrier = GROUP_2.rMul G (GROUP_2.lCoset G (GROUP_1.invG G a) H) a :=
  th50 hG ha

/-- Mizar `GROUP_3:60`: `(H |^ a) |^ b = H |^ (a * b)`. -/
theorem th60 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    subConj hG (subConj_isSubgroup hG hH ha) hb = subConj hG hH (mul_mem hG.1 ha hb) :=
  GROUP_2.th59 (subConj_isSubgroup hG (subConj_isSubgroup hG hH ha) hb)
    (subConj_isSubgroup hG hH (mul_mem hG.1 ha hb)) (th47 hG ha hb)

/-- Mizar `GROUP_3:61`: `H |^ 1_G = H`. -/
theorem th61 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) :
    subConj hG hH (one_mem hG.1) = H :=
  GROUP_2.th59 (subConj_isSubgroup hG hH (one_mem hG.1)) hH (th52 hG hH.2.2.1)

/-- Mizar `GROUP_3:62`: `(H |^ a) |^ a" = H ∧ (H |^ a") |^ a = H`. -/
theorem th62 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    subConj hG (subConj_isSubgroup hG hH ha) (inv_mem hG.1 a) = H ∧
    subConj hG (subConj_isSubgroup hG hH (inv_mem hG.1 a)) ha = H :=
  ⟨GROUP_2.th59 (subConj_isSubgroup hG _ _) hH (th54 hG hH.2.2.1 ha).1,
   GROUP_2.th59 (subConj_isSubgroup hG _ _) hH (th54 hG hH.2.2.1 ha).2⟩

/-- Mizar `GROUP_3:63`: `(H1 /\ H2) |^ a = (H1 |^ a) /\ (H2 |^ a)`. -/
theorem th63 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH1 : GROUP_2.isSubgroup H1 G) (hH2 : GROUP_2.isSubgroup H2 G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    subConj hG (GROUP_2.subMeet_isSubgroup hG hH1 hH2) ha =
      GROUP_2.subMeet hG (subConj_isSubgroup hG hH1 ha) (subConj_isSubgroup hG hH2 ha) := by
  apply GROUP_2.th59 (subConj_isSubgroup hG _ _) (GROUP_2.subMeet_isSubgroup hG _ _)
  apply TARSKI.extensionality; intro x
  rw [subConj_carrier, GROUP_2.subMeet_carrier, GROUP_2.subMeet_carrier, XBOOLE_0.def4,
      th41 hG.1 ha, subConj_carrier, subConj_carrier, th41 hG.1 ha, th41 hG.1 ha]
  constructor
  · rintro ⟨g, hg, rfl, hg12⟩
    rw [XBOOLE_0.def4] at hg12
    exact ⟨⟨g, hg, rfl, hg12.1⟩, ⟨g, hg, rfl, hg12.2⟩⟩
  · rintro ⟨⟨g1, hg1, rfl, hg1H1⟩, ⟨g2, hg2, heq, hg2H2⟩⟩
    have h12 : g1 = g2 := th16 hG hg1 hg2 ha heq
    subst h12
    exact ⟨g1, hg1, rfl, (XBOOLE_0.def4 _ _ g1).mpr ⟨hg1H1, hg2H2⟩⟩

/-- Mizar `GROUP_3:64`: `card H = card (H |^ a)`. -/
theorem th64 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    CARD_1.card H.carrier = CARD_1.card (subConj hG hH ha).carrier := by
  apply (CARD_1.th5 _ _).mp
  refine equipotent_of_bij (fun g => conj G g a) ?_ ?_ ?_
  · intro g hg; exact (th58 hG hH ha).mpr ⟨g, hH.2.2.1 g hg, rfl, hg⟩
  · intro g1 g2 hg1 hg2 heq; exact th16 hG (hH.2.2.1 g1 hg1) (hH.2.2.1 g2 hg2) ha heq
  · intro y hy
    rcases (th58 hG hH ha).mp hy with ⟨g, _, rfl, hgH⟩
    exact ⟨g, hgH, rfl⟩

/-- Mizar `GROUP_3:65`: `H` finite ↔ `H |^ a` finite. -/
theorem th65 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    FINSET_1.isFinite H.carrier ↔ FINSET_1.isFinite (subConj hG hH ha).carrier := by
  have heq : TARSKI.are_equipotent H.carrier (subConj hG hH ha).carrier :=
    (CARD_1.th5 _ _).mpr (th64 hG hH ha)
  exact ⟨CARD_1.th38 heq, CARD_1.th38 (WELLORD2.are_equipotent_symm heq)⟩

/-- Mizar `GROUP_3:66` (and registration): finite `H` implies `H |^ a` finite and `card H = card (H |^ a)`. -/
theorem th66 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier)
    (hfin : FINSET_1.isFinite H.carrier) :
    FINSET_1.isFinite (subConj hG hH ha).carrier ∧
    CARD_1.card H.carrier = CARD_1.card (subConj hG hH ha).carrier :=
  ⟨(th65 hG hH ha).mp hfin, th64 hG hH ha⟩

/-- Mizar `GROUP_3:67`: `(1).G |^ a = (1).G`. -/
theorem th67 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    subConj hG (GROUP_2.trivialSubgroup_isSubgroup hG) ha = GROUP_2.trivialSubgroup hG := by
  apply GROUP_2.th59 (subConj_isSubgroup hG _ _) (GROUP_2.trivialSubgroup_isSubgroup hG)
  apply TARSKI.extensionality; intro x
  rw [th58 hG (GROUP_2.trivialSubgroup_isSubgroup hG) ha, GROUP_2.trivialSubgroup_carrier, TARSKI.def1]
  constructor
  · rintro ⟨g, _, rfl, hg⟩
    rw [(TARSKI.def1 _ _).mp hg, th17 hG ha]
  · rintro rfl
    exact ⟨GROUP_1.oneG G, one_mem hG.1, (th17 hG ha).symm, (TARSKI.def1 _ _).mpr rfl⟩

/-- Mizar `GROUP_3:68`: `H |^ a = (1).G → H = (1).G`. -/
theorem th68 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier)
    (heq : subConj hG hH ha = GROUP_2.trivialSubgroup hG) :
    H = GROUP_2.trivialSubgroup hG := by
  have h1 := (th62 hG hH ha).1
  rw [← h1]
  have h2 : subConj hG (subConj_isSubgroup hG hH ha) (inv_mem hG.1 a) =
      subConj hG (GROUP_2.trivialSubgroup_isSubgroup hG) (inv_mem hG.1 a) := by
    apply GROUP_2.th59 (subConj_isSubgroup hG _ _) (subConj_isSubgroup hG _ _)
    rw [subConj_carrier, subConj_carrier, ← subConj_carrier hG hH ha, congrArg (fun M => M.carrier) heq]; rfl
  exact h2.trans (th67 hG (inv_mem hG.1 a))

/-- Mizar `GROUP_3:69`: `(Omega).G |^ a = (Omega).G`. -/
theorem th69 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    subConj hG (GROUP_2.th54 hG) ha = G := by
  apply GROUP_2.th59 (subConj_isSubgroup hG _ _) (GROUP_2.th54 hG)
  apply TARSKI.extensionality; intro x
  rw [th58 hG (GROUP_2.th54 hG) ha]
  constructor
  · rintro ⟨g, hg, rfl, _⟩; exact conj_mem hG.1 hg ha
  · intro hx
    exact ⟨conj G x (GROUP_1.invG G a), conj_mem hG.1 hx (inv_mem hG.1 a),
      (th25 hG hx ha).2.symm, conj_mem hG.1 hx (inv_mem hG.1 a)⟩

/-- Mizar `GROUP_3:70`: `H |^ a = G → H = G`. -/
theorem th70 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier)
    (heq : subConj hG hH ha = G) : H = G := by
  have h1 := (th62 hG hH ha).1
  rw [← h1]
  have h2 : subConj hG (subConj_isSubgroup hG hH ha) (inv_mem hG.1 a) =
      subConj hG (GROUP_2.th54 hG) (inv_mem hG.1 a) := by
    apply GROUP_2.th59 (subConj_isSubgroup hG _ _) (subConj_isSubgroup hG _ _)
    rw [subConj_carrier, subConj_carrier, ← subConj_carrier hG hH ha, congrArg (fun M => M.carrier) heq]; rfl
  exact h2.trans (th69 hG (inv_mem hG.1 a))

/-- Mizar `GROUP_3:71`: `Index H = Index (H |^ a)`. -/
theorem th71 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    GROUP_2.Index G H = GROUP_2.Index G (subConj hG hH ha) := by
  unfold GROUP_2.Index
  apply (CARD_1.th5 _ _).mp
  have hai := inv_mem hG.1 a
  refine equipotent_of_bij (fun A => setConjElem G A a) ?_ ?_ ?_
  · intro A hA
    rcases GROUP_2.mem_LeftCosets_iff.mp hA with ⟨g, hg, rfl⟩
    refine GROUP_2.mem_LeftCosets_iff.mpr ⟨conj G g a, conj_mem hG.1 hg ha, ?_⟩
    apply TARSKI.extensionality; intro x
    rw [th41 hG.1 ha, GROUP_2.th103 hG.1 (conj_mem hG.1 hg ha)]
    constructor
    · rintro ⟨u, _, rfl, hu⟩
      rcases (GROUP_2.th103 hG.1 hg).mp hu with ⟨h, hh, rfl, hhH⟩
      exact ⟨conj G h a, conj_mem hG.1 hh ha, th23 hG hg hh ha, (th58 hG hH ha).mpr ⟨h, hh, rfl, hhH⟩⟩
    · rintro ⟨v, _, rfl, hv⟩
      rcases (th58 hG hH ha).mp hv with ⟨h, hh, rfl, hhH⟩
      exact ⟨ALGSTR_0.mul G g h, mul_mem hG.1 hg hh, (th23 hG hg hh ha).symm,
        (GROUP_2.th103 hG.1 hg).mpr ⟨h, hh, rfl, hhH⟩⟩
  · intro A B hA hB heq
    have hAs : A ⊆ G.carrier := by rcases GROUP_2.mem_LeftCosets_iff.mp hA with ⟨_, _, rfl⟩; exact GROUP_2.setMul_sub G _ _
    have hBs : B ⊆ G.carrier := by rcases GROUP_2.mem_LeftCosets_iff.mp hB with ⟨_, _, rfl⟩; exact GROUP_2.setMul_sub G _ _
    have h1 := congrArg (fun X => setConjElem G X (GROUP_1.invG G a)) heq
    rwa [(th54 hG hAs ha).1, (th54 hG hBs ha).1] at h1
  · intro B hB
    rcases GROUP_2.mem_LeftCosets_iff.mp hB with ⟨g, hg, rfl⟩
    let A := GROUP_2.lCoset G (conj G g (GROUP_1.invG G a)) H
    refine ⟨A, GROUP_2.mem_LeftCosets_iff.mpr ⟨conj G g (GROUP_1.invG G a), conj_mem hG.1 hg hai, rfl⟩, ?_⟩
    apply TARSKI.extensionality; intro x
    rw [th41 hG.1 ha, GROUP_2.th103 hG.1 hg]
    constructor
    · rintro ⟨u, _, rfl, hu⟩
      rcases (GROUP_2.th103 hG.1 (conj_mem hG.1 hg hai)).mp hu with ⟨h, hh, rfl, hhH⟩
      rw [th23 hG (conj_mem hG.1 hg hai) hh ha, (th25 hG hg ha).2]
      exact ⟨conj G h a, conj_mem hG.1 hh ha, rfl, (th58 hG hH ha).mpr ⟨h, hh, rfl, hhH⟩⟩
    · rintro ⟨v, _, rfl, hv⟩
      rcases (th58 hG hH ha).mp hv with ⟨h, hh, rfl, hhH⟩
      exact ⟨ALGSTR_0.mul G (conj G g (GROUP_1.invG G a)) h, mul_mem hG.1 (conj_mem hG.1 hg hai) hh,
        by rw [th23 hG (conj_mem hG.1 hg hai) hh ha, (th25 hG hg ha).2],
        (GROUP_2.th103 hG.1 (conj_mem hG.1 hg hai)).mpr ⟨h, hh, rfl, hhH⟩⟩

/-- Mizar `GROUP_3:72`: finite `Left_Cosets H` → `Left_Cosets (H |^ a)` finite & equal index. -/
theorem th72 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier)
    (hfin : FINSET_1.isFinite (GROUP_2.LeftCosets G H)) :
    FINSET_1.isFinite (GROUP_2.LeftCosets G (subConj hG hH ha)) ∧
    GROUP_2.Index G H = GROUP_2.Index G (subConj hG hH ha) :=
  ⟨CARD_1.th38 ((CARD_1.th5 _ _).mpr (th71 hG hH ha)) hfin, th71 hG hH ha⟩

/-- Mizar `GROUP_3:73`: `G` commutative → `H |^ a = H`. -/
theorem th73 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hcomm : GROUP_1.isCommutative G) (hH : GROUP_2.isSubgroup H G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    subConj hG hH ha = H :=
  GROUP_2.th59 (subConj_isSubgroup hG hH ha) hH ((th56 hG).mp hcomm H.carrier a hH.2.2.1 ha)

-- ============================================================================
-- Section 5: Element Conjugacy & Conjugacy Classes (Def7-Def8, Th74-Th87)
-- ============================================================================

/-- Mizar `GROUP_3:def 7`: `a, b are_conjugated`. -/
def areConjElem (G : ALGSTR_0.MultMagma.{u}) (a b : TarskiSet.{u}) : Prop :=
  ∃ g, g ∈ G.carrier ∧ a = conj G b g

/-- Mizar `GROUP_3:74`: `a, b are_conjugated ↔ ∃ g ∈ G, b = a |^ g`. -/
theorem th74 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    areConjElem G a b ↔ ∃ g, g ∈ G.carrier ∧ b = conj G a g := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨GROUP_1.invG G g, inv_mem hG.1 g, (th25 hG hb hg).1.symm⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨GROUP_1.invG G g, inv_mem hG.1 g, (th25 hG ha hg).1.symm⟩

/-- Mizar `GROUP_3:75`: `a, a are_conjugated`. -/
theorem th75 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) : areConjElem G a a :=
  ⟨GROUP_1.oneG G, one_mem hG.1, (th19 hG ha).symm⟩

/-- Mizar `GROUP_3:76`: `a, b are_conjugated → b, a are_conjugated`. -/
theorem th76 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier)
    (h : areConjElem G a b) : areConjElem G b a :=
  (th74 hG ha hb).mp h

/-- Mizar `GROUP_3:77`: transitivity of element conjugacy. -/
theorem th77 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b c : TarskiSet.{u}} (_ha : a ∈ G.carrier) (_hb : b ∈ G.carrier) (hc : c ∈ G.carrier)
    (h1 : areConjElem G a b) (h2 : areConjElem G b c) : areConjElem G a c := by
  rcases h1 with ⟨g1, hg1, rfl⟩
  rcases h2 with ⟨g2, hg2, rfl⟩
  exact ⟨ALGSTR_0.mul G g2 g1, mul_mem hG.1 hg2 hg1, th24 hG hc hg2 hg1⟩

/-- Mizar `GROUP_3:78`: `a, 1_G are_conjugated ∨ 1_G, a are_conjugated → a = 1_G`. -/
theorem th78 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier)
    (h : areConjElem G a (GROUP_1.oneG G) ∨ areConjElem G (GROUP_1.oneG G) a) :
    a = GROUP_1.oneG G := by
  rcases h with ⟨g, hg, rfl⟩ | ⟨g, hg, h0⟩
  · exact th17 hG hg
  · exact th18 hG ha hg h0.symm

/-- Mizar `GROUP_3:def 8`: `con_class a = a |^ G`. -/
noncomputable def conClassElem (G : ALGSTR_0.MultMagma.{u}) (a : TarskiSet.{u}) : TarskiSet.{u} :=
  elemConjSet G a G.carrier

/-- Mizar `GROUP_3:79` & `GROUP_3:80`: `x ∈ con_class a ↔ ∃ b ∈ G, b = x ∧ a, b are_conjugated`. -/
theorem th79 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a x : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    x ∈ conClassElem G a ↔ ∃ b, b ∈ G.carrier ∧ b = x ∧ areConjElem G a b := by
  unfold conClassElem; rw [th42 hG.1 ha]
  constructor
  · rintro ⟨g, hg, rfl, _⟩
    exact ⟨conj G a g, conj_mem hG.1 ha hg, rfl, (th74 hG ha (conj_mem hG.1 ha hg)).mpr ⟨g, hg, rfl⟩⟩
  · rintro ⟨b, hb, rfl, hconj⟩
    rcases (th74 hG ha hb).mp hconj with ⟨g, hg, rfl⟩
    exact ⟨g, hg, rfl, hg⟩

theorem th80 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a x : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    x ∈ conClassElem G a ↔ ∃ b, b ∈ G.carrier ∧ b = x ∧ areConjElem G a b :=
  th79 hG ha

/-- Mizar `GROUP_3:81`: `a ∈ con_class b ↔ a, b are_conjugated`. -/
theorem th81 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    a ∈ conClassElem G b ↔ areConjElem G a b := by
  rw [th80 hG hb]
  exact ⟨fun ⟨c, hc, hca, hbc⟩ => hca ▸ th76 hG hb hc hbc,
         fun hab => ⟨a, ha, rfl, th76 hG ha hb hab⟩⟩

/-- Mizar `GROUP_3:82`: `a |^ g ∈ con_class a`. -/
theorem th82 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a g : TarskiSet.{u}} (ha : a ∈ G.carrier) (hg : g ∈ G.carrier) :
    conj G a g ∈ conClassElem G a :=
  (th81 hG (conj_mem hG.1 ha hg) ha).mpr ⟨g, hg, rfl⟩

/-- Mizar `GROUP_3:83`: `a ∈ con_class a`. -/
theorem th83 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) : a ∈ conClassElem G a :=
  (th81 hG ha ha).mpr (th75 hG ha)

/-- Mizar `GROUP_3:84`: `a ∈ con_class b → b ∈ con_class a`. -/
theorem th84 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier)
    (h : a ∈ conClassElem G b) : b ∈ conClassElem G a :=
  (th81 hG hb ha).mpr (th76 hG ha hb ((th81 hG ha hb).mp h))

/-- Mizar `GROUP_3:85`: `con_class a = con_class b ↔ con_class a meets con_class b`. -/
theorem th85 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    conClassElem G a = conClassElem G b ↔ ¬ XBOOLE_0.misses (conClassElem G a) (conClassElem G b) := by
  constructor
  · intro heq hmiss
    have hm : a ∈ conClassElem G a ∩ conClassElem G b :=
      (XBOOLE_0.def4 _ _ a).mpr ⟨th83 hG ha, heq ▸ th83 hG ha⟩
    rw [hmiss] at hm; exact (XBOOLE_0.empty_iff a).mp hm
  · intro hmeet
    rcases XBOOLE_0.th7 hmeet with ⟨c, hc⟩
    rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨hca, hcb⟩
    have hcG : c ∈ G.carrier := setConj_sub G _ _ c hca
    have h1 := (th81 hG hcG ha).mp hca
    have h2 := (th81 hG hcG hb).mp hcb
    have hab : areConjElem G a b := th77 hG ha hcG hb (th76 hG hcG ha h1) h2
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      have hxG : x ∈ G.carrier := setConj_sub G _ _ x hx
      exact (th81 hG hxG hb).mpr (th77 hG hxG ha hb ((th81 hG hxG ha).mp hx) hab)
    · intro hx
      have hxG : x ∈ G.carrier := setConj_sub G _ _ x hx
      exact (th81 hG hxG ha).mpr (th77 hG hxG hb ha ((th81 hG hxG hb).mp hx) (th76 hG ha hb hab))

/-- Mizar `GROUP_3:86`: `con_class a = {1_G} ↔ a = 1_G`. -/
theorem th86 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    conClassElem G a = TARSKI.singleton (GROUP_1.oneG G) ↔ a = GROUP_1.oneG G := by
  constructor
  · intro heq
    have hm := th83 hG ha
    rw [heq, TARSKI.def1] at hm; exact hm
  · rintro rfl
    exact th53 hG (fun _ h => h) hG.1

/-- Mizar `GROUP_3:87`: `con_class a * A = A * con_class a` (for `A ⊆ G.carrier`). -/
theorem th87 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a A : TarskiSet.{u}} (ha : a ∈ G.carrier) (_hA : A ⊆ G.carrier) :
    GROUP_2.setMul G (conClassElem G a) A = GROUP_2.setMul G A (conClassElem G a) := by
  apply TARSKI.extensionality; intro x
  rw [GROUP_2.th8 hG.1, GROUP_2.th8 hG.1]
  constructor
  · rintro ⟨b, c, hb, hc, rfl, hbC, hcA⟩
    refine ⟨c, conj G b c, hc, conj_mem hG.1 hb hc, ?_, hcA, ?_⟩
    · unfold conj; rw [← mul_assoc hG hc (mul_mem hG.1 (inv_mem hG.1 c) hb) hc, (th1 hG hb hc).2.2.2.2.2.2.2]
    · exact (th81 hG (conj_mem hG.1 hb hc) ha).mpr
        (th77 hG (conj_mem hG.1 hb hc) hb ha ⟨c, hc, rfl⟩ ((th81 hG hb ha).mp hbC))
  · rintro ⟨c, b, hc, hb, rfl, hcA, hbC⟩
    refine ⟨conj G b (GROUP_1.invG G c), c, conj_mem hG.1 hb (inv_mem hG.1 c), hc, ?_, ?_, hcA⟩
    · unfold conj; rw [inv_inv hG hc, mul_assoc hG (mul_mem hG.1 hc hb) (inv_mem hG.1 c) hc,
        inv_mul hG hc, mul_one hG (mul_mem hG.1 hc hb)]
    · exact (th81 hG (conj_mem hG.1 hb (inv_mem hG.1 c)) ha).mpr
        (th77 hG (conj_mem hG.1 hb (inv_mem hG.1 c)) hb ha ⟨GROUP_1.invG G c, inv_mem hG.1 c, rfl⟩ ((th81 hG hb ha).mp hbC))

-- ============================================================================
-- Section 6: Subset & Subgroup Conjugacy Classes (Def9-Def12, Th88-Th113)
-- ============================================================================

/-- Mizar `GROUP_3:def 9`: `A, B are_conjugated`. -/
def areConjSet (G : ALGSTR_0.MultMagma.{u}) (A B : TarskiSet.{u}) : Prop :=
  ∃ g, g ∈ G.carrier ∧ A = setConjElem G B g

/-- Mizar `GROUP_3:88`: `A, B are_conjugated ↔ ∃ g ∈ G, B = A |^ g`. -/
theorem th88 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A B : TarskiSet.{u}} (hA : A ⊆ G.carrier) (hB : B ⊆ G.carrier) :
    areConjSet G A B ↔ ∃ g, g ∈ G.carrier ∧ B = setConjElem G A g := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨GROUP_1.invG G g, inv_mem hG.1 g, (th54 hG hB hg).1.symm⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨GROUP_1.invG G g, inv_mem hG.1 g, (th54 hG hA hg).1.symm⟩

/-- Mizar `GROUP_3:89`: `A, A are_conjugated`. -/
theorem th89 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier) : areConjSet G A A :=
  ⟨GROUP_1.oneG G, one_mem hG.1, (th52 hG hA).symm⟩

/-- Mizar `GROUP_3:90`: symmetry of subset conjugacy. -/
theorem th90 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A B : TarskiSet.{u}} (hA : A ⊆ G.carrier) (hB : B ⊆ G.carrier)
    (h : areConjSet G A B) : areConjSet G B A :=
  (th88 hG hA hB).mp h

/-- Mizar `GROUP_3:91`: transitivity of subset conjugacy. -/
theorem th91 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A B C : TarskiSet.{u}} (h1 : areConjSet G A B) (h2 : areConjSet G B C) :
    areConjSet G A C := by
  rcases h1 with ⟨g1, hg1, rfl⟩
  rcases h2 with ⟨g2, hg2, rfl⟩
  exact ⟨ALGSTR_0.mul G g2 g1, mul_mem hG.1 hg2 hg1, th47 hG hg2 hg1⟩

/-- Mizar `GROUP_3:92`: `{a}, {b} are_conjugated ↔ a, b are_conjugated`. -/
theorem th92 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    areConjSet G (TARSKI.singleton a) (TARSKI.singleton b) ↔ areConjElem G a b := by
  constructor
  · rintro ⟨g, hg, heq⟩
    unfold setConjElem at heq; rw [th37 hG.1 hb hg] at heq
    exact ⟨g, hg, (TARSKI.def1 _ _).mp (heq ▸ (TARSKI.def1 a a).mpr rfl)⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, hg, by unfold setConjElem; rw [th37 hG.1 hb hg]⟩

/-- Mizar `GROUP_3:93`: `A, carr H1 are_conjugated → ∃ H2 subgroup, H2.carrier = A`. -/
theorem th93 {G H1 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH1 : GROUP_2.isSubgroup H1 G) {A : TarskiSet.{u}}
    (h : areConjSet G A H1.carrier) :
    ∃ H2, GROUP_2.isSubgroup H2 G ∧ H2.carrier = A := by
  rcases h with ⟨g, hg, rfl⟩
  exact ⟨subConj hG hH1 hg, subConj_isSubgroup hG hH1 hg, rfl⟩

/-- Mizar `GROUP_3:def 10`: `con_class A = { B ⊆ G : A, B are_conjugated }`. -/
noncomputable def conClassSet (G : ALGSTR_0.MultMagma.{u}) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool G.carrier)
    (fun B => areConjSet G A B))

/-- Mizar `GROUP_3:94` & `GROUP_3:95`: `B ∈ con_class A ↔ B ⊆ G ∧ A, B are_conjugated`. -/
theorem th94 {G : ALGSTR_0.MultMagma.{u}} {A x : TarskiSet.{u}} :
    x ∈ conClassSet G A ↔ x ⊆ G.carrier ∧ areConjSet G A x := by
  have hsp := Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.bool G.carrier)
    (fun B => areConjSet G A B)) x
  unfold conClassSet; rw [hsp, ZFMISC_1.def1]

theorem th95 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A B : TarskiSet.{u}} (hA : A ⊆ G.carrier) (hB : B ⊆ G.carrier) :
    A ∈ conClassSet G B ↔ areConjSet G A B := by
  rw [th94]; exact ⟨fun h => th90 hG hB hA h.2, fun h => ⟨hA, th90 hG hA hB h⟩⟩

/-- Mizar `GROUP_3:96`: `A |^ g ∈ con_class A`. -/
theorem th96 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A g : TarskiSet.{u}} (hA : A ⊆ G.carrier) (hg : g ∈ G.carrier) :
    setConjElem G A g ∈ conClassSet G A :=
  (th95 hG (setConj_sub G A _) hA).mpr ⟨g, hg, rfl⟩

/-- Mizar `GROUP_3:97`: `A ∈ con_class A`. -/
theorem th97 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier) : A ∈ conClassSet G A :=
  (th95 hG hA hA).mpr (th89 hG hA)

/-- Mizar `GROUP_3:98`: `A ∈ con_class B → B ∈ con_class A`. -/
theorem th98 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A B : TarskiSet.{u}} (hA : A ⊆ G.carrier) (hB : B ⊆ G.carrier)
    (h : A ∈ conClassSet G B) : B ∈ conClassSet G A :=
  (th95 hG hB hA).mpr (th90 hG hA hB ((th95 hG hA hB).mp h))

/-- Mizar `GROUP_3:99`: `con_class A = con_class B ↔ con_class A meets con_class B`. -/
theorem th99 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A B : TarskiSet.{u}} (hA : A ⊆ G.carrier) (hB : B ⊆ G.carrier) :
    conClassSet G A = conClassSet G B ↔ ¬ XBOOLE_0.misses (conClassSet G A) (conClassSet G B) := by
  constructor
  · intro heq hmiss
    have hm : A ∈ conClassSet G A ∩ conClassSet G B :=
      (XBOOLE_0.def4 _ _ A).mpr ⟨th97 hG hA, heq ▸ th97 hG hA⟩
    rw [hmiss] at hm; exact (XBOOLE_0.empty_iff A).mp hm
  · intro hmeet
    rcases XBOOLE_0.th7 hmeet with ⟨C, hC⟩
    rcases (XBOOLE_0.def4 _ _ C).mp hC with ⟨hCA, hCB⟩
    have hCG : C ⊆ G.carrier := (th94.mp hCA).1
    have hAB : areConjSet G A B := th91 hG (th90 hG hCG hA ((th95 hG hCG hA).mp hCA)) ((th95 hG hCG hB).mp hCB)
    apply TARSKI.extensionality; intro X
    constructor
    · intro hX
      have hXG := (th94.mp hX).1
      exact (th95 hG hXG hB).mpr (th91 hG ((th95 hG hXG hA).mp hX) hAB)
    · intro hX
      have hXG := (th94.mp hX).1
      exact (th95 hG hXG hA).mpr (th91 hG ((th95 hG hXG hB).mp hX) (th90 hG hA hB hAB))

/-- Mizar `GROUP_3:100`: `con_class {a} = { {b} : b ∈ con_class a }`. -/
theorem th100 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a x : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    x ∈ conClassSet G (TARSKI.singleton a) ↔ ∃ b, b ∈ conClassElem G a ∧ x = TARSKI.singleton b := by
  rw [th94]
  constructor
  · rintro ⟨hxs, g, hg, heq⟩
    have h1 := congrArg (fun Y => setConjElem G Y (GROUP_1.invG G g)) heq
    rw [(th54 hG hxs hg).1] at h1
    unfold setConjElem at h1; rw [th37 hG.1 ha (inv_mem hG.1 g)] at h1
    exact ⟨conj G a (GROUP_1.invG G g), th82 hG ha (inv_mem hG.1 g), h1.symm⟩
  · rintro ⟨b, hb, rfl⟩
    have hbG : b ∈ G.carrier := setConj_sub G _ _ b hb
    exact ⟨fun y hy => (TARSKI.def1 b y).mp hy ▸ hbG,
      (th92 hG ha hbG).mpr (th76 hG hbG ha ((th81 hG hbG ha).mp hb))⟩

/-- Mizar `GROUP_3:101`: `G` finite → `con_class A` finite. -/
theorem th101 {G : ALGSTR_0.MultMagma.{u}} (hGfin : FINSET_1.isFinite G.carrier) (A : TarskiSet.{u}) :
    FINSET_1.isFinite (conClassSet G A) :=
  FINSET_1.subset_isFinite (fun _x hx => (ZFMISC_1.def1 _ _).mpr (th94.mp hx).1)
    (FINSET_1.bool_isFinite hGfin)

/-- Mizar `GROUP_3:def 11`: `H1, H2 are_conjugated` as subgroups of `G`. -/
def areConjSub {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (H1 H2 : ALGSTR_0.MultMagma.{u}) (hH2 : GROUP_2.isSubgroup H2 G) : Prop :=
  ∃ g, ∃ hg : g ∈ G.carrier, H1 = subConj hG hH2 hg

/-- Mizar `GROUP_3:113`: `H1, H2 are_conjugated ↔ H1.carrier, H2.carrier are_conjugated`. -/
theorem th113 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH1 : GROUP_2.isSubgroup H1 G) (hH2 : GROUP_2.isSubgroup H2 G) :
    areConjSub hG H1 H2 hH2 ↔ areConjSet G H1.carrier H2.carrier := by
  constructor
  · rintro ⟨g, hg, rfl⟩; exact ⟨g, hg, rfl⟩
  · rintro ⟨g, hg, heq⟩
    exact ⟨g, hg, GROUP_2.th59 hH1 (subConj_isSubgroup hG hH2 hg) heq⟩

/-- Mizar `GROUP_3:102`: `H1, H2 are_conjugated ↔ ∃ g ∈ G, H2 = H1 |^ g`. -/
theorem th102 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH1 : GROUP_2.isSubgroup H1 G) (hH2 : GROUP_2.isSubgroup H2 G) :
    areConjSub hG H1 H2 hH2 ↔ areConjSub hG H2 H1 hH1 := by
  rw [th113 hG hH1 hH2, th113 hG hH2 hH1]
  exact ⟨th90 hG hH1.2.2.1 hH2.2.2.1, th90 hG hH2.2.2.1 hH1.2.2.1⟩

/-- Mizar `GROUP_3:103`: reflexivity of subgroup conjugacy. -/
theorem th103 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) : areConjSub hG H H hH :=
  (th113 hG hH hH).mpr (th89 hG hH.2.2.1)

/-- Mizar `GROUP_3:104`: symmetry of subgroup conjugacy. -/
theorem th104 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH1 : GROUP_2.isSubgroup H1 G) (hH2 : GROUP_2.isSubgroup H2 G)
    (h : areConjSub hG H1 H2 hH2) : areConjSub hG H2 H1 hH1 :=
  (th102 hG hH1 hH2).mp h

/-- Mizar `GROUP_3:105`: transitivity of subgroup conjugacy. -/
theorem th105 {G H1 H2 H3 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH1 : GROUP_2.isSubgroup H1 G) (hH2 : GROUP_2.isSubgroup H2 G) (hH3 : GROUP_2.isSubgroup H3 G)
    (h1 : areConjSub hG H1 H2 hH2) (h2 : areConjSub hG H2 H3 hH3) :
    areConjSub hG H1 H3 hH3 :=
  (th113 hG hH1 hH3).mpr (th91 hG ((th113 hG hH1 hH2).mp h1) ((th113 hG hH2 hH3).mp h2))

/-- Mizar `GROUP_3:def 12`: `con_class H ⊆ Subgroups G`. -/
noncomputable def conClassSub {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (H : ALGSTR_0.MultMagma.{u}) (_hH : GROUP_2.isSubgroup H G) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (Subgroups G)
    (fun x => ∃ H1, ∃ hH1 : GROUP_2.isSubgroup H1 G, x = encodeSubgroup H1 ∧ areConjSub hG H H1 hH1))

theorem mem_conClassSub_iff {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) {x : TarskiSet.{u}} :
    x ∈ conClassSub hG H hH ↔
      ∃ H1, ∃ hH1 : GROUP_2.isSubgroup H1 G, x = encodeSubgroup H1 ∧ areConjSub hG H H1 hH1 := by
  have hsp := Classical.choose_spec (XBOOLE_0.sch_separation (Subgroups G)
    (fun y => ∃ H1, ∃ hH1 : GROUP_2.isSubgroup H1 G, y = encodeSubgroup H1 ∧ areConjSub hG H H1 hH1)) x
  constructor
  · intro h; exact (hsp.mp h).2
  · rintro ⟨H1, hH1, rfl, hc⟩
    exact hsp.mpr ⟨mem_Subgroups_iff.mpr ⟨H1, hH1, rfl⟩, H1, hH1, rfl, hc⟩

/-- Mizar `GROUP_3:106`: `x ∈ con_class H → x ∈ Subgroups G`. -/
theorem th106 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) {x : TarskiSet.{u}} (hx : x ∈ conClassSub hG H hH) :
    x ∈ Subgroups G := by
  rcases (mem_conClassSub_iff hG hH).mp hx with ⟨H1, hH1, rfl, _⟩
  exact mem_Subgroups_iff.mpr ⟨H1, hH1, rfl⟩

/-- Mizar `GROUP_3:107`: `H1 ∈ con_class H2 ↔ H1, H2 are_conjugated`. -/
theorem th107 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH1 : GROUP_2.isSubgroup H1 G) (hH2 : GROUP_2.isSubgroup H2 G) :
    encodeSubgroup H1 ∈ conClassSub hG H2 hH2 ↔ areConjSub hG H1 H2 hH2 := by
  rw [mem_conClassSub_iff]
  constructor
  · rintro ⟨H', hH', heq, hc⟩
    have h1 := encodeSubgroup_inj heq
    subst h1
    exact th104 hG hH2 hH1 hc
  · intro hc
    exact ⟨H1, hH1, rfl, th104 hG hH1 hH2 hc⟩

/-- Mizar `GROUP_3:108`: `H |^ g ∈ con_class H`. -/
theorem th108 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) {g : TarskiSet.{u}} (hg : g ∈ G.carrier) :
    encodeSubgroup (subConj hG hH hg) ∈ conClassSub hG H hH :=
  (th107 hG (subConj_isSubgroup hG hH hg) hH).mpr ⟨g, hg, rfl⟩

/-- Mizar `GROUP_3:109`: `H ∈ con_class H`. -/
theorem th109 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) : encodeSubgroup H ∈ conClassSub hG H hH :=
  (th107 hG hH hH).mpr (th103 hG hH)

/-- Mizar `GROUP_3:110`: `H1 ∈ con_class H2 → H2 ∈ con_class H1`. -/
theorem th110 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH1 : GROUP_2.isSubgroup H1 G) (hH2 : GROUP_2.isSubgroup H2 G)
    (h : encodeSubgroup H1 ∈ conClassSub hG H2 hH2) :
    encodeSubgroup H2 ∈ conClassSub hG H1 hH1 :=
  (th107 hG hH2 hH1).mpr (th104 hG hH1 hH2 ((th107 hG hH1 hH2).mp h))

/-- Mizar `GROUP_3:111`: `con_class H1 = con_class H2 ↔ con_class H1 meets con_class H2`. -/
theorem th111 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH1 : GROUP_2.isSubgroup H1 G) (hH2 : GROUP_2.isSubgroup H2 G) :
    conClassSub hG H1 hH1 = conClassSub hG H2 hH2 ↔
      ¬ XBOOLE_0.misses (conClassSub hG H1 hH1) (conClassSub hG H2 hH2) := by
  constructor
  · intro heq hmiss
    have hm : encodeSubgroup H1 ∈ conClassSub hG H1 hH1 ∩ conClassSub hG H2 hH2 :=
      (XBOOLE_0.def4 _ _ _).mpr ⟨th109 hG hH1, heq ▸ th109 hG hH1⟩
    rw [hmiss] at hm; exact (XBOOLE_0.empty_iff _).mp hm
  · intro hmeet
    rcases XBOOLE_0.th7 hmeet with ⟨x, hx⟩
    rcases (XBOOLE_0.def4 _ _ x).mp hx with ⟨hx1, hx2⟩
    rcases (mem_conClassSub_iff hG hH1).mp hx1 with ⟨H3, hH3, rfl, hc13⟩
    have hc32 := (th107 hG hH3 hH2).mp hx2
    have hc12 := th105 hG hH1 hH3 hH2 hc13 hc32
    apply TARSKI.extensionality; intro y
    constructor
    · intro hy
      rcases (mem_conClassSub_iff hG hH1).mp hy with ⟨K, hK, rfl, h1K⟩
      exact (th107 hG hK hH2).mpr (th105 hG hK hH1 hH2 (th104 hG hH1 hK h1K) hc12)
    · intro hy
      rcases (mem_conClassSub_iff hG hH2).mp hy with ⟨K, hK, rfl, h2K⟩
      exact (th107 hG hK hH1).mpr (th105 hG hK hH2 hH1 (th104 hG hH2 hK h2K) (th104 hG hH1 hH2 hc12))

/-- Mizar `GROUP_3:112`: `G` finite → `con_class H` finite. -/
theorem th112 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hGfin : FINSET_1.isFinite G.carrier) (hH : GROUP_2.isSubgroup H G) :
    FINSET_1.isFinite (conClassSub hG H hH) :=
  FINSET_1.subset_isFinite (fun _ hx => th106 hG hH hx) (th15 hGfin)

-- ============================================================================
-- Section 7: Normal Subgroups (Def13, Registration, Th114 - Th128)
-- ============================================================================

/-- Mizar `GROUP_3:def 13`: `H` is a normal subgroup of `G`. -/
def isNormal {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (H : ALGSTR_0.MultMagma.{u}) (hH : GROUP_2.isSubgroup H G) : Prop :=
  ∀ a, ∀ ha : a ∈ G.carrier, subConj hG hH ha = H

/-- Mizar `GROUP_3:114` (and registration): `(1).G` and `(Omega).G` are normal. -/
theorem th114 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    isNormal hG (GROUP_2.trivialSubgroup hG) (GROUP_2.trivialSubgroup_isSubgroup hG) ∧
    isNormal hG G (GROUP_2.th54 hG) :=
  ⟨fun _ ha => th67 hG ha, fun _ ha => th69 hG ha⟩

/-- Mizar `GROUP_3:115`: intersection of normal subgroups is normal. -/
theorem th115 {G N1 N2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN1 : GROUP_2.isSubgroup N1 G) (hN2 : GROUP_2.isSubgroup N2 G)
    (hn1 : isNormal hG N1 hN1) (hn2 : isNormal hG N2 hN2) :
    isNormal hG (GROUP_2.subMeet hG hN1 hN2) (GROUP_2.subMeet_isSubgroup hG hN1 hN2) := by
  intro a ha
  rw [th63 hG hN1 hN2 ha]
  apply GROUP_2.th59 (GROUP_2.subMeet_isSubgroup hG _ _) (GROUP_2.subMeet_isSubgroup hG _ _)
  rw [GROUP_2.subMeet_carrier, GROUP_2.subMeet_carrier, hn1 a ha, hn2 a ha]

/-- Mizar `GROUP_3:116`: in a commutative group, every subgroup is normal. -/
theorem th116 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hcomm : GROUP_1.isCommutative G) (hH : GROUP_2.isSubgroup H G) :
    isNormal hG H hH :=
  fun _ ha => th73 hG hcomm hH ha

/-- Mizar `GROUP_3:117`: `H` normal ↔ `∀ a ∈ G, a * H = H * a`. -/
theorem th117 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) :
    isNormal hG H hH ↔ ∀ a, a ∈ G.carrier → GROUP_2.lCoset G a H = GROUP_2.rCoset G H a := by
  constructor
  · intro hn a ha
    have hc : (subConj hG hH ha).carrier = H.carrier := congrArg (fun M => M.carrier) (hn a ha)
    rw [th59 hG hH ha] at hc
    -- a" * H * a = H  =>  a * (a" * H * a) = a * H  =>  H * a = a * H
    have h1 := congrArg (GROUP_2.lMul G a) hc
    unfold GROUP_2.lMul GROUP_2.rMul GROUP_2.lCoset GROUP_2.carr at h1
    unfold GROUP_2.lMul at h1
    rw [← GROUP_2.th10 hG.1 hG.2.2 (TARSKI.singleton a) (GROUP_2.setMul G (TARSKI.singleton (GROUP_1.invG G a)) H.carrier) (TARSKI.singleton a),
        ← GROUP_2.th10 hG.1 hG.2.2 (TARSKI.singleton a) (TARSKI.singleton (GROUP_1.invG G a)) H.carrier,
        GROUP_2.th18 hG.1 ha (inv_mem hG.1 a), mul_inv hG ha] at h1
    have h1' : GROUP_2.rCoset G H a = GROUP_2.lCoset G a H := by
      have h109 := (GROUP_2.th109 hG hH).1
      unfold GROUP_2.lCoset GROUP_2.lMul GROUP_2.carr at h109
      rw [h109] at h1
      exact h1
    exact h1'.symm
  · intro hall a ha
    apply GROUP_2.th59 (subConj_isSubgroup hG hH ha) hH
    rw [th59 hG hH ha, hall (GROUP_1.invG G a) (inv_mem hG.1 a)]
    unfold GROUP_2.rMul GROUP_2.rCoset GROUP_2.carr
    unfold GROUP_2.rMul
    rw [GROUP_2.th10 hG.1 hG.2.2 H.carrier (TARSKI.singleton (GROUP_1.invG G a)) (TARSKI.singleton a),
        GROUP_2.th18 hG.1 (inv_mem hG.1 a) ha, inv_mul hG ha]
    exact (GROUP_2.th109 hG hH).2

/-- Mizar `GROUP_3:118`: `H` normal ↔ `∀ a ∈ G, a * H ⊆ H * a`. -/
theorem th118 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) :
    isNormal hG H hH ↔ ∀ a, a ∈ G.carrier → GROUP_2.lCoset G a H ⊆ GROUP_2.rCoset G H a := by
  rw [th117 hG hH]
  constructor
  · intro hall a ha; rw [hall a ha]
  · intro hsub a ha
    apply eq_of_sub (hsub a ha)
    intro _x hx
    rcases (GROUP_2.th104 hG.1 ha).mp hx with ⟨h, hh, rfl, hhH⟩
    -- h * a = (a" * h")", and a" * h" ∈ a" * H ⊆ H * a" => a" * h" = h' * a" => h * a = a * h'"
    have h1 : ALGSTR_0.mul G (GROUP_1.invG G a) (GROUP_1.invG G h) ∈ GROUP_2.rCoset G H (GROUP_1.invG G a) :=
      hsub (GROUP_1.invG G a) (inv_mem hG.1 a) _
        ((GROUP_2.th103 hG.1 (inv_mem hG.1 a)).mpr ⟨GROUP_1.invG G h, inv_mem hG.1 h, rfl, GROUP_2.th51 hG hH hhH⟩)
    rcases (GROUP_2.th104 hG.1 (inv_mem hG.1 a)).mp h1 with ⟨k, hk, heq, hkH⟩
    have hinv := congrArg (GROUP_1.invG G) heq
    rw [inv_mul_rev hG (inv_mem hG.1 a) (inv_mem hG.1 h), inv_inv hG hh,
        inv_mul_rev hG hk (inv_mem hG.1 a), inv_inv hG ha] at hinv
    exact (GROUP_2.th103 hG.1 ha).mpr ⟨GROUP_1.invG G k, inv_mem hG.1 k, hinv, GROUP_2.th51 hG hH hkH⟩

/-- Mizar `GROUP_3:119`: `H` normal ↔ `∀ a ∈ G, H * a ⊆ a * H`. -/
theorem th119 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) :
    isNormal hG H hH ↔ ∀ a, a ∈ G.carrier → GROUP_2.rCoset G H a ⊆ GROUP_2.lCoset G a H := by
  rw [th117 hG hH]
  constructor
  · intro hall a ha; rw [hall a ha]
  · intro hsub a ha
    apply eq_of_sub _ (hsub a ha)
    intro x hx
    rcases (GROUP_2.th103 hG.1 ha).mp hx with ⟨h, hh, rfl, hhH⟩
    have h1 : ALGSTR_0.mul G (GROUP_1.invG G h) (GROUP_1.invG G a) ∈ GROUP_2.lCoset G (GROUP_1.invG G a) H :=
      hsub (GROUP_1.invG G a) (inv_mem hG.1 a) _
        ((GROUP_2.th104 hG.1 (inv_mem hG.1 a)).mpr ⟨GROUP_1.invG G h, inv_mem hG.1 h, rfl, GROUP_2.th51 hG hH hhH⟩)
    rcases (GROUP_2.th103 hG.1 (inv_mem hG.1 a)).mp h1 with ⟨k, hk, heq, hkH⟩
    have hinv := congrArg (GROUP_1.invG G) heq
    rw [inv_mul_rev hG (inv_mem hG.1 h) (inv_mem hG.1 a), inv_inv hG hh,
        inv_mul_rev hG (inv_mem hG.1 a) hk, inv_inv hG ha] at hinv
    exact (GROUP_2.th104 hG.1 ha).mpr ⟨GROUP_1.invG G k, inv_mem hG.1 k, hinv, GROUP_2.th51 hG hH hkH⟩

/-- Mizar `GROUP_3:120`: `H` normal ↔ `∀ A ⊆ G, A * H = H * A`. -/
theorem th120 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) :
    isNormal hG H hH ↔ ∀ A, A ⊆ G.carrier → GROUP_2.setSubMul G A H = GROUP_2.subSetMul G H A := by
  rw [th117 hG hH]
  constructor
  · intro hall A hA
    apply TARSKI.extensionality; intro x
    unfold GROUP_2.setSubMul GROUP_2.subSetMul
    rw [GROUP_2.th8 hG.1, GROUP_2.th8 hG.1]
    constructor
    · rintro ⟨a, h, ha, hh, rfl, haA, hhH⟩
      have hm : ALGSTR_0.mul G a h ∈ GROUP_2.rCoset G H a :=
        hall a ha ▸ (GROUP_2.th103 hG.1 ha).mpr ⟨h, hh, rfl, hhH⟩
      rcases (GROUP_2.th104 hG.1 ha).mp hm with ⟨h', hh', heq, hh'H⟩
      exact ⟨h', a, hh', ha, heq, hh'H, haA⟩
    · rintro ⟨h, a, hh, ha, rfl, hhH, haA⟩
      have hm : ALGSTR_0.mul G h a ∈ GROUP_2.lCoset G a H :=
        (hall a ha).symm ▸ (GROUP_2.th104 hG.1 ha).mpr ⟨h, hh, rfl, hhH⟩
      rcases (GROUP_2.th103 hG.1 ha).mp hm with ⟨h', hh', heq, hh'H⟩
      exact ⟨a, h', ha, hh', heq, haA, hh'H⟩
  · intro hall a ha
    exact hall (TARSKI.singleton a) (fun x hx => (TARSKI.def1 a x).mp hx ▸ ha)

/-- Mizar `GROUP_3:121`: `H` normal ↔ `∀ a ∈ G, H is Subgroup of H |^ a`. -/
theorem th121 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) :
    isNormal hG H hH ↔ ∀ a, ∀ ha : a ∈ G.carrier, GROUP_2.isSubgroup H (subConj hG hH ha) := by
  constructor
  · intro hn a ha; rw [hn a ha]; exact GROUP_2.th54 (GROUP_2.isSubgroup_isGroup hG hH)
  · intro hall a ha
    apply GROUP_2.th59 (subConj_isSubgroup hG hH ha) hH
    apply eq_of_sub _ (hall a ha).2.2.1
    intro x hx
    rcases (th58 hG hH ha).mp hx with ⟨g, hg, rfl, hgH⟩
    have hm := (hall (GROUP_1.invG G a) (inv_mem hG.1 a)).2.2.1 g hgH
    rcases (th58 hG hH (inv_mem hG.1 a)).mp hm with ⟨k, hk, heq, hkH⟩
    rw [heq, (th25 hG hk ha).2]; exact hkH

/-- Mizar `GROUP_3:122`: `H` normal ↔ `∀ a ∈ G, H |^ a is Subgroup of H`. -/
theorem th122 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) :
    isNormal hG H hH ↔ ∀ a, ∀ ha : a ∈ G.carrier, GROUP_2.isSubgroup (subConj hG hH ha) H := by
  constructor
  · intro hn a ha; rw [hn a ha]; exact GROUP_2.th54 (GROUP_2.isSubgroup_isGroup hG hH)
  · intro hall a ha
    apply GROUP_2.th59 (subConj_isSubgroup hG hH ha) hH
    apply eq_of_sub (hall a ha).2.2.1
    intro g hgH
    have hg := hH.2.2.1 g hgH
    have hk : conj G g (GROUP_1.invG G a) ∈ H.carrier :=
      (hall (GROUP_1.invG G a) (inv_mem hG.1 a)).2.2.1 _
        ((th58 hG hH (inv_mem hG.1 a)).mpr ⟨g, hg, rfl, hgH⟩)
    exact (th58 hG hH ha).mpr ⟨conj G g (GROUP_1.invG G a), conj_mem hG.1 hg (inv_mem hG.1 a),
      (th25 hG hg ha).2.symm, hk⟩

/-- Mizar `GROUP_3:123`: `H` normal ↔ `con_class H = {H}`. -/
theorem th123 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) :
    isNormal hG H hH ↔ conClassSub hG H hH = TARSKI.singleton (encodeSubgroup H) := by
  constructor
  · intro hn
    apply TARSKI.extensionality; intro x
    rw [mem_conClassSub_iff, TARSKI.def1]
    constructor
    · rintro ⟨H1, hH1, rfl, hc⟩
      rcases (th102 hG hH hH1).mp hc with ⟨g, hg, rfl⟩
      rw [hn g hg]
    · rintro rfl; exact ⟨H, hH, rfl, th103 hG hH⟩
  · intro heq a ha
    have hm := th108 hG hH ha
    rw [heq, TARSKI.def1] at hm
    exact encodeSubgroup_inj hm

/-- Mizar `GROUP_3:124`: `H` normal ↔ `∀ a ∈ H, con_class a ⊆ H.carrier`. -/
theorem th124 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) :
    isNormal hG H hH ↔ ∀ a, a ∈ H.carrier → conClassElem G a ⊆ H.carrier := by
  rw [th122 hG hH]
  constructor
  · intro hall a haH x hx
    have ha := hH.2.2.1 a haH
    rcases (th42 hG.1 ha).mp hx with ⟨g, hg, rfl, _⟩
    exact (hall g hg).2.2.1 _ ((th58 hG hH hg).mpr ⟨a, ha, rfl, haH⟩)
  · intro hall a ha
    apply GROUP_2.th57 (subConj_isSubgroup hG hH ha) hH
    intro x hx
    rcases (th58 hG hH ha).mp hx with ⟨g, hg, rfl, hgH⟩
    exact hall g hgH _ (th82 hG hg ha)

/-- Mizar `GROUP_3:125`: normal subgroups commute: `N1 * N2 = N2 * N1`. -/
theorem th125 {G N1 N2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN1 : GROUP_2.isSubgroup N1 G) (hN2 : GROUP_2.isSubgroup N2 G)
    (hn2 : isNormal hG N2 hN2) :
    GROUP_2.setMul G N1.carrier N2.carrier = GROUP_2.setMul G N2.carrier N1.carrier :=
  (th120 hG hN2).mp hn2 N1.carrier hN1.2.2.1

/-- Mizar `GROUP_3:126`: product of two normal subgroups is the carrier of a normal subgroup. -/
theorem th126 {G N1 N2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN1 : GROUP_2.isSubgroup N1 G) (hN2 : GROUP_2.isSubgroup N2 G)
    (hn1 : isNormal hG N1 hN1) (hn2 : isNormal hG N2 hN2) :
    ∃ N, ∃ hN : GROUP_2.isSubgroup N G, isNormal hG N hN ∧ N.carrier = GROUP_2.setMul G N1.carrier N2.carrier := by
  have hsub : GROUP_2.setMul G N1.carrier N2.carrier ⊆ G.carrier := GROUP_2.setMul_sub G _ _
  have hne : GROUP_2.setMul G N1.carrier N2.carrier ≠ ∅ := by
    have hm : GROUP_1.oneG G ∈ GROUP_2.setMul G N1.carrier N2.carrier :=
      (GROUP_2.th8 hG.1).mpr ⟨GROUP_1.oneG G, GROUP_1.oneG G, one_mem hG.1, one_mem hG.1,
        (mul_one hG (one_mem hG.1)).symm, GROUP_2.th46 hG hN1, GROUP_2.th46 hG hN2⟩
    exact fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hm)
  have hcomm := th125 hG hN1 hN2 hn2
  have hmul : ∀ x y, x ∈ GROUP_2.setMul G N1.carrier N2.carrier →
      y ∈ GROUP_2.setMul G N1.carrier N2.carrier →
      ALGSTR_0.mul G x y ∈ GROUP_2.setMul G N1.carrier N2.carrier := by
    intro x y hx hy
    rcases (GROUP_2.th8 hG.1).mp hx with ⟨a1, b1, ha1, hb1, rfl, ha1N, hb1N⟩
    rcases (GROUP_2.th8 hG.1).mp hy with ⟨a2, b2, ha2, hb2, rfl, ha2N, hb2N⟩
    have hba : ALGSTR_0.mul G b1 a2 ∈ GROUP_2.setMul G N1.carrier N2.carrier :=
      hcomm ▸ (GROUP_2.th8 hG.1).mpr ⟨b1, a2, hb1, ha2, rfl, hb1N, ha2N⟩
    rcases (GROUP_2.th8 hG.1).mp hba with ⟨a2', b1', ha2', hb1', heq, ha2'N, hb1'N⟩
    have hrew : ALGSTR_0.mul G (ALGSTR_0.mul G a1 b1) (ALGSTR_0.mul G a2 b2) =
        ALGSTR_0.mul G (ALGSTR_0.mul G a1 a2') (ALGSTR_0.mul G b1' b2) := by
      rw [mul_assoc hG ha1 hb1 (mul_mem hG.1 ha2 hb2), ← mul_assoc hG hb1 ha2 hb2, heq,
          mul_assoc hG ha2' hb1' hb2, ← mul_assoc hG ha1 ha2' (mul_mem hG.1 hb1' hb2)]
    rw [hrew]
    exact (GROUP_2.th8 hG.1).mpr ⟨ALGSTR_0.mul G a1 a2', ALGSTR_0.mul G b1' b2,
      mul_mem hG.1 ha1 ha2', mul_mem hG.1 hb1' hb2, rfl,
      GROUP_2.th50 hG.1 hN1 ha1N ha2'N, GROUP_2.th50 hG.1 hN2 hb1'N hb2N⟩
  have hinv : ∀ x, x ∈ GROUP_2.setMul G N1.carrier N2.carrier →
      GROUP_1.invG G x ∈ GROUP_2.setMul G N1.carrier N2.carrier := by
    intro x hx
    rcases (GROUP_2.th8 hG.1).mp hx with ⟨a, b, ha, hb, rfl, haN, hbN⟩
    rw [inv_mul_rev hG ha hb]
    exact hcomm ▸ (GROUP_2.th8 hG.1).mpr ⟨GROUP_1.invG G b, GROUP_1.invG G a,
      inv_mem hG.1 b, inv_mem hG.1 a, rfl, GROUP_2.th51 hG hN2 hbN, GROUP_2.th51 hG hN1 haN⟩
  let N := GROUP_2.mkSubgroup hG hsub hne hmul hinv
  have hN : GROUP_2.isSubgroup N G := GROUP_2.mkSubgroup_isSubgroup hG hsub hne hmul hinv
  refine ⟨N, hN, ?_, rfl⟩
  refine (th122 hG hN).mpr fun g hg => GROUP_2.th57 (subConj_isSubgroup hG hN hg) hN fun x hx => ?_
  rcases (th58 hG hN hg).mp hx with ⟨u, _, rfl, hu⟩
  rcases (GROUP_2.th8 hG.1).mp hu with ⟨a, b, ha, hb, rfl, haN, hbN⟩
  rw [th23 hG ha hb hg]
  have ha' : conj G a g ∈ N1.carrier := (th124 hG hN1).mp hn1 a haN _ (th82 hG ha hg)
  have hb' : conj G b g ∈ N2.carrier := (th124 hG hN2).mp hn2 b hbN _ (th82 hG hb hg)
  exact (GROUP_2.th8 hG.1).mpr ⟨conj G a g, conj G b g, conj_mem hG.1 ha hg, conj_mem hG.1 hb hg, rfl, ha', hb'⟩

/-- Mizar `GROUP_3:127`: normal `N` has `Left_Cosets N = Right_Cosets N`. -/
theorem th127 {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hn : isNormal hG N hN) :
    GROUP_2.LeftCosets G N = GROUP_2.RightCosets G N := by
  apply TARSKI.extensionality; intro A
  rw [GROUP_2.mem_LeftCosets_iff, GROUP_2.mem_RightCosets_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, (th117 hG hN).mp hn a ha⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, ((th117 hG hN).mp hn a ha).symm⟩

private theorem rCoset_eq_self_iff {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    a ∈ H.carrier ↔ GROUP_2.rCoset G H a = H.carrier := by
  constructor
  · intro haH
    apply TARSKI.extensionality; intro x
    rw [GROUP_2.th104 hG.1 ha]
    constructor
    · rintro ⟨g, _, rfl, hgH⟩; exact GROUP_2.th50 hG.1 hH hgH haH
    · intro hxH
      exact ⟨ALGSTR_0.mul G x (GROUP_1.invG G a), mul_mem hG.1 (hH.2.2.1 x hxH) (inv_mem hG.1 a),
        (th1 hG (hH.2.2.1 x hxH) ha).2.1.symm, GROUP_2.th50 hG.1 hH hxH (GROUP_2.th51 hG hH haH)⟩
  · intro heq; exact heq ▸ (GROUP_2.th108 hG hH ha).2

private theorem rCoset_eq_or_misses {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    GROUP_2.rCoset G H a = GROUP_2.rCoset G H b ∨
      XBOOLE_0.misses (GROUP_2.rCoset G H a) (GROUP_2.rCoset G H b) := by
  by_cases hm : XBOOLE_0.misses (GROUP_2.rCoset G H a) (GROUP_2.rCoset G H b)
  · exact Or.inr hm
  · left
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hm
    rcases (XBOOLE_0.def4 _ _ x).mp hx with ⟨hxa, hxb⟩
    rcases (GROUP_2.th104 hG.1 ha).mp hxa with ⟨h1, hh1, rfl, hh1H⟩
    rcases (GROUP_2.th104 hG.1 hb).mp hxb with ⟨h2, hh2, heq, hh2H⟩
    have hab : ALGSTR_0.mul G a (GROUP_1.invG G b) ∈ H.carrier := by

      have h4 : ALGSTR_0.mul G a (GROUP_1.invG G b) = ALGSTR_0.mul G (GROUP_1.invG G h1) h2 := by
        have h5 := congrArg (fun z => ALGSTR_0.mul G z (GROUP_1.invG G b)) heq
        rw [mul_assoc hG hh2 hb (inv_mem hG.1 b), mul_inv hG hb, mul_one hG hh2] at h5
        have h6 := congrArg (fun z => ALGSTR_0.mul G (GROUP_1.invG G h1) z) h5
        rw [mul_assoc hG hh1 ha (inv_mem hG.1 b),
            ← mul_assoc hG (inv_mem hG.1 h1) hh1 (mul_mem hG.1 ha (inv_mem hG.1 b)),
            inv_mul hG hh1, one_mul hG (mul_mem hG.1 ha (inv_mem hG.1 b))] at h6
        exact h6
      rw [h4]; exact GROUP_2.th50 hG.1 hH (GROUP_2.th51 hG hH hh1H) hh2H
    have hba : ALGSTR_0.mul G b (GROUP_1.invG G a) ∈ H.carrier := by
      have hinv := GROUP_2.th51 hG hH hab
      rw [inv_mul_rev hG ha (inv_mem hG.1 b), inv_inv hG hb] at hinv
      exact hinv
    apply TARSKI.extensionality; intro y
    rw [GROUP_2.th104 hG.1 ha, GROUP_2.th104 hG.1 hb]
    constructor
    · rintro ⟨g, hg, rfl, hgH⟩
      refine ⟨ALGSTR_0.mul G g (ALGSTR_0.mul G a (GROUP_1.invG G b)),
        mul_mem hG.1 hg (mul_mem hG.1 ha (inv_mem hG.1 b)), ?_, GROUP_2.th50 hG.1 hH hgH hab⟩
      rw [mul_assoc hG hg (mul_mem hG.1 ha (inv_mem hG.1 b)) hb, (th1 hG ha hb).2.1]
    · rintro ⟨g, hg, rfl, hgH⟩
      refine ⟨ALGSTR_0.mul G g (ALGSTR_0.mul G b (GROUP_1.invG G a)),
        mul_mem hG.1 hg (mul_mem hG.1 hb (inv_mem hG.1 a)), ?_, GROUP_2.th50 hG.1 hH hgH hba⟩
      rw [mul_assoc hG hg (mul_mem hG.1 hb (inv_mem hG.1 a)) ha, (th1 hG hb ha).2.1]

private theorem eq_of_sub_of_card_eq_two {A B : TarskiSet.{u}}
    (hfin : FINSET_1.isFinite B) (hsub : A ⊆ B)
    (hA : CARD_1.card A = CARD_1.num2) (hB : CARD_1.card B = CARD_1.num2) :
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
  have h2n : ORDINAL1.isNatural CARD_1.num2 := ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural)
  rw [CARD_2.th41 hfinA hxA, hA, hB, ← NAT_1.th38 h2n] at hle
  have hmem : CARD_1.num2 ∈ CARD_1.num2 :=
    hle _ (by rw [ORDINAL1.succ_def]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))
  exact ORDINAL1.not_mem_self CARD_1.num2 hmem

/-- Mizar `GROUP_3:128`: subgroup of index 2 is normal. -/
theorem th128 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G)
    (hfin : FINSET_1.isFinite (GROUP_2.LeftCosets G H))
    (hidx : GROUP_2.Index G H = CARD_1.num2) :
    isNormal hG H hH := by
  refine (th117 hG hH).mpr fun a ha => ?_
  by_cases haH : a ∈ H.carrier
  · rw [(GROUP_2.th113 hG hH ha).mp haH, (rCoset_eq_self_iff hG hH ha).mp haH]; rfl
  · have hlne : GROUP_2.lCoset G a H ≠ H.carrier := fun h =>
      haH ((GROUP_2.th113 hG hH ha).mpr h)
    have hrne : GROUP_2.rCoset G H a ≠ H.carrier := fun h =>
      haH ((rCoset_eq_self_iff hG hH ha).mpr h)
    have hLsub : TARSKI.upair H.carrier (GROUP_2.lCoset G a H) ⊆ GROUP_2.LeftCosets G H := by
      intro X hX
      rcases (TARSKI.def2 _ _ X).mp hX with rfl | rfl
      · exact (GROUP_2.th135 hG hH).1
      · exact GROUP_2.mem_LeftCosets_iff.mpr ⟨a, ha, rfl⟩
    have hRsub : TARSKI.upair H.carrier (GROUP_2.rCoset G H a) ⊆ GROUP_2.RightCosets G H := by
      intro X hX
      rcases (TARSKI.def2 _ _ X).mp hX with rfl | rfl
      · exact (GROUP_2.th135 hG hH).2
      · exact GROUP_2.mem_RightCosets_iff.mpr ⟨a, ha, rfl⟩
    have hLeq : GROUP_2.LeftCosets G H = TARSKI.upair H.carrier (GROUP_2.lCoset G a H) :=
      (eq_of_sub_of_card_eq_two hfin hLsub (CARD_2.th57 hlne.symm) hidx).symm
    have hRfin : FINSET_1.isFinite (GROUP_2.RightCosets G H) :=
      (GROUP_2.th146 hG hH hfin).2.1
    have hRcard : CARD_1.card (GROUP_2.RightCosets G H) = CARD_1.num2 :=
      ((GROUP_2.th145 hG hH).2.symm).trans hidx
    have hReq : GROUP_2.RightCosets G H = TARSKI.upair H.carrier (GROUP_2.rCoset G H a) :=
      (eq_of_sub_of_card_eq_two hRfin hRsub (CARD_2.th57 hrne.symm) hRcard).symm
    have hlmiss : XBOOLE_0.misses H.carrier (GROUP_2.lCoset G a H) :=
      Classical.byContradiction fun hm => by
        have heq := (GROUP_2.th115 hG hH (one_mem hG.1) ha).mpr (by rw [(GROUP_2.th109 hG hH).1]; exact hm)
        rw [(GROUP_2.th109 hG hH).1] at heq
        exact hlne heq.symm
    have hrmiss : XBOOLE_0.misses H.carrier (GROUP_2.rCoset G H a) := by
      rcases rCoset_eq_or_misses hG hH (one_mem hG.1) ha with heq | hm
      · rw [(GROUP_2.th109 hG hH).2] at heq; exact absurd heq.symm hrne
      · rw [(GROUP_2.th109 hG hH).2] at hm; exact hm
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      have hxG : x ∈ G.carrier := GROUP_2.setMul_sub G _ _ x hx
      have hxnotH : x ∉ H.carrier := fun h =>
        (XBOOLE_0.empty_iff x).mp (hlmiss ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨h, hx⟩)
      have hxR : GROUP_2.rCoset G H x ∈ TARSKI.upair H.carrier (GROUP_2.rCoset G H a) :=
        hReq ▸ GROUP_2.mem_RightCosets_iff.mpr ⟨x, hxG, rfl⟩
      rcases (TARSKI.def2 _ _ _).mp hxR with h1 | h2
      · exact absurd ((rCoset_eq_self_iff hG hH hxG).mpr h1) hxnotH
      · exact h2 ▸ GROUP_2.th108 hG hH hxG |>.2
    · intro hx
      have hxG : x ∈ G.carrier := GROUP_2.setMul_sub G _ _ x hx
      have hxnotH : x ∉ H.carrier := fun h =>
        (XBOOLE_0.empty_iff x).mp (hrmiss ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨h, hx⟩)
      have hxL : GROUP_2.lCoset G x H ∈ TARSKI.upair H.carrier (GROUP_2.lCoset G a H) :=
        hLeq ▸ GROUP_2.mem_LeftCosets_iff.mpr ⟨x, hxG, rfl⟩
      rcases (TARSKI.def2 _ _ _).mp hxL with h1 | h2
      · exact absurd ((GROUP_2.th113 hG hH hxG).mpr h1) hxnotH
      · exact h2 ▸ GROUP_2.th108 hG hH hxG |>.1

-- ============================================================================
-- Section 8: Normalizer of a Subset and of a Subgroup (Def14-Def15, Th129-Th139)
-- ============================================================================

noncomputable def normSetCarrier (G : ALGSTR_0.MultMagma.{u}) (A : TarskiSet.{u}) :
    TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation G.carrier (fun h => setConjElem G A h = A))

theorem mem_normSetCarrier_iff (G : ALGSTR_0.MultMagma.{u}) (A x : TarskiSet.{u}) :
    x ∈ normSetCarrier G A ↔ x ∈ G.carrier ∧ setConjElem G A x = A :=
  Classical.choose_spec (XBOOLE_0.sch_separation G.carrier (fun h => setConjElem G A h = A)) x

theorem normSetCarrier_closed {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier) :
    normSetCarrier G A ⊆ G.carrier ∧
    normSetCarrier G A ≠ ∅ ∧
    (∀ x y, x ∈ normSetCarrier G A → y ∈ normSetCarrier G A →
      ALGSTR_0.mul G x y ∈ normSetCarrier G A) ∧
    (∀ x, x ∈ normSetCarrier G A → GROUP_1.invG G x ∈ normSetCarrier G A) := by
  refine ⟨fun x hx => ((mem_normSetCarrier_iff G A x).mp hx).1, ?_, ?_, ?_⟩
  · have hm : GROUP_1.oneG G ∈ normSetCarrier G A :=
      (mem_normSetCarrier_iff G A _).mpr ⟨one_mem hG.1, th52 hG hA⟩
    exact fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hm)
  · intro x y hx hy
    rcases (mem_normSetCarrier_iff G A x).mp hx with ⟨hxG, hxe⟩
    rcases (mem_normSetCarrier_iff G A y).mp hy with ⟨hyG, hye⟩
    exact (mem_normSetCarrier_iff G A _).mpr ⟨mul_mem hG.1 hxG hyG, by rw [← th47 hG hxG hyG, hxe, hye]⟩
  · intro x hx
    rcases (mem_normSetCarrier_iff G A x).mp hx with ⟨hxG, hxe⟩
    refine (mem_normSetCarrier_iff G A _).mpr ⟨inv_mem hG.1 x, ?_⟩
    have h1 := congrArg (fun X => setConjElem G X (GROUP_1.invG G x)) hxe
    rw [(th54 hG hA hxG).1] at h1
    exact h1.symm

/-- Mizar `GROUP_3:def 14`: `Normalizer A` for `A ⊆ G.carrier`. -/
noncomputable def NormalizerSet {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier) : ALGSTR_0.MultMagma.{u} :=
  have hc := normSetCarrier_closed hG hA
  GROUP_2.mkSubgroup hG hc.1 hc.2.1 hc.2.2.1 hc.2.2.2

theorem NormalizerSet_isSubgroup {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier) :
    GROUP_2.isSubgroup (NormalizerSet hG hA) G :=
  have hc := normSetCarrier_closed hG hA
  GROUP_2.mkSubgroup_isSubgroup hG hc.1 hc.2.1 hc.2.2.1 hc.2.2.2

/-- Mizar `GROUP_3:129`: `x ∈ Normalizer A ↔ x ∈ G ∧ A |^ x = A`. -/
theorem th129 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A x : TarskiSet.{u}} (hA : A ⊆ G.carrier) :
    x ∈ (NormalizerSet hG hA).carrier ↔ x ∈ G.carrier ∧ setConjElem G A x = A :=
  mem_normSetCarrier_iff G A x

/-- Mizar `GROUP_3:130`: `card (con_class A) = Index (Normalizer A)`. -/
theorem th130 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier) :
    CARD_1.card (conClassSet G A) = GROUP_2.Index G (NormalizerSet hG hA) := by
  have hN := NormalizerSet_isSubgroup hG hA
  rw [(GROUP_2.th145 hG hN).2]
  apply (CARD_1.th5 _ _).mp
  -- Bijection from RightCosets (Normalizer A) to con_class A: N * a ↦ A |^ a
  apply WELLORD2.are_equipotent_symm
  have hiff : ∀ a b, a ∈ G.carrier → b ∈ G.carrier →
      (setConjElem G A a = setConjElem G A b ↔
        GROUP_2.rCoset G (NormalizerSet hG hA) a = GROUP_2.rCoset G (NormalizerSet hG hA) b) := by
    intro a b ha hb
    have h1 : setConjElem G A a = setConjElem G A b ↔
        ALGSTR_0.mul G a (GROUP_1.invG G b) ∈ (NormalizerSet hG hA).carrier := by
      rw [th129 hG hA]
      constructor
      · intro heq
        refine ⟨mul_mem hG.1 ha (inv_mem hG.1 b), ?_⟩
        rw [← th47 hG ha (inv_mem hG.1 b), heq, (th54 hG hA hb).1]
      · rintro ⟨_, heq⟩
        have h2 := congrArg (fun X => setConjElem G X b) heq
        rw [th47 hG (mul_mem hG.1 ha (inv_mem hG.1 b)) hb, (th1 hG ha hb).2.1] at h2
        exact h2
    rw [h1]
    constructor
    · intro hab
      have hba : a ∈ GROUP_2.rCoset G (NormalizerSet hG hA) b :=
        (GROUP_2.th104 hG.1 hb).mpr ⟨ALGSTR_0.mul G a (GROUP_1.invG G b), mul_mem hG.1 ha (inv_mem hG.1 b),
          (th1 hG ha hb).2.1.symm, hab⟩
      have haa : a ∈ GROUP_2.rCoset G (NormalizerSet hG hA) a := (GROUP_2.th108 hG hN ha).2
      exact (rCoset_eq_or_misses hG hN ha hb).elim id fun hm =>
        False.elim ((XBOOLE_0.empty_iff a).mp (hm ▸ (XBOOLE_0.def4 _ _ a).mpr ⟨haa, hba⟩))
    · intro heq
      have haRb : a ∈ GROUP_2.rCoset G (NormalizerSet hG hA) b := heq ▸ (GROUP_2.th108 hG hN ha).2
      rcases (GROUP_2.th104 hG.1 hb).mp haRb with ⟨n, hn, hanb, hnN⟩
      have h2 := congrArg (fun z => ALGSTR_0.mul G z (GROUP_1.invG G b)) hanb
      rw [(th1 hG hn hb).1] at h2
      exact h2.symm ▸ hnN
  let rep : TarskiSet.{u} → TarskiSet.{u} := fun C =>
    @dite _ (∃ a, a ∈ G.carrier ∧ C = GROUP_2.rCoset G (NormalizerSet hG hA) a)
      (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => GROUP_1.oneG G)
  have hrep : ∀ C, C ∈ GROUP_2.RightCosets G (NormalizerSet hG hA) →
      rep C ∈ G.carrier ∧ C = GROUP_2.rCoset G (NormalizerSet hG hA) (rep C) := by
    intro C hC
    have hex := GROUP_2.mem_RightCosets_iff.mp hC
    unfold rep; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  refine equipotent_of_bij (fun C => setConjElem G A (rep C)) ?_ ?_ ?_
  · intro C hC; exact th96 hG hA (hrep C hC).1
  · intro C1 C2 hC1 hC2 heq
    rw [(hrep C1 hC1).2, (hrep C2 hC2).2]
    exact (hiff _ _ (hrep C1 hC1).1 (hrep C2 hC2).1).mp heq
  · intro B hB
    have hBG := (th94.mp hB).1
    rcases (th88 hG hA hBG).mp (th94.mp hB).2 with ⟨a, ha, rfl⟩
    let C := GROUP_2.rCoset G (NormalizerSet hG hA) a
    have hC : C ∈ GROUP_2.RightCosets G (NormalizerSet hG hA) :=
      GROUP_2.mem_RightCosets_iff.mpr ⟨a, ha, rfl⟩
    exact ⟨C, hC, (hiff _ _ (hrep C hC).1 ha).mpr (hrep C hC).2.symm⟩

/-- Mizar `GROUP_3:131`: finite `con_class A` or `Left_Cosets (Normalizer A)` → both finite & equal card. -/
theorem th131 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier)
    (hfin : FINSET_1.isFinite (conClassSet G A) ∨
      FINSET_1.isFinite (GROUP_2.LeftCosets G (NormalizerSet hG hA))) :
    FINSET_1.isFinite (conClassSet G A) ∧
    CARD_1.card (conClassSet G A) = GROUP_2.Index G (NormalizerSet hG hA) := by
  have heq : TARSKI.are_equipotent (conClassSet G A) (GROUP_2.LeftCosets G (NormalizerSet hG hA)) :=
    (CARD_1.th5 _ _).mpr (th130 hG hA)
  exact ⟨hfin.elim id (CARD_1.th38 (WELLORD2.are_equipotent_symm heq)), th130 hG hA⟩

/-- Mizar `GROUP_3:132`: `card (con_class a) = Index (Normalizer {a})`. -/
theorem th132 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    CARD_1.card (conClassElem G a) =
      GROUP_2.Index G (NormalizerSet hG (fun x hx => (TARSKI.def1 a x).mp hx ▸ ha)) := by
  have hsing : TARSKI.singleton a ⊆ G.carrier := fun x hx => (TARSKI.def1 a x).mp hx ▸ ha
  rw [← th130 hG hsing]
  apply (CARD_1.th5 _ _).mp
  refine equipotent_of_bij TARSKI.singleton ?_ ?_ ?_
  · intro b hb; exact (th100 hG ha).mpr ⟨b, hb, rfl⟩
  · intro x y _ _ heq; exact (TARSKI.def1 x y).mp (heq ▸ (TARSKI.def1 y y).mpr rfl) |>.symm
  · intro Y hY; rcases (th100 hG ha).mp hY with ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩

/-- Mizar `GROUP_3:133`: finite `con_class a` or `Left_Cosets (Normalizer {a})`. -/
theorem th133 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier)
    (hfin : FINSET_1.isFinite (conClassElem G a) ∨
      FINSET_1.isFinite (GROUP_2.LeftCosets G (NormalizerSet hG (fun x hx => (TARSKI.def1 a x).mp hx ▸ ha)))) :
    FINSET_1.isFinite (conClassElem G a) ∧
    CARD_1.card (conClassElem G a) =
      GROUP_2.Index G (NormalizerSet hG (fun x hx => (TARSKI.def1 a x).mp hx ▸ ha)) := by
  have heq : TARSKI.are_equipotent (conClassElem G a)
      (GROUP_2.LeftCosets G (NormalizerSet hG (fun x hx => (TARSKI.def1 a x).mp hx ▸ ha))) :=
    (CARD_1.th5 _ _).mpr (th132 hG ha)
  exact ⟨hfin.elim id (CARD_1.th38 (WELLORD2.are_equipotent_symm heq)), th132 hG ha⟩

/-- Mizar `GROUP_3:def 15`: `Normalizer H = Normalizer (carr H)`. -/
noncomputable def NormalizerSub {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) : ALGSTR_0.MultMagma.{u} :=
  NormalizerSet hG hH.2.2.1

theorem NormalizerSub_isSubgroup {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) :
    GROUP_2.isSubgroup (NormalizerSub hG hH) G :=
  NormalizerSet_isSubgroup hG hH.2.2.1

/-- Mizar `GROUP_3:134`: `x ∈ Normalizer H ↔ ∃ h ∈ G, x = h ∧ H |^ h = H`. -/
theorem th134 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) {x : TarskiSet.{u}} :
    x ∈ (NormalizerSub hG hH).carrier ↔
      ∃ h, ∃ hh : h ∈ G.carrier, x = h ∧ subConj hG hH hh = H := by
  unfold NormalizerSub; rw [th129 hG hH.2.2.1]
  constructor
  · rintro ⟨hxG, heq⟩
    exact ⟨x, hxG, rfl, GROUP_2.th59 (subConj_isSubgroup hG hH hxG) hH heq⟩
  · rintro ⟨h, hh, rfl, heq⟩
    exact ⟨hh, congrArg (fun M => M.carrier) heq⟩

/-- Mizar `GROUP_3:135`: `card (con_class H) = Index (Normalizer H)`. -/
theorem th135 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) :
    CARD_1.card (conClassSub hG H hH) = GROUP_2.Index G (NormalizerSub hG hH) := by
  unfold NormalizerSub
  rw [← th130 hG hH.2.2.1]
  apply (CARD_1.th5 _ _).mp
  refine equipotent_of_bij XTUPLE_0.fst ?_ ?_ ?_
  · intro x hx
    rcases (mem_conClassSub_iff hG hH).mp hx with ⟨H1, hH1, rfl, hc⟩
    unfold encodeSubgroup; rw [XTUPLE_0.fst_pair]
    exact (th95 hG hH1.2.2.1 hH.2.2.1).mpr ((th113 hG hH1 hH).mp (th104 hG hH hH1 hc))
  · intro x y hx hy heq
    rcases (mem_conClassSub_iff hG hH).mp hx with ⟨H1, hH1, rfl, _⟩
    rcases (mem_conClassSub_iff hG hH).mp hy with ⟨H2, hH2, rfl, _⟩
    unfold encodeSubgroup at heq
    rw [XTUPLE_0.fst_pair, XTUPLE_0.fst_pair] at heq
    exact congrArg encodeSubgroup (GROUP_2.th59 hH1 hH2 heq)
  · intro y hy
    rcases (th94.mp hy) with ⟨hys, g, hg, heq⟩
    have hgi : GROUP_1.invG G g ∈ G.carrier := inv_mem hG.1 g
    have hH1 : GROUP_2.isSubgroup (subConj hG hH hgi) G := subConj_isSubgroup hG hH hgi
    refine ⟨encodeSubgroup (subConj hG hH hgi), ?_, ?_⟩
    · exact (mem_conClassSub_iff hG hH).mpr
        ⟨subConj hG hH hgi, hH1, rfl, ⟨g, hg, (th62 hG hH hg).2.symm⟩⟩
    · unfold encodeSubgroup; rw [XTUPLE_0.fst_pair, subConj_carrier]
      have h1 := congrArg (fun X => setConjElem G X (GROUP_1.invG G g)) heq
      rw [(th54 hG hys hg).1] at h1
      exact h1

/-- Mizar `GROUP_3:136`: if `con_class H` or `Left_Cosets (Normalizer H)` is finite,
    then `con_class H` is finite and `card (con_class H) = index (Normalizer H)`. -/
theorem th136 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G)
    (hfin : FINSET_1.isFinite (conClassSub hG H hH) ∨
            FINSET_1.isFinite (GROUP_2.LeftCosets G (NormalizerSub hG hH))) :
    FINSET_1.isFinite (conClassSub hG H hH) ∧
      CARD_1.card (conClassSub hG H hH) = GROUP_2.Index G (NormalizerSub hG hH) := by
  have hcard : CARD_1.card (conClassSub hG H hH) = CARD_1.card (GROUP_2.LeftCosets G (NormalizerSub hG hH)) :=
    th135 hG hH
  have heq := (CARD_1.th5 _ _).mpr hcard
  have hfin1 : FINSET_1.isFinite (conClassSub hG H hH) := by
    rcases hfin with h | h
    · exact h
    · exact CARD_1.th38 (WELLORD2.are_equipotent_symm heq) h
  exact ⟨hfin1, hcard⟩

/-- Mizar `GROUP_3:137`: `H` is normal in `G` ↔ `Normalizer H = G`. -/
theorem th137 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) :
    isNormal hG H hH ↔ NormalizerSub hG hH = G := by
  constructor
  · intro hn
    apply GROUP_2.th59 (NormalizerSub_isSubgroup hG hH) (GROUP_2.th54 hG)
    apply eq_of_sub (NormalizerSub_isSubgroup hG hH).2.2.1
    intro a ha
    exact (th134 hG hH).mpr ⟨a, ha, rfl, hn a ha⟩
  · intro heq a ha
    have haN : a ∈ (NormalizerSub hG hH).carrier := heq.symm ▸ ha
    rcases (th134 hG hH).mp haN with ⟨b, _, rfl, hb⟩
    exact hb

/-- Mizar `GROUP_3:138`: `Normalizer ((1).G) = G`. -/
theorem th138 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    NormalizerSub hG (GROUP_2.trivialSubgroup_isSubgroup hG) = G :=
  (th137 hG (GROUP_2.trivialSubgroup_isSubgroup hG)).mp (th114 hG).1

/-- Mizar `GROUP_3:139`: `Normalizer ((Omega).G) = G`. -/
theorem th139 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    NormalizerSub hG (GROUP_2.th54 hG) = G :=
  (th137 hG (GROUP_2.th54 hG)).mp (th114 hG).2

end GROUP_3
