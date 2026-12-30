module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.ORDINAL1
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.COMPLEX1
public import MizarCCL.ABSVALUE
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.FINSET_1
public import MizarCCL.WELLORD2
public import MizarCCL.CARD_1
public import MizarCCL.BINOP_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.GROUP_1
public import MizarCCL.GROUP_2
public import MizarCCL.GROUP_3
public import MizarCCL.GROUP_4
public import MizarCCL.GROUP_5

/-!
# GROUP_6 — Homomorphisms and Isomorphisms of Groups. Quotient Group

Lean 4 translation of vendor/mml/group_6.miz (index 209 of 368).
-/

@[expose] public section

namespace GROUP_6

open TarskiSet
open scoped XBOOLE_0
local infixl:50 " ≤ᵉ " => XXREAL_0.le

/-! ## Local Helpers -/

private theorem eq_of_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

theorem ne_empty_of_mem {A x : TarskiSet.{u}} (hx : x ∈ A) : A ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hx)

/-- Set separation helper. -/
noncomputable def sep (X : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation X P)

theorem mem_sep {X : TarskiSet.{u}} {P : TarskiSet.{u} → Prop} {x : TarskiSet.{u}} :
    x ∈ sep X P ↔ x ∈ X ∧ P x :=
  Classical.choose_spec (XBOOLE_0.sch_separation X P) x

private theorem mem_elem {G : ALGSTR_0.MultMagma.{u}} {a : TarskiSet.{u}}
    (ha : a ∈ G.carrier) : STRUCT_0.isElement a G.toOneSorted :=
  SUBSET_1.isElement_of ha

private theorem elem_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) {a : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a G.toOneSorted) : a ∈ G.carrier :=
  SUBSET_1.isElement_mem (fun h => hne (XBOOLE_0.empty_eq h)) ha

theorem one_mem {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_1.oneG G ∈ G.carrier :=
  elem_mem hG.1 (GROUP_1.oneG_isElement G)

theorem inv_mem {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} : GROUP_1.invG G a ∈ G.carrier :=
  elem_mem hG.1 (GROUP_1.invG_isElement G a)

theorem mul_mem {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    ALGSTR_0.mul G a b ∈ G.carrier :=
  elem_mem hG.1 (ALGSTR_0.mul_isElement G (mem_elem ha) (mem_elem hb))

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

private theorem inv_mul_eq {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    GROUP_1.invG G (ALGSTR_0.mul G a b) =
      ALGSTR_0.mul G (GROUP_1.invG G b) (GROUP_1.invG G a) :=
  GROUP_1.th16 hG (mem_elem ha) (mem_elem hb)

private theorem inv_one {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_1.invG G (GROUP_1.oneG G) = GROUP_1.oneG G :=
  GROUP_1.th8 hG

private theorem inv_eq_of_mul_one {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier)
    (h : ALGSTR_0.mul G a b = GROUP_1.oneG G) : GROUP_1.invG G a = b := by
  have h1 : ALGSTR_0.mul G (GROUP_1.invG G a) (ALGSTR_0.mul G a b) =
      ALGSTR_0.mul G (GROUP_1.invG G a) (GROUP_1.oneG G) :=
    congrArg (ALGSTR_0.mul G (GROUP_1.invG G a)) h
  rw [← mul_assoc hG (inv_mem hG) ha hb, inv_mul hG ha, one_mul hG hb,
      mul_one hG (inv_mem hG)] at h1
  exact h1.symm

/-- Every subgroup of a group is itself a group. -/
theorem sub_isGroup {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_2.isSubgroup H G) : GROUP_1.isGroup H :=
  ⟨hH.1, hH.2.1, fun a b c ha hb hc => by
    have haH := elem_mem hH.1 ha
    have hbH := elem_mem hH.1 hb
    have hcH := elem_mem hH.1 hc
    have habH := GROUP_2.th50 hG.1 hH haH hbH
    have hbcH := GROUP_2.th50 hG.1 hH hbH hcH
    rw [GROUP_2.th43 hG.1 hH haH hbH, GROUP_2.th43 hG.1 hH habH hcH,
        GROUP_2.th43 hG.1 hH hbH hcH, GROUP_2.th43 hG.1 hH haH hbcH]
    exact mul_assoc hG (hH.2.2.1 _ haH) (hH.2.2.1 _ hbH) (hH.2.2.1 _ hcH)⟩

theorem func_dom {A B f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f A B)
    (hB : B ≠ ∅) : RELAT_1.dom f = A :=
  FUNCT_2.functionOf_dom_eq hf hB

private theorem func_apply_mem {A B f x : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f A B)
    (hB : B ≠ ∅) (hx : x ∈ A) : FUNCT_1.apply f x ∈ B := by
  have hd : x ∈ RELAT_1.dom f := func_dom hf hB ▸ hx
  exact FUNCT_2.functionOf_rng_sub hf _
    ((FUNCT_1.def3 (FUNCT_2.functionOf_isFunction hf).2).mpr ⟨x, hd, rfl⟩)

private theorem isFunctionOf_comp {A B C f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hg : FUNCT_2.isFunctionOf g B C)
    (hB : B ≠ ∅) (hC : C ≠ ∅) :
    FUNCT_2.isFunctionOf (RELAT_1.comp f g) A C := by
  have hfun := FUNCT_1.comp_isFunction (FUNCT_2.functionOf_isFunction hf)
    (FUNCT_2.functionOf_isFunction hg)
  have hdom : RELAT_1.dom (RELAT_1.comp f g) = A := by
    apply eq_of_sub <;> intro x hx
    · rcases (RELAT_1.dom_iff (RELAT_1.comp f g) x).mp hx with ⟨z, hz⟩
      rcases (RELAT_1.def8 f g x z).mp hz with ⟨y, hxy, _⟩
      exact func_dom hf hB ▸ (RELAT_1.dom_iff f x).mpr ⟨y, hxy⟩
    · have hfx := func_apply_mem hf hB hx
      have h1 : TARSKI.pair x (FUNCT_1.apply f x) ∈ f :=
        (FUNCT_1.th1 (FUNCT_2.functionOf_isFunction hf).2).mpr ⟨func_dom hf hB ▸ hx, rfl⟩
      have h2 : TARSKI.pair (FUNCT_1.apply f x) (FUNCT_1.apply g (FUNCT_1.apply f x)) ∈ g :=
        (FUNCT_1.th1 (FUNCT_2.functionOf_isFunction hg).2).mpr ⟨func_dom hg hC ▸ hfx, rfl⟩
      exact (RELAT_1.dom_iff (RELAT_1.comp f g) x).mpr
        ⟨FUNCT_1.apply g (FUNCT_1.apply f x), (RELAT_1.def8 f g x _).mpr ⟨FUNCT_1.apply f x, h1, h2⟩⟩
  have hrng : RELAT_1.rng (RELAT_1.comp f g) ⊆ C := by
    intro z hz
    rcases (RELAT_1.rng_iff (RELAT_1.comp f g) z).mp hz with ⟨x, hxz⟩
    rcases (RELAT_1.def8 f g x z).mp hxz with ⟨y, _, hyz⟩
    exact FUNCT_2.functionOf_rng_sub hg z ((RELAT_1.rng_iff g z).mpr ⟨y, hyz⟩)
  exact FUNCT_2.functionOf_of hfun hdom hrng

private theorem inv_isOneToOne {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (h1 : FUNCT_1.isOneToOne f) : FUNCT_1.isOneToOne (FUNCT_1.inv f) := by
  refine (FUNCT_1.def4 (FUNCT_1.inv f)).mpr (fun y1 y2 hy1 hy2 heq => ?_)
  have hr1 : y1 ∈ RELAT_1.rng f := (FUNCT_1.th33 h1).1.symm ▸ hy1
  have hr2 : y2 ∈ RELAT_1.rng f := (FUNCT_1.th33 h1).1.symm ▸ hy2
  have h1' := (FUNCT_1.th35 hf h1 hr1).1
  have h2' := (FUNCT_1.th35 hf h1 hr2).1
  rw [← h1', ← h2', heq]

private theorem comp_isOneToOne {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hg : FUNCT_1.isFunction g) (h1 : FUNCT_1.isOneToOne f) (h2 : FUNCT_1.isOneToOne g) :
    FUNCT_1.isOneToOne (RELAT_1.comp f g) := by
  refine (FUNCT_1.def4 (RELAT_1.comp f g)).mpr (fun x1 x2 hx1 hx2 heq => ?_)
  rcases (RELAT_1.dom_iff _ x1).mp hx1 with ⟨z1, hz1⟩
  rcases (RELAT_1.def8 f g x1 z1).mp hz1 with ⟨y1, hxy1, hyz1⟩
  rcases (RELAT_1.dom_iff _ x2).mp hx2 with ⟨z2, hz2⟩
  rcases (RELAT_1.def8 f g x2 z2).mp hz2 with ⟨y2, hxy2, hyz2⟩
  have hdx1 : x1 ∈ RELAT_1.dom f := (RELAT_1.dom_iff f x1).mpr ⟨y1, hxy1⟩
  have hdx2 : x2 ∈ RELAT_1.dom f := (RELAT_1.dom_iff f x2).mpr ⟨y2, hxy2⟩
  have hdy1 : FUNCT_1.apply f x1 ∈ RELAT_1.dom g := by
    have := ((FUNCT_1.th1 hf.2).mp hxy1).2
    rw [← this]; exact (RELAT_1.dom_iff g y1).mpr ⟨z1, hyz1⟩
  have hdy2 : FUNCT_1.apply f x2 ∈ RELAT_1.dom g := by
    have := ((FUNCT_1.th1 hf.2).mp hxy2).2
    rw [← this]; exact (RELAT_1.dom_iff g y2).mpr ⟨z2, hyz2⟩
  rw [FUNCT_1.th13 hf.2 hg.2 hdx1, FUNCT_1.th13 hf.2 hg.2 hdx2] at heq
  have hfx := (FUNCT_1.def4 g).mp h2 _ _ hdy1 hdy2 heq
  exact (FUNCT_1.def4 f).mp h1 x1 x2 hdx1 hdx2 hfx

/-! ## Preliminaries (Th1-Th9, Def1) -/

/-- Mizar GROUP_6:1: injectivity characterization for a function between nonempty sets. -/
theorem th1 {A B f : TarskiSet.{u}} (_hA : A ≠ ∅) (hB : B ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A B) :
    FUNCT_1.isOneToOne f ↔
      ∀ a b, a ∈ A → b ∈ A → FUNCT_1.apply f a = FUNCT_1.apply f b → a = b := by
  have hdom : RELAT_1.dom f = A := func_dom hf hB
  constructor
  · intro hinj a b ha hb heq
    exact (FUNCT_1.def4 f).mp hinj a b (hdom ▸ ha) (hdom ▸ hb) heq
  · intro h
    refine (FUNCT_1.def4 f).mpr (fun a b ha hb heq =>
      h a b (hdom ▸ ha) (hdom ▸ hb) heq)

/-- Registration: (1).G is a normal subgroup of G. -/
theorem reg_trivial_normal {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_3.isNormal hG (GROUP_2.trivialSubgroup hG) (GROUP_2.trivialSubgroup_isSubgroup hG) :=
  (GROUP_3.th114 hG).1

/-- Registration: (Omega).G is a normal subgroup of G. -/
theorem reg_omega_normal {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_3.isNormal hG (GROUP_2.omegaSubgroup G) (GROUP_2.th54 hG) :=
  (GROUP_3.th114 hG).2

/-- Mizar GROUP_6:2: cosets inside a subgroup A agree with cosets in G. -/
theorem th2 {G A X : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hA : GROUP_2.isSubgroup A G) (hX : GROUP_2.isSubgroup X A)
    {a : TarskiSet.{u}} (ha : a ∈ A.carrier) :
    GROUP_2.lCoset A a X = GROUP_2.lCoset G a X ∧
    GROUP_2.rCoset A X a = GROUP_2.rCoset G X a := by
  constructor
  · apply eq_of_sub <;> intro y hy
    · rcases (GROUP_2.th103 hA.1 ha).mp hy with ⟨g, hgA, rfl, hgX⟩
      rw [GROUP_2.th43 hG.1 hA ha hgA]
      exact (GROUP_2.th103 hG.1 (hA.2.2.1 a ha)).mpr ⟨g, hA.2.2.1 g hgA, rfl, hgX⟩
    · rcases (GROUP_2.th103 hG.1 (hA.2.2.1 a ha)).mp hy with ⟨g, _, rfl, hgX⟩
      have hgA : g ∈ A.carrier := hX.2.2.1 g hgX
      rw [← GROUP_2.th43 hG.1 hA ha hgA]
      exact (GROUP_2.th103 hA.1 ha).mpr ⟨g, hgA, rfl, hgX⟩
  · apply eq_of_sub <;> intro y hy
    · rcases (GROUP_2.th104 hA.1 ha).mp hy with ⟨g, hgA, rfl, hgX⟩
      rw [GROUP_2.th43 hG.1 hA hgA ha]
      exact (GROUP_2.th104 hG.1 (hA.2.2.1 a ha)).mpr ⟨g, hA.2.2.1 g hgA, rfl, hgX⟩
    · rcases (GROUP_2.th104 hG.1 (hA.2.2.1 a ha)).mp hy with ⟨g, _, rfl, hgX⟩
      have hgA : g ∈ A.carrier := hX.2.2.1 g hgX
      rw [← GROUP_2.th43 hG.1 hA hgA ha]
      exact (GROUP_2.th104 hA.1 ha).mpr ⟨g, hgA, rfl, hgX⟩

/-- Mizar GROUP_6:3: subgroup intersection in A equals subgroup intersection in G. -/
theorem th3 {G A X Y : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hA : GROUP_2.isSubgroup A G) (hX : GROUP_2.isSubgroup X A) (hY : GROUP_2.isSubgroup Y A) :
    GROUP_2.subMeet hG (GROUP_2.th56 hX hA) (GROUP_2.th56 hY hA) =
      GROUP_2.subMeet (sub_isGroup hG hA) hX hY := by
  have h1 := GROUP_2.subMeet_isSubgroup hG (GROUP_2.th56 hX hA) (GROUP_2.th56 hY hA)
  have h2 := GROUP_2.th56 (GROUP_2.subMeet_isSubgroup (sub_isGroup hG hA) hX hY) hA
  apply GROUP_2.th59 h1 h2
  rw [GROUP_2.subMeet_carrier, GROUP_2.subMeet_carrier]

/-- Mizar GROUP_6:4: a * b * a" = b |^ a" and a * (b * a") = b |^ a". -/
theorem th4 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    ALGSTR_0.mul G (ALGSTR_0.mul G a b) (GROUP_1.invG G a) =
      GROUP_3.conj G b (GROUP_1.invG G a) ∧
    ALGSTR_0.mul G a (ALGSTR_0.mul G b (GROUP_1.invG G a)) =
      GROUP_3.conj G b (GROUP_1.invG G a) := by
  have h1 : GROUP_3.conj G b (GROUP_1.invG G a) =
      ALGSTR_0.mul G (ALGSTR_0.mul G a b) (GROUP_1.invG G a) := by
    unfold GROUP_3.conj
    rw [inv_inv hG ha]
  exact ⟨h1.symm, (mul_assoc hG ha hb (inv_mem hG)).symm.trans h1.symm⟩

/-- Mizar GROUP_6:5: a * A * A = a * A and variants for a subgroup A. -/
theorem th5 {G A : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hA : GROUP_2.isSubgroup A G) {a : TarskiSet.{u}} (_ha : a ∈ G.carrier) :
    GROUP_2.setMul G (GROUP_2.lCoset G a A) A.carrier = GROUP_2.lCoset G a A ∧
    GROUP_2.lMul G a (GROUP_2.setMul G A.carrier A.carrier) = GROUP_2.lCoset G a A ∧
    GROUP_2.rMul G (GROUP_2.setMul G A.carrier A.carrier) a = GROUP_2.rCoset G A a ∧
    GROUP_2.setMul G A.carrier (GROUP_2.rCoset G A a) = GROUP_2.rCoset G A a := by
  have hAA : GROUP_2.setMul G A.carrier A.carrier = A.carrier := by
    apply eq_of_sub <;> intro x hx
    · rcases (GROUP_2.th8 hG.1).mp hx with ⟨u, v, _, _, rfl, hu, hv⟩
      exact GROUP_2.th50 hG.1 hA hu hv
    · exact (GROUP_2.th8 hG.1).mpr ⟨x, GROUP_1.oneG G, hA.2.2.1 x hx, one_mem hG,
        (mul_one hG (hA.2.2.1 x hx)).symm, hx, GROUP_2.th46 hG hA⟩
  have h1 : GROUP_2.setMul G (GROUP_2.lCoset G a A) A.carrier = GROUP_2.lCoset G a A := by
    unfold GROUP_2.lCoset GROUP_2.lMul GROUP_2.carr
    rw [GROUP_2.th10 hG.1 hG.2.2 (TARSKI.singleton a) A.carrier A.carrier, hAA]
  have h2 : GROUP_2.lMul G a (GROUP_2.setMul G A.carrier A.carrier) = GROUP_2.lCoset G a A := by
    unfold GROUP_2.lCoset GROUP_2.carr; rw [hAA]
  have h3 : GROUP_2.rMul G (GROUP_2.setMul G A.carrier A.carrier) a = GROUP_2.rCoset G A a := by
    unfold GROUP_2.rCoset GROUP_2.carr; rw [hAA]
  have h4 : GROUP_2.setMul G A.carrier (GROUP_2.rCoset G A a) = GROUP_2.rCoset G A a := by
    unfold GROUP_2.rCoset GROUP_2.rMul GROUP_2.carr
    rw [← GROUP_2.th10 hG.1 hG.2.2 A.carrier A.carrier (TARSKI.singleton a), hAA]
  exact ⟨h1, h2, h3, h4⟩

/-- Mizar GROUP_6:6: A1 = commutators G → G' = gr A1. -/
theorem th6 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A1 : TarskiSet.{u}} (hA1sub : A1 ⊆ G.carrier)
    (hA1 : ∀ x, x ∈ A1 ↔ ∃ a b, a ∈ G.carrier ∧ b ∈ G.carrier ∧ x = GROUP_5.comm G a b) :
    GROUP_5.derivedSubgroup hG = GROUP_4.gr hG hA1sub := by
  have heq : A1 = GROUP_5.commutatorsSet G G.carrier G.carrier := by
    apply eq_of_sub <;> intro x hx
    · exact (GROUP_5.th58 hG x).mpr ((hA1 x).mp hx)
    · exact (hA1 x).mpr ((GROUP_5.th58 hG x).mp hx)
  have h1 := GROUP_5.derivedSubgroup_isSubgroup hG
  have h2 := GROUP_4.gr_isSubgroup hG hA1sub
  apply GROUP_2.th59 h1 h2
  rw [GROUP_5.th72 hG]
  have hle1 := GROUP_4.gr_minimal hG (GROUP_5.commutatorsSet_sub G G.carrier G.carrier) h2
    (fun x hx => GROUP_4.gr_contains hG hA1sub x (heq.symm ▸ hx))
  have hle2 := GROUP_4.gr_minimal hG hA1sub
    (GROUP_4.gr_isSubgroup hG (GROUP_5.commutatorsSet_sub G G.carrier G.carrier))
    (fun x hx => GROUP_4.gr_contains hG (GROUP_5.commutatorsSet_sub G G.carrier G.carrier) x (heq ▸ hx))
  exact eq_of_sub hle1.2.2.1 hle2.2.2.1

/-- Mizar GROUP_6:7: G' ≤ B ↔ ∀ a b ∈ G, [a, b] ∈ B. -/
theorem th7 {G B : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hB : GROUP_2.isSubgroup B G) :
    GROUP_2.isSubgroup (GROUP_5.derivedSubgroup hG) B ↔
      ∀ a b, a ∈ G.carrier → b ∈ G.carrier → GROUP_5.comm G a b ∈ B.carrier := by
  constructor
  · intro hle a b ha hb
    have hmem : GROUP_5.comm G a b ∈ (GROUP_5.derivedSubgroup hG).carrier := by
      rw [GROUP_5.th72 hG]
      exact GROUP_4.gr_contains hG (GROUP_5.commutatorsSet_sub G G.carrier G.carrier) _
        ((GROUP_5.th58 hG _).mpr ⟨a, b, ha, hb, rfl⟩)
    exact hle.2.2.1 _ hmem
  · intro hcomm
    have hsub : GROUP_5.commutatorsSet G G.carrier G.carrier ⊆ B.carrier := by
      intro x hx
      rcases (GROUP_5.th58 hG x).mp hx with ⟨a, b, ha, hb, rfl⟩
      exact hcomm a b ha hb
    rw [GROUP_5.th72 hG]
    exact GROUP_4.gr_minimal hG (GROUP_5.commutatorsSet_sub G G.carrier G.carrier) hB hsub

/-- Mizar GROUP_6:8: if N ◁ G and N ≤ B, then N ◁ B. -/
theorem th8 {G B N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hB : GROUP_2.isSubgroup B G) (hN : GROUP_2.isSubgroup N G)
    (hNorm : GROUP_3.isNormal hG N hN) (hNB : GROUP_2.isSubgroup N B) :
    GROUP_3.isNormal (sub_isGroup hG hB) N hNB := by
  refine (GROUP_3.th117 (sub_isGroup hG hB) hNB).mpr (fun a ha => ?_)
  have h1 := th2 hG hB hNB ha
  rw [h1.1, h1.2]
  exact (GROUP_3.th117 hG hN).mp hNorm a (hB.2.2.1 a ha)

/-- Mizar GROUP_6:9: B ∩ N ◁ B and N ∩ B ◁ B when N ◁ G. -/
theorem th9 {G B N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hB : GROUP_2.isSubgroup B G) (hN : GROUP_2.isSubgroup N G)
    (hNorm : GROUP_3.isNormal hG N hN) :
    ∃ (hBN : GROUP_2.isSubgroup (GROUP_2.subMeet hG hB hN) B)
      (hNB : GROUP_2.isSubgroup (GROUP_2.subMeet hG hN hB) B),
      GROUP_3.isNormal (sub_isGroup hG hB) (GROUP_2.subMeet hG hB hN) hBN ∧
      GROUP_3.isNormal (sub_isGroup hG hB) (GROUP_2.subMeet hG hN hB) hNB := by
  have hBN_G := GROUP_2.subMeet_isSubgroup hG hB hN
  have hBN_B : GROUP_2.isSubgroup (GROUP_2.subMeet hG hB hN) B :=
    GROUP_2.th57 hBN_G hB (fun x hx => by
      rw [GROUP_2.subMeet_carrier] at hx
      exact ((XBOOLE_0.def4 _ _ x).mp hx).1)
  have hNormBN : GROUP_3.isNormal (sub_isGroup hG hB) (GROUP_2.subMeet hG hB hN) hBN_B := by
    refine (GROUP_3.th117 (sub_isGroup hG hB) hBN_B).mpr (fun a ha => ?_)
    have h2 := th2 hG hB hBN_B ha
    rw [h2.1, h2.2]
    have haG := hB.2.2.1 a ha
    have hNa := (GROUP_3.th117 hG hN).mp hNorm a haG
    apply eq_of_sub <;> intro y hy
    · rcases (GROUP_2.th103 hG.1 haG).mp hy with ⟨g, hgG, rfl, hgBN⟩
      rw [GROUP_2.subMeet_carrier] at hgBN
      rcases (XBOOLE_0.def4 _ _ g).mp hgBN with ⟨hgB, hgN⟩
      have hmem : ALGSTR_0.mul G a g ∈ GROUP_2.rCoset G N a :=
        hNa ▸ (GROUP_2.th103 hG.1 haG).mpr ⟨g, hgG, rfl, hgN⟩
      rcases (GROUP_2.th104 hG.1 haG).mp hmem with ⟨g', hg'G, heq, hg'N⟩
      have hg'B : g' ∈ B.carrier := by
        have h1 : g' = ALGSTR_0.mul G (ALGSTR_0.mul G a g) (GROUP_1.invG G a) := by
          rw [heq, mul_assoc hG hg'G haG (inv_mem hG), mul_inv hG haG, mul_one hG hg'G]
        rw [h1]
        exact GROUP_2.th50 hG.1 hB (GROUP_2.th50 hG.1 hB ha hgB) (GROUP_2.th51 hG hB ha)
      have hg'BN : g' ∈ (GROUP_2.subMeet hG hB hN).carrier := by
        rw [GROUP_2.subMeet_carrier]; exact (XBOOLE_0.def4 _ _ g').mpr ⟨hg'B, hg'N⟩
      exact (GROUP_2.th104 hG.1 haG).mpr ⟨g', hg'G, heq, hg'BN⟩
    · rcases (GROUP_2.th104 hG.1 haG).mp hy with ⟨g, hgG, rfl, hgBN⟩
      rw [GROUP_2.subMeet_carrier] at hgBN
      rcases (XBOOLE_0.def4 _ _ g).mp hgBN with ⟨hgB, hgN⟩
      have hmem : ALGSTR_0.mul G g a ∈ GROUP_2.lCoset G a N :=
        hNa.symm ▸ (GROUP_2.th104 hG.1 haG).mpr ⟨g, hgG, rfl, hgN⟩
      rcases (GROUP_2.th103 hG.1 haG).mp hmem with ⟨g', hg'G, heq, hg'N⟩
      have hg'B : g' ∈ B.carrier := by
        have h1 : g' = ALGSTR_0.mul G (GROUP_1.invG G a) (ALGSTR_0.mul G g a) := by
          rw [heq, ← mul_assoc hG (inv_mem hG) haG hg'G, inv_mul hG haG, one_mul hG hg'G]
        rw [h1]
        exact GROUP_2.th50 hG.1 hB (GROUP_2.th51 hG hB ha) (GROUP_2.th50 hG.1 hB hgB ha)
      have hg'BN : g' ∈ (GROUP_2.subMeet hG hB hN).carrier := by
        rw [GROUP_2.subMeet_carrier]; exact (XBOOLE_0.def4 _ _ g').mpr ⟨hg'B, hg'N⟩
      exact (GROUP_2.th103 hG.1 haG).mpr ⟨g', hg'G, heq, hg'BN⟩
  have hcomm : GROUP_2.subMeet hG hN hB = GROUP_2.subMeet hG hB hN :=
    GROUP_2.subMeet_comm hG hN hB
  have hNB_B : GROUP_2.isSubgroup (GROUP_2.subMeet hG hN hB) B := hcomm.symm ▸ hBN_B
  refine ⟨hBN_B, hNB_B, hNormBN, ?_⟩
  refine (GROUP_3.th117 (sub_isGroup hG hB) hNB_B).mpr (fun a ha => ?_)
  rw [hcomm]
  exact (GROUP_3.th117 (sub_isGroup hG hB) hBN_B).mp hNormBN a ha

/-- Mizar GROUP_6:def 1: (B, M)'*' is M viewed as a normal subgroup of B (B ∩ M in general). -/
noncomputable def normalSubIn {G B M : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hB : GROUP_2.isSubgroup B G) (hM : GROUP_2.isSubgroup M G) : ALGSTR_0.MultMagma.{u} :=
  GROUP_2.subMeet hG hB hM

theorem normalSubIn_eq {G B M : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hB : GROUP_2.isSubgroup B G) (hM : GROUP_2.isSubgroup M G)
    (hMB : GROUP_2.isSubgroup M B) :
    normalSubIn hG hB hM = M := by
  apply GROUP_2.th59 (GROUP_2.subMeet_isSubgroup hG hB hM) hM
  rw [GROUP_2.subMeet_carrier]
  apply eq_of_sub <;> intro x hx
  · exact ((XBOOLE_0.def4 _ _ x).mp hx).2
  · exact (XBOOLE_0.def4 _ _ x).mpr ⟨hMB.2.2.1 x hx, hx⟩

theorem normalSubIn_isNormal {G B M : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hB : GROUP_2.isSubgroup B G) (hM : GROUP_2.isSubgroup M G)
    (hNorm : GROUP_3.isNormal hG M hM) :
    ∃ hsub : GROUP_2.isSubgroup (normalSubIn hG hB hM) B,
      GROUP_3.isNormal (sub_isGroup hG hB) (normalSubIn hG hB hM) hsub := by
  rcases th9 hG hB hM hNorm with ⟨hBN, _, hN, _⟩
  exact ⟨hBN, hN⟩

/-! ## Trivial Groups (Th10-Th12) -/

/-- Mizar GROUP_6:10 (and registration): (1).G is trivial. -/
theorem th10 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    STRUCT_0.isTrivial (GROUP_2.trivialSubgroup hG).toOneSorted := by
  intro a b ha hb
  rw [GROUP_2.trivialSubgroup_carrier] at ha hb
  exact ((TARSKI.def1 _ _).mp ha).trans ((TARSKI.def1 _ _).mp hb).symm

/-- Mizar GROUP_6:11: trivial groups have card 1 and are finite, and conversely. -/
theorem th11 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    (STRUCT_0.isTrivial G.toOneSorted →
      STRUCT_0.card G.toOneSorted = CARD_1.num1 ∧ FINSET_1.isFinite G.carrier) ∧
    (FINSET_1.isFinite G.carrier →
      STRUCT_0.card G.toOneSorted = CARD_1.num1 →
      STRUCT_0.isTrivial G.toOneSorted) := by
  constructor
  · intro htriv
    have hsing : G.carrier = TARSKI.singleton (GROUP_1.oneG G) := by
      apply eq_of_sub <;> intro y hy
      · exact (TARSKI.def1 _ y).mpr (htriv y (GROUP_1.oneG G) hy (one_mem hG))
      · rw [(TARSKI.def1 _ y).mp hy]; exact one_mem hG
    unfold STRUCT_0.card
    rw [hsing, CARD_1.th30]
    exact ⟨rfl, FINSET_1.singleton_isFinite _⟩
  · intro _ hcard
    unfold STRUCT_0.card at hcard
    rw [← CARD_1.th30 (∅ : TarskiSet.{u})] at hcard
    rcases (CARD_1.th29 G.carrier (∅ : TarskiSet.{u})).mp hcard with ⟨x, hx⟩
    intro a b ha hb
    rw [hx] at ha hb
    exact ((TARSKI.def1 x a).mp ha).trans ((TARSKI.def1 x b).mp hb).symm

/-- Mizar GROUP_6:12: for a trivial group G, (1).G = G. -/
theorem th12 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (htriv : STRUCT_0.isTrivial G.toOneSorted) :
    GROUP_2.trivialSubgroup hG = G := by
  apply GROUP_2.th59 (GROUP_2.trivialSubgroup_isSubgroup hG) (GROUP_2.th54 hG)
  rw [GROUP_2.trivialSubgroup_carrier]
  apply eq_of_sub <;> intro y hy
  · rw [(TARSKI.def1 _ y).mp hy]; exact one_mem hG
  · exact (TARSKI.def1 _ y).mpr (htriv y (GROUP_1.oneG G) hy (one_mem hG))

/-! ## Cosets and Quotient Group G ./. N (Def2-Def4, Th13-Th30) -/

/-- Mizar GROUP_6:def 2: Cosets N = Left_Cosets N (for a normal subgroup N). -/
noncomputable def Cosets (G N : ALGSTR_0.MultMagma.{u}) : TarskiSet.{u} :=
  GROUP_2.LeftCosets G N

/-- Mizar GROUP_6:13: x ∈ Cosets N → ∃ a ∈ G, x = a * N ∧ x = N * a. -/
theorem th13 {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN)
    {x : TarskiSet.{u}} (hx : x ∈ Cosets G N) :
    ∃ a, a ∈ G.carrier ∧ x = GROUP_2.lCoset G a N ∧ x = GROUP_2.rCoset G N a := by
  rcases GROUP_2.mem_LeftCosets_iff.mp hx with ⟨a, ha, rfl⟩
  exact ⟨a, ha, rfl, (GROUP_3.th117 hG hN).mp hNorm a ha⟩

/-- Mizar GROUP_6:14: a * N ∈ Cosets N and N * a ∈ Cosets N. -/
theorem th14 {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    GROUP_2.lCoset G a N ∈ Cosets G N ∧ GROUP_2.rCoset G N a ∈ Cosets G N := by
  have h1 : GROUP_2.lCoset G a N ∈ Cosets G N := GROUP_2.mem_LeftCosets_iff.mpr ⟨a, ha, rfl⟩
  rw [← (GROUP_3.th117 hG hN).mp hNorm a ha]
  exact ⟨h1, h1⟩

/-- Mizar GROUP_6:15: every element of Cosets N is a subset of G. -/
theorem th15 {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (_hN : GROUP_2.isSubgroup N G) {x : TarskiSet.{u}} (hx : x ∈ Cosets G N) :
    x ⊆ G.carrier := by
  rcases GROUP_2.mem_LeftCosets_iff.mp hx with ⟨a, ha, rfl⟩
  intro y hy
  rcases (GROUP_2.th103 hG.1 ha).mp hy with ⟨g, hg, rfl, _⟩
  exact mul_mem hG ha hg

/-- Helper: product of two cosets a * N and b * N is (a * b) * N. -/
private theorem coset_mul_eq {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    GROUP_2.setMul G (GROUP_2.lCoset G a N) (GROUP_2.lCoset G b N) =
      GROUP_2.lCoset G (ALGSTR_0.mul G a b) N := by
  have hNb : GROUP_2.lCoset G b N = GROUP_2.rCoset G N b :=
    (GROUP_3.th117 hG hN).mp hNorm b hb
  have hAA : GROUP_2.setMul G N.carrier N.carrier = N.carrier := by
    apply eq_of_sub <;> intro x hx
    · rcases (GROUP_2.th8 hG.1).mp hx with ⟨u, v, _, _, rfl, hu, hv⟩
      exact GROUP_2.th50 hG.1 hN hu hv
    · exact (GROUP_2.th8 hG.1).mpr ⟨x, GROUP_1.oneG G, hN.2.2.1 x hx, one_mem hG,
        (mul_one hG (hN.2.2.1 x hx)).symm, hx, GROUP_2.th46 hG hN⟩
  have hsing : GROUP_2.setMul G (TARSKI.singleton a) (TARSKI.singleton b) =
      TARSKI.singleton (ALGSTR_0.mul G a b) := by
    apply eq_of_sub <;> intro x hx
    · rcases (GROUP_2.th8 hG.1).mp hx with ⟨u, v, _, _, rfl, hu, hv⟩
      rw [(TARSKI.def1 a u).mp hu, (TARSKI.def1 b v).mp hv]
      exact (TARSKI.def1 _ _).mpr rfl
    · rw [(TARSKI.def1 _ x).mp hx]
      exact (GROUP_2.th8 hG.1).mpr ⟨a, b, ha, hb, rfl, (TARSKI.def1 a a).mpr rfl, (TARSKI.def1 b b).mpr rfl⟩
  unfold GROUP_2.lCoset GROUP_2.rCoset GROUP_2.lMul GROUP_2.rMul GROUP_2.carr at hNb
  unfold GROUP_2.lCoset GROUP_2.lMul GROUP_2.carr
  rw [hNb,
      GROUP_2.th10 hG.1 hG.2.2 (TARSKI.singleton a) N.carrier (GROUP_2.setMul G N.carrier (TARSKI.singleton b)),
      ← GROUP_2.th10 hG.1 hG.2.2 N.carrier N.carrier (TARSKI.singleton b),
      hAA, ← hNb,
      ← GROUP_2.th10 hG.1 hG.2.2 (TARSKI.singleton a) (TARSKI.singleton b) N.carrier,
      hsing]

/-- Mizar GROUP_6:16: Cosets N is closed under set multiplication A1 * A2. -/
theorem th16 {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN)
    {A1 A2 : TarskiSet.{u}} (h1 : A1 ∈ Cosets G N) (h2 : A2 ∈ Cosets G N) :
    GROUP_2.setMul G A1 A2 ∈ Cosets G N := by
  rcases th13 hG hN hNorm h1 with ⟨a, ha, rfl, _⟩
  rcases th13 hG hN hNorm h2 with ⟨b, hb, rfl, _⟩
  rw [coset_mul_eq hG hN hNorm ha hb]
  exact (th14 hG hN hNorm (mul_mem hG ha hb)).1

/-- Mizar GROUP_6:def 3: coset multiplication CosOp N on Cosets N. -/
noncomputable def CosOp (G N : ALGSTR_0.MultMagma.{u}) : TarskiSet.{u} :=
  sep
    (ZFMISC_1.product (ZFMISC_1.product (Cosets G N) (Cosets G N)) (Cosets G N))
    (fun p =>
      ∃ A1 A2, A1 ∈ Cosets G N ∧ A2 ∈ Cosets G N ∧
        p = TARSKI.pair (TARSKI.pair A1 A2) (GROUP_2.setMul G A1 A2))

theorem CosOp_binOp {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN) :
    BINOP_1.isBinOp (CosOp G N) (Cosets G N) := by
  have hrel : RELAT_1.isRelation (CosOp G N) := by
    intro p hp
    rcases (mem_sep.mp hp).2 with ⟨A1, A2, _, _, rfl⟩
    exact ⟨TARSKI.pair A1 A2, GROUP_2.setMul G A1 A2, rfl⟩
  have hfunL : FUNCT_1.isFunctionLike (CosOp G N) := by
    intro x y1 y2 h1 h2
    rcases (mem_sep.mp h1).2 with ⟨A1, A2, _, _, hp1⟩
    rcases (mem_sep.mp h2).2 with ⟨B1, B2, _, _, hp2⟩
    rcases XTUPLE_0.th1 hp1 with ⟨hx1, hy1⟩
    rcases XTUPLE_0.th1 hp2 with ⟨hx2, hy2⟩
    rcases XTUPLE_0.th1 (hx1.symm.trans hx2) with ⟨rfl, rfl⟩
    exact hy1.trans hy2.symm
  have hdom : RELAT_1.dom (CosOp G N) = ZFMISC_1.product (Cosets G N) (Cosets G N) := by
    apply eq_of_sub <;> intro x hx
    · rcases (RELAT_1.dom_iff (CosOp G N) x).mp hx with ⟨y, hy⟩
      rcases (mem_sep.mp hy).2 with ⟨A1, A2, hA1, hA2, hp⟩
      rcases XTUPLE_0.th1 hp with ⟨rfl, _⟩
      exact ZFMISC_1.th87.mpr ⟨hA1, hA2⟩
    · rcases (ZFMISC_1.def2 _ _ x).mp hx with ⟨A1, A2, hA1, hA2, rfl⟩
      refine (RELAT_1.dom_iff (CosOp G N) _).mpr ⟨GROUP_2.setMul G A1 A2, ?_⟩
      exact mem_sep.mpr ⟨ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hA1, hA2⟩,
        th16 hG hN hNorm hA1 hA2⟩, A1, A2, hA1, hA2, rfl⟩
  have hrng : RELAT_1.rng (CosOp G N) ⊆ Cosets G N := by
    intro y hy
    rcases (RELAT_1.rng_iff (CosOp G N) y).mp hy with ⟨x, hx⟩
    rcases (mem_sep.mp hx).2 with ⟨A1, A2, hA1, hA2, hp⟩
    rcases XTUPLE_0.th1 hp with ⟨_, rfl⟩
    exact th16 hG hN hNorm hA1 hA2
  exact FUNCT_2.functionOf_of ⟨hrel, hfunL⟩ hdom hrng

theorem CosOp_apply {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN)
    {A1 A2 : TarskiSet.{u}} (h1 : A1 ∈ Cosets G N) (h2 : A2 ∈ Cosets G N) :
    BINOP_1.apply2 (CosOp G N) A1 A2 = GROUP_2.setMul G A1 A2 := by
  have hbo := CosOp_binOp hG hN hNorm
  have hmem : TARSKI.pair (TARSKI.pair A1 A2) (GROUP_2.setMul G A1 A2) ∈
      CosOp G N :=
    mem_sep.mpr ⟨ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨h1, h2⟩,
      th16 hG hN hNorm h1 h2⟩, A1, A2, h1, h2, rfl⟩
  exact ((FUNCT_1.th1 (FUNCT_2.functionOf_isFunction hbo).2).mp hmem).2.symm

/-- Mizar GROUP_6:def 4: quotient group G ./. N. -/
noncomputable def quotientGroup {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN) :
    ALGSTR_0.MultMagma.{u} :=
  { carrier := Cosets G N
    multF := CosOp G N
    multF_binOp := CosOp_binOp hG hN hNorm }

/-- Mizar GROUP_6:17: (G ./. N).carrier = Cosets N. -/
theorem th17 {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN) :
    (quotientGroup hG hN hNorm).carrier = Cosets G N := rfl

/-- Mizar GROUP_6:18: (G ./. N).multF = CosOp N. -/
theorem th18 {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN) :
    (quotientGroup hG hN hNorm).multF = CosOp G N := rfl

/-- Mizar GROUP_6:19 / 20: multiplication in G ./. N is set multiplication T1 * T2. -/
theorem th19 {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN)
    {T1 T2 : TarskiSet.{u}} (h1 : T1 ∈ (quotientGroup hG hN hNorm).carrier)
    (h2 : T2 ∈ (quotientGroup hG hN hNorm).carrier) :
    GROUP_2.setMul G T1 T2 = ALGSTR_0.mul (quotientGroup hG hN hNorm) T1 T2 :=
  (CosOp_apply hG hN hNorm h1 h2).symm

theorem th20 {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN)
    {T1 T2 : TarskiSet.{u}} (h1 : T1 ∈ (quotientGroup hG hN hNorm).carrier)
    (h2 : T2 ∈ (quotientGroup hG hN hNorm).carrier) :
    ALGSTR_0.mul (quotientGroup hG hN hNorm) T1 T2 = GROUP_2.setMul G T1 T2 :=
  CosOp_apply hG hN hNorm h1 h2

/-- Registration: G ./. N is a group. -/
theorem quotientGroup_isGroup {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN) :
    GROUP_1.isGroup (quotientGroup hG hN hNorm) := by
  let Q := quotientGroup hG hN hNorm
  have hNmem : GROUP_2.carr N ∈ Q.carrier := (GROUP_2.th135 hG hN).1
  have hne : Q.carrier ≠ ∅ := ne_empty_of_mem hNmem
  have hNcos : GROUP_2.carr N = GROUP_2.lCoset G (GROUP_1.oneG G) N :=
    (GROUP_2.th109 hG hN).1.symm
  have hgl : GROUP_1.isGroupLike Q := by
    refine ⟨GROUP_2.carr N, mem_elem hNmem, fun S hS => ?_⟩
    have hSc : S ∈ Cosets G N := elem_mem hne hS
    rcases th13 hG hN hNorm hSc with ⟨a, ha, rfl, _⟩
    have hmul1 : ALGSTR_0.mul Q (GROUP_2.lCoset G a N) (GROUP_2.carr N) =
        GROUP_2.lCoset G a N := by
      rw [th20 hG hN hNorm hSc hNmem, hNcos, coset_mul_eq hG hN hNorm ha (one_mem hG),
          mul_one hG ha]
    have h1mul : ALGSTR_0.mul Q (GROUP_2.carr N) (GROUP_2.lCoset G a N) =
        GROUP_2.lCoset G a N := by
      rw [th20 hG hN hNorm hNmem hSc, hNcos, coset_mul_eq hG hN hNorm (one_mem hG) ha,
          one_mul hG ha]
    have hinv_mem : GROUP_2.lCoset G (GROUP_1.invG G a) N ∈ Q.carrier :=
      (th14 hG hN hNorm (inv_mem hG)).1
    refine ⟨hmul1, h1mul, GROUP_2.lCoset G (GROUP_1.invG G a) N,
      mem_elem hinv_mem, ?_, ?_⟩
    · rw [th20 hG hN hNorm hSc hinv_mem, coset_mul_eq hG hN hNorm ha (inv_mem hG),
          mul_inv hG ha, ← hNcos]
    · rw [th20 hG hN hNorm hinv_mem hSc, coset_mul_eq hG hN hNorm (inv_mem hG) ha,
          inv_mul hG ha, ← hNcos]
  have hassoc : GROUP_1.isAssociative Q := by
    intro x y z hx hy hz
    have hxc := elem_mem hne hx
    have hyc := elem_mem hne hy
    have hzc := elem_mem hne hz
    have hxy := th16 hG hN hNorm hxc hyc
    have hyz := th16 hG hN hNorm hyc hzc
    rw [th20 hG hN hNorm hxc hyc, th20 hG hN hNorm hxy hzc,
        th20 hG hN hNorm hyc hzc, th20 hG hN hNorm hxc hyz]
    exact GROUP_2.th10 hG.1 hG.2.2 x y z
  exact ⟨hne, hgl, hassoc⟩

/-- Mizar GROUP_6:21: every element of G ./. N is a * N = N * a for some a ∈ G. -/
theorem th21 {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN)
    {S : TarskiSet.{u}} (hS : S ∈ (quotientGroup hG hN hNorm).carrier) :
    ∃ a, a ∈ G.carrier ∧ S = GROUP_2.lCoset G a N ∧ S = GROUP_2.rCoset G N a :=
  th13 hG hN hNorm hS

/-- Mizar GROUP_6:22: N * a, a * N, and carr N belong to G ./. N. -/
theorem th22 {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    GROUP_2.rCoset G N a ∈ (quotientGroup hG hN hNorm).carrier ∧
    GROUP_2.lCoset G a N ∈ (quotientGroup hG hN hNorm).carrier ∧
    GROUP_2.carr N ∈ (quotientGroup hG hN hNorm).carrier :=
  ⟨(th14 hG hN hNorm ha).2, (th14 hG hN hNorm ha).1, (GROUP_2.th135 hG hN).1⟩

/-- Mizar GROUP_6:23: x ∈ G ./. N ↔ ∃ a ∈ G, x = a * N ∧ x = N * a. -/
theorem th23 {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN) {x : TarskiSet.{u}} :
    x ∈ (quotientGroup hG hN hNorm).carrier ↔
      ∃ a, a ∈ G.carrier ∧ x = GROUP_2.lCoset G a N ∧ x = GROUP_2.rCoset G N a :=
  ⟨th13 hG hN hNorm, fun ⟨_, ha, h, _⟩ => h ▸ (th14 hG hN hNorm ha).1⟩

/-- Mizar GROUP_6:24: 1_(G ./. N) = carr N. -/
theorem th24 {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN) :
    GROUP_1.oneG (quotientGroup hG hN hNorm) = GROUP_2.carr N := by
  let Q := quotientGroup hG hN hNorm
  have hQ := quotientGroup_isGroup hG hN hNorm
  have hNmem : GROUP_2.carr N ∈ Q.carrier := (GROUP_2.th135 hG hN).1
  have hNcos : GROUP_2.carr N = GROUP_2.lCoset G (GROUP_1.oneG G) N :=
    (GROUP_2.th109 hG hN).1.symm
  have hmul : ALGSTR_0.mul Q (GROUP_2.carr N) (GROUP_2.carr N) = GROUP_2.carr N := by
    rw [th20 hG hN hNorm hNmem hNmem, hNcos, coset_mul_eq hG hN hNorm (one_mem hG) (one_mem hG),
        mul_one hG (one_mem hG)]
  have h1 : ALGSTR_0.mul Q (GROUP_2.carr N) (GROUP_1.oneG Q) = GROUP_2.carr N :=
    mul_one hQ hNmem
  exact GROUP_1.th6 hQ (mem_elem hNmem) (mem_elem (one_mem hQ)) (mem_elem hNmem)
    (Or.inl (h1.trans hmul.symm))

/-- Mizar GROUP_6:25: (a * N)" = a" * N in G ./. N. -/
theorem th25 {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN)
    {a S : TarskiSet.{u}} (ha : a ∈ G.carrier) (hS : S = GROUP_2.lCoset G a N) :
    GROUP_1.invG (quotientGroup hG hN hNorm) S = GROUP_2.lCoset G (GROUP_1.invG G a) N := by
  let Q := quotientGroup hG hN hNorm
  have hQ := quotientGroup_isGroup hG hN hNorm
  have hSm : S ∈ Q.carrier := hS ▸ (th14 hG hN hNorm ha).1
  have hAm : GROUP_2.lCoset G (GROUP_1.invG G a) N ∈ Q.carrier :=
    (th14 hG hN hNorm (inv_mem hG)).1
  have hprod : ALGSTR_0.mul Q S (GROUP_2.lCoset G (GROUP_1.invG G a) N) = GROUP_1.oneG Q := by
    rw [th20 hG hN hNorm hSm hAm, hS, coset_mul_eq hG hN hNorm ha (inv_mem hG),
        mul_inv hG ha, (GROUP_2.th109 hG hN).1, th24 hG hN hNorm]
  exact inv_eq_of_mul_one hQ hSm hAm hprod

/-- Mizar GROUP_6:26: card (G ./. N) = Index N. -/
theorem th26 {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN) :
    STRUCT_0.card (quotientGroup hG hN hNorm).toOneSorted = GROUP_2.Index G N := rfl

/-- Mizar GROUP_6:27: for finite Left_Cosets N, card (G ./. N) = Index N and G ./. N is finite. -/
theorem th27 {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN)
    (hfin : FINSET_1.isFinite (GROUP_2.LeftCosets G N)) :
    FINSET_1.isFinite (quotientGroup hG hN hNorm).carrier ∧
    STRUCT_0.card (quotientGroup hG hN hNorm).toOneSorted = GROUP_2.Index G N :=
  ⟨hfin, rfl⟩

/-- Mizar GROUP_6:28: if M ◁ G and M ≤ B, then B ./. M ≤ G ./. M. -/
theorem th28 {G B M : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hB : GROUP_2.isSubgroup B G) (hM : GROUP_2.isSubgroup M G)
    (hNorm : GROUP_3.isNormal hG M hM) (hMB : GROUP_2.isSubgroup M B) :
    GROUP_2.isSubgroup
      (quotientGroup (sub_isGroup hG hB) hMB (th8 hG hB hM hNorm hMB))
      (quotientGroup hG hM hNorm) := by
  let QB := quotientGroup (sub_isGroup hG hB) hMB (th8 hG hB hM hNorm hMB)
  let QG := quotientGroup hG hM hNorm
  have hQB := quotientGroup_isGroup (sub_isGroup hG hB) hMB (th8 hG hB hM hNorm hMB)
  have hsub : QB.carrier ⊆ QG.carrier := by
    intro x hx
    rcases th13 (sub_isGroup hG hB) hMB (th8 hG hB hM hNorm hMB) hx with ⟨a, haB, rfl, _⟩
    rw [(th2 hG hB hMB haB).1]
    exact (th14 hG hM hNorm (hB.2.2.1 a haB)).1
  have hmult : QB.multF = RELAT_1.restrict QG.multF (ZFMISC_1.product QB.carrier QB.carrier) := by
    have hboB := FUNCT_2.functionOf_isFunction QB.multF_binOp
    have hboG := FUNCT_2.functionOf_isFunction QG.multF_binOp
    have hfunR : FUNCT_1.isFunction (RELAT_1.restrict QG.multF (ZFMISC_1.product QB.carrier QB.carrier)) :=
      FUNCT_1.restrict_isFunction hboG
    have hdomB : RELAT_1.dom QB.multF = ZFMISC_1.product QB.carrier QB.carrier :=
      func_dom QB.multF_binOp hQB.1
    have hdomG : RELAT_1.dom QG.multF = ZFMISC_1.product QG.carrier QG.carrier :=
      func_dom QG.multF_binOp (quotientGroup_isGroup hG hM hNorm).1
    have hsubP : ZFMISC_1.product QB.carrier QB.carrier ⊆ RELAT_1.dom QG.multF := by
      rw [hdomG]; intro p hp
      rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨x, y, hx, hy, rfl⟩
      exact ZFMISC_1.th87.mpr ⟨hsub x hx, hsub y hy⟩
    have hdomR : RELAT_1.dom (RELAT_1.restrict QG.multF (ZFMISC_1.product QB.carrier QB.carrier)) =
        ZFMISC_1.product QB.carrier QB.carrier :=
      (RELAT_1.th61 (R := QG.multF)).trans ((XBOOLE_0.inter_comm _ _).trans (XBOOLE_1.th28 hsubP))
    refine FUNCT_1.th2 hboB hfunR (hdomB.trans hdomR.symm) (fun p hp => ?_)
    rw [hdomB] at hp
    rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨A1, A2, hA1, hA2, rfl⟩
    rw [FUNCT_1.th49 hboG.2 (ZFMISC_1.th87.mpr ⟨hA1, hA2⟩)]
    change ALGSTR_0.mul QB A1 A2 = ALGSTR_0.mul QG A1 A2
    rw [th20 (sub_isGroup hG hB) hMB (th8 hG hB hM hNorm hMB) hA1 hA2,
        th20 hG hM hNorm (hsub A1 hA1) (hsub A2 hA2)]
    rcases th13 (sub_isGroup hG hB) hMB (th8 hG hB hM hNorm hMB) hA1 with ⟨a, haB, rfl, _⟩
    rcases th13 (sub_isGroup hG hB) hMB (th8 hG hB hM hNorm hMB) hA2 with ⟨b, hbB, rfl, _⟩
    rw [coset_mul_eq (sub_isGroup hG hB) hMB (th8 hG hB hM hNorm hMB) haB hbB,
        (th2 hG hB hMB haB).1, (th2 hG hB hMB hbB).1,
        coset_mul_eq hG hM hNorm (hB.2.2.1 a haB) (hB.2.2.1 b hbB),
        GROUP_2.th43 hG.1 hB haB hbB,
        (th2 hG hB hMB (GROUP_2.th50 hG.1 hB haB hbB)).1]
  exact ⟨hQB.1, hQB.2.1, hsub, hmult⟩

/-- Mizar GROUP_6:29: if N, M ◁ G and M ≤ N, then N ./. M ◁ G ./. M. -/
theorem th29 {G N M : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hM : GROUP_2.isSubgroup M G)
    (hNormN : GROUP_3.isNormal hG N hN) (hNormM : GROUP_3.isNormal hG M hM)
    (hMN : GROUP_2.isSubgroup M N) :
    GROUP_3.isNormal (quotientGroup_isGroup hG hM hNormM)
      (quotientGroup (sub_isGroup hG hN) hMN (th8 hG hN hM hNormM hMN))
      (th28 hG hN hM hNormM hMN) := by
  let QG := quotientGroup hG hM hNormM
  let QN := quotientGroup (sub_isGroup hG hN) hMN (th8 hG hN hM hNormM hMN)
  have hQG := quotientGroup_isGroup hG hM hNormM
  have hQN_sub := th28 hG hN hM hNormM hMN
  refine (GROUP_3.th117 hQG hQN_sub).mpr (fun S hS => ?_)
  rcases th13 hG hM hNormM hS with ⟨a, ha, rfl, _⟩
  have hNa := (GROUP_3.th117 hG hN).mp hNormN a ha
  apply eq_of_sub <;> intro Y hY
  · rcases (GROUP_2.th103 hQG.1 hS).mp hY with ⟨T, hTG, rfl, hTN⟩
    rcases th13 (sub_isGroup hG hN) hMN (th8 hG hN hM hNormM hMN) hTN with ⟨b, hbN, rfl, _⟩
    have hbG := hN.2.2.1 b hbN
    have hab : ALGSTR_0.mul G a b ∈ GROUP_2.rCoset G N a :=
      hNa ▸ (GROUP_2.th103 hG.1 ha).mpr ⟨b, hbG, rfl, hbN⟩
    rcases (GROUP_2.th104 hG.1 ha).mp hab with ⟨b', hb'G, heq, hb'N⟩
    have hT' : GROUP_2.lCoset G b' M ∈ QN.carrier := by
      rw [← (th2 hG hN hMN hb'N).1]
      exact (th14 (sub_isGroup hG hN) hMN (th8 hG hN hM hNormM hMN) hb'N).1
    refine (GROUP_2.th104 hQG.1 hS).mpr ⟨GROUP_2.lCoset G b' M, hQN_sub.2.2.1 _ hT', ?_, hT'⟩
    rw [th20 hG hM hNormM hS hTG, th20 hG hM hNormM (hQN_sub.2.2.1 _ hT') hS,
        (th2 hG hN hMN hbN).1, coset_mul_eq hG hM hNormM ha hbG,
        coset_mul_eq hG hM hNormM hb'G ha, heq]
  · rcases (GROUP_2.th104 hQG.1 hS).mp hY with ⟨T, hTG, rfl, hTN⟩
    rcases th13 (sub_isGroup hG hN) hMN (th8 hG hN hM hNormM hMN) hTN with ⟨b, hbN, rfl, _⟩
    have hbG := hN.2.2.1 b hbN
    have hba : ALGSTR_0.mul G b a ∈ GROUP_2.lCoset G a N :=
      hNa.symm ▸ (GROUP_2.th104 hG.1 ha).mpr ⟨b, hbG, rfl, hbN⟩
    rcases (GROUP_2.th103 hG.1 ha).mp hba with ⟨b', hb'G, heq, hb'N⟩
    have hT' : GROUP_2.lCoset G b' M ∈ QN.carrier := by
      rw [← (th2 hG hN hMN hb'N).1]
      exact (th14 (sub_isGroup hG hN) hMN (th8 hG hN hM hNormM hMN) hb'N).1
    refine (GROUP_2.th103 hQG.1 hS).mpr ⟨GROUP_2.lCoset G b' M, hQN_sub.2.2.1 _ hT', ?_, hT'⟩
    rw [th20 hG hM hNormM hTG hS, th20 hG hM hNormM hS (hQN_sub.2.2.1 _ hT'),
        (th2 hG hN hMN hbN).1, coset_mul_eq hG hM hNormM hbG ha,
        coset_mul_eq hG hM hNormM ha hb'G, heq]

/-- Mizar GROUP_6:30: G ./. N is commutative ↔ G' ≤ N. -/
theorem th30 {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN) :
    GROUP_1.isCommutative (quotientGroup hG hN hNorm) ↔
      GROUP_2.isSubgroup (GROUP_5.derivedSubgroup hG) N := by
  let Q := quotientGroup hG hN hNorm
  have hQ := quotientGroup_isGroup hG hN hNorm
  rw [th7 hG hN]
  have hcomm_eq : ∀ a b, a ∈ G.carrier → b ∈ G.carrier →
      GROUP_5.comm G a b =
        ALGSTR_0.mul G (GROUP_1.invG G (ALGSTR_0.mul G b a)) (ALGSTR_0.mul G a b) := by
    intro a b ha hb
    unfold GROUP_5.comm
    rw [inv_mul_eq hG hb ha,
        ← mul_assoc hG (mul_mem hG (inv_mem hG) (inv_mem hG)) ha hb]
  constructor
  · intro hcomm a b ha hb
    have hA : GROUP_2.lCoset G a N ∈ Q.carrier := (th14 hG hN hNorm ha).1
    have hB : GROUP_2.lCoset G b N ∈ Q.carrier := (th14 hG hN hNorm hb).1
    have hAB := hcomm (GROUP_2.lCoset G a N) (GROUP_2.lCoset G b N)
      (mem_elem hA) (mem_elem hB)
    rw [th20 hG hN hNorm hA hB, th20 hG hN hNorm hB hA,
        coset_mul_eq hG hN hNorm ha hb, coset_mul_eq hG hN hNorm hb ha] at hAB
    have h1 := (GROUP_2.th114 hG hN (mul_mem hG ha hb) (mul_mem hG hb ha)).mp hAB
    rw [hcomm_eq a b ha hb]
    exact h1
  · intro hcomm S1 S2 hS1 hS2
    have h1c := elem_mem hQ.1 hS1
    have h2c := elem_mem hQ.1 hS2
    rcases th13 hG hN hNorm h1c with ⟨a, ha, rfl, _⟩
    rcases th13 hG hN hNorm h2c with ⟨b, hb, rfl, _⟩
    rw [th20 hG hN hNorm h1c h2c, th20 hG hN hNorm h2c h1c,
        coset_mul_eq hG hN hNorm ha hb, coset_mul_eq hG hN hNorm hb ha]
    have hc : ALGSTR_0.mul G (GROUP_1.invG G (ALGSTR_0.mul G b a)) (ALGSTR_0.mul G a b) ∈
        N.carrier := (hcomm_eq a b ha hb) ▸ hcomm a b ha hb
    exact (GROUP_2.th114 hG hN (mul_mem hG ha hb) (mul_mem hG hb ha)).mpr hc

/-! ## Group Homomorphisms (Def6, Th31-Th39) -/

/-- Mizar GROUP_6:def 6: f : G → H is multiplicative (a group homomorphism). -/
def isMultiplicative (G H : ALGSTR_0.MultMagma.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ a b, a ∈ G.carrier → b ∈ G.carrier →
    FUNCT_1.apply f (ALGSTR_0.mul G a b) =
      ALGSTR_0.mul H (FUNCT_1.apply f a) (FUNCT_1.apply f b)

/-- A group homomorphism from G to H is a multiplicative function G.carrier → H.carrier. -/
def isHomomorphism (G H : ALGSTR_0.MultMagma.{u}) (f : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf f G.carrier H.carrier ∧ isMultiplicative G H f

/-- Mizar GROUP_6:31: g.(1_G) = 1_H. -/
theorem th31 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {g : TarskiSet.{u}} (hg : isHomomorphism G H g) :
    FUNCT_1.apply g (GROUP_1.oneG G) = GROUP_1.oneG H := by
  have h1m : FUNCT_1.apply g (GROUP_1.oneG G) ∈ H.carrier :=
    func_apply_mem hg.1 hH.1 (one_mem hG)
  have heq : ALGSTR_0.mul H (FUNCT_1.apply g (GROUP_1.oneG G)) (FUNCT_1.apply g (GROUP_1.oneG G)) =
      ALGSTR_0.mul H (FUNCT_1.apply g (GROUP_1.oneG G)) (GROUP_1.oneG H) := by
    rw [← hg.2 _ _ (one_mem hG) (one_mem hG), mul_one hG (one_mem hG), mul_one hH h1m]
  exact GROUP_1.th6 hH (mem_elem h1m) (mem_elem h1m) (mem_elem (one_mem hH)) (Or.inl heq)

/-- Mizar GROUP_6:32: g.(a") = (g.a)". -/
theorem th32 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {g a : TarskiSet.{u}} (hg : isHomomorphism G H g) (ha : a ∈ G.carrier) :
    FUNCT_1.apply g (GROUP_1.invG G a) = GROUP_1.invG H (FUNCT_1.apply g a) := by
  have hga := func_apply_mem hg.1 hH.1 ha
  have hgia := func_apply_mem hg.1 hH.1 (inv_mem hG (a := a))
  have hprod : ALGSTR_0.mul H (FUNCT_1.apply g a) (FUNCT_1.apply g (GROUP_1.invG G a)) =
      GROUP_1.oneG H := by
    rw [← hg.2 a (GROUP_1.invG G a) ha (inv_mem hG), mul_inv hG ha, th31 hG hH hg]
  exact (inv_eq_of_mul_one hH hga hgia hprod).symm

/-- Mizar GROUP_6:33: g.(a |^ b) = (g.a) |^ (g.b). -/
theorem th33 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {g a b : TarskiSet.{u}} (hg : isHomomorphism G H g)
    (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    FUNCT_1.apply g (GROUP_3.conj G a b) =
      GROUP_3.conj H (FUNCT_1.apply g a) (FUNCT_1.apply g b) := by
  unfold GROUP_3.conj
  rw [hg.2 _ b (mul_mem hG (inv_mem hG) ha) hb,
      hg.2 _ a (inv_mem hG) ha, th32 hG hH hg hb]

/-- Mizar GROUP_6:34: g.[a, b] = [g.a, g.b]. -/
theorem th34 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {g a b : TarskiSet.{u}} (hg : isHomomorphism G H g)
    (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    FUNCT_1.apply g (GROUP_5.comm G a b) =
      GROUP_5.comm H (FUNCT_1.apply g a) (FUNCT_1.apply g b) := by
  unfold GROUP_5.comm
  rw [hg.2 _ b (mul_mem hG (mul_mem hG (inv_mem hG) (inv_mem hG)) ha) hb,
      hg.2 _ a (mul_mem hG (inv_mem hG) (inv_mem hG)) ha,
      hg.2 _ _ (inv_mem hG) (inv_mem hG),
      th32 hG hH hg ha, th32 hG hH hg hb]

/-- Mizar GROUP_6:35: g.[a1, a2, a3] = [g.a1, g.a2, g.a3]. -/
theorem th35 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {g a1 a2 a3 : TarskiSet.{u}} (hg : isHomomorphism G H g)
    (h1 : a1 ∈ G.carrier) (h2 : a2 ∈ G.carrier) (h3 : a3 ∈ G.carrier) :
    FUNCT_1.apply g (GROUP_5.comm3 G a1 a2 a3) =
      GROUP_5.comm3 H (FUNCT_1.apply g a1) (FUNCT_1.apply g a2) (FUNCT_1.apply g a3) := by
  unfold GROUP_5.comm3
  have hc12 : GROUP_5.comm G a1 a2 ∈ G.carrier :=
    mul_mem hG (mul_mem hG (mul_mem hG (inv_mem hG) (inv_mem hG)) h1) h2
  rw [th34 hG hH hg hc12 h3, th34 hG hH hg h1 h2]

/-- Mizar GROUP_6:36: g.(a |^ n) = (g.a) |^ n for natural n. -/
theorem th36 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {g a n : TarskiSet.{u}} (hg : isHomomorphism G H g)
    (ha : a ∈ G.carrier) (hn : ORDINAL1.isNatural n) :
    FUNCT_1.apply g (BINOP_1.apply2 (GROUP_1.power G) a n) =
      BINOP_1.apply2 (GROUP_1.power H) (FUNCT_1.apply g a) n := by
  have hga := func_apply_mem hg.1 hH.1 ha
  refine NAT_1.sch_NatInd
    (fun k => FUNCT_1.apply g (BINOP_1.apply2 (GROUP_1.power G) a k) =
      BINOP_1.apply2 (GROUP_1.power H) (FUNCT_1.apply g a) k) ?_ ?_ n hn
  · rw [GROUP_1.power_zero hG.1 ha, GROUP_1.power_zero hH.1 hga, th31 hG hH hg]
  · intro k hk ih
    have hpowG : BINOP_1.apply2 (GROUP_1.power G) a k ∈ G.carrier :=
      elem_mem hG.1 (GROUP_1.power_isElement hG.1 ha hk)
    rw [GROUP_1.power_succ hG.1 ha hk, GROUP_1.power_succ hH.1 hga hk,
        hg.2 _ a hpowG ha, ih]

/-- Mizar GROUP_6:37: g.(a |^ i) = (g.a) |^ i for integer i. -/
theorem th37 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {g a i : TarskiSet.{u}} (hg : isHomomorphism G H g)
    (ha : a ∈ G.carrier) (hi : INT_1.isInteger i) :
    FUNCT_1.apply g (GROUP_1.pow G a i) = GROUP_1.pow H (FUNCT_1.apply g a) i := by
  classical
  have hcabs_nat : ORDINAL1.isNatural (COMPLEX1.cabs i) := by
    rcases INT_1.th2 hi with ⟨k, hk, h | h⟩
    · have hkn := (ORDINAL1.def12 k).mpr hk
      rw [h, ABSVALUE.def1 (XREAL_0.natural_isReal hkn), ite_eq_left (NAT_1.th2 hkn)]
      exact hkn
    · have hkn := (ORDINAL1.def12 k).mpr hk
      have hkr := XREAL_0.natural_isReal hkn
      rw [h, ABSVALUE.def1 (XREAL_0.neg_isReal hkr)]
      split
      · next hge =>
        have hk0 : k = (∅ : TarskiSet.{u}) := by
          have hzr : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
            XREAL_0.natural_isReal ORDINAL1.empty_isNatural
          have hle : k ≤ᵉ (∅ : TarskiSet.{u}) := by
            have hadd0 : ∀ {c : TarskiSet.{u}}, XCMPLX_0.isComplex c →
                XCMPLX_0.add c (∅ : TarskiSet.{u}) = c := fun hc => by
              have h2 := XCMPLX_1.th26 hc (XCMPLX_0.neg_isComplex hc)
              rw [XCMPLX_0.def6 hc, XCMPLX_0.def8, XCMPLX_0.neg_involutive hc] at h2
              rw [XCMPLX_0.add_comm hc (XREAL_0.real_isComplex hzr)]
              exact h2.symm
            have h1 := (XREAL_1.th6 hzr (XREAL_0.neg_isReal hkr) hkr).mp hge
            rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.neg_isReal hkr))
                  (XREAL_0.real_isComplex hkr),
                XCMPLX_0.def6 (XREAL_0.real_isComplex hkr),
                XCMPLX_0.add_comm (XREAL_0.real_isComplex hzr) (XREAL_0.real_isComplex hkr),
                hadd0 (XREAL_0.real_isComplex hkr)] at h1
            exact h1
          exact XXREAL_0.th1 (XREAL_0.real_isExtReal hkr) (XREAL_0.real_isExtReal hzr)
            hle (NAT_1.th2 hkn)
        have hneg0 : XCMPLX_0.neg (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
          have hz := XREAL_0.real_isComplex (XREAL_0.natural_isReal ORDINAL1.empty_isNatural)
          have h2 := XCMPLX_1.th26 hz (XCMPLX_0.neg_isComplex hz)
          rw [XCMPLX_0.def6 hz, XCMPLX_0.def8, XCMPLX_0.neg_involutive hz] at h2
          exact (XCMPLX_0.neg_uniq hz hz h2.symm).symm
        rw [hk0, hneg0]; exact ORDINAL1.empty_isNatural
      · rw [XCMPLX_0.neg_involutive (XREAL_0.real_isComplex hkr)]; exact hkn
  unfold GROUP_1.pow
  split
  · exact th36 hG hH hg ha hcabs_nat
  · have hpowG : BINOP_1.apply2 (GROUP_1.power G) a (COMPLEX1.cabs i) ∈ G.carrier :=
      elem_mem hG.1 (GROUP_1.power_isElement hG.1 ha hcabs_nat)
    rw [th32 hG hH hg hpowG, th36 hG hH hg ha hcabs_nat]

/-- Mizar GROUP_6:38: id (the carrier of G) is multiplicative (a homomorphism G → G). -/
theorem th38 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    isHomomorphism G G (RELAT_1.id G.carrier) := by
  have hf : FUNCT_2.isFunctionOf (RELAT_1.id G.carrier) G.carrier G.carrier :=
    FUNCT_2.functionOf_of (FUNCT_1.id_isFunction G.carrier) (@RELAT_1.th45 G.carrier).1
      (by rw [(@RELAT_1.th45 G.carrier).2])
  refine ⟨hf, fun a b ha hb => ?_⟩
  rw [FUNCT_1.th18 (mul_mem hG ha hb), FUNCT_1.th18 ha, FUNCT_1.th18 hb]

/-- Mizar GROUP_6:39: composition h1 * h of homomorphisms is a homomorphism. -/
theorem th39 {G H I : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_1.isGroup H) (hI : GROUP_1.isGroup I)
    {h h1 : TarskiSet.{u}} (hh : isHomomorphism G H h) (hh1 : isHomomorphism H I h1) :
    isHomomorphism G I (RELAT_1.comp h h1) := by
  have hcomp := isFunctionOf_comp hh.1 hh1.1 hH.1 hI.1
  refine ⟨hcomp, fun a b ha hb => ?_⟩
  have hdom : RELAT_1.dom h = G.carrier := func_dom hh.1 hH.1
  have hab := mul_mem hG ha hb
  have hf1 := (FUNCT_2.functionOf_isFunction hh.1).2
  have hf2 := (FUNCT_2.functionOf_isFunction hh1.1).2
  rw [FUNCT_1.th13 hf1 hf2 (hdom ▸ hab),
      FUNCT_1.th13 hf1 hf2 (hdom ▸ ha),
      FUNCT_1.th13 hf1 hf2 (hdom ▸ hb),
      hh.2 a b ha hb,
      hh1.2 _ _ (func_apply_mem hh.1 hH.1 ha) (func_apply_mem hh.1 hH.1 hb)]

/-! ## Trivial Homomorphism 1:(G, H) and Natural Homomorphism nat_hom N (Def7-Def8, Th40) -/

/-- Mizar GROUP_6:def 7: trivial homomorphism 1:(G, H) sending every a ∈ G to 1_H. -/
noncomputable def trivialHom (G H : ALGSTR_0.MultMagma.{u}) : TarskiSet.{u} :=
  ZFMISC_1.product G.carrier (TARSKI.singleton (GROUP_1.oneG H))

theorem trivialHom_isHom {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_1.isGroup H) : isHomomorphism G H (trivialHom G H) := by
  have hrel : RELAT_1.isRelation (trivialHom G H) := by
    intro p hp
    rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨x, y, _, _, rfl⟩
    exact ⟨x, y, rfl⟩
  have hfunL : FUNCT_1.isFunctionLike (trivialHom G H) := by
    intro x y1 y2 h1 h2
    have e1 := (TARSKI.def1 _ _).mp (ZFMISC_1.th87.mp h1).2
    have e2 := (TARSKI.def1 _ _).mp (ZFMISC_1.th87.mp h2).2
    exact e1.trans e2.symm
  have hdom : RELAT_1.dom (trivialHom G H) = G.carrier := by
    apply eq_of_sub <;> intro x hx
    · rcases (RELAT_1.dom_iff _ x).mp hx with ⟨y, hy⟩
      exact (ZFMISC_1.th87.mp hy).1
    · exact (RELAT_1.dom_iff _ x).mpr ⟨GROUP_1.oneG H,
        ZFMISC_1.th87.mpr ⟨hx, (TARSKI.def1 _ _).mpr rfl⟩⟩
  have hrng : RELAT_1.rng (trivialHom G H) ⊆ H.carrier := by
    intro y hy
    rcases (RELAT_1.rng_iff _ y).mp hy with ⟨x, hx⟩
    rw [(TARSKI.def1 _ _).mp (ZFMISC_1.th87.mp hx).2]
    exact one_mem hH
  have hf := FUNCT_2.functionOf_of ⟨hrel, hfunL⟩ hdom hrng
  have happ : ∀ a, a ∈ G.carrier → FUNCT_1.apply (trivialHom G H) a = GROUP_1.oneG H := fun a ha =>
    ((FUNCT_1.th1 hfunL).mp (ZFMISC_1.th87.mpr ⟨ha, (TARSKI.def1 _ _).mpr rfl⟩)).2.symm
  refine ⟨hf, fun a b ha hb => ?_⟩
  rw [happ _ (mul_mem hG ha hb), happ a ha, happ b hb, mul_one hH (one_mem hH)]

theorem trivialHom_apply {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_1.isGroup H) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    FUNCT_1.apply (trivialHom G H) a = GROUP_1.oneG H := by
  have hf := FUNCT_2.functionOf_isFunction (trivialHom_isHom hG hH).1
  exact ((FUNCT_1.th1 hf.2).mp (ZFMISC_1.th87.mpr ⟨ha, (TARSKI.def1 _ _).mpr rfl⟩)).2.symm

/-- Mizar GROUP_6:40: h1 * 1:(G, H) = 1:(G, I) and 1:(H, I) * h = 1:(G, I). -/
theorem th40 {G H I : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_1.isGroup H) (hI : GROUP_1.isGroup I)
    {h h1 : TarskiSet.{u}} (hh : isHomomorphism G H h) (hh1 : isHomomorphism H I h1) :
    RELAT_1.comp (trivialHom G H) h1 = trivialHom G I ∧
    RELAT_1.comp h (trivialHom H I) = trivialHom G I := by
  have htrGH := trivialHom_isHom hG hH
  have htrHI := trivialHom_isHom hH hI
  have htrGI := trivialHom_isHom hG hI
  have hc1 := th39 hG hH hI htrGH hh1
  have hc2 := th39 hG hH hI hh htrHI
  constructor
  · refine FUNCT_1.th2 (FUNCT_2.functionOf_isFunction hc1.1)
      (FUNCT_2.functionOf_isFunction htrGI.1)
      ((func_dom hc1.1 hI.1).trans (func_dom htrGI.1 hI.1).symm) (fun x hx => ?_)
    rw [func_dom hc1.1 hI.1] at hx
    rw [FUNCT_1.th13 (FUNCT_2.functionOf_isFunction htrGH.1).2
          (FUNCT_2.functionOf_isFunction hh1.1).2 ((func_dom htrGH.1 hH.1) ▸ hx),
        trivialHom_apply hG hH hx, th31 hH hI hh1, trivialHom_apply hG hI hx]
  · refine FUNCT_1.th2 (FUNCT_2.functionOf_isFunction hc2.1)
      (FUNCT_2.functionOf_isFunction htrGI.1)
      ((func_dom hc2.1 hI.1).trans (func_dom htrGI.1 hI.1).symm) (fun x hx => ?_)
    rw [func_dom hc2.1 hI.1] at hx
    rw [FUNCT_1.th13 (FUNCT_2.functionOf_isFunction hh.1).2
          (FUNCT_2.functionOf_isFunction htrHI.1).2 ((func_dom hh.1 hH.1) ▸ hx),
        trivialHom_apply hH hI (func_apply_mem hh.1 hH.1 hx), trivialHom_apply hG hI hx]

/-- Mizar GROUP_6:def 8: natural homomorphism nat_hom N : G → G ./. N (a ↦ a * N). -/
noncomputable def natHom (G N : ALGSTR_0.MultMagma.{u}) : TarskiSet.{u} :=
  sep (ZFMISC_1.product G.carrier (Cosets G N))
    (fun p => ∃ a, a ∈ G.carrier ∧ p = TARSKI.pair a (GROUP_2.lCoset G a N))

theorem natHom_isHom {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN) :
    isHomomorphism G (quotientGroup hG hN hNorm) (natHom G N) := by
  have hrel : RELAT_1.isRelation (natHom G N) := by
    intro p hp
    rcases (mem_sep.mp hp).2 with ⟨a, _, rfl⟩
    exact ⟨a, GROUP_2.lCoset G a N, rfl⟩
  have hfunL : FUNCT_1.isFunctionLike (natHom G N) := by
    intro x y1 y2 h1 h2
    rcases (mem_sep.mp h1).2 with ⟨a1, _, hp1⟩
    rcases (mem_sep.mp h2).2 with ⟨a2, _, hp2⟩
    rcases XTUPLE_0.th1 hp1 with ⟨rfl, rfl⟩
    rcases XTUPLE_0.th1 hp2 with ⟨rfl, rfl⟩
    rfl
  have hdom : RELAT_1.dom (natHom G N) = G.carrier := by
    apply eq_of_sub <;> intro x hx
    · rcases (RELAT_1.dom_iff _ x).mp hx with ⟨y, hy⟩
      rcases (mem_sep.mp hy).2 with ⟨a, ha, hp⟩
      rcases XTUPLE_0.th1 hp with ⟨rfl, _⟩; exact ha
    · exact (RELAT_1.dom_iff _ x).mpr ⟨GROUP_2.lCoset G x N,
        mem_sep.mpr ⟨ZFMISC_1.th87.mpr ⟨hx, (th14 hG hN hNorm hx).1⟩, x, hx, rfl⟩⟩
  have hrng : RELAT_1.rng (natHom G N) ⊆ (quotientGroup hG hN hNorm).carrier := by
    intro y hy
    rcases (RELAT_1.rng_iff _ y).mp hy with ⟨x, hx⟩
    exact (ZFMISC_1.th87.mp (mem_sep.mp hx).1).2
  have hf := FUNCT_2.functionOf_of ⟨hrel, hfunL⟩ hdom hrng
  have happ : ∀ a, a ∈ G.carrier → FUNCT_1.apply (natHom G N) a = GROUP_2.lCoset G a N := fun a ha =>
    ((FUNCT_1.th1 hfunL).mp
      (mem_sep.mpr ⟨ZFMISC_1.th87.mpr ⟨ha, (th14 hG hN hNorm ha).1⟩, a, ha, rfl⟩)).2.symm
  refine ⟨hf, fun a b ha hb => ?_⟩
  rw [happ _ (mul_mem hG ha hb), happ a ha, happ b hb,
      th20 hG hN hNorm (th14 hG hN hNorm ha).1 (th14 hG hN hNorm hb).1,
      coset_mul_eq hG hN hNorm ha hb]

theorem natHom_apply {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    FUNCT_1.apply (natHom G N) a = GROUP_2.lCoset G a N := by
  have hf := FUNCT_2.functionOf_isFunction (natHom_isHom hG hN hNorm).1
  exact ((FUNCT_1.th1 hf.2).mp
    (mem_sep.mpr ⟨ZFMISC_1.th87.mpr ⟨ha, (th14 hG hN hNorm ha).1⟩, a, ha, rfl⟩)).2.symm

/-! ## Kernel Ker g (Def9, Th41-Th43) -/

/-- Carrier of Ker g: {a ∈ G | g.a = 1_H}. -/
noncomputable def kerCarrier (G H : ALGSTR_0.MultMagma.{u}) (g : TarskiSet.{u}) : TarskiSet.{u} :=
  sep G.carrier (fun a => FUNCT_1.apply g a = GROUP_1.oneG H)

/-- Mizar GROUP_6:def 9: kernel subgroup Ker g of a homomorphism g : G → H. -/
noncomputable def Ker {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_1.isGroup H) {g : TarskiSet.{u}} (hg : isHomomorphism G H g) :
    ALGSTR_0.MultMagma.{u} :=
  GROUP_2.mkSubgroup hG
    (A := kerCarrier G H g)
    (fun _ hx => (mem_sep.mp hx).1)
    (ne_empty_of_mem (mem_sep.mpr ⟨one_mem hG, th31 hG hH hg⟩))
    (fun a b ha hb => by
      rcases mem_sep.mp ha with ⟨haG, hga⟩
      rcases mem_sep.mp hb with ⟨hbG, hgb⟩
      exact mem_sep.mpr ⟨mul_mem hG haG hbG, by
        rw [hg.2 a b haG hbG, hga, hgb, mul_one hH (one_mem hH)]⟩)
    (fun a ha => by
      rcases mem_sep.mp ha with ⟨haG, hga⟩
      exact mem_sep.mpr ⟨inv_mem hG, by
        rw [th32 hG hH hg haG, hga, inv_one hH]⟩)

theorem Ker_isSubgroup {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_1.isGroup H) {g : TarskiSet.{u}} (hg : isHomomorphism G H g) :
    GROUP_2.isSubgroup (Ker hG hH hg) G :=
  GROUP_2.mkSubgroup_isSubgroup hG _ _ _ _

/-- Registration: Ker g is a normal subgroup of G. -/
theorem Ker_isNormal {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_1.isGroup H) {g : TarskiSet.{u}} (hg : isHomomorphism G H g) :
    GROUP_3.isNormal hG (Ker hG hH hg) (Ker_isSubgroup hG hH hg) := by
  refine (GROUP_3.th117 hG (Ker_isSubgroup hG hH hg)).mpr (fun a ha => ?_)
  have hga := func_apply_mem hg.1 hH.1 ha
  apply eq_of_sub <;> intro y hy
  · rcases (GROUP_2.th103 hG.1 ha).mp hy with ⟨k, hkG, rfl, hkK⟩
    have hgk : FUNCT_1.apply g k = GROUP_1.oneG H := (mem_sep.mp hkK).2
    let k' := ALGSTR_0.mul G (ALGSTR_0.mul G a k) (GROUP_1.invG G a)
    have hk'G : k' ∈ G.carrier := mul_mem hG (mul_mem hG ha hkG) (inv_mem hG)
    have hk'K : k' ∈ (Ker hG hH hg).carrier := mem_sep.mpr ⟨hk'G, by
      show FUNCT_1.apply g (ALGSTR_0.mul G (ALGSTR_0.mul G a k) (GROUP_1.invG G a)) = _
      rw [hg.2 _ _ (mul_mem hG ha hkG) (inv_mem hG), hg.2 a k ha hkG, hgk,
          mul_one hH hga, th32 hG hH hg ha, mul_inv hH hga]⟩
    refine (GROUP_2.th104 hG.1 ha).mpr ⟨k', hk'G, ?_, hk'K⟩
    show ALGSTR_0.mul G a k = ALGSTR_0.mul G (ALGSTR_0.mul G (ALGSTR_0.mul G a k) (GROUP_1.invG G a)) a
    rw [mul_assoc hG (mul_mem hG ha hkG) (inv_mem hG) ha, inv_mul hG ha, mul_one hG (mul_mem hG ha hkG)]
  · rcases (GROUP_2.th104 hG.1 ha).mp hy with ⟨k, hkG, rfl, hkK⟩
    have hgk : FUNCT_1.apply g k = GROUP_1.oneG H := (mem_sep.mp hkK).2
    let k' := ALGSTR_0.mul G (GROUP_1.invG G a) (ALGSTR_0.mul G k a)
    have hk'G : k' ∈ G.carrier := mul_mem hG (inv_mem hG) (mul_mem hG hkG ha)
    have hk'K : k' ∈ (Ker hG hH hg).carrier := mem_sep.mpr ⟨hk'G, by
      show FUNCT_1.apply g (ALGSTR_0.mul G (GROUP_1.invG G a) (ALGSTR_0.mul G k a)) = _
      rw [hg.2 _ _ (inv_mem hG) (mul_mem hG hkG ha), hg.2 k a hkG ha, hgk,
          one_mul hH hga, th32 hG hH hg ha, inv_mul hH hga]⟩
    refine (GROUP_2.th103 hG.1 ha).mpr ⟨k', hk'G, ?_, hk'K⟩
    show ALGSTR_0.mul G k a = ALGSTR_0.mul G a (ALGSTR_0.mul G (GROUP_1.invG G a) (ALGSTR_0.mul G k a))
    rw [← mul_assoc hG ha (inv_mem hG) (mul_mem hG hkG ha), mul_inv hG ha, one_mul hG (mul_mem hG hkG ha)]

/-- Mizar GROUP_6:41: a ∈ Ker h ↔ h.a = 1_H. -/
theorem th41 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {h a : TarskiSet.{u}} (hh : isHomomorphism G H h) (ha : a ∈ G.carrier) :
    a ∈ (Ker hG hH hh).carrier ↔ FUNCT_1.apply h a = GROUP_1.oneG H :=
  ⟨fun hx => (mem_sep.mp hx).2, fun heq => mem_sep.mpr ⟨ha, heq⟩⟩

/-- Mizar GROUP_6:42: Ker 1:(G, H) = G. -/
theorem th42 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H) :
    Ker hG hH (trivialHom_isHom hG hH) = G := by
  apply GROUP_2.th59 (Ker_isSubgroup hG hH _) (GROUP_2.th54 hG)
  apply eq_of_sub <;> intro x hx
  · exact (mem_sep.mp hx).1
  · exact mem_sep.mpr ⟨hx, trivialHom_apply hG hH hx⟩

/-- Mizar GROUP_6:43: Ker (nat_hom N) = N. -/
theorem th43 {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN) :
    Ker hG (quotientGroup_isGroup hG hN hNorm) (natHom_isHom hG hN hNorm) = N := by
  apply GROUP_2.th59 (Ker_isSubgroup hG _ _) hN
  apply eq_of_sub <;> intro x hx
  · rcases mem_sep.mp hx with ⟨hxG, heq⟩
    rw [natHom_apply hG hN hNorm hxG, th24 hG hN hNorm] at heq
    exact (GROUP_2.th113 hG hN hxG).mpr heq
  · have hxG := hN.2.2.1 x hx
    exact mem_sep.mpr ⟨hxG, by
      rw [natHom_apply hG hN hNorm hxG, th24 hG hN hNorm]
      exact (GROUP_2.th113 hG hN hxG).mp hx⟩

/-! ## Image Image g (Def10, Th44-Th59) -/

/-- Mizar GROUP_6:def 10: image subgroup Image g of a homomorphism g : G → H. -/
noncomputable def Image {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_1.isGroup H) {g : TarskiSet.{u}} (hg : isHomomorphism G H g) :
    ALGSTR_0.MultMagma.{u} :=
  GROUP_2.mkSubgroup hH
    (FUNCT_2.functionOf_rng_sub hg.1)
    (ne_empty_of_mem
      ((FUNCT_1.def3 (FUNCT_2.functionOf_isFunction hg.1).2).mpr
        ⟨GROUP_1.oneG G, func_dom hg.1 hH.1 ▸ one_mem hG, (th31 hG hH hg).symm⟩))
    (fun y1 y2 h1 h2 => by
      rcases (FUNCT_1.def3 (FUNCT_2.functionOf_isFunction hg.1).2).mp h1 with ⟨x1, hx1, rfl⟩
      rcases (FUNCT_1.def3 (FUNCT_2.functionOf_isFunction hg.1).2).mp h2 with ⟨x2, hx2, rfl⟩
      rw [func_dom hg.1 hH.1] at hx1 hx2
      exact (FUNCT_1.def3 (FUNCT_2.functionOf_isFunction hg.1).2).mpr
        ⟨ALGSTR_0.mul G x1 x2, func_dom hg.1 hH.1 ▸ mul_mem hG hx1 hx2,
          (hg.2 x1 x2 hx1 hx2).symm⟩)
    (fun y hy => by
      rcases (FUNCT_1.def3 (FUNCT_2.functionOf_isFunction hg.1).2).mp hy with ⟨x, hx, rfl⟩
      rw [func_dom hg.1 hH.1] at hx
      exact (FUNCT_1.def3 (FUNCT_2.functionOf_isFunction hg.1).2).mpr
        ⟨GROUP_1.invG G x, func_dom hg.1 hH.1 ▸ inv_mem hG, (th32 hG hH hg hx).symm⟩)

theorem Image_isSubgroup {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : GROUP_1.isGroup H) {g : TarskiSet.{u}} (hg : isHomomorphism G H g) :
    GROUP_2.isSubgroup (Image hG hH hg) H :=
  GROUP_2.mkSubgroup_isSubgroup hH _ _ _ _

/-- Mizar GROUP_6:44: rng g = (Image g).carrier. -/
theorem th44 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {g : TarskiSet.{u}} (hg : isHomomorphism G H g) :
    RELAT_1.rng g = (Image hG hH hg).carrier := rfl

/-- Mizar GROUP_6:45: x ∈ Image g ↔ ∃ a ∈ G, x = g.a. -/
theorem th45 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {g x : TarskiSet.{u}} (hg : isHomomorphism G H g) :
    x ∈ (Image hG hH hg).carrier ↔ ∃ a, a ∈ G.carrier ∧ x = FUNCT_1.apply g a := by
  change x ∈ RELAT_1.rng g ↔ _
  rw [FUNCT_1.def3 (FUNCT_2.functionOf_isFunction hg.1).2, func_dom hg.1 hH.1]

/-- Mizar GROUP_6:46: Image g = gr (rng g). -/
theorem th46 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {g : TarskiSet.{u}} (hg : isHomomorphism G H g) :
    Image hG hH hg = GROUP_4.gr hH (FUNCT_2.functionOf_rng_sub hg.1) :=
  (GROUP_4.th31 hH (Image_isSubgroup hG hH hg)).symm

/-- Mizar GROUP_6:47: Image 1:(G, H) = (1).H. -/
theorem th47 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H) :
    Image hG hH (trivialHom_isHom hG hH) = GROUP_2.trivialSubgroup hH := by
  apply GROUP_2.th59 (Image_isSubgroup hG hH _) (GROUP_2.trivialSubgroup_isSubgroup hH)
  rw [GROUP_2.trivialSubgroup_carrier]
  apply eq_of_sub <;> intro x hx
  · rcases (th45 hG hH (trivialHom_isHom hG hH)).mp hx with ⟨a, ha, rfl⟩
    exact (TARSKI.def1 _ _).mpr (trivialHom_apply hG hH ha)
  · rw [(TARSKI.def1 _ x).mp hx]
    exact (th45 hG hH (trivialHom_isHom hG hH)).mpr
      ⟨GROUP_1.oneG G, one_mem hG, (trivialHom_apply hG hH (one_mem hG)).symm⟩

/-- Mizar GROUP_6:48: Image (nat_hom N) = G ./. N. -/
theorem th48 {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN) :
    Image hG (quotientGroup_isGroup hG hN hNorm) (natHom_isHom hG hN hNorm) =
      quotientGroup hG hN hNorm := by
  have hQ := quotientGroup_isGroup hG hN hNorm
  apply GROUP_2.th59 (Image_isSubgroup hG hQ _) (GROUP_2.th54 hQ)
  apply eq_of_sub <;> intro x hx
  · exact FUNCT_2.functionOf_rng_sub (natHom_isHom hG hN hNorm).1 x hx
  · rcases th13 hG hN hNorm hx with ⟨a, ha, rfl, _⟩
    exact (th45 hG hQ (natHom_isHom hG hN hNorm)).mpr ⟨a, ha, (natHom_apply hG hN hNorm ha).symm⟩

/-- Mizar GROUP_6:49: h is a homomorphism G → Image h. -/
theorem th49 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {h : TarskiSet.{u}} (hh : isHomomorphism G H h) :
    isHomomorphism G (Image hG hH hh) h := by
  have hImg := Image_isSubgroup hG hH hh
  have hf := FUNCT_2.functionOf_of (FUNCT_2.functionOf_isFunction hh.1)
    (func_dom hh.1 hH.1) (fun _ hx => hx)
  refine ⟨hf, fun a b ha hb => ?_⟩
  have hga : FUNCT_1.apply h a ∈ (Image hG hH hh).carrier :=
    (th45 hG hH hh).mpr ⟨a, ha, rfl⟩
  have hgb : FUNCT_1.apply h b ∈ (Image hG hH hh).carrier :=
    (th45 hG hH hh).mpr ⟨b, hb, rfl⟩
  rw [GROUP_2.th43 hH.1 hImg hga hgb]
  exact hh.2 a b ha hb

/-- Mizar GROUP_6:50: if G is finite then Image g is finite. -/
theorem th50 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {g : TarskiSet.{u}} (hg : isHomomorphism G H g) (hfin : FINSET_1.isFinite G.carrier) :
    FINSET_1.isFinite (Image hG hH hg).carrier := by
  change FINSET_1.isFinite (RELAT_1.rng g)
  have hdom : FINSET_1.isFinite (RELAT_1.dom g) := (func_dom hg.1 hH.1).symm ▸ hfin
  exact FINSET_1.th8 (FUNCT_2.functionOf_isFunction hg.1) hdom

/-- Mizar GROUP_6:51: if G is commutative then Image g is commutative. -/
theorem th51 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {g : TarskiSet.{u}} (hg : isHomomorphism G H g) (hcomm : GROUP_1.isCommutative G) :
    GROUP_1.isCommutative (Image hG hH hg) := by
  have hImg := Image_isSubgroup hG hH hg
  intro x y hx hy
  have hxm := elem_mem hImg.1 hx
  have hym := elem_mem hImg.1 hy
  rcases (th45 hG hH hg).mp hxm with ⟨a, ha, rfl⟩
  rcases (th45 hG hH hg).mp hym with ⟨b, hb, rfl⟩
  rw [GROUP_2.th43 hH.1 hImg hxm hym, GROUP_2.th43 hH.1 hImg hym hxm,
      ← hg.2 a b ha hb, ← hg.2 b a hb ha,
      hcomm a b (mem_elem ha) (mem_elem hb)]

/-- Mizar GROUP_6:52: card (Image g) ⊆ card G. -/
theorem th52 {G H : ALGSTR_0.MultMagma.{u}} (_hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {g : TarskiSet.{u}} (hg : isHomomorphism G H g) :
    STRUCT_0.card (Image _hG hH hg).toOneSorted ⊆ STRUCT_0.card G.toOneSorted := by
  unfold STRUCT_0.card
  change CARD_1.card (RELAT_1.rng g) ⊆ CARD_1.card G.carrier
  exact (CARD_1.th12 (RELAT_1.rng g) G.carrier).mpr
    ⟨g, FUNCT_2.functionOf_isFunction hg.1, func_dom hg.1 hH.1, fun _ hx => hx⟩

/-- Mizar GROUP_6:53: for finite G, card (Image g) ≤ card G. -/
theorem th53 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {g : TarskiSet.{u}} (hg : isHomomorphism G H g) (hfin : FINSET_1.isFinite G.carrier) :
    STRUCT_0.card (Image hG hH hg).toOneSorted ≤ᵉ STRUCT_0.card G.toOneSorted := by
  have h1 := th52 hG hH hg
  have hn1 : ORDINAL1.isNatural (STRUCT_0.card (Image hG hH hg).toOneSorted) :=
    (CARD_1.th61 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _))).mp
      (CARD_1.th38 (CARD_1.def2 _) (th50 hG hH hg hfin))
  have hn2 : ORDINAL1.isNatural (STRUCT_0.card G.toOneSorted) :=
    (CARD_1.th61 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal _))).mp
      (CARD_1.th38 (CARD_1.def2 _) hfin)
  exact (NAT_1.th39 hn1 hn2).mpr h1

/-- Mizar GROUP_6:54: if h is injective and c ∈ Image h, then h.(h".c) = c. -/
theorem th54 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {h c : TarskiSet.{u}} (hh : isHomomorphism G H h) (hinj : FUNCT_1.isOneToOne h)
    (hc : c ∈ (Image hG hH hh).carrier) :
    FUNCT_1.apply h (FUNCT_1.apply (FUNCT_1.inv h) c) = c :=
  (FUNCT_1.th35 (FUNCT_2.functionOf_isFunction hh.1) hinj hc).1

/-- Mizar GROUP_6:55: if h is injective then h" is a homomorphism Image h → G. -/
theorem th55 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {h : TarskiSet.{u}} (hh : isHomomorphism G H h) (hinj : FUNCT_1.isOneToOne h) :
    isHomomorphism (Image hG hH hh) G (FUNCT_1.inv h) := by
  have hImg := Image_isSubgroup hG hH hh
  have hfun := FUNCT_2.functionOf_isFunction hh.1
  have hinvF := FUNCT_1.inv_isFunction hfun hinj
  have hdomI : RELAT_1.dom (FUNCT_1.inv h) = (Image hG hH hh).carrier :=
    (FUNCT_1.th33 hinj).1.symm
  have hrngI : RELAT_1.rng (FUNCT_1.inv h) = G.carrier :=
    (FUNCT_1.th33 hinj).2.symm.trans (func_dom hh.1 hH.1)
  have hf := FUNCT_2.functionOf_of hinvF hdomI (by rw [hrngI])
  refine ⟨hf, fun y1 y2 hy1 hy2 => ?_⟩
  rcases (th45 hG hH hh).mp hy1 with ⟨a1, ha1, rfl⟩
  rcases (th45 hG hH hh).mp hy2 with ⟨a2, ha2, rfl⟩
  have h1 : FUNCT_1.apply (FUNCT_1.inv h) (FUNCT_1.apply h a1) = a1 :=
    (FUNCT_1.th34 hfun hinj (func_dom hh.1 hH.1 ▸ ha1)).1
  have h2 : FUNCT_1.apply (FUNCT_1.inv h) (FUNCT_1.apply h a2) = a2 :=
    (FUNCT_1.th34 hfun hinj (func_dom hh.1 hH.1 ▸ ha2)).1
  rw [GROUP_2.th43 hH.1 hImg hy1 hy2, ← hh.2 a1 a2 ha1 ha2, h1, h2]
  exact (FUNCT_1.th34 hfun hinj (func_dom hh.1 hH.1 ▸ mul_mem hG ha1 ha2)).1

/-- Mizar GROUP_6:56: h is injective ↔ Ker h = (1).G. -/
theorem th56 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {h : TarskiSet.{u}} (hh : isHomomorphism G H h) :
    FUNCT_1.isOneToOne h ↔ Ker hG hH hh = GROUP_2.trivialSubgroup hG := by
  constructor
  · intro hinj
    apply GROUP_2.th59 (Ker_isSubgroup hG hH hh) (GROUP_2.trivialSubgroup_isSubgroup hG)
    rw [GROUP_2.trivialSubgroup_carrier]
    apply eq_of_sub <;> intro x hx
    · rcases mem_sep.mp hx with ⟨hxG, hgx⟩
      have heq := (th1 hG.1 hH.1 hh.1).mp hinj x (GROUP_1.oneG G) hxG (one_mem hG)
        (hgx.trans (th31 hG hH hh).symm)
      exact (TARSKI.def1 _ _).mpr heq
    · rw [(TARSKI.def1 _ _).mp hx]
      exact mem_sep.mpr ⟨one_mem hG, th31 hG hH hh⟩
  · intro hker
    refine (th1 hG.1 hH.1 hh.1).mpr (fun a b ha hb heq => ?_)
    have hprod : ALGSTR_0.mul G a (GROUP_1.invG G b) ∈ (Ker hG hH hh).carrier := by
      refine (th41 hG hH hh (mul_mem hG ha (inv_mem hG))).mpr ?_
      rw [hh.2 a _ ha (inv_mem hG), th32 hG hH hh hb, heq,
          mul_inv hH (func_apply_mem hh.1 hH.1 hb)]
    rw [hker, GROUP_2.trivialSubgroup_carrier] at hprod
    have h1 : ALGSTR_0.mul G a (GROUP_1.invG G b) = GROUP_1.oneG G := (TARSKI.def1 _ _).mp hprod
    have h2 : ALGSTR_0.mul G (ALGSTR_0.mul G a (GROUP_1.invG G b)) b =
        ALGSTR_0.mul G (GROUP_1.oneG G) b := congrArg (fun z => ALGSTR_0.mul G z b) h1
    rw [mul_assoc hG ha (inv_mem hG) hb, inv_mul hG hb, mul_one hG ha, one_mul hG hb] at h2
    exact h2

/-- Mizar GROUP_6:57: h is onto ↔ Image h = H. -/
theorem th57 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {h : TarskiSet.{u}} (hh : isHomomorphism G H h) :
    FUNCT_2.isOnto h H.carrier ↔ Image hG hH hh = H := by
  constructor
  · intro honto
    exact GROUP_2.th59 (Image_isSubgroup hG hH hh) (GROUP_2.th54 hH) honto
  · intro heq
    exact congrArg (fun M => M.carrier) heq

/-- Mizar GROUP_6:58: onto characterization for functions between nonempty sets. -/
theorem th58 {G H h : TarskiSet.{u}} (_hG : G ≠ ∅) (hH : H ≠ ∅)
    (hh : FUNCT_2.isFunctionOf h G H) (honto : FUNCT_2.isOnto h H)
    {c : TarskiSet.{u}} (hc : c ∈ H) :
    ∃ a, a ∈ G ∧ FUNCT_1.apply h a = c := by
  rw [← honto] at hc
  rcases (FUNCT_1.def3 (FUNCT_2.functionOf_isFunction hh).2).mp hc with ⟨a, ha, heq⟩
  exact ⟨a, func_dom hh hH ▸ ha, heq.symm⟩

/-- Mizar GROUP_6:59: nat_hom N is onto G ./. N. -/
theorem th59 {G N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hNorm : GROUP_3.isNormal hG N hN) :
    FUNCT_2.isOnto (natHom G N) (quotientGroup hG hN hNorm).carrier :=
  (th57 hG (quotientGroup_isGroup hG hN hNorm) (natHom_isHom hG hN hNorm)).mpr
    (th48 hG hN hNorm)

/-! ## Bijective Homomorphisms and Group Isomorphisms (Th60-Th81, Def11) -/

/-- Mizar GROUP_6:60: h is bijective ↔ rng h = H ∧ h is one-to-one. -/
theorem th60 {G H h : TarskiSet.{u}} (_hh : FUNCT_2.isFunctionOf h G H) :
    FUNCT_2.isBijective h H ↔ RELAT_1.rng h = H ∧ FUNCT_1.isOneToOne h :=
  ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩

/-- Mizar GROUP_6:61: bijective h : G → H (for H ≠ ∅) has dom h = G and rng h = H. -/
theorem th61 {G H h : TarskiSet.{u}} (hH : H ≠ ∅) (hh : FUNCT_2.isFunctionOf h G H)
    (hbij : FUNCT_2.isBijective h H) :
    RELAT_1.dom h = G ∧ RELAT_1.rng h = H :=
  ⟨func_dom hh hH, hbij.2⟩

/-- Mizar GROUP_6:62: inverse of a bijective homomorphism h : G → H is a homomorphism H → G. -/
theorem th62 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {h : TarskiSet.{u}} (hh : isHomomorphism G H h) (hbij : FUNCT_2.isBijective h H.carrier) :
    isHomomorphism H G (FUNCT_1.inv h) := by
  have h55 := th55 hG hH hh hbij.1
  have heq : Image hG hH hh = H := (th57 hG hH hh).mp hbij.2
  rwa [heq] at h55

/-- Mizar GROUP_6:63: inverse of a bijective function h : G → H is bijective H → G. -/
theorem th63 {G H h : TarskiSet.{u}} (hH : H ≠ ∅) (hh : FUNCT_2.isFunctionOf h G H)
    (hbij : FUNCT_2.isBijective h H) :
    FUNCT_2.isBijective (FUNCT_1.inv h) G := by
  refine ⟨inv_isOneToOne (FUNCT_2.functionOf_isFunction hh) hbij.1, ?_⟩
  exact (FUNCT_1.th33 hbij.1).2.symm.trans (func_dom hh hH)

/-- Mizar GROUP_6:64: composition of bijective functions is bijective. -/
theorem th64 {G H I h h1 : TarskiSet.{u}} (hH : H ≠ ∅) (hI : I ≠ ∅)
    (hh : FUNCT_2.isFunctionOf h G H) (hh1 : FUNCT_2.isFunctionOf h1 H I)
    (hb : FUNCT_2.isBijective h H) (hb1 : FUNCT_2.isBijective h1 I) :
    FUNCT_2.isBijective (RELAT_1.comp h h1) I := by
  have hf := FUNCT_2.functionOf_isFunction hh
  have hf1 := FUNCT_2.functionOf_isFunction hh1
  have hcomp := isFunctionOf_comp hh hh1 hH hI
  refine ⟨comp_isOneToOne hf hf1 hb.1 hb1.1, ?_⟩
  apply eq_of_sub
  · exact FUNCT_2.functionOf_rng_sub hcomp
  · intro z hz
    rcases th58 hH hI hh1 hb1.2 hz with ⟨y, hy, rfl⟩
    rcases (FUNCT_1.def3 hf.2).mp (hb.2.symm ▸ hy) with ⟨x, hx, rfl⟩
    have hxdom : x ∈ RELAT_1.dom (RELAT_1.comp h h1) := by
      rw [func_dom hcomp hI, ← func_dom hh hH]; exact hx
    exact (FUNCT_1.def3 (FUNCT_2.functionOf_isFunction hcomp).2).mpr
      ⟨x, hxdom, (FUNCT_1.th13 hf.2 hf1.2 hx).symm⟩

/-- Mizar GROUP_6:65: nat_hom (1).G is bijective. -/
theorem th65 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    FUNCT_2.isBijective (natHom G (GROUP_2.trivialSubgroup hG))
      (quotientGroup hG (GROUP_2.trivialSubgroup_isSubgroup hG) (reg_trivial_normal hG)).carrier := by
  have hT := GROUP_2.trivialSubgroup_isSubgroup hG
  have hTN := reg_trivial_normal hG
  have hQ := quotientGroup_isGroup hG hT hTN
  have hnat := natHom_isHom hG hT hTN
  exact ⟨(th56 hG hQ hnat).mpr (th43 hG hT hTN), th59 hG hT hTN⟩

/-- Mizar GROUP_6:def 11: G and H are isomorphic (G, H are_isomorphic). -/
def areIsomorphic (G H : ALGSTR_0.MultMagma.{u}) : Prop :=
  ∃ h, isHomomorphism G H h ∧ FUNCT_2.isBijective h H.carrier

/-- Mizar GROUP_6:66: isomorphism is symmetric. -/
theorem th66 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    (hiso : areIsomorphic G H) : areIsomorphic H G := by
  rcases hiso with ⟨h, hh, hbij⟩
  exact ⟨FUNCT_1.inv h, th62 hG hH hh hbij, th63 hH.1 hh.1 hbij⟩

/-- Mizar GROUP_6:67: isomorphism is transitive. -/
theorem th67 {G H I : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    (hI : GROUP_1.isGroup I) (h1 : areIsomorphic G H) (h2 : areIsomorphic H I) :
    areIsomorphic G I := by
  rcases h1 with ⟨f, hf, hbf⟩
  rcases h2 with ⟨g, hg, hbg⟩
  exact ⟨RELAT_1.comp f g, th39 hG hH hI hf hg, th64 hH.1 hI.1 hf.1 hg.1 hbf hbg⟩

/-- Mizar GROUP_6:68: if h : G → H is injective, then G ≅ Image h. -/
theorem th68 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {h : TarskiSet.{u}} (hh : isHomomorphism G H h) (hinj : FUNCT_1.isOneToOne h) :
    areIsomorphic G (Image hG hH hh) :=
  ⟨h, th49 hG hH hh, hinj, rfl⟩

/-- Mizar GROUP_6:69: any two trivial groups are isomorphic. -/
theorem th69 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    (htG : STRUCT_0.isTrivial G.toOneSorted) (htH : STRUCT_0.isTrivial H.toOneSorted) :
    areIsomorphic G H := by
  have htr := trivialHom_isHom hG hH
  have hker : Ker hG hH htr = GROUP_2.trivialSubgroup hG :=
    (th42 hG hH).trans (th12 hG htG).symm
  have himg : Image hG hH htr = H :=
    (th47 hG hH).trans (th12 hH htH)
  exact ⟨trivialHom G H, htr, (th56 hG hH htr).mpr hker, (th57 hG hH htr).mpr himg⟩

/-- Mizar GROUP_6:70: (1).G ≅ (1).H. -/
theorem th70 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H) :
    areIsomorphic (GROUP_2.trivialSubgroup hG) (GROUP_2.trivialSubgroup hH) :=
  th69 (sub_isGroup hG (GROUP_2.trivialSubgroup_isSubgroup hG))
    (sub_isGroup hH (GROUP_2.trivialSubgroup_isSubgroup hH)) (th10 hG) (th10 hH)

/-- Mizar GROUP_6:71: G ≅ G ./. (1).G. -/
theorem th71 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    areIsomorphic G
      (quotientGroup hG (GROUP_2.trivialSubgroup_isSubgroup hG) (reg_trivial_normal hG)) :=
  ⟨natHom G (GROUP_2.trivialSubgroup hG),
    natHom_isHom hG (GROUP_2.trivialSubgroup_isSubgroup hG) (reg_trivial_normal hG),
    th65 hG⟩

/-- Mizar GROUP_6:72: G ./. (Omega).G is trivial. -/
theorem th72 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    STRUCT_0.isTrivial
      (quotientGroup hG (GROUP_2.th54 hG) (reg_omega_normal hG)).toOneSorted := by
  intro x y hx hy
  rcases th13 hG (GROUP_2.th54 hG) (reg_omega_normal hG) hx with ⟨a, ha, rfl, _⟩
  rcases th13 hG (GROUP_2.th54 hG) (reg_omega_normal hG) hy with ⟨b, hb, rfl, _⟩
  have h1 := (GROUP_2.th113 hG (GROUP_2.th54 hG) ha).mp ha
  have h2 := (GROUP_2.th113 hG (GROUP_2.th54 hG) hb).mp hb
  exact h1.trans h2.symm

/-- Mizar GROUP_6:73: isomorphic groups have equal cardinality. -/
theorem th73 {G H : ALGSTR_0.MultMagma.{u}} (_hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    (hiso : areIsomorphic G H) :
    STRUCT_0.card G.toOneSorted = STRUCT_0.card H.toOneSorted := by
  rcases hiso with ⟨h, hh, hbij⟩
  unfold STRUCT_0.card
  exact (CARD_1.th5 G.carrier H.carrier).mp
    ((WELLORD2.are_equipotent_fun G.carrier H.carrier).mpr
      ⟨h, FUNCT_2.functionOf_isFunction hh.1, hbij.1, func_dom hh.1 hH.1, hbij.2⟩)

/-- Mizar GROUP_6:74: if G ≅ H and G is finite, then H is finite. -/
theorem th74 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    (hiso : areIsomorphic G H) (hfin : FINSET_1.isFinite G.carrier) :
    FINSET_1.isFinite H.carrier := by
  rcases hiso with ⟨h, hh, hbij⟩
  have hImg := th50 hG hH hh hfin
  rwa [(th57 hG hH hh).mp hbij.2] at hImg

/-- Mizar GROUP_6:75: if G ≅ H and G is finite, then card G = card H. -/
theorem th75 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    (hiso : areIsomorphic G H) (_hfin : FINSET_1.isFinite G.carrier) :
    STRUCT_0.card G.toOneSorted = STRUCT_0.card H.toOneSorted :=
  th73 hG hH hiso

/-- Mizar GROUP_6:76: if G is trivial and G ≅ H, then H is trivial. -/
theorem th76 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    (htG : STRUCT_0.isTrivial G.toOneSorted) (hiso : areIsomorphic G H) :
    STRUCT_0.isTrivial H.toOneSorted := by
  have h1 := (th11 hG).1 htG
  exact (th11 hH).2 (th74 hG hH hiso h1.2) ((th73 hG hH hiso).symm.trans h1.1)

/-- Mizar GROUP_6:77: if G ≅ H and G is commutative, then H is commutative. -/
theorem th77 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    (hiso : areIsomorphic G H) (hcomm : GROUP_1.isCommutative G) :
    GROUP_1.isCommutative H := by
  rcases hiso with ⟨h, hh, hbij⟩
  have hc := th51 hG hH hh hcomm
  rwa [(th57 hG hH hh).mp hbij.2] at hc

/-- Key lemma (Lm3 in GROUP_6): the induced isomorphism h : G ./. Ker g → Image g
    with g = h * nat_hom (Ker g). -/
theorem lm3 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {g : TarskiSet.{u}} (hg : isHomomorphism G H g) :
    ∃ h, isHomomorphism
      (quotientGroup hG (Ker_isSubgroup hG hH hg) (Ker_isNormal hG hH hg))
      (Image hG hH hg) h ∧
      FUNCT_2.isBijective h (Image hG hH hg).carrier ∧
      g = RELAT_1.comp (natHom G (Ker hG hH hg)) h := by
  let K := Ker hG hH hg
  have hK := Ker_isSubgroup hG hH hg
  have hKN := Ker_isNormal hG hH hg
  let Q := quotientGroup hG hK hKN
  have hQ := quotientGroup_isGroup hG hK hKN
  let I := Image hG hH hg
  have hI_sub := Image_isSubgroup hG hH hg
  have hI := sub_isGroup hH hI_sub
  let h := sep (ZFMISC_1.product Q.carrier I.carrier)
    (fun p => ∃ a, a ∈ G.carrier ∧
      p = TARSKI.pair (GROUP_2.lCoset G a K) (FUNCT_1.apply g a))
  have hwd : ∀ a b, a ∈ G.carrier → b ∈ G.carrier →
      GROUP_2.lCoset G a K = GROUP_2.lCoset G b K → FUNCT_1.apply g a = FUNCT_1.apply g b := by
    intro a b ha hb hcos
    have hmem : ALGSTR_0.mul G (GROUP_1.invG G b) a ∈ K.carrier :=
      (GROUP_2.th114 hG hK ha hb).mp hcos
    have h1 := (th41 hG hH hg (mul_mem hG (inv_mem hG) ha)).mp hmem
    rw [hg.2 _ a (inv_mem hG) ha, th32 hG hH hg hb] at h1
    have hga := func_apply_mem hg.1 hH.1 ha
    have hgb := func_apply_mem hg.1 hH.1 hb
    have h2 : ALGSTR_0.mul H (FUNCT_1.apply g b)
          (ALGSTR_0.mul H (GROUP_1.invG H (FUNCT_1.apply g b)) (FUNCT_1.apply g a)) =
        ALGSTR_0.mul H (FUNCT_1.apply g b) (GROUP_1.oneG H) :=
      congrArg (fun z => ALGSTR_0.mul H (FUNCT_1.apply g b) z) h1
    rw [← mul_assoc hH hgb (inv_mem hH) hga, mul_inv hH hgb, one_mul hH hga, mul_one hH hgb] at h2
    exact h2
  have hrel : RELAT_1.isRelation h := by
    intro p hp
    rcases (mem_sep.mp hp).2 with ⟨a, _, rfl⟩
    exact ⟨GROUP_2.lCoset G a K, FUNCT_1.apply g a, rfl⟩
  have hfunL : FUNCT_1.isFunctionLike h := by
    intro x y1 y2 h1 h2
    rcases (mem_sep.mp h1).2 with ⟨a1, ha1, hp1⟩
    rcases (mem_sep.mp h2).2 with ⟨a2, ha2, hp2⟩
    rcases XTUPLE_0.th1 hp1 with ⟨hx1, rfl⟩
    rcases XTUPLE_0.th1 hp2 with ⟨hx2, rfl⟩
    exact hwd a1 a2 ha1 ha2 (hx1.symm.trans hx2)
  have hdom : RELAT_1.dom h = Q.carrier := by
    apply eq_of_sub <;> intro x hx
    · rcases (RELAT_1.dom_iff h x).mp hx with ⟨y, hy⟩
      exact (ZFMISC_1.th87.mp (mem_sep.mp hy).1).1
    · rcases th13 hG hK hKN hx with ⟨a, ha, rfl, _⟩
      exact (RELAT_1.dom_iff h _).mpr ⟨FUNCT_1.apply g a,
        mem_sep.mpr ⟨ZFMISC_1.th87.mpr ⟨(th14 hG hK hKN ha).1,
          (th45 hG hH hg).mpr ⟨a, ha, rfl⟩⟩, a, ha, rfl⟩⟩
  have hrng_eq : RELAT_1.rng h = I.carrier := by
    apply eq_of_sub <;> intro y hy
    · rcases (RELAT_1.rng_iff h y).mp hy with ⟨x, hx⟩
      exact (ZFMISC_1.th87.mp (mem_sep.mp hx).1).2
    · rcases (th45 hG hH hg).mp hy with ⟨a, ha, rfl⟩
      exact (RELAT_1.rng_iff h _).mpr ⟨GROUP_2.lCoset G a K,
        mem_sep.mpr ⟨ZFMISC_1.th87.mpr ⟨(th14 hG hK hKN ha).1,
          (th45 hG hH hg).mpr ⟨a, ha, rfl⟩⟩, a, ha, rfl⟩⟩
  have hf := FUNCT_2.functionOf_of ⟨hrel, hfunL⟩ hdom (by rw [hrng_eq])
  have happ : ∀ a, a ∈ G.carrier → FUNCT_1.apply h (GROUP_2.lCoset G a K) = FUNCT_1.apply g a :=
    fun a ha => ((FUNCT_1.th1 hfunL).mp
      (mem_sep.mpr ⟨ZFMISC_1.th87.mpr ⟨(th14 hG hK hKN ha).1,
        (th45 hG hH hg).mpr ⟨a, ha, rfl⟩⟩, a, ha, rfl⟩)).2.symm
  have hhom : isHomomorphism Q I h := by
    refine ⟨hf, fun S1 S2 hS1 hS2 => ?_⟩
    rcases th13 hG hK hKN hS1 with ⟨a, ha, rfl, _⟩
    rcases th13 hG hK hKN hS2 with ⟨b, hb, rfl, _⟩
    rw [th20 hG hK hKN hS1 hS2, coset_mul_eq hG hK hKN ha hb,
        happ _ (mul_mem hG ha hb), happ a ha, happ b hb,
        GROUP_2.th43 hH.1 hI_sub ((th45 hG hH hg).mpr ⟨a, ha, rfl⟩) ((th45 hG hH hg).mpr ⟨b, hb, rfl⟩),
        hg.2 a b ha hb]
  have hinj : FUNCT_1.isOneToOne h := by
    refine (th1 hQ.1 hI.1 hf).mpr (fun S1 S2 hS1 hS2 heq => ?_)
    rcases th13 hG hK hKN hS1 with ⟨a, ha, rfl, _⟩
    rcases th13 hG hK hKN hS2 with ⟨b, hb, rfl, _⟩
    rw [happ a ha, happ b hb] at heq
    have hmem : ALGSTR_0.mul G (GROUP_1.invG G b) a ∈ K.carrier := by
      refine (th41 hG hH hg (mul_mem hG (inv_mem hG) ha)).mpr ?_
      rw [hg.2 _ a (inv_mem hG) ha, th32 hG hH hg hb, heq,
          inv_mul hH (func_apply_mem hg.1 hH.1 hb)]
    exact (GROUP_2.th114 hG hK ha hb).mpr hmem
  have hfact : g = RELAT_1.comp (natHom G K) h := by
    have hnat := natHom_isHom hG hK hKN
    have hc := th39 hG hQ hI hnat hhom
    refine FUNCT_1.th2 (FUNCT_2.functionOf_isFunction hg.1)
      (FUNCT_2.functionOf_isFunction hc.1)
      ((func_dom hg.1 hH.1).trans (func_dom hc.1 hI.1).symm) (fun a ha => ?_)
    rw [func_dom hg.1 hH.1] at ha
    rw [FUNCT_1.th13 (FUNCT_2.functionOf_isFunction hnat.1).2 hfunL ((func_dom hnat.1 hQ.1) ▸ ha),
        natHom_apply hG hK hKN ha, happ a ha]
  exact ⟨h, hhom, ⟨hinj, hrng_eq⟩, hfact⟩

/-- Mizar GROUP_6:78: G ./. Ker g ≅ Image g. -/
theorem th78 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {g : TarskiSet.{u}} (hg : isHomomorphism G H g) :
    areIsomorphic
      (quotientGroup hG (Ker_isSubgroup hG hH hg) (Ker_isNormal hG hH hg))
      (Image hG hH hg) := by
  rcases lm3 hG hH hg with ⟨h, hh, hbij, _⟩
  exact ⟨h, hh, hbij⟩

/-- Mizar GROUP_6:79 (First Isomorphism Theorem):
    there is a bijective homomorphism h : G ./. Ker g → Image g with g = h * nat_hom (Ker g). -/
theorem th79 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : GROUP_1.isGroup H)
    {g : TarskiSet.{u}} (hg : isHomomorphism G H g) :
    ∃ h, isHomomorphism
      (quotientGroup hG (Ker_isSubgroup hG hH hg) (Ker_isNormal hG hH hg))
      (Image hG hH hg) h ∧
      FUNCT_2.isBijective h (Image hG hH hg).carrier ∧
      g = RELAT_1.comp (natHom G (Ker hG hH hg)) h :=
  lm3 hG hH hg

/-- Mizar GROUP_6:80 (Third Isomorphism Theorem):
    if N, M ◁ G and M ≤ N, then (G ./. M) ./. (N ./. M) ≅ G ./. N. -/
theorem th80 {G N M : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hN : GROUP_2.isSubgroup N G) (hM : GROUP_2.isSubgroup M G)
    (hNormN : GROUP_3.isNormal hG N hN) (hNormM : GROUP_3.isNormal hG M hM)
    (hMN : GROUP_2.isSubgroup M N) :
    areIsomorphic
      (quotientGroup (quotientGroup_isGroup hG hM hNormM)
        (th28 hG hN hM hNormM hMN) (th29 hG hN hM hNormN hNormM hMN))
      (quotientGroup hG hN hNormN) := by
  let QM := quotientGroup hG hM hNormM
  have hQM := quotientGroup_isGroup hG hM hNormM
  let QN := quotientGroup hG hN hNormN
  have hQN := quotientGroup_isGroup hG hN hNormN
  let J := quotientGroup (sub_isGroup hG hN) hMN (th8 hG hN hM hNormM hMN)
  have hJ_sub := th28 hG hN hM hNormM hMN
  have hJ_norm := th29 hG hN hM hNormN hNormM hMN
  let f := sep (ZFMISC_1.product QM.carrier QN.carrier)
    (fun p => ∃ a, a ∈ G.carrier ∧
      p = TARSKI.pair (GROUP_2.lCoset G a M) (GROUP_2.lCoset G a N))
  have hwd : ∀ a b, a ∈ G.carrier → b ∈ G.carrier →
      GROUP_2.lCoset G a M = GROUP_2.lCoset G b M →
      GROUP_2.lCoset G a N = GROUP_2.lCoset G b N := by
    intro a b ha hb hcos
    have hm : ALGSTR_0.mul G (GROUP_1.invG G b) a ∈ M.carrier :=
      (GROUP_2.th114 hG hM ha hb).mp hcos
    exact (GROUP_2.th114 hG hN ha hb).mpr (hMN.2.2.1 _ hm)
  have hrel : RELAT_1.isRelation f := by
    intro p hp
    rcases (mem_sep.mp hp).2 with ⟨a, _, rfl⟩
    exact ⟨GROUP_2.lCoset G a M, GROUP_2.lCoset G a N, rfl⟩
  have hfunL : FUNCT_1.isFunctionLike f := by
    intro x y1 y2 h1 h2
    rcases (mem_sep.mp h1).2 with ⟨a1, ha1, hp1⟩
    rcases (mem_sep.mp h2).2 with ⟨a2, ha2, hp2⟩
    rcases XTUPLE_0.th1 hp1 with ⟨hx1, rfl⟩
    rcases XTUPLE_0.th1 hp2 with ⟨hx2, rfl⟩
    exact hwd a1 a2 ha1 ha2 (hx1.symm.trans hx2)
  have hdom : RELAT_1.dom f = QM.carrier := by
    apply eq_of_sub <;> intro x hx
    · rcases (RELAT_1.dom_iff f x).mp hx with ⟨y, hy⟩
      exact (ZFMISC_1.th87.mp (mem_sep.mp hy).1).1
    · rcases th13 hG hM hNormM hx with ⟨a, ha, rfl, _⟩
      exact (RELAT_1.dom_iff f _).mpr ⟨GROUP_2.lCoset G a N,
        mem_sep.mpr ⟨ZFMISC_1.th87.mpr ⟨(th14 hG hM hNormM ha).1,
          (th14 hG hN hNormN ha).1⟩, a, ha, rfl⟩⟩
  have hrng : RELAT_1.rng f = QN.carrier := by
    apply eq_of_sub <;> intro y hy
    · rcases (RELAT_1.rng_iff f y).mp hy with ⟨x, hx⟩
      exact (ZFMISC_1.th87.mp (mem_sep.mp hx).1).2
    · rcases th13 hG hN hNormN hy with ⟨a, ha, rfl, _⟩
      exact (RELAT_1.rng_iff f _).mpr ⟨GROUP_2.lCoset G a M,
        mem_sep.mpr ⟨ZFMISC_1.th87.mpr ⟨(th14 hG hM hNormM ha).1,
          (th14 hG hN hNormN ha).1⟩, a, ha, rfl⟩⟩
  have hf := FUNCT_2.functionOf_of ⟨hrel, hfunL⟩ hdom (by rw [hrng])
  have happ : ∀ a, a ∈ G.carrier →
      FUNCT_1.apply f (GROUP_2.lCoset G a M) = GROUP_2.lCoset G a N := fun a ha =>
    ((FUNCT_1.th1 hfunL).mp
      (mem_sep.mpr ⟨ZFMISC_1.th87.mpr ⟨(th14 hG hM hNormM ha).1,
        (th14 hG hN hNormN ha).1⟩, a, ha, rfl⟩)).2.symm
  have hhom : isHomomorphism QM QN f := by
    refine ⟨hf, fun S1 S2 hS1 hS2 => ?_⟩
    rcases th13 hG hM hNormM hS1 with ⟨a, ha, rfl, _⟩
    rcases th13 hG hM hNormM hS2 with ⟨b, hb, rfl, _⟩
    rw [th20 hG hM hNormM hS1 hS2, coset_mul_eq hG hM hNormM ha hb,
        happ _ (mul_mem hG ha hb), happ a ha, happ b hb,
        th20 hG hN hNormN (th14 hG hN hNormN ha).1 (th14 hG hN hNormN hb).1,
        coset_mul_eq hG hN hNormN ha hb]
  have hker : Ker hQM hQN hhom = J := by
    apply GROUP_2.th59 (Ker_isSubgroup hQM hQN hhom) hJ_sub
    apply eq_of_sub <;> intro S hS
    · rcases mem_sep.mp hS with ⟨hSM, heq⟩
      rcases th13 hG hM hNormM hSM with ⟨a, ha, rfl, _⟩
      rw [happ a ha, th24 hG hN hNormN] at heq
      have haN : a ∈ N.carrier := (GROUP_2.th113 hG hN ha).mpr heq
      rw [← (th2 hG hN hMN haN).1]
      exact (th14 (sub_isGroup hG hN) hMN (th8 hG hN hM hNormM hMN) haN).1
    · rcases th13 (sub_isGroup hG hN) hMN (th8 hG hN hM hNormM hMN) hS with ⟨a, haN, rfl, _⟩
      have haG := hN.2.2.1 a haN
      rw [(th2 hG hN hMN haN).1]
      refine mem_sep.mpr ⟨(th14 hG hM hNormM haG).1, ?_⟩
      rw [happ a haG, th24 hG hN hNormN]
      exact (GROUP_2.th113 hG hN haG).mp haN
  have himg : Image hQM hQN hhom = QN := (th57 hQM hQN hhom).mp hrng
  have hiso := th78 hQM hQN hhom
  rw [himg] at hiso
  have hQeq : quotientGroup hQM (Ker_isSubgroup hQM hQN hhom) (Ker_isNormal hQM hQN hhom) =
      quotientGroup hQM hJ_sub hJ_norm := by
    congr 1
  exact hQeq ▸ hiso

/-- Mizar GROUP_6:81 (Second Isomorphism Theorem):
    if N ◁ G, then (B ∨ N) ./. N ≅ B ./. (B ∩ N). -/
theorem th81 {G B N : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hB : GROUP_2.isSubgroup B G) (hN : GROUP_2.isSubgroup N G)
    (hNorm : GROUP_3.isNormal hG N hN) :
    ∃ (hNJ : GROUP_2.isSubgroup N (GROUP_4.subJoin hG hB hN))
      (hBN : GROUP_2.isSubgroup (GROUP_2.subMeet hG hB hN) B)
      (hBNnorm : GROUP_3.isNormal (sub_isGroup hG hB) (GROUP_2.subMeet hG hB hN) hBN),
      areIsomorphic
        (quotientGroup (sub_isGroup hG (GROUP_4.subJoin_isSubgroup hG hB hN)) hNJ
          (th8 hG (GROUP_4.subJoin_isSubgroup hG hB hN) hN hNorm hNJ))
        (quotientGroup (sub_isGroup hG hB) hBN hBNnorm) := by
  let J := GROUP_4.subJoin hG hB hN
  have hJ := GROUP_4.subJoin_isSubgroup hG hB hN
  have hJG := sub_isGroup hG hJ
  have hBG := sub_isGroup hG hB
  have hNJ : GROUP_2.isSubgroup N J :=
    GROUP_2.th57 hN hJ (fun x hx => GROUP_4.gr_contains hG _ x ((XBOOLE_0.def3 _ _ x).mpr (Or.inr hx)))
  have hBJ : GROUP_2.isSubgroup B J :=
    GROUP_2.th57 hB hJ (fun x hx => GROUP_4.gr_contains hG _ x ((XBOOLE_0.def3 _ _ x).mpr (Or.inl hx)))
  rcases th9 hG hB hN hNorm with ⟨hBN, _, hBNnorm, _⟩
  refine ⟨hNJ, hBN, hBNnorm, ?_⟩
  have hNormNJ := th8 hG hJ hN hNorm hNJ
  let QJ := quotientGroup hJG hNJ hNormNJ
  have hQJ := quotientGroup_isGroup hJG hNJ hNormNJ
  have hcomm_prod : GROUP_2.setMul G B.carrier N.carrier = GROUP_2.setMul G N.carrier B.carrier := by
    apply eq_of_sub <;> intro x hx
    · rcases (GROUP_2.th8 hG.1).mp hx with ⟨b, n, hbG, hnG, rfl, hbB, hnN⟩
      have h1 : ALGSTR_0.mul G b n ∈ GROUP_2.rCoset G N b :=
        (GROUP_3.th117 hG hN).mp hNorm b hbG ▸ (GROUP_2.th103 hG.1 hbG).mpr ⟨n, hnG, rfl, hnN⟩
      rcases (GROUP_2.th104 hG.1 hbG).mp h1 with ⟨n', hn'G, heq, hn'N⟩
      exact (GROUP_2.th8 hG.1).mpr ⟨n', b, hn'G, hbG, heq, hn'N, hbB⟩
    · rcases (GROUP_2.th8 hG.1).mp hx with ⟨n, b, hnG, hbG, rfl, hnN, hbB⟩
      have h1 : ALGSTR_0.mul G n b ∈ GROUP_2.lCoset G b N :=
        ((GROUP_3.th117 hG hN).mp hNorm b hbG).symm ▸ (GROUP_2.th104 hG.1 hbG).mpr ⟨n, hnG, rfl, hnN⟩
      rcases (GROUP_2.th103 hG.1 hbG).mp h1 with ⟨n', hn'G, heq, hn'N⟩
      exact (GROUP_2.th8 hG.1).mpr ⟨b, n', hbG, hn'G, heq, hbB, hn'N⟩
  have hJcarr : J.carrier = GROUP_2.setMul G B.carrier N.carrier :=
    GROUP_4.th51 hG hB hN hcomm_prod
  let f := sep (ZFMISC_1.product B.carrier QJ.carrier)
    (fun p => ∃ b, b ∈ B.carrier ∧ p = TARSKI.pair b (GROUP_2.lCoset J b N))
  have hrel : RELAT_1.isRelation f := by
    intro p hp
    rcases (mem_sep.mp hp).2 with ⟨b, _, rfl⟩
    exact ⟨b, GROUP_2.lCoset J b N, rfl⟩
  have hfunL : FUNCT_1.isFunctionLike f := by
    intro x y1 y2 h1 h2
    rcases (mem_sep.mp h1).2 with ⟨b1, _, hp1⟩
    rcases (mem_sep.mp h2).2 with ⟨b2, _, hp2⟩
    rcases XTUPLE_0.th1 hp1 with ⟨rfl, rfl⟩
    rcases XTUPLE_0.th1 hp2 with ⟨rfl, rfl⟩
    rfl
  have hdom : RELAT_1.dom f = B.carrier := by
    apply eq_of_sub <;> intro x hx
    · rcases (RELAT_1.dom_iff f x).mp hx with ⟨y, hy⟩
      exact (ZFMISC_1.th87.mp (mem_sep.mp hy).1).1
    · exact (RELAT_1.dom_iff f x).mpr ⟨GROUP_2.lCoset J x N,
        mem_sep.mpr ⟨ZFMISC_1.th87.mpr ⟨hx,
          (th14 hJG hNJ hNormNJ (hBJ.2.2.1 x hx)).1⟩, x, hx, rfl⟩⟩
  have hrng : RELAT_1.rng f = QJ.carrier := by
    apply eq_of_sub <;> intro y hy
    · rcases (RELAT_1.rng_iff f y).mp hy with ⟨x, hx⟩
      exact (ZFMISC_1.th87.mp (mem_sep.mp hx).1).2
    · rcases th13 hJG hNJ hNormNJ hy with ⟨a, haJ, rfl, _⟩
      rw [hJcarr] at haJ
      rcases (GROUP_2.th8 hG.1).mp haJ with ⟨b, n, hbG, hnG, rfl, hbB, hnN⟩
      have hcos_eq : GROUP_2.lCoset J (ALGSTR_0.mul G b n) N = GROUP_2.lCoset J b N := by
        rw [(th2 hG hJ hNJ (hJcarr ▸ (GROUP_2.th8 hG.1).mpr ⟨b, n, hbG, hnG, rfl, hbB, hnN⟩)).1,
            (th2 hG hJ hNJ (hBJ.2.2.1 b hbB)).1]
        have hmem : ALGSTR_0.mul G (GROUP_1.invG G b) (ALGSTR_0.mul G b n) ∈ N.carrier := by
          rw [← mul_assoc hG (inv_mem hG) hbG hnG, inv_mul hG hbG, one_mul hG hnG]
          exact hnN
        exact (GROUP_2.th114 hG hN (mul_mem hG hbG hnG) hbG).mpr hmem
      rw [hcos_eq]
      exact (RELAT_1.rng_iff f _).mpr ⟨b,
        mem_sep.mpr ⟨ZFMISC_1.th87.mpr ⟨hbB,
          (th14 hJG hNJ hNormNJ (hBJ.2.2.1 b hbB)).1⟩, b, hbB, rfl⟩⟩
  have hf := FUNCT_2.functionOf_of ⟨hrel, hfunL⟩ hdom (by rw [hrng])
  have happ : ∀ b, b ∈ B.carrier → FUNCT_1.apply f b = GROUP_2.lCoset J b N := fun b hb =>
    ((FUNCT_1.th1 hfunL).mp
      (mem_sep.mpr ⟨ZFMISC_1.th87.mpr ⟨hb,
        (th14 hJG hNJ hNormNJ (hBJ.2.2.1 b hb)).1⟩, b, hb, rfl⟩)).2.symm
  have hhom : isHomomorphism B QJ f := by
    refine ⟨hf, fun b1 b2 hb1 hb2 => ?_⟩
    have hb1J := hBJ.2.2.1 b1 hb1
    have hb2J := hBJ.2.2.1 b2 hb2
    rw [GROUP_2.th43 hG.1 hB hb1 hb2, happ _ (GROUP_2.th50 hG.1 hB hb1 hb2), happ b1 hb1, happ b2 hb2,
        th20 hJG hNJ hNormNJ (th14 hJG hNJ hNormNJ hb1J).1 (th14 hJG hNJ hNormNJ hb2J).1,
        coset_mul_eq hJG hNJ hNormNJ hb1J hb2J,
        GROUP_2.th43 hG.1 hJ hb1J hb2J]
  have hker : Ker hBG hQJ hhom = GROUP_2.subMeet hG hB hN := by
    apply GROUP_2.th59 (Ker_isSubgroup hBG hQJ hhom) hBN
    rw [GROUP_2.subMeet_carrier]
    apply eq_of_sub <;> intro b hb
    · rcases mem_sep.mp hb with ⟨hbB, heq⟩
      rw [happ b hbB, th24 hJG hNJ hNormNJ] at heq
      have hbN : b ∈ N.carrier := (GROUP_2.th113 hJG hNJ (hBJ.2.2.1 b hbB)).mpr heq
      exact (XBOOLE_0.def4 _ _ b).mpr ⟨hbB, hbN⟩
    · rcases (XBOOLE_0.def4 _ _ b).mp hb with ⟨hbB, hbN⟩
      refine mem_sep.mpr ⟨hbB, ?_⟩
      rw [happ b hbB, th24 hJG hNJ hNormNJ]
      exact (GROUP_2.th113 hJG hNJ (hBJ.2.2.1 b hbB)).mp hbN
  have himg : Image hBG hQJ hhom = QJ := (th57 hBG hQJ hhom).mp hrng
  have hiso := th78 hBG hQJ hhom
  rw [himg] at hiso
  have hQeq : quotientGroup hBG (Ker_isSubgroup hBG hQJ hhom) (Ker_isNormal hBG hQJ hhom) =
      quotientGroup hBG hBN hBNnorm := by
    congr 1
  rw [hQeq] at hiso
  exact th66 (quotientGroup_isGroup hBG hBN hBNnorm) hQJ hiso

end GROUP_6
