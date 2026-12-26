module

public import MizarCCL.GROUP_2
public import MizarCCL.GROUP_1
public import MizarCCL.ALGSTR_0
public import MizarCCL.YELLOW_9
public import MizarCCL.YELLOW_8
public import MizarCCL.BORSUK_1
public import MizarCCL.T_0TOPSP
public import MizarCCL.CONNSP_2
public import MizarCCL.CANTOR_1
public import MizarCCL.TOPS_2
public import MizarCCL.TOPS_1
public import MizarCCL.PRE_TOPC
public import MizarCCL.COMPTS_1
public import MizarCCL.FUNCT_2
public import MizarCCL.BINOP_1

@[expose] public section

/-!
# TOPGRP_1 — The Definition and Basic Properties of Topological Groups

1-to-1 Lean 4 formalization of Mizar `TOPGRP_1` (Artur Korniłowicz, 1998).
- Preliminaries (`th1`–`th3`).
- Groups: subset products, inverses, left/right translations (`Def1`–`Def2`, `lm1`, `th4`–`th19`; `Th8` canceled).
- Topological spaces: homeomorphisms, neighborhoods, open maps, dense sets (`th20`–`th29`).
- The group of homeomorphisms (`Def3`–`Def5`, `lm2`, `th30`–`th34`) and homogeneous spaces (`Def6`, `th35`–`th36`).
- Topological groups: `TopGrStr`, `isUnContinuous` (`Def7`), `isBinContinuous` (`Def8`),
  `isTopGroup`, `isTopologicalGroup`, and `th37`–`th61`.
-/

namespace TOPGRP_1

universe u

private theorem mem_bunion_iff {A B x : TarskiSet.{u}} : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B :=
  XBOOLE_0.def3 A B x

private theorem mem_binter_iff {A B x : TarskiSet.{u}} : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B :=
  XBOOLE_0.def4 A B x

private theorem mem_sdiff_iff {A B x : TarskiSet.{u}} : x ∈ A \ B ↔ x ∈ A ∧ ¬(x ∈ B) :=
  XBOOLE_0.def5 A B x

private theorem mem_singleton_iff {a x : TarskiSet.{u}} : x ∈ TARSKI.singleton a ↔ x = a :=
  TARSKI.def1 a x

private theorem mem_bool_iff {X A : TarskiSet.{u}} : A ∈ ZFMISC_1.bool X ↔ A ⊆ X :=
  ZFMISC_1.def1 X A

private theorem subset_antisymm {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  TARSKI.extensionality fun x => ⟨h1 x, h2 x⟩

private theorem not_mem_empty (x : TarskiSet.{u}) : ¬(x ∈ (∅ : TarskiSet.{u})) :=
  (XBOOLE_0.empty_iff x).mp

private theorem nonempty_exists {A : TarskiSet.{u}} (hne : A ≠ (∅ : TarskiSet.{u})) : ∃ x, x ∈ A :=
  Classical.byContradiction fun h => hne (TARSKI.extensionality fun x =>
    ⟨fun hx => absurd ⟨x, hx⟩ h, fun hx => absurd hx (not_mem_empty x)⟩)

private theorem isClosed_iff {T : PRE_TOPC.TopStruct.{u}} {A : TarskiSet.{u}} :
    PRE_TOPC.isClosed T A ↔ PRE_TOPC.isOpen T (T.carrier \ A) :=
  Iff.rfl

private theorem subset_of_isOpen {T : PRE_TOPC.TopStruct.{u}} {A : TarskiSet.{u}}
    (hA : PRE_TOPC.isOpen T A) : A ⊆ T.carrier :=
  mem_bool_iff.mp (T.topology_family A hA)

private theorem invFun_eq {f : TarskiSet.{u}} : TOPS_2.invFun f = FUNCT_1.inv f := rfl

private theorem mem_elem {M : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}}
    (hx : x ∈ M.carrier) : STRUCT_0.isElement x M :=
  SUBSET_1.isElement_of hx

private theorem elem_mem {M : STRUCT_0.OneSorted.{u}} (hne : M.carrier ≠ (∅ : TarskiSet.{u}))
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x M) : x ∈ M.carrier :=
  SUBSET_1.isElement_mem (fun h => hne (XBOOLE_0.empty_eq h)) hx

private theorem mul_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {x y : TarskiSet.{u}} (hx : x ∈ G.carrier) (hy : y ∈ G.carrier) :
    ALGSTR_0.mul G x y ∈ G.carrier :=
  elem_mem hne (ALGSTR_0.mul_isElement G (mem_elem hx) (mem_elem hy))

private theorem inv_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (x : TarskiSet.{u}) : GROUP_1.invG G x ∈ G.carrier :=
  elem_mem hne (GROUP_1.invG_isElement G x)

private theorem one_mul {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {x : TarskiSet.{u}} (hx : x ∈ G.carrier) :
    ALGSTR_0.mul G (GROUP_1.oneG G) x = x :=
  (GROUP_1.oneG_spec (GROUP_1.isGroupLike_isUnital hG.2.1) (mem_elem hx)).2

private theorem mul_one {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {x : TarskiSet.{u}} (hx : x ∈ G.carrier) :
    ALGSTR_0.mul G x (GROUP_1.oneG G) = x :=
  (GROUP_1.oneG_spec (GROUP_1.isGroupLike_isUnital hG.2.1) (mem_elem hx)).1

private theorem mul_inv_self {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {x : TarskiSet.{u}} (hx : x ∈ G.carrier) :
    ALGSTR_0.mul G x (GROUP_1.invG G x) = GROUP_1.oneG G :=
  (GROUP_1.invG_spec hG (mem_elem hx)).1

private theorem inv_mul_self {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {x : TarskiSet.{u}} (hx : x ∈ G.carrier) :
    ALGSTR_0.mul G (GROUP_1.invG G x) x = GROUP_1.oneG G :=
  (GROUP_1.invG_spec hG (mem_elem hx)).2

private theorem mul_assoc {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {x y z : TarskiSet.{u}} (hx : x ∈ G.carrier) (hy : y ∈ G.carrier) (hz : z ∈ G.carrier) :
    ALGSTR_0.mul G (ALGSTR_0.mul G x y) z = ALGSTR_0.mul G x (ALGSTR_0.mul G y z) :=
  hG.2.2 x y z (mem_elem hx) (mem_elem hy) (mem_elem hz)

private theorem inv_inv {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {x : TarskiSet.{u}} (hx : x ∈ G.carrier) :
    GROUP_1.invG G (GROUP_1.invG G x) = x :=
  GROUP_1.invG_involutive hG (mem_elem hx)

private theorem mul_left_cancel {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a x y : TarskiSet.{u}} (ha : a ∈ G.carrier) (hx : x ∈ G.carrier) (hy : y ∈ G.carrier)
    (h : ALGSTR_0.mul G a x = ALGSTR_0.mul G a y) : x = y :=
  GROUP_1.th6 hG (mem_elem ha) (mem_elem hx) (mem_elem hy) (Or.inl h)

private theorem mul_right_cancel {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a x y : TarskiSet.{u}} (ha : a ∈ G.carrier) (hx : x ∈ G.carrier) (hy : y ∈ G.carrier)
    (h : ALGSTR_0.mul G x a = ALGSTR_0.mul G y a) : x = y :=
  GROUP_1.th6 hG (mem_elem ha) (mem_elem hx) (mem_elem hy) (Or.inr h)

private theorem image_mem_iff {f A y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    y ∈ RELAT_1.image f A ↔ ∃ x, x ∈ RELAT_1.dom f ∧ x ∈ A ∧ y = FUNCT_1.apply f x := by
  rw [RELAT_1.def13]
  constructor
  · rintro ⟨x, hpair, hxA⟩
    have h1 := (FUNCT_1.th1 hf.2).mp hpair
    exact ⟨x, h1.1, hxA, h1.2⟩
  · rintro ⟨x, hxdom, hxA, rfl⟩
    exact ⟨x, (FUNCT_1.th1 hf.2).mpr ⟨hxdom, rfl⟩, hxA⟩

private theorem invimage_mem_iff {f B x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    x ∈ RELAT_1.invimage f B ↔ x ∈ RELAT_1.dom f ∧ FUNCT_1.apply f x ∈ B := by
  rw [RELAT_1.def14]
  constructor
  · rintro ⟨y, hpair, hyB⟩
    have h1 := (FUNCT_1.th1 hf.2).mp hpair
    exact ⟨h1.1, h1.2 ▸ hyB⟩
  · rintro ⟨hxdom, hfx⟩
    exact ⟨FUNCT_1.apply f x, (FUNCT_1.th1 hf.2).mpr ⟨hxdom, rfl⟩, hfx⟩

/-! ## Section 1: Preliminaries (Th1–Th3) -/

/-- TOPGRP_1:1: rng (id S) = [#]S. -/
theorem th1 (S : STRUCT_0.OneSorted.{u}) :
    RELAT_1.rng (RELAT_1.id S.carrier) = S.carrier :=
  (RELAT_1.th45 (X := S.carrier)).2

/-- TOPGRP_1:2: (id R)/" = id R. -/
theorem th2 (R : STRUCT_0.OneSorted.{u}) :
    TOPS_2.invFun (RELAT_1.id R.carrier) = RELAT_1.id R.carrier := by
  rw [invFun_eq]
  exact FUNCT_1.th45 (X := R.carrier)

/-- TOPGRP_1:3: (id R)"X = X for X ⊆ R.carrier. -/
theorem th3 {R : STRUCT_0.OneSorted.{u}} {X : TarskiSet.{u}} (hX : X ⊆ R.carrier) :
    RELAT_1.invimage (RELAT_1.id R.carrier) X = X := by
  apply TARSKI.extensionality; intro x
  rw [invimage_mem_iff (FUNCT_1.id_isFunction R.carrier), (RELAT_1.th45 (X := R.carrier)).1]
  constructor
  · rintro ⟨hxR, hfx⟩; rwa [FUNCT_1.th18 hxR] at hfx
  · intro hxX; have hxR := hX x hxX; exact ⟨hxR, by rwa [FUNCT_1.th18 hxR]⟩

/-! ## Section 2: On the Groups (Def1–Def2, Lm1, Th4–Th19; Th8 canceled) -/

/-- TOPGRP_1:4: P ⊆ P1 ∧ Q ⊆ Q1 → P * Q ⊆ P1 * Q1. -/
theorem th4 {H : ALGSTR_0.MultMagma.{u}} (hne : H.carrier ≠ (∅ : TarskiSet.{u}))
    {P Q P1 Q1 : TarskiSet.{u}} (hP : P ⊆ P1) (hQ : Q ⊆ Q1) :
    GROUP_2.setMul H P Q ⊆ GROUP_2.setMul H P1 Q1 := by
  intro x hx
  rw [GROUP_2.th8 hne] at hx ⊢
  obtain ⟨a, b, ha, hb, rfl, haP, hbQ⟩ := hx
  exact ⟨a, b, ha, hb, rfl, hP a haP, hQ b hbQ⟩

/-- TOPGRP_1:5: P ⊆ Q → P * h ⊆ Q * h. -/
theorem th5 {H : ALGSTR_0.MultMagma.{u}} (hne : H.carrier ≠ (∅ : TarskiSet.{u}))
    {P Q h : TarskiSet.{u}} (hPQ : P ⊆ Q) :
    GROUP_2.rMul H P h ⊆ GROUP_2.rMul H Q h :=
  th4 hne hPQ (fun _ hz => hz)

/-- TOPGRP_1:6: P ⊆ Q → h * P ⊆ h * Q. -/
theorem th6 {H : ALGSTR_0.MultMagma.{u}} (hne : H.carrier ≠ (∅ : TarskiSet.{u}))
    {P Q h : TarskiSet.{u}} (hPQ : P ⊆ Q) :
    GROUP_2.lMul H h P ⊆ GROUP_2.lMul H h Q :=
  th4 hne (fun _ hz => hz) hPQ

/-- TOPGRP_1:7: a ∈ A" ↔ a" ∈ A. -/
theorem th7 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    a ∈ GROUP_2.setInv G A ↔ GROUP_1.invG G a ∈ A := by
  have hne : G.carrier ≠ (∅ : TarskiSet.{u}) := fun he => not_mem_empty a (he ▸ ha)
  rw [GROUP_2.th2 hne]
  constructor
  · rintro ⟨g, hg, hag, hgA⟩
    have hinv : GROUP_1.invG G a = g := by
      rw [hag]; exact inv_inv hG hg
    rwa [hinv]
  · intro haA
    exact ⟨GROUP_1.invG G a, inv_mem hne a, (inv_inv hG ha).symm, haA⟩

/-- TOPGRP_1 Lm1: A ⊆ B → A" ⊆ B". -/
theorem lm1 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {A B : TarskiSet.{u}} (hAB : A ⊆ B) :
    GROUP_2.setInv G A ⊆ GROUP_2.setInv G B := by
  intro x hx
  rw [GROUP_2.th2 hne] at hx ⊢
  obtain ⟨g, hg, rfl, hgA⟩ := hx
  exact ⟨g, hg, rfl, hAB g hgA⟩

/-- TOPGRP_1:9: A ⊆ B ↔ A" ⊆ B" (for A, B ⊆ G). -/
theorem th9 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {A B : TarskiSet.{u}} (hA : A ⊆ G.carrier) (_hB : B ⊆ G.carrier) :
    A ⊆ B ↔ GROUP_2.setInv G A ⊆ GROUP_2.setInv G B := by
  constructor
  · exact lm1 hne
  · intro h x hxA
    have hxG := hA x hxA
    have hxi : GROUP_1.invG G x ∈ GROUP_2.setInv G A :=
      (th7 hG (inv_mem hne x)).mpr (by rwa [inv_inv hG hxG])
    have hxiB := h _ hxi
    have hxB := (th7 hG (inv_mem hne x)).mp hxiB
    rwa [inv_inv hG hxG] at hxB

/-- TOPGRP_1:10: (inverse_op G).:A = A". -/
theorem th10 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {A : TarskiSet.{u}} :
    RELAT_1.image (GROUP_1.inverseOp G) A = GROUP_2.setInv G A := by
  have hfn := GROUP_1.inverseOp_isUnOp hne
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hdom : RELAT_1.dom (GROUP_1.inverseOp G) = G.carrier := FUNCT_2.functionOf_dom_eq hfn hne
  apply TARSKI.extensionality; intro y
  rw [image_mem_iff hfun, hdom, GROUP_2.th2 hne]
  constructor
  · rintro ⟨x, hxG, hxA, rfl⟩
    exact ⟨x, hxG, GROUP_1.inverseOp_apply hxG, hxA⟩
  · rintro ⟨x, hxG, rfl, hxA⟩
    exact ⟨x, hxG, hxA, (GROUP_1.inverseOp_apply hxG).symm⟩

/-- TOPGRP_1:11: (inverse_op G)"A = A". -/
theorem th11 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hne : G.carrier ≠ (∅ : TarskiSet.{u})) {A : TarskiSet.{u}} :
    RELAT_1.invimage (GROUP_1.inverseOp G) A = GROUP_2.setInv G A := by
  have hfn := GROUP_1.inverseOp_isUnOp hne
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hdom : RELAT_1.dom (GROUP_1.inverseOp G) = G.carrier := FUNCT_2.functionOf_dom_eq hfn hne
  apply TARSKI.extensionality; intro x
  rw [invimage_mem_iff hfun, hdom]
  constructor
  · rintro ⟨hxG, hfxA⟩
    rw [GROUP_1.inverseOp_apply hxG] at hfxA
    exact (th7 hG hxG).mpr hfxA
  · intro hxI
    have hxG := GROUP_2.setInv_sub G A x hxI
    refine ⟨hxG, ?_⟩
    rw [GROUP_1.inverseOp_apply hxG]
    exact (th7 hG hxG).mp hxI

/-- TOPGRP_1:12: inverse_op G is one-to-one. -/
theorem th12 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hne : G.carrier ≠ (∅ : TarskiSet.{u})) :
    FUNCT_1.isOneToOne (GROUP_1.inverseOp G) := by
  have hfn := GROUP_1.inverseOp_isUnOp hne
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hdom : RELAT_1.dom (GROUP_1.inverseOp G) = G.carrier := FUNCT_2.functionOf_dom_eq hfn hne
  intro x1 x2 hx1 hx2 heq
  rw [hdom] at hx1 hx2
  rw [GROUP_1.inverseOp_apply hx1, GROUP_1.inverseOp_apply hx2] at heq
  have h1 := congrArg (GROUP_1.invG G) heq
  rwa [inv_inv hG hx1, inv_inv hG hx2] at h1

/-- TOPGRP_1:13: rng (inverse_op G) = G.carrier. -/
theorem th13 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hne : G.carrier ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.rng (GROUP_1.inverseOp G) = G.carrier := by
  have hfn := GROUP_1.inverseOp_isUnOp hne
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hdom : RELAT_1.dom (GROUP_1.inverseOp G) = G.carrier := FUNCT_2.functionOf_dom_eq hfn hne
  apply TARSKI.extensionality; intro y
  constructor
  · exact FUNCT_2.functionOf_rng_sub hfn y
  · intro hyG
    have hyi := inv_mem hne y
    refine (FUNCT_1.def3 hfun.2).mpr ⟨GROUP_1.invG G y, hdom.symm ▸ hyi, ?_⟩
    rw [GROUP_1.inverseOp_apply hyi, inv_inv hG hyG]

/-- TOPGRP_1:14: (inverse_op G)" = inverse_op G. -/
theorem th14 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hne : G.carrier ≠ (∅ : TarskiSet.{u})) :
    FUNCT_1.inv (GROUP_1.inverseOp G) = GROUP_1.inverseOp G := by
  have hfn := GROUP_1.inverseOp_isUnOp hne
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hinj := th12 hG hne
  have hdom : RELAT_1.dom (GROUP_1.inverseOp G) = G.carrier := FUNCT_2.functionOf_dom_eq hfn hne
  have hrng := th13 hG hne
  have h33 := FUNCT_1.th33 hinj
  have hinvFun := FUNCT_1.inv_isFunction hfun hinj
  apply FUNCT_1.th2 hinvFun hfun
  · rw [← h33.1, hrng, hdom]
  · intro x hx
    have hxG : x ∈ G.carrier := by rwa [← h33.1, hrng] at hx
    have hxiG := inv_mem hne x
    have hfx : FUNCT_1.apply (GROUP_1.inverseOp G) (GROUP_1.invG G x) = x := by
      rw [GROUP_1.inverseOp_apply hxiG, inv_inv hG hxG]
    have hinv_app : FUNCT_1.apply (FUNCT_1.inv (GROUP_1.inverseOp G)) x = GROUP_1.invG G x := by
      have h34 := (FUNCT_1.th34 hfun hinj (hdom.symm ▸ hxiG)).1
      rwa [hfx] at h34
    rw [hinv_app, GROUP_1.inverseOp_apply hxG]

/-- TOPGRP_1:15: (the multF of H).:[:P, Q:] = P * Q. -/
theorem th15 {H : ALGSTR_0.MultMagma.{u}} (hne : H.carrier ≠ (∅ : TarskiSet.{u}))
    {P Q : TarskiSet.{u}} :
    RELAT_1.image H.multF (ZFMISC_1.product P Q) = GROUP_2.setMul H P Q := by
  have hfn : FUNCT_2.isFunctionOf H.multF (ZFMISC_1.product H.carrier H.carrier) H.carrier := H.multF_binOp
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hdom : RELAT_1.dom H.multF = ZFMISC_1.product H.carrier H.carrier := FUNCT_2.functionOf_dom_eq hfn hne
  apply TARSKI.extensionality; intro y
  rw [image_mem_iff hfun, hdom, GROUP_2.th8 hne]
  constructor
  · rintro ⟨p, hpD, hpPQ, rfl⟩
    obtain ⟨a, b, haP, hbQ, rfl⟩ := (ZFMISC_1.def2 P Q p).mp hpPQ
    have ⟨haH, hbH⟩ := ZFMISC_1.th87.mp hpD
    exact ⟨a, b, haH, hbH, rfl, haP, hbQ⟩
  · rintro ⟨a, b, haH, hbH, rfl, haP, hbQ⟩
    exact ⟨TARSKI.pair a b, ZFMISC_1.th87.mpr ⟨haH, hbH⟩, ZFMISC_1.th87.mpr ⟨haP, hbQ⟩, rfl⟩

/-- TOPGRP_1:def 1: left translation `a*` on a multMagma `G`. -/
noncomputable def leftMult (G : ALGSTR_0.MultMagma.{u}) (a : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product G.carrier G.carrier)
    (fun p => ∃ x, x ∈ G.carrier ∧ p = TARSKI.pair x (ALGSTR_0.mul G a x))

/-- TOPGRP_1:def 2: right translation `*a` on a multMagma `G`. -/
noncomputable def rightMult (G : ALGSTR_0.MultMagma.{u}) (a : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product G.carrier G.carrier)
    (fun p => ∃ x, x ∈ G.carrier ∧ p = TARSKI.pair x (ALGSTR_0.mul G x a))

theorem leftMult_isFunctionOf {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    FUNCT_2.isFunctionOf (leftMult G a) G.carrier G.carrier := by
  have hrel : RELAT_1.isRelation (leftMult G a) := fun p hp => by
    obtain ⟨x, _, rfl⟩ := ((AXIOMS.sep_iff _ _ p).mp hp).2
    exact ⟨x, ALGSTR_0.mul G a x, rfl⟩
  have hfun : FUNCT_1.isFunction (leftMult G a) := ⟨hrel, fun x y1 y2 h1 h2 => by
    obtain ⟨x1, _, h1eq⟩ := ((AXIOMS.sep_iff _ _ _).mp h1).2
    obtain ⟨x2, _, h2eq⟩ := ((AXIOMS.sep_iff _ _ _).mp h2).2
    have hp1 := XTUPLE_0.th1 h1eq
    have hp2 := XTUPLE_0.th1 h2eq
    rw [hp1.2, hp2.2, ← hp1.1, ← hp2.1]⟩
  have hdom : RELAT_1.dom (leftMult G a) = G.carrier := by
    apply TARSKI.extensionality; intro x; rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨x1, hx1, heq⟩ := ((AXIOMS.sep_iff _ _ _).mp hy).2
      rw [(XTUPLE_0.th1 heq).1]; exact hx1
    · intro hx
      have hmul : ALGSTR_0.mul G a x ∈ G.carrier := mul_mem hne ha hx
      exact ⟨ALGSTR_0.mul G a x, (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hmul⟩, x, hx, rfl⟩⟩
  have hrng : RELAT_1.rng (leftMult G a) ⊆ G.carrier := fun y hy => by
    obtain ⟨x, hx⟩ := (RELAT_1.rng_iff _ y).mp hy
    exact (ZFMISC_1.th87.mp ((AXIOMS.sep_iff _ _ _).mp hx).1).2
  exact FUNCT_2.functionOf_of hfun hdom hrng

theorem leftMult_apply {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {a x : TarskiSet.{u}} (ha : a ∈ G.carrier) (hx : x ∈ G.carrier) :
    FUNCT_1.apply (leftMult G a) x = ALGSTR_0.mul G a x := by
  have hfn := leftMult_isFunctionOf hne ha
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hmul : ALGSTR_0.mul G a x ∈ G.carrier := mul_mem hne ha hx
  have hpair : TARSKI.pair x (ALGSTR_0.mul G a x) ∈ leftMult G a :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hmul⟩, x, hx, rfl⟩
  exact ((FUNCT_1.th1 hfun.2).mp hpair).2.symm

theorem rightMult_isFunctionOf {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    FUNCT_2.isFunctionOf (rightMult G a) G.carrier G.carrier := by
  have hrel : RELAT_1.isRelation (rightMult G a) := fun p hp => by
    obtain ⟨x, _, rfl⟩ := ((AXIOMS.sep_iff _ _ p).mp hp).2
    exact ⟨x, ALGSTR_0.mul G x a, rfl⟩
  have hfun : FUNCT_1.isFunction (rightMult G a) := ⟨hrel, fun x y1 y2 h1 h2 => by
    obtain ⟨x1, _, h1eq⟩ := ((AXIOMS.sep_iff _ _ _).mp h1).2
    obtain ⟨x2, _, h2eq⟩ := ((AXIOMS.sep_iff _ _ _).mp h2).2
    have hp1 := XTUPLE_0.th1 h1eq
    have hp2 := XTUPLE_0.th1 h2eq
    rw [hp1.2, hp2.2, ← hp1.1, ← hp2.1]⟩
  have hdom : RELAT_1.dom (rightMult G a) = G.carrier := by
    apply TARSKI.extensionality; intro x; rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨x1, hx1, heq⟩ := ((AXIOMS.sep_iff _ _ _).mp hy).2
      rw [(XTUPLE_0.th1 heq).1]; exact hx1
    · intro hx
      have hmul : ALGSTR_0.mul G x a ∈ G.carrier := mul_mem hne hx ha
      exact ⟨ALGSTR_0.mul G x a, (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hmul⟩, x, hx, rfl⟩⟩
  have hrng : RELAT_1.rng (rightMult G a) ⊆ G.carrier := fun y hy => by
    obtain ⟨x, hx⟩ := (RELAT_1.rng_iff _ y).mp hy
    exact (ZFMISC_1.th87.mp ((AXIOMS.sep_iff _ _ _).mp hx).1).2
  exact FUNCT_2.functionOf_of hfun hdom hrng

theorem rightMult_apply {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {a x : TarskiSet.{u}} (ha : a ∈ G.carrier) (hx : x ∈ G.carrier) :
    FUNCT_1.apply (rightMult G a) x = ALGSTR_0.mul G x a := by
  have hfn := rightMult_isFunctionOf hne ha
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hmul : ALGSTR_0.mul G x a ∈ G.carrier := mul_mem hne hx ha
  have hpair : TARSKI.pair x (ALGSTR_0.mul G x a) ∈ rightMult G a :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hmul⟩, x, hx, rfl⟩
  exact ((FUNCT_1.th1 hfun.2).mp hpair).2.symm

theorem leftMult_isOneToOne {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hne : G.carrier ≠ (∅ : TarskiSet.{u})) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    FUNCT_1.isOneToOne (leftMult G a) := by
  have hfn := leftMult_isFunctionOf hne ha
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hdom : RELAT_1.dom (leftMult G a) = G.carrier := FUNCT_2.functionOf_dom_eq hfn hne
  intro x1 x2 hx1 hx2 heq
  rw [hdom] at hx1 hx2
  rw [leftMult_apply hne ha hx1, leftMult_apply hne ha hx2] at heq
  exact mul_left_cancel hG ha hx1 hx2 heq

theorem leftMult_onto {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hne : G.carrier ≠ (∅ : TarskiSet.{u})) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    RELAT_1.rng (leftMult G a) = G.carrier := by
  have hfn := leftMult_isFunctionOf hne ha
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hdom : RELAT_1.dom (leftMult G a) = G.carrier := FUNCT_2.functionOf_dom_eq hfn hne
  apply TARSKI.extensionality; intro y
  constructor
  · exact FUNCT_2.functionOf_rng_sub hfn y
  · intro hy
    have hai := inv_mem hne a
    have hx := mul_mem hne hai hy
    refine (FUNCT_1.def3 hfun.2).mpr ⟨ALGSTR_0.mul G (GROUP_1.invG G a) y, hdom.symm ▸ hx, ?_⟩
    rw [leftMult_apply hne ha hx, ← mul_assoc hG ha hai hy, mul_inv_self hG ha, one_mul hG hy]

theorem rightMult_isOneToOne {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hne : G.carrier ≠ (∅ : TarskiSet.{u})) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    FUNCT_1.isOneToOne (rightMult G a) := by
  have hfn := rightMult_isFunctionOf hne ha
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hdom : RELAT_1.dom (rightMult G a) = G.carrier := FUNCT_2.functionOf_dom_eq hfn hne
  intro x1 x2 hx1 hx2 heq
  rw [hdom] at hx1 hx2
  rw [rightMult_apply hne ha hx1, rightMult_apply hne ha hx2] at heq
  exact mul_right_cancel hG ha hx1 hx2 heq

theorem rightMult_onto {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hne : G.carrier ≠ (∅ : TarskiSet.{u})) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    RELAT_1.rng (rightMult G a) = G.carrier := by
  have hfn := rightMult_isFunctionOf hne ha
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hdom : RELAT_1.dom (rightMult G a) = G.carrier := FUNCT_2.functionOf_dom_eq hfn hne
  apply TARSKI.extensionality; intro y
  constructor
  · exact FUNCT_2.functionOf_rng_sub hfn y
  · intro hy
    have hai := inv_mem hne a
    have hx := mul_mem hne hy hai
    refine (FUNCT_1.def3 hfun.2).mpr ⟨ALGSTR_0.mul G y (GROUP_1.invG G a), hdom.symm ▸ hx, ?_⟩
    rw [rightMult_apply hne ha hx, mul_assoc hG hy hai ha, inv_mul_self hG ha, mul_one hG hy]

/-- TOPGRP_1:16: (h* ).:P = h * P. -/
theorem th16 {H : ALGSTR_0.MultMagma.{u}} (hne : H.carrier ≠ (∅ : TarskiSet.{u}))
    {h P : TarskiSet.{u}} (hh : h ∈ H.carrier) :
    RELAT_1.image (leftMult H h) P = GROUP_2.lMul H h P := by
  have hfn := leftMult_isFunctionOf hne hh
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hdom : RELAT_1.dom (leftMult H h) = H.carrier := FUNCT_2.functionOf_dom_eq hfn hne
  apply TARSKI.extensionality; intro y
  rw [image_mem_iff hfun, hdom, GROUP_2.th27 hne hh]
  constructor
  · rintro ⟨x, hxH, hxP, rfl⟩
    exact ⟨x, hxH, leftMult_apply hne hh hxH, hxP⟩
  · rintro ⟨x, hxH, rfl, hxP⟩
    exact ⟨x, hxH, hxP, (leftMult_apply hne hh hxH).symm⟩

/-- TOPGRP_1:17: ( *h).:P = P * h. -/
theorem th17 {H : ALGSTR_0.MultMagma.{u}} (hne : H.carrier ≠ (∅ : TarskiSet.{u}))
    {h P : TarskiSet.{u}} (hh : h ∈ H.carrier) :
    RELAT_1.image (rightMult H h) P = GROUP_2.rMul H P h := by
  have hfn := rightMult_isFunctionOf hne hh
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hdom : RELAT_1.dom (rightMult H h) = H.carrier := FUNCT_2.functionOf_dom_eq hfn hne
  apply TARSKI.extensionality; intro y
  rw [image_mem_iff hfun, hdom, GROUP_2.th28 hne hh]
  constructor
  · rintro ⟨x, hxH, hxP, rfl⟩
    exact ⟨x, hxH, rightMult_apply hne hh hxH, hxP⟩
  · rintro ⟨x, hxH, rfl, hxP⟩
    exact ⟨x, hxH, hxP, (rightMult_apply hne hh hxH).symm⟩

/-- TOPGRP_1:18: (a* )/" = (a")*. -/
theorem th18 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hne : G.carrier ≠ (∅ : TarskiSet.{u})) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    TOPS_2.invFun (leftMult G a) = leftMult G (GROUP_1.invG G a) := by
  rw [invFun_eq]
  have hai := inv_mem hne a
  have hfn := leftMult_isFunctionOf hne ha
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hinj := leftMult_isOneToOne hG hne ha
  have hdom : RELAT_1.dom (leftMult G a) = G.carrier := FUNCT_2.functionOf_dom_eq hfn hne
  have hrng := leftMult_onto hG hne ha
  have h33 := FUNCT_1.th33 hinj
  have hfni := leftMult_isFunctionOf hne hai
  have hfuni := FUNCT_2.functionOf_isFunction hfni
  have hdomi : RELAT_1.dom (leftMult G (GROUP_1.invG G a)) = G.carrier := FUNCT_2.functionOf_dom_eq hfni hne
  apply FUNCT_1.th2 (FUNCT_1.inv_isFunction hfun hinj) hfuni
  · rw [← h33.1, hrng, hdomi]
  · intro x hx
    have hxG : x ∈ G.carrier := by rwa [← h33.1, hrng] at hx
    have hyG := mul_mem hne hai hxG
    have hfy : FUNCT_1.apply (leftMult G a) (ALGSTR_0.mul G (GROUP_1.invG G a) x) = x := by
      rw [leftMult_apply hne ha hyG, ← mul_assoc hG ha hai hxG, mul_inv_self hG ha, one_mul hG hxG]
    have h34 := (FUNCT_1.th34 hfun hinj (hdom.symm ▸ hyG)).1
    rw [hfy] at h34
    rw [h34, leftMult_apply hne hai hxG]

/-- TOPGRP_1:19: ( *a)/" = *(a"). -/
theorem th19 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hne : G.carrier ≠ (∅ : TarskiSet.{u})) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    TOPS_2.invFun (rightMult G a) = rightMult G (GROUP_1.invG G a) := by
  rw [invFun_eq]
  have hai := inv_mem hne a
  have hfn := rightMult_isFunctionOf hne ha
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hinj := rightMult_isOneToOne hG hne ha
  have hdom : RELAT_1.dom (rightMult G a) = G.carrier := FUNCT_2.functionOf_dom_eq hfn hne
  have hrng := rightMult_onto hG hne ha
  have h33 := FUNCT_1.th33 hinj
  have hfni := rightMult_isFunctionOf hne hai
  have hfuni := FUNCT_2.functionOf_isFunction hfni
  have hdomi : RELAT_1.dom (rightMult G (GROUP_1.invG G a)) = G.carrier := FUNCT_2.functionOf_dom_eq hfni hne
  apply FUNCT_1.th2 (FUNCT_1.inv_isFunction hfun hinj) hfuni
  · rw [← h33.1, hrng, hdomi]
  · intro x hx
    have hxG : x ∈ G.carrier := by rwa [← h33.1, hrng] at hx
    have hyG := mul_mem hne hxG hai
    have hfy : FUNCT_1.apply (rightMult G a) (ALGSTR_0.mul G x (GROUP_1.invG G a)) = x := by
      rw [rightMult_apply hne ha hyG, mul_assoc hG hxG hai ha, inv_mul_self hG ha, mul_one hG hxG]
    have h34 := (FUNCT_1.th34 hfun hinj (hdom.symm ▸ hyG)).1
    rw [hfy] at h34
    rw [h34, rightMult_apply hne hai hxG]

/-! ## Section 3: On the Topological Spaces (Th20–Th29) -/

/-- TOPGRP_1:20: id T is being_homeomorphism. -/
theorem th20 (T : PRE_TOPC.TopStruct.{u}) :
    TOPS_2.isHomeomorphism T T (RELAT_1.id T.carrier) := by
  have hfn : FUNCT_2.isFunctionOf (RELAT_1.id T.carrier) T.carrier T.carrier :=
    FUNCT_2.functionOf_of (FUNCT_1.id_isFunction T.carrier) (RELAT_1.th45 (X := T.carrier)).1
      (by rw [(RELAT_1.th45 (X := T.carrier)).2])
  have hcont : PRE_TOPC.isContinuous T T (RELAT_1.id T.carrier) := fun P hP hPcl => by
    rwa [th3 hP]
  refine ⟨hfn, (RELAT_1.th45 (X := T.carrier)).1, (RELAT_1.th45 (X := T.carrier)).2,
    FUNCT_1.id_isOneToOne T.carrier, hcont, ?_⟩
  rw [FUNCT_1.th45 (X := T.carrier)]; exact hcont

/-- TOPGRP_1:21: [#]T is a_neighborhood of p. -/
theorem th21 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {p : TarskiSet.{u}} (hp : p ∈ T.carrier) :
    CONNSP_2.isNeighborhoodOfPoint T p T.carrier :=
  ⟨fun _ h => h, by rw [TOPS_1.th15 hT]; exact hp⟩

/-- TOPGRP_1:22: If f is an open map, every neighborhood P of p maps to a superset of an open neighborhood R of f.p. -/
theorem th22 {S T : PRE_TOPC.TopStruct.{u}} (hS : PRE_TOPC.isTopSpace S) (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hopen : T_0TOPSP.isOpenMap S T f)
    {p P : TarskiSet.{u}} (hp : p ∈ S.carrier) (hP : CONNSP_2.isNeighborhoodOfPoint S p P) :
    ∃ R, PRE_TOPC.isOpen T R ∧ CONNSP_2.isNeighborhoodOfPoint T (FUNCT_1.apply f p) R ∧ R ⊆ RELAT_1.image f P := by
  have hfun := FUNCT_2.functionOf_isFunction hf
  have hdom : RELAT_1.dom f = S.carrier := FUNCT_2.functionOf_dom_eq hf hTne
  let R := RELAT_1.image f (TOPS_1.Int S P)
  have hIntSub : TOPS_1.Int S P ⊆ S.carrier := TOPS_1.Int_isSubset S P
  have hRop : PRE_TOPC.isOpen T R := hopen _ hIntSub (TOPS_1.Int_isOpen hS P)
  have hRsub : R ⊆ T.carrier := subset_of_isOpen hRop
  have hfpR : FUNCT_1.apply f p ∈ R := (image_mem_iff hfun).mpr ⟨p, hdom.symm ▸ hp, hP.2, rfl⟩
  have hRnb : CONNSP_2.isNeighborhoodOfPoint T (FUNCT_1.apply f p) R :=
    ⟨hRsub, by rw [(TOPS_1.th23 hT hRsub).1 hRop]; exact hfpR⟩
  have hRsubImg : R ⊆ RELAT_1.image f P := by
    intro y hy
    obtain ⟨x, hxdom, hxInt, rfl⟩ := (image_mem_iff hfun).mp hy
    exact (image_mem_iff hfun).mpr ⟨x, hxdom, TOPS_1.th16 hP.1 x hxInt, rfl⟩
  exact ⟨R, hRop, hRnb, hRsubImg⟩

/-- TOPGRP_1:23: Converse of Th22 — local openness on open neighborhoods implies f is an open map. -/
theorem th23 {S T : PRE_TOPC.TopStruct.{u}} (hS : PRE_TOPC.isTopSpace S) (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hloc : ∀ p P, p ∈ S.carrier → PRE_TOPC.isOpen S P → CONNSP_2.isNeighborhoodOfPoint S p P →
      ∃ R, CONNSP_2.isNeighborhoodOfPoint T (FUNCT_1.apply f p) R ∧ R ⊆ RELAT_1.image f P) :
    T_0TOPSP.isOpenMap S T f := by
  have hfun := FUNCT_2.functionOf_isFunction hf
  have hdom : RELAT_1.dom f = S.carrier := FUNCT_2.functionOf_dom_eq hf hTne
  intro A hAS hAop
  have hImgSub : RELAT_1.image f A ⊆ T.carrier := fun y hy => by
    obtain ⟨x, hxdom, _, rfl⟩ := (image_mem_iff hfun).mp hy
    exact FUNCT_2.functionOf_rng_sub hf _ ((FUNCT_1.def3 hfun.2).mpr ⟨x, hxdom, rfl⟩)
  have hEq : RELAT_1.image f A = TOPS_1.Int T (RELAT_1.image f A) := by
    apply subset_antisymm
    · intro y hy
      obtain ⟨p, hpdom, hpA, rfl⟩ := (image_mem_iff hfun).mp hy
      have hpS : p ∈ S.carrier := hdom ▸ hpdom
      have hAnb : CONNSP_2.isNeighborhoodOfPoint S p A :=
        ⟨hAS, by rw [(TOPS_1.th23 hS hAS).1 hAop]; exact hpA⟩
      obtain ⟨R, hRnb, hRsub⟩ := hloc p A hpS hAop hAnb
      exact TOPS_1.th19 hRsub _ hRnb.2
    · exact TOPS_1.th16 hImgSub
  rw [hEq]
  exact TOPS_1.Int_isOpen hT _

/-- TOPGRP_1:24: Homeomorphism characterization via closed preimages. -/
theorem th24 {S T : PRE_TOPC.TopStruct.{u}} (_hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (_hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    TOPS_2.isHomeomorphism S T f ↔
      RELAT_1.dom f = S.carrier ∧ RELAT_1.rng f = T.carrier ∧ FUNCT_1.isOneToOne f ∧
        ∀ P, P ⊆ T.carrier → (PRE_TOPC.isClosed T P ↔ PRE_TOPC.isClosed S (RELAT_1.invimage f P)) := by
  have hfun := FUNCT_2.functionOf_isFunction hf
  constructor
  · rintro ⟨_, hdom, hrng, hinj, hcont, hinvcont⟩
    refine ⟨hdom, hrng, hinj, fun P hP => ⟨fun hPcl => hcont P hP hPcl, fun hinvcl => ?_⟩⟩
    have hPsubS : RELAT_1.invimage f P ⊆ S.carrier := fun x hx =>
      hdom ▸ ((invimage_mem_iff hfun).mp hx).1
    have hcl := hinvcont (RELAT_1.invimage f P) hPsubS hinvcl
    have hEq : RELAT_1.invimage (FUNCT_1.inv f) (RELAT_1.invimage f P) = P := by
      rw [← TOPS_2.th54 (T := S.toOneSorted) (S := T.toOneSorted) hf hinj]
      rw [FUNCT_1.th77 hfun.2 (by rwa [hrng])]
    rwa [hEq] at hcl
  · rintro ⟨hdom, hrng, hinj, hiff⟩
    have hcont : PRE_TOPC.isContinuous S T f := fun P hP hPcl => (hiff P hP).mp hPcl
    have hinvcont : PRE_TOPC.isContinuous T S (FUNCT_1.inv f) := fun R hR hRcl => by
      have hImgSub : RELAT_1.image f R ⊆ T.carrier := fun y hy => by
        obtain ⟨x, hxdom, _, rfl⟩ := (image_mem_iff hfun).mp hy
        exact FUNCT_2.functionOf_rng_sub hf _ ((FUNCT_1.def3 hfun.2).mpr ⟨x, hxdom, rfl⟩)
      have hEq1 : RELAT_1.invimage (FUNCT_1.inv f) R = RELAT_1.image f R :=
        (TOPS_2.th54 (T := S.toOneSorted) (S := T.toOneSorted) hf hinj).symm
      rw [hEq1]
      apply (hiff (RELAT_1.image f R) hImgSub).mpr
      have hEq2 : RELAT_1.invimage f (RELAT_1.image f R) = R :=
        FUNCT_1.th94 hfun.2 (by rwa [hdom]) hinj
      rwa [hEq2]
    exact ⟨hf, hdom, hrng, hinj, hcont, hinvcont⟩

/-- TOPGRP_1:25: Homeomorphism characterization via open images. -/
theorem th25 {S T : PRE_TOPC.TopStruct.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    TOPS_2.isHomeomorphism S T f ↔
      RELAT_1.dom f = S.carrier ∧ RELAT_1.rng f = T.carrier ∧ FUNCT_1.isOneToOne f ∧
        ∀ P, P ⊆ S.carrier → (PRE_TOPC.isOpen S P ↔ PRE_TOPC.isOpen T (RELAT_1.image f P)) := by
  have hfun := FUNCT_2.functionOf_isFunction hf
  rw [th24 hSne hTne hf]
  constructor
  · rintro ⟨hdom, hrng, hinj, hcl⟩
    refine ⟨hdom, hrng, hinj, fun P hP => ?_⟩
    have hcompImg : T.carrier \ RELAT_1.image f P = RELAT_1.image f (S.carrier \ P) := by
      apply TARSKI.extensionality; intro y
      rw [mem_sdiff_iff, image_mem_iff hfun, image_mem_iff hfun, hdom]
      constructor
      · rintro ⟨hyT, hynot⟩
        obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 hfun.2).mp (hrng.symm ▸ hyT)
        have hxS : x ∈ S.carrier := hdom ▸ hxdom
        refine ⟨x, hxS, mem_sdiff_iff.mpr ⟨hxS, fun hxP => hynot ⟨x, hxS, hxP, rfl⟩⟩, rfl⟩
      · rintro ⟨x, hxS, hxSP, rfl⟩
        refine ⟨FUNCT_2.functionOf_rng_sub hf _ ((FUNCT_1.def3 hfun.2).mpr ⟨x, hdom.symm ▸ hxS, rfl⟩), ?_⟩
        rintro ⟨x', hx'S, hx'P, heq⟩
        have hxx' : x = x' := hinj x x' (hdom.symm ▸ hxS) (hdom.symm ▸ hx'S) heq
        exact (mem_sdiff_iff.mp hxSP).2 (hxx' ▸ hx'P)
    have hImgCSub : RELAT_1.image f (S.carrier \ P) ⊆ T.carrier := fun y hy => by
      obtain ⟨x, hxdom, _, rfl⟩ := (image_mem_iff hfun).mp hy
      exact FUNCT_2.functionOf_rng_sub hf _ ((FUNCT_1.def3 hfun.2).mpr ⟨x, hxdom, rfl⟩)
    have hinvImg : RELAT_1.invimage f (RELAT_1.image f (S.carrier \ P)) = S.carrier \ P :=
      FUNCT_1.th94 hfun.2 (by rw [hdom]; exact fun x hx => (mem_sdiff_iff.mp hx).1) hinj
    have hclIff := hcl (RELAT_1.image f (S.carrier \ P)) hImgCSub
    rw [hinvImg] at hclIff
    have hPeq : S.carrier \ (S.carrier \ P) = P := by
      apply TARSKI.extensionality; intro x; rw [mem_sdiff_iff, mem_sdiff_iff]
      constructor
      · rintro ⟨hxS, hn⟩; exact Classical.byContradiction fun hxP => hn ⟨hxS, hxP⟩
      · intro hxP; exact ⟨hP x hxP, fun h => h.2 hxP⟩
    have hImgSub : RELAT_1.image f P ⊆ T.carrier := fun y hy => by
      obtain ⟨x, hxdom, _, rfl⟩ := (image_mem_iff hfun).mp hy
      exact FUNCT_2.functionOf_rng_sub hf _ ((FUNCT_1.def3 hfun.2).mpr ⟨x, hxdom, rfl⟩)
    have hIeq : T.carrier \ (T.carrier \ RELAT_1.image f P) = RELAT_1.image f P := by
      apply TARSKI.extensionality; intro y; rw [mem_sdiff_iff, mem_sdiff_iff]
      constructor
      · rintro ⟨hyT, hn⟩; exact Classical.byContradiction fun hyI => hn ⟨hyT, hyI⟩
      · intro hyI; exact ⟨hImgSub y hyI, fun h => h.2 hyI⟩
    have h1 : PRE_TOPC.isOpen S P ↔ PRE_TOPC.isClosed S (S.carrier \ P) := by
      rw [isClosed_iff, hPeq]
    have h2 : PRE_TOPC.isOpen T (RELAT_1.image f P) ↔ PRE_TOPC.isClosed T (RELAT_1.image f (S.carrier \ P)) := by
      rw [isClosed_iff, ← hcompImg, hIeq]
    exact h1.trans (hclIff.symm.trans h2.symm)
  · rintro ⟨hdom, hrng, hinj, hop⟩
    refine ⟨hdom, hrng, hinj, fun P hP => ?_⟩
    have hcompInv : S.carrier \ RELAT_1.invimage f P = RELAT_1.invimage f (T.carrier \ P) := by
      apply TARSKI.extensionality; intro x
      rw [mem_sdiff_iff, invimage_mem_iff hfun, invimage_mem_iff hfun, hdom, mem_sdiff_iff]
      constructor
      · rintro ⟨hxS, hn⟩
        have hfxT : FUNCT_1.apply f x ∈ T.carrier :=
          FUNCT_2.functionOf_rng_sub hf _ ((FUNCT_1.def3 hfun.2).mpr ⟨x, hdom.symm ▸ hxS, rfl⟩)
        exact ⟨hxS, hfxT, fun hfxP => hn ⟨hxS, hfxP⟩⟩
      · rintro ⟨hxS, _, hn⟩; exact ⟨hxS, fun h => hn h.2⟩
    have hInvCSub : RELAT_1.invimage f (T.carrier \ P) ⊆ S.carrier := fun x hx =>
      hdom ▸ ((invimage_mem_iff hfun).mp hx).1
    have hImgInv : RELAT_1.image f (RELAT_1.invimage f (T.carrier \ P)) = T.carrier \ P :=
      FUNCT_1.th77 hfun.2 (by rw [hrng]; exact fun y hy => (mem_sdiff_iff.mp hy).1)
    have hopIff := hop (RELAT_1.invimage f (T.carrier \ P)) hInvCSub
    rw [hImgInv] at hopIff
    rw [isClosed_iff, isClosed_iff, hcompInv]
    exact hopIff.symm

/-- TOPGRP_1:26: Homeomorphism characterization via open preimages. -/
theorem th26 {S T : PRE_TOPC.TopStruct.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    TOPS_2.isHomeomorphism S T f ↔
      RELAT_1.dom f = S.carrier ∧ RELAT_1.rng f = T.carrier ∧ FUNCT_1.isOneToOne f ∧
        ∀ P, P ⊆ T.carrier → (PRE_TOPC.isOpen T P ↔ PRE_TOPC.isOpen S (RELAT_1.invimage f P)) := by
  have hfun := FUNCT_2.functionOf_isFunction hf
  rw [th25 hSne hTne hf]
  constructor
  · rintro ⟨hdom, hrng, hinj, hop⟩
    refine ⟨hdom, hrng, hinj, fun P hP => ?_⟩
    have hInvSub : RELAT_1.invimage f P ⊆ S.carrier := fun x hx =>
      hdom ▸ ((invimage_mem_iff hfun).mp hx).1
    have hImgInv : RELAT_1.image f (RELAT_1.invimage f P) = P :=
      FUNCT_1.th77 hfun.2 (by rwa [hrng])
    have := hop (RELAT_1.invimage f P) hInvSub
    rw [hImgInv] at this
    exact this.symm
  · rintro ⟨hdom, hrng, hinj, hop⟩
    refine ⟨hdom, hrng, hinj, fun P hP => ?_⟩
    have hImgSub : RELAT_1.image f P ⊆ T.carrier := fun y hy => by
      obtain ⟨x, hxdom, _, rfl⟩ := (image_mem_iff hfun).mp hy
      exact FUNCT_2.functionOf_rng_sub hf _ ((FUNCT_1.def3 hfun.2).mpr ⟨x, hxdom, rfl⟩)
    have hInvImg : RELAT_1.invimage f (RELAT_1.image f P) = P :=
      FUNCT_1.th94 hfun.2 (by rwa [hdom]) hinj
    have := hop (RELAT_1.image f P) hImgSub
    rw [hInvImg] at this
    exact this.symm

/-- TOPGRP_1:27: f is continuous iff ∀ P ⊆ T, f"(Int P) ⊆ Int(f"P). -/
theorem th27 {S T : PRE_TOPC.TopStruct.{u}} (hS : PRE_TOPC.isTopSpace S) (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    PRE_TOPC.isContinuous S T f ↔
      ∀ P, P ⊆ T.carrier → RELAT_1.invimage f (TOPS_1.Int T P) ⊆ TOPS_1.Int S (RELAT_1.invimage f P) := by
  have hfun := FUNCT_2.functionOf_isFunction hf
  have hdom : RELAT_1.dom f = S.carrier := FUNCT_2.functionOf_dom_eq hf hTne
  have hcontOpen : PRE_TOPC.isContinuous S T f ↔
      ∀ P, P ⊆ T.carrier → PRE_TOPC.isOpen T P → PRE_TOPC.isOpen S (RELAT_1.invimage f P) := by
    constructor
    · intro hc P hP hPop
      have hCcl : PRE_TOPC.isClosed T (T.carrier \ P) := by
        rw [isClosed_iff]
        have hEq : T.carrier \ (T.carrier \ P) = P := by
          apply TARSKI.extensionality; intro y; rw [mem_sdiff_iff, mem_sdiff_iff]
          constructor
          · rintro ⟨hyT, hn⟩; exact Classical.byContradiction fun hyP => hn ⟨hyT, hyP⟩
          · intro hyP; exact ⟨hP y hyP, fun h => h.2 hyP⟩
        rwa [hEq]
      have hinvcl := hc (T.carrier \ P) (fun y hy => (mem_sdiff_iff.mp hy).1) hCcl
      have hcompInv : S.carrier \ RELAT_1.invimage f (T.carrier \ P) = RELAT_1.invimage f P := by
        apply TARSKI.extensionality; intro x
        rw [mem_sdiff_iff, invimage_mem_iff hfun, invimage_mem_iff hfun, hdom, mem_sdiff_iff]
        constructor
        · rintro ⟨hxS, hn⟩
          have hfxT : FUNCT_1.apply f x ∈ T.carrier :=
            FUNCT_2.functionOf_rng_sub hf _ ((FUNCT_1.def3 hfun.2).mpr ⟨x, hdom.symm ▸ hxS, rfl⟩)
          exact ⟨hxS, Classical.byContradiction fun hfxP => hn ⟨hxS, hfxT, hfxP⟩⟩
        · rintro ⟨hxS, hfxP⟩; exact ⟨hxS, fun h => h.2.2 hfxP⟩
      rw [isClosed_iff, hcompInv] at hinvcl
      exact hinvcl
    · intro hop P hP hPcl
      have hOp : PRE_TOPC.isOpen T (T.carrier \ P) := hPcl
      have hinvop := hop (T.carrier \ P) (fun y hy => (mem_sdiff_iff.mp hy).1) hOp
      have hcompInv : S.carrier \ RELAT_1.invimage f P = RELAT_1.invimage f (T.carrier \ P) := by
        apply TARSKI.extensionality; intro x
        rw [mem_sdiff_iff, invimage_mem_iff hfun, invimage_mem_iff hfun, hdom, mem_sdiff_iff]
        constructor
        · rintro ⟨hxS, hn⟩
          have hfxT : FUNCT_1.apply f x ∈ T.carrier :=
            FUNCT_2.functionOf_rng_sub hf _ ((FUNCT_1.def3 hfun.2).mpr ⟨x, hdom.symm ▸ hxS, rfl⟩)
          exact ⟨hxS, hfxT, fun hfxP => hn ⟨hxS, hfxP⟩⟩
        · rintro ⟨hxS, _, hn⟩; exact ⟨hxS, fun h => hn h.2⟩
      rw [isClosed_iff, hcompInv]; exact hinvop
  rw [hcontOpen]
  constructor
  · intro hop P hP
    have hIntSub : TOPS_1.Int T P ⊆ P := TOPS_1.th16 hP
    have hInvOp := hop (TOPS_1.Int T P) (TOPS_1.Int_isSubset T P) (TOPS_1.Int_isOpen hT P)
    have hInvSub : RELAT_1.invimage f (TOPS_1.Int T P) ⊆ RELAT_1.invimage f P := fun x hx => by
      have ⟨hxdom, hfx⟩ := (invimage_mem_iff hfun).mp hx
      exact (invimage_mem_iff hfun).mpr ⟨hxdom, hIntSub _ hfx⟩
    have hInvS : RELAT_1.invimage f (TOPS_1.Int T P) ⊆ S.carrier := subset_of_isOpen hInvOp
    rw [← (TOPS_1.th23 hS hInvS).1 hInvOp]
    exact TOPS_1.th19 hInvSub
  · intro hint P hP hPop
    have hIntP : TOPS_1.Int T P = P := (TOPS_1.th23 hT hP).1 hPop
    have hsub := hint P hP
    rw [hIntP] at hsub
    have hInvSub : RELAT_1.invimage f P ⊆ S.carrier := fun x hx =>
      hdom ▸ ((invimage_mem_iff hfun).mp hx).1
    have hEq : RELAT_1.invimage f P = TOPS_1.Int S (RELAT_1.invimage f P) :=
      subset_antisymm hsub (TOPS_1.th16 hInvSub)
    rw [hEq]; exact TOPS_1.Int_isOpen hS _

/-- TOPGRP_1:28: Homeomorphisms preserve dense subsets (forward image). -/
theorem th28 {S T : PRE_TOPC.TopStruct.{u}} (hS : PRE_TOPC.isTopSpace S) (hT : PRE_TOPC.isTopSpace T)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f A : TarskiSet.{u}} (hA : A ⊆ S.carrier) (hAdense : TOPS_1.isDense S A)
    (hhomeo : TOPS_2.isHomeomorphism S T f) :
    TOPS_1.isDense T (RELAT_1.image f A) := by
  have hf := hhomeo.1
  have hfun := FUNCT_2.functionOf_isFunction hf
  have ⟨_hdom, hrng, _hinj, hop⟩ := (th26 hSne hTne hf).mp hhomeo
  have _ := hA
  refine (TOPS_1.th45 hT).mpr fun Q hQ hQne hQop => ?_
  have hInvOp : PRE_TOPC.isOpen S (RELAT_1.invimage f Q) := (hop Q hQ).mp hQop
  have hInvSub : RELAT_1.invimage f Q ⊆ S.carrier := subset_of_isOpen hInvOp
  have hInvNe : RELAT_1.invimage f Q ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨y, hyQ⟩ := nonempty_exists hQne
    obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 hfun.2).mp (hrng.symm ▸ hQ y hyQ)
    intro he
    exact not_mem_empty x (he ▸ (invimage_mem_iff hfun).mpr ⟨hxdom, hyQ⟩)
  have hNotMiss := (TOPS_1.th45 hS).mp hAdense (RELAT_1.invimage f Q) hInvSub hInvNe hInvOp
  intro hMiss
  apply hNotMiss
  apply TARSKI.extensionality; intro x
  rw [mem_binter_iff]
  refine ⟨fun ⟨hxA, hxInv⟩ => ?_, fun h => absurd h (not_mem_empty x)⟩
  have ⟨hxdom, hfxQ⟩ := (invimage_mem_iff hfun).mp hxInv
  have hfxImg : FUNCT_1.apply f x ∈ RELAT_1.image f A :=
    (image_mem_iff hfun).mpr ⟨x, hxdom, hxA, rfl⟩
  exact absurd (hMiss ▸ mem_binter_iff.mpr ⟨hfxImg, hfxQ⟩) (not_mem_empty _)

/-- TOPGRP_1:29: Homeomorphisms preserve dense subsets (preimage). -/
theorem th29 {S T : PRE_TOPC.TopStruct.{u}} (hS : PRE_TOPC.isTopSpace S) (hT : PRE_TOPC.isTopSpace T)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f A : TarskiSet.{u}} (hA : A ⊆ T.carrier) (hAdense : TOPS_1.isDense T A)
    (hhomeo : TOPS_2.isHomeomorphism S T f) :
    TOPS_1.isDense S (RELAT_1.invimage f A) := by
  rw [TOPS_2.th55 (T := S.toOneSorted) (S := T.toOneSorted) hhomeo.1 hhomeo.2.2.2.1]
  exact th28 hT hS hTne hSne hA hAdense (TOPS_2.th56 hhomeo)


/-! ## Section 4: The Group of Homeomorphisms (Def3–Def5, Lm2, Th30–Th34) -/

/-- TOPGRP_1:def 3: Homeomorphism of S, T (when S, T are homeomorphic). -/
def isHomeomorphismBetween (S T : PRE_TOPC.TopStruct.{u}) (f : TarskiSet.{u}) : Prop :=
  TOPS_2.isHomeomorphism S T f

/-- TOPGRP_1:def 4: Homeomorphism of T (self-homeomorphism of T). -/
def isHomeomorphismOf (T : PRE_TOPC.TopStruct.{u}) (f : TarskiSet.{u}) : Prop :=
  TOPS_2.isHomeomorphism T T f

/-- TOPGRP_1:30: For a Homeomorphism f of T, f/" is a Homeomorphism of T. -/
theorem th30 {T : PRE_TOPC.TopStruct.{u}} {f : TarskiSet.{u}}
    (hf : isHomeomorphismOf T f) :
    isHomeomorphismOf T (TOPS_2.invFun f) :=
  TOPS_2.th56 hf

/-- TOPGRP_1 Lm2 & Th61: On an empty TopStruct T, any Function of T, T is being_homeomorphism. -/
theorem lm2 {T : PRE_TOPC.TopStruct.{u}} (hTe : T.carrier = (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f T.carrier T.carrier) :
    TOPS_2.isHomeomorphism T T f := by
  have hfe : f = (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro p
    refine ⟨fun hp => ?_, fun h => absurd h (not_mem_empty p)⟩
    obtain ⟨_, y, rfl⟩ := (FUNCT_2.functionOf_isFunction hf).1 p hp
    have hy : y ∈ T.carrier := FUNCT_2.functionOf_rng_sub hf y (RELAT_1.pair_mem_rng hp)
    exact absurd (hTe ▸ hy) (not_mem_empty y)
  have hdom : RELAT_1.dom f = T.carrier := by
    rw [hfe, hTe]; apply TARSKI.extensionality; intro x
    rw [RELAT_1.dom_iff]; exact ⟨fun ⟨_, h⟩ => absurd h (not_mem_empty _), fun h => absurd h (not_mem_empty x)⟩
  have hrng : RELAT_1.rng f = T.carrier := by
    rw [hfe, hTe]; apply TARSKI.extensionality; intro y
    rw [RELAT_1.rng_iff]; exact ⟨fun ⟨_, h⟩ => absurd h (not_mem_empty _), fun h => absurd h (not_mem_empty y)⟩
  have hinj : FUNCT_1.isOneToOne f := fun x1 _ hx1 => absurd (hTe ▸ hdom ▸ hx1) (not_mem_empty x1)
  have hcont : PRE_TOPC.isContinuous T T f := fun P hP hPcl => by
    have hPe : P = (∅ : TarskiSet.{u}) := by
      apply TARSKI.extensionality; intro x
      exact ⟨fun hx => absurd (hTe ▸ hP x hx) (not_mem_empty x), fun h => absurd h (not_mem_empty x)⟩
    have hInvE : RELAT_1.invimage f P = (∅ : TarskiSet.{u}) := by
      apply TARSKI.extensionality; intro x
      rw [invimage_mem_iff (FUNCT_2.functionOf_isFunction hf)]
      exact ⟨fun h => absurd (hTe ▸ hdom ▸ h.1) (not_mem_empty x), fun h => absurd h (not_mem_empty x)⟩
    rw [hInvE]; rwa [hPe] at hPcl
  have hinvE : FUNCT_1.inv f = f := by
    rw [hfe]
    have : RELAT_1.id (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
      apply TARSKI.extensionality; intro p
      refine ⟨fun hp => ?_, fun h => absurd h (not_mem_empty p)⟩
      obtain ⟨x, y, rfl⟩ := (RELAT_1.id_isRelation (∅ : TarskiSet.{u})) p hp
      exact absurd ((RELAT_1.def10 (∅ : TarskiSet.{u}) x y).mp hp).1 (not_mem_empty x)
    rw [← this, FUNCT_1.th45 (X := (∅ : TarskiSet.{u}))]
  refine ⟨hf, hdom, hrng, hinj, hcont, ?_⟩
  rw [hinvE]; exact hcont

/-- TOPGRP_1:31: Composition of two Homeomorphisms of T is a Homeomorphism of T.
Note: in Mizar `f * g` is `RELAT_1.comp f g` (apply f then g). -/
theorem th31 {T : PRE_TOPC.TopStruct.{u}} {f g : TarskiSet.{u}}
    (hf : isHomeomorphismOf T f) (hg : isHomeomorphismOf T g) :
    isHomeomorphismOf T (RELAT_1.comp f g) := by
  by_cases hTe : T.carrier = (∅ : TarskiSet.{u})
  · have hfn : FUNCT_2.isFunctionOf (RELAT_1.comp f g) T.carrier T.carrier := by
      have hff := FUNCT_2.functionOf_isFunction hf.1
      have hgf := FUNCT_2.functionOf_isFunction hg.1
      have hcomp_fun : FUNCT_1.isFunction (RELAT_1.comp f g) := FUNCT_1.comp_isFunction hff hgf
      have hdom : RELAT_1.dom (RELAT_1.comp f g) = T.carrier := by
        rw [hTe]; apply TARSKI.extensionality; intro x
        rw [RELAT_1.dom_iff]; refine ⟨fun ⟨y, h⟩ => ?_, fun h => absurd h (not_mem_empty x)⟩
        obtain ⟨z, h1, _⟩ := (RELAT_1.def8 f g x y).mp h
        exact absurd (hTe ▸ hf.2.1 ▸ RELAT_1.pair_mem_dom h1) (not_mem_empty x)
      have hrng : RELAT_1.rng (RELAT_1.comp f g) ⊆ T.carrier := fun y hy => by
        obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff _ y).mp hy
        obtain ⟨z, _, h2⟩ := (RELAT_1.def8 f g x y).mp hxy
        exact hg.2.2.1 ▸ RELAT_1.pair_mem_rng h2
      exact FUNCT_2.functionOf_of hcomp_fun hdom hrng
    exact lm2 hTe hfn
  · rcases hf with ⟨hffn, hfdom, hfrng, hfinj, hfcont, hfinvcont⟩
    rcases hg with ⟨hgfn, hgdom, hgrng, hginj, hgcont, hginvcont⟩
    have hff := FUNCT_2.functionOf_isFunction hffn
    have hgf := FUNCT_2.functionOf_isFunction hgfn
    have hcomp_fun : FUNCT_1.isFunction (RELAT_1.comp f g) := FUNCT_1.comp_isFunction hff hgf
    have hdom : RELAT_1.dom (RELAT_1.comp f g) = T.carrier := by
      apply TARSKI.extensionality; intro x
      rw [FUNCT_1.th11 hff.2, hfdom, hgdom]
      exact ⟨fun h => h.1, fun hx => ⟨hx, FUNCT_2.functionOf_rng_sub hffn _ ((FUNCT_1.def3 hff.2).mpr ⟨x, hfdom.symm ▸ hx, rfl⟩)⟩⟩
    have hrng : RELAT_1.rng (RELAT_1.comp f g) = T.carrier := by
      apply TARSKI.extensionality; intro y
      rw [FUNCT_1.def3 hcomp_fun.2, hdom]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hfxT : FUNCT_1.apply f x ∈ T.carrier :=
          FUNCT_2.functionOf_rng_sub hffn _ ((FUNCT_1.def3 hff.2).mpr ⟨x, hfdom.symm ▸ hx, rfl⟩)
        rw [FUNCT_1.th12 hff.2 hgf.2 (hdom.symm ▸ hx)]
        exact FUNCT_2.functionOf_rng_sub hgfn _ ((FUNCT_1.def3 hgf.2).mpr ⟨FUNCT_1.apply f x, hgdom.symm ▸ hfxT, rfl⟩)
      · intro hy
        obtain ⟨z, hzdom, rfl⟩ := (FUNCT_1.def3 hgf.2).mp (hgrng.symm ▸ hy)
        have hzT : z ∈ T.carrier := hgdom ▸ hzdom
        obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 hff.2).mp (hfrng.symm ▸ hzT)
        have hxT : x ∈ T.carrier := hfdom ▸ hxdom
        refine ⟨x, hxT, (FUNCT_1.th12 hff.2 hgf.2 (hdom.symm ▸ hxT)).symm⟩
    have hcomp_fn : FUNCT_2.isFunctionOf (RELAT_1.comp f g) T.carrier T.carrier :=
      FUNCT_2.functionOf_of hcomp_fun hdom (by rw [hrng])
    have hinj : FUNCT_1.isOneToOne (RELAT_1.comp f g) := by
      intro x1 x2 hx1 hx2 heq
      rw [FUNCT_1.th12 hff.2 hgf.2 hx1, FUNCT_1.th12 hff.2 hgf.2 hx2] at heq
      have hx1T : x1 ∈ T.carrier := hdom ▸ hx1
      have hx2T : x2 ∈ T.carrier := hdom ▸ hx2
      have hfx1 : FUNCT_1.apply f x1 ∈ RELAT_1.dom g :=
        hgdom.symm ▸ FUNCT_2.functionOf_rng_sub hffn _ ((FUNCT_1.def3 hff.2).mpr ⟨x1, hfdom.symm ▸ hx1T, rfl⟩)
      have hfx2 : FUNCT_1.apply f x2 ∈ RELAT_1.dom g :=
        hgdom.symm ▸ FUNCT_2.functionOf_rng_sub hffn _ ((FUNCT_1.def3 hff.2).mpr ⟨x2, hfdom.symm ▸ hx2T, rfl⟩)
      exact hfinj x1 x2 (hfdom.symm ▸ hx1T) (hfdom.symm ▸ hx2T) (hginj _ _ hfx1 hfx2 heq)
    have hcont : PRE_TOPC.isContinuous T T (RELAT_1.comp f g) := fun P hP hPcl => by
      have hinvEq : RELAT_1.invimage (RELAT_1.comp f g) P = RELAT_1.invimage f (RELAT_1.invimage g P) :=
        RELAT_1.th146
      rw [hinvEq]
      have hgPsub : RELAT_1.invimage g P ⊆ T.carrier := fun x hx =>
        hgdom ▸ ((invimage_mem_iff hgf).mp hx).1
      exact hfcont _ hgPsub (hgcont P hP hPcl)
    have hinvcont : PRE_TOPC.isContinuous T T (FUNCT_1.inv (RELAT_1.comp f g)) := by
      rw [FUNCT_1.th44 hff hgf hfinj hginj]
      intro P hP hPcl
      have hinvEq : RELAT_1.invimage (RELAT_1.comp (FUNCT_1.inv g) (FUNCT_1.inv f)) P =
          RELAT_1.invimage (FUNCT_1.inv g) (RELAT_1.invimage (FUNCT_1.inv f) P) :=
        RELAT_1.th146
      rw [hinvEq]
      have hfinvSub : RELAT_1.invimage (FUNCT_1.inv f) P ⊆ T.carrier := fun x hx => by
        have hdomfi := (FUNCT_1.th33 hfinj).1
        rw [← hfrng, hdomfi]
        exact ((invimage_mem_iff (FUNCT_1.inv_isFunction hff hfinj)).mp hx).1
      exact hginvcont _ hfinvSub (hfinvcont P hP hPcl)
    exact ⟨hcomp_fn, hdom, hrng, hinj, hcont, hinvcont⟩

/-- Carrier of `HomeoGroup T`: the set of all self-homeomorphisms of `T`. -/
noncomputable def homeoSet (T : PRE_TOPC.TopStruct.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product T.carrier T.carrier)) (isHomeomorphismOf T)

theorem mem_homeoSet_iff {T : PRE_TOPC.TopStruct.{u}} {f : TarskiSet.{u}} :
    f ∈ homeoSet T ↔ isHomeomorphismOf T f := by
  unfold homeoSet; rw [AXIOMS.sep_iff, mem_bool_iff]
  exact ⟨fun h => h.2, fun h => ⟨fun p hp => by
    obtain ⟨x, y, rfl⟩ := (FUNCT_2.functionOf_isFunction h.1).1 p hp
    exact ZFMISC_1.th87.mpr ⟨h.2.1 ▸ RELAT_1.pair_mem_dom hp, h.2.2.1 ▸ RELAT_1.pair_mem_rng hp⟩, h⟩⟩

/-- TOPGRP_1:def 5: The group of homeomorphisms `HomeoGroup T`, with multiplication `a * b = b * a` (composition `RELAT_1.comp b a`). -/
noncomputable def HomeoGroup (T : PRE_TOPC.TopStruct.{u}) : ALGSTR_0.MultMagma.{u} where
  carrier := homeoSet T
  multF := AXIOMS.sep (ZFMISC_1.product (ZFMISC_1.product (homeoSet T) (homeoSet T)) (homeoSet T))
    (fun p => ∃ f g, f ∈ homeoSet T ∧ g ∈ homeoSet T ∧ p = TARSKI.pair (TARSKI.pair f g) (RELAT_1.comp g f))
  multF_binOp := by
    let A := homeoSet T
    let M := AXIOMS.sep (ZFMISC_1.product (ZFMISC_1.product A A) A)
      (fun p => ∃ f g, f ∈ A ∧ g ∈ A ∧ p = TARSKI.pair (TARSKI.pair f g) (RELAT_1.comp g f))
    have hrel : RELAT_1.isRelation M := fun p hp => by
      obtain ⟨f, g, _, _, rfl⟩ := ((AXIOMS.sep_iff _ _ p).mp hp).2
      exact ⟨TARSKI.pair f g, RELAT_1.comp g f, rfl⟩
    have hfun : FUNCT_1.isFunction M := ⟨hrel, fun x y1 y2 h1 h2 => by
      obtain ⟨f1, g1, _, _, h1eq⟩ := ((AXIOMS.sep_iff _ _ _).mp h1).2
      obtain ⟨f2, g2, _, _, h2eq⟩ := ((AXIOMS.sep_iff _ _ _).mp h2).2
      have hp1 := XTUPLE_0.th1 h1eq
      have hp2 := XTUPLE_0.th1 h2eq
      have hfg := XTUPLE_0.th1 (hp1.1.symm.trans hp2.1)
      rw [hp1.2, hp2.2, hfg.1, hfg.2]⟩
    have hdom : RELAT_1.dom M = ZFMISC_1.product A A := by
      apply TARSKI.extensionality; intro p; rw [RELAT_1.dom_iff]
      constructor
      · rintro ⟨y, hy⟩
        exact (ZFMISC_1.th87.mp ((AXIOMS.sep_iff _ _ _).mp hy).1).1
      · intro hp
        obtain ⟨f, g, hf, hg, rfl⟩ := (ZFMISC_1.def2 A A p).mp hp
        have hcomp : RELAT_1.comp g f ∈ A :=
          mem_homeoSet_iff.mpr (th31 (mem_homeoSet_iff.mp hg) (mem_homeoSet_iff.mp hf))
        exact ⟨RELAT_1.comp g f, (AXIOMS.sep_iff _ _ _).mpr
          ⟨ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hf, hg⟩, hcomp⟩, f, g, hf, hg, rfl⟩⟩
    have hrng : RELAT_1.rng M ⊆ A := fun y hy => by
      obtain ⟨x, hx⟩ := (RELAT_1.rng_iff _ y).mp hy
      exact (ZFMISC_1.th87.mp ((AXIOMS.sep_iff _ _ _).mp hx).1).2
    exact FUNCT_2.functionOf_of hfun hdom hrng

theorem HomeoGroup_nonempty (T : PRE_TOPC.TopStruct.{u}) :
    (HomeoGroup T).carrier ≠ (∅ : TarskiSet.{u}) :=
  fun he => not_mem_empty (RELAT_1.id T.carrier) (by rw [← he]; exact mem_homeoSet_iff.mpr (th20 T))

/-- TOPGRP_1:32: Multiplication in HomeoGroup T is reverse composition: a * b = g * f. -/
theorem th32 {T : PRE_TOPC.TopStruct.{u}} {f g : TarskiSet.{u}}
    (hf : isHomeomorphismOf T f) (hg : isHomeomorphismOf T g) :
    ALGSTR_0.mul (HomeoGroup T) f g = RELAT_1.comp g f := by
  have hfn := (HomeoGroup T).multF_binOp
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hfA : f ∈ homeoSet T := mem_homeoSet_iff.mpr hf
  have hgA : g ∈ homeoSet T := mem_homeoSet_iff.mpr hg
  have hcompA : RELAT_1.comp g f ∈ homeoSet T := mem_homeoSet_iff.mpr (th31 hg hf)
  have hpair : TARSKI.pair (TARSKI.pair f g) (RELAT_1.comp g f) ∈ (HomeoGroup T).multF :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hfA, hgA⟩, hcompA⟩, f, g, hfA, hgA, rfl⟩
  exact ((FUNCT_1.th1 hfun.2).mp hpair).2.symm

theorem HomeoGroup_isGroup (T : PRE_TOPC.TopStruct.{u}) :
    GROUP_1.isGroup (HomeoGroup T) := by
  have hne := HomeoGroup_nonempty T
  refine ⟨hne, ?_, ?_⟩
  · -- isGroupLike: exists e ∈ G such that ∀ h ∈ G, h*e=h ∧ e*h=h ∧ ∃ g, h*g=e ∧ g*h=e
    refine ⟨RELAT_1.id T.carrier, mem_elem (mem_homeoSet_iff.mpr (th20 T)), fun h hh => ?_⟩
    have hhM : h ∈ homeoSet T := elem_mem hne hh
    have hhH : isHomeomorphismOf T h := mem_homeoSet_iff.mp hhM
    have hfun := FUNCT_2.functionOf_isFunction hhH.1
    have hcomp_l : RELAT_1.comp (RELAT_1.id T.carrier) h = h := by
      rw [← hhH.2.1]; exact RELAT_1.th52 hfun.1
    have hcomp_r : RELAT_1.comp h (RELAT_1.id T.carrier) = h := by
      rw [← hhH.2.2.1]; exact RELAT_1.th54 hfun.1
    refine ⟨(th32 hhH (th20 T)).trans hcomp_l, (th32 (th20 T) hhH).trans hcomp_r, ?_⟩
    have hinvH : isHomeomorphismOf T (FUNCT_1.inv h) := TOPS_2.th56 hhH
    refine ⟨FUNCT_1.inv h, mem_elem (mem_homeoSet_iff.mpr hinvH), ?_, ?_⟩
    · rw [th32 hhH hinvH, (FUNCT_1.th39 hfun hhH.2.2.2.1).2, hhH.2.2.1]
    · rw [th32 hinvH hhH, (FUNCT_1.th39 hfun hhH.2.2.2.1).1, hhH.2.1]
  · -- isAssociative
    intro x y z hx hy hz
    have hxH := mem_homeoSet_iff.mp (elem_mem hne hx)
    have hyH := mem_homeoSet_iff.mp (elem_mem hne hy)
    have hzH := mem_homeoSet_iff.mp (elem_mem hne hz)
    rw [th32 hxH hyH, th32 (th31 hyH hxH) hzH, th32 hyH hzH, th32 hxH (th31 hzH hyH)]
    exact RELAT_1.th36.symm

/-- TOPGRP_1:33: id T = 1_(HomeoGroup T). -/
theorem th33 (T : PRE_TOPC.TopStruct.{u}) :
    RELAT_1.id T.carrier = GROUP_1.oneG (HomeoGroup T) := by
  have hG := HomeoGroup_isGroup T
  have hne := HomeoGroup_nonempty T
  have hid := mem_homeoSet_iff.mpr (th20 T)
  have h1 := GROUP_2.one_mem hne
  have h1H := mem_homeoSet_iff.mp h1
  have hcomp_l : RELAT_1.comp (RELAT_1.id T.carrier) (GROUP_1.oneG (HomeoGroup T)) = GROUP_1.oneG (HomeoGroup T) := by
    rw [← h1H.2.1]; exact RELAT_1.th52 (FUNCT_2.functionOf_isFunction h1H.1).1
  have hl : ALGSTR_0.mul (HomeoGroup T) (GROUP_1.oneG (HomeoGroup T)) (RELAT_1.id T.carrier) = RELAT_1.id T.carrier :=
    one_mul hG hid
  rw [th32 h1H (th20 T), hcomp_l] at hl
  exact hl.symm

/-- TOPGRP_1:34: For f in HomeoGroup T, f" = f/". -/
theorem th34 {T : PRE_TOPC.TopStruct.{u}} {f : TarskiSet.{u}}
    (hf : isHomeomorphismOf T f) :
    GROUP_1.invG (HomeoGroup T) f = TOPS_2.invFun f := by
  have hG := HomeoGroup_isGroup T
  have hne := HomeoGroup_nonempty T
  have hfM : f ∈ (HomeoGroup T).carrier := mem_homeoSet_iff.mpr hf
  have hinvH : isHomeomorphismOf T (FUNCT_1.inv f) := TOPS_2.th56 hf
  have hinvM : FUNCT_1.inv f ∈ (HomeoGroup T).carrier := mem_homeoSet_iff.mpr hinvH
  have hprod : ALGSTR_0.mul (HomeoGroup T) f (FUNCT_1.inv f) = GROUP_1.oneG (HomeoGroup T) := by
    rw [th32 hf hinvH, (FUNCT_1.th39 (FUNCT_2.functionOf_isFunction hf.1) hf.2.2.2.1).2, hf.2.2.1, th33 T]
  exact mul_left_cancel hG hfM (inv_mem hne f) hinvM ((mul_inv_self hG hfM).trans hprod.symm)

/-! ## Section 5: Homogeneous Topological Spaces (Def6, Th35–Th36) -/

/-- TOPGRP_1:def 6: T is homogeneous iff for all p, q ∈ T there is a self-homeomorphism mapping p to q. -/
def isHomogeneous (T : PRE_TOPC.TopStruct.{u}) : Prop :=
  ∀ p q, p ∈ T.carrier → q ∈ T.carrier →
    ∃ f, isHomeomorphismOf T f ∧ FUNCT_1.apply f p = q

/-- TOPGRP_1:35: A homogeneous non-empty TopSpace with some closed singleton is T_1. -/
theorem th35 {T : PRE_TOPC.TopStruct.{u}} (_hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hhom : isHomogeneous T)
    (hex : ∃ p, p ∈ T.carrier ∧ PRE_TOPC.isClosed T (TARSKI.singleton p)) :
    PRE_TOPC.isT1 T := by
  obtain ⟨p0, hp0, hp0cl⟩ := hex
  have hAllSingClosed : ∀ q, q ∈ T.carrier → PRE_TOPC.isClosed T (TARSKI.singleton q) := by
    intro q hq
    obtain ⟨f, hf, hfp⟩ := hhom p0 q hp0 hq
    have hfinv := TOPS_2.th56 hf
    have hfun := FUNCT_2.functionOf_isFunction hf.1
    have hsingEq : RELAT_1.image f (TARSKI.singleton p0) = TARSKI.singleton q := by
      apply TARSKI.extensionality; intro y
      rw [image_mem_iff hfun, mem_singleton_iff]
      constructor
      · rintro ⟨x, _, hx, rfl⟩; rw [mem_singleton_iff.mp hx, hfp]
      · rintro rfl; exact ⟨p0, hf.2.1.symm ▸ hp0, mem_singleton_iff.mpr rfl, hfp.symm⟩
    have hsingInv : RELAT_1.invimage (FUNCT_1.inv f) (TARSKI.singleton p0) = TARSKI.singleton q := by
      rw [← TOPS_2.th54 (T := T.toOneSorted) (S := T.toOneSorted) hf.1 hf.2.2.2.1, hsingEq]
    have hp0sub : TARSKI.singleton p0 ⊆ T.carrier := fun x hx => (mem_singleton_iff.mp hx).symm ▸ hp0
    have hcl := hfinv.2.2.2.2.1 (TARSKI.singleton p0) hp0sub hp0cl
    rwa [hsingInv] at hcl
  intro p q hp hq hpq
  have hpM : p ∈ T.carrier := elem_mem hTne hp
  have hqM : q ∈ T.carrier := elem_mem hTne hq
  have hqcl := hAllSingClosed q hqM
  refine ⟨T.carrier \ TARSKI.singleton q, fun x hx => (mem_sdiff_iff.mp hx).1, hqcl,
    mem_sdiff_iff.mpr ⟨hpM, fun h => hpq (mem_singleton_iff.mp h)⟩, ?_⟩
  exact (XBOOLE_0.def5 T.carrier (T.carrier \ TARSKI.singleton q) q).mpr
    ⟨hqM, fun h => (mem_sdiff_iff.mp h).2 (mem_singleton_iff.mpr rfl)⟩

/-- TOPGRP_1:36: A homogeneous non-empty TopSpace that is locally regular at one point is regular. -/
theorem th36 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hhom : isHomogeneous T)
    (hex : ∃ p, p ∈ T.carrier ∧ ∀ A, A ⊆ T.carrier → PRE_TOPC.isOpen T A → p ∈ A →
      ∃ B, B ⊆ T.carrier ∧ p ∈ B ∧ PRE_TOPC.isOpen T B ∧ PRE_TOPC.Cl T B ⊆ A) :
    PRE_TOPC.isRegular T := by
  obtain ⟨p0, hp0, hloc⟩ := hex
  intro q F hq hF hFcl hqc
  have hqM : q ∈ T.carrier := elem_mem hTne hq
  have hqNotF : ¬(q ∈ F) := (mem_sdiff_iff.mp hqc).2
  obtain ⟨f, hf, hfp⟩ := hhom q p0 hqM hp0
  have hfun := FUNCT_2.functionOf_isFunction hf.1
  have ⟨hdom, hrng, hinj, hop⟩ := (th25 hTne hTne hf.1).mp hf
  let A0 := T.carrier \ F
  have hA0sub : A0 ⊆ T.carrier := fun x hx => (mem_sdiff_iff.mp hx).1
  have hA0op : PRE_TOPC.isOpen T A0 := hFcl
  have hImgOp : PRE_TOPC.isOpen T (RELAT_1.image f A0) := (hop A0 hA0sub).mp hA0op
  have hImgSub : RELAT_1.image f A0 ⊆ T.carrier := subset_of_isOpen hImgOp
  have hp0Img : p0 ∈ RELAT_1.image f A0 :=
    (image_mem_iff hfun).mpr ⟨q, hdom.symm ▸ hqM, mem_sdiff_iff.mpr ⟨hqM, hqNotF⟩, hfp.symm⟩
  obtain ⟨B, hBsub, hp0B, hBop, hClBsub⟩ := hloc (RELAT_1.image f A0) hImgSub hImgOp hp0Img
  let G1 := RELAT_1.invimage f B
  have ⟨_, _, _, hopInv⟩ := (th26 hTne hTne hf.1).mp hf
  have hG1op : PRE_TOPC.isOpen T G1 := (hopInv B hBsub).mp hBop
  have hG1sub : G1 ⊆ T.carrier := subset_of_isOpen hG1op
  have hqG1 : q ∈ G1 := (invimage_mem_iff hfun).mpr ⟨hdom.symm ▸ hqM, hfp.symm ▸ hp0B⟩
  let C := RELAT_1.invimage f (PRE_TOPC.Cl T B)
  have hClBsubT : PRE_TOPC.Cl T B ⊆ T.carrier := PRE_TOPC.Cl_isSubset T B
  have hClBcl : PRE_TOPC.isClosed T (PRE_TOPC.Cl T B) := (PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset T B)).2 hT PRE_TOPC.Cl_idempotent
  have hCcl : PRE_TOPC.isClosed T C := hf.2.2.2.2.1 (PRE_TOPC.Cl T B) hClBsubT hClBcl
  let G2 := T.carrier \ C
  have hG2op : PRE_TOPC.isOpen T G2 := hCcl
  have hG2sub : G2 ⊆ T.carrier := fun x hx => (mem_sdiff_iff.mp hx).1
  have hFG2 : F ⊆ G2 := by
    intro x hxF
    refine mem_sdiff_iff.mpr ⟨hF x hxF, fun hxC => ?_⟩
    have ⟨hxdom, hfxClB⟩ := (invimage_mem_iff hfun).mp hxC
    have hfxImg : FUNCT_1.apply f x ∈ RELAT_1.image f A0 := hClBsub _ hfxClB
    obtain ⟨x', hx'dom, hx'A0, heq⟩ := (image_mem_iff hfun).mp hfxImg
    have hxx' : x = x' := hinj x x' hxdom hx'dom heq
    exact (mem_sdiff_iff.mp hx'A0).2 (hxx' ▸ hxF)
  have hmiss : XBOOLE_0.misses G1 G2 := by
    apply TARSKI.extensionality; intro x; rw [mem_binter_iff]
    refine ⟨fun ⟨hxG1, hxG2⟩ => ?_, fun h => absurd h (not_mem_empty x)⟩
    have ⟨hxdom, hfxB⟩ := (invimage_mem_iff hfun).mp hxG1
    have hfxClB : FUNCT_1.apply f x ∈ PRE_TOPC.Cl T B := PRE_TOPC.th18 hBsub _ hfxB
    exact absurd ((invimage_mem_iff hfun).mpr ⟨hxdom, hfxClB⟩) (mem_sdiff_iff.mp hxG2).2
  exact ⟨G1, G2, hG1sub, hG2sub, hG1op, hG2op, hqG1, hFG2, hmiss⟩


/-! ## Section 6: Topological Groups (TopGrStr, Def7–Def8, Th37–Th61) -/

/-- TOPGRP_1 struct TopGrStr: combines `multMagma` and `TopStruct` on a common carrier. -/
structure TopGrStr.{v} extends PRE_TOPC.TopStruct.{v} where
  multF : TarskiSet.{v}
  multF_binOp : FUNCT_2.isFunctionOf multF (ZFMISC_1.product carrier carrier) carrier

/-- Forget the topology of a `TopGrStr` to obtain its underlying `MultMagma`. -/
def TopGrStr.toMultMagma (G : TopGrStr.{u}) : ALGSTR_0.MultMagma.{u} where
  carrier := G.carrier
  multF := G.multF
  multF_binOp := G.multF_binOp

/-- TOPGRP_1:def 7: `G is UnContinuous` iff `inverse_op G` is continuous. -/
def isUnContinuous (G : TopGrStr.{u}) : Prop :=
  PRE_TOPC.isContinuous G.toTopStruct G.toTopStruct (GROUP_1.inverseOp G.toMultMagma)

/-- TOPGRP_1:def 8: `G is BinContinuous` iff `the multF of G` is continuous as a map `[:G, G:] → G`. -/
def isBinContinuous (G : TopGrStr.{u}) : Prop :=
  PRE_TOPC.isContinuous (BORSUK_1.prodTop G.toTopStruct G.toTopStruct) G.toTopStruct G.multF

/-- TOPGRP_1 mode TopGroup: non-empty TopSpace-like Group-like associative TopGrStr. -/
def isTopGroup (G : TopGrStr.{u}) : Prop :=
  PRE_TOPC.isTopSpace G.toTopStruct ∧ GROUP_1.isGroup G.toMultMagma

/-- TOPGRP_1 mode TopologicalGroup: UnContinuous BinContinuous TopGroup. -/
def isTopologicalGroup (G : TopGrStr.{u}) : Prop :=
  isTopGroup G ∧ isUnContinuous G ∧ isBinContinuous G

private theorem open_iff_preimage_open {S T : PRE_TOPC.TopStruct.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    PRE_TOPC.isContinuous S T f ↔
      ∀ P, P ⊆ T.carrier → PRE_TOPC.isOpen T P → PRE_TOPC.isOpen S (RELAT_1.invimage f P) := by
  have hfun := FUNCT_2.functionOf_isFunction hf
  have hdom : RELAT_1.dom f = S.carrier := FUNCT_2.functionOf_dom_eq hf hTne
  constructor
  · intro hc P hP hPop
    have hCcl : PRE_TOPC.isClosed T (T.carrier \ P) := by
      rw [isClosed_iff]
      have hEq : T.carrier \ (T.carrier \ P) = P := by
        apply TARSKI.extensionality; intro y; rw [mem_sdiff_iff, mem_sdiff_iff]
        exact ⟨fun ⟨hyT, hn⟩ => Classical.byContradiction fun hyP => hn ⟨hyT, hyP⟩,
          fun hyP => ⟨hP y hyP, fun h => h.2 hyP⟩⟩
      rwa [hEq]
    have hinvcl := hc (T.carrier \ P) (fun y hy => (mem_sdiff_iff.mp hy).1) hCcl
    have hcompInv : S.carrier \ RELAT_1.invimage f (T.carrier \ P) = RELAT_1.invimage f P := by
      apply TARSKI.extensionality; intro x
      rw [mem_sdiff_iff, invimage_mem_iff hfun, invimage_mem_iff hfun, hdom, mem_sdiff_iff]
      constructor
      · rintro ⟨hxS, hn⟩
        have hfxT : FUNCT_1.apply f x ∈ T.carrier :=
          FUNCT_2.functionOf_rng_sub hf _ ((FUNCT_1.def3 hfun.2).mpr ⟨x, hdom.symm ▸ hxS, rfl⟩)
        exact ⟨hxS, Classical.byContradiction fun hfxP => hn ⟨hxS, hfxT, hfxP⟩⟩
      · rintro ⟨hxS, hfxP⟩; exact ⟨hxS, fun h => h.2.2 hfxP⟩
    rw [isClosed_iff, hcompInv] at hinvcl
    exact hinvcl
  · intro hop P hP hPcl
    have hinvop := hop (T.carrier \ P) (fun y hy => (mem_sdiff_iff.mp hy).1) hPcl
    have hcompInv : S.carrier \ RELAT_1.invimage f P = RELAT_1.invimage f (T.carrier \ P) := by
      apply TARSKI.extensionality; intro x
      rw [mem_sdiff_iff, invimage_mem_iff hfun, invimage_mem_iff hfun, hdom, mem_sdiff_iff]
      constructor
      · rintro ⟨hxS, hn⟩
        have hfxT : FUNCT_1.apply f x ∈ T.carrier :=
          FUNCT_2.functionOf_rng_sub hf _ ((FUNCT_1.def3 hfun.2).mpr ⟨x, hdom.symm ▸ hxS, rfl⟩)
        exact ⟨hxS, hfxT, fun hfxP => hn ⟨hxS, hfxP⟩⟩
      · rintro ⟨hxS, _, hn⟩; exact ⟨hxS, fun h => hn h.2⟩
    rw [isClosed_iff, hcompInv]; exact hinvop

/-- TOPGRP_1:37: In a BinContinuous TopSpace TopGrStr, for every neighborhood W of a*b
there exist open neighborhoods A of a and B of b with A * B ⊆ W. -/
theorem th37 {T : TopGrStr.{u}} (hT : PRE_TOPC.isTopSpace T.toTopStruct)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hBin : isBinContinuous T)
    {a b W : TarskiSet.{u}} (ha : a ∈ T.carrier) (hb : b ∈ T.carrier)
    (hW : CONNSP_2.isNeighborhoodOfPoint T.toTopStruct (ALGSTR_0.mul T.toMultMagma a b) W) :
    ∃ A B, PRE_TOPC.isOpen T.toTopStruct A ∧ CONNSP_2.isNeighborhoodOfPoint T.toTopStruct a A ∧
      PRE_TOPC.isOpen T.toTopStruct B ∧ CONNSP_2.isNeighborhoodOfPoint T.toTopStruct b B ∧
      GROUP_2.setMul T.toMultMagma A B ⊆ W := by
  have hfn := T.multF_binOp
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hdom : RELAT_1.dom T.multF = ZFMISC_1.product T.carrier T.carrier := FUNCT_2.functionOf_dom_eq hfn hTne
  let U := TOPS_1.Int T.toTopStruct W
  have hUop : PRE_TOPC.isOpen T.toTopStruct U := TOPS_1.Int_isOpen hT W
  have hUsub : U ⊆ T.carrier := TOPS_1.Int_isSubset T.toTopStruct W
  have hPreOp : PRE_TOPC.isOpen (BORSUK_1.prodTop T.toTopStruct T.toTopStruct) (RELAT_1.invimage T.multF U) :=
    (open_iff_preimage_open hTne hfn).mp hBin U hUsub hUop
  have habPre : TARSKI.pair a b ∈ RELAT_1.invimage T.multF U :=
    (invimage_mem_iff hfun).mpr ⟨hdom.symm ▸ ZFMISC_1.th87.mpr ⟨ha, hb⟩, hW.2⟩
  obtain ⟨F, hFsub, hPreEq⟩ := ((AXIOMS.sep_iff _ _ _).mp hPreOp).2
  rw [hPreEq] at habPre
  obtain ⟨R, habR, hRF⟩ := (TARSKI.def4 F (TARSKI.pair a b)).mp habPre
  obtain ⟨A, B, hAop, hBop, rfl⟩ := (BORSUK_1.mem_prodRects hT hT).mp (hFsub R hRF)
  have ⟨haA, hbB⟩ := ZFMISC_1.th87.mp habR
  have hAsub : A ⊆ T.carrier := subset_of_isOpen hAop
  have hBsub : B ⊆ T.carrier := subset_of_isOpen hBop
  have hAnb : CONNSP_2.isNeighborhoodOfPoint T.toTopStruct a A :=
    ⟨hAsub, by rw [(TOPS_1.th23 hT hAsub).1 hAop]; exact haA⟩
  have hBnb : CONNSP_2.isNeighborhoodOfPoint T.toTopStruct b B :=
    ⟨hBsub, by rw [(TOPS_1.th23 hT hBsub).1 hBop]; exact hbB⟩
  have hABsub : GROUP_2.setMul T.toMultMagma A B ⊆ W := by
    intro x hx
    obtain ⟨x1, x2, hx1T, hx2T, rfl, hx1A, hx2B⟩ := (GROUP_2.th8 hTne).mp hx
    have hpPre : TARSKI.pair x1 x2 ∈ RELAT_1.invimage T.multF U := by
      rw [hPreEq]
      exact (TARSKI.def4 F _).mpr ⟨ZFMISC_1.product A B, ZFMISC_1.th87.mpr ⟨hx1A, hx2B⟩, hRF⟩
    have hmulU : ALGSTR_0.mul T.toMultMagma x1 x2 ∈ U := ((invimage_mem_iff hfun).mp hpPre).2
    exact TOPS_1.th16 hW.1 _ hmulU
  exact ⟨A, B, hAop, hAnb, hBop, hBnb, hABsub⟩

/-- TOPGRP_1:38: Converse of Th37 — neighborhood criterion for `BinContinuous`. -/
theorem th38 {T : TopGrStr.{u}} (hT : PRE_TOPC.isTopSpace T.toTopStruct)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hcrit : ∀ a b W, a ∈ T.carrier → b ∈ T.carrier →
      CONNSP_2.isNeighborhoodOfPoint T.toTopStruct (ALGSTR_0.mul T.toMultMagma a b) W →
      ∃ A B, CONNSP_2.isNeighborhoodOfPoint T.toTopStruct a A ∧
        CONNSP_2.isNeighborhoodOfPoint T.toTopStruct b B ∧
        GROUP_2.setMul T.toMultMagma A B ⊆ W) :
    isBinContinuous T := by
  have hfn := T.multF_binOp
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hdom : RELAT_1.dom T.multF = ZFMISC_1.product T.carrier T.carrier := FUNCT_2.functionOf_dom_eq hfn hTne
  refine (open_iff_preimage_open hTne hfn).mpr fun W hW hWop => ?_
  let Pre := RELAT_1.invimage T.multF W
  have hPreSub : Pre ⊆ ZFMISC_1.product T.carrier T.carrier := fun p hp =>
    hdom ▸ ((invimage_mem_iff hfun).mp hp).1
  let F := AXIOMS.sep (BORSUK_1.prodRects T.toTopStruct T.toTopStruct) (fun R => R ⊆ Pre)
  have hFsub : F ⊆ BORSUK_1.prodRects T.toTopStruct T.toTopStruct := fun R hR => ((AXIOMS.sep_iff _ _ R).mp hR).1
  have hPreEq : Pre = TARSKI.union F := by
    apply subset_antisymm
    · intro p hp
      have ⟨hpdom, hfpW⟩ := (invimage_mem_iff hfun).mp hp
      obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 T.carrier T.carrier p).mp (hdom ▸ hpdom)
      have hWnb : CONNSP_2.isNeighborhoodOfPoint T.toTopStruct (ALGSTR_0.mul T.toMultMagma a b) W :=
        ⟨hW, by rw [(TOPS_1.th23 hT hW).1 hWop]; exact hfpW⟩
      obtain ⟨A, B, hAnb, hBnb, hABsub⟩ := hcrit a b W ha hb hWnb
      let IA := TOPS_1.Int T.toTopStruct A
      let IB := TOPS_1.Int T.toTopStruct B
      have hIAop : PRE_TOPC.isOpen T.toTopStruct IA := TOPS_1.Int_isOpen hT A
      have hIBop : PRE_TOPC.isOpen T.toTopStruct IB := TOPS_1.Int_isOpen hT B
      have hRrect : ZFMISC_1.product IA IB ∈ BORSUK_1.prodRects T.toTopStruct T.toTopStruct :=
        (BORSUK_1.mem_prodRects hT hT).mpr ⟨IA, IB, hIAop, hIBop, rfl⟩
      have hRsub : ZFMISC_1.product IA IB ⊆ Pre := by
        intro q hq
        obtain ⟨x, y, hxIA, hyIB, rfl⟩ := (ZFMISC_1.def2 IA IB q).mp hq
        have hxA : x ∈ A := TOPS_1.th16 hAnb.1 x hxIA
        have hyB : y ∈ B := TOPS_1.th16 hBnb.1 y hyIB
        have hxT : x ∈ T.carrier := hAnb.1 x hxA
        have hyT : y ∈ T.carrier := hBnb.1 y hyB
        have hmulW : ALGSTR_0.mul T.toMultMagma x y ∈ W :=
          hABsub _ ((GROUP_2.th8 hTne).mpr ⟨x, y, hxT, hyT, rfl, hxA, hyB⟩)
        exact (invimage_mem_iff hfun).mpr ⟨hdom.symm ▸ ZFMISC_1.th87.mpr ⟨hxT, hyT⟩, hmulW⟩
      exact (TARSKI.def4 F _).mpr ⟨ZFMISC_1.product IA IB, ZFMISC_1.th87.mpr ⟨hAnb.2, hBnb.2⟩,
        (AXIOMS.sep_iff _ _ _).mpr ⟨hRrect, hRsub⟩⟩
    · intro p hp
      obtain ⟨R, hpR, hRF⟩ := (TARSKI.def4 F p).mp hp
      exact ((AXIOMS.sep_iff _ _ R).mp hRF).2 p hpR
  exact (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr hPreSub, F, hFsub, hPreEq⟩

/-- TOPGRP_1:39: In an UnContinuous TopGroup, every neighborhood W of a" contains A" for some open neighborhood A of a. -/
theorem th39 {T : TopGrStr.{u}} (hTG : isTopGroup T) (hUn : isUnContinuous T)
    {a W : TarskiSet.{u}} (ha : a ∈ T.carrier)
    (hW : CONNSP_2.isNeighborhoodOfPoint T.toTopStruct (GROUP_1.invG T.toMultMagma a) W) :
    ∃ A, PRE_TOPC.isOpen T.toTopStruct A ∧ CONNSP_2.isNeighborhoodOfPoint T.toTopStruct a A ∧
      GROUP_2.setInv T.toMultMagma A ⊆ W := by
  have hT := hTG.1
  have hG := hTG.2
  have hTne : T.carrier ≠ (∅ : TarskiSet.{u}) := hG.1
  have hfn := GROUP_1.inverseOp_isUnOp (G := T.toMultMagma) hTne
  let U := TOPS_1.Int T.toTopStruct W
  have hUop : PRE_TOPC.isOpen T.toTopStruct U := TOPS_1.Int_isOpen hT W
  have hUsub : U ⊆ T.carrier := TOPS_1.Int_isSubset T.toTopStruct W
  let A := GROUP_2.setInv T.toMultMagma U
  have hAeq : A = RELAT_1.invimage (GROUP_1.inverseOp T.toMultMagma) U := (th11 hG hTne).symm
  have hAop : PRE_TOPC.isOpen T.toTopStruct A := by
    rw [hAeq]; exact (open_iff_preimage_open hTne hfn).mp hUn U hUsub hUop
  have hAsub : A ⊆ T.carrier := subset_of_isOpen hAop
  have haA : a ∈ A := (th7 hG ha).mpr hW.2
  have hAnb : CONNSP_2.isNeighborhoodOfPoint T.toTopStruct a A :=
    ⟨hAsub, by rw [(TOPS_1.th23 hT hAsub).1 hAop]; exact haA⟩
  have hAinvSub : GROUP_2.setInv T.toMultMagma A ⊆ W := by
    intro x hx
    have hxG := GROUP_2.setInv_sub T.toMultMagma A x hx
    have hxiA := (th7 hG hxG).mp hx
    have hxU := (th7 hG (inv_mem hTne x)).mp hxiA
    rw [inv_inv hG hxG] at hxU
    exact TOPS_1.th16 hW.1 x hxU
  exact ⟨A, hAop, hAnb, hAinvSub⟩

/-- TOPGRP_1:40: Converse of Th39 — neighborhood criterion for `UnContinuous`. -/
theorem th40 {T : TopGrStr.{u}} (hTG : isTopGroup T)
    (hcrit : ∀ a W, a ∈ T.carrier →
      CONNSP_2.isNeighborhoodOfPoint T.toTopStruct (GROUP_1.invG T.toMultMagma a) W →
      ∃ A, CONNSP_2.isNeighborhoodOfPoint T.toTopStruct a A ∧ GROUP_2.setInv T.toMultMagma A ⊆ W) :
    isUnContinuous T := by
  have hT := hTG.1
  have hG := hTG.2
  have hTne : T.carrier ≠ (∅ : TarskiSet.{u}) := hG.1
  have hfn := GROUP_1.inverseOp_isUnOp (G := T.toMultMagma) hTne
  refine (open_iff_preimage_open hTne hfn).mpr fun W hW hWop => ?_
  rw [th11 hG hTne]
  have hSub : GROUP_2.setInv T.toMultMagma W ⊆ T.carrier := GROUP_2.setInv_sub T.toMultMagma W
  have hEq : GROUP_2.setInv T.toMultMagma W = TOPS_1.Int T.toTopStruct (GROUP_2.setInv T.toMultMagma W) := by
    apply subset_antisymm
    · intro a ha
      have haG := hSub a ha
      have haiW : GROUP_1.invG T.toMultMagma a ∈ W := (th7 hG haG).mp ha
      have hWnb : CONNSP_2.isNeighborhoodOfPoint T.toTopStruct (GROUP_1.invG T.toMultMagma a) W :=
        ⟨hW, by rw [(TOPS_1.th23 hT hW).1 hWop]; exact haiW⟩
      obtain ⟨A, hAnb, hAinvW⟩ := hcrit a W haG hWnb
      have hAsubW : A ⊆ GROUP_2.setInv T.toMultMagma W := by
        intro x hxA
        have hxG := hAnb.1 x hxA
        exact (th7 hG hxG).mpr (hAinvW _ ((th7 hG (inv_mem hTne x)).mpr (by rwa [inv_inv hG hxG])))
      exact TOPS_1.th19 hAsubW a hAnb.2
    · exact TOPS_1.th16 hSub
  rw [hEq]; exact TOPS_1.Int_isOpen hT _

/-- TOPGRP_1:41: In a TopologicalGroup, every neighborhood W of a*(b") contains A*(B")
for some open neighborhoods A of a and B of b. -/
theorem th41 {T : TopGrStr.{u}} (hTG : isTopologicalGroup T)
    {a b W : TarskiSet.{u}} (ha : a ∈ T.carrier) (hb : b ∈ T.carrier)
    (hW : CONNSP_2.isNeighborhoodOfPoint T.toTopStruct
      (ALGSTR_0.mul T.toMultMagma a (GROUP_1.invG T.toMultMagma b)) W) :
    ∃ A B, PRE_TOPC.isOpen T.toTopStruct A ∧ CONNSP_2.isNeighborhoodOfPoint T.toTopStruct a A ∧
      PRE_TOPC.isOpen T.toTopStruct B ∧ CONNSP_2.isNeighborhoodOfPoint T.toTopStruct b B ∧
      GROUP_2.setMul T.toMultMagma A (GROUP_2.setInv T.toMultMagma B) ⊆ W := by
  have hTne : T.carrier ≠ (∅ : TarskiSet.{u}) := hTG.1.2.1
  have hbi : GROUP_1.invG T.toMultMagma b ∈ T.carrier := inv_mem hTne b
  obtain ⟨A, C, hAop, hAnb, _hCop, hCnb, hACsub⟩ := th37 hTG.1.1 hTne hTG.2.2 ha hbi hW
  obtain ⟨B, hBop, hBnb, hBinvSub⟩ := th39 hTG.1 hTG.2.1 hb hCnb
  exact ⟨A, B, hAop, hAnb, hBop, hBnb,
    fun x hx => hACsub x (th4 hTne (fun _ h => h) hBinvSub x hx)⟩

/-- TOPGRP_1:42: Converse of Th41 — combined neighborhood criterion for `TopologicalGroup`. -/
theorem th42 {T : TopGrStr.{u}} (hTG : isTopGroup T)
    (hcrit : ∀ a b W, a ∈ T.carrier → b ∈ T.carrier →
      CONNSP_2.isNeighborhoodOfPoint T.toTopStruct
        (ALGSTR_0.mul T.toMultMagma a (GROUP_1.invG T.toMultMagma b)) W →
      ∃ A B, CONNSP_2.isNeighborhoodOfPoint T.toTopStruct a A ∧
        CONNSP_2.isNeighborhoodOfPoint T.toTopStruct b B ∧
        GROUP_2.setMul T.toMultMagma A (GROUP_2.setInv T.toMultMagma B) ⊆ W) :
    isTopologicalGroup T := by
  have hT := hTG.1
  have hG := hTG.2
  have hTne : T.carrier ≠ (∅ : TarskiSet.{u}) := hG.1
  have h1G : GROUP_1.oneG T.toMultMagma ∈ T.carrier := GROUP_2.one_mem hTne
  have hUn : isUnContinuous T := by
    refine th40 hTG fun a W ha hW => ?_
    have h1a : ALGSTR_0.mul T.toMultMagma (GROUP_1.oneG T.toMultMagma) (GROUP_1.invG T.toMultMagma a) =
        GROUP_1.invG T.toMultMagma a := one_mul hG (inv_mem hTne a)
    obtain ⟨A1, B, hA1nb, hBnb, hsub⟩ := hcrit (GROUP_1.oneG T.toMultMagma) a W h1G ha (h1a.symm ▸ hW)
    refine ⟨B, hBnb, fun x hx => ?_⟩
    have hxG := GROUP_2.setInv_sub T.toMultMagma B x hx
    have h1A1 : GROUP_1.oneG T.toMultMagma ∈ A1 := TOPS_1.th16 hA1nb.1 _ hA1nb.2
    have hxMul : x ∈ GROUP_2.setMul T.toMultMagma A1 (GROUP_2.setInv T.toMultMagma B) :=
      (GROUP_2.th8 hTne).mpr ⟨GROUP_1.oneG T.toMultMagma, x, h1G, hxG, (one_mul hG hxG).symm, h1A1, hx⟩
    exact hsub x hxMul
  have hBin : isBinContinuous T := by
    refine th38 hT hTne fun a b W ha hb hW => ?_
    have hbi := inv_mem (G := T.toMultMagma) hTne b
    have hab : ALGSTR_0.mul T.toMultMagma a (GROUP_1.invG T.toMultMagma (GROUP_1.invG T.toMultMagma b)) =
        ALGSTR_0.mul T.toMultMagma a b := by rw [inv_inv hG hb]
    obtain ⟨A, C, hAnb, hCnb, hACsub⟩ := hcrit a (GROUP_1.invG T.toMultMagma b) W ha hbi (hab.symm ▸ hW)
    obtain ⟨B, _hBop, hBnb, hBinvSub⟩ := th39 hTG hUn hb hCnb
    -- Wait: th39 gives B with B" ⊆ C, so B ⊆ C"!
    refine ⟨A, B, hAnb, hBnb, fun x hx => ?_⟩
    have hBsubCinv : B ⊆ GROUP_2.setInv T.toMultMagma C := by
      intro y hyB
      have hyG := hBnb.1 y hyB
      have hyiC : GROUP_1.invG T.toMultMagma y ∈ C :=
        hBinvSub _ ((th7 hG (inv_mem hTne y)).mpr (by rwa [inv_inv hG hyG]))
      exact (th7 hG hyG).mpr hyiC
    exact hACsub x (th4 hTne (fun _ h => h) hBsubCinv x hx)
  exact ⟨hTG, hUn, hBin⟩

private theorem leftMult_continuous {G : TopGrStr.{u}} (hTG : isTopGroup G) (hBin : isBinContinuous G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    PRE_TOPC.isContinuous G.toTopStruct G.toTopStruct (leftMult G.toMultMagma a) := by
  have hT := hTG.1
  have hTne : G.carrier ≠ (∅ : TarskiSet.{u}) := hTG.2.1
  have hfn := leftMult_isFunctionOf (G := G.toMultMagma) hTne ha
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hdom : RELAT_1.dom (leftMult G.toMultMagma a) = G.carrier := FUNCT_2.functionOf_dom_eq hfn hTne
  refine (open_iff_preimage_open hTne hfn).mpr fun W hW hWop => ?_
  let Pre := RELAT_1.invimage (leftMult G.toMultMagma a) W
  have hPreSub : Pre ⊆ G.carrier := fun x hx => hdom ▸ ((invimage_mem_iff hfun).mp hx).1
  have hEq : Pre = TOPS_1.Int G.toTopStruct Pre := by
    apply subset_antisymm
    · intro x hx
      have ⟨hxdom, hfxW⟩ := (invimage_mem_iff hfun).mp hx
      have hxG : x ∈ G.carrier := hdom ▸ hxdom
      rw [leftMult_apply hTne ha hxG] at hfxW
      have hWnb : CONNSP_2.isNeighborhoodOfPoint G.toTopStruct (ALGSTR_0.mul G.toMultMagma a x) W :=
        ⟨hW, by rw [(TOPS_1.th23 hT hW).1 hWop]; exact hfxW⟩
      obtain ⟨A, B, _hAop, hAnb, _hBop, hBnb, hABsub⟩ := th37 hT hTne hBin ha hxG hWnb
      have haA : a ∈ A := TOPS_1.th16 hAnb.1 a hAnb.2
      have hBsubPre : B ⊆ Pre := by
        intro y hyB
        have hyG := hBnb.1 y hyB
        have hmulW : ALGSTR_0.mul G.toMultMagma a y ∈ W :=
          hABsub _ ((GROUP_2.th8 hTne).mpr ⟨a, y, ha, hyG, rfl, haA, hyB⟩)
        exact (invimage_mem_iff hfun).mpr ⟨hdom.symm ▸ hyG, by rwa [leftMult_apply hTne ha hyG]⟩
      exact TOPS_1.th19 hBsubPre x hBnb.2
    · exact TOPS_1.th16 hPreSub
  change PRE_TOPC.isOpen G.toTopStruct Pre
  rw [hEq]; exact TOPS_1.Int_isOpen hT Pre

private theorem rightMult_continuous {G : TopGrStr.{u}} (hTG : isTopGroup G) (hBin : isBinContinuous G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    PRE_TOPC.isContinuous G.toTopStruct G.toTopStruct (rightMult G.toMultMagma a) := by
  have hT := hTG.1
  have hTne : G.carrier ≠ (∅ : TarskiSet.{u}) := hTG.2.1
  have hfn := rightMult_isFunctionOf (G := G.toMultMagma) hTne ha
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hdom : RELAT_1.dom (rightMult G.toMultMagma a) = G.carrier := FUNCT_2.functionOf_dom_eq hfn hTne
  refine (open_iff_preimage_open hTne hfn).mpr fun W hW hWop => ?_
  let Pre := RELAT_1.invimage (rightMult G.toMultMagma a) W
  have hPreSub : Pre ⊆ G.carrier := fun x hx => hdom ▸ ((invimage_mem_iff hfun).mp hx).1
  have hEq : Pre = TOPS_1.Int G.toTopStruct Pre := by
    apply subset_antisymm
    · intro x hx
      have ⟨hxdom, hfxW⟩ := (invimage_mem_iff hfun).mp hx
      have hxG : x ∈ G.carrier := hdom ▸ hxdom
      rw [rightMult_apply hTne ha hxG] at hfxW
      have hWnb : CONNSP_2.isNeighborhoodOfPoint G.toTopStruct (ALGSTR_0.mul G.toMultMagma x a) W :=
        ⟨hW, by rw [(TOPS_1.th23 hT hW).1 hWop]; exact hfxW⟩
      obtain ⟨A, B, _hAop, hAnb, _hBop, hBnb, hABsub⟩ := th37 hT hTne hBin hxG ha hWnb
      have haB : a ∈ B := TOPS_1.th16 hBnb.1 a hBnb.2
      have hAsubPre : A ⊆ Pre := by
        intro y hyA
        have hyG := hAnb.1 y hyA
        have hmulW : ALGSTR_0.mul G.toMultMagma y a ∈ W :=
          hABsub _ ((GROUP_2.th8 hTne).mpr ⟨y, a, hyG, ha, rfl, hyA, haB⟩)
        exact (invimage_mem_iff hfun).mpr ⟨hdom.symm ▸ hyG, by rwa [rightMult_apply hTne ha hyG]⟩
      exact TOPS_1.th19 hAsubPre x hAnb.2
    · exact TOPS_1.th16 hPreSub
  change PRE_TOPC.isOpen G.toTopStruct Pre
  rw [hEq]; exact TOPS_1.Int_isOpen hT Pre

/-- TOPGRP_1:43: In a BinContinuous TopGroup, left translation `a*` is a Homeomorphism of G. -/
theorem th43 {G : TopGrStr.{u}} (hTG : isTopGroup G) (hBin : isBinContinuous G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    isHomeomorphismOf G.toTopStruct (leftMult G.toMultMagma a) := by
  have hG := hTG.2
  have hTne : G.carrier ≠ (∅ : TarskiSet.{u}) := hG.1
  have hfn := leftMult_isFunctionOf (G := G.toMultMagma) hTne ha
  have hdom : RELAT_1.dom (leftMult G.toMultMagma a) = G.carrier := FUNCT_2.functionOf_dom_eq hfn hTne
  have hrng := leftMult_onto hG hTne ha
  have hinj := leftMult_isOneToOne hG hTne ha
  have hcont := leftMult_continuous hTG hBin ha
  have hinvcont : PRE_TOPC.isContinuous G.toTopStruct G.toTopStruct (FUNCT_1.inv (leftMult G.toMultMagma a)) := by
    have heq : FUNCT_1.inv (leftMult G.toMultMagma a) = leftMult G.toMultMagma (GROUP_1.invG G.toMultMagma a) :=
      th18 hG hTne ha
    rw [heq]
    exact leftMult_continuous hTG hBin (inv_mem hTne a)
  exact ⟨hfn, hdom, hrng, hinj, hcont, hinvcont⟩

/-- TOPGRP_1:44: In a BinContinuous TopGroup, right translation `*a` is a Homeomorphism of G. -/
theorem th44 {G : TopGrStr.{u}} (hTG : isTopGroup G) (hBin : isBinContinuous G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    isHomeomorphismOf G.toTopStruct (rightMult G.toMultMagma a) := by
  have hG := hTG.2
  have hTne : G.carrier ≠ (∅ : TarskiSet.{u}) := hG.1
  have hfn := rightMult_isFunctionOf (G := G.toMultMagma) hTne ha
  have hdom : RELAT_1.dom (rightMult G.toMultMagma a) = G.carrier := FUNCT_2.functionOf_dom_eq hfn hTne
  have hrng := rightMult_onto hG hTne ha
  have hinj := rightMult_isOneToOne hG hTne ha
  have hcont := rightMult_continuous hTG hBin ha
  have hinvcont : PRE_TOPC.isContinuous G.toTopStruct G.toTopStruct (FUNCT_1.inv (rightMult G.toMultMagma a)) := by
    have heq : FUNCT_1.inv (rightMult G.toMultMagma a) = rightMult G.toMultMagma (GROUP_1.invG G.toMultMagma a) :=
      th19 hG hTne ha
    rw [heq]
    exact rightMult_continuous hTG hBin (inv_mem hTne a)
  exact ⟨hfn, hdom, hrng, hinj, hcont, hinvcont⟩

/-- TOPGRP_1:45: In an UnContinuous TopGroup, `inverse_op G` is a Homeomorphism of G. -/
theorem th45 {G : TopGrStr.{u}} (hTG : isTopGroup G) (hUn : isUnContinuous G) :
    isHomeomorphismOf G.toTopStruct (GROUP_1.inverseOp G.toMultMagma) := by
  have hG := hTG.2
  have hTne : G.carrier ≠ (∅ : TarskiSet.{u}) := hG.1
  have hfn := GROUP_1.inverseOp_isUnOp (G := G.toMultMagma) hTne
  have hdom : RELAT_1.dom (GROUP_1.inverseOp G.toMultMagma) = G.carrier := FUNCT_2.functionOf_dom_eq hfn hTne
  have hrng := th13 hG hTne
  have hinj := th12 hG hTne
  refine ⟨hfn, hdom, hrng, hinj, hUn, ?_⟩
  rw [th14 hG hTne]; exact hUn

/-- Registration: Every BinContinuous TopGroup is homogeneous. -/
theorem binContinuous_isHomogeneous {G : TopGrStr.{u}} (hTG : isTopGroup G) (hBin : isBinContinuous G) :
    isHomogeneous G.toTopStruct := by
  have hG := hTG.2
  have hTne : G.carrier ≠ (∅ : TarskiSet.{u}) := hG.1
  intro p q hp hq
  let a := ALGSTR_0.mul G.toMultMagma q (GROUP_1.invG G.toMultMagma p)
  have ha : a ∈ G.carrier := mul_mem hTne hq (inv_mem hTne p)
  refine ⟨leftMult G.toMultMagma a, th43 hTG hBin ha, ?_⟩
  rw [leftMult_apply hTne ha hp, mul_assoc hG hq (inv_mem hTne p) hp, inv_mul_self hG hp, mul_one hG hq]

/-- TOPGRP_1:46: In a BinContinuous TopGroup, if F is closed then F * a is closed. -/
theorem th46 {G : TopGrStr.{u}} (hTG : isTopGroup G) (hBin : isBinContinuous G)
    {F a : TarskiSet.{u}} (hF : F ⊆ G.carrier) (hFcl : PRE_TOPC.isClosed G.toTopStruct F)
    (ha : a ∈ G.carrier) :
    PRE_TOPC.isClosed G.toTopStruct (GROUP_2.rMul G.toMultMagma F a) := by
  have hG := hTG.2
  have hTne : G.carrier ≠ (∅ : TarskiSet.{u}) := hG.1
  have hhomeo := th44 hTG hBin ha
  have hfinv := TOPS_2.th56 hhomeo
  have hEq : RELAT_1.invimage (FUNCT_1.inv (rightMult G.toMultMagma a)) F = GROUP_2.rMul G.toMultMagma F a := by
    rw [← TOPS_2.th54 (T := G.toOneSorted) (S := G.toOneSorted) hhomeo.1 hhomeo.2.2.2.1]
    exact th17 hTne ha
  rw [← hEq]
  exact hfinv.2.2.2.2.1 F hF hFcl

/-- TOPGRP_1:47: In a BinContinuous TopGroup, if F is closed then a * F is closed. -/
theorem th47 {G : TopGrStr.{u}} (hTG : isTopGroup G) (hBin : isBinContinuous G)
    {F a : TarskiSet.{u}} (hF : F ⊆ G.carrier) (hFcl : PRE_TOPC.isClosed G.toTopStruct F)
    (ha : a ∈ G.carrier) :
    PRE_TOPC.isClosed G.toTopStruct (GROUP_2.lMul G.toMultMagma a F) := by
  have hG := hTG.2
  have hTne : G.carrier ≠ (∅ : TarskiSet.{u}) := hG.1
  have hhomeo := th43 hTG hBin ha
  have hfinv := TOPS_2.th56 hhomeo
  have hEq : RELAT_1.invimage (FUNCT_1.inv (leftMult G.toMultMagma a)) F = GROUP_2.lMul G.toMultMagma a F := by
    rw [← TOPS_2.th54 (T := G.toOneSorted) (S := G.toOneSorted) hhomeo.1 hhomeo.2.2.2.1]
    exact th16 hTne ha
  rw [← hEq]
  exact hfinv.2.2.2.2.1 F hF hFcl

/-- TOPGRP_1:48: In an UnContinuous TopGroup, if F is closed then F" is closed. -/
theorem th48 {G : TopGrStr.{u}} (hTG : isTopGroup G) (hUn : isUnContinuous G)
    {F : TarskiSet.{u}} (hF : F ⊆ G.carrier) (hFcl : PRE_TOPC.isClosed G.toTopStruct F) :
    PRE_TOPC.isClosed G.toTopStruct (GROUP_2.setInv G.toMultMagma F) := by
  rw [← th11 hTG.2 hTG.2.1]
  exact hUn F hF hFcl

/-- TOPGRP_1:49: In a BinContinuous TopGroup, if O is open then O * a is open. -/
theorem th49 {G : TopGrStr.{u}} (hTG : isTopGroup G) (hBin : isBinContinuous G)
    {O a : TarskiSet.{u}} (hO : O ⊆ G.carrier) (hOop : PRE_TOPC.isOpen G.toTopStruct O)
    (ha : a ∈ G.carrier) :
    PRE_TOPC.isOpen G.toTopStruct (GROUP_2.rMul G.toMultMagma O a) := by
  have hTne : G.carrier ≠ (∅ : TarskiSet.{u}) := hTG.2.1
  have hhomeo := th44 hTG hBin ha
  rw [← th17 hTne ha]
  exact ((th25 hTne hTne hhomeo.1).mp hhomeo).2.2.2 O hO |>.mp hOop

/-- TOPGRP_1:50: In a BinContinuous TopGroup, if O is open then a * O is open. -/
theorem th50 {G : TopGrStr.{u}} (hTG : isTopGroup G) (hBin : isBinContinuous G)
    {O a : TarskiSet.{u}} (hO : O ⊆ G.carrier) (hOop : PRE_TOPC.isOpen G.toTopStruct O)
    (ha : a ∈ G.carrier) :
    PRE_TOPC.isOpen G.toTopStruct (GROUP_2.lMul G.toMultMagma a O) := by
  have hTne : G.carrier ≠ (∅ : TarskiSet.{u}) := hTG.2.1
  have hhomeo := th43 hTG hBin ha
  rw [← th16 hTne ha]
  exact ((th25 hTne hTne hhomeo.1).mp hhomeo).2.2.2 O hO |>.mp hOop

/-- TOPGRP_1:51: In an UnContinuous TopGroup, if O is open then O" is open. -/
theorem th51 {G : TopGrStr.{u}} (hTG : isTopGroup G) (hUn : isUnContinuous G)
    {O : TarskiSet.{u}} (hO : O ⊆ G.carrier) (hOop : PRE_TOPC.isOpen G.toTopStruct O) :
    PRE_TOPC.isOpen G.toTopStruct (GROUP_2.setInv G.toMultMagma O) := by
  have hTne : G.carrier ≠ (∅ : TarskiSet.{u}) := hTG.2.1
  have hfn := GROUP_1.inverseOp_isUnOp (G := G.toMultMagma) hTne
  rw [← th11 hTG.2 hTne]
  exact (open_iff_preimage_open hTne hfn).mp hUn O hO hOop

/-- TOPGRP_1:52: In a BinContinuous TopGroup, if O is open then O * A is open. -/
theorem th52 {G : TopGrStr.{u}} (hTG : isTopGroup G) (hBin : isBinContinuous G)
    {A O : TarskiSet.{u}} (hO : O ⊆ G.carrier) (hOop : PRE_TOPC.isOpen G.toTopStruct O) :
    PRE_TOPC.isOpen G.toTopStruct (GROUP_2.setMul G.toMultMagma O A) := by
  have hTne : G.carrier ≠ (∅ : TarskiSet.{u}) := hTG.2.1
  let F := AXIOMS.sep (ZFMISC_1.bool G.carrier) (fun U => ∃ a, a ∈ G.carrier ∧ a ∈ A ∧ U = GROUP_2.rMul G.toMultMagma O a)
  have hFsub : F ⊆ G.topology := fun U hU => by
    obtain ⟨a, haG, _, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hU).2
    exact th49 hTG hBin hO hOop haG
  have hEq : GROUP_2.setMul G.toMultMagma O A = TARSKI.union F := by
    apply TARSKI.extensionality; intro x
    rw [GROUP_2.th8 hTne, TARSKI.def4]
    constructor
    · rintro ⟨o, a, hoG, haG, rfl, hoO, haA⟩
      have hUsub : GROUP_2.rMul G.toMultMagma O a ⊆ G.carrier := subset_of_isOpen (th49 hTG hBin hO hOop haG)
      refine ⟨GROUP_2.rMul G.toMultMagma O a, (GROUP_2.th28 hTne haG).mpr ⟨o, hoG, rfl, hoO⟩,
        (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr hUsub, a, haG, haA, rfl⟩⟩
    · rintro ⟨U, hxU, hUF⟩
      obtain ⟨a, haG, haA, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hUF).2
      obtain ⟨o, hoG, rfl, hoO⟩ := (GROUP_2.th28 hTne haG).mp hxU
      exact ⟨o, a, hoG, haG, rfl, hoO, haA⟩
  rw [hEq]
  exact hTG.1.2.1 F (fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1) hFsub

/-- TOPGRP_1:53: In a BinContinuous TopGroup, if O is open then A * O is open. -/
theorem th53 {G : TopGrStr.{u}} (hTG : isTopGroup G) (hBin : isBinContinuous G)
    {A O : TarskiSet.{u}} (hO : O ⊆ G.carrier) (hOop : PRE_TOPC.isOpen G.toTopStruct O) :
    PRE_TOPC.isOpen G.toTopStruct (GROUP_2.setMul G.toMultMagma A O) := by
  have hTne : G.carrier ≠ (∅ : TarskiSet.{u}) := hTG.2.1
  let F := AXIOMS.sep (ZFMISC_1.bool G.carrier) (fun U => ∃ a, a ∈ G.carrier ∧ a ∈ A ∧ U = GROUP_2.lMul G.toMultMagma a O)
  have hFsub : F ⊆ G.topology := fun U hU => by
    obtain ⟨a, haG, _, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hU).2
    exact th50 hTG hBin hO hOop haG
  have hEq : GROUP_2.setMul G.toMultMagma A O = TARSKI.union F := by
    apply TARSKI.extensionality; intro x
    rw [GROUP_2.th8 hTne, TARSKI.def4]
    constructor
    · rintro ⟨a, o, haG, hoG, rfl, haA, hoO⟩
      have hUsub : GROUP_2.lMul G.toMultMagma a O ⊆ G.carrier := subset_of_isOpen (th50 hTG hBin hO hOop haG)
      refine ⟨GROUP_2.lMul G.toMultMagma a O, (GROUP_2.th27 hTne haG).mpr ⟨o, hoG, rfl, hoO⟩,
        (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr hUsub, a, haG, haA, rfl⟩⟩
    · rintro ⟨U, hxU, hUF⟩
      obtain ⟨a, haG, haA, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hUF).2
      obtain ⟨o, hoG, rfl, hoO⟩ := (GROUP_2.th27 hTne haG).mp hxU
      exact ⟨a, o, haG, hoG, rfl, haA, hoO⟩
  rw [hEq]
  exact hTG.1.2.1 F (fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1) hFsub

/-- TOPGRP_1:54: In an UnContinuous TopGroup, if A is a neighborhood of a then A" is a neighborhood of a". -/
theorem th54 {G : TopGrStr.{u}} (hTG : isTopGroup G) (hUn : isUnContinuous G)
    {a A : TarskiSet.{u}} (ha : a ∈ G.carrier)
    (hA : CONNSP_2.isNeighborhoodOfPoint G.toTopStruct a A) :
    CONNSP_2.isNeighborhoodOfPoint G.toTopStruct (GROUP_1.invG G.toMultMagma a) (GROUP_2.setInv G.toMultMagma A) := by
  have hT := hTG.1
  have hG := hTG.2
  have hTne : G.carrier ≠ (∅ : TarskiSet.{u}) := hG.1
  let U := TOPS_1.Int G.toTopStruct A
  have hUop : PRE_TOPC.isOpen G.toTopStruct U := TOPS_1.Int_isOpen hT A
  have hUsub : U ⊆ G.carrier := TOPS_1.Int_isSubset G.toTopStruct A
  have hUinvOp : PRE_TOPC.isOpen G.toTopStruct (GROUP_2.setInv G.toMultMagma U) := th51 hTG hUn hUsub hUop
  have hUinvSub : GROUP_2.setInv G.toMultMagma U ⊆ G.carrier := subset_of_isOpen hUinvOp
  have hUinvSubA : GROUP_2.setInv G.toMultMagma U ⊆ GROUP_2.setInv G.toMultMagma A :=
    lm1 hTne (TOPS_1.th16 hA.1)
  have haiUinv : GROUP_1.invG G.toMultMagma a ∈ GROUP_2.setInv G.toMultMagma U :=
    (th7 hG (inv_mem (G := G.toMultMagma) hTne a)).mpr (by rw [inv_inv hG ha]; exact hA.2)
  refine ⟨GROUP_2.setInv_sub G.toMultMagma A, ?_⟩
  have hIntUinv : TOPS_1.Int G.toTopStruct (GROUP_2.setInv G.toMultMagma U) = GROUP_2.setInv G.toMultMagma U :=
    (TOPS_1.th23 hT hUinvSub).1 hUinvOp
  exact TOPS_1.th19 hUinvSubA _ (hIntUinv.symm ▸ haiUinv)

/-- TOPGRP_1:55: In a TopologicalGroup, for a neighborhood A of a*a" (= 1_G) there is an open
neighborhood B of a with B * B" ⊆ A. -/
theorem th55 {G : TopGrStr.{u}} (hTG : isTopologicalGroup G)
    {a A : TarskiSet.{u}} (ha : a ∈ G.carrier)
    (hA : CONNSP_2.isNeighborhoodOfPoint G.toTopStruct
      (ALGSTR_0.mul G.toMultMagma a (GROUP_1.invG G.toMultMagma a)) A) :
    ∃ B, PRE_TOPC.isOpen G.toTopStruct B ∧ CONNSP_2.isNeighborhoodOfPoint G.toTopStruct a B ∧
      GROUP_2.setMul G.toMultMagma B (GROUP_2.setInv G.toMultMagma B) ⊆ A := by
  have hT := hTG.1.1
  have hTne : G.carrier ≠ (∅ : TarskiSet.{u}) := hTG.1.2.1
  obtain ⟨B1, B2, hB1op, hB1nb, hB2op, hB2nb, hsub⟩ := th41 hTG ha ha hA
  let B := B1 ∩ B2
  have hBop : PRE_TOPC.isOpen G.toTopStruct B :=
    hT.2.2 B1 B2 hB1nb.1 hB2nb.1 hB1op hB2op
  have hBsub : B ⊆ G.carrier := subset_of_isOpen hBop
  have haB : a ∈ B := mem_binter_iff.mpr ⟨TOPS_1.th16 hB1nb.1 a hB1nb.2, TOPS_1.th16 hB2nb.1 a hB2nb.2⟩
  have hBnb : CONNSP_2.isNeighborhoodOfPoint G.toTopStruct a B :=
    ⟨hBsub, by rw [(TOPS_1.th23 hT hBsub).1 hBop]; exact haB⟩
  have hBBsub : GROUP_2.setMul G.toMultMagma B (GROUP_2.setInv G.toMultMagma B) ⊆ A := by
    intro x hx
    have hBsub1 : B ⊆ B1 := fun z hz => (mem_binter_iff.mp hz).1
    have hBsub2 : B ⊆ B2 := fun z hz => (mem_binter_iff.mp hz).2
    exact hsub x (th4 hTne hBsub1 (lm1 hTne hBsub2) x hx)
  exact ⟨B, hBop, hBnb, hBBsub⟩

/-- TOPGRP_1:56: In an UnContinuous TopGroup, if A is dense then A" is dense. -/
theorem th56 {G : TopGrStr.{u}} (hTG : isTopGroup G) (hUn : isUnContinuous G)
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier) (hAdense : TOPS_1.isDense G.toTopStruct A) :
    TOPS_1.isDense G.toTopStruct (GROUP_2.setInv G.toMultMagma A) := by
  have hTne : G.carrier ≠ (∅ : TarskiSet.{u}) := hTG.2.1
  rw [← th10 hTne]
  exact th28 hTG.1 hTG.1 hTne hTne hA hAdense (th45 hTG hUn)

/-- TOPGRP_1:57: In a BinContinuous TopGroup, if A is dense then a * A is dense. -/
theorem th57 {G : TopGrStr.{u}} (hTG : isTopGroup G) (hBin : isBinContinuous G)
    {A a : TarskiSet.{u}} (hA : A ⊆ G.carrier) (hAdense : TOPS_1.isDense G.toTopStruct A)
    (ha : a ∈ G.carrier) :
    TOPS_1.isDense G.toTopStruct (GROUP_2.lMul G.toMultMagma a A) := by
  have hTne : G.carrier ≠ (∅ : TarskiSet.{u}) := hTG.2.1
  rw [← th16 hTne ha]
  exact th28 hTG.1 hTG.1 hTne hTne hA hAdense (th43 hTG hBin ha)

/-- TOPGRP_1:58: In a BinContinuous TopGroup, if A is dense then A * a is dense. -/
theorem th58 {G : TopGrStr.{u}} (hTG : isTopGroup G) (hBin : isBinContinuous G)
    {A a : TarskiSet.{u}} (hA : A ⊆ G.carrier) (hAdense : TOPS_1.isDense G.toTopStruct A)
    (ha : a ∈ G.carrier) :
    TOPS_1.isDense G.toTopStruct (GROUP_2.rMul G.toMultMagma A a) := by
  have hTne : G.carrier ≠ (∅ : TarskiSet.{u}) := hTG.2.1
  rw [← th17 hTne ha]
  exact th28 hTG.1 hTG.1 hTne hTne hA hAdense (th44 hTG hBin ha)

/-- TOPGRP_1:59: If B is a local basis at 1_G and M is dense in a TopologicalGroup G,
then { V * x | V ∈ B, x ∈ M } is a Basis of G. -/
theorem th59 {G : TopGrStr.{u}} (hTG : isTopologicalGroup G)
    {B M : TarskiSet.{u}}
    (hB : YELLOW_8.isBasisAt G.toTopStruct (GROUP_1.oneG G.toMultMagma) B)
    (hM : M ⊆ G.carrier) (hMdense : TOPS_1.isDense G.toTopStruct M) :
    CANTOR_1.isBasis G.toTopStruct
      (AXIOMS.sep (ZFMISC_1.bool G.carrier)
        (fun U => ∃ V x, V ∈ B ∧ x ∈ M ∧ U = GROUP_2.rMul G.toMultMagma V x)) := by
  have hT := hTG.1.1
  have hG := hTG.1.2
  have hTne : G.carrier ≠ (∅ : TarskiSet.{u}) := hG.1
  have h1G : GROUP_1.oneG G.toMultMagma ∈ G.carrier := GROUP_2.one_mem hTne
  let P := AXIOMS.sep (ZFMISC_1.bool G.carrier)
    (fun U => ∃ V x, V ∈ B ∧ x ∈ M ∧ U = GROUP_2.rMul G.toMultMagma V x)
  have hPbool : P ⊆ ZFMISC_1.bool G.carrier := fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1
  have hPtop : P ⊆ G.topology := fun U hU => by
    obtain ⟨V, x, hVB, hxM, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hU).2
    have hVop := (YELLOW_8.th12 hB hVB).1
    exact th49 hTG.1 hTG.2.2 (subset_of_isOpen hVop) hVop (hM x hxM)
  refine ⟨hPbool, hPtop, fun O hOop => ?_⟩
  have hOsub : O ⊆ G.carrier := subset_of_isOpen hOop
  let Y := AXIOMS.sep P (fun U => U ⊆ O)
  refine (CANTOR_1.def1 hPbool).mpr ⟨Y, fun U hU => hPbool U ((AXIOMS.sep_iff _ _ U).mp hU).1,
    fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1, ?_⟩
  apply subset_antisymm
  · intro g hgO
    have hgG := hOsub g hgO
    have hgiG := inv_mem (G := G.toMultMagma) hTne g
    let Og := GROUP_2.rMul G.toMultMagma O (GROUP_1.invG G.toMultMagma g)
    have hOgOp : PRE_TOPC.isOpen G.toTopStruct Og := th49 hTG.1 hTG.2.2 hOsub hOop hgiG
    have hOgSub : Og ⊆ G.carrier := subset_of_isOpen hOgOp
    have h1Og : GROUP_1.oneG G.toMultMagma ∈ Og :=
      (GROUP_2.th28 hTne hgiG).mpr ⟨g, hgG, (mul_inv_self hG hgG).symm, hgO⟩
    have hOgNb : CONNSP_2.isNeighborhoodOfPoint G.toTopStruct
        (ALGSTR_0.mul G.toMultMagma (GROUP_1.oneG G.toMultMagma) (GROUP_1.oneG G.toMultMagma)) Og := by
      rw [mul_one hG h1G]
      exact ⟨hOgSub, by rw [(TOPS_1.th23 hT hOgSub).1 hOgOp]; exact h1Og⟩
    obtain ⟨A1, A2, hA1op, hA1nb, hA2op, hA2nb, hA12sub⟩ := th37 hT hTne hTG.2.2 h1G h1G hOgNb
    let A0 := A1 ∩ A2
    have hA0op : PRE_TOPC.isOpen G.toTopStruct A0 := hT.2.2 A1 A2 hA1nb.1 hA2nb.1 hA1op hA2op
    have hA0sub : A0 ⊆ G.carrier := subset_of_isOpen hA0op
    have hA0invOp : PRE_TOPC.isOpen G.toTopStruct (GROUP_2.setInv G.toMultMagma A0) :=
      th51 hTG.1 hTG.2.1 hA0sub hA0op
    let A := A0 ∩ GROUP_2.setInv G.toMultMagma A0
    have hAop : PRE_TOPC.isOpen G.toTopStruct A :=
      hT.2.2 A0 (GROUP_2.setInv G.toMultMagma A0) hA0sub (subset_of_isOpen hA0invOp) hA0op hA0invOp
    have hAsub : A ⊆ G.carrier := subset_of_isOpen hAop
    have h1A0 : GROUP_1.oneG G.toMultMagma ∈ A0 :=
      mem_binter_iff.mpr ⟨TOPS_1.th16 hA1nb.1 _ hA1nb.2, TOPS_1.th16 hA2nb.1 _ hA2nb.2⟩
    have h1A : GROUP_1.oneG G.toMultMagma ∈ A :=
      mem_binter_iff.mpr ⟨h1A0, (th7 hG h1G).mpr (by rwa [GROUP_2.inv_one hG])⟩
    obtain ⟨V, hVB, hVA⟩ := YELLOW_8.th13 hB hAsub h1A hAop
    have ⟨hVop, h1V⟩ := YELLOW_8.th12 hB hVB
    have hVsub : V ⊆ G.carrier := subset_of_isOpen hVop
    -- V" * g is an open neighborhood of g, so it meets M
    let W := GROUP_2.rMul G.toMultMagma (GROUP_2.setInv G.toMultMagma V) g
    have hVinvOp : PRE_TOPC.isOpen G.toTopStruct (GROUP_2.setInv G.toMultMagma V) := th51 hTG.1 hTG.2.1 hVsub hVop
    have hWop : PRE_TOPC.isOpen G.toTopStruct W := th49 hTG.1 hTG.2.2 (subset_of_isOpen hVinvOp) hVinvOp hgG
    have hWsub : W ⊆ G.carrier := subset_of_isOpen hWop
    have hgW : g ∈ W := (GROUP_2.th28 hTne hgG).mpr
      ⟨GROUP_1.oneG G.toMultMagma, h1G, (one_mul hG hgG).symm,
       (th7 hG h1G).mpr (by rwa [GROUP_2.inv_one hG])⟩
    have hWne : W ≠ (∅ : TarskiSet.{u}) := fun he => not_mem_empty g (he ▸ hgW)
    have hNotMiss := (TOPS_1.th45 hT).mp hMdense W hWsub hWne hWop
    obtain ⟨x, hxMW⟩ := nonempty_exists hNotMiss
    have ⟨hxM, hxW⟩ := mem_binter_iff.mp hxMW
    have hxG := hM x hxM
    obtain ⟨vi, hviG, hxg, hviVinv⟩ := (GROUP_2.th28 hTne hgG).mp hxW
    have hvV : GROUP_1.invG G.toMultMagma vi ∈ V := (th7 hG hviG).mp hviVinv
    have hvG := inv_mem (G := G.toMultMagma) hTne vi
    -- g = (vi") * x ∈ V * x
    have hgVx : g ∈ GROUP_2.rMul G.toMultMagma V x := by
      refine (GROUP_2.th28 hTne hxG).mpr ⟨GROUP_1.invG G.toMultMagma vi, hvG, ?_, hvV⟩
      rw [hxg, ← mul_assoc hG hvG hviG hgG, inv_mul_self hG hviG, one_mul hG hgG]
    -- V * x ⊆ O
    have hVxSubO : GROUP_2.rMul G.toMultMagma V x ⊆ O := by
      intro z hz
      obtain ⟨v2, hv2G, rfl, hv2V⟩ := (GROUP_2.th28 hTne hxG).mp hz
      have hv2A1 : v2 ∈ A1 := (mem_binter_iff.mp (mem_binter_iff.mp (hVA v2 hv2V)).1).1
      have hviA2 : vi ∈ A2 := by
        have hvvA := hVA _ hvV
        have hviA0 : vi ∈ A0 := by
          have h1 := (th7 hG hvG).mp (mem_binter_iff.mp hvvA).2
          rwa [inv_inv hG hviG] at h1
        exact (mem_binter_iff.mp hviA0).2
      have hv2viOg : ALGSTR_0.mul G.toMultMagma v2 vi ∈ Og :=
        hA12sub _ ((GROUP_2.th8 hTne).mpr ⟨v2, vi, hv2G, hviG, rfl, hv2A1, hviA2⟩)
      obtain ⟨o, hoG, heo, hoO⟩ := (GROUP_2.th28 hTne hgiG).mp hv2viOg
      have hzeq : ALGSTR_0.mul G.toMultMagma v2 x = o := by
        rw [hxg, ← mul_assoc hG hv2G hviG hgG, heo, mul_assoc hG hoG hgiG hgG, inv_mul_self hG hgG, mul_one hG hoG]
      rwa [hzeq]
    exact (TARSKI.def4 Y g).mpr ⟨GROUP_2.rMul G.toMultMagma V x, hgVx,
      (AXIOMS.sep_iff _ _ _).mpr ⟨(AXIOMS.sep_iff _ _ _).mpr
        ⟨mem_bool_iff.mpr (subset_of_isOpen (th49 hTG.1 hTG.2.2 hVsub hVop hxG)), V, x, hVB, hxM, rfl⟩,
        hVxSubO⟩⟩
  · intro g hg
    obtain ⟨U, hgU, hUY⟩ := (TARSKI.def4 Y g).mp hg
    exact ((AXIOMS.sep_iff _ _ U).mp hUY).2 g hgU

/-- TOPGRP_1:60: Every TopologicalGroup is regular. -/
theorem th60 {G : TopGrStr.{u}} (hTG : isTopologicalGroup G) :
    PRE_TOPC.isRegular G.toTopStruct := by
  have hT := hTG.1.1
  have hG := hTG.1.2
  have hTne : G.carrier ≠ (∅ : TarskiSet.{u}) := hG.1
  have h1G : GROUP_1.oneG G.toMultMagma ∈ G.carrier := GROUP_2.one_mem hTne
  refine th36 hT hTne (binContinuous_isHomogeneous hTG.1 hTG.2.2) ⟨GROUP_1.oneG G.toMultMagma, h1G, ?_⟩
  intro A hA hAop h1A
  have hAnb : CONNSP_2.isNeighborhoodOfPoint G.toTopStruct
      (ALGSTR_0.mul G.toMultMagma (GROUP_1.oneG G.toMultMagma) (GROUP_1.invG G.toMultMagma (GROUP_1.oneG G.toMultMagma))) A := by
    rw [GROUP_2.inv_one hG, mul_one hG h1G]
    exact ⟨hA, by rw [(TOPS_1.th23 hT hA).1 hAop]; exact h1A⟩
  obtain ⟨B, hBop, hBnb, hBBsub⟩ := th55 hTG h1G hAnb
  refine ⟨B, hBnb.1, TOPS_1.th16 hBnb.1 _ hBnb.2, hBop, ?_⟩
  intro x hxClB
  have hxG := PRE_TOPC.Cl_isSubset G.toTopStruct B x hxClB
  let xB := GROUP_2.lMul G.toMultMagma x B
  have hxBOp : PRE_TOPC.isOpen G.toTopStruct xB := th50 hTG.1 hTG.2.2 hBnb.1 hBop hxG
  have hxBSub : xB ⊆ G.carrier := subset_of_isOpen hxBOp
  have hxxB : x ∈ xB := (GROUP_2.th27 hTne hxG).mpr
    ⟨GROUP_1.oneG G.toMultMagma, h1G, (mul_one hG hxG).symm, TOPS_1.th16 hBnb.1 _ hBnb.2⟩
  have hNotMiss := (PRE_TOPC.def7 hxG).mp hxClB xB hxBSub hxBOp hxxB
  obtain ⟨y, hy⟩ := nonempty_exists hNotMiss
  have ⟨hyB, hyxB⟩ := mem_binter_iff.mp hy
  obtain ⟨b, hbG, hyxb, hbB⟩ := (GROUP_2.th27 hTne hxG).mp hyxB
  have hyG := hBnb.1 y hyB
  have hbiG := inv_mem (G := G.toMultMagma) hTne b
  have hbiBinv : GROUP_1.invG G.toMultMagma b ∈ GROUP_2.setInv G.toMultMagma B :=
    (th7 hG hbiG).mpr (by rwa [inv_inv hG hbG])
  have hxeq : x = ALGSTR_0.mul G.toMultMagma y (GROUP_1.invG G.toMultMagma b) := by
    rw [hyxb, mul_assoc hG hxG hbG hbiG, mul_inv_self hG hbG, mul_one hG hxG]
  exact hBBsub x ((GROUP_2.th8 hTne).mpr ⟨y, GROUP_1.invG G.toMultMagma b, hyG, hbiG, hxeq, hyB, hbiBinv⟩)

/-- TOPGRP_1:61: On an empty TopStruct T, any Function of T, T is being_homeomorphism. -/
theorem th61 {T : PRE_TOPC.TopStruct.{u}} (hTe : T.carrier = (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f T.carrier T.carrier) :
    TOPS_2.isHomeomorphism T T f :=
  lm2 hTe hf

end TOPGRP_1
