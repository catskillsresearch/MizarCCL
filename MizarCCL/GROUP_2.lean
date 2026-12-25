module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.ENUMSET1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.BINOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.FINSET_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XXREAL_0
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.GROUP_1

/-!
# GROUP_2 — Subgroups and Cosets of Subgroups

Faithful translation of Mizar MML `GROUP_2` (Wojciech A. Trybulec).
Covers subset inverses and products (`Def1`–`Def4`, `th1`–`th38`), subgroups
(`Def5`, `th39`–`th62`), trivial/full subgroups and subgroup intersection
(`Def7`–`Def11`, `th63`–`th93`), subset-subgroup and coset products
(`Def12`–`Def14`, `th94`–`th133`), coset families, index, and Lagrange's theorem
(`Def15`–`Def18`, `th134`–`th156`).
-/

@[expose] public section

namespace GROUP_2

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infix:50 " ≤ᵉ " => XXREAL_0.le

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem mem_elem {M : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}}
    (hx : x ∈ M.carrier) : STRUCT_0.isElement x M :=
  SUBSET_1.isElement_of hx

private theorem elem_mem {M : STRUCT_0.OneSorted.{u}} (hne : M.carrier ≠ ∅)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x M) : x ∈ M.carrier :=
  SUBSET_1.isElement_mem (fun h => hne (XBOOLE_0.empty_eq h)) hx

theorem one_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) :
    GROUP_1.oneG G ∈ G.carrier :=
  elem_mem hne (GROUP_1.oneG_isElement G)

private theorem mul_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    {x y : TarskiSet.{u}} (hx : x ∈ G.carrier) (hy : y ∈ G.carrier) :
    ALGSTR_0.mul G x y ∈ G.carrier :=
  elem_mem hne (ALGSTR_0.mul_isElement G (mem_elem hx) (mem_elem hy))

private theorem inv_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    (x : TarskiSet.{u}) :
    GROUP_1.invG G x ∈ G.carrier :=
  elem_mem hne (GROUP_1.invG_isElement G x)

theorem mul_one {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {x : TarskiSet.{u}} (hx : x ∈ G.carrier) :
    ALGSTR_0.mul G x (GROUP_1.oneG G) = x :=
  (GROUP_1.oneG_spec (GROUP_1.isGroupLike_isUnital hG.2.1) (mem_elem hx)).1

private theorem one_mul {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {x : TarskiSet.{u}} (hx : x ∈ G.carrier) :
    ALGSTR_0.mul G (GROUP_1.oneG G) x = x :=
  (GROUP_1.oneG_spec (GROUP_1.isGroupLike_isUnital hG.2.1) (mem_elem hx)).2

private theorem mul_inv_self {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {x : TarskiSet.{u}} (hx : x ∈ G.carrier) :
    ALGSTR_0.mul G x (GROUP_1.invG G x) = GROUP_1.oneG G :=
  (GROUP_1.invG_spec hG (mem_elem hx)).1

private theorem inv_mul_self {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {x : TarskiSet.{u}} (hx : x ∈ G.carrier) :
    ALGSTR_0.mul G (GROUP_1.invG G x) x = GROUP_1.oneG G :=
  (GROUP_1.invG_spec hG (mem_elem hx)).2

private theorem mul_assoc {G : ALGSTR_0.MultMagma.{u}} (hass : GROUP_1.isAssociative G)
    {x y z : TarskiSet.{u}} (hx : x ∈ G.carrier) (hy : y ∈ G.carrier) (hz : z ∈ G.carrier) :
    ALGSTR_0.mul G (ALGSTR_0.mul G x y) z = ALGSTR_0.mul G x (ALGSTR_0.mul G y z) :=
  hass x y z (mem_elem hx) (mem_elem hy) (mem_elem hz)

private theorem inv_inv {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {x : TarskiSet.{u}} (hx : x ∈ G.carrier) :
    GROUP_1.invG G (GROUP_1.invG G x) = x :=
  GROUP_1.invG_involutive hG (mem_elem hx)

private theorem inv_mul_rev {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {x y : TarskiSet.{u}} (hx : x ∈ G.carrier) (hy : y ∈ G.carrier) :
    GROUP_1.invG G (ALGSTR_0.mul G x y) = ALGSTR_0.mul G (GROUP_1.invG G y) (GROUP_1.invG G x) :=
  GROUP_1.th16 hG (mem_elem hx) (mem_elem hy)

theorem inv_one {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    GROUP_1.invG G (GROUP_1.oneG G) = GROUP_1.oneG G :=
  GROUP_1.th8 hG

private theorem mul_left_cancel {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a x y : TarskiSet.{u}} (ha : a ∈ G.carrier) (hx : x ∈ G.carrier) (hy : y ∈ G.carrier)
    (h : ALGSTR_0.mul G a x = ALGSTR_0.mul G a y) : x = y :=
  GROUP_1.th6 hG (mem_elem ha) (mem_elem hx) (mem_elem hy) (Or.inl h)

private theorem mul_right_cancel {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a x y : TarskiSet.{u}} (ha : a ∈ G.carrier) (hx : x ∈ G.carrier) (hy : y ∈ G.carrier)
    (h : ALGSTR_0.mul G x a = ALGSTR_0.mul G y a) : x = y :=
  GROUP_1.th6 hG (mem_elem ha) (mem_elem hx) (mem_elem hy) (Or.inr h)

private theorem restrict_isFunction {f : TarskiSet.{u}} (A : TarskiSet.{u})
    (hf : FUNCT_1.isFunction f) : FUNCT_1.isFunction (RELAT_1.restrict f A) :=
  ⟨RELAT_1.restrict_isRelation f A, fun x y1 y2 h1 h2 =>
    hf.2 x y1 y2 ((RELAT_1.def11 f A x y1).mp h1).2 ((RELAT_1.def11 f A x y2).mp h2).2⟩

private theorem restrict_apply {f A x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hx : x ∈ RELAT_1.dom f) (hxA : x ∈ A) :
    FUNCT_1.apply (RELAT_1.restrict f A) x = FUNCT_1.apply f x :=
  FUNCT_1.th47 hf.2 ((RELAT_1.th61 (R := f) (X := A)).symm ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hx, hxA⟩)

theorem restrict_mul_binOp {G : ALGSTR_0.MultMagma.{u}}
    (hne : G.carrier ≠ ∅) {D : TarskiSet.{u}} (hDsub : D ⊆ G.carrier)
    (hcl : ∀ x y, x ∈ D → y ∈ D → ALGSTR_0.mul G x y ∈ D) :
    BINOP_1.isBinOp (RELAT_1.restrict G.multF (ZFMISC_1.product D D)) D := by
  have hfn : FUNCT_1.isFunction (RELAT_1.restrict G.multF (ZFMISC_1.product D D)) :=
    restrict_isFunction _ G.multF_binOp.1.1
  have hdomG : RELAT_1.dom G.multF = ZFMISC_1.product G.carrier G.carrier :=
    G.multF_binOp.2.1 hne
  have hsubDom : ZFMISC_1.product D D ⊆ RELAT_1.dom G.multF := by
    rw [hdomG]
    intro p hp
    rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨x, y, hx, hy, rfl⟩
    exact ZFMISC_1.th87.mpr ⟨hDsub x hx, hDsub y hy⟩
  have hdom : RELAT_1.dom (RELAT_1.restrict G.multF (ZFMISC_1.product D D)) =
      ZFMISC_1.product D D := RELAT_1.th62 hsubDom
  have hrel : RELSET_1.isRelationOf (RELAT_1.restrict G.multF (ZFMISC_1.product D D))
      (ZFMISC_1.product D D) D := by
    intro z hz
    rcases hfn.1 z hz with ⟨p, w, rfl⟩
    have hpDD : p ∈ ZFMISC_1.product D D := hdom ▸ (RELAT_1.dom_iff _ p).mpr ⟨w, hz⟩
    rcases (ZFMISC_1.def2 _ _ _).mp hpDD with ⟨x, y, hx, hy, rfl⟩
    have hw : w = ALGSTR_0.mul G x y := by
      have h1 : w = FUNCT_1.apply (RELAT_1.restrict G.multF (ZFMISC_1.product D D)) (TARSKI.pair x y) :=
        (FUNCT_1.def2.1 ((RELAT_1.dom_iff _ _).mpr ⟨w, hz⟩)) |> fun h => hfn.2 _ w _ hz h
      rw [h1, restrict_apply G.multF_binOp.1.1 (hsubDom _ hpDD) hpDD]; rfl
    exact ZFMISC_1.th87.mpr ⟨hpDD, hw ▸ hcl x y hx hy⟩
  exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun hD0 => by
    subst hD0
    apply XBOOLE_0.empty_eq
    rintro ⟨p, hp⟩
    rcases hfn.1 p hp with ⟨q, _, rfl⟩
    have hq : q ∈ ZFMISC_1.product ∅ ∅ := hdom ▸ (RELAT_1.dom_iff _ q).mpr ⟨_, hp⟩
    rcases (ZFMISC_1.def2 _ _ _).mp hq with ⟨x, _, hx, _, _⟩
    exact (XBOOLE_0.empty_iff x).mp hx⟩

private theorem equipotent_of_bij {X Y : TarskiSet.{u}}
    (f : TarskiSet.{u} → TarskiSet.{u})
    (hmem : ∀ x, x ∈ X → f x ∈ Y)
    (hinj : ∀ x1 x2, x1 ∈ X → x2 ∈ X → f x1 = f x2 → x1 = x2)
    (hsurj : ∀ y, y ∈ Y → ∃ x, x ∈ X ∧ f x = y) :
    TARSKI.are_equipotent X Y := by
  rcases FUNCT_1.sch_Lambda X f with ⟨F, hFfn, hFdom, hFapp⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨f x, hmem x hx, hFapp x hx ▸ FUNCT_1.def2.1 (hFdom.symm ▸ hx)⟩
  · intro y hy
    rcases hsurj y hy with ⟨x, hxX, rfl⟩
    exact ⟨x, hxX, hFapp x hxX ▸ FUNCT_1.def2.1 (hFdom.symm ▸ hxX)⟩
  · intro x y z u hxy hzu
    have hxX : x ∈ X := hFdom ▸ (RELAT_1.dom_iff F x).mpr ⟨y, hxy⟩
    have hzX : z ∈ X := hFdom ▸ (RELAT_1.dom_iff F z).mpr ⟨u, hzu⟩
    have hy : y = f x :=
      (hFfn.2 x y (FUNCT_1.apply F x) hxy (FUNCT_1.def2.1 (hFdom.symm ▸ hxX))).trans (hFapp x hxX)
    have hu : u = f z :=
      (hFfn.2 z u (FUNCT_1.apply F z) hzu (FUNCT_1.def2.1 (hFdom.symm ▸ hzX))).trans (hFapp z hzX)
    rw [hy, hu]
    exact ⟨fun h => h ▸ rfl, fun h => hinj x z hxX hzX h⟩

private theorem one_isNat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ := by
    apply TARSKI.extensionality; intro x
    rw [ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    exact ⟨fun h => Or.inr ((TARSKI.def1 _ _).mp h),
      fun h => h.elim (fun h0 => ((XBOOLE_0.empty_iff x).mp h0).elim)
        (fun h0 => (TARSKI.def1 _ _).mpr h0)⟩
  rw [h]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem finite_card_le_of_sub {A B : TarskiSet.{u}}
    (hB : FINSET_1.isFinite B) (hAB : A ⊆ B) :
    CARD_1.card A ≤ᵉ CARD_1.card B := by
  have hA : FINSET_1.isFinite A := FINSET_1.th1 hAB hB
  have hD : FINSET_1.isFinite (B \ A) := FINSET_1.th1 XBOOLE_1.th36 hB
  have hU : A ∪ (B \ A) = B := (XBOOLE_1.th39 (X := A) (Y := B)).trans (XBOOLE_1.th12 hAB)
  have hdisj : XBOOLE_0.misses A (B \ A) := XBOOLE_0.misses_symm XBOOLE_1.th79
  have hadd : CARD_1.card B = CARD_1.card A +ᶜ CARD_1.card (B \ A) := by
    have h := CARD_2.th40 hA hD hdisj
    rwa [hU] at h
  rw [hadd]
  exact NAT_1.th11 (CARD_1.card_finite_mem_omega hA) (CARD_1.card_finite_mem_omega hD)

private theorem finite_sub_eq_of_card_eq {A B : TarskiSet.{u}}
    (hB : FINSET_1.isFinite B) (hAB : A ⊆ B) (hcard : CARD_1.card A = CARD_1.card B) :
    A = B := by
  apply XBOOLE_0.def10.mpr
  refine ⟨hAB, fun x hxB => Classical.byContradiction fun hxA => ?_⟩
  have hA : FINSET_1.isFinite A := FINSET_1.th1 hAB hB
  have hsub : A ∪ TARSKI.singleton x ⊆ B := fun y hy =>
    ((XBOOLE_0.def3 _ _ y).mp hy).elim (hAB y) (fun h => ((TARSKI.def1 x y).mp h) ▸ hxB)
  have hle := finite_card_le_of_sub hB hsub
  rw [CARD_2.th41 hA hxA, hcard] at hle
  have hcB := CARD_1.card_finite_mem_omega hB
  have hlt := (NAT_1.th13 hcB hcB).mpr (XXREAL_0.le_refl (XXREAL_0.real_isExtReal (XREAL_0.natural_isReal hcB)))
  have h1nat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) :=
    one_isNat
  exact hlt.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal (XREAL_0.natural_isReal hcB))
    (XXREAL_0.real_isExtReal (XREAL_0.natural_isReal (NAT_1.add_isNatural hcB h1nat))) hlt.1 hle)

-- ============================================================================
-- Section 1: Subset Inverse and Product (GROUP_2:Def1–Def4, Th1–Th38)
-- ============================================================================

/-- Mizar `GROUP_2:1`: any subset of a finite group is finite. -/
theorem th1 {G : ALGSTR_0.MultMagma.{u}} {A : TarskiSet.{u}}
    (hGfin : FINSET_1.isFinite G.carrier) (hA : A ⊆ G.carrier) :
    FINSET_1.isFinite A :=
  FINSET_1.th1 hA hGfin

/-- Mizar `GROUP_2:def 1`: `A"` — the set of inverses of elements of `A`. -/
noncomputable def setInv (G : ALGSTR_0.MultMagma.{u}) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation G.carrier
    (fun x => ∃ g, g ∈ G.carrier ∧ x = GROUP_1.invG G g ∧ g ∈ A))

theorem setInv_sub (G : ALGSTR_0.MultMagma.{u}) (A : TarskiSet.{u}) :
    setInv G A ⊆ G.carrier := fun x hx =>
  ((Classical.choose_spec (XBOOLE_0.sch_separation G.carrier
    (fun x => ∃ g, g ∈ G.carrier ∧ x = GROUP_1.invG G g ∧ g ∈ A)) x).mp hx).1

/-- Mizar `GROUP_2:2` (`Th2`): `x ∈ A" ↔ ∃ g ∈ G, x = g" ∧ g ∈ A`. -/
theorem th2 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) {A x : TarskiSet.{u}} :
    x ∈ setInv G A ↔ ∃ g, g ∈ G.carrier ∧ x = GROUP_1.invG G g ∧ g ∈ A := by
  have hsp := Classical.choose_spec (XBOOLE_0.sch_separation G.carrier
    (fun x => ∃ g, g ∈ G.carrier ∧ x = GROUP_1.invG G g ∧ g ∈ A)) x
  exact ⟨fun h => (hsp.mp h).2, fun ⟨g, hg, hx, hgA⟩ =>
    hsp.mpr ⟨hx ▸ inv_mem hne g, g, hg, hx, hgA⟩⟩

/-- Mizar `GROUP_2:3`: `{g}" = {g"}`. -/
theorem th3 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) {g : TarskiSet.{u}}
    (hg : g ∈ G.carrier) :
    setInv G (TARSKI.singleton g) = TARSKI.singleton (GROUP_1.invG G g) := by
  apply TARSKI.extensionality; intro x
  rw [th2 hne, TARSKI.def1]
  constructor
  · rintro ⟨h, _, rfl, hh⟩
    rw [(TARSKI.def1 g h).mp hh]
  · rintro rfl
    exact ⟨g, hg, rfl, (TARSKI.def1 g g).mpr rfl⟩

/-- Mizar `GROUP_2:4`: `{g, h}" = {g", h"}`. -/
theorem th4 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) {g h : TarskiSet.{u}}
    (hg : g ∈ G.carrier) (hh : h ∈ G.carrier) :
    setInv G (TARSKI.upair g h) = TARSKI.upair (GROUP_1.invG G g) (GROUP_1.invG G h) := by
  apply TARSKI.extensionality; intro x
  rw [th2 hne, TARSKI.def2]
  constructor
  · rintro ⟨a, _, rfl, ha⟩
    rcases (TARSKI.def2 g h a).mp ha with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨g, hg, rfl, (TARSKI.def2 g h g).mpr (Or.inl rfl)⟩
    · exact ⟨h, hh, rfl, (TARSKI.def2 g h h).mpr (Or.inr rfl)⟩

/-- Mizar `GROUP_2:5`: `∅" = ∅`. -/
theorem th5 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) :
    setInv G ∅ = ∅ := by
  apply XBOOLE_0.empty_eq
  rintro ⟨x, hx⟩
  rcases (th2 hne).mp hx with ⟨g, _, _, hg⟩
  exact (XBOOLE_0.empty_iff g).mp hg

/-- Mizar `GROUP_2:6`: `(the carrier of G)" = the carrier of G`. -/
theorem th6 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    setInv G G.carrier = G.carrier := by
  apply TARSKI.extensionality; intro x
  rw [th2 hG.1]
  refine ⟨fun ⟨_, _, hx, _⟩ => hx ▸ inv_mem hG.1 _, fun hx => ?_⟩
  exact ⟨GROUP_1.invG G x, inv_mem hG.1 x, (inv_inv hG hx).symm, inv_mem hG.1 x⟩

/-- Mizar `GROUP_2:7` (`Th7`): `A ≠ ∅ ↔ A" ≠ ∅` (for `A ⊆ G.carrier`). -/
theorem th7 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier) :
    A ≠ ∅ ↔ setInv G A ≠ ∅ := by
  constructor
  · intro hneA h0
    rcases XBOOLE_0.th7 hneA with ⟨g, hgA⟩
    have hm : GROUP_1.invG G g ∈ setInv G A := (th2 hne).mpr ⟨g, hA g hgA, rfl, hgA⟩
    rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm
  · intro hneI h0
    subst h0; exact hneI (th5 hne)

/-- Mizar `GROUP_2:def 2`: `A * B` — subset product in `G`. -/
noncomputable def setMul (G : ALGSTR_0.MultMagma.{u}) (A B : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation G.carrier
    (fun x => ∃ g h, g ∈ G.carrier ∧ h ∈ G.carrier ∧ x = ALGSTR_0.mul G g h ∧ g ∈ A ∧ h ∈ B))

theorem setMul_sub (G : ALGSTR_0.MultMagma.{u}) (A B : TarskiSet.{u}) :
    setMul G A B ⊆ G.carrier := fun x hx =>
  ((Classical.choose_spec (XBOOLE_0.sch_separation G.carrier
    (fun x => ∃ g h, g ∈ G.carrier ∧ h ∈ G.carrier ∧ x = ALGSTR_0.mul G g h ∧ g ∈ A ∧ h ∈ B)) x).mp hx).1

/-- Mizar `GROUP_2:8` (`Th8`): `x ∈ A * B ↔ ∃ g h ∈ G, x = g * h ∧ g ∈ A ∧ h ∈ B`. -/
theorem th8 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) {A B x : TarskiSet.{u}} :
    x ∈ setMul G A B ↔
      ∃ g h, g ∈ G.carrier ∧ h ∈ G.carrier ∧ x = ALGSTR_0.mul G g h ∧ g ∈ A ∧ h ∈ B := by
  have hsp := Classical.choose_spec (XBOOLE_0.sch_separation G.carrier
    (fun x => ∃ g h, g ∈ G.carrier ∧ h ∈ G.carrier ∧ x = ALGSTR_0.mul G g h ∧ g ∈ A ∧ h ∈ B)) x
  exact ⟨fun h => (hsp.mp h).2, fun ⟨g, h, hg, hh, hx, hgA, hhB⟩ =>
    hsp.mpr ⟨hx ▸ mul_mem hne hg hh, g, h, hg, hh, hx, hgA, hhB⟩⟩

/-- Mizar `GROUP_2:9` (`Th9`): `A ≠ ∅ ∧ B ≠ ∅ ↔ A * B ≠ ∅` (for `A, B ⊆ G.carrier`). -/
theorem th9 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    {A B : TarskiSet.{u}} (hA : A ⊆ G.carrier) (hB : B ⊆ G.carrier) :
    (A ≠ ∅ ∧ B ≠ ∅) ↔ setMul G A B ≠ ∅ := by
  constructor
  · rintro ⟨hneA, hneB⟩ h0
    rcases XBOOLE_0.th7 hneA with ⟨g, hgA⟩
    rcases XBOOLE_0.th7 hneB with ⟨h, hhB⟩
    have hm : ALGSTR_0.mul G g h ∈ setMul G A B :=
      (th8 hne).mpr ⟨g, h, hA g hgA, hB h hhB, rfl, hgA, hhB⟩
    rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm
  · intro hneM
    rcases XBOOLE_0.th7 hneM with ⟨x, hx⟩
    rcases (th8 hne).mp hx with ⟨g, h, _, _, _, hgA, hhB⟩
    exact ⟨fun h0 => (XBOOLE_0.empty_iff g).mp (h0 ▸ hgA),
           fun h0 => (XBOOLE_0.empty_iff h).mp (h0 ▸ hhB)⟩

/-- Mizar `GROUP_2:10` (`Th10`): `G` associative `→ (A * B) * C = A * (B * C)`. -/
theorem th10 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    (hass : GROUP_1.isAssociative G) (A B C : TarskiSet.{u}) :
    setMul G (setMul G A B) C = setMul G A (setMul G B C) := by
  apply TARSKI.extensionality; intro x
  rw [th8 hne, th8 hne]
  constructor
  · rintro ⟨ab, c, _, hc, rfl, hab, hcC⟩
    rcases (th8 hne).mp hab with ⟨a, b, ha, hb, rfl, haA, hbB⟩
    exact ⟨a, ALGSTR_0.mul G b c, ha, mul_mem hne hb hc, mul_assoc hass ha hb hc,
      haA, (th8 hne).mpr ⟨b, c, hb, hc, rfl, hbB, hcC⟩⟩
  · rintro ⟨a, bc, ha, _, rfl, haA, hbc⟩
    rcases (th8 hne).mp hbc with ⟨b, c, hb, hc, rfl, hbB, hcC⟩
    exact ⟨ALGSTR_0.mul G a b, c, mul_mem hne ha hb, hc, (mul_assoc hass ha hb hc).symm,
      (th8 hne).mpr ⟨a, b, ha, hb, rfl, haA, hbB⟩, hcC⟩

/-- Mizar `GROUP_2:11`: `(A * B)" = B" * A"`. -/
theorem th11 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (A B : TarskiSet.{u}) :
    setInv G (setMul G A B) = setMul G (setInv G B) (setInv G A) := by
  apply TARSKI.extensionality; intro x
  rw [th2 hG.1, th8 hG.1]
  constructor
  · rintro ⟨ab, _, rfl, hab⟩
    rcases (th8 hG.1).mp hab with ⟨a, b, ha, hb, rfl, haA, hbB⟩
    exact ⟨GROUP_1.invG G b, GROUP_1.invG G a, inv_mem hG.1 b, inv_mem hG.1 a,
      inv_mul_rev hG ha hb, (th2 hG.1).mpr ⟨b, hb, rfl, hbB⟩, (th2 hG.1).mpr ⟨a, ha, rfl, haA⟩⟩
  · rintro ⟨bi, ai, _, _, rfl, hbi, hai⟩
    rcases (th2 hG.1).mp hbi with ⟨b, hb, rfl, hbB⟩
    rcases (th2 hG.1).mp hai with ⟨a, ha, rfl, haA⟩
    exact ⟨ALGSTR_0.mul G a b, mul_mem hG.1 ha hb, (inv_mul_rev hG ha hb).symm,
      (th8 hG.1).mpr ⟨a, b, ha, hb, rfl, haA, hbB⟩⟩

/-- Mizar `GROUP_2:12`: `A * (B ∪ C) = (A * B) ∪ (A * C)`. -/
theorem th12 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) (A B C : TarskiSet.{u}) :
    setMul G A (B ∪ C) = setMul G A B ∪ setMul G A C := by
  apply TARSKI.extensionality; intro x
  rw [th8 hne, XBOOLE_0.def3, th8 hne, th8 hne]
  constructor
  · rintro ⟨a, d, ha, hd, rfl, haA, hdBC⟩
    rcases (XBOOLE_0.def3 B C d).mp hdBC with hB | hC
    · exact Or.inl ⟨a, d, ha, hd, rfl, haA, hB⟩
    · exact Or.inr ⟨a, d, ha, hd, rfl, haA, hC⟩
  · rintro (⟨a, b, ha, hb, rfl, haA, hbB⟩ | ⟨a, c, ha, hc, rfl, haA, hcC⟩)
    · exact ⟨a, b, ha, hb, rfl, haA, (XBOOLE_0.def3 B C b).mpr (Or.inl hbB)⟩
    · exact ⟨a, c, ha, hc, rfl, haA, (XBOOLE_0.def3 B C c).mpr (Or.inr hcC)⟩

/-- Mizar `GROUP_2:13`: `(A ∪ B) * C = (A * C) ∪ (B * C)`. -/
theorem th13 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) (A B C : TarskiSet.{u}) :
    setMul G (A ∪ B) C = setMul G A C ∪ setMul G B C := by
  apply TARSKI.extensionality; intro x
  rw [th8 hne, XBOOLE_0.def3, th8 hne, th8 hne]
  constructor
  · rintro ⟨d, c, hd, hc, rfl, hdAB, hcC⟩
    rcases (XBOOLE_0.def3 A B d).mp hdAB with hA | hB
    · exact Or.inl ⟨d, c, hd, hc, rfl, hA, hcC⟩
    · exact Or.inr ⟨d, c, hd, hc, rfl, hB, hcC⟩
  · rintro (⟨a, c, ha, hc, rfl, haA, hcC⟩ | ⟨b, c, hb, hc, rfl, hbB, hcC⟩)
    · exact ⟨a, c, ha, hc, rfl, (XBOOLE_0.def3 A B a).mpr (Or.inl haA), hcC⟩
    · exact ⟨b, c, hb, hc, rfl, (XBOOLE_0.def3 A B b).mpr (Or.inr hbB), hcC⟩

/-- Mizar `GROUP_2:14`: `A * (B ∩ C) ⊆ (A * B) ∩ (A * C)`. -/
theorem th14 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) (A B C : TarskiSet.{u}) :
    setMul G A (B ∩ C) ⊆ setMul G A B ∩ setMul G A C := by
  intro x hx
  rcases (th8 hne).mp hx with ⟨a, d, ha, hd, rfl, haA, hdBC⟩
  have ⟨hB, hC⟩ := (XBOOLE_0.def4 B C d).mp hdBC
  exact (XBOOLE_0.def4 _ _ _).mpr
    ⟨(th8 hne).mpr ⟨a, d, ha, hd, rfl, haA, hB⟩, (th8 hne).mpr ⟨a, d, ha, hd, rfl, haA, hC⟩⟩

/-- Mizar `GROUP_2:15`: `(A ∩ B) * C ⊆ (A * C) ∩ (B * C)`. -/
theorem th15 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) (A B C : TarskiSet.{u}) :
    setMul G (A ∩ B) C ⊆ setMul G A C ∩ setMul G B C := by
  intro x hx
  rcases (th8 hne).mp hx with ⟨d, c, hd, hc, rfl, hdAB, hcC⟩
  have ⟨hA, hB⟩ := (XBOOLE_0.def4 A B d).mp hdAB
  exact (XBOOLE_0.def4 _ _ _).mpr
    ⟨(th8 hne).mpr ⟨d, c, hd, hc, rfl, hA, hcC⟩, (th8 hne).mpr ⟨d, c, hd, hc, rfl, hB, hcC⟩⟩

/-- Mizar `GROUP_2:16` (`Th16`): `∅ * A = ∅ ∧ A * ∅ = ∅`. -/
theorem th16 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) (A : TarskiSet.{u}) :
    setMul G ∅ A = ∅ ∧ setMul G A ∅ = ∅ := by
  constructor <;> apply XBOOLE_0.empty_eq <;> rintro ⟨x, hx⟩ <;>
    rcases (th8 hne).mp hx with ⟨g, h, _, _, _, hg, hh⟩
  · exact (XBOOLE_0.empty_iff g).mp hg
  · exact (XBOOLE_0.empty_iff h).mp hh

/-- Mizar `GROUP_2:17` (`Th17`): `A ≠ ∅ → G * A = G ∧ A * G = G`. -/
theorem th17 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier) (hneA : A ≠ ∅) :
    setMul G G.carrier A = G.carrier ∧ setMul G A G.carrier = G.carrier := by
  rcases XBOOLE_0.th7 hneA with ⟨a, haA⟩
  have ha : a ∈ G.carrier := hA a haA
  constructor <;> apply TARSKI.extensionality <;> intro x
  · rw [th8 hG.1]
    refine ⟨fun ⟨g, h, hg, hh, hx, _, _⟩ => hx ▸ mul_mem hG.1 hg hh, fun hx => ?_⟩
    refine ⟨ALGSTR_0.mul G x (GROUP_1.invG G a), a, mul_mem hG.1 hx (inv_mem hG.1 a), ha, ?_,
      mul_mem hG.1 hx (inv_mem hG.1 a), haA⟩
    rw [mul_assoc hG.2.2 hx (inv_mem hG.1 a) ha, inv_mul_self hG ha, mul_one hG hx]
  · rw [th8 hG.1]
    refine ⟨fun ⟨g, h, hg, hh, hx, _, _⟩ => hx ▸ mul_mem hG.1 hg hh, fun hx => ?_⟩
    refine ⟨a, ALGSTR_0.mul G (GROUP_1.invG G a) x, ha, mul_mem hG.1 (inv_mem hG.1 a) hx, ?_,
      haA, mul_mem hG.1 (inv_mem hG.1 a) hx⟩
    rw [← mul_assoc hG.2.2 ha (inv_mem hG.1 a) hx, mul_inv_self hG ha, one_mul hG hx]

/-- Mizar `GROUP_2:18` (`Th18`): `{g} * {h} = {g * h}`. -/
theorem th18 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    {g h : TarskiSet.{u}} (hg : g ∈ G.carrier) (hh : h ∈ G.carrier) :
    setMul G (TARSKI.singleton g) (TARSKI.singleton h) = TARSKI.singleton (ALGSTR_0.mul G g h) := by
  apply TARSKI.extensionality; intro x
  rw [th8 hne, TARSKI.def1]
  constructor
  · rintro ⟨a, b, _, _, rfl, ha, hb⟩
    rw [(TARSKI.def1 g a).mp ha, (TARSKI.def1 h b).mp hb]
  · rintro rfl
    exact ⟨g, h, hg, hh, rfl, (TARSKI.def1 g g).mpr rfl, (TARSKI.def1 h h).mpr rfl⟩

/-- Mizar `GROUP_2:19`: `{g} * {g1, g2} = {g * g1, g * g2}`. -/
theorem th19 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    {g g1 g2 : TarskiSet.{u}} (hg : g ∈ G.carrier) (hg1 : g1 ∈ G.carrier) (hg2 : g2 ∈ G.carrier) :
    setMul G (TARSKI.singleton g) (TARSKI.upair g1 g2) =
      TARSKI.upair (ALGSTR_0.mul G g g1) (ALGSTR_0.mul G g g2) := by
  rw [ENUMSET1.th1 (x1 := g1) (x2 := g2), th12 hne, th18 hne hg hg1, th18 hne hg hg2, ← ENUMSET1.th1]

/-- Mizar `GROUP_2:20`: `{g1, g2} * {g} = {g1 * g, g2 * g}`. -/
theorem th20 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    {g g1 g2 : TarskiSet.{u}} (hg : g ∈ G.carrier) (hg1 : g1 ∈ G.carrier) (hg2 : g2 ∈ G.carrier) :
    setMul G (TARSKI.upair g1 g2) (TARSKI.singleton g) =
      TARSKI.upair (ALGSTR_0.mul G g1 g) (ALGSTR_0.mul G g2 g) := by
  rw [ENUMSET1.th1 (x1 := g1) (x2 := g2), th13 hne, th18 hne hg1 hg, th18 hne hg2 hg, ← ENUMSET1.th1]

/-- Mizar `GROUP_2:21`: `{g, h} * {g1, g2} = {g * g1, g * g2, h * g1, h * g2}`. -/
theorem th21 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    {g h g1 g2 : TarskiSet.{u}} (hg : g ∈ G.carrier) (hh : h ∈ G.carrier)
    (hg1 : g1 ∈ G.carrier) (hg2 : g2 ∈ G.carrier) :
    setMul G (TARSKI.upair g h) (TARSKI.upair g1 g2) =
      ENUMSET1.enumset4 (ALGSTR_0.mul G g g1) (ALGSTR_0.mul G g g2)
        (ALGSTR_0.mul G h g1) (ALGSTR_0.mul G h g2) := by
  rw [ENUMSET1.th1 (x1 := g) (x2 := h), th13 hne, th19 hne hg hg1 hg2, th19 hne hh hg1 hg2]
  exact ENUMSET1.th5.symm

/-- Mizar `GROUP_2:22` (`Th22`): subgroup-closed subset satisfies `A * A = A`. -/
theorem th22 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier)
    (hmul : ∀ g1 g2, g1 ∈ A → g2 ∈ A → ALGSTR_0.mul G g1 g2 ∈ A)
    (hinv : ∀ g, g ∈ A → GROUP_1.invG G g ∈ A) :
    setMul G A A = A := by
  apply TARSKI.extensionality; intro x
  rw [th8 hG.1]
  constructor
  · rintro ⟨a, b, _, _, rfl, haA, hbA⟩; exact hmul a b haA hbA
  · intro hxA
    have hx : x ∈ G.carrier := hA x hxA
    have h1A : GROUP_1.oneG G ∈ A := by
      have := hmul x (GROUP_1.invG G x) hxA (hinv x hxA)
      rwa [mul_inv_self hG hx] at this
    exact ⟨x, GROUP_1.oneG G, hx, one_mem hG.1, (mul_one hG hx).symm, hxA, h1A⟩

/-- Mizar `GROUP_2:23` (`Th23`): inverse-closed subset satisfies `A" = A`. -/
theorem th23 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier)
    (hinv : ∀ g, g ∈ A → GROUP_1.invG G g ∈ A) :
    setInv G A = A := by
  apply TARSKI.extensionality; intro x
  rw [th2 hG.1]
  constructor
  · rintro ⟨g, _, rfl, hgA⟩; exact hinv g hgA
  · intro hxA
    have hx : x ∈ G.carrier := hA x hxA
    exact ⟨GROUP_1.invG G x, inv_mem hG.1 x, (inv_inv hG hx).symm, hinv x hxA⟩

/-- Mizar `GROUP_2:24`: elementwise commuting subsets commute under `*`. -/
theorem th24 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) {A B : TarskiSet.{u}}
    (hcomm : ∀ a b, a ∈ G.carrier → b ∈ G.carrier → a ∈ A → b ∈ B →
      ALGSTR_0.mul G a b = ALGSTR_0.mul G b a) :
    setMul G A B = setMul G B A := by
  apply TARSKI.extensionality; intro x
  rw [th8 hne, th8 hne]
  constructor
  · rintro ⟨a, b, ha, hb, rfl, haA, hbB⟩
    exact ⟨b, a, hb, ha, hcomm a b ha hb haA hbB, hbB, haA⟩
  · rintro ⟨b, a, hb, ha, rfl, hbB, haA⟩
    exact ⟨a, b, ha, hb, (hcomm a b ha hb haA hbB).symm, haA, hbB⟩

/-- Mizar `GROUP_2:25` (`Th25`): in a commutative magma, `A * B = B * A`. -/
theorem th25 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    (hcomm : GROUP_1.isCommutative G) (A B : TarskiSet.{u}) :
    setMul G A B = setMul G B A :=
  th24 hne (fun a b ha hb _ _ => hcomm a b (mem_elem ha) (mem_elem hb))

/-- Mizar `GROUP_2:26`: in a commutative group, `(A * B)" = A" * B"`. -/
theorem th26 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hcomm : GROUP_1.isCommutative G) (A B : TarskiSet.{u}) :
    setInv G (setMul G A B) = setMul G (setInv G A) (setInv G B) :=
  (th11 hG A B).trans (th25 hG.1 hcomm (setInv G B) (setInv G A))

/-- Mizar `GROUP_2:def 4` (left): `g * A = {g} * A`. -/
noncomputable def lMul (G : ALGSTR_0.MultMagma.{u}) (g A : TarskiSet.{u}) : TarskiSet.{u} :=
  setMul G (TARSKI.singleton g) A

/-- Mizar `GROUP_2:def 4` (right): `A * g = A * {g}`. -/
noncomputable def rMul (G : ALGSTR_0.MultMagma.{u}) (A g : TarskiSet.{u}) : TarskiSet.{u} :=
  setMul G A (TARSKI.singleton g)

/-- Mizar `GROUP_2:27` (`Th27`): `x ∈ g * A ↔ ∃ h ∈ G, x = g * h ∧ h ∈ A`. -/
theorem th27 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) {g A x : TarskiSet.{u}}
    (hg : g ∈ G.carrier) :
    x ∈ lMul G g A ↔ ∃ h, h ∈ G.carrier ∧ x = ALGSTR_0.mul G g h ∧ h ∈ A := by
  unfold lMul; rw [th8 hne]
  constructor
  · rintro ⟨a, h, _, hh, rfl, ha, hhA⟩
    rw [(TARSKI.def1 g a).mp ha]; exact ⟨h, hh, rfl, hhA⟩
  · rintro ⟨h, hh, rfl, hhA⟩
    exact ⟨g, h, hg, hh, rfl, (TARSKI.def1 g g).mpr rfl, hhA⟩

/-- Mizar `GROUP_2:28` (`Th28`): `x ∈ A * g ↔ ∃ h ∈ G, x = h * g ∧ h ∈ A`. -/
theorem th28 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) {A g x : TarskiSet.{u}}
    (hg : g ∈ G.carrier) :
    x ∈ rMul G A g ↔ ∃ h, h ∈ G.carrier ∧ x = ALGSTR_0.mul G h g ∧ h ∈ A := by
  unfold rMul; rw [th8 hne]
  constructor
  · rintro ⟨h, a, hh, _, rfl, hhA, ha⟩
    rw [(TARSKI.def1 g a).mp ha]; exact ⟨h, hh, rfl, hhA⟩
  · rintro ⟨h, hh, rfl, hhA⟩
    exact ⟨h, g, hh, hg, rfl, hhA, (TARSKI.def1 g g).mpr rfl⟩

/-- Mizar `GROUP_2:29`: `(g * A) * B = g * (A * B)`. -/
theorem th29 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    (hass : GROUP_1.isAssociative G) (g A B : TarskiSet.{u}) :
    setMul G (lMul G g A) B = lMul G g (setMul G A B) :=
  th10 hne hass (TARSKI.singleton g) A B

/-- Mizar `GROUP_2:30`: `(A * g) * B = A * (g * B)`. -/
theorem th30 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    (hass : GROUP_1.isAssociative G) (A g B : TarskiSet.{u}) :
    setMul G (rMul G A g) B = setMul G A (lMul G g B) :=
  th10 hne hass A (TARSKI.singleton g) B

/-- Mizar `GROUP_2:31`: `(A * B) * g = A * (B * g)`. -/
theorem th31 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    (hass : GROUP_1.isAssociative G) (A B g : TarskiSet.{u}) :
    rMul G (setMul G A B) g = setMul G A (rMul G B g) :=
  th10 hne hass A B (TARSKI.singleton g)

/-- Mizar `GROUP_2:32` (`Th32`): `(g * h) * A = g * (h * A)`. -/
theorem th32 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    (hass : GROUP_1.isAssociative G) {g h : TarskiSet.{u}}
    (hg : g ∈ G.carrier) (hh : h ∈ G.carrier) (A : TarskiSet.{u}) :
    lMul G (ALGSTR_0.mul G g h) A = lMul G g (lMul G h A) := by
  unfold lMul
  rw [← th18 hne hg hh, th10 hne hass]

/-- Mizar `GROUP_2:33`: `(g * A) * h = g * (A * h)`. -/
theorem th33 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    (hass : GROUP_1.isAssociative G) (g A h : TarskiSet.{u}) :
    rMul G (lMul G g A) h = lMul G g (rMul G A h) :=
  th10 hne hass (TARSKI.singleton g) A (TARSKI.singleton h)

/-- Mizar `GROUP_2:34` (`Th34`): `(A * g) * h = A * (g * h)`. -/
theorem th34 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    (hass : GROUP_1.isAssociative G) {g h : TarskiSet.{u}}
    (hg : g ∈ G.carrier) (hh : h ∈ G.carrier) (A : TarskiSet.{u}) :
    rMul G (rMul G A g) h = rMul G A (ALGSTR_0.mul G g h) := by
  unfold rMul
  rw [← th18 hne hg hh, th10 hne hass]

/-- Mizar `GROUP_2:35`: `∅ * a = ∅ ∧ a * ∅ = ∅`. -/
theorem th35 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) (a : TarskiSet.{u}) :
    rMul G ∅ a = ∅ ∧ lMul G a ∅ = ∅ :=
  ⟨(th16 hne (TARSKI.singleton a)).1, (th16 hne (TARSKI.singleton a)).2⟩

/-- Mizar `GROUP_2:36`: `G * a = G ∧ a * G = G`. -/
theorem th36 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    rMul G G.carrier a = G.carrier ∧ lMul G a G.carrier = G.carrier := by
  have hsub : TARSKI.singleton a ⊆ G.carrier := fun x hx => ((TARSKI.def1 a x).mp hx) ▸ ha
  have hne : TARSKI.singleton a ≠ ∅ := fun h =>
    (XBOOLE_0.empty_iff a).mp (h ▸ (TARSKI.def1 a a).mpr rfl)
  exact th17 hG hsub hne

/-- Mizar `GROUP_2:37` (`Th37`): `1_G * A = A ∧ A * 1_G = A` (for `A ⊆ G.carrier`). -/
theorem th37 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hA : A ⊆ G.carrier) :
    lMul G (GROUP_1.oneG G) A = A ∧ rMul G A (GROUP_1.oneG G) = A := by
  constructor <;> apply TARSKI.extensionality <;> intro x
  · rw [th27 hG.1 (one_mem hG.1)]
    refine ⟨fun ⟨h, hh, hx, hhA⟩ => ?_, fun hxA => ⟨x, hA x hxA, (one_mul hG (hA x hxA)).symm, hxA⟩⟩
    rw [hx, one_mul hG hh]; exact hhA
  · rw [th28 hG.1 (one_mem hG.1)]
    refine ⟨fun ⟨h, hh, hx, hhA⟩ => ?_, fun hxA => ⟨x, hA x hxA, (mul_one hG (hA x hxA)).symm, hxA⟩⟩
    rw [hx, mul_one hG hh]; exact hhA

/-- Mizar `GROUP_2:38`: in a commutative group, `g * A = A * g`. -/
theorem th38 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    (hcomm : GROUP_1.isCommutative G) (g A : TarskiSet.{u}) :
    lMul G g A = rMul G A g :=
  th25 hne hcomm (TARSKI.singleton g) A

-- ============================================================================
-- Section 2: Subgroups (GROUP_2:Def5, Th39–Th62)
-- ============================================================================

/-- Mizar `GROUP_2:def 5`: `H` is a subgroup of `G`. -/
def isSubgroup (H G : ALGSTR_0.MultMagma.{u}) : Prop :=
  H.carrier ≠ ∅ ∧ GROUP_1.isGroupLike H ∧
    H.carrier ⊆ G.carrier ∧
    H.multF = RELAT_1.restrict G.multF (ZFMISC_1.product H.carrier H.carrier)

theorem isSubgroup_isGroup {H G : ALGSTR_0.MultMagma.{u}}
    (hG : GROUP_1.isGroup G) (hH : isSubgroup H G) : GROUP_1.isGroup H := by
  refine ⟨hH.1, hH.2.1, ?_⟩
  intro x y z hx hy hz
  have hxH := elem_mem hH.1 hx
  have hyH := elem_mem hH.1 hy
  have hzH := elem_mem hH.1 hz
  have hmulEq : ∀ a b, a ∈ H.carrier → b ∈ H.carrier →
      ALGSTR_0.mul H a b = ALGSTR_0.mul G a b := fun a b ha hb => by
    change FUNCT_1.apply H.multF (TARSKI.pair a b) = FUNCT_1.apply G.multF (TARSKI.pair a b)
    rw [hH.2.2.2]
    exact restrict_apply G.multF_binOp.1.1
      (G.multF_binOp.2.1 hG.1 ▸ ZFMISC_1.th87.mpr ⟨hH.2.2.1 a ha, hH.2.2.1 b hb⟩)
      (ZFMISC_1.th87.mpr ⟨ha, hb⟩)
  have hxyH : ALGSTR_0.mul H x y ∈ H.carrier := mul_mem hH.1 hxH hyH
  have hyzH : ALGSTR_0.mul H y z ∈ H.carrier := mul_mem hH.1 hyH hzH
  rw [hmulEq _ z hxyH hzH, hmulEq x y hxH hyH, hmulEq x _ hxH hyzH, hmulEq y z hyH hzH]
  exact mul_assoc hG.2.2 (hH.2.2.1 x hxH) (hH.2.2.1 y hyH) (hH.2.2.1 z hzH)

/-- Mizar `GROUP_2:39` (`Th39`): a subgroup of a finite group is finite. -/
theorem th39 {H G : ALGSTR_0.MultMagma.{u}}
    (hGfin : FINSET_1.isFinite G.carrier) (hH : isSubgroup H G) :
    FINSET_1.isFinite H.carrier :=
  FINSET_1.th1 hH.2.2.1 hGfin

/-- Mizar `GROUP_2:40` (`Th40`): `x ∈ H → x ∈ G`. -/
theorem th40 {H G : ALGSTR_0.MultMagma.{u}} (hH : isSubgroup H G)
    {x : TarskiSet.{u}} (hx : x ∈ H.carrier) : x ∈ G.carrier :=
  hH.2.2.1 x hx

/-- Mizar `GROUP_2:41` (`Th41`): every element of `H` belongs to `G.carrier`. -/
theorem th41 {H G : ALGSTR_0.MultMagma.{u}} (hH : isSubgroup H G)
    {h : TarskiSet.{u}} (hh : STRUCT_0.isElement h H.toOneSorted) : h ∈ G.carrier :=
  hH.2.2.1 h (elem_mem hH.1 hh)

/-- Mizar `GROUP_2:42` (`Th42`): every element of `H` is an element of `G`. -/
theorem th42 {H G : ALGSTR_0.MultMagma.{u}} (hH : isSubgroup H G)
    {h : TarskiSet.{u}} (hh : STRUCT_0.isElement h H.toOneSorted) :
    STRUCT_0.isElement h G.toOneSorted :=
  mem_elem (th41 hH hh)

/-- Mizar `GROUP_2:43` (`Th43`): subgroup multiplication agrees with ambient multiplication. -/
theorem th43 {H G : ALGSTR_0.MultMagma.{u}} (hneG : G.carrier ≠ ∅) (hH : isSubgroup H G)
    {h1 h2 : TarskiSet.{u}} (hh1 : h1 ∈ H.carrier) (hh2 : h2 ∈ H.carrier) :
    ALGSTR_0.mul H h1 h2 = ALGSTR_0.mul G h1 h2 := by
  change FUNCT_1.apply H.multF (TARSKI.pair h1 h2) = FUNCT_1.apply G.multF (TARSKI.pair h1 h2)
  rw [hH.2.2.2]
  exact restrict_apply G.multF_binOp.1.1
    (G.multF_binOp.2.1 hneG ▸ ZFMISC_1.th87.mpr ⟨hH.2.2.1 h1 hh1, hH.2.2.1 h2 hh2⟩)
    (ZFMISC_1.th87.mpr ⟨hh1, hh2⟩)

/-- Mizar `GROUP_2:44` (`Th44`): `1_H = 1_G`. -/
theorem th44 {H G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G) :
    GROUP_1.oneG H = GROUP_1.oneG G := by
  have h1H : GROUP_1.oneG H ∈ H.carrier := one_mem hH.1
  have h1G : GROUP_1.oneG H ∈ G.carrier := hH.2.2.1 _ h1H
  have heq : ALGSTR_0.mul G (GROUP_1.oneG H) (GROUP_1.oneG H) =
      ALGSTR_0.mul G (GROUP_1.oneG H) (GROUP_1.oneG G) := by
    rw [← th43 hG.1 hH h1H h1H, mul_one (isSubgroup_isGroup hG hH) h1H, mul_one hG h1G]
  exact mul_left_cancel hG h1G h1G (one_mem hG.1) heq

/-- Mizar `GROUP_2:45`: `1_H1 = 1_H2`. -/
theorem th45 {H1 H2 G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G) :
    GROUP_1.oneG H1 = GROUP_1.oneG H2 :=
  (th44 hG h1).trans (th44 hG h2).symm

/-- Mizar `GROUP_2:46` (`Th46`): `1_G ∈ H`. -/
theorem th46 {H G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G) :
    GROUP_1.oneG G ∈ H.carrier :=
  th44 hG hH ▸ one_mem hH.1

/-- Mizar `GROUP_2:47`: `1_H1 ∈ H2`. -/
theorem th47 {H1 H2 G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G) :
    GROUP_1.oneG H1 ∈ H2.carrier :=
  th45 hG h1 h2 ▸ one_mem h2.1

/-- Mizar `GROUP_2:48` (`Th48`): subgroup inverse agrees with ambient inverse. -/
theorem th48 {H G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G)
    {h : TarskiSet.{u}} (hh : h ∈ H.carrier) :
    GROUP_1.invG H h = GROUP_1.invG G h := by
  have hHG := isSubgroup_isGroup hG hH
  have hinvH : GROUP_1.invG H h ∈ H.carrier := inv_mem hH.1 h
  have heq : ALGSTR_0.mul G h (GROUP_1.invG H h) = ALGSTR_0.mul G h (GROUP_1.invG G h) := by
    rw [← th43 hG.1 hH hh hinvH, mul_inv_self hHG hh, th44 hG hH, mul_inv_self hG (hH.2.2.1 h hh)]
  exact mul_left_cancel hG (hH.2.2.1 h hh) (hH.2.2.1 _ hinvH) (inv_mem hG.1 h) heq

/-- Mizar `GROUP_2:49`: `inverse_op(H) = inverse_op(G) | the carrier of H`. -/
theorem th49 {H G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G) :
    GROUP_1.inverseOp H = RELAT_1.restrict (GROUP_1.inverseOp G) H.carrier := by
  have hOpH := GROUP_1.inverseOp_isUnOp hH.1
  have hOpG := GROUP_1.inverseOp_isUnOp hG.1
  have hdomR : RELAT_1.dom (RELAT_1.restrict (GROUP_1.inverseOp G) H.carrier) = H.carrier :=
    RELAT_1.th62 (hOpG.2.1 hG.1 ▸ hH.2.2.1)
  refine FUNCT_1.th2 hOpH.1.1 (restrict_isFunction H.carrier hOpG.1.1)
    ((hOpH.2.1 hH.1).trans hdomR.symm) fun x hx => ?_
  have hxH : x ∈ H.carrier := (hOpH.2.1 hH.1) ▸ hx
  rw [GROUP_1.inverseOp_apply hxH,
      restrict_apply hOpG.1.1 (hOpG.2.1 hG.1 ▸ hH.2.2.1 x hxH) hxH,
      GROUP_1.inverseOp_apply (hH.2.2.1 x hxH)]
  exact th48 hG hH hxH

/-- Mizar `GROUP_2:50` (`Th50`): `g1 ∈ H ∧ g2 ∈ H → g1 * g2 ∈ H`. -/
theorem th50 {H G : ALGSTR_0.MultMagma.{u}} (hneG : G.carrier ≠ ∅) (hH : isSubgroup H G)
    {g1 g2 : TarskiSet.{u}} (h1 : g1 ∈ H.carrier) (h2 : g2 ∈ H.carrier) :
    ALGSTR_0.mul G g1 g2 ∈ H.carrier :=
  th43 hneG hH h1 h2 ▸ mul_mem hH.1 h1 h2

/-- Mizar `GROUP_2:51` (`Th51`): `g ∈ H → g" ∈ H`. -/
theorem th51 {H G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G)
    {g : TarskiSet.{u}} (hg : g ∈ H.carrier) :
    GROUP_1.invG G g ∈ H.carrier :=
  th48 hG hH hg ▸ inv_mem hH.1 g

/-- Construct a subgroup from a nonempty subset closed under multiplication and inverse. -/
noncomputable def mkSubgroup {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hAsub : A ⊆ G.carrier) (_hneA : A ≠ ∅)
    (hmul : ∀ g1 g2, g1 ∈ A → g2 ∈ A → ALGSTR_0.mul G g1 g2 ∈ A)
    (_hinv : ∀ g, g ∈ A → GROUP_1.invG G g ∈ A) : ALGSTR_0.MultMagma.{u} :=
  { carrier := A
    multF := RELAT_1.restrict G.multF (ZFMISC_1.product A A)
    multF_binOp := restrict_mul_binOp hG.1 hAsub hmul }

theorem mkSubgroup_isSubgroup {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hAsub : A ⊆ G.carrier) (hneA : A ≠ ∅)
    (hmul : ∀ g1 g2, g1 ∈ A → g2 ∈ A → ALGSTR_0.mul G g1 g2 ∈ A)
    (hinv : ∀ g, g ∈ A → GROUP_1.invG G g ∈ A) :
    isSubgroup (mkSubgroup hG hAsub hneA hmul hinv) G := by
  let H := mkSubgroup hG hAsub hneA hmul hinv
  have h1A : GROUP_1.oneG G ∈ A := by
    rcases XBOOLE_0.th7 hneA with ⟨a, haA⟩
    have := hmul a (GROUP_1.invG G a) haA (hinv a haA)
    rwa [mul_inv_self hG (hAsub a haA)] at this
  have hmulEq : ∀ x y, x ∈ A → y ∈ A → ALGSTR_0.mul H x y = ALGSTR_0.mul G x y := fun x y hx hy =>
    restrict_apply G.multF_binOp.1.1
      (G.multF_binOp.2.1 hG.1 ▸ ZFMISC_1.th87.mpr ⟨hAsub x hx, hAsub y hy⟩)
      (ZFMISC_1.th87.mpr ⟨hx, hy⟩)
  refine ⟨hneA, ?_, hAsub, rfl⟩
  refine ⟨GROUP_1.oneG G, mem_elem h1A, fun h hh => ?_⟩
  have hhA : h ∈ A := elem_mem hneA hh
  have hhG : h ∈ G.carrier := hAsub h hhA
  refine ⟨(hmulEq h _ hhA h1A).trans (mul_one hG hhG),
          (hmulEq _ h h1A hhA).trans (one_mul hG hhG),
          GROUP_1.invG G h, mem_elem (hinv h hhA),
          (hmulEq h _ hhA (hinv h hhA)).trans (mul_inv_self hG hhG),
          (hmulEq _ h (hinv h hhA) hhA).trans (inv_mul_self hG hhG)⟩

/-- Mizar `GROUP_2:52` (`Th52`): subgroup existence from a nonempty closed subset. -/
theorem th52 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {A : TarskiSet.{u}} (hAsub : A ⊆ G.carrier) (hneA : A ≠ ∅)
    (hmul : ∀ g1 g2, g1 ∈ A → g2 ∈ A → ALGSTR_0.mul G g1 g2 ∈ A)
    (hinv : ∀ g, g ∈ A → GROUP_1.invG G g ∈ A) :
    ∃ H : ALGSTR_0.MultMagma.{u}, isSubgroup H G ∧ H.carrier = A :=
  ⟨mkSubgroup hG hAsub hneA hmul hinv, mkSubgroup_isSubgroup hG hAsub hneA hmul hinv, rfl⟩

/-- Mizar `GROUP_2:53` (`Th53`): a subgroup of a commutative group is commutative. -/
theorem th53 {H G : ALGSTR_0.MultMagma.{u}} (hneG : G.carrier ≠ ∅)
    (hcomm : GROUP_1.isCommutative G) (hH : isSubgroup H G) :
    GROUP_1.isCommutative H := by
  intro x y hx hy
  have hxH := elem_mem hH.1 hx
  have hyH := elem_mem hH.1 hy
  rw [th43 hneG hH hxH hyH, th43 hneG hH hyH hxH]
  exact hcomm x y (mem_elem (hH.2.2.1 x hxH)) (mem_elem (hH.2.2.1 y hyH))

/-- Mizar `GROUP_2:54` (`Th54`): `G` is a subgroup of `G`. -/
theorem th54 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    isSubgroup G G := by
  refine ⟨hG.1, hG.2.1, fun _ h => h, ?_⟩
  have hdom : RELAT_1.dom G.multF = ZFMISC_1.product G.carrier G.carrier :=
    G.multF_binOp.2.1 hG.1
  exact (RELAT_1.th68 G.multF_binOp.1.1.1 (hdom ▸ fun _ h => h)).symm

/-- Mizar `GROUP_2:55` (`Th55`): mutual subgroups are equal. -/
theorem th55 {G1 G2 : ALGSTR_0.MultMagma.{u}}
    (h12 : isSubgroup G1 G2) (h21 : isSubgroup G2 G1) :
    G1 = G2 := by
  have hc : G1.carrier = G2.carrier := XBOOLE_0.def10.mpr ⟨h12.2.2.1, h21.2.2.1⟩
  have hdom : RELAT_1.dom G2.multF = ZFMISC_1.product G2.carrier G2.carrier :=
    G2.multF_binOp.2.1 h21.1
  have hm : G1.multF = G2.multF := by
    rw [h12.2.2.2, hc, ← hdom]
    exact RELAT_1.th68 G2.multF_binOp.1.1.1 (fun _ h => h)
  rcases G1 with ⟨⟨c1⟩, m1, _⟩; rcases G2 with ⟨⟨c2⟩, m2, _⟩
  simp only [ALGSTR_0.MultMagma.mk.injEq, STRUCT_0.OneSorted.mk.injEq] at hc hm ⊢
  exact ⟨hc, hm⟩

/-- Mizar `GROUP_2:56` (`Th56`): subgroup relation is transitive. -/
theorem th56 {G1 G2 G3 : ALGSTR_0.MultMagma.{u}}
    (h12 : isSubgroup G1 G2) (h23 : isSubgroup G2 G3) :
    isSubgroup G1 G3 := by
  refine ⟨h12.1, h12.2.1, fun x hx => h23.2.2.1 x (h12.2.2.1 x hx), ?_⟩
  rw [h12.2.2.2, h23.2.2.2]
  have hsub : ZFMISC_1.product G1.carrier G1.carrier ⊆ ZFMISC_1.product G2.carrier G2.carrier := by
    intro p hp
    rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨x, y, hx, hy, rfl⟩
    exact ZFMISC_1.th87.mpr ⟨h12.2.2.1 x hx, h12.2.2.1 y hy⟩
  exact RELAT_1.th74 hsub

/-- Mizar `GROUP_2:57` (`Th57`): `H1.carrier ⊆ H2.carrier → H1 is Subgroup of H2`. -/
theorem th57 {H1 H2 G : ALGSTR_0.MultMagma.{u}}
    (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G) (hsub : H1.carrier ⊆ H2.carrier) :
    isSubgroup H1 H2 := by
  refine ⟨h1.1, h1.2.1, hsub, ?_⟩
  rw [h1.2.2.2, h2.2.2.2]
  have hpsub : ZFMISC_1.product H1.carrier H1.carrier ⊆ ZFMISC_1.product H2.carrier H2.carrier := by
    intro p hp
    rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨x, y, hx, hy, rfl⟩
    exact ZFMISC_1.th87.mpr ⟨hsub x hx, hsub y hy⟩
  exact (RELAT_1.th74 hpsub).symm

/-- Mizar `GROUP_2:58` (`Th58`): pointwise inclusion implies subgroup. -/
theorem th58 {H1 H2 G : ALGSTR_0.MultMagma.{u}}
    (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G)
    (hsub : ∀ g, g ∈ H1.carrier → g ∈ H2.carrier) :
    isSubgroup H1 H2 :=
  th57 h1 h2 hsub

/-- Mizar `GROUP_2:59` (`Th59`): equal carriers imply equal subgroups. -/
theorem th59 {H1 H2 G : ALGSTR_0.MultMagma.{u}}
    (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G) (hc : H1.carrier = H2.carrier) :
    H1 = H2 :=
  th55 (th57 h1 h2 (hc ▸ fun _ h => h)) (th57 h2 h1 (hc ▸ fun _ h => h))

/-- Mizar `GROUP_2:60` (`Th60`): pointwise carrier equivalence implies equal subgroups. -/
theorem th60 {H1 H2 G : ALGSTR_0.MultMagma.{u}}
    (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G)
    (hiff : ∀ g, g ∈ H1.carrier ↔ g ∈ H2.carrier) :
    H1 = H2 :=
  th59 h1 h2 (TARSKI.extensionality hiff)

/-- Mizar `GROUP_2:61` (`Th61`): `G.carrier ⊆ H.carrier → H = G`. -/
theorem th61 {H G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : isSubgroup H G) (hsub : G.carrier ⊆ H.carrier) : H = G :=
  th59 hH (th54 hG) (XBOOLE_0.def10.mpr ⟨hH.2.2.1, hsub⟩)

/-- Mizar `GROUP_2:62` (`Th62`): `(∀ g ∈ G, g ∈ H) → H = G`. -/
theorem th62 {H G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : isSubgroup H G) (hall : ∀ g, g ∈ G.carrier → g ∈ H.carrier) : H = G :=
  th61 hG hH hall

-- ============================================================================
-- Section 3: Trivial, Full, and Meet Subgroups (GROUP_2:Def7–Def11, Th63–Th93)
-- ============================================================================

/-- Mizar `GROUP_2:def 7`: `(1).G` — the trivial subgroup `{1_G}`. -/
noncomputable def trivialSubgroup {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    ALGSTR_0.MultMagma.{u} :=
  mkSubgroup hG
    (fun x hx => ((TARSKI.def1 (GROUP_1.oneG G) x).mp hx) ▸ one_mem hG.1)
    (fun h => (XBOOLE_0.empty_iff (GROUP_1.oneG G)).mp (h ▸ (TARSKI.def1 _ _).mpr rfl))
    (fun x y hx hy => by
      rw [(TARSKI.def1 _ x).mp hx, (TARSKI.def1 _ y).mp hy, mul_one hG (one_mem hG.1)]
      exact (TARSKI.def1 _ _).mpr rfl)
    (fun x hx => by
      rw [(TARSKI.def1 _ x).mp hx, inv_one hG]
      exact (TARSKI.def1 _ _).mpr rfl)

theorem trivialSubgroup_isSubgroup {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    isSubgroup (trivialSubgroup hG) G :=
  mkSubgroup_isSubgroup hG _ _ _ _

theorem trivialSubgroup_carrier {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    (trivialSubgroup hG).carrier = TARSKI.singleton (GROUP_1.oneG G) := rfl

/-- Mizar `GROUP_2:def 8`: `(Omega).G` — the whole group as a subgroup of itself. -/
def omegaSubgroup (G : ALGSTR_0.MultMagma.{u}) : ALGSTR_0.MultMagma.{u} := G

/-- Mizar `GROUP_2:def 9`: `carr(H)` — the carrier of a subgroup `H`. -/
def carr (H : ALGSTR_0.MultMagma.{u}) : TarskiSet.{u} := H.carrier

/-- Mizar `GROUP_2:63` (`Th63`): `(1).H = (1).G`. -/
theorem th63 {H G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G) :
    trivialSubgroup (isSubgroup_isGroup hG hH) = trivialSubgroup hG := by
  have h1 : isSubgroup (trivialSubgroup (isSubgroup_isGroup hG hH)) G :=
    th56 (trivialSubgroup_isSubgroup (isSubgroup_isGroup hG hH)) hH
  apply th59 h1 (trivialSubgroup_isSubgroup hG)
  rw [trivialSubgroup_carrier, trivialSubgroup_carrier, th44 hG hH]

/-- Mizar `GROUP_2:64`: `(1).H1 = (1).H2`. -/
theorem th64 {H1 H2 G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G) :
    trivialSubgroup (isSubgroup_isGroup hG h1) = trivialSubgroup (isSubgroup_isGroup hG h2) :=
  (th63 hG h1).trans (th63 hG h2).symm

/-- Mizar `GROUP_2:65` (`Th65`): `(1).G is Subgroup of H`. -/
theorem th65 {H G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G) :
    isSubgroup (trivialSubgroup hG) H :=
  th57 (trivialSubgroup_isSubgroup hG) hH
    (fun x hx => ((TARSKI.def1 _ x).mp hx) ▸ th46 hG hH)

/-- Mizar `GROUP_2:66`: `H is Subgroup of (Omega).G`. -/
theorem th66 {H G : ALGSTR_0.MultMagma.{u}} (hH : isSubgroup H G) :
    isSubgroup H (omegaSubgroup G) := hH

/-- Mizar `GROUP_2:67`: `G is Subgroup of (Omega).G`. -/
theorem th67 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    isSubgroup G (omegaSubgroup G) := th54 hG

/-- Mizar `GROUP_2:68` (`Th68`): `(1).G` is finite. -/
theorem th68 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    FINSET_1.isFinite (trivialSubgroup hG).carrier :=
  FINSET_1.singleton_isFinite (GROUP_1.oneG G)

/-- Mizar `GROUP_2:69` (`Th69`): `card (1).G = 1`. -/
theorem th69 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    CARD_1.card (trivialSubgroup hG).carrier = CARD_1.num1 :=
  CARD_1.th30 (GROUP_1.oneG G)

/-- Mizar `GROUP_2:70` (`Th70`): `card H = 1 → H = (1).G`. -/
theorem th70 {H G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : isSubgroup H G) (hHfin : FINSET_1.isFinite H.carrier)
    (hcard : CARD_1.card H.carrier = CARD_1.num1) :
    H = trivialSubgroup hG := by
  have hsub : (trivialSubgroup hG).carrier ⊆ H.carrier :=
    fun x hx => ((TARSKI.def1 _ x).mp hx) ▸ th46 hG hH
  have hc := finite_sub_eq_of_card_eq hHfin hsub ((th69 hG).trans hcard.symm)
  exact th59 hH (trivialSubgroup_isSubgroup hG) hc.symm

/-- Mizar `GROUP_2:71`: `card H ⊆ card G`. -/
theorem th71 {H G : ALGSTR_0.MultMagma.{u}} (hH : isSubgroup H G) :
    CARD_1.card H.carrier ⊆ CARD_1.card G.carrier :=
  CARD_1.th11 hH.2.2.1

/-- Mizar `GROUP_2:72`: for finite `G`, `card H ≤ card G`. -/
theorem th72 {H G : ALGSTR_0.MultMagma.{u}}
    (hGfin : FINSET_1.isFinite G.carrier) (hH : isSubgroup H G) :
    CARD_1.card H.carrier ≤ᵉ CARD_1.card G.carrier :=
  finite_card_le_of_sub hGfin hH.2.2.1

/-- Mizar `GROUP_2:73`: for finite `G`, `card G = card H → H = G`. -/
theorem th73 {H G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hGfin : FINSET_1.isFinite G.carrier) (hH : isSubgroup H G)
    (hcard : CARD_1.card G.carrier = CARD_1.card H.carrier) :
    H = G :=
  th59 hH (th54 hG) (finite_sub_eq_of_card_eq hGfin hH.2.2.1 hcard.symm)

/-- Mizar `GROUP_2:74` (`Th74`): `g1 ∈ carr H ∧ g2 ∈ carr H → g1 * g2 ∈ carr H`. -/
theorem th74 {H G : ALGSTR_0.MultMagma.{u}} (hneG : G.carrier ≠ ∅) (hH : isSubgroup H G)
    {g1 g2 : TarskiSet.{u}} (h1 : g1 ∈ carr H) (h2 : g2 ∈ carr H) :
    ALGSTR_0.mul G g1 g2 ∈ carr H :=
  th50 hneG hH h1 h2

/-- Mizar `GROUP_2:75` (`Th75`): `g ∈ carr H → g" ∈ carr H`. -/
theorem th75 {H G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G)
    {g : TarskiSet.{u}} (hg : g ∈ carr H) :
    GROUP_1.invG G g ∈ carr H :=
  th51 hG hH hg

/-- Mizar `GROUP_2:76`: `carr H * carr H = carr H`. -/
theorem th76 {H G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G) :
    setMul G (carr H) (carr H) = carr H :=
  th22 hG hH.2.2.1 (fun _ _ h1 h2 => th50 hG.1 hH h1 h2) (fun _ h => th51 hG hH h)

/-- Mizar `GROUP_2:77`: `(carr H)" = carr H`. -/
theorem th77 {H G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G) :
    setInv G (carr H) = carr H :=
  th23 hG hH.2.2.1 (fun _ h => th51 hG hH h)

/-- Mizar `GROUP_2:78` (`Th78`): `carr H1 * carr H2` is a subgroup iff `carr H1 * carr H2 = carr H2 * carr H1`. -/
theorem th78 {H1 H2 G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G) :
    (setMul G (carr H1) (carr H2) = setMul G (carr H2) (carr H1) ↔
      ∃ H : ALGSTR_0.MultMagma.{u}, isSubgroup H G ∧ H.carrier = setMul G (carr H1) (carr H2)) := by
  constructor
  · intro hcomm
    have hsub : setMul G (carr H1) (carr H2) ⊆ G.carrier := setMul_sub G _ _
    have hne : setMul G (carr H1) (carr H2) ≠ ∅ :=
      (th9 hG.1 h1.2.2.1 h2.2.2.1).mp ⟨h1.1, h2.1⟩
    refine th52 hG hsub hne ?_ ?_
    · intro x y hx hy
      have hm : ALGSTR_0.mul G x y ∈ setMul G (setMul G (carr H1) (carr H2)) (setMul G (carr H1) (carr H2)) :=
        (th8 hG.1).mpr ⟨x, y, hsub x hx, hsub y hy, rfl, hx, hy⟩
      rw [th10 hG.1 hG.2.2, ← th10 hG.1 hG.2.2 (carr H2) (carr H1) (carr H2),
          ← hcomm, th10 hG.1 hG.2.2 (carr H1) (carr H2) (carr H2), th76 hG h2,
          ← th10 hG.1 hG.2.2 (carr H1) (carr H1) (carr H2), th76 hG h1] at hm
      exact hm
    · intro x hx
      have hi : GROUP_1.invG G x ∈ setInv G (setMul G (carr H1) (carr H2)) :=
        (th2 hG.1).mpr ⟨x, hsub x hx, rfl, hx⟩
      rw [th11 hG, th77 hG h2, th77 hG h1, ← hcomm] at hi
      exact hi
  · rintro ⟨H, hH, hHc⟩
    have := th77 hG hH
    rw [show carr H = setMul G (carr H1) (carr H2) from hHc,
        th11 hG, th77 hG h2, th77 hG h1] at this
    exact this.symm

/-- Mizar `GROUP_2:79`: in a commutative group, `carr H1 * carr H2` is a subgroup. -/
theorem th79 {H1 H2 G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hcomm : GROUP_1.isCommutative G) (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G) :
    ∃ H : ALGSTR_0.MultMagma.{u}, isSubgroup H G ∧ H.carrier = setMul G (carr H1) (carr H2) :=
  (th78 hG h1 h2).mp (th25 hG.1 hcomm (carr H1) (carr H2))

/-- Mizar `GROUP_2:def 10`: `H1 /\ H2` — the intersection of two subgroups. -/
noncomputable def subMeet {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {H1 H2 : ALGSTR_0.MultMagma.{u}} (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G) :
    ALGSTR_0.MultMagma.{u} :=
  mkSubgroup hG
    (fun x hx => h1.2.2.1 x ((XBOOLE_0.def4 _ _ x).mp hx).1)
    (fun h0 => (XBOOLE_0.empty_iff (GROUP_1.oneG G)).mp
      (h0 ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨th46 hG h1, th46 hG h2⟩))
    (fun x y hx hy => (XBOOLE_0.def4 _ _ _).mpr
      ⟨th50 hG.1 h1 ((XBOOLE_0.def4 _ _ x).mp hx).1 ((XBOOLE_0.def4 _ _ y).mp hy).1,
       th50 hG.1 h2 ((XBOOLE_0.def4 _ _ x).mp hx).2 ((XBOOLE_0.def4 _ _ y).mp hy).2⟩)
    (fun x hx => (XBOOLE_0.def4 _ _ _).mpr
      ⟨th51 hG h1 ((XBOOLE_0.def4 _ _ x).mp hx).1,
       th51 hG h2 ((XBOOLE_0.def4 _ _ x).mp hx).2⟩)

theorem subMeet_isSubgroup {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G) :
    isSubgroup (subMeet hG h1 h2) G :=
  mkSubgroup_isSubgroup hG _ _ _ _

theorem subMeet_carrier {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G) :
    (subMeet hG h1 h2).carrier = H1.carrier ∩ H2.carrier := rfl

theorem subMeet_comm {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G) :
    subMeet hG h1 h2 = subMeet hG h2 h1 :=
  th59 (subMeet_isSubgroup hG h1 h2) (subMeet_isSubgroup hG h2 h1)
    (XBOOLE_0.inter_comm H1.carrier H2.carrier)

/-- Mizar `GROUP_2:80` (`Th80`): characterization of `H1 /\ H2`. -/
theorem th80 {G H1 H2 H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G) (hH : isSubgroup H G) :
    H = subMeet hG h1 h2 ↔ H.carrier = H1.carrier ∩ H2.carrier :=
  ⟨fun h => h ▸ rfl, fun hc => th59 hH (subMeet_isSubgroup hG h1 h2) hc⟩

/-- Mizar `GROUP_2:81`: `carr(H1 /\ H2) = carr(H1) ∩ carr(H2)`. -/
theorem th81 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G) :
    carr (subMeet hG h1 h2) = carr H1 ∩ carr H2 := rfl

/-- Mizar `GROUP_2:82` (`Th82`): `x ∈ H1 /\ H2 ↔ x ∈ H1 ∧ x ∈ H2`. -/
theorem th82 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G) {x : TarskiSet.{u}} :
    x ∈ (subMeet hG h1 h2).carrier ↔ x ∈ H1.carrier ∧ x ∈ H2.carrier :=
  XBOOLE_0.def4 H1.carrier H2.carrier x

/-- Mizar `GROUP_2:83`: `H /\ H = H`. -/
theorem th83 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G) :
    subMeet hG hH hH = H :=
  th59 (subMeet_isSubgroup hG hH hH) hH (XBOOLE_1.th28 (fun _ h => h))

/-- Mizar `GROUP_2:84`: `(H1 /\ H2) /\ H3 = H1 /\ (H2 /\ H3)`. -/
theorem th84 {G H1 H2 H3 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G) (h3 : isSubgroup H3 G) :
    subMeet hG (subMeet_isSubgroup hG h1 h2) h3 = subMeet hG h1 (subMeet_isSubgroup hG h2 h3) :=
  th59 (subMeet_isSubgroup hG _ h3) (subMeet_isSubgroup hG h1 _)
    XBOOLE_1.th16

/-- Mizar `GROUP_2:85`: `(1).G /\ H = (1).G ∧ H /\ (1).G = (1).G`. -/
theorem th85 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G) :
    subMeet hG (trivialSubgroup_isSubgroup hG) hH = trivialSubgroup hG ∧
      subMeet hG hH (trivialSubgroup_isSubgroup hG) = trivialSubgroup hG := by
  have h1 : subMeet hG (trivialSubgroup_isSubgroup hG) hH = trivialSubgroup hG := by
    apply th59 (subMeet_isSubgroup hG _ hH) (trivialSubgroup_isSubgroup hG)
    exact XBOOLE_1.th28 (fun x hx => ((TARSKI.def1 _ x).mp hx) ▸ th46 hG hH)
  exact ⟨h1, (subMeet_comm hG hH (trivialSubgroup_isSubgroup hG)).trans h1⟩

/-- Mizar `GROUP_2:86`: `H /\ (Omega).G = H ∧ (Omega).G /\ H = H`. -/
theorem th86 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G) :
    subMeet hG hH (th54 hG) = H ∧ subMeet hG (th54 hG) hH = H := by
  have h1 : subMeet hG hH (th54 hG) = H :=
    th59 (subMeet_isSubgroup hG hH (th54 hG)) hH (XBOOLE_1.th28 hH.2.2.1)
  exact ⟨h1, (subMeet_comm hG (th54 hG) hH).trans h1⟩

/-- Mizar `GROUP_2:87`: `(Omega).G /\ (Omega).G = G`. -/
theorem th87 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    subMeet hG (th54 hG) (th54 hG) = G :=
  th83 hG (th54 hG)

/-- Mizar `GROUP_2:88`: `H1 /\ H2` is a subgroup of `H1` and of `H2`. -/
theorem th88 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G) :
    isSubgroup (subMeet hG h1 h2) H1 ∧ isSubgroup (subMeet hG h1 h2) H2 :=
  ⟨th57 (subMeet_isSubgroup hG h1 h2) h1 (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).1),
   th57 (subMeet_isSubgroup hG h1 h2) h2 (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2)⟩

/-- Mizar `GROUP_2:89`: `H1 is Subgroup of H2 ↔ H1 /\ H2 = H1`. -/
theorem th89 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G) :
    isSubgroup H1 H2 ↔ subMeet hG h1 h2 = H1 := by
  constructor
  · intro h12
    exact th59 (subMeet_isSubgroup hG h1 h2) h1 (XBOOLE_1.th28 h12.2.2.1)
  · intro heq
    rw [← heq]; exact (th88 hG h1 h2).2

/-- Mizar `GROUP_2:90`: `H1 is Subgroup of H2 → H1 /\ H3 is Subgroup of H2`. -/
theorem th90 {G H1 H2 H3 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : isSubgroup H1 G) (_h2 : isSubgroup H2 G) (h3 : isSubgroup H3 G)
    (h12 : isSubgroup H1 H2) :
    isSubgroup (subMeet hG h1 h3) H2 :=
  th56 (th88 hG h1 h3).1 h12

/-- Mizar `GROUP_2:91`: `H1 ≤ H2 ∧ H1 ≤ H3 → H1 ≤ H2 /\ H3`. -/
theorem th91 {G H1 H2 H3 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G) (h3 : isSubgroup H3 G)
    (h12 : isSubgroup H1 H2) (h13 : isSubgroup H1 H3) :
    isSubgroup H1 (subMeet hG h2 h3) :=
  th57 h1 (subMeet_isSubgroup hG h2 h3)
    (fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨h12.2.2.1 x hx, h13.2.2.1 x hx⟩)

/-- Mizar `GROUP_2:92`: `H1 ≤ H2 → H1 /\ H3 ≤ H2 /\ H3`. -/
theorem th92 {G H1 H2 H3 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G) (h3 : isSubgroup H3 G)
    (h12 : isSubgroup H1 H2) :
    isSubgroup (subMeet hG h1 h3) (subMeet hG h2 h3) :=
  th91 hG (subMeet_isSubgroup hG h1 h3) h2 h3 (th90 hG h1 h2 h3 h12) (th88 hG h1 h3).2

/-- Mizar `GROUP_2:93`: `H1 finite ∨ H2 finite → H1 /\ H2 finite`. -/
theorem th93 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G)
    (hfin : FINSET_1.isFinite H1.carrier ∨ FINSET_1.isFinite H2.carrier) :
    FINSET_1.isFinite (subMeet hG h1 h2).carrier :=
  hfin.elim
    (fun h => FINSET_1.th1 (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).1) h)
    (fun h => FINSET_1.th1 (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).2) h)

-- ============================================================================
-- Section 4: Subset-Subgroup Products and Cosets (GROUP_2:Def12–Def14, Th94–Th133)
-- ============================================================================

/-- Mizar `GROUP_2:def 12` (left): `A * H = A * carr(H)`. -/
noncomputable def setSubMul (G : ALGSTR_0.MultMagma.{u}) (A : TarskiSet.{u})
    (H : ALGSTR_0.MultMagma.{u}) : TarskiSet.{u} :=
  setMul G A (carr H)

/-- Mizar `GROUP_2:def 12` (right): `H * A = carr(H) * A`. -/
noncomputable def subSetMul (G : ALGSTR_0.MultMagma.{u}) (H : ALGSTR_0.MultMagma.{u})
    (A : TarskiSet.{u}) : TarskiSet.{u} :=
  setMul G (carr H) A

/-- Mizar `GROUP_2:94`: `x ∈ A * H ↔ ∃ g1 g2 ∈ G, x = g1 * g2 ∧ g1 ∈ A ∧ g2 ∈ H`. -/
theorem th94 {G H : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) {A x : TarskiSet.{u}} :
    x ∈ setSubMul G A H ↔
      ∃ g1 g2, g1 ∈ G.carrier ∧ g2 ∈ G.carrier ∧ x = ALGSTR_0.mul G g1 g2 ∧ g1 ∈ A ∧ g2 ∈ H.carrier :=
  th8 hne

/-- Mizar `GROUP_2:95`: `x ∈ H * A ↔ ∃ g1 g2 ∈ G, x = g1 * g2 ∧ g1 ∈ H ∧ g2 ∈ A`. -/
theorem th95 {G H : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) {A x : TarskiSet.{u}} :
    x ∈ subSetMul G H A ↔
      ∃ g1 g2, g1 ∈ G.carrier ∧ g2 ∈ G.carrier ∧ x = ALGSTR_0.mul G g1 g2 ∧ g1 ∈ H.carrier ∧ g2 ∈ A :=
  th8 hne

/-- Mizar `GROUP_2:96`: `(A * B) * H = A * (B * H)`. -/
theorem th96 {G H : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    (hass : GROUP_1.isAssociative G) (A B : TarskiSet.{u}) :
    setSubMul G (setMul G A B) H = setMul G A (setSubMul G B H) :=
  th10 hne hass A B (carr H)

/-- Mizar `GROUP_2:97`: `(A * H) * B = A * (H * B)`. -/
theorem th97 {G H : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    (hass : GROUP_1.isAssociative G) (A B : TarskiSet.{u}) :
    setMul G (setSubMul G A H) B = setMul G A (subSetMul G H B) :=
  th10 hne hass A (carr H) B

/-- Mizar `GROUP_2:98`: `(H * A) * B = H * (A * B)`. -/
theorem th98 {G H : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    (hass : GROUP_1.isAssociative G) (A B : TarskiSet.{u}) :
    setMul G (subSetMul G H A) B = subSetMul G H (setMul G A B) :=
  th10 hne hass (carr H) A B

/-- Mizar `GROUP_2:99`: `(A * H1) * H2 = A * (H1 * carr H2)`. -/
theorem th99 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    (hass : GROUP_1.isAssociative G) (A : TarskiSet.{u}) :
    setSubMul G (setSubMul G A H1) H2 = setMul G A (subSetMul G H1 (carr H2)) :=
  th10 hne hass A (carr H1) (carr H2)

/-- Mizar `GROUP_2:100`: `(H1 * A) * H2 = H1 * (A * H2)`. -/
theorem th100 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    (hass : GROUP_1.isAssociative G) (A : TarskiSet.{u}) :
    setSubMul G (subSetMul G H1 A) H2 = subSetMul G H1 (setSubMul G A H2) :=
  th10 hne hass (carr H1) A (carr H2)

/-- Mizar `GROUP_2:101`: `(H1 * carr H2) * A = H1 * (H2 * A)`. -/
theorem th101 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    (hass : GROUP_1.isAssociative G) (A : TarskiSet.{u}) :
    setMul G (subSetMul G H1 (carr H2)) A = subSetMul G H1 (subSetMul G H2 A) :=
  th10 hne hass (carr H1) (carr H2) A

/-- Mizar `GROUP_2:102`: in a commutative group, `A * H = H * A`. -/
theorem th102 {G H : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    (hcomm : GROUP_1.isCommutative G) (A : TarskiSet.{u}) :
    setSubMul G A H = subSetMul G H A :=
  th25 hne hcomm A (carr H)

/-- Mizar `GROUP_2:def 13` (left coset): `a * H = a * carr(H)`. -/
noncomputable def lCoset (G : ALGSTR_0.MultMagma.{u}) (a : TarskiSet.{u})
    (H : ALGSTR_0.MultMagma.{u}) : TarskiSet.{u} :=
  lMul G a (carr H)

/-- Mizar `GROUP_2:def 13` (right coset): `H * a = carr(H) * a`. -/
noncomputable def rCoset (G : ALGSTR_0.MultMagma.{u}) (H : ALGSTR_0.MultMagma.{u})
    (a : TarskiSet.{u}) : TarskiSet.{u} :=
  rMul G (carr H) a

/-- Mizar `GROUP_2:103` (`Th103`): `x ∈ a * H ↔ ∃ g ∈ G, x = a * g ∧ g ∈ H`. -/
theorem th103 {G H : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) {a x : TarskiSet.{u}}
    (ha : a ∈ G.carrier) :
    x ∈ lCoset G a H ↔ ∃ g, g ∈ G.carrier ∧ x = ALGSTR_0.mul G a g ∧ g ∈ H.carrier :=
  th27 hne ha

/-- Mizar `GROUP_2:104` (`Th104`): `x ∈ H * a ↔ ∃ g ∈ G, x = g * a ∧ g ∈ H`. -/
theorem th104 {G H : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅) {a x : TarskiSet.{u}}
    (ha : a ∈ G.carrier) :
    x ∈ rCoset G H a ↔ ∃ g, g ∈ G.carrier ∧ x = ALGSTR_0.mul G g a ∧ g ∈ H.carrier :=
  th28 hne ha

/-- Mizar `GROUP_2:105`: `(a * b) * H = a * (b * H)`. -/
theorem th105 {G H : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    (hass : GROUP_1.isAssociative G) {a b : TarskiSet.{u}}
    (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    lCoset G (ALGSTR_0.mul G a b) H = lMul G a (lCoset G b H) :=
  th32 hne hass ha hb (carr H)

/-- Mizar `GROUP_2:106`: `(a * H) * b = a * (H * b)`. -/
theorem th106 {G H : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    (hass : GROUP_1.isAssociative G) (a b : TarskiSet.{u}) :
    rMul G (lCoset G a H) b = lMul G a (rCoset G H b) :=
  th33 hne hass a (carr H) b

/-- Mizar `GROUP_2:107`: `(H * a) * b = H * (a * b)`. -/
theorem th107 {G H : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    (hass : GROUP_1.isAssociative G) {a b : TarskiSet.{u}}
    (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    rMul G (rCoset G H a) b = rCoset G H (ALGSTR_0.mul G a b) :=
  th34 hne hass ha hb (carr H)

/-- Mizar `GROUP_2:108` (`Th108`): `a ∈ a * H ∧ a ∈ H * a`. -/
theorem th108 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : isSubgroup H G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    a ∈ lCoset G a H ∧ a ∈ rCoset G H a :=
  ⟨(th103 hG.1 ha).mpr ⟨GROUP_1.oneG G, one_mem hG.1, (mul_one hG ha).symm, th46 hG hH⟩,
   (th104 hG.1 ha).mpr ⟨GROUP_1.oneG G, one_mem hG.1, (one_mul hG ha).symm, th46 hG hH⟩⟩

/-- Mizar `GROUP_2:109`: `1_G * H = carr H ∧ H * 1_G = carr H`. -/
theorem th109 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G) :
    lCoset G (GROUP_1.oneG G) H = carr H ∧ rCoset G H (GROUP_1.oneG G) = carr H :=
  th37 hG hH.2.2.1

/-- Mizar `GROUP_2:110` (`Th110`): `(1).G * a = {a} ∧ a * (1).G = {a}`. -/
theorem th110 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    rCoset G (trivialSubgroup hG) a = TARSKI.singleton a ∧
      lCoset G a (trivialSubgroup hG) = TARSKI.singleton a := by
  constructor
  · exact (th18 hG.1 (one_mem hG.1) ha).trans (by rw [one_mul hG ha])
  · exact (th18 hG.1 ha (one_mem hG.1)).trans (by rw [mul_one hG ha])

/-- Mizar `GROUP_2:111` (`Th111`): `a * (Omega).G = G ∧ (Omega).G * a = G`. -/
theorem th111 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    lCoset G a (omegaSubgroup G) = G.carrier ∧ rCoset G (omegaSubgroup G) a = G.carrier :=
  ⟨(th36 hG ha).2, (th36 hG ha).1⟩

/-- Mizar `GROUP_2:112`: in a commutative group, `a * H = H * a`. -/
theorem th112 {G H : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ ∅)
    (hcomm : GROUP_1.isCommutative G) (a : TarskiSet.{u}) :
    lCoset G a H = rCoset G H a :=
  th38 hne hcomm a (carr H)

/-- Mizar `GROUP_2:113` (`Th113`): `a ∈ H ↔ a * H = carr H`. -/
theorem th113 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : isSubgroup H G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    a ∈ H.carrier ↔ lCoset G a H = carr H := by
  constructor
  · intro haH
    apply TARSKI.extensionality; intro x
    rw [th103 hG.1 ha]
    constructor
    · rintro ⟨g, _, rfl, hgH⟩; exact th50 hG.1 hH haH hgH
    · intro hxH
      have hxG := hH.2.2.1 x hxH
      refine ⟨ALGSTR_0.mul G (GROUP_1.invG G a) x, mul_mem hG.1 (inv_mem hG.1 a) hxG, ?_,
        th50 hG.1 hH (th51 hG hH haH) hxH⟩
      rw [← mul_assoc hG.2.2 ha (inv_mem hG.1 a) hxG, mul_inv_self hG ha, one_mul hG hxG]
  · intro heq
    have := (th108 hG hH ha).1
    rwa [heq] at this

/-- Mizar `GROUP_2:114` (`Th114`): `a * H = b * H ↔ b" * a ∈ H`. -/
theorem th114 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : isSubgroup H G) {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    lCoset G a H = lCoset G b H ↔ ALGSTR_0.mul G (GROUP_1.invG G b) a ∈ H.carrier := by
  constructor
  · intro heq
    have haB : a ∈ lCoset G b H := heq ▸ (th108 hG hH ha).1
    rcases (th103 hG.1 hb).mp haB with ⟨g, hgG, hag, hgH⟩
    have h1 : ALGSTR_0.mul G (GROUP_1.invG G b) a = g := by
      rw [hag, ← mul_assoc hG.2.2 (inv_mem hG.1 b) hb hgG, inv_mul_self hG hb, one_mul hG hgG]
    exact h1 ▸ hgH
  · intro hba
    have hbaEq : lCoset G (ALGSTR_0.mul G (GROUP_1.invG G b) a) H = carr H :=
      (th113 hG hH (mul_mem hG.1 (inv_mem hG.1 b) ha)).mp hba
    have h1 := congrArg (lMul G b) hbaEq
    rw [← th105 hG.1 hG.2.2 hb (mul_mem hG.1 (inv_mem hG.1 b) ha),
        ← mul_assoc hG.2.2 hb (inv_mem hG.1 b) ha, mul_inv_self hG hb, one_mul hG ha] at h1
    exact h1

/-- Mizar `GROUP_2:115` (`Th115`): `a * H = b * H ↔ a * H meets b * H`. -/
theorem th115 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : isSubgroup H G) {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    lCoset G a H = lCoset G b H ↔ ¬ XBOOLE_0.misses (lCoset G a H) (lCoset G b H) := by
  constructor
  · intro heq hm
    have haL := (th108 hG hH ha).1
    exact (XBOOLE_0.empty_iff a).mp (hm ▸ (XBOOLE_0.def4 _ _ a).mpr ⟨haL, heq ▸ haL⟩)
  · intro hmeet
    rcases XBOOLE_0.th7 hmeet with ⟨x, hx⟩
    have ⟨hxa, hxb⟩ := (XBOOLE_0.def4 _ _ x).mp hx
    rcases (th103 hG.1 ha).mp hxa with ⟨g1, hg1G, hxg1, hg1H⟩
    rcases (th103 hG.1 hb).mp hxb with ⟨g2, hg2G, hxg2, hg2H⟩
    apply (th114 hG hH ha hb).mpr
    have heq : ALGSTR_0.mul G a g1 = ALGSTR_0.mul G b g2 := hxg1.symm.trans hxg2
    have hba : ALGSTR_0.mul G (GROUP_1.invG G b) a = ALGSTR_0.mul G g2 (GROUP_1.invG G g1) := by
      -- Direct algebraic derivation:
      have h2 : ALGSTR_0.mul G (GROUP_1.invG G b) (ALGSTR_0.mul G a g1) = g2 := by
        rw [heq, ← mul_assoc hG.2.2 (inv_mem hG.1 b) hb hg2G, inv_mul_self hG hb, one_mul hG hg2G]
      have h3 := congrArg (fun t => ALGSTR_0.mul G t (GROUP_1.invG G g1)) h2
      rw [← mul_assoc hG.2.2 (inv_mem hG.1 b) ha hg1G,
          mul_assoc hG.2.2 (mul_mem hG.1 (inv_mem hG.1 b) ha) hg1G (inv_mem hG.1 g1),
          mul_inv_self hG hg1G, mul_one hG (mul_mem hG.1 (inv_mem hG.1 b) ha)] at h3
      exact h3
    rw [hba]
    exact th50 hG.1 hH hg2H (th51 hG hH hg1H)

/-- Mizar `GROUP_2:116` (`Th116`): `(a * b) * H ⊆ (a * H) * (b * H)`. -/
theorem th116 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : isSubgroup H G) {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    lCoset G (ALGSTR_0.mul G a b) H ⊆ setMul G (lCoset G a H) (lCoset G b H) := by
  intro x hx
  rcases (th103 hG.1 (mul_mem hG.1 ha hb)).mp hx with ⟨g, hgG, rfl, hgH⟩
  refine (th8 hG.1).mpr ⟨a, ALGSTR_0.mul G b g, ha, mul_mem hG.1 hb hgG,
    mul_assoc hG.2.2 ha hb hgG, (th108 hG hH ha).1,
    (th103 hG.1 hb).mpr ⟨g, hgG, rfl, hgH⟩⟩

/-- Mizar `GROUP_2:117`: `carr H ⊆ (a * H) * (a" * H) ∧ carr H ⊆ (a" * H) * (a * H)`. -/
theorem th117 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : isSubgroup H G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    carr H ⊆ setMul G (lCoset G a H) (lCoset G (GROUP_1.invG G a) H) ∧
      carr H ⊆ setMul G (lCoset G (GROUP_1.invG G a) H) (lCoset G a H) := by
  constructor
  · have h := th116 hG hH ha (inv_mem hG.1 a)
    rwa [mul_inv_self hG ha, (th109 hG hH).1] at h
  · have h := th116 hG hH (inv_mem hG.1 a) ha
    rwa [inv_mul_self hG ha, (th109 hG hH).1] at h

/-- Mizar `GROUP_2:118`: `(a |^ 2) * H ⊆ (a * H) * (a * H)`. -/
theorem th118 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : isSubgroup H G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    lCoset G (ALGSTR_0.mul G a a) H ⊆ setMul G (lCoset G a H) (lCoset G a H) :=
  th116 hG hH ha ha

/-- Mizar `GROUP_2:119` (`Th119`): `a ∈ H ↔ H * a = carr H`. -/
theorem th119 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : isSubgroup H G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    a ∈ H.carrier ↔ rCoset G H a = carr H := by
  constructor
  · intro haH
    apply TARSKI.extensionality; intro x
    rw [th104 hG.1 ha]
    constructor
    · rintro ⟨g, _, rfl, hgH⟩; exact th50 hG.1 hH hgH haH
    · intro hxH
      have hxG := hH.2.2.1 x hxH
      refine ⟨ALGSTR_0.mul G x (GROUP_1.invG G a), mul_mem hG.1 hxG (inv_mem hG.1 a), ?_,
        th50 hG.1 hH hxH (th51 hG hH haH)⟩
      rw [mul_assoc hG.2.2 hxG (inv_mem hG.1 a) ha, inv_mul_self hG ha, mul_one hG hxG]
  · intro heq
    have := (th108 hG hH ha).2
    rwa [heq] at this

/-- Mizar `GROUP_2:120` (`Th120`): `H * a = H * b ↔ b * a" ∈ H`. -/
theorem th120 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : isSubgroup H G) {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    rCoset G H a = rCoset G H b ↔ ALGSTR_0.mul G b (GROUP_1.invG G a) ∈ H.carrier := by
  constructor
  · intro heq
    have hbA : b ∈ rCoset G H a := heq.symm ▸ (th108 hG hH hb).2
    rcases (th104 hG.1 ha).mp hbA with ⟨g, hgG, hbg, hgH⟩
    have h1 : ALGSTR_0.mul G b (GROUP_1.invG G a) = g := by
      rw [hbg, mul_assoc hG.2.2 hgG ha (inv_mem hG.1 a), mul_inv_self hG ha, mul_one hG hgG]
    exact h1 ▸ hgH
  · intro hba
    have hbaEq : rCoset G H (ALGSTR_0.mul G b (GROUP_1.invG G a)) = carr H :=
      (th119 hG hH (mul_mem hG.1 hb (inv_mem hG.1 a))).mp hba
    have h1 : rMul G (rCoset G H (ALGSTR_0.mul G b (GROUP_1.invG G a))) a = rMul G (carr H) a := congrArg (fun S => rMul G S a) hbaEq
    rw [th107 hG.1 hG.2.2 (mul_mem hG.1 hb (inv_mem hG.1 a)) ha,
        mul_assoc hG.2.2 hb (inv_mem hG.1 a) ha, inv_mul_self hG ha, mul_one hG hb] at h1
    exact h1.symm

/-- Mizar `GROUP_2:121`: `H * a = H * b ↔ H * a meets H * b`. -/
theorem th121 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : isSubgroup H G) {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    rCoset G H a = rCoset G H b ↔ ¬ XBOOLE_0.misses (rCoset G H a) (rCoset G H b) := by
  constructor
  · intro heq hm
    have haR := (th108 hG hH ha).2
    exact (XBOOLE_0.empty_iff a).mp (hm ▸ (XBOOLE_0.def4 _ _ a).mpr ⟨haR, heq ▸ haR⟩)
  · intro hmeet
    rcases XBOOLE_0.th7 hmeet with ⟨x, hx⟩
    have ⟨hxa, hxb⟩ := (XBOOLE_0.def4 _ _ x).mp hx
    rcases (th104 hG.1 ha).mp hxa with ⟨g1, hg1G, hxg1, hg1H⟩
    rcases (th104 hG.1 hb).mp hxb with ⟨g2, hg2G, hxg2, hg2H⟩
    apply (th120 hG hH ha hb).mpr
    have heq : ALGSTR_0.mul G g1 a = ALGSTR_0.mul G g2 b := hxg1.symm.trans hxg2
    have h1 : ALGSTR_0.mul G (GROUP_1.invG G g2) (ALGSTR_0.mul G g1 a) = b := by
      rw [heq, ← mul_assoc hG.2.2 (inv_mem hG.1 g2) hg2G hb, inv_mul_self hG hg2G, one_mul hG hb]
    have h2 : ALGSTR_0.mul G b (GROUP_1.invG G a) = ALGSTR_0.mul G (GROUP_1.invG G g2) g1 := by
      rw [← h1, mul_assoc hG.2.2 (inv_mem hG.1 g2) (mul_mem hG.1 hg1G ha) (inv_mem hG.1 a),
          mul_assoc hG.2.2 hg1G ha (inv_mem hG.1 a), mul_inv_self hG ha, mul_one hG hg1G]
    rw [h2]
    exact th50 hG.1 hH (th51 hG hH hg2H) hg1H

/-- Mizar `GROUP_2:122` (`Th122`): `(H * a) * b ⊆ (H * a) * (H * b)`. -/
theorem th122 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : isSubgroup H G) {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    rMul G (rCoset G H a) b ⊆ setMul G (rCoset G H a) (rCoset G H b) := by
  intro x hx
  rw [th107 hG.1 hG.2.2 ha hb] at hx
  rcases (th104 hG.1 (mul_mem hG.1 ha hb)).mp hx with ⟨g, hgG, rfl, hgH⟩
  refine (th8 hG.1).mpr ⟨ALGSTR_0.mul G g a, b, mul_mem hG.1 hgG ha, hb,
    (mul_assoc hG.2.2 hgG ha hb).symm,
    (th104 hG.1 ha).mpr ⟨g, hgG, rfl, hgH⟩, (th108 hG hH hb).2⟩

/-- Mizar `GROUP_2:123`: `carr H ⊆ (H * a) * (H * a") ∧ carr H ⊆ (H * a") * (H * a)`. -/
theorem th123 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : isSubgroup H G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    carr H ⊆ setMul G (rCoset G H a) (rCoset G H (GROUP_1.invG G a)) ∧
      carr H ⊆ setMul G (rCoset G H (GROUP_1.invG G a)) (rCoset G H a) := by
  constructor
  · have h := th122 hG hH ha (inv_mem hG.1 a)
    rwa [th107 hG.1 hG.2.2 ha (inv_mem hG.1 a), mul_inv_self hG ha, (th109 hG hH).2] at h
  · have h := th122 hG hH (inv_mem hG.1 a) ha
    rwa [th107 hG.1 hG.2.2 (inv_mem hG.1 a) ha, inv_mul_self hG ha, (th109 hG hH).2] at h

/-- Mizar `GROUP_2:124`: `H * (a |^ 2) ⊆ (H * a) * (H * a)`. -/
theorem th124 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : isSubgroup H G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    rCoset G H (ALGSTR_0.mul G a a) ⊆ setMul G (rCoset G H a) (rCoset G H a) := by
  rw [← th107 hG.1 hG.2.2 ha ha]
  exact th122 hG hH ha ha

/-- Mizar `GROUP_2:125`: `a * (H1 /\ H2) = (a * H1) ∩ (a * H2)`. -/
theorem th125 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    lCoset G a (subMeet hG h1 h2) = lCoset G a H1 ∩ lCoset G a H2 := by
  apply TARSKI.extensionality; intro x
  rw [th103 hG.1 ha, XBOOLE_0.def4, th103 hG.1 ha, th103 hG.1 ha]
  constructor
  · rintro ⟨g, hgG, rfl, hg12⟩
    have ⟨hg1, hg2⟩ := (XBOOLE_0.def4 _ _ g).mp hg12
    exact ⟨⟨g, hgG, rfl, hg1⟩, ⟨g, hgG, rfl, hg2⟩⟩
  · rintro ⟨⟨g1, hg1G, rfl, hg1H⟩, ⟨g2, hg2G, heq, hg2H⟩⟩
    have h12 : g1 = g2 := mul_left_cancel hG ha hg1G hg2G heq
    exact ⟨g1, hg1G, rfl, (XBOOLE_0.def4 _ _ g1).mpr ⟨hg1H, h12 ▸ hg2H⟩⟩

/-- Mizar `GROUP_2:126`: `(H1 /\ H2) * a = (H1 * a) ∩ (H2 * a)`. -/
theorem th126 {G H1 H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h1 : isSubgroup H1 G) (h2 : isSubgroup H2 G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    rCoset G (subMeet hG h1 h2) a = rCoset G H1 a ∩ rCoset G H2 a := by
  apply TARSKI.extensionality; intro x
  rw [th104 hG.1 ha, XBOOLE_0.def4, th104 hG.1 ha, th104 hG.1 ha]
  constructor
  · rintro ⟨g, hgG, rfl, hg12⟩
    have ⟨hg1, hg2⟩ := (XBOOLE_0.def4 _ _ g).mp hg12
    exact ⟨⟨g, hgG, rfl, hg1⟩, ⟨g, hgG, rfl, hg2⟩⟩
  · rintro ⟨⟨g1, hg1G, rfl, hg1H⟩, ⟨g2, hg2G, heq, hg2H⟩⟩
    have h12 : g1 = g2 := mul_right_cancel hG ha hg1G hg2G heq
    exact ⟨g1, hg1G, rfl, (XBOOLE_0.def4 _ _ g1).mpr ⟨hg1H, h12 ▸ hg2H⟩⟩

/-- Mizar `GROUP_2:127`: conjugate `a * H2 * a"` is the carrier of a subgroup. -/
theorem th127 {G H2 : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (h2 : isSubgroup H2 G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    ∃ H1 : ALGSTR_0.MultMagma.{u}, isSubgroup H1 G ∧
      H1.carrier = rMul G (lCoset G a H2) (GROUP_1.invG G a) := by
  let A := rMul G (lCoset G a H2) (GROUP_1.invG G a)
  have hmemA : ∀ x, x ∈ A ↔ ∃ h, h ∈ H2.carrier ∧ x = ALGSTR_0.mul G (ALGSTR_0.mul G a h) (GROUP_1.invG G a) := by
    intro x
    rw [th28 hG.1 (inv_mem hG.1 a)]
    constructor
    · rintro ⟨y, _, rfl, hy⟩
      rcases (th103 hG.1 ha).mp hy with ⟨h, _, rfl, hh⟩
      exact ⟨h, hh, rfl⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨ALGSTR_0.mul G a h, mul_mem hG.1 ha (h2.2.2.1 h hh), rfl,
        (th103 hG.1 ha).mpr ⟨h, h2.2.2.1 h hh, rfl, hh⟩⟩
  have hAsub : A ⊆ G.carrier := setMul_sub G _ _
  have hAne : A ≠ ∅ := fun h0 => by
    have h1A : GROUP_1.oneG G ∈ A := (hmemA _).mpr ⟨GROUP_1.oneG G, th46 hG h2, by
      rw [mul_one hG ha, mul_inv_self hG ha]⟩
    rw [h0] at h1A; exact (XBOOLE_0.empty_iff _).mp h1A
  refine th52 hG hAsub hAne ?_ ?_
  · intro x y hx hy
    rcases (hmemA x).mp hx with ⟨h1, hh1, rfl⟩
    rcases (hmemA y).mp hy with ⟨h2', hh2, rfl⟩
    have hh1G := h2.2.2.1 h1 hh1
    have hh2G := h2.2.2.1 h2' hh2
    refine (hmemA _).mpr ⟨ALGSTR_0.mul G h1 h2', th50 hG.1 h2 hh1 hh2, ?_⟩
    rw [mul_assoc hG.2.2 (mul_mem hG.1 ha hh1G) (inv_mem hG.1 a) (mul_mem hG.1 (mul_mem hG.1 ha hh2G) (inv_mem hG.1 a)),
        ← mul_assoc hG.2.2 (inv_mem hG.1 a) (mul_mem hG.1 ha hh2G) (inv_mem hG.1 a),
        ← mul_assoc hG.2.2 (inv_mem hG.1 a) ha hh2G, inv_mul_self hG ha, one_mul hG hh2G,
        ← mul_assoc hG.2.2 (mul_mem hG.1 ha hh1G) hh2G (inv_mem hG.1 a),
        mul_assoc hG.2.2 ha hh1G hh2G]
  · intro x hx
    rcases (hmemA x).mp hx with ⟨h, hh, rfl⟩
    have hhG := h2.2.2.1 h hh
    refine (hmemA _).mpr ⟨GROUP_1.invG G h, th51 hG h2 hh, ?_⟩
    rw [inv_mul_rev hG (mul_mem hG.1 ha hhG) (inv_mem hG.1 a), inv_inv hG ha,
        inv_mul_rev hG ha hhG, ← mul_assoc hG.2.2 ha (inv_mem hG.1 h) (inv_mem hG.1 a)]

/-- Mizar `GROUP_2:128` (`Th128`): `a * H` and `b * H` are equipotent. -/
theorem th128 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    TARSKI.are_equipotent (lCoset G a H) (lCoset G b H) := by
  let k := ALGSTR_0.mul G b (GROUP_1.invG G a)
  have hkG : k ∈ G.carrier := mul_mem hG.1 hb (inv_mem hG.1 a)
  refine equipotent_of_bij (fun x => ALGSTR_0.mul G k x) ?_ ?_ ?_
  · intro x hx
    rcases (th103 hG.1 ha).mp hx with ⟨g, hgG, rfl, hgH⟩
    refine (th103 hG.1 hb).mpr ⟨g, hgG, ?_, hgH⟩
    rw [← mul_assoc hG.2.2 hkG ha hgG,
        mul_assoc hG.2.2 hb (inv_mem hG.1 a) ha, inv_mul_self hG ha, mul_one hG hb]
  · intro x1 x2 hx1 hx2 heq
    exact mul_left_cancel hG hkG (setMul_sub G _ _ x1 hx1) (setMul_sub G _ _ x2 hx2) heq
  · intro y hy
    rcases (th103 hG.1 hb).mp hy with ⟨g, hgG, rfl, hgH⟩
    refine ⟨ALGSTR_0.mul G a g, (th103 hG.1 ha).mpr ⟨g, hgG, rfl, hgH⟩, ?_⟩
    rw [← mul_assoc hG.2.2 hkG ha hgG,
        mul_assoc hG.2.2 hb (inv_mem hG.1 a) ha, inv_mul_self hG ha, mul_one hG hb]

/-- Mizar `GROUP_2:129` (`Th129`): `a * H` and `H * b` are equipotent. -/
theorem th129 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : isSubgroup H G) {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    TARSKI.are_equipotent (lCoset G a H) (rCoset G H b) := by
  refine equipotent_of_bij (fun x => ALGSTR_0.mul G (ALGSTR_0.mul G (GROUP_1.invG G x) a) b) ?_ ?_ ?_
  · intro x hx
    rcases (th103 hG.1 ha).mp hx with ⟨g, hgG, rfl, hgH⟩
    refine (th104 hG.1 hb).mpr ⟨GROUP_1.invG G g, inv_mem hG.1 g, ?_, th51 hG hH hgH⟩
    rw [inv_mul_rev hG ha hgG, mul_assoc hG.2.2 (inv_mem hG.1 g) (inv_mem hG.1 a) ha,
        inv_mul_self hG ha, mul_one hG (inv_mem hG.1 g)]
  · intro x1 x2 hx1 hx2 heq
    have hx1G := setMul_sub G _ _ x1 hx1
    have hx2G := setMul_sub G _ _ x2 hx2
    have h1 := mul_right_cancel hG hb (mul_mem hG.1 (inv_mem hG.1 x1) ha)
      (mul_mem hG.1 (inv_mem hG.1 x2) ha) heq
    have h2 := mul_right_cancel hG ha (inv_mem hG.1 x1) (inv_mem hG.1 x2) h1
    have h3 := congrArg (GROUP_1.invG G) h2
    rwa [inv_inv hG hx1G, inv_inv hG hx2G] at h3
  · intro y hy
    rcases (th104 hG.1 hb).mp hy with ⟨g, hgG, rfl, hgH⟩
    refine ⟨ALGSTR_0.mul G a (GROUP_1.invG G g),
      (th103 hG.1 ha).mpr ⟨GROUP_1.invG G g, inv_mem hG.1 g, rfl, th51 hG hH hgH⟩, ?_⟩
    rw [inv_mul_rev hG ha (inv_mem hG.1 g), inv_inv hG hgG,
        mul_assoc hG.2.2 hgG (inv_mem hG.1 a) ha, inv_mul_self hG ha, mul_one hG hgG]

/-- Mizar `GROUP_2:130` (`Th130`): `H * a` and `H * b` are equipotent. -/
theorem th130 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : isSubgroup H G) {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    TARSKI.are_equipotent (rCoset G H a) (rCoset G H b) := by
  have h1 : TARSKI.are_equipotent (rCoset G H a) (lCoset G a H) := by
    rcases th129 hG hH ha ha with ⟨Z, hL, hR, hB⟩
    exact ⟨RELAT_1.converse Z,
      fun y hy => let ⟨x, hx, hxy⟩ := hR y hy; ⟨x, hx, (RELAT_1.def7 Z y x).mpr hxy⟩,
      fun x hx => let ⟨y, hy, hxy⟩ := hL x hx; ⟨y, hy, (RELAT_1.def7 Z y x).mpr hxy⟩,
      fun x y z u h1 h2 => (hB y x u z ((RELAT_1.def7 Z x y).mp h1) ((RELAT_1.def7 Z z u).mp h2)).symm⟩
  exact WELLORD2.th15 h1 (th129 hG hH ha hb)

/-- Mizar `GROUP_2:131` (`Th131`): `carr H` is equipotent to `a * H` and `H * a`. -/
theorem th131 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : isSubgroup H G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    TARSKI.are_equipotent (carr H) (lCoset G a H) ∧
      TARSKI.are_equipotent (carr H) (rCoset G H a) := by
  have h1 := th128 (H := H) hG (one_mem hG.1) ha
  have h2 := th129 hG hH (one_mem hG.1) ha
  rw [(th109 hG hH).1] at h1 h2
  exact ⟨h1, h2⟩

/-- Mizar `GROUP_2:132`: `card H = card (a * H) ∧ card H = card (H * a)`. -/
theorem th132 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : isSubgroup H G) {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    CARD_1.card H.carrier = CARD_1.card (lCoset G a H) ∧
      CARD_1.card H.carrier = CARD_1.card (rCoset G H a) :=
  ⟨(CARD_1.th5 _ _).mp (th131 hG hH ha).1, (CARD_1.th5 _ _).mp (th131 hG hH ha).2⟩

/-- Mizar `GROUP_2:133` (`Th133`): finite coset cardinality equals `card H`. -/
theorem th133 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hH : isSubgroup H G) (hHfin : FINSET_1.isFinite H.carrier)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    FINSET_1.isFinite (lCoset G a H) ∧ FINSET_1.isFinite (rCoset G H a) ∧
      CARD_1.card H.carrier = CARD_1.card (lCoset G a H) ∧
      CARD_1.card H.carrier = CARD_1.card (rCoset G H a) :=
  ⟨CARD_1.th38 (th131 hG hH ha).1 hHfin, CARD_1.th38 (th131 hG hH ha).2 hHfin,
   (th132 hG hH ha).1, (th132 hG hH ha).2⟩

-- ============================================================================
-- Section 5: Coset Families, Index, and Lagrange's Theorem (Def15–Def18, Th134–Th156)
-- ============================================================================

/-- Mizar `GROUP_2:def 15`: `Left_Cosets H = { A ⊆ G | ∃ a ∈ G, A = a * H }`. -/
noncomputable def LeftCosets (G H : ALGSTR_0.MultMagma.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool G.carrier)
    (fun A => ∃ a, a ∈ G.carrier ∧ A = lCoset G a H))

theorem mem_LeftCosets_iff {G H : ALGSTR_0.MultMagma.{u}} {A : TarskiSet.{u}} :
    A ∈ LeftCosets G H ↔ ∃ a, a ∈ G.carrier ∧ A = lCoset G a H := by
  have hsp := Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.bool G.carrier)
    (fun A => ∃ a, a ∈ G.carrier ∧ A = lCoset G a H)) A
  exact ⟨fun h => (hsp.mp h).2, fun ⟨a, ha, hA⟩ =>
    hsp.mpr ⟨(ZFMISC_1.def1 G.carrier A).mpr (hA ▸ setMul_sub G _ _), a, ha, hA⟩⟩

/-- Mizar `GROUP_2:def 16`: `Right_Cosets H = { A ⊆ G | ∃ a ∈ G, A = H * a }`. -/
noncomputable def RightCosets (G H : ALGSTR_0.MultMagma.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool G.carrier)
    (fun A => ∃ a, a ∈ G.carrier ∧ A = rCoset G H a))

theorem mem_RightCosets_iff {G H : ALGSTR_0.MultMagma.{u}} {A : TarskiSet.{u}} :
    A ∈ RightCosets G H ↔ ∃ a, a ∈ G.carrier ∧ A = rCoset G H a := by
  have hsp := Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.bool G.carrier)
    (fun A => ∃ a, a ∈ G.carrier ∧ A = rCoset G H a)) A
  exact ⟨fun h => (hsp.mp h).2, fun ⟨a, ha, hA⟩ =>
    hsp.mpr ⟨(ZFMISC_1.def1 G.carrier A).mpr (hA ▸ setMul_sub G _ _), a, ha, hA⟩⟩

/-- Mizar `GROUP_2:134`: if `G` is finite, `Right_Cosets H` and `Left_Cosets H` are finite. -/
theorem th134 {G H : ALGSTR_0.MultMagma.{u}} (hGfin : FINSET_1.isFinite G.carrier) :
    FINSET_1.isFinite (RightCosets G H) ∧ FINSET_1.isFinite (LeftCosets G H) := by
  have hB : FINSET_1.isFinite (ZFMISC_1.bool G.carrier) := FINSET_1.bool_isFinite hGfin
  exact ⟨FINSET_1.th1 (fun A hA => (ZFMISC_1.def1 G.carrier A).mpr
      (by rcases mem_RightCosets_iff.mp hA with ⟨_, _, rfl⟩; exact setMul_sub G _ _)) hB,
    FINSET_1.th1 (fun A hA => (ZFMISC_1.def1 G.carrier A).mpr
      (by rcases mem_LeftCosets_iff.mp hA with ⟨_, _, rfl⟩; exact setMul_sub G _ _)) hB⟩

/-- Mizar `GROUP_2:135`: `carr H ∈ Left_Cosets H ∧ carr H ∈ Right_Cosets H`. -/
theorem th135 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G) :
    carr H ∈ LeftCosets G H ∧ carr H ∈ RightCosets G H :=
  ⟨mem_LeftCosets_iff.mpr ⟨GROUP_1.oneG G, one_mem hG.1, (th109 hG hH).1.symm⟩,
   mem_RightCosets_iff.mpr ⟨GROUP_1.oneG G, one_mem hG.1, (th109 hG hH).2.symm⟩⟩

/-- Mizar `GROUP_2:136` (`Th136`): `Left_Cosets H` and `Right_Cosets H` are equipotent. -/
theorem th136 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G) :
    TARSKI.are_equipotent (LeftCosets G H) (RightCosets G H) := by
  refine equipotent_of_bij (fun A => setInv G A) ?_ ?_ ?_
  · intro A hA
    rcases mem_LeftCosets_iff.mp hA with ⟨a, ha, rfl⟩
    refine mem_RightCosets_iff.mpr ⟨GROUP_1.invG G a, inv_mem hG.1 a, ?_⟩
    unfold lCoset rCoset lMul rMul
    rw [th11 hG, th77 hG hH, th3 hG.1 ha]
  · intro A1 A2 hA1 hA2 heq
    have hinvInv : ∀ A, A ⊆ G.carrier → setInv G (setInv G A) = A := fun A hAsub => by
      apply TARSKI.extensionality; intro x
      rw [th2 hG.1]
      constructor
      · rintro ⟨y, _, rfl, hy⟩
        rcases (th2 hG.1).mp hy with ⟨g, hgG, rfl, hgA⟩
        rwa [inv_inv hG hgG]
      · intro hxA
        have hxG := hAsub x hxA
        exact ⟨GROUP_1.invG G x, inv_mem hG.1 x, (inv_inv hG hxG).symm,
          (th2 hG.1).mpr ⟨x, hxG, rfl, hxA⟩⟩
    have h1sub : A1 ⊆ G.carrier := by rcases mem_LeftCosets_iff.mp hA1 with ⟨_, _, rfl⟩; exact setMul_sub G _ _
    have h2sub : A2 ⊆ G.carrier := by rcases mem_LeftCosets_iff.mp hA2 with ⟨_, _, rfl⟩; exact setMul_sub G _ _
    have h3 := congrArg (setInv G) heq
    rwa [hinvInv A1 h1sub, hinvInv A2 h2sub] at h3
  · intro B hB
    rcases mem_RightCosets_iff.mp hB with ⟨a, ha, rfl⟩
    refine ⟨lCoset G (GROUP_1.invG G a) H,
      mem_LeftCosets_iff.mpr ⟨GROUP_1.invG G a, inv_mem hG.1 a, rfl⟩, ?_⟩
    unfold lCoset rCoset lMul rMul
    rw [th11 hG, th77 hG hH, th3 hG.1 (inv_mem hG.1 a), inv_inv hG ha]

/-- Mizar `GROUP_2:137` (`Th137`): `⋃ Left_Cosets H = G ∧ ⋃ Right_Cosets H = G`. -/
theorem th137 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G) :
    TARSKI.union (LeftCosets G H) = G.carrier ∧ TARSKI.union (RightCosets G H) = G.carrier := by
  constructor <;> apply TARSKI.extensionality <;> intro x
  · rw [TARSKI.def4]
    constructor
    · rintro ⟨A, hxA, hAL⟩
      rcases mem_LeftCosets_iff.mp hAL with ⟨_, _, rfl⟩
      exact setMul_sub G _ _ x hxA
    · intro hxG
      exact ⟨lCoset G x H, (th108 hG hH hxG).1, mem_LeftCosets_iff.mpr ⟨x, hxG, rfl⟩⟩
  · rw [TARSKI.def4]
    constructor
    · rintro ⟨A, hxA, hAR⟩
      rcases mem_RightCosets_iff.mp hAR with ⟨_, _, rfl⟩
      exact setMul_sub G _ _ x hxA
    · intro hxG
      exact ⟨rCoset G H x, (th108 hG hH hxG).2, mem_RightCosets_iff.mpr ⟨x, hxG, rfl⟩⟩

/-- Mizar `GROUP_2:138` (`Th138`): `A ∈ Left_Cosets ((1).G) ↔ ∃ a ∈ G, A = {a}`. -/
theorem th138 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) {A : TarskiSet.{u}} :
    A ∈ LeftCosets G (trivialSubgroup hG) ↔ ∃ a, a ∈ G.carrier ∧ A = TARSKI.singleton a := by
  rw [mem_LeftCosets_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, (th110 hG ha).2⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, (th110 hG ha).2.symm⟩

/-- Mizar `GROUP_2:139`: `A ∈ Right_Cosets ((1).G) ↔ ∃ a ∈ G, A = {a}`. -/
theorem th139 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) {A : TarskiSet.{u}} :
    A ∈ RightCosets G (trivialSubgroup hG) ↔ ∃ a, a ∈ G.carrier ∧ A = TARSKI.singleton a := by
  rw [mem_RightCosets_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, (th110 hG ha).1⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, (th110 hG ha).1.symm⟩

/-- Mizar `GROUP_2:140`: `Left_Cosets H = {{a} | a ∈ G} → H = (1).G`. -/
theorem th140 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G)
    (heq : LeftCosets G H = LeftCosets G (trivialSubgroup hG)) :
    H = trivialSubgroup hG := by
  have h1 : carr H ∈ LeftCosets G (trivialSubgroup hG) := heq ▸ (th135 hG hH).1
  rcases (th138 hG).mp h1 with ⟨a, _, hc⟩
  have h1H : GROUP_1.oneG G ∈ TARSKI.singleton a := hc ▸ th46 hG hH
  have ha1 : GROUP_1.oneG G = a := (TARSKI.def1 a (GROUP_1.oneG G)).mp h1H
  exact th59 hH (trivialSubgroup_isSubgroup hG) (hc.trans (ha1 ▸ rfl))

/-- Mizar `GROUP_2:141`: `Right_Cosets H = {{a} | a ∈ G} → H = (1).G`. -/
theorem th141 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G)
    (heq : RightCosets G H = RightCosets G (trivialSubgroup hG)) :
    H = trivialSubgroup hG := by
  have h1 : carr H ∈ RightCosets G (trivialSubgroup hG) := heq ▸ (th135 hG hH).2
  rcases (th139 hG).mp h1 with ⟨a, _, hc⟩
  have h1H : GROUP_1.oneG G ∈ TARSKI.singleton a := hc ▸ th46 hG hH
  have ha1 : GROUP_1.oneG G = a := (TARSKI.def1 a (GROUP_1.oneG G)).mp h1H
  exact th59 hH (trivialSubgroup_isSubgroup hG) (hc.trans (ha1 ▸ rfl))

/-- Mizar `GROUP_2:142` (`Th142`): `Left_Cosets (Omega).G = {G} ∧ Right_Cosets (Omega).G = {G}`. -/
theorem th142 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    LeftCosets G (omegaSubgroup G) = TARSKI.singleton G.carrier ∧
      RightCosets G (omegaSubgroup G) = TARSKI.singleton G.carrier := by
  constructor <;> apply TARSKI.extensionality <;> intro A
  · rw [mem_LeftCosets_iff, TARSKI.def1]
    exact ⟨fun ⟨a, ha, hA⟩ => hA.trans (th111 hG ha).1,
      fun hA => ⟨GROUP_1.oneG G, one_mem hG.1, hA.trans (th111 hG (one_mem hG.1)).1.symm⟩⟩
  · rw [mem_RightCosets_iff, TARSKI.def1]
    exact ⟨fun ⟨a, ha, hA⟩ => hA.trans (th111 hG ha).2,
      fun hA => ⟨GROUP_1.oneG G, one_mem hG.1, hA.trans (th111 hG (one_mem hG.1)).2.symm⟩⟩

/-- Mizar `GROUP_2:143`: `Left_Cosets H = {G} → H = G`. -/
theorem th143 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G)
    (heq : LeftCosets G H = TARSKI.singleton G.carrier) : H = G := by
  have h1 : carr H ∈ TARSKI.singleton G.carrier := heq ▸ (th135 hG hH).1
  exact th59 hH (th54 hG) ((TARSKI.def1 G.carrier (carr H)).mp h1)

/-- Mizar `GROUP_2:144`: `Right_Cosets H = {G} → H = G`. -/
theorem th144 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G)
    (heq : RightCosets G H = TARSKI.singleton G.carrier) : H = G := by
  have h1 : carr H ∈ TARSKI.singleton G.carrier := heq ▸ (th135 hG hH).2
  exact th59 hH (th54 hG) ((TARSKI.def1 G.carrier (carr H)).mp h1)

/-- Mizar `GROUP_2:def 17` / `def 18`: `Index H = card (Left_Cosets H)` (and `index H` for finite). -/
noncomputable def Index (G H : ALGSTR_0.MultMagma.{u}) : TarskiSet.{u} :=
  CARD_1.card (LeftCosets G H)

/-- Mizar `GROUP_2:145`: `Index H = card (Left_Cosets H) ∧ Index H = card (Right_Cosets H)`. -/
theorem th145 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G) :
    Index G H = CARD_1.card (LeftCosets G H) ∧ Index G H = CARD_1.card (RightCosets G H) :=
  ⟨rfl, (CARD_1.th5 _ _).mp (th136 hG hH)⟩

/-- Mizar `GROUP_2:146`: finite cosets have equal cardinality `Index H`. -/
theorem th146 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G)
    (hfin : FINSET_1.isFinite (LeftCosets G H)) :
    FINSET_1.isFinite (LeftCosets G H) ∧ FINSET_1.isFinite (RightCosets G H) ∧
      Index G H = CARD_1.card (LeftCosets G H) ∧ Index G H = CARD_1.card (RightCosets G H) :=
  ⟨hfin, CARD_1.th38 (th136 hG hH) hfin, rfl, (CARD_1.th5 _ _).mp (th136 hG hH)⟩

/-- Mizar `GROUP_2:156` (`Lm5`): finite union of pairwise-disjoint `k`-element sets has card `k * card X`. -/
theorem th156 {X k : TarskiSet.{u}} (hX : FINSET_1.isFinite X) (hk : ORDINAL1.isNatural k)
    (hmem : ∀ Y, Y ∈ X → FINSET_1.isFinite Y ∧ CARD_1.card Y = k)
    (hdisj : ∀ Y Z, Y ∈ X → Z ∈ X → Y ≠ Z → XBOOLE_0.misses Y Z) :
    FINSET_1.isFinite (TARSKI.union X) ∧ CARD_1.card (TARSKI.union X) = k *ᶜ CARD_1.card X := by
  refine FINSET_1.sch_Finite (fun B => B ⊆ X →
    FINSET_1.isFinite (TARSKI.union B) ∧ CARD_1.card (TARSKI.union B) = k *ᶜ CARD_1.card B) hX ?_ ?_ (fun _ h => h)
  · intro _
    rw [ZFMISC_1.th2, CARD_1.th27,
        XCMPLX_0.mul_real (XREAL_0.natural_isReal hk) (XREAL_0.natural_isReal ORDINAL1.empty_isNatural),
        ARYTM_0.th12 (XREAL_0.natural_isReal hk) (XREAL_0.natural_isReal ORDINAL1.empty_isNatural) rfl]
    exact ⟨FINSET_1.empty_isFinite, rfl⟩
  · intro Y B hYX hBX ih hYBX
    by_cases hYB : Y ∈ B
    · have heq : B ∪ TARSKI.singleton Y = B :=
        XBOOLE_0.union_comm (TARSKI.singleton Y) B ▸
          XBOOLE_1.th12 (fun z hz => ((TARSKI.def1 Y z).mp hz) ▸ hYB)
      rw [heq]; exact ih hBX
    · have ⟨hUBfin, hUBcard⟩ := ih hBX
      have ⟨hYfin, hYcard⟩ := hmem Y hYX
      have hBfin : FINSET_1.isFinite B := FINSET_1.th1 hBX hX
      have hUeq : TARSKI.union (B ∪ TARSKI.singleton Y) = TARSKI.union B ∪ Y := by
        rw [ZFMISC_1.th78, ZFMISC_1.th25]
      have hmiss : XBOOLE_0.misses (TARSKI.union B) Y := by
        apply XBOOLE_0.empty_eq
        rintro ⟨x, hx⟩
        have ⟨hxUB, hxY⟩ := (XBOOLE_0.def4 _ _ x).mp hx
        rcases (TARSKI.def4 B x).mp hxUB with ⟨Z, hxZ, hZB⟩
        have hZY : Z ≠ Y := fun h => hYB (h ▸ hZB)
        exact (XBOOLE_0.empty_iff x).mp (hdisj Z Y (hBX Z hZB) hYX hZY ▸
          (XBOOLE_0.def4 Z Y x).mpr ⟨hxZ, hxY⟩)
      rw [hUeq]
      refine ⟨FINSET_1.union_isFinite hUBfin hYfin, ?_⟩
      rw [CARD_2.th40 hUBfin hYfin hmiss, hUBcard, hYcard, CARD_2.th41 hBfin hYB]
      have hkC := XREAL_0.real_isComplex (XREAL_0.natural_isReal hk)
      have hBC := XREAL_0.real_isComplex (XREAL_0.natural_isReal (CARD_1.card_finite_mem_omega hBfin))
      have h1nat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) :=
        one_isNat
      have h1R : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := XREAL_0.natural_isReal h1nat
      have hk1 : k *ᶜ FUNCT_3.one = k := by
        rw [XCMPLX_0.mul_real (XREAL_0.natural_isReal hk) h1R,
            ARYTM_0.th19 (XREAL_0.natural_isReal hk) ((XREAL_0.def1 _).mp h1R) rfl]
      rw [XCMPLX_1.th8 hkC hBC (XREAL_0.real_isComplex h1R), hk1]

/-- Mizar `GROUP_2:147` (`Th147`, Lagrange's Theorem): `card G = card H * Index H`. -/
theorem th147 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hGfin : FINSET_1.isFinite G.carrier) (hH : isSubgroup H G) :
    CARD_1.card G.carrier = CARD_1.card H.carrier *ᶜ Index G H := by
  have hLfin := (th134 (H := H) hGfin).2
  have hHfin := th39 hGfin hH
  have hkNat := CARD_1.card_finite_mem_omega hHfin
  have h := th156 hLfin hkNat
    (fun Y hY => by
      rcases mem_LeftCosets_iff.mp hY with ⟨a, ha, rfl⟩
      have h133 := th133 hG hH hHfin ha
      exact ⟨h133.1, h133.2.2.1.symm⟩)
    (fun Y Z hY hZ hne => by
      rcases mem_LeftCosets_iff.mp hY with ⟨a, ha, rfl⟩
      rcases mem_LeftCosets_iff.mp hZ with ⟨b, hb, rfl⟩
      exact Classical.byContradiction fun hnm => hne ((th115 hG hH ha hb).mpr hnm))
  rw [(th137 hG hH).1] at h
  exact h.2

/-- Mizar `GROUP_2:148`: Lagrange's divisibility theorem `card H divides card G`. -/
theorem th148 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hGfin : FINSET_1.isFinite G.carrier) (hH : isSubgroup H G) :
    INT_1.divides (CARD_1.card H.carrier) (CARD_1.card G.carrier) :=
  ⟨Index G H, INT_1.natural_isInteger (CARD_1.card_finite_mem_omega (th134 (H := H) hGfin).2),
   th147 hG hGfin hH⟩

/-- Mizar `GROUP_2:149`: index multiplicativity `Index_G(I) = Index_H(I) * Index_G(H)`. -/
theorem th149 {G H I : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hGfin : FINSET_1.isFinite G.carrier)
    (hH : isSubgroup H G) (hI : isSubgroup I G) (hIH : isSubgroup I H) :
    Index G I = Index H I *ᶜ Index G H := by
  have h1 := th147 hG hGfin hI
  have h2 := th147 hG hGfin hH
  have h3 := th147 (isSubgroup_isGroup hG hH) (th39 hGfin hH) hIH
  have hIfin := th39 hGfin hI
  have hcI_ne : CARD_1.card I.carrier ≠ ∅ := fun h0 =>
    hI.1 (CARD_1.th26 (h0 ▸ CARD_1.def2 I.carrier))
  have hcI := XREAL_0.real_isComplex (XREAL_0.natural_isReal (CARD_1.card_finite_mem_omega hIfin))
  have hIndGI : XCMPLX_0.isComplex (Index G I) := XREAL_0.real_isComplex (XREAL_0.natural_isReal (CARD_1.card_finite_mem_omega (th134 (H := I) hGfin).2))
  have hIndHI : XCMPLX_0.isComplex (Index H I) := XREAL_0.real_isComplex (XREAL_0.natural_isReal (CARD_1.card_finite_mem_omega (th134 (H := I) (th39 hGfin hH)).2))
  have hIndGH : XCMPLX_0.isComplex (Index G H) := XREAL_0.real_isComplex (XREAL_0.natural_isReal (CARD_1.card_finite_mem_omega (th134 (H := H) hGfin).2))
  have heq : Index G I *ᶜ CARD_1.card I.carrier =
      (Index H I *ᶜ Index G H) *ᶜ CARD_1.card I.carrier := by
    rw [XCMPLX_0.mul_comm hIndGI hcI,
        XCMPLX_0.mul_comm (XCMPLX_0.mul_isComplex hIndHI hIndGH) hcI,
        ← h1, h2, h3]
    exact (XCMPLX_1.th4 hcI hIndHI hIndGH).symm
  exact XCMPLX_1.th5 hIndGI (XCMPLX_0.mul_isComplex hIndHI hIndGH) hcI hcI_ne heq

/-- Mizar `GROUP_2:150`: `Index (Omega).G = 1`. -/
theorem th150 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    Index G (omegaSubgroup G) = CARD_1.num1 := by
  unfold Index; rw [(th142 hG).1]; exact CARD_1.th30 G.carrier

/-- Mizar `GROUP_2:151`: `Left_Cosets H finite ∧ Index H = 1 → H = G`. -/
theorem th151 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G)
    (hfin : FINSET_1.isFinite (LeftCosets G H))
    (hidx : Index G H = CARD_1.num1) : H = G := by
  have hsub : TARSKI.singleton (carr H) ⊆ LeftCosets G H :=
    fun x hx => ((TARSKI.def1 _ x).mp hx) ▸ (th135 hG hH).1
  have hLcEq : LeftCosets G H = TARSKI.singleton (carr H) :=
    (finite_sub_eq_of_card_eq hfin hsub ((CARD_1.th30 (carr H)).trans hidx.symm)).symm
  have hU : TARSKI.union (LeftCosets G H) = carr H := by
    rw [hLcEq]; exact ZFMISC_1.th25
  rw [(th137 hG hH).1] at hU
  exact th59 hH (th54 hG) hU.symm


/-- Mizar `GROUP_2:152`: `Index ((1).G) = card G`. -/
theorem th152 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) :
    Index G (trivialSubgroup hG) = CARD_1.card G.carrier := by
  symm
  apply (CARD_1.th5 _ _).mp
  refine equipotent_of_bij (fun a => TARSKI.singleton a) ?_ ?_ ?_
  · intro a ha; exact (th138 hG).mpr ⟨a, ha, rfl⟩
  · intro a1 a2 _ _ heq; exact (TARSKI.def1 a2 a1).mp (heq ▸ (TARSKI.def1 a1 a1).mpr rfl)
  · intro A hA; rcases (th138 hG).mp hA with ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩

/-- Mizar `GROUP_2:153`: for finite `G`, `Index ((1).G) = card G`. -/
theorem th153 {G : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (_hGfin : FINSET_1.isFinite G.carrier) :
    Index G (trivialSubgroup hG) = CARD_1.card G.carrier :=
  th152 hG

/-- Mizar `GROUP_2:154` (`Th154`): for finite `G`, `Index H = card G → H = (1).G`. -/
theorem th154 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G)
    (hGfin : FINSET_1.isFinite G.carrier) (hH : isSubgroup H G)
    (hidx : Index G H = CARD_1.card G.carrier) :
    H = trivialSubgroup hG := by
  have hLag := th147 hG hGfin hH
  rw [hidx] at hLag
  have hcG_ne : CARD_1.card G.carrier ≠ ∅ := fun h0 =>
    hG.1 (CARD_1.th26 (h0 ▸ CARD_1.def2 G.carrier))
  have hcG := XREAL_0.real_isComplex (XREAL_0.natural_isReal (CARD_1.card_finite_mem_omega hGfin))
  have hcH := XREAL_0.real_isComplex (XREAL_0.natural_isReal (CARD_1.card_finite_mem_omega (th39 hGfin hH)))
  have h1eq : (CARD_1.num1 : TarskiSet.{u}) = FUNCT_3.one := CARD_1.th49
  have h1nat : ORDINAL1.isNatural (CARD_1.num1 : TarskiSet.{u}) :=
    ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural
  have h1C : XCMPLX_0.isComplex (CARD_1.num1 : TarskiSet.{u}) :=
    XREAL_0.real_isComplex (XREAL_0.natural_isReal h1nat)
  have hmul : CARD_1.num1 *ᶜ CARD_1.card G.carrier = CARD_1.card H.carrier *ᶜ CARD_1.card G.carrier := by
    rw [← hLag, XCMPLX_0.mul_comm h1C hcG, h1eq,
        XCMPLX_0.mul_real (XREAL_0.natural_isReal (CARD_1.card_finite_mem_omega hGfin))
          (XREAL_0.natural_isReal (h1eq ▸ h1nat)),
        ARYTM_0.th19 (XREAL_0.natural_isReal (CARD_1.card_finite_mem_omega hGfin))
          ((XREAL_0.def1 _).mp (XREAL_0.natural_isReal (h1eq ▸ h1nat))) rfl]
  have hcH1 : CARD_1.card H.carrier = CARD_1.num1 :=
    (XCMPLX_1.th5 h1C hcH hcG hcG_ne hmul).symm
  exact th70 hG hH (th39 hGfin hH) hcH1

/-- Mizar `GROUP_2:155`: `Left_Cosets H finite ∧ Index H = card G → G finite ∧ H = (1).G`. -/
theorem th155 {G H : ALGSTR_0.MultMagma.{u}} (hG : GROUP_1.isGroup G) (hH : isSubgroup H G)
    (hLfin : FINSET_1.isFinite (LeftCosets G H))
    (hidx : Index G H = CARD_1.card G.carrier) :
    FINSET_1.isFinite G.carrier ∧ H = trivialSubgroup hG := by
  have hGfin : FINSET_1.isFinite G.carrier := by
    have heq : TARSKI.are_equipotent (LeftCosets G H) G.carrier :=
      (CARD_1.th5 _ _).mpr hidx
    exact CARD_1.th38 heq hLfin
  exact ⟨hGfin, th154 hG hGfin hH hidx⟩

end GROUP_2
