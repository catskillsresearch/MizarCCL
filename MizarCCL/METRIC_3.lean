/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under GPL-3.0.
See `doc/COPYING.*`.
-/
module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.MCART_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.BINOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.NAT_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.SQUARE_1
public import MizarCCL.STRUCT_0
public import MizarCCL.METRIC_1

/-!
# METRIC_3 — Cartesian Products of Metric Spaces

Lean 4 translation of Mizar's `METRIC_3` (`vendor/mml/metric_3.miz`,
*Cartesian Products of Metric Spaces*, by Stanisława Kanas and Adam Lecko).

Covers:
- All 3 schemes: `sch_LambdaMCART`, `sch_LambdaMCART1`, `sch_LambdaMCART2`.
- All 23 definitions (`Def1`–`Def23`):
  - L1 product metrics & spaces: `dist_cart2`, `dist2`, `MetrSpaceCart2`,
    `dist_cart3`, `MetrSpaceCart3`, `dist3`, `dist_cart4`, `MetrSpaceCart4`, `dist4`.
  - Euclidean (L2) product metrics & spaces: `dist_cart2S`, `dist2S`, `MetrSpaceCart2S`,
    `dist_cart3S`, `dist3S`, `MetrSpaceCart3S`.
  - Concrete `ℝ²` and `ℝ³` taxi and Euclidean spaces: `taxi_dist2`, `RealSpaceCart2`,
    `Eukl_dist2`, `EuklSpace2`, `taxi_dist3`, `RealSpaceCart3`, `Eukl_dist3`, `EuklSpace3`.
- All cluster registrations (non-emptiness and `MetrSpace` coherence for all 9 product spaces).
- All 30 theorems (`th1`–`th30`), including the 2D and 3D Cauchy–Schwarz / Minkowski inequalities.
-/

@[expose] public section

namespace METRIC_3

open METRIC_1 (MetrStruct isMetrSpace)

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le

/-! ## Private Real Arithmetic & Tuple Helpers -/

private theorem rC {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  XREAL_0.real_isComplex hx

private theorem rE {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  XREAL_0.real_isExtReal hx

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  XREAL_0.natural_isReal ORDINAL1.empty_isNatural

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro x
    rw [ORDINAL1.succ_def, XBOOLE_0.def3]
    exact ⟨fun hx => Or.inr hx, fun h => h.elim (fun h0 => False.elim ((XBOOLE_0.empty_iff x).mp h0)) id⟩
  rw [h1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem two_isNatural : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural one_isNatural

private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) :=
  XREAL_0.natural_isReal two_isNatural

private theorem zero_le_two : (∅ : TarskiSet.{u}) ≤ᵉ (XCMPLX_1.two : TarskiSet.{u}) :=
  NAT_1.th2 two_isNatural

private theorem add_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    a +ᶜ (∅ : TarskiSet.{u}) = a := by
  have h := XCMPLX_1.th26 (rC ha) (XCMPLX_0.neg_isComplex (rC ha))
  rw [XCMPLX_0.def6 (rC ha), XCMPLX_0.def8, XCMPLX_0.neg_involutive (rC ha),
      XCMPLX_0.add_comm (rC zero_isReal) (rC ha)] at h
  exact h.symm

private theorem zero_add_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    (∅ : TarskiSet.{u}) +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (rC zero_isReal) (rC ha), add_zero_r ha]

private theorem add_nonneg {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) :
    (∅ : TarskiSet.{u}) ≤ᵉ (a +ᶜ b) := by
  rw [← add_zero_r zero_isReal]
  exact XREAL_1.th7 zero_isReal ha zero_isReal hb ha0 hb0

private theorem mul_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    a *ᶜ (∅ : TarskiSet.{u}) = ∅ := by
  have ha0 := XREAL_0.mul_isReal ha zero_isReal
  have h1 : ((∅ : TarskiSet.{u}) +ᶜ (a *ᶜ ∅)) = ((a *ᶜ ∅) +ᶜ (a *ᶜ ∅)) := by
    rw [zero_add_r ha0, ← XCMPLX_1.th8 (rC ha) (rC zero_isReal) (rC zero_isReal),
        add_zero_r zero_isReal]
  exact (XCMPLX_1.th2 (rC zero_isReal) (rC ha0) (rC ha0) h1).symm

private theorem mul_nonneg {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b) :
    (∅ : TarskiSet.{u}) ≤ᵉ (a *ᶜ b) := by
  have h0b : (∅ : TarskiSet.{u}) *ᶜ b = ∅ := by
    rw [XCMPLX_0.mul_comm (rC zero_isReal) (rC hb)]; exact mul_zero_r hb
  rw [← h0b]
  exact XREAL_1.th64 zero_isReal ha hb ha0 hb0

private theorem le_refl_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a ≤ᵉ a :=
  XXREAL_0.le_refl (rE ha)

private theorem le_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hbc : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (rE ha) (rE hb) (rE hc) hab hbc

private theorem le_antisymm_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hab : a ≤ᵉ b) (hba : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (rE ha) (rE hb) hab hba

private theorem add_eq_zero_of_nonneg {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b)
    (hab : a +ᶜ b = (∅ : TarskiSet.{u})) : a = ∅ ∧ b = ∅ := by
  have ha_le : a ≤ᵉ (∅ : TarskiSet.{u}) := by
    rw [← hab]
    have := XREAL_1.th7 ha ha zero_isReal hb (le_refl_r ha) hb0
    rwa [add_zero_r ha] at this
  have haeq : a = ∅ := le_antisymm_r ha zero_isReal ha_le ha0
  rw [haeq, zero_add_r hb] at hab
  exact ⟨haeq, hab⟩

private theorem sq_nonneg {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    (∅ : TarskiSet.{u}) ≤ᵉ SQUARE_1.sq a :=
  XREAL_1.th63 ha

private theorem sq_eq_zero_iff {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    SQUARE_1.sq a = (∅ : TarskiSet.{u}) ↔ a = (∅ : TarskiSet.{u}) := by
  constructor
  · intro h
    exact Classical.byContradiction fun hne =>
      (SQUARE_1.th12 ha (fun h0 => hne h0.symm)).2 h.symm
  · intro h; subst h; exact mul_zero_r zero_isReal

private theorem two_mul_le_sq_add_sq {x y : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) :
    ((XCMPLX_1.two *ᶜ x) *ᶜ y) ≤ᵉ (SQUARE_1.sq x +ᶜ SQUARE_1.sq y) := by
  have hxy := XREAL_0.sub_isReal hx hy
  have hsq0 : (∅ : TarskiSet.{u}) ≤ᵉ SQUARE_1.sq (x -ᶜ y) := sq_nonneg hxy
  rw [SQUARE_1.th5 (rC hx) (rC hy)] at hsq0
  have h2xy_r := XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal hx) hy
  have hsqx_r := SQUARE_1.sq_isReal hx
  have hsqy_r := SQUARE_1.sq_isReal hy
  have hadd := XREAL_1.th7 zero_isReal (XREAL_0.add_isReal (XREAL_0.sub_isReal hsqx_r h2xy_r) hsqy_r)
    h2xy_r h2xy_r hsq0 (le_refl_r h2xy_r)
  rw [zero_add_r h2xy_r] at hadd
  have hsimp : (((SQUARE_1.sq x -ᶜ ((XCMPLX_1.two *ᶜ x) *ᶜ y)) +ᶜ SQUARE_1.sq y) +ᶜ ((XCMPLX_1.two *ᶜ x) *ᶜ y)) =
      (SQUARE_1.sq x +ᶜ SQUARE_1.sq y) := by
    rw [← XCMPLX_1.th1 (rC (XREAL_0.sub_isReal hsqx_r h2xy_r)) (rC hsqy_r) (rC h2xy_r),
        XCMPLX_0.add_comm (rC hsqy_r) (rC h2xy_r),
        XCMPLX_1.th1 (rC (XREAL_0.sub_isReal hsqx_r h2xy_r)) (rC h2xy_r) (rC hsqy_r),
        ← XCMPLX_1.th27 (rC hsqx_r) (rC h2xy_r)]
  rwa [hsimp] at hadd

private theorem add_assoc_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    ((a +ᶜ b) +ᶜ c) = (a +ᶜ (b +ᶜ c)) :=
  (XCMPLX_1.th1 (rC ha) (rC hb) (rC hc)).symm

private theorem add_comm_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a +ᶜ b) = (b +ᶜ a) :=
  XCMPLX_0.add_comm (rC ha) (rC hb)

private theorem mul_assoc_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    ((a *ᶜ b) *ᶜ c) = (a *ᶜ (b *ᶜ c)) :=
  (XCMPLX_1.th4 (rC ha) (rC hb) (rC hc)).symm

private theorem mul_comm_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a *ᶜ b) = (b *ᶜ a) :=
  XCMPLX_0.mul_comm (rC ha) (rC hb)

private theorem mul_add_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    (a *ᶜ (b +ᶜ c)) = ((a *ᶜ b) +ᶜ (a *ᶜ c)) :=
  XCMPLX_1.th8 (rC ha) (rC hb) (rC hc)

private theorem add_mul_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    ((a +ᶜ b) *ᶜ c) = ((a *ᶜ c) +ᶜ (b *ᶜ c)) := by
  rw [mul_comm_r (XREAL_0.add_isReal ha hb) hc, mul_add_r hc ha hb,
      mul_comm_r hc ha, mul_comm_r hc hb]

private theorem mul_four_swap {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d) :
    ((a *ᶜ b) *ᶜ (c *ᶜ d)) = ((a *ᶜ d) *ᶜ (c *ᶜ b)) := by
  rw [mul_assoc_r ha hb (XREAL_0.mul_isReal hc hd),
      ← mul_assoc_r hb hc hd, mul_comm_r hb hc, mul_assoc_r hc hb hd,
      mul_comm_r hb hd, ← mul_assoc_r hc hd hb, mul_comm_r hc hd,
      mul_assoc_r hd hc hb, ← mul_assoc_r ha hd (XREAL_0.mul_isReal hc hb)]

private theorem add_four_swap {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d) :
    ((a +ᶜ b) +ᶜ (c +ᶜ d)) = ((a +ᶜ c) +ᶜ (b +ᶜ d)) := by
  have hab := XREAL_0.add_isReal ha hb
  have hcd := XREAL_0.add_isReal hc hd
  have hbc := XREAL_0.add_isReal hb hc
  have hcb := XREAL_0.add_isReal hc hb
  have hac := XREAL_0.add_isReal ha hc
  have hbd := XREAL_0.add_isReal hb hd
  rw [add_assoc_r ha hb hcd, ← add_assoc_r hb hc hd, add_comm_r hb hc,
      add_assoc_r hc hb hd, ← add_assoc_r ha hc hbd]

private theorem elem_mem {C x : TarskiSet.{u}} (hC : C ≠ (∅ : TarskiSet.{u}))
    (hx : SUBSET_1.isElement x C) : x ∈ C :=
  SUBSET_1.isElement_mem (fun h => hC (XBOOLE_0.empty_eq h)) hx

private theorem mem_elem {C x : TarskiSet.{u}} (hx : x ∈ C) :
    SUBSET_1.isElement x C :=
  SUBSET_1.isElement_of hx

private theorem nonempty_exists {A : TarskiSet.{u}} (h : A ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ A := by
  refine Classical.byContradiction fun hno => h ?_
  apply TARSKI.extensionality; intro x
  exact ⟨fun hx => False.elim (hno ⟨x, hx⟩), fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩

private theorem product_nonempty {A B : TarskiSet.{u}}
    (hA : A ≠ (∅ : TarskiSet.{u})) (hB : B ≠ (∅ : TarskiSet.{u})) :
    ZFMISC_1.product A B ≠ (∅ : TarskiSet.{u}) := by
  rcases nonempty_exists hA with ⟨a, ha⟩
  rcases nonempty_exists hB with ⟨b, hb⟩
  exact fun h => (XBOOLE_0.empty_iff _).mp (h ▸ ZFMISC_1.th87.mpr ⟨ha, hb⟩)

private theorem product3_nonempty {A B C : TarskiSet.{u}}
    (hA : A ≠ (∅ : TarskiSet.{u})) (hB : B ≠ (∅ : TarskiSet.{u})) (hC : C ≠ (∅ : TarskiSet.{u})) :
    ZFMISC_1.product3 A B C ≠ (∅ : TarskiSet.{u}) :=
  product_nonempty (product_nonempty hA hB) hC

private theorem product4_nonempty {A B C D : TarskiSet.{u}}
    (hA : A ≠ (∅ : TarskiSet.{u})) (hB : B ≠ (∅ : TarskiSet.{u}))
    (hC : C ≠ (∅ : TarskiSet.{u})) (hD : D ≠ (∅ : TarskiSet.{u})) :
    ZFMISC_1.product4 A B C D ≠ (∅ : TarskiSet.{u}) :=
  product_nonempty (product3_nonempty hA hB hC) hD

private theorem mem_product3_iff {A B C x : TarskiSet.{u}} :
    x ∈ ZFMISC_1.product3 A B C ↔
      ∃ a b c, a ∈ A ∧ b ∈ B ∧ c ∈ C ∧ x = XTUPLE_0.triple a b c := by
  constructor
  · intro hx
    rcases (ZFMISC_1.def2 _ _ x).mp hx with ⟨p, c, hp, hc, rfl⟩
    rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨a, b, ha, hb, rfl⟩
    exact ⟨a, b, c, ha, hb, hc, rfl⟩
  · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
    exact ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨ha, hb⟩, hc⟩

private theorem mem_product4_iff {A B C D x : TarskiSet.{u}} :
    x ∈ ZFMISC_1.product4 A B C D ↔
      ∃ a b c d, a ∈ A ∧ b ∈ B ∧ c ∈ C ∧ d ∈ D ∧ x = XTUPLE_0.quadruple a b c d := by
  constructor
  · intro hx
    rcases (ZFMISC_1.def2 _ _ x).mp hx with ⟨q, d, hq, hd, rfl⟩
    rcases mem_product3_iff.mp hq with ⟨a, b, c, ha, hb, hc, rfl⟩
    exact ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩
    exact ZFMISC_1.th87.mpr ⟨mem_product3_iff.mpr ⟨a, b, c, ha, hb, hc, rfl⟩, hd⟩

private theorem dist_nonneg {M : MetrStruct.{u}} (hM : isMetrSpace M)
    (_hne : M.carrier ≠ (∅ : TarskiSet.{u})) {a b : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) :
    (∅ : TarskiSet.{u}) ≤ᵉ METRIC_1.dist M a b :=
  METRIC_1.th5 hM.2.2.1 hM.2.2.2 hM.1 (mem_elem ha) (mem_elem hb)

private theorem dist_real {M : MetrStruct.{u}} {a b : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) :
    XREAL_0.isReal (METRIC_1.dist M a b) :=
  METRIC_1.dist_isReal (mem_elem ha) (mem_elem hb)

private theorem dist_refl {M : MetrStruct.{u}} (hM : isMetrSpace M) {a : TarskiSet.{u}}
    (ha : a ∈ M.carrier) : METRIC_1.dist M a a = ∅ :=
  (METRIC_1.th1 M).mpr hM.1 a (mem_elem ha)

private theorem dist_disc {M : MetrStruct.{u}} (hM : isMetrSpace M) {a b : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (h0 : METRIC_1.dist M a b = ∅) : a = b :=
  (METRIC_1.th2 M).mpr hM.2.1 a b (mem_elem ha) (mem_elem hb) h0

private theorem dist_symm {M : MetrStruct.{u}} (hM : isMetrSpace M) {a b : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) :
    METRIC_1.dist M a b = METRIC_1.dist M b a :=
  hM.2.2.1 a b (mem_elem ha) (mem_elem hb)

private theorem dist_tri {M : MetrStruct.{u}} (hM : isMetrSpace M) {a b c : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) (hc : c ∈ M.carrier) :
    METRIC_1.dist M a c ≤ᵉ (METRIC_1.dist M a b +ᶜ METRIC_1.dist M b c) :=
  (METRIC_1.th4 M).mpr hM.2.2.2 a b c (mem_elem ha) (mem_elem hb) (mem_elem hc)

/-! ## Schemes `LambdaMCART`, `LambdaMCART1`, `LambdaMCART2` -/

/-- Mizar `METRIC_3:sch LambdaMCART`: defining a function `[:[:X,Y:],[:X,Y:]:] → Z`
from a 4-argument formula `F(x1,y1,x2,y2)`. -/
theorem sch_LambdaMCART {X Y Z : TarskiSet.{u}}
    (_hX : X ≠ (∅ : TarskiSet.{u})) (_hY : Y ≠ (∅ : TarskiSet.{u})) (_hZ : Z ≠ (∅ : TarskiSet.{u}))
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ x1 y1 x2 y2, x1 ∈ X → y1 ∈ X → x2 ∈ Y → y2 ∈ Y → F x1 y1 x2 y2 ∈ Z) :
    ∃ f, FUNCT_2.isFunctionOf f (ZFMISC_1.product (ZFMISC_1.product X Y) (ZFMISC_1.product X Y)) Z ∧
      ∀ x1 y1 x2 y2, x1 ∈ X → y1 ∈ X → x2 ∈ Y → y2 ∈ Y →
        BINOP_1.apply2 f (TARSKI.pair x1 x2) (TARSKI.pair y1 y2) = F x1 y1 x2 y2 := by
  let P := ZFMISC_1.product X Y
  obtain ⟨f, hf, hspec⟩ := FUNCT_2.sch_FuncEx1 (ZFMISC_1.product P P) Z
    (fun p z => ∀ x1 y1 x2 y2, p = TARSKI.pair (TARSKI.pair x1 x2) (TARSKI.pair y1 y2) → z = F x1 y1 x2 y2)
    (fun p hp => by
      rcases (ZFMISC_1.def2 P P p).mp hp with ⟨x, y, hx, hy, rfl⟩
      rcases (ZFMISC_1.def2 X Y x).mp hx with ⟨x1, x2, hx1, hx2, rfl⟩
      rcases (ZFMISC_1.def2 X Y y).mp hy with ⟨y1, y2, hy1, hy2, rfl⟩
      refine ⟨F x1 y1 x2 y2, hF x1 y1 x2 y2 hx1 hy1 hx2 hy2, fun a1 b1 a2 b2 heq => ?_⟩
      have hx' := XTUPLE_0.th1 (XTUPLE_0.th1 heq).1
      have hy' := XTUPLE_0.th1 (XTUPLE_0.th1 heq).2
      rw [hx'.1, hx'.2, hy'.1, hy'.2])
  refine ⟨f, hf, fun x1 y1 x2 y2 hx1 hy1 hx2 hy2 => ?_⟩
  exact hspec _ (ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hx1, hx2⟩, ZFMISC_1.th87.mpr ⟨hy1, hy2⟩⟩)
    x1 y1 x2 y2 rfl

/-- Mizar `METRIC_3:sch LambdaMCART1`: defining a function `[:[:X,Y,Z:],[:X,Y,Z:]:] → T`
from a 6-argument formula `F(x1,y1,x2,y2,x3,y3)`. -/
theorem sch_LambdaMCART1 {X Y Z T : TarskiSet.{u}}
    (_hX : X ≠ (∅ : TarskiSet.{u})) (_hY : Y ≠ (∅ : TarskiSet.{u}))
    (_hZ : Z ≠ (∅ : TarskiSet.{u})) (_hT : T ≠ (∅ : TarskiSet.{u}))
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ x1 y1 x2 y2 x3 y3, x1 ∈ X → y1 ∈ X → x2 ∈ Y → y2 ∈ Y → x3 ∈ Z → y3 ∈ Z →
      F x1 y1 x2 y2 x3 y3 ∈ T) :
    ∃ f, FUNCT_2.isFunctionOf f (ZFMISC_1.product (ZFMISC_1.product3 X Y Z) (ZFMISC_1.product3 X Y Z)) T ∧
      ∀ x1 y1 x2 y2 x3 y3, x1 ∈ X → y1 ∈ X → x2 ∈ Y → y2 ∈ Y → x3 ∈ Z → y3 ∈ Z →
        BINOP_1.apply2 f (XTUPLE_0.triple x1 x2 x3) (XTUPLE_0.triple y1 y2 y3) = F x1 y1 x2 y2 x3 y3 := by
  let P := ZFMISC_1.product3 X Y Z
  obtain ⟨f, hf, hspec⟩ := FUNCT_2.sch_FuncEx1 (ZFMISC_1.product P P) T
    (fun p z => ∀ x1 y1 x2 y2 x3 y3,
      p = TARSKI.pair (XTUPLE_0.triple x1 x2 x3) (XTUPLE_0.triple y1 y2 y3) → z = F x1 y1 x2 y2 x3 y3)
    (fun p hp => by
      rcases (ZFMISC_1.def2 P P p).mp hp with ⟨x, y, hx, hy, rfl⟩
      rcases mem_product3_iff.mp hx with ⟨x1, x2, x3, hx1, hx2, hx3, rfl⟩
      rcases mem_product3_iff.mp hy with ⟨y1, y2, y3, hy1, hy2, hy3, rfl⟩
      refine ⟨F x1 y1 x2 y2 x3 y3, hF x1 y1 x2 y2 x3 y3 hx1 hy1 hx2 hy2 hx3 hy3,
        fun a1 b1 a2 b2 a3 b3 heq => ?_⟩
      have hx' := XTUPLE_0.th3 (XTUPLE_0.th1 heq).1
      have hy' := XTUPLE_0.th3 (XTUPLE_0.th1 heq).2
      rw [hx'.1, hx'.2.1, hx'.2.2, hy'.1, hy'.2.1, hy'.2.2])
  refine ⟨f, hf, fun x1 y1 x2 y2 x3 y3 hx1 hy1 hx2 hy2 hx3 hy3 => ?_⟩
  exact hspec _ (ZFMISC_1.th87.mpr
    ⟨mem_product3_iff.mpr ⟨x1, x2, x3, hx1, hx2, hx3, rfl⟩,
     mem_product3_iff.mpr ⟨y1, y2, y3, hy1, hy2, hy3, rfl⟩⟩)
    x1 y1 x2 y2 x3 y3 rfl

/-- Mizar `METRIC_3:sch LambdaMCART2`: defining a function `[:[:X,Y,Z,W:],[:X,Y,Z,W:]:] → T`
from an 8-argument formula `F(x1,y1,x2,y2,x3,y3,x4,y4)`. -/
theorem sch_LambdaMCART2 {X Y Z W T : TarskiSet.{u}}
    (_hX : X ≠ (∅ : TarskiSet.{u})) (_hY : Y ≠ (∅ : TarskiSet.{u}))
    (_hZ : Z ≠ (∅ : TarskiSet.{u})) (_hW : W ≠ (∅ : TarskiSet.{u})) (_hT : T ≠ (∅ : TarskiSet.{u}))
    (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} →
         TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ x1 y1 x2 y2 x3 y3 x4 y4, x1 ∈ X → y1 ∈ X → x2 ∈ Y → y2 ∈ Y →
      x3 ∈ Z → y3 ∈ Z → x4 ∈ W → y4 ∈ W → F x1 y1 x2 y2 x3 y3 x4 y4 ∈ T) :
    ∃ f, FUNCT_2.isFunctionOf f (ZFMISC_1.product (ZFMISC_1.product4 X Y Z W) (ZFMISC_1.product4 X Y Z W)) T ∧
      ∀ x1 y1 x2 y2 x3 y3 x4 y4, x1 ∈ X → y1 ∈ X → x2 ∈ Y → y2 ∈ Y →
        x3 ∈ Z → y3 ∈ Z → x4 ∈ W → y4 ∈ W →
        BINOP_1.apply2 f (XTUPLE_0.quadruple x1 x2 x3 x4) (XTUPLE_0.quadruple y1 y2 y3 y4) =
          F x1 y1 x2 y2 x3 y3 x4 y4 := by
  let P := ZFMISC_1.product4 X Y Z W
  obtain ⟨f, hf, hspec⟩ := FUNCT_2.sch_FuncEx1 (ZFMISC_1.product P P) T
    (fun p z => ∀ x1 y1 x2 y2 x3 y3 x4 y4,
      p = TARSKI.pair (XTUPLE_0.quadruple x1 x2 x3 x4) (XTUPLE_0.quadruple y1 y2 y3 y4) →
        z = F x1 y1 x2 y2 x3 y3 x4 y4)
    (fun p hp => by
      rcases (ZFMISC_1.def2 P P p).mp hp with ⟨x, y, hx, hy, rfl⟩
      rcases mem_product4_iff.mp hx with ⟨x1, x2, x3, x4, hx1, hx2, hx3, hx4, rfl⟩
      rcases mem_product4_iff.mp hy with ⟨y1, y2, y3, y4, hy1, hy2, hy3, hy4, rfl⟩
      refine ⟨F x1 y1 x2 y2 x3 y3 x4 y4,
        hF x1 y1 x2 y2 x3 y3 x4 y4 hx1 hy1 hx2 hy2 hx3 hy3 hx4 hy4,
        fun a1 b1 a2 b2 a3 b3 a4 b4 heq => ?_⟩
      have hx' := XTUPLE_0.th5 (XTUPLE_0.th1 heq).1
      have hy' := XTUPLE_0.th5 (XTUPLE_0.th1 heq).2
      rw [hx'.1, hx'.2.1, hx'.2.2.1, hx'.2.2.2, hy'.1, hy'.2.1, hy'.2.2.1, hy'.2.2.2])
  refine ⟨f, hf, fun x1 y1 x2 y2 x3 y3 x4 y4 hx1 hy1 hx2 hy2 hx3 hy3 hx4 hy4 => ?_⟩
  exact hspec _ (ZFMISC_1.th87.mpr
    ⟨mem_product4_iff.mpr ⟨x1, x2, x3, x4, hx1, hx2, hx3, hx4, rfl⟩,
     mem_product4_iff.mpr ⟨y1, y2, y3, y4, hy1, hy2, hy3, hy4, rfl⟩⟩)
    x1 y1 x2 y2 x3 y3 x4 y4 rfl

private theorem REAL_nonempty : (NUMBERS.REAL : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) :=
  METRIC_1.RealSpace_isMetrSpace.{u, u}.1

/-! ## 2-Fold L1 Product Metric Space (`Def1`–`Def3`, `Th1`–`Th3`) -/

theorem dist_cart2_exists {X Y : MetrStruct.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hY : Y.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ f, FUNCT_2.isFunctionOf f
        (ZFMISC_1.product (ZFMISC_1.product X.carrier Y.carrier) (ZFMISC_1.product X.carrier Y.carrier))
        NUMBERS.REAL ∧
      ∀ x1 y1 x2 y2, x1 ∈ X.carrier → y1 ∈ X.carrier → x2 ∈ Y.carrier → y2 ∈ Y.carrier →
        BINOP_1.apply2 f (TARSKI.pair x1 x2) (TARSKI.pair y1 y2) =
          (METRIC_1.dist X x1 y1 +ᶜ METRIC_1.dist Y x2 y2) :=
  sch_LambdaMCART hX hY REAL_nonempty
    (fun x1 y1 x2 y2 => METRIC_1.dist X x1 y1 +ᶜ METRIC_1.dist Y x2 y2)
    (fun _ _ _ _ hx1 hy1 hx2 hy2 => XREAL_0.add_isReal (dist_real hx1 hy1) (dist_real hx2 hy2))

/-- Mizar `METRIC_3:def 1`: `dist_cart2(X, Y)`. -/
noncomputable def dist_cart2 (X Y : MetrStruct.{u}) : TarskiSet.{u} := by
  classical
  exact if h : X.carrier ≠ (∅ : TarskiSet.{u}) ∧ Y.carrier ≠ (∅ : TarskiSet.{u}) then
    Classical.choose (dist_cart2_exists h.1 h.2)
  else (∅ : TarskiSet.{u})

theorem dist_cart2_isFunctionOf {X Y : MetrStruct.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hY : Y.carrier ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (dist_cart2 X Y)
      (ZFMISC_1.product (ZFMISC_1.product X.carrier Y.carrier) (ZFMISC_1.product X.carrier Y.carrier))
      NUMBERS.REAL := by
  classical
  unfold dist_cart2; rw [dite_eq_left ⟨hX, hY⟩]
  exact (Classical.choose_spec (dist_cart2_exists hX hY)).1

theorem def1 {X Y : MetrStruct.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hY : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {x1 y1 x2 y2 : TarskiSet.{u}}
    (hx1 : x1 ∈ X.carrier) (hy1 : y1 ∈ X.carrier) (hx2 : x2 ∈ Y.carrier) (hy2 : y2 ∈ Y.carrier) :
    BINOP_1.apply2 (dist_cart2 X Y) (TARSKI.pair x1 x2) (TARSKI.pair y1 y2) =
      (METRIC_1.dist X x1 y1 +ᶜ METRIC_1.dist Y x2 y2) := by
  classical
  unfold dist_cart2; rw [dite_eq_left ⟨hX, hY⟩]
  exact (Classical.choose_spec (dist_cart2_exists hX hY)).2 x1 y1 x2 y2 hx1 hy1 hx2 hy2

/-- Mizar `METRIC_3:1`: `dist_cart2(X,Y).(x,y) = 0 ↔ x = y`. -/
theorem th1 {X Y : MetrStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hX : isMetrSpace X) (hY : isMetrSpace Y) {x y : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product X.carrier Y.carrier)
    (hy : y ∈ ZFMISC_1.product X.carrier Y.carrier) :
    BINOP_1.apply2 (dist_cart2 X Y) x y = (∅ : TarskiSet.{u}) ↔ x = y := by
  rcases (ZFMISC_1.def2 _ _ x).mp hx with ⟨x1, x2, hx1, hx2, rfl⟩
  rcases (ZFMISC_1.def2 _ _ y).mp hy with ⟨y1, y2, hy1, hy2, rfl⟩
  rw [def1 hXne hYne hx1 hy1 hx2 hy2]
  constructor
  · intro h0
    have ⟨h1, h2⟩ := add_eq_zero_of_nonneg (dist_real hx1 hy1) (dist_real hx2 hy2)
      (dist_nonneg hX hXne hx1 hy1) (dist_nonneg hY hYne hx2 hy2) h0
    rw [dist_disc hX hx1 hy1 h1, dist_disc hY hx2 hy2 h2]
  · intro heq
    have ⟨h1, h2⟩ := XTUPLE_0.th1 heq
    rw [h1, h2, dist_refl hX hy1, dist_refl hY hy2, add_zero_r zero_isReal]

/-- Mizar `METRIC_3:2`: `dist_cart2(X,Y).(x,y) = dist_cart2(X,Y).(y,x)`. -/
theorem th2 {X Y : MetrStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hX : isMetrSpace X) (hY : isMetrSpace Y) {x y : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product X.carrier Y.carrier)
    (hy : y ∈ ZFMISC_1.product X.carrier Y.carrier) :
    BINOP_1.apply2 (dist_cart2 X Y) x y = BINOP_1.apply2 (dist_cart2 X Y) y x := by
  rcases (ZFMISC_1.def2 _ _ x).mp hx with ⟨x1, x2, hx1, hx2, rfl⟩
  rcases (ZFMISC_1.def2 _ _ y).mp hy with ⟨y1, y2, hy1, hy2, rfl⟩
  rw [def1 hXne hYne hx1 hy1 hx2 hy2, def1 hXne hYne hy1 hx1 hy2 hx2,
      dist_symm hX hx1 hy1, dist_symm hY hx2 hy2]

/-- Mizar `METRIC_3:3`: triangle inequality for `dist_cart2`. -/
theorem th3 {X Y : MetrStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hX : isMetrSpace X) (hY : isMetrSpace Y) {x y z : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product X.carrier Y.carrier)
    (hy : y ∈ ZFMISC_1.product X.carrier Y.carrier)
    (hz : z ∈ ZFMISC_1.product X.carrier Y.carrier) :
    BINOP_1.apply2 (dist_cart2 X Y) x z ≤ᵉ
      (BINOP_1.apply2 (dist_cart2 X Y) x y +ᶜ BINOP_1.apply2 (dist_cart2 X Y) y z) := by
  rcases (ZFMISC_1.def2 _ _ x).mp hx with ⟨x1, x2, hx1, hx2, rfl⟩
  rcases (ZFMISC_1.def2 _ _ y).mp hy with ⟨y1, y2, hy1, hy2, rfl⟩
  rcases (ZFMISC_1.def2 _ _ z).mp hz with ⟨z1, z2, hz1, hz2, rfl⟩
  rw [def1 hXne hYne hx1 hz1 hx2 hz2, def1 hXne hYne hx1 hy1 hx2 hy2, def1 hXne hYne hy1 hz1 hy2 hz2,
      add_four_swap (dist_real hx1 hy1) (dist_real hx2 hy2) (dist_real hy1 hz1) (dist_real hy2 hz2)]
  exact XREAL_1.th7 (dist_real hx1 hz1) (XREAL_0.add_isReal (dist_real hx1 hy1) (dist_real hy1 hz1))
    (dist_real hx2 hz2) (XREAL_0.add_isReal (dist_real hx2 hy2) (dist_real hy2 hz2))
    (dist_tri hX hx1 hy1 hz1) (dist_tri hY hx2 hy2 hz2)

/-- Mizar `METRIC_3:def 2`: `dist2(x, y) = dist_cart2(X, Y).(x, y)`. -/
noncomputable def dist2 (X Y : MetrStruct.{u}) (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  BINOP_1.apply2 (dist_cart2 X Y) x y

/-- Mizar `METRIC_3:def 3`: `MetrSpaceCart2(X, Y)`. -/
noncomputable def MetrSpaceCart2 {X Y : MetrStruct.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hY : Y.carrier ≠ (∅ : TarskiSet.{u})) : MetrStruct.{u} :=
  { toOneSorted := ⟨ZFMISC_1.product X.carrier Y.carrier⟩
    distance := dist_cart2 X Y
    distance_isFunctionOf := dist_cart2_isFunctionOf hX hY }

theorem MetrSpaceCart2_isMetrSpace {X Y : MetrStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hX : isMetrSpace X) (hY : isMetrSpace Y) :
    (MetrSpaceCart2 hXne hYne).carrier ≠ (∅ : TarskiSet.{u}) ∧
    isMetrSpace (MetrSpaceCart2 hXne hYne) := by
  have hne := product_nonempty hXne hYne
  refine ⟨hne,
    fun a ha => (th1 hXne hYne hX hY (elem_mem hne ha) (elem_mem hne ha)).mpr rfl,
    fun a b ha hb h0 => (th1 hXne hYne hX hY (elem_mem hne ha) (elem_mem hne hb)).mp h0,
    fun a b ha hb => th2 hXne hYne hX hY (elem_mem hne ha) (elem_mem hne hb),
    fun a b c ha hb hc => th3 hXne hYne hX hY (elem_mem hne ha) (elem_mem hne hb) (elem_mem hne hc)⟩

/-! ## 3-Fold L1 Product Metric Space (`Def4`–`Def6`, `Th4`–`Th6`) -/

theorem dist_cart3_exists {X Y Z : MetrStruct.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hY : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZ : Z.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ f, FUNCT_2.isFunctionOf f
        (ZFMISC_1.product (ZFMISC_1.product3 X.carrier Y.carrier Z.carrier)
                          (ZFMISC_1.product3 X.carrier Y.carrier Z.carrier))
        NUMBERS.REAL ∧
      ∀ x1 y1 x2 y2 x3 y3, x1 ∈ X.carrier → y1 ∈ X.carrier →
        x2 ∈ Y.carrier → y2 ∈ Y.carrier → x3 ∈ Z.carrier → y3 ∈ Z.carrier →
        BINOP_1.apply2 f (XTUPLE_0.triple x1 x2 x3) (XTUPLE_0.triple y1 y2 y3) =
          ((METRIC_1.dist X x1 y1 +ᶜ METRIC_1.dist Y x2 y2) +ᶜ METRIC_1.dist Z x3 y3) :=
  sch_LambdaMCART1 hX hY hZ REAL_nonempty
    (fun x1 y1 x2 y2 x3 y3 => (METRIC_1.dist X x1 y1 +ᶜ METRIC_1.dist Y x2 y2) +ᶜ METRIC_1.dist Z x3 y3)
    (fun _ _ _ _ _ _ hx1 hy1 hx2 hy2 hx3 hy3 =>
      XREAL_0.add_isReal (XREAL_0.add_isReal (dist_real hx1 hy1) (dist_real hx2 hy2)) (dist_real hx3 hy3))

/-- Mizar `METRIC_3:def 4`: `dist_cart3(X, Y, Z)`. -/
noncomputable def dist_cart3 (X Y Z : MetrStruct.{u}) : TarskiSet.{u} := by
  classical
  exact if h : X.carrier ≠ (∅ : TarskiSet.{u}) ∧ Y.carrier ≠ (∅ : TarskiSet.{u}) ∧ Z.carrier ≠ (∅ : TarskiSet.{u}) then
    Classical.choose (dist_cart3_exists h.1 h.2.1 h.2.2)
  else (∅ : TarskiSet.{u})

theorem dist_cart3_isFunctionOf {X Y Z : MetrStruct.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hY : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZ : Z.carrier ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (dist_cart3 X Y Z)
      (ZFMISC_1.product (ZFMISC_1.product3 X.carrier Y.carrier Z.carrier)
                        (ZFMISC_1.product3 X.carrier Y.carrier Z.carrier))
      NUMBERS.REAL := by
  classical
  unfold dist_cart3; rw [dite_eq_left ⟨hX, hY, hZ⟩]
  exact (Classical.choose_spec (dist_cart3_exists hX hY hZ)).1

theorem def4 {X Y Z : MetrStruct.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hY : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZ : Z.carrier ≠ (∅ : TarskiSet.{u}))
    {x1 y1 x2 y2 x3 y3 : TarskiSet.{u}}
    (hx1 : x1 ∈ X.carrier) (hy1 : y1 ∈ X.carrier)
    (hx2 : x2 ∈ Y.carrier) (hy2 : y2 ∈ Y.carrier)
    (hx3 : x3 ∈ Z.carrier) (hy3 : y3 ∈ Z.carrier) :
    BINOP_1.apply2 (dist_cart3 X Y Z) (XTUPLE_0.triple x1 x2 x3) (XTUPLE_0.triple y1 y2 y3) =
      ((METRIC_1.dist X x1 y1 +ᶜ METRIC_1.dist Y x2 y2) +ᶜ METRIC_1.dist Z x3 y3) := by
  classical
  unfold dist_cart3; rw [dite_eq_left ⟨hX, hY, hZ⟩]
  exact (Classical.choose_spec (dist_cart3_exists hX hY hZ)).2 x1 y1 x2 y2 x3 y3 hx1 hy1 hx2 hy2 hx3 hy3

/-- Mizar `METRIC_3:4`: `dist_cart3(X,Y,Z).(x,y) = 0 ↔ x = y`. -/
theorem th4 {X Y Z : MetrStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (hX : isMetrSpace X) (hY : isMetrSpace Y) (hZ : isMetrSpace Z) {x y : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product3 X.carrier Y.carrier Z.carrier)
    (hy : y ∈ ZFMISC_1.product3 X.carrier Y.carrier Z.carrier) :
    BINOP_1.apply2 (dist_cart3 X Y Z) x y = (∅ : TarskiSet.{u}) ↔ x = y := by
  rcases mem_product3_iff.mp hx with ⟨x1, x2, x3, hx1, hx2, hx3, rfl⟩
  rcases mem_product3_iff.mp hy with ⟨y1, y2, y3, hy1, hy2, hy3, rfl⟩
  rw [def4 hXne hYne hZne hx1 hy1 hx2 hy2 hx3 hy3]
  constructor
  · intro h0
    have h12_r := XREAL_0.add_isReal (dist_real hx1 hy1) (dist_real hx2 hy2)
    have h12_0 := add_nonneg (dist_real hx1 hy1) (dist_real hx2 hy2)
      (dist_nonneg hX hXne hx1 hy1) (dist_nonneg hY hYne hx2 hy2)
    have ⟨h12, h3⟩ := add_eq_zero_of_nonneg h12_r (dist_real hx3 hy3)
      h12_0 (dist_nonneg hZ hZne hx3 hy3) h0
    have ⟨h1, h2⟩ := add_eq_zero_of_nonneg (dist_real hx1 hy1) (dist_real hx2 hy2)
      (dist_nonneg hX hXne hx1 hy1) (dist_nonneg hY hYne hx2 hy2) h12
    rw [dist_disc hX hx1 hy1 h1, dist_disc hY hx2 hy2 h2, dist_disc hZ hx3 hy3 h3]
  · intro heq
    have ⟨h1, h2, h3⟩ := XTUPLE_0.th3 heq
    rw [h1, h2, h3, dist_refl hX hy1, dist_refl hY hy2, dist_refl hZ hy3,
        add_zero_r zero_isReal, add_zero_r zero_isReal]

/-- Mizar `METRIC_3:5`: symmetry of `dist_cart3`. -/
theorem th5 {X Y Z : MetrStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (hX : isMetrSpace X) (hY : isMetrSpace Y) (hZ : isMetrSpace Z) {x y : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product3 X.carrier Y.carrier Z.carrier)
    (hy : y ∈ ZFMISC_1.product3 X.carrier Y.carrier Z.carrier) :
    BINOP_1.apply2 (dist_cart3 X Y Z) x y = BINOP_1.apply2 (dist_cart3 X Y Z) y x := by
  rcases mem_product3_iff.mp hx with ⟨x1, x2, x3, hx1, hx2, hx3, rfl⟩
  rcases mem_product3_iff.mp hy with ⟨y1, y2, y3, hy1, hy2, hy3, rfl⟩
  rw [def4 hXne hYne hZne hx1 hy1 hx2 hy2 hx3 hy3, def4 hXne hYne hZne hy1 hx1 hy2 hx2 hy3 hx3,
      dist_symm hX hx1 hy1, dist_symm hY hx2 hy2, dist_symm hZ hx3 hy3]

/-- Mizar `METRIC_3:6`: triangle inequality for `dist_cart3`. -/
theorem th6 {X Y Z : MetrStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (hX : isMetrSpace X) (hY : isMetrSpace Y) (hZ : isMetrSpace Z) {x y z : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product3 X.carrier Y.carrier Z.carrier)
    (hy : y ∈ ZFMISC_1.product3 X.carrier Y.carrier Z.carrier)
    (hz : z ∈ ZFMISC_1.product3 X.carrier Y.carrier Z.carrier) :
    BINOP_1.apply2 (dist_cart3 X Y Z) x z ≤ᵉ
      (BINOP_1.apply2 (dist_cart3 X Y Z) x y +ᶜ BINOP_1.apply2 (dist_cart3 X Y Z) y z) := by
  rcases mem_product3_iff.mp hx with ⟨x1, x2, x3, hx1, hx2, hx3, rfl⟩
  rcases mem_product3_iff.mp hy with ⟨y1, y2, y3, hy1, hy2, hy3, rfl⟩
  rcases mem_product3_iff.mp hz with ⟨z1, z2, z3, hz1, hz2, hz3, rfl⟩
  rw [def4 hXne hYne hZne hx1 hz1 hx2 hz2 hx3 hz3,
      def4 hXne hYne hZne hx1 hy1 hx2 hy2 hx3 hy3,
      def4 hXne hYne hZne hy1 hz1 hy2 hz2 hy3 hz3,
      add_four_swap (XREAL_0.add_isReal (dist_real hx1 hy1) (dist_real hx2 hy2)) (dist_real hx3 hy3)
        (XREAL_0.add_isReal (dist_real hy1 hz1) (dist_real hy2 hz2)) (dist_real hy3 hz3),
      add_four_swap (dist_real hx1 hy1) (dist_real hx2 hy2) (dist_real hy1 hz1) (dist_real hy2 hz2)]
  have h12 := XREAL_1.th7 (dist_real hx1 hz1) (XREAL_0.add_isReal (dist_real hx1 hy1) (dist_real hy1 hz1))
    (dist_real hx2 hz2) (XREAL_0.add_isReal (dist_real hx2 hy2) (dist_real hy2 hz2))
    (dist_tri hX hx1 hy1 hz1) (dist_tri hY hx2 hy2 hz2)
  exact XREAL_1.th7
    (XREAL_0.add_isReal (dist_real hx1 hz1) (dist_real hx2 hz2))
    (XREAL_0.add_isReal (XREAL_0.add_isReal (dist_real hx1 hy1) (dist_real hy1 hz1))
      (XREAL_0.add_isReal (dist_real hx2 hy2) (dist_real hy2 hz2)))
    (dist_real hx3 hz3) (XREAL_0.add_isReal (dist_real hx3 hy3) (dist_real hy3 hz3))
    h12 (dist_tri hZ hx3 hy3 hz3)

/-- Mizar `METRIC_3:def 5`: `MetrSpaceCart3(X, Y, Z)`. -/
noncomputable def MetrSpaceCart3 {X Y Z : MetrStruct.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hY : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZ : Z.carrier ≠ (∅ : TarskiSet.{u})) : MetrStruct.{u} :=
  { toOneSorted := ⟨ZFMISC_1.product3 X.carrier Y.carrier Z.carrier⟩
    distance := dist_cart3 X Y Z
    distance_isFunctionOf := dist_cart3_isFunctionOf hX hY hZ }

theorem MetrSpaceCart3_isMetrSpace {X Y Z : MetrStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (hX : isMetrSpace X) (hY : isMetrSpace Y) (hZ : isMetrSpace Z) :
    (MetrSpaceCart3 hXne hYne hZne).carrier ≠ (∅ : TarskiSet.{u}) ∧
    isMetrSpace (MetrSpaceCart3 hXne hYne hZne) := by
  have hne := product3_nonempty hXne hYne hZne
  refine ⟨hne,
    fun a ha => (th4 hXne hYne hZne hX hY hZ (elem_mem hne ha) (elem_mem hne ha)).mpr rfl,
    fun a b ha hb h0 => (th4 hXne hYne hZne hX hY hZ (elem_mem hne ha) (elem_mem hne hb)).mp h0,
    fun a b ha hb => th5 hXne hYne hZne hX hY hZ (elem_mem hne ha) (elem_mem hne hb),
    fun a b c ha hb hc => th6 hXne hYne hZne hX hY hZ (elem_mem hne ha) (elem_mem hne hb) (elem_mem hne hc)⟩

/-- Mizar `METRIC_3:def 6`: `dist3(x, y) = dist_cart3(X, Y, Z).(x, y)`. -/
noncomputable def dist3 (X Y Z : MetrStruct.{u}) (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  BINOP_1.apply2 (dist_cart3 X Y Z) x y

/-! ## 4-Fold L1 Product Metric Space (`Def7`–`Def9`, `Th7`–`Th9`) -/

theorem dist_cart4_exists {X Y Z W : MetrStruct.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hY : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZ : Z.carrier ≠ (∅ : TarskiSet.{u})) (hW : W.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ f, FUNCT_2.isFunctionOf f
        (ZFMISC_1.product (ZFMISC_1.product4 X.carrier Y.carrier Z.carrier W.carrier)
                          (ZFMISC_1.product4 X.carrier Y.carrier Z.carrier W.carrier))
        NUMBERS.REAL ∧
      ∀ x1 y1 x2 y2 x3 y3 x4 y4, x1 ∈ X.carrier → y1 ∈ X.carrier →
        x2 ∈ Y.carrier → y2 ∈ Y.carrier → x3 ∈ Z.carrier → y3 ∈ Z.carrier →
        x4 ∈ W.carrier → y4 ∈ W.carrier →
        BINOP_1.apply2 f (XTUPLE_0.quadruple x1 x2 x3 x4) (XTUPLE_0.quadruple y1 y2 y3 y4) =
          (((METRIC_1.dist X x1 y1 +ᶜ METRIC_1.dist Y x2 y2) +ᶜ METRIC_1.dist Z x3 y3) +ᶜ
            METRIC_1.dist W x4 y4) :=
  sch_LambdaMCART2 hX hY hZ hW REAL_nonempty
    (fun x1 y1 x2 y2 x3 y3 x4 y4 =>
      ((METRIC_1.dist X x1 y1 +ᶜ METRIC_1.dist Y x2 y2) +ᶜ METRIC_1.dist Z x3 y3) +ᶜ
        METRIC_1.dist W x4 y4)
    (fun _ _ _ _ _ _ _ _ hx1 hy1 hx2 hy2 hx3 hy3 hx4 hy4 =>
      XREAL_0.add_isReal
        (XREAL_0.add_isReal (XREAL_0.add_isReal (dist_real hx1 hy1) (dist_real hx2 hy2)) (dist_real hx3 hy3))
        (dist_real hx4 hy4))

/-- Mizar `METRIC_3:def 7`: `dist_cart4(X, Y, Z, W)`. -/
noncomputable def dist_cart4 (X Y Z W : MetrStruct.{u}) : TarskiSet.{u} := by
  classical
  exact if h : X.carrier ≠ (∅ : TarskiSet.{u}) ∧ Y.carrier ≠ (∅ : TarskiSet.{u}) ∧
               Z.carrier ≠ (∅ : TarskiSet.{u}) ∧ W.carrier ≠ (∅ : TarskiSet.{u}) then
    Classical.choose (dist_cart4_exists h.1 h.2.1 h.2.2.1 h.2.2.2)
  else (∅ : TarskiSet.{u})

theorem dist_cart4_isFunctionOf {X Y Z W : MetrStruct.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hY : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZ : Z.carrier ≠ (∅ : TarskiSet.{u})) (hW : W.carrier ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (dist_cart4 X Y Z W)
      (ZFMISC_1.product (ZFMISC_1.product4 X.carrier Y.carrier Z.carrier W.carrier)
                        (ZFMISC_1.product4 X.carrier Y.carrier Z.carrier W.carrier))
      NUMBERS.REAL := by
  classical
  unfold dist_cart4; rw [dite_eq_left ⟨hX, hY, hZ, hW⟩]
  exact (Classical.choose_spec (dist_cart4_exists hX hY hZ hW)).1

theorem def7 {X Y Z W : MetrStruct.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hY : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZ : Z.carrier ≠ (∅ : TarskiSet.{u})) (hW : W.carrier ≠ (∅ : TarskiSet.{u}))
    {x1 y1 x2 y2 x3 y3 x4 y4 : TarskiSet.{u}}
    (hx1 : x1 ∈ X.carrier) (hy1 : y1 ∈ X.carrier)
    (hx2 : x2 ∈ Y.carrier) (hy2 : y2 ∈ Y.carrier)
    (hx3 : x3 ∈ Z.carrier) (hy3 : y3 ∈ Z.carrier)
    (hx4 : x4 ∈ W.carrier) (hy4 : y4 ∈ W.carrier) :
    BINOP_1.apply2 (dist_cart4 X Y Z W) (XTUPLE_0.quadruple x1 x2 x3 x4) (XTUPLE_0.quadruple y1 y2 y3 y4) =
      (((METRIC_1.dist X x1 y1 +ᶜ METRIC_1.dist Y x2 y2) +ᶜ METRIC_1.dist Z x3 y3) +ᶜ
        METRIC_1.dist W x4 y4) := by
  classical
  unfold dist_cart4; rw [dite_eq_left ⟨hX, hY, hZ, hW⟩]
  exact (Classical.choose_spec (dist_cart4_exists hX hY hZ hW)).2
    x1 y1 x2 y2 x3 y3 x4 y4 hx1 hy1 hx2 hy2 hx3 hy3 hx4 hy4

/-- Mizar `METRIC_3:7`: `dist_cart4(X,Y,Z,W).(x,y) = 0 ↔ x = y`. -/
theorem th7 {X Y Z W : MetrStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZne : Z.carrier ≠ (∅ : TarskiSet.{u})) (hWne : W.carrier ≠ (∅ : TarskiSet.{u}))
    (hX : isMetrSpace X) (hY : isMetrSpace Y) (hZ : isMetrSpace Z) (hW : isMetrSpace W)
    {x y : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product4 X.carrier Y.carrier Z.carrier W.carrier)
    (hy : y ∈ ZFMISC_1.product4 X.carrier Y.carrier Z.carrier W.carrier) :
    BINOP_1.apply2 (dist_cart4 X Y Z W) x y = (∅ : TarskiSet.{u}) ↔ x = y := by
  rcases mem_product4_iff.mp hx with ⟨x1, x2, x3, x4, hx1, hx2, hx3, hx4, rfl⟩
  rcases mem_product4_iff.mp hy with ⟨y1, y2, y3, y4, hy1, hy2, hy3, hy4, rfl⟩
  rw [def7 hXne hYne hZne hWne hx1 hy1 hx2 hy2 hx3 hy3 hx4 hy4]
  constructor
  · intro h0
    have h12_r := XREAL_0.add_isReal (dist_real hx1 hy1) (dist_real hx2 hy2)
    have h12_0 := add_nonneg (dist_real hx1 hy1) (dist_real hx2 hy2)
      (dist_nonneg hX hXne hx1 hy1) (dist_nonneg hY hYne hx2 hy2)
    have h123_r := XREAL_0.add_isReal h12_r (dist_real hx3 hy3)
    have h123_0 := add_nonneg h12_r (dist_real hx3 hy3) h12_0 (dist_nonneg hZ hZne hx3 hy3)
    have ⟨h123, h4⟩ := add_eq_zero_of_nonneg h123_r (dist_real hx4 hy4)
      h123_0 (dist_nonneg hW hWne hx4 hy4) h0
    have ⟨h12, h3⟩ := add_eq_zero_of_nonneg h12_r (dist_real hx3 hy3)
      h12_0 (dist_nonneg hZ hZne hx3 hy3) h123
    have ⟨h1, h2⟩ := add_eq_zero_of_nonneg (dist_real hx1 hy1) (dist_real hx2 hy2)
      (dist_nonneg hX hXne hx1 hy1) (dist_nonneg hY hYne hx2 hy2) h12
    rw [dist_disc hX hx1 hy1 h1, dist_disc hY hx2 hy2 h2,
        dist_disc hZ hx3 hy3 h3, dist_disc hW hx4 hy4 h4]
  · intro heq
    have ⟨h1, h2, h3, h4⟩ := XTUPLE_0.th5 heq
    rw [h1, h2, h3, h4, dist_refl hX hy1, dist_refl hY hy2, dist_refl hZ hy3, dist_refl hW hy4,
        add_zero_r zero_isReal, add_zero_r zero_isReal, add_zero_r zero_isReal]

/-- Mizar `METRIC_3:8`: symmetry of `dist_cart4`. -/
theorem th8 {X Y Z W : MetrStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZne : Z.carrier ≠ (∅ : TarskiSet.{u})) (hWne : W.carrier ≠ (∅ : TarskiSet.{u}))
    (hX : isMetrSpace X) (hY : isMetrSpace Y) (hZ : isMetrSpace Z) (hW : isMetrSpace W)
    {x y : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product4 X.carrier Y.carrier Z.carrier W.carrier)
    (hy : y ∈ ZFMISC_1.product4 X.carrier Y.carrier Z.carrier W.carrier) :
    BINOP_1.apply2 (dist_cart4 X Y Z W) x y = BINOP_1.apply2 (dist_cart4 X Y Z W) y x := by
  rcases mem_product4_iff.mp hx with ⟨x1, x2, x3, x4, hx1, hx2, hx3, hx4, rfl⟩
  rcases mem_product4_iff.mp hy with ⟨y1, y2, y3, y4, hy1, hy2, hy3, hy4, rfl⟩
  rw [def7 hXne hYne hZne hWne hx1 hy1 hx2 hy2 hx3 hy3 hx4 hy4,
      def7 hXne hYne hZne hWne hy1 hx1 hy2 hx2 hy3 hx3 hy4 hx4,
      dist_symm hX hx1 hy1, dist_symm hY hx2 hy2, dist_symm hZ hx3 hy3, dist_symm hW hx4 hy4]

/-- Mizar `METRIC_3:9`: triangle inequality for `dist_cart4`. -/
theorem th9 {X Y Z W : MetrStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZne : Z.carrier ≠ (∅ : TarskiSet.{u})) (hWne : W.carrier ≠ (∅ : TarskiSet.{u}))
    (hX : isMetrSpace X) (hY : isMetrSpace Y) (hZ : isMetrSpace Z) (hW : isMetrSpace W)
    {x y z : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product4 X.carrier Y.carrier Z.carrier W.carrier)
    (hy : y ∈ ZFMISC_1.product4 X.carrier Y.carrier Z.carrier W.carrier)
    (hz : z ∈ ZFMISC_1.product4 X.carrier Y.carrier Z.carrier W.carrier) :
    BINOP_1.apply2 (dist_cart4 X Y Z W) x z ≤ᵉ
      (BINOP_1.apply2 (dist_cart4 X Y Z W) x y +ᶜ BINOP_1.apply2 (dist_cart4 X Y Z W) y z) := by
  rcases mem_product4_iff.mp hx with ⟨x1, x2, x3, x4, hx1, hx2, hx3, hx4, rfl⟩
  rcases mem_product4_iff.mp hy with ⟨y1, y2, y3, y4, hy1, hy2, hy3, hy4, rfl⟩
  rcases mem_product4_iff.mp hz with ⟨z1, z2, z3, z4, hz1, hz2, hz3, hz4, rfl⟩
  rw [def7 hXne hYne hZne hWne hx1 hz1 hx2 hz2 hx3 hz3 hx4 hz4,
      def7 hXne hYne hZne hWne hx1 hy1 hx2 hy2 hx3 hy3 hx4 hy4,
      def7 hXne hYne hZne hWne hy1 hz1 hy2 hz2 hy3 hz3 hy4 hz4]
  have h12xy := XREAL_0.add_isReal (dist_real hx1 hy1) (dist_real hx2 hy2)
  have h12yz := XREAL_0.add_isReal (dist_real hy1 hz1) (dist_real hy2 hz2)
  have h123xy := XREAL_0.add_isReal h12xy (dist_real hx3 hy3)
  have h123yz := XREAL_0.add_isReal h12yz (dist_real hy3 hz3)
  rw [add_four_swap h123xy (dist_real hx4 hy4) h123yz (dist_real hy4 hz4),
      add_four_swap h12xy (dist_real hx3 hy3) h12yz (dist_real hy3 hz3),
      add_four_swap (dist_real hx1 hy1) (dist_real hx2 hy2) (dist_real hy1 hz1) (dist_real hy2 hz2)]
  have h12 := XREAL_1.th7 (dist_real hx1 hz1) (XREAL_0.add_isReal (dist_real hx1 hy1) (dist_real hy1 hz1))
    (dist_real hx2 hz2) (XREAL_0.add_isReal (dist_real hx2 hy2) (dist_real hy2 hz2))
    (dist_tri hX hx1 hy1 hz1) (dist_tri hY hx2 hy2 hz2)
  have h123 := XREAL_1.th7
    (XREAL_0.add_isReal (dist_real hx1 hz1) (dist_real hx2 hz2))
    (XREAL_0.add_isReal (XREAL_0.add_isReal (dist_real hx1 hy1) (dist_real hy1 hz1))
      (XREAL_0.add_isReal (dist_real hx2 hy2) (dist_real hy2 hz2)))
    (dist_real hx3 hz3) (XREAL_0.add_isReal (dist_real hx3 hy3) (dist_real hy3 hz3))
    h12 (dist_tri hZ hx3 hy3 hz3)
  exact XREAL_1.th7
    (XREAL_0.add_isReal (XREAL_0.add_isReal (dist_real hx1 hz1) (dist_real hx2 hz2)) (dist_real hx3 hz3))
    (XREAL_0.add_isReal
      (XREAL_0.add_isReal (XREAL_0.add_isReal (dist_real hx1 hy1) (dist_real hy1 hz1))
        (XREAL_0.add_isReal (dist_real hx2 hy2) (dist_real hy2 hz2)))
      (XREAL_0.add_isReal (dist_real hx3 hy3) (dist_real hy3 hz3)))
    (dist_real hx4 hz4) (XREAL_0.add_isReal (dist_real hx4 hy4) (dist_real hy4 hz4))
    h123 (dist_tri hW hx4 hy4 hz4)

/-- Mizar `METRIC_3:def 8`: `MetrSpaceCart4(X, Y, Z, W)`. -/
noncomputable def MetrSpaceCart4 {X Y Z W : MetrStruct.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hY : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZ : Z.carrier ≠ (∅ : TarskiSet.{u})) (hW : W.carrier ≠ (∅ : TarskiSet.{u})) : MetrStruct.{u} :=
  { toOneSorted := ⟨ZFMISC_1.product4 X.carrier Y.carrier Z.carrier W.carrier⟩
    distance := dist_cart4 X Y Z W
    distance_isFunctionOf := dist_cart4_isFunctionOf hX hY hZ hW }

theorem MetrSpaceCart4_isMetrSpace {X Y Z W : MetrStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZne : Z.carrier ≠ (∅ : TarskiSet.{u})) (hWne : W.carrier ≠ (∅ : TarskiSet.{u}))
    (hX : isMetrSpace X) (hY : isMetrSpace Y) (hZ : isMetrSpace Z) (hW : isMetrSpace W) :
    (MetrSpaceCart4 hXne hYne hZne hWne).carrier ≠ (∅ : TarskiSet.{u}) ∧
    isMetrSpace (MetrSpaceCart4 hXne hYne hZne hWne) := by
  have hne := product4_nonempty hXne hYne hZne hWne
  refine ⟨hne,
    fun a ha => (th7 hXne hYne hZne hWne hX hY hZ hW (elem_mem hne ha) (elem_mem hne ha)).mpr rfl,
    fun a b ha hb h0 => (th7 hXne hYne hZne hWne hX hY hZ hW (elem_mem hne ha) (elem_mem hne hb)).mp h0,
    fun a b ha hb => th8 hXne hYne hZne hWne hX hY hZ hW (elem_mem hne ha) (elem_mem hne hb),
    fun a b c ha hb hc => th9 hXne hYne hZne hWne hX hY hZ hW (elem_mem hne ha) (elem_mem hne hb) (elem_mem hne hc)⟩

/-- Mizar `METRIC_3:def 9`: `dist4(x, y) = dist_cart4(X, Y, Z, W).(x, y)`. -/
noncomputable def dist4 (X Y Z W : MetrStruct.{u}) (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  BINOP_1.apply2 (dist_cart4 X Y Z W) x y

/-! ## 2-Fold Euclidean (L2) Product Metric Space (`Def10`–`Def12`, `Th10`–`Th13`) -/

theorem dist_cart2S_exists {X Y : MetrStruct.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hY : Y.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ f, FUNCT_2.isFunctionOf f
        (ZFMISC_1.product (ZFMISC_1.product X.carrier Y.carrier) (ZFMISC_1.product X.carrier Y.carrier))
        NUMBERS.REAL ∧
      ∀ x1 y1 x2 y2, x1 ∈ X.carrier → y1 ∈ X.carrier → x2 ∈ Y.carrier → y2 ∈ Y.carrier →
        BINOP_1.apply2 f (TARSKI.pair x1 x2) (TARSKI.pair y1 y2) =
          SQUARE_1.sqrt (SQUARE_1.sq (METRIC_1.dist X x1 y1) +ᶜ SQUARE_1.sq (METRIC_1.dist Y x2 y2)) :=
  sch_LambdaMCART hX hY REAL_nonempty
    (fun x1 y1 x2 y2 => SQUARE_1.sqrt (SQUARE_1.sq (METRIC_1.dist X x1 y1) +ᶜ SQUARE_1.sq (METRIC_1.dist Y x2 y2)))
    (fun _ _ _ _ _ _ _ _ => SQUARE_1.sqrt_isReal _)

/-- Mizar `METRIC_3:def 10`: `dist_cart2S(X, Y)`. -/
noncomputable def dist_cart2S (X Y : MetrStruct.{u}) : TarskiSet.{u} := by
  classical
  exact if h : X.carrier ≠ (∅ : TarskiSet.{u}) ∧ Y.carrier ≠ (∅ : TarskiSet.{u}) then
    Classical.choose (dist_cart2S_exists h.1 h.2)
  else (∅ : TarskiSet.{u})

theorem dist_cart2S_isFunctionOf {X Y : MetrStruct.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hY : Y.carrier ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (dist_cart2S X Y)
      (ZFMISC_1.product (ZFMISC_1.product X.carrier Y.carrier) (ZFMISC_1.product X.carrier Y.carrier))
      NUMBERS.REAL := by
  classical
  unfold dist_cart2S; rw [dite_eq_left ⟨hX, hY⟩]
  exact (Classical.choose_spec (dist_cart2S_exists hX hY)).1

theorem def10 {X Y : MetrStruct.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hY : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {x1 y1 x2 y2 : TarskiSet.{u}}
    (hx1 : x1 ∈ X.carrier) (hy1 : y1 ∈ X.carrier) (hx2 : x2 ∈ Y.carrier) (hy2 : y2 ∈ Y.carrier) :
    BINOP_1.apply2 (dist_cart2S X Y) (TARSKI.pair x1 x2) (TARSKI.pair y1 y2) =
      SQUARE_1.sqrt (SQUARE_1.sq (METRIC_1.dist X x1 y1) +ᶜ SQUARE_1.sq (METRIC_1.dist Y x2 y2)) := by
  classical
  unfold dist_cart2S; rw [dite_eq_left ⟨hX, hY⟩]
  exact (Classical.choose_spec (dist_cart2S_exists hX hY)).2 x1 y1 x2 y2 hx1 hy1 hx2 hy2

/-- Mizar `METRIC_3:10`: `dist_cart2S(X,Y).(x,y) = 0 ↔ x = y`. -/
theorem th10 {X Y : MetrStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hX : isMetrSpace X) (hY : isMetrSpace Y) {x y : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product X.carrier Y.carrier)
    (hy : y ∈ ZFMISC_1.product X.carrier Y.carrier) :
    BINOP_1.apply2 (dist_cart2S X Y) x y = (∅ : TarskiSet.{u}) ↔ x = y := by
  rcases (ZFMISC_1.def2 _ _ x).mp hx with ⟨x1, x2, hx1, hx2, rfl⟩
  rcases (ZFMISC_1.def2 _ _ y).mp hy with ⟨y1, y2, hy1, hy2, rfl⟩
  rw [def10 hXne hYne hx1 hy1 hx2 hy2]
  have hd1 := dist_real hx1 hy1
  have hd2 := dist_real hx2 hy2
  have hs1 := SQUARE_1.sq_isReal hd1
  have hs2 := SQUARE_1.sq_isReal hd2
  have hsum_r := XREAL_0.add_isReal hs1 hs2
  have hsum_0 := add_nonneg hs1 hs2 (sq_nonneg hd1) (sq_nonneg hd2)
  constructor
  · intro h0
    have hsum0 : (SQUARE_1.sq (METRIC_1.dist X x1 y1) +ᶜ SQUARE_1.sq (METRIC_1.dist Y x2 y2)) = ∅ :=
      SQUARE_1.th28 hsum_r zero_isReal hsum_0 (le_refl_r zero_isReal) (h0.trans SQUARE_1.th17.symm)
    have ⟨h1, h2⟩ := add_eq_zero_of_nonneg hs1 hs2 (sq_nonneg hd1) (sq_nonneg hd2) hsum0
    rw [dist_disc hX hx1 hy1 ((sq_eq_zero_iff hd1).mp h1),
        dist_disc hY hx2 hy2 ((sq_eq_zero_iff hd2).mp h2)]
  · intro heq
    have ⟨h1, h2⟩ := XTUPLE_0.th1 heq
    rw [h1, h2, dist_refl hX hy1, dist_refl hY hy2,
        (sq_eq_zero_iff zero_isReal).mpr rfl, add_zero_r zero_isReal, SQUARE_1.th17]

/-- Mizar `METRIC_3:11`: symmetry of `dist_cart2S`. -/
theorem th11 {X Y : MetrStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hX : isMetrSpace X) (hY : isMetrSpace Y) {x y : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product X.carrier Y.carrier)
    (hy : y ∈ ZFMISC_1.product X.carrier Y.carrier) :
    BINOP_1.apply2 (dist_cart2S X Y) x y = BINOP_1.apply2 (dist_cart2S X Y) y x := by
  rcases (ZFMISC_1.def2 _ _ x).mp hx with ⟨x1, x2, hx1, hx2, rfl⟩
  rcases (ZFMISC_1.def2 _ _ y).mp hy with ⟨y1, y2, hy1, hy2, rfl⟩
  rw [def10 hXne hYne hx1 hy1 hx2 hy2, def10 hXne hYne hy1 hx1 hy2 hx2,
      dist_symm hX hx1 hy1, dist_symm hY hx2 hy2]

/-- Mizar `METRIC_3:12`: 2D Minkowski inequality
`sqrt((a + c)^2 + (b + d)^2) ≤ sqrt(a^2 + b^2) + sqrt(c^2 + d^2)` for `a, b, c, d ≥ 0`. -/
theorem th12 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b)
    (hc0 : (∅ : TarskiSet.{u}) ≤ᵉ c) (hd0 : (∅ : TarskiSet.{u}) ≤ᵉ d) :
    SQUARE_1.sqrt (SQUARE_1.sq (a +ᶜ c) +ᶜ SQUARE_1.sq (b +ᶜ d)) ≤ᵉ
      (SQUARE_1.sqrt (SQUARE_1.sq a +ᶜ SQUARE_1.sq b) +ᶜ
       SQUARE_1.sqrt (SQUARE_1.sq c +ᶜ SQUARE_1.sq d)) := by
  have ha2 := SQUARE_1.sq_isReal ha; have hb2 := SQUARE_1.sq_isReal hb
  have hc2 := SQUARE_1.sq_isReal hc; have hd2 := SQUARE_1.sq_isReal hd
  have hab2_r := XREAL_0.add_isReal ha2 hb2
  have hcd2_r := XREAL_0.add_isReal hc2 hd2
  have hab2_0 := add_nonneg ha2 hb2 (sq_nonneg ha) (sq_nonneg hb)
  have hcd2_0 := add_nonneg hc2 hd2 (sq_nonneg hc) (sq_nonneg hd)
  have hA_r := SQUARE_1.sqrt_isReal (SQUARE_1.sq a +ᶜ SQUARE_1.sq b)
  have hB_r := SQUARE_1.sqrt_isReal (SQUARE_1.sq c +ᶜ SQUARE_1.sq d)
  have hA_spec := SQUARE_1.def2 hab2_r hab2_0
  have hB_spec := SQUARE_1.def2 hcd2_r hcd2_0
  have hac_r := XREAL_0.mul_isReal ha hc
  have hbd_r := XREAL_0.mul_isReal hb hd
  have had_r := XREAL_0.mul_isReal ha hd
  have hbc_r := XREAL_0.mul_isReal hb hc
  -- 2D Cauchy-Schwarz: (a*c + b*d)^2 ≤ (a^2 + b^2)*(c^2 + d^2)
  have hCS_sq : SQUARE_1.sq (a *ᶜ c +ᶜ b *ᶜ d) ≤ᵉ
      ((SQUARE_1.sq a +ᶜ SQUARE_1.sq b) *ᶜ (SQUARE_1.sq c +ᶜ SQUARE_1.sq d)) := by
    have h2le : ((XCMPLX_1.two *ᶜ (a *ᶜ d)) *ᶜ (b *ᶜ c)) ≤ᵉ
        (SQUARE_1.sq (a *ᶜ d) +ᶜ SQUARE_1.sq (b *ᶜ c)) :=
      two_mul_le_sq_add_sq had_r hbc_r
    have hmid : ((XCMPLX_1.two *ᶜ (a *ᶜ c)) *ᶜ (b *ᶜ d)) = ((XCMPLX_1.two *ᶜ (a *ᶜ d)) *ᶜ (b *ᶜ c)) := by
      rw [mul_assoc_r two_isReal hac_r hbd_r, mul_assoc_r two_isReal had_r hbc_r,
          mul_four_swap ha hc hb hd]
    have hLHS : SQUARE_1.sq (a *ᶜ c +ᶜ b *ᶜ d) =
        ((SQUARE_1.sq (a *ᶜ c) +ᶜ SQUARE_1.sq (b *ᶜ d)) +ᶜ ((XCMPLX_1.two *ᶜ (a *ᶜ d)) *ᶜ (b *ᶜ c))) := by
      rw [SQUARE_1.th4 (rC hac_r) (rC hbd_r), hmid,
          add_assoc_r (SQUARE_1.sq_isReal hac_r) (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal had_r) hbc_r) (SQUARE_1.sq_isReal hbd_r),
          add_comm_r (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal had_r) hbc_r) (SQUARE_1.sq_isReal hbd_r),
          ← add_assoc_r (SQUARE_1.sq_isReal hac_r) (SQUARE_1.sq_isReal hbd_r) (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal had_r) hbc_r)]
    have hRHS : ((SQUARE_1.sq a +ᶜ SQUARE_1.sq b) *ᶜ (SQUARE_1.sq c +ᶜ SQUARE_1.sq d)) =
        ((SQUARE_1.sq (a *ᶜ c) +ᶜ SQUARE_1.sq (b *ᶜ d)) +ᶜ (SQUARE_1.sq (a *ᶜ d) +ᶜ SQUARE_1.sq (b *ᶜ c))) := by
      rw [add_mul_r ha2 hb2 hcd2_r, mul_add_r ha2 hc2 hd2, mul_add_r hb2 hc2 hd2,
          ← SQUARE_1.th9 (rC ha) (rC hc), ← SQUARE_1.th9 (rC ha) (rC hd),
          ← SQUARE_1.th9 (rC hb) (rC hc), ← SQUARE_1.th9 (rC hb) (rC hd),
          add_comm_r (SQUARE_1.sq_isReal hbc_r) (SQUARE_1.sq_isReal hbd_r),
          add_four_swap (SQUARE_1.sq_isReal hac_r) (SQUARE_1.sq_isReal had_r)
            (SQUARE_1.sq_isReal hbd_r) (SQUARE_1.sq_isReal hbc_r)]
    rw [hLHS, hRHS]
    exact XREAL_1.th7
      (XREAL_0.add_isReal (SQUARE_1.sq_isReal hac_r) (SQUARE_1.sq_isReal hbd_r))
      (XREAL_0.add_isReal (SQUARE_1.sq_isReal hac_r) (SQUARE_1.sq_isReal hbd_r))
      (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal had_r) hbc_r)
      (XREAL_0.add_isReal (SQUARE_1.sq_isReal had_r) (SQUARE_1.sq_isReal hbc_r))
      (le_refl_r (XREAL_0.add_isReal (SQUARE_1.sq_isReal hac_r) (SQUARE_1.sq_isReal hbd_r))) h2le
  have hCS : (a *ᶜ c +ᶜ b *ᶜ d) ≤ᵉ
      (SQUARE_1.sqrt (SQUARE_1.sq a +ᶜ SQUARE_1.sq b) *ᶜ SQUARE_1.sqrt (SQUARE_1.sq c +ᶜ SQUARE_1.sq d)) := by
    have hnn := add_nonneg hac_r hbd_r (mul_nonneg ha hc ha0 hc0) (mul_nonneg hb hd hb0 hd0)
    have hsq := SQUARE_1.th26 (SQUARE_1.sq_isReal (XREAL_0.add_isReal hac_r hbd_r))
      (XREAL_0.mul_isReal hab2_r hcd2_r) (sq_nonneg (XREAL_0.add_isReal hac_r hbd_r)) hCS_sq
    rw [SQUARE_1.th22 (XREAL_0.add_isReal hac_r hbd_r) hnn,
        SQUARE_1.th29 hab2_r hcd2_r hab2_0 hcd2_0] at hsq
    exact hsq
  -- Square both sides: (a+c)^2 + (b+d)^2 ≤ (sqrt(a^2+b^2) + sqrt(c^2+d^2))^2
  have hmain : (SQUARE_1.sq (a +ᶜ c) +ᶜ SQUARE_1.sq (b +ᶜ d)) ≤ᵉ
      SQUARE_1.sq (SQUARE_1.sqrt (SQUARE_1.sq a +ᶜ SQUARE_1.sq b) +ᶜ
                   SQUARE_1.sqrt (SQUARE_1.sq c +ᶜ SQUARE_1.sq d)) := by
    have hL : (SQUARE_1.sq (a +ᶜ c) +ᶜ SQUARE_1.sq (b +ᶜ d)) =
        (((SQUARE_1.sq a +ᶜ SQUARE_1.sq b) +ᶜ (SQUARE_1.sq c +ᶜ SQUARE_1.sq d)) +ᶜ
         (XCMPLX_1.two *ᶜ (a *ᶜ c +ᶜ b *ᶜ d))) := by
      rw [SQUARE_1.th4 (rC ha) (rC hc), SQUARE_1.th4 (rC hb) (rC hd),
          mul_assoc_r two_isReal ha hc, mul_assoc_r two_isReal hb hd,
          mul_add_r two_isReal hac_r hbd_r,
          add_four_swap (XREAL_0.add_isReal ha2 (XREAL_0.mul_isReal two_isReal hac_r)) hc2
            (XREAL_0.add_isReal hb2 (XREAL_0.mul_isReal two_isReal hbd_r)) hd2,
          add_four_swap ha2 (XREAL_0.mul_isReal two_isReal hac_r) hb2 (XREAL_0.mul_isReal two_isReal hbd_r),
          add_assoc_r hab2_r (XREAL_0.add_isReal (XREAL_0.mul_isReal two_isReal hac_r) (XREAL_0.mul_isReal two_isReal hbd_r)) hcd2_r,
          add_comm_r (XREAL_0.add_isReal (XREAL_0.mul_isReal two_isReal hac_r) (XREAL_0.mul_isReal two_isReal hbd_r)) hcd2_r,
          ← add_assoc_r hab2_r hcd2_r (XREAL_0.add_isReal (XREAL_0.mul_isReal two_isReal hac_r) (XREAL_0.mul_isReal two_isReal hbd_r))]
    have hR : SQUARE_1.sq (SQUARE_1.sqrt (SQUARE_1.sq a +ᶜ SQUARE_1.sq b) +ᶜ
                           SQUARE_1.sqrt (SQUARE_1.sq c +ᶜ SQUARE_1.sq d)) =
        (((SQUARE_1.sq a +ᶜ SQUARE_1.sq b) +ᶜ (SQUARE_1.sq c +ᶜ SQUARE_1.sq d)) +ᶜ
         (XCMPLX_1.two *ᶜ (SQUARE_1.sqrt (SQUARE_1.sq a +ᶜ SQUARE_1.sq b) *ᶜ
                           SQUARE_1.sqrt (SQUARE_1.sq c +ᶜ SQUARE_1.sq d)))) := by
      rw [SQUARE_1.th4 (rC hA_r) (rC hB_r), hA_spec.2, hB_spec.2,
          mul_assoc_r two_isReal hA_r hB_r,
          add_assoc_r hab2_r (XREAL_0.mul_isReal two_isReal (XREAL_0.mul_isReal hA_r hB_r)) hcd2_r,
          add_comm_r (XREAL_0.mul_isReal two_isReal (XREAL_0.mul_isReal hA_r hB_r)) hcd2_r,
          ← add_assoc_r hab2_r hcd2_r (XREAL_0.mul_isReal two_isReal (XREAL_0.mul_isReal hA_r hB_r))]
    rw [hL, hR]
    have h2CS : (XCMPLX_1.two *ᶜ (a *ᶜ c +ᶜ b *ᶜ d)) ≤ᵉ
        (XCMPLX_1.two *ᶜ (SQUARE_1.sqrt (SQUARE_1.sq a +ᶜ SQUARE_1.sq b) *ᶜ
                          SQUARE_1.sqrt (SQUARE_1.sq c +ᶜ SQUARE_1.sq d))) := by
      rw [mul_comm_r two_isReal (XREAL_0.add_isReal hac_r hbd_r),
          mul_comm_r two_isReal (XREAL_0.mul_isReal hA_r hB_r)]
      exact XREAL_1.th64 (XREAL_0.add_isReal hac_r hbd_r) (XREAL_0.mul_isReal hA_r hB_r) two_isReal hCS zero_le_two
    exact XREAL_1.th7 (XREAL_0.add_isReal hab2_r hcd2_r) (XREAL_0.add_isReal hab2_r hcd2_r)
      (XREAL_0.mul_isReal two_isReal (XREAL_0.add_isReal hac_r hbd_r))
      (XREAL_0.mul_isReal two_isReal (XREAL_0.mul_isReal hA_r hB_r))
      (le_refl_r (XREAL_0.add_isReal hab2_r hcd2_r)) h2CS
  have hL_r := XREAL_0.add_isReal (SQUARE_1.sq_isReal (XREAL_0.add_isReal ha hc))
    (SQUARE_1.sq_isReal (XREAL_0.add_isReal hb hd))
  have hL_0 := add_nonneg (SQUARE_1.sq_isReal (XREAL_0.add_isReal ha hc))
    (SQUARE_1.sq_isReal (XREAL_0.add_isReal hb hd))
    (sq_nonneg (XREAL_0.add_isReal ha hc)) (sq_nonneg (XREAL_0.add_isReal hb hd))
  have hres := SQUARE_1.th26 hL_r (SQUARE_1.sq_isReal (XREAL_0.add_isReal hA_r hB_r)) hL_0 hmain
  rwa [SQUARE_1.th22 (XREAL_0.add_isReal hA_r hB_r) (add_nonneg hA_r hB_r hA_spec.1 hB_spec.1)] at hres

/-- Mizar `METRIC_3:13`: triangle inequality for `dist_cart2S`. -/
theorem th13 {X Y : MetrStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hX : isMetrSpace X) (hY : isMetrSpace Y) {x y z : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product X.carrier Y.carrier)
    (hy : y ∈ ZFMISC_1.product X.carrier Y.carrier)
    (hz : z ∈ ZFMISC_1.product X.carrier Y.carrier) :
    BINOP_1.apply2 (dist_cart2S X Y) x z ≤ᵉ
      (BINOP_1.apply2 (dist_cart2S X Y) x y +ᶜ BINOP_1.apply2 (dist_cart2S X Y) y z) := by
  rcases (ZFMISC_1.def2 _ _ x).mp hx with ⟨x1, x2, hx1, hx2, rfl⟩
  rcases (ZFMISC_1.def2 _ _ y).mp hy with ⟨y1, y2, hy1, hy2, rfl⟩
  rcases (ZFMISC_1.def2 _ _ z).mp hz with ⟨z1, z2, hz1, hz2, rfl⟩
  rw [def10 hXne hYne hx1 hz1 hx2 hz2, def10 hXne hYne hx1 hy1 hx2 hy2, def10 hXne hYne hy1 hz1 hy2 hz2]
  have ha := dist_real hx1 hy1; have hb := dist_real hx2 hy2
  have hc := dist_real hy1 hz1; have hd := dist_real hy2 hz2
  have h1 := SQUARE_1.th15 (dist_real hx1 hz1) (XREAL_0.add_isReal ha hc)
    (dist_nonneg hX hXne hx1 hz1) (dist_tri hX hx1 hy1 hz1)
  have h2 := SQUARE_1.th15 (dist_real hx2 hz2) (XREAL_0.add_isReal hb hd)
    (dist_nonneg hY hYne hx2 hz2) (dist_tri hY hx2 hy2 hz2)
  have hsum := XREAL_1.th7
    (SQUARE_1.sq_isReal (dist_real hx1 hz1)) (SQUARE_1.sq_isReal (XREAL_0.add_isReal ha hc))
    (SQUARE_1.sq_isReal (dist_real hx2 hz2)) (SQUARE_1.sq_isReal (XREAL_0.add_isReal hb hd)) h1 h2
  have hsq := SQUARE_1.th26
    (XREAL_0.add_isReal (SQUARE_1.sq_isReal (dist_real hx1 hz1)) (SQUARE_1.sq_isReal (dist_real hx2 hz2)))
    (XREAL_0.add_isReal (SQUARE_1.sq_isReal (XREAL_0.add_isReal ha hc)) (SQUARE_1.sq_isReal (XREAL_0.add_isReal hb hd)))
    (add_nonneg (SQUARE_1.sq_isReal (dist_real hx1 hz1)) (SQUARE_1.sq_isReal (dist_real hx2 hz2))
      (sq_nonneg (dist_real hx1 hz1)) (sq_nonneg (dist_real hx2 hz2))) hsum
  exact le_trans_r (SQUARE_1.sqrt_isReal _) (SQUARE_1.sqrt_isReal _)
    (XREAL_0.add_isReal (SQUARE_1.sqrt_isReal _) (SQUARE_1.sqrt_isReal _)) hsq
    (th12 ha hb hc hd (dist_nonneg hX hXne hx1 hy1) (dist_nonneg hY hYne hx2 hy2)
      (dist_nonneg hX hXne hy1 hz1) (dist_nonneg hY hYne hy2 hz2))

/-- Mizar `METRIC_3:def 11`: `dist2S(x, y) = dist_cart2S(X, Y).(x, y)`. -/
noncomputable def dist2S (X Y : MetrStruct.{u}) (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  BINOP_1.apply2 (dist_cart2S X Y) x y

/-- Mizar `METRIC_3:def 12`: `MetrSpaceCart2S(X, Y)`. -/
noncomputable def MetrSpaceCart2S {X Y : MetrStruct.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hY : Y.carrier ≠ (∅ : TarskiSet.{u})) : MetrStruct.{u} :=
  { toOneSorted := ⟨ZFMISC_1.product X.carrier Y.carrier⟩
    distance := dist_cart2S X Y
    distance_isFunctionOf := dist_cart2S_isFunctionOf hX hY }

theorem MetrSpaceCart2S_isMetrSpace {X Y : MetrStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hX : isMetrSpace X) (hY : isMetrSpace Y) :
    (MetrSpaceCart2S hXne hYne).carrier ≠ (∅ : TarskiSet.{u}) ∧
    isMetrSpace (MetrSpaceCart2S hXne hYne) := by
  have hne := product_nonempty hXne hYne
  refine ⟨hne,
    fun a ha => (th10 hXne hYne hX hY (elem_mem hne ha) (elem_mem hne ha)).mpr rfl,
    fun a b ha hb h0 => (th10 hXne hYne hX hY (elem_mem hne ha) (elem_mem hne hb)).mp h0,
    fun a b ha hb => th11 hXne hYne hX hY (elem_mem hne ha) (elem_mem hne hb),
    fun a b c ha hb hc => th13 hXne hYne hX hY (elem_mem hne ha) (elem_mem hne hb) (elem_mem hne hc)⟩

/-! ## 3-Fold Euclidean (L2) Product Metric Space (`Def13`–`Def15`, `Th14`–`Th18`) -/

theorem dist_cart3S_exists {X Y Z : MetrStruct.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hY : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZ : Z.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ f, FUNCT_2.isFunctionOf f
        (ZFMISC_1.product (ZFMISC_1.product3 X.carrier Y.carrier Z.carrier)
                          (ZFMISC_1.product3 X.carrier Y.carrier Z.carrier))
        NUMBERS.REAL ∧
      ∀ x1 y1 x2 y2 x3 y3, x1 ∈ X.carrier → y1 ∈ X.carrier →
        x2 ∈ Y.carrier → y2 ∈ Y.carrier → x3 ∈ Z.carrier → y3 ∈ Z.carrier →
        BINOP_1.apply2 f (XTUPLE_0.triple x1 x2 x3) (XTUPLE_0.triple y1 y2 y3) =
          SQUARE_1.sqrt
            ((SQUARE_1.sq (METRIC_1.dist X x1 y1) +ᶜ SQUARE_1.sq (METRIC_1.dist Y x2 y2)) +ᶜ
             SQUARE_1.sq (METRIC_1.dist Z x3 y3)) :=
  sch_LambdaMCART1 hX hY hZ REAL_nonempty
    (fun x1 y1 x2 y2 x3 y3 =>
      SQUARE_1.sqrt ((SQUARE_1.sq (METRIC_1.dist X x1 y1) +ᶜ SQUARE_1.sq (METRIC_1.dist Y x2 y2)) +ᶜ
                     SQUARE_1.sq (METRIC_1.dist Z x3 y3)))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => SQUARE_1.sqrt_isReal _)

/-- Mizar `METRIC_3:def 13`: `dist_cart3S(X, Y, Z)`. -/
noncomputable def dist_cart3S (X Y Z : MetrStruct.{u}) : TarskiSet.{u} := by
  classical
  exact if h : X.carrier ≠ (∅ : TarskiSet.{u}) ∧ Y.carrier ≠ (∅ : TarskiSet.{u}) ∧ Z.carrier ≠ (∅ : TarskiSet.{u}) then
    Classical.choose (dist_cart3S_exists h.1 h.2.1 h.2.2)
  else (∅ : TarskiSet.{u})

theorem dist_cart3S_isFunctionOf {X Y Z : MetrStruct.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hY : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZ : Z.carrier ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (dist_cart3S X Y Z)
      (ZFMISC_1.product (ZFMISC_1.product3 X.carrier Y.carrier Z.carrier)
                        (ZFMISC_1.product3 X.carrier Y.carrier Z.carrier))
      NUMBERS.REAL := by
  classical
  unfold dist_cart3S; rw [dite_eq_left ⟨hX, hY, hZ⟩]
  exact (Classical.choose_spec (dist_cart3S_exists hX hY hZ)).1

theorem def13 {X Y Z : MetrStruct.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hY : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZ : Z.carrier ≠ (∅ : TarskiSet.{u}))
    {x1 y1 x2 y2 x3 y3 : TarskiSet.{u}}
    (hx1 : x1 ∈ X.carrier) (hy1 : y1 ∈ X.carrier)
    (hx2 : x2 ∈ Y.carrier) (hy2 : y2 ∈ Y.carrier)
    (hx3 : x3 ∈ Z.carrier) (hy3 : y3 ∈ Z.carrier) :
    BINOP_1.apply2 (dist_cart3S X Y Z) (XTUPLE_0.triple x1 x2 x3) (XTUPLE_0.triple y1 y2 y3) =
      SQUARE_1.sqrt
        ((SQUARE_1.sq (METRIC_1.dist X x1 y1) +ᶜ SQUARE_1.sq (METRIC_1.dist Y x2 y2)) +ᶜ
         SQUARE_1.sq (METRIC_1.dist Z x3 y3)) := by
  classical
  unfold dist_cart3S; rw [dite_eq_left ⟨hX, hY, hZ⟩]
  exact (Classical.choose_spec (dist_cart3S_exists hX hY hZ)).2 x1 y1 x2 y2 x3 y3 hx1 hy1 hx2 hy2 hx3 hy3

/-- Mizar `METRIC_3:14`: `dist_cart3S(X,Y,Z).(x,y) = 0 ↔ x = y`. -/
theorem th14 {X Y Z : MetrStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (hX : isMetrSpace X) (hY : isMetrSpace Y) (hZ : isMetrSpace Z) {x y : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product3 X.carrier Y.carrier Z.carrier)
    (hy : y ∈ ZFMISC_1.product3 X.carrier Y.carrier Z.carrier) :
    BINOP_1.apply2 (dist_cart3S X Y Z) x y = (∅ : TarskiSet.{u}) ↔ x = y := by
  rcases mem_product3_iff.mp hx with ⟨x1, x2, x3, hx1, hx2, hx3, rfl⟩
  rcases mem_product3_iff.mp hy with ⟨y1, y2, y3, hy1, hy2, hy3, rfl⟩
  rw [def13 hXne hYne hZne hx1 hy1 hx2 hy2 hx3 hy3]
  have hd1 := dist_real hx1 hy1; have hd2 := dist_real hx2 hy2; have hd3 := dist_real hx3 hy3
  have hs1 := SQUARE_1.sq_isReal hd1; have hs2 := SQUARE_1.sq_isReal hd2; have hs3 := SQUARE_1.sq_isReal hd3
  have hs12_r := XREAL_0.add_isReal hs1 hs2
  have hs12_0 := add_nonneg hs1 hs2 (sq_nonneg hd1) (sq_nonneg hd2)
  have hsum_r := XREAL_0.add_isReal hs12_r hs3
  have hsum_0 := add_nonneg hs12_r hs3 hs12_0 (sq_nonneg hd3)
  constructor
  · intro h0
    have hsum0 := SQUARE_1.th28 hsum_r zero_isReal hsum_0 (le_refl_r zero_isReal) (h0.trans SQUARE_1.th17.symm)
    have ⟨h12, h3⟩ := add_eq_zero_of_nonneg hs12_r hs3 hs12_0 (sq_nonneg hd3) hsum0
    have ⟨h1, h2⟩ := add_eq_zero_of_nonneg hs1 hs2 (sq_nonneg hd1) (sq_nonneg hd2) h12
    rw [dist_disc hX hx1 hy1 ((sq_eq_zero_iff hd1).mp h1),
        dist_disc hY hx2 hy2 ((sq_eq_zero_iff hd2).mp h2),
        dist_disc hZ hx3 hy3 ((sq_eq_zero_iff hd3).mp h3)]
  · intro heq
    have ⟨h1, h2, h3⟩ := XTUPLE_0.th3 heq
    rw [h1, h2, h3, dist_refl hX hy1, dist_refl hY hy2, dist_refl hZ hy3,
        (sq_eq_zero_iff zero_isReal).mpr rfl, add_zero_r zero_isReal, add_zero_r zero_isReal, SQUARE_1.th17]

/-- Mizar `METRIC_3:15`: symmetry of `dist_cart3S`. -/
theorem th15 {X Y Z : MetrStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (hX : isMetrSpace X) (hY : isMetrSpace Y) (hZ : isMetrSpace Z) {x y : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product3 X.carrier Y.carrier Z.carrier)
    (hy : y ∈ ZFMISC_1.product3 X.carrier Y.carrier Z.carrier) :
    BINOP_1.apply2 (dist_cart3S X Y Z) x y = BINOP_1.apply2 (dist_cart3S X Y Z) y x := by
  rcases mem_product3_iff.mp hx with ⟨x1, x2, x3, hx1, hx2, hx3, rfl⟩
  rcases mem_product3_iff.mp hy with ⟨y1, y2, y3, hy1, hy2, hy3, rfl⟩
  rw [def13 hXne hYne hZne hx1 hy1 hx2 hy2 hx3 hy3, def13 hXne hYne hZne hy1 hx1 hy2 hx2 hy3 hx3,
      dist_symm hX hx1 hy1, dist_symm hY hx2 hy2, dist_symm hZ hx3 hy3]

/-- Mizar `METRIC_3:16`:
`2*(a*d)*(c*b) + 2*(a*f)*(e*c) + 2*(b*f)*(e*d) ≤ (a*d)^2 + (c*b)^2 + (a*f)^2 + (e*c)^2 + (b*f)^2 + (e*d)^2`. -/
theorem th16 {a b c d e f : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hd : XREAL_0.isReal d) (he : XREAL_0.isReal e) (hf : XREAL_0.isReal f) :
    ((((XCMPLX_1.two *ᶜ (a *ᶜ d)) *ᶜ (c *ᶜ b)) +ᶜ
      ((XCMPLX_1.two *ᶜ (a *ᶜ f)) *ᶜ (e *ᶜ c))) +ᶜ
      ((XCMPLX_1.two *ᶜ (b *ᶜ f)) *ᶜ (e *ᶜ d))) ≤ᵉ
    (((((SQUARE_1.sq (a *ᶜ d) +ᶜ SQUARE_1.sq (c *ᶜ b)) +ᶜ SQUARE_1.sq (a *ᶜ f)) +ᶜ
        SQUARE_1.sq (e *ᶜ c)) +ᶜ SQUARE_1.sq (b *ᶜ f)) +ᶜ SQUARE_1.sq (e *ᶜ d)) := by
  have had := XREAL_0.mul_isReal ha hd; have hcb := XREAL_0.mul_isReal hc hb
  have haf := XREAL_0.mul_isReal ha hf; have hec := XREAL_0.mul_isReal he hc
  have hbf := XREAL_0.mul_isReal hb hf; have hed := XREAL_0.mul_isReal he hd
  have h1 := two_mul_le_sq_add_sq had hcb
  have h2 := two_mul_le_sq_add_sq haf hec
  have h3 := two_mul_le_sq_add_sq hbf hed
  have h12 := XREAL_1.th7
    (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal had) hcb)
    (XREAL_0.add_isReal (SQUARE_1.sq_isReal had) (SQUARE_1.sq_isReal hcb))
    (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal haf) hec)
    (XREAL_0.add_isReal (SQUARE_1.sq_isReal haf) (SQUARE_1.sq_isReal hec)) h1 h2
  have h123 := XREAL_1.th7
    (XREAL_0.add_isReal (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal had) hcb)
      (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal haf) hec))
    (XREAL_0.add_isReal (XREAL_0.add_isReal (SQUARE_1.sq_isReal had) (SQUARE_1.sq_isReal hcb))
      (XREAL_0.add_isReal (SQUARE_1.sq_isReal haf) (SQUARE_1.sq_isReal hec)))
    (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal hbf) hed)
    (XREAL_0.add_isReal (SQUARE_1.sq_isReal hbf) (SQUARE_1.sq_isReal hed)) h12 h3
  have hass :
      ((SQUARE_1.sq (a *ᶜ d) +ᶜ SQUARE_1.sq (c *ᶜ b)) +ᶜ (SQUARE_1.sq (a *ᶜ f) +ᶜ SQUARE_1.sq (e *ᶜ c))) +ᶜ
      (SQUARE_1.sq (b *ᶜ f) +ᶜ SQUARE_1.sq (e *ᶜ d)) =
      (((((SQUARE_1.sq (a *ᶜ d) +ᶜ SQUARE_1.sq (c *ᶜ b)) +ᶜ SQUARE_1.sq (a *ᶜ f)) +ᶜ
        SQUARE_1.sq (e *ᶜ c)) +ᶜ SQUARE_1.sq (b *ᶜ f)) +ᶜ SQUARE_1.sq (e *ᶜ d)) := by
    rw [← add_assoc_r (XREAL_0.add_isReal (SQUARE_1.sq_isReal had) (SQUARE_1.sq_isReal hcb))
          (SQUARE_1.sq_isReal haf) (SQUARE_1.sq_isReal hec),
        ← add_assoc_r
          (XREAL_0.add_isReal (XREAL_0.add_isReal (XREAL_0.add_isReal (SQUARE_1.sq_isReal had) (SQUARE_1.sq_isReal hcb))
            (SQUARE_1.sq_isReal haf)) (SQUARE_1.sq_isReal hec))
          (SQUARE_1.sq_isReal hbf) (SQUARE_1.sq_isReal hed)]
  rwa [hass] at h123

/-- Mizar `METRIC_3:17`: 3D Cauchy–Schwarz inequality
`(a*c + b*d + e*f)^2 ≤ (a^2 + b^2 + e^2)*(c^2 + d^2 + f^2)`. -/
theorem th17 {a b c d e f : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hd : XREAL_0.isReal d) (he : XREAL_0.isReal e) (hf : XREAL_0.isReal f) :
    SQUARE_1.sq ((a *ᶜ c +ᶜ b *ᶜ d) +ᶜ e *ᶜ f) ≤ᵉ
      (((SQUARE_1.sq a +ᶜ SQUARE_1.sq b) +ᶜ SQUARE_1.sq e) *ᶜ
       ((SQUARE_1.sq c +ᶜ SQUARE_1.sq d) +ᶜ SQUARE_1.sq f)) := by
  have hac := XREAL_0.mul_isReal ha hc; have hbd := XREAL_0.mul_isReal hb hd; have hef := XREAL_0.mul_isReal he hf
  have had := XREAL_0.mul_isReal ha hd; have hcb := XREAL_0.mul_isReal hc hb
  have haf := XREAL_0.mul_isReal ha hf; have hec := XREAL_0.mul_isReal he hc
  have hbf := XREAL_0.mul_isReal hb hf; have hed := XREAL_0.mul_isReal he hd
  have ha2 := SQUARE_1.sq_isReal ha; have hb2 := SQUARE_1.sq_isReal hb; have he2 := SQUARE_1.sq_isReal he
  have hc2 := SQUARE_1.sq_isReal hc; have hd2 := SQUARE_1.sq_isReal hd; have hf2 := SQUARE_1.sq_isReal hf
  have hcross1 : ((XCMPLX_1.two *ᶜ (a *ᶜ c)) *ᶜ (b *ᶜ d)) = ((XCMPLX_1.two *ᶜ (a *ᶜ d)) *ᶜ (c *ᶜ b)) := by
    rw [mul_assoc_r two_isReal hac hbd, mul_assoc_r two_isReal had hcb,
        mul_four_swap ha hc hb hd, mul_comm_r hb hc]
  have hcross2 : ((XCMPLX_1.two *ᶜ (a *ᶜ c)) *ᶜ (e *ᶜ f)) = ((XCMPLX_1.two *ᶜ (a *ᶜ f)) *ᶜ (e *ᶜ c)) := by
    rw [mul_assoc_r two_isReal hac hef, mul_assoc_r two_isReal haf hec,
        mul_four_swap ha hc he hf]
  have hcross3 : ((XCMPLX_1.two *ᶜ (b *ᶜ d)) *ᶜ (e *ᶜ f)) = ((XCMPLX_1.two *ᶜ (b *ᶜ f)) *ᶜ (e *ᶜ d)) := by
    rw [mul_assoc_r two_isReal hbd hef, mul_assoc_r two_isReal hbf hed,
        mul_four_swap hb hd he hf]
  -- Expand LHS = ((ac)^2 + (bd)^2 + (ef)^2) + (2(ad)(cb) + 2(af)(ec) + 2(bf)(ed))
  have hL : SQUARE_1.sq ((a *ᶜ c +ᶜ b *ᶜ d) +ᶜ e *ᶜ f) =
      (((SQUARE_1.sq (a *ᶜ c) +ᶜ SQUARE_1.sq (b *ᶜ d)) +ᶜ SQUARE_1.sq (e *ᶜ f)) +ᶜ
       ((((XCMPLX_1.two *ᶜ (a *ᶜ d)) *ᶜ (c *ᶜ b)) +ᶜ ((XCMPLX_1.two *ᶜ (a *ᶜ f)) *ᶜ (e *ᶜ c))) +ᶜ
        ((XCMPLX_1.two *ᶜ (b *ᶜ f)) *ᶜ (e *ᶜ d)))) := by
    have hD : ((XCMPLX_1.two *ᶜ (a *ᶜ c +ᶜ b *ᶜ d)) *ᶜ (e *ᶜ f)) =
        (((XCMPLX_1.two *ᶜ (a *ᶜ f)) *ᶜ (e *ᶜ c)) +ᶜ ((XCMPLX_1.two *ᶜ (b *ᶜ f)) *ᶜ (e *ᶜ d))) := by
      rw [mul_add_r two_isReal hac hbd,
          add_mul_r (XREAL_0.mul_isReal two_isReal hac) (XREAL_0.mul_isReal two_isReal hbd) hef,
          hcross2, hcross3]
    rw [SQUARE_1.th4 (rC (XREAL_0.add_isReal hac hbd)) (rC hef),
        SQUARE_1.th4 (rC hac) (rC hbd), hcross1, hD]
    have h1 := SQUARE_1.sq_isReal hac; have h2 := SQUARE_1.sq_isReal hbd; have h3 := SQUARE_1.sq_isReal hef
    have k1 := XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal had) hcb
    have k2 := XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal haf) hec
    have k3 := XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal hbf) hed
    rw [add_assoc_r h1 k1 h2, add_comm_r k1 h2, ← add_assoc_r h1 h2 k1,
        add_assoc_r (XREAL_0.add_isReal h1 h2) k1 (XREAL_0.add_isReal k2 k3),
        ← add_assoc_r k1 k2 k3,
        add_assoc_r (XREAL_0.add_isReal h1 h2) (XREAL_0.add_isReal (XREAL_0.add_isReal k1 k2) k3) h3,
        add_comm_r (XREAL_0.add_isReal (XREAL_0.add_isReal k1 k2) k3) h3,
        ← add_assoc_r (XREAL_0.add_isReal h1 h2) h3 (XREAL_0.add_isReal (XREAL_0.add_isReal k1 k2) k3)]
  -- Expand RHS = ((ac)^2 + (bd)^2 + (ef)^2) + ((ad)^2 + (cb)^2 + (af)^2 + (ec)^2 + (bf)^2 + (ed)^2)
  have hR : (((SQUARE_1.sq a +ᶜ SQUARE_1.sq b) +ᶜ SQUARE_1.sq e) *ᶜ
             ((SQUARE_1.sq c +ᶜ SQUARE_1.sq d) +ᶜ SQUARE_1.sq f)) =
      (((SQUARE_1.sq (a *ᶜ c) +ᶜ SQUARE_1.sq (b *ᶜ d)) +ᶜ SQUARE_1.sq (e *ᶜ f)) +ᶜ
       (((((SQUARE_1.sq (a *ᶜ d) +ᶜ SQUARE_1.sq (c *ᶜ b)) +ᶜ SQUARE_1.sq (a *ᶜ f)) +ᶜ
          SQUARE_1.sq (e *ᶜ c)) +ᶜ SQUARE_1.sq (b *ᶜ f)) +ᶜ SQUARE_1.sq (e *ᶜ d))) := by
    have hcdf := XREAL_0.add_isReal (XREAL_0.add_isReal hc2 hd2) hf2
    have hrow : ∀ x, XREAL_0.isReal x →
        SQUARE_1.sq x *ᶜ ((SQUARE_1.sq c +ᶜ SQUARE_1.sq d) +ᶜ SQUARE_1.sq f) =
        ((SQUARE_1.sq (x *ᶜ c) +ᶜ SQUARE_1.sq (x *ᶜ d)) +ᶜ SQUARE_1.sq (x *ᶜ f)) := by
      intro x hx
      have hx2 := SQUARE_1.sq_isReal hx
      rw [mul_add_r hx2 (XREAL_0.add_isReal hc2 hd2) hf2, mul_add_r hx2 hc2 hd2,
          ← SQUARE_1.th9 (rC hx) (rC hc), ← SQUARE_1.th9 (rC hx) (rC hd), ← SQUARE_1.th9 (rC hx) (rC hf)]
    rw [add_mul_r (XREAL_0.add_isReal ha2 hb2) he2 hcdf,
        add_mul_r ha2 hb2 hcdf,
        hrow a ha, hrow b hb, hrow e he,
        mul_comm_r hb hc]
    have s1 := SQUARE_1.sq_isReal hac; have s2 := SQUARE_1.sq_isReal had; have s3 := SQUARE_1.sq_isReal haf
    have s4 := SQUARE_1.sq_isReal hcb; have s5 := SQUARE_1.sq_isReal hbd; have s6 := SQUARE_1.sq_isReal hbf
    have s7 := SQUARE_1.sq_isReal hec; have s8 := SQUARE_1.sq_isReal hed; have s9 := SQUARE_1.sq_isReal hef
    -- Rearrange 9 summands: ((s1+s2)+s3) + ((s4+s5)+s6) + ((s7+s8)+s9)
    --                     = ((s1+s5)+s9) + (((((s2+s4)+s3)+s7)+s6)+s8)
    calc (((SQUARE_1.sq (a *ᶜ c) +ᶜ SQUARE_1.sq (a *ᶜ d)) +ᶜ SQUARE_1.sq (a *ᶜ f)) +ᶜ
          ((SQUARE_1.sq (c *ᶜ b) +ᶜ SQUARE_1.sq (b *ᶜ d)) +ᶜ SQUARE_1.sq (b *ᶜ f))) +ᶜ
         ((SQUARE_1.sq (e *ᶜ c) +ᶜ SQUARE_1.sq (e *ᶜ d)) +ᶜ SQUARE_1.sq (e *ᶜ f))
      _ = (((SQUARE_1.sq (a *ᶜ c) +ᶜ SQUARE_1.sq (b *ᶜ d)) +ᶜ (SQUARE_1.sq (a *ᶜ d) +ᶜ SQUARE_1.sq (c *ᶜ b))) +ᶜ
           (SQUARE_1.sq (a *ᶜ f) +ᶜ SQUARE_1.sq (b *ᶜ f))) +ᶜ
          ((SQUARE_1.sq (e *ᶜ c) +ᶜ SQUARE_1.sq (e *ᶜ d)) +ᶜ SQUARE_1.sq (e *ᶜ f)) := by
            rw [add_four_swap (XREAL_0.add_isReal s1 s2) s3 (XREAL_0.add_isReal s4 s5) s6,
                add_comm_r s4 s5, add_four_swap s1 s2 s5 s4]
      _ = ((SQUARE_1.sq (a *ᶜ c) +ᶜ SQUARE_1.sq (b *ᶜ d)) +ᶜ
           (((SQUARE_1.sq (a *ᶜ d) +ᶜ SQUARE_1.sq (c *ᶜ b)) +ᶜ SQUARE_1.sq (a *ᶜ f)) +ᶜ SQUARE_1.sq (b *ᶜ f))) +ᶜ
          (SQUARE_1.sq (e *ᶜ f) +ᶜ (SQUARE_1.sq (e *ᶜ c) +ᶜ SQUARE_1.sq (e *ᶜ d))) := by
            rw [add_assoc_r (XREAL_0.add_isReal s1 s5) (XREAL_0.add_isReal s2 s4) (XREAL_0.add_isReal s3 s6),
                ← add_assoc_r (XREAL_0.add_isReal s2 s4) s3 s6,
                add_comm_r (XREAL_0.add_isReal s7 s8) s9]
      _ = ((SQUARE_1.sq (a *ᶜ c) +ᶜ SQUARE_1.sq (b *ᶜ d)) +ᶜ SQUARE_1.sq (e *ᶜ f)) +ᶜ
          ((((SQUARE_1.sq (a *ᶜ d) +ᶜ SQUARE_1.sq (c *ᶜ b)) +ᶜ SQUARE_1.sq (a *ᶜ f)) +ᶜ SQUARE_1.sq (b *ᶜ f)) +ᶜ
           (SQUARE_1.sq (e *ᶜ c) +ᶜ SQUARE_1.sq (e *ᶜ d))) := by
            rw [add_four_swap (XREAL_0.add_isReal s1 s5)
                  (XREAL_0.add_isReal (XREAL_0.add_isReal (XREAL_0.add_isReal s2 s4) s3) s6)
                  s9 (XREAL_0.add_isReal s7 s8)]
      _ = ((SQUARE_1.sq (a *ᶜ c) +ᶜ SQUARE_1.sq (b *ᶜ d)) +ᶜ SQUARE_1.sq (e *ᶜ f)) +ᶜ
          (((((SQUARE_1.sq (a *ᶜ d) +ᶜ SQUARE_1.sq (c *ᶜ b)) +ᶜ SQUARE_1.sq (a *ᶜ f)) +ᶜ
             SQUARE_1.sq (e *ᶜ c)) +ᶜ SQUARE_1.sq (b *ᶜ f)) +ᶜ SQUARE_1.sq (e *ᶜ d)) := by
            have hbase := XREAL_0.add_isReal (XREAL_0.add_isReal s2 s4) s3
            rw [← add_assoc_r (XREAL_0.add_isReal hbase s6) s7 s8,
                add_assoc_r hbase s6 s7, add_comm_r s6 s7, ← add_assoc_r hbase s7 s6]
  rw [hL, hR]
  have hdiag := XREAL_0.add_isReal (XREAL_0.add_isReal (SQUARE_1.sq_isReal hac) (SQUARE_1.sq_isReal hbd))
    (SQUARE_1.sq_isReal hef)
  exact XREAL_1.th7 hdiag hdiag
    (XREAL_0.add_isReal
      (XREAL_0.add_isReal (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal had) hcb)
        (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal haf) hec))
      (XREAL_0.mul_isReal (XREAL_0.mul_isReal two_isReal hbf) hed))
    (XREAL_0.add_isReal
      (XREAL_0.add_isReal
        (XREAL_0.add_isReal
          (XREAL_0.add_isReal (XREAL_0.add_isReal (SQUARE_1.sq_isReal had) (SQUARE_1.sq_isReal hcb))
            (SQUARE_1.sq_isReal haf))
          (SQUARE_1.sq_isReal hec))
        (SQUARE_1.sq_isReal hbf))
      (SQUARE_1.sq_isReal hed))
    (le_refl_r hdiag) (th16 ha hb hc hd he hf)

/-- Helper: 3D Minkowski inequality from `th17`. -/
private theorem minkowski3 {a b c d e f : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hd : XREAL_0.isReal d) (he : XREAL_0.isReal e) (hf : XREAL_0.isReal f)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hb0 : (∅ : TarskiSet.{u}) ≤ᵉ b)
    (hc0 : (∅ : TarskiSet.{u}) ≤ᵉ c) (hd0 : (∅ : TarskiSet.{u}) ≤ᵉ d)
    (he0 : (∅ : TarskiSet.{u}) ≤ᵉ e) (hf0 : (∅ : TarskiSet.{u}) ≤ᵉ f) :
    SQUARE_1.sqrt ((SQUARE_1.sq (a +ᶜ c) +ᶜ SQUARE_1.sq (b +ᶜ d)) +ᶜ SQUARE_1.sq (e +ᶜ f)) ≤ᵉ
      (SQUARE_1.sqrt ((SQUARE_1.sq a +ᶜ SQUARE_1.sq b) +ᶜ SQUARE_1.sq e) +ᶜ
       SQUARE_1.sqrt ((SQUARE_1.sq c +ᶜ SQUARE_1.sq d) +ᶜ SQUARE_1.sq f)) := by
  have ha2 := SQUARE_1.sq_isReal ha; have hb2 := SQUARE_1.sq_isReal hb; have he2 := SQUARE_1.sq_isReal he
  have hc2 := SQUARE_1.sq_isReal hc; have hd2 := SQUARE_1.sq_isReal hd; have hf2 := SQUARE_1.sq_isReal hf
  have h1_r := XREAL_0.add_isReal (XREAL_0.add_isReal ha2 hb2) he2
  have h2_r := XREAL_0.add_isReal (XREAL_0.add_isReal hc2 hd2) hf2
  have h1_0 := add_nonneg (XREAL_0.add_isReal ha2 hb2) he2 (add_nonneg ha2 hb2 (sq_nonneg ha) (sq_nonneg hb)) (sq_nonneg he)
  have h2_0 := add_nonneg (XREAL_0.add_isReal hc2 hd2) hf2 (add_nonneg hc2 hd2 (sq_nonneg hc) (sq_nonneg hd)) (sq_nonneg hf)
  have hA_r := SQUARE_1.sqrt_isReal ((SQUARE_1.sq a +ᶜ SQUARE_1.sq b) +ᶜ SQUARE_1.sq e)
  have hB_r := SQUARE_1.sqrt_isReal ((SQUARE_1.sq c +ᶜ SQUARE_1.sq d) +ᶜ SQUARE_1.sq f)
  have hA_spec := SQUARE_1.def2 h1_r h1_0
  have hB_spec := SQUARE_1.def2 h2_r h2_0
  have hac := XREAL_0.mul_isReal ha hc; have hbd := XREAL_0.mul_isReal hb hd; have hef := XREAL_0.mul_isReal he hf
  have hdot_r := XREAL_0.add_isReal (XREAL_0.add_isReal hac hbd) hef
  have hdot_0 := add_nonneg (XREAL_0.add_isReal hac hbd) hef
    (add_nonneg hac hbd (mul_nonneg ha hc ha0 hc0) (mul_nonneg hb hd hb0 hd0)) (mul_nonneg he hf he0 hf0)
  have hCS : ((a *ᶜ c +ᶜ b *ᶜ d) +ᶜ e *ᶜ f) ≤ᵉ
      (SQUARE_1.sqrt ((SQUARE_1.sq a +ᶜ SQUARE_1.sq b) +ᶜ SQUARE_1.sq e) *ᶜ
       SQUARE_1.sqrt ((SQUARE_1.sq c +ᶜ SQUARE_1.sq d) +ᶜ SQUARE_1.sq f)) := by
    have hsq := SQUARE_1.th26 (SQUARE_1.sq_isReal hdot_r) (XREAL_0.mul_isReal h1_r h2_r)
      (sq_nonneg hdot_r) (th17 ha hb hc hd he hf)
    rw [SQUARE_1.th22 hdot_r hdot_0, SQUARE_1.th29 h1_r h2_r h1_0 h2_0] at hsq
    exact hsq
  have hmain : ((SQUARE_1.sq (a +ᶜ c) +ᶜ SQUARE_1.sq (b +ᶜ d)) +ᶜ SQUARE_1.sq (e +ᶜ f)) ≤ᵉ
      SQUARE_1.sq (SQUARE_1.sqrt ((SQUARE_1.sq a +ᶜ SQUARE_1.sq b) +ᶜ SQUARE_1.sq e) +ᶜ
                   SQUARE_1.sqrt ((SQUARE_1.sq c +ᶜ SQUARE_1.sq d) +ᶜ SQUARE_1.sq f)) := by
    have hL : ((SQUARE_1.sq (a +ᶜ c) +ᶜ SQUARE_1.sq (b +ᶜ d)) +ᶜ SQUARE_1.sq (e +ᶜ f)) =
        ((((SQUARE_1.sq a +ᶜ SQUARE_1.sq b) +ᶜ SQUARE_1.sq e) +ᶜ
          ((SQUARE_1.sq c +ᶜ SQUARE_1.sq d) +ᶜ SQUARE_1.sq f)) +ᶜ
         (XCMPLX_1.two *ᶜ ((a *ᶜ c +ᶜ b *ᶜ d) +ᶜ e *ᶜ f))) := by
      have h2dist : (XCMPLX_1.two *ᶜ ((a *ᶜ c +ᶜ b *ᶜ d) +ᶜ e *ᶜ f)) =
          (((XCMPLX_1.two *ᶜ (a *ᶜ c)) +ᶜ (XCMPLX_1.two *ᶜ (b *ᶜ d))) +ᶜ (XCMPLX_1.two *ᶜ (e *ᶜ f))) := by
        rw [mul_add_r two_isReal (XREAL_0.add_isReal hac hbd) hef,
            mul_add_r two_isReal hac hbd]
      rw [SQUARE_1.th4 (rC ha) (rC hc), SQUARE_1.th4 (rC hb) (rC hd), SQUARE_1.th4 (rC he) (rC hf),
          mul_assoc_r two_isReal ha hc, mul_assoc_r two_isReal hb hd, mul_assoc_r two_isReal he hf, h2dist]
      have t1 := XREAL_0.mul_isReal two_isReal hac
      have t2 := XREAL_0.mul_isReal two_isReal hbd
      have t3 := XREAL_0.mul_isReal two_isReal hef
      rw [add_four_swap (XREAL_0.add_isReal ha2 t1) hc2 (XREAL_0.add_isReal hb2 t2) hd2,
          add_four_swap ha2 t1 hb2 t2,
          add_assoc_r (XREAL_0.add_isReal ha2 hb2) (XREAL_0.add_isReal t1 t2) (XREAL_0.add_isReal hc2 hd2),
          add_comm_r (XREAL_0.add_isReal t1 t2) (XREAL_0.add_isReal hc2 hd2),
          ← add_assoc_r (XREAL_0.add_isReal ha2 hb2) (XREAL_0.add_isReal hc2 hd2) (XREAL_0.add_isReal t1 t2),
          add_assoc_r he2 t3 hf2, add_comm_r t3 hf2, ← add_assoc_r he2 hf2 t3,
          add_four_swap (XREAL_0.add_isReal (XREAL_0.add_isReal ha2 hb2) (XREAL_0.add_isReal hc2 hd2))
            (XREAL_0.add_isReal t1 t2) (XREAL_0.add_isReal he2 hf2) t3,
          add_four_swap (XREAL_0.add_isReal ha2 hb2) (XREAL_0.add_isReal hc2 hd2) he2 hf2]
    have hR : SQUARE_1.sq (SQUARE_1.sqrt ((SQUARE_1.sq a +ᶜ SQUARE_1.sq b) +ᶜ SQUARE_1.sq e) +ᶜ
                           SQUARE_1.sqrt ((SQUARE_1.sq c +ᶜ SQUARE_1.sq d) +ᶜ SQUARE_1.sq f)) =
        ((((SQUARE_1.sq a +ᶜ SQUARE_1.sq b) +ᶜ SQUARE_1.sq e) +ᶜ
          ((SQUARE_1.sq c +ᶜ SQUARE_1.sq d) +ᶜ SQUARE_1.sq f)) +ᶜ
         (XCMPLX_1.two *ᶜ (SQUARE_1.sqrt ((SQUARE_1.sq a +ᶜ SQUARE_1.sq b) +ᶜ SQUARE_1.sq e) *ᶜ
                           SQUARE_1.sqrt ((SQUARE_1.sq c +ᶜ SQUARE_1.sq d) +ᶜ SQUARE_1.sq f)))) := by
      rw [SQUARE_1.th4 (rC hA_r) (rC hB_r), hA_spec.2, hB_spec.2,
          mul_assoc_r two_isReal hA_r hB_r,
          add_assoc_r h1_r (XREAL_0.mul_isReal two_isReal (XREAL_0.mul_isReal hA_r hB_r)) h2_r,
          add_comm_r (XREAL_0.mul_isReal two_isReal (XREAL_0.mul_isReal hA_r hB_r)) h2_r,
          ← add_assoc_r h1_r h2_r (XREAL_0.mul_isReal two_isReal (XREAL_0.mul_isReal hA_r hB_r))]
    rw [hL, hR]
    have h2CS : (XCMPLX_1.two *ᶜ ((a *ᶜ c +ᶜ b *ᶜ d) +ᶜ e *ᶜ f)) ≤ᵉ
        (XCMPLX_1.two *ᶜ (SQUARE_1.sqrt ((SQUARE_1.sq a +ᶜ SQUARE_1.sq b) +ᶜ SQUARE_1.sq e) *ᶜ
                          SQUARE_1.sqrt ((SQUARE_1.sq c +ᶜ SQUARE_1.sq d) +ᶜ SQUARE_1.sq f))) := by
      rw [mul_comm_r two_isReal hdot_r, mul_comm_r two_isReal (XREAL_0.mul_isReal hA_r hB_r)]
      exact XREAL_1.th64 hdot_r (XREAL_0.mul_isReal hA_r hB_r) two_isReal hCS zero_le_two
    exact XREAL_1.th7 (XREAL_0.add_isReal h1_r h2_r) (XREAL_0.add_isReal h1_r h2_r)
      (XREAL_0.mul_isReal two_isReal hdot_r) (XREAL_0.mul_isReal two_isReal (XREAL_0.mul_isReal hA_r hB_r))
      (le_refl_r (XREAL_0.add_isReal h1_r h2_r)) h2CS
  have hL_r := XREAL_0.add_isReal
    (XREAL_0.add_isReal (SQUARE_1.sq_isReal (XREAL_0.add_isReal ha hc))
      (SQUARE_1.sq_isReal (XREAL_0.add_isReal hb hd)))
    (SQUARE_1.sq_isReal (XREAL_0.add_isReal he hf))
  have hL_0 := add_nonneg
    (XREAL_0.add_isReal (SQUARE_1.sq_isReal (XREAL_0.add_isReal ha hc))
      (SQUARE_1.sq_isReal (XREAL_0.add_isReal hb hd)))
    (SQUARE_1.sq_isReal (XREAL_0.add_isReal he hf))
    (add_nonneg (SQUARE_1.sq_isReal (XREAL_0.add_isReal ha hc))
      (SQUARE_1.sq_isReal (XREAL_0.add_isReal hb hd))
      (sq_nonneg (XREAL_0.add_isReal ha hc)) (sq_nonneg (XREAL_0.add_isReal hb hd)))
    (sq_nonneg (XREAL_0.add_isReal he hf))
  have hres := SQUARE_1.th26 hL_r (SQUARE_1.sq_isReal (XREAL_0.add_isReal hA_r hB_r)) hL_0 hmain
  rwa [SQUARE_1.th22 (XREAL_0.add_isReal hA_r hB_r) (add_nonneg hA_r hB_r hA_spec.1 hB_spec.1)] at hres

/-- Mizar `METRIC_3:18`: triangle inequality for `dist_cart3S`. -/
theorem th18 {X Y Z : MetrStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (hX : isMetrSpace X) (hY : isMetrSpace Y) (hZ : isMetrSpace Z) {x y z : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product3 X.carrier Y.carrier Z.carrier)
    (hy : y ∈ ZFMISC_1.product3 X.carrier Y.carrier Z.carrier)
    (hz : z ∈ ZFMISC_1.product3 X.carrier Y.carrier Z.carrier) :
    BINOP_1.apply2 (dist_cart3S X Y Z) x z ≤ᵉ
      (BINOP_1.apply2 (dist_cart3S X Y Z) x y +ᶜ BINOP_1.apply2 (dist_cart3S X Y Z) y z) := by
  rcases mem_product3_iff.mp hx with ⟨x1, x2, x3, hx1, hx2, hx3, rfl⟩
  rcases mem_product3_iff.mp hy with ⟨y1, y2, y3, hy1, hy2, hy3, rfl⟩
  rcases mem_product3_iff.mp hz with ⟨z1, z2, z3, hz1, hz2, hz3, rfl⟩
  rw [def13 hXne hYne hZne hx1 hz1 hx2 hz2 hx3 hz3,
      def13 hXne hYne hZne hx1 hy1 hx2 hy2 hx3 hy3,
      def13 hXne hYne hZne hy1 hz1 hy2 hz2 hy3 hz3]
  have ha := dist_real hx1 hy1; have hb := dist_real hx2 hy2; have he := dist_real hx3 hy3
  have hc := dist_real hy1 hz1; have hd := dist_real hy2 hz2; have hf := dist_real hy3 hz3
  have h1 := SQUARE_1.th15 (dist_real hx1 hz1) (XREAL_0.add_isReal ha hc)
    (dist_nonneg hX hXne hx1 hz1) (dist_tri hX hx1 hy1 hz1)
  have h2 := SQUARE_1.th15 (dist_real hx2 hz2) (XREAL_0.add_isReal hb hd)
    (dist_nonneg hY hYne hx2 hz2) (dist_tri hY hx2 hy2 hz2)
  have h3 := SQUARE_1.th15 (dist_real hx3 hz3) (XREAL_0.add_isReal he hf)
    (dist_nonneg hZ hZne hx3 hz3) (dist_tri hZ hx3 hy3 hz3)
  have h12 := XREAL_1.th7
    (SQUARE_1.sq_isReal (dist_real hx1 hz1)) (SQUARE_1.sq_isReal (XREAL_0.add_isReal ha hc))
    (SQUARE_1.sq_isReal (dist_real hx2 hz2)) (SQUARE_1.sq_isReal (XREAL_0.add_isReal hb hd)) h1 h2
  have h123 := XREAL_1.th7
    (XREAL_0.add_isReal (SQUARE_1.sq_isReal (dist_real hx1 hz1)) (SQUARE_1.sq_isReal (dist_real hx2 hz2)))
    (XREAL_0.add_isReal (SQUARE_1.sq_isReal (XREAL_0.add_isReal ha hc)) (SQUARE_1.sq_isReal (XREAL_0.add_isReal hb hd)))
    (SQUARE_1.sq_isReal (dist_real hx3 hz3)) (SQUARE_1.sq_isReal (XREAL_0.add_isReal he hf)) h12 h3
  have hsq := SQUARE_1.th26
    (XREAL_0.add_isReal (XREAL_0.add_isReal (SQUARE_1.sq_isReal (dist_real hx1 hz1)) (SQUARE_1.sq_isReal (dist_real hx2 hz2)))
      (SQUARE_1.sq_isReal (dist_real hx3 hz3)))
    (XREAL_0.add_isReal (XREAL_0.add_isReal (SQUARE_1.sq_isReal (XREAL_0.add_isReal ha hc))
      (SQUARE_1.sq_isReal (XREAL_0.add_isReal hb hd))) (SQUARE_1.sq_isReal (XREAL_0.add_isReal he hf)))
    (add_nonneg (XREAL_0.add_isReal (SQUARE_1.sq_isReal (dist_real hx1 hz1)) (SQUARE_1.sq_isReal (dist_real hx2 hz2)))
      (SQUARE_1.sq_isReal (dist_real hx3 hz3))
      (add_nonneg (SQUARE_1.sq_isReal (dist_real hx1 hz1)) (SQUARE_1.sq_isReal (dist_real hx2 hz2))
        (sq_nonneg (dist_real hx1 hz1)) (sq_nonneg (dist_real hx2 hz2)))
      (sq_nonneg (dist_real hx3 hz3))) h123
  exact le_trans_r (SQUARE_1.sqrt_isReal _) (SQUARE_1.sqrt_isReal _)
    (XREAL_0.add_isReal (SQUARE_1.sqrt_isReal _) (SQUARE_1.sqrt_isReal _)) hsq
    (minkowski3 ha hb hc hd he hf
      (dist_nonneg hX hXne hx1 hy1) (dist_nonneg hY hYne hx2 hy2)
      (dist_nonneg hX hXne hy1 hz1) (dist_nonneg hY hYne hy2 hz2)
      (dist_nonneg hZ hZne hx3 hy3) (dist_nonneg hZ hZne hy3 hz3))

/-- Mizar `METRIC_3:def 14`: `dist3S(x, y) = dist_cart3S(X, Y, Z).(x, y)`. -/
noncomputable def dist3S (X Y Z : MetrStruct.{u}) (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  BINOP_1.apply2 (dist_cart3S X Y Z) x y

/-- Mizar `METRIC_3:def 15`: `MetrSpaceCart3S(X, Y, Z)`. -/
noncomputable def MetrSpaceCart3S {X Y Z : MetrStruct.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u})) (hY : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZ : Z.carrier ≠ (∅ : TarskiSet.{u})) : MetrStruct.{u} :=
  { toOneSorted := ⟨ZFMISC_1.product3 X.carrier Y.carrier Z.carrier⟩
    distance := dist_cart3S X Y Z
    distance_isFunctionOf := dist_cart3S_isFunctionOf hX hY hZ }

theorem MetrSpaceCart3S_isMetrSpace {X Y Z : MetrStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (hX : isMetrSpace X) (hY : isMetrSpace Y) (hZ : isMetrSpace Z) :
    (MetrSpaceCart3S hXne hYne hZne).carrier ≠ (∅ : TarskiSet.{u}) ∧
    isMetrSpace (MetrSpaceCart3S hXne hYne hZne) := by
  have hne := product3_nonempty hXne hYne hZne
  refine ⟨hne,
    fun a ha => (th14 hXne hYne hZne hX hY hZ (elem_mem hne ha) (elem_mem hne ha)).mpr rfl,
    fun a b ha hb h0 => (th14 hXne hYne hZne hX hY hZ (elem_mem hne ha) (elem_mem hne hb)).mp h0,
    fun a b ha hb => th15 hXne hYne hZne hX hY hZ (elem_mem hne ha) (elem_mem hne hb),
    fun a b c ha hb hc => th18 hXne hYne hZne hX hY hZ (elem_mem hne ha) (elem_mem hne hb) (elem_mem hne hc)⟩

/-! ## Concrete `ℝ²` and `ℝ³` Taxi & Euclidean Metric Spaces (`Def16`–`Def23`, `Th19`–`Th30`) -/

/-- Mizar `METRIC_3:def 16`: `taxi_dist2` on `[:REAL, REAL:]`. -/
noncomputable def taxi_dist2 : TarskiSet.{u} :=
  dist_cart2 METRIC_1.RealSpace METRIC_1.RealSpace

theorem taxi_dist2_isFunctionOf :
    FUNCT_2.isFunctionOf (taxi_dist2.{u})
      (ZFMISC_1.product (ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL)
                        (ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL))
      NUMBERS.REAL :=
  dist_cart2_isFunctionOf METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1

theorem def16 {x1 y1 x2 y2 : TarskiSet.{u}}
    (hx1 : x1 ∈ NUMBERS.REAL) (hy1 : y1 ∈ NUMBERS.REAL)
    (hx2 : x2 ∈ NUMBERS.REAL) (hy2 : y2 ∈ NUMBERS.REAL) :
    BINOP_1.apply2 (taxi_dist2.{u}) (TARSKI.pair x1 x2) (TARSKI.pair y1 y2) =
      (BINOP_1.apply2 METRIC_1.real_dist x1 y1 +ᶜ BINOP_1.apply2 METRIC_1.real_dist x2 y2) :=
  def1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 hx1 hy1 hx2 hy2

/-- Mizar `METRIC_3:19`: `taxi_dist2.(x, y) = 0 ↔ x = y`. -/
theorem th19 {x y : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL)
    (hy : y ∈ ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL) :
    BINOP_1.apply2 (taxi_dist2.{u}) x y = (∅ : TarskiSet.{u}) ↔ x = y :=
  th1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1
      METRIC_1.RealSpace_isMetrSpace.{u, u}.2 METRIC_1.RealSpace_isMetrSpace.{u, u}.2 hx hy

/-- Mizar `METRIC_3:20`: `taxi_dist2.(x, y) = taxi_dist2.(y, x)`. -/
theorem th20 {x y : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL)
    (hy : y ∈ ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL) :
    BINOP_1.apply2 (taxi_dist2.{u}) x y = BINOP_1.apply2 (taxi_dist2.{u}) y x :=
  th2 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1
      METRIC_1.RealSpace_isMetrSpace.{u, u}.2 METRIC_1.RealSpace_isMetrSpace.{u, u}.2 hx hy

/-- Mizar `METRIC_3:21`: triangle inequality for `taxi_dist2`. -/
theorem th21 {x y z : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL)
    (hy : y ∈ ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL)
    (hz : z ∈ ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL) :
    BINOP_1.apply2 (taxi_dist2.{u}) x z ≤ᵉ
      (BINOP_1.apply2 (taxi_dist2.{u}) x y +ᶜ BINOP_1.apply2 (taxi_dist2.{u}) y z) :=
  th3 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1
      METRIC_1.RealSpace_isMetrSpace.{u, u}.2 METRIC_1.RealSpace_isMetrSpace.{u, u}.2 hx hy hz

/-- Mizar `METRIC_3:def 17`: `RealSpaceCart2 = MetrStruct(# [:REAL, REAL:], taxi_dist2 #)`. -/
noncomputable def RealSpaceCart2 : MetrStruct.{u} :=
  MetrSpaceCart2 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1

theorem RealSpaceCart2_isMetrSpace :
    (RealSpaceCart2.{u}).carrier ≠ (∅ : TarskiSet.{u}) ∧ isMetrSpace (RealSpaceCart2.{u}) :=
  MetrSpaceCart2_isMetrSpace METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1
    METRIC_1.RealSpace_isMetrSpace.{u, u}.2 METRIC_1.RealSpace_isMetrSpace.{u, u}.2

/-- Mizar `METRIC_3:def 18`: `Eukl_dist2` on `[:REAL, REAL:]`. -/
noncomputable def Eukl_dist2 : TarskiSet.{u} :=
  dist_cart2S METRIC_1.RealSpace METRIC_1.RealSpace

theorem Eukl_dist2_isFunctionOf :
    FUNCT_2.isFunctionOf (Eukl_dist2.{u})
      (ZFMISC_1.product (ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL)
                        (ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL))
      NUMBERS.REAL :=
  dist_cart2S_isFunctionOf METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1

theorem def18 {x1 y1 x2 y2 : TarskiSet.{u}}
    (hx1 : x1 ∈ NUMBERS.REAL) (hy1 : y1 ∈ NUMBERS.REAL)
    (hx2 : x2 ∈ NUMBERS.REAL) (hy2 : y2 ∈ NUMBERS.REAL) :
    BINOP_1.apply2 (Eukl_dist2.{u}) (TARSKI.pair x1 x2) (TARSKI.pair y1 y2) =
      SQUARE_1.sqrt
        (SQUARE_1.sq (BINOP_1.apply2 METRIC_1.real_dist x1 y1) +ᶜ
         SQUARE_1.sq (BINOP_1.apply2 METRIC_1.real_dist x2 y2)) :=
  def10 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 hx1 hy1 hx2 hy2

/-- Mizar `METRIC_3:22`: `Eukl_dist2.(x, y) = 0 ↔ x = y`. -/
theorem th22 {x y : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL)
    (hy : y ∈ ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL) :
    BINOP_1.apply2 (Eukl_dist2.{u}) x y = (∅ : TarskiSet.{u}) ↔ x = y :=
  th10 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1
       METRIC_1.RealSpace_isMetrSpace.{u, u}.2 METRIC_1.RealSpace_isMetrSpace.{u, u}.2 hx hy

/-- Mizar `METRIC_3:23`: `Eukl_dist2.(x, y) = Eukl_dist2.(y, x)`. -/
theorem th23 {x y : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL)
    (hy : y ∈ ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL) :
    BINOP_1.apply2 (Eukl_dist2.{u}) x y = BINOP_1.apply2 (Eukl_dist2.{u}) y x :=
  th11 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1
       METRIC_1.RealSpace_isMetrSpace.{u, u}.2 METRIC_1.RealSpace_isMetrSpace.{u, u}.2 hx hy

/-- Mizar `METRIC_3:24`: triangle inequality for `Eukl_dist2`. -/
theorem th24 {x y z : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL)
    (hy : y ∈ ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL)
    (hz : z ∈ ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL) :
    BINOP_1.apply2 (Eukl_dist2.{u}) x z ≤ᵉ
      (BINOP_1.apply2 (Eukl_dist2.{u}) x y +ᶜ BINOP_1.apply2 (Eukl_dist2.{u}) y z) :=
  th13 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1
       METRIC_1.RealSpace_isMetrSpace.{u, u}.2 METRIC_1.RealSpace_isMetrSpace.{u, u}.2 hx hy hz

/-- Mizar `METRIC_3:def 19`: `EuklSpace2 = MetrStruct(# [:REAL, REAL:], Eukl_dist2 #)`. -/
noncomputable def EuklSpace2 : MetrStruct.{u} :=
  MetrSpaceCart2S METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1

theorem EuklSpace2_isMetrSpace :
    (EuklSpace2.{u}).carrier ≠ (∅ : TarskiSet.{u}) ∧ isMetrSpace (EuklSpace2.{u}) :=
  MetrSpaceCart2S_isMetrSpace METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1
    METRIC_1.RealSpace_isMetrSpace.{u, u}.2 METRIC_1.RealSpace_isMetrSpace.{u, u}.2

/-- Mizar `METRIC_3:def 20`: `taxi_dist3` on `[:REAL, REAL, REAL:]`. -/
noncomputable def taxi_dist3 : TarskiSet.{u} :=
  dist_cart3 METRIC_1.RealSpace METRIC_1.RealSpace METRIC_1.RealSpace

theorem taxi_dist3_isFunctionOf :
    FUNCT_2.isFunctionOf (taxi_dist3.{u})
      (ZFMISC_1.product (ZFMISC_1.product3 NUMBERS.REAL NUMBERS.REAL NUMBERS.REAL)
                        (ZFMISC_1.product3 NUMBERS.REAL NUMBERS.REAL NUMBERS.REAL))
      NUMBERS.REAL :=
  dist_cart3_isFunctionOf METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1
    METRIC_1.RealSpace_isMetrSpace.{u, u}.1

theorem def20 {x1 y1 x2 y2 x3 y3 : TarskiSet.{u}}
    (hx1 : x1 ∈ NUMBERS.REAL) (hy1 : y1 ∈ NUMBERS.REAL)
    (hx2 : x2 ∈ NUMBERS.REAL) (hy2 : y2 ∈ NUMBERS.REAL)
    (hx3 : x3 ∈ NUMBERS.REAL) (hy3 : y3 ∈ NUMBERS.REAL) :
    BINOP_1.apply2 (taxi_dist3.{u}) (XTUPLE_0.triple x1 x2 x3) (XTUPLE_0.triple y1 y2 y3) =
      ((BINOP_1.apply2 METRIC_1.real_dist x1 y1 +ᶜ BINOP_1.apply2 METRIC_1.real_dist x2 y2) +ᶜ
       BINOP_1.apply2 METRIC_1.real_dist x3 y3) :=
  def4 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1
    METRIC_1.RealSpace_isMetrSpace.{u, u}.1 hx1 hy1 hx2 hy2 hx3 hy3

/-- Mizar `METRIC_3:25`: `taxi_dist3.(x, y) = 0 ↔ x = y`. -/
theorem th25 {x y : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product3 NUMBERS.REAL NUMBERS.REAL NUMBERS.REAL)
    (hy : y ∈ ZFMISC_1.product3 NUMBERS.REAL NUMBERS.REAL NUMBERS.REAL) :
    BINOP_1.apply2 (taxi_dist3.{u}) x y = (∅ : TarskiSet.{u}) ↔ x = y :=
  th4 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1
      METRIC_1.RealSpace_isMetrSpace.{u, u}.2 METRIC_1.RealSpace_isMetrSpace.{u, u}.2 METRIC_1.RealSpace_isMetrSpace.{u, u}.2 hx hy

/-- Mizar `METRIC_3:26`: `taxi_dist3.(x, y) = taxi_dist3.(y, x)`. -/
theorem th26 {x y : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product3 NUMBERS.REAL NUMBERS.REAL NUMBERS.REAL)
    (hy : y ∈ ZFMISC_1.product3 NUMBERS.REAL NUMBERS.REAL NUMBERS.REAL) :
    BINOP_1.apply2 (taxi_dist3.{u}) x y = BINOP_1.apply2 (taxi_dist3.{u}) y x :=
  th5 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1
      METRIC_1.RealSpace_isMetrSpace.{u, u}.2 METRIC_1.RealSpace_isMetrSpace.{u, u}.2 METRIC_1.RealSpace_isMetrSpace.{u, u}.2 hx hy

/-- Mizar `METRIC_3:27`: triangle inequality for `taxi_dist3`. -/
theorem th27 {x y z : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product3 NUMBERS.REAL NUMBERS.REAL NUMBERS.REAL)
    (hy : y ∈ ZFMISC_1.product3 NUMBERS.REAL NUMBERS.REAL NUMBERS.REAL)
    (hz : z ∈ ZFMISC_1.product3 NUMBERS.REAL NUMBERS.REAL NUMBERS.REAL) :
    BINOP_1.apply2 (taxi_dist3.{u}) x z ≤ᵉ
      (BINOP_1.apply2 (taxi_dist3.{u}) x y +ᶜ BINOP_1.apply2 (taxi_dist3.{u}) y z) :=
  th6 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1
      METRIC_1.RealSpace_isMetrSpace.{u, u}.2 METRIC_1.RealSpace_isMetrSpace.{u, u}.2 METRIC_1.RealSpace_isMetrSpace.{u, u}.2 hx hy hz

/-- Mizar `METRIC_3:def 21`: `RealSpaceCart3 = MetrStruct(# [:REAL, REAL, REAL:], taxi_dist3 #)`. -/
noncomputable def RealSpaceCart3 : MetrStruct.{u} :=
  MetrSpaceCart3 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1
    METRIC_1.RealSpace_isMetrSpace.{u, u}.1

theorem RealSpaceCart3_isMetrSpace :
    (RealSpaceCart3.{u}).carrier ≠ (∅ : TarskiSet.{u}) ∧ isMetrSpace (RealSpaceCart3.{u}) :=
  MetrSpaceCart3_isMetrSpace METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1
    METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.2
    METRIC_1.RealSpace_isMetrSpace.{u, u}.2 METRIC_1.RealSpace_isMetrSpace.{u, u}.2

/-- Mizar `METRIC_3:def 22`: `Eukl_dist3` on `[:REAL, REAL, REAL:]`. -/
noncomputable def Eukl_dist3 : TarskiSet.{u} :=
  dist_cart3S METRIC_1.RealSpace METRIC_1.RealSpace METRIC_1.RealSpace

theorem Eukl_dist3_isFunctionOf :
    FUNCT_2.isFunctionOf (Eukl_dist3.{u})
      (ZFMISC_1.product (ZFMISC_1.product3 NUMBERS.REAL NUMBERS.REAL NUMBERS.REAL)
                        (ZFMISC_1.product3 NUMBERS.REAL NUMBERS.REAL NUMBERS.REAL))
      NUMBERS.REAL :=
  dist_cart3S_isFunctionOf METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1
    METRIC_1.RealSpace_isMetrSpace.{u, u}.1

theorem def22 {x1 y1 x2 y2 x3 y3 : TarskiSet.{u}}
    (hx1 : x1 ∈ NUMBERS.REAL) (hy1 : y1 ∈ NUMBERS.REAL)
    (hx2 : x2 ∈ NUMBERS.REAL) (hy2 : y2 ∈ NUMBERS.REAL)
    (hx3 : x3 ∈ NUMBERS.REAL) (hy3 : y3 ∈ NUMBERS.REAL) :
    BINOP_1.apply2 (Eukl_dist3.{u}) (XTUPLE_0.triple x1 x2 x3) (XTUPLE_0.triple y1 y2 y3) =
      SQUARE_1.sqrt
        ((SQUARE_1.sq (BINOP_1.apply2 METRIC_1.real_dist x1 y1) +ᶜ
          SQUARE_1.sq (BINOP_1.apply2 METRIC_1.real_dist x2 y2)) +ᶜ
         SQUARE_1.sq (BINOP_1.apply2 METRIC_1.real_dist x3 y3)) :=
  def13 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1
    METRIC_1.RealSpace_isMetrSpace.{u, u}.1 hx1 hy1 hx2 hy2 hx3 hy3

/-- Mizar `METRIC_3:28`: `Eukl_dist3.(x, y) = 0 ↔ x = y`. -/
theorem th28 {x y : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product3 NUMBERS.REAL NUMBERS.REAL NUMBERS.REAL)
    (hy : y ∈ ZFMISC_1.product3 NUMBERS.REAL NUMBERS.REAL NUMBERS.REAL) :
    BINOP_1.apply2 (Eukl_dist3.{u}) x y = (∅ : TarskiSet.{u}) ↔ x = y :=
  th14 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1
       METRIC_1.RealSpace_isMetrSpace.{u, u}.2 METRIC_1.RealSpace_isMetrSpace.{u, u}.2 METRIC_1.RealSpace_isMetrSpace.{u, u}.2 hx hy

/-- Mizar `METRIC_3:29`: `Eukl_dist3.(x, y) = Eukl_dist3.(y, x)`. -/
theorem th29 {x y : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product3 NUMBERS.REAL NUMBERS.REAL NUMBERS.REAL)
    (hy : y ∈ ZFMISC_1.product3 NUMBERS.REAL NUMBERS.REAL NUMBERS.REAL) :
    BINOP_1.apply2 (Eukl_dist3.{u}) x y = BINOP_1.apply2 (Eukl_dist3.{u}) y x :=
  th15 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1
       METRIC_1.RealSpace_isMetrSpace.{u, u}.2 METRIC_1.RealSpace_isMetrSpace.{u, u}.2 METRIC_1.RealSpace_isMetrSpace.{u, u}.2 hx hy

/-- Mizar `METRIC_3:30`: triangle inequality for `Eukl_dist3`. -/
theorem th30 {x y z : TarskiSet.{u}}
    (hx : x ∈ ZFMISC_1.product3 NUMBERS.REAL NUMBERS.REAL NUMBERS.REAL)
    (hy : y ∈ ZFMISC_1.product3 NUMBERS.REAL NUMBERS.REAL NUMBERS.REAL)
    (hz : z ∈ ZFMISC_1.product3 NUMBERS.REAL NUMBERS.REAL NUMBERS.REAL) :
    BINOP_1.apply2 (Eukl_dist3.{u}) x z ≤ᵉ
      (BINOP_1.apply2 (Eukl_dist3.{u}) x y +ᶜ BINOP_1.apply2 (Eukl_dist3.{u}) y z) :=
  th18 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1
       METRIC_1.RealSpace_isMetrSpace.{u, u}.2 METRIC_1.RealSpace_isMetrSpace.{u, u}.2 METRIC_1.RealSpace_isMetrSpace.{u, u}.2 hx hy hz

/-- Mizar `METRIC_3:def 23`: `EuklSpace3 = MetrStruct(# [:REAL, REAL, REAL:], Eukl_dist3 #)`. -/
noncomputable def EuklSpace3 : MetrStruct.{u} :=
  MetrSpaceCart3S METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1
    METRIC_1.RealSpace_isMetrSpace.{u, u}.1

theorem EuklSpace3_isMetrSpace :
    (EuklSpace3.{u}).carrier ≠ (∅ : TarskiSet.{u}) ∧ isMetrSpace (EuklSpace3.{u}) :=
  MetrSpaceCart3S_isMetrSpace METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.1
    METRIC_1.RealSpace_isMetrSpace.{u, u}.1 METRIC_1.RealSpace_isMetrSpace.{u, u}.2
    METRIC_1.RealSpace_isMetrSpace.{u, u}.2 METRIC_1.RealSpace_isMetrSpace.{u, u}.2

end METRIC_3
