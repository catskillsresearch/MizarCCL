/-
Copyright (c) 1989-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/
module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.BINOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.ORDINAL2
public import MizarCCL.CARD_1
public import MizarCCL.FINSET_1
public import MizarCCL.ARYTM_2
public import MizarCCL.ARYTM_0
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.NAT_D
public import MizarCCL.COMPLEX1
public import MizarCCL.ABSVALUE
public import MizarCCL.BINOP_2
public import MizarCCL.SETWISEO
public import MizarCCL.FINSEQOP
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1

/-!
# GROUP_1 — Groups

1–1 translation of Mizar's `GROUP_1` (`vendor/mml/group_1.miz`,
*Groups*, by Wojciech A. Trybulec).

Defines `isUnital`, `isGroupLike`, `isAssociative`, `isGroup`,
`oneG` (`1_G`), `invG` (`h"`), `inverseOp`, `power`, `pow` (`h |^ i`),
`isOfOrder0`, `ord`, `isCommutative`, `isUnityPreserving`,
and proves all 51 theorems (`th1`–`th51`).
-/

@[expose] public section

namespace GROUP_1

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local prefix:75 " -ᶜ " => XCMPLX_0.neg
local infixl:50 " ≤ᵉ " => XXREAL_0.le
local infixl:50 " <ᵉ " => XXREAL_0.lt

-- ============================================================================
-- Local helpers
-- ============================================================================

private theorem elem_mem {M : ALGSTR_0.MultMagma.{u}} (hne : M.carrier ≠ (∅ : TarskiSet.{u}))
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x M.toOneSorted) : x ∈ M.carrier :=
  SUBSET_1.isElement_mem (fun h => hne (by
    apply TARSKI.extensionality; intro z
    exact ⟨fun hz => False.elim ((XBOOLE_0.def1 _).mp h ⟨z, hz⟩),
           fun hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩)) hx

private theorem mem_elem {M : ALGSTR_0.MultMagma.{u}} {x : TarskiSet.{u}} (hx : x ∈ M.carrier) :
    STRUCT_0.isElement x M.toOneSorted :=
  SUBSET_1.isElement_of hx

private theorem mul_isElem {M : ALGSTR_0.MultMagma.{u}} {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x M.toOneSorted) (hy : STRUCT_0.isElement y M.toOneSorted) :
    STRUCT_0.isElement (ALGSTR_0.mul M x y) M.toOneSorted :=
  ALGSTR_0.mul_isElement M hx hy

private theorem one_eq_num1 : (FUNCT_3.one : TarskiSet.{u}) = CARD_1.num1 := by
  apply TARSKI.extensionality; intro x
  change x ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ x ∈ ((∅ : TarskiSet.{u}) ∪ TARSKI.singleton ∅)
  rw [XBOOLE_0.def3]
  exact ⟨Or.inr, fun h => h.elim (fun h0 => False.elim ((XBOOLE_0.empty_iff x).mp h0)) id⟩

private theorem nat_zero : ORDINAL1.isNatural (∅ : TarskiSet.{u}) := ORDINAL1.empty_isNatural

private theorem nat_one : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_num1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem nat_two : ORDINAL1.isNatural (CARD_1.num2 : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural)

private theorem nat_three : ORDINAL1.isNatural (CARD_1.num3 : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural nat_two

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  XREAL_0.natural_isReal nat_zero

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.natural_isReal nat_one

private theorem real_isComplex {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.isComplex a :=
  XREAL_0.real_isComplex ha

private theorem int_isReal {i : TarskiSet.{u}} (hi : INT_1.isInteger i) :
    XREAL_0.isReal i := by
  rcases INT_1.th2 hi with ⟨k, hk, h | h⟩
  · rw [h]; exact XREAL_0.natural_isReal ((ORDINAL1.def12 k).mpr hk)
  · rw [h]; exact XREAL_0.neg_isReal (XREAL_0.natural_isReal ((ORDINAL1.def12 k).mpr hk))

private theorem add_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    a +ᶜ (∅ : TarskiSet.{u}) = a := by
  have h1 := XCMPLX_1.th26 ha (XCMPLX_0.neg_isComplex ha)
  rw [XCMPLX_0.def6 ha, XCMPLX_0.def8, XCMPLX_0.neg_involutive ha] at h1
  rw [XCMPLX_0.add_comm ha (real_isComplex zero_isReal)]
  exact h1.symm

private theorem zero_add_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    (∅ : TarskiSet.{u}) +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (real_isComplex zero_isReal) ha]
  exact add_zero_c ha

private theorem mul_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    a *ᶜ (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  rw [XCMPLX_0.mul_real ha zero_isReal]
  exact ARYTM_0.th12 ha zero_isReal rfl

private theorem mul_one_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    a *ᶜ FUNCT_3.one = a := by
  rw [XCMPLX_0.mul_real ha one_isReal]
  exact ARYTM_0.th19 ha one_isReal rfl

private theorem succ_eq_add_one_nat {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ORDINAL1.succ n = n +ᶜ FUNCT_3.one := by
  have hnw : n ∈ ORDINAL1.omega := (ORDINAL1.def12 n).mp hn
  have h1w : (FUNCT_3.one : TarskiSet.{u}) ∈ ORDINAL1.omega := (ORDINAL1.def12 FUNCT_3.one).mp nat_one
  have hnP : n ∈ ARYTM_2.REALplus := ARYTM_2.th2 n hnw
  have h1P : (FUNCT_3.one : TarskiSet.{u}) ∈ ARYTM_2.REALplus := ARYTM_2.th20.{u, u}.2
  rw [XCMPLX_0.add_real (XREAL_0.natural_isReal hn) one_isReal,
      ARYTM_0.add_pos_pos hnP h1P,
      ARYTM_2.lm47 (ARYTM_2.lm5 n hnw) (ARYTM_2.lm5 FUNCT_3.one h1w),
      ← ARYTM_2.lm45 hnw h1w, NUMBERS.lm2,
      ORDINAL2.th28 (ORDINAL1.natural_isOrdinal hn) (ORDINAL1.natural_isOrdinal ORDINAL1.empty_isNatural),
      ORDINAL2.th27 (ORDINAL1.natural_isOrdinal hn)]

private theorem one_add_one :
    (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one = CARD_1.num2 := by
  have h := succ_eq_add_one_nat nat_one
  have h2 : ORDINAL1.succ (FUNCT_3.one : TarskiSet.{u}) = CARD_1.num2 := by
    rw [one_eq_num1]; rfl
  exact h.symm.trans h2

private theorem two_add_one :
    (CARD_1.num2 : TarskiSet.{u}) +ᶜ FUNCT_3.one = CARD_1.num3 :=
  (succ_eq_add_one_nat nat_two).symm

private theorem neg_zero_c : (-ᶜ (∅ : TarskiSet.{u})) = (∅ : TarskiSet.{u}) :=
  (XCMPLX_0.neg_uniq (real_isComplex zero_isReal) (real_isComplex zero_isReal)
    (add_zero_c (real_isComplex zero_isReal))).symm

private theorem one_ne_zero : (FUNCT_3.one : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
  rw [one_eq_num1]; intro h
  have hm : (∅ : TarskiSet.{u}) ∈ CARD_1.num1 := ORDINAL1.th6 ∅
  rw [h] at hm
  exact (XBOOLE_0.empty_iff _).mp hm

-- ============================================================================
-- Definitions: unital, Group-like, associative, Group (Def1 - Def3 & Th1 - Th3)
-- ============================================================================

/-- Mizar `GROUP_1:def 1` (`unital`). -/
def isUnital (M : ALGSTR_0.MultMagma.{u}) : Prop :=
  ∃ e : TarskiSet.{u}, STRUCT_0.isElement e M.toOneSorted ∧
    ∀ h : TarskiSet.{u}, STRUCT_0.isElement h M.toOneSorted →
      ALGSTR_0.mul M h e = h ∧ ALGSTR_0.mul M e h = h

/-- Mizar `GROUP_1:def 2` (`Group-like`). -/
def isGroupLike (M : ALGSTR_0.MultMagma.{u}) : Prop :=
  ∃ e : TarskiSet.{u}, STRUCT_0.isElement e M.toOneSorted ∧
    ∀ h : TarskiSet.{u}, STRUCT_0.isElement h M.toOneSorted →
      ALGSTR_0.mul M h e = h ∧ ALGSTR_0.mul M e h = h ∧
      ∃ g : TarskiSet.{u}, STRUCT_0.isElement g M.toOneSorted ∧
        ALGSTR_0.mul M h g = e ∧ ALGSTR_0.mul M g h = e

/-- Mizar `GROUP_1:def 3` (`associative`). -/
def isAssociative (M : ALGSTR_0.MultMagma.{u}) : Prop :=
  ∀ x y z : TarskiSet.{u},
    STRUCT_0.isElement x M.toOneSorted →
    STRUCT_0.isElement y M.toOneSorted →
    STRUCT_0.isElement z M.toOneSorted →
    ALGSTR_0.mul M (ALGSTR_0.mul M x y) z = ALGSTR_0.mul M x (ALGSTR_0.mul M y z)

/-- Mizar `GROUP_1:mode 1` (`Group`). -/
def isGroup (M : ALGSTR_0.MultMagma.{u}) : Prop :=
  M.carrier ≠ (∅ : TarskiSet.{u}) ∧ isGroupLike M ∧ isAssociative M

theorem isGroupLike_isUnital {M : ALGSTR_0.MultMagma.{u}} (h : isGroupLike M) : isUnital M := by
  rcases h with ⟨e, he, hspec⟩
  exact ⟨e, he, fun x hx => ⟨(hspec x hx).1, (hspec x hx).2.1⟩⟩

/-- Mizar `GROUP_1:1`: characterization of a Group directly from axioms. -/
theorem th1 {S : ALGSTR_0.MultMagma.{u}} (hne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : isAssociative S)
    (hgl : ∃ t : TarskiSet.{u}, STRUCT_0.isElement t S.toOneSorted ∧
      ∀ s1 : TarskiSet.{u}, STRUCT_0.isElement s1 S.toOneSorted →
        ALGSTR_0.mul S s1 t = s1 ∧ ALGSTR_0.mul S t s1 = s1 ∧
        ∃ s2 : TarskiSet.{u}, STRUCT_0.isElement s2 S.toOneSorted ∧
          ALGSTR_0.mul S s1 s2 = t ∧ ALGSTR_0.mul S s2 s1 = t) :
    isGroup S :=
  ⟨hne, hgl, hass⟩

/-- Mizar `GROUP_1:2`: associative magma with left and right divisibility is a Group. -/
theorem th2 {S : ALGSTR_0.MultMagma.{u}} (hne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : isAssociative S)
    (hdiv : ∀ r s : TarskiSet.{u},
      STRUCT_0.isElement r S.toOneSorted → STRUCT_0.isElement s S.toOneSorted →
      (∃ t, STRUCT_0.isElement t S.toOneSorted ∧ ALGSTR_0.mul S r t = s) ∧
      (∃ t, STRUCT_0.isElement t S.toOneSorted ∧ ALGSTR_0.mul S t r = s)) :
    isAssociative S ∧ isGroupLike S := by
  refine ⟨hass, ?_⟩
  have hex : ∃ a : TarskiSet.{u}, a ∈ S.carrier := by
    apply Classical.byContradiction; intro h
    apply hne; apply TARSKI.extensionality; intro x
    exact ⟨fun hx => False.elim (h ⟨x, hx⟩), fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩
  rcases hex with ⟨a, ha⟩
  have hae : STRUCT_0.isElement a S.toOneSorted := mem_elem ha
  rcases (hdiv a a hae hae).1 with ⟨e, he, hae_eq⟩
  have hright : ∀ x, STRUCT_0.isElement x S.toOneSorted → ALGSTR_0.mul S x e = x := by
    intro x hx
    rcases (hdiv a x hae hx).2 with ⟨b, hb, hba⟩
    rw [← hba, hass b a e hb hae he, hae_eq]
  rcases (hdiv a a hae hae).2 with ⟨e', he', he'a⟩
  have hleft : ∀ x, STRUCT_0.isElement x S.toOneSorted → ALGSTR_0.mul S e' x = x := by
    intro x hx
    rcases (hdiv a x hae hx).1 with ⟨b, hb, hab⟩
    rw [← hab, ← hass e' a b he' hae hb, he'a]
  have hee' : e' = e := (hright e' he').symm.trans (hleft e he)
  subst hee'
  refine ⟨e', he', fun h hh => ⟨hright h hh, hleft h hh, ?_⟩⟩
  rcases (hdiv h e' hh he').1 with ⟨g, hg, hhg⟩
  rcases (hdiv h e' hh he').2 with ⟨g', hg', hg'h⟩
  have hgg' : g' = g := by
    calc
      g' = ALGSTR_0.mul S g' e' := (hright g' hg').symm
      _ = ALGSTR_0.mul S g' (ALGSTR_0.mul S h g) := by rw [hhg]
      _ = ALGSTR_0.mul S (ALGSTR_0.mul S g' h) g := (hass g' h g hg' hh hg).symm
      _ = ALGSTR_0.mul S e' g := by rw [hg'h]
      _ = g := hleft g hg
  exact ⟨g, hg, hhg, hgg' ▸ hg'h⟩

/-- The additive group on `REAL`: `multMagma (# REAL, addreal #)`. -/
noncomputable def realAddGroup : ALGSTR_0.MultMagma.{u} :=
  { carrier := NUMBERS.REAL
    multF := BINOP_2.addreal
    multF_binOp := BINOP_2.addreal_isBinOp }

/-- Mizar `GROUP_1:3`: `multMagma (# REAL, addreal #)` is associative and Group-like. -/
theorem th3 : isAssociative (realAddGroup.{u}) ∧ isGroupLike (realAddGroup.{u}) := by
  have hRne : (NUMBERS.REAL : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
    intro h
    have h0R : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := zero_isReal
    rw [h] at h0R
    exact (XBOOLE_0.empty_iff _).mp h0R
  have hmul : ∀ x y, STRUCT_0.isElement x realAddGroup.toOneSorted →
      STRUCT_0.isElement y realAddGroup.toOneSorted →
      ALGSTR_0.mul realAddGroup x y = x +ᶜ y := by
    intro x y hx hy
    exact (Classical.choose_spec BINOP_2.addreal_ex).2 x y (elem_mem hRne hx) (elem_mem hRne hy)
  refine ⟨?_, ?_⟩
  · intro x y z hx hy hz
    have hxr : XREAL_0.isReal x := elem_mem hRne hx
    have hyr : XREAL_0.isReal y := elem_mem hRne hy
    have hzr : XREAL_0.isReal z := elem_mem hRne hz
    rw [hmul x y hx hy, hmul _ z (mem_elem (XREAL_0.add_isReal hxr hyr)) hz,
        hmul y z hy hz, hmul x _ hx (mem_elem (XREAL_0.add_isReal hyr hzr))]
    exact (XCMPLX_1.th1 (real_isComplex hxr) (real_isComplex hyr) (real_isComplex hzr)).symm
  · refine ⟨(∅ : TarskiSet.{u}), mem_elem zero_isReal, fun h hh => ?_⟩
    have hr : XREAL_0.isReal h := elem_mem hRne hh
    have h0e : STRUCT_0.isElement (∅ : TarskiSet.{u}) realAddGroup.toOneSorted := mem_elem zero_isReal
    refine ⟨?_, ?_, -ᶜ h, mem_elem (XREAL_0.neg_isReal hr), ?_, ?_⟩
    · rw [hmul h ∅ hh h0e]; exact add_zero_c (real_isComplex hr)
    · rw [hmul ∅ h h0e hh]; exact zero_add_c (real_isComplex hr)
    · rw [hmul h (-ᶜ h) hh (mem_elem (XREAL_0.neg_isReal hr))]
      exact XCMPLX_0.def6 (real_isComplex hr)
    · rw [hmul (-ᶜ h) h (mem_elem (XREAL_0.neg_isReal hr)) hh,
          XCMPLX_0.add_comm (real_isComplex (XREAL_0.neg_isReal hr)) (real_isComplex hr)]
      exact XCMPLX_0.def6 (real_isComplex hr)

-- ============================================================================
-- Unity & Inverse (Def4, Def5 & Th4 - Th20)
-- ============================================================================

/-- Mizar `GROUP_1:def 4`: the identity element `1_G`. -/
noncomputable def oneG (G : ALGSTR_0.MultMagma.{u}) : TarskiSet.{u} := by
  classical
  exact if h : isUnital G then Classical.choose h else SUBSET_1.choose G.carrier

theorem oneG_isElement (G : ALGSTR_0.MultMagma.{u}) :
    STRUCT_0.isElement (oneG G) G.toOneSorted := by
  classical
  unfold oneG
  split
  · next h => exact (Classical.choose_spec h).1
  · exact SUBSET_1.choose_isElement G.carrier

theorem oneG_spec {G : ALGSTR_0.MultMagma.{u}} (hu : isUnital G)
    {h : TarskiSet.{u}} (hh : STRUCT_0.isElement h G.toOneSorted) :
    ALGSTR_0.mul G h (oneG G) = h ∧ ALGSTR_0.mul G (oneG G) h = h := by
  classical
  unfold oneG; rw [dite_eq_left hu]
  exact (Classical.choose_spec hu).2 h hh

/-- Mizar `GROUP_1:4`: uniqueness of `1_G`. -/
theorem th4 {G : ALGSTR_0.MultMagma.{u}} (hu : isUnital G)
    {e : TarskiSet.{u}} (he : STRUCT_0.isElement e G.toOneSorted)
    (hspec : ∀ h : TarskiSet.{u}, STRUCT_0.isElement h G.toOneSorted →
      ALGSTR_0.mul G h e = h ∧ ALGSTR_0.mul G e h = h) :
    e = oneG G :=
  ((oneG_spec hu he).1).symm.trans (hspec (oneG G) (oneG_isElement G)).2

private theorem inv_exists {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h : TarskiSet.{u}} (hh : STRUCT_0.isElement h G.toOneSorted) :
    ∃ g : TarskiSet.{u}, STRUCT_0.isElement g G.toOneSorted ∧
      ALGSTR_0.mul G h g = oneG G ∧ ALGSTR_0.mul G g h = oneG G := by
  rcases hG.2.1 with ⟨e, he, hspec⟩
  have heq : e = oneG G := th4 (isGroupLike_isUnital hG.2.1) he (fun x hx => ⟨(hspec x hx).1, (hspec x hx).2.1⟩)
  rcases (hspec h hh).2.2 with ⟨g, hg, h1, h2⟩
  exact ⟨g, hg, heq ▸ h1, heq ▸ h2⟩

/-- Mizar `GROUP_1:def 5`: group inverse `h"`. -/
noncomputable def invG (G : ALGSTR_0.MultMagma.{u}) (h : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if hP : ∃ g : TarskiSet.{u}, STRUCT_0.isElement g G.toOneSorted ∧
      ALGSTR_0.mul G h g = oneG G ∧ ALGSTR_0.mul G g h = oneG G then
    Classical.choose hP
  else
    oneG G

theorem invG_isElement (G : ALGSTR_0.MultMagma.{u}) (h : TarskiSet.{u}) :
    STRUCT_0.isElement (invG G h) G.toOneSorted := by
  classical
  unfold invG
  split
  · next hP => exact (Classical.choose_spec hP).1
  · exact oneG_isElement G

theorem invG_spec {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h : TarskiSet.{u}} (hh : STRUCT_0.isElement h G.toOneSorted) :
    ALGSTR_0.mul G h (invG G h) = oneG G ∧ ALGSTR_0.mul G (invG G h) h = oneG G := by
  classical
  have hP := inv_exists hG hh
  unfold invG; rw [dite_eq_left hP]
  exact (Classical.choose_spec hP).2

/-- Mizar `GROUP_1:5`: uniqueness of `h"`. -/
theorem th5 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h g : TarskiSet.{u}}
    (hh : STRUCT_0.isElement h G.toOneSorted)
    (hg : STRUCT_0.isElement g G.toOneSorted)
    (h1 : ALGSTR_0.mul G h g = oneG G) (_h2 : ALGSTR_0.mul G g h = oneG G) :
    g = invG G h := by
  have hu := isGroupLike_isUnital hG.2.1
  calc
    g = ALGSTR_0.mul G (oneG G) g := (oneG_spec hu hg).2.symm
    _ = ALGSTR_0.mul G (ALGSTR_0.mul G (invG G h) h) g := by rw [(invG_spec hG hh).2]
    _ = ALGSTR_0.mul G (invG G h) (ALGSTR_0.mul G h g) := hG.2.2 _ _ _ (invG_isElement G h) hh hg
    _ = ALGSTR_0.mul G (invG G h) (oneG G) := by rw [h1]
    _ = invG G h := (oneG_spec hu (invG_isElement G h)).1

/-- Mizar `GROUP_1:6`: left and right cancellation. -/
theorem th6 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h g f : TarskiSet.{u}}
    (hh : STRUCT_0.isElement h G.toOneSorted)
    (hg : STRUCT_0.isElement g G.toOneSorted)
    (hf : STRUCT_0.isElement f G.toOneSorted)
    (heq : ALGSTR_0.mul G h g = ALGSTR_0.mul G h f ∨ ALGSTR_0.mul G g h = ALGSTR_0.mul G f h) :
    g = f := by
  have hu := isGroupLike_isUnital hG.2.1
  rcases heq with hl | hr
  · calc
      g = ALGSTR_0.mul G (oneG G) g := (oneG_spec hu hg).2.symm
      _ = ALGSTR_0.mul G (ALGSTR_0.mul G (invG G h) h) g := by rw [(invG_spec hG hh).2]
      _ = ALGSTR_0.mul G (invG G h) (ALGSTR_0.mul G h g) := hG.2.2 _ _ _ (invG_isElement G h) hh hg
      _ = ALGSTR_0.mul G (invG G h) (ALGSTR_0.mul G h f) := by rw [hl]
      _ = ALGSTR_0.mul G (ALGSTR_0.mul G (invG G h) h) f := (hG.2.2 _ _ _ (invG_isElement G h) hh hf).symm
      _ = ALGSTR_0.mul G (oneG G) f := by rw [(invG_spec hG hh).2]
      _ = f := (oneG_spec hu hf).2
  · calc
      g = ALGSTR_0.mul G g (oneG G) := (oneG_spec hu hg).1.symm
      _ = ALGSTR_0.mul G g (ALGSTR_0.mul G h (invG G h)) := by rw [(invG_spec hG hh).1]
      _ = ALGSTR_0.mul G (ALGSTR_0.mul G g h) (invG G h) := (hG.2.2 _ _ _ hg hh (invG_isElement G h)).symm
      _ = ALGSTR_0.mul G (ALGSTR_0.mul G f h) (invG G h) := by rw [hr]
      _ = ALGSTR_0.mul G f (ALGSTR_0.mul G h (invG G h)) := hG.2.2 _ _ _ hf hh (invG_isElement G h)
      _ = ALGSTR_0.mul G f (oneG G) := by rw [(invG_spec hG hh).1]
      _ = f := (oneG_spec hu hf).1

/-- Mizar `GROUP_1:7`: `h * g = h ∨ g * h = h → g = 1_G`. -/
theorem th7 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h g : TarskiSet.{u}}
    (hh : STRUCT_0.isElement h G.toOneSorted) (hg : STRUCT_0.isElement g G.toOneSorted)
    (heq : ALGSTR_0.mul G h g = h ∨ ALGSTR_0.mul G g h = h) :
    g = oneG G := by
  have hu := isGroupLike_isUnital hG.2.1
  rcases heq with hl | hr
  · exact th6 hG hh hg (oneG_isElement G) (Or.inl (hl.trans (oneG_spec hu hh).1.symm))
  · exact th6 hG hh hg (oneG_isElement G) (Or.inr (hr.trans (oneG_spec hu hh).2.symm))

/-- Mizar `GROUP_1:8`: `(1_G)" = 1_G`. -/
theorem th8 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G) :
    invG G (oneG G) = oneG G := by
  have hu := isGroupLike_isUnital hG.2.1
  have h1 := oneG_spec hu (oneG_isElement G)
  exact (th5 hG (oneG_isElement G) (oneG_isElement G) h1.1 h1.2).symm

/-- Involution of inverse: `(h")" = h`. -/
theorem invG_involutive {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h : TarskiSet.{u}} (hh : STRUCT_0.isElement h G.toOneSorted) :
    invG G (invG G h) = h :=
  (th5 hG (invG_isElement G h) hh (invG_spec hG hh).2 (invG_spec hG hh).1).symm

/-- Mizar `GROUP_1:9`: `h" = g" → h = g`. -/
theorem th9 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h g : TarskiSet.{u}}
    (hh : STRUCT_0.isElement h G.toOneSorted) (hg : STRUCT_0.isElement g G.toOneSorted)
    (heq : invG G h = invG G g) : h = g := by
  rw [← invG_involutive hG hh, ← invG_involutive hG hg, heq]

/-- Mizar `GROUP_1:10`: `h" = 1_G → h = 1_G`. -/
theorem th10 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h : TarskiSet.{u}} (hh : STRUCT_0.isElement h G.toOneSorted)
    (heq : invG G h = oneG G) : h = oneG G :=
  th9 hG hh (oneG_isElement G) (heq.trans (th8 hG).symm)

/-- Mizar `GROUP_1:11`: `h * g = 1_G → h = g" ∧ g = h"`. -/
theorem th11 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h g : TarskiSet.{u}}
    (hh : STRUCT_0.isElement h G.toOneSorted) (hg : STRUCT_0.isElement g G.toOneSorted)
    (heq : ALGSTR_0.mul G h g = oneG G) :
    h = invG G g ∧ g = invG G h := by
  have hu := isGroupLike_isUnital hG.2.1
  have hgEq : g = invG G h := by
    calc
      g = ALGSTR_0.mul G (oneG G) g := (oneG_spec hu hg).2.symm
      _ = ALGSTR_0.mul G (ALGSTR_0.mul G (invG G h) h) g := by rw [(invG_spec hG hh).2]
      _ = ALGSTR_0.mul G (invG G h) (ALGSTR_0.mul G h g) := hG.2.2 _ _ _ (invG_isElement G h) hh hg
      _ = ALGSTR_0.mul G (invG G h) (oneG G) := by rw [heq]
      _ = invG G h := (oneG_spec hu (invG_isElement G h)).1
  exact ⟨hgEq ▸ (invG_involutive hG hh).symm, hgEq⟩

/-- Mizar `GROUP_1:12`: `h * f = g ↔ f = h" * g`. -/
theorem th12 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h f g : TarskiSet.{u}}
    (hh : STRUCT_0.isElement h G.toOneSorted)
    (hf : STRUCT_0.isElement f G.toOneSorted)
    (hg : STRUCT_0.isElement g G.toOneSorted) :
    ALGSTR_0.mul G h f = g ↔ f = ALGSTR_0.mul G (invG G h) g := by
  have hu := isGroupLike_isUnital hG.2.1
  constructor
  · intro heq
    rw [← heq, ← hG.2.2 _ _ _ (invG_isElement G h) hh hf, (invG_spec hG hh).2, (oneG_spec hu hf).2]
  · intro heq
    rw [heq, ← hG.2.2 _ _ _ hh (invG_isElement G h) hg, (invG_spec hG hh).1, (oneG_spec hu hg).2]

/-- Mizar `GROUP_1:13`: `f * h = g ↔ f = g * h"`. -/
theorem th13 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h f g : TarskiSet.{u}}
    (hh : STRUCT_0.isElement h G.toOneSorted)
    (hf : STRUCT_0.isElement f G.toOneSorted)
    (hg : STRUCT_0.isElement g G.toOneSorted) :
    ALGSTR_0.mul G f h = g ↔ f = ALGSTR_0.mul G g (invG G h) := by
  have hu := isGroupLike_isUnital hG.2.1
  constructor
  · intro heq
    rw [← heq, hG.2.2 _ _ _ hf hh (invG_isElement G h), (invG_spec hG hh).1, (oneG_spec hu hf).1]
  · intro heq
    rw [heq, hG.2.2 _ _ _ hg (invG_isElement G h) hh, (invG_spec hG hh).2, (oneG_spec hu hg).1]

/-- Mizar `GROUP_1:14`: `∃ f, g * f = h`. -/
theorem th14 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {g h : TarskiSet.{u}}
    (hg : STRUCT_0.isElement g G.toOneSorted) (hh : STRUCT_0.isElement h G.toOneSorted) :
    ∃ f : TarskiSet.{u}, STRUCT_0.isElement f G.toOneSorted ∧ ALGSTR_0.mul G g f = h :=
  ⟨ALGSTR_0.mul G (invG G g) h, mul_isElem (invG_isElement G g) hh,
    (th12 hG hg (mul_isElem (invG_isElement G g) hh) hh).mpr rfl⟩

/-- Mizar `GROUP_1:15`: `∃ f, f * g = h`. -/
theorem th15 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {g h : TarskiSet.{u}}
    (hg : STRUCT_0.isElement g G.toOneSorted) (hh : STRUCT_0.isElement h G.toOneSorted) :
    ∃ f : TarskiSet.{u}, STRUCT_0.isElement f G.toOneSorted ∧ ALGSTR_0.mul G f g = h :=
  ⟨ALGSTR_0.mul G h (invG G g), mul_isElem hh (invG_isElement G g),
    (th13 hG hg (mul_isElem hh (invG_isElement G g)) hh).mpr rfl⟩

/-- Mizar `GROUP_1:16`: `(h * g)" = g" * h"`. -/
theorem th16 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h g : TarskiSet.{u}}
    (hh : STRUCT_0.isElement h G.toOneSorted) (hg : STRUCT_0.isElement g G.toOneSorted) :
    invG G (ALGSTR_0.mul G h g) = ALGSTR_0.mul G (invG G g) (invG G h) := by
  have hu := isGroupLike_isUnital hG.2.1
  have hmul1 : ALGSTR_0.mul G (ALGSTR_0.mul G h g) (ALGSTR_0.mul G (invG G g) (invG G h)) = oneG G := by
    rw [hG.2.2 _ _ _ hh hg (mul_isElem (invG_isElement G g) (invG_isElement G h)),
        ← hG.2.2 _ _ _ hg (invG_isElement G g) (invG_isElement G h),
        (invG_spec hG hg).1, (oneG_spec hu (invG_isElement G h)).2, (invG_spec hG hh).1]
  exact (th11 hG (mul_isElem hh hg) (mul_isElem (invG_isElement G g) (invG_isElement G h)) hmul1).2.symm

/-- Mizar `GROUP_1:17`: `g * h = h * g ↔ (g * h)" = g" * h"`. -/
theorem th17 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {g h : TarskiSet.{u}}
    (hg : STRUCT_0.isElement g G.toOneSorted) (hh : STRUCT_0.isElement h G.toOneSorted) :
    ALGSTR_0.mul G g h = ALGSTR_0.mul G h g ↔
      invG G (ALGSTR_0.mul G g h) = ALGSTR_0.mul G (invG G g) (invG G h) := by
  constructor
  · intro hcomm; rw [hcomm, th16 hG hh hg]
  · intro hinv
    apply th9 hG (mul_isElem hg hh) (mul_isElem hh hg)
    rw [hinv, th16 hG hh hg]

/-- Mizar `GROUP_1:18`: `g * h = h * g ↔ g" * h" = h" * g"`. -/
theorem th18 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {g h : TarskiSet.{u}}
    (hg : STRUCT_0.isElement g G.toOneSorted) (hh : STRUCT_0.isElement h G.toOneSorted) :
    ALGSTR_0.mul G g h = ALGSTR_0.mul G h g ↔
      ALGSTR_0.mul G (invG G g) (invG G h) = ALGSTR_0.mul G (invG G h) (invG G g) := by
  rw [th17 hG hg hh, th16 hG hg hh]
  exact ⟨Eq.symm, Eq.symm⟩

/-- Mizar `GROUP_1:19`: `g * h = h * g ↔ g * h" = h" * g`. -/
theorem th19 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {g h : TarskiSet.{u}}
    (hg : STRUCT_0.isElement g G.toOneSorted) (hh : STRUCT_0.isElement h G.toOneSorted) :
    ALGSTR_0.mul G g h = ALGSTR_0.mul G h g ↔
      ALGSTR_0.mul G g (invG G h) = ALGSTR_0.mul G (invG G h) g := by
  have hu := isGroupLike_isUnital hG.2.1
  constructor
  · intro hcomm
    have h1 := congrArg (fun x => ALGSTR_0.mul G (invG G h) (ALGSTR_0.mul G x (invG G h))) hcomm
    rw [hG.2.2 _ _ _ hg hh (invG_isElement G h), (invG_spec hG hh).1, (oneG_spec hu hg).1,
        ← hG.2.2 _ _ _ (invG_isElement G h) (mul_isElem hh hg) (invG_isElement G h),
        ← hG.2.2 _ _ _ (invG_isElement G h) hh hg, (invG_spec hG hh).2, (oneG_spec hu hg).2] at h1
    exact h1.symm
  · intro hcomm
    have h1 := congrArg (fun x => ALGSTR_0.mul G h (ALGSTR_0.mul G x h)) hcomm
    rw [hG.2.2 _ _ _ hg (invG_isElement G h) hh, (invG_spec hG hh).2, (oneG_spec hu hg).1,
        ← hG.2.2 _ _ _ hh (mul_isElem (invG_isElement G h) hg) hh,
        ← hG.2.2 _ _ _ hh (invG_isElement G h) hg, (invG_spec hG hh).1, (oneG_spec hu hg).2] at h1
    exact h1.symm

-- ============================================================================
-- Inverse operator & unity wrt multF (Def6 & Th20 - Th23)
-- ============================================================================

theorem inverseOp_ex (G : ALGSTR_0.MultMagma.{u}) :
    ∃ f : TarskiSet.{u}, FUNCT_1.isFunction f ∧ RELAT_1.dom f = G.carrier ∧
      ∀ x : TarskiSet.{u}, x ∈ G.carrier → FUNCT_1.apply f x = invG G x :=
  FUNCT_1.sch_Lambda G.carrier (invG G)

/-- Mizar `GROUP_1:def 6`: `inverse_op(G)`. -/
noncomputable def inverseOp (G : ALGSTR_0.MultMagma.{u}) : TarskiSet.{u} :=
  Classical.choose (inverseOp_ex G)

theorem inverseOp_isUnOp {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u})) :
    BINOP_1.isUnOp (inverseOp G) G.carrier := by
  have hspec := Classical.choose_spec (inverseOp_ex G)
  refine FUNCT_2.functionOf_of hspec.1 hspec.2.1 (fun y hy => ?_)
  rcases (FUNCT_1.def3 hspec.1.2).mp hy with ⟨x, hx, rfl⟩
  rw [hspec.2.1] at hx
  rw [hspec.2.2 x hx]
  exact elem_mem hne (invG_isElement G x)

theorem inverseOp_apply {G : ALGSTR_0.MultMagma.{u}} {h : TarskiSet.{u}} (hh : h ∈ G.carrier) :
    FUNCT_1.apply (inverseOp G) h = invG G h :=
  (Classical.choose_spec (inverseOp_ex G)).2.2 h hh

/-- Mizar `GROUP_1:20`: `1_G is_a_unity_wrt the multF of G`. -/
theorem th20 {G : ALGSTR_0.MultMagma.{u}} (_hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (hu : isUnital G) :
    BINOP_1.is_a_unity_wrt (oneG G) G.multF G.carrier :=
  ⟨fun _h hh => (oneG_spec hu hh).2,
   fun _h hh => (oneG_spec hu hh).1⟩

/-- Mizar `GROUP_1:21`: `the_unity_wrt (the multF of G) = 1_G`. -/
theorem th21 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (hu : isUnital G) :
    SETWISEO.unity G.multF G.carrier = oneG G := by
  have hhu : SETWISEO.isHavingAUnity G.multF G.carrier :=
    ⟨oneG G, oneG_isElement G, th20 hne hu⟩
  exact th4 hu (SETWISEO.unity_isElement hhu)
    (fun x hx => ⟨(SETWISEO.unity_spec hhu).2 x hx, (SETWISEO.unity_spec hhu).1 x hx⟩)

/-- Mizar `GROUP_1:22`: `inverse_op(G) is_an_inverseOp_wrt the multF of G`. -/
theorem th22 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G) :
    FINSEQOP.isInverseOpWrt G.carrier (inverseOp G) G.multF := by
  intro d hd
  rw [inverseOp_apply hd, th21 hG.1 (isGroupLike_isUnital hG.2.1)]
  exact invG_spec hG (mem_elem hd)

/-- Mizar `GROUP_1:23`: `the_inverseOp_wrt (the multF of G) = inverse_op(G)`. -/
theorem th23 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G) :
    FINSEQOP.theInverseOpWrt G.carrier G.multF = inverseOp G := by
  have hinv : FINSEQOP.isHavingAnInverseOp G.carrier G.multF :=
    ⟨inverseOp G, inverseOp_isUnOp hG.1, th22 hG⟩
  have hhu : SETWISEO.isHavingAUnity G.multF G.carrier :=
    ⟨oneG G, oneG_isElement G, th20 hG.1 (isGroupLike_isUnital hG.2.1)⟩
  have hass : BINOP_1.isAssociative G.multF G.carrier :=
    fun a b c ha hb hc => (hG.2.2 a b c ha hb hc).symm
  exact ((FINSEQOP.def3 hG.1 G.multF_binOp hhu hass hinv (inverseOp_isUnOp hG.1)).mpr (th22 hG)).symm

-- ============================================================================
-- Powers (Def7, Def8, Def9 & Th24 - Th40)
-- ============================================================================

theorem power_elem_ex {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {h : TarskiSet.{u}} (hh : h ∈ G.carrier) :
    ∃ f : TarskiSet.{u}, FUNCT_2.isFunctionOf f ORDINAL1.omega G.carrier ∧
      FUNCT_1.apply f (∅ : TarskiSet.{u}) = oneG G ∧
      ∀ n : TarskiSet.{u}, ORDINAL1.isNatural n →
        FUNCT_1.apply f (n +ᶜ FUNCT_3.one) = ALGSTR_0.mul G (FUNCT_1.apply f n) h :=
  NAT_1.sch_LambdaRecExD hne (elem_mem hne (oneG_isElement G))
    (fun _ x => ALGSTR_0.mul G x h)
    (fun _ _x _ hx => elem_mem hne (mul_isElem (mem_elem hx) (mem_elem hh)))

noncomputable def powerElem (G : ALGSTR_0.MultMagma.{u}) (h n : TarskiSet.{u}) :
    TarskiSet.{u} := by
  classical
  exact if hP : G.carrier ≠ (∅ : TarskiSet.{u}) ∧ h ∈ G.carrier then
    FUNCT_1.apply (Classical.choose (power_elem_ex hP.1 hP.2)) n
  else
    oneG G

private theorem powerElem_zero {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {h : TarskiSet.{u}} (hh : h ∈ G.carrier) :
    powerElem G h (∅ : TarskiSet.{u}) = oneG G := by
  classical
  unfold powerElem; rw [dite_eq_left ⟨hne, hh⟩]
  exact (Classical.choose_spec (power_elem_ex hne hh)).2.1

private theorem powerElem_succ {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {h n : TarskiSet.{u}} (hh : h ∈ G.carrier) (hn : ORDINAL1.isNatural n) :
    powerElem G h (n +ᶜ FUNCT_3.one) = ALGSTR_0.mul G (powerElem G h n) h := by
  classical
  unfold powerElem; rw [dite_eq_left ⟨hne, hh⟩, dite_eq_left ⟨hne, hh⟩]
  exact (Classical.choose_spec (power_elem_ex hne hh)).2.2 n hn

private theorem powerElem_mem {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {h n : TarskiSet.{u}} (hh : h ∈ G.carrier) (hn : ORDINAL1.isNatural n) :
    powerElem G h n ∈ G.carrier := by
  classical
  unfold powerElem; rw [dite_eq_left ⟨hne, hh⟩]
  exact FUNCT_2.th5 (Classical.choose_spec (power_elem_ex hne hh)).1 hne ((ORDINAL1.def12 n).mp hn)

theorem power_ex (G : ALGSTR_0.MultMagma.{u}) :
    ∃ f : TarskiSet.{u}, FUNCT_1.isFunction f ∧
      RELAT_1.dom f = ZFMISC_1.product G.carrier ORDINAL1.omega ∧
      ∀ p : TarskiSet.{u}, p ∈ ZFMISC_1.product G.carrier ORDINAL1.omega →
        FUNCT_1.apply f p = powerElem G (XTUPLE_0.fst p) (XTUPLE_0.snd p) :=
  FUNCT_1.sch_Lambda (ZFMISC_1.product G.carrier ORDINAL1.omega)
    (fun p => powerElem G (XTUPLE_0.fst p) (XTUPLE_0.snd p))

/-- Mizar `GROUP_1:def 7`: `power G : [:carrier G, NAT:] → carrier G`. -/
noncomputable def power (G : ALGSTR_0.MultMagma.{u}) : TarskiSet.{u} :=
  Classical.choose (power_ex G)

theorem power_isFunctionOf {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (power G) (ZFMISC_1.product G.carrier ORDINAL1.omega) G.carrier := by
  have hspec := Classical.choose_spec (power_ex G)
  refine FUNCT_2.functionOf_of hspec.1 hspec.2.1 (fun y hy => ?_)
  rcases (FUNCT_1.def3 hspec.1.2).mp hy with ⟨p, hp, rfl⟩
  rw [hspec.2.1] at hp
  rw [hspec.2.2 p hp]
  rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨h, n, hh, hn, rfl⟩
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact powerElem_mem hne hh ((ORDINAL1.def12 n).mpr hn)

theorem power_apply {G : ALGSTR_0.MultMagma.{u}} {h n : TarskiSet.{u}}
    (hh : h ∈ G.carrier) (hn : ORDINAL1.isNatural n) :
    BINOP_1.apply2 (power G) h n = powerElem G h n := by
  have hspec := Classical.choose_spec (power_ex G)
  have hp : TARSKI.pair h n ∈ ZFMISC_1.product G.carrier ORDINAL1.omega :=
    (ZFMISC_1.def2 _ _ _).mpr ⟨h, n, hh, (ORDINAL1.def12 n).mp hn, rfl⟩
  unfold BINOP_1.apply2 power
  rw [hspec.2.2 _ hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

theorem power_zero {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {h : TarskiSet.{u}} (hh : h ∈ G.carrier) :
    BINOP_1.apply2 (power G) h (∅ : TarskiSet.{u}) = oneG G := by
  rw [power_apply hh nat_zero, powerElem_zero hne hh]

theorem power_succ {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {h n : TarskiSet.{u}} (hh : h ∈ G.carrier) (hn : ORDINAL1.isNatural n) :
    BINOP_1.apply2 (power G) h (n +ᶜ FUNCT_3.one) =
      ALGSTR_0.mul G (BINOP_1.apply2 (power G) h n) h := by
  rw [power_apply hh (NAT_1.add_isNatural hn nat_one), power_apply hh hn, powerElem_succ hne hh hn]

theorem power_isElement {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {h n : TarskiSet.{u}} (hh : h ∈ G.carrier) (hn : ORDINAL1.isNatural n) :
    STRUCT_0.isElement (BINOP_1.apply2 (power G) h n) G.toOneSorted := by
  rw [power_apply hh hn]
  exact mem_elem (powerElem_mem hne hh hn)

/-- Mizar `GROUP_1:def 8`: integer power `h |^ i`. -/
noncomputable def pow (G : ALGSTR_0.MultMagma.{u}) (h i : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if (∅ : TarskiSet.{u}) ≤ᵉ i then
    BINOP_1.apply2 (power G) h (COMPLEX1.cabs i)
  else
    invG G (BINOP_1.apply2 (power G) h (COMPLEX1.cabs i))

theorem pow_nat {G : ALGSTR_0.MultMagma.{u}} {h n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    pow G h n = BINOP_1.apply2 (power G) h n := by
  classical
  have hge : (∅ : TarskiSet.{u}) ≤ᵉ n := NAT_1.th2 hn
  unfold pow; rw [ite_eq_left hge, ABSVALUE.def1 (XREAL_0.natural_isReal hn), ite_eq_left hge]

theorem pow_isElement {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {h i : TarskiSet.{u}} (hh : h ∈ G.carrier) (hi : INT_1.isInteger i) :
    STRUCT_0.isElement (pow G h i) G.toOneSorted := by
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
          have hle : k ≤ᵉ (∅ : TarskiSet.{u}) := by
            have h1 := (XREAL_1.th6 zero_isReal (XREAL_0.neg_isReal hkr) hkr).mp hge
            rw [XCMPLX_0.add_comm (real_isComplex (XREAL_0.neg_isReal hkr)) (real_isComplex hkr),
                XCMPLX_0.def6 (real_isComplex hkr), zero_add_c (real_isComplex hkr)] at h1
            exact h1
          exact XXREAL_0.th1 (XREAL_0.real_isExtReal hkr) (XREAL_0.real_isExtReal zero_isReal) hle (NAT_1.th2 hkn)
        rw [hk0, neg_zero_c]; exact nat_zero
      · rw [XCMPLX_0.neg_involutive (real_isComplex hkr)]; exact hkn
  unfold pow
  split
  · exact power_isElement hne hh hcabs_nat
  · exact invG_isElement G _

/-- Mizar `GROUP_1:24`: `h |^ 0 = 1_G`. -/
theorem th24 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {h : TarskiSet.{u}} (hh : h ∈ G.carrier) :
    pow G h (∅ : TarskiSet.{u}) = oneG G := by
  rw [pow_nat nat_zero, power_zero hne hh]

/-- Mizar `GROUP_1:25`: `h |^ 1 = h`. -/
theorem th25 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (hu : isUnital G) {h : TarskiSet.{u}} (hh : h ∈ G.carrier) :
    pow G h FUNCT_3.one = h := by
  rw [pow_nat nat_one]
  have h01 : (∅ : TarskiSet.{u}) +ᶜ FUNCT_3.one = FUNCT_3.one := zero_add_c (real_isComplex one_isReal)
  rw [← h01, power_succ hne hh nat_zero, power_zero hne hh, (oneG_spec hu (mem_elem hh)).2]

/-- Mizar `GROUP_1:26`: `h |^ 2 = h * h`. -/
theorem th26 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (hu : isUnital G) {h : TarskiSet.{u}} (hh : h ∈ G.carrier) :
    pow G h CARD_1.num2 = ALGSTR_0.mul G h h := by
  rw [pow_nat nat_two, ← one_add_one, power_succ hne hh nat_one, ← pow_nat nat_one, th25 hne hu hh]

/-- Mizar `GROUP_1:27`: `h |^ 3 = h * h * h`. -/
theorem th27 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (hu : isUnital G) {h : TarskiSet.{u}} (hh : h ∈ G.carrier) :
    pow G h CARD_1.num3 = ALGSTR_0.mul G (ALGSTR_0.mul G h h) h := by
  rw [pow_nat nat_three, ← two_add_one, power_succ hne hh nat_two, ← pow_nat nat_two, th26 hne hu hh]

/-- Mizar `GROUP_1:28`: `h |^ 2 = 1_G ↔ h" = h`. -/
theorem th28 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h : TarskiSet.{u}} (hh : h ∈ G.carrier) :
    pow G h CARD_1.num2 = oneG G ↔ invG G h = h := by
  rw [th26 hG.1 (isGroupLike_isUnital hG.2.1) hh]
  exact ⟨fun heq => (th11 hG (mem_elem hh) (mem_elem hh) heq).1.symm,
         fun heq => (congrArg (ALGSTR_0.mul G h) heq.symm).trans (invG_spec hG (mem_elem hh)).1⟩

/-- Mizar `GROUP_1:29`: `i ≤ 0 → h |^ i = (h |^ abs(i))"`. -/
theorem th29 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h i : TarskiSet.{u}} (hh : h ∈ G.carrier) (hi : INT_1.isInteger i)
    (hle : i ≤ᵉ (∅ : TarskiSet.{u})) :
    pow G h i = invG G (pow G h (COMPLEX1.cabs i)) := by
  classical
  have hr := int_isReal hi
  by_cases hi0 : i = (∅ : TarskiSet.{u})
  · rw [hi0, ABSVALUE.def1 zero_isReal, ite_eq_left (NAT_1.th2 nat_zero), th24 hG.1 hh, th8 hG]
  · have hnotge : ¬ ((∅ : TarskiSet.{u}) ≤ᵉ i) :=
      fun hge => hi0 (XXREAL_0.th1 (XREAL_0.real_isExtReal hr) (XREAL_0.real_isExtReal zero_isReal) hle hge)
    have hcabs_nat : ORDINAL1.isNatural (COMPLEX1.cabs i) := by
      rw [ABSVALUE.def1 hr, ite_eq_right hnotge]
      have hgeNeg : (∅ : TarskiSet.{u}) ≤ᵉ (-ᶜ i) := by
        have h1 := (XREAL_1.th6 hr zero_isReal (XREAL_0.neg_isReal hr)).mp hle
        rw [XCMPLX_0.def6 (real_isComplex hr), zero_add_c (real_isComplex (XREAL_0.neg_isReal hr))] at h1
        exact h1
      exact (ORDINAL1.def12 _).mpr (INT_1.th3 (INT_1.neg_isInteger hi) hgeNeg)
    have hlhs : pow G h i = invG G (BINOP_1.apply2 (power G) h (COMPLEX1.cabs i)) := by
      unfold pow; exact ite_eq_right hnotge
    rw [hlhs, pow_nat hcabs_nat]

private theorem pow_neg_nat {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h n : TarskiSet.{u}} (hh : h ∈ G.carrier) (hn : ORDINAL1.isNatural n) :
    pow G h (-ᶜ n) = invG G (pow G h n) := by
  have hnr := XREAL_0.natural_isReal hn
  have hle : (-ᶜ n) ≤ᵉ (∅ : TarskiSet.{u}) := by
    have h1 := (XREAL_1.th6 zero_isReal hnr (XREAL_0.neg_isReal hnr)).mp (NAT_1.th2 hn)
    rw [zero_add_c (real_isComplex (XREAL_0.neg_isReal hnr)), XCMPLX_0.def6 (real_isComplex hnr)] at h1
    exact h1
  have hcabs : COMPLEX1.cabs (-ᶜ n) = n := by
    rw [ABSVALUE.def1 (XREAL_0.neg_isReal hnr)]
    split
    · next hge =>
      have hn0 : n = (∅ : TarskiSet.{u}) := by
        have hle0 := XXREAL_0.th1 (XREAL_0.real_isExtReal (XREAL_0.neg_isReal hnr))
          (XREAL_0.real_isExtReal zero_isReal) hle hge
        have h2 := congrArg XCMPLX_0.neg hle0
        rw [XCMPLX_0.neg_involutive (real_isComplex hnr), neg_zero_c] at h2
        exact h2
      rw [hn0, neg_zero_c]
    · exact XCMPLX_0.neg_involutive (real_isComplex hnr)
  rw [th29 hG hh (INT_1.neg_isInteger (INT_1.natural_isInteger hn)) hle, hcabs]

/-- Mizar `GROUP_1:35`: `h |^ (-i) = (h |^ i)"`. -/
theorem th35 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h i : TarskiSet.{u}} (hh : h ∈ G.carrier) (hi : INT_1.isInteger i) :
    pow G h (-ᶜ i) = invG G (pow G h i) := by
  rcases INT_1.th2 hi with ⟨k, hk, heq | heq⟩
  · rw [heq]; exact pow_neg_nat hG hh ((ORDINAL1.def12 k).mpr hk)
  · have hkn := (ORDINAL1.def12 k).mpr hk
    rw [heq, XCMPLX_0.neg_involutive (real_isComplex (XREAL_0.natural_isReal hkn)),
        pow_neg_nat hG hh hkn, invG_involutive hG (pow_isElement hG.1 hh (INT_1.natural_isInteger hkn))]

/-- Mizar `GROUP_1:30`: `(1_G) |^ i = 1_G`. -/
theorem th30 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {i : TarskiSet.{u}} (hi : INT_1.isInteger i) :
    pow G (oneG G) i = oneG G := by
  have hu := isGroupLike_isUnital hG.2.1
  have h1m : oneG G ∈ G.carrier := elem_mem hG.1 (oneG_isElement G)
  have hNat : ∀ k : TarskiSet.{u}, ORDINAL1.isNatural k → pow G (oneG G) k = oneG G := by
    have hInd := NAT_1.sch_Ind (fun k => pow G (oneG G) k = oneG G)
      (th24 hG.1 h1m)
      (fun k hk ih => by
        rw [pow_nat (NAT_1.add_isNatural hk nat_one), power_succ hG.1 h1m hk,
            ← pow_nat hk, ih, (oneG_spec hu (oneG_isElement G)).1])
    intro k hk; exact hInd k ((ORDINAL1.def12 k).mp hk)
  rcases INT_1.th2 hi with ⟨k, hk, heq | heq⟩
  · rw [heq]; exact hNat k ((ORDINAL1.def12 k).mpr hk)
  · rw [heq, pow_neg_nat hG h1m ((ORDINAL1.def12 k).mpr hk), hNat k ((ORDINAL1.def12 k).mpr hk), th8 hG]

/-- Mizar `GROUP_1:31`: `h |^ (-1) = h"`. -/
theorem th31 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h : TarskiSet.{u}} (hh : h ∈ G.carrier) :
    pow G h (-ᶜ FUNCT_3.one) = invG G h := by
  rw [pow_neg_nat hG hh nat_one, th25 hG.1 (isGroupLike_isUnital hG.2.1) hh]

private theorem pow_add_nat {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h m n : TarskiSet.{u}} (hh : h ∈ G.carrier)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    pow G h (m +ᶜ n) = ALGSTR_0.mul G (pow G h m) (pow G h n) := by
  have hu := isGroupLike_isUnital hG.2.1
  have hInd := NAT_1.sch_Ind (fun n => pow G h (m +ᶜ n) = ALGSTR_0.mul G (pow G h m) (pow G h n))
    (by rw [add_zero_c (real_isComplex (XREAL_0.natural_isReal hm)), th24 hG.1 hh,
            (oneG_spec hu (pow_isElement hG.1 hh (INT_1.natural_isInteger hm))).1])
    (fun n hn ih => by
      have hmn := NAT_1.add_isNatural hm hn
      rw [XCMPLX_1.th1 (real_isComplex (XREAL_0.natural_isReal hm))
            (real_isComplex (XREAL_0.natural_isReal hn)) (real_isComplex one_isReal),
          pow_nat (NAT_1.add_isNatural hmn nat_one), power_succ hG.1 hh hmn,
          ← pow_nat hmn, ih,
          pow_nat (NAT_1.add_isNatural hn nat_one), power_succ hG.1 hh hn, ← pow_nat hn,
          hG.2.2 _ _ _ (pow_isElement hG.1 hh (INT_1.natural_isInteger hm))
            (pow_isElement hG.1 hh (INT_1.natural_isInteger hn)) (mem_elem hh)])
  exact hInd n ((ORDINAL1.def12 n).mp hn)

private theorem pow_sub_nat {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h m n : TarskiSet.{u}} (hh : h ∈ G.carrier)
    (hm : ORDINAL1.isNatural m) (hn : ORDINAL1.isNatural n) :
    pow G h (m +ᶜ (-ᶜ n)) = ALGSTR_0.mul G (pow G h m) (invG G (pow G h n)) := by
  have hmr := XREAL_0.natural_isReal hm
  have hnr := XREAL_0.natural_isReal hn
  rcases XXREAL_0.le_connected (XREAL_0.real_isExtReal hnr) (XREAL_0.real_isExtReal hmr) with hnm | hmn
  · rcases NAT_1.th10 hn hm hnm with ⟨k, hk, hmeq⟩
    have hsub : m +ᶜ (-ᶜ n) = k := by
      rw [hmeq, XCMPLX_0.add_comm (real_isComplex hnr) (real_isComplex (XREAL_0.natural_isReal hk))]
      exact (XCMPLX_1.th26 (real_isComplex (XREAL_0.natural_isReal hk)) (real_isComplex hnr)).symm
    rw [hsub]
    have h1 : pow G h m = ALGSTR_0.mul G (pow G h k) (pow G h n) := by
      rw [hmeq, XCMPLX_0.add_comm (real_isComplex hnr) (real_isComplex (XREAL_0.natural_isReal hk))]
      exact pow_add_nat hG hh hk hn
    exact (th13 hG (pow_isElement hG.1 hh (INT_1.natural_isInteger hn))
      (pow_isElement hG.1 hh (INT_1.natural_isInteger hk))
      (pow_isElement hG.1 hh (INT_1.natural_isInteger hm))).mp h1.symm
  · rcases NAT_1.th10 hm hn hmn with ⟨k, hk, hneq⟩
    have hsub : m +ᶜ (-ᶜ n) = -ᶜ k := by
      have h1 : (m +ᶜ (-ᶜ n)) +ᶜ k = (∅ : TarskiSet.{u}) := by
        rw [← XCMPLX_1.th1 (real_isComplex hmr) (real_isComplex (XREAL_0.neg_isReal hnr))
              (real_isComplex (XREAL_0.natural_isReal hk)),
            XCMPLX_0.add_comm (real_isComplex (XREAL_0.neg_isReal hnr))
              (real_isComplex (XREAL_0.natural_isReal hk)),
            XCMPLX_1.th1 (real_isComplex hmr) (real_isComplex (XREAL_0.natural_isReal hk))
              (real_isComplex (XREAL_0.neg_isReal hnr)),
            ← hneq, XCMPLX_0.def6 (real_isComplex hnr)]
      rw [XCMPLX_0.add_comm (real_isComplex (XREAL_0.add_isReal hmr (XREAL_0.neg_isReal hnr)))
            (real_isComplex (XREAL_0.natural_isReal hk))] at h1
      exact XCMPLX_0.neg_uniq (real_isComplex (XREAL_0.natural_isReal hk))
        (real_isComplex (XREAL_0.add_isReal hmr (XREAL_0.neg_isReal hnr))) h1
    rw [hsub, pow_neg_nat hG hh hk]
    have h1 : pow G h n = ALGSTR_0.mul G (pow G h k) (pow G h m) := by
      rw [hneq, XCMPLX_0.add_comm (real_isComplex hmr) (real_isComplex (XREAL_0.natural_isReal hk))]
      exact pow_add_nat hG hh hk hm
    have h2 : invG G (pow G h n) = ALGSTR_0.mul G (invG G (pow G h m)) (invG G (pow G h k)) := by
      rw [h1, th16 hG (pow_isElement hG.1 hh (INT_1.natural_isInteger hk))
        (pow_isElement hG.1 hh (INT_1.natural_isInteger hm))]
    have hu := isGroupLike_isUnital hG.2.1
    rw [h2, ← hG.2.2 _ _ _ (pow_isElement hG.1 hh (INT_1.natural_isInteger hm))
          (invG_isElement G _) (invG_isElement G _),
        (invG_spec hG (pow_isElement hG.1 hh (INT_1.natural_isInteger hm))).1,
        (oneG_spec hu (invG_isElement G _)).2]

/-- Mizar `GROUP_1:32`: `h |^ (i + j) = (h |^ i) * (h |^ j)`. -/
theorem th32 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h i j : TarskiSet.{u}} (hh : h ∈ G.carrier)
    (hi : INT_1.isInteger i) (hj : INT_1.isInteger j) :
    pow G h (i +ᶜ j) = ALGSTR_0.mul G (pow G h i) (pow G h j) := by
  rcases INT_1.th2 hi with ⟨m, hm, him | him⟩
  · rw [him]; have hmn := (ORDINAL1.def12 m).mpr hm
    rcases INT_1.th2 hj with ⟨n, hn, hjn | hjn⟩
    · rw [hjn]; exact pow_add_nat hG hh hmn ((ORDINAL1.def12 n).mpr hn)
    · rw [hjn]; have hnn := (ORDINAL1.def12 n).mpr hn
      rw [pow_neg_nat hG hh hnn]
      exact pow_sub_nat hG hh hmn hnn
  · rw [him]; have hmn := (ORDINAL1.def12 m).mpr hm
    rcases INT_1.th2 hj with ⟨n, hn, hjn | hjn⟩
    · rw [hjn]; have hnn := (ORDINAL1.def12 n).mpr hn
      have hcomm : ALGSTR_0.mul G (invG G (pow G h m)) (pow G h n) =
          ALGSTR_0.mul G (pow G h n) (invG G (pow G h m)) := by
        have h1 : ALGSTR_0.mul G (pow G h n) (pow G h m) = ALGSTR_0.mul G (pow G h m) (pow G h n) := by
          rw [← pow_add_nat hG hh hnn hmn, ← pow_add_nat hG hh hmn hnn,
              XCMPLX_0.add_comm (real_isComplex (XREAL_0.natural_isReal hnn))
                (real_isComplex (XREAL_0.natural_isReal hmn))]
        exact ((th19 hG (pow_isElement hG.1 hh (INT_1.natural_isInteger hnn))
          (pow_isElement hG.1 hh (INT_1.natural_isInteger hmn))).mp h1).symm
      rw [pow_neg_nat hG hh hmn, hcomm,
          XCMPLX_0.add_comm (real_isComplex (XREAL_0.neg_isReal (XREAL_0.natural_isReal hmn)))
            (real_isComplex (XREAL_0.natural_isReal hnn))]
      exact pow_sub_nat hG hh hnn hmn
    · rw [hjn]; have hnn := (ORDINAL1.def12 n).mpr hn
      have hnegAdd : (-ᶜ m) +ᶜ (-ᶜ n) = -ᶜ (n +ᶜ m) := by
        have h1 : (n +ᶜ m) +ᶜ ((-ᶜ m) +ᶜ (-ᶜ n)) = (∅ : TarskiSet.{u}) := by
          rw [← XCMPLX_1.th1 (real_isComplex (XREAL_0.natural_isReal hnn))
                (real_isComplex (XREAL_0.natural_isReal hmn))
                (real_isComplex (XREAL_0.add_isReal (XREAL_0.neg_isReal (XREAL_0.natural_isReal hmn))
                  (XREAL_0.neg_isReal (XREAL_0.natural_isReal hnn)))),
              XCMPLX_1.th1 (real_isComplex (XREAL_0.natural_isReal hmn))
                (real_isComplex (XREAL_0.neg_isReal (XREAL_0.natural_isReal hmn)))
                (real_isComplex (XREAL_0.neg_isReal (XREAL_0.natural_isReal hnn))),
              XCMPLX_0.def6 (real_isComplex (XREAL_0.natural_isReal hmn)),
              zero_add_c (real_isComplex (XREAL_0.neg_isReal (XREAL_0.natural_isReal hnn))),
              XCMPLX_0.def6 (real_isComplex (XREAL_0.natural_isReal hnn))]
        exact XCMPLX_0.neg_uniq (real_isComplex (XREAL_0.add_isReal (XREAL_0.natural_isReal hnn)
          (XREAL_0.natural_isReal hmn)))
          (real_isComplex (XREAL_0.add_isReal (XREAL_0.neg_isReal (XREAL_0.natural_isReal hmn))
            (XREAL_0.neg_isReal (XREAL_0.natural_isReal hnn)))) h1
      rw [hnegAdd, pow_neg_nat hG hh (NAT_1.add_isNatural hnn hmn), pow_add_nat hG hh hnn hmn,
          th16 hG (pow_isElement hG.1 hh (INT_1.natural_isInteger hnn))
            (pow_isElement hG.1 hh (INT_1.natural_isInteger hmn)),
          pow_neg_nat hG hh hmn, pow_neg_nat hG hh hnn]

/-- Mizar `GROUP_1:33`: `h |^ (i + 1) = (h |^ i) * h ∧ h |^ (i + 1) = h * (h |^ i)`. -/
theorem th33 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h i : TarskiSet.{u}} (hh : h ∈ G.carrier) (hi : INT_1.isInteger i) :
    pow G h (i +ᶜ FUNCT_3.one) = ALGSTR_0.mul G (pow G h i) h ∧
    pow G h (i +ᶜ FUNCT_3.one) = ALGSTR_0.mul G h (pow G h i) := by
  have h1i := INT_1.natural_isInteger nat_one
  refine ⟨?_, ?_⟩
  · rw [th32 hG hh hi h1i, th25 hG.1 (isGroupLike_isUnital hG.2.1) hh]
  · rw [XCMPLX_0.add_comm (real_isComplex (int_isReal hi)) (real_isComplex one_isReal),
        th32 hG hh h1i hi, th25 hG.1 (isGroupLike_isUnital hG.2.1) hh]

/-- Mizar `GROUP_1:34`: `h |^ (i * j) = (h |^ i) |^ j`. -/
theorem th34 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h i j : TarskiSet.{u}} (hh : h ∈ G.carrier)
    (hi : INT_1.isInteger i) (hj : INT_1.isInteger j) :
    pow G h (i *ᶜ j) = pow G (pow G h i) j := by
  have hhiM : pow G h i ∈ G.carrier := elem_mem hG.1 (pow_isElement hG.1 hh hi)
  have hNat : ∀ n : TarskiSet.{u}, ORDINAL1.isNatural n →
      pow G h (i *ᶜ n) = pow G (pow G h i) n := by
    have hInd := NAT_1.sch_Ind (fun n => pow G h (i *ᶜ n) = pow G (pow G h i) n)
      (by rw [mul_zero_r (int_isReal hi), th24 hG.1 hh, th24 hG.1 hhiM])
      (fun n hn ih => by
        have hnr := XREAL_0.natural_isReal hn
        have hdist : i *ᶜ (n +ᶜ FUNCT_3.one) = (i *ᶜ n) +ᶜ i := by
          rw [XCMPLX_1.th8 (real_isComplex (int_isReal hi)) (real_isComplex hnr) (real_isComplex one_isReal),
              mul_one_r (int_isReal hi)]
        rw [hdist, th32 hG hh (INT_1.mul_isInteger hi (INT_1.natural_isInteger hn)) hi, ih,
            pow_nat (NAT_1.add_isNatural hn nat_one), power_succ hG.1 hhiM hn, ← pow_nat hn])
    intro n hn; exact hInd n ((ORDINAL1.def12 n).mp hn)
  rcases INT_1.th2 hj with ⟨n, hn, hjn | hjn⟩
  · rw [hjn]; exact hNat n ((ORDINAL1.def12 n).mpr hn)
  · rw [hjn]; have hnn := (ORDINAL1.def12 n).mpr hn
    have hmulNeg : i *ᶜ (-ᶜ n) = -ᶜ (i *ᶜ n) := by
      rw [XCMPLX_0.mul_comm (real_isComplex (int_isReal hi)) (real_isComplex (XREAL_0.neg_isReal (XREAL_0.natural_isReal hnn))),
          XCMPLX_1.th174 (real_isComplex (XREAL_0.natural_isReal hnn)) (real_isComplex (int_isReal hi)),
          XCMPLX_0.mul_comm (real_isComplex (XREAL_0.natural_isReal hnn)) (real_isComplex (int_isReal hi))]
    rw [hmulNeg, th35 hG hh (INT_1.mul_isInteger hi (INT_1.natural_isInteger hnn)),
        hNat n hnn, pow_neg_nat hG hhiM hnn]

/-- Mizar `GROUP_1:36`: `(h") |^ i = (h |^ i)"`. -/
theorem th36 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h i : TarskiSet.{u}} (hh : h ∈ G.carrier) (hi : INT_1.isInteger i) :
    pow G (invG G h) i = invG G (pow G h i) := by
  have hm1i : INT_1.isInteger (-ᶜ (FUNCT_3.one : TarskiSet.{u})) :=
    INT_1.neg_isInteger (INT_1.natural_isInteger nat_one)
  rw [← th31 hG hh, ← th34 hG hh hm1i hi,
      XCMPLX_1.th174 (real_isComplex one_isReal) (real_isComplex (int_isReal hi)),
      XCMPLX_0.mul_comm (real_isComplex one_isReal) (real_isComplex (int_isReal hi)),
      mul_one_r (int_isReal hi), th35 hG hh hi]

/-- Mizar `GROUP_1:39`: `g * h = h * g → g * (h |^ i) = (h |^ i) * g`. -/
theorem th39 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {g h i : TarskiSet.{u}} (hg : g ∈ G.carrier) (hh : h ∈ G.carrier)
    (hi : INT_1.isInteger i) (hcomm : ALGSTR_0.mul G g h = ALGSTR_0.mul G h g) :
    ALGSTR_0.mul G g (pow G h i) = ALGSTR_0.mul G (pow G h i) g := by
  have hu := isGroupLike_isUnital hG.2.1
  have hNat : ∀ n : TarskiSet.{u}, ORDINAL1.isNatural n →
      ALGSTR_0.mul G g (pow G h n) = ALGSTR_0.mul G (pow G h n) g := by
    have hInd := NAT_1.sch_Ind (fun n => ALGSTR_0.mul G g (pow G h n) = ALGSTR_0.mul G (pow G h n) g)
      (by rw [th24 hG.1 hh, (oneG_spec hu (mem_elem hg)).1, (oneG_spec hu (mem_elem hg)).2])
      (fun n hn ih => by
        rw [pow_nat (NAT_1.add_isNatural hn nat_one), power_succ hG.1 hh hn, ← pow_nat hn,
            ← hG.2.2 _ _ _ (mem_elem hg) (pow_isElement hG.1 hh (INT_1.natural_isInteger hn)) (mem_elem hh),
            ih,
            hG.2.2 _ _ _ (pow_isElement hG.1 hh (INT_1.natural_isInteger hn)) (mem_elem hg) (mem_elem hh),
            hcomm,
            ← hG.2.2 _ _ _ (pow_isElement hG.1 hh (INT_1.natural_isInteger hn)) (mem_elem hh) (mem_elem hg)])
    intro n hn; exact hInd n ((ORDINAL1.def12 n).mp hn)
  rcases INT_1.th2 hi with ⟨n, hn, hin | hin⟩
  · rw [hin]; exact hNat n ((ORDINAL1.def12 n).mpr hn)
  · rw [hin]; have hnn := (ORDINAL1.def12 n).mpr hn
    rw [pow_neg_nat hG hh hnn]
    exact (th19 hG (mem_elem hg) (pow_isElement hG.1 hh (INT_1.natural_isInteger hnn))).mp (hNat n hnn)

/-- Mizar `GROUP_1:38`: `g * h = h * g → (g |^ i) * (h |^ j) = (h |^ j) * (g |^ i)`. -/
theorem th38 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {g h i j : TarskiSet.{u}} (hg : g ∈ G.carrier) (hh : h ∈ G.carrier)
    (hi : INT_1.isInteger i) (hj : INT_1.isInteger j)
    (hcomm : ALGSTR_0.mul G g h = ALGSTR_0.mul G h g) :
    ALGSTR_0.mul G (pow G g i) (pow G h j) = ALGSTR_0.mul G (pow G h j) (pow G g i) := by
  have h1 : ALGSTR_0.mul G (pow G h j) g = ALGSTR_0.mul G g (pow G h j) := (th39 hG hg hh hj hcomm).symm
  exact (th39 hG (elem_mem hG.1 (pow_isElement hG.1 hh hj)) hg hi h1).symm

/-- Mizar `GROUP_1:37`: `g * h = h * g → (g * h) |^ i = (g |^ i) * (h |^ i)`. -/
theorem th37 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {g h i : TarskiSet.{u}} (hg : g ∈ G.carrier) (hh : h ∈ G.carrier)
    (hi : INT_1.isInteger i) (hcomm : ALGSTR_0.mul G g h = ALGSTR_0.mul G h g) :
    pow G (ALGSTR_0.mul G g h) i = ALGSTR_0.mul G (pow G g i) (pow G h i) := by
  have hu := isGroupLike_isUnital hG.2.1
  have hghM : ALGSTR_0.mul G g h ∈ G.carrier := elem_mem hG.1 (mul_isElem (mem_elem hg) (mem_elem hh))
  have hNat : ∀ n : TarskiSet.{u}, ORDINAL1.isNatural n →
      pow G (ALGSTR_0.mul G g h) n = ALGSTR_0.mul G (pow G g n) (pow G h n) := by
    have hInd := NAT_1.sch_Ind
      (fun n => pow G (ALGSTR_0.mul G g h) n = ALGSTR_0.mul G (pow G g n) (pow G h n))
      (by rw [th24 hG.1 hghM, th24 hG.1 hg, th24 hG.1 hh, (oneG_spec hu (oneG_isElement G)).1])
      (fun n hn ih => by
        have hgn := pow_isElement hG.1 hg (INT_1.natural_isInteger hn)
        have hhn := pow_isElement hG.1 hh (INT_1.natural_isInteger hn)
        rw [pow_nat (NAT_1.add_isNatural hn nat_one), power_succ hG.1 hghM hn, ← pow_nat hn, ih,
            pow_nat (NAT_1.add_isNatural hn nat_one), power_succ hG.1 hg hn, ← pow_nat hn,
            pow_nat (NAT_1.add_isNatural hn nat_one), power_succ hG.1 hh hn, ← pow_nat hn,
            hG.2.2 _ _ _ hgn hhn (mul_isElem (mem_elem hg) (mem_elem hh)),
            ← hG.2.2 _ _ _ hhn (mem_elem hg) (mem_elem hh),
            (th39 hG hg hh (INT_1.natural_isInteger hn) hcomm).symm,
            hG.2.2 _ _ _ (mem_elem hg) hhn (mem_elem hh),
            ← hG.2.2 _ _ _ hgn (mem_elem hg) (mul_isElem hhn (mem_elem hh))])
    intro n hn; exact hInd n ((ORDINAL1.def12 n).mp hn)
  rcases INT_1.th2 hi with ⟨n, hn, hin | hin⟩
  · rw [hin]; exact hNat n ((ORDINAL1.def12 n).mpr hn)
  · rw [hin]; have hnn := (ORDINAL1.def12 n).mpr hn
    rw [pow_neg_nat hG hghM hnn, hNat n hnn,
        th16 hG (pow_isElement hG.1 hg (INT_1.natural_isInteger hnn))
          (pow_isElement hG.1 hh (INT_1.natural_isInteger hnn)),
        pow_neg_nat hG hg hnn, pow_neg_nat hG hh hnn]
    exact (th18 hG (pow_isElement hG.1 hg (INT_1.natural_isInteger hnn))
      (pow_isElement hG.1 hh (INT_1.natural_isInteger hnn))).mp
      (th38 hG hg hh (INT_1.natural_isInteger hnn) (INT_1.natural_isInteger hnn) hcomm) |>.symm

-- ============================================================================
-- Order of an element (Def10, Def11 & Th40 - Th44)
-- ============================================================================

/-- Mizar `GROUP_1:def 10` (`being_of_order_0`). -/
def isOfOrder0 (G : ALGSTR_0.MultMagma.{u}) (h : TarskiSet.{u}) : Prop :=
  ∀ n : TarskiSet.{u}, ORDINAL1.isNatural n → pow G h n = oneG G → n = (∅ : TarskiSet.{u})

theorem ord_min_exists (G : ALGSTR_0.MultMagma.{u}) (h : TarskiSet.{u})
    (hnot0 : ¬ isOfOrder0 G h) :
    ∃ k : TarskiSet.{u}, ORDINAL1.isNatural k ∧
      (k ≠ (∅ : TarskiSet.{u}) ∧ pow G h k = oneG G) ∧
      ∀ m : TarskiSet.{u}, ORDINAL1.isNatural m → (m ≠ (∅ : TarskiSet.{u}) ∧ pow G h m = oneG G) → k ≤ᵉ m := by
  have hex : ∃ n : TarskiSet.{u}, ORDINAL1.isNatural n ∧ n ≠ (∅ : TarskiSet.{u}) ∧ pow G h n = oneG G := by
    apply Classical.byContradiction; intro hnone
    apply hnot0; intro n hn hpow
    apply Classical.byContradiction; intro hne
    exact hnone ⟨n, hn, hne, hpow⟩
  rcases hex with ⟨n, hn, hne, hpow⟩
  exact NAT_1.sch_Min (fun m => m ≠ (∅ : TarskiSet.{u}) ∧ pow G h m = oneG G) ⟨n, hn, hne, hpow⟩

/-- Mizar `GROUP_1:def 11`: order `ord h` of a group element. -/
noncomputable def ord (G : ALGSTR_0.MultMagma.{u}) (h : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h0 : isOfOrder0 G h then (∅ : TarskiSet.{u})
  else Classical.choose (ord_min_exists G h h0)

theorem ord_isNatural (G : ALGSTR_0.MultMagma.{u}) (h : TarskiSet.{u}) :
    ORDINAL1.isNatural (ord G h) := by
  classical
  unfold ord
  split
  · exact nat_zero
  · next hnot0 => exact (Classical.choose_spec (ord_min_exists G h hnot0)).1

theorem ord_spec_not0 {G : ALGSTR_0.MultMagma.{u}} {h : TarskiSet.{u}} (hnot0 : ¬ isOfOrder0 G h) :
    ord G h ≠ (∅ : TarskiSet.{u}) ∧ pow G h (ord G h) = oneG G ∧
    ∀ m : TarskiSet.{u}, ORDINAL1.isNatural m → pow G h m = oneG G → m ≠ (∅ : TarskiSet.{u}) →
      ord G h ≤ᵉ m := by
  classical
  unfold ord; rw [dite_eq_right hnot0]
  have hs := Classical.choose_spec (ord_min_exists G h hnot0)
  exact ⟨hs.2.1.1, hs.2.1.2, fun m hm hp hne => hs.2.2 m hm ⟨hne, hp⟩⟩

/-- Mizar `GROUP_1:40`: `h |^ ord h = 1_G`. -/
theorem th40 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {h : TarskiSet.{u}} (hh : h ∈ G.carrier) :
    pow G h (ord G h) = oneG G := by
  classical
  by_cases h0 : isOfOrder0 G h
  · unfold ord; rw [dite_eq_left h0, th24 hne hh]
  · exact (ord_spec_not0 h0).2.1

/-- Mizar `GROUP_1:41`: `ord 1_G = 1`. -/
theorem th41 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (hu : isUnital G) :
    ord G (oneG G) = FUNCT_3.one := by
  have h1m : oneG G ∈ G.carrier := elem_mem hne (oneG_isElement G)
  have hpow1 : pow G (oneG G) FUNCT_3.one = oneG G := th25 hne hu h1m
  have hnot0 : ¬ isOfOrder0 G (oneG G) := fun h0 => one_ne_zero (h0 FUNCT_3.one nat_one hpow1)
  have hs := ord_spec_not0 hnot0
  have hle1 : ord G (oneG G) ≤ᵉ FUNCT_3.one := hs.2.2 FUNCT_3.one nat_one hpow1 one_ne_zero
  have h1le : FUNCT_3.one ≤ᵉ ord G (oneG G) := by
    rcases NAT_1.th6 (ord_isNatural G (oneG G)) with h0 | ⟨k, hk, heq⟩
    · exact False.elim (hs.1 h0)
    · rw [heq, XCMPLX_0.add_comm (real_isComplex (XREAL_0.natural_isReal hk)) (real_isComplex one_isReal)]
      exact NAT_1.th11 nat_one hk
  exact XXREAL_0.th1 (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (ord_isNatural G (oneG G))))
    (XREAL_0.real_isExtReal one_isReal) hle1 h1le

/-- Mizar `GROUP_1:42`: `ord h = 1 → h = 1_G`. -/
theorem th42 {G : ALGSTR_0.MultMagma.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (hu : isUnital G) {h : TarskiSet.{u}} (hh : h ∈ G.carrier)
    (hord : ord G h = FUNCT_3.one) : h = oneG G := by
  have h1 := th40 hne hh
  rw [hord, th25 hne hu hh] at h1
  exact h1

/-- Mizar `GROUP_1:43`: `h |^ n = 1_G → ord h divides n`. -/
theorem th43 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G)
    {h n : TarskiSet.{u}} (hh : h ∈ G.carrier) (hn : ORDINAL1.isNatural n)
    (hpow : pow G h n = oneG G) :
    INT_1.divides (ord G h) n := by
  by_cases h0 : isOfOrder0 G h
  · have hn0 : n = (∅ : TarskiSet.{u}) := h0 n hn hpow
    have hord0 : ord G h = (∅ : TarskiSet.{u}) := by classical unfold ord; rw [dite_eq_left h0]
    rw [hord0, hn0]
    exact (NAT_D.def3 nat_zero nat_zero).mpr ⟨∅, nat_zero, (mul_zero_r zero_isReal).symm⟩
  · have hs := ord_spec_not0 h0
    have hordN := ord_isNatural G h
    have hpos : (∅ : TarskiSet.{u}) <ᵉ ord G h := ⟨NAT_1.th2 hordN, hs.1.symm⟩
    have hdivEq := NAT_D.th2 hordN hn hpos
    have hmodLt := NAT_D.th1 hordN hn hpos
    have hqN : ORDINAL1.isNatural (INT_1.intDiv n (ord G h)) :=
      (ORDINAL1.def12 _).mpr (NAT_D.intDiv_mem_NAT hn hordN)
    have hrN : ORDINAL1.isNatural (INT_1.intMod n (ord G h)) :=
      (ORDINAL1.def12 _).mpr (NAT_D.intMod_mem_NAT hn hordN)
    have hpowR : pow G h (INT_1.intMod n (ord G h)) = oneG G := by
      have hu := isGroupLike_isUnital hG.2.1
      have h1 : pow G h n = ALGSTR_0.mul G (pow G h (ord G h *ᶜ INT_1.intDiv n (ord G h)))
          (pow G h (INT_1.intMod n (ord G h))) := by
        have hstep := th32 hG hh (INT_1.mul_isInteger (INT_1.natural_isInteger hordN) (INT_1.natural_isInteger hqN))
          (INT_1.natural_isInteger hrN)
        exact (congrArg (pow G h) hdivEq).trans hstep
      rw [hpow, th34 hG hh (INT_1.natural_isInteger hordN) (INT_1.natural_isInteger hqN),
          hs.2.1, th30 hG (INT_1.natural_isInteger hqN),
          (oneG_spec hu (pow_isElement hG.1 hh (INT_1.natural_isInteger hrN))).2] at h1
      exact h1.symm
    have hr0 : INT_1.intMod n (ord G h) = (∅ : TarskiSet.{u}) := by
      apply Classical.byContradiction; intro hrne
      have hle := hs.2.2 _ hrN hpowR hrne
      exact hmodLt.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hrN))
        (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hordN)) hmodLt.1 hle)
    rw [hr0, add_zero_c (real_isComplex (XREAL_0.mul_isReal (XREAL_0.natural_isReal hordN) (XREAL_0.natural_isReal hqN)))] at hdivEq
    exact (NAT_D.def3 hordN hn).mpr ⟨INT_1.intDiv n (ord G h), hqN, hdivEq⟩

/-- Mizar `GROUP_1:44`: `card G ≥ 1` for a nonempty finite 1-sorted structure. -/
theorem th44 {G : STRUCT_0.OneSorted.{u}} (hne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (hfin : FINSET_1.isFinite G.carrier) :
    FUNCT_3.one ≤ᵉ CARD_1.card G.carrier := by
  have hcN : ORDINAL1.isNatural (CARD_1.card G.carrier) :=
    (ORDINAL1.def12 _).mpr (CARD_1.card_finite_mem_omega hfin)
  have hcne : CARD_1.card G.carrier ≠ (∅ : TarskiSet.{u}) := by
    intro hc0
    apply hne
    have heq : TARSKI.are_equipotent G.carrier (∅ : TarskiSet.{u}) :=
      (CARD_1.th5 G.carrier (∅ : TarskiSet.{u})).mpr (hc0.trans CARD_1.th27.symm)
    rcases heq with ⟨Z, hZ⟩
    apply TARSKI.extensionality; intro x
    refine ⟨fun hx => ?_, fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩
    rcases hZ.1 x hx with ⟨y, hy, _⟩
    exact False.elim ((XBOOLE_0.empty_iff y).mp hy)
  rcases NAT_1.th6 hcN with h0 | ⟨k, hk, heq⟩
  · exact False.elim (hcne h0)
  · rw [heq, XCMPLX_0.add_comm (real_isComplex (XREAL_0.natural_isReal hk)) (real_isComplex one_isReal)]
    exact NAT_1.th11 nat_one hk

-- ============================================================================
-- Commutative Groups & Final Theorems (Def12, Def13 & Th45 - Th51)
-- ============================================================================

/-- Mizar `GROUP_1:def 12` (`commutative`). -/
def isCommutative (M : ALGSTR_0.MultMagma.{u}) : Prop :=
  ∀ x y : TarskiSet.{u},
    STRUCT_0.isElement x M.toOneSorted → STRUCT_0.isElement y M.toOneSorted →
    ALGSTR_0.mul M x y = ALGSTR_0.mul M y x

/-- Mizar `GROUP_1:45`: `multMagma (# REAL, addreal #)` is a commutative Group. -/
theorem th45 : isCommutative (realAddGroup.{u}) ∧ isGroup (realAddGroup.{u}) := by
  have hRne : (NUMBERS.REAL : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
    intro h
    have h0R : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := zero_isReal
    rw [h] at h0R
    exact (XBOOLE_0.empty_iff _).mp h0R
  refine ⟨fun x y hx hy => ?_, ⟨hRne, th3.2, th3.1⟩⟩
  have hxr : XREAL_0.isReal x := elem_mem hRne hx
  have hyr : XREAL_0.isReal y := elem_mem hRne hy
  change BINOP_1.apply2 BINOP_2.addreal x y = BINOP_1.apply2 BINOP_2.addreal y x
  unfold BINOP_2.addreal
  rw [(Classical.choose_spec BINOP_2.addreal_ex).2 x y hxr hyr, (Classical.choose_spec BINOP_2.addreal_ex).2 y x hyr hxr,
      XCMPLX_0.add_comm (real_isComplex hxr) (real_isComplex hyr)]

/-- Mizar `GROUP_1:46`: `(a * b)" = a" * b"` in a commutative group. -/
theorem th46 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G) (hcomm : isCommutative G)
    {a b : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a G.toOneSorted) (hb : STRUCT_0.isElement b G.toOneSorted) :
    invG G (ALGSTR_0.mul G a b) = ALGSTR_0.mul G (invG G a) (invG G b) :=
  (th17 hG ha hb).mp (hcomm a b ha hb)

/-- Mizar `GROUP_1:47`: `(a * b) |^ i = (a |^ i) * (b |^ i)` in a commutative group. -/
theorem th47 {G : ALGSTR_0.MultMagma.{u}} (hG : isGroup G) (hcomm : isCommutative G)
    {a b i : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hi : INT_1.isInteger i) :
    pow G (ALGSTR_0.mul G a b) i = ALGSTR_0.mul G (pow G a i) (pow G b i) :=
  th37 hG ha hb hi (hcomm a b (mem_elem ha) (mem_elem hb))

/-- Mizar `GROUP_1:48`: turning a commutative Group `A` into an Abelian add-assoc right-zeroed right-complementable `AddLoopStr`. -/
theorem th48 {A : ALGSTR_0.MultMagma.{u}} (hA : isGroup A) (hcomm : isCommutative A) :
    let L : ALGSTR_0.AddLoopStr.{u} :=
      { carrier := A.carrier
        ZeroF := oneG A
        zeroF_elem := oneG_isElement A
        addF := A.multF
        addF_binOp := A.multF_binOp }
    RLVECT_1.isAbelian L.toAddMagma ∧
    RLVECT_1.isAddAssociative L.toAddMagma ∧
    RLVECT_1.isRightZeroed L ∧
    ALGSTR_0.isRightComplementable L := by
  intro L
  have hu := isGroupLike_isUnital hA.2.1
  refine ⟨fun x y hx hy => hcomm x y hx hy,
          fun x y z hx hy hz => hA.2.2 x y z hx hy hz,
          fun x hx => (oneG_spec hu hx).1,
          fun x hx => ⟨invG A x, invG_isElement A x, (invG_spec hA hx).1⟩⟩

/-- Mizar `GROUP_1:49`: `(power L).(x, 1) = x` for a unital nonempty multMagma. -/
theorem th49 {L : ALGSTR_0.MultMagma.{u}} (hne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hu : isUnital L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    BINOP_1.apply2 (power L) x FUNCT_3.one = x := by
  rw [← pow_nat nat_one]; exact th25 hne hu hx

/-- Mizar `GROUP_1:50`: `(power L).(x, 2) = x * x` for a unital nonempty multMagma. -/
theorem th50 {L : ALGSTR_0.MultMagma.{u}} (hne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hu : isUnital L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    BINOP_1.apply2 (power L) x CARD_1.num2 = ALGSTR_0.mul L x x := by
  rw [← pow_nat nat_two]; exact th26 hne hu hx

/-- Mizar `GROUP_1:51`: `(power L).(x * y, n) = (power L).(x, n) * (power L).(y, n)` for an associative commutative unital nonempty multMagma. -/
theorem th51 {L : ALGSTR_0.MultMagma.{u}} (hne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : isAssociative L) (hcomm : isCommutative L) (hu : isUnital L)
    {x y n : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hn : ORDINAL1.isNatural n) :
    BINOP_1.apply2 (power L) (ALGSTR_0.mul L x y) n =
      ALGSTR_0.mul L (BINOP_1.apply2 (power L) x n) (BINOP_1.apply2 (power L) y n) := by
  have hxyM : ALGSTR_0.mul L x y ∈ L.carrier := elem_mem hne (mul_isElem (mem_elem hx) (mem_elem hy))
  have hInd := NAT_1.sch_Ind
    (fun n => BINOP_1.apply2 (power L) (ALGSTR_0.mul L x y) n =
      ALGSTR_0.mul L (BINOP_1.apply2 (power L) x n) (BINOP_1.apply2 (power L) y n))
    (by rw [power_zero hne hxyM, power_zero hne hx, power_zero hne hy, (oneG_spec hu (oneG_isElement L)).1])
    (fun n hn ih => by
      have hxn := power_isElement hne hx hn
      have hyn := power_isElement hne hy hn
      rw [power_succ hne hxyM hn, ih, power_succ hne hx hn, power_succ hne hy hn,
          hass _ _ _ hxn hyn (mul_isElem (mem_elem hx) (mem_elem hy)),
          ← hass _ _ _ hyn (mem_elem hx) (mem_elem hy),
          hcomm _ _ hyn (mem_elem hx),
          hass _ _ _ (mem_elem hx) hyn (mem_elem hy),
          ← hass _ _ _ hxn (mem_elem hx) (mul_isElem hyn (mem_elem hy))])
  exact hInd n ((ORDINAL1.def12 n).mp hn)

/-- Mizar `GROUP_1:def 13` (`unity-preserving`). -/
def isUnityPreserving (G H : ALGSTR_0.MultMagma.{u}) (f : TarskiSet.{u}) : Prop :=
  FUNCT_1.apply f (oneG G) = oneG H

end GROUP_1
