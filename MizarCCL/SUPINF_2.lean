module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.PARTFUN1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XXREAL_2
public import MizarCCL.XXREAL_3
public import MizarCCL.MEMBERED
public import MizarCCL.MEMBER_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_3
public import MizarCCL.NAT_1

/-!
# MML Article `SUPINF_2` (index 115)

Translation of MML article `SUPINF_2` ("Series of Positive Real Numbers. Measure Theory" /
Operations on Extended Real Numbers and Functions, by Jozef Bialas).

Contents:
- Redefinitions for `0.`, `-x`, `x + y`, `x - y`, `X + Y`, `-X`, `inf X`, `sup X`,
  `rng F`, `F.x`;
- Definitions `Def1`–`Def18`: `sup F`, `inf F`, `F + G`, `- F`, `isBoundedAbove`,
  `isBoundedBelow`, `isBounded`, `isCountable` (redefinition `Def8`), `DenumSetOfReal`,
  `isNonNegative` (`Def9`), `PosDenumSetOfReal`, `isNumOf` (`Def10`), `Ser` (`Def11`),
  `isSetOfSeries` (`Def12`), `SUM` (`Def13`), `isSumable` (`Def14`), `SerF` (`Def15`),
  `isNonNegativeRel` (`Def16`), `SUMF` (`Def17`), `isSummable` (`Def18`);
- Registrations: `bounded ↔ bounded_above ∧ bounded_below`, existence of countable non-empty
  subset of `ExtREAL`, existence of nonnegative `Denum_Set_of_R_EAL`;
- Theorems `th1`–`th52` (`th4` canceled in MML).
-/

@[expose] public section

namespace SUPINF_2

open TARSKI (pair upair)

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:65 " +ᵉ " => XXREAL_3.extAdd
local infixl:65 " -ᵉ " => XXREAL_3.extSub
local prefix:75 "-ᵉ " => XXREAL_3.extNeg
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

-- ============================================================================
-- Local helpers
-- ============================================================================

private theorem ext_le_refl {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) : x ≤ᵉ x :=
  (XXREAL_0.le_refl hx)

private theorem ext_le_trans {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (h1 : x ≤ᵉ y) (h2 : y ≤ᵉ z) : x ≤ᵉ z :=
  XXREAL_0.th2 hx hy hz h1 h2

private theorem ext_le_antisymm {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y)
    (h1 : x ≤ᵉ y) (h2 : y ≤ᵉ x) : x = y :=
  XXREAL_0.th1 hx hy h1 h2

private theorem ext_lt_of_le_of_lt {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (h1 : x ≤ᵉ y) (h2 : y <ᵉ z) : x <ᵉ z :=
  ⟨ext_le_trans hx hy hz h1 h2.1, fun h => h2.2 (ext_le_antisymm hy hz h2.1 (h ▸ h1))⟩

private theorem ext_lt_of_lt_of_le {x y z : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) (hz : XXREAL_0.isExtReal z)
    (h1 : x <ᵉ y) (h2 : y ≤ᵉ z) : x <ᵉ z :=
  ⟨ext_le_trans hx hy hz h1.1 h2, fun h => h1.2 (ext_le_antisymm hx hy h1.1 (h.symm ▸ h2))⟩

private theorem ext_total {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) : x ≤ᵉ y ∨ y ≤ᵉ x :=
  XXREAL_0.le_connected hx hy

private theorem ext_lt_iff_not_le {x y : TarskiSet.{u}}
    (hx : XXREAL_0.isExtReal x) (hy : XXREAL_0.isExtReal y) : x <ᵉ y ↔ ¬ (y ≤ᵉ x) :=
  ⟨fun h hle => h.2 (ext_le_antisymm hx hy h.1 hle),
   fun h => ⟨(ext_total hx hy).resolve_right h, fun heq => h (heq ▸ ext_le_refl hx)⟩⟩

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  (XREAL_0.def1 ∅).mpr (NUMBERS.th19 _ NUMBERS.zero_mem_NAT)

private theorem zero_isExtReal : XXREAL_0.isExtReal (∅ : TarskiSet.{u}) :=
  XXREAL_0.real_isExtReal zero_isReal

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro x
  change x ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ x ∈ (∅ : TarskiSet.{u}) ∪ TARSKI.singleton ∅
  rw [XBOOLE_0.def3]
  exact ⟨Or.inr, fun h => h.elim (fun h0 => False.elim ((XBOOLE_0.empty_iff x).mp h0)) id⟩

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (hX : X ≠ ∅) : ∃ x, x ∈ X :=
  Classical.byContradiction fun h => hX (TARSKI.extensionality fun x =>
    ⟨fun hx => (h ⟨x, hx⟩).elim, fun hx => ((XBOOLE_0.empty_iff x).mp hx).elim⟩)

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  show (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.NAT
  rw [one_eq_succ_zero]
  exact (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1

private theorem add_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ (∅ : TarskiSet.{u}) = a := by
  rw [← XXREAL_3.extAdd_real ha zero_isReal, XXREAL_3.th4 (XXREAL_0.real_isExtReal ha)]

private theorem one_mem_NAT : (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.NAT :=
  (ORDINAL1.def12 _).mp one_isNatural

private theorem nat_mem_NAT {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n ∈ NUMBERS.NAT :=
  (ORDINAL1.def12 n).mp hn

private theorem mem_NAT_nat {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : ORDINAL1.isNatural n :=
  (ORDINAL1.def12 n).mpr hn

private theorem mem_NAT_isReal {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : XREAL_0.isReal n :=
  (XREAL_0.def1 n).mpr (NUMBERS.th19 n hn)

private theorem mem_NAT_isExtReal {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : XXREAL_0.isExtReal n :=
  XXREAL_0.real_isExtReal (mem_NAT_isReal hn)

theorem extREAL_ne_empty : (NUMBERS.ExtREAL : TarskiSet.{u}) ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ zero_isExtReal)

private theorem nat_ne_empty : (NUMBERS.NAT : TarskiSet.{u}) ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ NUMBERS.zero_mem_NAT)

private theorem mem_extAddSet {F G z : TarskiSet.{u}} :
    z ∈ MEMBER_1.extAddSet F G ↔
      ∃ x y, XXREAL_0.isExtReal x ∧ XXREAL_0.isExtReal y ∧ x ∈ F ∧ y ∈ G ∧ z = x +ᵉ y := by
  have hspec := Classical.choose_spec
    (XBOOLE_0.sch_separation NUMBERS.ExtREAL
      (fun w => ∃ x y, x ∈ NUMBERS.ExtREAL ∧ y ∈ NUMBERS.ExtREAL ∧ x ∈ F ∧ y ∈ G ∧ w = x +ᵉ y)) z
  show z ∈ Classical.choose _ ↔ _
  rw [hspec]
  exact ⟨fun h => h.2, fun ⟨x, y, hx, hy, hxF, hyG, hz⟩ =>
    ⟨hz ▸ XXREAL_3.extAdd_isExtReal, x, y, hx, hy, hxF, hyG, hz⟩⟩

private theorem funcOf_dom {f X Y : TarskiSet.{u}} (hY : Y ≠ ∅) (hf : FUNCT_2.isFunctionOf f X Y) :
    RELAT_1.dom f = X := hf.2.1 hY

private theorem funcOf_apply_mem {f X Y x : TarskiSet.{u}} (hY : Y ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f X Y) (hx : x ∈ X) : FUNCT_1.apply f x ∈ Y := by
  have hxdom : x ∈ RELAT_1.dom f := (funcOf_dom hY hf).symm ▸ hx
  exact (ZFMISC_1.th87.mp (hf.1.2 _ ((FUNCT_1.th1 hf.1.1.2).mpr ⟨hxdom, rfl⟩))).2

private theorem funcOf_rng_sub {f X Y : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X Y) :
    RELAT_1.rng f ⊆ Y := fun y hy => by
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp hy
  exact (ZFMISC_1.th87.mp (hf.1.2 _ ((FUNCT_1.th1 hf.1.1.2).mpr ⟨hx, rfl⟩))).2

private theorem funcOf_apply_isExtReal {f X Y x : TarskiSet.{u}}
    (hY : Y ⊆ NUMBERS.ExtREAL) (hYne : Y ≠ ∅) (hf : FUNCT_2.isFunctionOf f X Y) (hx : x ∈ X) :
    XXREAL_0.isExtReal (FUNCT_1.apply f x) :=
  hY _ (funcOf_apply_mem hYne hf hx)

private theorem real_iff_gt_negInfty_lt_posInfty {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x) :
    x ∈ NUMBERS.REAL ↔ XXREAL_0.negInfty <ᵉ x ∧ x <ᵉ XXREAL_0.posInfty := by
  constructor
  · intro hr
    exact ⟨XXREAL_0.th12 hr, XXREAL_0.th9 hr⟩
  · rintro ⟨h1, h2⟩
    rcases XXREAL_0.th14 hx with hr | rfl | rfl
    · exact hr
    · exact (h2.2 rfl).elim
    · exact (h1.2 rfl).elim

-- ============================================================================
-- Operations "+", "-" in ExtREAL and on Subsets of ExtREAL (Th1–Th15)
-- ============================================================================

/-- Redefinition (`SUPINF_2`): `0.`, `-x`, `x + y`, `x - y` are `R_eal`. -/
theorem zero_isExtReal_redef : XXREAL_0.isExtReal (∅ : TarskiSet.{u}) := zero_isExtReal
theorem neg_isExtReal_redef (x : TarskiSet.{u}) : XXREAL_0.isExtReal (-ᵉ x) := XXREAL_3.extNeg_isExtReal
theorem add_isExtReal_redef (x y : TarskiSet.{u}) : XXREAL_0.isExtReal (x +ᵉ y) := XXREAL_3.extAdd_isExtReal
theorem sub_isExtReal_redef (x y : TarskiSet.{u}) : XXREAL_0.isExtReal (x -ᵉ y) := XXREAL_3.extSub_isExtReal

/-- `SUPINF_2:1` (`Th1`): For `x = a, y = b` real, `x +ᵉ y = a +ᶜ b`. -/
theorem th1 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    a +ᵉ b = a +ᶜ b :=
  XXREAL_3.extAdd_real ha hb

/-- `SUPINF_2:2` (`Th2`): For `x = a` real, `-ᵉ x = -ᶜ a`. -/
theorem th2 {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    -ᵉ a = XCMPLX_0.neg a :=
  XXREAL_3.extNeg_real ha

/-- `SUPINF_2:3` (`Th3`): For `x = a, y = b` real, `x -ᵉ y = a -ᶜ b`. -/
theorem th3 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    a -ᵉ b = a -ᶜ b := by
  rw [XXREAL_3.def4, th2 hb, th1 ha (XREAL_0.neg_isReal hb), XCMPLX_0.def8]

/-- Redefinition (`SUPINF_2`): `X + Y` and `- X` are `Subset of ExtREAL`. -/
theorem extAddSet_sub_ExtREAL (X Y : TarskiSet.{u}) : MEMBER_1.extAddSet X Y ⊆ NUMBERS.ExtREAL :=
  MEMBER_1.extAddSet_isExtRealMembered X Y

theorem extNegSet_sub_ExtREAL (X : TarskiSet.{u}) : MEMBER_1.extNegSet X ⊆ NUMBERS.ExtREAL :=
  MEMBER_1.extNegSet_isExtRealMembered

-- SUPINF_2:4 is canceled in MML.

/-- `SUPINF_2:5` (`Th5`): `z ∈ X ↔ -ᵉ z ∈ - X`. -/
theorem th5 {X z : TarskiSet.{u}} (hz : XXREAL_0.isExtReal z) :
    z ∈ X ↔ -ᵉ z ∈ MEMBER_1.extNegSet X :=
  MEMBER_1.th1 hz

/-- `SUPINF_2:6` (`Th6`): `X ⊆ Y ↔ - X ⊆ - Y`. -/
theorem th6 {X Y : TarskiSet.{u}} (hX : X ⊆ NUMBERS.ExtREAL) (hY : Y ⊆ NUMBERS.ExtREAL) :
    X ⊆ Y ↔ MEMBER_1.extNegSet X ⊆ MEMBER_1.extNegSet Y :=
  MEMBER_1.th3 hX hY

/-- `SUPINF_2:7` (`Th7`): `z ∈ REAL ↔ -ᵉ z ∈ REAL`. -/
theorem th7 {z : TarskiSet.{u}} (hz : XXREAL_0.isExtReal z) :
    z ∈ NUMBERS.REAL ↔ -ᵉ z ∈ NUMBERS.REAL := by
  constructor
  · intro hr
    rw [th2 ((XREAL_0.def1 z).mpr hr)]
    exact (XREAL_0.def1 _).mp (XREAL_0.neg_isReal ((XREAL_0.def1 z).mpr hr))
  · intro hnr
    have hinv : -ᵉ (-ᵉ z) = z := XXREAL_3.extNeg_involutive hz
    rw [← hinv, th2 ((XREAL_0.def1 _).mpr hnr)]
    exact (XREAL_0.def1 _).mp (XREAL_0.neg_isReal ((XREAL_0.def1 _).mpr hnr))

/-- Redefinition (`SUPINF_2`): `inf X` and `sup X` are `R_eal`. -/
theorem inf_isExtReal_redef (X : TarskiSet.{u}) : XXREAL_0.isExtReal (XXREAL_2.inf X) :=
  XXREAL_2.inf_isExtReal X

theorem sup_isExtReal_redef (X : TarskiSet.{u}) : XXREAL_0.isExtReal (XXREAL_2.sup X) :=
  XXREAL_2.sup_isExtReal X

/-- `SUPINF_2:8` (`Th8`): `sup (X + Y) ≤ sup X + sup Y`. -/
theorem th8 {X Y : TarskiSet.{u}}
    (hX : X ⊆ NUMBERS.ExtREAL) (hY : Y ⊆ NUMBERS.ExtREAL)
    (_hXne : X ≠ ∅) (_hYne : Y ≠ ∅) :
    XXREAL_2.sup (MEMBER_1.extAddSet X Y) ≤ᵉ XXREAL_2.sup X +ᵉ XXREAL_2.sup Y := by
  have hub : XXREAL_2.isUpperBound (MEMBER_1.extAddSet X Y) (XXREAL_2.sup X +ᵉ XXREAL_2.sup Y) := by
    refine (XXREAL_2.def1 XXREAL_3.extAdd_isExtReal).mpr fun z hz => ?_
    obtain ⟨x, y, hx, hy, hxX, hyY, rfl⟩ := mem_extAddSet.mp hz
    exact XXREAL_3.th36 hx (XXREAL_2.sup_isExtReal X) hy (XXREAL_2.sup_isExtReal Y)
      (XXREAL_2.th4 hX hxX) (XXREAL_2.th4 hY hyY)
  exact ((XXREAL_2.def3 (MEMBER_1.extAddSet_isExtRealMembered X Y) (XXREAL_2.sup_isExtReal _)).mp rfl).2
    (XXREAL_2.sup X +ᵉ XXREAL_2.sup Y) hub

/-- `SUPINF_2:9` (`Th9`): `inf X + inf Y ≤ inf (X + Y)`. -/
theorem th9 {X Y : TarskiSet.{u}}
    (hX : X ⊆ NUMBERS.ExtREAL) (hY : Y ⊆ NUMBERS.ExtREAL)
    (_hXne : X ≠ ∅) (_hYne : Y ≠ ∅) :
    XXREAL_2.inf X +ᵉ XXREAL_2.inf Y ≤ᵉ XXREAL_2.inf (MEMBER_1.extAddSet X Y) := by
  have hlb : XXREAL_2.isLowerBound (MEMBER_1.extAddSet X Y) (XXREAL_2.inf X +ᵉ XXREAL_2.inf Y) := by
    refine (XXREAL_2.def2 XXREAL_3.extAdd_isExtReal).mpr fun z hz => ?_
    obtain ⟨x, y, hx, hy, hxX, hyY, rfl⟩ := mem_extAddSet.mp hz
    exact XXREAL_3.th36 (XXREAL_2.inf_isExtReal X) hx (XXREAL_2.inf_isExtReal Y) hy
      (XXREAL_2.th3 hX hxX) (XXREAL_2.th3 hY hyY)
  exact ((XXREAL_2.def4 (MEMBER_1.extAddSet_isExtRealMembered X Y) (XXREAL_2.inf_isExtReal _)).mp rfl).2
    (XXREAL_2.inf X +ᵉ XXREAL_2.inf Y) hlb

/-- `SUPINF_2:10` (`Th10`): Bounded-above specialization of `th8`. -/
theorem th10 {X Y : TarskiSet.{u}}
    (hX : X ⊆ NUMBERS.ExtREAL) (hY : Y ⊆ NUMBERS.ExtREAL)
    (hXne : X ≠ ∅) (hYne : Y ≠ ∅)
    (_hbX : XXREAL_2.isBoundedAbove X) (_hbY : XXREAL_2.isBoundedAbove Y) :
    XXREAL_2.sup (MEMBER_1.extAddSet X Y) ≤ᵉ XXREAL_2.sup X +ᵉ XXREAL_2.sup Y :=
  th8 hX hY hXne hYne

/-- `SUPINF_2:11` (`Th11`): Bounded-below specialization of `th9`. -/
theorem th11 {X Y : TarskiSet.{u}}
    (hX : X ⊆ NUMBERS.ExtREAL) (hY : Y ⊆ NUMBERS.ExtREAL)
    (hXne : X ≠ ∅) (hYne : Y ≠ ∅)
    (_hbX : XXREAL_2.isBoundedBelow X) (_hbY : XXREAL_2.isBoundedBelow Y) :
    XXREAL_2.inf X +ᵉ XXREAL_2.inf Y ≤ᵉ XXREAL_2.inf (MEMBER_1.extAddSet X Y) :=
  th9 hX hY hXne hYne

/-- `SUPINF_2:12` (`Th12`): `a is UpperBound of X ↔ -a is LowerBound of -X`. -/
theorem th12 {X a : TarskiSet.{u}} (hX : X ⊆ NUMBERS.ExtREAL) (_hXne : X ≠ ∅)
    (ha : XXREAL_0.isExtReal a) :
    XXREAL_2.isUpperBound X a ↔ XXREAL_2.isLowerBound (MEMBER_1.extNegSet X) (-ᵉ a) := by
  rw [XXREAL_2.def1 ha, XXREAL_2.def2 XXREAL_3.extNeg_isExtReal]
  constructor
  · intro hub y hy
    have hyE : XXREAL_0.isExtReal y := MEMBER_1.extNegSet_isExtRealMembered y hy
    have hnyX : -ᵉ y ∈ X := (th5 XXREAL_3.extNeg_isExtReal).mpr
      (by rwa [XXREAL_3.extNeg_involutive hyE])
    have hle := hub (-ᵉ y) hnyX
    have h1 := (XXREAL_3.th38 XXREAL_3.extNeg_isExtReal ha).mp hle
    rwa [XXREAL_3.extNeg_involutive hyE] at h1
  · intro hlb x hx
    have hxE : XXREAL_0.isExtReal x := hX x hx
    have hnx : -ᵉ x ∈ MEMBER_1.extNegSet X := (th5 hxE).mp hx
    exact (XXREAL_3.th38 hxE ha).mpr (hlb (-ᵉ x) hnx)

/-- `SUPINF_2:13` (`Th13`): `a is LowerBound of X ↔ -a is UpperBound of -X`. -/
theorem th13 {X a : TarskiSet.{u}} (hX : X ⊆ NUMBERS.ExtREAL) (_hXne : X ≠ ∅)
    (ha : XXREAL_0.isExtReal a) :
    XXREAL_2.isLowerBound X a ↔ XXREAL_2.isUpperBound (MEMBER_1.extNegSet X) (-ᵉ a) := by
  rw [XXREAL_2.def2 ha, XXREAL_2.def1 XXREAL_3.extNeg_isExtReal]
  constructor
  · intro hlb y hy
    have hyE : XXREAL_0.isExtReal y := MEMBER_1.extNegSet_isExtRealMembered y hy
    have hnyX : -ᵉ y ∈ X := (th5 XXREAL_3.extNeg_isExtReal).mpr
      (by rwa [XXREAL_3.extNeg_involutive hyE])
    have hle := hlb (-ᵉ y) hnyX
    have h1 := (XXREAL_3.th38 ha XXREAL_3.extNeg_isExtReal).mp hle
    rwa [XXREAL_3.extNeg_involutive hyE] at h1
  · intro hub x hx
    have hxE : XXREAL_0.isExtReal x := hX x hx
    have hnx : -ᵉ x ∈ MEMBER_1.extNegSet X := (th5 hxE).mp hx
    exact (XXREAL_3.th38 ha hxE).mpr (hub (-ᵉ x) hnx)

/-- `SUPINF_2:14` (`Th14`): `inf (- X) = - sup X`. -/
theorem th14 {X : TarskiSet.{u}} (hX : X ⊆ NUMBERS.ExtREAL) (hXne : X ≠ ∅) :
    XXREAL_2.inf (MEMBER_1.extNegSet X) = -ᵉ (XXREAL_2.sup X) := by
  have hsup := (XXREAL_2.def3 hX (XXREAL_2.sup_isExtReal X)).mp rfl
  refine ((XXREAL_2.def4 MEMBER_1.extNegSet_isExtRealMembered XXREAL_3.extNeg_isExtReal).mpr ⟨?_, ?_⟩).symm
  · exact (th12 hX hXne (XXREAL_2.sup_isExtReal X)).mp hsup.1
  · intro a hlb
    have ha : XXREAL_0.isExtReal a := hlb.1
    have hub : XXREAL_2.isUpperBound X (-ᵉ a) := by
      have h := (th12 (a := -ᵉ a) hX hXne XXREAL_3.extNeg_isExtReal).mpr
      rw [XXREAL_3.extNeg_involutive ha] at h
      exact h hlb
    have h1 := hsup.2 (-ᵉ a) hub
    have h2 := (XXREAL_3.th38 (XXREAL_2.sup_isExtReal X) XXREAL_3.extNeg_isExtReal).mp h1
    rwa [XXREAL_3.extNeg_involutive ha] at h2

/-- `SUPINF_2:15` (`Th15`): `sup (- X) = - inf X`. -/
theorem th15 {X : TarskiSet.{u}} (hX : X ⊆ NUMBERS.ExtREAL) (hXne : X ≠ ∅) :
    XXREAL_2.sup (MEMBER_1.extNegSet X) = -ᵉ (XXREAL_2.inf X) := by
  have hinf := (XXREAL_2.def4 hX (XXREAL_2.inf_isExtReal X)).mp rfl
  refine ((XXREAL_2.def3 MEMBER_1.extNegSet_isExtRealMembered XXREAL_3.extNeg_isExtReal).mpr ⟨?_, ?_⟩).symm
  · exact (th13 hX hXne (XXREAL_2.inf_isExtReal X)).mp hinf.1
  · intro a hub
    have ha : XXREAL_0.isExtReal a := hub.1
    have hlb : XXREAL_2.isLowerBound X (-ᵉ a) := by
      have h := (th13 (a := -ᵉ a) hX hXne XXREAL_3.extNeg_isExtReal).mpr
      rw [XXREAL_3.extNeg_involutive ha] at h
      exact h hub
    have h1 := hinf.2 (-ᵉ a) hlb
    have h2 := (XXREAL_3.th38 XXREAL_3.extNeg_isExtReal (XXREAL_2.inf_isExtReal X)).mp h1
    rwa [XXREAL_3.extNeg_involutive ha] at h2

-- ============================================================================
-- Extended-real-valued Functions: sup F, inf F, F + G, - F, boundedness (Def1–Def7, Th16–Th33)
-- ============================================================================

/-- Redefinition (`SUPINF_2`): `rng F` is a non-empty `Subset of ExtREAL` for `F : Function of X, Y`. -/
theorem rng_isNonEmpty_sub_ExtREAL {X Y F : TarskiSet.{u}}
    (hXne : X ≠ ∅) (hY : Y ⊆ NUMBERS.ExtREAL) (hYne : Y ≠ ∅) (hF : FUNCT_2.isFunctionOf F X Y) :
    RELAT_1.rng F ≠ ∅ ∧ RELAT_1.rng F ⊆ NUMBERS.ExtREAL := by
  obtain ⟨x0, hx0⟩ := exists_mem_of_ne_empty hXne
  have hmem : FUNCT_1.apply F x0 ∈ RELAT_1.rng F :=
    (FUNCT_1.def3 hF.1.1.2).mpr ⟨x0, (funcOf_dom hYne hF).symm ▸ hx0, rfl⟩
  refine ⟨fun h => (XBOOLE_0.empty_iff _).mp (h ▸ hmem),
    XBOOLE_1.th1 (funcOf_rng_sub hF) hY⟩

/-- `SUPINF_2:def 1` (`Def1`): `sup F = sup rng F`. -/
noncomputable def supF (F : TarskiSet.{u}) : TarskiSet.{u} := XXREAL_2.sup (RELAT_1.rng F)

/-- `SUPINF_2:def 2` (`Def2`): `inf F = inf rng F`. -/
noncomputable def infF (F : TarskiSet.{u}) : TarskiSet.{u} := XXREAL_2.inf (RELAT_1.rng F)

theorem def1 (F : TarskiSet.{u}) : supF F = XXREAL_2.sup (RELAT_1.rng F) := rfl
theorem def2 (F : TarskiSet.{u}) : infF F = XXREAL_2.inf (RELAT_1.rng F) := rfl

theorem supF_isExtReal (F : TarskiSet.{u}) : XXREAL_0.isExtReal (supF F) := XXREAL_2.sup_isExtReal _
theorem infF_isExtReal (F : TarskiSet.{u}) : XXREAL_0.isExtReal (infF F) := XXREAL_2.inf_isExtReal _

/-- `SUPINF_2:def 3` (`Def3`): Pointwise sum `F + G` of extended-real functions on `X`. -/
noncomputable def addF (X F G : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda X (fun x => FUNCT_1.apply F x +ᵉ FUNCT_1.apply G x))

theorem def3 {X Y Z F G : TarskiSet.{u}}
    (hY : Y ⊆ NUMBERS.ExtREAL) (hZ : Z ⊆ NUMBERS.ExtREAL)
    (hYne : Y ≠ ∅) (hZne : Z ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F X Y) (hG : FUNCT_2.isFunctionOf G X Z) :
    FUNCT_2.isFunctionOf (addF X F G) X (MEMBER_1.extAddSet Y Z) ∧
    ∀ x, x ∈ X → FUNCT_1.apply (addF X F G) x = FUNCT_1.apply F x +ᵉ FUNCT_1.apply G x := by
  have hspec := Classical.choose_spec
    (FUNCT_1.sch_Lambda X (fun x => FUNCT_1.apply F x +ᵉ FUNCT_1.apply G x))
  obtain ⟨hfun, hdom, happ⟩ := hspec
  have hrng : RELAT_1.rng (addF X F G) ⊆ MEMBER_1.extAddSet Y Z := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hy
    have hxX : x ∈ X := hdom ▸ hx
    rw [happ x hxX]
    exact MEMBER_1.th39 (funcOf_apply_isExtReal hY hYne hF hxX) (funcOf_apply_isExtReal hZ hZne hG hxX)
      (funcOf_apply_mem hYne hF hxX) (funcOf_apply_mem hZne hG hxX)
  have hfunOf : FUNCT_2.isFunctionOf (addF X F G) X (MEMBER_1.extAddSet Y Z) := by
    have h := FUNCT_2.th2 hfun hrng; rwa [hdom] at h
  exact ⟨hfunOf, happ⟩

/-- `SUPINF_2:16` (`Th16`): `rng (F + G) ⊆ rng F + rng G`. -/
theorem th16 {X Y Z F G : TarskiSet.{u}}
    (hY : Y ⊆ NUMBERS.ExtREAL) (hZ : Z ⊆ NUMBERS.ExtREAL)
    (hYne : Y ≠ ∅) (hZne : Z ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F X Y) (hG : FUNCT_2.isFunctionOf G X Z) :
    RELAT_1.rng (addF X F G) ⊆ MEMBER_1.extAddSet (RELAT_1.rng F) (RELAT_1.rng G) := by
  obtain ⟨hFG, happ⟩ := def3 hY hZ hYne hZne hF hG
  have hYZne : MEMBER_1.extAddSet Y Z ≠ ∅ := MEMBER_1.extAddSet_nonempty hY hZ hYne hZne
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hFG.1.1.2).mp hy
  have hxX : x ∈ X := funcOf_dom hYZne hFG ▸ hx
  rw [happ x hxX]
  exact MEMBER_1.th39 (funcOf_apply_isExtReal hY hYne hF hxX) (funcOf_apply_isExtReal hZ hZne hG hxX)
    ((FUNCT_1.def3 hF.1.1.2).mpr ⟨x, (funcOf_dom hYne hF).symm ▸ hxX, rfl⟩)
    ((FUNCT_1.def3 hG.1.1.2).mpr ⟨x, (funcOf_dom hZne hG).symm ▸ hxX, rfl⟩)

/-- `SUPINF_2:17` (`Th17`): `sup (F + G) ≤ sup F + sup G`. -/
theorem th17 {X Y Z F G : TarskiSet.{u}}
    (hXne : X ≠ ∅) (hY : Y ⊆ NUMBERS.ExtREAL) (hZ : Z ⊆ NUMBERS.ExtREAL)
    (hYne : Y ≠ ∅) (hZne : Z ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F X Y) (hG : FUNCT_2.isFunctionOf G X Z) :
    supF (addF X F G) ≤ᵉ supF F +ᵉ supF G := by
  have ⟨hrFne, hrFE⟩ := rng_isNonEmpty_sub_ExtREAL hXne hY hYne hF
  have ⟨hrGne, hrGE⟩ := rng_isNonEmpty_sub_ExtREAL hXne hZ hZne hG
  have hFG := (def3 hY hZ hYne hZne hF hG).1
  have hrFGE : RELAT_1.rng (addF X F G) ⊆ NUMBERS.ExtREAL :=
    XBOOLE_1.th1 (funcOf_rng_sub hFG) (MEMBER_1.extAddSet_isExtRealMembered Y Z)
  exact ext_le_trans (supF_isExtReal _) (XXREAL_2.sup_isExtReal _) XXREAL_3.extAdd_isExtReal
    (XXREAL_2.th59 hrFGE (MEMBER_1.extAddSet_isExtRealMembered _ _) (th16 hY hZ hYne hZne hF hG))
    (th8 hrFE hrGE hrFne hrGne)

/-- `SUPINF_2:18` (`Th18`): `inf F + inf G ≤ inf (F + G)`. -/
theorem th18 {X Y Z F G : TarskiSet.{u}}
    (hXne : X ≠ ∅) (hY : Y ⊆ NUMBERS.ExtREAL) (hZ : Z ⊆ NUMBERS.ExtREAL)
    (hYne : Y ≠ ∅) (hZne : Z ≠ ∅)
    (hF : FUNCT_2.isFunctionOf F X Y) (hG : FUNCT_2.isFunctionOf G X Z) :
    infF F +ᵉ infF G ≤ᵉ infF (addF X F G) := by
  have ⟨hrFne, hrFE⟩ := rng_isNonEmpty_sub_ExtREAL hXne hY hYne hF
  have ⟨hrGne, hrGE⟩ := rng_isNonEmpty_sub_ExtREAL hXne hZ hZne hG
  have hFG := (def3 hY hZ hYne hZne hF hG).1
  have hrFGE : RELAT_1.rng (addF X F G) ⊆ NUMBERS.ExtREAL :=
    XBOOLE_1.th1 (funcOf_rng_sub hFG) (MEMBER_1.extAddSet_isExtRealMembered Y Z)
  exact ext_le_trans XXREAL_3.extAdd_isExtReal (XXREAL_2.inf_isExtReal _) (infF_isExtReal _)
    (th9 hrFE hrGE hrFne hrGne)
    (XXREAL_2.th60 hrFGE (MEMBER_1.extAddSet_isExtRealMembered _ _) (th16 hY hZ hYne hZne hF hG))

/-- `SUPINF_2:def 4` (`Def4`): Pointwise negation `- F` of an extended-real function on `X`. -/
noncomputable def negF (X F : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda X (fun x => -ᵉ (FUNCT_1.apply F x)))

theorem def4 {X Y F : TarskiSet.{u}}
    (hY : Y ⊆ NUMBERS.ExtREAL) (hYne : Y ≠ ∅) (hF : FUNCT_2.isFunctionOf F X Y) :
    FUNCT_2.isFunctionOf (negF X F) X (MEMBER_1.extNegSet Y) ∧
    ∀ x, x ∈ X → FUNCT_1.apply (negF X F) x = -ᵉ (FUNCT_1.apply F x) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda X (fun x => -ᵉ (FUNCT_1.apply F x)))
  obtain ⟨hfun, hdom, happ⟩ := hspec
  have hrng : RELAT_1.rng (negF X F) ⊆ MEMBER_1.extNegSet Y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hy
    have hxX : x ∈ X := hdom ▸ hx
    rw [happ x hxX]
    exact (th5 (funcOf_apply_isExtReal hY hYne hF hxX)).mp (funcOf_apply_mem hYne hF hxX)
  have hfunOf : FUNCT_2.isFunctionOf (negF X F) X (MEMBER_1.extNegSet Y) := by
    have h := FUNCT_2.th2 hfun hrng; rwa [hdom] at h
  exact ⟨hfunOf, happ⟩

/-- `SUPINF_2:19` (`Th19`): `rng (- F) = - rng F`. -/
theorem th19 {X Y F : TarskiSet.{u}}
    (hY : Y ⊆ NUMBERS.ExtREAL) (hYne : Y ≠ ∅) (hF : FUNCT_2.isFunctionOf F X Y) :
    RELAT_1.rng (negF X F) = MEMBER_1.extNegSet (RELAT_1.rng F) := by
  obtain ⟨hnF, happ⟩ := def4 hY hYne hF
  have hnYne : MEMBER_1.extNegSet Y ≠ ∅ := MEMBER_1.extNegSet_nonempty hY hYne
  apply TARSKI.extensionality; intro y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hnF.1.1.2).mp hy
    have hxX : x ∈ X := funcOf_dom hnYne hnF ▸ hx
    rw [happ x hxX]
    exact (th5 (funcOf_apply_isExtReal hY hYne hF hxX)).mp
      ((FUNCT_1.def3 hF.1.1.2).mpr ⟨x, (funcOf_dom hYne hF).symm ▸ hxX, rfl⟩)
  · intro hy
    have hyE : XXREAL_0.isExtReal y := MEMBER_1.extNegSet_isExtRealMembered y hy
    have hny : -ᵉ y ∈ RELAT_1.rng F := (th5 XXREAL_3.extNeg_isExtReal).mpr
      (by rwa [XXREAL_3.extNeg_involutive hyE])
    obtain ⟨x, hx, hfx⟩ := (FUNCT_1.def3 hF.1.1.2).mp hny
    have hxX : x ∈ X := funcOf_dom hYne hF ▸ hx
    refine (FUNCT_1.def3 hnF.1.1.2).mpr ⟨x, (funcOf_dom hnYne hnF).symm ▸ hxX, ?_⟩
    rw [happ x hxX, ← hfx, XXREAL_3.extNeg_involutive hyE]

/-- `SUPINF_2:20` (`Th20`): `inf (- F) = - sup F ∧ sup (- F) = - inf F`. -/
theorem th20 {X Y F : TarskiSet.{u}}
    (hXne : X ≠ ∅) (hY : Y ⊆ NUMBERS.ExtREAL) (hYne : Y ≠ ∅) (hF : FUNCT_2.isFunctionOf F X Y) :
    infF (negF X F) = -ᵉ (supF F) ∧ supF (negF X F) = -ᵉ (infF F) := by
  have ⟨hrFne, hrFE⟩ := rng_isNonEmpty_sub_ExtREAL hXne hY hYne hF
  unfold infF supF
  rw [th19 hY hYne hF]
  exact ⟨th14 hrFE hrFne, th15 hrFE hrFne⟩

/-- `SUPINF_2:def 5` (`Def5`): `F is bounded_above ↔ sup F < +infty`. -/
def isBoundedAbove (F : TarskiSet.{u}) : Prop := supF F <ᵉ XXREAL_0.posInfty

/-- `SUPINF_2:def 6` (`Def6`): `F is bounded_below ↔ -infty < inf F`. -/
def isBoundedBelow (F : TarskiSet.{u}) : Prop := XXREAL_0.negInfty <ᵉ infF F

/-- `SUPINF_2:def 7` (`Def7`): `F is bounded ↔ F is bounded_above ∧ F is bounded_below`. -/
def isBounded (F : TarskiSet.{u}) : Prop := isBoundedAbove F ∧ isBoundedBelow F

theorem def5 (F : TarskiSet.{u}) : isBoundedAbove F ↔ supF F <ᵉ XXREAL_0.posInfty := Iff.rfl
theorem def6 (F : TarskiSet.{u}) : isBoundedBelow F ↔ XXREAL_0.negInfty <ᵉ infF F := Iff.rfl
theorem def7 (F : TarskiSet.{u}) : isBounded F ↔ isBoundedAbove F ∧ isBoundedBelow F := Iff.rfl

/-- Registration (`SUPINF_2`): `bounded ↔ bounded_above ∧ bounded_below`. -/
theorem bounded_iff_above_below (F : TarskiSet.{u}) :
    isBounded F ↔ isBoundedAbove F ∧ isBoundedBelow F := Iff.rfl

/-- `SUPINF_2:21` (`Th21`): `F is bounded ↔ sup F < +infty ∧ -infty < inf F`. -/
theorem th21 (F : TarskiSet.{u}) :
    isBounded F ↔ supF F <ᵉ XXREAL_0.posInfty ∧ XXREAL_0.negInfty <ᵉ infF F := Iff.rfl

/-- `SUPINF_2:22` (`Th22`): `F is bounded_above ↔ - F is bounded_below`. -/
theorem th22 {X Y F : TarskiSet.{u}}
    (hXne : X ≠ ∅) (hY : Y ⊆ NUMBERS.ExtREAL) (hYne : Y ≠ ∅) (hF : FUNCT_2.isFunctionOf F X Y) :
    isBoundedAbove F ↔ isBoundedBelow (negF X F) := by
  unfold isBoundedAbove isBoundedBelow
  rw [(th20 hXne hY hYne hF).1]
  constructor
  · intro h
    have h1 := (XXREAL_3.th38 (supF_isExtReal F) XXREAL_0.posInfty_isExtReal).mp h.1
    rw [XXREAL_3.th6] at h1
    refine ⟨h1, fun heq => h.2 ?_⟩
    have h2 := congrArg XXREAL_3.extNeg heq
    rw [XXREAL_3.th5, XXREAL_3.extNeg_involutive (supF_isExtReal F)] at h2
    exact h2.symm
  · intro h
    have h1 := (XXREAL_3.th38 (supF_isExtReal F) XXREAL_0.posInfty_isExtReal).mpr
      (by rw [XXREAL_3.th6]; exact h.1)
    refine ⟨h1, fun heq => h.2 ?_⟩
    rw [heq, XXREAL_3.th6]

/-- `SUPINF_2:23` (`Th23`): `F is bounded_below ↔ - F is bounded_above`. -/
theorem th23 {X Y F : TarskiSet.{u}}
    (hXne : X ≠ ∅) (hY : Y ⊆ NUMBERS.ExtREAL) (hYne : Y ≠ ∅) (hF : FUNCT_2.isFunctionOf F X Y) :
    isBoundedBelow F ↔ isBoundedAbove (negF X F) := by
  unfold isBoundedBelow isBoundedAbove
  rw [(th20 hXne hY hYne hF).2]
  constructor
  · intro h
    have h1 := (XXREAL_3.th38 XXREAL_0.negInfty_isExtReal (infF_isExtReal F)).mp h.1
    rw [XXREAL_3.th5] at h1
    refine ⟨h1, fun heq => h.2 ?_⟩
    have h2 := congrArg XXREAL_3.extNeg heq
    rw [XXREAL_3.th6, XXREAL_3.extNeg_involutive (infF_isExtReal F)] at h2
    exact h2.symm
  · intro h
    have h1 := (XXREAL_3.th38 XXREAL_0.negInfty_isExtReal (infF_isExtReal F)).mpr
      (by rw [XXREAL_3.th5]; exact h.1)
    refine ⟨h1, fun heq => h.2 ?_⟩
    rw [← heq, XXREAL_3.th5]

/-- `SUPINF_2:24` (`Th24`): `F is bounded ↔ - F is bounded`. -/
theorem th24 {X Y F : TarskiSet.{u}}
    (hXne : X ≠ ∅) (hY : Y ⊆ NUMBERS.ExtREAL) (hYne : Y ≠ ∅) (hF : FUNCT_2.isFunctionOf F X Y) :
    isBounded F ↔ isBounded (negF X F) := by
  unfold isBounded
  rw [th22 hXne hY hYne hF, th23 hXne hY hYne hF]
  exact and_comm

/-- `SUPINF_2:25` (`Th25`): `-infty ≤ F.x ∧ F.x ≤ +infty`. -/
theorem th25 {X Y F x : TarskiSet.{u}}
    (_hY : Y ⊆ NUMBERS.ExtREAL) (_hYne : Y ≠ ∅) (_hF : FUNCT_2.isFunctionOf F X Y) (_hx : x ∈ X) :
    XXREAL_0.negInfty ≤ᵉ FUNCT_1.apply F x ∧ FUNCT_1.apply F x ≤ᵉ XXREAL_0.posInfty :=
  ⟨XXREAL_0.th5 (FUNCT_1.apply F x),
   XXREAL_0.th3 (FUNCT_1.apply F x)⟩

/-- `SUPINF_2:26` (`Th26`): If `Y ⊆ REAL`, then `-infty < F.x ∧ F.x < +infty`. -/
theorem th26 {X Y F x : TarskiSet.{u}}
    (hY : Y ⊆ NUMBERS.REAL) (hYne : Y ≠ ∅) (hF : FUNCT_2.isFunctionOf F X Y) (hx : x ∈ X) :
    XXREAL_0.negInfty <ᵉ FUNCT_1.apply F x ∧ FUNCT_1.apply F x <ᵉ XXREAL_0.posInfty :=
  (real_iff_gt_negInfty_lt_posInfty (NUMBERS.th31 _ (hY _ (funcOf_apply_mem hYne hF hx)))).mp
    (hY _ (funcOf_apply_mem hYne hF hx))

/-- `SUPINF_2:27` (`Th27`): `inf F ≤ F.x ∧ F.x ≤ sup F`. -/
theorem th27 {X Y F x : TarskiSet.{u}}
    (hY : Y ⊆ NUMBERS.ExtREAL) (hYne : Y ≠ ∅) (hF : FUNCT_2.isFunctionOf F X Y) (hx : x ∈ X) :
    infF F ≤ᵉ FUNCT_1.apply F x ∧ FUNCT_1.apply F x ≤ᵉ supF F := by
  have hrFE : RELAT_1.rng F ⊆ NUMBERS.ExtREAL := XBOOLE_1.th1 (funcOf_rng_sub hF) hY
  have hmem : FUNCT_1.apply F x ∈ RELAT_1.rng F :=
    (FUNCT_1.def3 hF.1.1.2).mpr ⟨x, (funcOf_dom hYne hF).symm ▸ hx, rfl⟩
  exact ⟨XXREAL_2.th3 hrFE hmem, XXREAL_2.th4 hrFE hmem⟩

/-- `SUPINF_2:28` (`Th28`): If `Y ⊆ REAL`, then `F is bounded_above ↔ sup F ∈ REAL`. -/
theorem th28 {X Y F : TarskiSet.{u}}
    (hXne : X ≠ ∅) (hY : Y ⊆ NUMBERS.REAL) (hYne : Y ≠ ∅) (hF : FUNCT_2.isFunctionOf F X Y) :
    isBoundedAbove F ↔ supF F ∈ NUMBERS.REAL := by
  have hYE : Y ⊆ NUMBERS.ExtREAL := XBOOLE_1.th1 hY NUMBERS.th31
  obtain ⟨x0, hx0⟩ := exists_mem_of_ne_empty hXne
  have hgt : XXREAL_0.negInfty <ᵉ supF F :=
    ext_lt_of_lt_of_le XXREAL_0.negInfty_isExtReal (funcOf_apply_isExtReal hYE hYne hF hx0) (supF_isExtReal F)
      (th26 hY hYne hF hx0).1 (th27 hYE hYne hF hx0).2
  rw [real_iff_gt_negInfty_lt_posInfty (supF_isExtReal F)]
  exact ⟨fun h => ⟨hgt, h⟩, fun h => h.2⟩

/-- `SUPINF_2:29` (`Th29`): If `Y ⊆ REAL`, then `F is bounded_below ↔ inf F ∈ REAL`. -/
theorem th29 {X Y F : TarskiSet.{u}}
    (hXne : X ≠ ∅) (hY : Y ⊆ NUMBERS.REAL) (hYne : Y ≠ ∅) (hF : FUNCT_2.isFunctionOf F X Y) :
    isBoundedBelow F ↔ infF F ∈ NUMBERS.REAL := by
  have hYE : Y ⊆ NUMBERS.ExtREAL := XBOOLE_1.th1 hY NUMBERS.th31
  obtain ⟨x0, hx0⟩ := exists_mem_of_ne_empty hXne
  have hlt : infF F <ᵉ XXREAL_0.posInfty :=
    ext_lt_of_le_of_lt (infF_isExtReal F) (funcOf_apply_isExtReal hYE hYne hF hx0) XXREAL_0.posInfty_isExtReal
      (th27 hYE hYne hF hx0).1 (th26 hY hYne hF hx0).2
  rw [real_iff_gt_negInfty_lt_posInfty (infF_isExtReal F)]
  exact ⟨fun h => ⟨h, hlt⟩, fun h => h.1⟩

/-- `SUPINF_2:30` (`Th30`): If `Y ⊆ REAL`, then `F is bounded ↔ inf F ∈ REAL ∧ sup F ∈ REAL`. -/
theorem th30 {X Y F : TarskiSet.{u}}
    (hXne : X ≠ ∅) (hY : Y ⊆ NUMBERS.REAL) (hYne : Y ≠ ∅) (hF : FUNCT_2.isFunctionOf F X Y) :
    isBounded F ↔ infF F ∈ NUMBERS.REAL ∧ supF F ∈ NUMBERS.REAL := by
  unfold isBounded
  rw [th28 hXne hY hYne hF, th29 hXne hY hYne hF, and_comm]

/-- `SUPINF_2:31` (`Th31`): Sum of two bounded-above functions is bounded above. -/
theorem th31 {X Y Z F1 F2 : TarskiSet.{u}}
    (hXne : X ≠ ∅) (hY : Y ⊆ NUMBERS.ExtREAL) (hZ : Z ⊆ NUMBERS.ExtREAL)
    (hYne : Y ≠ ∅) (hZne : Z ≠ ∅)
    (hF1 : FUNCT_2.isFunctionOf F1 X Y) (hF2 : FUNCT_2.isFunctionOf F2 X Z)
    (hb1 : isBoundedAbove F1) (hb2 : isBoundedAbove F2) :
    isBoundedAbove (addF X F1 F2) := by
  have hle := th17 hXne hY hZ hYne hZne hF1 hF2
  have hlt : supF F1 +ᵉ supF F2 <ᵉ XXREAL_0.posInfty := by
    have h1 := supF_isExtReal F1; have h2 := supF_isExtReal F2
    rcases XXREAL_0.th14 h1 with hr1 | heq1 | heq1
    · have hr1' := (XREAL_0.def1 _).mpr hr1
      rcases XXREAL_0.th14 h2 with hr2 | heq2 | heq2
      · have hr2' := (XREAL_0.def1 _).mpr hr2
        rw [th1 hr1' hr2']
        exact XXREAL_0.th9 ((XREAL_0.def1 _).mp (XREAL_0.add_isReal hr1' hr2'))
      · exact (hb2.2 heq2).elim
      · rw [heq2, XXREAL_3.extAdd_negInfty_right hb1.2]; exact XXREAL_0.th7
    · exact (hb1.2 heq1).elim
    · rw [heq1, XXREAL_3.extAdd_negInfty_left hb2.2]; exact XXREAL_0.th7
  exact ext_lt_of_le_of_lt (supF_isExtReal _) XXREAL_3.extAdd_isExtReal XXREAL_0.posInfty_isExtReal hle hlt

/-- `SUPINF_2:32` (`Th32`): Sum of two bounded-below functions is bounded below. -/
theorem th32 {X Y Z F1 F2 : TarskiSet.{u}}
    (hXne : X ≠ ∅) (hY : Y ⊆ NUMBERS.ExtREAL) (hZ : Z ⊆ NUMBERS.ExtREAL)
    (hYne : Y ≠ ∅) (hZne : Z ≠ ∅)
    (hF1 : FUNCT_2.isFunctionOf F1 X Y) (hF2 : FUNCT_2.isFunctionOf F2 X Z)
    (hb1 : isBoundedBelow F1) (hb2 : isBoundedBelow F2) :
    isBoundedBelow (addF X F1 F2) := by
  have hle := th18 hXne hY hZ hYne hZne hF1 hF2
  have hlt : XXREAL_0.negInfty <ᵉ infF F1 +ᵉ infF F2 := by
    have h1 := infF_isExtReal F1; have h2 := infF_isExtReal F2
    rcases XXREAL_0.th14 h1 with hr1 | heq1 | heq1
    · have hr1' := (XREAL_0.def1 _).mpr hr1
      rcases XXREAL_0.th14 h2 with hr2 | heq2 | heq2
      · have hr2' := (XREAL_0.def1 _).mpr hr2
        rw [th1 hr1' hr2']
        exact XXREAL_0.th12 ((XREAL_0.def1 _).mp (XREAL_0.add_isReal hr1' hr2'))
      · rw [heq2, XXREAL_3.extAdd_posInfty_right (Ne.symm hb1.2)]; exact XXREAL_0.th7
      · exact (hb2.2 heq2.symm).elim
    · rw [heq1, XXREAL_3.extAdd_posInfty_left (Ne.symm hb2.2)]; exact XXREAL_0.th7
    · exact (hb1.2 heq1.symm).elim
  exact ext_lt_of_lt_of_le XXREAL_0.negInfty_isExtReal XXREAL_3.extAdd_isExtReal (infF_isExtReal _) hlt hle

/-- `SUPINF_2:33` (`Th33`): Sum of two bounded functions is bounded. -/
theorem th33 {X Y Z F1 F2 : TarskiSet.{u}}
    (hXne : X ≠ ∅) (hY : Y ⊆ NUMBERS.ExtREAL) (hZ : Z ⊆ NUMBERS.ExtREAL)
    (hYne : Y ≠ ∅) (hZne : Z ≠ ∅)
    (hF1 : FUNCT_2.isFunctionOf F1 X Y) (hF2 : FUNCT_2.isFunctionOf F2 X Z)
    (hb1 : isBounded F1) (hb2 : isBounded F2) :
    isBounded (addF X F1 F2) :=
  ⟨th31 hXne hY hZ hYne hZne hF1 hF2 hb1.1 hb2.1,
   th32 hXne hY hZ hYne hZne hF1 hF2 hb1.2 hb2.2⟩

-- ============================================================================
-- Countable Subsets, Series of Extended Reals (Th34–Th52, Def8–Def18)
-- ============================================================================

/-- `SUPINF_2:34` (`Th34`): `id NAT` is a one-to-one `Function of NAT, ExtREAL` with `rng (id NAT) = NAT`. -/
theorem th34 :
    FUNCT_2.isFunctionOf (RELAT_1.id (NUMBERS.NAT : TarskiSet.{u})) NUMBERS.NAT NUMBERS.ExtREAL ∧
    FUNCT_1.isOneToOne (RELAT_1.id (NUMBERS.NAT : TarskiSet.{u})) ∧
    (NUMBERS.NAT : TarskiSet.{u}) = RELAT_1.rng (RELAT_1.id NUMBERS.NAT) ∧
    RELAT_1.rng (RELAT_1.id (NUMBERS.NAT : TarskiSet.{u})) ≠ ∅ ∧
    RELAT_1.rng (RELAT_1.id (NUMBERS.NAT : TarskiSet.{u})) ⊆ NUMBERS.ExtREAL := by
  have hfun : FUNCT_1.isFunction (RELAT_1.id (NUMBERS.NAT : TarskiSet.{u})) := FUNCT_1.id_isFunction NUMBERS.NAT
  have hdom : RELAT_1.dom (RELAT_1.id (NUMBERS.NAT : TarskiSet.{u})) = NUMBERS.NAT := (RELAT_1.th45 (X := NUMBERS.NAT)).1
  have hrng : RELAT_1.rng (RELAT_1.id (NUMBERS.NAT : TarskiSet.{u})) = NUMBERS.NAT := (RELAT_1.th45 (X := NUMBERS.NAT)).2
  have hsub : (NUMBERS.NAT : TarskiSet.{u}) ⊆ NUMBERS.ExtREAL := XBOOLE_1.th1 NUMBERS.th19 NUMBERS.th31
  have hfunOf : FUNCT_2.isFunctionOf (RELAT_1.id (NUMBERS.NAT : TarskiSet.{u})) NUMBERS.NAT NUMBERS.ExtREAL := by
    have h := FUNCT_2.th2 hfun (hrng.symm ▸ hsub); rwa [hdom] at h
  have h11 : FUNCT_1.isOneToOne (RELAT_1.id (NUMBERS.NAT : TarskiSet.{u})) :=
    fun x1 x2 hx1 hx2 heq => by
      rw [FUNCT_1.th18 (hdom ▸ hx1), FUNCT_1.th18 (hdom ▸ hx2)] at heq; exact heq
  exact ⟨hfunOf, h11, hrng.symm, hrng.symm ▸ nat_ne_empty, hrng.symm ▸ hsub⟩

/-- `SUPINF_2:def 8` (`Def8`): Compatibility of `countable` for a `Subset of D`:
`IT is countable ↔ IT = ∅ ∨ ∃ F : Function of NAT, D, IT = rng F`. -/
theorem def8 {D IT : TarskiSet.{u}} (hsub : IT ⊆ D) :
    CARD_3.isCountable IT ↔ IT = ∅ ∨ ∃ F, FUNCT_2.isFunctionOf F NUMBERS.NAT D ∧ IT = RELAT_1.rng F := by
  constructor
  · intro hc
    by_cases hne : IT = ∅
    · exact Or.inl hne
    · right
      obtain ⟨x0, hx0⟩ := exists_mem_of_ne_empty hne
      obtain ⟨f, hf, hdomf, hsubf⟩ := (CARD_3.th93 IT).mp hc
      -- Restrict / redirect f : NAT -> rng f so values outside IT map to x0
      haveI : Nonempty TarskiSet.{u} := ⟨∅⟩
      let pick : TarskiSet.{u} → TarskiSet.{u} := fun n =>
        Classical.epsilon (fun y => (FUNCT_1.apply f n ∈ IT ∧ y = FUNCT_1.apply f n) ∨
          (FUNCT_1.apply f n ∉ IT ∧ y = x0))
      let g := Classical.choose (FUNCT_1.sch_Lambda NUMBERS.NAT pick)
      obtain ⟨hgfun, hgdom, hgapp⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda NUMBERS.NAT pick)
      have hgeps : ∀ n, n ∈ NUMBERS.NAT →
          (FUNCT_1.apply f n ∈ IT ∧ FUNCT_1.apply g n = FUNCT_1.apply f n) ∨
          (FUNCT_1.apply f n ∉ IT ∧ FUNCT_1.apply g n = x0) := by
        intro n hn
        rw [hgapp n hn]
        by_cases h : FUNCT_1.apply f n ∈ IT
        · exact Classical.epsilon_spec (p := fun y => (FUNCT_1.apply f n ∈ IT ∧ y = FUNCT_1.apply f n) ∨
            (FUNCT_1.apply f n ∉ IT ∧ y = x0)) ⟨FUNCT_1.apply f n, Or.inl ⟨h, rfl⟩⟩
        · exact Classical.epsilon_spec (p := fun y => (FUNCT_1.apply f n ∈ IT ∧ y = FUNCT_1.apply f n) ∨
            (FUNCT_1.apply f n ∉ IT ∧ y = x0)) ⟨x0, Or.inr ⟨h, rfl⟩⟩
      have hrng_eq : RELAT_1.rng g = IT := by
        apply TARSKI.extensionality; intro y
        constructor
        · intro hy
          obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hgfun.2).mp hy
          rcases hgeps n (hgdom ▸ hn) with ⟨hm, heq⟩ | ⟨_, heq⟩
          · rwa [heq]
          · rwa [heq]
        · intro hy
          obtain ⟨n, hn, hfn⟩ := (FUNCT_1.def3 hf.2).mp (hsubf y hy)
          have hnN : n ∈ NUMBERS.NAT := by change n ∈ ORDINAL1.omega; rwa [← hdomf]
          refine (FUNCT_1.def3 hgfun.2).mpr ⟨n, hgdom.symm ▸ hnN, ?_⟩
          rcases hgeps n hnN with ⟨_, heq⟩ | ⟨hnot, _⟩
          · rw [heq, hfn]
          · exact (hnot (hfn.symm ▸ hy)).elim
      have hfunOf : FUNCT_2.isFunctionOf g NUMBERS.NAT D := by
        have h := FUNCT_2.th2 hgfun (hrng_eq.symm ▸ hsub); rwa [hgdom] at h
      exact ⟨g, hfunOf, hrng_eq.symm⟩
  · rintro (rfl | ⟨F, hF, rfl⟩)
    · rw [CARD_3.def14, CARD_1.th27]; exact XBOOLE_1.th2
    · by_cases hD : D = ∅
      · have hr0 : RELAT_1.rng F = ∅ := XBOOLE_1.th3 (hD ▸ funcOf_rng_sub hF)
        rw [hr0, CARD_3.def14, CARD_1.th27]; exact XBOOLE_1.th2
      · exact (CARD_3.th93 _).mpr ⟨F, hF.1.1, funcOf_dom hD hF, (fun _ h => h)⟩

/-- Registration (`SUPINF_2`): Existence of a countable non-empty `Subset of ExtREAL`. -/
theorem exists_countable_ExtREAL :
    ∃ X : TarskiSet.{u}, X ⊆ NUMBERS.ExtREAL ∧ X ≠ ∅ ∧ CARD_3.isCountable X :=
  ⟨NUMBERS.NAT, XBOOLE_1.th1 NUMBERS.th19 NUMBERS.th31, nat_ne_empty,
   (def8 (XBOOLE_1.th1 NUMBERS.th19 NUMBERS.th31)).mpr (Or.inr ⟨RELAT_1.id (NUMBERS.NAT : TarskiSet.{u}), th34.1, th34.2.2.1⟩)⟩

/-- Mode `Denum_Set_of_R_EAL`: countable non-empty `Subset of ExtREAL`. -/
def isDenumSet (D : TarskiSet.{u}) : Prop :=
  D ⊆ NUMBERS.ExtREAL ∧ D ≠ ∅ ∧ CARD_3.isCountable D

/-- `SUPINF_2:def 9` (`Def9`): `IT is nonnegative` for an ext-real-membered set. -/
def isNonNegative (IT : TarskiSet.{u}) : Prop :=
  ∀ x, XXREAL_0.isExtReal x → x ∈ IT → (∅ : TarskiSet.{u}) ≤ᵉ x

theorem def9 (IT : TarskiSet.{u}) :
    isNonNegative IT ↔ ∀ x, XXREAL_0.isExtReal x → x ∈ IT → (∅ : TarskiSet.{u}) ≤ᵉ x := Iff.rfl

/-- Registration (`SUPINF_2`): Existence of a nonnegative `Denum_Set_of_R_EAL`. -/
theorem exists_nonnegative_DenumSet :
    ∃ D : TarskiSet.{u}, isDenumSet D ∧ isNonNegative D :=
  ⟨NUMBERS.NAT, ⟨XBOOLE_1.th1 NUMBERS.th19 NUMBERS.th31, nat_ne_empty,
    (def8 (XBOOLE_1.th1 NUMBERS.th19 NUMBERS.th31)).mpr (Or.inr ⟨RELAT_1.id (NUMBERS.NAT : TarskiSet.{u}), th34.1, th34.2.2.1⟩)⟩,
   fun _ _ hx => NAT_1.nat_nonneg (mem_NAT_nat hx)⟩

/-- Mode `Pos_Denum_Set_of_R_EAL`: nonnegative `Denum_Set_of_R_EAL`. -/
def isPosDenumSet (D : TarskiSet.{u}) : Prop :=
  isDenumSet D ∧ isNonNegative D

/-- `SUPINF_2:def 10` (`Def10`): Mode `Num of D`: a `Function of NAT, ExtREAL` with `D = rng N`. -/
def isNumOf (D N : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf N NUMBERS.NAT NUMBERS.ExtREAL ∧ D = RELAT_1.rng N

theorem def10 (D N : TarskiSet.{u}) :
    isNumOf D N ↔ FUNCT_2.isFunctionOf N NUMBERS.NAT NUMBERS.ExtREAL ∧ D = RELAT_1.rng N := Iff.rfl

theorem exists_NumOf {D : TarskiSet.{u}} (hD : isDenumSet D) :
    ∃ N, isNumOf D N := by
  rcases (def8 hD.1).mp hD.2.2 with h0 | ⟨F, hF, heq⟩
  · exact (hD.2.1 h0).elim
  · exact ⟨F, hF, heq⟩

/-- `SUPINF_2:def 11` (`Def11`): Partial-sum sequence `Ser(D, N)` (independent of `D`). -/
noncomputable def extOrZero (x : TarskiSet.{u}) : TarskiSet.{u} :=
  @Classical.epsilon TarskiSet.{u} ⟨∅⟩ (fun y => (x ∈ NUMBERS.ExtREAL ∧ y = x) ∨ (x ∉ NUMBERS.ExtREAL ∧ y = ∅))

theorem extOrZero_mem (x : TarskiSet.{u}) : extOrZero x ∈ NUMBERS.ExtREAL := by
  haveI : Nonempty TarskiSet.{u} := ⟨∅⟩
  by_cases h : x ∈ NUMBERS.ExtREAL
  · have hspec := Classical.epsilon_spec
      (p := fun y => (x ∈ NUMBERS.ExtREAL ∧ y = x) ∨ (x ∉ NUMBERS.ExtREAL ∧ y = ∅)) ⟨x, Or.inl ⟨h, rfl⟩⟩
    rcases hspec with ⟨hx, heq⟩ | ⟨hnot, _⟩
    · unfold extOrZero; rw [heq]; exact hx
    · exact (hnot h).elim
  · have hspec := Classical.epsilon_spec
      (p := fun y => (x ∈ NUMBERS.ExtREAL ∧ y = x) ∨ (x ∉ NUMBERS.ExtREAL ∧ y = ∅)) ⟨∅, Or.inr ⟨h, rfl⟩⟩
    rcases hspec with ⟨hx, _⟩ | ⟨_, heq⟩
    · exact (h hx).elim
    · unfold extOrZero; rw [heq]; exact zero_isExtReal

private theorem extOrZero_eq {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.ExtREAL) : extOrZero x = x := by
  haveI : Nonempty TarskiSet.{u} := ⟨∅⟩
  have hspec := Classical.epsilon_spec
    (p := fun y => (x ∈ NUMBERS.ExtREAL ∧ y = x) ∨ (x ∉ NUMBERS.ExtREAL ∧ y = ∅)) ⟨x, Or.inl ⟨hx, rfl⟩⟩
  rcases hspec with ⟨_, heq⟩ | ⟨hnot, _⟩
  · exact heq
  · exact (hnot hx).elim

noncomputable def SerF (N : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (NAT_1.sch_LambdaRecExD extREAL_ne_empty
    (extOrZero_mem (FUNCT_1.apply N (∅ : TarskiSet.{u})))
    (fun n y => y +ᵉ FUNCT_1.apply N (n +ᶜ FUNCT_3.one))
    (fun _ _ _ _ => XXREAL_3.extAdd_isExtReal))

noncomputable def Ser (_D N : TarskiSet.{u}) : TarskiSet.{u} := SerF N

theorem def11 {N : TarskiSet.{u}} (hN : FUNCT_2.isFunctionOf N NUMBERS.NAT NUMBERS.ExtREAL) :
    FUNCT_2.isFunctionOf (SerF N) NUMBERS.NAT NUMBERS.ExtREAL ∧
    FUNCT_1.apply (SerF N) (∅ : TarskiSet.{u}) = FUNCT_1.apply N (∅ : TarskiSet.{u}) ∧
    ∀ n, ORDINAL1.isNatural n →
      FUNCT_1.apply (SerF N) (n +ᶜ FUNCT_3.one) =
        FUNCT_1.apply (SerF N) n +ᵉ FUNCT_1.apply N (n +ᶜ FUNCT_3.one) := by
  have h0mem : FUNCT_1.apply N (∅ : TarskiSet.{u}) ∈ NUMBERS.ExtREAL :=
    funcOf_apply_mem extREAL_ne_empty hN NUMBERS.zero_mem_NAT
  have hspec := Classical.choose_spec (NAT_1.sch_LambdaRecExD extREAL_ne_empty
    (extOrZero_mem (FUNCT_1.apply N (∅ : TarskiSet.{u})))
    (fun n y => y +ᵉ FUNCT_1.apply N (n +ᶜ FUNCT_3.one))
    (fun _ _ _ _ => XXREAL_3.extAdd_isExtReal))
  refine ⟨hspec.1, ?_, hspec.2.2⟩
  exact hspec.2.1.trans (extOrZero_eq h0mem)

/-- `SUPINF_2:35` (`Th35`): For `D : Pos_Denum_Set_of_R_EAL`, `N : Num of D`, `0. ≤ N.n`. -/
theorem th35 {D N n : TarskiSet.{u}} (hD : isPosDenumSet D) (hN : isNumOf D N) (hn : n ∈ NUMBERS.NAT) :
    (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply N n := by
  have hmem : FUNCT_1.apply N n ∈ D := by
    rw [hN.2]
    exact (FUNCT_1.def3 hN.1.1.1.2).mpr ⟨n, (funcOf_dom extREAL_ne_empty hN.1).symm ▸ hn, rfl⟩
  exact hD.2 _ (funcOf_apply_isExtReal ((fun _ h => h)) extREAL_ne_empty hN.1 hn) hmem

/-- `SUPINF_2:36` (`Th36`): `Ser(D, N).n ≤ Ser(D, N).(n+1) ∧ 0. ≤ Ser(D, N).n`. -/
theorem th36 {D N n : TarskiSet.{u}} (hD : isPosDenumSet D) (hN : isNumOf D N) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (Ser D N) n ≤ᵉ FUNCT_1.apply (Ser D N) (n +ᶜ FUNCT_3.one) ∧
    (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply (Ser D N) n := by
  obtain ⟨hSer, h0, hstep⟩ := def11 hN.1
  have hnn : ∀ k, ORDINAL1.isNatural k → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply (SerF N) k := by
    refine NAT_1.sch_NatInd (fun k => (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply (SerF N) k) ?_ ?_
    · rw [h0]; exact th35 hD hN NUMBERS.zero_mem_NAT
    · intro k hk ih
      have hk1 := NAT_1.add_isNatural hk one_isNatural
      rw [hstep k hk]
      have h1 := XXREAL_3.th39 (funcOf_apply_isExtReal ((fun _ h => h)) extREAL_ne_empty hSer (nat_mem_NAT hk))
        (funcOf_apply_isExtReal ((fun _ h => h)) extREAL_ne_empty hN.1 (nat_mem_NAT hk1))
        (th35 hD hN (nat_mem_NAT hk1))
      exact ext_le_trans zero_isExtReal
        (funcOf_apply_isExtReal ((fun _ h => h)) extREAL_ne_empty hSer (nat_mem_NAT hk))
        XXREAL_3.extAdd_isExtReal ih h1
  have hnN := mem_NAT_nat hn
  have hn1 := NAT_1.add_isNatural hnN one_isNatural
  exact ⟨by
      rw [Ser, hstep n hnN]
      exact XXREAL_3.th39
        (funcOf_apply_isExtReal ((fun _ h => h)) extREAL_ne_empty hSer hn)
        (funcOf_apply_isExtReal ((fun _ h => h)) extREAL_ne_empty hN.1 (nat_mem_NAT hn1))
        (th35 hD hN (nat_mem_NAT hn1)),
    hnn n hnN⟩

/-- `SUPINF_2:37` (`Th37`): `Ser(D, N).n ≤ Ser(D, N).(n + m)`. -/
theorem th37 {D N n m : TarskiSet.{u}} (hD : isPosDenumSet D) (hN : isNumOf D N)
    (hn : n ∈ NUMBERS.NAT) (hm : m ∈ NUMBERS.NAT) :
    FUNCT_1.apply (Ser D N) n ≤ᵉ FUNCT_1.apply (Ser D N) (n +ᶜ m) := by
  obtain ⟨hSer, _, _⟩ := def11 hN.1
  have hnN := mem_NAT_nat hn
  refine NAT_1.sch_NatInd (fun k => FUNCT_1.apply (Ser D N) n ≤ᵉ FUNCT_1.apply (Ser D N) (n +ᶜ k)) ?_ ?_ m (mem_NAT_nat hm)
  · rw [add_zero_r (mem_NAT_isReal hn)]
    exact ext_le_refl (funcOf_apply_isExtReal ((fun _ h => h)) extREAL_ne_empty hSer hn)
  · intro k hk ih
    have hnk := NAT_1.add_isNatural hnN hk
    have hnk1 := NAT_1.add_isNatural hnk one_isNatural
    have hassoc : n +ᶜ (k +ᶜ FUNCT_3.one) = (n +ᶜ k) +ᶜ FUNCT_3.one :=
      XCMPLX_1.th1 (XCMPLX_0.real_isComplex (mem_NAT_isReal hn))
        (XCMPLX_0.real_isComplex (mem_NAT_isReal (nat_mem_NAT hk)))
        (XCMPLX_0.real_isComplex (mem_NAT_isReal one_mem_NAT))
    rw [hassoc]
    exact ext_le_trans
      (funcOf_apply_isExtReal ((fun _ h => h)) extREAL_ne_empty hSer hn)
      (funcOf_apply_isExtReal ((fun _ h => h)) extREAL_ne_empty hSer (nat_mem_NAT hnk))
      (funcOf_apply_isExtReal ((fun _ h => h)) extREAL_ne_empty hSer (nat_mem_NAT hnk1))
      ih (th36 hD hN (nat_mem_NAT hnk)).1

/-- `SUPINF_2:def 12` (`Def12`): Mode `Set_of_Series of D`. -/
def isSetOfSeries (D S : TarskiSet.{u}) : Prop :=
  ∃ N, isNumOf D N ∧ S = RELAT_1.rng (Ser D N)

/-- `SUPINF_2:def 13` (`Def13`): `SUM(D, N) = sup (rng Ser(D, N))`. -/
noncomputable def SUM (D N : TarskiSet.{u}) : TarskiSet.{u} :=
  XXREAL_2.sup (RELAT_1.rng (Ser D N))

/-- `SUPINF_2:def 14` (`Def14`): `D is_sumable N ↔ SUM(D, N) ∈ REAL`. -/
def isSumable (D N : TarskiSet.{u}) : Prop := SUM D N ∈ NUMBERS.REAL

/-- `SUPINF_2:38` (`Th38`): For `F : Function of NAT, ExtREAL`, `rng F` is a `Denum_Set_of_R_EAL`. -/
theorem th38 {F : TarskiSet.{u}} (hF : FUNCT_2.isFunctionOf F NUMBERS.NAT NUMBERS.ExtREAL) :
    isDenumSet (RELAT_1.rng F) := by
  have ⟨hne, hsub⟩ := rng_isNonEmpty_sub_ExtREAL nat_ne_empty ((fun _ h => h)) extREAL_ne_empty hF
  exact ⟨hsub, hne, (def8 hsub).mpr (Or.inr ⟨F, hF, rfl⟩)⟩

/-- `SUPINF_2:def 15` (`Def15`): `Ser F` agrees with `Ser(rng F, F)`. -/
theorem def15 (F : TarskiSet.{u}) : SerF F = Ser (RELAT_1.rng F) F := rfl

/-- `SUPINF_2:def 16` (`Def16`): `R is nonnegative ↔ rng R is nonnegative`. -/
def isNonNegativeRel (R : TarskiSet.{u}) : Prop := isNonNegative (RELAT_1.rng R)

theorem def16 (R : TarskiSet.{u}) : isNonNegativeRel R ↔ isNonNegative (RELAT_1.rng R) := Iff.rfl

/-- `SUPINF_2:def 17` (`Def17`): `SUM F = sup (rng (Ser F))`. -/
noncomputable def SUMF (F : TarskiSet.{u}) : TarskiSet.{u} :=
  XXREAL_2.sup (RELAT_1.rng (SerF F))

theorem def17 (F : TarskiSet.{u}) : SUMF F = XXREAL_2.sup (RELAT_1.rng (SerF F)) := rfl

/-- `SUPINF_2:39` (`Th39`): For `F : PartFunc of X, ExtREAL`, `F is nonnegative ↔ ∀ n ∈ X, 0. ≤ F.n`. -/
theorem th39 {X F : TarskiSet.{u}} (hF : PARTFUN1.isPartFunc F X NUMBERS.ExtREAL) :
    isNonNegativeRel F ↔ ∀ n, n ∈ X → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply F n := by
  constructor
  · intro hnn n _
    by_cases hdom : n ∈ RELAT_1.dom F
    · have hmem : FUNCT_1.apply F n ∈ RELAT_1.rng F :=
        (FUNCT_1.def3 hF.1.2).mpr ⟨n, hdom, rfl⟩
      have hE : XXREAL_0.isExtReal (FUNCT_1.apply F n) :=
        (ZFMISC_1.th87.mp (hF.2 _ ((FUNCT_1.th1 hF.1.2).mpr ⟨hdom, rfl⟩))).2
      exact hnn _ hE hmem
    · rw [FUNCT_1.apply_of_not_mem hdom]; exact ext_le_refl zero_isExtReal
  · intro hall y hy hyrng
    obtain ⟨n, hndom, rfl⟩ := (FUNCT_1.def3 hF.1.2).mp hyrng
    have hnX : n ∈ X := (ZFMISC_1.th87.mp (hF.2 _ ((FUNCT_1.th1 hF.1.2).mpr ⟨hndom, rfl⟩))).1
    exact hall n hnX

/-- `SUPINF_2:40` (`Th40`): If `F : Function of NAT, ExtREAL` is nonnegative,
`(Ser F).n ≤ (Ser F).(n+1) ∧ 0. ≤ (Ser F).n`. -/
theorem th40 {F n : TarskiSet.{u}} (hF : FUNCT_2.isFunctionOf F NUMBERS.NAT NUMBERS.ExtREAL)
    (hnn : isNonNegativeRel F) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (SerF F) n ≤ᵉ FUNCT_1.apply (SerF F) (n +ᶜ FUNCT_3.one) ∧
    (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply (SerF F) n :=
  th36 ⟨th38 hF, hnn⟩ ⟨hF, rfl⟩ hn

/-- `SUPINF_2:41` (`Th41`): If `F` is nonnegative, `(Ser F).n ≤ (Ser F).(n + m)`. -/
theorem th41 {F n m : TarskiSet.{u}} (hF : FUNCT_2.isFunctionOf F NUMBERS.NAT NUMBERS.ExtREAL)
    (hnn : isNonNegativeRel F) (hn : n ∈ NUMBERS.NAT) (hm : m ∈ NUMBERS.NAT) :
    FUNCT_1.apply (SerF F) n ≤ᵉ FUNCT_1.apply (SerF F) (n +ᶜ m) :=
  th37 ⟨th38 hF, hnn⟩ ⟨hF, rfl⟩ hn hm

/-- `SUPINF_2:42` (`Th42`): Termwise `F1.n ≤ F2.n` implies `Ser(F1).n ≤ Ser(F2).n`. -/
theorem th42 {F1 F2 : TarskiSet.{u}}
    (hF1 : FUNCT_2.isFunctionOf F1 NUMBERS.NAT NUMBERS.ExtREAL)
    (hF2 : FUNCT_2.isFunctionOf F2 NUMBERS.NAT NUMBERS.ExtREAL)
    (hle : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply F1 n ≤ᵉ FUNCT_1.apply F2 n) :
    ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply (SerF F1) n ≤ᵉ FUNCT_1.apply (SerF F2) n := by
  obtain ⟨hS1, h01, hst1⟩ := def11 hF1
  obtain ⟨hS2, h02, hst2⟩ := def11 hF2
  intro n hn
  refine NAT_1.sch_NatInd (fun k => FUNCT_1.apply (SerF F1) k ≤ᵉ FUNCT_1.apply (SerF F2) k) ?_ ?_ n (mem_NAT_nat hn)
  · rw [h01, h02]; exact hle ∅ NUMBERS.zero_mem_NAT
  · intro k hk ih
    have hk1 := NAT_1.add_isNatural hk one_isNatural
    rw [hst1 k hk, hst2 k hk]
    exact XXREAL_3.th36
      (funcOf_apply_isExtReal ((fun _ h => h)) extREAL_ne_empty hS1 (nat_mem_NAT hk))
      (funcOf_apply_isExtReal ((fun _ h => h)) extREAL_ne_empty hS2 (nat_mem_NAT hk))
      (funcOf_apply_isExtReal ((fun _ h => h)) extREAL_ne_empty hF1 (nat_mem_NAT hk1))
      (funcOf_apply_isExtReal ((fun _ h => h)) extREAL_ne_empty hF2 (nat_mem_NAT hk1))
      ih (hle _ (nat_mem_NAT hk1))

/-- `SUPINF_2:43` (`Th43`): Termwise `F1.n ≤ F2.n` implies `SUM(F1) ≤ SUM(F2)`. -/
theorem th43 {F1 F2 : TarskiSet.{u}}
    (hF1 : FUNCT_2.isFunctionOf F1 NUMBERS.NAT NUMBERS.ExtREAL)
    (hF2 : FUNCT_2.isFunctionOf F2 NUMBERS.NAT NUMBERS.ExtREAL)
    (hle : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply F1 n ≤ᵉ FUNCT_1.apply F2 n) :
    SUMF F1 ≤ᵉ SUMF F2 := by
  have hS1 := (def11 hF1).1; have hS2 := (def11 hF2).1
  have hr1E : RELAT_1.rng (SerF F1) ⊆ NUMBERS.ExtREAL := funcOf_rng_sub hS1
  have hr2E : RELAT_1.rng (SerF F2) ⊆ NUMBERS.ExtREAL := funcOf_rng_sub hS2
  have hub : XXREAL_2.isUpperBound (RELAT_1.rng (SerF F1)) (SUMF F2) := by
    refine (XXREAL_2.def1 (XXREAL_2.sup_isExtReal _)).mpr fun y hy => ?_
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hS1.1.1.2).mp hy
    have hnN : n ∈ NUMBERS.NAT := funcOf_dom extREAL_ne_empty hS1 ▸ hn
    exact ext_le_trans
      (funcOf_apply_isExtReal ((fun _ h => h)) extREAL_ne_empty hS1 hnN)
      (funcOf_apply_isExtReal ((fun _ h => h)) extREAL_ne_empty hS2 hnN)
      (XXREAL_2.sup_isExtReal _)
      (th42 hF1 hF2 hle n hnN)
      (XXREAL_2.th4 hr2E ((FUNCT_1.def3 hS2.1.1.2).mpr ⟨n, (funcOf_dom extREAL_ne_empty hS2).symm ▸ hnN, rfl⟩))
  exact ((XXREAL_2.def3 hr1E (XXREAL_2.sup_isExtReal _)).mp rfl).2 (SUMF F2) hub

/-- `SUPINF_2:44` (`Th44`): Recurrence for `Ser F`. -/
theorem th44 {F : TarskiSet.{u}} (hF : FUNCT_2.isFunctionOf F NUMBERS.NAT NUMBERS.ExtREAL) :
    FUNCT_1.apply (SerF F) (∅ : TarskiSet.{u}) = FUNCT_1.apply F (∅ : TarskiSet.{u}) ∧
    ∀ n, ORDINAL1.isNatural n →
      FUNCT_1.apply (SerF F) (n +ᶜ FUNCT_3.one) =
        FUNCT_1.apply (SerF F) n +ᵉ FUNCT_1.apply F (n +ᶜ FUNCT_3.one) :=
  (def11 hF).2

/-- `SUPINF_2:45` (`Th45`): If `F` is nonnegative and `F.n = +infty` for some `n`, then `SUM F = +infty`. -/
theorem th45 {F : TarskiSet.{u}} (hF : FUNCT_2.isFunctionOf F NUMBERS.NAT NUMBERS.ExtREAL)
    (hnn : isNonNegativeRel F) (hex : ∃ n, n ∈ NUMBERS.NAT ∧ FUNCT_1.apply F n = XXREAL_0.posInfty) :
    SUMF F = XXREAL_0.posInfty := by
  obtain ⟨hS, h0, hstep⟩ := def11 hF
  obtain ⟨n, hn, hFn⟩ := hex
  have hSn_inf : FUNCT_1.apply (SerF F) n = XXREAL_0.posInfty := by
    rcases NAT_1.th6 (mem_NAT_nat hn) with rfl | ⟨k, hk, rfl⟩
    · rw [h0, hFn]
    · rw [hstep k hk, hFn]
      have hge := (th40 hF hnn (nat_mem_NAT hk)).2
      have hSkE := funcOf_apply_isExtReal ((fun _ h => h)) extREAL_ne_empty hS (nat_mem_NAT hk)
      have hne_neg : FUNCT_1.apply (SerF F) k ≠ XXREAL_0.negInfty := by
        intro heq; rw [heq] at hge
        have hlt := XXREAL_0.th12 ((XREAL_0.def1 _).mp zero_isReal)
        exact hlt.2 (ext_le_antisymm XXREAL_0.negInfty_isExtReal zero_isExtReal hlt.1 hge)
      exact XXREAL_3.extAdd_posInfty_right hne_neg
  have hle : XXREAL_0.posInfty ≤ᵉ SUMF F := by
    rw [← hSn_inf]
    exact XXREAL_2.th4 (funcOf_rng_sub hS)
      ((FUNCT_1.def3 hS.1.1.2).mpr ⟨n, (funcOf_dom extREAL_ne_empty hS).symm ▸ hn, rfl⟩)
  exact ext_le_antisymm (XXREAL_2.sup_isExtReal _) XXREAL_0.posInfty_isExtReal
    (XXREAL_0.th3 _) hle

/-- `SUPINF_2:def 18` (`Def18`): `F is summable ↔ SUM F ∈ REAL`. -/
def isSummable (F : TarskiSet.{u}) : Prop := SUMF F ∈ NUMBERS.REAL

theorem def18 (F : TarskiSet.{u}) : isSummable F ↔ SUMF F ∈ NUMBERS.REAL := Iff.rfl

/-- `SUPINF_2:46` (`Th46`): Nonnegative `F` with some `F.n = +infty` is not summable. -/
theorem th46 {F : TarskiSet.{u}} (hF : FUNCT_2.isFunctionOf F NUMBERS.NAT NUMBERS.ExtREAL)
    (hnn : isNonNegativeRel F) (hex : ∃ n, n ∈ NUMBERS.NAT ∧ FUNCT_1.apply F n = XXREAL_0.posInfty) :
    ¬ isSummable F := by
  intro hsum
  unfold isSummable at hsum
  rw [th45 hF hnn hex] at hsum
  exact XXREAL_0.th8 hsum

/-- `SUPINF_2:47` (`Th47`): Comparison test for extended-real series:
if `F1` is nonnegative, `F1 ≤ F2`, and `F2` is summable, then `F1` is summable. -/
theorem th47 {F1 F2 : TarskiSet.{u}}
    (hF1 : FUNCT_2.isFunctionOf F1 NUMBERS.NAT NUMBERS.ExtREAL)
    (hF2 : FUNCT_2.isFunctionOf F2 NUMBERS.NAT NUMBERS.ExtREAL)
    (hnn1 : isNonNegativeRel F1)
    (hle : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply F1 n ≤ᵉ FUNCT_1.apply F2 n)
    (hsum2 : isSummable F2) :
    isSummable F1 := by
  have hS1 := (def11 hF1).1
  have h0le : (∅ : TarskiSet.{u}) ≤ᵉ SUMF F1 :=
    ext_le_trans zero_isExtReal
      (funcOf_apply_isExtReal ((fun _ h => h)) extREAL_ne_empty hS1 NUMBERS.zero_mem_NAT)
      (XXREAL_2.sup_isExtReal _)
      (th40 hF1 hnn1 NUMBERS.zero_mem_NAT).2
      (XXREAL_2.th4 (funcOf_rng_sub hS1)
        ((FUNCT_1.def3 hS1.1.1.2).mpr ⟨∅, (funcOf_dom extREAL_ne_empty hS1).symm ▸ NUMBERS.zero_mem_NAT, rfl⟩))
  have hgt : XXREAL_0.negInfty <ᵉ SUMF F1 :=
    ext_lt_of_lt_of_le XXREAL_0.negInfty_isExtReal zero_isExtReal (XXREAL_2.sup_isExtReal _)
      ((real_iff_gt_negInfty_lt_posInfty zero_isExtReal).mp ((XREAL_0.def1 _).mp zero_isReal)).1 h0le
  have hlt : SUMF F1 <ᵉ XXREAL_0.posInfty :=
    ext_lt_of_le_of_lt (XXREAL_2.sup_isExtReal _) (XXREAL_2.sup_isExtReal _) XXREAL_0.posInfty_isExtReal
      (th43 hF1 hF2 hle)
      ((real_iff_gt_negInfty_lt_posInfty (XXREAL_2.sup_isExtReal _)).mp hsum2).2
  exact (real_iff_gt_negInfty_lt_posInfty (XXREAL_2.sup_isExtReal _)).mpr ⟨hgt, hlt⟩

/-- `SUPINF_2:48` (`Th48`): If `F` is nonnegative and `F.r = 0.` for all `r ≥ n`, then `SUM F = (Ser F).n`. -/
theorem th48 {F n : TarskiSet.{u}} (hF : FUNCT_2.isFunctionOf F NUMBERS.NAT NUMBERS.ExtREAL)
    (hnn : isNonNegativeRel F) (hn : ORDINAL1.isNatural n)
    (hzero : ∀ r, r ∈ NUMBERS.NAT → n ≤ᵉ r → FUNCT_1.apply F r = ∅) :
    SUMF F = FUNCT_1.apply (SerF F) n := by
  obtain ⟨hS, _, hstep⟩ := def11 hF
  have hn_in : n ∈ NUMBERS.NAT := nat_mem_NAT hn
  have hconst : ∀ m, ORDINAL1.isNatural m → FUNCT_1.apply (SerF F) (n +ᶜ m) = FUNCT_1.apply (SerF F) n := by
    refine NAT_1.sch_NatInd (fun m => FUNCT_1.apply (SerF F) (n +ᶜ m) = FUNCT_1.apply (SerF F) n) ?_ ?_
    · rw [add_zero_r (mem_NAT_isReal hn_in)]
    · intro k hk ih
      have hnk := NAT_1.add_isNatural hn hk
      have hnk1 := NAT_1.add_isNatural hnk one_isNatural
      have hassoc : n +ᶜ (k +ᶜ FUNCT_3.one) = (n +ᶜ k) +ᶜ FUNCT_3.one :=
        XCMPLX_1.th1 (XCMPLX_0.real_isComplex (mem_NAT_isReal hn_in))
          (XCMPLX_0.real_isComplex (mem_NAT_isReal (nat_mem_NAT hk)))
          (XCMPLX_0.real_isComplex (mem_NAT_isReal one_mem_NAT))
      have hle_n : n ≤ᵉ (n +ᶜ k) +ᶜ FUNCT_3.one := by
        rw [← hassoc]
        have h := XREAL_1.th7 (mem_NAT_isReal hn_in) (mem_NAT_isReal hn_in)
          zero_isReal (mem_NAT_isReal (nat_mem_NAT (NAT_1.add_isNatural hk one_isNatural)))
          (ext_le_refl (mem_NAT_isExtReal hn_in))
          (NAT_1.nat_nonneg (NAT_1.add_isNatural hk one_isNatural))
        rwa [add_zero_r (mem_NAT_isReal hn_in)] at h
      rw [hassoc, hstep _ hnk, hzero _ (nat_mem_NAT hnk1) hle_n,
          XXREAL_3.th4 (funcOf_apply_isExtReal ((fun _ h => h)) extREAL_ne_empty hS (nat_mem_NAT hnk)), ih]
  have hub : XXREAL_2.isUpperBound (RELAT_1.rng (SerF F)) (FUNCT_1.apply (SerF F) n) := by
    refine (XXREAL_2.def1 (funcOf_apply_isExtReal ((fun _ h => h)) extREAL_ne_empty hS hn_in)).mpr fun y hy => ?_
    obtain ⟨m, hm, rfl⟩ := (FUNCT_1.def3 hS.1.1.2).mp hy
    have hm_in : m ∈ NUMBERS.NAT := funcOf_dom extREAL_ne_empty hS ▸ hm
    rcases ext_total (mem_NAT_isExtReal hm_in) (mem_NAT_isExtReal hn_in) with hmn | hnm
    · obtain ⟨k, hk, heq⟩ := NAT_1.th10 (mem_NAT_nat hm_in) hn hmn
      rw [heq]; exact th41 hF hnn hm_in (nat_mem_NAT hk)
    · obtain ⟨k, hk, heq⟩ := NAT_1.th10 hn (mem_NAT_nat hm_in) hnm
      rw [heq, hconst k hk]
      exact ext_le_refl (funcOf_apply_isExtReal ((fun _ h => h)) extREAL_ne_empty hS hn_in)
  exact (XXREAL_2.th55 (funcOf_rng_sub hS) hub
    ((FUNCT_1.def3 hS.1.1.2).mpr ⟨n, (funcOf_dom extREAL_ne_empty hS).symm ▸ hn_in, rfl⟩)).symm

/-- `SUPINF_2:49` (`Th49`): If `∀ n, F.n ∈ REAL`, then `∀ n, (Ser F).n ∈ REAL`. -/
theorem th49 {F : TarskiSet.{u}} (hF : FUNCT_2.isFunctionOf F NUMBERS.NAT NUMBERS.ExtREAL)
    (hreal : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply F n ∈ NUMBERS.REAL) :
    ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply (SerF F) n ∈ NUMBERS.REAL := by
  obtain ⟨_, h0, hstep⟩ := def11 hF
  intro n hn
  refine NAT_1.sch_NatInd (fun k => FUNCT_1.apply (SerF F) k ∈ NUMBERS.REAL) ?_ ?_ n (mem_NAT_nat hn)
  · rw [h0]; exact hreal ∅ NUMBERS.zero_mem_NAT
  · intro k hk ih
    have hk1 := NAT_1.add_isNatural hk one_isNatural
    rw [hstep k hk, th1 ((XREAL_0.def1 _).mpr ih) ((XREAL_0.def1 _).mpr (hreal _ (nat_mem_NAT hk1)))]
    exact (XREAL_0.def1 _).mp (XREAL_0.add_isReal ((XREAL_0.def1 _).mpr ih) ((XREAL_0.def1 _).mpr (hreal _ (nat_mem_NAT hk1))))

/-- `SUPINF_2:50` (`Th50`): If `F` is nonnegative, `F.k = 0` for `k ≥ n`, and `F.k ≠ +infty` for `k ≤ n`,
then `F` is summable. -/
theorem th50 {F : TarskiSet.{u}} (hF : FUNCT_2.isFunctionOf F NUMBERS.NAT NUMBERS.ExtREAL)
    (hnn : isNonNegativeRel F)
    (hfin : ∃ n, n ∈ NUMBERS.NAT ∧
      (∀ k, k ∈ NUMBERS.NAT → n ≤ᵉ k → FUNCT_1.apply F k = ∅) ∧
      (∀ k, k ∈ NUMBERS.NAT → k ≤ᵉ n → FUNCT_1.apply F k ≠ XXREAL_0.posInfty)) :
    isSummable F := by
  obtain ⟨n, hn, hzero, hneinf⟩ := hfin
  have hall_real : ∀ k, k ∈ NUMBERS.NAT → FUNCT_1.apply F k ∈ NUMBERS.REAL := by
    intro k hk
    have hFkE := funcOf_apply_isExtReal ((fun _ h => h)) extREAL_ne_empty hF hk
    have hge : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply F k :=
      hnn _ hFkE ((FUNCT_1.def3 hF.1.1.2).mpr ⟨k, (funcOf_dom extREAL_ne_empty hF).symm ▸ hk, rfl⟩)
    rcases ext_total (mem_NAT_isExtReal hk) (mem_NAT_isExtReal hn) with hkn | hnk
    · have hgt : XXREAL_0.negInfty <ᵉ FUNCT_1.apply F k :=
        ext_lt_of_lt_of_le XXREAL_0.negInfty_isExtReal zero_isExtReal hFkE
          ((real_iff_gt_negInfty_lt_posInfty zero_isExtReal).mp ((XREAL_0.def1 _).mp zero_isReal)).1 hge
      have hlt : FUNCT_1.apply F k <ᵉ XXREAL_0.posInfty :=
        ⟨XXREAL_0.th3 _, hneinf k hk hkn⟩
      exact (real_iff_gt_negInfty_lt_posInfty hFkE).mpr ⟨hgt, hlt⟩
    · rw [hzero k hk hnk]; exact (XREAL_0.def1 _).mp zero_isReal
  unfold isSummable
  rw [th48 hF hnn (mem_NAT_nat hn) hzero]
  exact th49 hF hall_real n hn

/-- `SUPINF_2:51` (`Th51`): For `F : PartFunc of X, ExtREAL`, `F is nonnegative ↔ ∀ n, 0. ≤ F.n`. -/
theorem th51 {X F : TarskiSet.{u}} (hF : PARTFUN1.isPartFunc F X NUMBERS.ExtREAL) :
    isNonNegativeRel F ↔ ∀ n, (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply F n := by
  constructor
  · intro hnn n
    by_cases hdom : n ∈ RELAT_1.dom F
    · have hmem : FUNCT_1.apply F n ∈ RELAT_1.rng F := (FUNCT_1.def3 hF.1.2).mpr ⟨n, hdom, rfl⟩
      have hE : XXREAL_0.isExtReal (FUNCT_1.apply F n) :=
        (ZFMISC_1.th87.mp (hF.2 _ ((FUNCT_1.th1 hF.1.2).mpr ⟨hdom, rfl⟩))).2
      exact hnn _ hE hmem
    · rw [FUNCT_1.apply_of_not_mem hdom]; exact ext_le_refl zero_isExtReal
  · intro hall
    exact (th39 hF).mpr fun n _ => hall n

/-- `SUPINF_2:52` (`Th52`): For `F : PartFunc of X, ExtREAL`,
if `∀ n ∈ dom F, 0. ≤ F.n`, then `F is nonnegative`. -/
theorem th52 {X F : TarskiSet.{u}} (hF : PARTFUN1.isPartFunc F X NUMBERS.ExtREAL)
    (hdom : ∀ n, n ∈ RELAT_1.dom F → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply F n) :
    isNonNegativeRel F := by
  intro y _ hy
  obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hF.1.2).mp hy
  exact hdom n hn

end SUPINF_2
end
