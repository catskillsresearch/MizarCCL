module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.BINOP_1
public import MizarCCL.CARD_1
public import MizarCCL.FUNCT_5
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.GROUP_1
public import MizarCCL.RLVECT_1
public import MizarCCL.VECTSP_1
public import MizarCCL.FUNCSDOM

@[expose] public section

namespace VECTSP_2

-- ============================================================================
-- Local helpers
-- ============================================================================

private theorem elem_mem {X x : TarskiSet.{u}} (hne : X ≠ (∅ : TarskiSet.{u}))
    (hx : SUBSET_1.isElement x X) : x ∈ X :=
  VECTSP_1.elem_mem hne hx

private theorem mem_elem {X x : TarskiSet.{u}} (hx : x ∈ X) : SUBSET_1.isElement x X :=
  VECTSP_1.mem_elem hx

private theorem num1_nonempty : CARD_1.num1 ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have hm : CARD_1.num0 ∈ CARD_1.num1 := by
    rw [CARD_1.th49]; exact (TARSKI.def1 _ _).mpr rfl
  exact (XBOOLE_0.empty_iff _).mp (h ▸ hm)

private theorem mem_num1_eq {x : TarskiSet.{u}} (hx : x ∈ CARD_1.num1) : x = CARD_1.num0 := by
  rw [CARD_1.th49] at hx
  exact (TARSKI.def1 _ _).mp hx

private theorem isWellUnital_isUnital {L : ALGSTR_0.MultLoopStr.{u}}
    (hwu : VECTSP_1.isWellUnital L) : GROUP_1.isUnital L.toMultMagma :=
  ⟨STRUCT_0.one L.toOneStr, STRUCT_0.one_isElement L.toOneStr, fun x hx => hwu x hx⟩

/-- Mizar `VECTSP_2:Lm1` / `VECTSP_2:27`: if `L` is well-unital, then `1.L = 1_L`. -/
theorem th27 {L : ALGSTR_0.MultLoopStr.{u}} (hwu : VECTSP_1.isWellUnital L) :
    STRUCT_0.one L.toOneStr = GROUP_1.oneG L.toMultMagma :=
  GROUP_1.th4 (isWellUnital_isUnital hwu) (STRUCT_0.one_isElement L.toOneStr)
    (fun h hh => hwu h hh)

private theorem add_cancel_right {R : ALGSTR_0.AddLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative R.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed R)
    (hrc : ALGSTR_0.isRightComplementable R)
    {x y z : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x R.toOneSorted) (hy : STRUCT_0.isElement y R.toOneSorted)
    (hz : STRUCT_0.isElement z R.toOneSorted)
    (h : ALGSTR_0.add R.toAddMagma x z = ALGSTR_0.add R.toAddMagma y z) : x = y :=
  RLVECT_1.th8 hadd hrz hrc hz hx hy (Or.inr h)

private theorem dist_right {L : ALGSTR_0.DoubleLoopStr.{u}} (hd : VECTSP_1.isDistributive L) :
    VECTSP_1.isRightDistributive L :=
  fun x y z hx hy hz => (hd x y z hx hy hz).1

private theorem dist_left {L : ALGSTR_0.DoubleLoopStr.{u}} (hd : VECTSP_1.isDistributive L) :
    VECTSP_1.isLeftDistributive L :=
  fun x y z hx hy hz => (hd x y z hx hy hz).2

-- ============================================================================
-- Section 1: Rings, Integral Domains, and Skew-Fields (Def 1 - Def 3 & Th1 - Th22)
-- ============================================================================

/-- Mizar `VECTSP_2:def 1`: `IT is domRing-like` (no zero divisors). -/
def isDomRingLike (M : ALGSTR_0.MultLoopStr0.{u}) : Prop :=
  ∀ x y, STRUCT_0.isElement x M.toOneSorted → STRUCT_0.isElement y M.toOneSorted →
    ALGSTR_0.mul M.toMultMagma x y = STRUCT_0.zero M.toZeroStr →
    x = STRUCT_0.zero M.toZeroStr ∨ y = STRUCT_0.zero M.toZeroStr

/-- Mizar `VECTSP_2:mode 1`: `comRing = commutative Ring`. -/
def isComRing (R : ALGSTR_0.DoubleLoopStr.{u}) : Prop :=
  GROUP_1.isCommutative R.toMultMagma ∧ FUNCSDOM.isRing R

/-- Mizar `VECTSP_2:mode 2`: `domRing = domRing-like non degenerated comRing`. -/
def isDomRing (R : ALGSTR_0.DoubleLoopStr.{u}) : Prop :=
  isDomRingLike R.toMultLoopStr0 ∧ ¬ STRUCT_0.isDegenerated R.toZeroOneStr ∧ isComRing R

/-- Mizar `VECTSP_2:mode 3`: `Skew-Field = non degenerated almost_left_invertible Ring`. -/
def isSkewField (SF : ALGSTR_0.DoubleLoopStr.{u}) : Prop :=
  ¬ STRUCT_0.isDegenerated SF.toZeroOneStr ∧
  ALGSTR_0.isAlmostLeftInvertible SF.toMultLoopStr0 ∧
  FUNCSDOM.isRing SF

/-- Mizar `VECTSP_2:1`: every Field is a domRing. -/
theorem th1 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F) : isDomRing F := by
  rcases hF with ⟨hne, hadd, hrz, hrc, hab, hcomm, hass, hwu, hdist, hali, hnd⟩
  refine ⟨?_, hnd, hcomm, hne, hab, hadd, hrz, hrc, hass, hwu, hdist⟩
  intro x y hx hy hxy
  by_cases hx0 : x = STRUCT_0.zero F.toZeroStr
  · exact Or.inl hx0
  · right
    rcases hali x hx hx0 with ⟨xi, hxi, hxix⟩
    calc y = ALGSTR_0.mul F.toMultMagma (STRUCT_0.one F.toOneStr) y := (hwu y hy).2.symm
      _ = ALGSTR_0.mul F.toMultMagma (ALGSTR_0.mul F.toMultMagma xi x) y := by rw [hxix]
      _ = ALGSTR_0.mul F.toMultMagma xi (ALGSTR_0.mul F.toMultMagma x y) := hass xi x y hxi hx hy
      _ = ALGSTR_0.mul F.toMultMagma xi (STRUCT_0.zero F.toZeroStr) := by rw [hxy]
      _ = STRUCT_0.zero F.toZeroStr := VECTSP_1.th6 hadd hrz hrc (dist_right hdist) hxi

/-- Mizar `VECTSP_2:2`: `(x + y = z ↔ x = z - y) ∧ (x + y = z ↔ y = z - x)`. -/
theorem th2 {R : ALGSTR_0.AddLoopStr.{u}}
    (hab : RLVECT_1.isAbelian R.toAddMagma)
    (hadd : RLVECT_1.isAddAssociative R.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed R)
    (hrc : ALGSTR_0.isRightComplementable R)
    {x y z : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x R.toOneSorted) (hy : STRUCT_0.isElement y R.toOneSorted)
    (hz : STRUCT_0.isElement z R.toOneSorted) :
    (ALGSTR_0.add R.toAddMagma x y = z ↔ x = ALGSTR_0.sub R z y) ∧
    (ALGSTR_0.add R.toAddMagma x y = z ↔ y = ALGSTR_0.sub R z x) := by
  have hlm : ∀ a b c, STRUCT_0.isElement a R.toOneSorted → STRUCT_0.isElement b R.toOneSorted →
      STRUCT_0.isElement c R.toOneSorted →
      (ALGSTR_0.add R.toAddMagma a b = c ↔ a = ALGSTR_0.sub R c b) := by
    intro a b c ha hb hc
    have hnb := ALGSTR_0.neg_isElement R b
    constructor
    · intro h
      change a = ALGSTR_0.add R.toAddMagma c (ALGSTR_0.neg R b)
      rw [← h, hadd a b _ ha hb hnb, (RLVECT_1.th5 hadd hrz hrc hb).1, hrz a ha]
    · intro h
      rw [h]
      change ALGSTR_0.add R.toAddMagma (ALGSTR_0.add R.toAddMagma c (ALGSTR_0.neg R b)) b = c
      rw [hadd c _ b hc hnb hb, (RLVECT_1.th5 hadd hrz hrc hb).2, hrz c hc]
  exact ⟨hlm x y z hx hy hz,
    ⟨fun h => (hlm y x z hy hx hz).mp ((hab y x hy hx).trans h),
     fun h => (hab x y hx hy).trans ((hlm y x z hy hx hz).mpr h)⟩⟩

/-- Mizar `VECTSP_2:3`: `x = 0.R ↔ -x = 0.R`. -/
theorem th3 {R : ALGSTR_0.AddLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative R.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed R)
    (hrc : ALGSTR_0.isRightComplementable R)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x R.toOneSorted) :
    x = STRUCT_0.zero R.toZeroStr ↔ ALGSTR_0.neg R x = STRUCT_0.zero R.toZeroStr := by
  have h0 := STRUCT_0.zero_isElement R.toZeroStr
  have hnx := ALGSTR_0.neg_isElement R x
  constructor
  · intro h
    rw [h]
    have h1 := (RLVECT_1.th5 hadd hrz hrc h0).2
    rw [hrz _ (ALGSTR_0.neg_isElement R _)] at h1
    exact h1
  · intro h
    have h1 := (RLVECT_1.th5 hadd hrz hrc hx).1
    rw [h, hrz x hx] at h1
    exact h1

/-- Mizar `VECTSP_2:4`: `∃ z, x = y + z ∧ x = z + y`. -/
theorem th4 {R : ALGSTR_0.AddLoopStr.{u}}
    (hab : RLVECT_1.isAbelian R.toAddMagma)
    (hadd : RLVECT_1.isAddAssociative R.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed R)
    (hrc : ALGSTR_0.isRightComplementable R)
    {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x R.toOneSorted) (hy : STRUCT_0.isElement y R.toOneSorted) :
    ∃ z, STRUCT_0.isElement z R.toOneSorted ∧
      x = ALGSTR_0.add R.toAddMagma y z ∧ x = ALGSTR_0.add R.toAddMagma z y := by
  let z := ALGSTR_0.sub R x y
  have hz : STRUCT_0.isElement z R.toOneSorted := ALGSTR_0.sub_isElement R hx
  have hzy : ALGSTR_0.add R.toAddMagma z y = x := ((th2 hab hadd hrz hrc hz hy hx).1).mpr rfl
  exact ⟨z, hz, (hab y z hy hz).symm ▸ hzy.symm, hzy.symm⟩

/-- Mizar `VECTSP_2:5`: `x * y = 1.F → x ≠ 0.F ∧ y ≠ 0.F`. -/
theorem th5 {F : ALGSTR_0.DoubleLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative F.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed F.toAddLoopStr)
    (hrc : ALGSTR_0.isRightComplementable F.toAddLoopStr)
    (hdist : VECTSP_1.isDistributive F)
    (hnd : ¬ STRUCT_0.isDegenerated F.toZeroOneStr)
    {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x F.toOneSorted) (hy : STRUCT_0.isElement y F.toOneSorted)
    (hxy : ALGSTR_0.mul F.toMultMagma x y = STRUCT_0.one F.toOneStr) :
    x ≠ STRUCT_0.zero F.toZeroStr ∧ y ≠ STRUCT_0.zero F.toZeroStr := by
  constructor
  · intro hx0
    rw [hx0, VECTSP_1.th7 hadd hrz hrc (dist_left hdist) hy] at hxy
    exact hnd hxy
  · intro hy0
    rw [hy0, VECTSP_1.th6 hadd hrz hrc (dist_right hdist) hx] at hxy
    exact hnd hxy

/-- Mizar `VECTSP_2:6`: in a skew-field (even without Abelian addition), every non-zero element has a right inverse. -/
theorem th6 {SF : ALGSTR_0.DoubleLoopStr.{u}}
    (hnd : ¬ STRUCT_0.isDegenerated SF.toZeroOneStr)
    (hali : ALGSTR_0.isAlmostLeftInvertible SF.toMultLoopStr0)
    (hass : GROUP_1.isAssociative SF.toMultMagma)
    (hadd : RLVECT_1.isAddAssociative SF.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed SF.toAddLoopStr)
    (hrc : ALGSTR_0.isRightComplementable SF.toAddLoopStr)
    (hwu : VECTSP_1.isWellUnital SF.toMultLoopStr)
    (hdist : VECTSP_1.isDistributive SF)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x SF.toOneSorted)
    (hx0 : x ≠ STRUCT_0.zero SF.toZeroStr) :
    ∃ y, STRUCT_0.isElement y SF.toOneSorted ∧
      ALGSTR_0.mul SF.toMultMagma x y = STRUCT_0.one SF.toOneStr := by
  rcases hali x hx hx0 with ⟨y, hy, hyx⟩
  have hy0 : y ≠ STRUCT_0.zero SF.toZeroStr := (th5 hadd hrz hrc hdist hnd hy hx hyx).1
  rcases hali y hy hy0 with ⟨z, hz, hzy⟩
  refine ⟨y, hy, ?_⟩
  calc ALGSTR_0.mul SF.toMultMagma x y
      = ALGSTR_0.mul SF.toMultMagma (STRUCT_0.one SF.toOneStr) (ALGSTR_0.mul SF.toMultMagma x y) :=
          (hwu _ (ALGSTR_0.mul_isElement SF.toMultMagma hx hy)).2.symm
    _ = ALGSTR_0.mul SF.toMultMagma (ALGSTR_0.mul SF.toMultMagma z y) (ALGSTR_0.mul SF.toMultMagma x y) := by rw [hzy]
    _ = ALGSTR_0.mul SF.toMultMagma z (ALGSTR_0.mul SF.toMultMagma y (ALGSTR_0.mul SF.toMultMagma x y)) :=
          hass z y _ hz hy (ALGSTR_0.mul_isElement SF.toMultMagma hx hy)
    _ = ALGSTR_0.mul SF.toMultMagma z (ALGSTR_0.mul SF.toMultMagma (ALGSTR_0.mul SF.toMultMagma y x) y) := by
          rw [hass y x y hy hx hy]
    _ = ALGSTR_0.mul SF.toMultMagma z (ALGSTR_0.mul SF.toMultMagma (STRUCT_0.one SF.toOneStr) y) := by rw [hyx]
    _ = ALGSTR_0.mul SF.toMultMagma z y := by rw [(hwu y hy).2]
    _ = STRUCT_0.one SF.toOneStr := hzy

/-- Mizar `VECTSP_2:7`: in a skew-field, `y * x = 1.SF → x * y = 1.SF`. -/
theorem th7 {SF : ALGSTR_0.DoubleLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative SF.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed SF.toAddLoopStr)
    (hrc : ALGSTR_0.isRightComplementable SF.toAddLoopStr)
    (hdist : VECTSP_1.isDistributive SF)
    (hnd : ¬ STRUCT_0.isDegenerated SF.toZeroOneStr)
    (hali : ALGSTR_0.isAlmostLeftInvertible SF.toMultLoopStr0)
    (hass : GROUP_1.isAssociative SF.toMultMagma)
    (hwu : VECTSP_1.isWellUnital SF.toMultLoopStr)
    {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x SF.toOneSorted) (hy : STRUCT_0.isElement y SF.toOneSorted)
    (hyx : ALGSTR_0.mul SF.toMultMagma y x = STRUCT_0.one SF.toOneStr) :
    ALGSTR_0.mul SF.toMultMagma x y = STRUCT_0.one SF.toOneStr := by
  have hy0 : y ≠ STRUCT_0.zero SF.toZeroStr := (th5 hadd hrz hrc hdist hnd hy hx hyx).1
  rcases hali y hy hy0 with ⟨z, hz, hzy⟩
  have hzx : z = x := calc
    z = ALGSTR_0.mul SF.toMultMagma z (STRUCT_0.one SF.toOneStr) := (hwu z hz).1.symm
    _ = ALGSTR_0.mul SF.toMultMagma z (ALGSTR_0.mul SF.toMultMagma y x) := by rw [hyx]
    _ = ALGSTR_0.mul SF.toMultMagma (ALGSTR_0.mul SF.toMultMagma z y) x := (hass z y x hz hy hx).symm
    _ = ALGSTR_0.mul SF.toMultMagma (STRUCT_0.one SF.toOneStr) x := by rw [hzy]
    _ = x := (hwu x hx).2
  rw [← hzx]; exact hzy

/-- Mizar `VECTSP_2:8`: left multiplicative cancellation in a skew-field. -/
theorem th8 {SF : ALGSTR_0.DoubleLoopStr.{u}}
    (hali : ALGSTR_0.isAlmostLeftInvertible SF.toMultLoopStr0)
    (hass : GROUP_1.isAssociative SF.toMultMagma)
    (hwu : VECTSP_1.isWellUnital SF.toMultLoopStr)
    {x y z : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x SF.toOneSorted)
    (hy : STRUCT_0.isElement y SF.toOneSorted)
    (hz : STRUCT_0.isElement z SF.toOneSorted)
    (hxy : ALGSTR_0.mul SF.toMultMagma x y = ALGSTR_0.mul SF.toMultMagma x z)
    (hx0 : x ≠ STRUCT_0.zero SF.toZeroStr) : y = z := by
  rcases hali x hx hx0 with ⟨w, hw, hwx⟩
  calc y = ALGSTR_0.mul SF.toMultMagma (STRUCT_0.one SF.toOneStr) y := (hwu y hy).2.symm
    _ = ALGSTR_0.mul SF.toMultMagma (ALGSTR_0.mul SF.toMultMagma w x) y := by rw [hwx]
    _ = ALGSTR_0.mul SF.toMultMagma w (ALGSTR_0.mul SF.toMultMagma x y) := hass w x y hw hx hy
    _ = ALGSTR_0.mul SF.toMultMagma w (ALGSTR_0.mul SF.toMultMagma x z) := by rw [hxy]
    _ = ALGSTR_0.mul SF.toMultMagma (ALGSTR_0.mul SF.toMultMagma w x) z := (hass w x z hw hx hz).symm
    _ = ALGSTR_0.mul SF.toMultMagma (STRUCT_0.one SF.toOneStr) z := by rw [hwx]
    _ = z := (hwu z hz).2

private theorem skew_rightMultCancelable {SF : ALGSTR_0.DoubleLoopStr.{u}} (hSF : isSkewField SF)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x SF.toOneSorted)
    (hx0 : x ≠ STRUCT_0.zero SF.toZeroStr) :
    ALGSTR_0.isRightMultCancelableElem SF.toMultMagma x := by
  rcases hSF with ⟨hnd, hali, _, _, hadd, hrz, hrc, hass, hwu, hdist⟩
  rcases th6 hnd hali hass hadd hrz hrc hwu hdist hx hx0 with ⟨y, hy, hxy⟩
  intro a b ha hb hab
  calc a = ALGSTR_0.mul SF.toMultMagma a (STRUCT_0.one SF.toOneStr) := (hwu a ha).1.symm
    _ = ALGSTR_0.mul SF.toMultMagma a (ALGSTR_0.mul SF.toMultMagma x y) := by rw [hxy]
    _ = ALGSTR_0.mul SF.toMultMagma (ALGSTR_0.mul SF.toMultMagma a x) y := (hass a x y ha hx hy).symm
    _ = ALGSTR_0.mul SF.toMultMagma (ALGSTR_0.mul SF.toMultMagma b x) y := by rw [hab]
    _ = ALGSTR_0.mul SF.toMultMagma b (ALGSTR_0.mul SF.toMultMagma x y) := hass b x y hb hx hy
    _ = ALGSTR_0.mul SF.toMultMagma b (STRUCT_0.one SF.toOneStr) := by rw [hxy]
    _ = b := (hwu b hb).1

/-- Mizar `VECTSP_2:def 2` (compatibility): `x" * x = 1.SF` for `x ≠ 0.SF` in a skew-field. -/
theorem def2 {SF : ALGSTR_0.DoubleLoopStr.{u}} (hSF : isSkewField SF)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x SF.toOneSorted)
    (hx0 : x ≠ STRUCT_0.zero SF.toZeroStr) :
    ALGSTR_0.mul SF.toMultMagma (ALGSTR_0.inv0 SF.toMultLoopStr0 x) x = STRUCT_0.one SF.toOneStr :=
  ALGSTR_0.inv0_spec_of_inv (hSF.2.1 x hx hx0) (skew_rightMultCancelable hSF hx hx0)

/-- Mizar `VECTSP_2:def 3`: `x / y = x * y"`. -/
noncomputable def div (SF : ALGSTR_0.DoubleLoopStr.{u}) (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  ALGSTR_0.mul SF.toMultMagma x (ALGSTR_0.inv0 SF.toMultLoopStr0 y)

theorem div_isElement (SF : ALGSTR_0.DoubleLoopStr.{u}) {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x SF.toOneSorted) :
    STRUCT_0.isElement (div SF x y) SF.toOneSorted :=
  ALGSTR_0.mul_isElement SF.toMultMagma hx (ALGSTR_0.inv0_isElement SF.toMultLoopStr0 y)

/-- Mizar `VECTSP_2:9`: `x ≠ 0.SF → x * x" = 1.SF ∧ x" * x = 1.SF`. -/
theorem th9 {SF : ALGSTR_0.DoubleLoopStr.{u}} (hSF : isSkewField SF)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x SF.toOneSorted)
    (hx0 : x ≠ STRUCT_0.zero SF.toZeroStr) :
    ALGSTR_0.mul SF.toMultMagma x (ALGSTR_0.inv0 SF.toMultLoopStr0 x) = STRUCT_0.one SF.toOneStr ∧
    ALGSTR_0.mul SF.toMultMagma (ALGSTR_0.inv0 SF.toMultLoopStr0 x) x = STRUCT_0.one SF.toOneStr := by
  have h2 := def2 hSF hx hx0
  rcases hSF with ⟨hnd, hali, _, _, hadd, hrz, hrc, hass, hwu, hdist⟩
  exact ⟨th7 hadd hrz hrc hdist hnd hali hass hwu hx (ALGSTR_0.inv0_isElement SF.toMultLoopStr0 x) h2, h2⟩

/-- Mizar `VECTSP_2:10`: `y * x = 1_SF → x = y" ∧ y = x"`. -/
theorem th10 {SF : ALGSTR_0.DoubleLoopStr.{u}} (hSF : isSkewField SF)
    {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x SF.toOneSorted) (hy : STRUCT_0.isElement y SF.toOneSorted)
    (hyx : ALGSTR_0.mul SF.toMultMagma y x = GROUP_1.oneG SF.toMultMagma) :
    x = ALGSTR_0.inv0 SF.toMultLoopStr0 y ∧ y = ALGSTR_0.inv0 SF.toMultLoopStr0 x := by
  rcases hSF with ⟨hnd, hali, hne, hab, hadd, hrz, hrc, hass, hwu, hdist⟩
  have hSF' : isSkewField SF := ⟨hnd, hali, hne, hab, hadd, hrz, hrc, hass, hwu, hdist⟩
  rw [← th27 hwu] at hyx
  have ⟨hy0, hx0⟩ := th5 hadd hrz hrc hdist hnd hy hx hyx
  have hxy : ALGSTR_0.mul SF.toMultMagma x y = STRUCT_0.one SF.toOneStr :=
    th7 hadd hrz hrc hdist hnd hali hass hwu hx hy hyx
  have hxi := ALGSTR_0.inv0_isElement SF.toMultLoopStr0 x
  have hyi := ALGSTR_0.inv0_isElement SF.toMultLoopStr0 y
  constructor
  · exact th8 hali hass hwu hy hx hyi (hyx.trans (th9 hSF' hy hy0).1.symm) hy0
  · exact th8 hali hass hwu hx hy hxi (hxy.trans (th9 hSF' hx hx0).1.symm) hx0

/-- Mizar `VECTSP_2:11`: `x ≠ 0 ∧ y ≠ 0 → x" * y" = (y * x)"`. -/
theorem th11 {SF : ALGSTR_0.DoubleLoopStr.{u}} (hSF : isSkewField SF)
    {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x SF.toOneSorted) (hy : STRUCT_0.isElement y SF.toOneSorted)
    (hx0 : x ≠ STRUCT_0.zero SF.toZeroStr) (hy0 : y ≠ STRUCT_0.zero SF.toZeroStr) :
    ALGSTR_0.mul SF.toMultMagma (ALGSTR_0.inv0 SF.toMultLoopStr0 x) (ALGSTR_0.inv0 SF.toMultLoopStr0 y) =
      ALGSTR_0.inv0 SF.toMultLoopStr0 (ALGSTR_0.mul SF.toMultMagma y x) := by
  have hass := hSF.2.2.2.2.2.2.2.1
  have hwu := hSF.2.2.2.2.2.2.2.2.1
  have hxi := ALGSTR_0.inv0_isElement SF.toMultLoopStr0 x
  have hyi := ALGSTR_0.inv0_isElement SF.toMultLoopStr0 y
  have hprod : ALGSTR_0.mul SF.toMultMagma (ALGSTR_0.mul SF.toMultMagma y x)
      (ALGSTR_0.mul SF.toMultMagma (ALGSTR_0.inv0 SF.toMultLoopStr0 x) (ALGSTR_0.inv0 SF.toMultLoopStr0 y)) =
      GROUP_1.oneG SF.toMultMagma := by
    rw [← th27 hwu,
        hass y x _ hy hx (ALGSTR_0.mul_isElement SF.toMultMagma hxi hyi),
        ← hass x _ _ hx hxi hyi, (th9 hSF hx hx0).1, (hwu _ hyi).2, (th9 hSF hy hy0).1]
  exact (th10 hSF (ALGSTR_0.mul_isElement SF.toMultMagma hxi hyi)
    (ALGSTR_0.mul_isElement SF.toMultMagma hy hx) hprod).1

/-- Mizar `VECTSP_2:12`: `x * y = 0.SF → x = 0.SF ∨ y = 0.SF`. -/
theorem th12 {SF : ALGSTR_0.DoubleLoopStr.{u}} (hSF : isSkewField SF)
    {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x SF.toOneSorted) (hy : STRUCT_0.isElement y SF.toOneSorted)
    (hxy : ALGSTR_0.mul SF.toMultMagma x y = STRUCT_0.zero SF.toZeroStr) :
    x = STRUCT_0.zero SF.toZeroStr ∨ y = STRUCT_0.zero SF.toZeroStr := by
  by_cases hx0 : x = STRUCT_0.zero SF.toZeroStr
  · exact Or.inl hx0
  · right
    rcases hSF with ⟨_, hali, _, _, hadd, hrz, hrc, hass, hwu, hdist⟩
    have h0 := STRUCT_0.zero_isElement SF.toZeroStr
    exact th8 hali hass hwu hx hy h0 (hxy.trans (VECTSP_1.th6 hadd hrz hrc (dist_right hdist) hx).symm) hx0

/-- Mizar `VECTSP_2:13`: `x ≠ 0.SF → x" ≠ 0.SF`. -/
theorem th13 {SF : ALGSTR_0.DoubleLoopStr.{u}} (hSF : isSkewField SF)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x SF.toOneSorted)
    (hx0 : x ≠ STRUCT_0.zero SF.toZeroStr) :
    ALGSTR_0.inv0 SF.toMultLoopStr0 x ≠ STRUCT_0.zero SF.toZeroStr := by
  have h1 := (th9 hSF hx hx0).1
  rcases hSF with ⟨hnd, _, _, _, hadd, hrz, hrc, _, _, hdist⟩
  exact (th5 hadd hrz hrc hdist hnd hx (ALGSTR_0.inv0_isElement SF.toMultLoopStr0 x) h1).2

/-- Mizar `VECTSP_2:14`: `x ≠ 0.SF → x"" = x`. -/
theorem th14 {SF : ALGSTR_0.DoubleLoopStr.{u}} (hSF : isSkewField SF)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x SF.toOneSorted)
    (hx0 : x ≠ STRUCT_0.zero SF.toZeroStr) :
    ALGSTR_0.inv0 SF.toMultLoopStr0 (ALGSTR_0.inv0 SF.toMultLoopStr0 x) = x := by
  have hwu := hSF.2.2.2.2.2.2.2.2.1
  have h1 : ALGSTR_0.mul SF.toMultMagma (ALGSTR_0.inv0 SF.toMultLoopStr0 x) x =
      GROUP_1.oneG SF.toMultMagma := by
    rw [← th27 hwu]; exact (th9 hSF hx hx0).2
  exact (th10 hSF hx (ALGSTR_0.inv0_isElement SF.toMultLoopStr0 x) h1).1.symm

/-- Mizar `VECTSP_2:15`: `x ≠ 0.SF → (1_SF) / x = x" ∧ (1_SF) / x" = x`. -/
theorem th15 {SF : ALGSTR_0.DoubleLoopStr.{u}} (hSF : isSkewField SF)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x SF.toOneSorted)
    (hx0 : x ≠ STRUCT_0.zero SF.toZeroStr) :
    div SF (GROUP_1.oneG SF.toMultMagma) x = ALGSTR_0.inv0 SF.toMultLoopStr0 x ∧
    div SF (GROUP_1.oneG SF.toMultMagma) (ALGSTR_0.inv0 SF.toMultLoopStr0 x) = x := by
  have hwu := hSF.2.2.2.2.2.2.2.2.1
  unfold div
  rw [← th27 hwu]
  exact ⟨(hwu _ (ALGSTR_0.inv0_isElement SF.toMultLoopStr0 x)).2,
         ((hwu _ (ALGSTR_0.inv0_isElement SF.toMultLoopStr0 _)).2).trans (th14 hSF hx hx0)⟩

/-- Mizar `VECTSP_2:16`: `x ≠ 0.SF → x * (1_SF / x) = 1_SF ∧ (1_SF / x) * x = 1_SF`. -/
theorem th16 {SF : ALGSTR_0.DoubleLoopStr.{u}} (hSF : isSkewField SF)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x SF.toOneSorted)
    (hx0 : x ≠ STRUCT_0.zero SF.toZeroStr) :
    ALGSTR_0.mul SF.toMultMagma x (div SF (GROUP_1.oneG SF.toMultMagma) x) = GROUP_1.oneG SF.toMultMagma ∧
    ALGSTR_0.mul SF.toMultMagma (div SF (GROUP_1.oneG SF.toMultMagma) x) x = GROUP_1.oneG SF.toMultMagma := by
  have hwu := hSF.2.2.2.2.2.2.2.2.1
  rw [(th15 hSF hx hx0).1, ← th27 hwu]
  exact th9 hSF hx hx0

/-- Mizar `VECTSP_2:17`: `x ≠ 0.SF → x / x = 1_SF`. -/
theorem th17 {SF : ALGSTR_0.DoubleLoopStr.{u}} (hSF : isSkewField SF)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x SF.toOneSorted)
    (hx0 : x ≠ STRUCT_0.zero SF.toZeroStr) :
    div SF x x = GROUP_1.oneG SF.toMultMagma := by
  rw [← th27 hSF.2.2.2.2.2.2.2.2.1]
  exact (th9 hSF hx hx0).1

/-- Mizar `VECTSP_2:18`: `y ≠ 0 ∧ z ≠ 0 → x / y = (x * z) / (y * z)`. -/
theorem th18 {SF : ALGSTR_0.DoubleLoopStr.{u}} (hSF : isSkewField SF)
    {x y z : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x SF.toOneSorted)
    (hy : STRUCT_0.isElement y SF.toOneSorted)
    (hz : STRUCT_0.isElement z SF.toOneSorted)
    (hy0 : y ≠ STRUCT_0.zero SF.toZeroStr) (hz0 : z ≠ STRUCT_0.zero SF.toZeroStr) :
    div SF x y = div SF (ALGSTR_0.mul SF.toMultMagma x z) (ALGSTR_0.mul SF.toMultMagma y z) := by
  have hass := hSF.2.2.2.2.2.2.2.1
  have hwu := hSF.2.2.2.2.2.2.2.2.1
  have hyi := ALGSTR_0.inv0_isElement SF.toMultLoopStr0 y
  have hzi := ALGSTR_0.inv0_isElement SF.toMultLoopStr0 z
  unfold div
  rw [← th11 hSF hz hy hz0 hy0,
      hass x z _ hx hz (ALGSTR_0.mul_isElement SF.toMultMagma hzi hyi),
      ← hass z _ _ hz hzi hyi, (th9 hSF hz hz0).1, (hwu _ hyi).2]

/-- Mizar `VECTSP_2:19`: `y ≠ 0 → -(x / y) = (-x) / y ∧ x / (-y) = -(x / y)`. -/
theorem th19 {SF : ALGSTR_0.DoubleLoopStr.{u}} (hSF : isSkewField SF)
    {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x SF.toOneSorted) (hy : STRUCT_0.isElement y SF.toOneSorted)
    (hy0 : y ≠ STRUCT_0.zero SF.toZeroStr) :
    ALGSTR_0.neg SF.toAddLoopStr (div SF x y) = div SF (ALGSTR_0.neg SF.toAddLoopStr x) y ∧
    div SF x (ALGSTR_0.neg SF.toAddLoopStr y) = ALGSTR_0.neg SF.toAddLoopStr (div SF x y) := by
  rcases hSF with ⟨hnd, hali, hne, hab, hadd, hrz, hrc, hass, hwu, hdist⟩
  have hSF' : isSkewField SF := ⟨hnd, hali, hne, hab, hadd, hrz, hrc, hass, hwu, hdist⟩
  have hyi := ALGSTR_0.inv0_isElement SF.toMultLoopStr0 y
  have hny := ALGSTR_0.neg_isElement SF.toAddLoopStr y
  have hny0 : ALGSTR_0.neg SF.toAddLoopStr y ≠ STRUCT_0.zero SF.toZeroStr :=
    fun h => hy0 ((th3 hadd hrz hrc hy).mpr h)
  have h1 : ALGSTR_0.neg SF.toAddLoopStr (div SF x y) = div SF (ALGSTR_0.neg SF.toAddLoopStr x) y :=
    (VECTSP_1.th9 hadd hrz hrc (dist_left hdist) hx hyi).symm
  have hinv_neg : ALGSTR_0.inv0 SF.toMultLoopStr0 (ALGSTR_0.neg SF.toAddLoopStr y) =
      ALGSTR_0.neg SF.toAddLoopStr (ALGSTR_0.inv0 SF.toMultLoopStr0 y) := by
    have hprod : ALGSTR_0.mul SF.toMultMagma (ALGSTR_0.neg SF.toAddLoopStr y)
        (ALGSTR_0.neg SF.toAddLoopStr (ALGSTR_0.inv0 SF.toMultLoopStr0 y)) =
        GROUP_1.oneG SF.toMultMagma := by
      rw [← th27 hwu,
          VECTSP_1.th8 hadd hrz hrc (dist_right hdist) hny hyi,
          VECTSP_1.th9 hadd hrz hrc (dist_left hdist) hy hyi,
          RLVECT_1.th17 hadd hrz hrc (ALGSTR_0.mul_isElement SF.toMultMagma hy hyi),
          (th9 hSF' hy hy0).1]
    exact (th10 hSF' (ALGSTR_0.neg_isElement SF.toAddLoopStr _) hny hprod).1.symm
  refine ⟨h1, ?_⟩
  unfold div
  rw [hinv_neg]
  exact VECTSP_1.th8 hadd hrz hrc (dist_right hdist) hx hyi

/-- Mizar `VECTSP_2:20`: `z ≠ 0 → x / z + y / z = (x + y) / z ∧ x / z - y / z = (x - y) / z`. -/
theorem th20 {SF : ALGSTR_0.DoubleLoopStr.{u}} (hSF : isSkewField SF)
    {x y z : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x SF.toOneSorted)
    (hy : STRUCT_0.isElement y SF.toOneSorted)
    (hz : STRUCT_0.isElement z SF.toOneSorted)
    (hz0 : z ≠ STRUCT_0.zero SF.toZeroStr) :
    ALGSTR_0.add SF.toAddMagma (div SF x z) (div SF y z) = div SF (ALGSTR_0.add SF.toAddMagma x y) z ∧
    ALGSTR_0.sub SF.toAddLoopStr (div SF x z) (div SF y z) = div SF (ALGSTR_0.sub SF.toAddLoopStr x y) z := by
  have hdist := hSF.2.2.2.2.2.2.2.2.2
  have hzi := ALGSTR_0.inv0_isElement SF.toMultLoopStr0 z
  have h1 : ALGSTR_0.add SF.toAddMagma (div SF x z) (div SF y z) =
      div SF (ALGSTR_0.add SF.toAddMagma x y) z :=
    (dist_left hdist z (ALGSTR_0.inv0 SF.toMultLoopStr0 z) x |> fun _ =>
      ((hdist (ALGSTR_0.inv0 SF.toMultLoopStr0 z) x y hzi hx hy).2).symm)
  refine ⟨h1, ?_⟩
  change ALGSTR_0.add SF.toAddMagma (div SF x z) (ALGSTR_0.neg SF.toAddLoopStr (div SF y z)) =
         div SF (ALGSTR_0.add SF.toAddMagma x (ALGSTR_0.neg SF.toAddLoopStr y)) z
  rw [(th19 hSF hy hz hz0).1]
  exact ((hdist (ALGSTR_0.inv0 SF.toMultLoopStr0 z) x (ALGSTR_0.neg SF.toAddLoopStr y) hzi hx
    (ALGSTR_0.neg_isElement SF.toAddLoopStr y)).2).symm

/-- Mizar `VECTSP_2:21`: `y ≠ 0 ∧ z ≠ 0 → x / (y / z) = (x * z) / y`. -/
theorem th21 {SF : ALGSTR_0.DoubleLoopStr.{u}} (hSF : isSkewField SF)
    {x y z : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x SF.toOneSorted)
    (hy : STRUCT_0.isElement y SF.toOneSorted)
    (hz : STRUCT_0.isElement z SF.toOneSorted)
    (hy0 : y ≠ STRUCT_0.zero SF.toZeroStr) (hz0 : z ≠ STRUCT_0.zero SF.toZeroStr) :
    div SF x (div SF y z) = div SF (ALGSTR_0.mul SF.toMultMagma x z) y := by
  have hass := hSF.2.2.2.2.2.2.2.1
  have hyi := ALGSTR_0.inv0_isElement SF.toMultLoopStr0 y
  have hzi := ALGSTR_0.inv0_isElement SF.toMultLoopStr0 z
  have hzi0 := th13 hSF hz hz0
  unfold div
  rw [← th11 hSF hzi hy hzi0 hy0, th14 hSF hz hz0, hass x z _ hx hz hyi]

/-- Mizar `VECTSP_2:22`: `y ≠ 0 → (x / y) * y = x`. -/
theorem th22 {SF : ALGSTR_0.DoubleLoopStr.{u}} (hSF : isSkewField SF)
    {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x SF.toOneSorted) (hy : STRUCT_0.isElement y SF.toOneSorted)
    (hy0 : y ≠ STRUCT_0.zero SF.toZeroStr) :
    ALGSTR_0.mul SF.toMultMagma (div SF x y) y = x := by
  have hass := hSF.2.2.2.2.2.2.2.1
  have hwu := hSF.2.2.2.2.2.2.2.2.1
  have hyi := ALGSTR_0.inv0_isElement SF.toMultLoopStr0 y
  unfold div
  rw [hass x _ y hx hyi hy, (th9 hSF hy hy0).2, (hwu x hx).1]

-- ============================================================================
-- Section 2: RightModStr, BiModStr, AbGr, LeftModule, RightModule, BiModule
-- (Structs 1-2, Defs 4-10 & Th23 - Th26)
-- ============================================================================

/-- Mizar `VECTSP_2:struct 1`: `RightModStr over FS`. -/
structure RightModStr (FS : STRUCT_0.OneSorted.{u}) extends ALGSTR_0.AddLoopStr.{u} where
  rmult : TarskiSet.{u}
  rmult_func : FUNCT_2.isFunctionOf rmult (ZFMISC_1.product carrier FS.carrier) carrier

/-- Mizar `VECTSP_2:struct 2`: `BiModStr over FS1, FS2`. -/
structure BiModStr (FS1 FS2 : STRUCT_0.OneSorted.{u})
    extends VECTSP_1.VectSpStr.{u} FS1, RightModStr.{u} FS2

/-- Mizar `VECTSP_2:def 7`: right scalar multiplication `v * x = (the rmult of V).(v, x)`. -/
noncomputable def rmul {R : STRUCT_0.OneSorted.{u}} (V : RightModStr R) (v x : TarskiSet.{u}) :
    TarskiSet.{u} :=
  BINOP_1.apply2 V.rmult v x

theorem rmul_isElement {R : STRUCT_0.OneSorted.{u}} (V : RightModStr R)
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u})) (hVne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {v x : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted) (hx : STRUCT_0.isElement x R) :
    STRUCT_0.isElement (rmul V v x) V.toOneSorted := by
  have hp : TARSKI.pair v x ∈ ZFMISC_1.product V.carrier R.carrier :=
    (ZFMISC_1.def2 _ _ _).mpr ⟨v, x, elem_mem hVne hv, elem_mem hRne hx, rfl⟩
  exact mem_elem (FUNCT_2.th5 V.rmult_func hVne hp)

/-- Mizar `VECTSP_2:def 4`: `AbGr R = addLoopStr (# carrier of R, addF of R, 0.R #)`. -/
def AbGr (R : ALGSTR_0.AddLoopStr.{u}) : ALGSTR_0.AddLoopStr.{u} :=
  { carrier := R.carrier
    ZeroF := R.ZeroF
    zeroF_elem := R.zeroF_elem
    addF := R.addF
    addF_binOp := R.addF_binOp }

/-- Mizar `VECTSP_2:def 5`: `LeftModule R = VectSpStr (# carrier of R, addF of R, 0.R, multF of R #)`. -/
def LeftModule (R : ALGSTR_0.DoubleLoopStr.{u}) : VECTSP_1.VectSpStr R.toOneSorted :=
  { carrier := R.carrier
    ZeroF := R.ZeroF
    zeroF_elem := R.zeroF_elem
    addF := R.addF
    addF_binOp := R.addF_binOp
    lmult := R.multF
    lmult_func := R.multF_binOp }

/-- Mizar `VECTSP_2:def 6`: `RightModule R = RightModStr (# carrier of R, addF of R, 0.R, multF of R #)`. -/
def RightModule (R : ALGSTR_0.DoubleLoopStr.{u}) : RightModStr R.toOneSorted :=
  { carrier := R.carrier
    ZeroF := R.ZeroF
    zeroF_elem := R.zeroF_elem
    addF := R.addF
    addF_binOp := R.addF_binOp
    rmult := R.multF
    rmult_func := R.multF_binOp }

/-- Mizar `VECTSP_2:def 8`: `BiModule(R1, R2) = BiModStr (# 1, op2, op0, pr2(R1, 1), pr1(1, R2) #)`. -/
noncomputable def BiModule (R1 R2 : ALGSTR_0.DoubleLoopStr.{u}) :
    BiModStr R1.toOneSorted R2.toOneSorted :=
  { carrier := CARD_1.num1
    ZeroF := FUNCT_5.op0
    zeroF_elem := ALGSTR_0.TrivialAddLoopStr.zeroF_elem
    addF := FUNCT_5.op2
    addF_binOp := FUNCT_5.op2_isBinOp
    lmult := FUNCT_3.pr2 R1.carrier CARD_1.num1
    lmult_func := FUNCT_3.pr2_isFunctionOf R1.carrier CARD_1.num1
    rmult := FUNCT_3.pr1 CARD_1.num1 R2.carrier
    rmult_func := FUNCT_3.pr1_isFunctionOf CARD_1.num1 R2.carrier }

/-- Mizar `VECTSP_2:23`: `LeftModule R` satisfies all four left-module axioms. -/
theorem th23 {R : ALGSTR_0.DoubleLoopStr.{u}} (hR : FUNCSDOM.isRing R)
    {x y v w : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x R.toOneSorted) (hy : STRUCT_0.isElement y R.toOneSorted)
    (hv : STRUCT_0.isElement v (LeftModule R).toOneSorted)
    (hw : STRUCT_0.isElement w (LeftModule R).toOneSorted) :
    VECTSP_1.smul (LeftModule R) x (ALGSTR_0.add (LeftModule R).toAddMagma v w) =
      ALGSTR_0.add (LeftModule R).toAddMagma
        (VECTSP_1.smul (LeftModule R) x v) (VECTSP_1.smul (LeftModule R) x w) ∧
    VECTSP_1.smul (LeftModule R) (ALGSTR_0.add R.toAddMagma x y) v =
      ALGSTR_0.add (LeftModule R).toAddMagma
        (VECTSP_1.smul (LeftModule R) x v) (VECTSP_1.smul (LeftModule R) y v) ∧
    VECTSP_1.smul (LeftModule R) (ALGSTR_0.mul R.toMultMagma x y) v =
      VECTSP_1.smul (LeftModule R) x (VECTSP_1.smul (LeftModule R) y v) ∧
    VECTSP_1.smul (LeftModule R) (STRUCT_0.one R.toOneStr) v = v := by
  rcases hR with ⟨_, _, _, _, _, hass, hwu, hdist⟩
  exact ⟨(hdist x v w hx hv hw).1, (hdist v x y hv hx hy).2, hass x y v hx hy hv, (hwu v hv).2⟩

/-- Mizar `VECTSP_2:mode 4`: `LeftMod of R`. -/
def isLeftMod {R : ALGSTR_0.DoubleLoopStr.{u}} (V : VECTSP_1.VectSpStr R.toOneSorted) : Prop :=
  V.carrier ≠ (∅ : TarskiSet.{u}) ∧
  RLVECT_1.isAbelian V.toAddMagma ∧
  RLVECT_1.isAddAssociative V.toAddMagma ∧
  RLVECT_1.isRightZeroed V.toAddLoopStr ∧
  ALGSTR_0.isRightComplementable V.toAddLoopStr ∧
  VECTSP_1.isVectorDistributive V ∧
  VECTSP_1.isScalarDistributive V ∧
  VECTSP_1.isScalarAssociative V ∧
  VECTSP_1.isScalarUnital V

theorem LeftModule_isLeftMod {R : ALGSTR_0.DoubleLoopStr.{u}} (hR : FUNCSDOM.isRing R) :
    isLeftMod (LeftModule R) := by
  rcases hR with ⟨hne, hab, hadd, hrz, hrc, hass, hwu, hdist⟩
  exact ⟨hne, hab, hadd, hrz, hrc,
    fun x v w hx hv hw => (hdist x v w hx hv hw).1,
    fun x y v hx hy hv => (hdist v x y hv hx hy).2,
    fun x y v hx hy hv => hass x y v hx hy hv,
    fun v hv => (hwu v hv).2⟩

/-- Mizar `VECTSP_2:24`: `RightModule R` satisfies all four right-module axioms. -/
theorem th24 {R : ALGSTR_0.DoubleLoopStr.{u}} (hR : FUNCSDOM.isRing R)
    {x y v w : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x R.toOneSorted) (hy : STRUCT_0.isElement y R.toOneSorted)
    (hv : STRUCT_0.isElement v (RightModule R).toOneSorted)
    (hw : STRUCT_0.isElement w (RightModule R).toOneSorted) :
    rmul (RightModule R) (ALGSTR_0.add (RightModule R).toAddMagma v w) x =
      ALGSTR_0.add (RightModule R).toAddMagma
        (rmul (RightModule R) v x) (rmul (RightModule R) w x) ∧
    rmul (RightModule R) v (ALGSTR_0.add R.toAddMagma x y) =
      ALGSTR_0.add (RightModule R).toAddMagma
        (rmul (RightModule R) v x) (rmul (RightModule R) v y) ∧
    rmul (RightModule R) v (ALGSTR_0.mul R.toMultMagma y x) =
      rmul (RightModule R) (rmul (RightModule R) v y) x ∧
    rmul (RightModule R) v (GROUP_1.oneG R.toMultMagma) = v := by
  rcases hR with ⟨_, _, _, _, _, hass, hwu, hdist⟩
  refine ⟨(hdist x v w hx hv hw).2, (hdist v x y hv hx hy).1, (hass v y x hv hy hx).symm, ?_⟩
  rw [← th27 hwu]; exact (hwu v hv).1

/-- Mizar `VECTSP_2:def 9`: `IT is RightMod-like`. -/
def isRightModLike {R : ALGSTR_0.DoubleLoopStr.{u}} (V : RightModStr R.toOneSorted) : Prop :=
  ∀ x y v w, STRUCT_0.isElement x R.toOneSorted → STRUCT_0.isElement y R.toOneSorted →
    STRUCT_0.isElement v V.toOneSorted → STRUCT_0.isElement w V.toOneSorted →
    rmul V (ALGSTR_0.add V.toAddMagma v w) x =
      ALGSTR_0.add V.toAddMagma (rmul V v x) (rmul V w x) ∧
    rmul V v (ALGSTR_0.add R.toAddMagma x y) =
      ALGSTR_0.add V.toAddMagma (rmul V v x) (rmul V v y) ∧
    rmul V v (ALGSTR_0.mul R.toMultMagma y x) = rmul V (rmul V v y) x ∧
    rmul V v (GROUP_1.oneG R.toMultMagma) = v

/-- Mizar `VECTSP_2:mode 5`: `RightMod of R`. -/
def isRightMod {R : ALGSTR_0.DoubleLoopStr.{u}} (V : RightModStr R.toOneSorted) : Prop :=
  V.carrier ≠ (∅ : TarskiSet.{u}) ∧
  RLVECT_1.isAbelian V.toAddMagma ∧
  RLVECT_1.isAddAssociative V.toAddMagma ∧
  RLVECT_1.isRightZeroed V.toAddLoopStr ∧
  ALGSTR_0.isRightComplementable V.toAddLoopStr ∧
  isRightModLike V

theorem RightModule_isRightMod {R : ALGSTR_0.DoubleLoopStr.{u}} (hR : FUNCSDOM.isRing R) :
    isRightMod (RightModule R) :=
  ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1,
   fun _ _ _ _ hx hy hv hw => th24 hR hx hy hv hw⟩

/-- Mizar `VECTSP_2:def 10`: `IT is BiMod-like` (`x * (v * p) = (x * v) * p`). -/
def isBiModLike {R1 R2 : ALGSTR_0.DoubleLoopStr.{u}}
    (V : BiModStr R1.toOneSorted R2.toOneSorted) : Prop :=
  ∀ x p v, STRUCT_0.isElement x R1.toOneSorted → STRUCT_0.isElement p R2.toOneSorted →
    STRUCT_0.isElement v V.toOneSorted →
    VECTSP_1.smul V.toVectSpStr x (rmul V.toRightModStr v p) =
      rmul V.toRightModStr (VECTSP_1.smul V.toVectSpStr x v) p

/-- Mizar `VECTSP_2:mode 6`: `BiMod of R1, R2`. -/
def isBiMod {R1 R2 : ALGSTR_0.DoubleLoopStr.{u}}
    (V : BiModStr R1.toOneSorted R2.toOneSorted) : Prop :=
  V.carrier ≠ (∅ : TarskiSet.{u}) ∧
  RLVECT_1.isAbelian V.toAddMagma ∧
  RLVECT_1.isAddAssociative V.toAddMagma ∧
  RLVECT_1.isRightZeroed V.toAddLoopStr ∧
  ALGSTR_0.isRightComplementable V.toAddLoopStr ∧
  isRightModLike V.toRightModStr ∧
  VECTSP_1.isVectorDistributive V.toVectSpStr ∧
  VECTSP_1.isScalarDistributive V.toVectSpStr ∧
  VECTSP_1.isScalarAssociative V.toVectSpStr ∧
  VECTSP_1.isScalarUnital V.toVectSpStr ∧
  isBiModLike V

/-- Mizar `VECTSP_2:25`: characterization of bimodule axioms on `BiModStr over R1, R2`. -/
theorem th25 {R1 R2 : ALGSTR_0.DoubleLoopStr.{u}} (hR1 : FUNCSDOM.isRing R1) (hR2 : FUNCSDOM.isRing R2)
    {V : BiModStr R1.toOneSorted R2.toOneSorted} :
    (∀ x y p q v w, STRUCT_0.isElement x R1.toOneSorted → STRUCT_0.isElement y R1.toOneSorted →
      STRUCT_0.isElement p R2.toOneSorted → STRUCT_0.isElement q R2.toOneSorted →
      STRUCT_0.isElement v V.toOneSorted → STRUCT_0.isElement w V.toOneSorted →
      VECTSP_1.smul V.toVectSpStr x (ALGSTR_0.add V.toAddMagma v w) =
        ALGSTR_0.add V.toAddMagma (VECTSP_1.smul V.toVectSpStr x v) (VECTSP_1.smul V.toVectSpStr x w) ∧
      VECTSP_1.smul V.toVectSpStr (ALGSTR_0.add R1.toAddMagma x y) v =
        ALGSTR_0.add V.toAddMagma (VECTSP_1.smul V.toVectSpStr x v) (VECTSP_1.smul V.toVectSpStr y v) ∧
      VECTSP_1.smul V.toVectSpStr (ALGSTR_0.mul R1.toMultMagma x y) v =
        VECTSP_1.smul V.toVectSpStr x (VECTSP_1.smul V.toVectSpStr y v) ∧
      VECTSP_1.smul V.toVectSpStr (GROUP_1.oneG R1.toMultMagma) v = v ∧
      rmul V.toRightModStr (ALGSTR_0.add V.toAddMagma v w) p =
        ALGSTR_0.add V.toAddMagma (rmul V.toRightModStr v p) (rmul V.toRightModStr w p) ∧
      rmul V.toRightModStr v (ALGSTR_0.add R2.toAddMagma p q) =
        ALGSTR_0.add V.toAddMagma (rmul V.toRightModStr v p) (rmul V.toRightModStr v q) ∧
      rmul V.toRightModStr v (ALGSTR_0.mul R2.toMultMagma q p) =
        rmul V.toRightModStr (rmul V.toRightModStr v q) p ∧
      rmul V.toRightModStr v (GROUP_1.oneG R2.toMultMagma) = v ∧
      VECTSP_1.smul V.toVectSpStr x (rmul V.toRightModStr v p) =
        rmul V.toRightModStr (VECTSP_1.smul V.toVectSpStr x v) p) ↔
    (isRightModLike V.toRightModStr ∧
     VECTSP_1.isVectorDistributive V.toVectSpStr ∧
     VECTSP_1.isScalarDistributive V.toVectSpStr ∧
     VECTSP_1.isScalarAssociative V.toVectSpStr ∧
     VECTSP_1.isScalarUnital V.toVectSpStr ∧
     isBiModLike V) := by
  have h1e := STRUCT_0.one_isElement R1.toOneStr
  have h2e := STRUCT_0.one_isElement R2.toOneStr
  have h1eq := th27 hR1.2.2.2.2.2.2.1
  have _ := hR2.1
  constructor
  · intro hall
    refine ⟨fun p q v w hp hq hv hw => ?_,
            fun x v w hx hv hw => (hall x x _ _ v w hx hx h2e h2e hv hw).1,
            fun x y v hx hy hv => (hall x y _ _ v v hx hy h2e h2e hv hv).2.1,
            fun x y v hx hy hv => (hall x y _ _ v v hx hy h2e h2e hv hv).2.2.1,
            fun v hv => by rw [h1eq]; exact (hall _ _ _ _ v v h1e h1e h2e h2e hv hv).2.2.2.1,
            fun x p v hx hp hv => (hall x x p p v v hx hx hp hp hv hv).2.2.2.2.2.2.2.2⟩
    have h := hall _ _ p q v w h1e h1e hp hq hv hw
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
  · rintro ⟨hrm, hvd, hsd, hsa, hsu, hbm⟩ x y p q v w hx hy hp hq hv hw
    have hr := hrm p q v w hp hq hv hw
    refine ⟨hvd x v w hx hv hw, hsd x y v hx hy hv, hsa x y v hx hy hv, ?_,
            hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, hbm x p v hx hp hv⟩
    rw [← h1eq]; exact hsu v hv

/-- Mizar `VECTSP_2:26`: `BiModule(R1, R2)` is a `BiMod of R1, R2`. -/
theorem th26 {R1 R2 : ALGSTR_0.DoubleLoopStr.{u}} (hR1 : FUNCSDOM.isRing R1) (hR2 : FUNCSDOM.isRing R2) :
    isBiMod (BiModule R1 R2) := by
  have h1ne : CARD_1.num1 ≠ (∅ : TarskiSet.{u}) := num1_nonempty
  have hEq : ∀ a b, STRUCT_0.isElement a (BiModule R1 R2).toOneSorted →
      STRUCT_0.isElement b (BiModule R1 R2).toOneSorted → a = b := fun a b ha hb =>
    (mem_num1_eq (elem_mem h1ne ha)).trans (mem_num1_eq (elem_mem h1ne hb)).symm
  have hsmul : ∀ x v, STRUCT_0.isElement x R1.toOneSorted →
      STRUCT_0.isElement v (BiModule R1 R2).toOneSorted →
      STRUCT_0.isElement (VECTSP_1.smul (BiModule R1 R2).toVectSpStr x v) (BiModule R1 R2).toOneSorted :=
    fun _ _ hx hv => VECTSP_1.smul_isElement (BiModule R1 R2).toVectSpStr hR1.1 h1ne hx hv
  have hrmul : ∀ v p, STRUCT_0.isElement v (BiModule R1 R2).toOneSorted →
      STRUCT_0.isElement p R2.toOneSorted →
      STRUCT_0.isElement (rmul (BiModule R1 R2).toRightModStr v p) (BiModule R1 R2).toOneSorted :=
    fun _ _ hv hp => rmul_isElement (BiModule R1 R2).toRightModStr hR2.1 h1ne hv hp
  have haddE : ∀ v w, STRUCT_0.isElement v (BiModule R1 R2).toOneSorted →
      STRUCT_0.isElement w (BiModule R1 R2).toOneSorted →
      STRUCT_0.isElement (ALGSTR_0.add (BiModule R1 R2).toAddMagma v w) (BiModule R1 R2).toOneSorted :=
    fun _ _ hv hw => ALGSTR_0.add_isElement (BiModule R1 R2).toAddMagma hv hw
  refine ⟨h1ne,
    fun x y hx hy => hEq _ _ (haddE _ _ hx hy) (haddE _ _ hy hx),
    fun x y z hx hy hz => hEq _ _ (haddE _ _ (haddE _ _ hx hy) hz) (haddE _ _ hx (haddE _ _ hy hz)),
    fun x hx => hEq _ _ (haddE _ _ hx (STRUCT_0.zero_isElement _)) hx,
    fun x hx => ⟨x, hx, hEq _ _ (haddE _ _ hx hx) (STRUCT_0.zero_isElement _)⟩,
    fun p q v w hp hq hv hw =>
      ⟨hEq _ _ (hrmul _ _ (haddE _ _ hv hw) hp) (haddE _ _ (hrmul _ _ hv hp) (hrmul _ _ hw hp)),
       hEq _ _ (hrmul _ _ hv (ALGSTR_0.add_isElement R2.toAddMagma hp hq))
         (haddE _ _ (hrmul _ _ hv hp) (hrmul _ _ hv hq)),
       hEq _ _ (hrmul _ _ hv (ALGSTR_0.mul_isElement R2.toMultMagma hq hp))
         (hrmul _ _ (hrmul _ _ hv hq) hp),
       hEq _ _ (hrmul _ _ hv (GROUP_1.oneG_isElement R2.toMultMagma)) hv⟩,
    fun x v w hx hv hw =>
      hEq _ _ (hsmul _ _ hx (haddE _ _ hv hw)) (haddE _ _ (hsmul _ _ hx hv) (hsmul _ _ hx hw)),
    fun x y v hx hy hv =>
      hEq _ _ (hsmul _ _ (ALGSTR_0.add_isElement R1.toAddMagma hx hy) hv)
        (haddE _ _ (hsmul _ _ hx hv) (hsmul _ _ hy hv)),
    fun x y v hx hy hv =>
      hEq _ _ (hsmul _ _ (ALGSTR_0.mul_isElement R1.toMultMagma hx hy) hv)
        (hsmul _ _ hx (hsmul _ _ hy hv)),
    fun v hv => hEq _ _ (hsmul _ _ (STRUCT_0.one_isElement R1.toOneStr) hv) hv,
    fun x p v hx hp hv =>
      hEq _ _ (hsmul _ _ hx (hrmul _ _ hv hp)) (hrmul _ _ (hsmul _ _ hx hv) hp)⟩

-- ============================================================================
-- Section 3: MOD_1 — Ring & Module Arithmetic (Th28 - Th37)
-- ============================================================================

/-- Mizar `VECTSP_2:28`: `a * (-1.K) = -a`. -/
theorem th28 {K : ALGSTR_0.DoubleLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative K.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed K.toAddLoopStr)
    (hrc : ALGSTR_0.isRightComplementable K.toAddLoopStr)
    (hrd : VECTSP_1.isRightDistributive K)
    (hru : VECTSP_1.isRightUnital K.toMultLoopStr)
    {a : TarskiSet.{u}} (ha : STRUCT_0.isElement a K.toOneSorted) :
    ALGSTR_0.mul K.toMultMagma a (ALGSTR_0.neg K.toAddLoopStr (STRUCT_0.one K.toOneStr)) =
      ALGSTR_0.neg K.toAddLoopStr a := by
  have h1 := STRUCT_0.one_isElement K.toOneStr
  rw [VECTSP_1.th8 hadd hrz hrc hrd ha h1, hru a ha]

/-- Mizar `VECTSP_2:29`: `(-1.K) * a = -a`. -/
theorem th29 {K : ALGSTR_0.DoubleLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative K.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed K.toAddLoopStr)
    (hrc : ALGSTR_0.isRightComplementable K.toAddLoopStr)
    (hld : VECTSP_1.isLeftDistributive K)
    (hlu : VECTSP_1.isLeftUnital K.toMultLoopStr)
    {a : TarskiSet.{u}} (ha : STRUCT_0.isElement a K.toOneSorted) :
    ALGSTR_0.mul K.toMultMagma (ALGSTR_0.neg K.toAddLoopStr (STRUCT_0.one K.toOneStr)) a =
      ALGSTR_0.neg K.toAddLoopStr a := by
  have h1 := STRUCT_0.one_isElement K.toOneStr
  rw [VECTSP_1.th9 hadd hrz hrc hld h1 ha, hlu a ha]

/-- Mizar `VECTSP_2:31`: `x ≠ 0.F → x" * (x * v) = v` in a left module over a skew-field. -/
theorem th31 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isSkewField F)
    {V : VECTSP_1.VectSpStr F.toOneSorted}
    (hsa : VECTSP_1.isScalarAssociative V) (hsu : VECTSP_1.isScalarUnital V)
    {x v : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x F.toOneSorted) (hv : STRUCT_0.isElement v V.toOneSorted)
    (hx0 : x ≠ STRUCT_0.zero F.toZeroStr) :
    VECTSP_1.smul V (ALGSTR_0.inv0 F.toMultLoopStr0 x) (VECTSP_1.smul V x v) = v := by
  rw [← hsa _ x v (ALGSTR_0.inv0_isElement F.toMultLoopStr0 x) hx hv,
      (th9 hF hx hx0).2, hsu v hv]

/-- Mizar `VECTSP_2:30`: `x * v = 0.V ↔ x = 0.F ∨ v = 0.V` in a left module over a skew-field. -/
theorem th30 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isSkewField F)
    {V : VECTSP_1.VectSpStr F.toOneSorted} (hVne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hVadd : RLVECT_1.isAddAssociative V.toAddMagma)
    (hVrz : RLVECT_1.isRightZeroed V.toAddLoopStr)
    (hVrc : ALGSTR_0.isRightComplementable V.toAddLoopStr)
    (hvd : VECTSP_1.isVectorDistributive V) (hsd : VECTSP_1.isScalarDistributive V)
    (hsa : VECTSP_1.isScalarAssociative V) (hsu : VECTSP_1.isScalarUnital V)
    {x v : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x F.toOneSorted) (hv : STRUCT_0.isElement v V.toOneSorted) :
    VECTSP_1.smul V x v = STRUCT_0.zero V.toZeroStr ↔
      x = STRUCT_0.zero F.toZeroStr ∨ v = STRUCT_0.zero V.toZeroStr := by
  rcases hF with ⟨hnd, hali, hFne, hFab, hFadd, hFrz, hFrc, hFass, hFwu, hFdist⟩
  have hF' : isSkewField F := ⟨hnd, hali, hFne, hFab, hFadd, hFrz, hFrc, hFass, hFwu, hFdist⟩
  constructor
  · intro hxv
    by_cases hx0 : x = STRUCT_0.zero F.toZeroStr
    · exact Or.inl hx0
    · right
      have h1 := th31 hF' hsa hsu hx hv hx0
      rw [hxv, (VECTSP_1.th14 hFne hFadd hFrz hFrc hVne hVadd hVrz hVrc hvd hsd hsu
        (ALGSTR_0.inv0_isElement F.toMultLoopStr0 x) hv).2.2] at h1
      exact h1.symm
  · rintro (rfl | rfl)
    · exact (VECTSP_1.th14 hFne hFadd hFrz hFrc hVne hVadd hVrz hVrc hvd hsd hsu hx hv).1
    · exact (VECTSP_1.th14 hFne hFadd hFrz hFrc hVne hVadd hVrz hVrc hvd hsd hsu hx hv).2.2

/-- Mizar `VECTSP_2:32`: `v * 0.R = 0.V ∧ v * (-1_R) = -v ∧ 0.V * x = 0.V` in a right module. -/
theorem th32 {R : ALGSTR_0.DoubleLoopStr.{u}} (hR : FUNCSDOM.isRing R)
    {V : RightModStr R.toOneSorted} (hVne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hVadd : RLVECT_1.isAddAssociative V.toAddMagma)
    (hVrz : RLVECT_1.isRightZeroed V.toAddLoopStr)
    (hVrc : ALGSTR_0.isRightComplementable V.toAddLoopStr)
    (hrm : isRightModLike V)
    {x v : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x R.toOneSorted) (hv : STRUCT_0.isElement v V.toOneSorted) :
    rmul V v (STRUCT_0.zero R.toZeroStr) = STRUCT_0.zero V.toZeroStr ∧
    rmul V v (ALGSTR_0.neg R.toAddLoopStr (GROUP_1.oneG R.toMultMagma)) =
      ALGSTR_0.neg V.toAddLoopStr v ∧
    rmul V (STRUCT_0.zero V.toZeroStr) x = STRUCT_0.zero V.toZeroStr := by
  have hR0 := STRUCT_0.zero_isElement R.toZeroStr
  have hV0 := STRUCT_0.zero_isElement V.toZeroStr
  have hR1 := GROUP_1.oneG_isElement R.toMultMagma
  have hRadd := hR.2.2.1
  have hRrz := hR.2.2.2.1
  have hRrc := hR.2.2.2.2.1
  have hv0_eq : rmul V v (STRUCT_0.zero R.toZeroStr) = STRUCT_0.zero V.toZeroStr := by
    have hv0e := rmul_isElement V hR.1 hVne hv hR0
    have hsum : ALGSTR_0.add V.toAddMagma (rmul V v (STRUCT_0.zero R.toZeroStr))
        (rmul V v (STRUCT_0.zero R.toZeroStr)) =
        ALGSTR_0.add V.toAddMagma (STRUCT_0.zero V.toZeroStr)
          (rmul V v (STRUCT_0.zero R.toZeroStr)) := by
      rw [← (hrm _ _ v v hR0 hR0 hv hv).2.1, hRrz _ hR0,
          (RLVECT_1.th4 hVadd hVrz hVrc hv0e).2]
    exact add_cancel_right hVadd hVrz hVrc hv0e hV0 hv0e hsum
  have h0x_eq : rmul V (STRUCT_0.zero V.toZeroStr) x = STRUCT_0.zero V.toZeroStr := by
    have h0xe := rmul_isElement V hR.1 hVne hV0 hx
    have hsum : ALGSTR_0.add V.toAddMagma (rmul V (STRUCT_0.zero V.toZeroStr) x)
        (rmul V (STRUCT_0.zero V.toZeroStr) x) =
        ALGSTR_0.add V.toAddMagma (STRUCT_0.zero V.toZeroStr)
          (rmul V (STRUCT_0.zero V.toZeroStr) x) := by
      rw [← (hrm x x _ _ hx hx hV0 hV0).1, hVrz _ hV0,
          (RLVECT_1.th4 hVadd hVrz hVrc h0xe).2]
    exact add_cancel_right hVadd hVrz hVrc h0xe hV0 h0xe hsum
  have hneg_eq : rmul V v (ALGSTR_0.neg R.toAddLoopStr (GROUP_1.oneG R.toMultMagma)) =
      ALGSTR_0.neg V.toAddLoopStr v := by
    have hn1 := ALGSTR_0.neg_isElement R.toAddLoopStr (GROUP_1.oneG R.toMultMagma)
    have hvn1e := rmul_isElement V hR.1 hVne hv hn1
    have hsum : ALGSTR_0.add V.toAddMagma v
        (rmul V v (ALGSTR_0.neg R.toAddLoopStr (GROUP_1.oneG R.toMultMagma))) =
        STRUCT_0.zero V.toZeroStr := by
      calc ALGSTR_0.add V.toAddMagma v
            (rmul V v (ALGSTR_0.neg R.toAddLoopStr (GROUP_1.oneG R.toMultMagma)))
          = ALGSTR_0.add V.toAddMagma (rmul V v (GROUP_1.oneG R.toMultMagma))
              (rmul V v (ALGSTR_0.neg R.toAddLoopStr (GROUP_1.oneG R.toMultMagma))) := by
              rw [(hrm _ _ v v hR1 hR1 hv hv).2.2.2]
        _ = rmul V v (ALGSTR_0.add R.toAddMagma (GROUP_1.oneG R.toMultMagma)
              (ALGSTR_0.neg R.toAddLoopStr (GROUP_1.oneG R.toMultMagma))) :=
              ((hrm _ _ v v hR1 hn1 hv hv).2.1).symm
        _ = rmul V v (STRUCT_0.zero R.toZeroStr) := by rw [(RLVECT_1.th5 hRadd hRrz hRrc hR1).1]
        _ = STRUCT_0.zero V.toZeroStr := hv0_eq
    have hcancel : ALGSTR_0.add V.toAddMagma v
        (rmul V v (ALGSTR_0.neg R.toAddLoopStr (GROUP_1.oneG R.toMultMagma))) =
        ALGSTR_0.add V.toAddMagma v (ALGSTR_0.neg V.toAddLoopStr v) :=
      hsum.trans (RLVECT_1.th5 hVadd hVrz hVrc hv).1.symm
    exact RLVECT_1.th8 hVadd hVrz hVrc hv hvn1e (ALGSTR_0.neg_isElement V.toAddLoopStr v) (Or.inl hcancel)
  exact ⟨hv0_eq, hneg_eq, h0x_eq⟩

/-- Mizar `VECTSP_2:33`: `-(v * x) = v * (-x) ∧ w - v * x = w + v * (-x)`. -/
theorem th33 {R : ALGSTR_0.DoubleLoopStr.{u}} (hR : FUNCSDOM.isRing R)
    {V : RightModStr R.toOneSorted} (hVne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hVadd : RLVECT_1.isAddAssociative V.toAddMagma)
    (hVrz : RLVECT_1.isRightZeroed V.toAddLoopStr)
    (hVrc : ALGSTR_0.isRightComplementable V.toAddLoopStr)
    (hrm : isRightModLike V)
    {x v w : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x R.toOneSorted)
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (_hw : STRUCT_0.isElement w V.toOneSorted) :
    ALGSTR_0.neg V.toAddLoopStr (rmul V v x) = rmul V v (ALGSTR_0.neg R.toAddLoopStr x) ∧
    ALGSTR_0.sub V.toAddLoopStr w (rmul V v x) =
      ALGSTR_0.add V.toAddMagma w (rmul V v (ALGSTR_0.neg R.toAddLoopStr x)) := by
  have hnx := ALGSTR_0.neg_isElement R.toAddLoopStr x
  have hvxe := rmul_isElement V hR.1 hVne hv hx
  have hvnxe := rmul_isElement V hR.1 hVne hv hnx
  have hsum : ALGSTR_0.add V.toAddMagma (rmul V v x) (rmul V v (ALGSTR_0.neg R.toAddLoopStr x)) =
      ALGSTR_0.add V.toAddMagma (rmul V v x) (ALGSTR_0.neg V.toAddLoopStr (rmul V v x)) := by
    rw [← (hrm x _ v v hx hnx hv hv).2.1,
        (RLVECT_1.th5 hR.2.2.1 hR.2.2.2.1 hR.2.2.2.2.1 hx).1,
        (th32 hR hVne hVadd hVrz hVrc hrm hx hv).1,
        (RLVECT_1.th5 hVadd hVrz hVrc hvxe).1]
  have h1 : ALGSTR_0.neg V.toAddLoopStr (rmul V v x) = rmul V v (ALGSTR_0.neg R.toAddLoopStr x) :=
    (RLVECT_1.th8 hVadd hVrz hVrc hvxe hvnxe (ALGSTR_0.neg_isElement V.toAddLoopStr _) (Or.inl hsum)).symm
  refine ⟨h1, ?_⟩
  change ALGSTR_0.add V.toAddMagma w (ALGSTR_0.neg V.toAddLoopStr (rmul V v x)) = _
  rw [h1]

/-- Mizar `VECTSP_2:34`: `(-v) * x = -(v * x)`. -/
theorem th34 {R : ALGSTR_0.DoubleLoopStr.{u}} (hR : FUNCSDOM.isRing R)
    {V : RightModStr R.toOneSorted} (hVne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hVadd : RLVECT_1.isAddAssociative V.toAddMagma)
    (hVrz : RLVECT_1.isRightZeroed V.toAddLoopStr)
    (hVrc : ALGSTR_0.isRightComplementable V.toAddLoopStr)
    (hrm : isRightModLike V)
    {x v : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x R.toOneSorted) (hv : STRUCT_0.isElement v V.toOneSorted) :
    rmul V (ALGSTR_0.neg V.toAddLoopStr v) x = ALGSTR_0.neg V.toAddLoopStr (rmul V v x) := by
  have hnv := ALGSTR_0.neg_isElement V.toAddLoopStr v
  have hvxe := rmul_isElement V hR.1 hVne hv hx
  have hnvxe := rmul_isElement V hR.1 hVne hnv hx
  have hsum : ALGSTR_0.add V.toAddMagma (rmul V v x) (rmul V (ALGSTR_0.neg V.toAddLoopStr v) x) =
      ALGSTR_0.add V.toAddMagma (rmul V v x) (ALGSTR_0.neg V.toAddLoopStr (rmul V v x)) := by
    rw [← (hrm x x v _ hx hx hv hnv).1,
        (RLVECT_1.th5 hVadd hVrz hVrc hv).1,
        (th32 hR hVne hVadd hVrz hVrc hrm hx hv).2.2,
        (RLVECT_1.th5 hVadd hVrz hVrc hvxe).1]
  exact RLVECT_1.th8 hVadd hVrz hVrc hvxe hnvxe (ALGSTR_0.neg_isElement V.toAddLoopStr _) (Or.inl hsum)

/-- Mizar `VECTSP_2:35`: `(v - w) * x = v * x - w * x`. -/
theorem th35 {R : ALGSTR_0.DoubleLoopStr.{u}} (hR : FUNCSDOM.isRing R)
    {V : RightModStr R.toOneSorted} (hVne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hVadd : RLVECT_1.isAddAssociative V.toAddMagma)
    (hVrz : RLVECT_1.isRightZeroed V.toAddLoopStr)
    (hVrc : ALGSTR_0.isRightComplementable V.toAddLoopStr)
    (hrm : isRightModLike V)
    {x v w : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x R.toOneSorted)
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hw : STRUCT_0.isElement w V.toOneSorted) :
    rmul V (ALGSTR_0.sub V.toAddLoopStr v w) x =
      ALGSTR_0.sub V.toAddLoopStr (rmul V v x) (rmul V w x) := by
  change rmul V (ALGSTR_0.add V.toAddMagma v (ALGSTR_0.neg V.toAddLoopStr w)) x =
         ALGSTR_0.add V.toAddMagma (rmul V v x) (ALGSTR_0.neg V.toAddLoopStr (rmul V w x))
  rw [(hrm x x v _ hx hx hv (ALGSTR_0.neg_isElement V.toAddLoopStr w)).1,
      th34 hR hVne hVadd hVrz hVrc hrm hx hw]

/-- Mizar `VECTSP_2:37`: `x ≠ 0.F → (v * x) * x" = v` in a right module over a skew-field. -/
theorem th37 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isSkewField F)
    {V : RightModStr F.toOneSorted} (hrm : isRightModLike V)
    {x v : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x F.toOneSorted) (hv : STRUCT_0.isElement v V.toOneSorted)
    (hx0 : x ≠ STRUCT_0.zero F.toZeroStr) :
    rmul V (rmul V v x) (ALGSTR_0.inv0 F.toMultLoopStr0 x) = v := by
  have hwu := hF.2.2.2.2.2.2.2.2.1
  have hxi := ALGSTR_0.inv0_isElement F.toMultLoopStr0 x
  rw [← (hrm _ x v v hxi hx hv hv).2.2.1, (th9 hF hx hx0).1, th27 hwu,
      (hrm x x v v hx hx hv hv).2.2.2]

/-- Mizar `VECTSP_2:36`: `v * x = 0.V ↔ x = 0.F ∨ v = 0.V` in a right module over a skew-field. -/
theorem th36 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isSkewField F)
    {V : RightModStr F.toOneSorted} (hVne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hVadd : RLVECT_1.isAddAssociative V.toAddMagma)
    (hVrz : RLVECT_1.isRightZeroed V.toAddLoopStr)
    (hVrc : ALGSTR_0.isRightComplementable V.toAddLoopStr)
    (hrm : isRightModLike V)
    {x v : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x F.toOneSorted) (hv : STRUCT_0.isElement v V.toOneSorted) :
    rmul V v x = STRUCT_0.zero V.toZeroStr ↔
      x = STRUCT_0.zero F.toZeroStr ∨ v = STRUCT_0.zero V.toZeroStr := by
  constructor
  · intro hvx
    by_cases hx0 : x = STRUCT_0.zero F.toZeroStr
    · exact Or.inl hx0
    · right
      have h1 := th37 hF hrm hx hv hx0
      rw [hvx, (th32 hF.2.2 hVne hVadd hVrz hVrc hrm
        (ALGSTR_0.inv0_isElement F.toMultLoopStr0 x) hv).2.2] at h1
      exact h1.symm
  · rintro (rfl | rfl)
    · exact (th32 hF.2.2 hVne hVadd hVrz hVrc hrm hx hv).1
    · exact (th32 hF.2.2 hVne hVadd hVrz hVrc hrm hx hv).2.2

end VECTSP_2
