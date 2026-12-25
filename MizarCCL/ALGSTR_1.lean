module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.SUBSET_1
public import MizarCCL.FUNCT_3
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.BINOP_2
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.GROUP_1
public import MizarCCL.VECTSP_1

@[expose] public section

namespace ALGSTR_1

local infixl:70 " *ᶜ " => XCMPLX_0.mul

-- ============================================================================
-- Local helpers
-- ============================================================================

private theorem add_isElem {L : ALGSTR_0.AddMagma.{u}} {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x L.toOneSorted) (hy : STRUCT_0.isElement y L.toOneSorted) :
    STRUCT_0.isElement (ALGSTR_0.add L x y) L.toOneSorted :=
  ALGSTR_0.add_isElement L hx hy

private theorem mul_isElem {L : ALGSTR_0.MultMagma.{u}} {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x L.toOneSorted) (hy : STRUCT_0.isElement y L.toOneSorted) :
    STRUCT_0.isElement (ALGSTR_0.mul L x y) L.toOneSorted :=
  ALGSTR_0.mul_isElement L hx hy

private theorem elem_num1_eq {x : TarskiSet.{u}} (hx : SUBSET_1.isElement x CARD_1.num1) :
    x = (∅ : TarskiSet.{u}) := by
  have hne : (CARD_1.num1 : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
    intro h
    have hm : (∅ : TarskiSet.{u}) ∈ CARD_1.num1 := ORDINAL1.th6 ∅
    rw [h] at hm
    exact (XBOOLE_0.empty_iff _).mp hm
  have hm : x ∈ CARD_1.num1 := VECTSP_1.elem_mem hne hx
  change x ∈ ((∅ : TarskiSet.{u}) ∪ TARSKI.singleton ∅) at hm
  rw [XBOOLE_0.def3] at hm
  rcases hm with h0 | hs
  · exact False.elim ((XBOOLE_0.empty_iff x).mp h0)
  · exact (TARSKI.def1 ∅ x).mp hs

private theorem mul_one_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ FUNCT_3.one = a := by
  rw [XCMPLX_0.mul_real ha VECTSP_1.one_isReal, ARYTM_0.th19 ha VECTSP_1.one_isReal rfl]

-- ============================================================================
-- Section 1: Additive Loops & AddGroups (Def1 - Def5 & Th1 - Th8)
-- ============================================================================

/-- Mizar `ALGSTR_1:1`: right-zeroed, right-inverse, associative `addLoopStr` has `a + b = 0 → b + a = 0`. -/
theorem th1 {L : ALGSTR_0.AddLoopStr.{u}}
    (hrz : RLVECT_1.isRightZeroed L)
    (hrc : ALGSTR_0.isRightComplementable L)
    (hadd : RLVECT_1.isAddAssociative L.toAddMagma)
    {a b : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a L.toOneSorted)
    (hb : STRUCT_0.isElement b L.toOneSorted)
    (hab : ALGSTR_0.add L.toAddMagma a b = STRUCT_0.zero L.toZeroStr) :
    ALGSTR_0.add L.toAddMagma b a = STRUCT_0.zero L.toZeroStr := by
  rcases hrc b hb with ⟨x, hx, hbx⟩
  calc ALGSTR_0.add L.toAddMagma b a
      = ALGSTR_0.add L.toAddMagma (ALGSTR_0.add L.toAddMagma b a) (STRUCT_0.zero L.toZeroStr) :=
        (hrz _ (add_isElem hb ha)).symm
    _ = ALGSTR_0.add L.toAddMagma (ALGSTR_0.add L.toAddMagma b a) (ALGSTR_0.add L.toAddMagma b x) := by
        rw [hbx]
    _ = ALGSTR_0.add L.toAddMagma (ALGSTR_0.add L.toAddMagma (ALGSTR_0.add L.toAddMagma b a) b) x :=
        (hadd (ALGSTR_0.add L.toAddMagma b a) b x (add_isElem hb ha) hb hx).symm
    _ = ALGSTR_0.add L.toAddMagma (ALGSTR_0.add L.toAddMagma b (ALGSTR_0.add L.toAddMagma a b)) x := by
        rw [hadd b a b hb ha hb]
    _ = ALGSTR_0.add L.toAddMagma (ALGSTR_0.add L.toAddMagma b (STRUCT_0.zero L.toZeroStr)) x := by
        rw [hab]
    _ = ALGSTR_0.add L.toAddMagma b x := by rw [hrz b hb]
    _ = STRUCT_0.zero L.toZeroStr := hbx

/-- Mizar `ALGSTR_1:2`: `0.L + a = a + 0.L`. -/
theorem th2 {L : ALGSTR_0.AddLoopStr.{u}}
    (hrz : RLVECT_1.isRightZeroed L)
    (hrc : ALGSTR_0.isRightComplementable L)
    (hadd : RLVECT_1.isAddAssociative L.toAddMagma)
    {a : TarskiSet.{u}} (ha : STRUCT_0.isElement a L.toOneSorted) :
    ALGSTR_0.add L.toAddMagma (STRUCT_0.zero L.toZeroStr) a =
      ALGSTR_0.add L.toAddMagma a (STRUCT_0.zero L.toZeroStr) := by
  rcases hrc a ha with ⟨x, hx, hax⟩
  have hxa : ALGSTR_0.add L.toAddMagma x a = STRUCT_0.zero L.toZeroStr :=
    th1 hrz hrc hadd ha hx hax
  calc ALGSTR_0.add L.toAddMagma (STRUCT_0.zero L.toZeroStr) a
      = ALGSTR_0.add L.toAddMagma (ALGSTR_0.add L.toAddMagma a x) a := by rw [hax]
    _ = ALGSTR_0.add L.toAddMagma a (ALGSTR_0.add L.toAddMagma x a) := hadd a x a ha hx ha
    _ = ALGSTR_0.add L.toAddMagma a (STRUCT_0.zero L.toZeroStr) := by rw [hxa]

/-- Mizar `ALGSTR_1:3`: `∀ a, ∃ x, x + a = 0.L`. -/
theorem th3 {L : ALGSTR_0.AddLoopStr.{u}}
    (hrz : RLVECT_1.isRightZeroed L)
    (hrc : ALGSTR_0.isRightComplementable L)
    (hadd : RLVECT_1.isAddAssociative L.toAddMagma)
    {a : TarskiSet.{u}} (ha : STRUCT_0.isElement a L.toOneSorted) :
    ∃ x, STRUCT_0.isElement x L.toOneSorted ∧
      ALGSTR_0.add L.toAddMagma x a = STRUCT_0.zero L.toZeroStr := by
  rcases hrc a ha with ⟨x, hx, hax⟩
  exact ⟨x, hx, th1 hrz hrc hadd ha hx hax⟩

/-- Mizar `ALGSTR_1:def 1`: `Extract x -> Element of {x} equals x`. -/
def Extract (x : TarskiSet.{u}) : TarskiSet.{u} := x

theorem Extract_isElement (x : TarskiSet.{u}) :
    SUBSET_1.isElement (Extract x) (TARSKI.singleton x) :=
  VECTSP_1.mem_elem ((TARSKI.def1 x x).mpr rfl)

/-- Mizar `ALGSTR_1:4`: any two elements of `Trivial-addLoopStr` are equal. -/
theorem th4 {a b : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a (ALGSTR_0.TrivialAddLoopStr.{u}).toOneSorted)
    (hb : STRUCT_0.isElement b (ALGSTR_0.TrivialAddLoopStr.{u}).toOneSorted) : a = b :=
  (elem_num1_eq ha).trans (elem_num1_eq hb).symm

/-- Mizar `ALGSTR_1:5`: `a + b = 0.Trivial-addLoopStr`. -/
theorem th5 {a b : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a (ALGSTR_0.TrivialAddLoopStr.{u}).toOneSorted)
    (hb : STRUCT_0.isElement b (ALGSTR_0.TrivialAddLoopStr.{u}).toOneSorted) :
    ALGSTR_0.add (ALGSTR_0.TrivialAddLoopStr.{u}).toAddMagma a b =
      STRUCT_0.zero (ALGSTR_0.TrivialAddLoopStr.{u}).toZeroStr :=
  th4 (add_isElem ha hb) (STRUCT_0.zero_isElement (ALGSTR_0.TrivialAddLoopStr.{u}).toZeroStr)

/-- Mizar `ALGSTR_1:def 2`: `IT is left_zeroed`. -/
def isLeftZeroed (L : ALGSTR_0.AddLoopStr.{u}) : Prop :=
  ∀ a, STRUCT_0.isElement a L.toOneSorted →
    ALGSTR_0.add L.toAddMagma (STRUCT_0.zero L.toZeroStr) a = a

/-- Mizar `ALGSTR_1:def 3`: `L is add-left-invertible`. -/
def isAddLeftInvertible (L : ALGSTR_0.AddLoopStr.{u}) : Prop :=
  ∀ a b, STRUCT_0.isElement a L.toOneSorted → STRUCT_0.isElement b L.toOneSorted →
    ∃ x, STRUCT_0.isElement x L.toOneSorted ∧ ALGSTR_0.add L.toAddMagma x a = b

/-- Mizar `ALGSTR_1:def 4`: `L is add-right-invertible`. -/
def isAddRightInvertible (L : ALGSTR_0.AddLoopStr.{u}) : Prop :=
  ∀ a b, STRUCT_0.isElement a L.toOneSorted → STRUCT_0.isElement b L.toOneSorted →
    ∃ x, STRUCT_0.isElement x L.toOneSorted ∧ ALGSTR_0.add L.toAddMagma a x = b

/-- Mizar `ALGSTR_1:def 5`: `IT is Loop-like`. -/
def isLoopLike (L : ALGSTR_0.AddLoopStr.{u}) : Prop :=
  ALGSTR_0.isLeftAddCancelable L.toAddMagma ∧
  ALGSTR_0.isRightAddCancelable L.toAddMagma ∧
  isAddLeftInvertible L ∧
  isAddRightInvertible L

/-- Mizar `ALGSTR_1:6`: characterization of `Loop-like`. -/
theorem th6 {L : ALGSTR_0.AddLoopStr.{u}} :
    isLoopLike L ↔
      (∀ a b, STRUCT_0.isElement a L.toOneSorted → STRUCT_0.isElement b L.toOneSorted →
        ∃ x, STRUCT_0.isElement x L.toOneSorted ∧ ALGSTR_0.add L.toAddMagma a x = b) ∧
      (∀ a b, STRUCT_0.isElement a L.toOneSorted → STRUCT_0.isElement b L.toOneSorted →
        ∃ x, STRUCT_0.isElement x L.toOneSorted ∧ ALGSTR_0.add L.toAddMagma x a = b) ∧
      (∀ a x y, STRUCT_0.isElement a L.toOneSorted → STRUCT_0.isElement x L.toOneSorted →
        STRUCT_0.isElement y L.toOneSorted →
        ALGSTR_0.add L.toAddMagma a x = ALGSTR_0.add L.toAddMagma a y → x = y) ∧
      (∀ a x y, STRUCT_0.isElement a L.toOneSorted → STRUCT_0.isElement x L.toOneSorted →
        STRUCT_0.isElement y L.toOneSorted →
        ALGSTR_0.add L.toAddMagma x a = ALGSTR_0.add L.toAddMagma y a → x = y) := by
  constructor
  · rintro ⟨hlc, hrc, hli, hri⟩
    exact ⟨hri, hli, fun a x y ha hx hy h => hlc a ha x y hx hy h,
           fun a x y ha hx hy h => hrc a ha x y hx hy h⟩
  · rintro ⟨hri, hli, hlc, hrc⟩
    exact ⟨fun a ha x y hx hy h => hlc a x y ha hx hy h,
           fun a ha x y hx hy h => hrc a x y ha hx hy h, hli, hri⟩

/-- Mizar mode `Loop`. -/
def isLoop (L : ALGSTR_0.AddLoopStr.{u}) : Prop :=
  L.carrier ≠ (∅ : TarskiSet.{u}) ∧ isLeftZeroed L ∧ RLVECT_1.isRightZeroed L ∧ isLoopLike L

/-- Mizar `ALGSTR_1:7`: characterization of `AddGroup`. -/
theorem th7 {L : ALGSTR_0.AddLoopStr.{u}} (hne : L.carrier ≠ (∅ : TarskiSet.{u})) :
    VECTSP_1.isAddGroup L ↔
      (∀ a, STRUCT_0.isElement a L.toOneSorted →
        ALGSTR_0.add L.toAddMagma a (STRUCT_0.zero L.toZeroStr) = a) ∧
      (∀ a, STRUCT_0.isElement a L.toOneSorted →
        ∃ x, STRUCT_0.isElement x L.toOneSorted ∧
          ALGSTR_0.add L.toAddMagma a x = STRUCT_0.zero L.toZeroStr) ∧
      (∀ a b c, STRUCT_0.isElement a L.toOneSorted → STRUCT_0.isElement b L.toOneSorted →
        STRUCT_0.isElement c L.toOneSorted →
        ALGSTR_0.add L.toAddMagma (ALGSTR_0.add L.toAddMagma a b) c =
          ALGSTR_0.add L.toAddMagma a (ALGSTR_0.add L.toAddMagma b c)) :=
  ⟨fun ⟨_, hadd, hrz, hrc⟩ => ⟨hrz, hrc, hadd⟩,
   fun ⟨hrz, hrc, hadd⟩ => ⟨hne, hadd, hrz, hrc⟩⟩

/-- Mizar `ALGSTR_1:8`: characterization of `Abelian AddGroup`. -/
theorem th8 {L : ALGSTR_0.AddLoopStr.{u}} (hne : L.carrier ≠ (∅ : TarskiSet.{u})) :
    VECTSP_1.isAbGroup L ↔
      (∀ a, STRUCT_0.isElement a L.toOneSorted →
        ALGSTR_0.add L.toAddMagma a (STRUCT_0.zero L.toZeroStr) = a) ∧
      (∀ a, STRUCT_0.isElement a L.toOneSorted →
        ∃ x, STRUCT_0.isElement x L.toOneSorted ∧
          ALGSTR_0.add L.toAddMagma a x = STRUCT_0.zero L.toZeroStr) ∧
      (∀ a b c, STRUCT_0.isElement a L.toOneSorted → STRUCT_0.isElement b L.toOneSorted →
        STRUCT_0.isElement c L.toOneSorted →
        ALGSTR_0.add L.toAddMagma (ALGSTR_0.add L.toAddMagma a b) c =
          ALGSTR_0.add L.toAddMagma a (ALGSTR_0.add L.toAddMagma b c)) ∧
      (∀ a b, STRUCT_0.isElement a L.toOneSorted → STRUCT_0.isElement b L.toOneSorted →
        ALGSTR_0.add L.toAddMagma a b = ALGSTR_0.add L.toAddMagma b a) :=
  ⟨fun ⟨hab, _, hadd, hrz, hrc⟩ => ⟨hrz, hrc, hadd, hab⟩,
   fun ⟨hrz, hrc, hadd, hab⟩ => ⟨hab, hne, hadd, hrz, hrc⟩⟩

-- ============================================================================
-- Section 2: Multiplicative Loops & Groups (Def6 - Def7 & Th9 - Th13)
-- ============================================================================

/-- Mizar `ALGSTR_1:9`: any two elements of `Trivial-multLoopStr` are equal. -/
theorem th9 {a b : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a (ALGSTR_0.TrivialMultLoopStr.{u}).toOneSorted)
    (hb : STRUCT_0.isElement b (ALGSTR_0.TrivialMultLoopStr.{u}).toOneSorted) : a = b :=
  (elem_num1_eq ha).trans (elem_num1_eq hb).symm

/-- Mizar `ALGSTR_1:10`: `a * b = 1.Trivial-multLoopStr`. -/
theorem th10 {a b : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a (ALGSTR_0.TrivialMultLoopStr.{u}).toOneSorted)
    (hb : STRUCT_0.isElement b (ALGSTR_0.TrivialMultLoopStr.{u}).toOneSorted) :
    ALGSTR_0.mul (ALGSTR_0.TrivialMultLoopStr.{u}).toMultMagma a b =
      STRUCT_0.one (ALGSTR_0.TrivialMultLoopStr.{u}).toOneStr :=
  th9 (mul_isElem ha hb) (STRUCT_0.one_isElement (ALGSTR_0.TrivialMultLoopStr.{u}).toOneStr)

/-- Mizar `ALGSTR_1:def 6`: `IT is invertible` on `multLoopStr`. -/
def isInvertible (L : ALGSTR_0.MultLoopStr.{u}) : Prop :=
  (∀ a b, STRUCT_0.isElement a L.toOneSorted → STRUCT_0.isElement b L.toOneSorted →
    ∃ x, STRUCT_0.isElement x L.toOneSorted ∧ ALGSTR_0.mul L.toMultMagma a x = b) ∧
  (∀ a b, STRUCT_0.isElement a L.toOneSorted → STRUCT_0.isElement b L.toOneSorted →
    ∃ x, STRUCT_0.isElement x L.toOneSorted ∧ ALGSTR_0.mul L.toMultMagma x a = b)

/-- Mizar mode `multLoop`. -/
def isMultLoop (L : ALGSTR_0.MultLoopStr.{u}) : Prop :=
  L.carrier ≠ (∅ : TarskiSet.{u}) ∧
  VECTSP_1.isWellUnital L ∧
  isInvertible L ∧
  ALGSTR_0.isMultCancelable L.toMultMagma

/-- Mizar mode `multGroup`. -/
def isMultGroup (L : ALGSTR_0.MultLoopStr.{u}) : Prop :=
  GROUP_1.isAssociative L.toMultMagma ∧ isMultLoop L

private theorem lm11 {L : ALGSTR_0.MultLoopStr.{u}}
    (hru : VECTSP_1.isRightUnital L)
    (hri : ∀ a, STRUCT_0.isElement a L.toOneSorted →
      ∃ x, STRUCT_0.isElement x L.toOneSorted ∧
        ALGSTR_0.mul L.toMultMagma a x = STRUCT_0.one L.toOneStr)
    (hass : GROUP_1.isAssociative L.toMultMagma)
    {a b : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a L.toOneSorted) (hb : STRUCT_0.isElement b L.toOneSorted)
    (hab : ALGSTR_0.mul L.toMultMagma a b = STRUCT_0.one L.toOneStr) :
    ALGSTR_0.mul L.toMultMagma b a = STRUCT_0.one L.toOneStr := by
  rcases hri b hb with ⟨x, hx, hbx⟩
  calc ALGSTR_0.mul L.toMultMagma b a
      = ALGSTR_0.mul L.toMultMagma (ALGSTR_0.mul L.toMultMagma b a) (STRUCT_0.one L.toOneStr) :=
        (hru _ (mul_isElem hb ha)).symm
    _ = ALGSTR_0.mul L.toMultMagma (ALGSTR_0.mul L.toMultMagma b a) (ALGSTR_0.mul L.toMultMagma b x) := by
        rw [hbx]
    _ = ALGSTR_0.mul L.toMultMagma (ALGSTR_0.mul L.toMultMagma (ALGSTR_0.mul L.toMultMagma b a) b) x :=
        (hass (ALGSTR_0.mul L.toMultMagma b a) b x (mul_isElem hb ha) hb hx).symm
    _ = ALGSTR_0.mul L.toMultMagma (ALGSTR_0.mul L.toMultMagma b (ALGSTR_0.mul L.toMultMagma a b)) x := by
        rw [hass b a b hb ha hb]
    _ = ALGSTR_0.mul L.toMultMagma (ALGSTR_0.mul L.toMultMagma b (STRUCT_0.one L.toOneStr)) x := by
        rw [hab]
    _ = ALGSTR_0.mul L.toMultMagma b x := by rw [hru b hb]
    _ = STRUCT_0.one L.toOneStr := hbx

/-- Mizar `ALGSTR_1:11`: characterization of `multGroup`. -/
theorem th11 {L : ALGSTR_0.MultLoopStr.{u}} (hne : L.carrier ≠ (∅ : TarskiSet.{u})) :
    isMultGroup L ↔
      (∀ a, STRUCT_0.isElement a L.toOneSorted →
        ALGSTR_0.mul L.toMultMagma a (STRUCT_0.one L.toOneStr) = a) ∧
      (∀ a, STRUCT_0.isElement a L.toOneSorted →
        ∃ x, STRUCT_0.isElement x L.toOneSorted ∧
          ALGSTR_0.mul L.toMultMagma a x = STRUCT_0.one L.toOneStr) ∧
      (∀ a b c, STRUCT_0.isElement a L.toOneSorted → STRUCT_0.isElement b L.toOneSorted →
        STRUCT_0.isElement c L.toOneSorted →
        ALGSTR_0.mul L.toMultMagma (ALGSTR_0.mul L.toMultMagma a b) c =
          ALGSTR_0.mul L.toMultMagma a (ALGSTR_0.mul L.toMultMagma b c)) := by
  constructor
  · rintro ⟨hass, _, hwu, hinv, _⟩
    exact ⟨fun a ha => (hwu a ha).1,
           fun a ha => hinv.1 a (STRUCT_0.one L.toOneStr) ha (STRUCT_0.one_isElement L.toOneStr),
           hass⟩
  · rintro ⟨hru, hri, hass⟩
    have hlu : ∀ a, STRUCT_0.isElement a L.toOneSorted →
        ALGSTR_0.mul L.toMultMagma (STRUCT_0.one L.toOneStr) a = a := by
      intro a ha
      rcases hri a ha with ⟨x, hx, hax⟩
      have hxa := lm11 hru hri hass ha hx hax
      calc ALGSTR_0.mul L.toMultMagma (STRUCT_0.one L.toOneStr) a
          = ALGSTR_0.mul L.toMultMagma (ALGSTR_0.mul L.toMultMagma a x) a := by rw [hax]
        _ = ALGSTR_0.mul L.toMultMagma a (ALGSTR_0.mul L.toMultMagma x a) := hass a x a ha hx ha
        _ = ALGSTR_0.mul L.toMultMagma a (STRUCT_0.one L.toOneStr) := by rw [hxa]
        _ = a := hru a ha
    have hlc : ALGSTR_0.isLeftMultCancelable L.toMultMagma := by
      intro a ha x y hx hy heq
      rcases hri a ha with ⟨u, hu, hau⟩
      have hua := lm11 hru hri hass ha hu hau
      calc x = ALGSTR_0.mul L.toMultMagma (STRUCT_0.one L.toOneStr) x := (hlu x hx).symm
        _ = ALGSTR_0.mul L.toMultMagma (ALGSTR_0.mul L.toMultMagma u a) x := by rw [hua]
        _ = ALGSTR_0.mul L.toMultMagma u (ALGSTR_0.mul L.toMultMagma a x) := hass u a x hu ha hx
        _ = ALGSTR_0.mul L.toMultMagma u (ALGSTR_0.mul L.toMultMagma a y) := by rw [heq]
        _ = ALGSTR_0.mul L.toMultMagma (ALGSTR_0.mul L.toMultMagma u a) y := (hass u a y hu ha hy).symm
        _ = ALGSTR_0.mul L.toMultMagma (STRUCT_0.one L.toOneStr) y := by rw [hua]
        _ = y := hlu y hy
    have hrc : ALGSTR_0.isRightMultCancelable L.toMultMagma := by
      intro a ha x y hx hy heq
      rcases hri a ha with ⟨u, hu, hau⟩
      calc x = ALGSTR_0.mul L.toMultMagma x (STRUCT_0.one L.toOneStr) := (hru x hx).symm
        _ = ALGSTR_0.mul L.toMultMagma x (ALGSTR_0.mul L.toMultMagma a u) := by rw [hau]
        _ = ALGSTR_0.mul L.toMultMagma (ALGSTR_0.mul L.toMultMagma x a) u := (hass x a u hx ha hu).symm
        _ = ALGSTR_0.mul L.toMultMagma (ALGSTR_0.mul L.toMultMagma y a) u := by rw [heq]
        _ = ALGSTR_0.mul L.toMultMagma y (ALGSTR_0.mul L.toMultMagma a u) := hass y a u hy ha hu
        _ = ALGSTR_0.mul L.toMultMagma y (STRUCT_0.one L.toOneStr) := by rw [hau]
        _ = y := hru y hy
    have hinv : isInvertible L := by
      refine ⟨fun a b ha hb => ?_, fun a b ha hb => ?_⟩
      · rcases hri a ha with ⟨u, hu, hau⟩
        refine ⟨ALGSTR_0.mul L.toMultMagma u b, mul_isElem hu hb, ?_⟩
        rw [← hass a u b ha hu hb, hau, hlu b hb]
      · rcases hri a ha with ⟨u, hu, hau⟩
        have hua := lm11 hru hri hass ha hu hau
        refine ⟨ALGSTR_0.mul L.toMultMagma b u, mul_isElem hb hu, ?_⟩
        rw [hass b u a hb hu ha, hua, hru b hb]
    exact ⟨hass, hne, fun a ha => ⟨hru a ha, hlu a ha⟩, hinv, ⟨hrc, hlc⟩⟩

/-- Mizar `ALGSTR_1:12`: characterization of `commutative multGroup`. -/
theorem th12 {L : ALGSTR_0.MultLoopStr.{u}} (hne : L.carrier ≠ (∅ : TarskiSet.{u})) :
    (GROUP_1.isCommutative L.toMultMagma ∧ isMultGroup L) ↔
      (∀ a, STRUCT_0.isElement a L.toOneSorted →
        ALGSTR_0.mul L.toMultMagma a (STRUCT_0.one L.toOneStr) = a) ∧
      (∀ a, STRUCT_0.isElement a L.toOneSorted →
        ∃ x, STRUCT_0.isElement x L.toOneSorted ∧
          ALGSTR_0.mul L.toMultMagma a x = STRUCT_0.one L.toOneStr) ∧
      (∀ a b c, STRUCT_0.isElement a L.toOneSorted → STRUCT_0.isElement b L.toOneSorted →
        STRUCT_0.isElement c L.toOneSorted →
        ALGSTR_0.mul L.toMultMagma (ALGSTR_0.mul L.toMultMagma a b) c =
          ALGSTR_0.mul L.toMultMagma a (ALGSTR_0.mul L.toMultMagma b c)) ∧
      (∀ a b, STRUCT_0.isElement a L.toOneSorted → STRUCT_0.isElement b L.toOneSorted →
        ALGSTR_0.mul L.toMultMagma a b = ALGSTR_0.mul L.toMultMagma b a) := by
  constructor
  · rintro ⟨hcomm, hG⟩
    rcases (th11 hne).mp hG with ⟨hru, hri, hass⟩
    exact ⟨hru, hri, hass, hcomm⟩
  · rintro ⟨hru, hri, hass, hcomm⟩
    exact ⟨hcomm, (th11 hne).mpr ⟨hru, hri, hass⟩⟩

/-- Mizar `ALGSTR_1:13`: `a" * a = 1.G ∧ a * a" = 1.G` in a `multGroup`. -/
theorem th13 {G : ALGSTR_0.MultLoopStr.{u}} (hG : isMultGroup G)
    {a : TarskiSet.{u}} (ha : STRUCT_0.isElement a G.toOneSorted) :
    ALGSTR_0.mul G.toMultMagma (ALGSTR_0.inv G a) a = STRUCT_0.one G.toOneStr ∧
    ALGSTR_0.mul G.toMultMagma a (ALGSTR_0.inv G a) = STRUCT_0.one G.toOneStr := by
  rcases hG with ⟨hass, _hne, hwu, hinv, _hcan⟩
  have h1 := STRUCT_0.one_isElement G.toOneStr
  have hli : ALGSTR_0.isLeftInvertibleElem G a := hinv.2 a (STRUCT_0.one G.toOneStr) ha h1
  have hleft : ALGSTR_0.mul G.toMultMagma (ALGSTR_0.inv G a) a = STRUCT_0.one G.toOneStr :=
    ALGSTR_0.inv_spec hli
  have hru : VECTSP_1.isRightUnital G := fun x hx => (hwu x hx).1
  have hri : ∀ x, STRUCT_0.isElement x G.toOneSorted →
      ∃ y, STRUCT_0.isElement y G.toOneSorted ∧
        ALGSTR_0.mul G.toMultMagma x y = STRUCT_0.one G.toOneStr :=
    fun x hx => hinv.1 x (STRUCT_0.one G.toOneStr) hx h1
  exact ⟨hleft, lm11 hru hri hass (ALGSTR_0.inv_isElement G a) ha hleft⟩

/-- Mizar `ALGSTR_1:def 7`: division `a / b = a * b"` in a `multLoopStr`. -/
noncomputable def divM (L : ALGSTR_0.MultLoopStr.{u}) (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  ALGSTR_0.mul L.toMultMagma a (ALGSTR_0.inv L b)

-- ============================================================================
-- Section 3: multEX_0, multLoop_0, multGroup_0 (Def8 - Def12 & Th14 - Th17)
-- ============================================================================

/-- Mizar `ALGSTR_1:def 8`: `multEX_0 = multLoopStr_0 (# REAL, multreal, 0, 1 #)`. -/
noncomputable def multEX_0 : ALGSTR_0.MultLoopStr0.{u} :=
  { carrier := NUMBERS.REAL
    ZeroF := (∅ : TarskiSet.{u})
    zeroF_elem := VECTSP_1.mem_elem VECTSP_1.zero_isReal
    OneF := FUNCT_3.one
    oneF_elem := VECTSP_1.mem_elem VECTSP_1.one_isReal
    multF := BINOP_2.multreal
    multF_binOp := BINOP_2.multreal_isBinOp }

/-- Mizar `ALGSTR_1:14`: `q ≠ 0 → ∃ y ∈ ℝ, p = q * y`. -/
theorem th14 {q p : TarskiSet.{u}}
    (hq : XREAL_0.isReal q) (hp : XREAL_0.isReal p) (hne : q ≠ (∅ : TarskiSet.{u})) :
    ∃ y, XREAL_0.isReal y ∧ p = q *ᶜ y := by
  have hyr : XREAL_0.isReal (XCMPLX_0.inv q *ᶜ p) :=
    XREAL_0.mul_isReal (XREAL_0.inv_isReal hq) hp
  refine ⟨XCMPLX_0.inv q *ᶜ p, hyr, ?_⟩
  have hqc := XREAL_0.real_isComplex hq
  have hpc := XREAL_0.real_isComplex hp
  have hqic := XREAL_0.real_isComplex (XREAL_0.inv_isReal hq)
  rw [XCMPLX_1.th4 hqc hqic hpc, (XCMPLX_0.def7 hqc).1 hne,
      XCMPLX_0.mul_comm (XREAL_0.real_isComplex VECTSP_1.one_isReal) hpc, mul_one_r hp]

/-- Mizar `ALGSTR_1:15`: `q ≠ 0 → ∃ y ∈ ℝ, p = y * q`. -/
theorem th15 {q p : TarskiSet.{u}}
    (hq : XREAL_0.isReal q) (hp : XREAL_0.isReal p) (hne : q ≠ (∅ : TarskiSet.{u})) :
    ∃ y, XREAL_0.isReal y ∧ p = y *ᶜ q := by
  rcases th14 hq hp hne with ⟨y, hy, heq⟩
  exact ⟨y, hy, heq.trans (XCMPLX_0.mul_comm (XREAL_0.real_isComplex hq) (XREAL_0.real_isComplex hy))⟩

/-- Mizar `ALGSTR_1:def 9`: `IT is almost_invertible`. -/
def isAlmostInvertible (L : ALGSTR_0.MultLoopStr0.{u}) : Prop :=
  (∀ a b, STRUCT_0.isElement a L.toOneSorted → STRUCT_0.isElement b L.toOneSorted →
    a ≠ STRUCT_0.zero L.toZeroStr →
    ∃ x, STRUCT_0.isElement x L.toOneSorted ∧ ALGSTR_0.mul L.toMultMagma a x = b) ∧
  (∀ a b, STRUCT_0.isElement a L.toOneSorted → STRUCT_0.isElement b L.toOneSorted →
    a ≠ STRUCT_0.zero L.toZeroStr →
    ∃ x, STRUCT_0.isElement x L.toOneSorted ∧ ALGSTR_0.mul L.toMultMagma x a = b)

/-- Mizar `ALGSTR_1:def 10`: `IT is multLoop_0-like`. -/
def isMultLoop0Like (L : ALGSTR_0.MultLoopStr0.{u}) : Prop :=
  isAlmostInvertible L ∧
  ALGSTR_0.isAlmostCancelable L ∧
  (∀ a, STRUCT_0.isElement a L.toOneSorted →
    ALGSTR_0.mul L.toMultMagma a (STRUCT_0.zero L.toZeroStr) = STRUCT_0.zero L.toZeroStr) ∧
  (∀ a, STRUCT_0.isElement a L.toOneSorted →
    ALGSTR_0.mul L.toMultMagma (STRUCT_0.zero L.toZeroStr) a = STRUCT_0.zero L.toZeroStr)

/-- Mizar `ALGSTR_1:16`: characterization of `multLoop_0-like`. -/
theorem th16 {L : ALGSTR_0.MultLoopStr0.{u}} :
    isMultLoop0Like L ↔
      (∀ a b, STRUCT_0.isElement a L.toOneSorted → STRUCT_0.isElement b L.toOneSorted →
        a ≠ STRUCT_0.zero L.toZeroStr →
        ∃ x, STRUCT_0.isElement x L.toOneSorted ∧ ALGSTR_0.mul L.toMultMagma a x = b) ∧
      (∀ a b, STRUCT_0.isElement a L.toOneSorted → STRUCT_0.isElement b L.toOneSorted →
        a ≠ STRUCT_0.zero L.toZeroStr →
        ∃ x, STRUCT_0.isElement x L.toOneSorted ∧ ALGSTR_0.mul L.toMultMagma x a = b) ∧
      (∀ a x y, STRUCT_0.isElement a L.toOneSorted → STRUCT_0.isElement x L.toOneSorted →
        STRUCT_0.isElement y L.toOneSorted → a ≠ STRUCT_0.zero L.toZeroStr →
        ALGSTR_0.mul L.toMultMagma a x = ALGSTR_0.mul L.toMultMagma a y → x = y) ∧
      (∀ a x y, STRUCT_0.isElement a L.toOneSorted → STRUCT_0.isElement x L.toOneSorted →
        STRUCT_0.isElement y L.toOneSorted → a ≠ STRUCT_0.zero L.toZeroStr →
        ALGSTR_0.mul L.toMultMagma x a = ALGSTR_0.mul L.toMultMagma y a → x = y) ∧
      (∀ a, STRUCT_0.isElement a L.toOneSorted →
        ALGSTR_0.mul L.toMultMagma a (STRUCT_0.zero L.toZeroStr) = STRUCT_0.zero L.toZeroStr) ∧
      (∀ a, STRUCT_0.isElement a L.toOneSorted →
        ALGSTR_0.mul L.toMultMagma (STRUCT_0.zero L.toZeroStr) a = STRUCT_0.zero L.toZeroStr) := by
  constructor
  · rintro ⟨⟨hr, hl⟩, ⟨hlc, hrc⟩, hz1, hz2⟩
    exact ⟨hr, hl,
           fun a x y ha hx hy hne h => hlc a ha hne x y hx hy h,
           fun a x y ha hx hy hne h => hrc a ha hne x y hx hy h,
           hz1, hz2⟩
  · rintro ⟨hr, hl, hlc, hrc, hz1, hz2⟩
    exact ⟨⟨hr, hl⟩,
           ⟨fun a ha hne x y hx hy h => hlc a x y ha hx hy hne h,
            fun a ha hne x y hx hy h => hrc a x y ha hx hy hne h⟩,
           hz1, hz2⟩

/-- Mizar mode `multLoop_0`. -/
def isMultLoop0 (L : ALGSTR_0.MultLoopStr0.{u}) : Prop :=
  L.carrier ≠ (∅ : TarskiSet.{u}) ∧
  VECTSP_1.isWellUnital L.toMultLoopStr ∧
  ¬ STRUCT_0.isDegenerated L.toZeroOneStr ∧
  isMultLoop0Like L

/-- Mizar mode `multGroup_0`. -/
def isMultGroup0 (L : ALGSTR_0.MultLoopStr0.{u}) : Prop :=
  GROUP_1.isAssociative L.toMultMagma ∧ isMultLoop0 L

/-- Mizar `ALGSTR_1:def 11` (redefinition compatibility for `x"` on `multLoopStr_0`). -/
theorem def11 {L : ALGSTR_0.MultLoopStr0.{u}}
    (hinv : isAlmostInvertible L) (hcan : ALGSTR_0.isAlmostCancelable L)
    {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x L.toOneSorted)
    (hy : STRUCT_0.isElement y L.toOneSorted)
    (hne : x ≠ STRUCT_0.zero L.toZeroStr) :
    y = ALGSTR_0.inv0 L x ↔
      ALGSTR_0.mul L.toMultMagma y x = STRUCT_0.one L.toOneStr := by
  have hli : ALGSTR_0.isLeftInvertibleElem L.toMultLoopStr x :=
    hinv.2 x (STRUCT_0.one L.toOneStr) hx (STRUCT_0.one_isElement L.toOneStr) hne
  have hrc : ALGSTR_0.isRightMultCancelableElem L.toMultMagma x := hcan.2 x hx hne
  constructor
  · intro heq; rw [heq]; exact ALGSTR_0.inv0_spec_of_inv hli hrc
  · intro heq; exact ALGSTR_0.inv0_unique hli hrc hy heq

/-- Mizar `ALGSTR_1:17`: `a ≠ 0.G → a" * a = 1.G ∧ a * a" = 1.G`. -/
theorem th17 {G : ALGSTR_0.MultLoopStr0.{u}}
    (hass : GROUP_1.isAssociative G.toMultMagma)
    (hinv : isAlmostInvertible G) (hcan : ALGSTR_0.isAlmostCancelable G)
    (hwu : VECTSP_1.isWellUnital G.toMultLoopStr)
    {a : TarskiSet.{u}} (ha : STRUCT_0.isElement a G.toOneSorted)
    (hne : a ≠ STRUCT_0.zero G.toZeroStr) :
    ALGSTR_0.mul G.toMultMagma (ALGSTR_0.inv0 G a) a = STRUCT_0.one G.toOneStr ∧
    ALGSTR_0.mul G.toMultMagma a (ALGSTR_0.inv0 G a) = STRUCT_0.one G.toOneStr := by
  have hia := ALGSTR_0.inv0_isElement G a
  have hleft : ALGSTR_0.mul G.toMultMagma (ALGSTR_0.inv0 G a) a = STRUCT_0.one G.toOneStr :=
    (def11 hinv hcan ha hia hne).mp rfl
  rcases hinv.1 a (STRUCT_0.one G.toOneStr) ha (STRUCT_0.one_isElement G.toOneStr) hne with ⟨x, hx, hax⟩
  have hxeq : x = ALGSTR_0.inv0 G a := by
    calc x = ALGSTR_0.mul G.toMultMagma (STRUCT_0.one G.toOneStr) x := (hwu x hx).2.symm
      _ = ALGSTR_0.mul G.toMultMagma (ALGSTR_0.mul G.toMultMagma (ALGSTR_0.inv0 G a) a) x := by
          rw [hleft]
      _ = ALGSTR_0.mul G.toMultMagma (ALGSTR_0.inv0 G a) (ALGSTR_0.mul G.toMultMagma a x) :=
          hass _ a x hia ha hx
      _ = ALGSTR_0.mul G.toMultMagma (ALGSTR_0.inv0 G a) (STRUCT_0.one G.toOneStr) := by rw [hax]
      _ = ALGSTR_0.inv0 G a := (hwu _ hia).1
  exact ⟨hleft, hxeq ▸ hax⟩

/-- Mizar `ALGSTR_1:def 12`: division `a / b = a * b"` on `multLoopStr_0`. -/
noncomputable def divM0 (L : ALGSTR_0.MultLoopStr0.{u}) (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  ALGSTR_0.mul L.toMultMagma a (ALGSTR_0.inv0 L b)

end ALGSTR_1
