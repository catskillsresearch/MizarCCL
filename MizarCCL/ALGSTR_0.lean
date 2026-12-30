/-
Copyright (c) 2007-2012 Association of Mizar Users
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
public import MizarCCL.BINOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.FUNCT_5
public import MizarCCL.STRUCT_0

/-!
# ALGSTR_0 — Basic Algebraic Structures

1–1 translation of Mizar's `ALGSTR_0` (`vendor/mml/algstr_0.miz`,
*Basic Algebraic Structures*, by Library Committee).

Defines the core algebraic structure hierarchy extending `STRUCT_0`:
- `AddMagma`, `AddLoopStr`
- `MultMagma`, `MultLoopStr`, `MultLoopStr0` (`multLoopStr_0`)
- `DoubleLoopStr`
- All 42 definitions (`Def1`–`Def42`): `+`, `-`, `*`, `/`, `"`, trivial instances,
  cancelability, complementability, invertibility, and almost-cancelability/invertibility
- All existence and coherence cluster registrations.
-/

@[expose] public section

namespace ALGSTR_0

theorem op0_isElement_num1.{u} : SUBSET_1.isElement (FUNCT_5.op0 : TarskiSet.{u}) CARD_1.num1 := by
  have h01 : (CARD_1.num0 : TarskiSet.{u}) ∈ (CARD_1.num1 : TarskiSet.{u}) :=
    ORDINAL1.th6 CARD_1.num0
  have heq : (FUNCT_5.op0 : TarskiSet.{u}) = CARD_1.num0 := rfl
  exact SUBSET_1.isElement_of (heq.symm ▸ h01)

private theorem num1_isOneElement.{u} :
    CARD_1.isNElement (CARD_1.num1 : TarskiSet.{u}) CARD_1.num1 :=
  CARD_1.card_of_cardinal (CARD_1.th37 (ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural))

private theorem binOp_apply2_isElement {C f x y : TarskiSet.{u}}
    (hf : BINOP_1.isBinOp f C) (hx : SUBSET_1.isElement x C) (hy : SUBSET_1.isElement y C) :
    SUBSET_1.isElement (BINOP_1.apply2 f x y) C := by
  by_cases hC : C = (∅ : TarskiSet.{u})
  · have hf0 : f = (∅ : TarskiSet.{u}) := hf.2.2 hC
    have happ : BINOP_1.apply2 f x y = (∅ : TarskiSet.{u}) := by
      rw [BINOP_1.apply2, hf0]
      exact FUNCT_1.apply_of_not_mem (fun hm =>
        (XBOOLE_0.empty_iff _).mp (RELAT_1.th38.1 ▸ hm))
    rw [happ, hC]
    exact (SUBSET_1.isElement_iff_empty (fun ⟨z, hz⟩ => (XBOOLE_0.empty_iff z).mp hz)).mpr
      (fun ⟨z, hz⟩ => (XBOOLE_0.empty_iff z).mp hz)
  · exact BINOP_1.apply2_isElement hC hC hf hx hy

/-! ## Additive structures: `AddMagma` and `AddLoopStr` -/

/-- Mizar `struct (1-sorted) addMagma (# carrier -> set, addF -> BinOp of the carrier #)`. -/
structure AddMagma.{u} extends STRUCT_0.OneSorted.{u} where
  addF : TarskiSet.{u}
  addF_binOp : BINOP_1.isBinOp addF carrier

/-- `ALGSTR_0:def 1` — `x + y = (the addF of M).(x, y)`. -/
noncomputable def add (M : AddMagma.{u}) (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  BINOP_1.apply2 M.addF x y

theorem add_isElement (M : AddMagma.{u}) {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x M.toOneSorted) (hy : STRUCT_0.isElement y M.toOneSorted) :
    STRUCT_0.isElement (add M x y) M.toOneSorted :=
  binOp_apply2_isElement M.addF_binOp hx hy

/-- `ALGSTR_0:def 2` — `Trivial-addMagma = addMagma(# 1, op2 #)`. -/
noncomputable def TrivialAddMagma : AddMagma.{u} :=
  { carrier := CARD_1.num1
    addF := FUNCT_5.op2
    addF_binOp := FUNCT_5.op2_isBinOp }

theorem TrivialAddMagma_isOneElement :
    STRUCT_0.isCElement CARD_1.num1 TrivialAddMagma.toOneSorted :=
  num1_isOneElement

theorem exists_oneElement_AddMagma :
    ∃ M : AddMagma.{u}, STRUCT_0.isCElement CARD_1.num1 M.toOneSorted :=
  ⟨TrivialAddMagma, TrivialAddMagma_isOneElement⟩

/-- `ALGSTR_0:def 3` — `x is left_add-cancelable`. -/
def isLeftAddCancelableElem (M : AddMagma.{u}) (x : TarskiSet.{u}) : Prop :=
  ∀ y z, STRUCT_0.isElement y M.toOneSorted → STRUCT_0.isElement z M.toOneSorted →
    add M x y = add M x z → y = z

/-- `ALGSTR_0:def 4` — `x is right_add-cancelable`. -/
def isRightAddCancelableElem (M : AddMagma.{u}) (x : TarskiSet.{u}) : Prop :=
  ∀ y z, STRUCT_0.isElement y M.toOneSorted → STRUCT_0.isElement z M.toOneSorted →
    add M y x = add M z x → y = z

/-- `ALGSTR_0:def 5` — `x is add-cancelable`. -/
def isAddCancelableElem (M : AddMagma.{u}) (x : TarskiSet.{u}) : Prop :=
  isRightAddCancelableElem M x ∧ isLeftAddCancelableElem M x

/-- `ALGSTR_0:def 6` — `M is left_add-cancelable`. -/
def isLeftAddCancelable (M : AddMagma.{u}) : Prop :=
  ∀ x, STRUCT_0.isElement x M.toOneSorted → isLeftAddCancelableElem M x

/-- `ALGSTR_0:def 7` — `M is right_add-cancelable`. -/
def isRightAddCancelable (M : AddMagma.{u}) : Prop :=
  ∀ x, STRUCT_0.isElement x M.toOneSorted → isRightAddCancelableElem M x

/-- `ALGSTR_0:def 8` — `M is add-cancelable`. -/
def isAddCancelable (M : AddMagma.{u}) : Prop :=
  isRightAddCancelable M ∧ isLeftAddCancelable M

theorem TrivialAddMagma_isAddCancelable : isAddCancelable (TrivialAddMagma.{u}) := by
  have htr : STRUCT_0.isTrivial TrivialAddMagma.toOneSorted :=
    (STRUCT_0.nonEmpty_trivial_of_isOneElement TrivialAddMagma_isOneElement).2
  refine ⟨fun _ _ y z hy hz _ => (STRUCT_0.def10 _).mp htr y z hy hz,
    fun _ _ y z hy hz _ => (STRUCT_0.def10 _).mp htr y z hy hz⟩

theorem exists_addCancelable_oneElement_AddMagma :
    ∃ M : AddMagma.{u}, isAddCancelable M ∧ STRUCT_0.isCElement CARD_1.num1 M.toOneSorted :=
  ⟨TrivialAddMagma, TrivialAddMagma_isAddCancelable, TrivialAddMagma_isOneElement⟩

/-- Mizar `struct (ZeroStr, addMagma) addLoopStr`. -/
structure AddLoopStr.{u} extends STRUCT_0.ZeroStr.{u}, AddMagma.{u}

/-- `ALGSTR_0:def 9` — `Trivial-addLoopStr = addLoopStr(# 1, op2, op0 #)`. -/
noncomputable def TrivialAddLoopStr : AddLoopStr.{u} :=
  { carrier := CARD_1.num1
    ZeroF := FUNCT_5.op0
    zeroF_elem := op0_isElement_num1
    addF := FUNCT_5.op2
    addF_binOp := FUNCT_5.op2_isBinOp }

theorem TrivialAddLoopStr_isOneElement :
    STRUCT_0.isCElement CARD_1.num1 TrivialAddLoopStr.toOneSorted :=
  num1_isOneElement

theorem exists_oneElement_AddLoopStr :
    ∃ M : AddLoopStr.{u}, STRUCT_0.isCElement CARD_1.num1 M.toOneSorted :=
  ⟨TrivialAddLoopStr, TrivialAddLoopStr_isOneElement⟩

/-- `ALGSTR_0:def 10` — `x is left_complementable`. -/
def isLeftComplementableElem (M : AddLoopStr.{u}) (x : TarskiSet.{u}) : Prop :=
  ∃ y, STRUCT_0.isElement y M.toOneSorted ∧ add M.toAddMagma y x = STRUCT_0.zero M.toZeroStr

/-- `ALGSTR_0:def 11` — `x is right_complementable`. -/
def isRightComplementableElem (M : AddLoopStr.{u}) (x : TarskiSet.{u}) : Prop :=
  ∃ y, STRUCT_0.isElement y M.toOneSorted ∧ add M.toAddMagma x y = STRUCT_0.zero M.toZeroStr

/-- `ALGSTR_0:def 12` — `x is complementable`. -/
def isComplementableElem (M : AddLoopStr.{u}) (x : TarskiSet.{u}) : Prop :=
  isRightComplementableElem M x ∧ isLeftComplementableElem M x

/-- `ALGSTR_0:def 13` — `-x` (left additive inverse of `x`, uniquely determined when
`x` is left-complementable and right-add-cancelable). -/
noncomputable def neg (M : AddLoopStr.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : isLeftComplementableElem M x then Classical.choose h else STRUCT_0.zero M.toZeroStr

theorem neg_isElement (M : AddLoopStr.{u}) (x : TarskiSet.{u}) :
    STRUCT_0.isElement (neg M x) M.toOneSorted := by
  classical
  unfold neg
  split
  · next h => exact (Classical.choose_spec h).1
  · exact STRUCT_0.zero_isElement M.toZeroStr

theorem neg_spec {M : AddLoopStr.{u}} {x : TarskiSet.{u}}
    (hlc : isLeftComplementableElem M x) :
    add M.toAddMagma (neg M x) x = STRUCT_0.zero M.toZeroStr := by
  classical
  unfold neg; rw [dite_eq_left hlc]
  exact (Classical.choose_spec hlc).2

theorem neg_unique {M : AddLoopStr.{u}} {x y : TarskiSet.{u}}
    (hlc : isLeftComplementableElem M x) (hrc : isRightAddCancelableElem M.toAddMagma x)
    (hy : STRUCT_0.isElement y M.toOneSorted)
    (heq : add M.toAddMagma y x = STRUCT_0.zero M.toZeroStr) :
    y = neg M x :=
  hrc y (neg M x) hy (neg_isElement M x) (heq.trans (neg_spec hlc).symm)

/-- `ALGSTR_0:def 14` — `v - w = v + (-w)`. -/
noncomputable def sub (V : AddLoopStr.{u}) (v w : TarskiSet.{u}) : TarskiSet.{u} :=
  add V.toAddMagma v (neg V w)

theorem sub_isElement (V : AddLoopStr.{u}) {v w : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted) :
    STRUCT_0.isElement (sub V v w) V.toOneSorted :=
  add_isElement V.toAddMagma hv (neg_isElement V w)

theorem TrivialAddLoopStr_isAddCancelable :
    isAddCancelable (TrivialAddLoopStr.{u}).toAddMagma :=
  TrivialAddMagma_isAddCancelable

/-- `ALGSTR_0:def 15` — `M is left_complementable`. -/
def isLeftComplementable (M : AddLoopStr.{u}) : Prop :=
  ∀ x, STRUCT_0.isElement x M.toOneSorted → isLeftComplementableElem M x

/-- `ALGSTR_0:def 16` — `M is right_complementable`. -/
def isRightComplementable (M : AddLoopStr.{u}) : Prop :=
  ∀ x, STRUCT_0.isElement x M.toOneSorted → isRightComplementableElem M x

/-- `ALGSTR_0:def 17` — `M is complementable`. -/
def isComplementable (M : AddLoopStr.{u}) : Prop :=
  isRightComplementable M ∧ isLeftComplementable M

theorem TrivialAddLoopStr_isComplementable : isComplementable (TrivialAddLoopStr.{u}) := by
  have htr : STRUCT_0.isTrivial TrivialAddLoopStr.toOneSorted :=
    (STRUCT_0.nonEmpty_trivial_of_isOneElement TrivialAddLoopStr_isOneElement).2
  refine ⟨fun x hx => ⟨x, hx, (STRUCT_0.def10 _).mp htr _ _
      (add_isElement _ hx hx) (STRUCT_0.zero_isElement _)⟩,
    fun x hx => ⟨x, hx, (STRUCT_0.def10 _).mp htr _ _
      (add_isElement _ hx hx) (STRUCT_0.zero_isElement _)⟩⟩

theorem exists_complementable_addCancelable_oneElement_AddLoopStr :
    ∃ M : AddLoopStr.{u}, isComplementable M ∧ isAddCancelable M.toAddMagma ∧
      STRUCT_0.isCElement CARD_1.num1 M.toOneSorted :=
  ⟨TrivialAddLoopStr, TrivialAddLoopStr_isComplementable,
    TrivialAddLoopStr_isAddCancelable, TrivialAddLoopStr_isOneElement⟩

/-! ## Multiplicative structures: `MultMagma` and `MultLoopStr` -/

/-- Mizar `struct (1-sorted) multMagma (# carrier -> set, multF -> BinOp of the carrier #)`. -/
structure MultMagma.{u} extends STRUCT_0.OneSorted.{u} where
  multF : TarskiSet.{u}
  multF_binOp : BINOP_1.isBinOp multF carrier

/-- `ALGSTR_0:def 18` — `x * y = (the multF of M).(x, y)`. -/
noncomputable def mul (M : MultMagma.{u}) (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  BINOP_1.apply2 M.multF x y

theorem mul_isElement (M : MultMagma.{u}) {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x M.toOneSorted) (hy : STRUCT_0.isElement y M.toOneSorted) :
    STRUCT_0.isElement (mul M x y) M.toOneSorted :=
  binOp_apply2_isElement M.multF_binOp hx hy

/-- `ALGSTR_0:def 19` — `Trivial-multMagma = multMagma(# 1, op2 #)`. -/
noncomputable def TrivialMultMagma : MultMagma.{u} :=
  { carrier := CARD_1.num1
    multF := FUNCT_5.op2
    multF_binOp := FUNCT_5.op2_isBinOp }

theorem TrivialMultMagma_isOneElement :
    STRUCT_0.isCElement CARD_1.num1 TrivialMultMagma.toOneSorted :=
  num1_isOneElement

theorem exists_oneElement_MultMagma :
    ∃ M : MultMagma.{u}, STRUCT_0.isCElement CARD_1.num1 M.toOneSorted :=
  ⟨TrivialMultMagma, TrivialMultMagma_isOneElement⟩

/-- `ALGSTR_0:def 20` — `x is left_mult-cancelable`. -/
def isLeftMultCancelableElem (M : MultMagma.{u}) (x : TarskiSet.{u}) : Prop :=
  ∀ y z, STRUCT_0.isElement y M.toOneSorted → STRUCT_0.isElement z M.toOneSorted →
    mul M x y = mul M x z → y = z

/-- `ALGSTR_0:def 21` — `x is right_mult-cancelable`. -/
def isRightMultCancelableElem (M : MultMagma.{u}) (x : TarskiSet.{u}) : Prop :=
  ∀ y z, STRUCT_0.isElement y M.toOneSorted → STRUCT_0.isElement z M.toOneSorted →
    mul M y x = mul M z x → y = z

/-- `ALGSTR_0:def 22` — `x is mult-cancelable`. -/
def isMultCancelableElem (M : MultMagma.{u}) (x : TarskiSet.{u}) : Prop :=
  isRightMultCancelableElem M x ∧ isLeftMultCancelableElem M x

/-- `ALGSTR_0:def 23` — `M is left_mult-cancelable`. -/
def isLeftMultCancelable (M : MultMagma.{u}) : Prop :=
  ∀ x, STRUCT_0.isElement x M.toOneSorted → isLeftMultCancelableElem M x

/-- `ALGSTR_0:def 24` — `M is right_mult-cancelable`. -/
def isRightMultCancelable (M : MultMagma.{u}) : Prop :=
  ∀ x, STRUCT_0.isElement x M.toOneSorted → isRightMultCancelableElem M x

/-- `ALGSTR_0:def 25` — `M is mult-cancelable`. -/
def isMultCancelable (M : MultMagma.{u}) : Prop :=
  isRightMultCancelable M ∧ isLeftMultCancelable M

theorem TrivialMultMagma_isMultCancelable : isMultCancelable (TrivialMultMagma.{u}) := by
  have htr : STRUCT_0.isTrivial TrivialMultMagma.toOneSorted :=
    (STRUCT_0.nonEmpty_trivial_of_isOneElement TrivialMultMagma_isOneElement).2
  refine ⟨fun _ _ y z hy hz _ => (STRUCT_0.def10 _).mp htr y z hy hz,
    fun _ _ y z hy hz _ => (STRUCT_0.def10 _).mp htr y z hy hz⟩

theorem exists_multCancelable_oneElement_MultMagma :
    ∃ M : MultMagma.{u}, isMultCancelable M ∧ STRUCT_0.isCElement CARD_1.num1 M.toOneSorted :=
  ⟨TrivialMultMagma, TrivialMultMagma_isMultCancelable, TrivialMultMagma_isOneElement⟩

/-- Mizar `struct (OneStr, multMagma) multLoopStr`. -/
structure MultLoopStr.{u} extends STRUCT_0.OneStr.{u}, MultMagma.{u}

/-- `ALGSTR_0:def 26` — `Trivial-multLoopStr = multLoopStr(# 1, op2, op0 #)`. -/
noncomputable def TrivialMultLoopStr : MultLoopStr.{u} :=
  { carrier := CARD_1.num1
    OneF := FUNCT_5.op0
    oneF_elem := op0_isElement_num1
    multF := FUNCT_5.op2
    multF_binOp := FUNCT_5.op2_isBinOp }

theorem TrivialMultLoopStr_isOneElement :
    STRUCT_0.isCElement CARD_1.num1 TrivialMultLoopStr.toOneSorted :=
  num1_isOneElement

theorem exists_oneElement_MultLoopStr :
    ∃ M : MultLoopStr.{u}, STRUCT_0.isCElement CARD_1.num1 M.toOneSorted :=
  ⟨TrivialMultLoopStr, TrivialMultLoopStr_isOneElement⟩

theorem TrivialMultLoopStr_isMultCancelable :
    isMultCancelable (TrivialMultLoopStr.{u}).toMultMagma :=
  TrivialMultMagma_isMultCancelable

/-- `ALGSTR_0:def 27` — `x is left_invertible`. -/
def isLeftInvertibleElem (M : MultLoopStr.{u}) (x : TarskiSet.{u}) : Prop :=
  ∃ y, STRUCT_0.isElement y M.toOneSorted ∧ mul M.toMultMagma y x = STRUCT_0.one M.toOneStr

/-- `ALGSTR_0:def 28` — `x is right_invertible`. -/
def isRightInvertibleElem (M : MultLoopStr.{u}) (x : TarskiSet.{u}) : Prop :=
  ∃ y, STRUCT_0.isElement y M.toOneSorted ∧ mul M.toMultMagma x y = STRUCT_0.one M.toOneStr

/-- `ALGSTR_0:def 29` — `x is invertible`. -/
def isInvertibleElem (M : MultLoopStr.{u}) (x : TarskiSet.{u}) : Prop :=
  isRightInvertibleElem M x ∧ isLeftInvertibleElem M x

/-- `ALGSTR_0:def 30` — `/x` (left multiplicative inverse of `x`). -/
noncomputable def inv (M : MultLoopStr.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : isLeftInvertibleElem M x then Classical.choose h else STRUCT_0.one M.toOneStr

theorem inv_isElement (M : MultLoopStr.{u}) (x : TarskiSet.{u}) :
    STRUCT_0.isElement (inv M x) M.toOneSorted := by
  classical
  unfold inv
  split
  · next h => exact (Classical.choose_spec h).1
  · exact STRUCT_0.one_isElement M.toOneStr

theorem inv_spec {M : MultLoopStr.{u}} {x : TarskiSet.{u}}
    (hli : isLeftInvertibleElem M x) :
    mul M.toMultMagma (inv M x) x = STRUCT_0.one M.toOneStr := by
  classical
  unfold inv; rw [dite_eq_left hli]
  exact (Classical.choose_spec hli).2

theorem inv_unique {M : MultLoopStr.{u}} {x y : TarskiSet.{u}}
    (hli : isLeftInvertibleElem M x) (hrc : isRightMultCancelableElem M.toMultMagma x)
    (hy : STRUCT_0.isElement y M.toOneSorted)
    (heq : mul M.toMultMagma y x = STRUCT_0.one M.toOneStr) :
    y = inv M x :=
  hrc y (inv M x) hy (inv_isElement M x) (heq.trans (inv_spec hli).symm)

/-- `ALGSTR_0:def 31` — `M is left_invertible`. -/
def isLeftInvertible (M : MultLoopStr.{u}) : Prop :=
  ∀ x, STRUCT_0.isElement x M.toOneSorted → isLeftInvertibleElem M x

/-- `ALGSTR_0:def 32` — `M is right_invertible`. -/
def isRightInvertible (M : MultLoopStr.{u}) : Prop :=
  ∀ x, STRUCT_0.isElement x M.toOneSorted → isRightInvertibleElem M x

/-- `ALGSTR_0:def 33` — `M is invertible`. -/
def isInvertible (M : MultLoopStr.{u}) : Prop :=
  isRightInvertible M ∧ isLeftInvertible M

theorem TrivialMultLoopStr_isInvertible : isInvertible (TrivialMultLoopStr.{u}) := by
  have htr : STRUCT_0.isTrivial TrivialMultLoopStr.toOneSorted :=
    (STRUCT_0.nonEmpty_trivial_of_isOneElement TrivialMultLoopStr_isOneElement).2
  refine ⟨fun x hx => ⟨x, hx, (STRUCT_0.def10 _).mp htr _ _
      (mul_isElement _ hx hx) (STRUCT_0.one_isElement _)⟩,
    fun x hx => ⟨x, hx, (STRUCT_0.def10 _).mp htr _ _
      (mul_isElement _ hx hx) (STRUCT_0.one_isElement _)⟩⟩

theorem exists_invertible_multCancelable_oneElement_MultLoopStr :
    ∃ M : MultLoopStr.{u}, isInvertible M ∧ isMultCancelable M.toMultMagma ∧
      STRUCT_0.isCElement CARD_1.num1 M.toOneSorted :=
  ⟨TrivialMultLoopStr, TrivialMultLoopStr_isInvertible,
    TrivialMultLoopStr_isMultCancelable, TrivialMultLoopStr_isOneElement⟩

/-! ## Almost-invertible structures: `MultLoopStr0` (`multLoopStr_0`) -/

/-- Mizar `struct (multLoopStr, ZeroOneStr) multLoopStr_0`. -/
structure MultLoopStr0.{u} extends MultLoopStr.{u}, STRUCT_0.ZeroOneStr.{u}

/-- `ALGSTR_0:def 34` — `Trivial-multLoopStr_0 = multLoopStr_0(# 1, op2, op0, op0 #)`. -/
noncomputable def TrivialMultLoopStr0 : MultLoopStr0.{u} :=
  { carrier := CARD_1.num1
    OneF := FUNCT_5.op0
    oneF_elem := op0_isElement_num1
    ZeroF := FUNCT_5.op0
    zeroF_elem := op0_isElement_num1
    multF := FUNCT_5.op2
    multF_binOp := FUNCT_5.op2_isBinOp }

theorem TrivialMultLoopStr0_isOneElement :
    STRUCT_0.isCElement CARD_1.num1 TrivialMultLoopStr0.toOneSorted :=
  num1_isOneElement

theorem exists_oneElement_MultLoopStr0 :
    ∃ M : MultLoopStr0.{u}, STRUCT_0.isCElement CARD_1.num1 M.toOneSorted :=
  ⟨TrivialMultLoopStr0, TrivialMultLoopStr0_isOneElement⟩

/-- `ALGSTR_0:def 35` — `x"` (inverse in `multLoopStr_0`, `0.M` when not left-invertible
and right-mult-cancelable). -/
noncomputable def inv0 (M : MultLoopStr0.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : isLeftInvertibleElem M.toMultLoopStr x ∧
      isRightMultCancelableElem M.toMultMagma x then
    Classical.choose h.1
  else
    STRUCT_0.zero M.toZeroStr

theorem inv0_isElement (M : MultLoopStr0.{u}) (x : TarskiSet.{u}) :
    STRUCT_0.isElement (inv0 M x) M.toOneSorted := by
  classical
  unfold inv0
  split
  · next h => exact (Classical.choose_spec h.1).1
  · exact STRUCT_0.zero_isElement M.toZeroStr

theorem inv0_spec_of_inv {M : MultLoopStr0.{u}} {x : TarskiSet.{u}}
    (hli : isLeftInvertibleElem M.toMultLoopStr x)
    (hrc : isRightMultCancelableElem M.toMultMagma x) :
    mul M.toMultMagma (inv0 M x) x = STRUCT_0.one M.toOneStr := by
  classical
  unfold inv0; rw [dite_eq_left ⟨hli, hrc⟩]
  exact (Classical.choose_spec hli).2

theorem inv0_spec_of_not_inv {M : MultLoopStr0.{u}} {x : TarskiSet.{u}}
    (h : ¬ (isLeftInvertibleElem M.toMultLoopStr x ∧
      isRightMultCancelableElem M.toMultMagma x)) :
    inv0 M x = STRUCT_0.zero M.toZeroStr := by
  classical
  unfold inv0; rw [dite_eq_right h]

theorem inv0_unique {M : MultLoopStr0.{u}} {x y : TarskiSet.{u}}
    (hli : isLeftInvertibleElem M.toMultLoopStr x)
    (hrc : isRightMultCancelableElem M.toMultMagma x)
    (hy : STRUCT_0.isElement y M.toOneSorted)
    (heq : mul M.toMultMagma y x = STRUCT_0.one M.toOneStr) :
    y = inv0 M x :=
  hrc y (inv0 M x) hy (inv0_isElement M x) (heq.trans (inv0_spec_of_inv hli hrc).symm)

/-- `ALGSTR_0:def 36` — `M is almost_left_cancelable`. -/
def isAlmostLeftCancelable (M : MultLoopStr0.{u}) : Prop :=
  ∀ x, STRUCT_0.isElement x M.toOneSorted → x ≠ STRUCT_0.zero M.toZeroStr →
    isLeftMultCancelableElem M.toMultMagma x

/-- `ALGSTR_0:def 37` — `M is almost_right_cancelable`. -/
def isAlmostRightCancelable (M : MultLoopStr0.{u}) : Prop :=
  ∀ x, STRUCT_0.isElement x M.toOneSorted → x ≠ STRUCT_0.zero M.toZeroStr →
    isRightMultCancelableElem M.toMultMagma x

/-- `ALGSTR_0:def 38` — `M is almost_cancelable`. -/
def isAlmostCancelable (M : MultLoopStr0.{u}) : Prop :=
  isAlmostLeftCancelable M ∧ isAlmostRightCancelable M

theorem TrivialMultLoopStr0_isAlmostCancelable :
    isAlmostCancelable (TrivialMultLoopStr0.{u}) := by
  have htr : STRUCT_0.isTrivial TrivialMultLoopStr0.toOneSorted :=
    (STRUCT_0.nonEmpty_trivial_of_isOneElement TrivialMultLoopStr0_isOneElement).2
  refine ⟨fun _ _ _ y z hy hz _ => (STRUCT_0.def10 _).mp htr y z hy hz,
    fun _ _ _ y z hy hz _ => (STRUCT_0.def10 _).mp htr y z hy hz⟩

theorem exists_almostCancelable_oneElement_MultLoopStr0 :
    ∃ M : MultLoopStr0.{u}, isAlmostCancelable M ∧
      STRUCT_0.isCElement CARD_1.num1 M.toOneSorted :=
  ⟨TrivialMultLoopStr0, TrivialMultLoopStr0_isAlmostCancelable, TrivialMultLoopStr0_isOneElement⟩

/-- `ALGSTR_0:def 39` — `M is almost_left_invertible`. -/
def isAlmostLeftInvertible (M : MultLoopStr0.{u}) : Prop :=
  ∀ x, STRUCT_0.isElement x M.toOneSorted → x ≠ STRUCT_0.zero M.toZeroStr →
    isLeftInvertibleElem M.toMultLoopStr x

/-- `ALGSTR_0:def 40` — `M is almost_right_invertible`. -/
def isAlmostRightInvertible (M : MultLoopStr0.{u}) : Prop :=
  ∀ x, STRUCT_0.isElement x M.toOneSorted → x ≠ STRUCT_0.zero M.toZeroStr →
    isRightInvertibleElem M.toMultLoopStr x

/-- `ALGSTR_0:def 41` — `M is almost_invertible`. -/
def isAlmostInvertible (M : MultLoopStr0.{u}) : Prop :=
  isAlmostRightInvertible M ∧ isAlmostLeftInvertible M

theorem TrivialMultLoopStr0_isAlmostInvertible :
    isAlmostInvertible (TrivialMultLoopStr0.{u}) := by
  have htr : STRUCT_0.isTrivial TrivialMultLoopStr0.toOneSorted :=
    (STRUCT_0.nonEmpty_trivial_of_isOneElement TrivialMultLoopStr0_isOneElement).2
  refine ⟨fun x hx _ => ⟨x, hx, (STRUCT_0.def10 _).mp htr _ _
      (mul_isElement _ hx hx) (STRUCT_0.one_isElement _)⟩,
    fun x hx _ => ⟨x, hx, (STRUCT_0.def10 _).mp htr _ _
      (mul_isElement _ hx hx) (STRUCT_0.one_isElement _)⟩⟩

theorem exists_almostInvertible_almostCancelable_oneElement_MultLoopStr0 :
    ∃ M : MultLoopStr0.{u}, isAlmostInvertible M ∧ isAlmostCancelable M ∧
      STRUCT_0.isCElement CARD_1.num1 M.toOneSorted :=
  ⟨TrivialMultLoopStr0, TrivialMultLoopStr0_isAlmostInvertible,
    TrivialMultLoopStr0_isAlmostCancelable, TrivialMultLoopStr0_isOneElement⟩

/-! ## Double algebraic structures: `DoubleLoopStr` -/

/-- Mizar `struct (addLoopStr, multLoopStr_0) doubleLoopStr`. -/
structure DoubleLoopStr.{u} extends AddLoopStr.{u}, MultLoopStr0.{u}

/-- `ALGSTR_0:def 42` — `Trivial-doubleLoopStr = doubleLoopStr(# 1, op2, op2, op0, op0 #)`. -/
noncomputable def TrivialDoubleLoopStr : DoubleLoopStr.{u} :=
  { carrier := CARD_1.num1
    ZeroF := FUNCT_5.op0
    zeroF_elem := op0_isElement_num1
    addF := FUNCT_5.op2
    addF_binOp := FUNCT_5.op2_isBinOp
    OneF := FUNCT_5.op0
    oneF_elem := op0_isElement_num1
    multF := FUNCT_5.op2
    multF_binOp := FUNCT_5.op2_isBinOp }

theorem TrivialDoubleLoopStr_isOneElement :
    STRUCT_0.isCElement CARD_1.num1 TrivialDoubleLoopStr.toOneSorted :=
  num1_isOneElement

theorem exists_oneElement_DoubleLoopStr :
    ∃ M : DoubleLoopStr.{u}, STRUCT_0.isCElement CARD_1.num1 M.toOneSorted :=
  ⟨TrivialDoubleLoopStr, TrivialDoubleLoopStr_isOneElement⟩

end ALGSTR_0
