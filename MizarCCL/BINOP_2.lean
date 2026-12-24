module

public import MizarCCL.SETWISEO
public import MizarCCL.RAT_1
public import MizarCCL.NAT_1

/-
Copyright (c) 2004-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/binop_2.miz`.
Authors: Library Committee (Mizar), Lars Warren Ericson (Lean 4).
-/

/-!
# Binary Operations on Numbers

1–1 Lean 4 translation of Mizar article `BINOP_2` (`vendor/mml/binop_2.miz`).
Defines the standard unary and binary operations on `COMPLEX`, `REAL`, `RAT`,
`INT`, and `NAT` (`comp*`, `inv*`, `add*`, `diff*`, `mult*`, `div*`),
proves their 22 definition/uniqueness schemes, commutativity, associativity,
existence of unity (`having_a_unity`), and identifies `the_unity_wrt` for
each of the 10 addition and multiplication operations (`th1`–`th10`).
-/

@[expose] public section

universe u

open TarskiSet TARSKI XCMPLX_0 XREAL_0
local prefix:75 "-ᶜ " => XCMPLX_0.neg
local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div

namespace BINOP_2

/-! ## Helpers for membership in number domains -/

private theorem nat_nonempty : (NUMBERS.NAT : TarskiSet.{u}) ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff ∅).mp (h ▸ (ORDINAL1.def12 ∅).mp ORDINAL1.empty_isNatural)

private theorem int_nonempty : (NUMBERS.INT : TarskiSet.{u}) ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff ∅).mp (h ▸ (NUMBERS.th17 ∅ ((ORDINAL1.def12 ∅).mp ORDINAL1.empty_isNatural)))

private theorem rat_nonempty : (NUMBERS.RAT : TarskiSet.{u}) ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff ∅).mp (h ▸ (NUMBERS.th18 ∅ ((ORDINAL1.def12 ∅).mp ORDINAL1.empty_isNatural)))

private theorem real_nonempty : (NUMBERS.REAL : TarskiSet.{u}) ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff ∅).mp (h ▸ (NUMBERS.th19 ∅ ((ORDINAL1.def12 ∅).mp ORDINAL1.empty_isNatural)))

private theorem complex_nonempty : (NUMBERS.COMPLEX : TarskiSet.{u}) ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff ∅).mp (h ▸ (NUMBERS.th20 ∅ ((ORDINAL1.def12 ∅).mp ORDINAL1.empty_isNatural)))

private theorem ne_to_not_empty {A : TarskiSet.{u}} (h : A ≠ ∅) : ¬ XBOOLE_0.isEmpty A :=
  fun he => h (XBOOLE_0.empty_eq he)

private theorem elem_mem {x A : TarskiSet.{u}} (hA : A ≠ ∅) (hx : SUBSET_1.isElement x A) : x ∈ A :=
  SUBSET_1.isElement_mem (ne_to_not_empty hA) hx

private theorem mem_complex_iff {x : TarskiSet.{u}} : x ∈ NUMBERS.COMPLEX ↔ isComplex x := Iff.rfl
private theorem mem_real_iff {x : TarskiSet.{u}} : x ∈ NUMBERS.REAL ↔ isReal x := Iff.rfl
private theorem mem_rat_iff {x : TarskiSet.{u}} : x ∈ NUMBERS.RAT ↔ RAT_1.isRational x := Iff.rfl
private theorem mem_int_iff {x : TarskiSet.{u}} : x ∈ NUMBERS.INT ↔ INT_1.isInteger x := Iff.rfl
private theorem mem_nat_iff {x : TarskiSet.{u}} : x ∈ NUMBERS.NAT ↔ ORDINAL1.isNatural x :=
  (ORDINAL1.def12 x).symm

private theorem isReal_isComplex {x : TarskiSet.{u}} (h : isReal x) : isComplex x :=
  XCMPLX_0.real_isComplex h
private theorem isRat_isComplex {x : TarskiSet.{u}} (h : RAT_1.isRational x) : isComplex x :=
  isReal_isComplex (RAT_1.rational_isReal h)
private theorem isInt_isComplex {x : TarskiSet.{u}} (h : INT_1.isInteger x) : isComplex x :=
  isReal_isComplex (INT_1.integer_isReal h)
private theorem isNat_isComplex {x : TarskiSet.{u}} (h : ORDINAL1.isNatural x) : isComplex x :=
  isReal_isComplex (NUMBERS.th19 x ((ORDINAL1.def12 x).mp h))

/-! ## Registration: every Element of RAT is rational -/

/-- Registration: every `Element of RAT` is rational. -/
theorem elem_RAT_isRational {w : TarskiSet.{u}} (hw : SUBSET_1.isElement w NUMBERS.RAT) :
    RAT_1.isRational w :=
  elem_mem rat_nonempty hw

/-! ## Uniqueness schemes (`FuncDefUniq`, `BinOpDefuniq`, and typed variants) -/

/-- `BINOP_2:sch FuncDefUniq`: uniqueness of a function `C -> D` given pointwise values. -/
theorem sch_FuncDefUniq {C D : TarskiSet.{u}} (_hC : C ≠ ∅) (_hD : D ≠ ∅)
    (F : TarskiSet.{u} → TarskiSet.{u}) {f1 f2 : TarskiSet.{u}}
    (hf1 : FUNCT_2.isFunctionOf f1 C D) (hf2 : FUNCT_2.isFunctionOf f2 C D)
    (h1 : ∀ x, SUBSET_1.isElement x C → FUNCT_1.apply f1 x = F x)
    (h2 : ∀ x, SUBSET_1.isElement x C → FUNCT_1.apply f2 x = F x) :
    f1 = f2 :=
  FUNCT_2.th63 hf1 hf2 fun x hx =>
    (h1 x (SUBSET_1.isElement_of hx)).trans (h2 x (SUBSET_1.isElement_of hx)).symm

/-- `BINOP_2:sch BinOpDefuniq`: uniqueness of a `BinOp of A` given pointwise values. -/
theorem sch_BinOpDefuniq {A : TarskiSet.{u}} (_hA : A ≠ ∅)
    (O : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}) {o1 o2 : TarskiSet.{u}}
    (ho1 : BINOP_1.isBinOp o1 A) (ho2 : BINOP_1.isBinOp o2 A)
    (h1 : ∀ a b, SUBSET_1.isElement a A → SUBSET_1.isElement b A → BINOP_1.apply2 o1 a b = O a b)
    (h2 : ∀ a b, SUBSET_1.isElement a A → SUBSET_1.isElement b A → BINOP_1.apply2 o2 a b = O a b) :
    o1 = o2 :=
  BINOP_1.th2 ho1 ho2 fun a b ha hb => (h1 a b ha hb).trans (h2 a b ha hb).symm

/-- `BINOP_2:sch CFuncDefUniq` -/
theorem sch_CFuncDefUniq (F : TarskiSet.{u} → TarskiSet.{u}) {f1 f2 : TarskiSet.{u}}
    (hf1 : BINOP_1.isUnOp f1 NUMBERS.COMPLEX) (hf2 : BINOP_1.isUnOp f2 NUMBERS.COMPLEX)
    (h1 : ∀ x, isComplex x → FUNCT_1.apply f1 x = F x)
    (h2 : ∀ x, isComplex x → FUNCT_1.apply f2 x = F x) :
    f1 = f2 :=
  FUNCT_2.th63 hf1 hf2 fun x hx => (h1 x hx).trans (h2 x hx).symm

/-- `BINOP_2:sch RFuncDefUniq` -/
theorem sch_RFuncDefUniq (F : TarskiSet.{u} → TarskiSet.{u}) {f1 f2 : TarskiSet.{u}}
    (hf1 : BINOP_1.isUnOp f1 NUMBERS.REAL) (hf2 : BINOP_1.isUnOp f2 NUMBERS.REAL)
    (h1 : ∀ x, isReal x → FUNCT_1.apply f1 x = F x)
    (h2 : ∀ x, isReal x → FUNCT_1.apply f2 x = F x) :
    f1 = f2 :=
  FUNCT_2.th63 hf1 hf2 fun x hx => (h1 x hx).trans (h2 x hx).symm

/-- `BINOP_2:sch WFuncDefUniq` -/
theorem sch_WFuncDefUniq (F : TarskiSet.{u} → TarskiSet.{u}) {f1 f2 : TarskiSet.{u}}
    (hf1 : BINOP_1.isUnOp f1 NUMBERS.RAT) (hf2 : BINOP_1.isUnOp f2 NUMBERS.RAT)
    (h1 : ∀ x, RAT_1.isRational x → FUNCT_1.apply f1 x = F x)
    (h2 : ∀ x, RAT_1.isRational x → FUNCT_1.apply f2 x = F x) :
    f1 = f2 :=
  FUNCT_2.th63 hf1 hf2 fun x hx => (h1 x hx).trans (h2 x hx).symm

/-- `BINOP_2:sch IFuncDefUniq` -/
theorem sch_IFuncDefUniq (F : TarskiSet.{u} → TarskiSet.{u}) {f1 f2 : TarskiSet.{u}}
    (hf1 : BINOP_1.isUnOp f1 NUMBERS.INT) (hf2 : BINOP_1.isUnOp f2 NUMBERS.INT)
    (h1 : ∀ x, INT_1.isInteger x → FUNCT_1.apply f1 x = F x)
    (h2 : ∀ x, INT_1.isInteger x → FUNCT_1.apply f2 x = F x) :
    f1 = f2 :=
  FUNCT_2.th63 hf1 hf2 fun x hx => (h1 x hx).trans (h2 x hx).symm

/-- `BINOP_2:sch NFuncDefUniq` -/
theorem sch_NFuncDefUniq (F : TarskiSet.{u} → TarskiSet.{u}) {f1 f2 : TarskiSet.{u}}
    (hf1 : BINOP_1.isUnOp f1 NUMBERS.NAT) (hf2 : BINOP_1.isUnOp f2 NUMBERS.NAT)
    (h1 : ∀ x, ORDINAL1.isNatural x → FUNCT_1.apply f1 x = F x)
    (h2 : ∀ x, ORDINAL1.isNatural x → FUNCT_1.apply f2 x = F x) :
    f1 = f2 :=
  FUNCT_2.th63 hf1 hf2 fun x hx =>
    (h1 x ((ORDINAL1.def12 x).mpr hx)).trans (h2 x ((ORDINAL1.def12 x).mpr hx)).symm

/-- `BINOP_2:sch CBinOpDefuniq` -/
theorem sch_CBinOpDefuniq (O : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}) {o1 o2 : TarskiSet.{u}}
    (ho1 : BINOP_1.isBinOp o1 NUMBERS.COMPLEX) (ho2 : BINOP_1.isBinOp o2 NUMBERS.COMPLEX)
    (h1 : ∀ a b, isComplex a → isComplex b → BINOP_1.apply2 o1 a b = O a b)
    (h2 : ∀ a b, isComplex a → isComplex b → BINOP_1.apply2 o2 a b = O a b) :
    o1 = o2 :=
  BINOP_1.th1 ho1 ho2 fun a b ha hb => (h1 a b ha hb).trans (h2 a b ha hb).symm

/-- `BINOP_2:sch RBinOpDefuniq` -/
theorem sch_RBinOpDefuniq (O : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}) {o1 o2 : TarskiSet.{u}}
    (ho1 : BINOP_1.isBinOp o1 NUMBERS.REAL) (ho2 : BINOP_1.isBinOp o2 NUMBERS.REAL)
    (h1 : ∀ a b, isReal a → isReal b → BINOP_1.apply2 o1 a b = O a b)
    (h2 : ∀ a b, isReal a → isReal b → BINOP_1.apply2 o2 a b = O a b) :
    o1 = o2 :=
  BINOP_1.th1 ho1 ho2 fun a b ha hb => (h1 a b ha hb).trans (h2 a b ha hb).symm

/-- `BINOP_2:sch WBinOpDefuniq` -/
theorem sch_WBinOpDefuniq (O : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}) {o1 o2 : TarskiSet.{u}}
    (ho1 : BINOP_1.isBinOp o1 NUMBERS.RAT) (ho2 : BINOP_1.isBinOp o2 NUMBERS.RAT)
    (h1 : ∀ a b, RAT_1.isRational a → RAT_1.isRational b → BINOP_1.apply2 o1 a b = O a b)
    (h2 : ∀ a b, RAT_1.isRational a → RAT_1.isRational b → BINOP_1.apply2 o2 a b = O a b) :
    o1 = o2 :=
  BINOP_1.th1 ho1 ho2 fun a b ha hb => (h1 a b ha hb).trans (h2 a b ha hb).symm

/-- `BINOP_2:sch IBinOpDefuniq` -/
theorem sch_IBinOpDefuniq (O : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}) {o1 o2 : TarskiSet.{u}}
    (ho1 : BINOP_1.isBinOp o1 NUMBERS.INT) (ho2 : BINOP_1.isBinOp o2 NUMBERS.INT)
    (h1 : ∀ a b, INT_1.isInteger a → INT_1.isInteger b → BINOP_1.apply2 o1 a b = O a b)
    (h2 : ∀ a b, INT_1.isInteger a → INT_1.isInteger b → BINOP_1.apply2 o2 a b = O a b) :
    o1 = o2 :=
  BINOP_1.th1 ho1 ho2 fun a b ha hb => (h1 a b ha hb).trans (h2 a b ha hb).symm

/-- `BINOP_2:sch NBinOpDefuniq` -/
theorem sch_NBinOpDefuniq (O : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}) {o1 o2 : TarskiSet.{u}}
    (ho1 : BINOP_1.isBinOp o1 NUMBERS.NAT) (ho2 : BINOP_1.isBinOp o2 NUMBERS.NAT)
    (h1 : ∀ a b, ORDINAL1.isNatural a → ORDINAL1.isNatural b → BINOP_1.apply2 o1 a b = O a b)
    (h2 : ∀ a b, ORDINAL1.isNatural a → ORDINAL1.isNatural b → BINOP_1.apply2 o2 a b = O a b) :
    o1 = o2 :=
  BINOP_1.th1 ho1 ho2 fun a b ha hb =>
    (h1 a b ((ORDINAL1.def12 a).mpr ha) ((ORDINAL1.def12 b).mpr hb)).trans
    (h2 a b ((ORDINAL1.def12 a).mpr ha) ((ORDINAL1.def12 b).mpr hb)).symm

/-! ## Existence schemes (`CLambda2D`–`NLambda2D`, `CLambdaD`–`NLambdaD`) -/

/-- `BINOP_2:sch CLambda2D` -/
theorem sch_CLambda2D (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ x y, isComplex x → isComplex y → isComplex (F x y)) :
    ∃ f, BINOP_1.isBinOp f NUMBERS.COMPLEX ∧
      ∀ x y, isComplex x → isComplex y → BINOP_1.apply2 f x y = F x y :=
  BINOP_1.sch_Lambda2D NUMBERS.COMPLEX NUMBERS.COMPLEX NUMBERS.COMPLEX
    complex_nonempty complex_nonempty complex_nonempty F hF

/-- `BINOP_2:sch RLambda2D` -/
theorem sch_RLambda2D (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ x y, isReal x → isReal y → isReal (F x y)) :
    ∃ f, BINOP_1.isBinOp f NUMBERS.REAL ∧
      ∀ x y, isReal x → isReal y → BINOP_1.apply2 f x y = F x y :=
  BINOP_1.sch_Lambda2D NUMBERS.REAL NUMBERS.REAL NUMBERS.REAL
    real_nonempty real_nonempty real_nonempty F hF

/-- `BINOP_2:sch WLambda2D` -/
theorem sch_WLambda2D (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ x y, RAT_1.isRational x → RAT_1.isRational y → RAT_1.isRational (F x y)) :
    ∃ f, BINOP_1.isBinOp f NUMBERS.RAT ∧
      ∀ x y, RAT_1.isRational x → RAT_1.isRational y → BINOP_1.apply2 f x y = F x y :=
  BINOP_1.sch_Lambda2D NUMBERS.RAT NUMBERS.RAT NUMBERS.RAT
    rat_nonempty rat_nonempty rat_nonempty F hF

/-- `BINOP_2:sch ILambda2D` -/
theorem sch_ILambda2D (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ x y, INT_1.isInteger x → INT_1.isInteger y → INT_1.isInteger (F x y)) :
    ∃ f, BINOP_1.isBinOp f NUMBERS.INT ∧
      ∀ x y, INT_1.isInteger x → INT_1.isInteger y → BINOP_1.apply2 f x y = F x y :=
  BINOP_1.sch_Lambda2D NUMBERS.INT NUMBERS.INT NUMBERS.INT
    int_nonempty int_nonempty int_nonempty F hF

/-- `BINOP_2:sch NLambda2D` -/
theorem sch_NLambda2D (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ x y, ORDINAL1.isNatural x → ORDINAL1.isNatural y → ORDINAL1.isNatural (F x y)) :
    ∃ f, BINOP_1.isBinOp f NUMBERS.NAT ∧
      ∀ x y, ORDINAL1.isNatural x → ORDINAL1.isNatural y → BINOP_1.apply2 f x y = F x y := by
  obtain ⟨f, hf, hv⟩ := BINOP_1.sch_Lambda2D NUMBERS.NAT NUMBERS.NAT NUMBERS.NAT
    nat_nonempty nat_nonempty nat_nonempty F (fun x y hx hy =>
      (ORDINAL1.def12 _).mp (hF x y ((ORDINAL1.def12 x).mpr hx) ((ORDINAL1.def12 y).mpr hy)))
  exact ⟨f, hf, fun x y hx hy => hv x y ((ORDINAL1.def12 x).mp hx) ((ORDINAL1.def12 y).mp hy)⟩

/-- `BINOP_2:sch CLambdaD` -/
theorem sch_CLambdaD (F : TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ x, isComplex x → isComplex (F x)) :
    ∃ f, BINOP_1.isUnOp f NUMBERS.COMPLEX ∧
      ∀ x, isComplex x → FUNCT_1.apply f x = F x :=
  FUNCT_2.sch_LambdaD NUMBERS.COMPLEX NUMBERS.COMPLEX complex_nonempty complex_nonempty F hF

/-- `BINOP_2:sch RLambdaD` -/
theorem sch_RLambdaD (F : TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ x, isReal x → isReal (F x)) :
    ∃ f, BINOP_1.isUnOp f NUMBERS.REAL ∧
      ∀ x, isReal x → FUNCT_1.apply f x = F x :=
  FUNCT_2.sch_LambdaD NUMBERS.REAL NUMBERS.REAL real_nonempty real_nonempty F hF

/-- `BINOP_2:sch WLambdaD` -/
theorem sch_WLambdaD (F : TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ x, RAT_1.isRational x → RAT_1.isRational (F x)) :
    ∃ f, BINOP_1.isUnOp f NUMBERS.RAT ∧
      ∀ x, RAT_1.isRational x → FUNCT_1.apply f x = F x :=
  FUNCT_2.sch_LambdaD NUMBERS.RAT NUMBERS.RAT rat_nonempty rat_nonempty F hF

/-- `BINOP_2:sch ILambdaD` -/
theorem sch_ILambdaD (F : TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ x, INT_1.isInteger x → INT_1.isInteger (F x)) :
    ∃ f, BINOP_1.isUnOp f NUMBERS.INT ∧
      ∀ x, INT_1.isInteger x → FUNCT_1.apply f x = F x :=
  FUNCT_2.sch_LambdaD NUMBERS.INT NUMBERS.INT int_nonempty int_nonempty F hF

/-- `BINOP_2:sch NLambdaD` -/
theorem sch_NLambdaD (F : TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ x, ORDINAL1.isNatural x → ORDINAL1.isNatural (F x)) :
    ∃ f, BINOP_1.isUnOp f NUMBERS.NAT ∧
      ∀ x, ORDINAL1.isNatural x → FUNCT_1.apply f x = F x := by
  obtain ⟨f, hf, hv⟩ := FUNCT_2.sch_LambdaD NUMBERS.NAT NUMBERS.NAT nat_nonempty nat_nonempty F
    (fun x hx => (ORDINAL1.def12 _).mp (hF x ((ORDINAL1.def12 x).mpr hx)))
  exact ⟨f, hf, fun x hx => hv x ((ORDINAL1.def12 x).mp hx)⟩

/-! ## Element type redefinitions for `COMPLEX`, `REAL`, `RAT`, `INT`, `NAT` -/

theorem neg_isComplex_elem {c : TarskiSet.{u}} (hc : isComplex c) :
    SUBSET_1.isElement (-ᶜ c) NUMBERS.COMPLEX :=
  SUBSET_1.isElement_of (XCMPLX_0.neg_isComplex hc)
theorem inv_isComplex_elem {c : TarskiSet.{u}} (hc : isComplex c) :
    SUBSET_1.isElement (XCMPLX_0.inv c) NUMBERS.COMPLEX :=
  SUBSET_1.isElement_of (XCMPLX_0.inv_isComplex hc)
theorem add_isComplex_elem {c1 c2 : TarskiSet.{u}} (h1 : isComplex c1) (h2 : isComplex c2) :
    SUBSET_1.isElement (c1 +ᶜ c2) NUMBERS.COMPLEX :=
  SUBSET_1.isElement_of (XCMPLX_0.add_isComplex h1 h2)
theorem sub_isComplex_elem {c1 c2 : TarskiSet.{u}} (h1 : isComplex c1) (h2 : isComplex c2) :
    SUBSET_1.isElement (c1 -ᶜ c2) NUMBERS.COMPLEX :=
  SUBSET_1.isElement_of (XCMPLX_0.sub_isComplex h1 h2)
theorem mul_isComplex_elem {c1 c2 : TarskiSet.{u}} (h1 : isComplex c1) (h2 : isComplex c2) :
    SUBSET_1.isElement (c1 *ᶜ c2) NUMBERS.COMPLEX :=
  SUBSET_1.isElement_of (XCMPLX_0.mul_isComplex h1 h2)
theorem div_isComplex_elem {c1 c2 : TarskiSet.{u}} (h1 : isComplex c1) (h2 : isComplex c2) :
    SUBSET_1.isElement (c1 /ᶜ c2) NUMBERS.COMPLEX :=
  SUBSET_1.isElement_of (XCMPLX_0.div_isComplex h1 h2)

theorem neg_isReal_elem {r : TarskiSet.{u}} (hr : isReal r) :
    SUBSET_1.isElement (-ᶜ r) NUMBERS.REAL :=
  SUBSET_1.isElement_of (XREAL_0.neg_isReal hr)
theorem inv_isReal_elem {r : TarskiSet.{u}} (hr : isReal r) :
    SUBSET_1.isElement (XCMPLX_0.inv r) NUMBERS.REAL :=
  SUBSET_1.isElement_of (XREAL_0.inv_isReal hr)
theorem add_isReal_elem {r1 r2 : TarskiSet.{u}} (h1 : isReal r1) (h2 : isReal r2) :
    SUBSET_1.isElement (r1 +ᶜ r2) NUMBERS.REAL :=
  SUBSET_1.isElement_of (XREAL_0.add_isReal h1 h2)
theorem sub_isReal_elem {r1 r2 : TarskiSet.{u}} (h1 : isReal r1) (h2 : isReal r2) :
    SUBSET_1.isElement (r1 -ᶜ r2) NUMBERS.REAL :=
  SUBSET_1.isElement_of (XREAL_0.sub_isReal h1 h2)
theorem mul_isReal_elem {r1 r2 : TarskiSet.{u}} (h1 : isReal r1) (h2 : isReal r2) :
    SUBSET_1.isElement (r1 *ᶜ r2) NUMBERS.REAL :=
  SUBSET_1.isElement_of (XREAL_0.mul_isReal h1 h2)
theorem div_isReal_elem {r1 r2 : TarskiSet.{u}} (h1 : isReal r1) (h2 : isReal r2) :
    SUBSET_1.isElement (r1 /ᶜ r2) NUMBERS.REAL :=
  SUBSET_1.isElement_of (XREAL_0.div_isReal h1 h2)

theorem neg_isRat_elem {w : TarskiSet.{u}} (hw : RAT_1.isRational w) :
    SUBSET_1.isElement (-ᶜ w) NUMBERS.RAT :=
  SUBSET_1.isElement_of (RAT_1.neg_isRational hw)
theorem inv_isRat_elem {w : TarskiSet.{u}} (hw : RAT_1.isRational w) :
    SUBSET_1.isElement (XCMPLX_0.inv w) NUMBERS.RAT :=
  SUBSET_1.isElement_of (RAT_1.inv_isRational hw)
theorem add_isRat_elem {w1 w2 : TarskiSet.{u}} (h1 : RAT_1.isRational w1) (h2 : RAT_1.isRational w2) :
    SUBSET_1.isElement (w1 +ᶜ w2) NUMBERS.RAT :=
  SUBSET_1.isElement_of (RAT_1.add_isRational h1 h2)
theorem sub_isRat_elem {w1 w2 : TarskiSet.{u}} (h1 : RAT_1.isRational w1) (h2 : RAT_1.isRational w2) :
    SUBSET_1.isElement (w1 -ᶜ w2) NUMBERS.RAT :=
  SUBSET_1.isElement_of (RAT_1.sub_isRational h1 h2)
theorem mul_isRat_elem {w1 w2 : TarskiSet.{u}} (h1 : RAT_1.isRational w1) (h2 : RAT_1.isRational w2) :
    SUBSET_1.isElement (w1 *ᶜ w2) NUMBERS.RAT :=
  SUBSET_1.isElement_of (RAT_1.mul_isRational h1 h2)
theorem div_isRat_elem {w1 w2 : TarskiSet.{u}} (h1 : RAT_1.isRational w1) (h2 : RAT_1.isRational w2) :
    SUBSET_1.isElement (w1 /ᶜ w2) NUMBERS.RAT :=
  SUBSET_1.isElement_of (RAT_1.div_isRational h1 h2)

theorem neg_isInt_elem {i : TarskiSet.{u}} (hi : INT_1.isInteger i) :
    SUBSET_1.isElement (-ᶜ i) NUMBERS.INT :=
  SUBSET_1.isElement_of (INT_1.neg_isInteger hi)
theorem add_isInt_elem {i1 i2 : TarskiSet.{u}} (h1 : INT_1.isInteger i1) (h2 : INT_1.isInteger i2) :
    SUBSET_1.isElement (i1 +ᶜ i2) NUMBERS.INT :=
  SUBSET_1.isElement_of (INT_1.add_isInteger h1 h2)
theorem sub_isInt_elem {i1 i2 : TarskiSet.{u}} (h1 : INT_1.isInteger i1) (h2 : INT_1.isInteger i2) :
    SUBSET_1.isElement (i1 -ᶜ i2) NUMBERS.INT :=
  SUBSET_1.isElement_of (INT_1.sub_isInteger h1 h2)
theorem mul_isInt_elem {i1 i2 : TarskiSet.{u}} (h1 : INT_1.isInteger i1) (h2 : INT_1.isInteger i2) :
    SUBSET_1.isElement (i1 *ᶜ i2) NUMBERS.INT :=
  SUBSET_1.isElement_of (INT_1.mul_isInteger h1 h2)

theorem add_isNat_elem {n1 n2 : TarskiSet.{u}} (h1 : ORDINAL1.isNatural n1) (h2 : ORDINAL1.isNatural n2) :
    SUBSET_1.isElement (n1 +ᶜ n2) NUMBERS.NAT :=
  SUBSET_1.isElement_of ((ORDINAL1.def12 _).mp (NAT_1.add_isNatural h1 h2))
theorem mul_isNat_elem {n1 n2 : TarskiSet.{u}} (h1 : ORDINAL1.isNatural n1) (h2 : ORDINAL1.isNatural n2) :
    SUBSET_1.isElement (n1 *ᶜ n2) NUMBERS.NAT :=
  SUBSET_1.isElement_of ((ORDINAL1.def12 _).mp (NAT_1.mul_isNatural h1 h2))

/-! ## Definitions `def1`–`def6`: operations on `COMPLEX` -/

theorem compcomplex_ex : ∃ f : TarskiSet.{u}, BINOP_1.isUnOp f NUMBERS.COMPLEX ∧
    ∀ c, isComplex c → FUNCT_1.apply f c = -ᶜ c :=
  sch_CLambdaD (fun c => -ᶜ c) (fun _ hc => XCMPLX_0.neg_isComplex hc)

/-- `BINOP_2:def 1` — additive inverse `compcomplex : UnOp of COMPLEX`. -/
noncomputable def compcomplex : TarskiSet.{u} := Classical.choose compcomplex_ex
theorem compcomplex_isUnOp : BINOP_1.isUnOp (compcomplex : TarskiSet.{u}) NUMBERS.COMPLEX :=
  (Classical.choose_spec compcomplex_ex).1
theorem def1 {c : TarskiSet.{u}} (hc : isComplex c) : FUNCT_1.apply compcomplex c = -ᶜ c :=
  (Classical.choose_spec compcomplex_ex).2 c hc

theorem invcomplex_ex : ∃ f : TarskiSet.{u}, BINOP_1.isUnOp f NUMBERS.COMPLEX ∧
    ∀ c, isComplex c → FUNCT_1.apply f c = XCMPLX_0.inv c :=
  sch_CLambdaD (fun c => XCMPLX_0.inv c) (fun _ hc => XCMPLX_0.inv_isComplex hc)

/-- `BINOP_2:def 2` — multiplicative inverse `invcomplex : UnOp of COMPLEX`. -/
noncomputable def invcomplex : TarskiSet.{u} := Classical.choose invcomplex_ex
theorem invcomplex_isUnOp : BINOP_1.isUnOp (invcomplex : TarskiSet.{u}) NUMBERS.COMPLEX :=
  (Classical.choose_spec invcomplex_ex).1
theorem def2 {c : TarskiSet.{u}} (hc : isComplex c) : FUNCT_1.apply invcomplex c = XCMPLX_0.inv c :=
  (Classical.choose_spec invcomplex_ex).2 c hc

theorem addcomplex_ex : ∃ f : TarskiSet.{u}, BINOP_1.isBinOp f NUMBERS.COMPLEX ∧
    ∀ c1 c2, isComplex c1 → isComplex c2 → BINOP_1.apply2 f c1 c2 = c1 +ᶜ c2 :=
  sch_CLambda2D (fun c1 c2 => c1 +ᶜ c2) (fun _ _ h1 h2 => XCMPLX_0.add_isComplex h1 h2)

/-- `BINOP_2:def 3` — complex addition `addcomplex : BinOp of COMPLEX`. -/
noncomputable def addcomplex : TarskiSet.{u} := Classical.choose addcomplex_ex
theorem addcomplex_isBinOp : BINOP_1.isBinOp (addcomplex : TarskiSet.{u}) NUMBERS.COMPLEX :=
  (Classical.choose_spec addcomplex_ex).1
theorem def3 {c1 c2 : TarskiSet.{u}} (h1 : isComplex c1) (h2 : isComplex c2) :
    BINOP_1.apply2 addcomplex c1 c2 = c1 +ᶜ c2 :=
  (Classical.choose_spec addcomplex_ex).2 c1 c2 h1 h2

theorem diffcomplex_ex : ∃ f : TarskiSet.{u}, BINOP_1.isBinOp f NUMBERS.COMPLEX ∧
    ∀ c1 c2, isComplex c1 → isComplex c2 → BINOP_1.apply2 f c1 c2 = c1 -ᶜ c2 :=
  sch_CLambda2D (fun c1 c2 => c1 -ᶜ c2) (fun _ _ h1 h2 => XCMPLX_0.sub_isComplex h1 h2)

/-- `BINOP_2:def 4` — complex subtraction `diffcomplex : BinOp of COMPLEX`. -/
noncomputable def diffcomplex : TarskiSet.{u} := Classical.choose diffcomplex_ex
theorem diffcomplex_isBinOp : BINOP_1.isBinOp (diffcomplex : TarskiSet.{u}) NUMBERS.COMPLEX :=
  (Classical.choose_spec diffcomplex_ex).1
theorem def4 {c1 c2 : TarskiSet.{u}} (h1 : isComplex c1) (h2 : isComplex c2) :
    BINOP_1.apply2 diffcomplex c1 c2 = c1 -ᶜ c2 :=
  (Classical.choose_spec diffcomplex_ex).2 c1 c2 h1 h2

theorem multcomplex_ex : ∃ f : TarskiSet.{u}, BINOP_1.isBinOp f NUMBERS.COMPLEX ∧
    ∀ c1 c2, isComplex c1 → isComplex c2 → BINOP_1.apply2 f c1 c2 = c1 *ᶜ c2 :=
  sch_CLambda2D (fun c1 c2 => c1 *ᶜ c2) (fun _ _ h1 h2 => XCMPLX_0.mul_isComplex h1 h2)

/-- `BINOP_2:def 5` — complex multiplication `multcomplex : BinOp of COMPLEX`. -/
noncomputable def multcomplex : TarskiSet.{u} := Classical.choose multcomplex_ex
theorem multcomplex_isBinOp : BINOP_1.isBinOp (multcomplex : TarskiSet.{u}) NUMBERS.COMPLEX :=
  (Classical.choose_spec multcomplex_ex).1
theorem def5 {c1 c2 : TarskiSet.{u}} (h1 : isComplex c1) (h2 : isComplex c2) :
    BINOP_1.apply2 multcomplex c1 c2 = c1 *ᶜ c2 :=
  (Classical.choose_spec multcomplex_ex).2 c1 c2 h1 h2

theorem divcomplex_ex : ∃ f : TarskiSet.{u}, BINOP_1.isBinOp f NUMBERS.COMPLEX ∧
    ∀ c1 c2, isComplex c1 → isComplex c2 → BINOP_1.apply2 f c1 c2 = c1 /ᶜ c2 :=
  sch_CLambda2D (fun c1 c2 => c1 /ᶜ c2) (fun _ _ h1 h2 => XCMPLX_0.div_isComplex h1 h2)

/-- `BINOP_2:def 6` — complex division `divcomplex : BinOp of COMPLEX`. -/
noncomputable def divcomplex : TarskiSet.{u} := Classical.choose divcomplex_ex
theorem divcomplex_isBinOp : BINOP_1.isBinOp (divcomplex : TarskiSet.{u}) NUMBERS.COMPLEX :=
  (Classical.choose_spec divcomplex_ex).1
theorem def6 {c1 c2 : TarskiSet.{u}} (h1 : isComplex c1) (h2 : isComplex c2) :
    BINOP_1.apply2 divcomplex c1 c2 = c1 /ᶜ c2 :=
  (Classical.choose_spec divcomplex_ex).2 c1 c2 h1 h2

/-! ## Definitions `def7`–`def12`: operations on `REAL` -/

theorem compreal_ex : ∃ f : TarskiSet.{u}, BINOP_1.isUnOp f NUMBERS.REAL ∧
    ∀ r, isReal r → FUNCT_1.apply f r = -ᶜ r :=
  sch_RLambdaD (fun r => -ᶜ r) (fun _ hr => XREAL_0.neg_isReal hr)

/-- `BINOP_2:def 7` — real negation `compreal : UnOp of REAL`. -/
noncomputable def compreal : TarskiSet.{u} := Classical.choose compreal_ex
theorem compreal_isUnOp : BINOP_1.isUnOp (compreal : TarskiSet.{u}) NUMBERS.REAL :=
  (Classical.choose_spec compreal_ex).1
theorem def7 {r : TarskiSet.{u}} (hr : isReal r) : FUNCT_1.apply compreal r = -ᶜ r :=
  (Classical.choose_spec compreal_ex).2 r hr

theorem invreal_ex : ∃ f : TarskiSet.{u}, BINOP_1.isUnOp f NUMBERS.REAL ∧
    ∀ r, isReal r → FUNCT_1.apply f r = XCMPLX_0.inv r :=
  sch_RLambdaD (fun r => XCMPLX_0.inv r) (fun _ hr => XREAL_0.inv_isReal hr)

/-- `BINOP_2:def 8` — real reciprocal `invreal : UnOp of REAL`. -/
noncomputable def invreal : TarskiSet.{u} := Classical.choose invreal_ex
theorem invreal_isUnOp : BINOP_1.isUnOp (invreal : TarskiSet.{u}) NUMBERS.REAL :=
  (Classical.choose_spec invreal_ex).1
theorem def8 {r : TarskiSet.{u}} (hr : isReal r) : FUNCT_1.apply invreal r = XCMPLX_0.inv r :=
  (Classical.choose_spec invreal_ex).2 r hr

theorem addreal_ex : ∃ f : TarskiSet.{u}, BINOP_1.isBinOp f NUMBERS.REAL ∧
    ∀ r1 r2, isReal r1 → isReal r2 → BINOP_1.apply2 f r1 r2 = r1 +ᶜ r2 :=
  sch_RLambda2D (fun r1 r2 => r1 +ᶜ r2) (fun _ _ h1 h2 => XREAL_0.add_isReal h1 h2)

/-- `BINOP_2:def 9` — real addition `addreal : BinOp of REAL`. -/
noncomputable def addreal : TarskiSet.{u} := Classical.choose addreal_ex
theorem addreal_isBinOp : BINOP_1.isBinOp (addreal : TarskiSet.{u}) NUMBERS.REAL :=
  (Classical.choose_spec addreal_ex).1
theorem def9 {r1 r2 : TarskiSet.{u}} (h1 : isReal r1) (h2 : isReal r2) :
    BINOP_1.apply2 addreal r1 r2 = r1 +ᶜ r2 :=
  (Classical.choose_spec addreal_ex).2 r1 r2 h1 h2

theorem diffreal_ex : ∃ f : TarskiSet.{u}, BINOP_1.isBinOp f NUMBERS.REAL ∧
    ∀ r1 r2, isReal r1 → isReal r2 → BINOP_1.apply2 f r1 r2 = r1 -ᶜ r2 :=
  sch_RLambda2D (fun r1 r2 => r1 -ᶜ r2) (fun _ _ h1 h2 => XREAL_0.sub_isReal h1 h2)

/-- `BINOP_2:def 10` — real subtraction `diffreal : BinOp of REAL`. -/
noncomputable def diffreal : TarskiSet.{u} := Classical.choose diffreal_ex
theorem diffreal_isBinOp : BINOP_1.isBinOp (diffreal : TarskiSet.{u}) NUMBERS.REAL :=
  (Classical.choose_spec diffreal_ex).1
theorem def10 {r1 r2 : TarskiSet.{u}} (h1 : isReal r1) (h2 : isReal r2) :
    BINOP_1.apply2 diffreal r1 r2 = r1 -ᶜ r2 :=
  (Classical.choose_spec diffreal_ex).2 r1 r2 h1 h2

theorem multreal_ex : ∃ f : TarskiSet.{u}, BINOP_1.isBinOp f NUMBERS.REAL ∧
    ∀ r1 r2, isReal r1 → isReal r2 → BINOP_1.apply2 f r1 r2 = r1 *ᶜ r2 :=
  sch_RLambda2D (fun r1 r2 => r1 *ᶜ r2) (fun _ _ h1 h2 => XREAL_0.mul_isReal h1 h2)

/-- `BINOP_2:def 11` — real multiplication `multreal : BinOp of REAL`. -/
noncomputable def multreal : TarskiSet.{u} := Classical.choose multreal_ex
theorem multreal_isBinOp : BINOP_1.isBinOp (multreal : TarskiSet.{u}) NUMBERS.REAL :=
  (Classical.choose_spec multreal_ex).1
theorem def11 {r1 r2 : TarskiSet.{u}} (h1 : isReal r1) (h2 : isReal r2) :
    BINOP_1.apply2 multreal r1 r2 = r1 *ᶜ r2 :=
  (Classical.choose_spec multreal_ex).2 r1 r2 h1 h2

theorem divreal_ex : ∃ f : TarskiSet.{u}, BINOP_1.isBinOp f NUMBERS.REAL ∧
    ∀ r1 r2, isReal r1 → isReal r2 → BINOP_1.apply2 f r1 r2 = r1 /ᶜ r2 :=
  sch_RLambda2D (fun r1 r2 => r1 /ᶜ r2) (fun _ _ h1 h2 => XREAL_0.div_isReal h1 h2)

/-- `BINOP_2:def 12` — real division `divreal : BinOp of REAL`. -/
noncomputable def divreal : TarskiSet.{u} := Classical.choose divreal_ex
theorem divreal_isBinOp : BINOP_1.isBinOp (divreal : TarskiSet.{u}) NUMBERS.REAL :=
  (Classical.choose_spec divreal_ex).1
theorem def12 {r1 r2 : TarskiSet.{u}} (h1 : isReal r1) (h2 : isReal r2) :
    BINOP_1.apply2 divreal r1 r2 = r1 /ᶜ r2 :=
  (Classical.choose_spec divreal_ex).2 r1 r2 h1 h2

/-! ## Definitions `def13`–`def18`: operations on `RAT` -/

theorem comprat_ex : ∃ f : TarskiSet.{u}, BINOP_1.isUnOp f NUMBERS.RAT ∧
    ∀ w, RAT_1.isRational w → FUNCT_1.apply f w = -ᶜ w :=
  sch_WLambdaD (fun w => -ᶜ w) (fun _ hw => RAT_1.neg_isRational hw)

/-- `BINOP_2:def 13` — rational negation `comprat : UnOp of RAT`. -/
noncomputable def comprat : TarskiSet.{u} := Classical.choose comprat_ex
theorem comprat_isUnOp : BINOP_1.isUnOp (comprat : TarskiSet.{u}) NUMBERS.RAT :=
  (Classical.choose_spec comprat_ex).1
theorem def13 {w : TarskiSet.{u}} (hw : RAT_1.isRational w) : FUNCT_1.apply comprat w = -ᶜ w :=
  (Classical.choose_spec comprat_ex).2 w hw

theorem invrat_ex : ∃ f : TarskiSet.{u}, BINOP_1.isUnOp f NUMBERS.RAT ∧
    ∀ w, RAT_1.isRational w → FUNCT_1.apply f w = XCMPLX_0.inv w :=
  sch_WLambdaD (fun w => XCMPLX_0.inv w) (fun _ hw => RAT_1.inv_isRational hw)

/-- `BINOP_2:def 14` — rational reciprocal `invrat : UnOp of RAT`. -/
noncomputable def invrat : TarskiSet.{u} := Classical.choose invrat_ex
theorem invrat_isUnOp : BINOP_1.isUnOp (invrat : TarskiSet.{u}) NUMBERS.RAT :=
  (Classical.choose_spec invrat_ex).1
theorem def14 {w : TarskiSet.{u}} (hw : RAT_1.isRational w) : FUNCT_1.apply invrat w = XCMPLX_0.inv w :=
  (Classical.choose_spec invrat_ex).2 w hw

theorem addrat_ex : ∃ f : TarskiSet.{u}, BINOP_1.isBinOp f NUMBERS.RAT ∧
    ∀ w1 w2, RAT_1.isRational w1 → RAT_1.isRational w2 → BINOP_1.apply2 f w1 w2 = w1 +ᶜ w2 :=
  sch_WLambda2D (fun w1 w2 => w1 +ᶜ w2) (fun _ _ h1 h2 => RAT_1.add_isRational h1 h2)

/-- `BINOP_2:def 15` — rational addition `addrat : BinOp of RAT`. -/
noncomputable def addrat : TarskiSet.{u} := Classical.choose addrat_ex
theorem addrat_isBinOp : BINOP_1.isBinOp (addrat : TarskiSet.{u}) NUMBERS.RAT :=
  (Classical.choose_spec addrat_ex).1
theorem def15 {w1 w2 : TarskiSet.{u}} (h1 : RAT_1.isRational w1) (h2 : RAT_1.isRational w2) :
    BINOP_1.apply2 addrat w1 w2 = w1 +ᶜ w2 :=
  (Classical.choose_spec addrat_ex).2 w1 w2 h1 h2

theorem diffrat_ex : ∃ f : TarskiSet.{u}, BINOP_1.isBinOp f NUMBERS.RAT ∧
    ∀ w1 w2, RAT_1.isRational w1 → RAT_1.isRational w2 → BINOP_1.apply2 f w1 w2 = w1 -ᶜ w2 :=
  sch_WLambda2D (fun w1 w2 => w1 -ᶜ w2) (fun _ _ h1 h2 => RAT_1.sub_isRational h1 h2)

/-- `BINOP_2:def 16` — rational subtraction `diffrat : BinOp of RAT`. -/
noncomputable def diffrat : TarskiSet.{u} := Classical.choose diffrat_ex
theorem diffrat_isBinOp : BINOP_1.isBinOp (diffrat : TarskiSet.{u}) NUMBERS.RAT :=
  (Classical.choose_spec diffrat_ex).1
theorem def16 {w1 w2 : TarskiSet.{u}} (h1 : RAT_1.isRational w1) (h2 : RAT_1.isRational w2) :
    BINOP_1.apply2 diffrat w1 w2 = w1 -ᶜ w2 :=
  (Classical.choose_spec diffrat_ex).2 w1 w2 h1 h2

theorem multrat_ex : ∃ f : TarskiSet.{u}, BINOP_1.isBinOp f NUMBERS.RAT ∧
    ∀ w1 w2, RAT_1.isRational w1 → RAT_1.isRational w2 → BINOP_1.apply2 f w1 w2 = w1 *ᶜ w2 :=
  sch_WLambda2D (fun w1 w2 => w1 *ᶜ w2) (fun _ _ h1 h2 => RAT_1.mul_isRational h1 h2)

/-- `BINOP_2:def 17` — rational multiplication `multrat : BinOp of RAT`. -/
noncomputable def multrat : TarskiSet.{u} := Classical.choose multrat_ex
theorem multrat_isBinOp : BINOP_1.isBinOp (multrat : TarskiSet.{u}) NUMBERS.RAT :=
  (Classical.choose_spec multrat_ex).1
theorem def17 {w1 w2 : TarskiSet.{u}} (h1 : RAT_1.isRational w1) (h2 : RAT_1.isRational w2) :
    BINOP_1.apply2 multrat w1 w2 = w1 *ᶜ w2 :=
  (Classical.choose_spec multrat_ex).2 w1 w2 h1 h2

theorem divrat_ex : ∃ f : TarskiSet.{u}, BINOP_1.isBinOp f NUMBERS.RAT ∧
    ∀ w1 w2, RAT_1.isRational w1 → RAT_1.isRational w2 → BINOP_1.apply2 f w1 w2 = w1 /ᶜ w2 :=
  sch_WLambda2D (fun w1 w2 => w1 /ᶜ w2) (fun _ _ h1 h2 => RAT_1.div_isRational h1 h2)

/-- `BINOP_2:def 18` — rational division `divrat : BinOp of RAT`. -/
noncomputable def divrat : TarskiSet.{u} := Classical.choose divrat_ex
theorem divrat_isBinOp : BINOP_1.isBinOp (divrat : TarskiSet.{u}) NUMBERS.RAT :=
  (Classical.choose_spec divrat_ex).1
theorem def18 {w1 w2 : TarskiSet.{u}} (h1 : RAT_1.isRational w1) (h2 : RAT_1.isRational w2) :
    BINOP_1.apply2 divrat w1 w2 = w1 /ᶜ w2 :=
  (Classical.choose_spec divrat_ex).2 w1 w2 h1 h2

/-! ## Definitions `def19`–`def22`: operations on `INT` -/

theorem compint_ex : ∃ f : TarskiSet.{u}, BINOP_1.isUnOp f NUMBERS.INT ∧
    ∀ i, INT_1.isInteger i → FUNCT_1.apply f i = -ᶜ i :=
  sch_ILambdaD (fun i => -ᶜ i) (fun _ hi => INT_1.neg_isInteger hi)

/-- `BINOP_2:def 19` — integer negation `compint : UnOp of INT`. -/
noncomputable def compint : TarskiSet.{u} := Classical.choose compint_ex
theorem compint_isUnOp : BINOP_1.isUnOp (compint : TarskiSet.{u}) NUMBERS.INT :=
  (Classical.choose_spec compint_ex).1
theorem def19 {i : TarskiSet.{u}} (hi : INT_1.isInteger i) : FUNCT_1.apply compint i = -ᶜ i :=
  (Classical.choose_spec compint_ex).2 i hi

theorem addint_ex : ∃ f : TarskiSet.{u}, BINOP_1.isBinOp f NUMBERS.INT ∧
    ∀ i1 i2, INT_1.isInteger i1 → INT_1.isInteger i2 → BINOP_1.apply2 f i1 i2 = i1 +ᶜ i2 :=
  sch_ILambda2D (fun i1 i2 => i1 +ᶜ i2) (fun _ _ h1 h2 => INT_1.add_isInteger h1 h2)

/-- `BINOP_2:def 20` — integer addition `addint : BinOp of INT`. -/
noncomputable def addint : TarskiSet.{u} := Classical.choose addint_ex
theorem addint_isBinOp : BINOP_1.isBinOp (addint : TarskiSet.{u}) NUMBERS.INT :=
  (Classical.choose_spec addint_ex).1
theorem def20 {i1 i2 : TarskiSet.{u}} (h1 : INT_1.isInteger i1) (h2 : INT_1.isInteger i2) :
    BINOP_1.apply2 addint i1 i2 = i1 +ᶜ i2 :=
  (Classical.choose_spec addint_ex).2 i1 i2 h1 h2

theorem diffint_ex : ∃ f : TarskiSet.{u}, BINOP_1.isBinOp f NUMBERS.INT ∧
    ∀ i1 i2, INT_1.isInteger i1 → INT_1.isInteger i2 → BINOP_1.apply2 f i1 i2 = i1 -ᶜ i2 :=
  sch_ILambda2D (fun i1 i2 => i1 -ᶜ i2) (fun _ _ h1 h2 => INT_1.sub_isInteger h1 h2)

/-- `BINOP_2:def 21` — integer subtraction `diffint : BinOp of INT`. -/
noncomputable def diffint : TarskiSet.{u} := Classical.choose diffint_ex
theorem diffint_isBinOp : BINOP_1.isBinOp (diffint : TarskiSet.{u}) NUMBERS.INT :=
  (Classical.choose_spec diffint_ex).1
theorem def21 {i1 i2 : TarskiSet.{u}} (h1 : INT_1.isInteger i1) (h2 : INT_1.isInteger i2) :
    BINOP_1.apply2 diffint i1 i2 = i1 -ᶜ i2 :=
  (Classical.choose_spec diffint_ex).2 i1 i2 h1 h2

theorem multint_ex : ∃ f : TarskiSet.{u}, BINOP_1.isBinOp f NUMBERS.INT ∧
    ∀ i1 i2, INT_1.isInteger i1 → INT_1.isInteger i2 → BINOP_1.apply2 f i1 i2 = i1 *ᶜ i2 :=
  sch_ILambda2D (fun i1 i2 => i1 *ᶜ i2) (fun _ _ h1 h2 => INT_1.mul_isInteger h1 h2)

/-- `BINOP_2:def 22` — integer multiplication `multint : BinOp of INT`. -/
noncomputable def multint : TarskiSet.{u} := Classical.choose multint_ex
theorem multint_isBinOp : BINOP_1.isBinOp (multint : TarskiSet.{u}) NUMBERS.INT :=
  (Classical.choose_spec multint_ex).1
theorem def22 {i1 i2 : TarskiSet.{u}} (h1 : INT_1.isInteger i1) (h2 : INT_1.isInteger i2) :
    BINOP_1.apply2 multint i1 i2 = i1 *ᶜ i2 :=
  (Classical.choose_spec multint_ex).2 i1 i2 h1 h2

/-! ## Definitions `def23`–`def24`: operations on `NAT` -/

theorem addnat_ex : ∃ f : TarskiSet.{u}, BINOP_1.isBinOp f NUMBERS.NAT ∧
    ∀ n1 n2, ORDINAL1.isNatural n1 → ORDINAL1.isNatural n2 → BINOP_1.apply2 f n1 n2 = n1 +ᶜ n2 :=
  sch_NLambda2D (fun n1 n2 => n1 +ᶜ n2) (fun _ _ h1 h2 => NAT_1.add_isNatural h1 h2)

/-- `BINOP_2:def 23` — natural addition `addnat : BinOp of NAT`. -/
noncomputable def addnat : TarskiSet.{u} := Classical.choose addnat_ex
theorem addnat_isBinOp : BINOP_1.isBinOp (addnat : TarskiSet.{u}) NUMBERS.NAT :=
  (Classical.choose_spec addnat_ex).1
theorem def23 {n1 n2 : TarskiSet.{u}} (h1 : ORDINAL1.isNatural n1) (h2 : ORDINAL1.isNatural n2) :
    BINOP_1.apply2 addnat n1 n2 = n1 +ᶜ n2 :=
  (Classical.choose_spec addnat_ex).2 n1 n2 h1 h2

theorem multnat_ex : ∃ f : TarskiSet.{u}, BINOP_1.isBinOp f NUMBERS.NAT ∧
    ∀ n1 n2, ORDINAL1.isNatural n1 → ORDINAL1.isNatural n2 → BINOP_1.apply2 f n1 n2 = n1 *ᶜ n2 :=
  sch_NLambda2D (fun n1 n2 => n1 *ᶜ n2) (fun _ _ h1 h2 => NAT_1.mul_isNatural h1 h2)

/-- `BINOP_2:def 24` — natural multiplication `multnat : BinOp of NAT`. -/
noncomputable def multnat : TarskiSet.{u} := Classical.choose multnat_ex
theorem multnat_isBinOp : BINOP_1.isBinOp (multnat : TarskiSet.{u}) NUMBERS.NAT :=
  (Classical.choose_spec multnat_ex).1
theorem def24 {n1 n2 : TarskiSet.{u}} (h1 : ORDINAL1.isNatural n1) (h2 : ORDINAL1.isNatural n2) :
    BINOP_1.apply2 multnat n1 n2 = n1 *ᶜ n2 :=
  (Classical.choose_spec multnat_ex).2 n1 n2 h1 h2

/-! ## Cluster registrations: commutativity and associativity -/

theorem addcomplex_isCommutative : BINOP_1.isCommutative (addcomplex : TarskiSet.{u}) NUMBERS.COMPLEX := by
  intro a b ha hb
  have ha' : isComplex a := elem_mem complex_nonempty ha
  have hb' : isComplex b := elem_mem complex_nonempty hb
  rw [def3 ha' hb', def3 hb' ha', XCMPLX_0.add_comm ha' hb']

theorem addcomplex_isAssociative : BINOP_1.isAssociative (addcomplex : TarskiSet.{u}) NUMBERS.COMPLEX := by
  intro a b c ha hb hc
  have ha' : isComplex a := elem_mem complex_nonempty ha
  have hb' : isComplex b := elem_mem complex_nonempty hb
  have hc' : isComplex c := elem_mem complex_nonempty hc
  rw [def3 hb' hc', def3 ha' (XCMPLX_0.add_isComplex hb' hc'),
      def3 ha' hb', def3 (XCMPLX_0.add_isComplex ha' hb') hc',
      ← XCMPLX_1.th1 ha' hb' hc']

theorem multcomplex_isCommutative : BINOP_1.isCommutative (multcomplex : TarskiSet.{u}) NUMBERS.COMPLEX := by
  intro a b ha hb
  have ha' : isComplex a := elem_mem complex_nonempty ha
  have hb' : isComplex b := elem_mem complex_nonempty hb
  rw [def5 ha' hb', def5 hb' ha', XCMPLX_0.mul_comm ha' hb']

theorem multcomplex_isAssociative : BINOP_1.isAssociative (multcomplex : TarskiSet.{u}) NUMBERS.COMPLEX := by
  intro a b c ha hb hc
  have ha' : isComplex a := elem_mem complex_nonempty ha
  have hb' : isComplex b := elem_mem complex_nonempty hb
  have hc' : isComplex c := elem_mem complex_nonempty hc
  rw [def5 hb' hc', def5 ha' (XCMPLX_0.mul_isComplex hb' hc'),
      def5 ha' hb', def5 (XCMPLX_0.mul_isComplex ha' hb') hc',
      ← XCMPLX_1.th4 ha' hb' hc']

theorem addreal_isCommutative : BINOP_1.isCommutative (addreal : TarskiSet.{u}) NUMBERS.REAL := by
  intro a b ha hb
  have ha' : isReal a := elem_mem real_nonempty ha
  have hb' : isReal b := elem_mem real_nonempty hb
  rw [def9 ha' hb', def9 hb' ha', XCMPLX_0.add_comm (isReal_isComplex ha') (isReal_isComplex hb')]

theorem addreal_isAssociative : BINOP_1.isAssociative (addreal : TarskiSet.{u}) NUMBERS.REAL := by
  intro a b c ha hb hc
  have ha' : isReal a := elem_mem real_nonempty ha
  have hb' : isReal b := elem_mem real_nonempty hb
  have hc' : isReal c := elem_mem real_nonempty hc
  rw [def9 hb' hc', def9 ha' (XREAL_0.add_isReal hb' hc'),
      def9 ha' hb', def9 (XREAL_0.add_isReal ha' hb') hc',
      ← XCMPLX_1.th1 (isReal_isComplex ha') (isReal_isComplex hb') (isReal_isComplex hc')]

theorem multreal_isCommutative : BINOP_1.isCommutative (multreal : TarskiSet.{u}) NUMBERS.REAL := by
  intro a b ha hb
  have ha' : isReal a := elem_mem real_nonempty ha
  have hb' : isReal b := elem_mem real_nonempty hb
  rw [def11 ha' hb', def11 hb' ha', XCMPLX_0.mul_comm (isReal_isComplex ha') (isReal_isComplex hb')]

theorem multreal_isAssociative : BINOP_1.isAssociative (multreal : TarskiSet.{u}) NUMBERS.REAL := by
  intro a b c ha hb hc
  have ha' : isReal a := elem_mem real_nonempty ha
  have hb' : isReal b := elem_mem real_nonempty hb
  have hc' : isReal c := elem_mem real_nonempty hc
  rw [def11 hb' hc', def11 ha' (XREAL_0.mul_isReal hb' hc'),
      def11 ha' hb', def11 (XREAL_0.mul_isReal ha' hb') hc',
      ← XCMPLX_1.th4 (isReal_isComplex ha') (isReal_isComplex hb') (isReal_isComplex hc')]

theorem addrat_isCommutative : BINOP_1.isCommutative (addrat : TarskiSet.{u}) NUMBERS.RAT := by
  intro a b ha hb
  have ha' : RAT_1.isRational a := elem_mem rat_nonempty ha
  have hb' : RAT_1.isRational b := elem_mem rat_nonempty hb
  rw [def15 ha' hb', def15 hb' ha', XCMPLX_0.add_comm (isRat_isComplex ha') (isRat_isComplex hb')]

theorem addrat_isAssociative : BINOP_1.isAssociative (addrat : TarskiSet.{u}) NUMBERS.RAT := by
  intro a b c ha hb hc
  have ha' : RAT_1.isRational a := elem_mem rat_nonempty ha
  have hb' : RAT_1.isRational b := elem_mem rat_nonempty hb
  have hc' : RAT_1.isRational c := elem_mem rat_nonempty hc
  rw [def15 hb' hc', def15 ha' (RAT_1.add_isRational hb' hc'),
      def15 ha' hb', def15 (RAT_1.add_isRational ha' hb') hc',
      ← XCMPLX_1.th1 (isRat_isComplex ha') (isRat_isComplex hb') (isRat_isComplex hc')]

theorem multrat_isCommutative : BINOP_1.isCommutative (multrat : TarskiSet.{u}) NUMBERS.RAT := by
  intro a b ha hb
  have ha' : RAT_1.isRational a := elem_mem rat_nonempty ha
  have hb' : RAT_1.isRational b := elem_mem rat_nonempty hb
  rw [def17 ha' hb', def17 hb' ha', XCMPLX_0.mul_comm (isRat_isComplex ha') (isRat_isComplex hb')]

theorem multrat_isAssociative : BINOP_1.isAssociative (multrat : TarskiSet.{u}) NUMBERS.RAT := by
  intro a b c ha hb hc
  have ha' : RAT_1.isRational a := elem_mem rat_nonempty ha
  have hb' : RAT_1.isRational b := elem_mem rat_nonempty hb
  have hc' : RAT_1.isRational c := elem_mem rat_nonempty hc
  rw [def17 hb' hc', def17 ha' (RAT_1.mul_isRational hb' hc'),
      def17 ha' hb', def17 (RAT_1.mul_isRational ha' hb') hc',
      ← XCMPLX_1.th4 (isRat_isComplex ha') (isRat_isComplex hb') (isRat_isComplex hc')]

theorem addint_isCommutative : BINOP_1.isCommutative (addint : TarskiSet.{u}) NUMBERS.INT := by
  intro a b ha hb
  have ha' : INT_1.isInteger a := elem_mem int_nonempty ha
  have hb' : INT_1.isInteger b := elem_mem int_nonempty hb
  rw [def20 ha' hb', def20 hb' ha', XCMPLX_0.add_comm (isInt_isComplex ha') (isInt_isComplex hb')]

theorem addint_isAssociative : BINOP_1.isAssociative (addint : TarskiSet.{u}) NUMBERS.INT := by
  intro a b c ha hb hc
  have ha' : INT_1.isInteger a := elem_mem int_nonempty ha
  have hb' : INT_1.isInteger b := elem_mem int_nonempty hb
  have hc' : INT_1.isInteger c := elem_mem int_nonempty hc
  rw [def20 hb' hc', def20 ha' (INT_1.add_isInteger hb' hc'),
      def20 ha' hb', def20 (INT_1.add_isInteger ha' hb') hc',
      ← XCMPLX_1.th1 (isInt_isComplex ha') (isInt_isComplex hb') (isInt_isComplex hc')]

theorem multint_isCommutative : BINOP_1.isCommutative (multint : TarskiSet.{u}) NUMBERS.INT := by
  intro a b ha hb
  have ha' : INT_1.isInteger a := elem_mem int_nonempty ha
  have hb' : INT_1.isInteger b := elem_mem int_nonempty hb
  rw [def22 ha' hb', def22 hb' ha', XCMPLX_0.mul_comm (isInt_isComplex ha') (isInt_isComplex hb')]

theorem multint_isAssociative : BINOP_1.isAssociative (multint : TarskiSet.{u}) NUMBERS.INT := by
  intro a b c ha hb hc
  have ha' : INT_1.isInteger a := elem_mem int_nonempty ha
  have hb' : INT_1.isInteger b := elem_mem int_nonempty hb
  have hc' : INT_1.isInteger c := elem_mem int_nonempty hc
  rw [def22 hb' hc', def22 ha' (INT_1.mul_isInteger hb' hc'),
      def22 ha' hb', def22 (INT_1.mul_isInteger ha' hb') hc',
      ← XCMPLX_1.th4 (isInt_isComplex ha') (isInt_isComplex hb') (isInt_isComplex hc')]

theorem addnat_isCommutative : BINOP_1.isCommutative (addnat : TarskiSet.{u}) NUMBERS.NAT := by
  intro a b ha hb
  have ha' : ORDINAL1.isNatural a := (ORDINAL1.def12 a).mpr (elem_mem nat_nonempty ha)
  have hb' : ORDINAL1.isNatural b := (ORDINAL1.def12 b).mpr (elem_mem nat_nonempty hb)
  rw [def23 ha' hb', def23 hb' ha', XCMPLX_0.add_comm (isNat_isComplex ha') (isNat_isComplex hb')]

theorem addnat_isAssociative : BINOP_1.isAssociative (addnat : TarskiSet.{u}) NUMBERS.NAT := by
  intro a b c ha hb hc
  have ha' : ORDINAL1.isNatural a := (ORDINAL1.def12 a).mpr (elem_mem nat_nonempty ha)
  have hb' : ORDINAL1.isNatural b := (ORDINAL1.def12 b).mpr (elem_mem nat_nonempty hb)
  have hc' : ORDINAL1.isNatural c := (ORDINAL1.def12 c).mpr (elem_mem nat_nonempty hc)
  rw [def23 hb' hc', def23 ha' (NAT_1.add_isNatural hb' hc'),
      def23 ha' hb', def23 (NAT_1.add_isNatural ha' hb') hc',
      ← XCMPLX_1.th1 (isNat_isComplex ha') (isNat_isComplex hb') (isNat_isComplex hc')]

theorem multnat_isCommutative : BINOP_1.isCommutative (multnat : TarskiSet.{u}) NUMBERS.NAT := by
  intro a b ha hb
  have ha' : ORDINAL1.isNatural a := (ORDINAL1.def12 a).mpr (elem_mem nat_nonempty ha)
  have hb' : ORDINAL1.isNatural b := (ORDINAL1.def12 b).mpr (elem_mem nat_nonempty hb)
  rw [def24 ha' hb', def24 hb' ha', XCMPLX_0.mul_comm (isNat_isComplex ha') (isNat_isComplex hb')]

theorem multnat_isAssociative : BINOP_1.isAssociative (multnat : TarskiSet.{u}) NUMBERS.NAT := by
  intro a b c ha hb hc
  have ha' : ORDINAL1.isNatural a := (ORDINAL1.def12 a).mpr (elem_mem nat_nonempty ha)
  have hb' : ORDINAL1.isNatural b := (ORDINAL1.def12 b).mpr (elem_mem nat_nonempty hb)
  have hc' : ORDINAL1.isNatural c := (ORDINAL1.def12 c).mpr (elem_mem nat_nonempty hc)
  rw [def24 hb' hc', def24 ha' (NAT_1.mul_isNatural hb' hc'),
      def24 ha' hb', def24 (NAT_1.mul_isNatural ha' hb') hc',
      ← XCMPLX_1.th4 (isNat_isComplex ha') (isNat_isComplex hb') (isNat_isComplex hc')]

/-! ## Local lemmas `lm1`–`lm12`: unity elements -/

/-- `BINOP_2:Lm1`: `0 ∈ NAT`. -/
theorem lm1 : (∅ : TarskiSet.{u}) ∈ NUMBERS.NAT :=
  (ORDINAL1.def12 ∅).mp ORDINAL1.empty_isNatural

private theorem zero_isComplex : isComplex (∅ : TarskiSet.{u}) := NUMBERS.th20 ∅ lm1
private theorem zero_isReal : isReal (∅ : TarskiSet.{u}) := NUMBERS.th19 ∅ lm1
private theorem zero_isRat : RAT_1.isRational (∅ : TarskiSet.{u}) := NUMBERS.th18 ∅ lm1
private theorem zero_isInt : INT_1.isInteger (∅ : TarskiSet.{u}) := NUMBERS.th17 ∅ lm1
private theorem zero_isNat : ORDINAL1.isNatural (∅ : TarskiSet.{u}) := ORDINAL1.empty_isNatural

private theorem add_zero {a : TarskiSet.{u}} (ha : isComplex a) : a +ᶜ ∅ = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs zero_isReal zero_isReal,
      ARYTM_0.th11 hr zero_isReal rfl, ARYTM_0.th11 hs zero_isReal rfl]

private theorem mul_one {a : TarskiSet.{u}} (ha : isComplex a) : a *ᶜ FUNCT_3.one = a := by
  have h1r : isReal (FUNCT_3.one : TarskiSet.{u}) := NUMBERS.th19 FUNCT_3.one ((ORDINAL1.def12 _).mp ARYTM_3.lm2)
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ARYTM_0.mkComplex FUNCT_3.one ∅ :=
    ((ARYTM_0.def5 FUNCT_3.one ∅).1 rfl).symm
  rw [h1, XCMPLX_0.mul_mkComplex hr hs h1r zero_isReal,
      ARYTM_0.th19 hr h1r rfl, ARYTM_0.th12 hs zero_isReal rfl, ARYTM_0.opp_zero,
      ARYTM_0.th11 hr zero_isReal rfl, ARYTM_0.th12 hr zero_isReal rfl,
      ARYTM_0.th19 hs h1r rfl, ARYTM_0.add_comm zero_isReal hs,
      ARYTM_0.th11 hs zero_isReal rfl]

/-- `BINOP_2:Lm2`: `0 is_a_unity_wrt addcomplex`. -/
theorem lm2 : BINOP_1.is_a_unity_wrt (∅ : TarskiSet.{u}) addcomplex NUMBERS.COMPLEX := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have hc' : isComplex c := elem_mem complex_nonempty hc
    rw [def3 zero_isComplex hc', XCMPLX_0.add_comm zero_isComplex hc', add_zero hc']
  · have hc' : isComplex c := elem_mem complex_nonempty hc
    rw [def3 hc' zero_isComplex, add_zero hc']

/-- `BINOP_2:Lm3`: `0 is_a_unity_wrt addreal`. -/
theorem lm3 : BINOP_1.is_a_unity_wrt (∅ : TarskiSet.{u}) addreal NUMBERS.REAL := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have hr' : isReal r := elem_mem real_nonempty hr
    rw [def9 zero_isReal hr', XCMPLX_0.add_comm zero_isComplex (isReal_isComplex hr'),
        add_zero (isReal_isComplex hr')]
  · have hr' : isReal r := elem_mem real_nonempty hr
    rw [def9 hr' zero_isReal, add_zero (isReal_isComplex hr')]

/-- `BINOP_2:Lm4`: `0 is_a_unity_wrt addrat`. -/
theorem lm4 : BINOP_1.is_a_unity_wrt (∅ : TarskiSet.{u}) addrat NUMBERS.RAT := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have hw' : RAT_1.isRational w := elem_mem rat_nonempty hw
    rw [def15 zero_isRat hw', XCMPLX_0.add_comm zero_isComplex (isRat_isComplex hw'),
        add_zero (isRat_isComplex hw')]
  · have hw' : RAT_1.isRational w := elem_mem rat_nonempty hw
    rw [def15 hw' zero_isRat, add_zero (isRat_isComplex hw')]

/-- `BINOP_2:Lm5`: `0 is_a_unity_wrt addint`. -/
theorem lm5 : BINOP_1.is_a_unity_wrt (∅ : TarskiSet.{u}) addint NUMBERS.INT := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have hi' : INT_1.isInteger i := elem_mem int_nonempty hi
    rw [def20 zero_isInt hi', XCMPLX_0.add_comm zero_isComplex (isInt_isComplex hi'),
        add_zero (isInt_isComplex hi')]
  · have hi' : INT_1.isInteger i := elem_mem int_nonempty hi
    rw [def20 hi' zero_isInt, add_zero (isInt_isComplex hi')]

/-- `BINOP_2:Lm6`: `0 is_a_unity_wrt addnat`. -/
theorem lm6 : BINOP_1.is_a_unity_wrt (∅ : TarskiSet.{u}) addnat NUMBERS.NAT := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have hn' : ORDINAL1.isNatural n := (ORDINAL1.def12 n).mpr (elem_mem nat_nonempty hn)
    rw [def23 zero_isNat hn', XCMPLX_0.add_comm zero_isComplex (isNat_isComplex hn'),
        add_zero (isNat_isComplex hn')]
  · have hn' : ORDINAL1.isNatural n := (ORDINAL1.def12 n).mpr (elem_mem nat_nonempty hn)
    rw [def23 hn' zero_isNat, add_zero (isNat_isComplex hn')]

/-- `BINOP_2:Lm7`: `1 ∈ NAT`. -/
theorem lm7 : (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.NAT :=
  (ORDINAL1.def12 _).mp ARYTM_3.lm2

private theorem one_isComplex : isComplex (FUNCT_3.one : TarskiSet.{u}) := NUMBERS.th20 FUNCT_3.one lm7
private theorem one_isReal : isReal (FUNCT_3.one : TarskiSet.{u}) := NUMBERS.th19 FUNCT_3.one lm7
private theorem one_isRat : RAT_1.isRational (FUNCT_3.one : TarskiSet.{u}) := NUMBERS.th18 FUNCT_3.one lm7
private theorem one_isInt : INT_1.isInteger (FUNCT_3.one : TarskiSet.{u}) := NUMBERS.th17 FUNCT_3.one lm7
private theorem one_isNat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := (ORDINAL1.def12 _).mpr lm7

/-- `BINOP_2:Lm8`: `1 is_a_unity_wrt multcomplex`. -/
theorem lm8 : BINOP_1.is_a_unity_wrt (FUNCT_3.one : TarskiSet.{u}) multcomplex NUMBERS.COMPLEX := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have hc' : isComplex c := elem_mem complex_nonempty hc
    rw [def5 one_isComplex hc', XCMPLX_0.mul_comm one_isComplex hc', mul_one hc']
  · have hc' : isComplex c := elem_mem complex_nonempty hc
    rw [def5 hc' one_isComplex, mul_one hc']

/-- `BINOP_2:Lm9`: `1 is_a_unity_wrt multreal`. -/
theorem lm9 : BINOP_1.is_a_unity_wrt (FUNCT_3.one : TarskiSet.{u}) multreal NUMBERS.REAL := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have hr' : isReal r := elem_mem real_nonempty hr
    rw [def11 one_isReal hr', XCMPLX_0.mul_comm one_isComplex (isReal_isComplex hr'),
        mul_one (isReal_isComplex hr')]
  · have hr' : isReal r := elem_mem real_nonempty hr
    rw [def11 hr' one_isReal, mul_one (isReal_isComplex hr')]

/-- `BINOP_2:Lm10`: `1 is_a_unity_wrt multrat`. -/
theorem lm10 : BINOP_1.is_a_unity_wrt (FUNCT_3.one : TarskiSet.{u}) multrat NUMBERS.RAT := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have hw' : RAT_1.isRational w := elem_mem rat_nonempty hw
    rw [def17 one_isRat hw', XCMPLX_0.mul_comm one_isComplex (isRat_isComplex hw'),
        mul_one (isRat_isComplex hw')]
  · have hw' : RAT_1.isRational w := elem_mem rat_nonempty hw
    rw [def17 hw' one_isRat, mul_one (isRat_isComplex hw')]

/-- `BINOP_2:Lm11`: `1 is_a_unity_wrt multint`. -/
theorem lm11 : BINOP_1.is_a_unity_wrt (FUNCT_3.one : TarskiSet.{u}) multint NUMBERS.INT := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have hi' : INT_1.isInteger i := elem_mem int_nonempty hi
    rw [def22 one_isInt hi', XCMPLX_0.mul_comm one_isComplex (isInt_isComplex hi'),
        mul_one (isInt_isComplex hi')]
  · have hi' : INT_1.isInteger i := elem_mem int_nonempty hi
    rw [def22 hi' one_isInt, mul_one (isInt_isComplex hi')]

/-- `BINOP_2:Lm12`: `1 is_a_unity_wrt multnat`. -/
theorem lm12 : BINOP_1.is_a_unity_wrt (FUNCT_3.one : TarskiSet.{u}) multnat NUMBERS.NAT := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have hn' : ORDINAL1.isNatural n := (ORDINAL1.def12 n).mpr (elem_mem nat_nonempty hn)
    rw [def24 one_isNat hn', XCMPLX_0.mul_comm one_isComplex (isNat_isComplex hn'),
        mul_one (isNat_isComplex hn')]
  · have hn' : ORDINAL1.isNatural n := (ORDINAL1.def12 n).mpr (elem_mem nat_nonempty hn)
    rw [def24 hn' one_isNat, mul_one (isNat_isComplex hn')]

/-! ## Cluster registrations: `having_a_unity` -/

theorem addcomplex_having_a_unity : SETWISEO.isHavingAUnity (addcomplex : TarskiSet.{u}) NUMBERS.COMPLEX :=
  ⟨∅, SUBSET_1.isElement_of zero_isComplex, lm2⟩
theorem addreal_having_a_unity : SETWISEO.isHavingAUnity (addreal : TarskiSet.{u}) NUMBERS.REAL :=
  ⟨∅, SUBSET_1.isElement_of zero_isReal, lm3⟩
theorem addrat_having_a_unity : SETWISEO.isHavingAUnity (addrat : TarskiSet.{u}) NUMBERS.RAT :=
  ⟨∅, SUBSET_1.isElement_of zero_isRat, lm4⟩
theorem addint_having_a_unity : SETWISEO.isHavingAUnity (addint : TarskiSet.{u}) NUMBERS.INT :=
  ⟨∅, SUBSET_1.isElement_of zero_isInt, lm5⟩
theorem addnat_having_a_unity : SETWISEO.isHavingAUnity (addnat : TarskiSet.{u}) NUMBERS.NAT :=
  ⟨∅, SUBSET_1.isElement_of lm1, lm6⟩

theorem multcomplex_having_a_unity : SETWISEO.isHavingAUnity (multcomplex : TarskiSet.{u}) NUMBERS.COMPLEX :=
  ⟨FUNCT_3.one, SUBSET_1.isElement_of one_isComplex, lm8⟩
theorem multreal_having_a_unity : SETWISEO.isHavingAUnity (multreal : TarskiSet.{u}) NUMBERS.REAL :=
  ⟨FUNCT_3.one, SUBSET_1.isElement_of one_isReal, lm9⟩
theorem multrat_having_a_unity : SETWISEO.isHavingAUnity (multrat : TarskiSet.{u}) NUMBERS.RAT :=
  ⟨FUNCT_3.one, SUBSET_1.isElement_of one_isRat, lm10⟩
theorem multint_having_a_unity : SETWISEO.isHavingAUnity (multint : TarskiSet.{u}) NUMBERS.INT :=
  ⟨FUNCT_3.one, SUBSET_1.isElement_of one_isInt, lm11⟩
theorem multnat_having_a_unity : SETWISEO.isHavingAUnity (multnat : TarskiSet.{u}) NUMBERS.NAT :=
  ⟨FUNCT_3.one, SUBSET_1.isElement_of lm7, lm12⟩

/-! ## Theorems `th1`–`th10`: `the_unity_wrt` for each operation -/

/-- `BINOP_2:1`: `the_unity_wrt addcomplex = 0`. -/
theorem th1 : BINOP_1.the_unity_wrt addcomplex_having_a_unity = (∅ : TarskiSet.{u}) :=
  BINOP_1.th10 (BINOP_1.the_unity_wrt_isElement addcomplex_having_a_unity)
    (SUBSET_1.isElement_of zero_isComplex) (BINOP_1.def8 addcomplex_having_a_unity) lm2

/-- `BINOP_2:2`: `the_unity_wrt addreal = 0`. -/
theorem th2 : BINOP_1.the_unity_wrt addreal_having_a_unity = (∅ : TarskiSet.{u}) :=
  BINOP_1.th10 (BINOP_1.the_unity_wrt_isElement addreal_having_a_unity)
    (SUBSET_1.isElement_of zero_isReal) (BINOP_1.def8 addreal_having_a_unity) lm3

/-- `BINOP_2:3`: `the_unity_wrt addrat = 0`. -/
theorem th3 : BINOP_1.the_unity_wrt addrat_having_a_unity = (∅ : TarskiSet.{u}) :=
  BINOP_1.th10 (BINOP_1.the_unity_wrt_isElement addrat_having_a_unity)
    (SUBSET_1.isElement_of zero_isRat) (BINOP_1.def8 addrat_having_a_unity) lm4

/-- `BINOP_2:4`: `the_unity_wrt addint = 0`. -/
theorem th4 : BINOP_1.the_unity_wrt addint_having_a_unity = (∅ : TarskiSet.{u}) :=
  BINOP_1.th10 (BINOP_1.the_unity_wrt_isElement addint_having_a_unity)
    (SUBSET_1.isElement_of zero_isInt) (BINOP_1.def8 addint_having_a_unity) lm5

/-- `BINOP_2:5`: `the_unity_wrt addnat = 0`. -/
theorem th5 : BINOP_1.the_unity_wrt addnat_having_a_unity = (∅ : TarskiSet.{u}) :=
  BINOP_1.th10 (BINOP_1.the_unity_wrt_isElement addnat_having_a_unity)
    (SUBSET_1.isElement_of lm1) (BINOP_1.def8 addnat_having_a_unity) lm6

/-- `BINOP_2:6`: `the_unity_wrt multcomplex = 1`. -/
theorem th6 : BINOP_1.the_unity_wrt multcomplex_having_a_unity = (FUNCT_3.one : TarskiSet.{u}) :=
  BINOP_1.th10 (BINOP_1.the_unity_wrt_isElement multcomplex_having_a_unity)
    (SUBSET_1.isElement_of one_isComplex) (BINOP_1.def8 multcomplex_having_a_unity) lm8

/-- `BINOP_2:7`: `the_unity_wrt multreal = 1`. -/
theorem th7 : BINOP_1.the_unity_wrt multreal_having_a_unity = (FUNCT_3.one : TarskiSet.{u}) :=
  BINOP_1.th10 (BINOP_1.the_unity_wrt_isElement multreal_having_a_unity)
    (SUBSET_1.isElement_of one_isReal) (BINOP_1.def8 multreal_having_a_unity) lm9

/-- `BINOP_2:8`: `the_unity_wrt multrat = 1`. -/
theorem th8 : BINOP_1.the_unity_wrt multrat_having_a_unity = (FUNCT_3.one : TarskiSet.{u}) :=
  BINOP_1.th10 (BINOP_1.the_unity_wrt_isElement multrat_having_a_unity)
    (SUBSET_1.isElement_of one_isRat) (BINOP_1.def8 multrat_having_a_unity) lm10

/-- `BINOP_2:9`: `the_unity_wrt multint = 1`. -/
theorem th9 : BINOP_1.the_unity_wrt multint_having_a_unity = (FUNCT_3.one : TarskiSet.{u}) :=
  BINOP_1.th10 (BINOP_1.the_unity_wrt_isElement multint_having_a_unity)
    (SUBSET_1.isElement_of one_isInt) (BINOP_1.def8 multint_having_a_unity) lm11

/-- `BINOP_2:10`: `the_unity_wrt multnat = 1`. -/
theorem th10 : BINOP_1.the_unity_wrt multnat_having_a_unity = (FUNCT_3.one : TarskiSet.{u}) :=
  BINOP_1.th10 (BINOP_1.the_unity_wrt_isElement multnat_having_a_unity)
    (SUBSET_1.isElement_of lm7) (BINOP_1.def8 multnat_having_a_unity) lm12

end BINOP_2
