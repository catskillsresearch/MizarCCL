/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/realset1.miz`.
Authors: Józef Białas (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.BINOP_1
public import MizarCCL.FUNCT_3
public import MizarCCL.CARD_1

/-!
# Group and Field Definitions

1–1 Lean rendering of Mizar article `REALSET1`
(`vendor/mml/realset1.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 73 in `mizarccl_translation_order.yaml`).

Covers:
- All 7 definitions (`def1` `isPreserv`, `def2` `restrictBinOp` `R||A`,
  `def3` `is_Bin_Op_Preserv`, `def4` `isPresv`, `def5` `restrictPresv` `F|||A`,
  `def6` `isDnT`, `def7` `restrictDnT` `F!(A,x)`) plus functor redefinition
  for `R||A`;
- All 8 theorems (`th1`–`th8`, zero canceled slots);
- All 3 cluster registrations (`restrictBinOp_isRelation`,
  `restrictBinOp_isFunction`, `diff_singleton_nonempty`).
-/

@[expose] public section

universe u

namespace REALSET1

open TarskiSet TARSKI

/-! ## `Th1` and `Def1` (`Preserv of F`) -/

/-- `REALSET1:1` — For `F : [:X, X:] → X` and `x ∈ [:X, X:]`, `F.x ∈ X`. -/
theorem th1 {X x F : TarskiSet.{u}}
    (hF : FUNCT_2.isFunctionOf F (ZFMISC_1.product X X) X)
    (hx : x ∈ ZFMISC_1.product X X) :
    FUNCT_1.apply F x ∈ X := by
  have hdom : RELAT_1.dom F = ZFMISC_1.product X X := by
    by_cases hX : X = (∅ : TarskiSet.{u})
    · subst hX
      rw [(ZFMISC_1.th90 (X := ∅) (Y := ∅)).mpr (Or.inl rfl)] at hx
      exact ((XBOOLE_0.empty_iff x).mp hx).elim
    · exact hF.2.1 hX
  have hpair : TARSKI.pair x (FUNCT_1.apply F x) ∈ F :=
    (FUNCT_1.th1 (FUNCT_2.functionOf_isFunction hF).2).mpr ⟨hdom.symm ▸ hx, rfl⟩
  have hprod : TARSKI.pair x (FUNCT_1.apply F x) ∈ ZFMISC_1.product (ZFMISC_1.product X X) X :=
    hF.1.2 _ hpair
  exact (ZFMISC_1.th87.mp hprod).2

/-- `REALSET1:def 1` — Mode `Preserv of F`: a subset `A ⊆ X` closed under binary operation `F`. -/
def isPreserv (A F X : TarskiSet.{u}) : Prop :=
  A ⊆ X ∧
  ∀ x, x ∈ ZFMISC_1.product A A → FUNCT_1.apply F x ∈ A

theorem def1 (A F X : TarskiSet.{u}) :
    isPreserv A F X ↔
      A ⊆ X ∧
      ∀ x, x ∈ ZFMISC_1.product A A → FUNCT_1.apply F x ∈ A :=
  Iff.rfl

/-- Existence of `Preserv of F` (`X` itself). -/
theorem preserv_exists {X F : TarskiSet.{u}} (hF : BINOP_1.isBinOp F X) :
    ∃ A, isPreserv A F X :=
  ⟨X, fun _ hz => hz, fun _ hx => th1 hF hx⟩

/-! ## `Def2` (`R||A`), registrations, `Th2`, and redefinition -/

/-- `REALSET1:def 2` — `R||A = R | [:A, A:]`. -/
noncomputable def restrictBinOp (R A : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.restrict R (ZFMISC_1.product A A)

theorem def2 (R A : TarskiSet.{u}) :
    restrictBinOp R A = RELAT_1.restrict R (ZFMISC_1.product A A) :=
  rfl

/-- Cluster registration: `R||A` is Relation-like. -/
theorem restrictBinOp_isRelation (R A : TarskiSet.{u}) :
    RELAT_1.isRelation (restrictBinOp R A) :=
  RELAT_1.restrict_isRelation R (ZFMISC_1.product A A)

/-- Cluster registration: `R||A` is Function-like when `R` is a Function. -/
theorem restrictBinOp_isFunction {R : TarskiSet.{u}} (hR : FUNCT_1.isFunction R) (A : TarskiSet.{u}) :
    FUNCT_1.isFunction (restrictBinOp R A) :=
  FUNCT_1.restrict_isFunction hR

/-- `REALSET1:2` — For `F : BinOp of X` and `A : Preserv of F`, `F||A` is a `BinOp of A`. -/
theorem th2 {X F A : TarskiSet.{u}}
    (hF : BINOP_1.isBinOp F X) (hA : isPreserv A F X) :
    BINOP_1.isBinOp (restrictBinOp F A) A := by
  have hsub : A ⊆ X := hA.1
  have hdomF : RELAT_1.dom F = ZFMISC_1.product X X := by
    by_cases hX : X = (∅ : TarskiSet.{u})
    · subst hX
      have hF0 : F = (∅ : TarskiSet.{u}) := hF.2.2 rfl
      rw [hF0, RELAT_1.th38.1, (ZFMISC_1.th90 (X := ∅) (Y := ∅)).mpr (Or.inl rfl)]
    · exact hF.2.1 hX
  have hdom : RELAT_1.dom (restrictBinOp F A) = ZFMISC_1.product A A :=
    RELAT_1.th62 (hdomF.symm ▸ ZFMISC_1.th96 hsub hsub)
  refine FUNCT_2.th3 (restrictBinOp_isFunction (FUNCT_2.functionOf_isFunction hF) A) hdom ?_
  intro x hx
  have heq : FUNCT_1.apply (restrictBinOp F A) x = FUNCT_1.apply F x :=
    FUNCT_1.th47 (FUNCT_2.functionOf_isFunction hF).2 (hdom.symm ▸ hx)
  rw [heq]
  exact hA.2 x hx

/-- Redefinition: `F||A` is a `BinOp of A` for `A : Preserv of F`. -/
theorem restrictBinOp_isBinOp {X F A : TarskiSet.{u}}
    (hF : BINOP_1.isBinOp F X) (hA : isPreserv A F X) :
    BINOP_1.isBinOp (restrictBinOp F A) A :=
  th2 hF hA

/-! ## `Th3`–`Th4` and `Def3` (`is_Bin_Op_Preserv`) -/

/-- `REALSET1:3` — `X` is non-trivial iff `X \ {x}` is non-empty for every `x`. -/
theorem th3 (X : TarskiSet.{u}) :
    ¬ ZFMISC_1.isTrivial X ↔ ∀ x, X \ TARSKI.singleton x ≠ (∅ : TarskiSet.{u}) := by
  constructor
  · intro hnt x
    have hXne : X ≠ (∅ : TarskiSet.{u}) := fun h0 => hnt (h0 ▸ ZFMISC_1.empty_trivial)
    have hXnes : X ≠ TARSKI.singleton x := fun hs => hnt (hs ▸ ZFMISC_1.singleton_trivial x)
    obtain ⟨y, hyX, hxy⟩ := ZFMISC_1.th35 hXnes hXne
    have hyn : y ∉ TARSKI.singleton x := fun hm => hxy ((TARSKI.def1 x y).mp hm)
    have hyd : y ∈ X \ TARSKI.singleton x := (XBOOLE_0.def5 X (TARSKI.singleton x) y).mpr ⟨hyX, hyn⟩
    exact fun h0 => (XBOOLE_0.empty_iff y).mp (h0 ▸ hyd)
  · intro hall htriv
    have hne0 : X \ TARSKI.singleton (∅ : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := hall ∅
    obtain ⟨x, hx0⟩ := XBOOLE_0.th7 hne0
    have hxX : x ∈ X := ((XBOOLE_0.def5 X (TARSKI.singleton ∅) x).mp hx0).1
    obtain ⟨y, hy⟩ := XBOOLE_0.th7 (hall x)
    have hy' := (XBOOLE_0.def5 X (TARSKI.singleton x) y).mp hy
    have hxy : y = x := htriv y x hy'.1 hxX
    exact hy'.2 ((TARSKI.def1 x y).mpr hxy)

/-- `REALSET1:4` — There exists a non-empty set `A` such that `A \ {z}` is non-empty for every `z ∈ A`. -/
theorem th4 :
    ∃ A : TarskiSet.{u}, A ≠ (∅ : TarskiSet.{u}) ∧
      ∀ z, SUBSET_1.isElement z A → A \ TARSKI.singleton z ≠ (∅ : TarskiSet.{u}) := by
  let B : TarskiSet.{u} := TARSKI.upair CARD_1.num0 CARD_1.num1
  have h01 : (CARD_1.num0 : TarskiSet.{u}) ≠ CARD_1.num1 := by
    intro h
    have h0in : CARD_1.num0 ∈ CARD_1.num1 := by
      rw [CARD_1.th49]; exact (TARSKI.def1 _ _).mpr rfl
    rw [← h] at h0in
    exact (XBOOLE_0.empty_iff CARD_1.num0).mp h0in
  have h0B : CARD_1.num0 ∈ B := (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  have h1B : CARD_1.num1 ∈ B := (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  have hBne : ¬ XBOOLE_0.isEmpty B := fun he => he ⟨CARD_1.num0, h0B⟩
  refine ⟨B, fun h0 => (XBOOLE_0.empty_iff CARD_1.num0).mp (h0 ▸ h0B), ?_⟩
  intro z hz
  have hzB : z ∈ B := SUBSET_1.isElement_mem hBne hz
  rcases (TARSKI.def2 CARD_1.num0 CARD_1.num1 z).mp hzB with rfl | rfl
  · have hmem : CARD_1.num1 ∈ B \ TARSKI.singleton CARD_1.num0 :=
      (XBOOLE_0.def5 B (TARSKI.singleton CARD_1.num0) CARD_1.num1).mpr
        ⟨h1B, fun hm => h01 ((TARSKI.def1 _ _).mp hm).symm⟩
    exact fun h0 => (XBOOLE_0.empty_iff CARD_1.num1).mp (h0 ▸ hmem)
  · have hmem : CARD_1.num0 ∈ B \ TARSKI.singleton CARD_1.num1 :=
      (XBOOLE_0.def5 B (TARSKI.singleton CARD_1.num1) CARD_1.num0).mpr
        ⟨h0B, fun hm => h01 ((TARSKI.def1 _ _).mp hm)⟩
    exact fun h0 => (XBOOLE_0.empty_iff CARD_1.num0).mp (h0 ▸ hmem)

/-- `REALSET1:def 3` — `F is_Bin_Op_Preserv x`: `X \ {x}` is a `Preserv of F` and `F||(X\{x})` is a `BinOp of X\{x}`. -/
def is_Bin_Op_Preserv (F x X : TarskiSet.{u}) : Prop :=
  isPreserv (X \ TARSKI.singleton x) F X ∧
  BINOP_1.isBinOp (restrictBinOp F (X \ TARSKI.singleton x)) (X \ TARSKI.singleton x)

theorem def3 (F x X : TarskiSet.{u}) :
    is_Bin_Op_Preserv F x X ↔
      isPreserv (X \ TARSKI.singleton x) F X ∧
      BINOP_1.isBinOp (restrictBinOp F (X \ TARSKI.singleton x)) (X \ TARSKI.singleton x) :=
  Iff.rfl

/-! ## `Th5`–`Th6`, `Def4` (`Presv of X, A`), and `Def5` (`F|||A`) -/

/-- `REALSET1:5` — For every `A ⊆ X`, there exists `F : BinOp of X` preserving `A`. -/
theorem th5 {X A : TarskiSet.{u}} (hA : A ⊆ X) :
    ∃ F, BINOP_1.isBinOp F X ∧
      ∀ x, x ∈ ZFMISC_1.product A A → FUNCT_1.apply F x ∈ A := by
  refine ⟨FUNCT_3.pr1 X X, ?_, ?_⟩
  · refine FUNCT_2.th3 (FUNCT_3.pr1_isFunction X X) (FUNCT_3.pr1_dom X X) ?_
    intro x hx
    obtain ⟨p, q, hp, hq, rfl⟩ := (ZFMISC_1.def2 X X x).mp hx
    change BINOP_1.apply2 (FUNCT_3.pr1 X X) p q ∈ X
    rw [FUNCT_3.def4 hp hq]; exact hp
  · intro x hx
    obtain ⟨p, q, hp, hq, rfl⟩ := (ZFMISC_1.def2 A A x).mp hx
    change BINOP_1.apply2 (FUNCT_3.pr1 X X) p q ∈ A
    rw [FUNCT_3.def4 (hA p hp) (hA q hq)]; exact hp

/-- `REALSET1:def 4` — Mode `Presv of X, A`: a `BinOp of X` preserving `A`. -/
def isPresv (F X A : TarskiSet.{u}) : Prop :=
  BINOP_1.isBinOp F X ∧
  ∀ x, x ∈ ZFMISC_1.product A A → FUNCT_1.apply F x ∈ A

theorem def4 (F X A : TarskiSet.{u}) :
    isPresv F X A ↔
      BINOP_1.isBinOp F X ∧
      ∀ x, x ∈ ZFMISC_1.product A A → FUNCT_1.apply F x ∈ A :=
  Iff.rfl

theorem presv_exists {X A : TarskiSet.{u}} (hA : A ⊆ X) :
    ∃ F, isPresv F X A :=
  th5 hA

/-- `REALSET1:6` — For `F : Presv of X, A`, `F||A` is a `BinOp of A`. -/
theorem th6 {X A F : TarskiSet.{u}}
    (hA : A ⊆ X) (hF : isPresv F X A) :
    BINOP_1.isBinOp (restrictBinOp F A) A :=
  th2 hF.1 ⟨hA, hF.2⟩

/-- `REALSET1:def 5` — `F|||A = F||A`. -/
noncomputable def restrictPresv (F A : TarskiSet.{u}) : TarskiSet.{u} :=
  restrictBinOp F A

theorem def5 (F A : TarskiSet.{u}) :
    restrictPresv F A = restrictBinOp F A :=
  rfl

theorem restrictPresv_isBinOp {X A F : TarskiSet.{u}}
    (hA : A ⊆ X) (hF : isPresv F X A) :
    BINOP_1.isBinOp (restrictPresv F A) A :=
  th6 hA hF

/-! ## `Def6` (`DnT of x, A`), `Th7`, and `Def7` (`F!(A, x)`) -/

/-- `REALSET1:def 6` — Mode `DnT of x, A`: a `BinOp of A` preserving `A \ {x}`. -/
def isDnT (F x A : TarskiSet.{u}) : Prop :=
  BINOP_1.isBinOp F A ∧
  ∀ y, y ∈ ZFMISC_1.product (A \ TARSKI.singleton x) (A \ TARSKI.singleton x) →
    FUNCT_1.apply F y ∈ A \ TARSKI.singleton x

theorem def6 (F x A : TarskiSet.{u}) :
    isDnT F x A ↔
      BINOP_1.isBinOp F A ∧
      ∀ y, y ∈ ZFMISC_1.product (A \ TARSKI.singleton x) (A \ TARSKI.singleton x) →
        FUNCT_1.apply F y ∈ A \ TARSKI.singleton x :=
  Iff.rfl

theorem dnt_exists (A x : TarskiSet.{u}) :
    ∃ F, isDnT F x A :=
  th5 (fun z hz => ((XBOOLE_0.def5 A (TARSKI.singleton x) z).mp hz).1)

/-- `REALSET1:7` — For non-trivial `A`, `x ∈ A`, and `F : DnT of x, A`, `F||(A\{x})` is a `BinOp of A\{x}`. -/
theorem th7 {A x F : TarskiSet.{u}}
    (_hA : ¬ ZFMISC_1.isTrivial A) (_hx : SUBSET_1.isElement x A) (hF : isDnT F x A) :
    BINOP_1.isBinOp (restrictBinOp F (A \ TARSKI.singleton x)) (A \ TARSKI.singleton x) :=
  th2 hF.1 ⟨fun z hz => ((XBOOLE_0.def5 A (TARSKI.singleton x) z).mp hz).1, hF.2⟩

/-- `REALSET1:def 7` — `F!(A, x) = F||(A \ {x})`. -/
noncomputable def restrictDnT (F A x : TarskiSet.{u}) : TarskiSet.{u} :=
  restrictBinOp F (A \ TARSKI.singleton x)

theorem def7 (F A x : TarskiSet.{u}) :
    restrictDnT F A x = restrictBinOp F (A \ TARSKI.singleton x) :=
  rfl

theorem restrictDnT_isBinOp {A x F : TarskiSet.{u}}
    (hA : ¬ ZFMISC_1.isTrivial A) (hx : SUBSET_1.isElement x A) (hF : isDnT F x A) :
    BINOP_1.isBinOp (restrictDnT F A x) (A \ TARSKI.singleton x) :=
  th7 hA hx hF

/-! ## `Th8` and cluster registration -/

/-- `REALSET1:8` — For non-trivial `F` and `A : Singleton of F`, `F \ A` is non-empty. -/
theorem th8 {F A : TarskiSet.{u}}
    (hF : ¬ ZFMISC_1.isTrivial F) (hA : CARD_1.isSingletonOf A F) :
    F \ A ≠ (∅ : TarskiSet.{u}) := by
  have hFne : F ≠ (∅ : TarskiSet.{u}) := fun h0 => hF (h0 ▸ ZFMISC_1.empty_trivial)
  obtain ⟨x, _, rfl⟩ := CARD_1.th65 hFne hA
  exact (th3 F).mp hF x

/-- Cluster registration: `F \ A` is non-empty for non-trivial `F` and `Singleton of F`. -/
theorem diff_singleton_nonempty {F A : TarskiSet.{u}}
    (hF : ¬ ZFMISC_1.isTrivial F) (hA : CARD_1.isSingletonOf A F) :
    F \ A ≠ (∅ : TarskiSet.{u}) :=
  th8 hF hA

end REALSET1
