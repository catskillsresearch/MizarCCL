/-
Copyright (c) 1995-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/
module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.BINOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.FINSET_1
public import MizarCCL.NAT_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FUNCOP_1
public import MizarCCL.PBOOLE
public import MizarCCL.FUNCT_7

/-!
# STRUCT_0 — Preliminaries to Structures

1–1 translation of Mizar's `STRUCT_0` (`vendor/mml/struct_0.miz`,
*Preliminaries to Structures*, by Library Committee).

Introduces the root of Mizar's algebraic and topological structure hierarchy:
- `OneSorted` (`1-sorted`), `ZeroStr`, `OneStr`, `ZeroOneStr`, `TwoSorted` (`2-sorted`)
- Definitions `Def1`–`Def21`
- Theorems `th1`–`th4`
- All existence and coherence cluster registrations.
-/

@[expose] public section

namespace STRUCT_0

private theorem isEmpty_iff_eq_empty (X : TarskiSet.{u}) :
    XBOOLE_0.isEmpty X ↔ X = (∅ : TarskiSet.{u}) :=
  ⟨fun h => TARSKI.th1 fun x =>
      ⟨fun hx => False.elim (h ⟨x, hx⟩), fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩,
    fun h ⟨x, hx⟩ => (XBOOLE_0.empty_iff x).mp (h ▸ hx)⟩

/-! ## 1-sorted structures -/

/-- Mizar `struct 1-sorted (# carrier -> set #)`. -/
structure OneSorted.{u} where
  carrier : TarskiSet.{u}

/-- `STRUCT_0:def 1` — `S is empty` iff `the carrier of S is empty`. -/
def isEmpty (S : OneSorted.{u}) : Prop :=
  S.carrier = (∅ : TarskiSet.{u})

/-- Non-empty 1-sorted structure. -/
def isNonEmpty (S : OneSorted.{u}) : Prop :=
  S.carrier ≠ (∅ : TarskiSet.{u})

theorem exists_empty_OneSorted : ∃ S : OneSorted.{u}, isEmpty S :=
  ⟨⟨∅⟩, rfl⟩

theorem exists_nonEmpty_OneSorted : ∃ S : OneSorted.{u}, isNonEmpty S := by
  refine ⟨⟨TARSKI.singleton (∅ : TarskiSet.{u})⟩, fun h => ?_⟩
  change TARSKI.singleton (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) at h
  have hm : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) :=
    (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
  rw [h] at hm; exact (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp hm

theorem carrier_empty_of_isEmpty {S : OneSorted.{u}} (h : isEmpty S) :
    S.carrier = (∅ : TarskiSet.{u}) := h

theorem carrier_nonEmpty_of_isNonEmpty {S : OneSorted.{u}} (h : isNonEmpty S) :
    S.carrier ≠ (∅ : TarskiSet.{u}) := h

/-! ## Modes and basic functions on 1-sorted structures -/

/-- `Element of S` — `Element of the carrier of S`. -/
def isElement (x : TarskiSet.{u}) (S : OneSorted.{u}) : Prop :=
  SUBSET_1.isElement x S.carrier

/-- `Subset of S` — `Subset of the carrier of S`. -/
def isSubset (A : TarskiSet.{u}) (S : OneSorted.{u}) : Prop :=
  SUBSET_1.isSubset A S.carrier

/-- `Subset-Family of S` — `Subset-Family of the carrier of S`. -/
def isSubsetFamily (F : TarskiSet.{u}) (S : OneSorted.{u}) : Prop :=
  F ⊆ ZFMISC_1.bool S.carrier

/-- `Function of S, X`. -/
def isFunctionFrom (f : TarskiSet.{u}) (S : OneSorted.{u}) (X : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf f S.carrier X

/-- `Function of X, S`. -/
def isFunctionTo (f : TarskiSet.{u}) (X : TarskiSet.{u}) (S : OneSorted.{u}) : Prop :=
  FUNCT_2.isFunctionOf f X S.carrier

/-- `Function of S, T`. -/
def isFunctionBetween (f : TarskiSet.{u}) (S T : OneSorted.{u}) : Prop :=
  FUNCT_2.isFunctionOf f S.carrier T.carrier

/-- `STRUCT_0:def 2` — `{}T` (empty subset of `T`). -/
noncomputable def emptySubset (_T : OneSorted.{u}) : TarskiSet.{u} :=
  (∅ : TarskiSet.{u})

/-- `STRUCT_0:def 3` — `[#]T` (the whole carrier as a subset of `T`). -/
def wholeSubset (T : OneSorted.{u}) : TarskiSet.{u} :=
  T.carrier

theorem emptySubset_isSubset (T : OneSorted.{u}) : isSubset (emptySubset T) T :=
  fun x hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)

theorem wholeSubset_isSubset (T : OneSorted.{u}) : isSubset (wholeSubset T) T :=
  TARSKI.subset_refl T.carrier

theorem emptySubset_empty (T : OneSorted.{u}) : emptySubset T = (∅ : TarskiSet.{u}) := rfl

theorem wholeSubset_empty {T : OneSorted.{u}} (h : isEmpty T) :
    wholeSubset T = (∅ : TarskiSet.{u}) := h

theorem wholeSubset_nonEmpty {T : OneSorted.{u}} (h : isNonEmpty T) :
    wholeSubset T ≠ (∅ : TarskiSet.{u}) := h

theorem exists_nonEmpty_subset {S : OneSorted.{u}} (h : isNonEmpty S) :
    ∃ A : TarskiSet.{u}, isSubset A S ∧ A ≠ (∅ : TarskiSet.{u}) :=
  ⟨wholeSubset S, wholeSubset_isSubset S, h⟩

/-- `FinSequence of S`. -/
def isFinSequence (p : TarskiSet.{u}) (S : OneSorted.{u}) : Prop :=
  FINSEQ_1.isFinSequenceOf S.carrier p

/-- `ManySortedSet of S`. -/
def isManySortedSet (f : TarskiSet.{u}) (S : OneSorted.{u}) : Prop :=
  PBOOLE.isManySortedSet S.carrier f

/-- `STRUCT_0:def 4` — `id S = id (the carrier of S)`. -/
noncomputable def idStruct (S : OneSorted.{u}) : TarskiSet.{u} :=
  RELAT_1.id S.carrier

theorem idStruct_isFunction (S : OneSorted.{u}) :
    isFunctionBetween (idStruct S) S S := by
  have hrel : RELSET_1.isRelationOf (RELAT_1.id S.carrier) S.carrier S.carrier := by
    intro p hp
    rcases RELAT_1.id_isRelation S.carrier p hp with ⟨x, y, hxy⟩
    rw [hxy] at hp ⊢
    rcases (RELAT_1.def10 S.carrier x y).mp hp with ⟨hx, rfl⟩
    exact ZFMISC_1.th87.mpr ⟨hx, hx⟩
  refine ⟨⟨FUNCT_1.id_isFunction S.carrier, hrel⟩, ?_, ?_⟩
  · intro _; exact (@RELAT_1.th45 S.carrier).1
  · intro he
    change RELAT_1.id S.carrier = (∅ : TarskiSet.{u})
    rw [he]; exact RELAT_1.th55

/-- `sequence of S`. -/
def isSequence (s : TarskiSet.{u}) (S : OneSorted.{u}) : Prop :=
  NAT_1.isSequence S.carrier s

/-- `PartFunc of S, X`. -/
def isPartFuncFrom (f : TarskiSet.{u}) (S : OneSorted.{u}) (X : TarskiSet.{u}) : Prop :=
  PARTFUN1.isPartFunc f S.carrier X

/-- `PartFunc of X, S`. -/
def isPartFuncTo (f : TarskiSet.{u}) (X : TarskiSet.{u}) (S : OneSorted.{u}) : Prop :=
  PARTFUN1.isPartFunc f X S.carrier

/-- `PartFunc of S, T`. -/
def isPartFuncBetween (f : TarskiSet.{u}) (S T : OneSorted.{u}) : Prop :=
  PARTFUN1.isPartFunc f S.carrier T.carrier

/-- `STRUCT_0:def 5` — `x in S` iff `x in the carrier of S`. -/
def memStruct (x : TarskiSet.{u}) (S : OneSorted.{u}) : Prop :=
  x ∈ S.carrier

/-! ## Pointed structures: `ZeroStr`, `OneStr`, `ZeroOneStr` -/

/-- Mizar `struct (1-sorted) ZeroStr (# carrier -> set, ZeroF -> Element of the carrier #)`. -/
structure ZeroStr.{u} extends OneSorted.{u} where
  ZeroF : TarskiSet.{u}
  zeroF_elem : SUBSET_1.isElement ZeroF carrier

/-- Mizar `struct (1-sorted) OneStr (# carrier -> set, OneF -> Element of the carrier #)`. -/
structure OneStr.{u} extends OneSorted.{u} where
  OneF : TarskiSet.{u}
  oneF_elem : SUBSET_1.isElement OneF carrier

/-- Mizar `struct (ZeroStr, OneStr) ZeroOneStr`. -/
structure ZeroOneStr.{u} extends ZeroStr.{u}, OneStr.{u}

/-- `STRUCT_0:def 6` — `0.S = the ZeroF of S`. -/
def zero (S : ZeroStr.{u}) : TarskiSet.{u} := S.ZeroF

theorem zero_isElement (S : ZeroStr.{u}) : isElement (zero S) S.toOneSorted :=
  S.zeroF_elem

/-- `STRUCT_0:def 7` — `1.S = the OneF of S`. -/
def one (S : OneStr.{u}) : TarskiSet.{u} := S.OneF

theorem one_isElement (S : OneStr.{u}) : isElement (one S) S.toOneSorted :=
  S.oneF_elem

theorem exists_nonEmpty_ZeroStr : ∃ S : ZeroStr.{u}, isNonEmpty S.toOneSorted := by
  have hm : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) :=
    (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
  refine ⟨⟨⟨TARSKI.singleton (∅ : TarskiSet.{u})⟩, ∅, SUBSET_1.isElement_of hm⟩, fun h => ?_⟩
  change TARSKI.singleton (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) at h
  rw [h] at hm; exact (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp hm

/-- `STRUCT_0:def 8` — `S is degenerated` iff `0.S = 1.S`. -/
def isDegenerated (S : ZeroOneStr.{u}) : Prop :=
  zero S.toZeroStr = one S.toOneStr

/-! ## Trivial structures -/

/-- `STRUCT_0:def 9` — `IT is trivial` iff `the carrier of IT is trivial`. -/
def isTrivial (S : OneSorted.{u}) : Prop :=
  ZFMISC_1.isTrivial S.carrier

theorem isTrivial_of_isEmpty {S : OneSorted.{u}} (h : isEmpty S) : isTrivial S := by
  intro x y hx _
  exact False.elim ((XBOOLE_0.empty_iff x).mp (h ▸ hx))

theorem isNonEmpty_of_not_isTrivial {S : OneSorted.{u}} (h : ¬ isTrivial S) : isNonEmpty S :=
  fun he => h (isTrivial_of_isEmpty he)

/-- `STRUCT_0:def 10` — `S is trivial ↔ ∀ x y : Element of S, x = y`. -/
theorem def10 (S : OneSorted.{u}) :
    isTrivial S ↔ ∀ x y, isElement x S → isElement y S → x = y := by
  by_cases hne : ¬ XBOOLE_0.isEmpty S.carrier
  · constructor
    · intro htr x y hx hy
      exact htr x y (SUBSET_1.isElement_mem hne hx) (SUBSET_1.isElement_mem hne hy)
    · intro hall x y hx hy
      exact hall x y (SUBSET_1.isElement_of hx) (SUBSET_1.isElement_of hy)
  · have he : XBOOLE_0.isEmpty S.carrier := Classical.not_not.mp hne
    constructor
    · intro _ x y hx hy
      have hx0 : x = (∅ : TarskiSet.{u}) :=
        (isEmpty_iff_eq_empty x).mp ((SUBSET_1.isElement_iff_empty he).mp hx)
      have hy0 : y = (∅ : TarskiSet.{u}) :=
        (isEmpty_iff_eq_empty y).mp ((SUBSET_1.isElement_iff_empty he).mp hy)
      exact hx0.trans hy0.symm
    · intro _
      exact isTrivial_of_isEmpty ((isEmpty_iff_eq_empty S.carrier).mp he)

theorem not_isTrivial_of_not_isDegenerated {L : ZeroOneStr.{u}} (h : ¬ isDegenerated L) :
    ¬ isTrivial L.toOneSorted := fun htr =>
  h ((def10 L.toOneSorted).mp htr (zero L.toZeroStr) (one L.toOneStr)
    (zero_isElement L.toZeroStr) (one_isElement L.toOneStr))

private theorem num1_eq_singleton_zero :
    (CARD_1.num1 : TarskiSet.{u}) = TARSKI.singleton (∅ : TarskiSet.{u}) := by
  change ORDINAL1.succ (∅ : TarskiSet.{u}) = TARSKI.singleton (∅ : TarskiSet.{u})
  apply TARSKI.th1; intro x
  rw [ORDINAL1.th8, TARSKI.def1]
  exact ⟨fun h => h.elim (fun hm => False.elim ((XBOOLE_0.empty_iff x).mp hm)) id, Or.inr⟩

private theorem zero_mem_num2 : (CARD_1.num0 : TarskiSet.{u}) ∈ (CARD_1.num2 : TarskiSet.{u}) :=
  (ORDINAL1.th8 _ _).mpr (Or.inl (ORDINAL1.th6 CARD_1.num0))

private theorem one_mem_num2 : (CARD_1.num1 : TarskiSet.{u}) ∈ (CARD_1.num2 : TarskiSet.{u}) :=
  ORDINAL1.th6 CARD_1.num1

private theorem num0_ne_num1 : (CARD_1.num0 : TarskiSet.{u}) ≠ (CARD_1.num1 : TarskiSet.{u}) := by
  intro h
  have hm : (CARD_1.num0 : TarskiSet.{u}) ∈ (CARD_1.num1 : TarskiSet.{u}) :=
    ORDINAL1.th6 CARD_1.num0
  rw [← h] at hm
  exact (XBOOLE_0.empty_iff _).mp hm

theorem exists_trivial_nonEmpty_OneSorted :
    ∃ S : OneSorted.{u}, isTrivial S ∧ isNonEmpty S := by
  refine ⟨⟨CARD_1.num1⟩, ?_, fun h => ?_⟩
  · change ZFMISC_1.isTrivial CARD_1.num1
    rw [num1_eq_singleton_zero]
    intro x y hx hy
    rw [(TARSKI.def1 _ _).mp hx, (TARSKI.def1 _ _).mp hy]
  · change (CARD_1.num1 : TarskiSet.{u}) = (∅ : TarskiSet.{u}) at h
    have hm : (CARD_1.num0 : TarskiSet.{u}) ∈ (CARD_1.num1 : TarskiSet.{u}) :=
      ORDINAL1.th6 CARD_1.num0
    exact (XBOOLE_0.empty_iff _).mp (h ▸ hm)

theorem exists_nonTrivial_OneSorted : ∃ S : OneSorted.{u}, ¬ isTrivial S :=
  ⟨⟨CARD_1.num2⟩, fun htr => num0_ne_num1 (htr _ _ zero_mem_num2 one_mem_num2)⟩

theorem carrier_not_isTrivial {S : OneSorted.{u}} (h : ¬ isTrivial S) :
    ¬ ZFMISC_1.isTrivial S.carrier := h

theorem carrier_isTrivial {S : OneSorted.{u}} (h : isTrivial S) :
    ZFMISC_1.isTrivial S.carrier := h

/-! ## Finite and infinite 1-sorted structures -/

/-- `STRUCT_0:def 11` — `S is finite` iff `the carrier of S is finite`. -/
def isFinite (S : OneSorted.{u}) : Prop :=
  FINSET_1.isFinite S.carrier

/-- `S is infinite` (antonym of `S is finite`). -/
def isInfinite (S : OneSorted.{u}) : Prop :=
  ¬ isFinite S

theorem exists_finite_nonEmpty_OneSorted :
    ∃ S : OneSorted.{u}, isFinite S ∧ isNonEmpty S := by
  have hm : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) :=
    (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
  refine ⟨⟨TARSKI.singleton (∅ : TarskiSet.{u})⟩, FINSET_1.singleton_isFinite ∅, fun h => ?_⟩
  change TARSKI.singleton (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) at h
  rw [h] at hm; exact (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp hm

theorem carrier_isFinite {S : OneSorted.{u}} (h : isFinite S) :
    FINSET_1.isFinite S.carrier := h

theorem isFinite_of_isEmpty {S : OneSorted.{u}} (h : isEmpty S) : isFinite S := by
  rw [isFinite, h]; exact FINSET_1.empty_isFinite

private theorem omega_isInfinite : FINSET_1.isInfinite (ORDINAL1.omega : TarskiSet.{u}) := by
  intro hfin
  have hmem : CARD_1.card (ORDINAL1.omega : TarskiSet.{u}) ∈ (ORDINAL1.omega : TarskiSet.{u}) :=
    CARD_1.card_finite_mem_omega hfin
  rw [CARD_1.th47] at hmem
  exact ORDINAL1.not_two_cycle ⟨hmem, hmem⟩

theorem exists_infinite_OneSorted : ∃ S : OneSorted.{u}, isInfinite S :=
  ⟨⟨ORDINAL1.omega⟩, omega_isInfinite⟩

theorem carrier_isInfinite {S : OneSorted.{u}} (h : isInfinite S) :
    FINSET_1.isInfinite S.carrier := h

theorem isNonEmpty_of_isInfinite {S : OneSorted.{u}} (h : isInfinite S) : isNonEmpty S :=
  fun he => h (isFinite_of_isEmpty he)

theorem isFinite_of_isTrivial {S : OneSorted.{u}} (h : isTrivial S) : isFinite S := by
  by_cases hne : ∃ a, a ∈ S.carrier
  · rcases hne with ⟨a, ha⟩
    have heq : S.carrier = TARSKI.singleton a := by
      apply TARSKI.th1; intro x
      rw [TARSKI.def1]
      exact ⟨fun hx => h x a hx ha, fun hxa => hxa ▸ ha⟩
    rw [isFinite, heq]; exact FINSET_1.singleton_isFinite a
  · have he : S.carrier = (∅ : TarskiSet.{u}) := by
      apply TARSKI.th1; intro x
      exact ⟨fun hx => False.elim (hne ⟨x, hx⟩), fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩
    exact isFinite_of_isEmpty he

theorem not_isTrivial_of_isInfinite {S : OneSorted.{u}} (h : isInfinite S) : ¬ isTrivial S :=
  fun htr => h (isFinite_of_isTrivial htr)

/-! ## Zero elements and non-degenerated ZeroOneStr -/

/-- `STRUCT_0:def 12` — `x is zero` iff `x = 0.S`. -/
def isZero (S : ZeroStr.{u}) (x : TarskiSet.{u}) : Prop :=
  x = zero S

theorem zero_isZero (S : ZeroStr.{u}) : isZero S (zero S) := rfl

theorem exists_nonDegenerated_ZeroOneStr : ∃ S : ZeroOneStr.{u}, ¬ isDegenerated S := by
  have h0in : FUNCT_7.In (CARD_1.num0 : TarskiSet.{u}) CARD_1.num2 = CARD_1.num0 :=
    FUNCT_7.def1 zero_mem_num2
  have h1in : FUNCT_7.In (CARD_1.num1 : TarskiSet.{u}) CARD_1.num2 = CARD_1.num1 :=
    FUNCT_7.def1 one_mem_num2
  let S : ZeroOneStr.{u} :=
    { carrier := CARD_1.num2
      ZeroF := FUNCT_7.In CARD_1.num0 CARD_1.num2
      zeroF_elem := SUBSET_1.isElement_of (h0in.symm ▸ zero_mem_num2)
      OneF := FUNCT_7.In CARD_1.num1 CARD_1.num2
      oneF_elem := SUBSET_1.isElement_of (h1in.symm ▸ one_mem_num2) }
  refine ⟨S, ?_⟩
  change FUNCT_7.In CARD_1.num0 CARD_1.num2 ≠ FUNCT_7.In CARD_1.num1 CARD_1.num2
  rw [h0in, h1in]
  exact num0_ne_num1

theorem one_not_isZero {S : ZeroOneStr.{u}} (h : ¬ isDegenerated S) :
    ¬ isZero S.toZeroStr (one S.toOneStr) :=
  fun hz => h hz.symm

/-- `Cover of S` — `Cover of the carrier of S`. -/
def isCover (F : TarskiSet.{u}) (S : OneSorted.{u}) : Prop :=
  SETFAM_1.isCover F S.carrier

theorem wholeSubset_not_isProper (S : OneSorted.{u}) :
    ¬ SUBSET_1.isProper (wholeSubset S) S.carrier :=
  fun h => h rfl

/-! ## 2-sorted structures -/

/-- Mizar `struct (1-sorted) 2-sorted (# carrier, carrier' -> set #)`. -/
structure TwoSorted.{u} extends OneSorted.{u} where
  carrier' : TarskiSet.{u}

/-- `STRUCT_0:def 13` — `S is void` iff `the carrier' of S is empty`. -/
def isVoid (S : TwoSorted.{u}) : Prop :=
  S.carrier' = (∅ : TarskiSet.{u})

/-- Non-void 2-sorted structure. -/
def isNonVoid (S : TwoSorted.{u}) : Prop :=
  S.carrier' ≠ (∅ : TarskiSet.{u})

theorem exists_empty_void_TwoSorted :
    ∃ S : TwoSorted.{u}, isEmpty S.toOneSorted ∧ isVoid S :=
  ⟨⟨⟨∅⟩, ∅⟩, rfl, rfl⟩

theorem carrier'_empty_of_isVoid {S : TwoSorted.{u}} (h : isVoid S) :
    S.carrier' = (∅ : TarskiSet.{u}) := h

theorem exists_nonEmpty_nonVoid_TwoSorted :
    ∃ S : TwoSorted.{u}, isNonEmpty S.toOneSorted ∧ isNonVoid S := by
  have hm : (CARD_1.num0 : TarskiSet.{u}) ∈ (CARD_1.num1 : TarskiSet.{u}) :=
    ORDINAL1.th6 CARD_1.num0
  have h1ne : (CARD_1.num1 : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := fun h =>
    (XBOOLE_0.empty_iff _).mp (h ▸ hm)
  exact ⟨⟨⟨CARD_1.num1⟩, CARD_1.num1⟩, h1ne, h1ne⟩

theorem carrier'_nonEmpty_of_isNonVoid {S : TwoSorted.{u}} (h : isNonVoid S) :
    S.carrier' ≠ (∅ : TarskiSet.{u}) := h

/-! ## Constant functions, non-zero relations, cardinality, operations, and `NonZero` -/

/-- `STRUCT_0:def 14` — `X --> y = (the carrier of X) --> y`. -/
noncomputable def constFunc (X : OneSorted.{u}) (_Y : OneSorted.{u}) (y : TarskiSet.{u}) :
    TarskiSet.{u} :=
  FUNCOP_1.mapsTo X.carrier y

theorem constFunc_isFunction {X Y : OneSorted.{u}} (hY : isNonEmpty Y) {y : TarskiSet.{u}}
    (hy : isElement y Y) :
    isFunctionBetween (constFunc X Y y) X Y := by
  have hyY : y ∈ Y.carrier :=
    SUBSET_1.isElement_mem (fun he => hY ((isEmpty_iff_eq_empty Y.carrier).mp he)) hy
  have h13 := FUNCOP_1.th13 X.carrier y
  have hrel : RELSET_1.isRelationOf (FUNCOP_1.mapsTo X.carrier y) X.carrier Y.carrier := by
    intro p hp
    rcases FUNCOP_1.mapsTo_isRelation X.carrier y p hp with ⟨a, b, hEq⟩
    rw [hEq] at hp ⊢
    have ha : a ∈ X.carrier := h13.1 ▸ RELAT_1.pair_mem_dom hp
    have hb : b ∈ TARSKI.singleton y := h13.2 b (RELAT_1.pair_mem_rng hp)
    rw [(TARSKI.def1 y b).mp hb]
    exact ZFMISC_1.th87.mpr ⟨ha, hyY⟩
  refine ⟨⟨FUNCOP_1.mapsTo_isFunction X.carrier y, hrel⟩, ?_, fun hYe => False.elim (hY hYe)⟩
  intro _
  exact h13.1

theorem exists_zero_element (S : ZeroStr.{u}) :
    ∃ x : TarskiSet.{u}, isElement x S.toOneSorted ∧ isZero S x :=
  ⟨zero S, zero_isElement S, rfl⟩

theorem exists_nonTrivial_ZeroStr :
    ∃ S : ZeroStr.{u}, ¬ isTrivial S.toOneSorted := by
  have h0in : FUNCT_7.In (CARD_1.num0 : TarskiSet.{u}) CARD_1.num2 = CARD_1.num0 :=
    FUNCT_7.def1 zero_mem_num2
  let S : ZeroStr.{u} :=
    { carrier := CARD_1.num2
      ZeroF := FUNCT_7.In CARD_1.num0 CARD_1.num2
      zeroF_elem := SUBSET_1.isElement_of (h0in.symm ▸ zero_mem_num2) }
  exact ⟨S, fun htr => num0_ne_num1 (htr _ _ zero_mem_num2 one_mem_num2)⟩

theorem exists_nonZero_element {S : ZeroStr.{u}} (h : ¬ isTrivial S.toOneSorted) :
    ∃ x : TarskiSet.{u}, isElement x S.toOneSorted ∧ ¬ isZero S x := by
  have hne : ¬ ∀ x y, isElement x S.toOneSorted → isElement y S.toOneSorted → x = y :=
    fun hall => h ((def10 S.toOneSorted).mpr hall)
  have hex : ∃ x y, isElement x S.toOneSorted ∧ isElement y S.toOneSorted ∧ x ≠ y :=
    Classical.byContradiction fun hno =>
      hne fun x y hx hy => Classical.byContradiction fun hxy => hno ⟨x, y, hx, hy, hxy⟩
  rcases hex with ⟨x, y, hx, hy, hxy⟩
  by_cases hx0 : x = zero S
  · exact ⟨y, hy, fun hy0 => hxy (hx0.trans hy0.symm)⟩
  · exact ⟨x, hx, hx0⟩

/-- `STRUCT_0:def 15` — `R is non-zero` iff `¬ 0.S ∈ rng R`. -/
def isNonZeroRel (S : ZeroStr.{u}) (R : TarskiSet.{u}) : Prop :=
  ¬ zero S ∈ RELAT_1.rng R

/-- `STRUCT_0:def 16` — `card S = card (the carrier of S)`. -/
noncomputable def card (S : OneSorted.{u}) : TarskiSet.{u} :=
  CARD_1.card S.carrier

/-- `UnOp of S`. -/
def isUnOp (f : TarskiSet.{u}) (S : OneSorted.{u}) : Prop :=
  BINOP_1.isUnOp f S.carrier

/-- `BinOp of S`. -/
def isBinOp (f : TarskiSet.{u}) (S : OneSorted.{u}) : Prop :=
  BINOP_1.isBinOp f S.carrier

/-- `STRUCT_0:def 17` — `NonZero S = [#]S \ {0.S}`. -/
noncomputable def NonZero (S : ZeroStr.{u}) : TarskiSet.{u} :=
  XBOOLE_0.sdiffSet (wholeSubset S.toOneSorted) (TARSKI.singleton (zero S))

theorem NonZero_isSubset (S : ZeroStr.{u}) : isSubset (NonZero S) S.toOneSorted :=
  fun x hx => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1

/-- `STRUCT_0:1` (`Th1`) — `u ∈ NonZero S ↔ u is not zero`. -/
theorem th1 {S : ZeroStr.{u}} (hS : isNonEmpty S.toOneSorted) {u : TarskiSet.{u}}
    (hu : isElement u S.toOneSorted) :
    u ∈ NonZero S ↔ ¬ isZero S u := by
  have huS : u ∈ S.carrier :=
    SUBSET_1.isElement_mem (fun he => hS ((isEmpty_iff_eq_empty S.carrier).mp he)) hu
  rw [NonZero, wholeSubset, XBOOLE_0.sdiffSet_iff, TARSKI.def1]
  exact ⟨fun h => h.2, fun h => ⟨huS, h⟩⟩

/-- `STRUCT_0:def 18` — for non-empty `V : ZeroStr`, `V is trivial ↔ ∀ u : Element of V, u = 0.V`. -/
theorem def18 {V : ZeroStr.{u}} (_hV : isNonEmpty V.toOneSorted) :
    isTrivial V.toOneSorted ↔ ∀ u, isElement u V.toOneSorted → u = zero V := by
  constructor
  · intro htr u hu
    exact (def10 V.toOneSorted).mp htr u (zero V) hu (zero_isElement V)
  · intro hall
    rw [def10]
    intro a b ha hb
    exact (hall a ha).trans (hall b hb).symm

theorem NonZero_nonEmpty_of_not_isTrivial {V : ZeroStr.{u}} (h : ¬ isTrivial V.toOneSorted) :
    NonZero V ≠ (∅ : TarskiSet.{u}) := by
  have hne : isNonEmpty V.toOneSorted := isNonEmpty_of_not_isTrivial h
  rcases exists_nonZero_element h with ⟨u, hu, hu0⟩
  have hmem : u ∈ NonZero V := (th1 hne hu).mpr hu0
  intro he
  exact (XBOOLE_0.empty_iff u).mp (he ▸ hmem)

theorem exists_trivial_nonEmpty_ZeroStr :
    ∃ S : ZeroStr.{u}, isTrivial S.toOneSorted ∧ isNonEmpty S.toOneSorted := by
  have h01 : (CARD_1.num0 : TarskiSet.{u}) ∈ (CARD_1.num1 : TarskiSet.{u}) :=
    ORDINAL1.th6 CARD_1.num0
  have h0in : FUNCT_7.In (CARD_1.num0 : TarskiSet.{u}) CARD_1.num1 = CARD_1.num0 :=
    FUNCT_7.def1 h01
  let S : ZeroStr.{u} :=
    { carrier := CARD_1.num1
      ZeroF := FUNCT_7.In CARD_1.num0 CARD_1.num1
      zeroF_elem := SUBSET_1.isElement_of (h0in.symm ▸ h01) }
  refine ⟨S, ?_, fun h => ?_⟩
  · change ZFMISC_1.isTrivial CARD_1.num1
    rw [num1_eq_singleton_zero]
    intro x y hx hy
    rw [(TARSKI.def1 _ _).mp hx, (TARSKI.def1 _ _).mp hy]
  · change (CARD_1.num1 : TarskiSet.{u}) = (∅ : TarskiSet.{u}) at h
    exact (XBOOLE_0.empty_iff _).mp (h ▸ h01)

theorem NonZero_empty_of_isTrivial {S : ZeroStr.{u}} (htr : isTrivial S.toOneSorted)
    (hne : isNonEmpty S.toOneSorted) :
    NonZero S = (∅ : TarskiSet.{u}) := by
  apply TARSKI.th1; intro x
  rw [XBOOLE_0.empty_iff]
  refine ⟨fun hx => ?_, False.elim⟩
  have hpair := (XBOOLE_0.sdiffSet_iff _ _ x).mp hx
  have hxeq : x = zero S := (def18 hne).mp htr x (SUBSET_1.isElement_of hpair.1)
  exact hpair.2 ((TARSKI.def1 _ _).mpr hxeq)

theorem exists_nonEmpty_trivial_subset {S : OneSorted.{u}} (hS : isNonEmpty S) :
    ∃ A : TarskiSet.{u}, isSubset A S ∧ A ≠ (∅ : TarskiSet.{u}) ∧ ZFMISC_1.isTrivial A := by
  have hex : ∃ a, a ∈ S.carrier :=
    Classical.byContradiction fun hno =>
      hS (TARSKI.th1 fun x =>
        ⟨fun hx => False.elim (hno ⟨x, hx⟩), fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩)
  rcases hex with ⟨a, ha⟩
  refine ⟨TARSKI.singleton a, ?_, ?_, ?_⟩
  · intro x hx
    exact ((TARSKI.def1 a x).mp hx) ▸ ha
  · intro h
    exact (XBOOLE_0.empty_iff a).mp (h ▸ (TARSKI.def1 a a).mpr rfl)
  · intro x y hx hy
    rw [(TARSKI.def1 a x).mp hx, (TARSKI.def1 a y).mp hy]

/-- `STRUCT_0:2` (`Th2`) — for non-degenerated `F : ZeroOneStr`, `1.F ∈ NonZero F`. -/
theorem th2 {F : ZeroOneStr.{u}} (hF : ¬ isDegenerated F) :
    one F.toOneStr ∈ NonZero F.toZeroStr := by
  have hne : isNonEmpty F.toOneSorted :=
    isNonEmpty_of_not_isTrivial (not_isTrivial_of_not_isDegenerated hF)
  exact (th1 hne (one_isElement F.toOneStr)).mpr (one_not_isZero hF)

theorem card_isNatural_of_isFinite {S : OneSorted.{u}} (hS : isFinite S) :
    ORDINAL1.isNatural (card S) :=
  CARD_1.card_finite_mem_omega hS

theorem card_nonZero_of_isFinite_nonEmpty {S : OneSorted.{u}}
    (_hfin : isFinite S) (hne : isNonEmpty S) :
    card S ≠ (∅ : TarskiSet.{u}) :=
  CARD_1.card_nonempty hne

theorem exists_nonTrivial_subset {T : OneSorted.{u}} (hT : ¬ isTrivial T) :
    ∃ A : TarskiSet.{u}, isSubset A T ∧ ¬ ZFMISC_1.isTrivial A := by
  have hex : ∃ x y, x ∈ T.carrier ∧ y ∈ T.carrier ∧ x ≠ y :=
    Classical.byContradiction fun hno =>
      hT fun x y hx hy => Classical.byContradiction fun hxy => hno ⟨x, y, hx, hy, hxy⟩
  rcases hex with ⟨x, y, hx, hy, hxy⟩
  refine ⟨TARSKI.upair x y, ?_, ?_⟩
  · intro z hz
    rcases (TARSKI.def2 x y z).mp hz with rfl | rfl
    · exact hx
    · exact hy
  · intro htr
    exact hxy (htr x y ((TARSKI.def2 x y x).mpr (Or.inl rfl))
      ((TARSKI.def2 x y y).mpr (Or.inr rfl)))

/-- `STRUCT_0:3` (`Th3`) — `¬ 0.S ∈ NonZero S`. -/
theorem th3 (S : ZeroStr.{u}) : ¬ zero S ∈ NonZero S := fun h =>
  ((XBOOLE_0.sdiffSet_iff _ _ _).mp h).2 ((TARSKI.def1 _ _).mpr rfl)

/-- `STRUCT_0:4` (`Th4`) — for non-empty `S : ZeroStr`, `the carrier of S = {0.S} ∪ NonZero S`. -/
theorem th4 {S : ZeroStr.{u}} (hS : isNonEmpty S.toOneSorted) :
    S.carrier = TARSKI.singleton (zero S) ∪ NonZero S := by
  have hz : zero S ∈ S.carrier :=
    SUBSET_1.isElement_mem (fun he => hS ((isEmpty_iff_eq_empty S.carrier).mp he)) S.zeroF_elem
  apply TARSKI.th1; intro x
  rw [XBOOLE_0.def3, TARSKI.def1, NonZero, wholeSubset, XBOOLE_0.sdiffSet_iff, TARSKI.def1]
  constructor
  · intro hx
    by_cases hxz : x = zero S
    · exact Or.inl hxz
    · exact Or.inr ⟨hx, hxz⟩
  · rintro (rfl | ⟨hx, _⟩)
    · exact hz
    · exact hx

/-! ## `C-element` 1-sorted structures -/

/-- `STRUCT_0:def 19` — `X is C-element` iff `the carrier of X is C-element`. -/
def isCElement (C : TarskiSet.{u}) (X : OneSorted.{u}) : Prop :=
  CARD_1.isNElement C X.carrier

theorem exists_CElement_OneSorted {C : TarskiSet.{u}} (hC : CARD_1.isCardinal C) :
    ∃ X : OneSorted.{u}, isCElement C X :=
  ⟨⟨C⟩, CARD_1.card_of_cardinal hC⟩

theorem carrier_isCElement {C : TarskiSet.{u}} {X : OneSorted.{u}} (h : isCElement C X) :
    CARD_1.isNElement C X.carrier := h

theorem isZeroElement_of_isEmpty {S : OneSorted.{u}} (h : isEmpty S) :
    isCElement CARD_1.num0 S := by
  rw [isCElement, CARD_1.isNElement, h]
  exact CARD_1.th27

theorem isEmpty_of_isZeroElement {S : OneSorted.{u}} (h : isCElement CARD_1.num0 S) :
    isEmpty S :=
  Classical.byContradiction fun hne => CARD_1.card_nonempty hne h

theorem isOneElement_of_nonEmpty_trivial {S : OneSorted.{u}}
    (hne : isNonEmpty S) (htr : isTrivial S) :
    isCElement CARD_1.num1 S := by
  have hex : ∃ a, a ∈ S.carrier :=
    Classical.byContradiction fun hno =>
      hne (TARSKI.th1 fun x =>
        ⟨fun hx => False.elim (hno ⟨x, hx⟩), fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩)
  rcases hex with ⟨a, ha⟩
  have heq : S.carrier = TARSKI.singleton a := by
    apply TARSKI.th1; intro x
    rw [TARSKI.def1]
    exact ⟨fun hx => htr x a hx ha, fun hxa => hxa ▸ ha⟩
  rw [isCElement, CARD_1.isNElement, heq]
  exact CARD_1.th30 a

theorem nonEmpty_trivial_of_isOneElement {S : OneSorted.{u}} (h : isCElement CARD_1.num1 S) :
    isNonEmpty S ∧ isTrivial S := by
  have hcard : CARD_1.card S.carrier = CARD_1.card (TARSKI.singleton (∅ : TarskiSet.{u})) := by
    rw [h, (CARD_1.th30 (∅ : TarskiSet.{u})).symm]
  rcases (CARD_1.th29 S.carrier (∅ : TarskiSet.{u})).mp hcard with ⟨a, ha⟩
  refine ⟨?_, ?_⟩
  · intro he
    have hm : a ∈ TARSKI.singleton a := (TARSKI.def1 a a).mpr rfl
    exact (XBOOLE_0.empty_iff a).mp (he ▸ ha ▸ hm)
  · rw [isTrivial, ha]
    intro x y hx hy
    rw [(TARSKI.def1 a x).mp hx, (TARSKI.def1 a y).mp hy]

/-! ## Feasibility and `trivial'` for 2-sorted structures -/

/-- `STRUCT_0:def 20` — `S is feasible` iff `S is empty → S is void`. -/
def isFeasible (S : TwoSorted.{u}) : Prop :=
  S.carrier = (∅ : TarskiSet.{u}) → S.carrier' = (∅ : TarskiSet.{u})

theorem isFeasible_of_isNonEmpty {S : TwoSorted.{u}} (h : isNonEmpty S.toOneSorted) :
    isFeasible S :=
  fun he => False.elim (h he)

theorem isFeasible_of_isVoid {S : TwoSorted.{u}} (h : isVoid S) :
    isFeasible S :=
  fun _ => h

theorem isVoid_of_isEmpty_feasible {S : TwoSorted.{u}}
    (he : isEmpty S.toOneSorted) (hf : isFeasible S) : isVoid S :=
  hf he

theorem isNonEmpty_of_isNonVoid_feasible {S : TwoSorted.{u}}
    (hnv : isNonVoid S) (hf : isFeasible S) : isNonEmpty S.toOneSorted :=
  fun he => hnv (hf he)

/-- `STRUCT_0:def 21` — `S is trivial'` iff `the carrier' of S is trivial`. -/
def isTrivial' (S : TwoSorted.{u}) : Prop :=
  ZFMISC_1.isTrivial S.carrier'

theorem exists_nonEmpty_nonVoid_trivial_trivial'_TwoSorted :
    ∃ S : TwoSorted.{u}, isNonEmpty S.toOneSorted ∧ isNonVoid S ∧
      isTrivial S.toOneSorted ∧ isTrivial' S := by
  have hm : (CARD_1.num0 : TarskiSet.{u}) ∈ (CARD_1.num1 : TarskiSet.{u}) :=
    ORDINAL1.th6 CARD_1.num0
  have h1ne : (CARD_1.num1 : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := fun h =>
    (XBOOLE_0.empty_iff _).mp (h ▸ hm)
  have h1tr : ZFMISC_1.isTrivial (CARD_1.num1 : TarskiSet.{u}) := by
    rw [num1_eq_singleton_zero]
    intro x y hx hy
    rw [(TARSKI.def1 _ _).mp hx, (TARSKI.def1 _ _).mp hy]
  exact ⟨⟨⟨CARD_1.num1⟩, CARD_1.num1⟩, h1ne, h1ne, h1tr, h1tr⟩

theorem carrier'_isTrivial_of_isTrivial' {S : TwoSorted.{u}} (h : isTrivial' S) :
    ZFMISC_1.isTrivial S.carrier' := h

theorem exists_nonTrivial'_TwoSorted : ∃ S : TwoSorted.{u}, ¬ isTrivial' S :=
  ⟨⟨⟨CARD_1.num1⟩, TARSKI.upair CARD_1.num0 CARD_1.num1⟩, fun htr =>
    num0_ne_num1 (htr _ _ ((TARSKI.def2 _ _ _).mpr (Or.inl rfl))
      ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)))⟩

theorem carrier'_not_isTrivial_of_not_isTrivial' {S : TwoSorted.{u}} (h : ¬ isTrivial' S) :
    ¬ ZFMISC_1.isTrivial S.carrier' := h

theorem isTrivial'_of_isVoid {S : TwoSorted.{u}} (h : isVoid S) : isTrivial' S := by
  intro x y hx _
  exact False.elim ((XBOOLE_0.empty_iff x).mp (h ▸ hx))

end STRUCT_0
