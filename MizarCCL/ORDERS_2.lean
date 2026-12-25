/-
Copyright (c) 1990-2012 Association of Mizar Users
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
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.RELAT_2
public import MizarCCL.RELSET_1
public import MizarCCL.PARTFUN1
public import MizarCCL.WELLORD1
public import MizarCCL.ORDERS_1
public import MizarCCL.AXIOMS
public import MizarCCL.STRUCT_0

/-!
# ORDERS_2 — Kuratowski - Zorn Lemma

1–1 translation of Mizar's `ORDERS_2` (`vendor/mml/orders_2.miz`,
*Kuratowski - Zorn Lemma*, by Wojciech A. Trybulec and Grzegorz Bancerek).

Covers:
- `RelStr` extending `STRUCT_0.OneSorted` with `InternalRel : Relation of carrier`
- `total`, `reflexive`, `transitive`, `antisymmetric` (`Def1`–`Def4`), `Poset`
- Order predicates `a1 <= a2` (`Def5`), `a1 < a2` (`Def6`), `Th1`–`Th7`
- `strongly_connected` (`Def7`), `Chain of A`, `Th8`–`Th13`
- `UpperCone(S)` (`Def8`), `LowerCone(S)` (`Def9`), `Th14`–`Th23`
- `InitSegm(S, a)` (`Def10`), `Initial_Segm of S` (`Def11`), `Th24`–`Th35`
- `Chain of f` (`Def12`), `Chains f` (`Def13`), `Th36`–`Th45`
- Linear order restrictions, minimal/maximal/superior/inferior (`Th46`–`Th54`)
- Kuratowski–Zorn Lemma for maximal and minimal elements (`Th55`–`Th56`).
-/

@[expose] public section

namespace ORDERS_2

/-! ## `RelStr` and order attributes (`Def1`–`Def6`, `Th1`–`Th7`) -/

/-- Mizar `struct (1-sorted) RelStr (# carrier -> set, InternalRel -> Relation of the carrier #)`. -/
structure RelStr.{u} extends STRUCT_0.OneSorted.{u} where
  InternalRel : TarskiSet.{u}
  internalRel_rel : RELSET_1.isRelationOf InternalRel carrier carrier

/-- `ORDERS_2:def 1` — `A is total`. -/
def isTotal (A : RelStr.{u}) : Prop :=
  PARTFUN1.isTotal A.InternalRel A.carrier

/-- `ORDERS_2:def 2` — `A is reflexive`. -/
def isReflexive (A : RelStr.{u}) : Prop :=
  RELAT_2.isReflexiveIn A.InternalRel A.carrier

/-- `ORDERS_2:def 3` — `A is transitive`. -/
def isTransitive (A : RelStr.{u}) : Prop :=
  RELAT_2.isTransitiveIn A.InternalRel A.carrier

/-- `ORDERS_2:def 4` — `A is antisymmetric`. -/
def isAntisymmetric (A : RelStr.{u}) : Prop :=
  RELAT_2.isAntisymmetricIn A.InternalRel A.carrier

/-- Mode `Poset` — `reflexive transitive antisymmetric RelStr`. -/
def isPoset (A : RelStr.{u}) : Prop :=
  isReflexive A ∧ isTransitive A ∧ isAntisymmetric A

/-- `ORDERS_2:def 5` — `a1 <= a2` iff `[a1, a2] ∈ the InternalRel of A`. -/
def le (A : RelStr.{u}) (a1 a2 : TarskiSet.{u}) : Prop :=
  TARSKI.pair a1 a2 ∈ A.InternalRel

/-- `ORDERS_2:def 6` — `a1 < a2` iff `a1 <= a2 ∧ a1 ≠ a2`. -/
def lt (A : RelStr.{u}) (a1 a2 : TarskiSet.{u}) : Prop :=
  le A a1 a2 ∧ a1 ≠ a2

theorem lt_irrefl (A : RelStr.{u}) (a : TarskiSet.{u}) : ¬ lt A a a :=
  fun h => h.2 rfl

private theorem isElement_mem_of_nonEmpty {A : STRUCT_0.OneSorted.{u}}
    (hA : STRUCT_0.isNonEmpty A) {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x A) :
    x ∈ A.carrier :=
  SUBSET_1.isElement_mem (fun he => hA (TARSKI.th1 fun z =>
    ⟨fun hz => False.elim (he ⟨z, hz⟩), fun hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩)) hx

private theorem le_mem_left {A : RelStr.{u}} {a1 a2 : TarskiSet.{u}} (h : le A a1 a2) :
    a1 ∈ A.carrier :=
  ((ZFMISC_1.th87 (x := a1) (y := a2) (X := A.carrier) (Y := A.carrier)).mp (A.internalRel_rel _ h)).1

private theorem le_mem_right {A : RelStr.{u}} {a1 a2 : TarskiSet.{u}} (h : le A a1 a2) :
    a2 ∈ A.carrier :=
  ((ZFMISC_1.th87 (x := a1) (y := a2) (X := A.carrier) (Y := A.carrier)).mp (A.internalRel_rel _ h)).2

private theorem wellOrders_min {A : RelStr.{u}} {T Y : TarskiSet.{u}}
    (hwo : WELLORD1.wellOrders A.InternalRel T) (hY : Y ⊆ T) (hYne : Y ≠ (∅ : TarskiSet.{u})) :
    ∃ m, m ∈ Y ∧ ∀ z, z ∈ Y → le A m z := by
  rcases hwo.2.2.2.2 Y hY hYne with ⟨m, hmY, hmiss⟩
  refine ⟨m, hmY, fun z hzY => ?_⟩
  by_cases hzm : z = m
  · exact hzm ▸ hwo.1 m (hY m hmY)
  · rcases hwo.2.2.2.1 z m (hY z hzY) (hY m hmY) hzm with hle | hge
    · have hzseg : z ∈ WELLORD1.seg A.InternalRel m :=
        (WELLORD1.th1 A.InternalRel m z).mpr ⟨hzm, hle⟩
      exact False.elim ((XBOOLE_0.empty_iff z).mp (hmiss ▸ (XBOOLE_0.def4 _ _ z).mpr ⟨hzseg, hzY⟩))
    · exact hge

private theorem misses_seg_of_min {A : RelStr.{u}} {m Y : TarskiSet.{u}}
    (hanti : isAntisymmetric A) (hmin : ∀ z, z ∈ Y → le A m z) :
    XBOOLE_0.misses (WELLORD1.seg A.InternalRel m) Y := by
  apply TARSKI.th1; intro z
  rw [XBOOLE_0.def4, WELLORD1.th1, XBOOLE_0.empty_iff]
  refine ⟨fun ⟨⟨hne, hzm⟩, hzY⟩ => ?_, False.elim⟩
  have hmz : le A m z := hmin z hzY
  exact hne (hanti z m (le_mem_left hzm) (le_mem_right hzm) hzm hmz)

/-- `ORDERS_2:1` (`Th1`) — `a <= a` in a reflexive non-empty `RelStr`. -/
theorem th1 {A : RelStr.{u}} (href : isReflexive A) (hne : STRUCT_0.isNonEmpty A.toOneSorted)
    {a : TarskiSet.{u}} (ha : STRUCT_0.isElement a A.toOneSorted) :
    le A a a :=
  href a (isElement_mem_of_nonEmpty hne ha)

/-- `ORDERS_2:2` (`Th2`) — `a1 <= a2 → a2 <= a1 → a1 = a2` in an antisymmetric `RelStr`. -/
theorem th2 {A : RelStr.{u}} (hanti : isAntisymmetric A) {a1 a2 : TarskiSet.{u}}
    (h12 : le A a1 a2) (h21 : le A a2 a1) : a1 = a2 :=
  hanti a1 a2 (le_mem_left h12) (le_mem_right h12) h12 h21

/-- `ORDERS_2:3` (`Th3`) — `a1 <= a2 → a2 <= a3 → a1 <= a3` in a transitive `RelStr`. -/
theorem th3 {A : RelStr.{u}} (htr : isTransitive A) {a1 a2 a3 : TarskiSet.{u}}
    (h12 : le A a1 a2) (h23 : le A a2 a3) : le A a1 a3 :=
  htr a1 a2 a3 (le_mem_left h12) (le_mem_right h12) (le_mem_right h23) h12 h23

/-- `ORDERS_2:4` (`Th4`) — `¬ (a1 < a2 ∧ a2 < a1)`. -/
theorem th4 {A : RelStr.{u}} (hanti : isAntisymmetric A) {a1 a2 : TarskiSet.{u}} :
    ¬ (lt A a1 a2 ∧ lt A a2 a1) :=
  fun ⟨h12, h21⟩ => h12.2 (th2 hanti h12.1 h21.1)

/-- `ORDERS_2:5` (`Th5`) — `a1 < a2 → a2 < a3 → a1 < a3`. -/
theorem th5 {A : RelStr.{u}} (htr : isTransitive A) (hanti : isAntisymmetric A)
    {a1 a2 a3 : TarskiSet.{u}} (h12 : lt A a1 a2) (h23 : lt A a2 a3) : lt A a1 a3 :=
  ⟨th3 htr h12.1 h23.1, fun heq => h12.2 (th2 hanti h12.1 (heq ▸ h23.1))⟩

/-- `ORDERS_2:6` (`Th6`) — `a1 <= a2 → ¬ a2 < a1`. -/
theorem th6 {A : RelStr.{u}} (hanti : isAntisymmetric A) {a1 a2 : TarskiSet.{u}}
    (h12 : le A a1 a2) : ¬ lt A a2 a1 :=
  fun h21 => h21.2 (th2 hanti h21.1 h12)

/-- `ORDERS_2:7` (`Th7`) — `(a1 < a2 ∧ a2 <= a3) ∨ (a1 <= a2 ∧ a2 < a3) → a1 < a3`. -/
theorem th7 {A : RelStr.{u}} (htr : isTransitive A) (hanti : isAntisymmetric A)
    {a1 a2 a3 : TarskiSet.{u}}
    (h : (lt A a1 a2 ∧ le A a2 a3) ∨ (le A a1 a2 ∧ lt A a2 a3)) : lt A a1 a3 := by
  rcases h with ⟨h12, h23⟩ | ⟨h12, h23⟩
  · exact ⟨th3 htr h12.1 h23, fun heq => h12.2 (th2 hanti h12.1 (heq ▸ h23))⟩
  · exact ⟨th3 htr h12 h23.1, fun heq => h23.2 (th2 hanti h23.1 (heq ▸ h12))⟩

/-! ## Chains (`Def7`, `Th8`–`Th13`) -/

/-- `ORDERS_2:def 7` — `IT is strongly_connected` (i.e., a `Chain of A`). -/
def isStronglyConnected (A : RelStr.{u}) (S : TarskiSet.{u}) : Prop :=
  RELAT_2.isStronglyConnectedIn A.InternalRel S

/-- Mode `Chain of A` — strongly connected subset of `A`. -/
def isChain (A : RelStr.{u}) (C : TarskiSet.{u}) : Prop :=
  STRUCT_0.isSubset C A.toOneSorted ∧ isStronglyConnected A C

theorem empty_isChain (A : RelStr.{u}) : isChain A (∅ : TarskiSet.{u}) :=
  ⟨fun x hx => False.elim ((XBOOLE_0.empty_iff x).mp hx),
    fun x _ hx _ => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩

/-- `ORDERS_2:8` (`Th8`) — `{a}` is a chain in a non-empty reflexive `RelStr`. -/
theorem th8 {A : RelStr.{u}} (href : isReflexive A) (hne : STRUCT_0.isNonEmpty A.toOneSorted)
    {a : TarskiSet.{u}} (ha : STRUCT_0.isElement a A.toOneSorted) :
    isChain A (TARSKI.singleton a) := by
  have haA : a ∈ A.carrier := isElement_mem_of_nonEmpty hne ha
  refine ⟨fun x hx => ((TARSKI.def1 a x).mp hx) ▸ haA, fun x y hx hy => ?_⟩
  rw [(TARSKI.def1 a x).mp hx, (TARSKI.def1 a y).mp hy]
  exact Or.inl (href a haA)

/-- `ORDERS_2:9` (`Th9`) — `{a1, a2}` is a chain iff `a1 <= a2 ∨ a2 <= a1`. -/
theorem th9 {A : RelStr.{u}} (href : isReflexive A) (hne : STRUCT_0.isNonEmpty A.toOneSorted)
    {a1 a2 : TarskiSet.{u}} (h1 : STRUCT_0.isElement a1 A.toOneSorted)
    (h2 : STRUCT_0.isElement a2 A.toOneSorted) :
    isChain A (TARSKI.upair a1 a2) ↔ le A a1 a2 ∨ le A a2 a1 := by
  have ha1 : a1 ∈ A.carrier := isElement_mem_of_nonEmpty hne h1
  have ha2 : a2 ∈ A.carrier := isElement_mem_of_nonEmpty hne h2
  constructor
  · intro hc
    exact hc.2 a1 a2 ((TARSKI.def2 a1 a2 a1).mpr (Or.inl rfl))
      ((TARSKI.def2 a1 a2 a2).mpr (Or.inr rfl))
  · intro hor
    refine ⟨fun x hx => ?_, fun x y hx hy => ?_⟩
    · rcases (TARSKI.def2 a1 a2 x).mp hx with rfl | rfl
      · exact ha1
      · exact ha2
    · rcases (TARSKI.def2 a1 a2 x).mp hx with hx1 | hx2 <;>
        rcases (TARSKI.def2 a1 a2 y).mp hy with hy1 | hy2
      · rw [hx1, hy1]; exact Or.inl (href a1 ha1)
      · rw [hx1, hy2]; exact hor
      · rw [hx2, hy1]; exact hor.symm
      · rw [hx2, hy2]; exact Or.inl (href a2 ha2)

/-- `ORDERS_2:10` (`Th10`) — every subset of a chain is a chain. -/
theorem th10 {A : RelStr.{u}} {C S : TarskiSet.{u}} (hC : isChain A C) (hSC : S ⊆ C) :
    isChain A S :=
  ⟨fun x hx => hC.1 x (hSC x hx), fun x y hx hy => hC.2 x y (hSC x hx) (hSC y hy)⟩

/-- `ORDERS_2:11` (`Th11`) — `(∃ C chain, a1 ∈ C ∧ a2 ∈ C) ↔ a1 <= a2 ∨ a2 <= a1`. -/
theorem th11 {A : RelStr.{u}} (href : isReflexive A) (hne : STRUCT_0.isNonEmpty A.toOneSorted)
    {a1 a2 : TarskiSet.{u}} (h1 : STRUCT_0.isElement a1 A.toOneSorted)
    (h2 : STRUCT_0.isElement a2 A.toOneSorted) :
    (∃ C, isChain A C ∧ a1 ∈ C ∧ a2 ∈ C) ↔ le A a1 a2 ∨ le A a2 a1 := by
  constructor
  · rintro ⟨C, hC, h1C, h2C⟩
    exact hC.2 a1 a2 h1C h2C
  · intro hor
    exact ⟨TARSKI.upair a1 a2, (th9 href hne h1 h2).mpr hor,
      (TARSKI.def2 a1 a2 a1).mpr (Or.inl rfl), (TARSKI.def2 a1 a2 a2).mpr (Or.inr rfl)⟩

/-- `ORDERS_2:12` (`Th12`) — comparability in a reflexive antisymmetric `RelStr`. -/
theorem th12 {A : RelStr.{u}} (href : isReflexive A) (hanti : isAntisymmetric A)
    (hne : STRUCT_0.isNonEmpty A.toOneSorted)
    {a1 a2 : TarskiSet.{u}} (h1 : STRUCT_0.isElement a1 A.toOneSorted)
    (h2 : STRUCT_0.isElement a2 A.toOneSorted) :
    (∃ C, isChain A C ∧ a1 ∈ C ∧ a2 ∈ C) ↔ (lt A a1 a2 ↔ ¬ le A a2 a1) := by
  rw [th11 href hne h1 h2]
  constructor
  · rintro (h12 | h21)
    · constructor
      · intro hlt h21'; exact hlt.2 (th2 hanti hlt.1 h21')
      · intro hn21; exact ⟨h12, fun heq => hn21 (heq ▸ th1 href hne h1)⟩
    · exact ⟨fun hlt => False.elim (th6 hanti h21 hlt), fun hn21 => False.elim (hn21 h21)⟩
  · intro hiff
    by_cases h21 : le A a2 a1
    · exact Or.inr h21
    · exact Or.inl (hiff.mpr h21).1

/-- `ORDERS_2:13` (`Th13`) — if `the InternalRel of A well_orders T`, then `T` is a chain. -/
theorem th13 {A : RelStr.{u}} {T : TarskiSet.{u}} (hT : STRUCT_0.isSubset T A.toOneSorted)
    (hwo : WELLORD1.wellOrders A.InternalRel T) :
    isChain A T := by
  refine ⟨hT, fun x y hx hy => ?_⟩
  by_cases hxy : x = y
  · rw [hxy]; exact Or.inl (hwo.1 y hy)
  · exact hwo.2.2.2.1 x y hx hy hxy

/-! ## UpperCone and LowerCone (`Def8`–`Def9`, `Th14`–`Th23`) -/

/-- `ORDERS_2:def 8` — `UpperCone(S) = {a1 ∈ A | ∀ a2 ∈ S, a2 < a1}`. -/
noncomputable def UpperCone (A : RelStr.{u}) (S : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep A.carrier (fun a1 => ∀ a2, a2 ∈ S → lt A a2 a1)

/-- `ORDERS_2:def 9` — `LowerCone(S) = {a1 ∈ A | ∀ a2 ∈ S, a1 < a2}`. -/
noncomputable def LowerCone (A : RelStr.{u}) (S : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep A.carrier (fun a1 => ∀ a2, a2 ∈ S → lt A a1 a2)

theorem UpperCone_isSubset (A : RelStr.{u}) (S : TarskiSet.{u}) :
    STRUCT_0.isSubset (UpperCone A S) A.toOneSorted :=
  fun x hx => ((AXIOMS.sep_iff _ _ x).mp hx).1

theorem LowerCone_isSubset (A : RelStr.{u}) (S : TarskiSet.{u}) :
    STRUCT_0.isSubset (LowerCone A S) A.toOneSorted :=
  fun x hx => ((AXIOMS.sep_iff _ _ x).mp hx).1

/-- `ORDERS_2:14` (`Th14`) — `UpperCone(∅) = the carrier of A`. -/
theorem th14 (A : RelStr.{u}) :
    UpperCone A (STRUCT_0.emptySubset A.toOneSorted) = A.carrier := by
  apply TARSKI.th1; intro x
  rw [UpperCone, AXIOMS.sep_iff]
  exact ⟨fun h => h.1, fun hx => ⟨hx, fun a2 ha2 => False.elim ((XBOOLE_0.empty_iff a2).mp ha2)⟩⟩

/-- `ORDERS_2:15` (`Th15`) — `UpperCone([#]A) = ∅`. -/
theorem th15 (A : RelStr.{u}) :
    UpperCone A (STRUCT_0.wholeSubset A.toOneSorted) = (∅ : TarskiSet.{u}) := by
  apply TARSKI.th1; intro x
  rw [UpperCone, AXIOMS.sep_iff, XBOOLE_0.empty_iff]
  exact ⟨fun ⟨hx, hall⟩ => lt_irrefl A x (hall x hx), False.elim⟩

/-- `ORDERS_2:16` (`Th16`) — `LowerCone(∅) = the carrier of A`. -/
theorem th16 (A : RelStr.{u}) :
    LowerCone A (STRUCT_0.emptySubset A.toOneSorted) = A.carrier := by
  apply TARSKI.th1; intro x
  rw [LowerCone, AXIOMS.sep_iff]
  exact ⟨fun h => h.1, fun hx => ⟨hx, fun a2 ha2 => False.elim ((XBOOLE_0.empty_iff a2).mp ha2)⟩⟩

/-- `ORDERS_2:17` (`Th17`) — `LowerCone([#]A) = ∅`. -/
theorem th17 (A : RelStr.{u}) :
    LowerCone A (STRUCT_0.wholeSubset A.toOneSorted) = (∅ : TarskiSet.{u}) := by
  apply TARSKI.th1; intro x
  rw [LowerCone, AXIOMS.sep_iff, XBOOLE_0.empty_iff]
  exact ⟨fun ⟨hx, hall⟩ => lt_irrefl A x (hall x hx), False.elim⟩

/-- `ORDERS_2:18` (`Th18`) — `a ∈ S → a ∉ UpperCone(S)`. -/
theorem th18 {A : RelStr.{u}} {S a : TarskiSet.{u}} (ha : a ∈ S) :
    a ∉ UpperCone A S := fun hm =>
  lt_irrefl A a (((AXIOMS.sep_iff _ _ a).mp hm).2 a ha)

/-- `ORDERS_2:19` (`Th19`) — `a ∉ UpperCone({a})`. -/
theorem th19 (A : RelStr.{u}) (a : TarskiSet.{u}) :
    a ∉ UpperCone A (TARSKI.singleton a) :=
  th18 ((TARSKI.def1 a a).mpr rfl)

/-- `ORDERS_2:20` (`Th20`) — `a ∈ S → a ∉ LowerCone(S)`. -/
theorem th20 {A : RelStr.{u}} {S a : TarskiSet.{u}} (ha : a ∈ S) :
    a ∉ LowerCone A S := fun hm =>
  lt_irrefl A a (((AXIOMS.sep_iff _ _ a).mp hm).2 a ha)

/-- `ORDERS_2:21` (`Th21`) — `a ∉ LowerCone({a})`. -/
theorem th21 (A : RelStr.{u}) (a : TarskiSet.{u}) :
    a ∉ LowerCone A (TARSKI.singleton a) :=
  th20 ((TARSKI.def1 a a).mpr rfl)

/-- `ORDERS_2:22` (`Th22`) — `c < a ↔ a ∈ UpperCone({c})`. -/
theorem th22 {A : RelStr.{u}} {a c : TarskiSet.{u}} :
    lt A c a ↔ a ∈ UpperCone A (TARSKI.singleton c) := by
  rw [UpperCone, AXIOMS.sep_iff]
  constructor
  · intro hlt
    exact ⟨le_mem_right hlt.1, fun x hx => (TARSKI.def1 c x).mp hx ▸ hlt⟩
  · intro ⟨_, hall⟩
    exact hall c ((TARSKI.def1 c c).mpr rfl)

/-- `ORDERS_2:23` (`Th23`) — `a < c ↔ a ∈ LowerCone({c})`. -/
theorem th23 {A : RelStr.{u}} {a c : TarskiSet.{u}} :
    lt A a c ↔ a ∈ LowerCone A (TARSKI.singleton c) := by
  rw [LowerCone, AXIOMS.sep_iff]
  constructor
  · intro hlt
    exact ⟨le_mem_left hlt.1, fun x hx => (TARSKI.def1 c x).mp hx ▸ hlt⟩
  · intro ⟨_, hall⟩
    exact hall c ((TARSKI.def1 c c).mpr rfl)

/-! ## Initial segments (`Def10`–`Def11`, `Th24`–`Th35`) -/

/-- `ORDERS_2:def 10` — `InitSegm(S, a) = LowerCone({a}) ∩ S`. -/
noncomputable def InitSegm (A : RelStr.{u}) (S a : TarskiSet.{u}) : TarskiSet.{u} :=
  LowerCone A (TARSKI.singleton a) ∩ S

/-- `ORDERS_2:def 11` — `I is Initial_Segm of S`. -/
def isInitialSegm (A : RelStr.{u}) (I S : TarskiSet.{u}) : Prop :=
  (S ≠ (∅ : TarskiSet.{u}) → ∃ a, a ∈ S ∧ I = InitSegm A S a) ∧
  (S = (∅ : TarskiSet.{u}) → I = (∅ : TarskiSet.{u}))

/-- `ORDERS_2:24` (`Th24`) — `a ∈ InitSegm(S, b) ↔ a < b ∧ a ∈ S`. -/
theorem th24 {A : RelStr.{u}} {S a b : TarskiSet.{u}} :
    a ∈ InitSegm A S b ↔ lt A a b ∧ a ∈ S := by
  rw [InitSegm, XBOOLE_0.def4, th23]

/-- `ORDERS_2:25` (`Th25`) — `InitSegm(∅, a) = ∅`. -/
theorem th25 (A : RelStr.{u}) (a : TarskiSet.{u}) :
    InitSegm A (STRUCT_0.emptySubset A.toOneSorted) a = (∅ : TarskiSet.{u}) := by
  apply TARSKI.th1; intro x
  rw [th24, XBOOLE_0.empty_iff]
  exact ⟨fun h => (XBOOLE_0.empty_iff x).mp h.2, False.elim⟩

/-- `ORDERS_2:26` (`Th26`) — `a ∉ InitSegm(S, a)`. -/
theorem th26 (A : RelStr.{u}) (S a : TarskiSet.{u}) :
    a ∉ InitSegm A S a := fun h => lt_irrefl A a (th24.mp h).1

/-- `ORDERS_2:27` (`Th27`) — `a1 < a2 → InitSegm(S, a1) ⊆ InitSegm(S, a2)`. -/
theorem th27 {A : RelStr.{u}} (htr : isTransitive A) (hanti : isAntisymmetric A)
    {S a1 a2 : TarskiSet.{u}} (h12 : lt A a1 a2) :
    InitSegm A S a1 ⊆ InitSegm A S a2 := by
  intro x hx
  rcases th24.mp hx with ⟨hxa1, hxS⟩
  exact th24.mpr ⟨th5 htr hanti hxa1 h12, hxS⟩

/-- `ORDERS_2:28` (`Th28`) — `S ⊆ T → InitSegm(S, a) ⊆ InitSegm(T, a)`. -/
theorem th28 {A : RelStr.{u}} {S T a : TarskiSet.{u}} (hST : S ⊆ T) :
    InitSegm A S a ⊆ InitSegm A T a := by
  intro x hx
  rcases th24.mp hx with ⟨hxa, hxS⟩
  exact th24.mpr ⟨hxa, hST x hxS⟩

/-- `ORDERS_2:29` (`Th29`) — every initial segment of `S` is a subset of `S`. -/
theorem th29 {A : RelStr.{u}} {I S : TarskiSet.{u}} (hI : isInitialSegm A I S) : I ⊆ S := by
  by_cases hS : S = (∅ : TarskiSet.{u})
  · rw [hI.2 hS]; exact fun x hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)
  · rcases hI.1 hS with ⟨a, _, rfl⟩
    exact fun x hx => (th24.mp hx).2

/-- `ORDERS_2:30` (`Th30`) — `S ≠ ∅ ↔ ¬ (S is Initial_Segm of S)`. -/
theorem th30 {A : RelStr.{u}} {S : TarskiSet.{u}} :
    S ≠ (∅ : TarskiSet.{u}) ↔ ¬ isInitialSegm A S S := by
  constructor
  · intro hne hI
    rcases hI.1 hne with ⟨a, haS, heq⟩
    exact th26 A S a (heq ▸ haS)
  · intro hnot he
    exact hnot ⟨fun h => False.elim (h he), fun _ => he⟩

/-- `ORDERS_2:31` (`Th31`) — `S ≠ ∅ → S is Initial_Segm of T → ¬ (T is Initial_Segm of S)`. -/
theorem th31 {A : RelStr.{u}} (_htr : isTransitive A) (hanti : isAntisymmetric A)
    {S T : TarskiSet.{u}} (hSne : S ≠ (∅ : TarskiSet.{u}))
    (hST : isInitialSegm A S T) : ¬ isInitialSegm A T S := by
  intro hTS
  have hTne : T ≠ (∅ : TarskiSet.{u}) := fun hTe => by
    have hSe : S = (∅ : TarskiSet.{u}) := hST.2 hTe
    exact hSne hSe
  rcases hST.1 hTne with ⟨a, haT, hSeq⟩
  rcases hTS.1 hSne with ⟨b, hbS, hTeq⟩
  have hba : lt A b a := (th24.mp (hSeq ▸ hbS)).1
  have hab : lt A a b := (th24.mp (hTeq ▸ haT)).1
  exact th4 hanti ⟨hba, hab⟩

/-- `ORDERS_2:32` (`Th32`) — initial segments are downward-closed in `S`. -/
theorem th32 {A : RelStr.{u}} (htr : isTransitive A) (hanti : isAntisymmetric A)
    {S T a1 a2 : TarskiSet.{u}} (h12 : lt A a1 a2) (ha1 : a1 ∈ S) (ha2 : a2 ∈ T)
    (hTS : isInitialSegm A T S) : a1 ∈ T := by
  have hSne : S ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff a1).mp (h ▸ ha1)
  rcases hTS.1 hSne with ⟨b, _, hTeq⟩
  have h2b : lt A a2 b := (th24.mp (hTeq ▸ ha2)).1
  rw [hTeq]
  exact th24.mpr ⟨th5 htr hanti h12 h2b, ha1⟩

/-- `ORDERS_2:33` (`Th33`) — `a ∈ S → S is Initial_Segm of T → InitSegm(S, a) = InitSegm(T, a)`. -/
theorem th33 {A : RelStr.{u}} (htr : isTransitive A) (hanti : isAntisymmetric A)
    {S T a : TarskiSet.{u}} (haS : a ∈ S) (hST : isInitialSegm A S T) :
    InitSegm A S a = InitSegm A T a := by
  apply TARSKI.th1; intro x
  rw [th24, th24]
  constructor
  · intro ⟨hxa, hxS⟩; exact ⟨hxa, th29 hST x hxS⟩
  · intro ⟨hxa, hxT⟩; exact ⟨hxa, th32 htr hanti hxa hxT haS hST⟩

/-- `ORDERS_2:35` (`Th35`) — downward-closed subset of a well-ordered set `T` is `T` or an initial segment of `T`. -/
theorem th35 {A : RelStr.{u}} {S T : TarskiSet.{u}} (hST : S ⊆ T)
    (hwo : WELLORD1.wellOrders A.InternalRel T)
    (hdown : ∀ a1 a2, a2 ∈ S → a1 ∈ T → lt A a1 a2 → a1 ∈ S) :
    S = T ∨ isInitialSegm A S T := by
  by_cases heq : S = T
  · exact Or.inl heq
  · right
    have hdiffNe : XBOOLE_0.sdiffSet T S ≠ (∅ : TarskiSet.{u}) := fun he => by
      apply heq
      apply TARSKI.th1; intro x
      refine ⟨fun hx => hST x hx, fun hxT => Classical.byContradiction fun hnxS => ?_⟩
      exact (XBOOLE_0.empty_iff x).mp (he ▸ (XBOOLE_0.sdiffSet_iff T S x).mpr ⟨hxT, hnxS⟩)
    have hdiffSub : XBOOLE_0.sdiffSet T S ⊆ T :=
      fun x hx => ((XBOOLE_0.sdiffSet_iff T S x).mp hx).1
    -- By well-foundedness of InternalRel on T, T  S has a minimum element m
    rcases wellOrders_min hwo hdiffSub hdiffNe with ⟨m, hmDiff, hmMin⟩
    have hmT : m ∈ T := ((XBOOLE_0.sdiffSet_iff T S m).mp hmDiff).1
    have hmnS : m ∉ S := ((XBOOLE_0.sdiffSet_iff T S m).mp hmDiff).2
    refine ⟨fun _ => ⟨m, hmT, ?_⟩, fun hTe => False.elim ((XBOOLE_0.empty_iff m).mp (hTe ▸ hmT))⟩
    apply TARSKI.th1; intro x
    rw [th24]
    constructor
    · intro hxS
      have hxT : x ∈ T := hST x hxS
      have hxm : x ≠ m := fun h => hmnS (h ▸ hxS)
      have hconn := hwo.2.2.2.1 x m hxT hmT hxm
      rcases hconn with hle | hge
      · exact ⟨⟨hle, hxm⟩, hxT⟩
      · exact False.elim (hmnS (hdown m x hxS hmT ⟨hge, hxm.symm⟩))
    · intro ⟨hxm, hxT⟩
      exact Classical.byContradiction fun hnxS => by
        have hxDiff : x ∈ XBOOLE_0.sdiffSet T S := (XBOOLE_0.sdiffSet_iff T S x).mpr ⟨hxT, hnxS⟩
        have hmx : le A m x := hmMin x hxDiff
        exact hxm.2 (hwo.2.2.1 x m hxT hmT hxm.1 hmx)

/-- `ORDERS_2:34` (`Th34`) — stronger-hypothesis version of `Th35`. -/
theorem th34 {A : RelStr.{u}} {S T : TarskiSet.{u}} (hST : S ⊆ T)
    (hwo : WELLORD1.wellOrders A.InternalRel T)
    (hdown : ∀ a1 a2, a2 ∈ S → lt A a1 a2 → a1 ∈ S) :
    S = T ∨ isInitialSegm A S T :=
  th35 hST hwo (fun a1 a2 h2 _ hlt => hdown a1 a2 h2 hlt)

/-! ## `f`-Chains and `Chains f` (`Def12`–`Def13`, `Th36`–`Th45`) -/

/-- `ORDERS_2:def 12` — `C is Chain of f`. -/
def isFChain (A : RelStr.{u}) (f C : TarskiSet.{u}) : Prop :=
  isChain A C ∧ C ≠ (∅ : TarskiSet.{u}) ∧ WELLORD1.wellOrders A.InternalRel C ∧
  ∀ a, a ∈ C → FUNCT_1.apply f (UpperCone A (InitSegm A C a)) = a

private theorem wellOrders_singleton {A : RelStr.{u}} (href : isReflexive A)
    {a : TarskiSet.{u}} (ha : a ∈ A.carrier) :
    WELLORD1.wellOrders A.InternalRel (TARSKI.singleton a) := by
  refine ⟨fun x hx => (TARSKI.def1 a x).mp hx ▸ href a ha,
    fun x y z hx hy hz _ _ => ?_,
    fun x y hx hy _ _ => ((TARSKI.def1 a x).mp hx).trans ((TARSKI.def1 a y).mp hy).symm,
    fun x y hx hy hne => False.elim (hne (((TARSKI.def1 a x).mp hx).trans ((TARSKI.def1 a y).mp hy).symm)),
    fun Y hY hYne => ?_⟩
  · rw [(TARSKI.def1 a x).mp hx, (TARSKI.def1 a z).mp hz]; exact href a ha
  · have hex : ∃ y, y ∈ Y := Classical.byContradiction fun hno =>
      hYne (TARSKI.th1 fun z =>
        ⟨fun hz => False.elim (hno ⟨z, hz⟩), fun hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩)
    rcases hex with ⟨y, hy⟩
    refine ⟨y, hy, ?_⟩
    apply TARSKI.th1; intro z
    rw [XBOOLE_0.def4, WELLORD1.th1, XBOOLE_0.empty_iff]
    refine ⟨fun ⟨⟨hne, _⟩, hzY⟩ => hne (((TARSKI.def1 a z).mp (hY z hzY)).trans ((TARSKI.def1 a y).mp (hY y hy)).symm),
      False.elim⟩

/-- `ORDERS_2:36` (`Th36`) — `{f.(the carrier of A)}` is a `Chain of f`. -/
theorem th36 {A : RelStr.{u}} (hpos : isPoset A) (hne : STRUCT_0.isNonEmpty A.toOneSorted)
    {f : TarskiSet.{u}} (hf : ORDERS_1.isChoiceFunctionOf f (ORDERS_1.BOOL A.carrier)) :
    isFChain A f (TARSKI.singleton (FUNCT_1.apply f A.carrier)) := by
  have hACin : A.carrier ∈ ORDERS_1.BOOL A.carrier :=
    (ORDERS_1.th2.mp (TARSKI.subset_refl A.carrier)).resolve_right hne
  have haA : FUNCT_1.apply f A.carrier ∈ A.carrier := hf.2 A.carrier hACin
  refine ⟨th8 hpos.1 hne (SUBSET_1.isElement_of haA),
    fun he => (XBOOLE_0.empty_iff _).mp (he ▸ (TARSKI.def1 _ _).mpr rfl),
    wellOrders_singleton hpos.1 haA, fun a ha => ?_⟩
  have haEq : a = FUNCT_1.apply f A.carrier := (TARSKI.def1 _ a).mp ha
  rw [haEq]
  have hinit : InitSegm A (TARSKI.singleton (FUNCT_1.apply f A.carrier)) (FUNCT_1.apply f A.carrier) =
      (∅ : TarskiSet.{u}) := by
    apply TARSKI.th1; intro x
    rw [th24, TARSKI.def1, XBOOLE_0.empty_iff]
    exact ⟨fun ⟨hlt, heq⟩ => lt_irrefl A _ (heq ▸ hlt), False.elim⟩
  rw [hinit]
  change FUNCT_1.apply f (UpperCone A (STRUCT_0.emptySubset A.toOneSorted)) = FUNCT_1.apply f A.carrier
  rw [th14 A]

/-- `ORDERS_2:37` (`Th37`) — `f.(the carrier of A) ∈ fC`. -/
theorem th37 {A : RelStr.{u}} {f fC : TarskiSet.{u}} (hfC : isFChain A f fC) :
    FUNCT_1.apply f A.carrier ∈ fC := by
  rcases wellOrders_min hfC.2.2.1 (TARSKI.subset_refl fC) hfC.2.1 with ⟨m, hmC, hmMin⟩
  have hinit : InitSegm A fC m = (∅ : TarskiSet.{u}) := by
    apply TARSKI.th1; intro x
    rw [th24, XBOOLE_0.empty_iff]
    exact ⟨fun ⟨hxm, hxC⟩ => hxm.2 (hfC.2.2.1.2.2.1 x m hxC hmC hxm.1 (hmMin x hxC)), False.elim⟩
  have heq := hfC.2.2.2 m hmC
  rw [hinit] at heq
  change FUNCT_1.apply f (UpperCone A (STRUCT_0.emptySubset A.toOneSorted)) = m at heq
  rw [th14 A] at heq
  exact heq ▸ hmC

/-- `ORDERS_2:38` (`Th38`) — `f.(the carrier of A)` is the least element of every `f`-chain. -/
theorem th38 {A : RelStr.{u}} {f fC a : TarskiSet.{u}} (hfC : isFChain A f fC) (ha : a ∈ fC) :
    le A (FUNCT_1.apply f A.carrier) a := by
  rcases wellOrders_min hfC.2.2.1 (TARSKI.subset_refl fC) hfC.2.1 with ⟨m, hmC, hmMin⟩
  have hinit : InitSegm A fC m = (∅ : TarskiSet.{u}) := by
    apply TARSKI.th1; intro x
    rw [th24, XBOOLE_0.empty_iff]
    exact ⟨fun ⟨hxm, hxC⟩ => hxm.2 (hfC.2.2.1.2.2.1 x m hxC hmC hxm.1 (hmMin x hxC)), False.elim⟩
  have heq := hfC.2.2.2 m hmC
  rw [hinit] at heq
  change FUNCT_1.apply f (UpperCone A (STRUCT_0.emptySubset A.toOneSorted)) = m at heq
  rw [th14 A] at heq
  exact heq ▸ hmMin a ha

/-- `ORDERS_2:39` (`Th39`) — `InitSegm(fC, f.(the carrier of A)) = ∅`. -/
theorem th39 {A : RelStr.{u}} (hanti : isAntisymmetric A) {f fC : TarskiSet.{u}}
    (hfC : isFChain A f fC) :
    InitSegm A fC (FUNCT_1.apply f A.carrier) = (∅ : TarskiSet.{u}) := by
  apply TARSKI.th1; intro x
  rw [th24, XBOOLE_0.empty_iff]
  exact ⟨fun ⟨hlt, hxC⟩ => th6 hanti (th38 hfC hxC) hlt, False.elim⟩

/-- `ORDERS_2:40` (`Th40`) — any two `f`-chains intersect. -/
theorem th40 {A : RelStr.{u}} {f fC1 fC2 : TarskiSet.{u}}
    (h1 : isFChain A f fC1) (h2 : isFChain A f fC2) :
    ¬ XBOOLE_0.misses fC1 fC2 := fun hdisj =>
  (XBOOLE_0.empty_iff _).mp
    (hdisj ▸ (XBOOLE_0.def4 fC1 fC2 _).mpr ⟨th37 h1, th37 h2⟩)

/-- Helper: comparing two `f`-chains — one is an initial segment of the other or they are equal. -/
private theorem fChain_trichotomy {A : RelStr.{u}} (hpos : isPoset A) {f fC1 fC2 : TarskiSet.{u}}
    (h1 : isFChain A f fC1) (h2 : isFChain A f fC2) :
    fC1 = fC2 ∨ isInitialSegm A fC1 fC2 ∨ isInitialSegm A fC2 fC1 := by
  let S : TarskiSet.{u} := AXIOMS.sep fC1 (fun x => x ∈ fC2 ∧ InitSegm A fC1 x = InitSegm A fC2 x)
  have hS1 : S ⊆ fC1 := fun x hx => ((AXIOMS.sep_iff _ _ x).mp hx).1
  have hS2 : S ⊆ fC2 := fun x hx => ((AXIOMS.sep_iff _ _ x).mp hx).2.1
  have hdown1 : ∀ a1 a2, a2 ∈ S → a1 ∈ fC1 → lt A a1 a2 → a1 ∈ S := by
    intro a1 a2 ha2S ha1C1 h12
    have ha2spec := (AXIOMS.sep_iff _ _ a2).mp ha2S
    have ha1in1 : a1 ∈ InitSegm A fC1 a2 := th24.mpr ⟨h12, ha1C1⟩
    have ha1in2 : a1 ∈ InitSegm A fC2 a2 := ha2spec.2.2 ▸ ha1in1
    have ha1C2 : a1 ∈ fC2 := (th24.mp ha1in2).2
    refine (AXIOMS.sep_iff _ _ a1).mpr ⟨ha1C1, ha1C2, ?_⟩
    apply TARSKI.th1; intro z
    rw [th24, th24]
    constructor
    · intro ⟨hza1, hzC1⟩
      have hzIn1 : z ∈ InitSegm A fC1 a2 := th24.mpr ⟨th5 hpos.2.1 hpos.2.2 hza1 h12, hzC1⟩
      exact ⟨hza1, (th24.mp (ha2spec.2.2 ▸ hzIn1)).2⟩
    · intro ⟨hza1, hzC2⟩
      have hzIn2 : z ∈ InitSegm A fC2 a2 := th24.mpr ⟨th5 hpos.2.1 hpos.2.2 hza1 h12, hzC2⟩
      exact ⟨hza1, (th24.mp (ha2spec.2.2.symm ▸ hzIn2)).2⟩
  have hdown2 : ∀ a1 a2, a2 ∈ S → a1 ∈ fC2 → lt A a1 a2 → a1 ∈ S := by
    intro a1 a2 ha2S ha1C2 h12
    have ha2spec := (AXIOMS.sep_iff _ _ a2).mp ha2S
    have ha1in2 : a1 ∈ InitSegm A fC2 a2 := th24.mpr ⟨h12, ha1C2⟩
    have ha1in1 : a1 ∈ InitSegm A fC1 a2 := ha2spec.2.2.symm ▸ ha1in2
    have ha1C1 : a1 ∈ fC1 := (th24.mp ha1in1).2
    exact hdown1 a1 a2 ha2S ha1C1 h12
  rcases th35 hS1 h1.2.2.1 hdown1 with hSe1 | hSi1
  · rcases th35 hS2 h2.2.2.1 hdown2 with hSe2 | hSi2
    · exact Or.inl (hSe1.symm.trans hSe2)
    · exact Or.inr (Or.inl (hSe1 ▸ hSi2))
  · rcases th35 hS2 h2.2.2.1 hdown2 with hSe2 | hSi2
    · exact Or.inr (Or.inr (hSe2 ▸ hSi1))
    · -- Both S is InitSegm of fC1 at a and of fC2 at b; then a = f.(UpperCone S) = b ∈ S, contradiction!
      rcases hSi1.1 h1.2.1 with ⟨a, ha1, hSa⟩
      rcases hSi2.1 h2.2.1 with ⟨b, hb2, hSb⟩
      have hab : a = b := by
        rw [← h1.2.2.2 a ha1, ← h2.2.2.2 b hb2, ← hSa, ← hSb]
      have haS : a ∈ S := (AXIOMS.sep_iff _ _ a).mpr ⟨ha1, hab ▸ hb2, hSa.symm.trans (hab ▸ hSb)⟩
      exact False.elim (th26 A fC1 a (hSa ▸ haS))

/-- `ORDERS_2:41` (`Th41`) — for distinct `f`-chains, one is an initial segment of the other. -/
theorem th41 {A : RelStr.{u}} (hpos : isPoset A) {f fC1 fC2 : TarskiSet.{u}}
    (h1 : isFChain A f fC1) (h2 : isFChain A f fC2) (hne : fC1 ≠ fC2) :
    isInitialSegm A fC1 fC2 ↔ ¬ isInitialSegm A fC2 fC1 := by
  constructor
  · intro h12; exact th31 hpos.2.1 hpos.2.2 h1.2.1 h12
  · intro hnot21
    rcases fChain_trichotomy hpos h1 h2 with heq | h12 | h21
    · exact False.elim (hne heq)
    · exact h12
    · exact False.elim (hnot21 h21)

/-- `ORDERS_2:42` (`Th42`) — `fC1 ⊂ fC2 ↔ fC1 is Initial_Segm of fC2`. -/
theorem th42 {A : RelStr.{u}} (hpos : isPoset A) {f fC1 fC2 : TarskiSet.{u}}
    (h1 : isFChain A f fC1) (h2 : isFChain A f fC2) :
    (fC1 ⊆ fC2 ∧ fC1 ≠ fC2) ↔ isInitialSegm A fC1 fC2 := by
  constructor
  · rintro ⟨hsub, hne⟩
    rcases fChain_trichotomy hpos h1 h2 with heq | h12 | h21
    · exact False.elim (hne heq)
    · exact h12
    · exact False.elim (hne (XBOOLE_0.eq_iff_subset.mpr ⟨hsub, th29 h21⟩))
  · intro h12
    refine ⟨th29 h12, fun heq => ?_⟩
    rw [heq] at h12; exact (th30.mp h2.2.1) h12

/-- `ORDERS_2:def 13` — `Chains f = {C ⊆ A | C is Chain of f}`. -/
noncomputable def Chains (A : RelStr.{u}) (f : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool A.carrier) (fun C => isFChain A f C)

theorem def13 {A : RelStr.{u}} {f C : TarskiSet.{u}} :
    C ∈ Chains A f ↔ isFChain A f C := by
  rw [Chains, AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.def1 A.carrier C).mpr h.1.1, h⟩⟩

/-- `ORDERS_2:43` (`Th43`) — `⋃ (Chains f) ≠ ∅`. -/
theorem th43 {A : RelStr.{u}} (hpos : isPoset A) (hne : STRUCT_0.isNonEmpty A.toOneSorted)
    {f : TarskiSet.{u}} (hf : ORDERS_1.isChoiceFunctionOf f (ORDERS_1.BOOL A.carrier)) :
    TARSKI.union (Chains A f) ≠ (∅ : TarskiSet.{u}) := by
  have h1 : isFChain A f (TARSKI.singleton (FUNCT_1.apply f A.carrier)) := th36 hpos hne hf
  have hmem : FUNCT_1.apply f A.carrier ∈ TARSKI.union (Chains A f) :=
    (TARSKI.def4 _ _).mpr ⟨_, (TARSKI.def1 _ _).mpr rfl, def13.mpr h1⟩
  intro he
  exact (XBOOLE_0.empty_iff _).mp (he ▸ hmem)

/-- `ORDERS_2:44` (`Th44`) — every proper `f`-chain is an initial segment of `⋃ (Chains f)`. -/
theorem th44 {A : RelStr.{u}} (hpos : isPoset A) {f fC : TarskiSet.{u}}
    (hfC : isFChain A f fC) (hne : fC ≠ TARSKI.union (Chains A f)) :
    isInitialSegm A fC (TARSKI.union (Chains A f)) := by
  let U := TARSKI.union (Chains A f)
  have hsub : fC ⊆ U := fun x hx => (TARSKI.def4 _ x).mpr ⟨fC, hx, def13.mpr hfC⟩
  have hdiffNe : XBOOLE_0.sdiffSet U fC ≠ (∅ : TarskiSet.{u}) := fun he => by
    apply hne
    apply TARSKI.th1; intro x
    refine ⟨fun hx => hsub x hx, fun hxU => Classical.byContradiction fun hnx => ?_⟩
    exact (XBOOLE_0.empty_iff x).mp (he ▸ (XBOOLE_0.sdiffSet_iff U fC x).mpr ⟨hxU, hnx⟩)
  have hex : ∃ y, y ∈ XBOOLE_0.sdiffSet U fC := Classical.byContradiction fun hno =>
    hdiffNe (TARSKI.th1 fun z =>
      ⟨fun hz => False.elim (hno ⟨z, hz⟩), fun hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩)
  rcases hex with ⟨y, hyDiff⟩
  have hyU : y ∈ U := ((XBOOLE_0.sdiffSet_iff U fC y).mp hyDiff).1
  have hynC : y ∉ fC := ((XBOOLE_0.sdiffSet_iff U fC y).mp hyDiff).2
  rcases (TARSKI.def4 _ y).mp hyU with ⟨fC2, hyC2, hfC2mem⟩
  have hfC2 : isFChain A f fC2 := def13.mp hfC2mem
  have hne12 : fC ≠ fC2 := fun h => hynC (h ▸ hyC2)
  have h12 : isInitialSegm A fC fC2 := by
    rcases fChain_trichotomy hpos hfC hfC2 with heq | h12 | h21
    · exact False.elim (hne12 heq)
    · exact h12
    · exact False.elim (hynC (th29 h21 y hyC2))
  rcases h12.1 hfC2.2.1 with ⟨a, haC2, hfCeq⟩
  have haU : a ∈ U := (TARSKI.def4 _ a).mpr ⟨fC2, haC2, hfC2mem⟩
  refine ⟨fun _ => ⟨a, haU, ?_⟩, fun hUe => False.elim ((XBOOLE_0.empty_iff a).mp (hUe ▸ haU))⟩
  apply TARSKI.th1; intro x
  rw [hfCeq, th24, th24]
  constructor
  · intro ⟨hxa, hxC2⟩
    exact ⟨hxa, (TARSKI.def4 _ x).mpr ⟨fC2, hxC2, hfC2mem⟩⟩
  · intro ⟨hxa, hxU⟩
    rcases (TARSKI.def4 _ x).mp hxU with ⟨fC3, hxC3, hfC3mem⟩
    have hfC3 : isFChain A f fC3 := def13.mp hfC3mem
    rcases fChain_trichotomy hpos hfC2 hfC3 with heq | h23 | h32
    · exact ⟨hxa, heq ▸ hxC3⟩
    · exact ⟨hxa, th32 hpos.2.1 hpos.2.2 hxa hxC3 haC2 h23⟩
    · exact ⟨hxa, th29 h32 x hxC3⟩

/-- `ORDERS_2:45` (`Th45`) — `⋃ (Chains f)` is itself a `Chain of f`. -/
theorem th45 {A : RelStr.{u}} (hpos : isPoset A) (hne : STRUCT_0.isNonEmpty A.toOneSorted)
    {f : TarskiSet.{u}} (hf : ORDERS_1.isChoiceFunctionOf f (ORDERS_1.BOOL A.carrier)) :
    isFChain A f (TARSKI.union (Chains A f)) := by
  let U := TARSKI.union (Chains A f)
  have hUne : U ≠ (∅ : TarskiSet.{u}) := th43 hpos hne hf
  have hUsub : STRUCT_0.isSubset U A.toOneSorted := by
    intro x hx
    rcases (TARSKI.def4 _ x).mp hx with ⟨C, hxC, hCmem⟩
    exact (def13.mp hCmem).1.1 x hxC
  have hUsc : isStronglyConnected A U := by
    intro x y hx hy
    rcases (TARSKI.def4 _ x).mp hx with ⟨C1, hx1, hC1m⟩
    rcases (TARSKI.def4 _ y).mp hy with ⟨C2, hy2, hC2m⟩
    have h1 := def13.mp hC1m
    have h2 := def13.mp hC2m
    rcases fChain_trichotomy hpos h1 h2 with heq | h12 | h21
    · exact h1.1.2 x y hx1 (heq ▸ hy2)
    · exact h2.1.2 x y (th29 h12 x hx1) hy2
    · exact h1.1.2 x y hx1 (th29 h21 y hy2)
  have hUwo : WELLORD1.wellOrders A.InternalRel U := by
    refine ⟨fun x hx => hpos.1 x (hUsub x hx),
      fun x y z hx hy hz h1 h2 => hpos.2.1 x y z (hUsub x hx) (hUsub y hy) (hUsub z hz) h1 h2,
      fun x y hx hy h1 h2 => hpos.2.2 x y (hUsub x hx) (hUsub y hy) h1 h2,
      fun x y hx hy _ => hUsc x y hx hy,
      fun Y hY hYne => ?_⟩
    have hex : ∃ y, y ∈ Y := Classical.byContradiction fun hno =>
      hYne (TARSKI.th1 fun z =>
        ⟨fun hz => False.elim (hno ⟨z, hz⟩), fun hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩)
    rcases hex with ⟨y, hyY⟩
    rcases (TARSKI.def4 _ y).mp (hY y hyY) with ⟨C, hyC, hCm⟩
    have hC := def13.mp hCm
    have hYCne : Y ∩ C ≠ (∅ : TarskiSet.{u}) := fun he =>
      (XBOOLE_0.empty_iff y).mp (he ▸ (XBOOLE_0.def4 Y C y).mpr ⟨hyY, hyC⟩)
    have hYCsub : Y ∩ C ⊆ C := fun z hz => ((XBOOLE_0.def4 Y C z).mp hz).2
    rcases wellOrders_min hC.2.2.1 hYCsub hYCne with ⟨m, hmYC, hmMin⟩
    have hmY : m ∈ Y := ((XBOOLE_0.def4 Y C m).mp hmYC).1
    have hmC : m ∈ C := ((XBOOLE_0.def4 Y C m).mp hmYC).2
    refine ⟨m, hmY, misses_seg_of_min hpos.2.2 fun z hzY => ?_⟩
    by_cases hzC : z ∈ C
    · exact hmMin z ((XBOOLE_0.def4 Y C z).mpr ⟨hzY, hzC⟩)
    · have hCneU : C ≠ U := fun heq => hzC (heq ▸ hY z hzY)
      have hCU : isInitialSegm A C U := th44 hpos hC hCneU
      rcases hUsc m z (hY m hmY) (hY z hzY) with hmz | hzm
      · exact hmz
      · by_cases heq : z = m
        · exact heq ▸ hpos.1 m (hUsub m (hY m hmY))
        · exact False.elim (hzC (th32 hpos.2.1 hpos.2.2 ⟨hzm, heq⟩ (hY z hzY) hmC hCU))
  refine ⟨⟨hUsub, hUsc⟩, hUne, hUwo, fun a haU => ?_⟩
  rcases (TARSKI.def4 _ a).mp haU with ⟨C, haC, hCm⟩
  have hC := def13.mp hCm
  by_cases hCU : C = U
  · change FUNCT_1.apply f (UpperCone A (InitSegm A U a)) = a
    rw [← hCU]; exact hC.2.2.2 a haC
  · have hInit : InitSegm A C a = InitSegm A U a :=
      th33 hpos.2.1 hpos.2.2 haC (th44 hpos hC hCU)
    rw [← hInit]; exact hC.2.2.2 a haC

/-! ## Restrictions, linear orders, extrema, and Kuratowski–Zorn (`Th46`–`Th56`) -/

/-- `ORDERS_2:46` (`Th46`) — `field((the InternalRel of A) |_2 S) = S` for reflexive `A`. -/
theorem th46 {A : RelStr.{u}} (href : isReflexive A) {S : TarskiSet.{u}}
    (hS : STRUCT_0.isSubset S A.toOneSorted) :
    RELAT_1.field (WELLORD1.restrict2 A.InternalRel S) = S := by
  apply TARSKI.th1; intro x
  rw [RELAT_1.field, XBOOLE_0.def3, RELAT_1.dom_iff, RELAT_1.rng_iff]
  constructor
  · rintro (⟨y, hxy⟩ | ⟨y, hyx⟩)
    · have hp := ((XBOOLE_0.def4 _ _ _).mp hxy).2
      exact ((ZFMISC_1.th87 (x := x) (y := y) (X := S) (Y := S)).mp hp).1
    · have hp := ((XBOOLE_0.def4 _ _ _).mp hyx).2
      exact ((ZFMISC_1.th87 (x := y) (y := x) (X := S) (Y := S)).mp hp).2
  · intro hxS
    left
    refine ⟨x, (XBOOLE_0.def4 _ _ _).mpr ⟨href x (hS x hxS), ZFMISC_1.th87.mpr ⟨hxS, hxS⟩⟩⟩

/-- `ORDERS_2:47` (`Th47`) — `(the InternalRel of A) |_2 S is being_linear-order → S is Chain of A`. -/
theorem th47 {A : RelStr.{u}} (href : isReflexive A) {S : TarskiSet.{u}}
    (hS : STRUCT_0.isSubset S A.toOneSorted)
    (hlin : ORDERS_1.isLinearOrder (WELLORD1.restrict2 A.InternalRel S)) :
    isChain A S := by
  have hf : RELAT_1.field (WELLORD1.restrict2 A.InternalRel S) = S := th46 href hS
  refine ⟨hS, fun x y hx hy => ?_⟩
  by_cases hxy : x = y
  · rw [hxy]; exact Or.inl (href y (hS y hy))
  · rcases hlin.2.2.2 x y (hf.symm ▸ hx) (hf.symm ▸ hy) hxy with h1 | h2
    · exact Or.inl ((XBOOLE_0.def4 _ _ _).mp h1).1
    · exact Or.inr ((XBOOLE_0.def4 _ _ _).mp h2).1

/-- `ORDERS_2:48` (`Th48`) — `(the InternalRel of A) |_2 C is being_linear-order` for any chain `C`. -/
theorem th48 {A : RelStr.{u}} (hpos : isPoset A) {C : TarskiSet.{u}} (hC : isChain A C) :
    ORDERS_1.isLinearOrder (WELLORD1.restrict2 A.InternalRel C) := by
  have hf : RELAT_1.field (WELLORD1.restrict2 A.InternalRel C) = C := th46 hpos.1 hC.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hf] at hx
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨hpos.1 x (hC.1 x hx), ZFMISC_1.th87.mpr ⟨hx, hx⟩⟩
  · intro x y z hx hy hz h12 h23
    rw [hf] at hx hy hz
    exact (XBOOLE_0.def4 _ _ _).mpr
      ⟨hpos.2.1 x y z (hC.1 x hx) (hC.1 y hy) (hC.1 z hz)
          ((XBOOLE_0.def4 _ _ _).mp h12).1 ((XBOOLE_0.def4 _ _ _).mp h23).1,
        ZFMISC_1.th87.mpr ⟨hx, hz⟩⟩
  · intro x y hx hy h12 h21
    rw [hf] at hx hy
    exact hpos.2.2 x y (hC.1 x hx) (hC.1 y hy)
      ((XBOOLE_0.def4 _ _ _).mp h12).1 ((XBOOLE_0.def4 _ _ _).mp h21).1
  · intro x y hx hy _
    rw [hf] at hx hy
    rcases hC.2 x y hx hy with h1 | h2
    · exact Or.inl ((XBOOLE_0.def4 _ _ _).mpr ⟨h1, ZFMISC_1.th87.mpr ⟨hx, hy⟩⟩)
    · exact Or.inr ((XBOOLE_0.def4 _ _ _).mpr ⟨h2, ZFMISC_1.th87.mpr ⟨hy, hx⟩⟩)

/-- `ORDERS_2:49` (`Th49`) — `the InternalRel of A linearly_orders S → S is Chain of A`. -/
theorem th49 {A : RelStr.{u}} {S : TarskiSet.{u}} (hS : STRUCT_0.isSubset S A.toOneSorted)
    (hlo : ORDERS_1.linearlyOrders A.InternalRel S) : isChain A S := by
  refine ⟨hS, fun x y hx hy => ?_⟩
  by_cases hxy : x = y
  · rw [hxy]; exact Or.inl (hlo.1 y hy)
  · exact hlo.2.2.2 x y hx hy hxy

/-- `ORDERS_2:50` (`Th50`) — `the InternalRel of A linearly_orders C` for any chain `C`. -/
theorem th50 {A : RelStr.{u}} (hpos : isPoset A) {C : TarskiSet.{u}} (hC : isChain A C) :
    ORDERS_1.linearlyOrders A.InternalRel C :=
  ⟨fun x hx => hpos.1 x (hC.1 x hx),
    fun x y z hx hy hz h1 h2 => hpos.2.1 x y z (hC.1 x hx) (hC.1 y hy) (hC.1 z hz) h1 h2,
    fun x y hx hy h1 h2 => hpos.2.2 x y (hC.1 x hx) (hC.1 y hy) h1 h2,
    fun x y hx hy _ => hC.2 x y hx hy⟩

private theorem field_InternalRel {A : RelStr.{u}} (href : isReflexive A) :
    RELAT_1.field A.InternalRel = A.carrier := by
  apply TARSKI.th1; intro x
  rw [RELAT_1.field, XBOOLE_0.def3, RELAT_1.dom_iff, RELAT_1.rng_iff]
  constructor
  · rintro (⟨y, hxy⟩ | ⟨y, hyx⟩)
    · exact le_mem_left hxy
    · exact le_mem_right hyx
  · intro hx; exact Or.inl ⟨x, href x hx⟩

/-- `ORDERS_2:51` (`Th51`) — `a is_minimal_in (the InternalRel of A) ↔ ∀ b ∈ A, ¬ b < a`. -/
theorem th51 {A : RelStr.{u}} (href : isReflexive A) (hne : STRUCT_0.isNonEmpty A.toOneSorted)
    {a : TarskiSet.{u}} (ha : STRUCT_0.isElement a A.toOneSorted) :
    ORDERS_1.isMinimalIn a A.InternalRel ↔ ∀ b, STRUCT_0.isElement b A.toOneSorted → ¬ lt A b a := by
  have haA : a ∈ A.carrier := isElement_mem_of_nonEmpty hne ha
  rw [ORDERS_1.isMinimalIn, field_InternalRel href]
  constructor
  · intro ⟨_, hmin⟩ b hb hlt
    exact hmin ⟨b, isElement_mem_of_nonEmpty hne hb, hlt.2, hlt.1⟩
  · intro hall
    exact ⟨haA, fun ⟨b, hb, hba, hle⟩ => hall b (SUBSET_1.isElement_of hb) ⟨hle, hba⟩⟩

/-- `ORDERS_2:52` (`Th52`) — `a is_maximal_in (the InternalRel of A) ↔ ∀ b ∈ A, ¬ a < b`. -/
theorem th52 {A : RelStr.{u}} (href : isReflexive A) (hne : STRUCT_0.isNonEmpty A.toOneSorted)
    {a : TarskiSet.{u}} (ha : STRUCT_0.isElement a A.toOneSorted) :
    ORDERS_1.isMaximalIn a A.InternalRel ↔ ∀ b, STRUCT_0.isElement b A.toOneSorted → ¬ lt A a b := by
  have haA : a ∈ A.carrier := isElement_mem_of_nonEmpty hne ha
  rw [ORDERS_1.isMaximalIn, field_InternalRel href]
  constructor
  · intro ⟨_, hmax⟩ b hb hlt
    exact hmax ⟨b, isElement_mem_of_nonEmpty hne hb, hlt.2.symm, hlt.1⟩
  · intro hall
    exact ⟨haA, fun ⟨b, hb, hba, hle⟩ => hall b (SUBSET_1.isElement_of hb) ⟨hle, hba.symm⟩⟩

/-- `ORDERS_2:53` (`Th53`) — `a is_superior_of (the InternalRel of A) ↔ ∀ b ∈ A, a ≠ b → b < a`. -/
theorem th53 {A : RelStr.{u}} (href : isReflexive A) (hne : STRUCT_0.isNonEmpty A.toOneSorted)
    {a : TarskiSet.{u}} (ha : STRUCT_0.isElement a A.toOneSorted) :
    ORDERS_1.isSuperiorOf a A.InternalRel ↔
      ∀ b, STRUCT_0.isElement b A.toOneSorted → a ≠ b → lt A b a := by
  have haA : a ∈ A.carrier := isElement_mem_of_nonEmpty hne ha
  rw [ORDERS_1.isSuperiorOf, field_InternalRel href]
  constructor
  · intro ⟨_, hsup⟩ b hb hab
    exact ⟨hsup b (isElement_mem_of_nonEmpty hne hb) hab.symm, hab.symm⟩
  · intro hall
    exact ⟨haA, fun b hb hba => (hall b (SUBSET_1.isElement_of hb) hba.symm).1⟩

/-- `ORDERS_2:54` (`Th54`) — `a is_inferior_of (the InternalRel of A) ↔ ∀ b ∈ A, a ≠ b → a < b`. -/
theorem th54 {A : RelStr.{u}} (href : isReflexive A) (hne : STRUCT_0.isNonEmpty A.toOneSorted)
    {a : TarskiSet.{u}} (ha : STRUCT_0.isElement a A.toOneSorted) :
    ORDERS_1.isInferiorOf a A.InternalRel ↔
      ∀ b, STRUCT_0.isElement b A.toOneSorted → a ≠ b → lt A a b := by
  have haA : a ∈ A.carrier := isElement_mem_of_nonEmpty hne ha
  rw [ORDERS_1.isInferiorOf, field_InternalRel href]
  constructor
  · intro ⟨_, hinf⟩ b hb hab
    exact ⟨hinf b (isElement_mem_of_nonEmpty hne hb) hab.symm, hab⟩
  · intro hall
    exact ⟨haA, fun b hb hba => (hall b (SUBSET_1.isElement_of hb) hba.symm).1⟩

/-- `ORDERS_2:55` (`Th55`) — **Kuratowski–Zorn Lemma (maximal element)** for non-empty posets. -/
theorem th55 {A : RelStr.{u}} (hpos : isPoset A) (hne : STRUCT_0.isNonEmpty A.toOneSorted)
    (hzorn : ∀ C, isChain A C → ∃ a, STRUCT_0.isElement a A.toOneSorted ∧ ∀ b, b ∈ C → le A b a) :
    ∃ a, STRUCT_0.isElement a A.toOneSorted ∧ ∀ b, STRUCT_0.isElement b A.toOneSorted → ¬ lt A a b := by
  have hBoolNoEmpty : ¬ ((∅ : TarskiSet.{u}) ∈ ORDERS_1.BOOL A.carrier) := ORDERS_1.th1 A.carrier
  have hBoolNe : ORDERS_1.BOOL A.carrier ≠ (∅ : TarskiSet.{u}) := fun h =>
    (XBOOLE_0.empty_iff A.carrier).mp
      (h ▸ (ORDERS_1.th2.mp (TARSKI.subset_refl A.carrier)).resolve_right hne)
  rcases ORDERS_1.choiceFunction_exists hBoolNe hBoolNoEmpty with ⟨f, hf⟩
  let M := TARSKI.union (Chains A f)
  have hM : isFChain A f M := th45 hpos hne hf
  -- If UpperCone M ≠ ∅, then M ∪ {f.(UpperCone M)} is an f-chain strictly containing M, contradiction!
  have hUCempty : UpperCone A M = (∅ : TarskiSet.{u}) := by
    exact Classical.byContradiction fun hUCne => by
      have hUCin : UpperCone A M ∈ ORDERS_1.BOOL A.carrier :=
        (ORDERS_1.th2.mp (UpperCone_isSubset A M)).resolve_right hUCne
      let m := FUNCT_1.apply f (UpperCone A M)
      have hmUC : m ∈ UpperCone A M := hf.2 (UpperCone A M) hUCin
      have hmA : m ∈ A.carrier := UpperCone_isSubset A M m hmUC
      have hmlt : ∀ x, x ∈ M → lt A x m := ((AXIOMS.sep_iff _ _ m).mp hmUC).2
      have hmnM : m ∉ M := th18_contra hmlt
      let M' := M ∪ TARSKI.singleton m
      have hM'sub : STRUCT_0.isSubset M' A.toOneSorted := by
        intro x hx
        rcases (XBOOLE_0.def3 _ _ x).mp hx with hxM | hxm
        · exact hM.1.1 x hxM
        · exact (TARSKI.def1 m x).mp hxm ▸ hmA
      have hM'sc : isStronglyConnected A M' := by
        intro x y hx hy
        rcases (XBOOLE_0.def3 _ _ x).mp hx with hxM | hxm <;>
          rcases (XBOOLE_0.def3 _ _ y).mp hy with hyM | hym
        · exact hM.1.2 x y hxM hyM
        · rw [(TARSKI.def1 m y).mp hym]; exact Or.inl (hmlt x hxM).1
        · rw [(TARSKI.def1 m x).mp hxm]; exact Or.inr (hmlt y hyM).1
        · rw [(TARSKI.def1 m x).mp hxm, (TARSKI.def1 m y).mp hym]; exact Or.inl (hpos.1 m hmA)
      have hM'wo : WELLORD1.wellOrders A.InternalRel M' := by
        refine ⟨fun x hx => hpos.1 x (hM'sub x hx),
          fun x y z hx hy hz h1 h2 => hpos.2.1 x y z (hM'sub x hx) (hM'sub y hy) (hM'sub z hz) h1 h2,
          fun x y hx hy h1 h2 => hpos.2.2 x y (hM'sub x hx) (hM'sub y hy) h1 h2,
          fun x y hx hy _ => hM'sc x y hx hy,
          fun Y hY hYne => ?_⟩
        by_cases hYM : Y ∩ M ≠ (∅ : TarskiSet.{u})
        · rcases wellOrders_min hM.2.2.1 (fun z hz => ((XBOOLE_0.def4 Y M z).mp hz).2) hYM with ⟨w, hwYM, hwMin⟩
          have hwY : w ∈ Y := ((XBOOLE_0.def4 Y M w).mp hwYM).1
          have hwM : w ∈ M := ((XBOOLE_0.def4 Y M w).mp hwYM).2
          refine ⟨w, hwY, misses_seg_of_min hpos.2.2 fun z hzY => ?_⟩
          rcases (XBOOLE_0.def3 _ _ z).mp (hY z hzY) with hzM | hzm
          · exact hwMin z ((XBOOLE_0.def4 Y M z).mpr ⟨hzY, hzM⟩)
          · rw [(TARSKI.def1 m z).mp hzm]; exact (hmlt w hwM).1
        · have hYM0 : Y ∩ M = (∅ : TarskiSet.{u}) := Classical.not_not.mp hYM
          have hmY : m ∈ Y := by
            have hex : ∃ y, y ∈ Y := Classical.byContradiction fun hno =>
              hYne (TARSKI.th1 fun z =>
                ⟨fun hz => False.elim (hno ⟨z, hz⟩), fun hz => False.elim ((XBOOLE_0.empty_iff z).mp hz)⟩)
            rcases hex with ⟨y, hyY⟩
            rcases (XBOOLE_0.def3 _ _ y).mp (hY y hyY) with hyM | hym
            · exact False.elim ((XBOOLE_0.empty_iff y).mp (hYM0 ▸ (XBOOLE_0.def4 Y M y).mpr ⟨hyY, hyM⟩))
            · exact (TARSKI.def1 m y).mp hym ▸ hyY
          refine ⟨m, hmY, misses_seg_of_min hpos.2.2 fun z hzY => ?_⟩
          rcases (XBOOLE_0.def3 _ _ z).mp (hY z hzY) with hzM | hzm
          · exact False.elim ((XBOOLE_0.empty_iff z).mp (hYM0 ▸ (XBOOLE_0.def4 Y M z).mpr ⟨hzY, hzM⟩))
          · rw [(TARSKI.def1 m z).mp hzm]; exact hpos.1 m hmA
      have hM'fC : isFChain A f M' := by
        refine ⟨⟨hM'sub, hM'sc⟩, fun he => (XBOOLE_0.empty_iff m).mp
            (he ▸ (XBOOLE_0.def3 _ _ m).mpr (Or.inr ((TARSKI.def1 m m).mpr rfl))), hM'wo, fun a haM' => ?_⟩
        rcases (XBOOLE_0.def3 _ _ a).mp haM' with haM | ham
        · have hinit : InitSegm A M' a = InitSegm A M a := by
            apply TARSKI.th1; intro x
            rw [th24, th24]
            constructor
            · intro ⟨hxa, hxM'⟩
              rcases (XBOOLE_0.def3 _ _ x).mp hxM' with hxM | hxm
              · exact ⟨hxa, hxM⟩
              · exact False.elim (th4 hpos.2.2 ⟨hmlt a haM, (TARSKI.def1 m x).mp hxm ▸ hxa⟩)
            · intro ⟨hxa, hxM⟩
              exact ⟨hxa, (XBOOLE_0.def3 _ _ x).mpr (Or.inl hxM)⟩
          rw [hinit]; exact hM.2.2.2 a haM
        · rw [(TARSKI.def1 m a).mp ham]
          have hinit : InitSegm A M' m = M := by
            apply TARSKI.th1; intro x
            rw [th24]
            constructor
            · intro ⟨hxm, hxM'⟩
              rcases (XBOOLE_0.def3 _ _ x).mp hxM' with hxM | hxmeq
              · exact hxM
              · exact False.elim (hxm.2 ((TARSKI.def1 m x).mp hxmeq))
            · intro hxM
              exact ⟨hmlt x hxM, (XBOOLE_0.def3 _ _ x).mpr (Or.inl hxM)⟩
          rw [hinit]
      have hmInM : m ∈ M :=
        (TARSKI.def4 _ m).mpr ⟨M', (XBOOLE_0.def3 _ _ m).mpr (Or.inr ((TARSKI.def1 m m).mpr rfl)), def13.mpr hM'fC⟩
      exact hmnM hmInM
  -- Now apply hzorn to M to get an upper bound a of M; then a is maximal!
  rcases hzorn M hM.1 with ⟨a, ha, haUb⟩
  refine ⟨a, ha, fun b hb hab => ?_⟩
  have hbUC : b ∈ UpperCone A M := (AXIOMS.sep_iff _ _ b).mpr
    ⟨isElement_mem_of_nonEmpty hne hb, fun x hxM => th7 hpos.2.1 hpos.2.2 (Or.inr ⟨haUb x hxM, hab⟩)⟩
  exact (XBOOLE_0.empty_iff b).mp (hUCempty ▸ hbUC)
where
  th18_contra {M m : TarskiSet.{u}} (h : ∀ x, x ∈ M → lt A x m) : m ∉ M :=
    fun hm => lt_irrefl A m (h m hm)

/-- `ORDERS_2:56` (`Th56`) — **Kuratowski–Zorn Lemma (minimal element)** for non-empty posets. -/
theorem th56 {A : RelStr.{u}} (hpos : isPoset A) (hne : STRUCT_0.isNonEmpty A.toOneSorted)
    (hzorn : ∀ C, isChain A C → ∃ a, STRUCT_0.isElement a A.toOneSorted ∧ ∀ b, b ∈ C → le A a b) :
    ∃ a, STRUCT_0.isElement a A.toOneSorted ∧ ∀ b, STRUCT_0.isElement b A.toOneSorted → ¬ lt A b a := by
  let Aop : RelStr.{u} :=
    { carrier := A.carrier
      InternalRel := RELAT_1.converse A.InternalRel
      internalRel_rel := fun z hz => by
        rcases RELAT_1.converse_isRelation A.InternalRel z hz with ⟨x, y, hEq⟩
        rw [hEq] at hz ⊢
        have hyx : TARSKI.pair y x ∈ A.InternalRel := (RELAT_1.def7 A.InternalRel x y).mp hz
        exact ZFMISC_1.th87.mpr ⟨le_mem_right hyx, le_mem_left hyx⟩ }
  have hposOp : isPoset Aop := by
    refine ⟨fun x hx => (RELAT_1.def7 A.InternalRel x x).mpr (hpos.1 x hx),
      fun x y z hx hy hz h1 h2 => (RELAT_1.def7 A.InternalRel x z).mpr
        (hpos.2.1 z y x hz hy hx ((RELAT_1.def7 A.InternalRel y z).mp h2) ((RELAT_1.def7 A.InternalRel x y).mp h1)),
      fun x y hx hy h1 h2 => hpos.2.2 x y hx hy ((RELAT_1.def7 A.InternalRel y x).mp h2) ((RELAT_1.def7 A.InternalRel x y).mp h1)⟩
  have hzornOp : ∀ C, isChain Aop C → ∃ a, STRUCT_0.isElement a Aop.toOneSorted ∧ ∀ b, b ∈ C → le Aop b a := by
    intro C hC
    have hCA : isChain A C := ⟨hC.1, fun x y hx hy => by
      rcases hC.2 x y hx hy with h1 | h2
      · exact Or.inr ((RELAT_1.def7 A.InternalRel x y).mp h1)
      · exact Or.inl ((RELAT_1.def7 A.InternalRel y x).mp h2)⟩
    rcases hzorn C hCA with ⟨a, ha, hlb⟩
    exact ⟨a, ha, fun b hb => (RELAT_1.def7 A.InternalRel b a).mpr (hlb b hb)⟩
  rcases th55 hposOp hne hzornOp with ⟨a, ha, hmax⟩
  exact ⟨a, ha, fun b hb hlt => hmax b hb ⟨(RELAT_1.def7 A.InternalRel a b).mpr hlt.1, hlt.2.symm⟩⟩

end ORDERS_2
