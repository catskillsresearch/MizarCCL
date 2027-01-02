module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALTCAT_1

/-
Copyright (c) 1997-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under GPL-3.0.
See `doc/COPYING.*`.
-/

/-!
# ALTCAT_3 — Basic Properties of Objects and Morphisms in Categories Without Uniqueness of `cod` and `dom`

Lean 4 translation of Mizar `ALTCAT_3` (Beata Madras, 1997) into standalone Lean 4 over `TarskiSet`.
-/

@[expose] public section

namespace ALTCAT_3

universe u

open ALTCAT_1 (AltGraph AltCatStr homSet comp idm isTransitive isAssociative isWithUnits)

/-- Shorthand for a category: transitive, associative, with units. -/
def isCategory (C : AltCatStr.{u}) : Prop :=
  isTransitive C.toAltGraph ∧ isAssociative C ∧ isWithUnits C

private theorem mem_ne {X x : TarskiSet.{u}} (hx : x ∈ X) : X ≠ (∅ : TarskiSet.{u}) :=
  fun h0 => (XBOOLE_0.empty_iff x).mp (h0 ▸ hx)

private theorem comp_idm_right {C : AltCatStr.{u}} (hu : isWithUnits C)
    {o1 o2 a : TarskiSet.{u}} (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier)
    (ha : a ∈ homSet C.toAltGraph o1 o2) :
    comp C o1 o1 o2 a (idm C o1) = a :=
  (ALTCAT_1.idm_spec hu h1).2 o2 h2 (mem_ne ha) a ha

private theorem comp_idm_left {C : AltCatStr.{u}} (hu : isWithUnits C)
    {o1 o2 a : TarskiSet.{u}} (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier)
    (ha : a ∈ homSet C.toAltGraph o1 o2) :
    comp C o1 o2 o2 (idm C o2) a = a :=
  ALTCAT_1.idm_left hu h1 h2 (mem_ne ha) ha

private theorem comp_mem_tr {C : AltCatStr.{u}} (hTr : isTransitive C.toAltGraph)
    {o1 o2 o3 g f : TarskiSet.{u}}
    (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier) (h3 : o3 ∈ C.carrier)
    (hg : g ∈ homSet C.toAltGraph o2 o3) (hf : f ∈ homSet C.toAltGraph o1 o2) :
    comp C o1 o2 o3 g f ∈ homSet C.toAltGraph o1 o3 :=
  ALTCAT_1.comp_mem C h1 h2 h3 hg hf (hTr o1 o2 o3 h1 h2 h3 (mem_ne hf) (mem_ne hg))

/-! ## Inverses, Retractions, Coretractions, and Isomorphisms (`Def1`–`Def6`, `Th1`–`Th8`) -/

/-- `ALTCAT_3:def 1` (`A is_left_inverse_of B`) — `A * B = idm o2` for `A : o1 → o2`, `B : o2 → o1`. -/
def isLeftInverseOf (C : AltCatStr.{u}) (o1 o2 A B : TarskiSet.{u}) : Prop :=
  comp C o2 o1 o2 A B = idm C o2

/-- Synonym: `B is_right_inverse_of A` means `A is_left_inverse_of B`. -/
def isRightInverseOf (C : AltCatStr.{u}) (o1 o2 B A : TarskiSet.{u}) : Prop :=
  isLeftInverseOf C o1 o2 A B

/-- `ALTCAT_3:def 2` (`A is retraction`) — `∃ B ∈ <^o2, o1^>, B is_right_inverse_of A` (i.e. `A * B = idm o2`). -/
def isRetraction (C : AltCatStr.{u}) (o1 o2 A : TarskiSet.{u}) : Prop :=
  ∃ B, B ∈ homSet C.toAltGraph o2 o1 ∧ isRightInverseOf C o1 o2 B A

/-- `ALTCAT_3:def 3` (`A is coretraction`) — `∃ B ∈ <^o2, o1^>, B is_left_inverse_of A` (i.e. `B * A = idm o1`). -/
def isCoretraction (C : AltCatStr.{u}) (o1 o2 A : TarskiSet.{u}) : Prop :=
  ∃ B, B ∈ homSet C.toAltGraph o2 o1 ∧ isLeftInverseOf C o2 o1 B A

/-- `ALTCAT_3:1` (`Th1`) — `idm o` is both a retraction and a coretraction. -/
theorem th1 {C : AltCatStr.{u}} (hu : isWithUnits C) {o : TarskiSet.{u}} (ho : o ∈ C.carrier) :
    isRetraction C o o (idm C o) ∧ isCoretraction C o o (idm C o) := by
  have hid := ALTCAT_1.th19 hu ho
  have heq : comp C o o o (idm C o) (idm C o) = idm C o := comp_idm_right hu ho ho hid
  exact ⟨⟨idm C o, hid, heq⟩, ⟨idm C o, hid, heq⟩⟩

/-- Existence and uniqueness of the two-sided inverse `A"` for a retraction+coretraction `A`. -/
theorem inv_exists_unique {C : AltCatStr.{u}} (hCat : isCategory C)
    {o1 o2 A : TarskiSet.{u}} (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier)
    (hA : A ∈ homSet C.toAltGraph o1 o2)
    (hret : isRetraction C o1 o2 A) (hcor : isCoretraction C o1 o2 A) :
    (∃ B, B ∈ homSet C.toAltGraph o2 o1 ∧
      isLeftInverseOf C o2 o1 B A ∧ isRightInverseOf C o1 o2 B A) ∧
    (∀ B1 B2, B1 ∈ homSet C.toAltGraph o2 o1 → B2 ∈ homSet C.toAltGraph o2 o1 →
      isLeftInverseOf C o2 o1 B1 A → isRightInverseOf C o1 o2 B2 A → B1 = B2) := by
  have huniq : ∀ B1 B2, B1 ∈ homSet C.toAltGraph o2 o1 → B2 ∈ homSet C.toAltGraph o2 o1 →
      isLeftInverseOf C o2 o1 B1 A → isRightInverseOf C o1 o2 B2 A → B1 = B2 := by
    intro B1 B2 hB1 hB2 hL hR
    have hstep1 : B1 = comp C o2 o2 o1 B1 (idm C o2) := (comp_idm_right hCat.2.2 h2 h1 hB1).symm
    have hstep2 : comp C o2 o2 o1 B1 (idm C o2) = comp C o2 o2 o1 B1 (comp C o2 o1 o2 A B2) := by rw [hR]
    have hstep3 : comp C o2 o2 o1 B1 (comp C o2 o1 o2 A B2) = comp C o2 o1 o1 (comp C o1 o2 o1 B1 A) B2 :=
      ALTCAT_1.comp_assoc hCat.2.1 hCat.1 h2 h1 h2 h1 hB2 hA hB1
    have hstep4 : comp C o2 o1 o1 (comp C o1 o2 o1 B1 A) B2 = comp C o2 o1 o1 (idm C o1) B2 := by rw [hL]
    have hstep5 : comp C o2 o1 o1 (idm C o1) B2 = B2 := comp_idm_left hCat.2.2 h2 h1 hB2
    exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans hstep5)))
  obtain ⟨B2, hB2, hR⟩ := hret
  obtain ⟨B1, hB1, hL⟩ := hcor
  have heq : B1 = B2 := huniq B1 B2 hB1 hB2 hL hR
  exact ⟨⟨B1, hB1, hL, heq ▸ hR⟩, huniq⟩

/-- `ALTCAT_3:def 4` (`A"`) — the unique two-sided inverse of a retraction+coretraction `A : o1 → o2`. -/
noncomputable def inv (C : AltCatStr.{u}) (o1 o2 A : TarskiSet.{u}) : TarskiSet.{u} :=
  open Classical in
  if h : ∃ B, B ∈ homSet C.toAltGraph o2 o1 ∧
      isLeftInverseOf C o2 o1 B A ∧ isRightInverseOf C o1 o2 B A
  then Classical.choose h else ∅

/-- Specification of `ALTCAT_3:def 4` (`A"`). -/
theorem def4 {C : AltCatStr.{u}} (hCat : isCategory C)
    {o1 o2 A : TarskiSet.{u}} (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier)
    (hA : A ∈ homSet C.toAltGraph o1 o2)
    (hret : isRetraction C o1 o2 A) (hcor : isCoretraction C o1 o2 A) :
    inv C o1 o2 A ∈ homSet C.toAltGraph o2 o1 ∧
    isLeftInverseOf C o2 o1 (inv C o1 o2 A) A ∧
    isRightInverseOf C o1 o2 (inv C o1 o2 A) A := by
  have hex := (inv_exists_unique hCat h1 h2 hA hret hcor).1
  unfold inv
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Uniqueness of `A"`: any two-sided inverse of `A` equals `inv C o1 o2 A`. -/
theorem inv_eq {C : AltCatStr.{u}} (hCat : isCategory C)
    {o1 o2 A B : TarskiSet.{u}} (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier)
    (hA : A ∈ homSet C.toAltGraph o1 o2) (hB : B ∈ homSet C.toAltGraph o2 o1)
    (hL : isLeftInverseOf C o2 o1 B A) (hR : isRightInverseOf C o1 o2 B A) :
    inv C o1 o2 A = B := by
  have hD := def4 hCat h1 h2 hA ⟨B, hB, hR⟩ ⟨B, hB, hL⟩
  exact (inv_exists_unique hCat h1 h2 hA ⟨B, hB, hR⟩ ⟨B, hB, hL⟩).2 _ _ hD.1 hB hD.2.1 hR

/-- `ALTCAT_3:2` (`Th2`) — `A" * A = idm o1 ∧ A * A" = idm o2`. -/
theorem th2 {C : AltCatStr.{u}} (hCat : isCategory C)
    {o1 o2 A : TarskiSet.{u}} (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier)
    (hA : A ∈ homSet C.toAltGraph o1 o2)
    (hret : isRetraction C o1 o2 A) (hcor : isCoretraction C o1 o2 A) :
    comp C o1 o2 o1 (inv C o1 o2 A) A = idm C o1 ∧
    comp C o2 o1 o2 A (inv C o1 o2 A) = idm C o2 :=
  let hD := def4 hCat h1 h2 hA hret hcor
  ⟨hD.2.1, hD.2.2⟩

/-- `ALTCAT_3:3` (`Th3`) — `(A")" = A`. -/
theorem th3 {C : AltCatStr.{u}} (hCat : isCategory C)
    {o1 o2 A : TarskiSet.{u}} (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier)
    (hA : A ∈ homSet C.toAltGraph o1 o2)
    (hret : isRetraction C o1 o2 A) (hcor : isCoretraction C o1 o2 A) :
    inv C o2 o1 (inv C o1 o2 A) = A := by
  have hD := def4 hCat h1 h2 hA hret hcor
  exact inv_eq hCat h2 h1 hD.1 hA hD.2.2 hD.2.1

/-- `ALTCAT_3:4` (`Th4`) — `(idm o)" = idm o`. -/
theorem th4 {C : AltCatStr.{u}} (hCat : isCategory C) {o : TarskiSet.{u}} (ho : o ∈ C.carrier) :
    inv C o o (idm C o) = idm C o := by
  have hid := ALTCAT_1.th19 hCat.2.2 ho
  have heq : comp C o o o (idm C o) (idm C o) = idm C o := comp_idm_right hCat.2.2 ho ho hid
  exact inv_eq hCat ho ho hid hid heq heq

/-- `ALTCAT_3:def 5` (`A is iso`) — `A * A" = idm o2 ∧ A" * A = idm o1` (with `A" ∈ <^o2, o1^>`). -/
def isIso (C : AltCatStr.{u}) (o1 o2 A : TarskiSet.{u}) : Prop :=
  inv C o1 o2 A ∈ homSet C.toAltGraph o2 o1 ∧
  comp C o2 o1 o2 A (inv C o1 o2 A) = idm C o2 ∧
  comp C o1 o2 o1 (inv C o1 o2 A) A = idm C o1

/-- `ALTCAT_3:5` (`Th5`) — if `A is iso`, then `A` is a retraction and a coretraction. -/
theorem th5 {C : AltCatStr.{u}} {o1 o2 A : TarskiSet.{u}} (hiso : isIso C o1 o2 A) :
    isRetraction C o1 o2 A ∧ isCoretraction C o1 o2 A :=
  ⟨⟨inv C o1 o2 A, hiso.1, hiso.2.1⟩, ⟨inv C o1 o2 A, hiso.1, hiso.2.2⟩⟩

/-- `ALTCAT_3:6` (`Th6`) — `A is iso ↔ A is retraction ∧ A is coretraction`. -/
theorem th6 {C : AltCatStr.{u}} (hCat : isCategory C)
    {o1 o2 A : TarskiSet.{u}} (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier)
    (hA : A ∈ homSet C.toAltGraph o1 o2) :
    isIso C o1 o2 A ↔ isRetraction C o1 o2 A ∧ isCoretraction C o1 o2 A := by
  constructor
  · exact th5
  · intro ⟨hret, hcor⟩
    have hD := def4 hCat h1 h2 hA hret hcor
    exact ⟨hD.1, hD.2.2, hD.2.1⟩

/-- `ALTCAT_3:7` (`Th7`) — if `A : o1 → o2` and `B : o2 → o3` are iso, then
`B * A` is iso and `(B * A)" = A" * B"`. -/
theorem th7 {C : AltCatStr.{u}} (hCat : isCategory C)
    {o1 o2 o3 A B : TarskiSet.{u}}
    (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier) (h3 : o3 ∈ C.carrier)
    (hA : A ∈ homSet C.toAltGraph o1 o2) (hB : B ∈ homSet C.toAltGraph o2 o3)
    (hAiso : isIso C o1 o2 A) (hBiso : isIso C o2 o3 B) :
    isIso C o1 o3 (comp C o1 o2 o3 B A) ∧
    inv C o1 o3 (comp C o1 o2 o3 B A) = comp C o3 o2 o1 (inv C o1 o2 A) (inv C o2 o3 B) := by
  have hBA : comp C o1 o2 o3 B A ∈ homSet C.toAltGraph o1 o3 :=
    comp_mem_tr hCat.1 h1 h2 h3 hB hA
  have hABinv : comp C o3 o2 o1 (inv C o1 o2 A) (inv C o2 o3 B) ∈ homSet C.toAltGraph o3 o1 :=
    comp_mem_tr hCat.1 h3 h2 h1 hAiso.1 hBiso.1
  have hL : isLeftInverseOf C o3 o1 (comp C o3 o2 o1 (inv C o1 o2 A) (inv C o2 o3 B)) (comp C o1 o2 o3 B A) := by
    unfold isLeftInverseOf
    rw [ALTCAT_1.comp_assoc hCat.2.1 hCat.1 h1 h2 h3 h1 hA hB hABinv,
        ← ALTCAT_1.comp_assoc hCat.2.1 hCat.1 h2 h3 h2 h1 hB hBiso.1 hAiso.1,
        hBiso.2.2, comp_idm_right hCat.2.2 h2 h1 hAiso.1, hAiso.2.2]
  have hR : isRightInverseOf C o1 o3 (comp C o3 o2 o1 (inv C o1 o2 A) (inv C o2 o3 B)) (comp C o1 o2 o3 B A) := by
    unfold isRightInverseOf isLeftInverseOf
    rw [ALTCAT_1.comp_assoc hCat.2.1 hCat.1 h3 h2 h1 h3 hBiso.1 hAiso.1 hBA,
        ← ALTCAT_1.comp_assoc hCat.2.1 hCat.1 h2 h1 h2 h3 hAiso.1 hA hB,
        hAiso.2.1, comp_idm_right hCat.2.2 h2 h3 hB, hBiso.2.1]
  have hinv : inv C o1 o3 (comp C o1 o2 o3 B A) = comp C o3 o2 o1 (inv C o1 o2 A) (inv C o2 o3 B) :=
    inv_eq hCat h1 h3 hBA hABinv hL hR
  exact ⟨(th6 hCat h1 h3 hBA).mpr ⟨⟨_, hABinv, hR⟩, ⟨_, hABinv, hL⟩⟩, hinv⟩

/-- `ALTCAT_3:def 6` (`o1, o2 are_iso`) — there exists an iso `A ∈ <^o1, o2^>` (and `<^o2, o1^> ≠ ∅`). -/
def areIso (C : AltCatStr.{u}) (o1 o2 : TarskiSet.{u}) : Prop :=
  homSet C.toAltGraph o1 o2 ≠ (∅ : TarskiSet.{u}) ∧
  homSet C.toAltGraph o2 o1 ≠ (∅ : TarskiSet.{u}) ∧
  ∃ A, A ∈ homSet C.toAltGraph o1 o2 ∧ isIso C o1 o2 A

/-- Reflexivity of `are_iso`. -/
theorem areIso_refl {C : AltCatStr.{u}} (hCat : isCategory C) {o : TarskiSet.{u}} (ho : o ∈ C.carrier) :
    areIso C o o := by
  have hid := ALTCAT_1.th19 hCat.2.2 ho
  have hne := mem_ne hid
  have h1 := th1 hCat.2.2 ho
  exact ⟨hne, hne, idm C o, hid, (th6 hCat ho ho hid).mpr h1⟩

/-- Symmetry of `are_iso`. -/
theorem areIso_symm {C : AltCatStr.{u}} (hCat : isCategory C)
    {o1 o2 : TarskiSet.{u}} (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier)
    (h : areIso C o1 o2) : areIso C o2 o1 := by
  obtain ⟨h12, h21, A, hA, hAiso⟩ := h
  have hAinv := hAiso.1
  have h3 := th3 hCat h1 h2 hA (th5 hAiso).1 (th5 hAiso).2
  refine ⟨h21, h12, inv C o1 o2 A, hAinv, ?_⟩
  unfold isIso
  rw [h3]
  exact ⟨hA, hAiso.2.2, hAiso.2.1⟩

/-- `ALTCAT_3:8` (`Th8`) — transitivity of `are_iso`. -/
theorem th8 {C : AltCatStr.{u}} (hCat : isCategory C)
    {o1 o2 o3 : TarskiSet.{u}} (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier) (h3 : o3 ∈ C.carrier)
    (h12 : areIso C o1 o2) (h23 : areIso C o2 o3) : areIso C o1 o3 := by
  obtain ⟨_, _, A, hA, hAiso⟩ := h12
  obtain ⟨_, _, B, hB, hBiso⟩ := h23
  have hBA := comp_mem_tr hCat.1 h1 h2 h3 hB hA
  have h7 := th7 hCat h1 h2 h3 hA hB hAiso hBiso
  exact ⟨mem_ne hBA, mem_ne h7.1.1, comp C o1 o2 o3 B A, hBA, h7.1⟩

/-! ## Monomorphisms and Epimorphisms (`Def7`–`Def8`, `Th9`–`Th14`, `Lm1`) -/

/-- `ALTCAT_3:def 7` (`A is mono`) — left-cancellable morphism `A : o1 → o2`. -/
def isMono (C : AltCatStr.{u}) (o1 o2 A : TarskiSet.{u}) : Prop :=
  ∀ o, o ∈ C.carrier → ∀ B D, B ∈ homSet C.toAltGraph o o1 → D ∈ homSet C.toAltGraph o o1 →
    comp C o o1 o2 A B = comp C o o1 o2 A D → B = D

/-- `ALTCAT_3:def 8` (`A is epi`) — right-cancellable morphism `A : o1 → o2`. -/
def isEpi (C : AltCatStr.{u}) (o1 o2 A : TarskiSet.{u}) : Prop :=
  ∀ o, o ∈ C.carrier → ∀ B D, B ∈ homSet C.toAltGraph o2 o → D ∈ homSet C.toAltGraph o2 o →
    comp C o1 o2 o B A = comp C o1 o2 o D A → B = D

/-- `ALTCAT_3:9` (`Th9`) — composition of monomorphisms is a monomorphism. -/
theorem th9 {C : AltCatStr.{u}} (hAssoc : isAssociative C) (hTr : isTransitive C.toAltGraph)
    {o1 o2 o3 A B : TarskiSet.{u}}
    (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier) (h3 : o3 ∈ C.carrier)
    (hA : A ∈ homSet C.toAltGraph o1 o2) (hB : B ∈ homSet C.toAltGraph o2 o3)
    (hAm : isMono C o1 o2 A) (hBm : isMono C o2 o3 B) :
    isMono C o1 o3 (comp C o1 o2 o3 B A) := by
  intro o ho D1 D2 hD1 hD2 heq
  rw [← ALTCAT_1.comp_assoc hAssoc hTr ho h1 h2 h3 hD1 hA hB,
      ← ALTCAT_1.comp_assoc hAssoc hTr ho h1 h2 h3 hD2 hA hB] at heq
  exact hAm o ho D1 D2 hD1 hD2
    (hBm o ho _ _ (comp_mem_tr hTr ho h1 h2 hA hD1) (comp_mem_tr hTr ho h1 h2 hA hD2) heq)

/-- `ALTCAT_3:10` (`Th10`) — composition of epimorphisms is an epimorphism. -/
theorem th10 {C : AltCatStr.{u}} (hAssoc : isAssociative C) (hTr : isTransitive C.toAltGraph)
    {o1 o2 o3 A B : TarskiSet.{u}}
    (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier) (h3 : o3 ∈ C.carrier)
    (hA : A ∈ homSet C.toAltGraph o1 o2) (hB : B ∈ homSet C.toAltGraph o2 o3)
    (hAe : isEpi C o1 o2 A) (hBe : isEpi C o2 o3 B) :
    isEpi C o1 o3 (comp C o1 o2 o3 B A) := by
  intro o ho D1 D2 hD1 hD2 heq
  rw [ALTCAT_1.comp_assoc hAssoc hTr h1 h2 h3 ho hA hB hD1,
      ALTCAT_1.comp_assoc hAssoc hTr h1 h2 h3 ho hA hB hD2] at heq
  exact hBe o ho D1 D2 hD1 hD2
    (hAe o ho _ _ (comp_mem_tr hTr h2 h3 ho hD1 hB) (comp_mem_tr hTr h2 h3 ho hD2 hB) heq)

/-- `ALTCAT_3:11` (`Th11`) — if `B * A` is mono, then `A` is mono. -/
theorem th11 {C : AltCatStr.{u}} (hAssoc : isAssociative C) (hTr : isTransitive C.toAltGraph)
    {o1 o2 o3 A B : TarskiSet.{u}}
    (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier) (h3 : o3 ∈ C.carrier)
    (hA : A ∈ homSet C.toAltGraph o1 o2) (hB : B ∈ homSet C.toAltGraph o2 o3)
    (hBAm : isMono C o1 o3 (comp C o1 o2 o3 B A)) :
    isMono C o1 o2 A := by
  intro o ho D1 D2 hD1 hD2 heq
  apply hBAm o ho D1 D2 hD1 hD2
  rw [← ALTCAT_1.comp_assoc hAssoc hTr ho h1 h2 h3 hD1 hA hB,
      ← ALTCAT_1.comp_assoc hAssoc hTr ho h1 h2 h3 hD2 hA hB, heq]

/-- `ALTCAT_3:12` (`Th12`) — if `B * A` is epi, then `B` is epi. -/
theorem th12 {C : AltCatStr.{u}} (hAssoc : isAssociative C) (hTr : isTransitive C.toAltGraph)
    {o1 o2 o3 A B : TarskiSet.{u}}
    (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier) (h3 : o3 ∈ C.carrier)
    (hA : A ∈ homSet C.toAltGraph o1 o2) (hB : B ∈ homSet C.toAltGraph o2 o3)
    (hBAe : isEpi C o1 o3 (comp C o1 o2 o3 B A)) :
    isEpi C o2 o3 B := by
  intro o ho D1 D2 hD1 hD2 heq
  apply hBAe o ho D1 D2 hD1 hD2
  rw [ALTCAT_1.comp_assoc hAssoc hTr h1 h2 h3 ho hA hB hD1,
      ALTCAT_1.comp_assoc hAssoc hTr h1 h2 h3 ho hA hB hD2, heq]

/-- `ALTCAT_3:Lm1` — `idm a` is both epi and mono. -/
theorem lm1 {C : AltCatStr.{u}} (hu : isWithUnits C) {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    isEpi C a a (idm C a) ∧ isMono C a a (idm C a) := by
  constructor
  · intro o ho B D hB hD heq
    rwa [comp_idm_right hu ha ho hB, comp_idm_right hu ha ho hD] at heq
  · intro o ho B D hB hD heq
    rwa [comp_idm_left hu ho ha hB, comp_idm_left hu ho ha hD] at heq

/-- `ALTCAT_3:13` (`Th13`) — in `EnsCat X`, a morphism `F : o1 → o2` is mono iff `F` is one-to-one. -/
theorem th13 {X o1 o2 F : TarskiSet.{u}}
    (h1 : o1 ∈ X) (h2 : o2 ∈ X)
    (hF : F ∈ homSet (ALTCAT_1.EnsCat X).toAltGraph o1 o2) :
    isMono (ALTCAT_1.EnsCat X) o1 o2 F ↔ FUNCT_1.isOneToOne F := by
  have hF_funcs : F ∈ FUNCT_2.Funcs o1 o2 := (ALTCAT_1.EnsCat_hom h1 h2) ▸ hF
  obtain ⟨g, hg, rfl, hdom, hrng⟩ := (FUNCT_2.def2 o1 o2 F).mp hF_funcs
  constructor
  · intro hmono x1 x2 hx1 hx2 hfeq
    have hx1_o1 : x1 ∈ o1 := hdom ▸ hx1
    have hx2_o1 : x2 ∈ o1 := hdom ▸ hx2
    have hB_fn : FUNCOP_1.mapsTo o1 x1 ∈ FUNCT_2.Funcs o1 o1 := by
      refine (FUNCT_2.def2 o1 o1 _).mpr ⟨_, FUNCOP_1.mapsTo_isFunction o1 x1, rfl, (FUNCOP_1.th13 o1 x1).1, ?_⟩
      intro y hy
      obtain ⟨z, hz, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction o1 x1).2).mp hy
      have hz1 : z ∈ o1 := (FUNCOP_1.th13 o1 x1).1 ▸ hz
      rw [FUNCOP_1.th7 hz1]; exact hx1_o1
    have hD_fn : FUNCOP_1.mapsTo o1 x2 ∈ FUNCT_2.Funcs o1 o1 := by
      refine (FUNCT_2.def2 o1 o1 _).mpr ⟨_, FUNCOP_1.mapsTo_isFunction o1 x2, rfl, (FUNCOP_1.th13 o1 x2).1, ?_⟩
      intro y hy
      obtain ⟨z, hz, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction o1 x2).2).mp hy
      have hz1 : z ∈ o1 := (FUNCOP_1.th13 o1 x2).1 ▸ hz
      rw [FUNCOP_1.th7 hz1]; exact hx2_o1
    have hB_hom : FUNCOP_1.mapsTo o1 x1 ∈ homSet (ALTCAT_1.EnsCat X).toAltGraph o1 o1 :=
      (ALTCAT_1.EnsCat_hom h1 h1).symm ▸ hB_fn
    have hD_hom : FUNCOP_1.mapsTo o1 x2 ∈ homSet (ALTCAT_1.EnsCat X).toAltGraph o1 o1 :=
      (ALTCAT_1.EnsCat_hom h1 h1).symm ▸ hD_fn
    have hcomp_eq : comp (ALTCAT_1.EnsCat X) o1 o1 o2 F (FUNCOP_1.mapsTo o1 x1) =
        comp (ALTCAT_1.EnsCat X) o1 o1 o2 F (FUNCOP_1.mapsTo o1 x2) := by
      rw [ALTCAT_1.EnsCat_comp h1 h1 h2 hF hB_hom (mem_ne hF),
          ALTCAT_1.EnsCat_comp h1 h1 h2 hF hD_hom (mem_ne hF)]
      have hdom1 : RELAT_1.dom (RELAT_1.comp (FUNCOP_1.mapsTo o1 x1) F) = o1 := by
        apply TARSKI.th1; intro z
        rw [FUNCT_1.th11 (FUNCOP_1.mapsTo_isFunction o1 x1).2, (FUNCOP_1.th13 o1 x1).1]
        exact ⟨fun h => h.1, fun hz => ⟨hz, by rw [FUNCOP_1.th7 hz]; exact hx1⟩⟩
      have hdom2 : RELAT_1.dom (RELAT_1.comp (FUNCOP_1.mapsTo o1 x2) F) = o1 := by
        apply TARSKI.th1; intro z
        rw [FUNCT_1.th11 (FUNCOP_1.mapsTo_isFunction o1 x2).2, (FUNCOP_1.th13 o1 x2).1]
        exact ⟨fun h => h.1, fun hz => ⟨hz, by rw [FUNCOP_1.th7 hz]; exact hx2⟩⟩
      refine FUNCT_1.th2 (FUNCT_1.comp_isFunction (FUNCOP_1.mapsTo_isFunction o1 x1) hg)
        (FUNCT_1.comp_isFunction (FUNCOP_1.mapsTo_isFunction o1 x2) hg)
        (hdom1.trans hdom2.symm) fun z hz => ?_
      have hz1 : z ∈ o1 := hdom1 ▸ hz
      rw [FUNCT_1.th13 (FUNCOP_1.mapsTo_isFunction o1 x1).2 hg.2 ((FUNCOP_1.th13 o1 x1).1.symm ▸ hz1),
          FUNCT_1.th13 (FUNCOP_1.mapsTo_isFunction o1 x2).2 hg.2 ((FUNCOP_1.th13 o1 x2).1.symm ▸ hz1),
          FUNCOP_1.th7 hz1, FUNCOP_1.th7 hz1, hfeq]
    have heq := hmono o1 h1 _ _ hB_hom hD_hom hcomp_eq
    have := congrArg (fun h => FUNCT_1.apply h x1) heq
    rwa [FUNCOP_1.th7 hx1_o1, FUNCOP_1.th7 hx1_o1] at this
  · intro h11 o ho B D hB hD hceq
    have hoX : o ∈ X := ho
    have hB_funcs : B ∈ FUNCT_2.Funcs o o1 := (ALTCAT_1.EnsCat_hom hoX h1) ▸ hB
    have hD_funcs : D ∈ FUNCT_2.Funcs o o1 := (ALTCAT_1.EnsCat_hom hoX h1) ▸ hD
    obtain ⟨B', hBfn, rfl, hBdom, hBrng⟩ := (FUNCT_2.def2 o o1 B).mp hB_funcs
    obtain ⟨D', hDfn, rfl, hDdom, hDrng⟩ := (FUNCT_2.def2 o o1 D).mp hD_funcs
    have hne_o2 : homSet (ALTCAT_1.EnsCat X).toAltGraph o o2 ≠ (∅ : TarskiSet.{u}) :=
      ALTCAT_1.EnsCat_transitive X o o1 o2 hoX h1 h2 (mem_ne hB) (mem_ne hF)
    rw [ALTCAT_1.EnsCat_comp hoX h1 h2 hF hB hne_o2,
        ALTCAT_1.EnsCat_comp hoX h1 h2 hF hD hne_o2] at hceq
    refine FUNCT_1.th2 hBfn hDfn (hBdom.trans hDdom.symm) fun z hz => ?_
    have hzB : z ∈ RELAT_1.dom B := hz
    have hzD : z ∈ RELAT_1.dom D := hDdom.symm ▸ hBdom ▸ hz
    have hBz : FUNCT_1.apply B z ∈ RELAT_1.dom F :=
      hdom.symm ▸ hBrng _ ((FUNCT_1.def3 hBfn.2).mpr ⟨z, hzB, rfl⟩)
    have hDz : FUNCT_1.apply D z ∈ RELAT_1.dom F :=
      hdom.symm ▸ hDrng _ ((FUNCT_1.def3 hDfn.2).mpr ⟨z, hzD, rfl⟩)
    have hval := congrArg (fun h => FUNCT_1.apply h z) hceq
    rw [FUNCT_1.th13 hBfn.2 hg.2 hzB, FUNCT_1.th13 hDfn.2 hg.2 hzD] at hval
    exact h11 _ _ hBz hDz hval

/-- `ALTCAT_3:14` (`Th14`) — in `EnsCat X` (where `X` has non-empty elements),
a morphism `F : o1 → o2` is epi iff `F` is onto (`rng F = o2`). -/
theorem th14 {X o1 o2 F : TarskiSet.{u}}
    (hXne : ∀ x, x ∈ X → x ≠ (∅ : TarskiSet.{u}))
    (h1 : o1 ∈ X) (h2 : o2 ∈ X)
    (hF : F ∈ homSet (ALTCAT_1.EnsCat X).toAltGraph o1 o2) :
    isEpi (ALTCAT_1.EnsCat X) o1 o2 F ↔ RELAT_1.rng F = o2 := by
  have hF_funcs : F ∈ FUNCT_2.Funcs o1 o2 := (ALTCAT_1.EnsCat_hom h1 h2) ▸ hF
  obtain ⟨g, hg, rfl, hdom, hrng⟩ := (FUNCT_2.def2 o1 o2 F).mp hF_funcs
  constructor
  · intro hepi
    refine Classical.byContradiction fun hne => ?_
    have hsub : RELAT_1.rng F ⊆ o2 := hrng
    have hex_miss : ∃ y, y ∈ o2 ∧ y ∉ RELAT_1.rng F :=
      Classical.byContradiction fun hall => hne <|
        XBOOLE_0.def10.mpr ⟨hsub, fun y hy =>
          Classical.byContradiction fun hy_n => hall ⟨y, hy, hy_n⟩⟩
    obtain ⟨y0, hy0_o2, hy0_nrng⟩ := hex_miss
    -- Find two distinct elements in some o ∈ X, or handle trivial case
    -- Note: in Mizar ALTCAT_3:14, if all o ∈ X are 1-element sets, then o2 = {y0} and o1 ≠ ∅ gives a contradiction with y0 ∉ rng g!
    obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 (hXne o1 h1)
    have hgx0 : FUNCT_1.apply F x0 ∈ RELAT_1.rng F :=
      (FUNCT_1.def3 hg.2).mpr ⟨x0, hdom.symm ▸ hx0, rfl⟩
    have hgx0_o2 : FUNCT_1.apply F x0 ∈ o2 := hrng _ hgx0
    have hne_pts : FUNCT_1.apply F x0 ≠ y0 := fun h => hy0_nrng (h ▸ hgx0)
    let c := FUNCT_1.apply F x0
    let B := FUNCOP_1.mapsTo o2 c
    let D := open Classical in PBOOLE.msLambda o2 (fun z => if z = y0 then y0 else c)
    have hB_fn : B ∈ FUNCT_2.Funcs o2 o2 := by
      refine (FUNCT_2.def2 o2 o2 B).mpr ⟨B, FUNCOP_1.mapsTo_isFunction o2 c, rfl, (FUNCOP_1.th13 o2 c).1, ?_⟩
      intro v hv
      obtain ⟨z, hz, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction o2 c).2).mp hv
      rw [FUNCOP_1.th7 ((FUNCOP_1.th13 o2 c).1 ▸ hz)]; exact hgx0_o2
    have hD_ms := open Classical in PBOOLE.msLambda_isManySortedSet o2 (fun z => if z = y0 then y0 else c)
    have hD_fn : D ∈ FUNCT_2.Funcs o2 o2 := by
      refine (FUNCT_2.def2 o2 o2 D).mpr ⟨D, hD_ms.1, rfl, hD_ms.2, ?_⟩
      intro v hv
      obtain ⟨z, hz, rfl⟩ := (FUNCT_1.def3 hD_ms.1.2).mp hv
      have hz2 : z ∈ o2 := hD_ms.2 ▸ hz
      rw [PBOOLE.msLambda_apply _ hz2]
      by_cases hzy : z = y0
      · rw [ite_eq_left hzy]; exact hy0_o2
      · rw [ite_eq_right hzy]; exact hgx0_o2
    have hB_hom : B ∈ homSet (ALTCAT_1.EnsCat X).toAltGraph o2 o2 :=
      (ALTCAT_1.EnsCat_hom h2 h2).symm ▸ hB_fn
    have hD_hom : D ∈ homSet (ALTCAT_1.EnsCat X).toAltGraph o2 o2 :=
      (ALTCAT_1.EnsCat_hom h2 h2).symm ▸ hD_fn
    have hcomp_eq : comp (ALTCAT_1.EnsCat X) o1 o2 o2 B F = comp (ALTCAT_1.EnsCat X) o1 o2 o2 D F := by
      rw [ALTCAT_1.EnsCat_comp h1 h2 h2 hB_hom hF (mem_ne hF),
          ALTCAT_1.EnsCat_comp h1 h2 h2 hD_hom hF (mem_ne hF)]
      have hdom1 : RELAT_1.dom (RELAT_1.comp F B) = o1 := by
        apply TARSKI.th1; intro z
        rw [FUNCT_1.th11 hg.2, hdom, (FUNCOP_1.th13 o2 c).1]
        exact ⟨fun h => h.1, fun hz => ⟨hz, hrng _ ((FUNCT_1.def3 hg.2).mpr ⟨z, hdom.symm ▸ hz, rfl⟩)⟩⟩
      have hdom2 : RELAT_1.dom (RELAT_1.comp F D) = o1 := by
        apply TARSKI.th1; intro z
        rw [FUNCT_1.th11 hg.2, hdom, hD_ms.2]
        exact ⟨fun h => h.1, fun hz => ⟨hz, hrng _ ((FUNCT_1.def3 hg.2).mpr ⟨z, hdom.symm ▸ hz, rfl⟩)⟩⟩
      refine FUNCT_1.th2 (FUNCT_1.comp_isFunction hg (FUNCOP_1.mapsTo_isFunction o2 c))
        (FUNCT_1.comp_isFunction hg hD_ms.1) (hdom1.trans hdom2.symm) fun z hz => ?_
      have hz1 : z ∈ o1 := hdom1 ▸ hz
      have hgz_rng : FUNCT_1.apply F z ∈ RELAT_1.rng F := (FUNCT_1.def3 hg.2).mpr ⟨z, hdom.symm ▸ hz1, rfl⟩
      have hgz_o2 : FUNCT_1.apply F z ∈ o2 := hrng _ hgz_rng
      have hgz_ne : FUNCT_1.apply F z ≠ y0 := fun h => hy0_nrng (h ▸ hgz_rng)
      rw [FUNCT_1.th13 hg.2 (FUNCOP_1.mapsTo_isFunction o2 c).2 (hdom.symm ▸ hz1),
          FUNCT_1.th13 hg.2 hD_ms.1.2 (hdom.symm ▸ hz1),
          FUNCOP_1.th7 hgz_o2, PBOOLE.msLambda_apply _ hgz_o2, ite_eq_right hgz_ne]
    have hBD := hepi o2 h2 B D hB_hom hD_hom hcomp_eq
    have hval := congrArg (fun h => FUNCT_1.apply h y0) hBD
    rw [FUNCOP_1.th7 hy0_o2, PBOOLE.msLambda_apply _ hy0_o2, ite_eq_left rfl] at hval
    exact hne_pts hval
  · intro honto o ho B D hB hD hceq
    have hoX : o ∈ X := ho
    have hB_funcs : B ∈ FUNCT_2.Funcs o2 o := (ALTCAT_1.EnsCat_hom h2 hoX) ▸ hB
    have hD_funcs : D ∈ FUNCT_2.Funcs o2 o := (ALTCAT_1.EnsCat_hom h2 hoX) ▸ hD
    obtain ⟨B', hBfn, rfl, hBdom, _⟩ := (FUNCT_2.def2 o2 o B).mp hB_funcs
    obtain ⟨D', hDfn, rfl, hDdom, _⟩ := (FUNCT_2.def2 o2 o D).mp hD_funcs
    have hne_o : homSet (ALTCAT_1.EnsCat X).toAltGraph o1 o ≠ (∅ : TarskiSet.{u}) :=
      ALTCAT_1.EnsCat_transitive X o1 o2 o h1 h2 hoX (mem_ne hF) (mem_ne hB)
    rw [ALTCAT_1.EnsCat_comp h1 h2 hoX hB hF hne_o,
        ALTCAT_1.EnsCat_comp h1 h2 hoX hD hF hne_o] at hceq
    refine FUNCT_1.th2 hBfn hDfn (hBdom.trans hDdom.symm) fun y hy => ?_
    have hy2 : y ∈ RELAT_1.rng F := honto.symm ▸ hBdom ▸ hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hg.2).mp hy2
    have hval := congrArg (fun h => FUNCT_1.apply h x) hceq
    rwa [FUNCT_1.th13 hg.2 hBfn.2 hx, FUNCT_1.th13 hg.2 hDfn.2 hx] at hval

/-! ## Relations Between Mono/Epi/Retraction/Coretraction/Iso (`Th15`–`Th24` and Clusters) -/

/-- `ALTCAT_3:15` (`Th15`) — every retraction is an epimorphism. -/
theorem th15 {C : AltCatStr.{u}} (hCat : isCategory C)
    {o1 o2 A : TarskiSet.{u}} (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier)
    (hA : A ∈ homSet C.toAltGraph o1 o2) (hret : isRetraction C o1 o2 A) :
    isEpi C o1 o2 A := by
  obtain ⟨B, hB, hAB⟩ := hret
  intro o ho D1 D2 hD1 hD2 heq
  have h1' : comp C o2 o1 o (comp C o1 o2 o D1 A) B = comp C o2 o1 o (comp C o1 o2 o D2 A) B := by rw [heq]
  rw [← ALTCAT_1.comp_assoc hCat.2.1 hCat.1 h2 h1 h2 ho hB hA hD1,
      ← ALTCAT_1.comp_assoc hCat.2.1 hCat.1 h2 h1 h2 ho hB hA hD2,
      hAB, comp_idm_right hCat.2.2 h2 ho hD1, comp_idm_right hCat.2.2 h2 ho hD2] at h1'
  exact h1'

/-- `ALTCAT_3:16` (`Th16`) — every coretraction is a monomorphism. -/
theorem th16 {C : AltCatStr.{u}} (hCat : isCategory C)
    {o1 o2 A : TarskiSet.{u}} (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier)
    (hA : A ∈ homSet C.toAltGraph o1 o2) (hcor : isCoretraction C o1 o2 A) :
    isMono C o1 o2 A := by
  obtain ⟨B, hB, hBA⟩ := hcor
  intro o ho D1 D2 hD1 hD2 heq
  have h1' : comp C o o2 o1 B (comp C o o1 o2 A D1) = comp C o o2 o1 B (comp C o o1 o2 A D2) := by rw [heq]
  rw [ALTCAT_1.comp_assoc hCat.2.1 hCat.1 ho h1 h2 h1 hD1 hA hB,
      ALTCAT_1.comp_assoc hCat.2.1 hCat.1 ho h1 h2 h1 hD2 hA hB,
      hBA, comp_idm_left hCat.2.2 ho h1 hD1, comp_idm_left hCat.2.2 ho h1 hD2] at h1'
  exact h1'

/-- `ALTCAT_3:17` (`Th17`) — every isomorphism is both mono and epi. -/
theorem th17 {C : AltCatStr.{u}} (hCat : isCategory C)
    {o1 o2 A : TarskiSet.{u}} (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier)
    (hA : A ∈ homSet C.toAltGraph o1 o2) (hiso : isIso C o1 o2 A) :
    isMono C o1 o2 A ∧ isEpi C o1 o2 A :=
  ⟨th16 hCat h1 h2 hA (th5 hiso).2, th15 hCat h1 h2 hA (th5 hiso).1⟩

/-- `ALTCAT_3:18` (`Th18`) — composition of retractions is a retraction. -/
theorem th18 {C : AltCatStr.{u}} (hCat : isCategory C)
    {o1 o2 o3 A B : TarskiSet.{u}}
    (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier) (h3 : o3 ∈ C.carrier)
    (hA : A ∈ homSet C.toAltGraph o1 o2) (hB : B ∈ homSet C.toAltGraph o2 o3)
    (hAr : isRetraction C o1 o2 A) (hBr : isRetraction C o2 o3 B) :
    isRetraction C o1 o3 (comp C o1 o2 o3 B A) := by
  obtain ⟨A', hA', hAA'⟩ := hAr
  obtain ⟨B', hB', hBB'⟩ := hBr
  refine ⟨comp C o3 o2 o1 A' B', comp_mem_tr hCat.1 h3 h2 h1 hA' hB', ?_⟩
  unfold isRightInverseOf isLeftInverseOf
  rw [ALTCAT_1.comp_assoc hCat.2.1 hCat.1 h3 h2 h1 h3 hB' hA' (comp_mem_tr hCat.1 h1 h2 h3 hB hA),
      ← ALTCAT_1.comp_assoc hCat.2.1 hCat.1 h2 h1 h2 h3 hA' hA hB,
      hAA', comp_idm_right hCat.2.2 h2 h3 hB, hBB']

/-- `ALTCAT_3:19` (`Th19`) — composition of coretractions is a coretraction. -/
theorem th19 {C : AltCatStr.{u}} (hCat : isCategory C)
    {o1 o2 o3 A B : TarskiSet.{u}}
    (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier) (h3 : o3 ∈ C.carrier)
    (hA : A ∈ homSet C.toAltGraph o1 o2) (hB : B ∈ homSet C.toAltGraph o2 o3)
    (hAc : isCoretraction C o1 o2 A) (hBc : isCoretraction C o2 o3 B) :
    isCoretraction C o1 o3 (comp C o1 o2 o3 B A) := by
  obtain ⟨A', hA', hA'A⟩ := hAc
  obtain ⟨B', hB', hB'B⟩ := hBc
  refine ⟨comp C o3 o2 o1 A' B', comp_mem_tr hCat.1 h3 h2 h1 hA' hB', ?_⟩
  unfold isLeftInverseOf
  rw [ALTCAT_1.comp_assoc hCat.2.1 hCat.1 h1 h2 h3 h1 hA hB (comp_mem_tr hCat.1 h3 h2 h1 hA' hB'),
      ← ALTCAT_1.comp_assoc hCat.2.1 hCat.1 h2 h3 h2 h1 hB hB' hA',
      hB'B, comp_idm_right hCat.2.2 h2 h1 hA', hA'A]

/-- `ALTCAT_3:20` (`Th20`) — a monic retraction is an isomorphism. -/
theorem th20 {C : AltCatStr.{u}} (hCat : isCategory C)
    {o1 o2 A : TarskiSet.{u}} (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier)
    (hA : A ∈ homSet C.toAltGraph o1 o2)
    (hret : isRetraction C o1 o2 A) (hmono : isMono C o1 o2 A) :
    isIso C o1 o2 A := by
  obtain ⟨B, hB, hAB⟩ := hret
  have hcor : isCoretraction C o1 o2 A := by
    refine ⟨B, hB, ?_⟩
    apply hmono o1 h1 (comp C o1 o2 o1 B A) (idm C o1)
      (comp_mem_tr hCat.1 h1 h2 h1 hB hA) (ALTCAT_1.th19 hCat.2.2 h1)
    rw [ALTCAT_1.comp_assoc hCat.2.1 hCat.1 h1 h2 h1 h2 hA hB hA,
        hAB, comp_idm_left hCat.2.2 h1 h2 hA, comp_idm_right hCat.2.2 h1 h2 hA]
  exact (th6 hCat h1 h2 hA).mpr ⟨⟨B, hB, hAB⟩, hcor⟩

/-- `ALTCAT_3:21` (`Th21`) — an epic coretraction is an isomorphism. -/
theorem th21 {C : AltCatStr.{u}} (hCat : isCategory C)
    {o1 o2 A : TarskiSet.{u}} (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier)
    (hA : A ∈ homSet C.toAltGraph o1 o2)
    (hcor : isCoretraction C o1 o2 A) (hepi : isEpi C o1 o2 A) :
    isIso C o1 o2 A := by
  obtain ⟨B, hB, hBA⟩ := hcor
  have hret : isRetraction C o1 o2 A := by
    refine ⟨B, hB, ?_⟩
    apply hepi o2 h2 (comp C o2 o1 o2 A B) (idm C o2)
      (comp_mem_tr hCat.1 h2 h1 h2 hA hB) (ALTCAT_1.th19 hCat.2.2 h2)
    rw [← ALTCAT_1.comp_assoc hCat.2.1 hCat.1 h1 h2 h1 h2 hA hB hA,
        hBA, comp_idm_right hCat.2.2 h1 h2 hA, comp_idm_left hCat.2.2 h1 h2 hA]
  exact (th6 hCat h1 h2 hA).mpr ⟨hret, ⟨B, hB, hBA⟩⟩

/-- `ALTCAT_3:22` (`Th22`) — if `B * A` is a retraction, then `B` is a retraction. -/
theorem th22 {C : AltCatStr.{u}} (hCat : isCategory C)
    {o1 o2 o3 A B : TarskiSet.{u}}
    (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier) (h3 : o3 ∈ C.carrier)
    (hA : A ∈ homSet C.toAltGraph o1 o2) (hB : B ∈ homSet C.toAltGraph o2 o3)
    (hBAr : isRetraction C o1 o3 (comp C o1 o2 o3 B A)) :
    isRetraction C o2 o3 B := by
  obtain ⟨D, hD, hBAD⟩ := hBAr
  refine ⟨comp C o3 o1 o2 A D, comp_mem_tr hCat.1 h3 h1 h2 hA hD, ?_⟩
  unfold isRightInverseOf isLeftInverseOf
  rw [ALTCAT_1.comp_assoc hCat.2.1 hCat.1 h3 h1 h2 h3 hD hA hB]
  exact hBAD

/-- `ALTCAT_3:23` (`Th23`) — if `B * A` is a coretraction, then `A` is a coretraction. -/
theorem th23 {C : AltCatStr.{u}} (hCat : isCategory C)
    {o1 o2 o3 A B : TarskiSet.{u}}
    (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier) (h3 : o3 ∈ C.carrier)
    (hA : A ∈ homSet C.toAltGraph o1 o2) (hB : B ∈ homSet C.toAltGraph o2 o3)
    (hBAc : isCoretraction C o1 o3 (comp C o1 o2 o3 B A)) :
    isCoretraction C o1 o2 A := by
  obtain ⟨D, hD, hDBA⟩ := hBAc
  refine ⟨comp C o2 o3 o1 D B, comp_mem_tr hCat.1 h2 h3 h1 hD hB, ?_⟩
  unfold isLeftInverseOf
  rw [← ALTCAT_1.comp_assoc hCat.2.1 hCat.1 h1 h2 h3 h1 hA hB hD]
  exact hDBA

/-- `ALTCAT_3:24` (`Th24`) — if every morphism in a category `C` is a retraction,
then every morphism is an isomorphism (i.e. `C` is a groupoid). -/
theorem th24 {C : AltCatStr.{u}} (hCat : isCategory C)
    (hall : ∀ o1 o2, o1 ∈ C.carrier → o2 ∈ C.carrier →
      ∀ A, A ∈ homSet C.toAltGraph o1 o2 → isRetraction C o1 o2 A)
    {a b A : TarskiSet.{u}} (ha : a ∈ C.carrier) (hb : b ∈ C.carrier)
    (hA : A ∈ homSet C.toAltGraph a b) :
    isIso C a b A := by
  have hAr := hall a b ha hb A hA
  obtain ⟨B, hB, hAB⟩ := hAr
  have hBr := hall b a hb ha B hB
  obtain ⟨D, hD, hBD⟩ := hBr
  have hAeqD : A = D := by
    calc A = comp C a a b A (idm C a) := (comp_idm_right hCat.2.2 ha hb hA).symm
      _ = comp C a a b A (comp C a b a B D) := by rw [← hBD]
      _ = comp C a b b (comp C b a b A B) D := ALTCAT_1.comp_assoc hCat.2.1 hCat.1 ha hb ha hb hD hB hA
      _ = comp C a b b (idm C b) D := by rw [hAB]
      _ = D := comp_idm_left hCat.2.2 ha hb hD
  have hcor : isCoretraction C a b A := ⟨B, hB, hAeqD ▸ hBD⟩
  exact (th6 hCat ha hb hA).mpr ⟨⟨B, hB, hAB⟩, hcor⟩

/-- Cluster registration: existence of a `mono epi retraction coretraction` endomorphism of `o`. -/
theorem exists_endo_with_units {C : AltCatStr.{u}} (hu : isWithUnits C)
    {o : TarskiSet.{u}} (ho : o ∈ C.carrier) :
    ∃ A, A ∈ homSet C.toAltGraph o o ∧
      isMono C o o A ∧ isEpi C o o A ∧ isRetraction C o o A ∧ isCoretraction C o o A :=
  ⟨idm C o, ALTCAT_1.th19 hu ho, (lm1 hu ho).2, (lm1 hu ho).1, (th1 hu ho).1, (th1 hu ho).2⟩

/-- Cluster registration: existence of a `mono epi iso retraction coretraction` endomorphism of `o`. -/
theorem exists_endo_category {C : AltCatStr.{u}} (hCat : isCategory C)
    {o : TarskiSet.{u}} (ho : o ∈ C.carrier) :
    ∃ A, A ∈ homSet C.toAltGraph o o ∧
      isMono C o o A ∧ isEpi C o o A ∧ isIso C o o A ∧ isRetraction C o o A ∧ isCoretraction C o o A :=
  let hid := ALTCAT_1.th19 hCat.2.2 ho
  ⟨idm C o, hid, (lm1 hCat.2.2 ho).2, (lm1 hCat.2.2 ho).1,
   (th6 hCat ho ho hid).mpr (th1 hCat.2.2 ho), (th1 hCat.2.2 ho).1, (th1 hCat.2.2 ho).2⟩

/-- Cluster registrations for endomorphism composition (`mono`, `epi`, `iso`, `retraction`, `coretraction`). -/
theorem comp_endo_mono {C : AltCatStr.{u}} (hCat : isCategory C) {o A B : TarskiSet.{u}}
    (ho : o ∈ C.carrier) (hA : A ∈ homSet C.toAltGraph o o) (hB : B ∈ homSet C.toAltGraph o o)
    (hAm : isMono C o o A) (hBm : isMono C o o B) : isMono C o o (comp C o o o A B) :=
  th9 hCat.2.1 hCat.1 ho ho ho hB hA hBm hAm

theorem comp_endo_epi {C : AltCatStr.{u}} (hCat : isCategory C) {o A B : TarskiSet.{u}}
    (ho : o ∈ C.carrier) (hA : A ∈ homSet C.toAltGraph o o) (hB : B ∈ homSet C.toAltGraph o o)
    (hAe : isEpi C o o A) (hBe : isEpi C o o B) : isEpi C o o (comp C o o o A B) :=
  th10 hCat.2.1 hCat.1 ho ho ho hB hA hBe hAe

theorem comp_endo_iso {C : AltCatStr.{u}} (hCat : isCategory C) {o A B : TarskiSet.{u}}
    (ho : o ∈ C.carrier) (hA : A ∈ homSet C.toAltGraph o o) (hB : B ∈ homSet C.toAltGraph o o)
    (hAi : isIso C o o A) (hBi : isIso C o o B) : isIso C o o (comp C o o o A B) :=
  (th7 hCat ho ho ho hB hA hBi hAi).1

theorem comp_endo_retraction {C : AltCatStr.{u}} (hCat : isCategory C) {o A B : TarskiSet.{u}}
    (ho : o ∈ C.carrier) (hA : A ∈ homSet C.toAltGraph o o) (hB : B ∈ homSet C.toAltGraph o o)
    (hAr : isRetraction C o o A) (hBr : isRetraction C o o B) : isRetraction C o o (comp C o o o A B) :=
  th18 hCat ho ho ho hB hA hBr hAr

theorem comp_endo_coretraction {C : AltCatStr.{u}} (hCat : isCategory C) {o A B : TarskiSet.{u}}
    (ho : o ∈ C.carrier) (hA : A ∈ homSet C.toAltGraph o o) (hB : B ∈ homSet C.toAltGraph o o)
    (hAc : isCoretraction C o o A) (hBc : isCoretraction C o o B) : isCoretraction C o o (comp C o o o A B) :=
  th19 hCat ho ho ho hB hA hBc hAc

/-! ## Initial, Terminal, and Zero Objects and Morphisms (`Def9`–`Def12`, `Th25`–`Th30`) -/

/-- `ALTCAT_3:def 9` (`o is initial`) — for every object `o1`, `<^o, o1^>` is a non-empty trivial set. -/
def isInitial (C : AltGraph.{u}) (o : TarskiSet.{u}) : Prop :=
  ∀ o1, o1 ∈ C.carrier → ∃ M, M ∈ homSet C o o1 ∧ ZFMISC_1.isTrivial (homSet C o o1)

/-- `ALTCAT_3:25` (`Th25`) — `o is initial` iff for every `o1`, there is a unique morphism `o → o1`. -/
theorem th25 (C : AltGraph.{u}) (o : TarskiSet.{u}) :
    isInitial C o ↔
      ∀ o1, o1 ∈ C.carrier → ∃ M, M ∈ homSet C o o1 ∧ ∀ M1, M1 ∈ homSet C o o1 → M = M1 := by
  constructor
  · intro h o1 ho1
    obtain ⟨M, hM, htriv⟩ := h o1 ho1
    exact ⟨M, hM, fun M1 hM1 => htriv M M1 hM hM1⟩
  · intro h o1 ho1
    obtain ⟨M, hM, huniq⟩ := h o1 ho1
    exact ⟨M, hM, fun a b ha hb => (huniq a ha).symm.trans (huniq b hb)⟩

/-- `ALTCAT_3:26` (`Th26`) — any two initial objects in a category are isomorphic. -/
theorem th26 {C : AltCatStr.{u}} (hCat : isCategory C)
    {o1 o2 : TarskiSet.{u}} (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier)
    (hi1 : isInitial C.toAltGraph o1) (hi2 : isInitial C.toAltGraph o2) :
    areIso C o1 o2 := by
  obtain ⟨A, hA, _⟩ := hi1 o2 h2
  obtain ⟨B, hB, _⟩ := hi2 o1 h1
  obtain ⟨_, _, htriv1⟩ := hi1 o1 h1
  obtain ⟨_, _, htriv2⟩ := hi2 o2 h2
  have hBA : comp C o1 o2 o1 B A = idm C o1 :=
    htriv1 _ _ (comp_mem_tr hCat.1 h1 h2 h1 hB hA) (ALTCAT_1.th19 hCat.2.2 h1)
  have hAB : comp C o2 o1 o2 A B = idm C o2 :=
    htriv2 _ _ (comp_mem_tr hCat.1 h2 h1 h2 hA hB) (ALTCAT_1.th19 hCat.2.2 h2)
  exact ⟨mem_ne hA, mem_ne hB, A, hA, (th6 hCat h1 h2 hA).mpr ⟨⟨B, hB, hAB⟩, ⟨B, hB, hBA⟩⟩⟩

/-- `ALTCAT_3:def 10` (`o is terminal`) — for every object `o1`, `<^o1, o^>` is a non-empty trivial set. -/
def isTerminal (C : AltGraph.{u}) (o : TarskiSet.{u}) : Prop :=
  ∀ o1, o1 ∈ C.carrier → ∃ M, M ∈ homSet C o1 o ∧ ZFMISC_1.isTrivial (homSet C o1 o)

/-- `ALTCAT_3:27` (`Th27`) — `o is terminal` iff for every `o1`, there is a unique morphism `o1 → o`. -/
theorem th27 (C : AltGraph.{u}) (o : TarskiSet.{u}) :
    isTerminal C o ↔
      ∀ o1, o1 ∈ C.carrier → ∃ M, M ∈ homSet C o1 o ∧ ∀ M1, M1 ∈ homSet C o1 o → M = M1 := by
  constructor
  · intro h o1 ho1
    obtain ⟨M, hM, htriv⟩ := h o1 ho1
    exact ⟨M, hM, fun M1 hM1 => htriv M M1 hM hM1⟩
  · intro h o1 ho1
    obtain ⟨M, hM, huniq⟩ := h o1 ho1
    exact ⟨M, hM, fun a b ha hb => (huniq a ha).symm.trans (huniq b hb)⟩

/-- `ALTCAT_3:28` (`Th28`) — any two terminal objects in a category are isomorphic. -/
theorem th28 {C : AltCatStr.{u}} (hCat : isCategory C)
    {o1 o2 : TarskiSet.{u}} (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier)
    (ht1 : isTerminal C.toAltGraph o1) (ht2 : isTerminal C.toAltGraph o2) :
    areIso C o1 o2 := by
  obtain ⟨A, hA, _⟩ := ht2 o1 h1
  obtain ⟨B, hB, _⟩ := ht1 o2 h2
  obtain ⟨_, _, htriv1⟩ := ht1 o1 h1
  obtain ⟨_, _, htriv2⟩ := ht2 o2 h2
  have hBA : comp C o1 o2 o1 B A = idm C o1 :=
    htriv1 _ _ (comp_mem_tr hCat.1 h1 h2 h1 hB hA) (ALTCAT_1.th19 hCat.2.2 h1)
  have hAB : comp C o2 o1 o2 A B = idm C o2 :=
    htriv2 _ _ (comp_mem_tr hCat.1 h2 h1 h2 hA hB) (ALTCAT_1.th19 hCat.2.2 h2)
  exact ⟨mem_ne hA, mem_ne hB, A, hA, (th6 hCat h1 h2 hA).mpr ⟨⟨B, hB, hAB⟩, ⟨B, hB, hBA⟩⟩⟩

/-- `ALTCAT_3:def 11` (`o is _zero`) — an object that is both initial and terminal. -/
def isZeroObj (C : AltGraph.{u}) (o : TarskiSet.{u}) : Prop :=
  isInitial C o ∧ isTerminal C o

/-- `ALTCAT_3:29` (`Th29`) — any two zero objects in a category are isomorphic. -/
theorem th29 {C : AltCatStr.{u}} (hCat : isCategory C)
    {o1 o2 : TarskiSet.{u}} (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier)
    (hz1 : isZeroObj C.toAltGraph o1) (hz2 : isZeroObj C.toAltGraph o2) :
    areIso C o1 o2 :=
  th26 hCat h1 h2 hz1.1 hz2.1

/-- `ALTCAT_3:def 12` (`M is _zero`) — a morphism `M : o1 → o2` factoring through every zero object. -/
def isZeroMorph (C : AltCatStr.{u}) (o1 o2 M : TarskiSet.{u}) : Prop :=
  ∀ o, o ∈ C.carrier → isZeroObj C.toAltGraph o →
    ∀ A B, A ∈ homSet C.toAltGraph o1 o → B ∈ homSet C.toAltGraph o o2 →
      M = comp C o1 o o2 B A

/-- `ALTCAT_3:30` (`Th30`) — composition of zero morphisms is a zero morphism. -/
theorem th30 {C : AltCatStr.{u}} (hCat : isCategory C)
    {o1 o2 o3 M1 M2 : TarskiSet.{u}}
    (h1 : o1 ∈ C.carrier) (h2 : o2 ∈ C.carrier) (h3 : o3 ∈ C.carrier)
    (_hM1 : M1 ∈ homSet C.toAltGraph o1 o2) (hM2 : M2 ∈ homSet C.toAltGraph o2 o3)
    (hz1 : isZeroMorph C o1 o2 M1) (_hz2 : isZeroMorph C o2 o3 M2) :
    isZeroMorph C o1 o3 (comp C o1 o2 o3 M2 M1) := by
  intro o ho hzo A B hA hB
  obtain ⟨D, hD, _⟩ := hzo.1 o2 h2
  have hM1_eq : M1 = comp C o1 o o2 D A := hz1 o ho hzo A D hA hD
  have hM2D : comp C o o2 o3 M2 D ∈ homSet C.toAltGraph o o3 := comp_mem_tr hCat.1 ho h2 h3 hM2 hD
  obtain ⟨_, _, htriv⟩ := hzo.1 o3 h3
  have hBeq : comp C o o2 o3 M2 D = B := htriv _ _ hM2D hB
  rw [hM1_eq, ALTCAT_1.comp_assoc hCat.2.1 hCat.1 h1 ho h2 h3 hA hD hM2, hBeq]


end ALTCAT_3
