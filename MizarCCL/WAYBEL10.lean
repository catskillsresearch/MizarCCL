module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.SYSREL
public import MizarCCL.WELLORD1
public import MizarCCL.ORDERS_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ORDERS_2
public import MizarCCL.LATTICE3
public import MizarCCL.ORDERS_3
public import MizarCCL.YELLOW_0
public import MizarCCL.WAYBEL_0
public import MizarCCL.YELLOW_1
public import MizarCCL.YELLOW_2
public import MizarCCL.WAYBEL_1
public import MizarCCL.YELLOW_7
public import MizarCCL.QUANTAL1
public import MizarCCL.PRALG_1
public import MizarCCL.CARD_3
public import MizarCCL.WAYBEL_3

/-
Copyright (c) 1997-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/

/-!
# WAYBEL10 — Closure Operators and Subalgebras

1–1 translation of Mizar `WAYBEL10` (Grzegorz Bancerek, 1997) into standalone
Lean 4 over `TarskiSet`.
-/

@[expose] public section

namespace WAYBEL10

universe u

open ORDERS_2 (RelStr)

private theorem rel_pair {X R p : TarskiSet.{u}} (hR : R ⊆ ZFMISC_1.product X X) (hp : p ∈ R) :
    ∃ x y, p = TARSKI.pair x y ∧ x ∈ X ∧ y ∈ X := by
  obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 X X p).mp (hR p hp)
  exact ⟨x, y, rfl, hx, hy⟩

private theorem relStr_eq {L1 L2 : RelStr.{u}}
    (hC : L1.carrier = L2.carrier) (hR : L1.InternalRel = L2.InternalRel) : L1 = L2 := by
  apply ORDERS_3.encodeRelStr_inj
  unfold ORDERS_3.encodeRelStr
  rw [hC, hR]

private theorem converse_converse {R : TarskiSet.{u}} (hR : RELAT_1.isRelation R) :
    RELAT_1.converse (RELAT_1.converse R) = R := by
  apply TARSKI.th1; intro p
  constructor
  · intro hp
    obtain ⟨x, y, rfl⟩ := RELAT_1.converse_isRelation _ p hp
    exact (RELAT_1.def7 R y x).mp ((RELAT_1.def7 (RELAT_1.converse R) x y).mp hp)
  · intro hp
    obtain ⟨x, y, rfl⟩ := hR p hp
    exact (RELAT_1.def7 (RELAT_1.converse R) x y).mpr ((RELAT_1.def7 R y x).mpr hp)

private theorem id_isFunctionOf (X : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (RELAT_1.id X) X X :=
  (FUNCT_2.id_isPermutation X).1

/-! ## Preliminaries (`sch_SubrelstrEx`, `sch_RelstrEq`, `sch_SubrelstrEq1`, `sch_SubrelstrEq2`, `Th1`–`Th8`) -/

/-- `WAYBEL10:sch 1` (`SubrelstrEx`) — existence of a non-empty full strict
`SubRelStr` of `L` whose elements are those `x ∈ L.carrier` satisfying `P x`. -/
theorem sch_SubrelstrEx {L : RelStr.{u}} (P : TarskiSet.{u} → Prop) {a : TarskiSet.{u}}
    (hPa : P a) (ha : a ∈ L.carrier) :
    ∃ S : RelStr.{u},
      ¬ STRUCT_0.isEmpty S.toOneSorted ∧
      YELLOW_0.isSubRelStr L S ∧
      YELLOW_0.isFull L S ∧
      ∀ x, x ∈ L.carrier → (x ∈ S.carrier ↔ P x) := by
  let A := AXIOMS.sep L.carrier P
  have hAsub : A ⊆ L.carrier := fun x hx => ((AXIOMS.sep_iff L.carrier P x).mp hx).1
  have haA : a ∈ A := (AXIOMS.sep_iff L.carrier P a).mpr ⟨ha, hPa⟩
  refine ⟨YELLOW_0.subrelstr L A, ?_, (YELLOW_0.th56 hAsub).1, (YELLOW_0.th56 hAsub).2, ?_⟩
  · intro he
    exact (XBOOLE_0.empty_iff a).mp (he ▸ haA)
  · intro x hx
    change x ∈ A ↔ P x
    rw [AXIOMS.sep_iff L.carrier P x]
    exact ⟨fun h => h.2, fun hP => ⟨hx, hP⟩⟩

/-- `WAYBEL10:sch 2` (`RelstrEq`) — two `RelStr`s with the same carrier predicate
and the same order predicate are equal. -/
theorem sch_RelstrEq {L1 L2 : RelStr.{u}}
    (P : TarskiSet.{u} → Prop) (Q : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (h1 : ∀ x, x ∈ L1.carrier ↔ P x)
    (h2 : ∀ x, x ∈ L2.carrier ↔ P x)
    (hQ1 : ∀ a b, a ∈ L1.carrier → b ∈ L1.carrier → (ORDERS_2.le L1 a b ↔ Q a b))
    (hQ2 : ∀ a b, a ∈ L2.carrier → b ∈ L2.carrier → (ORDERS_2.le L2 a b ↔ Q a b)) :
    L1 = L2 := by
  have hC : L1.carrier = L2.carrier :=
    TARSKI.th1 fun x => (h1 x).trans (h2 x).symm
  have hR : L1.InternalRel = L2.InternalRel := by
    apply TARSKI.th1; intro p
    constructor
    · intro hp
      obtain ⟨x, y, rfl, hx1, hy1⟩ := rel_pair L1.internalRel_rel hp
      have hx2 : x ∈ L2.carrier := hC ▸ hx1
      have hy2 : y ∈ L2.carrier := hC ▸ hy1
      exact (hQ2 x y hx2 hy2).mpr ((hQ1 x y hx1 hy1).mp hp)
    · intro hp
      obtain ⟨x, y, rfl, hx2, hy2⟩ := rel_pair L2.internalRel_rel hp
      have hx1 : x ∈ L1.carrier := hC.symm ▸ hx2
      have hy1 : y ∈ L1.carrier := hC.symm ▸ hy2
      exact (hQ1 x y hx1 hy1).mpr ((hQ2 x y hx2 hy2).mp hp)
  exact relStr_eq hC hR

/-- `WAYBEL10:sch 3` (`SubrelstrEq1`) — two full `SubRelStr`s of `L` with the same
carrier predicate are equal. -/
theorem sch_SubrelstrEq1 {L S1 S2 : RelStr.{u}} (P : TarskiSet.{u} → Prop)
    (hS1 : YELLOW_0.isSubRelStr L S1) (hf1 : YELLOW_0.isFull L S1)
    (hS2 : YELLOW_0.isSubRelStr L S2) (hf2 : YELLOW_0.isFull L S2)
    (h1 : ∀ x, x ∈ S1.carrier ↔ P x)
    (h2 : ∀ x, x ∈ S2.carrier ↔ P x) :
    S1 = S2 :=
  sch_RelstrEq P (fun a b => ORDERS_2.le L a b) h1 h2
    (fun _ _ ha hb => ⟨YELLOW_0.th59 hS1, fun h => YELLOW_0.th60 hf1 h ha hb⟩)
    (fun _ _ ha hb => ⟨YELLOW_0.th59 hS2, fun h => YELLOW_0.th60 hf2 h ha hb⟩)

/-- `WAYBEL10:sch 4` (`SubrelstrEq2`) — two full `SubRelStr`s of `L` with the same
element predicate over `L` are equal. -/
theorem sch_SubrelstrEq2 {L S1 S2 : RelStr.{u}} (P : TarskiSet.{u} → Prop)
    (hS1 : YELLOW_0.isSubRelStr L S1) (hf1 : YELLOW_0.isFull L S1)
    (hS2 : YELLOW_0.isSubRelStr L S2) (hf2 : YELLOW_0.isFull L S2)
    (h1 : ∀ x, x ∈ L.carrier → (x ∈ S1.carrier ↔ P x))
    (h2 : ∀ x, x ∈ L.carrier → (x ∈ S2.carrier ↔ P x)) :
    S1 = S2 :=
  sch_SubrelstrEq1 (fun x => P x ∧ x ∈ L.carrier) hS1 hf1 hS2 hf2
    (fun x => ⟨fun hx => ⟨(h1 x (hS1.1 x hx)).mp hx, hS1.1 x hx⟩, fun ⟨hP, hxL⟩ => (h1 x hxL).mpr hP⟩)
    (fun x => ⟨fun hx => ⟨(h2 x (hS2.1 x hx)).mp hx, hS2.1 x hx⟩, fun ⟨hP, hxL⟩ => (h2 x hxL).mpr hP⟩)

/-- `WAYBEL10:1` (`Th1`) — `(R ⊆ Q ↔ R~ ⊆ Q~) ∧ (R~ ⊆ Q ↔ R ⊆ Q~)` for relations `R, Q`. -/
theorem th1 {R Q : TarskiSet.{u}} (hR : RELAT_1.isRelation R) (hQ : RELAT_1.isRelation Q) :
    (R ⊆ Q ↔ RELAT_1.converse R ⊆ RELAT_1.converse Q) ∧
    (RELAT_1.converse R ⊆ Q ↔ R ⊆ RELAT_1.converse Q) := by
  have h1 : ∀ A B, RELAT_1.isRelation A → RELAT_1.isRelation B →
      A ⊆ B → RELAT_1.converse A ⊆ RELAT_1.converse B :=
    fun _ _ _ _ h => SYSREL.th11 h
  constructor
  · exact ⟨h1 R Q hR hQ, fun h => by
      have h' := h1 _ _ (RELAT_1.converse_isRelation R) (RELAT_1.converse_isRelation Q) h
      rwa [converse_converse hR, converse_converse hQ] at h'⟩
  · exact ⟨fun h => by
      have h' := h1 _ _ (RELAT_1.converse_isRelation R) hQ h
      rwa [converse_converse hR] at h',
      fun h => by
      have h' := h1 _ _ hR (RELAT_1.converse_isRelation Q) h
      rwa [converse_converse hQ] at h'⟩

/-- `WAYBEL10:2` (`Th2`) — `SubRelStr` duality under `opp`. -/
theorem th2 (L S : RelStr.{u}) :
    (YELLOW_0.isSubRelStr L S ↔ YELLOW_0.isSubRelStr (YELLOW_7.opp L) (YELLOW_7.opp S)) ∧
    (YELLOW_0.isSubRelStr L (YELLOW_7.opp S) ↔ YELLOW_0.isSubRelStr (YELLOW_7.opp L) S) := by
  have hL : RELAT_1.isRelation L.InternalRel := fun p hp =>
    let ⟨x, y, h, _, _⟩ := rel_pair L.internalRel_rel hp; ⟨x, y, h⟩
  have hS : RELAT_1.isRelation S.InternalRel := fun p hp =>
    let ⟨x, y, h, _, _⟩ := rel_pair S.internalRel_rel hp; ⟨x, y, h⟩
  constructor
  · exact ⟨fun ⟨hc, hr⟩ => ⟨hc, (th1 hS hL).1.mp hr⟩, fun ⟨hc, hr⟩ => ⟨hc, (th1 hS hL).1.mpr hr⟩⟩
  · exact ⟨fun ⟨hc, hr⟩ => ⟨hc, (th1 hS hL).2.mp hr⟩, fun ⟨hc, hr⟩ => ⟨hc, (th1 hS hL).2.mpr hr⟩⟩

/-- `WAYBEL10:3` (`Th3`) — full `SubRelStr` duality under `opp`. -/
theorem th3 (L S : RelStr.{u}) :
    ((YELLOW_0.isSubRelStr L S ∧ YELLOW_0.isFull L S) ↔
      (YELLOW_0.isSubRelStr (YELLOW_7.opp L) (YELLOW_7.opp S) ∧ YELLOW_0.isFull (YELLOW_7.opp L) (YELLOW_7.opp S))) ∧
    ((YELLOW_0.isSubRelStr L (YELLOW_7.opp S) ∧ YELLOW_0.isFull L (YELLOW_7.opp S)) ↔
      (YELLOW_0.isSubRelStr (YELLOW_7.opp L) S ∧ YELLOW_0.isFull (YELLOW_7.opp L) S)) := by
  have hL : RELAT_1.isRelation L.InternalRel := fun p hp =>
    let ⟨x, y, h, _, _⟩ := rel_pair L.internalRel_rel hp; ⟨x, y, h⟩
  have hS : RELAT_1.isRelation S.InternalRel := fun p hp =>
    let ⟨x, y, h, _, _⟩ := rel_pair S.internalRel_rel hp; ⟨x, y, h⟩
  have hA1 : RELAT_1.converse (WELLORD1.restrict2 L.InternalRel S.carrier) =
      WELLORD1.restrict2 (RELAT_1.converse L.InternalRel) S.carrier := ORDERS_1.th83 hL
  constructor
  · constructor
    · intro ⟨hsub, hfull⟩
      refine ⟨(th2 L S).1.mp hsub, ?_⟩
      change RELAT_1.converse S.InternalRel = WELLORD1.restrict2 (RELAT_1.converse L.InternalRel) S.carrier
      rw [hfull, hA1]
    · intro ⟨hsub, hfull⟩
      refine ⟨(th2 L S).1.mpr hsub, ?_⟩
      have hc : RELAT_1.converse S.InternalRel = WELLORD1.restrict2 (RELAT_1.converse L.InternalRel) S.carrier := hfull
      have := congrArg RELAT_1.converse hc
      rw [converse_converse hS, ORDERS_1.th83 (RELAT_1.converse_isRelation L.InternalRel),
          converse_converse hL] at this
      exact this
  · constructor
    · intro ⟨hsub, hfull⟩
      refine ⟨(th2 L S).2.mp hsub, ?_⟩
      have hc : RELAT_1.converse S.InternalRel = WELLORD1.restrict2 L.InternalRel S.carrier := hfull
      have := congrArg RELAT_1.converse hc
      rw [converse_converse hS, hA1] at this
      exact this
    · intro ⟨hsub, hfull⟩
      refine ⟨(th2 L S).2.mpr hsub, ?_⟩
      have hc : S.InternalRel = WELLORD1.restrict2 (RELAT_1.converse L.InternalRel) S.carrier := hfull
      have := congrArg RELAT_1.converse hc
      rw [ORDERS_1.th83 (RELAT_1.converse_isRelation L.InternalRel),
          converse_converse hL] at this
      exact this

/-- Redefinition registration: `S opp` is a full `SubRelStr` of `L opp`. -/
theorem opp_isFullSubRelStr {L S : RelStr.{u}}
    (hS : YELLOW_0.isSubRelStr L S) (hf : YELLOW_0.isFull L S) :
    YELLOW_0.isSubRelStr (YELLOW_7.opp L) (YELLOW_7.opp S) ∧ YELLOW_0.isFull (YELLOW_7.opp L) (YELLOW_7.opp S) :=
  (th3 L S).1.mp ⟨hS, hf⟩

/-- Cluster registration: `X --> L` is `non-Empty` (all values are non-empty `RelStr`s). -/
theorem mapsTo_isNonEmpty (X : TarskiSet.{u}) {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted) :
    WAYBEL_3.isNonEmptyYielding (FUNCOP_1.mapsTo X (ORDERS_3.encodeRelStr L)) := by
  intro v hv R hR
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction X _).2).mp hv
  have hxX : x ∈ X := (FUNCOP_1.th13 X _).1 ▸ hx
  rw [FUNCOP_1.th7 hxX] at hR
  rw [← ORDERS_3.encodeRelStr_inj hR]
  exact hLne

/-- Cluster registration: existence of a monotone function `S → T` when `T` is non-empty reflexive. -/
theorem exists_monotone_function (S : RelStr.{u}) {T : RelStr.{u}}
    (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted) (hTr : ORDERS_2.isReflexive T) :
    ∃ f, FUNCT_2.isFunctionOf f S.carrier T.carrier ∧ ORDERS_3.isMonotone S T f := by
  obtain ⟨c, hc⟩ := XBOOLE_0.th7 hTne
  have hfn : FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo S.carrier c) S.carrier T.carrier := by
    refine ⟨⟨FUNCOP_1.mapsTo_isFunction S.carrier c, fun p hp => ?_⟩, ?_⟩
    · obtain ⟨x, y, rfl⟩ := (FUNCOP_1.mapsTo_isFunction S.carrier c).1 p hp
      have hx : x ∈ S.carrier := (FUNCOP_1.th13 S.carrier c).1 ▸ (RELAT_1.dom_iff _ _).mpr ⟨y, hp⟩
      have hy : y = c := by
        have h1 := FUNCT_1.apply_of_mem (FUNCOP_1.mapsTo_isFunction S.carrier c).2 hp
        rw [FUNCOP_1.th7 hx] at h1; exact h1.symm
      exact ZFMISC_1.th87.mpr ⟨hx, hy ▸ hc⟩
    · exact (FUNCT_2.def1 _ _ _).mpr ⟨fun _ => (FUNCOP_1.th13 S.carrier c).1, fun hT0 => False.elim (hTne hT0)⟩
  refine ⟨FUNCOP_1.mapsTo S.carrier c, hfn, ?_⟩
  intro x y hx hy _
  rw [FUNCOP_1.th7 hx, FUNCOP_1.th7 hy]
  exact hTr c hc

/-- Cluster registration: `projection → monotone ∧ idempotent`. -/
theorem projection_isMonotone_idempotent {L : RelStr.{u}} {p : TarskiSet.{u}}
    (hp : WAYBEL_1.isProjection L p) :
    ORDERS_3.isMonotone L L p ∧ QUANTAL1.isIdempotent p :=
  ⟨hp.2, hp.1⟩

/-- Cluster registration: `corestr f` is monotone when `f` is monotone. -/
theorem corestr_isMonotone {S T : RelStr.{u}} {f : TarskiSet.{u}}
    (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hm : ORDERS_3.isMonotone S T f) :
    ORDERS_3.isMonotone S (YELLOW_2.Image T f) (WAYBEL_1.corestr T f) := by
  intro x y hx hy hxy
  rw [WAYBEL_1.th30 hf.1.1.1]
  have hfx : FUNCT_1.apply f x ∈ (YELLOW_2.Image T f).carrier := by
    change FUNCT_1.apply f x ∈ RELAT_1.rng f
    exact (FUNCT_1.def3 hf.1.1.2).mpr ⟨x, (hf.2.1 hTne).symm ▸ hx, rfl⟩
  have hfy : FUNCT_1.apply f y ∈ (YELLOW_2.Image T f).carrier := by
    change FUNCT_1.apply f y ∈ RELAT_1.rng f
    exact (FUNCT_1.def3 hf.1.1.2).mpr ⟨y, (hf.2.1 hTne).symm ▸ hy, rfl⟩
  exact YELLOW_0.th60 (L := T) (S := YELLOW_2.Image T f) rfl (hm x y hx hy hxy) hfx hfy

/-- Cluster registration: `id L` is `sups-preserving` and `infs-preserving`. -/
theorem id_isSups_infs_preserving {L : RelStr.{u}} :
    WAYBEL_0.isSupsPreserving L L (RELAT_1.id L.carrier) ∧
    WAYBEL_0.isInfsPreserving L L (RELAT_1.id L.carrier) := by
  constructor
  · intro X hX hex
    have himg : RELAT_1.image (RELAT_1.id L.carrier) X = X := FUNCT_1.th92 hX
    rw [himg]
    have hsup_mem : YELLOW_0.sup X L ∈ L.carrier :=
      (YELLOW_0.def9 hex).1
    exact ⟨hex, by rw [FUNCT_1.th18 hsup_mem]⟩
  · intro X hX hex
    have himg : RELAT_1.image (RELAT_1.id L.carrier) X = X := FUNCT_1.th92 hX
    rw [himg]
    have hinf_mem : YELLOW_0.inf X L ∈ L.carrier :=
      (YELLOW_0.def10 hex).1
    exact ⟨hex, by rw [FUNCT_1.th18 hinf_mem]⟩

/-- `WAYBEL10:4` (`Th4`) — `id S` is a monotone function from `subrelstr S` to `L`. -/
theorem th4 {L : RelStr.{u}} {S : TarskiSet.{u}} (hS : S ⊆ L.carrier) :
    FUNCT_2.isFunctionOf (RELAT_1.id S) (YELLOW_0.subrelstr L S).carrier L.carrier ∧
    ORDERS_3.isMonotone (YELLOW_0.subrelstr L S) L (RELAT_1.id S) := by
  constructor
  · refine ⟨⟨(id_isFunctionOf S).1.1, fun p hp => ?_⟩, ?_⟩
    · obtain ⟨x, y, rfl⟩ := RELAT_1.id_isRelation S p hp
      have ⟨hx, hy⟩ := (RELAT_1.def10 S x y).mp hp
      exact ZFMISC_1.th87.mpr ⟨hx, hy ▸ hS x hx⟩
    · exact (FUNCT_2.def1 (RELAT_1.id S) S L.carrier).mpr
        ⟨fun _ => RELAT_1.id_dom S, fun hL0 => by
          apply TARSKI.th1; intro x
          constructor
          · intro hx
            obtain ⟨a, b, rfl⟩ := RELAT_1.id_isRelation S x hx
            exact False.elim ((XBOOLE_0.empty_iff a).mp (hL0 ▸ hS a ((RELAT_1.def10 S a b).mp hx).1))
          · intro hx; exact False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩
  · intro x y hx hy hxy
    have hxS : x ∈ S := hx
    have hyS : y ∈ S := hy
    rw [FUNCT_1.th18 hxS, FUNCT_1.th18 hyS]
    exact YELLOW_0.th59 (YELLOW_0.th56 hS).1 hxy

/-- Cluster registration: existence of a `sups-preserving infs-preserving closure kernel one-to-one`
function `L → L` for non-empty reflexive `L`. -/
theorem exists_special_endomorphism {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted) (hLr : ORDERS_2.isReflexive L) :
    ∃ f, FUNCT_2.isFunctionOf f L.carrier L.carrier ∧
      WAYBEL_0.isSupsPreserving L L f ∧
      WAYBEL_0.isInfsPreserving L L f ∧
      WAYBEL_1.isClosure L f ∧
      WAYBEL_1.isKernel L f ∧
      FUNCT_1.isOneToOne f :=
  ⟨RELAT_1.id L.carrier, id_isFunctionOf L.carrier,
   id_isSups_infs_preserving.1, id_isSups_infs_preserving.2,
   WAYBEL_1.id_isClosure hLne hLr, WAYBEL_1.id_isKernel hLne hLr,
   FUNCT_1.id_isOneToOne L.carrier⟩

/-- `WAYBEL10:5` (`Th5`) — for a closure operator `c` on `L`, `x ≤ c.x`. -/
theorem th5 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    {c x : TarskiSet.{u}} (hc : FUNCT_2.isFunctionOf c L.carrier L.carrier)
    (hclo : WAYBEL_1.isClosure L c) (hx : x ∈ L.carrier) :
    ORDERS_2.le L x (FUNCT_1.apply c x) := by
  have h := (YELLOW_2.th9 hLne (id_isFunctionOf L.carrier) hc).mp hclo.2 x hx
  rwa [FUNCT_1.th18 hx] at h

/-- `WAYBEL10:6` (`Th6`) — restriction `f|R` equals `f|R.carrier` and agrees with `f` on `R.carrier`. -/
theorem th6 {S T R : RelStr.{u}}
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    RELAT_1.restrict f R.carrier = RELAT_1.restrict f R.carrier ∧
    ∀ x, x ∈ R.carrier → FUNCT_1.apply (RELAT_1.restrict f R.carrier) x = FUNCT_1.apply f x :=
  ⟨rfl, fun _ hx => FUNCT_1.th49 hf.1.1.2 hx⟩

/-- `WAYBEL10:7` (`Th7`) — if `f` is one-to-one, then `f|R` is one-to-one. -/
theorem th7 {f X : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h11 : FUNCT_1.isOneToOne f) :
    FUNCT_1.isOneToOne (RELAT_1.restrict f X) :=
  FUNCT_1.th52 hf.2 h11

/-- Cluster registration: `f|R` is monotone when `f` is monotone. -/
theorem restrict_isMonotone {S T R : RelStr.{u}} (hR : YELLOW_0.isSubRelStr S R)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hm : ORDERS_3.isMonotone S T f) :
    ORDERS_3.isMonotone R T (RELAT_1.restrict f R.carrier) := by
  intro x y hx hy hxy
  rw [FUNCT_1.th49 hf.1.1.2 hx, FUNCT_1.th49 hf.1.1.2 hy]
  exact hm x y (hR.1 x hx) (hR.1 y hy) (YELLOW_0.th59 hR hxy)

/-- `WAYBEL10:8` (`Th8`) — for one-to-one `f : S → T` and `g = f"`,
`g | Image(f|R)` is a function `Image(f|R) → R` and equals `(f|R)"`. -/
theorem th8 {S T R : RelStr.{u}}
    (hRne : ¬ STRUCT_0.isEmpty R.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hR : YELLOW_0.isSubRelStr S R)
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (h11 : FUNCT_1.isOneToOne f) (hg : g = FUNCT_1.inv f) :
    FUNCT_2.isFunctionOf (RELAT_1.restrict g (YELLOW_2.Image T (RELAT_1.restrict f R.carrier)).carrier)
      (YELLOW_2.Image T (RELAT_1.restrict f R.carrier)).carrier R.carrier ∧
    RELAT_1.restrict g (YELLOW_2.Image T (RELAT_1.restrict f R.carrier)).carrier =
      FUNCT_1.inv (RELAT_1.restrict f R.carrier) := by
  have hdom_f : RELAT_1.dom f = S.carrier := hf.2.1 hTne
  have hfr_fn : FUNCT_1.isFunction (RELAT_1.restrict f R.carrier) :=
    FUNCT_1.restrict_isFunction hf.1.1
  have hfr_11 : FUNCT_1.isOneToOne (RELAT_1.restrict f R.carrier) := th7 hf.1.1 h11
  have hfr_dom : RELAT_1.dom (RELAT_1.restrict f R.carrier) = R.carrier := by
    rw [RELAT_1.th61, hdom_f, XBOOLE_0.inter_comm]
    exact XBOOLE_1.th28 hR.1
  have hinv_eq : RELAT_1.restrict g (YELLOW_2.Image T (RELAT_1.restrict f R.carrier)).carrier =
      FUNCT_1.inv (RELAT_1.restrict f R.carrier) := by
    subst hg
    have hinv_f := FUNCT_1.th33 h11
    have hinv_fr := FUNCT_1.th33 hfr_11
    have hrng_sub : RELAT_1.rng (RELAT_1.restrict f R.carrier) ⊆ RELAT_1.rng f :=
      (RELAT_1.th11 RELAT_1.th59).2
    have hdom_lhs : RELAT_1.dom (RELAT_1.restrict (FUNCT_1.inv f) (RELAT_1.rng (RELAT_1.restrict f R.carrier))) =
        RELAT_1.rng (RELAT_1.restrict f R.carrier) := by
      rw [RELAT_1.th61, ← hinv_f.1, XBOOLE_0.inter_comm]
      exact XBOOLE_1.th28 hrng_sub
    refine FUNCT_1.th2 (FUNCT_1.restrict_isFunction (FUNCT_1.inv_isFunction hf.1.1 h11))
      (FUNCT_1.inv_isFunction hfr_fn hfr_11) (hdom_lhs.trans hinv_fr.1) fun y hy => ?_
    have hyR : y ∈ RELAT_1.rng (RELAT_1.restrict f R.carrier) := hdom_lhs ▸ hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hfr_fn.2).mp hyR
    have hxR : x ∈ R.carrier := hfr_dom ▸ hx
    have hxS : x ∈ RELAT_1.dom f := hdom_f.symm ▸ hR.1 x hxR
    change FUNCT_1.apply (RELAT_1.restrict (FUNCT_1.inv f) (RELAT_1.rng (RELAT_1.restrict f R.carrier))) _ = _
    rw [FUNCT_1.th49 (FUNCT_1.inv_isFunction hf.1.1 h11).2 hyR,
        FUNCT_1.th49 hf.1.1.2 hxR,
        (FUNCT_1.th34 hf.1.1 h11 hxS).1]
    have h1 := (FUNCT_1.th34 hfr_fn hfr_11 hx).1
    rw [FUNCT_1.th49 hf.1.1.2 hxR] at h1
    exact h1.symm
  refine ⟨?_, hinv_eq⟩
  rw [hinv_eq]
  have hinv_fr := FUNCT_1.th33 hfr_11
  refine ⟨⟨FUNCT_1.inv_isFunction hfr_fn hfr_11, fun p hp => ?_⟩, ?_⟩
  · obtain ⟨y, x, rfl⟩ := (FUNCT_1.inv_isFunction hfr_fn hfr_11).1 p hp
    have hy_mem : y ∈ RELAT_1.rng (RELAT_1.restrict f R.carrier) :=
      hinv_fr.1.symm ▸ (RELAT_1.dom_iff _ _).mpr ⟨x, hp⟩
    exact ZFMISC_1.th87.mpr ⟨hy_mem,
      hfr_dom ▸ hinv_fr.2 ▸ (RELAT_1.rng_iff _ _).mpr ⟨y, hp⟩⟩
  · exact (FUNCT_2.def1 _ _ R.carrier).mpr
      ⟨fun _ => hinv_fr.1.symm, fun hR0 => False.elim (hRne hR0)⟩

/-! ## The Lattice of Closure Operators (`MonMaps_isNonEmpty`, `Th9`, `ClOpers` `Def1`, `Th10`–`Th14`) -/

/-- Cluster registration: `MonMaps(S, T)` is non-empty when `T` is non-empty reflexive. -/
theorem MonMaps_isNonEmpty (S : RelStr.{u}) {T : RelStr.{u}}
    (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted) (hTr : ORDERS_2.isReflexive T) :
    ¬ STRUCT_0.isEmpty (YELLOW_1.MonMaps S T).toOneSorted := by
  obtain ⟨f, hf, hm⟩ := exists_monotone_function S hTne hTr
  have hf_mem : f ∈ (YELLOW_1.MonMaps S T).carrier :=
    ((YELLOW_1.def6 S T).2.2 f).mpr ⟨FUNCT_2.th8 hf (fun h => False.elim (hTne h)), hm⟩
  intro he
  exact (XBOOLE_0.empty_iff f).mp (he ▸ hf_mem)

/-- `WAYBEL10:9` (`Th9`) — `x ∈ (MonMaps(S, T)).carrier` iff `x` is a monotone function `S → T`. -/
theorem th9 (S : RelStr.{u}) {T : RelStr.{u}} (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted) (x : TarskiSet.{u}) :
    x ∈ (YELLOW_1.MonMaps S T).carrier ↔
      FUNCT_2.isFunctionOf x S.carrier T.carrier ∧ ORDERS_3.isMonotone S T x := by
  rw [(YELLOW_1.def6 S T).2.2 x]
  constructor
  · intro ⟨hF, hm⟩
    obtain ⟨f, hf, rfl, hdom, hrng⟩ := (FUNCT_2.def2 S.carrier T.carrier x).mp hF
    refine ⟨⟨⟨hf, fun p hp => ?_⟩, (FUNCT_2.def1 x S.carrier T.carrier).mpr ⟨fun _ => hdom, fun h => False.elim (hTne h)⟩⟩, hm⟩
    obtain ⟨a, b, rfl⟩ := hf.1 p hp
    exact ZFMISC_1.th87.mpr ⟨hdom ▸ (RELAT_1.dom_iff _ _).mpr ⟨b, hp⟩, hrng b ((RELAT_1.rng_iff _ _).mpr ⟨a, hp⟩)⟩
  · intro ⟨hfn, hm⟩
    exact ⟨FUNCT_2.th8 hfn (fun h => False.elim (hTne h)), hm⟩

/-- `WAYBEL10:def 1` (`ClOpers L`) — the full subposet of `MonMaps(L, L)` consisting of
all closure operators on `L`. -/
noncomputable def ClOpers (L : RelStr.{u}) : RelStr.{u} :=
  YELLOW_0.subrelstr (YELLOW_1.MonMaps L L)
    (AXIOMS.sep (YELLOW_1.MonMaps L L).carrier (fun f => WAYBEL_1.isClosure L f))

/-- Characterization of `ClOpers L` (`WAYBEL10:def 1`). -/
theorem def1 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLr : ORDERS_2.isReflexive L) :
    ¬ STRUCT_0.isEmpty (ClOpers L).toOneSorted ∧
    YELLOW_0.isSubRelStr (YELLOW_1.MonMaps L L) (ClOpers L) ∧
    YELLOW_0.isFull (YELLOW_1.MonMaps L L) (ClOpers L) ∧
    ∀ f, FUNCT_2.isFunctionOf f L.carrier L.carrier →
      (f ∈ (ClOpers L).carrier ↔ WAYBEL_1.isClosure L f) := by
  have hsub : AXIOMS.sep (YELLOW_1.MonMaps L L).carrier (fun f => WAYBEL_1.isClosure L f) ⊆
      (YELLOW_1.MonMaps L L).carrier :=
    fun x hx => ((AXIOMS.sep_iff _ _ x).mp hx).1
  have hid_mem : RELAT_1.id L.carrier ∈ (ClOpers L).carrier := by
    change RELAT_1.id L.carrier ∈ AXIOMS.sep (YELLOW_1.MonMaps L L).carrier _
    exact (AXIOMS.sep_iff _ _ _).mpr
      ⟨(th9 L hLne _).mpr ⟨id_isFunctionOf L.carrier, YELLOW_2.th11 L⟩,
       WAYBEL_1.id_isClosure hLne hLr⟩
  refine ⟨fun he => (XBOOLE_0.empty_iff _).mp (he ▸ hid_mem),
          (YELLOW_0.th56 hsub).1, (YELLOW_0.th56 hsub).2, fun f hf => ?_⟩
  change f ∈ AXIOMS.sep (YELLOW_1.MonMaps L L).carrier _ ↔ WAYBEL_1.isClosure L f
  rw [AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun hclo => ⟨(th9 L hLne f).mpr ⟨hf, hclo.1.2⟩, hclo⟩⟩

/-- Uniqueness of `ClOpers L` (`WAYBEL10:def 1`). -/
theorem ClOpers_uniq {L S : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLr : ORDERS_2.isReflexive L)
    (hsub : YELLOW_0.isSubRelStr (YELLOW_1.MonMaps L L) S)
    (hfull : YELLOW_0.isFull (YELLOW_1.MonMaps L L) S)
    (hmem : ∀ f, FUNCT_2.isFunctionOf f L.carrier L.carrier → (f ∈ S.carrier ↔ WAYBEL_1.isClosure L f)) :
    S = ClOpers L := by
  have hD := def1 hLne hLr
  refine YELLOW_0.th57 hfull hD.2.2.1 (TARSKI.th1 fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
  · have hxm := (th9 L hLne x).mp (hsub.1 x hx)
    exact (hD.2.2.2 x hxm.1).mpr ((hmem x hxm.1).mp hx)
  · have hxm := (th9 L hLne x).mp (hD.2.1.1 x hx)
    exact (hmem x hxm.1).mpr ((hD.2.2.2 x hxm.1).mp hx)

/-- `WAYBEL10:10` (`Th10`) — `x ∈ (ClOpers L).carrier` iff `x` is a closure operator `L → L`. -/
theorem th10 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLr : ORDERS_2.isReflexive L) (x : TarskiSet.{u}) :
    x ∈ (ClOpers L).carrier ↔
      FUNCT_2.isFunctionOf x L.carrier L.carrier ∧ WAYBEL_1.isClosure L x := by
  have hD := def1 hLne hLr
  constructor
  · intro hx
    have hxm := (th9 L hLne x).mp (hD.2.1.1 x hx)
    exact ⟨hxm.1, (hD.2.2.2 x hxm.1).mp hx⟩
  · intro ⟨hfn, hclo⟩
    exact (hD.2.2.2 x hfn).mpr hclo

/-- `WAYBEL10:11` (`Th11`) — in `L |^ X`, `f ≤ g` as elements of `L |^ X` iff `f ≤ g` pointwise (`YELLOW_2.funcLe`). -/
theorem th11 {X : TarskiSet.{u}} {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X L.carrier) (hg : FUNCT_2.isFunctionOf g X L.carrier) :
    ORDERS_2.le (YELLOW_1.powerRelStr X L) f g ↔ YELLOW_2.funcLe X L f g := by
  have hfx : f ∈ (YELLOW_1.powerRelStr X L).carrier :=
    YELLOW_1.th28 X L ▸ FUNCT_2.th8 hf (fun h => False.elim (hLne h))
  have hgx : g ∈ (YELLOW_1.powerRelStr X L).carrier :=
    YELLOW_1.th28 X L ▸ FUNCT_2.th8 hg (fun h => False.elim (hLne h))
  unfold YELLOW_1.powerRelStr at hfx hgx ⊢
  rw [YELLOW_1.product_carrier] at hfx hgx
  have hdef4 := YELLOW_1.def4 hfx hgx
  constructor
  · intro hle j hj
    obtain ⟨f', g', _, _, rfl, rfl, hall⟩ := hdef4.mp hle
    obtain ⟨R, hR, ha, hb, hleR⟩ := hall j hj
    rw [FUNCOP_1.th7 hj] at hR
    have hLR : L = R := ORDERS_3.encodeRelStr_inj hR
    rw [← hLR] at ha hb hleR
    exact ⟨FUNCT_1.apply f' j, FUNCT_1.apply g' j, ha, hb, rfl, rfl, hleR⟩
  · intro hfl
    refine hdef4.mpr ⟨f, g, hf.1.1, hg.1.1, rfl, rfl, fun i hi => ?_⟩
    obtain ⟨a, b, ha, hb, hae, hbe, hle⟩ := hfl i hi
    exact ⟨L, FUNCOP_1.th7 hi, hae ▸ ha, hbe ▸ hb, hae ▸ hbe ▸ hle⟩

/-- `WAYBEL10:12` (`Th12`) — in `ClOpers L`, `c1 ≤ c2` iff `c1 ≤ c2` pointwise (`YELLOW_2.funcLe`). -/
theorem th12 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLr : ORDERS_2.isReflexive L)
    {c1 c2 : TarskiSet.{u}}
    (hc1 : c1 ∈ (ClOpers L).carrier) (hc2 : c2 ∈ (ClOpers L).carrier) :
    ORDERS_2.le (ClOpers L) c1 c2 ↔ YELLOW_2.funcLe L.carrier L c1 c2 := by
  have hD := def1 hLne hLr
  have hM := YELLOW_1.def6 L L
  have hfn1 := ((th10 hLne hLr c1).mp hc1).1
  have hfn2 := ((th10 hLne hLr c2).mp hc2).1
  rw [← th11 hLne hfn1 hfn2]
  constructor
  · intro h
    exact YELLOW_0.th59 hM.1 (YELLOW_0.th59 hD.2.1 h)
  · intro h
    exact YELLOW_0.th60 hD.2.2.1 (YELLOW_0.th60 hM.2.1 h (hD.2.1.1 c1 hc1) (hD.2.1.1 c2 hc2)) hc1 hc2

/-- `WAYBEL10:13` (`Th13`) — for full `SubRelStr`s `S1, S2` of `L`,
`S1.carrier ⊆ S2.carrier` implies `S1 is SubRelStr of S2`. -/
theorem th13 {L S1 S2 : RelStr.{u}}
    (hf1 : YELLOW_0.isFull L S1) (hf2 : YELLOW_0.isFull L S2)
    (hsub : S1.carrier ⊆ S2.carrier) :
    YELLOW_0.isSubRelStr S2 S1 := by
  refine ⟨hsub, fun p hp => ?_⟩
  rw [hf1] at hp
  rw [hf2]
  exact (XBOOLE_0.def4 _ _ p).mpr ⟨((XBOOLE_0.def4 _ _ p).mp hp).1,
    ZFMISC_1.th96 hsub hsub p ((XBOOLE_0.def4 _ _ p).mp hp).2⟩

/-- `WAYBEL10:14` (`Th14`) — for closure operators `c1, c2` on a poset `L`,
`c1 ≤ c2` iff `Image c2` is a `SubRelStr` of `Image c1`. -/
theorem th14 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) {c1 c2 : TarskiSet.{u}}
    (hc1 : FUNCT_2.isFunctionOf c1 L.carrier L.carrier)
    (hc2 : FUNCT_2.isFunctionOf c2 L.carrier L.carrier)
    (hclo1 : WAYBEL_1.isClosure L c1) (hclo2 : WAYBEL_1.isClosure L c2) :
    YELLOW_2.funcLe L.carrier L c1 c2 ↔
      YELLOW_0.isSubRelStr (YELLOW_2.Image L c1) (YELLOW_2.Image L c2) := by
  have hdom1 : RELAT_1.dom c1 = L.carrier := hc1.2.1 hLne
  have hdom2 : RELAT_1.dom c2 = L.carrier := hc2.2.1 hLne
  constructor
  · intro hle
    refine th13 (L := L) rfl rfl fun y hy => ?_
    change y ∈ RELAT_1.rng c1
    change y ∈ RELAT_1.rng c2 at hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hc2.1.1.2).mp hy
    have hxL : x ∈ L.carrier := hdom2 ▸ hx
    have hc2x : FUNCT_1.apply c2 x ∈ L.carrier := FUNCT_2.th5 hc2 hLne hxL
    have h1 : ORDERS_2.le L (FUNCT_1.apply c2 x) (FUNCT_1.apply c1 (FUNCT_1.apply c2 x)) :=
      th5 hLne hc1 hclo1 hc2x
    have h2 : ORDERS_2.le L (FUNCT_1.apply c1 (FUNCT_1.apply c2 x)) (FUNCT_1.apply c2 (FUNCT_1.apply c2 x)) :=
      (YELLOW_2.th9 hLne hc1 hc2).mp hle (FUNCT_1.apply c2 x) hc2x
    have hidem : FUNCT_1.apply c2 (FUNCT_1.apply c2 x) = FUNCT_1.apply c2 x :=
      WAYBEL_1.lm2 hLne hc2 hclo2.1.1 ((FUNCT_1.def3 hc2.1.1.2).mpr ⟨x, hx, rfl⟩)
    rw [hidem] at h2
    have heq := hP.2.2 _ _ hc2x (FUNCT_2.th5 hc1 hLne hc2x) h1 h2
    rw [heq]
    exact (FUNCT_1.def3 hc1.1.1.2).mpr ⟨FUNCT_1.apply c2 x, hdom1.symm ▸ hc2x, rfl⟩
  · intro hsub
    refine (YELLOW_2.th9 hLne hc1 hc2).mpr fun x hx => ?_
    have hc2x_rng : FUNCT_1.apply c2 x ∈ RELAT_1.rng c2 :=
      (FUNCT_1.def3 hc2.1.1.2).mpr ⟨x, hdom2.symm ▸ hx, rfl⟩
    have hc2x_rng1 : FUNCT_1.apply c2 x ∈ RELAT_1.rng c1 := hsub.1 _ hc2x_rng
    have hc2x_L : FUNCT_1.apply c2 x ∈ L.carrier := FUNCT_2.th5 hc2 hLne hx
    have hxc2x : ORDERS_2.le L x (FUNCT_1.apply c2 x) := th5 hLne hc2 hclo2 hx
    have hmon := hclo1.1.2 x (FUNCT_1.apply c2 x) hx hc2x_L hxc2x
    rwa [WAYBEL_1.lm2 hLne hc1 hclo1.1.1 hc2x_rng1] at hmon

/-! ## The Lattice of Closure Systems (`Sub` `Def2`, `Th15`, `ClosureSystems` `Def3`, `Th16`–`Th17`) -/

/-- Carrier of `Sub L`: encodings `ORDERS_3.encodeRelStr R` of all `SubRelStr`s of `L`. -/
noncomputable def SubCarrier (L : RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (ZFMISC_1.bool L.carrier) (ZFMISC_1.bool L.InternalRel))
    (fun p => ∃ R : RelStr.{u}, p = ORDERS_3.encodeRelStr R ∧ YELLOW_0.isSubRelStr L R)

private theorem SubCarrier_iff {L : RelStr.{u}} (x : TarskiSet.{u}) :
    x ∈ SubCarrier L ↔ ∃ R : RelStr.{u}, x = ORDERS_3.encodeRelStr R ∧ YELLOW_0.isSubRelStr L R := by
  unfold SubCarrier
  rw [AXIOMS.sep_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨R, rfl, hsub⟩
    refine ⟨ZFMISC_1.th87.mpr ⟨(ZFMISC_1.def1 L.carrier R.carrier).mpr hsub.1,
      (ZFMISC_1.def1 L.InternalRel R.InternalRel).mpr hsub.2⟩, R, rfl, hsub⟩

/-- `WAYBEL10:def 2` (`Sub L`) — the poset of all `SubRelStr`s of `L` ordered by
the substructure relation. -/
noncomputable def Sub (L : RelStr.{u}) : RelStr.{u} where
  carrier := SubCarrier L
  InternalRel := AXIOMS.sep (ZFMISC_1.product (SubCarrier L) (SubCarrier L))
    (fun p => ∃ A B : RelStr.{u},
      p = TARSKI.pair (ORDERS_3.encodeRelStr A) (ORDERS_3.encodeRelStr B) ∧
      YELLOW_0.isSubRelStr B A)
  internalRel_rel := fun p hp => ((AXIOMS.sep_iff _ _ p).mp hp).1

/-- Characterization of `Sub L` (`WAYBEL10:def 2`). -/
theorem def2 (L : RelStr.{u}) :
    ¬ STRUCT_0.isEmpty (Sub L).toOneSorted ∧
    (∀ x, x ∈ (Sub L).carrier ↔ ∃ R : RelStr.{u}, x = ORDERS_3.encodeRelStr R ∧ YELLOW_0.isSubRelStr L R) ∧
    (∀ a b, a ∈ (Sub L).carrier → b ∈ (Sub L).carrier →
      (ORDERS_2.le (Sub L) a b ↔
        ∃ A B : RelStr.{u}, a = ORDERS_3.encodeRelStr A ∧ b = ORDERS_3.encodeRelStr B ∧
          YELLOW_0.isSubRelStr B A)) := by
  have hne : ¬ STRUCT_0.isEmpty (Sub L).toOneSorted := by
    intro he
    have h0 : ORDERS_3.encodeRelStr (YELLOW_0.subrelstr L (∅ : TarskiSet.{u})) ∈ (Sub L).carrier :=
      (SubCarrier_iff _).mpr ⟨YELLOW_0.subrelstr L ∅, rfl, (YELLOW_0.th56 XBOOLE_1.th2).1⟩
    exact (XBOOLE_0.empty_iff _).mp (he ▸ h0)
  refine ⟨hne, fun x => SubCarrier_iff x, fun a b ha hb => ?_⟩
  change TARSKI.pair a b ∈ AXIOMS.sep _ _ ↔ _
  rw [AXIOMS.sep_iff]
  constructor
  · rintro ⟨_, A, B, hp, hsub⟩
    obtain ⟨rfl, rfl⟩ := TARSKI.pair_inj.mp hp
    exact ⟨A, B, rfl, rfl, hsub⟩
  · rintro ⟨A, B, rfl, rfl, hsub⟩
    exact ⟨ZFMISC_1.th87.mpr ⟨ha, hb⟩, A, B, rfl, hsub⟩

/-- `WAYBEL10:15` (`Th15`) — for `A, B : SubRelStr of L`,
`encodeRelStr A ≤ encodeRelStr B` in `Sub L` iff `A is SubRelStr of B`. -/
theorem th15 {L A B : RelStr.{u}}
    (hA : YELLOW_0.isSubRelStr L A) (hB : YELLOW_0.isSubRelStr L B) :
    ORDERS_2.le (Sub L) (ORDERS_3.encodeRelStr A) (ORDERS_3.encodeRelStr B) ↔
      YELLOW_0.isSubRelStr B A := by
  have hD := def2 L
  have hAm : ORDERS_3.encodeRelStr A ∈ (Sub L).carrier := (hD.2.1 _).mpr ⟨A, rfl, hA⟩
  have hBm : ORDERS_3.encodeRelStr B ∈ (Sub L).carrier := (hD.2.1 _).mpr ⟨B, rfl, hB⟩
  rw [hD.2.2 _ _ hAm hBm]
  constructor
  · rintro ⟨A', B', h1, h2, hsub⟩
    rw [ORDERS_3.encodeRelStr_inj h1, ORDERS_3.encodeRelStr_inj h2]
    exact hsub
  · intro hsub
    exact ⟨A, B, rfl, rfl, hsub⟩

/-- Cluster registration: `Sub L` is reflexive, antisymmetric, and transitive. -/
theorem Sub_isPoset (L : RelStr.{u}) : ORDERS_2.isPoset (Sub L) := by
  have hD := def2 L
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨A, rfl, hA⟩ := (hD.2.1 x).mp hx
    exact (th15 hA hA).mpr ⟨fun _ h => h, fun _ h => h⟩
  · intro x y z hx hy hz hxy hyz
    obtain ⟨A, rfl, hA⟩ := (hD.2.1 x).mp hx
    obtain ⟨B, rfl, hB⟩ := (hD.2.1 y).mp hy
    obtain ⟨C, rfl, hC⟩ := (hD.2.1 z).mp hz
    have hAB := (th15 hA hB).mp hxy
    have hBC := (th15 hB hC).mp hyz
    exact (th15 hA hC).mpr ⟨fun w hw => hBC.1 w (hAB.1 w hw), fun w hw => hBC.2 w (hAB.2 w hw)⟩
  · intro x y hx hy hxy hyx
    obtain ⟨A, rfl, hA⟩ := (hD.2.1 x).mp hx
    obtain ⟨B, rfl, hB⟩ := (hD.2.1 y).mp hy
    have hAB := (th15 hA hB).mp hxy
    have hBA := (th15 hB hA).mp hyx
    have heq : A = B := relStr_eq (XBOOLE_0.def10.mpr ⟨hAB.1, hBA.1⟩) (XBOOLE_0.def10.mpr ⟨hAB.2, hBA.2⟩)
    rw [heq]

/-- Cluster registration: `Sub L` is a complete lattice. -/
theorem Sub_isComplete (L : RelStr.{u}) : LATTICE3.isCompletePoset (Sub L) := by
  have hD := def2 L
  have hP := Sub_isPoset L
  refine YELLOW_0.th53 fun X hX => ?_
  let Y := AXIOMS.sep L.carrier (fun z => ∃ R : RelStr.{u}, ORDERS_3.encodeRelStr R ∈ X ∧ z ∈ R.carrier)
  let S := AXIOMS.sep L.InternalRel (fun p => ∃ R : RelStr.{u}, ORDERS_3.encodeRelStr R ∈ X ∧ p ∈ R.InternalRel)
  have hYsub : Y ⊆ L.carrier := fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1
  have hSsub : S ⊆ L.InternalRel := fun p hp => ((AXIOMS.sep_iff _ _ p).mp hp).1
  have hSrel : S ⊆ ZFMISC_1.product Y Y := fun p hp => by
    obtain ⟨hpL, R, hRX, hpR⟩ := (AXIOMS.sep_iff _ _ p).mp hp
    obtain ⟨x, y, rfl, hx, hy⟩ := rel_pair R.internalRel_rel hpR
    have hRsub : YELLOW_0.isSubRelStr L R := by
      obtain ⟨R', hEq, hsub⟩ := (hD.2.1 _).mp (hX _ hRX)
      exact ORDERS_3.encodeRelStr_inj hEq ▸ hsub
    exact ZFMISC_1.th87.mpr
      ⟨(AXIOMS.sep_iff _ _ x).mpr ⟨hRsub.1 x hx, R, hRX, hx⟩,
       (AXIOMS.sep_iff _ _ y).mpr ⟨hRsub.1 y hy, R, hRX, hy⟩⟩
  let A : RelStr.{u} := ⟨⟨Y⟩, S, hSrel⟩
  have hAsub : YELLOW_0.isSubRelStr L A := ⟨hYsub, hSsub⟩
  have hAmem : ORDERS_3.encodeRelStr A ∈ (Sub L).carrier := (hD.2.1 _).mpr ⟨A, rfl, hAsub⟩
  refine (YELLOW_0.th15 hP.2.2 X).mpr ⟨ORDERS_3.encodeRelStr A, hAmem, ?_, ?_⟩
  · intro b hb hbX
    obtain ⟨R, rfl, hRsub⟩ := (hD.2.1 b).mp hb
    exact (th15 hRsub hAsub).mpr
      ⟨fun z hz => (AXIOMS.sep_iff _ _ z).mpr ⟨hRsub.1 z hz, R, hbX, hz⟩,
       fun p hp => (AXIOMS.sep_iff _ _ p).mpr ⟨hRsub.2 p hp, R, hbX, hp⟩⟩
  · intro b hb hXb
    obtain ⟨B, rfl, hBsub⟩ := (hD.2.1 b).mp hb
    refine (th15 hAsub hBsub).mpr ⟨fun z hz => ?_, fun p hp => ?_⟩
    · obtain ⟨_, R, hRX, hzR⟩ := (AXIOMS.sep_iff _ _ z).mp hz
      have hRmem := hX _ hRX
      have hRsub : YELLOW_0.isSubRelStr L R := by
        obtain ⟨R', hEq, hsub⟩ := (hD.2.1 _).mp hRmem
        exact ORDERS_3.encodeRelStr_inj hEq ▸ hsub
      exact ((th15 hRsub hBsub).mp (hXb _ hRmem hRX)).1 z hzR
    · obtain ⟨_, R, hRX, hpR⟩ := (AXIOMS.sep_iff _ _ p).mp hp
      have hRmem := hX _ hRX
      have hRsub : YELLOW_0.isSubRelStr L R := by
        obtain ⟨R', hEq, hsub⟩ := (hD.2.1 _).mp hRmem
        exact ORDERS_3.encodeRelStr_inj hEq ▸ hsub
      exact ((th15 hRsub hBsub).mp (hXb _ hRmem hRX)).2 p hpR

/-- Cluster registration: an `infs-inheriting` `SubRelStr` of a complete lattice is non-empty. -/
theorem infsInheriting_isNonEmpty {L S : RelStr.{u}}
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    (hinf : YELLOW_0.isInfsInheriting L S) :
    ¬ STRUCT_0.isEmpty S.toOneSorted := by
  have hex := (YELLOW_0.th17 hC hP.2.2 (∅ : TarskiSet.{u})).2
  have hm := hinf ∅ XBOOLE_1.th2 hex
  intro he
  exact (XBOOLE_0.empty_iff _).mp (he ▸ hm)

/-- Cluster registration: a `sups-inheriting` `SubRelStr` of a complete lattice is non-empty. -/
theorem supsInheriting_isNonEmpty {L S : RelStr.{u}}
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    (hsup : YELLOW_0.isSupsInheriting L S) :
    ¬ STRUCT_0.isEmpty S.toOneSorted := by
  have hex := (YELLOW_0.th17 hC hP.2.2 (∅ : TarskiSet.{u})).1
  have hm := hsup ∅ XBOOLE_1.th2 hex
  intro he
  exact (XBOOLE_0.empty_iff _).mp (he ▸ hm)

/-- `WAYBEL10:mode 1` (`System of L`) — a full `SubRelStr` of `L`. -/
def isSystem (L S : RelStr.{u}) : Prop :=
  YELLOW_0.isSubRelStr L S ∧ YELLOW_0.isFull L S

/-- Synonym: a `closure System of L` is an `infs-inheriting` full `SubRelStr` of `L`. -/
def isClosureSystem (L S : RelStr.{u}) : Prop :=
  isSystem L S ∧ YELLOW_0.isInfsInheriting L S

/-- Cluster registration: `subrelstr L.carrier` is both `infs-inheriting` and `sups-inheriting`. -/
theorem subrelstr_univ_infs_sups (L : RelStr.{u}) :
    YELLOW_0.isInfsInheriting L (YELLOW_0.subrelstr L L.carrier) ∧
    YELLOW_0.isSupsInheriting L (YELLOW_0.subrelstr L L.carrier) :=
  ⟨fun _ _ hex => (YELLOW_0.def10 hex).1, fun _ _ hex => (YELLOW_0.def9 hex).1⟩

/-- `WAYBEL10:def 3` (`ClosureSystems L`) — the full `SubRelStr` of `Sub L` consisting
of all closure systems (infs-inheriting full substructures) of `L`. -/
noncomputable def ClosureSystems (L : RelStr.{u}) : RelStr.{u} :=
  YELLOW_0.subrelstr (Sub L)
    (AXIOMS.sep (Sub L).carrier (fun x =>
      ∃ R : RelStr.{u}, x = ORDERS_3.encodeRelStr R ∧ isClosureSystem L R))

/-- Characterization of `ClosureSystems L` (`WAYBEL10:def 3`). -/
theorem def3 (L : RelStr.{u}) :
    ¬ STRUCT_0.isEmpty (ClosureSystems L).toOneSorted ∧
    YELLOW_0.isSubRelStr (Sub L) (ClosureSystems L) ∧
    YELLOW_0.isFull (Sub L) (ClosureSystems L) ∧
    ∀ R : RelStr.{u}, YELLOW_0.isSubRelStr L R →
      (ORDERS_3.encodeRelStr R ∈ (ClosureSystems L).carrier ↔
        YELLOW_0.isInfsInheriting L R ∧ YELLOW_0.isFull L R) := by
  have hD2 := def2 L
  have hsub : AXIOMS.sep (Sub L).carrier
      (fun x => ∃ R : RelStr.{u}, x = ORDERS_3.encodeRelStr R ∧ isClosureSystem L R) ⊆
      (Sub L).carrier :=
    fun x hx => ((AXIOMS.sep_iff _ _ x).mp hx).1
  have htop : ORDERS_3.encodeRelStr (YELLOW_0.subrelstr L L.carrier) ∈ (ClosureSystems L).carrier := by
    change _ ∈ AXIOMS.sep (Sub L).carrier _
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨(hD2.2.1 _).mpr ⟨_, rfl, (YELLOW_0.th56 (fun _ h => h)).1⟩,
      YELLOW_0.subrelstr L L.carrier, rfl, ⟨YELLOW_0.th56 (fun _ h => h), (subrelstr_univ_infs_sups L).1⟩⟩
  refine ⟨fun he => (XBOOLE_0.empty_iff _).mp (he ▸ htop),
          (YELLOW_0.th56 hsub).1, (YELLOW_0.th56 hsub).2, fun R hR => ?_⟩
  change ORDERS_3.encodeRelStr R ∈ AXIOMS.sep (Sub L).carrier _ ↔ _
  rw [AXIOMS.sep_iff]
  constructor
  · rintro ⟨_, R', hEq, ⟨⟨_, hfull⟩, hinf⟩⟩
    rw [ORDERS_3.encodeRelStr_inj hEq]
    exact ⟨hinf, hfull⟩
  · intro ⟨hinf, hfull⟩
    exact ⟨(hD2.2.1 _).mpr ⟨R, rfl, hR⟩, R, rfl, ⟨⟨hR, hfull⟩, hinf⟩⟩

/-- Uniqueness of `ClosureSystems L` (`WAYBEL10:def 3`). -/
theorem ClosureSystems_uniq {L S : RelStr.{u}}
    (hsub : YELLOW_0.isSubRelStr (Sub L) S)
    (hfull : YELLOW_0.isFull (Sub L) S)
    (hmem : ∀ R : RelStr.{u}, YELLOW_0.isSubRelStr L R →
      (ORDERS_3.encodeRelStr R ∈ S.carrier ↔ YELLOW_0.isInfsInheriting L R ∧ YELLOW_0.isFull L R)) :
    S = ClosureSystems L := by
  have hD2 := def2 L
  have hD3 := def3 L
  refine YELLOW_0.th57 hfull hD3.2.2.1 (TARSKI.th1 fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
  · obtain ⟨R, rfl, hR⟩ := (hD2.2.1 x).mp (hsub.1 x hx)
    exact (hD3.2.2.2 R hR).mpr ((hmem R hR).mp hx)
  · obtain ⟨R, rfl, hR⟩ := (hD2.2.1 x).mp (hD3.2.1.1 x hx)
    exact (hmem R hR).mpr ((hD3.2.2.2 R hR).mp hx)

/-- `WAYBEL10:16` (`Th16`) — `x ∈ (ClosureSystems L).carrier` iff `x` encodes a closure system of `L`. -/
theorem th16 (L : RelStr.{u}) (x : TarskiSet.{u}) :
    x ∈ (ClosureSystems L).carrier ↔
      ∃ R : RelStr.{u}, x = ORDERS_3.encodeRelStr R ∧ isClosureSystem L R := by
  have hD2 := def2 L
  have hD3 := def3 L
  constructor
  · intro hx
    obtain ⟨R, rfl, hR⟩ := (hD2.2.1 x).mp (hD3.2.1.1 x hx)
    have ⟨hinf, hfull⟩ := (hD3.2.2.2 R hR).mp hx
    exact ⟨R, rfl, ⟨hR, hfull⟩, hinf⟩
  · rintro ⟨R, rfl, ⟨hR, hfull⟩, hinf⟩
    exact (hD3.2.2.2 R hR).mpr ⟨hinf, hfull⟩

/-- `WAYBEL10:17` (`Th17`) — in `ClosureSystems L`, `A ≤ B` iff `A is SubRelStr of B`. -/
theorem th17 {L A B : RelStr.{u}}
    (hA : isClosureSystem L A) (hB : isClosureSystem L B) :
    ORDERS_2.le (ClosureSystems L) (ORDERS_3.encodeRelStr A) (ORDERS_3.encodeRelStr B) ↔
      YELLOW_0.isSubRelStr B A := by
  have hD3 := def3 L
  have hAm : ORDERS_3.encodeRelStr A ∈ (ClosureSystems L).carrier := (th16 L _).mpr ⟨A, rfl, hA⟩
  have hBm : ORDERS_3.encodeRelStr B ∈ (ClosureSystems L).carrier := (th16 L _).mpr ⟨B, rfl, hB⟩
  rw [← th15 hA.1.1 hB.1.1]
  exact ⟨YELLOW_0.th59 hD3.2.1, fun h => YELLOW_0.th60 hD3.2.2.1 h hAm hBm⟩

/-! ## Isomorphism Between Closure Operators and Closure Systems (`Def4`–`Def5`, `Th18`–`Th22`) -/

/-- Cluster registration: for a closure operator `h` on a non-empty poset `L`,
`Image h` is `infs-inheriting`. -/
theorem Image_isInfsInheriting {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) {h : TarskiSet.{u}}
    (hh : FUNCT_2.isFunctionOf h L.carrier L.carrier) (hclo : WAYBEL_1.isClosure L h) :
    YELLOW_0.isInfsInheriting L (YELLOW_2.Image L h) :=
  (WAYBEL_1.th53 hLne hP hh).1 hclo

/-- `WAYBEL10:def 4` (`ClImageMap L`) — the map `ClOpers L → (ClosureSystems L) opp`
sending each closure operator `c` to `encodeRelStr (Image c)`. -/
noncomputable def ClImageMap (L : RelStr.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (ClOpers L).carrier (fun c => ORDERS_3.encodeRelStr (YELLOW_2.Image L c))

/-- Characterization of `ClImageMap L` (`WAYBEL10:def 4`). -/
theorem def4 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) :
    FUNCT_2.isFunctionOf (ClImageMap L) (ClOpers L).carrier (YELLOW_7.opp (ClosureSystems L)).carrier ∧
    ∀ c, FUNCT_2.isFunctionOf c L.carrier L.carrier → WAYBEL_1.isClosure L c →
      FUNCT_1.apply (ClImageMap L) c = ORDERS_3.encodeRelStr (YELLOW_2.Image L c) := by
  have hms := PBOOLE.msLambda_isManySortedSet (ClOpers L).carrier
    (fun c => ORDERS_3.encodeRelStr (YELLOW_2.Image L c))
  have hCSne : ¬ STRUCT_0.isEmpty (YELLOW_7.opp (ClosureSystems L)).toOneSorted := (def3 L).1
  refine ⟨⟨⟨hms.1, fun p hp => ?_⟩, ?_⟩, fun c hc hclo => ?_⟩
  · obtain ⟨c, y, rfl⟩ := hms.1.1 p hp
    have hc_dom : c ∈ (ClOpers L).carrier := hms.2 ▸ (RELAT_1.dom_iff _ _).mpr ⟨y, hp⟩
    have hy_eq : y = ORDERS_3.encodeRelStr (YELLOW_2.Image L c) := by
      have h1 := FUNCT_1.apply_of_mem hms.1.2 hp
      rw [PBOOLE.msLambda_apply _ hc_dom] at h1; exact h1.symm
    have ⟨hfn, hclo⟩ := (th10 hLne hP.1 c).mp hc_dom
    have hcs : isClosureSystem L (YELLOW_2.Image L c) :=
      ⟨YELLOW_0.th56 (FUNCT_2.functionOf_rng_sub hfn), Image_isInfsInheriting hLne hP hfn hclo⟩
    exact ZFMISC_1.th87.mpr ⟨hc_dom, hy_eq ▸ (th16 L _).mpr ⟨YELLOW_2.Image L c, rfl, hcs⟩⟩
  · exact (FUNCT_2.def1 _ _ _).mpr ⟨fun _ => hms.2, fun h0 => False.elim (hCSne h0)⟩
  · exact PBOOLE.msLambda_apply _ ((th10 hLne hP.1 c).mpr ⟨hc, hclo⟩)

/-- `WAYBEL10:def 5` (`closure_op S`) — the function `L → L` sending
`x ↦ inf ((uparrow x) ∩ S.carrier, L)`. -/
noncomputable def closureOp (L S : RelStr.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda L.carrier (fun x => YELLOW_0.inf (WAYBEL_0.uparrowPt L x ∩ S.carrier) L)

/-- Characterization of `closure_op S` (`WAYBEL10:def 5`). -/
theorem def5 {L S : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L) :
    FUNCT_2.isFunctionOf (closureOp L S) L.carrier L.carrier ∧
    ∀ x, x ∈ L.carrier →
      FUNCT_1.apply (closureOp L S) x = YELLOW_0.inf (WAYBEL_0.uparrowPt L x ∩ S.carrier) L := by
  have hms := PBOOLE.msLambda_isManySortedSet L.carrier
    (fun x => YELLOW_0.inf (WAYBEL_0.uparrowPt L x ∩ S.carrier) L)
  refine ⟨⟨⟨hms.1, fun p hp => ?_⟩, ?_⟩, fun x hx => PBOOLE.msLambda_apply _ hx⟩
  · obtain ⟨x, y, rfl⟩ := hms.1.1 p hp
    have hx : x ∈ L.carrier := hms.2 ▸ (RELAT_1.dom_iff _ _).mpr ⟨y, hp⟩
    have hy : y = YELLOW_0.inf (WAYBEL_0.uparrowPt L x ∩ S.carrier) L := by
      have h1 := FUNCT_1.apply_of_mem hms.1.2 hp
      rw [PBOOLE.msLambda_apply _ hx] at h1; exact h1.symm
    exact ZFMISC_1.th87.mpr ⟨hx, hy ▸ (YELLOW_0.def10 (YELLOW_0.th17 hC hP.2.2 _).2).1⟩
  · exact (FUNCT_2.def1 _ _ _).mpr ⟨fun _ => hms.2, fun h0 => False.elim (hLne h0)⟩

/-- Cluster registration: for a closure system `S` of a complete lattice `L`,
`closure_op S` is a closure operator on `L`. -/
theorem closureOp_isClosure {L S : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    (hS : isClosureSystem L S) :
    WAYBEL_1.isClosure L (closureOp L S) := by
  have hD5 := def5 (S := S) hLne hP hC
  have hle_id : ∀ x, x ∈ L.carrier → ORDERS_2.le L x (FUNCT_1.apply (closureOp L S) x) := by
    intro x hx
    rw [hD5.2 x hx]
    have hex := (YELLOW_0.th17 hC hP.2.2 (WAYBEL_0.uparrowPt L x ∩ S.carrier)).2
    refine (YELLOW_0.def10 hex).2.2.1 x hx fun z hz hzI => ?_
    have hzUp : z ∈ WAYBEL_0.uparrowPt L x := ((XBOOLE_0.def4 _ _ z).mp hzI).1
    exact (WAYBEL_0.th18 hx hz).mp hzUp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- Idempotent: c * c = c
    have hdom_c : RELAT_1.dom (closureOp L S) = L.carrier := hD5.1.2.1 hLne
    have hcc_fn : FUNCT_1.isFunction (RELAT_1.comp (closureOp L S) (closureOp L S)) :=
      FUNCT_1.comp_isFunction hD5.1.1.1 hD5.1.1.1
    have hcc_dom : RELAT_1.dom (RELAT_1.comp (closureOp L S) (closureOp L S)) = L.carrier := by
      apply TARSKI.th1; intro x
      rw [FUNCT_1.th11 hD5.1.1.1.2, hdom_c]
      exact ⟨fun h => h.1, fun hx => ⟨hx, FUNCT_2.th5 hD5.1 hLne hx⟩⟩
    refine FUNCT_1.th2 hcc_fn hD5.1.1.1 (hcc_dom.trans hdom_c.symm) fun x hx => ?_
    have hxL : x ∈ L.carrier := hcc_dom ▸ hx
    rw [FUNCT_1.th13 hD5.1.1.1.2 hD5.1.1.1.2 (hdom_c.symm ▸ hxL)]
    let y := FUNCT_1.apply (closureOp L S) x
    have hyL : y ∈ L.carrier := FUNCT_2.th5 hD5.1 hLne hxL
    have hyS : y ∈ S.carrier := by
      change FUNCT_1.apply (closureOp L S) x ∈ S.carrier
      rw [hD5.2 x hxL]
      exact hS.2 _ (XBOOLE_0.inter_comm _ _ ▸ XBOOLE_1.th17) (YELLOW_0.th17 hC hP.2.2 _).2
    have hy_mem : y ∈ WAYBEL_0.uparrowPt L y ∩ S.carrier :=
      (XBOOLE_0.def4 _ _ y).mpr ⟨(WAYBEL_0.th18 hyL hyL).mpr (hP.1 y hyL), hyS⟩
    have hcy_le_y : ORDERS_2.le L (FUNCT_1.apply (closureOp L S) y) y := by
      rw [hD5.2 y hyL]
      exact (YELLOW_0.def10 (YELLOW_0.th17 hC hP.2.2 _).2).2.1 y hyL hy_mem
    have hy_le_cy : ORDERS_2.le L y (FUNCT_1.apply (closureOp L S) y) := hle_id y hyL
    exact hP.2.2 _ _ (FUNCT_2.th5 hD5.1 hLne hyL) hyL hcy_le_y hy_le_cy
  · -- Monotone
    intro x y hx hy hxy
    rw [hD5.2 x hx, hD5.2 y hy]
    have hsub : WAYBEL_0.uparrowPt L y ∩ S.carrier ⊆ WAYBEL_0.uparrowPt L x ∩ S.carrier := by
      intro z hz
      have ⟨hzy, hzS⟩ := (XBOOLE_0.def4 _ _ z).mp hz
      have hzL : z ∈ L.carrier := hS.1.1.1 z hzS
      exact (XBOOLE_0.def4 _ _ z).mpr
        ⟨(WAYBEL_0.th18 hx hzL).mpr (hP.2.1 x y z hx hy hzL hxy ((WAYBEL_0.th18 hy hzL).mp hzy)), hzS⟩
    exact YELLOW_0.th35 hsub (YELLOW_0.th17 hC hP.2.2 _).2 (YELLOW_0.th17 hC hP.2.2 _).2
  · -- id L ≤ closureOp L S
    refine (YELLOW_2.th9 hLne (id_isFunctionOf L.carrier) hD5.1).mpr fun x hx => ?_
    rw [FUNCT_1.th18 hx]
    exact hle_id x hx

/-- `WAYBEL10:18` (`Th18`) — for a closure system `S` of a complete lattice `L`,
`Image (closure_op S) = S`. -/
theorem th18 {L S : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    (hS : isClosureSystem L S) :
    YELLOW_2.Image L (closureOp L S) = S := by
  have hD5 := def5 (S := S) hLne hP hC
  have hdom : RELAT_1.dom (closureOp L S) = L.carrier := hD5.1.2.1 hLne
  refine YELLOW_0.th57 (L := L) rfl hS.1.2 (TARSKI.th1 fun y => ?_)
  change y ∈ RELAT_1.rng (closureOp L S) ↔ y ∈ S.carrier
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hD5.1.1.1.2).mp hy
    rw [hD5.2 x (hdom ▸ hx)]
    exact hS.2 _ (XBOOLE_0.inter_comm _ _ ▸ XBOOLE_1.th17) (YELLOW_0.th17 hC hP.2.2 _).2
  · intro hyS
    have hyL : y ∈ L.carrier := hS.1.1.1 y hyS
    have hcy : FUNCT_1.apply (closureOp L S) y = y := by
      have h1 : ORDERS_2.le L y (FUNCT_1.apply (closureOp L S) y) :=
        th5 hLne hD5.1 (closureOp_isClosure hLne hP hC hS) hyL
      have h2 : ORDERS_2.le L (FUNCT_1.apply (closureOp L S) y) y := by
        rw [hD5.2 y hyL]
        have hy_mem : y ∈ WAYBEL_0.uparrowPt L y ∩ S.carrier :=
          (XBOOLE_0.def4 _ _ y).mpr ⟨(WAYBEL_0.th18 hyL hyL).mpr (hP.1 y hyL), hyS⟩
        exact (YELLOW_0.def10 (YELLOW_0.th17 hC hP.2.2 _).2).2.1 y hyL hy_mem
      exact hP.2.2 _ _ (FUNCT_2.th5 hD5.1 hLne hyL) hyL h2 h1
    rw [← hcy]
    exact (FUNCT_1.def3 hD5.1.1.1.2).mpr ⟨y, hdom.symm ▸ hyL, rfl⟩

/-- `WAYBEL10:19` (`Th19`) — for a closure operator `c` on a complete lattice `L`,
`closure_op (Image c) = c`. -/
theorem th19 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    {c : TarskiSet.{u}}
    (hc : FUNCT_2.isFunctionOf c L.carrier L.carrier)
    (hclo : WAYBEL_1.isClosure L c) :
    closureOp L (YELLOW_2.Image L c) = c := by
  have hD5 := def5 (S := YELLOW_2.Image L c) hLne hP hC
  have hdom1 : RELAT_1.dom (closureOp L (YELLOW_2.Image L c)) = L.carrier := hD5.1.2.1 hLne
  have hdom2 : RELAT_1.dom c = L.carrier := hc.2.1 hLne
  refine FUNCT_1.th2 hD5.1.1.1 hc.1.1 (hdom1.trans hdom2.symm) fun x hx => ?_
  have hxL : x ∈ L.carrier := hdom1 ▸ hx
  rw [hD5.2 x hxL]
  have hcxL : FUNCT_1.apply c x ∈ L.carrier := FUNCT_2.th5 hc hLne hxL
  have hcx_mem : FUNCT_1.apply c x ∈ WAYBEL_0.uparrowPt L x ∩ (YELLOW_2.Image L c).carrier :=
    (XBOOLE_0.def4 _ _ _).mpr
      ⟨(WAYBEL_0.th18 hxL hcxL).mpr (th5 hLne hc hclo hxL),
       (FUNCT_1.def3 hc.1.1.2).mpr ⟨x, hdom2.symm ▸ hxL, rfl⟩⟩
  have hex := (YELLOW_0.th17 hC hP.2.2 (WAYBEL_0.uparrowPt L x ∩ (YELLOW_2.Image L c).carrier)).2
  have h1 : ORDERS_2.le L (YELLOW_0.inf (WAYBEL_0.uparrowPt L x ∩ (YELLOW_2.Image L c).carrier) L) (FUNCT_1.apply c x) :=
    (YELLOW_0.def10 hex).2.1 _ hcxL hcx_mem
  have h2 : ORDERS_2.le L (FUNCT_1.apply c x) (YELLOW_0.inf (WAYBEL_0.uparrowPt L x ∩ (YELLOW_2.Image L c).carrier) L) := by
    refine (YELLOW_0.def10 hex).2.2.1 _ hcxL fun z hzL hzI => ?_
    have ⟨hzUp, hzRng⟩ := (XBOOLE_0.def4 _ _ z).mp hzI
    have hxz : ORDERS_2.le L x z := (WAYBEL_0.th18 hxL hzL).mp hzUp
    have hmon := hclo.1.2 x z hxL hzL hxz
    rwa [WAYBEL_1.lm2 hLne hc hclo.1.1 hzRng] at hmon
  exact hP.2.2 _ _ (YELLOW_0.def10 hex).1 hcxL h1 h2

/-- Cluster registration: `ClImageMap L` is one-to-one for a complete lattice `L`. -/
theorem ClImageMap_isOneToOne {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L) :
    FUNCT_1.isOneToOne (ClImageMap L) := by
  have hD4 := def4 hLne hP
  have hCSne : ¬ STRUCT_0.isEmpty (YELLOW_7.opp (ClosureSystems L)).toOneSorted := (def3 L).1
  have hdom : RELAT_1.dom (ClImageMap L) = (ClOpers L).carrier := hD4.1.2.1 hCSne
  intro x y hx hy heq
  have ⟨hfx, hcx⟩ := (th10 hLne hP.1 x).mp (hdom ▸ hx)
  have ⟨hfy, hcy⟩ := (th10 hLne hP.1 y).mp (hdom ▸ hy)
  rw [hD4.2 x hfx hcx, hD4.2 y hfy hcy] at heq
  have himg := ORDERS_3.encodeRelStr_inj heq
  rw [← th19 hLne hP hC hfx hcx, ← th19 hLne hP hC hfy hcy, himg]

/-- `WAYBEL10:20` (`Th20`) — `(ClImageMap L)"` is a function `(ClosureSystems L) opp → ClOpers L`. -/
theorem th20 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L) :
    FUNCT_2.isFunctionOf (FUNCT_1.inv (ClImageMap L))
      (YELLOW_7.opp (ClosureSystems L)).carrier (ClOpers L).carrier := by
  have hD4 := def4 hLne hP
  have hCSne : ¬ STRUCT_0.isEmpty (YELLOW_7.opp (ClosureSystems L)).toOneSorted := (def3 L).1
  have hClne : ¬ STRUCT_0.isEmpty (ClOpers L).toOneSorted := (def1 hLne hP.1).1
  have h11 := ClImageMap_isOneToOne hLne hP hC
  have hdom : RELAT_1.dom (ClImageMap L) = (ClOpers L).carrier := hD4.1.2.1 hCSne
  have hrng : RELAT_1.rng (ClImageMap L) = (YELLOW_7.opp (ClosureSystems L)).carrier := by
    apply XBOOLE_0.def10.mpr
    refine ⟨FUNCT_2.functionOf_rng_sub hD4.1, fun x hx => ?_⟩
    obtain ⟨S, rfl, hS⟩ := (th16 L x).mp hx
    have hD5 := def5 (S := S) hLne hP hC
    have hclo := closureOp_isClosure hLne hP hC hS
    have hcmem : closureOp L S ∈ RELAT_1.dom (ClImageMap L) :=
      hdom.symm ▸ (th10 hLne hP.1 _).mpr ⟨hD5.1, hclo⟩
    have hval : FUNCT_1.apply (ClImageMap L) (closureOp L S) = ORDERS_3.encodeRelStr S := by
      rw [hD4.2 _ hD5.1 hclo, th18 hLne hP hC hS]
    rw [← hval]
    exact (FUNCT_1.def3 hD4.1.1.1.2).mpr ⟨closureOp L S, hcmem, rfl⟩
  have h33 := FUNCT_1.th33 h11
  refine ⟨⟨FUNCT_1.inv_isFunction hD4.1.1.1 h11, fun p hp => ?_⟩, ?_⟩
  · obtain ⟨y, x, rfl⟩ := (FUNCT_1.inv_isFunction hD4.1.1.1 h11).1 p hp
    exact ZFMISC_1.th87.mpr
      ⟨hrng ▸ h33.1 ▸ (RELAT_1.dom_iff _ _).mpr ⟨x, hp⟩,
       hdom ▸ h33.2 ▸ (RELAT_1.rng_iff _ _).mpr ⟨y, hp⟩⟩
  · exact (FUNCT_2.def1 _ _ _).mpr ⟨fun _ => h33.1.symm.trans hrng, fun h0 => False.elim (hClne h0)⟩

/-- `WAYBEL10:21` (`Th21`) — for a closure system `S` of a complete lattice `L`,
`(ClImageMap L)".(encodeRelStr S) = closure_op S`. -/
theorem th21 {L S : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    (hS : isClosureSystem L S) :
    FUNCT_1.apply (FUNCT_1.inv (ClImageMap L)) (ORDERS_3.encodeRelStr S) = closureOp L S := by
  have hD4 := def4 hLne hP
  have hCSne : ¬ STRUCT_0.isEmpty (YELLOW_7.opp (ClosureSystems L)).toOneSorted := (def3 L).1
  have hdom : RELAT_1.dom (ClImageMap L) = (ClOpers L).carrier := hD4.1.2.1 hCSne
  have h11 := ClImageMap_isOneToOne hLne hP hC
  have hD5 := def5 (S := S) hLne hP hC
  have hclo := closureOp_isClosure hLne hP hC hS
  have hcmem : closureOp L S ∈ RELAT_1.dom (ClImageMap L) :=
    hdom.symm ▸ (th10 hLne hP.1 _).mpr ⟨hD5.1, hclo⟩
  have hval : FUNCT_1.apply (ClImageMap L) (closureOp L S) = ORDERS_3.encodeRelStr S := by
    rw [hD4.2 _ hD5.1 hclo, th18 hLne hP hC hS]
  rw [← hval]
  exact (FUNCT_1.th34 hD4.1.1.1 h11 hcmem).1

/-- Cluster registration: `ClImageMap L` is an order isomorphism `ClOpers L ≅ (ClosureSystems L) opp`. -/
theorem ClImageMap_isIsomorphic {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L) :
    WAYBEL_0.isIsomorphic (ClOpers L) (YELLOW_7.opp (ClosureSystems L)) (ClImageMap L) := by
  have hD4 := def4 hLne hP
  have hClne : ¬ STRUCT_0.isEmpty (ClOpers L).toOneSorted := (def1 hLne hP.1).1
  have hCSne : ¬ STRUCT_0.isEmpty (YELLOW_7.opp (ClosureSystems L)).toOneSorted := (def3 L).1
  have h11 := ClImageMap_isOneToOne hLne hP hC
  have hinv_fn := th20 hLne hP hC
  have h33 := FUNCT_1.th33 h11
  have hrng : RELAT_1.rng (ClImageMap L) = (YELLOW_7.opp (ClosureSystems L)).carrier :=
    h33.1.trans (hinv_fn.2.1 hClne)
  refine (WAYBEL_0.th66 hClne hCSne hD4.1).mpr ⟨h11, hrng, fun c1 c2 hc1 hc2 => ?_⟩
  have ⟨hf1, hclo1⟩ := (th10 hLne hP.1 c1).mp hc1
  have ⟨hf2, hclo2⟩ := (th10 hLne hP.1 c2).mp hc2
  rw [hD4.2 c1 hf1 hclo1, hD4.2 c2 hf2 hclo2, th12 hLne hP.1 hc1 hc2, th14 hLne hP hf1 hf2 hclo1 hclo2]
  have hcs1 : isClosureSystem L (YELLOW_2.Image L c1) :=
    ⟨YELLOW_0.th56 (FUNCT_2.functionOf_rng_sub hf1), Image_isInfsInheriting hLne hP hf1 hclo1⟩
  have hcs2 : isClosureSystem L (YELLOW_2.Image L c2) :=
    ⟨YELLOW_0.th56 (FUNCT_2.functionOf_rng_sub hf2), Image_isInfsInheriting hLne hP hf2 hclo2⟩
  rw [YELLOW_7.th1, th17 hcs2 hcs1]

/-- `WAYBEL10:22` (`Th22`) — `ClOpers L` and `(ClosureSystems L) opp` are isomorphic. -/
theorem th22 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L) :
    WAYBEL_1.areIsomorphic (ClOpers L) (YELLOW_7.opp (ClosureSystems L)) :=
  ⟨ClImageMap L, (def4 hLne hP).1, ClImageMap_isIsomorphic hLne hP hC⟩

/-! ## Directed-Sups-Preserving Closure Operators and Subalgebras (`Th23`–`Th29`, `Def6`–`Def7`) -/

/-- `WAYBEL10:23` (`Th23`) — in a full `SubRelStr` `S` of `L`, a subset `X ⊆ S.carrier`
that is directed (resp. filtered) in `L` is directed (resp. filtered) in `S`. -/
theorem th23 {L S : RelStr.{u}} {X : TarskiSet.{u}}
    (hS : YELLOW_0.isSubRelStr L S) (hf : YELLOW_0.isFull L S) (hX : X ⊆ S.carrier) :
    (WAYBEL_0.isDirected L X → WAYBEL_0.isDirected S X) ∧
    (WAYBEL_0.isFiltered L X → WAYBEL_0.isFiltered S X) := by
  constructor
  · intro hd x y hxS hyS hxX hyX
    obtain ⟨z, _, hzX, hxz, hyz⟩ := hd x y (hS.1 x hxS) (hS.1 y hyS) hxX hyX
    exact ⟨z, hX z hzX, hzX, YELLOW_0.th60 hf hxz hxS (hX z hzX), YELLOW_0.th60 hf hyz hyS (hX z hzX)⟩
  · intro hfL x y hxS hyS hxX hyX
    obtain ⟨z, _, hzX, hzx, hzy⟩ := hfL x y (hS.1 x hxS) (hS.1 y hyS) hxX hyX
    exact ⟨z, hX z hzX, hzX, YELLOW_0.th60 hf hzx (hX z hzX) hxS, YELLOW_0.th60 hf hzy (hX z hzX) hyS⟩

/-- `WAYBEL10:24` (`Th24`, Corollary 3.14) — for a closure system `S` of a complete lattice `L`,
`closure_op S` is `directed-sups-preserving` iff `S` is `directed-sups-inheriting`. -/
theorem th24 {L S : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    (hS : isClosureSystem L S) :
    WAYBEL_0.isDirectedSupsPreserving L L (closureOp L S) ↔
      WAYBEL_0.isDirectedSupsInheriting L S := by
  let c := closureOp L S
  have hD5 := def5 (S := S) hLne hP hC
  have hclo := closureOp_isClosure hLne hP hC hS
  have hIm : YELLOW_2.Image L c = S := th18 hLne hP hC hS
  constructor
  · intro hdsp
    have hIm_dsi : WAYBEL_0.isDirectedSupsInheriting L (YELLOW_2.Image L c) :=
      ((WAYBEL_1.th52 hLne hP hD5.1 hclo.1 rfl).2 hdsp).2
    intro X hX hXdir hXne hex
    have hX' : X ⊆ (YELLOW_2.Image L c).carrier := hIm.symm ▸ hX
    have hXdir' : WAYBEL_0.isDirected (YELLOW_2.Image L c) X := WAYBEL_0.th3 hIm.symm rfl hXdir
    exact hIm ▸ hIm_dsi X hX' hXdir' hXne hex
  · intro hdsi X hX hXne hXdir _
    have hex_img := (YELLOW_0.th17 hC hP.2.2 (RELAT_1.image c X)).1
    refine ⟨hex_img, ?_⟩
    have hex_X := (YELLOW_0.th17 hC hP.2.2 X).1
    have hsupX_L : YELLOW_0.sup X L ∈ L.carrier := (YELLOW_0.def9 hex_X).1
    have hcsupX_L : FUNCT_1.apply c (YELLOW_0.sup X L) ∈ L.carrier := FUNCT_2.th5 hD5.1 hLne hsupX_L
    have hdom_c : RELAT_1.dom c = L.carrier := hD5.1.2.1 hLne
    have h1 : ORDERS_2.le L (YELLOW_0.sup (RELAT_1.image c X) L) (FUNCT_1.apply c (YELLOW_0.sup X L)) := by
      refine (YELLOW_0.def9 hex_img).2.2.1 _ hcsupX_L fun y _ hy => ?_
      obtain ⟨a, ha_dom, haX, rfl⟩ := (FUNCT_1.def6 hD5.1.1.1.2).mp hy
      have haL : a ∈ L.carrier := hdom_c ▸ ha_dom
      exact hclo.1.2 a _ haL hsupX_L ((YELLOW_0.def9 hex_X).2.1 a haL haX)
    have hsupImg_L : YELLOW_0.sup (RELAT_1.image c X) L ∈ L.carrier := (YELLOW_0.def9 hex_img).1
    have hX_le : ORDERS_2.le L (YELLOW_0.sup X L) (YELLOW_0.sup (RELAT_1.image c X) L) := by
      refine (YELLOW_0.def9 hex_X).2.2.1 _ hsupImg_L fun x hxL hxX => ?_
      have hcx_img : FUNCT_1.apply c x ∈ RELAT_1.image c X :=
        (FUNCT_1.def6 hD5.1.1.1.2).mpr ⟨x, hdom_c.symm ▸ hxL, hxX, rfl⟩
      have hcx_L : FUNCT_1.apply c x ∈ L.carrier := FUNCT_2.th5 hD5.1 hLne hxL
      exact hP.2.1 x _ _ hxL hcx_L hsupImg_L (th5 hLne hD5.1 hclo hxL)
        ((YELLOW_0.def9 hex_img).2.1 _ hcx_L hcx_img)
    have himg_sub : RELAT_1.image c X ⊆ S.carrier := by
      have hrng : RELAT_1.rng c = S.carrier := congrArg (fun R => R.carrier) hIm
      rw [← hrng]
      intro y hy
      obtain ⟨x, hx, _, rfl⟩ := (FUNCT_1.def6 hD5.1.1.1.2).mp hy
      exact (FUNCT_1.def3 hD5.1.1.1.2).mpr ⟨x, hx, rfl⟩
    have himg_ne : RELAT_1.image c X ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hXne
      have hx0L : x0 ∈ L.carrier := hX x0 hx0
      have hmem : FUNCT_1.apply c x0 ∈ RELAT_1.image c X :=
        (FUNCT_1.def6 hD5.1.1.1.2).mpr ⟨x0, hdom_c.symm ▸ hx0L, hx0, rfl⟩
      intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ hmem)
    have himg_dirL : WAYBEL_0.isDirected L (RELAT_1.image c X) :=
      YELLOW_2.th15 hLne hD5.1 hX hXdir hclo.1.2
    have himg_dirS : WAYBEL_0.isDirected S (RELAT_1.image c X) :=
      (th23 hS.1.1 hS.1.2 himg_sub).1 himg_dirL
    have hsupImg_S : YELLOW_0.sup (RELAT_1.image c X) L ∈ S.carrier :=
      hdsi (RELAT_1.image c X) himg_sub himg_dirS himg_ne hex_img
    have hsupImg_rng : YELLOW_0.sup (RELAT_1.image c X) L ∈ RELAT_1.rng c := by
      have hrng : RELAT_1.rng c = S.carrier := congrArg (fun R => R.carrier) hIm
      rwa [hrng]
    have h2 : ORDERS_2.le L (FUNCT_1.apply c (YELLOW_0.sup X L)) (YELLOW_0.sup (RELAT_1.image c X) L) := by
      have hmon := hclo.1.2 _ _ hsupX_L hsupImg_L hX_le
      rwa [WAYBEL_1.lm2 hLne hD5.1 hclo.1.1 hsupImg_rng] at hmon
    exact hP.2.2 _ _ hsupImg_L hcsupX_L h1 h2

/-- `WAYBEL10:25` (`Th25`) — for a closure operator `h` on a complete lattice `L`,
`h` is `directed-sups-preserving` iff `Image h` is `directed-sups-inheriting`. -/
theorem th25 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    {h : TarskiSet.{u}}
    (hh : FUNCT_2.isFunctionOf h L.carrier L.carrier)
    (hclo : WAYBEL_1.isClosure L h) :
    WAYBEL_0.isDirectedSupsPreserving L L h ↔
      WAYBEL_0.isDirectedSupsInheriting L (YELLOW_2.Image L h) := by
  have hcs : isClosureSystem L (YELLOW_2.Image L h) :=
    ⟨YELLOW_0.th56 (FUNCT_2.functionOf_rng_sub hh), Image_isInfsInheriting hLne hP hh hclo⟩
  have h19 := th19 hLne hP hC hh hclo
  have h24 := th24 hLne hP hC hcs
  rwa [h19] at h24

/-- Cluster registration: `closure_op S` is `directed-sups-preserving` when `S` is a
`directed-sups-inheriting` closure system. -/
theorem closureOp_isDirectedSupsPreserving {L S : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    (hS : isClosureSystem L S) (hdsi : WAYBEL_0.isDirectedSupsInheriting L S) :
    WAYBEL_0.isDirectedSupsPreserving L L (closureOp L S) :=
  (th24 hLne hP hC hS).mpr hdsi

/-- Cluster registration: `Image h` is `directed-sups-inheriting` when `h` is a
`directed-sups-preserving` closure operator. -/
theorem Image_isDirectedSupsInheriting {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    {h : TarskiSet.{u}}
    (hh : FUNCT_2.isFunctionOf h L.carrier L.carrier)
    (hclo : WAYBEL_1.isClosure L h)
    (hdsp : WAYBEL_0.isDirectedSupsPreserving L L h) :
    WAYBEL_0.isDirectedSupsInheriting L (YELLOW_2.Image L h) :=
  (th25 hLne hP hC hh hclo).mp hdsp

/-- `WAYBEL10:def 6` (`DsupClOpers L`) — the full subposet of `ClOpers L` consisting of
all `directed-sups-preserving` closure operators on `L`. -/
noncomputable def DsupClOpers (L : RelStr.{u}) : RelStr.{u} :=
  YELLOW_0.subrelstr (ClOpers L)
    (AXIOMS.sep (ClOpers L).carrier (fun f => WAYBEL_0.isDirectedSupsPreserving L L f))

/-- Characterization of `DsupClOpers L` (`WAYBEL10:def 6`). -/
theorem def6 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLr : ORDERS_2.isReflexive L) :
    ¬ STRUCT_0.isEmpty (DsupClOpers L).toOneSorted ∧
    YELLOW_0.isSubRelStr (ClOpers L) (DsupClOpers L) ∧
    YELLOW_0.isFull (ClOpers L) (DsupClOpers L) ∧
    ∀ f, FUNCT_2.isFunctionOf f L.carrier L.carrier → WAYBEL_1.isClosure L f →
      (f ∈ (DsupClOpers L).carrier ↔ WAYBEL_0.isDirectedSupsPreserving L L f) := by
  have hsub : AXIOMS.sep (ClOpers L).carrier (fun f => WAYBEL_0.isDirectedSupsPreserving L L f) ⊆
      (ClOpers L).carrier :=
    fun x hx => ((AXIOMS.sep_iff _ _ x).mp hx).1
  have hid_mem : RELAT_1.id L.carrier ∈ (DsupClOpers L).carrier := by
    change RELAT_1.id L.carrier ∈ AXIOMS.sep (ClOpers L).carrier _
    exact (AXIOMS.sep_iff _ _ _).mpr
      ⟨(th10 hLne hLr _).mpr ⟨id_isFunctionOf L.carrier, WAYBEL_1.id_isClosure hLne hLr⟩,
       fun X hX _ _ hex => id_isSups_infs_preserving.1 X hX hex⟩
  refine ⟨fun he => (XBOOLE_0.empty_iff _).mp (he ▸ hid_mem),
          (YELLOW_0.th56 hsub).1, (YELLOW_0.th56 hsub).2, fun f hf hclo => ?_⟩
  change f ∈ AXIOMS.sep (ClOpers L).carrier _ ↔ _
  rw [AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun hdsp => ⟨(th10 hLne hLr f).mpr ⟨hf, hclo⟩, hdsp⟩⟩

/-- `WAYBEL10:26` (`Th26`) — `x ∈ (DsupClOpers L).carrier` iff `x` is a
`directed-sups-preserving` closure operator on `L`. -/
theorem th26 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLr : ORDERS_2.isReflexive L) (x : TarskiSet.{u}) :
    x ∈ (DsupClOpers L).carrier ↔
      FUNCT_2.isFunctionOf x L.carrier L.carrier ∧
      WAYBEL_1.isClosure L x ∧
      WAYBEL_0.isDirectedSupsPreserving L L x := by
  have hD6 := def6 hLne hLr
  constructor
  · intro hx
    have ⟨hf, hclo⟩ := (th10 hLne hLr x).mp (hD6.2.1.1 x hx)
    exact ⟨hf, hclo, (hD6.2.2.2 x hf hclo).mp hx⟩
  · intro ⟨hf, hclo, hdsp⟩
    exact (hD6.2.2.2 x hf hclo).mpr hdsp

/-- `WAYBEL10:def 7` (`Subalgebras L`) — the full subposet of `ClosureSystems L` consisting of
all `directed-sups-inheriting` closure systems of `L`. -/
noncomputable def Subalgebras (L : RelStr.{u}) : RelStr.{u} :=
  YELLOW_0.subrelstr (ClosureSystems L)
    (AXIOMS.sep (ClosureSystems L).carrier (fun x =>
      ∃ R : RelStr.{u}, x = ORDERS_3.encodeRelStr R ∧
        isClosureSystem L R ∧ WAYBEL_0.isDirectedSupsInheriting L R))

/-- Characterization of `Subalgebras L` (`WAYBEL10:def 7`). -/
theorem def7 (L : RelStr.{u}) :
    ¬ STRUCT_0.isEmpty (Subalgebras L).toOneSorted ∧
    YELLOW_0.isSubRelStr (ClosureSystems L) (Subalgebras L) ∧
    YELLOW_0.isFull (ClosureSystems L) (Subalgebras L) ∧
    ∀ R : RelStr.{u}, isClosureSystem L R →
      (ORDERS_3.encodeRelStr R ∈ (Subalgebras L).carrier ↔
        WAYBEL_0.isDirectedSupsInheriting L R) := by
  have hsub : AXIOMS.sep (ClosureSystems L).carrier
      (fun x => ∃ R : RelStr.{u}, x = ORDERS_3.encodeRelStr R ∧
        isClosureSystem L R ∧ WAYBEL_0.isDirectedSupsInheriting L R) ⊆
      (ClosureSystems L).carrier :=
    fun x hx => ((AXIOMS.sep_iff _ _ x).mp hx).1
  have htop_cs : isClosureSystem L (YELLOW_0.subrelstr L L.carrier) :=
    ⟨YELLOW_0.th56 (fun _ h => h), (subrelstr_univ_infs_sups L).1⟩
  have htop_dsi : WAYBEL_0.isDirectedSupsInheriting L (YELLOW_0.subrelstr L L.carrier) :=
    fun _ _ _ _ hex => (YELLOW_0.def9 hex).1
  have htop : ORDERS_3.encodeRelStr (YELLOW_0.subrelstr L L.carrier) ∈ (Subalgebras L).carrier := by
    change _ ∈ AXIOMS.sep (ClosureSystems L).carrier _
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨(th16 L _).mpr ⟨_, rfl, htop_cs⟩, _, rfl, htop_cs, htop_dsi⟩
  refine ⟨fun he => (XBOOLE_0.empty_iff _).mp (he ▸ htop),
          (YELLOW_0.th56 hsub).1, (YELLOW_0.th56 hsub).2, fun R hR => ?_⟩
  change ORDERS_3.encodeRelStr R ∈ AXIOMS.sep (ClosureSystems L).carrier _ ↔ _
  rw [AXIOMS.sep_iff]
  constructor
  · rintro ⟨_, R', hEq, _, hdsi⟩
    rw [ORDERS_3.encodeRelStr_inj hEq]; exact hdsi
  · intro hdsi
    exact ⟨(th16 L _).mpr ⟨R, rfl, hR⟩, R, rfl, hR, hdsi⟩

/-- `WAYBEL10:27` (`Th27`) — `x ∈ (Subalgebras L).carrier` iff `x` encodes a
`directed-sups-inheriting` closure system of `L`. -/
theorem th27 (L : RelStr.{u}) (x : TarskiSet.{u}) :
    x ∈ (Subalgebras L).carrier ↔
      ∃ R : RelStr.{u}, x = ORDERS_3.encodeRelStr R ∧
        isClosureSystem L R ∧ WAYBEL_0.isDirectedSupsInheriting L R := by
  have hD7 := def7 L
  constructor
  · intro hx
    obtain ⟨R, rfl, hR⟩ := (th16 L x).mp (hD7.2.1.1 x hx)
    exact ⟨R, rfl, hR, (hD7.2.2.2 R hR).mp hx⟩
  · rintro ⟨R, rfl, hR, hdsi⟩
    exact (hD7.2.2.2 R hR).mpr hdsi

/-- `WAYBEL10:28` (`Th28`) — `Image ((ClImageMap L) | DsupClOpers L) = (Subalgebras L) opp`. -/
theorem th28 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L) :
    YELLOW_2.Image (YELLOW_7.opp (ClosureSystems L))
      (RELAT_1.restrict (ClImageMap L) (DsupClOpers L).carrier) =
      YELLOW_7.opp (Subalgebras L) := by
  have hD4 := def4 hLne hP
  have hD6 := def6 hLne hP.1
  have hD7 := def7 L
  have hCSne : ¬ STRUCT_0.isEmpty (YELLOW_7.opp (ClosureSystems L)).toOneSorted := (def3 L).1
  have hdom_cl : RELAT_1.dom (ClImageMap L) = (ClOpers L).carrier := hD4.1.2.1 hCSne
  have hres_fn := FUNCT_1.restrict_isFunction hD4.1.1.1 (X := (DsupClOpers L).carrier)
  have hres_dom : RELAT_1.dom (RELAT_1.restrict (ClImageMap L) (DsupClOpers L).carrier) =
      (DsupClOpers L).carrier := by
    rw [RELAT_1.th61, hdom_cl, XBOOLE_0.inter_comm]
    exact XBOOLE_1.th28 hD6.2.1.1
  have hfull_opp : YELLOW_0.isFull (YELLOW_7.opp (ClosureSystems L)) (YELLOW_7.opp (Subalgebras L)) :=
    (opp_isFullSubRelStr hD7.2.1 hD7.2.2.1).2
  refine YELLOW_0.th57 (L := YELLOW_7.opp (ClosureSystems L)) rfl hfull_opp (TARSKI.th1 fun y => ?_)
  change y ∈ RELAT_1.rng (RELAT_1.restrict (ClImageMap L) (DsupClOpers L).carrier) ↔
    y ∈ (Subalgebras L).carrier
  constructor
  · intro hy
    obtain ⟨c, hc_dom, rfl⟩ := (FUNCT_1.def3 hres_fn.2).mp hy
    have hc : c ∈ (DsupClOpers L).carrier := hres_dom ▸ hc_dom
    have ⟨hf, hclo, hdsp⟩ := (th26 hLne hP.1 c).mp hc
    rw [FUNCT_1.th49 hD4.1.1.1.2 hc, hD4.2 c hf hclo]
    have hcs : isClosureSystem L (YELLOW_2.Image L c) :=
      ⟨YELLOW_0.th56 (FUNCT_2.functionOf_rng_sub hf), Image_isInfsInheriting hLne hP hf hclo⟩
    exact (th27 L _).mpr ⟨_, rfl, hcs, Image_isDirectedSupsInheriting hLne hP hC hf hclo hdsp⟩
  · intro hy
    obtain ⟨R, rfl, hR, hdsi⟩ := (th27 L y).mp hy
    have hD5 := def5 (S := R) hLne hP hC
    have hclo := closureOp_isClosure hLne hP hC hR
    have hdsp := closureOp_isDirectedSupsPreserving hLne hP hC hR hdsi
    have hc : closureOp L R ∈ (DsupClOpers L).carrier := (th26 hLne hP.1 _).mpr ⟨hD5.1, hclo, hdsp⟩
    have hval : FUNCT_1.apply (RELAT_1.restrict (ClImageMap L) (DsupClOpers L).carrier) (closureOp L R) =
        ORDERS_3.encodeRelStr R := by
      rw [FUNCT_1.th49 hD4.1.1.1.2 hc, hD4.2 _ hD5.1 hclo, th18 hLne hP hC hR]
    rw [← hval]
    exact (FUNCT_1.def3 hres_fn.2).mpr ⟨closureOp L R, hres_dom.symm ▸ hc, rfl⟩

/-- Cluster registration: `corestr ((ClImageMap L) | DsupClOpers L)` is an order isomorphism
`DsupClOpers L ≅ Image ((ClImageMap L) | DsupClOpers L)`. -/
theorem corestr_ClImageMap_isIsomorphic {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L) :
    WAYBEL_0.isIsomorphic (DsupClOpers L)
      (YELLOW_2.Image (YELLOW_7.opp (ClosureSystems L))
        (RELAT_1.restrict (ClImageMap L) (DsupClOpers L).carrier))
      (WAYBEL_1.corestr (YELLOW_7.opp (ClosureSystems L))
        (RELAT_1.restrict (ClImageMap L) (DsupClOpers L).carrier)) := by
  have hD4 := def4 hLne hP
  have hD6 := def6 hLne hP.1
  have hD7 := def7 L
  have hCSne : ¬ STRUCT_0.isEmpty (YELLOW_7.opp (ClosureSystems L)).toOneSorted := (def3 L).1
  have hdom_cl : RELAT_1.dom (ClImageMap L) = (ClOpers L).carrier := hD4.1.2.1 hCSne
  have hres_fn : FUNCT_2.isFunctionOf (RELAT_1.restrict (ClImageMap L) (DsupClOpers L).carrier)
      (DsupClOpers L).carrier (YELLOW_7.opp (ClosureSystems L)).carrier := by
    have hfn := FUNCT_1.restrict_isFunction hD4.1.1.1 (X := (DsupClOpers L).carrier)
    have hdom : RELAT_1.dom (RELAT_1.restrict (ClImageMap L) (DsupClOpers L).carrier) = (DsupClOpers L).carrier := by
      rw [RELAT_1.th61, hdom_cl, XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hD6.2.1.1
    refine ⟨⟨hfn, fun p hp => ?_⟩, ?_⟩
    · obtain ⟨x, y, rfl⟩ := hfn.1 p hp
      have hp_cl : TARSKI.pair x y ∈ ClImageMap L := RELAT_1.th59 _ hp
      exact ZFMISC_1.th87.mpr ⟨hdom ▸ (RELAT_1.dom_iff _ _).mpr ⟨y, hp⟩, (ZFMISC_1.th87.mp (hD4.1.1.2 _ hp_cl)).2⟩
    · exact (FUNCT_2.def1 _ _ _).mpr ⟨fun _ => hdom, fun h0 => False.elim (hCSne h0)⟩
  have hcorestr_fn := WAYBEL_1.corestr_isFunctionOf hD6.1 hCSne hres_fn
  have hIm_eq := th28 hLne hP hC
  have hIm_ne : ¬ STRUCT_0.isEmpty (YELLOW_2.Image (YELLOW_7.opp (ClosureSystems L))
      (RELAT_1.restrict (ClImageMap L) (DsupClOpers L).carrier)).toOneSorted := by
    rw [hIm_eq]; exact hD7.1
  have hcorestr_eq : WAYBEL_1.corestr (YELLOW_7.opp (ClosureSystems L))
      (RELAT_1.restrict (ClImageMap L) (DsupClOpers L).carrier) =
      RELAT_1.restrict (ClImageMap L) (DsupClOpers L).carrier :=
    WAYBEL_1.th30 hres_fn.1.1.1
  refine (WAYBEL_0.th66 hD6.1 hIm_ne hcorestr_fn).mpr ⟨?_, ?_, fun c1 c2 hc1 hc2 => ?_⟩
  · rw [hcorestr_eq]
    exact th7 hD4.1.1.1 (ClImageMap_isOneToOne hLne hP hC)
  · rw [hcorestr_eq]; rfl
  · rw [hcorestr_eq, FUNCT_1.th49 hD4.1.1.1.2 hc1, FUNCT_1.th49 hD4.1.1.1.2 hc2]
    have hiso := (WAYBEL_0.th66 (def1 hLne hP.1).1 hCSne hD4.1).mp (ClImageMap_isIsomorphic hLne hP hC)
    have hle1 : ORDERS_2.le (DsupClOpers L) c1 c2 ↔ ORDERS_2.le (ClOpers L) c1 c2 :=
      ⟨YELLOW_0.th59 hD6.2.1, fun h => YELLOW_0.th60 hD6.2.2.1 h hc1 hc2⟩
    have h1_mem : FUNCT_1.apply (ClImageMap L) c1 ∈ (YELLOW_2.Image (YELLOW_7.opp (ClosureSystems L))
        (RELAT_1.restrict (ClImageMap L) (DsupClOpers L).carrier)).carrier := by
      rw [← FUNCT_1.th49 hD4.1.1.1.2 hc1]
      exact (FUNCT_1.def3 hres_fn.1.1.2).mpr ⟨c1, (hres_fn.2.1 hCSne).symm ▸ hc1, rfl⟩
    have h2_mem : FUNCT_1.apply (ClImageMap L) c2 ∈ (YELLOW_2.Image (YELLOW_7.opp (ClosureSystems L))
        (RELAT_1.restrict (ClImageMap L) (DsupClOpers L).carrier)).carrier := by
      rw [← FUNCT_1.th49 hD4.1.1.1.2 hc2]
      exact (FUNCT_1.def3 hres_fn.1.1.2).mpr ⟨c2, (hres_fn.2.1 hCSne).symm ▸ hc2, rfl⟩
    have hle2 : ORDERS_2.le (YELLOW_2.Image (YELLOW_7.opp (ClosureSystems L))
          (RELAT_1.restrict (ClImageMap L) (DsupClOpers L).carrier))
          (FUNCT_1.apply (ClImageMap L) c1) (FUNCT_1.apply (ClImageMap L) c2) ↔
        ORDERS_2.le (YELLOW_7.opp (ClosureSystems L))
          (FUNCT_1.apply (ClImageMap L) c1) (FUNCT_1.apply (ClImageMap L) c2) :=
      ⟨YELLOW_0.th59 (YELLOW_0.th56 (FUNCT_2.functionOf_rng_sub hres_fn)).1,
       fun h => YELLOW_0.th60 (YELLOW_0.th56 (FUNCT_2.functionOf_rng_sub hres_fn)).2 h h1_mem h2_mem⟩
    rw [hle1, hle2]
    exact hiso.2.2 c1 c2 (hD6.2.1.1 c1 hc1) (hD6.2.1.1 c2 hc2)

/-- `WAYBEL10:29` (`Th29`) — `DsupClOpers L` and `(Subalgebras L) opp` are isomorphic. -/
theorem th29 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L) :
    WAYBEL_1.areIsomorphic (DsupClOpers L) (YELLOW_7.opp (Subalgebras L)) := by
  have hIm_eq := th28 hLne hP hC
  have hD4 := def4 hLne hP
  have hD6 := def6 hLne hP.1
  have hCSne : ¬ STRUCT_0.isEmpty (YELLOW_7.opp (ClosureSystems L)).toOneSorted := (def3 L).1
  have hdom_cl : RELAT_1.dom (ClImageMap L) = (ClOpers L).carrier := hD4.1.2.1 hCSne
  have hres_fn : FUNCT_2.isFunctionOf (RELAT_1.restrict (ClImageMap L) (DsupClOpers L).carrier)
      (DsupClOpers L).carrier (YELLOW_7.opp (ClosureSystems L)).carrier := by
    have hfn := FUNCT_1.restrict_isFunction hD4.1.1.1 (X := (DsupClOpers L).carrier)
    have hdom : RELAT_1.dom (RELAT_1.restrict (ClImageMap L) (DsupClOpers L).carrier) = (DsupClOpers L).carrier := by
      rw [RELAT_1.th61, hdom_cl, XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hD6.2.1.1
    refine ⟨⟨hfn, fun p hp => ?_⟩, ?_⟩
    · obtain ⟨x, y, rfl⟩ := hfn.1 p hp
      have hp_cl : TARSKI.pair x y ∈ ClImageMap L := RELAT_1.th59 _ hp
      exact ZFMISC_1.th87.mpr ⟨hdom ▸ (RELAT_1.dom_iff _ _).mpr ⟨y, hp⟩, (ZFMISC_1.th87.mp (hD4.1.1.2 _ hp_cl)).2⟩
    · exact (FUNCT_2.def1 _ _ _).mpr ⟨fun _ => hdom, fun h0 => False.elim (hCSne h0)⟩
  refine ⟨WAYBEL_1.corestr (YELLOW_7.opp (ClosureSystems L))
            (RELAT_1.restrict (ClImageMap L) (DsupClOpers L).carrier), ?_, ?_⟩
  · rw [← hIm_eq]; exact WAYBEL_1.corestr_isFunctionOf hD6.1 hCSne hres_fn
  · rw [← hIm_eq]; exact corestr_ClImageMap_isIsomorphic hLne hP hC

end WAYBEL10
