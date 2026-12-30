module

public import MizarCCL.FINSET_1
public import MizarCCL.WELLORD2
public import MizarCCL.ORDINAL3
public import MizarCCL.FUNCOP_1
public import MizarCCL.MCART_1

/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/card_1.miz`.
Authors: Grzegorz Bancerek (Mizar), Lars Warren Ericson (Lean 4).
-/

/-!
# Cardinal Numbers

Faithful 1–1 Lean rendering of Mizar article `CARD_1` (queue index 36,
`vendor/mml/card_1.miz`). Covers all 70 absolute theorem slots
(`th1`–`th70`), definitions `def1`–`def7` (`isCardinal`, `card`,
`nextcard`, `isLimitCardinal`, `alef`, `Segm`, `isNElement`),
lemmas `lm1`–`lm4`, schemes `sch_CardinalInd` and
`sch_CardinalCompInd`, and the registration claims. There are no
canceled slots in the source.
-/

@[expose] public section

universe u

open TarskiSet TARSKI XBOOLE_0

namespace CARD_1

private theorem eq_of_mem {A B : TarskiSet.{u}}
    (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  TARSKI.extensionality h

private theorem subset_refl (X : TarskiSet.{u}) : X ⊆ X :=
  fun _ h => h

private theorem mem_of_mem_of_subset {x A B : TarskiSet.{u}}
    (hx : x ∈ A) (hAB : A ⊆ B) : x ∈ B :=
  hAB x hx

/-- Mizar `0` (synonym for `{}`). -/
noncomputable def num0 : TarskiSet.{u} := (∅ : TarskiSet.{u})

noncomputable def num1 : TarskiSet.{u} := ORDINAL1.succ num0
noncomputable def num2 : TarskiSet.{u} := ORDINAL1.succ num1
noncomputable def num3 : TarskiSet.{u} := ORDINAL1.succ num2
noncomputable def num4 : TarskiSet.{u} := ORDINAL1.succ num3
noncomputable def num5 : TarskiSet.{u} := ORDINAL1.succ num4
noncomputable def num6 : TarskiSet.{u} := ORDINAL1.succ num5
noncomputable def num7 : TarskiSet.{u} := ORDINAL1.succ num6
noncomputable def num8 : TarskiSet.{u} := ORDINAL1.succ num7
noncomputable def num9 : TarskiSet.{u} := ORDINAL1.succ num8
noncomputable def num10 : TarskiSet.{u} := ORDINAL1.succ num9

/-! ## Cardinal numbers (`Def1`) -/

/-- `CARD_1:def 1` — a cardinal is an initial ordinal. -/
def isCardinal (IT : TarskiSet.{u}) : Prop :=
  ∃ B, ORDINAL1.isOrdinal B ∧ IT = B ∧
    ∀ A, ORDINAL1.isOrdinal A → TARSKI.are_equipotent A B → B ⊆ A

theorem def1 (IT : TarskiSet.{u}) :
    isCardinal IT ↔
      ∃ B, ORDINAL1.isOrdinal B ∧ IT = B ∧
        ∀ A, ORDINAL1.isOrdinal A → TARSKI.are_equipotent A B → B ⊆ A :=
  Iff.rfl

/-- Registration: every cardinal is an ordinal. -/
theorem cardinal_isOrdinal {M : TarskiSet.{u}} (hM : isCardinal M) :
    ORDINAL1.isOrdinal M := by
  obtain ⟨B, hB, rfl, _⟩ := hM
  exact hB

/-- Registration: the empty set is cardinal. -/
theorem empty_isCardinal : isCardinal (∅ : TarskiSet.{u}) :=
  ⟨∅, ORDINAL1.empty_isOrdinal, rfl, fun _ _ _ => XBOOLE_1.th2⟩

/-- Registration: a cardinal exists. -/
theorem cardinal_exists : ∃ M : TarskiSet.{u}, isCardinal M :=
  ⟨∅, empty_isCardinal⟩

/-- `CARD_1:1` (`Th1`): every set is equipotent to some ordinal. -/
theorem th1 (X : TarskiSet.{u}) :
    ∃ A, ORDINAL1.isOrdinal A ∧ TARSKI.are_equipotent X A := by
  obtain ⟨R, hwo⟩ := WELLORD2.th17 X
  obtain ⟨hfield, hRwo⟩ := WELLORD2.th16 hwo
  let S := WELLORD1.restrict2 R X
  let A := WELLORD2.order_type_of hRwo
  have hA : ORDINAL1.isOrdinal A := WELLORD2.order_type_of_ordinal hRwo
  have hiso : WELLORD1.areIsomorphic S (WELLORD2.RelIncl A) := WELLORD2.def2 hRwo
  obtain ⟨f, hf_iso⟩ := hiso
  have hfieldA : RELAT_1.field (WELLORD2.RelIncl A) = A := (WELLORD2.def1 A).1
  have heq : TARSKI.are_equipotent X A :=
    (WELLORD2.are_equipotent_fun X A).mpr
      ⟨f, hf_iso.1, hf_iso.2.2.2.1, hf_iso.2.1.trans hfield,
        hf_iso.2.2.1.trans hfieldA⟩
  exact ⟨A, hA, heq⟩

/-- `CARD_1:2` (`Th2`): cardinals are equal iff equipotent. -/
theorem th2 {M N : TarskiSet.{u}} (hM : isCardinal M) (hN : isCardinal N) :
    M = N ↔ TARSKI.are_equipotent M N := by
  constructor
  · rintro rfl
    exact WELLORD2.are_equipotent_refl M
  · intro heq
    obtain ⟨_, hMo, rfl, hMmin⟩ := hM
    obtain ⟨_, hNo, rfl, hNmin⟩ := hN
    exact XBOOLE_0.eq_iff_subset.mpr
      ⟨hMmin N hNo (WELLORD2.are_equipotent_symm heq), hNmin M hMo heq⟩

/-- `CARD_1:3` (unlabeled): for cardinals, `M ∈ N ↔ M ⊆ N ∧ M ≠ N`. -/
theorem th3 {M N : TarskiSet.{u}} (hM : isCardinal M) (hN : isCardinal N) :
    M ∈ N ↔ M ⊆ N ∧ M ≠ N := by
  have hMo := cardinal_isOrdinal hM
  have hNo := cardinal_isOrdinal hN
  constructor
  · intro hMN
    exact ⟨hNo.1 M hMN, fun heq => ORDINAL1.th5 (heq ▸ hMN) (subset_refl M)⟩
  · rintro ⟨hsub, hne⟩
    exact ORDINAL1.th11 hMo.1 hNo ⟨hsub, hne⟩

/-- `CARD_1:4` (unlabeled): for cardinals, `M ∈ N ↔ ¬ N ⊆ M`. -/
theorem th4 {M N : TarskiSet.{u}} (hM : isCardinal M) (hN : isCardinal N) :
    M ∈ N ↔ ¬ N ⊆ M := by
  have hMo := cardinal_isOrdinal hM
  have hNo := cardinal_isOrdinal hN
  constructor
  · exact ORDINAL1.th5
  · intro hnsub
    rcases ORDINAL1.th16 hNo hMo with hNM | hMN
    · exact (hnsub hNM).elim
    · exact hMN

/-! ## Cardinality `card X` (`Def2`) -/

theorem card_exists (X : TarskiSet.{u}) :
    ∃ M, isCardinal M ∧ TARSKI.are_equipotent X M := by
  obtain ⟨A0, hA0, hXA0⟩ := th1 X
  obtain ⟨M, hMo, hXM, hmin⟩ :=
    ORDINAL1.sch_OrdinalMin (fun A => TARSKI.are_equipotent X A) ⟨A0, hA0, hXA0⟩
  have hMcard : isCardinal M :=
    ⟨M, hMo, rfl, fun A hAo hAM =>
      hmin A hAo (WELLORD2.th15 hXM (WELLORD2.are_equipotent_symm hAM))⟩
  exact ⟨M, hMcard, hXM⟩

/-- `CARD_1:def 2` — cardinality of a set `X`. -/
noncomputable def card (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (card_exists X)

theorem card_isCardinal (X : TarskiSet.{u}) : isCardinal (card X) :=
  (Classical.choose_spec (card_exists X)).1

theorem def2 (X : TarskiSet.{u}) : TARSKI.are_equipotent X (card X) :=
  (Classical.choose_spec (card_exists X)).2

theorem card_eq_iff {X M : TarskiSet.{u}} (hM : isCardinal M) :
    card X = M ↔ TARSKI.are_equipotent X M := by
  constructor
  · rintro rfl; exact def2 X
  · intro hXM
    exact (th2 (card_isCardinal X) hM).mpr
      (WELLORD2.th15 (WELLORD2.are_equipotent_symm (def2 X)) hXM)

theorem card_of_cardinal {M : TarskiSet.{u}} (hM : isCardinal M) :
    card M = M :=
  (card_eq_iff hM).mpr (WELLORD2.are_equipotent_refl M)

theorem card_projective (X : TarskiSet.{u}) : card (card X) = card X :=
  card_of_cardinal (card_isCardinal X)

/-- `CARD_1:26` (`Th26`): a set equipotent to `∅` is `∅`. -/
theorem th26 {X : TarskiSet.{u}} (h : TARSKI.are_equipotent X (∅ : TarskiSet.{u})) :
    X = (∅ : TarskiSet.{u}) := by
  obtain ⟨f, _, _, hdom, hrng⟩ := (WELLORD2.are_equipotent_fun X ∅).mp h
  apply eq_of_mem
  intro x
  constructor
  · intro hx
    have hxdom : x ∈ RELAT_1.dom f := hdom.symm ▸ hx
    obtain ⟨y, hp⟩ := (RELAT_1.dom_iff f x).mp hxdom
    have hyrng : y ∈ RELAT_1.rng f := (RELAT_1.rng_iff f y).mpr ⟨x, hp⟩
    exact ((XBOOLE_0.empty_iff y).mp (hrng ▸ hyrng)).elim
  · intro hx; exact ((XBOOLE_0.empty_iff x).mp hx).elim

/-- `CARD_1:27` (unlabeled): `card ∅ = ∅`. -/
theorem th27 : card (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  card_of_cardinal empty_isCardinal

/-- Registration: `card ∅` is empty. -/
theorem card_empty_isEmpty {X : TarskiSet.{u}} (hX : X = (∅ : TarskiSet.{u})) :
    card X = (∅ : TarskiSet.{u}) :=
  hX ▸ th27

/-- Registration: `card X` is nonempty for nonempty `X`. -/
theorem card_nonempty {X : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u})) :
    card X ≠ (∅ : TarskiSet.{u}) := by
  intro hc
  exact hX (th26 (hc ▸ def2 X))

/-- `CARD_1:5` (`Th5`): equipotence iff equal cardinality. -/
theorem th5 (X Y : TarskiSet.{u}) :
    TARSKI.are_equipotent X Y ↔ card X = card Y := by
  constructor
  · intro hXY
    exact (th2 (card_isCardinal X) (card_isCardinal Y)).mpr
      (WELLORD2.th15 (WELLORD2.are_equipotent_symm (def2 X))
        (WELLORD2.th15 hXY (def2 Y)))
  · intro heq
    exact WELLORD2.th15 (def2 X) (heq ▸ WELLORD2.are_equipotent_symm (def2 Y))

/-- `CARD_1:6` (`Th6`): well-ordering field is equipotent to its order type. -/
theorem th6 {R : TarskiSet.{u}} (hR : WELLORD1.isWellOrdering R) :
    TARSKI.are_equipotent (RELAT_1.field R) (WELLORD2.order_type_of hR) := by
  obtain ⟨f, hf_iso⟩ := WELLORD2.def2 hR
  have hfieldA : RELAT_1.field (WELLORD2.RelIncl (WELLORD2.order_type_of hR)) =
      WELLORD2.order_type_of hR :=
    (WELLORD2.def1 _).1
  exact (WELLORD2.are_equipotent_fun _ _).mpr
    ⟨f, hf_iso.1, hf_iso.2.2.2.1, hf_iso.2.1, hf_iso.2.2.1.trans hfieldA⟩

/-- `CARD_1:7` (`Th7`): `X ⊆ M → card X ⊆ M`. -/
theorem th7 {X M : TarskiSet.{u}} (hM : isCardinal M) (hXM : X ⊆ M) :
    card X ⊆ M := by
  have hMo := cardinal_isOrdinal hM
  have hwo : WELLORD1.isWellOrdering (WELLORD2.RelIncl X) := WELLORD2.th8 hMo hXM
  have hot_sub : WELLORD2.order_type_of hwo ⊆ M := WELLORD2.th14 hMo hXM
  have hfieldX : RELAT_1.field (WELLORD2.RelIncl X) = X := (WELLORD2.def1 X).1
  have heq : TARSKI.are_equipotent X (WELLORD2.order_type_of hwo) := by
    have h := th6 hwo
    rwa [hfieldX] at h
  have hcard_sub : card X ⊆ WELLORD2.order_type_of hwo := by
    obtain ⟨_, _, hce, hmin⟩ := card_isCardinal X
    rw [hce]
    exact hmin (WELLORD2.order_type_of hwo) (WELLORD2.order_type_of_ordinal hwo)
      (WELLORD2.th15 (WELLORD2.are_equipotent_symm heq) (hce ▸ def2 X))
  exact XBOOLE_1.th1 hcard_sub hot_sub

/-- `CARD_1:8` (`Th8`): `card A ⊆ A` for any ordinal `A`. -/
theorem th8 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) : card A ⊆ A := by
  obtain ⟨_, _, hce, hmin⟩ := card_isCardinal A
  rw [hce]
  exact hmin A hA (hce ▸ def2 A)

/-- `CARD_1:9` (unlabeled): `X ∈ M → card X ∈ M`. -/
theorem th9 {X M : TarskiSet.{u}} (hM : isCardinal M) (hXM : X ∈ M) :
    card X ∈ M := by
  have hMo := cardinal_isOrdinal hM
  have hXo : ORDINAL1.isOrdinal X := ORDINAL1.th13 hMo hXM
  have hsub := th8 hXo
  by_cases heq : card X = X
  · exact heq.symm ▸ hXM
  · exact hMo.1 X hXM (card X) (ORDINAL1.th11 (cardinal_isOrdinal (card_isCardinal X)).1 hXo ⟨hsub, heq⟩)

/-- `CARD_1:10` (`Th10`, Cantor–Bernstein): `card X ⊆ card Y` iff an injection `X → Y` exists. -/
theorem th10 (X Y : TarskiSet.{u}) :
    card X ⊆ card Y ↔
      ∃ f, FUNCT_1.isFunction f ∧ FUNCT_1.isOneToOne f ∧
        RELAT_1.dom f = X ∧ RELAT_1.rng f ⊆ Y := by
  constructor
  · intro hsub
    obtain ⟨g, hg, hg1, hdg, hrg⟩ := (WELLORD2.are_equipotent_fun X (card X)).mp (def2 X)
    obtain ⟨h, hh, hh1, hdh, hrh⟩ :=
      (WELLORD2.are_equipotent_fun (card Y) Y).mp (WELLORD2.are_equipotent_symm (def2 Y))
    have hrg_sub : RELAT_1.rng g ⊆ RELAT_1.dom h := by
      rw [hrg, hdh]; exact hsub
    refine ⟨RELAT_1.comp g h, FUNCT_1.comp_isFunction hg hh,
      FUNCT_1.th24 hg.2 hh.2 hg1 hh1,
      (RELAT_1.th27 hrg_sub).trans hdg, ?_⟩
    rw [← hrh]
    exact RELAT_1.th26
  · rintro ⟨f, hf, hf1, hdf, hrf⟩
    obtain ⟨g, hg, hg1, hdg, hrg⟩ :=
      (WELLORD2.are_equipotent_fun Y (card Y)).mp (def2 Y)
    have hrf_sub : RELAT_1.rng f ⊆ RELAT_1.dom g := hdg.symm ▸ hrf
    let k := RELAT_1.comp f g
    have hk : FUNCT_1.isFunction k := FUNCT_1.comp_isFunction hf hg
    have hk1 : FUNCT_1.isOneToOne k := FUNCT_1.th24 hf.2 hg.2 hf1 hg1
    have hdk : RELAT_1.dom k = X := (RELAT_1.th27 hrf_sub).trans hdf
    have heq : TARSKI.are_equipotent X (RELAT_1.rng k) :=
      (WELLORD2.are_equipotent_fun X (RELAT_1.rng k)).mpr ⟨k, hk, hk1, hdk, rfl⟩
    have hrk_sub : RELAT_1.rng k ⊆ card Y := hrg ▸ RELAT_1.th26
    rw [(th5 X (RELAT_1.rng k)).mp heq]
    exact th7 (card_isCardinal Y) hrk_sub

/-- `CARD_1:11` (`Th11`): `X ⊆ Y → card X ⊆ card Y`. -/
theorem th11 {X Y : TarskiSet.{u}} (hXY : X ⊆ Y) : card X ⊆ card Y := by
  rw [th10]
  refine ⟨RELAT_1.id X, FUNCT_1.id_isFunction X, fun a b ha hb heq => by
      have haX : a ∈ X := (RELAT_1.th45 (X := X)).1 ▸ ha
      have hbX : b ∈ X := (RELAT_1.th45 (X := X)).1 ▸ hb
      rw [FUNCT_1.th18 haX, FUNCT_1.th18 hbX] at heq; exact heq,
    (RELAT_1.th45 (X := X)).1, (RELAT_1.th45 (X := X)).2.symm ▸ hXY⟩

/-- `CARD_1:12` (`Th12`): `card X ⊆ card Y` iff a surjection from `Y` covers `X`. -/
theorem th12 (X Y : TarskiSet.{u}) :
    card X ⊆ card Y ↔
      ∃ f, FUNCT_1.isFunction f ∧ RELAT_1.dom f = Y ∧ X ⊆ RELAT_1.rng f := by
  constructor
  · intro hsub
    by_cases hX : X = (∅ : TarskiSet.{u})
    · subst hX
      refine ⟨FUNCOP_1.mapsTo Y (∅ : TarskiSet.{u}),
        FUNCOP_1.mapsTo_isFunction Y ∅, FUNCOP_1.mapsTo_dom Y ∅, XBOOLE_1.th2⟩
    · obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hX
      obtain ⟨g, hg, hg1, hdg, hrg⟩ := (th10 X Y).mp hsub
      let ginv := FUNCT_1.inv g
      have hginv : FUNCT_1.isFunction ginv := FUNCT_1.inv_isFunction hg hg1
      have hdginv : RELAT_1.dom ginv = RELAT_1.rng g := (FUNCT_1.th33 hg1).1.symm
      have hrginv : RELAT_1.rng ginv = X := (FUNCT_1.th33 hg1).2.symm.trans hdg
      let F : TarskiSet.{u} → TarskiSet.{u} := fun y =>
        have := Classical.propDecidable (y ∈ RELAT_1.rng g)
        if y ∈ RELAT_1.rng g then FUNCT_1.apply ginv y else x0
      obtain ⟨f, hf, hdf, hvf⟩ := FUNCT_1.sch_Lambda Y F
      refine ⟨f, hf, hdf, ?_⟩
      intro x hx
      have hxd : x ∈ RELAT_1.dom g := hdg.symm ▸ hx
      have hgx_rng : FUNCT_1.apply g x ∈ RELAT_1.rng g := FUNCT_1.th3 hg.2 hxd
      have hgx_Y : FUNCT_1.apply g x ∈ Y := hrg _ hgx_rng
      have hfgx : FUNCT_1.apply f (FUNCT_1.apply g x) = x := by
        rw [hvf _ hgx_Y]
        have := Classical.propDecidable (FUNCT_1.apply g x ∈ RELAT_1.rng g)
        simp only [F, ite_eq_left hgx_rng]
        have hp : TARSKI.pair x (FUNCT_1.apply g x) ∈ g := (FUNCT_1.th1 hg.2).mpr ⟨hxd, rfl⟩
        have hpinv : TARSKI.pair (FUNCT_1.apply g x) x ∈ ginv := (RELAT_1.def7 g _ _).mpr hp
        exact ((FUNCT_1.th1 hginv.2).mp hpinv).2.symm
      rw [← hfgx]
      exact FUNCT_1.th3 hf.2 (hdf.symm ▸ hgx_Y)
  · rintro ⟨f, hf, hdf, hXrng⟩
    let M : TarskiSet.{u} → TarskiSet.{u} := fun x =>
      RELAT_1.invimage f (TARSKI.singleton x)
    have hM_ne : ∀ x, x ∈ X → ∃ y, y ∈ Y ∧ y ∈ M x := by
      intro x hx
      obtain ⟨y, hyd, hfy⟩ := (FUNCT_1.def3 hf.2).mp (hXrng x hx)
      refine ⟨y, hdf ▸ hyd, ?_⟩
      exact (FUNCT_1.def7 hf.2).mpr ⟨hyd, (singleton_iff x _).mpr hfy.symm⟩
    obtain ⟨g, hg, hdg, _, hvg⟩ :=
      FUNCT_1.sch_NonUniqBoundFuncEx X Y (fun x y => y ∈ M x) hM_ne
    have hg1 : FUNCT_1.isOneToOne g := by
      intro x1 x2 hx1 hx2 heq
      have hx1X : x1 ∈ X := hdg ▸ hx1
      have hx2X : x2 ∈ X := hdg ▸ hx2
      have h1 := (FUNCT_1.def7 hf.2).mp (hvg x1 hx1X)
      have h2 := (FUNCT_1.def7 hf.2).mp (hvg x2 hx2X)
      have e1 : FUNCT_1.apply f (FUNCT_1.apply g x1) = x1 := (singleton_iff x1 _).mp h1.2
      have e2 : FUNCT_1.apply f (FUNCT_1.apply g x2) = x2 := (singleton_iff x2 _).mp h2.2
      rw [← e1, heq, e2]
    have hrgY : RELAT_1.rng g ⊆ Y := by
      intro y hy
      obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hg.2).mp hy
      have hmx := (FUNCT_1.def7 hf.2).mp (hvg x (hdg ▸ hxd))
      exact hdf ▸ hmx.1
    exact (th10 X Y).mpr ⟨g, hg, hg1, hdg, hrgY⟩

/-- `CARD_1:13` (`Th13`): no set is equipotent to its power set. -/
theorem th13 (X : TarskiSet.{u}) :
    ¬ TARSKI.are_equipotent X (ZFMISC_1.bool X) := by
  intro heq
  obtain ⟨f, hf, _, hdf, hrf⟩ := (WELLORD2.are_equipotent_fun X (ZFMISC_1.bool X)).mp heq
  obtain ⟨Y, hY⟩ := XBOOLE_0.sch_separation X (fun x => x ∉ FUNCT_1.apply f x)
  have hYsub : Y ⊆ X := fun x hx => ((hY x).mp hx).1
  have hYbool : Y ∈ ZFMISC_1.bool X := (ZFMISC_1.def1 X Y).mpr hYsub
  obtain ⟨x, hxd, hfx⟩ := (FUNCT_1.def3 hf.2).mp (hrf.symm ▸ hYbool)
  have hxX : x ∈ X := hdf ▸ hxd
  by_cases hxY : x ∈ Y
  · exact ((hY x).mp hxY).2 (hfx ▸ hxY)
  · exact hxY ((hY x).mpr ⟨hxX, fun h => hxY (hfx.symm ▸ h)⟩)

/-- `CARD_1:14` (`Th14`, Cantor's Theorem): `card X ∈ card (bool X)`. -/
theorem th14 (X : TarskiSet.{u}) :
    card X ∈ card (ZFMISC_1.bool X) := by
  apply (th3 (card_isCardinal X) (card_isCardinal (ZFMISC_1.bool X))).mpr
  refine ⟨?_, ?_⟩
  · rw [th10]
    obtain ⟨f, hf, hdf, hvf⟩ := FUNCT_1.sch_Lambda X TARSKI.singleton
    refine ⟨f, hf, ?_, hdf, ?_⟩
    · intro x1 x2 hx1 hx2 heq
      rw [hvf x1 (hdf ▸ hx1), hvf x2 (hdf ▸ hx2)] at heq
      exact ZFMISC_1.th3 (heq ▸ subset_refl _)
    · intro y hy
      obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
      rw [hvf x (hdf ▸ hxd)]
      exact (ZFMISC_1.def1 X _).mpr (ZFMISC_1.th31.mpr (hdf ▸ hxd))
  · intro heq
    exact th13 X ((th5 X (ZFMISC_1.bool X)).mpr heq)

/-! ## Successor cardinal `nextcard` (`Def3`) -/

theorem nextcard_exists (X : TarskiSet.{u}) :
    ∃ M, isCardinal M ∧ card X ∈ M ∧
      ∀ N, isCardinal N → card X ∈ N → M ⊆ N := by
  have hex : ∃ A, ORDINAL1.isOrdinal A ∧ (isCardinal A ∧ card X ∈ A) :=
    ⟨card (ZFMISC_1.bool X), cardinal_isOrdinal (card_isCardinal _),
      card_isCardinal _, th14 X⟩
  obtain ⟨M, _, ⟨hMcard, hXlt⟩, hmin⟩ :=
    ORDINAL1.sch_OrdinalMin (fun A => isCardinal A ∧ card X ∈ A) hex
  exact ⟨M, hMcard, hXlt, fun N hN hXN => hmin N (cardinal_isOrdinal hN) ⟨hN, hXN⟩⟩

/-- `CARD_1:def 3` — least cardinal strictly greater than `card X`. -/
noncomputable def nextcard (X : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (nextcard_exists X)

theorem nextcard_isCardinal (X : TarskiSet.{u}) : isCardinal (nextcard X) :=
  (Classical.choose_spec (nextcard_exists X)).1

theorem def3 (X : TarskiSet.{u}) :
    card X ∈ nextcard X ∧
      ∀ M, isCardinal M → card X ∈ M → nextcard X ⊆ M :=
  (Classical.choose_spec (nextcard_exists X)).2

theorem nextcard_eq_iff {X M : TarskiSet.{u}} (hM : isCardinal M) :
    nextcard X = M ↔
      card X ∈ M ∧ ∀ N, isCardinal N → card X ∈ N → M ⊆ N := by
  constructor
  · rintro rfl; exact def3 X
  · rintro ⟨hXM, hmin⟩
    exact XBOOLE_0.eq_iff_subset.mpr
      ⟨(def3 X).2 M hM hXM, hmin (nextcard X) (nextcard_isCardinal X) (def3 X).1⟩

/-- `CARD_1:15` (unlabeled): `∅ ∈ nextcard X`. -/
theorem th15 (X : TarskiSet.{u}) : (∅ : TarskiSet.{u}) ∈ nextcard X := by
  have hnc := cardinal_isOrdinal (nextcard_isCardinal X)
  have hcx := (def3 X).1
  by_cases heq : card X = (∅ : TarskiSet.{u})
  · exact heq ▸ hcx
  · exact hnc.1 (card X) hcx ∅ (ORDINAL1.th11 ORDINAL1.empty_isOrdinal.1 (cardinal_isOrdinal (card_isCardinal X)) ⟨XBOOLE_1.th2, Ne.symm heq⟩)

/-- `CARD_1:16` (`Th16`): `card X = card Y → nextcard X = nextcard Y`. -/
theorem th16 {X Y : TarskiSet.{u}} (h : card X = card Y) :
    nextcard X = nextcard Y := by
  apply (nextcard_eq_iff (nextcard_isCardinal Y)).mpr
  rw [h]
  exact def3 Y

/-- `CARD_1:17` (`Th17`): equipotent sets have the same `nextcard`. -/
theorem th17 {X Y : TarskiSet.{u}} (h : TARSKI.are_equipotent X Y) :
    nextcard X = nextcard Y :=
  th16 ((th5 X Y).mp h)

/-- `CARD_1:18` (`Th18`): `A ∈ nextcard A` for any ordinal `A`. -/
theorem th18 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    A ∈ nextcard A := by
  apply Classical.byContradiction
  intro hnot
  have hnc := nextcard_isCardinal A
  have hnco := cardinal_isOrdinal hnc
  have hsub : nextcard A ⊆ A := by
    rcases ORDINAL1.th16 hnco hA with h | h
    · exact h
    · exact (hnot h).elim
  have hle : card (nextcard A) ⊆ card A := th11 hsub
  rw [card_of_cardinal hnc] at hle
  exact ORDINAL1.th5 (def3 A).1 hle

/-! ## Limit cardinals and Aleph function (`Def4`, `Def5`) -/

/-- `CARD_1:def 4` — limit cardinal. -/
def isLimitCardinal (M : TarskiSet.{u}) : Prop :=
  ¬ ∃ N, isCardinal N ∧ M = nextcard N

theorem def4 (M : TarskiSet.{u}) :
    isLimitCardinal M ↔ ¬ ∃ N, isCardinal N ∧ M = nextcard N :=
  Iff.rfl

noncomputable def alefC : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} :=
  fun _ x => nextcard (TARSKI.union (TARSKI.singleton x))

noncomputable def alefD : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} :=
  fun _ S => card (ORDINAL2.sup (RELAT_1.rng S))

theorem alef_rec_exists (A : TarskiSet.{u}) (hA : ORDINAL1.isOrdinal A) :
    ∃ x, ORDINAL2.RecWitness A x (card ORDINAL1.omega) alefC alefD :=
  (ORDINAL2.sch_TSDef hA alefC alefD).1

/-- `CARD_1:def 5` — the aleph transfinite sequence `alef A`. -/
noncomputable def alef (A : TarskiSet.{u}) : TarskiSet.{u} :=
  have := Classical.propDecidable (ORDINAL1.isOrdinal A)
  if h : ORDINAL1.isOrdinal A then
    Classical.choose (alef_rec_exists A h)
  else (∅ : TarskiSet.{u})

theorem def5 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) (x : TarskiSet.{u}) :
    x = alef A ↔ ORDINAL2.RecWitness A x (card ORDINAL1.omega) alefC alefD := by
  have hspec : ORDINAL2.RecWitness A (alef A) (card ORDINAL1.omega) alefC alefD := by
    unfold alef
    rw [dite_eq_left hA]
    exact Classical.choose_spec (alef_rec_exists A hA)
  constructor
  · rintro rfl; exact hspec
  · intro hx
    exact (ORDINAL2.sch_TSDef hA alefC alefD).2 x (alef A) hx hspec

/-- `CARD_1:Lm1` — recursion equations for `alef`. -/
theorem lm1_zero : alef num0 = card ORDINAL1.omega :=
  ORDINAL2.sch_TSResult0 alef alefC alefD (fun _ hE x => def5 hE x)

theorem lm1_succ {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    alef (ORDINAL1.succ A) = nextcard (alef A) := by
  have h := ORDINAL2.sch_TSResultS alef alefC alefD (fun _ hE x => def5 hE x) A hA
  rw [h]
  simp only [alefC, ZFMISC_1.th25]

theorem lm1_limit {A S : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hne : A ≠ (∅ : TarskiSet.{u}))
    (hlim : ORDINAL1.isLimitOrdinal A)
    (hS : ORDINAL1.isTSequence S) (hdom : RELAT_1.dom S = A)
    (hval : ∀ B, B ∈ A → FUNCT_1.apply S B = alef B) :
    alef A = card (ORDINAL2.sup (RELAT_1.rng S)) :=
  ORDINAL2.sch_TSResultL alef alefC alefD (fun _ hE x => def5 hE x)
    hA hne hlim hS hdom (fun E _ hE => hval E hE)

/-- Registration: `alef A` is a cardinal for every ordinal `A`. -/
theorem alef_isCardinal {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    isCardinal (alef A) := by
  by_cases h0 : A = (∅ : TarskiSet.{u})
  · rw [h0]; exact lm1_zero ▸ card_isCardinal ORDINAL1.omega
  · by_cases hlim : ORDINAL1.isLimitOrdinal A
    · obtain ⟨S, hS, hdom, hval⟩ := ORDINAL2.sch_TSLambda hA alef
      rw [lm1_limit hA h0 hlim hS hdom (fun B hB => hval B (ORDINAL1.th13 hA hB) hB)]
      exact card_isCardinal _
    · obtain ⟨B, hBo, rfl⟩ := (ORDINAL1.th29 hA).mp hlim
      rw [lm1_succ hBo]
      exact nextcard_isCardinal _

/-- `CARD_1:19` (`Th19`): `alef (succ A) = nextcard (alef A)`. -/
theorem th19 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    alef (ORDINAL1.succ A) = nextcard (alef A) :=
  lm1_succ hA

/-- `CARD_1:20` (unlabeled): limit equation for `alef`. -/
theorem th20 {A S : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hne : A ≠ (∅ : TarskiSet.{u}))
    (hlim : ORDINAL1.isLimitOrdinal A)
    (hS : ORDINAL1.isTSequence S) (hdom : RELAT_1.dom S = A)
    (hval : ∀ B, B ∈ A → FUNCT_1.apply S B = alef B) :
    alef A = card (ORDINAL2.sup (RELAT_1.rng S)) :=
  lm1_limit hA hne hlim hS hdom hval

private theorem alef_mono_lt {A B : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B)
    (hAB : A ∈ B) : alef A ∈ alef B := by
  refine ORDINAL1.sch_TransfiniteInd
    (fun B => ∀ A, ORDINAL1.isOrdinal A → A ∈ B → alef A ∈ alef B)
    ?_ B hB A hA hAB
  intro B hBo ih A hAo hAB
  by_cases hlim : ORDINAL1.isLimitOrdinal B
  · have hBne : B ≠ (∅ : TarskiSet.{u}) := fun hemp =>
      (XBOOLE_0.empty_iff A).mp (hemp ▸ hAB)
    obtain ⟨S, hS, hdom, hval⟩ := ORDINAL2.sch_TSLambda hBo alef
    rw [lm1_limit hBo hBne hlim hS hdom (fun E hE => hval E (ORDINAL1.th13 hBo hE) hE)]
    have hsuccA_in : ORDINAL1.succ A ∈ B := (ORDINAL1.th28 hBo).mp hlim A hAB
    have hsA_rng : alef (ORDINAL1.succ A) ∈ RELAT_1.rng S := by
      rw [← hval _ (ORDINAL1.th17 hAo) hsuccA_in]
      exact FUNCT_1.th3 hS.1.2 (hdom.symm ▸ hsuccA_in)
    have hsup_mem : alef (ORDINAL1.succ A) ∈ ORDINAL2.sup (RELAT_1.rng S) :=
      ORDINAL2.th19 (cardinal_isOrdinal (alef_isCardinal (ORDINAL1.th17 hAo))) hsA_rng
    have hlt1 : alef A ∈ alef (ORDINAL1.succ A) := by
      rw [th19 hAo]
      have hc := (def3 (alef A)).1
      rw [card_of_cardinal (alef_isCardinal hAo)] at hc
      exact hc
    have hsup_ord : ORDINAL1.isOrdinal (ORDINAL2.sup (RELAT_1.rng S)) :=
      ORDINAL2.sup_isOrdinal _
    have hle : alef (ORDINAL1.succ A) ⊆ card (ORDINAL2.sup (RELAT_1.rng S)) := by
      -- Since alef (succ A) is a cardinal and alef (succ A) ⊆ sup (rng S):
      have hsub_sup : alef (ORDINAL1.succ A) ⊆ ORDINAL2.sup (RELAT_1.rng S) :=
        hsup_ord.1 _ hsup_mem
      have hc := th11 hsub_sup
      rw [card_of_cardinal (alef_isCardinal (ORDINAL1.th17 hAo))] at hc
      exact hc
    exact hle _ hlt1
  · have hBne : B ≠ (∅ : TarskiSet.{u}) := fun hemp =>
      (XBOOLE_0.empty_iff A).mp (hemp ▸ hAB)
    obtain ⟨C, hCo, rfl⟩ := (ORDINAL1.th29 hBo).mp hlim
    rw [th19 hCo]
    have hltC : alef C ∈ nextcard (alef C) := by
      have hc := (def3 (alef C)).1
      rw [card_of_cardinal (alef_isCardinal hCo)] at hc
      exact hc
    rw [ORDINAL1.succ_def, ZFMISC_1.th136] at hAB
    rcases hAB with hAC | rfl
    · exact (cardinal_isOrdinal (nextcard_isCardinal (alef C))).1 _ hltC _ (ih C (ORDINAL1.th6 C) A hAo hAC)
    · exact hltC

/-- `CARD_1:21` (`Th21`): `A ∈ B ↔ alef A ∈ alef B`. -/
theorem th21 {A B : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B) :
    A ∈ B ↔ alef A ∈ alef B := by
  constructor
  · exact alef_mono_lt hA hB
  · intro halef
    rcases ORDINAL1.th14 hA hB with hAB | rfl | hBA
    · exact hAB
    · exact (ORDINAL1.th5 halef (subset_refl _)).elim
    · have hrev := alef_mono_lt hB hA hBA
      exact (ORDINAL1.th5 halef ((cardinal_isOrdinal (alef_isCardinal hA)).1 _ hrev)).elim

/-- `CARD_1:22` (`Th22`): `alef` is injective. -/
theorem th22 {A B : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B)
    (heq : alef A = alef B) : A = B := by
  rcases ORDINAL1.th14 hA hB with hAB | hEq | hBA
  · have h := (th21 hA hB).mp hAB
    rw [heq] at h
    exact (ORDINAL1.th5 h (subset_refl _)).elim
  · exact hEq
  · have h := (th21 hB hA).mp hBA
    rw [heq] at h
    exact (ORDINAL1.th5 h (subset_refl _)).elim

/-- `CARD_1:23` (unlabeled): `A ⊆ B ↔ alef A ⊆ alef B`. -/
theorem th23 {A B : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hB : ORDINAL1.isOrdinal B) :
    A ⊆ B ↔ alef A ⊆ alef B := by
  constructor
  · intro hAB
    by_cases heq : A = B
    · exact heq ▸ subset_refl (alef A)
    · have hlt : A ∈ B := ORDINAL1.th11 hA.1 hB ⟨hAB, heq⟩
      exact (cardinal_isOrdinal (alef_isCardinal hB)).1 _ ((th21 hA hB).mp hlt)
  · intro halef
    apply Classical.byContradiction
    intro hnsub
    rcases ORDINAL1.th16 hA hB with hAB | hBA
    · exact hnsub hAB
    · exact ORDINAL1.th5 ((th21 hB hA).mp hBA) halef

/-! ## Equipotence and basic cardinal properties (`Th24`–`Th35`) -/

/-- `CARD_1:24` (unlabeled): sandwich theorem for equipotence. -/
theorem th24 {X Y Z : TarskiSet.{u}}
    (hXY : X ⊆ Y) (hYZ : Y ⊆ Z) (hXZ : TARSKI.are_equipotent X Z) :
    TARSKI.are_equipotent X Y ∧ TARSKI.are_equipotent Y Z := by
  have h1 : card X ⊆ card Y := th11 hXY
  have h2 : card Y ⊆ card Z := th11 hYZ
  have h3 : card X = card Z := (th5 X Z).mp hXZ
  have hXYc : card X = card Y := XBOOLE_0.eq_iff_subset.mpr ⟨h1, h3 ▸ h2⟩
  exact ⟨(th5 X Y).mpr hXYc, (th5 Y Z).mpr (hXYc.symm.trans h3)⟩

/-- `CARD_1:25` (unlabeled): `bool Y ⊆ X → card Y ∈ card X ∧ ¬ Y, X are_equipotent`. -/
theorem th25 {X Y : TarskiSet.{u}} (h : ZFMISC_1.bool Y ⊆ X) :
    card Y ∈ card X ∧ ¬ TARSKI.are_equipotent Y X := by
  have hle : card (ZFMISC_1.bool Y) ⊆ card X := th11 h
  have hlt : card Y ∈ card X := hle _ (th14 Y)
  refine ⟨hlt, fun heq => ?_⟩
  have hceq := (th5 Y X).mp heq
  rw [hceq] at hlt
  exact ORDINAL1.th5 hlt (subset_refl _)

/-- `CARD_1:28` (`Th28`): `X, {x} are_equipotent ↔ ∃ y, X = {y}`. -/
theorem th28 (X x : TarskiSet.{u}) :
    TARSKI.are_equipotent X (TARSKI.singleton x) ↔ ∃ y, X = TARSKI.singleton y := by
  constructor
  · intro heq
    obtain ⟨f, hf, hf1, hdf, hrf⟩ :=
      (WELLORD2.are_equipotent_fun X (TARSKI.singleton x)).mp heq
    have hx_rng : x ∈ RELAT_1.rng f := hrf.symm ▸ (singleton_iff x x).mpr rfl
    obtain ⟨y, hyd, hfy⟩ := (FUNCT_1.def3 hf.2).mp hx_rng
    refine ⟨y, eq_of_mem fun z => ?_⟩
    rw [singleton_iff]
    constructor
    · intro hz
      have hzd : z ∈ RELAT_1.dom f := hdf.symm ▸ hz
      have hfz : FUNCT_1.apply f z = x :=
        (singleton_iff x _).mp (hrf ▸ FUNCT_1.th3 hf.2 hzd)
      exact hf1 z y hzd hyd (hfz.trans hfy)
    · rintro rfl; exact hdf ▸ hyd
  · rintro ⟨y, rfl⟩
    refine (WELLORD2.are_equipotent_fun (TARSKI.singleton y) (TARSKI.singleton x)).mpr ?_
    refine ⟨FUNCOP_1.mapsTo (TARSKI.singleton y) x,
      FUNCOP_1.mapsTo_isFunction _ _, ?_, FUNCOP_1.mapsTo_dom _ _, ?_⟩
    · intro a b ha hb _
      rw [FUNCOP_1.mapsTo_dom] at ha hb
      exact ((singleton_iff y a).mp ha).trans ((singleton_iff y b).mp hb).symm
    · exact FUNCOP_1.th8 (fun hemp => (XBOOLE_0.empty_iff y).mp (hemp ▸ (singleton_iff y y).mpr rfl))

/-- `CARD_1:29` (`Th29`): `card X = card {x} ↔ ∃ y, X = {y}`. -/
theorem th29 (X x : TarskiSet.{u}) :
    card X = card (TARSKI.singleton x) ↔ ∃ y, X = TARSKI.singleton y :=
  (th5 X (TARSKI.singleton x)).symm.trans (th28 X x)

/-- `CARD_1:49` (`Th49`): `1 = {0}`. -/
theorem th49 : num1 = TARSKI.singleton num0 := by
  unfold num1 num0
  rw [ORDINAL1.succ_def, XBOOLE_1.th12 XBOOLE_1.th2]

/-- `CARD_1:30` (`Th30`): `card {x} = 1`. -/
theorem th30 (x : TarskiSet.{u}) : card (TARSKI.singleton x) = num1 := by
  have h1card : isCardinal num1 := by
    refine ⟨num1, ORDINAL1.th17 ORDINAL1.empty_isOrdinal, rfl, fun A hAo heq => ?_⟩
    rw [th49] at heq ⊢
    obtain ⟨y, rfl⟩ := (th28 A num0).mp heq
    have h0in : num0 ∈ TARSKI.singleton y := by
      have hy0 : y = (∅ : TarskiSet.{u}) := by
        -- An ordinal that is a singleton {y} must have y = ∅ (since y ⊆ {y} and y ∉ y)
        have hsub : y ⊆ TARSKI.singleton y := hAo.1 y ((singleton_iff y y).mpr rfl)
        apply eq_of_mem
        intro z
        constructor
        · intro hz
          have hzy : z = y := (singleton_iff y z).mp (hsub z hz)
          exact (ORDINAL1.th5 (hzy ▸ hz) (subset_refl y)).elim
        · intro hz; exact ((XBOOLE_0.empty_iff z).mp hz).elim
      rw [hy0]; exact (singleton_iff _ _).mpr rfl
    exact ZFMISC_1.th31.mpr h0in
  apply (card_eq_iff h1card).mpr
  rw [th49]
  exact (th28 (TARSKI.singleton x) num0).mpr ⟨x, rfl⟩

/-- `CARD_1:31` (`Th31`): disjoint union preserves equipotence. -/
theorem th31 {X X1 Y Y1 : TarskiSet.{u}}
    (hX : XBOOLE_0.misses X X1) (hY : XBOOLE_0.misses Y Y1)
    (h1 : TARSKI.are_equipotent X Y) (h2 : TARSKI.are_equipotent X1 Y1) :
    TARSKI.are_equipotent (X ∪ X1) (Y ∪ Y1) := by
  obtain ⟨f, hf, hf1, hdf, hrf⟩ := (WELLORD2.are_equipotent_fun X Y).mp h1
  obtain ⟨g, hg, hg1, hdg, hrg⟩ := (WELLORD2.are_equipotent_fun X1 Y1).mp h2
  have hdisj : XBOOLE_0.misses (RELAT_1.dom f) (RELAT_1.dom g) := by
    rw [hdf, hdg]; exact hX
  have hu_fn : FUNCT_1.isFunction (f ∪ g) := GRFUNC_1.th13 hf hg hdisj
  have hdu : RELAT_1.dom (f ∪ g) = X ∪ X1 := by
    apply eq_of_mem; intro a
    rw [RELAT_1.dom_iff, XBOOLE_0.def3, ← hdf, ← hdg, RELAT_1.dom_iff, RELAT_1.dom_iff]
    constructor
    · rintro ⟨b, hab⟩
      rcases (XBOOLE_0.def3 f g _).mp hab with h1 | h2
      · exact Or.inl ⟨b, h1⟩
      · exact Or.inr ⟨b, h2⟩
    · rintro (⟨b, h1⟩ | ⟨b, h2⟩)
      · exact ⟨b, (XBOOLE_0.def3 f g _).mpr (Or.inl h1)⟩
      · exact ⟨b, (XBOOLE_0.def3 f g _).mpr (Or.inr h2)⟩
  have hru : RELAT_1.rng (f ∪ g) = Y ∪ Y1 := by
    apply eq_of_mem; intro b
    rw [RELAT_1.rng_iff, XBOOLE_0.def3, ← hrf, ← hrg, RELAT_1.rng_iff, RELAT_1.rng_iff]
    constructor
    · rintro ⟨a, hab⟩
      rcases (XBOOLE_0.def3 f g _).mp hab with h1 | h2
      · exact Or.inl ⟨a, h1⟩
      · exact Or.inr ⟨a, h2⟩
    · rintro (⟨a, h1⟩ | ⟨a, h2⟩)
      · exact ⟨a, (XBOOLE_0.def3 f g _).mpr (Or.inl h1)⟩
      · exact ⟨a, (XBOOLE_0.def3 f g _).mpr (Or.inr h2)⟩
  have hu1 : FUNCT_1.isOneToOne (f ∪ g) := by
    intro a b ha hb heq
    have hf_sub : f ⊆ f ∪ g := XBOOLE_1.th7
    have hg_sub : g ⊆ f ∪ g := by rw [XBOOLE_0.union_comm]; exact XBOOLE_1.th7
    have ha' : a ∈ X ∪ X1 := hdu ▸ ha
    have hb' : b ∈ X ∪ X1 := hdu ▸ hb
    rcases (XBOOLE_0.def3 X X1 a).mp ha' with haX | haX1
    · have ha_f : FUNCT_1.apply (f ∪ g) a = FUNCT_1.apply f a :=
        (((GRFUNC_1.th2 hf hu_fn).mp hf_sub).2 _ (hdf.symm ▸ haX)).symm
      rcases (XBOOLE_0.def3 X X1 b).mp hb' with hbX | hbX1
      · have hb_f : FUNCT_1.apply (f ∪ g) b = FUNCT_1.apply f b :=
          (((GRFUNC_1.th2 hf hu_fn).mp hf_sub).2 _ (hdf.symm ▸ hbX)).symm
        exact hf1 a b (hdf.symm ▸ haX) (hdf.symm ▸ hbX) (ha_f.symm.trans (heq.trans hb_f))
      · have hb_g : FUNCT_1.apply (f ∪ g) b = FUNCT_1.apply g b :=
          (((GRFUNC_1.th2 hg hu_fn).mp hg_sub).2 _ (hdg.symm ▸ hbX1)).symm
        have hyY : FUNCT_1.apply f a ∈ Y := hrf ▸ FUNCT_1.th3 hf.2 (hdf.symm ▸ haX)
        have hyY1 : FUNCT_1.apply f a ∈ Y1 := by
          rw [← ha_f, heq, hb_g]
          exact hrg ▸ FUNCT_1.th3 hg.2 (hdg.symm ▸ hbX1)
        have hinter : FUNCT_1.apply f a ∈ Y ∩ Y1 := (XBOOLE_0.def4 Y Y1 _).mpr ⟨hyY, hyY1⟩
        exact ((XBOOLE_0.empty_iff _).mp (hY ▸ hinter)).elim
    · have ha_g : FUNCT_1.apply (f ∪ g) a = FUNCT_1.apply g a :=
        (((GRFUNC_1.th2 hg hu_fn).mp hg_sub).2 _ (hdg.symm ▸ haX1)).symm
      rcases (XBOOLE_0.def3 X X1 b).mp hb' with hbX | hbX1
      · have hb_f : FUNCT_1.apply (f ∪ g) b = FUNCT_1.apply f b :=
          (((GRFUNC_1.th2 hf hu_fn).mp hf_sub).2 _ (hdf.symm ▸ hbX)).symm
        have hyY1 : FUNCT_1.apply g a ∈ Y1 := hrg ▸ FUNCT_1.th3 hg.2 (hdg.symm ▸ haX1)
        have hyY : FUNCT_1.apply g a ∈ Y := by
          rw [← ha_g, heq, hb_f]
          exact hrf ▸ FUNCT_1.th3 hf.2 (hdf.symm ▸ hbX)
        have hinter : FUNCT_1.apply g a ∈ Y ∩ Y1 := (XBOOLE_0.def4 Y Y1 _).mpr ⟨hyY, hyY1⟩
        exact ((XBOOLE_0.empty_iff _).mp (hY ▸ hinter)).elim
      · have hb_g : FUNCT_1.apply (f ∪ g) b = FUNCT_1.apply g b :=
          (((GRFUNC_1.th2 hg hu_fn).mp hg_sub).2 _ (hdg.symm ▸ hbX1)).symm
        exact hg1 a b (hdg.symm ▸ haX1) (hdg.symm ▸ hbX1) (ha_g.symm.trans (heq.trans hb_g))
  exact (WELLORD2.are_equipotent_fun _ _).mpr ⟨f ∪ g, hu_fn, hu1, hdu, hru⟩

/-- `CARD_1:32` (`Th32`): removing any single element from `X` yields equipotent sets. -/
theorem th32 {X x y : TarskiSet.{u}} (hx : x ∈ X) (hy : y ∈ X) :
    TARSKI.are_equipotent (X \ TARSKI.singleton x) (X \ TARSKI.singleton y) := by
  by_cases hxy : x = y
  · rw [hxy]; exact WELLORD2.are_equipotent_refl _
  · let F : TarskiSet.{u} → TarskiSet.{u} := fun z =>
      have := Classical.propDecidable (z = y)
      if z = y then x else z
    obtain ⟨f, hf, hdf, hvf⟩ := FUNCT_1.sch_Lambda (X \ TARSKI.singleton x) F
    refine (WELLORD2.are_equipotent_fun _ _).mpr ⟨f, hf, ?_, hdf, ?_⟩
    · intro a b ha hb heq
      have ha' := (XBOOLE_0.def5 X _ a).mp (hdf ▸ ha)
      have hb' := (XBOOLE_0.def5 X _ b).mp (hdf ▸ hb)
      have hax : a ≠ x := fun h => ha'.2 ((singleton_iff x a).mpr h)
      have hbx : b ≠ x := fun h => hb'.2 ((singleton_iff x b).mpr h)
      rw [hvf a (hdf ▸ ha), hvf b (hdf ▸ hb)] at heq
      simp only [F] at heq
      by_cases hay : a = y <;> by_cases hby : b = y
      · exact hay.trans hby.symm
      · simp only [ite_eq_left hay, ite_eq_right hby] at heq
        exact (hbx heq.symm).elim
      · simp only [ite_eq_right hay, ite_eq_left hby] at heq
        exact (hax heq).elim
      · simp only [ite_eq_right hay, ite_eq_right hby] at heq
        exact heq
    · apply eq_of_mem
      intro w
      rw [FUNCT_1.def3 hf.2, XBOOLE_0.def5]
      constructor
      · rintro ⟨a, had, rfl⟩
        have ha' := (XBOOLE_0.def5 X _ a).mp (hdf ▸ had)
        rw [hvf a (hdf ▸ had)]
        simp only [F]
        by_cases hay : a = y
        · simp only [ite_eq_left hay]
          exact ⟨hx, fun h => hxy ((singleton_iff y x).mp h)⟩
        · simp only [ite_eq_right hay]
          exact ⟨ha'.1, fun h => hay ((singleton_iff y a).mp h)⟩
      · rintro ⟨hwX, hwy⟩
        have hwy' : w ≠ y := fun h => hwy ((singleton_iff y w).mpr h)
        by_cases hwx : w = x
        · have hyD : y ∈ X \ TARSKI.singleton x :=
            (XBOOLE_0.def5 X _ y).mpr ⟨hy, fun h => hxy ((singleton_iff x y).mp h).symm⟩
          refine ⟨y, hdf.symm ▸ hyD, ?_⟩
          rw [hvf y hyD, hwx]; simp only [F, ite_eq_left rfl]
        · have hwD : w ∈ X \ TARSKI.singleton x :=
            (XBOOLE_0.def5 X _ w).mpr ⟨hwX, fun h => hwx ((singleton_iff x w).mp h)⟩
          refine ⟨w, hdf.symm ▸ hwD, ?_⟩
          rw [hvf w hwD]; simp only [F, ite_eq_right hwy']

/-- `CARD_1:33` (`Th33`): injective image of a subset of `dom f` is equipotent to it. -/
theorem th33 {X f : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hf1 : FUNCT_1.isOneToOne f)
    (hX : X ⊆ RELAT_1.dom f) :
    TARSKI.are_equipotent X (RELAT_1.image f X) := by
  let g := RELAT_1.restrict f X
  refine (WELLORD2.are_equipotent_fun X (RELAT_1.image f X)).mpr
    ⟨g, FUNCT_1.restrict_isFunction hf, FUNCT_1.th52 hf.2 hf1,
      RELAT_1.th62 hX, RELAT_1.th115⟩

/-- `CARD_1:34` (`Th34`): removing one element from each of two equipotent sets preserves equipotence. -/
theorem th34 {X Y x y : TarskiSet.{u}}
    (heq : TARSKI.are_equipotent X Y) (hx : x ∈ X) (hy : y ∈ Y) :
    TARSKI.are_equipotent (X \ TARSKI.singleton x) (Y \ TARSKI.singleton y) := by
  obtain ⟨f, hf, hf1, hdf, hrf⟩ := (WELLORD2.are_equipotent_fun X Y).mp heq
  have hfxY : FUNCT_1.apply f x ∈ Y := hrf ▸ FUNCT_1.th3 hf.2 (hdf.symm ▸ hx)
  have hsub : X \ TARSKI.singleton x ⊆ RELAT_1.dom f := by
    rw [hdf]; exact fun a ha => ((XBOOLE_0.def5 X _ a).mp ha).1
  have himg : RELAT_1.image f (X \ TARSKI.singleton x) =
      Y \ TARSKI.singleton (FUNCT_1.apply f x) := by
    apply eq_of_mem
    intro w
    rw [FUNCT_1.def6 hf.2, XBOOLE_0.def5]
    constructor
    · rintro ⟨a, had, haD, rfl⟩
      have ha' := (XBOOLE_0.def5 X _ a).mp haD
      refine ⟨hrf ▸ FUNCT_1.th3 hf.2 had, fun h => ?_⟩
      have heq_ax : a = x :=
        hf1 a x had (hdf.symm ▸ hx) ((singleton_iff _ _).mp h)
      exact ha'.2 ((singleton_iff x a).mpr heq_ax)
    · rintro ⟨hwY, hwf⟩
      obtain ⟨a, had, hfa⟩ := (FUNCT_1.def3 hf.2).mp (hrf.symm ▸ hwY)
      have hax : a ≠ x := fun h => hwf ((singleton_iff _ _).mpr (by rw [hfa, h]))
      refine ⟨a, had, (XBOOLE_0.def5 X _ a).mpr ⟨hdf ▸ had, fun h => hax ((singleton_iff x a).mp h)⟩, hfa⟩
  exact WELLORD2.th15 (himg ▸ th33 hf hf1 hsub) (th32 hfxY hy)

/-- `CARD_1:35` (`Th35`): `succ X, succ Y are_equipotent → X, Y are_equipotent`. -/
theorem th35 {X Y : TarskiSet.{u}}
    (h : TARSKI.are_equipotent (ORDINAL1.succ X) (ORDINAL1.succ Y)) :
    TARSKI.are_equipotent X Y := by
  have hXnot : X ∉ X := fun h => ORDINAL1.th5 h (subset_refl X)
  have hYnot : Y ∉ Y := fun h => ORDINAL1.th5 h (subset_refl Y)
  have hXeq : ORDINAL1.succ X \ TARSKI.singleton X = X := by
    apply eq_of_mem; intro a
    rw [XBOOLE_0.def5, ORDINAL1.succ_def, ZFMISC_1.th136, singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, fun ha => ⟨Or.inl ha, fun e => hXnot (e ▸ ha)⟩⟩
  have hYeq : ORDINAL1.succ Y \ TARSKI.singleton Y = Y := by
    apply eq_of_mem; intro a
    rw [XBOOLE_0.def5, ORDINAL1.succ_def, ZFMISC_1.th136, singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, fun ha => ⟨Or.inl ha, fun e => hYnot (e ▸ ha)⟩⟩
  rw [← hXeq, ← hYeq]
  exact th34 h (ORDINAL1.th6 X) (ORDINAL1.th6 Y)

/-! ## Natural numbers and finite cardinals (`Th36`–`Th48`) -/

/-- `CARD_1:36` (`Th36`): every natural number is `0` or a successor. -/
theorem th36 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n = num0 ∨ ∃ m, ORDINAL1.isNatural m ∧ n = ORDINAL1.succ m := by
  by_cases h0 : n = (∅ : TarskiSet.{u})
  · exact Or.inl h0
  · have hno : ORDINAL1.isOrdinal n := ORDINAL1.th13 ORDINAL1.def11.1 hn
    have hnlim : ¬ ORDINAL1.isLimitOrdinal n := by
      intro hlim
      have h0n : (∅ : TarskiSet.{u}) ∈ n := by
        rcases ORDINAL1.th14 ORDINAL1.empty_isOrdinal hno with h | h | h
        · exact h
        · exact (h0 h.symm).elim
        · exact ((XBOOLE_0.empty_iff n).mp h).elim
      have hsub : ORDINAL1.omega ⊆ n := ORDINAL1.def11.2.2.2 n hno h0n hlim
      exact ORDINAL1.th5 hn hsub
    obtain ⟨m, hmo, rfl⟩ := (ORDINAL1.th29 hno).mp hnlim
    have hm_nat : ORDINAL1.isNatural m :=
      ORDINAL1.def11.1.1 _ hn _ (ORDINAL1.th6 m)
    exact Or.inr ⟨m, hm_nat, rfl⟩

/-- `CARD_1:Lm2`: equipotent natural numbers are equal. -/
theorem lm2 {n m : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (heq : TARSKI.are_equipotent n m) : n = m := by
  refine ORDINAL1.sch_TransfiniteInd
    (fun n => ORDINAL1.isNatural n →
      ∀ m, ORDINAL1.isNatural m → TARSKI.are_equipotent n m → n = m)
    ?_ n (ORDINAL1.th13 ORDINAL1.def11.1 hn) hn m hm heq
  intro n _ ih hn_nat m hm_nat heq
  rcases th36 hn_nat with rfl | ⟨n', hn', rfl⟩
  · exact (th26 (WELLORD2.are_equipotent_symm heq)).symm
  · rcases th36 hm_nat with rfl | ⟨m', hm', rfl⟩
    · exact th26 heq
    · have heq' : TARSKI.are_equipotent n' m' := th35 heq
      have hnm : n' = m' := ih n' (ORDINAL1.th6 n') hn' m' hm' heq'
      rw [hnm]

/-- `CARD_1:37` (`Th37`): every natural number (`x ∈ omega`) is a cardinal. -/
theorem th37 {x : TarskiSet.{u}} (hx : x ∈ ORDINAL1.omega) : isCardinal x := by
  have hxo : ORDINAL1.isOrdinal x := ORDINAL1.th13 ORDINAL1.def11.1 hx
  refine ⟨x, hxo, rfl, fun A hAo heq => ?_⟩
  rcases ORDINAL1.th16 hAo hxo with hAx | hxA
  · have hA_nat : ORDINAL1.isNatural A := by
      rcases (ORDINAL1.th14 hAo hxo) with hlt | rfl | hgt
      · exact ORDINAL1.def11.1.1 x hx A hlt
      · exact hx
      · exact (ORDINAL1.th5 hgt hAx).elim
    have hEq := lm2 hA_nat hx heq
    exact hEq ▸ subset_refl x
  · exact hAo.1 x hxA

/-- Registration: natural numbers are cardinals. -/
theorem natural_isCardinal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    isCardinal n :=
  th37 hn

/-- `CARD_1:38` (`Th38`): finiteness is preserved by equipotence. -/
theorem th38 {X Y : TarskiSet.{u}}
    (heq : TARSKI.are_equipotent X Y) (hX : FINSET_1.isFinite X) :
    FINSET_1.isFinite Y := by
  obtain ⟨f, hf, _, hdf, hrf⟩ := (WELLORD2.are_equipotent_fun X Y).mp heq
  have himg : RELAT_1.image f X = Y := by
    rw [← hdf, RELAT_1.th113, hrf]
  rw [← himg]
  exact FINSET_1.th5 hf hX

/-- `CARD_1:39` (`Th39`): natural numbers and their cards are finite. -/
theorem th39 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSET_1.isFinite n ∧ FINSET_1.isFinite (card n) := by
  have hfin : FINSET_1.isFinite n :=
    ⟨RELAT_1.id n, FUNCT_1.id_isFunction n, (RELAT_1.th45 (X := n)).2,
      (RELAT_1.th45 (X := n)).1.symm ▸ hn⟩
  exact ⟨hfin, by rw [card_of_cardinal (th37 hn)]; exact hfin⟩

/-- `CARD_1:40` (unlabeled): `card n = card m → n = m`. -/
theorem th40 {n m : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (h : card n = card m) : n = m := by
  rw [card_of_cardinal (th37 hn), card_of_cardinal (th37 hm)] at h
  exact h

/-- `CARD_1:41` (unlabeled): `card n ⊆ card m ↔ n ⊆ m`. -/
theorem th41 {n m : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) :
    card n ⊆ card m ↔ n ⊆ m := by
  rw [card_of_cardinal (th37 hn), card_of_cardinal (th37 hm)]

/-- `CARD_1:42` (`Th42`): `card n ∈ card m ↔ n ∈ m`. -/
theorem th42 {n m : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) :
    card n ∈ card m ↔ n ∈ m := by
  rw [card_of_cardinal (th37 hn), card_of_cardinal (th37 hm)]

/-- `CARD_1:43` (`Th43`): every finite set is equipotent to some natural number. -/
theorem th43 {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X) :
    ∃ n, ORDINAL1.isNatural n ∧ TARSKI.are_equipotent X n := by
  apply FINSET_1.sch_Finite (A := X)
    (fun A => ∃ n, ORDINAL1.isNatural n ∧ TARSKI.are_equipotent A n) hX
  · exact ⟨num0, ORDINAL1.empty_isNatural, WELLORD2.are_equipotent_refl _⟩
  · intro x B _ _ ⟨n, hn, hBn⟩
    by_cases hxB : x ∈ B
    · have hu : B ∪ TARSKI.singleton x = B :=
        XBOOLE_0.union_comm _ _ ▸ XBOOLE_1.th12 (ZFMISC_1.th31.mpr hxB)
      rw [hu]; exact ⟨n, hn, hBn⟩
    · refine ⟨ORDINAL1.succ n, ORDINAL1.succ_isNatural hn, ?_⟩
      rw [ORDINAL1.succ_def]
      have hBmiss : XBOOLE_0.misses B (TARSKI.singleton x) := by
        apply eq_of_mem; intro a; rw [XBOOLE_0.def4, singleton_iff]
        exact ⟨fun ⟨haB, hax⟩ => (hxB (hax ▸ haB)).elim,
          fun h => ((XBOOLE_0.empty_iff a).mp h).elim⟩
      have hnmiss : XBOOLE_0.misses n (TARSKI.singleton n) := by
        apply eq_of_mem; intro a; rw [XBOOLE_0.def4, singleton_iff]
        exact ⟨fun ⟨han, haneq⟩ => (ORDINAL1.th5 (haneq ▸ han) (subset_refl n)).elim,
          fun h => ((XBOOLE_0.empty_iff a).mp h).elim⟩
      have hsing : TARSKI.are_equipotent (TARSKI.singleton x) (TARSKI.singleton n) :=
        (th28 (TARSKI.singleton x) n).mpr ⟨x, rfl⟩
      exact th31 hBmiss hnmiss hBn hsing

/-- `CARD_1:44` (`Th44`): `nextcard (card n) = card (succ n)`. -/
theorem th44 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    nextcard (card n) = card (ORDINAL1.succ n) := by
  have hsn : ORDINAL1.isNatural (ORDINAL1.succ n) := ORDINAL1.succ_isNatural hn
  rw [card_of_cardinal (th37 hn), card_of_cardinal (th37 hsn)]
  apply (nextcard_eq_iff (th37 hsn)).mpr
  rw [card_of_cardinal (th37 hn)]
  refine ⟨ORDINAL1.th6 n, fun M hM hnM => ?_⟩
  exact (ORDINAL1.th21 (ORDINAL1.th13 ORDINAL1.def11.1 hn) (cardinal_isOrdinal hM)).mp hnM

/-- Redefine: `succ n` is in `omega`. -/
theorem succ_mem_omega {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ORDINAL1.succ n ∈ ORDINAL1.omega :=
  ORDINAL1.succ_isNatural hn

/-- Redefine: `card X ∈ omega` for finite `X`. -/
theorem card_finite_mem_omega {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X) :
    card X ∈ ORDINAL1.omega := by
  obtain ⟨n, hn, heq⟩ := th43 hX
  have hce : card X = n := (card_eq_iff (th37 hn)).mpr heq
  exact hce ▸ hn

/-- `CARD_1:45` (unlabeled): `X` finite implies `nextcard X` finite. -/
theorem th45 {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X) :
    FINSET_1.isFinite (nextcard X) := by
  have hcn : ORDINAL1.isNatural (card X) := card_finite_mem_omega hX
  have heq : nextcard X = nextcard (card (card X)) :=
    (th16 (card_projective X).symm).trans (th16 (card_projective (card X)).symm)
  rw [heq, th44 hcn]
  exact (th39 (ORDINAL1.succ_isNatural hcn)).2

/-! ## Cardinal induction schemes -/

/-- `CARD_1:sch CardinalInd`: transfinite induction on cardinals. -/
theorem sch_CardinalInd (Sigma : TarskiSet.{u} → Prop)
    (h0 : Sigma (∅ : TarskiSet.{u}))
    (hsucc : ∀ M, isCardinal M → Sigma M → Sigma (nextcard M))
    (hlim : ∀ M, isCardinal M → M ≠ (∅ : TarskiSet.{u}) → isLimitCardinal M →
      (∀ N, isCardinal N → N ∈ M → Sigma N) → Sigma M) :
    ∀ M, isCardinal M → Sigma M := by
  intro M hM
  refine ORDINAL1.sch_TransfiniteInd
    (fun A => isCardinal A → Sigma A) ?_ M (cardinal_isOrdinal hM) hM
  intro A _ ih hAcard
  by_cases hA0 : A = (∅ : TarskiSet.{u})
  · exact hA0 ▸ h0
  · by_cases hAlim : isLimitCardinal A
    · exact hlim A hAcard hA0 hAlim fun N hN hNA => ih N hNA hN
    · have hex : ∃ N, isCardinal N ∧ A = nextcard N :=
        Classical.byContradiction fun h => hAlim h
      obtain ⟨N, hN, rfl⟩ := hex
      have hNA : N ∈ nextcard N := by
        have h := (def3 N).1
        rwa [card_of_cardinal hN] at h
      exact hsucc N hN (ih N hNA hN)

/-- `CARD_1:sch CardinalCompInd`: complete induction on cardinals. -/
theorem sch_CardinalCompInd (Sigma : TarskiSet.{u} → Prop)
    (hind : ∀ M, isCardinal M → (∀ N, isCardinal N → N ∈ M → Sigma N) → Sigma M) :
    ∀ M, isCardinal M → Sigma M := by
  intro M hM
  refine ORDINAL1.sch_TransfiniteInd
    (fun A => isCardinal A → Sigma A) ?_ M (cardinal_isOrdinal hM) hM
  intro A _ ih hAcard
  exact hind A hAcard fun N hN hNA => ih N hNA hN

/-! ## `alef 0 = omega`, `omega` as limit cardinal, infinite sets -/

/-- `CARD_1:46` (`Th46`): `alef 0 = omega`. -/
theorem th46 : alef num0 = ORDINAL1.omega := by
  rw [lm1_zero]
  have hom_card : isCardinal ORDINAL1.omega := by
    refine ⟨ORDINAL1.omega, ORDINAL1.def11.1, rfl, fun A hAo heq => ?_⟩
    apply Classical.byContradiction
    intro hnsub
    rcases ORDINAL1.th16 ORDINAL1.def11.1 hAo with homA | hAom
    · exact hnsub homA
    · have hfinA : FINSET_1.isFinite A := (th39 hAom).1
      have hfinOm : FINSET_1.isFinite ORDINAL1.omega := th38 heq hfinA
      obtain ⟨n, hn, heqOn⟩ := th43 hfinOm
      have hsucc_in : ORDINAL1.succ n ∈ ORDINAL1.omega := ORDINAL1.succ_isNatural hn
      have hsub : ORDINAL1.succ n ⊆ ORDINAL1.omega :=
        ORDINAL1.def11.1.1 _ hsucc_in
      have hle : card (ORDINAL1.succ n) ⊆ card ORDINAL1.omega := th11 hsub
      have hceq : card ORDINAL1.omega = card n := (th5 _ _).mp heqOn
      rw [hceq, card_of_cardinal (th37 (ORDINAL1.succ_isNatural hn)),
        card_of_cardinal (th37 hn)] at hle
      exact ORDINAL1.th5 (ORDINAL1.th6 n) hle
  exact card_of_cardinal hom_card

/-- Registration: `omega` is a cardinal. -/
theorem omega_isCardinal : isCardinal ORDINAL1.omega :=
  th46 ▸ alef_isCardinal ORDINAL1.empty_isOrdinal

/-- `CARD_1:47` (unlabeled): `card omega = omega`. -/
theorem th47 : card ORDINAL1.omega = ORDINAL1.omega :=
  lm1_zero.symm.trans th46

/-- Registration: `omega` is a limit cardinal. -/
theorem omega_isLimitCardinal : isLimitCardinal ORDINAL1.omega := by
  rintro ⟨N, hN, hEq⟩
  have hN_in : N ∈ ORDINAL1.omega := by
    have h := (def3 N).1
    rw [card_of_cardinal hN, ← hEq] at h
    exact h
  have hfin : FINSET_1.isFinite (nextcard N) := th45 (th39 hN_in).1
  rw [← hEq] at hfin
  obtain ⟨n, hn, heqOn⟩ := th43 hfin
  have hsub : ORDINAL1.succ n ⊆ ORDINAL1.omega :=
    ORDINAL1.def11.1.1 _ (ORDINAL1.succ_isNatural hn)
  have hle : card (ORDINAL1.succ n) ⊆ card ORDINAL1.omega := th11 hsub
  rw [(th5 _ _).mp heqOn, card_of_cardinal (th37 (ORDINAL1.succ_isNatural hn)),
    card_of_cardinal (th37 hn)] at hle
  exact ORDINAL1.th5 (ORDINAL1.th6 n) hle

/-- Registration: every element of `omega` is finite. -/
theorem omega_elem_isFinite {n : TarskiSet.{u}} (hn : n ∈ ORDINAL1.omega) :
    FINSET_1.isFinite n :=
  (th39 hn).1

/-- Registration: a finite cardinal exists. -/
theorem finite_cardinal_exists :
    ∃ M : TarskiSet.{u}, isCardinal M ∧ FINSET_1.isFinite M :=
  ⟨∅, empty_isCardinal, FINSET_1.empty_isFinite⟩

/-- `CARD_1:48` (unlabeled): every finite cardinal equals `card n` for some `n ∈ omega`. -/
theorem th48 {M : TarskiSet.{u}} (hM : isCardinal M) (hfin : FINSET_1.isFinite M) :
    ∃ n, ORDINAL1.isNatural n ∧ M = card n := by
  obtain ⟨n, hn, heq⟩ := th43 hfin
  exact ⟨n, hn, (card_of_cardinal hM).symm.trans ((th5 M n).mp heq)⟩

/-- Registration: `card X` is finite when `X` is finite. -/
theorem card_isFinite {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X) :
    FINSET_1.isFinite (card X) :=
  th38 (def2 X) hX

/-- `CARD_1:Lm3`: an ordinal equipotent to a natural number equals it. -/
theorem lm3 {A n : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hn : ORDINAL1.isNatural n)
    (heq : TARSKI.are_equipotent A n) : A = n := by
  have hfinA : FINSET_1.isFinite A :=
    th38 (WELLORD2.are_equipotent_symm heq) (th39 hn).1
  have hAom : A ∈ ORDINAL1.omega := by
    apply Classical.byContradiction
    intro hnot
    rcases ORDINAL1.th16 ORDINAL1.def11.1 hA with hsub | hlt
    · have hfinOm : FINSET_1.isFinite ORDINAL1.omega := FINSET_1.th1 hsub hfinA
      obtain ⟨m, hm, heqOm⟩ := th43 hfinOm
      have hle := th11 (ORDINAL1.def11.1.1 _ (ORDINAL1.succ_isNatural hm))
      rw [(th5 _ _).mp heqOm, card_of_cardinal (th37 (ORDINAL1.succ_isNatural hm)),
        card_of_cardinal (th37 hm)] at hle
      exact ORDINAL1.th5 (ORDINAL1.th6 m) hle
    · exact hnot hlt
  exact lm2 hAom hn heq

/-- `CARD_1:Lm4`: an ordinal is finite iff it belongs to `omega`. -/
theorem lm4 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    FINSET_1.isFinite A ↔ A ∈ ORDINAL1.omega := by
  constructor
  · intro hfin
    obtain ⟨n, hn, heq⟩ := th43 hfin
    rw [lm3 hA hn heq]
    exact hn
  · exact omega_elem_isFinite

/-- Registration: `omega` is infinite. -/
theorem omega_isInfinite : FINSET_1.isInfinite ORDINAL1.omega := by
  intro hfin
  exact ORDINAL1.th5 ((lm4 ORDINAL1.def11.1).mp hfin) (subset_refl _)

/-- Registration: an infinite set exists. -/
theorem infinite_exists : ∃ X : TarskiSet.{u}, FINSET_1.isInfinite X :=
  ⟨ORDINAL1.omega, omega_isInfinite⟩

/-- Registration: `card X` is infinite when `X` is infinite. -/
theorem card_isInfinite {X : TarskiSet.{u}} (hX : FINSET_1.isInfinite X) :
    FINSET_1.isInfinite (card X) :=
  fun hfin => hX (th38 (WELLORD2.are_equipotent_symm (def2 X)) hfin)

/-! ## Numerals `1`–`10` (`Th49`–`Th58`) -/

/-- `CARD_1:50` (`Th50`): `2 = {0, 1}`. -/
theorem th50 : num2 = TARSKI.upair num0 num1 := by
  unfold num2; rw [ORDINAL1.succ_def, th49]
  apply eq_of_mem; intro a
  rw [ZFMISC_1.th136, singleton_iff, upair_iff]

/-- `CARD_1:51` (`Th51`): `3 = {0, 1, 2}`. -/
theorem th51 : num3 = ENUMSET1.enumset3 num0 num1 num2 := by
  unfold num3; rw [ORDINAL1.succ_def, th50]
  apply eq_of_mem; intro a
  rw [ZFMISC_1.th136, upair_iff, ENUMSET1.def1]
  simp only [or_assoc]

/-- `CARD_1:52` (`Th52`): `4 = {0, 1, 2, 3}`. -/
theorem th52 : num4 = ENUMSET1.enumset4 num0 num1 num2 num3 := by
  unfold num4; rw [ORDINAL1.succ_def, th51]
  apply eq_of_mem; intro a
  rw [ZFMISC_1.th136, ENUMSET1.def1, ENUMSET1.def2]
  simp only [or_assoc]

/-- `CARD_1:53` (`Th53`): `5 = {0, 1, 2, 3, 4}`. -/
theorem th53 : num5 = ENUMSET1.enumset5 num0 num1 num2 num3 num4 := by
  unfold num5; rw [ORDINAL1.succ_def, th52]
  apply eq_of_mem; intro a
  rw [ZFMISC_1.th136, ENUMSET1.def2, ENUMSET1.def3]
  simp only [or_assoc]

/-- `CARD_1:54` (`Th54`): `6 = {0, 1, 2, 3, 4, 5}`. -/
theorem th54 : num6 = ENUMSET1.enumset6 num0 num1 num2 num3 num4 num5 := by
  unfold num6; rw [ORDINAL1.succ_def, th53]
  apply eq_of_mem; intro a
  rw [ZFMISC_1.th136, ENUMSET1.def3, ENUMSET1.def4]
  simp only [or_assoc]

/-- `CARD_1:55` (`Th55`): `7 = {0, 1, 2, 3, 4, 5, 6}`. -/
theorem th55 : num7 = ENUMSET1.enumset7 num0 num1 num2 num3 num4 num5 num6 := by
  unfold num7; rw [ORDINAL1.succ_def, th54]
  apply eq_of_mem; intro a
  rw [ZFMISC_1.th136, ENUMSET1.def4, ENUMSET1.def5]
  simp only [or_assoc]

/-- `CARD_1:56` (`Th56`): `8 = {0, 1, 2, 3, 4, 5, 6, 7}`. -/
theorem th56 : num8 = ENUMSET1.enumset8 num0 num1 num2 num3 num4 num5 num6 num7 := by
  unfold num8; rw [ORDINAL1.succ_def, th55]
  apply eq_of_mem; intro a
  rw [ZFMISC_1.th136, ENUMSET1.def5, ENUMSET1.def6]
  simp only [or_assoc]

/-- `CARD_1:57` (`Th57`): `9 = {0, 1, 2, 3, 4, 5, 6, 7, 8}`. -/
theorem th57 : num9 = ENUMSET1.enumset9 num0 num1 num2 num3 num4 num5 num6 num7 num8 := by
  unfold num9; rw [ORDINAL1.succ_def, th56]
  apply eq_of_mem; intro a
  rw [ZFMISC_1.th136, ENUMSET1.def6, ENUMSET1.def7]
  simp only [or_assoc]

/-- `CARD_1:58` (unlabeled): `10 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}`. -/
theorem th58 : num10 = ENUMSET1.enumset10 num0 num1 num2 num3 num4 num5 num6 num7 num8 num9 := by
  unfold num10; rw [ORDINAL1.succ_def, th57]
  apply eq_of_mem; intro a
  rw [ZFMISC_1.th136, ENUMSET1.def7, ENUMSET1.def8]
  simp only [or_assoc]

/-! ## Addenda (`Th59`–`Th70`, `Segm`, `N-element`) -/

/-- `CARD_1:59` (unlabeled): injective image of an infinite domain is infinite. -/
theorem th59 {f : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hdom : FINSET_1.isInfinite (RELAT_1.dom f))
    (hf1 : FUNCT_1.isOneToOne f) :
    FINSET_1.isInfinite (RELAT_1.rng f) := by
  intro hrng
  have heq : TARSKI.are_equipotent (RELAT_1.rng f) (RELAT_1.dom f) :=
    WELLORD2.are_equipotent_symm
      ((WELLORD2.are_equipotent_fun _ _).mpr ⟨f, hf, hf1, rfl, rfl⟩)
  exact hdom (th38 heq hrng)

/-- `CARD_1:def 6` — initial segment `Segm n := n`. -/
def Segm (n : TarskiSet.{u}) : TarskiSet.{u} := n

theorem def6 (n : TarskiSet.{u}) : Segm n = n := rfl

/-- Redefine: `Segm n ⊆ omega` for `n ∈ omega`. -/
theorem segm_subset_omega {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    Segm n ⊆ ORDINAL1.omega :=
  ORDINAL1.def11.1.1 n hn

/-- `CARD_1:60` (unlabeled): ordinal equipotent to a natural number equals it. -/
theorem th60 {A n : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hn : ORDINAL1.isNatural n)
    (heq : TARSKI.are_equipotent A n) : A = n :=
  lm3 hA hn heq

/-- `CARD_1:61` (unlabeled): an ordinal is finite iff it is in `omega`. -/
theorem th61 {A : TarskiSet.{u}} (hA : ORDINAL1.isOrdinal A) :
    FINSET_1.isFinite A ↔ A ∈ ORDINAL1.omega :=
  lm4 hA

/-- Registration: natural numbers are finite. -/
theorem natural_isFinite {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSET_1.isFinite n :=
  (th39 hn).1

/-- Registration: `bool A` is infinite when `A` is infinite. -/
theorem bool_isInfinite {A : TarskiSet.{u}} (hA : FINSET_1.isInfinite A) :
    FINSET_1.isInfinite (ZFMISC_1.bool A) := by
  intro hfin
  have hle : card A ⊆ card (ZFMISC_1.bool A) :=
    (cardinal_isOrdinal (card_isCardinal _)).1 _ (th14 A)
  have hfinA : FINSET_1.isFinite (card A) := FINSET_1.th1 hle (card_isFinite hfin)
  exact card_isInfinite hA hfinA

/-- Registration: `[:A, B:]` is infinite when `A` is infinite and `B` is nonempty. -/
theorem product_left_isInfinite {A B : TarskiSet.{u}}
    (hA : FINSET_1.isInfinite A) (hB : B ≠ (∅ : TarskiSet.{u})) :
    FINSET_1.isInfinite (ZFMISC_1.product A B) := by
  intro hfin
  obtain ⟨b, hbB⟩ := XBOOLE_0.th7 hB
  obtain ⟨f, hf, hdf, hvf⟩ := FUNCT_1.sch_Lambda A (fun a => TARSKI.pair a b)
  have hf1 : FUNCT_1.isOneToOne f := by
    intro x1 x2 hx1 hx2 heq
    rw [hvf x1 (hdf ▸ hx1), hvf x2 (hdf ▸ hx2)] at heq
    exact (XTUPLE_0.th1 heq).1
  have hrf : RELAT_1.rng f ⊆ ZFMISC_1.product A B := by
    intro y hy
    obtain ⟨a, had, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    rw [hvf a (hdf ▸ had)]
    exact ZFMISC_1.th87.mpr ⟨hdf ▸ had, hbB⟩
  exact th59 hf (hdf.symm ▸ hA) hf1 (FINSET_1.th1 hrf hfin)

/-- Registration: `[:B, A:]` is infinite when `A` is infinite and `B` is nonempty. -/
theorem product_right_isInfinite {A B : TarskiSet.{u}}
    (hA : FINSET_1.isInfinite A) (hB : B ≠ (∅ : TarskiSet.{u})) :
    FINSET_1.isInfinite (ZFMISC_1.product B A) := by
  intro hfin
  obtain ⟨b, hbB⟩ := XBOOLE_0.th7 hB
  obtain ⟨f, hf, hdf, hvf⟩ := FUNCT_1.sch_Lambda A (fun a => TARSKI.pair b a)
  have hf1 : FUNCT_1.isOneToOne f := by
    intro x1 x2 hx1 hx2 heq
    rw [hvf x1 (hdf ▸ hx1), hvf x2 (hdf ▸ hx2)] at heq
    exact (XTUPLE_0.th1 heq).2
  have hrf : RELAT_1.rng f ⊆ ZFMISC_1.product B A := by
    intro y hy
    obtain ⟨a, had, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    rw [hvf a (hdf ▸ had)]
    exact ZFMISC_1.th87.mpr ⟨hbB, hdf ▸ had⟩
  exact th59 hf (hdf.symm ▸ hA) hf1 (FINSET_1.th1 hrf hfin)

/-- Registration: every infinite set has an infinite subset (itself). -/
theorem infinite_subset_exists {X : TarskiSet.{u}} (hX : FINSET_1.isInfinite X) :
    ∃ Y, Y ⊆ X ∧ FINSET_1.isInfinite Y :=
  ⟨X, subset_refl X, hX⟩

/-- Registration: finite ordinals are natural. -/
theorem finite_ordinal_isNatural {A : TarskiSet.{u}}
    (hA : ORDINAL1.isOrdinal A) (hfin : FINSET_1.isFinite A) :
    ORDINAL1.isNatural A :=
  (lm4 hA).mp hfin

/-- `CARD_1:62` (`Th62`): `card f = card (dom f)` for any function `f`. -/
theorem th62 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    card f = card (RELAT_1.dom f) := by
  apply (th5 f (RELAT_1.dom f)).mp
  obtain ⟨g, hg, hdg, hvg⟩ := FUNCT_1.sch_Lambda (RELAT_1.dom f) (fun x => TARSKI.pair x (FUNCT_1.apply f x))
  have hg1 : FUNCT_1.isOneToOne g := by
    intro x1 x2 hx1 hx2 heq
    rw [hvg x1 (hdg ▸ hx1), hvg x2 (hdg ▸ hx2)] at heq
    exact (XTUPLE_0.th1 heq).1
  have hrg : RELAT_1.rng g = f := by
    apply eq_of_mem; intro p
    rw [FUNCT_1.def3 hg.2]
    constructor
    · rintro ⟨x, hxd, rfl⟩
      rw [hvg x (hdg ▸ hxd)]
      exact (FUNCT_1.th1 hf.2).mpr ⟨hdg ▸ hxd, rfl⟩
    · intro hp
      have hp_eq : p = TARSKI.pair (XTUPLE_0.fst p) (XTUPLE_0.snd p) :=
        MCART_1.th21 hf.1 hp
      have hx_dom : XTUPLE_0.fst p ∈ RELAT_1.dom f :=
        (RELAT_1.dom_iff f _).mpr ⟨XTUPLE_0.snd p, hp_eq ▸ hp⟩
      have hfx : FUNCT_1.apply f (XTUPLE_0.fst p) = XTUPLE_0.snd p :=
        ((FUNCT_1.th1 hf.2).mp (hp_eq ▸ hp)).2.symm
      refine ⟨XTUPLE_0.fst p, hdg.symm ▸ hx_dom, ?_⟩
      rw [hvg _ hx_dom, hfx, ← hp_eq]
  exact WELLORD2.are_equipotent_symm
    ((WELLORD2.are_equipotent_fun (RELAT_1.dom f) f).mpr ⟨g, hg, hg1, hdg, hrg⟩)

/-- Registration: `RelIncl X` is finite when `X` is finite. -/
theorem relIncl_isFinite {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X) :
    FINSET_1.isFinite (WELLORD2.RelIncl X) := by
  have hsub : WELLORD2.RelIncl X ⊆ ZFMISC_1.product X X := by
    intro p hp
    have hR : RELAT_1.isRelation (WELLORD2.RelIncl X) :=
      (WELLORD2.RelIncl_isRelation X)
    have hfield := (WELLORD2.def1 X).1
    have hsub1 : WELLORD2.RelIncl X ⊆
        ZFMISC_1.product (RELAT_1.dom (WELLORD2.RelIncl X)) (RELAT_1.rng (WELLORD2.RelIncl X)) :=
      RELAT_1.th7 hR
    have hp1 := hsub1 p hp
    have hdom_sub : RELAT_1.dom (WELLORD2.RelIncl X) ⊆ X :=
      fun a ha => hfield ▸ (XBOOLE_0.def3 _ _ a).mpr (Or.inl ha)
    have hrng_sub : RELAT_1.rng (WELLORD2.RelIncl X) ⊆ X :=
      fun a ha => hfield ▸ (XBOOLE_0.def3 _ _ a).mpr (Or.inr ha)
    exact (ZFMISC_1.th95 hrng_sub).2 _ ((ZFMISC_1.th95 hdom_sub).1 _ hp1)
  exact FINSET_1.th1 hsub (FINSET_1.product_isFinite hX hX)

/-- `CARD_1:63` (unlabeled): `RelIncl X` finite implies `X` finite. -/
theorem th63 {X : TarskiSet.{u}} (h : FINSET_1.isFinite (WELLORD2.RelIncl X)) :
    FINSET_1.isFinite X := by
  have hfield : RELAT_1.field (WELLORD2.RelIncl X) = X := (WELLORD2.def1 X).1
  have hdom_fin : FINSET_1.isFinite (RELAT_1.dom (WELLORD2.RelIncl X)) := by
    obtain ⟨f, hf, hdf, hvf⟩ := FUNCT_1.sch_Lambda (WELLORD2.RelIncl X) XTUPLE_0.fst
    have hsub : RELAT_1.dom (WELLORD2.RelIncl X) ⊆ RELAT_1.image f (WELLORD2.RelIncl X) := by
      intro a ha
      obtain ⟨b, hp⟩ := (RELAT_1.dom_iff _ a).mp ha
      refine (FUNCT_1.def6 hf.2).mpr ⟨TARSKI.pair a b, hdf.symm ▸ hp, hp, ?_⟩
      rw [hvf _ hp, XTUPLE_0.fst_pair]
    exact FINSET_1.th1 hsub (FINSET_1.th5 hf h)
  have hrng_fin : FINSET_1.isFinite (RELAT_1.rng (WELLORD2.RelIncl X)) := by
    obtain ⟨f, hf, hdf, hvf⟩ := FUNCT_1.sch_Lambda (WELLORD2.RelIncl X) XTUPLE_0.snd
    have hsub : RELAT_1.rng (WELLORD2.RelIncl X) ⊆ RELAT_1.image f (WELLORD2.RelIncl X) := by
      intro b hb
      obtain ⟨a, hp⟩ := (RELAT_1.rng_iff _ b).mp hb
      refine (FUNCT_1.def6 hf.2).mpr ⟨TARSKI.pair a b, hdf.symm ▸ hp, hp, ?_⟩
      rw [hvf _ hp, XTUPLE_0.snd_pair]
    exact FINSET_1.th1 hsub (FINSET_1.th5 hf h)
  rw [← hfield]
  exact FINSET_1.th2 hdom_fin hrng_fin

/-- `CARD_1:64` (unlabeled): `card (k --> x) = k`. -/
theorem th64 {k x : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    card (FUNCOP_1.mapsTo k x) = k := by
  rw [th62 (FUNCOP_1.mapsTo_isFunction k x), FUNCOP_1.mapsTo_dom,
    card_of_cardinal (th37 hk)]

/-! ## `N`-element sets (`Def7`, `Th65`–`Th70`) -/

/-- `CARD_1:def 7` — `X` is `N`-element iff `card X = N`. -/
def isNElement (N X : TarskiSet.{u}) : Prop := card X = N

theorem def7 (N X : TarskiSet.{u}) : isNElement N X ↔ card X = N := Iff.rfl

/-- Registration: for any cardinal `N`, an `N`-element set exists. -/
theorem nElement_exists {N : TarskiSet.{u}} (hN : isCardinal N) :
    ∃ X, isNElement N X :=
  ⟨N, card_of_cardinal hN⟩

/-- Registration: `0`-element iff empty. -/
theorem zeroElement_iff_empty (X : TarskiSet.{u}) :
    isNElement num0 X ↔ X = (∅ : TarskiSet.{u}) := by
  constructor
  · intro h
    rw [def7, num0] at h
    exact th26 (h ▸ def2 X)
  · rintro rfl; exact th27

/-- Registration: `{x}` is `1`-element. -/
theorem singleton_isOneElement (x : TarskiSet.{u}) :
    isNElement num1 (TARSKI.singleton x) :=
  th30 x

/-- Registration: for any cardinal `N`, an `N`-element function exists. -/
theorem nElement_function_exists {N : TarskiSet.{u}} (hN : isCardinal N) :
    ∃ f, FUNCT_1.isFunction f ∧ isNElement N f :=
  ⟨RELAT_1.id N, FUNCT_1.id_isFunction N, by
    rw [def7, th62 (FUNCT_1.id_isFunction N), (RELAT_1.th45 (X := N)).1,
      card_of_cardinal hN]⟩

/-- Registration: the domain of an `N`-element function is `N`-element. -/
theorem dom_isNElement {N f : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hN : isNElement N f) :
    isNElement N (RELAT_1.dom f) :=
  (th62 hf).symm.trans hN

/-- Registration: `1`-element iff trivial and nonempty. -/
theorem oneElement_iff_trivial_nonempty (X : TarskiSet.{u}) :
    isNElement num1 X ↔ ZFMISC_1.isTrivial X ∧ X ≠ (∅ : TarskiSet.{u}) := by
  constructor
  · intro h1
    have h1' : card X = card (TARSKI.singleton (∅ : TarskiSet.{u})) :=
      h1.trans (th30 ∅).symm
    obtain ⟨y, rfl⟩ := (th29 X ∅).mp h1'
    exact ⟨ZFMISC_1.singleton_trivial y,
      fun hemp => (XBOOLE_0.empty_iff y).mp (hemp ▸ (singleton_iff y y).mpr rfl)⟩
  · rintro ⟨htriv, hne⟩
    obtain ⟨y, hy⟩ := XBOOLE_0.th7 hne
    have heq : X = TARSKI.singleton y := by
      apply eq_of_mem; intro a; rw [singleton_iff]
      exact ⟨fun ha => htriv a y ha hy, fun h => h ▸ hy⟩
    rw [heq]; exact th30 y

/-- Mode `Singleton of X`: a `1`-element subset of `X`. -/
def isSingletonOf (A X : TarskiSet.{u}) : Prop :=
  A ⊆ X ∧ isNElement num1 A

/-- Registration: every nonempty set has a `1`-element subset. -/
theorem singleton_subset_exists {X : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u})) :
    ∃ A, isSingletonOf A X := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hX
  exact ⟨TARSKI.singleton x, ZFMISC_1.th31.mpr hx, th30 x⟩

/-- `CARD_1:65` (unlabeled): every `Singleton of X` has the form `{x}` with `x ∈ X`. -/
theorem th65 {X A : TarskiSet.{u}} (_hX : X ≠ (∅ : TarskiSet.{u}))
    (hA : isSingletonOf A X) :
    ∃ x, x ∈ X ∧ A = TARSKI.singleton x := by
  have h1' : card A = card (TARSKI.singleton (∅ : TarskiSet.{u})) :=
    hA.2.trans (th30 ∅).symm
  obtain ⟨x, rfl⟩ := (th29 A ∅).mp h1'
  exact ⟨x, hA.1 x ((singleton_iff x x).mpr rfl), rfl⟩

/-- `CARD_1:66` (`Th66`): `card X ⊆ card Y ↔ ∃ f, isFunction f ∧ X ⊆ image f Y`. -/
theorem th66 (X Y : TarskiSet.{u}) :
    card X ⊆ card Y ↔
      ∃ f, FUNCT_1.isFunction f ∧ X ⊆ RELAT_1.image f Y := by
  constructor
  · intro hsub
    obtain ⟨f, hf, hdf, hXrng⟩ := (th12 X Y).mp hsub
    refine ⟨f, hf, ?_⟩
    rw [← hdf, RELAT_1.th113]
    exact hXrng
  · rintro ⟨f, hf, hXimg⟩
    let g := RELAT_1.restrict f Y
    have hg : FUNCT_1.isFunction g := FUNCT_1.restrict_isFunction hf
    have hdg_sub : RELAT_1.dom g ⊆ Y := by
      rw [RELAT_1.th61]; rw [XBOOLE_0.inter_comm]; exact XBOOLE_1.th17
    have hXrg : X ⊆ RELAT_1.rng g := by
      rw [RELAT_1.th115]; exact hXimg
    have hle1 : card X ⊆ card (RELAT_1.dom g) :=
      (th12 X (RELAT_1.dom g)).mpr ⟨g, hg, rfl, hXrg⟩
    exact XBOOLE_1.th1 hle1 (th11 hdg_sub)

/-- `CARD_1:67` (unlabeled): `card (image f X) ⊆ card X`. -/
theorem th67 {f X : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    card (RELAT_1.image f X) ⊆ card X :=
  (th66 _ X).mpr ⟨f, hf, subset_refl _⟩

/-- `CARD_1:68` (unlabeled): `card X ∈ card Y → Y \ X ≠ ∅`. -/
theorem th68 {X Y : TarskiSet.{u}} (h : card X ∈ card Y) :
    Y \ X ≠ (∅ : TarskiSet.{u}) := by
  intro hemp
  have hsub : Y ⊆ X := XBOOLE_1.th37.mp hemp
  exact ORDINAL1.th5 h (th11 hsub)

/-- `CARD_1:69` (unlabeled): `X` is equipotent to `[:X, {x}:]`. -/
theorem th69 (X x : TarskiSet.{u}) :
    TARSKI.are_equipotent X (ZFMISC_1.product X (TARSKI.singleton x)) ∧
      card X = card (ZFMISC_1.product X (TARSKI.singleton x)) := by
  obtain ⟨f, hf, hdf, hvf⟩ := FUNCT_1.sch_Lambda X (fun a => TARSKI.pair a x)
  have hf1 : FUNCT_1.isOneToOne f := by
    intro a b ha hb heq
    rw [hvf a (hdf ▸ ha), hvf b (hdf ▸ hb)] at heq
    exact (XTUPLE_0.th1 heq).1
  have hrf : RELAT_1.rng f = ZFMISC_1.product X (TARSKI.singleton x) := by
    apply eq_of_mem; intro p
    rw [FUNCT_1.def3 hf.2]
    constructor
    · rintro ⟨a, had, rfl⟩
      rw [hvf a (hdf ▸ had)]
      exact ZFMISC_1.th87.mpr ⟨hdf ▸ had, (singleton_iff x x).mpr rfl⟩
    · intro hp
      have hp_eq := MCART_1.th21 (RELAT_1.product_isRelation X (TARSKI.singleton x)) hp
      have ⟨haX, hbx⟩ := ZFMISC_1.th87.mp (hp_eq ▸ hp)
      have hbx' : XTUPLE_0.snd p = x := (singleton_iff x _).mp hbx
      refine ⟨XTUPLE_0.fst p, hdf.symm ▸ haX, ?_⟩
      rw [hvf _ haX, ← hbx', ← hp_eq]
  have heq : TARSKI.are_equipotent X (ZFMISC_1.product X (TARSKI.singleton x)) :=
    (WELLORD2.are_equipotent_fun _ _).mpr ⟨f, hf, hf1, hdf, hrf⟩
  exact ⟨heq, (th5 _ _).mp heq⟩

/-- `CARD_1:70` (unlabeled): for injective `f`, `card (dom f) = card (rng f)`. -/
theorem th70 {f : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hf1 : FUNCT_1.isOneToOne f) :
    card (RELAT_1.dom f) = card (RELAT_1.rng f) :=
  (th5 _ _).mp ((WELLORD2.are_equipotent_fun _ _).mpr ⟨f, hf, hf1, rfl, rfl⟩)

end CARD_1
