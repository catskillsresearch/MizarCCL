module

public import MizarCCL.CARD_3
public import MizarCCL.CLASSES1
public import MizarCCL.FUNCT_5
public import MizarCCL.FUNCT_6
public import MizarCCL.FRAENKEL
public import MizarCCL.NAT_1
public import MizarCCL.ENUMSET1

/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/card_2.miz`.
Authors: Grzegorz Bancerek (Mizar), Lars Warren Ericson (Lean 4).
-/

/-!
# Cardinal Numbers. Part II

1–1 Lean 4 translation of Mizar article `CARD_2` (`vendor/mml/card_2.miz`).
Defines cardinal addition `M +` N` (`def1`), cardinal multiplication `M *` N`
(`def2`), and cardinal exponentiation `exp(M, N)` (`def3`), proves the
schemes `sch_FinRegularity` and `sch_MaxFinSetElem`, proves all cluster
registrations, and proves all 101 theorems (`th1`–`th101`, 0 canceled).
-/

@[expose] public section

universe u

open TarskiSet TARSKI ORDINAL1 CARD_1

local infixl:65 " +^ " => ORDINAL2.ordinalAdd
local infixl:70 " *^ " => ORDINAL2.ordinalMul
local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

namespace CARD_2

attribute [local instance] Classical.propDecidable

/-! ## Equipotence & set helpers -/

private noncomputable def sepSet (A : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation A P)

private theorem sepSet_iff (A : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) (x : TarskiSet.{u}) :
    x ∈ sepSet A P ↔ x ∈ A ∧ P x :=
  Classical.choose_spec (XBOOLE_0.sch_separation A P) x

private theorem equipotent_refl (X : TarskiSet.{u}) : TARSKI.are_equipotent X X := by
  let Z := sepSet (ZFMISC_1.product X X) (fun p => ∃ x, x ∈ X ∧ p = TARSKI.pair x x)
  refine ⟨Z, fun x hx => ⟨x, hx, (sepSet_iff _ _ _).mpr ⟨(ZFMISC_1.th87).mpr ⟨hx, hx⟩, ⟨x, hx, rfl⟩⟩⟩,
    fun x hx => ⟨x, hx, (sepSet_iff _ _ _).mpr ⟨(ZFMISC_1.th87).mpr ⟨hx, hx⟩, ⟨x, hx, rfl⟩⟩⟩,
    fun x y z u hp1 hp2 => ?_⟩
  obtain ⟨_, a, _, e1⟩ := (sepSet_iff _ _ _).mp hp1
  obtain ⟨_, b, _, e2⟩ := (sepSet_iff _ _ _).mp hp2
  obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 e1
  obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 e2
  exact Iff.rfl

private theorem equipotent_symm {X Y : TarskiSet.{u}} (h : TARSKI.are_equipotent X Y) :
    TARSKI.are_equipotent Y X :=
  (CARD_1.th5 Y X).mpr ((CARD_1.th5 X Y).mp h).symm

private theorem equipotent_trans {X Y Z : TarskiSet.{u}}
    (h1 : TARSKI.are_equipotent X Y) (h2 : TARSKI.are_equipotent Y Z) :
    TARSKI.are_equipotent X Z :=
  (CARD_1.th5 X Z).mpr (((CARD_1.th5 X Y).mp h1).trans ((CARD_1.th5 Y Z).mp h2))

private theorem equipotent_of_bij {X Y : TarskiSet.{u}}
    (f g : TarskiSet.{u} → TarskiSet.{u})
    (hf : ∀ x, x ∈ X → f x ∈ Y)
    (hg : ∀ y, y ∈ Y → g y ∈ X)
    (hfg : ∀ x, x ∈ X → g (f x) = x)
    (hgf : ∀ y, y ∈ Y → f (g y) = y) :
    TARSKI.are_equipotent X Y := by
  let Z := sepSet (ZFMISC_1.product X Y) (fun p => ∃ x, x ∈ X ∧ p = TARSKI.pair x (f x))
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨f x, hf x hx, (sepSet_iff _ _ _).mpr ⟨(ZFMISC_1.th87).mpr ⟨hx, hf x hx⟩, ⟨x, hx, rfl⟩⟩⟩
  · intro y hy
    refine ⟨g y, hg y hy, (sepSet_iff _ _ _).mpr
      ⟨(ZFMISC_1.th87).mpr ⟨hg y hy, hy⟩, ⟨g y, hg y hy, by rw [hgf y hy]⟩⟩⟩
  · intro x y z w hp1 hp2
    obtain ⟨_, x', hx', h1⟩ := (sepSet_iff _ _ _).mp hp1
    obtain ⟨_, z', hz', h2⟩ := (sepSet_iff _ _ _).mp hp2
    obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 h1
    obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 h2
    exact ⟨fun h => by rw [h], fun h => by rw [← hfg x hx', ← hfg z hz', h]⟩

private theorem card_eq_of_equipotent {X Y : TarskiSet.{u}} (h : TARSKI.are_equipotent X Y) :
    card X = card Y :=
  (CARD_1.th5 X Y).mp h

private theorem card_cardinal_eq {M : TarskiSet.{u}} (hM : isCardinal M) : card M = M :=
  (CARD_1.card_eq_iff hM).mpr (equipotent_refl M)

private theorem card_eq_card_iff_equipotent {X Y : TarskiSet.{u}} :
    card X = card Y ↔ TARSKI.are_equipotent X Y :=
  (CARD_1.th5 X Y).symm

private theorem card_sub_of_inj {X Y : TarskiSet.{u}}
    (f : TarskiSet.{u} → TarskiSet.{u})
    (hf : ∀ x, x ∈ X → f x ∈ Y)
    (hinj : ∀ x1 x2, x1 ∈ X → x2 ∈ X → f x1 = f x2 → x1 = x2) :
    card X ⊆ card Y := by
  let g := sepSet (ZFMISC_1.product X Y) (fun p => ∃ x, x ∈ X ∧ p = TARSKI.pair x (f x))
  have hg_rel : RELAT_1.isRelation g := fun p hp => by
    obtain ⟨_, x, _, rfl⟩ := (sepSet_iff _ _ _).mp hp; exact ⟨x, f x, rfl⟩
  have hg_fun : FUNCT_1.isFunction g := ⟨hg_rel, fun x y1 y2 h1 h2 => by
    obtain ⟨_, x1, _, e1⟩ := (sepSet_iff _ _ _).mp h1
    obtain ⟨_, x2, _, e2⟩ := (sepSet_iff _ _ _).mp h2
    obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 e1
    obtain ⟨hx, rfl⟩ := XTUPLE_0.th1 e2
    rw [hx]⟩
  have hg_dom : RELAT_1.dom g = X := TARSKI.th1 fun x => ⟨fun hx => by
    obtain ⟨y, hy⟩ := (RELAT_1.dom_iff g x).mp hx
    exact ((ZFMISC_1.th87).mp ((sepSet_iff _ _ _).mp hy).1).1,
    fun hx => (RELAT_1.dom_iff g x).mpr ⟨f x, (sepSet_iff _ _ _).mpr ⟨(ZFMISC_1.th87).mpr ⟨hx, hf x hx⟩, ⟨x, hx, rfl⟩⟩⟩⟩
  have hg_rng : RELAT_1.rng g ⊆ Y := fun y hy => by
    obtain ⟨x, hx⟩ := (RELAT_1.rng_iff g y).mp hy
    exact ((ZFMISC_1.th87).mp ((sepSet_iff _ _ _).mp hx).1).2
  have hg_one : FUNCT_1.isOneToOne g := fun x1 x2 hx1 hx2 hEq => by
    have h1 : TARSKI.pair x1 (FUNCT_1.apply g x1) ∈ g := FUNCT_1.def2.1 hx1
    have h2 : TARSKI.pair x2 (FUNCT_1.apply g x2) ∈ g := FUNCT_1.def2.1 hx2
    obtain ⟨_, a1, ha1, e1⟩ := (sepSet_iff _ _ _).mp h1
    obtain ⟨_, a2, ha2, e2⟩ := (sepSet_iff _ _ _).mp h2
    obtain ⟨rfl, hf1⟩ := XTUPLE_0.th1 e1
    obtain ⟨rfl, hf2⟩ := XTUPLE_0.th1 e2
    exact hinj x1 x2 ha1 ha2 (hf1.symm.trans (hEq.trans hf2))
  have heq : TARSKI.are_equipotent X (RELAT_1.rng g) :=
    (WELLORD2.are_equipotent_fun X (RELAT_1.rng g)).mpr ⟨g, hg_fun, hg_one, hg_dom, rfl⟩
  rw [card_eq_of_equipotent heq]
  exact CARD_1.th11 hg_rng

private theorem misses_of {A B : TarskiSet.{u}} (h : ∀ x, x ∈ A → x ∈ B → False) :
    XBOOLE_0.misses A B :=
  TARSKI.th1 fun x => ⟨fun hx => let ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp hx; (h x h1 h2).elim,
    fun hx => ((XBOOLE_0.empty_iff x).mp hx).elim⟩

/-! ## Theorems `th1`–`th3` -/

/-- `CARD_2:1`: nonempty set equipotent to `Y` implies `Y ≠ ∅ ∧ ∃ y, y ∈ Y`. -/
theorem th1 {x X Y : TarskiSet.{u}} (hx : x ∈ X) (heq : TARSKI.are_equipotent X Y) :
    Y ≠ ∅ ∧ ∃ y, y ∈ Y := by
  obtain ⟨Z, hZ1, _, _⟩ := heq
  obtain ⟨y, hy, _⟩ := hZ1 x hx
  exact ⟨fun h0 => (XBOOLE_0.empty_iff y).mp (h0 ▸ hy), ⟨y, hy⟩⟩

/-- `CARD_2:2`: `bool X, bool card X are_equipotent ∧ card bool X = card bool card X`. -/
theorem th2 (X : TarskiSet.{u}) :
    TARSKI.are_equipotent (ZFMISC_1.bool X) (ZFMISC_1.bool (card X)) ∧
    card (ZFMISC_1.bool X) = card (ZFMISC_1.bool (card X)) := by
  obtain ⟨f, hf, h11, hdom, hrng⟩ := (WELLORD2.are_equipotent_fun X (card X)).mp (CARD_1.def2 X)
  have hbij : TARSKI.are_equipotent (ZFMISC_1.bool X) (ZFMISC_1.bool (card X)) := by
    refine equipotent_of_bij (fun A => RELAT_1.image f A) (fun B => RELAT_1.invimage f B) ?_ ?_ ?_ ?_
    · intro A _
      rw [ZFMISC_1.def1]; intro y hy
      obtain ⟨x, hxy, _⟩ := (RELAT_1.def13 f A y).mp hy
      exact hrng ▸ (RELAT_1.rng_iff f y).mpr ⟨x, hxy⟩
    · intro B _
      rw [ZFMISC_1.def1]; intro x hx
      obtain ⟨y, hxy, _⟩ := (RELAT_1.def14 f B x).mp hx
      exact hdom ▸ (RELAT_1.dom_iff f x).mpr ⟨y, hxy⟩
    · intro A hA
      have hAX : A ⊆ X := (ZFMISC_1.def1 _ _).mp hA
      refine TARSKI.th1 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨y, hxy, hyImg⟩ := (RELAT_1.def14 f _ x).mp hx
        obtain ⟨x', hx'y, hx'A⟩ := (RELAT_1.def13 f A y).mp hyImg
        have hxd : x ∈ RELAT_1.dom f := (RELAT_1.dom_iff f x).mpr ⟨y, hxy⟩
        have hx'd : x' ∈ RELAT_1.dom f := (RELAT_1.dom_iff f x').mpr ⟨y, hx'y⟩
        have hfx : FUNCT_1.apply f x = y := hf.2 x _ y (FUNCT_1.def2.1 hxd) hxy
        have hfx' : FUNCT_1.apply f x' = y := hf.2 x' _ y (FUNCT_1.def2.1 hx'd) hx'y
        rw [h11 x x' hxd hx'd (hfx.trans hfx'.symm)]; exact hx'A
      · have hxd : x ∈ RELAT_1.dom f := hdom ▸ hAX x hx
        have hp : TARSKI.pair x (FUNCT_1.apply f x) ∈ f := FUNCT_1.def2.1 hxd
        exact (RELAT_1.def14 f _ x).mpr ⟨FUNCT_1.apply f x, hp, (RELAT_1.def13 f A _).mpr ⟨x, hp, hx⟩⟩
    · intro B hB
      have hBC : B ⊆ card X := (ZFMISC_1.def1 _ _).mp hB
      refine TARSKI.th1 fun y => ⟨fun hy => ?_, fun hy => ?_⟩
      · obtain ⟨x, hxy, hxPre⟩ := (RELAT_1.def13 f _ y).mp hy
        obtain ⟨y', hxy', hy'B⟩ := (RELAT_1.def14 f B x).mp hxPre
        exact hf.2 x y y' hxy hxy' ▸ hy'B
      · have hyr : y ∈ RELAT_1.rng f := hrng ▸ hBC y hy
        obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff f y).mp hyr
        exact (RELAT_1.def13 f _ y).mpr ⟨x, hxy, (RELAT_1.def14 f B x).mpr ⟨y, hxy, hy⟩⟩
  exact ⟨hbij, card_eq_of_equipotent hbij⟩

/-- `CARD_2:3`: `Z ∈ Funcs(X, Y) → Z, X are_equipotent ∧ card Z = card X`. -/
theorem th3 {X Y Z : TarskiSet.{u}} (hZ : Z ∈ FUNCT_2.Funcs X Y) :
    TARSKI.are_equipotent Z X ∧ card Z = card X := by
  obtain ⟨f, hf, hEq, hdom, _⟩ := (FUNCT_2.def2 X Y Z).mp hZ
  rw [hEq]
  have hbij : TARSKI.are_equipotent f X := by
    refine equipotent_of_bij (fun p => XTUPLE_0.fst p) (fun x => TARSKI.pair x (FUNCT_1.apply f x)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨x, y, rfl⟩ := hf.1 p hp
      rw [XTUPLE_0.fst_pair, ← hdom]
      exact (RELAT_1.dom_iff f x).mpr ⟨y, hp⟩
    · intro x hx
      exact FUNCT_1.def2.1 (hdom ▸ hx)
    · intro p hp
      obtain ⟨x, y, rfl⟩ := hf.1 p hp
      rw [XTUPLE_0.fst_pair]
      have hxd : x ∈ RELAT_1.dom f := (RELAT_1.dom_iff f x).mpr ⟨y, hp⟩
      rw [(hf.2 x _ y (FUNCT_1.def2.1 hxd) hp)]
    · intro x _; exact XTUPLE_0.fst_pair x _
  exact ⟨hbij, card_eq_of_equipotent hbij⟩

/-! ## Local lemmas `lm1`–`lm2` & definitions `def1`–`def3` -/

/-- `CARD_2:Lm1`: `x1 ≠ x2 → A +^ B, [:A, {x1}:] ∪ [:B, {x2}:] are_equipotent`. -/
theorem lm1 {A B x1 x2 : TarskiSet.{u}} (hA : isOrdinal A) (hB : isOrdinal B) (hne : x1 ≠ x2) :
    TARSKI.are_equipotent (A +^ B) (ZFMISC_1.product A (TARSKI.singleton x1) ∪ ZFMISC_1.product B (TARSKI.singleton x2)) ∧
    card (A +^ B) = card (ZFMISC_1.product A (TARSKI.singleton x1) ∪ ZFMISC_1.product B (TARSKI.singleton x2)) := by
  have hAB : isOrdinal (A +^ B) := ORDINAL2.ordinalAdd_isOrdinal A B
  let f : TarskiSet.{u} → TarskiSet.{u} := fun z =>
    if z ∈ A then TARSKI.pair z x1 else TARSKI.pair (ORDINAL3.ordinalSub z A) x2
  let g : TarskiSet.{u} → TarskiSet.{u} := fun p =>
    if XTUPLE_0.snd p = x1 then XTUPLE_0.fst p else A +^ XTUPLE_0.fst p
  have hbij : TARSKI.are_equipotent (A +^ B)
      (ZFMISC_1.product A (TARSKI.singleton x1) ∪ ZFMISC_1.product B (TARSKI.singleton x2)) := by
    refine equipotent_of_bij f g ?_ ?_ ?_ ?_
    · intro z hz
      rw [XBOOLE_0.def3]
      by_cases hzA : z ∈ A
      · left; simp only [f, hzA, ite_true]
        exact (ZFMISC_1.th87).mpr ⟨hzA, (TARSKI.def1 _ _).mpr rfl⟩
      · right; simp only [f, hzA, ite_false]
        have hzO : isOrdinal z := ORDINAL1.th13 hAB hz
        have hAz : A ⊆ z := (ORDINAL1.th16 hA hzO).resolve_right hzA
        have hsub : A +^ ORDINAL3.ordinalSub z A = z := ((ORDINAL3.def5 hzO hA).1 hAz).symm
        have hsubO : isOrdinal (ORDINAL3.ordinalSub z A) := ORDINAL3.ordinalSub_isOrdinal z A
        have hsubB : ORDINAL3.ordinalSub z A ∈ B :=
          ORDINAL3.th22 hA hsubO hB (hsub.symm ▸ hz)
        exact (ZFMISC_1.th87).mpr ⟨hsubB, (TARSKI.def1 _ _).mpr rfl⟩
    · intro p hp
      rcases (XBOOLE_0.def3 _ _ _).mp hp with h1 | h2
      · obtain ⟨a, y, ha, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp h1
        have hy1 : y = x1 := (TARSKI.def1 _ _).mp hy
        subst hy1; simp only [g, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, ite_true]
        exact (ORDINAL3.th24 hA hB).1 a ha
      · obtain ⟨b, y, hb, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp h2
        have hy2 : y = x2 := (TARSKI.def1 _ _).mp hy
        subst hy2; simp only [g, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, hne.symm, ite_false]
        exact ORDINAL2.th32 (ORDINAL1.th13 hB hb) hB hA hb
    · intro z hz
      by_cases hzA : z ∈ A
      · simp only [f, g, hzA, ite_true, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair]
      · simp only [f, g, hzA, ite_false, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, hne.symm]
        have hzO : isOrdinal z := ORDINAL1.th13 hAB hz
        exact ((ORDINAL3.def5 hzO hA).1 ((ORDINAL1.th16 hA hzO).resolve_right hzA)).symm
    · intro p hp
      rcases (XBOOLE_0.def3 _ _ _).mp hp with h1 | h2
      · obtain ⟨a, y, ha, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp h1
        have hy1 : y = x1 := (TARSKI.def1 _ _).mp hy
        subst hy1; simp only [g, f, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, ite_true, ha]
      · obtain ⟨b, y, hb, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp h2
        have hy2 : y = x2 := (TARSKI.def1 _ _).mp hy
        subst hy2; simp only [g, f, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, hne.symm, ite_false]
        have hbO : isOrdinal b := ORDINAL1.th13 hB hb
        have hnotA : A +^ b ∉ A := fun hmem =>
          ORDINAL1.th5 ((ORDINAL3.th24 hA hbO).1 (A +^ b) hmem) (fun _ h => h)
        simp only [hnotA, ite_false]
        rw [ORDINAL3.th52 hA hbO]
  exact ⟨hbij, card_eq_of_equipotent hbij⟩

/-- `CARD_2:Lm2`: `[:X, Y:], [:Y, X:] are_equipotent ∧ card [:X, Y:] = card [:Y, X:]`. -/
theorem lm2 (X Y : TarskiSet.{u}) :
    TARSKI.are_equipotent (ZFMISC_1.product X Y) (ZFMISC_1.product Y X) ∧
    card (ZFMISC_1.product X Y) = card (ZFMISC_1.product Y X) := by
  have hbij : TARSKI.are_equipotent (ZFMISC_1.product X Y) (ZFMISC_1.product Y X) := by
    refine equipotent_of_bij (fun p => TARSKI.pair (XTUPLE_0.snd p) (XTUPLE_0.fst p))
      (fun p => TARSKI.pair (XTUPLE_0.snd p) (XTUPLE_0.fst p)) ?_ ?_ ?_ ?_
    · intro p hp; obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]; exact (ZFMISC_1.th87).mpr ⟨hy, hx⟩
    · intro p hp; obtain ⟨y, x, hy, hx, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]; exact (ZFMISC_1.th87).mpr ⟨hx, hy⟩
    · intro p hp; obtain ⟨x, y, _, _, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    · intro p hp; obtain ⟨y, x, _, _, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨hbij, card_eq_of_equipotent hbij⟩

/-- `CARD_2:def 1` — cardinal addition `M +` N = card (M +^ N)`. -/
noncomputable def cardAdd (M N : TarskiSet.{u}) : TarskiSet.{u} :=
  card (M +^ N)

/-- `CARD_2:def 2` — cardinal multiplication `M *` N = card [:M, N:]`. -/
noncomputable def cardMul (M N : TarskiSet.{u}) : TarskiSet.{u} :=
  card (ZFMISC_1.product M N)

/-- `CARD_2:def 3` — cardinal exponentiation `exp(M, N) = card Funcs(N, M)`. -/
noncomputable def cardExp (M N : TarskiSet.{u}) : TarskiSet.{u} :=
  card (FUNCT_2.Funcs N M)

theorem def1 (M N : TarskiSet.{u}) : cardAdd M N = card (M +^ N) := rfl
theorem def2 (M N : TarskiSet.{u}) : cardMul M N = card (ZFMISC_1.product M N) := rfl
theorem def3 (M N : TarskiSet.{u}) : cardExp M N = card (FUNCT_2.Funcs N M) := rfl

theorem cardAdd_isCardinal (M N : TarskiSet.{u}) : isCardinal (cardAdd M N) := card_isCardinal _
theorem cardMul_isCardinal (M N : TarskiSet.{u}) : isCardinal (cardMul M N) := card_isCardinal _
theorem cardExp_isCardinal (M N : TarskiSet.{u}) : isCardinal (cardExp M N) := card_isCardinal _

private theorem zero_ne_one : (∅ : TarskiSet.{u}) ≠ CARD_1.num1 := fun h => by
  have h1 : (∅ : TarskiSet.{u}) ∈ CARD_1.num1 := by
    rw [CARD_1.th49]; exact (TARSKI.def1 ∅ ∅).mpr rfl
  exact XBOOLE_0.emptySet_empty ⟨∅, h ▸ h1⟩

private theorem one_eq_num1 : FUNCT_3.one = CARD_1.num1 := CARD_1.th49.symm

theorem cardAdd_comm {M N : TarskiSet.{u}} (hM : isCardinal M) (hN : isCardinal N) :
    cardAdd M N = cardAdd N M := by
  unfold cardAdd
  rw [(lm1 (cardinal_isOrdinal hM) (cardinal_isOrdinal hN) zero_ne_one).2,
      XBOOLE_0.union_comm,
      ← (lm1 (cardinal_isOrdinal hN) (cardinal_isOrdinal hM) zero_ne_one.symm).2]

theorem cardMul_comm (M N : TarskiSet.{u}) : cardMul M N = cardMul N M :=
  (lm2 M N).2

/-! ## Theorems `th4`–`th35`: cardinal arithmetic -/

theorem th4 (X Y : TarskiSet.{u}) :
    TARSKI.are_equipotent (ZFMISC_1.product X Y) (ZFMISC_1.product Y X) ∧
    card (ZFMISC_1.product X Y) = card (ZFMISC_1.product Y X) :=
  lm2 X Y

theorem th5 (X Y Z : TarskiSet.{u}) :
    TARSKI.are_equipotent (ZFMISC_1.product (ZFMISC_1.product X Y) Z)
      (ZFMISC_1.product X (ZFMISC_1.product Y Z)) ∧
    card (ZFMISC_1.product (ZFMISC_1.product X Y) Z) =
      card (ZFMISC_1.product X (ZFMISC_1.product Y Z)) := by
  have hbij : TARSKI.are_equipotent (ZFMISC_1.product (ZFMISC_1.product X Y) Z)
      (ZFMISC_1.product X (ZFMISC_1.product Y Z)) := by
    refine equipotent_of_bij
      (fun p => TARSKI.pair (XTUPLE_0.fst (XTUPLE_0.fst p))
        (TARSKI.pair (XTUPLE_0.snd (XTUPLE_0.fst p)) (XTUPLE_0.snd p)))
      (fun p => TARSKI.pair (TARSKI.pair (XTUPLE_0.fst p) (XTUPLE_0.fst (XTUPLE_0.snd p)))
        (XTUPLE_0.snd (XTUPLE_0.snd p))) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨xy, z, hxy, hz, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hxy
      simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact (ZFMISC_1.th87).mpr ⟨hx, (ZFMISC_1.th87).mpr ⟨hy, hz⟩⟩
    · intro p hp
      obtain ⟨x, yz, hx, hyz, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      obtain ⟨y, z, hy, hz, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hyz
      simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact (ZFMISC_1.th87).mpr ⟨(ZFMISC_1.th87).mpr ⟨hx, hy⟩, hz⟩
    · intro p hp
      obtain ⟨xy, z, hxy, _, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      obtain ⟨x, y, _, _, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hxy
      simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    · intro p hp
      obtain ⟨x, yz, _, hyz, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      obtain ⟨y, z, _, _, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hyz
      simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨hbij, card_eq_of_equipotent hbij⟩

theorem th6 (X x : TarskiSet.{u}) :
    TARSKI.are_equipotent X (ZFMISC_1.product X (TARSKI.singleton x)) ∧
    card X = card (ZFMISC_1.product X (TARSKI.singleton x)) := by
  have hbij : TARSKI.are_equipotent X (ZFMISC_1.product X (TARSKI.singleton x)) := by
    refine equipotent_of_bij (fun a => TARSKI.pair a x) (fun p => XTUPLE_0.fst p) ?_ ?_ ?_ ?_
    · intro a ha; exact (ZFMISC_1.th87).mpr ⟨ha, (TARSKI.def1 _ _).mpr rfl⟩
    · intro p hp; obtain ⟨a, y, ha, _, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      rw [XTUPLE_0.fst_pair]; exact ha
    · intro a _; exact XTUPLE_0.fst_pair a x
    · intro p hp; obtain ⟨a, y, _, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      rw [XTUPLE_0.fst_pair, (TARSKI.def1 _ _).mp hy]
  exact ⟨hbij, card_eq_of_equipotent hbij⟩

theorem th8 {X1 X2 Y1 Y2 : TarskiSet.{u}}
    (h1 : TARSKI.are_equipotent X1 Y1) (h2 : TARSKI.are_equipotent X2 Y2) :
    TARSKI.are_equipotent (ZFMISC_1.product X1 X2) (ZFMISC_1.product Y1 Y2) ∧
    card (ZFMISC_1.product X1 X2) = card (ZFMISC_1.product Y1 Y2) := by
  obtain ⟨f1, hf1, h11_1, hd1, hr1⟩ := (WELLORD2.are_equipotent_fun X1 Y1).mp h1
  obtain ⟨f2, hf2, h11_2, hd2, hr2⟩ := (WELLORD2.are_equipotent_fun X2 Y2).mp h2
  have hbij : TARSKI.are_equipotent (ZFMISC_1.product X1 X2) (ZFMISC_1.product Y1 Y2) := by
    refine equipotent_of_bij
      (fun p => TARSKI.pair (FUNCT_1.apply f1 (XTUPLE_0.fst p)) (FUNCT_1.apply f2 (XTUPLE_0.snd p)))
      (fun p => TARSKI.pair (FUNCT_1.apply (FUNCT_1.inv f1) (XTUPLE_0.fst p))
        (FUNCT_1.apply (FUNCT_1.inv f2) (XTUPLE_0.snd p))) ?_ ?_ ?_ ?_
    · intro p hp; obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact (ZFMISC_1.th87).mpr
        ⟨hr1 ▸ (FUNCT_1.def3 hf1.2).mpr ⟨a, hd1 ▸ ha, rfl⟩,
         hr2 ▸ (FUNCT_1.def3 hf2.2).mpr ⟨b, hd2 ▸ hb, rfl⟩⟩
    · intro p hp; obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      have ha1 : a ∈ RELAT_1.dom (FUNCT_1.inv f1) := by rw [← (FUNCT_1.th33 h11_1).1, hr1]; exact ha
      have hb2 : b ∈ RELAT_1.dom (FUNCT_1.inv f2) := by rw [← (FUNCT_1.th33 h11_2).1, hr2]; exact hb
      exact (ZFMISC_1.th87).mpr
        ⟨by rw [← hd1, (FUNCT_1.th33 h11_1).2]; exact (FUNCT_1.def3 (FUNCT_1.inv_isFunction hf1 h11_1).2).mpr ⟨a, ha1, rfl⟩,
         by rw [← hd2, (FUNCT_1.th33 h11_2).2]; exact (FUNCT_1.def3 (FUNCT_1.inv_isFunction hf2 h11_2).2).mpr ⟨b, hb2, rfl⟩⟩
    · intro p hp; obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      rw [(FUNCT_1.th34 hf1 h11_1 (hd1 ▸ ha)).1, (FUNCT_1.th34 hf2 h11_2 (hd2 ▸ hb)).1]
    · intro p hp; obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      rw [(FUNCT_1.th35 hf1 h11_1 (hr1 ▸ ha)).1, (FUNCT_1.th35 hf2 h11_2 (hr2 ▸ hb)).1]
  exact ⟨hbij, card_eq_of_equipotent hbij⟩

theorem lm3 (X Y : TarskiSet.{u}) :
    TARSKI.are_equipotent (ZFMISC_1.product X Y) (ZFMISC_1.product (card X) Y) :=
  (th8 (CARD_1.def2 X) (equipotent_refl Y)).1

theorem th7 (X Y : TarskiSet.{u}) :
    TARSKI.are_equipotent (ZFMISC_1.product X Y) (ZFMISC_1.product (card X) Y) ∧
    TARSKI.are_equipotent (ZFMISC_1.product X Y) (ZFMISC_1.product X (card Y)) ∧
    TARSKI.are_equipotent (ZFMISC_1.product X Y) (ZFMISC_1.product (card X) (card Y)) ∧
    card (ZFMISC_1.product X Y) = card (ZFMISC_1.product (card X) (card Y)) := by
  have h1 := (th8 (CARD_1.def2 X) (equipotent_refl Y)).1
  have h2 := (th8 (equipotent_refl X) (CARD_1.def2 Y)).1
  have h3 := (th8 (CARD_1.def2 X) (CARD_1.def2 Y)).1
  exact ⟨h1, h2, h3, card_eq_of_equipotent h3⟩

theorem th9 {A B x1 x2 : TarskiSet.{u}} (hA : isOrdinal A) (hB : isOrdinal B) (hne : x1 ≠ x2) :
    TARSKI.are_equipotent (A +^ B)
      (ZFMISC_1.product A (TARSKI.singleton x1) ∪ ZFMISC_1.product B (TARSKI.singleton x2)) ∧
    card (A +^ B) = card (ZFMISC_1.product A (TARSKI.singleton x1) ∪ ZFMISC_1.product B (TARSKI.singleton x2)) :=
  lm1 hA hB hne

theorem th10 {K M x1 x2 : TarskiSet.{u}} (hK : isCardinal K) (hM : isCardinal M) (hne : x1 ≠ x2) :
    TARSKI.are_equipotent (cardAdd K M)
      (ZFMISC_1.product K (TARSKI.singleton x1) ∪ ZFMISC_1.product M (TARSKI.singleton x2)) ∧
    cardAdd K M = card (ZFMISC_1.product K (TARSKI.singleton x1) ∪ ZFMISC_1.product M (TARSKI.singleton x2)) := by
  have h := lm1 (cardinal_isOrdinal hK) (cardinal_isOrdinal hM) hne
  exact ⟨equipotent_trans (equipotent_symm (CARD_1.def2 (K +^ M))) h.1, h.2⟩

theorem th11 {A B : TarskiSet.{u}} (hA : isOrdinal A) (hB : isOrdinal B) :
    TARSKI.are_equipotent (A *^ B) (ZFMISC_1.product A B) ∧
    card (A *^ B) = card (ZFMISC_1.product A B) := by
  have hbij : TARSKI.are_equipotent (A *^ B) (ZFMISC_1.product A B) := by
    by_cases hB0 : B = ∅
    · subst hB0
      rw [ORDINAL2.th38 hA, (ZFMISC_1.th90).mpr (Or.inr rfl)]
      exact equipotent_refl ∅
    · have hAB : isOrdinal (A *^ B) := ORDINAL2.ordinalMul_isOrdinal A B
      have h1O : isOrdinal FUNCT_3.one := one_eq_num1.symm ▸ ORDINAL1.th17 ORDINAL1.empty_isOrdinal
      let f : TarskiSet.{u} → TarskiSet.{u} := fun z =>
        TARSKI.pair (ORDINAL3.ordinalDiv z B) (ORDINAL3.ordinalMod z B)
      let g : TarskiSet.{u} → TarskiSet.{u} := fun p =>
        (XTUPLE_0.fst p *^ B) +^ XTUPLE_0.snd p
      refine equipotent_of_bij f g ?_ ?_ ?_ ?_
      · intro z hz
        have hzO : isOrdinal z := ORDINAL1.th13 hAB hz
        obtain ⟨R, hRO, hEq, hRB⟩ := (ORDINAL3.def6 hzO hB).1 hB0
        have hqO : isOrdinal (ORDINAL3.ordinalDiv z B) := ORDINAL3.ordinalDiv_isOrdinal z B
        have hmod : ORDINAL3.ordinalMod z B = R := by
          rw [ORDINAL3.def7]
          have hsub : ORDINAL3.ordinalSub z (ORDINAL3.ordinalDiv z B *^ B) =
              ORDINAL3.ordinalSub (ORDINAL3.ordinalDiv z B *^ B +^ R) (ORDINAL3.ordinalDiv z B *^ B) :=
            congrArg (fun u => ORDINAL3.ordinalSub u _) hEq
          rw [hsub, ORDINAL3.th52 (ORDINAL2.ordinalMul_isOrdinal _ _) hRO]
        have hqA : ORDINAL3.ordinalDiv z B ∈ A := Classical.byContradiction fun hnot => by
          have hAq : A ⊆ ORDINAL3.ordinalDiv z B := (ORDINAL1.th16 hA hqO).resolve_right hnot
          have h1 : A *^ B ⊆ ORDINAL3.ordinalDiv z B *^ B :=
            ORDINAL2.th41 hA hqO hB hAq
          have h2 : ORDINAL3.ordinalDiv z B *^ B ⊆ z := fun u hu =>
            hEq.symm ▸ (ORDINAL3.th24 (ORDINAL2.ordinalMul_isOrdinal _ _) hRO).1 u hu
          exact ORDINAL1.th5 (h2 _ (h1 _ hz)) (fun _ h => h)
        exact (ZFMISC_1.th87).mpr ⟨hqA, hmod ▸ hRB⟩
      · intro p hp
        obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
        simp only [g, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
        have haO := ORDINAL1.th13 hA ha
        have hbO := ORDINAL1.th13 hB hb
        have hsa : ORDINAL1.succ a ⊆ A := (ORDINAL1.th21 haO hA).mp ha
        have h1 : (a *^ B) +^ b ∈ (a *^ B) +^ B :=
          ORDINAL2.th32 hbO hB (ORDINAL2.ordinalMul_isOrdinal _ _) hb
        have h2 : (a *^ B) +^ B = ORDINAL1.succ a *^ B := by
          rw [← ORDINAL2.th31 haO, ORDINAL3.th46 haO h1O hB, (ORDINAL2.th39 hB).1]
        rw [h2] at h1
        exact ORDINAL2.th41 (ORDINAL1.th17 haO) hA hB hsa _ h1
      · intro z hz
        have hzO : isOrdinal z := ORDINAL1.th13 hAB hz
        obtain ⟨R, hRO, hEq, _⟩ := (ORDINAL3.def6 hzO hB).1 hB0
        have hmod : ORDINAL3.ordinalMod z B = R := by
          rw [ORDINAL3.def7]
          have hsub : ORDINAL3.ordinalSub z (ORDINAL3.ordinalDiv z B *^ B) =
              ORDINAL3.ordinalSub (ORDINAL3.ordinalDiv z B *^ B +^ R) (ORDINAL3.ordinalDiv z B *^ B) :=
            congrArg (fun u => ORDINAL3.ordinalSub u _) hEq
          rw [hsub, ORDINAL3.th52 (ORDINAL2.ordinalMul_isOrdinal _ _) hRO]
        simp only [f, g, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, hmod]
        exact hEq.symm
      · intro p hp
        obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
        simp only [g, f, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
        have haO := ORDINAL1.th13 hA ha
        have hbO := ORDINAL1.th13 hB hb
        have hzO : isOrdinal ((a *^ B) +^ b) := ORDINAL2.ordinalAdd_isOrdinal _ _
        obtain ⟨R, hRO, hEq, hRB⟩ := (ORDINAL3.def6 hzO hB).1 hB0
        have hqO : isOrdinal (ORDINAL3.ordinalDiv ((a *^ B) +^ b) B) := ORDINAL3.ordinalDiv_isOrdinal _ _
        have hqEq : a = ORDINAL3.ordinalDiv ((a *^ B) +^ b) B := by
          have hna : ¬ a ∈ ORDINAL3.ordinalDiv ((a *^ B) +^ b) B := fun hlt => by
            have h1 : (a *^ B) +^ b ∈ (a *^ B) +^ B :=
              ORDINAL2.th32 hbO hB (ORDINAL2.ordinalMul_isOrdinal _ _) hb
            have h2 : (a *^ B) +^ B = ORDINAL1.succ a *^ B := by
              rw [← ORDINAL2.th31 haO, ORDINAL3.th46 haO h1O hB, (ORDINAL2.th39 hB).1]
            rw [h2] at h1
            have h3 : ORDINAL1.succ a *^ B ⊆ ORDINAL3.ordinalDiv ((a *^ B) +^ b) B *^ B :=
              ORDINAL2.th41 (ORDINAL1.th17 haO) hqO hB ((ORDINAL1.th21 haO hqO).mp hlt)
            have h4 : ORDINAL3.ordinalDiv ((a *^ B) +^ b) B *^ B ⊆ (a *^ B) +^ b := fun u hu =>
              hEq.symm ▸ (ORDINAL3.th24 (ORDINAL2.ordinalMul_isOrdinal _ _) hRO).1 u hu
            exact ORDINAL1.th5 (h4 _ (h3 _ h1)) (fun _ h => h)
          have hnq : ¬ ORDINAL3.ordinalDiv ((a *^ B) +^ b) B ∈ a := fun hlt => by
            have h1 : (ORDINAL3.ordinalDiv ((a *^ B) +^ b) B *^ B) +^ R ∈
                (ORDINAL3.ordinalDiv ((a *^ B) +^ b) B *^ B) +^ B :=
              ORDINAL2.th32 hRO hB (ORDINAL2.ordinalMul_isOrdinal _ _) hRB
            have h2 : (ORDINAL3.ordinalDiv ((a *^ B) +^ b) B *^ B) +^ B =
                ORDINAL1.succ (ORDINAL3.ordinalDiv ((a *^ B) +^ b) B) *^ B := by
              rw [← ORDINAL2.th31 hqO, ORDINAL3.th46 hqO h1O hB, (ORDINAL2.th39 hB).1]
            rw [h2, ← hEq] at h1
            have h3 : ORDINAL1.succ (ORDINAL3.ordinalDiv ((a *^ B) +^ b) B) *^ B ⊆ a *^ B :=
              ORDINAL2.th41 (ORDINAL1.th17 hqO) haO hB ((ORDINAL1.th21 hqO haO).mp hlt)
            have h4 : a *^ B ⊆ (a *^ B) +^ b :=
              (ORDINAL3.th24 (ORDINAL2.ordinalMul_isOrdinal _ _) hbO).1
            exact ORDINAL1.th5 (h4 _ (h3 _ h1)) (fun _ h => h)
          rcases ORDINAL1.th14 haO hqO with h | h | h
          · exact (hna h).elim
          · exact h
          · exact (hnq h).elim
        have hmod : ORDINAL3.ordinalMod ((a *^ B) +^ b) B = b := by
          rw [ORDINAL3.def7, ← hqEq, ORDINAL3.th52 (ORDINAL2.ordinalMul_isOrdinal _ _) hbO]
        rw [← hqEq, hmod]
  exact ⟨hbij, card_eq_of_equipotent hbij⟩

private theorem lm4_left {X Y x y : TarskiSet.{u}} (hne : x ≠ y) :
    XBOOLE_0.misses (ZFMISC_1.product (TARSKI.singleton x) X) (ZFMISC_1.product (TARSKI.singleton y) Y) :=
  misses_of fun p hp1 hp2 => by
    obtain ⟨u, _, hu, _, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp1
    obtain ⟨v, _, hv, _, heq⟩ := (ZFMISC_1.def2 _ _ _).mp hp2
    have huv := (XTUPLE_0.th1 heq).1
    rw [(TARSKI.def1 _ _).mp hu, (TARSKI.def1 _ _).mp hv] at huv
    exact hne huv

theorem lm4 {X Y x y : TarskiSet.{u}} (hne : x ≠ y) :
    XBOOLE_0.misses (ZFMISC_1.product X (TARSKI.singleton x)) (ZFMISC_1.product Y (TARSKI.singleton y)) :=
  misses_of fun p hp1 hp2 => by
    obtain ⟨a, u, _, hu, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp1
    obtain ⟨_, v, _, hv, heq⟩ := (ZFMISC_1.def2 _ _ _).mp hp2
    have huv := (XTUPLE_0.th1 heq).2
    exact hne (((TARSKI.def1 _ _).mp hu).symm.trans (huv.trans ((TARSKI.def1 _ _).mp hv)))

theorem th12 {X1 X2 Y1 Y2 x1 x2 y1 y2 : TarskiSet.{u}}
    (h1 : TARSKI.are_equipotent X1 Y1) (h2 : TARSKI.are_equipotent X2 Y2)
    (hx : x1 ≠ x2) (hy : y1 ≠ y2) :
    TARSKI.are_equipotent
      (ZFMISC_1.product X1 (TARSKI.singleton x1) ∪ ZFMISC_1.product X2 (TARSKI.singleton x2))
      (ZFMISC_1.product Y1 (TARSKI.singleton y1) ∪ ZFMISC_1.product Y2 (TARSKI.singleton y2)) ∧
    card (ZFMISC_1.product X1 (TARSKI.singleton x1) ∪ ZFMISC_1.product X2 (TARSKI.singleton x2)) =
      card (ZFMISC_1.product Y1 (TARSKI.singleton y1) ∪ ZFMISC_1.product Y2 (TARSKI.singleton y2)) := by
  have h1' : TARSKI.are_equipotent (ZFMISC_1.product X1 (TARSKI.singleton x1)) (ZFMISC_1.product Y1 (TARSKI.singleton y1)) :=
    equipotent_trans (equipotent_symm (th6 X1 x1).1) (equipotent_trans h1 (th6 Y1 y1).1)
  have h2' : TARSKI.are_equipotent (ZFMISC_1.product X2 (TARSKI.singleton x2)) (ZFMISC_1.product Y2 (TARSKI.singleton y2)) :=
    equipotent_trans (equipotent_symm (th6 X2 x2).1) (equipotent_trans h2 (th6 Y2 y2).1)
  have h := CARD_1.th31 (lm4 hx) (lm4 hy) h1' h2'
  exact ⟨h, card_eq_of_equipotent h⟩

theorem th13 {A B : TarskiSet.{u}} (hA : isOrdinal A) (hB : isOrdinal B) :
    card (A +^ B) = cardAdd (card A) (card B) := by
  rw [(lm1 hA hB zero_ne_one).2,
      (th12 (CARD_1.def2 A) (CARD_1.def2 B) zero_ne_one zero_ne_one).2,
      ← (lm1 (cardinal_isOrdinal (card_isCardinal A)) (cardinal_isOrdinal (card_isCardinal B)) zero_ne_one).2]
  rfl

theorem th14 {A B : TarskiSet.{u}} (hA : isOrdinal A) (hB : isOrdinal B) :
    card (A *^ B) = cardMul (card A) (card B) := by
  rw [(th11 hA hB).2, (th7 A B).2.2.2]; rfl

theorem th15 (X Y : TarskiSet.{u}) :
    TARSKI.are_equipotent
      (ZFMISC_1.product X (TARSKI.singleton ∅) ∪ ZFMISC_1.product Y (TARSKI.singleton CARD_1.num1))
      (ZFMISC_1.product Y (TARSKI.singleton ∅) ∪ ZFMISC_1.product X (TARSKI.singleton CARD_1.num1)) ∧
    card (ZFMISC_1.product X (TARSKI.singleton ∅) ∪ ZFMISC_1.product Y (TARSKI.singleton CARD_1.num1)) =
      card (ZFMISC_1.product Y (TARSKI.singleton ∅) ∪ ZFMISC_1.product X (TARSKI.singleton CARD_1.num1)) := by
  rw [XBOOLE_0.union_comm (ZFMISC_1.product Y (TARSKI.singleton ∅))]
  exact th12 (equipotent_refl X) (equipotent_refl Y) zero_ne_one zero_ne_one.symm

theorem th16 (X1 X2 Y1 Y2 : TarskiSet.{u}) :
    TARSKI.are_equipotent (ZFMISC_1.product X1 X2 ∪ ZFMISC_1.product Y1 Y2)
      (ZFMISC_1.product X2 X1 ∪ ZFMISC_1.product Y2 Y1) ∧
    card (ZFMISC_1.product X1 X2 ∪ ZFMISC_1.product Y1 Y2) =
      card (ZFMISC_1.product X2 X1 ∪ ZFMISC_1.product Y2 Y1) := by
  have hbij : TARSKI.are_equipotent (ZFMISC_1.product X1 X2 ∪ ZFMISC_1.product Y1 Y2)
      (ZFMISC_1.product X2 X1 ∪ ZFMISC_1.product Y2 Y1) := by
    refine equipotent_of_bij (fun p => TARSKI.pair (XTUPLE_0.snd p) (XTUPLE_0.fst p))
      (fun p => TARSKI.pair (XTUPLE_0.snd p) (XTUPLE_0.fst p)) ?_ ?_ ?_ ?_
    · intro p hp; rw [XBOOLE_0.def3]; rcases (XBOOLE_0.def3 _ _ _).mp hp with h | h
      · obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp h
        left; rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]; exact (ZFMISC_1.th87).mpr ⟨hb, ha⟩
      · obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp h
        right; rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]; exact (ZFMISC_1.th87).mpr ⟨hb, ha⟩
    · intro p hp; rw [XBOOLE_0.def3]; rcases (XBOOLE_0.def3 _ _ _).mp hp with h | h
      · obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp h
        left; rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]; exact (ZFMISC_1.th87).mpr ⟨hb, ha⟩
      · obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp h
        right; rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]; exact (ZFMISC_1.th87).mpr ⟨hb, ha⟩
    · intro p hp; rcases (XBOOLE_0.def3 _ _ _).mp hp with h | h <;>
        (obtain ⟨a, b, _, _, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp h; simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair])
    · intro p hp; rcases (XBOOLE_0.def3 _ _ _).mp hp with h | h <;>
        (obtain ⟨a, b, _, _, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp h; simp only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair])
  exact ⟨hbij, card_eq_of_equipotent hbij⟩

theorem th17 {X Y x y : TarskiSet.{u}} (hne : x ≠ y) :
    cardAdd (card X) (card Y) =
      card (ZFMISC_1.product X (TARSKI.singleton x) ∪ ZFMISC_1.product Y (TARSKI.singleton y)) := by
  rw [(th10 (card_isCardinal X) (card_isCardinal Y) hne).2,
      (th12 (equipotent_symm (CARD_1.def2 X)) (equipotent_symm (CARD_1.def2 Y)) hne hne).2]

theorem th18 {M : TarskiSet.{u}} (hM : isCardinal M) : cardAdd M ∅ = M := by
  unfold cardAdd; rw [ORDINAL2.th27 (cardinal_isOrdinal hM)]; exact card_cardinal_eq hM

theorem th19 {K M N : TarskiSet.{u}} (hK : isCardinal K) (hM : isCardinal M) (hN : isCardinal N) :
    cardAdd (cardAdd K M) N = cardAdd K (cardAdd M N) := by
  have hKo := cardinal_isOrdinal hK
  have hMo := cardinal_isOrdinal hM
  have hNo := cardinal_isOrdinal hN
  rw [def1 K M, ← card_cardinal_eq hN, ← th13 (ORDINAL2.ordinalAdd_isOrdinal K M) hNo,
      ORDINAL3.th30 hKo hMo hNo,
      th13 hKo (ORDINAL2.ordinalAdd_isOrdinal M N), card_cardinal_eq hK, card_cardinal_eq hN]; rfl

theorem th20 (K : TarskiSet.{u}) : cardMul K ∅ = ∅ := by
  unfold cardMul; rw [(ZFMISC_1.th90).mpr (Or.inr rfl)]; exact CARD_1.th27

theorem th21 {K : TarskiSet.{u}} (hK : isCardinal K) : cardMul K CARD_1.num1 = K := by
  unfold cardMul; rw [CARD_1.th49, ← (th6 K CARD_1.num0).2]; exact card_cardinal_eq hK

theorem th22 (K M N : TarskiSet.{u}) : cardMul (cardMul K M) N = cardMul K (cardMul M N) := by
  unfold cardMul
  rw [← card_eq_of_equipotent (th7 (ZFMISC_1.product K M) N).1,
      ← card_eq_of_equipotent (th7 K (ZFMISC_1.product M N)).2.1]
  exact card_eq_of_equipotent (th5 K M N).1

theorem th23 {K : TarskiSet.{u}} (hK : isCardinal K) : cardMul CARD_1.num2 K = cardAdd K K := by
  unfold cardMul
  rw [CARD_1.th50, ZFMISC_1.th109.1, ← card_cardinal_eq hK, th17 zero_ne_one, card_cardinal_eq hK]
  exact card_eq_of_equipotent
    (CARD_1.th31 (lm4_left zero_ne_one) (lm4 zero_ne_one)
      (th4 (TARSKI.singleton CARD_1.num0) K).1
      (th4 (TARSKI.singleton CARD_1.num1) K).1)

theorem th24 {K M N : TarskiSet.{u}} (_hK : isCardinal K) (hM : isCardinal M) (hN : isCardinal N) :
    cardMul K (cardAdd M N) = cardAdd (cardMul K M) (cardMul K N) := by
  unfold cardMul
  have hdisj1 : XBOOLE_0.misses
      (ZFMISC_1.product K (ZFMISC_1.product M (TARSKI.singleton ∅)))
      (ZFMISC_1.product K (ZFMISC_1.product N (TARSKI.singleton CARD_1.num1))) :=
    misses_of fun z h1 h2 => by
      obtain ⟨_, p1, _, hp1, heq1⟩ := (ZFMISC_1.def2 _ _ _).mp h1
      obtain ⟨_, p2, _, hp2, heq2⟩ := (ZFMISC_1.def2 _ _ _).mp h2
      have hp : p1 = p2 := (XTUPLE_0.th1 (heq1.symm.trans heq2)).2
      subst hp
      obtain ⟨_, u1, _, hu1, hq1⟩ := (ZFMISC_1.def2 _ _ _).mp hp1
      obtain ⟨_, u2, _, hu2, hq2⟩ := (ZFMISC_1.def2 _ _ _).mp hp2
      have hu : u1 = u2 := (XTUPLE_0.th1 (hq1.symm.trans hq2)).2
      rw [(TARSKI.def1 _ _).mp hu1, (TARSKI.def1 _ _).mp hu2] at hu
      exact zero_ne_one hu
  have hMN := (th10 hM hN zero_ne_one).1
  have ha := (th8 (equipotent_refl K) hMN).1
  rw [ZFMISC_1.th97.2] at ha
  have h1 : TARSKI.are_equipotent
      (ZFMISC_1.product K (ZFMISC_1.product M (TARSKI.singleton ∅)))
      (ZFMISC_1.product (ZFMISC_1.product K M) (TARSKI.singleton ∅)) :=
    equipotent_symm (th5 K M (TARSKI.singleton ∅)).1
  have h2 : TARSKI.are_equipotent
      (ZFMISC_1.product K (ZFMISC_1.product N (TARSKI.singleton CARD_1.num1)))
      (ZFMISC_1.product (ZFMISC_1.product K N) (TARSKI.singleton CARD_1.num1)) :=
    equipotent_symm (th5 K N (TARSKI.singleton CARD_1.num1)).1
  have h3 := CARD_1.th31 hdisj1 (lm4 zero_ne_one) h1 h2
  rw [card_eq_of_equipotent (equipotent_trans ha h3), ← th17 zero_ne_one]

theorem th25 (K : TarskiSet.{u}) : cardExp K ∅ = CARD_1.num1 := by
  unfold cardExp; rw [FUNCT_5.th57, CARD_1.th30]

theorem th26 {K : TarskiSet.{u}} (hK : K ≠ ∅) : cardExp ∅ K = ∅ := by
  unfold cardExp
  have hemp : FUNCT_2.Funcs K (∅ : TarskiSet.{u}) = ∅ :=
    XBOOLE_0.empty_eq fun ⟨z, hz⟩ => by
      obtain ⟨f, hf, _, hdom, hrng⟩ := (FUNCT_2.def2 K ∅ z).mp hz
      obtain ⟨x, hx⟩ := XBOOLE_0.th7 hK
      have hxd : x ∈ RELAT_1.dom f := hdom.symm ▸ hx
      have hfx : FUNCT_1.apply f x ∈ RELAT_1.rng f := (FUNCT_1.def3 hf.2).mpr ⟨x, hxd, rfl⟩
      exact XBOOLE_0.emptySet_isEmpty ⟨_, hrng _ hfx⟩
  rw [hemp]; exact CARD_1.th27

theorem th27 {K : TarskiSet.{u}} (hK : isCardinal K) :
    cardExp K CARD_1.num1 = K ∧ cardExp CARD_1.num1 K = CARD_1.num1 := by
  constructor
  · unfold cardExp
    rw [CARD_1.th49, ← (FUNCT_5.th58 K CARD_1.num0).2]
    exact card_cardinal_eq hK
  · unfold cardExp
    have h : FUNCT_2.Funcs K CARD_1.num1 = TARSKI.singleton (FUNCOP_1.mapsTo K CARD_1.num0) := by
      rw [CARD_1.th49]; exact FUNCT_5.th59 K CARD_1.num0
    rw [h, CARD_1.th30]

theorem th28 {K M N : TarskiSet.{u}} (_hK : isCardinal K) (hM : isCardinal M) (hN : isCardinal N) :
    cardExp K (cardAdd M N) = cardMul (cardExp K M) (cardExp K N) := by
  unfold cardExp cardMul
  have h1 := (th10 hM hN zero_ne_one).1
  have h2 := (FUNCT_5.th60 h1 (equipotent_refl K)).1
  have h3 := (FUNCT_5.th62 (X := K) (lm4 (X := M) (Y := N) zero_ne_one)).1
  have h4 := (th8
    (FUNCT_5.th60 (equipotent_symm (th6 M ∅).1) (equipotent_refl K)).1
    (FUNCT_5.th60 (equipotent_symm (th6 N CARD_1.num1).1) (equipotent_refl K)).1).1
  rw [card_eq_of_equipotent (equipotent_trans h2 (equipotent_trans h3 h4)),
      (th7 _ _).2.2.2]

theorem th29 (K M N : TarskiSet.{u}) :
    cardExp (cardMul K M) N = cardMul (cardExp K N) (cardExp M N) := by
  unfold cardExp cardMul
  have h1 := (FUNCT_5.th60 (equipotent_refl N) (equipotent_symm (CARD_1.def2 (ZFMISC_1.product K M)))).1
  have h2 := (FUNCT_5.th64 K M N).1
  rw [card_eq_of_equipotent (equipotent_trans h1 h2), (th7 _ _).2.2.2]

theorem th30 (K M N : TarskiSet.{u}) :
    cardExp K (cardMul M N) = cardExp (cardExp K M) N := by
  unfold cardExp cardMul
  have h1 := (FUNCT_5.th60 (equipotent_symm (CARD_1.def2 (ZFMISC_1.product M N))) (equipotent_refl K)).1
  have h2 := (FUNCT_5.th60 (th4 M N).1 (equipotent_refl K)).1
  have h3 := (FUNCT_5.th63 N M K).1
  have h4 := (FUNCT_5.th60 (equipotent_refl N) (CARD_1.def2 (FUNCT_2.Funcs M K))).1
  rw [card_eq_of_equipotent (equipotent_trans h1 (equipotent_trans h2 (equipotent_trans h3 h4)))]

theorem th31 (X : TarskiSet.{u}) :
    cardExp CARD_1.num2 (card X) = card (ZFMISC_1.bool X) := by
  unfold cardExp
  rw [CARD_1.th50,
      card_eq_of_equipotent (FUNCT_5.th60 (equipotent_symm (CARD_1.def2 X)) (equipotent_refl _)).1,
      (FUNCT_5.th65 (show (CARD_1.num0 : TarskiSet.{u}) ≠ CARD_1.num1 from zero_ne_one)).2]

theorem th32 (K : TarskiSet.{u}) : cardExp K CARD_1.num2 = cardMul K K := by
  unfold cardExp cardMul
  rw [CARD_1.th50, (FUNCT_5.th66 (show (CARD_1.num0 : TarskiSet.{u}) ≠ CARD_1.num1 from zero_ne_one)).2]

theorem th33 {K M : TarskiSet.{u}} (hK : isCardinal K) (hM : isCardinal M) :
    cardExp (cardAdd K M) CARD_1.num2 =
      cardAdd (cardAdd (cardMul K K) (cardMul (cardMul CARD_1.num2 K) M)) (cardMul M M) := by
  rw [th32, th24 (cardAdd_isCardinal K M) hK hM,
      cardMul_comm (cardAdd K M) K, cardMul_comm (cardAdd K M) M,
      th24 hK hK hM, th24 hM hK hM, cardMul_comm M K,
      th19 (cardMul_isCardinal K K) (cardMul_isCardinal K M) (cardAdd_isCardinal (cardMul K M) (cardMul M M)),
      ← th19 (cardMul_isCardinal K M) (cardMul_isCardinal K M) (cardMul_isCardinal M M),
      ← th23 (cardMul_isCardinal K M), ← th22,
      ← th19 (cardMul_isCardinal K K) (cardMul_isCardinal (cardMul CARD_1.num2 K) M) (cardMul_isCardinal M M)]

theorem th34 (X Y : TarskiSet.{u}) : card (X ∪ Y) ⊆ cardAdd (card X) (card Y) := by
  rw [th17 zero_ne_one]
  refine card_sub_of_inj (fun z => if z ∈ X then TARSKI.pair z ∅ else TARSKI.pair z CARD_1.num1) ?_ ?_
  · intro z hz; rw [XBOOLE_0.def3]
    by_cases hzX : z ∈ X
    · left; simp only [hzX, ite_true]; exact (ZFMISC_1.th87).mpr ⟨hzX, (TARSKI.def1 _ _).mpr rfl⟩
    · right; simp only [hzX, ite_false]
      have hzY : z ∈ Y := ((XBOOLE_0.def3 _ _ _).mp hz).resolve_left hzX
      exact (ZFMISC_1.th87).mpr ⟨hzY, (TARSKI.def1 _ _).mpr rfl⟩
  · intro z1 z2 _ _ heq
    by_cases h1 : z1 ∈ X <;> by_cases h2 : z2 ∈ X
    · simp only [h1, h2, ite_true] at heq; exact (XTUPLE_0.th1 heq).1
    · simp only [h1, h2, ite_true, ite_false] at heq; exact (zero_ne_one (XTUPLE_0.th1 heq).2).elim
    · simp only [h1, h2, ite_true, ite_false] at heq; exact (zero_ne_one (XTUPLE_0.th1 heq).2.symm).elim
    · simp only [h1, h2, ite_false] at heq; exact (XTUPLE_0.th1 heq).1

theorem th35 {X Y : TarskiSet.{u}} (h : XBOOLE_0.misses X Y) :
    card (X ∪ Y) = cardAdd (card X) (card Y) := by
  rw [th17 zero_ne_one]
  exact card_eq_of_equipotent (CARD_1.th31 h (lm4 zero_ne_one) (th6 X ∅).1 (th6 Y CARD_1.num1).1)


-- ============================================================
-- Part 2: Finite cardinal arithmetic, finite sets, and th36–th66
-- ============================================================

private theorem nat_mem_omega {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n ∈ ORDINAL1.omega := (ORDINAL1.def12 n).mp hn

private theorem succ_isNatural {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ORDINAL1.isNatural (ORDINAL1.succ n) := by
  rw [NAT_1.th38 hn]; exact NAT_1.add_isNatural hn ARYTM_3.lm2

private theorem nat_isOrdinal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    isOrdinal n := ORDINAL1.th13 ORDINAL1.def11.1 (nat_mem_omega hn)

private theorem nat_isCardinal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    isCardinal n := CARD_1.th37 (nat_mem_omega hn)

private theorem nat_card_eq {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    card n = n := card_cardinal_eq (nat_isCardinal hn)

private theorem finite_card_isNatural {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X) :
    ORDINAL1.isNatural (card X) := by
  obtain ⟨n, hn, heq⟩ := CARD_1.th43 hX
  rw [card_eq_of_equipotent heq, nat_card_eq hn]
  exact hn

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XREAL_0.isReal n := NUMBERS.NAT_sub_REAL n (nat_mem_omega hn)

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XCMPLX_0.isComplex n := XREAL_0.real_isComplex (nat_isReal hn)

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XXREAL_0.isExtReal n := XREAL_0.real_isExtReal (nat_isReal hn)

private theorem one_isNatural : ORDINAL1.isNatural FUNCT_3.one := ARYTM_3.lm2

private theorem num_isNatural_0 : ORDINAL1.isNatural CARD_1.num0 := ORDINAL1.empty_isNatural
private theorem num_isNatural_1 : ORDINAL1.isNatural CARD_1.num1 := one_eq_num1 ▸ one_isNatural
private theorem num_isNatural_2 : ORDINAL1.isNatural CARD_1.num2 := succ_isNatural num_isNatural_1
private theorem num_isNatural_3 : ORDINAL1.isNatural CARD_1.num3 := succ_isNatural num_isNatural_2
private theorem num_isNatural_4 : ORDINAL1.isNatural CARD_1.num4 := succ_isNatural num_isNatural_3
private theorem num_isNatural_5 : ORDINAL1.isNatural CARD_1.num5 := succ_isNatural num_isNatural_4
private theorem num_isNatural_6 : ORDINAL1.isNatural CARD_1.num6 := succ_isNatural num_isNatural_5
private theorem num_isNatural_7 : ORDINAL1.isNatural CARD_1.num7 := succ_isNatural num_isNatural_6
private theorem num_isNatural_8 : ORDINAL1.isNatural CARD_1.num8 := succ_isNatural num_isNatural_7

private theorem add_zero_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ ∅ = a := by
  rw [XCMPLX_0.add_real ha (nat_isReal ORDINAL1.empty_isNatural), ARYTM_0.th11 ha (nat_isReal ORDINAL1.empty_isNatural) rfl]

private theorem zero_add_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex (nat_isReal ORDINAL1.empty_isNatural)) (XREAL_0.real_isComplex ha), add_zero_real ha]

private theorem mul_one_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ FUNCT_3.one = a := by
  rw [XCMPLX_0.mul_real ha (nat_isReal one_isNatural), ARYTM_0.th19 ha (nat_isReal one_isNatural) rfl]

private theorem one_mul_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_comm (XREAL_0.real_isComplex (nat_isReal one_isNatural)) (XREAL_0.real_isComplex ha), mul_one_real ha]

private theorem mul_zero_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ ∅ = ∅ := by
  rw [XCMPLX_0.mul_real ha (nat_isReal ORDINAL1.empty_isNatural), ARYTM_0.th12 ha (nat_isReal ORDINAL1.empty_isNatural) rfl]

private theorem zero_mul_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) *ᶜ a = ∅ := by
  rw [XCMPLX_0.mul_comm (XREAL_0.real_isComplex (nat_isReal ORDINAL1.empty_isNatural)) (XREAL_0.real_isComplex ha), mul_zero_real ha]

private theorem card_eq_zero_iff (X : TarskiSet.{u}) : card X = ∅ ↔ X = ∅ := by
  constructor
  · intro h
    exact XBOOLE_0.empty_eq fun ⟨x, hx⟩ => by
      have heq : TARSKI.are_equipotent X ∅ := h ▸ CARD_1.def2 X
      exact (th1 hx heq).1 rfl
  · rintro rfl; exact CARD_1.th27

private theorem union_upair_eq (A B : TarskiSet.{u}) :
    TARSKI.union (TARSKI.upair A B) = A ∪ B :=
  XBOOLE_0.def10.mpr
    ⟨fun z hz => by
      obtain ⟨Y, hY, hYp⟩ := (TARSKI.def4 _ _).mp hz
      rw [XBOOLE_0.def3]
      rcases (TARSKI.def2 _ _ _).mp hYp with rfl | rfl
      · exact Or.inl hY
      · exact Or.inr hY,
     fun z hz => by
      rw [TARSKI.def4]
      rcases (XBOOLE_0.def3 _ _ _).mp hz with h | h
      · exact ⟨A, h, (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩
      · exact ⟨B, h, (TARSKI.def2 _ _ _).mpr (Or.inr rfl)⟩⟩

/-- `CARD_2:36` (`Th36`): `n + m = n +^ m`. -/
theorem th36 {n m : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) :
    n +ᶜ m = n +^ m := by
  refine NAT_1.sch_Ind (fun k => n +ᶜ k = n +^ k) ?_ ?_ m (nat_mem_omega hm)
  · rw [add_zero_real (nat_isReal hn), ORDINAL2.th27 (nat_isOrdinal hn)]
  · intro k hk ih
    rw [XCMPLX_1.th1 (nat_isComplex hn) (nat_isComplex hk) (nat_isComplex one_isNatural),
        ← NAT_1.th38 (NAT_1.add_isNatural hn hk), ih,
        ← ORDINAL2.th28 (nat_isOrdinal hn) (nat_isOrdinal hk),
        NAT_1.th38 hk]

/-- `CARD_2:37` (`Th37`): `n * m = n *^ m`. -/
theorem th37 {n m : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) :
    n *ᶜ m = n *^ m := by
  refine NAT_1.sch_Ind (fun k => k *ᶜ m = k *^ m) ?_ ?_ n (nat_mem_omega hn)
  · rw [zero_mul_real (nat_isReal hm), ORDINAL2.th35 (nat_isOrdinal hm)]
  · intro k hk ih
    have hmul : (k +ᶜ FUNCT_3.one) *ᶜ m = k *ᶜ m +ᶜ m := by
      rw [XCMPLX_0.mul_comm (nat_isComplex (NAT_1.add_isNatural hk one_isNatural)) (nat_isComplex hm),
          XCMPLX_1.th8 (nat_isComplex hm) (nat_isComplex hk) (nat_isComplex one_isNatural),
          XCMPLX_0.mul_comm (nat_isComplex hm) (nat_isComplex hk),
          mul_one_real (nat_isReal hm)]
    rw [hmul, th36 (NAT_1.mul_isNatural hk hm) hm, ih]
    have h1O : isOrdinal FUNCT_3.one := nat_isOrdinal one_isNatural
    have hdist : (k +^ FUNCT_3.one) *^ m = (k *^ m) +^ m := by
      rw [ORDINAL3.th46 (nat_isOrdinal hk) h1O (nat_isOrdinal hm), (ORDINAL2.th39 (nat_isOrdinal hm)).1]
    rw [← hdist, ORDINAL2.th31 (nat_isOrdinal hk), NAT_1.th38 hk]

/-- `CARD_2:38` (`Th38`): `card (n + m) = card n +` card m`. -/
theorem th38 {n m : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) :
    card (n +ᶜ m) = cardAdd (card n) (card m) := by
  rw [th36 hn hm, th13 (nat_isOrdinal hn) (nat_isOrdinal hm)]

/-- `CARD_2:39` (`Th39`): `card (n * m) = card n *` card m`. -/
theorem th39 {n m : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) :
    card (n *ᶜ m) = cardMul (card n) (card m) := by
  rw [th37 hn hm, th14 (nat_isOrdinal hn) (nat_isOrdinal hm)]

/-- `CARD_2:40` (`Th40`): `X misses Y → card (X ∪ Y) = card X + card Y` for finite sets. -/
theorem th40 {X Y : TarskiSet.{u}} (hX : FINSET_1.isFinite X) (hY : FINSET_1.isFinite Y)
    (hmiss : XBOOLE_0.misses X Y) :
    card (X ∪ Y) = card X +ᶜ card Y := by
  have hnX := finite_card_isNatural hX
  have hnY := finite_card_isNatural hY
  rw [th35 hmiss, ← nat_card_eq hnX, ← nat_card_eq hnY,
      ← th38 hnX hnY, nat_card_eq (NAT_1.add_isNatural hnX hnY),
      nat_card_eq hnX, nat_card_eq hnY]

/-- `CARD_2:41` (`Th41`): `x ∉ X → card (X ∪ {x}) = card X + 1` for finite `X`. -/
theorem th41 {X x : TarskiSet.{u}} (hX : FINSET_1.isFinite X) (hx : x ∉ X) :
    card (X ∪ TARSKI.singleton x) = card X +ᶜ FUNCT_3.one := by
  have hmiss : XBOOLE_0.misses X (TARSKI.singleton x) :=
    misses_of fun z hzX hzs => hx ((TARSKI.def1 _ _).mp hzs ▸ hzX)
  rw [th40 hX (FINSET_1.singleton_isFinite x) hmiss, CARD_1.th30, ← one_eq_num1]

/-- `CARD_2:42` (`Th42`): `card X = 1 ↔ ∃ x, X = {x}`. -/
theorem th42 (X : TarskiSet.{u}) :
    card X = CARD_1.num1 ↔ ∃ x, X = TARSKI.singleton x := by
  constructor
  · intro h
    have hX : X ≠ ∅ := fun hemp => by
      subst hemp; rw [CARD_1.th27] at h; exact zero_ne_one h
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hX
    have hfin : FINSET_1.isFinite X := by
      have heq : TARSKI.are_equipotent CARD_1.num1 X := by
        rw [← h]; exact equipotent_symm (CARD_1.def2 X)
      exact CARD_1.th38 heq (CARD_1.th39 num_isNatural_1).1
    have hdiff_fin : FINSET_1.isFinite (X \ TARSKI.singleton x) := FINSET_1.th4 hfin
    have hnot : x ∉ X \ TARSKI.singleton x := fun hm =>
      ((XBOOLE_0.def5 _ _ _).mp hm).2 ((TARSKI.def1 _ _).mpr rfl)
    have hun : (X \ TARSKI.singleton x) ∪ TARSKI.singleton x = X :=
      XBOOLE_0.def10.mpr
        ⟨fun z hz => by
          rcases (XBOOLE_0.def3 _ _ _).mp hz with h1 | h2
          · exact ((XBOOLE_0.def5 _ _ _).mp h1).1
          · exact (TARSKI.def1 _ _).mp h2 ▸ hx,
         fun z hz => by
          rw [XBOOLE_0.def3]
          by_cases hzx : z = x
          · exact Or.inr ((TARSKI.def1 _ _).mpr hzx)
          · exact Or.inl ((XBOOLE_0.def5 _ _ _).mpr ⟨hz, fun hs => hzx ((TARSKI.def1 _ _).mp hs)⟩)⟩
    have hc := th41 hdiff_fin hnot
    rw [hun, h] at hc
    have hc0 : card (X \ TARSKI.singleton x) = ∅ := by
      have hnc := finite_card_isNatural hdiff_fin
      exact XCMPLX_1.th2 (nat_isComplex hnc) (nat_isComplex ORDINAL1.empty_isNatural)
        (nat_isComplex one_isNatural)
        (by rw [zero_add_real (nat_isReal one_isNatural)]; exact hc.symm.trans one_eq_num1.symm)
    have hdemp : X \ TARSKI.singleton x = ∅ := (card_eq_zero_iff _).mp hc0
    refine ⟨x, ?_⟩
    rw [← hun, hdemp, XBOOLE_1.th12 XBOOLE_1.th2]
  · rintro ⟨x, rfl⟩
    exact CARD_1.th30 x

/-- `CARD_2:43` (`Th43`): `card (X ∪ Y) ≤ card X + card Y` for finite sets. -/
theorem th43 {X Y : TarskiSet.{u}} (hX : FINSET_1.isFinite X) (hY : FINSET_1.isFinite Y) :
    card (X ∪ Y) ≤ᵉ card X +ᶜ card Y := by
  have hnXY := finite_card_isNatural (FINSET_1.th2 hX hY)
  have hnX := finite_card_isNatural hX
  have hnY := finite_card_isNatural hY
  have hsum := NAT_1.add_isNatural hnX hnY
  rw [NAT_1.th39 hnXY hsum, ← nat_card_eq hsum, th38 hnX hnY, nat_card_eq hnX, nat_card_eq hnY]
  exact th34 X Y

/-- `CARD_2:44` (`Th44`): `Y ⊆ X → card (X \ Y) = card X - card Y` for finite sets. -/
theorem th44 {X Y : TarskiSet.{u}} (hX : FINSET_1.isFinite X) (hY : FINSET_1.isFinite Y)
    (hsub : Y ⊆ X) :
    card (X \ Y) = card X -ᶜ card Y := by
  have hmiss : XBOOLE_0.misses (X \ Y) Y :=
    misses_of fun z h1 h2 => ((XBOOLE_0.def5 _ _ _).mp h1).2 h2
  have hun : (X \ Y) ∪ Y = X := by rw [XBOOLE_0.union_comm]; exact (XBOOLE_1.th45 hsub).symm
  have hc := th40 (FINSET_1.th4 hX) hY hmiss
  rw [hun] at hc
  have h1 := nat_isComplex (finite_card_isNatural (FINSET_1.th4 (B := Y) hX))
  have h2 := nat_isComplex (finite_card_isNatural hY)
  rw [hc, ← XCMPLX_1.th26 h1 h2]

/-- `CARD_2:45`: `card (X ∪ Y) = card X + card Y - card (X ∩ Y)` for finite sets. -/
theorem th45 {X Y : TarskiSet.{u}} (hX : FINSET_1.isFinite X) (hY : FINSET_1.isFinite Y) :
    card (X ∪ Y) = (card X +ᶜ card Y) -ᶜ card (X ∩ Y) := by
  have hmiss : XBOOLE_0.misses X (Y \ X) :=
    misses_of fun z h1 h2 => ((XBOOLE_0.def5 _ _ _).mp h2).2 h1
  have h1 : card (X ∪ Y) = card X +ᶜ card (Y \ X) := by
    rw [← XBOOLE_1.th39, th40 hX (FINSET_1.th4 hY) hmiss]
  have h2 : Y \ X = Y \ (X ∩ Y) := by rw [XBOOLE_0.inter_comm]; exact (XBOOLE_1.th47 (X := Y) (Y := X)).symm
  have h3 : card (Y \ X) = card Y -ᶜ card (X ∩ Y) := by
    rw [h2]; exact th44 hY (FINSET_1.th3 hX) (fun z hz => ((XBOOLE_0.def4 _ _ _).mp hz).2)
  rw [h1, h3]
  have hcx := nat_isComplex (finite_card_isNatural hX)
  have hcy := nat_isComplex (finite_card_isNatural hY)
  have hci := nat_isComplex (finite_card_isNatural (FINSET_1.th3 (B := Y) hX))
  rw [XCMPLX_0.add_comm hcx hcy, XCMPLX_1.th29 hcy hcx hci,
      XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex hcy hci) hcx]

/-- `CARD_2:46`: `card [:X, Y:] = card X * card Y` for finite sets. -/
theorem th46 {X Y : TarskiSet.{u}} (hX : FINSET_1.isFinite X) (hY : FINSET_1.isFinite Y) :
    card (ZFMISC_1.product X Y) = card X *ᶜ card Y := by
  have hnX := finite_card_isNatural hX
  have hnY := finite_card_isNatural hY
  rw [(th7 X Y).2.2.2, ← def2 (card X) (card Y), ← nat_card_eq hnX, ← nat_card_eq hnY,
      ← th39 hnX hnY, nat_card_eq (NAT_1.mul_isNatural hnX hnY),
      nat_card_eq hnX, nat_card_eq hnY]

/-- `CARD_2:47`: `card (rng f) ≤ card (dom f)` for a finite function. -/
theorem th47 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfin : FINSET_1.isFinite f) :
    card (RELAT_1.rng f) ≤ᵉ card (RELAT_1.dom f) := by
  have hdom : FINSET_1.isFinite (RELAT_1.dom f) := by
    have heq : TARSKI.are_equipotent f (RELAT_1.dom f) :=
      equipotent_of_bij (fun p => XTUPLE_0.fst p) (fun x => TARSKI.pair x (FUNCT_1.apply f x))
        (fun p hp => by
          obtain ⟨x, y, rfl⟩ := hf.1 p hp
          rw [XTUPLE_0.fst_pair]; exact (RELAT_1.dom_iff f x).mpr ⟨y, hp⟩)
        (fun x hx => FUNCT_1.def2.1 hx)
        (fun p hp => by
          obtain ⟨x, y, rfl⟩ := hf.1 p hp
          rw [XTUPLE_0.fst_pair]
          have hxd : x ∈ RELAT_1.dom f := (RELAT_1.dom_iff f x).mpr ⟨y, hp⟩
          rw [hf.2 x _ y (FUNCT_1.def2.1 hxd) hp])
        (fun x _ => XTUPLE_0.fst_pair x _)
    exact CARD_1.th38 heq hfin
  have hrng : FINSET_1.isFinite (RELAT_1.rng f) := by
    rw [← RELAT_1.th113]; exact FINSET_1.th5 hf hdom
  rw [NAT_1.th39 (finite_card_isNatural hrng) (finite_card_isNatural hdom)]
  exact (CARD_1.th12 (RELAT_1.rng f) (RELAT_1.dom f)).mpr ⟨f, hf, rfl, fun _ h => h⟩

/-- `CARD_2:48`: `X ⊂ Y → card X < card Y ∧ card X ∈ card Y` for finite sets. -/
theorem th48 {X Y : TarskiSet.{u}} (hX : FINSET_1.isFinite X) (hY : FINSET_1.isFinite Y)
    (hprop : XBOOLE_0.ssubset X Y) :
    card X <ᵉ card Y ∧ card X ∈ card Y := by
  have hnX := finite_card_isNatural hX
  have hnY := finite_card_isNatural hY
  have hsub : card X ⊆ card Y := CARD_1.th11 hprop.1
  have hne : card X ≠ card Y := fun heq => by
    have hdiff : Y \ X ≠ ∅ := fun hemp =>
      hprop.2 (XBOOLE_0.def10.mpr ⟨hprop.1, (XBOOLE_1.th37).mp hemp⟩)
    have hc := th44 hY hX hprop.1
    rw [heq, XCMPLX_1.th14 (nat_isComplex hnY)] at hc
    exact hdiff ((card_eq_zero_iff _).mp hc)
  have hmem : card X ∈ card Y := by
    rcases ORDINAL1.th14 (nat_isOrdinal hnX) (nat_isOrdinal hnY) with h | h | h
    · exact h
    · exact (hne h).elim
    · exact (ORDINAL1.th5 (hsub _ h) (fun _ hx => hx)).elim
  have hlt : card X <ᵉ card Y := by
    rw [← NAT_1.th41 hnX hnY, nat_card_eq hnX, nat_card_eq hnY]; exact hmem
  exact ⟨hlt, hmem⟩

/-- `CARD_2:49`: `(card X ⊆ card Y ∨ card X ∈ card Y) ∧ Y is finite → X is finite`. -/
theorem th49 {X Y : TarskiSet.{u}}
    (h : card X ⊆ card Y ∨ card X ∈ card Y) (hY : FINSET_1.isFinite Y) :
    FINSET_1.isFinite X := by
  have hsub : card X ⊆ card Y := h.elim id fun hm =>
    (cardinal_isOrdinal (card_isCardinal Y)).1 _ hm
  have hfinY : FINSET_1.isFinite (card Y) :=
    CARD_1.th38 (CARD_1.def2 Y) hY
  exact CARD_1.th38 (equipotent_symm (CARD_1.def2 X)) (FINSET_1.th1 hsub hfinY)

private theorem card_insert_le {A x n : TarskiSet.{u}}
    (hA : FINSET_1.isFinite A) (hn : ORDINAL1.isNatural n) (h : card A ≤ᵉ n) :
    card (A ∪ TARSKI.singleton x) ≤ᵉ n +ᶜ FUNCT_3.one := by
  have h1 : card (A ∪ TARSKI.singleton x) ≤ᵉ card A +ᶜ card (TARSKI.singleton x) :=
    th43 hA (FINSET_1.singleton_isFinite x)
  rw [CARD_1.th30, ← one_eq_num1] at h1
  have h2 : card A +ᶜ FUNCT_3.one ≤ᵉ n +ᶜ FUNCT_3.one :=
    (XREAL_1.th6 (nat_isReal (finite_card_isNatural hA)) (nat_isReal hn) (nat_isReal one_isNatural)).mp h
  exact XXREAL_0.th2 (nat_isExtReal (finite_card_isNatural (FINSET_1.th2 hA (FINSET_1.singleton_isFinite x))))
    (nat_isExtReal (NAT_1.add_isNatural (finite_card_isNatural hA) one_isNatural))
    (nat_isExtReal (NAT_1.add_isNatural hn one_isNatural)) h1 h2

/-- `CARD_2:50` (`Th50`): `card {x1, x2} ≤ 2`. -/
theorem th50 (x1 x2 : TarskiSet.{u}) : card (TARSKI.upair x1 x2) ≤ᵉ CARD_1.num2 := by
  have h : TARSKI.upair x1 x2 = TARSKI.singleton x1 ∪ TARSKI.singleton x2 := ENUMSET1.th1
  have h2 : CARD_1.num2 = CARD_1.num1 +ᶜ FUNCT_3.one := by
    rw [← NAT_1.th38 num_isNatural_1]; rfl
  rw [h, h2]
  exact card_insert_le (FINSET_1.singleton_isFinite x1) num_isNatural_1
    (by rw [CARD_1.th30]; exact XXREAL_0.le_refl (nat_isExtReal num_isNatural_1))

/-- `CARD_2:51` (`Th51`): `card {x1, x2, x3} ≤ 3`. -/
theorem th51 (x1 x2 x3 : TarskiSet.{u}) :
    card (ENUMSET1.enumset3 x1 x2 x3) ≤ᵉ CARD_1.num3 := by
  have h3 : CARD_1.num3 = CARD_1.num2 +ᶜ FUNCT_3.one := by
    rw [← NAT_1.th38 num_isNatural_2]; rfl
  rw [ENUMSET1.enumset3, union_upair_eq, h3]
  exact card_insert_le (FINSET_1.upair_isFinite x1 x2) num_isNatural_2 (th50 x1 x2)

/-- `CARD_2:52` (`Th52`): `card {x1, x2, x3, x4} ≤ 4`. -/
theorem th52 (x1 x2 x3 x4 : TarskiSet.{u}) :
    card (ENUMSET1.enumset4 x1 x2 x3 x4) ≤ᵉ CARD_1.num4 := by
  have h4 : CARD_1.num4 = CARD_1.num3 +ᶜ FUNCT_3.one := by
    rw [← NAT_1.th38 num_isNatural_3]; rfl
  have hf3 : FINSET_1.isFinite (ENUMSET1.enumset3 x1 x2 x3) := by
    rw [ENUMSET1.enumset3, union_upair_eq]
    exact FINSET_1.th2 (FINSET_1.upair_isFinite x1 x2) (FINSET_1.singleton_isFinite x3)
  rw [ENUMSET1.enumset4, union_upair_eq, h4]
  exact card_insert_le hf3 num_isNatural_3 (th51 x1 x2 x3)

/-- `CARD_2:53` (`Th53`): `card {x1, x2, x3, x4, x5} ≤ 5`. -/
theorem th53 (x1 x2 x3 x4 x5 : TarskiSet.{u}) :
    card (ENUMSET1.enumset5 x1 x2 x3 x4 x5) ≤ᵉ CARD_1.num5 := by
  have h5 : CARD_1.num5 = CARD_1.num4 +ᶜ FUNCT_3.one := by
    rw [← NAT_1.th38 num_isNatural_4]; rfl
  have hf4 : FINSET_1.isFinite (ENUMSET1.enumset4 x1 x2 x3 x4) := by
    rw [ENUMSET1.enumset4, union_upair_eq, ENUMSET1.enumset3, union_upair_eq]
    exact FINSET_1.th2 (FINSET_1.th2 (FINSET_1.upair_isFinite x1 x2) (FINSET_1.singleton_isFinite x3))
      (FINSET_1.singleton_isFinite x4)
  rw [ENUMSET1.enumset5, union_upair_eq, h5]
  exact card_insert_le hf4 num_isNatural_4 (th52 x1 x2 x3 x4)

/-- `CARD_2:54` (`Th54`): `card {x1, x2, x3, x4, x5, x6} ≤ 6`. -/
theorem th54 (x1 x2 x3 x4 x5 x6 : TarskiSet.{u}) :
    card (ENUMSET1.enumset6 x1 x2 x3 x4 x5 x6) ≤ᵉ CARD_1.num6 := by
  have h6 : CARD_1.num6 = CARD_1.num5 +ᶜ FUNCT_3.one := by
    rw [← NAT_1.th38 num_isNatural_5]; rfl
  have hf5 : FINSET_1.isFinite (ENUMSET1.enumset5 x1 x2 x3 x4 x5) := by
    rw [ENUMSET1.enumset5, union_upair_eq, ENUMSET1.enumset4, union_upair_eq, ENUMSET1.enumset3, union_upair_eq]
    exact FINSET_1.th2 (FINSET_1.th2 (FINSET_1.th2 (FINSET_1.upair_isFinite x1 x2) (FINSET_1.singleton_isFinite x3))
      (FINSET_1.singleton_isFinite x4)) (FINSET_1.singleton_isFinite x5)
  rw [ENUMSET1.enumset6, union_upair_eq, h6]
  exact card_insert_le hf5 num_isNatural_5 (th53 x1 x2 x3 x4 x5)

/-- `CARD_2:55` (`Th55`): `card {x1, x2, x3, x4, x5, x6, x7} ≤ 7`. -/
theorem th55 (x1 x2 x3 x4 x5 x6 x7 : TarskiSet.{u}) :
    card (ENUMSET1.enumset7 x1 x2 x3 x4 x5 x6 x7) ≤ᵉ CARD_1.num7 := by
  have h7 : CARD_1.num7 = CARD_1.num6 +ᶜ FUNCT_3.one := by
    rw [← NAT_1.th38 num_isNatural_6]; rfl
  have hf6 : FINSET_1.isFinite (ENUMSET1.enumset6 x1 x2 x3 x4 x5 x6) := by
    rw [ENUMSET1.enumset6, union_upair_eq, ENUMSET1.enumset5, union_upair_eq,
        ENUMSET1.enumset4, union_upair_eq, ENUMSET1.enumset3, union_upair_eq]
    exact FINSET_1.th2 (FINSET_1.th2 (FINSET_1.th2 (FINSET_1.th2 (FINSET_1.upair_isFinite x1 x2)
      (FINSET_1.singleton_isFinite x3)) (FINSET_1.singleton_isFinite x4))
      (FINSET_1.singleton_isFinite x5)) (FINSET_1.singleton_isFinite x6)
  rw [ENUMSET1.enumset7, union_upair_eq, h7]
  exact card_insert_le hf6 num_isNatural_6 (th54 x1 x2 x3 x4 x5 x6)

/-- `CARD_2:56`: `card {x1, x2, x3, x4, x5, x6, x7, x8} ≤ 8`. -/
theorem th56 (x1 x2 x3 x4 x5 x6 x7 x8 : TarskiSet.{u}) :
    card (ENUMSET1.enumset8 x1 x2 x3 x4 x5 x6 x7 x8) ≤ᵉ CARD_1.num8 := by
  have h8 : CARD_1.num8 = CARD_1.num7 +ᶜ FUNCT_3.one := by
    rw [← NAT_1.th38 num_isNatural_7]; rfl
  have hf7 : FINSET_1.isFinite (ENUMSET1.enumset7 x1 x2 x3 x4 x5 x6 x7) := by
    rw [ENUMSET1.enumset7, union_upair_eq, ENUMSET1.enumset6, union_upair_eq,
        ENUMSET1.enumset5, union_upair_eq, ENUMSET1.enumset4, union_upair_eq,
        ENUMSET1.enumset3, union_upair_eq]
    exact FINSET_1.th2 (FINSET_1.th2 (FINSET_1.th2 (FINSET_1.th2 (FINSET_1.th2 (FINSET_1.upair_isFinite x1 x2)
      (FINSET_1.singleton_isFinite x3)) (FINSET_1.singleton_isFinite x4))
      (FINSET_1.singleton_isFinite x5)) (FINSET_1.singleton_isFinite x6))
      (FINSET_1.singleton_isFinite x7)
  rw [ENUMSET1.enumset8, union_upair_eq, h8]
  exact card_insert_le hf7 num_isNatural_7 (th55 x1 x2 x3 x4 x5 x6 x7)

/-- `CARD_2:57` (`Th57`): `x1 ≠ x2 → card {x1, x2} = 2`. -/
theorem th57 {x1 x2 : TarskiSet.{u}} (h12 : x1 ≠ x2) :
    card (TARSKI.upair x1 x2) = CARD_1.num2 := by
  have hnot : x2 ∉ TARSKI.singleton x1 := fun hm => h12 ((TARSKI.def1 _ _).mp hm).symm
  rw [ENUMSET1.th1, th41 (FINSET_1.singleton_isFinite x1) hnot, CARD_1.th30,
      ← NAT_1.th38 num_isNatural_1]; rfl

/-- `CARD_2:58` (`Th58`): `x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 → card {x1, x2, x3} = 3`. -/
theorem th58 {x1 x2 x3 : TarskiSet.{u}} (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3) :
    card (ENUMSET1.enumset3 x1 x2 x3) = CARD_1.num3 := by
  have hnot : x3 ∉ TARSKI.upair x1 x2 := fun hm =>
    ((TARSKI.def2 _ _ _).mp hm).elim (fun h => h13 h.symm) (fun h => h23 h.symm)
  rw [ENUMSET1.enumset3, union_upair_eq,
      th41 (FINSET_1.upair_isFinite x1 x2) hnot, th57 h12,
      ← NAT_1.th38 num_isNatural_2]; rfl

/-- `CARD_2:59` (`Th59`): 4 mutually distinct elements have cardinality `4`. -/
theorem th59 {x1 x2 x3 x4 : TarskiSet.{u}}
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4) :
    card (ENUMSET1.enumset4 x1 x2 x3 x4) = CARD_1.num4 := by
  have hnot : x4 ∉ ENUMSET1.enumset3 x1 x2 x3 := fun hm => by
    rw [ENUMSET1.enumset3, union_upair_eq, XBOOLE_0.def3, TARSKI.def2, TARSKI.def1] at hm
    rcases hm with (h | h) | h
    · exact h14 h.symm
    · exact h24 h.symm
    · exact h34 h.symm
  have hf3 : FINSET_1.isFinite (ENUMSET1.enumset3 x1 x2 x3) := by
    rw [ENUMSET1.enumset3, union_upair_eq]
    exact FINSET_1.th2 (FINSET_1.upair_isFinite x1 x2) (FINSET_1.singleton_isFinite x3)
  rw [ENUMSET1.enumset4, union_upair_eq,
      th41 hf3 hnot, th58 h12 h13 h23, ← NAT_1.th38 num_isNatural_3]; rfl

/-- `CARD_2:60`: `card X = 2 → ∃ x y, x ≠ y ∧ X = {x, y}`. -/
theorem th60 {X : TarskiSet.{u}} (hX : card X = CARD_1.num2) :
    ∃ x y, x ≠ y ∧ X = TARSKI.upair x y := by
  have hfin : FINSET_1.isFinite X :=
    CARD_1.th38 (hX ▸ equipotent_symm (CARD_1.def2 X)) (CARD_1.th39 num_isNatural_2).1
  have hne : X ≠ ∅ := fun hemp => by
    subst hemp; rw [CARD_1.th27] at hX
    have h02 : (∅ : TarskiSet.{u}) ∈ CARD_1.num2 := by
      rw [CARD_1.th50]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
    exact XBOOLE_0.emptySet_empty ⟨∅, hX ▸ h02⟩
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hne
  have hsub : TARSKI.singleton x ⊆ X := fun z hz => (TARSKI.def1 _ _).mp hz ▸ hx
  have hc1 : card (X \ TARSKI.singleton x) = CARD_1.num1 := by
    rw [th44 hfin (FINSET_1.singleton_isFinite x) hsub, hX, CARD_1.th30]
    have h2 : CARD_1.num2 = CARD_1.num1 +ᶜ FUNCT_3.one := by
      rw [← NAT_1.th38 num_isNatural_1]; rfl
    rw [h2, ← one_eq_num1, ← XCMPLX_1.th26 (nat_isComplex one_isNatural) (nat_isComplex one_isNatural)]
  obtain ⟨y, hy⟩ := (th42 _).mp hc1
  have hxy : x ≠ y := fun heq => by
    subst heq
    have : x ∈ X \ TARSKI.singleton x := hy.symm ▸ (TARSKI.def1 _ _).mpr rfl
    exact ((XBOOLE_0.def5 _ _ _).mp this).2 ((TARSKI.def1 _ _).mpr rfl)
  refine ⟨x, y, hxy, ?_⟩
  have hun : X = TARSKI.singleton x ∪ (X \ TARSKI.singleton x) := XBOOLE_1.th45 hsub
  rw [hun, hy, ENUMSET1.th1]

/-- `CARD_2:61`: `card (rng f) ⊆ card (dom f)` for any function `f`. -/
theorem th61 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    card (RELAT_1.rng f) ⊆ card (RELAT_1.dom f) :=
  (CARD_1.th12 (RELAT_1.rng f) (RELAT_1.dom f)).mpr ⟨f, hf, rfl, fun _ h => h⟩

private theorem lm5 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (ih : ∀ Z : TarskiSet.{u}, FINSET_1.isFinite Z → card Z = n → Z ≠ ∅ →
      (∀ X Y, X ∈ Z → Y ∈ Z → X ⊆ Y ∨ Y ⊆ X) → TARSKI.union Z ∈ Z) :
    ∀ Z : TarskiSet.{u}, FINSET_1.isFinite Z → card Z = n +ᶜ FUNCT_3.one → Z ≠ ∅ →
      (∀ X Y, X ∈ Z → Y ∈ Z → X ⊆ Y ∨ Y ⊆ X) → TARSKI.union Z ∈ Z := by
  intro Z hZ hcard hne hchain
  obtain ⟨X0, hX0⟩ := XBOOLE_0.th7 hne
  let Z' := Z \ TARSKI.singleton X0
  have hsub : TARSKI.singleton X0 ⊆ Z := fun u hu => (TARSKI.def1 _ _).mp hu ▸ hX0
  have hZ'fin : FINSET_1.isFinite Z' := FINSET_1.th4 hZ
  have hZ'card : card Z' = n := by
    rw [th44 hZ (FINSET_1.singleton_isFinite X0) hsub, hcard, CARD_1.th30, ← one_eq_num1,
        ← XCMPLX_1.th26 (nat_isComplex hn) (nat_isComplex one_isNatural)]
  by_cases hZ'emp : Z' = ∅
  · have hZeq : Z = TARSKI.singleton X0 := by
      have hun : Z = TARSKI.singleton X0 ∪ Z' := XBOOLE_1.th45 hsub
      rw [hun, hZ'emp, XBOOLE_0.union_comm, XBOOLE_1.th12 XBOOLE_1.th2]
    rw [hZeq, ZFMISC_1.th25]; exact (TARSKI.def1 _ _).mpr rfl
  · have hZ'chain : ∀ X Y, X ∈ Z' → Y ∈ Z' → X ⊆ Y ∨ Y ⊆ X := fun X Y hX hY =>
      hchain X Y ((XBOOLE_0.def5 _ _ _).mp hX).1 ((XBOOLE_0.def5 _ _ _).mp hY).1
    have hU' : TARSKI.union Z' ∈ Z' := ih Z' hZ'fin hZ'card hZ'emp hZ'chain
    have hU'Z : TARSKI.union Z' ∈ Z := ((XBOOLE_0.def5 _ _ _).mp hU').1
    have hUZ : TARSKI.union Z = TARSKI.union Z' ∪ X0 := by
      have hun : Z = TARSKI.singleton X0 ∪ Z' := XBOOLE_1.th45 hsub
      rw [hun, ZFMISC_1.th78, ZFMISC_1.th25, XBOOLE_0.union_comm]
    rw [hUZ]
    rcases hchain (TARSKI.union Z') X0 hU'Z hX0 with hle | hle
    · rw [XBOOLE_1.th12 hle]; exact hX0
    · rw [XBOOLE_0.union_comm, XBOOLE_1.th12 hle]; exact hU'Z

theorem lm6 {Z : TarskiSet.{u}} (hZ : FINSET_1.isFinite Z) (hne : Z ≠ ∅)
    (hchain : ∀ X Y, X ∈ Z → Y ∈ Z → X ⊆ Y ∨ Y ⊆ X) :
    TARSKI.union Z ∈ Z := by
  have hP := NAT_1.sch_Ind
    (fun n => ∀ Z : TarskiSet.{u}, FINSET_1.isFinite Z → card Z = n → Z ≠ ∅ →
      (∀ X Y, X ∈ Z → Y ∈ Z → X ⊆ Y ∨ Y ⊆ X) → TARSKI.union Z ∈ Z)
    (fun Z _ hcard hne _ => (hne ((card_eq_zero_iff _).mp hcard)).elim)
    (fun k hk ih => lm5 hk ih)
  exact hP (card Z) (nat_mem_omega (finite_card_isNatural hZ)) Z hZ rfl hne hchain

/-- `CARD_2:62`: A nonempty finite chain of sets contains its union. -/
theorem th62 {Z : TarskiSet.{u}} (hne : Z ≠ ∅) (hZ : FINSET_1.isFinite Z)
    (hchain : ∀ X Y, X ∈ Z → Y ∈ Z → X ⊆ Y ∨ Y ⊆ X) :
    TARSKI.union Z ∈ Z :=
  lm6 hZ hne hchain

/-- `CARD_2:63`: 5 mutually distinct elements have cardinality `5`. -/
theorem th63 {x1 x2 x3 x4 x5 : TarskiSet.{u}}
    (h : ZFMISC_1.mutually_different5 x1 x2 x3 x4 x5) :
    card (ENUMSET1.enumset5 x1 x2 x3 x4 x5) = CARD_1.num5 := by
  obtain ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := h
  have hnot : x5 ∉ ENUMSET1.enumset4 x1 x2 x3 x4 := fun hm => by
    rw [ENUMSET1.enumset4, union_upair_eq, XBOOLE_0.def3,
        ENUMSET1.enumset3, union_upair_eq, XBOOLE_0.def3,
        TARSKI.def2, TARSKI.def1, TARSKI.def1] at hm
    rcases hm with ((h | h) | h) | h
    · exact h15 h.symm
    · exact h25 h.symm
    · exact h35 h.symm
    · exact h45 h.symm
  have hf4 : FINSET_1.isFinite (ENUMSET1.enumset4 x1 x2 x3 x4) := by
    rw [ENUMSET1.enumset4, union_upair_eq, ENUMSET1.enumset3, union_upair_eq]
    exact FINSET_1.th2 (FINSET_1.th2 (FINSET_1.upair_isFinite x1 x2) (FINSET_1.singleton_isFinite x3))
      (FINSET_1.singleton_isFinite x4)
  rw [ENUMSET1.enumset5, union_upair_eq,
      th41 hf4 hnot, th59 h12 h13 h14 h23 h24 h34, ← NAT_1.th38 num_isNatural_4]; rfl

/-- `CARD_2:64`: `card M1 = 0 ∧ card M2 = 0 → M1 = M2`. -/
theorem th64 {M1 M2 : TarskiSet.{u}} (h1 : card M1 = ∅) (h2 : card M2 = ∅) : M1 = M2 := by
  rw [(card_eq_zero_iff M1).mp h1, (card_eq_zero_iff M2).mp h2]

/-- `CARD_2` registration: `cluster [x, y] -> non natural`. -/
theorem pair_non_natural (x y : TarskiSet.{u}) : ¬ ORDINAL1.isNatural (TARSKI.pair x y) := by
  intro hnat
  have hO : isOrdinal (TARSKI.pair x y) := nat_isOrdinal hnat
  have hsing_mem : TARSKI.singleton x ∈ TARSKI.pair x y := by
    rw [TARSKI.def5]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  have hsingO : isOrdinal (TARSKI.singleton x) := ORDINAL1.th13 hO hsing_mem
  have hsing_ne : TARSKI.singleton x ≠ ∅ := fun h =>
    XBOOLE_0.emptySet_empty ⟨x, h ▸ (TARSKI.def1 x x).mpr rfl⟩
  have h0_mem_sing : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton x := ORDINAL3.th8 hsingO hsing_ne
  have h0_mem_pair : (∅ : TarskiSet.{u}) ∈ TARSKI.pair x y :=
    hO.1 _ hsing_mem _ h0_mem_sing
  rw [TARSKI.def5] at h0_mem_pair
  rcases (TARSKI.def2 _ _ _).mp h0_mem_pair with hup | hs
  · exact XBOOLE_0.emptySet_empty ⟨x, hup ▸ (TARSKI.def2 x y x).mpr (Or.inl rfl)⟩
  · exact hsing_ne hs.symm

/-- `CARD_2:65`: `Sum (M --> N) = M *` N`. -/
theorem th65 (M N : TarskiSet.{u}) :
    CARD_3.Sum (FUNCOP_1.mapsTo M N) = cardMul M N := by
  unfold CARD_3.Sum cardMul
  rw [CARD_3.th25, (lm2 N M).2]

/-- `CARD_2:66`: `Product (N --> M) = exp(M, N)`. -/
theorem th66 (M N : TarskiSet.{u}) :
    CARD_3.Product (FUNCOP_1.mapsTo N M) = cardExp M N := by
  unfold CARD_3.Product cardExp
  rw [CARD_3.th11]


-- ============================================================
-- Part 3: Schemes, transfinite cardinal arithmetic, th67–th101,
--         and cluster registrations
-- ============================================================

/-- `CARD_2:sch FinRegularity`: every nonempty finite set has a `P`-minimal element
for any antisymmetric transitive relation `P`. -/
theorem sch_FinRegularity {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X)
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hne : X ≠ ∅)
    (hanti : ∀ x y, P x y → P y x → x = y)
    (htrans : ∀ x y z, P x y → P y z → P x z) :
    ∃ x, x ∈ X ∧ ∀ y, y ∈ X → y ≠ x → ¬ P y x := by
  have hQ : ∀ n, n ∈ ORDINAL1.omega →
      ∀ Z : TarskiSet.{u}, FINSET_1.isFinite Z → card Z = n → Z ≠ ∅ →
        ∃ x, x ∈ Z ∧ ∀ y, y ∈ Z → y ≠ x → ¬ P y x :=
    NAT_1.sch_Ind _
      (fun Z _ hcard hneZ => (hneZ ((card_eq_zero_iff _).mp hcard)).elim)
      (fun k hk ih Z hZ hcard hneZ => by
        obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hneZ
        let Z' := Z \ TARSKI.singleton x0
        have hsub : TARSKI.singleton x0 ⊆ Z := fun u hu => (TARSKI.def1 _ _).mp hu ▸ hx0
        by_cases hZ'emp : Z' = ∅
        · refine ⟨x0, hx0, fun y hy hne_y => ?_⟩
          have hZeq : Z = TARSKI.singleton x0 := by
            have hun : Z = TARSKI.singleton x0 ∪ Z' := XBOOLE_1.th45 hsub
            rw [hun, hZ'emp, XBOOLE_0.union_comm, XBOOLE_1.th12 XBOOLE_1.th2]
          exact (hne_y ((TARSKI.def1 _ _).mp (hZeq ▸ hy))).elim
        · have hZ'fin : FINSET_1.isFinite Z' := FINSET_1.th4 hZ
          have hZ'card : card Z' = k := by
            rw [th44 hZ (FINSET_1.singleton_isFinite x0) hsub, hcard, CARD_1.th30, ← one_eq_num1,
                ← XCMPLX_1.th26 (nat_isComplex hk) (nat_isComplex one_isNatural)]
          obtain ⟨y0, hy0, hmin⟩ := ih Z' hZ'fin hZ'card hZ'emp
          have hy0Z : y0 ∈ Z := ((XBOOLE_0.def5 _ _ _).mp hy0).1
          by_cases hPxy : P x0 y0
          · refine ⟨x0, hx0, fun z hz hzx hPzx => ?_⟩
            have hz' : z ∈ Z' := (XBOOLE_0.def5 _ _ _).mpr ⟨hz, fun hs => hzx ((TARSKI.def1 _ _).mp hs)⟩
            by_cases hzy : z = y0
            · subst hzy; exact hzx (hanti z x0 hPzx hPxy)
            · exact hmin z hz' hzy (htrans z x0 y0 hPzx hPxy)
          · refine ⟨y0, hy0Z, fun z hz hzy hPzy => ?_⟩
            by_cases hzx : z = x0
            · subst hzx; exact hPxy hPzy
            · have hz' : z ∈ Z' := (XBOOLE_0.def5 _ _ _).mpr ⟨hz, fun hs => hzx ((TARSKI.def1 _ _).mp hs)⟩
              exact hmin z hz' hzy hPzy)
  exact hQ (card X) (nat_mem_omega (finite_card_isNatural hX)) X hX rfl hne

/-- `CARD_2:sch MaxFinSetElem`: every nonempty finite set has a `P`-maximum element
for any total transitive relation `P`. -/
theorem sch_MaxFinSetElem {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X)
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hne : X ≠ ∅)
    (htot : ∀ x y, P x y ∨ P y x)
    (htrans : ∀ x y z, P x y → P y z → P x z) :
    ∃ x, x ∈ X ∧ ∀ y, y ∈ X → P x y := by
  have hQ : ∀ n, n ∈ ORDINAL1.omega →
      ∀ Z : TarskiSet.{u}, FINSET_1.isFinite Z → card Z = n → Z ≠ ∅ →
        ∃ x, x ∈ Z ∧ ∀ y, y ∈ Z → P x y :=
    NAT_1.sch_Ind _
      (fun Z _ hcard hneZ => (hneZ ((card_eq_zero_iff _).mp hcard)).elim)
      (fun k hk ih Z hZ hcard hneZ => by
        obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hneZ
        let Z' := Z \ TARSKI.singleton x0
        have hsub : TARSKI.singleton x0 ⊆ Z := fun u hu => (TARSKI.def1 _ _).mp hu ▸ hx0
        by_cases hZ'emp : Z' = ∅
        · refine ⟨x0, hx0, fun y hy => ?_⟩
          have hZeq : Z = TARSKI.singleton x0 := by
            have hun : Z = TARSKI.singleton x0 ∪ Z' := XBOOLE_1.th45 hsub
            rw [hun, hZ'emp, XBOOLE_0.union_comm, XBOOLE_1.th12 XBOOLE_1.th2]
          have hyx : y = x0 := (TARSKI.def1 _ _).mp (hZeq ▸ hy)
          rw [hyx]; exact (htot x0 x0).elim id id
        · have hZ'fin : FINSET_1.isFinite Z' := FINSET_1.th4 hZ
          have hZ'card : card Z' = k := by
            rw [th44 hZ (FINSET_1.singleton_isFinite x0) hsub, hcard, CARD_1.th30, ← one_eq_num1,
                ← XCMPLX_1.th26 (nat_isComplex hk) (nat_isComplex one_isNatural)]
          obtain ⟨y0, hy0, hmax⟩ := ih Z' hZ'fin hZ'card hZ'emp
          have hy0Z : y0 ∈ Z := ((XBOOLE_0.def5 _ _ _).mp hy0).1
          rcases htot x0 y0 with hP | hP
          · refine ⟨x0, hx0, fun u hu => ?_⟩
            by_cases hux : u = x0
            · subst hux; exact (htot u u).elim id id
            · have hu' : u ∈ Z' := (XBOOLE_0.def5 _ _ _).mpr ⟨hu, fun hs => hux ((TARSKI.def1 _ _).mp hs)⟩
              exact htrans x0 y0 u hP (hmax u hu')
          · refine ⟨y0, hy0Z, fun u hu => ?_⟩
            by_cases hux : u = x0
            · subst hux; exact hP
            · have hu' : u ∈ Z' := (XBOOLE_0.def5 _ _ _).mpr ⟨hu, fun hs => hux ((TARSKI.def1 _ _).mp hs)⟩
              exact hmax u hu')
  exact hQ (card X) (nat_mem_omega (finite_card_isNatural hX)) X hX rfl hne

theorem lm7 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hfin : FINSET_1.isFinite (CLASSES1.Rank n)) :
    FINSET_1.isFinite (CLASSES1.Rank (n +ᶜ FUNCT_3.one)) := by
  rw [← NAT_1.th38 hn, CLASSES1.th30 (nat_isOrdinal hn)]
  exact FINSET_1.bool_isFinite hfin

theorem lm8 : CARD_1.num1 = card CARD_1.num1 := (nat_card_eq num_isNatural_1).symm
theorem lm9 : CARD_1.num2 = card CARD_1.num2 := (nat_card_eq num_isNatural_2).symm

/-- `CARD_2:67`: `Rank n` is finite for every natural number `n`. -/
theorem th67 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSET_1.isFinite (CLASSES1.Rank n) :=
  NAT_1.sch_Ind (fun k => FINSET_1.isFinite (CLASSES1.Rank k))
    (by rw [CLASSES1.th29]; exact (CARD_1.th39 ORDINAL1.empty_isNatural).1)
    (fun _ hk ih => lm7 hk ih)
    n (nat_mem_omega hn)

/-- `CARD_2:68`: `0 ∈ M ↔ 1 ⊆ M` for a cardinal `M`. -/
theorem th68 {M : TarskiSet.{u}} (hM : isCardinal M) :
    CARD_1.num0 ∈ M ↔ CARD_1.num1 ⊆ M := by
  have h01 : CARD_1.num0 +ᶜ FUNCT_3.one = CARD_1.num1 := by
    rw [← NAT_1.th38 num_isNatural_0]; rfl
  have hnc : CARD_1.nextcard CARD_1.num0 = CARD_1.num1 := by
    rw [← nat_card_eq num_isNatural_0, NAT_1.th42 num_isNatural_0, h01, nat_card_eq num_isNatural_1]
  rw [← hnc]
  exact CARD_3.th90 (nat_isCardinal num_isNatural_0) hM

/-- `CARD_2:69`: `1 ∈ M ↔ 2 ⊆ M` for a cardinal `M`. -/
theorem th69 {M : TarskiSet.{u}} (hM : isCardinal M) :
    CARD_1.num1 ∈ M ↔ CARD_1.num2 ⊆ M := by
  have h12 : CARD_1.num1 +ᶜ FUNCT_3.one = CARD_1.num2 := by
    rw [← NAT_1.th38 num_isNatural_1]; rfl
  have hnc : CARD_1.nextcard CARD_1.num1 = CARD_1.num2 := by
    rw [← nat_card_eq num_isNatural_1, NAT_1.th42 num_isNatural_1, h12, nat_card_eq num_isNatural_2]
  rw [← hnc]
  exact CARD_3.th90 (nat_isCardinal num_isNatural_1) hM

/-- `CARD_2:70` (`Th70`): `A` is a limit ordinal iff `∀ B ∈ A, ∀ n : Nat, B +^ n ∈ A`. -/
theorem th70 {A : TarskiSet.{u}} (hA : isOrdinal A) :
    ORDINAL1.isLimitOrdinal A ↔
      ∀ B n, isOrdinal B → ORDINAL1.isNatural n → B ∈ A → B +^ n ∈ A := by
  constructor
  · intro hlim B n hB hn hBA
    refine NAT_1.sch_Ind (fun k => B +^ k ∈ A) ?_ ?_ n (nat_mem_omega hn)
    · rw [ORDINAL2.th27 hB]; exact hBA
    · intro k hk ih
      rw [← NAT_1.th38 hk, ORDINAL2.th28 hB (nat_isOrdinal hk)]
      exact (ORDINAL1.th28 hA).mp hlim _ ih
  · intro h
    refine (ORDINAL1.th28 hA).mpr fun B hBA => ?_
    have hBO := ORDINAL1.th13 hA hBA
    rw [← ORDINAL2.th31 hBO]
    exact h B FUNCT_3.one hBO one_isNatural hBA

/-- `CARD_2:71` (`Th71`): `A +^ succ n = succ A +^ n ∧ A +^ (n + 1) = succ A +^ n`. -/
theorem th71 {A n : TarskiSet.{u}} (hA : isOrdinal A) (hn : ORDINAL1.isNatural n) :
    A +^ ORDINAL1.succ n = ORDINAL1.succ A +^ n ∧
    A +^ (n +ᶜ FUNCT_3.one) = ORDINAL1.succ A +^ n := by
  have h1 : A +^ ORDINAL1.succ n = ORDINAL1.succ A +^ n := by
    refine NAT_1.sch_Ind (fun k => A +^ ORDINAL1.succ k = ORDINAL1.succ A +^ k) ?_ ?_ n (nat_mem_omega hn)
    · have h1eq : ORDINAL1.succ (∅ : TarskiSet.{u}) = FUNCT_3.one := one_eq_num1.symm
      rw [h1eq, ORDINAL2.th31 hA, ORDINAL2.th27 (ORDINAL1.th17 hA)]
    · intro k hk ih
      have hkO := nat_isOrdinal hk
      have hsO := ORDINAL1.th17 hA
      have h1O := nat_isOrdinal one_isNatural
      rw [← NAT_1.th38 hk, ORDINAL2.th28 hA (ORDINAL1.th17 hkO), ih,
          ← ORDINAL2.th31 (ORDINAL2.ordinalAdd_isOrdinal _ _),
          ORDINAL3.th30 hsO hkO h1O, ORDINAL2.th31 hkO]
  exact ⟨h1, by rw [← NAT_1.th38 hn]; exact h1⟩

/-- `CARD_2:72` (`Th72`): `∃ n : Nat, A *^ succ 1 = A +^ n`. -/
theorem th72 {A : TarskiSet.{u}} (hA : isOrdinal A) :
    ∃ n, ORDINAL1.isNatural n ∧ A *^ CARD_1.num2 = A +^ n := by
  have h2O : isOrdinal CARD_1.num2 := nat_isOrdinal num_isNatural_2
  have h1O : isOrdinal FUNCT_3.one := nat_isOrdinal one_isNatural
  have h2_eq : CARD_1.num2 = ORDINAL1.succ FUNCT_3.one := by rw [one_eq_num1]; rfl
  refine ORDINAL2.sch_OrdinalInd (fun X => ∃ n, ORDINAL1.isNatural n ∧ X *^ CARD_1.num2 = X +^ n)
    ?_ ?_ ?_ A hA
  · refine ⟨∅, ORDINAL1.empty_isNatural, ?_⟩
    rw [ORDINAL2.th35 h2O, ORDINAL2.th27 ORDINAL1.empty_isOrdinal]
  · intro X hX ⟨n, hn, ih⟩
    refine ⟨n +ᶜ FUNCT_3.one, NAT_1.add_isNatural hn one_isNatural, ?_⟩
    have hnO := nat_isOrdinal hn
    have hX2O := ORDINAL2.ordinalMul_isOrdinal X CARD_1.num2
    have hstep1 : ORDINAL1.succ X *^ CARD_1.num2 = (X *^ CARD_1.num2) +^ CARD_1.num2 :=
      ORDINAL2.th36 h2O hX
    have hstep2 : (X *^ CARD_1.num2) +^ CARD_1.num2 = ORDINAL1.succ (ORDINAL1.succ (X +^ n)) := by
      have hsub2 : (X *^ CARD_1.num2) +^ CARD_1.num2 = (X *^ CARD_1.num2) +^ ORDINAL1.succ FUNCT_3.one :=
        congrArg (fun u => (X *^ CARD_1.num2) +^ u) h2_eq
      rw [hsub2, ORDINAL2.th28 hX2O h1O, ORDINAL2.th31 hX2O, ih]
    have hstep3 : ORDINAL1.succ (ORDINAL1.succ (X +^ n)) = X +^ ORDINAL1.succ (n +ᶜ FUNCT_3.one) := by
      rw [← ORDINAL2.th28 hX hnO, NAT_1.th38 hn,
          ← ORDINAL2.th28 hX (nat_isOrdinal (NAT_1.add_isNatural hn one_isNatural))]
    rw [hstep1, hstep2, hstep3, (th71 hX (NAT_1.add_isNatural hn one_isNatural)).1]
  · intro X hX hXne hXlim ih
    refine ⟨∅, ORDINAL1.empty_isNatural, ?_⟩
    obtain ⟨phi, hphi, hdom, hval⟩ :=
      ORDINAL2.sch_OSLambda hX (fun B => B *^ CARD_1.num2)
        (fun B _ _ => ORDINAL2.ordinalMul_isOrdinal B CARD_1.num2)
    have hmul : X *^ CARD_1.num2 = TARSKI.union (ORDINAL2.sup (RELAT_1.rng phi)) := by
      rw [ORDINAL2.th37 h2O hX hXne hXlim hphi hdom (fun B _ hB => hval B (ORDINAL1.th13 hX hB) hB),
          (ORDINAL2.th26 phi).1]
    apply XBOOLE_0.def10.mpr
    constructor
    · intro B hB
      rw [ORDINAL2.th27 hX]
      rw [hmul] at hB
      obtain ⟨Y, hBY, hYsup⟩ := (TARSKI.def4 _ _).mp hB
      have hYO : isOrdinal Y := ORDINAL1.th13 (ORDINAL2.sup_isOrdinal _) hYsup
      obtain ⟨C, _, hCrng, hYC⟩ := ORDINAL2.th21 hYO hYsup
      obtain ⟨x, hxdom, hCeq⟩ := (FUNCT_1.def3 hphi.1.1.2).mp hCrng
      have hxX : x ∈ X := hdom ▸ hxdom
      have hxO : isOrdinal x := ORDINAL1.th13 hX hxX
      obtain ⟨n, hn, hxn⟩ := ih x hxX
      have hC_eq : C = x +^ n := by rw [hCeq, hval x hxO hxX, hxn]
      have hCX : C ∈ X := hC_eq ▸ (th70 hX).mp hXlim x n hxO hn hxX
      exact hX.1 C hCX B (hYC B hBY)
    · rw [ORDINAL2.th27 hX]
      have h12 : FUNCT_3.one ⊆ CARD_1.num2 := by
        rw [h2_eq, ORDINAL1.succ_def]; exact XBOOLE_1.th7
      have h12sub : X *^ FUNCT_3.one ⊆ X *^ CARD_1.num2 := ORDINAL2.th42 h1O h2O hX h12
      rw [(ORDINAL2.th39 hX).2] at h12sub
      exact h12sub

/-- `CARD_2:73` (`Th73`): `A` limit ordinal `→ A *^ succ 1 = A`. -/
theorem th73 {A : TarskiSet.{u}} (hA : isOrdinal A) (hlim : ORDINAL1.isLimitOrdinal A) :
    A *^ CARD_1.num2 = A := by
  obtain ⟨n, hn, hEq⟩ := th72 hA
  have hlim2 : ORDINAL1.isLimitOrdinal (A +^ n) := by
    rw [← hEq]; exact ORDINAL3.th40 hA (nat_isOrdinal num_isNatural_2) hlim
  have hn0 : n = ∅ := Classical.byContradiction fun hne => by
    rcases CARD_1.th36 hn with rfl | ⟨k, hk, rfl⟩
    · exact hne rfl
    · have hsucc : A +^ ORDINAL1.succ k = ORDINAL1.succ (A +^ k) :=
        ORDINAL2.th28 hA (nat_isOrdinal hk)
      exact ((ORDINAL1.th29 (ORDINAL2.ordinalAdd_isOrdinal A _)).mpr
        ⟨A +^ k, ORDINAL2.ordinalAdd_isOrdinal A k, hsucc⟩) hlim2
  rw [hEq, hn0, ORDINAL2.th27 hA]

theorem lm10 : ORDINAL1.isLimitOrdinal ORDINAL1.omega := ORDINAL1.def11.2.2.1

/-- `CARD_2:74` (`Th74`): `omega ⊆ A → 1 +^ A = A`. -/
theorem th74 {A : TarskiSet.{u}} (hA : isOrdinal A) (hsub : ORDINAL1.omega ⊆ A) :
    FUNCT_3.one +^ A = A := by
  have h1O := nat_isOrdinal one_isNatural
  have hOmO := ORDINAL1.def11.1
  have hOm_ne : (ORDINAL1.omega : TarskiSet.{u}) ≠ ∅ := fun h =>
    XBOOLE_0.emptySet_empty ⟨∅, h ▸ ORDINAL1.def11.2.1⟩
  have h1Om : FUNCT_3.one +^ ORDINAL1.omega = ORDINAL1.omega := by
    obtain ⟨phi, hphi, hdom, hval⟩ :=
      ORDINAL2.sch_OSLambda hOmO (fun B => FUNCT_3.one +^ B)
        (fun B _ _ => ORDINAL2.ordinalAdd_isOrdinal FUNCT_3.one B)
    have hadd : FUNCT_3.one +^ ORDINAL1.omega = ORDINAL2.sup (RELAT_1.rng phi) := by
      rw [ORDINAL2.th29 h1O hOmO hOm_ne lm10 hphi hdom (fun B _ hB => hval B (ORDINAL1.th13 hOmO hB) hB),
          (ORDINAL2.th26 phi).1]
    apply XBOOLE_0.def10.mpr
    constructor
    · intro B hB
      rw [hadd] at hB
      have hBO : isOrdinal B := ORDINAL1.th13 (ORDINAL2.sup_isOrdinal _) hB
      obtain ⟨C, _, hCrng, hBC⟩ := ORDINAL2.th21 hBO hB
      obtain ⟨x, hxdom, hCeq⟩ := (FUNCT_1.def3 hphi.1.1.2).mp hCrng
      have hxOm : x ∈ ORDINAL1.omega := hdom ▸ hxdom
      have hxNat : ORDINAL1.isNatural x := (ORDINAL1.def12 x).mpr hxOm
      have hC_nat : ORDINAL1.isNatural C := by
        rw [hCeq, hval x (nat_isOrdinal hxNat) hxOm, ← th36 one_isNatural hxNat]
        exact NAT_1.add_isNatural one_isNatural hxNat
      have hC_mem : C ∈ ORDINAL1.omega := nat_mem_omega hC_nat
      have hsuccC_mem : ORDINAL1.succ C ∈ ORDINAL1.omega := (ORDINAL1.th28 hOmO).mp lm10 C hC_mem
      have hB_mem : B ∈ ORDINAL1.succ C := by
        rw [ORDINAL1.succ_def, XBOOLE_0.def3]
        rcases ORDINAL1.th14 hBO (nat_isOrdinal hC_nat) with h | h | h
        · exact Or.inl h
        · exact Or.inr ((TARSKI.def1 _ _).mpr h)
        · exact (ORDINAL1.th5 (hBC _ h) (fun _ hx => hx)).elim
      exact hOmO.1 (ORDINAL1.succ C) hsuccC_mem B hB_mem
    · exact (ORDINAL3.th24 h1O hOmO).2
  obtain ⟨C, hCO, hEq⟩ := ORDINAL3.th27 hOmO hA hsub
  rw [hEq, ← ORDINAL3.th30 h1O hOmO hCO, h1Om]

/-- `CARD_2` registration: `cluster infinite -> limit_ordinal for Cardinal`. -/
theorem infinite_cardinal_isLimitOrdinal {M : TarskiSet.{u}}
    (hM : isCardinal M) (hinf : ¬ FINSET_1.isFinite M) :
    ORDINAL1.isLimitOrdinal M := by
  have hMO := cardinal_isOrdinal hM
  have hOm_sub : ORDINAL1.omega ⊆ M := Classical.byContradiction fun hnot => by
    have hM_mem : M ∈ ORDINAL1.omega := (ORDINAL1.th16 ORDINAL1.def11.1 hMO).resolve_left hnot
    exact hinf (CARD_1.th39 ((ORDINAL1.def12 M).mpr hM_mem)).1
  exact Classical.byContradiction fun hnotlim => by
    obtain ⟨B, hBO, hEq⟩ := (ORDINAL1.th29 hMO).mp hnotlim
    have hBM : B ∈ M := hEq.symm ▸ (by rw [ORDINAL1.succ_def, XBOOLE_0.def3]; exact Or.inr ((TARSKI.def1 _ _).mpr rfl))
    have hOm_sub_B : ORDINAL1.omega ⊆ B := Classical.byContradiction fun hnot => by
      have hB_mem : B ∈ ORDINAL1.omega := (ORDINAL1.th16 ORDINAL1.def11.1 hBO).resolve_left hnot
      have hM_mem : M ∈ ORDINAL1.omega :=
        hEq.symm ▸ (ORDINAL1.th28 ORDINAL1.def11.1).mp lm10 B hB_mem
      exact hinf (CARD_1.th39 ((ORDINAL1.def12 M).mpr hM_mem)).1
    have heq1 : TARSKI.are_equipotent (FUNCT_3.one +^ B) (B +^ FUNCT_3.one) := by
      have h1 := (lm1 (nat_isOrdinal one_isNatural) hBO zero_ne_one).1
      have h2 := (lm1 hBO (nat_isOrdinal one_isNatural) zero_ne_one.symm).1
      rw [XBOOLE_0.union_comm] at h2
      exact equipotent_trans h1 (equipotent_symm h2)
    rw [th74 hBO hOm_sub_B, ORDINAL2.th31 hBO, ← hEq] at heq1
    have hcardB : card B = M := by
      rw [card_eq_of_equipotent heq1, card_cardinal_eq hM]
    have hle : M ⊆ B := hcardB ▸ CARD_1.th8 hBO
    exact ORDINAL1.th5 (hle _ hBM) (fun _ h => h)

/-- `CARD_2:75` (`Th75`): `¬ M is finite → M +` M = M`. -/
theorem th75 {M : TarskiSet.{u}} (hM : isCardinal M) (hinf : ¬ FINSET_1.isFinite M) :
    cardAdd M M = M := by
  have hlim := infinite_cardinal_isLimitOrdinal hM hinf
  have hmul : M *^ CARD_1.num2 = M := th73 (cardinal_isOrdinal hM) hlim
  rw [← th23 hM, cardMul_comm CARD_1.num2 M]
  unfold cardMul
  rw [← (th11 (cardinal_isOrdinal hM) (nat_isOrdinal num_isNatural_2)).2, hmul,
      card_cardinal_eq hM]

/-- `CARD_2:76` (`Th76`): `¬ M is finite ∧ (N ⊆ M ∨ N ∈ M) → M +` N = M ∧ N +` M = M`. -/
theorem th76 {M N : TarskiSet.{u}} (hM : isCardinal M) (hN : isCardinal N)
    (hinf : ¬ FINSET_1.isFinite M) (hle : N ⊆ M ∨ N ∈ M) :
    cardAdd M N = M ∧ cardAdd N M = M := by
  have hNM : N ⊆ M := hle.elim id fun hm => (cardinal_isOrdinal hM).1 N hm
  have h1 : M ⊆ cardAdd M N := by
    have hs : card M ⊆ card (M +^ N) := CARD_1.th11 (ORDINAL3.th24 (cardinal_isOrdinal hM) (cardinal_isOrdinal hN)).1
    rwa [card_cardinal_eq hM] at hs
  have h2 : cardAdd M N ⊆ M := by
    have hs : cardAdd M N ⊆ cardAdd M M :=
      CARD_1.th11 (ORDINAL3.th18 (cardinal_isOrdinal hM) (cardinal_isOrdinal hM)
        (cardinal_isOrdinal hN) (cardinal_isOrdinal hM) (fun _ h => h) hNM)
    rwa [th75 hM hinf] at hs
  have hEq : cardAdd M N = M := XBOOLE_0.def10.mpr ⟨h2, h1⟩
  exact ⟨hEq, by rw [cardAdd_comm hN hM, hEq]⟩

/-- `CARD_2:77`: `¬ X is finite ∧ (X ≈ Y ∨ Y ≈ X) → X ∪ Y ≈ X ∧ card (X ∪ Y) = card X`. -/
theorem th77 {X Y : TarskiSet.{u}} (hinf : ¬ FINSET_1.isFinite X)
    (heq : TARSKI.are_equipotent X Y ∨ TARSKI.are_equipotent Y X) :
    TARSKI.are_equipotent (X ∪ Y) X ∧ card (X ∪ Y) = card X := by
  have hcY : card Y = card X := heq.elim (fun h => (card_eq_of_equipotent h).symm) card_eq_of_equipotent
  have hinfC : ¬ FINSET_1.isFinite (card X) := fun h => hinf (CARD_1.th38 (equipotent_symm (CARD_1.def2 X)) h)
  have h1 : card X ⊆ card (X ∪ Y) := CARD_1.th11 XBOOLE_1.th7
  have h2 : card (X ∪ Y) ⊆ card X := by
    have := th34 X Y; rw [hcY, th75 (card_isCardinal X) hinfC] at this; exact this
  have hc : card (X ∪ Y) = card X := XBOOLE_0.def10.mpr ⟨h2, h1⟩
  exact ⟨card_eq_card_iff_equipotent.mp hc, hc⟩

/-- `CARD_2:78`: `¬ X is finite ∧ Y is finite → X ∪ Y ≈ X ∧ card (X ∪ Y) = card X`. -/
theorem th78 {X Y : TarskiSet.{u}} (hinf : ¬ FINSET_1.isFinite X) (hfinY : FINSET_1.isFinite Y) :
    TARSKI.are_equipotent (X ∪ Y) X ∧ card (X ∪ Y) = card X := by
  have hinfC : ¬ FINSET_1.isFinite (card X) := fun h => hinf (CARD_1.th38 (equipotent_symm (CARD_1.def2 X)) h)
  have hsub : card Y ⊆ card X := Classical.byContradiction fun hnot => by
    have hmem : card X ∈ card Y :=
      (ORDINAL1.th16 (cardinal_isOrdinal (card_isCardinal Y)) (cardinal_isOrdinal (card_isCardinal X))).resolve_left hnot
    exact hinf (th49 (Or.inr hmem) hfinY)
  have h1 : card X ⊆ card (X ∪ Y) := CARD_1.th11 XBOOLE_1.th7
  have h2 : card (X ∪ Y) ⊆ card X := by
    have := th34 X Y
    rw [(th76 (card_isCardinal X) (card_isCardinal Y) hinfC (Or.inl hsub)).1] at this
    exact this
  have hc : card (X ∪ Y) = card X := XBOOLE_0.def10.mpr ⟨h2, h1⟩
  exact ⟨card_eq_card_iff_equipotent.mp hc, hc⟩

/-- `CARD_2:79`: `¬ X is finite ∧ (card Y ∈ card X ∨ card Y ⊆ card X) → X ∪ Y ≈ X ∧ card (X ∪ Y) = card X`. -/
theorem th79 {X Y : TarskiSet.{u}} (hinf : ¬ FINSET_1.isFinite X)
    (hle : card Y ∈ card X ∨ card Y ⊆ card X) :
    TARSKI.are_equipotent (X ∪ Y) X ∧ card (X ∪ Y) = card X := by
  have hinfC : ¬ FINSET_1.isFinite (card X) := fun h => hinf (CARD_1.th38 (equipotent_symm (CARD_1.def2 X)) h)
  have h1 : card X ⊆ card (X ∪ Y) := CARD_1.th11 XBOOLE_1.th7
  have h2 : card (X ∪ Y) ⊆ card X := by
    have := th34 X Y
    rw [(th76 (card_isCardinal X) (card_isCardinal Y) hinfC (hle.elim Or.inr Or.inl)).1] at this
    exact this
  have hc : card (X ∪ Y) = card X := XBOOLE_0.def10.mpr ⟨h2, h1⟩
  exact ⟨card_eq_card_iff_equipotent.mp hc, hc⟩

/-- `CARD_2:80`: `M, N` finite cardinals `→ M +` N` is finite. -/
theorem th80 {M N : TarskiSet.{u}} (hM : isCardinal M) (hN : isCardinal N)
    (hfM : FINSET_1.isFinite M) (hfN : FINSET_1.isFinite N) :
    FINSET_1.isFinite (cardAdd M N) := by
  have h1 : FINSET_1.isFinite (ZFMISC_1.product M (TARSKI.singleton ∅) ∪ ZFMISC_1.product N (TARSKI.singleton CARD_1.num1)) :=
    FINSET_1.th2
      (CARD_1.th38 (th6 M ∅).1 hfM)
      (CARD_1.th38 (th6 N CARD_1.num1).1 hfN)
  exact CARD_1.th38 (equipotent_symm (th10 hM hN zero_ne_one).1) h1

/-- `CARD_2:81`: `¬ M is finite → ¬ (M +` N) is finite ∧ ¬ (N +` M) is finite`. -/
theorem th81 {M N : TarskiSet.{u}} (hM : isCardinal M) (hN : isCardinal N)
    (hinf : ¬ FINSET_1.isFinite M) :
    ¬ FINSET_1.isFinite (cardAdd M N) ∧ ¬ FINSET_1.isFinite (cardAdd N M) := by
  have hsub : M ⊆ cardAdd M N := by
    have hs : card M ⊆ card (M +^ N) := CARD_1.th11 (ORDINAL3.th24 (cardinal_isOrdinal hM) (cardinal_isOrdinal hN)).1
    rwa [card_cardinal_eq hM] at hs
  have h1 : ¬ FINSET_1.isFinite (cardAdd M N) := fun hf => hinf (FINSET_1.th1 hsub hf)
  exact ⟨h1, by rw [cardAdd_comm hN hM]; exact h1⟩

/-- `CARD_2:82`: `M, N` finite cardinals `→ M *` N` is finite. -/
theorem th82 {M N : TarskiSet.{u}}
    (hfM : FINSET_1.isFinite M) (hfN : FINSET_1.isFinite N) :
    FINSET_1.isFinite (cardMul M N) := by
  have hnM := finite_card_isNatural hfM
  have hnN := finite_card_isNatural hfN
  have hfin : FINSET_1.isFinite (ZFMISC_1.product M N) := by
    have hcard : card (ZFMISC_1.product M N) = card M *ᶜ card N := th46 hfM hfN
    exact CARD_1.th38 (hcard ▸ equipotent_symm (CARD_1.def2 (ZFMISC_1.product M N)))
      (CARD_1.th39 (NAT_1.mul_isNatural hnM hnN)).1
  exact CARD_1.th38 (CARD_1.def2 (ZFMISC_1.product M N)) hfin

/-- `CARD_2:83` (`Th83`): monotonicity of cardinal addition. -/
theorem th83 {K L M N : TarskiSet.{u}}
    (hK : isCardinal K) (hL : isCardinal L) (hM : isCardinal M) (hN : isCardinal N)
    (h : (K ∈ L ∧ M ∈ N) ∨ (K ⊆ L ∧ M ∈ N) ∨ (K ∈ L ∧ M ⊆ N) ∨ (K ⊆ L ∧ M ⊆ N)) :
    cardAdd K M ⊆ cardAdd L N ∧ cardAdd M K ⊆ cardAdd L N := by
  have hKL : K ⊆ L := h.elim (fun a => (cardinal_isOrdinal hL).1 K a.1)
    (fun h => h.elim (fun a => a.1) (fun h => h.elim (fun a => (cardinal_isOrdinal hL).1 K a.1) (fun a => a.1)))
  have hMN : M ⊆ N := h.elim (fun a => (cardinal_isOrdinal hN).1 M a.2)
    (fun h => h.elim (fun a => (cardinal_isOrdinal hN).1 M a.2) (fun h => h.elim (fun a => a.2) (fun a => a.2)))
  have h1 : cardAdd K M ⊆ cardAdd L N := by
    unfold cardAdd
    exact CARD_1.th11 (ORDINAL3.th18 (cardinal_isOrdinal hK) (cardinal_isOrdinal hL)
      (cardinal_isOrdinal hM) (cardinal_isOrdinal hN) hKL hMN)
  exact ⟨h1, by rw [cardAdd_comm hM hK]; exact h1⟩

/-- `CARD_2:84`: one-sided monotonicity of cardinal addition. -/
theorem th84 {K M N : TarskiSet.{u}}
    (hK : isCardinal K) (hM : isCardinal M) (hN : isCardinal N)
    (h : M ∈ N ∨ M ⊆ N) :
    cardAdd K M ⊆ cardAdd K N ∧ cardAdd K M ⊆ cardAdd N K ∧
    cardAdd M K ⊆ cardAdd K N ∧ cardAdd M K ⊆ cardAdd N K := by
  have hMN : M ⊆ N := h.elim (fun hm => (cardinal_isOrdinal hN).1 M hm) id
  have ⟨h1, h3⟩ := th83 hK hK hM hN (Or.inr (Or.inr (Or.inr ⟨fun _ hx => hx, hMN⟩)))
  exact ⟨h1, by rw [cardAdd_comm hN hK]; exact h1, h3, by rw [cardAdd_comm hN hK]; exact h3⟩

/-- `CARD_2:85` (`Th85`): union of two countable sets is countable. -/
theorem th85 {X Y : TarskiSet.{u}}
    (hX : CARD_3.isCountable X) (hY : CARD_3.isCountable Y) :
    CARD_3.isCountable (X ∪ Y) := by
  unfold CARD_3.isCountable at hX hY ⊢
  have hOmC : isCardinal ORDINAL1.omega := CARD_1.omega_isCardinal
  have hOmInf : ¬ FINSET_1.isFinite ORDINAL1.omega := fun hf => by
    have hlt := CARD_3.th42 hf
    rw [card_cardinal_eq hOmC] at hlt
    exact ORDINAL1.th5 hlt (fun _ h => h)
  have h1 : card (X ∪ Y) ⊆ cardAdd (card X) (card Y) := th34 X Y
  have h2 : cardAdd (card X) (card Y) ⊆ cardAdd ORDINAL1.omega ORDINAL1.omega :=
    (th83 (card_isCardinal X) hOmC (card_isCardinal Y) hOmC
      (Or.inr (Or.inr (Or.inr ⟨hX, hY⟩)))).1
  rw [th75 hOmC hOmInf] at h2
  exact XBOOLE_1.th1 h1 h2

/-- `CARD_2:86` (`Th86`): `card (dom f) ⊆ M ∧ (∀ x ∈ dom f, card (f.x) ⊆ N) → card (Union f) ⊆ M *` N`. -/
theorem th86 {f M N : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (_hM : isCardinal M) (_hN : isCardinal N)
    (hdom : card (RELAT_1.dom f) ⊆ M)
    (hval : ∀ x, x ∈ RELAT_1.dom f → card (FUNCT_1.apply f x) ⊆ N) :
    card (CARD_3.Union f) ⊆ cardMul M N := by
  have h1 : card (CARD_3.Union f) ⊆ CARD_3.Sum (CARD_3.Card f) := CARD_3.th39 hf
  have hdom_card : RELAT_1.dom (CARD_3.Card f) = RELAT_1.dom f := (CARD_3.def2 f).1
  have h2 : CARD_3.Sum (CARD_3.Card f) ⊆ CARD_3.Sum (FUNCOP_1.mapsTo (RELAT_1.dom f) N) := by
    unfold CARD_3.Sum
    refine CARD_1.th11 fun p hp => ?_
    obtain ⟨hy, hx, hpair⟩ := CARD_3.th22.mp hp
    rw [hdom_card] at hx
    have hfx : FUNCT_1.apply (CARD_3.Card f) (XTUPLE_0.snd p) = card (FUNCT_1.apply f (XTUPLE_0.snd p)) :=
      (CARD_3.def2 f).2 (XTUPLE_0.snd p) hx
    rw [hfx] at hy
    refine CARD_3.th22.mpr ⟨?_, ?_, hpair⟩
    · rw [FUNCOP_1.th7 hx]; exact hval (XTUPLE_0.snd p) hx (XTUPLE_0.fst p) hy
    · rw [FUNCOP_1.mapsTo_dom]; exact hx
  have h3 : CARD_3.Sum (FUNCOP_1.mapsTo (RELAT_1.dom f) N) = cardMul (card (RELAT_1.dom f)) N := by
    unfold CARD_3.Sum cardMul
    rw [CARD_3.th25, (lm2 N (RELAT_1.dom f)).2, card_eq_of_equipotent (th7 (RELAT_1.dom f) N).1]
  have h4 : cardMul (card (RELAT_1.dom f)) N ⊆ cardMul M N := by
    unfold cardMul
    exact CARD_1.th11 (ZFMISC_1.th96 hdom (fun _ h => h))
  exact XBOOLE_1.th1 (XBOOLE_1.th1 h1 (h3 ▸ h2)) h4

/-- `CARD_2:87`: `card X ⊆ M ∧ (∀ Y ∈ X, card Y ⊆ N) → card (union X) ⊆ M *` N`. -/
theorem th87 {X M N : TarskiSet.{u}} (hM : isCardinal M) (hN : isCardinal N)
    (hX : card X ⊆ M) (hmem : ∀ Y, Y ∈ X → card Y ⊆ N) :
    card (TARSKI.union X) ⊆ cardMul M N := by
  obtain ⟨f, hf, hdom, hval⟩ := FUNCT_1.sch_Lambda X (fun Y => Y)
  have hrng : RELAT_1.rng f = X :=
    XBOOLE_0.def10.mpr
      ⟨fun y hy => by
        obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
        rw [hval x (hdom ▸ hx)]; exact hdom ▸ hx,
       fun y hy => (FUNCT_1.def3 hf.2).mpr ⟨y, hdom.symm ▸ hy, (hval y hy).symm⟩⟩
  have hU : CARD_3.Union f = TARSKI.union X := by unfold CARD_3.Union; rw [hrng]
  rw [← hU]
  refine th86 hf hM hN (hdom.symm ▸ hX) fun Y hY => ?_
  have hYX : Y ∈ X := hdom ▸ hY
  rw [hval Y hYX]; exact hmem Y hYX

/-- `CARD_2:88` (`Th88`): `dom f` finite `∧ (∀ x ∈ dom f, f.x` finite`) → Union f` is finite. -/
theorem th88 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hdom : FINSET_1.isFinite (RELAT_1.dom f))
    (hval : ∀ x, x ∈ RELAT_1.dom f → FINSET_1.isFinite (FUNCT_1.apply f x)) :
    FINSET_1.isFinite (CARD_3.Union f) := by
  unfold CARD_3.Union
  refine (FINSET_1.th7).mp ⟨FINSET_1.th8 hf hdom, fun Y hY => ?_⟩
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.2).mp hY
  exact hval x hx

/-- `CARD_2:89`: `omega *` card n ⊆ omega ∧ card n *` omega ⊆ omega`. -/
theorem th89 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    cardMul ORDINAL1.omega (card n) ⊆ ORDINAL1.omega ∧
    cardMul (card n) ORDINAL1.omega ⊆ ORDINAL1.omega := by
  have hOmC : isCardinal ORDINAL1.omega := CARD_1.omega_isCardinal
  have hOmInf : ¬ FINSET_1.isFinite ORDINAL1.omega := fun hf => by
    have hlt := CARD_3.th42 hf
    rw [card_cardinal_eq hOmC] at hlt
    exact ORDINAL1.th5 hlt (fun _ h => h)
  have h1 : cardMul ORDINAL1.omega (card n) ⊆ ORDINAL1.omega := by
    refine NAT_1.sch_Ind (fun k => cardMul ORDINAL1.omega (card k) ⊆ ORDINAL1.omega) ?_ ?_ n (nat_mem_omega hn)
    · rw [CARD_1.th27, th20]; exact XBOOLE_1.th2
    · intro k hk ih
      rw [th38 hk one_isNatural, one_eq_num1, nat_card_eq num_isNatural_1,
          th24 hOmC (card_isCardinal k) (nat_isCardinal num_isNatural_1),
          th21 hOmC]
      have hsub := (th83 (cardMul_isCardinal ORDINAL1.omega (card k)) hOmC hOmC hOmC
        (Or.inr (Or.inr (Or.inr ⟨ih, fun _ h => h⟩)))).1
      rw [th75 hOmC hOmInf] at hsub
      exact hsub
  exact ⟨h1, by rw [cardMul_comm]; exact h1⟩

/-- `CARD_2:90` (`Th90`): monotonicity of cardinal multiplication. -/
theorem th90 {K L M N : TarskiSet.{u}}
    (hL : isCardinal L) (hN : isCardinal N)
    (h : (K ∈ L ∧ M ∈ N) ∨ (K ⊆ L ∧ M ∈ N) ∨ (K ∈ L ∧ M ⊆ N) ∨ (K ⊆ L ∧ M ⊆ N)) :
    cardMul K M ⊆ cardMul L N ∧ cardMul M K ⊆ cardMul L N := by
  have hKL : K ⊆ L := h.elim (fun a => (cardinal_isOrdinal hL).1 K a.1)
    (fun h => h.elim (fun a => a.1) (fun h => h.elim (fun a => (cardinal_isOrdinal hL).1 K a.1) (fun a => a.1)))
  have hMN : M ⊆ N := h.elim (fun a => (cardinal_isOrdinal hN).1 M a.2)
    (fun h => h.elim (fun a => (cardinal_isOrdinal hN).1 M a.2) (fun h => h.elim (fun a => a.2) (fun a => a.2)))
  have h1 : cardMul K M ⊆ cardMul L N := by
    unfold cardMul; exact CARD_1.th11 (ZFMISC_1.th96 hKL hMN)
  exact ⟨h1, by rw [cardMul_comm M K]; exact h1⟩

/-- `CARD_2:91`: one-sided monotonicity of cardinal multiplication. -/
theorem th91 {K M N : TarskiSet.{u}} (hK : isCardinal K) (hN : isCardinal N)
    (h : M ∈ N ∨ M ⊆ N) :
    cardMul K M ⊆ cardMul K N ∧ cardMul K M ⊆ cardMul N K ∧
    cardMul M K ⊆ cardMul K N ∧ cardMul M K ⊆ cardMul N K := by
  have hMN : M ⊆ N := h.elim (fun hm => (cardinal_isOrdinal hN).1 M hm) id
  have ⟨h1, h3⟩ := th90 hK hN (Or.inr (Or.inr (Or.inr ⟨fun _ hx => hx, hMN⟩)))
  exact ⟨h1, by rw [cardMul_comm N K]; exact h1, h3, by rw [cardMul_comm N K]; exact h3⟩

/-- `CARD_2:92` (`Th92`): monotonicity of cardinal exponentiation. -/
theorem th92 {K L M N : TarskiSet.{u}}
    (hL : isCardinal L) (hN : isCardinal N)
    (h : (K ∈ L ∧ M ∈ N) ∨ (K ⊆ L ∧ M ∈ N) ∨ (K ∈ L ∧ M ⊆ N) ∨ (K ⊆ L ∧ M ⊆ N)) :
    K = ∅ ∨ cardExp K M ⊆ cardExp L N := by
  by_cases hK0 : K = ∅
  · exact Or.inl hK0
  · right
    have hKL : K ⊆ L := h.elim (fun a => (cardinal_isOrdinal hL).1 K a.1)
      (fun h => h.elim (fun a => a.1) (fun h => h.elim (fun a => (cardinal_isOrdinal hL).1 K a.1) (fun a => a.1)))
    have hMN : M ⊆ N := h.elim (fun a => (cardinal_isOrdinal hN).1 M a.2)
      (fun h => h.elim (fun a => (cardinal_isOrdinal hN).1 M a.2) (fun h => h.elim (fun a => a.2) (fun a => a.2)))
    obtain ⟨k0, hk0⟩ := XBOOLE_0.th7 hK0
    have hl0 : k0 ∈ L := hKL k0 hk0
    unfold cardExp
    -- Inject Funcs(M, K) into Funcs(N, L) by extending with constant k0 on N  M
    let ext : TarskiSet.{u} → TarskiSet.{u} := fun f =>
      f ∪ FUNCOP_1.mapsTo (N \ M) k0
    refine card_sub_of_inj ext ?_ ?_
    · intro f hf
      obtain ⟨g, hg, hfeq, hdom, hrng⟩ := (FUNCT_2.def2 M K f).mp hf
      rw [hfeq]
      have hdisj : XBOOLE_0.misses (RELAT_1.dom g) (RELAT_1.dom (FUNCOP_1.mapsTo (N \ M) k0)) := by
        rw [hdom, FUNCOP_1.mapsTo_dom]
        exact misses_of fun z h1 h2 => ((XBOOLE_0.def5 _ _ _).mp h2).2 h1
      have hc := FUNCOP_1.mapsTo_isFunction (N \ M) k0
      have hfext : FUNCT_1.isFunction (ext g) := by
        refine ⟨fun p hp => ?_, fun x y1 y2 h1 h2 => ?_⟩
        · rcases (XBOOLE_0.def3 _ _ _).mp hp with h1 | h2
          · exact hg.1 p h1
          · exact hc.1 p h2
        · rcases (XBOOLE_0.def3 _ _ _).mp h1 with ha1 | hb1 <;>
          rcases (XBOOLE_0.def3 _ _ _).mp h2 with ha2 | hb2
          · exact hg.2 x y1 y2 ha1 ha2
          · exact (XBOOLE_0.emptySet_empty ⟨x, hdisj ▸ (XBOOLE_0.def4 _ _ _).mpr
              ⟨(RELAT_1.dom_iff g x).mpr ⟨y1, ha1⟩, (RELAT_1.dom_iff _ x).mpr ⟨y2, hb2⟩⟩⟩).elim
          · exact (XBOOLE_0.emptySet_empty ⟨x, hdisj ▸ (XBOOLE_0.def4 _ _ _).mpr
              ⟨(RELAT_1.dom_iff g x).mpr ⟨y2, ha2⟩, (RELAT_1.dom_iff _ x).mpr ⟨y1, hb1⟩⟩⟩).elim
          · exact hc.2 x y1 y2 hb1 hb2
      have hdom_ext : RELAT_1.dom (ext g) = N :=
        XBOOLE_0.def10.mpr
          ⟨fun x hx => by
            obtain ⟨y, hy⟩ := (RELAT_1.dom_iff _ x).mp hx
            rcases (XBOOLE_0.def3 _ _ _).mp hy with h1 | h2
            · exact hMN x (hdom ▸ (RELAT_1.dom_iff g x).mpr ⟨y, h1⟩)
            · exact ((XBOOLE_0.def5 _ _ _).mp (FUNCOP_1.mapsTo_dom (N \ M) k0 ▸ (RELAT_1.dom_iff _ x).mpr ⟨y, h2⟩)).1,
           fun x hx => by
            by_cases hxM : x ∈ M
            · obtain ⟨y, hy⟩ := (RELAT_1.dom_iff g x).mp (hdom.symm ▸ hxM)
              exact (RELAT_1.dom_iff _ x).mpr ⟨y, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hy)⟩
            · have hxNM : x ∈ N \ M := (XBOOLE_0.def5 _ _ _).mpr ⟨hx, hxM⟩
              obtain ⟨y, hy⟩ := (RELAT_1.dom_iff _ x).mp ((FUNCOP_1.mapsTo_dom (N \ M) k0).symm ▸ hxNM)
              exact (RELAT_1.dom_iff _ x).mpr ⟨y, (XBOOLE_0.def3 _ _ _).mpr (Or.inr hy)⟩⟩
      have hrng_ext : RELAT_1.rng (ext g) ⊆ L := fun y hy => by
        obtain ⟨x, hx⟩ := (RELAT_1.rng_iff _ y).mp hy
        rcases (XBOOLE_0.def3 _ _ _).mp hx with h1 | h2
        · exact hKL y (hrng y ((RELAT_1.rng_iff g y).mpr ⟨x, h1⟩))
        · have hyk : y = k0 := (TARSKI.def1 _ _).mp ((FUNCOP_1.th13 (N \ M) k0).2 y ((RELAT_1.rng_iff _ y).mpr ⟨x, h2⟩))
          exact hyk ▸ hl0
      exact (FUNCT_2.def2 N L (ext g)).mpr ⟨ext g, hfext, rfl, hdom_ext, hrng_ext⟩
    · intro f1 f2 hf1 hf2 heq
      obtain ⟨g1, hg1, h1eq, hdom1, _⟩ := (FUNCT_2.def2 M K f1).mp hf1
      obtain ⟨g2, hg2, h2eq, hdom2, _⟩ := (FUNCT_2.def2 M K f2).mp hf2
      rw [h1eq, h2eq] at heq ⊢
      apply XBOOLE_0.def10.mpr
      constructor
      · intro p hp
        have hp_ext : p ∈ ext g2 := heq ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inl hp)
        rcases (XBOOLE_0.def3 _ _ _).mp hp_ext with hp2 | hpc
        · exact hp2
        · obtain ⟨x, y, rfl⟩ := hg1.1 p hp
          have hxM : x ∈ M := hdom1 ▸ (RELAT_1.dom_iff g1 x).mpr ⟨y, hp⟩
          have hxNM : x ∈ N \ M := FUNCOP_1.mapsTo_dom (N \ M) k0 ▸ (RELAT_1.dom_iff _ x).mpr ⟨y, hpc⟩
          exact (((XBOOLE_0.def5 _ _ _).mp hxNM).2 hxM).elim
      · intro p hp
        have hp_ext : p ∈ ext g1 := heq.symm ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inl hp)
        rcases (XBOOLE_0.def3 _ _ _).mp hp_ext with hp1 | hpc
        · exact hp1
        · obtain ⟨x, y, rfl⟩ := hg2.1 p hp
          have hxM : x ∈ M := hdom2 ▸ (RELAT_1.dom_iff g2 x).mpr ⟨y, hp⟩
          have hxNM : x ∈ N \ M := FUNCOP_1.mapsTo_dom (N \ M) k0 ▸ (RELAT_1.dom_iff _ x).mpr ⟨y, hpc⟩
          exact (((XBOOLE_0.def5 _ _ _).mp hxNM).2 hxM).elim

/-- `CARD_2:93`: one-sided monotonicity of cardinal exponentiation. -/
theorem th93 {K M N : TarskiSet.{u}} (hK : isCardinal K) (hN : isCardinal N)
    (h : M ∈ N ∨ M ⊆ N) :
    K = ∅ ∨ (cardExp K M ⊆ cardExp K N ∧ cardExp M K ⊆ cardExp N K) := by
  by_cases hK0 : K = ∅
  · exact Or.inl hK0
  · right
    have hMN : M ⊆ N := h.elim (fun hm => (cardinal_isOrdinal hN).1 M hm) id
    have h1 : cardExp K M ⊆ cardExp K N :=
      (th92 hK hN (Or.inr (Or.inr (Or.inr ⟨fun _ hx => hx, hMN⟩)))).resolve_left hK0
    have h2 : cardExp M K ⊆ cardExp N K := by
      by_cases hM0 : M = ∅
      · rw [hM0, th26 hK0]; exact XBOOLE_1.th2
      · exact (th92 hN hK (Or.inr (Or.inr (Or.inr ⟨hMN, fun _ hx => hx⟩)))).resolve_left hM0
    exact ⟨h1, h2⟩

/-- `CARD_2:94` (`Th94`): `M ⊆ M +` N ∧ N ⊆ M +` N`. -/
theorem th94 {M N : TarskiSet.{u}} (hM : isCardinal M) (hN : isCardinal N) :
    M ⊆ cardAdd M N ∧ N ⊆ cardAdd M N := by
  have ⟨h1, h2⟩ := ORDINAL3.th24 (cardinal_isOrdinal hM) (cardinal_isOrdinal hN)
  have hs1 : card M ⊆ card (M +^ N) := CARD_1.th11 h1
  have hs2 : card N ⊆ card (M +^ N) := CARD_1.th11 h2
  rw [card_cardinal_eq hM] at hs1; rw [card_cardinal_eq hN] at hs2
  exact ⟨hs1, hs2⟩

/-- `CARD_2:95`: `N ≠ ∅ → M ⊆ M *` N ∧ M ⊆ N *` M`. -/
theorem th95 {M N : TarskiSet.{u}} (hM : isCardinal M) (hN : isCardinal N) (hN0 : N ≠ ∅) :
    M ⊆ cardMul M N ∧ M ⊆ cardMul N M := by
  have h1N : CARD_1.num1 ⊆ N := (th68 hN).mp (ORDINAL3.th8 (cardinal_isOrdinal hN) hN0)
  have h1 : M ⊆ cardMul M N := by
    have hs := (th90 hM hN (Or.inr (Or.inr (Or.inr ⟨fun _ h => h, h1N⟩)))).1
    rwa [th21 hM] at hs
  exact ⟨h1, by rw [cardMul_comm N M]; exact h1⟩

/-- `CARD_2:96` (`Th96`): `K ∈ L ∧ M ∈ N → K +` M ∈ L +` N ∧ M +` K ∈ L +` N`. -/
theorem th96 {K L M N : TarskiSet.{u}}
    (hK : isCardinal K) (hL : isCardinal L) (hM : isCardinal M) (hN : isCardinal N)
    (hKL : K ∈ L) (hMN : M ∈ N) :
    cardAdd K M ∈ cardAdd L N ∧ cardAdd M K ∈ cardAdd L N := by
  have haux : ∀ K L M N : TarskiSet.{u},
      isCardinal K → isCardinal L → isCardinal M → isCardinal N →
      K ∈ L → M ∈ N → L ⊆ N → cardAdd K M ∈ cardAdd L N := fun K L M N hK hL hM hN hKL hMN hLN => by
    by_cases hNfin : FINSET_1.isFinite N
    · have hLfin : FINSET_1.isFinite L := FINSET_1.th1 hLN hNfin
      have hKfin : FINSET_1.isFinite K := CARD_3.th92 hL hLfin (Or.inr hKL)
      have hMfin : FINSET_1.isFinite M := CARD_3.th92 hN hNfin (Or.inr hMN)
      have hnK := finite_card_isNatural hKfin
      have hnL := finite_card_isNatural hLfin
      have hnM := finite_card_isNatural hMfin
      have hnN := finite_card_isNatural hNfin
      rw [card_cardinal_eq hK] at hnK; rw [card_cardinal_eq hL] at hnL
      rw [card_cardinal_eq hM] at hnM; rw [card_cardinal_eq hN] at hnN
      have h1 : K <ᵉ L := by rw [← NAT_1.th41 hnK hnL, nat_card_eq hnK, nat_card_eq hnL]; exact hKL
      have h2 : M <ᵉ N := by rw [← NAT_1.th41 hnM hnN, nat_card_eq hnM, nat_card_eq hnN]; exact hMN
      have hlt : K +ᶜ M <ᵉ L +ᶜ N :=
        XREAL_1.th8 (nat_isReal hnK) (nat_isReal hnL) (nat_isReal hnM) (nat_isReal hnN) h1 h2.1
      have hmem : K +ᶜ M ∈ L +ᶜ N := by
        rw [← nat_card_eq (NAT_1.add_isNatural hnK hnM), ← nat_card_eq (NAT_1.add_isNatural hnL hnN)]
        exact (NAT_1.th41 (NAT_1.add_isNatural hnK hnM) (NAT_1.add_isNatural hnL hnN)).mpr hlt
      rw [← nat_card_eq hnK, ← nat_card_eq hnM, ← th38 hnK hnM, nat_card_eq (NAT_1.add_isNatural hnK hnM),
          ← nat_card_eq hnL, ← nat_card_eq hnN, ← th38 hnL hnN, nat_card_eq (NAT_1.add_isNatural hnL hnN)]
      exact hmem
    · rw [(th76 hN hL hNfin (Or.inl hLN)).2]
      have hKN : K ∈ N := hLN K hKL
      have hmax : K ⊆ M ∨ M ⊆ K :=
        (ORDINAL1.th16 (cardinal_isOrdinal hK) (cardinal_isOrdinal hM)).elim Or.inl
          fun h => Or.inr ((cardinal_isOrdinal hK).1 M h)
      rcases hmax with hKM | hMK
      · by_cases hMfin : FINSET_1.isFinite M
        · have hKfin : FINSET_1.isFinite K := FINSET_1.th1 hKM hMfin
          have hfin : FINSET_1.isFinite (cardAdd K M) := th80 hK hM hKfin hMfin
          exact Classical.byContradiction fun hnot => by
            have hle : N ⊆ cardAdd K M :=
              (ORDINAL1.th16 (cardinal_isOrdinal hN) (cardinal_isOrdinal (cardAdd_isCardinal K M))).resolve_right hnot
            exact hNfin (FINSET_1.th1 hle hfin)
        · rw [(th76 hM hK hMfin (Or.inl hKM)).2]; exact hMN
      · by_cases hKfin : FINSET_1.isFinite K
        · have hMfin : FINSET_1.isFinite M := FINSET_1.th1 hMK hKfin
          have hfin : FINSET_1.isFinite (cardAdd K M) := th80 hK hM hKfin hMfin
          exact Classical.byContradiction fun hnot => by
            have hle : N ⊆ cardAdd K M :=
              (ORDINAL1.th16 (cardinal_isOrdinal hN) (cardinal_isOrdinal (cardAdd_isCardinal K M))).resolve_right hnot
            exact hNfin (FINSET_1.th1 hle hfin)
        · rw [(th76 hK hM hKfin (Or.inl hMK)).1]; exact hKN
  have h1 : cardAdd K M ∈ cardAdd L N := by
    rcases ORDINAL1.th16 (cardinal_isOrdinal hL) (cardinal_isOrdinal hN) with hLN | hNL
    · exact haux K L M N hK hL hM hN hKL hMN hLN
    · rw [cardAdd_comm hK hM, cardAdd_comm hL hN]
      exact haux M N K L hM hN hK hL hMN hKL ((cardinal_isOrdinal hL).1 N hNL)
  exact ⟨h1, by rw [cardAdd_comm hM hK]; exact h1⟩

/-- `CARD_2:97`: `K +` M ∈ K +` N → M ∈ N`. -/
theorem th97 {K M N : TarskiSet.{u}}
    (hK : isCardinal K) (hM : isCardinal M) (hN : isCardinal N)
    (h : cardAdd K M ∈ cardAdd K N) : M ∈ N :=
  Classical.byContradiction fun hnot => by
    have hNM : N ⊆ M := (ORDINAL1.th16 (cardinal_isOrdinal hN) (cardinal_isOrdinal hM)).resolve_right hnot
    have hsub : cardAdd K N ⊆ cardAdd K M := (th84 hK hN hM (Or.inr hNM)).1
    exact ORDINAL1.th5 (hsub _ h) (fun _ hx => hx)

/-- `CARD_2:98`: `card X +` card Y = card X ∧ card Y ∈ card X → card (X \ Y) = card X`. -/
theorem th98 {X Y : TarskiSet.{u}}
    (hadd : cardAdd (card X) (card Y) = card X) (hlt : card Y ∈ card X) :
    card (X \ Y) = card X := by
  have hsub : card (X \ Y) ⊆ card X := CARD_1.th11 XBOOLE_1.th36
  have hne : ¬ card (X \ Y) ∈ card X := fun hmem => by
    have hun : X ⊆ (X \ Y) ∪ Y := fun z hz => by
      rw [XBOOLE_0.def3]
      by_cases hzY : z ∈ Y
      · exact Or.inr hzY
      · exact Or.inl ((XBOOLE_0.def5 _ _ _).mpr ⟨hz, hzY⟩)
    have h1 : card X ⊆ card ((X \ Y) ∪ Y) := CARD_1.th11 hun
    have h2 : card ((X \ Y) ∪ Y) ⊆ cardAdd (card (X \ Y)) (card Y) := th34 (X \ Y) Y
    have h3 : cardAdd (card (X \ Y)) (card Y) ∈ cardAdd (card X) (card X) :=
      (th96 (card_isCardinal (X \ Y)) (card_isCardinal X) (card_isCardinal Y) (card_isCardinal X) hmem hlt).1
    have hinf : ¬ FINSET_1.isFinite (card X) := fun hfin => by
      have hfinY : FINSET_1.isFinite (card Y) := CARD_3.th92 (card_isCardinal X) hfin (Or.inr hlt)
      have hnX := finite_card_isNatural hfin
      have hnY := finite_card_isNatural hfinY
      rw [card_cardinal_eq (card_isCardinal X)] at hnX
      rw [card_cardinal_eq (card_isCardinal Y)] at hnY
      have hEq : card X +ᶜ card Y = card X := by
        rw [← nat_card_eq (NAT_1.add_isNatural hnX hnY), th38 hnX hnY,
            nat_card_eq hnX, nat_card_eq hnY, hadd]
      have hY0 : card Y = ∅ := XCMPLX_1.th3 (nat_isComplex hnX) (nat_isComplex hnY) hEq.symm
      rw [hY0] at hlt
      -- if card Y = 0, then Y = ∅, so X  Y = X, contradicting hmem : card (X  Y) ∈ card X
      have hYemp : Y = ∅ := (card_eq_zero_iff Y).mp hY0
      have hdiff0 : X \ ∅ = X := XBOOLE_0.def10.mpr
        ⟨XBOOLE_1.th36, fun z hz => (XBOOLE_0.def5 _ _ _).mpr ⟨hz, fun h => XBOOLE_0.emptySet_empty ⟨z, h⟩⟩⟩
      rw [hYemp, hdiff0] at hmem
      exact ORDINAL1.th5 hmem (fun _ hx => hx)
    rw [th75 (card_isCardinal X) hinf] at h3
    exact ORDINAL1.th5 ((XBOOLE_1.th1 h1 h2) _ h3) (fun _ hx => hx)
  rcases ORDINAL1.th16 (cardinal_isOrdinal (card_isCardinal X)) (cardinal_isOrdinal (card_isCardinal (X \ Y))) with h | h
  · exact XBOOLE_0.def10.mpr ⟨hsub, h⟩
  · exact (hne h).elim

/-- `CARD_2:99`: `K *` M ∈ K *` N → M ∈ N`. -/
theorem th99 {K M N : TarskiSet.{u}}
    (hK : isCardinal K) (hM : isCardinal M) (hN : isCardinal N)
    (h : cardMul K M ∈ cardMul K N) : M ∈ N :=
  Classical.byContradiction fun hnot => by
    have hNM : N ⊆ M := (ORDINAL1.th16 (cardinal_isOrdinal hN) (cardinal_isOrdinal hM)).resolve_right hnot
    have hsub : cardMul K N ⊆ cardMul K M := (th91 hK hM (Or.inr hNM)).1
    exact ORDINAL1.th5 (hsub _ h) (fun _ hx => hx)

/-- `CARD_2:100`: `X, Y` countable `→ X \+\ Y` is countable. -/
theorem th100 {X Y : TarskiSet.{u}}
    (hX : CARD_3.isCountable X) (hY : CARD_3.isCountable Y) :
    CARD_3.isCountable (XBOOLE_0.symmdiff X Y) := by
  have hun : CARD_3.isCountable (X ∪ Y) := th85 hX hY
  have hsub : XBOOLE_0.symmdiff X Y ⊆ X ∪ Y := fun z hz => by
    rw [XBOOLE_0.def3]
    rcases (XBOOLE_0.def3 _ _ _).mp hz with h1 | h2
    · exact Or.inl ((XBOOLE_0.def5 _ _ _).mp h1).1
    · exact Or.inr ((XBOOLE_0.def5 _ _ _).mp h2).1
  exact XBOOLE_1.th1 (CARD_1.th11 hsub) hun

/-- `CARD_2` registration: `cluster Union f -> finite` for `f : Function of A, Fin B` with `A` finite. -/
theorem Union_Fin_isFinite {A B f : TarskiSet.{u}}
    (hA : FINSET_1.isFinite A)
    (hf : FUNCT_2.isFunctionOf f A (FINSUB_1.Fin B)) :
    FINSET_1.isFinite (CARD_3.Union f) := by
  have hfun : FUNCT_1.isFunction f := hf.1.1
  have hrel : f ⊆ ZFMISC_1.product A (FINSUB_1.Fin B) := hf.1.2
  have hdom_sub : RELAT_1.dom f ⊆ A := fun x hx => by
    obtain ⟨y, hy⟩ := (RELAT_1.dom_iff f x).mp hx
    exact ((ZFMISC_1.th87).mp (hrel _ hy)).1
  have hrng_sub : RELAT_1.rng f ⊆ FINSUB_1.Fin B := fun y hy => by
    obtain ⟨x, hx⟩ := (RELAT_1.rng_iff f y).mp hy
    exact ((ZFMISC_1.th87).mp (hrel _ hx)).2
  refine th88 hfun (FINSET_1.th1 hdom_sub hA) fun x hx => ?_
  have hfx : FUNCT_1.apply f x ∈ FINSUB_1.Fin B :=
    hrng_sub _ ((FUNCT_1.def3 hfun.2).mpr ⟨x, hx, rfl⟩)
  exact ((FINSUB_1.def5 B _).mp hfx).2

/-- `CARD_2` registration: `cluster product f -> finite` for finite finite-yielding `f`. -/
theorem product_isFinite {f : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hfin : FINSET_1.isFinite f)
    (hfy : ∀ x, x ∈ RELAT_1.dom f → FINSET_1.isFinite (FUNCT_1.apply f x)) :
    FINSET_1.isFinite (CARD_3.product f) := by
  have hdom : FINSET_1.isFinite (RELAT_1.dom f) := (FINSET_1.th10 hf).mpr hfin
  have hU : FINSET_1.isFinite (CARD_3.Union f) := th88 hf hdom hfy
  have hsub : CARD_3.product f ⊆ FUNCT_2.Funcs (RELAT_1.dom f) (CARD_3.Union f) := fun g hg => by
    obtain ⟨g', hg', hgeq, hdg, hvg⟩ := (CARD_3.def5 hf g).mp hg
    rw [hgeq]
    refine (FUNCT_2.def2 (RELAT_1.dom f) (CARD_3.Union f) g').mpr ⟨g', hg', rfl, hdg, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hg'.2).mp hy
    have hxf : x ∈ RELAT_1.dom f := hdg ▸ hx
    exact (TARSKI.def4 _ _).mpr ⟨FUNCT_1.apply f x, hvg x hxf, (FUNCT_1.def3 hf.2).mpr ⟨x, hxf, rfl⟩⟩
  exact FINSET_1.th1 hsub (FRAENKEL.th6 hdom hU)

/-- `CARD_2:101`: Infinite pigeonhole principle: if `dom F` is infinite and `rng F` is finite,
then some fiber `F"{x}` (`x ∈ rng F`) is infinite. -/
theorem th101 {F : TarskiSet.{u}} (hF : FUNCT_1.isFunction F)
    (hdom : ¬ FINSET_1.isFinite (RELAT_1.dom F))
    (hrng : FINSET_1.isFinite (RELAT_1.rng F)) :
    ∃ x, x ∈ RELAT_1.rng F ∧ ¬ FINSET_1.isFinite (RELAT_1.invimage F (TARSKI.singleton x)) :=
  Classical.byContradiction fun hnot => by
    have hall : ∀ x, x ∈ RELAT_1.rng F → FINSET_1.isFinite (RELAT_1.invimage F (TARSKI.singleton x)) :=
      fun x hx => Classical.byContradiction fun hinf => hnot ⟨x, hx, hinf⟩
    -- Build the family G on rng F sending x ↦ F"{x}; then dom F = Union G is finite!
    obtain ⟨G, hG, hGdom, hGval⟩ :=
      FUNCT_1.sch_Lambda (RELAT_1.rng F) (fun x => RELAT_1.invimage F (TARSKI.singleton x))
    have hUfin : FINSET_1.isFinite (CARD_3.Union G) :=
      th88 hG (hGdom.symm ▸ hrng) fun x hx => by
        rw [hGval x (hGdom ▸ hx)]; exact hall x (hGdom ▸ hx)
    have hsub : RELAT_1.dom F ⊆ CARD_3.Union G := fun y hy => by
      have hfy : FUNCT_1.apply F y ∈ RELAT_1.rng F := (FUNCT_1.def3 hF.2).mpr ⟨y, hy, rfl⟩
      refine (TARSKI.def4 _ _).mpr ⟨RELAT_1.invimage F (TARSKI.singleton (FUNCT_1.apply F y)), ?_, ?_⟩
      · exact (RELAT_1.def14 F (TARSKI.singleton (FUNCT_1.apply F y)) y).mpr
          ⟨FUNCT_1.apply F y, FUNCT_1.def2.1 hy, (TARSKI.def1 _ _).mpr rfl⟩
      · refine (FUNCT_1.def3 hG.2).mpr ⟨FUNCT_1.apply F y, hGdom.symm ▸ hfy, ?_⟩
        exact (hGval _ hfy).symm
    exact hdom (FINSET_1.th1 hsub hUfin)

end CARD_2
