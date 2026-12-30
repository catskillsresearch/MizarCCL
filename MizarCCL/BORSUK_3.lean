module

public import MizarCCL.TARSKI
public import MizarCCL.AXIOMS
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.FINSET_1
public import MizarCCL.PBOOLE
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.CONNSP_2
public import MizarCCL.COMPTS_1
public import MizarCCL.BORSUK_1
public import MizarCCL.T_0TOPSP
public import MizarCCL.TOPMETR
public import MizarCCL.TOPGRP_1

@[expose] public section

/-
Copyright (c) 1999-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/

/-!
# BORSUK_3 — Properties of the Product of Compact Topological Spaces

1–1 translation of MML `borsuk_3.miz` (Adam Grabowski, 1999).

Covers:
- `Th1`–`Th3`, `Lm1`–`Lm2`, and cluster/redefinition registrations: product carrier,
  constant map `Y --> x` into `X|{x}`, reflexivity/symmetry/transitivity of
  `are_homeomorphic`, empty subspaces and compactness of empty spaces.
- `Th4`–`Th9`: `pr1(Y, {x})` and `pr2({x}, Y)` are bijective homeomorphisms
  `[:Y, X|{x}:] ≅ Y` and `[:X|{x}, Y:] ≅ Y` with explicit inverses `<:id Y, Y --> x:>`
  and `<:Y --> x, id Y:>`.
- `Th10`–`Th12`: Tube Lemma consequences (open-rectangle choice function `ManySortedSet`
  on `Y`, openness of `{x ∈ X | [:Y, {x}:] ⊆ G}`).
- `Th13`–`Th16`, `Lm3`–`Lm4`: homeomorphism invariance of compactness, product subspace
  theorem `[:Y, XV:] is SubSpace of [:Y, X:]`, and compactness of `[:Y, {x}:]` and
  `[:Y, X|{x}:]`.
- `Th17`–`Th20`, `Lm5`, and product compactness cluster: compactness of `[:T1, T2:]`
  for compact topological spaces `T1, T2`.
- `Lm6`, `Th21`–`Th23`, and subspace/compact-subset clusters: product of subspaces
  `[:XV, YV:] is SubSpace of [:X, Y:]`, `[:Y|W, X|V:] = [:Y, X:]|[:W, V:]`, and
  compactness of `[:S1, S2:]` for compact subsets `S1, S2`.
-/

namespace BORSUK_3

/-! ## Preliminaries (`Th1`–`Th3`, `Lm1`–`Lm2`, registrations) -/

/-- `BORSUK_3:1` — `[#][:S, T:] = [:[#]S, [#]T:]`. -/
theorem th1 (S T : PRE_TOPC.TopStruct.{u}) :
    (BORSUK_1.prodTop S T).carrier = ZFMISC_1.product S.carrier T.carrier := rfl

/-- `BORSUK_3:2` — `Y --> x` is a continuous function from `Y` to `X|{x}`. -/
theorem th2 {X Y : PRE_TOPC.TopStruct.{u}} {x : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hx : x ∈ X.carrier) :
    FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo Y.carrier x) Y.carrier
      (PRE_TOPC.restrictTop X (TARSKI.singleton x)).carrier ∧
    PRE_TOPC.isContinuous Y (PRE_TOPC.restrictTop X (TARSKI.singleton x))
      (FUNCOP_1.mapsTo Y.carrier x) := by
  have hsub : TARSKI.singleton x ⊆ X.carrier := fun z hz => by
    rw [(TARSKI.def1 x z).mp hz]; exact hx
  have hcar : (PRE_TOPC.restrictTop X (TARSKI.singleton x)).carrier = TARSKI.singleton x :=
    PRE_TOPC.restrictTop_carrier X (TARSKI.singleton x)
  have hfnX : FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo Y.carrier x) Y.carrier X.carrier := by
    refine FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction Y.carrier x)
      ((FUNCOP_1.th13 Y.carrier x).1) ?_
    intro y hy
    rcases (RELAT_1.rng_iff _ y).mp hy with ⟨a, ha⟩
    have haD : a ∈ Y.carrier := by
      rw [← (FUNCOP_1.th13 Y.carrier x).1]; exact (RELAT_1.dom_iff _ a).mpr ⟨y, ha⟩
    have hyeq : y = x := by
      have := ((FUNCT_1.th1 (FUNCOP_1.mapsTo_isFunction Y.carrier x).2).mp ha).2
      rw [FUNCOP_1.th7 haD] at this; exact this
    rw [hyeq]; exact hx
  have hrng : RELAT_1.rng (FUNCOP_1.mapsTo Y.carrier x) ⊆ TARSKI.singleton x := by
    intro y hy
    rcases (RELAT_1.rng_iff _ y).mp hy with ⟨a, ha⟩
    have haD : a ∈ Y.carrier := by
      rw [← (FUNCOP_1.th13 Y.carrier x).1]; exact (RELAT_1.dom_iff _ a).mpr ⟨y, ha⟩
    have hyeq : y = x := by
      have := ((FUNCT_1.th1 (FUNCOP_1.mapsTo_isFunction Y.carrier x).2).mp ha).2
      rw [FUNCOP_1.th7 haD] at this; exact this
    rw [hyeq]; exact (TARSKI.def1 x x).mpr rfl
  have hfnZ : FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo Y.carrier x) Y.carrier
      (PRE_TOPC.restrictTop X (TARSKI.singleton x)).carrier := by
    rw [hcar]
    exact FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction Y.carrier x)
      ((FUNCOP_1.th13 Y.carrier x).1) hrng
  have hcontX : PRE_TOPC.isContinuous Y X (FUNCOP_1.mapsTo Y.carrier x) := by
    intro P hPX _
    have hfn := FUNCOP_1.mapsTo_isFunction Y.carrier x
    have hdom := (FUNCOP_1.th13 Y.carrier x).1
    by_cases hxP : x ∈ P
    · have hpre : RELAT_1.invimage (FUNCOP_1.mapsTo Y.carrier x) P = Y.carrier := by
        apply XBOOLE_0.eq_iff_subset.mpr
        refine ⟨fun a ha => ?_, fun a ha => ?_⟩
        · rcases (RELAT_1.th131).mp ha with ⟨y, _, hay, _⟩
          rw [← hdom]; exact (RELAT_1.dom_iff _ a).mpr ⟨y, hay⟩
        · have hpair : TARSKI.pair a x ∈ FUNCOP_1.mapsTo Y.carrier x :=
            (FUNCT_1.th1 hfn.2).mpr ⟨hdom.symm ▸ ha, (FUNCOP_1.th7 ha).symm⟩
          exact (RELAT_1.th131).mpr ⟨x, (RELAT_1.rng_iff _ x).mpr ⟨a, hpair⟩, hpair, hxP⟩
      rw [hpre]
      exact PRE_TOPC.wholeSubset_isClosed hY
    · have hpre : RELAT_1.invimage (FUNCOP_1.mapsTo Y.carrier x) P = ∅ := by
        apply XBOOLE_0.eq_iff_subset.mpr
        refine ⟨fun a ha => ?_, fun _ h => False.elim ((XBOOLE_0.empty_iff _).mp h)⟩
        rcases (RELAT_1.th131).mp ha with ⟨y, _, hay, hyP⟩
        have haD : a ∈ Y.carrier := hdom ▸ (RELAT_1.dom_iff _ a).mpr ⟨y, hay⟩
        have hyeq : y = x := by
          have := ((FUNCT_1.th1 hfn.2).mp hay).2
          rw [FUNCOP_1.th7 haD] at this; exact this
        exact absurd (hyeq ▸ hyP) hxP
      rw [hpre]
      exact PRE_TOPC.emptySubset_isClosed hY
  have _ := hX
  exact ⟨hfnZ, TOPMETR.th6 hsub hfnX hrng hcontX⟩

/-- Cluster registration: `id T` is a homeomorphism. -/
theorem id_isHomeomorphism (T : PRE_TOPC.TopStruct.{u}) :
    TOPS_2.isHomeomorphism T T (RELAT_1.id T.carrier) :=
  TOPGRP_1.th20 T

/-- `BORSUK_3:Lm1` & reflexivity redefinition: `S, S are_homeomorphic`. -/
theorem lm1 (S : PRE_TOPC.TopStruct.{u}) : T_0TOPSP.areHomeomorphic S S :=
  ⟨RELAT_1.id S.carrier, id_isHomeomorphism S⟩

/-- `BORSUK_3:Lm2` & symmetry redefinition: `S, T are_homeomorphic → T, S are_homeomorphic`. -/
theorem lm2 {S T : PRE_TOPC.TopStruct.{u}} (h : T_0TOPSP.areHomeomorphic S T) :
    T_0TOPSP.areHomeomorphic T S := by
  rcases h with ⟨f, hf⟩
  exact ⟨FUNCT_1.inv f, TOPS_2.th56 hf⟩

/-- `BORSUK_3:3` — Transitivity of `are_homeomorphic`. -/
theorem th3 {S T V : PRE_TOPC.TopStruct.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hST : T_0TOPSP.areHomeomorphic S T) (hTV : T_0TOPSP.areHomeomorphic T V) :
    T_0TOPSP.areHomeomorphic S V := by
  rcases hST with ⟨f, hf⟩
  rcases hTV with ⟨g, hg⟩
  exact ⟨RELAT_1.comp f g, TOPS_2.th57 hSne hTne hf hg⟩

/-- Cluster registration: `T | P` is empty when `P` is empty. -/
theorem restrictTop_empty_isEmpty (T : PRE_TOPC.TopStruct.{u}) {P : TarskiSet.{u}}
    (hP : P = (∅ : TarskiSet.{u})) :
    STRUCT_0.isEmpty (PRE_TOPC.restrictTop T P).toOneSorted := by
  change (PRE_TOPC.restrictTop T P).carrier = ∅
  rw [PRE_TOPC.restrictTop_carrier, hP]

/-- Cluster registration: every empty `TopStruct` is compact. -/
theorem empty_isCompact {T : PRE_TOPC.TopStruct.{u}}
    (hT : STRUCT_0.isEmpty T.toOneSorted) :
    COMPTS_1.isCompact T := by
  intro F _ _ _
  refine ⟨∅, fun _ h => False.elim ((XBOOLE_0.empty_iff _).mp h),
    fun _ h => False.elim ((XBOOLE_0.empty_iff _).mp h), ?_, FINSET_1.empty_isFinite⟩
  change T.carrier ⊆ TARSKI.union ∅
  rw [hT]
  exact fun _ h => False.elim ((XBOOLE_0.empty_iff _).mp h)

/-! ## Projections on `[:Y, X|{x}:]` and `[:X|{x}, Y:]` (`Th4`–`Th9`) -/

/-- `BORSUK_3:4` — `pr1(Y.carrier, {x})` is one-to-one. -/
theorem th4 {_X Y : PRE_TOPC.TopStruct.{u}} {x : TarskiSet.{u}} :
    FUNCT_1.isOneToOne (FUNCT_3.pr1 Y.carrier (TARSKI.singleton x)) := by
  intro p1 p2 hp1 hp2 heq
  rw [FUNCT_3.pr1_dom] at hp1 hp2
  rcases (ZFMISC_1.def2 _ _ p1).mp hp1 with ⟨y1, x1, hy1, hx1, rfl⟩
  rcases (ZFMISC_1.def2 _ _ p2).mp hp2 with ⟨y2, x2, hy2, hx2, rfl⟩
  have hx1' : x1 = x := (TARSKI.def1 x x1).mp hx1
  have hx2' : x2 = x := (TARSKI.def1 x x2).mp hx2
  have h1 : FUNCT_1.apply (FUNCT_3.pr1 Y.carrier (TARSKI.singleton x)) (TARSKI.pair y1 x1) = y1 :=
    FUNCT_3.def4 hy1 hx1
  have h2 : FUNCT_1.apply (FUNCT_3.pr1 Y.carrier (TARSKI.singleton x)) (TARSKI.pair y2 x2) = y2 :=
    FUNCT_3.def4 hy2 hx2
  rw [h1, h2] at heq
  rw [heq, hx1', hx2']

/-- `BORSUK_3:5` — `pr2({x}, Y.carrier)` is one-to-one. -/
theorem th5 {_X Y : PRE_TOPC.TopStruct.{u}} {x : TarskiSet.{u}} :
    FUNCT_1.isOneToOne (FUNCT_3.pr2 (TARSKI.singleton x) Y.carrier) := by
  intro p1 p2 hp1 hp2 heq
  rw [FUNCT_3.pr2_dom] at hp1 hp2
  rcases (ZFMISC_1.def2 _ _ p1).mp hp1 with ⟨x1, y1, hx1, hy1, rfl⟩
  rcases (ZFMISC_1.def2 _ _ p2).mp hp2 with ⟨x2, y2, hx2, hy2, rfl⟩
  have hx1' : x1 = x := (TARSKI.def1 x x1).mp hx1
  have hx2' : x2 = x := (TARSKI.def1 x x2).mp hx2
  have h1 : FUNCT_1.apply (FUNCT_3.pr2 (TARSKI.singleton x) Y.carrier) (TARSKI.pair x1 y1) = y1 :=
    FUNCT_3.def5 hx1 hy1
  have h2 : FUNCT_1.apply (FUNCT_3.pr2 (TARSKI.singleton x) Y.carrier) (TARSKI.pair x2 y2) = y2 :=
    FUNCT_3.def5 hx2 hy2
  rw [h1, h2] at heq
  rw [heq, hx1', hx2']

/-- Helper: range of `pr1(Y, {x})` is `Y`. -/
private theorem pr1_singleton_rng (Y x : TarskiSet.{u}) :
    RELAT_1.rng (FUNCT_3.pr1 Y (TARSKI.singleton x)) = Y := by
  have hfn := FUNCT_3.pr1_isFunction Y (TARSKI.singleton x)
  have hdom := FUNCT_3.pr1_dom Y (TARSKI.singleton x)
  apply XBOOLE_0.eq_iff_subset.mpr
  constructor
  · intro y hy
    rcases (RELAT_1.rng_iff _ y).mp hy with ⟨p, hp⟩
    have hpD : p ∈ ZFMISC_1.product Y (TARSKI.singleton x) :=
      hdom ▸ (RELAT_1.dom_iff _ p).mpr ⟨y, hp⟩
    rcases (ZFMISC_1.def2 _ _ p).mp hpD with ⟨a, b, ha, hb, rfl⟩
    have hyeq : y = a := by
      have := ((FUNCT_1.th1 hfn.2).mp hp).2
      exact this.trans (FUNCT_3.def4 ha hb)
    rw [hyeq]; exact ha
  · intro y hy
    have hpx : TARSKI.pair y x ∈ RELAT_1.dom (FUNCT_3.pr1 Y (TARSKI.singleton x)) :=
      hdom.symm ▸ ZFMISC_1.th87.mpr ⟨hy, (TARSKI.def1 x x).mpr rfl⟩
    refine (RELAT_1.rng_iff _ y).mpr ⟨TARSKI.pair y x, ?_⟩
    exact (FUNCT_1.th1 hfn.2).mpr ⟨hpx, (FUNCT_3.def4 hy ((TARSKI.def1 x x).mpr rfl)).symm⟩

/-- Helper: range of `pr2({x}, Y)` is `Y`. -/
private theorem pr2_singleton_rng (x Y : TarskiSet.{u}) :
    RELAT_1.rng (FUNCT_3.pr2 (TARSKI.singleton x) Y) = Y := by
  have hfn := FUNCT_3.pr2_isFunction (TARSKI.singleton x) Y
  have hdom := FUNCT_3.pr2_dom (TARSKI.singleton x) Y
  apply XBOOLE_0.eq_iff_subset.mpr
  constructor
  · intro y hy
    rcases (RELAT_1.rng_iff _ y).mp hy with ⟨p, hp⟩
    have hpD : p ∈ ZFMISC_1.product (TARSKI.singleton x) Y :=
      hdom ▸ (RELAT_1.dom_iff _ p).mpr ⟨y, hp⟩
    rcases (ZFMISC_1.def2 _ _ p).mp hpD with ⟨a, b, ha, hb, rfl⟩
    have hyeq : y = b := by
      have := ((FUNCT_1.th1 hfn.2).mp hp).2
      exact this.trans (FUNCT_3.def5 ha hb)
    rw [hyeq]; exact hb
  · intro y hy
    have hpx : TARSKI.pair x y ∈ RELAT_1.dom (FUNCT_3.pr2 (TARSKI.singleton x) Y) :=
      hdom.symm ▸ ZFMISC_1.th87.mpr ⟨(TARSKI.def1 x x).mpr rfl, hy⟩
    refine (RELAT_1.rng_iff _ y).mpr ⟨TARSKI.pair x y, ?_⟩
    exact (FUNCT_1.th1 hfn.2).mpr ⟨hpx, (FUNCT_3.def5 ((TARSKI.def1 x x).mpr rfl) hy).symm⟩

/-- `BORSUK_3:6` — `(pr1(Y, {x}))" = <:id Y, Y --> x:>`. -/
theorem th6 {_X Y : PRE_TOPC.TopStruct.{u}} {x : TarskiSet.{u}} :
    FUNCT_1.inv (FUNCT_3.pr1 Y.carrier (TARSKI.singleton x)) =
      FUNCT_3.complex (RELAT_1.id Y.carrier) (FUNCOP_1.mapsTo Y.carrier x) := by
  let f := FUNCT_3.pr1 Y.carrier (TARSKI.singleton x)
  let g := FUNCT_3.complex (RELAT_1.id Y.carrier) (FUNCOP_1.mapsTo Y.carrier x)
  have hffn := FUNCT_3.pr1_isFunction Y.carrier (TARSKI.singleton x)
  have hfinj : FUNCT_1.isOneToOne f := th4 (_X := _X) (Y := Y) (x := x)
  have hinv_fn := FUNCT_1.inv_isFunction hffn hfinj
  have hg_fn := FUNCT_3.complex_isFunction (RELAT_1.id Y.carrier) (FUNCOP_1.mapsTo Y.carrier x)
  have hinv_dom : RELAT_1.dom (FUNCT_1.inv f) = Y.carrier := by
    rw [← (FUNCT_1.th33 hfinj).1, pr1_singleton_rng]
  have hg_dom : RELAT_1.dom g = Y.carrier := by
    rw [FUNCT_3.complex_dom, RELAT_1.th45.1, (FUNCOP_1.th13 Y.carrier x).1, XBOOLE_0.eq_iff_subset.mpr ⟨fun _ h => ((XBOOLE_0.def4 _ _ _).mp h).1, fun _ h => (XBOOLE_0.def4 _ _ _).mpr ⟨h, h⟩⟩]
  apply FUNCT_1.th2 hinv_fn hg_fn (hinv_dom.trans hg_dom.symm)
  intro y hy
  have hyY : y ∈ Y.carrier := hinv_dom ▸ hy
  have hx1 : x ∈ TARSKI.singleton x := (TARSKI.def1 x x).mpr rfl
  have hpxD : TARSKI.pair y x ∈ RELAT_1.dom f :=
    (FUNCT_3.pr1_dom Y.carrier (TARSKI.singleton x)).symm ▸ ZFMISC_1.th87.mpr ⟨hyY, hx1⟩
  have hfpx : FUNCT_1.apply f (TARSKI.pair y x) = y := FUNCT_3.def4 hyY hx1
  have hinv_val : FUNCT_1.apply (FUNCT_1.inv f) y = TARSKI.pair y x := by
    have h34 := (FUNCT_1.th34 hffn hfinj hpxD).1
    rwa [hfpx] at h34
  have hg_val : FUNCT_1.apply g y = TARSKI.pair y x := by
    rw [FUNCT_3.def7 (hg_dom.symm ▸ hyY), FUNCT_1.th18 (X := Y.carrier) hyY, FUNCOP_1.th7 hyY]
  exact hinv_val.trans hg_val.symm

/-- `BORSUK_3:7` — `(pr2({x}, Y))" = <:Y --> x, id Y:>`. -/
theorem th7 {_X Y : PRE_TOPC.TopStruct.{u}} {x : TarskiSet.{u}} :
    FUNCT_1.inv (FUNCT_3.pr2 (TARSKI.singleton x) Y.carrier) =
      FUNCT_3.complex (FUNCOP_1.mapsTo Y.carrier x) (RELAT_1.id Y.carrier) := by
  let f := FUNCT_3.pr2 (TARSKI.singleton x) Y.carrier
  let g := FUNCT_3.complex (FUNCOP_1.mapsTo Y.carrier x) (RELAT_1.id Y.carrier)
  have hffn := FUNCT_3.pr2_isFunction (TARSKI.singleton x) Y.carrier
  have hfinj : FUNCT_1.isOneToOne f := th5 (_X := _X) (Y := Y) (x := x)
  have hinv_fn := FUNCT_1.inv_isFunction hffn hfinj
  have hg_fn := FUNCT_3.complex_isFunction (FUNCOP_1.mapsTo Y.carrier x) (RELAT_1.id Y.carrier)
  have hinv_dom : RELAT_1.dom (FUNCT_1.inv f) = Y.carrier := by
    rw [← (FUNCT_1.th33 hfinj).1, pr2_singleton_rng]
  have hg_dom : RELAT_1.dom g = Y.carrier := by
    rw [FUNCT_3.complex_dom, (FUNCOP_1.th13 Y.carrier x).1, RELAT_1.th45.1, XBOOLE_0.eq_iff_subset.mpr ⟨fun _ h => ((XBOOLE_0.def4 _ _ _).mp h).1, fun _ h => (XBOOLE_0.def4 _ _ _).mpr ⟨h, h⟩⟩]
  apply FUNCT_1.th2 hinv_fn hg_fn (hinv_dom.trans hg_dom.symm)
  intro y hy
  have hyY : y ∈ Y.carrier := hinv_dom ▸ hy
  have hx1 : x ∈ TARSKI.singleton x := (TARSKI.def1 x x).mpr rfl
  have hpxD : TARSKI.pair x y ∈ RELAT_1.dom f :=
    (FUNCT_3.pr2_dom (TARSKI.singleton x) Y.carrier).symm ▸ ZFMISC_1.th87.mpr ⟨hx1, hyY⟩
  have hfpx : FUNCT_1.apply f (TARSKI.pair x y) = y := FUNCT_3.def5 hx1 hyY
  have hinv_val : FUNCT_1.apply (FUNCT_1.inv f) y = TARSKI.pair x y := by
    have h34 := (FUNCT_1.th34 hffn hfinj hpxD).1
    rwa [hfpx] at h34
  have hg_val : FUNCT_1.apply g y = TARSKI.pair x y := by
    rw [FUNCT_3.def7 (hg_dom.symm ▸ hyY), FUNCOP_1.th7 hyY, FUNCT_1.th18 (X := Y.carrier) hyY]
  exact hinv_val.trans hg_val.symm

/-- Helper: continuity of `pr1` from `[:S, T:]` to `S`. -/
private theorem pr1_isContinuous {S T : PRE_TOPC.TopStruct.{u}}
    (hS : PRE_TOPC.isTopSpace S) (hT : PRE_TOPC.isTopSpace T) :
    PRE_TOPC.isContinuous (BORSUK_1.prodTop S T) S (FUNCT_3.pr1 S.carrier T.carrier) := by
  have hP := BORSUK_1.prodTop_isTopSpace hS hT
  have hfn := FUNCT_3.pr1_isFunction S.carrier T.carrier
  have hdom := FUNCT_3.pr1_dom S.carrier T.carrier
  have hrng : RELAT_1.rng (FUNCT_3.pr1 S.carrier T.carrier) ⊆ S.carrier := by
    intro s hs
    rcases (RELAT_1.rng_iff _ s).mp hs with ⟨p, hp⟩
    have hpD : p ∈ ZFMISC_1.product S.carrier T.carrier := hdom ▸ (RELAT_1.dom_iff _ p).mpr ⟨s, hp⟩
    rcases (ZFMISC_1.def2 _ _ p).mp hpD with ⟨a, b, ha, hb, rfl⟩
    have := ((FUNCT_1.th1 hfn.2).mp hp).2
    exact this.trans (FUNCT_3.def4 ha hb) ▸ ha
  have hfnOf : FUNCT_2.isFunctionOf (FUNCT_3.pr1 S.carrier T.carrier)
      (BORSUK_1.prodTop S T).carrier S.carrier :=
    FUNCT_2.functionOf_of hfn hdom hrng
  have hST : S.carrier = (∅ : TarskiSet.{u}) → (BORSUK_1.prodTop S T).carrier = (∅ : TarskiSet.{u}) :=
    fun h => (ZFMISC_1.th90).mpr (Or.inl h)
  have _ := hP
  refine (TOPS_2.th43 hfnOf hST).mpr (fun U hUS hUo => ?_)
  have hpre : RELAT_1.invimage (FUNCT_3.pr1 S.carrier T.carrier) U =
      ZFMISC_1.product U T.carrier := by
    apply XBOOLE_0.eq_iff_subset.mpr
    constructor
    · intro p hp
      rcases (RELAT_1.th131).mp hp with ⟨s, _, hps, hsU⟩
      have hpD : p ∈ ZFMISC_1.product S.carrier T.carrier := hdom ▸ (RELAT_1.dom_iff _ p).mpr ⟨s, hps⟩
      rcases (ZFMISC_1.def2 _ _ p).mp hpD with ⟨a, b, ha, hb, rfl⟩
      have hseq : s = a := by
        have := ((FUNCT_1.th1 hfn.2).mp hps).2
        exact this.trans (FUNCT_3.def4 ha hb)
      exact ZFMISC_1.th87.mpr ⟨hseq ▸ hsU, hb⟩
    · intro p hp
      rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨a, b, haU, hbT, rfl⟩
      have haS := hUS a haU
      have hpD : TARSKI.pair a b ∈ RELAT_1.dom (FUNCT_3.pr1 S.carrier T.carrier) :=
        hdom.symm ▸ ZFMISC_1.th87.mpr ⟨haS, hbT⟩
      have hpair := (FUNCT_1.th1 hfn.2).mpr ⟨hpD, (FUNCT_3.def4 haS hbT).symm⟩
      exact (RELAT_1.th131).mpr ⟨a, (RELAT_1.rng_iff _ a).mpr ⟨_, hpair⟩, hpair, haU⟩
  rw [hpre]
  exact BORSUK_1.th6 hS hT hUo hT.1

/-- Helper: continuity of `pr2` from `[:S, T:]` to `T`. -/
private theorem pr2_isContinuous {S T : PRE_TOPC.TopStruct.{u}}
    (hS : PRE_TOPC.isTopSpace S) (hT : PRE_TOPC.isTopSpace T) :
    PRE_TOPC.isContinuous (BORSUK_1.prodTop S T) T (FUNCT_3.pr2 S.carrier T.carrier) := by
  have hP := BORSUK_1.prodTop_isTopSpace hS hT
  have hfn := FUNCT_3.pr2_isFunction S.carrier T.carrier
  have hdom := FUNCT_3.pr2_dom S.carrier T.carrier
  have hrng : RELAT_1.rng (FUNCT_3.pr2 S.carrier T.carrier) ⊆ T.carrier := by
    intro t ht
    rcases (RELAT_1.rng_iff _ t).mp ht with ⟨p, hp⟩
    have hpD : p ∈ ZFMISC_1.product S.carrier T.carrier := hdom ▸ (RELAT_1.dom_iff _ p).mpr ⟨t, hp⟩
    rcases (ZFMISC_1.def2 _ _ p).mp hpD with ⟨a, b, ha, hb, rfl⟩
    have := ((FUNCT_1.th1 hfn.2).mp hp).2
    exact this.trans (FUNCT_3.def5 ha hb) ▸ hb
  have hfnOf : FUNCT_2.isFunctionOf (FUNCT_3.pr2 S.carrier T.carrier)
      (BORSUK_1.prodTop S T).carrier T.carrier :=
    FUNCT_2.functionOf_of hfn hdom hrng
  have hST : T.carrier = (∅ : TarskiSet.{u}) → (BORSUK_1.prodTop S T).carrier = (∅ : TarskiSet.{u}) :=
    fun h => (ZFMISC_1.th90).mpr (Or.inr h)
  have _ := hP
  refine (TOPS_2.th43 hfnOf hST).mpr (fun V hVT hVo => ?_)
  have hpre : RELAT_1.invimage (FUNCT_3.pr2 S.carrier T.carrier) V =
      ZFMISC_1.product S.carrier V := by
    apply XBOOLE_0.eq_iff_subset.mpr
    constructor
    · intro p hp
      rcases (RELAT_1.th131).mp hp with ⟨t, _, hpt, htV⟩
      have hpD : p ∈ ZFMISC_1.product S.carrier T.carrier := hdom ▸ (RELAT_1.dom_iff _ p).mpr ⟨t, hpt⟩
      rcases (ZFMISC_1.def2 _ _ p).mp hpD with ⟨a, b, ha, hb, rfl⟩
      have hteq : t = b := by
        have := ((FUNCT_1.th1 hfn.2).mp hpt).2
        exact this.trans (FUNCT_3.def5 ha hb)
      exact ZFMISC_1.th87.mpr ⟨ha, hteq ▸ htV⟩
    · intro p hp
      rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨a, b, haS, hbV, rfl⟩
      have hbT := hVT b hbV
      have hpD : TARSKI.pair a b ∈ RELAT_1.dom (FUNCT_3.pr2 S.carrier T.carrier) :=
        hdom.symm ▸ ZFMISC_1.th87.mpr ⟨haS, hbT⟩
      have hpair := (FUNCT_1.th1 hfn.2).mpr ⟨hpD, (FUNCT_3.def5 haS hbT).symm⟩
      exact (RELAT_1.th131).mpr ⟨b, (RELAT_1.rng_iff _ b).mpr ⟨_, hpair⟩, hpair, hbV⟩
  rw [hpre]
  exact BORSUK_1.th6 hS hT hS.1 hVo

/-- Helper: continuity of `<:f, g:>` from `Z` to `[:S, T:]`. -/
private theorem complex_isContinuous {Z S T : PRE_TOPC.TopStruct.{u}} {f g : TarskiSet.{u}}
    (hZ : PRE_TOPC.isTopSpace Z) (hS : PRE_TOPC.isTopSpace S) (hT : PRE_TOPC.isTopSpace T)
    (hffn : FUNCT_2.isFunctionOf f Z.carrier S.carrier) (hfdom : RELAT_1.dom f = Z.carrier)
    (hgfn : FUNCT_2.isFunctionOf g Z.carrier T.carrier) (hgdom : RELAT_1.dom g = Z.carrier)
    (hfcont : PRE_TOPC.isContinuous Z S f) (hgcont : PRE_TOPC.isContinuous Z T g) :
    PRE_TOPC.isContinuous Z (BORSUK_1.prodTop S T) (FUNCT_3.complex f g) := by
  have hP := BORSUK_1.prodTop_isTopSpace hS hT
  have hcfn := FUNCT_3.complex_isFunction f g
  have hcdom : RELAT_1.dom (FUNCT_3.complex f g) = Z.carrier := by
    rw [FUNCT_3.complex_dom, hfdom, hgdom, XBOOLE_0.eq_iff_subset.mpr ⟨fun _ h => ((XBOOLE_0.def4 _ _ _).mp h).1, fun _ h => (XBOOLE_0.def4 _ _ _).mpr ⟨h, h⟩⟩]
  have hcrng : RELAT_1.rng (FUNCT_3.complex f g) ⊆ (BORSUK_1.prodTop S T).carrier := by
    intro p hp
    rcases (RELAT_1.rng_iff _ p).mp hp with ⟨z, hzp⟩
    have hzD : z ∈ RELAT_1.dom (FUNCT_3.complex f g) := (RELAT_1.dom_iff _ z).mpr ⟨p, hzp⟩
    have hzZ : z ∈ Z.carrier := hcdom ▸ hzD
    have hpeq : p = TARSKI.pair (FUNCT_1.apply f z) (FUNCT_1.apply g z) := by
      have := ((FUNCT_1.th1 hcfn.2).mp hzp).2
      rw [FUNCT_3.def7 hzD] at this; exact this
    rw [hpeq]
    have hfs : FUNCT_1.apply f z ∈ S.carrier :=
      (ZFMISC_1.th87.mp (hffn.1.2 _ ((FUNCT_1.th1 (FUNCT_2.functionOf_isFunction hffn).2).mpr ⟨hfdom.symm ▸ hzZ, rfl⟩))).2
    have hgt : FUNCT_1.apply g z ∈ T.carrier :=
      (ZFMISC_1.th87.mp (hgfn.1.2 _ ((FUNCT_1.th1 (FUNCT_2.functionOf_isFunction hgfn).2).mpr ⟨hgdom.symm ▸ hzZ, rfl⟩))).2
    exact ZFMISC_1.th87.mpr ⟨hfs, hgt⟩
  have hcfnOf : FUNCT_2.isFunctionOf (FUNCT_3.complex f g) Z.carrier (BORSUK_1.prodTop S T).carrier :=
    FUNCT_2.functionOf_of hcfn hcdom hcrng
  have hS0 : S.carrier = (∅ : TarskiSet.{u}) → Z.carrier = (∅ : TarskiSet.{u}) := by
    intro hS0; apply XBOOLE_0.empty_eq; rintro ⟨z, hz⟩
    have h1 := (ZFMISC_1.th87.mp (hffn.1.2 _ ((FUNCT_1.th1 (FUNCT_2.functionOf_isFunction hffn).2).mpr ⟨hfdom.symm ▸ hz, rfl⟩))).2
    rw [hS0] at h1; exact (XBOOLE_0.empty_iff _).mp h1
  have hT0 : T.carrier = (∅ : TarskiSet.{u}) → Z.carrier = (∅ : TarskiSet.{u}) := by
    intro hT0; apply XBOOLE_0.empty_eq; rintro ⟨z, hz⟩
    have h1 := (ZFMISC_1.th87.mp (hgfn.1.2 _ ((FUNCT_1.th1 (FUNCT_2.functionOf_isFunction hgfn).2).mpr ⟨hgdom.symm ▸ hz, rfl⟩))).2
    rw [hT0] at h1; exact (XBOOLE_0.empty_iff _).mp h1
  have hP0 : (BORSUK_1.prodTop S T).carrier = (∅ : TarskiSet.{u}) → Z.carrier = (∅ : TarskiSet.{u}) := by
    intro h; rcases (ZFMISC_1.th90).mp h with h1 | h2
    · exact hS0 h1
    · exact hT0 h2
  have _ := hP
  refine (TOPS_2.th43 hcfnOf hP0).mpr (fun W hWP hWo => ?_)
  -- Write W as union of open rectangles A; preimage of union is union of preimages of rectangles
  rcases (BORSUK_1.th5 hS hT hWP).mp hWo with ⟨A, _, hW, hA⟩
  have hpreRect : ∀ X1 Y1, X1 ⊆ S.carrier → Y1 ⊆ T.carrier →
      PRE_TOPC.isOpen S X1 → PRE_TOPC.isOpen T Y1 →
      PRE_TOPC.isOpen Z (RELAT_1.invimage (FUNCT_3.complex f g) (ZFMISC_1.product X1 Y1)) := by
    intro X1 Y1 hX1 hY1 hX1o hY1o
    have hEq : RELAT_1.invimage (FUNCT_3.complex f g) (ZFMISC_1.product X1 Y1) =
        RELAT_1.invimage f X1 ∩ RELAT_1.invimage g Y1 := by
      apply XBOOLE_0.eq_iff_subset.mpr
      constructor
      · intro z hz
        rcases (RELAT_1.th131).mp hz with ⟨p, _, hzp, hpR⟩
        have hzD : z ∈ RELAT_1.dom (FUNCT_3.complex f g) := (RELAT_1.dom_iff _ z).mpr ⟨p, hzp⟩
        have hzZ : z ∈ Z.carrier := hcdom ▸ hzD
        have hpeq : p = TARSKI.pair (FUNCT_1.apply f z) (FUNCT_1.apply g z) := by
          have := ((FUNCT_1.th1 hcfn.2).mp hzp).2; rw [FUNCT_3.def7 hzD] at this; exact this
        rw [hpeq] at hpR
        have ⟨hfz, hgz⟩ := ZFMISC_1.th87.mp hpR
        have hpf := (FUNCT_1.th1 (FUNCT_2.functionOf_isFunction hffn).2).mpr ⟨hfdom.symm ▸ hzZ, rfl⟩
        have hpg := (FUNCT_1.th1 (FUNCT_2.functionOf_isFunction hgfn).2).mpr ⟨hgdom.symm ▸ hzZ, rfl⟩
        exact (XBOOLE_0.def4 _ _ z).mpr
          ⟨(RELAT_1.th131).mpr ⟨FUNCT_1.apply f z, (RELAT_1.rng_iff _ _).mpr ⟨z, hpf⟩, hpf, hfz⟩,
           (RELAT_1.th131).mpr ⟨FUNCT_1.apply g z, (RELAT_1.rng_iff _ _).mpr ⟨z, hpg⟩, hpg, hgz⟩⟩
      · intro z hz
        have ⟨hz1, hz2⟩ := (XBOOLE_0.def4 _ _ z).mp hz
        rcases (RELAT_1.th131).mp hz1 with ⟨s, _, hzs, hsX1⟩
        rcases (RELAT_1.th131).mp hz2 with ⟨t, _, hzt, htY1⟩
        have hzZ : z ∈ Z.carrier := hfdom ▸ (RELAT_1.dom_iff _ z).mpr ⟨s, hzs⟩
        have hsEq : s = FUNCT_1.apply f z :=
          ((FUNCT_1.th1 (FUNCT_2.functionOf_isFunction hffn).2).mp hzs).2
        have htEq : t = FUNCT_1.apply g z :=
          ((FUNCT_1.th1 (FUNCT_2.functionOf_isFunction hgfn).2).mp hzt).2
        have hpR : TARSKI.pair (FUNCT_1.apply f z) (FUNCT_1.apply g z) ∈ ZFMISC_1.product X1 Y1 :=
          ZFMISC_1.th87.mpr ⟨hsEq ▸ hsX1, htEq ▸ htY1⟩
        have hzD : z ∈ RELAT_1.dom (FUNCT_3.complex f g) := hcdom.symm ▸ hzZ
        have hpc := (FUNCT_1.th1 hcfn.2).mpr ⟨hzD, (FUNCT_3.def7 hzD).symm⟩
        exact (RELAT_1.th131).mpr ⟨_, (RELAT_1.rng_iff _ _).mpr ⟨z, hpc⟩, hpc, hpR⟩
    rw [hEq]
    have h1 := (TOPS_2.th43 hffn hS0).mp hfcont X1 hX1 hX1o
    have h2 := (TOPS_2.th43 hgfn hT0).mp hgcont Y1 hY1 hY1o
    exact hZ.2.2 _ _ ((ZFMISC_1.def1 _ _).mp (Z.topology_family _ h1)) ((ZFMISC_1.def1 _ _).mp (Z.topology_family _ h2)) h1 h2
  -- Show invimage (complex f g) W is a union of open subsets of Z
  let B := AXIOMS.sep Z.topology (fun U => U ⊆ RELAT_1.invimage (FUNCT_3.complex f g) W)
  have hEq : RELAT_1.invimage (FUNCT_3.complex f g) W = TARSKI.union B := by
    apply XBOOLE_0.eq_iff_subset.mpr
    constructor
    · intro z hz
      rcases (RELAT_1.th131).mp hz with ⟨p, hprng, hzp, hpW⟩
      rw [hW] at hpW
      rcases (TARSKI.def4 A p).mp hpW with ⟨e, hpe, heA⟩
      rcases hA e heA with ⟨X1, Y1, hX1, hY1, rfl, hX1o, hY1o⟩
      refine (TARSKI.def4 B z).mpr ⟨RELAT_1.invimage (FUNCT_3.complex f g) (ZFMISC_1.product X1 Y1),
        (RELAT_1.th131).mpr ⟨p, hprng, hzp, hpe⟩,
        (AXIOMS.sep_iff _ _ _).mpr ⟨hpreRect X1 Y1 hX1 hY1 hX1o hY1o, fun z' hz' => ?_⟩⟩
      rcases (RELAT_1.th131).mp hz' with ⟨q, hqrng, hz'q, hqe⟩
      exact (RELAT_1.th131).mpr ⟨q, hqrng, hz'q, hW.symm ▸ (TARSKI.def4 A q).mpr ⟨_, hqe, heA⟩⟩
    · intro z hz
      rcases (TARSKI.def4 B z).mp hz with ⟨U, hzU, hUB⟩
      exact ((AXIOMS.sep_iff _ _ U).mp hUB).2 z hzU
  rw [hEq]
  exact hZ.2.1 B (fun U hU => Z.topology_family U ((AXIOMS.sep_iff _ _ U).mp hU).1)
    (fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1)

/-- `BORSUK_3:8` — `pr1(Y, {x})` is a homeomorphism from `[:Y, X|{x}:]` to `Y`. -/
theorem th8 {X Y : PRE_TOPC.TopStruct.{u}} {x : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hx : x ∈ X.carrier) :
    TOPS_2.isHomeomorphism (BORSUK_1.prodTop Y (PRE_TOPC.restrictTop X (TARSKI.singleton x))) Y
      (FUNCT_3.pr1 Y.carrier (TARSKI.singleton x)) := by
  have hsub : TARSKI.singleton x ⊆ X.carrier := fun z hz => by
    rw [(TARSKI.def1 x z).mp hz]; exact hx
  have hXx : PRE_TOPC.isTopSpace (PRE_TOPC.restrictTop X (TARSKI.singleton x)) :=
    PRE_TOPC.subSpace_isTopSpace hX (PRE_TOPC.restrictTop_isSubSpace hsub)
  have hcar : (PRE_TOPC.restrictTop X (TARSKI.singleton x)).carrier = TARSKI.singleton x :=
    PRE_TOPC.restrictTop_carrier X (TARSKI.singleton x)
  have hffn := FUNCT_3.pr1_isFunction Y.carrier (TARSKI.singleton x)
  have hdom : RELAT_1.dom (FUNCT_3.pr1 Y.carrier (TARSKI.singleton x)) =
      (BORSUK_1.prodTop Y (PRE_TOPC.restrictTop X (TARSKI.singleton x))).carrier := by
    change RELAT_1.dom _ = ZFMISC_1.product Y.carrier (PRE_TOPC.restrictTop X (TARSKI.singleton x)).carrier
    rw [hcar, FUNCT_3.pr1_dom]
  have hrng : RELAT_1.rng (FUNCT_3.pr1 Y.carrier (TARSKI.singleton x)) = Y.carrier :=
    pr1_singleton_rng Y.carrier x
  have hfnOf : FUNCT_2.isFunctionOf (FUNCT_3.pr1 Y.carrier (TARSKI.singleton x))
      (BORSUK_1.prodTop Y (PRE_TOPC.restrictTop X (TARSKI.singleton x))).carrier Y.carrier :=
    FUNCT_2.functionOf_of hffn hdom (by rw [hrng])
  have hcont : PRE_TOPC.isContinuous
      (BORSUK_1.prodTop Y (PRE_TOPC.restrictTop X (TARSKI.singleton x))) Y
      (FUNCT_3.pr1 Y.carrier (TARSKI.singleton x)) := by
    have := pr1_isContinuous hY hXx
    rwa [hcar] at this
  have hinvcont : PRE_TOPC.isContinuous Y
      (BORSUK_1.prodTop Y (PRE_TOPC.restrictTop X (TARSKI.singleton x)))
      (FUNCT_1.inv (FUNCT_3.pr1 Y.carrier (TARSKI.singleton x))) := by
    rw [th6 (_X := X) (Y := Y) (x := x)]
    have hId := id_isHomeomorphism Y
    have hC := th2 hX hY hx
    exact complex_isContinuous hY hY hXx
      hId.1 hId.2.1 hC.1 ((FUNCOP_1.th13 Y.carrier x).1) hId.2.2.2.2.1 hC.2
  exact ⟨hfnOf, hdom, hrng, th4 (_X := X) (Y := Y) (x := x), hcont, hinvcont⟩

/-- `BORSUK_3:9` — `pr2({x}, Y)` is a homeomorphism from `[:X|{x}, Y:]` to `Y`. -/
theorem th9 {X Y : PRE_TOPC.TopStruct.{u}} {x : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hx : x ∈ X.carrier) :
    TOPS_2.isHomeomorphism (BORSUK_1.prodTop (PRE_TOPC.restrictTop X (TARSKI.singleton x)) Y) Y
      (FUNCT_3.pr2 (TARSKI.singleton x) Y.carrier) := by
  have hsub : TARSKI.singleton x ⊆ X.carrier := fun z hz => by
    rw [(TARSKI.def1 x z).mp hz]; exact hx
  have hXx : PRE_TOPC.isTopSpace (PRE_TOPC.restrictTop X (TARSKI.singleton x)) :=
    PRE_TOPC.subSpace_isTopSpace hX (PRE_TOPC.restrictTop_isSubSpace hsub)
  have hcar : (PRE_TOPC.restrictTop X (TARSKI.singleton x)).carrier = TARSKI.singleton x :=
    PRE_TOPC.restrictTop_carrier X (TARSKI.singleton x)
  have hffn := FUNCT_3.pr2_isFunction (TARSKI.singleton x) Y.carrier
  have hdom : RELAT_1.dom (FUNCT_3.pr2 (TARSKI.singleton x) Y.carrier) =
      (BORSUK_1.prodTop (PRE_TOPC.restrictTop X (TARSKI.singleton x)) Y).carrier := by
    change RELAT_1.dom _ = ZFMISC_1.product (PRE_TOPC.restrictTop X (TARSKI.singleton x)).carrier Y.carrier
    rw [hcar, FUNCT_3.pr2_dom]
  have hrng : RELAT_1.rng (FUNCT_3.pr2 (TARSKI.singleton x) Y.carrier) = Y.carrier :=
    pr2_singleton_rng x Y.carrier
  have hfnOf : FUNCT_2.isFunctionOf (FUNCT_3.pr2 (TARSKI.singleton x) Y.carrier)
      (BORSUK_1.prodTop (PRE_TOPC.restrictTop X (TARSKI.singleton x)) Y).carrier Y.carrier :=
    FUNCT_2.functionOf_of hffn hdom (by rw [hrng])
  have hcont : PRE_TOPC.isContinuous
      (BORSUK_1.prodTop (PRE_TOPC.restrictTop X (TARSKI.singleton x)) Y) Y
      (FUNCT_3.pr2 (TARSKI.singleton x) Y.carrier) := by
    have := pr2_isContinuous hXx hY
    rwa [hcar] at this
  have hinvcont : PRE_TOPC.isContinuous Y
      (BORSUK_1.prodTop (PRE_TOPC.restrictTop X (TARSKI.singleton x)) Y)
      (FUNCT_1.inv (FUNCT_3.pr2 (TARSKI.singleton x) Y.carrier)) := by
    rw [th7 (_X := X) (Y := Y) (x := x)]
    have hId := id_isHomeomorphism Y
    have hC := th2 hX hY hx
    exact complex_isContinuous hY hXx hY
      hC.1 ((FUNCOP_1.th13 Y.carrier x).1) hId.1 hId.2.1 hC.2 hId.2.2.2.2.1
  exact ⟨hfnOf, hdom, hrng, th5 (_X := X) (Y := Y) (x := x), hcont, hinvcont⟩

/-! ## Tube Lemma consequences (`Th10`–`Th12`) -/

/-- `BORSUK_3:10` — Given open `G ⊆ [:X, Y:]` containing `[:{x}, Y:]`, there is a
    `ManySortedSet` `f` on `Y.carrier` assigning to each `i ∈ Y.carrier` a pair
    `[G1, H1]` of open sets with `[x, i] ∈ [:G1, H1:] ⊆ G`. -/
theorem th10 {X Y : PRE_TOPC.TopStruct.{u}} {G x : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hGsub : G ⊆ (BORSUK_1.prodTop X Y).carrier)
    (hGo : PRE_TOPC.isOpen (BORSUK_1.prodTop X Y) G)
    (hSub : ZFMISC_1.product (TARSKI.singleton x) Y.carrier ⊆ G) :
    ∃ f, PBOOLE.isManySortedSet Y.carrier f ∧
      ∀ i, i ∈ Y.carrier →
        ∃ G1 H1, G1 ⊆ X.carrier ∧ H1 ⊆ Y.carrier ∧
          FUNCT_1.apply f i = TARSKI.pair G1 H1 ∧
          TARSKI.pair x i ∈ ZFMISC_1.product G1 H1 ∧
          PRE_TOPC.isOpen X G1 ∧ PRE_TOPC.isOpen Y H1 ∧
          ZFMISC_1.product G1 H1 ⊆ G := by
  classical
  have hex : ∀ i, i ∈ Y.carrier →
      ∃ p, ∃ G1 H1, G1 ⊆ X.carrier ∧ H1 ⊆ Y.carrier ∧
        p = TARSKI.pair G1 H1 ∧
        TARSKI.pair x i ∈ ZFMISC_1.product G1 H1 ∧
        PRE_TOPC.isOpen X G1 ∧ PRE_TOPC.isOpen Y H1 ∧
        ZFMISC_1.product G1 H1 ⊆ G := by
    intro i hi
    have hxiG : TARSKI.pair x i ∈ G :=
      hSub _ (ZFMISC_1.th87.mpr ⟨(TARSKI.def1 x x).mpr rfl, hi⟩)
    rcases (BORSUK_1.th5 hX hY hGsub).mp hGo with ⟨A, _, hGA, hA⟩
    rw [hGA] at hxiG
    rcases (TARSKI.def4 A _).mp hxiG with ⟨e, hxie, heA⟩
    rcases hA e heA with ⟨G1, H1, hG1, hH1, rfl, hG1o, hH1o⟩
    refine ⟨TARSKI.pair G1 H1, G1, H1, hG1, hH1, rfl, hxie, hG1o, hH1o, fun q hq => ?_⟩
    rw [hGA]; exact (TARSKI.def4 A q).mpr ⟨_, hq, heA⟩
  obtain ⟨f, hfn, hdom, hspec⟩ :=
    FUNCT_1.sch_Lambda Y.carrier (fun i =>
      if h : i ∈ Y.carrier then Classical.choose (hex i h) else ∅)
  refine ⟨f, ⟨hfn, hdom⟩, fun i hi => ?_⟩
  rw [hspec i hi, dite_eq_left hi]
  exact Classical.choose_spec (hex i hi)

/-- `BORSUK_3:11` — For compact `Y` and open `G ⊆ [:Y, X:]`, if `[:Y, {x}:] ⊆ G`
    then there is an open `R ⊆ X` with `x ∈ R` and `R ⊆ {y ∈ X | [:Y, {y}:] ⊆ G}`. -/
theorem th11 {X Y : PRE_TOPC.TopStruct.{u}} {G x : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYcomp : COMPTS_1.isCompact Y)
    (hGsub : G ⊆ (BORSUK_1.prodTop Y X).carrier)
    (hGo : PRE_TOPC.isOpen (BORSUK_1.prodTop Y X) G)
    (hx : x ∈ X.carrier)
    (hSub : ZFMISC_1.product Y.carrier (TARSKI.singleton x) ⊆ G) :
    ∃ R, R ⊆ X.carrier ∧ PRE_TOPC.isOpen X R ∧ x ∈ R ∧
      R ⊆ AXIOMS.sep X.carrier (fun y => ZFMISC_1.product Y.carrier (TARSKI.singleton y) ⊆ G) := by
  have hP := BORSUK_1.prodTop_isTopSpace hY hX
  have hNbhd : CONNSP_2.isNeighborhoodOfSet (BORSUK_1.prodTop Y X)
      (ZFMISC_1.product Y.carrier (TARSKI.singleton x)) G :=
    ⟨hGsub, by rw [(TOPS_1.th23 hP hGsub).1 hGo]; exact hSub⟩
  obtain ⟨V, W, hV, hW, hVW⟩ :=
    BORSUK_1.th25 hY hX hx (fun _ h => h) hYcomp hNbhd
  let R := TOPS_1.Int X W
  have hRsub : R ⊆ X.carrier := fun z hz => hW.1 z (TOPS_1.th16 hW.1 z hz)
  have hRo : PRE_TOPC.isOpen X R := TOPS_1.Int_isOpen hX W
  have hxR : x ∈ R := hW.2
  refine ⟨R, hRsub, hRo, hxR, fun y hyR => (AXIOMS.sep_iff _ _ y).mpr ⟨hRsub y hyR, fun p hp => ?_⟩⟩
  rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨a, b, haY, hb, rfl⟩
  rw [(TARSKI.def1 y b).mp hb]
  have haV : a ∈ V := TOPS_1.th16 hV.1 a (hV.2 a haY)
  have hyW : y ∈ W := TOPS_1.th16 hW.1 y hyR
  exact hVW _ (ZFMISC_1.th87.mpr ⟨haV, hyW⟩)

/-- `BORSUK_3:12` — For compact `Y` and open `G ⊆ [:Y, X:]`,
    `{x ∈ X | [:Y, {x}:] ⊆ G} ∈ X.topology`. -/
theorem th12 {X Y : PRE_TOPC.TopStruct.{u}} {G : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYcomp : COMPTS_1.isCompact Y)
    (hGsub : G ⊆ (BORSUK_1.prodTop Y X).carrier)
    (hGo : PRE_TOPC.isOpen (BORSUK_1.prodTop Y X) G) :
    AXIOMS.sep X.carrier (fun x => ZFMISC_1.product Y.carrier (TARSKI.singleton x) ⊆ G) ∈
      X.topology := by
  let S := AXIOMS.sep X.carrier (fun x => ZFMISC_1.product Y.carrier (TARSKI.singleton x) ⊆ G)
  let B := AXIOMS.sep X.topology (fun R => R ⊆ S)
  have hEq : S = TARSKI.union B := by
    apply XBOOLE_0.eq_iff_subset.mpr
    constructor
    · intro x hxS
      have ⟨hxX, hSub⟩ := (AXIOMS.sep_iff _ _ x).mp hxS
      obtain ⟨R, _, hRo, hxR, hRS⟩ := th11 hX hY hYcomp hGsub hGo hxX hSub
      exact (TARSKI.def4 B x).mpr ⟨R, hxR, (AXIOMS.sep_iff _ _ R).mpr ⟨hRo, hRS⟩⟩
    · intro x hxU
      rcases (TARSKI.def4 B x).mp hxU with ⟨R, hxR, hRB⟩
      exact ((AXIOMS.sep_iff _ _ R).mp hRB).2 x hxR
  change S ∈ X.topology
  rw [hEq]
  exact hX.2.1 B (fun R hR => X.topology_family R ((AXIOMS.sep_iff _ _ R).mp hR).1)
    (fun R hR => ((AXIOMS.sep_iff _ _ R).mp hR).1)

/-! ## Homeomorphisms, Subspaces, and Compact Slices (`Th13`–`Th16`, `Lm3`–`Lm4`) -/

/-- `BORSUK_3:13` — `[:X|{x}, Y:]` and `Y` are homeomorphic. -/
theorem th13 {X Y : PRE_TOPC.TopStruct.{u}} {x : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hx : x ∈ X.carrier) :
    T_0TOPSP.areHomeomorphic
      (BORSUK_1.prodTop (PRE_TOPC.restrictTop X (TARSKI.singleton x)) Y) Y :=
  ⟨FUNCT_3.pr2 (TARSKI.singleton x) Y.carrier, th9 hX hY hx⟩

/-- `BORSUK_3:Lm3` — For `Z = {x}`, `[:Y, X|Z:]` and `Y` are homeomorphic. -/
theorem lm3 {X Y : PRE_TOPC.TopStruct.{u}} {x Z : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hx : x ∈ X.carrier) (hZ : Z = TARSKI.singleton x) :
    T_0TOPSP.areHomeomorphic (BORSUK_1.prodTop Y (PRE_TOPC.restrictTop X Z)) Y := by
  rw [hZ]
  exact ⟨FUNCT_3.pr1 Y.carrier (TARSKI.singleton x), th8 hX hY hx⟩

/-- `BORSUK_3:14` — Compactness is preserved under homeomorphism. -/
theorem th14 {S T : PRE_TOPC.TopStruct.{u}}
    (hST : T_0TOPSP.areHomeomorphic S T) (hScomp : COMPTS_1.isCompact S) :
    COMPTS_1.isCompact T := by
  rcases hST with ⟨f, hfn, hdom, hrng, _, hcont, _⟩
  exact COMPTS_1.th14 hfn hdom hrng hScomp hcont

/-- `BORSUK_3:15` — If `XV` is a subspace of `X`, then `[:Y, XV:]` is a subspace of `[:Y, X:]`. -/
theorem th15 {X Y XV : PRE_TOPC.TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hSub : PRE_TOPC.isSubSpace XV X) :
    PRE_TOPC.isSubSpace (BORSUK_1.prodTop Y XV) (BORSUK_1.prodTop Y X) := by
  have hXV : PRE_TOPC.isTopSpace XV := PRE_TOPC.subSpace_isTopSpace hX hSub
  have hP := BORSUK_1.prodTop_isTopSpace hY hX
  have hPYV := BORSUK_1.prodTop_isTopSpace hY hXV
  have hCarSub : (BORSUK_1.prodTop Y XV).carrier ⊆ (BORSUK_1.prodTop Y X).carrier :=
    ZFMISC_1.th96 (fun _ h => h) hSub.1
  refine ⟨hCarSub, fun P hPsub => ?_⟩
  constructor
  · intro hPo
    rcases (BORSUK_1.th5 hY hXV hPsub).mp hPo with ⟨A, _, hPA, hA⟩
    let B := AXIOMS.sep (BORSUK_1.prodRects Y X)
      (fun R => R ∩ (BORSUK_1.prodTop Y XV).carrier ⊆ P)
    let Q := TARSKI.union B
    have hQsub : Q ⊆ (BORSUK_1.prodTop Y X).carrier := by
      intro p hp
      rcases (TARSKI.def4 B p).mp hp with ⟨R, hpR, hRB⟩
      have hRect := ((AXIOMS.sep_iff _ _ R).mp hRB).1
      exact ((ZFMISC_1.def1 _ _).mp ((AXIOMS.sep_iff _ _ R).mp hRect).1) p hpR
    have hQo : PRE_TOPC.isOpen (BORSUK_1.prodTop Y X) Q := by
      refine (BORSUK_1.th5 hY hX hQsub).mpr ⟨B, ?_, rfl, ?_⟩
      · intro R hRB
        exact ((AXIOMS.sep_iff _ _ R).mp ((AXIOMS.sep_iff _ _ R).mp hRB).1).1
      · intro R hRB
        rcases (BORSUK_1.mem_prodRects hY hX).mp ((AXIOMS.sep_iff _ _ R).mp hRB).1 with
          ⟨Y1, X1, hY1o, hX1o, rfl⟩
        exact ⟨Y1, X1, (ZFMISC_1.def1 _ _).mp (Y.topology_family _ hY1o),
               (ZFMISC_1.def1 _ _).mp (X.topology_family _ hX1o), rfl, hY1o, hX1o⟩
    refine ⟨Q, hQsub, hQo, ?_⟩
    apply XBOOLE_0.eq_iff_subset.mpr
    constructor
    · intro p hpP
      have hpCar := hPsub p hpP
      refine (XBOOLE_0.def4 Q _ p).mpr ⟨?_, hpCar⟩
      rw [hPA] at hpP
      rcases (TARSKI.def4 A p).mp hpP with ⟨e, hpe, heA⟩
      rcases hA e heA with ⟨Y1, V1, hY1, hV1, rfl, hY1o, hV1o⟩
      rcases (hSub.2 V1 hV1).mp hV1o with ⟨U1, hU1X, hU1o, hV1eq⟩
      refine (TARSKI.def4 B p).mpr ⟨ZFMISC_1.product Y1 U1, ?_,
        (AXIOMS.sep_iff _ _ _).mpr ⟨(BORSUK_1.mem_prodRects hY hX).mpr ⟨Y1, U1, hY1o, hU1o, rfl⟩,
          fun q hq => ?_⟩⟩
      · rcases (ZFMISC_1.def2 _ _ p).mp hpe with ⟨a, b, ha, hb, rfl⟩
        rw [hV1eq] at hb
        exact ZFMISC_1.th87.mpr ⟨ha, ((XBOOLE_0.def4 U1 _ b).mp hb).1⟩
      · have ⟨hqR, hqC⟩ := (XBOOLE_0.def4 _ _ q).mp hq
        rcases (ZFMISC_1.def2 _ _ q).mp hqR with ⟨a, b, ha, hbU, rfl⟩
        have hbXV : b ∈ XV.carrier := (ZFMISC_1.th87.mp hqC).2
        have hbV1 : b ∈ V1 := hV1eq.symm ▸ (XBOOLE_0.def4 U1 _ b).mpr ⟨hbU, hbXV⟩
        rw [hPA]; exact (TARSKI.def4 A _).mpr ⟨_, ZFMISC_1.th87.mpr ⟨ha, hbV1⟩, heA⟩
    · intro p hp
      have ⟨hpQ, hpC⟩ := (XBOOLE_0.def4 Q _ p).mp hp
      rcases (TARSKI.def4 B p).mp hpQ with ⟨R, hpR, hRB⟩
      exact ((AXIOMS.sep_iff _ _ R).mp hRB).2 p ((XBOOLE_0.def4 R _ p).mpr ⟨hpR, hpC⟩)
  · rintro ⟨Q, hQsub, hQo, rfl⟩
    rcases (BORSUK_1.th5 hY hX hQsub).mp hQo with ⟨A, _, hQA, hA⟩
    let B := AXIOMS.sep (BORSUK_1.prodRects Y XV) (fun R => R ⊆ Q ∩ (BORSUK_1.prodTop Y XV).carrier)
    have hEq : Q ∩ (BORSUK_1.prodTop Y XV).carrier = TARSKI.union B := by
      apply XBOOLE_0.eq_iff_subset.mpr
      constructor
      · intro p hp
        have ⟨hpQ, hpC⟩ := (XBOOLE_0.def4 Q _ p).mp hp
        rw [hQA] at hpQ
        rcases (TARSKI.def4 A p).mp hpQ with ⟨e, hpe, heA⟩
        rcases hA e heA with ⟨Y1, U1, hY1, hU1, rfl, hY1o, hU1o⟩
        have hV1sub : U1 ∩ XV.carrier ⊆ XV.carrier := fun z hz => ((XBOOLE_0.def4 U1 _ z).mp hz).2
        have hV1o : PRE_TOPC.isOpen XV (U1 ∩ XV.carrier) :=
          (hSub.2 _ hV1sub).mpr ⟨U1, hU1, hU1o, rfl⟩
        rcases (ZFMISC_1.def2 _ _ p).mp hpe with ⟨a, b, ha, hbU, rfl⟩
        have hbXV : b ∈ XV.carrier := (ZFMISC_1.th87.mp hpC).2
        refine (TARSKI.def4 B _).mpr ⟨ZFMISC_1.product Y1 (U1 ∩ XV.carrier),
          ZFMISC_1.th87.mpr ⟨ha, (XBOOLE_0.def4 U1 _ b).mpr ⟨hbU, hbXV⟩⟩,
          (AXIOMS.sep_iff _ _ _).mpr ⟨(BORSUK_1.mem_prodRects hY hXV).mpr ⟨Y1, _, hY1o, hV1o, rfl⟩,
            fun q hq => ?_⟩⟩
        rcases (ZFMISC_1.def2 _ _ q).mp hq with ⟨a', b', ha', hb', rfl⟩
        have ⟨hb'U, hb'XV⟩ := (XBOOLE_0.def4 U1 _ b').mp hb'
        exact (XBOOLE_0.def4 Q _ _).mpr
          ⟨hQA.symm ▸ (TARSKI.def4 A _).mpr ⟨_, ZFMISC_1.th87.mpr ⟨ha', hb'U⟩, heA⟩,
           ZFMISC_1.th87.mpr ⟨hY1 a' ha', hb'XV⟩⟩
      · intro p hp
        rcases (TARSKI.def4 B p).mp hp with ⟨R, hpR, hRB⟩
        exact ((AXIOMS.sep_iff _ _ R).mp hRB).2 p hpR
    rw [hEq]
    refine (BORSUK_1.th5 hY hXV (hEq ▸ hPsub)).mpr ⟨B, ?_, rfl, ?_⟩
    · intro R hRB
      exact ((AXIOMS.sep_iff _ _ R).mp ((AXIOMS.sep_iff _ _ R).mp hRB).1).1
    · intro R hRB
      rcases (BORSUK_1.mem_prodRects hY hXV).mp ((AXIOMS.sep_iff _ _ R).mp hRB).1 with
        ⟨Y1, V1, hY1o, hV1o, rfl⟩
      exact ⟨Y1, V1, (ZFMISC_1.def1 _ _).mp (Y.topology_family _ hY1o),
             (ZFMISC_1.def1 _ _).mp (XV.topology_family _ hV1o), rfl, hY1o, hV1o⟩

/-- Helper: two subspaces of `T` with the same carrier are equal as `TopStruct`. -/
private theorem subSpace_eq_of_carrier_eq {T S1 S2 : PRE_TOPC.TopStruct.{u}}
    (h1 : PRE_TOPC.isSubSpace S1 T) (h2 : PRE_TOPC.isSubSpace S2 T)
    (hcar : S1.carrier = S2.carrier) : S1 = S2 := by
  have htop : S1.topology = S2.topology := by
    apply XBOOLE_0.eq_iff_subset.mpr
    constructor
    · intro P hP1
      have hPsub1 : P ⊆ S1.carrier := (ZFMISC_1.def1 _ _).mp (S1.topology_family P hP1)
      have hPsub2 : P ⊆ S2.carrier := hcar ▸ hPsub1
      rcases (h1.2 P hPsub1).mp hP1 with ⟨Q, hQT, hQo, rfl⟩
      exact (h2.2 _ hPsub2).mpr ⟨Q, hQT, hQo, by rw [hcar]⟩
    · intro P hP2
      have hPsub2 : P ⊆ S2.carrier := (ZFMISC_1.def1 _ _).mp (S2.topology_family P hP2)
      have hPsub1 : P ⊆ S1.carrier := hcar.symm ▸ hPsub2
      rcases (h2.2 P hPsub2).mp hP2 with ⟨Q, hQT, hQo, rfl⟩
      exact (h1.2 _ hPsub1).mpr ⟨Q, hQT, hQo, by rw [hcar]⟩
  rcases S1 with ⟨⟨c1⟩, t1, f1⟩
  rcases S2 with ⟨⟨c2⟩, t2, f2⟩
  simp only at hcar htop
  subst hcar; subst htop; rfl

/-- `BORSUK_3:Lm4` — For `Z = [:Y.carrier, V:]`, `[:Y, X|V:] = [:Y, X:]|Z`. -/
theorem lm4 {X Y : PRE_TOPC.TopStruct.{u}} {V Z : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hV : V ⊆ X.carrier) (hZ : Z = ZFMISC_1.product Y.carrier V) :
    BORSUK_1.prodTop Y (PRE_TOPC.restrictTop X V) =
      PRE_TOPC.restrictTop (BORSUK_1.prodTop Y X) Z := by
  have hZsub : Z ⊆ (BORSUK_1.prodTop Y X).carrier :=
    hZ ▸ ZFMISC_1.th96 (fun _ h => h) hV
  have h1 : PRE_TOPC.isSubSpace (BORSUK_1.prodTop Y (PRE_TOPC.restrictTop X V))
      (BORSUK_1.prodTop Y X) :=
    th15 hX hY (PRE_TOPC.restrictTop_isSubSpace hV)
  have h2 : PRE_TOPC.isSubSpace (PRE_TOPC.restrictTop (BORSUK_1.prodTop Y X) Z)
      (BORSUK_1.prodTop Y X) :=
    PRE_TOPC.restrictTop_isSubSpace hZsub
  apply subSpace_eq_of_carrier_eq h1 h2
  change ZFMISC_1.product Y.carrier (PRE_TOPC.restrictTop X V).carrier =
    (PRE_TOPC.restrictTop (BORSUK_1.prodTop Y X) Z).carrier
  rw [PRE_TOPC.restrictTop_carrier, PRE_TOPC.restrictTop_carrier, hZ]

/-- `BORSUK_3:16` — For compact `Y` and `x ∈ X`, `[:Y.carrier, {x}:]` is a compact
    subset of `[:Y, X:]`. -/
theorem th16 {X Y : PRE_TOPC.TopStruct.{u}} {x Z : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYcomp : COMPTS_1.isCompact Y) (hx : x ∈ X.carrier)
    (hZ : Z = ZFMISC_1.product Y.carrier (TARSKI.singleton x)) :
    COMPTS_1.isCompactSubset (BORSUK_1.prodTop Y X) Z := by
  have hsub : TARSKI.singleton x ⊆ X.carrier := fun z hz => by
    rw [(TARSKI.def1 x z).mp hz]; exact hx
  have hZsub : Z ⊆ (BORSUK_1.prodTop Y X).carrier :=
    hZ ▸ ZFMISC_1.th96 (fun _ h => h) hsub
  rw [COMPTS_1.th3 hZsub, ← lm4 hX hY hsub hZ]
  exact th14 (lm2 (lm3 hX hY hx rfl)) hYcomp

/-- Cluster registration: `[:Y, X|{x}:]` is compact when `Y` is compact. -/
theorem prodTop_singleton_isCompact {X Y : PRE_TOPC.TopStruct.{u}} {x : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYcomp : COMPTS_1.isCompact Y) (hx : x ∈ X.carrier) :
    COMPTS_1.isCompact (BORSUK_1.prodTop Y (PRE_TOPC.restrictTop X (TARSKI.singleton x))) :=
  th14 (lm2 (lm3 hX hY hx rfl)) hYcomp

/-! ## Product of Compact Spaces (`Th17`–`Th20`, `Lm5`, cluster) -/

/-- `BORSUK_3:17` — The family `R = {Q open in X | [:Y, Q:] ⊆ union (BaseAppr [#][:Y, X:])}`
    is an open cover of `X`. -/
theorem th17 {X Y : PRE_TOPC.TopStruct.{u}} {R : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hR : R = AXIOMS.sep X.topology
      (fun Q => ZFMISC_1.product Y.carrier Q ⊆
        TARSKI.union (BORSUK_1.BaseAppr Y X (BORSUK_1.prodTop Y X).carrier))) :
    TOPS_2.isOpenFamily X R ∧ SETFAM_1.isCover R X.carrier := by
  have hP := BORSUK_1.prodTop_isTopSpace hY hX
  have hUeq : TARSKI.union (BORSUK_1.BaseAppr Y X (BORSUK_1.prodTop Y X).carrier) =
      (BORSUK_1.prodTop Y X).carrier :=
    (BORSUK_1.th13 hY hX hP.1).symm
  refine ⟨fun Q hQ => ((AXIOMS.sep_iff _ _ Q).mp (hR ▸ hQ)).1, fun x hx => ?_⟩
  refine (TARSKI.def4 R x).mpr ⟨X.carrier, hx, hR.symm ▸ (AXIOMS.sep_iff _ _ X.carrier).mpr ⟨hX.1, ?_⟩⟩
  rw [hUeq]; exact fun _ h => h

/-- `BORSUK_3:18` — For an open cover `F` of `[:Y, X:]` (with `Y` compact),
    `R = {Q open in X | ∃ FQ ⊆ F, FQ finite, [:Y, Q:] ⊆ union FQ}` is an open cover of `X`. -/
theorem th18 {X Y : PRE_TOPC.TopStruct.{u}} {R F : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hYcomp : COMPTS_1.isCompact Y)
    (hFfam : SETFAM_1.isSubsetFamily F (BORSUK_1.prodTop Y X).carrier)
    (hFcov : SETFAM_1.isCover F (BORSUK_1.prodTop Y X).carrier)
    (hFopen : TOPS_2.isOpenFamily (BORSUK_1.prodTop Y X) F)
    (hR : R = AXIOMS.sep X.topology
      (fun Q => ∃ FQ, FQ ⊆ F ∧ FINSET_1.isFinite FQ ∧
        ZFMISC_1.product Y.carrier Q ⊆ TARSKI.union FQ)) :
    TOPS_2.isOpenFamily X R ∧ SETFAM_1.isCover R X.carrier := by
  have hP := BORSUK_1.prodTop_isTopSpace hY hX
  refine ⟨fun Q hQ => ((AXIOMS.sep_iff _ _ Q).mp (hR ▸ hQ)).1, fun x hx => ?_⟩
  let Z := ZFMISC_1.product Y.carrier (TARSKI.singleton x)
  have hZsub : Z ⊆ (BORSUK_1.prodTop Y X).carrier :=
    ZFMISC_1.th96 (fun _ h => h) (fun z hz => by rw [(TARSKI.def1 x z).mp hz]; exact hx)
  have hZcomp : COMPTS_1.isCompactSubset (BORSUK_1.prodTop Y X) Z :=
    th16 hX hY hYcomp hx rfl
  have hFcovZ : SETFAM_1.isCover F Z := fun p hp => hFcov p (hZsub p hp)
  obtain ⟨FQ, _, hFQsub, hFQcov, hFQfin⟩ := hZcomp F hFfam hFcovZ hFopen
  let G := TARSKI.union FQ
  have hGsub : G ⊆ (BORSUK_1.prodTop Y X).carrier := by
    intro p hp
    rcases (TARSKI.def4 FQ p).mp hp with ⟨U, hpU, hUFQ⟩
    exact ((ZFMISC_1.def1 _ _).mp (hFfam U (hFQsub U hUFQ))) p hpU
  have hGo : PRE_TOPC.isOpen (BORSUK_1.prodTop Y X) G :=
    hP.2.1 FQ (fun U hU => hFfam U (hFQsub U hU)) (fun U hU => hFopen U (hFQsub U hU))
  obtain ⟨Q, _, hQo, hxQ, hQsub⟩ := th11 hX hY hYcomp hGsub hGo hx hFQcov
  refine (TARSKI.def4 R x).mpr ⟨Q, hxQ, hR.symm ▸ (AXIOMS.sep_iff _ _ Q).mpr ⟨hQo, FQ, hFQsub, hFQfin, ?_⟩⟩
  intro p hp
  rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨a, b, haY, hbQ, rfl⟩
  have hbG := ((AXIOMS.sep_iff _ _ b).mp (hQsub b hbQ)).2
  exact hbG _ (ZFMISC_1.th87.mpr ⟨haY, (TARSKI.def1 b b).mpr rfl⟩)

/-- `BORSUK_3:19` — Under the hypotheses of `Th18` with `X` also compact,
    there is a finite subcover `C ⊆ R` of `X`. -/
theorem th19 {X Y : PRE_TOPC.TopStruct.{u}} {R F : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hXcomp : COMPTS_1.isCompact X) (hYcomp : COMPTS_1.isCompact Y)
    (hFfam : SETFAM_1.isSubsetFamily F (BORSUK_1.prodTop Y X).carrier)
    (hFcov : SETFAM_1.isCover F (BORSUK_1.prodTop Y X).carrier)
    (hFopen : TOPS_2.isOpenFamily (BORSUK_1.prodTop Y X) F)
    (hR : R = AXIOMS.sep X.topology
      (fun Q => ∃ FQ, FQ ⊆ F ∧ FINSET_1.isFinite FQ ∧
        ZFMISC_1.product Y.carrier Q ⊆ TARSKI.union FQ)) :
    ∃ C, SETFAM_1.isSubsetFamily C X.carrier ∧ C ⊆ R ∧ FINSET_1.isFinite C ∧
      SETFAM_1.isCover C X.carrier := by
  have ⟨hRopen, hRcov⟩ := th18 hX hY hYcomp hFfam hFcov hFopen hR
  have hRfam : SETFAM_1.isSubsetFamily R X.carrier :=
    fun Q hQ => X.topology_family Q (hRopen Q hQ)
  obtain ⟨C, hCfam, hCR, hCcov, hCfin⟩ := hXcomp R hRfam hRcov hRopen
  exact ⟨C, hCfam, hCR, hCfin, hCcov⟩

/-- `BORSUK_3:20` — Every open cover `F` of `[:Y, X:]` (for compact `X, Y`)
    has a finite subcover `G ⊆ F`. -/
theorem th20 {X Y : PRE_TOPC.TopStruct.{u}} {F : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hXcomp : COMPTS_1.isCompact X) (hYcomp : COMPTS_1.isCompact Y)
    (hFfam : SETFAM_1.isSubsetFamily F (BORSUK_1.prodTop Y X).carrier)
    (hFcov : SETFAM_1.isCover F (BORSUK_1.prodTop Y X).carrier)
    (hFopen : TOPS_2.isOpenFamily (BORSUK_1.prodTop Y X) F) :
    ∃ G, SETFAM_1.isSubsetFamily G (BORSUK_1.prodTop Y X).carrier ∧
      G ⊆ F ∧ SETFAM_1.isCover G (BORSUK_1.prodTop Y X).carrier ∧ FINSET_1.isFinite G := by
  let R := AXIOMS.sep X.topology
    (fun Q => ∃ FQ, FQ ⊆ F ∧ FINSET_1.isFinite FQ ∧
      ZFMISC_1.product Y.carrier Q ⊆ TARSKI.union FQ)
  obtain ⟨C, _, hCR, hCfin, hCcov⟩ := th19 hX hY hXcomp hYcomp hFfam hFcov hFopen rfl
  classical
  have hex : ∀ Q, Q ∈ C → ∃ FQ, FQ ⊆ F ∧ FINSET_1.isFinite FQ ∧
      ZFMISC_1.product Y.carrier Q ⊆ TARSKI.union FQ :=
    fun Q hQ => ((AXIOMS.sep_iff _ _ Q).mp (hCR Q hQ)).2
  obtain ⟨f, hfn, hdom, hspec⟩ :=
    FUNCT_1.sch_Lambda C (fun Q => if h : Q ∈ C then Classical.choose (hex Q h) else ∅)
  let G := TARSKI.union (RELAT_1.rng f)
  have hGsubF : G ⊆ F := by
    intro U hU
    rcases (TARSKI.def4 _ U).mp hU with ⟨FQ, hUFQ, hFQrng⟩
    rcases (RELAT_1.rng_iff f FQ).mp hFQrng with ⟨Q, hQ⟩
    have hQC : Q ∈ C := hdom ▸ (RELAT_1.dom_iff f Q).mpr ⟨FQ, hQ⟩
    have hFQeq : FQ = Classical.choose (hex Q hQC) := by
      have := ((FUNCT_1.th1 hfn.2).mp hQ).2
      rw [hspec Q hQC, dite_eq_left hQC] at this; exact this
    rw [hFQeq] at hUFQ
    exact (Classical.choose_spec (hex Q hQC)).1 U hUFQ
  have hGfam : SETFAM_1.isSubsetFamily G (BORSUK_1.prodTop Y X).carrier :=
    fun U hU => hFfam U (hGsubF U hU)
  have hGfin : FINSET_1.isFinite G := by
    refine FINSET_1.th7.mp ⟨FINSET_1.th8 hfn (hdom.symm ▸ hCfin), fun FQ hFQ => ?_⟩
    rcases (RELAT_1.rng_iff f FQ).mp hFQ with ⟨Q, hQ⟩
    have hQC : Q ∈ C := hdom ▸ (RELAT_1.dom_iff f Q).mpr ⟨FQ, hQ⟩
    have hFQeq : FQ = Classical.choose (hex Q hQC) := by
      have := ((FUNCT_1.th1 hfn.2).mp hQ).2
      rw [hspec Q hQC, dite_eq_left hQC] at this; exact this
    rw [hFQeq]; exact (Classical.choose_spec (hex Q hQC)).2.1
  have hGcov : SETFAM_1.isCover G (BORSUK_1.prodTop Y X).carrier := by
    intro p hp
    rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨y, x, hyY, hxX, rfl⟩
    rcases (TARSKI.def4 C x).mp (hCcov x hxX) with ⟨Q, hxQ, hQC⟩
    have hFQ := Classical.choose_spec (hex Q hQC)
    have hpU : TARSKI.pair y x ∈ TARSKI.union (Classical.choose (hex Q hQC)) :=
      hFQ.2.2 _ (ZFMISC_1.th87.mpr ⟨hyY, hxQ⟩)
    rcases (TARSKI.def4 _ _).mp hpU with ⟨U, hpU', hUFQ⟩
    have hFQrng : Classical.choose (hex Q hQC) ∈ RELAT_1.rng f := by
      have h1 := FUNCT_1.th3 hfn.2 (hdom.symm ▸ hQC)
      rwa [hspec Q hQC, dite_eq_left hQC] at h1
    exact (TARSKI.def4 G _).mpr ⟨U, hpU', (TARSKI.def4 _ U).mpr ⟨_, hUFQ, hFQrng⟩⟩
  exact ⟨G, hGfam, hGsubF, hGcov, hGfin⟩

/-- `BORSUK_3:Lm5` & product compactness cluster: `[:T1, T2:]` is compact for compact
    topological spaces `T1, T2`. -/
theorem lm5 {T1 T2 : PRE_TOPC.TopStruct.{u}}
    (hT1 : PRE_TOPC.isTopSpace T1) (hT2 : PRE_TOPC.isTopSpace T2)
    (hC1 : COMPTS_1.isCompact T1) (hC2 : COMPTS_1.isCompact T2) :
    COMPTS_1.isCompact (BORSUK_1.prodTop T1 T2) :=
  fun _ hFfam hFcov hFopen => th20 hT2 hT1 hC2 hC1 hFfam hFcov hFopen

/-- Cluster registration: `[:T1, T2:]` is compact for any compact `TopSpace`s `T1, T2`. -/
theorem prodTop_isCompact {T1 T2 : PRE_TOPC.TopStruct.{u}}
    (hT1 : PRE_TOPC.isTopSpace T1) (hT2 : PRE_TOPC.isTopSpace T2)
    (hC1 : COMPTS_1.isCompact T1) (hC2 : COMPTS_1.isCompact T2) :
    COMPTS_1.isCompact (BORSUK_1.prodTop T1 T2) :=
  lm5 hT1 hT2 hC1 hC2

/-! ## Products of Subspaces and Compact Subsets (`Lm6`, `Th21`–`Th23`, clusters) -/

/-- `BORSUK_3:Lm6` — If `XV` is a subspace of `X`, then `[:XV, Y:]` is a subspace of `[:X, Y:]`. -/
theorem lm6 {X Y XV : PRE_TOPC.TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hSub : PRE_TOPC.isSubSpace XV X) :
    PRE_TOPC.isSubSpace (BORSUK_1.prodTop XV Y) (BORSUK_1.prodTop X Y) := by
  have hXV : PRE_TOPC.isTopSpace XV := PRE_TOPC.subSpace_isTopSpace hX hSub
  have hCarSub : (BORSUK_1.prodTop XV Y).carrier ⊆ (BORSUK_1.prodTop X Y).carrier :=
    ZFMISC_1.th96 hSub.1 (fun _ h => h)
  refine ⟨hCarSub, fun P hPsub => ?_⟩
  constructor
  · intro hPo
    rcases (BORSUK_1.th5 hXV hY hPsub).mp hPo with ⟨A, _, hPA, hA⟩
    let B := AXIOMS.sep (BORSUK_1.prodRects X Y)
      (fun R => R ∩ (BORSUK_1.prodTop XV Y).carrier ⊆ P)
    let Q := TARSKI.union B
    have hQsub : Q ⊆ (BORSUK_1.prodTop X Y).carrier := by
      intro p hp
      rcases (TARSKI.def4 B p).mp hp with ⟨R, hpR, hRB⟩
      have hRect := ((AXIOMS.sep_iff _ _ R).mp hRB).1
      exact ((ZFMISC_1.def1 _ _).mp ((AXIOMS.sep_iff _ _ R).mp hRect).1) p hpR
    have hQo : PRE_TOPC.isOpen (BORSUK_1.prodTop X Y) Q := by
      refine (BORSUK_1.th5 hX hY hQsub).mpr ⟨B, ?_, rfl, ?_⟩
      · intro R hRB
        exact ((AXIOMS.sep_iff _ _ R).mp ((AXIOMS.sep_iff _ _ R).mp hRB).1).1
      · intro R hRB
        rcases (BORSUK_1.mem_prodRects hX hY).mp ((AXIOMS.sep_iff _ _ R).mp hRB).1 with
          ⟨X1, Y1, hX1o, hY1o, rfl⟩
        exact ⟨X1, Y1, (ZFMISC_1.def1 _ _).mp (X.topology_family _ hX1o),
               (ZFMISC_1.def1 _ _).mp (Y.topology_family _ hY1o), rfl, hX1o, hY1o⟩
    refine ⟨Q, hQsub, hQo, ?_⟩
    apply XBOOLE_0.eq_iff_subset.mpr
    constructor
    · intro p hpP
      have hpCar := hPsub p hpP
      refine (XBOOLE_0.def4 Q _ p).mpr ⟨?_, hpCar⟩
      rw [hPA] at hpP
      rcases (TARSKI.def4 A p).mp hpP with ⟨e, hpe, heA⟩
      rcases hA e heA with ⟨V1, Y1, hV1, hY1, rfl, hV1o, hY1o⟩
      rcases (hSub.2 V1 hV1).mp hV1o with ⟨U1, hU1X, hU1o, hV1eq⟩
      refine (TARSKI.def4 B p).mpr ⟨ZFMISC_1.product U1 Y1, ?_,
        (AXIOMS.sep_iff _ _ _).mpr ⟨(BORSUK_1.mem_prodRects hX hY).mpr ⟨U1, Y1, hU1o, hY1o, rfl⟩,
          fun q hq => ?_⟩⟩
      · rcases (ZFMISC_1.def2 _ _ p).mp hpe with ⟨a, b, ha, hb, rfl⟩
        rw [hV1eq] at ha
        exact ZFMISC_1.th87.mpr ⟨((XBOOLE_0.def4 U1 _ a).mp ha).1, hb⟩
      · have ⟨hqR, hqC⟩ := (XBOOLE_0.def4 _ _ q).mp hq
        rcases (ZFMISC_1.def2 _ _ q).mp hqR with ⟨a, b, haU, hb, rfl⟩
        have haXV : a ∈ XV.carrier := (ZFMISC_1.th87.mp hqC).1
        have haV1 : a ∈ V1 := hV1eq.symm ▸ (XBOOLE_0.def4 U1 _ a).mpr ⟨haU, haXV⟩
        rw [hPA]; exact (TARSKI.def4 A _).mpr ⟨_, ZFMISC_1.th87.mpr ⟨haV1, hb⟩, heA⟩
    · intro p hp
      have ⟨hpQ, hpC⟩ := (XBOOLE_0.def4 Q _ p).mp hp
      rcases (TARSKI.def4 B p).mp hpQ with ⟨R, hpR, hRB⟩
      exact ((AXIOMS.sep_iff _ _ R).mp hRB).2 p ((XBOOLE_0.def4 R _ p).mpr ⟨hpR, hpC⟩)
  · rintro ⟨Q, hQsub, hQo, rfl⟩
    rcases (BORSUK_1.th5 hX hY hQsub).mp hQo with ⟨A, _, hQA, hA⟩
    let B := AXIOMS.sep (BORSUK_1.prodRects XV Y) (fun R => R ⊆ Q ∩ (BORSUK_1.prodTop XV Y).carrier)
    have hEq : Q ∩ (BORSUK_1.prodTop XV Y).carrier = TARSKI.union B := by
      apply XBOOLE_0.eq_iff_subset.mpr
      constructor
      · intro p hp
        have ⟨hpQ, hpC⟩ := (XBOOLE_0.def4 Q _ p).mp hp
        rw [hQA] at hpQ
        rcases (TARSKI.def4 A p).mp hpQ with ⟨e, hpe, heA⟩
        rcases hA e heA with ⟨U1, Y1, hU1, hY1, rfl, hU1o, hY1o⟩
        have hV1sub : U1 ∩ XV.carrier ⊆ XV.carrier := fun z hz => ((XBOOLE_0.def4 U1 _ z).mp hz).2
        have hV1o : PRE_TOPC.isOpen XV (U1 ∩ XV.carrier) :=
          (hSub.2 _ hV1sub).mpr ⟨U1, hU1, hU1o, rfl⟩
        rcases (ZFMISC_1.def2 _ _ p).mp hpe with ⟨a, b, haU, hb, rfl⟩
        have haXV : a ∈ XV.carrier := (ZFMISC_1.th87.mp hpC).1
        refine (TARSKI.def4 B _).mpr ⟨ZFMISC_1.product (U1 ∩ XV.carrier) Y1,
          ZFMISC_1.th87.mpr ⟨(XBOOLE_0.def4 U1 _ a).mpr ⟨haU, haXV⟩, hb⟩,
          (AXIOMS.sep_iff _ _ _).mpr ⟨(BORSUK_1.mem_prodRects hXV hY).mpr ⟨_, Y1, hV1o, hY1o, rfl⟩,
            fun q hq => ?_⟩⟩
        rcases (ZFMISC_1.def2 _ _ q).mp hq with ⟨a', b', ha', hb', rfl⟩
        have ⟨ha'U, ha'XV⟩ := (XBOOLE_0.def4 U1 _ a').mp ha'
        exact (XBOOLE_0.def4 Q _ _).mpr
          ⟨hQA.symm ▸ (TARSKI.def4 A _).mpr ⟨_, ZFMISC_1.th87.mpr ⟨ha'U, hb'⟩, heA⟩,
           ZFMISC_1.th87.mpr ⟨ha'XV, hY1 b' hb'⟩⟩
      · intro p hp
        rcases (TARSKI.def4 B p).mp hp with ⟨R, hpR, hRB⟩
        exact ((AXIOMS.sep_iff _ _ R).mp hRB).2 p hpR
    rw [hEq]
    refine (BORSUK_1.th5 hXV hY (hEq ▸ hPsub)).mpr ⟨B, ?_, rfl, ?_⟩
    · intro R hRB
      exact ((AXIOMS.sep_iff _ _ R).mp ((AXIOMS.sep_iff _ _ R).mp hRB).1).1
    · intro R hRB
      rcases (BORSUK_1.mem_prodRects hXV hY).mp ((AXIOMS.sep_iff _ _ R).mp hRB).1 with
        ⟨V1, Y1, hV1o, hY1o, rfl⟩
      exact ⟨V1, Y1, (ZFMISC_1.def1 _ _).mp (XV.topology_family _ hV1o),
             (ZFMISC_1.def1 _ _).mp (Y.topology_family _ hY1o), rfl, hV1o, hY1o⟩

/-- Helper: transitivity of `PRE_TOPC.isSubSpace`. -/
private theorem isSubSpace_trans {A B C : PRE_TOPC.TopStruct.{u}}
    (hAB : PRE_TOPC.isSubSpace A B) (hBC : PRE_TOPC.isSubSpace B C) :
    PRE_TOPC.isSubSpace A C := by
  refine ⟨fun x hx => hBC.1 x (hAB.1 x hx), fun P hPA => ?_⟩
  have hPB : P ⊆ B.carrier := fun x hx => hAB.1 x (hPA x hx)
  constructor
  · intro hPAo
    rcases (hAB.2 P hPA).mp hPAo with ⟨Q, hQB, hQBo, rfl⟩
    rcases (hBC.2 Q hQB).mp hQBo with ⟨R, hRC, hRCo, rfl⟩
    refine ⟨R, hRC, hRCo, ?_⟩
    apply XBOOLE_0.eq_iff_subset.mpr
    constructor
    · intro x hx
      have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ x).mp hx
      exact (XBOOLE_0.def4 R _ x).mpr ⟨((XBOOLE_0.def4 R _ x).mp h1).1, h2⟩
    · intro x hx
      have ⟨hxR, hxA⟩ := (XBOOLE_0.def4 R _ x).mp hx
      exact (XBOOLE_0.def4 _ _ x).mpr ⟨(XBOOLE_0.def4 R _ x).mpr ⟨hxR, hAB.1 x hxA⟩, hxA⟩
  · rintro ⟨R, hRC, hRCo, rfl⟩
    have hRBsub : R ∩ B.carrier ⊆ B.carrier := fun x hx => ((XBOOLE_0.def4 R _ x).mp hx).2
    have hRBo : PRE_TOPC.isOpen B (R ∩ B.carrier) := (hBC.2 _ hRBsub).mpr ⟨R, hRC, hRCo, rfl⟩
    refine (hAB.2 _ hPA).mpr ⟨R ∩ B.carrier, hRBsub, hRBo, ?_⟩
    apply XBOOLE_0.eq_iff_subset.mpr
    constructor
    · intro x hx
      have ⟨hxR, hxA⟩ := (XBOOLE_0.def4 R _ x).mp hx
      exact (XBOOLE_0.def4 _ _ x).mpr ⟨(XBOOLE_0.def4 R _ x).mpr ⟨hxR, hAB.1 x hxA⟩, hxA⟩
    · intro x hx
      have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ x).mp hx
      exact (XBOOLE_0.def4 R _ x).mpr ⟨((XBOOLE_0.def4 R _ x).mp h1).1, h2⟩

/-- `BORSUK_3:21` — If `XV` is a subspace of `X` and `YV` is a subspace of `Y`,
    then `[:XV, YV:]` is a subspace of `[:X, Y:]`. -/
theorem th21 {X Y XV YV : PRE_TOPC.TopStruct.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hXV : PRE_TOPC.isSubSpace XV X) (hYV : PRE_TOPC.isSubSpace YV Y) :
    PRE_TOPC.isSubSpace (BORSUK_1.prodTop XV YV) (BORSUK_1.prodTop X Y) := by
  have hXVt : PRE_TOPC.isTopSpace XV := PRE_TOPC.subSpace_isTopSpace hX hXV
  exact isSubSpace_trans (th15 hY hXVt hYV) (lm6 hX hY hXV)

/-- `BORSUK_3:22` — For `Z = [:W, V:]`, `[:Y|W, X|V:] = [:Y, X:]|Z`. -/
theorem th22 {X Y : PRE_TOPC.TopStruct.{u}} {V W Z : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (hY : PRE_TOPC.isTopSpace Y)
    (hV : V ⊆ X.carrier) (hW : W ⊆ Y.carrier)
    (hZ : Z = ZFMISC_1.product W V) :
    BORSUK_1.prodTop (PRE_TOPC.restrictTop Y W) (PRE_TOPC.restrictTop X V) =
      PRE_TOPC.restrictTop (BORSUK_1.prodTop Y X) Z := by
  have hZsub : Z ⊆ (BORSUK_1.prodTop Y X).carrier := hZ ▸ ZFMISC_1.th96 hW hV
  have h1 : PRE_TOPC.isSubSpace
      (BORSUK_1.prodTop (PRE_TOPC.restrictTop Y W) (PRE_TOPC.restrictTop X V))
      (BORSUK_1.prodTop Y X) :=
    th21 hY hX (PRE_TOPC.restrictTop_isSubSpace hW) (PRE_TOPC.restrictTop_isSubSpace hV)
  have h2 : PRE_TOPC.isSubSpace (PRE_TOPC.restrictTop (BORSUK_1.prodTop Y X) Z)
      (BORSUK_1.prodTop Y X) :=
    PRE_TOPC.restrictTop_isSubSpace hZsub
  apply subSpace_eq_of_carrier_eq h1 h2
  change ZFMISC_1.product (PRE_TOPC.restrictTop Y W).carrier (PRE_TOPC.restrictTop X V).carrier =
    (PRE_TOPC.restrictTop (BORSUK_1.prodTop Y X) Z).carrier
  rw [PRE_TOPC.restrictTop_carrier, PRE_TOPC.restrictTop_carrier, PRE_TOPC.restrictTop_carrier, hZ]

/-- Cluster registration: every `TopSpace` has an empty subset. -/
theorem exists_empty_subset (T : PRE_TOPC.TopStruct.{u}) :
    ∃ P : TarskiSet.{u}, P ⊆ T.carrier ∧ P = (∅ : TarskiSet.{u}) :=
  ⟨∅, fun _ h => False.elim ((XBOOLE_0.empty_iff _).mp h), rfl⟩

/-- Cluster registration: if `P` is a compact subset of `T`, then `T | P` is compact. -/
theorem restrictTop_compact_isCompact {T : PRE_TOPC.TopStruct.{u}} {P : TarskiSet.{u}}
    (hP : P ⊆ T.carrier) (hPcomp : COMPTS_1.isCompactSubset T P) :
    COMPTS_1.isCompact (PRE_TOPC.restrictTop T P) :=
  (COMPTS_1.th3 hP).mp hPcomp

/-- `BORSUK_3:23` — The product of two compact subsets is a compact subset of the product space. -/
theorem th23 {T1 T2 : PRE_TOPC.TopStruct.{u}} {S1 S2 : TarskiSet.{u}}
    (hT1 : PRE_TOPC.isTopSpace T1) (hT2 : PRE_TOPC.isTopSpace T2)
    (hS1 : S1 ⊆ T1.carrier) (hS2 : S2 ⊆ T2.carrier)
    (hC1 : COMPTS_1.isCompactSubset T1 S1) (hC2 : COMPTS_1.isCompactSubset T2 S2) :
    COMPTS_1.isCompactSubset (BORSUK_1.prodTop T1 T2) (ZFMISC_1.product S1 S2) := by
  have hSub : ZFMISC_1.product S1 S2 ⊆ (BORSUK_1.prodTop T1 T2).carrier :=
    ZFMISC_1.th96 hS1 hS2
  rw [COMPTS_1.th3 hSub, ← th22 hT2 hT1 hS2 hS1 rfl]
  exact prodTop_isCompact
    (PRE_TOPC.subSpace_isTopSpace hT1 (PRE_TOPC.restrictTop_isSubSpace hS1))
    (PRE_TOPC.subSpace_isTopSpace hT2 (PRE_TOPC.restrictTop_isSubSpace hS2))
    (restrictTop_compact_isCompact hS1 hC1)
    (restrictTop_compact_isCompact hS2 hC2)

end BORSUK_3

end
