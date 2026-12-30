module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.NUMBERS
public import MizarCCL.ORDINAL1
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.NAT_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.STRUCT_0
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_5
public import MizarCCL.FUNCT_6
public import MizarCCL.BINOP_1
public import MizarCCL.BINOP_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.SETWISEO
public import MizarCCL.FINSET_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3
public import MizarCCL.LATTICE2
public import MizarCCL.ALGSTR_0
public import MizarCCL.GROUP_1
public import MizarCCL.VECTSP_1
public import MizarCCL.MONOID_0

@[expose] public section

/-!
# MONOID_1 — Monoid of Multisets and Subsets

Translation of `vendor/mml/monoid_1.miz` (Grzegorz Bancerek, 1992).

- Updating: `apply3` (`Def1`), redefinitions for `Funcs`, `th1`, `sch_NonUniqFuncDEx`.
- Monoid of functions into a semigroup: `funcOp` (`Def2`, `(f, D).:A`), `th2`–`th16`,
  `funcMagma` / `funcLoopStr` (`Def3`, `.:(G, A)`), `th17`–`th25`, `lm1`, and cluster registrations.
- Monoid of multisets over a set: `MultiSet_over` (`Def4`), `isMultiset`, `th26`–`th30`,
  `chiElem` (`Def5`), `th31`–`th32`, `finiteMultiSet_over` (`Def6`), `th33`–`th35`,
  `seqMultiset` (`Def7`, `|.p.|`), `th36`–`th43`.
- Monoid of subsets of a semigroup: `boolOp` (`Def8`, `f.:^2`), `th44`–`th54`,
  `boolMagma` / `boolLoopStr` (`Def9`, `bool G`), `th55`–`th57`, and cluster registrations.
-/

namespace MONOID_1

universe u

attribute [local instance] Classical.propDecidable

private theorem eq_of_mem {X Y : TarskiSet.{u}} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  TARSKI.th1 h

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

theorem mem_of_elem {X x : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u}))
    (hx : SUBSET_1.isElement x X) : x ∈ X :=
  hx.elim (fun h => absurd (XBOOLE_0.empty_eq h.1) hX) And.right

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X :=
  Classical.byContradiction fun hall => h (XBOOLE_0.empty_eq hall)

private theorem pair_mem_prod {X Y x y : TarskiSet.{u}} (hx : x ∈ X) (hy : y ∈ Y) :
    TARSKI.pair x y ∈ ZFMISC_1.product X Y :=
  ZFMISC_1.th87.mpr ⟨hx, hy⟩

private theorem prod_ne_empty {X Y : TarskiSet.{u}}
    (hX : X ≠ (∅ : TarskiSet.{u})) (hY : Y ≠ (∅ : TarskiSet.{u})) :
    ZFMISC_1.product X Y ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨x, hx⟩ := exists_mem_of_ne_empty hX
  obtain ⟨y, hy⟩ := exists_mem_of_ne_empty hY
  intro h; have hp := pair_mem_prod hx hy; rw [h] at hp; exact not_mem_empty _ hp

private theorem mem_Funcs_iff {A D f : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u})) :
    f ∈ FUNCT_2.Funcs A D ↔ FUNCT_2.isFunctionOf f A D := by
  rw [FUNCT_2.def2]
  constructor
  · rintro ⟨g, hfun, rfl, hdom, hrng⟩
    refine ⟨PARTFUN1.partFunc_of hfun (fun z hz => hdom ▸ hz) hrng,
      ⟨fun _ => hdom, fun h => absurd h hD⟩⟩
  · intro hf
    exact ⟨f, hf.1.1, rfl, hf.2.1 hD, fun y hy => RELSET_1.relationOf_valued hf.1.2 y hy⟩

private theorem Funcs_ne_empty (A : TarskiSet.{u}) {D : TarskiSet.{u}}
    (hD : D ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.Funcs A D ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨d, hd⟩ := exists_mem_of_ne_empty hD
  have hm : FUNCOP_1.mapsTo A d ∈ FUNCT_2.Funcs A D := by
    rw [FUNCT_2.def2]
    refine ⟨_, FUNCOP_1.mapsTo_isFunction A d, rfl, FUNCOP_1.mapsTo_dom A d, fun y hy => ?_⟩
    rcases (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction A d).2).mp hy with ⟨x, hx, rfl⟩
    rw [FUNCOP_1.mapsTo_dom] at hx
    rw [FUNCOP_1.th7 hx]; exact hd
  intro h; rw [h] at hm; exact not_mem_empty _ hm

private theorem applied_isFunctionOf {A D1 D2 D f g1 g2 : TarskiSet.{u}}
    (hD1 : D1 ≠ (∅ : TarskiSet.{u})) (hD2 : D2 ≠ (∅ : TarskiSet.{u})) (hD : D ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f (ZFMISC_1.product D1 D2) D)
    (hg1 : FUNCT_2.isFunctionOf g1 A D1) (hg2 : FUNCT_2.isFunctionOf g2 A D2) :
    FUNCT_2.isFunctionOf (FUNCOP_1.applied f g1 g2) A D := by
  have hdom1 : RELAT_1.dom g1 = A := hg1.2.1 hD1
  have hdom2 : RELAT_1.dom g2 = A := hg2.2.1 hD2
  have hdomf : RELAT_1.dom f = ZFMISC_1.product D1 D2 := hf.2.1 hD
  have hfun : FUNCT_1.isFunction (FUNCOP_1.applied f g1 g2) :=
    FUNCOP_1.applied_isFunction hf.1.1 hg1.1.1 hg2.1.1
  have hdom : RELAT_1.dom (FUNCOP_1.applied f g1 g2) = A := by
    apply eq_of_mem; intro x
    rw [FUNCOP_1.applied, FUNCT_1.th11 (FUNCT_3.complex_isFunction g1 g2).2,
        FUNCT_3.complex_dom g1 g2, XBOOLE_0.def4, hdom1, hdom2]
    constructor
    · rintro ⟨⟨hx, _⟩, _⟩; exact hx
    · intro hx
      refine ⟨⟨hx, hx⟩, ?_⟩
      rw [FUNCT_3.th48 ((XBOOLE_0.def4 _ _ _).mpr ⟨hdom1.symm ▸ hx, hdom2.symm ▸ hx⟩), hdomf]
      exact pair_mem_prod (FUNCT_2.th5 hg1 hD1 hx) (FUNCT_2.th5 hg2 hD2 hx)
  refine ⟨PARTFUN1.partFunc_of hfun (fun z hz => hdom ▸ hz) ?_,
    ⟨fun _ => hdom, fun h => absurd h hD⟩⟩
  intro y hy
  rcases (FUNCT_1.def3 hfun.2).mp hy with ⟨x, hx, rfl⟩
  rw [FUNCOP_1.th22 hf.1.1 hg1.1.1 hg2.1.1 hx]
  rw [hdom] at hx
  exact FUNCT_2.th5 hf hD (pair_mem_prod (FUNCT_2.th5 hg1 hD1 hx) (FUNCT_2.th5 hg2 hD2 hx))

private theorem applied_apply_mem {A D1 D2 D f g1 g2 x : TarskiSet.{u}}
    (hD1 : D1 ≠ (∅ : TarskiSet.{u})) (hD2 : D2 ≠ (∅ : TarskiSet.{u})) (hD : D ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f (ZFMISC_1.product D1 D2) D)
    (hg1 : FUNCT_2.isFunctionOf g1 A D1) (hg2 : FUNCT_2.isFunctionOf g2 A D2)
    (hx : x ∈ A) :
    FUNCT_1.apply (FUNCOP_1.applied f g1 g2) x =
      FUNCT_1.apply f (TARSKI.pair (FUNCT_1.apply g1 x) (FUNCT_1.apply g2 x)) := by
  have hfg := applied_isFunctionOf hD1 hD2 hD hf hg1 hg2
  have hxd : x ∈ RELAT_1.dom (FUNCOP_1.applied f g1 g2) := (hfg.2.1 hD).symm ▸ hx
  exact FUNCOP_1.th22 hf.1.1 hg1.1.1 hg2.1.1 hxd

/-! ## Updating (`Def1`, redefinitions, `Th1`, `NonUniqFuncDEx`) -/

/-- `MONOID_1:def 1` — `f..(x1, x2, y) = f..([x1, x2], y) = (f.([x1, x2])).y`. -/
noncomputable def apply3 (f x1 x2 y : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (FUNCT_1.apply f (TARSKI.pair x1 x2)) y

/-- Redefinition: `f..(x1, x2, x) ∈ D` when `f : [:D1, D2:] → Funcs(A, D)`. -/
theorem apply3_mem {A D1 D2 D f x1 x2 x : TarskiSet.{u}}
    (hD : D ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f (ZFMISC_1.product D1 D2) (FUNCT_2.Funcs A D))
    (hx1 : x1 ∈ D1) (hx2 : x2 ∈ D2) (hx : x ∈ A) :
    apply3 f x1 x2 x ∈ D := by
  have hFne : FUNCT_2.Funcs A D ≠ ∅ := Funcs_ne_empty A hD
  have hfx : FUNCT_1.apply f (TARSKI.pair x1 x2) ∈ FUNCT_2.Funcs A D :=
    FUNCT_2.th5 hf hFne (pair_mem_prod hx1 hx2)
  have hfun : FUNCT_2.isFunctionOf (FUNCT_1.apply f (TARSKI.pair x1 x2)) A D :=
    (mem_Funcs_iff hD).mp hfx
  exact FUNCT_2.th5 hfun hD hx

/-- Redefinition: `f.:(g1, g2) ∈ Funcs(A, D)`. -/
theorem applied_mem_Funcs {A D1 D2 D f g1 g2 : TarskiSet.{u}}
    (hD1 : D1 ≠ (∅ : TarskiSet.{u})) (hD2 : D2 ≠ (∅ : TarskiSet.{u})) (hD : D ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f (ZFMISC_1.product D1 D2) D)
    (hg1 : FUNCT_2.isFunctionOf g1 A D1) (hg2 : FUNCT_2.isFunctionOf g2 A D2) :
    FUNCOP_1.applied f g1 g2 ∈ FUNCT_2.Funcs A D :=
  (mem_Funcs_iff hD).mpr (applied_isFunctionOf hD1 hD2 hD hf hg1 hg2)

/-- Redefinition: `A --> d ∈ Funcs(A, D)`. -/
theorem mapsTo_mem_Funcs {A D d : TarskiSet.{u}} (hd : d ∈ D) :
    FUNCOP_1.mapsTo A d ∈ FUNCT_2.Funcs A D := by
  rw [FUNCT_2.def2]
  refine ⟨_, FUNCOP_1.mapsTo_isFunction A d, rfl, FUNCOP_1.mapsTo_dom A d, fun y hy => ?_⟩
  rcases (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction A d).2).mp hy with ⟨x, hx, rfl⟩
  rw [FUNCOP_1.mapsTo_dom] at hx
  rw [FUNCOP_1.th7 hx]; exact hd

/-- Redefinition: `f[;](d, g) ∈ Funcs(A, D)`. -/
theorem appliedLeft_mem_Funcs {A D1 D2 D f d g : TarskiSet.{u}}
    (hD1 : D1 ≠ (∅ : TarskiSet.{u})) (hD2 : D2 ≠ (∅ : TarskiSet.{u})) (hD : D ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f (ZFMISC_1.product D1 D2) D)
    (hd : d ∈ D1) (hg : FUNCT_2.isFunctionOf g A D2) :
    FUNCOP_1.appliedLeft f d g ∈ FUNCT_2.Funcs A D := by
  have hm : FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo A d) A D1 :=
    (mem_Funcs_iff hD1).mp (mapsTo_mem_Funcs hd)
  have hdomg : RELAT_1.dom g = A := hg.2.1 hD2
  have heq : FUNCOP_1.appliedLeft f d g = FUNCOP_1.applied f (FUNCOP_1.mapsTo A d) g := by
    rw [← hdomg]; rfl
  rw [heq]
  exact applied_mem_Funcs hD1 hD2 hD hf hm hg

/-- Redefinition: `f[:](g, d) ∈ Funcs(A, D)`. -/
theorem appliedRight_mem_Funcs {A D1 D2 D f g d : TarskiSet.{u}}
    (hD1 : D1 ≠ (∅ : TarskiSet.{u})) (hD2 : D2 ≠ (∅ : TarskiSet.{u})) (hD : D ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f (ZFMISC_1.product D1 D2) D)
    (hg : FUNCT_2.isFunctionOf g A D1) (hd : d ∈ D2) :
    FUNCOP_1.appliedRight f g d ∈ FUNCT_2.Funcs A D := by
  have hm : FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo A d) A D2 :=
    (mem_Funcs_iff hD2).mp (mapsTo_mem_Funcs hd)
  have hdomg : RELAT_1.dom g = A := hg.2.1 hD1
  have heq : FUNCOP_1.appliedRight f g d = FUNCOP_1.applied f g (FUNCOP_1.mapsTo A d) := by
    rw [← hdomg]; rfl
  rw [heq]
  exact applied_mem_Funcs hD1 hD2 hD hf hg hm

/-- `MONOID_1:1` (`Th1`) — `(f|X)*g = f*(X|`g)`, i.e., `RELAT_1.comp g (RELAT_1.restrict f X) = RELAT_1.comp (RELAT_1.restrictRng X g) f`. -/
theorem th1 {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (X : TarskiSet.{u}) :
    RELAT_1.comp g (RELAT_1.restrict f X) = RELAT_1.comp (RELAT_1.restrictRng X g) f := by
  have hrf : FUNCT_1.isFunction (RELAT_1.restrict f X) := FUNCT_1.restrict_isFunction hf
  have hrg : FUNCT_1.isFunction (RELAT_1.restrictRng X g) := FUNCT_1.restrictRng_isFunction hg
  have hL : FUNCT_1.isFunction (RELAT_1.comp g (RELAT_1.restrict f X)) :=
    FUNCT_1.comp_isFunction hg hrf
  have hR : FUNCT_1.isFunction (RELAT_1.comp (RELAT_1.restrictRng X g) f) :=
    FUNCT_1.comp_isFunction hrg hf
  apply FUNCT_1.th2 hL hR
  · apply eq_of_mem; intro x
    rw [FUNCT_1.th11 hg.2, FUNCT_1.th11 hrg.2, RELAT_1.th61, FUNCT_1.th54 hg]
    constructor
    · rintro ⟨hxg, hgx⟩
      have ⟨hgf, hgX⟩ := (XBOOLE_0.def4 _ _ _).mp hgx
      have hxc : x ∈ RELAT_1.dom (RELAT_1.restrictRng X g) := (FUNCT_1.th54 hg).mpr ⟨hxg, hgX⟩
      refine ⟨⟨hxg, hgX⟩, ?_⟩
      rwa [FUNCT_1.th55 hg hxc]
    · rintro ⟨⟨hxg, hgX⟩, hgf⟩
      have hxc : x ∈ RELAT_1.dom (RELAT_1.restrictRng X g) := (FUNCT_1.th54 hg).mpr ⟨hxg, hgX⟩
      rw [FUNCT_1.th55 hg hxc] at hgf
      exact ⟨hxg, (XBOOLE_0.def4 _ _ _).mpr ⟨hgf, hgX⟩⟩
  · intro x hx
    have ⟨hxg, hgx⟩ := (FUNCT_1.th11 hg.2).mp hx
    rw [RELAT_1.th61] at hgx
    have ⟨_, hgX⟩ := (XBOOLE_0.def4 _ _ _).mp hgx
    have hxc : x ∈ RELAT_1.dom (RELAT_1.restrictRng X g) := (FUNCT_1.th54 hg).mpr ⟨hxg, hgX⟩
    rw [FUNCT_1.th13 hg.2 hrf.2 hxg, FUNCT_1.th13 hrg.2 hf.2 hxc,
        FUNCT_1.th49 hf.2 hgX, FUNCT_1.th55 hg hxc]

/-- `MONOID_1:sch 1` (`NonUniqFuncDEx`) — choice function scheme `X → Y`. -/
theorem sch_NonUniqFuncDEx (X Y : TarskiSet.{u}) (hY : Y ≠ (∅ : TarskiSet.{u}))
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (h : ∀ x, x ∈ X → ∃ y, y ∈ Y ∧ P x y) :
    ∃ f, FUNCT_2.isFunctionOf f X Y ∧ ∀ x, x ∈ X → P x (FUNCT_1.apply f x) := by
  let F : TarskiSet.{u} → TarskiSet.{u} := fun x =>
    if hx : x ∈ X then Classical.choose (h x hx) else Classical.choose (exists_mem_of_ne_empty hY)
  obtain ⟨f, hfun, hdom, happ⟩ := FUNCT_1.sch_Lambda X F
  have hmem : ∀ x, x ∈ X → F x ∈ Y ∧ P x (F x) := fun x hx => by
    simp only [F, dite_eq_left hx]
    exact Classical.choose_spec (h x hx)
  refine ⟨f, ⟨PARTFUN1.partFunc_of hfun (hdom ▸ fun _ hx => hx) ?_,
    ⟨fun _ => hdom, fun he => absurd he hY⟩⟩, fun x hx => ?_⟩
  · intro y hy
    rcases (FUNCT_1.def3 hfun.2).mp hy with ⟨x, hx, rfl⟩
    rw [hdom] at hx
    rw [happ x hx]
    exact (hmem x hx).1
  · rw [happ x hx]
    exact (hmem x hx).2

/-! ## Monoid of Functions into a Semigroup (`Def2`–`Def3`, `Th2`–`Th25`) -/

theorem funcOp_exists {D1 D2 D : TarskiSet.{u}}
    (hD1 : D1 ≠ (∅ : TarskiSet.{u})) (hD2 : D2 ≠ (∅ : TarskiSet.{u})) (hD : D ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f (ZFMISC_1.product D1 D2) D)
    (A : TarskiSet.{u}) :
    ∃ h : TarskiSet.{u},
      FUNCT_2.isFunctionOf h
        (ZFMISC_1.product (FUNCT_2.Funcs A D1) (FUNCT_2.Funcs A D2)) (FUNCT_2.Funcs A D) ∧
      ∀ f1 f2, f1 ∈ FUNCT_2.Funcs A D1 → f2 ∈ FUNCT_2.Funcs A D2 →
        FUNCT_1.apply h (TARSKI.pair f1 f2) = FUNCOP_1.applied f f1 f2 := by
  let Dom := ZFMISC_1.product (FUNCT_2.Funcs A D1) (FUNCT_2.Funcs A D2)
  obtain ⟨h, hfun, hdom, happ⟩ := FUNCT_1.sch_Lambda Dom
    (fun p => FUNCOP_1.applied f (XTUPLE_0.fst p) (XTUPLE_0.snd p))
  have hFne : FUNCT_2.Funcs A D ≠ ∅ := Funcs_ne_empty A hD
  refine ⟨h, ⟨PARTFUN1.partFunc_of hfun (hdom ▸ fun _ hp => hp) ?_,
    ⟨fun _ => hdom, fun he => absurd he hFne⟩⟩, ?_⟩
  · intro y hy
    rcases (FUNCT_1.def3 hfun.2).mp hy with ⟨p, hp, rfl⟩
    rw [hdom] at hp
    obtain ⟨f1, f2, hf1, hf2, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    rw [happ _ hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact applied_mem_Funcs hD1 hD2 hD hf ((mem_Funcs_iff hD1).mp hf1) ((mem_Funcs_iff hD2).mp hf2)
  · intro f1 f2 hf1 hf2
    have hp : TARSKI.pair f1 f2 ∈ Dom := pair_mem_prod hf1 hf2
    rw [happ _ hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- `MONOID_1:def 2` — `(f, D).:A`, pointwise lifting of `f : [:D1, D2:] → D` to `Funcs(A, -)`. -/
noncomputable def funcOp (D1 D2 _D f A : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda
    (ZFMISC_1.product (FUNCT_2.Funcs A D1) (FUNCT_2.Funcs A D2))
    (fun p => FUNCOP_1.applied f (XTUPLE_0.fst p) (XTUPLE_0.snd p)))

theorem funcOp_isFunctionOf {D1 D2 D f : TarskiSet.{u}}
    (hD1 : D1 ≠ (∅ : TarskiSet.{u})) (hD2 : D2 ≠ (∅ : TarskiSet.{u})) (hD : D ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f (ZFMISC_1.product D1 D2) D) (A : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (funcOp D1 D2 D f A)
      (ZFMISC_1.product (FUNCT_2.Funcs A D1) (FUNCT_2.Funcs A D2)) (FUNCT_2.Funcs A D) := by
  have ⟨hfun, hdom, happ⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product (FUNCT_2.Funcs A D1) (FUNCT_2.Funcs A D2))
    (fun p => FUNCOP_1.applied f (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
  have hFne : FUNCT_2.Funcs A D ≠ ∅ := Funcs_ne_empty A hD
  refine ⟨PARTFUN1.partFunc_of hfun (hdom ▸ fun _ hp => hp) ?_,
    ⟨fun _ => hdom, fun he => absurd he hFne⟩⟩
  intro y hy
  rcases (FUNCT_1.def3 hfun.2).mp hy with ⟨p, hp, rfl⟩
  rw [hdom] at hp
  obtain ⟨f1, f2, hf1, hf2, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
  rw [happ _ hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact applied_mem_Funcs hD1 hD2 hD hf ((mem_Funcs_iff hD1).mp hf1) ((mem_Funcs_iff hD2).mp hf2)

theorem def2 {D1 D2 D f A f1 f2 : TarskiSet.{u}}
    (hf1 : f1 ∈ FUNCT_2.Funcs A D1) (hf2 : f2 ∈ FUNCT_2.Funcs A D2) :
    FUNCT_1.apply (funcOp D1 D2 D f A) (TARSKI.pair f1 f2) = FUNCOP_1.applied f f1 f2 := by
  have ⟨_, _, happ⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product (FUNCT_2.Funcs A D1) (FUNCT_2.Funcs A D2))
    (fun p => FUNCOP_1.applied f (XTUPLE_0.fst p) (XTUPLE_0.snd p)))
  have hp := pair_mem_prod hf1 hf2
  rw [funcOp, happ _ hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- `MONOID_1:2` (`Th2`) — `((f, D).:A)..(f1, f2, x) = f.(f1.x, f2.x)`. -/
theorem th2 {D1 D2 D f A f1 f2 x : TarskiSet.{u}}
    (hD1 : D1 ≠ (∅ : TarskiSet.{u})) (hD2 : D2 ≠ (∅ : TarskiSet.{u})) (hD : D ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f (ZFMISC_1.product D1 D2) D)
    (hf1 : FUNCT_2.isFunctionOf f1 A D1) (hf2 : FUNCT_2.isFunctionOf f2 A D2)
    (hx : x ∈ A) :
    apply3 (funcOp D1 D2 D f A) f1 f2 x =
      FUNCT_1.apply f (TARSKI.pair (FUNCT_1.apply f1 x) (FUNCT_1.apply f2 x)) := by
  rw [apply3, def2 ((mem_Funcs_iff hD1).mpr hf1) ((mem_Funcs_iff hD2).mpr hf2)]
  exact applied_apply_mem hD1 hD2 hD hf hf1 hf2 hx

private theorem funcs_eq_of_apply {A D f g : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f A D) (hg : FUNCT_2.isFunctionOf g A D)
    (h : ∀ x, x ∈ A → FUNCT_1.apply f x = FUNCT_1.apply g x) : f = g :=
  FUNCT_1.th2 hf.1.1 hg.1.1 ((hf.2.1 hD).trans (hg.2.1 hD).symm)
    (fun x hx => h x ((hf.2.1 hD) ▸ hx))

/-- `MONOID_1:3` (`Th3`) — `o is commutative → o.:(f, g) = o.:(g, f)`. -/
theorem th3 {D A o f g : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (ho : BINOP_1.isBinOp o D) (hcomm : BINOP_1.isCommutative o D)
    (hf : FUNCT_2.isFunctionOf f A D) (hg : FUNCT_2.isFunctionOf g A D) :
    FUNCOP_1.applied o f g = FUNCOP_1.applied o g f := by
  apply funcs_eq_of_apply hD (applied_isFunctionOf hD hD hD ho hf hg)
    (applied_isFunctionOf hD hD hD ho hg hf)
  intro x hx
  rw [applied_apply_mem hD hD hD ho hf hg hx, applied_apply_mem hD hD hD ho hg hf hx]
  exact hcomm _ _ (SUBSET_1.isElement_of (FUNCT_2.th5 hf hD hx))
    (SUBSET_1.isElement_of (FUNCT_2.th5 hg hD hx))

/-- `MONOID_1:4` (`Th4`) — `o is associative → o.:(o.:(f, g), h) = o.:(f, o.:(g, h))`. -/
theorem th4 {D A o f g h : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (ho : BINOP_1.isBinOp o D) (hassoc : BINOP_1.isAssociative o D)
    (hf : FUNCT_2.isFunctionOf f A D) (hg : FUNCT_2.isFunctionOf g A D)
    (hh : FUNCT_2.isFunctionOf h A D) :
    FUNCOP_1.applied o (FUNCOP_1.applied o f g) h =
      FUNCOP_1.applied o f (FUNCOP_1.applied o g h) := by
  have hfg := applied_isFunctionOf hD hD hD ho hf hg
  have hgh := applied_isFunctionOf hD hD hD ho hg hh
  apply funcs_eq_of_apply hD (applied_isFunctionOf hD hD hD ho hfg hh)
    (applied_isFunctionOf hD hD hD ho hf hgh)
  intro x hx
  rw [applied_apply_mem hD hD hD ho hfg hh hx,
      applied_apply_mem hD hD hD ho hf hgh hx,
      applied_apply_mem hD hD hD ho hf hg hx,
      applied_apply_mem hD hD hD ho hg hh hx]
  exact (hassoc _ _ _ (SUBSET_1.isElement_of (FUNCT_2.th5 hf hD hx))
    (SUBSET_1.isElement_of (FUNCT_2.th5 hg hD hx))
    (SUBSET_1.isElement_of (FUNCT_2.th5 hh hD hx))).symm

/-- `MONOID_1:5` (`Th5`) — `a is_a_unity_wrt o → o[;](a, f) = f ∧ o[:](f, a) = f`. -/
theorem th5 {D A o a f : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (ho : BINOP_1.isBinOp o D) (ha : a ∈ D) (hu : BINOP_1.is_a_unity_wrt a o D)
    (hf : FUNCT_2.isFunctionOf f A D) :
    FUNCOP_1.appliedLeft o a f = f ∧ FUNCOP_1.appliedRight o f a = f := by
  have hm : FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo A a) A D :=
    (mem_Funcs_iff hD).mp (mapsTo_mem_Funcs ha)
  have hdomf : RELAT_1.dom f = A := hf.2.1 hD
  constructor
  · have heq : FUNCOP_1.appliedLeft o a f = FUNCOP_1.applied o (FUNCOP_1.mapsTo A a) f := by
      rw [← hdomf]; rfl
    rw [heq]
    apply funcs_eq_of_apply hD (applied_isFunctionOf hD hD hD ho hm hf) hf
    intro x hx
    rw [applied_apply_mem hD hD hD ho hm hf hx, FUNCOP_1.th7 hx]
    exact hu.1 _ (SUBSET_1.isElement_of (FUNCT_2.th5 hf hD hx))
  · have heq : FUNCOP_1.appliedRight o f a = FUNCOP_1.applied o f (FUNCOP_1.mapsTo A a) := by
      rw [← hdomf]; rfl
    rw [heq]
    apply funcs_eq_of_apply hD (applied_isFunctionOf hD hD hD ho hf hm) hf
    intro x hx
    rw [applied_apply_mem hD hD hD ho hf hm hx, FUNCOP_1.th7 hx]
    exact hu.2 _ (SUBSET_1.isElement_of (FUNCT_2.th5 hf hD hx))

/-- `MONOID_1:6` (`Th6`) — `o is idempotent → o.:(f, f) = f`. -/
theorem th6 {D A o f : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (ho : BINOP_1.isBinOp o D) (hid : BINOP_1.isIdempotent o D)
    (hf : FUNCT_2.isFunctionOf f A D) :
    FUNCOP_1.applied o f f = f := by
  apply funcs_eq_of_apply hD (applied_isFunctionOf hD hD hD ho hf hf) hf
  intro x hx
  rw [applied_apply_mem hD hD hD ho hf hf hx]
  exact hid _ (SUBSET_1.isElement_of (FUNCT_2.th5 hf hD hx))

/-- `MONOID_1:7` (`Th7`) — `o is commutative → (o, D).:A is commutative`. -/
theorem th7 {D A o : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (ho : BINOP_1.isBinOp o D) (hcomm : BINOP_1.isCommutative o D) :
    BINOP_1.isCommutative (funcOp D D D o A) (FUNCT_2.Funcs A D) := by
  intro f g hf hg
  have hf' : f ∈ FUNCT_2.Funcs A D := mem_of_elem (Funcs_ne_empty A hD) hf
  have hg' : g ∈ FUNCT_2.Funcs A D := mem_of_elem (Funcs_ne_empty A hD) hg
  simp only [BINOP_1.apply2]; rw [def2 hf' hg', def2 hg' hf']
  exact th3 hD ho hcomm ((mem_Funcs_iff hD).mp hf') ((mem_Funcs_iff hD).mp hg')

/-- `MONOID_1:8` (`Th8`) — `o is associative → (o, D).:A is associative`. -/
theorem th8 {D A o : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (ho : BINOP_1.isBinOp o D) (hassoc : BINOP_1.isAssociative o D) :
    BINOP_1.isAssociative (funcOp D D D o A) (FUNCT_2.Funcs A D) := by
  intro f g h hf hg hh
  have hf' : f ∈ FUNCT_2.Funcs A D := mem_of_elem (Funcs_ne_empty A hD) hf
  have hg' : g ∈ FUNCT_2.Funcs A D := mem_of_elem (Funcs_ne_empty A hD) hg
  have hh' : h ∈ FUNCT_2.Funcs A D := mem_of_elem (Funcs_ne_empty A hD) hh
  have hfg' : FUNCOP_1.applied o f g ∈ FUNCT_2.Funcs A D :=
    applied_mem_Funcs hD hD hD ho ((mem_Funcs_iff hD).mp hf') ((mem_Funcs_iff hD).mp hg')
  have hgh' : FUNCOP_1.applied o g h ∈ FUNCT_2.Funcs A D :=
    applied_mem_Funcs hD hD hD ho ((mem_Funcs_iff hD).mp hg') ((mem_Funcs_iff hD).mp hh')
  simp only [BINOP_1.apply2]; rw [def2 hf' hg', def2 hg' hh', def2 hf' hgh', def2 hfg' hh']
  exact (th4 hD ho hassoc ((mem_Funcs_iff hD).mp hf') ((mem_Funcs_iff hD).mp hg')
    ((mem_Funcs_iff hD).mp hh')).symm

/-- `MONOID_1:9` (`Th9`) — `a is_a_unity_wrt o → A --> a is_a_unity_wrt (o, D).:A`. -/
theorem th9 {D A o a : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (ho : BINOP_1.isBinOp o D) (ha : a ∈ D) (hu : BINOP_1.is_a_unity_wrt a o D) :
    BINOP_1.is_a_unity_wrt (FUNCOP_1.mapsTo A a) (funcOp D D D o A) (FUNCT_2.Funcs A D) := by
  have hma : FUNCOP_1.mapsTo A a ∈ FUNCT_2.Funcs A D := mapsTo_mem_Funcs ha
  constructor
  · intro f hf
    have hf' : f ∈ FUNCT_2.Funcs A D := mem_of_elem (Funcs_ne_empty A hD) hf
    have hff := (mem_Funcs_iff hD).mp hf'
    simp only [BINOP_1.apply2]; rw [def2 hma hf']
    have h5 := (th5 hD ho ha hu hff).1
    have hdomf : RELAT_1.dom f = A := hff.2.1 hD
    have heq : FUNCOP_1.appliedLeft o a f = FUNCOP_1.applied o (FUNCOP_1.mapsTo A a) f := by
      rw [← hdomf]; rfl
    rw [← heq]; exact h5
  · intro f hf
    have hf' : f ∈ FUNCT_2.Funcs A D := mem_of_elem (Funcs_ne_empty A hD) hf
    have hff := (mem_Funcs_iff hD).mp hf'
    simp only [BINOP_1.apply2]; rw [def2 hf' hma]
    have h5 := (th5 hD ho ha hu hff).2
    have hdomf : RELAT_1.dom f = A := hff.2.1 hD
    have heq : FUNCOP_1.appliedRight o f a = FUNCOP_1.applied o f (FUNCOP_1.mapsTo A a) := by
      rw [← hdomf]; rfl
    rw [← heq]; exact h5

/-- `MONOID_1:10` (`Th10`) — `o is having_a_unity → the_unity_wrt (o, D).:A = A --> the_unity_wrt o ∧ (o, D).:A is having_a_unity`. -/
theorem th10 {D A o : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (ho : BINOP_1.isBinOp o D) (hu : SETWISEO.isHavingAUnity o D) :
    SETWISEO.unity (funcOp D D D o A) (FUNCT_2.Funcs A D) =
      FUNCOP_1.mapsTo A (SETWISEO.unity o D) ∧
    SETWISEO.isHavingAUnity (funcOp D D D o A) (FUNCT_2.Funcs A D) := by
  have he : SETWISEO.unity o D ∈ D :=
    mem_of_elem hD (SETWISEO.unity_isElement hu)
  have hspec : BINOP_1.is_a_unity_wrt (SETWISEO.unity o D) o D := SETWISEO.unity_spec hu
  have h9 := th9 (A := A) hD ho he hspec
  have hma : FUNCOP_1.mapsTo A (SETWISEO.unity o D) ∈ FUNCT_2.Funcs A D := mapsTo_mem_Funcs he
  have hhav : SETWISEO.isHavingAUnity (funcOp D D D o A) (FUNCT_2.Funcs A D) :=
    ⟨FUNCOP_1.mapsTo A (SETWISEO.unity o D), SUBSET_1.isElement_of hma, h9⟩
  have huniq : SETWISEO.unity (funcOp D D D o A) (FUNCT_2.Funcs A D) =
      FUNCOP_1.mapsTo A (SETWISEO.unity o D) := by
    have h1 := SETWISEO.unity_spec hhav
    have h2 := SETWISEO.unity_isElement hhav
    exact (h9.2 _ h2).symm.trans (h1.1 _ (SUBSET_1.isElement_of hma))
  exact ⟨huniq, hhav⟩

/-- `MONOID_1:11` (`Th11`) — `o is idempotent → (o, D).:A is idempotent`. -/
theorem th11 {D A o : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (ho : BINOP_1.isBinOp o D) (hid : BINOP_1.isIdempotent o D) :
    BINOP_1.isIdempotent (funcOp D D D o A) (FUNCT_2.Funcs A D) := by
  intro f hf
  have hf' : f ∈ FUNCT_2.Funcs A D := mem_of_elem (Funcs_ne_empty A hD) hf
  simp only [BINOP_1.apply2]; rw [def2 hf' hf']
  exact th6 hD ho hid ((mem_Funcs_iff hD).mp hf')

/-- `MONOID_1:12` (`Th12`) — `o is invertible → (o, D).:A is invertible`. -/
theorem th12 {D A o : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (ho : BINOP_1.isBinOp o D) (hinv : MONOID_0.isInvertibleOp o D) :
    MONOID_0.isInvertibleOp (funcOp D D D o A) (FUNCT_2.Funcs A D) := by
  intro a b ha hb
  have haf := (mem_Funcs_iff hD).mp ha
  have hbf := (mem_Funcs_iff hD).mp hb
  obtain ⟨r, hrf, hPr⟩ := sch_NonUniqFuncDEx A D hD
    (fun x y => FUNCT_1.apply o (TARSKI.pair (FUNCT_1.apply a x) y) = FUNCT_1.apply b x)
    (fun x hx => by
      obtain ⟨r, _, hr, _, heq, _⟩ := hinv _ _ (FUNCT_2.th5 haf hD hx) (FUNCT_2.th5 hbf hD hx)
      exact ⟨r, hr, heq⟩)
  obtain ⟨l, hlf, hPl⟩ := sch_NonUniqFuncDEx A D hD
    (fun x y => FUNCT_1.apply o (TARSKI.pair y (FUNCT_1.apply a x)) = FUNCT_1.apply b x)
    (fun x hx => by
      obtain ⟨_, l, _, hl, _, heq⟩ := hinv _ _ (FUNCT_2.th5 haf hD hx) (FUNCT_2.th5 hbf hD hx)
      exact ⟨l, hl, heq⟩)
  have hr' : r ∈ FUNCT_2.Funcs A D := (mem_Funcs_iff hD).mpr hrf
  have hl' : l ∈ FUNCT_2.Funcs A D := (mem_Funcs_iff hD).mpr hlf
  refine ⟨r, l, hr', hl', ?_, ?_⟩
  · simp only [BINOP_1.apply2]; rw [def2 ha hr']
    apply funcs_eq_of_apply hD (applied_isFunctionOf hD hD hD ho haf hrf) hbf
    intro x hx; rw [applied_apply_mem hD hD hD ho haf hrf hx]; exact hPr x hx
  · simp only [BINOP_1.apply2]; rw [def2 hl' ha]
    apply funcs_eq_of_apply hD (applied_isFunctionOf hD hD hD ho hlf haf) hbf
    intro x hx; rw [applied_apply_mem hD hD hD ho hlf haf hx]; exact hPl x hx

/-- `MONOID_1:13` (`Th13`) — `o is cancelable → (o, D).:A is cancelable`. -/
theorem th13 {D A o : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (ho : BINOP_1.isBinOp o D) (hcan : MONOID_0.isCancelableOp o D) :
    MONOID_0.isCancelableOp (funcOp D D D o A) (FUNCT_2.Funcs A D) := by
  intro a b c ha hb hc hor
  have haf := (mem_Funcs_iff hD).mp ha
  have hbf := (mem_Funcs_iff hD).mp hb
  have hcf := (mem_Funcs_iff hD).mp hc
  apply funcs_eq_of_apply hD hbf hcf
  intro x hx
  rcases hor with heq | heq
  · simp only [BINOP_1.apply2] at heq; rw [def2 ha hb, def2 ha hc] at heq
    have h1 : BINOP_1.apply2 o (FUNCT_1.apply a x) (FUNCT_1.apply b x) =
        BINOP_1.apply2 o (FUNCT_1.apply a x) (FUNCT_1.apply c x) := by
      simp only [BINOP_1.apply2]
      rw [← applied_apply_mem hD hD hD ho haf hbf hx,
          ← applied_apply_mem hD hD hD ho haf hcf hx, heq]
    exact hcan _ _ _ (FUNCT_2.th5 haf hD hx) (FUNCT_2.th5 hbf hD hx) (FUNCT_2.th5 hcf hD hx) (Or.inl h1)
  · simp only [BINOP_1.apply2] at heq; rw [def2 hb ha, def2 hc ha] at heq
    have h1 : BINOP_1.apply2 o (FUNCT_1.apply b x) (FUNCT_1.apply a x) =
        BINOP_1.apply2 o (FUNCT_1.apply c x) (FUNCT_1.apply a x) := by
      simp only [BINOP_1.apply2]
      rw [← applied_apply_mem hD hD hD ho hbf haf hx,
          ← applied_apply_mem hD hD hD ho hcf haf hx, heq]
    exact hcan _ _ _ (FUNCT_2.th5 haf hD hx) (FUNCT_2.th5 hbf hD hx) (FUNCT_2.th5 hcf hD hx) (Or.inr h1)

/-- `MONOID_1:14` (`Th14`) — `o is uniquely-decomposable → (o, D).:A is uniquely-decomposable`. -/
theorem th14 {D A o : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (ho : BINOP_1.isBinOp o D) (hud : MONOID_0.isUniquelyDecomposableOp o D) :
    MONOID_0.isUniquelyDecomposableOp (funcOp D D D o A) (FUNCT_2.Funcs A D) := by
  have ⟨hunity, hhav⟩ := th10 (A := A) hD ho hud.1
  refine ⟨hhav, fun a b ha hb heq => ?_⟩
  have haf := (mem_Funcs_iff hD).mp ha
  have hbf := (mem_Funcs_iff hD).mp hb
  have heD : SETWISEO.unity o D ∈ D :=
    mem_of_elem hD (SETWISEO.unity_isElement hud.1)
  have hmf : FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo A (SETWISEO.unity o D)) A D :=
    (mem_Funcs_iff hD).mp (mapsTo_mem_Funcs heD)
  simp only [BINOP_1.apply2] at heq
  rw [def2 ha hb, hunity] at heq
  rw [hunity]
  have hb_eq : b = FUNCOP_1.mapsTo A (SETWISEO.unity o D) := by
    apply funcs_eq_of_apply hD hbf hmf
    intro x hx
    rw [FUNCOP_1.th7 hx]
    have h1 : BINOP_1.apply2 o (FUNCT_1.apply a x) (FUNCT_1.apply b x) = SETWISEO.unity o D := by
      simp only [BINOP_1.apply2]
      rw [← applied_apply_mem hD hD hD ho haf hbf hx, heq, FUNCOP_1.th7 hx]
    exact (hud.2 _ _ (FUNCT_2.th5 haf hD hx) (FUNCT_2.th5 hbf hD hx) h1).2
  have ha_eq : a = FUNCOP_1.mapsTo A (SETWISEO.unity o D) := by
    apply funcs_eq_of_apply hD haf hmf
    intro x hx
    rw [FUNCOP_1.th7 hx]
    have h1 : BINOP_1.apply2 o (FUNCT_1.apply a x) (FUNCT_1.apply b x) = SETWISEO.unity o D := by
      simp only [BINOP_1.apply2]
      rw [← applied_apply_mem hD hD hD ho haf hbf hx, heq, FUNCOP_1.th7 hx]
    have ⟨h2, h3⟩ := hud.2 _ _ (FUNCT_2.th5 haf hD hx) (FUNCT_2.th5 hbf hD hx) h1
    exact h2.trans h3
  exact ⟨ha_eq.trans hb_eq.symm, hb_eq⟩

/-- `MONOID_1:15` (`Th15`) — `o absorbs o' → (o, D).:A absorbs (o', D).:A`. -/
theorem th15 {D A o o' : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (ho : BINOP_1.isBinOp o D) (ho' : BINOP_1.isBinOp o' D)
    (habs : LATTICE2.absorbs o o' D) :
    LATTICE2.absorbs (funcOp D D D o A) (funcOp D D D o' A) (FUNCT_2.Funcs A D) := by
  intro f g hf hg
  have hff := (mem_Funcs_iff hD).mp hf
  have hgf := (mem_Funcs_iff hD).mp hg
  have hfg' : FUNCOP_1.applied o' f g ∈ FUNCT_2.Funcs A D :=
    applied_mem_Funcs hD hD hD ho' hff hgf
  simp only [BINOP_1.apply2]
  rw [def2 hf hg, def2 hf hfg']
  apply funcs_eq_of_apply hD
    (applied_isFunctionOf hD hD hD ho hff (applied_isFunctionOf hD hD hD ho' hff hgf)) hff
  intro x hx
  rw [applied_apply_mem hD hD hD ho hff (applied_isFunctionOf hD hD hD ho' hff hgf) hx,
      applied_apply_mem hD hD hD ho' hff hgf hx]
  exact habs _ _ (FUNCT_2.th5 hff hD hx) (FUNCT_2.th5 hgf hD hx)

/-- `MONOID_1:16` (`Th16`) — `o1 ⊆ o2 → (o1, D).:A ⊆ (o2, E).:A`. -/
theorem th16 {D1 D2 D E1 E2 E A o1 o2 : TarskiSet.{u}}
    (hD1 : D1 ≠ (∅ : TarskiSet.{u})) (hD2 : D2 ≠ (∅ : TarskiSet.{u})) (hD : D ≠ (∅ : TarskiSet.{u}))
    (hE1 : E1 ≠ (∅ : TarskiSet.{u})) (hE2 : E2 ≠ (∅ : TarskiSet.{u})) (hE : E ≠ (∅ : TarskiSet.{u}))
    (ho1 : FUNCT_2.isFunctionOf o1 (ZFMISC_1.product D1 D2) D)
    (ho2 : FUNCT_2.isFunctionOf o2 (ZFMISC_1.product E1 E2) E)
    (hsub : o1 ⊆ o2) :
    funcOp D1 D2 D o1 A ⊆ funcOp E1 E2 E o2 A := by
  have hD1E1 : D1 ⊆ E1 := by
    intro d1 hd1
    obtain ⟨d2, hd2⟩ := exists_mem_of_ne_empty hD2
    have hp : TARSKI.pair d1 d2 ∈ RELAT_1.dom o1 := (ho1.2.1 hD).symm ▸ pair_mem_prod hd1 hd2
    have hp2 : TARSKI.pair d1 d2 ∈ RELAT_1.dom o2 := (RELAT_1.th11 hsub).1 _ hp
    rw [ho2.2.1 hE] at hp2
    exact (ZFMISC_1.th87.mp hp2).1
  have hD2E2 : D2 ⊆ E2 := by
    intro d2 hd2
    obtain ⟨d1, hd1⟩ := exists_mem_of_ne_empty hD1
    have hp : TARSKI.pair d1 d2 ∈ RELAT_1.dom o1 := (ho1.2.1 hD).symm ▸ pair_mem_prod hd1 hd2
    have hp2 : TARSKI.pair d1 d2 ∈ RELAT_1.dom o2 := (RELAT_1.th11 hsub).1 _ hp
    rw [ho2.2.1 hE] at hp2
    exact (ZFMISC_1.th87.mp hp2).2
  intro z hz
  have hf1 := funcOp_isFunctionOf hD1 hD2 hD ho1 A
  have hf2 := funcOp_isFunctionOf hE1 hE2 hE ho2 A
  obtain ⟨p, y, rfl⟩ := hf1.1.1.1 z hz
  have ⟨hpd, hy⟩ := (FUNCT_1.th1 hf1.1.1.2).mp hz
  rw [hf1.2.1 (Funcs_ne_empty A hD)] at hpd
  obtain ⟨f1, f2, hf1m, hf2m, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hpd
  have hf1f := (mem_Funcs_iff hD1).mp hf1m
  have hf2f := (mem_Funcs_iff hD2).mp hf2m
  have hf1E : FUNCT_2.isFunctionOf f1 A E1 := by
    refine ⟨PARTFUN1.partFunc_of hf1f.1.1 ((hf1f.2.1 hD1) ▸ fun _ h => h)
      (fun u hu => hD1E1 u (RELSET_1.relationOf_valued hf1f.1.2 u hu)),
      ⟨fun _ => hf1f.2.1 hD1, fun h => absurd h hE1⟩⟩
  have hf2E : FUNCT_2.isFunctionOf f2 A E2 := by
    refine ⟨PARTFUN1.partFunc_of hf2f.1.1 ((hf2f.2.1 hD2) ▸ fun _ h => h)
      (fun u hu => hD2E2 u (RELSET_1.relationOf_valued hf2f.1.2 u hu)),
      ⟨fun _ => hf2f.2.1 hD2, fun h => absurd h hE2⟩⟩
  have hf1mE : f1 ∈ FUNCT_2.Funcs A E1 := (mem_Funcs_iff hE1).mpr hf1E
  have hf2mE : f2 ∈ FUNCT_2.Funcs A E2 := (mem_Funcs_iff hE2).mpr hf2E
  apply (FUNCT_1.th1 hf2.1.1.2).mpr
  refine ⟨(hf2.2.1 (Funcs_ne_empty A hE)).symm ▸ pair_mem_prod hf1mE hf2mE, ?_⟩
  rw [hy, def2 hf1m hf2m, def2 hf1mE hf2mE]
  have hL := applied_isFunctionOf hD1 hD2 hD ho1 hf1f hf2f
  have hR := applied_isFunctionOf hE1 hE2 hE ho2 hf1E hf2E
  apply FUNCT_1.th2 hL.1.1 hR.1.1 ((hL.2.1 hD).trans (hR.2.1 hE).symm)
  intro x hx
  rw [hL.2.1 hD] at hx
  rw [applied_apply_mem hD1 hD2 hD ho1 hf1f hf2f hx,
      applied_apply_mem hE1 hE2 hE ho2 hf1E hf2E hx]
  have hp1 : TARSKI.pair (FUNCT_1.apply f1 x) (FUNCT_1.apply f2 x) ∈ RELAT_1.dom o1 :=
    (ho1.2.1 hD).symm ▸ pair_mem_prod (FUNCT_2.th5 hf1f hD1 hx) (FUNCT_2.th5 hf2f hD2 hx)
  exact ((FUNCT_1.th1 ho2.1.1.2).mp (hsub _ ((FUNCT_1.th1 ho1.1.1.2).mpr ⟨hp1, rfl⟩))).2

/-- `MONOID_1:def 3` — `.:(G, A)` as a `MultMagma`. -/
noncomputable def funcMagma (G : ALGSTR_0.MultMagma.{u}) (hG : G.carrier ≠ (∅ : TarskiSet.{u}))
    (A : TarskiSet.{u}) : ALGSTR_0.MultMagma.{u} where
  carrier := FUNCT_2.Funcs A G.carrier
  multF := funcOp G.carrier G.carrier G.carrier G.multF A
  multF_binOp := funcOp_isFunctionOf hG hG hG G.multF_binOp A

/-- `MONOID_1:def 3` (unital case) — `.:(G, A)` as a `MultLoopStr`. -/
noncomputable def funcLoopStr (G : ALGSTR_0.MultMagma.{u}) (hG : G.carrier ≠ (∅ : TarskiSet.{u}))
    (hGu : GROUP_1.isUnital G) (A : TarskiSet.{u}) : ALGSTR_0.MultLoopStr.{u} where
  carrier := FUNCT_2.Funcs A G.carrier
  multF := funcOp G.carrier G.carrier G.carrier G.multF A
  multF_binOp := funcOp_isFunctionOf hG hG hG G.multF_binOp A
  OneF := FUNCOP_1.mapsTo A (SETWISEO.unity G.multF G.carrier)
  oneF_elem := SUBSET_1.isElement_of (mapsTo_mem_Funcs
    (mem_of_elem hG (SETWISEO.unity_isElement (MONOID_0.def10.mp hGu))))

/-- Cluster registration: `.:(G, A) is non empty`. -/
theorem funcMagma_nonempty (G : ALGSTR_0.MultMagma.{u}) (hG : G.carrier ≠ (∅ : TarskiSet.{u}))
    (A : TarskiSet.{u}) : (funcMagma G hG A).carrier ≠ (∅ : TarskiSet.{u}) :=
  Funcs_ne_empty A hG

/-- `MONOID_1:17` (`Th17`) — carrier and multF of `.:(G, X)`. -/
theorem th17 (G : ALGSTR_0.MultMagma.{u}) (hG : G.carrier ≠ (∅ : TarskiSet.{u}))
    (X : TarskiSet.{u}) :
    (funcMagma G hG X).carrier = FUNCT_2.Funcs X G.carrier ∧
    (funcMagma G hG X).multF = funcOp G.carrier G.carrier G.carrier G.multF X :=
  ⟨rfl, rfl⟩

/-- `MONOID_1:18` (`Th18`) — `x ∈ .:(G, X) ↔ x is Function of X, G.carrier`. -/
theorem th18 {G : ALGSTR_0.MultMagma.{u}} (hG : G.carrier ≠ (∅ : TarskiSet.{u}))
    (X x : TarskiSet.{u}) :
    x ∈ (funcMagma G hG X).carrier ↔ FUNCT_2.isFunctionOf x X G.carrier :=
  mem_Funcs_iff hG

/-- `MONOID_1:Lm1` & registration: `.:(G, A) is constituted-Functions`. -/
theorem lm1 (G : ALGSTR_0.MultMagma.{u}) (hG : G.carrier ≠ (∅ : TarskiSet.{u}))
    (A : TarskiSet.{u}) :
    MONOID_0.isConstitutedFunctions (funcMagma G hG A).toOneSorted := by
  intro f hf
  exact ((mem_Funcs_iff hG).mp (mem_of_elem (Funcs_ne_empty A hG) hf)).1.1

/-- `MONOID_1:19` (`Th19`) — for `f ∈ .:(G, X)`, `dom f = X ∧ rng f ⊆ G.carrier`. -/
theorem th19 {G : ALGSTR_0.MultMagma.{u}} (hG : G.carrier ≠ (∅ : TarskiSet.{u}))
    {X f : TarskiSet.{u}} (hf : f ∈ (funcMagma G hG X).carrier) :
    RELAT_1.dom f = X ∧ RELAT_1.rng f ⊆ G.carrier := by
  have hff := (mem_Funcs_iff hG).mp hf
  exact ⟨hff.2.1 hG, fun y hy => RELSET_1.relationOf_valued hff.1.2 y hy⟩

/-- `MONOID_1:20` (`Th20`) — extensionality of elements of `.:(G, X)`. -/
theorem th20 {G : ALGSTR_0.MultMagma.{u}} (hG : G.carrier ≠ (∅ : TarskiSet.{u}))
    {X f g : TarskiSet.{u}} (hf : f ∈ (funcMagma G hG X).carrier)
    (hg : g ∈ (funcMagma G hG X).carrier)
    (h : ∀ x, x ∈ X → FUNCT_1.apply f x = FUNCT_1.apply g x) : f = g :=
  funcs_eq_of_apply hG ((mem_Funcs_iff hG).mp hf) ((mem_Funcs_iff hG).mp hg) h

/-- Redefinition: for `f ∈ .:(G, A)` and `a ∈ A`, `f.a ∈ G.carrier`. -/
theorem funcMagma_apply_mem {G : ALGSTR_0.MultMagma.{u}} (hG : G.carrier ≠ (∅ : TarskiSet.{u}))
    {A f a : TarskiSet.{u}} (hf : f ∈ (funcMagma G hG A).carrier) (ha : a ∈ A) :
    FUNCT_1.apply f a ∈ G.carrier :=
  FUNCT_2.th5 ((mem_Funcs_iff hG).mp hf) hG ha

/-- Cluster registration: for `A ≠ ∅` and `f ∈ .:(G, A)`, `rng f ≠ ∅`. -/
theorem funcMagma_rng_nonempty {G : ALGSTR_0.MultMagma.{u}} (hG : G.carrier ≠ (∅ : TarskiSet.{u}))
    {A f : TarskiSet.{u}} (hA : A ≠ (∅ : TarskiSet.{u}))
    (hf : f ∈ (funcMagma G hG A).carrier) :
    RELAT_1.rng f ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨a, ha⟩ := exists_mem_of_ne_empty hA
  have hff := (mem_Funcs_iff hG).mp hf
  have hmem : FUNCT_1.apply f a ∈ RELAT_1.rng f :=
    (FUNCT_1.def3 hff.1.1.2).mpr ⟨a, (hff.2.1 hG).symm ▸ ha, rfl⟩
  intro h; rw [h] at hmem; exact not_mem_empty _ hmem

/-- `MONOID_1:21` (`Th21`) — `(f1 * f2).a = (f1.a) * (f2.a)`. -/
theorem th21 {G : ALGSTR_0.MultMagma.{u}} (hG : G.carrier ≠ (∅ : TarskiSet.{u}))
    {D f1 f2 a : TarskiSet.{u}}
    (hf1 : f1 ∈ (funcMagma G hG D).carrier) (hf2 : f2 ∈ (funcMagma G hG D).carrier)
    (ha : a ∈ D) :
    FUNCT_1.apply (ALGSTR_0.mul (funcMagma G hG D) f1 f2) a =
      ALGSTR_0.mul G (FUNCT_1.apply f1 a) (FUNCT_1.apply f2 a) :=
  th2 hG hG hG G.multF_binOp ((mem_Funcs_iff hG).mp hf1) ((mem_Funcs_iff hG).mp hf2) ha

/-- Redefinition: for unital `G`, `funcLoopStr G hG hGu A` is `well-unital`. -/
theorem funcLoopStr_isWellUnital {G : ALGSTR_0.MultMagma.{u}} (hG : G.carrier ≠ (∅ : TarskiSet.{u}))
    (hGu : GROUP_1.isUnital G) (A : TarskiSet.{u}) :
    VECTSP_1.isWellUnital (funcLoopStr G hG hGu A) := by
  have hu := MONOID_0.def10.mp hGu
  have he : SETWISEO.unity G.multF G.carrier ∈ G.carrier :=
    mem_of_elem hG (SETWISEO.unity_isElement hu)
  have h9 := th9 (A := A) hG G.multF_binOp he (SETWISEO.unity_spec hu)
  intro x hx; exact ⟨h9.2 x hx, h9.1 x hx⟩

/-- `MONOID_1:22` (`Th22`) — `1..:(G, X) = X --> the_unity_wrt (the multF of G)`. -/
theorem th22 {G : ALGSTR_0.MultMagma.{u}} (hG : G.carrier ≠ (∅ : TarskiSet.{u}))
    (hGu : GROUP_1.isUnital G) (X : TarskiSet.{u}) :
    (funcLoopStr G hG hGu X).OneF = FUNCOP_1.mapsTo X (SETWISEO.unity G.multF G.carrier) :=
  rfl

/-- `MONOID_1:23` (`Th23`) — algebraic properties preserved by `.:(G, A)`. -/
theorem th23 {G : ALGSTR_0.MultMagma.{u}} (hG : G.carrier ≠ (∅ : TarskiSet.{u}))
    (A : TarskiSet.{u}) :
    (GROUP_1.isCommutative G → GROUP_1.isCommutative (funcMagma G hG A)) ∧
    (GROUP_1.isAssociative G → GROUP_1.isAssociative (funcMagma G hG A)) ∧
    (MONOID_0.isIdempotentMagma G → MONOID_0.isIdempotentMagma (funcMagma G hG A)) ∧
    (MONOID_0.isCancelableMagma G → MONOID_0.isCancelableMagma (funcMagma G hG A)) ∧
    (MONOID_0.isInvertibleMagma G → MONOID_0.isInvertibleMagma (funcMagma G hG A)) ∧
    (MONOID_0.isUniquelyDecomposableMagma G → MONOID_0.isUniquelyDecomposableMagma (funcMagma G hG A)) := by
  refine ⟨fun hc => ?_, fun ha => ?_, fun hi => ?_, fun hc => ?_, fun hi => ?_, fun hu => ?_⟩
  · intro x y hx hy
    exact th7 hG G.multF_binOp
      (fun a b ha hb => hc _ _ ha hb) x y hx hy
  · intro x y z hx hy hz
    have ha' : BINOP_1.isAssociative G.multF G.carrier := fun a b c ha1 hb1 hc1 =>
      (ha _ _ _ ha1 hb1 hc1).symm
    exact (th8 hG G.multF_binOp ha' x y z hx hy hz).symm
  · exact th11 hG G.multF_binOp hi
  · exact th13 hG G.multF_binOp hc
  · exact th12 hG G.multF_binOp hi
  · exact th14 hG G.multF_binOp hu

/-- `MONOID_1:24` (`Th24`) — `H is non empty SubStr of G → .:(H, X) is SubStr of .:(G, X)`. -/
theorem th24 {G H : ALGSTR_0.MultMagma.{u}}
    (hG : G.carrier ≠ (∅ : TarskiSet.{u})) (hH : H.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : MONOID_0.isSubStr H G) (X : TarskiSet.{u}) :
    MONOID_0.isSubStr (funcMagma H hH X) (funcMagma G hG X) :=
  th16 hH hH hH hG hG hG H.multF_binOp G.multF_binOp hsub

/-- `MONOID_1:25` (`Th25`) — `MonoidalSubStr` preservation by `.:(H, X)`. -/
theorem th25 {G H : ALGSTR_0.MultMagma.{u}}
    (hG : G.carrier ≠ (∅ : TarskiSet.{u})) (hH : H.carrier ≠ (∅ : TarskiSet.{u}))
    (hGu : GROUP_1.isUnital G) (hsub : MONOID_0.isSubStr H G)
    (hunit : SETWISEO.unity G.multF G.carrier ∈ H.carrier) (X : TarskiSet.{u}) :
    ∃ hHu : GROUP_1.isUnital H,
      MONOID_0.isMonoidalSubStr (funcLoopStr H hH hHu X) (funcLoopStr G hG hGu X) := by
  have huG := MONOID_0.def10.mp hGu
  have heG := SETWISEO.unity_spec huG
  have hHG : H.carrier ⊆ G.carrier := MONOID_0.th23 hsub
  have huH_wrt : BINOP_1.is_a_unity_wrt (SETWISEO.unity G.multF G.carrier) H.multF H.carrier := by
    constructor
    · intro x hx
      have hxH := mem_of_elem hH hx
      rw [show BINOP_1.apply2 H.multF (SETWISEO.unity G.multF G.carrier) x =
            ALGSTR_0.mul H (SETWISEO.unity G.multF G.carrier) x from rfl,
          MONOID_0.th25 hsub hunit hxH]
      exact heG.1 x (SUBSET_1.isElement_of (hHG x hxH))
    · intro x hx
      have hxH := mem_of_elem hH hx
      rw [show BINOP_1.apply2 H.multF x (SETWISEO.unity G.multF G.carrier) =
            ALGSTR_0.mul H x (SETWISEO.unity G.multF G.carrier) from rfl,
          MONOID_0.th25 hsub hxH hunit]
      exact heG.2 x (SUBSET_1.isElement_of (hHG x hxH))
  have hHu : GROUP_1.isUnital H :=
    ⟨SETWISEO.unity G.multF G.carrier, SUBSET_1.isElement_of hunit, fun x hx =>
      ⟨huH_wrt.2 x hx, huH_wrt.1 x hx⟩⟩
  refine ⟨hHu, th24 hG hH hsub X, ?_⟩
  have hhavH : SETWISEO.isHavingAUnity H.multF H.carrier :=
    ⟨SETWISEO.unity G.multF G.carrier, SUBSET_1.isElement_of hunit, huH_wrt⟩
  have heq : SETWISEO.unity H.multF H.carrier = SETWISEO.unity G.multF G.carrier := by
    have h1 := SETWISEO.unity_spec hhavH
    have h2 := SETWISEO.unity_isElement hhavH
    exact (huH_wrt.2 _ h2).symm.trans (h1.1 _ (SUBSET_1.isElement_of hunit))
  show FUNCOP_1.mapsTo X (SETWISEO.unity H.multF H.carrier) =
       FUNCOP_1.mapsTo X (SETWISEO.unity G.multF G.carrier)
  rw [heq]



/-! ## Monoid of Multisets over a Set (`Def4`–`Def7`, `Th26`–`Th43`) -/

theorem nat_ne_empty : (NUMBERS.NAT : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have h0 : (∅ : TarskiSet.{u}) ∈ (NUMBERS.NAT : TarskiSet.{u}) := ORDINAL1.empty_isNatural
  rw [h] at h0; exact not_mem_empty _ h0

private theorem one_isNat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply eq_of_mem; intro z; rw [FUNCT_3.one, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    exact ⟨Or.inr, fun h => h.elim (fun h0 => (not_mem_empty z h0).elim) id⟩
  rw [h1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem nat_mem_REAL {x : TarskiSet.{u}} (hx : x ∈ (NUMBERS.NAT : TarskiSet.{u})) :
    x ∈ (NUMBERS.REAL : TarskiSet.{u}) :=
  NUMBERS.th19 x hx

private theorem nat_isComplex {x : TarskiSet.{u}} (hx : x ∈ (NUMBERS.NAT : TarskiSet.{u})) :
    XCMPLX_0.isComplex x :=
  NUMBERS.th11 x (nat_mem_REAL hx)

private theorem nat_add_zero {x : TarskiSet.{u}} (hx : x ∈ (NUMBERS.NAT : TarskiSet.{u})) :
    XCMPLX_0.add x (∅ : TarskiSet.{u}) = x := by
  have hxR : x ∈ (NUMBERS.REAL : TarskiSet.{u}) := nat_mem_REAL hx
  have h0R : (∅ : TarskiSet.{u}) ∈ (NUMBERS.REAL : TarskiSet.{u}) := nat_mem_REAL ORDINAL1.empty_isNatural
  rw [XCMPLX_0.add_real hxR h0R]
  exact ARYTM_0.th11 hxR h0R rfl

private theorem zero_add_nat {x : TarskiSet.{u}} (hx : x ∈ (NUMBERS.NAT : TarskiSet.{u})) :
    XCMPLX_0.add (∅ : TarskiSet.{u}) x = x := by
  rw [XCMPLX_0.add_comm (nat_isComplex ORDINAL1.empty_isNatural) (nat_isComplex hx)]
  exact nat_add_zero hx

private theorem card_isNat {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X) :
    ORDINAL1.isNatural (CARD_1.card X) :=
  CARD_1.card_finite_mem_omega hX

private theorem nat_add_0_isAssociative :
    GROUP_1.isAssociative (MONOID_0.NAT_add_0.{u}).toMultMagma := by
  intro x y z hx hy hz
  have hxN : x ∈ (NUMBERS.NAT : TarskiSet.{u}) := mem_of_elem nat_ne_empty hx
  have hyN : y ∈ (NUMBERS.NAT : TarskiSet.{u}) := mem_of_elem nat_ne_empty hy
  have hzN : z ∈ (NUMBERS.NAT : TarskiSet.{u}) := mem_of_elem nat_ne_empty hz
  have hxyN : XCMPLX_0.add x y ∈ (NUMBERS.NAT : TarskiSet.{u}) := NAT_1.add_isNatural hxN hyN
  have hyzN : XCMPLX_0.add y z ∈ (NUMBERS.NAT : TarskiSet.{u}) := NAT_1.add_isNatural hyN hzN
  show BINOP_1.apply2 BINOP_2.addnat (BINOP_1.apply2 BINOP_2.addnat x y) z =
       BINOP_1.apply2 BINOP_2.addnat x (BINOP_1.apply2 BINOP_2.addnat y z)
  rw [BINOP_2.def23 hxN hyN, BINOP_2.def23 hxyN hzN, BINOP_2.def23 hyN hzN, BINOP_2.def23 hxN hyzN]
  exact (XCMPLX_1.th1 (nat_isComplex hxN) (nat_isComplex hyN) (nat_isComplex hzN)).symm

theorem nat_add_0_isUnital : GROUP_1.isUnital (MONOID_0.NAT_add_0.{u}).toMultMagma := by
  refine ⟨∅, SUBSET_1.isElement_of ORDINAL1.empty_isNatural, fun x hx => ?_⟩
  have hxN : x ∈ (NUMBERS.NAT : TarskiSet.{u}) := mem_of_elem nat_ne_empty hx
  constructor
  · show BINOP_1.apply2 BINOP_2.addnat x ∅ = x
    rw [BINOP_2.def23 hxN ORDINAL1.empty_isNatural]
    exact nat_add_zero hxN
  · show BINOP_1.apply2 BINOP_2.addnat ∅ x = x
    rw [BINOP_2.def23 ORDINAL1.empty_isNatural hxN]
    exact zero_add_nat hxN

private theorem nat_add_unity :
    SETWISEO.unity (MONOID_0.NAT_add_0.{u}).multF (MONOID_0.NAT_add_0.{u}).carrier =
      (∅ : TarskiSet.{u}) := by
  have hhav := MONOID_0.def10.mp nat_add_0_isUnital
  have h1 := SETWISEO.unity_spec hhav
  have h2 := SETWISEO.unity_isElement hhav
  have h0N : (∅ : TarskiSet.{u}) ∈ (NUMBERS.NAT : TarskiSet.{u}) := ORDINAL1.empty_isNatural
  have h0u : BINOP_1.is_a_unity_wrt (∅ : TarskiSet.{u}) BINOP_2.addnat NUMBERS.NAT := by
    constructor <;> intro x hx
    · have hxN := mem_of_elem nat_ne_empty hx
      rw [BINOP_2.def23 h0N hxN]
      exact zero_add_nat hxN
    · have hxN := mem_of_elem nat_ne_empty hx
      rw [BINOP_2.def23 hxN h0N]
      exact nat_add_zero hxN
  exact (h0u.2 _ h2).symm.trans (h1.1 _ (SUBSET_1.isElement_of h0N))

/-- `MONOID_1:def 4` — `MultiSet_over A = .:(<NAT, +, 0>, A)`. -/
noncomputable def MultiSet_over (A : TarskiSet.{u}) : ALGSTR_0.MultLoopStr.{u} :=
  funcLoopStr (MONOID_0.NAT_add_0.{u}).toMultMagma nat_ne_empty nat_add_0_isUnital A

/-- `MONOID_1:26` (`Th26`) — carrier, multF, and 1 of `MultiSet_over X`. -/
theorem th26 (X : TarskiSet.{u}) :
    (MultiSet_over X).carrier = FUNCT_2.Funcs X NUMBERS.NAT ∧
    (MultiSet_over X).multF = funcOp NUMBERS.NAT NUMBERS.NAT NUMBERS.NAT BINOP_2.addnat X ∧
    (MultiSet_over X).OneF = FUNCOP_1.mapsTo X (∅ : TarskiSet.{u}) :=
  ⟨rfl, rfl, by show FUNCOP_1.mapsTo X _ = _; rw [nat_add_unity]⟩

/-- `MONOID_1` — `Multiset of A` mode: element of `MultiSet_over A`. -/
def isMultiset (A m : TarskiSet.{u}) : Prop :=
  m ∈ (MultiSet_over A).carrier

/-- `MONOID_1:27` (`Th27`) — `x is Multiset of X ↔ x is Function of X, NAT`. -/
theorem th27 (X x : TarskiSet.{u}) :
    isMultiset X x ↔ FUNCT_2.isFunctionOf x X NUMBERS.NAT :=
  mem_Funcs_iff nat_ne_empty

/-- `MONOID_1:28` (`Th28`) — for `m` a `Multiset of X`, `dom m = X ∧ rng m ⊆ NAT`. -/
theorem th28 {X m : TarskiSet.{u}} (hm : isMultiset X m) :
    RELAT_1.dom m = X ∧ RELAT_1.rng m ⊆ NUMBERS.NAT :=
  th19 nat_ne_empty hm

/-- `MONOID_1:29` (`Th29`) — `(m1 [*] m2).a = (m1.a) + (m2.a)`. -/
theorem th29 {D m1 m2 a : TarskiSet.{u}}
    (hm1 : isMultiset D m1) (hm2 : isMultiset D m2) (ha : a ∈ D) :
    FUNCT_1.apply (ALGSTR_0.mul (MultiSet_over D).toMultMagma m1 m2) a =
      XCMPLX_0.add (FUNCT_1.apply m1 a) (FUNCT_1.apply m2 a) := by
  have h21 : FUNCT_1.apply (ALGSTR_0.mul (MultiSet_over D).toMultMagma m1 m2) a =
      ALGSTR_0.mul (MONOID_0.NAT_add_0.{u}).toMultMagma (FUNCT_1.apply m1 a) (FUNCT_1.apply m2 a) :=
    th21 nat_ne_empty hm1 hm2 ha
  rw [h21]
  have h1N : FUNCT_1.apply m1 a ∈ (NUMBERS.NAT : TarskiSet.{u}) :=
    FUNCT_2.th5 ((th27 D m1).mp hm1) nat_ne_empty ha
  have h2N : FUNCT_1.apply m2 a ∈ (NUMBERS.NAT : TarskiSet.{u}) :=
    FUNCT_2.th5 ((th27 D m2).mp hm2) nat_ne_empty ha
  exact BINOP_2.def23 h1N h2N

/-- `MONOID_1:30` (`Th30`) — `chi(Y, X) is Multiset of X`. -/
theorem th30 (Y X : TarskiSet.{u}) : isMultiset X (FUNCT_3.chi Y X) := by
  rw [th27]
  have hfun : FUNCT_1.isFunction (FUNCT_3.chi Y X) := FUNCT_3.chi_isFunction Y X
  have hdom : RELAT_1.dom (FUNCT_3.chi Y X) = X := FUNCT_3.chi_dom Y X
  refine ⟨PARTFUN1.partFunc_of hfun (fun z hz => hdom ▸ hz) ?_,
    ⟨fun _ => hdom, fun h => absurd h nat_ne_empty⟩⟩
  intro y hy
  rcases (FUNCT_1.def3 hfun.2).mp hy with ⟨x, hx, rfl⟩
  rw [hdom] at hx
  by_cases hxY : x ∈ Y
  · rw [(FUNCT_3.def3 hx).1 hxY]; exact one_isNat
  · rw [(FUNCT_3.def3 hx).2 hxY]; exact ORDINAL1.empty_isNatural

/-- Redefinition: `X --> n is Multiset of X` for `n ∈ NAT`. -/
theorem mapsTo_nat_isMultiset (X : TarskiSet.{u}) {n : TarskiSet.{u}} (hn : n ∈ (NUMBERS.NAT : TarskiSet.{u})) :
    isMultiset X (FUNCOP_1.mapsTo X n) :=
  mapsTo_mem_Funcs hn

/-- `MONOID_1:def 5` — `chi a = chi({a}, A)`. -/
noncomputable def chiElem (A a : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_3.chi (TARSKI.singleton a) A

theorem chiElem_isMultiset (A a : TarskiSet.{u}) : isMultiset A (chiElem A a) :=
  th30 (TARSKI.singleton a) A

/-- `MONOID_1:31` (`Th31`) — `(chi a).a = 1 ∧ (b ≠ a → (chi a).b = 0)`. -/
theorem th31 {A a b : TarskiSet.{u}} (ha : a ∈ A) (hb : b ∈ A) :
    FUNCT_1.apply (chiElem A a) a = FUNCT_3.one ∧
    (b ≠ a → FUNCT_1.apply (chiElem A a) b = (∅ : TarskiSet.{u})) := by
  constructor
  · exact (FUNCT_3.def3 ha).1 ((TARSKI.def1 a a).mpr rfl)
  · intro hne
    exact (FUNCT_3.def3 hb).2 (fun h => hne ((TARSKI.def1 a b).mp h))

/-- `MONOID_1:32` (`Th32`) — extensionality of multisets. -/
theorem th32 {A m1 m2 : TarskiSet.{u}} (hm1 : isMultiset A m1) (hm2 : isMultiset A m2)
    (h : ∀ a, a ∈ A → FUNCT_1.apply m1 a = FUNCT_1.apply m2 a) : m1 = m2 :=
  th20 nat_ne_empty hm1 hm2 h

/-- Support of a multiset: `f"(NAT \ {0})`. -/
noncomputable def multisetSupport (f : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.invimage f (NUMBERS.NAT \ TARSKI.singleton (∅ : TarskiSet.{u}))

private theorem mem_multisetSupport {A f x : TarskiSet.{u}} (hf : isMultiset A f) :
    x ∈ multisetSupport f ↔ x ∈ A ∧ FUNCT_1.apply f x ≠ (∅ : TarskiSet.{u}) := by
  have hff := (th27 A f).mp hf
  have hdom : RELAT_1.dom f = A := hff.2.1 nat_ne_empty
  rw [multisetSupport, FUNCT_1.def7 hff.1.1.2, hdom, XBOOLE_0.def5, TARSKI.def1]
  exact ⟨fun ⟨hx, _, hne⟩ => ⟨hx, hne⟩,
    fun ⟨hx, hne⟩ => ⟨hx, FUNCT_2.th5 hff nat_ne_empty hx, hne⟩⟩

private theorem zero_multiset_support_empty (A : TarskiSet.{u}) :
    multisetSupport (FUNCOP_1.mapsTo A (∅ : TarskiSet.{u})) = (∅ : TarskiSet.{u}) := by
  apply eq_of_mem; intro x
  rw [mem_multisetSupport (mapsTo_nat_isMultiset A ORDINAL1.empty_isNatural)]
  refine ⟨fun ⟨hx, hne⟩ => hne (FUNCOP_1.th7 hx) |>.elim, fun hx => (not_mem_empty x hx).elim⟩

private theorem mul_multiset_support_sub {A f g : TarskiSet.{u}}
    (hf : isMultiset A f) (hg : isMultiset A g) :
    multisetSupport (ALGSTR_0.mul (MultiSet_over A).toMultMagma f g) ⊆
      multisetSupport f ∪ multisetSupport g := by
  have hfg : isMultiset A (ALGSTR_0.mul (MultiSet_over A).toMultMagma f g) :=
    FUNCT_2.th5 (MultiSet_over A).multF_binOp (Funcs_ne_empty A nat_ne_empty) (pair_mem_prod hf hg)
  intro x hx
  have ⟨hxA, hne⟩ := (mem_multisetSupport hfg).mp hx
  rw [th29 hf hg hxA] at hne
  apply (XBOOLE_0.def3 _ _ _).mpr
  by_cases hfx : FUNCT_1.apply f x = ∅
  · right
    apply (mem_multisetSupport hg).mpr ⟨hxA, fun hgx => hne ?_⟩
    rw [hfx, hgx]
    exact zero_add_nat ORDINAL1.empty_isNatural
  · exact Or.inl ((mem_multisetSupport hf).mpr ⟨hxA, hfx⟩)

/-- Carrier of `finite-MultiSet_over A`. -/
noncomputable def finiteMultiSetCarrier (A : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (MultiSet_over A).carrier
    (fun f => FINSET_1.isFinite (multisetSupport f)))

theorem mem_finiteMultiSetCarrier {A f : TarskiSet.{u}} :
    f ∈ finiteMultiSetCarrier A ↔ isMultiset A f ∧ FINSET_1.isFinite (multisetSupport f) :=
  Classical.choose_spec (XBOOLE_0.sch_separation (MultiSet_over A).carrier
    (fun g => FINSET_1.isFinite (multisetSupport g))) f

private theorem finiteMultiSetCarrier_nonempty (A : TarskiSet.{u}) :
    finiteMultiSetCarrier A ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have h0 : FUNCOP_1.mapsTo A (∅ : TarskiSet.{u}) ∈ finiteMultiSetCarrier A := by
    apply mem_finiteMultiSetCarrier.mpr
    refine ⟨mapsTo_nat_isMultiset A ORDINAL1.empty_isNatural, ?_⟩
    rw [zero_multiset_support_empty]; exact FINSET_1.empty_isFinite
  rw [h] at h0; exact not_mem_empty _ h0

/-- `MONOID_1:def 6` — `finite-MultiSet_over A`, the monoidal substructure of finitely-supported multisets. -/
noncomputable def finiteMultiSet_over (A : TarskiSet.{u}) : ALGSTR_0.MultLoopStr.{u} where
  carrier := finiteMultiSetCarrier A
  OneF := (MultiSet_over A).OneF
  oneF_elem := by
    apply SUBSET_1.isElement_of
    rw [(th26 A).2.2]
    apply mem_finiteMultiSetCarrier.mpr
    refine ⟨mapsTo_nat_isMultiset A ORDINAL1.empty_isNatural, ?_⟩
    rw [zero_multiset_support_empty]; exact FINSET_1.empty_isFinite
  multF := RELAT_1.restrict (MultiSet_over A).multF
    (ZFMISC_1.product (finiteMultiSetCarrier A) (finiteMultiSetCarrier A))
  multF_binOp := by
    have hM := (MultiSet_over A).multF_binOp
    have hsub : finiteMultiSetCarrier A ⊆ (MultiSet_over A).carrier :=
      fun f hf => (mem_finiteMultiSetCarrier.mp hf).1
    have hprod_sub : ZFMISC_1.product (finiteMultiSetCarrier A) (finiteMultiSetCarrier A) ⊆
        RELAT_1.dom (MultiSet_over A).multF := by
      rw [hM.2.1 (Funcs_ne_empty A nat_ne_empty)]
      exact ZFMISC_1.th96 hsub hsub
    have hfun : FUNCT_1.isFunction (RELAT_1.restrict (MultiSet_over A).multF (ZFMISC_1.product (finiteMultiSetCarrier A) (finiteMultiSetCarrier A))) := FUNCT_1.restrict_isFunction hM.1.1
    have hdom : RELAT_1.dom (RELAT_1.restrict (MultiSet_over A).multF
        (ZFMISC_1.product (finiteMultiSetCarrier A) (finiteMultiSetCarrier A))) =
        ZFMISC_1.product (finiteMultiSetCarrier A) (finiteMultiSetCarrier A) := by
      rw [RELAT_1.th61]
      exact eq_of_mem (fun p => ⟨fun hp => ((XBOOLE_0.def4 _ _ _).mp hp).2,
        fun hp => (XBOOLE_0.def4 _ _ _).mpr ⟨hprod_sub p hp, hp⟩⟩)
    refine ⟨PARTFUN1.partFunc_of hfun (fun z hz => hdom ▸ hz) ?_,
      ⟨fun _ => hdom, fun he => absurd he (finiteMultiSetCarrier_nonempty A)⟩⟩
    intro y hy
    rcases (FUNCT_1.def3 hfun.2).mp hy with ⟨p, hp, rfl⟩
    rw [hdom] at hp
    obtain ⟨f, g, hf, hg, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hp
    rw [FUNCT_1.th49 hM.1.1.2 hp]
    have ⟨hfM, hfF⟩ := mem_finiteMultiSetCarrier.mp hf
    have ⟨hgM, hgF⟩ := mem_finiteMultiSetCarrier.mp hg
    have hfgM : isMultiset A (ALGSTR_0.mul (MultiSet_over A).toMultMagma f g) :=
      FUNCT_2.th5 hM (Funcs_ne_empty A nat_ne_empty) (pair_mem_prod hfM hgM)
    exact mem_finiteMultiSetCarrier.mpr ⟨hfgM,
      FINSET_1.subset_isFinite (mul_multiset_support_sub hfM hgM) (FINSET_1.union_isFinite hfF hgF)⟩

theorem finiteMultiSet_over_isMonoidalSubStr (A : TarskiSet.{u}) :
    MONOID_0.isMonoidalSubStr (finiteMultiSet_over A) (MultiSet_over A) := by
  refine ⟨fun z hz => RELAT_1.th59 z hz, rfl⟩

theorem def6 {A f : TarskiSet.{u}} (hf : isMultiset A f) :
    f ∈ (finiteMultiSet_over A).carrier ↔ FINSET_1.isFinite (multisetSupport f) := by
  show f ∈ finiteMultiSetCarrier A ↔ _
  rw [mem_finiteMultiSetCarrier]
  exact ⟨fun h => h.2, fun h => ⟨hf, h⟩⟩

/-- `MONOID_1:33` (`Th33`) — `chi a ∈ finite-MultiSet_over A`. -/
theorem th33 {A a : TarskiSet.{u}} (ha : a ∈ A) :
    chiElem A a ∈ (finiteMultiSet_over A).carrier := by
  rw [def6 (chiElem_isMultiset A a)]
  have hsub : multisetSupport (chiElem A a) ⊆ TARSKI.singleton a := by
    intro b hb
    have ⟨hbA, hne⟩ := (mem_multisetSupport (chiElem_isMultiset A a)).mp hb
    apply (TARSKI.def1 a b).mpr
    exact Classical.byContradiction fun hba => hne ((th31 ha hbA).2 hba)
  exact FINSET_1.subset_isFinite hsub (FINSET_1.singleton_isFinite a)

/-- `MONOID_1:34` (`Th34`) — `dom ({x}|`(p ^ <*x*>)) = dom ({x}|`p) ∪ {len p + 1}`. -/
theorem th34 {p x : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    RELAT_1.dom (RELAT_1.restrictRng (TARSKI.singleton x) (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x))) =
      RELAT_1.dom (RELAT_1.restrictRng (TARSKI.singleton x) p) ∪
        TARSKI.singleton (XCMPLX_0.add (FINSEQ_1.len p) FUNCT_3.one) := by
  have hpx := FINSEQ_1.concat_isFinSequence hp (FINSEQ_1.singletonSeq_isFinSequence x)
  have hlenp : ORDINAL1.isNatural (FINSEQ_1.len p) := FINSEQ_1.len_isNatural hp
  have hlen_px : FINSEQ_1.len (FINSEQ_1.concat p (FINSEQ_1.singletonSeq x)) =
      XCMPLX_0.add (FINSEQ_1.len p) FUNCT_3.one := by
    rw [FINSEQ_1.th22 hp (FINSEQ_1.singletonSeq_isFinSequence x), ((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence x)).mp rfl).1]
  have hseg := (FINSEQ_1.th9 hlenp).symm
  have hdef7 := FINSEQ_1.def7 hp (FINSEQ_1.singletonSeq_isFinSequence x)
  apply eq_of_mem; intro k
  rw [FUNCT_1.th54 hpx.1, XBOOLE_0.def3, FUNCT_1.th54 hp.1, TARSKI.def1, TARSKI.def1, TARSKI.def1,
      ← FINSEQ_1.def3 hp, ← FINSEQ_1.def3 hpx, hlen_px, hseg, XBOOLE_0.def3, TARSKI.def1]
  constructor
  · rintro ⟨hk | rfl, hval⟩
    · left
      refine ⟨hk, ?_⟩
      have hkdom : k ∈ RELAT_1.dom p := (FINSEQ_1.def3 hp) ▸ hk
      rwa [hdef7.2.1 k hkdom] at hval
    · exact Or.inr rfl
  · rintro (⟨hk, hval⟩ | rfl)
    · have hkdom : k ∈ RELAT_1.dom p := (FINSEQ_1.def3 hp) ▸ hk
      refine ⟨Or.inl hk, ?_⟩
      rw [hdef7.2.1 k hkdom]; exact hval
    · exact ⟨Or.inr rfl, FINSEQ_1.th42 hp x⟩

/-- `MONOID_1:35` (`Th35`) — `x ≠ y → dom ({x}|`(p ^ <*y*>)) = dom ({x}|`p)`. -/
theorem th35 {p x y : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (hne : x ≠ y) :
    RELAT_1.dom (RELAT_1.restrictRng (TARSKI.singleton x) (FINSEQ_1.concat p (FINSEQ_1.singletonSeq y))) =
      RELAT_1.dom (RELAT_1.restrictRng (TARSKI.singleton x) p) := by
  have hpy := FINSEQ_1.concat_isFinSequence hp (FINSEQ_1.singletonSeq_isFinSequence y)
  have hlenp : ORDINAL1.isNatural (FINSEQ_1.len p) := FINSEQ_1.len_isNatural hp
  have hlen_py : FINSEQ_1.len (FINSEQ_1.concat p (FINSEQ_1.singletonSeq y)) =
      XCMPLX_0.add (FINSEQ_1.len p) FUNCT_3.one := by
    rw [FINSEQ_1.th22 hp (FINSEQ_1.singletonSeq_isFinSequence y), ((FINSEQ_1.th39 (FINSEQ_1.singletonSeq_isFinSequence y)).mp rfl).1]
  have hseg := (FINSEQ_1.th9 hlenp).symm
  have hdef7 := FINSEQ_1.def7 hp (FINSEQ_1.singletonSeq_isFinSequence y)
  apply eq_of_mem; intro k
  rw [FUNCT_1.th54 hpy.1, FUNCT_1.th54 hp.1, ← FINSEQ_1.def3 hp, ← FINSEQ_1.def3 hpy, hlen_py,
      hseg, XBOOLE_0.def3, TARSKI.def1, TARSKI.def1, TARSKI.def1]
  constructor
  · rintro ⟨hk | rfl, hval⟩
    · refine ⟨hk, ?_⟩
      have hkdom : k ∈ RELAT_1.dom p := (FINSEQ_1.def3 hp) ▸ hk
      rwa [hdef7.2.1 k hkdom] at hval
    · rw [FINSEQ_1.th42 hp y] at hval
      exact absurd hval.symm hne
  · rintro ⟨hk, hval⟩
    have hkdom : k ∈ RELAT_1.dom p := (FINSEQ_1.def3 hp) ▸ hk
    refine ⟨Or.inl hk, ?_⟩
    rw [hdef7.2.1 k hkdom]; exact hval

private theorem restrictRng_dom_finite {p X : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    FINSET_1.isFinite (RELAT_1.dom (RELAT_1.restrictRng X p)) := by
  have hsub : RELAT_1.dom (RELAT_1.restrictRng X p) ⊆ RELAT_1.dom p := by
    intro k hk; exact ((FUNCT_1.th54 hp.1).mp hk).1
  have hdom_fin : FINSET_1.isFinite (RELAT_1.dom p) := by
    rw [← FINSEQ_1.def3 hp]
    exact FINSEQ_1.seg_isFinite (FINSEQ_1.len_isNatural hp)
  exact FINSET_1.subset_isFinite hsub hdom_fin

/-- `MONOID_1:def 7` — `|.p.|`, the multiset of occurrences of elements in a finite sequence `p`. -/
noncomputable def seqMultiset (A p : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda A
    (fun a => CARD_1.card (RELAT_1.dom (RELAT_1.restrictRng (TARSKI.singleton a) p))))

theorem seqMultiset_isMultiset (A : TarskiSet.{u}) {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    isMultiset A (seqMultiset A p) := by
  rw [th27]
  have ⟨hfun, hdom, happ⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda A
    (fun a => CARD_1.card (RELAT_1.dom (RELAT_1.restrictRng (TARSKI.singleton a) p))))
  refine ⟨PARTFUN1.partFunc_of hfun (fun z hz => hdom ▸ hz) ?_,
    ⟨fun _ => hdom, fun h => absurd h nat_ne_empty⟩⟩
  intro y hy
  rcases (FUNCT_1.def3 hfun.2).mp hy with ⟨a, ha, rfl⟩
  rw [hdom] at ha
  rw [happ a ha]
  exact card_isNat (restrictRng_dom_finite hp)

theorem def7 {A p a : TarskiSet.{u}} (ha : a ∈ A) :
    FUNCT_1.apply (seqMultiset A p) a =
      CARD_1.card (RELAT_1.dom (RELAT_1.restrictRng (TARSKI.singleton a) p)) :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda A
    (fun b => CARD_1.card (RELAT_1.dom (RELAT_1.restrictRng (TARSKI.singleton b) p))))).2.2 a ha

/-- `MONOID_1:36` (`Th36`) — `|.<*> A.|.a = 0`. -/
theorem th36 {A a : TarskiSet.{u}} (ha : a ∈ A) :
    FUNCT_1.apply (seqMultiset A (FINSEQ_1.emptySeq A)) a = (∅ : TarskiSet.{u}) := by
  rw [def7 ha, FINSEQ_1.emptySeq]
  have he : RELAT_1.dom (RELAT_1.restrictRng (TARSKI.singleton a) (∅ : TarskiSet.{u})) = ∅ := by
    apply eq_of_mem; intro k
    refine ⟨fun hk => ?_, fun hk => (not_mem_empty k hk).elim⟩
    have h1 := ((FUNCT_1.th54 FUNCT_1.empty_isFunction).mp hk).1
    rw [RELAT_1.th38.1] at h1; exact h1
  rw [he]; exact CARD_1.th27

/-- `MONOID_1:37` (`Th37`) — `|.<*> A.| = A --> 0`. -/
theorem th37 (A : TarskiSet.{u}) :
    seqMultiset A (FINSEQ_1.emptySeq A) = FUNCOP_1.mapsTo A (∅ : TarskiSet.{u}) := by
  apply th32 (seqMultiset_isMultiset A FINSEQ_1.empty_isFinSequence)
    (mapsTo_nat_isMultiset A ORDINAL1.empty_isNatural)
  intro a ha; exact (th36 ha).trans (FUNCOP_1.th7 ha).symm

/-- `MONOID_1:39` (`Th39`) — `|.p ^ <*a*>.| = |.p.| [*] chi a`. -/
theorem th39 {A p a : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) (ha : a ∈ A) :
    seqMultiset A (FINSEQ_1.concat p (FINSEQ_1.singletonSeq a)) =
      ALGSTR_0.mul (MultiSet_over A).toMultMagma (seqMultiset A p) (chiElem A a) := by
  have hpa := FINSEQ_1.concat_isFinSequence hp (FINSEQ_1.singletonSeq_isFinSequence a)
  have hmul : isMultiset A (ALGSTR_0.mul (MultiSet_over A).toMultMagma (seqMultiset A p) (chiElem A a)) :=
    FUNCT_2.th5 (MultiSet_over A).multF_binOp (Funcs_ne_empty A nat_ne_empty)
      (pair_mem_prod (seqMultiset_isMultiset A hp) (chiElem_isMultiset A a))
  apply th32 (seqMultiset_isMultiset A hpa) hmul
  intro b hb
  rw [def7 hb, th29 (seqMultiset_isMultiset A hp) (chiElem_isMultiset A a) hb, def7 hb]
  by_cases hba : b = a
  · subst hba
    rw [(th31 ha ha).1, th34 hp]
    have hnotin : XCMPLX_0.add (FINSEQ_1.len p) FUNCT_3.one ∉
        RELAT_1.dom (RELAT_1.restrictRng (TARSKI.singleton b) p) := by
      intro hmem
      have h1 := ((FUNCT_1.th54 hp.1).mp hmem).1
      rw [← FINSEQ_1.def3 hp] at h1
      rw [FINSEQ_1.th10 (FINSEQ_1.len_isNatural hp)] at h1
      exact ((XBOOLE_0.def5 _ _ _).mp h1).2 ((TARSKI.def1 _ _).mpr rfl)
    exact CARD_2.th41 (restrictRng_dom_finite hp) hnotin
  · rw [(th31 ha hb).2 hba, th35 hp hba]
    have hcN : ORDINAL1.isNatural (CARD_1.card (RELAT_1.dom (RELAT_1.restrictRng (TARSKI.singleton b) p))) :=
      card_isNat (restrictRng_dom_finite hp)
    exact (nat_add_zero hcN).symm

/-- `MONOID_1:38` (`Th38`) — `|.<*a*>.| = chi a`. -/
theorem th38 {A a : TarskiSet.{u}} (ha : a ∈ A) :
    seqMultiset A (FINSEQ_1.singletonSeq a) = chiElem A a := by
  have h0 : FINSEQ_1.concat (∅ : TarskiSet.{u}) (FINSEQ_1.singletonSeq a) =
      FINSEQ_1.singletonSeq a := (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence a)).2
  rw [← h0, th39 FINSEQ_1.empty_isFinSequence ha]
  have h37 : seqMultiset A (∅ : TarskiSet.{u}) = FUNCOP_1.mapsTo A (∅ : TarskiSet.{u}) := th37 A
  rw [h37]
  have hwu := funcLoopStr_isWellUnital nat_ne_empty nat_add_0_isUnital A
  have h1 := (hwu (chiElem A a) (SUBSET_1.isElement_of (chiElem_isMultiset A a))).2
  change ALGSTR_0.mul (MultiSet_over A).toMultMagma (MultiSet_over A).OneF (chiElem A a) = chiElem A a at h1
  rw [(th26 A).2.2] at h1
  exact h1

/-- `MONOID_1:40` (`Th40`) — `|.p ^ q.| = |.p.| [*] |.q.|`. -/
theorem th40 {A p q : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequenceOf A p) (hq : FINSEQ_1.isFinSequenceOf A q) :
    seqMultiset A (FINSEQ_1.concat p q) =
      ALGSTR_0.mul (MultiSet_over A).toMultMagma (seqMultiset A p) (seqMultiset A q) := by
  -- Induction on q using FINSEQ_2.sch_IndSeqD
  refine FINSEQ_2.sch_IndSeqD
    (fun r => seqMultiset A (FINSEQ_1.concat p r) =
      ALGSTR_0.mul (MultiSet_over A).toMultMagma (seqMultiset A p) (seqMultiset A r)) ?_ ?_ hq
  · rw [(FINSEQ_1.th34 hp.1).1]
    have h37 : seqMultiset A (∅ : TarskiSet.{u}) = FUNCOP_1.mapsTo A (∅ : TarskiSet.{u}) := th37 A
    rw [h37]
    have hwu := funcLoopStr_isWellUnital nat_ne_empty nat_add_0_isUnital A
    have h1 := (hwu (seqMultiset A p) (SUBSET_1.isElement_of (seqMultiset_isMultiset A hp.1))).1
    change ALGSTR_0.mul (MultiSet_over A).toMultMagma (seqMultiset A p) (MultiSet_over A).OneF = seqMultiset A p at h1
    rw [(th26 A).2.2] at h1
    exact h1.symm
  · intro r x hr hx ih
    have hpr : FINSEQ_1.isFinSequence (FINSEQ_1.concat p r) :=
      FINSEQ_1.concat_isFinSequence hp.1 hr.1
    rw [← FINSEQ_1.th32 hp.1 hr.1 (FINSEQ_1.singletonSeq_isFinSequence x),
        th39 hpr hx, ih, th39 hr.1 hx]
    have hass := (th23 (G := (MONOID_0.NAT_add_0.{u}).toMultMagma) nat_ne_empty A).2.1 nat_add_0_isAssociative
    exact hass (seqMultiset A p) (seqMultiset A r) (chiElem A x)
      (SUBSET_1.isElement_of (seqMultiset_isMultiset A hp.1))
      (SUBSET_1.isElement_of (seqMultiset_isMultiset A hr.1))
      (SUBSET_1.isElement_of (chiElem_isMultiset A x))

/-- `MONOID_1:41` (`Th41`) — `|.n |-> a.|.a = n ∧ (b ≠ a → |.n |-> a.|.b = 0)`. -/
theorem th41 {A n a : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (ha : a ∈ A) :
    FUNCT_1.apply (seqMultiset A (FINSEQ_2.constSeq n a)) a = n ∧
    ∀ b, b ∈ A → b ≠ a → FUNCT_1.apply (seqMultiset A (FINSEQ_2.constSeq n a)) b = (∅ : TarskiSet.{u}) := by
  revert hn
  refine NAT_1.sch_Ind
    (fun k => FUNCT_1.apply (seqMultiset A (FINSEQ_2.constSeq k a)) a = k ∧
      ∀ b, b ∈ A → b ≠ a → FUNCT_1.apply (seqMultiset A (FINSEQ_2.constSeq k a)) b = (∅ : TarskiSet.{u}))
    ?_ ?_ n
  · rw [FINSEQ_2.th58]
    exact ⟨th36 ha, fun b hb _ => th36 hb⟩
  · intro k hk ⟨ih1, ih2⟩
    have hfs : FINSEQ_1.isFinSequence (FINSEQ_2.constSeq k a) := (FINSEQ_2.th63 hk ha).1
    rw [FINSEQ_2.th60 hk a, th39 hfs ha]
    constructor
    · rw [th29 (seqMultiset_isMultiset A hfs) (chiElem_isMultiset A a) ha, ih1, (th31 ha ha).1]
    · intro b hb hba
      rw [th29 (seqMultiset_isMultiset A hfs) (chiElem_isMultiset A a) hb, ih2 b hb hba,
          (th31 ha hb).2 hba]
      exact zero_add_nat ORDINAL1.empty_isNatural

/-- `MONOID_1:42` (`Th42`) — `|.p.| ∈ finite-MultiSet_over A`. -/
theorem th42 {A p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequenceOf A p) :
    seqMultiset A p ∈ (finiteMultiSet_over A).carrier := by
  rw [def6 (seqMultiset_isMultiset A hp.1)]
  have hsub : multisetSupport (seqMultiset A p) ⊆ RELAT_1.rng p := by
    intro a ha
    have ⟨haA, hne⟩ := (mem_multisetSupport (seqMultiset_isMultiset A hp.1)).mp ha
    rw [def7 haA] at hne
    have hdom_ne : RELAT_1.dom (RELAT_1.restrictRng (TARSKI.singleton a) p) ≠ ∅ := by
      intro he; rw [he, CARD_1.th27] at hne; exact hne rfl
    obtain ⟨k, hk⟩ := exists_mem_of_ne_empty hdom_ne
    have ⟨hkp, hka⟩ := (FUNCT_1.th54 hp.1.1).mp hk
    rw [TARSKI.def1] at hka
    exact (FUNCT_1.def3 hp.1.1.2).mpr ⟨k, hkp, hka.symm⟩
  have hrng_fin : FINSET_1.isFinite (RELAT_1.rng p) :=
    FINSET_1.th8 hp.1.1 (by rw [← FINSEQ_1.def3 hp.1]; exact FINSEQ_1.seg_isFinite (FINSEQ_1.len_isNatural hp.1))
  exact FINSET_1.subset_isFinite hsub hrng_fin

/-- `MONOID_1:43` (`Th43`) — every element of `finite-MultiSet_over A` is `|.p.|` for some `FinSequence of A`. -/
theorem th43 {A x : TarskiSet.{u}} (hx : x ∈ (finiteMultiSet_over A).carrier) :
    ∃ p, FINSEQ_1.isFinSequenceOf A p ∧ x = seqMultiset A p := by
  have ⟨hxM, hxFin⟩ := mem_finiteMultiSetCarrier.mp hx
  -- Induction on the finite set S = multisetSupport x
  suffices hgen : ∀ S, FINSET_1.isFinite S →
      ∀ f, isMultiset A f → multisetSupport f = S →
      ∃ p, FINSEQ_1.isFinSequenceOf A p ∧ f = seqMultiset A p from
    hgen (multisetSupport x) hxFin x hxM rfl
  intro S hS
  refine FINSET_1.sch_Finite
    (fun T => ∀ f, isMultiset A f → multisetSupport f = T →
      ∃ p, FINSEQ_1.isFinSequenceOf A p ∧ f = seqMultiset A p) hS ?_ ?_
  · intro f hf hsupp
    refine ⟨FINSEQ_1.emptySeq A, FINSEQ_1.emptySeq_isFinSequenceOf A, ?_⟩
    rw [th37]
    apply th32 hf (mapsTo_nat_isMultiset A ORDINAL1.empty_isNatural)
    intro a ha
    rw [FUNCOP_1.th7 ha]
    exact Classical.byContradiction fun hne => by
      have hm : a ∈ multisetSupport f := (mem_multisetSupport hf).mpr ⟨ha, hne⟩
      rw [hsupp] at hm; exact not_mem_empty a hm
  · intro a B _haB _hB ih f hf hsupp
    by_cases ha_in_B : a ∈ B
    · have hB_eq : B ∪ TARSKI.singleton a = B := by
        apply eq_of_mem; intro z; rw [XBOOLE_0.def3, TARSKI.def1]
        exact ⟨fun hz => hz.elim id (fun h => h ▸ ha_in_B), Or.inl⟩
      exact ih f hf (hsupp.trans hB_eq)
    -- Split f = g [*] |. (f.a) |-> a .| where g agrees with f off a and g.a = 0
    have haS : a ∈ multisetSupport f := by
      rw [hsupp]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 a a).mpr rfl))
    have ⟨haA, _⟩ := (mem_multisetSupport hf).mp haS
    let n := FUNCT_1.apply f a
    have hn : ORDINAL1.isNatural n := FUNCT_2.th5 ((th27 A f).mp hf) nat_ne_empty haA
    let G : TarskiSet.{u} → TarskiSet.{u} := fun b =>
      if b = a then (∅ : TarskiSet.{u}) else FUNCT_1.apply f b
    obtain ⟨g, hgfun, hgdom, hgapp⟩ := FUNCT_1.sch_Lambda A G
    have hgM : isMultiset A g := by
      rw [th27]
      refine ⟨PARTFUN1.partFunc_of hgfun (hgdom ▸ fun _ h => h) ?_,
        ⟨fun _ => hgdom, fun h => absurd h nat_ne_empty⟩⟩
      intro y hy
      rcases (FUNCT_1.def3 hgfun.2).mp hy with ⟨b, hb, rfl⟩
      rw [hgdom] at hb; rw [hgapp b hb]
      by_cases hba : b = a
      · simp only [G, ite_eq_left hba]; exact ORDINAL1.empty_isNatural
      · simp only [G, ite_eq_right hba]; exact FUNCT_2.th5 ((th27 A f).mp hf) nat_ne_empty hb
    have hgsupp : multisetSupport g = B := by
      apply eq_of_mem; intro b
      rw [mem_multisetSupport hgM]
      constructor
      · rintro ⟨hbA, hne⟩
        rw [hgapp b hbA] at hne
        by_cases hba : b = a
        · simp only [G, ite_eq_left hba] at hne; exact (hne rfl).elim
        · simp only [G, ite_eq_right hba] at hne
          have hbS : b ∈ multisetSupport f := (mem_multisetSupport hf).mpr ⟨hbA, hne⟩
          rw [hsupp, XBOOLE_0.def3, TARSKI.def1] at hbS
          exact hbS.elim id (fun h => absurd h hba)
      · intro hbB
        have hba : b ≠ a := fun h => ha_in_B (h ▸ hbB)
        have hbS : b ∈ multisetSupport f := by
          rw [hsupp]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hbB)
        have ⟨hbA, hne⟩ := (mem_multisetSupport hf).mp hbS
        refine ⟨hbA, ?_⟩
        rw [hgapp b hbA]; simp only [G, ite_eq_right hba]; exact hne
    obtain ⟨p, hp, rfl⟩ := ih g hgM hgsupp
    have hq : FINSEQ_1.isFinSequenceOf A (FINSEQ_2.constSeq n a) := FINSEQ_2.th63 hn haA
    refine ⟨FINSEQ_1.concat p (FINSEQ_2.constSeq n a),
      FINSEQ_1.th75 hp hq, ?_⟩
    rw [th40 hp hq]
    apply th32 hf (FUNCT_2.th5 (MultiSet_over A).multF_binOp (Funcs_ne_empty A nat_ne_empty)
      (pair_mem_prod hgM (seqMultiset_isMultiset A hq.1)))
    intro b hb
    show FUNCT_1.apply f b = FUNCT_1.apply (ALGSTR_0.mul (MultiSet_over A).toMultMagma (seqMultiset A p) (seqMultiset A (FINSEQ_2.constSeq n a))) b
    rw [th29 hgM (seqMultiset_isMultiset A hq.1) hb, hgapp b hb]
    by_cases hba : b = a
    · subst hba
      simp only [G, ite_eq_left rfl]
      rw [(th41 hn haA).1]
      exact (zero_add_nat hn).symm
    · simp only [G, ite_eq_right hba]
      rw [(th41 hn haA).2 b hb hba]
      have hfbN : ORDINAL1.isNatural (FUNCT_1.apply f b) :=
        FUNCT_2.th5 ((th27 A f).mp hf) nat_ne_empty hb
      exact (nat_add_zero hfbN).symm

/-! ## Monoid of Subsets of a Semigroup (`Def8`–`Def9`, `Th44`–`Th57`) -/

private theorem bool_ne_empty (X : TarskiSet.{u}) : ZFMISC_1.bool X ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have h0 : (∅ : TarskiSet.{u}) ∈ ZFMISC_1.bool X := (ZFMISC_1.def1 X ∅).mpr XBOOLE_1.th2
  rw [h] at h0; exact not_mem_empty _ h0

/-- `MONOID_1:def 8` — `f.:^2 : [:bool D1, bool D2:] → bool D`, image of Cartesian product. -/
noncomputable def boolOp (D1 D2 _D f : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda
    (ZFMISC_1.product (ZFMISC_1.bool D1) (ZFMISC_1.bool D2))
    (fun p => RELAT_1.image f (ZFMISC_1.product (XTUPLE_0.fst p) (XTUPLE_0.snd p))))

theorem boolOp_isFunctionOf {D1 D2 D f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f (ZFMISC_1.product D1 D2) D) :
    FUNCT_2.isFunctionOf (boolOp D1 D2 D f)
      (ZFMISC_1.product (ZFMISC_1.bool D1) (ZFMISC_1.bool D2)) (ZFMISC_1.bool D) := by
  have ⟨hfun, hdom, happ⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product (ZFMISC_1.bool D1) (ZFMISC_1.bool D2))
    (fun p => RELAT_1.image f (ZFMISC_1.product (XTUPLE_0.fst p) (XTUPLE_0.snd p))))
  refine ⟨PARTFUN1.partFunc_of hfun (hdom ▸ fun _ hp => hp) ?_,
    ⟨fun _ => hdom, fun he => absurd he (bool_ne_empty D)⟩⟩
  intro y hy
  rcases (FUNCT_1.def3 hfun.2).mp hy with ⟨p, hp, rfl⟩
  rw [hdom] at hp
  rw [happ _ hp]
  apply (ZFMISC_1.def1 D _).mpr
  intro z hz
  obtain ⟨u, huf, _⟩ := (RELAT_1.def13 f _ z).mp hz
  exact RELSET_1.relationOf_valued hf.1.2 z ((RELAT_1.rng_iff f z).mpr ⟨u, huf⟩)

theorem def8 {D1 D2 D f p : TarskiSet.{u}}
    (hp : p ∈ ZFMISC_1.product (ZFMISC_1.bool D1) (ZFMISC_1.bool D2)) :
    FUNCT_1.apply (boolOp D1 D2 D f) p =
      RELAT_1.image f (ZFMISC_1.product (XTUPLE_0.fst p) (XTUPLE_0.snd p)) :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product (ZFMISC_1.bool D1) (ZFMISC_1.bool D2))
    (fun q => RELAT_1.image f (ZFMISC_1.product (XTUPLE_0.fst q) (XTUPLE_0.snd q))))).2.2 p hp

/-- `MONOID_1:44` (`Th44`) — `(f.:^2).(X1, X2) = f.:[:X1, X2:]`. -/
theorem th44 {D1 D2 D f X1 X2 : TarskiSet.{u}} (hX1 : X1 ⊆ D1) (hX2 : X2 ⊆ D2) :
    FUNCT_1.apply (boolOp D1 D2 D f) (TARSKI.pair X1 X2) =
      RELAT_1.image f (ZFMISC_1.product X1 X2) := by
  have hp : TARSKI.pair X1 X2 ∈ ZFMISC_1.product (ZFMISC_1.bool D1) (ZFMISC_1.bool D2) :=
    pair_mem_prod ((ZFMISC_1.def1 D1 X1).mpr hX1) ((ZFMISC_1.def1 D2 X2).mpr hX2)
  rw [def8 hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- `MONOID_1:45` (`Th45`) — `x1 ∈ X1 ∧ x2 ∈ X2 → f.(x1, x2) ∈ (f.:^2).(X1, X2)`. -/
theorem th45 {D1 D2 D f X1 X2 x1 x2 : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f (ZFMISC_1.product D1 D2) D)
    (hX1 : X1 ⊆ D1) (hX2 : X2 ⊆ D2) (hx1 : x1 ∈ X1) (hx2 : x2 ∈ X2) :
    FUNCT_1.apply f (TARSKI.pair x1 x2) ∈ FUNCT_1.apply (boolOp D1 D2 D f) (TARSKI.pair X1 X2) := by
  rw [th44 hX1 hX2]
  have hp_dom : TARSKI.pair x1 x2 ∈ RELAT_1.dom f :=
    (hf.2.1 hD).symm ▸ pair_mem_prod (hX1 x1 hx1) (hX2 x2 hx2)
  exact (RELAT_1.def13 f _ _).mpr ⟨TARSKI.pair x1 x2,
    (FUNCT_1.th1 hf.1.1.2).mpr ⟨hp_dom, rfl⟩, pair_mem_prod hx1 hx2⟩

/-- `MONOID_1:46` (`Th46`) — `y ∈ (f.:^2).(X1, X2) ↔ ∃ a ∈ X1, ∃ b ∈ X2, y = f.(a, b)`. -/
theorem th46 {D1 D2 D f X1 X2 y : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f (ZFMISC_1.product D1 D2) D)
    (hX1 : X1 ⊆ D1) (hX2 : X2 ⊆ D2) :
    y ∈ FUNCT_1.apply (boolOp D1 D2 D f) (TARSKI.pair X1 X2) ↔
      ∃ a b, a ∈ D1 ∧ b ∈ D2 ∧ y = FUNCT_1.apply f (TARSKI.pair a b) ∧ a ∈ X1 ∧ b ∈ X2 := by
  rw [th44 hX1 hX2, RELAT_1.def13]
  constructor
  · rintro ⟨p, hpf, hp⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 X1 X2 p).mp hp
    have hy := ((FUNCT_1.th1 hf.1.1.2).mp hpf).2
    exact ⟨a, b, hX1 a ha, hX2 b hb, hy, ha, hb⟩
  · rintro ⟨a, b, haD, hbD, rfl, haX, hbX⟩
    have hp_dom : TARSKI.pair a b ∈ RELAT_1.dom f :=
      (hf.2.1 hD).symm ▸ pair_mem_prod haD hbD
    exact ⟨TARSKI.pair a b, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hp_dom, rfl⟩, pair_mem_prod haX hbX⟩

/-- `MONOID_1:47` (`Th47`) — `o is commutative → o.:[:X, Y:] = o.:[:Y, X:]`. -/
theorem th47 {D o X Y : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (ho : BINOP_1.isBinOp o D) (hcomm : BINOP_1.isCommutative o D) :
    RELAT_1.image o (ZFMISC_1.product X Y) = RELAT_1.image o (ZFMISC_1.product Y X) := by
  apply eq_of_mem; intro z
  rw [RELAT_1.def13, RELAT_1.def13]
  constructor
  · rintro ⟨p, hpo, hp⟩
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 X Y p).mp hp
    have ⟨hdom, hz⟩ := (FUNCT_1.th1 ho.1.1.2).mp hpo
    rw [ho.2.1 hD] at hdom
    have ⟨hxD, hyD⟩ := ZFMISC_1.th87.mp hdom
    have heq : FUNCT_1.apply o (TARSKI.pair x y) = FUNCT_1.apply o (TARSKI.pair y x) :=
      hcomm x y (SUBSET_1.isElement_of hxD) (SUBSET_1.isElement_of hyD)
    refine ⟨TARSKI.pair y x, (FUNCT_1.th1 ho.1.1.2).mpr ⟨(ho.2.1 hD).symm ▸ pair_mem_prod hyD hxD, hz.trans heq⟩, pair_mem_prod hy hx⟩
  · rintro ⟨p, hpo, hp⟩
    obtain ⟨y, x, hy, hx, rfl⟩ := (ZFMISC_1.def2 Y X p).mp hp
    have ⟨hdom, hz⟩ := (FUNCT_1.th1 ho.1.1.2).mp hpo
    rw [ho.2.1 hD] at hdom
    have ⟨hyD, hxD⟩ := ZFMISC_1.th87.mp hdom
    have heq : FUNCT_1.apply o (TARSKI.pair y x) = FUNCT_1.apply o (TARSKI.pair x y) :=
      hcomm y x (SUBSET_1.isElement_of hyD) (SUBSET_1.isElement_of hxD)
    refine ⟨TARSKI.pair x y, (FUNCT_1.th1 ho.1.1.2).mpr ⟨(ho.2.1 hD).symm ▸ pair_mem_prod hxD hyD, hz.trans heq⟩, pair_mem_prod hx hy⟩

/-- `MONOID_1:48` (`Th48`) — `o is associative → o.:[:o.:[:X, Y:], Z:] = o.:[:X, o.:[:Y, Z:]:]`. -/
theorem th48 {D o X Y Z : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (ho : BINOP_1.isBinOp o D) (hassoc : BINOP_1.isAssociative o D) :
    RELAT_1.image o (ZFMISC_1.product (RELAT_1.image o (ZFMISC_1.product X Y)) Z) =
      RELAT_1.image o (ZFMISC_1.product X (RELAT_1.image o (ZFMISC_1.product Y Z))) := by
  apply eq_of_mem; intro w
  rw [RELAT_1.def13, RELAT_1.def13]
  constructor
  · rintro ⟨p, hpo, hp⟩
    obtain ⟨u, z, hu, hz, rfl⟩ := (ZFMISC_1.def2 _ Z p).mp hp
    have ⟨hdom1, hw⟩ := (FUNCT_1.th1 ho.1.1.2).mp hpo
    rw [ho.2.1 hD] at hdom1
    have ⟨_, hzD⟩ := ZFMISC_1.th87.mp hdom1
    obtain ⟨q, hqo, hq⟩ := (RELAT_1.def13 o _ u).mp hu
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 X Y q).mp hq
    have ⟨hdom2, hu_eq⟩ := (FUNCT_1.th1 ho.1.1.2).mp hqo
    rw [ho.2.1 hD] at hdom2
    have ⟨hxD, hyD⟩ := ZFMISC_1.th87.mp hdom2
    have hyzD : FUNCT_1.apply o (TARSKI.pair y z) ∈ D := FUNCT_2.th5 ho hD (pair_mem_prod hyD hzD)
    have hyz_im : FUNCT_1.apply o (TARSKI.pair y z) ∈ RELAT_1.image o (ZFMISC_1.product Y Z) :=
      (RELAT_1.def13 o _ _).mpr ⟨TARSKI.pair y z,
        (FUNCT_1.th1 ho.1.1.2).mpr ⟨(ho.2.1 hD).symm ▸ pair_mem_prod hyD hzD, rfl⟩, pair_mem_prod hy hz⟩
    have hass := hassoc x y z (SUBSET_1.isElement_of hxD) (SUBSET_1.isElement_of hyD) (SUBSET_1.isElement_of hzD)
    refine ⟨TARSKI.pair x (FUNCT_1.apply o (TARSKI.pair y z)),
      (FUNCT_1.th1 ho.1.1.2).mpr ⟨(ho.2.1 hD).symm ▸ pair_mem_prod hxD hyzD, ?_⟩, pair_mem_prod hx hyz_im⟩
    rw [hw, hu_eq]; exact hass.symm
  · rintro ⟨p, hpo, hp⟩
    obtain ⟨x, v, hx, hv, rfl⟩ := (ZFMISC_1.def2 X _ p).mp hp
    have ⟨hdom1, hw⟩ := (FUNCT_1.th1 ho.1.1.2).mp hpo
    rw [ho.2.1 hD] at hdom1
    have ⟨hxD, _⟩ := ZFMISC_1.th87.mp hdom1
    obtain ⟨q, hqo, hq⟩ := (RELAT_1.def13 o _ v).mp hv
    obtain ⟨y, z, hy, hz, rfl⟩ := (ZFMISC_1.def2 Y Z q).mp hq
    have ⟨hdom2, hv_eq⟩ := (FUNCT_1.th1 ho.1.1.2).mp hqo
    rw [ho.2.1 hD] at hdom2
    have ⟨hyD, hzD⟩ := ZFMISC_1.th87.mp hdom2
    have hxyD : FUNCT_1.apply o (TARSKI.pair x y) ∈ D := FUNCT_2.th5 ho hD (pair_mem_prod hxD hyD)
    have hxy_im : FUNCT_1.apply o (TARSKI.pair x y) ∈ RELAT_1.image o (ZFMISC_1.product X Y) :=
      (RELAT_1.def13 o _ _).mpr ⟨TARSKI.pair x y,
        (FUNCT_1.th1 ho.1.1.2).mpr ⟨(ho.2.1 hD).symm ▸ pair_mem_prod hxD hyD, rfl⟩, pair_mem_prod hx hy⟩
    have hass := hassoc x y z (SUBSET_1.isElement_of hxD) (SUBSET_1.isElement_of hyD) (SUBSET_1.isElement_of hzD)
    refine ⟨TARSKI.pair (FUNCT_1.apply o (TARSKI.pair x y)) z,
      (FUNCT_1.th1 ho.1.1.2).mpr ⟨(ho.2.1 hD).symm ▸ pair_mem_prod hxyD hzD, ?_⟩, pair_mem_prod hxy_im hz⟩
    rw [hw, hv_eq]; exact hass

/-- `MONOID_1:49` (`Th49`) — `o is commutative → o.:^2 is commutative`. -/
theorem th49 {D o : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (ho : BINOP_1.isBinOp o D) (hcomm : BINOP_1.isCommutative o D) :
    BINOP_1.isCommutative (boolOp D D D o) (ZFMISC_1.bool D) := by
  intro X Y hX hY
  have hX' : X ⊆ D := (ZFMISC_1.def1 D X).mp (mem_of_elem (bool_ne_empty D) hX)
  have hY' : Y ⊆ D := (ZFMISC_1.def1 D Y).mp (mem_of_elem (bool_ne_empty D) hY)
  simp only [BINOP_1.apply2]
  rw [th44 hX' hY', th44 hY' hX']
  exact th47 hD ho hcomm

/-- `MONOID_1:50` (`Th50`) — `o is associative → o.:^2 is associative`. -/
theorem th50 {D o : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (ho : BINOP_1.isBinOp o D) (hassoc : BINOP_1.isAssociative o D) :
    BINOP_1.isAssociative (boolOp D D D o) (ZFMISC_1.bool D) := by
  intro X Y Z hX hY hZ
  have hX' : X ⊆ D := (ZFMISC_1.def1 D X).mp (mem_of_elem (bool_ne_empty D) hX)
  have hY' : Y ⊆ D := (ZFMISC_1.def1 D Y).mp (mem_of_elem (bool_ne_empty D) hY)
  have hZ' : Z ⊆ D := (ZFMISC_1.def1 D Z).mp (mem_of_elem (bool_ne_empty D) hZ)
  have hbo := boolOp_isFunctionOf ho
  have hXY' : RELAT_1.image o (ZFMISC_1.product X Y) ⊆ D := by
    rw [← th44 (D := D) hX' hY']
    exact (ZFMISC_1.def1 D _).mp (FUNCT_2.th5 hbo (bool_ne_empty D)
      (pair_mem_prod ((ZFMISC_1.def1 D X).mpr hX') ((ZFMISC_1.def1 D Y).mpr hY')))
  have hYZ' : RELAT_1.image o (ZFMISC_1.product Y Z) ⊆ D := by
    rw [← th44 (D := D) hY' hZ']
    exact (ZFMISC_1.def1 D _).mp (FUNCT_2.th5 hbo (bool_ne_empty D)
      (pair_mem_prod ((ZFMISC_1.def1 D Y).mpr hY') ((ZFMISC_1.def1 D Z).mpr hZ')))
  simp only [BINOP_1.apply2]
  rw [th44 hX' hY', th44 hY' hZ', th44 hX' hYZ', th44 hXY' hZ']
  exact (th48 hD ho hassoc).symm

/-- `MONOID_1:51` (`Th51`) — `a is_a_unity_wrt o → o.:[:{a}, X:] = D ∩ X ∧ o.:[:X, {a}:] = D ∩ X`. -/
theorem th51 {D o a X : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (ho : BINOP_1.isBinOp o D) (ha : a ∈ D) (hu : BINOP_1.is_a_unity_wrt a o D) :
    RELAT_1.image o (ZFMISC_1.product (TARSKI.singleton a) X) = D ∩ X ∧
    RELAT_1.image o (ZFMISC_1.product X (TARSKI.singleton a)) = D ∩ X := by
  constructor
  · apply eq_of_mem; intro z
    rw [RELAT_1.def13, XBOOLE_0.def4]
    constructor
    · rintro ⟨p, hpo, hp⟩
      obtain ⟨u, x, hu1, hx, rfl⟩ := (ZFMISC_1.def2 _ X p).mp hp
      rw [(TARSKI.def1 a u).mp hu1] at hpo
      have ⟨hdom, hz⟩ := (FUNCT_1.th1 ho.1.1.2).mp hpo
      rw [ho.2.1 hD] at hdom
      have ⟨_, hxD⟩ := ZFMISC_1.th87.mp hdom
      have heq : FUNCT_1.apply o (TARSKI.pair a x) = x := hu.1 x (SUBSET_1.isElement_of hxD)
      rw [hz, heq]; exact ⟨hxD, hx⟩
    · rintro ⟨hzD, hzX⟩
      refine ⟨TARSKI.pair a z,
        (FUNCT_1.th1 ho.1.1.2).mpr ⟨(ho.2.1 hD).symm ▸ pair_mem_prod ha hzD,
          (hu.1 z (SUBSET_1.isElement_of hzD)).symm⟩,
        pair_mem_prod ((TARSKI.def1 a a).mpr rfl) hzX⟩
  · apply eq_of_mem; intro z
    rw [RELAT_1.def13, XBOOLE_0.def4]
    constructor
    · rintro ⟨p, hpo, hp⟩
      obtain ⟨x, u, hx, hu1, rfl⟩ := (ZFMISC_1.def2 X _ p).mp hp
      rw [(TARSKI.def1 a u).mp hu1] at hpo
      have ⟨hdom, hz⟩ := (FUNCT_1.th1 ho.1.1.2).mp hpo
      rw [ho.2.1 hD] at hdom
      have ⟨hxD, _⟩ := ZFMISC_1.th87.mp hdom
      have heq : FUNCT_1.apply o (TARSKI.pair x a) = x := hu.2 x (SUBSET_1.isElement_of hxD)
      rw [hz, heq]; exact ⟨hxD, hx⟩
    · rintro ⟨hzD, hzX⟩
      refine ⟨TARSKI.pair z a,
        (FUNCT_1.th1 ho.1.1.2).mpr ⟨(ho.2.1 hD).symm ▸ pair_mem_prod hzD ha,
          (hu.2 z (SUBSET_1.isElement_of hzD)).symm⟩,
        pair_mem_prod hzX ((TARSKI.def1 a a).mpr rfl)⟩

/-- `MONOID_1:52` (`Th52`) — `a is_a_unity_wrt o → {a} is_a_unity_wrt o.:^2 ∧ o.:^2 is having_a_unity ∧ unity (o.:^2) = {a}`. -/
theorem th52 {D o a : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (ho : BINOP_1.isBinOp o D) (ha : a ∈ D) (hu : BINOP_1.is_a_unity_wrt a o D) :
    BINOP_1.is_a_unity_wrt (TARSKI.singleton a) (boolOp D D D o) (ZFMISC_1.bool D) ∧
    SETWISEO.isHavingAUnity (boolOp D D D o) (ZFMISC_1.bool D) ∧
    SETWISEO.unity (boolOp D D D o) (ZFMISC_1.bool D) = TARSKI.singleton a := by
  have hsa : TARSKI.singleton a ⊆ D := ZFMISC_1.th31.mpr ha
  have hu2 : BINOP_1.is_a_unity_wrt (TARSKI.singleton a) (boolOp D D D o) (ZFMISC_1.bool D) := by
    constructor
    · intro X hX
      have hX' : X ⊆ D := (ZFMISC_1.def1 D X).mp (mem_of_elem (bool_ne_empty D) hX)
      simp only [BINOP_1.apply2]
      rw [th44 hsa hX', (th51 hD ho ha hu).1]
      exact eq_of_mem (fun x => ⟨fun hx => ((XBOOLE_0.def4 _ _ _).mp hx).2,
        fun hx => (XBOOLE_0.def4 _ _ _).mpr ⟨hX' x hx, hx⟩⟩)
    · intro X hX
      have hX' : X ⊆ D := (ZFMISC_1.def1 D X).mp (mem_of_elem (bool_ne_empty D) hX)
      simp only [BINOP_1.apply2]
      rw [th44 hX' hsa, (th51 hD ho ha hu).2]
      exact eq_of_mem (fun x => ⟨fun hx => ((XBOOLE_0.def4 _ _ _).mp hx).2,
        fun hx => (XBOOLE_0.def4 _ _ _).mpr ⟨hX' x hx, hx⟩⟩)
  have hhav : SETWISEO.isHavingAUnity (boolOp D D D o) (ZFMISC_1.bool D) :=
    ⟨TARSKI.singleton a, SUBSET_1.isElement_of ((ZFMISC_1.def1 D _).mpr hsa), hu2⟩
  have huniq : SETWISEO.unity (boolOp D D D o) (ZFMISC_1.bool D) = TARSKI.singleton a := by
    have h1 := SETWISEO.unity_spec hhav
    have h2 := SETWISEO.unity_isElement hhav
    exact (hu2.2 _ h2).symm.trans (h1.1 _ (SUBSET_1.isElement_of ((ZFMISC_1.def1 D _).mpr hsa)))
  exact ⟨hu2, hhav, huniq⟩

/-- `MONOID_1:53` (`Th53`) — `o is having_a_unity → o.:^2 is having_a_unity ∧ {unity o} is_a_unity_wrt o.:^2 ∧ unity (o.:^2) = {unity o}`. -/
theorem th53 {D o : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (ho : BINOP_1.isBinOp o D) (hu : SETWISEO.isHavingAUnity o D) :
    SETWISEO.isHavingAUnity (boolOp D D D o) (ZFMISC_1.bool D) ∧
    BINOP_1.is_a_unity_wrt (TARSKI.singleton (SETWISEO.unity o D)) (boolOp D D D o) (ZFMISC_1.bool D) ∧
    SETWISEO.unity (boolOp D D D o) (ZFMISC_1.bool D) = TARSKI.singleton (SETWISEO.unity o D) := by
  have he : SETWISEO.unity o D ∈ D := mem_of_elem hD (SETWISEO.unity_isElement hu)
  have ⟨h1, h2, h3⟩ := th52 hD ho he (SETWISEO.unity_spec hu)
  exact ⟨h2, h1, h3⟩

/-- `MONOID_1:54` (`Th54`) — `o is uniquely-decomposable → o.:^2 is uniquely-decomposable`. -/
theorem th54 {D o : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (ho : BINOP_1.isBinOp o D) (hud : MONOID_0.isUniquelyDecomposableOp o D) :
    MONOID_0.isUniquelyDecomposableOp (boolOp D D D o) (ZFMISC_1.bool D) := by
  have ⟨hhav, _, huniq⟩ := th53 hD ho hud.1
  refine ⟨hhav, fun A B hA hB heq => ?_⟩
  have hA' : A ⊆ D := (ZFMISC_1.def1 D A).mp hA
  have hB' : B ⊆ D := (ZFMISC_1.def1 D B).mp hB
  simp only [BINOP_1.apply2] at heq
  rw [huniq] at heq
  rw [huniq]
  have hmem : SETWISEO.unity o D ∈ FUNCT_1.apply (boolOp D D D o) (TARSKI.pair A B) := by
    rw [heq]; exact (TARSKI.def1 _ _).mpr rfl
  obtain ⟨a0, b0, ha0D, hb0D, hab0, ha0A, hb0B⟩ := (th46 hD ho hA' hB').mp hmem
  have ⟨ha0b0, hb0e⟩ := hud.2 a0 b0 ha0D hb0D hab0.symm
  have ha0e : a0 = SETWISEO.unity o D := ha0b0.trans hb0e
  have hA_eq : A = TARSKI.singleton (SETWISEO.unity o D) := by
    apply eq_of_mem; intro x
    rw [TARSKI.def1]
    constructor
    · intro hxA
      have hxb0 : FUNCT_1.apply o (TARSKI.pair x b0) ∈ TARSKI.singleton (SETWISEO.unity o D) := by
        rw [← heq]; exact th45 hD ho hA' hB' hxA hb0B
      have hxe := (TARSKI.def1 _ _).mp hxb0
      have ⟨h1, h2⟩ := hud.2 x b0 (hA' x hxA) hb0D hxe
      exact h1.trans h2
    · intro rfl; exact ha0e ▸ ha0A
  have hB_eq : B = TARSKI.singleton (SETWISEO.unity o D) := by
    apply eq_of_mem; intro y
    rw [TARSKI.def1]
    constructor
    · intro hyB
      have ha0y : FUNCT_1.apply o (TARSKI.pair a0 y) ∈ TARSKI.singleton (SETWISEO.unity o D) := by
        rw [← heq]; exact th45 hD ho hA' hB' ha0A hyB
      have hye := (TARSKI.def1 _ _).mp ha0y
      exact (hud.2 a0 y ha0D (hB' y hyB) hye).2
    · intro rfl; exact hb0e ▸ hb0B
  exact ⟨hA_eq.trans hB_eq.symm, hB_eq⟩

/-- `MONOID_1:def 9` — `bool G` as a `MultMagma`. -/
noncomputable def boolMagma (G : ALGSTR_0.MultMagma.{u}) : ALGSTR_0.MultMagma.{u} where
  carrier := ZFMISC_1.bool G.carrier
  multF := boolOp G.carrier G.carrier G.carrier G.multF
  multF_binOp := boolOp_isFunctionOf G.multF_binOp

/-- `MONOID_1:def 9` (unital case) — `bool G` as a `MultLoopStr`. -/
noncomputable def boolLoopStr (G : ALGSTR_0.MultMagma.{u}) (hG : G.carrier ≠ (∅ : TarskiSet.{u}))
    (hGu : GROUP_1.isUnital G) : ALGSTR_0.MultLoopStr.{u} where
  carrier := ZFMISC_1.bool G.carrier
  multF := boolOp G.carrier G.carrier G.carrier G.multF
  multF_binOp := boolOp_isFunctionOf G.multF_binOp
  OneF := TARSKI.singleton (SETWISEO.unity G.multF G.carrier)
  oneF_elem := SUBSET_1.isElement_of ((ZFMISC_1.def1 G.carrier _).mpr
    (ZFMISC_1.th31.mpr (mem_of_elem hG (SETWISEO.unity_isElement (MONOID_0.def10.mp hGu)))))

/-- Cluster registration: `bool G is non empty`. -/
theorem boolMagma_nonempty (G : ALGSTR_0.MultMagma.{u}) :
    (boolMagma G).carrier ≠ (∅ : TarskiSet.{u}) :=
  bool_ne_empty G.carrier

/-- Redefinition: for unital `G`, `boolLoopStr G` is `well-unital`. -/
theorem boolLoopStr_isWellUnital {G : ALGSTR_0.MultMagma.{u}} (hG : G.carrier ≠ (∅ : TarskiSet.{u}))
    (hGu : GROUP_1.isUnital G) :
    VECTSP_1.isWellUnital (boolLoopStr G hG hGu) := by
  have ⟨_, hu2, _⟩ := th53 hG G.multF_binOp (MONOID_0.def10.mp hGu)
  intro X hX; exact ⟨hu2.2 X hX, hu2.1 X hX⟩

/-- `MONOID_1:55` (`Th55`) — carrier and multF of `bool G`. -/
theorem th55 (G : ALGSTR_0.MultMagma.{u}) :
    (boolMagma G).carrier = ZFMISC_1.bool G.carrier ∧
    (boolMagma G).multF = boolOp G.carrier G.carrier G.carrier G.multF :=
  ⟨rfl, rfl⟩

/-- `MONOID_1:56` (`Th56`) — `1.(bool G) = {the_unity_wrt (the multF of G)}`. -/
theorem th56 {G : ALGSTR_0.MultMagma.{u}} (hG : G.carrier ≠ (∅ : TarskiSet.{u}))
    (hGu : GROUP_1.isUnital G) :
    (boolLoopStr G hG hGu).OneF = TARSKI.singleton (SETWISEO.unity G.multF G.carrier) :=
  rfl

/-- `MONOID_1:57` (`Th57`) — algebraic properties preserved by `bool G`. -/
theorem th57 {G : ALGSTR_0.MultMagma.{u}} (hG : G.carrier ≠ (∅ : TarskiSet.{u})) :
    (GROUP_1.isCommutative G → GROUP_1.isCommutative (boolMagma G)) ∧
    (GROUP_1.isAssociative G → GROUP_1.isAssociative (boolMagma G)) ∧
    (MONOID_0.isUniquelyDecomposableMagma G → MONOID_0.isUniquelyDecomposableMagma (boolMagma G)) := by
  refine ⟨fun hc => ?_, fun ha => ?_, fun hu => ?_⟩
  · intro X Y hX hY
    exact th49 hG G.multF_binOp (fun a b ha hb => hc a b ha hb) X Y hX hY
  · intro X Y Z hX hY hZ
    have ha' : BINOP_1.isAssociative G.multF G.carrier := fun a b c ha1 hb1 hc1 =>
      (ha a b c ha1 hb1 hc1).symm
    exact (th50 hG G.multF_binOp ha' X Y Z hX hY hZ).symm
  · exact th54 hG G.multF_binOp hu

end MONOID_1
