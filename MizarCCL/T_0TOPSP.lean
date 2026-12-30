module

public import MizarCCL.BORSUK_1
public import MizarCCL.CLASSES1
public import MizarCCL.EQREL_1
public import MizarCCL.TOPS_2

/-
Copyright (c) 1994-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/

/-!
# T_0TOPSP — T_0 Topological Spaces

1-1 Lean 4 translation of Mizar `T_0TOPSP`
(Mariusz Zynel and Adam Guzowski, May 6, 1994).

Translates all 8 definitions (`areHomeomorphic`, `isOpenMap`,
`Indiscernibility`, `Indiscernible`, `T0Reflex`, `T0CanonicalMap`,
`def7` compatibility for `T_0`, `isT0TopSpace`), registrations, and all
13 theorems (`th1`–`th13`).
-/

@[expose] public section

namespace T_0TOPSP

universe u

open XBOOLE_0

/-! ## Local helpers -/

private theorem fn_apply_mem {f X Y x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) (hY : Y ≠ (∅ : TarskiSet.{u})) (hx : x ∈ X) :
    FUNCT_1.apply f x ∈ Y :=
  FUNCT_2.th5 hf hY hx

private theorem fn_dom {f X Y : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) (hY : Y ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.dom f = X :=
  hf.2.1 hY

private theorem image_iff {f A y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    y ∈ RELAT_1.image f A ↔ ∃ x, x ∈ RELAT_1.dom f ∧ x ∈ A ∧ FUNCT_1.apply f x = y := by
  rw [RELAT_1.def13]
  constructor
  · rintro ⟨x, hxy, hxA⟩
    rcases (FUNCT_1.th1 hf.2).mp hxy with ⟨hxdom, hy⟩
    exact ⟨x, hxdom, hxA, hy.symm⟩
  · rintro ⟨x, hxdom, hxA, rfl⟩
    exact ⟨x, (FUNCT_1.th1 hf.2).mpr ⟨hxdom, rfl⟩, hxA⟩

private theorem invimage_iff {f B x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    x ∈ RELAT_1.invimage f B ↔ x ∈ RELAT_1.dom f ∧ FUNCT_1.apply f x ∈ B := by
  rw [RELAT_1.def14]
  constructor
  · rintro ⟨y, hxy, hyB⟩
    rcases (FUNCT_1.th1 hf.2).mp hxy with ⟨hxdom, rfl⟩
    exact ⟨hxdom, hyB⟩
  · rintro ⟨hxdom, hfxB⟩
    exact ⟨FUNCT_1.apply f x, (FUNCT_1.th1 hf.2).mpr ⟨hxdom, rfl⟩, hfxB⟩

/-! ## Preliminaries (`T_0TOPSP:1`, `Def1`–`Def2`) -/

/-- Mizar `T_0TOPSP:1`: If `A ⊆ X` is saturated with respect to `f : X → Y`,
    then `f"(f.:A) = A`. -/
theorem th1 {X Y f A : TarskiSet.{u}}
    (hY : Y ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X Y) (hAX : A ⊆ X)
    (hsat : ∀ x1 x2, x1 ∈ X → x2 ∈ X → x1 ∈ A → FUNCT_1.apply f x1 = FUNCT_1.apply f x2 → x2 ∈ A) :
    RELAT_1.invimage f (RELAT_1.image f A) = A := by
  have hfn := FUNCT_2.functionOf_isFunction hf
  have hdom : RELAT_1.dom f = X := fn_dom hf hY
  apply TARSKI.extensionality; intro x
  rw [invimage_iff hfn]
  constructor
  · rintro ⟨hxdom, hfx⟩
    have hxX : x ∈ X := hdom ▸ hxdom
    rcases (image_iff hfn).mp hfx with ⟨x1, hx1dom, hx1A, hfx1⟩
    exact hsat x1 x (hdom ▸ hx1dom) hxX hx1A hfx1
  · intro hxA
    have hxdom : x ∈ RELAT_1.dom f := hdom.symm ▸ hAX x hxA
    exact ⟨hxdom, (image_iff hfn).mpr ⟨x, hxdom, hxA, rfl⟩⟩

/-- Mizar `T_0TOPSP:def 1`: `T, S are_homeomorphic`. -/
def areHomeomorphic (T S : PRE_TOPC.TopStruct.{u}) : Prop :=
  ∃ f, TOPS_2.isHomeomorphism T S f

/-- Mizar `T_0TOPSP:def 2`: `f is open` (an open map from `T` to `S`). -/
def isOpenMap (T S : PRE_TOPC.TopStruct.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ A, A ⊆ T.carrier → PRE_TOPC.isOpen T A → PRE_TOPC.isOpen S (RELAT_1.image f A)

/-! ## Indiscernibility relation and `T_0`-reflex (`Def3`–`Def6`, `T_0TOPSP:2`–`8`) -/

/-- Mizar `T_0TOPSP:def 3`: Indiscernibility equivalence relation on a topological space `T`. -/
noncomputable def Indiscernibility (T : PRE_TOPC.TopStruct.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product T.carrier T.carrier) (fun z =>
    ∃ p q, z = TARSKI.pair p q ∧ p ∈ T.carrier ∧ q ∈ T.carrier ∧
      ∀ A, A ⊆ T.carrier → PRE_TOPC.isOpen T A → (p ∈ A ↔ q ∈ A))

/-- Specification of `T_0TOPSP:def 3`. -/
theorem def3 {T : PRE_TOPC.TopStruct.{u}} {p q : TarskiSet.{u}}
    (hp : p ∈ T.carrier) (hq : q ∈ T.carrier) :
    TARSKI.pair p q ∈ Indiscernibility T ↔
      ∀ A, A ⊆ T.carrier → PRE_TOPC.isOpen T A → (p ∈ A ↔ q ∈ A) := by
  rw [Indiscernibility, AXIOMS.sep_iff]
  constructor
  · rintro ⟨_, p', q', heq, _, _, h⟩
    rcases XTUPLE_0.th1 heq with ⟨rfl, rfl⟩
    exact h
  · intro h
    exact ⟨ZFMISC_1.th87.mpr ⟨hp, hq⟩, p, q, rfl, hp, hq, h⟩

/-- `Indiscernibility T` is an equivalence relation on `T.carrier`. -/
theorem Indiscernibility_isEquivalenceRelation (T : PRE_TOPC.TopStruct.{u}) :
    EQREL_1.isEquivalenceRelation T.carrier (Indiscernibility T) := by
  have hrel : RELSET_1.isRelationOf (Indiscernibility T) T.carrier T.carrier :=
    fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1
  have hdom : RELAT_1.dom (Indiscernibility T) = T.carrier := by
    apply TARSKI.extensionality; intro x
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨y, hxy⟩; exact (ZFMISC_1.th87.mp (hrel _ hxy)).1
    · intro hx; exact ⟨x, (def3 hx hx).mpr (fun _ _ _ => Iff.rfl)⟩
  refine ⟨hrel, hdom, ?_, ?_⟩
  · -- symmetric
    intro x y _ _ hxy
    have hx := (ZFMISC_1.th87.mp (hrel _ hxy)).1
    have hy := (ZFMISC_1.th87.mp (hrel _ hxy)).2
    exact (def3 hy hx).mpr (fun A hA hAo => ((def3 hx hy).mp hxy A hA hAo).symm)
  · -- transitive
    intro x y z _ _ _ hxy hyz
    have hx := (ZFMISC_1.th87.mp (hrel _ hxy)).1
    have hy := (ZFMISC_1.th87.mp (hrel _ hxy)).2
    have hz := (ZFMISC_1.th87.mp (hrel _ hyz)).2
    exact (def3 hx hz).mpr (fun A hA hAo =>
      ((def3 hx hy).mp hxy A hA hAo).trans ((def3 hy hz).mp hyz A hA hAo))

/-- Mizar `T_0TOPSP:def 4`: Partition `Indiscernible T = Class Indiscernibility T`. -/
noncomputable def Indiscernible (T : PRE_TOPC.TopStruct.{u}) : TarskiSet.{u} :=
  EQREL_1.Classes T.carrier (Indiscernibility T)

theorem Indiscernible_isPartition (T : PRE_TOPC.TopStruct.{u}) :
    EQREL_1.isPartition T.carrier (Indiscernible T) :=
  EQREL_1.th33 (Indiscernibility_isEquivalenceRelation T)

theorem Indiscernible_nonempty {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    Indiscernible T ≠ (∅ : TarskiSet.{u}) :=
  EQREL_1.partition_nonempty hTne (Indiscernible_isPartition T)

/-- Mizar `T_0TOPSP:def 5`: `T_0-reflex(T) = space Indiscernible(T)`. -/
noncomputable def T0Reflex (T : PRE_TOPC.TopStruct.{u}) : PRE_TOPC.TopStruct.{u} :=
  BORSUK_1.space T (Indiscernible T)

theorem T0Reflex_isTopSpace {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    PRE_TOPC.isTopSpace (T0Reflex T) :=
  BORSUK_1.space_isTopSpace hT (Indiscernible_isPartition T)

theorem T0Reflex_nonempty {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    (T0Reflex T).carrier ≠ (∅ : TarskiSet.{u}) :=
  BORSUK_1.space_nonempty hTne (Indiscernible_isPartition T)

/-- Mizar `T_0TOPSP:def 6`: `T_0-canonical_map(T) = Proj Indiscernible(T)`. -/
noncomputable def T0CanonicalMap (T : PRE_TOPC.TopStruct.{u}) : TarskiSet.{u} :=
  BORSUK_1.Proj T (Indiscernible T)

theorem T0CanonicalMap_isFunctionOf {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (T0CanonicalMap T) T.carrier (T0Reflex T).carrier :=
  EQREL_1.proj_isFunctionOf (Indiscernible_isPartition T) (Indiscernible_nonempty hTne)

theorem T0CanonicalMap_isContinuous {T : PRE_TOPC.TopStruct.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T) :
    PRE_TOPC.isContinuous T (T0Reflex T) (T0CanonicalMap T) :=
  BORSUK_1.Proj_isContinuous hT (Indiscernible_isPartition T) (Indiscernible_nonempty hTne)

/-- Mizar `T_0TOPSP:2`: `V ⊆ T_0-reflex(T)` is open iff `union V ∈ topology T`. -/
theorem th2 {T : PRE_TOPC.TopStruct.{u}} {V : TarskiSet.{u}}
    (hV : V ⊆ (T0Reflex T).carrier) :
    PRE_TOPC.isOpen (T0Reflex T) V ↔ TARSKI.union V ∈ T.topology :=
  (BORSUK_1.th27 hV).symm

/-- Mizar `T_0TOPSP:3`: `C` is a point of `T_0-reflex(T)` iff `C = Class(Indiscernibility(T), p)`
    for some `p ∈ T`. -/
theorem th3 {T : PRE_TOPC.TopStruct.{u}} {C : TarskiSet.{u}} :
    C ∈ (T0Reflex T).carrier ↔ ∃ p, p ∈ T.carrier ∧ C = EQREL_1.Class (Indiscernibility T) p :=
  EQREL_1.def3 (Indiscernibility_isEquivalenceRelation T)

/-- Mizar `T_0TOPSP:4`: `(T_0-canonical_map T).p = Class(Indiscernibility T, p)`. -/
theorem th4 {T : PRE_TOPC.TopStruct.{u}} {p : TarskiSet.{u}} (hp : p ∈ T.carrier) :
    FUNCT_1.apply (T0CanonicalMap T) p = EQREL_1.Class (Indiscernibility T) p := by
  have hTne : T.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 => (XBOOLE_0.empty_iff p).mp (h0 ▸ hp)
  have hpart := Indiscernible_isPartition T
  have hEq := Indiscernibility_isEquivalenceRelation T
  have hpMem : p ∈ FUNCT_1.apply (T0CanonicalMap T) p := BORSUK_1.th28 hpart hp
  have hvalD : FUNCT_1.apply (T0CanonicalMap T) p ∈ Indiscernible T :=
    fn_apply_mem (T0CanonicalMap_isFunctionOf hTne) (Indiscernible_nonempty hTne) hp
  have hClsD : EQREL_1.Class (Indiscernibility T) p ∈ Indiscernible T :=
    (EQREL_1.def3 hEq).mpr ⟨p, hp, rfl⟩
  have hpCls : p ∈ EQREL_1.Class (Indiscernibility T) p := EQREL_1.th20 (EQREL_1.isEquivalenceRelation_isTolerance hEq) hp
  rcases (hpart.2.2 _ hvalD).2 _ hClsD with heq | hdisj
  · exact heq
  · exact False.elim ((XBOOLE_0.empty_iff p).mp (hdisj ▸ (XBOOLE_0.def4 _ _ p).mpr ⟨hpMem, hpCls⟩))

/-- Mizar `T_0TOPSP:5`: `(T_0-canonical_map T).q = (T_0-canonical_map T).p ↔ [q, p] ∈ Indiscernibility(T)`. -/
theorem th5 {T : PRE_TOPC.TopStruct.{u}} {p q : TarskiSet.{u}}
    (hp : p ∈ T.carrier) (hq : q ∈ T.carrier) :
    FUNCT_1.apply (T0CanonicalMap T) q = FUNCT_1.apply (T0CanonicalMap T) p ↔
      TARSKI.pair q p ∈ Indiscernibility T := by
  rw [th4 hq, th4 hp]
  have hEq := Indiscernibility_isEquivalenceRelation T
  constructor
  · intro heq
    have hqIn : q ∈ EQREL_1.Class (Indiscernibility T) p := heq ▸ EQREL_1.th20 (EQREL_1.isEquivalenceRelation_isTolerance hEq) hq
    exact (EQREL_1.th19 hEq.1 hEq.2.1 hEq.2.2.1).mp hqIn
  · intro hqp
    exact (EQREL_1.th35 hEq hq).mp hqp

/-- Mizar `T_0TOPSP:6`: Open sets of `T` are saturated under `T_0-canonical_map(T)`. -/
theorem th6 {T : PRE_TOPC.TopStruct.{u}} {A p q : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hAo : PRE_TOPC.isOpen T A)
    (hp : p ∈ T.carrier) (hq : q ∈ T.carrier)
    (hpA : p ∈ A) (heq : FUNCT_1.apply (T0CanonicalMap T) p = FUNCT_1.apply (T0CanonicalMap T) q) :
    q ∈ A := by
  have hpq : TARSKI.pair p q ∈ Indiscernibility T := (th5 hq hp).mp heq
  exact ((def3 hp hq).mp hpq A hA hAo).mp hpA

/-- Mizar `T_0TOPSP:7`: Any equivalence class meeting an open set `A` is contained in `A`. -/
theorem th7 {T : PRE_TOPC.TopStruct.{u}} {A C : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hAo : PRE_TOPC.isOpen T A)
    (hC : C ∈ Indiscernible T) (hmeet : ¬ XBOOLE_0.misses C A) :
    C ⊆ A := by
  have hex : ∃ p, p ∈ C ∧ p ∈ A := by
    apply Classical.byContradiction; intro hno
    apply hmeet
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4]
    exact ⟨fun ⟨hxC, hxA⟩ => False.elim (hno ⟨x, hxC, hxA⟩), fun h0 => absurd h0 (XBOOLE_0.empty_iff x).mp⟩
  rcases hex with ⟨p, hpC, hpA⟩
  rcases (EQREL_1.def3 (Indiscernibility_isEquivalenceRelation T)).mp hC with ⟨r, hr, rfl⟩
  have hEq := Indiscernibility_isEquivalenceRelation T
  have hpT : p ∈ T.carrier := hA p hpA
  have hpr : TARSKI.pair p r ∈ Indiscernibility T := (EQREL_1.th19 hEq.1 hEq.2.1 hEq.2.2.1).mp hpC
  intro q hqC
  have hqr : TARSKI.pair q r ∈ Indiscernibility T := (EQREL_1.th19 hEq.1 hEq.2.1 hEq.2.2.1).mp hqC
  have hqT : q ∈ T.carrier := (ZFMISC_1.th87.mp (hEq.1 _ hqr)).1
  have hpq : TARSKI.pair p q ∈ Indiscernibility T :=
    (def3 hpT hqT).mpr (fun B hB hBo => ((def3 hpT hr).mp hpr B hB hBo).trans ((def3 hqT hr).mp hqr B hB hBo).symm)
  exact ((def3 hpT hqT).mp hpq A hA hAo).mp hpA

/-- Mizar `T_0TOPSP:8`: `T_0-canonical_map(T)` is an open map. -/
theorem th8 {T : PRE_TOPC.TopStruct.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    isOpenMap T (T0Reflex T) (T0CanonicalMap T) := by
  intro A hA hAo
  have hfn := T0CanonicalMap_isFunctionOf hTne
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hdom := fn_dom hfn (Indiscernible_nonempty hTne)
  have himSub : RELAT_1.image (T0CanonicalMap T) A ⊆ (T0Reflex T).carrier := by
    intro C hC
    rcases (image_iff hfun).mp hC with ⟨p, hpdom, _, rfl⟩
    exact fn_apply_mem hfn (Indiscernible_nonempty hTne) (hdom ▸ hpdom)
  rw [th2 himSub]
  have hunion : TARSKI.union (RELAT_1.image (T0CanonicalMap T) A) = A := by
    apply TARSKI.extensionality; intro x
    rw [TARSKI.def4]
    constructor
    · rintro ⟨C, hxC, hCim⟩
      rcases (image_iff hfun).mp hCim with ⟨p, hpdom, hpA, rfl⟩
      have hpT : p ∈ T.carrier := hdom ▸ hpdom
      have hCD : FUNCT_1.apply (T0CanonicalMap T) p ∈ Indiscernible T :=
        fn_apply_mem hfn (Indiscernible_nonempty hTne) hpT
      have hmeet : ¬ XBOOLE_0.misses (FUNCT_1.apply (T0CanonicalMap T) p) A := by
        intro hmiss
        have hmem : p ∈ FUNCT_1.apply (T0CanonicalMap T) p ∩ A :=
          (XBOOLE_0.def4 _ _ p).mpr ⟨BORSUK_1.th28 (Indiscernible_isPartition T) hpT, hpA⟩
        exact (XBOOLE_0.empty_iff p).mp (hmiss ▸ hmem)
      exact th7 hA hAo hCD hmeet x hxC
    · intro hxA
      have hxT : x ∈ T.carrier := hA x hxA
      exact ⟨FUNCT_1.apply (T0CanonicalMap T) x,
        BORSUK_1.th28 (Indiscernible_isPartition T) hxT,
        (image_iff hfun).mpr ⟨x, hdom.symm ▸ hxT, hxA, rfl⟩⟩
  rw [hunion]
  exact hAo

/-! ## `T_0`-spaces and `T_0`-reflex (`Def7`, `T_0TOPSP:9`–`13`) -/

/-- Mizar `T_0TOPSP:def 7`: Redefinition compatibility of `PRE_TOPC.isT0`. -/
theorem def7 (T : PRE_TOPC.TopStruct.{u}) :
    PRE_TOPC.isT0 T ↔
      (T.carrier = (∅ : TarskiSet.{u}) ∨
        ∀ x y, x ∈ T.carrier → y ∈ T.carrier → x ≠ y →
          ∃ V, V ⊆ T.carrier ∧ PRE_TOPC.isOpen T V ∧
            ((x ∈ V ∧ y ∉ V) ∨ (y ∈ V ∧ x ∉ V))) := by
  constructor
  · intro hT0
    by_cases hE : T.carrier = (∅ : TarskiSet.{u})
    · exact Or.inl hE
    · right
      intro x y hx hy hne
      apply Classical.byContradiction
      intro hno
      apply hne
      apply hT0 x y (SUBSET_1.isElement_of hx) (SUBSET_1.isElement_of hy)
      intro G hG hGo
      constructor
      · intro hxG
        apply Classical.byContradiction
        intro hyG
        exact hno ⟨G, hG, hGo, Or.inl ⟨hxG, hyG⟩⟩
      · intro hyG
        apply Classical.byContradiction
        intro hxG
        exact hno ⟨G, hG, hGo, Or.inr ⟨hyG, hxG⟩⟩
  · rintro (hE | hsep)
    · intro x y hx hy _
      have hxe : x = ∅ := XBOOLE_0.empty_eq (((SUBSET_1.def1 x T.carrier).mp hx).elim (fun h => h.2) (fun h => absurd (hE ▸ (fun ⟨z, hz⟩ => (XBOOLE_0.empty_iff z).mp hz)) h.1))
      have hye : y = ∅ := XBOOLE_0.empty_eq (((SUBSET_1.def1 y T.carrier).mp hy).elim (fun h => h.2) (fun h => absurd (hE ▸ (fun ⟨z, hz⟩ => (XBOOLE_0.empty_iff z).mp hz)) h.1))
      exact hxe.trans hye.symm
    · intro x y hx hy hall
      by_cases hE : T.carrier = (∅ : TarskiSet.{u})
      · have hxe : x = ∅ := XBOOLE_0.empty_eq (((SUBSET_1.def1 x T.carrier).mp hx).elim (fun h => h.2) (fun h => absurd (hE ▸ (fun ⟨z, hz⟩ => (XBOOLE_0.empty_iff z).mp hz)) h.1))
        have hye : y = ∅ := XBOOLE_0.empty_eq (((SUBSET_1.def1 y T.carrier).mp hy).elim (fun h => h.2) (fun h => absurd (hE ▸ (fun ⟨z, hz⟩ => (XBOOLE_0.empty_iff z).mp hz)) h.1))
        exact hxe.trans hye.symm
      · have hxT : x ∈ T.carrier := SUBSET_1.isElement_mem (fun h => hE (XBOOLE_0.empty_eq h)) hx
        have hyT : y ∈ T.carrier := SUBSET_1.isElement_mem (fun h => hE (XBOOLE_0.empty_eq h)) hy
        apply Classical.byContradiction
        intro hne
        rcases hsep x y hxT hyT hne with ⟨V, hV, hVo, ⟨hxV, hyV⟩ | ⟨hyV, hxV⟩⟩
        · exact hyV ((hall V hV hVo).mp hxV)
        · exact hxV ((hall V hV hVo).mpr hyV)

/-- Mizar `T_0TOPSP` mode `T_0-TopSpace`: a non-empty `T_0` topological space. -/
def isT0TopSpace (T : PRE_TOPC.TopStruct.{u}) : Prop :=
  T.carrier ≠ (∅ : TarskiSet.{u}) ∧ PRE_TOPC.isTopSpace T ∧ PRE_TOPC.isT0 T

/-- Registration: there exists a non-empty `T_0` topological space (e.g., 1-point space). -/
theorem exists_T0TopSpace : ∃ T : PRE_TOPC.TopStruct.{u}, isT0TopSpace T := by
  let X := TARSKI.singleton (∅ : TarskiSet.{u})
  let T : PRE_TOPC.TopStruct.{u} :=
    { carrier := X
      topology := ZFMISC_1.bool X
      topology_family := fun _ h => h }
  have hne : T.carrier ≠ (∅ : TarskiSet.{u}) := by
    have hmem : (∅ : TarskiSet.{u}) ∈ T.carrier := (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
    exact fun h0 => (XBOOLE_0.empty_iff ∅).mp (h0 ▸ hmem)
  have hTop : PRE_TOPC.isTopSpace T :=
    ⟨(ZFMISC_1.def1 X X).mpr (fun _ h => h),
     fun F hF _ => (ZFMISC_1.def1 X _).mpr (fun z hz => by
       rcases (TARSKI.def4 F z).mp hz with ⟨A, hzA, hAF⟩
       exact (ZFMISC_1.def1 X A).mp (hF A hAF) z hzA),
     fun a _ ha _ _ _ => (ZFMISC_1.def1 X _).mpr (fun z hz => ha z ((XBOOLE_0.def4 _ _ z).mp hz).1)⟩
  have hT0 : PRE_TOPC.isT0 T := (def7 T).mpr (Or.inr fun x y hx hy hne => by
    exfalso; exact hne (((TARSKI.def1 _ x).mp hx).trans ((TARSKI.def1 _ y).mp hy).symm))
  exact ⟨T, hne, hTop, hT0⟩

/-- Mizar `T_0TOPSP:9`: `T_0-reflex(T)` is a `T_0-TopSpace`. -/
theorem th9 {T : PRE_TOPC.TopStruct.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T) :
    isT0TopSpace (T0Reflex T) := by
  refine ⟨T0Reflex_nonempty hTne, T0Reflex_isTopSpace hT, (def7 (T0Reflex T)).mpr (Or.inr ?_)⟩
  intro x y hx hy hne
  rcases th3.mp hx with ⟨p, hp, rfl⟩
  rcases th3.mp hy with ⟨q, hq, rfl⟩
  have hnotInd : TARSKI.pair p q ∉ Indiscernibility T := by
    intro hpq
    exact hne ((EQREL_1.th35 (Indiscernibility_isEquivalenceRelation T) hp).mp hpq)
  have hnotAll : ¬ ∀ A, A ⊆ T.carrier → PRE_TOPC.isOpen T A → (p ∈ A ↔ q ∈ A) :=
    fun h => hnotInd ((def3 hp hq).mpr h)
  have hex : ∃ A, A ⊆ T.carrier ∧ PRE_TOPC.isOpen T A ∧ ((p ∈ A ∧ q ∉ A) ∨ (q ∈ A ∧ p ∉ A)) := by
    apply Classical.byContradiction
    intro hno
    apply hnotAll
    intro A hA hAo
    constructor
    · intro hpA; apply Classical.byContradiction; intro hqA; exact hno ⟨A, hA, hAo, Or.inl ⟨hpA, hqA⟩⟩
    · intro hqA; apply Classical.byContradiction; intro hpA; exact hno ⟨A, hA, hAo, Or.inr ⟨hqA, hpA⟩⟩
  rcases hex with ⟨A, hA, hAo, hsep⟩
  have hfn := T0CanonicalMap_isFunctionOf hTne
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hdom := fn_dom hfn (Indiscernible_nonempty hTne)
  let V := RELAT_1.image (T0CanonicalMap T) A
  have hVsub : V ⊆ (T0Reflex T).carrier := by
    intro C hC
    rcases (image_iff hfun).mp hC with ⟨r, hrdom, _, rfl⟩
    exact fn_apply_mem hfn (Indiscernible_nonempty hTne) (hdom ▸ hrdom)
  have hVo : PRE_TOPC.isOpen (T0Reflex T) V := th8 hTne A hA hAo
  refine ⟨V, hVsub, hVo, ?_⟩
  rcases hsep with ⟨hpA, hqA⟩ | ⟨hqA, hpA⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [← th4 hp]; exact (image_iff hfun).mpr ⟨p, hdom.symm ▸ hp, hpA, rfl⟩
    · intro hqV
      rcases (image_iff hfun).mp hqV with ⟨r, hrdom, hrA, hreq⟩
      rw [← th4 hq] at hreq
      exact hqA (th6 hA hAo (hdom ▸ hrdom) hq hrA hreq)
  · right
    refine ⟨?_, ?_⟩
    · rw [← th4 hq]; exact (image_iff hfun).mpr ⟨q, hdom.symm ▸ hq, hqA, rfl⟩
    · intro hpV
      rcases (image_iff hfun).mp hpV with ⟨r, hrdom, hrA, hreq⟩
      rw [← th4 hp] at hreq
      exact hpA (th6 hA hAo (hdom ▸ hrdom) hp hrA hreq)

/-- Mizar `T_0TOPSP:10`: If `T_0-reflex(S)` and `T_0-reflex(T)` are homeomorphic via `h`
    and `T_0-canonical_map(T)`, `h * T_0-canonical_map(S)` are fiberwise equipotent,
    then `T` and `S` are homeomorphic. -/
theorem th10 {T S : PRE_TOPC.TopStruct.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hT : PRE_TOPC.isTopSpace T) (hS : PRE_TOPC.isTopSpace S)
    (hEx : ∃ h, TOPS_2.isHomeomorphism (T0Reflex S) (T0Reflex T) h ∧
      CLASSES1.areFiberwiseEquipotent (T0CanonicalMap T) (RELAT_1.comp (T0CanonicalMap S) h)) :
    areHomeomorphic T S := by
  let F := T0CanonicalMap T
  let G := T0CanonicalMap S
  let TR := T0Reflex T
  let SR := T0Reflex S
  have hTRne : TR.carrier ≠ (∅ : TarskiSet.{u}) := T0Reflex_nonempty hTne
  have hSRne : SR.carrier ≠ (∅ : TarskiSet.{u}) := T0Reflex_nonempty hSne
  have hFfn : FUNCT_2.isFunctionOf F T.carrier TR.carrier := T0CanonicalMap_isFunctionOf hTne
  have hGfn : FUNCT_2.isFunctionOf G S.carrier SR.carrier := T0CanonicalMap_isFunctionOf hSne
  have hFfun : FUNCT_1.isFunction F := FUNCT_2.functionOf_isFunction hFfn
  have hGfun : FUNCT_1.isFunction G := FUNCT_2.functionOf_isFunction hGfn
  have hFdom : RELAT_1.dom F = T.carrier := fn_dom hFfn hTRne
  have hGdom : RELAT_1.dom G = S.carrier := fn_dom hGfn hSRne
  rcases hEx with ⟨h, hh, hfib⟩
  rcases hh with ⟨hhfn, hhdom, hhrng, hhinj, hhcont, hhinvcont⟩
  have hhfun : FUNCT_1.isFunction h := FUNCT_2.functionOf_isFunction hhfn
  let g := RELAT_1.comp G h
  have hgfun : FUNCT_1.isFunction g := FUNCT_1.comp_isFunction hGfun hhfun
  have hgdom : RELAT_1.dom g = S.carrier := by
    rw [← hGdom]; apply RELAT_1.th27
    intro y hy
    rcases (RELAT_1.rng_iff G y).mp hy with ⟨s, hsy⟩
    have hs := (FUNCT_1.th1 hGfun.2).mp hsy
    rw [hhdom, hs.2]; exact fn_apply_mem hGfn hSRne (hGdom ▸ hs.1)
  rcases (CLASSES1.th77 hFfun hgfun).mp hfib with ⟨f, hffun, hfdom, hfrng, hfinj, hFeq⟩
  have hfdomT : RELAT_1.dom f = T.carrier := hfdom.trans hFdom
  have hfrngS : RELAT_1.rng f = S.carrier := hfrng.trans hgdom
  have hffn : FUNCT_2.isFunctionOf f T.carrier S.carrier :=
    FUNCT_2.functionOf_of hffun hfdomT (hfrngS ▸ fun _ hx => hx)
  have hFcont : PRE_TOPC.isContinuous T TR F := T0CanonicalMap_isContinuous hTne hT
  have hGcont : PRE_TOPC.isContinuous S SR G := T0CanonicalMap_isContinuous hSne hS
  have hinv_fn : FUNCT_2.isFunctionOf (FUNCT_1.inv h) TR.carrier SR.carrier :=
    (TOPS_2.th56 ⟨hhfn, hhdom, hhrng, hhinj, hhcont, hhinvcont⟩).1
  have hinv_fun : FUNCT_1.isFunction (FUNCT_1.inv h) := FUNCT_2.functionOf_isFunction hinv_fn
  have hinv_inj : FUNCT_1.isOneToOne (FUNCT_1.inv h) := FUNCT_1.th40 hhfun hhinj
  have hinv_dom : RELAT_1.dom (FUNCT_1.inv h) = TR.carrier :=
    (FUNCT_1.th33 hhinj).1.symm.trans hhrng
  -- f is continuous
  have hfcont : PRE_TOPC.isContinuous T S f := by
    refine (TOPS_2.th43 hffn (fun h0 => absurd h0 hSne)).mpr ?_
    intro A hAS hAo
    have hsat : ∀ x1 x2, x1 ∈ S.carrier → x2 ∈ S.carrier → x1 ∈ A →
        FUNCT_1.apply g x1 = FUNCT_1.apply g x2 → x2 ∈ A := by
      intro x1 x2 hx1 hx2 hx1A hgeq
      rw [FUNCT_1.th13 hGfun.2 hhfun.2 (hGdom.symm ▸ hx1),
          FUNCT_1.th13 hGfun.2 hhfun.2 (hGdom.symm ▸ hx2)] at hgeq
      have hGeq : FUNCT_1.apply G x1 = FUNCT_1.apply G x2 :=
        hhinj _ _ (hhdom.symm ▸ fn_apply_mem hGfn hSRne hx1)
          (hhdom.symm ▸ fn_apply_mem hGfn hSRne hx2) hgeq
      exact th6 hAS hAo hx1 hx2 hx1A hGeq
    have hGAo : PRE_TOPC.isOpen SR (RELAT_1.image G A) := th8 hSne A hAS hAo
    have hGAsub : RELAT_1.image G A ⊆ SR.carrier := by
      intro y hy
      rcases (image_iff hGfun).mp hy with ⟨s, hs, _, rfl⟩
      exact fn_apply_mem hGfn hSRne (hGdom ▸ hs)
    have hB_eq : RELAT_1.image g A = RELAT_1.invimage (FUNCT_1.inv h) (RELAT_1.image G A) := by
      rw [RELAT_1.th126, ← FUNCT_1.th84 hhfun hhinj]
    have hBo : PRE_TOPC.isOpen TR (RELAT_1.image g A) := by
      rw [hB_eq]
      exact ((TOPS_2.th43 hinv_fn (fun h0 => absurd h0 hSRne)).mp hhinvcont) (RELAT_1.image G A) hGAsub hGAo
    have hBsub : RELAT_1.image g A ⊆ TR.carrier := by
      intro y hy
      rcases (image_iff hgfun).mp hy with ⟨s, hs, _, rfl⟩
      rw [FUNCT_1.th13 hGfun.2 hhfun.2 (hGdom.symm ▸ (hgdom ▸ hs))]
      exact fn_apply_mem hhfn hTRne (fn_apply_mem hGfn hSRne (hgdom ▸ hs))
    have hFBo : PRE_TOPC.isOpen T (RELAT_1.invimage F (RELAT_1.image g A)) :=
      ((TOPS_2.th43 hFfn (fun h0 => absurd h0 hTRne)).mp hFcont) (RELAT_1.image g A) hBsub hBo
    have hinvEq : RELAT_1.invimage F (RELAT_1.image g A) = RELAT_1.invimage f A := by
      rw [hFeq, RELAT_1.th146, th1 hTRne (FUNCT_2.functionOf_of hgfun hgdom (by
        intro y hy
        rcases (RELAT_1.rng_iff g y).mp hy with ⟨s, hsy⟩
        have hs := (FUNCT_1.th1 hgfun.2).mp hsy
        rw [hs.2, FUNCT_1.th13 hGfun.2 hhfun.2 (hGdom.symm ▸ (hgdom ▸ hs.1))]
        exact fn_apply_mem hhfn hTRne (fn_apply_mem hGfn hSRne (hgdom ▸ hs.1)))) hAS hsat]
    rw [← hinvEq]; exact hFBo
  -- inv f is continuous
  have hfinv_fn : FUNCT_2.isFunctionOf (FUNCT_1.inv f) S.carrier T.carrier :=
    FUNCT_2.functionOf_of (FUNCT_1.inv_isFunction hffun hfinj)
      ((FUNCT_1.th33 hfinj).1.symm.trans hfrngS) (by rw [← (FUNCT_1.th33 hfinj).2, hfdomT])
  have hfinv_fun : FUNCT_1.isFunction (FUNCT_1.inv f) := FUNCT_2.functionOf_isFunction hfinv_fn
  have hfinv_cont : PRE_TOPC.isContinuous S T (FUNCT_1.inv f) := by
    refine (TOPS_2.th43 hfinv_fn (fun h0 => absurd h0 hTne)).mpr ?_
    intro A hAT hAo
    let g2 := RELAT_1.comp F (FUNCT_1.inv h)
    have hg2fun : FUNCT_1.isFunction g2 := FUNCT_1.comp_isFunction hFfun hinv_fun
    have hg2dom : RELAT_1.dom g2 = T.carrier := by
      rw [← hFdom]; apply RELAT_1.th27
      intro y hy
      rcases (RELAT_1.rng_iff F y).mp hy with ⟨t, hty⟩
      have ht := (FUNCT_1.th1 hFfun.2).mp hty
      rw [hinv_dom, ht.2]; exact fn_apply_mem hFfn hTRne (hFdom ▸ ht.1)
    have hg2fn : FUNCT_2.isFunctionOf g2 T.carrier SR.carrier :=
      FUNCT_2.functionOf_of hg2fun hg2dom (by
        intro y hy
        rcases (RELAT_1.rng_iff g2 y).mp hy with ⟨t, hty⟩
        have ht := (FUNCT_1.th1 hg2fun.2).mp hty
        rw [ht.2, FUNCT_1.th13 hFfun.2 hinv_fun.2 (hFdom.symm ▸ (hg2dom ▸ ht.1))]
        exact fn_apply_mem hinv_fn hSRne (fn_apply_mem hFfn hTRne (hg2dom ▸ ht.1)))
    have hsat2 : ∀ x1 x2, x1 ∈ T.carrier → x2 ∈ T.carrier → x1 ∈ A →
        FUNCT_1.apply g2 x1 = FUNCT_1.apply g2 x2 → x2 ∈ A := by
      intro x1 x2 hx1 hx2 hx1A hgeq
      rw [FUNCT_1.th13 hFfun.2 hinv_fun.2 (hFdom.symm ▸ hx1),
          FUNCT_1.th13 hFfun.2 hinv_fun.2 (hFdom.symm ▸ hx2)] at hgeq
      have hFeq12 : FUNCT_1.apply F x1 = FUNCT_1.apply F x2 :=
        hinv_inj _ _ (hinv_dom.symm ▸ fn_apply_mem hFfn hTRne hx1)
          (hinv_dom.symm ▸ fn_apply_mem hFfn hTRne hx2) hgeq
      exact th6 hAT hAo hx1 hx2 hx1A hFeq12
    have hGeq : G = RELAT_1.comp (FUNCT_1.inv f) g2 := by
      have hcompfun := FUNCT_1.comp_isFunction hfinv_fun hg2fun
      have hcompdom : RELAT_1.dom (RELAT_1.comp (FUNCT_1.inv f) g2) = S.carrier := by
        rw [← (FUNCT_1.th33 hfinj).1.symm.trans hfrngS]
        apply RELAT_1.th27
        rw [← (FUNCT_1.th33 hfinj).2, hfdomT, hg2dom]
      apply FUNCT_1.th2 hGfun hcompfun (hGdom.trans hcompdom.symm)
      intro s hs
      have hsS : s ∈ S.carrier := hGdom ▸ hs
      have hsdom : s ∈ RELAT_1.dom (FUNCT_1.inv f) := ((FUNCT_1.th33 hfinj).1.symm.trans hfrngS).symm ▸ hsS
      let t := FUNCT_1.apply (FUNCT_1.inv f) s
      have htT : t ∈ T.carrier := fn_apply_mem hfinv_fn hTne hsS
      have hft : FUNCT_1.apply f t = s := (FUNCT_1.th35 hffun hfinj (hfrngS.symm ▸ hsS)).1
      rw [FUNCT_1.th13 hfinv_fun.2 hg2fun.2 hsdom,
          FUNCT_1.th13 hFfun.2 hinv_fun.2 (hFdom.symm ▸ htT),
          hFeq, FUNCT_1.th13 hffun.2 hgfun.2 (hfdomT.symm ▸ htT),
          hft, FUNCT_1.th13 hGfun.2 hhfun.2 hs]
      exact (FUNCT_1.th34 hhfun hhinj (hhdom.symm ▸ fn_apply_mem hGfn hSRne hsS)).1.symm
    have hFAo : PRE_TOPC.isOpen TR (RELAT_1.image F A) := th8 hTne A hAT hAo
    have hFAsub : RELAT_1.image F A ⊆ TR.carrier := by
      intro y hy
      rcases (image_iff hFfun).mp hy with ⟨t, ht, _, rfl⟩
      exact fn_apply_mem hFfn hTRne (hFdom ▸ ht)
    have hB2_eq : RELAT_1.image g2 A = RELAT_1.invimage h (RELAT_1.image F A) := by
      rw [RELAT_1.th126, ← FUNCT_1.th85 hhfun hhinj]
    have hB2o : PRE_TOPC.isOpen SR (RELAT_1.image g2 A) := by
      rw [hB2_eq]
      exact ((TOPS_2.th43 hhfn (fun h0 => absurd h0 hTRne)).mp hhcont) (RELAT_1.image F A) hFAsub hFAo
    have hB2sub : RELAT_1.image g2 A ⊆ SR.carrier := by
      intro y hy
      rcases (image_iff hg2fun).mp hy with ⟨t, ht, _, rfl⟩
      exact fn_apply_mem hg2fn hSRne (hg2dom ▸ ht)
    have hGB2o : PRE_TOPC.isOpen S (RELAT_1.invimage G (RELAT_1.image g2 A)) :=
      ((TOPS_2.th43 hGfn (fun h0 => absurd h0 hSRne)).mp hGcont) (RELAT_1.image g2 A) hB2sub hB2o
    have hinv2Eq : RELAT_1.invimage G (RELAT_1.image g2 A) = RELAT_1.invimage (FUNCT_1.inv f) A := by
      rw [hGeq, RELAT_1.th146, th1 hSRne hg2fn hAT hsat2]
    rw [← hinv2Eq]; exact hGB2o
  exact ⟨f, hffn, hfdomT, hfrngS, hfinj, hfcont, hfinv_cont⟩

/-- Mizar `T_0TOPSP:11`: A continuous map from `T` into a `T_0`-space `T0` identifies
    indiscernible points. -/
theorem th11 {T T0 : PRE_TOPC.TopStruct.{u}}
    (hT0 : isT0TopSpace T0)
    {f p q : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T.carrier T0.carrier)
    (hfc : PRE_TOPC.isContinuous T T0 f)
    (hp : p ∈ T.carrier) (hq : q ∈ T.carrier)
    (hpq : TARSKI.pair p q ∈ Indiscernibility T) :
    FUNCT_1.apply f p = FUNCT_1.apply f q := by
  have hfn := FUNCT_2.functionOf_isFunction hf
  have hdom := fn_dom hf hT0.1
  have hfp : FUNCT_1.apply f p ∈ T0.carrier := fn_apply_mem hf hT0.1 hp
  have hfq : FUNCT_1.apply f q ∈ T0.carrier := fn_apply_mem hf hT0.1 hq
  apply Classical.byContradiction
  intro hne
  rcases ((def7 T0).mp hT0.2.2).resolve_left hT0.1 _ _ hfp hfq hne with ⟨V, hVsub, hVo, hsep⟩
  have hpreO : PRE_TOPC.isOpen T (RELAT_1.invimage f V) :=
    ((TOPS_2.th43 hf (fun h0 => absurd h0 hT0.1)).mp hfc) V hVsub hVo
  have hpreSub : RELAT_1.invimage f V ⊆ T.carrier := fun x hx => hdom ▸ ((invimage_iff hfn).mp hx).1
  have hiff := (def3 hp hq).mp hpq (RELAT_1.invimage f V) hpreSub hpreO
  rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hpIn : p ∈ RELAT_1.invimage f V := (invimage_iff hfn).mpr ⟨hdom.symm ▸ hp, h1⟩
    exact h2 ((invimage_iff hfn).mp (hiff.mp hpIn)).2
  · have hqIn : q ∈ RELAT_1.invimage f V := (invimage_iff hfn).mpr ⟨hdom.symm ▸ hq, h1⟩
    exact h2 ((invimage_iff hfn).mp (hiff.mpr hqIn)).2

/-- Mizar `T_0TOPSP:12`: For continuous `f : T → T0` into a `T_0`-space,
    `f.:Class(Indiscernibility T, p) = {f.p}`. -/
theorem th12 {T T0 : PRE_TOPC.TopStruct.{u}}
    (hT0 : isT0TopSpace T0)
    {f p : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T.carrier T0.carrier)
    (hfc : PRE_TOPC.isContinuous T T0 f)
    (hp : p ∈ T.carrier) :
    RELAT_1.image f (EQREL_1.Class (Indiscernibility T) p) = TARSKI.singleton (FUNCT_1.apply f p) := by
  have hfn := FUNCT_2.functionOf_isFunction hf
  have hdom := fn_dom hf hT0.1
  have hEq := Indiscernibility_isEquivalenceRelation T
  apply TARSKI.extensionality; intro y
  rw [image_iff hfn, TARSKI.def1]
  constructor
  · rintro ⟨q, hqdom, hqCls, rfl⟩
    have hqT : q ∈ T.carrier := hdom ▸ hqdom
    have hqp : TARSKI.pair q p ∈ Indiscernibility T := (EQREL_1.th19 hEq.1 hEq.2.1 hEq.2.2.1).mp hqCls
    exact th11 hT0 hf hfc hqT hp hqp
  · rintro rfl
    exact ⟨p, hdom.symm ▸ hp, EQREL_1.th20 (EQREL_1.isEquivalenceRelation_isTolerance hEq) hp, rfl⟩

/-- Mizar `T_0TOPSP:13`: Universal property of the `T_0`-reflex: every continuous `f : T → T0`
    into a `T_0`-space factors through `T_0-canonical_map(T)` via a continuous `h : T_0-reflex(T) → T0`. -/
theorem th13 {T T0 : PRE_TOPC.TopStruct.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hT0 : isT0TopSpace T0)
    {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T.carrier T0.carrier)
    (hfc : PRE_TOPC.isContinuous T T0 f) :
    ∃ h, FUNCT_2.isFunctionOf h (T0Reflex T).carrier T0.carrier ∧
      PRE_TOPC.isContinuous (T0Reflex T) T0 h ∧
      f = RELAT_1.comp (T0CanonicalMap T) h := by
  have hfn := FUNCT_2.functionOf_isFunction hf
  have hdom := fn_dom hf hT0.1
  have hFfn := T0CanonicalMap_isFunctionOf hTne
  have hFfun := FUNCT_2.functionOf_isFunction hFfn
  have hTRne := T0Reflex_nonempty hTne
  have hFdom := fn_dom hFfn hTRne
  letI := Classical.propDecidable
  let F : TarskiSet.{u} → TarskiSet.{u} := fun C =>
    if hC : ∃ p, p ∈ T.carrier ∧ C = EQREL_1.Class (Indiscernibility T) p then
      FUNCT_1.apply f (Classical.choose hC)
    else ∅
  have hFmem : ∀ C, C ∈ (T0Reflex T).carrier → F C ∈ T0.carrier := by
    intro C hC
    have hex : ∃ p, p ∈ T.carrier ∧ C = EQREL_1.Class (Indiscernibility T) p := th3.mp hC
    dsimp only [F]; rw [dite_eq_left hex]
    exact fn_apply_mem hf hT0.1 (Classical.choose_spec hex).1
  rcases FUNCT_2.sch_Lambda1 (T0Reflex T).carrier T0.carrier F hFmem with ⟨h, hhfn, hhapp⟩
  have hhfun := FUNCT_2.functionOf_isFunction hhfn
  have hhdom := fn_dom hhfn hT0.1
  have hhval : ∀ p, p ∈ T.carrier →
      FUNCT_1.apply h (FUNCT_1.apply (T0CanonicalMap T) p) = FUNCT_1.apply f p := by
    intro p hp
    have hCp : FUNCT_1.apply (T0CanonicalMap T) p ∈ (T0Reflex T).carrier :=
      fn_apply_mem hFfn hTRne hp
    rw [hhapp _ hCp]
    have hex : ∃ r, r ∈ T.carrier ∧ FUNCT_1.apply (T0CanonicalMap T) p = EQREL_1.Class (Indiscernibility T) r :=
      ⟨p, hp, th4 hp⟩
    dsimp only [F]; rw [dite_eq_left hex]
    have hr := Classical.choose_spec hex
    have hEq := Indiscernibility_isEquivalenceRelation T
    have hpr : TARSKI.pair (Classical.choose hex) p ∈ Indiscernibility T := by
      have h1 : EQREL_1.Class (Indiscernibility T) (Classical.choose hex) = EQREL_1.Class (Indiscernibility T) p :=
        hr.2.symm.trans (th4 hp)
      exact (EQREL_1.th35 hEq hr.1).mpr h1
    exact th11 hT0 hf hfc hr.1 hp hpr
  have hfac : f = RELAT_1.comp (T0CanonicalMap T) h := by
    have hcfun := FUNCT_1.comp_isFunction hFfun hhfun
    have hcdom : RELAT_1.dom (RELAT_1.comp (T0CanonicalMap T) h) = T.carrier := by
      rw [← hFdom]; apply RELAT_1.th27
      intro C hC
      rcases (RELAT_1.rng_iff (T0CanonicalMap T) C).mp hC with ⟨p, hpC⟩
      have hp := (FUNCT_1.th1 hFfun.2).mp hpC
      rw [hhdom, hp.2]; exact fn_apply_mem hFfn hTRne (hFdom ▸ hp.1)
    apply FUNCT_1.th2 hfn hcfun (hdom.trans hcdom.symm)
    intro p hp
    have hpT : p ∈ T.carrier := hdom ▸ hp
    rw [FUNCT_1.th13 hFfun.2 hhfun.2 (hFdom.symm ▸ hpT)]
    exact (hhval p hpT).symm
  have hhcont : PRE_TOPC.isContinuous (T0Reflex T) T0 h := by
    refine (TOPS_2.th43 hhfn (fun h0 => absurd h0 hT0.1)).mpr ?_
    intro V hVsub hVo
    have hpreSub : RELAT_1.invimage h V ⊆ (T0Reflex T).carrier :=
      fun C hC => hhdom ▸ ((invimage_iff hhfun).mp hC).1
    rw [th2 hpreSub]
    have hpreF : PRE_TOPC.isOpen T (RELAT_1.invimage f V) :=
      ((TOPS_2.th43 hf (fun h0 => absurd h0 hT0.1)).mp hfc) V hVsub hVo
    have hunion : TARSKI.union (RELAT_1.invimage h V) = RELAT_1.invimage f V := by
      apply TARSKI.extensionality; intro p
      rw [TARSKI.def4, invimage_iff hfn]
      constructor
      · rintro ⟨C, hpC, hCh⟩
        have hCdom : C ∈ (T0Reflex T).carrier := hhdom ▸ ((invimage_iff hhfun).mp hCh).1
        have hChV : FUNCT_1.apply h C ∈ V := ((invimage_iff hhfun).mp hCh).2
        rcases th3.mp hCdom with ⟨r, hr, rfl⟩
        have hEq := Indiscernibility_isEquivalenceRelation T
        have hpr : TARSKI.pair p r ∈ Indiscernibility T := (EQREL_1.th19 hEq.1 hEq.2.1 hEq.2.2.1).mp hpC
        have hpT : p ∈ T.carrier := (ZFMISC_1.th87.mp (hEq.1 _ hpr)).1
        have hFp : FUNCT_1.apply (T0CanonicalMap T) p = EQREL_1.Class (Indiscernibility T) r := by
          rw [th4 hpT]; exact (EQREL_1.th35 hEq hpT).mp hpr
        refine ⟨hdom.symm ▸ hpT, ?_⟩
        rw [← hhval p hpT, hFp]; exact hChV
      · rintro ⟨hpdom, hfpV⟩
        have hpT : p ∈ T.carrier := hdom ▸ hpdom
        refine ⟨FUNCT_1.apply (T0CanonicalMap T) p,
          BORSUK_1.th28 (Indiscernible_isPartition T) hpT,
          (invimage_iff hhfun).mpr ⟨hhdom.symm ▸ fn_apply_mem hFfn hTRne hpT, ?_⟩⟩
        rw [hhval p hpT]; exact hfpV
    rw [hunion]; exact hpreF
  exact ⟨h, hhfn, hhcont, hfac⟩

end T_0TOPSP

