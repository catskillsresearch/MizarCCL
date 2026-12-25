module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.NUMBERS
public import MizarCCL.XREAL_0
public import MizarCCL.SEQ_1
public import MizarCCL.STRUCT_0

@[expose] public section

namespace NORMSP_0

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  XREAL_0.natural_isReal ORDINAL1.empty_isNatural

private theorem zero_in_REAL : (∅ : TarskiSet.{u}) ∈ (NUMBERS.REAL : TarskiSet.{u}) :=
  zero_isReal

private theorem real_nonempty : (NUMBERS.REAL : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff _).mp (h ▸ zero_in_REAL)

private theorem num1_nonempty : (CARD_1.num1 : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have hm : (∅ : TarskiSet.{u}) ∈ (CARD_1.num1 : TarskiSet.{u}) := ORDINAL1.th6 ∅
  rw [h] at hm
  exact (XBOOLE_0.empty_iff _).mp hm

private theorem dom_sub_of_rel {R X Y : TarskiSet.{u}}
    (hR : RELSET_1.isRelationOf R X Y) : RELAT_1.dom R ⊆ X := by
  intro a ha
  rcases (RELAT_1.dom_iff R a).mp ha with ⟨b, hab⟩
  rcases (ZFMISC_1.def2 X Y _).mp (hR _ hab) with ⟨a', b', ha', _, hpair⟩
  have heq := XTUPLE_0.th1 hpair
  exact heq.1 ▸ ha'

private theorem rng_sub_of_rel {R X Y : TarskiSet.{u}}
    (hR : RELSET_1.isRelationOf R X Y) : RELAT_1.rng R ⊆ Y := by
  intro b hb
  rcases (RELAT_1.rng_iff R b).mp hb with ⟨a, hab⟩
  rcases (ZFMISC_1.def2 X Y _).mp (hR _ hab) with ⟨a', b', _, hb', hpair⟩
  have heq := XTUPLE_0.th1 hpair
  exact heq.2 ▸ hb'

-- ============================================================================
-- Section 1: N-Str, Norm of Elements and Functions (Def1 - Def4)
-- ============================================================================

/-- Mizar `NORMSP_0` structure `N-Str (# carrier, normF #)`. -/
structure NStr.{u} extends STRUCT_0.OneSorted.{u} where
  normF : TarskiSet.{u}
  normF_func : FUNCT_2.isFunctionOf normF carrier NUMBERS.REAL

/-- Registration: there exists a non-empty `N-Str`. -/
theorem exists_nonempty_NStr : ∃ X : NStr.{u}, X.carrier ≠ (∅ : TarskiSet.{u}) :=
  ⟨{ carrier := CARD_1.num1
     normF := FUNCOP_1.mapsTo (CARD_1.num1 : TarskiSet.{u}) (∅ : TarskiSet.{u})
     normF_func := FUNCOP_1.th46 zero_in_REAL },
   num1_nonempty⟩

/-- Mizar `NORMSP_0:def 1`: norm `||.x.||` of an element `x` in `X : N-Str`. -/
noncomputable def norm (X : NStr.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply X.normF x

/-- `||.x.||` is a real number whenever `x ∈ X.carrier`. -/
theorem norm_isReal {X : NStr.{u}} {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    XREAL_0.isReal (norm X x) := by
  have hdom : RELAT_1.dom X.normF = X.carrier := X.normF_func.2.1 real_nonempty
  have hxd : x ∈ RELAT_1.dom X.normF := hdom.symm ▸ hx
  have hrng : norm X x ∈ RELAT_1.rng X.normF := FUNCT_1.th3 X.normF_func.1.1.2 hxd
  exact rng_sub_of_rel X.normF_func.1.2 _ hrng

theorem norm_in_REAL {X : NStr.{u}} {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    norm X x ∈ (NUMBERS.REAL : TarskiSet.{u}) :=
  norm_isReal hx

/-- Existence and uniqueness of `||.f.||` (Mizar `NORMSP_0:def 2`). -/
theorem normFun_ex (X : NStr.{u}) (f : TarskiSet.{u}) :
    ∃ g : TarskiSet.{u}, FUNCT_1.isFunction g ∧
      RELAT_1.dom g = RELAT_1.dom f ∧
      ∀ e, e ∈ RELAT_1.dom g → FUNCT_1.apply g e = norm X (FUNCT_1.apply f e) := by
  rcases FUNCT_1.sch_Lambda (RELAT_1.dom f) (fun e => norm X (FUNCT_1.apply f e)) with ⟨g, hg, hdom, happ⟩
  exact ⟨g, hg, hdom, fun e he => happ e (hdom ▸ he)⟩

/-- Mizar `NORMSP_0:def 2`: pointwise norm `||.f.||` of a function `f`. -/
noncomputable def normFun (X : NStr.{u}) (f : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (normFun_ex X f)

theorem normFun_isFunction (X : NStr.{u}) (f : TarskiSet.{u}) :
    FUNCT_1.isFunction (normFun X f) :=
  (Classical.choose_spec (normFun_ex X f)).1

theorem normFun_dom (X : NStr.{u}) (f : TarskiSet.{u}) :
    RELAT_1.dom (normFun X f) = RELAT_1.dom f :=
  (Classical.choose_spec (normFun_ex X f)).2.1

theorem normFun_apply (X : NStr.{u}) (f : TarskiSet.{u}) {e : TarskiSet.{u}}
    (he : e ∈ RELAT_1.dom f) :
    FUNCT_1.apply (normFun X f) e = norm X (FUNCT_1.apply f e) :=
  (Classical.choose_spec (normFun_ex X f)).2.2 e ((normFun_dom X f).symm ▸ he)

theorem normFun_unique {X : NStr.{u}} {f g : TarskiSet.{u}}
    (hg : FUNCT_1.isFunction g)
    (hdom : RELAT_1.dom g = RELAT_1.dom f)
    (happ : ∀ e, e ∈ RELAT_1.dom g → FUNCT_1.apply g e = norm X (FUNCT_1.apply f e)) :
    g = normFun X f :=
  FUNCT_1.th2 hg (normFun_isFunction X f) (hdom.trans (normFun_dom X f).symm)
    (fun e he => (happ e he).trans (normFun_apply X f (hdom ▸ he)).symm)

/-- Mizar `NORMSP_0` registration: `||.f.||` is `REAL`-valued when `rng f ⊆ X.carrier`. -/
theorem normFun_realValued {X : NStr.{u}} {f : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hrng : RELAT_1.rng f ⊆ X.carrier) :
    RELAT_1.rng (normFun X f) ⊆ NUMBERS.REAL := by
  intro u hu
  rcases (FUNCT_1.def3 (normFun_isFunction X f).2).mp hu with ⟨e, he, rfl⟩
  have hef : e ∈ RELAT_1.dom f := normFun_dom X f ▸ he
  rw [normFun_apply X f hef]
  exact norm_in_REAL (hrng _ (FUNCT_1.th3 hf.2 hef))

/-- Mizar `NORMSP_0:def 3` (redefinition): `||.f.||` is a `PartFunc of C, REAL`. -/
theorem normFun_isPartFunc {X : NStr.{u}} {C f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f C X.carrier) :
    PARTFUN1.isPartFunc (normFun X f) C NUMBERS.REAL := by
  refine ⟨normFun_isFunction X f, ?_⟩
  have hdom : RELAT_1.dom (normFun X f) ⊆ C := by
    rw [normFun_dom X f]
    exact dom_sub_of_rel hf.2
  have hrng : RELAT_1.rng (normFun X f) ⊆ NUMBERS.REAL :=
    normFun_realValued hf.1 (rng_sub_of_rel hf.2)
  exact RELSET_1.th4 (normFun_isFunction X f).1 hdom hrng

/-- Compatibility of `NORMSP_0:def 3`: characterization of `||.f.||` as a `PartFunc of C, REAL`. -/
theorem normFun_partFunc_iff {X : NStr.{u}} {C f F : TarskiSet.{u}}
    (hF : PARTFUN1.isPartFunc F C NUMBERS.REAL) :
    F = normFun X f ↔
      RELAT_1.dom F = RELAT_1.dom f ∧
      ∀ c, c ∈ C → c ∈ RELAT_1.dom F → FUNCT_1.apply F c = norm X (FUNCT_1.apply f c) := by
  constructor
  · rintro rfl
    exact ⟨normFun_dom X f, fun c _ hc => normFun_apply X f (normFun_dom X f ▸ hc)⟩
  · rintro ⟨hdom, happ⟩
    refine normFun_unique hF.1 hdom (fun e he => ?_)
    have heC : e ∈ C := dom_sub_of_rel hF.2 e he
    exact happ e heC he

/-- Mizar `NORMSP_0:def 4` (redefinition): for a sequence `s` in `X`, `||.s.||` is a `Real_Sequence`. -/
theorem normFun_isRealSequence {X : NStr.{u}} {s : TarskiSet.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hs : FUNCT_2.isFunctionOf s NUMBERS.NAT X.carrier) :
    SEQ_1.isRealSequence (normFun X s) := by
  have hsdom : RELAT_1.dom s = NUMBERS.NAT := hs.2.1 hX
  have hdom : RELAT_1.dom (normFun X s) = NUMBERS.NAT := (normFun_dom X s).trans hsdom
  exact ⟨normFun_isPartFunc hs.1, fun _ => hdom, fun h => absurd h real_nonempty⟩

/-- Compatibility of `NORMSP_0:def 4`: characterization of `||.s.||` as a `Real_Sequence`. -/
theorem normFun_realSequence_iff {X : NStr.{u}} {s S : TarskiSet.{u}}
    (hX : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hs : FUNCT_2.isFunctionOf s NUMBERS.NAT X.carrier)
    (hS : SEQ_1.isRealSequence S) :
    S = normFun X s ↔ ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply S n = norm X (FUNCT_1.apply s n) := by
  have hsdom : RELAT_1.dom s = NUMBERS.NAT := hs.2.1 hX
  have hSdom : RELAT_1.dom S = NUMBERS.NAT := hS.2.1 real_nonempty
  constructor
  · rintro rfl n hn
    exact normFun_apply X s (hsdom.symm ▸ hn)
  · intro happ
    exact normFun_unique hS.1.1 (hSdom.trans hsdom.symm) (fun e he => happ e (hSdom ▸ he))

-- ============================================================================
-- Section 2: N-ZeroStr, Discerning and Reflexive (Def5 - Def6)
-- ============================================================================

/-- Mizar `NORMSP_0` structure `N-ZeroStr (# carrier, ZeroF, normF #)`. -/
structure NZeroStr.{u} extends NStr.{u}, STRUCT_0.ZeroStr.{u}

/-- Registration: there exists a non-empty `N-ZeroStr`. -/
theorem exists_nonempty_NZeroStr : ∃ X : NZeroStr.{u}, X.carrier ≠ (∅ : TarskiSet.{u}) := by
  rcases exists_nonempty_NStr with ⟨S, hSne⟩
  rcases XBOOLE_0.th7 hSne with ⟨z, hz⟩
  exact ⟨{ toNStr := S, ZeroF := z, zeroF_elem := SUBSET_1.isElement_of hz }, hSne⟩

/-- Mizar `NORMSP_0:def 5`: `X is discerning` (`||.x.|| = 0 → x = 0.X`). -/
def isDiscerning (X : NZeroStr.{u}) : Prop :=
  ∀ x, x ∈ X.carrier → norm X.toNStr x = (∅ : TarskiSet.{u}) → x = STRUCT_0.zero X.toZeroStr

/-- Mizar `NORMSP_0:def 6`: `X is reflexive` (`||.0.X.|| = 0`). -/
def isReflexive (X : NZeroStr.{u}) : Prop :=
  norm X.toNStr (STRUCT_0.zero X.toZeroStr) = (∅ : TarskiSet.{u})

/-- Registration: there exists a reflexive discerning non-empty `N-ZeroStr`. -/
theorem exists_reflexive_discerning_NZeroStr :
    ∃ X : NZeroStr.{u}, X.carrier ≠ (∅ : TarskiSet.{u}) ∧ isReflexive X ∧ isDiscerning X := by
  have h01 : (∅ : TarskiSet.{u}) ∈ (CARD_1.num1 : TarskiSet.{u}) := ORDINAL1.th6 ∅
  let S : NZeroStr.{u} :=
    { carrier := CARD_1.num1
      normF := FUNCOP_1.mapsTo (CARD_1.num1 : TarskiSet.{u}) (∅ : TarskiSet.{u})
      normF_func := FUNCOP_1.th46 zero_in_REAL
      ZeroF := (∅ : TarskiSet.{u})
      zeroF_elem := SUBSET_1.isElement_of h01 }
  refine ⟨S, num1_nonempty, ?_, ?_⟩
  · exact FUNCOP_1.th7 h01
  · intro x hx _
    change x ∈ (CARD_1.num1 : TarskiSet.{u}) at hx
    rw [CARD_1.th49] at hx
    exact (TARSKI.def1 _ x).mp hx

/-- Registration: for reflexive `X`, `||.0.X.|| = 0`. -/
theorem norm_zero_eq_zero {X : NZeroStr.{u}} (hX : isReflexive X) :
    norm X.toNStr (STRUCT_0.zero X.toZeroStr) = (∅ : TarskiSet.{u}) :=
  hX

end NORMSP_0
