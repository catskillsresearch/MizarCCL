module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XXREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_4
public import MizarCCL.STRUCT_0
public import MizarCCL.METRIC_1
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_2
public import MizarCCL.COMPTS_1
public import MizarCCL.PCOMPS_1
public import MizarCCL.RCOMP_1
public import MizarCCL.BORSUK_1
public import MizarCCL.TOPMETR
public import MizarCCL.HEINE

/-!
# TOPMETR2 — Some Facts about Union of Two Functions and Continuity of Union of Functions

Translation of Mizar MML article `TOPMETR2` (by Yatsuka Nakamura and Agata Darmochwał, 1991).
Covers all 3 theorems:
- `th1` (`TOPMETR2:1`): injectivity of function override `f +* g`.
- `th2` (`TOPMETR2:2`): range of function override `rng f ∪ rng g = rng (f +* g)`.
- `th3` (`TOPMETR2:3`): gluing two homeomorphisms `I[01] → T|P` and `I[01] → T|Q`
  meeting at a single point `P ∩ Q = {p}` into a homeomorphism `I[01] → T|(P ∪ Q)`.
-/

@[expose] public section

universe u

namespace TOPMETR2

open PRE_TOPC

local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local prefix:75 "-ᶜ " => XCMPLX_0.neg

/-! ## Local Helpers -/

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  ORDINAL1.empty_isNatural

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  NUMBERS.th19 _ ((ORDINAL1.def12 _).mp zero_isNatural)

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply TARSKI.th1; intro x
    simp only [FUNCT_3.one, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    constructor
    · intro h; exact Or.inr h
    · rintro (h | h)
      · exact False.elim ((XBOOLE_0.empty_iff x).mp h)
      · exact h
  rw [h1]; exact ORDINAL1.succ_isNatural zero_isNatural

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  NUMBERS.th19 _ ((ORDINAL1.def12 _).mp one_isNatural)

private theorem two_isNatural : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural one_isNatural

private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) :=
  NUMBERS.th19 _ ((ORDINAL1.def12 _).mp two_isNatural)

private theorem real_isComplex {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  NUMBERS.th11 _ hx

private theorem real_isExtReal {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  NUMBERS.th31 _ hx

private theorem real_nonempty : (NUMBERS.REAL : TarskiSet.{u}) ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ zero_isReal)

private theorem add_zero_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ (∅ : TarskiSet.{u}) = a := by
  rw [XCMPLX_0.add_real ha zero_isReal, ARYTM_0.th11 ha zero_isReal rfl]

private theorem mul_zero_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ (∅ : TarskiSet.{u}) = ∅ := by
  rw [XCMPLX_0.mul_real ha zero_isReal]; exact ARYTM_0.th12 ha zero_isReal rfl

private theorem one_mul_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_real one_isReal ha, ARYTM_0.mul_comm one_isReal ha]; exact ARYTM_0.th19 ha one_isReal rfl

private theorem mul_one_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ FUNCT_3.one = a := by
  rw [XCMPLX_0.mul_comm (real_isComplex ha) (real_isComplex one_isReal)]
  exact one_mul_real ha

private theorem zero_le_one : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_3.one :=
  NAT_1.th2 one_isNatural

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨zero_le_one, fun h => by
    have hm : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) :=
      (TARSKI.def1 (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})).mpr rfl
    rw [← h] at hm; exact (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp hm⟩

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
  have h12 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
    have h := XREAL_1.th29 one_isReal one_isReal zero_lt_one
    rw [← XCMPLX_1.th11 (real_isComplex one_isReal), mul_one_real two_isReal] at h
    exact h
  exact XXREAL_0.th2 (real_isExtReal zero_isReal) (real_isExtReal one_isReal)
    (real_isExtReal two_isReal) zero_le_one h12.1 |> fun hle =>
    ⟨hle, fun heq => h12.2 (XXREAL_0.th1 (real_isExtReal one_isReal) (real_isExtReal two_isReal)
      h12.1 (heq ▸ zero_le_one))⟩

private theorem half_isReal : XREAL_0.isReal (XCMPLX_0.inv (XCMPLX_1.two : TarskiSet.{u})) :=
  XREAL_0.inv_isReal two_isReal

private theorem two_mul_half :
    XCMPLX_1.two *ᶜ XCMPLX_0.inv (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one := by
  have h2ne : (XCMPLX_1.two : TarskiSet.{u}) ≠ ∅ := fun h => zero_lt_two.2 h.symm
  rw [← XCMPLX_1.th215 (real_isComplex two_isReal)]
  exact XCMPLX_1.th106 (real_isComplex two_isReal) h2ne

private theorem zero_le_half : (∅ : TarskiSet.{u}) ≤ᵉ XCMPLX_0.inv (XCMPLX_1.two : TarskiSet.{u}) :=
  ((XREAL_1.th122 two_isReal).mp zero_lt_two).1

private theorem half_le_one : XCMPLX_0.inv (XCMPLX_1.two : TarskiSet.{u}) ≤ᵉ FUNCT_3.one := by
  -- 1 ≤ 2 → 1/2 * 2 = 1 ≤ 1 * 2 = 2
  have h12 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ XCMPLX_1.two := by
    have h := XREAL_1.th29 one_isReal one_isReal zero_lt_one
    rw [← XCMPLX_1.th11 (real_isComplex one_isReal), mul_one_real two_isReal] at h
    exact h.1
  have hmul := XREAL_1.th64 one_isReal two_isReal half_isReal h12 zero_le_half
  rw [one_mul_real half_isReal, two_mul_half] at hmul
  exact hmul

/-! ## `TOPMETR2:1` and `TOPMETR2:2` — Injectivity and Range of Function Override -/

/-- `TOPMETR2:1` (`Th1`): `f` and `g` one-to-one with disjoint ranges on `dom g` vs `dom f \ dom g`
    implies `f +* g` is one-to-one. -/
theorem th1 {f g : TarskiSet.{u}}
    (_hf : FUNCT_1.isFunction f) (_hg : FUNCT_1.isFunction g)
    (hfinj : FUNCT_1.isOneToOne f) (hginj : FUNCT_1.isOneToOne g)
    (hdisj : ∀ x1 x2, x1 ∈ RELAT_1.dom g → x2 ∈ XBOOLE_0.sdiffSet (RELAT_1.dom f) (RELAT_1.dom g) →
      FUNCT_1.apply g x1 ≠ FUNCT_1.apply f x2) :
    FUNCT_1.isOneToOne (FUNCT_4.override f g) := by
  rw [FUNCT_1.def4 (FUNCT_4.override f g)]
  intro x1 x2 hx1 hx2 heq
  rw [FUNCT_4.override_dom] at hx1 hx2
  by_cases h1g : x1 ∈ RELAT_1.dom g <;> by_cases h2g : x2 ∈ RELAT_1.dom g
  · rw [FUNCT_4.th13 h1g, FUNCT_4.th13 h2g] at heq
    exact (FUNCT_1.def4 g).mp hginj x1 x2 h1g h2g heq
  · have h2f : x2 ∈ RELAT_1.dom f := by
      rcases (XBOOLE_0.def3 _ _ x2).mp hx2 with h | h
      · exact h
      · exact False.elim (h2g h)
    rw [FUNCT_4.th13 h1g, FUNCT_4.th11 h2g] at heq
    exact False.elim (hdisj x1 x2 h1g ((XBOOLE_0.def5 _ _ x2).mpr ⟨h2f, h2g⟩) heq)
  · have h1f : x1 ∈ RELAT_1.dom f := by
      rcases (XBOOLE_0.def3 _ _ x1).mp hx1 with h | h
      · exact h
      · exact False.elim (h1g h)
    rw [FUNCT_4.th11 h1g, FUNCT_4.th13 h2g] at heq
    exact False.elim (hdisj x2 x1 h2g ((XBOOLE_0.def5 _ _ x1).mpr ⟨h1f, h1g⟩) heq.symm)
  · have h1f : x1 ∈ RELAT_1.dom f := by
      rcases (XBOOLE_0.def3 _ _ x1).mp hx1 with h | h
      · exact h
      · exact False.elim (h1g h)
    have h2f : x2 ∈ RELAT_1.dom f := by
      rcases (XBOOLE_0.def3 _ _ x2).mp hx2 with h | h
      · exact h
      · exact False.elim (h2g h)
    rw [FUNCT_4.th11 h1g, FUNCT_4.th11 h2g] at heq
    exact (FUNCT_1.def4 f).mp hfinj x1 x2 h1f h2f heq

/-- `TOPMETR2:2` (`Th2`): `f.:(dom f ∩ dom g) ⊆ rng g → rng f ∪ rng g = rng (f +* g)`. -/
theorem th2 {f g : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hsub : RELAT_1.image f (RELAT_1.dom f ∩ RELAT_1.dom g) ⊆ RELAT_1.rng g) :
    RELAT_1.rng f ∪ RELAT_1.rng g = RELAT_1.rng (FUNCT_4.override f g) := by
  apply TARSKI.th1; intro y
  constructor
  · intro hy
    rcases (XBOOLE_0.def3 _ _ y).mp hy with hyf | hyg
    · obtain ⟨x, hxf, rfl⟩ := (FUNCT_1.def3 hf.2).mp hyf
      by_cases hxg : x ∈ RELAT_1.dom g
      · have hyim : FUNCT_1.apply f x ∈ RELAT_1.image f (RELAT_1.dom f ∩ RELAT_1.dom g) :=
          (FUNCT_1.def6 hf.2).mpr ⟨x, hxf, (XBOOLE_0.def4 _ _ x).mpr ⟨hxf, hxg⟩, rfl⟩
        obtain ⟨z, hzg, hzeq⟩ := (FUNCT_1.def3 hg.2).mp (hsub _ hyim)
        exact (FUNCT_1.def3 (FUNCT_4.override_isFunction f g).2).mpr
          ⟨z, FUNCT_4.override_dom f g ▸ (XBOOLE_0.def3 _ _ z).mpr (Or.inr hzg),
           hzeq.trans (FUNCT_4.th13 hzg).symm⟩
      · exact (FUNCT_1.def3 (FUNCT_4.override_isFunction f g).2).mpr
          ⟨x, FUNCT_4.override_dom f g ▸ (XBOOLE_0.def3 _ _ x).mpr (Or.inl hxf),
           (FUNCT_4.th11 hxg).symm⟩
    · obtain ⟨z, hzg, hzeq⟩ := (FUNCT_1.def3 hg.2).mp hyg
      exact (FUNCT_1.def3 (FUNCT_4.override_isFunction f g).2).mpr
        ⟨z, FUNCT_4.override_dom f g ▸ (XBOOLE_0.def3 _ _ z).mpr (Or.inr hzg),
         hzeq.trans (FUNCT_4.th13 hzg).symm⟩
  · intro hy
    exact FUNCT_4.th17 hf hg _ hy

/-! ## `TOPMETR2:3` — Gluing Two Homeomorphisms on `I[01]` -/

/-- Helper: composition of continuous maps is continuous (direct closed-preimage proof). -/
private theorem comp_isContinuous {X Y Z : TopStruct.{u}} {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hg : FUNCT_2.isFunctionOf g Y.carrier Z.carrier)
    (hfc : PRE_TOPC.isContinuous X Y f) (hgc : PRE_TOPC.isContinuous Y Z g) :
    PRE_TOPC.isContinuous X Z (RELAT_1.comp f g) := by
  intro P hP hPcl
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hgfun := FUNCT_2.functionOf_isFunction hg
  have hpreG_sub : RELAT_1.invimage g P ⊆ Y.carrier := by
    intro y hy
    have hyd : y ∈ RELAT_1.dom g := ((FUNCT_1.def7 hgfun.2).mp hy).1
    exact (ZFMISC_1.th87.mp (hg.1.2 _ (FUNCT_1.def2.1 hyd))).1
  have hpreG_cl : PRE_TOPC.isClosed Y (RELAT_1.invimage g P) := hgc P hP hPcl
  have heq : RELAT_1.invimage (RELAT_1.comp f g) P = RELAT_1.invimage f (RELAT_1.invimage g P) := by
    apply TARSKI.th1; intro x
    rw [FUNCT_1.def7 (FUNCT_1.comp_isFunction hffun hgfun).2,
        FUNCT_1.def7 hffun.2, FUNCT_1.th11 hffun.2]
    constructor
    · rintro ⟨⟨hxf, hfx_dg⟩, hgfx⟩
      rw [FUNCT_1.th13 hffun.2 hgfun.2 hxf] at hgfx
      exact ⟨hxf, (FUNCT_1.def7 hgfun.2).mpr ⟨hfx_dg, hgfx⟩⟩
    · rintro ⟨hxf, hfx_pre⟩
      obtain ⟨hfx_dg, hgfx⟩ := (FUNCT_1.def7 hgfun.2).mp hfx_pre
      refine ⟨⟨hxf, hfx_dg⟩, ?_⟩
      rw [FUNCT_1.th13 hffun.2 hgfun.2 hxf]; exact hgfx
  rw [heq]
  exact hfc _ hpreG_sub hpreG_cl

/-- Helper: a continuous map into a subspace `S` of `T` is continuous into `T`. -/
private theorem isContinuous_to_superspace {X S T : TopStruct.{u}} {f : TarskiSet.{u}}
    (hST : PRE_TOPC.isSubSpace S T)
    (hf : FUNCT_2.isFunctionOf f X.carrier S.carrier)
    (hfc : PRE_TOPC.isContinuous X S f) :
    PRE_TOPC.isContinuous X T f := by
  intro P hP hPcl
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hPS_sub : P ∩ S.carrier ⊆ S.carrier := fun _ hx => ((XBOOLE_0.def4 _ _ _).mp hx).2
  have hPS_cl : PRE_TOPC.isClosed S (P ∩ S.carrier) :=
    (PRE_TOPC.th13 hST hPS_sub).mpr ⟨P, hP, hPcl, rfl⟩
  have heq : RELAT_1.invimage f P = RELAT_1.invimage f (P ∩ S.carrier) := by
    apply TARSKI.th1; intro x
    rw [FUNCT_1.def7 hffun.2, FUNCT_1.def7 hffun.2]
    constructor
    · rintro ⟨hxd, hfxP⟩
      have hfxS : FUNCT_1.apply f x ∈ S.carrier :=
        (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 hxd))).2
      exact ⟨hxd, (XBOOLE_0.def4 P S.carrier _).mpr ⟨hfxP, hfxS⟩⟩
    · rintro ⟨hxd, hfxPS⟩
      exact ⟨hxd, ((XBOOLE_0.def4 P S.carrier _).mp hfxPS).1⟩
  rw [heq]
  exact hfc _ hPS_sub hPS_cl

/-- Helper: a continuous map `f : A → T` whose range lies in a subspace `S` of `T` is continuous `A → S`. -/
private theorem isContinuous_to_subspace {X S T : TopStruct.{u}} {f : TarskiSet.{u}}
    (hST : PRE_TOPC.isSubSpace S T)
    (hf : FUNCT_2.isFunctionOf f X.carrier S.carrier)
    (hfc : PRE_TOPC.isContinuous X T f) :
    PRE_TOPC.isContinuous X S f := by
  intro P hP hPcl
  have hffun := FUNCT_2.functionOf_isFunction hf
  obtain ⟨Q, hQsub, hQcl, hQeq⟩ := (PRE_TOPC.th13 hST hP).mp hPcl
  have heq : RELAT_1.invimage f P = RELAT_1.invimage f Q := by
    apply TARSKI.th1; intro x
    rw [FUNCT_1.def7 hffun.2, FUNCT_1.def7 hffun.2]
    constructor
    · rintro ⟨hxd, hfxP⟩
      rw [← hQeq] at hfxP
      exact ⟨hxd, ((XBOOLE_0.def4 Q S.carrier _).mp hfxP).1⟩
    · rintro ⟨hxd, hfxQ⟩
      have hfxS : FUNCT_1.apply f x ∈ S.carrier :=
        (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.def2.1 hxd))).2
      exact ⟨hxd, hQeq ▸ (XBOOLE_0.def4 Q S.carrier _).mpr ⟨hfxQ, hfxS⟩⟩
  rw [heq]
  exact hfc Q hQsub hQcl

/-- `TOPMETR2:3` (`Th3`): gluing two homeomorphisms `f : I[01] → T|P` and `g : I[01] → T|Q`
    with `P ∩ Q = {p}`, `f.1 = p`, `g.0 = p` into a homeomorphism `h : I[01] → T|(P ∪ Q)`
    with `h.0 = f.0` and `h.1 = g.1`. -/
theorem th3 {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) (hT2 : PRE_TOPC.isT2 T)
    {P Q p f g : TarskiSet.{u}}
    (hP : P ⊆ T.carrier) (hQ : Q ⊆ T.carrier)
    (hPQ : P ∩ Q = TARSKI.singleton p)
    (hf_fn : FUNCT_2.isFunctionOf f BORSUK_1.I01.{u}.carrier (PRE_TOPC.restrictTop T P).carrier)
    (hg_fn : FUNCT_2.isFunctionOf g BORSUK_1.I01.{u}.carrier (PRE_TOPC.restrictTop T Q).carrier)
    (hf_hom : TOPS_2.isHomeomorphism BORSUK_1.I01.{u} (PRE_TOPC.restrictTop T P) f)
    (hg_hom : TOPS_2.isHomeomorphism BORSUK_1.I01.{u} (PRE_TOPC.restrictTop T Q) g)
    (hf1 : FUNCT_1.apply f FUNCT_3.one = p)
    (hg0 : FUNCT_1.apply g (∅ : TarskiSet.{u}) = p) :
    ∃ h, FUNCT_2.isFunctionOf h BORSUK_1.I01.{u}.carrier (PRE_TOPC.restrictTop T (P ∪ Q)).carrier ∧
      TOPS_2.isHomeomorphism BORSUK_1.I01.{u} (PRE_TOPC.restrictTop T (P ∪ Q)) h ∧
      FUNCT_1.apply h (∅ : TarskiSet.{u}) = FUNCT_1.apply f (∅ : TarskiSet.{u}) ∧
      FUNCT_1.apply h FUNCT_3.one = FUNCT_1.apply g FUNCT_3.one := by
  -- Non-emptiness of P, Q, P ∪ Q
  have hpPQ : p ∈ P ∩ Q := hPQ ▸ (TARSKI.def1 p p).mpr rfl
  have hpP : p ∈ P := ((XBOOLE_0.def4 P Q p).mp hpPQ).1
  have hpQ : p ∈ Q := ((XBOOLE_0.def4 P Q p).mp hpPQ).2
  have hPne : P ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff p).mp (h ▸ hpP)
  have hQne : Q ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff p).mp (h ▸ hpQ)
  have hRsub : P ∪ Q ⊆ T.carrier := fun x hx => by
    rcases (XBOOLE_0.def3 P Q x).mp hx with h | h
    · exact hP x h
    · exact hQ x h
  have hRne : P ∪ Q ≠ (∅ : TarskiSet.{u}) :=
    fun h => (XBOOLE_0.empty_iff p).mp (h ▸ (XBOOLE_0.def3 P Q p).mpr (Or.inl hpP))
  let TR := PRE_TOPC.restrictTop T (P ∪ Q)
  let TP := PRE_TOPC.restrictTop T P
  let TQ := PRE_TOPC.restrictTop T Q
  -- Subspace and T2 properties
  have hTR_sub : PRE_TOPC.isSubSpace TR T := PRE_TOPC.restrictTop_isSubSpace hRsub
  have hTR_top : PRE_TOPC.isTopSpace TR := PRE_TOPC.subSpace_isTopSpace hT hTR_sub
  have hTR_T2 : PRE_TOPC.isT2 TR := TOPMETR.th2 hRne hTR_sub hT2
  have hTP_TR : PRE_TOPC.isSubSpace TP TR := (TOPMETR.th4 hT hP hQ).1
  have hTQ_TR : PRE_TOPC.isSubSpace TQ TR := (TOPMETR.th4 hT hP hQ).2
  -- Extract homeomorphism facts for f and g
  have hffun := FUNCT_2.functionOf_isFunction hf_fn
  have hgfun := FUNCT_2.functionOf_isFunction hg_fn
  have hf_dom : RELAT_1.dom f = BORSUK_1.I01.{u}.carrier := hf_hom.2.1
  have hf_rng : RELAT_1.rng f = P := hf_hom.2.2.1
  have hf_inj : FUNCT_1.isOneToOne f := hf_hom.2.2.2.1
  have hf_cont : PRE_TOPC.isContinuous BORSUK_1.I01.{u} TP f := hf_hom.2.2.2.2.1
  have hg_dom : RELAT_1.dom g = BORSUK_1.I01.{u}.carrier := hg_hom.2.1
  have hg_rng : RELAT_1.rng g = Q := hg_hom.2.2.1
  have hg_inj : FUNCT_1.isOneToOne g := hg_hom.2.2.2.1
  have hg_cont : PRE_TOPC.isContinuous BORSUK_1.I01.{u} TQ g := hg_hom.2.2.2.2.1
  -- f and g as continuous maps I[01] → TR
  have hf_TR_fn : FUNCT_2.isFunctionOf f BORSUK_1.I01.{u}.carrier TR.carrier :=
    FUNCT_2.functionOf_of hffun hf_dom (hf_rng ▸ fun x hx => (XBOOLE_0.def3 P Q x).mpr (Or.inl hx))
  have hg_TR_fn : FUNCT_2.isFunctionOf g BORSUK_1.I01.{u}.carrier TR.carrier :=
    FUNCT_2.functionOf_of hgfun hg_dom (hg_rng ▸ fun x hx => (XBOOLE_0.def3 P Q x).mpr (Or.inr hx))
  have hf_TR_cont : PRE_TOPC.isContinuous BORSUK_1.I01.{u} TR f :=
    isContinuous_to_superspace hTP_TR hf_fn hf_cont
  have hg_TR_cont : PRE_TOPC.isContinuous BORSUK_1.I01.{u} TR g :=
    isContinuous_to_superspace hTQ_TR hg_fn hg_cont
  -- Split I[01] into T1 = [0, 1/2] and T2 = [1/2, 1]
  let half : TarskiSet.{u} := XCMPLX_0.inv (XCMPLX_1.two : TarskiSet.{u})
  let T1 := TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) half zero_isReal half_isReal zero_le_half
  let T2 := TOPMETR.ClosedIntervalTSpace half FUNCT_3.one half_isReal one_isReal half_le_one
  have hT1_sub_R1 : PRE_TOPC.isSubSpace T1 TOPMETR.R1 := by
    change PRE_TOPC.isSubSpace (TOPMETR.ClosedIntervalTSpace ∅ half zero_isReal half_isReal zero_le_half) TOPMETR.R1
    rw [TOPMETR.th19 zero_isReal half_isReal zero_le_half]
    exact PRE_TOPC.restrictTop_isSubSpace (RCOMP_1.closedInt_subset_REAL zero_isReal half_isReal)
  have hT2_sub_R1 : PRE_TOPC.isSubSpace T2 TOPMETR.R1 := by
    change PRE_TOPC.isSubSpace (TOPMETR.ClosedIntervalTSpace half FUNCT_3.one half_isReal one_isReal half_le_one) TOPMETR.R1
    rw [TOPMETR.th19 half_isReal one_isReal half_le_one]
    exact PRE_TOPC.restrictTop_isSubSpace (RCOMP_1.closedInt_subset_REAL half_isReal one_isReal)
  have hI01_sub_R1 : PRE_TOPC.isSubSpace BORSUK_1.I01.{u} TOPMETR.R1 :=
    PRE_TOPC.restrictTop_isSubSpace (RCOMP_1.closedInt_subset_REAL zero_isReal one_isReal)
  have hT1_car_sub : T1.carrier ⊆ BORSUK_1.I01.{u}.carrier := by
    intro x hx
    have hxR := RCOMP_1.closedInt_subset_REAL zero_isReal half_isReal x hx
    obtain ⟨h0x, hxh⟩ := (XXREAL_1.th1 (real_isExtReal hxR)).mp hx
    exact (BORSUK_1.th43 hxR).mp ⟨h0x, XXREAL_0.th2 (real_isExtReal hxR) (real_isExtReal half_isReal)
      (real_isExtReal one_isReal) hxh half_le_one⟩
  have hT2_car_sub : T2.carrier ⊆ BORSUK_1.I01.{u}.carrier := by
    intro x hx
    have hxR := RCOMP_1.closedInt_subset_REAL half_isReal one_isReal x hx
    obtain ⟨hhx, hx1⟩ := (XXREAL_1.th1 (real_isExtReal hxR)).mp hx
    exact (BORSUK_1.th43 hxR).mp ⟨XXREAL_0.th2 (real_isExtReal zero_isReal) (real_isExtReal half_isReal)
      (real_isExtReal hxR) zero_le_half hhx, hx1⟩
  have hR1_top : PRE_TOPC.isTopSpace TOPMETR.R1 := PCOMPS_1.th33 METRIC_1.RealSpace.{u}
  have hR1_T2 : PRE_TOPC.isT2 TOPMETR.R1 :=
    PCOMPS_1.th34 real_nonempty METRIC_1.RealSpace_isMetrSpace.{u, u}.2
  have hI01_T2 : PRE_TOPC.isT2 BORSUK_1.I01.{u} := TOPMETR.th2 BORSUK_1.I01_nonempty hI01_sub_R1 hR1_T2
  have hT1_sub_I01 : PRE_TOPC.isSubSpace T1 BORSUK_1.I01.{u} :=
    TOPMETR.th3 hT1_sub_R1 hI01_sub_R1 hT1_car_sub
  have hT2_sub_I01 : PRE_TOPC.isSubSpace T2 BORSUK_1.I01.{u} :=
    TOPMETR.th3 hT2_sub_R1 hI01_sub_R1 hT2_car_sub
  have hT1_comp : COMPTS_1.isCompact T1 := HEINE.th4 zero_isReal half_isReal zero_le_half
  have hT2_comp : COMPTS_1.isCompact T2 := HEINE.th4 half_isReal one_isReal half_le_one
  have hI01_comp : COMPTS_1.isCompact BORSUK_1.I01.{u} := by
    rw [← TOPMETR.th20]; exact HEINE.th4 zero_isReal one_isReal zero_le_one
  -- T1 ∪ T2 = I[01] and T1 ∩ T2 = {1/2}
  have hcov : T1.carrier ∪ T2.carrier = BORSUK_1.I01.{u}.carrier := by
    apply TARSKI.th1; intro x; constructor
    · intro hx; rcases (XBOOLE_0.def3 _ _ x).mp hx with h | h
      · exact hT1_car_sub x h
      · exact hT2_car_sub x h
    · intro hx
      have hxR := RCOMP_1.closedInt_subset_REAL zero_isReal one_isReal x hx
      obtain ⟨h0x, hx1⟩ := (BORSUK_1.th43 hxR).mpr hx
      rcases XXREAL_0.le_connected (real_isExtReal hxR) (real_isExtReal half_isReal) with hxh | hhx
      · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((XXREAL_1.th1 (real_isExtReal hxR)).mpr ⟨h0x, hxh⟩))
      · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr ((XXREAL_1.th1 (real_isExtReal hxR)).mpr ⟨hhx, hx1⟩))
  have hinter : T1.carrier ∩ T2.carrier = TARSKI.singleton half := by
    apply TARSKI.th1; intro x; rw [XBOOLE_0.def4, TARSKI.def1]; constructor
    · rintro ⟨hx1, hx2⟩
      have hxR := RCOMP_1.closedInt_subset_REAL zero_isReal half_isReal x hx1
      exact XXREAL_0.th1 (real_isExtReal hxR) (real_isExtReal half_isReal)
        ((XXREAL_1.th1 (real_isExtReal hxR)).mp hx1).2 ((XXREAL_1.th1 (real_isExtReal hxR)).mp hx2).1
    · rintro rfl
      exact ⟨(XXREAL_1.th1 (real_isExtReal half_isReal)).mpr ⟨zero_le_half, XXREAL_0.le_refl (real_isExtReal half_isReal)⟩,
        (XXREAL_1.th1 (real_isExtReal half_isReal)).mpr ⟨XXREAL_0.le_refl (real_isExtReal half_isReal), half_le_one⟩⟩
  -- Define affine maps φ1(x) = 2*x + 0 on R^1 and φ2(x) = 2*x + (-1) on R^1
  obtain ⟨phi1, hphi1_fn, hphi1_app⟩ := FUNCT_2.sch_Lambda1 NUMBERS.REAL NUMBERS.REAL
    (fun x => XCMPLX_1.two *ᶜ x +ᶜ (∅ : TarskiSet.{u}))
    (fun x hx => XREAL_0.add_isReal (XREAL_0.mul_isReal two_isReal hx) zero_isReal)
  obtain ⟨phi2, hphi2_fn, hphi2_app⟩ := FUNCT_2.sch_Lambda1 NUMBERS.REAL NUMBERS.REAL
    (fun x => XCMPLX_1.two *ᶜ x +ᶜ (-ᶜ FUNCT_3.one))
    (fun x hx => XREAL_0.add_isReal (XREAL_0.mul_isReal two_isReal hx) (XREAL_0.neg_isReal one_isReal))
  have hphi1_cont : PRE_TOPC.isContinuous TOPMETR.R1 TOPMETR.R1 phi1 :=
    TOPMETR.th21 two_isReal zero_isReal hphi1_fn hphi1_app
  have hphi2_cont : PRE_TOPC.isContinuous TOPMETR.R1 TOPMETR.R1 phi2 :=
    TOPMETR.th21 two_isReal (XREAL_0.neg_isReal one_isReal) hphi2_fn hphi2_app
  -- Restrict φ1 to T1 → I[01] and φ2 to T2 → I[01]
  let a1 := RELAT_1.restrict phi1 T1.carrier
  let a2 := RELAT_1.restrict phi2 T2.carrier
  have ha1_fun : FUNCT_1.isFunction a1 :=
    FUNCT_1.restrict_isFunction (FUNCT_2.functionOf_isFunction hphi1_fn)
  have ha2_fun : FUNCT_1.isFunction a2 :=
    FUNCT_1.restrict_isFunction (FUNCT_2.functionOf_isFunction hphi2_fn)
  have hT1_sub_REAL : T1.carrier ⊆ NUMBERS.REAL :=
    RCOMP_1.closedInt_subset_REAL zero_isReal half_isReal
  have hT2_sub_REAL : T2.carrier ⊆ NUMBERS.REAL :=
    RCOMP_1.closedInt_subset_REAL half_isReal one_isReal
  have ha1_dom : RELAT_1.dom a1 = T1.carrier :=
    RELAT_1.th62 (hphi1_fn.2.1 real_nonempty ▸ hT1_sub_REAL)
  have ha2_dom : RELAT_1.dom a2 = T2.carrier :=
    RELAT_1.th62 (hphi2_fn.2.1 real_nonempty ▸ hT2_sub_REAL)
  have ha1_app : ∀ x, x ∈ T1.carrier → FUNCT_1.apply a1 x = XCMPLX_1.two *ᶜ x := by
    intro x hx
    rw [FUNCT_1.th49 (FUNCT_2.functionOf_isFunction hphi1_fn).2 hx,
        hphi1_app x (hT1_sub_REAL x hx), add_zero_real (XREAL_0.mul_isReal two_isReal (hT1_sub_REAL x hx))]
  have ha2_app : ∀ x, x ∈ T2.carrier → FUNCT_1.apply a2 x = XCMPLX_1.two *ᶜ x -ᶜ FUNCT_3.one := by
    intro x hx
    rw [FUNCT_1.th49 (FUNCT_2.functionOf_isFunction hphi2_fn).2 hx,
        hphi2_app x (hT2_sub_REAL x hx)]; rfl
  have ha1_rng_sub : RELAT_1.rng a1 ⊆ BORSUK_1.I01.{u}.carrier := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 ha1_fun.2).mp hy
    have hxT1 : x ∈ T1.carrier := ha1_dom ▸ hx
    have hxR := hT1_sub_REAL x hxT1
    obtain ⟨h0x, hxh⟩ := (XXREAL_1.th1 (real_isExtReal hxR)).mp hxT1
    rw [ha1_app x hxT1]
    refine (BORSUK_1.th43 (XREAL_0.mul_isReal two_isReal hxR)).mp ⟨?_, ?_⟩
    · have h := XREAL_1.th64 zero_isReal hxR two_isReal h0x zero_lt_two.1
      rw [XCMPLX_0.mul_comm (real_isComplex zero_isReal) (real_isComplex two_isReal),
          mul_zero_real two_isReal, XCMPLX_0.mul_comm (real_isComplex hxR) (real_isComplex two_isReal)] at h
      exact h
    · have h := XREAL_1.th64 hxR half_isReal two_isReal hxh zero_lt_two.1
      rw [XCMPLX_0.mul_comm (real_isComplex hxR) (real_isComplex two_isReal),
          XCMPLX_0.mul_comm (real_isComplex half_isReal) (real_isComplex two_isReal), two_mul_half] at h
      exact h
  have ha2_rng_sub : RELAT_1.rng a2 ⊆ BORSUK_1.I01.{u}.carrier := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 ha2_fun.2).mp hy
    have hxT2 : x ∈ T2.carrier := ha2_dom ▸ hx
    have hxR := hT2_sub_REAL x hxT2
    obtain ⟨hhx, hx1⟩ := (XXREAL_1.th1 (real_isExtReal hxR)).mp hxT2
    rw [ha2_app x hxT2]
    refine (BORSUK_1.th43 (XREAL_0.sub_isReal (XREAL_0.mul_isReal two_isReal hxR) one_isReal)).mp ⟨?_, ?_⟩
    · have h := XREAL_1.th64 half_isReal hxR two_isReal hhx zero_lt_two.1
      rw [XCMPLX_0.mul_comm (real_isComplex half_isReal) (real_isComplex two_isReal), two_mul_half,
          XCMPLX_0.mul_comm (real_isComplex hxR) (real_isComplex two_isReal)] at h
      exact XREAL_1.th48 one_isReal (XREAL_0.mul_isReal two_isReal hxR) h
    · have h := XREAL_1.th64 hxR one_isReal two_isReal hx1 zero_lt_two.1
      rw [XCMPLX_0.mul_comm (real_isComplex hxR) (real_isComplex two_isReal),
          XCMPLX_0.mul_comm (real_isComplex one_isReal) (real_isComplex two_isReal), mul_one_real two_isReal] at h
      have h2_eq : XCMPLX_1.two = FUNCT_3.one +ᶜ FUNCT_3.one := by
        rw [← XCMPLX_1.th11 (real_isComplex one_isReal), mul_one_real two_isReal]
      have h' : XCMPLX_1.two *ᶜ x ≤ᵉ FUNCT_3.one +ᶜ FUNCT_3.one := h2_eq ▸ h
      exact (XREAL_1.th20 (XREAL_0.mul_isReal two_isReal hxR) one_isReal one_isReal).mp h'
  have ha1_fn : FUNCT_2.isFunctionOf a1 T1.carrier BORSUK_1.I01.{u}.carrier :=
    FUNCT_2.functionOf_of ha1_fun ha1_dom ha1_rng_sub
  have ha2_fn : FUNCT_2.isFunctionOf a2 T2.carrier BORSUK_1.I01.{u}.carrier :=
    FUNCT_2.functionOf_of ha2_fun ha2_dom ha2_rng_sub
  -- Continuity of a1 : T1 → I[01] and a2 : T2 → I[01]
  have ha1_cont_R1 : PRE_TOPC.isContinuous T1 TOPMETR.R1 a1 := by
    intro F hF hFcl
    have hpre_sub : RELAT_1.invimage a1 F ⊆ T1.carrier := fun x hx =>
      ha1_dom ▸ ((FUNCT_1.def7 ha1_fun.2).mp hx).1
    refine (PRE_TOPC.th13 hT1_sub_R1 hpre_sub).mpr
      ⟨RELAT_1.invimage phi1 F, fun x hx => by
        rw [TOPMETR.th17, ← hphi1_fn.2.1 real_nonempty]
        exact ((FUNCT_1.def7 (FUNCT_2.functionOf_isFunction hphi1_fn).2).mp hx).1,
       hphi1_cont F hF hFcl, ?_⟩
    apply TARSKI.th1; intro x; rw [XBOOLE_0.def4, FUNCT_1.def7 ha1_fun.2,
      FUNCT_1.def7 (FUNCT_2.functionOf_isFunction hphi1_fn).2]
    constructor
    · rintro ⟨⟨_, hfx⟩, hxT1⟩
      refine ⟨ha1_dom.symm ▸ hxT1, ?_⟩
      rwa [FUNCT_1.th49 (FUNCT_2.functionOf_isFunction hphi1_fn).2 hxT1]
    · rintro ⟨hxd, hfx⟩
      have hxT1 : x ∈ T1.carrier := ha1_dom ▸ hxd
      rw [FUNCT_1.th49 (FUNCT_2.functionOf_isFunction hphi1_fn).2 hxT1] at hfx
      exact ⟨⟨(hphi1_fn.2.1 real_nonempty).symm ▸ hT1_sub_REAL x hxT1, hfx⟩, hxT1⟩
  have ha2_cont_R1 : PRE_TOPC.isContinuous T2 TOPMETR.R1 a2 := by
    intro F hF hFcl
    have hpre_sub : RELAT_1.invimage a2 F ⊆ T2.carrier := fun x hx =>
      ha2_dom ▸ ((FUNCT_1.def7 ha2_fun.2).mp hx).1
    refine (PRE_TOPC.th13 hT2_sub_R1 hpre_sub).mpr
      ⟨RELAT_1.invimage phi2 F, fun x hx => by
        rw [TOPMETR.th17, ← hphi2_fn.2.1 real_nonempty]
        exact ((FUNCT_1.def7 (FUNCT_2.functionOf_isFunction hphi2_fn).2).mp hx).1,
       hphi2_cont F hF hFcl, ?_⟩
    apply TARSKI.th1; intro x; rw [XBOOLE_0.def4, FUNCT_1.def7 ha2_fun.2,
      FUNCT_1.def7 (FUNCT_2.functionOf_isFunction hphi2_fn).2]
    constructor
    · rintro ⟨⟨_, hfx⟩, hxT2⟩
      refine ⟨ha2_dom.symm ▸ hxT2, ?_⟩
      rwa [FUNCT_1.th49 (FUNCT_2.functionOf_isFunction hphi2_fn).2 hxT2]
    · rintro ⟨hxd, hfx⟩
      have hxT2 : x ∈ T2.carrier := ha2_dom ▸ hxd
      rw [FUNCT_1.th49 (FUNCT_2.functionOf_isFunction hphi2_fn).2 hxT2] at hfx
      exact ⟨⟨(hphi2_fn.2.1 real_nonempty).symm ▸ hT2_sub_REAL x hxT2, hfx⟩, hxT2⟩
  have ha1_cont : PRE_TOPC.isContinuous T1 BORSUK_1.I01.{u} a1 :=
    isContinuous_to_subspace hI01_sub_R1 ha1_fn ha1_cont_R1
  have ha2_cont : PRE_TOPC.isContinuous T2 BORSUK_1.I01.{u} a2 :=
    isContinuous_to_subspace hI01_sub_R1 ha2_fn ha2_cont_R1
  -- Surjectivity and injectivity of a1 and a2
  have ha1_rng : RELAT_1.rng a1 = BORSUK_1.I01.{u}.carrier := by
    apply TARSKI.th1; intro y; constructor
    · exact ha1_rng_sub y
    · intro hy
      have hyR := RCOMP_1.closedInt_subset_REAL zero_isReal one_isReal y hy
      obtain ⟨h0y, hy1⟩ := (BORSUK_1.th43 hyR).mpr hy
      let x := half *ᶜ y
      have hxR := XREAL_0.mul_isReal half_isReal hyR
      have hxT1 : x ∈ T1.carrier := by
        refine (XXREAL_1.th1 (real_isExtReal hxR)).mpr ⟨?_, ?_⟩
        · have h := XREAL_1.th64 zero_isReal hyR half_isReal h0y zero_le_half
          rw [XCMPLX_0.mul_comm (real_isComplex zero_isReal) (real_isComplex half_isReal),
              mul_zero_real half_isReal, XCMPLX_0.mul_comm (real_isComplex hyR) (real_isComplex half_isReal)] at h
          exact h
        · have h := XREAL_1.th64 hyR one_isReal half_isReal hy1 zero_le_half
          rw [XCMPLX_0.mul_comm (real_isComplex hyR) (real_isComplex half_isReal),
              one_mul_real half_isReal] at h
          exact h
      refine (FUNCT_1.def3 ha1_fun.2).mpr ⟨x, ha1_dom.symm ▸ hxT1, ?_⟩
      rw [ha1_app x hxT1, XCMPLX_1.th4 (real_isComplex two_isReal) (real_isComplex half_isReal) (real_isComplex hyR),
          two_mul_half, one_mul_real hyR]
  have ha2_rng : RELAT_1.rng a2 = BORSUK_1.I01.{u}.carrier := by
    apply TARSKI.th1; intro y; constructor
    · exact ha2_rng_sub y
    · intro hy
      have hyR := RCOMP_1.closedInt_subset_REAL zero_isReal one_isReal y hy
      obtain ⟨h0y, hy1⟩ := (BORSUK_1.th43 hyR).mpr hy
      let x := half *ᶜ (y +ᶜ FUNCT_3.one)
      have hy1R := XREAL_0.add_isReal hyR one_isReal
      have hxR := XREAL_0.mul_isReal half_isReal hy1R
      have hxT2 : x ∈ T2.carrier := by
        refine (XXREAL_1.th1 (real_isExtReal hxR)).mpr ⟨?_, ?_⟩
        · have h1le : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ y +ᶜ FUNCT_3.one := by
            have h := XREAL_1.th7 zero_isReal hyR one_isReal one_isReal h0y (XXREAL_0.le_refl (real_isExtReal one_isReal))
            rwa [XCMPLX_0.add_comm (real_isComplex zero_isReal) (real_isComplex one_isReal), add_zero_real one_isReal] at h
          have h := XREAL_1.th64 one_isReal hy1R half_isReal h1le zero_le_half
          rw [one_mul_real half_isReal, XCMPLX_0.mul_comm (real_isComplex hy1R) (real_isComplex half_isReal)] at h
          exact h
        · have hle2 : y +ᶜ FUNCT_3.one ≤ᵉ XCMPLX_1.two := by
            have h := XREAL_1.th7 hyR one_isReal one_isReal one_isReal hy1 (XXREAL_0.le_refl (real_isExtReal one_isReal))
            rwa [← XCMPLX_1.th11 (real_isComplex one_isReal), mul_one_real two_isReal] at h
          have h := XREAL_1.th64 hy1R two_isReal half_isReal hle2 zero_le_half
          rw [XCMPLX_0.mul_comm (real_isComplex hy1R) (real_isComplex half_isReal), two_mul_half] at h
          exact h
      refine (FUNCT_1.def3 ha2_fun.2).mpr ⟨x, ha2_dom.symm ▸ hxT2, ?_⟩
      rw [ha2_app x hxT2, XCMPLX_1.th4 (real_isComplex two_isReal) (real_isComplex half_isReal) (real_isComplex hy1R),
          two_mul_half, one_mul_real hy1R, ← XCMPLX_1.th26 (real_isComplex hyR) (real_isComplex one_isReal)]
  have ha1_inj : FUNCT_1.isOneToOne a1 := by
    rw [FUNCT_1.def4 a1]; intro x1 x2 hx1 hx2 heq
    have hx1' : x1 ∈ T1.carrier := ha1_dom ▸ hx1
    have hx2' : x2 ∈ T1.carrier := ha1_dom ▸ hx2
    rw [ha1_app x1 hx1', ha1_app x2 hx2'] at heq
    have h2ne : (XCMPLX_1.two : TarskiSet.{u}) ≠ ∅ := fun h => zero_lt_two.2 h.symm
    exact XCMPLX_1.th5 (real_isComplex (hT1_sub_REAL x1 hx1')) (real_isComplex (hT1_sub_REAL x2 hx2'))
      (real_isComplex two_isReal) h2ne
      (by rwa [XCMPLX_0.mul_comm (real_isComplex (hT1_sub_REAL x1 hx1')) (real_isComplex two_isReal),
               XCMPLX_0.mul_comm (real_isComplex (hT1_sub_REAL x2 hx2')) (real_isComplex two_isReal)])
  have ha2_inj : FUNCT_1.isOneToOne a2 := by
    rw [FUNCT_1.def4 a2]; intro x1 x2 hx1 hx2 heq
    have hx1' : x1 ∈ T2.carrier := ha2_dom ▸ hx1
    have hx2' : x2 ∈ T2.carrier := ha2_dom ▸ hx2
    rw [ha2_app x1 hx1', ha2_app x2 hx2'] at heq
    have h1 := congrArg (fun z => z +ᶜ FUNCT_3.one) heq
    rw [← XCMPLX_1.th27 (real_isComplex (XREAL_0.mul_isReal two_isReal (hT2_sub_REAL x1 hx1'))) (real_isComplex one_isReal),
        ← XCMPLX_1.th27 (real_isComplex (XREAL_0.mul_isReal two_isReal (hT2_sub_REAL x2 hx2'))) (real_isComplex one_isReal)] at h1
    have h2ne : (XCMPLX_1.two : TarskiSet.{u}) ≠ ∅ := fun h => zero_lt_two.2 h.symm
    exact XCMPLX_1.th5 (real_isComplex (hT2_sub_REAL x1 hx1')) (real_isComplex (hT2_sub_REAL x2 hx2'))
      (real_isComplex two_isReal) h2ne
      (by rwa [XCMPLX_0.mul_comm (real_isComplex (hT2_sub_REAL x1 hx1')) (real_isComplex two_isReal),
               XCMPLX_0.mul_comm (real_isComplex (hT2_sub_REAL x2 hx2')) (real_isComplex two_isReal)])
  -- Compose: h1 = f ∘ a1 : T1 → TR, h2 = g ∘ a2 : T2 → TR
  let h1 := RELAT_1.comp a1 f
  let h2 := RELAT_1.comp a2 g
  have hh1_fun : FUNCT_1.isFunction h1 := FUNCT_1.comp_isFunction ha1_fun hffun
  have hh2_fun : FUNCT_1.isFunction h2 := FUNCT_1.comp_isFunction ha2_fun hgfun
  have hh1_dom : RELAT_1.dom h1 = T1.carrier := by
    rw [RELAT_1.th27 (hf_dom.symm ▸ ha1_rng_sub), ha1_dom]
  have hh2_dom : RELAT_1.dom h2 = T2.carrier := by
    rw [RELAT_1.th27 (hg_dom.symm ▸ ha2_rng_sub), ha2_dom]
  have hh1_rng : RELAT_1.rng h1 = P := by
    rw [RELAT_1.th28 (hf_dom ▸ ha1_rng ▸ fun _ h => h)]; exact hf_rng
  have hh2_rng : RELAT_1.rng h2 = Q := by
    rw [RELAT_1.th28 (hg_dom ▸ ha2_rng ▸ fun _ h => h)]; exact hg_rng
  have hh1_fn : FUNCT_2.isFunctionOf h1 T1.carrier TR.carrier :=
    FUNCT_2.functionOf_of hh1_fun hh1_dom (hh1_rng ▸ fun x hx => (XBOOLE_0.def3 P Q x).mpr (Or.inl hx))
  have hh2_fn : FUNCT_2.isFunctionOf h2 T2.carrier TR.carrier :=
    FUNCT_2.functionOf_of hh2_fun hh2_dom (hh2_rng ▸ fun x hx => (XBOOLE_0.def3 P Q x).mpr (Or.inr hx))
  have hh1_cont : PRE_TOPC.isContinuous T1 TR h1 := comp_isContinuous ha1_fn hf_TR_fn ha1_cont hf_TR_cont
  have hh2_cont : PRE_TOPC.isContinuous T2 TR h2 := comp_isContinuous ha2_fn hg_TR_fn ha2_cont hg_TR_cont
  have hh1_inj : FUNCT_1.isOneToOne h1 := FUNCT_1.th24 ha1_fun.2 hffun.2 ha1_inj hf_inj
  have hh2_inj : FUNCT_1.isOneToOne h2 := FUNCT_1.th24 ha2_fun.2 hgfun.2 ha2_inj hg_inj
  -- Values at 1/2 agree: h1(1/2) = f(1) = p = g(0) = h2(1/2)
  have hhalf_T1 : half ∈ T1.carrier :=
    (XXREAL_1.th1 (real_isExtReal half_isReal)).mpr ⟨zero_le_half, XXREAL_0.le_refl (real_isExtReal half_isReal)⟩
  have hhalf_T2 : half ∈ T2.carrier :=
    (XXREAL_1.th1 (real_isExtReal half_isReal)).mpr ⟨XXREAL_0.le_refl (real_isExtReal half_isReal), half_le_one⟩
  have hh1_half : FUNCT_1.apply h1 half = p := by
    rw [FUNCT_1.th13 ha1_fun.2 hffun.2 (ha1_dom.symm ▸ hhalf_T1), ha1_app half hhalf_T1, two_mul_half, hf1]
  have hh2_half : FUNCT_1.apply h2 half = p := by
    rw [FUNCT_1.th13 ha2_fun.2 hgfun.2 (ha2_dom.symm ▸ hhalf_T2), ha2_app half hhalf_T2, two_mul_half,
        XCMPLX_1.th14 (real_isComplex one_isReal), hg0]
  -- Paste h = h1 +* h2 using COMPTS_1.th20
  let h := FUNCT_4.override h1 h2
  have ⟨hh_fn, hh_cont⟩ := COMPTS_1.th20 BORSUK_1.I01_nonempty BORSUK_1.I01_isTopSpace hI01_T2
    hT1_sub_I01 hT2_sub_I01 hcov hinter hT1_comp hT2_comp hh1_fn hh2_fn hh1_dom hh2_dom
    hh1_cont hh2_cont (hh1_half.trans hh2_half.symm)
  have hh_dom : RELAT_1.dom h = BORSUK_1.I01.{u}.carrier := by
    rw [FUNCT_4.override_dom, hh1_dom, hh2_dom, hcov]
  -- Range of h is P ∪ Q via th2
  have hh_rng : RELAT_1.rng h = TR.carrier := by
    have him : RELAT_1.image h1 (RELAT_1.dom h1 ∩ RELAT_1.dom h2) ⊆ RELAT_1.rng h2 := by
      intro y hy
      obtain ⟨x, _, hxi, rfl⟩ := (FUNCT_1.def6 hh1_fun.2).mp hy
      rw [hh1_dom, hh2_dom, hinter, TARSKI.def1] at hxi
      rw [hxi, hh1_half, hh2_rng]; exact hpQ
    rw [← TOPMETR2.th2 hh1_fun hh2_fun him, hh1_rng, hh2_rng]; rfl
  -- Injectivity of h via th1
  have hh_inj : FUNCT_1.isOneToOne h := by
    apply TOPMETR2.th1 hh1_fun hh2_fun hh1_inj hh2_inj
    intro x1 x2 hx1 hx2 heq
    have hx1_T2 : x1 ∈ T2.carrier := hh2_dom ▸ hx1
    obtain ⟨hx2_d1, hx2_nd2⟩ := (XBOOLE_0.def5 _ _ x2).mp hx2
    have hx2_T1 : x2 ∈ T1.carrier := hh1_dom ▸ hx2_d1
    have hmemP : FUNCT_1.apply h1 x2 ∈ P := hh1_rng ▸ (FUNCT_1.def3 hh1_fun.2).mpr ⟨x2, hx2_d1, rfl⟩
    have hmemQ : FUNCT_1.apply h2 x1 ∈ Q := hh2_rng ▸ (FUNCT_1.def3 hh2_fun.2).mpr ⟨x1, hx1, rfl⟩
    have hmemPQ : FUNCT_1.apply h1 x2 ∈ P ∩ Q :=
      (XBOOLE_0.def4 P Q _).mpr ⟨hmemP, heq ▸ hmemQ⟩
    have hx2_p : FUNCT_1.apply h1 x2 = p := (TARSKI.def1 p _).mp (hPQ ▸ hmemPQ)
    have hx2_eq : x2 = half :=
      (FUNCT_1.def4 h1).mp hh1_inj x2 half hx2_d1 (hh1_dom.symm ▸ hhalf_T1) (hx2_p.trans hh1_half.symm)
    exact hx2_nd2 (hx2_eq ▸ hh2_dom.symm ▸ hhalf_T2)
  -- Homeomorphism via COMPTS_1.th17
  have hh_hom : TOPS_2.isHomeomorphism BORSUK_1.I01.{u} TR h :=
    COMPTS_1.th17 hRne hTR_top hTR_T2 hI01_comp hh_fn hh_dom hh_rng hh_inj hh_cont
  -- Endpoints: h.0 = f.0 and h.1 = g.1
  have h0_T1 : (∅ : TarskiSet.{u}) ∈ T1.carrier :=
    (XXREAL_1.th1 (real_isExtReal zero_isReal)).mpr ⟨XXREAL_0.le_refl (real_isExtReal zero_isReal), zero_le_half⟩
  have h0_not_T2 : (∅ : TarskiSet.{u}) ∉ T2.carrier := by
    intro h02
    have hle := ((XXREAL_1.th1 (real_isExtReal zero_isReal)).mp h02).1
    have hhalf_pos : (∅ : TarskiSet.{u}) <ᵉ half := (XREAL_1.th122 two_isReal).mp zero_lt_two
    exact hhalf_pos.2 (XXREAL_0.th1 (real_isExtReal zero_isReal) (real_isExtReal half_isReal) hhalf_pos.1 hle)
  have h1_T2 : (FUNCT_3.one : TarskiSet.{u}) ∈ T2.carrier :=
    (XXREAL_1.th1 (real_isExtReal one_isReal)).mpr ⟨half_le_one, XXREAL_0.le_refl (real_isExtReal one_isReal)⟩
  have hh0 : FUNCT_1.apply h (∅ : TarskiSet.{u}) = FUNCT_1.apply f (∅ : TarskiSet.{u}) := by
    rw [FUNCT_4.th11 (hh2_dom.symm ▸ h0_not_T2),
        FUNCT_1.th13 ha1_fun.2 hffun.2 (ha1_dom.symm ▸ h0_T1),
        ha1_app ∅ h0_T1, mul_zero_real two_isReal]
  have hh1 : FUNCT_1.apply h FUNCT_3.one = FUNCT_1.apply g FUNCT_3.one := by
    rw [FUNCT_4.th13 (hh2_dom.symm ▸ h1_T2),
        FUNCT_1.th13 ha2_fun.2 hgfun.2 (ha2_dom.symm ▸ h1_T2),
        ha2_app FUNCT_3.one h1_T2, mul_one_real two_isReal]
    have h2m1 : XCMPLX_1.two -ᶜ FUNCT_3.one = FUNCT_3.one := by
      have h2eq : XCMPLX_1.two = FUNCT_3.one +ᶜ FUNCT_3.one := by
        rw [← XCMPLX_1.th11 (real_isComplex one_isReal), mul_one_real two_isReal]
      rw [h2eq, ← XCMPLX_1.th26 (real_isComplex one_isReal) (real_isComplex one_isReal)]
    rw [h2m1]
  exact ⟨h, hh_fn, hh_hom, hh0, hh1⟩

end TOPMETR2
