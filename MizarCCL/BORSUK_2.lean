module

public import MizarCCL.TREAL_1
public import MizarCCL.T_0TOPSP
public import MizarCCL.URYSOHN1
public import MizarCCL.COMPTS_1
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_4
public import MizarCCL.CARD_1

/-!
# Mizar BORSUK_2 — Introduction to Homotopy Theory

Translation of Mizar MML article BORSUK_2 (Adam Grabowski).
Covers preliminaries (Lm1, FrCard, pasting lemma Th1, Th2),
paths and pathwise connected spaces (Th3, Def1–Def4, registrations),
basic operations on paths (Def5 path concatenation, Th5–Th6, Def6 path reversal, Th7),
products of topological spaces (Th8–Th10, Def7, T_0/T_1/T_2/compact registrations),
and homotopies (Def8, Th12–Th15, I[01] pathwise connected).
(Th4 and Th11 are canceled in MML.)
-/

@[expose] public section

namespace BORSUK_2

local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem realC {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  XCMPLX_0.real_isComplex hx

private theorem realE {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  XXREAL_0.real_isExtReal hx

private theorem two_isReal : XREAL_0.isReal ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) :=
  XREAL_0.add_isReal RFUNCT_3.one_isReal RFUNCT_3.one_isReal

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one : TarskiSet.{u}) :=
  ⟨XREAL_0.lm8, fun h => by
    have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
      rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
    rw [← h] at hmem; exact not_mem_empty ∅ hmem⟩

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) :=
  XREAL_0.lm14 RFUNCT_3.one_isReal RFUNCT_3.one_isReal XREAL_0.lm8 zero_lt_one

private theorem half_isReal :
    XREAL_0.isReal ((FUNCT_3.one : TarskiSet.{u}) /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one)) :=
  XREAL_0.div_isReal RFUNCT_3.one_isReal two_isReal

private theorem mul_one_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a *ᶜ FUNCT_3.one = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ARYTM_0.mkComplex FUNCT_3.one ∅ :=
    ((ARYTM_0.def5 FUNCT_3.one ∅).1 rfl).symm
  rw [h1, XCMPLX_0.mul_mkComplex hr hs RFUNCT_3.one_isReal RFUNCT_3.zero_isReal,
      ARYTM_0.th19 hr RFUNCT_3.one_isReal rfl,
      ARYTM_0.th12 hs RFUNCT_3.zero_isReal rfl, ARYTM_0.opp_zero,
      ARYTM_0.th11 hr RFUNCT_3.zero_isReal rfl,
      ARYTM_0.th12 hr RFUNCT_3.zero_isReal rfl,
      ARYTM_0.th19 hs RFUNCT_3.one_isReal rfl,
      ARYTM_0.add_comm RFUNCT_3.zero_isReal hs, ARYTM_0.th11 hs RFUNCT_3.zero_isReal rfl]

private theorem add_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a +ᶜ ∅ = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs RFUNCT_3.zero_isReal RFUNCT_3.zero_isReal,
      ARYTM_0.th11 hr RFUNCT_3.zero_isReal rfl, ARYTM_0.th11 hs RFUNCT_3.zero_isReal rfl]

private theorem sub_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a -ᶜ ∅ = a := by
  change a +ᶜ XCMPLX_0.neg ∅ = a
  have h0 : XCMPLX_0.neg (∅ : TarskiSet.{u}) = ∅ := by
    have := XCMPLX_1.th14 (realC RFUNCT_3.zero_isReal)
    change (∅ : TarskiSet.{u}) +ᶜ XCMPLX_0.neg ∅ = ∅ at this
    rw [XCMPLX_0.add_comm (realC RFUNCT_3.zero_isReal) (XCMPLX_0.neg_isComplex (realC RFUNCT_3.zero_isReal)),
        add_zero_c (XCMPLX_0.neg_isComplex (realC RFUNCT_3.zero_isReal))] at this
    exact this
  rw [h0, add_zero_c ha]

private theorem two_mul_half :
    ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ
      ((FUNCT_3.one : TarskiSet.{u}) /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one)) = FUNCT_3.one := by
  have htwo_ne : ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) ≠ ∅ := fun h => zero_lt_two.2 h.symm
  rw [XCMPLX_0.mul_comm (realC two_isReal) (realC half_isReal)]
  exact XCMPLX_1.th87 (realC RFUNCT_3.one_isReal) (realC two_isReal) htwo_ne

private theorem mem_I01_iff {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    ((∅ : TarskiSet.{u}) ≤ᵉ r ∧ r ≤ᵉ FUNCT_3.one) ↔ r ∈ BORSUK_1.I01.{u}.carrier :=
  BORSUK_1.th43 hr

/-! ## Section 1: Preliminaries (Lm1, FrCard, Th1, Th2, Registrations) -/

/-- Mizar BORSUK_2:Lm1: for real r, 0 ≤ r ∧ r ≤ 1 ↔ r ∈ |I[01]|. -/
theorem lm1 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    ((∅ : TarskiSet.{u}) ≤ᵉ r ∧ r ≤ᵉ FUNCT_3.one) ↔ r ∈ BORSUK_1.I01.{u}.carrier :=
  BORSUK_1.th43 hr

/-- Mizar BORSUK_2:sch 1 (FrCard): cardinality of a Fraenkel image is bounded by card X. -/
theorem sch_FrCard {A X : TarskiSet.{u}} (F : TarskiSet.{u} → TarskiSet.{u}) (P : TarskiSet.{u} → Prop) :
    CARD_1.card (AXIOMS.sep (RELAT_1.rng (TREAL_1.mkGraph X F))
      (fun y => ∃ w, w ∈ A ∧ w ∈ X ∧ P w ∧ y = F w)) ⊆ CARD_1.card X := by
  let f := TREAL_1.mkGraph X F
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda X F)
  have hffun : FUNCT_1.isFunction f := hspec.1
  have hdom : RELAT_1.dom f = X := hspec.2.1
  have hsub : AXIOMS.sep (RELAT_1.rng f) (fun y => ∃ w, w ∈ A ∧ w ∈ X ∧ P w ∧ y = F w) ⊆ RELAT_1.rng f :=
    fun y hy => ((AXIOMS.sep_iff _ _ y).mp hy).1
  exact (CARD_1.th12 _ X).mpr ⟨f, hffun, hdom, hsub⟩

/-- Mizar BORSUK_2:1: pasting lemma for compact subspaces T1, T2 of a T_2 space T covering T. -/
theorem th1 {T T1 T2 S : PRE_TOPC.TopStruct.{u}} {f g : TarskiSet.{u}}
    (hT : PRE_TOPC.isTopSpace T) (_hS : PRE_TOPC.isTopSpace S)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (_hT1ne : T1.carrier ≠ (∅ : TarskiSet.{u}))
    (_hT2ne : T2.carrier ≠ (∅ : TarskiSet.{u})) (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hT1sub : PRE_TOPC.isSubSpace T1 T) (hT2sub : PRE_TOPC.isSubSpace T2 T)
    (hcov : T1.carrier ∪ T2.carrier = T.carrier)
    (hT1comp : COMPTS_1.isCompact T1) (hT2comp : COMPTS_1.isCompact T2)
    (hT2 : PRE_TOPC.isT2 T)
    (hf : FUNCT_2.isFunctionOf f T1.carrier S.carrier)
    (hg : FUNCT_2.isFunctionOf g T2.carrier S.carrier)
    (hfc : PRE_TOPC.isContinuous T1 S f) (hgc : PRE_TOPC.isContinuous T2 S g)
    (hagree : ∀ p, p ∈ T1.carrier ∩ T2.carrier → FUNCT_1.apply f p = FUNCT_1.apply g p) :
    ∃ h, FUNCT_2.isFunctionOf h T.carrier S.carrier ∧
      h = FUNCT_4.override f g ∧ PRE_TOPC.isContinuous T S h := by
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hgfun := FUNCT_2.functionOf_isFunction hg
  have hdomf : RELAT_1.dom f = T1.carrier := FUNCT_2.functionOf_dom_eq hf hSne
  have hdomg : RELAT_1.dom g = T2.carrier := FUNCT_2.functionOf_dom_eq hg hSne
  let h := FUNCT_4.override f g
  have hhfun : FUNCT_1.isFunction h := FUNCT_4.override_isFunction f g
  have hdomh : RELAT_1.dom h = T.carrier := by
    rw [FUNCT_4.override_dom f g, hdomf, hdomg, hcov]
  have hval_T1 : ∀ x, x ∈ T1.carrier → FUNCT_1.apply h x = FUNCT_1.apply f x := by
    intro x hx1
    by_cases hx2 : x ∈ T2.carrier
    · rw [FUNCT_4.th13 (hdomg.symm ▸ hx2)]
      exact (hagree x ((XBOOLE_0.def4 T1.carrier T2.carrier x).mpr ⟨hx1, hx2⟩)).symm
    · exact FUNCT_4.th11 (hdomg.symm ▸ hx2)
  have hval_T2 : ∀ x, x ∈ T2.carrier → FUNCT_1.apply h x = FUNCT_1.apply g x :=
    fun x hx2 => FUNCT_4.th13 (hdomg.symm ▸ hx2)
  have hhfn : FUNCT_2.isFunctionOf h T.carrier S.carrier := by
    refine FUNCT_2.functionOf_of hhfun hdomh fun y hy => ?_
    rcases (FUNCT_1.def3 hhfun.2).mp hy with ⟨x, hxdom, rfl⟩
    rw [hdomh, ← hcov] at hxdom
    rcases (XBOOLE_0.def3 T1.carrier T2.carrier x).mp hxdom with hx1 | hx2
    · rw [hval_T1 x hx1]; exact FUNCT_2.th5 hf hSne hx1
    · rw [hval_T2 x hx2]; exact FUNCT_2.th5 hg hSne hx2
  have hT1cl : PRE_TOPC.isClosed T T1.carrier := by
    have hc : COMPTS_1.isCompactSubset T T1.carrier :=
      (COMPTS_1.th3 hT1sub.1).mpr (TOPMETR.subspace_eq_restrictTop hT1sub rfl ▸ hT1comp)
    exact COMPTS_1.th7 hTne hT hT2 hT1sub.1 hc
  have hT2cl : PRE_TOPC.isClosed T T2.carrier := by
    have hc : COMPTS_1.isCompactSubset T T2.carrier :=
      (COMPTS_1.th3 hT2sub.1).mpr (TOPMETR.subspace_eq_restrictTop hT2sub rfl ▸ hT2comp)
    exact COMPTS_1.th7 hTne hT hT2 hT2sub.1 hc
  have hhcont : PRE_TOPC.isContinuous T S h := by
    intro P hPS hPcl
    have hfinv_sub : RELAT_1.invimage f P ⊆ T1.carrier := by
      intro x hx; rw [← hdomf]; exact ((FUNCT_1.def7 hffun.2).mp hx).1
    have hginv_sub : RELAT_1.invimage g P ⊆ T2.carrier := by
      intro x hx; rw [← hdomg]; exact ((FUNCT_1.def7 hgfun.2).mp hx).1
    have hfinv_clT : PRE_TOPC.isClosed T (RELAT_1.invimage f P) := by
      rcases (PRE_TOPC.th13 hT1sub hfinv_sub).mp (hfc P hPS hPcl) with ⟨Q, _hQT, hQcl, hQeq⟩
      rw [← hQeq]; exact TOPS_1.th8 hT hQcl hT1cl
    have hginv_clT : PRE_TOPC.isClosed T (RELAT_1.invimage g P) := by
      rcases (PRE_TOPC.th13 hT2sub hginv_sub).mp (hgc P hPS hPcl) with ⟨Q, _hQT, hQcl, hQeq⟩
      rw [← hQeq]; exact TOPS_1.th8 hT hQcl hT2cl
    have heq : RELAT_1.invimage h P = RELAT_1.invimage f P ∪ RELAT_1.invimage g P := by
      apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.def3, FUNCT_1.def7 hhfun.2, FUNCT_1.def7 hffun.2, FUNCT_1.def7 hgfun.2, hdomh, hdomf, hdomg]
      constructor
      · rintro ⟨hxT, hhxP⟩
        rw [← hcov] at hxT
        rcases (XBOOLE_0.def3 T1.carrier T2.carrier x).mp hxT with hx1 | hx2
        · left; refine ⟨hx1, ?_⟩; rwa [← hval_T1 x hx1]
        · right; refine ⟨hx2, ?_⟩; rwa [← hval_T2 x hx2]
      · rintro (⟨hx1, hfxP⟩ | ⟨hx2, hgxP⟩)
        · refine ⟨hT1sub.1 x hx1, ?_⟩; rwa [hval_T1 x hx1]
        · refine ⟨hT2sub.1 x hx2, ?_⟩; rwa [hval_T2 x hx2]
    rw [heq]
    exact TOPS_1.th9 hT hfinv_clT hginv_clT
  exact ⟨h, hhfn, rfl, hhcont⟩

/-- Registration: id T is open and continuous. -/
theorem id_isOpenMap (T : PRE_TOPC.TopStruct.{u}) :
    T_0TOPSP.isOpenMap T T (RELAT_1.id T.carrier) := by
  intro A hA hAop
  have heq : RELAT_1.image (RELAT_1.id T.carrier) A = A := by
    apply TARSKI.extensionality; intro y
    rw [FUNCT_1.def6 (FUNCT_1.id_isFunction T.carrier).2]
    constructor
    · rintro ⟨x, hxdom, hxA, rfl⟩
      rw [(RELAT_1.th45 (X := T.carrier)).1] at hxdom
      rw [FUNCT_1.th18 hxdom]; exact hxA
    · intro hyA
      exact ⟨y, (RELAT_1.th45 (X := T.carrier)).1.symm ▸ hA y hyA, hyA, (FUNCT_1.th18 (hA y hyA)).symm⟩
  rw [heq]; exact hAop

theorem id_isContinuous (T : PRE_TOPC.TopStruct.{u}) :
    PRE_TOPC.isContinuous T T (RELAT_1.id T.carrier) := by
  intro P hP hPcl
  have heq : RELAT_1.invimage (RELAT_1.id T.carrier) P = P := by
    apply TARSKI.extensionality; intro x
    rw [FUNCT_1.def7 (FUNCT_1.id_isFunction T.carrier).2, (RELAT_1.th45 (X := T.carrier)).1]
    constructor
    · rintro ⟨hxT, hixP⟩; rw [FUNCT_1.th18 hxT] at hixP; exact hixP
    · intro hxP; exact ⟨hP x hxP, by rw [FUNCT_1.th18 (hP x hxP)]; exact hxP⟩
  rw [heq]; exact hPcl

/-- Registration: existence of a continuous one-to-one Function of T, T. -/
theorem continuous_oneToOne_exists (T : PRE_TOPC.TopStruct.{u}) :
    ∃ f, FUNCT_2.isFunctionOf f T.carrier T.carrier ∧
      PRE_TOPC.isContinuous T T f ∧ FUNCT_1.isOneToOne f :=
  ⟨RELAT_1.id T.carrier,
   FUNCT_2.functionOf_of (FUNCT_1.id_isFunction T.carrier)
     (RELAT_1.th45 (X := T.carrier)).1 (fun _ h => (RELAT_1.th45 (X := T.carrier)).2 ▸ h),
   id_isContinuous T,
   FUNCT_1.id_isOneToOne T.carrier⟩

/-- Mizar BORSUK_2:2: if f : S → T is a homeomorphism, then f" is an open map. -/
theorem th2 {S T : PRE_TOPC.TopStruct.{u}} {f : TarskiSet.{u}}
    (_hS : PRE_TOPC.isTopSpace S) (_hT : PRE_TOPC.isTopSpace T)
    (_hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : TOPS_2.isHomeomorphism S T f) :
    T_0TOPSP.isOpenMap T S (FUNCT_1.inv f) := by
  rcases hf with ⟨hfn, hdom, _hrng, hinj, hcont, _⟩
  intro A hAT hAop
  rw [← TOPS_2.th55 hfn hinj]
  have hAcl : PRE_TOPC.isClosed T (PRE_TOPC.compl T.toOneSorted A) := (TOPS_1.th4 hAT).mp hAop
  have hinvcl : PRE_TOPC.isClosed S (RELAT_1.invimage f (PRE_TOPC.compl T.toOneSorted A)) :=
    hcont _ (fun z hz => ((XBOOLE_0.sdiffSet_iff _ _ z).mp hz).1) hAcl
  have hffun := FUNCT_2.functionOf_isFunction hfn
  have heq : RELAT_1.invimage f A =
      PRE_TOPC.compl S.toOneSorted (RELAT_1.invimage f (PRE_TOPC.compl T.toOneSorted A)) := by
    apply TARSKI.extensionality; intro x
    unfold PRE_TOPC.compl STRUCT_0.wholeSubset
    rw [XBOOLE_0.sdiffSet_iff, FUNCT_1.def7 hffun.2, FUNCT_1.def7 hffun.2, hdom]
    constructor
    · rintro ⟨hxS, hfxA⟩
      exact ⟨hxS, fun h => ((XBOOLE_0.sdiffSet_iff _ _ _).mp h.2).2 hfxA⟩
    · rintro ⟨hxS, hnot⟩
      exact ⟨hxS, Classical.byContradiction fun hnotA =>
        hnot ⟨hxS, (XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨FUNCT_2.th5 hfn hTne hxS, hnotA⟩⟩⟩
  rw [heq]; exact hinvcl

/-! ## Section 2: Paths and Pathwise Connected Spaces (Th3, Def1–Def4, Registrations) -/

private theorem const_isContinuous {X T : PRE_TOPC.TopStruct.{u}} {a : TarskiSet.{u}}
    (hX : PRE_TOPC.isTopSpace X) (ha : a ∈ T.carrier) :
    PRE_TOPC.isContinuous X T (FUNCOP_1.mapsTo X.carrier a) := by
  have hfn : FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo X.carrier a) X.carrier T.carrier := by
    refine FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction X.carrier a) ((FUNCOP_1.th13 X.carrier a).1) ?_
    intro y hy
    rcases (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction X.carrier a).2).mp hy with ⟨x, hxdom, rfl⟩
    rw [(FUNCOP_1.th13 _ a).1] at hxdom
    rw [FUNCOP_1.th7 hxdom]; exact ha
  intro P _hP _hPcl
  have hffun := FUNCT_2.functionOf_isFunction hfn
  by_cases haP : a ∈ P
  · have heq : RELAT_1.invimage (FUNCOP_1.mapsTo X.carrier a) P = X.carrier := by
      apply TARSKI.extensionality; intro x
      rw [FUNCT_1.def7 hffun.2, (FUNCOP_1.th13 _ a).1]
      exact ⟨fun h => h.1, fun hx => ⟨hx, by rw [FUNCOP_1.th7 hx]; exact haP⟩⟩
    rw [heq]
    show PRE_TOPC.isOpen X (PRE_TOPC.compl X.toOneSorted X.carrier)
    have h0 : PRE_TOPC.compl X.toOneSorted X.carrier = ∅ :=
      XBOOLE_0.empty_eq fun ⟨x, hx⟩ => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).2 ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1
    rw [h0]; exact PRE_TOPC.th1 hX
  · have heq : RELAT_1.invimage (FUNCOP_1.mapsTo X.carrier a) P = (∅ : TarskiSet.{u}) := by
      apply XBOOLE_0.empty_eq; rintro ⟨x, hx⟩
      rw [FUNCT_1.def7 hffun.2, (FUNCOP_1.th13 _ a).1] at hx
      rw [FUNCOP_1.th7 hx.1] at hx; exact haP hx.2
    rw [heq]
    show PRE_TOPC.isOpen X (PRE_TOPC.compl X.toOneSorted ∅)
    have h0 : PRE_TOPC.compl X.toOneSorted ∅ = X.carrier := by
      apply TARSKI.extensionality; intro x; unfold PRE_TOPC.compl STRUCT_0.wholeSubset
      rw [XBOOLE_0.sdiffSet_iff]; exact ⟨fun h => h.1, fun hx => ⟨hx, not_mem_empty x⟩⟩
    rw [h0]; exact hX.1

/-- Mizar BORSUK_2:3 (Th3): constant continuous path from a to a. -/
theorem th3 {T : PRE_TOPC.TopStruct.{u}} {a : TarskiSet.{u}}
    (_hT : PRE_TOPC.isTopSpace T) (ha : a ∈ T.carrier) :
    ∃ f, FUNCT_2.isFunctionOf f BORSUK_1.I01.{u}.carrier T.carrier ∧
      PRE_TOPC.isContinuous BORSUK_1.I01 T f ∧
      FUNCT_1.apply f (∅ : TarskiSet.{u}) = a ∧
      FUNCT_1.apply f FUNCT_3.one = a := by
  let f := FUNCOP_1.mapsTo BORSUK_1.I01.{u}.carrier a
  refine ⟨f, ?_, const_isContinuous BORSUK_1.I01_isTopSpace ha,
    FUNCOP_1.th7 BORSUK_1.zero01_mem_I01, FUNCOP_1.th7 BORSUK_1.one01_mem_I01⟩
  refine FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction _ a) ((FUNCOP_1.th13 _ a).1) ?_
  intro y hy
  rcases (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction _ a).2).mp hy with ⟨x, hxdom, rfl⟩
  rw [(FUNCOP_1.th13 _ a).1] at hxdom
  rw [FUNCOP_1.th7 hxdom]; exact ha

/-- Mizar BORSUK_2:def 1: a, b are_connected in T. -/
def areConnected (T : PRE_TOPC.TopStruct.{u}) (a b : TarskiSet.{u}) : Prop :=
  ∃ f, FUNCT_2.isFunctionOf f BORSUK_1.I01.{u}.carrier T.carrier ∧
    PRE_TOPC.isContinuous BORSUK_1.I01 T f ∧
    FUNCT_1.apply f (∅ : TarskiSet.{u}) = a ∧
    FUNCT_1.apply f FUNCT_3.one = b

/-- Reflexivity of are_connected. -/
theorem areConnected_refl {T : PRE_TOPC.TopStruct.{u}} {a : TarskiSet.{u}}
    (hT : PRE_TOPC.isTopSpace T) (ha : a ∈ T.carrier) :
    areConnected T a a :=
  th3 hT ha

/-- Mizar BORSUK_2:def 2 & def 4: Path of a, b in T. -/
def isPath (T : PRE_TOPC.TopStruct.{u}) (a b f : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf f BORSUK_1.I01.{u}.carrier T.carrier ∧
  PRE_TOPC.isContinuous BORSUK_1.I01 T f ∧
  FUNCT_1.apply f (∅ : TarskiSet.{u}) = a ∧
  FUNCT_1.apply f FUNCT_3.one = b

/-- Mizar BORSUK_2:def 3: T is pathwise_connected. -/
def isPathwiseConnected (T : PRE_TOPC.TopStruct.{u}) : Prop :=
  ∀ a b, a ∈ T.carrier → b ∈ T.carrier → areConnected T a b

/-- Registration: pathwise_connected → connected for nonempty TopSpace. -/
theorem pathwiseConnected_isConnected {T : PRE_TOPC.TopStruct.{u}}
    (hT : PRE_TOPC.isTopSpace T) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hpath : isPathwiseConnected T) :
    CONNSP_1.isConnectedSpace T := by
  refine (CONNSP_1.th10 hT).mpr ?_
  intro A B hA hB hpart hAne hBne hAcl hBcl hdisj
  have hexA : ∃ a, a ∈ A := Classical.byContradiction fun h =>
    hAne (XBOOLE_0.empty_eq fun ⟨x, hx⟩ => h ⟨x, hx⟩)
  have hexB : ∃ b, b ∈ B := Classical.byContradiction fun h =>
    hBne (XBOOLE_0.empty_eq fun ⟨x, hx⟩ => h ⟨x, hx⟩)
  rcases hexA with ⟨a, haA⟩
  rcases hexB with ⟨b, hbB⟩
  rcases hpath a b (hA a haA) (hB b hbB) with ⟨f, hfn, hfc, hf0, hf1⟩
  have hffun := FUNCT_2.functionOf_isFunction hfn
  have hdomf := FUNCT_2.functionOf_dom_eq hfn hTne
  let A' := RELAT_1.invimage f A
  let B' := RELAT_1.invimage f B
  have hA'sub : A' ⊆ BORSUK_1.I01.{u}.carrier := fun x hx => by
    rw [← hdomf]; exact ((FUNCT_1.def7 hffun.2).mp hx).1
  have hB'sub : B' ⊆ BORSUK_1.I01.{u}.carrier := fun x hx => by
    rw [← hdomf]; exact ((FUNCT_1.def7 hffun.2).mp hx).1
  have hpart' : BORSUK_1.I01.{u}.carrier = A' ∪ B' := by
    apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def3]
    constructor
    · intro hxI
      have hfx : FUNCT_1.apply f x ∈ T.carrier := FUNCT_2.th5 hfn hTne hxI
      rw [hpart] at hfx
      rcases (XBOOLE_0.def3 A B _).mp hfx with h | h
      · exact Or.inl ((FUNCT_1.def7 hffun.2).mpr ⟨hdomf.symm ▸ hxI, h⟩)
      · exact Or.inr ((FUNCT_1.def7 hffun.2).mpr ⟨hdomf.symm ▸ hxI, h⟩)
    · rintro (h | h)
      · exact hA'sub x h
      · exact hB'sub x h
  have h0A' : (∅ : TarskiSet.{u}) ∈ A' :=
    (FUNCT_1.def7 hffun.2).mpr ⟨hdomf.symm ▸ BORSUK_1.zero01_mem_I01, hf0.symm ▸ haA⟩
  have h1B' : (FUNCT_3.one : TarskiSet.{u}) ∈ B' :=
    (FUNCT_1.def7 hffun.2).mpr ⟨hdomf.symm ▸ BORSUK_1.one01_mem_I01, hf1.symm ▸ hbB⟩
  have hA'ne : A' ≠ ∅ := fun h => not_mem_empty ∅ (h ▸ h0A')
  have hB'ne : B' ≠ ∅ := fun h => not_mem_empty FUNCT_3.one (h ▸ h1B')
  have hdisj' : XBOOLE_0.misses A' B' := by
    apply XBOOLE_0.empty_eq; rintro ⟨x, hx⟩
    rcases (XBOOLE_0.def4 A' B' x).mp hx with ⟨h1, h2⟩
    exact not_mem_empty _ (hdisj ▸ (XBOOLE_0.def4 A B _).mpr
      ⟨((FUNCT_1.def7 hffun.2).mp h1).2, ((FUNCT_1.def7 hffun.2).mp h2).2⟩)
  exact ((CONNSP_1.th10 BORSUK_1.I01_isTopSpace).mp TREAL_1.th19) A' B'
    hA'sub hB'sub hpart' hA'ne hB'ne (hfc A hA hAcl) (hfc B hB hBcl) hdisj'

/-! ## Section 3: Basic Operations on Paths (Def5, Th5–Th6, Def6, Th7) -/

/-- Mizar BORSUK_2:def 5: path concatenation P + Q on I[01]. -/
noncomputable def pathAdd (P Q : TarskiSet.{u}) : TarskiSet.{u} :=
  TREAL_1.mkGraph BORSUK_1.I01.{u}.carrier (fun t =>
    @ite _ (t ≤ᵉ ((FUNCT_3.one : TarskiSet.{u}) /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one)))
      (Classical.propDecidable _)
      (FUNCT_1.apply P (((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t))
      (FUNCT_1.apply Q (((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t -ᶜ FUNCT_3.one)))

/-- Spec of Def5 for t ≤ 1/2. -/
theorem pathAdd_left {P Q t : TarskiSet.{u}}
    (ht : t ∈ BORSUK_1.I01.{u}.carrier)
    (hle : t ≤ᵉ ((FUNCT_3.one : TarskiSet.{u}) /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one))) :
    FUNCT_1.apply (pathAdd P Q) t =
      FUNCT_1.apply P (((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda BORSUK_1.I01.{u}.carrier (fun t =>
    @ite _ (t ≤ᵉ ((FUNCT_3.one : TarskiSet.{u}) /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one)))
      (Classical.propDecidable _)
      (FUNCT_1.apply P (((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t))
      (FUNCT_1.apply Q (((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t -ᶜ FUNCT_3.one))))
  rw [pathAdd, TREAL_1.mkGraph, hspec.2.2 t ht, ite_eq_left hle]

/-- Spec of Def5 for 1/2 ≤ t when P.1 = Q.0. -/
theorem pathAdd_right {P Q t : TarskiSet.{u}}
    (ht : t ∈ BORSUK_1.I01.{u}.carrier)
    (hge : ((FUNCT_3.one : TarskiSet.{u}) /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one)) ≤ᵉ t)
    (hmatch : FUNCT_1.apply P FUNCT_3.one = FUNCT_1.apply Q (∅ : TarskiSet.{u})) :
    FUNCT_1.apply (pathAdd P Q) t =
      FUNCT_1.apply Q (((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t -ᶜ FUNCT_3.one) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda BORSUK_1.I01.{u}.carrier (fun t =>
    @ite _ (t ≤ᵉ ((FUNCT_3.one : TarskiSet.{u}) /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one)))
      (Classical.propDecidable _)
      (FUNCT_1.apply P (((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t))
      (FUNCT_1.apply Q (((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t -ᶜ FUNCT_3.one))))
  rw [pathAdd, TREAL_1.mkGraph, hspec.2.2 t ht]
  by_cases hle : t ≤ᵉ ((FUNCT_3.one : TarskiSet.{u}) /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one))
  · rw [ite_eq_left hle]
    have htR : XREAL_0.isReal t := BORSUK_1.unitInterval_subset_REAL t ht
    have hteq : t = (FUNCT_3.one : TarskiSet.{u}) /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) :=
      XXREAL_0.th1 (realE htR) (realE half_isReal) hle hge
    rw [hteq, two_mul_half, XCMPLX_1.th14 (realC RFUNCT_3.one_isReal)]
    exact hmatch
  · rw [ite_eq_right hle]

/-- Mizar BORSUK_2:def 6: reversed path -P on I[01], sending t ↦ P.(1 - t). -/
noncomputable def pathRev (P : TarskiSet.{u}) : TarskiSet.{u} :=
  TREAL_1.mkGraph BORSUK_1.I01.{u}.carrier (fun t => FUNCT_1.apply P ((FUNCT_3.one : TarskiSet.{u}) -ᶜ t))

theorem pathRev_apply {P t : TarskiSet.{u}} (ht : t ∈ BORSUK_1.I01.{u}.carrier) :
    FUNCT_1.apply (pathRev P) t = FUNCT_1.apply P ((FUNCT_3.one : TarskiSet.{u}) -ᶜ t) :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda BORSUK_1.I01.{u}.carrier
    (fun t => FUNCT_1.apply P ((FUNCT_3.one : TarskiSet.{u}) -ᶜ t)))).2.2 t ht

/-- Mizar BORSUK_2:5: a constant Path of a, a equals I[01] --> a. -/
theorem th5 {T : PRE_TOPC.TopStruct.{u}} {a P : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hP : isPath T a a P) (hconst : FUNCT_1.isConstant P) :
    P = FUNCOP_1.mapsTo BORSUK_1.I01.{u}.carrier a := by
  have hPfun := FUNCT_2.functionOf_isFunction hP.1
  have hdomP := FUNCT_2.functionOf_dom_eq hP.1 hTne
  refine FUNCT_1.th2 hPfun (FUNCOP_1.mapsTo_isFunction _ a) (hdomP.trans ((FUNCOP_1.th13 _ a).1).symm) ?_
  intro t ht
  rw [hdomP] at ht
  rw [FUNCOP_1.th7 ht]
  rw [hconst t ∅ (hdomP.symm ▸ ht) (hdomP.symm ▸ BORSUK_1.zero01_mem_I01), hP.2.2.1]

/-- Mizar BORSUK_2:6 (Th6): for a constant Path P of a, a, P + P = P. -/
theorem th6 {T : PRE_TOPC.TopStruct.{u}} {a P : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hP : isPath T a a P) (hconst : FUNCT_1.isConstant P) :
    pathAdd P P = P := by
  have hPeq := th5 hTne hP hconst
  have hPfun := FUNCT_2.functionOf_isFunction hP.1
  have hdomP := FUNCT_2.functionOf_dom_eq hP.1 hTne
  have hadd_spec := Classical.choose_spec (FUNCT_1.sch_Lambda BORSUK_1.I01.{u}.carrier (fun t =>
    @ite _ (t ≤ᵉ ((FUNCT_3.one : TarskiSet.{u}) /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one)))
      (Classical.propDecidable _)
      (FUNCT_1.apply P (((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t))
      (FUNCT_1.apply P (((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t -ᶜ FUNCT_3.one))))
  refine FUNCT_1.th2 hadd_spec.1 hPfun (hadd_spec.2.1.trans hdomP.symm) ?_
  intro t ht
  have ht : t ∈ BORSUK_1.I01.{u}.carrier := hadd_spec.2.1 ▸ ht
  have htR : XREAL_0.isReal t := BORSUK_1.unitInterval_subset_REAL t ht
  rcases (mem_I01_iff htR).mpr ht with ⟨h0t, ht1⟩
  have hPt : FUNCT_1.apply P t = a := by rw [hPeq]; exact FUNCOP_1.th7 ht
  rw [hPt]
  rcases XXREAL_0.le_connected (realE htR) (realE half_isReal) with hle | hge
  · rw [pathAdd_left ht hle, hPeq]
    have h2tR : XREAL_0.isReal (((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t) :=
      XREAL_0.mul_isReal two_isReal htR
    have h0_2t : (∅ : TarskiSet.{u}) ≤ᵉ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t :=
      XREAL_1.th127 two_isReal htR zero_lt_two.1 h0t
    have h2t_1 : ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t ≤ᵉ FUNCT_3.one := by
      have h := XREAL_1.th64 htR half_isReal two_isReal hle zero_lt_two.1
      rw [XCMPLX_0.mul_comm (realC htR) (realC two_isReal),
          XCMPLX_0.mul_comm (realC half_isReal) (realC two_isReal), two_mul_half] at h
      exact h
    exact FUNCOP_1.th7 ((mem_I01_iff h2tR).mp ⟨h0_2t, h2t_1⟩)
  · rw [pathAdd_right ht hge (hP.2.2.2.trans hP.2.2.1.symm), hPeq]
    have h2tR : XREAL_0.isReal (((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t) :=
      XREAL_0.mul_isReal two_isReal htR
    have h2t1R : XREAL_0.isReal (((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t -ᶜ FUNCT_3.one) :=
      XREAL_0.sub_isReal h2tR RFUNCT_3.one_isReal
    have h1_2t : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t := by
      have h := XREAL_1.th64 half_isReal htR two_isReal hge zero_lt_two.1
      rw [XCMPLX_0.mul_comm (realC half_isReal) (realC two_isReal),
          XCMPLX_0.mul_comm (realC htR) (realC two_isReal), two_mul_half] at h
      exact h
    have h2t_2 : ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t ≤ᵉ
        ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) := by
      have h := XREAL_1.th64 htR RFUNCT_3.one_isReal two_isReal ht1 zero_lt_two.1
      rw [XCMPLX_0.mul_comm (realC htR) (realC two_isReal),
          XCMPLX_0.mul_comm (realC RFUNCT_3.one_isReal) (realC two_isReal),
          mul_one_c (realC two_isReal)] at h
      exact h
    have h0_2t1 : (∅ : TarskiSet.{u}) ≤ᵉ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t -ᶜ FUNCT_3.one :=
      XREAL_1.th48 RFUNCT_3.one_isReal h2tR h1_2t
    have h2t1_1 : ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t -ᶜ FUNCT_3.one ≤ᵉ FUNCT_3.one := by
      have h := (XREAL_1.th9 h2tR two_isReal RFUNCT_3.one_isReal).mp h2t_2
      rw [← XCMPLX_1.th26 (realC RFUNCT_3.one_isReal) (realC RFUNCT_3.one_isReal)] at h
      exact h
    exact FUNCOP_1.th7 ((mem_I01_iff h2t1R).mp ⟨h0_2t1, h2t1_1⟩)

/-- Mizar BORSUK_2:7 (Th7): for a constant Path P of a, a, -P = P. -/
theorem th7 {T : PRE_TOPC.TopStruct.{u}} {a P : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hP : isPath T a a P) (hconst : FUNCT_1.isConstant P) :
    pathRev P = P := by
  have hPeq := th5 hTne hP hconst
  have hPfun := FUNCT_2.functionOf_isFunction hP.1
  have hdomP := FUNCT_2.functionOf_dom_eq hP.1 hTne
  have hrev_spec := Classical.choose_spec (FUNCT_1.sch_Lambda BORSUK_1.I01.{u}.carrier
    (fun t => FUNCT_1.apply P ((FUNCT_3.one : TarskiSet.{u}) -ᶜ t)))
  refine FUNCT_1.th2 hrev_spec.1 hPfun (hrev_spec.2.1.trans hdomP.symm) ?_
  intro t ht
  have ht : t ∈ BORSUK_1.I01.{u}.carrier := hrev_spec.2.1 ▸ ht
  have htR : XREAL_0.isReal t := BORSUK_1.unitInterval_subset_REAL t ht
  rcases (mem_I01_iff htR).mpr ht with ⟨h0t, ht1⟩
  rw [pathRev_apply ht, hPeq, FUNCOP_1.th7 ht]
  have h1tR := XREAL_0.sub_isReal RFUNCT_3.one_isReal htR
  have h0_1t : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one : TarskiSet.{u}) -ᶜ t :=
    XREAL_1.th48 htR RFUNCT_3.one_isReal ht1
  have h1t_1 : (FUNCT_3.one : TarskiSet.{u}) -ᶜ t ≤ᵉ FUNCT_3.one := by
    have h := (XREAL_1.th10 RFUNCT_3.zero_isReal htR RFUNCT_3.one_isReal).mp h0t
    rw [sub_zero_c (realC RFUNCT_3.one_isReal)] at h
    exact h
  exact FUNCOP_1.th7 ((mem_I01_iff h1tR).mp ⟨h0_1t, h1t_1⟩)


private theorem zero_mem_I01 : (∅ : TarskiSet.{u}) ∈ BORSUK_1.I01.{u}.carrier := BORSUK_1.zero01_mem_I01
private theorem one_mem_I01 : (FUNCT_3.one : TarskiSet.{u}) ∈ BORSUK_1.I01.{u}.carrier := BORSUK_1.one01_mem_I01

private theorem mul_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a *ᶜ ∅ = ∅ := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  rw [XCMPLX_0.lm1, XCMPLX_0.mul_mkComplex hr hs RFUNCT_3.zero_isReal RFUNCT_3.zero_isReal,
      ARYTM_0.th12 hr RFUNCT_3.zero_isReal rfl, ARYTM_0.th12 hs RFUNCT_3.zero_isReal rfl,
      ARYTM_0.opp_zero, ARYTM_0.th11 RFUNCT_3.zero_isReal RFUNCT_3.zero_isReal rfl]

/-! ## Section 4: Products of Topological Spaces, Compactness/T_2 of I[01], and Homotopy (Th8–Th15, Def7–Def8) -/

/-- Helper: composition of continuous maps is continuous. -/
private theorem comp_isContinuous {X Y Z : PRE_TOPC.TopStruct.{u}} {f g : TarskiSet.{u}}
    (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    (_hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hg : FUNCT_2.isFunctionOf g Y.carrier Z.carrier)
    (hfc : PRE_TOPC.isContinuous X Y f) (hgc : PRE_TOPC.isContinuous Y Z g) :
    PRE_TOPC.isContinuous X Z (RELAT_1.comp f g) := by
  intro Q hQ hQcl
  rw [RELAT_1.th146]
  have hinvsub : RELAT_1.invimage g Q ⊆ Y.carrier := by
    intro y hy
    rw [← FUNCT_2.functionOf_dom_eq hg hZne]
    exact ((FUNCT_1.def7 (FUNCT_2.functionOf_isFunction hg).2).mp hy).1
  exact hfc (RELAT_1.invimage g Q) hinvsub (hgc Q hQ hQcl)

/-- Helper: open-set characterization of continuity. -/
private theorem continuous_iff_open {X Y : PRE_TOPC.TopStruct.{u}} {f : TarskiSet.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier) :
    PRE_TOPC.isContinuous X Y f ↔
      ∀ U, U ⊆ Y.carrier → PRE_TOPC.isOpen Y U → PRE_TOPC.isOpen X (RELAT_1.invimage f U) := by
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hdomf := FUNCT_2.functionOf_dom_eq hf hYne
  have hcompl : ∀ A, RELAT_1.invimage f (PRE_TOPC.compl Y.toOneSorted A) =
      PRE_TOPC.compl X.toOneSorted (RELAT_1.invimage f A) := by
    intro A; apply TARSKI.extensionality; intro x
    unfold PRE_TOPC.compl STRUCT_0.wholeSubset
    rw [XBOOLE_0.sdiffSet_iff, FUNCT_1.def7 hffun.2, FUNCT_1.def7 hffun.2, hdomf]
    constructor
    · rintro ⟨hxX, hfx⟩
      exact ⟨hxX, fun h => ((XBOOLE_0.sdiffSet_iff _ _ _).mp hfx).2 h.2⟩
    · rintro ⟨hxX, hnot⟩
      exact ⟨hxX, (XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨FUNCT_2.th5 hf hYne hxX, fun h => hnot ⟨hxX, h⟩⟩⟩
  constructor
  · intro hcont U hUY hUop
    have hUcl : PRE_TOPC.isClosed Y (PRE_TOPC.compl Y.toOneSorted U) := (TOPS_1.th4 hUY).mp hUop
    have hinvcl : PRE_TOPC.isClosed X (RELAT_1.invimage f (PRE_TOPC.compl Y.toOneSorted U)) :=
      hcont _ (fun z hz => ((XBOOLE_0.sdiffSet_iff _ _ z).mp hz).1) hUcl
    rw [hcompl U] at hinvcl
    have hinvsub : RELAT_1.invimage f U ⊆ X.carrier := fun x hx => by
      rw [← hdomf]; exact ((FUNCT_1.def7 hffun.2).mp hx).1
    exact (TOPS_1.th4 hinvsub).mpr hinvcl
  · intro hop P hPY hPcl
    have hPop : PRE_TOPC.isOpen Y (PRE_TOPC.compl Y.toOneSorted P) := hPcl
    have hinvop : PRE_TOPC.isOpen X (RELAT_1.invimage f (PRE_TOPC.compl Y.toOneSorted P)) :=
      hop _ (fun z hz => ((XBOOLE_0.sdiffSet_iff _ _ z).mp hz).1) hPop
    rw [hcompl P] at hinvop
    exact hinvop

/-- Registration: I[01] is compact and T_2. -/
theorem I01_isCompact : COMPTS_1.isCompact BORSUK_1.I01.{u} := by
  rw [← TOPMETR.th20]
  exact HEINE.th4 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8

theorem I01_isT2 : PRE_TOPC.isT2 BORSUK_1.I01.{u} := by
  rw [← TOPMETR.th20]
  exact PCOMPS_1.th34 (TOPMETR.closedInt_ne_empty RFUNCT_3.zero_isReal XREAL_0.lm8)
    (TOPMETR.metrSub_isMetrSpace (RCOMP_1.closedInt_subset_REAL RFUNCT_3.zero_isReal RFUNCT_3.one_isReal)
      (TOPMETR.closedInt_ne_empty RFUNCT_3.zero_isReal XREAL_0.lm8) METRIC_1.RealSpace_isMetrSpace.{u}.2)

/-- Mizar BORSUK_2:def 6 coherence: -P is a Path of b, a when P is a Path of a, b. -/
theorem pathRev_isPath {T : PRE_TOPC.TopStruct.{u}} {a b P : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hP : isPath T a b P) :
    isPath T b a (pathRev P) := by
  have hI0 := TOPMETR.th20.{u}
  let L := TREAL_1.L01 (TREAL_1.rightEnd (∅ : TarskiSet.{u}) FUNCT_3.one)
    (TREAL_1.leftEnd (∅ : TarskiSet.{u}) FUNCT_3.one)
  have hLfn : FUNCT_2.isFunctionOf L BORSUK_1.I01.{u}.carrier BORSUK_1.I01.{u}.carrier :=
    hI0 ▸ TREAL_1.L01_isFunctionOf RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8
      (TREAL_1.rightEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
      (TREAL_1.leftEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
  have hLcont : PRE_TOPC.isContinuous BORSUK_1.I01 BORSUK_1.I01 L :=
    hI0 ▸ TREAL_1.th8 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8
      (TREAL_1.rightEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
      (TREAL_1.leftEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
  have hLval : ∀ t, t ∈ BORSUK_1.I01.{u}.carrier → FUNCT_1.apply L t = (FUNCT_3.one : TarskiSet.{u}) -ᶜ t := by
    intro t ht
    have h1 := TREAL_1.L01_apply (t1 := TREAL_1.rightEnd ∅ FUNCT_3.one) (t2 := TREAL_1.leftEnd ∅ FUNCT_3.one) (hI0 ▸ ht)
    have htC := realC (BORSUK_1.unitInterval_subset_REAL t ht)
    rw [h1]
    change ((FUNCT_3.one : TarskiSet.{u}) -ᶜ t) *ᶜ FUNCT_3.one +ᶜ t *ᶜ ∅ = (FUNCT_3.one : TarskiSet.{u}) -ᶜ t
    have h0 : t *ᶜ ∅ = ∅ := by
      obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 htC
      rw [XCMPLX_0.lm1, XCMPLX_0.mul_mkComplex hr hs RFUNCT_3.zero_isReal RFUNCT_3.zero_isReal,
          ARYTM_0.th12 hr RFUNCT_3.zero_isReal rfl, ARYTM_0.th12 hs RFUNCT_3.zero_isReal rfl,
          ARYTM_0.opp_zero, ARYTM_0.th11 RFUNCT_3.zero_isReal RFUNCT_3.zero_isReal rfl]
    rw [mul_one_c (XCMPLX_0.sub_isComplex (realC RFUNCT_3.one_isReal) htC), h0,
        add_zero_c (XCMPLX_0.sub_isComplex (realC RFUNCT_3.one_isReal) htC)]
  have hLfun := FUNCT_2.functionOf_isFunction hLfn
  have hPfun := FUNCT_2.functionOf_isFunction hP.1
  have hdomL := FUNCT_2.functionOf_dom_eq hLfn BORSUK_1.I01_nonempty
  have hdomP := FUNCT_2.functionOf_dom_eq hP.1 hTne
  have hcomp_eq : pathRev P = RELAT_1.comp L P := by
    have hrev_spec := Classical.choose_spec (FUNCT_1.sch_Lambda BORSUK_1.I01.{u}.carrier
      (fun t => FUNCT_1.apply P ((FUNCT_3.one : TarskiSet.{u}) -ᶜ t)))
    have hdomc : RELAT_1.dom (RELAT_1.comp L P) = BORSUK_1.I01.{u}.carrier := by
      apply TARSKI.extensionality; intro t
      rw [FUNCT_1.th11 hLfun.2, hdomL, hdomP]
      exact ⟨fun h => h.1, fun ht => ⟨ht, FUNCT_2.th5 hLfn BORSUK_1.I01_nonempty ht⟩⟩
    refine FUNCT_1.th2 hrev_spec.1 (FUNCT_1.comp_isFunction hLfun hPfun) (hrev_spec.2.1.trans hdomc.symm) ?_
    intro t ht
    have htI : t ∈ BORSUK_1.I01.{u}.carrier := hrev_spec.2.1 ▸ ht
    rw [pathRev_apply htI, FUNCT_1.th12 hLfun.2 hPfun.2 (hdomc.symm ▸ htI), hLval t htI]
  have hfn : FUNCT_2.isFunctionOf (pathRev P) BORSUK_1.I01.{u}.carrier T.carrier := by
    rw [hcomp_eq]
    refine FUNCT_2.functionOf_of (FUNCT_1.comp_isFunction hLfun hPfun) ?_ ?_
    · apply TARSKI.extensionality; intro t
      rw [FUNCT_1.th11 hLfun.2, hdomL, hdomP]
      exact ⟨fun h => h.1, fun ht => ⟨ht, FUNCT_2.th5 hLfn BORSUK_1.I01_nonempty ht⟩⟩
    · intro y hy
      rcases (FUNCT_1.def3 (FUNCT_1.comp_isFunction hLfun hPfun).2).mp hy with ⟨t, htdom, rfl⟩
      rw [FUNCT_1.th12 hLfun.2 hPfun.2 htdom]
      have htI : t ∈ BORSUK_1.I01.{u}.carrier := hdomL ▸ ((FUNCT_1.th11 hLfun.2).mp htdom).1
      exact FUNCT_2.th5 hP.1 hTne (FUNCT_2.th5 hLfn BORSUK_1.I01_nonempty htI)
  refine ⟨hfn, hcomp_eq.symm ▸ comp_isContinuous hTne hLfn hP.1 hLcont hP.2.1, ?_, ?_⟩
  · rw [pathRev_apply zero_mem_I01, sub_zero_c (realC RFUNCT_3.one_isReal), hP.2.2.2]
  · rw [pathRev_apply one_mem_I01, XCMPLX_1.th14 (realC RFUNCT_3.one_isReal), hP.2.2.1]

/-- Mizar BORSUK_2:15 (Th15): symmetry of are_connected. -/
theorem th15 {T : PRE_TOPC.TopStruct.{u}} {a b : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (h : areConnected T a b) :
    areConnected T b a := by
  rcases h with ⟨P, hfn, hcont, h0, h1⟩
  exact ⟨pathRev P, pathRev_isPath hTne ⟨hfn, hcont, h0, h1⟩⟩

/-- Mizar BORSUK_2:def 5 coherence & Th14: P + Q is a Path of a, c when P is a Path of a, b and Q is a Path of b, c. -/
theorem pathAdd_isPath {T : PRE_TOPC.TopStruct.{u}} {a b c P Q : TarskiSet.{u}}
    (hT : PRE_TOPC.isTopSpace T) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hP : isPath T a b P) (hQ : isPath T b c Q) :
    isPath T a c (pathAdd P Q) := by
  let half := (FUNCT_3.one : TarskiSet.{u}) /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one)
  have h0_lt_half : (∅ : TarskiSet.{u}) <ᵉ half :=
    XREAL_1.th139 RFUNCT_3.one_isReal two_isReal zero_lt_one zero_lt_two
  have hhalf_lt_1 : half <ᵉ FUNCT_3.one := by
    have h12 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one :=
      XREAL_1.th29 RFUNCT_3.one_isReal RFUNCT_3.one_isReal zero_lt_one
    have htwo_ne : ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) ≠ ∅ := fun h => zero_lt_two.2 h.symm
    have hle := XREAL_1.th72 two_isReal RFUNCT_3.one_isReal two_isReal zero_lt_two.1 h12.1
    rw [XCMPLX_1.th60 (realC two_isReal) htwo_ne] at hle
    refine ⟨hle, fun heq => h12.2 ?_⟩
    have hmul := congrArg (fun z => ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ z) heq
    rw [two_mul_half, mul_one_c (realC two_isReal)] at hmul
    exact hmul
  let T1 := TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) half RFUNCT_3.zero_isReal half_isReal h0_lt_half.1
  let T2 := TOPMETR.ClosedIntervalTSpace half FUNCT_3.one half_isReal RFUNCT_3.one_isReal hhalf_lt_1.1
  have hI0 := TOPMETR.th20.{u}
  have hT1sub : PRE_TOPC.isSubSpace T1 BORSUK_1.I01 := by
    rw [← hI0]
    exact (TREAL_1.th3 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal RFUNCT_3.zero_isReal half_isReal
      (XXREAL_0.le_refl (realE RFUNCT_3.zero_isReal)) hhalf_lt_1.1 h0_lt_half.1).1
  have hT2sub : PRE_TOPC.isSubSpace T2 BORSUK_1.I01 := by
    rw [← hI0]
    exact (TREAL_1.th3 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal half_isReal RFUNCT_3.one_isReal
      h0_lt_half.1 (XXREAL_0.le_refl (realE RFUNCT_3.one_isReal)) hhalf_lt_1.1).1
  have hcov : T1.carrier ∪ T2.carrier = BORSUK_1.I01.{u}.carrier := by
    have h4 := (TREAL_1.th4 RFUNCT_3.zero_isReal half_isReal half_isReal RFUNCT_3.one_isReal
      h0_lt_half.1 hhalf_lt_1.1 (XXREAL_0.le_refl (realE half_isReal))).1
    have hcar := congrArg (fun X => X.carrier) h4
    rw [hI0] at hcar; exact hcar.symm
  let phi1 := TREAL_1.P01 (∅ : TarskiSet.{u}) half (TREAL_1.leftEnd ∅ FUNCT_3.one) (TREAL_1.rightEnd ∅ FUNCT_3.one)
  let phi2 := TREAL_1.P01 half FUNCT_3.one (TREAL_1.leftEnd ∅ FUNCT_3.one) (TREAL_1.rightEnd ∅ FUNCT_3.one)
  have hphi1_fn : FUNCT_2.isFunctionOf phi1 T1.carrier BORSUK_1.I01.{u}.carrier :=
    hI0 ▸ TREAL_1.P01_isFunctionOf RFUNCT_3.zero_isReal half_isReal h0_lt_half
      (TREAL_1.leftEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
      (TREAL_1.rightEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
  have hphi2_fn : FUNCT_2.isFunctionOf phi2 T2.carrier BORSUK_1.I01.{u}.carrier :=
    hI0 ▸ TREAL_1.P01_isFunctionOf half_isReal RFUNCT_3.one_isReal hhalf_lt_1
      (TREAL_1.leftEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
      (TREAL_1.rightEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
  have hphi1_cont : PRE_TOPC.isContinuous T1 BORSUK_1.I01 phi1 :=
    hI0 ▸ TREAL_1.th12 RFUNCT_3.zero_isReal half_isReal h0_lt_half
      (TREAL_1.leftEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
      (TREAL_1.rightEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
  have hphi2_cont : PRE_TOPC.isContinuous T2 BORSUK_1.I01 phi2 :=
    hI0 ▸ TREAL_1.th12 half_isReal RFUNCT_3.one_isReal hhalf_lt_1
      (TREAL_1.leftEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
      (TREAL_1.rightEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
  have hhalf_ne : half ≠ ∅ := fun h => h0_lt_half.2 h.symm
  have h1mhalf : (FUNCT_3.one : TarskiSet.{u}) -ᶜ half = half := by
    have htwo_ne : ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) ≠ ∅ := fun h => zero_lt_two.2 h.symm
    have hsum : half +ᶜ half = FUNCT_3.one := by
      have hdist := XCMPLX_1.th8 (realC half_isReal) (realC RFUNCT_3.one_isReal) (realC RFUNCT_3.one_isReal)
      rw [mul_one_c (realC half_isReal)] at hdist
      rw [← hdist, XCMPLX_0.mul_comm (realC half_isReal) (realC two_isReal), two_mul_half]
    have h := congrArg (fun z => z -ᶜ half) hsum
    rw [← XCMPLX_1.th26 (realC half_isReal) (realC half_isReal)] at h
    exact h.symm
  have hdiv_half : ∀ x, XCMPLX_0.isComplex x → x /ᶜ half = ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ x := by
    intro x hx
    have hmul : (x /ᶜ half) *ᶜ half = (((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ x) *ᶜ half := by
      rw [XCMPLX_1.th87 hx (realC half_isReal) hhalf_ne,
          XCMPLX_0.mul_comm (XCMPLX_0.mul_isComplex (realC two_isReal) hx) (realC half_isReal),
          XCMPLX_1.th4 (realC half_isReal) (realC two_isReal) hx,
          XCMPLX_0.mul_comm (realC half_isReal) (realC two_isReal), two_mul_half,
          XCMPLX_0.mul_comm (realC RFUNCT_3.one_isReal) hx, mul_one_c hx]
    have hdiv := congrArg (fun z => z /ᶜ half) hmul
    rw [← XCMPLX_1.th89 (XCMPLX_0.div_isComplex hx (realC half_isReal)) (realC half_isReal) hhalf_ne,
        ← XCMPLX_1.th89 (XCMPLX_0.mul_isComplex (realC two_isReal) hx) (realC half_isReal) hhalf_ne] at hdiv
    exact hdiv
  have hphi1_val : ∀ t, t ∈ T1.carrier → FUNCT_1.apply phi1 t = ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t := by
    intro t ht
    have htC := realC (TREAL_1.lm2 RFUNCT_3.zero_isReal half_isReal h0_lt_half.1 ht)
    rw [TREAL_1.P01_apply RFUNCT_3.zero_isReal half_isReal h0_lt_half.1 ht]
    change ((half -ᶜ t) *ᶜ ∅ +ᶜ (t -ᶜ ∅) *ᶜ FUNCT_3.one) /ᶜ (half -ᶜ ∅) = _
    have h0 : (half -ᶜ t) *ᶜ ∅ = ∅ := mul_zero_c (XCMPLX_0.sub_isComplex (realC half_isReal) htC)
    rw [h0, sub_zero_c htC, sub_zero_c (realC half_isReal), mul_one_c htC,
        XCMPLX_0.add_comm (realC RFUNCT_3.zero_isReal) htC, add_zero_c htC]
    exact hdiv_half t htC
  have hphi2_val : ∀ t, t ∈ T2.carrier → FUNCT_1.apply phi2 t = ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t -ᶜ FUNCT_3.one := by
    intro t ht
    have htC := realC (TREAL_1.lm2 half_isReal RFUNCT_3.one_isReal hhalf_lt_1.1 ht)
    rw [TREAL_1.P01_apply half_isReal RFUNCT_3.one_isReal hhalf_lt_1.1 ht]
    change (((FUNCT_3.one : TarskiSet.{u}) -ᶜ t) *ᶜ ∅ +ᶜ (t -ᶜ half) *ᶜ FUNCT_3.one) /ᶜ ((FUNCT_3.one : TarskiSet.{u}) -ᶜ half) = _
    have h0 : ((FUNCT_3.one : TarskiSet.{u}) -ᶜ t) *ᶜ ∅ = ∅ := mul_zero_c (XCMPLX_0.sub_isComplex (realC RFUNCT_3.one_isReal) htC)
    rw [h0, mul_one_c (XCMPLX_0.sub_isComplex htC (realC half_isReal)),
        XCMPLX_0.add_comm (realC RFUNCT_3.zero_isReal) (XCMPLX_0.sub_isComplex htC (realC half_isReal)),
        add_zero_c (XCMPLX_0.sub_isComplex htC (realC half_isReal)), h1mhalf,
        hdiv_half (t -ᶜ half) (XCMPLX_0.sub_isComplex htC (realC half_isReal)),
        XCMPLX_1.th40 (realC two_isReal) htC (realC half_isReal), two_mul_half]
  let f1 := RELAT_1.comp phi1 P
  let f2 := RELAT_1.comp phi2 Q
  have hphi1_fun := FUNCT_2.functionOf_isFunction hphi1_fn
  have hphi2_fun := FUNCT_2.functionOf_isFunction hphi2_fn
  have hPfun := FUNCT_2.functionOf_isFunction hP.1
  have hQfun := FUNCT_2.functionOf_isFunction hQ.1
  have hf1_dom : RELAT_1.dom f1 = T1.carrier := by
    apply TARSKI.extensionality; intro t
    rw [FUNCT_1.th11 hphi1_fun.2, FUNCT_2.functionOf_dom_eq hphi1_fn BORSUK_1.I01_nonempty, FUNCT_2.functionOf_dom_eq hP.1 hTne]
    exact ⟨fun h => h.1, fun ht => ⟨ht, FUNCT_2.th5 hphi1_fn BORSUK_1.I01_nonempty ht⟩⟩
  have hf2_dom : RELAT_1.dom f2 = T2.carrier := by
    apply TARSKI.extensionality; intro t
    rw [FUNCT_1.th11 hphi2_fun.2, FUNCT_2.functionOf_dom_eq hphi2_fn BORSUK_1.I01_nonempty, FUNCT_2.functionOf_dom_eq hQ.1 hTne]
    exact ⟨fun h => h.1, fun ht => ⟨ht, FUNCT_2.th5 hphi2_fn BORSUK_1.I01_nonempty ht⟩⟩
  have hf1_fn : FUNCT_2.isFunctionOf f1 T1.carrier T.carrier := by
    refine FUNCT_2.functionOf_of (FUNCT_1.comp_isFunction hphi1_fun hPfun) hf1_dom fun y hy => ?_
    rcases (FUNCT_1.def3 (FUNCT_1.comp_isFunction hphi1_fun hPfun).2).mp hy with ⟨t, htdom, rfl⟩
    rw [FUNCT_1.th12 hphi1_fun.2 hPfun.2 htdom]
    exact FUNCT_2.th5 hP.1 hTne (FUNCT_2.th5 hphi1_fn BORSUK_1.I01_nonempty (hf1_dom ▸ htdom))
  have hf2_fn : FUNCT_2.isFunctionOf f2 T2.carrier T.carrier := by
    refine FUNCT_2.functionOf_of (FUNCT_1.comp_isFunction hphi2_fun hQfun) hf2_dom fun y hy => ?_
    rcases (FUNCT_1.def3 (FUNCT_1.comp_isFunction hphi2_fun hQfun).2).mp hy with ⟨t, htdom, rfl⟩
    rw [FUNCT_1.th12 hphi2_fun.2 hQfun.2 htdom]
    exact FUNCT_2.th5 hQ.1 hTne (FUNCT_2.th5 hphi2_fn BORSUK_1.I01_nonempty (hf2_dom ▸ htdom))
  have hagree : ∀ p, p ∈ T1.carrier ∩ T2.carrier → FUNCT_1.apply f1 p = FUNCT_1.apply f2 p := by
    intro p hp
    rcases (XBOOLE_0.def4 T1.carrier T2.carrier p).mp hp with ⟨hp1, hp2⟩
    have hpR := TREAL_1.lm2 RFUNCT_3.zero_isReal half_isReal h0_lt_half.1 hp1
    have hpeq : p = half := XXREAL_0.th1 (realE hpR) (realE half_isReal)
      ((XXREAL_1.th1 (realE hpR)).mp hp1).2 ((XXREAL_1.th1 (realE hpR)).mp hp2).1
    rw [FUNCT_1.th12 hphi1_fun.2 hPfun.2 (hf1_dom.symm ▸ hp1),
        FUNCT_1.th12 hphi2_fun.2 hQfun.2 (hf2_dom.symm ▸ hp2),
        hphi1_val p hp1, hphi2_val p hp2, hpeq, two_mul_half,
        XCMPLX_1.th14 (realC RFUNCT_3.one_isReal), hP.2.2.2, hQ.2.2.1]
  rcases th1 BORSUK_1.I01_isTopSpace hT BORSUK_1.I01_nonempty
    (TOPMETR.closedInt_ne_empty RFUNCT_3.zero_isReal h0_lt_half.1)
    (TOPMETR.closedInt_ne_empty half_isReal hhalf_lt_1.1) hTne
    hT1sub hT2sub hcov
    (HEINE.th4 RFUNCT_3.zero_isReal half_isReal h0_lt_half.1)
    (HEINE.th4 half_isReal RFUNCT_3.one_isReal hhalf_lt_1.1)
    I01_isT2 hf1_fn hf2_fn
    (comp_isContinuous hTne hphi1_fn hP.1 hphi1_cont hP.2.1)
    (comp_isContinuous hTne hphi2_fn hQ.1 hphi2_cont hQ.2.1)
    hagree with ⟨h, hhfn, hheq, hhcont⟩
  have hadd_eq : pathAdd P Q = h := by
    have hadd_spec := Classical.choose_spec (FUNCT_1.sch_Lambda BORSUK_1.I01.{u}.carrier (fun t =>
      @ite _ (t ≤ᵉ half) (Classical.propDecidable _)
        (FUNCT_1.apply P (((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t))
        (FUNCT_1.apply Q (((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t -ᶜ FUNCT_3.one))))
    have hhfun := FUNCT_2.functionOf_isFunction hhfn
    have hdomh := FUNCT_2.functionOf_dom_eq hhfn hTne
    refine FUNCT_1.th2 hadd_spec.1 hhfun (hadd_spec.2.1.trans hdomh.symm) ?_
    intro t ht
    have htI : t ∈ BORSUK_1.I01.{u}.carrier := hadd_spec.2.1 ▸ ht
    have htR := BORSUK_1.unitInterval_subset_REAL t htI
    rcases (mem_I01_iff htR).mpr htI with ⟨h0t, ht1⟩
    rcases XXREAL_0.le_connected (realE htR) (realE half_isReal) with hle | hge
    · have ht1' : t ∈ T1.carrier := (XXREAL_1.th1 (realE htR)).mpr ⟨h0t, hle⟩
      rw [pathAdd_left htI hle, hheq]
      by_cases ht2' : t ∈ T2.carrier
      · rw [FUNCT_4.th13 (hf2_dom.symm ▸ ht2'), ← hagree t ((XBOOLE_0.def4 _ _ t).mpr ⟨ht1', ht2'⟩),
            FUNCT_1.th12 hphi1_fun.2 hPfun.2 (hf1_dom.symm ▸ ht1'), hphi1_val t ht1']
      · rw [FUNCT_4.th11 (hf2_dom.symm ▸ ht2'),
            FUNCT_1.th12 hphi1_fun.2 hPfun.2 (hf1_dom.symm ▸ ht1'), hphi1_val t ht1']
    · have ht2' : t ∈ T2.carrier := (XXREAL_1.th1 (realE htR)).mpr ⟨hge, ht1⟩
      rw [pathAdd_right htI hge (hP.2.2.2.trans hQ.2.2.1.symm), hheq,
          FUNCT_4.th13 (hf2_dom.symm ▸ ht2'),
          FUNCT_1.th12 hphi2_fun.2 hQfun.2 (hf2_dom.symm ▸ ht2'), hphi2_val t ht2']
  refine ⟨hadd_eq.symm ▸ hhfn, hadd_eq.symm ▸ hhcont, ?_, ?_⟩
  · rw [pathAdd_left zero_mem_I01 h0_lt_half.1]
    have h0 : ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ ∅ = ∅ := mul_zero_c (realC two_isReal)
    rw [h0, hP.2.2.1]
  · rw [pathAdd_right one_mem_I01 hhalf_lt_1.1 (hP.2.2.2.trans hQ.2.2.1.symm),
        mul_one_c (realC two_isReal), ← XCMPLX_1.th26 (realC RFUNCT_3.one_isReal) (realC RFUNCT_3.one_isReal),
        hQ.2.2.2]

/-- Mizar BORSUK_2:14: G1 + G2 is continuous with endpoints a and c. -/
theorem th14 {T : PRE_TOPC.TopStruct.{u}} {a b c G1 G2 : TarskiSet.{u}}
    (hT : PRE_TOPC.isTopSpace T) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : isPath T a b G1) (h2 : isPath T b c G2) :
    PRE_TOPC.isContinuous BORSUK_1.I01 T (pathAdd G1 G2) ∧
      FUNCT_1.apply (pathAdd G1 G2) (∅ : TarskiSet.{u}) = a ∧
      FUNCT_1.apply (pathAdd G1 G2) FUNCT_3.one = c :=
  (pathAdd_isPath hT hTne h1 h2).2

/-- Mizar BORSUK_2:13: concatenation of two paths stays inside rng h1 ∪ rng h2. -/
theorem th13 {G : PRE_TOPC.TopStruct.{u}} {w1 w2 w3 h1 h2 : TarskiSet.{u}}
    (hG : PRE_TOPC.isTopSpace G) (hGne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (hh1 : isPath G w1 w2 h1) (hh2 : isPath G w2 w3 h2) :
    ∃ h3, isPath G w1 w3 h3 ∧ RELAT_1.rng h3 ⊆ RELAT_1.rng h1 ∪ RELAT_1.rng h2 := by
  have hp := pathAdd_isPath hG hGne hh1 hh2
  refine ⟨pathAdd h1 h2, hp, fun y hy => ?_⟩
  have h3fun := FUNCT_2.functionOf_isFunction hp.1
  have h1fun := FUNCT_2.functionOf_isFunction hh1.1
  have h2fun := FUNCT_2.functionOf_isFunction hh2.1
  have hdom3 := FUNCT_2.functionOf_dom_eq hp.1 hGne
  have hdom1 := FUNCT_2.functionOf_dom_eq hh1.1 hGne
  have hdom2 := FUNCT_2.functionOf_dom_eq hh2.1 hGne
  rcases (FUNCT_1.def3 h3fun.2).mp hy with ⟨t, htdom, rfl⟩
  rw [hdom3] at htdom
  have htR := BORSUK_1.unitInterval_subset_REAL t htdom
  rcases (mem_I01_iff htR).mpr htdom with ⟨h0t, ht1⟩
  rw [XBOOLE_0.def3]
  rcases XXREAL_0.le_connected (realE htR) (realE half_isReal) with hle | hge
  · left
    rw [pathAdd_left htdom hle]
    have h2tR := XREAL_0.mul_isReal two_isReal htR
    have h0_2t := XREAL_1.th127 two_isReal htR zero_lt_two.1 h0t
    have h2t_1 : ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t ≤ᵉ FUNCT_3.one := by
      have h := XREAL_1.th64 htR half_isReal two_isReal hle zero_lt_two.1
      rw [XCMPLX_0.mul_comm (realC htR) (realC two_isReal),
          XCMPLX_0.mul_comm (realC half_isReal) (realC two_isReal), two_mul_half] at h
      exact h
    exact (FUNCT_1.def3 h1fun.2).mpr ⟨_, hdom1.symm ▸ (mem_I01_iff h2tR).mp ⟨h0_2t, h2t_1⟩, rfl⟩
  · right
    rw [pathAdd_right htdom hge (hh1.2.2.2.trans hh2.2.2.1.symm)]
    have h2tR := XREAL_0.mul_isReal two_isReal htR
    have h2t1R := XREAL_0.sub_isReal h2tR RFUNCT_3.one_isReal
    have h1_2t : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t := by
      have h := XREAL_1.th64 half_isReal htR two_isReal hge zero_lt_two.1
      rw [XCMPLX_0.mul_comm (realC half_isReal) (realC two_isReal),
          XCMPLX_0.mul_comm (realC htR) (realC two_isReal), two_mul_half] at h
      exact h
    have h2t_2 : ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t ≤ᵉ
        ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) := by
      have h := XREAL_1.th64 htR RFUNCT_3.one_isReal two_isReal ht1 zero_lt_two.1
      rw [XCMPLX_0.mul_comm (realC htR) (realC two_isReal),
          XCMPLX_0.mul_comm (realC RFUNCT_3.one_isReal) (realC two_isReal),
          mul_one_c (realC two_isReal)] at h
      exact h
    have h0_2t1 := XREAL_1.th48 RFUNCT_3.one_isReal h2tR h1_2t
    have h2t1_1 : ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) *ᶜ t -ᶜ FUNCT_3.one ≤ᵉ FUNCT_3.one := by
      have h := (XREAL_1.th9 h2tR two_isReal RFUNCT_3.one_isReal).mp h2t_2
      rw [← XCMPLX_1.th26 (realC RFUNCT_3.one_isReal) (realC RFUNCT_3.one_isReal)] at h
      exact h
    exact (FUNCT_1.def3 h2fun.2).mpr ⟨_, hdom2.symm ▸ (mem_I01_iff h2t1R).mp ⟨h0_2t1, h2t1_1⟩, rfl⟩

/-- Mizar BORSUK_2:8 (Th8): f"(union A) = union { f"B | B ∈ A }. -/
theorem th8 {X Y : PRE_TOPC.TopStruct.{u}} {A f : TarskiSet.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier) :
    RELAT_1.invimage f (TARSKI.union A) =
      TARSKI.union (RELAT_1.image (TREAL_1.mkGraph A (fun B => RELAT_1.invimage f B)) A) := by
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hdomf := FUNCT_2.functionOf_dom_eq hf hYne
  let g := TREAL_1.mkGraph A (fun B => RELAT_1.invimage f B)
  have hgspec := Classical.choose_spec (FUNCT_1.sch_Lambda A (fun B => RELAT_1.invimage f B))
  apply TARSKI.extensionality; intro x
  rw [FUNCT_1.def7 hffun.2, TARSKI.def4, TARSKI.def4]
  constructor
  · rintro ⟨hxdom, B, hfxB, hBA⟩
    refine ⟨RELAT_1.invimage f B, (FUNCT_1.def7 hffun.2).mpr ⟨hxdom, hfxB⟩, ?_⟩
    refine (FUNCT_1.def6 hgspec.1.2).mpr ⟨B, hgspec.2.1.symm ▸ hBA, hBA, (hgspec.2.2 B hBA).symm⟩
  · rintro ⟨C, hxC, hCimg⟩
    rcases (FUNCT_1.def6 hgspec.1.2).mp hCimg with ⟨B, _hBdom, hBA, rfl⟩
    rw [hgspec.2.2 B hBA] at hxC
    rcases (FUNCT_1.def7 hffun.2).mp hxC with ⟨hxdom, hfxB⟩
    exact ⟨hxdom, B, hfxB, hBA⟩

/-- Mizar BORSUK_2:def 7 (redef): [:f, g:] is a Function of [:S1, T1:], [:S2, T2:]. -/
theorem productFunc_isFunctionOf {S1 S2 T1 T2 : PRE_TOPC.TopStruct.{u}} {f g : TarskiSet.{u}}
    (hS2ne : S2.carrier ≠ (∅ : TarskiSet.{u})) (hT2ne : T2.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S1.carrier S2.carrier)
    (hg : FUNCT_2.isFunctionOf g T1.carrier T2.carrier) :
    FUNCT_2.isFunctionOf (FUNCT_3.productFunc f g)
      (BORSUK_1.prodTop S1 T1).carrier (BORSUK_1.prodTop S2 T2).carrier := by
  have hdomf := FUNCT_2.functionOf_dom_eq hf hS2ne
  have hdomg := FUNCT_2.functionOf_dom_eq hg hT2ne
  refine FUNCT_2.functionOf_of (FUNCT_3.productFunc_isFunction f g) ?_ ?_
  · rw [FUNCT_3.productFunc_dom, hdomf, hdomg]; rfl
  · intro y hy
    rcases (FUNCT_1.def3 (FUNCT_3.productFunc_isFunction f g).2).mp hy with ⟨p, hpdom, rfl⟩
    rw [FUNCT_3.productFunc_dom, hdomf, hdomg] at hpdom
    rcases (ZFMISC_1.def2 S1.carrier T1.carrier p).mp hpdom with ⟨x, z, hx, hz, rfl⟩
    have hval := FUNCT_3.def8 (hdomf.symm ▸ hx) (hdomg.symm ▸ hz)
    change FUNCT_1.apply (FUNCT_3.productFunc f g) (TARSKI.pair x z) = _ at hval
    rw [hval]
    exact (ZFMISC_1.def2 S2.carrier T2.carrier _).mpr
      ⟨FUNCT_1.apply f x, FUNCT_1.apply g z, FUNCT_2.th5 hf hS2ne hx, FUNCT_2.th5 hg hT2ne hz, rfl⟩

/-- Helper: inverse image of a product rectangle under [:f, g:] is the product of inverse images. -/
private theorem productFunc_invimage_rect {S1 T1 S2 T2 : PRE_TOPC.TopStruct.{u}} {f g A B : TarskiSet.{u}}
    (hT1ne : T1.carrier ≠ (∅ : TarskiSet.{u})) (hT2ne : T2.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S1.carrier T1.carrier)
    (hg : FUNCT_2.isFunctionOf g S2.carrier T2.carrier) :
    RELAT_1.invimage (FUNCT_3.productFunc f g) (ZFMISC_1.product A B) =
      ZFMISC_1.product (RELAT_1.invimage f A) (RELAT_1.invimage g B) := by
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hgfun := FUNCT_2.functionOf_isFunction hg
  have hdomf := FUNCT_2.functionOf_dom_eq hf hT1ne
  have hdomg := FUNCT_2.functionOf_dom_eq hg hT2ne
  apply TARSKI.extensionality; intro p
  rw [FUNCT_1.def7 (FUNCT_3.productFunc_isFunction f g).2, FUNCT_3.productFunc_dom, hdomf, hdomg]
  constructor
  · rintro ⟨hp, hval⟩
    rcases (ZFMISC_1.def2 S1.carrier S2.carrier p).mp hp with ⟨x, y, hx, hy, rfl⟩
    have hfg := FUNCT_3.def8 (hdomf.symm ▸ hx) (hdomg.symm ▸ hy)
    change FUNCT_1.apply (FUNCT_3.productFunc f g) (TARSKI.pair x y) = _ at hfg
    rw [hfg] at hval
    rcases (ZFMISC_1.th87).mp hval with ⟨hfxA, hgyB⟩
    exact (ZFMISC_1.th87).mpr
      ⟨(FUNCT_1.def7 hffun.2).mpr ⟨hdomf.symm ▸ hx, hfxA⟩,
       (FUNCT_1.def7 hgfun.2).mpr ⟨hdomg.symm ▸ hy, hgyB⟩⟩
  · intro hp
    rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨x, y, hx, hy, rfl⟩
    rcases (FUNCT_1.def7 hffun.2).mp hx with ⟨hxdom, hfxA⟩
    rcases (FUNCT_1.def7 hgfun.2).mp hy with ⟨hydom, hgyB⟩
    refine ⟨(ZFMISC_1.th87).mpr ⟨hdomf ▸ hxdom, hdomg ▸ hydom⟩, ?_⟩
    have hfg := FUNCT_3.def8 hxdom hydom
    change FUNCT_1.apply (FUNCT_3.productFunc f g) (TARSKI.pair x y) = _ at hfg
    rw [hfg]
    exact (ZFMISC_1.th87).mpr ⟨hfxA, hgyB⟩

/-- Mizar BORSUK_2:9 (Th9): for P2 ∈ Base-Appr P1, [:f, g:]"P2 is open in [:S1, S2:]. -/
theorem th9 {S1 S2 T1 T2 : PRE_TOPC.TopStruct.{u}} {f g P1 P2 : TarskiSet.{u}}
    (hS1 : PRE_TOPC.isTopSpace S1) (hS2 : PRE_TOPC.isTopSpace S2)
    (hT1 : PRE_TOPC.isTopSpace T1) (hT2 : PRE_TOPC.isTopSpace T2)
    (hT1ne : T1.carrier ≠ (∅ : TarskiSet.{u})) (hT2ne : T2.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S1.carrier T1.carrier)
    (hg : FUNCT_2.isFunctionOf g S2.carrier T2.carrier)
    (hfc : PRE_TOPC.isContinuous S1 T1 f) (hgc : PRE_TOPC.isContinuous S2 T2 g)
    (hP2 : P2 ∈ BORSUK_1.BaseAppr T1 T2 P1) :
    PRE_TOPC.isOpen (BORSUK_1.prodTop S1 S2) (RELAT_1.invimage (FUNCT_3.productFunc f g) P2) := by
  rcases (BORSUK_1.mem_prodRects hT1 hT2).mp ((AXIOMS.sep_iff _ _ P2).mp hP2).1 with ⟨A, B, hAo, hBo, rfl⟩
  rw [productFunc_invimage_rect hT1ne hT2ne hf hg]
  have hAsub : A ⊆ T1.carrier := (ZFMISC_1.def1 _ _).mp (T1.topology_family A hAo)
  have hBsub : B ⊆ T2.carrier := (ZFMISC_1.def1 _ _).mp (T2.topology_family B hBo)
  have hfAo : PRE_TOPC.isOpen S1 (RELAT_1.invimage f A) := (continuous_iff_open hT1ne hf).mp hfc A hAsub hAo
  have hgBo : PRE_TOPC.isOpen S2 (RELAT_1.invimage g B) := (continuous_iff_open hT2ne hg).mp hgc B hBsub hBo
  exact BORSUK_1.th6 hS1 hS2 hfAo hgBo

/-- Mizar BORSUK_2:10 (Th10): for open P2 in [:T1, T2:], [:f, g:]"P2 is open in [:S1, S2:]. -/
theorem th10 {S1 S2 T1 T2 : PRE_TOPC.TopStruct.{u}} {f g P2 : TarskiSet.{u}}
    (hS1 : PRE_TOPC.isTopSpace S1) (hS2 : PRE_TOPC.isTopSpace S2)
    (hT1 : PRE_TOPC.isTopSpace T1) (hT2 : PRE_TOPC.isTopSpace T2)
    (hT1ne : T1.carrier ≠ (∅ : TarskiSet.{u})) (hT2ne : T2.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S1.carrier T1.carrier)
    (hg : FUNCT_2.isFunctionOf g S2.carrier T2.carrier)
    (hfc : PRE_TOPC.isContinuous S1 T1 f) (hgc : PRE_TOPC.isContinuous S2 T2 g)
    (hP2o : PRE_TOPC.isOpen (BORSUK_1.prodTop T1 T2) P2) :
    PRE_TOPC.isOpen (BORSUK_1.prodTop S1 S2) (RELAT_1.invimage (FUNCT_3.productFunc f g) P2) := by
  have hP2eq : P2 = TARSKI.union (BORSUK_1.BaseAppr T1 T2 P2) := BORSUK_1.th13 hT1 hT2 hP2o
  have hfg_fn := productFunc_isFunctionOf hT1ne hT2ne hf hg
  have hTne : (BORSUK_1.prodTop T1 T2).carrier ≠ (∅ : TarskiSet.{u}) := BORSUK_1.prodTop_nonempty hT1ne hT2ne
  rw [hP2eq, th8 hTne hfg_fn]
  have hS := BORSUK_1.prodTop_isTopSpace hS1 hS2
  let g' := TREAL_1.mkGraph (BORSUK_1.BaseAppr T1 T2 P2) (fun R => RELAT_1.invimage (FUNCT_3.productFunc f g) R)
  have hgspec := Classical.choose_spec (FUNCT_1.sch_Lambda (BORSUK_1.BaseAppr T1 T2 P2)
    (fun R => RELAT_1.invimage (FUNCT_3.productFunc f g) R))
  have hsubTop : ∀ U, U ∈ RELAT_1.image g' (BORSUK_1.BaseAppr T1 T2 P2) → U ∈ (BORSUK_1.prodTop S1 S2).topology := by
    intro U hU
    rcases (FUNCT_1.def6 hgspec.1.2).mp hU with ⟨R, _hRdom, hRB, rfl⟩
    rw [hgspec.2.2 R hRB]
    exact th9 hS1 hS2 hT1 hT2 hT1ne hT2ne hf hg hfc hgc hRB
  exact hS.2.1 _ (fun U hU => (BORSUK_1.prodTop S1 S2).topology_family U (hsubTop U hU)) hsubTop

/-- Registration: [:f, g:] is continuous when f and g are continuous. -/
theorem productFunc_isContinuous {S1 S2 T1 T2 : PRE_TOPC.TopStruct.{u}} {f g : TarskiSet.{u}}
    (hS1 : PRE_TOPC.isTopSpace S1) (hS2 : PRE_TOPC.isTopSpace S2)
    (hT1 : PRE_TOPC.isTopSpace T1) (hT2 : PRE_TOPC.isTopSpace T2)
    (hT1ne : T1.carrier ≠ (∅ : TarskiSet.{u})) (hT2ne : T2.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f S1.carrier T1.carrier)
    (hg : FUNCT_2.isFunctionOf g S2.carrier T2.carrier)
    (hfc : PRE_TOPC.isContinuous S1 T1 f) (hgc : PRE_TOPC.isContinuous S2 T2 g) :
    PRE_TOPC.isContinuous (BORSUK_1.prodTop S1 S2) (BORSUK_1.prodTop T1 T2) (FUNCT_3.productFunc f g) :=
  (continuous_iff_open (BORSUK_1.prodTop_nonempty hT1ne hT2ne) (productFunc_isFunctionOf hT1ne hT2ne hf hg)).mpr
    fun _ _ hUo => th10 hS1 hS2 hT1 hT2 hT1ne hT2ne hf hg hfc hgc hUo

/-- Registration: [:T1, T2:] is T_0 when T1, T2 are T_0 TopSpaces. -/
theorem prodTop_isT0 {T1 T2 : PRE_TOPC.TopStruct.{u}}
    (h1 : PRE_TOPC.isTopSpace T1) (h2 : PRE_TOPC.isTopSpace T2)
    (h1ne : T1.carrier ≠ (∅ : TarskiSet.{u})) (h2ne : T2.carrier ≠ (∅ : TarskiSet.{u}))
    (h1t0 : PRE_TOPC.isT0 T1) (h2t0 : PRE_TOPC.isT0 T2) :
    PRE_TOPC.isT0 (BORSUK_1.prodTop T1 T2) := by
  intro p q hp hq hall
  have hpM : p ∈ (BORSUK_1.prodTop T1 T2).carrier :=
    (SUBSET_1.isElement_iff_mem (fun h => BORSUK_1.prodTop_nonempty h1ne h2ne (XBOOLE_0.empty_eq h))).mp hp
  have hqM : q ∈ (BORSUK_1.prodTop T1 T2).carrier :=
    (SUBSET_1.isElement_iff_mem (fun h => BORSUK_1.prodTop_nonempty h1ne h2ne (XBOOLE_0.empty_eq h))).mp hq
  rcases (ZFMISC_1.def2 T1.carrier T2.carrier p).mp hpM with ⟨x1, x2, hx1, hx2, rfl⟩
  rcases (ZFMISC_1.def2 T1.carrier T2.carrier q).mp hqM with ⟨y1, y2, hy1, hy2, rfl⟩
  have hx1e : PRE_TOPC.isPoint x1 T1.toOneSorted :=
    (SUBSET_1.isElement_iff_mem (fun h => h1ne (XBOOLE_0.empty_eq h))).mpr hx1
  have hy1e : PRE_TOPC.isPoint y1 T1.toOneSorted :=
    (SUBSET_1.isElement_iff_mem (fun h => h1ne (XBOOLE_0.empty_eq h))).mpr hy1
  have hx2e : PRE_TOPC.isPoint x2 T2.toOneSorted :=
    (SUBSET_1.isElement_iff_mem (fun h => h2ne (XBOOLE_0.empty_eq h))).mpr hx2
  have hy2e : PRE_TOPC.isPoint y2 T2.toOneSorted :=
    (SUBSET_1.isElement_iff_mem (fun h => h2ne (XBOOLE_0.empty_eq h))).mpr hy2
  have heq1 : x1 = y1 := h1t0 x1 y1 hx1e hy1e fun G hG hGo => by
    have hprod := hall (ZFMISC_1.product G T2.carrier) (ZFMISC_1.th96 hG fun _ h => h) (BORSUK_1.th6 h1 h2 hGo h2.1)
    rw [ZFMISC_1.th87, ZFMISC_1.th87] at hprod
    exact ⟨fun h => (hprod.mp ⟨h, hx2⟩).1, fun h => (hprod.mpr ⟨h, hy2⟩).1⟩
  have heq2 : x2 = y2 := h2t0 x2 y2 hx2e hy2e fun G hG hGo => by
    have hprod := hall (ZFMISC_1.product T1.carrier G) (ZFMISC_1.th96 (fun _ h => h) hG) (BORSUK_1.th6 h1 h2 h1.1 hGo)
    rw [ZFMISC_1.th87, ZFMISC_1.th87] at hprod
    exact ⟨fun h => (hprod.mp ⟨hx1, h⟩).2, fun h => (hprod.mpr ⟨hy1, h⟩).2⟩
  rw [heq1, heq2]

/-- Registration: [:T1, T2:] is T_1 when T1, T2 are T_1 TopSpaces. -/
theorem prodTop_isT1 {T1 T2 : PRE_TOPC.TopStruct.{u}}
    (h1 : PRE_TOPC.isTopSpace T1) (h2 : PRE_TOPC.isTopSpace T2)
    (h1ne : T1.carrier ≠ (∅ : TarskiSet.{u})) (h2ne : T2.carrier ≠ (∅ : TarskiSet.{u}))
    (h1t1 : PRE_TOPC.isT1 T1) (h2t1 : PRE_TOPC.isT1 T2) :
    PRE_TOPC.isT1 (BORSUK_1.prodTop T1 T2) := by
  intro p q hp hq hpq
  have hpM : p ∈ (BORSUK_1.prodTop T1 T2).carrier :=
    (SUBSET_1.isElement_iff_mem (fun h => BORSUK_1.prodTop_nonempty h1ne h2ne (XBOOLE_0.empty_eq h))).mp hp
  have hqM : q ∈ (BORSUK_1.prodTop T1 T2).carrier :=
    (SUBSET_1.isElement_iff_mem (fun h => BORSUK_1.prodTop_nonempty h1ne h2ne (XBOOLE_0.empty_eq h))).mp hq
  rcases (ZFMISC_1.def2 T1.carrier T2.carrier p).mp hpM with ⟨x1, x2, hx1, hx2, rfl⟩
  rcases (ZFMISC_1.def2 T1.carrier T2.carrier q).mp hqM with ⟨y1, y2, hy1, hy2, rfl⟩
  by_cases h1eq : x1 = y1
  · have h2ne' : x2 ≠ y2 := fun h => hpq (by rw [h1eq, h])
    rcases h2t1 x2 y2 ((SUBSET_1.isElement_iff_mem (fun h => h2ne (XBOOLE_0.empty_eq h))).mpr hx2)
      ((SUBSET_1.isElement_iff_mem (fun h => h2ne (XBOOLE_0.empty_eq h))).mpr hy2) h2ne' with ⟨G, hG, hGo, hx2G, hy2nG⟩
    refine ⟨ZFMISC_1.product T1.carrier G, ZFMISC_1.th96 (fun _ h => h) hG, BORSUK_1.th6 h1 h2 h1.1 hGo,
      (ZFMISC_1.th87).mpr ⟨hx1, hx2G⟩, ?_⟩
    unfold PRE_TOPC.compl STRUCT_0.wholeSubset
    refine (XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨hqM, fun h => ?_⟩
    exact ((XBOOLE_0.sdiffSet_iff _ _ _).mp hy2nG).2 ((ZFMISC_1.th87).mp h).2
  · rcases h1t1 x1 y1 ((SUBSET_1.isElement_iff_mem (fun h => h1ne (XBOOLE_0.empty_eq h))).mpr hx1)
      ((SUBSET_1.isElement_iff_mem (fun h => h1ne (XBOOLE_0.empty_eq h))).mpr hy1) h1eq with ⟨G, hG, hGo, hx1G, hy1nG⟩
    refine ⟨ZFMISC_1.product G T2.carrier, ZFMISC_1.th96 hG (fun _ h => h), BORSUK_1.th6 h1 h2 hGo h2.1,
      (ZFMISC_1.th87).mpr ⟨hx1G, hx2⟩, ?_⟩
    unfold PRE_TOPC.compl STRUCT_0.wholeSubset
    refine (XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨hqM, fun h => ?_⟩
    exact ((XBOOLE_0.sdiffSet_iff _ _ _).mp hy1nG).2 ((ZFMISC_1.th87).mp h).1

/-- Registration: [:T1, T2:] is T_2 when T1, T2 are T_2 TopSpaces. -/
theorem prodTop_isT2 {T1 T2 : PRE_TOPC.TopStruct.{u}}
    (h1 : PRE_TOPC.isTopSpace T1) (h2 : PRE_TOPC.isTopSpace T2)
    (h1ne : T1.carrier ≠ (∅ : TarskiSet.{u})) (h2ne : T2.carrier ≠ (∅ : TarskiSet.{u}))
    (h1t2 : PRE_TOPC.isT2 T1) (h2t2 : PRE_TOPC.isT2 T2) :
    PRE_TOPC.isT2 (BORSUK_1.prodTop T1 T2) := by
  intro p q hp hq hpq
  have hpM : p ∈ (BORSUK_1.prodTop T1 T2).carrier :=
    (SUBSET_1.isElement_iff_mem (fun h => BORSUK_1.prodTop_nonempty h1ne h2ne (XBOOLE_0.empty_eq h))).mp hp
  have hqM : q ∈ (BORSUK_1.prodTop T1 T2).carrier :=
    (SUBSET_1.isElement_iff_mem (fun h => BORSUK_1.prodTop_nonempty h1ne h2ne (XBOOLE_0.empty_eq h))).mp hq
  rcases (ZFMISC_1.def2 T1.carrier T2.carrier p).mp hpM with ⟨x1, x2, hx1, hx2, rfl⟩
  rcases (ZFMISC_1.def2 T1.carrier T2.carrier q).mp hqM with ⟨y1, y2, hy1, hy2, rfl⟩
  by_cases h1eq : x1 = y1
  · have h2ne' : x2 ≠ y2 := fun h => hpq (by rw [h1eq, h])
    rcases h2t2 x2 y2 ((SUBSET_1.isElement_iff_mem (fun h => h2ne (XBOOLE_0.empty_eq h))).mpr hx2)
      ((SUBSET_1.isElement_iff_mem (fun h => h2ne (XBOOLE_0.empty_eq h))).mpr hy2) h2ne' with
      ⟨G1, G2, hG1, hG2, hG1o, hG2o, hx2G1, hy2G2, hdisj⟩
    refine ⟨ZFMISC_1.product T1.carrier G1, ZFMISC_1.product T1.carrier G2,
      ZFMISC_1.th96 (fun _ h => h) hG1, ZFMISC_1.th96 (fun _ h => h) hG2,
      BORSUK_1.th6 h1 h2 h1.1 hG1o, BORSUK_1.th6 h1 h2 h1.1 hG2o,
      (ZFMISC_1.th87).mpr ⟨hx1, hx2G1⟩, (ZFMISC_1.th87).mpr ⟨hy1, hy2G2⟩, ?_⟩
    apply XBOOLE_0.empty_eq; rintro ⟨z, hz⟩
    rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨hz1, hz2⟩
    rcases (ZFMISC_1.def2 _ _ z).mp hz1 with ⟨u, v, _, hv1, rfl⟩
    have hv2 := ((ZFMISC_1.th87).mp hz2).2
    exact not_mem_empty v (hdisj ▸ (XBOOLE_0.def4 G1 G2 v).mpr ⟨hv1, hv2⟩)
  · rcases h1t2 x1 y1 ((SUBSET_1.isElement_iff_mem (fun h => h1ne (XBOOLE_0.empty_eq h))).mpr hx1)
      ((SUBSET_1.isElement_iff_mem (fun h => h1ne (XBOOLE_0.empty_eq h))).mpr hy1) h1eq with
      ⟨G1, G2, hG1, hG2, hG1o, hG2o, hx1G1, hy1G2, hdisj⟩
    refine ⟨ZFMISC_1.product G1 T2.carrier, ZFMISC_1.product G2 T2.carrier,
      ZFMISC_1.th96 hG1 (fun _ h => h), ZFMISC_1.th96 hG2 (fun _ h => h),
      BORSUK_1.th6 h1 h2 hG1o h2.1, BORSUK_1.th6 h1 h2 hG2o h2.1,
      (ZFMISC_1.th87).mpr ⟨hx1G1, hx2⟩, (ZFMISC_1.th87).mpr ⟨hy1G2, hy2⟩, ?_⟩
    apply XBOOLE_0.empty_eq; rintro ⟨z, hz⟩
    rcases (XBOOLE_0.def4 _ _ z).mp hz with ⟨hz1, hz2⟩
    rcases (ZFMISC_1.def2 _ _ z).mp hz1 with ⟨u, v, hu1, _, rfl⟩
    have hu2 := ((ZFMISC_1.th87).mp hz2).1
    exact not_mem_empty u (hdisj ▸ (XBOOLE_0.def4 G1 G2 u).mpr ⟨hu1, hu2⟩)

/-- Mizar BORSUK_2:def 8: P, Q are_homotopic as paths of a, b in T. -/
def areHomotopic (T : PRE_TOPC.TopStruct.{u}) (a b P Q : TarskiSet.{u}) : Prop :=
  ∃ f, FUNCT_2.isFunctionOf f (BORSUK_1.prodTop BORSUK_1.I01 BORSUK_1.I01).carrier T.carrier ∧
    PRE_TOPC.isContinuous (BORSUK_1.prodTop BORSUK_1.I01 BORSUK_1.I01) T f ∧
    ∀ t, t ∈ BORSUK_1.I01.{u}.carrier →
      BINOP_1.apply2 f t (∅ : TarskiSet.{u}) = FUNCT_1.apply P t ∧
      BINOP_1.apply2 f t FUNCT_3.one = FUNCT_1.apply Q t ∧
      BINOP_1.apply2 f (∅ : TarskiSet.{u}) t = a ∧
      BINOP_1.apply2 f FUNCT_3.one t = b

/-- Symmetry of are_homotopic (Def8). -/
theorem areHomotopic_symm {T : PRE_TOPC.TopStruct.{u}} {a b P Q : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (h : areHomotopic T a b P Q) : areHomotopic T a b Q P := by
  rcases h with ⟨f, hfn, hfc, hspec⟩
  have hI0 := TOPMETR.th20.{u}
  let idI := RELAT_1.id BORSUK_1.I01.{u}.carrier
  let revI := TREAL_1.L01 (TREAL_1.rightEnd (∅ : TarskiSet.{u}) FUNCT_3.one)
    (TREAL_1.leftEnd (∅ : TarskiSet.{u}) FUNCT_3.one)
  have hid_fn : FUNCT_2.isFunctionOf idI BORSUK_1.I01.{u}.carrier BORSUK_1.I01.{u}.carrier :=
    FUNCT_2.functionOf_of (FUNCT_1.id_isFunction _) (RELAT_1.th45 (X := BORSUK_1.I01.{u}.carrier)).1
      (fun _ hx => (RELAT_1.th45 (X := BORSUK_1.I01.{u}.carrier)).2 ▸ hx)
  have hrev_fn : FUNCT_2.isFunctionOf revI BORSUK_1.I01.{u}.carrier BORSUK_1.I01.{u}.carrier :=
    hI0 ▸ TREAL_1.L01_isFunctionOf RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8
      (TREAL_1.rightEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
      (TREAL_1.leftEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
  have hrev_cont : PRE_TOPC.isContinuous BORSUK_1.I01 BORSUK_1.I01 revI :=
    hI0 ▸ TREAL_1.th8 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8
      (TREAL_1.rightEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
      (TREAL_1.leftEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
  have hrev_01 : FUNCT_1.apply revI (∅ : TarskiSet.{u}) = FUNCT_3.one ∧
      FUNCT_1.apply revI FUNCT_3.one = (∅ : TarskiSet.{u}) :=
    TREAL_1.th9 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8
      (TREAL_1.rightEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
      (TREAL_1.leftEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
  let flip := FUNCT_3.productFunc idI revI
  have hflip_fn := productFunc_isFunctionOf BORSUK_1.I01_nonempty BORSUK_1.I01_nonempty hid_fn hrev_fn
  have hflip_cont := productFunc_isContinuous BORSUK_1.I01_isTopSpace BORSUK_1.I01_isTopSpace
    BORSUK_1.I01_isTopSpace BORSUK_1.I01_isTopSpace BORSUK_1.I01_nonempty BORSUK_1.I01_nonempty
    hid_fn hrev_fn (id_isContinuous BORSUK_1.I01) hrev_cont
  let g := RELAT_1.comp flip f
  have hflip_fun := FUNCT_2.functionOf_isFunction hflip_fn
  have hffun := FUNCT_2.functionOf_isFunction hfn
  have hdom_flip := FUNCT_2.functionOf_dom_eq hflip_fn (BORSUK_1.prodTop_nonempty BORSUK_1.I01_nonempty BORSUK_1.I01_nonempty)
  have hdom_f := FUNCT_2.functionOf_dom_eq hfn hTne
  have hdom_g : RELAT_1.dom g = (BORSUK_1.prodTop BORSUK_1.I01 BORSUK_1.I01).carrier := by
    apply TARSKI.extensionality; intro p
    rw [FUNCT_1.th11 hflip_fun.2, hdom_flip, hdom_f]
    exact ⟨fun h => h.1, fun hp => ⟨hp, FUNCT_2.th5 hflip_fn (BORSUK_1.prodTop_nonempty BORSUK_1.I01_nonempty BORSUK_1.I01_nonempty) hp⟩⟩
  have hg_fn : FUNCT_2.isFunctionOf g (BORSUK_1.prodTop BORSUK_1.I01 BORSUK_1.I01).carrier T.carrier := by
    refine FUNCT_2.functionOf_of (FUNCT_1.comp_isFunction hflip_fun hffun) hdom_g fun y hy => ?_
    rcases (FUNCT_1.def3 (FUNCT_1.comp_isFunction hflip_fun hffun).2).mp hy with ⟨p, hpdom, rfl⟩
    rw [FUNCT_1.th12 hflip_fun.2 hffun.2 hpdom]
    exact FUNCT_2.th5 hfn hTne (FUNCT_2.th5 hflip_fn (BORSUK_1.prodTop_nonempty BORSUK_1.I01_nonempty BORSUK_1.I01_nonempty) (hdom_g ▸ hpdom))
  refine ⟨g, hg_fn, comp_isContinuous hTne hflip_fn hfn hflip_cont hfc, fun t ht => ?_⟩
  have hdom_id : RELAT_1.dom idI = BORSUK_1.I01.{u}.carrier := (RELAT_1.th45 (X := BORSUK_1.I01.{u}.carrier)).1
  have hdom_rev : RELAT_1.dom revI = BORSUK_1.I01.{u}.carrier := FUNCT_2.functionOf_dom_eq hrev_fn BORSUK_1.I01_nonempty
  have heval : ∀ u v, u ∈ BORSUK_1.I01.{u}.carrier → v ∈ BORSUK_1.I01.{u}.carrier →
      BINOP_1.apply2 g u v = BINOP_1.apply2 f u (FUNCT_1.apply revI v) := by
    intro u v hu hv
    have hp : TARSKI.pair u v ∈ RELAT_1.dom g := hdom_g.symm ▸ (ZFMISC_1.th87).mpr ⟨hu, hv⟩
    change FUNCT_1.apply g (TARSKI.pair u v) = _
    rw [FUNCT_1.th12 hflip_fun.2 hffun.2 hp]
    have hfl := FUNCT_3.def8 (hdom_id.symm ▸ hu) (hdom_rev.symm ▸ hv)
    change FUNCT_1.apply flip (TARSKI.pair u v) = _ at hfl
    rw [hfl, FUNCT_1.th18 hu]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heval t ∅ ht BORSUK_1.zero01_mem_I01, hrev_01.1]; exact (hspec t ht).2.1
  · rw [heval t FUNCT_3.one ht BORSUK_1.one01_mem_I01, hrev_01.2]; exact (hspec t ht).1
  · rw [heval ∅ t BORSUK_1.zero01_mem_I01 ht]
    exact (hspec _ (FUNCT_2.th5 hrev_fn BORSUK_1.I01_nonempty ht)).2.2.1
  · rw [heval FUNCT_3.one t BORSUK_1.one01_mem_I01 ht]
    exact (hspec _ (FUNCT_2.th5 hrev_fn BORSUK_1.I01_nonempty ht)).2.2.2

/-- Mizar BORSUK_2:12 (Th12): reflexivity of are_homotopic for any Path P of a, b. -/
theorem th12 {T : PRE_TOPC.TopStruct.{u}} {a b P : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hP : isPath T a b P) :
    areHomotopic T a b P P := by
  let pr1 := FUNCT_3.pr1 BORSUK_1.I01.{u}.carrier BORSUK_1.I01.{u}.carrier
  have hpr1_fun := FUNCT_3.pr1_isFunction BORSUK_1.I01.{u}.carrier BORSUK_1.I01.{u}.carrier
  have hpr1_dom := FUNCT_3.pr1_dom BORSUK_1.I01.{u}.carrier BORSUK_1.I01.{u}.carrier
  have hpr1_fn : FUNCT_2.isFunctionOf pr1 (BORSUK_1.prodTop BORSUK_1.I01 BORSUK_1.I01).carrier BORSUK_1.I01.{u}.carrier := by
    refine FUNCT_2.functionOf_of hpr1_fun hpr1_dom fun y hy => ?_
    rcases (FUNCT_1.def3 hpr1_fun.2).mp hy with ⟨p, hpdom, rfl⟩
    rw [hpr1_dom] at hpdom
    rcases (ZFMISC_1.def2 _ _ p).mp hpdom with ⟨u, v, hu, hv, rfl⟩
    have hpr := FUNCT_3.def4 hu hv; change FUNCT_1.apply pr1 (TARSKI.pair u v) = u at hpr; rw [hpr]; exact hu
  have hpr1_cont : PRE_TOPC.isContinuous (BORSUK_1.prodTop BORSUK_1.I01 BORSUK_1.I01) BORSUK_1.I01 pr1 := by
    refine (continuous_iff_open BORSUK_1.I01_nonempty hpr1_fn).mpr fun U hU hUo => ?_
    have heq : RELAT_1.invimage pr1 U = ZFMISC_1.product U BORSUK_1.I01.{u}.carrier := by
      apply TARSKI.extensionality; intro p
      rw [FUNCT_1.def7 hpr1_fun.2, hpr1_dom]
      constructor
      · rintro ⟨hp, hpu⟩
        rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨u, v, hu, hv, rfl⟩
        have hpr := FUNCT_3.def4 hu hv; change FUNCT_1.apply pr1 (TARSKI.pair u v) = u at hpr; rw [hpr] at hpu
        exact (ZFMISC_1.th87).mpr ⟨hpu, hv⟩
      · intro hp
        rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨u, v, hu, hv, rfl⟩
        refine ⟨(ZFMISC_1.th87).mpr ⟨hU u hu, hv⟩, ?_⟩
        have hpr := FUNCT_3.def4 (hU u hu) hv; change FUNCT_1.apply pr1 (TARSKI.pair u v) = u at hpr; rw [hpr]; exact hu
    rw [heq]; exact BORSUK_1.th6 BORSUK_1.I01_isTopSpace BORSUK_1.I01_isTopSpace hUo BORSUK_1.I01_isTopSpace.1
  let f := RELAT_1.comp pr1 P
  have hPfun := FUNCT_2.functionOf_isFunction hP.1
  have hdomP := FUNCT_2.functionOf_dom_eq hP.1 hTne
  have hdomf : RELAT_1.dom f = (BORSUK_1.prodTop BORSUK_1.I01 BORSUK_1.I01).carrier := by
    apply TARSKI.extensionality; intro p
    rw [FUNCT_1.th11 hpr1_fun.2, hpr1_dom, hdomP]
    exact ⟨fun h => h.1, fun hp => ⟨hp, FUNCT_2.th5 hpr1_fn BORSUK_1.I01_nonempty hp⟩⟩
  have hfn : FUNCT_2.isFunctionOf f (BORSUK_1.prodTop BORSUK_1.I01 BORSUK_1.I01).carrier T.carrier := by
    refine FUNCT_2.functionOf_of (FUNCT_1.comp_isFunction hpr1_fun hPfun) hdomf fun y hy => ?_
    rcases (FUNCT_1.def3 (FUNCT_1.comp_isFunction hpr1_fun hPfun).2).mp hy with ⟨p, hpdom, rfl⟩
    rw [FUNCT_1.th12 hpr1_fun.2 hPfun.2 hpdom]
    exact FUNCT_2.th5 hP.1 hTne (FUNCT_2.th5 hpr1_fn BORSUK_1.I01_nonempty (hdomf ▸ hpdom))
  refine ⟨f, hfn, comp_isContinuous hTne hpr1_fn hP.1 hpr1_cont hP.2.1, fun t ht => ?_⟩
  have heval : ∀ u v, u ∈ BORSUK_1.I01.{u}.carrier → v ∈ BORSUK_1.I01.{u}.carrier →
      BINOP_1.apply2 f u v = FUNCT_1.apply P u := by
    intro u v hu hv
    have hp : TARSKI.pair u v ∈ RELAT_1.dom f := hdomf.symm ▸ (ZFMISC_1.th87).mpr ⟨hu, hv⟩
    change FUNCT_1.apply f (TARSKI.pair u v) = _
    have hpr := FUNCT_3.def4 hu hv; change FUNCT_1.apply pr1 (TARSKI.pair u v) = u at hpr; rw [FUNCT_1.th12 hpr1_fun.2 hPfun.2 hp, hpr]
  refine ⟨heval t ∅ ht BORSUK_1.zero01_mem_I01, heval t FUNCT_3.one ht BORSUK_1.one01_mem_I01,
    (heval ∅ t BORSUK_1.zero01_mem_I01 ht).trans hP.2.2.1,
    (heval FUNCT_3.one t BORSUK_1.one01_mem_I01 ht).trans hP.2.2.2⟩

/-- Registration: every nonempty TopSpace has a nonempty compact connected subset. -/
theorem nonempty_compact_connected_subset_exists {T : PRE_TOPC.TopStruct.{u}}
    (_hT : PRE_TOPC.isTopSpace T) (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ A, A ⊆ T.carrier ∧ A ≠ (∅ : TarskiSet.{u}) ∧
      COMPTS_1.isCompactSubset T A ∧ CONNSP_1.isConnected T A := by
  have hex : ∃ x, x ∈ T.carrier := Classical.byContradiction fun h =>
    hTne (XBOOLE_0.empty_eq fun ⟨x, hx⟩ => h ⟨x, hx⟩)
  rcases hex with ⟨x, hx⟩
  have hsub : TARSKI.singleton x ⊆ T.carrier := fun y hy => by rw [(TARSKI.def1 x y).mp hy]; exact hx
  have hne : TARSKI.singleton x ≠ ∅ := fun h => not_mem_empty x (h ▸ (TARSKI.def1 x x).mpr rfl)
  have hcomp : COMPTS_1.isCompactSubset T (TARSKI.singleton x) := by
    refine (COMPTS_1.th3 hsub).mpr (COMPTS_1.th18 ?_)
    exact FINSET_1.singleton_isFinite x
  exact ⟨TARSKI.singleton x, hsub, hne, hcomp, CONNSP_1.singleton_isConnected hx⟩

/-- Registration: I[01] is pathwise connected. -/
theorem I01_isPathwiseConnected : isPathwiseConnected BORSUK_1.I01.{u} := by
  intro a b ha hb
  have hI0 := TOPMETR.th20.{u}
  have hfn : FUNCT_2.isFunctionOf (TREAL_1.L01 a b) BORSUK_1.I01.{u}.carrier BORSUK_1.I01.{u}.carrier :=
    hI0 ▸ TREAL_1.L01_isFunctionOf RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8 (hI0 ▸ ha) (hI0 ▸ hb)
  have hcont : PRE_TOPC.isContinuous BORSUK_1.I01 BORSUK_1.I01 (TREAL_1.L01 a b) :=
    hI0 ▸ TREAL_1.th8 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8 (hI0 ▸ ha) (hI0 ▸ hb)
  have h01 := TREAL_1.th9 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8 (hI0 ▸ ha) (hI0 ▸ hb)
  exact ⟨TREAL_1.L01 a b, hfn, hcont, h01.1, h01.2⟩

/-- Registration: existence of a strict pathwise_connected nonempty TopSpace (I[01]). -/
theorem pathwiseConnected_TopSpace_exists :
    ∃ T : PRE_TOPC.TopStruct.{u}, PRE_TOPC.isTopSpace T ∧ T.carrier ≠ (∅ : TarskiSet.{u}) ∧
      isPathwiseConnected T :=
  ⟨BORSUK_1.I01, BORSUK_1.I01_isTopSpace, BORSUK_1.I01_nonempty, I01_isPathwiseConnected⟩

end BORSUK_2
