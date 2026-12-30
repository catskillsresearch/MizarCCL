module

public import MizarCCL.PRALG_1
public import MizarCCL.MSUALG_1
public import MizarCCL.FUNCT_6
public import MizarCCL.MCART_1

/-!
# Mizar PRALG_2 — Products of Many Sorted Algebras

Translation of Mizar MML article PRALG_2 (Beata Madras).
-/

@[expose] public section

namespace PRALG_2

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem zero_mem_singleton : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) :=
  (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl

/-! ## Section 1: Commute, Frege, and Binary Products of Operations (Def1–Def4, Th1–Th2) -/

/-- Helper: set of `{ commute f : f ∈ dom F ∧ f is Function }`. -/
noncomputable def commuteDom (F : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.rng (PBOOLE.msLambda (AXIOMS.sep (RELAT_1.dom F) FUNCT_1.isFunction) FUNCT_6.commute)

theorem commuteDom_iff (F x : TarskiSet.{u}) :
    x ∈ commuteDom F ↔ ∃ f, f ∈ RELAT_1.dom F ∧ FUNCT_1.isFunction f ∧ x = FUNCT_6.commute f := by
  unfold commuteDom
  have hms := PBOOLE.msLambda_isManySortedSet (AXIOMS.sep (RELAT_1.dom F) FUNCT_1.isFunction) FUNCT_6.commute
  rw [FUNCT_1.def3 hms.1.2]
  constructor
  · rintro ⟨f, hfdom, rfl⟩
    have hf : f ∈ AXIOMS.sep (RELAT_1.dom F) FUNCT_1.isFunction := hms.2 ▸ hfdom
    rcases (AXIOMS.sep_iff _ _ _).mp hf with ⟨hfF, hffun⟩
    exact ⟨f, hfF, hffun, PBOOLE.msLambda_apply _ hf⟩
  · rintro ⟨f, hfF, hffun, rfl⟩
    have hf : f ∈ AXIOMS.sep (RELAT_1.dom F) FUNCT_1.isFunction := (AXIOMS.sep_iff _ _ _).mpr ⟨hfF, hffun⟩
    exact ⟨f, hms.2.symm ▸ hf, (PBOOLE.msLambda_apply _ hf).symm⟩

/-- Mizar PRALG_2:def 1: Commute F — defined on `{ commute f : f ∈ dom F }`, sending `f ↦ F.(commute f)`. -/
noncomputable def Commute (F : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (commuteDom F) (fun f => FUNCT_1.apply F (FUNCT_6.commute f))

theorem Commute_isFunction (F : TarskiSet.{u}) : FUNCT_1.isFunction (Commute F) :=
  (PBOOLE.msLambda_isManySortedSet _ _).1

theorem def1 (F : TarskiSet.{u}) :
    (∀ x, x ∈ RELAT_1.dom (Commute F) ↔ ∃ f, FUNCT_1.isFunction f ∧ f ∈ RELAT_1.dom F ∧ x = FUNCT_6.commute f) ∧
    (∀ f, f ∈ RELAT_1.dom (Commute F) → FUNCT_1.apply (Commute F) f = FUNCT_1.apply F (FUNCT_6.commute f)) := by
  have hms := PBOOLE.msLambda_isManySortedSet (commuteDom F) (fun f => FUNCT_1.apply F (FUNCT_6.commute f))
  refine ⟨fun x => ?_, fun f hf => PBOOLE.msLambda_apply _ (hms.2 ▸ hf)⟩
  unfold Commute; rw [hms.2, commuteDom_iff]
  exact ⟨fun ⟨f, hf, hfun, heq⟩ => ⟨f, hfun, hf, heq⟩, fun ⟨f, hfun, hf, heq⟩ => ⟨f, hf, hfun, heq⟩⟩

/-- Helper: `commute ∅ = ∅`. -/
theorem commute_empty : FUNCT_6.commute (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  have hunc0 : FUNCT_5.uncurry (∅ : TarskiSet.{u}) = ∅ := by
    have hdom : RELAT_1.dom (FUNCT_5.uncurry (∅ : TarskiSet.{u})) = ∅ := by
      apply XBOOLE_0.empty_eq; rintro ⟨t, ht⟩
      rcases ((FUNCT_5.def2 (∅ : TarskiSet.{u})).1 t).mp ht with ⟨x, _, _, _, hx, _, _, _⟩
      exact not_mem_empty x (RELAT_1.th38.1 ▸ hx)
    exact RELAT_1.th41 (FUNCT_5.uncurry_isFunction ∅).1 (Or.inl hdom)
  have hswap0 : FUNCT_4.swapDom (∅ : TarskiSet.{u}) = ∅ := by
    have hdom : RELAT_1.dom (FUNCT_4.swapDom (∅ : TarskiSet.{u})) = ∅ := by
      apply XBOOLE_0.empty_eq; rintro ⟨x, hx⟩
      rcases ((FUNCT_4.def2 ∅).1 x).mp hx with ⟨y, z, _, hyz⟩
      exact not_mem_empty _ (RELAT_1.th38.1 ▸ hyz)
    exact RELAT_1.th41 (FUNCT_4.swapDom_isFunction ∅).1 (Or.inl hdom)
  rw [FUNCT_6.def10, hunc0, FUNCT_5.curry', hswap0]
  have hdom : RELAT_1.dom (FUNCT_5.curry (∅ : TarskiSet.{u})) = ∅ := by
    rw [(FUNCT_5.def1 ∅).1, RELAT_1.th38.1]
    apply XBOOLE_0.empty_eq; rintro ⟨x, hx⟩
    rcases (XTUPLE_0.def4 _ x).mp hx with ⟨y, hy⟩
    exact not_mem_empty _ hy
  exact RELAT_1.th41 (FUNCT_5.curry_isFunction ∅).1 (Or.inl hdom)

/-- Mizar PRALG_2:1 (Th1): if dom F = {{}}, then Commute F = F. -/
theorem th1 {F : TarskiSet.{u}} (hF : FUNCT_1.isFunction F)
    (hdom : RELAT_1.dom F = TARSKI.singleton (∅ : TarskiSet.{u})) :
    Commute F = F := by
  have hdomC : RELAT_1.dom (Commute F) = RELAT_1.dom F := by
    apply TARSKI.extensionality; intro x
    rw [(def1 F).1, hdom, TARSKI.def1]
    constructor
    · rintro ⟨f, _, hf, rfl⟩
      rw [(TARSKI.def1 _ _).mp hf]; exact commute_empty
    · rintro rfl
      exact ⟨∅, FUNCT_1.empty_isFunction, zero_mem_singleton, commute_empty.symm⟩
  refine FUNCT_1.th2 (Commute_isFunction F) hF hdomC fun x hx => ?_
  rw [(def1 F).2 x hx]
  have hx0 : x = ∅ := (TARSKI.def1 _ _).mp (hdom ▸ hdomC ▸ hx)
  rw [hx0, commute_empty]

/-- Mizar PRALG_2:def 2: Frege f on product (doms f) satisfies (Frege f).g = f..g. -/
theorem def2 {f g : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hfy : ∀ x, x ∈ RELAT_1.dom f → FUNCT_1.isFunction (FUNCT_1.apply f x))
    (hg : FUNCT_1.isFunction g) (hgp : g ∈ CARD_3.product (FUNCT_6.doms f)) :
    FUNCT_1.apply (FUNCT_6.Frege f) g = PRALG_1.applyFamily f g := by
  rcases (FUNCT_6.def7 f).2 g hg hgp with ⟨h, hh, heq, hdomh, hvalh⟩
  rw [heq]
  have hdd := PRALG_1.def17 f g
  have hdom_eq : RELAT_1.dom h = RELAT_1.dom f := by
    rw [hdomh]
    apply TARSKI.extensionality; intro x
    rw [FUNCT_1.def7 hf.2]
    refine ⟨fun hx => hx.1, fun hx => ⟨hx, ?_⟩⟩
    exact (FUNCT_6.def1 _ _).mpr ⟨(FUNCT_1.def3 hf.2).mpr ⟨x, hx, rfl⟩, hfy x hx⟩
  refine FUNCT_1.th2 hh hdd.1 (hdom_eq.trans hdd.2.1.symm) fun x hx => ?_
  have hxf : x ∈ RELAT_1.dom f := hdom_eq ▸ hx
  rw [hvalh x hx, hdd.2.2 x hxf]
  have hg_dom : FUNCT_1.apply g x ∈ RELAT_1.dom (FUNCT_1.apply f x) := by
    rcases (CARD_3.def5 (FUNCT_6.doms_isFunction f) g).mp hgp with ⟨_, _, rfl, _, hgval⟩
    have hxinv : x ∈ RELAT_1.invimage f (FUNCT_6.SubFuncs (RELAT_1.rng f)) :=
      (FUNCT_1.def7 hf.2).mpr ⟨hxf, (FUNCT_6.def1 _ _).mpr ⟨(FUNCT_1.def3 hf.2).mpr ⟨x, hxf, rfl⟩, hfy x hxf⟩⟩
    have hxdf : x ∈ RELAT_1.dom (FUNCT_6.doms f) := (FUNCT_6.def2 f).1.symm ▸ hxinv
    have hgx := hgval x hxdf
    rw [(FUNCT_6.def2 f).2 x hxinv] at hgx
    exact hgx
  exact (FUNCT_5.th38 (hfy x hxf) hxf rfl hg_dom).2.1

/-- Registration: [|A, B|] is non-empty when A and B are non-empty ManySortedSets of I. -/
theorem msProd_isNonEmpty {I A B : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet I B)
    (hAne : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng A) (hBne : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng B) :
    (∅ : TarskiSet.{u}) ∉ RELAT_1.rng (PBOOLE.msProd I A B) := by
  intro hmem
  have hms := PBOOLE.msProd_isManySortedSet I A B
  rcases (FUNCT_1.def3 hms.1.2).mp hmem with ⟨i, hidom, heq⟩
  have hi : i ∈ I := hms.2 ▸ hidom
  rw [PBOOLE.def16 hi] at heq
  have hAi : FUNCT_1.apply A i ≠ ∅ := fun h => hAne (h ▸ (FUNCT_1.def3 hA.1.2).mpr ⟨i, hA.2.symm ▸ hi, rfl⟩)
  have hBi : FUNCT_1.apply B i ≠ ∅ := fun h => hBne (h ▸ (FUNCT_1.def3 hB.1.2).mpr ⟨i, hB.2.symm ▸ hi, rfl⟩)
  have hexA : ∃ a, a ∈ FUNCT_1.apply A i := Classical.byContradiction fun h => hAi (XBOOLE_0.empty_eq fun ⟨a, ha⟩ => h ⟨a, ha⟩)
  have hexB : ∃ b, b ∈ FUNCT_1.apply B i := Classical.byContradiction fun h => hBi (XBOOLE_0.empty_eq fun ⟨b, hb⟩ => h ⟨b, hb⟩)
  rcases hexA with ⟨a, ha⟩; rcases hexB with ⟨b, hb⟩
  exact not_mem_empty (TARSKI.pair a b) (heq ▸ ZFMISC_1.th87.mpr ⟨ha, hb⟩)

/-- Mizar PRALG_2:2 (Th2): [|A, B|] * f = [|A * f, B * f|]. -/
theorem th2 {I J A B f : TarskiSet.{u}}
    (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet I B)
    (hf : FUNCT_2.isFunctionOf f J I) :
    RELAT_1.comp f (PBOOLE.msProd I A B) = PBOOLE.msProd J (RELAT_1.comp f A) (RELAT_1.comp f B) := by
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hP := PBOOLE.msProd_isManySortedSet I A B
  have hL := MSUALG_1.comp_isManySortedSet hIne hf hP
  have hR := PBOOLE.msProd_isManySortedSet J (RELAT_1.comp f A) (RELAT_1.comp f B)
  have hAf := MSUALG_1.comp_isManySortedSet hIne hf hA
  have hBf := MSUALG_1.comp_isManySortedSet hIne hf hB
  refine FUNCT_1.th2 hL.1 hR.1 (hL.2.trans hR.2.symm) fun x hx => ?_
  have hxJ : x ∈ J := hL.2 ▸ hx
  rw [FUNCT_1.th12 hffun.2 hP.1.2 hx, PBOOLE.def16 (FUNCT_2.th5 hf hIne hxJ), PBOOLE.def16 hxJ,
      FUNCT_1.th12 hffun.2 hA.1.2 (hAf.2.symm ▸ hxJ), FUNCT_1.th12 hffun.2 hB.1.2 (hBf.2.symm ▸ hxJ)]

/-- Mizar PRALG_2:def 3: [[:f, g:]] — binary product of two many-sorted operations. -/
noncomputable def prodOp (I A B pj f g : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda (FUNCT_1.apply (FINSEQ_2.manySortedProd I (PBOOLE.msProd I A B)) pj)
    (fun h => TARSKI.pair (FUNCT_1.apply f (MCART_1.pr1 h)) (FUNCT_1.apply g (MCART_1.pr2 h)))

theorem prodOp_isFunctionOf {I A B pj rj f g : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet I B)
    (hpj : pj ∈ FINSEQ_1.finSeqs I) (hrj : rj ∈ I)
    (hf : FUNCT_2.isFunctionOf f (FUNCT_1.apply (FINSEQ_2.manySortedProd I A) pj) (FUNCT_1.apply A rj))
    (hg : FUNCT_2.isFunctionOf g (FUNCT_1.apply (FINSEQ_2.manySortedProd I B) pj) (FUNCT_1.apply B rj))
    (hArj : FUNCT_1.apply A rj ≠ (∅ : TarskiSet.{u})) (hBrj : FUNCT_1.apply B rj ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (prodOp I A B pj f g)
      (FUNCT_1.apply (FINSEQ_2.manySortedProd I (PBOOLE.msProd I A B)) pj)
      (FUNCT_1.apply (PBOOLE.msProd I A B) rj) := by
  have hms := PBOOLE.msLambda_isManySortedSet (FUNCT_1.apply (FINSEQ_2.manySortedProd I (PBOOLE.msProd I A B)) pj)
    (fun h => TARSKI.pair (FUNCT_1.apply f (MCART_1.pr1 h)) (FUNCT_1.apply g (MCART_1.pr2 h)))
  refine FUNCT_2.functionOf_of hms.1 hms.2 fun y hy => ?_
  rcases (FUNCT_1.def3 hms.1.2).mp hy with ⟨h, hhdom, rfl⟩
  have hh : h ∈ FUNCT_1.apply (FINSEQ_2.manySortedProd I (PBOOLE.msProd I A B)) pj := hms.2 ▸ hhdom
  rw [PBOOLE.msLambda_apply _ hh, PBOOLE.def16 hrj]
  rw [FINSEQ_2.def5 hpj] at hh
  have hpj_fs : FINSEQ_1.isFinSequenceOf I pj := (FINSEQ_1.def11 I pj).mp hpj
  have hP := PBOOLE.msProd_isManySortedSet I A B
  have hcp_fun := FUNCT_1.comp_isFunction hpj_fs.1.1 hP.1
  have hca_fun := FUNCT_1.comp_isFunction hpj_fs.1.1 hA.1
  have hcb_fun := FUNCT_1.comp_isFunction hpj_fs.1.1 hB.1
  have hdom_eq : ∀ M, PBOOLE.isManySortedSet I M → RELAT_1.dom (RELAT_1.comp pj M) = RELAT_1.dom pj := fun M hM => by
    apply TARSKI.extensionality; intro k; rw [FUNCT_1.th11 hpj_fs.1.1.2, hM.2]
    exact ⟨fun z => z.1, fun hk => ⟨hk, hpj_fs.2 _ ((FUNCT_1.def3 hpj_fs.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
  rcases (CARD_3.def5 hcp_fun h).mp hh with ⟨_, _, rfl, hdomh, hhval⟩
  have hdom_h_pj : RELAT_1.dom h = RELAT_1.dom pj := hdomh.trans (hdom_eq _ hP)
  have hpr1 : MCART_1.pr1 h ∈ FUNCT_1.apply (FINSEQ_2.manySortedProd I A) pj := by
    rw [FINSEQ_2.def5 hpj]
    have h1 := MCART_1.pr1_spec h
    refine (CARD_3.def5 hca_fun _).mpr ⟨MCART_1.pr1 h, h1.1, rfl, h1.2.1.trans (hdom_h_pj.trans (hdom_eq A hA).symm), fun k hk => ?_⟩
    have hkpj : k ∈ RELAT_1.dom pj := hdom_eq A hA ▸ hk
    have hkh : k ∈ RELAT_1.dom h := hdom_h_pj.symm ▸ hkpj
    rw [h1.2.2 k hkh, FUNCT_1.th12 hpj_fs.1.1.2 hA.1.2 hk]
    have hkP : k ∈ RELAT_1.dom (RELAT_1.comp pj (PBOOLE.msProd I A B)) := (hdom_eq _ hP).symm ▸ hkpj
    have hhk := hhval k hkP
    rw [FUNCT_1.th12 hpj_fs.1.1.2 hP.1.2 hkP, PBOOLE.def16 (hpj_fs.2 _ ((FUNCT_1.def3 hpj_fs.1.1.2).mpr ⟨k, hkpj, rfl⟩))] at hhk
    rcases (ZFMISC_1.def2 _ _ _).mp hhk with ⟨a, b, ha, _, heq⟩
    rw [heq, XTUPLE_0.fst_pair]; exact ha
  have hpr2 : MCART_1.pr2 h ∈ FUNCT_1.apply (FINSEQ_2.manySortedProd I B) pj := by
    rw [FINSEQ_2.def5 hpj]
    have h2 := MCART_1.pr2_spec h
    refine (CARD_3.def5 hcb_fun _).mpr ⟨MCART_1.pr2 h, h2.1, rfl, h2.2.1.trans (hdom_h_pj.trans (hdom_eq B hB).symm), fun k hk => ?_⟩
    have hkpj : k ∈ RELAT_1.dom pj := hdom_eq B hB ▸ hk
    have hkh : k ∈ RELAT_1.dom h := hdom_h_pj.symm ▸ hkpj
    rw [h2.2.2 k hkh, FUNCT_1.th12 hpj_fs.1.1.2 hB.1.2 hk]
    have hkP : k ∈ RELAT_1.dom (RELAT_1.comp pj (PBOOLE.msProd I A B)) := (hdom_eq _ hP).symm ▸ hkpj
    have hhk := hhval k hkP
    rw [FUNCT_1.th12 hpj_fs.1.1.2 hP.1.2 hkP, PBOOLE.def16 (hpj_fs.2 _ ((FUNCT_1.def3 hpj_fs.1.1.2).mpr ⟨k, hkpj, rfl⟩))] at hhk
    rcases (ZFMISC_1.def2 _ _ _).mp hhk with ⟨a, b, _, hb, heq⟩
    rw [heq, XTUPLE_0.snd_pair]; exact hb
  exact ZFMISC_1.th87.mpr ⟨FUNCT_2.th5 hf hArj hpr1, FUNCT_2.th5 hg hBrj hpr2⟩

theorem def3 {I A B pj f g h : TarskiSet.{u}}
    (hh : h ∈ FUNCT_1.apply (FINSEQ_2.manySortedProd I (PBOOLE.msProd I A B)) pj) :
    FUNCT_1.apply (prodOp I A B pj f g) h = TARSKI.pair (FUNCT_1.apply f (MCART_1.pr1 h)) (FUNCT_1.apply g (MCART_1.pr2 h)) :=
  PBOOLE.msLambda_apply _ hh

/-- Mizar PRALG_2:def 4: [[:F, G:]] — binary product of ManySortedFunctions of operations. -/
noncomputable def prodOpFamily (I J A B p F G : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda J (fun j => prodOp I A B (FUNCT_1.apply p j) (FUNCT_1.apply F j) (FUNCT_1.apply G j))

theorem prodOpFamily_isManySortedFunctionOf {I J A B p r F G : TarskiSet.{u}}
    (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet I B)
    (hAne : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng A) (hBne : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng B)
    (hp : FUNCT_2.isFunctionOf p J (FINSEQ_1.finSeqs I)) (hr : FUNCT_2.isFunctionOf r J I)
    (hF : PBOOLE.isManySortedFunctionOf J (RELAT_1.comp p (FINSEQ_2.manySortedProd I A)) (RELAT_1.comp r A) F)
    (hG : PBOOLE.isManySortedFunctionOf J (RELAT_1.comp p (FINSEQ_2.manySortedProd I B)) (RELAT_1.comp r B) G) :
    PBOOLE.isManySortedFunctionOf J
      (RELAT_1.comp p (FINSEQ_2.manySortedProd I (PBOOLE.msProd I A B)))
      (RELAT_1.comp r (PBOOLE.msProd I A B))
      (prodOpFamily I J A B p F G) := by
  have hFne : FINSEQ_1.finSeqs I ≠ ∅ := fun h =>
    not_mem_empty ∅ (h ▸ (FINSEQ_1.def11 I ∅).mpr ⟨FINSEQ_1.empty_isFinSequence, by rw [RELAT_1.th38.2]; exact XBOOLE_1.th2⟩)
  have hpfun := FUNCT_2.functionOf_isFunction hp
  have hrfun := FUNCT_2.functionOf_isFunction hr
  have hMA := FINSEQ_2.manySortedProd_isManySortedSet I A
  have hMB := FINSEQ_2.manySortedProd_isManySortedSet I B
  have hMP := FINSEQ_2.manySortedProd_isManySortedSet I (PBOOLE.msProd I A B)
  have hP := PBOOLE.msProd_isManySortedSet I A B
  refine ⟨PBOOLE.msLambda_isManySortedSet J _, fun j hj => ?_⟩
  unfold prodOpFamily; rw [PBOOLE.msLambda_apply _ hj]
  have hpj : FUNCT_1.apply p j ∈ FINSEQ_1.finSeqs I := FUNCT_2.th5 hp hFne hj
  have hrj : FUNCT_1.apply r j ∈ I := FUNCT_2.th5 hr hIne hj
  have hFj := hF.2 j hj
  have hGj := hG.2 j hj
  have hdompA := (MSUALG_1.comp_isManySortedSet hFne hp hMA).2
  have hdompB := (MSUALG_1.comp_isManySortedSet hFne hp hMB).2
  have hdompP := (MSUALG_1.comp_isManySortedSet hFne hp hMP).2
  have hdomrA := (MSUALG_1.comp_isManySortedSet hIne hr hA).2
  have hdomrB := (MSUALG_1.comp_isManySortedSet hIne hr hB).2
  have hdomrP := (MSUALG_1.comp_isManySortedSet hIne hr hP).2
  rw [FUNCT_1.th12 hpfun.2 hMA.1.2 (hdompA.symm ▸ hj), FUNCT_1.th12 hrfun.2 hA.1.2 (hdomrA.symm ▸ hj)] at hFj
  rw [FUNCT_1.th12 hpfun.2 hMB.1.2 (hdompB.symm ▸ hj), FUNCT_1.th12 hrfun.2 hB.1.2 (hdomrB.symm ▸ hj)] at hGj
  rw [FUNCT_1.th12 hpfun.2 hMP.1.2 (hdompP.symm ▸ hj), FUNCT_1.th12 hrfun.2 hP.1.2 (hdomrP.symm ▸ hj)]
  have hArj : FUNCT_1.apply A (FUNCT_1.apply r j) ≠ ∅ :=
    fun he => hAne (he ▸ (FUNCT_1.def3 hA.1.2).mpr ⟨_, hA.2.symm ▸ hrj, rfl⟩)
  have hBrj : FUNCT_1.apply B (FUNCT_1.apply r j) ≠ ∅ :=
    fun he => hBne (he ▸ (FUNCT_1.def3 hB.1.2).mpr ⟨_, hB.2.symm ▸ hrj, rfl⟩)
  exact prodOp_isFunctionOf hA hB hpj hrj hFj hGj hArj hBrj

theorem def4 {I J A B p F G j : TarskiSet.{u}} (hj : j ∈ J) :
    FUNCT_1.apply (prodOpFamily I J A B p F G) j =
      prodOp I A B (FUNCT_1.apply p j) (FUNCT_1.apply F j) (FUNCT_1.apply G j) :=
  PBOOLE.msLambda_apply _ hj

/-! ## Section 2: Families of Many Sorted Algebras and Binary Product (Def5–Def8, Th3–Th4) -/

/-- Canonical encoding of an MSAlgebra as a TarskiSet. -/
def encodeMSAlgebra {S : MSUALG_1.ManySortedSign.{u}} (U : MSUALG_1.MSAlgebra S) : TarskiSet.{u} :=
  TARSKI.pair U.Sorts U.Charact

theorem encodeMSAlgebra_inj {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 : MSUALG_1.MSAlgebra S}
    (h : encodeMSAlgebra U1 = encodeMSAlgebra U2) : U1 = U2 := by
  rcases XTUPLE_0.th1 h with ⟨hS, hC⟩
  rcases U1 with ⟨⟨s1, _⟩, c1, _⟩
  rcases U2 with ⟨⟨s2, _⟩, c2, _⟩
  simp only at hS hC; subst hS; subst hC; rfl

/-- Mizar PRALG_2:def 5: MSAlgebra-Family of I, S. -/
def isMSAlgebraFamily (I : TarskiSet.{u}) (S : MSUALG_1.ManySortedSign.{u}) (A : TarskiSet.{u}) : Prop :=
  PBOOLE.isManySortedSet I A ∧
  ∀ i, i ∈ I → ∃ U : MSUALG_1.MSAlgebra S, MSUALG_1.isNonEmpty U.toManySorted ∧ encodeMSAlgebra U = FUNCT_1.apply A i

/-- Mizar PRALG_2:def 6: |.U1.| = union (rng (the Sorts of U1)). -/
noncomputable def unionSorts {S : MSUALG_1.ManySortedSign.{u}} (U1 : MSUALG_1.MSAlgebra S) : TarskiSet.{u} :=
  TARSKI.union (RELAT_1.rng U1.Sorts)

theorem unionSorts_nonEmpty {S : MSUALG_1.ManySortedSign.{u}} {U1 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hne : MSUALG_1.isNonEmpty U1.toManySorted) :
    unionSorts U1 ≠ (∅ : TarskiSet.{u}) := by
  have hex : ∃ s, s ∈ S.carrier := Classical.byContradiction fun h => hSne (XBOOLE_0.empty_eq fun ⟨s, hs⟩ => h ⟨s, hs⟩)
  rcases hex with ⟨s, hs⟩
  have hmem : FUNCT_1.apply U1.Sorts s ∈ RELAT_1.rng U1.Sorts :=
    (FUNCT_1.def3 U1.sorts_ms.1.2).mpr ⟨s, U1.sorts_ms.2.symm ▸ hs, rfl⟩
  have hne_s : FUNCT_1.apply U1.Sorts s ≠ ∅ := fun h => hne (h ▸ hmem)
  have hex2 : ∃ x, x ∈ FUNCT_1.apply U1.Sorts s := Classical.byContradiction fun h => hne_s (XBOOLE_0.empty_eq fun ⟨x, hx⟩ => h ⟨x, hx⟩)
  rcases hex2 with ⟨x, hx⟩
  intro hempty; exact not_mem_empty x (hempty ▸ (TARSKI.def4 _ x).mpr ⟨FUNCT_1.apply U1.Sorts s, hx, hmem⟩)

/-- Mizar PRALG_2:def 7: |.A.| = union { |.A.i.| : i ∈ I }. -/
noncomputable def unionFamilySorts (I : TarskiSet.{u}) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.union (RELAT_1.rng (PBOOLE.msLambda I (fun i => TARSKI.union (RELAT_1.rng (XTUPLE_0.fst (FUNCT_1.apply A i))))))

theorem unionFamilySorts_iff {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A x : TarskiSet.{u}}
    (hA : isMSAlgebraFamily I S A) :
    x ∈ unionFamilySorts I A ↔ ∃ i, i ∈ I ∧ ∃ U : MSUALG_1.MSAlgebra S, encodeMSAlgebra U = FUNCT_1.apply A i ∧ x ∈ unionSorts U := by
  unfold unionFamilySorts
  have hms := PBOOLE.msLambda_isManySortedSet I (fun i => TARSKI.union (RELAT_1.rng (XTUPLE_0.fst (FUNCT_1.apply A i))))
  rw [TARSKI.def4]
  constructor
  · rintro ⟨Y, hxY, hYr⟩
    rcases (FUNCT_1.def3 hms.1.2).mp hYr with ⟨i, hidom, rfl⟩
    have hi : i ∈ I := hms.2 ▸ hidom
    rw [PBOOLE.msLambda_apply _ hi] at hxY
    rcases hA.2 i hi with ⟨U, _, hU⟩
    rw [← hU, encodeMSAlgebra, XTUPLE_0.fst_pair] at hxY
    exact ⟨i, hi, U, hU, hxY⟩
  · rintro ⟨i, hi, U, hU, hxU⟩
    refine ⟨unionSorts U, hxU, ?_⟩
    refine (FUNCT_1.def3 hms.1.2).mpr ⟨i, hms.2.symm ▸ hi, ?_⟩
    rw [PBOOLE.msLambda_apply _ hi, ← hU, encodeMSAlgebra, XTUPLE_0.fst_pair]; rfl

/-- Mizar PRALG_2:3 (Th3): Args(o, U0) = product (Sorts * arity o), dom (Sorts * arity o) = dom (arity o), Result(o, U0) = Sorts.(res o). -/
theorem th3 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {o : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (ho : o ∈ S.carrier') :
    MSUALG_1.Args o U0 = CARD_3.product (RELAT_1.comp (MSUALG_1.theArityOf S o) U0.Sorts) ∧
    RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) U0.Sorts) = RELAT_1.dom (MSUALG_1.theArityOf S o) ∧
    MSUALG_1.Result o U0 = FUNCT_1.apply U0.Sorts (MSUALG_1.theResultSortOf S o) := by
  have ha_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
  refine ⟨MSUALG_1.Args_eq ho, ?_, MSUALG_1.Result_eq hSne ho⟩
  apply TARSKI.extensionality; intro k
  rw [FUNCT_1.th11 ha_fs.1.1.2, U0.sorts_ms.2]
  exact ⟨fun h => h.1, fun hk => ⟨hk, ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩

/-- Mizar PRALG_2:4 (Th4): if the_arity_of o = ∅, then Args(o, U0) = {{}}. -/
theorem th4 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {o : TarskiSet.{u}}
    (ho : o ∈ S.carrier') (har : MSUALG_1.theArityOf S o = (∅ : TarskiSet.{u})) :
    MSUALG_1.Args o U0 = TARSKI.singleton (∅ : TarskiSet.{u}) := by
  rw [MSUALG_1.Args_eq ho, har]
  have hcomp0 : RELAT_1.comp (∅ : TarskiSet.{u}) U0.Sorts = ∅ := by
    have hfun := FUNCT_1.comp_isFunction FUNCT_1.empty_isFunction U0.sorts_ms.1
    have hdom : RELAT_1.dom (RELAT_1.comp (∅ : TarskiSet.{u}) U0.Sorts) = ∅ := by
      apply XBOOLE_0.empty_eq; rintro ⟨x, hx⟩
      exact not_mem_empty x (RELAT_1.th38.1 ▸ (FUNCT_1.th11 FUNCT_1.empty_isFunction.2).mp hx |>.1)
    exact RELAT_1.th41 hfun.1 (Or.inl hdom)
  rw [hcomp0]; exact CARD_3.th10

/-- Mizar PRALG_2:def 8: [:U1, U2:] — binary direct product of two non-empty MSAlgebras over S. -/
noncomputable def prodMSAlg {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {U1 U2 : MSUALG_1.MSAlgebra S}
    (h1 : MSUALG_1.isNonEmpty U1.toManySorted) (h2 : MSUALG_1.isNonEmpty U2.toManySorted) :
    MSUALG_1.MSAlgebra S where
  Sorts := PBOOLE.msProd S.carrier U1.Sorts U2.Sorts
  sorts_ms := PBOOLE.msProd_isManySortedSet S.carrier U1.Sorts U2.Sorts
  Charact := prodOpFamily S.carrier S.carrier' U1.Sorts U2.Sorts S.Arity U1.Charact U2.Charact
  charact_msf := prodOpFamily_isManySortedFunctionOf hSne U1.sorts_ms U2.sorts_ms h1 h2
    S.arity_fn S.resultSort_fn U1.charact_msf U2.charact_msf

/-! ## Section 3: Infinite Products of Many Sorted Algebras (Def9–Def14, Th5–Th12) -/

/-- Mizar PRALG_2:def 9: Carrier(A, s) — ManySortedSet of I with Carrier(A, s).i = (A.i).Sorts.s. -/
noncomputable def Carrier (I s A : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda I (fun i => FUNCT_1.apply (XTUPLE_0.fst (FUNCT_1.apply A i)) s)

theorem Carrier_isManySortedSet (I s A : TarskiSet.{u}) :
    PBOOLE.isManySortedSet I (Carrier I s A) :=
  PBOOLE.msLambda_isManySortedSet I _

theorem def9 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {s A i : TarskiSet.{u}}
    (hA : isMSAlgebraFamily I S A) (hi : i ∈ I) :
    ∃ U0 : MSUALG_1.MSAlgebra S, encodeMSAlgebra U0 = FUNCT_1.apply A i ∧
      FUNCT_1.apply (Carrier I s A) i = FUNCT_1.apply U0.Sorts s := by
  rcases hA.2 i hi with ⟨U0, _, hU0⟩
  refine ⟨U0, hU0, ?_⟩
  unfold Carrier; rw [PBOOLE.msLambda_apply _ hi, ← hU0, encodeMSAlgebra, XTUPLE_0.fst_pair]

theorem Carrier_apply {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {s A i : TarskiSet.{u}}
    {U0 : MSUALG_1.MSAlgebra S} (hi : i ∈ I) (hU0 : encodeMSAlgebra U0 = FUNCT_1.apply A i) :
    FUNCT_1.apply (Carrier I s A) i = FUNCT_1.apply U0.Sorts s := by
  unfold Carrier; rw [PBOOLE.msLambda_apply _ hi, ← hU0, encodeMSAlgebra, XTUPLE_0.fst_pair]

/-- Registration: Carrier(A, s) is non-empty for s ∈ S.carrier. -/
theorem Carrier_isNonEmpty {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {s A : TarskiSet.{u}}
    (hA : isMSAlgebraFamily I S A) (hs : s ∈ S.carrier) :
    (∅ : TarskiSet.{u}) ∉ RELAT_1.rng (Carrier I s A) := by
  intro hmem
  have hms := Carrier_isManySortedSet I s A
  rcases (FUNCT_1.def3 hms.1.2).mp hmem with ⟨i, hidom, heq⟩
  have hi : i ∈ I := hms.2 ▸ hidom
  rcases hA.2 i hi with ⟨U0, hU0ne, hU0⟩
  rw [Carrier_apply hi hU0] at heq
  exact hU0ne (heq ▸ (FUNCT_1.def3 U0.sorts_ms.1.2).mpr ⟨s, U0.sorts_ms.2.symm ▸ hs, rfl⟩)

/-- Mizar PRALG_2:def 10: SORTS(A) — ManySortedSet of S.carrier with SORTS(A).s = product Carrier(A, s). -/
noncomputable def SORTS (I : TarskiSet.{u}) (S : MSUALG_1.ManySortedSign.{u}) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda S.carrier (fun s => CARD_3.product (Carrier I s A))

theorem SORTS_isManySortedSet (I : TarskiSet.{u}) (S : MSUALG_1.ManySortedSign.{u}) (A : TarskiSet.{u}) :
    PBOOLE.isManySortedSet S.carrier (SORTS I S A) :=
  PBOOLE.msLambda_isManySortedSet S.carrier _

theorem def10 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A s : TarskiSet.{u}} (hs : s ∈ S.carrier) :
    FUNCT_1.apply (SORTS I S A) s = CARD_3.product (Carrier I s A) :=
  PBOOLE.msLambda_apply _ hs

/-- Registration: SORTS(A) is non-empty. -/
theorem SORTS_isNonEmpty {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A : TarskiSet.{u}}
    (hA : isMSAlgebraFamily I S A) :
    (∅ : TarskiSet.{u}) ∉ RELAT_1.rng (SORTS I S A) := by
  intro hmem
  have hms := SORTS_isManySortedSet I S A
  rcases (FUNCT_1.def3 hms.1.2).mp hmem with ⟨s, hsdom, heq⟩
  have hs : s ∈ S.carrier := hms.2 ▸ hsdom
  rw [def10 hs] at heq
  have hC := Carrier_isManySortedSet I s A
  have hCne := Carrier_isNonEmpty hA hs
  have hPex : ∀ i, ∃ y, (i ∈ I → y ∈ FUNCT_1.apply (Carrier I s A) i) := fun i =>
    Classical.byCases (fun hi : i ∈ I => by
      have hne : FUNCT_1.apply (Carrier I s A) i ≠ ∅ :=
        fun h => hCne (h ▸ (FUNCT_1.def3 hC.1.2).mpr ⟨i, hC.2.symm ▸ hi, rfl⟩)
      have hex : ∃ y, y ∈ FUNCT_1.apply (Carrier I s A) i :=
        Classical.byContradiction fun h => hne (XBOOLE_0.empty_eq fun ⟨y, hy⟩ => h ⟨y, hy⟩)
      rcases hex with ⟨y, hy⟩; exact ⟨y, fun _ => hy⟩)
    (fun hni => ⟨∅, fun hi => absurd hi hni⟩)
  let g := PBOOLE.msLambda I (fun i => Classical.choose (hPex i))
  have hg := PBOOLE.msLambda_isManySortedSet I (fun i => Classical.choose (hPex i))
  have hgmem : g ∈ CARD_3.product (Carrier I s A) := by
    refine (CARD_3.def5 hC.1 g).mpr ⟨g, hg.1, rfl, hg.2.trans hC.2.symm, fun i hi => ?_⟩
    have hiI : i ∈ I := hC.2 ▸ hi
    rw [PBOOLE.msLambda_apply _ hiI]; exact Classical.choose_spec (hPex i) hiI
  exact not_mem_empty g (heq ▸ hgmem)

/-- Mizar PRALG_2:def 11: OPER(A) — ManySortedFunction of I with OPER(A).i = (A.i).Charact. -/
noncomputable def OPER (I A : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda I (fun i => XTUPLE_0.snd (FUNCT_1.apply A i))

theorem OPER_isManySortedSet (I A : TarskiSet.{u}) :
    PBOOLE.isManySortedSet I (OPER I A) :=
  PBOOLE.msLambda_isManySortedSet I _

theorem def11 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A i : TarskiSet.{u}}
    (hA : isMSAlgebraFamily I S A) (hi : i ∈ I) :
    ∃ U0 : MSUALG_1.MSAlgebra S, encodeMSAlgebra U0 = FUNCT_1.apply A i ∧
      FUNCT_1.apply (OPER I A) i = U0.Charact := by
  rcases hA.2 i hi with ⟨U0, _, hU0⟩
  refine ⟨U0, hU0, ?_⟩
  unfold OPER; rw [PBOOLE.msLambda_apply _ hi, ← hU0, encodeMSAlgebra, XTUPLE_0.snd_pair]

theorem OPER_apply {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A i : TarskiSet.{u}}
    {U0 : MSUALG_1.MSAlgebra S} (hi : i ∈ I) (hU0 : encodeMSAlgebra U0 = FUNCT_1.apply A i) :
    FUNCT_1.apply (OPER I A) i = U0.Charact := by
  unfold OPER; rw [PBOOLE.msLambda_apply _ hi, ← hU0, encodeMSAlgebra, XTUPLE_0.snd_pair]

/-- Mizar PRALG_2:5 (Th5): dom (uncurry (OPER A)) = [:I, S.carrier':]. -/
theorem th5 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A : TarskiSet.{u}}
    (hA : isMSAlgebraFamily I S A) :
    RELAT_1.dom (FUNCT_5.uncurry (OPER I A)) = ZFMISC_1.product I S.carrier' := by
  have hOp := OPER_isManySortedSet I A
  apply TARSKI.extensionality; intro p
  rw [(FUNCT_5.def2 (OPER I A)).1, ZFMISC_1.def2]
  constructor
  · rintro ⟨i, g, o, rfl, hi, _, hgi, ho⟩
    have hiI : i ∈ I := hOp.2 ▸ hi
    rcases def11 hA hiI with ⟨U0, _, hU0c⟩
    have hgeq : g = U0.Charact := hgi.trans hU0c
    rw [hgeq, U0.charact_msf.1.2] at ho
    exact ⟨i, o, hiI, ho, rfl⟩
  · rintro ⟨i, o, hiI, ho, rfl⟩
    rcases def11 hA hiI with ⟨U0, _, hU0c⟩
    exact ⟨i, U0.Charact, o, rfl, hOp.2.symm ▸ hiI, U0.charact_msf.1.1, hU0c.symm, U0.charact_msf.1.2.symm ▸ ho⟩

/-- Mizar PRALG_2:6 (Th6): commute (OPER A) ∈ Funcs(S.carrier', Funcs(I, rng (uncurry (OPER A)))). -/
theorem th6 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A : TarskiSet.{u}}
    (hIne : I ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : isMSAlgebraFamily I S A) :
    FUNCT_6.commute (OPER I A) ∈
      FUNCT_2.Funcs S.carrier' (FUNCT_2.Funcs I (RELAT_1.rng (FUNCT_5.uncurry (OPER I A)))) := by
  have hOp := OPER_isManySortedSet I A
  have hOp_mem : OPER I A ∈ FUNCT_2.Funcs I (FUNCT_2.Funcs S.carrier' (RELAT_1.rng (FUNCT_5.uncurry (OPER I A)))) := by
    refine (FUNCT_2.def2 _ _ _).mpr ⟨OPER I A, hOp.1, rfl, hOp.2, fun y hy => ?_⟩
    rcases (FUNCT_1.def3 hOp.1.2).mp hy with ⟨i, hidom, rfl⟩
    have hiI : i ∈ I := hOp.2 ▸ hidom
    rcases def11 hA hiI with ⟨U0, _, hU0c⟩
    rw [hU0c]
    refine (FUNCT_2.def2 _ _ _).mpr ⟨U0.Charact, U0.charact_msf.1.1, rfl, U0.charact_msf.1.2, fun z hz => ?_⟩
    rcases (FUNCT_1.def3 U0.charact_msf.1.1.2).mp hz with ⟨o, ho, rfl⟩
    have h38 := FUNCT_5.th38 U0.charact_msf.1.1 hidom hU0c.symm ho
    rw [← h38.2.1]
    exact (FUNCT_1.def3 (FUNCT_5.uncurry_isFunction (OPER I A)).2).mpr ⟨TARSKI.pair i o, h38.1, rfl⟩
  exact FUNCT_6.th55 hIne hSnv hOp_mem

/-- Mizar PRALG_2:def 12: A?.o = (commute (OPER A)).o. -/
noncomputable def familyOp (I A o : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (FUNCT_6.commute (OPER I A)) o

/-- Mizar PRALG_2:7 (Th7): (A?.o).i = Den(o, A.i). -/
theorem th7 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A i o : TarskiSet.{u}}
    {U0 : MSUALG_1.MSAlgebra S}
    (hIne : I ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : isMSAlgebraFamily I S A) (hi : i ∈ I) (ho : o ∈ S.carrier')
    (hU0 : encodeMSAlgebra U0 = FUNCT_1.apply A i) :
    FUNCT_1.apply (familyOp I A o) i = MSUALG_1.Den o U0 ∧
    PBOOLE.isManySortedSet I (familyOp I A o) := by
  have hOp := OPER_isManySortedSet I A
  have hOp_mem : OPER I A ∈ FUNCT_2.Funcs I (FUNCT_2.Funcs S.carrier' (RELAT_1.rng (FUNCT_5.uncurry (OPER I A)))) := by
    have h6 := th6 hIne hSnv hA
    have h55 := FUNCT_6.th55 hSnv hIne h6
    have hOp_in : OPER I A ∈ FUNCT_2.Funcs I (FUNCT_2.Funcs S.carrier' (RELAT_1.rng (FUNCT_5.uncurry (OPER I A)))) := by
      refine (FUNCT_2.def2 _ _ _).mpr ⟨OPER I A, hOp.1, rfl, hOp.2, fun y hy => ?_⟩
      rcases (FUNCT_1.def3 hOp.1.2).mp hy with ⟨j, hjdom, rfl⟩
      have hjI : j ∈ I := hOp.2 ▸ hjdom
      rcases def11 hA hjI with ⟨U1, _, hU1c⟩
      rw [hU1c]
      refine (FUNCT_2.def2 _ _ _).mpr ⟨U1.Charact, U1.charact_msf.1.1, rfl, U1.charact_msf.1.2, fun z hz => ?_⟩
      rcases (FUNCT_1.def3 U1.charact_msf.1.1.2).mp hz with ⟨o', ho', rfl⟩
      have h38 := FUNCT_5.th38 U1.charact_msf.1.1 hjdom hU1c.symm ho'
      rw [← h38.2.1]
      exact (FUNCT_1.def3 (FUNCT_5.uncurry_isFunction (OPER I A)).2).mpr ⟨TARSKI.pair j o', h38.1, rfl⟩
    exact hOp_in
  have h56 := FUNCT_6.th56 hIne hSnv hOp_mem hi ho (OPER_apply hi hU0) rfl
  have hfam_mem : familyOp I A o ∈ FUNCT_2.Funcs I (RELAT_1.rng (FUNCT_5.uncurry (OPER I A))) := by
    rcases (FUNCT_2.def2 _ _ _).mp (th6 hIne hSnv hA) with ⟨_, hcfun, rfl, hcdom, hcrng⟩
    exact hcrng _ ((FUNCT_1.def3 hcfun.2).mpr ⟨o, hcdom.symm ▸ ho, rfl⟩)
  rcases (FUNCT_2.def2 _ _ _).mp hfam_mem with ⟨_, hffun, rfl, hfdom, _⟩
  exact ⟨h56.1, ⟨hffun, hfdom⟩⟩

/-- Mizar PRALG_2:8 (Th8): every element of rng (Frege (A?.o)) is a Function. -/
theorem th8 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A o x : TarskiSet.{u}}
    (hx : x ∈ RELAT_1.rng (FUNCT_6.Frege (familyOp I A o))) :
    FUNCT_1.isFunction x := by
  have _ := S
  rcases (FUNCT_1.def3 (FUNCT_6.Frege_isFunction (familyOp I A o)).2).mp hx with ⟨g, hgdom, rfl⟩
  have hgp : g ∈ CARD_3.product (FUNCT_6.doms (familyOp I A o)) := (FUNCT_6.def7 _).1 ▸ hgdom
  rcases (CARD_3.def5 (FUNCT_6.doms_isFunction _) g).mp hgp with ⟨_, hgfun, rfl, _, _⟩
  rcases (FUNCT_6.def7 _).2 g hgfun hgp with ⟨h, hh, heq, _, _⟩
  exact heq ▸ hh

/-- Mizar PRALG_2:11 (Th11): dom (doms (A?.o)) = I ∧ ∀ i ∈ I, (doms (A?.o)).i = Args(o, A.i). -/
theorem th11 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A o : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hIne : I ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : isMSAlgebraFamily I S A) (ho : o ∈ S.carrier') :
    RELAT_1.dom (FUNCT_6.doms (familyOp I A o)) = I ∧
    ∀ i, i ∈ I → ∀ U0 : MSUALG_1.MSAlgebra S, encodeMSAlgebra U0 = FUNCT_1.apply A i →
      FUNCT_1.apply (FUNCT_6.doms (familyOp I A o)) i = MSUALG_1.Args o U0 := by
  have hexI : ∃ i0, i0 ∈ I := Classical.byContradiction fun h => hIne (XBOOLE_0.empty_eq fun ⟨i0, hi0⟩ => h ⟨i0, hi0⟩)
  rcases hexI with ⟨i0, hi0⟩
  rcases hA.2 i0 hi0 with ⟨U00, _, hU00⟩
  have hfam_ms : PBOOLE.isManySortedSet I (familyOp I A o) := (th7 hIne hSnv hA hi0 ho hU00).2
  have hinv : ∀ i, i ∈ I → i ∈ RELAT_1.invimage (familyOp I A o) (FUNCT_6.SubFuncs (RELAT_1.rng (familyOp I A o))) := fun i hi => by
    rcases hA.2 i hi with ⟨Ui, _, hUi⟩
    have h7 := (th7 hIne hSnv hA hi ho hUi).1
    have hfun_i : FUNCT_1.isFunction (FUNCT_1.apply (familyOp I A o) i) :=
      h7.symm ▸ FUNCT_2.functionOf_isFunction (MSUALG_1.Den_isFunctionOf ho)
    exact (FUNCT_1.def7 hfam_ms.1.2).mpr ⟨hfam_ms.2.symm ▸ hi, (FUNCT_6.def1 _ _).mpr ⟨(FUNCT_1.def3 hfam_ms.1.2).mpr ⟨i, hfam_ms.2.symm ▸ hi, rfl⟩, hfun_i⟩⟩
  have hdom_eq : RELAT_1.dom (FUNCT_6.doms (familyOp I A o)) = I := by
    rw [(FUNCT_6.def2 _).1]
    apply TARSKI.extensionality; intro i
    exact ⟨fun hi => hfam_ms.2 ▸ ((FUNCT_1.def7 hfam_ms.1.2).mp hi).1, fun hi => hinv i hi⟩
  refine ⟨hdom_eq, fun i hi Ui hUi => ?_⟩
  rw [(FUNCT_6.def2 _).2 i (hinv i hi), (th7 hIne hSnv hA hi ho hUi).1]
  rcases hA.2 i hi with ⟨Ui', hUi'ne, hUi'⟩
  have hEq := encodeMSAlgebra_inj (hUi.trans hUi'.symm)
  exact FUNCT_2.functionOf_dom_eq (MSUALG_1.Den_isFunctionOf ho) (MSUALG_1.Result_nonEmpty hSne (hEq ▸ hUi'ne) ho)

/-- Mizar PRALG_2:9 (Th9): for f ∈ rng (Frege (A?.o)), dom f = I ∧ ∀ i ∈ I, f.i ∈ Result(o, A.i). -/
theorem th9 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A o f : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hIne : I ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : isMSAlgebraFamily I S A) (ho : o ∈ S.carrier')
    (hf : f ∈ RELAT_1.rng (FUNCT_6.Frege (familyOp I A o))) :
    FUNCT_1.isFunction f ∧ RELAT_1.dom f = I ∧
    ∀ i, i ∈ I → ∀ U0 : MSUALG_1.MSAlgebra S, encodeMSAlgebra U0 = FUNCT_1.apply A i →
      FUNCT_1.apply f i ∈ MSUALG_1.Result o U0 := by
  have hexI : ∃ i0, i0 ∈ I := Classical.byContradiction fun h => hIne (XBOOLE_0.empty_eq fun ⟨i0, hi0⟩ => h ⟨i0, hi0⟩)
  rcases hexI with ⟨i0, hi0⟩
  rcases hA.2 i0 hi0 with ⟨U00, _, hU00⟩
  have hfam_ms : PBOOLE.isManySortedSet I (familyOp I A o) := (th7 hIne hSnv hA hi0 ho hU00).2
  have h11 := th11 hSne hIne hSnv hA ho
  rcases (FUNCT_1.def3 (FUNCT_6.Frege_isFunction _).2).mp hf with ⟨g, hgdom, rfl⟩
  have hgp : g ∈ CARD_3.product (FUNCT_6.doms (familyOp I A o)) := (FUNCT_6.def7 _).1 ▸ hgdom
  rcases (CARD_3.def5 (FUNCT_6.doms_isFunction _) g).mp hgp with ⟨_, hgfun, rfl, _, hgval⟩
  have hfy : ∀ i, i ∈ RELAT_1.dom (familyOp I A o) → FUNCT_1.isFunction (FUNCT_1.apply (familyOp I A o) i) := fun i hi => by
    rcases hA.2 i (hfam_ms.2 ▸ hi) with ⟨Ui, _, hUi⟩
    rw [(th7 hIne hSnv hA (hfam_ms.2 ▸ hi) ho hUi).1]
    exact FUNCT_2.functionOf_isFunction (MSUALG_1.Den_isFunctionOf ho)
  rw [def2 hfam_ms.1 hfy hgfun hgp]
  have hdd := PRALG_1.def17 (familyOp I A o) g
  refine ⟨hdd.1, hdd.2.1.trans hfam_ms.2, fun i hi Ui hUi => ?_⟩
  rw [hdd.2.2 i (hfam_ms.2.symm ▸ hi), (th7 hIne hSnv hA hi ho hUi).1]
  have hgi : FUNCT_1.apply g i ∈ MSUALG_1.Args o Ui := by
    rw [← h11.2 i hi Ui hUi]; exact hgval i (h11.1.symm ▸ hi)
  rcases hA.2 i hi with ⟨Ui', hUi'ne, hUi'⟩
  have hEq := encodeMSAlgebra_inj (hUi.trans hUi'.symm)
  exact FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf ho) (MSUALG_1.Result_nonEmpty hSne (hEq ▸ hUi'ne) ho) hgi

/-- Mizar PRALG_2:10 (Th10): for f ∈ dom (Frege (A?.o)), dom f = I ∧ ∀ i ∈ I, f.i ∈ Args(o, A.i) ∧ rng f ⊆ Funcs(dom arity o, |.A.|). -/
theorem th10 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A o f : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hIne : I ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : isMSAlgebraFamily I S A) (ho : o ∈ S.carrier')
    (hf : f ∈ RELAT_1.dom (FUNCT_6.Frege (familyOp I A o))) :
    FUNCT_1.isFunction f ∧ RELAT_1.dom f = I ∧
    (∀ i, i ∈ I → ∀ U0 : MSUALG_1.MSAlgebra S, encodeMSAlgebra U0 = FUNCT_1.apply A i →
      FUNCT_1.apply f i ∈ MSUALG_1.Args o U0) ∧
    RELAT_1.rng f ⊆ FUNCT_2.Funcs (RELAT_1.dom (MSUALG_1.theArityOf S o)) (unionFamilySorts I A) := by
  have h11 := th11 hSne hIne hSnv hA ho
  have hfp : f ∈ CARD_3.product (FUNCT_6.doms (familyOp I A o)) := (FUNCT_6.def7 _).1 ▸ hf
  rcases (CARD_3.def5 (FUNCT_6.doms_isFunction _) f).mp hfp with ⟨_, hffun, rfl, hfdom, hfval⟩
  have hdomI : RELAT_1.dom f = I := hfdom.trans h11.1
  have hvalArgs : ∀ i, i ∈ I → ∀ U0 : MSUALG_1.MSAlgebra S, encodeMSAlgebra U0 = FUNCT_1.apply A i →
      FUNCT_1.apply f i ∈ MSUALG_1.Args o U0 := fun i hi U0 hU0 => by
    rw [← h11.2 i hi U0 hU0]; exact hfval i (h11.1.symm ▸ hi)
  refine ⟨hffun, hdomI, hvalArgs, fun y hy => ?_⟩
  rcases (FUNCT_1.def3 hffun.2).mp hy with ⟨i, hidom, rfl⟩
  have hiI : i ∈ I := hdomI ▸ hidom
  rcases hA.2 i hiI with ⟨Ui, _, hUi⟩
  have hfiArgs : FUNCT_1.apply f i ∈ MSUALG_1.Args o Ui := hvalArgs i hiI Ui hUi
  have h3 := th3 (U0 := Ui) hSne ho
  rw [h3.1] at hfiArgs
  have ha_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
  have hcfun := FUNCT_1.comp_isFunction ha_fs.1.1 Ui.sorts_ms.1
  rcases (CARD_3.def5 hcfun _).mp hfiArgs with ⟨g, hgfun, hgeq, hgdom, hgval⟩
  refine (FUNCT_2.def2 _ _ _).mpr ⟨g, hgfun, hgeq, hgdom.trans h3.2.1, fun z hz => ?_⟩
  rcases (FUNCT_1.def3 hgfun.2).mp hz with ⟨k, hkdom, rfl⟩
  have hk : k ∈ RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) Ui.Sorts) := hgdom ▸ hkdom
  have hgk := hgval k hk
  rw [FUNCT_1.th12 ha_fs.1.1.2 Ui.sorts_ms.1.2 hk] at hgk
  have hs : FUNCT_1.apply (MSUALG_1.theArityOf S o) k ∈ S.carrier :=
    ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨k, h3.2.1 ▸ hk, rfl⟩)
  have hmemU : FUNCT_1.apply g k ∈ unionSorts Ui :=
    (TARSKI.def4 _ _).mpr ⟨FUNCT_1.apply Ui.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) k), hgk,
      (FUNCT_1.def3 Ui.sorts_ms.1.2).mpr ⟨_, Ui.sorts_ms.2.symm ▸ hs, rfl⟩⟩
  exact (unionFamilySorts_iff hA).mpr ⟨i, hiI, Ui, hUi, hmemU⟩

open Classical in
/-- Mizar PRALG_2:def 13: OPS(A) — operations of the product algebra `product A`. -/
noncomputable def OPS (I : TarskiSet.{u}) (S : MSUALG_1.ManySortedSign.{u}) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda S.carrier' (fun o =>
    if I = (∅ : TarskiSet.{u}) then
      FUNCOP_1.mapsTo (FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (SORTS I S A))) o) (∅ : TarskiSet.{u})
    else if MSUALG_1.theArityOf S o = (∅ : TarskiSet.{u}) then
      FUNCT_6.commute (familyOp I A o)
    else
      Commute (FUNCT_6.Frege (familyOp I A o)))

theorem OPS_isManySortedFunctionOf {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : isMSAlgebraFamily I S A) :
    PBOOLE.isManySortedFunctionOf S.carrier'
      (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (SORTS I S A)))
      (RELAT_1.comp S.ResultSort (SORTS I S A)) (OPS I S A) := by
  have hS := SORTS_isManySortedSet I S A
  have hM := FINSEQ_2.manySortedProd_isManySortedSet S.carrier (SORTS I S A)
  have hFne : FINSEQ_1.finSeqs S.carrier ≠ ∅ := fun h =>
    not_mem_empty ∅ (h ▸ (FINSEQ_1.def11 S.carrier ∅).mpr ⟨FINSEQ_1.empty_isFinSequence, by rw [RELAT_1.th38.2]; exact XBOOLE_1.th2⟩)
  have hdomD := (MSUALG_1.comp_isManySortedSet hFne S.arity_fn hM).2
  have hdomR := (MSUALG_1.comp_isManySortedSet hSne S.resultSort_fn hS).2
  have hafun := FUNCT_2.functionOf_isFunction S.arity_fn
  have hrfun := FUNCT_2.functionOf_isFunction S.resultSort_fn
  refine ⟨PBOOLE.msLambda_isManySortedSet S.carrier' _, fun o ho => ?_⟩
  unfold OPS; rw [PBOOLE.msLambda_apply _ ho]
  have hDo : FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (SORTS I S A))) o =
      CARD_3.product (RELAT_1.comp (MSUALG_1.theArityOf S o) (SORTS I S A)) := by
    rw [FUNCT_1.th12 hafun.2 hM.1.2 (hdomD.symm ▸ ho)]
    exact FINSEQ_2.def5 (MSUALG_1.theArityOf_mem ho)
  have hRo : FUNCT_1.apply (RELAT_1.comp S.ResultSort (SORTS I S A)) o =
      CARD_3.product (Carrier I (MSUALG_1.theResultSortOf S o) A) := by
    rw [FUNCT_1.th12 hrfun.2 hS.1.2 (hdomR.symm ▸ ho)]
    exact def10 (MSUALG_1.theResultSortOf_mem hSne ho)
  by_cases hI : I = (∅ : TarskiSet.{u})
  · rw [ite_eq_left hI, hRo]
    have hC0 : Carrier I (MSUALG_1.theResultSortOf S o) A = ∅ := by
      have hC := Carrier_isManySortedSet I (MSUALG_1.theResultSortOf S o) A
      exact RELAT_1.th41 hC.1.1 (Or.inl (hC.2.trans hI))
    rw [hC0, CARD_3.th10]
    refine FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction _ ∅) (FUNCOP_1.th13 _ ∅).1 fun y hy => ?_
    rcases (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction _ ∅).2).mp hy with ⟨x, hx, rfl⟩
    rw [(FUNCOP_1.th13 _ ∅).1] at hx; rw [FUNCOP_1.th7 hx]; exact zero_mem_singleton
  · rw [ite_eq_right hI, hDo, hRo]
    have hIne : I ≠ ∅ := hI
    have hexI : ∃ i0, i0 ∈ I := Classical.byContradiction fun h => hIne (XBOOLE_0.empty_eq fun ⟨i0, hi0⟩ => h ⟨i0, hi0⟩)
    rcases hexI with ⟨i0, hi0⟩
    rcases hA.2 i0 hi0 with ⟨U00, _, hU00⟩
    have hfam_ms : PBOOLE.isManySortedSet I (familyOp I A o) := (th7 hIne hSnv hA hi0 ho hU00).2
    by_cases har : MSUALG_1.theArityOf S o = (∅ : TarskiSet.{u})
    · rw [ite_eq_left har]
      have hcomp0 : RELAT_1.comp (∅ : TarskiSet.{u}) (SORTS I S A) = ∅ := by
        have hfun := FUNCT_1.comp_isFunction FUNCT_1.empty_isFunction hS.1
        have hd : RELAT_1.dom (RELAT_1.comp (∅ : TarskiSet.{u}) (SORTS I S A)) = ∅ := by
          apply XBOOLE_0.empty_eq; rintro ⟨x, hx⟩
          exact not_mem_empty x (RELAT_1.th38.1 ▸ (FUNCT_1.th11 FUNCT_1.empty_isFunction.2).mp hx |>.1)
        exact RELAT_1.th41 hfun.1 (Or.inl hd)
      rw [har, hcomp0, CARD_3.th10]
      have hfam_mem : familyOp I A o ∈ FUNCT_2.Funcs I (FUNCT_2.Funcs (TARSKI.singleton (∅ : TarskiSet.{u})) (unionFamilySorts I A)) := by
        refine (FUNCT_2.def2 _ _ _).mpr ⟨familyOp I A o, hfam_ms.1, rfl, hfam_ms.2, fun y hy => ?_⟩
        rcases (FUNCT_1.def3 hfam_ms.1.2).mp hy with ⟨i, hidom, rfl⟩
        have hiI : i ∈ I := hfam_ms.2 ▸ hidom
        rcases hA.2 i hiI with ⟨Ui, hUine, hUi⟩
        rw [(th7 hIne hSnv hA hiI ho hUi).1]
        have hfn := MSUALG_1.Den_isFunctionOf (A := Ui) ho
        have hdom_d : RELAT_1.dom (MSUALG_1.Den o Ui) = TARSKI.singleton ∅ := by
          rw [FUNCT_2.functionOf_dom_eq hfn (MSUALG_1.Result_nonEmpty hSne hUine ho), th4 ho har]
        refine (FUNCT_2.def2 _ _ _).mpr ⟨MSUALG_1.Den o Ui, FUNCT_2.functionOf_isFunction hfn, rfl, hdom_d, fun z hz => ?_⟩
        rcases (FUNCT_1.def3 (FUNCT_2.functionOf_isFunction hfn).2).mp hz with ⟨x, hxdom, rfl⟩
        have hzRes : FUNCT_1.apply (MSUALG_1.Den o Ui) x ∈ MSUALG_1.Result o Ui :=
          FUNCT_2.th5 hfn (MSUALG_1.Result_nonEmpty hSne hUine ho) (FUNCT_2.functionOf_dom_eq hfn (MSUALG_1.Result_nonEmpty hSne hUine ho) ▸ hxdom)
        rw [MSUALG_1.Result_eq hSne ho] at hzRes
        exact (unionFamilySorts_iff hA).mpr ⟨i, hiI, Ui, hUi,
          (TARSKI.def4 _ _).mpr ⟨_, hzRes, (FUNCT_1.def3 Ui.sorts_ms.1.2).mpr ⟨_, Ui.sorts_ms.2.symm ▸ MSUALG_1.theResultSortOf_mem hSne ho, rfl⟩⟩⟩
      have hcm := FUNCT_6.th55 hIne MSUALG_1.singleton_zero_nonEmpty hfam_mem
      rcases (FUNCT_2.def2 _ _ _).mp hcm with ⟨_, hcfun, rfl, hcdom, _⟩
      refine FUNCT_2.functionOf_of hcfun hcdom fun y hy => ?_
      rcases (FUNCT_1.def3 hcfun.2).mp hy with ⟨x, hxdom, rfl⟩
      have hx0 : x = ∅ := (TARSKI.def1 _ _).mp (hcdom ▸ hxdom)
      subst hx0
      have hC := Carrier_isManySortedSet I (MSUALG_1.theResultSortOf S o) A
      have h56 := FUNCT_6.th56 hIne MSUALG_1.singleton_zero_nonEmpty hfam_mem hi0 zero_mem_singleton rfl rfl
      have hcf0_mem : FUNCT_1.apply (FUNCT_6.commute (familyOp I A o)) ∅ ∈ FUNCT_2.Funcs I (unionFamilySorts I A) := by
        rcases (FUNCT_2.def2 _ _ _).mp hcm with ⟨_, hcfun', rfl, hcdom', hcrng'⟩
        exact hcrng' _ ((FUNCT_1.def3 hcfun'.2).mpr ⟨∅, hcdom'.symm ▸ zero_mem_singleton, rfl⟩)
      rcases (FUNCT_2.def2 _ _ _).mp hcf0_mem with ⟨g, hgfun, hgeq, hgdom, _⟩
      rw [hgeq]
      refine (CARD_3.def5 hC.1 g).mpr ⟨g, hgfun, rfl, hgdom.trans hC.2.symm, fun i hi => ?_⟩
      have hiI : i ∈ I := hC.2 ▸ hi
      rcases hA.2 i hiI with ⟨Ui, hUine, hUi⟩
      rw [Carrier_apply hiI hUi]
      have h56i := FUNCT_6.th56 hIne MSUALG_1.singleton_zero_nonEmpty hfam_mem hiI zero_mem_singleton rfl hgeq
      rw [h56i.1, (th7 hIne hSnv hA hiI ho hUi).1]
      have hfn := MSUALG_1.Den_isFunctionOf (A := Ui) ho
      have h0args : (∅ : TarskiSet.{u}) ∈ MSUALG_1.Args o Ui := (th4 ho har).symm ▸ zero_mem_singleton
      rw [← MSUALG_1.Result_eq hSne ho]
      exact FUNCT_2.th5 hfn (MSUALG_1.Result_nonEmpty hSne hUine ho) h0args
    · rw [ite_eq_right har]
      have ha_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
        (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
      have hdom_ar_ne : RELAT_1.dom (MSUALG_1.theArityOf S o) ≠ ∅ :=
        fun hd => har (RELAT_1.th41 ha_fs.1.1.1 (Or.inl hd))
      have hca_fun := FUNCT_1.comp_isFunction ha_fs.1.1 hS.1
      have hdom_ca : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) (SORTS I S A)) = RELAT_1.dom (MSUALG_1.theArityOf S o) := by
        apply TARSKI.extensionality; intro k; rw [FUNCT_1.th11 ha_fs.1.1.2, hS.2]
        exact ⟨fun z => z.1, fun hk => ⟨hk, ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
      have h11 := th11 hSne hIne hSnv hA ho
      have hdomC : RELAT_1.dom (Commute (FUNCT_6.Frege (familyOp I A o))) =
          CARD_3.product (RELAT_1.comp (MSUALG_1.theArityOf S o) (SORTS I S A)) := by
        apply TARSKI.extensionality; intro g
        rw [(def1 _).1]
        constructor
        · rintro ⟨f, hffun, hfdom, rfl⟩
          have h10 := th10 hSne hIne hSnv hA ho hfdom
          have hf_mem : f ∈ FUNCT_2.Funcs I (FUNCT_2.Funcs (RELAT_1.dom (MSUALG_1.theArityOf S o)) (unionFamilySorts I A)) :=
            (FUNCT_2.def2 _ _ _).mpr ⟨f, h10.1, rfl, h10.2.1, h10.2.2.2⟩
          have hcf_mem := FUNCT_6.th55 hIne hdom_ar_ne hf_mem
          rcases (FUNCT_2.def2 _ _ _).mp hcf_mem with ⟨_, hcfun, rfl, hcdom, _⟩
          refine (CARD_3.def5 hca_fun _).mpr ⟨FUNCT_6.commute f, hcfun, rfl, hcdom.trans hdom_ca.symm, fun k hk => ?_⟩
          have hkar : k ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hdom_ca ▸ hk
          have hsk : FUNCT_1.apply (MSUALG_1.theArityOf S o) k ∈ S.carrier :=
            ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨k, hkar, rfl⟩)
          rw [FUNCT_1.th12 ha_fs.1.1.2 hS.1.2 hk, def10 hsk]
          have hcfk_mem : FUNCT_1.apply (FUNCT_6.commute f) k ∈ FUNCT_2.Funcs I (unionFamilySorts I A) := by
            rcases (FUNCT_2.def2 _ _ _).mp hcf_mem with ⟨_, hcfun', rfl, hcdom', hcrng'⟩
            exact hcrng' _ ((FUNCT_1.def3 hcfun'.2).mpr ⟨k, hcdom'.symm ▸ hkar, rfl⟩)
          rcases (FUNCT_2.def2 _ _ _).mp hcfk_mem with ⟨hkf, hkf_fun, hkf_eq, hkf_dom, _⟩
          have hCk := Carrier_isManySortedSet I (FUNCT_1.apply (MSUALG_1.theArityOf S o) k) A
          rw [hkf_eq]
          refine (CARD_3.def5 hCk.1 hkf).mpr ⟨hkf, hkf_fun, rfl, hkf_dom.trans hCk.2.symm, fun i hi => ?_⟩
          have hiI : i ∈ I := hCk.2 ▸ hi
          rcases hA.2 i hiI with ⟨Ui, _, hUi⟩
          rw [Carrier_apply hiI hUi]
          have h56 := FUNCT_6.th56 hIne hdom_ar_ne hf_mem hiI hkar rfl hkf_eq
          rw [h56.1]
          have hfiArgs := h10.2.2.1 i hiI Ui hUi
          have h3 := th3 (U0 := Ui) hSne ho
          rw [h3.1] at hfiArgs
          have hcu_fun := FUNCT_1.comp_isFunction ha_fs.1.1 Ui.sorts_ms.1
          rcases (CARD_3.def5 hcu_fun _).mp hfiArgs with ⟨_, _, hfi_eq, _, hfi_val⟩
          have hk_u : k ∈ RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) Ui.Sorts) := h3.2.1.symm ▸ hkar
          have hv := hfi_val k hk_u
          rw [← hfi_eq, FUNCT_1.th12 ha_fs.1.1.2 Ui.sorts_ms.1.2 hk_u] at hv
          exact hv
        · intro hg
          rcases (CARD_3.def5 hca_fun g).mp hg with ⟨_, hgfun, rfl, hgdom, hgval⟩
          have hg_mem : g ∈ FUNCT_2.Funcs (RELAT_1.dom (MSUALG_1.theArityOf S o)) (FUNCT_2.Funcs I (unionFamilySorts I A)) := by
            refine (FUNCT_2.def2 _ _ _).mpr ⟨g, hgfun, rfl, hgdom.trans hdom_ca, fun y hy => ?_⟩
            rcases (FUNCT_1.def3 hgfun.2).mp hy with ⟨k, hkdom, rfl⟩
            have hk : k ∈ RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) (SORTS I S A)) := hgdom ▸ hkdom
            have hkar : k ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hdom_ca ▸ hk
            have hsk : FUNCT_1.apply (MSUALG_1.theArityOf S o) k ∈ S.carrier :=
              ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨k, hkar, rfl⟩)
            have hgk := hgval k hk
            rw [FUNCT_1.th12 ha_fs.1.1.2 hS.1.2 hk, def10 hsk] at hgk
            have hCk := Carrier_isManySortedSet I (FUNCT_1.apply (MSUALG_1.theArityOf S o) k) A
            rcases (CARD_3.def5 hCk.1 _).mp hgk with ⟨gk, hgkfun, hgkeq, hgkdom, hgkval⟩
            refine (FUNCT_2.def2 _ _ _).mpr ⟨gk, hgkfun, hgkeq, hgkdom.trans hCk.2, fun z hz => ?_⟩
            rcases (FUNCT_1.def3 hgkfun.2).mp hz with ⟨i, hidom, rfl⟩
            have hiI : i ∈ I := hCk.2 ▸ (hgkdom ▸ hidom)
            rcases hA.2 i hiI with ⟨Ui, _, hUi⟩
            have hval := hgkval i (hCk.2.symm ▸ hiI)
            rw [Carrier_apply hiI hUi] at hval
            exact (unionFamilySorts_iff hA).mpr ⟨i, hiI, Ui, hUi,
              (TARSKI.def4 _ _).mpr ⟨_, hval, (FUNCT_1.def3 Ui.sorts_ms.1.2).mpr ⟨_, Ui.sorts_ms.2.symm ▸ hsk, rfl⟩⟩⟩
          have hcg_mem := FUNCT_6.th55 hdom_ar_ne hIne hg_mem
          rcases (FUNCT_2.def2 _ _ _).mp hcg_mem with ⟨_, hcgfun, rfl, hcgdom, _⟩
          have hcg_in_dom : FUNCT_6.commute g ∈ RELAT_1.dom (FUNCT_6.Frege (familyOp I A o)) := by
            rw [(FUNCT_6.def7 _).1]
            refine (CARD_3.def5 (FUNCT_6.doms_isFunction _) _).mpr ⟨FUNCT_6.commute g, hcgfun, rfl, hcgdom.trans h11.1.symm, fun i hi => ?_⟩
            have hiI : i ∈ I := h11.1 ▸ hi
            rcases hA.2 i hiI with ⟨Ui, _, hUi⟩
            rw [h11.2 i hiI Ui hUi]
            have h3 := th3 (U0 := Ui) hSne ho
            rw [h3.1]
            have hcu_fun := FUNCT_1.comp_isFunction ha_fs.1.1 Ui.sorts_ms.1
            have hcgi_mem : FUNCT_1.apply (FUNCT_6.commute g) i ∈ FUNCT_2.Funcs (RELAT_1.dom (MSUALG_1.theArityOf S o)) (unionFamilySorts I A) := by
              rcases (FUNCT_2.def2 _ _ _).mp hcg_mem with ⟨_, hcgfun', rfl, hcgdom', hcgrng'⟩
              exact hcgrng' _ ((FUNCT_1.def3 hcgfun'.2).mpr ⟨i, hcgdom'.symm ▸ hiI, rfl⟩)
            rcases (FUNCT_2.def2 _ _ _).mp hcgi_mem with ⟨hif, hif_fun, hif_eq, hif_dom, _⟩
            rw [hif_eq]
            refine (CARD_3.def5 hcu_fun hif).mpr ⟨hif, hif_fun, rfl, hif_dom.trans h3.2.1.symm, fun k hk => ?_⟩
            have hkar : k ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := h3.2.1 ▸ hk
            rw [FUNCT_1.th12 ha_fs.1.1.2 Ui.sorts_ms.1.2 hk]
            have h56 := FUNCT_6.th56 hdom_ar_ne hIne hg_mem hkar hiI rfl hif_eq
            rw [h56.1]
            have hsk : FUNCT_1.apply (MSUALG_1.theArityOf S o) k ∈ S.carrier :=
              ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨k, hkar, rfl⟩)
            have hgk := hgval k (hdom_ca.symm ▸ hkar)
            rw [FUNCT_1.th12 ha_fs.1.1.2 hS.1.2 (hdom_ca.symm ▸ hkar), def10 hsk] at hgk
            have hCk := Carrier_isManySortedSet I (FUNCT_1.apply (MSUALG_1.theArityOf S o) k) A
            rcases (CARD_3.def5 hCk.1 _).mp hgk with ⟨_, _, hgk_eq, _, hgk_val⟩
            have hv := hgk_val i (hCk.2.symm ▸ hiI)
            rw [← hgk_eq, Carrier_apply hiI hUi] at hv
            exact hv
          exact ⟨FUNCT_6.commute g, hcgfun, hcg_in_dom, (FUNCT_6.th57 hdom_ar_ne hIne hg_mem).symm⟩
      refine FUNCT_2.functionOf_of (Commute_isFunction _) hdomC fun y hy => ?_
      rcases (FUNCT_1.def3 (Commute_isFunction _).2).mp hy with ⟨g, hgdom, rfl⟩
      rw [(def1 _).2 g hgdom]
      have hcg_dom : FUNCT_6.commute g ∈ RELAT_1.dom (FUNCT_6.Frege (familyOp I A o)) := by
        rcases ((def1 _).1 g).mp hgdom with ⟨f, _, hfdom, rfl⟩
        have h10 := th10 hSne hIne hSnv hA ho hfdom
        have hf_mem : f ∈ FUNCT_2.Funcs I (FUNCT_2.Funcs (RELAT_1.dom (MSUALG_1.theArityOf S o)) (unionFamilySorts I A)) :=
          (FUNCT_2.def2 _ _ _).mpr ⟨f, h10.1, rfl, h10.2.1, h10.2.2.2⟩
        rwa [FUNCT_6.th57 hIne hdom_ar_ne hf_mem]
      have h9 := th9 hSne hIne hSnv hA ho ((FUNCT_1.def3 (FUNCT_6.Frege_isFunction _).2).mpr ⟨FUNCT_6.commute g, hcg_dom, rfl⟩)
      have hC := Carrier_isManySortedSet I (MSUALG_1.theResultSortOf S o) A
      refine (CARD_3.def5 hC.1 _).mpr ⟨_, h9.1, rfl, h9.2.1.trans hC.2.symm, fun i hi => ?_⟩
      have hiI : i ∈ I := hC.2 ▸ hi
      rcases hA.2 i hiI with ⟨Ui, _, hUi⟩
      rw [Carrier_apply hiI hUi, ← MSUALG_1.Result_eq hSne ho]
      exact h9.2.2 i hiI Ui hUi

/-- Mizar PRALG_2:def 14: product A = MSAlgebra(# SORTS A, OPS A #). -/
noncomputable def product (I : TarskiSet.{u}) (S : MSUALG_1.ManySortedSign.{u}) (A : TarskiSet.{u})
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : isMSAlgebraFamily I S A) : MSUALG_1.MSAlgebra S where
  Sorts := SORTS I S A
  sorts_ms := SORTS_isManySortedSet I S A
  Charact := OPS I S A
  charact_msf := OPS_isManySortedFunctionOf hSne hSnv hA

/-- Mizar PRALG_2:12 (Th12): the Sorts of product A = SORTS A ∧ the Charact of product A = OPS A. -/
theorem th12 {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}} {A : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hSnv : STRUCT_0.isNonVoid S.toTwoSorted)
    (hA : isMSAlgebraFamily I S A) :
    (product I S A hSne hSnv hA).Sorts = SORTS I S A ∧
    (product I S A hSne hSnv hA).Charact = OPS I S A :=
  ⟨rfl, rfl⟩

end PRALG_2
